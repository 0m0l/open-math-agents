import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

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
    ClosedState 0 238 (0x200000000000000000000000001000144002000000000000000000000001, 0x1d500a080000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000010000400044100000000000000000000000001, 0x1111d5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000400044000000000000000000000000001, 0x11d5008100000000000000000000000000) :=
  ⟨(br 133
(br 119
(k 9 26 0xa54bc444ab2de4ec2b92523a296504a491d0824440a28191d11a1849122a9b87114b4842d85b91108b23cc50ad12414a478ad4cc0fe478da15a1fc528f224c4443f8ca08b40c9f93329a3ac8e8a52e45e8818bd12226e888992a211e1583b87f256b78819261321e8908eb22427e8898a5a86b22c4496f13625422c9f14d2e43c8ab2fa1161597124a5642e44f23a2f69f8b714e4cc5e91520414a2b45e8a718a818ac96b2fa314a392b16e29d5712650c23d492aa206a6881a4a44c278959132e48a91d24224a40d1105124a1325844689f12252443ab23148e92107e16c5e95651a8a584b895d2aa534928a0a762d416a92a2211e9089522a17aa88568ab14e2546112112a4cc9787913e15c528b524c17a29c8114a8f89d852a2226c4988f56422c9d89f12a2d4558411941025e8651162dc2e89526e8e8528e22222d4c508f2a28285289d9025c890a925d89b84748f90245c102518eeab88727e2762b4bb14d08d50452a0629ccd)
(br 107
(k 8 27 0x56881049d552825248f155364958812ea4948aa2209965448956099175451122820ca9b8a0a7a5149084913d20452561156254132929492862449b8691366c89e91204f24e2ed9712a5449e9611454d08f88b95aa69721221e57d11e15c2e93d0ca4c88912a18c4f8b314e2acbe8308721223c897176033244691412dc194d909914422471414174224b5038a824f4a691323c5d8a723e2465c84d20ab28a68990912041fc8f11129c5b8ab2ca494448972341745586d4744849393712e28a8f8b91371e42ac569022222ad1b0ad1845382248108e16c419472460c4908510512d45bc9b13e1165c94311f24c538264b910218c9708b256898fe0ce2ae2e45588f23652ca192e97819c9915629c498ad11a2043ca660aa256178568fe0fc9388314326c22c9316f13c8f8b52ecbd)
(k 9 28 0x5640cb5bc8f28e14a4082053729c28a4f9d613e4842954119a2485e8ca1325a8a30a09d656823c3b88119a4f9262322249716b09f25ca3a862429e92b47c6857d1712428d89e8910cb2046989f1594548e921584504594a702b51f27c4d92b204b915626e232818a0a325350327a3343f93b2ac4193324e22cb789b9a6196485130ab46ca1893a560bfa6e5348da064aca1a8e10222c4f97a0c532c9b1372365841164b88356ceb1412b427c9310314a4dc488d3226102b09432562b4b913b20624c11e8192e4bc294c086d20a2f4cb17d4844ecd323e5c4a18cd29d170b0856457524a712e24cb788f11f2b49291313650c958ab1d68886c8bb12a4acb094314e11e418b30b519a11e4a91d13e29c248a50b619c8f99607f32c958659f64ec4f52f23e12a2489b96a938410659328c8b088f23423cc51360b78c249c339192565048a9a64f49d84097621cab9052865684c84c9022953f0cb11e0fe3653718a2d5170931b2594a689b1654f41fcad0ee4fcb904ed1929a48c8e91727e1465848c9b29b89192155423d3d126594889433acb7)))
(br 139
(k 9 31 0x6c823c2949129c4dcb908213e3295f16a14e1b4bf09ca3e4488f89b15c4c4ab09b94e27a8c8450e24e4a095f29a19a49a660ab34c539273225c4998a0ada0975044f861464b291313d4c42fc8d0e244427c65a9a6c8b288c93924e21ca712634c5595e0a74f51b40c8e92116e27a0f6698bf0a72442fd9313e2246596507f3642e40cc8894e2b4bd09f14e244aa9130d906c94e5ea7a4ad7d12b07b2225692722c22c4783f95a5b8998d326c29c478912ac3644492a13234ca18b722249c869552725a9ae08d0d32b49f8c72465748f92b28625c48927352888b916e5f44c93b27a1326c856a7219ab28891965648ea2a0ee51c4593b0ab15c5551b0ca24c91a625f48991f40ca192b2b24f4ae8b90f22244f4992324e45b921282474c506393917a234b288923a1a65a8a521a8f88fa2a1265c8ab0ee0ad454b70534ac95e2e45595d22a9b92b36411a9b8b51222645c88323e628958484a54645c91528e12a4688e8ab31420c8d95325e698b51bf2dc970b71323144988c92e4348f86c9024548d8bd32c47c8a8771214649f1192420c556c8c85ea429e89ea062b2ae91513d5545550d23e4e42dd31131444a73ac04493920a479265648e9312bc23c12657a665f4b89572b252ccd24e102538578ce1e45649122a2ac23e4ec4389b34c3694b24e55c474a72e450c294890b924c8b1370ad22a8fa2204f264939590d2444b504449f4dc4a93d1262dc5389904ca66479130f22825c98a0c52bc498892f4ef)
(br 130
(k 9 28 0xa285c94b29c8f2821c43084b2264acb59110ca81923052a065f4d09592c21242e2124518971ae585034dc8909f14e504ac9110ad22247c4f8950ca3c8b914a5d81726b8971a659ca18a711a5bc9da3e4985ac51a3e23c9b959222584bf047d372bc5f9232762825c96f4cc2e42223f9434dc4c88914e15a5f89724e15d15048c518ca29c2488f13e6b8b914a564b78d315e11e2bc53a3e17a5f9b204fa3e8189b2662fc5391532c22a5f848cd7364ab06bb424cca29592ca2f46c98e22a5ac658bf1262266c91f0ad34c224970bf2e42b688a462942e47111f31cb79332868d8b70264288692366c4d0a7a294184bd49cc091d2e244c4f8b8a3e0fea086396e0f2988988ab23628c9c8672b250c4da462fa46c8e97123e4c491a2a282294b90b911e2dc8d92615a254448691725d84496f12e3644995118e46cbe8e27d89191511e4cc5d83f98e27c8d8a09722f40d26c97e17e54489103236539d609b1842a22889113e14a449530c235c438c71462ec504ad47c5585d972092be85294e26eac8b70950915141c4a518e282584959312e43425caf62a24f8a8a7214a449262822e42e51f13e5c4448951768e85d9715e452454d1f18e8881fd1112729c4495f0be1449889316e474ac97d454ef)
(br 136
(k 9 28 0xb282886735c4f829c3b88f4dc978bf0ca1323351519b1c435c9386554d030991222345283c95ab786b85e94e4548116f1ae8f849c672564ec34cbf2824fcb793323e4845e91d46c4bcac9371150bf1b2a891328e34d0317655869851cd347cc7081a4e2bcb78bd22a47ccb0bf24c4fc4f94b2464dc8fa8624e2366b9532b224c8a9432de31c9b0b880ca9d96d16a9b88f1565f89711b2650310e2f46591f3145b88f89296f0e25f492a5623c9391d23e9b88eab654c5bca98a62ee54561286124c508f1e42ac8d137294314bd0b52fc4d82ed1f2b440c5594e23e176c68bd20423c9592f24c0e2628ca2ba29a5ec8e95d126bc98e544ad1664c48f92715e2dc4d94b2a618a4f8a715916c4a84f8ae12436898946644498bb18e256a18478f2205153bc23c638ad07f056af2594c72961a66ca3e17e3651b1562ba554a720618e18e9590315548c559760ad47cb995d2822cc8194714b3bcaa93b2864ccbe92b2a65845faa215650c474d324a554a88ef454eb)
(k 9 30 0x5d86c9413621345e85e9761322b44884f2723392f2f26388ca0620615c959431362cc3388713244c9310332c9985d855a262be9989f25e132534c993911a4945da3e0bd36438891102448518931b23388fa866b85e8a2a3e494aa90d0e234c6688fa662d4489272fc17e2b85d8ee2ac4c93317a3647d86724e32ca509b97e3349c9792de23c5d881a4e8d8408911325bc9c94d11e254668cb17624e7d8a556440cac92731429424c308bb2b232c938fe2826296e29a364998bd1124dc5584f8ad1125e45591931c504bb16a2322349797326622c9587f26e554908671765285285f9371466c96e26e629d619a8a84082f56f28a8f89d972176628a08408b94f46053b2ae5241365d97a17a3082ad412762f45d9452b2684264791126285d89d92731c698c527e47c5194e778a084d9762be53a6618a2ed230bd23e4fcbc8892cac885298918e684539590c514e7d95e23e1f647cef16e584a29332921025e8ab1374343eca708948c2f4c72cab887d9270ef314911430c54dc7d87794e434294b91a14bc6394917a48d210712822e45e97e0c50ca2049911a2549c91f17248cb89591228a87d9330812f4a594145563584b290d31e54cb388b2764bc5789716695820d4147c3bc7117e09f204d312231431d4514a04d3bc45877a3e29c6994b22a3144b8bf16e5c92324c6c8558a518a28ccb04c90623e448d913729cc88410c22cc3bd610a504f3bc308933ec295210c748c29cb70a514e5f83bc892ca4a85251f2442dc6c8bd32218457939166978365411762544885e902329150a0a6e2825b8bf14e1249089311a244c50ef132294538d92662fcab3ac5fc9f8bf09755c699492762ec498cb0d098a97a360ab0c729cbd35d1d))))),
(br 121
(br 115
(k 9 38 0x194b314e1ec6587f264458778ba13242860876112a18cf21a4d55909216ea287111e51c304930a727c29c810992ac29c7515923a258618a728e4d48d17e1865889384907a0e42685d0ea1c4448a30c2474a489726c1946085a166214448ab17e51c658b126a2dc1694511a548548c14c412e8990f2364cc9389b1822a4429492b4214214a30c13dc4485704a2ba30428d693621e8510852fc998ab10b46c365270c110c1d4428429b2132278ab22649c5b0450c4364214a70672049a8391622249728a113574c49792165645693126a1c43dd4516224c3a8890850c46509b12e2b44486528a104558c20415643aa4208a5484ca3a524b902e982214c493111e51c5b84484090a5c88b0c123428c8e936182369491542d24086108f1644b89b0a227c26c490516242b91d2921d42145591a56443447c9f84da16b481fcb71243d8359560ea51cb1292136428d886221c990359966082dc971365c87789328c15a8f89b30c264a905d1464483f91f12128c4290d2262268d97e668598518971ee24c0c5b119a134a399d0471744d86c902132468d295d064b704b93265830cb710e12c1085d11e3344f84c862428cf17e0cd42cab0b92249a88b0c214642c6693522621c3d89b0992cc21cf70b75744286595617e448c499e2e4a90714847d)
(br 108
(k 8 28 0x11b0265854dc2651d28e316919452b650c908e333a4acb71231451f4528a904721ca791d2649196e1865885998216e5d87b0c323c2c6ab91614a698a305528a294a70c346c2152105db16474a291b2425ca3e11d4dd3311d52403fa4e8591b2dc9e92b2924bd6122614a23c718710ae474ce8408b311e51d1f061ab260861b2a23430c528aa3222aa9b99d1f427a4c8c132a51c8e88d0f634c9b226191294ac89b2265484c9620c34dc8f93b5246dc5251f0b72cc69852a7a474b90a94cd0f09b09314515c62c3a90b2dcb90652c426c8f9322344dc1fd2716e27c468b12942645b85c9c62c4a70e34cc2dc5289325622c549961724cd3b2927b85b8b30e210a1c4a4952584cf)
(br 101
(k 9 30 0x8f9322a4a18ad2e625c9189b2dc4dca7057484448a50a72ac1fc8f26234d272d224e26c498a509223c7d8499a648c29d3b0a72245584da8e38c98843a5623e90913514a488f91d24644c4297e18226a5b85497e16ea289b94e51c2f84c9361829e853a1a14e2a44da6215229cc905f9528984f9c60cd5246195a11e25c5394a878878a910f2fc698ab16629c43853a4e97816e8fa3a5bc9794928e324498ad2ec29c2946186194e19c2cd1d16e8792b10f4bc49a9623e17e13228e8696e2ec5999a3242a45b94a152989212927b88e8c49523dc26c8e8ae6784852712147cbb8f72465640864f8b311615a5d92727a2ac47d4711f48c4da8a1ee4754f12711f3ec859372b23dc6703713633c9b91d11f3dd310bf0a293e93a2607527c539a62ee2dd6915b1a6474458a72e2674204ad12e1c4125611323244bd270a923a2cc9ea8a12e33d1311209b4c4a291d25e58427c9719a5f84484f94e3dcc143c2fcb88b713650c858cf2b62ac2268fa8a4bcc362c4c44f84d82e87f27cd787b11e224558c112711e539b717f2fc594f70769b947013e87b2698af65ac9781fc9f24ea182ed1d3ec4c52b04d88e8fa29c4488f2a4a48bb33c2945b92b30d33)
(br 143
(k 9 28 0x1620cd1343296e14656861092c587f0aa1b4810ad234304890b198653c308498a329e594648490fe184570da234938e227e46c718f73322cca88ef2642c42e4ad1041826684689a1245ca3a0ad1b4bb0b13321844687509aa48264608bf166184cd1921545d064a1e2e48d927186264514bb44c132498b90a730c3105b8b9146234930c233c448bb0923e84b82049706a6744d166554458cd2ba5a42e89911b28c1fcad2425285c87111d21c52952059982294cd0b29828e8308be1ec6789714e11d224ce90e0d4618710528e2588c908e88f14a668872a40d6474438ca21e3a8a50715745d832946484209552e417549085a9221cad0fc2e41844585c9520d4cc9514742a44909334c2a4a318921c474cd0b915230d5d0b32ec6c46d0714842344f9b710f334908c33041b4389ee152a48439492b42e44393f1ee12c4488f1263bc8e85f14a38c3e9490f61952dccd8ef21e144c310f28c30c4fa2622630c4f87b89e49cb32645b0cd15258c2dc518a914a3e84c8ae1541de2a55d2aa3dca08bb2ca21eab8bda7e152b1972292908ca8b71a62cc908cf17693843c9944c16e2cc448ef1a6304b498d14e49c991b421e6093f3325c4368f724e9e8a486d18244c529994c455cce94728228ea79311871b45195b25e5c4575132d21822dc6191b256524298d32e29e89e94a21e8692162c85)
(k 9 29 0x3bc574bf1462ba9b89090e48c2ed0b09730c22461a1e10e698fb10f2cc15a878d31f62cc909371ee45830c999494dc2dd3124221e5f887a4646c264f70a4972a78a48c321c6542dca78bb3dc224bf3344089184684d8c1264cd1922e92f14a18617230c25ce314f2c628d0b32a34aa8a1e4ac8d82dc3e8a714a42ca78a3236264648ba38c5c8c34cc43d2f05297b1525f90f1c646c2e4a709f2ec43899a16262369230a532427d491511824c9213dd5714921e282234528cd2fc6993725e53d470a72622ec6190b3bc16e5c85992b14627c29cb71f648c719324bc14e4c9ee2fc2cc648d31762fca48ba46c4fc878f71f69985b88d2a243c5295951c264538971b53b214694528c32fa5744399e2624f430c5fa765bcb189b1562cc5d94726e46c67a264ed211434bca795d2a22cc1a65ba7e2ec3053111e58c9e89b11d0bb3bc47a6604d9822e4588c92425fa1a2767d82c4bf48c2dc6709b29e858214999de5394b0bf46c67829c4b97e2a4568cf0fe23c558e313248c858b30ce5289d8918b92765f8a725e42c5d8b315152448d3d0b733c2e4979c62168d84db3217d4ad2115d136182669510714d43e899514f70ef07d4fc6688f166584aa8e327a564a796317652c4ac858b73dc6790e19e38c77a26498618bb15708f574c985da7a6449f99d0d650c698b29f63bc9090a1de8e82d9661de98867a262ad27)))))
(br 151
(br 82
(k 9 33 0x226514086aa95d09a4f46395f32cb9826a765f4674af1697548e8a30622b9a92c62aa209512e63620c4cb0fb312b790d0a292e61818a662a2152a2a2652cd28aa9335742aa1895e0629383bc312ae9d8a289a2faec80c54509a1847557139a2d2da9a932a28cd293b282574938af71415e3dd3b23651415c8da2652c574a5a66266b888d94547c7784b8f762c1de89b4a49d9d0a2a2647c5157b2964ecd295d21aaf838d454745149f9532aa3dc3097114562453c0ce26a8a58c9d9bd0822a4d2aba49ca0a7a3881dece913262b499906147426818a7a49c8f92107f544a08ba0ea5549e8a295d674d903aa961554ec9894f1c646c899b117242c2b8ef2be276d49910c41e85799a1344ed9d04d33a308b18cd69444cd90714f4b789e89f95e9389f91b22649c33aba1963bc7da3ab08b194527632c674cd14e52c3dcaf22615e9388e91319c3dc9711b1ee49cfb08708f42c3d87f12644c4b8ce9ee548898899c650c7d8f70f74344ad0b75421c31c53a7625c334931022243f88695e3229e89b8af1f644c9e8a90f41d4aa841364150972267786994b23644c859511de2bd1f2641ee958a713b21c598bf15e2e4b89a518662c1ee85a9e2169b9990f754442d4310d2ae8f87ba421324cccc9a52fa334c5a362e647ccf13b27e574d29f6061a7628d0b3bc4ecab9470a946ca994326e54513089b323dcc18af14e62ca094332a0cb574abb123bc7da4e29e49c8699334a44d910b3093a1e4acd319e50c16689a365c434d1f14f21e50ce31273ec7782cd2721e62c579633225f4f7089a4ecc857a7e9e887869aaa3dc498ef1f66648691f4c48510f22642c4b8878beade12666996196a28ef12147c2693108f95eca8aaa4e0aaaa242877ad24cc26aae19a67443d552825153b09710a46c858994f4ad)
(br 97
(k 8 26 0xc73bc7d8998c728c3bccd0c72ec31857a4e1de588498499326988d0af47c38cb313b2ac21c5795a30438d1b0b91de85847c931464c42651d2365bc6c8af182538579960fa4b80ce3e8ef3246388d14e25c6993e2164dc648649c68787797e0e24743e96110a0e4cf07f18e2bc8a88f2964fc8f90d0c148428d1b2c67382ecbd90d484858a322a1349987f12e10a938b297324e698568a31333bce711d24e5785f93d1a66c8514d31c639ca588515e28c8590d47c3ec8f93d46c1ce53a1e21646c6c90f26638c5793132cb7)
(br 102
(k 8 26 0x19521a454b73dc8993317e484454a327e23e4ad1b04b96e5785990e15f39c3d92117e29c598a331c1465b88743c5582dcf749c29c2dc8f94332c2dd0d42c3dc8993324e4ac8d96110ea389d8cb0f7234bb10b27c19653c9994b2a25144797315e50c8d9272625b91f152224a391334c4ec8593113e49c8e9491a644c5f9de0fa7181262246d264a391d09a2a239c812c438c9097d0cb45434d0f10f43453d0b0991ee38d450e3474515310d31ee3bd270aea3e8d871a262ad6b)
(br 87
(k 7 21 0x1c65b873a1e484588ad1721ce898958e751c2dc69a4e256b585b97d33c4ec71654a791310a5845593d0ea474658390ba1f4608aa1c639c7da6207d3ecb488993b2e48a93127e4f4930fb0fb474939922564eca892707d22a65858a4222a5c82e4b724271865a1e4f4f71312f66549e89928e33c6991d27644d1f)
(k 9 32 0x4ac39cfb1c62ec5191f21614639c8a8ab17e2ec93a265843a8264e711d1c65b8f71122fc234cf08993249d912aa52439d1b0893243251f17d0d94748f94719e7144486223ab089f09a23e3ec858870be18e648611ee33c4f8bf176234931f424cad0b74c42660fa73a262dc5690a23c2acaa90b3042dc648c1226214469311545f45689996909342c5a4fb0932cc6383113e10b236434879955a49891f0a20e4c491d28cb72922263ec5f88914e2cc44d430c249ce717611d204c7927112574a49452ac29ec794533a57ca197d21a28a7d88a9de0b70cd6310b44c4ec8790d23647cb19450e744c05b1f4a296323a29c9b96e1141f5151a6189276c42dc9f01d4b75a4b108718e569321262622768d877a2a0c49391d28a12e5896e126898b488522a524ad1763621f4ab7140fe738d30624c493842a9e38c7d8ef5a49386126610a478b498e266bb8b093758c3bc32b2a2be569312dc2d24c8822c28e83dd2b17e594698fb25c31c7b9331122fc538e31a6a286449947ca48bb6cc1d45591324e19439cfb216454778bb28a224569820a79c63dc4b96e22a938b10a344ca491d18951428cc11566c82dd6926253cb191d24e4f4be8abac25254715d08a214a90b70752c4568850729081a6909152964ccef2ba49c6390d2ca24e8590f2ae2166c887a361a689834cb72fc42d1f0ab2ec46c8f913216484308ad16222452ca707e43c5d8a938d6b0e310b31cae91b24e2fc87828cb73eca4890a3e10a1d4551213dc21461324b9047cfb21e46c5d93d0a9324b085d9c634d1d10a1ce166548bb1313249e97d102225131132b42ec55145304cb)))))
(br 141
(k 9 24 0x23a43c638514cf4ac2dc48d4328e1ec678d93dc5589e9ce0ad50d491412144fc24c5f96f2a62949196119ea190f30c32c39d451b224c7b94727e9a8a18b096e23c39d3533423a7394549c3342c4c314e294b496129e2cd5f0850cd43c8e9a60cb49c4990f1ce674d49951b23350b08e94f4f438cb933a2ac938e719a1f53b0e342cb72944c86d4ecb883f9952c458dcd29229e5ad8b0931c6a28718f714e0ae5993b12e28d7702914a6155f099216a98554cd17417271a8e2763dc5389717e62c5d96313b38c369493223d86382dd3b3dcc909928a33aa38bb17e1724284c9530ae1b4a495f3dc3dccd0ba3e83327b96654c6385c9a69384990b0ad99a5192739c4d4718b32762b4659c50d3b2a5b84b9922944d4718862c68587399f49c514d31915acc304b86714624cd494a614368ad15f42c739490ba67a3e5e579514a59a9196174a397d2e22f2574cd1352bace8afb0a4f44d9ce19e718d30d30a339cc70cf53c196a38b118654cb58a526a0e2a29671b25852716707f54cb086729e49c5288b19ea18679922cd1309a972172638a524651c6496f0e72ac32cf70a553c644a796f31e3dc30c9314557cb08b190a166938a7936174918a79965b873a7e18e2be454e7474fb)
(br 161
(br 101
(k 7 23 0x26e548ad2b6544cf1829994f16e52c338c339c90873a5651c4b88f24e2961fc4d54547c19a8f9c6226918a29212942ec8b0474b71f4498a31822b4479130e730cfb1272fc6741fd271825789394508d334a89571464dc998468ad1fc4d852a42324a38434b7564514cf07d4541fc568a516e5153107f42c609ee14a49cd3)
(k 9 27 0x679c62ec28ca396230cb388fa6e27e4c8a492345499857a4e24647cc111f2ccb289b21618633c5151f13e12eb1867a9e2569f8719322164785726e2169189b24eab849c578974844c9151829d8698e321a474858619462644ad150c34cc38d4716615a9385799e4dc4d94e1154c45893b0a31765c9270ef3342e451932304f70a294b55c3bd1f18226c47d2744c0ad3bc4d89730c518b11ee38ca49f61233dc959150ab946778cf1765149f9271625f87b88e9c634c7d89928a4fc939b216613324cac9353ec29661a3e2c48688103e9468585787d2a42c44f8af33430cad01ecc109330c518b12625140f4cd11a33d331022fc2bcb30fa1664ba2628a28c9b07f49ca39ce13b26242c38cb91767b9131f626c6199227623a1468597b12e4fc59886a4e24e28d1f07f15e959ce0ad594bb14e2942ae4ad1f10a2a4a794b3065649885da7628c8694713626e8593338c1469094523e42c9fa4625648c9d9a61853ec3599d14e23c909351664ac42d3b2ae53ca393f2468a8a290b33c28cbf08f897474608a91762ae30ca5ab253c2bc4b9ce266988a790a2e69181f4bb15264c9190b4ec475153bc1464cc8a9de2ec5696102930c3bc4917e34c4d88f2624345ed27166668918718fb2bca8aa23bc548c11461729095914e2fd3b0a894b2f651caf88f3ed0d12b1f64d82bc3d2949f8919662466c97117147c38c988fb1fc62ca586d0432ca4ba8a15e4ed2705495e2b4bb0b924252c3ed274cc4ac908b115a4fc8f8c139c6943e8a53325bca88fb27e52c909331761b50b0a721617eb188f0f65142bd8b093264af85daf22164587f11f2cc9984d9ce2a4cd3dcb7))
(br 181
(k 9 38 0x61d0b1b233c5b8c311625cab8cf10e2c4b993f14a61d3749c579470c12e432d5b28a4745648e88712e33c4792729e7787ba7616e42ca393b58c4dc30cef52c19e619631665cc6c8af28a4ed3d2a616e5587b867996919491154c432c55cf70da29c4b83bd2b2929087b11e5848691d21633c4587f38c3dc648cf24623c588c32a62cc8e97e13d18651c9b8cb12e2163dca291d2e67196e186608334f719686899a4e2ac294cf26227e3dca793d1664c4778cf48ca498e2162ac7185799e5145fa2610b49cd308594522653c4d87f2a249c639961554acb712723c869312be1c691953089aae7786389b0892bcd328e1de9d8294d32fc1deab97209596e658e31724ec609ee1de438528c32a65943d949312514cf03d99e6244694716e334478991ee4ec2dcd323a54c3050b17221c7795218658a1e2161962fc66a1e1eca98ab1de3dc5c8b10cb30c1de4f4a59371b2304b194710aab8a79ee216878b32dc38d3b0cb48c42cd328c10f32c2e29f98758ce32b654c598a313133c57d271de063a1665a3a1dea593b15144c33a9d9952a62e4499272467b8c147c30c38c6149b1165040ce4687b294cb10e16e5d8ab92621eb08ef0cb3342661049399665454a1612642ca09a614532c53ccd2a67b8368992c442c998af2ca43cb910b52432cab0cb304ad)
(br 171
(k 9 35 0x2dce714a3249096312638c5196718e53c43d151562c28ea565e49988f13731616e9d8a5a7a126569550ef11643d4f2c6126718a5024d3f14627a739332dc2dd630c72948509588f2dcd942c1152f24dcef2dd31044972544af90f13609739cc344c4dc1264ec588ad3bc2dc314acc896511225c4387f13e28c478d92265d88a853a1e0850fe2dcc112e1ec459211922a4528b115a24c8e9de256aa89b1c62265d84c8a90fe3645d8fa23caf05b90f2267788f2fc3bccf09989b30e23c7795f29660c579732dc5290f13b1ce5cc478ad28c9894517e4dc719ee0c9a564cc579312e651c9b8bf2dc7190f226868898449de59cb18590fa4cc5393115a23ca784da1643467a4e1c61868595d2423344aca59833362fc6791d2bea285d9ee49ca991347c26247c15e71a561b4a795b26e5b88fabe1c66487b94a22c67867a161c628a6196327626c9b90d2b61ec990e32ac47ca312b2fc93833cb743c89a4652447448c49c3fa4e30c8792331656c5597b0cd31d7915a23a60861ac231a52a6e5dc565352c62aa958ac91d5244ad3d42c5c531123514a3842cb73dc48c99a961869d833485a6647c4f8971564746192324c194478ab10231c869512824eca393309b4dc256669333dc43d3d28a19a939ce0c342c5289314633c7b94528e52c8f90e2766749197123a3045592b2bc15142c9899d13699851a9621c9d93d11651457c9715151c156408c349c2b50f2462948f8bb15e3251312b29624ca88872b653c4d861a4615aa390d26e48448c9a9922ec4c5151560a547c9b9152dc19287a1615e998f71374ec2e2a888721651d130f726647cc738ccb)
(k 8 29 0x4dd0b23a6593b14a192909f62169e9731120fe53860a1a52498832cb33dc3049310b242958448cb28ca98658f715e4ec3dd0d2423254709f14e32c6197614a7186597e14a67863893996898294c71272bc5f9a616312734c6183fa6e27c8694726228e7184c95e52c67513093a161fcc907f3dc1c6ad8af29214ccf05299e42c66ae22a2609962e50f0858ab4ac57a7e0b93ec22a484ab14e2ec214c32bc168cd2aa23c9888d1027786598d2d233c5b8fb1de1967b93f0494842ad1532a2e432c930da524ad))))))),
(br 139
(br 116
(br 138
(br 152
(k 9 28 0x959b65ec5f89f04e9a65882ac9d35c36d430b11d61566da0606e4a86995218e3e84449d17e26c26cc72b62de6b8698fa3bc275432dc3ac639f61ae6082346507b254369860af54c818bf1b630cc90d31f60c734c5c8fb1562fcb713927e6187599227251c9f89711e15e618bf1ae6d89994f1868f86da8618647c998eb2ce43ca7a6e0f22c627c618c92e42b6618eb4dc54a062de1623249587d8be2fc5c98626cb189f2ce40ca190f55c7f075af64dc318af192694c492720650cb099615a2bd352be50c694db172c99a924e2c42b53d08a26c5489d0d759c31cc916e2862345ba7653c1869b8eb1dc3ac5b8ab11e31ccb04d8f632c5b8c110a56c4f8b12a630c559812fc64cef0c943c0965b8b908d2acd329c51c9c93f23e55c9b8ab93750c4dcb09960a94ad1d1621966b94f1de1de6195333cd311a50c4b87d10a254c589b1f61a45384e9624746d84297e24436cc120615c54877aa61b62fc679922de2a46b8c132c25c578609f640c698cb16e35c2c46b9d62a69d9561d6324c305131e34c3f89f12e2a4d28910db1c40ce6d93a30462c5b8c33243ec594d33324e4b68552d230cb10c316236c28969362569722763ac5390f13633c26cd71961b66095331c93)
(k 9 35 0x17226a6daf623c4b861932126ca88d11226c578618ba286c889f12a32a6086da4e27424e9eb52594658b194218e30c58ca133c1ae508611f44d4ab89f1476749b8cb2ca5b8274b71860c7244990932042a971196285551352c62566c8aaaae594a193720654d4f08d1372058117b19655c50a3a584b90ab24455cc92c61726994b27e27c8185ca6a4ec478952aa2744fd232661b29386395e192b884e8822e2288a904d9223bc758d316e49cb898112a2bc6cb2210b474cf19615e11e5b8b289ea666389999627c32c4faaa48c9a8648fb2e4b19432063bca10ab11d12617c7d95511e48c9388912a32c9d86536c5390b0cb40c36d351de654c10c9276136254468b92fe4acc10be2664accb17e17230495ab61562485c9de276a18b730d590e22c458c174ab18e16218e34c5b8c91b275a7a4eca78cb2ca1725b55505c9a63647106510a1564f4810ba234648cb154655710819628f88f895a7618c8195f2c654c4f8cb2ca5c4b0b022ca4ec276489865b4a18cb4cc5847d061b02ac8b08a1962c88264b112b6049793b3521723891f112674b089f196594c8a3ab4843c9b1562845f88f14e56cb696319e32c2d2959ae30c778dea86256938a1b2247c3ac5b8ef19e2ad4f09d4dc2aa36d3729e3bd710fa32a5b432eb695a2544e98158424e4eab28880fe154659427585b95e4ec9a85b9de50c46cd307d214604c30f21625c850ac22c2254510b92b45c4a905095e648c10bf0cb2ac6393726636c618b9093172b0858a86175284c90c71ae36c588b93051d0fb0a73aca18ef11240c658d31b615c5f8c308532454860972182b18650ef23c2e45156539))
(br 108
(br 156
(k 8 22 0x5c9624dc658c710a302538589561625489f1431525c460a461729a97d05597a594be90d3022555908528441ccf0cb0579825c4978bf28633d3315631cb707115d3053d0b11421fc4288b2fa604a51590fa1845285ca8214ab89635842c446c7f26e23c5e8cf13e28444cab06132c548c108729e4f4b095328246c9b8cb3ac3ac65a0631c26a559f6a39aeb5a5653c8c8a924e1868993514a27aa688991921c2be75a6e14227d590c3226a9849a3613e9185b8a72368386584f98631cfb1192c65349ba820eb44c6583892620e4287b29a58c33a6611630c9992333c1625c85395633c4f9190b14346396134d6f)
(br 160
(k 8 23 0x811722fc7596f1561568d88f2ae2364982485f286465030fb16e61895aa60922dd1d0b922c8f8b696f2325ed3726e4ac7d8cb2a6b786ba3630c30c5590a2deb38b79164ec2dc578a919e1c85588b2a61569f91b2c223d4b0c310746c6990e10b32c8faae11e26e9f8c318edb83ed3f0c64b8bf06ba6e47c9d8eb26681aea25d372ce34ca191f2564cc249bf27626e5644b9632c25b84cceb41c2e4bf19e1a14dcd711f2764d499a9618663827c9d2c650ca68872662c28190b1f631d2713324e2b2e2aa626e47cb79652f6614c893d25632c8b57411942d3729e2fc889072de4ec35c6190b46cc289d9a60c34fc638cb47c58d5711d24c30a8d9194ac58c8eb22c086b8699d654c8f8af12a23c1889f17e26646ccb19e27a194c30b931c2768fa7e2164fc11e5ca6658ca18c72dc40c83a2232a30a5c98217246c2945c8822bc478b714f4fc204c158569)
(k 9 26 0x4f53d11e52891342434559230ab46c2dd5921a5b95911e46c9b95316130c1c4a697227a489d624e8584f4eb156684639420eb584ac8c32f4444958892b24f45e8a133c4ac919112368389591123650c8592711b30cb100ba488bd584c3196284fb05cac2564c110723e2e497b2227a21a75a660890eeb087d32a604ac9572965d456533246444b186523e2fc4dd4f5c48989e852a4e53cd09911625c4608cb17e48c9989f15d4dc8991f40c5c42f4810ca2645789faae12217a2e481132684ab13f2d22e45e8b7304244a90e21725889e8559d64dd4b08129e44c658fb3122bc4c8911629385c8eb2169987d89918263832ca51828d840ca508b33c639422c20772ad132e22c29b9891372c5114d44f45355318644c959910721a4288610e210a9987598262434d27075ab249c9999125e4eda10609d633c5f8d318eb884c9ae08a8d8a69628e8b88186b8a6a488bf31223c4296513a048ae2558cf16e102608a908a9e89e8e22dad08bd0a717a889910a5584309270fa25519)))
(br 133
(k 9 32 0x52c5b89e9863ec4c89f1b6324679570559129a8d313532c474a511d44c214618c91a65c833d3760434c9d0eb1a69d8878d34ac30527052a7a5b45ba4e4bc8992b13a4ec6989f2e4a98528c6a5e54c8f15620630d3710352c6659d2ca20643cabb02206ba8c3ade17269460ac62ca40ca59531722ca9b9433022ae6593b2c653d1b13d20658cb794b302ac86098d2c65bc6799d2ca2e487a9a0fe43c699632de27c7790729e1869b9132864ac9d97547420e9e9812b25344d96329e4ec54c9a8b719e184a689d13e26ca7913276d2889a4e9fac20c243c9f90330223c8d9436445344e8cb31a5950d16217235cb086b93316e274b08978d320e52c8da7633c4796513614a658b2ae20cb2ac4e93b564c0a7a1d634d4f0ab3bcb789e9f6196898699614ac4f51f2a61ae30c53cd315752c33d8327e47c8396f2c63ec899532b227a32d332568e8b288ea6632c8da1ab48758ba9ae22c4b8ad03097a8194b13633c1849e81248b2c44b95930c3ac5e95216235d1d17226e26e9e90323e4ad8115d042aba348cb29e474ac9820d33acb2842a663bc4f91f11b32c46c5499e15d4f4c096523e3f82dc9d29e9f88f84fa9e8189d91b13d55c6990325647cb15a44ac6593d49c46c46d930acaca19eab8cb4cc49c8b2a6266a18999bf1366dcd491d13e2945889715252c938c624e3165c9a626e55d810cb1a63aca185753735d0323ec6a8207f3046988728653c8989f14a2666193726a36c4b96119e2f42f49ea7e27ec088ea3e0d64fcb18bd2669d85b9ae32c4589a8558ba93f30d3726631a648d313732c4e89b40d19)
(br 103
(k 9 34 0x3528e8889610be5798f2e650ca794706189521a998811223b9932c26988f13328e4d8a593924c34d5d13921427ca3a4e56d1303e956244d703d89344c559075f44746b96e1072ac588b72da624b891128648c9394216535d1b0c70d74ac44cd313a4dc919312ba30d8112e09b5946193d1650ce31cab2b64cc5ba7e14a59cbe8af266284588a90662dc4b97a0bd0bd30cd71a64c49385b12231c9191606d6342d89caf66586ba3e17eab8998998c7474a788eade0ee53ca5ac62b2918d305f24c23cbd09ea3a282b0a3628632c45893a7a34cb993627a6b81844ea668885dd3d0b74c48ea7e1114cc5e9431125848c93529e564c493f44c46c89b02143266509310af1848988f063ae63d8309ae50446a7218e5a49e8348914c4ae9571434ac3e9411830c71363f83ba6e4353314353c44d2313125c4749c9191522b44789d102444a09231a6a588b1432466b8a1a36b2831d4b2ba53c6b89311e4351f36c49c8694b1164ac548812a62745098112e2666991f2ae2acef0a1869a4e2966dac2126b793716f4cc32d1d13d48c2c4aca1a54c49cc709346d0f)
(br 143
(k 8 28 0x9d1fc4494710a1fd4d282284a3a3a574a59b623c4389f29e26e6b95b0d358c5054301f9a67d861a460614c45494b1ec30c9d8c794e2dccc9a71126d49198b2c64989f8d754c11e618af3bc1a69884387f0ee6d94f26a224a5a2615e29c5094112623cc59961864b88b09b9ae26e618a5a822a42051911209230d5314d2a6478a093a1352e4ab85b53c14e27c6493d5b4a79f61534c46da2625e4c4cc9a6226658a140c18e284c092b16227c5b93b19630ca0a9a25c4594f20e35d0d)
(br 153
(k 9 29 0x20616703330c65a624f53723a0b94c4b888a3266389a98218240c5c8a513226c11a9897a326638988c22ce888529967584d9650c20e85e8c12dc16cef05b4ec59c368bd1721f43c8cb132254608c727626c778558cb4f4c90610bd16e2453d1822ac9a9912223bca121e0bd3ac60a0e0b6698838cb2a4838c72c65dc988a72bcbd9430b70fc2dd5f24e15610263a262221963d97f11a57c9384706910a3b9430af26c539b616e214938fe15e08d3accb10a46c5291323c1a698a1e24e2628793b2fc31c2ad312440be988bf40c4c45b8c72e432c408b79534c4c90bf3bc156ac8b72849d0c30ab17a6093b21a204ca9130364742e28e8fa4d4b194d0e217e1b861132644890d304e9723045693117a0be5597e4445384e50d2de57857a761a6c5861a4617e6389c8b29a12221dc63ae62742f8c12968995311341c30c36d3b46c2726391d1de444a10d32dc5746d91b43c2ac618c12362e2699120db2fd0304e88f43c6191332c46436e26cb723cb693b26a16f1522e54b25616c4c8d62621fcbd1071dc4355f0a144c57c5f0af29415e899b63bc5ccc32460be20e5b93b34c15226c2a8990fa1dc868a128e30c9d91d2dccb2060b65bc9a93d23a54c8891b0bd196d281912231c698ab29ceb24c2722e4ab9713bcb49651422f41427591e172988778b39a6958988aba1a2055312b4449185eab615e4e861a061a6a182248197f2c6594919862f4509432229b91b1352ac4e4648bd14215c4dcab07b2dc8d9232c6838b48989de2e44d93510227423cc915627269a260fe54c2dd0d20e2569b8ab2365f86993b15e52c8192743cb1)
(br 68
(k 8 26 0x5396113a5f8479862a415c55982284564bd0af1c430cc912f24c294b10b1196144778d317e0dc618c139a1c5394f44f4acaca26430c488992323484dc589272e2186ac9191929e9632461c4aaada2e2276b09272321a4244a11825655b0a1122309951612e23e85385853d13d2c43bd6d29e44c872962369382d8c16ec2c4c91615640c8712c61595753704fac2ba89ea3227a329394d4a684f44c93b2ca2bca72ea56c6596917e1c424865232204ac8a932a5344e4a11825c51d0649b686991)
(k 9 30 0x1390ef3ac8c93f13940cb8927119634aa82f56531a26e8794327e49d3111d34c1845091b2768883089f3249a89596523615e8185f1424ec2bc491032f4ab85c84d92e1ac2e4d70be4ec5288d14e254509d61b42b4c09372445489b8eb236684c295d272504c10699ae3049b96e0fe2dc609f626a54c9b8fb23626eaa9852da28469ae218286855a2214a1b4c90d7122304b89692ae29c4b8af1de43cbf2c4304464bd21e284648fb2a66389d82fc879a649c2fccb15636cab903103325312ba1629b8a6a9624e95898a32162868c72364e8559310a52bcab8ef27e31c2aceb24e2ae5c8a18d33ec2bc5593213650887881a621a68d93f06949c10a2bcd35dc31ca591b1723d93713124e919b60b936c348c72d22646b8a12b41364095d10e2bca597117224ea095912721e528a093215e9f8ac9425b8a59370854c4978cb23649cc90a685bceb5a4b91822f4ab8a5b1610c24d410c62d69f92714b24e6186b85c97e4ec93a0616e2064991e0713ad7116f3ec1a6818fb1d64d4648c346c1c45f85c93a2ca98a861d635c778d3236574a794b2f6a9849a462842f4294c31a63246085b0d32a46b8ad15628436a721523bcb693523648c6b8bd12243c5093b0a12dd372c42f56112e304988911312143ec5b192618b7116204214ab0b91dc2f5071421f63185a51b4ec204cb05798e3ec931271727789883c88f16c8d88708f49c46c7f0a54fceb04999646d0f13f0ab94b24e619f618c5088111643c9db1e1ae31c838bf13b36c778ab21e3ac9d0cb1b62364e8b726214a9f8c324e0b65884ea9610a9c9a62325649c8b72369b81029888a21c4c92726a2449b95325e262564a51811b64bca10eb4642fc48ae21d66082d88ca6e26e478d313649c8d98626246cb10b10a12ac479374e50329d3d))))))))
(br 136
(br 108
(br 140
(k 8 22 0x196758710f240c14e7598658cb09390aa35c5848115310e4cc3ac8f18e4dc30d6315f40c53ca70ab2c640cd71391969d84ecb189d4d4478595a43ac7198326e4aca3ac2528818811ae3ac2287114e1e5950a78fa23c5f8af0f21c4ab8a71aeb68504d716540c758a718e4884bccb18e1e44284531254c4b8711221f45f89f98615e5e95b2ca898bd14a3ad8b36a69c618af3422bab095334a6a4cc8e72b65948697d49c41c759272062fc2a97d16e1c4b696112232c4e992272282ae89d1921c4951410ea194d29752ba29ce08cb3426444a9a92d24e4c1)
(k 9 25 0x50c4dc9f92b2360c25d9035849986b9631ce938a1a9e18616eb08c71ae2fc588bb1821c82953712720662475ada38c2289d16450d571372da46c818b0abe49c871c147c2ca56c719590e74cd2b12b41c4aceb0d7114ab91f10721d9114313b28e2bd2b2ba55ca590d23e23c30ce327e10f2866193715e39c38a6657c38d0313341c38c21a658d71769594127e2668385791e7588785b92b3ac1dcad9ae23ca790349c28e4fc4389710a38c678bb20e3b8b11224ecd35348986193b1590d338c588ab12a75865a4e21c1f486a260c10e2d491e24e4aca791528e2ba8995f35c57c61a6e26eac8e317ae08c916258ca79272a646c479d92d2624b897d1aea18388256b994f246b783ea6644c348ab2642ba349620b14ccb792a1628a8ac982535910bb11a2143887508243445895164196b388f15646c9383ea5614f2dd3705a50ca394a9c82f4d70bd2ea718b114a1dc4548d1ce53c8f9910d71c45654d1a63ac1643ad610b71aca695927231c2bc8f23e58c54cd72462eca193741c93a421ae24e389a91d658c1563b8bb1222c45e8810cb2fc4fada352a78658b7a5616e9b91f17e30459075a564ec4897346c53c8f9c60e25a4c497d27244ca78e350c1ae29e8f94128646d6d0b2274605371695f4b89396d435c9b9032ae196a387113e2aeb3895a860f65f89ba2a32444c9d11338c4dd4f58535))
(br 100
(k 9 24 0x19d4e5752d25b45b49c98d0a15f4a58c692f4cc4e55327e3a85cc998cf1d5850a18ea634bb1275546a49989514219e2bc5093316eb7a9a1551de27c6796d2c2d095b57424c50cef29e31a718a148450c5d8b6a6638d3509f21a614b694d2ba4649a9391272da6347551c29a998c6a426d51f0759c61c6838a513629c6692723244c9f9431224ac40c26e3e9c653ca18cd24e44c2ed2b19953429c8f1222848c85099ead83324893b5848c92b142a389f8cb47c27d3314d1a94cc9f8a114e6250d0ab98d5a46590313349c8f93521e535312741d6a68ef143312b6898aaa57443c53a6a4346a59913541c4c4678e34e4294a69552b66a45b9352da4c4a123e29a4e5211371c68196253c5f8a709b14e7193514732d3130a16e16e9b96d3121d695aaa26a6785b91e1034c4c29531c6262c4a1e13730c48a3e36c3ac8fa0e2f49f2749a8c116225457a621749194f30a46c9b95550c6a4aa8b22aa50854d3126a53ca190357c554554c34843342dc818eb4c45dcc49552e2c297d10757ca19354e44cca792121e36d271276645b43ad5557515)
(br 76
(br 138
(k 7 23 0xa78ef05e8fa2c42ad590d2274af9d6584ad943186574352879390c321e7584dabe0fe8394127e27c5a52f071a5650d4f0d2282778fa41ca189b2be5049f8bd1621846093914223c9195eaa85847d27e504de94f0d24e53505655530c6393524420e2dcab1c623caf9432367444089d2b6504cd19d0c719a9ca6e0c3286aaa3e1862d265961246604cc93719ab6826d2b0fe23ca08b119a1c527)
(k 9 35 0x4e4cb07123666835cb121e3bc931a631c4e4a510d5045e8a688f04991e33a2565391959429d5308f2c423c4914a9c8588ca29a4091b0b14345956d063a0e43465a820ea142d289113b505b528614e30d3717a9981d6a0a665346b98114ead961058a665b49b961232162498db18e35d350186589b54e53325e1f49a8d73022942669594e162778a6ada2a6a186ba6e3b2295a1048962a084d4c10eb32c938a19862f4d0ab6585990cd13909ba725594e156ad81992214e7388c9862b4a68bd162342b685593718e285350c119a32c6b841504b08721a12949a8ad1422f40c852b325f41c54d0b21043229994e2dab28d0ab6244465812c230815e4788125646c2dd0d2ce236a1a66126918a726e4ec29d271ae5858d0b707d2bc658cd13e44c329730ee5ec9390f2be23469866a0e2946d88c8a72dd5908f684564334a720e36c8988c996d499904f88f32d4d04118632d0d0412b444c8c87938238834ca1a3244ccca6a9984cd372ba1049599929e2b49a94d31cc0869ac20e25893a2d2aa86d9430755b4b19132be184918a09ce35c77897063a7e3346b9a62c44655326e226cc88b47c086a724dc8f94a56cccb42554b09691332aa5a5b50d20941c8759131f4b29a93020c2b685b8ea13a5a4a18751a66684cccd2c44b89588f46c27cd4866a3226e8db1a26a15aa193743c32c53a062563348191312e27487a9e0eb31c274c320644c7790f5642824f90d2262943085f23e2b4d48b11591629c94f1596347791b12e40d3b0b12f4e3))
(br 143
(k 7 28 0x2de34c4cd532825d4a3a6244cc894329e4fc17e3893f614504590b792235c5b8cd22ab28cb5a44654b16943435c58aba15a1aecea9a2822668c98213a9a8b793155434c9a8488e3464b68bb1191a69f9a122a1245b98e1622f63894f1ae31cc6a422ca16f2448a95f18208a6988512e44c5d88b0e34d43e95d196b494b24227ea69c121a3c80d2638c12b64acc889d93a464908bb09d2c56929e32ca192315738c4c51321ac48488db2969b8a1)
(br 96
(k 8 21 0x40c262539d635c5e85d8aa6843ac8c8a1334348b496214316e5d850c8dad2b29752ba5349a9c105daca8c8a10899d639c7505da625888cb42ad88c8b12444dc3ac3acbb23d1913757cbd96728626e5384daa646c5a4b1a1ac68a10754849a89ba721b657c4f8a191939c30ca1ac61b65590f16e41c758565313161d45097711a504b1b1e1261b698af62725ed4d0a72c693aca0f22d2989432c41429cb4299823cdb20e1b65584999640c2ec6ba6e26e32c959864d44dd4312b12b2ecef15d2720b2a08ea2ea588ac93118e2ac4094e46d15)
(br 88
(k 9 28 0x17e989332b65340e2a18669331761a658c33c4540ca098f4c45954d2aa3bc5b95d38c4cc1c4c7902124618b72b621c1163c8ef23c4aade0e31763348a9530eb504baa6217638c5faaa0e24583d8ad19a33c3b8950ce2085f8724e871a420bf54c1e4e341c0369a88f28222c9084ea62558358999c6286a991515635d2b0d719e2a6818bf15644d4f14329e8d8186c8af615a23c40a621e48385686e2621492106953c8d80a11b35cc889517e1146448f13a4841c8b70c42dc5958f29c38c33c459421c44791323c5d92b2866248d83f83ca1aae8ab12f38c3693514e06e1e4539690daba8868322b41b44126e6685ed472de4ccb4899b9a9885284da62c08978bb12a2845faaa0922662dc7184599e26e5d8ab1a606531332142c286688246caaaca0f25d4c88a11a61840c9550821544c5812828a8a68558e334c194cd0aa1c8294d310e24c5b8ad12a23c44c672aa38c2949897619a5085d8320711a624c5691b0ca434cd1141b4a708d22cc0b520ca1c42663d871184a796f3624d45d58507b154229892865a44cc7591e092a088694a1568a85d50d064c09552bc0e2618cf0ea0ea699310478bb4c46108f38c35c2ec952561849889b1c63384c4bb2b4ae85288a94234c5685b1c6668a699d22a594719312aa2283d85d95a3685682299e3c82fd031d639caf8ef0ce34c8b1a539)
(k 9 26 0x38c38c999153ac8193b1162ac2ecdb19e2423e8909433342dc870bb44c528a795522a4c4819130324acb295e5741a441d5308aa62a194b2cacc83c8e72b6a685d97a24e26c719351563bc5b9470722be32c938a9a8e1dc679130be1ce1ec9b1d431c739160c70be29cb71ce33caaaca0a531c8709899e5781644398e33c578a56a42ac184cf1f42ec468638ab0a52ec1c96527e51c611241d4578b28a50e22b4cf1de3486384c56533ca793b1d66d8b7833d31594d49ae13f36c9382699e1765595f3343acac831cb726c348e715e3344dc3ad3157c38d350d719aa18679de8a827ce326651cb795315623c2ac8b18e262ac97a9c8aa8a516d4cc869130b6a8226c5552b30c5e84111658415a2ac4790d13e6181b98e2fc668b68ef1a62545694a085294291162f5310fa1865382fd3109897e2c90d2aa25423c9d08f29c4d84295e1041a4a12c213b50475a0e22a284638f2ac83496d09d18e56d5953427c1ae8a8cf0fa2fd7b4d42b4838558a18ab595412d24ecad4ccc297d1ae4342b5610815744cd3505597ea388716536c33c2049d27cb784c4a0a662746d9c60692744588721a51c5595e1c61a65f94a0cf13338c4fc8f0f65f8eb1ae36c750a08a52c253c5f93a1c43ad310a538c538d704ea829b93528e21cc70e30d7574bd46491)))))))
(br 140
(br 96
(br 108
(k 7 19 0x1cea28b91dc39c8f17e17e7b92b0912bc2fc7ba86192224290f743440d1f0372dc17e4f82144f9725588a0bb39d070ab20e6384499615e2dc428bf20613e5e8bb1966b82ec8115e4a8214932862ec318819332ac144c32c212221c3906510ac48488ab16c515210c32720caa2961154204ab8852724f49b95d2242046190d2542144097a12a65883903324a7)
(br 158
(k 8 23 0x85a26316b397733249cb7a661729a847aa648c52d3727e1651864797729e49d2f1334ec59c5fa060a74cc5c93b186a282a8a932c0a42a55d132325390db0752165c87b8b65642e54119670464a861d61cea28bb1ee4e4b795326e684c894109232c578c74744e4659432165048189125e49c579ae08f1cea19332de3bc9b8a998e48c979570db3dc6589ba065051f1a53325ac6598d23e3dcc89592726243a8c48290726182da822ca0c8c791632531)
(br 178
(k 8 25 0x618eb09b514578db14741c6597652c638738478738b62e4b792b03257ceb1074dca189b95e1c455c7398620eb1857c4f8c32ba7591d17e1fc4494543441c7398e11e2bc619b62823ad2f4cc4c4a290710721d1f1411072c64ac918bf1b63425d93b28a2b4b92c231cc49314e4246a386313227ca590315e4345c89108f9766d8c71ce30c759ae1434cc6b9572ba32cb184fa3a26e618998933ac21acf9034ec4757f29e2ae958a192b47c4cd2f42c3f94f25e05a4795b13e758bf0eb32c16cdb0ea17e4887588f54c8f8bb0cb50c115231311368184c46d90326cb591f1324bd630a19610be18c9b04a32c739030ea15648a4e29e2962d91d2720b6988bb03229caf0db04d26c7113342c49c7591d21c1d4558a72461563ad2b10e1ce8585597e47c17e4986326c5147597617642c512e4f7)
(k 9 25 0x2629987ba824d4a29752625148991e9c847a5e256b0907099aae858c71312824d4e70722ae4c4bb09a88939c5b93711626ca285b992a187782ac5b91eaba8e0ab564a093523a30c9888128a31ccb0648ad9562dc8e90b28a2b4549353342ed311222c8a297a28a2f48e9312722dca09ae1752c25646b91e29ea28caa4206199a35c8f1645d4a289a2b2a083a87213223d0b0bd29665535141112ad91d684b38579572c256c8e9b128e42c4088e8b94ed0d098aea41c6390d312654475452866151f2ba28a50c7b845186172514adac255c7392f2d22868e90b07391232cab8a7a5642c3dc738b92ae41c85a8628a9dab22163bc214eb23a4ec73a822ae39c266b78a75d53113118b26e4c5592822664c5750f71963acb494b2165749dac28183a94135c20ea29571ee2bc819852425a4a089ba628f82ac475372de52c47991564859c1342664c4898826d1d3dcb7ac22b255d6713328eb48d70a0a66c2850d7524630c5e93b28e5052113747c50423cac8c5b2252ca39c13525fcb59772d2664898a74cc978d723eae85c823ceb26215a5c91f1ae4085b8e22ae4486b8a71564cc738f72f40dc47cf714e4888f90b266266558db16e61a8a2686591f2863249d97315d28a7b8a298617691858d411b632c54899276998af04b9ee35c5c8cd176988a0b0a5f44c5694358d))))
(br 108
(k 9 34 0x5ac6b8e70eb2ac35d0b17624e678f70c30bb27c538a913d294e30119d6a78295610e3245130ab2ac478eb18e33c504e30c31d6b8923294b289713e194504453121ae4e83104f85c9d638d4114410aa097a1e4408759ee1ae85847965216a78272b08f6b58409711c415f1f49989f4e4388ab12e205451922822e4a298117e29c514e32a4272718f71562bc7593d1922a46b8a71728e89f89597e23c9e8b0a7252ca78712760faba91f14548cb89212862e2998718c597242c8f971192484c32be2bc93895a3a33d57165038cc30d335c57aea2e45d8938d75748f8d091f31a9d89397e2ba5ea8209d5857d0f25a42e53527a0fa185890c318b3ac1f4d717e29d7119224e53c9d8a793b5d4ce95215d2e47123a9796e0d22ba2ba2e247aea47cbe8185412869e8aba8a0929a9691232424ed8116911e6b8484855ac1a455c40c8f286a0a720159023594f2be1021020a48523c5789d58410a574618692165146113ace94a0d25f8a08ca0c214a4f4810ee2bc8e865052538a2840a4223c791391865b43a85d05d8af13e2743c94a2140ac210621043aac24748906394a18e2bc8f17e2ac998310822148691f2542164eca192738aa09712da2fc504ab0ab1a48e91315e5498908198635c5b8e218616e7584095240c8593b2262bc308858f720638c4f89d0a21643a94a2422bd4321a474c90a9114cb13b0baa82718cb15334c898ba9261c6ab85d9ce64433aa2aba13ac484fd5d4bc605230bd0e314719638c7593b504a511218e4a8450e327c085130b92c65f4c79131962244aaca29c388e72469c8c893933c5d4739450854e4228e0a766a4b48a733a44d330b7a7264834c34ceb4fca18295755045d4af0634dc504ba8cb4e4505330d748c172a29c62c264a4219e324529394f507)
(br 100
(k 9 26 0xac849cac93327e54c40a621f4cc8611d49a95d1615144c5710cb0e4204a9065a1654c4f88525e1b45795911e604214c30c5592b65ac1c99b35a62497aea4d4a29814c44d599029e98aea575575c45393a16123e33c53a964fd0705296f23ad08978b90c31d47127e54ca1871a0e342a389f0752dc2e5450756044a9311525753917a09254cbe84bd712be54cab8bd2ba9c89d3522e227424b1266483a7a21604f9025b88f55c638719524fc6850724e2bc999030cb47c2754307d0c30e2b08ea02e5571965b89b2263345295942c838af13e30c1515927a4285c98d4bc6744bda128a605391672f41893228a4746687f21a2e4579bd0322148385f8af08e8c227c3ac4bc6138c23d53186b09894e440851d3928acc98d1452742155d0414f4ac91204e93e5dca98c35f4c28a38baa5e4dc9d89393b50c6dac26a4274b09756242aebab4225e30c3933229c41c978ba2de49c7594b3026149d99636a3ac3e981157274c69952ee6146694f5c427c4cd2f14f41c9d8b74e41f4bd0cb3424eca199931a13c538b90ba12e448351614e4b389317a5dca983e872a291f17514f28638c8532a29c2e89517a4e5311450e34bc85806e44a0e99847ace4fc9d91f262b68275610fa2f4448a506a5d49ca6a908474388852c29f90d3625c47b93128649c5c53320651491)
(br 92
(k 9 30 0x13316110e4ca8e58c389b13125a4c895d0d318e3bce31331341e4449760855043a9ee9c8b2a160c359491922137584a090247c4ac9992726ec6814e4c8af11e2ec7ba7256c7398d21647c9996d2ba55d6b2b20a90931b6309cd32a5049b8ab5945289cac22cad093523e5b53104490226a34a4223e286999413421d4448bb1c621c859371229e84984ecb68f724c939575048e893a624fc3dc9ea7213124c85ad227a27298ad6038aba4dd41294342a08af13323d2109e933272c8afa242504ae8a0a7a9a8758adaca27231ce315e3dd614bc14e3a8f760411e6184d5415745d97d24209f24c4d5431ce568a095e5aca39232b26049d0219261652825590a126c09230f713338c6ba860b28c2605572643dcad0932864fc268852624dc93ac22663ac3f8d326e21ca71571d6474af1311c64cd3b099045042b289f1611446184992b504578558a72f438c63a760e29e824d4115e64442847aba5f4b4a669c8778bd1d634c429372962567b93342c2bc4e8ac90a42cca98d28a2f52109894e17eab92128227c1fc9315223c2a4cd2162164585f90b2742f4811ae2bc7710b1b635c698c32428f8c593b28657c5794f0e33dc58d3324e5a48e8a70e34c48f8b0a4235e5953d4bcb706989caca1d4428eb18e2bc5fac25742ad330af4f4d0847b0210b1614dd452464bc1c53915e4cc7d071b6a9f848a1a28a6b89e8698ad17a48a3e1224744395726e4f455d816342c227e5ba6a4e83bc9f88f5849c92f13e104348af23e39cbb0930ea266b298d11e2b62bc9d0762ec7389d97e28a6b8aba8e36c4ccab91d13e53c6d9830ea2151f08f9812746d8ab09d18d3f0bb1ce42c9b1335cc26e4eaa61a62ed3910b50c13b4e47d23e4fca19c62964ecc698923e6053d5042dc5599d17a5f4b495903497a449730ea614675351334e46d5610611de31d570a50d25849d0850bb42ce748507)
(br 144
(k 0 0 0x0)
(br 76
(k 9 28 0x1ee2ae26a53ccb27627c8184097aa29591654744ac838d708132c9191d0a54f41c47b97a27e8f86595213e4fc58d1f17a2a4d30ab40d8101e43099631c478bd0e2a295a0e25781ee5e8d723ec88a50ca39c868e313e2acb08390c21d45389d244604718852ba40c6591d24649cac93323e4f4c300ccad1521f452875342224658b764427eb08cb23e2a4a593327a9aa5e0619c64dca51a629cb28d72a627ce89810fa4740e2659371de21c3687f2a627c8691d1ae1f4b29122f539061a5e18e9f92720647cc68af28651c2665288b1a659ca18850fa4749b8ef13e35d3908f2f454897a7a15e7b8699ae8f8af2ae58c2496136223c9b92b2660c29794327213a5492727a0a294a3f8932542bcf713d31a8e8478252f42f49b1392b4b7052aea5145589d8d71d6342a28c23629e985312362c689f2ca0a555cc593d09d2aca912b1ee49c6b9472bc15e83883b1ad4818c4786d10225449ab235c389450c44bc9b90b5b42951d13b1574d49bb0211e27c5792729e50c2dc8726e35c8ea720c214a3496d2725681253d1525e996a0817555ccb0621f4ad8c725e09d4cc819276c406927461624d48abb221aed09592da23ec085b89b51430c639c6175184ad1754e448a8229cb59b511241ccd)
(k 9 27 0xcb17e21c4d85f8989d644c2dcaf0bf10b1ee514cb126528e713612a5585f97611e2ac5b8621b81886990a3e8a71411142946585f9362ec4390228a28a1967593b17e2ed41226334cea0e4e8350ab11e26c144cb1741f455a7214317528aa08a099e29c2dc32cf74c49d20e4e46d95a33a3ace32ee474be8858e3514a98e721a0812dcd88871af504ab0b72825796d55c2054314127e9795d0810b71c49d11d12f34c3accb1311144aaca0eb38c868651ee0ba2289894132d3917608f4c44bc812a62626793517e5f466865ada5687585699a08f19aba9961364089527221c3e8a51a44e4c896d1d64fcbe95d0d20e2c68cd1762722e8ad33a838c22622b4bd0ad0bd15625e678d310ab29221714bc759572761048e95908f18b5c4b296e2faa18a70c25142fc5692209d2b45912f11d50d6711d2765151f14b282d082f49128a28275a0e11e9c8a083fa7227e48b0215627211e979c62dc51d71282156ac94338a19ea99450ab20454cd89692b4282d892f0812dc9d1530b7274a70321362dc9f94317e54c5e88a98a7a13a2045d90d1562f42944889313e2ac5688119e49c5d8bd23ca287d2b241c89)))))))
(br 144
(br 108
(k 9 30 0xb71452b22dc64c9d2da474a0986176c28a10972e458867832c4798658c608319ae4489d97e2a63298517313b19eb09412b2a189a95939c2dcb6855ab29986b9452de5aca995f19e22caca4609d162618284284a72a6ce88b1121c4558bf17a2c461a3a50419265ada16e9a88d9722b2d093338d3732e8e97713e58c5c92f2c225c528c118652c5793328262c47865ada2da7395f19e43c770975341727184996e3ad4f0b934c30c5c8cf2a623c528e72662bc9d8bf1ee614514e3157332a0a3e186204498b927e3049996b2721422e51d24617e8d8ab15e584759276441ee195432466843d87726e2863dc619372da47832c9798625e208268f65fca78810ca276a998504158c54c2b0cb48cab8ab95f50d5b0ca94334232c3493b282609752ae8a850cc34e4698538224a78eb57c9aab68d865860a2a4dc6992f2bc5b4584ac999312504b6993116614c194b57c20893ac6126ab8658ca1724bd0b13746ca98a7a462369cade2ae3051f13711b50ce33ec53c3d94127210c4988726e3ec8d8850e2304998bf1ce38c29a5289f14229a564a086990e2c24596e1a69c8a71592bc126529f616e4285b91e14e738bf0a51ce246429761266097210e48cad8712e64dc7193317e304648a296e6582e4b699f12662c389c642c5385d90e29450ce70e353c5f8cf0e316e658534b934c34caf47414a4997d1426a44089f13a67464cb1a5e5bc578a2996139294c70bb15b50d3f10b46c6746995321631850d0b1a6b08a1a466b87195f0e342ca391b15f4fca58a795919657d7307f4dc2dd7b0cb14e2be3f8af5b452c5848d26e5ec5da72216a983587d142304389392169982f49715e4e45396d139216528951672c4d33ad07)
(br 100
(k 9 26 0x65c4798e3acaf9470eb3bc6d8224932f49a82155726a8584799e838c306d91e474a793528a3dc6197e1d69882b6668b92aa21c778eb41c26d3726a4c4e30bd6a436c758779c610a558c32621f69388b26a26d730998e31f641c858f729e36c8f1164d51f0cea8614f5cd3928a6a4c793546c29a5ecba8e09892f69ca0e29ab68578ba5146191f26a4c5810af0ee4dc5553913915e5354313e42c4991f6149d82ec61aae4cc63877a762f4438f71b60f72f49d9d610e25453a3e10a1560ef1a4559071ee53c7591e24c4d912578a19330ef48c8d90b1d636ca13042167587d849a5e2bc634eb2ec5384e98e4ec29cbf0c136c4bd3910b1ee4dd1b1072724bccf1371de4fcab9390ba4ec8d85ca865148e9352627187d91b2722b66093b26e16cc798131a5cc57986b08988ab89c9c6a19352de52c2bd3311d2ec33d272be22a5b4af9273ac2ec585273ec24cf70a193349d2f0eb13326cafa0e09750d0b0e347ccb0e325e304998a123e0ea28461a9a4d447d0b28a36ac28d09272ae53d5515715f47c578cf28e3dc8393318960c665a914d5a4ac84293323e41d0b061aae108a710218c9d0e319a2e43b84129a2049b90727c6351d0a111b1723a96928a2fc718792ea1422e49d0da58824c40b1a2e49c97a12728426c57a6212a6189d30a2c42042d1596544386a5750c28e84e99a23e4bc839a930a1d498972156272654b95a41249c8b91829a89c84a98e27441454b7)
(br 92
(br 156
(k 7 20 0x3063bcc28c096954cb39b52d22f4aba0e2d244a8e26eaa94114129a998aa96730abe8fb0478c153cf70a3ad2704a793b23a6c4a2a863025147ba621123bc1d5a115e294c08d0a6229a838bd142c883a8b71421346088528a28ed08cca622f49b9555642acac8db2aa4bc304b70c233a2f5a112f2c43ec1f50750420e5ea6e16e37aaca6217a2c4448bb28e1e41488f15629c619993826949d95a3229aa2a28e34a8a9810f222a5096f17a4ed61)
(br 172
(k 7 20 0x53c578db1a648d072624ec448c793129ab08988fb6346358110738c534609de07da2a5b9071b6684b68ef186535571354dc1822fa429452da16eceaae34c214af08a98222c5b8af29ab98da94aa187d9071de3ac6694d1c636ca113708941ca782493e54caa9310d25049d14313314223d070893ec7b89a88a2869b87d060a1642842ada1deaa8a526230ce7085161454bd)
(k 9 31 0x46c938a28b6abe63cc195328e5ac57ceb26649cc897d13a5689a95e31ea0856877136989c5142236738578bf1362843a982135514be92323a284738c141cc298118116e4c49789b15a48cbd88903496b156568db14a1d4c0ada5f42ed9130a0d741ce72360d22ac504e730441ca153449c50c83ac651c918f71d6644a091d09f4c4d2993155614b591b302b984d51531a07b92642a3a286ca86091227cc094d58414141c478c30fa694e310e2ec7b88fa6636cd292331a4ec4d93713b46c5795a2841c9155b413a56ad615e674ef04d8a50f22843e8db0ad204a2ada0e43a89d2fa7d81c4beb62c88b711b15ac28c109d9f6284578e709a1ce838bb2662da0e317654d6d2668398d07723c6d8f71821351f0450c15043915b2664ed2308f89f2d65bc739332c47b8adb1a49ca08af18248cc2b320d2be8b69121ce5056708fb1a5f4b39812e6285915340ee30458c85a5e54cb58d347c4d89996e29a7d9810bb46c4cd37056a3e7188fa2aaa8224fb1c64d49b860ae6b0b5255c1a92662745e94715e4ecbe9a501a9a95a33a08f95a4ecd31ae1c635cb711e19a5d8149860e2068a596b1ecb15342dc3914d21414755429302694478b733a53c1c8a50e21d4beb6a304c898504585553311485a9a0455351f14f28ee89b514d6441151d133714ad97d30a5b58d1554546348a96d2be4fca389d35a554568690c150c1c5354c422a5b89f0751b62b4da88a08a1fcab0b725c5282697a2ec44ac208f93128eaa85896e0e460b3a09ac69c511d584de99109893b2dca994b1128a97b1154d435c75a0eca8a685348127cb59bd32235c47d551125ec4bc8fa9e2aaadb420ad15e2ec932ae4ec738838ea20ec08588ad47c5e8d394f2141f6a7a2aa08455612aa4d41c87da360854bda11f569)))
(br 78
(k 7 25 0x142164624cb1f60b7284578bf50c2dd2f1121961ce23c6787d13625c4f8872ec538658cf2d2578bf16e584698624a11e46b8a541c41cc484b2464d4b084128a4c43e8db10a1643c8a518e30c658b71c42ec2123629e36c75b523486108a26c618850925dcab87927649c988cb15e144208592c25140e23488126a5842c8413321e4a2931674ad)
(br 48
(k 7 24 0x1350a719e988f713138c6785b95e41caa8aaa660e22ad850691c66996220e148a78b10a11a51503493115ada879092534a2955104e081a51564463c528d711e2b45dac22f66586b8529961546d88502a2345e9129c8cd0b247cc6881)
(br 96
(k 8 23 0x41cc326646caa8a1a6e474e68290bd5845855b0ef0fb3acf70bd51c890896a4a08448b24c450c21432aa18fb27644899a62614b08448ef3dc2669d8eaac8778db51c5b90b282c681d4591b129e4487132235da113520e5891f09a95654c8594d28621650cfb0b5aa68f8750ab50436c4c4ab16e4d45bd411641562cb4233abe96114126a20ea19732764cd1b15931d690618890bb1a46d8e72761f61149d956262328aa8b20b2639855641491f26e5051514f1750290149867d8cb5c49d9354544c4a68ea08a5388a8a21714558928a2624dc665555644cc23d151ee22a9886528aa18674aaa2a3aca396911629c2896128a2c2ac87541c0d28a93b2ae2eca69452c2e68454568d2a089b95528ad085c53126a554ba88930a588428a123616210c2c49307f2845d88d1a42c8c895950426c1dc6919650c3898622a5386d1160b22b5a103539)
(k 9 27 0xac8a51249985741c978550ea5c48d8690cd2f43e8a512a06923c8d0ea83857ae246c6383a87b1b60646b82517a27cb70bb2b423c55022ae25646d8b717a368718ad22c1ce67b129c89706a2b23c94d07919a388448691890cd112719261265582bc7123c1084986a15624883875aaa4d54713533a55438d4505420eb699d22a2bd2306d19a5083f8af12e1b43c8350e40a14d4ad246154a094724e474068356642b53126e0d26c42ac9bb0a534679151ee0d2a78c2912302aa83488a30ab59310e309b3dc998af24e47830aa694541c4694323633ab88b8a62064b48a71121e54709309323d410669429a8b98729c85d89ca3630cca94a11e0f27190712e2bc5d5370320ee8d9990650e41491f062284b72c423c22a63ab218e7191b15a7446d8cd31242850c999122167d8930ab1044dd070f22b426d1b18e2b21a45588d38c1569ca620cf50d8923e6581121c4931311241c87914ab494514548c4ecb726ec6813e588ab0fa26c4599a25ccc8db0ea29c8d83897a0e45d4bf2c20ad2c225c2e937224bb10b32c638b70569a649ce68973621144a8872c2294c685d34231c658f2214810cf31211eac8db16e35c4587914a20459)))))))
(br 152
(br 96
(br 138
(k 8 26 0x2e41e4b88db2862c608ab29722aa8185cb320eab0b121722e2ab8ca1612065c9021f66393317230c8188a4ec4890f2663bc2bc5b2ea5ac5f8e704d9722a4db0320bf40c62ce7186244b58ef1b64ec999992ac2ac43cb929c31e22ade1864cc2d98e1ee36c818bb18664ab20e71de97b522ae26c55d031274cc638bb2c250ccb00ea5cb163258925e54c63961266152658811c4324505430af2e53701485a6641a53d3522c44cc624c7554595590ca04518e29c5d93d0fec4822b325c8c48c498e64822a6e07755447b2211a0721f6b888ab085cd892de6d4d69a92a6674a79431de4dc5b8393824cccc991192e685586917a1e4a1826942584468f75d539)
(br 88
(k 7 18 0x28a15e3255713d16b514a3877a6627a81ad22d2d283bd1f27a3dc9996524651d531031032d2abaea14524c9185baca4749a8f719251ca097550c3ac1aea2ad251c91b321923ac9989b4dc192d4a1a1d65791e35c5b8bb1221e4a08e71f630c2a9650ea2b42bc955341a42a4930af26e2ca559451ce35c39cc3099acab484daaa2283c91608d1571e4538bf5c4c88a923a4ecbaa1a1525d8c927a25539)
(br 158
(k 8 25 0x12e17a388a10dc458d2902142cc85d986514538999221b626c5b8a72662a4634bd036a72634ab2ca1924080dd4d6942a42dcf766455ca29760da2f42e8652762042558d2ca40cccac214854d4d24e29c9f96533208f63440ade2f4a2b62312a98ab1566496e3bc568954e49a84915228a3dc650a92041a5910296344ccb2b6211e325550eb0a12ec4a93912e2049d96533240cd8ac21864d4c716c3a89994518631cd290327e594cca3e14516c5396f186194a68c72c2324790c68ef53497927286a0859439d5726a5544d96b27e2dc61b1231a999d927215628429116514b081914e204b910f03740c53461a661ee7d96511649ca08c927e29c9cab205493962c9987116ccc90f0bb14e24475943514694c72de2e440c97a3e32569)
(k 9 23 0x18d0930451b51a4752862aea987b98e654b0ab222c148d284da3aab9432664342ec4ccf75341b64990343cb4b1a4d49f97203a9762e58d0b22482dcb917617226cb4a663c85c83ac61a1e5d45d85b1434cc26d03634a70bb49c39d450c31b61d4b490327e4d51f087933635a92722a45a4d293f3b214e535891714e447c4e44524643c818751ae654a094d51c29d5909b5ac5ac9c98914e136818750c665863a5e5840eb4e48194e535971031f635c73a8614e15b5a54515340cb79a92c22c69c89ca6e0cb50c81a661528f8999372c26245a5471370955f1895342dc6c55f1d4bb0a71334e5270a1ac61746585b2825849797528a4e44e48d05786e2447589718e11aaf8bf13e4bc69048c9b2dc3a85849792b6244ac638cb27e9c95615926c47b1a2f62dc388db0925789c95a1724b88691a1564f85c9270e250440897514564e71142461365b8db2a640d8912a2444094128ea68126c788a57c5f8cb17640c7394324e5382ac296a458c4d85710254c38855b5232c4789f0b939c9c8a71b6549eeb289984ed7526e53ca68ea19a4d8c49592c24749a94d37a5d4958bf56c1d51f1a551c56499a4e4fc1de999952064fd6928a4e4c9))))
(br 100
(k 9 28 0x7781fcfb1dc7b9732d629c8a8c719e0f7334618c727e7190f0779c62ec4f90f1ee454409370fe758af8af53c38c67a8627e43cbf1b10752942f9162f438cab1021163b8b492e07517d030971e43dcfb5dc38ceb12612638ca18af4bc25e274a186e5a45f8573122bc390550c623c498811525385792f44c18c389861c60936250f2063acb487928e4cc9b17b2d21eeaba3a2861049393e097302528eb0372144d8bd10230c6c49d0f25a44d0388879d62729b871ade4d4370af29c2bcc30f249d1504e89393e8a93d13d33c9c8772c21265f89ba3a206558c4a261421c84e89a1563a8f714e13a27a584a114e25c2e87121a22caf26a24e6188a658a283dc9991312640c6186314e43c9d28a0823c96d16d26ab487132c9c91d1f4ca8214e315628455c5888b26c514a19f612a9c85f8ab4cc284cf0c35cc30d270ab3dc4dc71a7622a6590f03f1621249781bb8a1e4b489b15616143c9d169164458ab8cb30c4a88e90f6c4eb05f19a07e7191d2a426c558a711e514154a12f40561fc26d1d2143accd13328453830c85274284538ea19a25c5089d2c4604ab2e40c44e826c752c4368a90752846589f0cb1dc1dcc3156578718930c6284c0875127266214c31f4b7)
(br 101
(k 0 0 0x0)
(br 92
(br 91
(k 9 26 0x2f450d5b30e188ab085284cc8062b2ab2548ac851186ec8c68c22b222a2ad5708b29a1dc7f0c266c0c8a7204584ad14d4bc5355528a2aa8f8a2b021c41c6ab88b1ae4ec758fb12f43c3aca70e35846189d28636c579450d328a99ad21b127e5555725e0e27588ab0247c308a1a6653447cc0b322c2a28cca4ea08594c715e36c31d1d15729a6692f0e27b8ca81f6afad247cad302534509626d92321e5ac6b8879a63ac4297315b4fca19272761b624e6b8ef1363ec3e95e2ac47c2bd271de43c588fb13e2ac7512f2f44fd6313b15e3ec959431b68a84e8eb22a63ca70930933ec958ab1b67b8ab8ab16236c5f9430e234c4b87f38c2823f89faae43cac8aba9a084b48e314e8e8a690f1431c6ab92f2858911f27e302a2855a669b8194fb1653aca683f9ee2fc4d9451231a61587da5e1ee8e83fab22462c53d156126454c30eb1869b863c619d64dca71371de998478229ee6d84dc850ea24c2884513e1c4588db38d39)
(k 9 31 0xbb075130c33ac81a7a3dc4086b9031863b863a9e1d61268195e3ec36236c5589f10a5ad650758e71eeaf8db17a06936ce3024d4d57d5b1450b14e56b0a94d58928e29a3dd9914e29a15f535892c2204595bd2827446258d31e694a38ccbb229d6d14527a7188f17e4eca78a2ab6162a385fad62056509ca8a3f94132a634cc93507bb12b696121e40da10d32de25c31c69b1658c9ea3e1614e4ab9410a0aae43d6334263c538ab45438c3ad3d1396843ad151391245887713d1ce44c8f8f727e3f90f1035142be9c8e32461526d9bd24e0e28a93555ca38739225b4b098d102654a0aaa07b4543887f23e3dc5d8e72bc1451b6a688521e30c9a9412c249c9f9150c64ec8196b6243dc4b8bb0c62a43f93b684aa89f15e4e834ab28d250c1c8b1102294e289128231ec696d14e274caa661332ca0d26d8e20641091f14e2ec1c86dac6176bf86d93a2444cd41099a86594b138a13e9a87196f2b647c5db121a750caf8c755c50caf0499b643c9f98328a2acb795b14e2ec27c9d23e4cd8b0450454e56b1411022ac50cdb2be2756111563d690d715e40cec98b2725a47d89e9ce29a408a28af47c39cad9151024ec818962be4f8b194a3dc718ab4bcad0eb18d32a5544e94f2ca272af9a5246764535a12c229aa0887a5e568ef3029b959))
(k 8 21 0x11e27c4a88d0bb194734309a61a6388e30d3186458478f217652a7224428a3cb2a12625c6693a1764547d88b19a2f4810a3ac6a086b8bd19e30c186498f22ac5d8af834b661b47d9c514e2ac4695a08f15234c934e4152498e31865b4778d334a275a10d306917524cd28a71c64e4468ab5a4209c534249c390eb4dc23c388eb1761243385497e35c6197b24ec7835c66a7233d4d4bc4bc1c46791f28e5148a8ab654af8a711611424a6a32a28aab93b08f3347901a065390522544b88b195274408668d317e5489d83b9c6248669391ae26c6184d14d1150d0a9169186ab94d47c0f29c8a513653454b324dc23c6b89b27e43c998eb1860a4498618a90e44e96910d34caf0d7284b7)))))
(br 156
(br 96
(br 123
(k 8 22 0x14515e50c649631ce53cab93b0b61453ec658bf13339ca78c913e668479b227663851465a664aca78db1f675808686ace49d1d0fb54c5145152316f3aca989f1de4348e97616e5c8514fb1de2fc5381908a16c9d963127246958b3a3a3349a9412c253cab02ad354ac2c85ba3a3ec5786692b1b2868758cd2a453c9e8ae0cd4349ea8604da7a7593317e434b191e25615e3645695f3ec9e87713e39c5f8bb1412a455972498558d919619a50d450cb3ac4351d13d26c4f4c709b2465cc9e85b2861c4638c92c62866c9f6136276759de15e2fc478ef286998c61725143f8d918e57c53c9b19654c554ef21c4749e8872ee58cd491b11a4d49d92708536503)
(br 108
(k 7 24 0x28a5b88391d153266505371ae49ca7849a5675832a4607f2dcaf86b90a53d1b13d18649ce70e7047a6e61a862f653cab0d72fc35cc70eb1262ec3acd744c3accb0bf14e5ecaf89512622c4689f08d4dd030af8c730c44a869b8ab1fcc785b2e654c9d87b0ee40c4994e22c508710a10224478feac932254498712bc49cd48eb44c29d471431426b8b13ec226a28759569a82dcab0b727c168a70aa1ce2ac3488a4d4215610e20a4579410ca144b9)
(br 138
(k 7 24 0x1f62ac9a8b727a21c2e50713e29c474bf186112658e714724630a4f453a669b8ac8c33bc5842e55927a32c6514353c0dd3b02b8b92ec6d9ae2668183189b8a14cca18c32aa5849d90316c40c50d3729e4ec83aa61f61626b8cb1ce6249a8cd27640cb1a3613718653c7dac6266a191e2b22463248393715646ca98fe1868e9330db24c3894f2764d4c7)
(k 9 31 0x28a0a4891351623bc992e2176348c70cb1ce29ca19531ae2b2479572c246c55d1324623cab97a52ca99431ce24c8d85d99249c438715140d2aea062ae684739622bc514938691ae4c85f85591b29ca991316240ca1a3a31c29c7795524e4dc49d1b0ca48ca188f22635c34ae69e82653d2e4112d099a20614e10357d371522dc8d94d0e22853d2c641c4f54309ea8a5752306ba8a474ac93b11a58ca6871286498b899a1325c84d98e19a5c4b10b90d2aaaca0bb1b627c5b93b2c224c2acc311a4d55918e50c5791b39a0872eca19630e26d45b9721868e8b119a3a826847418e9b8cb12640c31c5b264a715e23a5082d0aa142348ad4f4b194d11a1c41a4b10469762b57102ed5d0522653d0a147423ca721a548e096114e154ac99d21a6488d8b3956324268b113531c5088d15d2ec3490d0e458458431c6493223ca70aa1a432571322186d086509a2caae81a4c924c644b10e258c86b0610a5c82c99a068558498a19b63ecbb09b976758c71de53c588b8a1a26e8185c95923a5146390d44c451452ca4f42c5a905087539c3493d1a92c48689585da4e2be2c4a726a44cb29d60fe2fcdb04f9d62aa61a0625644c2c4c314e2fc2ece73bd5d08699a578684851628e829a3a93d19a16e36c91a6e1c454865574b9143332645b512b1b61268989f2063bc539072861b632cbd8ef28618636d0d16c3bc9e9920ea534b91c113d57ca18db1de9b9321625642dc9a8ef1b640c8985da0e1c4594931a12c4aab3a26e5c5431b52565545e8ad14e26c818cb1b6c8838a1a22824eb2847ad246c63865171615c12aa2e22dc66b6a1650895c4b795324e2bcbb1374744d49906955416c9311d534b1b320d25c8e0992434294cc23c4cd43172165665550a18b94cc5912b6846b9031f61b6514ba9712b29b94f21a58541))))
(br 108
(br 88
(k 7 21 0x184a294d2ca038a0e6988f07118450b0250c9a8508a52dc23569075916ae85b9322ce8394726a6b8fb1561767592f05091a5b91307b27a6848994330cb48a1aba1424749908f1a40c2838a116e29cb905b8c223cc88f72263ecb49a90f650c1853d2947f0294b941c35cb717e2549a8995046045b85b9722ca9396928244ca19350b934c23ca51565784587113d286478e31f61f6a78469d62bc89ae21817345b861132114a288d282294a9)
(br 40
(k 7 30 0xb71a650cb90a558c8195328646c6591d04794a71883a666142285b93e53443a821891f499141455910718bb2944c8c2069a9e53454967286c88b92fa294af14305b4acd2981704206a19714dc8985ba7a3244759d14e224d490d)
(br 80
(k 8 24 0x19635cab2c654c3dce30d750c2bd1313d40c5c4fb0cb2a42bd07023ccb29e234b72464fcaf89f2b22bceb12619e4585b8fe19628a4dc9193338ceb15e15e6596e4d4af89311e49c1d65b98914e49c9a92b2ac899031892266788d9f613746c5c48d35cbb0528f640c4988723623c7188910a27c5387128a19c3f93211b2ec528d739c24e3194f0fe0d61fd3511e1c448cb707f11a35d070a523a7185bae263823d9d0ea214938b8a7a4ec839c131224ed089ab0226a8988d9d61c4214a912b2dc6845ecafa6e50d1d049a3a44c308890ea49c47a1a23a2c2a1b0a6483a85b98923616e978d722640c6390a2ec5788391e0427d84793e1842947d07539c1fc8b05524cb9)
(k 9 35 0x3222a412a559321c6a18a18a6b22618619ae07f0ca2ac6393226e6b88b2dc514718ab51c5f84293707510a8397214a9a822cb911e39c2486517e33c5e8931962344c852829c55932ce87d0aa2ec4a8b9093ad658d2f276b78952ee28252cd30aa57c35d3515f3dda11372be5dca990310734c93935286e288393722650c9a88d51c2ee5284caba1968987b11e1545b88d0b74ddad03da8ed284dca19c62e493893a8e28e559775f441c9b94724e4d4af0cba0e44c958a1a6e0fab18c961430c819132862e4428af0fab28d0a2a0c32be15ca71a653c899070b732c265530f614e4687515f2545f84c91e0b42a87d172c0ac2132282b188d19721c2e515286694a693311244d911730a52e4294932a42a58918422c4988d12a0b7294410a794a0eccb0fb23c4380c2d794a838c28ba156a3853ca54dc49c2126a2c805b94e309070ca44c9a89f6042dd451ce4c84aab223c1685511a322348bf1762825e821c4133a3e84a872164648a9112088578c71f635ca39610ca154348cf1c130c5593517626e58c6b94d2942c8bf0c418b264bb8eb30216e6b94a0b4b288928a1545ca7a07594a35c32cab18e5ec5f8af13d2dc9a88d585713520fe2bc2dc9f0bd16e4d44687b27a1acc719e1322bc9309923cb882105a154448bf10a6244a86907d28a5491d17238823c990991c50d))))
(br 92
(br 88
(k 8 30 0x1fc898eb0f4458bf2f45589f14e06b34c8904997a2693506995a3b86188a12622c790ef10e2ac2f8bf14e8a811638a0e2a82ce5e8fe29c4c8ca1d434ca50a711627a5fa0617e7b8918bf4cc34d3b19207f28a22cd31ae294b283893b1ee4cc3c95a5b87b91e34227659483a663dcc093722626c8a8ab1c66683bcab1ae508e710324e23c3f8c323a4bc7587193239c3ec7593f24e474338a50ea284718652dc99aae20e19aab83a91e07923cad26e39c2826b8e71ee22c4f94a24624c9a8a51361eca103a91e649760ca246b28388a39326b8751161ae7d86b91e2ec29cbf14332429a648932dc5350d09928e4d4978b721a6686693d08a154978fb1922ec5f8f755455c99955284af)
(k 9 28 0x872bc5e8c7454358af0f635c2b84f2643285b89a0ee3a8210990fe23d3d11536c1d48b0511e41fc3a88b22431ca50c730c224c90839924285f87596e1de5789f1f631cf70bb0bd1262bc510513dc6847b91523ab1841c214b76847787f20624c31ca738c294190bd18e1d4818ab15e50c9a8651142947103c96e23c9b13716e5688a87789b2f4898c30a72141c44714a17a718a385e885454638db18629cd31560fe1a68aac61c6a285e8c722c53c5154311e3ec559ee4c8214930bb3424d49d8fb41c5789e91b23c514474e31ee3ad472062ba4f4a293513d4746d54726420e1dd3d5dc08b10a4c9c661992308308850f222c4f8bf1ee22a1c4d30698c240ce30120ea0c2579922ec412b216e3dc3390325e3bc7384d22a1323dc24c7512f0ea7191506907f264bd0309c63e89991e11e3583f91515f3dc8509f22c9398e0fa1fcab0f70d6578838b718e21ca708b10a624d09ae0af98e4cd072766d4b29151de2bc558e709f4bc479760d2668759031c626cda93317a16e8a9451262ee4cc3591b2261f47b88f1d64bc26d5f1b64d4938af31c38ca719a0af4f48b08512f23c8d9452065d89f11527a3499250831c7ba562148d83359118e30cfb1ae1de3ed550f623c568a787541c1c641cfb60c23c1dd072ec20ea798151c2acaa8f713e564b3969049a56b288f4cc1d4b1a8630a584718b74dc2ac6b83f9264ec6ccbd9d626e97933099aaa645632ae2ec604ef16356432e5e8db1562ed1d1614d515038d071ce528d0a6627c4cc8f0e32dc38d6507f266568719655540f65e89f0ca5649a8cd17636c558750711f5150a50af23c1f49f08b2b4510610a52fc5d9ee26857458c750f7555a128615e9b95743541))
(br 158
(k 8 22 0x1325849312b38c9998523a38ca92a644c528db4745892b24654d7b1320e35dd6107130c53b0216277899a4e50c68493959312ae86848f2246048e84291b28631c47865ae22bea99272842a43dc7194297860ce330c46cb15cc5c45889912a2e2448a71445ac26ca98a930e23c89b0212638c4791b0ef514a19a524e44d611552c428452a9a5742948e94311e22489b0a17a54ce89c11862bc42b1214a32d711a1161294a28a92ba2f4cc9714bc142c08d2308638bbaa61d654c2dd1b24e3bd6109795e208979961429b89791b30c302bd943226564e3161132574188a910a5642a4710f41c449cc0942564548895140da508b10710a4b495d2b24a8508d23122dc578a725eb8b8e09328a548a717d4cc618918b12dc3ad5314557c3ad370a938c565430b120e77b5618e3bc5f8cf16236c6588f20e53c584b88b144c5851b08eac21a4ac93349d8f)
(k 9 28 0x2c214a978c31765a46786919a37a869890a54d415c2947184d14e26c5bccf0bd51c7795912ab0829e8e8a924c899272be5dc3dd032461de5ecbb9712ba28a758a937a294ac8cd38ca1145136134ba95919a734185b5624294c313ed08508668ea9987182dd1d5ec7b83f9de4ccde9592e20b7285892a627ca18cd6142948989b15e21454889a66704de87ba4eaa838ca924c612841086d0f2174284850221045857103e955185bd684684992a630c34815d3319e38cb889b28e24e8e8292a64d4549431865284d12a0c46687208e9ee4ec7594516e51c819595840889907b8cf26a50c5b959132b095e0e2718952661044f8a91441de5d8af08519627c32cf717e30c2ec790a722c38c511472bd610310c247832d4361422c2c27b8c2334990bf1ee2f4710ef0bb41c819130ab2bc7b8cd33c38cd095f5543bc23d714cc4ec3dc4c95e50c6851b2ae8691218614a3a836a718ea51455d1d14f3dc4f9424acaa8a3ac2c085b8eb1f651c2dce30cc8a7aae5a495a9a50c4750d08a6d49a9750e314eaaa0e16e38cf70a117323d1b0b721a9d9032c441c2ee758af06396e8e84dabe334a10a12a4605891754d4e088928630d15)))))
(br 108
(br 56
(k 0 0 0x0)
(br 172
(k 9 30 0x2ae13d38c9385f0a2a9a759422568589f0772bc4787d05c88e9764ac4794f1325095f11649c57a861c65f8b28a230c1c6a187726e6254113d33c4f50f14328269885825c4a8452c653d2713e2bc5c89ea9a27ea09f65d4c583a9422ae9987da2a0772851d0ab23a5048d089a4e31c8590f5ac44c49d3d29a2e4ae94129e478898b0abe9b85384694231c89a6a11e5f829cfb1372c6104a593523a5cca09152562e49991330c29cbf21e42c8188b1eea189e9372165b9821d608f504559323ecd48124a51f42957117633c5f875992176898691610a4584af0f214a448ce8890420a4d49522942b98510223cb993e4749e94f13a43c2f88e90e3ec3ec53d1d14e49cc70a533c474a905f44c254af05297611d38cb70fa1542f8cf15eb88a295d152448579372565d49995d177216529450af2644e8a92ac3ec9ea2a508638bb13e50c9d8bf22633c9b8c913a6a4578411442168994b21e4dc4f9332464aca18fb1d660825c578a7304459331413ac2950316e33c5f90f2e260471986658214b093b1265089d0be31c558cf1122fc4a9432262c2648b093223a5c865a6e1c6478a6ae21a432caf0cb14461891434302858b911e5745f8e72c653cb08932d22c61268989b9d63269e8bf13d57ca984c95218e48a8a27ea686388f2c659d410e33ec4f56d1372bc304af90b52c4fd4309585399ea28bf29e2bc3e8fb27e21cd30eb1724dca1a1a049ade4f4afa56ab84ad1d2a638c9f88f29e8a84f9134ec2e46594d0b73042dd3d09350c718a09a61d68a87d4cc2dc488b9296434a68af48d07)
(br 176
(k 8 24 0x9da0e5b4579891375ccad93515d4f4c585faea1432e4e324e10735c5f8c115e9582e4a50ae5d4558af13a2446b05294b41ca18b910a6244e8310bd244959271f41f4558a53ec2ac4e8b76342dcba87b94a174c891546c0f70b727c639271863e821764308910ca2ac5791531a3049904c9457648a8c12542645b88393742c53d4313746c9e89ea4e624c691e12720e4ac9b91b17564cea9037643ec764b7256a289b98e061514bb0a52545f8af31a0c46091532c256a28698a2a5e46c4bd0732e23cafb1e54c7195d0ae9652dcb79534dc595771775cc514f70eb26e265150f70d75153509326a818b1a862363ad3d0a52c62bc7d8c108e33c3e8f713e5942e54332a2fc479452a640d2766456c63c3f9c732e60ca7947126a293d1c62fc56c9ea3623cab91527e1028387d8c31d64f5a714f25652c97a861568187190727d69)
(k 9 28 0x8f12f1dc8387d1432ec9a85d24e1fc468bf16e6642f58512a2740825cd2f1ae3ec9e99641c148ec93e2d2a188f1ee5956d16e274b89950ae8992948d965664ab850c2acd3264498e309931c4088d12233c41c4c97a2ec5889517e49c1088f615c108394a71449065ada2ec4891f20e30c3f9432d22d29e8b75342dc54b121226083dc4f5a70b731ec49072144ad8513e5942d2c087591b2661aec7893af63dc2151d2c6515991991d40923ab4214a46c46dd91c61ecc2977286b682dc751862ac2a96d12227a42b12a68b49990b7625b504995630c5788f13e10e4f48390b244c13825c8c089995f5d4bd88523e1f625e8396515b4cc8fa9a49c25eafa7a27a63c9584997e608a295b18b18658c5293d4ac59d3316725e23d271c51f434c5ca3e5b841c328bf4bc30c558cb1644a9c50674ac9e8618af2642652703b94a4cc9393d23a2fc3e96e2562daa6b422da4ac328bf27a1324a832a0e244410c70d741c8510b54c2ac9e90b1f68d84988f16e204b101123a608978b396e42ca78c13825cbb22660c34bd632ae53c9395350c2dc2ba5b96d2ea9588fa7e23eab8959ee40c8a9431154f42652762591))))
(k 9 27 0x2ae3ecb292b2aa50c5e89f15e1dc4d849857a661264786ba3e322588ac92a4c849996143164bb17e2b43884990b10d1c45d8592764bc4cd3d10d2769f899a860af24c7593f1766189f8ef2868f81562bca38d29e88d40c334b70bf5140893514356440d615a42ac5b8149625940a43909a1d45d8590692ca164cb17e254389ee09f936b08871ce1649b88e9965541685509b1a48f82c96123c5f8d719a6445687145419ac49452661648e9653324f440c454cb17e2ac3350d0b226e6d832ceb41c0e2b491517a8eb5219a1643911d1d65d88e8cb564a90bb1f609b1fcdb26a21c9d91f13e40c25c4f9ce2663886d82f9563ac438af2441ee6d81c95608a0dc4b9022b8858fb2be3bc9a8d70c647c23c452863a91d2b253c9f9452366d93523e17e7b91510b35c0ad36d672ec2ec9713321a5845518e21627a41c852562fc3187726a5580be1b95a4880dc8107d9021c8511522ca2291526a6693b04d27c2ac238452864d44f8ea498498498d227c3a89ea3e45836c8509326c228972ca2163bcab086334126738c72c222c6b9431d49a90d13e4c8514710ca0b288e1a4991f64ac7512e0d2428b29b6126868bb30c11d15e1364c9ee35c9a9260be26c2389f1b64ec838bf4cc24d1f083932218458ee10218c6509f09a618a92dcb9))))))))
(br 125
(br 116
(br 119
(k 9 34 0x2a618628c50a6e5246492915251c28cbd2c440c930895145c89d8932dc2442c47f4cc4f49493a26663a562bcbd94b27626e52c9f2be0f69989711663c8195334209f2bcb489758c23cbd1a62e41c49393b2944eca2a822765142bd2721c34c949354bc5a43d8872764085d8f351c1fc5e98e2c64cc1fd5148c62c618a294e21c5792618631c9193b10e4cca58a52dc5189592913a2346093d246186488b12f60fa4f83b92b29427c5c5371462a49f8932a65144e92a32248cb914e98a3e176272948618fe1dca395315750c5383baee21c4d94f2d222c5153b12210e4b8a394531c5189495e2924ec3b8c734c4f494a5628e4f56324628e2f4639231928f82f4b70952ec3b9910fe0772ecb10bd31ca08d307729c324894cc30c584bb122116a08a128e31cc88a6a3e48d2747414530c7591e204af93509754c438b314628a6996915e085192758911661fcb9899186558939724ec176a2a3e126918a282bd391224ecc91a68e85c88f4cc5e4c70a88b32e62e4a195d2b65a52f29e52c58923266c68c98588935449d93323e9882ecc91535842253327449c9a9331514c46398127648d590338971e65d8939862cc63885296296579430eb1a631cc7a722a29d893a6694a2612201b51f30cce981152274408a108257c204a51572e5452b22a29985ca925d8539511724b89496618691899a9e0a113e5e8c308925c438b9292214488b347444d4b14f28c6746098129248c8b2768585c8ab1492c6604b984b23a29c939312ae246489591573044c45d0b926e8f89190a10a9498608d30c9b86d05d1622cc22afa2143887d12a264698ad1725784c54915e244c70d3206b3815a4755730c4387d156204638b92dc262638af2863cc9d1591361f48e887122264a48b123e548698b12521fc30ceb12e1865d8b31521c44e85c9e6204488ab266498638b728515)
(br 131
(k 9 32 0x4585ca86509e65291f28e23e8e92b22a08127cc90d91442052309724c29c610b497a5b9761b25885ea9e54408127c5e94f26cc10b71362c4652a61764e82ecf322a1762e4a293f29651c5294f14648c9b2a65248f17713e53c4d87d23a55860a760b12dcb085d9824bc9b89d1b24ec3d9532bc2ec579452a62f44e4a293616e8a8ab0ab0bb48ca9a3a63814a939932ce1945689d2561b25c88b16e4d48a8ab1624745e8a4a462825197626a47c55aa21c4a78a12a64ec870ab2764885d92324e8d89385b8498bb29a28c458a72e4938af1994d4b1a3e2829e89b0af4545145ca3a1268d88ea7215e2044793f11246c9388d0ee295610a3a82428b2ab2093a824e4b09724ac8d91514524c4689915e6c8a292216226446a920fa49ca39592a6a88c734c28c4b93f09f47c9a8b70892f45389a92734c474ab11e23a4ec938a331c1a65c93a22a172608c912747c63a56216919b6137454559572de53ca894507f24c9a93317a49c49d2f12f25c304a71724fc2dcd311e09d324609351a64bcaf12b36449cc70c918e5444ccab54c26a624ab46ceb)
(br 99
(k 9 28 0x2826d93d2bc5685b9351554acc327246c47d470c61724e52311f5242dc2b4c3292584998af11f49c649394a429ea38ad26c3245251f4dc4e4cb15f2cc12332d152c21e45696311623a5989b2265089393b3243d9232ee234a989b1d618c48c8aa8e29e9ba6215e214a594607b4c4ad11f2045086dac20812dd4113312b48c4895303d13649cdb12ea284f8d344c284b316146c9d0c928e54c56821c1993a15e44c4f9572da4d83fabe2349a83fa4e284db27618647c4692709b325230ad15f2bcc1099a2a34c468c30db4d4bb86daa64ec6b08a9868d8619669f8bd06491f30c488604c30f64a499142204a39530912342be3f88d47447c468632f44c436cad1222844e94727c2c22d84f93a6988f8c946c49c8d9365389e89d91b13b4dd1525648ca791313a5fc8e853ade0fe9484389d2dc2784e95e5582049b16629c49cad0a312a5b84a4c927c27c8e8b350448c26d312e416e7593a13e15748c3c86923647c9f93517244c259532045e94209f136474b713d46c6189197a3183f9565d82e92b2464e49497117a254127174468a311e6191b15f48c48c9f29e6088a956072b684c8ab4d44e8bd9425042ac810b924e5044c89f276a386182e90e27d1f15934cd9)
(br 143
(k 9 28 0x54423c2453507f17628c9d9926189d2d22042c49494a0db514b913d4542ec619271a632c3ea621022a2448ee524c283b8949128e85e85eb0a17a30c890e2284988a31a613a2524494a1925889187707625c4a98211d22a5d9271460fa6984394e2044a4a52a61a64eae611234c9894930a2044e8b10a64886993710e29cad1290fa28c8a93f2a6274488b10bd3254f07f2e424e6089f98632c548d313728cdb27c1513245eade21c9d86091a2829b84ea4e24e5c89895224e8e85c8ca15249cbb0db2942f5351b217249c4b8b114a69849ca89b627c4f51512e4dc439030574d4979961034f49d949316234cc8ad11226e6d9531a627a9a9731264acc313b24e4bc4991d146594c098d4a4af0c10772742a43729ec992e1fc2e56f0a74a4d317a3241f43244b2ec2e4c30989763085c88f2e25e4a788155c62d4f0da14cb887734c9e8990c255c5d8c917c608a1514574a30b929e5e49e87b30a59ccc91d26a6944795e2624cc3e8af4dc04bb166994f0c2a285323a2bc358a116228c9b8c918226636ccb186a58514d33124d4d08611864dc508a30b928aa09314ec12e988c111d4cc5193b26e184858b1102284c094b1332e430d572bab1827c268ad2526198529e0a5514d31414cc12aa088f2bc53c988fa266ce89897a0ca4a42958532c50a4e28a28a56849cc32529baa22822c4508ad0ee4acb993b1722f4294bb18648c478af146438c5861a6e52c9d92730a5e44395d13b262a8850a7a2628ea2a5b8b489114234d1b)
(br 147
(k 9 33 0x7742c6492f32255c3d8cb0c32ae4797311626c4dd4314a2848e82f4f32042b28ea6617a7590308f252598a893a15a5c88a9a646caf9356c44797f2b652c9f8d92de614ac83fa3a10b6749f10b51c55d5111d50c32d2908e88f13e51c9f9552ec6c8b363c4a48dae61b255cc79473ac27c608619968a8659a610b15c4e9852de50c2d8b928e4fc2e4d31d64a46ca7628e30d0358432c3f9030be6d81dcc32c422c8e8619822844d4a39e663cab95927636c4f8589722b4a8a72196988598bb02249f3046195126229c649151622e499a522c25288aa7634e05760ca892907757c8198622c29ccb2862529d8618f64cc5ca6e22a6149593f27223a9997b32240c509310cb1fc454b936c4a48a8d91153249d93a22a2f45887b25212c64858b0a478a88aaa524d49ea5e5792304093355c2bcc105d2f49185d91527c4dd5129e0c955c9d0a51612849195122a53c48c5293a2a2948a88ca6588e9292c21ac5c86594eb98b1058a3a4a45395111e9c86584f95e5cc5e88f4c42c44e865a2a42c57d5d2562bd3b2dc1fc2ae1f49c95115e5b8c12ecb98b91621762bd290d221432c9d099a169d9031b246d41)
(k 8 32 0x4a4558ad93704c8a532d3d03fa8ab0858a9e614b704996ea183f88213d2ec971362243ac4a45b95ea5825e75897a7a5795b28a1f84e4a79454a4b18870ee4f82bc9313710e524b14ec4e513157544544a985da6e8185c93536422498a7e2745149b9572fe614b19511361dc34d4f42c2963b9511b642cbb9672765749a9950fa3acd49932ea27cbf943252102305610cb53c5c8ad45425c09342c1f97f2e6a293311d4a455c57a2a504b483ea7225e9d8bd2625b9031b24fd2b04cd2f1622e4af94f4746088e9a623aab8b9a5225e5e88a8b91d64f834d1d2942945f1364ed4709e8a11622b4998ab2ec4bca914a36c475151452f460824cbb30c3acb915705f2849a9464a49d875a9e29e4589b48c8a8932c65dc6c8bd1763cc6dae21b6af98912330c4b89f2da34ca590b1222e4ae9492a644c81898a7e272449471364784bc4087f4744bd3b0bb30c578911d640c4489b27e5391b))))))
(br 108
(br 131
(br 115
(k 7 20 0xb92c49c89f15124c5e48d0a7174528514bb42c234bd0d74ad2128e27e3044e4d72568d85da7a10b2e475a661822ca5c8a914a578588b91d6176469390f62645388714a2f4a38a94bc46c99a2a09b4845c97d28a4347994715222c85a9e4ec5251f)
(br 121
(k 7 24 0x2845297628c4389515215c488e323e51c498578a530224d4f13a13e5d8a315e34c27c5193342d2113f2f44cca50528852ca504bb49c48428d614bc50471a6e24ea7893a3e14aa397215e49c990b92422f4a7a4624649cb11595440be5d93727a284a894114527c549492724544994f0ae658588af13a2f45490b23e294488a3292454a98e332432c8aa7612e27c4694711648c9790b1624544c8a312647ca79530932e4c10539722bd2b)
(k 9 35 0x58cbb18ca187114610ca79471d654c3d93b1c616246c2993b2a627cd707b13e10b31ca310e3ac2989390b0ce434299152364acd70862367187135c3d99528e14c2191b23e2ec7185293e674a290d22a1c481021c6323e528965c85892214627c95035d212364348a9722eca10b10ce13c4f91f29e4ec3d83d98910a18e9c94f16247cb90e214a7189148c21caf15910a4bc1729092330a6b9531021942eceb29e4ec5793d22a4348d8e324c18c918971d638cb295d2aa434a28a692651c4088d27a5a43893a28a28c3ac6329e13e9391b13a4f49d87b126658a98e31762bc4284314632c4994e28a3ac9389c96232ca913b1152566b84e926a484b8b11164ac3393325e57ca393d0ba1c43b88912a4e442cbb11b2b2518eb136216514b08eb1222749313929c11e5292f2a42ec4391a14ea48979960e2579a616d4842ec4f893504c10a52824c84ed41069a82938ac98251423d2f1c628e8d9911163229189193b604454a0ad228e4bd2b012cd3504408c10bb21d1f0e21762bc2bd2f09b31c538a31a638c24ceb0b154c554a5049204294498539021024dac229e45852885312a0857cc724638c7588115f24c48c871a6ac89183197654c75a6e9097a10b12e434d729229c7193d28e4ec8f8d327217648d275441525789117a2c42b94313623c15e918a92924f49f8a52de23caf8932c2246439764ac8f91528e46c2bd4f2a604f9369393b31c484a88a542c50ca713b38cc9)))
(br 121
(k 9 32 0x32e9fa262e4908329154fc4a5212f612c324552bc5646912927c52826d292044846193f2be5946993a5744885bd215b42754d0af14a5c85e88d10244ca89154d41745295d26a54440a7a42c1dc9494312911c9ea4615e9589a93f13f5442792929a25cae97b2424ac5989f2ad2713546c49c8aa82252a48aa97b342264999652765749a93d256a284a48a98311e658bd1a62265c855a6624ca99771c6a789992b27625d370af0a117a236648909a61924888b66c15e9391e2a42584bcc919cc28578fa192c784f8bd2e429a5c90214f2bc94a4615e26a4f8b11864b82bd275045d45d4772e24ccae99d10a5347194f27a2c450969122264a52268f8b0959236a38608448932e42e5130bd1dc2f53d10b26c3045c93b27e24cb185b2965249c933242a282f50b28e958ac89b28c2f457890afa4ed1512729442c9093f24e25c9e9491329487f0b9136538609162920ce5ca36093a6a5987f266304a38a347c49caf885936294a285ca361332e5291454bc51c52a3e56c8a93d2922b2579761574dcaa95b25e29449c4d56346c5651317b242a884793524252497ae60674d4710a523465cbd93f0ca4f54314316549c9b0994a44d452a5614a1f51f30ce7)
(br 101
(k 9 31 0x3d95e44c81852ac228c294449421ee3188109d5443c8850c72ec0c65293250c698448ab42c3889b91614a28c4c8af11a4789393528a1a48189e2062647f0ab1ee1a65792e1ee498504a506995e93834caf35c284990f22042887127c2bc2ed2147c2bc4f8872924a4b09591ae1fc27cd314650ca88eb12653814e2f89391e27c8f89095e2849e85592346ca50f73ac295130851fc514932a21c4b305d12715e0c23b84691b0c635ca71261fc27c53484c085652710a1744b8552da5149a8d71262555116122aa0893a161812bc9b85d11e234498a31c42949aa3e618174156579130414a5591d60baa2a4e31c8f8f721635c49947102608528af102284a907f0acac24844f96d49ca287b9d651c8d91514f28a8f893a2609f1f4a903f95e2ec8997722a2a4a38ee0891525797728e2cc4f91e0992da579814f42b2579231265145da8607f11e11c409032662ccb68a111b25454a4e274a70908308ee939591424a49191f2862249e9812e25281fcc311628c2993d2362ec5489315648c899471d6318ac98114a29d350f742cc9)
(br 141
(k 9 24 0x870a30a528a2469391321c608338a32ac4f434d271ecc725e2c47584d53f50491324a693d2f24d4ab86749c1f56303ea4ec78b1a4614ab684fd390f6758bba862fab79532264bcc30484a50ee51c58861946698ab05d4d4458c10519a64d4638f61862ecb18eb2de284459371463044dd8311e3f86190308f34c2f8a113a2e4638bb03d956208b78fe62d270c7156a785e8a995630c9b08725e27e4da46093a7e4f4958a0aee619a729e51d4335c0a70fa618c1514505272da2a45c91329e2c4c8a3e10e2cc6485f0bd4d40a94bcb338c234a72c626a6b8c112f49c294c723e50c48d5f3dc4bc4e45c8a710a234eb13657ca192324c2425289513a264458b689328c5485c95614a5e9470ab28430c519621d628a6198b12258cc102e986638608ab20450caf8c744c16229c4d8670ae4f4949865245496d2ec29c618909364a44e8a11162acd098f1a12ec5c92f35c1720ea5d8c30eea08bd18e4f4d497d1424a5270b91212245388b14225e5d91f0be31c9593f4d4e7)
(br 96
(k 9 26 0x5788593648c4ad750d2242a6857a720af2c22b28998e2cc24293941534448a714554cba82461ecc296f28a6388916629d274e42bd3b11e544ab1033aca18b11261d64f42bd2925642c4894129e4e49d94512e97863d2f13d24e56c59a4657c3ac5788f25e949430eb43449cac94327a51d6d08915649c53a7618e48855a5642cf709311323c3496d06529c408910a1893136ca94d0a08328e2909155b4a392310d24448c412c49c9ae1233dc539721728f8448a89225049483a8772545585990abf966242b084d8d61dd5900f1c42bc3b0a22be5b4578ce2f4468a331c60c5f12322a484519290ee1564d93e09b48c519721592249e9292561ed430544a1a429393721a40c4f91e0b92524e43b98f0a219d2335c4e4ca8b928a5049488d13924291a5e2420f62b23f89093e4e45c8ac91e9384f4854a44352f1ae5386385ed59584a588f14155c5e8b117628c1726393e1444492f28685844d2f0d74345c9451d65644b8a724c2ae90890b52112bf98f2561948a97511a5a45353d2524bc858b92828f98628a35ca688909307215614c3b9d631e504a197317414d6d0ab4ac146a19021562b257a9e2a2126a19570ee534ba939082174a29ae102d08a189f15614293972908a197d2449e86384e52f24ce298f09c83b8ba93943564408409434a485a2612f4e45e88b16250ca68bb2824acaa8a327a4a44f8a751c5649593922635c389471024dcd499512242c94a2a47ce7)
(k 9 29 0x2564c8529622cc5c9451210a531c9b0b14ec2ec5c9214d41469a8a517655c9b88544c2429a8f6132a88a905c93b09da426b89b06330c9e88b2064ac51c90a2a38ca327ea18af855c549722ece727e4353304694627c52818e51a6e619892da2a4559511662ec9f90323c25624299946a68b09411ce184758d714e2a4644a11629380a526a4c92b3024ccc70a2454b88b14e4a892132457c7388d2a24d43d8af16621c548ab28e14a2ccc92a649cf721617214608d49cc71721626185c8b128a0fe6195135c264b31c62b22c4bb15924e54452a7e9c94f48c28c9389ca8e6984f9132f48f8938bb0ba2f45493d29e2528985e8936542724994f24e1f45984b21a2a8899221d62f4e70a95145c8739020932bcd308125c49c699752923254704cc772bc2a4e72944844ccc91524f4469433dc35c5c8bb27c3dc35c9d156194ab8771422a45883b9764cc9f8c9166858699c619239c5d8c32268f8578c30c335c2bcd31d62829389a8d72e647d131292ac0fe389921ee9c8890af28430c938d710242c27cbd2063ac508e358414a61947162738619294349904986994a32521172284588912da1dc2651f0994f42093b1c64aca70fa30ca49652b651ceb1ee204488b919d2925847ba6a50430d291394f48f8759c615e524818f74ec27d430e72a43ad2b09e8f73ad230b91868686194e42c16229c8f90d2665bcaf28e25cd31762961c4758d31212c213c949721a68694f1214ac9189127a3dcd728d2f))))))
(br 100
(br 144
(br 119
(k 8 27 0x11e4289f13a4ac558b9272284498632eca593329e4745289b161136598608f6246458979d64ec5cc23d452ee4c43d91f2b258cc09572161049594f23a57c9d9ee296439312b24743186b14e5d8851564dc918b327653c438b90b10fa2cc428c111e2548b0931dcb184e94226c3344da662562569992f08226c24d292a275829d3b52cb70c113e0da918a70fa3dc9a8a510e24c50c368612745c8609562869d8305434a42c45c9291121f53912347447c4f8a513a1f491aee10a5995e11f30cab94b16e58449858885151274528bda3e2e4498b32bc29c8f8a51662844112b26c26c770450ee2dc5289526e9982f68f95e3485792762449cab2b64bc4cd0b11f1621369b90b2864cc978930c110d2744dc8f1426684d88529429cb91372c24e44da6206211e42d0d5b42928591f29a4dd852ecf312326616e859610c118c47cb309a4a4c7)
(br 91
(k 9 26 0x67c9d9511d65453123e4d49c96309d514b08ee5648e897a5623e1864e9c606647c411456041848a8a314e23cbd11f12f67c27ceb23a22cb908f95e2467588717223c2bc7725655c9c9153025643194207597a9791b1821fcab8772a232c458af26642cb791519aa788598e29a3358505da5e53c9583a8b928c3e91513a22c6693318231c8113613b42cb984fa3e4ac5846110b23e3a8a10b92c47586311d11621cce8af19618621d611331964790b23e5d879a2a13a1749c91f10a9483084110e2e4bd161252176ab9152162c4539369383ad2f14332c6391b07f3cc608b127228632cc093917a48caf11d31e8a826d394cc2663a8b122a2f49a89d2a2ab8aba3e9b84743e91b2462787b21609e29e9587b14e14c5189d176978b090b1fc4ec2f4429c64f85092f27629e439772ce0744bc6d17c5844cc9c972ab82845349c2f49c8bb22a49d5f08b32c49d1f0530934bc3a97713e1425887b2a223c6595e1562844749519f274413dc5cc5cd4f1ab32c53858a3a1d64742c94d0825d87bb021d62a28e9c62e6ac90b1814541c6c093625e8f88f87d172668c69152f507)
(k 9 34 0x619512ae1d49a89d1865d8f310e0fe948b91460ee8f85530a12f32d4f07f24c5889785345713a474a896149c518558a326e47d3517225e8689322449c97a5623e8a89485e8fa274959570c1434358b914624d432bc08e0fe5590d1b60ee599152564cc40a4e2e44985c94627c4ad1f13a5387989f182318294978b113a29c358b916624caf0c621c9aa7e07708f8ee3f95b29654cc31260ee59865ac218614e5b4a88a31963f83fa46112a18871265d89f0c6614a78db23c3cc948b110e23c304bb13e30c9b028c8e8ba4fc6094e3345c89b2925d42488529e50d0b13711d4a4eb1c60af3042ae428b91028a86b29e47ca68e30c22ec4e93531c25626c9991d15653cc746c42cbb87b26e4cca18a19762ac5398d08f0fe1eca98870a336c57cc70c742ccd25e27c2beb19872a62ac8595714e52c454c72de3051d08718e5288e93f2662746092613650cbd07f47c4545b4cd13a545350c711e47c50d0b22a2c42e49f53c4d51b1432a24546395e2be42c9a99622a4d49990b13755c55cf313318e5784fa72216538509622aea185da5e2866d879a3e9384cc9b26a50c718cb1462a22ec558bd31e978c724e75a0e057a8647cab96328a6047f2be31c658ab1391966d8609764ec4385586595e2ccbb8c11332864f8810ab3ac3052316222c27cbb12f23d2702bcb349c6386122a5345da6a1961ec71857a8658c0c8c72ee4ec6d82c4af17a9a84789d12a2ac638cb0b252852ade1d65d94628649c518ab0a336c9d97224e14328c584a288b2ecb927631c60a1620e1511fc529564a45386590222c48c6d9462668584a87f43441cbb1c62166389390b2e51d0a99231fc9a8bb11e5bc8f94f46cf7)))
(br 152
(br 121
(k 6 23 0x30d451de93877a521ac3a855a262e4498b111e28a9c8a311f1de9994b05da8a9f857aa61572bd61028cb748d3711315e5945192b11e2dd0d0c129c49c948a70fe54c9c8a327e8a8e3)
(k 9 27 0x162978db0930c124e559372521522cc939d67b88b23e176244ef1020fe4a85893e2743dcb90fa1de3ac27e2ccb895e978a50bb0eb3bc8a8ee4dc2bc3baee18c04bd534f4af55c9b86324eaf877a8e25ea787b9b61d64f83b8549ee5191e04784795e919d64348e87124e51c3acb30868af23c7b87f25657c8e8632ec3049f22a4d41fc5794615249c5e88112a44ca387d1724d49489d36c2cc36c2bcef23c51a3e2984549790d09147caf0ce1f42bcbb1262745c86092a22a4f848ac223e24c9c91513a2e43190a15e958a326a6183dd651624549489ba3e2082bc25e9191514cb092b0fa7b87ba9e27a55cef18611e93937082a184dc949512c22e45287d126274c30c328c6d93528653849ca715e54c3e91d2463ac3a89d12636c9b0548a32c25344f91f2a27b8a1af6146868c30c64fc4d93538c3dc3dcef24e30c142b7a3e4a41429389f4542149b17a28c5d89d0fa4d4c703ea3e23ca796f32e57c77aae544f70f725e29cbf95f11e60ca594f28e9c8bd08fa56998ab897a56a185d8c325617b47ccd27226c47cef5144ad290ab9ee0e28fa6a1834e4bb94709e4bcd48af2661eca58a714547c5e9592529b8b9891aae26ca692914e4cca19390ab53c95a4e2564bc9cac2272544a591d4ec4dcb09652ee4bca88c30c71729c8a911e2ac4e8b09ee25e948e330613c564a591f2669592726ac7827861aae4bc7182f9ee12654828463b6a26ca695e126668bd14e2869494b13a585710c309cabe9b85ed3951c719771ee2ae9d895a861361ec558b349c5ed291750e29aa2a28a2ae25e28ca2a5629e999ee6049b87711d3bc284c70af5dc3bd230af142208608a116224ca193638c514c30a727204d3dd2b1654cd3b434b709987b927434af05da5e4a51d1292c29b89b9274542bc3b92311e5289491530c24e4ea2623a5cc4094e17b4f44092947ccb))
(br 148
(k 9 29 0x2a43dc4cc7594522a1968dae24f47113a214938d48f31662ac538b71365643094530a204514bd54426638c4e88b14647c7b8eb0c24fc978a922a2e4958a8a8a46db133a294209d92644bc49053ca52263bd710fa58ca28b714e2649d95923a49c5c8854e44e48d8bb26a58c2052705ba7252c958bda4e4d4a19ee10226d5d14e272778978ef44c1ee34244a3a26c5b8bb0ef2045588f1c629c3cd9513aa881e52713650c2755142c1de9c92b2162e68dad215e32c4113b4fc4e40aca51462ec4e851292868544ab12f2bc528db2761129b92718607f214529c62365d93f04c96e8589d13617226cae927302294a593f3bc1323fa1a10a2bc8f05f0991fca70779d68983f9e625e2f4718bb0be4fc4e88f1de2dc6d18561052a761392e4868451524540682123a5786d35265423649b0215e24846cf347ca894913a5884749a96524e8d8db0b930c2dc7d2162ac598a711f2944f84093a16c10471a7614e5794931c31c778448895ec388492a217c2aa4e1d4518a91621ac5b91518e578758c78fe17cf707529c21a448c31b622c2252716e31d3b0850b623a5e96623c23c61a8a17a8d8584af28646c9307113349ca28eb32c49c4d98f2ca51ca79130b71deac8933cc1564cc498a316630d1d14e42c5850d29e4ac5b8ef11e17c3ad554bc3ccb298516623c6592f27a14ca791d47cc1)
(br 64
(k 0 0 0x0)
(br 164
(k 9 24 0x7f03ac5148c2cd1d1071325589d06230d5113728a9984294346c2bca891526c0fe8d88220e1d68da562366387b95118685847497aa277865866a5e584638a313ab889ca1a2a438c57cc72662f459817d0723a2f5152de1dc53885a7e2beb888d91e2c24f89195e0ab4755115150c5441fceb2764749aa5e18e618839e61ee4348591d3bc9105da0e4544f8b915e09328c4e4bb1392bc5989f3ac3dc57a3a2365390b1073cc61848cf33bcb1057a5e27e534818e315e6190714d2e41fd1d18e1224d51b11d2a4514cb12f42d1f09b1362a5074743353526629e26a7b8b32ae91841cc757c28c8395e26a4dc9199650c10a83afa8e92b0b948ca993519a0fe24c8e946514bb0e33cc1e657a5e24651458a7e1e6474ef0cb20e31c9794f28a2727791e1324ec342429728589a90725e4ac4a94313a18e9990353432c57c4da9a2650d0a6a5e224535750f632c7197d13a26c6390b21ab8842d1d2a25344d84ed5128657ca7a0e40c978ef27e3cc479355840fe32d5f19a5bc9f88f15628e4d84791d2be2ec9f8672a4a18a725e3cd1b13d1523348e93547ca1)
(br 96
(k 8 29 0x14e8eaae4bc959232c653c6593b0a92bc22515026cbb4748a9421421684c8ea176898a995117c32d1b08395675829cc35143885791d24c12f65c7792b2861d4389272aa2a4af0558af2a2ac94527a4549905a29c498950cb46cf716115453c7b9135e42bc2bcce9550ea0b4bcb8231c8a8d20da1d43888515e5443ac938d226c8f09b112868b10af09196e4791d12309b474ab12620e53891a6626e8a92b276112455851de1de4bd1306d51430c1e4b143415c55d0d2263bca39535e42cc538b746ccd)
(br 80
(k 9 27 0x57d2728e4dc24cbd85393b614599432be1765c85398e40d1d09b8b90be5c54729e2767b8c715ece88e88393751d3d13d0a75ed4513b17b26640ca28b914a1fc4593e4f4549c64fc0fc539270a72cc718a9206574b893f4bc2868aa6a13b4552b1150c729d5310723c22a578e31162cc9589396e54cf328eb094511660caf92b2a62cc4aca727e40c49c4997629e58c8193f136474a19c61c6638a99a11524dd811354549982dd4725e28693a7a29e16eaf8a519a22c818bb1c62cc6388f0bb54c51c5b956bc8a198961479a360772dca894f089584ef054a4e31ca288ea6e2bc9993525623cdb0ad87e4dc9793f13b57c9a8b103f49c4dcaf05bb0ad582ed271c64bcb995914a26caf96727e4d55d0bda6e4d4afae21ee778bc93736c2bc93a861d60da0b4cd25e49c26d1d5441deb791528657c979454ac2bc978a518e23aaf82787b23c9f8d0a4e9ea463021d44494d2b2704b08bb0b9a4e2ec798b725638c0b4a918e3bc2549f684b8a1a1614bc798a31964dc6387b21a714a193d1b645513)
(k 8 24 0xbc8bca3aa88a914a4bca284109546c9591313749c5444791243416e33457c9395e2be49ca511b4d44dd513dc89ac21c66182947f1364ccb88a911e2dcab11d2860852dce307141c44859a061042dcaf12723c4f9132e42dc1c551112104618b91563cc8e8448eb584959de1122c246c474af184a725e448b712a0b45488a8d21ee52838a4e124719452562068d8448824742dd0d1862ac538b90c421425e8391b1e64cc9592322628ab88c20c44a8b70b9604549761072664bc45a3a1c6518692a63cc3ac8f0a72bc2252b12f44c8a8ab8d8a1a9386186197111d4bcaf2a611e9182b9e615e3494722638d370af0451d48693b0441d4ab08b0cd11657893a0e2565d83a8fe0ea3488991d07e38c5389b14649c4f87f1e42eca52e45548394f25e8d82bc890fe22c2e4b709514a2d89d9c64f48d8820af28d032c4264538bb11d41c4f93f11e49c9a8a326644c8a92312a46cc7))))))))
(br 96
(br 144
(br 92
(k 9 23 0x42c4d9570fe6d91f11e3341fc4d8f324c31cad0db10c48c26c8509f1366d8cd15a24cab08395628c5d8331b60972ac7595b22a49c9d88a9ae3bc24cb733410a8a8c71463cc4b8ef31a2ec449360be4ec9f1571261269d95a1a513435cdb22c28c28c4ba7631c47837116214498bb0ab69428d1f136949021361e64984288f26247caa92f23a5141c96e27ca70428e71ac9d87797604d156738eb0ad35c5b92614f21456a3e09336c5b9230ae1263182992b39c24c5b8b610a5d8490f207113617c9190a3bc31879134218a33dc25c4d8c715e1a424cdb02b8a7214214932165584314639c128aa0db1c49f09f07122c5789b194450ab17627c498b704d22a3494215e11e5585916631c228a70fe3cc66cb71230f60ab2524996e1de7990a1761764290b2a64bc42cdb13f4ec7994d2841b63dc6b8631163ac5d9122f24990b1731fc225a111e4f8a692947c5a4a697d2da1b64f8d896e4c4e7045a5216c5397b2c25654327648c6684d2364cc9f92f1122766d8f31d62ec8f8e70b729c29d2b24c23c8520439c23c8527635c6384b1663cca18af2b21465ba823a84bc931de0e44d85189355c224971292ec24d0b0b747cc3)
(br 148
(k 9 33 0x17d1550b111e73afa624ce9671465c4b4a8624c5453b2a62aad482a85a30aa091f654598b1a361432aa30d953cc05d5549f156234499414e4224544ab166b082ac8925e46cb082255517a25c9d9711a48f8b7196208448e716e2c43294e27224ca090b276568be840aa25045b842ac21ceaa81562e95e2dc4105530c8f9a15dc9589b848caf6545e9360af61497a9e1ce25c638b70cb92b116a188f29e24c8a8db13b2ac1ce2ec1b8a1b065dc892be36c95b0a2dcaf13b2cc2258f1431866580c3276a193e56c9b9122ac518b33cc1864494e24e6147914f12750c9b1550af0690692257d11e2dc46a8624c49c9da2a2fad48b081a2663c8b0b1a5e8a193b24e4081a5554e5590d724613e9d95b24e4e4618bea7e1a47784994f39c5cc9b1434ac1fcd58eb12e9788da3e3cd450b11262dc4dcd706b91223461a5e33a5e89da56112a78588ab25e3485e835c9353c9b03fb3a2a26b9ce14312628c388f316629c6184497a14446ac21a44dc9790d156545710891ceb48468ea1765b89c962286a09592bd1d)
(br 156
(k 7 24 0x45493849855a46669750934c424cc78ef56c5d4bc96e6142dd3b131534045674a1a2a434c88b8b0a144115610a11d4589cd2d25351d13323a1264484168462c8a91d0592ed411330af4dc638a124e6d8499235142ac2ac931b6084de957286bc8c70a25c4a08391265845595e28a2c4b70795340e5a130a1128e8578ea0af57c2dd1d4543bc5154335cf719d0505552ea55db533a4294526e6843289511a22559)
(k 9 32 0x6d9ce42ca18be9de176538410e72467585e8e73dc2b4448bd35c234450d72041164ecaf91f5e5a109310d216618db334288618568eb1ae28a448b30cd3cc55af25b4a68d223e3acb707599a5b47504ed79224434aa9264c43dd6d0896645e91f21621aa68b723a58855c9d91242c6d8c71562dc225532465d4b69314cc48c224558b712e49d89179284c794b26e112589310894cc3b89397a16275936055912334348449d6bc80d052144228752625b45b94d164a0824c759ce3bc63814e49a166b86b96e1264d84990b30c32c7395313671cce9576d42dc4991b47c47c859b6086902668ab0294755111d2a2505a114309d8bd42d6125653450d6d5f56904d8d71ce24c41d333126845baf21ae9186ba76504638ab23a8a8478ab08f13b15c9196104793b5e486847a46ca8651612ac9784110d4745454d05d16124d6923e448b718e5787596929647c8591508f8ef30d8928622a1891e45893e162b488b0892ec2c4951426b94d0bd02eaf244b4200ca8a1d4b69615e48aafa0a129a44a3a31236c9b08e9ee2c4af08f8db28c9187b22a42cb6961262514598ab136284cd058af25b822c891662545b8451422c81ca82144491ee4ccaf0b625c5b8a30af1fc39c37296266b786d9260f31364497613653953073a2a2ec798a733424c810f75141ce4dcaf16e24ca29614ec24d310f717617a5394d07f14c479231562dceb0bd1564580d05b936228d893722a8e82ad7956c0f24da1628642c538b0a562a29b89316e39cc309b13b30cc70cb08930c9d83fa6636c638559d61ce8584296e1ce498799662f24a8429ee14e8e875875284590852f2135410ab9ee1b61e65595e11a23c25cf71261e43f85786e1dc4094523a738454f33bc15e3f98e153276558f736a5d4a189f18e3cc750db42c2ac8b0c715e6185d91518e104bd2b61b53dceb10b1762f4498579ee31c6199626e5994d1a559))))
(br 152
(br 145
(k 7 19 0x55c6b835c790ea2bd2713308f0b14dcb72561766b9534e44e499a061370e55109115e8f88f88fa6649c6b97228a4cd294e48187525653c409271034bc5e89b9e6434a89292865145c9de17b49c9cab22666383bc9b13e16255cb731a1d4819514e4a88ef1622cc6385913e1e4488d71dc3344ac9b1526d8cc92b2dea18a28a695631d3d0b915f4e45c55713963c939510b940d731454a450cb795f25e1044993d1d635c95aa61262c43c9292b4f7)
(k 9 25 0x2ca286959ee5da521ec488a313e1952f1292a2585270d225e3b8349421724ad3b16140c6583dcb755c2dcc329a2567987b9b616e2a258a721610934bc519032762e5391ce26e998af13954452d29057a664d897897a5295894a7a162a785c85d9560b928e5ed2b2e23329996e6a49e93905caae54897aa22c44dc97a527b8664f70b74e41d54b3125a49d92931d1d1391b6156ab8cb2c22664a4b72a624e618931e64ed7913d0ef1362b49e86b8f64a4738b92c23cd47103564598cb1372bc2ed331331962665592915728e1dcd70819ae5d899ab213e9f9611364986b8ef1626185bce736c63a260a29727b9032c64fca888d24e11a1ec4989f1764f49495214e4891317a25e618af1c512b51d5716f31c19a3f8b91264dc8189136c2a4cb0af8f249c7787ba56244a8a9a0fe30ca38db17a2845888d0b92bc778911a51f03c98636c5187b9261028989b8c70e2284b78932f424877a0618e28eaf93b1712dc5c4b2a6613751ca79463bca8815445276194a89622c25942e4c75640a53d0afaca67489af29c8147136468931729c8526a49d8a70ea7344ed790ef564285b12822f458aea3125b4cb0b912a52c5d84dcdb1767b8a724e214509831962f41aeb28af1b65b8c31594fc5955f1294ec1fc8f2a63bd430f71622ac6b91f1ce29c6387126e0a4d48592444e430c1c97266c57c61b0631ea085915216e5586916f2c43d85d17a11e7385689994647c5e92716e2445589715e2e25495136c40c95a3a2f29d85c43c8911526d89b1763bd5306392b3167b9330453bcbc8578b89735e42d9ce256618c5ac60ef4ad610c88fe4e4658bb44c44c5d4ef29e93ab20c715f0fe7b8ef2c6ac8e70525045e8b10d22448f8d751c102b08a90a726c36cad0b74749d9bb29e0fe7385d8d22f458a6eab8559270bd204a389396e1569993919666454ce71621532ac7f0af0a739d2927628e8f85c92936c2dc933cd15))
(br 148
(br 92
(k 8 23 0x2163dc11caf1d64293b1522ec4b86394e08542c29e4dc754e4a388eae651424642a4e5b88a8b72463284996115424c7b95a09342c579ae24e3827b9471ae1949d8bb1a44e49d9de11d11e9393f14e4acaf8ef2827386d8a29ce2dcb986528e10a91893a761ce9589d849a2ac287b8b491229c5d8931ce5ecaf0c2a6652c8a8bb24e5ed131b147436c5ba1a043594bd95327e12653caf1762ca5e4a393e30c5955917b2f2b989c98d1ce2088993b5a44552b1d407f14653d1517649d651de44cb48eb276b0a8609395e24d391161523d93b0db62439c4296e1321a47f28a126858811452b4ab04996e28649c5b86527e738b346c24c61a3e27e29c5b94f0970b677863c12a4e44caf093a8a4ec958af27e8f8a791f28c2b4b2a6e126b09e62aa2aa9c91b24e282998429d6574a284110b1952f)
(k 9 25 0x8a90d2164488531e5e4d48ab09316e1c485ac224661826689a86738b09661ce58c388b70f2204599e613350c9b93624e8d861a3e05556536d272d23bc638cf9ae3acae91b16548c2bd8f0d751c4991f2761552252f08914f48c2bcf72ba25c8f8e71ae276778eb15f24c40875a5e382be87b98e226b882aceb1868d90b6a46911313939c758bb196c28f722461923089574d892708a0538824c995362aa848c5ba726c47394f31e5fc77b3a17628651d1525624c9d8b72ca24e7b93f5842725796158c16e5849e9333bcb29630892ba738b0a7e3ac6589c92349ca8b522866c4d2951276634519326547799d27a26c539612ba30c892ca9b84cd1313b2c28aaf20af454b29232ee2cc58c4cd1539c4984996e1de539471024dcf309f92738e6acce8bb1465bc5988f2be3ccc31de24c738cb42d590c71262f27b85e51b39cb187b89397a9184e5231ce2d846ceb2cc4f46b8499869786ba7614b3dc5d93f25e19d50cef15231c938e742c46d1f08923e79a8a2861fc112429430762c23587114335c9f14329c0a950c8939c5186b8859ee49836c7396716e31c9f1569d86b89b3622a426cab1a4136a7a362964544b9452c64cc548ab17653c6391b44c1fc4f96616e7986b8e714e2dd2f03485e9ae4f8a91461d6298b31b63cc5599607f16e5389311a11a658711622246b8db30c49cb0893a9e1869e9532269b96114622ca789b2be5c44b95321aa18939ae2ec5884ecf71ce1ce1d9260e2584b71614ac162389e6272156498eb27a50c939334bc0ae4996609315ca705ba726395e47d1d))
(br 156
(br 123
(k 8 22 0x54c468692fa9d87f15e1ec4695317691846a9e39c978a884bd4f2e43485ba7a56ca99374744548f02bd331762e51d0d25e50d0868559724dccb85b8f232c2dc8f1de0f67385bb16998bb2c29382dc7f29e4cd1b08f1722ec7787727639d45006a3a5884aca1aae48c4ac50a8a1dc2dca711b32c36c8eaa63bc2dcbb18f2c6246ab979236558a28ab2cc514ac8b31565fca79272a636c9d8aa8db2bc95855a0e48c978ef4cc48c8e91b1ce2ecb133449c5143fa464bc1628e915172514a192324c8d9ae05593e8e8b90b94bc9f88f1732a663d1b1532ec2acaaa4616e474b109335c2dc8e8b12bc1368e8b611d2ad5708daca9b85b9234ac2dcb31960ab46c5b92739ceb05b9722bc5186b27e15e7791529e4ec16eb893b28e264c28db07739ca9a3a43416e3f9410d24352b14e35cc7)
(k 9 27 0x23a39c28e11e9199a0ae8e83b18628e5588ea8215509a434cd544264aea7a5884d8b7246329610a79ce5c88992f5143352b0a291318673873a0e35cc492746c63831d1d11d27c156a292723a8d93b0e7172c782292611d27e23c63932d289d903196624d298f12647479a1a23aa889ba5e1ce2d8c304ca3a5885b8e72cc06e18c5b9471268ea7a2369594e07994e0fe9b953474ae95529e23ca89130a74f4328c71864fc7794125648d5912f08519640cc58693ac1234dd272bc778d71ce2ac4daca2dc4a92f3222a4704892be5043a9514744748396224626c9f94325e1941a53d30c14e28d3713e5cc6590315e54456889156b088e9411e64bd0d12f21aa989189191d2824349f2e439c474b713e35c931231452dc63d0713e1ae499410692c48f1591ae1792bd510ab51c51d1d13e4cc65a2615695826c738b9474c58cd28a4cc67ca293357c51d3f2268d9761562e4db08396e30c9d91308e95e2ec4d9ae23a4f85189195e7789b92b27651cac9ce13728d4b02bd1d13e9b9431572e49d85f1de2b89b8ac8ae41c6b85f0ca4ec4ed4f13b52dc30af0b70a72accd1b626e3383353757c48cbb0af96e8e93b0e744d330bb1592463f9374fc35c4fcab40c26e7392b20ea98578bb12609b99a998c32dc39d4f20e4fc6b91e11d2dc53d5f46c30cc791d22616e578565231427788995632c4ace70a3956a78a395f4ec44cd731d15))
(k 9 26 0x8e8ab90718618617b22abc8d21e64888d12a0b259a4e0b295ab22ca148959622b2a18b28e25344f51b0ac8a191a2bc8e99115a4ac69124978594cd23a42d1f165434b084d89792628a8f8b696528a478d70af11530c758d728a6582bcb28522340e8d222a4f84797a28a564b30c31662f45b8cd42c5948a8ef2564f4578b725e2cc478328ea074aaac20ae25c3b8910ea3bc2dc7591e28c2cce709b31c6d8939962546b84792721a57846c8f0cd2dc518fe2b24cc95a7e7b81d466af25893226616e8d94720e2367593d25e4ac1a5891655b45750d0814744cc8dad208133458a3e11626c47a160712bc53d530b74dc7591d1362f28685e4eb46c7f17911a2cc4991b5e4868632aa0d4cd0cd2b4c48951755b4759b127e574b487223649caa96531a574a399115d5b4bb0cd0e70e45d9071793ac8ea8a0af1a428a8d9d62dc8f92b23a4bcc8b321155bcc59451364dd590bb1262c95210b47c9f83aa4e17924d4f0e70af47477857aae20e2aa95a3e10a0e4693dc55c5843aa3a2f28f89587ba3a42cb71864fc7f0930e712653cb70f747c638f31ae30d1b04995a1667b85100a30c24ca91025d831a409791d48f89b0712b41fc991762a49f00529e0fe25c514931614fcf71335545852f15e2165a4711521ce24cad14f28a49c3a8f72ae42d1f03923e30cbb09314547c2ed795b56505592b3324bca287112227cf712b2ec41d5b04a10a8593b23a8682bd270c625c5190315a1d4778c723e2cc1d4f30f32ec47c9312746c2dcd710726e4ec8fa3a1262ac7785b9ee51c3fa9e13e11cc3454b9)))))
(br 144
(br 92
(br 189
(k 8 27 0xaf13622a4f8389ee26aaf86b95712e938a4a5e4cc50d2912f1b68581022f9ae5d8838d734c2b458ca347c1464a4bd09b3346b9ce1ce2ac39cb10ab1b615623e738db28c9385195e2b4cd0711464f82eca3294948858db34c7f14314e4cc8f8cd15e19a7389b0ab2b44f8578a548c2b50b2b277842cef0bb2b44b8e71394545345f1c6618bd2865794138e42c6d93719a57c3f897ae641cc080f9ce2de8f857aea48c7785a4cd5341d43c8872b64a4938e314a22d391791b62bc7b8e355c454858d313638caf9861ee2bc4593e13955cd711f10a5096e20e15e5ccef16e2946d8bd2661622dc528a717a4c4028b30c592618859a4e126cfa3e05314629cef14a2acbb09318c4a455cef2be38c9b0cd1762bce70bd22a2c42f92913a1d44388127c2f44bce730cf3)
(br 85
(k 7 15 0x2146b91526a26a5885b92e0852f4891271e646c9c93519a53893a521466187b91612f27e6687b97a718519351262bc6d8b72363dc5692914a3f89a8ad1e623ca489f2ec1ee6b88b0b33cc738a310738cac8978fe24e35cbb15930d0b0d70b123c568af14a5843d897a522dc409152b23ccef)
(br 33
(k 9 26 0x1573cc6d8e718646c7b84e8af14239c3a98e0f6838bd0af1242cc5791629c4784e8ad2dc4ec2c54d6841ec392b205b8e21e8ad0d629c2f93f11e2843d90212e3c84792924e474ac939142124738af2ec4cc2dcd308b2f442cc71633dc2f4b31c616e4e84e84d96e6d86d86396e5084b8af24c5d87988f17a6187b94f46c5311d0a730c8d8c70f339c858a10e71b6838739ee186718538c712e34cbd12918e34c618cd14e5641c842c45274718a12dd4504995e15e5888f0be08f2f463a162168f8bb0f630c564d303d26619a859233bca30c70db39c6985198612e5287389498e1047187911f34c528af2dc31ca994915e30d610b715e568fe21614e53cbd08f24c13d3b0f648c23cf313b1264cc7b90b11e28cab8a13bc5d89f8639de5287787b1463cc4798621655ca48fe11249cb98b310764431d4f1763dc61a3ead8b98ad0872dc4e8519ee1629189db36126a990b0af1ee4e43c88b27e54c638a755c2dd4d0d225c16c4fc930fe5285791e16e3dca10d312e6189da9216e42c919573326a4a484f2f42b4bb115216216698c716e2bc5da0e0974a45d93939c2dc738f746cd7)
(br 202
(k 8 21 0x14a07ba5652915069902a18ac97a5b8479591145cca08d73dc6993315e2f4ce92950c21444a965244ec7b8af17a42c458ef256b18b485f5435e4449b117a52497aae5183dcb725e274918c327e224e30bd10a1246911f29239c1890d1762f4448a71ae16e7b8948f750cb6a366140724544ac9f9b64747392f0b748c524892143358d13a34c9a94510b16e2f42f51512652435ce70a534c1a45e8529ae47ca28d336d7541c30c47c999291b62dc4a4452145297514e13e858d098d089124bd14b12e69867471159215150389a64fcab91b2b229d450c32ecf307f15323a7b8518579b64487ba361e69788a93e12f1e63dc8115e52463a5217a618bb07b90a2f45d8972945243dd590e227d0b13525e4a48e8a128a2bca4b2216e36c9d08a90230c249491b6295d15844542964545ba8223e698cd08a55434c8926a30c7109f4c418850471434262519ee524b1)
(k 9 26 0x4d431c6a4bd262ba8b69020d22f4409232be0e4a0a8a11f514a0b622821a42dcb166427ca2a7613546c79a521c6455591155245d8248bd34c50450c798d309d49d7511e1ae4b95e0c75d4989592923cc5d9421235bcc28d70d7294334b114f34c274db13b50c448ada920ea2eed8ab214a618448c714a7644098d18630a9a1ce284798738f22eca08a19621462a85b9a60f431ca54e45145159d31e17aba9412da2da9d89da62534ab883af20d21ad1f0696149c95a05baae22c9190a41c39c7b03a90a5193b13b2b48f84290253423c3496223e6984d8d31412b4519312f452c52cad27c21473873a522ec8aa721b6578a69590b72c41ec6917547c4ecad16d20422a35c598af15a1844592913a6d88914e428674852da5e8ca0850b71d4a198d0f653479ab23345e86914d2c4a10a42842dc2dc9b98e4294d09a10a0f25e8af41c1e49f0a13cc6687b8ca18e30c5e88f0ea186ce84287a5143f8fa1ee528b9853cb708541cc8aae16e5e98d0b74eca68ad2364bc2f48a8e313441cd31913cc2f28383a9ae34ca505b1e64f90217a4ec6118d1072f44f9791de17a4088594a30c890a79ae17a9791b1e625e47842a7e2b22289793e1ae668af10b3bc528c324c4e92f5548e9852fa16e938c313b34ca995926a2deb18b9897afa4ecc29532bea58a1a7e25e4dc34cb71ee9c80e25b97a6148f0d76ccc295f27e23cbb9591b6698e334a3dc4d93521649d8f04bd1d2f49a8c346c4fc579376040854912f12f3dc6d9d93161ee299a521628630d270bd4fc3f9392144aca4869a762bcef0a792725654c8da726382d8933cd290a50a524c35cc32ed61)))))
(br 88
(k 9 27 0x12326c538772ae47c9d82f24a4bb2a25687113b2525b9ae17647c5ea4e0bd5a5750794742dc9195126a4c45d85b8925784ecd31261343b8692941e4ba8725345085d92904d8952dc539572de16e9b95312f38c7991b4749a828cb72945e46b9375ec24c8a942176738989561263cc691169c88f8739d6294b304923a4e4948d352415a294249764745187b11629c2a8d30e244851823cd724c28d3b17a49c5251b12e47c1125196d39c2a29795e3cc2624553902a272b49952a20c49496e10d2525b8ab24e38c8da3a1292ec4b8e715e4c44e89b294c324e3ad332b642c309712ec7387123e29e4989aa162729daf226a554e317d6042fa4ed392f20a59d097ad2ca856b1a16955515093474126224712166a50d071a76c289aada2725c4b69072bec485695321a4749a92f2faa8857c449d9352b897729e41c149271564ec9a96d2a291838c4dcef20e39c5d8bc9271aead84522a9c83513a2048f8292a21c85693915e0c4868a31ce3cc8d9c15041274e5852d21a6ce88112e2de77844a1635c53d6d15556ca8a9a08a9882bd3313938c4cc979de26e8a8e723e545490490492bc4598123624c7393b2dccd)
(k 9 25 0x156135454a499a1ee5288912646c3bc7989c9ce0d26b8498ea29a5297623628cb30c727c14e8391f1893ccdb0246639762bc9d87b4e44cccd1c647c334db0db2742c89c99911e5b4b09314541a49f0970242ecf32a256835cad2041715e4a514e2cc7185331a274978691121ec5189311e5247984d9b63c89388d10ebc95e1565695f18e39c918f313e42c5249d09f1e42b51f09d0892bca702b4f74e4a48eb03a1045396114a598448f316f2ac8102b48d1ce18c3faf25344e97609d22455856902c68798a2956246a4aa214f2769c8892928a9961761570f71572ed3920e63814c3932d7931a072408859ae17d4e44094345451459131274979353a2534a896e061624518810e25e832c408591571d432d07051a723e8af2dc41c658af2944984388aa7232c9f9612a623c498e32aca182c9e616e32cbc9660f250c1284d6340fe134852726688589b2be3bca18f31661e4499750eaa483353902498e4349b94312623ccb1a42945b8791021a8c68bc8920d4348e32862bc598f31264e4db04d5343cc32c38ccd10a5787522411420ea68890895d4d882d32c3aaa21ee2ec758cb0aa29c4383916e0aa3c8a318e25c349512f559)))
(br 92
(br 148
(k 9 31 0x1d62bcbf8f729e474af92b12648cb190b2dd650bd2c449da51476ac1ae8a94626e3dd331272a4595690d72967386b92717a22a858a528e47541091a2a36c4994123a434998e7296b98519694ec48c54a7e226a28bd89baca05ba7628cbda3a63cae9535849f92b24e114ac93522629e4dcaf93f2b251c999271614ecc094536c184ab11d2944746921a14622c579132c41531de9d9ae29c309670fe276869470bb44c35cf72ca5ec618bda7e514999261ee2c4549913021e45387b11221c2c49922673824ca311636257a469c9490d71de2dca394b1d6654c69552ba39c8688107f49c5e8f7282282474558e31766842c5914cc9f89393342c4fd31292126a2a5e12b2a6574a488f5151f04e52f2e626ca193527eb085ea4e514a982dc97a9e4e45492728a17c3f9ee1a48f8639ce48c5d8ab16530c57c5554514558c2dd4f1562ec938a7a8614739d390a32a42dc2dd1f1262ecd312f186c583fa3aa08309812c26b8a08ab2464d473a921ae0fe739490bd3dc5951f0314d4ae91d0d34e4b10f70e731d3346c51c93873947069a3e5b881514b08a71272bc51834d451469787792f4cc9b89f92736cf3)
(br 156
(k 9 29 0x51c2bc518ef09b3dc295371c11de63a3a4fc58d2b0614bc28a7ba4e2560f7334931562951b0d740c3bd132b214e4d4778d70d75e4c486b9ee1843a89f16e19a4c87392b22a44c2cc4da3a5ec474ef24e4d4a984d93e22c1325b8fe1a45398e0251d4668af9433dc214d70c219a348930aa434899b612313e6394329e44c9393325618e2f93f11e4bc3d89314e5294218e35c448ef26a34c519272b24ec819861560d2184d70a131c4488713e34c288ad1865d87386b8f71523cc65cc193b2c657cbc8d72b651cb717b4cc3dcef48c0840ea8696e0e24587b1e62ca498610328fe3cc510d28e897a4e1e63bc99a260c2144978ad2565384ac852762ac4f8c31e61ae1d43bc451ee2849f9261862dc8f15a1ae34a2a988498498638938ea7b842ab65643dcdb26a55424c738ab0c28db4210d1d54709d9a614a5d8d713446d8115519a31c41cd31860ad46c54976bc85b94324e31c698c32b236d6514723640ce31331b64ec618ba84c96e8e91b0b2b66798ab4554109307f4543345b84f3dc48d330cd4d43087b0a71a61fc508691761848185d9ae0fe8a8498b71ee4dc4c93b1ce518860f63dc194432bc2bc278478e710c2d8a72062847504338c498e33347b8d70c223c4d8498fe2ec818990932b41948924e14649c69a7613346c9794f2627384d8bb28433438ca35044ec738eaa38ab87b0fe126114579ae898568890498fe328498cd3bc284751c62bd7b0498ca2dc2a86b26a2828a90d0ad44c9393e07f3345d93724e44c538a314240c738992cc15e10c798a320e2245697b1a646c9a92708f2ec55ce333451d1320645822c2f9a65285bcaf09939c3090314224cab0279760ea18d1530cb1)
(k 9 26 0x7b8618bb11e8a88ab322ecc48a12b618689885156294d724622a36cac8a91564ccf729a31c739463329389b1432c244c5d8a73162bc3352726e1ae4588ab3231c7393325e5686d8a52b22c49b9991ce534638f72d226d1d06395a718388811620e46d8639032f64fc4729e154718a90933345e9691de5e436c978ef34d1f1470f748c48d332964bc2667ba3a38c5e8595374547793b0e34d41a69795f26a52c588af146454999790fe58c93a3e28a435810eb0934cc93915186c786b875a5eb48624f71c64ec9b891891a3e4ac3d977276638e70e34bc454ef14d5644ad1d0f725e5588fa4e0be23c9791f51c29cbd19123eb4855a6622a4ac4ad331c6c78958c72668687792b35d5702057955c28693ab224ec49733026647b94527653497ac25b84acab8a91a62aca59371c62f46394d26629e7789b1ce5191f5242ec06534d450312744f94f15e58c2bd3f16215a5d9370b738d1f246434a58a323a07d0a62acaf0d256ca288f9a64dc9386697638d3304995e17c4795327e2b4518779623328f8db16156c4f8bc8b329c7184f8d224e5586697613649cc3454f3)))
(k 9 33 0x1241e4cd14e2cc408a514934c2d2ab866a9a2d26b92f2dc0492dc3d8a325634c5599a16e5991d0b344c4086752f2865289112f2544d8bb2a41573bc9b8e74cc5d51514e544939992d224e598e33cc4d4478b714a48c9f90d30c126618d204d9523897a16523e29cba94322ab48ab26e3dc9394d0f748cad0a91230c319a5b86bae64f43485b952bc93f04d9de8985b93b156538e717949c2064343689224c348a94bc958899792b42dd150668ad7355300d0f2458668ad04d9865189b9232aa3bc959272dc2dd0d27a22c548691142949189f14e26e49cb73cc2ec6b85bd2f23c4590d2662a4798c22f650c5189f27e4dc459c61ae28cd34e43ac2bc3dc8b11a25c898ab07210c1c43dd3323c15e3e9322621c4812f43dc9b0fe0a52f48e85da625182f53129c1334c42c8a32f48995a24e1dea09e60f746d810bd1ee49cdb0529a69c85d857a5e5981269e91f2dc3487f26e0e27388e8fa14a14c738a303a24c2f8eb0f74f49ba9e12f0a65b8ab17624c3593e0a679898a261b64783e8ca2f65a45d8a18fe14a999152bc5387586520453c7b93d2fec08a28a50e70713dd7114e9c82bcc0979102a08e285ba72759d9292624ce8512262958505b266569961ce24c2bc478e728e53d3926649c16e618ab0be1ac518af0e21a53b069a724d8f713114a16e579390a56a45a485a5e4741a58110b34c538498c32641465ba766b94923e25e4c43ac8e8e26a4bd0b70a730cb306b97a50c35d3f25e17a6987396e17a938524d7062ca853a3e2951b13723e49c579e658a520e73cc2dc6594f1de38c7b91527e988429664e5590994bc3c8a911a1042a82113b4e42487b15a63c5e8b4a8e48c2a4a52c417a5891d146264810c236c2bccb0cb5143e9590bb1967984e51d5444e85e8af1c634c778ab176654ac9496844291241cb08c7)))))))
(br 97
(br 116
(br 119
(br 88
(k 9 34 0x5d8b708924448a4624c5994b07212c9987b0871dc4d96f09b12247c244931fc305532722e6524b79532ae75835c931a65acbb03b9765b91119424c9b8e20892724a91612a5783b94629c244990651265e89194a12228c8d05197a2ec4594926e4d49d91f0bb24c234ad0572646484d8892945b84988b2fc264474652724445b95e05f8da4489917a1889d8a522a0c4998930fe264b309929d2909128a1c4258c91762dc5284c8ae22c2ae195372541331954511225493081922598244650ee518a70578ca5f88e27a5140968f93714a44c891d61268a88fa82122a493108589b22a56d032a60652448aa925bc5192916f2f449a461451d68187b17a1a4358259822bc498bb0c4112938cda062bc75a961261369188b12a9c84493d246648458af2dc48c648918ca8891e0872443f8631490c6264278a310e568190a31241e83288a1a4244311763020f4478512d228ca50712f411449a721a62944793b0d22ec459152922a97215a48c4e48191a0ad1fc991352bc2344d0871a444c578eb1164483f8af2f426e7592a1d66495620616b245492c61269d9432ba5bcad8cf1454cca08bb2724bc24d1d09329c89891a4e2bc1c449c911768884894517622c579431262e45388947c40c5189915e1e81948d1121c8224a73243ac5d8af2dc272c086911e134608bb1462e4451512823045788e96e48c888691392244889b25422c2247712a26c888268622ec544912950d)
(br 96
(k 8 25 0x948ad11e4f42a96909f2444a89b123252558ac97a57449c569161662f50b08b0eea289189f2e64c459877122254958ad24e464eb085912868759030892f49387b23e2b25787708915e8a8569ae2cc4d0852e46384494612a28c9189b18e2e4598ad4cc1749a82e92b47c2589b0af2ac4d53911f57416b47d272f41748511f48c648eb0d717a8588f89e3f8634a890b4649e9152522f4ac8870870c647863a6a2e440cab29c28c5396e0ab0c927c42ca72246b8224c923c325311291e466c6493621a29c558af0e45188a96e28a174b686724e4dc4a95a14527c55a6a00c9128c8ab2521b440d0b22aac81e44b2e4bb)
(br 100
(k 8 34 0x23e2bc8f24e21c8b1224e47593e5143d88b1c42d86920642c438ab27615630912112208488a60a547d811571564e48e92726626e578ee4ac0572448923a49c579390f252436ac214a4d88589221623c9517e0fe598ad90327e9885f84795e498b70a591e5384bc999224e4948b727e49d0d05387f1564896131c584388311d64ec2d88513f2ac48d8112623e81885a1a2666393223e25286a220ae2549e85b13157c1dcab08522423c611114346397615721444cbb23e434858a70aa1f4b9)
(br 94
(k 8 27 0x678a333c8e9492c25649895528a948410722ac128611721320ba3094e15e2526391f15140c4cceb12928c9594524c144528a89461045046113617424d3911f2bc5589195a23e53a7a18e28c578a75f454433c8ea521743b9452b22ac5696111a0e463892252544819611234f48f94526e2ad3b0c7206184568a71372bc4d1610934444a4eb28a40c222538fe10a2493313d12631c3092b4c47909190a15e4f51f2b25f49d8d210a2624d529222184bb0af0af0b63ac368612d24e4710f2474b08309760c2a28a710e14e559122524dca58a31d6584194389125142ec6108f1e4504b90312ad0b)
(k 9 27 0x1a71042e92311e13d1744591118e19e91891a6a0f61d88d27648867aa6085244818a72ac1745793b23e0e44689929a448bb27224c48c24414e48a062e8c4ac227cab93516e0e4c093b1265e455a8a1220c8266a88611fc2882113217c5b8392722ecc08ca13d105290a71144fcb194b2de4aca19192265345358d25249cb39452664f48f93b21622249939112348490ab87f4a48b1463ccc7a4e5ec7f25e6049192b4dc1129483219eb083c8a354c25247cc0aa21e82b98b1a61dc1fc45a3e584578a32a6888429d624e544aba8a22247c4f16123e9d85795724c0fe5148f40c0714dcb096f26a4fcab93b116514c0aa21032966841498105648cb091e4ac9a91d1262343c92285848875a165380c84a9514dcbb15914e4c4888cf11d3acab04285b9465cc75885b322882911a11c558389362fcc08938d22a2b091d28a4ec40ca29432c224c468ab13633c8b0bf2bc206b88a72b2264469613422fc889221265da1a5289d8992322bc2650319e52c9592723a23ab494916b26e4349d8a32f24a46396923a5151f0b48a32944c90324e31c3f8bb1641c5311030824349494b19e474a2b0214b544c08eb20624d110cf21a14a2791124e4681c92a10b276348b710a0b461272a08b08b0a8a684a593f24e4e44c53305129c5158d2fa122ac9790c9a626a424a2a0c25d8411230fa2442449912c0cab0a6a1164c4b70e20ad47c4293323a1249595926a5a49c8bb24ea08698bf12b4a49382108e1444a46053d4c4cc8948f2644b08a729408e3090d0fa0c4b48720c726c5993523e23c518710422dcac85515627c288990a71f4208ad11608e858bb114b9)))))
(br 117
(k 9 30 0xbf07f0be1acbe8431261492ccc74bc22c8f0d91dc1dd510ab97e9984cc4796d2f225c3893d1825851b11a4c4a5951232b384bcbf40c2fca48791820cca585b15e4746988d34a4c4a893329c40d73053a7e1e64ba862ce868b38870a52ac4788b12a2645189348c25ccb01628e8ad1952f18e1265c91911e434998a72dc48cbb12b11a8a8d9146294388588714a43182ba3a2a23585ad235b415c9fa865f81fcbf4641728a92323252cdf96e1b222a4c5510ad14a9a96d07f4645c8ee11217e588d91829983251514a2dc8e89912a2ad5b1190558fe8a96604297e4552323c2cc5292937e0ca464b715e4b88182dcb11225648ca562250d18e07722a9595126a40ca197627a1566c9351120feb085fa322823b8cb12e3051b11b17e4c446c9111b2c4ac8af252434a708c92225c2c52b2364bc458bb129364f34dc1b21dc568a311623d3742c1666c9032164f81966c9411664c93119250c488bd14a4fc2ccb10b74f41fc9f32e2b48c8479762244446c86987617a63886a0621c50c4f8ae18e2e58f10d2dc0768cabe2ceab89fae632c2dc428cb2622e48c85994a44457cad0a52248f0b90bb2f24dc308b91621ec44a1a46d3b29c2645c95715a2546393d2762ec4293312218e438891169588889e9b24641f89f23665c448bb4bc364504889622364493113b1944ed150910b14346587d0e23245eaa22a2222819151b24784687d14e1146489f0da34c569152dc2489489722cbf04794e4343495f25e4a45e93b0a727c6c94142d27)
(br 121
(br 143
(k 9 28 0x2d616e2945893d2ec22d3b0f632c4ed1b0b74ac0eed1879294b29492b655c5c90b29c2b8a89310b1b62939152dc29c29daf71c4dc5b88e14e46c5c92207f2dc871b128a46c9999e0b166c5c8ad14671c2ea8213f27c5393b61c46c5b8cd8fe24e4591514640d6b0d314e27c5c84a88f146454b70ae4343dabe16e2245289910a11e488a332454488a26288948c395f1444fd0d26a2dcab9152bc4b81fc8f10e1ac5b85299e1041c86c8ca4c4959650c21322bd290d9254488579921925cc4884129c12a958ae4544451b1412e4294b593b10e46c328572f21049489722a4749a88c8c2448fa24e43428a4f92b27a434b709f2e435e5b95119e49c9ea7e214514970f624457844a2627a6588694e4cc8aa860b72ec588a514e54cd48a295a244428af09e04727e5d88f2a634d2726611e9e89fad61128589d94632c324438f61292dca993721a17c06b49d3527c8b13f14e27c9705f0d31ac51a562928a91b5bc1ec15ea89962a2b594310d4ec6993525614e1fd1b1454a44d4650ad14a248329290cb5148daae27645447a221925b8348852e4bf)
(k 9 25 0x46c8882352f4549492b137262428244a75648e8589152664fc44a76112244a30a51462484ac9727629cd308b11b23ca515a11648852a6611ea5a6e15a5f82389e16c6988d85f2665185295719c4fc478cb16622c2392f4a423c9b08896225e528cb25c2c44289515c23c46d3729c2542c53f1128699e2522224a5370cf162978a72b24ac8e82eafa1244593b1a642c8705299e44c2f4971764544c8c114622c9d91117240c9f12f16223ca189fa521563b855c318d32ee5052f2ec2b88b2be4ec4bd0315143462ca1a6611e5395e1314448e88d14a2b41d93523218211e6c8ca23a5c8cb04fa6e9493914e4349d8af22a5b84889ea2a5545e88b2762ec2769ba164444a4a28912be44452a6a08f4dd0315d2e440d310cb5ec2a247aa626e4453f1362ba0cabd9531164cc5ca8610323d2f04711e16611e52a6e254514ad2ae15d4dc2389512e364cb14e1372f45733c4dc264d927a224514bd15a13c9d95314a2e48aa560fe33c458912662c4448bb0b7af6658772565789b86c8af2ec4dd4b2164acbd85d5735143b84a4af32c514478911824f8bdaae22c5ca262c255c8897f0ee40c9d88b46d27))
(br 129
(br 107
(k 9 36 0xd917628a4f415a4f55f3629b99b172524a08bfa6a2a2988a72220ca8c8fe28a63ca517612319cb15445388c9b21222e9692c20a29c89cab6272cf8858fa27a6d858d230bb36d651710b9294a2afe28a24e9e9652b653443ad62c24dd411575242c453a621b68984dcd94442be2895b1510fa93aa61b648d4b23c5ac5152308f17626e85a322329c891a6a52423d3108f44423d532b611ea593b08f2b64dd130fc49c8c86521a4d49d87615f48c8992627a4d49d92313c2325050b11943436d611415541fca710d4445055b12626e9a9492264c49f0919625246d88b0ae4ec498b92324c45197e13742c4dd232321b25f94509e0a357c49a1a32d2b05887b1a62344989b48c6083e8b94d44d53d1374642fc47a622be55d1329617e9d85c8c127d1518328226e6d8572b652c2fd2313634cb59352a64ac0ae479232a629c9aa4e08f4dc5c9270ae4ac9a9a722c4dc2943f8431a64785717e4ac5395317c2fc9b90e26abb93b46c4c42c44786b4f40788d88f17234d1538e0ce25c9188db46505970b114e0f84f4a717c2e43c8691122c42e5152ca5d89e8a8a464ac54d1b13c4f80a2a29315448a93725646c2e5a31fc3e88a853a3649c9894527aad85892b1364348d94527a2f44f4a52d22144f97e30e5acb693511b44c57d2b11e574584a2a4e2a2a085ea322945742ed6b4f4d94fc2b41230763298f092a294b1b61dd5106617c2b49f19629c5184997e3268d8c9ad61261442489f22c27c6c8fa2362fc46d4123224ca509514613e4dcad0ee32cb58c114a29d3113f15a4f4938710f20c4b483fb023042453116215a248d31412944c5232e45144ad4129a524545232d62369f8934351f)
(k 9 28 0x434634998cbaa22249995315c3f93129cad89b25e5cc568868ada662ec8991e1828589791926250458a7a938859724ac9191508714e14e1162c50b0e244c3f82b8db2bd3715b09f23c588a72a69384f48f11644cdd99713e1dc8c92e07114ea2a1a28a34c5891311a48cad25613e09f544a491527a4c41d87d10e63c588a2292649352d6b189389f15a5ca3e11e21a2bc222538ae44c5892f29a93893a7a524a290b26a4ac5c9235f40d927e2b8c10fe4bc9c8af15a4f442c8f2621768ca4e1245c886a264ac8aac215e28a234b091121a5385c92e5645993b25626c9311516219c27cb5976122be90b2c215e4985892e6042ed450af1f4435591723646508f83a5143f94b1221f40380e8d34bc2fa362a219c19d152ac4ac4d4d91121b25892358c2452b4dcd58a8ab615c23c631a61c4498388a52aa46c9ea8a22ab086ca821628889b0c946408d0ab4653b4dca7031a5e324b596712648c88a621625450d088a6e4ec29d194cc36499ab22665148c8a717326e4d5512b258cad858a624f464c4cd312768a83f89eace8da7e2be4dc9595b15a162919592c24644f95503b29c5c93d0d946c98a4e0af29425cb105b34c16c8503b8d646c9104796245823caf12424c9f03f91e49c6988d26a10aa095a21a2c4c90bd36425e1d94e26a27c6c8d30712c4248ae14a25c488ad10a49cb914614a25c49cad26e2b6298529b611e5789f09328c2e4a725e32d3147cbf))
(br 133
(br 107
(k 9 22 0x66c4bc2f4bb5bc2ed1f0b664c47c8b30e949492f6252b58b5a5e4ec55889b1e4d425d1555c1125856f13e23e28a3a26e3f84b82ec435bc5b9b30a222cd191f4ac5bc25cdb71c23d2319b2de11e4bac60774bc2c45c92e1fc25c4bd4b0652c46086da821769daae28aa88244650b422c5b1452929189f1234344bc8f0ae498092a58a551452cb112b2c2294319760c152c710a5982254468852761044c8ba26e2b891282a183125e8b726ea28b90d25c42e5410622344a89912b1c4208fa17f4d46c43ea5e144cd8b0ade2c6a484da3a59418d2927614a8684d56f47c3466791f50c52c47d5b136b58b392f48c25c6c99b2861fcb789b116598ab8bb0fe5fc598c136d1b08b12657cbf8d194514518c2b49f2562ca8a8a292613ea5a5e2363f9a607d4dc588b089b98226ea897a2c2bc99725e2a23b86910a1355451f03ba3ea089b09b2ae47ca09a74f4364ab89f32e2249e86725e33d7b0d09b25450d0b38a219c3e8a094a4344d8950572645b99628a4345acbd19655d2b0ad23e1dc9e92b4ed27)
(k 8 22 0x464294a70772b443a3e28c4b8bd0db50438823d2732c0d9264cb0d923c6d8791925b8568691121c45e8ca28223e49cd32e4196a292b27628c6994b2c258c55c2324f4648ad47cb70ce9f9596041162b45ca3e4549989b1661945192213f47c5688d22a5846c9410ca2f5711611968d83285f1b228c4b8870ce29cb115628a1dc4ac59943296918a2a6a19c5145d3021366c8850a295ab782e88f9628984aa3a2462c5271961f4ac8cb1c45888b08d60449d1f1a64cc124bb14627e428a88d91642d25151f1b232c89065a822151b2c21e423c9591923e3624291d24447c4fd514346044586c8821f4ab2942d62081949f1c4288ad13728c53849c4dd6f48c538970ce4784d89f15a18c9a82a0b11243913515c4f48d9373021e48c945294214388ba112b082b8970ca10a568c25e99e28a08f19d271b62b4468b116e1a4488b92562acc1))
(k 9 31 0x4294e28d1117215a488cb07f2fc4b8b31112662fc3493d111264bd0912c64757109550429c6392623e1264894a1271264dca588f12a8f8e2064ac253893132294518bb2661c46b90d23e194245710924485d85116624cc10bd9b61a62a22bc8936c3fa4e8f83f97215e478938949a6569651274bc5989b15628c2ecc711f52c1224f87f0fa2e44d88f16628c55a2a1120c14549495e23c698611362cc558a307f2648885d97a2b49790e18ead84488f15628cd918f0a523ea69790e219c6c88733c1b26993714633d1b0c724c33c254872c41b22f43f89b1722c5270be1b69f8cf0af4dc8f8b325c1226987f0d364c46919099544b388f13e176af8478a51b24483f9515ec1fc6996b14a5885d90a0fe47cad9510e248c46aae2d627ca30d32aea584bd6f33c88847c9ba6a594888a9a86256698575354ec0fe9b89aa5e56d670bb36d1b0650fe48c568bb2564d46785bcbb47c1d91911e4342b85d98e234931291724dc2ecc70a34d4978d323625c24cbd86312a5889795608a1769b8ba1766d846af218e59a2a2761f44bcd937e246cd84789aa5eb785ca2a26a8f8625512b6ab8224bb2be54d431831155748fa361766d8919111b6b2847c9887d2b6455352ca10e69833aa22a247888a321a69189dabe2c22b48fa860872ec3588f23e1f455aaec3a7e0fe0fe598ad1624acaf8ad856943444cf1b603a3d85683dace294bb12922236449091a222241fd575445bc52d512223b852c5d91eb982ecbd22c33c9f1234542ec1dca515a1b64f886b268fa4e6b836c7711e0db2bca895d26a8f9451324ec9791b06795e4ecc70d326c254b11722ac518931669982943f8cf0761ec3b89521a36422c8f23621c304b318f23651893a2a25e499ae2ae558c92662522528f92b2bc4d996898b7))))))
(br 108
(br 135
(br 136
(k 8 26 0x7592f0411615ac14d4b2364ec3cc6516127c594913460d72645d08b5ec638454992f226d03063ac65658b0410ae5f86591b3462742757933c58c97921236684e34dc5443e9291a62dc8d9351261ec3893b13758d332da454e32a631c3295514e23c738f32662fc5b8d327e5349387b1d64ec9495e2ce918ce85fa6a4a4aa97734e48c678d309f17e938639ae294328b98e317a294329a75b51f06ba865649fb22081a6e28671aaa16ea6890b2a2aa2c8aaaba1969a84d9371c44559117b194584b28b32b24e8c896546c1fc658718ba48d1f1914cc39cc489daf616ea58ce9a654c352aaa6a4cc4fd914a52b)
(br 144
(k 9 27 0xb8a6a4ac9d9890575645795f12b2b2b08b0b9a2c2a69510c92b23e868c5d5243cc9a9c62862bca50e326eb689ba3a0ba584349892765b4bdb7e0bca6a6fca898f0fa2a2c58c96bca48a517e8f8148a1aa25b49487b29223c8d9bf01e1f4b085d1925650d15e9b92927622c9f8b094a14a5e99108f47c38865b1223ea68b11722c25b8c725e2c634d2b05d1121721488f10b584c10cb48c32c174b72c230467a1a1292a69b8539c655c9595f21634c50ccf09d524798875ec4dc3888512655c9d92b0cb38c8f8cf2fc35e8f9792de4d4b093b46d6b042a7e2da9d9491365848e95925248c9788a8bcb5e5bc0ba42a924d4a8a6e13638d810852aa5352b16f14a26cac8b0a562789b92b2a62e415e449825cc5f89b13715e42ca6ac24749795f49c29a95895aaa57c8e96e0fa2e44d88d81e1849784d9822542dd590ba3250d03fa6e474ac893a1a544a689b91642c6794915e34c718f35ed8704bc8f50c5846496e294b68aaa3e544ac88fa6a1722ae9f9872ee5cc738b714e46c7591d24e4bc9493b38a7984d45330595)
(k 9 40 0x38209e8aecc94eac89b19e35c898bf11d27c4ccb329a1245c8a54dc5849d13d6444fcb73aa226b486098e13d2452f14923c3052309aac28d80ca609a32665348da6e23da113d2c424431cc111b3469e8614ac3824f4c127e2dcab9352464acd08c8a925e4305716f410b46d491490ba48c3cda34f4bd89f2ca23c898cb60425e5b4c095912ea486755932a684bc97b312644aa9692664bc9a9e644c6596138c4748da3e2264bd5d0b08afa5ea48b09a625ede9891692144bd5d12f694938a4a862365857118232d0d08f6343882dc50ccb2a68e8b987d47c5f8304718894345890327e52cae98114a6544895362432d132925547993d2ae296978648578f349c978bf1c64cca19494dc4345344a9952b260892159304658e34d43244d471a5e1f4a190d58408929416a7a5844f48991f0f323e939221228697932a5243e93a23e32c3ad2f0c95746089792627a2a9a116e112ac96b0c95e4535812926543e91ea88245492862e4b092b12b3045b8c725e4dd1503ab020b75847d0bd92b32d6b0584278e25b94955c126b091313e324478652e6434d09494bc2748527a154b883891a1a42741a4512fc4dca71352968d95904511e44cb917a1325282649a96b29244cb38af1e64bcaa87d0991362ba6588f2263cc7193527e528a5a360faca84caca4356123a2f461099071302654275572dc7191323e5242496b0623249a91b0b348c2650d0f35445296216b19d5649e8d711e47c3ab8268ce683a9722342e4af86526a4f42905ba7a5cc5ca3a1e6998b992b684a884c88d1964acb39131aeb0827d736544bd0d30529)))
(br 115
(br 137
(k 8 28 0x274a526e0b42a91d21a2acbe89517aa88b92d21041c98f05194a588519221228d8519514d42c4294910e2798588a51842c45449910a0e4798bd1729489c9350934658108f21a514528c715646c308ba2724f45f89b28a0a48a9292564d4c089513a2e4bcab20fe091545351ae116ab87115957c5649509ca4e45495aa650c2cd4518e46c5144a8514642bc9307116647842a520ba8f8959392c41d4478652e4c105d457b061c44284f2ae1ec329812fa9c8528621e45449a91f11e1f49d09d4345549a8b12445445d09d5944e55911929654c9b9353521a41890d2a2604ac939136235290b3093214c115129647c959590ae4cc9509c8b116613cb294b49cbd84da522a29789ca562bcb694326511)
(br 121
(k 8 26 0x2723225ec4488d2ca22d6b018a3e5b8a50b94744fcab0b591e8a89a9334a42248c88ca8a4e4cb9351564a52111f25248555135525455156b29a5bc9a8b711a2546097d32e2644753d059ab65585991f12447c5708223e448ba13f56c22c5ca3e3b84ec9796681849c0ed4527656c53a3e5942993946c47c3b9571535ccaa8a72de3ad111432b64d8aa89cae2524165190d6304a19532a24a40869c9514842dc5f2ba23257c2f93f0d69988e94e141595110bfa228183ba5e2065985295147c272528bd29a254388c1132524819652ba238109714d428a908771754d4be87112a594a68990a5444a08652a24f446429c9123a608289415245d4dc65c998632ca5749f92917229c2f88b27a40c40cb326a4ec8a88eab65255905f07f0ee5b93314e1d6af94118210c488971431d417c8a9660ee244238a713c678afb164ec2ccaf9160fa22d1f141242978599562bd2b)
(br 129
(k 7 25 0x2a62ecb695b2666649f95d28a4f52726a9b8aca2a33c4dd2f2be5a43051d13d2224549d95b1726454111d59c4e49ba922da2729a84e4acb524cca0a4e57c8e9491724eca2a562aa17449935292515511390b31565b5112ce1629b85f19e4ec448bf14e2ec4dc9d1494bc5182ea3a2e50d1110759829991b137236504410a72fc46c9cabe2369e8af98b514054af9465248e93b08e97f1666094513a4344a8a54fd19)
(k 9 30 0x5b894a222443894d18267c28a8caae1821c55f0b94bc4bd370c147425c9793922290888a2a0428b2889490ea4d4a091515e244588710ba5f858d4322a52c9f93b0e2214cd899137174b792928a4344fc3f8bb18e28c458b78ee5b89797e18e2564650d4445253547c30458c99a5e24cac9152ae4e45591223a266a898127e4a48c9572724553d1360d485c96e3f9452fe2b68689c8fa4ec8fa5652c438b312b13c3d96f2a612e07f27a9f9362cc3da86256ab88c9434bc19b47c4456522a55c9da5616e27b420bb47c4f56f4cc16e1ec6b07f4dc9995e256678684438d625c294598b91dc2b93328657ceb0b12be3424d8ab23a5fa4e266075ae62fd0d2b647c8c95f05b957464a691f0ee554338050ca50d3310e938444eb52c434a19122725f4ac9494f45189b12622c8f04c89b2dc2e8a0ab66944dd9d1216244dd3f0b7644bf85fada444939530b759c58c7593b2daa484d8bf50c4984d85b9321431363f87113928c5d962302488ba9395c4535a31272745ac894340ee4e4d18414843f95b1622445e49b22249ca194a1210c2449394d4282264b72929e8a084e53d2dd29052a824e4468b90f22824288935e23e908bd12a0ee474a704293a948888a610c488539822822e8ab0b907f26c4e94309d2fc5e8ab1222246703e8fe162498c10b1254758bd0d72ac4e88b23e12653889264a4a5617922d452726349e96d2caa083e9762723a8650a526c4393508f24c5f83094e28c5049c97267424cc11211e4272529752d2144a496527a2425c91210a48848889089305150b9182244711352a650494a220c24a85944149c5949d4651b))))
(br 151
(br 117
(k 8 30 0x328e32160fe658c11371f4388c914a2252b2a65781dcb72cc1e451a3209e488b10e325410a52c6596e4e84dca28fe304588a30be2351b09d2e448d4914316e9e89b8b69771fc370b10af2744a87911c2cd5f0919c63d8a58588af48caf95b12a524448cb24c32c5887710b2cc9e90e0b0891a867195f2b65b93e1969388d93f29a544a592713e5543b885a865b4a28890b74f4339491e62448890323c0a6959a62ac1fc938c68b934e0ec5e93d2925988e9262ec4f89112a2243b8f32062ac971670fa1a457487272224468bd0ee1842e4910f62c44a93311b2ac21caf13e2b64b8b789f17a5749c96609728a4752b2ce4cd4316716e6848ea4e23a4450309993a40c9391b32c3244cd2728a4f4a490316250c718af23cbf)
(br 121
(k 7 17 0x5d8bb4d4af93320623c2d8d307f3251f0a747440c5dafa2fa2e4478ab25c339130485272943b85d03bac652c8f16323e44ce308f1c647c4b09119429c93a6a14a8e865956578b089095713723c8194a2c49e949544389952324e4c483926a206598b12565e88da660fa8f82c5435744646533c47d41)
(k 9 32 0x42ca54e4a293523e54ca5889a76524bb95726e1dc34d6323a46c5c88a848ca307d4444e89725227e528ca92951434d6b44c909412922168f8699392225ac59d3724652d1b35c56c8e94d2aa4a4a08b7a6a232609211922da888514d75245252317347cc70d72265bc57939222324b9a1a12335c9a9292329e8264888a30b1454c3a26484a594913e1fc698af2364984c8d309944c888638d34e4a5855a3610a28c859492ec34c7f0a32bc8fa5629654442d3f282484b991f0a327c95a860d74dc8691f2564e4b993d23224c4ed3f222226a891d14b50c3d8608b61824f87f2c62bc479660b923e6992321a27ca8822a69aea4d49fa3219c3b98b16650c9b96e0b595e1322cc2d9ae25cbd8579762a2859430fe33c5455f44c4f9211a14645b94123a938a712723634c578a3246174498c92fc42c9392b27627cb18c92223041f49396e47c519c70a228a499230b64748a93910b46ca18a717e52c579962161ac5c94913e1dcbb95714e46ca59231662dc5f91f10b24e4745b94b2462fc8fa3299854444cb3256162b38ab14e32c5451f33c5c90d09352448c4e51b113444a28c923e4342354907f2e49a8438ab32c2c4479a65f81451f222246a493e0ae8fea893528211c4f863276234a490b1329ba0605ba4264cae96947c9b94927a4a49a91922254426463a2a44c484a28b615e9c8a597324c58d4311319c44d3f14b15e9984786496e5d8ab12122247c5c8af48c1329191f2da2ec8c8b9474246578b7a266585788f1962dcbf14e26e5049f93d2924ccc596d27227a8e85982b52c47d7711e0f2a284ea6a13a8989aa4611d4dcbb46ce3)))
(br 147
(br 121
(k 9 25 0x23a2626a9e84a91f4642ec32d1f16215c4c9032aa4f48991e09e5594523626a9b8238d62e44d46594312e5ac8c97d2c212c649392b24f4898ab2244dc5c8ee23a2cc44490852d8f23c948b08a5aa267d531595fcaea6e09f48447ade13e57c48a6a2f60a647a862f646c8ea7a1664f4a19352365544f13511e54caf1030cb5445da3e2222249e881a324e48d8b94eca703b95e6443297b37a594b091527a4e4a295d2be9f8a189f2be4d89085588f92e57a561321dc992cc959962345d93323a9b88894e4f46089589e2c4124a512b1964b8b91362224849997f22a478af8c791e8c89595e2e65449e919135174a695547c484b08eb26642c4d88faba52c2745ca324fc9f02e92b2644ac4789b654b089595e6dc8c8aea66a1825c7f17226c4faf65b88c8bc89c96632c81919584c88889391a652c5d97917ab98af94126a4456d0bb14a9e93311f474544b087513aa18af92a12a11c5391f2bc2948896237e0922f5a94accf)
(k 9 32 0x65a82554a893f2c648432d0d0ee282264b0a561962d8678a244c4a4a0921294cf4d48887727e57d130992244dc9b2320f616d1f15f5cc42c909111364fcafa5626ab1852a3a14123e1dc7f2dcd70c1222a9835c974eca5835c7f2224fd230898ab35cbb055a2211e27c4d9821ec3e8b731c33d3302ac4ba226851310b35c8f91d2be5344f9a626e11e8889b22a534a292927a3048f887067a224f4b78479ae6989116e32ea08a0abe4648ea36242304a09731224f49c8b0a22ac8a707f1371391761fcd7276889450a732c1fd352562fe9e847a822a28c886888a329983b04e87f11e8887956423c4459b5345cc1749a90b2822323ca6e11e5588c89e44c9593d2461ae4b982141445af0ac93e8e83264343e94e4c85589e0995fc9f16b232db84f49923c3c9412c610d2649715153421a88b7a69ca2a7e11e11e608a0996af8478bf93f1f44459b2324746088728257d1b0acac2294274869614445e8889626781d8c91961f43ca3e81823c2c45735d4310d1562d64795e08509ba229999d312282b095327e4d4274711224f4a291b40c4b8d09621ec4cd390cb58c5c881abe1964791523a50c578b72fc23c50519139242504588c10b091e4541f941265370b3232278598b98ee4f8a089d4f40fa4e88a9321dc9e84f13d2944f94132c6840963fabe1824c9412664ed2b047a3246c4643053d1769c84dd1b5542be9f88943457c4793d1560ca8e89d07b1628683b93211e818fe2524555712107f4744785d97f5bd4307f11e4651103f9324cc8e83fabe958a188ea7e2564c89cabe64cbc9332ae32c3311925619d3b0892b21e45c9390c15843b89910e4d4aa93e5384a51921a4fc9a94526e4f4c49412c216e8d8ab0f64e44485b97229c46cbd0b712946cb11110fe4b91d0b71921d44289522a224b691d28229ccb2fceb))
(br 155
(br 121
(k 8 22 0x4849993e69c4590b16f4ec6496b19623c8d90b5142ed1f19652c9f94d2ca31e9c88fa2213e515330a3564484b1ac235e9483f93f4ac28c1fc9913a0fe528b911625c238cb3ac27447d0b13244427d330aa2945395923c47c4589f4ecb70b8a725344b95325642cac941143484558912325b4a4a3a44c28a5292913e42c8f94322621c294970b64cc2944f97623644c9994629c42c959135644a51d13910a184389412225249503ba72444b133c58d03)
(k 9 35 0x1322c4a19ae2cc658b70e22148a96f2ee8d91d2562324b8a48b12ba434aa97f2da5349a8992de4548e89752c1ae8da3e27c9d86b92b22a19cc10bb4a455d510b14fc5184445182ed7946c1fd4311126446c571194ac4653d0cb57c85895ade474d70d71828a835d5147c48c8aa52899212c6196998a708d820aa232c9988d2924f4ae94133a1114ed610cb57ca9888aee2229197e2229c89d9622e4528a716151447c8f132304a685195b04da7e8d88d26a27e4c90b22a13e6088c83ea46af8888a34ac27ca099605f57c3b0af94a4786591b47c2142e5352fcd740c1745293524657c3893f2de2824c92919e4444f93329a28c9093916e6388991118e24467921272ac8af05fa365049591911b0712bd1126a544a688889908e224a6a3e2ac444bb12e132658a589dac6524c99410fe474ac86717631cab94d28a5849f93927c47d0b0cb29c2364749196526a6a4ae94b22a5c57529a2ec428aab3a23a9c93d11d4649488caa2444464b7ac22822ec584c72364ac53a762bc0ba27c5c8b147d631231764e4ae94b17e25cb0941564b738c2822e53914e244588ac83ba464844acbf19622ca08bbac22828a96e07f4ac658c2246a68608a350c5585f90e0fe4550b09923c10a958bd2ae0ee3083291e304488afa920a54e45885b8c2524a70b74545bc5597714aa0830a6a26ab688c96142d1b0bd122254a693f32e2744c88f182578a692b52c0be9597615e2fc9186b0771828c842ada50ca990b35e24455a6617e454a192111e4b83e8cb40ceb))
(br 143
(k 9 28 0x2951946c16e8d8fa2644aca30cb534648c126a1132564348911e29c948c71925045bade4540fa8c8b11824546526613f42c5b92b2924cc7711b4f41d9732d62ae28a6586794126a16b29a5245135c89a360764b83e93e28d030a32264ec90951196504bf0a312e5acb993d11e18222c9e9962fc579152664fc464a4a3634ca08c914ea186b9294444f87b17e16ca193a48c648772a21fc4b8bb1122342664e9962364a8bd15719646ca50b72bc2a2a291b26446c9d9622964889091b276b6913021d3b4844ed351434cc4cd2311e2fc52d1b12944d11038aa216e4fd411621dc63891474e304b96e2ec4a88911e0bb25c4a8cb11254d632e664cb689f8ae1432dcd314361c25ccf0ee21c11e5d94e28c58c50cc38a72ee2759b2bc50cafa6616e2249f88726654c5c8a74ec8185ba360d322a4f871a7e13e998abb4e15c658a88ba29c544651122445ad4905c96ea0867a5628a3b85b8a54747d0a8a4226616e30a8a2a29e9152ba066a48d7a520eea0853ada1a6276b9a2213e818cdad613b29c16cb750c514cf0e3474510b18875dc25d9722238c4ac9e88b1965b895b0e14e2249109a9c64445b92927c32e454d32beb984f97323a2bc8d93355d6f11544cf3)
(k 8 35 0x4749ea326b82653934cb789710333c4648f2a22a29494d2b225613546ca896735d4113e11b4fca70990d7146ab95111e324ac89f52440d0d2424cc232649d626a8188f2c626cac9132365f42b8a89ae454a696511a5548686b91311e33cd30cf25c58440ceb27c40c8c94e2564c891af61329a86b98e9f96d44440c529960b39ae89834d1346d4309589e972434898cb40ca688f12e27c998d31d6484538c757c0914d44d88d29a5448891d10348cb79391111fc4fcc72865144792924246cd71964ccac8eb30433c32c26cc10fa524a182397618e4b86b9562c44c96f2aa56c35d1329a56475aae28d0b05f9a6504b588916629c9e94d19e304af13b1324d45f9c612313a719712c6324ac9512224e40c64288d3ac438858eb27c14c9710b2645649b0714f425cb11821c624659a9a35c2ba75871a461e4b18c114a42c4c93b50c46c7591e2bc6596e2ae4acf3)))))))
(br 100
(br 119
(br 121
(k 8 24 0x4848f86f51f1744c848a9227a534a490a0ba899811495cc29c5d897a4e8c8538bb2562c4af08f4a415e5584891e15e5388f9c62422c4690c62544bc9992727a5e45251f1dc0fa5588f2662bd1922438c44a7624e47c71a2226247caf93b25e5349a853a3281845822d2111e29c3e9121322ac998b110a488312e41fc4593f25e4aca18b32522fc5b8a727619c4c89495e266478898bb24e88855a069c8a6847a322bc1c8a72e21044893a4e87d1121129e8850ab2ec8c92109d252a892f0ab5243495b21610e2ece32662525b89ca8a1571ec43a7625e49cbc8ae9622dc7712709d43ca710f2be4ad0315724e21c43cb720621e5391308b42cb95ec2ecb12922642d8b30f68f88ca06564b794327623e5395f09da06458bf15919c4845393144489899a521c6a58a490343c52c9993f2bc4ec5788b2dd0d)
(k 9 29 0x45a7648c3e8412b2334759372924cc958b30cd06131c4893338c529510ce42c9b8ab2962c49489d1222ec2325283b1265cc5584f9763b85da26478264c714b5cc558488952661c442d3724231c438b3256474499d62a29d90a1b11224c9872461a4908b12662ed270a506718e4289910e29c2e6638bb24c2d8388d21d69d92b1f45fa5e12613e4c89ca762fc8788b176a184845897317649ca593b25697a9a11338c53b020b611631c908cd10b2ec24c9b14e2164eaae1432e649a1e1362324c84d21e2e82624e8b955c9f1194344f494951232918208e32722ae29875a5e0f65f88793e25e8c82d97610ac187191942c2c48706392a278978ee13a9588684e9721f4990bb13a53a765b823c9d1122c45841f4b74a4538ab14a2442dc8517657813e4649d2dc5984794e2bc624b905d1ec4844105d1842147114a27a588a5899a5e9189094d434515490a722432a908a750c2149113211631c5d84325e4852924e8f897a060891b43a85390d3520ab2253b2e60aa589190c498844b3a0eaa88448b21c44345795713e268268f20ea4889b10d17422649c2bd0d08f464891365d8ab85891e434a192a17615e4ec5b8b313226ccd2142245388f15626d0b044ade434a285892a2cc958a705711ea18899322444852f0991445149ea328f85653114e2164e51940c1d49584d89f1564ac8927a244858d260890824cb11dc4e93f123464544909232babd85886752ca182ed273ac1763e84e9562bc388c114a0c44849f2621ac58a522962868f96618e8784e847a52b084f9190ee5381fc53a4e4d8a892f1265843889915e21c209190622cc5390d40c27413a9390f26a9497e18e1232dc9b95722629c90a529586384c537286524959761764790d2ea2e84c41356f3ac5ed831574a4ad8a1aa24649d93512b484b1852d0f4dc214ae8c725258d2f17624248d1f123434899c6071af21c85d9622ba949514e511))
(br 135
(k 9 33 0xab8719966049d8af146304a69a90e34ac51436d4d0ba8f860a2a26a18e26c5f8bd9c64753d2ca50c4bc5390327442c4ea461c64f8af05c9513cc57a3e08f286488c72e62fca3071ac22bca1a5610b0ba2bc718c26588e8610f32451505713625e71871a566246391b085274a6a42a488a9514cc25cb38b317e29c4848f14d304b110b2dc38c4d92b2be36c9d8c726e49c318b72064cd0d11d162bc84dce32de634a69830855444c8a316e434b295d2f24cc9e8915648987138c9993f3525e49e9ab3025ccb28872922fc5c8a716109f1c50b27609932ca4a6a0e28f8c111311e57860860a169385388f28c5848faa21c66384ad0b2e223c6091327a5452f1512dc588958b317e11e6085b9962242ae3ea6a0feb583fa4e524a890b15111e7188587d46c2c295b2a7586d86593686844c3e86b5845855116223e4fcc10cb2cc44d7b21a79a522c21962be4e9290822dec496b26a514a88a8ac20ba9e9d62ce498a51221226085c8e2122a683f89d29a8f89b09f4cc53432d1f40c4a457c9e927274868a591e16eb484e8fa10a3896b2929789790317e58809e25c9a89d2944586325e4543387f32ce30e30ba538c712923e2c42c4471274f4bd84e8a610a534b90ba182538a893d0e23045c903122b0828c852765248191f15e2c4208690da2444a8a70ba4f515129434316528b916247c979330fe23c539c679a622661e6948799492a228cb18b1a2a294a692b4dc4cd431661c43cc5f96224e3cc2e89747c27481a760a74cd6d16d2c249c8f8a719647838893a567591b18e13125c4e87b2d6594659232524bc4783f97e4d44c84b94a2622c45713115748c948a19627585f91f21c27cb694e26a6385b4710c6959c62e625652c5991519650c4a92129a24ceb2a25f48d8c70a71162c5372dd11)
(br 143
(k 9 23 0x40c4aca7065aae8c88c96e4f412129d4510a58c5b9272523051b04f9962dc8a8b91764cc9e91b17e2452f0cb17e898b108192f2fc608b727a465311032bc4f489a9a14e5249098e17644c4ea222064457311305740c770294bf46c4ec98a2211e4f863a9a16c4593504b94a6585297617e4485281c9764e8b909f8e2588638b32642cc97a1609f8fa12e9887f18e4e86116614d2553b0aa266a28711313125c85c8ae2628e82cc972c423c588ee2225142093223a2645d2dce30a714d27a9391b0af154b989d2160fe15d2b12b1244dc770972062ec5785791e28c2a64789e22c23cb305a124274579961dd1912b1c45c8e30a72162368c92929a1c49fa1a07d25c588b28772645788b14611c1dc8f1314544ac9097208e5389599627e5bc9491b1822e4588a72cc5150d2dc5d16e16c5c92913128cd3898a2a274868a4a224fc4454311148428d510712c41fcaf05d262818578a30772944345d16244895996222539352fcf3)
(br 147
(k 9 39 0x4cd032c65ec959435949a95529a584ac95310e14e9496f1fc9088b023cf34dc9d9672565d83fa7a474869130892661dc3cc1d94e2665d96f27a2523889091e27a5995e10329c9d913053a524649b95e32c44d3d23a434b392b25c2bc2bd2127a59c8991d2524355f1130b34644653327a2dd2f1332062c48696f27a44c5b89e2264a49ea7e196ad82253328a124388991722749f04490d23a464248912425792b0fe26c5d88989b444598b936c40c65a4614e4a51b1131292422624e95e5bc9d8a1a222fe2487709594e26cab1724dc29d1b24627d1511326646c4a498a22244388b11564e45c94325e484478b72fc26cc71190584854645443e9964e8711224e4348c122211e1f4388414c4444ab09e9312fc3b08a9962382fc7d0d21e44c87118246cc795309e2144888915623c5311b11e2244a499871182224cb1569b85284f49d27613c1d88b2dd2b12b2c22b85f96616e2ac771312c44cd0307f13a6384287714a2ac4f97675855d5f26a176bf98f2de36c8d93f25e3ac8689ea7631c3492b22640d0b)
(br 151
(k 8 31 0x14506742c9d89092e1a45289119a474b693114612b32c2644293719613f0ec95898a6e52c9d08aa464f89fad62463b83b9462565784fabe5b84e92917246ca497b11227c6715625642c3b92e758659e60fa818719452522e45590b2363cd3305ba2a42c7189113e48cb99492063ccb30af21a38c8d94e2362ac454b314a27ca1877262544444ab23a5bca295f2aa4ac528b93aca193711946c444b726a4c52307f25c4e4b10b611e5784851528c1fc99a061c627c518cd12e40c38c7f1c42dc6589724c1fca712b08a50c528b12622cc4f9514a41dc31a94a324dca28a8a7a2a2ae83ba6629c9a894ac243429c8d9c62725888c8e27997e09d61c5450326659c858e344c3427184893921a5b491aca484a48ab0e32cc23d311463041667189ba3688847a262b62ed730599c611d3b0bb1c62665b92311e4d48997308d94a264558a355c8896513c23c16e71a162e48984127c27ca712b2bcc7)
(k 9 37 0x24d2123a4649e95121a1743896e584a69390d2244a485b9662244ccab14a16124ca58a51563cc8aa360c738ca8a760eb584990f31d63b8b102dd2916b4c43897e4ec5987722a2644d95121a24cb1a222465d89a8429112fcdb0889328989d8bd93d0da1c42184b1624ec3485b0ee4d4f30bf44cb69512322643cd0d02ea366d88925c286898a18b74acaf0eb30425c9990d0d63346088b1462743ac79a560e31668d9350eb2f66589091b1969584e8ab16619c484cd4cc274a306924428675a2a1e638d310a31e618c59aa20b738c4b859a36888998eb2463b85191b26cbf079a225245196210a4ac75888a362224385b8be2229184c8ee9f83683e9111fcbb1232360853ac9491526a13291a7e1a4888a32da3049d98e11b1e6264b08471762c5490b755c4555108b166224558a53063044b9961c44d9112da4784642c9c65449d88f1961ac5d933286898a1919272444608a311b32cdb0cb22a1d64e94d18e2c45d9432bd370e326e534aa9310fe24c3b9992da2448a85311e56c5989ba864346d838d1144c578c111228c6593e2362cc0b346d3f2e27194313e564a88a313332c3acc10b75bc55d2108da6e6d8389e62c50b04449d2ca574b68950aa4e444891162434ac93b4dc21a8c89723a319352d65145c84453722a434f32c21c48d88d92681879899891842a5632cb08712fc9d8c14dc4cc6911531c3ccb31362c21d68a8cb46c4f9130c709b274db0ee1e6818758b342c2dc8d92b22642cb106d97e49863976af83b881851a365443cd330f62dcae93919a5f84f11e16c4989f15e236274a196f1c624c6d8cb2be2bc6089913e23caca2a42c464c70af474a7))))))
(br 96
(br 148
(br 117
(k 7 22 0x9faf62dd0f25609e5c94e4c44dc9991923c21cab116222468879461190b621c9a8bd29c448b927c4ac86926256444c710f11e8d844a4621a23c4994342c27c23caf1c423d2f09926e21c238b11722228c9330e22324788b11a31c57831d2b1ce4991b02392697886a165989387f21e2bc4999611927c1668caf65549b86928a4c45d93d17b2c49587113b2e49c85ba1a2ae444af11148c21a654af1432f49d92f224ef)
(br 115
(k 8 24 0x1722ae5e9726d93235c8f91b17618c2583353528c564a72245985395a13d46cb10992dc1d4448b30e22b42b86d10a31c4692609a95917646c690ef3348e9a9224214b916e0c6468b32621880e46b2ce558598711129791113112747ca291d0822ac35c8914e5644dc56a5615a3888f8a726255c8792726e50d5f08f2dc12e8d8b727e4bc9597d15656479972b283353511e3bc4555928a29c35d2b11324c2b5432be1de9e89996e1568e9514e4444ac91514e25c49856ace49c9992b1672ac28d411b614e5999624e112132ac95f15a28c88a262aa28d1527e272598bb09932a4ec6687128a234ef16e2e42245992b0fe4983bd2b11d43ca71194bd7b)
(k 9 29 0x9327c24ca72820ad08692646a961fc2249714548c2589b02dd0f23a5048fabe9584f15f5745d91910f19647c5d89f4d454c8992349c2dc15c4488f13d4bc8c9264dc55d3521a12e6585ba4e26a24c8790d19c55ca293d48d0b35c5453904555744c8692b26e2268f92135e5ec9993f24ea1830e8f84d23a23cd729626c5595f10b12c9f92f12e2dc638851268d8918939131a48da2215f1565389f56457827d2705ec8949c9985f16657899a2a23c44cc727e2dc32ca315a26c55c9313f11249c3f82894325624d1f0ad46c2dcbb12e28c5985697a14665a160cb1ac9589711e1c4a890b1ae26c518b30932b48e945137654869311271361fc8590d2e42265797a4cc22485a3611232c8d88d95a27a478b31468f895a22879b614347c14ea189917226cb70a766c448445371129a84fc44a3e2d82e51f15a128888b91444cc9391119c2144f85b1122cd5913515a348b993f0be4e4869332562b44ad112bc13e2b51f11c2228f8af32c454538b111228d4b1730a186625d1f29628c4d8961665585c95327e14e9a83591213e4445ba3e2c447c5b8ad42c44c9f8895ec1444b09b95329655d792622dc2251f4f429d0d43c979e624e4d44d44b27a2f41ac990d24f45590f0af4ac89823136ab9552e61124683521623c272b9a4614e59ab22ae5acc59770968f8b49722864ac899ae15a10b2f4891162ac4d8b591a2e4bc9190a2112aca8a14547cb71232ae62c8f8bd2142ec8f8b90f21125697b0ea434428b311917247c4290d29c2ecac8ad2be43499a1631c2dc8b0c72ac4f45b96228691a761362462fa5752713944c692761ac95846ab2272539194442c413e5d91a11c9a93b0622149190d4c4ef)))
(br 140
(br 133
(k 7 22 0x6511e81897082475570fe36c798cb1464cc4bd1b21a05146ca28bb1462965b89a93e48435c22c9f12440c8f47c4353f05caae584ef0289ae3cca593f1de454998b69132762e48e90a23a658b6a069b8499571414547798e0d606521c8511623c818a30fe50c499d60ca1d4ab0638b635c31c8528a2ecb589720626e5848f1b6434514f313b50c4bc930d7474558b71963389b93f13759c27d8b14b5144b8c728657c479650c713e4287f12632d59)
(k 9 32 0xe710d28a49cef13e57c2228195e2e49a8d728a1fc95b365849789309946c2bccb16e31ca70c728a8987391b36c9182cc5115e7982667994e27c899231ae49d430979134cc4f92326e49c778f356c39d410778a749c5193f11e32c27c971372bc638d70d736c36cb72461720ee3288f17a1ac598ad0762365188903f99acd842ac60fe4585c8b749c639ce2361ceae93f2a24ec918cb08f3348689f1ae2bcab92652c26a5386b91d2824c4a893321a29c9340d1f12725e62c6589726a35c4fd372b61725b9611375142488f15636c8985c9ce31c918ce0b397213e5e4b394314b3bd272562be5189729c5589ba225fc57899a7e266b285cab612424c8f2c231c6d923226ac88f85191f0fe4e45689b266264b915f46c36d4312e54c44d2709f3cc97825d1f2dc5785189119b29c578b316e4c44b9ce1322065c84c8ba1724484c94e2dcef0a70ce4bcab0a09de36c5b92106739c8f12b13149c5993f10a2065c88f2462dc6d89399650d5909923e4c45689116e14e4a94b1b646c29cd72766384f85c9462b435cc72362544489d9322365384495e5645b9268a89f8c705baae1669e85b20610d4ccef1334d43bcab89f10e5949ba76444498959ce2669f89595e11e27c9a89327e638afa365392325e7584bc7388f22427cb90a335c39c7913628624d1b07547c168538a20f229cad08f2dc29c1442dd3123c950ab14623c4f89b12a2dcef08702895e2244f8751464d53723610a1d4b70751e45645b08908927d4508926c17a4495609e8eac483aab25c82895a328ac893262052478d715610a5691d28a2e44da8212a2f51106b0a716439c6b97224655888a3e124a28ac8ca19a5688a08f0a22e49894111242895434bb))
(br 136
(k 8 24 0x668693324342489512b1960b6538b295a4d4c68988ca12432c244e718e34a661335944c458a723c850d331345a42b90d6242b414e6691312a2bc879951623c85d10a2bc4f85914e2ad3118e99858a1a3bc248b98a60d72ec6907726443c935e4312b28268595731463c81fc792b4248a712abc849d652c43bda90b34341221a48d28629a298349de2dc5a44114324c539352642d28d8c716e6249084889a4d4669314ad1f0d49392c48f8eb04a8a72657316e162298478a71623f848aaa1324998905391f33579085154245951762b424aa215609929cc69512a6998b32462344789328644c4dd0f1de31d5909f1271dead90f0b68ca29c9c9215445451308f24c8d8c726c07f3bc489412622b458a6e262335391e60af2ad2b0bb0ab1fd5904c8b14dd0f14126216eac98e2da31c931591b61e5431392f28d8bc84dd795cc5689147d15)
(br 144
(k 8 24 0x8f2ae46cb48f2434088a18db1746d8f34dc53447cf31b68691d08fa1ab4847d350d74351b07721a332739261ce3bceb2243bc9bac20b42542c421a66866a6e5189f17a4491d05899ab48b48d2312b089213750c8d90b1264d81d51f1043ac47d1b1de5682c251537224ab10d0468ee3c8952c2104569511569884dc892162ec208b70932b423d311372ac869410a22c850c4da362365d90b0c6b12234999a1282868b705a4dc3a9154ac39c4fc449e6534a189b2c256c3c89b9de1364a87391e26e5b8db28a48c4990f12b42d590690ef23642d792c2434c70e714e0cd1a15f4ba8e74cd7925625e8a85ac8f1565882bcef48c22a22ab221a6b93512616e454db4e442c36c55d0b1de4287106922428c770850853bcbb04790a24d330958ea738214771128f83aa822ae42c779360d21fc3b89306947cd08a72b4b9)
(br 152
(k 8 27 0x23d152bca28a189318e5988f95a11e5d88f96248c43c2f424d1f1b6238a704fa3e49c9596e13e8a88f847c8f39c81aca2f29a863af6136658878638e744c938bb25629d5911f4742b45d0db1d640c7794325e918238bb26a56426c8193b48c3197b0ba27c3a8cb22a15c454951247906510a2b2114c70d22f424cad17615aa28ac9462b2488b2122a88478bc8ad11e48c4ccb11d64742b9611b623e3368a9231d6474bb1e4564590bb544a0a6e0e7454578c726e4bc7591d246544538ac9765588191316e4d8d727e4ecb293d14354c978f31ce2dc7596f256254b12c22062ad1511536c595450bb474ac87798e18e39c8192611e3bca74e429c58a1a26624c6d86d88512210a328f30b73bd151d612624432a0648c0f277976226738710750771a47989594e2451f10d16b2448ea820690692149317622c488a72b4b9)
(k 9 28 0x11f1ae564588ef11f2bc4f8d249c50d151591243bc9b2c212a2063ccb31ae12685897ac210b454ef10b23e35d2b11d32c2ccab09f08f2ac6b02991ea188f8772568684f50b10b5846509f1de1268a9361452dca991b12626c8a91d11b5a45593525658932047af226d692ec2868f95a0694545648193519647c47a1623e6d88f834a2a22a3b88f11f254759611b64348daf21792dcb11762b438a6e08a8ee40c1b15650c858459651262cc47136132328550489265691d05f1333bca28eb1ce4fc93af62ca0f4558654ac50c2b448a3e4f8348771568683a9765c84ac2d9274cc6589b0ce22cb291d1d60e723a5eca88cb4cc89a6e27c578db2064fc919611ae9793f0a74dcbd9512be2cc5e8ab1365cc2f5272ae32c3495915e17246d032462866b8db14344d3d12f1d62c45c91b1b64dc9fa1a27a44c44d1b31c0694f4b896256ca092f2562147395726a4ec5c9512b227a899de0ab9e65b8869d61468989313e40c1128e95e14e2c84f4b7564564918d226621a9392b0964dcb58af2be23c5b9de1de5c826e8d9511263f85f1de4ac579ce5d88191308f3bc9a84789599ab1847926226206779720b93bc9a98e1723bd770ef14e3cc8e8b750c5553b03f8c7264738ab91e50d5945539))))))
(br 92
(br 152
(k 9 30 0x3ac3bc73abe47cc7877a461d6d08b29a62be5f9490eb1dc3ad7514940c44c529210eb48c2265897a2269d88a9b65244f8a6a6625e50ce313339c538af94d0d34bc939372965ac529a127626c3888ab164cc6d8429ce87857d0f24e6049f93311631c73a5224644c7389f09f4d48c8e347c2fc9e93313622c4f89d12226e8f90f40cad09327636c25c1889f1434550f24610f4ec77a3e21e4cc8a90a13650cbd90d1ae39d4b12b11544d3928227629287a522764cc4889d23e4d487a0625e1268989b1622949188a9ae22a8f89785726a47c99a0622a4a44d93343c50cdb1d434c9c89ea8645946286206274ef26e4a445ab21465194e9c9de18c3d90d0ef4fc4549f1364dc478aba462524587f12f27eb28970eb24615cb28b6157654219452769989f8e35cc4bcd311535c35c4985ed15214b99450fe1c44bd290ad3161c45105153499a1e26634c7794a0779263093923a1390e2498ca1fc8696514a1d4b10eb0ea9384f8978e30e352d232664fc5343112e59443c63a2a49c69a3e07f22a8f9b635e2521889b0ea2c45959508e4349c9ce24e26c8f8e71ae36c568eb0311fc2888f0a324c4f8b111634c772dc13a8a808a5f80e56129c9cab22ac3123e0ea25cbb10f6840e41110f0d2308bd0470624649b96525e47c3c93938c28c4e8a22b43887796227c39cad9592862743bd270854fc2ed2f17a4ec29cbf13343c6985d8a725c2144ba3e14e4f825d1913a5e447cbf2c23e84ccbf23e9489d9191767194a0a547ca18e312e14a9b8270e22c29496522c2745f81f4710f24f8ab14a2f445477025c31584a709d062248ad1ce9a83bc8f9464549f8959d622c4b842a4e43c5885311f12ea283c87539c7196e0ee29c40c3b88511623ca68e3096ac89717a39c4f90d244f3)
(br 144
(br 121
(k 8 24 0x428ef1ce2ea9a92f17e26a8f873afa8788f2862b27796f17e21c4f92f28a4ec8fa5210f565610690454d4ad0870c223c4b8770425248e85a06112c8fb4213e43c454bf1ce63412d331c65e89a8e312e26c12c3d8e331e6841e97d11e09c4293a1d69991d1c43bc8f8bf2c415a139392c25645e8ef49c4e44b8e71731ce5d88f94e4ac2f28fa4e25675899a3a0d25e8458a75641de3a92742c47d0f11f12e948538850772b45894d10b5ec9c8bf2525853b2942b42f5351ce47c1a49f50421416c85a7656c49c772be39c10a51a6621e47d1509f3ac47cd309d0f24b84b9c65b85b843c5b8a72fc9383587e47c4fcbb1413bc14a4494613c8526a0211dc4bac20922d6428c22c24382956111c1d4350492c439)
(k 9 27 0x778930ef47c8794d04d5373bc528d311e2fc6392717a23e4d50f1af35c38cdb0d724c286d7a1625624e8f886126634770ef2acad0a326e4644ec8ca2a10ab98bb0ad92305697652ca290b5ad492ea2828a8a50e24ec9a9273bc434a493b4cc3bc6b91526a1ec4b88f2662fcb7a3e35e29ce34bc256498758d72aa58d4324e38c9a8bd302b08b182c4eb48c5f88aa5e4a453856a8a4744bc919ae2329a8db13f25e28d3b14a2465e89da4e9c850c28ca1a664652f1b64e4759271364ace7056a521dca689989594b5a51f12f49c49d7929226a9c8718caa1e2f29d9391634cc4d91d12b31c9310f11e918719b62c62c2a18250fa04713e4cc9d8a33bd2f2465a4bc8569b685849d2f39d5702111f2323484790a2acaf94325226c698a308c87110a8f93314534c3f93f28623e949b609d38c5f8a31362ad4114526a34ca596f25248c978ab2c24e4ad86da7e5284992e0a334c978872ae48c47ce31362250b0bf2c4276ca87590a2b4b0a1e0a724c214c715628c4a48f12e18cbd08f8822866d94121a4649c8bb23a56c1dc4ec7d13b4350b1626b8a1851a3221a4294d256224225352964e41fcbb02129c558449394a40c65196226ce746c5bc24cef1ceac877843c7796928a9492b2362b44b8454ec4ac8784fa6e538718fe55436d190878454ecaa8ad4544ed3315714e1fc8d8ee32211c4f8b3a32858948958e25545689c8624649313b12b4a50d1372567382387529a114ba83910a4351f13b09d2864990b13b1d49b8e307e11e25ce707915a38d1f0625890b4ecaf91d27e4dca19331262743f91b1a625c5f89b1b64ac2143909f38c93895af64e4214eb077a7247c6d8d324eb98214390a6274e7504b7))
(br 148
(k 9 30 0x22c7f35c5d89d10a2ae49cc716525c29442ca74bc46c5ec6ba765b8b291e11b35d4911b1572945e97b2fc2f442d3b23a44c939de0454bd0f089a5e3ac8e95f2f246c5553b1af59c4bd3f0fa23c4bd6511325e6b83bd0f27246c9f92b2ca36d571391de4fd430bd1ae449260bf36c46ce30a53bc5f4eb1374d43bd0b137226b289d8ef2ca5b82d9390891fcd70978d72264ac8d90b4ed0f1432764aca58eb16e36c69875a323028d8bf12f4744b831d3935cb184392f2762dd0f24c7115d26a56ca493f1760c2719e62c65144ad9559447d492d6294a98ab27e8d93325e3ac9b8ef10a58460495af61ce028aaa7225e868b090d266474bd99550c9386b8429d64548e85b9b638c49ce72720b72fc5589b1a729471a360475142647f0ea34cbb9270fa2ec4b831d1b10c528e310a50c8ea3e0eb1164994512f294938bb1362acef08da164fc778a48ef1c697823a3eb589ca1a3084ac9f91513a1d6868972dc9c8e31761a4f30464b73222f4aa94925eab9612864e49393ea09592460c622c0f48929649c3281fd1f0ea22435c6929239c0cad88bd29622c194970d32b4184b724c22423a6a0872dcf3191112519320f31ce2169785b8d71cea193246c47c1d0751261aa8213a86856a460d25285512717639c7901846b2642a8a506408a4b94b24e50421e574472464bcb28632dc47ca504739c4ec691234d411c798d72a644cb38691660931152f0c64fc95ad62f455c6c51f26e28ca093f26649c5e84b8b7296bd84b9cea185b89ea468d85e9124347116b16e46cbd92326a2466b937047cf322d5713757c8990d6040fe348620fe10e44ca093b2f49f8b721a2949791b08b2fc9b8899ae38c16cf30ef2ec434e74e4b1)
(br 156
(k 8 25 0x286779322949d821266574b08b3464b388a8b74dc5556509da326b943504434712b2236504a190d47436c4550329c282779152864bc529e62669384c8b70ea28c528bd28a4ec93959030976a08f34ac15a5d85da1a454a4af2176265130991764482888d9761542151522602418e5393214e209594f44ac5847599b2665cc4593713622a8c8265550fa8989f31c14a1085b9324288d97e2365d8f338c189230d728c33276498f22ce9986ba3a184348ab0a32243a85dcd328a4ec2785f0ca4c8e721a0a31dca514326a8d89b8e73ac28ca18d715a538779e6089295270959de35cb293f24e48c8d8eb07f39cb70918933bc7991b1ce434528a724e2dc8f0ad2fc1033bc49a464d45b90d2363ccb29412762f48b07738cb1)
(br 160
(k 9 28 0xbd0e222ca19330ef42c4b8410389224c88a96e27acc92708b38c46ca50511f43490d10b1c61e82889221410a8d8868e74cc7193f20649c8a8ea16e4ec339271c622c28c7520625c498759031b638c9127c4547594b27e4ecbb8e724e50d7b071047c712643d0520ea2365ac352b225c938db17a4888585bb0239c9395a1b63484f8920ea39c268820ea2dc389592d655c8559438c8f85b821d153322c6c094510a77a1625c938e73cc2945589b0d22147158127a2b4bb11b0d347c08e8192b22a6b8239ce01422d0d1660a4b088aa864fc939990b33cc31d7b07993b24e2ed1f10e5248189327c49c5b8930e21a52f11f2145249d897af649cb08912061766b8bd9ce14a4284cdb14344116b13339c528b724e3193a1222663886b89d1ce8d89720649c2dc9a9e612217e2090a10a8a8bb0750b429439085084144458a512422c214a59272444ba862365e83213324c9e9671d600a85915176216b0875a921321dd6b15d55c2dc28a739263ac470991a422c49a0628a9a85b9c61c60852656536c2fc97af616e4bc939030c746c5d9b510a52842ca511b24c5f8eb1b650c999654342dc8687b21621c558ad1762eebd89b1167784784ad652dcbd8e73cc61)
(k 8 24 0x10323e39c388ef11f04cac29789fa3e39c9f85f2764ca361ce3bd330ad5f41ce4cb020249305258923e49d6b23c4f51d09ea362d68a97d26e4cc8e90328c2ac2449b91b2964aca18eb28a25c993cc2445842283927e8a88d8d70fa0c4a184f8ef0fe4fc5695b12e31c979332449902393258c9d8bf1121c4759334f53513d23625e6b93b23e236568bf11627c47d430722f52305e85114311b4f4991236c44bcda965584917442868591523a4d49993d17e47c47c5989b26a27c518d711ec883913b10a1d53f1ce6d82161d4ef22a27c5e89710a2fc719333cc93ab213a2369a959176528639491033bc5252f22a49cacb420778c2a293f13e574ac92722a5b869))))))
(br 88
(br 136
(br 156
(k 8 25 0x1ae698e223c4a93737a19c308c09162ec0c83495a2f44694308f12a5ccad89b08b33c9984d976116718ad1a60643b94a0fe089490598d70ee348bb1b45e4116bc8bb604328f207129426c4928c2343287592a5583f91309391e44d6f12648c9793b1d6126598d315e29c7199a0ad1661546d11a1e4718b70eb524778af17e35caa89312a1c85f823cab1844690d04a0f45296908d5d419c5b8cf1261c8ad17a334518938a31940c85bd6515e22c6d09995e26c698a303222c498e20eb5e44583b976294958f22ca26c568390da24c450ef38c11425461454454458bb55531)
(br 148
(k 9 25 0x1765697b16625c5f86b11e1343281acad2ba26c8f8a48932863ad651162264789b8972965749a8671ce5993a3488d14311e2b426c2b48f06c5984d0ca11e348439c60c49d8719d62ca5399a0fe1945184d2aa2f42903188b1a44782908a234328bd09e49c368612a23889383115a35c4b8a7136266ae87111e528c88652aa5242fc4786514e0a46115d2340c8939160c45252106d54426c710691dec0a1a2f61c48f805154aa8972ce56ca989b28633c97af65a48991f26e2f6a588ab0232a9f9272d64ccbc88f08691310f1a47396926c1a44687b12625c8697e38c6b8a715a0142664690f27e1fc1a83d08a4543490d0a42bc69b02b2a620d22aa98a1e4da62286a485710e25c26c4799e1366989894e2e67584d9c635c00a22c9b1a5650a499abe93514919447d5d0cd0c406ca501b22a5244385b99a14c4c8ad0ce5984b98b0ae2649097d2ba554598e22261c652d316042a8f21362ac678e326e21c554a89de5742627792719e43caa81e47c26c779372ae50c4791b1466b87793b1d646c9f88603faaa989812c63ac329512ba4357b0a526247ca89631ae46cb313744d23)
(k 9 25 0x1c93f2826a4a595d2f244c9993b29a6949083da6a38c2a8718e20f67796d1431c625c9893f2ca1dc558d75ec1fc4382fc7795a4341953547cef2cc4789b08f25c5f856a764e8559ae34881ada13a6989887f19a4683d8aa2f41a4328244d726c9505f8971ec4d8ad0d64584b87f0ce34c4388d0aa798578970d62440c63d93a29c18cad07b15a1c85fa6a0bb2544989714e26c5689108a1546b8bd1fc6103f91a3cc5e86526a34c1289312e184488cd0912b4770ab0ee22c2985789210335c578a71ec124cd03b9ae2b4998af14e9d84b9260ef2b4eb1b41944683b91e51a920971363289991519e4c4b78bca260da3895527433ce309b1dc6b83cc56ce3116a18770e240c43cbc9551c64d84b9a6292b6873a262ea93847aba19e15a26d3323e1dc9396d302a68569ae2da27447ccf14e704ae9673024bc6b91324ecc8478e315c286b1871ada44c9395d3022dc315942f27791f2864dc33d0322626e6b92b48c23e50c699695b4bb8eb2762dc06c7124e44c9a92146c7909515e3bc478bf0eb2f62aaa221a47c8a9c12ca5543f93317b1c418453a920c423e4ac979de21e9387192e24e8a8478fe26c699351ae3481a54d22a504190610ef52438aa20ca2a2184412865543c86d0350da594958eb1372662bc8689b5ec8a875847ac635d2352491029d5d3024545b8899a66a426c718ab5a493aca43452486aa24d42b48995126a25c978af1c6bd92333499)))
(br 152
(k 9 23 0x2dc4d89512407959423892714ce9e613a0792744b88b06c4a8e208ec885b89788e15c2dc9d2a6644cc80524c1e43905388e14a4d8b5a5e1a8ab07128a39c818f308a2dea092113b23ebc81956954c11a5b89212f24d9114a226484e315656843d690e70f238c471162dcdea6a1ae3bc6792720647d230a59031e6bc85693a5182b4759430eb38d2327e39c50c48ca5a5e878909e604b2fd1f2de47411d150919763acc08cd23a25c8a8249e65bd8f0ad12f1d62fd231e65bda10ad0b343c8f8e317e25c53a6a29a2b47193323a45451926a488f85688f88e4ccb70862ac2bd7b0b74545e86911f21e39cbd8bd49ca191d2260d32b45192626643ca19b323a528654e708e4eca48bd08b47ca191309795a498ab06c23e23a6a24e11e758ef48c4ac4ad432921ce69cf312e2ac6452f7152914d2ea1dc8191314a49c24640c699275cc538bf1222945b8f34bc958ce8e20e50d04545d91e44c4927611a558bd14e24c1284d8a32762f4898af1c624c9189233c778e722a50c3349317a478410930643cc690a335c5382dd232b41250d114034468790e44a8a506797635c778e309b3cca189197e29c1c623cbb2dc2344a90d0642dd3b17a1764986b8ef1e62fc6909987722640c7597b15633c4914e24caf0328bf4dc558e321a1c8869a6308918ce9e628c48d652a24f42947915760448d4927624e818e304b2ac40cd70b724c48c8195a226484695e539)
(br 148
(k 9 26 0x2d624e5151f2fa23e28c5992b1c6528871ce13a47c5f88b2565b8869362f459c919a92fa334798871cea48898484a346d3502fc478f30f6195451362460c99d21a16eb593a1165e8a288f24c22c5508f08f1a44689d2bc26c4109b4740b32dc8f8f22249709709d46d3511d30226ca308f24628c4491b16e4ec3c8931362cca51c4ef25e38ca28872361446b8650c63625e8758979de236858ab0af38ca709326c26ce7135104c088f87f1162aebc8e315e104b711b5042ac24d1b2826048686b26a348a886921a38c4e8610f26045b8e21de9181952f2361264e95126a434c09232cc23e38c9591328a4ec43ad629c2cce7136798978a29ce47c898499de16e9189197a27ac08349ae0d247cf323c9913b0290d24989392f32221624cc887b5147190f10e23e644b70b722c4723607114b24c9d17645443d6b10f34c678e35941432dc93893a364cd4522a918d48a1a6a2088784fd2346c898d360417624c50c8b5142091211b39c5951f0475ac899e628c08e8f88b2fa05290879a1e4d4c889d97b42c47d1b13723e9389a91b22429ce307f44c49c8da466689d889a3e5295a17a24e4ec4ecb1957146514991d69192f1452dc644a29ce16e86859caf4744ecbd88b2944ad350991464f49796323a5e46b88f1ce4349312727608673a360d73bc50ce70579deb388eaa249c6989b1c62fc8d8438a324e9a8f316b33c3352f14a2cc2f53744d39)
(k 9 32 0x738b78ee15eba94b1dc2994d13638c8d945079af2ab899a7621abd8ad19d50c2aebc8f212a5589bab64d48aa720eeb688e8522fa2de39c579435e456995052134a6aaa1791e48692633a5e84347389b2e65448595b1c648c5b8355e4498bda86624a68ad17acc856d3b7042dc66877af246d6909b8e22727190b22a5b4559994ac2d22b46947c1e638c9191b4e43cc791467049587212e14547c6256d124499371792b424c8d9373b25ec86a862f2518294f322aba88fb320e217b4dd432d6544ba8ef15628697a6a13550c47c495a46c52b0691330bf28646ca2b6238c46d355e45e92325e674caaaa1275e45e4e72764ac6b95b28a6744cd4322a4d5390b491e05235c4ba362ac86a9a4483ac9b8352361a45d52f2561e45f8475ac46c958d30933bd391370d2274438d721e1162fc698a715635c772b43cc1a4935ec1334e4890ee26c95844a364dc4e97515a51846c2244986108a9c896254391792664344553729a5444bd0b0e350c8d89c97e14657871aae2f64550f48d49))))
(br 144
(k 0 0 0x0)
(br 136
(br 93
(k 0 0 0x0)
(br 76
(br 113
(k 8 24 0x26e8fa3648c4887d2862363f95111b3ac5e89b0eb23c4dc8b056a3e6687598d2764dc4ec4ed332aa4a49a95747c3ad812c61552522944988b47c3b2bc55814a8f96e4b89991b2ae7989b94e1d6464b38f328614325275a46434459372c647cef12b22aac846a561acef12a32c3e8b312e15a23d4314a15c1fca717a67c4d42952b25e7584d5691c43bc9b87f4a41c42754319c21cb08951225b4a69492964bc3385714e48c9989189750d5104b9d6318a19360671de919290a74ac4a93711aaca1e11e46c97a261572aa9497921a5249b9192c6334ac96511326c3bc9986730256445aa20faa189594e3cc8d8529372dd39)
(br 138
(k 8 26 0x12b4d4bd88fada11e6384eab216e758558b725273867206276a88564aa9632a652d2b2f2544819351632b42751f0ee77887863a5646c1f51f2f418e778669ce4d84d52b18e36c759532a2166a597928246c3bd555843ac3bd552824e52f1512da23e9a97d236554558911365849495949cb08595649999d2d24bc6989719a47c879990ef23c9c8779595e44ad4911f4ec658db2da1660fe24e53a56544b5887b2e16c275732f2254334ad0b723c5e9d62c223c4b92623e8d89b50c334544aa8baa925047396511e1ce659610e73349d07d40c504910ef5b42751b12715c9c83e97a23e5388d9034ed37)
(br 143
(k 8 20 0x8711e286779231a617c658db1294ac14d1b0ae2566b85698e25643c1f4af11631c73819a4f9e63bc9195a11610ccb0c72945182dce70e71ac52c8f4cc4344596932213e879231964ccb310f15a32d1b07791e6982b52719628cd987f1666d93a27e19a2490d13e48c77244f35cc568d7196294c096d0ae23c3bcc714611e43cd30c74cc43d1b0d336c43c3b99a2667394e0fe2a24cc9f95a5e42b86544c58c388a32da2f45284395e31c9a923087ad67785acef25e50c5194b12e54c8d90d4ec5448d96e16e4ecd30ad35c93)
(k 9 32 0x39cb58630ab39c1c8db1d6c798b0e22bc699431272cd190938ab1fc69a56256b792314615e544c18db29a0f65693b2ba4346996f26a31eb9a2646c49c570c8a4e48cbc9512368781f47911a1c46992322643c9f0a08a74ac29c9b91b464b702750f1d6959632de3cc9191b21a44d3f054c9d3168c9352725242aceb24643c8190d4bc2740ae4e95e5ccb793513f46c878a716e48c868d324c1e63aca72362bc698b713e1248988f1dc4ac29d3709d44c3acb30ee638568938c716e29c738930d24e49aa32322ca84e91b5242dd0d0af4ac2750f2da03893aca8e70ae24cbf90f04a0e4d496d5e4308ca24e26e878c726c31c528b70874ac15e15e59a4e24e2ccab1272dcb483fa5628c464b992f16627c9fa662b69187798e16e698899b62c20fa2dc30a4e17c578e72924d474d2b0415944acf303f9de919d611e2cd1b12b24e27cbd9670c22943284112e1e63bcb308f3350f27424e1e6878eb24646c5590d2262b2334c088f39c9d32c21c4795119622c334591666a44fd8106924c24cef12b22631c7784f0c24e4478fe272aa8a52b443cac93614a43cd7050d3f2a6574ab95b4649a96f2aa59ca488d9ce1ce1f4b396f16e21d2b14a26a34d0f09390f2753725e12f464328a33024d4a490f2561849c9de1de4d86695a35ca74a40bd9de34c8985724c3389713e0c4658db236948529ae13e9383898e5b4234778820a54a4a49131844888c9294dcbd))))
(br 140
(k 8 24 0x18c9191e14e7184d0f647cb194a1f41c8310caa888705983921aa89311330c6294478f315e5391f2825245d10d11b1c66692605d246999412a624c6391b26247cad00c99a0327193e1e438c4f8d225405d54419a66524459631d624d6526a13b40c939532c224e638639a646c7585452743449cf323e24e2bc639033bc48c184e716540c594f31595f4a4881a961ce6693b26a9b848d1f21c19a134690fa4f89987b2ca57423cc71de718574790fa0e42981505a2b45586110e5393a15123c13ce318e46cbd)
(k 9 38 0x23e5b45b4ac92724644c869370e2aa84e93b27e34ca1824e59a2a0c72cc9d0511946989b07b1a4455615644549509d48c5a50d0a329c564cd07793e3351f1595b4d0829c2c90d5644989b9465b4346a18ab6243884e93e1464a91f15eb2831d7b27e35c738a723e6345e8b78ba584ad4c41e41e43496703fa86878e72062ce89ab2154388878cd17a698b39de2ca4a859d432825697d2ba5b4cf098a6613a3bcb394321a24c538951ceac96d2fa574d091b21ecc8ac9310ee554ad91f1c619a38961352734a08290592b4b6a9a17b454aa91b4d43089183291e5849596f2ca1042cc5117e0768a8b6878ef25e46c4fd1f10f40c595670ee21e328758d32aa1dd232fa2066b88aa7634845446a4659423c6304a06421c390ca1ac3b88b12634c512b447d5d09d29c1a4439e61f40a25397d12633c6b89b23622c3b88f18e194a3056cef2746c48d68435cbe8ef2140e31e43b86d4544282527647c498a70a41ce34d651150c61f42b8bf14e0e4558348fe4e84ea6a1541348d1640ad0d13e0318ca58455893236ca83f8871ae674692de554a697d1d67349d93511a1431a477935342a099917433c21ce313c4b826e348e30b66c4a69610cf126cc89d116332d095a4342e8a71841ce5689f12e15c3b88734231c9a89317e2ac3090d13a22a23c568631a44356d08734c4d4a714666818c18ccf13ea19a123e1543f92a15a10f12338cac93b26a24c518f28a97aa485f8e30e313a2fc86ab217e8f89514e1de3b93515a2bc209613421842cc792942ca8f8ef0ba4d4be90d05133c5b5592261565e95502f4eb524e311f0ab13a918712824d4939b5226c485f54921a38d6916d29551))))
(br 160
(k 8 26 0xe723c868cb0761945593525217a79959073a2a6683f93e19a758eb2dc3e86b17f47c799590720fa958a30eb2b44bc799661e69a88f8f32bc47d0309391f3cc9f2745ac9f88f9ce2567589b0f3564910af23e69847c5993a28a1d64e91d1365b93d2b234cc705ad0311e27cb28672749496125e50cd70b72366d83f9de12219cb195d2ae4f48a9332d625e758999de16619c4a98e11f2f24d49d93d1668d96b1dec089b23a1dea88d312b36ca18d72064988d8a525e50c8a9331d6194598a30668fe294b29811260d727c458612744785151b47cb70d757c47d3f06511e22cef15623e12608f11d2f181174bd94a2ac24ca322a524b283b95a2f4c718f13a47c4989b2d60ce40ca889335cac8db28648a162a2334ae8a51e635c9391d28a1053912f09d1fc4fc8f92f23a2ccc722a16e4f86717a22c23e5b95e2369c8ab1de14a25e5799a25e2dcf311f18e26c4b8cd2865644f8db244e3)
(br 168
(k 9 29 0xef24e40c6b835d4315e918e703899a5b842c8f99ac08a73345789f2261dc4d84921a2acd49951ae19c5984e922254410eb0827981cea199a684918b709242c2aceb0ca014208979c62e84e8cd28a6045b8cb1c625e4792611e23e8689f27e2b46b84936c24c3352f5b423c5683d252124328428825e84e8ef0719225e9611261265b87794e28a40cd71b63e81ce4e9e6ac8658ab17a1fc858491c63bcac8f31ae2dd1d04112e1ae50c6588516e1964b8c21740f48f02152f20635c8f8c269849c9982a238429454343cc7786ba5e5586588914625c2e8eb10a5640e8930490ec3e8591660885394310a2acac8719d628c3e8420c25685990b30235c7391f1464349117a528428e304a6b438c933a26a4189812ca1f40c4cd17a3ac458a322a9c849c4a51f28a798d31273ac3ac9308f36c13a7993340c9188f93e24e6b873ace17d3ccb70b3a52b090b1450a33aca490313e2f45685d2f648cb09151b642c6b827d5d23e524cb4dc1ae6596d1270be2ba5bab21845688f28a2164891d19415e758e712234c8187722635d3f01f57b2262dc2e9150ca799232c22b4ef08f4e442c428f312640c47ce71ae16e7796127e4e50d04294a1de489952da2b45e89395e15e898d70a539c24c4299a15e8f85947d11f33432a524752f0bd9372bcb393f12f29ca282743d15e4548686123e514b70b319c2dd3909b92f2bc3d89328629c339451965e88b38c51)
(k 8 27 0x39c4cc9fa3e29c938ef1451de9a92f23a14ec688184e8ea2f44d8ad4f414a4b8f3206514568ef19a2ac32a161ae3cc7394315e56c7589322c538c70fe18e4991325654c195350d72ac4ba3618e24c7992327eab95f165126738af13e11e778638f30ec29d5b0a71f4274a31d6c083f91f1de10a979c627613a9394b10a25c738c719a4fc498e356447c9d8cd2ca5644f8259de8a828a6ba364fc9788d9a61b695823c6111224c598388c74a4eb0a52bc274a2a262527986692f4541e62147593f236474b287d2b20c52949c46c4497a1ae2f44bd1524e3cc910b994b4bc5b94506b32c4f863a26236799c626e8184bd292da44c5e9351223cc58d031375644a52723a77ac214a1c66390311235c779272ba1f4a296519a2f539)))))))))))
(br 83
(br 153
(br 117
(br 115
(k 8 26 0x18250d2b4ad312522ac4e96e23c4accb1221263ccb11392345c4959522568a8959322b44844488d2de2e45589915a5156d049a56284798b91826c87ba7a18248457d2b11a5a46c8b8a7e26e9ea361292a54912126e5155120612b09fb2a5ba521ec4f96f2da2bea98ab11e40ca4951444444488d90ee1ec9f89f2de514558b91ee4e48da6a27e55d0b1391391761744f94f0b924c6587b050a7e55a425141dc9fa362864aca8888a6aa489c9528382ec810bf15a5c866a361212dcd9065174485072a215a8885c87b0c213aa893219a19a5b91b20642c5791e1312fc489e62cc3cc8394524246c2053132c2dc559570db91e4982f86e1262646b2be10a3f8a907732c254bb0f60f65f89a881a86152799530b74e43cd1114341c3b9990bb5143cc7f27c63cbc8f31222cd6f0990932e4af30519)
(br 119
(k 6 15 0xb905c96e9492115a0f68c85b9d21622bc818bd3042069d96652cb714f2f45894922a51c5091d35e4850b0e92e617a5b92b17e23d5f1732324c4818812564844890715e4988593131c41cd3)
(br 123
(k 8 33 0x23a4c45b8a118e23c7195529e1669e85f9b22744752b1269c95f10a23ca988d0812649b85fad62443f89d1522527989ca0e38c4a52b15e1b25985b99629463a1a2722523644e8912ea2cd272be1569888ea5623aa8ab22be16e9393d2e413e9496727a5649893f25621a79a864d421aaf8bf1228d8949b61b22a62625b87b1e64d4c113a2bc9d8a89961b24e48d0f31565f82848527e3089c9532e42bc6096290821521524252608f317a1dc5094915a41d0b063ccb1144a8ad0ca46c5c8e315f4845f9370b62744885c89f2ac478afa7e1674756b0b92cc2be4f99a2943644c8ab12641c5489d26e32c798f6242a48608bf12224ca78791522cc9f8ee2bc27cad9572561ac718b32725c44c8a92be29457aa62ae4fc3f8ab93e57c908a50ee5250b09f982638a892136d19)
(br 131
(k 8 24 0x46ca290d09f53ca18ac8f65b4a495151c2fd5307b49c7483ba322364845b94a23227c5c8911522345e8a116211927d271c646d3b0d35dc52c6994918e2ed0b16b2165dc639532569b8228608b64dca388517242c4e8b717629e3b88c9c646c3345e85da22908609d208675c4f98e292444589a627e23c93029922304448b113e1f4bf2ac28a5f93a958fe5146c93b2dc234cb0bd10c8589ba9e0b74dc5f89114c5c85f87617ea985e8ae1962582595e26e3d94b12616e4785f8911521fc8589d11e24c9f0bf22a5d8488992b25245c83f06a2c4508bd0b23a44988f2acf3)
(br 73
(k 4 7 0xc14ac9e88f13e464858af)
(k 9 30 0x4acdb0c14445295f15a26c5d8e918e264598a49560d94842e4a11821ec488ab26254463a6e17e57d8302993716e57c65a3634c4dc332a24c455c888f627e1ece30db5dd470bf172304489930bf4aca892108cb1e65855a922846c88d9191b2484a48af8ae2f87b3cc2843c8912225889b91923a8185e8799d24e4a895f0f64d4a58b31a630417c9495616c6c8a11324443a51b09ea369faa60b703f1e6609511422c4819492be46d3742c2cc718cb20634c32cf323c2ac818b32165ccad8cb27a3cc3da7628631c9f156638a91b211eab8b12d61ac339d72863a46986d9e60c726c33abe0be5d91d2ee42c11e5dc8e90b1e6444ab30411e558f35bc36c7b0b29362c45589091113c36466abe284479672d65dc5cc6c9662eeb78aba161ac8e87b0770be6d86d9765b85b8afa1a4a4568b30b75ac8c92108f1ec638c123a6588890b2f4152658a12dc5d865ad659c52a6e1964d94716b16c5c87b18e04c88aaf85e8f66d8af8f354c588b320611c5bc888f328e40c1d95650c44432c8d0e9474284b10f640d732163f886a7616e3645e856ce9444568549624ec2dc5313716eaf8a38b719a254bb91d15a224528db1b2244850d94844dc5b8b13042ad031770a92dc908b91b22c460a860f62ce31c3314a6588882e46d8d62c4b734cbf0c11292fc8e8218a52be474ac93528ab392105d0869c85eb2e2ae8199b0cb1b6a7848894afe5584c8b111e29e558bd09b4a4358bf1b432cbb094945162304b7939242bb94750c296659852762f4a991d26a484f31192226988c8bb34a50c818bd19634cb30bb93b444b78ab2725145d91d17e484a78d32864d4a39035cc1a65585b97e52c47888abe50c9894f2a6ad853c5bd312865cc69a8e59c599211e640cad8cf94f54c9ab161570a2276588b320636c48a1a45479aaa21a23c6584d286114208c72848593e9389b8b90ea64cb5957196304589471e631caf))))))
(br 102
(k 9 30 0x39cc12ac8a8bb262182a888f05d9de51877ad61ee5f8af19e5d4638989b62cc698e311528638ca290d352818ab847903304cb0cb129196ab90349c2e4609a92764a50f0c9252a486c4b48e32e2514d09270c2545294bc4bd1f12926e8d82ac8d94926a27c569722c447c5d9122344d8a515e2849385d99233c598c71a61727185691b36c2dc648ad174304cb4842ac588c90c21f44e88d1422949a85895a144488791524eca297513283815a2ac698ef20e3244f90b2645f8b31760c4184b709a19248aa2674b48499521e42b448951042214528ef2da988838b6a625c885a360db2e48586d0fa2747399522a5e4c28592a24d4288a54843dc132658859ce2fc8d95610b2ac9b2760e72fc9384fca988f2acf726a47c5994340c224bb0e73bc1eca315e0b33bcc930415a2dca92a2b8a3213721a5948a853d7923a8d89f2b25c457982294588589c61324dc5298b2b223c9795316238d5111b137475291190f746cc913531c46ccf0478a113627cf72be51c2b86315e2dc678bb49c1926091523a2344d8a325633c2bcb11262dcef0578932c4d313b18238c938cb0e32ac638cf26e34cb311908946cdb1492ae4ac524d325e16e9d8cb0cb39c8e97109d9ce8d8679b69085952b1962b4478a324e98a7223e4c469846ce74dc1222995b1422c44c49b0fe2bc738cb0b753c978c12768789baa24349c88da322ac34c8f88d16e4c43d8e713e26c579590fe6d898a4e2a634c49c7f2ee2c42d84789b28e5b85b8f6136878af1461962ad3b10f53c26c38cab1624f8519ce19249cbb05599660a0e14f2564c4e716219e64871a5e4ec36c57a4e1ce24d5916624e5d8488e72fc36c9b0a532c14f39cab13618cc140d11)
(br 92
(br 152
(k 8 28 0x5f95f1c654c9d860a722c40ab90218c9c8a139cc140c5d8ef1461464dcbd10317e6d86d8f749c146ba992182638e90f71ce878d306da068f8204b72044d8852dcc12764a4452a608a4f85f8f60b73dcab09b49c304af0931445889d97a23e39c93a6e38c1d4a50bf36c10a6094227264804c4d98214a429760b72f4428579924789b91d07398249c3d88a2b4d28c9162878518a9936324778c11422bc2bc9313716e294558bd4744789f1629089090f34c47c7192b1a64548e92219215a5b89f274f3)
(k 9 41 0x8ea724548791f24e26c5992f2363bc798bb216d08479b60fa4c83d112274328751391b63bc3d90b31c4e44ca9217a0c45289b1327481ec5486305a274a10ea2ec578ef22a27c3f8991b642c4d8651122f44113908ea721d4db12625e3c810a920f25b8890cad88748721322ec738750c74e46109934c288798e713e18e59a32091215d1069932b4818e748db17aac91920442cad0932fc948448698a51661dc9310223c568ab2da5143f8e71b20c27483fa4e2725f8749225888d8d8937216564f715e43c9d89c8b321e42d1d22a5149a895b221ee3cd3d08da723288aa0647c3dd070b70aa4f89495a26e3cc9e8a311e5cc9d90728647c818b315e06e1fc3dcb314615642c9587723e4984295e73a32272146286818af26a2443f9452b2204e721eb483f83a85b2245088515e28c5688f1365d85b8af20e4348791515a4ac258859e62ec2b49b24e77826c5b8115294649e9392144485113e6c8e918e6082bc49cb126a5148e8514e4748bd0f21f4ac8589222ec4e929232204c913b060a1a2f4719490e353c9b9b11ee46d2930a5d41d45b88388e9ee166a987ba1652c578db18e14a5d90a20e13e79a2a1ce77ab20bb27c498c74d42040a11dc3d86b0c742c5790a1f5591292f49d849a9210a3289f26a068a78c20b753c2bd7b1ee6448696d35e27c9a8aca2a26a6d8ac9762ea528408852f44353b08110c3085d8bd52435044a0e53c9d8599de46c5654925e1e650d1d5bc4d42fd6f2c44ec5288114f4d4bc90723e2daa195a26e3dc8590718e2cc588d31de4bd270930ad286ba87790b2143cd5714f4bcad8c10c146d550a114664893893a521121d55915e24c698699621e655d0d03aab2b484295738c5652b0579622dcef0b12b29a8778f34ec16e4758532468495850ab25e832575021185190b129e13b615a1286a48978c12f62ec6987392b3cc8d8ef1924d5554e521))
(br 87
(k 9 26 0xc94c4489191b23a4498992224bc6089d87b92f434a989b0bf2ec5e8979c651c464cf11e1294c471a1e1ee43d59094a76699e60e94c4a38cf2324bc71a0617a0fe6484694a484ef0435313cc718c90a32244c89114a16c9786b20623c1b4932c43dc798a11822c4b782646487493a7797725e3dc294cb2ce2f451a761ee5989d8b626233d032e60f34a46591525e50c8890319e8789898e3d843c9d18e3bc2d8a31268383dcc915247c608b14dc48423283afa4f48f83cccf54c9584a9a620e868b30ba992264f7074abe1ac989731664356f1de21a8183d84e9921e66d9760f71222b4ab8e92d64a46792136ca990f2be41d370db0db2349795f2fc0ae7998216636cbd0d31964784a4f32c436cc749c3cc5e8c1162264448d919e5f4b790713a73867abe95a1a1365f91914213a8f85ec9b0ee09c86a1e52cf32421368384d9ee12621a4acbf0665cd03087a5240c4e8852de1e6a58bd28c3bc699190fa41c658bd24202c819734ec4a42b90f1de24c4b0cf2cc478a998e4dc17e364589e631c698b338c33c5b09314643c839192a62fc4e93b39c5bc869391274445489ea321ee948c711138c285211ce6d8658631261962cc7189616c73a5ea782b90d0bf2c4638c910f33c33c658bb2727187b8a936c33c978bb0a13cce90c747c242799821b62fc79a061c643ca18e94dc304488d939d1d)
(br 82
(k 9 27 0x47c47cbb1a642c8391b1362d26586112631c5e9751ce5649588f9513643a5190c9264544a112b2e29c8464f30bf27c27ccf08ca6e2dc2d8b312633d1f1a64ac2b8c71de1927b84fa1e1113a48d0e94a45d465a42122464e711126c24c3a8792c53112c9f91b25e42c8f9291d243c778bb9c61c66786c9a62fc365190bd1e45dcc91772442a26c90b24218c19e42942236488e3192a783dd211de34c5f8750c624c3d8670ba42c3f9392623249b0b31364dc9490b2624646492152c32c5d93931c34c4896203232d030658a12164348d93718e428e90f22449947438c8390d15643c8188398e2425a51b0d9085484810339d2698514e90e95d49d1076745683dc851a62048d8ad18e1e46489126421e2ecf30f334c5590344434cb14ec11a0643c9d22248387b84fa0e9c93508d26ac88509b21d2644638c94744e46ca5e2b4214c88ef17a3a4991621b29482ece909c90a4a4d91224c417abe8818bf17aa98bb13e8c8284ab47433c50a1a196408ad0912c55108190d27625497907102a899115631c95a161e610a7b8bf19e3bcba8c7216464698b113a2b52109ba0613e254818ab3cc598b11222fc43cd30c954c3f8c744527)
(k 9 31 0x6c9429c83f8ab2562ec908e30b21e48d042093ab2434638bd1146d8591122ac308e9126429691395443a5312324a424c2365d912648114749423241086a1924a8750748f23244a8a2152324509021b21023652928a1649c87f0c2544428ab18e1e4939911261444a921174214638a91e63a4738c926439cac90b1b651442c6da863a4678f30c11ee474a491f1266942fcc914633c4e8a1162192548164ab1822c47f07391f19e888a31422a4db11f2cc24c519d21ce2a43fa1e0cf324608b31ee2fd8b1191c63dd3b0569b61d2558b323438c50cb313a77a6246c4c45f9a619220e7491b2166386790b0a13bc2fd030cf25e224699563dc42d070c93cc2ccc149c9107499d2fe3bd0f1a62b431983064a1eaf8b10f62dcbb9191824e4a98bb1561c6818f70f736c9085e9391622aa5489c8c92dc2fc659650ca8a89ba420c928d5305f2322b4a28a3152194a38ef256455030852742a4db11538c10a519391526784349f2a62a4b288d0a3a6e5f9760f74a4ab08aa1e699e61322dc21a4450332caf855ccb42c748b5a0e2166388592920e8788599e16e5d8b108799e698c12620ca888d908e5ec9f0f66b4a388d2ca26e8790b1d215243c5da522be9088799228a588910bb2744dc2f9b604f9762249087d0c61ec468991222c53725643c5eaa634c54c6999e07f324608b72acf31071e677a4e46c1562dcf325646c304f70f32a41f87997613c1745b9471263a4bf20610a1e654a621e43cc6588a85f8fe1e65d8933048d8559d22344a86593217e819022422a46127e25642cc70c724443cd30409b2718819de1d26d859ca933c33c5f8b705b304818e9216588638cb2723a48d8659822c4c94749b))))))
(br 167
(br 129
(br 116
(k 8 24 0x77a322fc9f8b10d319623c4d8ab27e4dc6ba2a0eb4dcd921a11935c659471e624c97a3623617a6b9b61194ec9a9151563ac9f8c91364bd0b514c595b2e66244d91b2a634cb59432724444d4d928e2fc4d4a993915e6245f881322444db25e21a778a88bd2722bc5f8811829e9310d92a28ca4e2625149d8d927a42c5890d2a64dcb2a1e1654c44f4d328e5746488589e9a62fcbb919514439431312945792f1962629390d0531ae3045e8b14fc2e53510d5451f)
(br 136
(k 7 21 0x1de33c284e32d22c4a195913126a4883a98219ebc864aca1924d8878cf5b43bd5114721a13e6790f2c223c9ba4e1824087189a99e35c33d271b63c8a986793e19e7397546426a9590d0fe38c8c86baea24e4693b25e6c8545372561366c8ef21a21e648db12b38c4bc958db524991430fe4651b16133cb28554c4b68b32b232c4d4eb2aa2b24695125e1227793909d2bc38c798e71de2ac39ceb26439c9b1b227239cd70cf46d15)
(k 9 30 0x988f319233ca38a18319821de7b8cf1c61323f84c992262489b63247b93d19e52433c6d95254c458e31365b4468ef28c304a18e328e9589ca8a8e9350a32fc4f8d31ae244a397209162c518d728e5e4c10ab4fc28d530ab4ec39c5188516c4e45c9c60f33255113a0ab30428cbd28e334a89491a635c67ac20b928ceb0a5a722ac738d31ee4ca2a1b60992c50d13a33c434c949c2e49391e17216c5895a19e2ac6d93d13a49ccb1531534e4b688aa92564799271b69b85c8d31ee33c7192b0da634c096932224c518509522342ee5ca865c428cc126e5b44089146c22a5c91d42c1374548e8b12769888d10d39c7195325642c43a1e12b1a62cd3113a23ca58a12e22c42d8c11964348d90b132544a1a3e19e4ec6488128621aac94713b4fc8a8e726e10a5c833d512944bd611d62866b90f18223a2a22ad3d49c49c3cd154d451c508930931f44745d1a61aea885c96232446c3f94a0d346c8a86111e1f47193b21c4ad354e4135515511728f9b20c2594648a89962865c8668b946c2649f0f354c8e8e72d20ba6c8791521ae0f228ca19592e42fc6d9e633c548a19d626ea886b93e216658698c91b42e4e714316132d1d1613648109914a334544d917242846cb91ce27cac8bd0625a42c87923e2c26c84c9662a4411370662942b4af17226a4dc559b655c2e4e705d27c32421c599e64c84392713e4dc8f0b92144ed1b24406599230ac29c82a5371493648eae234a2cc8e8b921a126b089d14a0ba6487391d2ac2b49f1534dc324cb13b0c9514baa729882e4799372ccb28bf2a6156988474b31d6364a39275844e49894723a54d670f32164f8499ae15339c93a8647c17e558cd1d647d0d11d32449c9896b1d651c474bf23e35ccb0b31ae4dcbd0859ce4789b8b92bc35d1b30519)))
(br 121
(br 117
(k 8 25 0x5c8a29829491b156444839391b63dc4f4a19b210f19cbf09f4642e4e72045c8879824acb7873aa62aa2849d8b13dc3a54522a172838988ca28c2e4bd11e232868ab0bd46c3dcdb13114616e958db1565f88c8204cb1829394922a196948af11e43455887a3621e28c5493b2be2bc8c8ab2fc6daf22a2252589312364acd31142222628788aaca4347b96e46c8c8ad12b39c5785f972256bb8ab08d11e83855aa61164f8699b64e84f89e9ce4ac8883314a1825891510f2f42c51b11a36c444cb09893e4647b8911b646c3f93a24e2b89491e236454ab21a5982ccc128e16e8792728639c508bd42c524544b695f22c32d2720e63c9a88d9664c4bb90d2a62529582ac5f88a365191191822fce70e717a4650b08b36d37)
(br 92
(k 8 27 0x23a18c449192c24bc4f88713a23e5e8ab098916a2891119252216c0a362c20cc8e92f3dc1572fcf713a43ce724e1262f43b88b24e144af1452cc4c849d314e43bc8588b2c42624598125227c489b606e2bc25e7b94524446d6925212251931181091265150ef2a62dc57a1e062295390752ea589920ee42c8f9a110a12b42d8112f23e9488588a10a8e8438569d25884090d26a524318a515652c9588788a4bd310934e4d306485ea72474a323642c748531b610c559270c214645891161274548852844ac5a44dd292324d58115e0c427a40b220fa465610791122089d122194a48bd1751443a4b104555928458a726c88d92709486521a5b83293e8781e5192449c83ba8a0852dcd90860ea43c4d8269665184c95e09f1d4630af16e27cef1392964ec518790650eca291f216738498e721627c9b88113618c5784309328c558aa06339c5588b2b4c1)
(k 9 34 0xb322ca289d0a12acb29571322a43b8559b6215271313dc718559962b42442ccf7364738588f71925b858886166518aca7210e2c4338719462ac7ba3a0cb1162cc648a90599924884749c7185b9114c42189308aa22558a59463e89c8d92f4364324a122224c558f71c62b4364bd23e8d8488e311d1b25b8bd32646d0f05889f27a1b28e8bd2ca42c50a4e51c2cd2f10255c749550cb15ca18858ab41c8f858850a3a5b82048728a87822c7b90e50ce708128c26e244b323e444b68a321e8d8498e7102515310a2a4e7790d3042a25b8b0a3a24e589a61d22624891b19227246c2a50f1b2524a98ef0ca36c870be2367189d0b734d3b0a912224c318db1961226997e16e16e9893d2924e42dd1531e0ca8c8f708b474518ef2a621e7190d1272ac2b4db1ce10f15263ca98bd27250d312fc2f4cf0ad18549cd3022a862923e8ab1d2454a393d21a838a39372864344c46085f1b2574939ee4e469a561d234c49ccf46c304658bf0fa438488a927415c8c9510cf46c718ab0ce454869072f62fc7781b92721a46d0f32422c474bd196859360d94748692f2564649c91b13a26e9886c8409d24c4bd14223a5986c8e91fc5884297e2444a49c99e2623645889d23623c3f99204f2cc30832ce920447cd32720d93a48f9620fe1326ca520c2a884e9511225849a91d26e8788c86599298a8a21e2748da221533246c87490a13a9886c9422ae54d1105599217a6d8fe0ab1b6649221b247cd30cf1a658a4e528195272564d4a4846a622c29784e8bda968c89792b22243d5308f39c588c10bf0a8992234b08fa11a54ca51a61942a895ab24c4548e70d32c41b49399e0da21458982948468749620ca4ca3a1814aca98772621fc8c9472f6252519274e454c978e741c2cc8f84e8c928647d0f20e39c678d34342c46790717a17a6c8b338caf)))
(br 113
(k 9 39 0x12f17b22a2bc42d3f30236c638f72362cd6113e4f4b28b0a3a28c5483128a5c88591b2c5290b12163bc9b912262d4898ad22aeac88dae21dea48a194202852f3bc698c714a36cb91624f4a188f28e4fc4ac4ed4346c5e57112b4c47588da6e27d390b8847a6258a1a16225642ca197234c4ed1b0b11ee978c719e284810d288718e5094716246ca585ea5e34c9b957302838b089929216c9b9352b22bc5089f20e87851907041d0b2e4bd0ea0a32f45f8584bf1a65cca38ad24c368eb2dc2fc7f11a25c2c49f0850b72f46995626e17a838f71de2342f4ad26c4a89d93a20e3dc519b60a324c4299a10e24caf05197a5085e91e26a3bcc70b117a50cab85f3022745693119a6785d48446c8591d21e4bc6789917a2bc558a51366582c4891ee1746d8b317e0a45b8eb07223c4390f20e2043e87f10a32c8a9310b2a885c92220e4749085512942c4ec5f28a2c25d49c99a10e21631cb94bc2165ca362a42a4668fa23a42c5489e972488318930ce4d8548bd0ce26c5d0bf1ee43ccb10b18e3dc838b11223bc3f94a0ab3348f0751422f48e85d1361f46594527e2a4b710f1461725b8bd1de989921371ee31c19d2b46c9f8c78c727e8387baee25c4588f12b1fc2dc3308d16e2b824d0760c1f48d8299720964389fa0e31c4b8910ae23c45ad609e4d8838d316ea385ba1a18e23c9f8a554c21caf11527e12a9d8a530651c4fd072a6758265472368787591d27c14a958cb11e454ab3644aca38234d9484a88c913612b24c9c8c92a250d2926e21e4395718712e32ca889f2e62fc9ba7652c4dccf10f46c4a47f0eb2ac6d89596e14a2d287a6210e2945791b4bd11)
(br 105
(k 9 26 0x58a5e5848e9590ad484a493926250c9384c9de1de5f8264b1242294b0a1e0992ca5b95325e5844489b0c652443a0e14a57824ca923e2bc909b61074644087d11e434938b3262484448ef2ac13a4098e1fc2887721a4f4a290f24e28a5648113560462d1f42c4bcb994a20ea189391f21e36ca486608fa0e20e859271de43c812b2624a494325e228a98a9a769c87790d27a43cb991f1212dc8ca3a08a43d310959de2dc3f92723643c3b824d1f10e265072c42c4af2e42168c90723e35ca48892e243c90894a6265842d0714a334978c717e2bc4f8ef2863ac8792212620e58893951053484949351774ac9d8958b135cb884590e20e9e8b912121a35c958614748c96e18e9784289916649c97aa625e4651f1272ac43c9f36447c8e8b124226c578ad25616266858a5236c7793133c172588a52724fc4a48e9512c223ca59391b6464b707596e938589661264898f10f16e49c8711b31c9a8878933bc35cab19e11a2c48d8b92c22044889d41c2c432d0f2924d48c843a7647c9f04e92726a4fca291915a758b91263bc528b115636c8fa622762aca5a5e1724749d85c8872a25889d94a232b0855a92152658b310f23e294910a533c5852742ce9)
(br 89
(k 9 40 0x5242292e979565cc2e65ba965244bd3108f5ac5488d8fe2bc48895af64dc294d7090a366d89e9495b44755112b56468d3512b25e93897abe16e11935cab2a2c9847455a96c193f06596e2e54316b25656cbb9352865bc0fa3e1ae4d4a191926223c608cd192a99ee1ee4848d0d707732d0f0979433dc6d8cb11e1b6a989108f234749110cc4bc4acb72be23c5590f1d21dcb10474949ae47d1b06617ca992b1622ac5792f4ec47c5713e0979824c48e8772b6256a59ee5bc478a319612e6b88b0af43c2bd1112f4ece70a127a3644893726a4ac589510ee454529452624bc3393f11649c5799e3bc2c25e894a5e1ae9d8948c946c4887711f33cc08db2b217246d490ab1326587b92939c5085e87b9966049d91b11b47c5193f127182a587b88f43c50cb109d33c43ce70c13bd210c394325e6793f0bd3bc6086b9b62dc23d0f10f32c32d273a50b04848d9267b87f11a3a42b9272764447798e17a2625448a83fad68888aa3636c36c589ee1dc9e8a92321eea4815c3e96e1dc4f9b21564653b08b0ce1723fa5624e46c4f996236464749832d636c8885713e4ec930db2bc05316ec989d12e32d2b11e50ce70889151d29890d26e26e5891b14a1229e92b093152a987710d39d0f0608b124e14ca9a1e21a4991927215c559de2422c46d873a523344989b97a182748739421512f5490a525463d2742c0cc9392b31ceb)
(br 81
(k 9 33 0x13d43c9b8bd474648ad2864d49788f41c6689d21a47c68d572f62c4484588cd33c42ca5b1e216a9885a5626a778878508ef4844391b2725b8a590f5bc42c68ccb32654ca189d11e3bcf70f72fc2c4508931323a46c9111821f45f90f1ee2f839d5711d2162c4d793731e4bc3197b2a65243b8e71de7b94b2e416e879ae1ee43c9a8ef1ae2e4c703b97a4842046513a2243c8408ea20e4e416e2348c97a8d8f70471fc3dd9321c13cc709497a3e8509962524642e47ba426b89b91923e50c465391961744691e23a4849e91f26a4ac448c92324a44099e1922f823e9097242c8c88915a3245499a1072049b0949722886490b54433456a22216242a59ce6d8638d70cd23a554ac9352a26d8bf21e39c910bd13a2fc5c8c916231c5b8cf25e4ac7786d9ee4dd3113b0f71434e4db2bc08a5e8499152e44093721a0934acd714336439c9098227420e73a161ee42d1910b20e4ecb989313a3048793746c4543bd2926e4acbb95127a2c4868d927241c8c89ca3621e908f710f23685885895a1e3bc3688e08e46c3f10b1b64444689317c19c3ba961166dc6c8d72ee5ecc78db07e4e42f8f71de41c8c94b5cc35c64d2b26e19883888a1e7381dc588a91d24f50f20ec196e0b73dc2350f12146cc19532fc2425e93732ceb)
(br 73
(k 9 33 0x2dd654ac478a51225b46384bd1932c14a2444396d2d623cab39cbd895a6a2c432c8d2a22a4195430be2564d89dabe4fc24273a3e7b8b98e741c41ccf0b609d92946c83951272484451221d208e8da3a4d44d9310465933dc9a95f19e16d2b1192fc50c330c708f41c570cb27223c838bf39c39c9f36c4bc2d85710e17c4793f0c09211222951913e2a48e87491a444989b618c4ac979ce26cbdaa618e23250c6d93b0967b89111f16c41c671522dcad87b8c722c4db060cb4ac12e659111d219c2da3e22c6789f16e26cd70ad2bc50c6b87d16e0fa2dcf707d22c5f8c71222bc5c8a513e51c838b10cb3242d8872a687851d150e94a4b5860aa221e9e90d0e73dc3055317951439d4b272094abe2289496e8d88da320b654c465074fc0af182738ad1964ec6d94b18e4fc114f7236234a395f6952b13d28e5745e9d11ae5446c94537631ca48f723262c4d93921ac182f63052b13e23ca88ab26257d931ae70c6393f2e660ca594763c1b44ac9c9ce54ca493b2f61073dd191961164f9510b14d432c8d06c96e22c4b8c72a65089ca629086584accd13e3a48384b0be5b83c90a3646d88d97a1dca93ac3a48691915a5744445793d18e3a4678e72322d895a7e544a298f05b4e48e92f0b71d657c8691d27e26c879ee34ab981425bb26909831115e4264c910e50c839de0d752c35c6097b2e4338ef14a2ac4ed071213ac47c25d4b3a41ce608bd0ce1950f0f74bc2e49088b0ae1b48f8e90ce4746b8e716143cb714b12e2c2948a116222c528db1d615c5599a29636cc90eb524294cb0af9b62868f8b118226cad93b16e43c6592f46d0b)
(br 185
(k 7 24 0xb59d654c2e4e931e4f4af9072764745790f0cb39c638ab12709b0e722d5318e52c8e86313e298c905f9568d8cf23ea386327a444948d719633c578c72be2ac156a9a362365f89f26239c198771366d839cdb0648a67b84326a0cc5790f21c32d2f10712136c988e92761fc4f9111364bc878cf4dc50cef)
(k 9 32 0x11b23226c838e919e559351924ac3f8908909422322a43fa362b4959b618c4f8a643c142559490b93a46d8ad25649c878a51621ee64a161563ac679b20cd236234548a6304528c921e10a5f8c74ec1b657c4786346c27629a7e4544849ba1e2fc35c3191521e2fc3e8a523a264f710f26e464838f730442d2710b1b63ad2b0db11e49c9593b21e6389f08d9d2679312f436caf1072368f821651c8a8a614275a0e2c4989271b21b657829a560a64d8959821d65f88399e1b68f90f16c1d26d89f19e23c8f90f10f0eb35d0b15619836cbd19a46c5f8d91ee2c43a4439561564784eceb0f22fc5791f1ae608a50db33c4f886232262434478d91822c4af8bd1d29392b10e294648af23e4dc4f90f20e8884849b9d6444678c12de4fc8f97b21e1d6859ce4bc2165b9ee3a45c8eb2564e4db0f723e474668b12ee9f9111ce08599a4d87f23e2945f0eb15c22c8f91e2163388592e17a47c488a110b39c589211824e49891108c6c873847a3e658738509d61d45291d0ae08c6c8331d22c4608cb2bc10cbf0bf196043464909572226d85ba3e16e5282b4f754c5891d49c1367395d2225948a88f27224e36c8c91d22a25cbf23e2bd4712b1b69d81d2859ae5ecb79471b24448a9392620cc338bf27632c7585fa4e4f8484e714723e6d810cdb3dc11e90a161d69d86714725c528b11822bd0713b1ce1168589f43c41c7b9924bc14ccf02e48e8cb03f9ae5e8cd14a6d8571b23043a8c90db3dc588b722c17a3645889122ccf0ce1ae3247b8eb22232c5f8b726c87a360cb42c2166592f3dc488b117209f32ce712e13d35cb892927249d1b27e2fc22ccf22241c12e8d85b20e2449c93110748413d3b10b32c46d111ce2fcdb15e31a8605b8bf4ec938a1192a188712b1273acab13e33c7392f15e52cef)))))))))
(br 181
(br 147
(br 121
(k 9 26 0x408ef12b05097a2644514a2a66d92e05d91e2f5531d65fc1f8815cc04c86626c75b1ea9a6e1922ec870194bd114c117b2dc2cc778a995e50d4b09b0871fccb0b70ef0ccd302bd6516e22a1e57c2b4548af33c46c508e908f4e4328af13a2242dcad122122548659322621fd291372f42a28391b5148d13115a4449c8e9132272648778c92e42cc7f0b33042cceb17a1a62e4af2c42fe608679075848f8b12a251c1728fa4211e54d0f13d40c95a16129204b08b914343c8f93b16254412e8f90f10e4acacaa615215e5c88152c2bd650d91d2464a99032562e443d295148d84dd6f15e9c85885d16677a3a4a49c885242364218671423a48890333c2451f0912cc7784d9620cf2f46c91d2be32c3f03f21e5c8648b723c19e458cb10a3644790e12211e2727797232cd310f19616e5c89b304136648db11a2dcc39372be21c8e97608f11532587362674548b927234c4c50f2422c45e89899e55c21cd90b13049e84e92a578658b70b10ee03e3e89117242c4395343c4d83f17636ceb15c10e4788c9de2ca9e83f0bb41c594b70575fc324b111a27aa38db11134c6c81fd6f0ae658485372a68e859488a8e4f46c93116234c5c98b4acab)
(br 105
(k 8 22 0x2421d28e8a913210a749b2b0a0e4ec54a7e1b64885ca6217ea389c9292328d9111ae07e21d0308f2ac206438db1ae4ac4450754c5d91e31c668839721dc9892113144440d7f0b736c224cb0b757c5493b15c52c4f4ab2524c4908cb2762a4638d72369782e4ab0c7444ef0ad17e2242acef0b73a4b108f42c4ec749352623bca194743c21c878d92864c4328b915231c2e4b12bc2cc9593d262434a29291b64e48d856a062068c9210ef2064788796e42ccf)
(br 129
(k 8 25 0xcf1310914649c848a222d93f1d60b6778599b21de33c43a5e4ec16d0b0b90cc1726d8fe2bc222678bd1622e4a98332162bc8f06590e33c5891f2a63ad7308599636c8104c9471b62d8b121a4ecaa90b1dea291b2f46493122255c4591f11e3bc658648af4bc324cf1524746c8889d62c4608911721de9d8b325c2e447d531b2474678b11823ac9797e1d636ca283f9962ee5f83f0bb1673647b93f4649a860a7a1965692f14721a4f53112f17e8d88691933cab0cf09899e658d910e42d0f)
(k 9 36 0xf72ed1113f2f4a589136c2ed3b1b217e658bb95e0db3dc8d2a6a18571071961ed1f1ae20ec79931432226788f06d92b28a4e4ad8a68d95f28e28632d2f16220e214508db2428588889914255c5949b8971fc3353b09623c2b98f32657c3b8cb3ac16e7594b15e4ec6591f32615c4785da164bcaf9830cc41c32c0fe7b89492147c759b60a92f47b8c111a1fc9b0eb3643adab1290fe47c4888d44447c5f8c11b232cbb13f23e478b107bb3e584989212ce3a46497b3166dc5faa617e95a862bc9789ba760fec789da8e46cc9832d0730619ccf2be21841cbf192294678b12223dc5e8c111e4bc198af1764384fc5f9671822ec7595b1b2295bf1922f4b788f15e1075946699d0a59d65b93b1b232c8f82dc3d9b67b82191f54c16e594cd95317e3646593b6fcbb13f23c23c7d0db2bc3249128e11658857a56276364b395323e244cd94b15e4ac659aea18298cb15e444cf14311ebb8a1a5e1d642c5e8d923e59c4792f0663dc578bb21cafb6609f8bcb7e51ccf8adade364868d73ac8d8a62f4679672564bc3f95603f11e2ec528c917a26d8f04795656c3d9b72ae67cb39551d24ac4d8bb21c3f97725e2bca391f0bf0534fc8f92b19e4ec978330c654c3d97712251d435cc2ca839912522228d8e92f60cc9c8ab9d6242988af1b24bcc70638bf444578e91762845e94b14a47c3ad4311617690855992176c192f10e7789588f2624e45894b2864fc488c723635c22a508d917a6b44c8b12164d4259d613d3ac570ab5bc4ad530851426d84dd7322a71cc298f21a4f46b877296196859190f631c958db57c484858c726218e8da3e2366783adbd1322c44790d28631c65a2228642d2f2761d623c648a517a0ac338a123e4bca187b3bc1966d95e5983646317a2c4778c73064ed0f))))
(br 117
(br 135
(k 7 23 0x16e30452a3a4ecb082e91a146438ad3124d49f86692634c5ca42276a886c96217a8890308da6a4dce31112767789b93f16e26ea39d226a85842c5e8974dcc9860aa61debd98310b24c26e5b8ef4348d8a4a7e2942dcd313738d29090a6a2069d9ce09b4a4b29452ae16e9b93f1371ec4dd430f351c2c5111ce1d2a880ed150ee4e89b888af240cc797e0793045ca4238d31)
(k 9 35 0x4645150b2062162866098112640cb28859d2284b08b12a252486a7e31c2a6819710991194dc308cb1a63a471a3a4d4638b11262dd3909c8d92a2434f73cc464464bf5bc464ef11d26e232858cb1e6434afa96286a383f88ca168a8608cb1423bc589471d231c498f3172578609391ce67ca296f27a57c818409ae2bc498b71374fc489511de4788e98f1e69888c855a628884fc779824447189910328c40cf31d2454658d316e31cb795f4ec4dc2fc5d85710e2e4479e64643b96f1a64549f95126a1566c8e318e32c57893276aa9432e62fcc69872d2604a48b128a1844e5532ee26eb389719a60c22d6f16e17e6593522a5445453f2767394b28e444988ef4841434749b90d1822bc2453f3a4478b91372164f45b9933061f44f4d308b3cc9d83f9c61b2478b093f50c52c6593b4545245f93b685191196443a4799432843a4b10d914a2545089d11e2b4668c15442f44d42fd5933e09b204a4a7e6dca3a8617e438a50bf2acc989fb060a65883b8a8aa623cf31370b14fce306091ea589f9432bc1ce60838cb7365891de1b2698478b11423bc8a95512e498738c111625c3b8931a63cc5ea1617ed0a422a24ec8699111e2fc659192ca88a0e0c10ab9de31638c599212a29f97a162a48d318e858d91562fc4dcab9e624c9d8af27232c9891128e94811a558b74fc4b8559ee22c54d191361ec4fcafa164ecab94713f24c0fce70af96611e6d9462ae4fd8307f64c15f1b62dc7f3dcf304f4c74fc90955232334af8b721a698668c71d222c608bd14255c73890aa662cc997312e4dcaf93b41c0fc6b90732654c21d3f31660c6993b5bc4dc5bc7f38c4dc22cf70a626e5cc7715610e3dd530773cc889291b631c7493f1a61a622d072fd1b))
(br 107
(k 9 29 0x10a4acaba3647c9b84a50b43ca18af54c5b9731b24bc42c4d95136250c5796f23a454a590f39c43ccb0bb2ae32ca8a224e42324e4888e92ecef0db27e50c4d8b1157304978cb326364f712f16e33ca393718e46c42cef5dc4ac65a621d243c5b8c129633c8f9b31ce44465887a863649c8a292f3dc4bc8fa3a2564bd731394fc578659794c49305b94b1d23048c8db15e6591b0f623e5d8e74ec10f24c8c88faf236ccb0cb4dc9f8b10db39c4e8ef1362ec18c8fa164e48db060b91193045890d1d24e44e92926e60c5b93b0e927251c949d336c8e89b14718c36d2b18e8d86c9193dc988ef28c0b6132228db1ce19d2b17646cbc89d26e2dcc18cb2ac2e43a4db0a142c77849a522328f81fd0b23e2bcc10589eea888d9b21ee364cb11b4444dd3b09fa3e73873a625984389da864f486939122162748bb18e2cc4e84bcef16c3a4ab0b346485858aca2ee2ed110b71fc42ccb0b93642ac8f15e21e21674931232364a59392948d9a61821fca190d0f614621c488a12c2554a889d292514ef21643c2f4e922210b1fd1b0b92bc4789e8e93025dc9a92b13a1828d8b911d5a4aa9491968f8bc858a76162a389d4c415a5888da221668c90b15e6788688f97223e8d93111f63c9d856a7232c274af13123c888cf36c1168c93b0cf4ac5788f1de4c43651523a17246c6798f1665190b21e1264fc8791d15e42cc139d03)
(br 157
(k 9 29 0x51836451891474439e618216e798cb0f34743b9614743d8b108b23444a1e1162989096611d3cd191561762322ccf319673843cf324443d730a64649e8973ccb096f1222ac598bb1ce9885188f91b39cb08ab3341f0c601f234c710f4ac32c39c6d94523225c558bb23631c1f41c11b24d1f1ce9f851a5e1b2818e3049a36484979b70db3ccb387996618c47d2b11f2968e95720e23a9f8979430a141cbc8f32aa2cce30ab23e2ccc70f34c44bc7ba061f863d2f2221dc4ac1f28e32c2dc7d0c616c4884bd2b21c5285ca064fcb391b1662ac718c71764649e8db34c19638d1d23634c474b110743c9488e92910e7991124220e8f843ccb1e63a46988107b2c4638e72942c439c71a361e69b8631a64a43a52f18e18e83881a861623cd0f0e711924d1f2e428c514f311d3424ac8d96543c474cb0f339c4bd3920e5b85b85ca421f42e4e70b92428e88d1227b87b91b097464548a321e16e6991f19641ccd2fc2328189796650c648c71194ac2527989d0f64d46392b43c5148796e2b44643cce941c29420698a1a8882dcc94843cc4ca722424e4ac89110a2b4879431394a4f713d3044a43cd0f0ad484718c916621e748bb10f1ec5b8879ee25e6089490f2f438c8ca0e1c6638879ce28a3a53d2e44749093905b324609071ce2dccd0b31ee19279a3e7784e8f72424746c8bb17e10e5e8c394a2426d88798221e6389523214a9784ea0e4dc3bc7b11940c1763d92f23a2a48c99217e1ec888a3182588909ce1221214a50f27a5bcb28b325e4fc568bd18e3dc5d8a19b6152464e726e1b60f497a3e1e6838328ef0aa608838f65c851c3b0a33dc9f8b318e4dc6c8d30562ec25c88a0e32c32cdb1392423bcf338caf)
(br 142
(k 9 31 0x9491f27a79851a161e67789e91f4c45cd2f16617e3bc8393d38c1de7190b3344dd430ef21e69883874a1647c8d8d31ce43d3f11b1ee9c9452fcbf8ef1454bc4b8b314631c4bcd30f755c118958799ee81897a62206a88a49031ec6d8bf9ce302644bc96126236cb79691e6544119191d29e8818b720ea384f4229313cc3d8e728e324868b32064bd1f1031e62067381ba0e25e698db10347d4312f15656cab8e91822dc908cd2de31ca98f31ce9c881a961ce3cca5a6e2da16e5bc7f19a2a51b1571032969794312f2cc8d8b698e4dc8f88d9762366d85b9a63a53f15727e50c50c798cb2365fce714341c46d370b71b632c698913a44fd1f42d771291e646c32c798a32a631ca390d2f69b8bb10d34caf85b9ee2ac6d8e701fa7e839190d34f438ca1871a7e2ec43cc916234c9487198e27e6d8fe0f34f4699d20fe10d1fd071ee9589b89727a514a484128e39c3e88d12a34c6d8a52c2604304e90f32a42accd17654446c91162324bf13d1533a4799de0b73dc2fc779e69c83cd0f2961e69b9191d24fc5d8db2723253126c46c46ce71ee17e8389e9492ea2cc5f9691d241c73a3e54454c7491b4fc3dd3910751c47d4b2be1ce9783f94b13747ccb11f11b4fd0b08b3bc3644ad190c94e42ec8fa7e1928da0616e39d0f0979ee25e1f97913659cbd94703f46c7989ba1e40c8585190b192778908b11924652b38c2fc41d2b0bb4bc7194b2063cc858748fe28ebc879a1e25e598cb34c870799723dca59071223648c8cd1424fc43cb11d23045982fcf347c2fc5d0c11669788794a1825d8529963241ee8f9b63a69c8718db4dc4e4978c11966387b1311e63249c92f18232d030f71b640cb795139caf)
(br 152
(k 8 25 0x33c908b90ef324748c10e92ec28c7497e146738b30ef47c5b8435470e3454a293915639ca19e627e4bd4b097a063cccb18e2066983cca389d4ad8721e286b29393264bd8b10f16cbd93f1ce2cc3bcab0f61e665843c9f9c62867988b1262ac738b356c43cc7051a56a98bb12921e31c9f95347ca58960f323e25a6e242242444ef094aca2c438d3728a63c2c5210cf62450d2b0f339d0f0e752c28c658f621e24c6085b26e334a18e92dc2c4738fe19e638779564e43a471a7e1cea9877a322ec9b3a4888cd29659c4d87b16639cb796128a4e465943156434948e316e2ee9593711e31cdb11f16128652cf321e09d325112de1e6948bc9c62f2588818f363c33c5b11f2cc43d21081a3e8c84e8c79c6978a988199e3d8a99ce0e740c5ca7231c3a4484f30f347c3cd0f2963043d8e727e778718e74dcaf)
(br 182
(br 77
(k 6 16 0xe32a63cc464cf22a58488890a1e1b657a6e3bc1ee5f873a1e15a67886a223bc445470d359c3253f0b92bd2b12b26e5742969093f21aac91150c41c7989121a4646091122a32cd911b4f4a88e9)
(br 67
(k 7 19 0x9b97e5c8e711e3dc5653f484b29471031672fc9b8af2961453dc8f15b36a9fa321626789092b20e8788c871a423ccef1190cd484858a520697842cb915a4549596125e9e8a28991826c85854525e7484d491142594aa8cb3163251f0cd0cd4646c8f31823a4ac93d21643d5116521e40d11)
(br 207
(k 7 22 0x9791f1e62145691b4fc8d95b2be594a494b28e6843052f3025c4409590af584658f346447c585450c919a2f4678e70b315a528d312c12d152962bc428648ab3041829f943564514f304b32d210a49774bc6491944410a3052122a364c691b14550c2869099a6d49a93f23e23e684cb9491b263497a322868884d55356c232b098134a62c609991b2a3a5628a28a259d21592e53d)
(k 9 25 0x65a6a4342eeb0a3247c5486691132440811b4d519256bb91f2e243cc12aa0b45849b91156419295a8610330483a7e3225153d3425149f91b2165d48c888962a49a9152204609913324f52f111294232304b936427e324cd102664bc8d921e5649e91521aa882bc515773043245e9725d4224bb84999a254468792b42c446b2a1722bc3c8d9366286bb94a2c2c289590f1b2126258c912a2346785ca162f47388aaea1e6528b0b1232d590a19375645252f2a21e49f88d1b2428508c9445211770bb9195144b2a27481e5190b92c29097119622a508a922210f444990224a517a624b91324287987b152234648cf23e4548c85cac2264d90b91115dce906c9194bd511f447c8884bce312c6988527a3cc6c94521e0fa858ad14946c2e4c11773a4514a894a22a5781b9071e64bc888e923e2229b91b10b25e4447493723e28a8d8968c92226e2142c4465510af3042ac8c90d44423e57a6e0c2444c7334444b094a4f46c84ad19119305450f343c3351b11523e46ca891162c6dc5d83a83a94a1844b1811540d5150b93346585c95e096334578931926085792f52c12b2fe57c8794b564c59724282ca229085dc8c951514e917723248426511161204548909115d4514a509922a2a4b89112c2c588a9110c2428295451326c825888aee7486c8995447d0b0ab24349788f1822145691f23612b42c33cc926e47cc893d25e52cc0971464096a29d223262ca508c99aa89112440f03326a44b19a3bc8ca8a27e57873ab29097928e21e42c8c9652063ccbc8db22a264a391b5245dc7b8cb15938c9787195e46c2d8a91de2645dd190c12cca4a6a0a4a5eb08a8a7e36433490a2a304c911b15e8881ee32c354843251521643c51466a32316428c10af44537046577514a89d22a24644646c90f2e48a8af137564889222b24d44651b2869e85791b47c23))))
(k 9 25 0x8c8b70e73045489a9421428888c887a224a4648b707b95660a5622227e8ca061de4a53911921a50c5b89f88508f4dd211073bc4dcf30e72ae3ccc113f62c484bf0d32bc3245250b1328789b9b21b23042885b292484498bd15e216878d318e3bd2913f0ee524b28913a481890a722de9ca2a304598d317e57ca187ba7e3649e8db26e41ca48b088142c868e713f0ae39c9c8579e62aa60a421e64885b93714655cb795f15e2a6738f30bf43477a329597224239c9b8ab0f62cc639531de50c97844a162a45d9b642c274b70e72643387b18e23c9b85e8771622b44c8e741c48423cd94bc484a109ca328186393f13548473a361b246485a522367482dc8113260aee27211eb08811e62b45b90b15234c4c8911422063ccba9b21329485e8ad2c441ce90e71e66090e1e61124394317a39c818e943c46c8c85da863cc5b879982242838ef06c9ee1a81dd6127441ce926c3cc484b7153464b38c727e2fc6d88c97a3bc584e32065444dcb08991d24a469a162364fc5f8cf39c4e4a119617a11e64891142564a893d1322a2948839d238c38c5ea321c68788c9ce34c4ac8c93f1761fc4c87b0e34bcd90e721e50ccb12c39c638589de0fa8d86397e4fc3cd0f086196718d30c724c25d5126c4e415c5d0d91c62056112640c588cb15a2644784c9212741ec2f50b3a44a5511611d2878909422163a49121ca505d484ce8310a255c44903294da979161274b284c9222045489b90b3a4204d9039d39294b109b1c6b89511828684c84dd1b12c46cf716e5446d82304b41c3dcc1025aae858cb0cb43c46cbba521de32d1917739c24c33d2b1de544858bb1962a61dd0712134c42d0f0779625448c9394a4870932161963050f20e1dc7388da721c69b8859924d86489590e8199aa291f))))))))
(br 195
(br 152
(br 129
(k 9 27 0x8c9112964ec2c50d21e47c658cf1c62a68c90f39c869110b923c39ccd09f2a63d8879a64bc468cb0ad33c4e4e317a11a27c9c8a99262b428d1119e2ae45873a5e38c65b1e22888893af233c33da125e1d64453562c63c3cc5e9727487188792729651c5e84f9ee798cf25e1e67487b11a445610d28ad1a649cb90cb5e4888e92ac52891139143045304b90c143450ca314a27625677a5e1725e8d310d33c63ca18bf17234c549c61566589786d3167488c8c11d223487911122b088c873a222946585d2c22ac6791f5e45b0590d73a452874a322a45c93a22a1729782f9564341e4c19792564e46091924e2c49a977444146979c625e9d91f2cc27c7588c9e64bc38d1109f32c4bd1f10f51c2864e49d93e6b85e95e9b86785849d3cc9789f0f221a4a8a90b3244244a30e34742449399a0ae608549261223cc6790219649cab1191c65d4b90b92a624c559191193bcb09d21de49c24c8a8cd25628d0f26cc9)
(br 135
(k 8 28 0x252434a298b0c64746696e276434a291150cbc91f24e4dc3ad8f02dd433ac698c751c34cb10b124e2f44dd112cc3ace709b9151835cceb55c4a49b936129214569111822c4748cb28c1666994a2766488e8c92226782a488a8e718508eb31e1d6c19290cb2862bc7b92666c2e4e3192594bdac219e24e6997b17b1ec948c71ee38d2f058a7650c24c8895f276434459ce2be444b31432be28cb79651022745f8c74bc2c4d30b7584648579c695825275aae17e8689125e1d25288e92f22a5c84895a2522ae9b93625eb48a3b3226eb08589c62528f88a8e737e5c48896123e474bf96934e66c97b16152624b092f51455c9793b1c62cc658ef2be57838d7b2e26644e9351692f62589aac217e7588f11634a869370c95445cd3b11534ca2a862f62f6a396549cf3)
(k 9 28 0x32c4ec949e623c718778799293243251d0f32f46085299e0fe1de8a99a31c4849d94b39c38c518c132d2f0e326e4884549b90d17e38cb3a5e24c638cf1de5788a848a7632c5f1611c625e50c8a8ab13e63c7396f2ee56cf72ce57c6793d1de59855c7b8910af52c52ccf2ce2dc3cccb19a9789f23a31c738ef28a8c86593635c564eb13b34c0b93ccb70e71ee498759661824888b0f30ae284658752bc32c8d0cb2940a67599a2861ce7997a11a4bc9d02ccf73cc5f96f27a474a388e99626cc904995e4e45b9de16e2ccbb0798c911a3345e89d0ae4f5571d61929094b28e32ca31a61e68a91924c6587b9222948e94b0f32bc3387991625c5d8d313b3165dca9ade276b38518f351c7585738c2cc2fc4b0bf22c3bd1d0ce23425e7b8e71fc59c9b1765bc5b53b0f334c2f9560ab304c7073a424a4b293b27a18c8a8d313a4e4528b31ee2acd74ac55c719430e323ca993b26e9f83043ad8f4ac718f30b49d65943913f2cc8c9592f23249d937272888a99432be1dc3ac59ac226c5d8a51921d6658bd2ee4e4318699de2bc4541428a8cb5cc958558fe22a7794526e272a888aa5259452c5155346432d5f3cc1967993d2de57c889652ce166b98ef4bc32cbf92928e242978af0f34dc86879a225bcb295f2ce2fc444ef1432dcad8f61de1665b8af1ee6b8a597322256c5585b1ae67a4e0af24e56c2f96727e35d151de2863cd110a9a4eb793b1562e463893a6e5148e9d213712f0ba2588522a7989595a26e4f8699261726087996631c294cb095896778bb9ce334172798d32ce5bc9e937116544658cf2bc2f8c5a961373cd3b27e1ce888b292b49c6b8779273a51f)))
(br 142
(br 116
(k 8 24 0xd72765a4ac8cb19e14346d4943c9da1e33d0b06d8a6758d396e21ebd82051b5cc1ae499962bc43c9f9729e883a322868688d8d74e42dc6d90b21e9387586da362a618d0b2761d6c09a14dc9784990b47c24c42ccf2ac54c26cdb1293ac3f98e21624c14d433bc42c9d8b99d62ac5f8ef3426048f92f18e32cbb0a395316e9e89e9d636cac8bda722ec94887a162364a54b1de47ca30679622042049496e32c42cbb1562164c8c71720c224561181114d31612524bc26c948b930a608b112221c22d1911f6045e494a76292d08679494dc22a3f94923e5a44d9195c43029d89ba722b28789b1d652d0d0bea5e558a48bf46cf3)
(br 156
(k 8 27 0x13f28e54c50d272a66c8cb22a2fc5795b29626e7b96914655cf32764bc638868b117221ca18c715e2869b9c615b624b09211c6a481726da366b83cd0d57cbd8a18e346410e10e6ca365ece711927a69893aa22a649cef1511825842e53d2f62bc264ef12f38c50c77877a5e518678b11a649cbc9610da3251b0c10b94656940c284428391a624c2888d12a1541423bc51ac222c8904b60450d1906b08528499119192578d0a76142c885787d21aa88a905182d2dc498af0ba234284c91526443086517e31c5e838d3723624c6394a34c5c9b20a12643c88511a2dc658d3152668c8899049b425c96215f1842c45d9925449b0f32a62bc6397d13b63c648cb12616cc10a318e34c8d92f14357c46d692de2be9388d9ee26e0baa193f52426cacac22965ecaf48507)
(br 140
(k 8 19 0x38c40a964bd431c6a29272d2b082ec6110449c6693d19e488978a2ac231c5d99924e245911072a2d0820e409c655c48b0220e38c2f5812562ec3249154c2e4c08db13e33c6689134c38d030bd12b40cc896928c264a289123e544869790ba798948c9089544d9055c328bb17aa29020fa9493d2ce5497224c204f315e102a58cb08118cb386c8cb43497847cf33dc50c9490d49c3cd530f728c2e50335c4d8af296102758a31963dc9e9532065843cd270b64bd510f7324324c730436571)
(k 9 45 0x5b85b8a1a363ac55d153025944bd370e329616e8aa5628c46d6915e4356132247ccc9450b73b2588589e6174a89710a59e660c5842ba86216b383cc295c431ab093d4dc3cc6695631c3ccc596724ea98cab422165ec9d94b286519510eb24e3dc6b8b7352868b38bf17635c638e728a5c9820db12f38c26ccb15346c818a3276648b11a623428ab0a863421dec095111a34c65bb26447997110aa497517b0a18db16ed39c642c938939ee0f2c48214b94ac5ec7b99225e42c9f87ba5606c939de1792146493f286838ac8a16f42c25b4529c520e684ba9452e59105f8792150d0bd15e46c798554a56131a6b4d299527e5f4c28cd0a217a3c9730b25b45d5a12f26047b8e73225c44a569276172a29510db192a487994a2c2c488d12a1085b8851924bc288d31e64f82363ccb9214408c9146254498a519a624890a51746242e8a535a39c325812d25e4ac92719a1562248532c1e4b107b9925c42f4b88eb15e4349d8e730a9484297228e585691291ce3a89bb42216b689b9a1564514b10b92523dc9f93b1ce5c51514321a56494aa260a420f32144689505233457861112292588c2ae21643e9891725d4508912a44ec2e91b25e4ac4488d24e57cc490d30a6445196d2ca4a48f8408652522ac868bd5445480eb3cc638bb4dc558e72ce24c49d3f21a28ca3ab234cd08f732240c8d92f27610d2855123e4ac851792ea30860559244322508914f441c8f9295a46545c94730257cd08bb1ce33cec97d1a62a4658a3942324a8a9217a588718812f2284588ab1514348f91b25615150d290b12b251d4912931c9b88399218e489322da4a49e94926eb887582e5373cc9f92f2e25b4b495127a17ea98409ee24cb389495135c3cd1f13732c3ccab18e2528d8b4a562a24a4a32062865450d304d9))))
(br 117
(br 144
(k 8 30 0xa11734dd532b657c4f9812364ecbb8aca1a2347394b27e1826050b0934d449d1110b3bc2bc5e8e71420d48896226e8a85885891271849c8698294860a560ef334ac93b20e1f44bad20bd2846395119a26c6993b25227644a9216e43c2f4a482141c2251b09338c5ecb110f1e6238ba87f3dc60883a162aa5d4e70e327c214084451024a44f8a51822bc58a1a21650cef2e42766093722a342a493513a294a88e34642dc3f9165e85f0bd27c438ab16f2240c85e87a156938b31272945f895aea34ca582e95e1e634c5f92e16e2e48f0972745844b94632c16e528bd12628c8a80d234294950b32842fc9d95312a2e44ace71e632c4f8931372945586596642849d0713f0ba9590d26a88888962049aa6428428a62544f85b10752c27cb31ce0fe588af9070f4578a3304d9)
(br 148
(k 9 33 0xe911b10b236518c0926294674e31a649c46d2b2040d9214a592b28ec085d13234c938b315e524f309950c38d890b726ec087d2ee4ac7b97a2366c99524e1024c85c882564a390d09943c4f9190a188b0fa51ca48bf2e47b92b2b24348c92713e6d8ac91a0c24e8102718e91665b91b294172409e611920551095926264510798c257ac20a8926b099a132102748bd2241e46c8b095746c3a51915e39ca4951312224208cd5c432a51c3093d0fac085d2a43a41ce4c94746ca18e30e942c6053d17e3cc63d270cd1b28696227e50c39d2b2f60ae5997110b58424c7b13d2c446d472a22169b8c71de1b293828cb7172868a390d54c24ce914327c0a6868c5a7a5582ed452564dc938a321e2ccbd058a1e4648686d28a2167389315e4acf33041326d89faee2ac304599ce302b286b9260be9d8af0db31c25649a8e2862ac6d8c71ce5248f0d92fc39ca31c624e778609e632239c9d8c124e3cd0f1431665848a88ca7e31cab8e728e524778931c64f8a1859aee604b496f2ba52cab8a1a7e24e9d886b3669cc896529231c738e356511)
(k 9 30 0x8aa0e24c9d8a31e651c818cb2aa9a8c727e46c46c2aa524cb31a1a6b29a73121966c8813228888d9622ed2b1125c450d371ee0ba9e82f53d222ac89e92b3041074452707224e9d88927a3dc9f9375445248d89d1275849b9722364d49395224e3cc4f8d726e21c558e728e5c4b49491262cc9a92b514444a39c606c96e34c444b1176938791513dc448a52d22a45c94926e43c6d8e71e64ad0d21607990b28ea28b0a6a4f413e6c9a69388a9222c44d5111265a4a49812e228c276839470bf4dc6b87f13f26e43859a222c293893a163cc4989d9472228788f46c35a49d3540c0fe21a598a2b0640c9e93549c5e8932922ad5112708f40cef3a426eb28bb9c62cca189daa61027994b099544498a506388a4789b95e07b2dcc10f735c4890b10b4fc2dc5f8b31963049f0af13e81881a222167787986c840aa23dc9f1322a6298db13b45419aa894534c3050307b4f52716516e9584fcc113d644ad89aa862ccae8852ca26454d592921352054518126a4e84889934240c42943184b886ca224344795139d19)))
(br 147
(k 9 33 0xae95950cb395b17e57c55973143234a89351624dcb29ee26ea998f1d231e2cc9e95f4ac50d4713e28a25e9093d1623648d8959562448c8b31d26853b1ab33c54c245434440b344494a3651cb9a3e0a399e65a1e28643c9b0b09961969b92b23e5950b0172299b65fcad90f4ec50cbd0db5948f95f13636454ccf2e64bc858af1968382ca5ba0e162a99211964ac9d8459ae2ca5c89ea1619e8f842d0d10b47c9f0859d29489790e222558889b627a28a94a362b25488392f4642366ca726982fca99a62cc9787719a2e4608c90f62845e89b15e2ecef0aca3226e2b95d33e2a232860af623c33c588c12444dd0f0e94f45c8ab23621e9a843a562328f8a88bda6e858584e94bc0b23043ca2232cbd8e921619e6d8c92aa46c9790f4340fa6c9372564f46d9194e5030531121662ac5b8c9206085304a19551521545b8ba2f41b4bb08751410e6c8a926a324a292117a3a47d15a21e5c8909ee08b33c894dc1852cd3728a4882f53736c244d307f10b29427d2132c4a4af088aee0cea58ee2a62426c91b15e57ca391526c21c9095d26a166a98af25e51caf8d32765eca291b4e44e421d1114a2e4608911b21665890b1a69585990317a4e4438d31762ac9a8cf136244a29de0a94ec238af2ba62ca390b2065ecc191b28615a444a52be1b62ccb91454ac51d651512451f09d25e2e44d92b2a64ec285650b94d42845e965272194cf12142c2951f09a9721f4aca2a19e488608d94442e49794b07734caf06999e2ec8f121196304889568384d8db1964a49d8d923e2ca6786486d1324e4af0b934c2ec408d319697832d3712e57c9596511e46c598b725e3f8a284eaa22c23642e939484c88ad1d20f64c94a0da4845c9612962a4324c115e1fc684a89b22ee4086caa634c978579de4ac870529b22bc5658d29634d110a88c12cc91464f3)
(br 157
(k 9 29 0x36441cbf0c12f4598c9222107324cb0db31c4987b9c62c469897818c9d32432c8d12634c7385697e2f4564a910d2c4434c113523e4bc913cc30246c429224f4bd8cb1123dcaa90f0c2434bc8698869e63dc8790310a574aa8e3204245590991d23cc498b3192948a10a14e42c52f28616640c3b26ca7a5145d9391d24345f8869422449a8610bf2c43dcc9156a8831d194ac224648ab0d92f44e8c71a616e588bf15a9082c50f0ae46c56c8d25e24c5588391b38c9f90312f21e69a2252879a1e4343cca33049c85f9ee294558bb0a316c5e88c85ba52564305351522bcd915915e4e50319226a43ce907ba72588589c61766d8c091f27a4ac9c9a610b604748d327263836c58a363cc1285b1b25d446c859d241cbd8892aa4e42c5351841e68c8e91b6166564e72562c4910b125226a749190f6a48d093916e3024e5351022c4ac90b2842cc5f8b721a2ec878f750c5a49491927a2f4648e71622dc2dc9e9ee38c698a5292978b69692b231c85879a3239c7188f9ee4ac564a1a1a21a978ce8355245ec569a60c9464ab9592b62dc34d2b4e5212e44e4609812861a68f8a98e341c39d1918e06db02525191a63dca192f3422c4910aba5246461129272ac8c09494dc46450ce71b638c648f70c14e451aa2135324ac91f13931c214db1ce50834d8143c15e738b10ba2b4294569964e44e4d318e3249b8e34842ce8c98140c36c41ce316624c9092928e2fc5592b0bf40c11a27cdb47c69869a1e1b65b871962305113341828c8b711621a5253f2de4a4908af1ee1032bd4327a27e50d2b119256434a1abe1d24a442d431ce4fc499211a68f84f88f9b62bd110a31534f4868cb12650c46d4911f5444a51512910b2c42f4c12a24545b9d2292958174cb4444ad0343cd7)
(br 107
(k 9 25 0x2e28c98331258415740d3746cb79672b63bc4653f1ee43c36d112aa4ac51c889b228e7389b9611d2624b88e712634c88afa21e4f5430e9222af885a422c246448447d1946c558a319633c102749422aaa48749b23dc464c12be242232609ce216878c8a5619651c4fa229a8509212562dc6790f2de57c8694b04ad5721ea1a1616c0c65e9ee1b61ce5da3e2ae748c12c251c9a88c91f27c8792b16e31d0b19e23c9f9262565589a84853550cc19962169b88d88ca163a4878609534f43a55f11b1d2b096628e4dd3906d1d257cd0885aea18c4656121a28428649a422aca493927e778498749963bcd311b19e51c318b712634c659b2a288d8e72162b6236a295747c46c6321a1eea58a5aa211b47d3714352428cd911f1667487ba722168a89b91f4440a31432e4db19e2c4c9867aa68d90b21a23e889491534a428d2b28a4544f8af2e6a386d86d9669f851888a86778244db0db46c36c8113a272464a516233c4650d11b23eb285793623e7789f91b39c26e31a560e94d4aa8cf42c27c6790d26a4445d95531656d5340c13e8f93f34d77)
(br 182
(br 77
(k 5 9 0x18290a423355928a28a6c83352b5944dd3d2e2242a88e9)
(br 67
(k 7 20 0x28a8ca5e2045090f2e22c427d1115e222658a49e628a6095513519a2142e4c11e6444698af484484b28d32e656ca391121e3cd5103cd3727e8c9115644648f9b208d94aa2879a3e524979d21453cc4652f2227789791f15a3046497315e56c718a322a40c9aa7a25e196888c10c9222908811e64f52b)
(br 47
(k 8 23 0x22233e8d82e4ad0fa06aac8e719621488a4214567c5089928e5446690d26e528a90b930467c911433022d28f951222454e90c11925785c8a4a366c8b092f2e24d48a9912a29e8584b28a9172668549922045599931228e5290b27a3652b12f216236519731a6204b289f2b239c49a320f225e648c115242c9f91f0cd13e42cb28cf4649e8d91d2819ee594a188d23e34c8188114219a548b127e42c60959064ac25c8e705c9a633c41ce71b64dc584e308d21488a424f451439d5f2ca4f4a39993122952b10736441c8a93f19640ce952c364484749a638c364aba3226ab988da2a20ea488d9464442be66866a5e2946c890a1651ca893d27ea5890ab228a334f70cf99a25e8ca561ee578889ce22219a9b8811563a46c91b40d77)
(k 9 26 0x9aa22135444558f32169b88915220458888992059ac2bb98b1425c84351150c335551375642ac2bd613044648da7e2220b1335490ce204859914bc6053d1430cd11f4452f0cd594ac90f27aa8812d452326c8af93513f08111638d451853344b21e17712d371592bc26ea586699e9786789f9024289793544442c335431a63643e8f331e36cb995b2b2a8885873abe95a422560b2a92bb8a9081a5e4acc912f42c5c90f28a66840d512f23cc8a9715744bca298246c335551b22cac5828c798d30f236440a5e4ac5ca4210b28abb8f721e3cc5d91b1b256caa98b28e19c40abe21e3165cab20f62922428f9724548392b1454647b90f19e1466686ca062064dcaf2229a8a49812e2214569514f40f09791f0c15151914b2162b46582bccd1a6978979e62b2608acae656d210a2a3e4bc91097aee4651b0d315e465110bba422bc22a5cac22426085c9b217256865a229a8545454f4230b2a220794452f27e294c88a298d0ea5c44095d2925951918d2ca3dc879472866455913f2c260888aaa3029e8b09193642c455c890f25a48c8a11b2694a48669926242b5151353042c2258af1ee32d591595d42e442d592144bc9aa222924452b0cd21662581484242a49191b64348f97311f51c8895b137564798c59b243c9eaa21165f4a39725c45091226e3a8612ca2c49794922a59ca891121e17620e6d89f15614c598a312639c544f708ca2281890a1e25685823d7720628c49a3e0e35dc85864a069b8bb8e73045dd593344ac8c90b23643c8f9452a24bc55853126119514644b9162304a191121e259220e32364448a9035dca89b217d514a8b1617747c9792b2a29e81e14546487862ce31b63cc858f72f256c4bd5f0b14dd210bba8a6c82bccd2b2465510a2a3e4bc910af232888334aca425dca48f714536488a6a19a5dc8891946c15a5ca7a11b3e13746c8f9672a24549791120643ce9))))
(br 162
(br 102
(k 8 19 0xd639c3d90f1c61f49487723e272698b31961211211ec95942464608b311b3dc3251f0c14a413e2394911e5845b939296594d314312b46ce71072369b860996bb846d0b23e32c9c8a9122304930b91822c4a38bb272242678679921b623273a52073a3e2692609346c8c9ee23632ce30cf18287824cc9139284485070632b4264770ba1ec5b91919617e6088790b39d9f0cf1b642cbb860a3e2dd3717ca113e57c5987f27e23c87885a5e2dc658ef1762326087baa20449623052b232948598db2e68f8959a64384ac9c96248424cc109338c65858a6e162698910933249b)
(k 9 28 0x22c4b95a5844853909d41c2990f1422364789c9322dc548910e7081484c1135216ac8558db19f38c5088d9ce42c638204db28e1ec49a3e156608639321628786d99231617e8386c96e7b84c93a2f88d88d8811ec4bc8f16611e79883afa1025888d94207d23c4596e0be34c798e71224c88d863a424648591f1ce16e4f8970a12c4488638bd2641de5e91e1b86c9212524e8949070b147ce90bf23217aa1869a3e2ec3cd5311b38cad0b713227cc15dc42c2dcf309938c7790f2561c66484c93a236568bf0f32966d86d9d221e9f88f9612ec24cd321c2fc6c843c812f4498228ce2c25b8a90c7264194910a98ca6083584717a2a81dd6127443ce921a4d8b991f2a259cc78e73065c4ab93716651c47da110b38c9495315d4ac57569090b02878308974fc57c699531ce0f2598612ec6fc24c69a160be9585f9ee236b8885ab2162a387bae612b42d531214dc274e30658c68688d9531b6242859661292c2ae9212de878ef0d939d8b0b10972c29093915a7989f9372b641ccf1b61ec638f716e584958cb242564318bd20e858d9069a3e23e65a8655c41c7b94352c3648c92938c0c6838839c636ca3ae620e38c958d3166a985b8b31c6778e7090a5e15a9499d2f2434ac8b0a3225e7488c9514dc12c8c8794e447ce703732cf35dc23e7990b19e51c3cd290794bc42d3d0f354c2b4e70f34ac778798f70fe4e88591938c3a5590ad1ce5f86ca7e16c184930d934c116b78d343c2645f8d31d24890e2321629c90f2a217416ea39391375649fa4216e2ec698670ba204a889d2164f464abe4a42c47395a1024c8e926ca5))
(k 7 21 0x859922cc948a19ce2dc4988594651c38d0f1a622a46420e9f839d3f42ca38bba6e06a4fa4214446491216a58a12aa4f427d3f15e51c9b96518e454c11430e72dcd90a198215720485a6e244a49911423645bd2121e7b9721e61427b8e727e34c48450a1a1c66c85d1294f4289511223245794a1826589b894a167489088a93f1b22bc6990d1965450710e5949e9474e44649ca22071a6e52cb91424f4679671d243c9f93922251d03)))))))))
(br 174
(br 117
(br 140
(k 8 23 0x11136c16e49ca893d2b652481953114114db59408a6d8b72bea185f94a1e64444c8a9099204488d322a52c7193525231ca493e3bc4a45b8db2924dc95871a069f84e53f24c334445651828d87981d4c107f2e48387d0ca3a44891154c6c9490f327c5b84097146cab0991561024f85b0ee524584db22218250cd91c624c2cebfa063bc7b05190a50cb29510c13025452929240d0b264753049f95327a2b2838a2b121046d860aea454305031662444fc81aa2644a48c13dc598d71962fc6d8a5256184ca96f2b61d45d8d927aa1840ae21968889f094982364445754d42a2bb9114e4e7)
(k 9 23 0x4f43a5154d4889492fe52c2228da1e5d91b1ae2b29e8a489a93a8a8e318e2c45fa5627a4453f10329256537058a365249aa8a26e3643f98226e38c304452be182438b32221c69a8a39e6564284bb1b240d391391c6478af8e7256584409352b22349f9153dc3a49f09ca567782344487b15636c5297107551c39cb14e42369c85b1822cc639072b2594a5a222225d8889c640c4789f21e3bd0d10726a274ac88f16e3bc87a160f32be54c55d913429c8a1ab61e68588596634c5fd0316143c488859552a62a49a8ef2565654709b9e64f443d6120634c5995315651c9a9b2322555150ab1991b28a9472b2888595112c450c7487bab251c488818d95846d8d32165950d49c2861a6868cd1122445f8a198221a9b88893b2ac444669b62f44e4b110743c3a5350f34f48582750726e4f4588ab45444455855a722f4ef49c71949544932050b13e176a98b31122a4c4887a921967b84f9720bf196409492a227cf31530853cd270499022dcb11571d23cc4f8992be608bc8e91e65845854906cac29d87b97e18244a1a38c43c93871aae14a5e8b09267784dd532b228c718931ce3cd390748c111214a589611ee32cb293b2929e8992be8d8749271e63dc8d9552a23bcaca2a127584409532e63047184ca1e888234931664dc1849d0b12e45dc8123666c445650b339c445530b936c39cf30cb21c2c48907f0fa684c48cb2725485c96119a434c14ad29))
(br 147
(k 9 26 0x1366095134231c678d32c22ac5887d16635c818a99030f31761446b903364778b995132425e648d928a20ed09ad27ab08365071964f46b883a8640cc10d32c434cc710351c3dca985e9e634c8199113b58457d0746d3907ba7254458a6a27a8f90b1353225846387d1722c486a1e1733cc65860a162244d8bf19e0c13cc638d92a69b90f0d95443050d0f33bc6989e90d14a182798891725887babe17a9c8a89b6948a88609e64884f4a8982585150992524bc9c9072ea57cac93d23e1963245eaa20995445e93959454821ccb16e51ca595f1561e6a986596623e3b83f97a2865f8cd1223bc8185b9ae31cc10839825b4558bf18e33c3e8a51a632cb08610824a46b9031226ca320c15648c8c71912e45e8d719e2326d89c94a26420e9c90d27a305a11a11032165f446ab2554a991b28a2744c919104464c68891444e46114310b2447989b9b21368789ba7a4d5510511452445151934c4e4868d32c42c42c48794a204214c11b6949424bc7790728a34c4ed4322a54ca38288b9264544c90624345f91925226c1766d8bd1a620e6c9190bb4346485e99e1b2658458a299642c429031928788797e31c810a111b685390a18f328e4bca99152725091b172274649192522082ec4a4bd2245c8c71a62a641d3914732c3250d0cb2dc6110721654ca886ca7620e9a91927a0a2449220aa2542889f13551421cc91224a45f8b9305613a41569c95322a2c46086d8fe1e640c959b24a47491f0625b40628199a2ae23cd7055aae7789598e2528784d8a50f323c4e87f0d343c4650315633447cdb10335c41cc727c0a55849d10f4d441d192b22ac9c92923631ccb1430b32326991520e0ab5448c88136c4ecf318e23e9a92b2364886b8a19964ac55ccf20e2dcaf86c9a636c3351f18e2769491b43511)
(br 107
(k 9 28 0x256a48c4a7a22236436d191ce9a89a8c14dcb884f51b256b0881aa20814643a447a365548694922a50c958c71828588a90b57c42c8884f51b4646c90d2929788c9ee2363dc47c47d2942c5090327219547d4326e23e868949b21d224d490b118226c479372564889790b11a27c77ac214a13224c658bd27a4ace88412bec084cac223c5b94331236419450d5f30439c6d8e91de42d2911b4e4a4a32a285142c52f25217a44903136434e910a4d48a9511354449588592916240c8da9239d0f135153236698b343c9f96526e39caf89f1ee4348f88d9353042c5514a48a9432ea21443d110a136c27d031112369c8b0a162520614f56117630443c3051f252a28a31221465884eaa221ea493518e1628688d95623e4f93f10b45443d1127223e6d9033a53b06d88caa61ce888e91564fc47cb30c12446389d9ee0fe2dd2946c2cd2f0a352c28cef07d42c46c4650b2524548f9732223388f91b2c231c5c8a32e659465847a92364889a613e4441d8aba7e33c7789b30a5249d9390b9272958224e947c2f4888b332c3bcc140d77)
(br 138
(k 5 18 0x13d2dd1936268483955292644508b10a1a367493723e4bcb92e2584a8911)
(br 102
(k 8 27 0x236948638819513048d81f460922a2989153584245351454a446d2f2e28c89495210b47cb10b916e9b9472528c98b2ee31c51955342644c09712924bcb089123e43c8d90a12b5143512b284206959293022c4a895b21a2568d91f26a88826c6484bd1b3054523221a3f99f2d25ec9f8c71a63bc948a32a24453902756116e94885157304488a12a239c6d95928628c6590726a5d438d110ef20e9c89cb0a2921469493918e51485a3629281838d294dd3b)
(br 182
(k 6 18 0x1351424dc26491514a4874b22142979772ea2360fe26e32d1b10f42c468ef21a464e95842045c9621b26088c93612f5152b12b292ac88dae254446d11)
(k 9 29 0x13a48aee564838cb3221025b98b14226ca19a12e24bc588d905e93257ca29b13124f49aa3243c8fb022b2018a8a9490d126594a59030ea28cf33044a4c9091184305430915d42f5611421612dcd925e0ca5897208904eae2408db1324349b9072b246428e9b9892ca5c49e9590bd196364498590f21f477a522558112f26ab08b08a21044648f92f26a5946c8952b24884d51b25e5082948126c4a461514609d2022cbf25e31caf89b07d5945889aa0639d1b11b34c548c11354646ca8a1629493f4e425e46c3a94323e644a11623644d88528e46421d61252a49512220e90b146c4f5611b6948b0a921d2318a295210f1324088910f5856909ba52ab8698b628a4bd3916131c514a49222c22c4ef18114547cd91350b62ac8193720e50c6c8e93045152b1290c12dc408db28634d0d087a525d4a1935272ac81b93713236433a878879d2b08e320e2445088faa221e5454305c9d258887a1a2869c850869a1e958bc91f3bc205590cb1c63cc2fd030c73bd1111f1394444bd0f20607b4d51b25632cc9294324588a12a216c488c742d3b0c90949463a45f8e71c65c92b2a21b28886c91a16e304b09510b950d0d0a334c4a438d1116c4d4c70bf2862344c8e716640ca89111112c46389543c1a69e84caa2488594d3524304509522a232d0b0429ee304c19472be5bc9f89d2f26845093d19e4d41a8d921e0f321e5ca5242c749392e254488ab221ac58638185472766349eac22842844125e142c489a97b2d234c85b42102ac82751925239c5121e172a48a91391922a4b11295c44649116119e32c5b9072b2604b889521643c488810d42728c9b21728f8858294a12066349ba365649c9192920f321e9bb0259441cd90a56441192eca547c4e461024d1f2949a96223232d2913674806e8f84da8623c86891194598c92b231c7489319642cc15145f)))))))
(br 147
(br 121
(k 9 29 0x2ca5551f09b25c658cf2de9b8a526a19e6489b9663bc2957b13766c4b85993910a5c865a0e1725b89b8a9a3e6d86e18233d4b0872de514ab0cb10e33c8f0cf0db4dd5f0204c90dc3255112a4444c8a91032847d0b92a22c51d11f16e23e5bc9a9964a4a394312e2ec2655f0cb4c4778db23a2947f0b91624a45953134c5ccaf0949363245990b2a647c8386095e09f4a4479451027785c8fa234588989a6132a88598cb3225bc4fa222964a4a299e16627c22cb719e1f44a94511140c3590b0fe20e4d8d321c4a51d43c47c1e49b0960e49494722252c9d98916234c1dc4d96e2b44691d15f36c4e84089d12e1fc4a88d3122248e9422bc2ac6989529423c9c8fa1420f24f87d14a51ccb10742c47c5799e908ac91523a6148d95313d544585193421725888ca2213e4e4b293d09c94a8c91b1725148ea6e2f6454578b923abf83d8cb4d44dc5cc27d8b2ec4e8970f62ac8e89b99664cbd94b13723c8798916233c698af48433c464c916e1ac6989919613a5791d1728f8bd85da6e2e49085da8626c678d31514e463d6f17b5144795341cd90214d90fa2545496e12c3d94711612a509352222349491b13a20e528ad1292c4a988f10b1b24a48d85713a23cb3029a866988ea06040a324f91d15a2a4a388d1194c4308a1135444364948a14841549891e13e8188c94a6588389aa6e5585d94336ceb)
(k 9 31 0xf6758551422e43e8d70db46c908af0db26e5d86d9112046c94711a1d6748c11de2945888f05312130a59c4b87597e0a6a98a9ade1ee319b63242dcb10eb0eb2425ecbf51c2b88f1072bc18cef02e4b71921fc549312fe35cdb1733ac2396f28e3bc10cbf0c64f8a28579b6bb82bd3b23a27c889470bf276759671921eebb996a181528ea8616c908c7162364ad97315e35c7799e10736ca391f19223c7b8c11b22bc5d8ef21c0eb3045885d9ee51c648c714c2fd1b1b227c41cdb0fe23667956276324b28c123e4850b05c8bf182324889770fe1965b88550c36cab1b257c5788f0c62ee31e758b72be7b8870db2ec2fd1f19e1b62ac67a161dc33055cef1d25143c95520e4dc648a613e5cd432ee57c3ac445431122a46493128e6d85b97633c3b8af0eb32c7b90b26c33cc18b92a68788c8db0db57c57ca194546c23d5323a2be6c93b1190ca3045588c9323242993727c3dd1f15e1d2284608c730627c4395343c2765b89f21a4f46491f0ee588cf0608a14ec8f92142c0a67587b2ee33c9e9de598474bb1191762fc474ef2ac6b8d90b93a48d82ad471ae32c8da1a286aa898ace28ead8528ef21c9b93d0b11d62ec5289927a0d65591d15e46c87a7628654d1f13b11b1b2559ee0fa116588b99832cc5790f1522fc428ad33c3ad0b05791d12a5643c9393249e88511b2e4668a515a554c88748620fe4c8a91372842a67493547c2845ca620772851136d03056a4215c4696513e4a4858e90991453a49e93926a1b28692115e1b2838839561d277856a0614a85ac216e3a4b29291de3348599e286514a885ba722ac838af2c45849e9450626c4408cb30a40c8699123e33c8ca3611921e5b8a1a0e21e6784096246c274db0ef2ac818668e9435110b71d69888c9292a4d3))
(br 141
(br 117
(k 8 21 0x464a38fe0fea19651434ec8eaca1fc599812b647479a6e232a295706c8feaa8529c61391ce3f93b1c6594aba1a1429e82847f52457c36cc73a450c6049085b942515390db5bc4091e28628a738b29574f471949242948a988b1393045482f99a25c948e915638c6983f966588838f70e750c2145c9b62945b98317f3cc4dc7719616e1b2908c128c28e3d9c62a6638a39a65f86b8b69ce8886c890a761427484093239c30474a521372dc86ac24450f)
(k 9 35 0x2e254cc998d3025d454ca39571365dcb48f72ca6244c93d05897e948c7192292508e71b2216b084ca7226e1d2838e72da23caa90d12154cab91f0e95a48589083dac28c8a19194f43a458a522965ccaa9572d22fc4852916e39c85b161624dc7b90b0cf4a49b2942b4638d31ce878838e70e762cc103c96226e608db2ea264a49032e2284649972c22869c89b9c62ca8689ca0e18254c90a3221e4d86097e66a8a2b6484a9ade1022324a4568b347c5b949156584514c111e33c4a4b11195bc464d912926a908515371ce16f5851911954c47d2910352c4dcb308fa1669894aae36577066a525244a4db44440c909292e654c558cf1822c49a8d303f9851b65bd4739d390b313d12e818d359c5fcb79a726e2acf71530b14850f35c34cab921172af95316257cb385d12921c659151453351f1351dc4c85894240cc285ca9255c6cd652aa1625489a8b130a55c2a9674f42350d0b91f4334c91c62ea83819260a3e8c8b494936436c6495526a52435ca10c157c589193a421e66a221ce34226aaf89920e8f8a12aa55ca50cb21a464838db156334798a558446483a7216e172738870e9324464a51a65244a45711a4445897e9d85fcd713b41c9b850a922dc4a4f71ce2926c894abe17226eb09291423342c4d94841ae7485096e214798909b239d0f0284e750c39d5f19a2c40fe589a64ec4ecc70bf3dc39c5c9529c89c94528e50ca986dae227271903121434738509ae1ce2e29b99a4a42c464a7a11a2c4a933d1d))
(br 143
(k 9 26 0xe918d5453d514b28e71533dc464d92be43c4f5150b2a8ab4955024d3d17e749475245445c8c721e605350ad9a68388c9352862a4aa9652925c4a88613cc35c8c98208597236c698cb0ba624b88d72ae52d454844dc184db2bc41c8c99a2323a446474a6e6483cc43cc49a62cc738bb18e3dc2a8ab92119e2c4a39ae102658798bf2964387d14a242294b49b6a28af4a41814a54518e35c6996d172364b28948d32c44298920e1292048c9714f45789e94240c8a9512ea8e8a590f44415a10351c1ad570f64dc4f8f721e4f4af9722ec2e8bba322e6508c90b916e2c4a9951304f3103334a58d70a91422bccb0cd445310508530408867b8b90f72bc74a8617219983126242518a89661ee8a8d31624c42a4658bb1921522d2699722bc34ca30909728a85c9212842bca8982242989e61e64850b1511ee838c70a2a0e364a88e71664c4908f752c15e79a222521de5c858a421a624ce91212dc2e49f0d342c5a4a2a8e31c1d2a19ae25235c6588b0ee2b4a89ce16e3a5070d3334988598f344416e7989d1922fc888a995e3348743d3b)
(br 135
(k 9 27 0x312325312e22cc578952922846b8c719a4ec16e98ac220642cc90b95141927499e8e84c4cba3a3246cad21422da3ca221b2a895513139c2e4798c92a2514468621322a45c879a62325350578cd4c4448d915a35c54898972584aa98128a54474a9631226ea48d926a5885885845f8cb2ca56c739072aa324b79112a28a9e642c758e928a6087b85785ca2a6081dd3139c4682e4f32c42e4a11613346b8c70739826585896615a698659c633c2e827d354446c8ac879a3a1b2678b122235c364eb4dc1ce9d8cb11285a420e73045b9610cb3a4638c919e0ef1622dc2bd73304ad9530fa0af2e47597e5242c45c99233c33a9d88d2ae2dc6795b21cf30b11d26985c8eb38c52c9e8f30f354c74858a92454305210f334c9b0a596124ca98d31c6668989352ce38ca99551313bcb0a220a4962759111ce6b8758d3166484a98589d232471a3a18233c548c926a3cc4d95919662cad87d19a59c7192142c3ac5c88e8d732c3ad7b0b716c3cd312924d4908b10d744457a6e1622a651cf32624d4b387594926232cb38989c6ab92151529)
(br 133
(k 8 34 0x57c5985b98f55cbd9672b67b9ce608d318e5b4b48d723a0e74a4c0a2a296455070d33a44dc7711d3bc585550e7286a288c9922862523054520e4549308f28627caf9962aea3827cc14d41966b85499a2946490d23a2e50309b8fe23c698409d645451d430a527c1894b1de4d5511291ce4dcb1147252a48524a89d2508a284dc3bceb4a49a8931962ae6b9821de30857d4b15245581115544334971462be638d30932863cc518cb1527b8a18a2a965885c8b12a21851d0ef1ee819490c12843cca58e32064dc518c720e454c94ec2b69a857d2950c50c5b8b31e628c698c719638c50a76276a48a191e90819a648e9252545371464d4a592120634ccf)
(br 131
(k 9 26 0x3353b322888af18e9d88f1124dd392ca176a28286b099a594168550fa4e4611521d6594a29d21926c8a28a9aa24443c8479b20847389f1d25286491113e5ec609431a6a385144d4a19d645464965464812aa2763ad490c119228e3ac9913a2a440969137514699654340f6515191455442b947286524b09394f42049b8609ee1f45789b99a33c9e90d19228a749472923655906c87b27239c7789f22275947143514749361025c84eccd1e6508b10eb2ee073982799492ae31c6d8e30c7284a58ad13e2a61ee38c5bab25c850b5a1829a8cf14532c54c5296219e1767199a2b257a6e2bec489ca221721d6434b10cf4d4284810d91ce1e65287399623c6689f19e9b8409b629232c408cf14625ce314b14b3cca9ab219624cd304d55b3ad111490eb4dc8c95e1ce2de798971a657cbd8db0c162c67a8615b6855751d210a2ade0eb4e4a9a861a54845d9832d2624b69651d2584afaf62422e557161454868c71ee564604810aca42524648bb8909d6a193d22a192a987596233c5787198e13613eaf9ee9b855aa21ee3cc588e714636c658a922a31c2e4558af18e509690c73ac3dc810812fd3b09d943324a285f951364669914651d)
(k 8 23 0x22a0cd5451928a1fc5f87990219a204c90c94ec3ccc11b2284468568db48454c9d8479e643421d1508126446846a624d4334a539c3ac318798fe2fc5c89b26a4ecab1211825885d89097219a609151192646b93e1ae26e1c66486599a3ac739110c135d151622aea389a99e5146ca8a36c1c8790c2224888ab19221c528eb1b22646b84e5474d44c54b08130473aea1e4479471523cc204db15e1023086d9964445288893214a334d71453653746407b15627c47a6e44422a327483dc2fd531ae584889651ce28a6c8e32b652c67a3286a0615e4643689910e5148a88aa722625587991515c264e71194f4678b11ee7780fe799ee1762325f8af55c648cd1a631c6b8cf0c951c4ec738b11ee518364f34849483cd3b1ce5444f8cf28e50ccb16e3a51d))))))))))))
(br 69
(br 167
(br 123
(br 108
(k 9 27 0x18f2ee1aec988514128c75851a8e1969d8990b343d2b2be4f4c19730bf19e32d0311e1d64755309da7252d07050d2b2dc8195d2a23244885f1424d4464eb2ae43c3b93b1ae24283a1621625665a6e24240c8710723a4d44790321a43c659c625616e90937135264ab14d0b950d1f0b717e738658e715925247c4a87f192264509511293268e88519623275848a6a122324a92cc2949b0b328c838b095916209e8595127a23c5451f21e41cb70cb172718475290ca2045088f27a41c73894a6e6782dccb4ec524225350ee26c8395925629638d1d2c246447953156578b89512064d4958e31622849d9294e4f30cb11d2cca48a113612a24d2105099e5188ea0650cb08e30bd3cc23cb108c9662f47199223e524910cb4ec2dc478ab196214bf0a096e16e7985b8ca1662fc671414e42dd1d0d2272588598710d241c9d91f52c2dc7f0be17e3b82ccb721c26c23cb731c3cc610b995621d030b3252858639c65c85c85296628c2ac5997e4ec4685e8e241c2949918e2ee659ae1222c4b684b1022344c85f13628c2ac64857132478b72422728690725616e4987989b1dca38cb10d4ec51446541276858e590b50c7183f84f28643cd73ad1b)
(br 100
(k 8 25 0x9c9665b85c9c621caf8cf27660c478db2a216e879270b747c4ad030b313c1d65baca1a42dd1d0a31668580a652495aae4281c4b924c8f86316140c40c085212cc55c5994214628e9596228671a365b411e49c38a362a28591d24431c4acb720636c3acef1c62444791f4c42426791d0bd36c4dd032762044989d1d62fc2645796e14a26e348eb2cc294759c66584ac9491b2cc939512321664645588523c858439452e42e4bd21e4ec12919cb111942ca52ae1665184c5730a66d8558b959417a3b87f14224c9d9432567588692910f2cc938ab1d62c4af08c97a5b847c5732c5948d93924e1669593b26a50caf91f11921a51c4393b0c64d45b16523640c9d93524e47cdb15726e2f8409962328590f1a42c448859a622e4558cb38cf3)
(br 140
(k 8 20 0x5ba8221c114ab03890a25646d411225183095a1b685831d6560d452ea50cae9610ab484578a0a0e4dc988a1a4ea986d8ab05590a2955315e4c4338d22362825b96623615e518bf40c41c938bf4741d49e8a0b429c86d88f3cc5e88f35c5985c99a2bc348ef0a311b066a998e216ab842d612dc594f32721121846ba3a045204cb09139c42c6b85e95e3ac5990721a1965b8cd156a882f49c972126638cb0ea14a6685c93a31e32ca494723c5e49eaa617a73854c8f1265584886593a1d4b307f1967988592aa093233c33411446c91252938505273cc9a86d8f34c4b889334a31aa5824c799963bc9b89b8ab3ac818959ce1ce5faae16e2fc55ccf28c2e4b8849132ae8a194113d4c4ba95d4e42e4a991d224a9)
(k 9 29 0x1393bcb9474bd96d11e0b93cc598bd1b65b8ad1960b32e54307990716e204b92b22b45f8cf19659473a4e42c12b32d571125c4af8ef098a562c50d24e077b1a54a162b450ca09320db55c9386123ab08b592b2c257c9e9274e42fa95a8a94a922048593d1b638c639451294c442c4ad392e4479611ae2645694b2062f4a38cb20ec080cd4a4b1292868cf30242cb88c7196534c89615744749113717a2c432d1d2922b4598891325145f94d20e50c6b8c72c2284488948f32e50f0589311022244c8d73265149396127250d291222853514315312b302a086796232d290a941c44894ac2434a48a126e20e2c4408a117e43c658cf57c5048189c9ae2fcce8cf31a5946586d49c4f4a4ae25b448a3616e2fc46c4a55f2865c82e5313cc2b4588920f34a4658d21722dc6595d2642e5490ba19a2627990f1460fe658bd2a42624744a8b32a45f8c71aeb88891421dc7389147c1364c8b728240c2496d12243c838bd17ea88658528b146c838ab21636c284710ad38c2e85e8b115e2cc8f08f4a44dc589461664282c8a5156ac860ca52da4acc70bd1624085189b2de25c9891f25623c38c6ba862b49d8b310742c42cb115615a18d2712b3bcb90a991d282564bb93b1d657c9389b0c623c2f4a32e4bf0519722ccab8e719e15e4d8ab1b642c5e8cb2dd21))))
(br 108
(br 129
(k 7 22 0x11321a4dca29ce27c5c8559d61d69184f9a611e4749c96112e1c4438cb146678a191f12648ca388f21626c5c93746c16673834c1b2fd3b19e8d97d28a4349b93923a444a990b1321325e89b28e27c738478889ce608a10a32365c8749a632cd7)
(br 135
(k 9 27 0x2a247c15d3d184a896e27ab696713b4ac184a88eb57c5454312951c4a5590b08c22965ba422da5ed53161242698184f31a654c4452328e564839432a247d5d0c096e28690a9a05ea523092152450c1ae5b85634d0b061192868798612162f452c184b92dc5fa6a1e6184639ce21638c9f0f316e41c2b88d0a596e4c85b93e05a35ccb0eb5944a8a10b33243cc609ce0ee2dc6996223648c8fa8e1ae4887597e1d651c8890728648c9085ba564d8889c610e39d1306996e1a65e8910a6284919131c624c648e717e3089e2522a227879a6e184c89210e341c2951b191264918c889b34a5448da7a51c2de71a862d2a6a3a1021a65b8bd23615c32d4b11f26e8585b8c13cc3cc8f04094a4f8508d75944a84f9c613e5f8c910b39c4f439cb31ae4449594328e1e63b89e9a627c27d231c616e5f9d614a39ca18f344c850bf0b70e942c4f8e325641ceb12a21c608c70531266b855d132167392e1072045891b11b162798a1ad2434c884d4aa95d1322dd9d312524d095914a1645c8814a43cca10af39ca9)
(k 9 35 0x434eb0f315148ca4a6e21a7385f10e27c2325b89f25248ca911e0ac71891a0e16632d130a8a4639cbf10725648d1d08f13d41ccf12b58c48cc70a9162244638bf23a44cab8871ce35d1f0d71d24ac918e31ce47c41d49141474525712d20e935c658f31c6948a09232264a56b12950c216b58d31c6234869432e25056152d45034852a3a23260951196444468a141c638798c74dc35c57162434648b31560a1474609ce1ae2b2b7a561ce3044f8b728632c8e8d31ae5f863863a569a84d9412224d4a89c62262c43e8a921a3242bc798c927624ceb0fe474718b914a32c1f5471a62dc4f9431ae9485299e9c813c89943256474658e30eb2fc39cc710723c4f8cf1470b344c719e61ce23cd74e4850184d71ce16e678ab2a651c498eb26e4f45f8c722632c3ac69a0ea28e315e4ec8892e3424748f92b2c62bc434e70e744433cab27225647cd31c62fc919491394dc638759961d61429c93710e10e2dcd329655c6391f1961a667871869946918a39ce19e35c519532f61c6758679a6296d2a1683a4219e0ac4298f13c9b8770fe2864794716f0a6c399310a224b988d35c9c8678d728c16e6b93a4441849112a272508958d720e5c8474cf2a43cc9304896648c888891421dc9090d2724f42945b9724ac2f89328e5580bd35c871122548f89e0ac309392462a44985f1469d82cc8e99e26c5488f17a24c9d8ab2c421c3b96d12241c9d8691122545883f23e2849185f1262ac5c88f30409b10b3cc5996e282478a929241d370599ae3045c9532ac2f52312a24c2f9d62724ac1194dc9b10e5b89327647cc912315254ca382a4452dcbf13732c2fd13051a0e23c8f9c624624c4dce331d1b)))
(br 113
(k 9 30 0xae5499642c8191b1d647c4e82bd0f20e5e88e91244c33c8129a17a9c8659e619e6699a8394628e9c81e8d221c79891a3625c9b8a508f14a51d4511f4c48185e9d644c28494a1e17a3384792a2b4b108119e55846c799452c25348199e48c238ab2864dc9888f12e43cb30a91664c844c839622727989912e2b4879de1620672c4ad11e2644296127240c898cb34c638474bd28a21c8992326e534818879032ae578c711d4e415e799433bc558639a618e4b91b0aca6a50c4d8850bd23a9c91f121146a08908f215eb585f0f35147790f14a4f4525231d610e4e4d322646c27c6712e179484b293d1de63a0e5c8568879e64882c425d212ae36c669512b24c454a862ac51d3912332c51c9118e33cbf06243aa625b44a53d23a58495a1e23a8f91b11b48423851d0f2da2449095720623a8fa862ac46c8704fa52484a98b123a5b53712b1d650d3909f13733d0b0cf2524e4f31432722a4990899e67788d8ef31cc90778b4a62564b192b51c43d372ae162578c70c952c438ab0a136c3bcf30af33c6691312b26e40d390eb21e2bc389412724d5211030b143c468569de44c7910f0b133cac90228e48c348f31b62724acc719a40c5593229231ca09350b14e45e8a52262650705895e2844a87d14a5c43c87f26244c64a3e05ea068794b0c2574898cd2a2488878cd46d11)
(br 133
(br 116
(k 8 25 0x6d8a12864ec3b91d10f3cc4993520e4642742dcb352c8992b05e96e2cca991349c0d24f91208397a24c4f9b643893823cdb41c970a1a1e4ac428a328a284919493bc3bc759372ac0fe5e8f346c48c324ef40c41c8983b96e8f823d0f156214ae89710752c9388920627c898b334c11927d032ba2842742b9530d24dc5087f0ac59881a561668e85e90a2ca278aba4e254958d32ae5249b91d43ca18eb1b62443195324e40c508c217a8d8509de13e47843cbd13e4dc9391b09e23c608db25c50c2f4b321a524478632a64745b9362ac236a590312a1c4308970ca24c8688113a2ac69891224d708f0ee28652c9190726e2848f89391e1dc2997a152a4846d4911e49cb31572ac0b12cd4b60455c2a4bd2dc514515575442ac4d8b7594214a312734ccf)
(k 9 34 0xeb036d3d46c499ae434918eb55c89a52236a686ba6e1d68385c92958423a94aa227a4886da4e10747ccd0b929424cc90933cc1925982148fa523ac18294a4e1dcb9095544488ea1922c26b8c219235c264649750da36c5487720e5b93a13e50c8996b0db25c9d87d14a3ac4d91b1e644847c5ea525889382c5273acab09d8879e6949de2262825997523e43cb58db0bd2dca690739c1122f4518851e639cb090d1de4ac6ba526789390f04daae21e9d8e72dc3cc4112250c6794d20eac858864a5233c6ba921d65089d8a10b91821422e48d97a5ac5986d96e28c5888f0a133d1f11f49c35ceb13629a7395911b52449c28e5ca8211e919810b92825e969162112678ab0509ae7588f96e28254ce70bd5250711f2366486b8eb16616e16e59a7639c8394919e48c16ea19927783bcb70d743c448a10b328c50cad15739ca4a56908504938b741c41d1f2564a41185b9664f44c86bac22a44891334c47c7390f24634c8d8cf40c2425043f95f50c9593b292244a98a91493ac898304548cd16ea594936ca3937050d4b21a5d4308910fe274668db2d66b88f0d72dd1f066a8a7383f9661ce7985588f9725186091f32441c5b99e2ae23c2f44fa860e72ccf30fe1e667a0613a20e6682945e89d2e45b85b8fe3046d9ae19a1f84d95224c2f84099e26e6485c9e68d8514bca6a4ac9e9292a24ec4f8cd16640c908cf34d19))
(br 103
(k 9 29 0x23a49d230cb52c4755313e23c2f4528a92a627c338bf18c46cb712224c49d1f22216e669311362c424e8896622273877877a229584e4ef05f46ca308f09b46c46d3d28e2c29491f137272668e70b7444a8a325449e9852f64d4a091d0e91629492b1ce1622dd1114547c2f8324b721c19455d3733439c444bd2444f4509292224ac4a51f0479626491d11f1ce2b9661112cc5091d3bd2711f2ca564ab96111f4a4889512c64dc4a5232925a49c90d23a9885089322239ca891f1de4c4a33cc32c5b8931de4b8524669de284479391ce2365e91f31c2f4748b10ef524909a649c8895129617c8f8891ce15c6689517a2c4328a13ccb09691462443b8c71564849b893a5657846c659d247c5f89d19a2dc498b3256244274e735c09f14a5e95b11b2c48f85b92a24c2f4c711f34cb29d21655848917b10e519490b10b128d211560b1514911270a29525e8ab14618e8d93911254490a3208f2c4cd050a425788d9ae24265a0e0be2cc5f8cb0c927a204a523a0a33250d11b2ac1313349c91b23a799622b611e5f8bd2f22842acb110e4e42aca514946c2c54710d5a5110f3166578528a135d03)
(br 143
(k 9 35 0x1292dd4525655c488a321e40c468a122244c3ccb3052a321a48e9132223a4cb0b735c27caf0a93045f88798e16e648234f31a631c6b90f1221a48e95322640c578c21a69085f89d0a91072265c8cd1222843a9111450752e4252335432de409821222a93e28241c8f0ee172638244bf172698548c213e43cb70a91722285c8b70ea244888af142464608a92641dc5c89d3243345491a6d84c4b920e484888a122616e64897151242324c115124240c6595e2423a45511a16e638b315c40c839532924ac9d8912463cc698b92f43cc17e4e8a096e17cdb14a234274570db32c608bd16641c6389746c4442e48897e484648a112e16e658c721c14221e5c9b64c45692b24632c43cd323a49c1ae7491b40c49c8f1221b632caf0839965482bc2a4a30862dc2d9b658cad93125648cc10c11462dccd0b705320646c4e8b91a62dcdb2fc0ae32d0f17e1149097b19a56c9591d2222e48d8692862524f8b73245984f4b5935286879270c15448895315a2e68d8a316640d130ad152284238c90939812bd0f1132041a48e9824ac21e5ba8a1965e90d2061772bd5316f28c244d323679814c898afa366d8c925620e9198e3f84e8a299628463875276524838db14643c2f5212627381d2699291925b87996623c5051b2961a68989715e40c738bf2c5452d25244695b2822a43a4d32f655ca896f16252c868aba4246c52cc719244457c6999a2dc658b30b73cc50c79a520a540d1d0f32069192b1071e69d87990344c2ae6b8cb16e31c908d34c4444639ce20636caf14d18e54ca1819cc732ca29570b941c918489a640c79890a1a0a92dc34cdb20655c7990728611aa88b7ad61a6a986ba22172578a50c7246869d244c31c659110872fc2a26d9ae2dc698b916217ca389712b39c59a5213d41d1b43c93)
(br 148
(k 9 34 0x8782199621e899212224dc32cd709f51c1ae74a826d92b1661964ec408a50da17ca184f97e11e6d94913235c348639434442e5130b72ac3a4b305ca1e46ca93ac0fe51ccb08611932c5c91e5046692b156798648ab08d31c348f313b334a387f1ae524ef1112ae3346b8bf39c54439ca38eb2a66094b27648447487ac250c2acef15a22649ca28cb1de294569d249c738a526a1fc5e8eb28a19c6587d10f3a43ac7115a59440a2617e9d84ed933bca585ea861de9093e1ce6b843c44caba4e6d92129614ca18e91aeb182fcbd2923345286319621e2b8eb1364851b0578bf43c8d8e915135c294ef07f2aca311b4ac2bc276609912924d4518ad1d250cdb0bf18c559211495ac8d89ba8e19c77a4613213239cc114a194b88670d221e2949393e1c49b89d0c12b41c4a90712e4408b09567982fd1319648c464e756c890f31de60c13d2721e182294e912b504a18738bf11e50c9a8a52461e65baae0753bcb9121524166324ada7243d3b0b32f44dc609110e76a49c8349122cc798348bf2bc3a4550bf21ec084f97215e4c85c94628a2bcb714a24e39ccd1211d24e4a292707f2fc599927585ba365883cc959de48c5691112b51c4452105f3045e8799962221d69c9ae1e6b181f4608a944c908bd1ae2b46584496b3ac15677a7648d571451133343e8bd16e4ec44cc9242a8830466a265448c9832be5ac9093b18e48d4b0b936c4ac7383292b3aca493d24636c4c5511e61ae868a90b31961f5131620af14c599921660fa658a517c2a20ecc11d24485888898e778778f32ae2c46b972878778899b648c6597e1e644d430db28e3cc8ca36498748a28879964e8ab2922f46d8891471de798a08ea0f3196748fe1d28986b8ef50c56d4b1134e44e521149067146484ef2864e4898bd2c4d3)
(k 8 25 0x46483ace644798988d25043a5710bf54c46d0309b9d2648938ae2464ecef1035642465c4e91928788dad22625085baa2055a46544e9524325130b739c2a22f4579d20eb49d110e950cb4888a721e6a083bd232862dca59390a4a46799114c4a9887a761d61d6a1a4227a2f45f8ab4742a24e52744c142558559d62dca9ab616e8d97e56c6089713e10c668af21a534b49112865049c89189890d2ae26455857abe444a1939544b29412a69391d2368185b8eb22256c5c8a12923350710f2a23344496929241c9d92139c4ec40caf05743c478bf1271de9c91d2260c93bca188f172b685f9222865e90704e486a4e43d1139cb48608cd19215e9c96928223d2107596e8da8e09d21c869431531d24f8ab1e617a838b734c2cc668bd2a22065f8ab20e14916e9e9a617d3bd35103504a5898a720299d650c5fa8e17a4ec879a64c4a58b34843bd130eb46c73926588b49450bf39d2b))))))))
(br 181
(br 119
(br 123
(k 6 18 0x19a1ecb094d28231c2467596e17e5589111d13b1ec8f8e32921a4b689132424c8faae1562dd1912b0c748d0705f96e518cf0cf42c325030c923a2b48394229a464d7)
(br 156
(k 8 24 0x13655ca0a822244d8c12e43b8a091e584a286521a2529b8919492c655c4986521a5f8e71294ac51d0306907497e3cc1a49898216688860aa25889313b5643251d09198258c749411e64ac81947262284599721923e8609ce55844caf1421dc8688f2062ac888bf28c276948ab2924ac5253d0b940c479a61266b8c70af1313cc9594312612751d030e935c4655127a1928e879a6e5d8588eb27a504739192a2474a593721a51cb708f25250c698a916e1a6918e923235c86903156678668bf142324ab92b0d35dc59869895aee919430ab4dc5d89198e33ce3)
(br 134
(k 7 19 0x44c798d34a450a1e5145150b28238c838a2a324444c47192340c51c305372ec2329b99e19256c3a5232324c42ecab088aee66cb993119251c8ea522224c88894320667a4e1ae32493a3e28a132589ce162252608bb1921626791f1e6276a084d9c62824a50b0931464486511f2964c49d91124eab8a49ce11f3cc87864a4638c85942176222a89291c6174478a334d21)
(br 145
(k 7 19 0x2522622eea89214eccd82ac9d52424c8d0a4a8a679ad08d284608a195e132324a88c144443c839111433ace30cf40d3d2625f457874ade1e69089916752433d110cf4dc444e30d324e29274a0e29215e64a1e2623a4c1064a7a33498972296296748c91462e4608af12750c304b712733c2bccd1275142dc69926949622a228671903474324679031822dd0b16f16e544a58e327a50c9b8b319a33d1f)
(k 9 26 0x14a748b10d341ca18570d33cc51826cb113b2044c8a330421e7985596621ca39431c66488796e23227a748f3282498898a39d638c2acf3256545110b31a638c85893142464a499e17625655c1c425cc149c839e643ca587b10e1667590b0cf1927188594625641cd348423e6091920e444899ce17239c529271322c471879a521e67486090714a24c718e91ae1c6ad95621e50cb71d60af47c898c111f5dc2850b1292b443c89a762263048711f1ec3cca5145474a684994621e2c48194511d2cc50cd7146204698bf18e7488e9561562943a52741c47c474f32dc4c48794539c28ca19630bf49c878a518e2926988f9820932e5071ce1ce21c638b342c182798c92bc604eb485a72961e62cc5f8d716e3ac698c726e1e6958e320e24e8c8a197625655879a1612942c2de959d250c93874a264dc1dd0715128446531182a288c91f39c262799190972ec9591d26e192718e712b2fc2ed2714a24e38cab1273ac49cb30b134c4dd074857b11c176648e321643c5f82951133c1925499a28c3ccb7093292465450cf41c49c5db221314449393b2264749e91f3222a48ca0610b2944a88d13221c9d8af10b2dc3284d18e2ac698bf10b24c5484291112a679d20632948e8811c69089090b23e1765b85b90e3ac81881932644638ab3045d075a4e1629595b1ae276698a30a338c9e879a2642c2524d4898c92c43da3e13b49c991e6578651022749b9070a6514318eb17e4ac518d71c642d0f05789917e41cb11d635c930b114626c498850f635c558bf0a13248399e0c13cc174c91d626469864a922fc6b8cf1422446905f972324608d74640ae578a11522ac8c8bf1928e87994d1827383ccc940c192799452063ac6b85da1643c5185597e34c47ccf3a489)))))
(br 135
(br 116
(k 8 24 0x1032868f9131e654c5146994317231c95a46545274445e94a5845b8771454acc19790bd59449c8712b35c4c54923e31c5799e46c36d1d08fa624acb794521a4748d8b122656c75a6e103302a28bd16246ca894b11e47ca48b0a6e858679371965c4b0886a4646c8991d23e2bc890b90d75448897d26e46cac9610b11b618c69a9223e579451129d89d90b1a650c81867a461e68d913182554c895d1235442fd692565845351136413a34c28cb70b723434cb10a31ad3b0b748c524cf11d28a545311492f6a9826d4925c2764e88f12e2b45789b2ce1fca98cf1b65ec98a4e26247ca49e60c135c8fa1615d584859813062a66b83197e5ccbd8a32269b86b8db16128cb99530afa768991b24615e44cf352d29)
(br 108
(k 7 29 0x90a0e30479893196294508d31372bc3b88f2ae7590b10d38c5488693746cae903071a42958910a39d64ac9b13b5a43ad1110b35c4d5511031968f821d470d31969d8b7137242ac8d7159304685653221961c642aa216eb88a4ad240d1d123286434aaa260c63ac69842d534dc7191312b46ca489b864a3e33c699e60d2104529592564ec2c8b92aa684c88812a434c678c143529)
(br 136
(k 7 19 0x3024ecb795d206544a19070af0cf2c45e8810f22b42bc594692a25743f9032844c5590bf16426d290a16441b0bf1b639c638d32f6938b292326446cd707f0d74a4589822461c6a18e71b635ceb0af11e38c698bf15a234738c707f3049d8ba678e30ea294b48c72b224c4086497a1e49489927639c4e8bf1d6304cb)
(k 9 31 0xa517e584af92b2761fc57898a6a3dc2051d32c3ad1b18e18e4d92732456834d3113221cb11ce2465b8518db1ee49d590524cb29a28c579530f647cc910e244428891ae46ccf0cf42c14d29250ca39c69891f2761942e51d1a65f4a993724e5844496f1ee42c8d9353cc284799131ae23c294cb11231c5c99d23a17e33cb69491d636c698c738c7b91f2362144c96143426cb78d70f32e46396128a564c10588c12a642c7b8af3245b893ab22244c90d15a1928eaa22f4cb23e3dc4687b93254c55d3b1570b24343594926223cf31264ac859922f4a395311a1ec499452164745f8eb38c6986487b17a678c708f1365b8578b712c2dc55157146438204679270bd0fe9893b1232dc468751ee658648b711e798930f328c449510a23e83cc64a624e8694c10aa1823d8e31a633c4d8875842dca590b1466b8798c12c22644495a1921965790b1a62dc6b8c715a528ab86ba6254c8986d8a914652c4d90b1ae25c9188f96e4ac8698231c719491a65c84d8891a61ec5692b17e3045e9622a61b6548cf13656c958b711352c305a11135c44288ea8e6444ed610b152485a36949070bd09b97234d81256564a690b23e302638534b14ec2f4a10f333c524cb13a12e2e48913126a2c49585ba3e2248587f13a6485e45892ea1850aa231a2c43dcc917933c4d4e325215a858d351442c5791f3043248e90b14236c718c71ce47c48d310b732c2f4638c92942fc2fc972c42dccf09721647cc15bc50c5884985c95e31c679c654432d2913521c9d8588e347c4a447c931626090b52c142658ad089304478b72b64ec9187518e2745c8b11ce1627592b0cf34c26d0b49d21))))
(br 103
(br 107
(k 7 24 0xa140c5186ca0e156578db111244598bf0ab27439ccb21a1b28588696e46c938b74dc2d8bf1565cc8895110b55c54d0723e17ea194b27224c578cb1467489c8b333424e12e8da1628ca18cb2724452908f1422bc498bb1b62328185999657ca195120e434859273dc4dd31)
(br 102
(k 7 25 0x24e2cc5191f11a26ca29291122a438c888c3a3e13a8c8b324e23281871a522da40d2b0c92151b11f50c244d313948c28c93a1624623c4ac7712109b55c329410c928c48893952286a290b4dc594b790b39c29258a5224e24e909291214c51f0e32bcf309310a2328f8bf15e5b879858a522568d877216504a88b0a327b8a11628893521651c8f92b2c2214b29792365148c85d0e25a44d8a49121e45b8bf1523dd07)
(k 9 37 0x1225149493703dd2b29642c6992321a4c4b18a11d255c6d85e86c91e2ecab89341d4505d44851b3cd7716e1e6438c72ae54c2dd2314536c46d631ee28c42a6e4442eea396710a444b1a062bc3cc23cd92b259cad91111228cb190739ca513124621c838a29ce4442bd0332c1426587d2c24ac4ad1b0a13a432d4b1d24a49c9452a6504428bd2627988caae1574ac598fa58cbd850a7a10e73879a4631c55a6e19432c919122964dcaf0b3052a0621ccb59c3cc90911206a188c91b2821e6888599d2194638892444a44c4b1119324888e90ca478478b334c2bc1ee598bb2363a4659432f69b8d32062dc5589d11e298528af36c3a450951242534d590d2b6594ab9030a621d0b08f1960bd23c5b9d22a4488c7156196578638cb14d0749c5148d8910572629b850a4271883849c91444176939d2484444e71962dc718a31ee5f80144f48c8ba32d272a2524b48d914624e9097b0bf4a48389a97b42c49cc71034341d2938530a52dca38a1192444a89430da2cc499492d231c518d91f442c83a962525448912718e579231c68f848c5643e90d232324b71a624454853091174388e90e92844dd6710750c14a79ae65943dcdb0f720e6594911b19673a8a0f30feab8f70b652ca19652162443cc749311ee41c23d192f415c918a517a888839a61421d2444bd196438588e92224b848537256294a18b12b659cc90910fe3a4859b617a41cc70959921967496e27a42cad9662862be54d451222345147931267c6999710a55cb38c75cc1e6508b12a642ce749c2165b91b0ba1c4548850f3324a5873ac659c6d82ea0e24408ce9026262a38d322210c770f7252578b394738c2ec588f71962cc518d31ce5246c8c92fc9b)))
(br 95
(br 115
(k 7 31 0xd2888249825645491d0ada068c95113a2268388896624e8f8b711b16647d2111f2424486691f0e21948693118e41c5790316e44c4e9261624c49111928c5c4a494654c4893546c8186b1ae4ec5d92b126272608b30c12bc52495113514464b72b2206a885ba1a226588b7a4215244d0711b2064e89c96d2ee574ac95120648483a222368f9b2054946274a28b146c9a8890d2244ac8bb048a368e92725623a8191f126334578ad3dc2eccb)
(k 9 31 0x484f72a255ca288511e2cc8d8758f64ac989130ad1724c4a891d24223c8c8a338c699111961b28390324e35c21d1f0d914641c65a7609148c7589b0d225c578cb224102758cb1ae4a4e91031ac564a289111221c8d93b22623e6b8c720e25c59883a2232c74926111236434a19772ae2ec21c7585e8fe9ba461d2445070b62423b8439b21c63acb915e20e9d848c7b1b27b82b4d324c48d0311126241d1f2c41452725ecb693123a544319431ee718cb51c6389b15e5dc759272be0a93dc8da763a42567ba060f61291fc63cf71b25ed372a222232d2712759c959630f755c6395b1662ec2369b8cb38c5bd130af28649843a0626c8fa46648948518a486c9ae2c4b3a362cc4dce907f48c8889e95a7587492141cb193b1134ac6385246c92328e28c63d7346c2e4d73165dc5793b11b4ac318a39212a224e54973276839ee1ae16283926152172838d72ec4ac58a06222719561622426c91b1924e4948228b99d624e172918c950c50d0d0a30ac364b315a276498b11967b87b88d946ab8c11571b27485189d92646c588b314534cb19274ac4ac28e9392b0862ac9495723624c9d21c2c53114111a1dc658c11526686c89391b41cd703396648cbd84ea4e55c9482b0d658c95a6e16632d1f2dc49c8f9530bb1268d88fa0632c3a85c91224eac847d4152486847aa21824b856a222dc126152408ab0c627a3487111a444e91964344494726a4e883a6e15347c93a621726488191f11f41d1d11b23e908549c624e304888752762064989d15634c9111f2bc4d88891f44c2365d9274e446c304d7196226226a99432625451f0c628e71893a6e1124d88fa4234c26d111d22dd2909d28e13a8d9073acdb))
(br 143
(k 9 31 0xe71624c4948c91666688398e14a4a48699f20e36cb708f2164e9291964c49a92128e2cc2dc325212562f45d0d22942dc8f17216ebd88908e152464e73cc2ed531291d22e4838a5196638598f3245270f31ce224a18cb28c1969389389b9ce61c4b8b3146434a49313cc33893a861e68e8db1521b23e8911272e4ae851a9624c83a7618e42ca893144c44c5e88595113a568b31122269486594a1b65c93b16e252a191915341cd70b917628c2565b9e654c2c45309d1924446390d1d24a5270b71b68586da262166b851863a2649c798fe1292ee8591317631c588932cc14a518a11922c49088f1263cc35cbb22435d0746c09912e24247a5217a449870bb2e454cb10b90aeb78d93cc5ed5f0cd28c3d82c52944c0ccd712631ca59372bc0589265788111a46c478bb166325211962f4638a50f642c8991d38c23654c54c7f0932bc59852a1a6b8c907e23c5885c9e62867182e44e83e0fc478b321a38c97196819230cb0da0da668718939522b47f31623226ea0ada5c41fd210cd4ec6389d8a92ae13a7994210e252669621e64889d879a3a176938c72e43249d8915342448e8668fe8385d85d99a4ec638b712c2dc5994331638cd90db35c66c7984b2e64aca991d29a1dc5989397252c818cd9032a63d86d9ae24c3cd572462dc484c720e23a544e32bc2e4648d93024ec4b9711425244ed6d2428d849c658a930240cb891b16e434b28912ba4f44654125228c6c9493cc918db23cf7)
(br 87
(k 9 29 0x5e4638cb1b220e758f31b64c49d8e706c9ce5e53913735c4dd2b1371ce38d651211213ac558a92da4d4a88c119655c4793119236c6b83053922232c5295115a2444c885152324669311b68c8c751c4ac39d192ee59c639231b650ca38e34f40e34dc41d4328e2cc9c9532624ed2125636c6b9760d72a25ec58a8e4644b8a917638d292be50cac9630d65ccab9972824dcc194718263c9c8c92624ec63a4244c50cd71434a4af8b319636d4b14740c41c6592910750cab92b15659c9b8d70db26e1dc478ab1ae4c48888d10e48c5990744c2c455a0615351ce71131622d89118e938a193d12249c41d512965b4b094127632c6b82cc918bb2a63cc638b727635d39172196958a5a0e38ca8a3a2ae099545232863ac50c659ae2de545271414ac3cc5e8ad1465449108f24e2729b8cb1724acc94642865c8ad0c729432c8911d2842f4a193710e39c558a509a1d4469511b632c8518f49c284bb0bd08e23c9396225649cc90d90cb32465c56a4e8c848d37286af8a192b12b1dd3b4846349592340cf7)
(br 71
(k 9 26 0x42c838638a316e34d212861d62e4699b22244653d13d32c6b86ca721ce8191111b44c42c939134a416e83a4616e16e7396227a27a918918f342c719131ae8998b2e656c598eb1c63cc91a5223241c7195b1627b89199624650893a062266c94d2220f34a5490f324e32caf8b122244cab9031a6524948c72469c86990b2463648c94b2524e465a421534a4db0d70f749c899ce20e252858e7075a4e1533245ea3239c9082b97626c8387399628c54cdb18e2524650b3dc2165e8cb2dc2928c8e71825dcae8972964449495f216514898cb20e2ecd91131462be938e72362dcd74dd8f0ad913206938a39ce35d3103dd23514ab885a8203da8a7590b2ae52c919634dc41d110e71ee56ca994b1d24445d8e310b5051b12331c48d1309b9d69484849ba8a38d470db11346c54c7ba1628ea88b71ce4446990735c1e65dc508b1242564889294dc3ad232c65448989b91339c48d5f18e34d390b319655c2e4bd15231c4890b182172908a10cb2167482f4cb2243dc658c73244dc738d72ae1fc899562262ccb10b14443cc648b11725da4e1d61ae898e34c56f)
(k 8 35 0x1d65992b24e2253717658cad95328624c3cccb08e44c23a46c3592b2b63ac938992a254d0b226166238cb0d94e4ab8a30eb24cd71b61bb12121c21c6095119a5b9e667ca191323636ca9a0e11342c908a9a4e6383b8b31623646d9561d632c9894319a162938890f32ec85a460d7364669491222c46d8eb26244c9c9a624e1aca395b25642ca894523665c8982753735c448db1a69487b8ad1769b893a0e7980f2ce2445282306e12c49cdb2b62e4949830cb58c6b9431274ac4ac870d726e3cc6d96742c638b1a360bb3cc9e90b04665cb389117256c638d72563b8c78db19a2626594326c1b24390728626e658659763cc95a461963051313916e35ca30d724232c63830939246759a60d93245e8b9182236158cd0f631c2a466a1658c888939ae1ae5d92b12644c69966af846463943236839c61ae2ec4e8db1d249c598c916246c798959ce48d03))))))))
(br 160
(br 147
(k 9 30 0x11b1662dc264cd15a4dc4d836c5ba3ea189e8598e28e8eb1b117b294798528fe27c2dc9d15631c47cad0eb34c3a88d99a2a62368186b15e2cca18579e63bc838d312936c758819430a63bc5d9ee5484e8bf15636c65cf72444a43bc6158436c5290713e0942bccb06a4f45e92928e2dccf4649a83f85e8af23631c4c8ab16e594568b30cf1d5190b332c5da220f70753cc6994728620ea996128a134638a18b31ee2dc6584933d191765555901f5191de41c32c690e21f4468ef20e678c24ac2dceb10a69c6d9352aa564a909a2f45695118e445390669e62562aca19532de5149109d2b4758a1a7a2327b84891f664464bb0f72dcb094d4c490816e8c93123eb295309d69c47c9f11f1fc578ef11940c5997b0b71a62ecf3011d19274990f328e558818db4e41393cccd09f35c4eceb11e3bc528b316e2fcf707982b0c24849c9533dc4e5032f4b902997218cac9631662f69593d26e33cb0847cf3264818912368583cd0b10b2e442ca9073a165b8af2e650c5f8a19963bc7585ca0620e5582e87f20657c578bf1de50c889664e42145c88711e2f43a83fa522ac5781a5792624682495a2529c88c8b91442ac5912a3323329491d2ba2bca90348b955d3d06585ca3e7990b272bd8a896528e4d45b8951b635d450bd26a5997660813e4e8c70c6554db16e3ac5993b11f4a4bd8ef0cb1362cc758b93cc60814c9f11f2dc40cb31a62750b2222f62b427cb9059a8a2bc4a89713a214a503089a5b85486110b5ec638b32f42a49e8bd2164a4470bd32c8883f945304a897615227447c6117e152778c72362bc8395133c12a679294e4e90a3a3e28e908c10d313e9485cb221a4a6834c8129ac787590b29420469a0e2427b89923625641c5ea7210b3a48393913a46d35139147305650949e608a8f8ad2ce4f47b88599e4c4a190717e3ac41cd32dc4e46688f8d213e7485290234c4e847956132a3931444b1)
(br 141
(br 143
(k 8 25 0xb74643d8ad2a641c9a856a4242c5ba8a2168685fa063ccb90b3146bb82651932c28a5b8e31e64d473852a8e6c86d93b0bb316638f30a53647389d99638c810cb0f71965d82e4db28e62cc712e3cc738be11e3647997715a2cc910cb33c1e65c8d92c41b64ecb90ba25cbb90b19633c799d24445943a98216216e36c519721666085bb1607647873ada2fc67836cb69726382b51913a5d4099892ca19e94952232a484ca2214a4449133417a364154a51222fca4a064ec364a30ae17e7382350b10e36c4e8a61466785dc3f9465b8858ad96e59863cb93dcd7)
(k 9 30 0x14a2e66d97628c4646d9964a45552b0c1434749431e62cc434b10a3083a8e239112e62c41b632c5da0e29486891162232a29ce3a441d2b0a53dc4d9431e62cc39c1dcb70d758c6385b9661cea28b79e6445370e72be3dc7986c8c117224ca28c71ee5b8db0cc5e4ab2063f8e303655f32e5cc4d97725621c948b117616e7b8e71b63f851a0e62c62d630e73164989ba7a40c57ce91c6c7851c6692916e5247b91d0cd5cc9babe35c57d430e740c798eb1c6ab8658e71532c6558558a9222b79550c7364af8b30d72dc57cf31192be39c609650b940c598b72de58d0b06b9b663c589115243ac858f750c5bc5885b9ae2ec558c74342166b9d238c464a38f71c63cc59955286948b183ad291462cc718f320eb78b74f48f0d923a57c468b913a0ab28c8c88d21a32ca288751c40cdb0db1371ac86a761b62f5070e71ec4a49da860d705d10a584eb082184478871360aca28ab1966c96e0533acb113b2cc1765c84898e498cd0a91ce2765b87597a334588548cd16235c8692b54ca18b308ea0e499ee1ee36ce32fc599371ae23c558bf14d4f419652a8e0b29a8930a526c5e8953642ac9d06b2c423a9b9693124ac288e3252a29a90b10faa4842ca558426a9c8d727a524ab90b3a42c59113943442c948f72423885baca05594a6c9290e214a749021390fa1d4b28cb13a254549b2434388e946435c958f311e1c4365372444a4cd0cd444cf))
(br 129
(k 8 25 0x2fc5989d15a32d312c635c6c8e726e0ef51d2b28a57451cd311d2aeaf895a6a2627489daa21ce3bc74a1619736c95871514989d209f2e4a91b2434528b31a638c65835cdb2ae52c868e311ea18aba3a1961ae244db5343a4ef0c11963bc27ce91b2798478b917e42c518b31c65886c99e2da4c4af47c11d364f30af2e4a19ee26e0b13bd1d4e428ea195f1474443ad392ae1ee4f88f1432b451ccb13d59c57d8f1432225146597e1ee4c84e4e74ec3dcef0ef42c50c798a39ce60826cbb2963644e8af2567482e4d91ee2ccac93119a1d4658478f72ec3dcbf13a2ac2aceb1de2722ec6d90d27a3dc4e8a939c3342ac739b28885c8f72bc1565f8ef38c3649d8ef3cd3705c9b62f4748a5256544a591d06d9aea185499e2bc2e4cd47d19)
(br 123
(k 8 22 0x17a9b92926a2ec4e52119e2fc6d94d19635c3ad4308ea425b46b883a8a204aca561e650c6d8c717e2ec90a3e1961325b99a2aa139475191194aca197723e534b695204ca3a35ca2879a162ae8f9430a9565191392c54b055b6251cb0858aea5143cd1f4c455c589612b24e483a761e648423d0b1214ec778eb29a1e6988c70f34ac4ec7991f52c484d711d17a36ca194b1263bc9da7227a47cbf11f1b65d835c85a422425b54318e26e8e85ea560fe438ef04b0a65f89caba4f4484a2a3e23247d4b0b74ed072e41ae50c598c74644654726a5348f9452764aca885c99a4885545348cab631cb0a0e38cb38b32e24d494812eaca0ea1842d1d153484719451ae5ec9d8aca863029488cac2272a68cb0c72643cc65ae22429aa6e1aea588e9592966253d0f314b2765b8e347c2422f46b8cb152264af19e5148f879907232a5829aba584858bf4acd9)
(br 152
(k 5 23 0x2e4589a67989118232c52a3e43447cc70c73ad451362bc6b9372c6474b09112864ec3ace7)
(br 144
(k 9 29 0x4e42551d17a5b43ac7993b26a2fc478d229aa491f14d16e6682494a2961a68f8bf15e2ec598ab294518af1661d4698bd1572dc558a591e6b86ba7616e50cef0b31571a68f9e62ae41c5351f17e5245e8d356c2ac778af0711024f8d30936445d95a1763cd2b16321a2922bc5ea0e31c6d8388db27c95a8e2161de34c5f88e29a8696229a50c55c35d0b3bc42cdb2ea2fd7b1072862f68fa6e2164349593b3ac1e67785b91f50c5f9371433ad290ef18e17a50c79a3e17a36caf0f34ac5f9c60f31f4428a516e3ac15e8396220e5e93b0a54a5392e465847cf314342c26d570b95341d634a0e16442d5909b10a47c5ea3225208d47d793343ac1692919a2348eaa20f34ecbb92b26e1fc8c85ca8a31c778ab1d62f44696d2b42b434959156164250f30c623c5d8ab1ce4a4758ea25424c8f9a126a2f2a38b72c41d635d074e4c10eb1c61043e96314a33c9b858a3e33441c492a235caca221ae50c5c8af1461367995923a2fc698959d632c71879a6e44412c6385284734c9b84ea56176b786517e2c454c8e9ce33c39ca305d9727986b95e0fe47c478951627185e89d2aa27c4288f14a62c51ce726e75833c6532d0712b2a620ea195935a2f2aa91d10738ca5852aae33c949831662ac73850d072b22e4c28e31562546b86ba325ecb8a6e5349a93b4e4d9)
(k 9 30 0x2b64e48fa6e2162cceb12628c47cc715e1194dd5315329a858e926e18e8389b17e5dd930c75cc41ccb14518c2ecef1c628c7981e624d19364eb0eb2bd2b054c858a964c478a994723a32c48ade465071c621a7588f96712226c869731e63346d8eb574c197b1393bc1194e50730642ca6ab657ca49a616510b35cb68e328e364518f31de3347591d15e9595f292b48af8a990b1c69b97b2ce554a48c5a3eab815a21654c9b9722cd191e63bc9582168faf255ce90b92c441ccb0d7304488cd0d93ac9ca8a2bd3527a0ef15b18e5546092b13659d0b1c632c7393951433e35d1f51c758af27a524b093721a9488e871937256a28959ce0e941ccf0cf36c474af0db35c9a8958cf11e57c7790d1ce85883aae2ca3cccd2524f56310d0bb464c19652f639cb78b31a621618e3041b2499ae256b08db2ec5f9531191e62ccbd89d13e5946d95f1b24a5632ea32c2ece727217618e57cae90d2a627458ac636c9b8f323e67d07042c932ec59d5316e20e639591b6555571792b62644886d21a57c8e97319a31c6d879a322fcb093919669a8a28c42c9c9372564a4eb12b2bc9ea761d226a838cd11f3bc8c8cb16638ca68f32da216aa8bd8baa3e534b3a3a58c4d88e9d623e869390d951c578838f31462bd3727a24551047d530c6584799391562c4534d31b65453b2b633c47d2b12b38c19e5351d16659466b5a0d9514e712b3bc42caba6a19e47835c1aeaba3e4744d98b2e632ca38f3514958e734e614869614a4a493d52c3644e53b44417255cd68b11d64ecb195d21a23ca89650d71d64749b8991c68c95526a2cc669294e543)))))))
(br 152
(k 0 0 0x0)
(br 144
(k 0 0 0x0)
(br 174
(br 140
(k 9 29 0x55d5908f8bd18e34ca993504ca1626a4fac2104d88ef25252965246a294927a1c41562cc678d913d3cd452ea2a4518ef0e240c7489b17e3049108da8a5e4b09490ea3dc3898d1825656d09d0c1132206b089f1b24a545083982ac8609815942ec6c90726a4f44dd291c64083cc8d923112364c890241c9e9493625b4669433dc4f4692e42a5710cb2468882dcf7544304295452ca4f5390e913511f42cb288f19e18273a3627aa488da8e1b23892b2527044a5614ac488db33660ca188f13e3bcaf8712fa0994ad4713d23651d3709d4d46785d90b584304839b218257ca48b31de1cec4a52a284f51b1754d571099145584f716354436c81a222c64444c8c14e426ac086085fb02818518ef26e57d2916628ea487b8c14f441cd30c0a0646d4b0e95c441d511354442e46c92b4e57735c1ae5d90708da0e6d8e31a60db35d03196302514819ce2a6c8883a461612648d8e928e39c6098e1d22a57110b3bc46d1113708a29419899179584114c71071a4738ef4e454c5faa213257c77a961034dc7395b0914d42f465a5226a3a9712221729c95127d1307382095634c658b70e73cca19491926c8c72360e75146c9492064f50b10727c46c5155f4a425273a5620e718859de0c14dca889d23642c4991120627d2304e992192528990712cc6b8cb0e73342ad070c911b2ac8908117116e50c65aae4e44c9520799029b9392e42052b3dceb0c1073aae5848d98d1a631c584db312949430889826c434a72252304a1975544958798ef52c2a2a3a3e18e47d910a91b155c1ed65136154528450b61a44ea7a26e274a19112c27585e481172584c88cd0aa1f44a8691922645286113aa289e8ab1e630447d512c24449103255f2ea888b097a1566d88919a2dc8d8b0a0e1d2a9888b2239c5499e0fe17aa89453dd27)
(br 148
(br 136
(k 7 23 0x1392fc4d8cf28e8987d30a2f4ac9391d633c334b114a9382c47393949c388b714748c678f31a6868b993919e1244e50d192a889c91316446c6509ca26164b983ea764d4af9de26a5645f9d21ae2950f0ef10f4ed4909d91f49d4b1132964ec8791b5842fc6585f22631c799672ae33c8f89c9ae46c3ad6519a0e2869472969585f91f1de334e3)
(k 9 29 0x135044982a2951058a2651c2c4a399d434af8938e71d64ad370a56846d8679d24f43d923224549532a23a4af90d1262c45d93b16e246958919de1b6639829c8a8a9643c2c45c8588b74e46c8c2162294af96722636c86b021de57c3bd471ee544aa94b21643c8fae22041b68985c467af632457ce91ee2762be959551764dcb98db2dc28c89a96136a98afa4627a9a84492b146859022a62088f88fa1626ca38ef1464dc869820559121b65f9592e64f4c4a2648c77a4e11317e35cb8889a1a3bcc119e3dd390cd10b3a45588914a2e25485b972624a993924e3089e8899de2fc749711ee47c8790b19e5885c4cb0cb44ce355c1ee38c779721c6528a299a5642c51312b3ac47cc10b12aa9382dd1f1ee26c67887a7a2cc43cef21a58c9d88f5cc27a24e4daae52c5cd7106093d55c6530a38c958f74dc625511232a251c2ec6ca2627695a727989584c9392c4209a110a1472c4638cf1c46d838ae228aaf8d714717136c9d8ab1e64e4738d744c4d4e90bf2269386385955f24644c811661526582053d3ac2052b0d71262cc5189a1261aee988990215d9d1361b6748f330435c598e31628582e4c10c144c718afa565542946b98919e49cd3a963021c45c99b31249da10a91849cb0a8d81d4cd19e2cc5d8a91921328d8758bd18e33c859372961e43e89b1b646ce9342214659591aea481d6659923025e9131260fa4682d0c93644c874844a4e51c869390cf32428d0f1de176288b329432c2949a9b22cc5e89f1de2084c88d27246c448e230424c6599a1b23247b8892722ec558f31b626e4f91317a3bc6685d98246c2646086091244c8da169d824c9da7a2f69b85ba6a0f6778bba5627644c7109b27c448bd18246c5ec4f8ef4e44ec5e8b71e63dd272e44ac2e4e917a3348591b52561))
(br 116
(k 9 27 0x43d3d3021763d8938409ae23d0b19e216c888d162162216a297d5a4234cb18128a6c833d0b1b243c658c11622c2b7a9a256224b097916240cbd94d54c32c8388954441cad93e176216c0865ac243c6c9032a23ac544c09534dc589554344ac31c55d7728a1a45895332650d3d2d2af887885a8a15633d0d59421e55d2712656429a939532ca5646c981162a2a962a24ac56477a16898a989b93d2f22ac77a1644c3ad51126216818b12d232c33cd94d42562ec43981534758d71b2594639551534d421aa89350ca52c639134ec478ab444b88858678b14f54906795117a4f4598d31965849da4e3ac819131262265889b9b2324b89654e42ae678679692f45c9812063cc4989d1623ac87833d355142c53b196272b290d13b256a4893abe2928891346c43c50c4353b18254d4d08daf29a88f1720b946ca88692a69e8c08db40c1b62a4479430a22c46491143d491135c41725245e9624ac6d85b8d321659ca98a523656ca69570c94acaf8a1206c0879982296534869912a63057118918e8992751440c938a89275345c8c72ae46c325454dd1f)
(br 136
(k 8 26 0x13b43c9a9131ce2365251f2725641e4a49ae21a44c4ed1f2b23bcbb13552c0cd4e51b2466788f9b223633d031355845945b891a76204a18cf156264608d726a8384096519a2745891b1ce44c44cbb1e648c36487a0e3bcc683351b51c17e879d60eb3bce30d92de868bd8cb47d2b03650f2da54c83a8644c1fcbb27647c8690319e52cb08e726a35d510d319614a26404a669432c415666aa25b43eaf21964e89aaaa286648bcb222fc325611236246252b0afa8eac8a89131de69c4d8c909e2b623d5733254c9597d0496c44ac5b0ca46c7589918e9ca3650c3290712a1d45b8509566345f89d17a2045891f296286a38c8a6a65452d592da21aa890f0712445356133d27)
(k 9 37 0x16e51c49a7213905d9e636d0716631cc129640c77a460eb3654d0c14347b8e319e6c4c09822e47787d14a3349d89714634c758f33023dc128e313a5546794b21a182a69521828581fc5598227c5489d1c63dc478ef1721c49393226e8781a53d0f2156448f71c633d1b041c7b8c71ce93a7202e4db41c518cb11238c3dcd91329c85c8e31d65b4a68cb18263a462de3dd1b1231762044c8c71ce32c5e88913a38c4dcc123c3dd7112342c2e4ef0d733c6250f12b60433d0d28443414a46c33c4f420b42b28b8912508d9276434608ef0c11d4304514e44098121643cc909e8f71129c8d92765bc5350f0959913dd1b13933cb69431de39c468d7216a4827a5bd1b18e4ec7790d1b2234738d708d94a67486ae21ee839134e428817252a7238c4a8cb19a234991023082ec89a0e2de4e4a594329a32486ab227c678ef21e524b8ad21494f441c4c87124e46d4524424e8991b0c22643889c9c64dc4e8f72165c46785e5391de2fc678f748c8788390b5a43041c51b32443c911714f53505bca3a0e66ca48cf11b4f413e66cc92e28693725627aa98b8a269c8d911a6243250b1025343250f5842be50c4993d16e38c69a7233cb889f1de13b4e42cccd17634c5e8bf14a38c678d926a5c44896d226918e73821b23bcb68cf1ce5c5910cd30425616e3dd371c626539226304304e70c13bc6c45c9130cf4ac779711c61ac33d1b13d304739e6a28684c92923ac6c93b13e34c40cbf0b7304739131de24491971434c0846d395a48590f2c416e9b8bf1762cc245430cb38cb196d0c949c8989c99a19a678e71493bc3647b90f13a2aca49351c683887a1a584858d75442e435ca49692ca6848d9b10e29e8b12265c4609271494351f)))))
(br 136
(k 7 18 0x2265291f21e14a9a96111b38cb29492320ef2948fa520e24e951071a1eac86ba061822ac5b8b3272565270718ea5896232c698eb1c616e9c8a114615a529132b221a558c10e724c6b811e58a4e47c6596114624c4d8d31c64647f12924e47caf0d740ccd)
(br 96
(k 7 20 0x2cc668d71362bc3a95910a1272247585b9ae3342bccb06a1943348c88742c2245791f23c0d2578b71521126693619a06b5ed572b2215a14a4818a293536449c739472864d5c12c25148391231c39c9332240c8c8d4a369c8ca8cd06a2349c94516e2546c9621b22462bc3a88524e35c1919aa8849cdb16631c5b84f50f42c4a4939d641ca688fa8a1293bcab20625247d1b077a166687f2e4594aa94d26a5656d)
(k 9 36 0x17244c478950ca34c9a871a061568d8ad21e2dc9390711a32c0752265c8d74a4569271c426d0d1572365948192704214a2b4b28d31de3353913e8c813e9c9ee2e49da8a0c919a8c8650af38c878d31662b49a875544126899190cb46c38d511ce161252758e32264753705c8e28183891d43c9185c97b49c15e6485c96e172938e71561725683b8e32a252849aaa4d4a688e8a54f4918fe1eeb686495117248ca98e7515b111b23243c66875030aee9489f11ad0844caf05c8eb2bc559ee1567189f2362b46996520e2d28785c8ab35c7384d8c932c8910f0e20c28c8e32462ac5293a2ae08ea7a49843c6118e34c5594d2365444a55f13e41d3b2265149a9271292156116639c81a1614a4ec1859523a21459a3e04996e31c798b29a61c44a88f18411d031361ae5786388f15e6488916632cb685ba3e294e9038c869531851919ac8828a5baa239c6496d23631c528ab36454959035cb94a46685c8c09a649c6b8eb32246cad12921431d590cd2a42e4c90d711e8c8549362362a4569c619238c638ab19a29424d1b286464938ea1ae4e84f8932242e50305f10e0a52ca645192b4cb0ab0a921e31c5295a40caa9ce2c2246ac9b208e9ae21c3649b2dc9a91319aa89021a40b91b6918f320644c778718891b21fc3899246c9d94526a9c9431ce1728389c9662866b90b08556487864a4e15e6589511a1b42946c9d23348f8ad2842ac1848e8d72865449a95928a254748d911a1926587915a508690c9334738d31524a5490718ea48ca491f13a1e43696911a46c22450cd316e26c4791b1561727488f9669495112a364b1)))))))))
(br 76
(br 153
(br 136
(br 117
(k 8 28 0x6691e938b30fa4ac339572364fc5690314f4bc8994912f2bc648f30c71ec31cab09f98d2e626c23c674645052b21a09b2ac5b89d2a22b457a8e18e5e8d310d32cad9262324bc4f8db0ae51c8686720654c8d8c91822f4ab89b27e524898d618e4ac5986396e7185592725e8a88c90d1822f4818db0f64fc8992b13638cafa8625644cd906483583711e5b891274528479b22844d84faa616e71847823d153245b93f05b9c63e8951d22bc8695607d3244e8ad14a49838d4b2f413a568a514238c564b708f5cc9f8bd26a6385686685918e3a44986912227e3e83f956294a493a174a98d917a25e16e559c66982d8ab3050709b12b49c698ab1422ccb10610ab15a6689512228432cc127254c284c70f622632c8388d23c24cdb12b4a424c8c9660fe2dcb10ae9961c4b6885122284598db18e3049f11909d31d4909d0a50fe5ba861662dcd90b71b2274af139454e7)
(br 102
(k 9 38 0x1b603b8635e4af11f15623e6d96e39c979231696746452b11f1cea4848cab4649d0810f320e4ac8f869ade20e8c8512749c95a1233cc6da1a0a895e464db3240b265838a3e23cc72360fa1a646c8785f1513cc3d891274638c928c32ca113623e04d95653c9389f0f2658d32861a6478bc9652dd0724624e6d83fa1e272da8da95a0fe40855a3614f4d4be96511e34c638b733a4e8938a4a3ea085bc6393941ca0ab28a809f34cb294d2bc7393a1b65691b18e574648a11364e51325e2bcbb96b27654cab95f2b215cc893f0a64e89f2fe56ca794314646c478b72923249188988f2326d90f06d93a9b89b9e62564d889a1a948658ab14626ca50b706b11e43cb69592568a87394226c8d98208c850aa21d97327e28ca490f23e31c2acb70cb564e710f34c8692305ba36434478c9146294508c128e2ac3d9e62264d9261192ae16c5693a28c9193b28e4fc508a51e63246089ba1e26c39c9309354c8692f40c2561ce799490ab40c9791f29e3f873a1e4ec44d0706d0f24f92323621e41cd30f628c8696223e41c454878c65cc2c53711328c2bc57077464ad91b2062946992f0f608d10a13e3e9231072841d883a1a22a798572825792b2065581ed070af27c8f9292b42948f9470ae4bc3d98e324e3)
(k 8 27 0x27e5b8b11262345e84f2e657ccb051a0e5b857a4614a3189116623e6993f0cb1a6878b10af24d3b12326c32c7f10716e4788f96b11e58c9495927e5749c89322a19ca195726e6d8718931569585b90d2b650c8c89f162304ab95f1b64ac54c4f96f1825751f1564a453c8fa7e34c9b9e61e64a43cc8f0f30ec156528f325250c9595315a69869922304256879b615e4f8838851221b2698c10d636c9b0915cc4e4948cb2f453c9596616e58a4e21e4dc9591907995e2c52740c47d1b0244b123e31c4dcd909140c5685b25636c65a4e41c3e9ce0cb41c2f41ecdb1270e336c5184ea0e1c48c92f32c1dcc92bc24e5795a0e331c9b09798e4986996615932d030af1b27387388d1b64643f89b304146739620f6156738d329513)))
(br 160
(br 96
(k 9 27 0xbc87b842ccb06d23c8199a9b9592562cc8e92f18e22a4749595e10d15e0888f644434599de24e5148e8b347c4743ccaf4f40d2bc8af41c27c4a4af4ec26e349070a232c958ef041d795142ac691de256868b10a45786c91d0d432c5e91d5b45e48eab216526c4799a7580543ac5788d1a48faf21d40886d17a214518ca09e95e4543a8b14749507706c8ee5785992621a4a8a328a2041dccd027c9e93f15cf711b1ac5188a95e3bc499451624d83224e6a43a88523647c599692763348a92224e4d855966a891b18e3acbc92928a5942486580a07e1e8510cb23a0624f4291741024dab215e3a840c7523c196558a91462443d87515e1dc978ef23e1290d48f33423c1497a19a0e81aa2a1223288e92a8c8b28b727a454558a312a1d68e8838ea2c811e3a9ee41c8d91f18e2cc4d87b1de0d6858938fe4546d85b84987249c39c750691fc2c92f0932768f90709b3bc0d2499072162ac2bc9b0f42bc778ca1360665b8f315c850594671d49b8498fe3bc3d8c71362446d84a15923e3a9460fe2ac5189591f2522443d90b39c479151de36c0e49b334b9)
(br 116
(k 7 22 0x4bc8f95e20e3f92f15641c47847a167585792615e8e879a3e28a3096e26c58847c8e9272763acd32e43ac850b728c2dc8f9b610b23cb323621a8185e881a3e42c9390d09316e589de05793a309750d35a43acdb2b24742dcef24e364c7)
(br 140
(k 9 27 0x9b1b64ac8f8a30f65448185193b0a926cbd0b72b446cb309d9b65648f95725e2cc7991d1152ae4bc799725786687f1462cc9f0a341c3cc3f893206184ef13a17a16e9d8a528a23c3d8951152cc1c8db0c20af2f4b913a718ec9021452f4598614bd2e44090d08e1943089d2442744789b0d25245287b25e38c5c9d62364e49788f22a24c5248d8c255a3655cba9790c64ec579492ca4547389b9b62ca7191f11527c47c6d8f62ca518310312725e85285120e4882529f936558188912cc1367595a20e0ab4dc59847a0e75895ac649c2ba8da8a13e71979274c708d9720c44886929249c978ef23e2bc7190314a3a8b72bcbd93f2a626ca485b97a31c545471de36c4f97523a4ac47d1b1e628ea193b071a7650c83a5e1e6172b28eb12236c9c93b1de2f463a4e18e50c83af224e3bc3ad1b2cc2e48e93f13e4eca492b42c49c7799a6982881c47f2bc3a8b710a03599a5b8712da2094512a0fe2dc9306923c4349c91f092638a31660a9434ab0104cd50c9b0b71522bd1d1432f40ee2087128a4e4a883b90a10a55897a1626c5189318e528938348cd14a7b91513a24c8583f9ce2daa493b20e3ac23cae98e10a574b70d30af50c9b0af2b42ad450ad5946105f11e31c558ad204cb)
(k 8 25 0x8188599a4fc569522e49d8e71de45432ce31661525e89c98e5152929a17a15950c869792d2244b90b731ca689b9964acb6a3a13b4348aa5e25650c659772065b4ac93b24e38cdb1850b14ac548e327e42c9a96d21a4ec97a3624e22aa58e715683893841d1b24e57c6d89f1e632c9792b4e4a489d27642cd327a47c49c7588d8822aa4f91511b38c2dc63a3a082254e712f4f424e2dc9f27e5ac9e8954dc2045b83d94a8f855a760939a638c598aaa3e4ec411560a28e95e0fa4782bc1848d95640c429960c43e89d1461364f8e709b1564d4c705b996474eb1662c57905b8ba97a38c8d8e718e4ec10a1ec9e8828e85992247dc111e2942911b2762bc4ed15524d9))))
(br 168
(br 100
(k 7 21 0x5984fa6e1566d8f327a47c498cb3dc879130b326c1fc4894a14a518ef13a19a1b226c7d1194748793d13d5148f96e07d2ac22666a7252452a0e16e7484e5371fc748c114a9493b19a0ec979430913643bd1326a40c3dcab07b9568383e8ef2061d4b68c11243051f07491e1fcbe9931820f40cd270922ca308498764e4818cd13e47d1903e88c99a24447b6241ca59270778cb4657527a3a49d13d474af)
(k 9 31 0xaf0e3334a986511e2b42045189b8449c65797a0b715e4295612659a3223a0e32c4208cb2b221529594758558579ce44c6595e47c8690a654338bc855a1a6549a93d085464db1de1e610a4f90f1b63bcb70af1567585589b09332d6d12919411d0ae39c4f90a48c409071de3acf723e3b84496206b196ac8570ee2c4ca96d2a61fc4985923e204bd07b936ea89c92a0ef214b306d23cc10464f72162b49e91320e2c47391f49c4983d09e1845290351408504a36c4d8672867190b2525e8750bd2dc4994521a23c408eb20e2ac7d01f4bd2727187521624c0cd2bc5b9621c442a52514ba85ba1a32c758ab1022b4a68a50c44649c8db1e62ac6590b16e43c8f85ea4e54c7594511916e669a6036a1a4648398528632ccd1662146d81917a1f48591f27243d49011e8c8510c2234408a30fe669450fa5b86594a1024281c9121965588c8050825686996616e9e935047d193343ea925346d93a16627413a758ef166194468a31265b8144af196104bd0cb214294ad1362ac3085b96241ce908f0ee28c304b30af2f44f8578fe113214e329215c5947513a1841565699a2c4910335232ac738ef17a43c8992f3a2654b68a523e4d4a491d0fa1ee2dd0d092204a28e3162508948609290854f5590fa0fa4789126a474408214bd1374e48388f21e574899c614a4a848a8a26e38d0305b9d68683e8b12741825b9452062444f8e72924bc4bd1311e3a4718a52ac13a2d88110a14a5989b04e8b63889514243481844ca113e55879982156a28a332cd9))
(br 96
(br 140
(k 9 29 0x2b24a4310acaea5b94320e4bc7399a0f4b792923e46c75044a52b48eaa7a23a2889b0895143c8ac8ca2864f4a990725e4ecab9030f22448fa4e0355645c8511124a5151522d228c2ae658f32ac978ef16e1e45a50d23e46c328c722a24411cb326a4f45d0312b24a855c4489b4a4a282e4750fe49cbc8779121e44dab244c4a8910914548f894ad24f463aba1691362766686528a9484a569574ba92723e40c4745ca722ca5751526a4f419ab488922a194ba93710d4e4ca9351925784fd2927a0c449d456c440c9109b9132de3bc6daea32c948c724e59c2dd450655746d5071432cc2bd3d0cb45450cf3564474869450ca4a839c55c312166691516626c408950f2174329655e5c106b21a21a20855865a524548d8b70f2668868812da164b288a112478358411941ac478a311224cb29371d62dc4086512a3a89c96606b2724f4bb92f2ca3a86d91e42c6687f21a5c86684795e8fb420db0f64543249312a5785596e0b71ac6593615e3b89798e2527788e87527c2e48991b1b63cc498cb342474a18911fc6847789f22a9c85587785b2e46599a2c68f84f8af5e4850558cb18e27c8989315e166b790a0f716c6589f1de2bd0313d49cba9351522ae24d3928a07516c448c7956758599362722ac838ef2d25b49a98f1ce47cae96f2a64348d94533423c5c84499a2a463a160cd2723bc5985ca4e44c8e90b1d4450752b226d7964436c5b87b9262bc6388f0af224bd)
(k 9 32 0x339ee28a17ca689f3ac638a31272bc3cd352061ce8a8578a332c236555450d91ee8693b14527c6a55927a1ce89866a5e2aa4dd231591b25793e41c3293d15e2f2af85f0f23342dd0d07f15e44879af64d45e54308555449d6f1694bc474839260894352b10723c3ace708f26e2ac9aa2615f514668a325e44c8e93d46dc10b73bc1de4d8599d658883889a4e0eb41c958b31b631ca695f2d639ca19ee2be26a83a361434f51d06928a41d0d05091d2bc86a5e11277b22113704b19532365949d99d2f24dc26eda99a23cbe8650d28aa720ea49c1d43b9071ee0be9e88924e4bc8526a16c1d4a30f727c31c7b06323c1ee4289591521a48c8e89b0a2498fe1371d48a89b26a6688a9de5c9b106388e3ac136558db0472bc5b92f23650ccd16715950d9910b1d646c658bd23c9d81a49aaf2665130af1362264f8f716e31c328ef06a2084495d11e50c77a1a08939cb98a90ca5fcb58f32364fc4d8bc9de4bc6390d16eb4849c1d152c281a5a92cc22673a8a1668e8498ab8f303a42c5b8ef25e428650a21a416e7790215e4489f11e2163f97226e2dc8784e4af286104bb93b27e3dcad92f21e7390b0693bc8d8c71e62260db2bd7332c19411e579121b64995b16e31c6584346517a5984499a758598759128e815e8993f26a46c8795b18e3cc518a62dc5ccef1661664ec652aa5c84fceb19a31c11293a2626e798ac91343c8d89b89b8af36c638b71667b83dcaf26e2244f8b711e1fc409722ae226579de4d873a8a22a42c8d8cb0b94343ac8921e44c3acef0b921655c7787531c0d6428f3162514668650ea39c5c85e9121e45b84d9662d6878ef1052b7041ce938b71ee43c6387396619a7791b25e13626e5792b2265c85793732c334858651261ec468d925e868448ef1524784492b2aaa2b4294859820b223cc91))
(k 9 36 0x27c24d2947d273cc898a32ae2467193720e0bd41cab9261c67b84e4bd2464344791d3ac818a112a579450949a6558d2857a52252698759294d4a296d5241b4e707251c38c5186692626c4a91f1425b83c88f2ccb10fa16907734c5b94515228c479622cc5587d3a45289cab208990d25641cb790f19a1f4931ee594a491f13e42cb931c38c749b6112658c904996e0fa5e86111223c1a8a507514a3f83a95e434938510af0f41c45099a2b432a722acb91391ee42c8f87d28a6d86d08da7249c779550b62cc8686b0c21ec468e729a27c4491f2164283cc3cc3dd2f2dc7596507f5ec4f89797b38c4bcef4e4b68758f7514859920af4e4429961de20e4d44ecef4e48f92f1d21de38c5996223431d0b1cea483bcb924e6983a4d319a514599952da1b473ad22924e8791524a5a10a194d26a4f432c1dc3190a25e6487b1072542bc8d2864d4498a79131d64746711e0924480c4af1c448c559a128d391351e41f42dd590d641cb688f0f62248188d0b63ac558cb5145894222a3249e87119d32dd10c70ce3ac6493528a224389c13a21a4548c226acc8578eb15239c3ea9216e31ce92d24a4698644af2f4289b211d26a1fc3c9b122a5b8c919a2f45c9452048c86684e95a5643a84e88ca3e5c8b321e40c548b108c98e334818ef22a685690c736431a8c959152534cc9a13dc4646d93e19124e30959296214669e618e204a38a5332564a19071b62bca691d3425545491539c1c615e1989b2d216c308b1644cc88c90a1c42bd490fa234878b93421e49d97a32491)))))
(br 167
(br 136
(br 113
(k 8 37 0x136364f32a648c9d88f1262ac4d9292925a459a2a694455430413bcbd86c9460fe4286d98e1e62c4558d214d292878a156448c878cf96e2c46c8db54452d2f0410d91f557147294af05e93b0c6604b79370ca23c4d9232bc428611b62ac588a5244ae831ca095b1b250c97a5626a605071629c85592e12f2f423c4d94a36c558b120e898c90b746c0b3136498b727644c5b2e628c1965e8b32561465b86914a5649496b13623c9191352c41c970cb43c4bd4714346c588979152aceb0ab2563cc89923057a0e2c48d08aa0e48d511152da54456a3e2b232ceb136136454c7236668a38a4a5e15e558d909f3244b89b1b646d03)
(k 9 32 0x2cc4ac43cef324938529ae3cc658651ce2b529093544518db0822442449c9825b4ac826c759ae28435c8695624e57863894a263cc87926252a18db04990d0825ecbe9491462349a81c8fa44c2ca522852b04d9ce658a5a321512ad0733413648c898b11ae27c5b8cb1b69493f0c2584639192a252c8191b3424dc938910825b4bd0758478a8996938ad0ca46c4dd0f11b0cb43c9fa5612732c898439cead8559de1b64ac559a90b76049f8cd18e28c0e992949031224e84a45b05ba5254d0f0ce1dc32c8f17a434638d70a346c2366d92615e24e79a7e25c36c49a962ba4fca8879926465230939b657c4b94b14646d131131e6598598a32c424c9f863a4e73a3e0f31024dc3e9422b4948b12aa274598668669e6738bd19213a28c3f9352466592f0af21e2045e84d9ce818558c7164478778f350c49c32c9d12631c589d219a43c608bd10231d1f23623e9d879843c5196712665a6a1e69d88f28647c4d8c72a624477a0e13a2863cc2985f0f249c4a87710a1d44088f20e5b87995a31cb98959663bc49c9188f25e2dc8d8f32061f44995628c4ec978cb24624c28d4321e31ccd05792f24cbd08f1967385596275a2a0fa4acb39573029496d12a25c9795e244478812361266b8870f34dc35ca321a44c35d030af26e838ac991075104c108f90f4a4499412a646c9b8d225e35ca509391f27e54c838952da4bc9b90d2b25784f9ae4685e8f311a5886b9560cb41cc708998328e9396f2b64549f90f12641ca891f1461f4589431e640c6b8eb39c3cca89412725643c97327e21ec083e90221c10265a0e2f441c8f0cb11e48c9b12b46c3ac979663049b90d0933022cc9b9ae26e55841c7d28c15c87883a5e5286b90d39c41cc72dcd9))
(br 116
(br 108
(k 7 27 0xaf17a1a63b86908217c3c8514b726c4489513e21434c9d07d17a1a48e8e22825485e94a10723e2bc5291d2dc9495313e4dcf30d720e4748f9461465091b156256216a288711e16e938a51425349e885a6a2a4a489ba820f35051d0af47c8a8a30d72ac8d99611b2f44e9621293cc3495321a5148e90b1522c469a2609b2f458a061262145291312a21c1dd0f1e623c5785bac21e4509660864888383f8b734cc7)
(k 9 26 0xd303ac7734cb71de16e798798eb2c224447cb92bc34ca30d32ac2acc90a319234c8105c9b650447cb71566393a26c1ae5c86996623e514c70a2204568791361121c4c94a42bc604b094121635c8191310347c648579561d6308c7236322514518772d240ca693d1521a4ac92b2928793a144cb0af2f432ca113717216e3e8812262ac568ef16631cde9592da1a4288911362848e8a91928a82dcaf1a62bc6b96e114469590d218c6493a4748d8c7172102568910c926c548508c91024a48e9912ac544bd0db0cb2dc5490314a2ac758bd1363bd4112915a1c44091216e31c408ab23a144649451ae36c488a513a5045eac216e07d25c4e8a332c5c81c49d34c28c9b122196548ad0b7196558559de858fe0a88fe698cb0ab20e47cd712f2cc2ae3aca98a525c4297a23a5188389e23e6d83ad1531c4f4948b312947d1b1150d342c4551b1662ac5e84f1522948f0eb12f41d130b70b73acf3069a2a3246b95e0b731cef15111f4f49195934216e4ed6100c47d2f63bc9e8651a66445685cac2c08b31e62bc292a2aa2302aca52142528598c71a6488a8a1a22a8e86943c23e42d411222cca89132fa2ac8a85c9922848686b88f21a44c6490f5848da064982e4598ca244a492908716623e4b8af13e54c514b7252504d30d21460692d243cb934c5b8710ce3024685f27410335c309472da49c8f89334c57aa20631a47f1d628447821e1947734c4d86996e2344795a2541dc599072462a48991b11e12e758692f44dc34c4d8eb5143f8a32da28a4891b21a36821c308711d65044f8ad2e48985f142254478b33cc34c518f31d62544888f11a2bcab11d224b1))
(br 108
(br 168
(k 8 20 0x24638c4fcd309b40c35ce713725e75850ceb3243dc40d1f1a6b584dce35848785190b44c34c9b8b71462bc4e8a299238c558a2ac25049485ea3a7984ecaf1a639ca48f713e35c9b9034e442d0d0d708516ca58e327628c7b8c912227243ceb1ce44d07127216166878a313d1569191f21a4a41ae86a3a2463cc9491f0b644c73993286204b7a8a15e35c7f0b316e2844d85111e4998226e5791d1c4859411262047189d28a1d6167515270d7604878af27225238d1d04f26cb711d21414444ab21e6b683a8b3294324a31453045583a838a3a0ea2f9450925083891f20e4746b88512e42c2cc4a49f13638c438772dc1d4a11132ac47cc1104cb)
(br 160
(k 8 21 0x12718e5e458883982838f32160a4479961ae49cb311b4f4bd885a0620eb393515945423683a8622a40c859c620e978838cb13e564738af18e37a97a9236a2165b9ad27638c35ceb1e631c738af4ac2dc598a31c62f45e4af14a8f81ae8dac2605290b707f27e2cc5292935cb48913b22c4102bc87713e39cc72b20a45e87d1821051d08da3a2c246d4537a21c5152925e16e58ca50f338c4fd0706ba369c9591392bc46ceb03ea8a47c409592d69388faae25646d4312b252c68549274f591)
(k 9 31 0x429429e94b13a51c9d85126e59caa9692ea20ec089aa5650c4787d0a14545e8d321a644af18e3dc83889a6e2a441cb728624e478a28ca0653051b09f38c44cb7a560a15651503e8452dc7105ba366b84ec55a260d28d9157442bc8990313e3ac328d72f22250d0b71445e45b9620952845293b2863ac818f31c6076658710ca7444490d22a1a4548c208396e5eca10ca2a49ab02166698448474931c4a389f16e4d48a9a105249c5287d2f53902097a474308191ce2ac2acc72b21566587d5241271a14ad3913e55cc18c12da4549e94326a508bea9242c51460ba228a2e89cad21e42887123a6483f859b0228c4b82913a2343c8850be324ac84f90b2364bc3f8756846a5d907123c5154909b18435d1d18e32c5287d4a41294dc8a90f23e44c8391b29a2958127a764564c13a21428e8559121ae47c898a50725b4a69a917a4bc8e8895a48109e98923a5e90d26a28a648c891d5a4524a290d6844bc8f093b226085e9621c49105196e272599130b738c4986b9852ea634ae92760c638d30528898fa1fc51a521dc6385b90f23649a56142a1816694b02224938a14d434c57a0e2164ad591a94341f4858c730634c478e321a5649390205996e46c9799641c9388118e8a842cb720627c44cc71c63ac44c75a6e23c1dcd71394348a95634aa688d91525234d4909ba3626e9494315e44c4084f94310402935135564a497a25e26a7992209c8ae234a18810ca01442d852ca41caa887b1a1968a88a98e26a489755649791b29a23c6b90d3044d4ac8a4a2ab688d90d1265bc4d59b2ee50c8594d31259442d2b51561)))
(br 140
(br 123
(k 9 26 0x2361ae5586915218e56848936136a18a195e27a1d4b311b2165186b8eb11419285aae4744d52f0488bd136c088725242c9792723a3acf3051503595a11964e45245252f12f4d4274cd31a4fc4dd590429922b4d884913a3345e88a5142bd392e4488972ba41c8d9492a62bc2d97707759429903136324798c215a2525c855992294324b30c93cc514bd42c4e4c69294756118116120e14a65a165cc0fe4797a2ce8e8869de17a5983895e47cb70c919a2de5583095e2728e8658a20c4408bd22455c488bd39c32c6b88723e40c6d85b97a3ac3e8408a223a578e70ab5141fc4115a1c42bc8f0bd2440ee4988f3343350d0c92cc2dca293724e2ac758410ea184488caa88ab4352f1de5c95310e21a9c93f24e18e83830af22365b89395e1532ac5b8db272959670cd50c18e49a3e25e11c4a8752cc50c9c875a5e738ab8598a535d0b0b72a43350311b10b2dc24897aa240c545392f424cf310b1562ea9591f07f35c9a85494628a8185285793a598bf97a65a8207f26c478e723e40c2acdb1de21c6389715e13708a478ea15e658bd0cd2a45181d49128a5982cd9d194474669121362a4598af10423e3a81d54b2cc478ac95e54c3cd1d21626c448971de31c0ea5989715659c8592b12b47ce70b321c42c7f2e428c5c90b35cc1)
(k 9 26 0x31cb291b031c7d4a43095915e33439ca51724e86923a4bc1e627e8da524bcba9511de41d410cb40c39c658a8a7a31c6487919a9382ccd719a3242cd5b0f22e43e8821661e6698d72444bc4bd1b2ca4dc6b8c695d2b29394121a2ba9f93523ab08668a29ce35cc10f325e1223bc978e72742dd1b11b51c2e50715149c49c308c11b646d611d40af3bc8e8691261266b93f0bda4e73857996172c89452369490722423c49cf31724344fcc71ae1968d8798579964e82d84e9968186d92202f87f5051b28c23a819120971fc9f91b30425ce70b72964fc3cd1b2ae2446386b8c70cc3cccb1ce4bc930f31ce59a3e4e4334648b70b099a5b46117a04534c778b717a5c8af23c608490ca50c4a88510e3cc518ad19247c5eaa22a2598810209a61b43c8850a22a4738b317a3e8558d217246ca187d1363ac478cd2446382dc5790334c504cb0cb544898e70d20e2544818eb33416e5c8c22441dc4f95618e408659924e83cc5b87986627cd3059324bc87599a19a658488f31a42acef0cb1e66082e4d347c585031fc44c2c2115070be40c1f4ef0a32ac599723246587799a0c2578504cd39c32c638229e6608778c71ce47c5794324431c798d249a2a0cb2ac6b8428611ae5c8ad17a1ae6986099a1563cc4f8cb13f47c23ce716640c47c9788f10e6b93a1a62cc6684e9ae166658bd2063cc6d8911828d88389b0ee34c09e8d9ae36c3254927e23c348598a347c23c6b9ce12e6586091f40c750ab20e2dc518e714b35c5e9de0e70c14fc238c92960fc9705ca0e698db10728c8a889a5e16658cef0d323c4d8698e71074bc918b31de758a1a060975143050335c930d70d7172698cb2a2304548659074744fccd0cb44c6486595626c9b8f31073ac5186b8931e6474758a31522ac648cd172818558b71968a87591b4bc2acef1fd0b))
(br 148
(br 96
(k 8 27 0xf7216d88b327635c218e704d92614849a563628e9a12a20440a411d24c1d2144087f1de235610a18b33dc41014c696a440820ab250ccb0791650f75847787f13e5cc65936104bc86a2861ee59869454564544b319442d1f0bd09342cac91e1560febc859b422348e8d728610e8f8412824ac32a8a14b08e6149b92b2cc5587f1362bcec95123a0f25e8412c45ec4987f2ca126ac92b02244cb08352a24747503f8ef16e35c4693615e21a4dc4391e0746d14613665842cb71963c8410d22c43a99a1272bc1361fcaf36c1fc478410d22accb0cd4342bc739ae08d2bc93a3e0d25e86ba8a13624c7396219a778a1a3a4483a8b313e3bc1a84107644c204684779123284989723649c4f90b22608e448a61ce6b85188921c126348c72b63bc4f90b16e21a2b88108628c9b0428be26ccd06723c17c4d88f1fcb9)
(br 88
(k 7 25 0x9339c3889b2243c87511a5149f93726a47ce321e27c758d713542c9191b08d0f238c3296e1c611a5b91e1262dcad0cd0e71d4ab0bd09325cb3077a5e28e8991d1364fc9192728a42c5b8758ef35c35d810e31268d86ba1e698136918930fe1365b91f0f22e44e8ad0ef34ccd0962ccf3)
(br 100
(k 8 29 0x19d26e4acd498542c5789f14644c42c4f9962cc9eb022ae289d1292224b29432362a4cb16e3024789b27e49c638a315e4ac5e8668522cc544712922a2308aaa861565285197228a8db6254c42d2f23a104ec90b26e554b18db55c598f313a44c8e895a962145795f24e31c65caf91d5a4978899af15d43c8eaa25244bcaa9de3028d90d15114b4bc9384150c1c416e3892e334428f208e4bc38cf32aa3ac6d91b08f15ea18c6a3a11e658c2b08778a887119a28c9a88f28657cbbac24fc9b89f1e62a46587f16e25e8d8db0db49c46cf707143420a722a244d15)
(k 9 34 0xcd22a4acb72ce194594ad1a60454b92bc4f8db28a2b42b47f3cc528bd0e315a50c958ab11f3cc478d32dc38cc750416ea18db1a649c9b90f2263cc478c75843bc1d43f86d334c889598e2bc5ead22161944b89d1a621cd70b71b611e578d709b34c4f8690da172438ab08115e584368e30ce7988d0843c831c6d96e3e8799121412dc3104b8d323e49c91a8639c758c713e16e6d8630be0ca4791301a9724d82bcb93cc3c8e211e35c5cc6685e9ae55c7993f24e1f5412762143025b8c724e35d1f18d2d2a187190f58434d1305c9a61f4a18cd2163cc31cb71ae4d86b9568d85e9371ee1f48781d98e39c39cd70be1524d88d8e322627c7785ca2a43c448e70c728635c8f8639ee44c8d99121e22557204334f30f25188d852d1313e1a4a28e2294558411b64fc798b726e17a9386d91b26a574ab8f31ce24ca28ab3dc9e8a991b1b62bc898f316e39d2b21a2c2604739ae3353908a9d638c4f88aa165945587d05b97a1f4b28d711d6115e3cc738f724e514d494927a1569b8554ef23a4dc584e313e39c798ab24e514ae93d3129c90d0d747c34c59cc71568981f4c71a635c448451e62ac1c84110a1897203eac25c99a11b2e444c9ea7247cd2893a8ac88778a317c1725254113e1525847123d2f0b910e0ce2a44b8bd11a1b43c84b87913e28c9d1c4568f32cc08db024e4d713d23c1897217c898519021ae46c859ee038b0219c3098e194e311b2242823e99a0a32e4479e619a0c2638d32b4302504b92cc5109f0938fa3ac4d89ca6e4bcb38a312639c0fe3892f1467ba8215e49c759372ba478a095619a604ad0af1ee5987b87f1373ac5911f44cec8aba9265951))))
(br 84
(k 7 29 0x2eabc88525e2bc9e90d23e4546689e9794e42091d08591f1742c86510a27228cac841322194f721e21675b52324c10b2979272608a0a7a1a4ac915322195690c11e43e8ac91d19a408b28690f21f486865102684bc8b16c4699d91c6274308711226044f549)
(br 100
(k 8 30 0x25e7b9152263bd3911323a3895d2aa23a4893f29a22a9a90f11d48c2dd1b0eb49c46c8aa862c28589ca562a2d489c87b93713e27241d4923644c859654558117915e4e88e8bc94346c9194716e54493871226a2857a1a12f226274859155449a8b909129a918a4a365542757924e614a1a7a1421b12e50b0af18e41c9c8792f64d8959de25e6049192211b22a9796e25e2dc9f12f5442252768420ea492b09ca564ec8993d684b0927055aa28e9652161e44549113aac85b89792225ea8ad230242c5991d15e5451f15922a54c4f8a8a3a60881)
(k 9 30 0x4997a28cac94726e50cd0830a36164bc98114a1623a8718bd1462cc9798e23c3e828cbd3425088e91208d98e284e313e2ac5eac21ee6d8a38f735c2c4ab8f71565642881d1b62845699a1ee958979474d42840f414623c97ac26843e8e25e88904bca18ef25631d613423895e17a9a834c611d434c650a111e50cd29e617a26c9f0779a641c7b91b26e23c598b734a1123296216e5683883e9e631c8d94913e15e5099a11d614da877ad24fc479372b22d2584e68b113e3cc9d92f36a5e57511b6044bd5550455a2a0a31d50d1571ee938b09a127a6049582365b88dabe638cd24e2f4449ee454851a90b720eac94328e18e5151f19a23e9f885a6a24c9d88fa5e2b29588f951634564b09514745450d13d08fb0a4ed7946c564638ef26e47c8d89519a0a48ea2a16e1d6838d71de49c216429662364789b0f71dc1d528c778ea40c85a2a09115c408ca0d71d442c8f094244518d73346d824c5b89124e3bc3b865214870750532dc7f28a5c850cafa36434bd8e71594dc20679a3a22a9788d9621073cc9baa21964bd350b92562cc819de2364bd3d0f723657c738ef6441fc5886928626c8e8e719623c474c728a4f48d8db3228985fccb1b635c5b89f1ce40c5797b2ae31d274e423e798a310b1e68d86da062869785150b32c12a8594539c2089d89ea3ebc84998e6441d5611d61ceac8891de43c89ad26089d))))))))
(br 181
(br 119
(br 100
(k 8 28 0x47471a529d8204b73ac8588ea3e1025e85ca920c42f441085144388a90e32442a248d2f2cc2aca11293042e4f30499d6748a8875a3a1c42090d1e6564958c14e43accd0919d64e4668b326c292b091909c9c6204608cd13aa8a0602ea967593526e4ac9c8c12c647c9fa2225e47c9c93d2528982325587f3ad2710b1d68784dd391d226c939230f71fc5b87595613a798898eb2443aca112930424c3593b27226d110912cc818798b347caf1391d658474929071a72898a59294448f90f04da528589c8949028e89c98249cc7)
(br 96
(k 7 21 0x1a90d4922a08952c4505152721e6668559ee282352889d66543ac4dad22266449e91222ab08798891d644c91ab223c8990710248c8792f27635c638ea2dc48cf71d6334449691ce5c88fa160f72ac918a312a15639c8892f10e48cb31362b2858578fe5e48691f0a335c564b70ab3ac9d8cd46413648c7995e28e5e86a4b117a465110b347c44c799411522ad3b0ab31c224a30f33345b83a8f710e1944491f1663ccb90bd42d29)
(br 116
(k 7 24 0x2c51522649c9a88f2b24648894110254408e43a522962dc4a4eb24e40cd70d30a32c4ab0b11fc28e35c9d12644c9d90f29649ca093d31c4a45b94a0af5ec24ca310231c5b8f31665e88789497a4d48391916631cae91324e40d910af0899266b9230b652c9f9270a32dd1f05b9264545d08190f0fe23cd72462dc548f313616cac891146858428acaa24485883c96e284548f31122cd0d)
(k 9 41 0x17a8e843c28d3918e1fcd714722648c9e9272bc59a721629790b12f25c5684796e1d66397a1d44e88590a1121897218e2f45690210a3e9952da09b16e2d2498790c21c63491f342948c72062044299a21a52826ceb24644c938b315a204bc95208ea7a28e898899661f46688f24e31c42a7250cce85892327a31c4ea7643c2825ea062465488114a6989caa20fa2262f49a9372465e43e858a3a1725b82e4b1335390d720428ca518e47ca8b022760662e651d3929610a818b30f716c248b726e42c9f885849a721dceb2761669397a43d610329722865eab217a10e27428c978770fa25c4291f21e5e8cd28e27256972166c08c0a1631c185612a25642b4a952424e35d8f0a95e42e4ad34a0feb193713955c4e8b3149504819592a22dcab0bd39c286578e72c652c4b8b726a4fca484accd17a8e88f21a4dc61d2323e49c598a92b21272c48fa82162ce82c4b91c61f4ac8a910a8784991d24e408669135444a9030af1623f8aba1624e559e641c48842c899ae2766987f15728c7385c9273cc4ed030d33ac2967995e22a4f4a8a7227e2a29c94b2c255c34d3b15112221caf22a1845489d2163ccac8971d67182f4d3112434918f71ce4ec858eb2a28383dcb724639c839272261fc44caf20634c7189133463c4b8a334a5e4b189c9ee2bc4895116638c5489d2ad190ab83097a6390d24e334798ab1625089192727a3dca0a9a0e30d344d29282252a191920e1c69588126e1d4978294eb27263897a7e226518a59392b42a25ea0621e5086393a35c28d1f12949c44cf30949d638c6386b2c61d44e9812da565150650209295ec1887909228c4988f09148cbd13a588598a08d3454a887d1c65588fa1a39d11))))
(br 87
(br 148
(k 9 29 0x24e24eb084bcd9544388b90bdac2448a88639b68a88a9921ae54c978c722a60849cd322a588979511392ac919c61ae5449a95f24c36d1f44c196888939621eca495111147c2c4e926e2a4608c9095aa6304a88aa92b44c9394b0a3a269b854a3e1969d8889c66da1e15238c8c93d2b24e4559511b65b843c548ab2968989b27250c47ccb113113584a993b2ae2acb9859a3e545272922469f8b71614f432d1916223e718d325679a3e2acc394b146294af9812d258ca895717a304668d32a663cb394918e35c9b92f2564e49fa8228e4dc979152a24ec4dca3a1e226c28638b732c54c8f0d35241f4979c650c5993f113464799d624e2c428cb91153ac2e50f0f3364ab959066a32a888c94314649c918412b22b4bd03589b0fa5e88f1962c4ac96e1ae2462accd1e63689d9271b2194388bd1d62cc569592a44dc4ad1922a48c8f9920b94e46c98e2fa614b09672722b28a93d1ae4743ad2f08d4ec1b46ca4e256878b2a3e1d656551304f7)
(br 108
(k 8 24 0x7d2267b8a12465445591132c12f49c8aac648d0727e2264448f90727e3acd703199626d0f0c924c3028390f11144c529a615623e5b9521272ac9508d16e6086b96218273848c9b2f439c438ab21e47c838d30d62755302b97a3246591f0f624c6996620e34c4387f136226498c90d72ac48c659ee1ae5191f0d72cc26ce731c44c1f52b28647c1dcb327e54c5e9e6918912a252c4b9470d644c0e25ba0e17a5289306926c2f4f711208a5088e9e625e44479a1e2462dd1f0f325447cb309b1152dc9a98e17a5881fc88996559c6063a4e83893a261ce44ca9a7a25e6b94d060b0a54c5495f2862dc639150c739ca58eb3024fd391274dc31ce31ee11141d0f23e5248f)
(br 116
(k 7 18 0x2a21463cd1f11524e8388f98e4dd5131d352b252c528499e66048c9071ae2f46994d44c45489a221e644d1d0b712b444528bd2b22e44554923a22a448a1a9a35d0f0524d328226cb917a2acb11a716232c498a8a323cc8193f2b2534a0889141474eb)
(k 9 40 0x1424f49595348c4697b2aa2f49a889564978cd27651c6591d11523a644449435244ac9327e2c43acd71a636c304e70979a64dc4d8c7192284e09912ae89844c6099127e31c64a72475691221134bc44d2b29a2446594b1824746b89c9e64ec9fac20d34bc7b8db1e6534489351ce334608cb11a56455a06156325511371434550f08a9d683863a3e06da6e1e6838eb2724ac5888f25e608d3206a089584bcd344c79869a46504e309e98247c588892ae1ee7992322641c509511a6634878c949c25e4893a22a5048399116220e9e91328e5a48f90f302274718610e2244a495228224e4bc9e865a821d69a9810c94dc95a2a13a4889ea7e16e6093920619640d1f055a4e40c5996126e3049c8bd0c63ac499ae2262768f9b6066a2650c59865544608491ae2e4334ab39c634ab8a9810a06558a30cb324918648cb3ac36c7d0db192488479661960f66d8ca06679850ccd39c274659271925b84e8ab2ce62cbe9531a42dcbc8eb1e60c4a98950fa2443891f1663051d08f2f43cc1d4559225245e8a315a33e9c8eb0ab48c3490725e2dc2f4e72ae5c9ee0e244c2f46b0a93341963dc612ac4d56905119a518504bd2e44e428d2f1362ac838970d23cc4e9261e624cb307b939334db065a765b8838b734c48c63cb73ac16623c4d91d2f440cf71b6274328971d62ac9f92271a3224e1152747994743c6393725e2ac4d45595328634d070cd2aa738bd1154fc23e65aa24e42acb114740c49c8195144c1368a8cb3ac52455c35a7658ca392f14a4e4598d317a26c26d13162246758659562262ad0338c2869388aa564ec9bab20e32c631ccd2724bc8989b2062567389da0e2267583052b564930ab11f4dc639ae13938c32ceb46511))))
(br 71
(k 9 25 0x4d8879614a49b15638c548cb1a656494a9228aa88b10a1a52a090310730441cd916d16288838ccd26e8a830465a6e634b487f2ae38c6987ba461262a45c91b182979112068c84bca51453dc6684d9e641c4a50f08ca8a4547190d1624a51b1422366c96e1721822365b8b13346c8d32064453904dccd12e8c8b12164448390f1b2236979ce18e2526d8e725e2dc58ccb15624631c558a19b649842c6325c0c697891a0e252879a623636d3910b40cd70b747c34c6b8c71822526c8e311b4645986c9564e48f9031623cc4642451b23e7386599225e31c6c91b29a8388d8e325247c83a228988a842d2f252b085b8ab2844895128222642d0d11250c15689982156888499154e43345b96211b12f50cb736435c42d570694fc8890346443c639c61922325995324619a588c11412366c89194229232ca190f2367182a52f19646c6385b21e499ee0b33dc8889ba2a364a590f28642ce712f2a25545454127e604ac95721e44ca6863a8a46c86a0e75835c1b2a99073ac738588e722a365131073cc364c92ac858c717a1561727383a98e4543acf70e717a324608e927e4647b8d75fc8785e96e1922dcf31524d86ca861568189d23e0f73cc9c8e90ea4348c86d23e31c548c110b39c324eb13a44c919030c7444b3066a2640c6c8f315250c4393f21e1e65b90b23e2f46b0e70710a5184b71021e44d8c72222245086c9561ee54840c759131ce47c38a32668508349ce43481866956609960fa2949190f0ea454948610d23344d8912262ac32d192224e44488c9662b420e2f47994722a1a448a8250cb292315626c9491921e334899392a45c90334d27)
(br 63
(br 91
(k 8 25 0x4286b13a4743e8798ee39c638d92a20fa258c116215923a39d39087364798db2a25085c8d30d32f41d87198e2c63b8499ce3cc6d8e2172324608d310438c608c7254184ad0d30e71ac8399a15138c7b89b9e631ccf85b21e46c6da3e0508fa3a464943474918948c92aa4f48a8e958c185190d90fa28438cc91d2439960d90c22845697a1c6638cd29428a6c90f1ce0c4cb0e23e831a322545690b10d2845286d97a23a6491b0c92ac254c10f72e46392316293838d392822ce838a0a162863251516167448d550cb22a6a4ca91d10254487935246604ac9b212323a2f4e312628c5c94211d3650d0c931c588c10e30e34dd290c90d32866c8bd12642c589d236ceb0eb2462563a4949a63344a4b117239c608a327213a8c895a3e2526d855c6091f19a50c8c8db4ac8d92742cd7)
(k 9 28 0x149b36cf713636c759965bc9192f1a644c2b4910fa0a926cbd2223a41b27b9112842a4a50db28c1dc2acdb14257cb792f1d244c699032e41046985308e588444bd2364346c85498241c488b114a2e469a1e10726c518d91961ee9b8899523cc9489d1072b43a4b121c1526d8334f32c65587d12240c40cb922655c284bd2461ee4390f10744432ce90bd294304d91629386584e4a08eb1022b5152226693d28640c6d8bd0ab5141568aaa646c8684d97222a3347b93a1968585c89b08a2a48d8911d6224b11b27384390713739c819532361dc488a51728f85e8949461624b8448bd2945084b8b916274891a221461d8519ce0a346c878e925208ca88f709614c918b126e4fc9390b17a14666a3e2ba4e4b79271ce1444685d082244428891022943e89721a40c509b21ce6582525c97a5449c8491962848891f1ce334ad0cd1ce42c8394527e48c2b8d30912f4a885c8d3294888d91292c434c9b12a2c2508cb04b97a2447391113632c1d8a12722c4ad24c172a0881122544428d91b63349d35c50c6589127e36c464a08a93346c86ca3e252878a12222b426c4b8ad1564fcd338c0a11d63025c9ee3a4ab21e254658938fa1464384ba221468f8c107d2442845c8db14642ca18a523e668a9136648718758978eb12e7189f9b643438d3724e1c68f8499ae24622a49a0e5c85c8972b465856894936455110c927221cf70c920e5646691f24e21c6994104d9925149595d19a5bc4b88728247c979c644c324a51ae53465a1639c36c4e49e9791d65846490b284c10d70fa38c698cb3642e436ce927446c919392524bc9a92726e34c31869a261d256850ade1d22c87b9961423247d2acc7))
(br 135
(k 9 24 0x31c528e30c7444549270c74dc3d871a1a5441466b8b91927b8608b1364a18519d22228181dcf716c2f4589d61621265e863946698a1a0e3cc44431d290a335c758639b25448186d9d22a49386da0e1ac7985c8e920e294548d92a26990e0f34a4a189d22a1367491b09b1266592b0cb2567b87498e1ae2e4d309347c0f726c69ab24bc3694723e1844e94526a2c4a8a0e2166d83b8b11ee4d4a32dc4442169593673826cc713a11136d351ee4bc93a8a474759490ae19c818771222850b2861b669812c194932226b8952c434c488a122250c9a91d24e1ac3a89d1c6ac8639960ee5486baa236420e5c8659b63dc548d91d2648948639962564a46c9a6093434eb26e2564749b0d9136a1824ccb25c47435d2928c42cdb2dc35c4a4d3122364649112942c4a49510a3304e703c54435c6585b9365448d8e34a44a8ac8ee5b4684a8a922b4214608f72e44a46098e1ae4884554916e5446d9451625089a91d29a4bc6085b92f2a232c8e94d0ba284609ae41ca18e32261dc48b2216e1ae55444c931b259d2923a50ca28e30c95248395115ab086b8b12de40c468669a6182939432b22845e92327611f35ca519218275a220d32e43ac4d96e1ac6c86923a13a528912a21b6648a9094902544bd0d74442f43b8b72ca244b10a32245844d8a932ce912b39c3f)
(br 31
(k 9 25 0x5ea2622617a48c75a6a63838cd32e444d4322a2342843acd922645465a163341d28595a1d68c86c9821ae938a9049cc73648d86b0eb34c548c119a224718b922a55842ce332450c32c559271d654d19085972598489512764744692713a2acd91c6166638a90eb23a4ec938cd12a2245c8c72326086085298e50848d512e62a4a18c118e3349d8a124e649ee05c92e126518ab1a650c2ac568e93acd70eb4443dd270b938cb10e340c35c5988d115444335030c136435d270a331ce71667b96312e4bc1d660a164ec8887387b90e4452b12316c42c630b72c2224238972568d82cd2b24c4acdb08596626c9591b12e2f4738db4642dd4312b0f728a59943136358584a1a6e58c7b92b12e93839cab40c31cd31190d3182598db1232ac8886da521667387b98e2dc4d84bcf73acd70d71362cc818c73a4284a086b15a27a9c88da325249596327627a979511621264ecf71b60c93dc4d9561928183b92e16e6984d99a50ce34fc08936d1b2ee16ca189709da36334bb9ee11912e6b9512223246c8c71ce5991d0d711b36ca195142c15a7b8b71d2445230b70c931c294d9071444e305d19a294454a31b61ec218d728e42ccb1111ce35d130b323636c71a061b250d2747c9d1124f4508a917235c2acf71d21526c855982152232719920bd1ae49a161b24547b8a91824dc938cd2763241d87b57c2ac6b0c90d942c9b0a948c2946ba3e12e34c8712f1d6222639451b226ccb0e917a294719230d6142438f72f250c49d1f5bc156758889a63644d8f718238c449621962ace70e911f35c6586b13f1a6438c90f639c3b9b611950c24ce916228a7188f8eb1ae6c84989b196af85053f0d6334738db1ae609232dd07)
(k 8 24 0x31c9749c348870f6524e71922e49d8e324628c32c5c8c945428d1b13b10b112739b618e2dc6599a196232474e30c736c9308a92731c5b0d90d91821dc545232564fc8a8a947452ce72861969389491946c0b6939b60e7465490b7334f711d16e1ee4896915a2942dcc90b655c15c5ec870b66588e9461a438ccd0b314a334db06094639c5e8c91d25c9e616649c65a0612732c63a0e10b1265e88d9724ec2c4a319a32c838e71111969388598e09d19c5190328624cdb11b2dcd7)))))))
(br 174
(br 107
(br 108
(k 8 28 0x31c850cb25c3388531c9c8671423b8429121c43c89110e26caf90f0cb09e34c1a63396f4bc1d252a1e0bec289c88524c4d8712cc34c8f0b347c27269a061ee48c9f0cb50c32c5893921a4dc919d61fc838e704889b13e1fc468750f25e44b8932c44288118e32cc110328c282528a11f40412c4c890f1d241c9c8711948894713e24c3f89b11223c444a51291844284792206126c81085a0e4dc8f92b226194748c131cbd069a4e4d4958e721e24e3393d1451045284f1421840fa87b0226e428598792524eca18cb10e8f8868b148c18486a221564353909390f2464a49d26e1268688114223c2146b14a3f89c9820a53ac5593d2c66047391f28cb7)
(k 9 30 0x588194391ee1d45888914660828cb11c43c89d3021b116e11248c5ea36588cb08926e312858e9a36614225392826085984b972978b48b21621628f8e2082334224b925e2749c8ab68413d5051b6043dca50715843e85b865058ad2304b930a0792c5390fa26cc08cb24d2908d9ce1663493928634cc090719631c1d4b709d5142c4c094523427c8da3e2acb68950fa21452af213a18e12669894a821dc738851ee48c0f4db1392ac8197232c6107f05c8a64ac5e8d311258434d811969494d1362ac3c90b13a2f2605452044a49caa21b62c4910699232e54908fa8216e5184e9563bc8992f13650c48c979d616e16ea299623e274cd11f49c6c4b30eb54431c668e7244544c09132f449c8dac22c22f46699123e448498cb1463acc109d0fe8182dc7f11224c4f85298e25c34ceb2063621c4b311b24446c5b8893043ac610d333427cab0cb1822f4b1a5e20ea8a164e44992b252594c091b11e63883ac61564b92328627c8589b23e40c598639960c4204bd0f212625259979304a88608ab28c0c24a4b913a334713dd1908692933447cc109496239c5b96632c4a87d1292f430481093294b0824d292f236cb28a331c2442949323c244698bd18e4649c8ca07721a58956888308cd0db31cc08c12a22248585292e5089485c88193a6d8632a22946984e8eb09e55c5286317a1fc6d96e26c1028f9461a62944389b28e27c8988523640c518c732c0e24e96607d274ab0b92444f4a109344427a5041893721a5c886a9249c27d292363ac5588f2a22844d8819664d4245110932f42448d12a5885b8b487f34c4b82097a16287830ac21a632c8110a13a2dc589562c23c8a1122858348a1224e9))
(br 117
(br 123
(k 8 35 0x182428b2a3619c5e8e31663424e4c728a5e431c611de0a1685231394342f455912166c685e8e2204305610c12c40b146d3928c48c8da9232c41c939432563bcac93f102648971412a450458a166044e860923082a889191b26e9a90f09ba1a21a7985b8c14ac434b111e216938e308f48c32d491374bc4bd1b4a40b33050b30227ca48a11624e45845b8b143c2dc94a1a21a518e70bd38c38d2310d10b324ab1431c652494a826c8a19292b62c295a2a16e10a558959260c4bc85ca722cac884f89b39c2156128a6044e8c92922545285b8c91842955112e2a4304a30cd38c304b30af95119a5b8c1146658a88fa23654c5990725e48c9c97931c36ca98f31525dc91865a5e25ece90b272216a887b13e3885595313e4bca18f316632c690b72c22ac4d88f22a5e4718a518e2544487d13a18e3084eb2216e1884915214a6595120519)
(br 119
(k 8 22 0x4452922a2dc8390b3225844450d0ab3a4c711127c1883e87f14242c9194617a5c88912b11e4dca189316618d4bc9587f1268c8e91114fc2dc4fa522241f4a111143c939920c738c5e9a9113584349192a29c88a91921a2ac85897a523a5410c90a12e4cd1292a44a4244bd2c42c29c9110972cc8c88f1264542acc70879c65294d2861728389491527e49ce90bd13a544891291561fc449550ee23c4e87d1d24649f19a6985991116e214508770fe31cc1)
(k 9 33 0xa282f91b4ec3f89b0e326a9b8fe59cb98772f62828a8ab2964eca889b16636493aee136c18db11513660c9b94b2767984dcc0aca6448ca1626e46c335191266448f13723622a3cd2b24eab86c93b0b31726092b434196718a32ae24cc193b16623c3f04fce316228c65a6e2724448ca5e26c49a461371152360d6939234ac7f27e2c44d8e351c1b2cb8b122aaf8514b39430ca2e447a4e16121a938d91021dca39352743653f12342c588a19c64f83a4db0ab32434cb722223c252869662569c88893e1294644bce91264e4cb0a4a2a508558b910b2cc3b94a03e8fe9493f2165e85045912f2843d94910e17c4e8971220fa8c9111962264f90d16625e479c60ea11e9498263813a74879a6e4ac4d99617a7187f0b32e46d8c09521b2868cd0e32c423c899a603b8a319a56511142204a697f4ac3a91b11e25250c6c8f32ca9b9912465144f894a1a1b25889593524c21a50ccb51c364ad91126c286b0a165ba1e10a165464af8cd13e2a50b25e544a38a1052a5e88865a262f48690f2561a62e45083fa564d44d50f1352f4544a091932c2325046327c2dd550a144c4bc8f2362c2448a94544649d89f0c92ac8d8a94e4454a09111a61ac668cb07f2f45288a95244cc890d1124e52704f97a0fe0fa6593f1362caa295912b57c4f8a093723cc08a12dc2f2a895926e4ac5e94929a87843a26434d91650a3364c141c0826085b9110b733432ca906912660a52182488608cd25ea885b8c151c3b88c8c72228a860912222508a507f10d23c448872c42c4bd10b0b3444a388111a50c5e86096e5244f88921a6c84650b22a8382cd1921a2c43e8a517a2844889d2e4e7)))
(br 137
(k 8 26 0x2320f236d6119a27487834cc09de9486995225cac827cdb2442325e90f2944e4ac93526e2043385f10e1fc868db3cc6051f0b11b6748c09961de47c4294225246469aa20b92b248ca59151624fc9f1463bc28d193043bc748c119655849c878913bc8c8e921627a8f9371b632cb30e328e24e948c127e2ac4e96513f47c8d8db19a32d110d321e2c4558971666c8a28598b913a24c8a91b4a4549910fa26c52861145236c0891127444508778934e44550321e22224c3289d17a244b103289b2cc529b273aca1fcad85729a4d4a391f0ea4349192f1461b6c889494a42c6584a8753046c8a10e744439c9f12913e2548687d1612948a8739b21b27486c942444ab0ab1a63bd3909aa7236c8c9c6097ac29490b1462343c8650ee1a43e89108d9728a9913424f48f89e9422726088f9d22c2444d92f4c7)
(br 147
(k 9 26 0xf310b41c9591b17b256434b991922256c8d8c6244a98a92061fc1ee3f9292762c44fd1b21640c3dcd90c73243dc7991e18e91885a5e5589b90721c41d0f12b0a52e4838c725c43c60a8618231c858f60b12ac649de47c26c2f8a112e7b93928209b3cc9e90d3648a86ca3e6087d0792942d8564d924448c4893512a58879a1e1d4244b90609ee2948789f1366487395211f364c705892231c528c93bc31c9d2cc3cc1dd192223a4b987b19218c4f8798fe12e1fc8891513e558b198216e204328c914a2247388f12e2f4870e71433dc648a50f22dc9b2361ee1fc544bd40c41d230529e64ac2997328640c3d8c922a2247389f0fe0ea4da1e2962169198e11922210c9790b2a25b8a52be47c2950f0f33a4a183cca525c48cc70ab27c818c92743dc738870b63cc648e911e43c39d1114210c8d90306b25c3dcc113e5984d90b0cd39c838948d93cc9190f2a4cb119222514a089b9534a44ad4721a2c2c18a092b1d2584299574f416e39c7f50c41c2982996e31d1f1530cb21e8a88f929274748c917a7988fa061821d46489d2cc9c819a60a324a4a691b166434124650ea0feb08514c12e4504668b916c4e8668c219a38817a3fa32c68b09920fe0fe60a7227e214a1143544f736c1651966ca0e1b28f89e8ea1a43649106596e748599364a42dca91122ac5888f93e0a947ccd09d9d25c854a7204341c48a3216e17231c971362244393915695881855a2231c8c9393bcd3)
(br 102
(k 8 29 0x17346c5193a40c28cb92eea08c124626c184c9342594449791025349789b85499222446d190465593dc8f9823bc86a5218d464918810755656d0c952455c97865a824fc818c925243ca4ac212f2865251923e4a5511422ca46c8c9292a29c84696223e43c58a229b8cb2564fc698f31414bc738ef11938c519070c6a32868792b248c508919194e42e4910c947c4091111f2c44450f0b72a42228c847a3634c9190f1394dc5ecf31371028fa520f731a8c90316227448aa218d1565349a92b2223f94527228c16e51a3640c488ef3056307788f96e5c90711a34c3888fa22222658a50c12844348d9851261e53912942c1963e952172588588c12253b)
(k 9 35 0x5e87b96120e57c9199609d42c5598e624a986925e2c26c8e73420ab38c4984d50734c739372060c4a692f31a55423ec89b258486818cb73a431c3950431c48cd908132cd088921e4a4a1ab20fa2828c8e91525989e9294e42466446d90731c3097b286434798a921e39c7492221a2aa9481368da52294aba8a40cd098d1452f45995527aa09632ea3cc094a329a525810b2a82c88878ea123604bc94d292684c89990920c48690f2720e4851122925e49eac2038c698494654510a58ca490d1ce4bc5189f1b6a09232064e840cd3244126a287f1454f4bd8ab13e13a799032c65847790d3a41674648111e3bc5997929250c748479228a9720244c746cb90f741ca18f305652923e4658123658cb725e42c5849f09116e172b0956216585a11de2a42e4b319664848da102542cda131c9b8e72c24353928642c4f93f11a40d451de43c8a8971d228c48ccb0c710aa491f2840b31d48a95b27a64477a325549a9792d212639d2918e534b088ca0e0ea2147790320e39d3925e4344651f236608699625448885090709c9661666998e19265832c572dc3bc5b956192544aca1630a1ee4a5610b21c4819391de434d493d236a081c440a525e4ac9391de2cc4a90f19254889097a223b87785e96e46c519d22167384a4718b320ec08d325e27427d3913d0f74bc9c90713e4348aa8252434c649de50c46c6d8d320e5049c8e3584b90b918e21c8785c9a64446903b9a63bcb105048d8ea27a8a8652dc52d350f6224779821923046d87d2a241c738e322a524918d922248a763022828f92b246284a489b0fe38c7b847c5e94a8c8750e956448c9d9453044fc9da2a2c41d24ac4d961514508b1192304bc90d21e454a495936448d511514456d))))))
(br 188
(br 96
(br 102
(k 8 21 0x24ea1a2a22a798a31de2a27584dd1540c1d51309f4ec514938eb1e64ec9aa8e24c8784548f0f757d1b02dd3723d1f0a316e46c9c8751366b83a96206d2c41d03fa4e454ac9421e647ca38f71d6554b483d28a0744d9592e41469c8cb1b64548f9122b226c9a88924e8588f27224ca29ee46c9d847a261b68a889a3e1365884786a2143a89c8899ce3dc2b88d0c62048d8eb1ae448448e723e5188f9de0ab26d0b0d71de2241e81d1365c8a189b9b61365b8f708947c224e709b1ac559e60752247386b16f2ac478a932d29)
(k 9 25 0x1512aa1b27394d12740c6d8f72161e6195351a515e31c3291110f44d292ea252c68ef08535224cda9652aa5d4c6a820d92cc4f85723624c838358d916e6b84789396e4d8499522a64f50f0db1fc448369422163dc2d91b0322a4ab51423c36889142324a8895232938a921ea290300c90d2467b9194e42247b90d2be1fc479394a4428a08ea3bc48caf2220055148391926a1d4933ac31c4643280296654450a8a4443a86c95e27a8a8c95b41fc2cc919033ac8989c9de44450c9b94128e41ce723e1ee24c4286d0d6438194870ee9d815d3d25c26c18ceb0ea65824e41c75ace4d82cd29434aa8751ce47c24c8711e63a7255449d5722a272af9470ef1e6a19072d2644a6911073a4e6c8d295531a4ecba9690ee41d95087ab245488a6a1b2b68818939e636c75a821e65a4818931b25049da3e578598939ee1fc8388d11e32c2196522a1ee15e3291f11a5948a8d603a9c952093a8241c3f91121c448b211f1ee31ca696926a5b43ab8221aa09b12223641fc9323642cd7049d4522244d3926a654b695529a4f4ac8a6a3e124a11a44ec8f88a8428fe3ad2709323c0e747c7716741c4d86911eb290d2aa514694b2969044a1e8991f27a58c3dd4111308990a8793558422675a861561147ba4e24e434aa91f2de5a416610aa99132469e90d2aa87893a8628db116508947d1b0690859ee1ec938ca35c638ef25c42c44d432b21a4a09552ca46c44d3b45426c188751fc1a5454a44a4328c706a1148190709495e4d477a4623c2cc6da2a2dc45441d231ae4984545f46c1a4188fe0a3a2636d2939c49c594e4b909aa8209b444b296d06d0af35c9da8223e498598620940ca88b5248c195451a4468a0836a229c87586a1392826b8f31ce444b684795e25c518ab1de1fc4e48d1260d4451415441943c9391263acb70444eb2823cda91d435c9c92a064b1))
(br 136
(k 9 30 0x599b22263cca39590fe1b68791b2061967585995618e778499ae21e41c639b2252738d221e47cb11232dc1966c8598599b20d932caf1b6464308d20d932cb70fe23e5084e95a1b209b45439cd91a4364b714235c8f98e938c908c9d61de8991f11f35c1c69ca0e0ad9968389b15651c758ef2322b494a4e1d631ce70e340ca5024c3b1b2252758759c646c2bdc10f610ab989d3241895922a2c241c44c49d0711e36c9d0d91dc498879c61924d97332c2bc38c8199246cab0af10323e24cac94120e778cb0ee528719070cb2ac8d879126508599462527386c9ae2a227cb29370ae838a3454599472462de8f8ef10723c868d712721a9c8869922ac5051b1371924d91925220e5288a9422824988a8839d6718948d939cb708f90f274338a320639c509131ae26c779023e854c0fa759371532ac50a6a26ca093945418cc71376045285891e196948949ce46c81839cb129a41c63a262526b85249ca52868a190f2a24988d937252a3849879a3628224ca493536c578a314a29a7388f07f2e69b8738d320ea8831c7744c127274ad11e44c5191b14a15a8789332c2b52947c2bc49c9d2368c89d83cd1f2bc9c959136464558d32263ac464c914a2c48191b38ccd)
(br 88
(k 8 24 0x4e45b8779d615e1fc4e8b3a0e12e8d92711b40c2bc4b87f47cb934c7b8e716e40c859470ce24cd3077064839573425043087f25c47893246184338b710f252698748fe1661e8891561243a9720b49724ba3a1563ac9195e1e41353a48d9722dccc831032524248791ee234a31230b94a4478a11ce3bc818f724e1140c87f15a1b43489528a46d390af12e5243484793a1e4d90748af1465baa26b81e8b35b449c44ca59812922ac6994508943c9a9271c646c44d470d328646d1f4a42364994929a5045087747446da1072544cd)
(br 80
(k 9 30 0xaf8b72267b91d1b652ca289188e992bd913604818afa7a16e9d9892da42c4f44ed4522a2e55913709c99256c6593727a42cac94541ca3a6a1021ee4dc75a4640c8593522623d511ce181083a3aa89352266495722a3ccac9de19623a23cc93425145ba1e0ef0648a528a9198e0c948d072262249e95119639d3903f2922343a8f32da4f51d2b2d882728e88f324a2a8607786da0e9ca46c883ac2e45b8b314a2bcab88f38c4750328a2346da72b089b88f12323aaf8b32da4d49d863a1e38c32ca289721ea191346c2cc5789b8f31ee3ac8d9131ce13614cc7137474614cc9530f6474a2a0e6c8429723bc8aa4e15116e684819b216e5988f24e2044991b0752e4778e71b644c34a3e1ee41c3651b0b7474a48ab16610c2553d2160c26388e8ea43c49863a262247791f0726b824c971465248988515e24655864a2a21e8d8308a52e432c6c89b1b651c2153d31c5445c84794a8f81c91274832493a722a28a91f33431cad)
(br 64
(k 9 25 0x5ca2616e4d864a0e23c2d28999a172718718d73dc224498ee27c324cb07d27442d450e929416e52a3213b2269494d28a4349a8cb1921e5590b940c2b250dc11274d4879130e228c8d9b21360e72dc7f21e1f432c3f90f1b621e698c910a188879461ae5544793e44c8a8cd5442ac294e9074883a1e58ca695126ab08772324549196e40c739de0d92dc8695326a335910b718e0fe659911ce064b68cd2b454831c4746b96e2544da3223226ea29072aa4f48a9920641d6ac91536427c648c744c31ca51133341fc899720cd4a47b8e3073a529e9152aa54483863a4640ca691e2ae1c68d9233b2192b095b129474639152da514aa9072a25350f08e99241ca88d71a64544dceb206534ef0a914a3dc819511c643c31cb922a334ad08e9b216e3f95f1de2f68791520616e548ad14a0fe5c88788a9de2a45688a93d2e42e442d2341c933a58112927a454295191961526496d10f1528e9430d72b446ccd15164434c528c72063248987497212e7b83cc478b718e5689714a1b4cd112a292715124e294639b28f84d84da3613a6395346c514e924e4344f97218e5583083214a188ef11b3cc2165c93d5a44a434cb712931ceb18138c2dc308b9286634939ee18e2485ca2a66434d5109f40c274558e92060fe40cad32c47c4385b8be0fe528e726a35c1dca30a326c31d6d12a6c82c65b99627c7385d10a1ee2f84f8ca0dc2587b9361fc568871de548718ad1364349b98133541)
(br 172
(k 0 0 0x0)
(br 164
(k 5 20 0xeb20e38c9a9991de2bc65a823dc6c9031414547388e952334879232723025544e86311e64945)
(br 56
(k 9 27 0x5c87d08f0c72e47790f1362526992618e4e82e44e9261f84983235c0e32e49320e2dc8e9271de5285c89e9265683bc7ba522748a8d711934c55d0f0f338caf11b0e347487852a16274938ee16e232578ad1c65143291513a064cb09c84796e3cc4e51d236114b90b91dca28ad1961888a91914b2bc46d1d216554a699a2323cd0312707b0c94e45b8cb08a28c604b313b42c4fa323a460432ce9274062748ae1672dc8792726aa28578b71e643d1d0a526a6b88c8894342741903094a324c082a1941ce4e95aa888c88c8624d466981644348a909ba3649c8e85791d26e3bc47cc706927234d270c7236a2a52252604ea9ae544454cd13923635ca39070c749c818cd21ab289e8e30c40ec8f94524e1948d89d216196738274ad31c294b32c20cd2bc5987f18551c9e93532a1f5430af272698ef04998e8386d93e23e236c0863a160769a90705298e718b39b6272698478c093a6b854a4e19a7786582a1945450d23a5b87145689d32c309e6152b2a321a632c49d3d12742c8693523a24c948eb06b9728d82bd8131ce95040af28ea899610e65aa234c9385b1453a434c4f0e319c18d910cb1fcaa88f2361848a96e26a51d130f211d2c25b9460fa63847431d611f4c911d39cd096d1521a4d9)
(k 9 34 0xef4e44652726e6540a8ad21e4d4ea81908d98e1ac869374a48aa721a69399503243d0f2be4549a92721a1ec4389b15e064f711e26e668a1a160af325030d3274214d712a16e5685c85c98e41c6b90f32a2dc8594d11a434db0b922a16e8791b3022b49b87723a2545587f2067988e8ab15a4e51913924e4549a90b26ea889c92932d6103ccc91c6604af18e20e3dc7797239c6b8579962c24a8591612725688f89a9ee4e4b708ca7242c8f885a526994a22a4f493ada30228e23d612ca47c8787ba72a283ac8e8d716e2acab85ca2a0d9030b946c9a8948a99b610a858f30652dc4786d12a2b4470c75142e855a1a544474890c932c515192da47ce90d22a447422a93854d4530a8f93d21a4e432cf713d31d2911541c8193504995727640c4e97210a6b8cb19a4348fa3618e15a658ef0cd2bc718ad90734c274668ea1964396105599646c850c299635c8aa721c60f65790726a3bc439520f6a182950719a126a2927052b0a58d1b286214b296e00a1a4478ef2a64d4559e68c88d8f30db24e638b70ba4342dd45206474a88cb15274a8214a2e49a8a912933471866a0e34c46cc71413bc41ce913547c5046698118e206749292bc47c8593d1de534505351434e48d96e2328990f0a548d91041c818f31ce9384b12646d411d221c2dcd70d24349d91322a0fe8e82ad451ae3289521e093996a091f1e6604a990d21e44caf0ab4d44485799248cd9)))))))))
(br 96
(k 9 29 0x2ac2bd3d0f735c888692721ae0db6a449d5911d5446a49310b5a53d1964e4590253ac24e148d72dab286b88ea7a088b2a5225659435d0d5141a42c89145435c751b221613f3651d2ca4d4204d727a1a41a51b0b750c4f87b95e4bc1a4ef11e5548882bd1d47c10a1a8810fe0da36c8f0ea1dc9111d23e49c958a951447d0d64447c4347728e4a44d9151de42ca18514b6b525a4ac9a106a958753340f72dc4fd1b23a1fc28cdb26c3a85e9961b66386395e15e558779352863ac978cd28a4dc95ace25e51442c910911d449d1515e3bcb3115554236c693922a3bc4752b0ca9480c91d2364a84a49b1662450d0cd0752449490d23d610136489111ac2cc4d926a883f8916342567ba5251435c48aca156244750eb23c4a425235996252a891133415623aa8859a8a7b87f11e1ee668ee19a6d53903513b2cd1508521628c3d8cb11e0941c84302a2f4948ca10d47495464454858859d600a9e849a3e40c1d42dc8515e5988598e1d66b847c851fc12e31d0b1272cc5188c9d610a8186511b08e49c5993f2aa948050858ea4f94527273873849a1647c35c7f10b2dc24ccd11e27c1284336c23ea596310325e16c7791f2ac978ef27635c869672f6a590a1224b83a8ca1612ca8189723e195b115955c52c570599221a5272721ce478564930542144988f2ae4e47f06309339c49c8f12e1fc9c89b10e35c6d84a2ca50c2c9852da1a4da98d27608f1d47393b52c8e8d723e11e40d5727226c32aea216594868d713636c329274fc4749393b0d247c47a2a0ea49c7591d0a245434a5251459c8f8eb1614a46b99a7b9720650eac88cd2da2449a87b0d2444a386b86923a3344a8931dcb1)
(br 116
(k 8 28 0x2dc47cb2a0e35cb19592b6464bd91113e4ec979a618e8d93a2a251847caf32c5989b11b2ac46c49d1f3cc32d1d1d60db24e3cc28d1f0eb2bc9d21a4745ea5216e4a46b88da5e4f48188f95e444931273bc1a65c8a911f2743293711e35c9a8a309340c7591115625e59818a36434b102945c91d1564d45893b2f654d4534c6d88513e1e65e816e3e9a617c348a510a18ca989f1564dd3f1362cc5191b20609b2dc949d603b9721624990324e36c971030cb514d30b94ec42840c97ace162b497a0572f4310cb1a649d510b119c24caf96614b34cb735c2967593f3bd0b12726e12b35c2dd27286858b08ab26e35d1107730a8f8a315111f444af13f5249e89592f0b72945784093a17ca88b127647c8e95313e1ec9b8a30af26c4aa0e2c21ae8fa061912cd1b12f31cd9)
(br 140
(br 101
(k 8 19 0x579562dcd718b06924ceb10349c514db04e8d22bc2090e28a4781ac412f413a34a222164a440d1f20424c9b0a29ae38c949ad37a2bc9c89b30a5b50d286057a4e4e857cc0887104eb13624c888bd10242d5918d152544308ab15e8e840d57146146578578b60af2748f98e16e46ce314523c2a49e8738f75d5270ad3ac46cb79354bc57c309452762ea97a7212e13a288c711e44493294c73dcaf1ce4bca187b96e3023883fa3e3024dc8f0f70842dc2dc4793a28a558db0da1885783d93a2883091f2b42ea2b4a28c22743909391e1c646d4323e8a88aa7221a2865b92f1561840a8852da4e5510558a916ec692b30294846d1f444cd)
(k 9 31 0xaf10b1ee0851ee4b95649c6d89f16e2bc8f82dd1b28c1d6308925c95105196e244a88ad15616e8593a14a8189398113f236124b915a599110a34e41022dc6b93f20e4bcdebb22b4888889c66c49c8d89391268a96109715e47824cb746c15e8a8e71ae2dc5284507a25c428a31156049c9720b946c2e44da4e4752904da52a281f4488d624c23cd70da0e32bc510511fc12e3287d2e49c85c89b28c8884a5e88588e9452522744f88d8a61b42d8a316623d1f11b1d697877a2a2869c88da7a12f2dc8a94313e47ca396323642c4fd450c240c549c620e515590719de47ca285ba3636c818f32869d88a94515e16e598ef27236c528bd49cd308f22a0d31750b0d347c2b52f11b1a623885a1a1ce434b913f24e6d897af60fe1728f8d728c35d030e71b626c56885a5e23c9f0e72bc0c65b9de1563ac6d8690ee2bc2e4d728a604a493714346ca991f2067b8978d324e4aca293b15e9c8a19c61c68899a30a4e8ab1a620e4992b14607f35c8fa361722756509d26ac48274b72044a49b12a1c646d3d1571d68a89487b8cd46c9b91e0e223e4e96614a0f42101c4b71568d90710a654b68952ca4f48e8d71022f431083ace1452dd1f11e2566152912a35c5e8b309e2148e96d2ca28b0228a3356104e97208255859c4791f55cb723a4ac2756506049d2dc6d8d31464746b89b1562ce8a8ef15e1285b8cd5857524e0fe5644e8852562bcb19351ae2948e96d27a49c6689216e0fa1887216e14a3f8812b438c62d1527613a4999131235c9394917a2ac9e96d14a9782e459a2a2b438ccd1de4ac46d4726a2948e9274e408f2cea297522a5c92b1a61c68d9271d65ec2e88395e2ce7389da5e16e26c6d8770f61fc528af1754bccd1812542c8499071b646cd70528cd24cab0631a65685c8d714a9c8b2a1a3084e46110d275110719591d61851519a2cc4e8650f72165583f95a30241c5694529458c5995312673911244c7))
(br 108
(k 9 28 0x18549cbd8f726a46c2f87f0b30fcb382525e16e47497a8615e49d15065a6e654a29351566b871a0618541caa9a610b4dd2911d19949d3d1110b34e4a19031e60972dcd307f085294cb1594f52b05f23a4ecab88da564fc4f9291e613e658ab95e23aac9030aca0e8a8a39cea48488d311a17a0fa5b90a25441c7b1262ac2dccb0854449e8208be28c1ee42c3e88214a7189f20e0825e98e1e6208e327239c9792922249c819432da51449895146e08bd0cb2ac7f11e24e3cc444eb0b74a47b91d2bc39c110420ca2dcb10a41a642c8188d4bc4d94308f49c40d3d10b4fc88852939256838558be10364cb39110ba4d49485f0d64bc9388f0fa1044a8751963f89b90727c38cf3041d2711e55c9a9962cc719291072f4af0af45429413a698c714627c7d1262ac3acb31073dc3acf311b13e7185982f94a25ca199623610e3b8c2061514184a523c03d34c4f9571665549f9632764dcb48fa5ec65a2218b29421ccb0cb3ac59ab209f2142f8c726c0ce939371c64a47595e2369e8978aca4e8a96eb08082658f318ee085292a514818e71462445882097a0ee49c719293021a4a28a915e474889661ae3e88f47c1070fa0891f22223c3b97a2566591b0cb49c0ca0ca236888fa0c428c3284b8fa40832aae0ca4388388123c1f4e30354f4110ee5b85b86127a1448e87707432c950216b398e1ae97a5640c4f88f15e444718eb2ac54816e564888a515640c9389713608a564f4478872aa16e8f843a160faa28088621dc3d875093244b30b72c449c31d1d1ae5844d96331e286838a29c654c7653f2062ac49d1b0a56842145787d4e449d110a522275849d455644744d8852be6544e5591594445882987f12e25e6583a2b25789512223e704a519930246c97a7a0eb2dca91455b52b10446c5651d52591)
(k 9 27 0x18f41d152ea604a69452ca36c4fc2ac7f1c62c51b1852941622151b6d446d9126a2369784289fa369584ad1b55432c4acaf1c61c63dca50be59c49c8f11d26c7588e9ae12b5552f0b73bc515391391e61528e92f32a35d3722a46c8f91d614555910a534c4796324e634569512ca6546ba860a326da90a90fa2944791d06d24d371624e48a8a31c64747789314a23cc4969052e088aa926a44099a0cb2dc568650ea24c7189b1de2f46b96605b8b33dd812d24bc799a94f4b08c71652aa2cc4e98d22a38cab87192b42c4e4a192f2aa9b8c89395144e46b8f713e2bc478ef60438c2ca9596946c5988523a3bca194b0ca8f8a1a921812763dc63a364bc11e8d8c29e85b8a4a3e4548e9852d24f4474ef3cc1848a8d323e1d6778b349cb94a42aa9491d31a32c4fd651b13dc8190729a1628d8e323e544a296d2c25250d028a3a49c86ab20cb18e8398116654c8192b236434296578971563344ac839a623cc291b0eb31c6d8f3206719371392564dc9fa7654443438caf47c2728d93726c29641c9b95723e46ce3206544668e72c6528719070c2594b193723e31d6d1690b747c2c5992724ec4e55135c614104bd18e10e4e8cd2aa5b4b08a549c13a8394921a56c529371ce24c4ad4756511))))))))))
(br 62
(br 153
(br 116
(br 103
(k 8 26 0x5ea522525290d20e5bc9b83f841cbd26ca4a8a0ee2f8868ce24e2948f0bb14a698a092747c49c34ca519217c5b91f25e7785b8f614a2ec9304d90749c3d93728428a5f96f26e2a4a98ef53c34cc70b728c1528792212b43453c49d152825d4b793a4bc8f96d18e0c69b89387b25e5a4b294918e839352bc558a094746c11e5d8670cb1fcab9652925c43d8d31462ac48a1617e1de6390d1691c4328a2a521428d8ab21609336494979504504989a628a254448a217e488949928e83f88c98e3648f87b24e34c49c2ad072a21566d8cb1364dc948a507b24c57d2f0db434af0ab23c2a45293123a544a31de2ca858b385449d41c7787f14626c32c208612a46c8778db2842ceb8a162225291d2ec274948c72364bcae90728a878ac88ca625445290b146284839112f513)
(br 91
(k 8 34 0x2e46d8cb11a4bc28a6594a4742f45ca161373bcb99231a636c5297626242d3b0ef18e34c6da82216938698649de578858a13645149394726a454498bd21614a5d8c917e48c518ef29e4ec49c9b41c47c878579de36c98aa22de4a4a0a222de514868ab0932e4ac8410b9144948989921724e85c90229423551064aca2f46c8ab2824d85c93711a544a10c92de2948693b282889e6464a91b62fc6990d08a0e4268670d62f42086c91a4a49d8510e21b45584d95e1e4888952a23246382eca91fc3bc9313145442c9197208124e295411674c4b88b29194fc7792f0ef42c30a648a5262a88579151c49d12f2a26447795b32a32ca192b102444a10af1314ac455371e617c4ad3f12750c474ef20e4bc5450b51ceb)
(k 9 29 0x222295070bb2e49388d2062f4324db23e14a6590324e6d87f14653c4d92b0d32ac8e94131654c9488f8b91962acf310d2342ecbd0699567585c89b0a511f324559e62f432ceb5dc51d3f052a522a2868bd1a68783acbd36443ca79260ab444a18d911a43c868b91a68395e0db19644c32ceb11a5cc23c839561966c95e46c85923206ab822427489a4e43ca395e46c6c87f1d642c838f32469b84d84ea622848684e8a12e42f95306123c3889107b14923a64832457176a98529a641c3cd9107b2849b95e0612f5410bd2a42525d9022165184491a48cef0509232de3f95f0b94fc3d9371464bc2f4ef11e17a3bc5095e09d125290ab1428a83ba760a136d1f09797a6584d4a113528223c3d9372f50708d17c24c49c4992923a28cae9452362e4db43c1247791f3222543d85f21e244b888d34c6c98e131018a6223ca51d63249d2f214a948528ab4442e8512a211e388528a92042a2478d31524ec3489d2248e818ca50db2043acab2a22249b0711312045494612721e988ab2e411e6487724e474658551124bc918a320e8f85288908a14a5c8c90892043889b1ec1ec559220611022e49383923a1eca91364ec3884522228c2449d4542948d0949125e8ae8ef0ef28e7991b0b941c2f45d93620e558188518e22ec279110ee5288890728a4752f095a8e59c6396522232c6d91f236af8ab91f40c930af364bf)))
(br 136
(br 108
(k 7 26 0x164464a51461854107594a54c86aa22fc52a0e54c9b91f1c64ec2791b22a1848790311e4085292a2a2898910eb20e33c658a516e1e4c90599d632c529372b228c71a5201c43d274af14a7988d0b72522327584f91f38c81852a2646c5f90d11e5d841c3b2e6164678b70e2704d48bf0aa214519594e44ec83894a4e0912bd411d94848199d22624e4ec295134e438d5911364426c244af14a27c2c9d65e85f92915e4549093911a2ece7)
(k 9 32 0x15127c46c2bc4f89236c8d13538c3a8910e724c33c9d0cf0cf27c1986b09e1dc7393b08d36c759ce47c878af07216c4e84509e1dc6799a19e3187389b1ec32c7592611a18c3b8e3136598d25084f8e223c5f8558930cd09d2fc390cd1ec2bc9f1b616cb288f0528c80e32fccd2ac3d8b21760fe738491b61963389d0c643c3888523223c288a311a3c81dccd5a416649ccf15615c3388d0b269811338c2b8a124551126234a084936a6749a9213221c4d09692922ec9c8899361221e4a98ab15e988611d65e84d8579c61e45e89c9d64bc2f4ab12647c878e71b61d48d90d13a5b86588d1512f44294a10d234528eb2a646c478e31b61e45249d1365a48c8bf0b24a92901095627e5b97314a4d441c9314211e2784eb4e20e9c85b8fe1742624e83b0ea54c2a9e61562fc9f09326213c488a52521e65f8d625e8d83ccbf40c2dd3717a0f609d2fc9b0aa4643f85d0e223c8d89509e2f44f9b619936c8d93b2d2294b693143c24e6d91320e4c44fa3e13a574a48eb2a261449d310af2848f96d14a1c42a8bd32c24cb30939e64bc274eb19a15e5595311927c8693105944c3ad2911f36c8d8938db40c4c4a504f9d623c1e61c890b824e935119294bf2ec13a284bb93b2de58ca78a50ab1fc5ea0e1369b90d2561b68994309147c27d352522ea98866a1e0eb4649891f2dce3044ca113e36cab1e603093650879292868579221e64790f236085284a8913131244e30854a44bc4997e2363cc7196e103544544838792eabc832d4f524524bf14a2ca898a896e2ea5dd3112f2269a85593e4e849c44d375443c94913a21e9892a1425d49a9392d25249889f2f4cf32411e5e875a321243697913e32c5292916e2ec81))
(br 156
(br 108
(k 9 29 0x1521a132c6399122a2ec958e722621a818b88a538ca115118e2a25797a1520a14dc759452524bca49192ec578653cc5645ec938a928a5243290d25615b28523236465a11ce34c5f8bd3a21a5070af1524799e27c2b9131ce13e5d8598d634c284a30b214a448229712a4328519710d634c8c8590f6638b88be2b2c888f17e254744ac8a51465e8a892617a545290ba1a4850bb026d2322a46c8691d0f71852dc738c75dc978718f62548984a95e508a8912165a12d2644e88692522fc4108f1513246599108f34c8d85296e2fc2a87b14639c2244691b1265142b8429452362ec8f2f46386114449c8e91b0b193723a2bcb28c24ec5f8f30a527c5189346428d2b0850c228c2948f15226cbd0592342dc7589b1ce3cc2a83d91a24c42af20a533c950bd0c54102782541c9b86b25e53c898e30af2cc2bcbf05788f564a30a327c4485b8621c4b904f8f347430886a5e53caa8950be23c5c8ba94a0932dca30bb2343245ca321466984f90717e3dc698f30f623c5193614f28d850f31422953b0bd2564349b8c71ee26c2f48911a2fc598cb08f294b8895159284648e315313e26c60ccb53c284a30f34ec4351d1071663cce72bd21)
(k 9 32 0x4a418451432ca527694a826a4509521342a4390cb15d5045d9650c24284510d23646894a2a1e44ecd32622265943b91d1712328a8bb24e41c7b97a16e4a8c7119334ac8510ea24c4486688d99638cb885ba8637a4c4bd13124c95849ccb10731c98ab2072184750f33bc32cf721a9089587b85346c295031a612633428cd326e126334aa90d26e289e60a5184bb1192564dc8e9561265e844c7b9ce34c428a53325245e8ab0d20ab1d45e8d30ef2ecf30695e4b4a620f7134528690c45cc958bf23694a0624cad97729e12c758d327648c638baa5e46c46d0704217a3092b2262cc548bb1560c5151431de464ac91507519d2b21a4699492d2514a997924c3f8739769892715b4bc18b2222a2624f9c62242945592f2321d49a8a30e21e67785f93e1261d42b8693dc554ba94930a3ac610a50ee24c4f8610895f50716614a1de4791b31c286798ab34c1d4b70f72525e83f8a338c5049488387910a3495923a5549d9492621d69b8c71664ac2fc698790fe5cc598853bd150750534a48a8478852ac5e8b70b73dc7188a90831c931522ec668af0b7214529790c21a4a12e409b4c5191192828e9a937a13669885126252504a507122a4a8a099a41c3a9590a2224cf2a20b956c9387591b2be49c48d511792e449ccd2b29b85093b4342a212b6a17aa7805a267142266591b50c49d530a79429783b951016142129ad3a24d4ac965091aba9b91328654d5504289312aa88a21272a26589b96e8e8a89715242a223c6391b25e5293b17a2dca28cd23a2e44a869152524b2a322aa9585785783a97654c4493650c549552325247b89f12a1232848e927232b28820cb28424d511752dc638bc84a34e3a85088f564515712d2104a98bb0f716e26e38cf31ab3ac95913594aaa620eb28a225711ee4ac5c841151615290931962ac5d8f310d38c3ccbe9854a425694b1e1129a89497a30a9d97714f46498949484c9))
(br 186
(br 108
(k 8 28 0xa8a3203acb7124519630b74741c95217a6385488d4ed410515412055908ea82578b30a3144498579121512f424d912324881ee4884649127c578478c22a424840a06a09721e43ac2dc9f17e39c638cf2c62bc1653b29e44cae90d2b24e88e8e21512443c8c72562a4b49552b21848d90d2ba474c909ba3a3246394517246c869912842b2a791932a5dc17a57a2a26c4ad1d119172a08248bd694504611414ec6489d2a29085e8644932b2275412a232c678c92e2a484754111e3ac8f93721a674b8848a32232b2875a9216ea284f902149484c90c940c565130e20af146a58a55445d0b7504eb18e58c8e8cf17a434d491529e3245543aca523a695211125e4b489b11d544898a092228254890ab21193221525ba82594d496929e282aa88eab21c4679512262083d9721412f2528c216e3ac8d8909925088c8d315233c4d8a12a2504b893b52485)
(br 100
(k 8 27 0xa884910a44c544428c71662dcb69a11c6978a90f20bf2145449795e6845c8bd15231ccc8b71842092b19646cb49550bd15e50c5b97d2c6564b895734a4643a9510859ee2cc4bcf31b63bc32ceb1592f463a4e4ec1d64e8b929ea496948486956204718db13e50c6391b2ba2cc9d8bd1722a4cc96936a274aa8a1342489351510922a48d8e20ba4644e8810921c45b9a117aa2890a3a2ca17e5dc1ed1924e4fc5c84e91e2f44349f95e4ac5949316e798b305947f3cc349c60fe20633caf1c613a758931ee658819de2323bc32d2327c4dd130a5996196a189147531)
(k 9 30 0x14a4fcbf0ba5485b91e16e6785f8d341c16e548e214441c0eb464b72b244c108db274369022822c895ad224c2fd491313342fca3166234638bd0b71e423c294bf0626a48a890946126638909025541fc1fd410ab464b711d2f449d5d09f51417a8390d322554ab91d22652c819455a412638d0713e2327995d04a1c6a18639b613a69840a2a2f5590611e6b28cd0492ca1845107f13a1e649863af25954915704f96e3cc6991d0c2294738639ee288ab0b72f434c798ab17a2b83089d22a594288720db144899151ce1a68f8f613a3484790216e28c7391f0ee3dc528b32f24ecb383099a0a24e8c724d310ac8a331c669425c831c38cd31674ec8f9b52da5a54117a434aa840a9e33c33ccd226474a2875921524468a14bc2fc3dc908a32ca6a4bc890a9217e2945195d2aa4297217e2e8909020c2484cc8a92d26989b0f22846788d17a8d81a44eab21e4cb02dc9d11e13a0e5210ce2ac4983d88e8db24c2c91b21638c5586703b96e4e8c25a41645048f03d28c2dc9309327cae8513523888389896e36c8d85131c509720a34c4a091919a33c2c90232c4d88d0ba3a819a36c594e70c2524698c72362a45986a102559720af1ce34ccca822e82e99e332d090710a1e65e8ac9422749100625e85f8424286d0f234c4d8cb07528c1a49d0754d52119e3342885d1022a4890548bf26e8a9430d26d4b28b30d32045289311a13f2fc6d8cf28a44c108a32742fd1b0ea26a448578812442454913129239c4e99a32c638bd5c412551)))
(br 131
(k 8 33 0x29249ca796d19a428c71595b45e8e733247ca78eb21a6545b5491a6bb839d591926648f9491a62f4a3a860b92145e8cd454128348b26145f56911a1752126a5049d91328a2445488a9412fa1e44d8951126149a9451225442ee17ea8871b5639c8f8bba922f4e290d2ba4286927613aa08ac941454a29351156742e5851591e42f4912d2d884e867a2a548ae8ea17410a64af25951905b54113e24c6790a53c9d9852fa594869a522a5a4a48bd0925542464d8a10ea53cc28951ce234498a32f2524288b94844887119244ca295115e6c881)
(br 100
(k 8 29 0x1310f70a96956514a2dc4a8348b2ab2289212d62862dc90a3a2ad31332614095484f328642cc29032f25a4b2aaa13e2dc8f89317a31d452ba4d41442f2428bd1129491f5c42da429352ba51454a321672769094319aa485e8988948a21c4bc9490f31c68c90b13154c32d3b0449e666898a2612a2f51d215511190a4ada5545cd4323e44c8795d11332c31c711522dc8e90a0e2b290d2d2978b492917a2944104c4ae8a9214f32441b46390205ba6e2749597d0c627c5290a2241290f0ea684b29790ab9c62caa196d04a2ae9b8c72de54ca487512255490a62614ae90d26a514a11292aa25448a36d88d9)
(br 46
(k 8 30 0x11911d1452628c92f22a46c9a9550eb2624ec2891b524524c7176ce94113128246c67b622824c4638931c40db50467843c204bf2762dcaa9e609f4744d9462865e9454c46751b2a4638931129485b9712340e2ce99525e282aa97d26a262a28389e62d22e2989594643a8511125281a55948e92b15643d311ce49c7b90b1c6ce90d2a49a85eafa0e2c28898f26a4de8675316642d2d8b42127362a79490c2234de9a914a474be98526ac89c516550428698971514498894a4289960d6364950ce86d8e72a63cc3d839282564468814548f9c51ee33d3133490951)
(br 66
(k 9 35 0x1952fa2fab896d073a62252119654528ab4c44a96e6644a45b8f22da9794908c9462ac3f894a5e524294bd2829084bc8c9ee38c38c7b1762a43c85c93a2546789f14a10816652a52208ae851a82b8b622422428c8d214a2525942aca916e4bcd089d1b3554b911d4641c454a2a242a097e2624accf131104be8a0ae216e698956c44c4790b28b7282d897d2aa6682ec948b75055d05c8e3454bd1292b2cc9e613a2fc14c8f3422dc2dc949311213cc8e97d2946109b89d1a45b4a52f25f4668ef22416e474b68a32f627d411e66c8ae91317a3ac5107997231c678cd1b24884e8d29232822dc8e92f37a1e4bc9a9342664be9711262945e55d04214430a5225466889242659510638bc9722248a89525e2b265a42508548a50a94a4a791319a694be8bd46c4a4564498bd1de47ca78949590d22f5551594740e56d0519e6a48ab48415ca508221e42ccb0f316e2a44e95522a39c564bd0a30499e617a5b9272fc5d8490f231c66a522e2d085289f13669c3d8e71261e41d8bd1a43dca19961434a447d691045b4a1b321562dcb49550f6334738bd4853102b29096e34ca4969216124a18db0e21944a51925e1465e8a92e42a4791362544f8ac94a32cb88420932f4298650ee464a495d0bd4bc611192440d27990b13a28c8e9652ba4a45489f1a632c8912116e4645291d0c28d85645c8cb484a107389096e9b8eb0c21d61c48e97a24c9591f2d246489891292294d909d242226518a51459d)
(k 8 31 0x27c4552124c6995709e19c718a91b627c6385997a16e529722322885bae216e1292e4eb1b655c654e30eb144a79712164784783f824c6914a4e9721448ea3607a40c9b12925646442c8f0922829084e842144b889b28c4a88d0b913a34c8d92b12626c9084c4932064ac4a89d1365190226214894931242144790e72624d46d99124e31c49a263422d2908b48a94a4638950c712626cbd1b22343cc511552ca5b4499024d455442cb2a8644c818511313cc0946cada2da9a92b136086549460bf3cc2fd431315544a89d11d2cc9a8d324233463ae22d244c2a43bcb92322952912147d2f129152ae85e4b951448423ca928a3dd1b6742f2514ce9352ba1522fc3ac9d1c639ca29315c41ee39ca92462045b8a1af64d59118e0fe5186c8cf0ea1fc3c8b713a31c5991e0a526254b8a4344c52b4a44988d12a334d492132c1d46c8bd262508152b8a3248951)))))))))
(br 167
(br 116
(br 103
(k 8 28 0xa19968d93f1226d83b99217ca894b13e47c338b746cb19512ce10c6b88713e36ca19270a10a126c26d1b2f450c9392e136a589396e17a4a49a94109247c4f8630be5255342c44c931a625234caf11328c1428e8d74544742f93513e19c5191f25e0f4578b728223c8a889a4e63939057ca131c5b84f8c749c294d31220fe34ca90c919c49d510bd28c4bc6990d2bc26ab090b2a22dd15127445070d315625cbf26217a474ab9430ce2ae5288994644428d311522725f8a49a635c26d273bc1b25ecc09392bc47cd32b62044888f0872a44f8698a52fc54434d3f10c26c26cd312c23c670d342c26cbd0d352c498284bd46c21a578bf28c27c508a924e2fd150274872e652d272462344a8c91422044988f26e2fc544bd32cf3)
(br 108
(k 7 20 0x13924cd70a534c3ac9b09f32c2741dc3cc9f32c43c9b0be1e65786ba0e14a478930811e65c8858cb25c34c7994614626cbd07f1264e4a894121623c4e48a8a541c27449a3215e5e86b93928c48c5ca6e7596e20e274b72926991f12e2165190f0cb2bc2951b2a61964f89b17a44c870810a12e503122316104ba8a32a65244fd230ae10c8f91d23621c818af12226cbf11b19634cc7)
(br 133
(k 7 20 0xb910f1960ae5083f9ae1965585090f204284289192d223c409125e88c85e996548879e625448841c9334c2e46d93a1233bca29032564748d92723e136878a51e623c2e4db3252715624c308a111e43ca184f23a25c24e658fe13a6d84997a28c41ceb0949d66485591513a778779361a613a918a50ce2c2a184f09d1845585111a1e45e8b935cb7)
(k 9 29 0x1263025592f3ac8993a46c2ca4e97e0c22c25c84e96e878192aeb6224857a4e0c71473ac51cdb0db35c93092a28ad86c49d262474278b09728794b26e4bc8d92728a7982628793a2bc8892728231c9791d22646c5593532c1ae324b71e431c6ba7217e4685f9072065648989b1ae164056409312aca48af0348c74c4604812e43c84105b91d2044b87926a4e43088710a2bc4a8691c43cd110b91fc4c4cb03f95640c758759963cc888490422044e94211d2ac9109d0a12ac4095216e15c3c8711ae2444f8a22de2ea0e44c938ef21e40ca991b0ca604478590d21e4288711222049489b1a62fc7993123515024c712fc8a90320e36c6b8a32ca11451c15ca11b65b9410a2156468950bf262514611a6245510a88db146949031de23448893094aa250c9196d2d2584ac90d2324d48d9392065144991d5c45c4a914241c699121311b64085d0a2444938850811b621c5b8e225c2e4af0ae09d34c6902fc7127421c8115e65841cb71e444c5c98e145295510d718e4a8910b718e50843c811423089491a10e17e658b916e6485cc9a9b640c518519a617e2a2879ae52c35c970b941c8985798e28a5b88d0c9254658a124c17e3cca50a51fc408873422445095215e2943491d11a2a42a481142448a88799728aa3e14a2245c90715e3bc5b8430ae3ac3085b1022846388d8184988db4a50f2060e2a88638a55145950710f1d6544a092f23a464ef1512369c8409124983ac9192658c308db2365149f94b24e318184db13e19c438a50821244094327e5145b92723625c5186926c44cb092b2824649f8db22246cab07f2a4bd))))
(br 108
(br 101
(k 8 27 0x12a0b34443894928a4849d23623c4290b0960ee104a50b334c3249b04f8c923a294b328614a8d9420a1324a908f252468438ca192504698a109615ca291b41c2bc9d8870a6718810d719e498c712f15e4e8e30aa574a88d711d2345d4410e3294544a10e32151f11e152329590a51923ad112c24e43b85088e9022823a84b07f4442885d2162149c88d05b1665285503a93a294409ae958474f71ae43c4789f18e4d819d0b1d638c2a51b11a27413cc70f324638c8e91b18e3f85991e33c3acaf22222a87a6e23a1fc4692605360c8d963192216b084b13924c4e48d2822824e8408ee2827984f95213a504204a534c34c1caf615232863a2a8396e1412cc7190709e2243b88e93e31c4089315251869ceb26e5248189f23e44c2dccf12a21c5185515e224bf)
(br 81
(k 8 27 0xe2172738a511d0e2678909a627239c510cf13aa8834cb91e60348589d08713e5448a8921e6578cf136214b0a8219e4a827cb918e33c910650e2408738cf2a40771443c96108e2a48594a2e8454af23457c5782b27626c7589f2fd8935d712ba6043c9192d2594aa81aab21649483385c8e2408498a139c10250892216a882054b27419c3891d1a64f85ca8224217ca510a0b22e4bd95d21a454ac852a421e41c57133a0e2408a219e38c6b88117e1444b89f0f24685c9522820be9086521a454b28af1022e96e17e35c73a2213757c4754111d50c4851f232524be82e8711ce48875aa223642c798b7256b085854308638caa9494ec545130810ee19c204710722421c47f23e23c7389141c3ad1111d122544cf05ca760945987f0924ac1883889e23c3b88c92226c328f72bcbd)
(br 89
(k 8 23 0x8724c3ac2a48717a4789793a19e9184b06227c5c9590770a2af89f10e12c2c85b1190ac2b91e066958791525844d8671c652821ca51042bc4989f1d644c4a89d0e3324504cf4444445e93b2560e42a85f9367388d85ec714743b82c9292e24e4889d60fe27ca50a517a4788c9370fe438499921924d8274710b22946706994a6388892e05eac238972172214888e30a51729c88e8ba585410eb2825496e12117b50c8d8c4a56574d0890ab213e24d3910e2568f875839454b72925084f8eb10e12c8d8852162562e488864922498b702b0578a2a894a16e328428820822dc4f8870ea2949b0912744e4951712a44e48a9420a2284649610ca4a46249d14a13e50473a225242a4af33cf3)
(k 9 32 0x4fc612f61748788d2560c4af2dc2f49f10720402d97248c46a0e35cb742c41c41ce312e39c25d2b11a38890a1a16e3b88905e95e4791302d95e488759922ba2447b8e72160a25c91327413a6b8e3172428951072b2544a490d27223a6489d12244ca10bd2942bc798b733c3245c8bd46c0ba1eeb089728e5ec8d88f10e5b9132326384f87197a5f8194bd1922344089310e25c2789f0ce43c7586797e152858d711b1e65086788f1421d44e8791d619ca505ea36638438f338c19c8d93f066514a091913a50c9592721e42c3b8eb0a1079294d710225c4786b8a613a5f8499ce17e7b89199e03733c579e62423ac6b9450a626e5792707148c1c4f32821c68884a52b23651485b2228a328308ee18e8c8971025e96e4d8798a914a38c2fcb940c20e47481923256498cf082544798af0ee114408670af2a4161214bd26c2e42a4cf1c4524214b942c31c9512e17233c9d04297a224468d712e4844a93b1222e42e4f314c2f4bf0f327c41c2093b2561fc2881993a35c2d8548ba0ec2588509d24caf8af09747414141d3f0ee2f49d8d721e38c638af21c14c5793e46c2e454a7211e2bc4991a1e62424bd0b2464ec3392b1025c4a52dcd3))))
(br 100
(br 113
(k 8 22 0x2dc852849d85ca5e25e65a4243452852a1e40c196559431722cc164b71075b51d0b71968f84b91d16616e758a54ac08560d1d4e48988399a16e256d090b2ae594bca360711026591323641c684612da548528bf20e4ec548b717219c4d88722646cf30a8a422e49a94507f5844793109a23a23d650ce1de484c72265e85f85e89195250c8d90b19e3dccb172216598ab09f23a2c21564297223c4d96e13e6387b8eb28a32c8990b2362a52f19a23a44c9795119a9c85284c543226166b092e14a8d88904b96e334ab4ac26c214a517279a5207f3cc5494321e4889a9512765545a45947140c90887143334294cf13147c3ad0709f2ca5b855a522522dc8f8cf11e21c8383f8c25e85fa262f24c53916546d11)
(br 123
(k 8 21 0xa18ab32c4796d1d62869c865b064ec32c8712242c77865a0e3189725eb292f08f46c2bd2b10742c31c7107617c4fd830af25631c1da7633c23cdb0ef50c41d1f0ee0d25f85e8b712e16e758a10ee4e45599649849c5315e2fc949390664bc8f84bd072f62448f93b26a498429424ac77931286a984bd0b1370ee658bf08223eda84bd0b13c54d391814ac2851b08516e2424b91b17e334578ab0822a529075244b30930ba122334989560d2318951812942fc710ab21c2bccf0ab2dc4c4cb0ab2041fc4887107221c309520ea2c29490b17a524b3030ac2ae8989194e449c9890f25247c858cd2caa889792b23647c4c4b7284f31391524c45c8930cb1448d829a8a2625988f92b11d4c4779421e64084983b9663bc6d89723a488498859665444b8db1c503)
(k 9 31 0x15713623c9d2a621c8d91d22636c136c183193e46c3f89091224c4b97e09b2dc6594728a4e4a991d0b746c6d90f0e29582ee8892f08532cbf1e60eca509b13e17e5599a0ef2244f0f312654c228492424445945589308554c55c9f2748e890a5e1962ac7996e25e3895e0eb1de498499e611e4497210a0e25c9662a41de43cb291d1b6498490ba2041d6498ab32c3ac9f11321c3388f16523a27c5ba7e4dc585271525e9e632c488a121a484a99472325142ca4997a13a548a297252c2e51b0cb49c23c878932cc44444a2621e8e85787f27c5bca28ee4bc32d070669264749492125e5b82ccf31223389747c32c3cca99632462cc5591325e30a909452721d68d8a90cb47d290f323e27d3f11349c276758759de126878889964e4baa8e47483ab60ae1193ad1b0933bc1268d8fe43c8398e0e246d0311107f07f445032364348c8988b2a2256cb7929272959371191523b881a3e07f2ac57a0e23236c8d93619646cb30a51422064e9270da254499450a10e2548949665b49b88108546c204bd3cc4dc5591d16646c3b92224e41c558db25e28a8d89723c1e64fd652365b8939230cb44ca28bd23e50c598f316e21c4088f27e25c40d1b2523389389ca326389185996e0ce8983f9e6156819de67887852a3e4dc9791319a41c759490db2e4214f30db2443ac9d11d2a426c909492ac50c60d070b73cc5491f1662f46da3240c142a295111933489889a4e678a98971e650c818b33bd0b)))
(br 92
(br 156
(k 8 26 0x12f05ea56949190e346c899030f341c349260ea988670ee2ac478a914213e23c50c8da82604b70f215e262504a32f428c8505217a2c8b312b1de948d2ab20a22f48d8624981de5e91b2063cc6992625841c95926908a91212ac56424cbd28421424cab1a51511908610a1a4218e217e5e8ac8691e6508498ae2821442d8931fc1c641cb7484284ab0509c65482f44b27c870bd0bd144ad92923612c0af2f48c87722640c169263cc10869092558790ce2a42bc8f1840eb23d212244ace707191b5842f5072ae1c67998124e40c988a11ce4846b94a09329450cb30eb2bc81850cb720e718770bd3bc55831c930ee19c610b74c431ca1810b42508779ae0ab484891ce17e7988391e23657c578558b7434449310ee3bd890b317e9388a92f28e0bf5d4ab23a574be8c74641c65e8892a41422bc93334f7)
(br 148
(k 8 27 0x6742fc7122a524b2879052a421e44f91321e24271890a6a0be44c57c97a421b68c90f0c427c211de21e85861569504a30852a42163888528a5246b9216041e46d8a215d24c610528e227c578311de50c759130c248c6710b18e25c5993715e27c879131d6478758899467384851b1025581de8a9454bd310930ec3c93708e2a48f8c738c2f815c8e9c658c4391f13a5f8b09692bac488f93e23c1ee3ac548512ba9791f2cc1c4e712b23e6d859a4e43c1c52312125e8583a851334584878e71de62424d0b15647cd715d2420d75852b46c2764f86ba1636c9186316639ca395f60410a5f8cd18e39c578a92422c25a4a28852f41c8750a228ac0965504b70085612fcaa95916619ca48890ef2ac1c49f10e2c24084eaba1461a84295217ea094509f1e4f3)
(br 140
(k 9 25 0x28a389352d250cac8852c22363a91d2fa204ae89108da1649cc09895941ae85821a0e1dc294690d32921991d07527cbd9130b3292b082751f50c488859ce19a55aea8d9c52ba48c9d92b26e49c4f88398e51cc88b322640c758ef17ead85b8ab15e2fc6390310b28d572621ab3225852115e474489492d251c988bd2ba49c73a5e2ca27434d0b15e49cf309795e39c5f84996e2f42a50b2861b68182dc479371523acbf3cc594ab95d0bf4c4908a928c1ce6396616e2cc6d8ab15225c34891334f705156134285869a42274890f309341c4f90315e2c25f8512be06124c3f8d30924ec8391f0ab2bcb70d220e146758e216e3ad4312331c1563490a07f1c4bd07f0ab41c5b8a913e246af9030d32825e8c712c20e4dcab524102ba8f317a10228c4e85f17e40c14451856b083a95e0e2428798d22d85789f1072ac908bd1351c463869845131594b70f315609ab086910a6a45ea821e61e610a92318244409565a4388c72ba2dc79a3617a1a4a18f32cd15)
(k 9 29 0xa10e252430842ca0927292838a1b62434598d897514c3b87397e20e7795926e0ea24c3485b8e2718a194526e46c8f5e420e46c852242ead48894bc4d442c1c6bca3ea099d3a214ad08baab62eaa4842ab24e84ec5050738c528e717a23c28210a6d8af13e23c5b86d9c669466af24ac8692747c2f52f0699c6ac945175525470ef17e2162dd1b17950c35d2f0ab5249384497a7b8564184815d48e9852da5a4564ab0855245e4a493550423a639b13522f4b685eab2216a4ad64bc2ac6945441c408d31d66b45093b26e5a421eab90b0ada6a83946107565d111d22a428a19572f42168391e102d489da5e26e8d9495843bc4ac8f9212465b97924e23c3bd03189584879591ce2ae3347596121e564bc95f24e40cf7043c7799d2dd1528a27428d0314a5e47392350c0bd28c93049a5e5b9a616638cdb14643ccd0d240ca58a111e4bc779152b22a4318ac9562b28685fa461424087591f27c528b1abe246938818a947438c7b87736c24c5191551c3ac8797a28e699e61ee4542748552531))))
(br 72
(k 6 17 0x3883892611a5589b15e19e2ac4d8fe2f40cccf0be548934640a455ac215119e5e85f93a518d708c9492f48505d0a24a8cf464878ef1ce3dc858db0e21e479881334524a117122419e3351141c698c7)
(br 64
(k 6 25 0x1c632cb711226c9d16e38c8a8ab0774fc799031ee13ab98392b21964497e23e6984ea1e54867a0e1c643c8198109a1d44989513a518218248eb15c5584d0c22244b8f320e24c6997a1b4a88c72c244444521)
(k 9 38 0x7588a4c48e8cd1eebc8d707f02299e3ac779c616e518cd1212bc7b9454e409a38c8aaf26383c85a43424c9d06396e3085e51559432c750751ee5582baa219a4ac7784f14a0b4a290d19e4688a9510571c62bc4f95919a36c5586144435c8d11531c5649d12415e6790d2ca47c1ae2491a2424e8c71393dc44475216a4846867107156908f72bcc08611155243cd310ce24c38d0f1ae47c454b309d39c46cbd99e0843347912e24638cc70972942bc75216658578e2292b28d22a4a11a62fc051a223dd1515615c638a9284c48cf0c242c3488511e594bd0a2164b49410679364ec8f89702747f2fc858f70a644c8d88591e21c4d9b639c26c5f93e16e7588d25e05b0eb25c9391d0c65ccb70504bf23ca508d4e43dd5907f2142e25293a2e64d8ab92726e57cbf93b24650c2198928e39c9793923a15e67857a3e4f85fa262828599616e17e3894604f8b70b723c678ba988a333411d13ac48274f311e5159d4c48990b19d28c108bca7246cab0cf11e25c87898897226294778eb1fc4d87991b23e11e2b93b2fc858579131362ac9d0422364ece30a51961964b9131362bc7388736c2762091f0d221cc499a5988792323a21e3f92728a0c4a1e718ab4c444d390eb4bc1d63891346c0ef26a50c712be196988a36f4be969272474aca2a08d32c4107108538c9c84155411eb889b3022ad0b08aaaa7b86784f9130eb504918a338c738ef0e347cc0887a163dd9119d524bd4a4262504b299e3ac8f82cccf29414a798eb23e5781fcb33dc504db04216e3085048f13e46c83843146274cd0b71b622a7988f94a10a2945b96f3dc5053904216e30810a5e2ca5e8a32fc2fc4e8cf13659c308679b619e8597d2762ca5748d9ee3352946428c668bf2320c22945e9192bc89)))))))
(br 174
(br 116
(br 117
(k 8 30 0x10225244c8394328a5d824e5297643c5baf234c2dcc708921424d490895949c852a8213756c9398110d17e25688864a321e63485f9de31c55840a2694894912282b4840cc95249d0811765c8448811723245112904d17a9392f2da6a4444a51a628c18841282a884ec9a9024442894945414a28d29172126454b72d24e45e8611923888d08893a13a4091b11a4e43f8510e228c5292a244454a09521de25e8a85ca7213ca288109f43487849a365092713e1844bd1912728aa193721a1c4a88512525b9531462529c885112252468951222725085292621a2c2504c0893252a29722224a4bd2061761763f8a911e34c658b944c2dd1512936e4349590743c3cd493643cc364b70a8a265e8db15625e4985da0613a9d84e90a16e4dd2929217a2a2649de10250850a2a16e878a31070ef504509521b68d8839a62450b)
(br 107
(k 9 32 0x43d610bb1424d4b284d1a647c1765948fa8a2845196e464811891022dcc896521ad08b2a721a40679764e93513649c69849976a295711e26cd08db24e5b8cb2064087f272a082dc2dd5f20529081137274949415c42d24e9271814646986714624e949150814d42c89a97223ca49390fe1e43109d1462e49f1392e2428228a09b6208514b724e44c8d90326a4e4308790fe25c4284510f24e32c308792d24642293512e6d8a11c40db14249ccc8610aa18c812ec5f8d308224c9c840a6a448408ab44413a5d8a354434c659152924e49490f0fe23c8886122625c3c8850d22245d8b93640391425d89596e4094921e28c4d87f0f21c4d093922a444a88d925416e4085f8a334c9a8931962dd4520e46c4d90d0b26841289589b3649a92908128c238932ec2fc6d88723623c3589d19e32c4992e1fc428a084e8d2208409712064446590b1c44a53910b2ae1a4ab0f22364a47787721e44c559790422ec18935272584b911b23e40c499110392e4209421420f42b8593121a44287f0f21049c894ae24482c91107128c8797b21a32c55889544a504e94136c3f88f9423647798e2361265f8b72921848a8c72342942ed2913e1fc498b29561c43c8bda222e40cc5591127644c8f8c243c2724d96e0ab584890970612165d90f284444364711422ad512f42ac91)
(k 9 31 0x56c8f9650c29d8ab1522344a8bd28e3bd412da236d093511b4e423e9d93958c1de9da52252504d91075646050f11233c4d51505151b2e48aac242c8c9712225444ac10b1b641d1f1960e48117a24c2084648392926e55c9d10724d4104ea3e818698fe1e44642b240a0e50c499390625c48187f0f26c881912124714a084652b364b893926a1fcc48c91721e449ac216e2888d91f2854522254450c42d1b2224aca585f93927e698a32069d86d88591f252a2a1e13b40ca28a12a228cef2944eca49192a22a4858cf11a488ab87f1532366793b1722225445443f93e41c8a8bd19e17a4d88392e6d85e887a06858858cb3641b2a090b2a418c6d96e23643c9d8cb23e5ccc70b924450c54503252454488873bc172274bb11a6c4a88cb17e19627cb715213a6385c92222a879a610e0c954454561294958a8a6a13650894a722541b24e8c9306a285ba82234184a291b1b628426da12f426a508b709d34cb9141191364bc952244f349c13a18e46c9795f28447a8a234819391e6294584ab965276564302b097934246c685392844686941c20e50a2a20e188216679764549c8312be658799722723082ec814a4284410b99028f84e4cf3bc204510b91c431c910d32368885585299e2245488888899e40c810e2244b89751b60cd1905113e2547786111a2441265ec818cb22a5d8d92855121e0815144f9291b6594b882498e24e50883a7647c7784fccf544518585071513bd390ab40c6150f2f513)))
(br 108
(br 131
(k 9 36 0xa54e49d91f2922544e85c885189524e084112f5d41e69393f17a1a642cd726e5451912732c4bd650b904349cb19a12b2554959691c651d390350c4464815048789ca2616b5b54533a2a2256ac94927e32409f4e4b197650c15cf30f654c7589d49ce890b21e2048f94212b4e4a88c90a2464409494345244dd1924e24c409132aa4acb69a92f2564b499d4542a4711393aca18e32a64ec79a8216e858bf08524c2288d0b599928e38c499a1504bd1395ec4a8cb0b927c5189ca561412041c93a1021889ca2643c8684fa2a1e44489c99252443c8992728435a8c99509d49d5100d54129424d4917e1144682497a12e8a8110f228c6590d13a27c448c92a2c48648e2b08a0999352674d09892b2276584898f30be38c851122844e90d246514388c92a248828ca59634dcbe8e323e27e6b90f2c23245085cab2232a890d22648c5854560409f49cbe8710f21fc73a5e33c8f92b2464fca988512f4e41c65b91e1966490f0e32544886497e194324a88a52fa54c718a32b2674489132743ad0d15545511)
(br 175
(k 8 21 0x144851763cd190eb20416e93a3e18e4ad0b13b2b23cc758798610446448113625ea4892232188ba8f70eb3cc4110326e52479996a08aa8e221a508979272264a5511673224bca18cb2f26a4a48b88e25545090d2761e6959294e42e42ea8c86a10a9b88c8e2274638c921a51491153226949532726145ea5643c5451f1295fc44d6711350c4ad551195b454c8d09d24427495119252be89caf21d64aca196d14a40c8f90f32430a5b96f23e9d8a891943511)
(k 9 31 0x21a75947146454638e311125658cac8b918e52ca2a462469b85193755c8782a4b72466584988744c5151f12321e47d530a326e8585051139c294275111ce515430a318e35c7110f1234647592b23e44cf32722044799510e0a335d1312e2266393b2da50d2f0d223431c7b0eb27c7988ca963dc739570b727623c4f8e32aa50c5488c97e31c5e8cb5044650b14147c5450d085a8235d15151222acaea13a4645e90b1c62a4ac8912862945984f8cb25e514b18932b25f93b1112ead08bb18e2568790d23e648658bb13f1ae216759450f749cb713f26c228ba97e1c4444bd1a114a44cf321e0eb6843c93e564434690bb254274e71120f327c9108ca825480d70e5392a243cb728644c799d101247c8a94221a5848891f12250c8c9921435448586921e55c328bd22a504958c918e222948cb10f38c5d4cea6e19624e9b92b1c6798b0a8a17e21454a720a096e758bd28a4dcab93918e47c47cbb09f3dc879031c642d3f2b219639d1362c41043a821221a8d32a21e64285093631c9c96128a2344bcd719e32c244c952443c9389ca460e2544919772765b4b490f28211e49cd49414a43250d08947d2f13962c26cb0aea25e8a891ab224e5449790f14547c89a8613e2949c8899c639c5b90d192888a09112464346485b8b919e35c89a525145046985b966514819132744453909723444895067a225acac9412a634cbf89322642c878d714a2243f936282548911392852b09b09b35c478b30f21762789d0cf19c3247f2ae52c444971392349d86b93e24c698eb28e14a7b8e321e31c8f88909f2fc24e9492b1c62944e5111392848a8959ee25687871a3e5b99612b3ad4913f08899e4542f95512b5bd272fe4bca48871224ec738919721762f44b8eb1962e449a262464f85ba1e1ee7183b8cb1722dd1f3cc57)))
(br 100
(k 9 28 0x8c90f28a2ec2150b5c4a19892aa758b920e5d4b696319a4ec93849112274a4816ec593921eab8bd24e6844f89499640c9d84fa6e2a64ec9aaea2729782f52728a26a9598119a274a196d15c1d42ae3d8571845b90b0b724cc08bd13e1444a89710227487a0e04219a449632762e4878f317aa484ec6103894a9485113e25c4a949105610938e2b29590eb292276948cb2da41cb195902ad393acb28b0a5242d2712747c4648f9892741fc4499a2729a89493b43d51083841cf712333c5ba4e18e26d1b1bd32c3dd4516640c4985d53738c514685273bc4eca8a8612f515710f720ea4a720a918e3353943450d3515124eac8d08b096e41c9d9272b233c868692a62724494726a6052b13a43c8591f284524b08e325646c5c93b21a28ad09550ea5644e9352444ec8695121e29443d29054d235449484fa3e4ac86a4e46c49c49d295942949491b21e26ccb11b21e718b289a93f4645d9032aa25e49d4309493a52c798bd16627d4912b32c38d1b0e343c3bc4ad0f24c52c93a0e244eb0bc88c92b1de5d9d61e486852a4e334b18938ab33c3ac8f1512f48d9294e511)
(br 168
(k 6 23 0x8c8ab1b63ccd4859292232bd9892447b84ea0e232518889d619e38c7586a2ec658b70cd25e9c8a50919c6434a48453a24548f88132a5644e8921c487929)
(k 9 32 0x23e9d88fa4ea09cd0714e4ec90d09b90b504ad9c50710b2869893b2514eb0715e4214b684e91b1d6514b48e21dc2dce71020c4bca320208816f4a29a950486aca09597a5e48691f2329486918446487b3a05f8e204f97e388a338c4e8cf0db5e44b8ab166948e717689842945272c883899a0388f73acb19132fc9c9a92da5e466aea284a905d82049d97a674859d64343f8851c4b185fa2628a678bb04dc89b3a32c712c6505714a412886919184668a12a4464591416245957514541d8104646586911a24c7395513634c308c7176898cd21a5b4ba8d75c4790a21024885d4b298133a094bc92928a33519564129214c49d65b4ac93b1262343a979342644289451ae4e5491125842565048d9890a0a5627c898895843cd271ce11b5853913910a868959de2c297a5211b505070925d4c887b9290ae63c49c47a0e2c28a815d2955c81883aca0c444c811ce282c883893e2826d9230854344a4ef081226435816841b662d4126a49c3288947c10d4a48f88122aa09652d25e43296d30a44ca19071125d4c8abe1650ead09421232da4544292b68559085142a489103ac9f9a732223c5b9032364ac978f75849386910a16e27c5585b8ea4bc798e31262f6b1965504aca2a16e0e43488a88f8e7152408739221ee3087b98e335410b29267188f9e6302ac86d90a295750a0ac25d883824c852ca39c3a8450a21d64f9030d33cd4129256418891274010a6a8aac24485b9490a33cc4fca392716e47ca29b639c3ac5994926e51c4f92317635c778e72267055f1414bd290498c25ad39464b90528cd0ef1a4489422f23c89c8e25542acbd2c22728d86521a47c4789d15545433c5d85091f0bb274468cb3342eceb20e19a5586b9de34c124bd17e23d49135164b494103a99a44c9a9490c236c758d717a8c88c89f092554528cb16e2ecbc9024a511)))))
(br 116
(br 94
(k 7 22 0x1515b4759532c22e46118e47c519451812a223e8e91b272949352d21912a23089316e59cb090726228ca19495d41761886116e4ec548499465444a4af2b21e6988859d6b28eb4a49b8b0a8a464a18bf25e40c2ed1f24e5a49c846a360c447830a221072ec5f8cf1ae4084f8ba90a28852aa223a33ca311b31cd9)
(k 9 34 0x9ba8a614a588586919695835c812323cd2f2061d68d9111454c45159508131c2049b0d7236678658bf16eba8698670b65d43489f146214a5851b026244b87f18e40d1f0b749c2dc4a4eb05646c8186924e3880ac4b8bf1450f4810d25644389b30231c8d9030826c83acdb23241c558bb12733c40c7116e5a4af2a217e1070f64e8932765a48d8cb47c46ca31b21fc0c447d0309d36ca89760cf23e5b4d719649d111470b7364eb0393bc2048c9071362d21c84d8c6408c08420c449d852eca994332a4d4ba8a3362544478518e21fc4289342c364678932ea124d887f0821a61fc498cf2564bc938d927413a47cbf0c42748f09d4346911f4c41b25d8a205f2746787f12654442931222558758ef206578104b1b0252c519272a2236658af16e9494a0e25143644111b4a49a8ab4e419e42c712621442c8390af3644091a0d95149d89b19650c79832cd94748d8a32063bc2949397e0c2a488505f8b72949d8531461ac7984523a0e4778621360c44287f2062bc778f310e4742e8a308a3882fd034c4b28364365452a64348d89b34c518cb0fe40c429491de36c558af3ac23e8190726e33c514db1e63bc5152f0a5084514250ba594308af081a32758778eb4c41368d834d795151d26a28a474188eb0e459430a72137232a2861072654d69a9312614d09351b64bcd889d2c6215272eca904988128c558210321a63087590b1a4639270922a42f23089591b604938490a95a4bb07127c1c442cdb25250c979271525a45b89f274156a28fe05ba8a3ac938c714640c8d9026c855a7216909da0e40c548ef2dac0a3e2ecb092b1073640f4772524e4a508197e5a4a592704228cb08bb0ca1dc308ab18e3ad310a296e4acba8650f6204498550722fcd88c71de1841b24f9e623e578db144b9))
(br 108
(br 94
(k 9 29 0x8a8c247c8d85941ca48b2a323329b85116138c948b8b7a4ac66559115122564411952b29d8cca3a5b42ea0e38c958d71615543485916627c3cc911720922887b1614642448f2524742dd1f514232a286214626c529020ba4acb291f5a44642eb021192945b8a322a56449a421072e4b496d2b255cb888f96d2d26b5892421a81651f54426e5b82a53746c2dce330a256b089f0b711b4dd150f31214ac428ba1e6a487b12b0533dc5b95f1ce3cc578cf0fe40ca31375c42145b90e1154dca89693126448e94955c35c8f0684b94ecab82ea8a5246ba3e1494ec9089b082152b392b15e3cc3cc4d96e34c164e30611c6214249720a54ec2498b1c62dc1885d136234aab4e256b0885aca83aea2c210e26dc111e27c578615072563828e9721369489791b454a882ca320758d31e61ecb91444388d2a258449051a5630a8cb2210e5482bd2b20e4dc8ca4213e2944d8a90ba3485188f0ce5845489f0c53917b26e3ac5789f11923c484819c646c465390e364511)
(br 92
(k 8 24 0x24c1d4af26e3ccb716c8f08f294718bb06116e3d85b8529c8478ce1142c88c9072b20ea2dc9d9ce1ec0f4a525642c069460931e6308d20c21c84990247c3cc1261ec6108a5b8af25c21c5781e96e0648f9661c63dc5f8e71e63ac2dc8115e2cc228a32a41d64788388f0f60be5192b29428ce702896e79851a2a2484fcf35d46b8bb2aa514b685524e34c7590b1843f91b08a0b71843d94a2cc11ca3484166a293a08e8eb31242ca323e23c8a89c8aa1ec42cf324e2324e929144338970521c60324bac22a49093e0f628c549220c71a6474a52f61ae9c955206194298770772ec5f89d1522cc519651e611485)
(k 9 30 0x821448c87711e644eb2dc4b8310d21d43accb2062c89f10726e7984299e31c33caf08726c1a632ceb23e58c678c72aa35c812b2155444ca95123231ce2a4e13ea2985028c4784f0ba38c1a85709210a4e8a21fc578670f61ae8888d87b1041645b2cc1049b0c70f68385788d28642c95861136658810e7216214838739070ee33c1d88110749d1b13b17430a5b51b6544dceb15e2162152912713941c4098e15e2529c9c603f8c240d7925647cec851252464b495133228cc8881474164c891f0a22723d881514bb05da3231e32c32c631363dc4fa0e13a5989d94626e41c978f713e1765148e8a313a2cc4fa3e2bcac9c60cf4647b92b30a2bc6b88f11a0e341c478b21c694818d0749cc8a721761884b8b789238c810e344442c8d92b39c41c6b82caaa7596e52849a9207b4e41d8bf0ca08546c27c8599613e5f88220eac85291e28c27c6792b1967982eca562427ce311b10721c9494526e08f4e40c252aea564e306991e4aca191d18c28a5d45d23a7982087212e4f89d0d3214228a32dc464a484512a1885285b99e0f6658f3292114739660699d640cac89228c184350b732c2dd2b1ce26c67839204a90e72444644f92f25235c25c3913b11e42c46432d0712e23c31902444a989314612b204eb1750c442c8388221628c83a6e216b686595e0c27b92906128a1075144ad392ec1895938ca51990925f82ead22445d4f316645561)))
(br 176
(k 8 31 0xbab322f42f49485e89f2ca5b85b0e20a23f8290924dc3ac9497a17e8187991e126429469c8438850921083f85b1a6214671b60a2988bb0c204519a4987b92b04d41cb723a21420e4dc8c931454bd0f749c23cdb1155a423c4f8925782765b8930e25e4d492910ab295926a2522696904536c9d06125c41c3f8490ce1ec1dc8f28a55810a8caae04293a8c8f74ec8e9b506126abc8751554a4184bd12b5a4215312944a4288a309a3cc465990e423c464971265a46689f1461c459466a522060c90209d9566c4b59470bd15e4ecdb1075145d56316524c59a32034154850bd1c4d498908386acc9691156d4d089d244b9058c6698532a4749d95936251c24887464124309b6214464bd2e4b696952446895)
(br 92
(br 156
(k 8 22 0x2bc49c8c9e62f420e59461475a32498a19671473acb70a9a0e8d875a6e286aaa2a1212dcb30c70933345193710a7389314c3286912b1444793724e474b291b28e27ca2a5216e9a83cc932ec24c5991b13e3cc8185197e1ac6987f0932ec16e4989f1ce1463f8bb21c3dc31c930a2094bd12c1fc4f952092558288518e22cc55875a8e40c938d326a1dc549192942b2c294523a4a4aa83fa6e15e958cd0c716e598798ce2ec474a50bd40c54883a362ace30f711e40c12c5da3634c8a89d8eb3cc2bc2f4d32dc34ce305f9e6bd847a8a14a2ec94871a5e14a5b92731c11b21ca52a461)
(br 134
(k 5 18 0x11b5b48194b2ae524ac91d17642c4281e6c0a322ecaca8a5a461521085554bc94712f4a43dd65)
(k 9 25 0x127090a2a8f842a3240c47d0b0ea68449dc51894bc8e88fa6a5b413a79a8a0a5625790bd09d46c798ef2068a92723642c3cc4c4e347c555a926e22a4d51909a9e6e291d2f20ea38d6d1290f34dd851c440c8f88a9e64dc939c523a6b4b688ca3623659c91214214288812523283082290a2447711c2da8c98517a4dca19a929230a2dd1528e1c6ac9b52d25e50711910b1527149b8911ce2fc624528e71ae518979d62cc6d9272061b640c5e9e6122654b6a0e51c7127c13a2380a2524740bd2dd291c4c29991a1124214a31292aa8d90702bec0b62514e299932a0e4a4b422148e8811224bca1a3256416e8f88fa3642c9b92f286262cc907292464a39591224e8ccaf21e62628f93b30a4a44ed2726e4742b290a0e51c408948855ac4a51b25e8a9ee12727c9081e8e206a4c4610308518e25e92124e41c3a96d2165252f08712128c4925605fb4e3cc471b6334850839b642ca48e72564e8bc94923e36c718f3262624668a93dc3dc55d1f25e27c8381c52110747d8130a5b816e8f9553cc3cd632562427b90323a54c45549216c8893871a3e1b64789094661424d0713740c9587991511e2cc5b9311b62f4f704e92e2150b50c2927b8c58f747ca18b6b224ac3cce32d22f51b10b05115627c24a2a2cc6d92b20616e34ed0a3613e3482489f17e4bc668db2367188191b11b21658c598d324e4ac759036444887727436c47da12142a41026d92f6842043486da0e5589f07727436c979ce56438c8592b2366544544d2dcf70a50db3328a8d709d13e204431a60518a28a8852454309d86a21c958e326e2cc859430f7274128db3cc4541d41e697a2a38c549461a430879a16bda32ba8c085ac27c9311b39c5b8409d61a6858838bf36c2ace3030902638388d28c8245315641c4ab8c70f62a4a395921438cbd12f5a43cc5ccb75e57505fa6217e8f90b28a4aca49694a565)))
(k 9 32 0x9b0ab97b1de349a128a40c7996322a5c423d651849d93513e2cc6689b8af081a8ac09271ee4744d84799a5241b667aca15ebd90b1d60bf184678820824ec718cd0d28a87587f2cc514d35d42fc8508387b2b23cc188af26a0b4668b75d49d1651145e81a5392e2334d893129236cc08c096e0d2ca83513930a2e8b31553cc6c4850b72aa2aa9c8822562726042f48fa6246db119a38d650db2564748c841062a2a5211d4e4475315a4518718ba8cd0ea544454b385f27651c839525144f97e1341c89321634c669511ae33c3a9562ea4e9894644696918e4882f2528e723e27c8587b1462cc498db1a631cc495122a8c89d0ea1524292a0bf1464e8d719a2144789511a2885e80c25492226c4e8a3464b48698612dc948951072948e8cd36235c5d8cb18e40833c39c4accb25e49c38d1f22a2864e57111f196aaa5217eba9a906909ba5240c9d865a4e9c84523e4c440af20695142958522a554738a362408a8a90a11d6048c9691d628cdb0d8a5228d0b06d82b96e295292cc16e32c9c95e28c8593b122b28b2915216698cd021ce323622a4288f24e4c42bd650eb16c16c9b232948d32ea5e95224c269510ea16e4a44b8db27634c658af0cb1ec23242ca926c51818ca908c9527593e1022ea41c6594a184a8a4e334498751ae1449d18e38921))))))))
(br 153
(br 48
(br 77
(br 103
(k 9 26 0xa14acc91c47793908e5885095a23c7b8a518e2ac3249c94541c2ac8908f4646c841cb134c2c4509221425e88988995648c6c8810ab226588839925cc7788997a748be95132620e668d323a284b980da265d8868c913916d444a08c70f27491913a2324888eaf2226528938bb16e4846c91e5244e43bd1d122524a89422ea24e888712322245b91b335851311a62c4528a48cb15e7991b1412920e86917a232838478e9141464d9057a8223298a1a11e123535312362b45eae23242b4204f321a11d290af0fe254449454e4364a12a44280ee2a51311120e638d32462627993f07f43c9495723622266aca20ea98878f32dc44cef0ef28aa08669293dc43cd914a2621d23ccbe91b2a4668c910d262294658a9256508749a68e8578f320e5147b8cd234930bb19221423858a92224498bd15211e6585d9d22ae6d85884721a8787496e19a4c4f70d32ce53c5b90f1ee6c97e28a57c4792929649c5f88797b4dc4348790759c43cc1a2604f0aeb390f34c2ca525a30fe85879866a0e7187bae62928d84dc889e642caf9732261264c50f1ee34d3f0bf176504a38cb29649caf90b23626e8eaae1ee41ca29272965cc8e95f21e42d2b0b72264dc859731193dc698e336d43)
(br 91
(k 8 30 0x14a31c229c12ca29e8e9912622bd390422b4084989721723886c850ae242c8785d11a3c8b8ba21724e898971464368950d90d915e9093f21e5e8274393a42aa98838ae23a43690b4a45c55113f1263cc578db1de4c45689d1d627e2bc46cc713a42c718db07217c7784e94a13a3d97210a658955040bda826c96515a5c875a623bca288d1d22f4504bb0bd1b44a8db07727423ccb017d432aa23ca55c43a50f2a24084c4cb0a131c294d90a1595110bb07b2bc8888d24e43cb1049943114b292921e21e408af0f22621729496236c368778eb1dc1298519666808a8c95b0b915c3dccd0d946c4647b13a294879512e2429450da2347491112a24e5897e162252668b91295142ca5c8b115e9c85c8af4f43345ca3214254490919474c9)
(br 95
(k 8 29 0x50c908752a24645483f2ee4c4939110f6334648b38cb31e4fceb063a46a98319724e4648a93ac9484287e232485470ba192639972f6544938639274442a46b10729e958839961d6989562a241ca288d17a4ac499310eb49c589d22228183dc888cb11e5ec7b0eb18d5f0939d640cafa262a63dd0f09316241c669a61522c4839de22213a244b687b28a324e91524845c8478e922451c989264e44c4888b944cdb0d890754c7786716d1394c50d10d53c54529236222325370eb26241c2f9191524885d8a91b141ca513758c272989ee16210a648a52061de4996314711c64c8185f14a574588af2722a4f708541c2946d8ab1ee1d4448921125e9720d25d4ce9291ee3a42945d8be32c5ea8a1261d25895d1922947b90320e87842849a525c4449212a241c4897515132446911334f3)
(k 9 29 0x3240e9324bb3bc409270588c93bccd29657c34d7310719291864aca1492e50f0b92e63d8ab94a1e68886492740c3185d91a216334588932ac17653c9b90f41c649b210a3344495114251c908668ee1749c89d20e2a4589ee0f31d22e4839de444bd0a993f28223458a0e2f44dcef17240c6c87b23634c879c616d23c4490b11a294649432a22ac93921272464748d317a6d8558bd10a2743c87717646414a479b241c888e91926581fc7b11e588770ba25434919129324f315612a2ad2708e9313cc318a90ba1b44a8a14e446841cd32525e883a2620e888c92ee544ab2724c48e92b0ca11e3a4989192e4b983a4b934c1f90d2464a4af8573ac4e5370f31d68185e87726e44c938a122218c2e88d19a568909ee1e62c4838d30b123c2e91138c17a8391911e3a4889711422346493724e44c558953644743acc9262334cb07b0c949c2a4f70b9242464cd1a62f414234c7b2b43a48d0ea26e3dc44ccb50c1272745e8752da4649f98529e64a2222a2745c8ad1a6338eb14f0ad3dc930b917a719b61de28e699772e659c5e8e30f341c959032262b4759371965d95e0c92142269f8b92461724785592353d070c93bc8795f0d917619c5d43ad0b3246987b86757c2ad1121e8d8324851ee57c718499723bc8790b51c57c758c914f41c988951c63bd390c917438c838f62625047112114a2e4ad1112263aca38d31c62b4af050a0e5c4a089c8d61d68888895a20e3250b1394c4bd0559b20eca09311d64a48c88132c1a641ca088119232c5096d2ac5e8bb1112be44c7799126213a8c97b19634c931b2748748c91132ac5c86b0fe55c5296d17a09443c5c9130f6294908c924c444e32321269c84e84ea1e9385099615a7b90b36cc7))))
(br 73
(br 117
(k 8 28 0x25e65935464988891d24345c863256af84f495abe3f95320642c32cf30c71ac588959032bc4acdb0b3abe4651312f2ecad93f13929a44c6d8af32e2e448921142444214d90cd2c4a883b9762269a90b39c15e358e90e716e478b625e16e3dc5d91e918504988b72a25346d8a7a36478668be11e8885d15a2ec5e83b9d212a6395619a2e4d309f96e15e325190b92a42a55b11a1563f8bd0ab2967b8a5a5608c2ec7708d11e1565b98e16e09e63a6a0b1324508231b24adaf0af26a2dc47ae619231c6b05291ea886399613a484528d91525243585c98e2f42bc912221b458951196698654d32a61dc488ab1425448895522632c5d8be2361b28c95322223c4e87f1222ac9a95139d07063972174349032921fc9c8324e925e4e4bb0c92bc468910d61dc334a90c72f44bca79421d2448b9a0e1626989508f29434c5e8bb2b4ef)
(br 102
(k 8 25 0x47a62252a187992355c33d412b4ba8710ee2ce40d1f0b9534635130b70e72827997e28a5d4588795246388e91346c2152f08f0e22dd111112444443889496e2044884e8b92fcc90711114a5511492242ea4bc5b89d06d8d25490d504488228e20ea888478ba11e3c8a51123243dc5baa28c8524ab1111ce5d9310e22a45c9420773cc27677a8e444a791b18e36c256b19ce1de858b712b474988b6a329084a4479ce1b43c91f21e5d4464b729a214a892107f444448bb17e31ccb)
(k 9 31 0x284bb1962349087b1de1746989d10a2448c8659112fc324710c92f42fd290cb1e44a86391e122a284ec85224a50a10f32ac5e53b0e234c8788f17e6c85f91308e19c258bb27243c7b8ef11e514bc92125232c4495a1964ec64864a26284569521211b25286c8e744ca78d321e4ec7b88f0912625247b8952f24849c9291765144497e2f85f9d21223cc838f70f2284858671b223c5d8e71562f4245132c412a2f4a51a62ec63848a363a4588ef4745b833d1308990f2a640c778bb4c4169d25f45b82385720e5b41908518e444d08b74ec11e548e21d4648638bf294294d90a554431cbd0c91542949d8bd15644883a4211a1764785f9a641c898bd16e588888b114a2f4a68631522b4544c919e48874a3a578c8842c370bf0bf2b44487102d97e3f89d23e2f85f9eea2858afa1762587521e1453dcb703f962a782c54f1b643c7794734c5045298e16e53c448ad0d623caf14f0d31221ec5d96222442a9217e89836cc7139684a1085855a0ea78db11d39c53cc723e3cc5d8ef48428e7787b25e47c818ab13f36c8590f23619c8388d98e18e508f710f2dc2bc5f886a422dc8591b1562846d90f14c4bc878f720eb9840d190f33bc858d616289a7607390a3265687b2fc244710bf59c918a90fe23c3388f9b61de3a53b1421e655879a7e1b68794d16e16e21e47d1521a54c559232de4ec2f94b1764e4b39a61232dcf70e744c36cc74c4b9)))
(br 71
(br 117
(k 9 29 0x15a2ec5f9b617e9f95312a18e508e929e49c83889a5e0c6778430bf2941ec44c839923bcaf0e923414a5c85c97e4a4889ce21639cd912f17e52c238cd0a539cb105f9ce53ca687b1d249c978ef216818888af1ce50cb585fa065fc3b85fa7e19a7b8578bb1222945c8a90c94643b92f27ebb8472160f6af8739b252ca785f9b649cf30bf06d97e5d8af3161b68a8b125e26ea790b1ee3bd2314908894a3d90329e50c779072e652c579c617e17e7b8e706d97e8985da06063325070bb0db2fcb903d97e938528b13342ece31de48c8588d16c2946c9a62724a44a5451b22bc2a9212222942fc5da4628a778284a538c444cd0a28c6334484bb11c2b4298431ce59c9e97324638c639ee15214a6c8c91741ec48cb91233345d8d34c43a46c8cd172a78a78af142444738f736cb703dd19324a09272625449c87195a3a410d730c9444324b711a2a4294d303192929a6493f2a22dcaf19d05b9725c45089115e2da64a6e254588a4a9a38c869111d26c842c889928981413653715e4bc8382515a53c509312e4589ce1412dc5d8408ea59c4483a922262b889c962324295110bb544214888c911a668674a4a5e718a096d292545212fc334748bb1c64fc7992f29a2bc85a061371ee298a915168c2fce71a66d95613112f13ca913a2ec13caf1773dc4bc3b09794a4c4770a95041523d91a1524a4e718e1ce898469d240ccb)
(br 102
(k 8 23 0xcf3cc33c33cf30ad3bc2e97643c2dce705595a818128ca1de3b873a9e0f65f8559221e68d913056a922345c8b736c524d3063192164428a515a1fc50ca10f21c4408910ee34c7b8c717e7181a4c914a234890cf10217233d491921c4a91070bf1527194316e5048d8919b631c2ac579a61922dc9d05d156568488838d31b65047395688848a061722b4bb4642c5071b6434718552ec2c4af21e1627b8579721b673841cb9222324a495603b3255105d20e3dc899033bc284c714346c2c4798889925b8559a61312e49097e464324509122521311023d95a1c6588a49922245083497241ca95e44c45c4711765443a88d242214a691118e204cb)
(k 9 38 0x19d2521c64897e42c228b129248432c5f9b2122888e90e341cbe81d071544364750a923441c5452732436864865a4e428898cb43c77849c8997e32ce713121e1fc5896e17e2dca492110a3a43a4b12543a4659422ce4a47b8b709651487949242444748c936c2dc548b1274674938cf2162248994d09a1dc428e92ca36c3a95124252488865956698428a49921c64e8529522347785f99614a6d8489a6284690bf196156588aa0cb2dc298651de1b44491b10a1a47489513a3dc508b121e40c5f0f21a61ecc7049cab1525f4878ef2161528984e9a6294911421e42a4890b138cbc88d2722dc909292b418c3a8a50fe224a49571ce3dc4890b1b207997e7b94122a36c2fd0721655898a2617e1b239ca52a436479a061e66485b94217e589721b6324898d9050992639031a65d85b8ab2da17e49c878f31372dc778464cb3dc4a4e32421d5312a244438c1a4db28444c4c47196e63848469224232989133065449088918e444a50db1724442fcab2440aa5b8b90f32ac509b22261e6658c71de6486982e89794a1a41d85b992234cb1221565c93f2a61e632c6c96724249c8891f21e44c698e32fc445030e318c638989112924849c8f72322ac948558d354cdb53c2aca887114a12caf8b928640c9386b2961c641cbb1de2dcb107997e17e6d8b739caf)))
(br 63
(k 9 33 0xb723e38cbd232324799131d21ee48847cb731c67867a2214c2e4272759921c4818f315a1a43c9492a244c5e8910719d649c2990f2061e48f9134442dcdb0ab3a4294cf0c9224a10d32c4224a90d3254284648a52522342e8530e2224cd1de648b72a25042c9952625247791f1ce292234cd28a21a5889c8be1d63491b085474948e90f2204328738c92248c86392a1d22c5130bd2a4224569072264c4548d31623a4b90669422349491312a464548e933cbb17924e31c8d90d26a4f4a28eb15215122a33c2ca3236c448a29920f66685317a488838a9524215391a619a5d82ac528d319a5e4b19450922ec318c710a8c95a1224a8b71392222dc3587b156324444692c4152989392342048885691a94875848a2a4a4678d317a324938bb16e7485888a1752245689548438c54c5d90d23e40c6990f22641c71929129224a50e236c53c89a363a43a4b1089324244a92e4bf0a911b284444ab1a6254cb05fada4444a93904a9e6285310ba4745b817e7491a1d4919030ca444cb0cf1963b865afa156a98678d21c4358468ab1ee1ac3b87116e194be95336c1ac548db294568889c60a54e48902485d272134328892348e86d0e2294228db0d6484888e94a415a508cb31c294d307495a4848897a05d91528549162544948890ea1dc1a85d2822dc3899a08d19e8899508e32c4e5211a62226691d0ba2943288917e144a08bd0d22549490a12a2b4669114641ec2ac7990a2dc748710ab4445e86d98e4a4588a932420e6497221e324759372263bc7392f20e18c3286d9ee20e678b11112f43b8950e92e41ecad11134c444e3244af)
(br 61
(k 9 32 0xcb2dc294e319a43c32ce70b614c818f3222077284c90b736c3285c8d3196568f70761448505c90a5e82b4811a4274e90e7172448b10cd2a41b2658650aa2f4748c71124685288d0ef1192e5230c75948685d1ee0be31ccb0a534c25e3b91236ceb0c91d28982825c9310821942f8cd0ba428e72ca32c5e9490d24444e48922a2c4228711d23dc6c86d0892a4bf08917e10c878f71a638c63919162678739131961c65f8a926234c34c8d0da232668508d21426786693a31c74810a5f90720617c698a9294508e319a5c9560a60cc7b9310d620e918e31e642c739130c65ec6990318e28491044890972474c91ce36c2f86523231c988ad1962ac2e4d30ef2944345517a1c46c8949521d2a0856a221723cc5583897a17c2e4e90a92626785c95a1ee33cc7244244869111b21c4638a0939294569292622145c8cd176114329212fc2fc2f962142324b70e91122a6508cd0a14843dc699291e6588749073bc81858891142888ad234af)
(k 9 32 0x192364748b71192e4718cb14225449c649111965291d09114a474718bb23634c858cd58c364508b91d22dc718cb2169d85c85b94a9784b0911622844a8b71762f86c8e919241c8e85f845176284b912a34c718cb19c17c698e719a2e46588944c2446d08522232c19d271722dcaf0579121287990714a4e43491d226254578a119a5489883a9d6114668bd19243c858bb0ae2b4078411961742889509e17c3425c8c90d632c8e8d90ba1b46698528a2d8a91d210c1763185f92a33cd580b04a43c4885087492255cdb0bf19233c5c8b607516ccb0b71923585c97a05d3242e469224af03a4bb16e5796215238c4e8450d20fc6d85721646c668b910a2f4449a617a2dc2dcb10952ec53ccf0db17a8988e9964d48585e8b728242c2f83f0ea7583491246c738cd14c1b22e4a50ba2c42f8cd1e43642f8d3176334888ad16232c549512623a4648952045b94213c8d91327e33c85951115444a29312920ba8c9410d21b24a857951262444cb0d917c9a8bd15a3a43a4448a52740854bc9a9650d26497e12a698839620951b21d2a082526a5790b1d6274328a117a324a90528bf176d08490a62b4348509922c4838e90be34c549720b91e65f86916e31c8a8e322241c5e91d1b242c899351963243a4891a633c294952a22c454902262464cd2ac77))))))
(br 117
(br 71
(k 9 31 0x930bf364888a11625458f34e68c2fd2f2ac3d83dc57a6e9185f8c155c7188c8a122224ccd063d072425587b26e12f4fcf32ec15a304548690c11b441cbb0c12bc55d232ac771a750c1823dc2792363d270bf40c5b412d07142544d399b20609d41cf329626c2fd572460ab3648191515e12c9187b4dc3dc5f8a11263cc8199a17e7189b9760b941c7b8bb49d530176499533050715a174279270ee4bc7984b24640d0b06c9ee09652d6b2865644687bae640c1393715e2222e96626e778d318e25e2cc7b89795e13742c5d91131c166858c62ae2384d8ef48c4dd731c61623dcbf0671572fc4bd2707e1dc9184f34e10726caf16609642c9397327241c304672ae1ecd38573dcab07f15e2a48890b13620e5d8b2a4e50cf332421663864aae0bb55cef10b49c798d357c46c4844651b0fcab99b13748c4699709b18e8589bb4e09c2b8bb1a6176af9131d23cca18468a91021ec3b8c132e31cc987f2fc8191136c1ee6095f2164bc654db0a1274698609b20d942c939760af0f2254918d3154778b31b631c770af1761d48a92f246284889621d22a4f317e13a1b4939111664bc2c8a928a1e44a99213a284ca8590aa504408c11e64bc2047715a2ac549720aa6542a48d0ca2ac1ecb11922585f8d91922e82c5111de2fc9b8c11311dca19070933cccd2dc214122558af1521fc429821624a84f0d61ec818588b32fc0b12fcab1ee1a42588d12a454498890f61b43c87f2062a42f90217e2bc59949172454ad0469825085d11312646c258a112250c8191122a2cc859b62322b4c70154c1564364b918e3dc4853128a36cb70750a92fc5b8790fe50c818631261acf30a91ee2264985b98e22a5f889334e7)
(br 63
(k 8 26 0x20e27e5f8f72bc3b8bd3cc509132563bc6390309638c2fca3a460bf3cccb2e62622be959191d21648684717640c2f95b1e644c3a4ef20e4bc931470ce1ee51cf31c64bc918cb0ee2d831c7b1769381826395319638c7b0c623426cbb20e50458a6e22a2f4638cd34c18e5353721a44ca192720653c79a1626a216499660b92a649c3b92323a2545f8bb2161ecc711a3cc5489f95e0472e64d85b2467b91b00f9ee599b616252415d39172504498cd1b61765085fa320ee659110cb4a428448a3617a24cc739c24c3a49d21639c4684e9a64a4548408e746464864a3a15232ccd0a13045947397218e2ec568a92f413a41d3717234c3dd5f1b6258654859372ccb108693a13a3b8932bc32c234a117a2bc2e8e70cd2046b091a6e34ce30a90cb274bf0b998231c738838a11ce9b8b32be48c7182f97e1c6648d312b18e324cb254b7)
(br 59
(k 8 29 0x6c8349d25f84998217e9389f9a641c304f71de12c2547384097e13c858e30ea6384e9b615a5e88504085922a38cbf1542dcc90c933448c2b46c8c94bccb1565f8e7126304b68411ee2142fc690aa3342fcbd1b641c254cb1921d29784bc8110a2784e9de13a24c668bd31c334608ea42d4f09313a27649ce91c631c6c8c92cc0e21445984f1022a4931822fcb907b9561ce5d91215a31c4e9221560d92ec2ecc12069f855a5e182214b90ab49c24c5999a1766488881fa4e638499b62263d9420bf36c474b70b71524544e91a16e9785b9b22f42625b9c61ee41c5e8c91c611a5f8d326a5045c9560ab3045e8db224af)
(br 61
(k 7 26 0xb10ae2ac2389b12a2b48d90b1422ec9182ac5d83a98e68d070b12f4bf0ef57c1c44d88398e224cb95f15a4bc2f8a13dc31d730c90bf2ad270ab176224588a11531d23242595e42d370f350c3dce306495e2f48585b1564ec978e31522342a4950af2846c8bf2dc2a4468af39c1de8392325e3cc2f4ad0be2843594b1ce4987390b44c2eccb09b16e2b4b784f1ce2744484ea2611c85839cbf2ec499b61ce4dd03)
(k 9 27 0x6d9ee3cc658bb1a641c5585b24e0d9162648711221569186d06b2f4a897e15e2145f0b12dcab1d23cc5b8ad19a304364c90f340c508cb1a605d2dcbb0818d93cc6b0b11b27b8c985d96e5e8558348750ae2e4428be1acc708897e3045e85f16e6d85f8b120632c508b71768e90216e2846c86c9ee5242e903196244a986920e214648f21564485b8c1122224839413bc2f46c8a90d252448885206224af8630b73bd0b0c70558b115c318c10e22ccbf1075042ad2707113c41c5f06c97e2cc508cb2be7b8559b63bc8584297a1925b8890f2339360bd13c13c338d9285110d217c9a9191b61444d8ea16e6485b96216e5681e4b71ce2b4cd0b73043649d0792a419c74a261721d2639220f2102274889232363cc2f8912269f92f15a1f841cb71b618e338d609b156278e70be42813a6c8cb2dc5e8c71923887489c9621a42e86715240ca488517a2ec4889520e2b4ef12305f0b12e4ef15632c571130559821d464afa1822f8d90c12449f93509b444798e90ad4bc2148c8bd1d24d448a0e17a9d8a09de0e2a884e96e2c4af0af10d2ec648bd1d226c77859102334508cb2249305b8a115e44c2e9032362145689326c6583046c9360fc26caf23638c659ee0b12dcef09b3a4888bf3643c94f1224545483592a16413ce910d5ac2a4f712b2842bd132763bc8d890a16126448cb41c17e579b6122274668bb20e0865f83a89232c4a8890db1ee2c4888ab1a61ac6d0932a43c8ae10724c364608851a618c489071231e6578ab0f736c364a11072ae8891b26c670599269782c46693616eaf8db1122a4508bb1965bc7792f49c122498af39c8d)))))
(br 102
(br 100
(k 9 30 0x3d962578ea18c9b2961ac8a9e616c8c8770f347c8e85b89b91115e2525b9153cc4dca12ec9d88193e20655c8f85b2769182dcef2cc558799c620647cdb057a06518464db2763bc60a261b64dd0b0db2863bc858949e68785d8a30ae8d828c799491425d87f15e46c8790b20650c59a5e22640c5d885139284214cf1522045c89d11e4bc50c2c4cf0f61dc4494b27647c958a19b6244f30ef2fc3ccb70f32ac85a4e15e2c43186b2e62e426cbf29615e5582ac9b0f25543b94b53c9d857a4e1c67783b96e1e69584eca344c6082d8579214dc2852f17e2ac8c85d0a111e8884796e4ec408799825d879a1611e42c3da3622233d0f41c2e4214a10f24c44089391e46c3888892213541d190fe23228ce304ea5e778878b92dc2850b31c14224d391534c4a689c9122e46385d0e211e5b85d4f32fc2a447cb72cc17e7991920e4285c89c91e948938bf2b647c9594d1392cc57d4320e252798b11de13e5b90b1526085f84789e4ec284c746cf7)
(br 96
(k 9 27 0x10f1e61374a4b49191725d93e24c26c4993b14647c5996e13723e2dc8193e2845791917217e2bc4991f2324ac75146ab88791e15e5591b03193f0ee5f9732762b48f9190ab4ac43caf8af32c5088f0bf46c24ca191f27c5649ba0608d2dcb30f3246a9827d191222841143a8989025c8490b22723488da3e172284790392a42cc10a4d95e16c9d92b4a4544549192864785796e6d9ee05088f37e5794f27e474db23e8980b915e7993e1fc3c8ad10a23cbb1463dcef05993e4ac5b8ef15643d0b05089b0f22e4f316e2a48c89122646c4784f8349766585d9de28c9185ba161fd0713919615e4d823e9b97653c54877a524ac7b8cb3cc2bd1323615e4790311b43c26e5da0e23247c9190b21e0dc8993f2062ec9314644847ca59e648c9593b15a12659879a06252b48aba261ee8591b0f31768383ca222acb10b197e4ec7985f20e52c3ccab0ee2848d889057956484ef112316838771424d48893e40c4dca3236464958ad0f21e6499761563ccf706b2868585784493e2ac3b9621de2fc578ab11a164508f617e204b4a3e1522fcb711315627c3f88924249ca98f721e5647784b16e15e8191e20615e4a49a8a122a43c81a263dc55855a561dc8d90b0772ec27c47a3e21e47ca30af4ec47cb736c26e0d69493e11c4284095a1c44d4bf07613e2f8f709f24c2a4770ae0ee8d82c956156958a132ce7)
(br 88
(k 8 31 0x1391c6a1a0e888772be42c6983b9de0c6348470ae49c4907f48c1281fc650e4a889103b13948ca1912083a8649c1c9311a61c4568b30ee2489f11242c348ef122b78838e34d4674aa9020f30f31c6478b31222351123634c9d91f2163bc7908929e4eca8852d071034445684755c34d430ab4e4a2ad227226a578a321649c918799562cc1fcd32e41943f9111022362243f879262478910a32262ac489727380945ed432ec8f92314634c5990b1ce5b822446a722882dcb911e1ce8985b8ee1de91873a3e2a68889b2162ac8d90316649824d39286524978ad23e42ca891b3dc2ec888a30cf26c8582ecad2721b44689b0f22249191324c42cab0932cc8d8779a60767189c8e73dc0ae798ef0a339c7b83a96e274af08993628ca48e323642c7b8559ce2cc1767395a24827c9b9122cc3c93117228a5203cd9d1949d96528698831292244738510ef1ce3c8771232243492f23641ca9)
(k 9 32 0x8f03487391a24cbb1152bc1fc3908d215110850695957106913419e498f20d26384e4a196f1ee48c1291a24c3ca62286408445430f24e8136595372ec8e85da6227e9589d08111a679230e736c39ca32061963c89308542c2bce30e743c7b88885589f204c75640390394e4bb15e88aa21ce49c3c89b1391fc1290b2b408a678f718e59838d110392fc7984d8f22225985591a488489190691142887510228c7116e4a406596e46c858f724cad2042b53b165504579192920742089891a1642049d4a42322e8692922344d8411e407b1261acad4a4348a21261a83f9221223b8488420d626c2083129215c558590ee1ec4686912424c7120e2524c53929a284a906d53909a4341c87b1029094913a5d4134ad10a174388512a23dc3a8911264648901c87124c698e30ea5047b82118e2cc1a4a11362424e8890f714624263838a8243cdb09393714641c4d88f18e9089d2ea1125694127c3f85589f1421fc388114db26aa08820ea5b8a095212f0852ad211423dc838b713e5d42ac5b8f7112594818e72265689b9524085688129a2887908d88f504910ba92238c5d8ab10a1fc5483111e28443d69085276594549151c61fc638e714227c81087ad2504a69652b45d456885524534510b74640842b4514e4226738ab28c3cc548b70422743c8a30ea524578350f30c5294c4b9))))
(br 87
(br 152
(br 63
(k 8 23 0x56a527991f2062564e87991a44c44c9f1421926586594d2862b4888e9226235372de31c43cb71a616e718b58f70f31d2948598c640c9f887a2654cb78c71a61967199e1de3047b8d312b2dcb908693f25240c5e8a93cc7496f26e2e45b91314634cb10b71031ec6b12b39c1e69488f20617e9b92b23e44c6985f9c61ce5c8a38f32de4ac5b91f2be64976192284a9949172454748c72722ec1d4950512a44345d05493a1d52909d09d2843a88a2f42a48691a2262526094d24223c5992b29e4448f8bd19228c5b9235bc4fc638b738cdb)
(br 61
(k 8 23 0x1ac6490a2343688f0cf1e61dc5e88f1a43886392621a278799221d433c64854996244639ee26e36cb79420bf3ccb90f319636cb79131de6084e8310ca154388c70933045e9110c13a44786d0ea1e8498a91ee7388796d0b757ca1863b3a4647793b14239c5584e9e633a5c9274542145084f0d6274598c90db2dc698bd1962b43dc7399e9083cd7f1de2b4358bd16624c67aa61ce1ce2848d11324c5587989346439ccf19613e6987796e5d83ccbf33a3dc508cf2de47cb99131d24dc5b9621921923dc74a6e1b6868499620ae5e8bb16633c434cb13739d03)
(k 9 29 0x22a1827b8bb0a11d456491304244c908d3bc23cbf11131c6908f19424c3909121a2ac4f94638c284cf0f31924e8d30512dc33c234bf18e324e90e32f4c123ce724644c518b71ee38c698db18e33c304bd2a22ac1c86b0a2325290f320634c5b8c927611a558bb19e2f44f8a11220e4b105da6e2ac719291666583895a1e60d2245111462dc568c11d24a85643bcbb304918e71292dc304450721ac90949272144718cf08f284272304751d22dc1d4cf1a61365189f142588ad1922482ac434d316e588f70db2844345084d0d61b47787113e12428469304284a31661823dccb17a2b41823dcdb1de3cc6991e1d26381a48d1963bc698bd0e2718748c117a3cc9108f1de648ee182324348e917639c658b719e0d24a8648a212a2e93915a38c38cbd23a8c84a88d1b62cc4783d08a4345584a8d2174648a118239ca99290ca26c4995217a06b0c4499522464ec3583cc6d24c639820c14a50f0e933c268468bf18e2accc84d1461149d2a21d21c4490559d20ee4f86b12a2b4738bd10433c818498c70d660a2219e2344649322228ca88a217a31c9105d93e23c5e9c612624e558e30ee28c4d9490a20a4248cf2323a831cc128424c31c2b90d1d47789f17a1c4d085109238c4e94948433c1a4cb1261ac4a4bb0cb2ac3cc8f2d22ccb78c70c13bcc921439c3191527254c338a91ce2acf32fc599370853a4919130c93bc10a738bf24e23c5093740c3044e9b60ea328608ee31c698779032f4718648932c413a819232722843b8c916238c559461821ce5f8c71a638c6d8772b4182488ab0d23245d93915a2749f0a12dcb9)))
(br 142
(k 8 28 0x2522dc6d93d1422ec9b8e71de38c8983897e254358d30bf4bc1ee11a6c93d152509960b92fc5107110d4848509c9ee39c7790f206518658d92cc3cc9112347c2fc5b87133a38c5d8952f22ac8f8b32a216e65a322523641a8850da1a45587b0ee484548891663ccbd1211465448c8bd28647c899031223bc548b13242cc3b90d19626c21a9c9290cb29a1d45e92b1ce598a689229ea98b923221a798bf3dc91826cdb1ce2fd030e74fc3dcb71291262c45d8771925346c93f44c434a896947c4a50f3044a49f8bf2ae19277860a562449e93714221e898d309b9dea38779275045042456947c559d213628c5591321e32c698ef1c64bc6786d8d33a43289516e2f4c7)
(br 137
(k 8 28 0x15905c9ce3bc6930445559192254508a191a1566c9650b92c42e52f1a638c679514e4ca849c1726d8850db55c55cab39c49c9b11a5ec958bb2d631c9d8a19de43cc10a294823cb918e254304305292245089b19e21440cc928c0c626cdb0c11c4b282306a47c9e94d25e33ca88a12b43648a9350aa23486929159304d692f0e247ccb1595b4157225291561c4678c71c6112478ad1964e45c96525e3644e838ae21a51908f2864bca889b9b62848f95521a2c4a69220cf4e48c93513727286860a522e440cb297619e5e93b09355c978a889134c33cab0ab41c24c34d7131c34c285472c434c2c4c93bce90469422c46c856a322444e8a698e4bc464e71c6127196a68d3024a9a244e91822b46d865992364690e912254449a6a2322a2748c126aca833d591622b4468868aa2f464a5213729e564a5867af64ec97b5224c9a9512322f4649434e511)
(br 167
(k 9 24 0x79a224847387391e1528c8679d2156838e31a61262742849511e638648498a3956798b30c724e274db0a139c5446094d3dc39c749621353a4638a8992d08069496443a4d31c6292544939913649108f89a5541dce92ca6583a89d11e34c9a8d90ee2284f92314336c678ab25e32c65c869e627e2a50710d55441c7b95521e4459306da224848ca4e21a5345892f16633ca98bd26a32c9e95540c12679ade1623645487f38c1ee47cdb1a624e79816c22b7e2ad4b0bf4bc1565f9624784647798233c5f9072864ece75b44e423cb11b22b4a4a5211a17a478f719224c444748f320ea98778f34ac10cb71371dcaf87499e2e65f5430ab27c54c33d9b2cc31c698cf10727d8b094a4e41c7b92b5ec2dc7ba762ca6584e83f88f2845e88d1393dc1823f95238c234d91141ee608452764ace7324739371563dc638d316e33c718d912a6944e9212ca0d23046c8c91d25080c83b8d2548508b34ec32488aa232d790ef0c71a6838b71e6444658a89d2594738a90a5590799824644794b15634c718db08f48c304b30e943c6850d191362a485f9921591d41d4c913a5084e4a99ee2b49790707f38c41d15484b9)
(k 9 30 0x71a0e1427b8d30b31a6a588398e57c48d3712943c27d4d0a9a1e7489f8c11b64dc719760f3484a09de4848c92321e2a4dd8e92964f45092916e798799962528a8a310d36c698ab2a62921ac555070b15e4508b7146718a09232427b8b34ec4eca18b71d232c50cab90d2fe4fc719511d26d8ef1624445d8cf25ec98698e92e64ac5d91924236c359552be4dc5990d2521823a45992b141434ef28632c888cf25eb784e8869b63bc698b697620e7188696e454b7a3e594699352be5fcb98bd25254c564ef0a250448d372e44ed5515a2543895111a2c497874a921728685ca322ca959114e43cc9d89d192534748b122a2328690f25647c978cb19e445031591121fc4689521e40c5889122245410a4785d1661c4bc92f0ea2dcb889515a544888c1464e705d962162ca894836c4d93e2c42c48f1a4798348e711e558598fe112a884acab1e62cc869b22548c98211e568588693a43bc9d09b9822accb0691d26383485da722a46c8b12a25085483496231c5588f2a269886823c50b523a4958338bf26cb29431a4949511524f49c992111544ba86da8239c8a9910d22244693529a284588d91a63cc568e91415545d4a92441a4a69650ce36cb98f728620e8f88faa24d43f8b312b43c9e888a0639ccf0434c926c4dc7796f1dc324bca4221ac689797e5cc364798ab1511929088519630463a0e222958a89ce5548a93527a1e63a54112108264424286af25944893d26a448ad04f95636c868cf1d22a264a320ab1b24d5412a56d08d12a284b704684f9667383596e1dc232609ee26e6588799223c4acd324610f26cf30db1e674855867a6e1926397d0ab1a6c1865a4627c2844f88f1227993b0f354d0709d28654d0308d0914dc3248f13a31c699deac83cc4ace71a6559030fe27c27c651664d44e84e9151a62ec3f8e717e2cc9590f36c1ece90275d1306798e913e6485d95a11e34cb72e527)))))
(br 92
(br 94
(k 7 18 0x6d92624640c79a624ec4c4509c6139096c89ee232858698912c41e4429b210f4c52964c5b92f20e46c988a795a3cc718a111b25242cc727634d2108f1a6448588519221141a87b16e162568a11563cc478650d22249f051b2236c859031e634c598ef21e4c428cb71121a65893610322646c8592f20e498d91e62c4e913b1de2cc1264096e3dc2dc9b0931665882145893623c4907138d41)
(br 86
(k 7 21 0x4f9432564ec2f89b20643c4f8a939c5193b21e0864d94136c2ac9109f4847989d25e14639c3b93b1521264f92711e1ec2487ba1e5f843c933bc71836c5d91e638b18fe156698548d32dc24c2ac9111e39c4f88913628cb1)
(k 9 32 0x43c4d8d90be41cc10f6156364bf0bf38c748ef0ab1b6498b3008cbf22641c4986b156164448d91d226c812ec176534811a41fc7903a49b1565f43c94d14638c812c42fcd30911b228cc70799ce4acaf94324642c899030f736c1b65f9361262f8648f32be12c938e72162850f04787739cb30f31ce325070db0bf3246c8ab24e42c3b8ae1b64487b0e715623c6d97617e71843c7b9b64bc738a120e38c2fc7b1fc6985190b09b8bf21e6d9361363d91b0c93a42485f1a641c718ac94263843c9d8e325e224c90c728c549de428798f71de4c49d8391660b11e49317e1446d8ab0fe38c6989d9525b86c4ae927256504c10a305992228451828cb336c8d98210a7992b39c28660a1e0811e45196e1e69785989790251c3887b2065649d87921e2dc4f0479b62cc7f09f38c2166d93b24e4bc718b732413e738859462443c87f44c0fe5b87b1223241ce5594638d070f31b64d8519de2421265b8a79ce2449889f0f616e71871860a266d86d8f21b29384989b122598778a313641c6c8e32142144da8263841c778390f6608492562cc3c885077982104288390962149d90d2244d83f90724c898e319212663849ce72766d9761c646c5584922a3cc4d87924e4e4818b30f62247787f0e72ecb10b7162244d30aeaea1ce2326d98234c4d8c70db49c28cbb1e64ecb28d90d60e47b81dc7ba6e939790c64d4c10739592762447189327cef0a31c4638d31364082d8714a4a485da4209e3d8989921fc1ee7990f1764ec518e70ee1fc8984da06282978c71c649c7787b1a624e6d90a122588490c11461fd390a31365b97e3a85f8c729e3dc535312061766d8324c72841d4a31c62cc1c4b70a10ea2cc7f0c71de2fc388b316e42c979d218e3cd410c9104534248a216e144d90b734c17e4987b1a63bc3f82126c23c3d84f9761c4598d31c65886d91202b534a08e92449d)))
(br 77
(k 9 37 0x5e8cf1924e4548a10b632c4350f2862fc2e87904a5d92917a2b4484c11391ec3cccb2f6244c98a9296455370cf46419c879260a13cc8a9191223043399716255c4714609ba2a879b615243cc988790a52d230608aa9973245e89f96224cbf40c36cb30e91620f3444658cf17e4543d9234dcb70674ac484206798bd304a592313a1e6548b321e272518e90932dcef15609baca8a8bb31c21ea389134c2462467998226e24cdb0ea4ac908ef19e524166919422725b85b98e2421e68c996252879ee19e17d3cca687511a1e42f4d94dc488b1137304748878bda6e5b8b310f16e6d8948cb0fe2fca3143216a38648ab8ae43c9b85d96e778d315621e4dc2fcf346c21a5fa06095b26608609663bc2acb70a12c42f4598b70f243cd90bf17a2ac5b996166a585fa067b84352922a1d49e979282464a686093f0f243cd912a3246785ea722ec698e91de63a3a41c1522dc9895b33c1288d0bb0cf1923f84f11a1ec4499616e748b105d99ea18318ce0fe6d83f9450ce1526595a24422232c469af0f653c918b108e324959533cc9490f21636cc109d20e5f8a996616e5583ccbb1222fc558b70ce43c8f0f312b41cd305b8f24646494107f3045983b1072fc9493915a34c7498e232196196509827b8798588699e63dc6590f166678c70bf10731c599920f2182588a1176234278bf2dc41c9b887a9e12c5588d1ee244598d327c2ac798f70f218c5b8a7a562cc6736425655869a2255ca18bb0b12cd730f321613e7b8b10f22cc5d88f40c2ae7985b20e2fca589113a5ac748ad0f633c878c71a62cc23d233bd2702ac5098e17e4e8948e92a45688936c51d071190c741d0b063a0e5d86d84997eaf85f8bb40c2f43d90b3bc41c858bf2c42ec41d371d2222938930b12fc214c92361b28781bae61a6558748810a10da5598e0c73a4ad07f2623a4cb1431424c4938e920e2c4a933d13)
(k 8 28 0x8a90f143474274ef2cc2ccbd0e74ac2cd0b1352165585692f2baa291b055a624ac778933cc2221fc8d8e9182a795d10a262638891374544e9b60771532fc8fa625acad98b2164ac3186b1622cc36c4797a1ec29e989de81828cbf2465f4b79450f61e6a391f2162ac3cce716646d3b20e1e650c48cab0be514444db2762b46392f1b246c7790738c51c3bd3134c3dc258c71b6174c890b0b64c4445191ee5992b0f21fce711227443c7b99222281873a5e2a4304ad1d234c2cc2c4e93bc28469a0e3cd270a115646c27c63a2241c4c4e30fe17e4e8738bf2c47784291134c31c790bf1825685e91210a46c5695211e42c4e9032221ce5e82f98e15627ce319222a6d8738859b6a18979de8c8638db3a513)))))))
(br 116
(k 9 29 0x2dc1a6524ab92764c1a62dd273cc9b0b723c50c47ace17a6d84d9561a619e4d8be1365f83493a0a933c5b99624e32c49c658bf17a604b747c1568398e0932ce34ca491110a4d9de1111a4ad0558930bf36d4529e1b29387f04d96e4e4948b12f424d6711f1766385f8c73bc46c939a618e29e49cdb2ce2ce4984e8be3bc852e4222588d35442365c90e1749c9352224649592f15a136588c99272c65d8bd11a5f85f2b651ca890b1b232c55a0622233c6d9290b0a225b92f26e0bf2ec69a3e31c8ea621452fc388b116e49c2e86d0d3254778bd0bd31c468cb15a4c53b03fa222ec4c51f12a33c83867a4e2ce8e849a761365b86799623a6d8851292f41fcad0468fe09d176939291de2149f87f2722b45e8da3483f89d1b640cb910716e24c3587727e47c6588f26e24e77aae11a254d90cf13a6395e12f2f4318492724fc9395111e46c468bf12a10b0ee0be40885a0e4bcb12ec26c8504990b2a65d99e09d2c4468954ec2f62f89d2ce1024a88711a2f42ed3b0e226ca887f36c10220e4996523e46cb12722fc25c8d0ba214d909d31c2c48395e19e24c5d48110a4ec2ecbd11a21c6389b3bc25654c9ba8a36c439630f62344294b222216214a5a762c69f83195746c19cd915e544ab04089542ccb02492a10a5685d2a223c468711032fc40c9d18e69883841c811de2343893117232ca592650c6996e6b8558bd0b38bf40c9c92f2ec0bd1fd6729646c389261b617eb391e17aa182495e25e13a8d97224e23c979e60d727a6d8870f33645f0bd3bc3bc5e9392863cc388d917e2e53b06c97a4685f8ab34c6589388d93a638578db13a28e5585f9e63bd290409070824dc98a321023652717a50c15aa28da17a9f9390e22340ca4da3a1b28896e11aa884a4d723a08e4e4b720653c274ab17e0bb2a2bda2229e579650bb17e8686b8bf1e627449a360d2236b690d12642c5c93123a2acd32c4eb)
(br 108
(br 92
(k 8 30 0x8e8d341ca2852a4e1ec34d2f2aa29e7b86b26e4aca191f0c70a1a0e7397619418e6997a1a69d831d0710734c970bb40c04991e25c1287b0ee4ed071ee529d620e7186996210b31c24c9704996541c4797610a7390335c2c28d8eb3121249d9390f61263a92f1c62a4bf08f2bc26c52437e8ca365349385727a4793b0f62a44b92b1c62bcab26a07595526c358650fe13642c8e97a1dc34ca514f17e8d8759ae1d69b883a3e17e4790a10a08a6b8f71ce2fc9b9562c4218531c60b2554478f707a1142991f0ca2861ec3f94a1dc3584b8eb26c24d5709b46c47c109c612e21425c9b53434c6710b24e474ab09712629e4d85131c34c25d4d2c48104754d204a908f2bcb709305f2aa21c4786b26c23cab0f74bc8f83da7627e47c9a97b25e4eca789b34c26caf1c6272549e610a42cb08699e629a4b8a911b2ac49c408b10a250c9e92f23c9a806d1b1ec91)
(k 9 28 0x38ca510721c798b712642c6595728a4f4a50a538c299530d724c6783a9372a6524ab0a520e759031e611a5d8468a521c8f10312620e42c9491b0ce4dca18f719e31ca991f01640c8f256428578c72363ac1c66588f2ec2bcb70f749c2148723e1568183a9372362dc578c733c698f31dc31ce708d08d2acbf06987707718c3ac5591f086479530d350c46865a5611b2ece30b718e0cc438bb25c534a92942e89317e40841c938851ce1ec81842a7e23ca286595619c31cd304f0be498638fe0d25494a156758f317e2bc9b0af19423423ca524405da362fca792764c1a89126c2ad1111d17e0aa6b89f9761fc4b9370825b88d8b216e2ac770d74ec2dcaf0aa96e798c49520eb64c12449a0e134978592061743d8b727652834c8517e4442eca795323a8385b92e244548af0af1ec799490b24ed4309ca0e2943d9c617e8f97a08f49c3b9532c64eca28e71025eca78f72062ac71846d2727653c4895215221ca79110a940c718f718e14a578650fe658559e60872ac6797e21495071b22444644b730a2045593727a4a4c488f11b28642c678931e64d49d8d313722246cb70f61d663c8d9670cf54c54cf31c64ed070a54f42bc6ba3e0bb3cc9e8bf23e4aaf214d31224835524b1))
(br 92
(br 156
(k 8 21 0x429b60bb2f22495617c2892f0ea4ec10a8d8464852ec838d329441ca904b2c436ce326a10a1d68691d1ae2bc5e8ad294429192ca4bc4ed1b2b61ee55a0e17695847a5215a7185d8ad2a42f46508e8e31ee528ea1ae15a2a44d8af41c478f739c2bc8384297a778338578e25892613b1b64983a91e126698e326a79846462d072143f95524e08524cc58d74ac9b8e30772a42887194a2c4b709f9263dc6388d9a639c34cef0af2c4162529ae5543dc5d929152514588ef23c4ac8ca0617e34cf305919487)
(br 140
(k 9 31 0x204214454932da4c45d92715eb095728a40c3f8a90e21d63a8350d712f34ca58a52ae2629d86386b13652457aa61a65f89dac61aea185597614941cdb1071ae318858499d62ec36d1b28a58d650ab1a677841c4906a126389491b6244e32062382ae8d8e311b4bc50d071a636c1525594313a475491072bc1446daca40c47165015bd02391f27a4ac9302394346c83a162862489f8c8a36318b2a062ca979ce2ea24c1a8710c62eca48db30a39c818f61223ac06c1d4472fc9a8e32162ec548e71b6194f304897e34c00a408fe42c38815e498db16e428a91224dc34d0b0e22385d8d32941dc5586d86b1a6b291b08529439c4884f25c578498fe126478498af2dcd71651b6638228558d26683345f8d315e41c9087124c2dc7b1224e95a20e21c859752da5849586b8d34bc24d650eb55c42d430a61d6668839365244a4859ce1ce578b38b3a166bc9d93723622a24c299ae4c4579272565584acb720e778a1a0623e2dcf304e9e62444b8c70773ac1028a95616e3f88193d294bf08387395a498a19362bc558f336d4f039c4089b0ce1dc5487b2fc939e61e61ac7187f15e2a43a9562942b4db18ebd89310241c1d86b2562bc6d85f0666b87f23e50c4b86713a2a424ca513614a63852ace2367380ce429265b8579c60c724c1984316e244548530c650c578751c41ae8d94323e2bc6d8e33343346da062561ce126558b746c7197e14326247c9b97e2a4329e67b88f81c44ea161ce7b869a5e528a915e23641cab0498e7214a29032a62a4bb11b20e408aea860ae97e498bb216798c488d90a514ae96719a50c579b619aa38c6a525950d)
(br 148
(k 8 23 0x4288f21697a9623c215152ba47c55521162584f30af31ca28216428bd176978fe0f317a4285f8d71942dc8f25c214389150f334cc68859d651c6c52106936c288b128a4e842cb72942f4a909309347cb18ab2c24746d9530f334c3bd1562412626cb70b71e6698db0978d3214ab15d3341d6978fe11e588a928a1a81c4b715225ce308a91f06c1a8a51b638c8588f1ec1ae49c718bb1b6d89c529210abc879a2a22a7b8caa5e17e9e8ca98d594585850b2a2aa585b92b30a5e4a491f6242ca484a48af176bd8e31b642c7b50c3dc8e8d715353c958c0a921a627649a3e362b285889338c9088fa8a27a3da360d32dc5d8bf15e1268f88f9e61764d8a48738fe35d1b0e70b64e8ab88fa363bc7991e1b658c7198e2166142149b11e1fc71881484ad04fc8528642ca58b112e34cf31522950d)
(k 9 31 0x7b823a069797b08fa2a38cf317654c54cdb1d60f32a68a98b2de56c47d8128a9f8b39032a69d89b097a2a9b856d452969588f87192f2062ac758ef24c4da9e0db1a68f92f49c28abcada0f355c3ccf727e8e84992f16226c558db2562743ccf752447c5ecf31564eca492f1a63ad4d0579e636c938f71ce2945b92b1765b4a6a8611b276ba91d1a13cc2f43ac8e87f15a2f49326a0be6d8ab16213a3b82387f156b38a691b2943cce30ba90a3ab320f35d47b0852aa52c3dd272dc24cbd9752045346ba0e38c698ad17a1ec36cf316e4d41d26e4acbd8a48aa764d69452aa634075b5604534568bd0fe2ac8e8a390aa782744091e2947387b16ec283dc2b44d95516249b4238d6d0e209718e59c75935176838d322a52c5b9552b62bc1ee73a861eeb993b24e042a0ea7849a1669c2dc7f10e1ac5d4e715e2ec24cf70f68f88391b18e36c5687f156204e30851753dc5d8751372b4699e615a38c9d94f2923ac5590b1365ac9baf619a0c741cc289b1ee8589b9b64ecbd8b714323e5dca999528e514858ab19a2ece30bf19a79aae1762947589710e26c478c720e14a6985d9c620e7b9debca4208a9e68198f27e53cbc89d24e36ca693b12f24e5b92b28a2945dac210a4bcde9ad2aa124c899530a574a29031e629236cae93a244549b531a0f65894710207b93b23e5ec778d320655ca690a124a28b1152275c55e43cc670f31c4475894342b48f8bb15624e5148a9e62f49f92f25643565))))
(br 44
(k 7 36 0x9d8515d51ec4a88d10e34c818db1e639c32ccf1262ad811225483d09a1543f8651761b4639490a92f42a45d96522a42c3f85497a31d270721141249d0a52042551d0a535c4294d033c8a8bd1268889d2445d8b72f211c6584528a4e4948a52b43a921)
(br 12
(k 5 18 0x2f24394d10d4444a9c12c4124710492744b93118e334a488508f8e2215191192045e8cb)
(br 88
(k 8 29 0x11d0bf2bccd0d61dc7791517a1b4698b691b26d490cf2745d5994440cd2ac4449b1111943346b17a22a4aa9229e26c7709513a1c8ba95d36a6b4e29d931a544cc92151d6b066a22ca853d2141c4e51d04aa225288884a9a6389351022221c4b7095514491222424e42541ed3107f12a3b8d310d244359394444084d9392165d4a684d1262bc4894524e2045291e09519e655112ea0e4a383d09a4d44989d0a45e87799a34834c7b8f31268f9431d63345e89b2ca1d6a492b21a474a909c9312764f47190722a2f466871a3e42c93842c9d484da9451a4248b709c9ae4a81311dca98d22449a93b14f4443d8e3524938b728ac48a5139234408712b426c4e91b28e0ca738931022341e6c09310a46685797a1342b4668813222f44387517e0f68d8d2136a48438a51021d4368ad19a1a857823d1f2dc9d8e70d22f42354723a4e42a42fcaf2942348112529)
(k 9 36 0x1c43894ac08ef23a3cc738479d617c1a8d30bf26c2fc4505d24c17e4789b08a678bb15607f32c978f327247c9d85f19e2bc528d203d8e2228ca3022bc2091a0712bd6504695e42cad11f1262bc624bb13a4748701d11b13a4c44d8b72b41a99a5487705795a0b6244cd0669311fd4f2da1229d91d0cd35c5d8244bf196758478cd0ca41c3b8d7196474875243687510a07f12234cad13a35c4389714a2ac5d8b70ee7644284d022534b090208aa22678470ba3dc8587509232c5d8b72f22749c8522540e7434bf1362b44c5652c619ea78679ae15e6d887040ccf2fc4e95623e2e85f9d619a1361ec6699e3ac204db0821361a91d0cd2441fc668772fc41c4096e25438c4790e15a594710930cd2dc868e323a19a21c5b95e126a48ba302558a2855d6312a39c6790b1d626ce295308f40c69893604348169222044e8ab1765286584e99e46c9a8db0ba14a5f8e306a2dc10323ca525e42c294971b633c1ec9d1265ec8a98d15a136b28e24741044d88f13a558274931442fcb287199640838cbf0b7174858db1025ec870ca063174718691261942b45f99e42c5292223638cd35d4a90bf18d2b4394641b633cad0ea0d2668930e2294c709ca86554988d31de41c5f8b717647c2a4af18e25c24487047ca90d25f8cb0225848384d15a528290da2046b8850ee5e921)))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001000144002000000000000000000000001, 0x1d500a080000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000010000400044100000000000000000000000001, 0x1111d5008000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000400044000000000000000000000000001, 0x11d5008100000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, false), (97, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, false), (148, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3.result
