import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 6 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4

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
    ClosedState 0 238 (0x200000000000000000000000001000144080000000000000000000000001, 0x1d500a000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000044000000000000000000000000001, 0x1d5908000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000010400044100000000000000000000000001, 0x11d5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000100400044100000000000000000000000001, 0x111d5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000400044100000000000000000000000001, 0x101111d5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000008044000000000000000000000000001, 0x15d5008000000000000000000000000000) :=
  ⟨(br 119
(br 130
(k 8 25 0x31c9e93325e23450976274989112a21c51513354c2355b1222244c4a516f464445270bb13a2845b8a713e8f82b4692624444d87d12249c3888734c34c558912922844d9521a68b8a48911022248b8a92fc4444888112e2a44e8a10ab4ad4b061a562042ed1f11253c4d85da220f630d2708d1144395122e52cbd093a665984cc5b2be274284c7091444a58971a628c684a91112ac152b9a2a222598acb020915ccc09390e2545190a897a47d3144c1264c44e93f2662952b17a25c8f861a9645c9389f55c0c34644389b29e4fcbd2c62444e8ab22a2dc2ed4923a45cab94b1161764b899946256898aba5e1462ec28d5347d0b)
(br 136
(k 8 23 0xbd8a312e23c988b0abaa88ad1421ec5185257b5744ad072ea45c989212ac4094d13a2f642c174bb4ec47d6d0489561662ac991428e8ae84752b34c274bb10e28c598c32da534c704e9315345192b2ea25c558c728e6451305d0c518655a4a1914551b2c69b98929625c42d3f25e5cc6388a9260a28d94722e1669391320e226b79211754c44dd4d0ab29622c8d91d16f24d3b093132a0a9e1421024e8ad08129428c5298625c5f88993b2f4116a798a12e2ed1513b4749f)
(k 9 26 0x12652845ca995718e5446292625e4f452a76a084c8ba15a31a5297922a3144489d0a524452cb31762ae989211a44f4a0a9228234c52b021575044892124a468ab95324e1a610661a762dc4ed2515641c294bb5342d951296274a387f0f64ad2f16e2ac4b8ad10220c4d88b1592eca10c707f2cc204bb1222744594b1362fcd90c309799aa085297621c9f88312249c4b88b2562751f0a10a94ec4e4ad1592ec598d944c2841a48126218447d4107d4ec31c410962942ed3710e13e294c329620c1fc9b2f45184bc2b55d21a2a424cb317a4e4a28d95045c45d12223434c9b1468d828c3654b27e4f49796e1468f8274812ec4dc632260bb3653308b23e61830ca513a2445491326629d3b13b46c5045d87f13e13a5191b2cc0ce5d8b715a5b48d95d099494a109952422c5198a141152258a51465c44b99316e27a1465b8491b240889a9a1069d85192b6045f54924a0892ec51aa217625c2786d0ce28c4687924a2dc4108928a5097a858638639764fc29c49a6625e5984494a142244638ce266bf95709ba4e14e639862a624c30c504bb4ed1f0611764588f88fa665b8868b71425189b13b41c4ed170a915334c529561562949b84fcab31c62855986176284bd0931062849b96e1762ac508712fe484a34ac4fc294bb23e2f454d371860ca998671468583889d8a1026528539323145482453d2765249b92521a5982ac9322a524628d91525f8a08a2939284929712f4364528628e22445d46d1d)))
(br 133
(br 85
(k 8 21 0xd923423ccb0ba1025694918a2244887f26c2b4c319a1963e83baa21a42caa08820ee3645114615932c9114129aa493211e29a9f94229a31853c4d8b31869f89111b16e30c628cd1a628c45a4635c31a3a03b9162cd8123620c998a31229d8a691924a5f4908d744c20c8e976010a463e8812b214232c6907f26c44c5d11a13a6c85b96630c48a0a12b3649784ba9e28c9186ca6e4f42a29f94b12e3b8cb061a6e28aa789bab68d8408774141969e9452a2a686583f9228e82dc7f102224459422b25151311927a53432d1d14e9081dcb723628c4b89ba265d94a1334948e9410d752435c9715730c25c9b1335344954b1574ec1764189f12265c4d89729a20455c8f196166ad93b15746d3f30e1162924c94e1ae52d130b30592ec6589714623c618c508f24a4c81295a1769d8b7b560fa538628a22944cd134dd11)
(br 71
(k 9 30 0x1dc2cc2d03f96e659131865f4518a71869f8d323626c5992110628c3654b26648c5652712144c5386595252859ae216e30cad09d49444c5b91a19622c48cc347c22c2dccb0b712e8f913146b2832c3b8d907a528a92e22b48a8ba2822dc5998a19630c26425966484518a72a2a48568a52842a4ae9761522946342caa08a32a646d3d204294250490a2b68b2b5631ac885bb02146508a99372ba4cd4f099a7a6054d04d2caa285f51948c116518490da8f9130094a11525842c86512c9385d18625cb787d5242ca4091334252571181494284a693d0a2448a093f17659499835ac2604a6927226524929b231422ca58bb14625d5101492e22c51541266292514289763149e825cc345c51a425e8658228658a12044f9692ec318a314a234698511b214a2a4a496614e4884883d24e60446915176184b294923e6185280f449204508972260d92045d1332dc8b8a8a462d668549113166544d59231ae56c6c91f49cbd4145bc4fc49d3724653cbc8349423654d0692dc26e2044f95a154908d917ab68512b21f449c8994a24eba95d0bd2de294908774bc1dca78b3494454c515d15b4dd4111316622c5193a29224e8988b14656ca092126c2dc61aca15a2f49992118a4551b0c347d11)
(br 78
(k 8 22 0x14e4443d95b26e2944c85ba3e35c16e9999612332c7f0b71961ec308871422348a8cd1dc4f8a68a520a5481f90618c8984c8a5922292938828d9116a08458c204a9085b88291a508999960f614ab093744449ca58a52224cc3388614f56466946598264b314a4451b11325c5041a5110f620c5489b14e45c4485b12e21c6695a24608b14c9b0ee2945391b11528c4b8632262244f88320420c58c8992329a4945b996544083504cb27a414a68131122cc4594a104514a10cb28249d330811061ec204630ca16459805ccb1dc4f88b082ac84ad410a649c5b8b32669d85283d9420e49d8830941a54911326e454958a7a4a0b634951292095111332364dca30a5125444a493d484bb)
(br 64
(k 9 35 0x22d412944cc41865a3e9e85299a1765682a4b70fe1dc4f89b10522d570998d35846688b30a53c8f95315245ca112b2322b4ab9232665e49ea8a0fa2826042eca5ac227a668659525285d1ae2564d91320ab28176a096529a4dca787f0cb48c3193314228a89981146528650a6174d91412ec518630be1ac2d8450fe1e454822a9a5284b8b7414298550ca1b44ecad19a15a9e87228a5e5710ad1840e42b53d19619626ca90c20ad4f4a12e244c991374545c52508baa6514bba4215a1b24dd6116f2848f9252424551103eac22842ed710da25c9292119a4485288b1462844b88fa221ac4d95b24a2651b1412ca1a46c9b52b2224bc96d13e25c8d9131424949091a1712a4508a52224844b94e244444a09ab03d15a12b19cab90612e6591b15d26c8f9212942ec590ad2342c24494615a34ca730c061a565946108b29449c831534142ecad1650454109744c51818541534b68391192246d52106d1466c4338a92ca5151f12b112508185a149429ca586192e28c9291f276136495530a31ac23e5188e1868b90f1610d749c83153141145370a091630d2128a9e8b2889123464909a113714e92ae225646d1102394a20a4d8a3112136b8844a6e604b685152b5948889ba9a44c9282894d48430d17364bd)
(k 9 29 0x142468910b32948993b13e47c8885289f3641e4630531f42cca70b62de44c9997a43c2f4a31230e21425995217a0be528cd0aa2dc998a31ae5d84f94f3141465392e1463587b09198a1224f9861762f4364d31865645d1712a229c5e91212349cab8d907d25c2a4a30ee4cc8799622619661a2e18a2f4534a0932604448548e217aa88cd0a91742a4bb1514141464895a11625c3e84b95230822c9912e166314bd0d32b5110d90f2224504990991c4505590ba0c5264910c51322f46ca3a15a31521514650c308e94148cb796626e518cd27a10e2e85991117a528598993144b84c8a532c22c2929b83e93628c438ad124bb09917a504a90a529c294658c32228f829e5e9810b33142f56b2e2a4866a8224654891a0a2d64485091a16b52426cbb17429d1f16123a528a4a421421421dca513232c19c28ac23142e8389122453d15c14a264488650d627a519052325991f0961ec2a43492e12e2e88e9652664148a9450ba2b48c93d29c4dc3291123247c548528925d8a49151864685a28a6449d9214951b)))))
(br 131
(br 136
(k 8 26 0x832ac18a822f45089f29e47ca69212922929191d12b4dc4751507f56cbb15f2a253cb391522e2baa49361462f5570bb2bc878265514cc13a264558cd48c8b91f26e57c4891d2ba4556d09d946a581264c956628b288f29a15ea58812462f49d8c518e13e9b92144c29e15a9192b09f45431d1d2265d94b49c2dc1ed6114d2425f48f97657493855b222928a8478a74dc4dd1d14d0812ec5d1652fc4dc558ca1325782b4af2441021ecad22a2925098e0ab54490941314d3)
(br 142
(k 8 26 0x918cd21a1942c85585d2942ec89232234628a90bb5044c81a4bb14414a5d939156c881f4b7a464ac629392c629cab90f1322a54504994215295ac212319a5d8a5152434328f206b31251ca1156174548a7132314468c208d31c2857b10e2829385199a2bc878c612b2f46294f2822948b891a4e6acab89915e29c4690f1464d828c315212ad4b0364a314291aa60a52ec264a11c448c9103ea820d22f4a107926456d270ba15f284a50bb1c4668910a114a5849ea420f26045e8693151b02dca11a45585d1466246688707621a1365791a04246ca90ab56416e508ae2421c85117e156a08559322c23284592215632e4684c8f26388f8af314d3)
(k 9 28 0x1731524e4a989118a31c5451922a5048692123e52431d3b0a8a26bd927077346176b996717e54c63a6614d2ac8d0a943ca588f9611223644ac40aca256a084c98a14a5f84aca110e2bca688f1264ccbb02d92b6ec909372ac265490990692b4558af22a3145398e698514514bb17a528ad18a49c668a90c214558d19514a51b2624bb0bb2a44cc8d8c2156ab838aa2082568c70ab2ca4c88f85dacab685498a0b29764d8a918a54cbd05b93a2a54b04718f2ce5d43f95718eb28c515a2645494649d410bd52452c624bb0c2604669271022a4a10a4b426a4d296d23249c899370a0b0a6a4a519a544c88ad1525e46285d4e42dcb793924e2a4568bd0cd2845951b226468ac92217d2f4c09512922342f4c794a9082044e93331a34cb2a820e2468a126e544ac8a08d326454c558992ca5456d2923342744cd212a22649b94a28abc89d91f1b20f2508d70d226444a1a13926cc085da821765589cabe156698afae61422a8a08d33643881a4bb2dc234cd1395e4c7122a6a4615e2464cd4114253431cc7866aca1b29991f141434a9856ade2665794f0cd142b48868265415948d10d58cd306995631c534af1164d8a08568af29539063a465ad3b165272898528ab226908528a92da8d8508b0a26484bd16945517)))
(br 135
(k 9 38 0x2365e9268997a514549572c24649094912346ca893d1134cc8689d26c4884f8ad4bc1365ea9a2268f891a762465284b9ae1362f84e95e25e6689898a18a2bd110d72dc0a5594629192768d88d2b227c9797e136538898c51ac62490a2e2624bc9d89793b1464cca290d17e4984da2249c6388b16e3d89e87118a244b891121a4849992f27e1ac528d709b1525f96723e5ec8c8b715e49c9da3a04699a28a5e8c517e49d2320c475370238990c70c52f2e253456c7b12b26c24e8288354c5e88d0c74744588e8310f622c468b7222a584bd2b4ec4c497a262da4748891946c2928e9210a15349595116e8684d8aca962dc638a31164ec0852b14a4145e897a2246c2343498b0c23146c91117a46d3108d25e89a4614a414578a317a4fc9b98109e5748e91119a4ec9f2cc0932a48112e0974bd131161244189b14627c184651222b25f89995e0654dd1d11d11d2f53b0bd48c25e5e854a0a60450919132b284dc814444dcb3088a6e628264811068b89789996e22c4ccb7a225f48b98913e222418930b748c0f4b30af2ca4c84454b0d2ac8a309325c24c54a260ce4453b13329648c938d72ce56c8f9491064dc4441e49914a5989093b44c2bc97146a68b598a4e81f52f2ee4748885f0e227448890911314444690bd2945842756d2fc8ca36142294928a329248c284b323a1322085117e132309210b75450d32c0a72845998e19449c9107d4448688112b16626c8d9192942954d1462245341a49596126e29c51a7629247d23112544529451264f48d95a13d2dc9b87713646d17050b02634c997b2d24cc5295112714a9b95e15a22440891414624b296111a544978611162449194523a434438d910549cbf08f895a765f8a707626486865226534568b3136284498af2a42fc8e8930a5444578a115a44c2048ba9a2cc918508a5434cd088a924c4b293d091264a897d28a15c2a5232d657444913314d3)
(k 8 26 0x15e6c88713e9787b19a0d914255aca47c1060be9795e1ed3b1310e4a288fa4619430cad0c323c5648c9211424ec8110d28c8d89285654d25e4698e1420fa52952132142a692f2cc51c4385713620c8d8971565d85442e9323644784c92211e1a45789f276134a50a54c426e479332564ec534ab30a47c8b8309023646398925e568a69474848da220fa30c4448f13e234488a318e604a78149664e4224af2ca2a5050889562bc9b93922a574a28a911a1a4c50a297a07f2f44397622225cc3166234498ab12f1052bd1910d11e9188291128c544929450ad534910bb5942cc7109307d51c5d9211024e89294d23648ca591928a4c82ad4d2ca48c8c99a2462cc2f4cb1532eca90af0d930c534ab0ab46c458498c3156266579962424c466a2213332c24caf2dd171131462ec8d8a926648c9e9452322dca091d1164ac86a3e6b949))))),
(br 117
(br 109
(br 91
(k 9 29 0x2b8491844bcc70d25e91921a4f44a8b510714e4ac8685718e9d88f08f1e42f53129a0ee38821cbd134254bb05e9521fc8106b9332468a8c794e73814b35c811ce928c711e314aa9812ca504a193f0e74f50b0ea152528a19331411a441ce716a27c91873a1a644535710949325352505b5444ec7708f1ae3146189b12b2fca193d55c45d3127435c11e9192b2a42746b21e1dc4d95e4844ac35838a2a4e4838a744435c2f49285cd0714625d1d2ec4bcc515623c31c8693225e4751b0bd23a1fc9793f11e858a512b26226c47a0a08f42d0f085a0a4e9170c52162648291d09d4ac43d0d48c4ac4e95511e43c8b82da0e4e45594b12e46c988c744414ca189917a0a68589f13631448cc70c71ac3d89e9ce24a978ab06b46c1fc918a710c48d0d4cc25e39cc185f2224143b8ab22e5d86ba4625650c8d8c725e1ed3310e23c4d89918c274b310b20e4ac869312464ec978b334ca113327629c29ce70da13231c0a84d1d42793914634c29cab92322c408bd0a71fc39c4e94208b2f4a90d715227c4589b1252ce4fc17a92a52595812aa2964c9052de4650b0d710b20e1fc369172461f44c93a4349892b272a08a083e97a2843c8571211d4c507f1ae25e5e9074541f435c8a9050770fe9593a256698a115243c5e88b2bcb9)
(br 131
(k 9 30 0x12f2949c85aa3a2865e895a822842fd210bf1741eca0aa24ec17a7393b25e324a30c71c45442042045e9124e432a3a5345454111931c4e81c51d16a504bf89d29a53d0d11d4ac2568e93f2842d6a892b4945455f11d0f6464a914d27a2c28e92f2569081ed2f28214a29c549734742f8ab17e20ca793f1434acc9ade0834849793b2568b857c38a5e494aa9432421929e9812e6465132ec22e6488ba424e440d1923629c9291e2564c8a089345c2452b2965e95727e4ec2990311e60c9e9432a625e648439462828690f0a12728982764ca828c88daf221e232979135441428d8e227a51d252420fe2a4ac9411421a41c49127e4bc648c71568e98a176176a18d723217650c8d14e2ca5a89118a2fc604a8943146594a69472364ec28d25151464ca9922765e831c9ea9a45d2107f6442ec62846c7f17624ce72de0fe274bf13b514286ae94527c176738bf4342be498c50f623c3f85331c465175042844787710622c5194714e534d30a68c94bc5fa0609143427c40942664b794d1a621ca08bd192282638a94751f02ad51284285610ba19c2749f0a131c5388b05594251851ada0e447c550c62c26b86389d2fc31c7912226447cb50a134c5e89b2a68889d8628bf1724344491f5442f5610d345c5442acc947445c5f89f2ae5242051d2a4324410c917217e2e5610bd2649111723c2a45f8e223a244a8b2211f2a69d92f11735c25cbf1ce1ac2649d13621a54c5589b1534649f12f2065aca991b22e47847cc913a50c2f8fe2728e83245d9522f53d50418c518ab17a264538d344515)
(br 81
(k 9 33 0x2564443b82e4b342c4e895a2a2564388793e4e4a19472062ec538ab82052513263cb59390e24c5290ee5049185c91e65c4f91908e87f11e48d3959c55d4d0711224544088f25450ca58d324661c54a5e29e24a4bc7727a5cc6288594e4ac4345317134c4aa8e25287864a220b329c5e5392162a51b0c5a2a42c448a913a3144448a94e2ed770bd18a284488a91764646490f15e4381325c8ee23c5e94d10e17c8e8a740d1f1292222bc9b00ac8f9724c8a727a20407531453a3e278970af45424cbb03b98a2e8b088f9528e88d08fa3a4c45788f13a509030bb20624c265390ee5444b89b15623487a0a444599ae24650c868a52762d4448a7272474a6a3e4945a89710e2545e88d11f2845485e94e5d8a193a5f4559530bd22a2be5392131e2ac498772322751b1230fe819570a58a947c8a9292764f88a94317652cab9472fa254a989313a40cc90d72bc35d0f05c90f12e2bc8e9ae264648ab17a9784e8a70ba27c31887122224468ab0649729491523c43c9b03a9762f44d96725e234c597d2ae23ca99152cc50c479af0fe1dc4d97d11f51c61d4f12e29e51d5333e63c2a69e97b1122d4a79152ceaf89f0a5a4a87827d2523a46c87aae858979412362443289b2622bd110a70bb14e61c8894312a4544e94b47c5786311a40c8792930ce7)
(br 76
(br 136
(k 6 11 0x22e1fc9d0a12266385097a18e8584e8c343c26cd30b32868a88b94e16614329c8598e16a5e8c90d311a284af94f10f1fcaf47c12f28447caf2665e8b51561c4d7)
(br 141
(k 8 27 0x47caf9231864646990d142584c891920a48cb914e0c247c899194fc4385e89d42c4645394aae8b5166252558598d343c584a092917a51c918b315697829cc512542c970949530948c2499132861c4c18a731c1068fb4e5dc8292328e2ac59a7223e57c9492b2862cc829234cc42d6f0c51925482f50b18a2843b885a5e4cc918ab20a2468c85390b2a4d717f0d217229d1f45423c94824d1930ca39130c625c8a88d1422d45390b15235c559ce1a62e653c548fe43c9793f27648c998d729a42d17)
(k 9 29 0xa8a1e4fc6b9330bd2666391525613a9d8890bd31448d7d14e1ae1ae47c2d4875445e85490209d544a71712ba6389f94718143d610d21029da5211548c85ab20895444d8a8a1663426da115164450c9714743ca494510b2a25093314e17a81885a2a14e9d88aa32738185474a4d724c31d0d24a46464ac21dc6288b9432da1c4aa919604ac94d0d74144ac47957286a094912b4ec415510a898a9186b8822c24f845c3d8c253891a0616144c8294b2aa4eca48832be40c559190f22a4479511664ad1511504a4c92bc558c317240d510f22d4548c728229ce7095a2e48ca889f1ce50864852844aa220c4387930c504b513e454598b298a35c294a70c52a41fc21c528af14e5c4c72f4314650d70d61d44188916624c478451860a5504c89a721a5d4598713128c857b3a0ea4f8a714215f31ce72065c81854118650c598a72e22a49489498aa2a3e9c89108a857a52b094f1ce35cb38a52ea3244ad4511550c315331131974556d113102ac84e5152564cc6b8a54643486294218e8587390b2061c499939644a4834ca1a525c45486193a3246290b09f35c5986b94292842c5caa22946b94f13a5246292225617a31c6490f1292051312935c4a50b11356410b44cce90264420a8a216508958c93141728c8a5244a4aca12553c2f49290b58448a9a18f35c8594f28a5344e8b30d34a54114f07727c27cc71122a2948578c357c328a8a562ca4885254f2daa0823cc71ae2bd190c306b0a63f8b316a2a4e747d2f)))
(br 71
(k 9 30 0x7f17613d4a49d156192738a71121921928f8ab23234c188ea0ee39c538ab1124686485798e29c5590f27a5089190f216ac85c9ae5248197e30c8191f2a24c4908ab24a1e4a69411661a6141294c715e5c8224bf0f214c3b91720624c3a8ab29a504618ba2163480ea8f94a4c4559221724a515054a525d82e45f94a2a46b8bb13d30c90879057ac24493124a4e83f90b2544c440941234a485294211a4545494b2862ac4f87f11548c858c31662528783f97e0af44cbb0e7090a866383aaae45c2fc770a88ee4682ea163122deb8a321ce2bc6389f1422749147cc94bc50452824d2f1132ec8b9430e718e28a5952329a8f897a5214aa088b3244a4294bf22423e97897a661ce94852a824542a8d72e453a720b315c3b87513645c4b95910e2ac498b914250c6b9410a12344a53918e29ca490331482809147cc094a252538a12e641455d4f15f4fc4198e5bc878c511f2cc8a88795221e3b8948439522444a88d2ce414af97e2ae9185992e2ac315170829426b845943061274548a712e1528a863ada42c324a109735c559ce2ea4e54946c11a9793f1062668b84e8fe11f31d4312a22c4b9290c71e47384e9222e68a90b0af2cc31c9f11f43c5586394e13a6183b94f10e45c8289b35c27c650b311a27c3184e9762ac829292fc0fe3a87b2ae43c7391710e1b44b98d11626c3b90234d11)
(k 8 26 0xbd10b47ca714228e9997301fd432f4a92a618c1984a4a720c91831c45a8648c419ae1dc2789725e44c6990f029c44952948a523a244629412464144cc5386728648c8e84d17231c3ba2a25c14a3f89516a978d711f43cbf06994a22c8a96f0a63244e97315217c6187f12e43c8992612e1c43f89f12e2bcbb1a6508650ce30c598bd0a79ae594328c31662bc4e9315842cd1b09d2fc2d4a707145431c5d05790b11527cc71365445989d3244ac18e509ae34c618b317a29d530b78e2524a58d32168784d8e74a455a221290712451122a2ac858bb18a2e4548a727a4348ca2e0c22042845f93a4a53f))))))
(br 115
(br 133
(k 9 30 0x9089f11e2e4918d88a19676242ccbd89328643cb5a9e0e29089eaea5b859a3e17a4f46513d22a51c9d8932664849198e1dc4489b91f1ae2848797d22e5685c85685996e6c89098e27a4788f92935c1c5172e213e50ca0a3a17212a6b8c72644dc948a32a428c9153418ea685e946a488e85990514a4745585d13618e4c8598a5364548bb2dc3b8832b647c538909ae20a568914642f46489f2661744988128e57c2f87f24629a638d744c29c56949232454b291d0ea324d109917d2a2112b88ab1461465c4a72f42f4b50a311227463a5214635d1d0d7364474b32b209e9462b8359722043f87b13a6484c8d70bac88538b3484324948832b25145585f10e5342b94913e4749996f2ec4cc3654d242274136909513245384eab221e8e8544a34a4485711211ae5589e98e5b81d4b318e252539a22a244c5c4ac8c72262e43e89d3241e4a1129644324d10ba29a908ab14e16e16e949ae252439490ab4f48f49410250a7a484a18a531e50428cad1565bc4897a4ec6c93716e4cc2f53f0ab17c50d5f0d727a478484bd28e63c6c93f47c25c2e4d72d4485231262e26889099212514c528b53062dc5586327659c25c5b95d15613c8aa7a12e498772464dc9998e8d84a5512ba26cc92925bcbd85d0fe9295f23a204a392318e2548f8771332b42cd3f14a29c4a4b791f146296539511b22dcb5121146254438772be5249f8a72ec32489afa5048d85b95635d11)
(br 140
(br 130
(k 6 25 0xb8a2a55cae9650915244dcb93022826c95329e1b29f93b23a514ac854a2e2824bc99a7a2e25649e8d9224455310a49729086c89d544166998d950c484a70cb2ec4e4528931862648a8911b256503)
(k 9 32 0x8398104c8b947c358b33024e45795702645d4bd1515256455c659462721aca98af1666b84bc992dc47c4e97e48447d3d0b92ec102a885da46a190304e96e132658569224842fcb915e2665d94941c2ca5c9b2a082ecab11d2f36463a8215a499850f220ebe8cb0e22a4689211122741c5b114e282998a08d95144f45d2720e2868272aea822b57113223e2822a43c95312e2bc559594bc8393b2a22ec5188716e10d4eca72f21464e89e93b176c486592f24444c839030c25145d933365650aea5e6646393f0894e4a289ca7629c5951726e4345d9810e2ce94a0b92661466184089d2fca985c91515631c930ab1729e86186392655c9d93f28a4f43a8ab2a648c870a53641c521504448a746c2ce2ba1d94549914a97a8235c3c89511f2fc565812f214a6c90d05b8bf22654c8b8b32a45787918e30c4a9394f4295210990a0a5e8a8a53425e46cae21b23a8568cb0fa4843c9b133a2543a9392ec448d222a9289c8a92a25a4ab9330cb514488d92de20e55855a5e1522ecb724a12629c4f8870ca35c578b72642944491731d1d0b315e12f23c1a2578b34545f91b2444f88b09916e3f93d0b316e4dcae9331324a82bd2f20e2649989f1661c4658bf29426620ca191e1f4a90a95141c4b90979725d811ea0aca4f44f8af1664fca79572f24945b9132a6454c70992424dc92ab224a2824c9211414f440cd928a25e9b933274364484c493a46ca28a293e206528a91892bc9c8548bb5bc2dd53145272494b91662366390f4ec152998970c31528a97717640c46d1f21e4fc4bd5d11f20646c458a94e446cc724251425559141274ca926059454929311892ec5c8a894547c44d3911323e6382eb2a0c2a185f8b3a2a8d89b8b73644bc9096f29e26c4f9951a72bc5f8b90932dc265452862749291e918528bb13e2445c89e8e231c9c84eaba2651713310747c518d9474c9))
(br 91
(br 125
(k 8 24 0x82a364949491d12925c458a18a7a5e20a4f44a88b46c4bd1d0fa29ca912948c1745687529a274829762464dc9791d24a46c2851520a29c284a6a7a6b82a5330a74a5310869769088e826533262484bda0a22aac8b5252504c70cb0c72eca50504930d61ec3fa5231c528a72e42b4c3274918a91324e4a091d18e4a4c292112926c2642ed2335ea795f0bb41cab851a2a25ea583b883a2a9d89897224225e9ea3617652c5187f25e57c838b3a862a69e89e9862cd3712112148c5bd1b2be474485291412628a8b397116653d2f4ccc90811522cc13c4f8fa184af8570c61ac3d89715e46c458b9132454bd)
(k 9 23 0x11529c8a9111565ccad1b24bc274c31214943649b12e22ca98538632a622c6c94622a51d8915d0a914e989852a64149092f4a44842fcd922a0ba3f8a127227ec888f3424c44cd2f1435053d0a313a1472aa8a8a703b30d9713632cb993f1dc45453a1a13d25e65853a62498948a313748459c5189b89e26e9085d3644dc950a30f61fcb7a5e25252cb28951514c4cb12510232cad0cb1214dc49a6604f13a6c94126e26e13d5d0c25948e8a92664e4bf04aaae4bc504bf2ca478a88a31372fc6b8931b22a5150d707a1842787f2e24e45d9151961b25093109b24c4a92111ec483b84a5252724ecba97e094a4a5fb3e152b986189913e2f84595a0fe5d82b52f17e6b83f8ea3069f85195e1374548f126bd86c8a597e23c3f9210a157435cbb1722a4a085d22a1421466c9322944aa1a9188d89d11d0c62f454d2511d48cae89d2366c86c93213624c9e82e91e6483653127aaa8478bd25c5bc5393b2224c457d9528a4748d83fa4628c3645d50c27a2754330c35c4a54b1868684e92932c14c518b31324743b97117a50c5395218629e29cbd12627a4c4c92364bca5a8e8789d9372220a69794712a2ac538908b92ba564b298b21e25ea981846321e2544c8d70c92ec9d27617a8e89fa1a0d94851b2722429b84f91b29d4314324a2968893b13d4bc52d6723654c9c850952998979512364343b9972ce5ecafa2a26e12e8a864aa617e53892a9e27c264b915e43c12e6ca424342e4a69ae44435cab19f30e3643f8ab21e50c6b93a26e5d94612f3242788d12150451d55132514484d71522e4324bb1564e453854cc92228a90d13346c5cd1d24d07))
(br 161
(br 108
(k 8 24 0xc90c328c27a13af617283861a2224a8189f1ae12a2ecaf0b92b4324bf0971924a49b89115a5e8b781ec6129d1b12914a46c4a89f14e17e4e8bd15a0973248f0bb0ea5085e8a330c4348d9120ba23ea69113448d0979372a64844fa0e4449192919246ca58c314e9f8a4881222104508b507f30c9916613728c3d9111114948e89f0ad48c48d2920a15a8d856a7e236414990b503b1ec3c8891222843388f15a2e44a8d114a204aea2615a444b32064d8bf4a44e8bb25e252444d10ca5d49b88127a514868145114944484f87d1292048393b0ea5a89494508d3451d0c92848d8ad0c30572cc8689d09e2d44086511241c818ad1ae4c888a0a13e5c8e209d19d2225f99217650883a7e4f423d2525e194448911ae2b428c4f8af15a5e85f8bd2d42bc26cc915a2745a93213e68841cbd2e44bcc32361a230d0f0c92cc63)
(k 9 29 0x29a3249c96514a4ec8e8d713d30c9f85197e246324618b2a5e5ec9f8a3326488b50c352ca084c81025198627c5e863971264890a352cac85a91e17a65a521220fe2f4c71461969f93b282ae83885fa3e534294b915a2d4649312822bca90c317e888b308f51c8885c92e2fcaca5241c508cb1022d45684b94a19235c61a96296444a388118e2ca64a660f62f64187219215e284569471023888e15a3f831aba17e1326495215e30cae8d70c352c8d12f1114a4b315922241c32d2312e51c3f86895243cae93e2522225793f21e41c908951ae2045f87116a2cc569050cb2949b12f2465181947f27a2262b4972965ec27cb51660ea2d459a520cb264d70cb0e42946191a0e24a8888912fc25d6507111c0c235a821862fcc90c92822cc5f95211e222359468f93a27a2e50311b12923c5184c97a20a5684fd1f20e40d11097284294b30bd26c6b85e96a12124aa396520e23cb9090a3e6588d8b8a3a0be949522365eca98b307b294838472064f465a765384e8648e21d4b293117a1743297128e414a08a9112192a689092323e9b865a722825682f46332a2bc5f8a728e1c43a88d29a27c2b89d4942828f8fb31c32448cc74442f463aa636e474a48832be56cc591f2ca25ca793d13e5189288f9528688f89f25e10628d2311f4445a9334a4146648a4a464843252515a35c828c72e448c9791f30cbb))
(br 84
(k 9 35 0x4f498a0a5391d0e22ca8f89ea82534102659261266484c5390a1534389412ec2f4649321322b49d11d0a724cd106585691e4989e91f11a46c6893a27abe9290c921c2b49f11b41c2cc9b2a612657868a1a05732ca310215a274d715651c5c86592f2f432cb504389d27a8f8bd1564148e93b25217c5695721a41c318978a34545990322664cbf08309332c47507236274598992b25385c97d2b21ec7d88fa7651c5588191f4bc8e898a1a276949530cb48c2844f47110251838a2a5db12272518450c26249e8871062cea093b0c62364591327e55c625292fc28c23d29344414a095a146388970ad27c2f4b51152bc4bcd729a24c23617e4793f22e43ca99031263f89b06a3ecab91329a53c4f99212f1fc4f8ad2761ec2f96b22e2fcbb11b0d728c46cbd29c454a091d12f47c474a71414f4a991308124c2ecc941c0e25f8bb27429c990c1a3e45c9b97301d12608650882a629982953304324d3d04989e45d930bf25e19827c934a49d849a1e11b4cd3f03ea3e2244dca713a4585688f9322ec9d87917e3244f8be09322c9d93311b4fc53021a520a49b8c616a294568c09292745f8bd1128983f88f92629c9111f0bf274568bb12641996af8204a09462b44bcd71392f41465e94224644d4d0ad2745388993d1f65648297529a59c5bc94a5e20a5094912947428d3b1411428a8a4a1e22e4a451afa166274325134dc47c50a1a658274712822f429c9b15a4c85e8c090283823d2f106524878af22e274534cb23a22e4748f8af10e2ad7311f0a48384e95d1668a8a715a688a491d0cb5045394d2457b)
(br 77
(k 9 32 0x11b27231c28cbf23a2229094b1ae53c2b51709932c32d3d1112ec22e9e8b5a8e46c4f4a722a1769ca0e22e46d370d91962b44a49d0c91722649b8ad17a435470ad4f44f50722a8988e8bb40c1b2204bd17235c5f85f91e50a724689f17a2444083f8d948c4a8b9324a293f0d917a8789493a0d7495030a3272b5847a9a24c40ca70d92b45285f976252a093d1394144951d24217a1929489d2822645690514a474ad8a721e4f4cb0d928251c87a2227a1b24f451a424548188ea7243c8993741d510539965448e8a12ea1468a89d27e534a490d1133ec5d89124214e8388ead626e28c908d117631d530cb41428d411b226ea384f51740c17694a4625287868881196364ad11311a5051111513728a54ca5a521392fc9ba8e2b4ad846ace272a793d23a27a878649294fc274cb14e26e5d8545471f65aca69a327e0fea990f32244d0711540c908c8929445255ec20e8e9752a64c44789922a1326594d1f620ea38ad20a28ea08839b223a2f46ca362628788791b44451d131110509929e93a0c911e5045c91b4e4888ad48d6d)
(br 168
(br 63
(k 9 32 0x3ed4110e4549c94927a2bc9994521a4749085ca521f61c48f93a6188f97a1f64b98512f0812e4448ad2ec15a56c4ca5e23c4493d30a5cc8691d2522bcd911f132418568a523a4ccc091511f1429c90312e5acd113927c2744a4b917a2b4ab04c97a365130569726b88f94e2820ad28d3913a2729493f2664c412928d1f62413a89afe316b5871242524aa90523a2b244d3d0615148697e1ae87843ca70d114e8f8ab0d922a2443b9851427d96b106252478578b917a649330d944c6952111d4f46b84e8479922f4438912fc264194bd2b428c2aca117227c449210c25da4a14e48c4b93913e284a48c915e2ac9990f20654c5d8d72265f51104095a1743a9390ca23c868911a23245f8bd17623e48d4521e15f28d2904fa521163444f89347d5b061a3e5385089d4cccb04dd253248a94515a264a08a714a5945151f12f5bc4bd0f0bf44c2664e88997e88890a1a0a3324358d91aea98528af1028e88e88f2ad07)
(k 9 28 0xc313e4e4838619962cc99844c9924430c8123a2526888fa7a4142285d10e2846489922254c3593d2cc989290f61442e90d0c93445092320a35c8e9471022251504093a30c6895a1112748e97e24629a898a68a347c5691109e4746493929428c264b30ad192578569161864f4269051a24e8298c944432c5ca0e1965084e90711f2b4d708f9662e49124c14a1d4518410be6593717e144a99410ae4a4142519721944e85d10e2246b8af86b30c534ad2225d85992f22253c324af27a27c30c9520e2225d84a9ae26e4a4bf0989928188914d27429a6494216a68828d252e425e61a0a2b4d905ea2a364a285ea3e5344e92123a4a42946c95514e2bcb994f262284819151ae2465691e43c2bc56a26094921102a78870f65cc5313a1dcc90bb09d224568d912920a9888b1225ac9094523a5f84c8890992469484889913a2fcc914213a28cd104e946a6894a3a29a56a4a0ca0bf3648fa5229c44c992f210429c912062044a8ab14a1dc6b8ad14254cbea220d12745288f4342fc2744553717e648a6a1a04f28d531123443451d1152ac2ecd70bf29c4c8ad41c8d))
(k 9 29 0x474a31392b44a93331c9985311f3ecaea5e23aac8bd20a0b93ed290519f6c187da0622a4bd5306190323e23ea691e8b88f90626253808930d1f23d6b05697a6b89ca7e2de90851a1a0935351304bd6b504ad9452aa5249892921a484ac90523a17c9f9132fc8782454117627c9091d1464342ed050bd4a44a50f0bf2749f8a732c0fb5cccf96f20a2fc8196b4e49f90f26644c90a8e11f4cc2fc2ad13132324d90ad32c9489b93a266538568a754c534478ad28e24c4c92913a0c2449391394ccc3061a524bca98ab1b226e539460c747c47cc314e4b859c1da6e31c8f90d2624bca0886a2e8aa361312b45d8af15629c9f92f0c652415a6592635c4bd1321e54c81a22173176909390ab4444fc630d751c32d2f05ca3e46c5ed2f242518888a629a898ad9132e69b89b88b97644c8e90d40c35d5341c30cb28ab1462ca6c85310529ca795922a15a5d8d709ba368e8a6a1a1769482ed1f4442ad072261a21a29c9290a5254344d915a244365312fc186aa93208f0a65785097630c9785f9a22768388128a17e638364bf0ba8d89932446cc8844a722044c9072f413a31c8e9213243387b2625148688111e25e444771560ee6191b0a341c538d70519761fcbd0ca18e4dc9c90d28a29c559052362f4bf0bb13a4484449ca2a534ad14529a31c8e9a228a2b48796522623e88898aba242ac9551114145551523a1a22fd1b21a6cada4948d))))))))
(br 100
(br 139
(br 101
(k 8 22 0x16f09b5042ec9f0f213e528a10af41c4585291925c4651d0e314d1324e86127a04e93e35a820ba8a84e8992bc1a44ea0a0fa8e8952a423c52c9f0aa27a1f48288b0ea57aee2a49e9152662849d0e223c4cd132364a49b87507157c2aa5e38d312324ac9b8911064f4908a10da1d43183195e154838962521295dce313e4dc3a8d943c0d64b97a27e4bc8f84795e284870e327a24c439311022c24e9860af03e9524c4972822b9071761d49089109130c23c8709b2f4274a131427531276619231364e45d87d06b0c31e4828872727184f21e09e4a8bd097284504458952a430d2908f3128a91d03593a454af08114f20e4e9292d64dc8d92b4bc5bc25ce323a4a49193e2be5045148f1861363c92f4ccb7)
(k 9 25 0x419452522742348f0af1dc24c4e93108f2ec8e9362be528979721365e84795606b26c458bb4dc9e84b9c615e23eaf8e330c15f47c4a5134445e8b91561b24c86893a4f80ab10caf25624d2f12f27c7189b2a427a3642655d2764ad2f28a4751906315630d1b0971414f48d89d1362ec958e312f584c512f10e5db0664cab93b1672f44549f0a947c4e97311f2bc455530a91365588a8af26427c4ea2617a998d903f1562a48f9c613612a558a115e2449085720644cc50ab26e4bc5d897aba2aeb09392662ba4c9211a28c8478c713e11e4e8af94a26436462841132578a922a46a0e061a3e478a120622c318a92f654c9982e97b44c25cbb10353c4d8831c62f50b11b25e87861c7708aa569189c84da222f4ab93b54c5d57f13d5cc4ac9ea5225e21ebd8d62562641d84b0b62ec4b95326222c1989f1566c8431410d96749d831aa69b8a993960c2724bc4c85d2c24ec9ba9e4ac91a3217327a9c8bd27655c8892f13e9984bc4854f272498aaa224dc4453306b63c30e4992b0764dd3b0872665589992b3065d8998c55cd0709d2224e45788a91e25c4f8aba7a6189ba1612a14d484a11865044c8c50ee1749c91d32e1268c9291574cc4142ad3d2320fc8e8874ec53c9893e20a514a695522a2ed231532769b8a694123653cb08a2a624f4ab9193644c51109c8fe29e8895715925d2b08da7a1fd0b38cb7))
(br 131
(k 8 27 0x13311e28ca094316157c65854c9d286254495332ca5b91505d90f0990ea5b8c197ea88b688f50490a5e2f42dc4d8bcaa23565445ba66558a891509d4953b14d24a638ce8a3a665e53909d98e126c197326615c4395128e32c51a3e2662ac9d943133454898a527247c879c612609d5945d9212f60c49c8bf1464ccb70cb4ec5ea5605750c4d86b09554c388992b6156a393b11521c2ac5798a206b989e9612a64542786b24c0bf4dcc5176518cb1032864faa221cbe96f1321614bcb71434dc9094b15255cb98baaa613e5584c8c21266590f27e2fc1424acbe88d2ec549752a624cab94b27e819021471fc4fd030ab24ca98af21e27c4f49f867132638c60fe31c2f4bf2421746593f46c0f65d90607d5942645d2f640c5189ba5e1dc418910912fc46ccb14a27c579b20f68f825c5193e4949093d2de4dc658ab0bb4fc4ec9f87f31c2dc4398a2ce8f89108713e5290f38d1d)
(br 135
(br 75
(k 8 21 0x5e91f14d32c4f86184995e4941264e8c309b294cb0b92f42dc5d4a42e48e94f13e1d43d8658b323e4643b926624a6a760a9a52284b717e30c4bc8f226624599b22264988f226658b317216ea789f23e50ca38cea761dc488a12da464990cb1514a4a99c62a20c6a195316662430d1f16738c5745bd4d5b454cc49774ac9d88fa361b2af8658e34848ea2229e1468f9a71b22529085997a28e8889eaca16e9d8598b72ca978948630a338c5d42c2dc264c31430fe6589b0ee54c21cb30cb38c32c6194621628d4f13e1674bd130211c69885b89f14642c578b9226236718b324c50c4ad2944505)
(k 9 36 0xd912525224c4c88f0f65b4af8fb1054f4988d12324e8e31192565291f1052e44a4c5123284284bd03596e1043b8e32da1ec5ea1611642cb305b0fa2d89310e2e44788123a5149b89517e2cc9896e13a3b85babe136b684d9372444a48d0aa0b726c5e8712b657c528bf3125b45c8f20b6a18578da13f0c61c43d19c8c8584b712923d3d04f49d246474be9370ce2e413e21c4796e2cc689312b62943aa52234af0f2154369190642346c87947c4a4a309b146254a28b91422524789113a6281b23b9661ecb39471362742b828c2b2dd0b0a517714a488a10322e45195305293ea396726e21c4e9c6a582cc910e32fc25e85946166498858ee2842fcb90b31863f823a6e11e4385f97a25e24c5189ba162fc3647717351c7d91927a1744a9930da5b85b87712224c2dc35a1629e5c9211424742448708f32cc505b91e2449089517a67c408571c62947909294d2cc439130c62945091f0f630c4f8bf12313224cb08a117e254529b22964eca3a222442348589313259c9b91318647c4389113d314af91946c444e30da1222565ba5e0a1364489371292cc5286d23e2fc71996b789e17e03a932c095d25e196126a58772745f8b2a7a2165c88e89b196628499421264952308893a2646d09493a2647d98318a13a5f8459724bc9e8a15bc4bc1c8a11fc24cb32dc26c9e87917e1743d8871422642c97a1962fc910e32362fc659471262744391d0f25286c93704d96e2646588f4a44bcb91374748c83f9054f42e59318a578c203b9290fe6588f8f69189ea5e54c9b94712928c5993b0993143151d04f8479c6658af24c38c54c9346c252479052321a49b94717e50c32c7d30228c3b91d0e22cc5096e11e2dc2dcb342ca9))
(br 99
(k 9 34 0x950a52fc238971c63ec2085f0fa20c3b93d2da8f8f62cc57c9313a166858bd10b2e42bca110b4dc55838c7122642c9f0498e2274858b91562983a88d53c2fc630319762748589317a1f47d8a11722ac4acaf26e4d842d111662ac26caf1722043e84197a28450d4f23a4dc9ca4a16624c8890b24a38c20a24d5f46c42d1f09b21c42c3fa5e09d47c5e91a4c8498b32861fc4f95f0d22468f8ac95e282a792523a2ed1908589c9c65744449d10e5049910b1742168992517e4848ca3e2ec9ea7e0919862e43c8bf0d68f894911454234bb2262cc1764693e2842be5d8a524a4f45090e29e50c5992938c44447c9e88757c9307f07f4bd050574174bb28a97a3e41424d130b9494718b342c2845791118c21c8d87b21657c21c9926c8f0952424442ec1ec959c65043aa8e4942ec8722a13698845426d11102535651424746187b13e82849a321424c4a08af2669e84f898a222f43f8af4a44fc7195328625c4f9331ac2544f51d1c62c24f9573ec49448d4f23a5843087517a24c9986b22a4f43b92b15e2562ec998ab4fc8d95f4ec24c999660fe50c4f8bd2222ac4b92542c2ae9195f15e4cc5d91123c2f4508bb05e8fe8e849523282859210bd1749d88a9052bc56490a9e15e4f485a529b89497b26e10c4f87b29e25259849a1611e3b8ab2be26e42d233060774acbb09715642ca789351c23d334bcb7)
(br 95
(k 9 27 0x1c65b87717a244a393d0d92ca504cb24a4c4274af8e34a449533048a468882b26c9d8cb0c321c4185b9c64945e8b909e2cc4885d4ac244958e213a5e49e9052be21c5e91b2c254895a7213a21caf06c96e8e84f92b2862acbb0cb30e898928af3140fe618531221ec16e8a8571722f43d86711e13ab3946152598c512b21c528af06127228d1308f2ac11e5ecafa265d89f0b388732c3d8ab17644c2752b1572e43145d94646d234bc4ac46c658a528c5c84793a44c4f8bb0ee4b8918979232748a91d18a2ac5c8e340c2aca18b325638c48d2f18a1ac8d85182349b0ee4cc5992f15652cd915238c4c49d2520a94a5610bd4e4b70a30b7364710bd05d3649709d29640c5594327225c348a52366184d86ca362f45990e13d46c28c4891d3147b061a5640caf0529411525d92527656c5b93d25238c4550312e46c458519861c64886b0c33642c2958910d25049d17a6584bc928af99646c45a4655c3145dae62dc3486b0af2746c91e2f61eca19030c632c1ec8d44d3709712313e1dca30ae13e9d8a39c60a223c4b986146ab8bd0e321c11a519892de57ca2887364122186529c64dc9783ca5215c408719462bc9282b9521463f8bd32c1e43121468c892918a927425e5287f07b28c29ea892e1a430d430971764f8afb321b2c588b012a52294578410d233846846abe3c8b7ada0e321c950e30e412aa885112e5ec2098b2625b4af9222be30c2b93a10e11a719833162747715110e22c3f8aa2f51108d07b28c9d8951c65141a45e9522cc4e9432426286c861a2231459ca346d1f)
(br 143
(k 8 25 0xee6184389925e275231a21a24a4cb0cb314a7862a7a0ae8e821c61a5240ca18c38fe5183452911d3154709d1329d89489928e1ac48ccb2a42644786b09e28c548c527a4749309307148cb904c91e8c8548548492421b4418bb1021a24e8c34a44690b09d1dc5e8344c32e42e44985c9a21dcb30339725142ecb32521b24384395247810e6594348d1907725e8e85984b91a20c8e89d14a60c2e88b0fe464bb8950f64a48197750c9887710e5348891d08e20c9c9211f6518a915114611c8c8830f623c8a8b9152b388ea8e2225d8a5a46216898338a912e659c64f91b)
(br 91
(k 9 29 0x9f97711d17446d431972cc5bc9f9c62363488ea324c41dc4ac8a9966188d2a225655c929434a45842c28da3a32e718b0a3252cac951262535390aa89cabe52ca29512ae95af60ee252bd8fb51c13a658a31c646d3b095a524844694d15646cab9732324ed4f057a3a4ac9d9215042f4afad615e4f48e8d92e655cd58998d957c7183f9424eca793f232a986295722a12a4e88b2522b23c850abe152ba84e8711426c84397a4ec454af07b15e4ac2bd7b1366fca19192be4fc1c4c341425482a9e2ce1c682a620fe4fd410d919726ca79462ea1852148c53c23c949324945595111a2848c9b2474918e30794fc274a914f25c4cc6b146ab99913f50c6047f13d1b28d8308722f648c2e85125222c7b1711a429e3b8b30a21acbd092ae24645d90527a6042cd1b2a29d83b93d5050b05ed970929964dd4f0a1105232c22c29e86b1612cc65ca6a42196a08628d90d628ca39152c24f459a621412cd290ab11e8888ca865fc0ea12e6c87f15224c8284112a5048c88d2cc6186b0ba48c584a09231562ec4b87f09e4641ac5d3164a42ccbd17b284276598ab06655c5da9e9b89193e11ea1891aca24a9093f42c1fc4e8a32e25941fd9d68c2cd7b2762746291927a70cb599353ca387b17611e618930b34cc68c6b26250c1d8db99629ea98a60238b2aa6948811652749c8c9a0a359231522545085492932c1dd3f0c357c15c5c85b0be57d4316f172564a094523a4fc469510d64f4508490ee21c4a9391525984dc6b06b2e4b38a92862844b85d29e11c1dc9513b2cc25d1124657ca30a30ee32c6195f2ed2b0c50bd0b09263e853c932e44f88f1969489ca360c55844a8822aea38b0a7a0cb474a116613d474771614cc09f585294942861465d8b3266b095230630654ca19252b2534a29215843b9575c4584bd937256a083e8af0532a46593d236254509251661dc9c9574c419d53cbb146574a09391524cd233ed2f)
(k 7 24 0x991965c4a093127a9489f1a22ec548911422525c8584992743ec948cb1fc4a48d0cb4644a4c5095a6e81814cb90fb24c274871a291832c9d30c58448c6c93d28252c909252b63148718629e48cfb133344468298a09f6314a79774a41dc9723c3643e8919762749489f8fe28c6283f9422468187da3a5589587729e5049c8932ea5b46890523a4548187f2462ad11))))))))
(br 97
(br 139
(k 9 37 0x4c95e4ec5e9291b214b1122f44893b21e358ad8c563cc994b12271cd498b2a66c903112102b691927a1ec1dd3b17a9b857b2248442cd10af11e5681ad2b4c52f0af0e2504948932324f4629311a29c82546b15e17c448d12da57c5689d12eab84ac5b8d642ca698e15a13b1dc5ea6e57c9f8c721e8d8688954444f8aa84a93727e1fc4796e26e3d8274b717a9e882a621265690315e5cc1a62f4638bb5849e8894e446cd10d924221d1111b1324894e0954e46c91b14e8684aca71a60f69e95f13e4348c94d20c2b42b6504c70ee52c3d88c95e59c9d8d0ada2f41322bc6b2b42f91d4bc56d8f16548c554b6885a7a2463b9730d11329ca9a18e15a4f90608f4649e92e11e888888448d62641ec8312e698c509524253a3e16e0c2ab89ba9a6244688692e2d4558a721e20ab690b12346423c2dd4d13c55c5b09d18a349151761269c85b8d927c4849fa7626e42cad14d47c4c4488a5132889c60d62bc20a242c5a3246c2953d0a55344498908111e4e8710414a48e96d3644a4c511d14a2049c9912da56d670af1372ca29c6c847a2a0d6209292fe5b86294b252af9912da18a23c7112f59c4cc62ab65349908798a9582dc57932aa88c95729a29d1f1290b507b2bc9911625d0d119069504ad2620812664f44349923a2c26291f4648a91b2aa4c45694d24413aab92f3444acaaa222f4cb)
(br 135
(br 75
(k 7 21 0xa51b23144e8870a5937474196b0a5e4c865a7a24a32c9ea5216a2bc890cb3444ec3d97e26e29c978c525218ca988f28c28c5cc990ba5e88e8d14842363890b12a5b9312562744088f1226c9252c22343c85b94a11b2529593216ea38958cb2ca474a692912a718bd2da52450c719892da204468bd4c421c719a216685a221c64a4b90194d9584468991371745858332a16e4989094e2442cd0b0a538c50d110b94c505)
(br 48
(k 8 25 0x1374a55517150cb691b1235e4a498328e3ec5b5311052864dd4d07da963456523210e46cb283fa528f81ad054bc868a5a7a3144a434d1b26e26e5b85b93a4bc8ca1608f4154515723634498943121444448bf2461b5930cb23e29ca3842ca71a251d1115a13291833a9a21c444b309915a2748c8bf27a5b8828d90ea204979723155d0a71372bcbd09512251ca684893222c598870f24bc24cb717a64c88a3a0952646589b91d11d2dca50a534411cbd15a16e9184c90e31416e9b91f42c11cb30b72756f)
(k 9 35 0x1c419cb712b4144a537274a391f12a155512ca59c418651c623c4f89510247c439472c23f8bd0b72b49e8829124646282cc5b9112745ea1616e9084ea6210211e4c9a60fe21c418811a62244f83391e2fc224ad17a3158107f0ae42cd10d11b438c25694a46132205112621549e9450265a82f4bf1974144985716e458458aea0a5c84e8ad0da2bca70670ea20432c891a229c2a8bf47409f2323388d2be28c8f86318a2529b8478c891125e5849142c4144dc57acea882bc6734424c478ad10b4448752c10e2fcb511a34c5287f0b319c16c9115e43411ea5a6e46cd914b17e1b24687f2a63142394921a18a5193d0e342c9b92f2863ec8da8e11e27c4a93d2162943f8b31f62fc5696e0d152c4885b9433643651911911c36888a161226291b1a61fca707b12228c8c8d316a19c5f87f2e418a50c2e4b721623e478af15738c4753752c2f47f0bf60452c52cb744428c9b90b11a34c5f9810fe8285b8469222e45c50b17a124578a311d3146987f302538a591123a42c718a72364fc0c981122d2b6e64c2b0598c517a2b4448951fc4f8b38b313e16a438bd15a1b2858e352c1e4858e30aa3644e8320ae4583645b8ad52c4705ba965c82b9a211e11e439221c6a381fc9d1662b416eaea225246286d0f216e5a89126e474bf08e8f24445b8070921b42a81913a1fca75bc2945691f28a4a45e88c97223e5a8c50c52fc244658ad18a2e4e308893242cb70f20e2166858a51262f4a387b2da57c6288d23211c2d4cb1724bc2cc4c8410e24345f88713e5b9b210e2f49e92f0e251c6885391e22256859b2e48c4585397e5dc2346caae17e55c2396a086932104d914a2b45f93d2dc29cc50d142c2dcb95bc2942451125224c469191a61fc1fca314e21c14e5293213e5e84f4a52dc0c67195a246628b95744f)))
(br 143
(k 9 28 0xa088713a579431a620c478c52ca2d41d4952645d8d11122e427c3b9461c632c28cad2042b4470a30774bc868cb1414dc468d32942647909d2be28e9d92510e5f8408b913e5e8a584fcbf15c3f8b91161eca689912b51cc39374a45c44392b2325b4a490d151254af9650578bf4e4a19690911a29b9462525946889760ca084354320421a9c8d15d42ec4f8d953415ea596721ab793d0491292652f01e96a7189fa8a05a9c65f89595e62c498b313f4dc518a2ace12e8689ba5226e2cc5f8931fc4dca70912f41c6b598a65a3a13a2541dc5d88913a1d49d8b34bc274713064949493d2426391b09317e14a1b215caf38c5d82fd2300a32c9d12966425c390ab8e20ba688910952645e8930722b49f0bf15a2a26c8aa2a22bc718fe1a22fc438930fe1ac5447b09f28c56a8e1571c58b0bf1c6234771291292fcd313b1514a46988f28e5385f8bc9a648450c7128253443a361a62744798e22a18e4e80e24395a7184389f25e6c82b49d31a5cc4acd908d2fca18a723a20410ade12e6988d97a18e2a8bb5b51109d04f91e528b316a2f4344b90b314c29489141087344448bd2b409d18a4a4b28890f452aba1743587912f184990b917a20c3284f16a4bc6880ac9d2b43b85b1a609e23a9625e224444e325c52c4b91d2865382caae98e5a4a894b1c64fca28a72428c89492f0992f4a08950b514e8896f46c5342b5412525248ea7a2222ec5c5291165189292f40d0b)
(br 151
(k 9 28 0x2b22dc2249d27a55c92947082912314af1b29485b93a5042dcb34accb2324542e8a31762545e8a523a4b931087444196958c512a2cc7908893a4889ba06252a28498499f61ec9997210e85826e8c9311965b865a222248f12b0d928e3144550b4dc888ee206558599391961b22395f22234c264fb2628d823c8893b42c5695f13a4cc5d8932624f4958cb172474810bd1322b4988b92664548c911059a86859471224f88e9030ea68851d370cb1574dc4091515a5b85ba861b24f86c9f622a3385788f2ec9990b48c48c2b447882a925bc9088aa4a2f45ba162ec9496508f24c57894a224c44444446b4ac1ad1d31c5951122a1c44486327660c8e9055443655b16751caf9491a622aa189588e1b240ca89054c4364872322ce2cd1b11b4cc5288a88193a9e8c594311e11d2909b9462449493f16a2cc3489d10e23cc50a194651c2d8870d218c988b311e2568887b0d1454b786115e27c4e8a51724b82be6c8fe23c3d8771a627c5185511a1743691d16a2b44a85c92e3149c9152dcbf)
(k 9 25 0x9d2fca390529a9f8872b229a46951276718c522a4a45652516627e8e90308117a2465292932c2066594708e3146993929c0d11c4c72624ec598a72b64546588f2a22462349891d3644ac9fa6646c4950344423250d3f1a62acaf84f2de454598bd24a858970a71ec5185684ac9918a2ed3f21a4649894129a12b14e24c998bb15e9fa5246c9e8998bf09e52c578bb2628290b0c727c1c6638d914e52c8f12357cb705045f8c217e9c8ab12a17e518ba91d45490a4652c5d86592525c2dca729223a2429498e40c146918b32f417a5f95a1232fca086111d59c2fc970d129cbe8438bd4f41fcc711d12e9085e91916e1a44e8d91661853b0a317c47a3623a264948b929625c818d953431c8d9512522ac5992b27232c518970a31dc5c8bd05697e538568e308e28c4e52b2bc1dc48ccb15e5b8bb05ca564ec468bf14e2bca995117148cd915727281a0a1b2266364610fe20aa49752b247455d4b07f4a411e82a2a16ea18bb11b25c46c918bb29647494823cb75844b8d1112b7822cd94941fcbd11b29c63d5f27640c51a169b82828a95e4fca490317a24c5d93d1b243448d1b0af5442dd290af29c4b9251a60b72bd1d12327e4f8a3196314fb)))))
(br 94
(br 133
(k 9 25 0xa70ee25c2451f16a364508a922611f14e20a4dd1322257cc728626c8b94b0d64c94f10611f46c2852f27a1ac25cb510653c2e8489262a40f2174c795f1eca70a79428881fc9926cd70d714f444b311f26e9f84d88894e2945494b1252648f92325e24c5994f43c18e2cca28771122e42e491089284992824849f8a721e45c9f1612ec4bcab0a717246c5089b28626e29c449b5087454af93307b26cab88fa2e0871ad2f11f12c9f8899766389f07f17620cab166166878ba8a922284a89570ca2e50f20663ca295707f5bc5d90257c9185d889ae28f89ea9e10247c4b03d4cc5149312123e59d410a12824f84f94114d43cb8a9610e888a193d4142e4534990d25045051f0bb5c42051123643c59a5e0891b2898bb29e52ca093d26e29cc09566b95a2422e45390f2365184947f296444a18a324655c27a5093b0a150c629290549ae5ca1e0812852f0d736443c2825ca5e59887840a5e4c8918519330b92e25345153c9e84110e132878bb0998d328627a96302504a1ace09928cc98ad0f645c6993d12e50c59a5e2c253c0a66b8ae34c918b90b25489e94f20a2b4978b313250a6e14612f35cbb10e2b43e87f0b32949485994e26cab0a72662cc4991729609b20446a864449092f4fc454508bb0ea1ec21c7f0d21443c86c87d0ea408978d6176538b092f50c4f48a9721a68b89e89b8fe2848a91d24650c879ae64428521222248a892927c26c4f92f31cb7)
(br 130
(k 9 28 0x27c2565b8c70b935c2889f0cb2249e8a91222768b86394225e59894a4249857a9250c32c5b88b1ae544908a14c4674bf0af4dc9716e11c11c8914231c25e5b943246958698ee1a61dd171f616e6b94f0321a62284e4ad26c26d570a18fe0d6638d71a68d8988b72ac1a65b8872765ac9191732c1222d93e1a6544948ab0af2dc55c9b12f31c35c7b1f60a94bccb0af16e0c89f24c2565b8d32a250c5fa220fe244b345415e284469211561945683f4bc7d91316652c0c90309e25c4f89b17e244a30c893287845d3707f32c548bf28628624cb70ad126878878fb2062bca987b10e51890a2221e35cb329c16e3f8972a651c468958ee40c2dd171563ec539130c75b448d510979424449ba7e16e4d89ba8621c598328cb2222ac438b30812dcd70b727c51832cb7102548af2ec4dc4ac888bf13725e24c53a525b8a0a362ac2dc8712244c2bc7b1115644dc5b8558f6a881e4b72cc4f90f14147446c4dd292a225c5389f28c564a289baea444b69511121ed2109928626e51a9210246ca18691121153d12f3ecd9)
(br 136
(k 8 30 0x17e29443c5fa360932dc2ccd72da494a191f15e27c2bc3f94e0a74a5910970f220830a922c2839321263a817e8fb4215a1ac4d8bf4544552924229cc715d07f06c658774bca493929626c598a30a353d1515d13c5858d27e1a631d330d754435c7b21e1022665b94e0fe4bc4e51721e47c3b04bd150f25349098e3084985a18e4bc5190729e44c9f84f23e43c458b512447c47cc768447c8a9473424f9422a635c3d88d0960a54bcc70fa484a889b08218e898a30c25d825ca723e31c6505da264948386710e0e42e8bf03e90e8a9291465585585b8d316c27c451362561569297e34aa197515d1563284acb72be26c469430326a4b794115640897aa617e2ac1f52921c52cb997d1365044f97522a40cb30410b24c50f131256b6850d3146c90898a9a15646d1d07d17e26c5385b94353cce84d9ae2d4e09a941c2ba2c991242494409412ea474b691547cd9)
(br 142
(k 9 25 0x12f18e2be8b8bf13621c6981a9225042051f18a102328a293736421c4545f8f62d4538b346c2ec2fc8111f34c5795204ba5e3d93f14e43c8f8af0792725049188910e638b32524995100ce6286d28622c3f93331ca115227e29499936142545150d743c47c6b96a16a6c86b94e09b1844bcc7122504af0b512659932142264a889127c10217e9185d94a27c7b2a22ccab0d90fe2aca884527226e244af0812844950f29a47c2052914e2ec294b309127ca304b93329a48d1b0c209228c1ed7529a34cada0e06a62a422b20ab0810fe3eac22fc228692a41889b1661262c8c513f104264929b20c2365910414845849293d22a4e4c88ab2421855109b31c4542c2268990fe10e48d152360fe9b8751c34944d9021466282987713634c2ed0709b24c21d151f6638408a8a7e5388393e27a0fe24d6132e62cc283f2e65fc5293f0bb35c4d8b314e55840a1e5096e24c948b32864cc818b4a2a9789b14e1769f84385d96ea88448c547c3148f9a1276294999712a29188f821c9714297a962c235ca90a226e25e5b897a8634c284c52a22a28f89f91f1fc6b0a728c25297a1e12f2849f14b10e28c28c7f13ea084088716e504bf1150c522a639222c2224109930da28c9188b0d26044b893061534ba929484cb)
(k 9 24 0x2be1261063089b12f31c1812b26298e50897a3615e6c8811224548781a65c8810b631d2f25c991760b92bc226a69260ec4d8bb09229a47c810a955c4488708d31c8d9152b415e15e6b94d29e1fc898c713920c3b89b9364c9211762b86b91315234c4d9562521b256854a624f84dc9893d5845694e1424989b34c2587f2b21242e93f13e26e5786ba3605735c8105092620c1e4b910226c20c5711216c4b9150ba4dcc706bac2244a08a527e27c578c726431c2bcd944c0fe6c96f48419ca706706724c6289f13613e509132422a4bb0672ac2e4248289212244849f15926c294b58792264c8be86bace47c810a08ab1120e89f2a41e4750d70ea4886b937236458bd8b098a6053b18910e4545d8a72364cc4f9423da0e181284a292926e1dcc884b85a8ae0f24bc9f95213662915096b08c08d321c5391f0d31a424c5d87708e35c5485514e26c7b12943c47c1ae54a7a4bd3111f27c2b22eca90992943a89f50447d2105054d31c6292265821c930f6093364b918e172628909160fe13cab0c72ec4f43b0b94a431494877132658958d748c34c34c7d262284628cb2429b82ec2e9264d8a9890972538a583b9421a635d2f13e4c44d83ea4299824cb90af264548a10af12424d3f20e0ec1529790229c5d824d0713c234838861b2264548a51ae3149f8bb14e3f89f1acb7)))))
(br 91
(br 130
(br 108
(k 8 26 0x2952f0919414dc8e89f19d2c2978538794645845088a099504a89191d4a2a5622cc88a122e27cb89212aa4647112f0e22a846d2f62445c1c48bb3a26e4bca1ac225ec491b274cb12126e878204cb23652cb593722e4cca8a7a2c2a3897a7e14a26c4e8992a222e2ece327e42c878b3242a685390b12b4bc8d1411964bc4989ba36534256a5a3a23a879170a12a2535231292565043e8ab1262046103aa5690840a322ec2cd3d22a6b8948b322a4745589590221cbc95911e5c4a892123242c9195f2aa1029e84ca1e534d307112e5f84a40d4bc851a6e42c812ea2bd610b2684069890821444e86247d0f2574491892842823e9210c20fac488a119204585291c407d2ba248715d4750a094aa685ec2494a4a4b29910e29e9721a60934a453a1e166a087711a4cc59d171362de6b897a2a4fc25cbf12b2ec478ab2a253511)
(k 9 31 0xfa38c23c3e88726e2bd17117274598a708f4a412625ccb13a28d2f27a42c1174c59d27229c8591527a0e4a08658ba568b28454a905499627ce312f274b590b11731d4109b88aa5e6590b1a6564a693923ace865aa24c8498ab95ea382b53722e28cb09511a614138c5395f28e5489b8ae4744f89892918e47523216c083d89f0fe46ca926e8b98127a4a45dc5723a2622b49c8552665345193d4bc8594718e12f275612423c88a8a92864c43592921629c3c96510224c4e91a2363ec45c24cfb36a69c5697d28a46c9e9812a42a4e304f4dc22e4dc9d2bc858918e309f45cc70ad152a3a7613a1f4534812ec25e9892b2164f4b095118e1d44089d2424a84bccb26634d1109d053996264a690b2a44d95143c27c478b315a9f84d08128212e4e4c72c24844f92f22227e4bc88a5251c6995127a43c2750b0d31fc34ca7176134a5032c4fa5223c578b315a4e91d23242c3b83122213c9c9ae2622664e8584232ec4cccb0bb5cc2046589f15623c7d94f24c2b49987b4f44cc4daa20cb29a55c4f9024f49c91b35c4cca51592cc6449f9511ae1ac9b9321765383420e842204a308a90225c35c9993927e27cbb132a184e8bb13e2344c921246c4826626c59a566392128618e978559ae46c539514441fc4c432d4f5149b93f27248426246a2229c23447a2a2568e88a8cb4f43d9432a27181153d43c50c9195912338d0b2842ae9b87199657ca19331150c4989470b659497838a1e5f828cd72965ecb593f26e46c918b328634c45c2752b1311d48d92345431c9794d28634c2290215e31aa0a660b324d0b07b0ee0c4268a0961595730af48442c99835932624a10930920ea5084d27234d3d0970ea28455d3315442c185330610b24c8812b453c9793713e18e7d9432669d84c49e9371574ac7d84fa160ea1fd1b0751545698e50ce307713a23c42ca10fe43ca50499ae5384ec9d1022767187f2fcb9))
(br 133
(k 8 27 0x22c6b0ba1ad5712a1fc9335c5195911a2941752927e266bf95514e23a464d32760ee2e469a6e14f4ec499c618e52c7193d2525645483a9a628d251294844a44fca78b52aa0ee468e313f52d410f243c92892a3a4f49098a2ec4746990f24630248c264c714e0fe8e9334dc1528e8b535c4ec9ea9e26e8a8978d72b29086b9760c71c6594539324f48798a5087193714d4fcb29292824bc878d750c584978e292a5eaea9e60d4b1323145d9369487715a24a308559422c2284a998f2fa644b8a8a46c1751512913628c8d0aba4ab388d9295044eca6aea13a8c88d91914f4a4a509d14ab28b08629425055909f2b223287a3a1725645da7e2964bc68d1945c90894840a4a46c4394313e23c9091938cd90b51a62ecb395512a1c66394b2824fd11)
(br 139
(k 9 30 0x3ca524649d11626c56849a8e48cc89752ce4548e8c186583c93a555332624dc5588ea7a13a2d447a521f4438a5a4612924d532a42464e88d29a51c4ba222664547f065a5e21c9e9370fa4a4869a60712224bd4b322174698ea107196548ad29c32c94855a5e5d832d3d27e7184585d91d2a495010c9d52cc897527a13c2e8951761fca984794f13e7194729404990ea093a38c3f897116254c512f2226387184e98a1343a88b0a599616432d2928e4548118e2c28889b045a823143f92914e20852852a2243462b221a64a865a7a29a5dab208aab24344acc5196184d689593926657d6513e4c8bb1024f412a718998bd9c69e87d11a21c1a49914e52c2ec612944cc958a54bc176a6b120bb4aca389f0fe1dc87863a0e22a9b97308729c4f54b0a72ac25699a1a21a5849b98a15e46d671372365cc9e8cb2764ac4f53f38d1d05390241c2ed4d2362666288f246274d70d79474ac3b88111e35cb08a71562744ac999c65351111529a4bc5689b1c64f462a625084a46b13a534264c514e2847193d0d3294988359021423c9720e308129caaa7a2744698d342564979192625c4888c52824a5210b914b29a296a095f2e608c8389bab218c95a662ac3f88b08a9029e86bb0225eae8970568c65d88708e8ee2c22364bc2ea52176a08b94ac1ae9e88d2cea685090e2b4434b094b08f54c4ad731974cc4cc472362e50713d4649312f09d2b295a2225e2e4c093d23222c46835a5211a1428e852a822e44bc990991749490205d4f44a52f3022e43b12f2ac10241c3a94217c2884132250494ab223246d710970792850d12b444d31292564dd2311d04f0fe53d3d11a2b45c8870fa2664789e8e24442f89f38c1964e8b52e648c998e314e2e45085d4c42cea6852a7a4a43e8509ae2a69b850865a6e8e84698a20e8c931484d9)
(k 9 32 0x12f34e38c5d9392be52ca88a711532c06b1c62564994269871a7615c2b26998e484458a308e915284950cb294494718a5a6628c9d0909a6538498972ec31ca88cb57c4e48aa8e18e4e4ab41c29e282958d311623a5d8ab266a395f0fa23c284cb1469184bd071472ecb512f14f48d570aaa2a9889595d2fa5cc9094d27254c4ac8aa66504aa9252461425588aa6222c5a8570a129cd713320e35c478ab35e2cca9831d2b48cc095d2724c4b383929655ca08a74fc07d2752b1c628c6b8b54a426435d311c629c94a3615d29d0f17e25e25250c9d32c3d14e22c59893146126204438a325c2a8752c224a4c93310f10227821e4b93a1d5310a323450c5850f14b48c498a323a5a826529166234569a6246be859aa612913c5a9ae24250c8f0751532b4611312ac2fc4846146c1e4978a314e2b43b87f0971aca50d711e5d8e3092a5e23ca18a6aa64844849d1462be0e2b08d310e28c5a97e24a2b4658c202b2b4d715f11e5d8929c613238d1d41c23a718ab25246c988948814ac5648d454d9))))
(k 9 32 0xa14bd131662d4a789b17252c284ad16944444c7b11323c4186294e38c4444a4498c716644444c772ca45c44a5e14d44cad1112542654b1255d4495212364642ae4dd2f2c221d4112f16631c498b92422ed490bb2529e91d35c08f365191265c8d320651c9f93325244d2f1375344a88d93a38c31c9b0b94f45053909f3ec5b48d2a24c42bc5c976176274ad94f29234c71a2213f31c9c8b92cc23c889472fc2e85083093a2ec31c3fa5e45c8893b2063ec4b84f1c624c468a71a623c35cb911527c234890c72cc2744897e0ee1125faa25688d95203d95e4644ac9e91229c8b91b10226c498791172b4cb0931b25c87f0990993644093a22e2749b85510218c5088d1361fc5c9434cc488274af13e5e4ad92921e26c3f91b1122cc438912a4232659432ec46c53a161a6a38479560cb2744d8d302913710e719521fc4bcbb10324423cb928e17238cad04f95a539112fc48c2bc8f1c62cc9b8932164744c9174fc55cb98310e30ea42c9915a4ccb88da922282184b09812720c53d2421322b4718a720427a8591d12f57c4f92111a5089c91b5e425671a22059926958bf4a438c699962165d98e52a0a0659762ac8a88d12f14a48d0312e35c949110bf1725789491534c4644088d17e57c4d87128632cd90bb21c2fcb312f14a498a10cb21e4c90b414628a728c8f907)))))))
(br 125
(br 115
(br 131
(k 9 27 0x28628e2ec9d14e51cc91361926ca4a61436490a925b49c85349951428a9097a5542b2978d94f41466496f47c484a8a1a133564bea2a157266545a114d47ca1a7611f2a6a3b0224ac88659a216f47c8693b2b220ca50a2a5e25eaf93d27e5b4c095111f4ec5595913650c86aca17615e21a29a9b97628c47c933245449b97d16a204ac8ad5b45648f9912642ec8713369c4cd3b0992245488f97a15e2e4408993644845d94a26e544328911022f4a989d11e264ab8932ca5149b03454d17a56cac9492725789f2aea1a461371a219228cb29432922f4a1156a38d732a30257c5197f5f44893f36221cc892146c4f447c32d3314651cac8db2464bc990a92944d8af17a0a935c204bd2ec26cd911b1b2a1865a1a17a2052109b24628c8a8549b632c54d1b2062f4484c4838a6e4e48d9590714f45e97624656c48a1a364c950458c2a2ad9372be4f435d4714340cc797625ca59572365fc35d6f0872ee2466b92616f2ec9b09f4ec324af0519423344b8bd3222bcb68a92a25651508110d192a8840a424f4a293b1c44949114309f51c56490a6e5442ed1b2962449da8218304f4349b8ab13727c27d7b17a5bca68af0a8a869085cb225d93b12252caba9e1765045b9452968f8579373451d)
(br 101
(br 133
(k 8 26 0x29e3345b88998e57491849cab0a31665748a97b0d69b94327659c90b1e1fccf9230a608c898a315621c9d94331ca281fd152425149dade27644c970538fe8eaae0ba23a57c892ec1fc4845998e19a519672ba0fca292906898e544a08775bc5d85d93e2484a48a93b24eb794f2b428c639372ba4545693b24ebf8938c712e27ca78b3332514648bb2522f85047f08731c4f8ab12925c93a7e47c2665088eb02524a894128623e545231262be544b8afa1491551c4b892329e2243c8b5264509595bc285130a151413a8296f2921e451093a9e14aa08892a224e569221b621cac8b50f2145290891232f4828a528a9085bc670fe274ae9290f228c489a2a685088eb2e5544754d28a184225510773345343355f4f45449d0911425689996f0f24f44b8c74a49081f4bb32525)
(br 147
(k 8 26 0x4489916550c2b4d14a44f51f29223e8e848c568a94a45b8c914a9c83297623e4e4a10c914d47d6d0bb2528d8948bb4c427c27cc2a5247cbd11f05f2753b0ad5345d9733526457b2925749f94b0d6564d895133e4849c91f5042dd751411862ccbc95127629468921292ab86d922246156236828bd504ac97f23a2ec9493b13e47d150829324a46497d31e48cbd95923a4ec55c8927247c36c31ca51422ec919311a24a4649595345ed7507f45413aa0a929984751f4942523448923616a5ec438ab26646ca792117648c899492744a50d0872cd2f)
(k 9 25 0x2260e25d85d946519862465d8e25043d84498e2cc5584497a22d290869291c4c90449764c4688cd2964f4618721928d807b4a4891262ac2e8792d44a8c914a2f4550715b40be1ae9784f13ea188f2842ec6d8b3192146498c347c4a45d94e14a274b78cd0ee4ec2ecd718e2cd3304e4890d21e42251b1260ad292820892d44e9322721a53309927ebd8568c213a30ca091d3340a24c94123ab684e8b514e5084f887186246b1a3e05691250d631b667cc588324644cc70b19392361f4348a12864485f0ad24c3b9412ec2ec4c9923f830ca315625c5da2a0fe29cb695923a52c278325372fa514ac90d1022ac99aa2294ae8bd12e4882d45083b9164995705d3122f45694f2768a94307d15a4e84b94a16c518a712922420409451a361fc4a4c914e2724f84597a4344e8ad2ec29c498b51761122ecbd0694c42ec5f11d284d705194a2743f9a22fa5bc4b88b14e4dc4490d2366682ccab1921128f98917a25c4593b2864895211b25ea182b52f0da484538671164549307f47c46c830972cc4848da4625e50c9195114eab81988307f1b62189f29e2cd3309985f1fc8d95615f5049b94f1334bc4590d262494909511dc50417ccd29a1549086b2b22f45d87920a4a43e84f94a29e3b83e8966385487d23622c4c89529648c2ec3391f53ca892932431c484971252ae8aa761ae22ab194f25e24cab8b311625c4cd7309752c31d232762984cc7d27619a8a92914a6888f8a713a2c63253d30cb7)))
(br 91
(br 104
(k 7 22 0x9b93d2528594b29e57c978b94cc9e92914a31c9b9631364ec1f82b0fe5182ccc71468f84990d286548a692e23a1366494b12e8a85288591f31c6489315252c22d290c748c1d54f0934bc4549718431c8a8cd13630c5294b1164ed3901f47515a948a9a2a3245093b14a5791d454a5905262544cc9212b24a43b89f29a22c3192316627a2790d2864bd2708d1920ce6189b2ae4549189794d0314a48a94741422a3fa4e21a8e8c194a50d1b)
(br 100
(k 8 26 0x24ccd50c8d2bc9285f30a1c45097314f13c26ccd1525d94b0c717627c4ccaf2743f831d731762751f0c729aba91508f94f136669591422ed39057a2a42c53c8b2b2126908a693aab89b94b1432bc9993b1ac0a65c8b3106254358bb24a26c6187f28c23c5d92146c53c8f9334bc4bca6899a3a23a4bd1f14d2f429a5d8ba13aab93b14f42c49d1505d216ba86189d4a41744c84b1522f4938cd1362851b1514940ea508a94e53d0a10a12742747d1322a42853914f26c2749f1334bc31c2591e2662c63188322a2cc85a4e52c4bc9b9461761fc4e51530c1269c827d0b494a6aea22a4bc8e95f27649c9094b434770618ee58ca591b13110427c9b1422e4a7)
(k 9 35 0x2942ad1d0fa2341f505334334ad2520c222a08c4e94521a389052b220436d2927a13a11527a6686690247471322c0840b3207142c4f0728f93d26ea698e26ca79b3156514b89b530a24c47d9112350c42d1d04145424e85838a2a1f44549b0c753c8e94555c1b64ea52252868b189d12648c8696f46c2f69ea5ea084e89314111f126568e22823b892aae09d504ab8821061c84f0ad4544a49b30c47cbd2642043893d0a4544a7028c9d10215a49cbd98620a6686053d23aab84f051a3e4989493323e42d4f21a4c86694e1325e8b2102bc838849a0a988668998811b649ca90d64bc9b91b11b28c8288b12929e414ab8518ad4f44689e9024943d9152745a8bd06da6622cbf94329e85857936132539ae27222c418ad0e246c4e97611521647c3eae24a45386917619a988ad1310e22b4a687520a6b84c97a15a6189b1e49084f88f0bd2048292f0b535c2cc5f10525e4684185e976528a90389764f49c92529a4ec4d91528c2ecaf02797620c318d722a4bc4f5051fc46c9290525e8f83f89714647cdb0af29a1a41093a0d72eca711f0fa4e45791513b1d46b90d2644149328420a4c442d232864bc9ca6649c9291b14147c1fc6b0a92e61fd290cd07420c411b629e63836c66a9e484358790fe1ec5093a146528569862164849895115e51c559360d628cbd0a329cb9)))
(br 86
(k 9 26 0x12724659ca592f1ae544548c30993344986695147c5986c8a92865d831a169891324a52c9784690e2bca88cd1662d4a084897226248cd708d23e4985d8961225445d11323e9e81268f91a274c31333453328642c558a307e49c5994f15e1464789f22618e3585099a19a4986397224624e8f9a209a6183f91252a9a2e25344c8792624f415e9186b29621ca69510ba49c51d3d096122528a0a162a2929b213248ca11412a41425d902102244be8af14a5a4938a92245c44c52529cbd1270892a2b887f13e8a824d3311b57c929151362829393b2862a453a7208951c4e87f27a28c146919b2092a4646cae95f5c4a68390d62f49e98e23650c9791328e28c468ba2463c84796617a5489e93f25e2a48da620ba498b51a209917b5451314e52c278bd1764f4a08871461e49898628227e618d928a2469295d0f246c5d8c726228c689720c750c358d69312a24cca5a4a4bc124a312f1a45388b16a2ec6b8638b92f44686b89328a2d4928991742e4790bd10e46ca92052917b19a28e9c93d1ae12f30d2911355c858b30a7a3e49cc710214e5e8508638fe2ec4e88927a10293a3626214e4095712253caa89d13e2cc9c9522360ba8f94f0d627c2954d13649cab90b3442723f94f07e2bcbd89f3124ec859512524c4938a945442c5d93d1471869492750d05)
(br 81
(k 9 34 0x2a435c948e223c35c7f1b63346885c95630c126a888d14a30caf15161c51d0d09b8fe112688b91b629453852a3e2a4509412961974dc8fa8e1a28686191e2fe6b94f58c26e8eaae1561928aa060d14a53b0c94c45f430c5c8c9126948a523e8988e92923e6385d8891b6142578a514e4d859d3310b4dca7868a8e56cb29511b226e4789d15b2166393d09d4ec8191321a0d944d3104cca3a9e3447d0d72e458c6bafe44c4d8c30224714e4af068ac63f8b49211869da52a1894861a3e5d440d1507f5349989995e434639570992e6434408bd5b42a47711526c6c89d0c753c85a462a24844dd1d13755c5988f29629c1fd3314d274474b28e22628991f19d0fe1a24695d29a59c3e91326e5cc57d314a453c448d119a4c4ba96d2924ecae92322640d4304748120a102908a522463c532ba2cc544ae9412924c491a062865441d081a865445507f0e2324410a49326844093114f414650812264a48f8b3344b915f094a965d4ae91327656ca387f50c59891a0620668a1a091a064749d8911ae25ca586b8cea88ee0993644e8d71922cc4b8bd27229c5d9290bb47d3d0872661326b95d2464ec4cd032261fcab9529784bc948819763f8b991a2f440d4312936c2f53312f266614a192932426294aee25e4a4d703fa524d8a18afa96898a68d92524bc509892622ec3b9732869184e5434ec4dc2f69b9672e65dcc395f65c23d1318e48c44d33276a386c8bb23a4a4a393e2662ec61a3e296136c397b091454ac87f1764cc4dccd19213e4cd3b42d250bb136344cd90523a334a584f0b94e4488a736e4c490abe4a4a198607f26da32c62069788b0c32ac1acc70c32b64546389725e4a58f09b1a250c3f89114a2ec8d2661312526196d14a4cc49494956898afaee36222c3e8c91422445c8b517a334638712ee25c539850c358d1f0c335c0c31fc528c9136af8910ee4393d14117a2842ecd719a24c448d12a51b)
(br 93
(k 0 0 0x0)
(br 76
(k 9 28 0x4f45041fca18a112229c5a926335511422443295f13e2ac539729993f05b19227e3244f88113a58c9984f1fd290618fe31830d512822e4488a129e51c9704cd39122284538b52bc3b93d18620c559ae2521fc448a121a50c918ab14e35c318b536435cbd0919b24745085797a40c5993329e3348d06ba524d85048291d2bc6189f2524345597b0f28a838838926524c889716a2f44e95219a29d1f2162924a429a275414f44893321a4dc4e4b909d20436cc90c333430d1f14245485a4e23e4583f8a128226c57c558b34548294331c17a142558b331ca6885a964fc9784e8bd1b2a189e91f4741fcc90d74cc19aacae21364548d11530248d0318119a4f42f54d2aa4a4b88c2192578a28a213a53450cbd90329655cc31923645c8a127a3885086cab2c886b8539922f4564d92442b242cba91f1ae2bc598b925e5094d1921c44e955272475271a917254ca690b24e1946b8b530a1744b95911215e24e4d846a465e94715615e668439931dc2f52f1592522bc1451519a47c648538ee49c48893a8e6185392f23e8e8ab93315940c6691d23e49c2bc44c8f927206618cd1c57315923a3353d545250ab24e13f2da5598921a4a4af9332721c48fa823344f54312635c91899972112c88b890312e4f4938951725a8558b9284284c90a12f4468a90489862864b8a929d1b)
(k 9 24 0x50d031030d92ad5f24e4f409d6f12f2be5a84395233429cbd0a38a757c4694324620c4d92718c19c770a19861584bd3d25c3248b0c312e8f86189e25218ca38cd27a20c9991517a48cc70b52466b86da52226528c909219a4684f2bc4a52728e129534ab17a0cd24c5d0c30f61dc6d87f25c55c4e966242ba849cab0578a6abe9394b28e61890aea15e1c5330c30af1fcc904f0fe498648711262942a9666c8998891b6504a4889a7a3345790d40c2e4668c929c2cd230c347c30c52cb914226e44c52d511375c4ac82e9b20f294898a464cc5790313d15f485270a892149d2f12747c40ca70a112e4c48d2f436c9d19a166136488948d92bc618859722165384f8ee64a4a1a2234a08a519a4143c9470af45419a30d2f1a229cc39570ee35c4d96318e4547f24e47c294b520622d390bd1311429393311a1c44a8a90fe2e42acd123e27424e5594a2664f4a707b28ea18949061a229c930933344cd2309b324344488c912a1364e852a823344b84f0815b43284ea7a1b21e4bd0931dc1dc278652da24c5e93d47c4a4a39232d42f51513929cc346c8f))))))))
(br 109
(br 131
(k 8 23 0x147139324a2846a561423485711224c9e94113a24e0fca88b516e7187189e1c65289fa9a18a878bd1a72a643c638b70e349d1f0e353c29c5442dd4d47c6b89109d49c514c511f1a64f5411275bc34d2b0c524a8689ea7e18a24d0f4bc5ec628a888d2aa534478c5324ab8a08c95bc5056314149c1e4489515645582d4a10b9504488a91565446288d0ce324e31592f5230cd1924bc5293d48431c538ea5c93e1228f8650972049e8891ad45447cc71955bc314bd0b70872e50f05493e47d811341354d10f30247c3889511a25c134b716a7186589c9a624c1a4c519a17464850946224468a90876046b8fe2de43c978c61c63149095116a4bc47c6296e27c65826a7a1754f08125e3145bc5fc8725e3f85ba9e6043150f0a31022de5e89147c205150b91c42854d1434847912f2ac47c29cd319a146558cb1262f4549212951d)
(br 101
(br 107
(k 8 31 0x14e16a5848115620cc095222c4387b13e30d290bd54427e53c9790f2f43a90d292156a89892eab283a8d24c422c9317548c1a43a98a33425c459232844a51516118a1c4579c319a5d4594b08ab2a4508a78c628aab90d2922aec0a3a2529c8858710c61ec2b8512724cc4f85d11e24c668af15621650a9a17a31c5a9232624843a8a10bd2042d54d22a1dc868f20b71fc1c4c5504474950a1414414414558a211c628b713d114c487506a494a08988812a49d0c505e902859220a321e1acaa84ea7e5149e9411029493924609d1ac2785f1460fd331422525e86192f14643cb69752ae4e4248c705348c8994928a1844892517a1949e8a13142747712917a2849c92341427a9384913e5d4ab905061a4ea089998e524479450834945152315750c2f5131434bd0b05a8c34a49388587b544919050fa29c3088597a0c650885a5e2ac0651c5293148909797a25e5188b24c99)
(br 135
(k 8 25 0x4fa4e284b89492624846294f2743285a87d14a2a40fe448a90d25783f9660fe1f4c51273252909793a3b84b93d2662a49313d61c266938c512ebb84a49d0e24c4908231421ec25ca52dc16e4e89119224c8f12747c1329498e18a5e8338b709d25c998cd0ee284938c517a928938a90822bcc496d2a21dc648b7142245591651922044489321a23cb895917a47d571330a131415e448a925e2f492a522dc6386347453c9989393e16e9796716125cb79210bd52449cc723e24a1529992f514584338c74fd0b)
(k 9 30 0x19c584c517a0b74bd3d1924148e85bd2f30628c2bc7f0ca19c4bc894a4585150c711325c51a1618e25c4cd2953c55c5713924a18caf90e25e1325494521a4848e85715627c4388114a2f42a91518a0c68590516e5384153d105584a692f242244a184ea662fa9da7a564af1550f25b8a591362c4f42f0c9504484538ca276504b08bd27e8a92323a13a1334bc2747f276b089f09d1c40c329a2ac9d225510559125a80af2756110622c438820825586917a2954108995e50c6506916a2945ea4294821c3d92f24622c4183f1122cc9912a15e2a48995119a4849888b12a225050992ac3c8a1122474274c911517c530a712907f4fc41905584ab8ab226494c288726216e324558be27ca69410a640827c43895414af0f22844596d1124e83fb3e2f43283f0aa5742848123a2444183f92ea78a08b50ba15c3c9590ea2f4274c923a2a44886529e29e5588931413a9e94f10664c918a0aae4ccba94d09e44c4892502998648c3286310644c9f90219c1fc572928582ca948998f6b0852a422ba9181fd2918a8e899a0a16a5244b89f17a1f452a162ea2749c8d22664a9150831022f432905504988a6840a664545e931244c702bd295846491d16131c538a522a86a4e24c5bc2644cd2710e4c49085b1922444588f126a684392727a4c4509872669c89494e5d44fc5ba8a2629282bcb722612c61889b1611c1fd270b708f5446294115c5e86510e42c9f91d55c13e9392911e20c4994b1864fc9790228c30d030a723a4e4c590b1124a49d8a78b516e4549c96d1224ed2310b44c0fc4f93314e6286294663a3e14a16e14e9792318e4749d8bd14a0fe2f88714b25c3246399312a6244b86521a2ac619032262449792323a578578c91122ac4b93e2c24c4a08951571fc92a2a938638a713e20c6188722625c51a165142bc8f0af16f4f49c88f23a42ca2a9e24c77)))
(br 91
(k 9 38 0x51c274af1232a6ab93933252c949272de22d41166514419252e28f82c87224e23d5109528e20c6109d43c23d2f11f14a6982945790528a2ac9489d1fc430cd0d342c6b04789d47c4a9432b24149483ba161048a8b330c4d8b88ac8a53347502ad2755ca693928e4949492f58421e3e91f13e184978c312a294698834ec2a2668d329c204979712fa25c699592865842824e91f49c928a323a0fe5594521e4a44150b2a42521443a9052621323898109a50c3d85b10222c618791464e9ae0c742c4e96126229c6b8af2d42d423c5383b2a44bca312e53c5790f18e2ac2b8752f423e638812c653ca384f0ce25c12e23cc7274a59331461324a49396a13aa893138c90848c4151f12349c47d3b0e31a448d5904627c6984689e0c238c93a3a6384ea4a43ca8827cc70d347ca190f27a85823d1f4bc42c549ae0fa35c5294e14634c638611565e94212723e30c9594513b4e43589721a2ad411421e43a89da3a276268c097a28294850a4a24e3328f92924a1d42691d1c4504d703ea3e2846b93e0d28783fa5e0f2134612426289285e98a17a8794d27213e9d8ab0bd4bc2843f8bd29c2f4878a335c19c4388b0f626c4787f27435d1511513112b4152705b53c9d84ca5e2528789b23a2a4698bd1425788e97330252c8a95d2a2554929312525145586715230ca090527628c4f9c623a38c5bc5e4b29290ce7181793a1f42850b22a6383f99a296282aba0a10528a4e55723a6cd2b15729c26617a5e1512644111d15723a9588a9c65e47511d4941444e98a18a494bd47cb9)
(br 81
(k 8 27 0x2469c98e58c958271562463f94313953c5044992b35c15e638812422f46b9251474ccb1a5214247c47cd3126ae8a3846a3ea583f95205ca868ea060af50cb18a1a06294a68ab15234c598c917a4cc53cc741404e508a390214c988ab2c25049093319a52cb19032ae54454a768a9392521547194d292314438772761728f8ab0af4945288d16623e618a39a611e38ca913917253c3b9612866492127c142a19332826cca58a912a1fca792942c53c9708f1734a4618770972f45794b1ae2750f049a520ea524ab95d2b250424cb93146686313a2942bd430af234334a90b334c4a45788107f2e42bd3329c11a2943895e64861a161525e8698c30d32bca786993e4f49987747c5844e90d2ae25ca38c527a818319292ad2f12f11f1ae4f447a9648c2e5030ee274548ab12b4547188718e25c91)
(k 9 25 0x1291362cc57897085a3e53828a9234c47c8d0ee312508ab0a92922bc5393f142be90319a05d2f4d712956411f30ca50d22544086985792e5e824cbd4c4a08528a91c42047910d28457c548712862f44990d25242c2bca7324324ab11f0ab2a44b96621e34c34caf2e42a46b89991a1fc4094721634d4f0c927c2bd034bc47c64885a1e29c318ab17a35c9109b0fe1734943b88712a2945494747c4f8d70c742c324e348c15e528a111609f47ca189b2466486498e152719154e48285048f94f27e54c898651564f48286191f10e9495e14e47c439a623c38c5c8c327c30c9322a0b547cc513b2821dc1c4578b947ca48ab0e3284a788fa564f44a533141252554869490e26446193d49c2bc4ec938b6b0871a0a1424ac9d87723e5398e2522d46290535c2244a4b959c4f51f2562441922a46111a538ab2ee52491899a1a5785393e1563b84fa8e15e5081863fa52524998d328e314508ab12227a5989f21653d270c3036a522844790b28a5392e0c329cb889720449c2bc9728e2f44094912211e8597114215e9987716127c24e94a1a17a62a1e07717223eab95e3345e92712e18c6293f50410243cbd28214e505272665345589f0388a94a42e4932bc504cd0af284d74bc18a639910638f615e1944d8a727c61a521dc4b8949ae1a447d0308faa252cc887d2522a52f09c95e2f46bafa5244cc2746ba5eb08409612a255c6694929a1522746496119acda1e14e21ea8ab214e275270698bd21e35d2f29a614c4981284584c0850ab24a422c4baa214e978c093e19528430a921422f4d70a164435c8792f23eb886942c31c1f4ac8e329a47d2715e624564d30c218ec0893b0a0e22bca913d50d3b49499)))))
(br 130
(br 107
(k 8 26 0x2849788f1124fc4989799a15a5d8499722bc264a313624c7f272264979210814a428d370a327c2852324e2466582f9892ec4785d89e09e49d0b09322c4bc9384f14e4f49494f11e27c568cd1162646308a8fe2e453ca32964f49488b132b185d89d22a144b78cd1263b85c89095a49c579a65b825ccb2a622c4d8a336424e5085ba2a4fc4b89b2b611ab691319a29c948c70a3364448559720fe659030ad54c32d431a68d89392f2442862795f0bb1432848f13629e284559961ec5c88b10b12640c9f08912127cd30bb1165b8308a11164c8908b92bc226859432462dc40c8b55c1962d8b70a11b5150a731c24c558a11164fc5789f24425c578859562642449f34222c919b25e82f8bb2de40c3f93f12f0ad2ac3d91509329c5d12732c17649946296a18544bb05d9466c931252455230710992e53912724650d1b1572dcc3)
(br 99
(k 9 31 0x5e4a393d13a09e42c454358431c662c3d88b1dd6f2ee51d5707f142cf818afe15748c7187b186264a091e13a266508631a6af85354f4ec38c508d32e64ec6444f2424ad612dc4ecb293e0cb97b29e595571a6564b72bc948939372ec538d929224e10b4ccb711e57c9e85794a1424f8a717613e2acd92521272cd610b086527a454538af49c9984dcaf55cb98b329e9d85593d28a4ec9888f29e8988a8d934ccb057c9d0d6484b712e624b68d32523645390b17627c6588f28c2853f1231330509c69189b14e9b855a9211a54c618a7115325310b74ec29291a7e13f2a68aa5644c2be578b728e94816e469422b4bb0a16242ca5d8a39329385391532c69a7215f28248c999310a14844548589d28257438ae225cb70469412dd7b2da3065ccb195d10225c439131161ed2703396e2e45695b14a25c619461c6a38a72a60338fe48c1d94a14a32da11761d430c9d0ad53c4f94719219242c4f94512e504282c29322ecae8ae972484509472dc6145d8ad28c4c44089d14228c338691722bca3aca3654d09496e16e4e86593216e5348b0e31ec5d8618d92cc2e4859465b42dcd30a5234538574b727ca38911442629190b23a5049f949096282a393311a16e4c96d24e44ca98a71f51f0bb2ae29c6c8a32f4142af92727a63c289411a632c3d9771221a449caf89d0ae594ad8690f62949491f1a629c7d15f36453cbd29205d8761f4a11652268f8d314e14e5e84392736457d4951c57c52afe246b685543f96e15c4391f1a64ac9e9492da5fdc717114f4cc598631c62e29188f941252908bd27a525b112354c2aa9b91d29a5942dc9ba825249193d14163cad953272618918af92317a4a53314149c9e9891a65fcb694927254d8504f28e2a63f9560c9abe618bd2262cca98a114724e15c719892da4cc94a462462ca6191a2465591f4fd1b)
(br 113
(k 7 27 0x2bc698a304ba3e34d1b18917c2a5650af2ec345912fe23c47c344d327c27d5113348c5356118912e65c9d94755c51ca791d2824ccb0af62363f84a4d11a68596e4e4264b726e5784f13e19c348c92c21e447d1b11f25c274b90f62444488f2da42c9c89b30c4ed431b23345393f)
(br 143
(k 9 32 0x2b46896e0a12bc448ad19a624598930998c32dcbd98f22624c6c8819922249d0b725c2dc4f94a2ae85891892216ba84e8932a4cb09d2ec2dcd30cb2e658c8993320624ca28858858ee16e5d85ba460b75bc4c8590f22045084b0d221cad0ce1a621c8595724c2b513122a685b92e51c8f0b7a9a3286995d27e12eab8651123245797226ea984b8619922dca31032a651c9594e4a46495127a174bd8fe224a28ad0aa63c948a52ba52c4693306490e5d88108724ca383f8ce2a24b8b90cb42c19c2e49734c42cc88931924a49e8a113257423d5109127ca705299654842c618e22342489e99228a4a8cd1675342cc2493a166ba93713d2b434ca893209719a1d45288f1326997226e23c3d8b314655ca589913a3b8999425b8498a75252f0b705d15a28c488cb0d91222bcd30ad54c5489d902978699725e840895abe2a42b8439632ee28c4ac176688ad1dcc30d12aa28a959850574f457da51322f84992f53c34c6b0271866581996622cb70c354c2dc598f607129e69a8e28eb682ec4b89930c6c89149d1b)
(br 167
(k 7 26 0x1150a0859cdbaae9993d25218c9c943116266af8d332cb71234ec5e8919b224ca98a308f25ccb4a434d2723a2fa9193127a2521d8698c662c24c3ba364ac519372dc449531290772dcbd04f9966c84ccb72ca574a994920649c858d90d92f4b911b2524cc4f9560b72a4509312da34c9e8911723245e9030d3364a496656d2f049a52a393f)
(br 147
(k 9 32 0x48c5681332ac3d95e1e481a5e5641fd231021323283f9a214e568a909f1c42ac5491213e5d85d8aa25e3185782a93e574448710c62a53b1032264b9961668d8648584990990fe2ac959211122864795e1964a9b21b49886c9a21b23c88d0a72446685287f13e4e894a462e414e5295a15129d391230af2b4bb16119a4e51b30c1868d84ccaf2365eccb4542ec4bcc3266306aba160bb2665391509f4ec55d0b09714a2ecc328224423cd915f564918b92365e8a1a8e17a2522529794a5d4a189dab21b2a690b0d92045c897a3651c9c9a60d12ec4088f35e15e1c87b28229c8a84bcc92664f43f87115a4e85695246cab83f96513646c478a72645c8b299a1214ecd312f2f64dcab83d2365ea7a6144f9330ea254978ab11e0c49b8c923a4e4ce84d0f20c315e34c994a45045787d0ce2045689f1562cc668791164cc4aaf62945e8a88d311e614a709d2844ccbb1550af4f49495216132485a421764dc949a2266152a091d1574ecac899a5224655847a368a85ed2907f4f49c891976534a0838952ae99633a2ca1768a8c18721565388aa5215e619415ec5ecbd17234caba6209d55c9c8d34acb7)
(k 8 26 0x1492264e434c9915a2846696525627c5d9330a50a54e4a5965176948908be93d262485292f430c698bb47423d2309314a3649d09e94a548478a89962ec4989d3242646c97217b0c332c24cd34a49c89b2c61dc5e8a122a53425215aa8a5e5bc9c95d2d212f2ee64a422848a84d94658c2bc479865d8485612ca574c29552c64c4a693922a9d84bc9c97658c2c65d9969189e8d3242296a1a1613b0be498a11362746187717a126274af24616f50c548b91420c49194b57cba8644be8a94bcc093d4e48a9634ac22a1dcc314e4c44588f12f48c90aae2be15e3ba6e5dc9485f286344cb262594b993d099294518d31022e4b189b2764ad332dc2ec1fc2f5371374ccb19572765b95310e2248a89f27e30c6c86192e176538ad2162cc4d95628657c99865a5e196c48ae9265cc4f4d309b2f44ad650c34a51b0bd0d317a62c5085f26248d2f2ae4ed47)))))))
(br 133
(br 91
(br 151
(k 8 19 0x1651451a6ce9592425354f0d32e4b7859d6531613243d290d35052b19157459cb7a8614d5445e852a425c4a095a0ad4a4a69215fc284a6a6e2ca52c878772ae17a55ca59715142ed2119a26ebe8a0aea0c94a55d14d49c534518b29a650ac213b14f4cd2923e1b4ba95d0ee284ab9373440d14a5670b54eca788f3161dc34d1f28e12730c9daae2829994312902f2f45091f27695a7a948a11333244f92324e28c2ccbd1766748f9431292b45845ea4218695865a762e42e45e9211426984e8b9167284ce91f1674a4ae92153525)
(k 9 35 0x5048e95108f21cae84ea522f457494a7a51453c6b95548430cc91411534f4ce8a9a96514b49592f20bd614baa6e24e0fe58c389690d28f91d33a26cac8a127ab38a992735c58c938475a128458ca353c14293893a829982f58524e4a4aaa1e51c1855052716713e4a53713754c6150f27ab08658a12522f45957f28a2c2a0894a9ebd95d11f5c4284518a78bd49c8fa460349269e89d4842f48f8909a62426689b1c6242638a32e42d44787f18e2ec9092311d24212a9ea4e196998a789e2341a6939212842969b8f624cae8498c751cd153495871a825eca991d3168f8870ee5fc68951123454bb84b2c251c4d9630ae98e9e98f0b191f13a1ec4d8ab1426386199616c548b512e2f44185084c93d47c4e8a933a0fe5a8ab10e7189ba3a2aa91a4e23e172a0a420b79963f9711364841fd3d28e9986593323a25c5c8719a2514628bd126a793b0a28a11fc9089723e4f4998932762f52b15352c4dc4f4e310624c31d2323a26c25527137127504a28bd27a0fc4989b59c9d871a5627aa389396a13c47d4b18609e4b8ce25648419c2898e6749993b17a5845c98f30e2ac30c7f28c1fc5bca292132cc79531262f4a59ae1211dc9e98f2fe514a98aa9210b34f4a296f47c4b84f12652c5193b22c58c9d94b24e30c5c861a562568f88e94651d0f55c22a9b8a9a1e4aca0852ca135c43cbd17123c948879472561969ea7621e5349d8cb176908998a3a5627c931671165749594724625c518e3276a7a8623a0d208f5eca152c469912fa2e4ba9671463342f85093d1fc5545e8ba48c4f835ca1484584604bd2a421e23d575c430c534a119a31434ab214b17a4790f1422ec9189f32423ca8a5204cab287850a3a27a949452ce50c3356f24627c9088732c5841e5271c64853b07f099544324d99422f43247d1522a29499d1722ea718a5a8a252c8828a4215a2a57147d25))
(br 100
(k 8 33 0x53ac293a1e474949210a7294a78549a214c919131261c455d1f32c6c853942334090996938c52a61f4a18a129d2509d52c29c831361964bc4f86330654c9d887a5229c668432cc43cbd12b0ee50c658bd1362cc8a84a9525184d8a32e449c339232262cc7b0489865586c8a30a327c5593f38c1dc4bc8f09149c6c8a34cc47c8b12512711e5397627632d751232420770fe0f26c9132642c26c91e2e28f8b08f643c275214944dd810a31a24f86904d94649c8791f1325e88aaca4fcc7)
(br 97
(k 9 30 0x21e2d44fc9717626c44cc714950cb28b317248c4a95913a5c4bd43c565494944a863a2659443d3d0974fc51c6ca8612f58459d5127e938cd22a2b23652b0bd48c9908f18443c6394313a9082050f13e9d83647196127a484ae92719a2ec5c97d4947106b90f2ce929212ca50c265594a42d452cb30ee2249592621e4ed1d12712925e48c8f12e4f4b291d2568f827c8f29417a4bc9903f47c11e949261269087729c1dc4f8cd2561fc388b31764fc5ca8226e4543649daae4842f50f08797a9e85e94e24c3f85385e93e17a27a5e09343d2b08f1dc24d1f28c24425e4549f1261dc479466882ec8f27a49ca093f0c70c717a4f4a58bb33a4789f27e4ed4d1a12942052931e08f55d2f12625218e5e94319a878295270c251cb390f19a52c2d8bb2fe28c4393d25e8f819cbd04a4848f85ea865395a11d25cac92322a10ca088715d14e05e5297112644c8a94123a48c9f9221272d47f0d714c43c43ca704aa7e4b915156448938538fe21e4b86709e4f82d4d71dc25ccd0b5156294d909f0a71fd1f1151ae568529a209143c5844f28ccb)
(k 9 29 0x43c32e43d472529289b17220447ca7246584ab82454722a2844f4c19412764548122622a4f4a689f4cc2051d17d4ac28a92ade1021752704f2924aca1a4624e28c43cad48421c9387b55c23c5696f14728c9389747c27c5193d0a143c9094a17621d3f31c10f2fa4f9a6978878bb24c2422864091e4549592331e08123c2e8912a22924c8a1a5260cba99123a5c451d6724248d2512622612211e1f497152132498b534cc193314e50c23c2b97608f5f4948ce48d2f09292f1ec4985491614e41849a8615aa7aae2c62b414e568ba1a69793309920c1758f0722422589b12f50d0f35c5985d8990f253c224a50a72841f49f28214e5484110f1a453455030a1e2a57d0b358429c8701744b126548ad0d311e50c8786926e5083589326434c9f35c204568a116628c5289f24435c3ba4622a1429191d25211e4094928613e5184091f4f421c610a343c28d411430a1204308a518a28c9ea4227a34c4c896639960d944c6685e80ce2949298e57d571a22345a8d92522e45e863916a695a17a5385c91e22631c971260a493d49c56d373062529993b0be2429298e23c19cd712e18e52ac6514c398333e5d49d825d4d0feb78a931e4f42455924a544ab8a50ce57c47a2620c49996099a7e264c71525bc1fcad11625c499660909ae478672de24cb298f0fe13c9f89f14d31cbb153266a7825cd708f09e4acac8a512e27cbb1262cd2f0af92519a2943b8a12ae9b946558e3))))
(br 100
(br 145
(k 9 34 0x6899623c2ce2745598921a2a4cb2ee334af08f8628ee364af12619c4384783b95e4342089b9465da5e25e30d7512f12753d430af49432d8525626c999764c49499f3065644c9552c63342ad3928626c4a54f24214d4cc6295d3162e494a4e29e459750874545345097a17a9285db0223e30ca29334dc9d89389b92f2ec438d114f58c21d290bb24c8a91f32c1868f8bd15e5196e2f61265344a51f302264b192517a29ea29752761b49996ea384994f13347ce30718b91b24944e90d2ec3c8932de2acb1933055a826047195912f3444187910d16c5e96327cba8cd0a61b45189794224490890838c4f15254d6f2f617424c7903921c2ed2725658c484bd19a1b45193b2dc4cc7b1320b713729a4f97610e578911462de528af9522f44cd3b27214a5589323e658485331212f413caf23e1eca99751223348f41c10657859cb7274478d1127454498c190e22c29e57a3e54c9589b1720c310e3f9c622a519470a341ca290355c11e9789791f11f344a28a795618c499963349589b1c69f84bc9898124256ca09a32ec4889d22a4dc3198f24e22c948b392738c6c9030932cc668c327e8d8df89ca8e27cc48d123622a344c096f0c21fc4389519a1b28d8712724855f18113a564a093b17a2366ca7e132718ba8e33425e45e94d13ab684d97611e28d4f08d24a8f89d8bd1769385d86ca42176519391561fc6689d9c62548fa0e22a266408aa8a799a46c86a8250c47d290872bc4e52b1360fe24a4ea6e2f460ca797615d604a10a122aac851aea15d53d270b787d47d310a33445d49c87113a26c688a10a149c25543236494989c62661d45da422764cc28d1f19a485072dcc7)
(br 148
(k 9 28 0x12730c531021e41787f0d62e42ec710fa4fc208c5266041264a74bc6888b11f0672a447cc52c60389b2578830af274548812a2132298d123e48445a4e0af4bc909370d61e49f8934cc24e47c9f0c65d9962962bca38c32e64f4b094314e4cca304fc5d98652d2f0ba95858498a5e29c3888f10251c9ea4a26c0a65187f2a6584a19c60a927426454a4e51c13a938a918a5444094e2de46857a9a242528b909f21cc285c9a209d32ca312547ca7857a562f44f4a789f1524989b0a938d0f0618938bd28e47d5f1662c2658a91c6484a718a4e4a194f46c52c0cb10e1ed611040fa5d8a6978a7a3e56432d2111f0534bc8d93326e46857a5608d2eca591b15e498275271329d84bccb16617649a7a126a38a304797649c8f96329619c9591b27627a2d89d946242628518e223e9b88316624e2bccb30c24229e2bd2f24a514bb0979762a4a29470b243840a7a4ac8f94d146264bd0930cb11e1ec8a8a312620c439526885181f51f2a4e30bd24e54c9b1730c30fa4bc628935841e52529e4ac2785d12f28c30d1f0cb5348d8d117a1544389b43c25e959312aa494b194326659c9394f26e47c3e8bd15e5c96e08f14351c57946514b787f27e146ac93d0af21c4ed390af43c28d1f2422868d8af9562261614e49949c2368f97b2860ea1464697628e3f8ab13b2742428f95e43c59d250bb5642bd152dcc7)
(k 8 26 0x57996186538658a315e2684928a276534469814342452717226c134c729e14e21e8d94a14d32c578a330216e638991fc3149d94723e2dd070c729e2bc548b72a24546295604894661886881050a1a6295122a658bd1562649f0879864540ce3f98e18e5b94f26631814e618638fe27c8d89329e1c48393317ab09211e454c498c315612a52ca88af45424ca321e22a8d90734431c0c66593e1c424c13d2f10647c0cca70c61e45185599a30c4d8978c321c2043f14725e4f88f88f97a4ac9298e17a4949c8872a432d0d2dc0d69b90d17247caf0bd16e29a8683f10321c21cab10625610e8189e1021f43c9212e42dd6f090ade4985c95e17a638b7a3e838a38c714e50cb7828490a9e126978a3136334b72a630d1b2ec4ed0726e544a1946334869212f65bc2843d96d31c958ada6611f28d7714327624c48aa64945388b09d946818a3a4e20e8788f90f30c30d1b15620e1565b8931fce3)))
(br 97
(k 9 33 0x14a7187910257cc78890ee5245e85ba8627d2719a4945d92f1722442bc931b210e14a6c98128a5746697524a4e4ab9971022f44992f32c2dcc5068a6e8a815d6f1513563f88733624c528bd17616c658978cd22a5d4c985b16a574a28791025b84fa523151f0c523e5185d851a3eb189d91f2aea384e42b55722a23e6695f1b250c6892124a1329795e154264c52b226d3f147068a3e579590bd24c629570ce26c93a061268d81752dc991412b51f24a146a1866a2a5ecb6844ab224a3344dcb70ce51c899432425654d13622a4ed2729211a2dc8a9591dc2645043ba4e0a243929242102b6829a8619c23559136524929c616e5d84689b1765e85d9253644fc4fc8f26e63c9399b19a2dd1b31c2644fd291213645d86c92157c8988197a1b2ba85e8c54bc2ec8f113454d704b84a4719a218c3c94a28cac9430b924c4d96e5242dd1b24a40c628bd12f23e538b50b525e6b88f82394e3144689527a38d0f10f0fe4ec818bd2de49c8f91210f09e5191f24412a309212c243c9b92f15621c3d9410ce2342247196d2823889118a2d4928bd2bc2e4408498a18529262bd291761763b9031ae5189b92928249cac88d4544549124a29c2ec9d9492066044a84d3144d89b91f38c28cb517a4f84a4af0a51268f88a94e0ea6284997a12a5b996126055a7a2924b8c228c5a8310930932525b95914e6285b90240c5eac22522ae5bae221e2045114956c172948772922ac318a720621e5e9ae13929cc707f38c4a4584e316e2f44a95e19a32c5e8b94543149f0b71022949e8d31726449392b2928f825c5b9432de49cac8499a61025aa524545e8512061dc45463051902538438c22b224c7f103126204d70ba2542accd2461594a4af54464447ca518a5445e92216e14a6051f28e55c4e52712635c5c91b29218d412651d)
(k 8 33 0x14606748c4848104f624e19972de52c4ba9e2424f85d8d61e4528a71065b8534b747c4384f91b12e31c9d9a600a3d94212131cb921e2bc5052916145414e6394d3022948d92f11547d75069a9e5448f8912462043191514a2bc3592f26425e6287722a28a41d1f0b74a425d4312f46c5bd0f17648c4f8a715649807d53c6289b17210ac227c4889904f2bc8f90f2a451c31d070a127c498a72422aca89122cc24a9484c8b71e4538c716a16e54831cc546c4bc8904f1074bc6722a0a109b13c9296e5d8a09072429181acb72462ecaf35c16e24d1f1ae48c2d421cbb1a61a6839030a16452f0ab28c2042dca131c29c24cd71442ec518c727c2645ba8226e28c6b8a543c31a5d8499123149e90f48445447cc5244cb)))))))
(br 129
(br 115
(br 131
(br 140
(k 8 20 0x334172a88cf26448c2753b172928ac9331b2ba8ac88223a38844a7213a548a89252724748d99223a50d910a999233c5e9221022651715a2a2176324c0a3ad8828cbd1222e45d8cd1922b4389b13424e58908e8a92fc9e9150ad3642446c89d2e43a846c8135d2319e2ec3587d0ea6c443851082594bd0bf4e4ac860cb399e4c85e91d174364952fcb395113a244c58cf10e4ccb29590fa12a4c85d0cf5d44cd43153364c911528e4f4478911322f4db5040fa4085d13a23c16c9d8a71b2528578cf1d44e51b0bf22c2fcab19a2b4d1)
(k 9 34 0xc90b91422446689f15e29d1d1324cc8988a8cf17d21a518652862549993728227a9caa25143254d0a14948a8459122828d9762824e808a5188b0fa8e9b22663485285fa8227445b2215e33ca288f10246c2d8d912636caf88b2647114111b2648b8722662a2364678e26884c8a89725689b86689d0c92ec7114e33d1113d17e364488d11325a88997a2ac4f40d74f4a1236324a6abe5b44e54115b68457c8a87127a264a994d19a5f4bd8af13d28453a6e27abc8979815944f44754351c56440a2613f60464a4a2364bc579153442ac9b897a4a488a28b94cc12f19aaf84f9b29b91323a33c6b8af28e4cc539534449182645599a29435cbb083176648d12822e436c67a4624a4bcb297e1a214a5fa8a24a868528910da174918bf22a5343289519e172508d119a17e5585295e2722e49919250d1d5447f12510d1262bc43892857a1a679550bb246648669ae44c47915544488c4864a3a5f8998bb50c1c48eada0978cd17e524bb15e9b86695626e4895311e35d110a719e25c990c91421768899111e264d909997e33c529a222a33c6c95a3821b6c897a4686695915e4e41465da3a1acb6943145286a89131514942b42fcbb44446ca71170cd4955312222246c6494136421a8e91211d4f565056d3723a5d85da3636c4f8af0ca23c55a9a1762369e93712236c898ab14e44547064976364930c917e5449d0bf1452f62f4a89672eca78af1b623d2326c0d26788111a27453821c7f102648a6a664541f8454bd23c284350bd2b44f45d0a2192388a51326442b4448a70ba294a196d2aa264911a113b0be8a94706148c5558d05daaa8b88ea7a59c624869234bc5148dada25ea19335044e464955246524a6945266192624ad94a274468ad344a9))
(br 86
(k 9 28 0x2688112f2a45248d932544ba88da1613a918a991b4642ed6d0bf51430c4faba2664882451b33c8996d4cc5a94129e26c44d272aa524918349513125b5312f20b54f4892860e24e8578994945b51b0cd14a8586689d4dc35cbb53426e52852a363445c899364538264ab1371ae8c8bb2a68a86783298646c6894326e4545c8a717e9c8455411024e450d193224ec122a08813224e49e9252ac11a464939b25453109da36678a891219e508408d727620c598af25e124559761132862ac6b1ae296de9470ca48c40aa60ca33c6c93e29a2aca2b1229c42c23698a3226292840aa224a44844898a4a30852a861524ed131231041e44c4a3286a3ae20a11ae2cc67854a829e92307224a6c8a6aa24bc3648ba262a28c8a75f417ea08a910e1041c879132204449252165c97a13654430c5989b19c469551762b68d8cda8e2368a95314e2625449795d24c23c4d94127e29c5d893614454afa2e13146cbf0cd42c46c284bb50c2a64bc6b9414548d9172465f49996d2724c45092728624e6c829cc3554598b50d9534544a0a162aa28c978cd2ec50c508b51462cc8593e9ba2227a2fc8a89d2a227a9391b21656ca689888135c4bc5390b13d4cd4311b5244cd111272cc5444ccbd0bd2a446cbb0b92bc338859ae2729382051b2a24cc9c91724e5f94d0bb17aa18b30a894a618a391b0ba6881fd151564c46b89b14e51c5088b1662f65da229b8a19511434f450d410b94e4598a8986286668858e22825149d13905d4dd150a933c4c4d14642a249cab22a4e48c89b0e22a45c51b0a11244cc454912a23285789326435d370b891b24c9d1713442f48d8bf2044cd43067aa22748da221024c4b944d05)
(br 81
(br 141
(k 8 23 0xaf92529a48c4453728226e5045d8af9574ec2ed110618a24ed2313b44cbf1370c32fcd709e97e27891857d37414a08a529a478afaee22a2da9891d21a5043594d2929785d8bf50c4ecc491123a50c15c3f90d23a44cadabe1ecbb8a094d4bc92840a4629ac79b213609b19ccd9b24548f19a59c4998636c26ca708f35c2f4af8cd12212c3f30e55c4b8af89e27a35d1d0a74bcbb923276a384c55723a4941ae5492562ca693910e2344e55f0674ec9782f53927646448931222495130d72763586baee678258a71a2334279771b62ac9193b10e33d0b)
(br 136
(k 7 26 0x4e8b30b52ac5f8cf1b656c6b9672a6998a71765542fc538bb0fa21c6b8d919a5a4d38d137a27d152ba26c54c9d1022ac3e8d713225e2bcc319a19a5d8a79422f66885796a9b8a889b44c538cf3129289993752456d4105f8c31b21fc364bb1169b98912633d230b514a0fe20c4d97650455a1608f45423d2315e2d45549b216a38af92f15e51c4d94f21626e89a8614e2ec5a89b0ca24ca189b95633d3923a19a2846489ba8633d31)
(k 9 28 0x2fc131365132825c88d13d2640d64c4a1a5e3642953d2aa524ac8afa824cd3713626e2ec5e95918b24c5389baba8c8504710bb50d0d11519e414458db2b652c5d9412aa53c4bd3b14e26c8c9236241512e44c88b13656c4f85caaec594b29251c28299b3228251c579851525e4af95b2ce52d3b19e4545457d24656455a3a05591e9e88aa6227ab38a8b3a282868a729247428e86a8621a9189b26615e8c8ba1925d48c8bd08a93d2be434a1a5e554c295b10635ca789b232c4821c9ba7a55c5c9551ae20c4d9325049193354c33c5589323a35c9b8831363654d0ab26c6d9491ae4c43e9892ca194ac8c320a2f49e9194544785a91224c0c317e0c4a52ec2fd051414dc9784114226444864a262f4b90528894cc4d943276624ac93d11a68854c9ba626249d971112544ac92f132344a7089aa61328a92333c29c544bb2b62248a8cf2e22851d0a727622a598bf1ae26c4754309914a9b88aa62276bc84d8a544c4bd4d4353902653746497838a2a22ace88aa1a48c57ca18bb282a69891364e84cd190d65fc4789b0ba5349d8bfa6e8585f8a11191372f426e5eaa257d591362a25f50b0911d42a64e8c3176a683b88317e558668cf1c45f442ca109148c618af1ae2fc5a87119a2744491e2762a291a1a29a9884d9a209129c6191316626c4dd2319e1665f94d1532fa978bda862a24f80e2afa2a3650d1374e4989922a242c9e8d92665c886957086a864cc978c915e33c5f939544cc8ab47525)))
(br 76
(k 8 29 0x22a2a444c7f1392826788913a25e9b89ba9a29e9e8af9021b624ca113d50c2858109129c0fe558b33642f49b09e94f504a693b1b622c4087f2fe20c4495513656ca19532264349b8679429390b29a4cc4e8b94f4b394710635cad94326e0fe49ca69b2504538a9857a6e6a44894f45415697a3a5cc4cd851335544754913642c17a538b919233cae9154649190d5444bc8a850a1650c2d57131a1c43a886a3a142c885ea9a1924e8509b21922d42cc7915644c6b8bd0bd204a58b90ba4884dcb312e1b25389d19a19e57827aaca5e2846d95625ea186184097a2bc66a3a1925c90d545250bd16a14e5486b8b936c4e89e99e57c9789306d3346c89291912533c46840a7a26e9389b22a6184794121a55a360a9aa25fcc31514bc4fd4928e36cc289f29e2bc5084e8831b627d1513929c15c539530820aebd91313e64849abe35c14ccf19146c3350b13350d11)
(k 9 40 0x31254a5e23a4d88a8d62da3b8d71474644bc6ca4e28a4dd5f11324a49c9898f2465049b89356c0d626c558fe2be9b93b28224c4ba161472ec44cb5152152464a7156678678678ee35c4f0d714e4c46893d29a504a58cd09e24c89a8620c18642cafa361864e8618ab4dc4885d9922cc26e5091314a2445d8a193a5785d93e2fa6788d96729a52c3587b0825d53728654cc90ea36c6b9570b61b41b28d96a14246ccd0bb22c1fd3305742c1ec8d85a1429283692625c3349d0bf2443357d0bf44c46ccf13e03a976509372042fc6510b3442d225468a6e2446191316a24c4dd3319e5783a86891511524413cc92161b25d8a14dcb31c51106c8b55b44e8a914a6246785ea321433641b4cf17e9394911520c20a6c927286af86792636c226678610921b4278d118622d3909897a53852a462a25944349e99e16c5989d11324c3654b28619e3447b0d61b44154928e284578a70a92e22849c9411a248ca595329229ca1a661a22fc3f88d21a3645095945427a529b60bf2442ac999313642bc8d0db2a4509431665ea5e14d14d4f4bd1a28584884890e50cb89592261e4618899272961c4438cf2861e45aa5e25e578489662465f85e9b6102284a71a2275251051562943c8bf3421a4ac8811375045094321a0da8d99a19e12a22c89a4e5b44f9510d92fc4cc9d1ae20c578db0a893a598a892613a8a8a71273344cd430d91a22fc9b0931b24689b88719e8585a942888978528e2544d093114e1145e8af8224a528297aea0464355d4d92045950b2462ca49d3305a94e9c9252e48f)))))
(br 103
(br 136
(br 113
(k 7 18 0xb9a4e4544789989949482893a5619a544ab88f5044cc3cada52c8d8938b5a668985692751c49ca38b323a1ec5585596528e47493892a264c88a9421429c98a16531453c9d3121e44096d15a504528a728e988a09071924e51712b29250451d3124e2fc838b32721fcd304d0ad18a2cd2b42c49cd1)
(br 141
(k 7 30 0x979572b6a4927166488d30cb324ca8a4ada16a3887910256c5194b14a5d4668bd15a34450a622cac48b2a7213129eb294b27e28c9c9155749d89ca2625682889a8e24ea68a3a3a1a62922887b2ee62428d392824eca697911eaf90b)
(br 176
(k 9 25 0x1250b5125285270a30fa2655112529c35cad1512fc335410a134c29cc313f27627c5a8a5a4a5945054d1ac2ec0fa5099635c688ad42c2d4334a122a9885a87f15e0424fc9584d3142ec619330d429e62a8e1b23197907b125544a11335643153b0a115a3150b083a5e494859275742fc958990f2634b69130a329631466afa598245251251325990717e65459d650c60fe50a921132cc8b95f0c6a685f85daca455410a0a568285f94d27e414a394f27624ccd8caa969893a0fe29a939311465d4ac95d2ae262978a6a0e25ea491722a17e6282d5270cd2643f88b17636c244630d918461c8119b2841fc6289717e2f41fcd910e56c31b4207d4bccd8912b63d849c9f35a4193112f34d2512726628cbd8db2b62eaafa8224e4c4d116716353c938d72b652d0b1311474bc6d8d12928291e4744bd2f1b625eb996d23a1ec9d9412ca53482a4e256668929972f65b4829651655449391d2823455714f0a896518695a7e3b84fc9597949c6312f216c389589125c30e938d922a988939a62664c4af0c514e5ccb19492f2534aea8e26213e29a338aea8e9387717957c4fc5714d53c23c971332cd131272663151714917318a53d332ae2bea392b23a52c1fd4107f2041fc391a618abc93b0a1151324551272d457cd141cab)
(k 8 22 0x25e2ae2be9c897a4a9394b1575245954122a13253c4195f19224c4589d1422a2978359462cd2b12f42c4944c94e256698998414cb594898a72fe4ac5252f2962845187722a4fd310659131a658c4c93f49d170c313e4bc494a12165b48e8b531413241d8b12b49c2ec1ad274948110627c4587b2ca61c1c90b6bc41c5091e14e534d308f15a5989709999a52c8589127e41459af229a574bc8c3146594285250ad266488c944c2c64c94910b4948e8c93145348592b2d425c5989290549cd916545c44c91842d2b36aae830d3313344c18d0b19221c6c862a762ba9f89daf2928cd90b2961f44987919a314c88e224625ea4aa20c552483aca11e5341c8b318ab691720a24a3223f9790e26a4b296d4541fc6d90b5049d0ab0b3a4a858af3457d))))
(br 131
(br 142
(k 8 23 0x7b2ec9e85095e0fa649653222fc668b50c93142bc99179294ab1611341a4790991c4194184c92ca68855a823654b4e4a134a65cb49491b61ac34545122142c489c98a28a958a497928a928629ae5b44ad2718b18a58cb6979072144348d724e9e83f9451462d4698a524e2ac2d455932a085099a8d819c518890528fe2f26592254c8c8d311a0ba3d8cd18b26428cc513d514ab1b2a88449610a356451c4495b1c415e51942152628528f22fc28d650796442fc564a1072a88294388cb544db149159284cd08935c1c5411612a24c8509b214236c978d28686991918a514314b51872442d4289a215e3f88d159494294294af49c0d65085d119344448db13432c630a118a344938f2142668a08cd324e3)
(k 9 25 0x38c8719a4f438d2522613ec08bca3245452855d27544604691192364882fd275041763345a8af28ea6852a8a1f495847aca4545f835e47a7a102928a9a2a49c2056514a2bc3e9390c25e8a2893acea0afa2db5e1ec4892b14e2b4658470fa2d4578a50db504a59151564e8c48b3afa51ca09652da22aa99393245640fe8a95211e9389f08128cb48a791a17e999390bf5445788a82f51509613c5aac22bd4b0928a31f4a693d0d2294578770fe1ac328a091e5d8a689993d2849c8c8aca5cca581d4c911e8a835a82558534990912f42fca52965054562c5442ac9917a6282848d1a25ac514a519a1425e9b717e314c38af1928f86892b08f95258d412763128a94907d4942a49918a17d4cd271253350d4bc1322565589d284bc855a72464b69452ca2fc628711191654342ac8693221c5694915925ea28559223642acbf0ab54c594c55442ca9996324e5748692b2925b43097515a1c49c852a8ac8836cc0a9a8d81b69c94246ca39812f425e52c9ca9a0e2c88ad30a464b694924a29a235590a26884bc5e4d15343452523212f2a692965272a899213e1ae51851a3e1025d4bf2b223e978ab08723c9c8528a91c447cc909d59c56438a1a16a6049387f09d2a4468d311e1049905297a1a6274b517e2ec514a92926da82918a58a5a9a34c5157d30e0c54cd3d2e617a274bea3228a3084c8e22325298118929a8f862a360a1515231920a9284388b51a62bcb28ab29a5b48c8c94e42ca26471a3246c40891952316698a9a7a17699891a762ce2ec4791f14a4ed2f15e13d2046489e1a6274209193654114d34517))
(br 101
(br 133
(k 9 26 0xa88c926620c6b85645e9851aeafa8a2b2b492308727432443923132518b0a920ba558a2a3a46c0b60964785f0f620c628979568b9632be21c584618b391e74c5291b6448295128259cae8db14e20a59b161616257909931527097a2e66caf9575fc2365e893a82534d70acb225e4598711ae414419672be544b0a8a23607468a2a15253cab8a2ab2928628b31ae28455a3a08e57c4184795646c6292523a28a7a08eafa1665ac688ac8915f48e8a549d3d14648c4f94156c46c4fc2e87949ce304e8c909d48c1448109d29429cc369c1762cd2f125164618ae14120a4ea4e13a1850d24e85d35ec485109d48c548a707c5142d89918914e5e91d2466b8b08fa312274a792320a5fc8e8d768c166829562c22acc51052824fce34ac564be8cb840a8214117a9391e32ebc8c516629c58d7f0ab30c2ae58d8b106514bd9851c6b488715735c474a2ace3865156b0a092ead850a0a28c5f48e91b4953d1ac1ac11e1e44baae48d8b28a6bc828aba5631428c95ac22466b8db13327a92882a3638d1915f12f1412a29e94a11c4189e9c656cb397119210546d2713d63c5353f23a5244f5250c90a32f45a9b604621c25ad61b60ae9795b48d1f)
(br 130
(k 8 34 0x204548ad44ccd8af14a14461989296b398716122a4e94d12f4e45591b2b255ca08afa3a5dc59cafa5610e318a708da564ccbcab60af4f4b395b23622ca2a2e28a91845c5689d0696244b94b26658c9584ba26a28c315e186b0a620fe6b85855122609d584ac9911a2b286d1b20ab2c222c5394d284d18891b2096ac85d1b6594294710720d6408c337a186688514f420450a3611b4f468a3a27aa0855a669385491b11b4ad49025ca92f636c6484917a0e2408988ba0f6568555149396b47c098b6611d890fa56cd29972f6224a58aba665487f0c945459d2b11f2bc4385511718cb0845a722668e852a367182247115a24eb08c9262116474d11312f4a082ea38939266274691a22045688913927c578a32a519)
(br 142
(k 8 25 0x4c8a917a24e4fc54429d571dccb96958ca693316311d3d0af5fca094b17953c2855f35e27a598bc992122264a591713d22e53c99b1657c51a321423e897a5627e2bcc52ac142314ab1ae36d2306d875132302528871662fa6ba7a5a4b8852a8214a958494c53244955f2468d86da3e0a522c4aca492e284545270772644bd590994fc6b8509b68688b85784b95650446ca54f4448a70db4645f4d10a52fc294c911b2a247d4b0a528c4945f8a121ce3)
(k 9 32 0x98a4eb29972664548689930e35cbe96714f2ae4cca88af2be5649f9b6262a68a695b4e44c54b2921ae2f52506723235ca31412ca544ac94929a56cb393921c4345594117e958338d747c52c2ca3244c8d13425446b88117a8c87f0ae0e4b897d1b65b4a6aae2c62fc5e8d7266324a90c93141b66babe17e61959514132be85d9921250d6408439422cc2f48f13a097564ab0975dc5157b22a4c4274545612fa4e4989652f65ccc913d5b4514b3a462b28688aa822928d8fe0ee1122b88727a528a0b0e2e623659cbb8c5afa5256511212e9e8a113d49412e27cc48a10d6a291b09f17c239631228f85097a11b23e4ba262661fc9e95e28209a648bd454a90a885e9023f8aa1221525e89d13256458ca110d1c4c508718c2c24e88f0ba18a4c8d11026242a95118621c318a529c14127eb097d2ba5656532e664999912be5244c83255129a9285f4a09322f4a69130bd3149894f3362822f58b14114266ca78891a24c4c58bd29a3a86c8bd2fd3d040a7a2b45f8872ba564b394a18b53423c598875046c93f2ee57c6494946c2f5230b2a9a86a4e978e30264db4f4508d130a6449c931594ae97527256c4489386b27e56cb389f2a4688a1071614a514160459c4c8e362405fa7a54902b0855d3d29e56c7502f94ab88a68ba2621c56d0a95ac08e4c93956426493a261b6a282aea0a4e4cca78205734c42a83928a5e84888d97a628a09392b2a596905854d0a90d25e8c315e2726b89d0db504504508e209d49ca51673222a8284a518c2f45092f314c0a7a5742a5451a2be8a294d2b6574a58a598a6484cd8b2b65748d8c548c5342056d2f60d23885d0ea18a648a530e5ac2a96947c4c44f4504515570e3265652942656102497d14f5058f2f429652b4a2824e8989922ca184c50938a51025b4ae94b246488c93025c4ba9411a2ac8585412d66b8ab8e317a5ad1f46517))))
(br 141
(br 86
(k 7 15 0x13d4957d1711314bd1f0bd51c4952717e2169d85e8d71c68b897a9225e152a69495cc4955f12521691885a322fa25e9388112f26447d5f04ba9e35d0b1c61326683593145c42d3b5044f42a485a5e57c23cd314149cbc851c914645044885d1125e51f12b6044bc898d72b65e4668e311f5257115f1a69c8a2a4634505)
(br 61
(k 7 26 0xc4a2646a3e6146887122a4f48694918ab68b09921fca08e31ae14e35c4692f4744f44496129a2743887f1c65e46b8cd29230c5da0a23e52cad8d742c1928fa4a20a55c9ca320a11c6414a497956c648db2264342852f23e6449c9190a4a3ea093149c2a45091334c44c30c89a5e4755f062992558ad95708747cb30599c645d3b)
(k 9 27 0x2822f4c0961262a69750f224c4685e85e8988fe6d8a29762465983b87d2d42455f0349252c2488b311a858a08a5184a906b0a530c5f9251162ec710912822347505d141534618bb14e2f44c45d85f36c2a4978c32ba44c8690b14eb085a8e217a4488d05397a929020bf2949d19a29e4bc2d51f1c644c6b9470db1268b898a462ac669420438ae0eca39232be2ac66942248529a225e2fc5995b1ae24ca391331645cd906d8d22ac5988d19a2745a8d1112368a68c3524a11ae21c8596129634ca091909125c6c8a714a1c46885391330c35d490a1274558cd1c6081174ba939156584bf0a530e5989ca4682822c692ca62829c5f8a3ada2da62a3a4644642852b1762cc61a0a20a504d711d5342922ac4894b322224688a12ba314624bf53d231791668588e89ea1648d250d744c35c538295231865fcb48a717a2ba6217eaf842c4387192e9e98319256c928a714d524b895311a296b98bf2be5dc6b94718a4c49ca3e122166b68b6a724346291d043ada2cc8f975524415130a79132354d09715718a8f88725644d5f04baea55cb495d14e27459a7a2922d61ad3d14e85a5e5196930c4587f2e634c4e8a510b2d44f495afa2ac549190e260438d3b19a2cc6281f52f216314c099214d23c718a745c4f497897a924ac2953b22e488598c523242c92b2218a2d4618a39ae38c5993f050a7ac08c90cd434929712162951d050a5e5849d919292494a395b2562928eabe1ae5349c8a314b2cd23035a3e126614b09492cc8c9231b61fc45cd703591e4b84f139604208919462323e847d1932447d3f0a31669586da1a16655847849966618cd50499)))
(br 146
(k 9 27 0x2cea692b32e2ac4f95928a2f4a98bf1ad29a11acd843aa6aba4625c454a718627ebb87b05b09f3245998923e2ec5a8a911f13b44d4d17e1862cc6d8b517e65c8f0b191e2a261823d891a45797a0cd234550bd18c54426448ab2628a289199b1b64ed4d17e3884c8b317a0d63f8711924386d847ab2154408d10c6538b09510695149887108f534a991f14e434d304ca7a11e8a97715655c2e25eaa22a23b91f25629c5f95a97821d4d08f36c519ae04ca661025e8a717e9797923e56ca88979923449891949c718a68a597a2344ea8a204c08cd53c4cd711a21332f42898931e524ad96b27ab095905982eb161ac8f4bc9d85648f15a5384c9454ac2c24c8e225e3d85f44794d53c26559246518a793313e2743887b0479ae4c87d2b228cad8a712e4ed5317114d48c4e949302344b5a3e11f28cc91450874ece30a691e2c22746d979292564d0afa9382e87b15a2ec30d4d2ad0b04889f94548cac8c926430cd10bea7e47ce30d11ec318db17649d1d)
(br 151
(k 9 30 0x33425c5095653464854446a264e898aae12e1ad5318a15685835a3a48c8f83249d29c44c624bda9a0faa085fa3a192628a743413a3388691a5984e8b08b523a2cca121c5cca489313e6d4a7a8a584911515945786114e1c4d495314a2f42043142393a224244bd145544a691f14d1c53d0a7454649391231236451d0b08fa23a8fae22be314a499123a294184a74342ccaf9510592f46294209d2cc2cd0d50414d49caf9234348a96532242c4552b12247447491aa212b4754914d0a122462a7a12b2cd410b314a539564c882898848a0aa28448d929255882a9e5044c48f92b226454449b32fc16a51d4508e49cc5a46312684a711714159d7d1051242264ad6710b1768f8a727444c44ccd23e2445a8af28401d275672ae21cb30a3a5647c539531a144c990a915124421c892e2124509912462cc208550d22bc9897a13d142266829565c4a29312ce47c5794a568938558a31a6544a526248c6288706da2e30c6992759c2f46b16719a544a7ac217e1ac62a1a27abf86694f13a8a816c6694d2ac5da0a16a4c82e6828cd2ac869661324f44f5410d621c51d055241665594e04c96630ca390d59c6287f2be34c5597f10236c4b8f6282a585e8a50ab41459d5f1675150b02594506b10d570f62ae8582da2e61c5d8d304b1864b8488b331414b2cc4ccbb53cc58bf0d628c17cdb2d63146747c32212ea985eac29e94508145c102b9a8e17ab68a8a721a61865d84e15f2f4db15f2b24985c54d2c2b484c85995647c6d94729a6a4b394a17a2e65295124e61c62a6205d2ec62c9315627a938368d619aa39310ab2950512716d5650d44c8f)
(k 8 33 0x11d294e311e23ea088711a2fc898448a14140d254a6205face568a10925f49e88716644c4c4e30ae47cb2ad6142264bd0698c515252ca09c6ac83f91332413271a7634420a2829982ea4e0bb15221d3d20457ca511727c49cbd11a2c234d4513324ea388b8d14e449d790668a0a661a424cb3414618b512208a38caf0a12946c8bd4c41422a6b5840b4204a52a7a4cca2a1623ea484c5174ecad13d4754d13b0e35044794936c4650d0e316a29e598bb2da2f4468a92be2fca982baae29c618d70793151d4e4474ab2ba23a8a88fa7a2449886513a23c4091314715635c2a49e854a26624a0a7225caf89d23a5850506742ca301262d8a997634ca4a9a2cc50466a164645595a23e6d8328ab28c2b4bf3324ecbe90d48c5052b)))))))
(br 109
(br 131
(br 136
(k 7 27 0x939562be5d93f226494325151ae4e4698cd04898a4552f24e38c495152acc894929a1143d94127221c6b8d3264704bc8d215632828c6b8690f6244c554c25e2acc523c274790a31c45e89790212f2be554a694324e4fc9c8d72ec5588f1534945e94202ad5111e62915584bf22e156918b5)
(k 9 28 0x9915643454a822cab08439c61dc53a360e3585250913143144f9422caa88aa85397e0e25d93f2be38d270811222945d8b90ab2c2494c910d139324a10ac94eca8b50bb0c927d4d1151562ec8f1512c25f85853d27247c1a55924e324a697a2c2324b684ca1a2f4a6927156544be849a762e6a2a829781962ec8713e2fd4105da824e42e9a712a62ca688d132a88a39795f4172a0899644ac8528a8a9a44823d1f284544648ea232282495392f4192a88bf314504ab9192f2224ac9272761d44e85faa248a461222b2122644d089b2be5ea7a454c18712aa0994bc2e8bd16a32cc193f272a084eb021a65144e8a73025551f11f53446cc91152821a62acbd9572e69ca8e11a4ece31410a28e359464a728c855ca7a8291a2e47d1f544a30a35fcc89611a626c5589714f46c47d170a3272a184b88718428d2307f49c6b4c295314a38d3b01f07b10235c4f63c47c4b87e12725c25c52946978518628bd23e65c3c8b51361fc4f1a64883f8a30a320438ca129a2a4314b51225145593e11f29a2f46489728c2e49f5049f8bf05fac2534bf92f14e47c648751362244fc6112e0692a4d70a08c25e8790a90bf2e45e88a90e1fc2a91f0d2152528a296135c939020bb204e308734c47c5f89f2b21a4c50bf17a17e629891c65044f93f14a28e6492323e5349119c27ab08a11274bc1753f19209b2d5390ab102548b0a2a15616a71a821564e4bb98f25e48c8f8bf5445444da9a6589e94116a26c528c19610a94541894311624c8b8a132226cb914f17e8d82ecb913d584a38912a63353b0a88a26284d93b16a86827d6121a26c488cb2a6a688b8b51462e43189312226c3a8cd0bb13e438cb097314e31c51d))
(br 107
(k 8 22 0xe25aa824184c92e5cca58bf27223d1b10b31446c8d139454a888f91b48c4c9612e21d4b389d14255c5a94d1523151b2865185345e9329988a8c52a65e4c19272e21d45a95714229c8f8a7414579952ce55c668b518a5c45493329a46c8f9469889393922e898314bd0a14f4a19270be27c2651f14f23e19c4ca46104264612621c45c85d94692816150c53d1b4f43c8a1a6648c2353916b2bc2e49f28c8b92717e4fca2a3a474b50a129c3a889266334af89d2a214142c8b93258429d050a794e11b53c919410ae0fe3297f42c142a289b57c25c6b27e14e9997a16a2f89f092a164f45391e2821fc61a2a09749c8f84ea665782e875152264918c316a5545189f13a6299601ca9a29c8e9534cc85892932314b2898a362fc32915444132a688909946d0d)
(br 139
(k 9 29 0x12e2649791315621c5d94f17e08aa622748289929a1ed1b2c657c438af26644c618498911861765e85c95e3144a8cd14215e4c89d14f29c30ca54bc2845791a48c8f136226c180a74c44a8751261ec468a11328d8c529a3349991e7182ac5088aa361e46694d4c4408bb2fa38c648899328885388f2264c44ba8e2ce14e1ecc395f29a5045da5e47499a1607f28a2bd2f23a21ca682652f29c71a3e1728c89e84eb060992ca05e8e8bd20a9e8c929caf84b8b0a7a5f8a193d46449c2f89b0f657c978770a723d3312721c4f4318a924652c529692722968a899a0a4748c8c92bc2861324eac2284b88c522426630caf0ee21c3589723260c9ca26594bf2ca9394a51423d4d0f22ae828751122848881f9322264d8b6b0619c648c50ee29c27a4ba3a14e4f519131454295391132fe9989c90e1ece305484891338c5797e11c358a10ea2f44c8c30be1ec338a718a53443a3e12f11e554cb8e30f65fca1825a9e20c4d84ba3a27ec385f09721d3d23219c8f93342ccb)
(k 9 30 0x454b38a18970a61dc5493929653c8f4bc2829396911e4349c91d29648cc19961965a85d92626cbb82362ac7f33e17c2b9312a653c97a4e4ec888939761768a88f29c47482aae10549ca98b90c62ec4988d23250cb983f8a590d2bca711144c29c9b1131c42ad574cc22a27a538bb1434cd2f19f3144f51b29e514aba7e22653c87057a224ec4b8832362a4474c91722ec6285daaa71826450c89a669389711e24c7191527c1dc4f44794e5189e8cb1922ec888ab10e5049190d2964fccb93b27250c4b98711324c25c888771928a9192eeaf84c93f09f1ed0b09920a554ab94d2824c438913069a265a48a88112222a4b889ace524a893128252c9194523a46d2f2be24e4f89b51c14a14a8688695e9790b077494a989794e1222e51d0468ea2b8a09530fc21a8e8ca14e1311dca389294e519410f6408ca850a4a5049d0c928228492a8a12f57c518510cd654b88752a62ec6292523c54c48c979725e83b95728aa685052f2664fc9e8a997a514af885aae2e25ccaa96b2be9294d50c28a928a723a439270c315e13a5399615e314649672ae49c478bb38c15238ccb13129ca387724e828265452ea4f42f4a10924949c864a628da3e1134bc6293308da8230ca523c498bb13e1249c8af18a2d4694bd0ee29d1f11f1968c847ccb2321c4b38bb18a91897a4a196ac821d1524a48cab12349c06715e5ea5e4644bd2729e2ec5a8c55844c497a2216a8682ae5dc5795113a4c51f12a19699a0a23446d192720fc318ab2b249c628b524a7185286596a46c8299517a14e4bd611561968a90d1262ec3c8c547426621c8989792347c8685553349c4551112738c4cca2a0a659920bd4544151f24618c928ab10e5c8488e34ecbf))))
(br 97
(br 139
(k 9 31 0x14116105d50491a6e294a38b09b25646296508f126595b50a7514ae83b1a647c9f9734bc938bf2b626c584d74f45842ceb0a5e26c938a51b28986298b2ce5044c847a3ec88898ad0a74f46289b2b6ab84bd3717e60cb295b28e55c6bb3a60423c998528e25053908112626c6294710b1768f84097d28a24462a6e56c266b0a26604b9097a7a6746296d2b62828fa2a14e5051d0b884ca825688128e594acaaa25e34c9c8d918a988989410614cc6293d46415e3b99210517e9e98322a42c919472ca56c23d1f23226c8e8c93440829552622f55b25d3d192534a088733e63c668330be4ec9c8ab2462466b88282829e8ba8593133e11ebf84d8f631463c8719a9b8d31151374f4b2a5e1ae2c24147f3224bc528d12821ae989272b449c628d32fc2aa4b8ad27259cc58d918aafa360ab3225393f17652c698c50af1768989f1652fc978988ad45418a9b91314e3445f8478f66c86c93f5744dd5916508f3648aa821366485da72155314504d324e6449944435c9e8a712716142c9932208f334d111614e2f82385293a5f85a89d17e38829d553242ac5289794e6c86b88591e4f8264811a20e48284f94a48c9c91523a4484b8b20a51928588b0ab2744f8d617a4f49c87123a628244408770d618cbf12e1d46c8c527a4bd310c514a1ac6499713927c6ca2618a18a4e8892bc4f4568d127248d1f13728a2c2a091d0c94c43153d14a48c4fc9e98b5f449c62abe2bc6b939157246274628c915e5c51f464cb)
(br 95
(k 9 33 0x9b849c1cad655cad8aba6e11d364551365d43244ea662d4cb1720fe47c9b9510d61a4998674bc47c890c923447ca504ea8a2e4928e25842944683f4e447c979260989466ca3617235ca091b2c29e86306ca5e47cbd11f282478504872b45444bc8f92b19657c4d819c51a6e5e84bd775944e4d723a9188eab234d1511b0bd2e649c8c99653849886a3a9d85686ca5e29414a978a0a564c446cd11b248c2d86b47cbd89b1a6236938c90c94e41a68d95f27e56c4d8ab1165846b897a26116938afa6e4c49c9152464786c8b0a2a47d510ad29c27647d2f3169995908f112364528a886126e3249d0a526c1fd312822f41a4ad32d051651ae49c4488d23a1a425e8e922184c516712f3646288b0f218c26222caa9413648f13634c2766292520a276998d714a204710b0aa265864b3225e688389232721b2a090510e2668993b256938328d622cc188724e26c318cb0ae2bc9987f274668b51562f44a897b2a146539491335d4275050d95b44ec7909112a2344f93b0ee2923ca2a29428c4e8cb2044c46c8a33446984e8c51b247a6e08f156a89671164ec3889d24e46c698a72b511)
(k 9 29 0x34c41469a6e11e468b32ce2b2a38930e257c2ed231534cc2ed0d0d34f41dc6488908e29cc510d1968e85789d03f8b39612bd334444f55917f67c4ecc513136423c578d9276929470bb50424a47a16272af89ba3614e42cb98ab2be4352f053a5e4ac929a721a54c8d9131254dca094d27214e5695f16a9f88594926210b176334648d938e2b5373368895f25e44c8c90d27c26e888e226e445235acb08c913e4e4ab95b0f24c4689231162d4488812363646292f04e8c50e218c9f99b2bd1105b20a8590d17a6584449292f2a6538979b226e3d82650b6c49c8b511128e42cbd29a5045d8539922e48d87115a19c9190e27e18a8891310e32432d052822ec445251b25345648d9312a644c5d9471b22e486a5e2d4af89f25c29c4bc5786287e1fc4d99b2222229586293e504859320b32ac859961c51d49c32c42c15e6590b2324f4ae857a722353709951425e5c9922164086594e5aca385c92f47448d0d1442655312e09f51c438972262cca289794e4148586889793e47897a9a2749308717256891828a3a2bd251530d13245ea368f86591f2d623c8995f02168d9321a43a8afa465a8c51612f48284c9052e44f84f8992cc2553908e902538a210b14d23ab089b082094a99910e2544535232e244d9b2629284146c91b1446285ca7219b4752528c1446282894e25c4d8bb1462c24fa220a24648587f2e626c2d51313e57c9ea8e14e568af81749188d2b48a91e5944b8479461465d8b314e09d23cd9048d0557c598a72fe2f828d4d14e29a264898fe4088a88da162ed4118a20a5fc23d13146888495232e40f2aba3a20a20a569391964742451113229ca58c526644d3f05da7e4345c977246278ce08b2b413291967226364be96127aa6832a3a4348591124cd7)))
(br 100
(k 9 28 0x11126e4e49293f29628c8e8c50fe23a4d93924e558b905e1e41f86695213c2548e933236534929270962e48897613e45d1312509f2ac8c91b24e67c5390e1762988887f2ce3884ec4f9252368e9331363145497f0872aca30a918a1c44f92630644cb995512e50cb39590ab51ca08a92364dc938f615645c9c8a91722ec5f41c45c3d8a3286858859072e246c8ba3e13945ca89312228288f9660828b31465d49296b2f63896523a6243f8872da54455927444ac93f2fc25e08362cab0d920a5d4ae8a72b25048ca6e25e4094512b1568e97e1563d89789789f14e8895e1768685f91d56c2ec49c6ca5e1c48c82ed2f25652c9f90243454a0e098851544ab9412b29798911162ca190d2328a8274539372ea59d1130228c3c8b2a264648a9552ba4c40af12a44d112ad6b21a13ab8886981564a298a28a28a20a4f9891324e4a092525641c62a5e4351f04e95124e2648a9570da22c4884f8ee9b84cd3729656c8f9072bc13e5d90221a294d90992cc5e88392f2aca282acd904e8fa4f87f24a1b4458a31332bc14455922176549671370e21e4b3a2a28a26e6c90e12a1c51f1512661768f94a2f4bf1331151ec8f90d1d44bc5585195e1e4c548c2a4af9272861d43586318a17e5d91f14e8d8e304fa8a584a089b2b21dc9993f04b4dd0b10b09f0be4bca693a22c514972ae1b44882ed9314a41cb389b13228449ca74cc29a4ea3e0a297e2fabd97617c3689118c23e42d4f226284a685f132294d9025c5f8c22b97a26e49c870a709d2ec7504ea66578b089b12a44c9998120e2445791d2324c48898a11127250c98a6e8a8438630572fc83a3620e464535311153145050b22621cab09b93e2fc8d85f9154c48f82749f44c4e51d26613e4dcc184f0ce1025d9752ce2645090712c4cc4d9561564388ea4e24e858ac913314e345ccb)
(br 94
(br 107
(k 9 25 0x13913923e5c84f85c9328e8b31535342628291310e8884f8a9a22c588291148c41c8f92312250cb89312a22fc8985d15aa2848d115f42e46704fa2222a20a9ca46534ae9450b910523d4309f52c9ea6e0f21024391349426e9199629622a8295327a264474479b229c5f97f23e3151b09b85d90e20a98a221b247c5d8a71314444393913345427d372b419c418a70d627cb90439362bc8f8b90a127c284bb13344c23cbf41c116508d907e19c578d31762489e93746c5944394d28246c5d91532c1fc9f88f0cb4dc3149912214e8884f9b20fe175330bb44c27a4794129e2652708147c4f482a621265f84c9372e45709b0a723c1024f4698610b61542386b14e21c278652b4bb2961325784089947c23c9f0910af584b90810792e4479112268385d89f32c23d1b1ed17065a6e12723cb09172aec48478ce29c812645494530253c26c9117f1845d08207f14e4093713c3122e83a29ea18658890892645107f097204b94f41fc5853d0e41729b88724e46499943256a3826c4cca723ca1a9605a88714e408970a251c2591e4ac25d4b1ac10e4b92514d1e42b8b314e644a897147c12e2053d26e504a384d8b32fe4c822c48a6e4785389b28eab84dabe26ea18204cb4ac26e8dafa8284ac8726e19682a4620a20a9e86b24c494999432ea49ca38930ad5049f1374450b)
(k 8 25 0x13915e2ec8995d29a49c828bf13727c8f84fa8a1022845d8af13e8e84b9130a121c358832762fc4c93711e5c85d85f91e8d84782ec8741cab08a93625e898af23253c4549e82788e8ab1fc970970fc4dd5f2720911523595e2724192341c26c898d91062acad0651725ec45a3e2224f89e97e8b84cc539514bc8f8690a74148d8829565044d8a9021ca70a726d3d2663148a91f0a90a74153108294211e5293e09f2ed4111520a5351145c514548ab10246d2316b117204918ab2fc4548e8c5151444409226585c9451964dc5f91b1262ac539661ac539332565445f5372c22444dc9b2d648ccb13e09e4bc439710a254432c9f19432d2511713e56822eb089125647c4f9964dd270439961f48c90507e20c9292b17655829ccb1fc23e45c8a92332c25824e4891526e50c8c93323e5446985132d3d2c614e9289b10e2b48f09f52c27c939662ce888259462e50b))
(k 9 37 0x274cb216204a28a90af2167191b097a0a55cb19a73069e9192624949ca4e4541424e8d35aca994d0cb5049f8e32be07d0a923c688a10974c429c9109611942ca50e344c4ccaf32c12265a2a09d2bd6b10546c62c5093134c9ca2e558718ab51c2ac71a7614214a29d050fa26c3c88b1461fcd904f49792b10e2bc6699628c38ca12f25589f15259c8691f2864951d02d9c64984bc8da2e13225e4e4989371c65591f13e538af146494b907193d45c929792e234429cd32d446813e5289d17f38c5c93f23e36468852b125841426592e2342ad1b1468289311e1c49297604ca5e2e4b093927625e938a32368293f10538c4b96b1265985d98a0bb12f15e21c9c91b1221fc5d95226d171662e42724bcb58bb10e5489d2a2584568d111626c6c91b172244ab07190e6982a44e88b2c2364cb1c64f8488ab23427c50d2f28c2ac69a762be27c9989d1b2344b085328628c932fc2744c48a9632924ac319831465ac699561372ace30cb25c5f50b12215e598b518a11711e7195f24e2ecbf0a514e6c871a4a2c69fa220ab04ea32176274579171a613a9392b0bb3124755b0ea5f4a511921c3f85f8b3364859961529c88891a8289315b54c5c90d11946c928c548c838d7)))))))
(br 130
(br 115
(br 137
(br 136
(k 7 22 0x2be545511224c4cf0a12548d851a96234ab850a8654c28d4713208d2de998cf15150c5455f24c2b4284cf2669784c88b942ac897aba0991423faaa0cd534bc95527413a24e659321f44cd5f0f218e408cd2ca5745184c95607f264750aa15a468bf19e9484a55117b33d391312524e4bd9512ae50c4a88d14a264aa93612e26c598ab09b31c2e8cf14a344d9)
(k 9 33 0xd90a21e4388951722a44dc5594a2742e4930932848788a93d1374e43353111519a4f46791f142a984e8a90931752915b43ca30688d62628c93931c4f49c94525260468853d2f252a8848897ae22f5195f4574a19150894e53b1472522865ca9601222da5ead91e5eca58ab27259814a61824c7b23c4f8bd0c22ac4bc9508224459aa21665089c972142638a8b024c90b05c5470ba9c89d29a42c8b936186458174bd91733c174891465c45082e9714e42845594a18e8f8a90a352c9d88a95126c4589796619e14a618d116624e638b9534225430949a21465c85c92205b1fca5a8a2524589895143c2e46691e21e5092608cae2348a10932649d0cf18e55d0b2b42e42fd4304bca35ec9b89d22e2f64f8f600328cab12e17e33cbd15149c2acc70b915d31c6689f1ac2a44bccd1a21565e8cf0ad49c2b50f33a31d6b0ad52c50c5589f4ec2f49921626c4590211625251ab222a4a4db09314645450d2929a4f417e499722bebe8b693b6042fc5689db02a38284934e42043909eb02284bd11929428a488ba156116244bf172284498cd36c28c5349114a618ae9450714f4a68cf2ce31c508ad3451b334c093d28a31c2ac56936134988bf1462f49d89485a2cc204939150ae0e46d8a31664385509330c678678bd1f41ac950810b315a4c8392742646797d09d544210559321c4a504093231c2683925225267862152ac85e86da62208618bd0cf294511710abae253cb49852ba5f4aca52152c093b2720e40e254a865b44c51909a2629e8b8a2a49c8586b18e34859d312e22cc618c71e41c4408ea15a49c4d8569861e4c891b09f1fcba8a594614a9c83f8a32644b8529560e28a8558a52f4204a922424c46cab18e1565288595119e5e9810ad28a45c811674c4a10ab2665348d855b121d49d93716717430c51133564638638a919a8588905d2628a8438cd11262d29344cb))
(br 143
(br 141
(k 9 27 0xc596e29c2b4249912225d8498c71742ed9f1162246b82fc53a8631cdb0a10b71dc535211b61ac4897522229c5f87113223d3308f5dc14d3b0889b64385685697a15a638db0b923c888cf54c1fc216568a92962dc2fcc724c17ca5b3e0fe438db2864ecbb8d732d4d3121e4388ad17a31c6c8a91322dc32ca49a2644b28638d109520490855112112458529962ba668534ec254a10ad4442a438ae21193344cca915b42c5b95f26e52c58d6b07b67c2fc9999f5cc2fd3b0cb5dc524a712ca189d825ac6a98444a719633431c531191dcdb05497629c4c856c472e43891115a33c42cc7196438ae8bd2162e4a694b244242a092925e2444693735ca30b711631c5da4e15a1260a6518bb1b22745c897342264538b5b16af9a30764443452708d31649ca519650c2345f92927e29c93893b526d83fa7a17215ac68cf17629cbc8d928a6846892113a0ba574a5071172b284c9962245753d464364568a31763349491128225c4e88d1412645c87913d594264cb2dcc3)
(k 9 29 0x2f69dad6664499660a92ec2fc4489904c8864786393e29c15f2d611ade498b8a8a658674b72425c4449992a2514db1229982945b8b353443c8b12e4fc638bb14d3446c986234528bf15a30c4c93b2a2244a28a71663653311625d7528e12611e9385310e25c4590f29e574a889d9b64086d85b9865c86584996e364a285b9b62444693f0cb19c32c970cb1944092717219629a8795119a99a962de0b336d4d0a68a12425149d1724546ca76186b986d93124c9f8bb62432c49cc327e43c5388f06752c4b87f5fc5349f810ccb2765ec458a91222e4a294f2cd0b063ad61fc8c89128e24c5345d94b42c5b94f1ae0cb534c31b62ba5c9464a425c25c5187f12752ccb0b343c4dd8b0b72ec1332dcb31765c8858bb4fc25c5d90b1514fc2f9262822245c98615a8b81729388f126a08892964fca88a3142244a79713166d8204bb29230c4c9170b343c2dd3f1225ec2a4db10f23ca5a8a0db49c2dc9717611257cad11e07f6149905b8fa30c669460fe19c5daf6948cc90b51d430458a718e16b42cbb15b4cca584f9664ec4095a5eca38db54c13330ca32862045489d88d322594ce8c317246430c52b125d815259a664c85685d25c5bc5b8a90ce25c8f0469465bcbd86729e4c454a9628a28c598cfaf65acb789d9766bc8c8a2a66142639962de2f66391526e4a4a986b2ba13358cce9761764b98710e3f9474bc19c24e50cb29862dcbd8a31fc19d4b27e0ce878930cb25c5048b04e88f10e294538d132c5b85511a50828c5685f1ae21c4b8b311629c4e986a98618459326d84e96509916530c3c8652625445f99a948a9894a862669b9b215a2cc4cd6d16e4fc2a97310e58c5188b31c15a594a9a6632c6d9292ed11))
(br 140
(k 8 26 0x22e28aa197914315122a504638cf49c6899622c1525da6226650ca708159c2fc65926196196a19321f44cc18c8b94349c408b70a624c578c728e22c8f050d3722a2ec49986a986c9ae28e3649b0cb36c51897836d4312f30aad96d05d4dc6b8c2a7a54d4128e2829d89e88134425e8a8815a41c4b79894845042ea8a14927a2389d28624c538bb33a51d5d0e89222ea36541302b284e9521c4c4849b0a594b891e57c568cf1a229cbc94533a2ec9d9431ae484cb1211224481fc54ca31c4638bd2ca2e4ae9453424f45d8a74e51b0a196e13d28c25d4322e4842b4bb32c28ca70a796e9f8ab8c711653d3b031ccb23c4b93f2ce2ce4d87714e2ac458d18cf28c4cc9310e58cad93b46c2b459d1b35c4cc27c65a862ec8b8a195a4fc21d5b29e35c630d7266a9a162a23126c9152625648597519e29c458bb18e2d6518931b64e4b3)
(br 155
(k 9 33 0x6ca86334a891519e4e45d88930c17c2ecbf19e1764f9212a61768b88b91e53c2ecaf08895ea589c91129c45c538538f62e4548d95d429a938530cf2cca1893a722249fad616650c9c88922e4c8a9aae9985685b97e53c9093127e574a98d711e52c57917152264ab95628697827d41614b695f27a5649c8d129a4442a4cf2524c4a8844a421545285984f9425da6618cae91708b9762645b88f35e57c688b350c5394b1864bccb0a19962ec8b94727a454558af26c33c4e8a90fe14c53865966444a38d92722aca98af176458a31431414fc50c1fcbc9862c6a393f57c1fc29cc34cc50c9f9ae1b24583b89e2922829e9732663345483fa72b784541dcd927a49c4e8b930c8f15f0d909e479464bc504689391b22445c89d2fc2be0baa4b7a574a68af8a92e250461a72678939632ac2056d0bb29a1c4aa93d1a230c9085d28629429d3924e264890bb19e4444485d1a229c4c8c327a15f4ccb70b74544f5270a350ccb46c1c407d2dd3317a294b896d1b24fcae94913346c24e659662e431947504bc8b8a8a2d6ac826651a8246c9f8cf0c28e846d4115aa1853451a3a454234b3172236a189e95a6884cd1b2864885ec59a8214a6586133a2044488d95a35cbcb421332b44c8d0ab250c34871284554ac9672be2ecb598332653cae8cb2f65bc9f84faaec0899aa21762b4a797b1432f66595d27a948658630868b82b54354d0b)
(k 9 27 0xa784e94750d2f2a25ca8656c9d11213a5084e9023445bc4bd333652712f5142651d03f9966388b08ea864d832c4e9411b24bd272ac322544bf92f49d1506583fa866c463a4e5148e8a736c2e41424e8b949c6d97622ea99811460db3425f4ac98f2ba56d2728e4fc5192f2a6225291330548ab534ab8930c74cccb0a1514518b905d972a1855cbd95d166a08714a4a9894933286568a694345c2ec63a2a1965358142c316948345894748b96b2d251ca48c4a9a0c4b285251d6845953f0d14bc1466584794750d4112f14249cd706da8645c8a85b98624ca395329216e8e8a0a6615d49d2f08ba824a454949266d0899a1e59c9f93215a204d088729c4545d96f24e5749f947292364bf094ace614a495d3b253459d5b28e2ce5693f16730c205536045241c4d12251b18909994293899a2e30c45cdb2a6236a588da861765c9290a29c88785d9272de31ca78b32a22dc32d0f14e998b914628e978a1a522aa5d49e93f1ae514599431b64e54b12754c12732ca78a74cc46891272544518b725e2cd154c40a350c5d91b1551662dcbf2b653cb38aca2e2824088db0225ea689994216646d0b0859a26845088da8621643871252236c086897e2a426461a8228231c6932c98a7a4e53b)))))
(br 113
(br 135
(k 9 34 0xc32a226215e2fc618a593e8f9232e645c6c965292a1830cad26c6984c4a1342204c499e1a2216b785699a1c4948c912e478294a11861a5810a595a3344f93f256514948b911e3445f8a52a415a5296b2424a4649595fc324684ad584544b0917142364698cd23a27c948a91924c8478bf5746d8338308cf057294958cd2bc6489884c4c91b10a50f6c499e25c29a5793eab9a526615e5156b13365ca4832ada2662bcad14d4dc4c9522424dc56d295842a4b69652c218b4f44c961242c48a545c2951d0a2871514aaa62194a90da254998388a54f4518af19a13e4e854ada124a48ad14f5844991d12923a24c8924215a5b4b08cd242474811b25f85f85487127a534c90da5248e8b292e5844996b14658c5789950c17e8b8ad29c14a2e2515292a466a1614312e3084a89d3642526492326619c368792f622c9590b2da26c6c87f1c429ccd0cd13e908a1a6211668838ad614a2864c8d12bc2bc338a72b4c311734c2b44b84f2ba24c5f8a72da6399618e1a658490a8e2a4948cb1724742fd891322c62951716612661851ca550c23d231710f6594bb96b16548ca389e99e1a42a4a1252364c918911a2e42485d1326d8475372c21b2a48a494e50c31d473223444088f12636c31c29d372c219231c9b23a5246d8870d21dc53cb30ad64412650d6130c5945251d2453d0a1292252264a396547c8ea7e252908a3a4685a3613e292918b68469a215eb295b29e2d6a4955102284bba6221c19a468c336c286284688c93125ed1f54ca38a194a5641af4dca395b52cb782bc6750c4b8a754450d1b06757428429d3119236caea2e15a544bd8c91b62748f94d10228ca38a14845b4294d1132284518db192958988c32ca46c908cd2de324c489ba3e5749599e1512644dcc91a29485792b2864c44394934d11)
(br 139
(br 141
(k 8 27 0x2dca289d19230cbb8970b29a6a393d19e5ccb18a12ae69417e27aa788d1863448895719e5c4b70f6c49212661522dd3b18926c7055b0db12133d6d24607f11a26c348572ee2de619af2fe22c67b2e59c54a6e2ca2a4b08d90a14dd3f13b0c74dcb89912ca3642a46985f2ae5bccb2824850b08e992244bf89913f30c6d86199a22c2dcd30f62ec2dc2e4ad22229c5d8a92fc484284648da1249999616e6ca8628617e888931363649085fada19c638a712e42c8f)
(br 136
(k 8 21 0x4eca3b0e25cc712b5044c57317e244b59532b6056a8e98ada282ac84b8bb23e264558d95341364ec478bf322ab9892b653cac95d48c1224d9411b24584c4a14e44ed212ea9d92b2ce5aca995b2da27253d6316d3344898d1b218e4589729a15d3715326e51c9c92b2762fd1315b2c65fc8f9212e648c9b94d27215c2fd7b316a182dd7b11e1652356d07f50c31c9d85b9766a4cd9910bb5b48993e09b97623cb716c2f64d8c91226783f97e2da11e4d8bf0be4ec89956998568349322ec538bf1332446685b95633cd3)
(k 9 29 0x23e24c9d95a2446d8c310e1311a611e8ca722444e8a699e47cc70990d32944692e1426489c8a92fc47cbb1b20f627c67c7f19e53c479650a515223ca7a862ac2649306894a2a8368992c62c63f8a913a3e88f92326e4388f8871a2364bb02545b10b31d1f0e22645388f2ea24c5f9862862fc8a93d13a33c4796f18e4c49bac20b95346892123a2865cdaf2322ac9e8932d629c8a9612629f81f4bb13d31cc488727e60c4c91514e4aca1063aca13e1fc9914e23c5686d19e2fc4eca90a12ec474c90c730d3909d2462460c21aca12de58c6182394f216498d91195ccc71144390b13151c468c31b628ec197d13145447d712b25340ba95a7a1b69089f090972a092e12b1b247c5087b086484972f6a184fa7209727c5f85b07d2ac6d89927219c27d2327e9d84f8870f64ec4c8932a41fcb7a66ab848d452162caa18992664dcb997107a2ac4a91926cb70a11a6264284c717e2ec648d91a40c91425d85c8872a421cd32dc3689d04f96e2e5571413345f89112e3b825cad17623263916176256a293926260c4e52355cb59732f623e9d88f97623cb72da15a17c4797326e5ac9191f50c4648b14f09b27ca711d2242dc4b85f13216c528a71164e44799214f23e2d85f2de27ca909f16e12e1ec4589f16e5491d15a224bf0b718e1525f91d2425049c8992765ec5391f24617c459b6176294a183b8432dc2da6616e18e8f94312e5dc8994f2da4645386393618e9986915a0fc2dc5f1522664789311636c448ce13d47c9093111661844d612621b4a18ad1162ea3c8cd0b72a4449390a52fcb59a61a612e2a5312464ccb59371422fc9c95609723e4c4b997b2464e55733ccb)))
(br 143
(br 136
(k 8 23 0xa31c42a2389231b627c4e97e0e43648d08f2846885d996264294ad0711b614a50943122286a59470cb25c14a669431264686d97e2da1fca38a322a2fcd9176344af0ab94b236648d115a2ec468ce122284cf0d919a6388717e25c9b8c707a2bc61a2a0f6a68a1b32246ab8baa422765752b123594c882945949967446a52296545330a192b2364cca597314a4ca821420fabda6215d29450d4d07b544cc84ea422b48a8528bb4c57117b17b2ec2ecdb1234ac8d8bf09f25cae8fe5b85b85785f2a6688673061169187909196e4c85527611e2984c87f2e23e857b0e1a4498bf0972443b8a099e334d3)
(br 141
(k 8 22 0xbb624a79472326d93b242146ba96d0fe2346984903e93a1746486490e3641b2a0932172644a105f07d4a4a39a2172a681dc3f95252c4b94a29a344c49765b84acb714a13c2f8bb28236c4391319a28c4586932c32c2cc498cb25cb68470b7294278bb30c53c528871763345085299630c4596d2b463cb70fa174898bb1660932e4c314a32c5692e36c4657315769c25d4f05292e468598db5b451cbf09d96e62c9593329e44cd317919619625cd293f2ba3350b266524b196d4dcc70a52241469594d10e16e6485f89e2da56843a164cc9b93f06b1464785f8f61dc2dcb998926e464c70bf1b1464468a118e52c859160c753c43966166244224a5077334d30ad30ccf)
(br 101
(k 8 26 0xa6ace454b488b10e44c909872bc4cc5ba96296c192b2f624c5f8a599e58c2a45f88716e0cda7a5b9431435445957116d4dc1fd49242262a6867a822469983888911e8c95e0a695e91a26ab8264219862b45494f19e59ca592b2264b84493363c2b4338871772bca312314d4ccbb0439370872dc3aa962ec3d8548d9946a197b2669d82862e893112204a684f1424ec5491325cc79231b68588580ba5ed571b6308432c60fa4b8af2764cc159152dc5d96d17e6385f8a884391952c529371525781d8db2ba1e4258bf0f624cc78552dc16ea58cf3961fc5196f25c52d6305796e464a49334ac4dc4ba862ce48cae9492ec2ae4ba1602850b4dc478332624ac9984733612cb7131266919130974ec348578ae36c4998717e5b4c75ac13e9185ba9a31c45967097256578a58d219c8997b19a224d3)
(k 9 22 0xaf4dc698bb11e19ca3810e5ad5102542d6f1a633c338a912651c4b94f0c350d4d06392e5cc9889f9414dc5146ca9651c1b248498a96515991414cc504bb0971ec21c6247b58c60d4f13726651cae94b27e2bc4caa21a22a42a50b2962e45155d34c19c3f86d11e25c3589d19242c4dd6b11d14a5d8859731766185985d93e4ad33095a7e50885a9614b1acbd92313e51c478a39a65785c8a936d4304acd12bc30d4b14233c4090b0f232448c989212c64a49e9332825cc4f98e12928a5349e94131d5d0612166c82de85863aba6194b2c69b89190b05b4549989f26e52c6c8ce14a2e44f86d12a16c338771261b24e8db1423d86d94108e5149b8b90ae27c3d90b192548478a38af0ba2b45954b186499772d69585527e58c478cf2a250c21d6730650417d0b1ac4fcb38860fa08c1d97715e4f94f0f64baae5b850c53c9710e34c9d8db2dc6388b1765f851d190a512e13355ca914212aa688715e2ba5c96e31225c5f94d2964ac998b73242a48c99e0d11b25b8b91122445094d31e61c50c5fae233445aea19e31cad1570bb50c568fe1763244b94b54c2dc959530ee22c50c9716623c578bb0bb5345ccc730e1525685b97e18e6685ba3216e64ad61b23246989119a294991432663344654b36ca3))))
(br 103
(k 8 30 0x1492845b98e474b3a6e5ecb292911e4c44dcad88f2da524618b624c2acaf08da6e6589b91605b326584ac95b30aab96928a5ecae91d2424e4a0b1228e5b54b09f2ca5749c96f13a4a4bd989282888222b6a6e4b84dd6d2425949c9892e24a465d1128c2bd5311d13751c4798b252b1813e32c27c4691d28254cac87d14e4da6e23ca394b5b45ba6631246c468509232821ac4396e28ce08b32ce5ec48d372229584dc3f95e26ca588f2d66248e96511a0af4c4b70ce52551095a36584b2967266534a895b2925b49e88f2629f89192b34c29255d1b11b5949b97515e24665a3214b4c42a69b95e4ac4dca696b4cc28c4a4af2a6a3894a361968c857a7e2722b4c711b234234d344c0baa4828a7a1aca99592a21f48e82851b5145aca314962c55d6713732c245410624a155c9fa5619646d1907d27e3346397529a2446198b2821dd6511e19690854a5244d0b)
(br 85
(k 6 27 0xb748ca589119a1ecb189b1862b49d8871761a4a488b0b74444f86ca26222578b785fa666586b12e17e59a6e23c698a7)
(k 9 38 0x32c59861a222b407b2946c8b927e22c4ea6e13f50c458b930c32d190b94c523046a6e9582947b51c5044395222231891a9e28c6989d87f05c94b42c0fe6c8630d68d89d2e629ea085b11a1ec3b9110a792e6883d9521b22e817d3f2ec32485a761a257829c4fc9915e6c895a2225c9d9861929c88e90b12b5bc18cc3136658618bb15e2e448cd12ea27e998919525849c95d2c652c6594f5ec50446d0b0d64ec46ccb29a29e998c30cb5bc53d111575449597b0b62ec57b1e1a21a225c54a16324a89192861dc9c8bb28c4646594b23a13694afe11a2544385b12e544bd92b2fd372dc16e4b92611930c9f88d29e51cc49651268984b8b723c0fa1c43587722a64cae8812f6658ae93617c48cd10bb4ec5c8bf0b330ca08d592e2aea59632dcb6830c8896e32c4d8b793f2ecb193350c898910bb17e44c659631323d855cd929a51826691992224548911723444c8cd2262bcb1a8e1b24582bc4b96e569534dc698a72924f82722cd2312e9f8a097707b48cac96515e4746195346448c8d11b34c518a7a6252416ec486917e4e4509492824ed3d09914a8985fa220fe26ca493d226568ab8bca3230ca791312e5249f0b713148d4d09896e2323f8c33365fcba96b2c211c888bf1a628ca7af6236b685151b2824a49d92b19a0b70fa26c9091d15a9f92e13c4f96f2ea534bf99b1a644ca48a342c65807f5dcab8a327ea794709e444b727602855d2224f85b91abd91b2ee2ba9d8cb11553c2dc8709e1b28ca46232235130f60c348d6d1112365b45bafe16e2ec509492761ac3d84f99611aa793f5bc28a5744a97113a2444b9b25843d85ecb72de2445ed611a21ec3587d2e2684bc9b70daab86914e27a5085095a0965ec9d8a532c2b54911d28d0b0b713628c4696d196578528cb2fd3731c12653d1b13624617e8d8892629c88c8f6226a6859ada2a4a889592942ca18a3196444db))))))
(br 109
(br 141
(br 137
(k 6 15 0x23ca194d3020a158547272342a293b27e0d7274990811a64eca192747c0e28f97523253467d3921eb88878cf2ae59d331191662ac9989d15d17ab88972c25345092b276488528d32e21765089d156638998afa3e4a511)
(k 9 24 0x22e09345ca386b98e3f8998b717a4e4a09110e2a786ba522cc2dcbf11732c4a4a5a1e0fe51d271b310f2cc6b8ab0a12dc5954528e4cc6999e1112643884c93a1a4448a10b333ca38934fc16e5094710230c439490a63242e86716624c5c8bf1125d86583ba5616e6785096629c504bf0cb35c4ed43065a8231cbc93b0da938958d716549c9106596550435071152324488ba2240eea083894212e8595338a0d4b49791414cc8e893a52256475810cb174a4b22132152c09a608f1811fc59841264878939421429f853b8a0ba488bb19e2245f97a0ab1fc28ca10b723ca18cf0e252c42d0f1123246988117e2486b8cf12b49c4ad0f22e24ca18594b72fc43cb316523c2fc559830a65cc50893166186858a3286658a19271269f85fa76b089396116150d394f4272a39411665e485867a6628e38853ae617a918b09494849e823d4926625c9ea7e4ec5043da4e2be5948593313265a321221465092914e2a4408519492e250ca29332761ed7517132c284c8af20a7922ba9661422285093a172908d092132414e5d45d0bd2446189514a3345c89d14228c890a96042166385c8fe2949388d12a19cb889121e2ca6185d1521ae448a785d91e244cf1961965982cc77095104b896ea685085394630c50d911662be31c998b31a6a085c88718629c598a924c30253a9607f2050f1a11d434c548a519252c91069a8211caaa2a16e35c2986911a30c5490f1222cc5393a224992749d2e45284554124c2e8750b71f42dccb11a2541fcb30f20ba4885297e224b88489193242dc3f9520b917e7658133a6245999118624499a1e1722041fca34842a422cb718e4846499e2864845489e96e508e216e2848a89114123c638c30772ec6784894e132328bf15f3241965f8a149c28ca09530ba594618b752c2f4d34451f))
(br 137
(k 8 37 0x5f835853d9747c6784c9922523d84892619e47d870c92fc6984792e27e9c95e1425984c4a899eb082bd1f24e2cd5315320425c4c9568880e257a522ac8922a42c274558a10431fc999932744598109e19e4b93b07733431822a622549c8949312941c8b087711c2566798119a4e44a9361334f4889312724785091714a4ecb6956464af0a124c3c8339020d21865287b2fc25cbd0a10ab2664e98e15e27a31ca1624544584619322f51508f98e85854467911274b30cf09d33a21c4a88115625d272321ac8b84b92612e8591f28a4e48a879116649960274bf55c5789493e224ba91519e2d6999430b3534c38992722ac2f65789745c156989390e227a94a4e24e8599654c4895213a18e4797615e454b9)
(br 133
(k 8 29 0x30c9924664c9312e30c2e8b30b32ae93933246658671571ec4f5512e214290851d2b19227c458970c634c4985b8a0972618b31c425624e6593355c698b353c25640941192ba89f85d3025d4a39792e24a49989922a1eca5b3a09d2662cc2dca12a29e96d09753ca2923126a684c8ca54c5141fc9d18e22c5d9512964fca691713e51ca78d32a6b085e89d22457c878ab8cf14e958aba66224918b929654ca39460a716e8f8cb2a62ccb089b0b748cb792b28e58c9989f97635c35c9750c5842ccd717652ca98b922a48cba9510f651c9f94d0a714654d1f52453c9e8cb0b750c8b9151514cca48ab93328cba9611ae4786588b17633c328a318e8c891)
(k 9 24 0x4ac679332c652c578bd27662c35c48d5714d5149d2fa23e638274b94a423c5d099aa24c82fc9d5844ac5789184498624e578a6a660ae4b8932744a4a31613342247916633a5e8a887f2642948109d2dc58457857b5e50852c498b597b1fcb68a599e9891d0934f4a48bd8891365f54d13d126c08a11325484c91f1523285b98e658265292f249c2de998bd29633c5ba62266c69851a629ab689893f554ac9211655f428549094a622524e91e16e49c69895a529d898929584a8a2212b29ca082753307f12b4cc91a2a1729c8a12dc0fa4c8639314cd1102dd3350c50d1124248cb791e1434f4509111ec454d705596e5143d93f27a35c4888f33c16ea193b2725bd4d08895728698869a566342e89953c48c57cc327e16c5f94509596e6386b0b729c11e46ada2a4534d309d2425c5430b733d1f0bd2245044cc57d2b27634d1127a33ca685ca862a4931411614e51908f2a450a66256678971162664c8a713d25631c6b98b49c13a5c4a0a66aa86312b2626189991227a4ac9310f24ea784582d95230d1f0934642744c8935842beb092111e47c8aa86658284319230a1204638c32dc2e88f1922fc32919172224bb0a71571412c217298a8652c4c43d939176918484a74644c48d09d156514699614acb7126a3a2e1461ae8f89d27e54553))))
(br 107
(br 133
(k 9 28 0x4f84895648c2c25c87515654412e599b21e42049f0964c86ca9a254172364a892122a2444f92648c599422924845397617a284448b91861425d8920966784796b24e1dc2d92119e2ec5087b28e20425cb92741321a6488a72f45d0a13344bc2249197d18e1ac5d97a27aa380cc970be0c4918cd11e2ec2f50f24c11e5e89d16622c4b8c752424c91a9a0692242ea42091174cf0b90824f823cbd28450c4985e9764089782f4932445c89914207e33c8126e18e49c9b9b148c4f9852ac485810d312f2f46691527a49cd58ab2fa554a694745cad12e4f45d97a36493917055a7a638952ae0c631d6313a2842ad3721e156458cd11a27a678a7028a7a5f49392354c12e284bd19a2745ca3e0ad13629c5d1b247c5c84c86766c4dd231415bc8b92130c2444c9661232b45389d2524f45c91719a2cc87a868d85c8a584b24631c8a95a3644b8d323626c3d88db02186be891aca0ca2e84c93e2846688f10251c7112302796649cc30ae174478a70612f42f481049ac22b4538952ec28a898b331246cab94312621c2ed2321e29c4c89f284174498672ac2b412c0da4c926204a112a1d4539412e21acaa85129a4846c89f09f2745987131c26425cbd0a21c45d84993e698948a092e6699611f0da282658950209325e9a62ac0d68d91617a22c3e95513630c9589f11a2549192f29a278a68b623643d430c312649c9582644d88f2ba49c8b43d5703c97a3383b8959212e2204aea1e23e9384d0b613e6593a30250c334cb2e29b8184938ce45449c810b6508504990ee58c979230791c49383ba3e4841684d90223c48c9f11d28427cb9156242498979a629613d1902b23e4ac919432324e89395d095a4e4e8bd09e52c3d09317a8a9b209315ca193d2322de8e91f2823342e85115a104284612ecb7)
(br 135
(k 8 23 0x34cb715e4c9370d323c5f84792231c47c4888f93255cb90d946c24c8912a0b73649b12f2753d2861dc4489d09d24c2dcb311e4c44089b22648c4a8ad32c2b4970d913a256af8af1122446384bc991126594e09d4f49b93117e56c4a89b15a48c5c88d1122451702b28c0e25b8ad14e144448a30610d9544a689ea4e48c29d452921e44493a1a429cbd09d5c44aca6a424c44a48f8d917a484919720c729c5189515a2e85e92929224c569651464c5110ad13a1326c8a32362f6889226189b91f18e2348b88727a29c8895311d246598a32262244b88b05ba7a44c8f926508918d32862e49899a09d0612dc9b8510fa2242e88132c226a692b19612e508b72b432c408bf3122345b93116694849d2f334244bd1374442dca994d19a4849791f11a4a4899371113644e92346ccf)
(k 9 29 0x930894e4a695329650c2848f116176534d90a12564f45e94346c14291850a564642dd4314e4d85684dca148c538b1a36136a989892f0be53c5f8cf15e4fc9323e888a691b2864888d88123a57c3f94316e5c8710b72464c83d93e16e116a199330e2bc50c579934ac638ab14348c176a1a4e2868d99616e10e2348c9b21765e8af136224a185b8b658c51cad0d95343889f05ca9a4bd1f11f16150d212e22362051111123e4882bc488a72e53111f2542645599a698534ad27e56c47c69a8648c34d1524e1125d85da7215a678a1a3615a33c8aa2228646c539751122f44892f0b7264244638bd2e24843d8bf1762e89511b2ac91895a226c86c84591248c8d996618698b31762bc2ec2ed451722bc658b30da1666c95712228e4b8568ba3d8568b90fe176508b313232c22c6318e499b2318c22cc348811262bc245112624e4338a30ea5344a85d8d92842b4c708d274238cd1750ae534579392e424c6c93218e0ba5e8b915412b4a4a893929a1d52f15e444989a628a2ea408af2224c4509965582888f132534889290e228c2847513a2049f03f9421424e88925212e4088f0912fc284bd03f94248c4993f2d22cc57929156514a992f13a3125697611e28c558bd2522748d0a12f69c85e8cb1668d8544ad2564a44e85191a1425783fa4e2fc444b31565a48d99a1224e49e93146452ca88a89962f4d933c33c2d92911625c4989f0ad22433cab0ea1264e847c8b32c2b48a94612606624c698752453d1151124a89488f2364ac448bf2964548c93d28a0992cc948bf2ae4985597a174d90ad2465d849849a722529784987218c8f92723634cb930d13)))
(br 133
(br 105
(k 9 35 0x599b24eca696e43d672da2ac31c6915a9786cafe2ce2cca395b296224b895127643cbd10f5244f95f11923cbc98b2aa11e29c6c86923245cc089f292a7897a4e1dc2cc3b9812a224e47a2614e25253ccc96e29ad38ccafe52423c898ad0be49cbd9632766390f0b1ade44c545292764f863a8e16e2245689927625e328c71021dc8c85ea7a16e9585b95550545027863972498979525446686730a1f4a313d62c24d5308f2564a430d4948d1f02f4b795b08e5252f29e45c668bb1863f88f08f49c4987721eb585385f29e52c3655d28253c364b32422ec6695129a9791929651c5957f2dc3d85ba760d65689f2b65e4c595f0d923cc08a294d252464a895929657ca7a26166a48a78a743caa86c8bd49c3bac20fa2dc29c282b0ace5fc5196d0a2ace2a53d05e89ead86b2a29789ea2628a28c66aaa25eaf89392953c3282cd2f2ac1f8b786b2aa43c6695f53428a87ad610e1a4a69132be2245e8fe10f2948f0bd27c4bd4908f0c75bcb59452f28c84f8972f62245d8a305494a2e8a70921943f85b91e14ad78639262a2264bd12f48c898cd47ccb0b30ad17a4a45b98b2a649d1f2d628a2b4a692924e45cac92b2968985151f4f4c79810ee07b4bd490892322dd6119a6788c8c713d13b43ccb15621e31cb30c71dcb795f0c749c348979b2524618a2967252252c09712aa2648c890a921a230d3d12f2443b8638a7adea08278c73164ed4713d282938638a71764ed5347c524af97921e14a22448a3e60423cd933c14e605670fe14ea78ab45d1b)
(br 101
(br 143
(k 8 23 0x59c1325e98e0aed785e90e5dcc38ab91b10e9b84f98628a26e8c9212a219ca793b2824f4b705bac62d8548c70c724c5b92e0974a4b79a32d65dcc39231860a4478bb1574dc8da860a310c10cc72cc2ae30d4515a33c4393b27a0a4c393718e8b8294c729c57c5d86394613e9b8b35ec9b8a91b21b49d89d27c5997b18e46c678d794e19c2d8a32ba23c4b93d43c55ca288f2c630c438a18539322546c8c915a30c970b73340a6ab84f98648d370a524633c538a32ec4a58f09b946bd816c6192e8b828c4f46c2b45e8529a2638ba166166d786529e4f446c5d09d4ac33d7b34658c40a4e25e19aab8ad2765bc8b8b327a166638b8aea17a5456b0a553427d270cf30d13)
(br 155
(k 9 34 0xea4d94f55ca29772565b94d2e2264509672565d419c9b2f65b9774cc31c871670fc29a689292ea294ab17a13253d6b0661332dc438c914a19ca78ab1525bc8f1270a65d84397f2825bd1b0254508cd1fcb715a2646484b2762f44f8bb2cc284648991a22b45e8a519a4ec4f8bb0c764d610c72ea24eab94e14e2ec548532c2af8b592317a3181323f99a043264af8611124e85b91e618558c332660c3b85b1761864f85b98e57c9707f3861a29186316f30d2f06395f4cc4ba2e1364cc8d9490c62cd4309f22a4f49484faf22ae9397b2d618e5e9672aa324618b30b323ca195f1521615148a9290fe4cc93955286534bb29e545130278d1294508ab0bd23ca3054ace28449d6129a5e4c08568a327c28c5b93336428c8992e15728d8b18f2464ccb587d0c65dc5192f0a25d8518c91ac26c2ec770a31f4bc8870d68d8648a30d223c258b714e1dc3587b10e10e23cbb2cccf09705993a364508c709728d6109717431c8116f1dc2cd7b16f3445688d99a2ce11e8b8630f61dc638a10fa30851a9e19a9982e23e8e2294a90711a412e618c722e256a28772a22a49993612930c545570c34f499a4e12e2a4638d918b2cc6686114260ca7840af6292b79516050f)
(k 9 30 0x14516e454b68a929e33c318a74bc6191d326564aa94916650c2aa5649d13b2aa948670ee124284285a10c316e26c9936e16d4514524232828d3b136639490b333d0f0c3063926c9a2e166a085997618e998a08b349c2c65ecbf9670b64bc3194f43c439412862ec8b85099e49c599335ac5644bca515646c2886729e2a42946912b23611e5999e08e498638b325c33ca312f0d133cc32862be4bca19330c32acc086199e53d17151026ca72640c44094a28d612f217a448d106b16e54933025cc35845488f50c13ab096612628c549420ee34a1e9e89f12705325c478b32ae27c5e8c319a1fc31cab584288a90e222e93a5e28aa78d11464544ed292864ccc0863ae254458cb7863d3d49c998a33026789e864aca164ae9171325d4a6943276604ababe8985150f0995248a9551a22ac4f91d24e5444794d28646c9992948c1fc33cb322e25e12f294c70b6c58af9764ac4bd9d0c74ec2c28ba860c723ca31335e519)))
(k 8 25 0x1b32d645ca092324e4cc4f54923a4843594d4dc1c52b14b624b686912b4f43d95307730c4595b292ab8204d146428d8f14f13728255ca52566c89592311e47d6508b2f42dc1366c98e2424aca316656c939495d44dc53d572ce56ca98bd1865256111f3065388fa2626e176898a714d2cc9584ba3e1122524dcbd14928459831d752528f889a9a518518bd14d284b088914e59c3b93355c2dc2a4b31121a43b8e22de524d596514e4ac598d8a3e61828c8f0d61dc6187b15629455c558bb5bcb1847d5745c9988f966152898b72b52f09b24628c9997925e17a2ca5e4a129258456a7a24e2cc7b1532c628c978d617a2845b94e051524ad98134629ea093d2ba1120a259ac2292a6917123316246524b35bc244288711465e4a09861ad3708f0528be2f4479461463d8a716e4fc3b80ad4f2cc28cc347d1b)))
(br 160
(k 0 0 0x0)
(br 135
(k 9 29 0x15d15a15ec08a692f2626693324e544276538cb0fa2bcd10613644a88716f23c8d94f584a18a19964744ad8113d2cc224712e2244a89210d25345784ed3d28e27aa188f49c49ca8a6616f4eca1a220935bd311311026682b4930458c25b82b91e2225386395e16e938cd47ca50af23e31d130d92224849489329a5849885299a244978ae9325249f1430cd23a47c579260ba204a7132524a91292925149e81e4a55bcb888917223e48894a4e4c4908a493d604244409525e88f9431365ac9784d9b264cac8ae849a3625ec88b28d950caca7a27a8e894a666c4d088dae254490850d1f2528888892b252db84d92b49c2865692f4c42aa9591f27654498b0225e46c4799a11226d4d0891b2899860d61892a4b78972ba959331131eca88b08b30f649ca893354c4f4b0aca256d88d917b2b65154d09892b4bd2318b27a5b85b96712e15c4094925628c53a961135acad85baf649d370bf55c45866d3124e45c9091d17a364b292914e2fc619492b62a6998d30fa4ac9b02b5452925ac9e8c3116a6a3e2ca2f44ccb72be146538bf13d5e42f4d314752428c698a711a6245ba3e2da6f53708f95a344c30b7126524b32468d8568a28ad2742b4490ad49c514570715b42755b2e2574ac8224c2a52a88568ca2266149395913a5e43446c9854a41d450a7a544b584e83d89d2962b8792d22f4b6951142325316242fc518a295a2be3e86d0ad14699834a9615a4d9021420e54906485709e8d25695228cbe91b089b4213622c59af6509810ad4842b5510972dc26cd911213a4c4af09093a618548caa685b8b194217e5284e8a52cc538a30a52b4252a89870fe2dca4957256578274d930d6132c4cc534a5a625bc4dd292ba14eab93f28e2ee4c4b2ab61965184ad4b62432c5353118eaf8294cb17a4cc5f9022be594c5a3606553448d2947c26e4bca4a960fe99aa20ad49cd3444cf)
(k 8 18 0xb086c95612e5c9391461725781966c94a47823e529124f91b0b38529514bcaf17228e5f82ac9795e47d270bf25cd6a5213d1749d95927251d1509987f32c978bb236245650d90cb1a228c3891915a1a48d9112625349c89f294c7021c612bc6393123e2a44f8bb0ab45c5191b2222440ab4a52f06b31c8f91728a17e8d9b25e88a8c71761768f9111112fc2ed1704491e26c5f9b223e2951b09718e519865d56715a4c415a94a3e2ac5991b0921312f56114b236a688d9313025acb09651c42f4770ad2bc544a691f2362a2979651474a51114d091445170ab1529c8448af334cf))))))))
(br 109
(k 9 30 0x1322f48105ca7a9091d1164e4474a909d11d2b24091208b29c5484e8c213c298673424e422c4e902b78475215e45047111714eb288eb2208e9465386712e5055112f44c9185f8a7196498a6a1e14729c5491b0be27c9f89722e264389250c90fea889e92644c2f4c8a5e172a685ca1e48ca129eb78c1a1a172ca8691432345b8a91232742a54510e21a53d3b2be2728c88e8ca2ac8b848ca146c484bd12f1232766042945caa2c490223645c978b728a2ac548ba08ea8651433aa29f82e51d0ba514af8ab644083294438810ca5c8ab13a1a42e8bd16e4fc8d8a95042dcc388327e928b185dd1b282a188ea7628c4752f11b4e44fd254f4bb1690a3284a485ba9a5144989ea42644a883fa7e16a8784ecc1af628a9fa3a1aeb789096f1428b89da5e0ea45c9d899143534a9a4615229412638a3a6848d8bf0a93245148d242a58a38a92da464b793f2862868b92f3224749197a27e0be27428c2e93912a0fa649761843588b0830f64fc3593b09e23c2f93208728c5318332c67c458a924d1b08b52c2ed235051f0978bd11b1fc45a3e48c87897244246b79632265f4335534440fea08bb27e5ecb1851a7255cac85ea4a4bc2a51d136292a588d0c95442f48915125e4888d9256445451314b44515)
(br 101
(k 9 26 0x979252724848e84394240a665d89b12355426c258ae9b85d92661c4bd0f1332a28f84748ca464497b099a6eab844a7e266b28b78bca8a5945b93f2bea588793729c4b8459454f42044c9651424f44f4b71194dc5155112e9d88e897a968a89193b22e22c8a8972228982fd2319a4549f88312e1fc505330a52ec6485094128c32475115266888a291144c1fc4845f887122264ab8a0a969193d22643c2a52f1334fcaf88ca2e2424bade0b7444a08cf22a57c5d85b94b3242ec9b14a15a4488c9a214254afa4e8998998fa12ea5888af22f29d85e47f33c25cd70a316e508a72ac33c5596517e1fcb789727e52c5b8919261812a4d08b7322484a885b942334bb0b535c4eca707f0d1325150509764948e8ab2be45c5389721e4e49f9368684f48b07f1461465493d33c2a49d11d59c4f53f04da7e64cb989112e4dc4ea2e2da8a8af96d29c5b88a8b719e9d8324a916e8f91313b282998a084cb1e2f45053f1415d45055f0a35f4ce9791ae334898a0b22192908d14651b)
(br 137
(k 8 27 0x2de19e2d4a8a2245c4795e2e41acc928699864a2a192218bd0af2225f8909512224d8888b7a666c8ab91561c2ad9309e93687857af621eb184f5172224e450c5f8bd19e19c9e94530a5ec54a6657c9291552c4942ad2f25c296554af24a4e5231332329d88a8d919e6b85c95529a4f4928972ba2f49c8ab94b54c548a8902266465370b935c4dcbf11926c444978bd26655850d112964dd211392b652d2328c5348c84d992594a185197e59d1b05f9b25949d95d12e4e45495114a2ac6694d0b53448b)
(br 141
(k 9 23 0x9d08b2fc1fcd909d2dc3654314329c27a53906116508b292e17e2f51511519c2e4538964ec21ccf284152c0a3a19e9185ba9a10e388a50b935c57c19e9e9524ec8c89713a50c5c88f96ea085088f14a57ca08ee05b9924094923222c3888d14a2b4cd11f19e48d9106b96eb38459671b222422ccf322234bf14126e2329e93312e9085e84f17259ca18971ae2825f9225185f8459b216a6783f8be26648827a424985f8cf19a484448b914e1ae28c4197a1465286797347417c932ac7f152136518548fa1849982e95a51458cb50a959c2d45396715a6c8790490e25349d1411332a46497a17a44828ca9266184498b5081684459450f227a6c97911259ca50930ea21c40843a3a534b39722ce2c650c9d9334f44f49b22e48c678b3abe50850d1d22e1745f8b964433c8d064b026688f9431894fcbf8bf19e5242cec4abe10e5047114d2bed888eada2344753714726ece8aa93d45c4cc5ba462823251924a909760c90cf29a2697d156144448811b22748a94617cd1)
(k 9 25 0x1422e4274b723250cae82dccd1265050d0bf11e35ca915b1aea982d8548bd0ee1d8b713c23e5ca7213b2fc4389524a2dc9c86693a458a08fe15e2fc7b09d2862e43399f30e4ccc99630fe296276578d72c68691936422c579332761ec6ca6e19a2fc568d928252c338b515e50c5b8b90ee43c9b1510a1151334678bf0a52aca311d24a465690bf4fc28cbd0a3272a08508b93641dcb519f27aa28334bda1a56497a8609e67c5f9412b222c8b8af0af33e31a6e17a325254951114e53c64aa259c2dd552921124dd43185504494d91722869e8445435b4525650b91415351f04e9372dc6788945425e8f895286a2892a760b950c50d3745c5445588133a48492864aca5645ea3207e5cc5685ca9a54a661192942fd0d24225e47d4326e5b44849b9922b24bc548d719ea28a3890a5e5948f95b24acc84f88d08121c65149286c88a08c494f56c54453d412f2a39491af4dc4dd9d09d2dc69c831cf30e9d84695ab184dca12829c8204a5081504544c922e524255190c9485330a0902484bd092840aa250c5796d0a1275372ba61d111370872a42a4b52ce274275211512844845495e50c1ec5fa1a25e2fca18ad1525c8b388717e4d94f09d28a2e49b85fa82136334c909d0a1485110874bc7111f25e18cb397b2dd6f48cbb))))))))),
(br 102
(br 148
(k 8 25 0x2d64c4c30ba27ca79372b6879430a5a1e2bccb2761623d88b14307d4ac9b16625652858a26226558c7030a2631cd89492624bc4d85b29e4ac599a510e484ac93b22a49887a462ec4d4ae8b3242584bb93b14e43c5892322a49ca7a362b22c49a91f10e14a2884d8fa24c9088fa86454559c60bb24e8f9792c22fca49331650bb49c998a30fa2b45884914a98873a2631a2c29fa6e17e4cd0d2962b2908aea3613f39c89afa0cb1325251f43c26e9a89b38cf3)
(k 9 27 0x10f18e5a44dc8390d18e46c878a72dc2685b9ce08a50881b121e6718618bb5247924220e879494c495883a4644c1e51b0d32bc5258516549c1e503069a869081e547156624519ce21a4982504789729e71a2e292ae869b525884c4b720611a7394d05b9766095d31238c234c31641fc2dea689892e31c8383fa1e49c2c49f0752141e65b98224e5089894e3c8799c66a41fd2147c0ea2cca48f20b71e4b10c21c43e8af1462ac3cc839426a53504091b196174268392ca186639712c221e31c9a9c61654cc8791b27e34d490a49c6c48a49762de46cb88c72c26245d96e3c825352144499212b40e730c918f22a66991b19631c71859146102608713521825087d1564851508b1c6528d4a820b71564ec6391f26aa681c82adb12362b4e320618634c7191b11a1c4b1135304b2873926bc847c95ad249c8d9372060e5410c68b10da28d3324640c8d8c72ca0c4609411265f59113f2fa43cad94111f205811410fe594251694345e4a70755845a4999a53224fcb08a16d40a98fa31d0726e4ac3892714224ca0a6a47c8b9232362c4818e7454246718a75641fcc290337a6549d8870fa31c9791f06991e2842c5430fa15e8f8920fa0c8124d30c4468850a704930c7913b4fc1e559115584266589795f54926445c5b92f1ce1e46191b18e25e39c2894a1342483a90a2368f8bc8c226a56449830ada9884cd593044d4ad0e31591c624cb895d17e9991b23e1858d02490d2654117652519))
(br 97
(br 152
(k 7 29 0x7f2b4778f240cb095b0ca634498571564346785d13538c2348508d164da84aa322d2948252b28b22282b4328f2584bd86998e60440d8d15652c174cf14943c5e4e30da01d23459067b1a9493f21a5d4610fa26627e695293025342158d2941fc4d8954540bab4ab218e2b41088f21a454948391560b44a84991a2ec2498231a252bc8bb2ca1b48a879324234cc83c9c619433c718af5ec234193022ac208950af124254c914a434b1)
(k 9 31 0x137176434949e62c443d7b2462bc8a9032da24c5592f22e22e16e8f89aa6623e8d8a5123464e3065ce348cbd90d12629ca49352565b48c98e26e5e4485292ba26e879033bc2bc4cd0f32c45412a188872ca48c0b50d2c43bcab0b24644f82c4218ca1ac2c90313545c9916521a12e4c8ab19227c4789613219445181134364850308996045d0ef0d92645107792a4984a82bd6d214c11492322c4c69792862bc3688523e164594991265684c823c4f937166719030e33656d0b16a42650d0b2469b22c47793319e1345d9150c20e4248590da1e4429791922b41694923224ca183b9820c846c868ab1961562dce30a33cc2acd32644684f1160e32364c93524243c798d31364b84c90a0952bc458d30ca4346b0d940c5d85256532412a558c2134678fa11a1ce46c7992309a5b84c9462ac47caf18e2ec678d31622b460a5223226a11e799b22367190f1372369485b8d62bc252a199e0c24987393507f38d1709b34c47d2318d3bc1de6492308f364b10d940ca558c1e66c852a661946393b22e1328d84a4a51ce0d62949947c14a5785a3323c82bc73879554ae8aa2821327786c9e659c8b91b21e4d56d10f48c364294f315646c8b99623e1de529a615507d504b08ab36445a5615b4dd03057286484ad96125e4d4a59412060fa3688f95ec48a69294344845952911f3bc5d90d22a648a084a9b28ca4e1a61a64a5332a62da7993b2ae58439c7d1353bcc084ca9a3241ec8d89b38c1ce999372368c84c8d94fc33c4ca0616d5356544c38c25287927364bc94127624e0ae9095b15614a718bf15e1e6958c712739d370e726e5542c87911e5349d93318e5253f10f48c48495a2e14349c918f34345944dce34641b24c9a61c6898132949c67786c9290e74cc9305f9b2294ad9191263bd030bc9b2434638931de38c3694913424e464a51194a47789b2921b41c87933c22e33c638a21b4779290e3234868592ed59))
(br 87
(k 9 32 0x5b4aa94119e55c9a9b523e2929f8d914943c1c66ca420e31d485052a422a8818a5292264b109f8cf2952906116d26a8c98328e144b287d15a2848c99e2dc7789314e57c9792b22e47c8785136a2b5990320c4b48c11a54a44fc971031de2c4c94c44c433ce324634d6f0e31de1c69997609b484918cf2be39c778bb1a6262818ad1652de5a4ab91f1324d46ca32c08998aaa1e46450b1a132246778e720630450881992196839951a68a8779031823648b9070b743c1fd2117614a678a15642664d42468aa3e4a42dd7b19550c9596d21e29c5993f26443ca52be2fc0ee8f8a52622b429d0f21a2acd30993bc608a10d352447c4a84a51f20e3bce322a58848d0745c20e998ab464214779920e33bc8aa069d86c8529a622c5587399e51c868a70d92c46491f0ab2ec8b8ef09940c30430853aea8c83254723e4545890f14239d310b11764bcb293316632c738cf4a5270cf09324e2ed1910332cac8999324fc69849d35364464ef23e07f266ac8b119e5852913316223e4c8d938d13)
(br 137
(k 7 23 0x19219e1fd7913e2cca9a3219e6492911647c6994a2662cc990bf59445c649c62b25d8308bb28449cc695a15d34c4b9623042847908d12e254608bb20e2fc4fcc72b26c8a984ca520fe73841cd952c4a46d099534b488f9de27e69867a0628c49c73aae27e33c498bb31c7190e1032ec1b4cf2ba27e8c860a5224c33d1b0c72641e5750d34cc1f440d171de48c3bd2938c4a4304993649b)
(k 9 27 0x71873a06146999292c44988b99e31c8c85d10a28e24c5195b06482cce31d4851a631c30a6609431a6499943c6c438d55136664c6a52053aaa9491a2321a694a7e2aa324b10c699219281b02528266679171de38cb12ec1ce3aa2a192206bc871a522143c8bb2aa5948a8fa07943c9f94d09b40c8f9550c745428c7d2921944789988d2ac192249624a8f23cc5588516e2ec12843cb695326c94a8648c499151a631c31ce72de4bc8f8214698bb26d1708f1ce81831079104288948b25682cc21e718d28bb3cc498c72a63bc958e722e1c6818f2434214c91564d859284236a78f309190a52c5692114e8f8ab19614683863a7e20e4385386c966878204491b2588254d920e4344991915646c8b08c9c68b871a06242508558e32062fcef4ec3cc5f93f19631c8b94b206454c10cf24646c778f333a2ac3cd190e731c29d3308ca8e818598b113331c4b9b21592dc479170a732c5f8ef3042cc678ab14e1b4ba92922e50c999591821624c8fe1561326c8fa075282cc88d9032c25bc4b8599e62ac2dccb18e19e839b2132d88aa8a687f2aa5b93526222c568bf18425e6789f32443c2dcf32062b46487397ea38778699e65882ac389a63167984599655c4b95f0fe46d290851ce32c798c71a62ad3329439c8d8ef4541024a44688f13e07650c7f18254c8c84094e28e779e656c958bf20634c8d90d18e45cbb05ed234dcb0873a562468188195651c8b90f23e4a49d82c54f2aa2b26645552907d4d4a694f24652c9f9752da0fab29034dc56519065161204539232f64ec62d2927e1ac8c88f5bc4a4c5956156a38b28ab4acf30e71761768f91517ea983cccf3bc41c5292b34c39cc721d27))))),
(br 121
(br 92
(br 144
(k 5 20 0x795d455c8528623c63531042124308ea5a41c8e723e4d4a29491921f4568d9)
(br 95
(k 7 29 0x10abd93329251c9191b26e23c489ee54c8e93621c3b8c30f614e69809139c9b24c3515627c2147b92e2a4214bb04890a26c5483911e29c3385f0a251823c932264749d91b15228c4751f0d638827cc114a2a84d8bb1244a43dd751f42ed45)
(br 108
(k 7 15 0x5b82dd2723c4ac4aca19ee6bd2b2364d4b71814dc939071a6a7873a5e29e574a391b2062ec9187b24e8f8594b730c2042ccc12ac5145b82158939c539073024743a840a6a5283a860a4e146282ba8f70f622c7d0a30f4548971332ec9f)
(br 148
(k 7 21 0x215332365a4185650854ec28d1f0611044ccad09916c3dd4514534c55c38d6923e46c47d45276624208ad6dc3dc3dcb714f47c898b328ab78b4a963621f52708da3e458429332ec2651d0738a70dc618b317616c518779314cc4ccad23a6088d91d24e4ecb28f72625643288f1ce304a08ad14e144a91a507d26549)
(k 9 30 0x1752de0d6958ceaf634c5d8a98b6754d8898975694be88f15347c4cd0d30a1c4249992d21ce9a839d8b2365bc488990e249c14ea7a8644c9b82f87e1a639c5d8490b61c4998539ee2dc7189747c2ba52cf71ce49cb31492ba48ca794b26677828c852922644891e9e85a4852466c4189890a2604a48f70491e4528991221ee3895a0e22054507390a2ac38981292624718312463dc550488a9b3aba8ca08f90a524be981079144988c94f4ba8c22ba0ce6088109e9222683d032144249450ca6642a8a312e2b4308310e43e813e23d593aa266b48ea276e091d01a96926454a920c5b4ac4a620c4122608851341ac564a71a61dc4d88f0b42147137a0ea4f43cb021323e89884dc793122d24c90a0642658106231224899a4e094de87d0e22a44511f302a083ab3204d2146087b18627c558a3116126818971522063c83a8fa49d7504d5141d46104ca820fc5393d29e5245d9590914c4390b7132214ad0a324e2ec608a715216e568611322884c90b20649c9788f2661245399912225e618bb325650408c224e1662ae738a713e22c5d9ee26669824473a828d84cc85122478a78a090b3dcab93317630c69a063a8a095a0c2a287b8858b7a661ac8d91f39ca59451521ce30a5639cb196915228c4b91d0ee0e43093b27a4dca291f2362b4b70a72b29387b9761ee1f842a0e27c450e2b3a564858851944cc1886110a2a853c9303385b05f28c47c97214458ad0a20755749f09f614b70910e43d85390e23e61827c8115a5d89899213e2dcab03ba3e21c839a6268558e28a3976bd8a705d89a4f823a7a08e4794b0bb49cc887390a2662149593b2968583129e778518f72b24f48d94538d8d)))))
(br 97
(k 8 19 0xaea669b92229450d8915a6789b9de44c9d8aba5223671852a5e14329c39c7f1923bc5f9132144ec6750311e4cc6088513e4bc46d1336438c73873a5e40c568990d63bd631a628a4cc778d3206a5897881a6e61caf8e31a646d0b077a6640c8d9132861f46792f1920e49a8450ef1d4bb1431572dc6988d8d315d22c598ad514b583d9760c2908ba96528a5244393528613d3b02096e1f4c914540c2ed1d09125c1a642852a0625c5da620764343f858ca510e27c8f2525fa3e2ba14a26c47c4b23c244cf08f36411d1b11b0e415aa08ba0b75442555d19e3284b8cf1de1dc7388b27616e9496556459453992266364bf89f25e39c4587d2ac254ac8852ed27)
(k 9 29 0x5f93e4fa6223c5494529649c47cb30a0a4e6c8d30b333c305890b342c7180d5753241d4712445d4b70920e723e5b8772062449389e98223c6485f1964c8648e3132304851270e3245130a72b4214bb12f08f49c498e70f65f4b78a89c6262678711525145684293242cf705584097652c2ecb30ef34c56a8a23c7b8538408cf196c794712e1664c8e71a628a5b82cca72ac5485b91e16b2cc478ab2445149499210a12a408ab2524ec738ef19e135590851322ac7d49c474ab9c643849c9114e0fa67a3612a23ca28c9156908408a2a5626281881956264ae8d302ed3119e4087d15221c5985691e1026c8910ea14e1fc991569390b0568952dc2eccf13219e8e84297e524818989260b6358d30911a62a4ab4cc1ec4c99224e19e5da2648429c678e717e8d81ee98a6e39c54849a0648c4c92123642c648cf4344c4e30bb27a4dc38d330996049190b2e62ae89893a5223c739493bc9b0479961ee38c858390e24a44c8d923633c81873a7644c40d1d0995141b267842a3e24c558fe2523dca293e598558c2116408252459ee52c39c3f90a38c558a291f25c91893a3a0fe9988e94621a8d8288e726616d3b11d10a1ce3aa560fe46d0b2dc2dcae92720621c8d90b15624ca39530f63bc9790734c49c49c559ce47c2cc7b99227c46ca32662b439d030e31564cc838b61343088112e34c9107b90a2045599d32a474909352364a4b7871129514475510d3574214970f710a664ae9352a65bc2ac24a8aba88da2610d24d3b2fc67449c778f719e2fd29302364365752a4a5)))
(br 131
(k 9 33 0x4c9c608a15e3a86d0ef2451512a2a43084787d24c27c0d4675d434c810e317438db50b21c6358a721a11542c4749314e638578ad282474a38870ea204548e35e438d5109515a5d8578bb30431c5d97e0858fe2bc1d49f25e2fc3299a50443861126182408a912a6584786597e1ec32cf72261967189f0e33bc2044c87131c2f21358910a308214c742c5482accb23631c3f8af28623c1c8408c25681d45136423653ccc93324e2fc55a823bc7b8a72fa184ae84fa8a564b92941d4bc84a996624cc98115225c31cef0e34542fcf713b46c53d210c749c2155d071a7653d490952ec4fd1d3242949da3e5149d9372d25749a9594fca785f1262ac5f8ef11610e6592124621419d364d349c38cf70c70fe9991514610e5d825c8a84224c4cc9f0fe2ec778d314a53c8e8719b22763d8f72bc22c3d93b46c2950b10b28238c558a912e4744cd1f25e4ec5046995e28a9188b133063514f71591ee5186ca4e0ea3651b0852b2908518a52364ec5598d0ea5f8c48c227647c6996924e8a8719152d2574a29233bc2768aa6a5c88d87f0cb1568586324628c29cbf08f1849d8ef0cb3dc578ac97611e8a99a5b8568568952da3644791f4bcc08108e3244a49452b212744c658950cb4547183e9523645d93e10e2290b0811592a4568f62966251d33c4cc24d1321a23ca28a725e364a791f2760c116e8596311e594488b29723649d91f28c2fc3f8931b28d85291324245844d1b33c2369a94111b25c99a2a13755c870b92b257885a7e474e7)
(br 141
(k 9 32 0xa316e55c9789114e27e5c9234ece302fa9e38cd311619c57cb18c612f38c7b14f23c3f83d92e5242dcb5937246a28bb0cd28a4d8524a29c6648a7aa60930f69d8ad14622c3f8973225fc9f86713623c21a63a8a25e4ed2310d3225388f99657cc30d31414eca28a293d4fca395f29eb68334c72ac1ed03030c712eaa28ad33c33c9497916650ca394526e53c3d90319657ca9a2608540c8f94f26e324504cb14e2dc639471824bc3d97e1412043185d1b2454a393b2462ac9e92f2523244c8c716e9389789e8a78a0aba6683fa4e364b896e4dc9085ba6a0a50cc4ca8a066514818c628a4d49388a25eb68a799214a48829433206a985fa4617f55c8f9031c628c978bb1ec334c08cb18e2448187f1763250b075524136938529960c4c09570ba1dc4987d17628c8587b292679ee1b226629cc09860f68985b946214b793f0c7334858a299e0a68f9030951321b44286b15215417d130471723e85b9671ec8590314328c24c8b13314622c8f8c32a642c4c99a25644c4cccd1b242c678a727e5dd6b12206124c9b0a318633c4b90b156244282669491562289b12c4bc9490227e1146c93d292204859215f4226518c32164f4458754d5910bf3161fc4794328e47c4b88b16e93847cc717e30d3b0a193b5044eca519e644478a0a4229c504c48950eaa48a4afa282bb86193327e5bc549914f44f51304c94a4d448ad212240866a522ea5249b0a9a2a938ba28214aa289b15629c678a91b2868b191518e2868984ca8a22c30ca710226c514898fe2826788993d22a938afa76276858458814a4cb026cad3342649710a1d46087b1521f43349110215a67831a4e14e8188191654c858a33dce7)
(br 151
(k 9 32 0x1573bc930fa4dca192b0d945cb28970c12662dca091727a1b2909514ec4ecbf0b79514eccb0bb1a638d1d11d48c28255c90aa22fa948c723a1dc659173344ccaf16322e3648e8cb39c4fccf08599a67cc397b2ae4acc986717e4744b8af18e45c266b39dea784f49d8cb15e38c8b99d312654baac65243bd4126a2a28e8b1a163346794f2528f839d3d2a229e9495d1511fc4b8519761de6793b13342c214b31512ca6981669490b1765b49f93b4cc9ab3a2ae6586c93d19627c39c94aca5449d89726ea1a260369514fce31ce50c8993b0ef304b991f15e31c6992915a28c659654c444c61c4a95625c548bb19a1c65c8ad11e2dc16c9f1734cc4ad4f55c24d6715733c919de34c44d6511332c6c93b05d8a91721de4988755cb28d30c32dc59d3b0ef53c5387791e1a65986699650c67a161861de8997e02d22d93255a262a45392917e2ec598711822b438ccb19e504478b72bc54c2a27199158ca18b32de48cbd93319625c3bcd329e8f8618548652da0f26688726a1324886390217d4a47d44c8f8898af4ec4793f39c23e27ce30cf44c5f8b729e48c4b8af3251516327665cc59372e62bc58cef2861de98877a5632c67838c678c92ca575151754ec90a3e21628c57a9e2468e853a2e25d4b0cb0b329e32d330cf50ca388102acc139c598cb44c5d8c91312865d51729648c32cd315729d2704c4ab94a4ac4c8e732cca93308f0ad26694949133544cd04994a6493f05987129e1fc4788122e6586b2561e44a8aa0a532c2a4cd21c4c47d065a6251873aa62a22bc32ccd0e22544c9c61262bc9109596e16e718e72e43342e4e348c38ca5943252594b18992665246c97b27c4ac4c4cb2466782dcad17221ca48a31825d850d292ca5b43356f12a2043e8871222e4919531de9386386596e4f46794942cf7)
(br 161
(k 9 30 0x12240ca38718b91022645394b11e53c488c90b74cca282cccb40d1f0959c69f82e4972664fc6694b2068b8294af48c0953246695f12642c9f8cf624bb1032762ecad11d1320cd270cb2fc07b32ca492b33c8b8452463344c8658a521a114669571b215e8f9671164fc1152b13e1369196e19a2e6528fa24633ca30a540c4c44f9372462ec228cd1467183e8e33242fc91145246594ac95f14e51c5688529e1c65788f22e2648189197e5245d9721512fc4c9752ba4fca78cf22e334a2927176a9823d4f25629c4a89914a364af9371222cc8194919e32d0b3dc2464fc4b95325619c4d8b32ce2ec4fd0b38c38ca71332e41745d94b15e8b97b1222fc93867946618594cf0cf40d1307b21609e194b926e19c938d932a45c2a85ca8a1669889894622c898668fe25c578bf23a4ec4890330423d0b31658c930d6514ad93b26e19c3887b049a564a4ac93526e4ec8587b1465987d0ad26c9387b87e05b42c6695f26e4749d8a315e49cb70539463f85c90b1354cc2a87f19a51d1f11f0c125c9d8672ba1ac4d84ca4e2bc519860fe2bc7b8568a32cc8b853a064aca509b1464c4b794527649c25d2b23e408938939313dc4d93e0a7136818498b929447cc313e2048b97e05c95e498a328e30c9b90b29e55c9d89b12e15e26c9ba0649d13056856a52668669524849d91d17e21a5287b9462526088591e1544f4b322614e619961522b4054a50711142fc8121a1d4cf39c1452dcbb8b313e28a9188f2a6714a38a747c9f89129e2fc938ad0c344cd3)
(br 171
(k 9 31 0x1131b229c17449ca708545c898d930c2ac9f0ab13e31c2bc6b29e4849f9260c739cbc94b10a0be498a90e729c30c8b22e26d0b039c5944c9a9172ce28cbf0c32ec29cf704850b2662625592628eaf89714a52c45c4290b38c31c3bcab14e1fc7b8a52622ec5b0e33644c4cf133146216718ee2964acaf17e0fa1368587f09b3dc5288b28a10c539313065cc5f8a339c1413350b2962ed79085a66484af9452c64c44cce74dc27c45cef21633438cbb10e22c3b8a72be53c9b9791462fc73a762164849b91510b26e998ac8fe57c578bf15b22a42c3bd374ac25677a62594739862569396e26a13e1c64c428d2b30c515410bb1ec3bd5b0993344596e26aa9899a3a33c2dd0b24e53d1f04d9292dc858910b72e47b9810b729622c4996b08a4846195f26e0e32dcef4c42dcad1565b452d4529e54c5f8cf24e15942c5f945136738a323c2664c48e93729c2aca991d31627e9b88b08f28c898539de57ce70c325c23d270ab3164ac9b88512a22c4b8a31365f8b2a8e2d68f86197614e7ba061933dcbb96d23a33c989452e614a7193b15e1c68f8bf17658ca989124e40d0d04d93e7193f13f4ecb791f19a364b19450c324cb709f22c369530999c630c4c8af1ec2dd0b10b2b4af8ab17e28c6794f23a49c8191348ca485053320666cc489929e2069e9351334a49096310e28cb293725648c8e87b99215f334a79030fe33d0b1411364344ca4e10e1ec4a8a52463643f8a916e25c40ccf2c614c498c71465585b91710e4849f0934ec40c559271031944597d2522066789316e618858bf44c1267b863a2628c4b8b8a6248445889a2e21c45d3b117474a292b18619e0ba89a4e1134c49b12b434e703d96e57845cc328a40c988c4857a3e2666189f294264c710333c858a090222e5149513722e9d91338ccb)
(k 7 25 0x2a53310a22c5d86521a4ac5154b06795681893a3e48ca519e5dc228b70f625c458bb2964ac919174dc49ca2aca2ca9493b0b738c2dc7f09b94a38d1d1131273dc9b1a6226858a08e721a49c458a51460fe858bb07b52c52d1727648c699031032ac1fd131c6668938a2a66364499152424d449d2b2fa4dc2151327648c9489ba1652c719861863dc6493b0662dc30d2b24645c8987b23a34caf))))))),
(br 144
(br 100
(k 9 38 0x1d4a8893050cbf214f724e2ae6794515611e57830c851fc0c44295547c09e4791b059b6a3f8631461ac3e8a210a4588f92e0fe1286387223e2082bc6190a308a7028c9b87528a2ac8e8cb0445283918e22c492540a6abe3a94a28c579072aa2dc9a89b28a475810c3136ce86d0f25243ec30caf12f3dc7790708f2ec47c869273cc6d51b0b0b1a53d4d1274ec1865d89b1264d48594b0aa53ce30bb146294459490bb0fa22c5d13663432caf27646c9a8932ac1f4a4a8a448448af25e2dc9b8c711e1d4a796d10a49c4753117d5549a9754542622b21889b0bb5b4aa90a0b423c6d1515340c83a84a2a2438368820da2c83912a0ea1565791b3b250cac8fa24e14aa88c21764c5450c70ab2bd3b01f445897584538592da564a68a35445786d0cb2951d09b2fa8a8528a68cb5448591f0da564ce83e8ea1348a9816644c49d91d52423c8928415e2ad892ea544a48a74c47985f1361e41e91f24e0c4c08a11d42280503221c23ca509a25c8d9450c212e2846d0a541c1e4a309547419e52895034108890aa58831c9b08229c939070ee2ac1e84911229a224a50fe25c518310aa2628f823c448ea578b08fa1692b242c53b1a4343e91d26a268251990e4634938c22628a83c88919d08958453cbd9271de3cc529614c42690a514a68a2b62185570ab8890a516485093112b78770fe2bc128578f71f41c8a302a0c410ac683f9122bc4d1992628a87b85b9c61041c99914e4b8838f32365343e8a56042bc615d44ec3c86123e24c4b8a32aa5142a88926258850ca301a084638ef25e3cc3e94d524b9)
(br 88
(br 108
(k 7 21 0x4a8a684923c9530a4ac9b955075276ba94a2463881933a14d434a094922e0ea8393715646ca2893474524510351e42285443c9493020b49a8ea26818616861a1a3880d08f2ec3f84794a4685b48d28c41c2dcaf19430c2ad270b72bc468a523a554550b68fb26e4ace09071d4868a1af2034229490e25141265b8f33322bca491b2462ec558a719426e4746528c1d5410aa554b9)
(k 9 34 0xa3079a624d9310f628cab9171ce2343a90d26c8f94f08f5a44c45f2fa4bc8384798646c9d8f22460a8551231426691d0a199a52cb795e0918a38f72a65d9930f22497d30225c30d1b2dea494511a0654d06509239c508a692a3345783ca0e1c84d9261c643441d1d11e194938e22f29a8a5030d451ce2bc8d96d2d2bc8a525e13551414aa289a5f449856c4d30a46c9a88f2fa1fccd2565a49796d1451365a59d624295550e715e30c979a912626c5591b1466144a9b124e554a88a521aa68b686219a50835850ccd14519a91847a2a186288bf2de248cea8e24d4914524ecc84585289e46cb494922a34c4b94d5d41e6249a924624c514714748904984f87a389990f6524be81905212e3081a87123c1881e6138650e2a38920d324c4f8b318622c4d8a70b61dc2291b1ce0bb24c5314d23c790af28e2a83287211b1ed350698f2057a86a68791d52303c8a496904f12c490710d46651d13550424d3126e3285559d1545243f87a0715344528c1461264b9a62eca48870b630c1e49b11e0e24f83294e2acad0a2af250cec9352820c44588925e4c441c1348929a4bc189315d4b499915a5297228a5a4328498aa8c216c9984591f1d47384795e15e2b46503d28c5a51503c92622c3587b0ad1842b43d20e39c5792e0a347c7381a8eacc87389749cb91793028e8388972941d45689b23a5148d93713e48cc290d26a4c457d5502a66807a3895a0c82e48b23a49c4d8cd1762bc290a21b12aabc87510e764a89352d22a8b491a33ac48bc9750ca664c49071b404986a3c92e1445d85519a2bc3688d0c41c8950ad284b7))
(br 160
(k 9 34 0x26d630ee51c2e527276172ac8a313e2bcca9550321822bcac98919e27c4688a42843885144559350c35b4978e2ad26a42e57928e654aa90a564a28ab17b2865c92f3320ea9393b2b25548528a2ac1eaea18ec48310bc89d9271866c90a6341dd5b0a32fc435690d91462d81eab234c56c8b28a2ac590364851641ee598fb18610c518ba89a534b90d915431aa69751962483644735221cb48bf30a1fc86b120fe1d42186b1461c45104f07531a4287f28a32c2691608598649c8518e21c5b81e9960fe459455e422cab5bc10a6c92b1de434b495952c5781b2428b91643885525c1c4458af1965342504284d1560c4d9234a50a30aa2bc248720a6a4e4ec2951d1762c9452d238c8689b15e1c5510592f24348f8e30a5185364b4a760e43f82488549c168c28aa1868e8a595e2ec4d8711742e4650da05913c1c9591560fe1720b713c519071723ecd917e54455ade764c08c492f1075b44d8ef2b65443f90a095ada6c97952c5bcaf0b925c50c3a8e252825cb95a427ce311a2ec7d02bcca947214559728a84983922a534cd13514a5681d4b952412495)
(br 138
(k 6 26 0x18639c9897d16e4d46556110a5d47391f0a250c9d96d224718c719e2b41962e8935245252326a2dc5b4d9624aa96919a114508b9)
(br 172
(br 108
(k 8 23 0x8f285370f628cce88e9c631ca683d0aa23426e23c5b87520e53c1fd2709a5e4b094a4290d0ba2ac3298650c4693b08515c938d314e4749594520e38c8686512e2fc5d9121120c32948505a194228352e42fa2e94320e5146386511e26c168350fa0e43a83110a4a814a5c89b96e4345f8cf18632c2890a2ea3e9450b707510a509c62ac3285d12a208b91d4479071ce33c5385505b9724285c8434f721e31c750fa4d85c8fe172a28228ca10a658269122ea8e8390ba2545185111a3c80aa4793e0f44b85390a284088190620e430c8d0229332ea23c2b819112429361861d44d9561864a85c8ca0ea30caf09b95e214538f321643c7b90716e0b4438c70620e4598ba0b91d4858a717e26c6594f0ba5548387b18e0ba7392b05a514558821e611a618a7144c1)
(k 9 30 0x2c83d83505caea6743f90a624668a15e4a685b84a174208c105a1445c8a555c698f7136276c68cf13e2ac2145d0c1084284528bf1ee34c4d89f19ea182e4639791a63bc678ab23a2945924c214512c21822e4498cf13e2ac8e85c93307a61ca51a610ac689b0623343f8513cc6342acb913e145070c30823344d85214a1c8af05915e3e8ea0ea328508da04385390a1ee498879665c84d85ba625085d8c147424d0709b33c214509750fe34c4b92723a23c838cf136c68ea1b43cc7d19639c5154d0750e426c5d18d144790528ea0d610a3a91e5343e84d30a2b68682cc7521a334a10752aca28508da19471aa202694a4288f1c62ec1287d1363343a82b98209ab08512342e42e4851563346588d28aa483a92a0b918633c851a6514328e333a0ca4a8970c31725d8659561564984345190a7383cc6590a4fc6989728a2ecce91e07f174390852bc1c65c84297e34c4b83cc752ec498cb28a21d070429721e61e85328a0e4a68ab2de10a3a8cf15e14a2fd0724e1566586508538c5d8971341a65290b334146618a523425442a922840b62149d97621c3f8cb14625c87843a8e0ec328a10ab1de24caf0579de5f94515723c30c8d043927174e70e73dcc108594a17438c3e87f15e4294d19a23433cbb14489))
(k 9 35 0x28a12714514acc99d3524eca491d3026ca9a1f4da93126a554b089503a96f0e424630ca48855e45e51d0be1869386136a2924a9350a121c0e47d0921c42e94d1e44ec3043bc678ab2ec5f86095e21d1d2ea292a68152da11d3047526a23aa287110a11a5087d224224590c35a44ec1c84291e474a580499e42c9a9450ae0b624824956284a50a32ea6446589529e614544af29433c8fb1a6f4a282695631ab69491c62ec8916e4d414a5d48386d2922bc50d2715625c5d9125b45b9355e41688d33a186608550ef14a41c598bf18e2bc6784d0a592a2ec9399607a3884b98214e738b747448d3108a1085848533a5b43291f17638cba94910e6042145500a0b43e844a8a164468b72624d4608a212615621450cc31672dca50a528430cc114547c2cc608bb061a9a8f8a28c741c2b8651560483ec8f27e1c4699230724ec6391f2bc3229394f0215149193b2f22be2ad853520e43886554419450c2b94a9a847c9538c1467d8af26c56c4387d08d38cbc9510ca2ad1d0469828683e8428558392dca50ca28c0e48d0f2136608890e210a5342106594a4a8cea461435345d4ac0840e4a152424c1c6508c70e30d42e8852364ec438650421849a96e2fc514cf15611a618711145d429451ada09a4291d20e614ce88915e194869351c65245136423e5248d14a14a8685d9c6144638b314929c46d0b0fb6d4294609ce2845b8ab3358902dc2eaf21158910e2bc6685928e4d42098102224c0c829332294da98d2d2568b9))))))
(br 152
(br 100
(k 9 32 0xa696224c9f8f71670b73bc9f91e29c95842a2a16b23d170af584a984aa8a1868e87ba1a29430ca30bb2cc3bd0f0f72fc15e7d98e14e25e529c616e28ca91020fb2462ae7790d28a12a8a9612dca490f1522949b0e314a28c254f717649c2551d33c47c868cf23a3bca287b2662f2ba96122e142878f70392a4528fa26a8985f8c319e2bd030a124645c878a90b70fe43c8f042a1e678548a194a8687908f2544351d1755142945488b2ea4351309722e21a97a060ea4088b8d8850ac228c529890f24545487f33a8789311e4d8818a922a5588792309a4bc3f91522e47cb086d0ea474a888109f2ec48cb714e3dce30a910a1364a8b715ea6829c95126434578b727a23c26ce330ccb09f09b1c630ca328a1d4408ab22640c204319350fe3d8c71de05aa492217e2141ec3dd652a44acb715625e538a889b2ec435030bb9024dd2705b90a2a4450bb1565148187b0fe23c53842a4ea989194d0fe24ca296914e2ac548a5256998428a314229c5b8a547c124998a50f2588434910f21f42488212249c6d10f04b9c68f90d20623e9b8ab29a618a6a9219e1f45b8f711e214528ef24eba9e60ea16607f38c798b32dc44d5305b92e9790a0ea558af14e27c20487871a2e47414ac20791d45104d8a75a4210722c42dc718c70ee47c3f92f0fa2bc7b89f1240cc978b114e31ca504293647c938550fe3dc8a92225e214578c722a3eca2891a063d84acb72665349182692f3ec9b91d2a6434a496d03c90aa19132c243c4bd0305d90a798250722c44893528cb9)
(br 92
(br 121
(k 9 29 0x2ec4f88f8b709f0ae498e316c24cb313324e38cab16306452c99a9a30c22c5111d15747ca2a821630d45691d3a25049982d02a0c42684a0d289a3a8a333a0c4548970e452c8f8778cca3e999451c649c8990f6342041d4ab1ce29a4b8c31523085a50f29c4348ea6e1021c663447d0f1eedb94515a23e16e7b92728a1258b1234cc1d481853a66cc860a3a09a328250750e4266428c22a43e88a524474ba95f26e4bc719472662669194909316e8f89187d514214d311f5a48988fa4e5056503908138c22c3d89f20623c9391d2665a4752b210a4987d1a629c5494a07bab2694451135648511e21e4f8ba84a10a5182d10f304475331e4a29992825a4c08ab14a1840c84f8bd8aa54c86860a6a39c38d6d23a5348111f246624ad1652a41e43114114a2485149f1861ee738ab061294718a6a6647447c899271eeba96529207d1843a8bb62447d4113321eb483108423e53c718bf14e19c2a8610ca1f4674352c243c568a5204c48310922a4395e426c22c7514a1dc16c8105b084478a6a6619a518a711f1a647453a92154434250795a48789d87714a39c558d3146194490458a224c919490f612669891a8644cad0812fcb1)
(k 9 28 0x85124408e70bb11729cbc9491a648c5795a14a44c86aea20639c8690f23c1460fe638589762a448cd30e75245795aa689190f186ac82944095ab08528fa1ee2142c4ad4544884f9561d48b28e4dc63895a3e58caf93d09348c214e310d2bc9d87ba2e28c5e49191f4cc50d1d0e74fc23e71ad614323e9994b27e7788eac22f216d1517b17b48c3bd2b31e4dc3bd3312356447d350e34fc3dd0d24e1c63dc9393315e8b87b9452be5649990d23a51c9f8bf24e4dc7f061a5649ce755c1153bc38c8555c4587715e1fc2d94b15b47c86826c9daae4353f28a39c59ad224e38cd305b2ae39d0f13322a1c67d8e72acb71171f630ca697927a4349390f1de48c30c7392347c1fc598ab246514a1b120a739d032c20ea40c1863a9de20463a2a13e5d80b3134fb1461d4b70754f49d9150930e4ba89108526c5e561051926ab8bb2067b982173081156b494f1ee0f228a2a28240c739232aa9e8d3a8a0c4205650a515a1d4ca96216e1de8a8ab1866d4528af1622a49a8b36742c54d17547410a29c811172c4b29415b42b4baa9209207d45422a38cb72ca428650c2524450b71c62eca492721e5345790327a3a8e70452b45582b49708a24c1e80d042154598492c434c7789f1ee0f2c788f9f6478390ad0fa4f5230ef1f638ca69231ee488b08a710338c8f94d15a514a56252f))
(br 84
(k 9 34 0x16526e1e4c4ade44c2f89b1e654ca290d1c61ec668a11224dc610b20bcae25d45d04921a594391f43281c95a31224eb2879079334175d1122122568650b41371c6b2b4a474b795321a6342c8910ca6655905b99a2bc2f8570b25645585d0fa22833d8906124ca496928a978568cf0478c24749794531a25c498ad08a284b70f32443284a23a2b2b284550417649c879365d47383116e5145f8cd15e284209411224f807252af26342c86515a1e4488220c214a31a21aba996334435372a638cb485291e12c2ca668a517c674669e62e2e88d2a86524a685c5796641f4cc90d1945d0394bc6d49115a15a634a290d36a1e41123411a1c8ab1762545798216519e12c6111a294a48a221424c0b715c851265784288a28c4d84295a15ea0852aa604295ec49994bc295270604a517433c5125432ce723a44c0cb5345b92a5582e92f24433c790a551460a7a19e15e2e8950cd23c4dc718148e32f25a43087909228cb28ba474b70311420a82e8bf166284518952a63049b0ad1361684d87204daee3124a83f174608590312ca1944982d182a09560a190f214c48952dc3d8a32a64748994908533c5117108f2ac9145425c4988b01a0f4938a50322cc8e84511a05786a308578ca4ac2dd1721a49c8e8294611243ca9a12a898a309526cb1)
(br 60
(k 9 37 0x22a568af92a4084da9228c488a4986184206b48ea0ad12230c91aca2dcb78612341c8a108f96e3cc23d2f21a5bcb12dc9787b9e639c338cf14615c498a4aea1d416e5691a21426c799c61c65084da2619e6580b4ad5841249516519a1d4c1056a2e3bc7b8c166438c3924e0b12dc668c112a6186683a9866382dccd43430c9116c29c186624a7304588b4b3219ab092722628c5088a1172c42445895a32c508950ae214b78c721a1691c62dcce89519ab290d10a2c48d08a22ab08638723041903aa3e4546984516e2d22d2b884511a40cc310f584899450cd0cd124b124e186918919361621c90d10f634b31331432c54d06715a50cb790f33221448865a2a6c53716922a3e833cbb18e2dcba85da2a2cc43cb109616ec488a8ba4ec2054d2de24c454c10b14342dc5f23e4d43cc87824c4b9e62dc2dd6f1a629d1f0b74340ec5b95a24e205430b718250d150fa66840cb105196e1f4799032a65087ba9a47c778c72de24c13c7190d18e1f48199e18e3cc3288f0ae4a85b90f1de60a462461dea68d319e39c818a321e50c334cb0573ccb084690a162898738ef1e64d48794324e44cc10fa0ea2266398925425456a2a61af214d0b733453879a06589610c7254a58b8a1e4fc40c5511a1f4255890ba2cc4892f1828e85b8618ea2147382d08a23426cbc90f0ca268c69ee09a11a428353346790d0851ee44c102a69762cc5394211d31a2348196f2a639c328a32260e4619822e8ba8cd22e44c519c609418d4dc7521a5247394d11e34c5188118e4887d0524999750f625c4894243c1c8a30fe1b4498c71ce29c9b0fa40cb48cd1862344a85b8ba1761ee4d95308f30c938f318e186ba982b284745d93630c2ec999c65a42456f04531c254e74f5590a18b116629c3a91528e24d490c32b24a8a490a15a798cb26a2dc2e9272261541d4cd21a20451)
(k 8 33 0x1511b533216eb496f0e34349b82e9561992154d16931ca51992ae4cce292b21e674ba91718e7b8818a6886926799650f329c639222ec1e6538f70f72ecc10a70cf0d3214ce8459c62dc6394a1b43cc558e321a4889305d30425c4697661849c9105d0855d466aa26643a8fa0669e630c4ed431a69197503f8c656856a2a06d2c4618bf22a33c1c8bd90f1d43d89f12c1d4cb26a1f430c5d0612142c448c9528e288cc85895aa0a9228638ca3156488f30c1204ce94d13e2bc4d82d08a4bc6582699a1265b866af2182e8826842182a08251421848a8950a25c45883915a0c961)))))
(br 160
(br 108
(br 147
(br 196
(k 7 20 0x11b1f63dca996122e1968588da3e196ab9671615749a89591d28a608a6aa223e46caf91d256798738fb50c5152f06994a8391516d27a554ab92f2ba4548f90711f5ec31ccb11b2ac574b39d56441d54f0ab54453d4504b0baa1ad616621c638630a54ac588c117650c8b8a195e0fa1fcb911f22a6189b15922e46d3d12b2acb7)
(k 9 32 0x41c644b08c6a0e1f4b3ab22b2585451c517442cc2a9a0b742d8b107304764daaa219ea18a298d4746353d050cfb31e58c3e99518259d5945c8d8ca9914541f4514a99432366f4ca94a51c9a9c522a6d51f0c2907764265152a26f441d4523e4f441d9115d1d45849b951214264b08ba2c2b78a2a3628ada98d70416b4dc8d94a41c8f96527a03a5c8764991f441d510b9304614b58c28765dc61dc52c640cc792b2f65ccde9ad27a8e8544996542a89e94a2ac588af20ea689912a234b991f2ca0928e86511d204de8b292263ce685532ac685cd8f1516cce2a8a1072bc4890317e1514f485967256528c298214ae88812e6154de87d32a32ab28ba1652ba4bc7656b2364cb8222e21660860a0e2149e951564614b290727ada8b596351c34c34cb70b74aca385999e10e4f883aca54c5d85312b2ac45c679861ee9e88d8ac9667988b90750c45d0310710734c2acfb1e651481b16b0b3228a2d66ccac92f31e5949994315e14a2c45789141c9e8c110b51c2cc488b915e1f51f6649d9152a2aa83a834ca52ce54c6390a4d4168550ca07f2948e9530caa887d04ca3e33c5f89f136154aa8bb51432c25cab0b734c5d9021320622c91a15610a8d92a16e214619032a63ec214b31767987984c9a68380747513228a7988d0aa194b113723e1145890715e4d43287d28a5c84c87d05a654b69591f62e42c85eca50d32e43e90a54c3284528a4d4a908e8a92dc5ca2a26e14a8390b0fa5ec1151515640c468950626546555926a20ea293d58456412e8f90e41c204b913620e8a831107164b68af30579))
(k 9 30 0x27e3cd2b11f09aaea5c96d2b219641d811e63222cd3f18146c60447c85b169587b92b2da42c8a8812b21d58d08d9612e49a92f36a5c4c695922e9b88d93d2925e4c29155a54f332574a88665174cc2c447cb71822cc9b92f2da58445483a8623e4dc8a8c73ec488ab12f39c4ccf305293f2dc8ba363025ad5108d9332dc5891a0b727e8d852a2e20e99a161561ce8aa9256417285a569d823d1707ba9e34d1b22a47c4c8cb19e8189588d90a564999151322544687d26c46c4c85b2664ec4588723e544268bf1564d4328450970ca322b08992364083e8aa2ea25e554b69612064d42a94ac48bb16225419e20e38cb72b23e8fb22e3cc588210a2254329521025b54d0cb162468479222064d88b982a285341768fb2e544428e72dc8189b11f09f5555f2f614ab68d312f3ec2e8932d627e8594927a454a187d92b17947ca483da7a22eac8b5a869d846d174d438c45d152be11a8189b117594a893516b5ec4f867a164fc50cd31353ec2bc81996182ac89a9e6b198627e4cc8a9452a253c8389fb1210b10b4ec5593258c528bb172544698b126620e7983107f46c818595e45ac99b2227e53c2e94716e204ac9c13aa6f46254533295b824ccaf9530536646596329e172548f30f32ac5e4a7a36132b6855b125642a5812e20992a5452a20e7454970e352c20e5b88f9e646ccaa7e2a6c890313f32246c83a56ba88a8e323e3cc8398f2b227eb68b1172a4850c99236204af94f26e714ab8a91ce3cc678b109a1542c8b917e26d3d0cb1365ace29672de25c5485c8b21748184696709929640ca48c747c659071dc40c33d1b27e514b353416647cf30e72dc6588d20e2bc4dd430812e44ac9b3051d))
(br 92
(br 192
(k 7 22 0x85ad65ece2962a297547c5153b28e564cc98529216eb494b0a29629a8aa9472d66349aac61623cd5d11f322ab84ed451e651cb595729e4d4548755e454c8b9552b63dc4291f1662ecc48c31a658d151354f45145d93b2b2818858639ee0fe718fb18708e1fd1f1222ac4f48f9ce29ea39910b10fe2ad2b05d96251caa97951439c8f98628a9aa360e22761b56252b26e5348511b27658ca28935e4214bb04a0e20ea799c520e45c9b8812c50d)
(br 88
(k 7 18 0x264c4baa034aa8352929f93b2c65b46151526a09aa283887533453d2b18545c0f47190213527e4bc959150caba8993521aad20af1690f4a489aa6899949134818ef07141d6922e42c939151761fc4c95a6441d4f721a0e245cb69270a243565)
(br 158
(k 8 25 0x3cc99186624528818a7a364546190a059054978f32da11440d8909445d590ef10a2fc578ab2445a45a53b24ea683ab2211b2947395916e4cc30d991e62ecc88af1562a8af8af11723657d3b25630c5d90b22a144c899924e264ad0bf3dc2cc6190317e2448a83a9de2ec244ab1ce5991f2ae4ec578bb10240c5f89713628c489ee0991d42dd0b1022449a83923a79829e3a9263886395a0ea2a8568a260829e8d8ea4bc228ad0a23dd4908b86354f24cae835a2a584c89273322446190a5245d8e30644ec8f8af17e45c8a9350b7664608f31760c490a2ed272767b8ab14f5242951d12406b0ae534f71de126698bf0491fc8518216e5689da2a2ec718ab2a449c9591f0c120445d853221c4b695d27653d65)
(k 9 32 0x2d21616258d4ac718a1b0a51c5b4b4a664dc12b42c7556446dbd26a1de4ad2f0f757413ec6a4e236c4b1a25c5793305a28c2884532a0f40c94d16e294249a947449c2458d3b25dcca8a526a124aea3e23ea28b087b82051f23662ca2961216c890710b56447ce311b4dc5849f23ac681130acc9550c4ad22b246cb4842a664748fb1a534a2a1a30a1563a89710e30ca283a90712e28c578b7584244ad0ca47c71819092294390438e24344884a085156c6819312124569273321f4618af26a5d81507d8c31568b85595727e49c818c31a61f45188542c42ce32ba2ba5143e87547c574a287d2162dc129472b2868bb0b09322044888506451c3e8aaa3e334388851243528689db82b4aca2ea574b4a922d216e5949389991b11b53c3f96307f266a295926a1ce938608552cacc89a4088d84a38c266b29320aa0c88f9891692647d0939322480e28f99a6650d030d355a4868392945a54913314f47c939991761246195921416e2951f0a9a4e6642d98b1a62ecb294342cc298d292182b696311f24e9d899a9656453d3510b40c53c8f9262d2868e31d40ea26a3abc80f30944559452952165204125990af0931941e8cd12e3323e8b29822d29a9552643526192217b1864cb121542364bc61ad22d2b081918216e9b87da3e0b730439091182d4848b221446259909226840969122264ad1351863346391f0ab4ed49040927304f707b93b1865b99910721640c1b0c1276239472922448509990a38c5d87f30a574a39352d20b41c89138a5d4a48ad2a515))))
(br 84
(k 8 31 0xbaa4ebc85d4cca4e5345694f2d2b289bb0252c57412a7e1569a88593d2ca2ca4d9694cc0921c99a23e5749f8bcaae564859991e67189eaa60621e60e4499592d626cb6acaa28858b29c62169b8cd2a65152b1552da97839d1f524165070a1a7a6051d07d0995950d0145164390fa1aca51822b44daf219aa4895332574b48713022445d88593d1226045da3a8d857838c9590726a42d8120628c0551b13b5d4999430a3094a507a4745d52711b33449d650992346059908a0c4a496219a1570b628c4f8ab15e66b023028e9b50fa1749398d0b108d1f4388624d4475591223285baea2bc7d8912862cc8193d2d22b4a48ef1fc9d87399a16e7b873936292a38870668ca4984cb321320a82e8ad332b285585a13d4744511d2ec0fa5789b38c39c5119e2c51507387f4dcc587b92746c15c8711a27c7984791b33c27cbb11554c2dc6512643485)
(br 76
(br 88
(k 6 15 0x4dc9738c9788f21c738ab2d228a12c4982dd814748d90d30c11a5b8be136a38bc9992bc236bc86549c53d3504929206d5e5453340cd0ca41dd551589)
(k 9 27 0x7659949d6527e28c8d8094cd3321eca98c79a64d4a388723645c839035149e8911814746055126a46cb48a8a761ac99af24f46046507d5845444924e0226088394325e5848d8ad1663040ab320646146698126a4744107520e48a2a1de49cd4887206528c0816e3ec519350faa89b519a4549598d156ea8fe4758907527a28e0b71f5274548502bc7523a8a8b32964ac9f92f2665b49d8f352428a5b91715a2944748d93328e5744290307f4548b8a294a5b4319ce11f4750711d2bc294ab09d98e7787793326c45446c8aa7ab1841cd31ce5145251d53c4cc8e93b27e40c9794723662431c73a2a1f65592b2926689f9332361d4a78d32da4bc5596327a2cc489071de474f324c3cca1ab21a61a663819cc746c47c7b28623e13c8b20e23a60847c911272948f0c716e34ccb0c72667784cd6511628cc496d1176048d9990e72444f51d1820be1887d94a3bc6989390a24e544998d32863cc8f8c11363bc4cca311f2b42dd1b0ef2acc311d5247f03a9ce8188d85b99645c608910be2cc798fb09b0be46ce713315a7786388e9ce34c65a2a0ad4ed07063a2a438ac91e1ce8192624e4f4a193b11646c49c9f11541c489171664bc46d1f20623e698459de1562dcc30d321c34d530a523c6b42c25646c8f90d15122ea28a52dc3a89f06596e938910af122604b308695e21a5b857b02304a2b1228a2bc14a9e9512de4548696e244608ef18e24cc0b325242948d87f21a519ee16e4f452c46c9e92e19c4598621c4d86251b47447c9e9792ae57847d810641c8490c366446d4913b14a7b9450514b715e41c568f725d650af23a664558c32b223e7793526e1554ed452164bd5105ba764bc9e96115a2c66188fb123025451d181104475990c75251505791513e5684f9563cc5191b1ee668388ef21a46c8b8f740ce3))
(k 7 29 0x14a50c81a163dc718931762cc4f89b15e17e4885d4592965190d1650bb41cda93d15e1f44da56256b4842cc321a474469073123dc4d8af28a544295270725949e9960b32446190d11a7987119a4544a96129a4bc5689d96229e8f91b)))))
(br 168
(br 108
(k 9 29 0x528c49e655c6954d2ea26ebe8b0b2a54c7d89390f26e978879c629ac0933071af24dc979570822fc488c147c17d174993124d4818e72ac7b84ca3e244a98f310a50c878b194f11315e4c87738ca50851145882954d2041745587124e2a88992758449c87ada246ac830c91a6e1567395325e1248f9829e8154c1122328978c4a4e4cc408932fa182ac96d23c8389d9332e25b46954f5243e84ec9a94a14aa68bf2862ea9f9910f748c488658c4aaa2ad2f2662ec2b68f8f31765544892f49cb6891a9214a4d84ca7a0c3194a78cb1565b49e9822467d85b9271263ec659372663045d92341c3cd610e70992cc458d317632c4085997e1428389a96238d135142b2604af0b748c449751462b21cea290330c9994f12220e6091321e8686787f10d40ca193f2fa5bc87816e61903122869ce4bc28c40cab1962bc87a2610d32c8596f27e28667a0e20ea98a29072a6122869a65241a6304ab10332c8f94328a1c45b90f4f427a49cab09929a1242b871514488751751f4a49e613f47c4fd071161e630d0f0712c43cd3304f28c21ea599614625cb794532a5645887a1365d90338c20e30c434b714b47c4bccb1464c857a6610e4fc678af19128e8f93312f52c5e5075d41c64c8bf20e91865848b12938bb1951d)
(br 100
(k 8 23 0x145186554c29530ba2149e96120e4ec264514a69024f44d56125e30ca9a4e5d41769e9451662bc2ec2ec8132c518678ba19e42859aea26e9989944c2049789b42c3ec838bf08b3bc4c8914740911024bd456c45d8a296e28c8385d10a474c293d47c02b90ab68913022dc4ca6e8a89e96d2c2b488aa9262438a8a3cc5149913d21c47c7ba9a1f45186194525e488919362c6578bb8b3a8aa797d14554c6251511542c30d492ea24eb0893a6641c8f07f21626642d2716e2cc4589997626c4ccfb0bb4fc4ccbf18616e77897a8a216455030ef0cb49c839e61de2ec818c317e44c2dccb0a341d232ac26444c97891a8a28aaa8a330a28a5bb1228a9d90b1134544545d9360a562d4d04b94a28d3513d2269989da9228a30d610a541c455750b5b122a6979b110f584998bda9a312818a9a7641c41d3f12f20e7788b474e3)
(br 76
(k 9 27 0x91841d232ac2052721e21e5ecc08cd4dc32c194e324e55cad8c11228f82c4e31862446096f0ae49d5515724e978554315a425c97a9215749d61065a0e54c69845a4638c49d030b128e4cd1307d52449cfb1232662dc930cd0a70312b4c30e32c4598c11421865b8c08c1204624538b159418693b3221e8989d94d2464d53709384b96e618ad1661f4898ca19633491a928fa8a2143dc1ce5ad271de8595328a2168785e5272b2bf859c9a9ad49d5713321e3dce3093a9a38c8595322630c588c10828f87bac235a3bc5596f21e4fcbe9592c214a9aad20852068993b2de5747b94f14549c8f9353b2978cca9227648c51471a9e1eeac9492c254c8589b22624644ca593b30c32d271824d4244ab162c4a7a12623e7190b0e340c514b11273ec244898a714a79893ab214523e52cb727655c9f9031c628ca987b2165b4879371223cc42c5994a7b832ca520e1865883699a244898a315e73866ad28696319abc8852ca20e2dd8127e55460483b12664c294928623c9e830a3e93f38ca988112f4dc89a3e2f20b75e44099a5a4a196523ea789b0558cd67c3355749c3bc668b307d24d6d12f16e2b4a493b0af1868f9271ee43d2318211f27a2c2d496d292304c324441c3352f39c524b10b11372265b49195730c609271852dc414545946993309ea064ec3e9431a630c4353f21e8588588712251c6696f24c24d130ab3bc42d070ef524284558ef2c45849d92745430d6533228c3e891434698a515e2cc589152963323cc578d31de40c9d97535a6554328e5e449ca286221a9993d3025251f0931a623e61aa627a4544fd3b2461a647d4b31a2444585899a27e43d4510f28cac891b3219a99865a0671830ce310e25ca28f311541c878931de47c1b4cc8750e2588e728e1c65b8a50b72041c629255b322956d0ab0c52f0e323e51c919070d30e22ccaf14932cb78a4af2454999272b2204868b71951d)
(br 68
(k 9 35 0x7a53449c6d12a1d4438c31362bcb396214a998591f62e2669850fa2689113529a50814747c155e48f05da9a188898cd28c49d0b0810a511e589454f45e49d883a8a868be94543c1342d67998f13365cb12e258c4987da061026593d21e5f51d028a69887134294cb11d1946188d534514950da1543ea4610223c2445da8a9785157930a5544d88d1864345e4cd15e39c9e96d142474c1079a8a474474588e7196614b68c311a4344897153599032ca55e4938950fa244668ba23eb284356929e42832c4914d0a130458a8a5b46687d026a9a8e8a68621963053d0f314a3350d0ba1c809185d6d4ab2d61ac478874f4c10c10bb23cb589321427e8e92354c9d8918f35f4a188d0c12048386514d4d423a55aea23a71853507434645650c307b90260a8aac8388669828a80491f4bb146434879155e45e4c10c12fcb68cd25e17e5296558422ab8a920cd13625c558a75145191527a2542ad1d19658427e49d1d17e3345d11d1d4ac8618fa0e71031f6558ba514718f32442c50d0210cd2c4a102119a5649e90a19147442d3d0bf48c7784bd1d2ec23a618cb17e3bd610911914759511554c1962ce738ef276284bc8fb21a5587129a2b8f72860752acf30911942351f26a23aa280510d3344289e91e608a18a296230c9f8911032bc2c55d2964d44ec81a5e09a5593d10328443ccb24e08b1964fc9e842564978a31223342e87123c43c919532ea38c8529589)
(k 8 29 0x15c2e840a3a24e609431ee9e92243c2aca511e19410260a8a28a71848a1a28a9d87d1471c623a67aea23a5144289122628c8791aac89515a47c978b10a68c114d14d48d3f33211d246ab99921e41c42953694a5893a7628a6594332aac832d1d18425450a5e2465888ea3e1c58902ac50a7a60860a8a1b53056b2fe50c564ef14d6a4718718bf44c5650715f182bc83bd1d5d4878713622b45892f23e4353303eab21ce408c89220a42448d21e4bc8f9b1162304aa87115a585350c114d2942288e91a0774f4608610ca4291f25e2543896115a0e4588320ab2a643458a662948fad215a8a971)))))
(br 164
(br 142
(k 9 24 0x9d9430f62e4878cca6e564ab9231374bc52d0327e21e7985c8c95143cd3d1a52c2674b68f3115192695d128a8d822a64851a162346695736222a548ba0d43254506231c3a8a132c062e89995e409146c719992ae4fd891433cc1c9b21152064fc8d83915e39c5589b0af27e30c5d28a33419e558cd15e5bccc86513e144a28b92a422a3e88ac48a128e248488ac9b21229e8f327e4dc4f56128a5e58108d9632ae2e94326e4fca2ae22c40b346ccf1a6664a189eac61466386c8b12ca38cb7a7e47c24c9f0f33bc21d0715718e658af11b2e42e4b78cb23666865137332bca9a024648a1e7196614e638ab0a71ce8d88d96226e5783cce321c20e21c648f318e08a7e1c623652d3d13f2bc4ddbd112236cc85490e27ea387d2f2be87189718e2aca692f0d927a8d90313f3bc6051f30c52c5589198631cb58922fa40c25d1b64421e7190323e31c4491b33441c30c7394723e878c91b14fc558b112f1ce4385598e0226685895eb788194b199244b2883a7e25c188cd2e443c3ec9f94f46c8f9432062e497aae2ca46ca5ac20c738c7d8b91521c6838b28b347c6c4b10b5a1e2e4918a913631c738890e42a4c90b10c734c5c8a94f5451070e318e30c4d8d3206e8854a1e19691883b624f48d88387198e34d3f0738926045caae20e43d610578e741cef45499)
(k 9 26 0x2e5811de6f4d89690fb16338c8595b0613bcc305fa368395713b0c30c32c58110e2a45785511b244ab89da668f85a53b5dc97887981236958c08799725d54f13b3dc58c5697d2b611b47cc888d5d458d4d2ae32c8392b1564bc46d2311f53c47c87aee0b16056d0b15a4b099a1ce57cb11ee8d92f11a27c1c65889a92f43c9912b30cb7857d1b1724ec44ab620e3e89590e2366784caca0cd11e26a568a92c46787793530c4686385c9a61352c4c3264b8a3e10e43c9107d13247cd910f2be4d840cc31a632c5d91b08d142838335072ac6388f97e09f334f709918e49817666899136136618924dc558cb11a4486399e0779863c8e31eeb884d8b93652307d1792645c9921922b661ac2a28a28514b919a30d231792bcba94d10aac82647b89b1c510b214a69353243cc87072144248ad1623bc6c447d2343c46d6111f4aca28779561622a8e72e42acaf08795e658b589b15346c43c9f91f48caf8bea6a16b58c8da162163cd5713710f58d6110f24646cd293509342d2f0c726639c58cef25e4fcc4a9a6182e448c8521e3ec508950ba798a926a5143cd3b2fe55cb0879923535594f450c47c3ed432be54d6316346ca38f708741c858c70548cb18e2fcc491b0725c56d13338c4d85d12648c8190b1de55846c619622444c8bf0c31743357718151c598c715e73854d6d38a59442843cc327a5184c95a42c27d470cd48c289720b11de52d071364fcab869a1657c9e92b24646cb88669ce2154f0818af28628c9f90b1deb18a920e6782fd4f15e50c549710c332cc90838c91623dc8da6a156324a911b39c26ac48cb2aa594ad90330a674619433346554716906346c5f90f6044fc4f92b28639c878cb42c4fcd311b11b38d230ab20e2c48f9431924fd6b4ed15))
(br 142
(k 8 24 0x1c62e42bccb0b941c22cc70a61963d89716e14a3cc2e975204328938f23121074ac99b3a4dc4fc99b0a5b49e90d2445d86593f0f62ec8b8bf19e8184088903a1ac4d8871220b4c48450aa26e4347528430c2fd07176468528af21a0b4508b70cb2344389b1751e64ccd299d1f42289b8a254c5c9452a47f186156a794b2464cc4583f13e534a983e98e1e6698a293332c8b8a9a1e21e8984d8cb21e8687395e2561a69f92715254c8690b22616e578e71228385b84ba6e4cce312728638c8690f40c99055a6e264958cb19e434718c720e51842ce716e284468879963168189baa626ea189b15e22642cc71721964fd070c3514c1)
(k 9 32 0x3dcaf87b19e2bc6188911a284751520ea2dc489321f60c144c598d3065a262fa4e38c7b889a562865f9550b704c96e93a1a2066781ce86a4e9f87b0869f638c8f04696e32c3dc7953438c81b1619e23c5b8e326e998679e613e2dc3dcf312233c618b909f1ee609132d62fd235148784ac750aa304a98e70f61e41d4c312214a4682a4cb1942dcb90b72163585094d56c31c618cf1722fca98e744c14a5095b26648c539e633a4ec89889a8a54c45d611615e49ba86302aa81d5132465e41e90f0a251421c264f30792e46509a0ea2a955113256604a193f2eab0966172244608790f321638c651ee122738a18f60ea39c450f72bc294559960ca49c5387f09929422c4c8f224448c87937172959860af2841d49117232c4d16134a2a9550d432c7b865a8a4cc959f69a85854d16e938c71a66454f2a624eda97b32a5bc4ad4b37a614be9652d2664c697510d4fc2469a9ee51c44d330af1c62954309ab029d89a97640c5d0b72562ec699372ae604918e32763ec4797522e5a4818910a133c8513321644ca31230f615e7189a855cc313b18618652ac29389b8b34ac45d6b1ee21e998998f62d65152332c24e23c719865145592b1023dc3d83da4679824eb096e3cc2887928a1ec1ecb926648c558a1114a98a18f339c50c919460ba31c738b710f14279893a6a16e9185ca8623c27e899560a72145130439c918cf1024ec529431c62e451865a662dcc09691e658c9fa9a9e80d349cb711624c7d8bb17e33c7985da46127584b922654c295750b930486a8a0a52dd550b72bc858999ce43d07))))))),
(br 142
(br 100
(br 125
(br 156
(br 119
(k 7 24 0x156279410ba1c4338b10822ec24cb713e29c5853b23e22448cc72da55c5789989319a2cc978950fa2248d8a74344f42bd611ec1722cc4493248cd0857aa227c909311622ed1308712931c53c299662ae578cd2821fc8b8b726208b2ad3d11729c4a4539767485cccd86310e48c4f8b11328987b25e4dc5390d1dc26503)
(br 87
(k 8 24 0x27c7587b0fc20cb70e2234538db12607e3f8a782945c44c571154c457c83a6e1061f4449514a444cc49662624a49b8db54c818cb9131ce2dca993725299816e14ae649cd096d1623148b9894341371fc3f16e1c4a30518c1292604b795116f0fc3a4bb1b6558710c54344355311721a94899a4e156988869276244542350d2dc40c5d8eb2a623453a0e2a88a8a721a44c598a30b72343b93520e11c6d92931c1ce9d93514a2a4288739323045587723e1728b85718e1ce9e93708954c5852915136c6b)
(k 9 34 0x8521c8986d26a4a4498790872ec3e8cd18e2342dd310b95044c9510b73042ecb10872a431c3ba6629e45c10a598951322845895121c338a92661ac8195704f0e345c599d618245c4c8ee32e2946d8a717640d07044982184588c514a3350d4bc1dc5c88188187e438eb28c31438cb71962826388391a226588438aa4c431ce70bb12f2cc7715130415c7188a98e9b8a90b729c45d2947c21c41a3651c49857266758a33b249ce19030ee2aed68818770c66584388d99653857d1b2cc2cccd19738c2dc790ab58c32c4599730a334b19272a638c59a6e2be4dd8f08939c57d291291628688b9270872dc9884b2c622cb909b91b3ac518712824a44498f2ae40c9890d1622e43b8939c65282dca31ce3ac999571968f8978b936c0870ec8d91f2ae2c244abe39c9998f1b645ca994731c28e21ccb2c62b654ce30e345c58c439b610a528718db25e5188d9491c645c598cb3ac3acac91731c65cb99cebf82845489a152658af9463344c82255f18cb985b8f20b76ad472a610e4689987d3042a6d68d69726d88f8c2996948468a92c25282943b31d4f1fc0c54eca30389462c4871374844598b22e18e898a724e1463584b08718e4c85288390e978469353a41fc748d211631c7d0c751447c869072dc31c908851525e4948a51215043895128a1485488a96e988538e32522dc869130fa5145507f18e1c652a6630441c454e325e31c525231821c68b89326654c599130b7234a29293ac9f)))
(br 116
(k 9 25 0xcb16e2844a8a7a6e3ac32c9916228c0fe2b94a1022dc870a716e8a81f49f16241c5389922a21c428a554c21c4f8a32a68984099a1824884dc534930ee2b93b25e5788983ba16598284b712627c57a2e9d8af0c649c4388312b45c8987f22a3342262994125642c8512f2ec14c790532442444116217683827cbb21e2dca10bb29420c5b94e28cb91171761fc488c118a58c518184ef16e2644888b8fe28c22cc52bc5988a996123484659131133bc599631764288a87790a45c9f13b26aa2832c8507d2ec5c8cd2be29c53d3b0ce44c5182793e4550b15714a2ed2f0cd4ccab0b392331eaf8c112654c5c8b105392627a9187785e0a67592b2cc21c710cb51c2cc8d21e14e97853a2e16651877a6a454b794b0b349c24c539768d8564830771ec21ca33064cc9185197a182448b915322c4d51316620e5385b95620e5d82ac41a2a58c598fe14e2cc5d8ab2ae48cef13527a2f4a783f31e65cc494b22a4a4b288d0ab29e224468bd57ca38a321e8d84191f25627c4491345cc7)
(br 144
(k 9 30 0x1568d8c207d2bc3143e86b0f64f4718758af1844189f20e31d6f0832842bc6d0af13541c8d9760c7184588a129e4396e14a0e746c5d1fc07d2dcaf2662cc879172363bcd28770fe9784bc8728c718b316e508932a24a45e88da1e31c4485e91a18a4a87727639c6d84393e08b21c1fc5313e236db88d282114a30870ab41c9794a13d41c9795e28225e8393d0d220c5788798e11a3b8db1ce25e4fade1423145c8e71b627a578c72824bc4f93b0ee8b83147711620c4994916e4c49e8471de18c9497618a898a790742c85087a0e4ecbf883a9e15e4f98925244c75a2a29a0854bc3f8af41d270b308528442cbb1372bc2dd290af29c1425d9021812bc938210ba534948bd0ee29c4a88594a5585788718a518ab88b9568a9960eb41c129434af21e2541f47918e29c3d8e70bd1dc2c56d5bc2c46912969453d0b1461fc27c5590b2524dc4089511a428538eb0fe6945194d18c2dca78690f42ac38c8927a2ec5888695e27c4094d49c196578b1a4e4bc71a2e15f3ac9ea360fa252578a313e8984288d454c1)
(br 160
(k 8 24 0xee1766582cc872dc4a4548fa1529d8598b11565c95115f32d970c62e4669290a8a9e49866a921b6818af8ee2367586698e6045283b93d39c7f0bf9491fc9d9512069584ac931ce1dd6f14911555ca69892da4f455d8111528c4ed752564d40bd1724649ca8832d6126a54c5c95140caf0214c0aae24c24c871235243f855a4e2ed1b2a242c24d0d1574ec21d0310d2bc3b9de29629e31ca2aae40c65a3e0b745c1fd1b38c16e298b12a238c9f03f972314544cb2de0fe32cb70b721a1dcaf09f2942bcbb0bb15e46ca395f17254d570b931c4549394b29e5bc639c617627c5b89918e4a84189f1967585d8e31463ac6395724e32d1f0a92ea2dc4984d12a27c52424855922c6854982264215511f507)
(k 9 26 0x638c109f2cc6d887a9a53c7786c42456138c7588515227c36d0d10710a308429de14e46cc7051ac25c8f218e58c29cdb70436ca78ef18e5588797f32c57863883a6a33e9b96f28a5347782acb094531c6698f15228c87854d3d1465994714732c9594b2de8d88aa760c54ec77a1a05a588e360427c7189eb023bc9594518a2f45982ac7f13e6087197255c978af544156578eb1574dc7184999a21c06e439462e485871a2a51465897a3647c284c71de5d84bd1b21a2e4a891f13e7381dc578ab14e1522c49e951564639821443f854a1a57c779350c143cc089993b29a1021f87b2dc29a819810c14354914910d2be4d45d959302b09750a944c818ef18c083635571264ac434772c638c8196d45c0fc5850d5e421e24c5bac21d63f8818aba764cd0d16129c234570eb14a2bcbb0b721aa58b0a6e65855cef0851262a68b95f0825b8a313729e658a7a062eca48b99ce1667187196225e2f2bb95f29c22ea790f31d1b15f0ab2bc8f90f26e2764dca99352bea78cb1c627d154c44993d14e1fc588891b638c99a1e28c10f4cca932c4cda50c221ecc98117629a60424c6588914a20c598304b72bc4fac231c5346588729246857962a583e8cb44c196b092f16e2f6989491462ac538e3256a88a88a887d305450c0a1e77813232d8d17239d0d34a58ca29510af5352702dd4f292c696315f664469810aa172778eb1492ce9391327a1de2c2a590e13268443a8a0e25147194a2ca58a3629e22c5d8b314e31c7789f14621452a1645529)))))
(br 139
(br 116
(k 8 22 0x2bd571fcaf2dc464672be4fc4f8ab9de1de44867856558958cf2262450b0ab53c156958558c744c3183b08e2dc8b0cf242504b088d18225ca58812163b89585b815956778ab8ee4fc8788993eb58498c70fc4552f09329c55c2dc932fc1de4290b18225c4581d8c620c338a717221c604c746c3051f13d1194a44492117a2842b91b22a1129a886a4e26625d0b08515e6285782a90b2aca68bd12a6084887d2044d4998af0c642ca710d15e5b99602bd573bc9f92944c5b9330a11ac44d6705786713e1fcab12e4188c9961de1dc99a5610e8d89984f9066385092947ceb)
(br 101
(k 8 24 0x12f13518a57d1b4c44c4d91412c290890afa4e44bc4bc934a41f52708d926758818a121c4f545031491584528874641212952944c4c4b395e12133c6c88117e1b49c8c12820fa5489a9132bc224912142292b2823044b8692364544d4910da2043e92914e9883653d2e69382fa4892f2826a4a58d68c83e96e29e2bc8708715e25cc52ac604c98a2a268f81564195e296538b71162ec4b89f8c649c504949262c2898a28a118a9c8948af2fc25c4888d1822044c8a13650d08c95625c2b94f0d94d43388b0a52e6244a70bf2344cc3f132126878245272846284b96e21e7586292f2564a48c98b14e1f48716d47ce3)
(k 9 30 0x1310994f4c698513968453898a52514d89a93321d60e233c1fceb10e1f51b08218e264e30ee29d6114d56c44d5909ea369583151b17e40c6d86717638c6389f15e1dd4118d4344e51f12b1414e5190a122653cd490d09312b10e5587723e44c3889713e4291917e6c87788d9324882ad992ae42cc18bd28217e62a422c42842a4ab0cd27c5d8972d61562eca710d26253473a3621c2844195e0549562bcb597e2ec7708d9560fa5d8af0ac176418c742c2ac579d610e31c758ce14e40d2f04f0911fc958eb30e16c5d8952360fe318870ab24c3883ea6a14e1f89718731c5f97b21e5044694d162718718830e31423e9b603babea6a3e60824c7d21a5d49794d2724c48d85594b14e5149318e2ec2045b162ab8971b250420cc106b53424c7f0ab18c8da560fa2ec410a09de438858b915e104204ab33455c5d93919342c8d91612b2ac77a6607d18e2052b12a314eb08d8778a119a2bcbb1d64cd5314f2662849e8d90d656cc99191d68585e043906ab8490ab4b4b18711622042090f24e4fc9d90d2324842e53318229c9793929e2564cc498779064351b09325e29ca79392361dae62568f8c089895617a5088317d4542f4eb2561d6365190d95043acbb0bb234284b10198fa2e49f14125c2543e89925e284585990992f48a87f2561b28684aa5a8d84b4d907d2ecac8439564f45c94e7185c84b8c114e454e319a254468b115227c46c8b2fcb7)))
(br 153
(br 129
(k 8 30 0x21a2ac1f8b30fe12cbe87b08933c8f8ef1b6579565993112a2849c8bf14e36c5e8890558f6264419522344c4c10a717e40886a166582ac4348115e608c52f25f4588610fe1e45506da1a112434989961e4408ae1561824c4cb1a432d4d0539565286590d08a5043c8a53645e4c58b314224c738cf13e2fc0fa8ca261561d94d1b21a42b9310a62947791f2140a65f8830fe62c5295b29a3bc67aa60bf0fe4c4a694f23ebb9130f263ca994727627ce30559964e43f85f95e36c2ace31ce1e4a30a8ada584409a92b23bd2f0584a69564890d0915044989f1422c4ba939514304868db1665e4a28979c66681aca329e2045887909944c8692b2ae36c5f93119a244b9)
(k 9 29 0x1dc3145e93f1526591f1de51455ceb0529565f92918e2e4304304bf0ee5142acc7172498e30a90fa31cc78c12cc31c59a361962326393f1de2cc6b0ab2722cc6c94f23e55cc78ef1522045f8c709314a9d8b90bf46c7190615e2844888519e534528b90932a43091b39c09314c359567488129a4a43c8eb12a29438ac239c468a92a24e4988c11312fc7199a17e4f832c548eb2ac24c9f98e27c6291f0af3bc5982a4ab18e678498c719633ca28b936273855a364c83d93b24e5cc4c847ce330425e71a9616638cbf06696667867860956958609522560fa28429c8d126204a91c61328c8a38a128a47c6088d16629c5853b25e488488cf23e29a57a4e15214e9d8cf2fc629961824f8608948cb1f46284f19a184db13b2ae594658679392a46c92118a38c6da3686812286ac253c8f8a12a65149b881074966638b90933bc32cbf1ce2c44a498a361529182fc9326e31c5991b36e5145898229e3a42085509648c3484995e544588a51322e47f1191de2a4224af1822fc9a87f1322c4cd0b338c304b093e14f52cbf865a5e38c3189aa36262d289f29c236988812b2544225291c62e4304cd18e27cdb43c24c2ce4aca894f2426591b0c647c718c11264647d1723bc4f87198e1e49184345c9512422847d1b258cb30958ab2cccd0598d94348d91910232c548411622e4a70b91842bc851d65b8718a88658a64e44a88c87a0ac464b9067315131822fe9788c89495e8681448529466d3516e122204a909110f2e51b13929ca30b712a2449195f18e4dc8699aab93b2261dc2a4cb14a2c450877a8226e44c9f15736453c89a960b7264588a110236c528c712232c5494e6dc06696ea892955c548b16942d665a4e19651886a361453344985596e6dcd284294229c608b129649c2dceb093166778a33a44fc214658a324657c7f1d231c1f8a719e3bc4f90d4850b))
(br 160
(br 69
(k 7 32 0xb316220c6386b25636451a3639c4f8bf11b38cbd83e8d92a44e48726a36ca88cb0cb10e214a98e947c46d310992766292927a21a8c88da6e236918a784896648c4187714639c6d8c713e8588d885a5651caf8ef2ee28c4f8bf1961968f92310e5b8818ef0cb4648f8c52525ec908850cf3a45ba4e10626e49c749667589c94b2563ac9192d2423649e95124e244af)
(br 152
(k 4 8 0x868b72146092d18d2dcaf8c52528d919)
(br 76
(k 8 25 0xa4aae364a792712e0feb58eb19a24463a160b342d1b0aba7a0fe8d91919a21c758c720c1969f91b19a454c10b727c5783652b40c32c5992b1793a44f8af103464a292d5841fce307d2062045c8a51224dc9197710e31c7587725649c578e33bc3bc4dcb31c63153912b5343048195f1ce3acd494b2a64644092928a524a696d27a4ac7488a9968f8438c525648c859372ce2ce558124b73ac3887708727c3144186b28c8f85586595247ca50b73a4214b91231565782dce31062ac7498e15e31c9f8eb3042dc5292a0f612e658cf15e2e441893156272a88c11f5071392ae2bcb189511a6f4cc830a3640c9f92b28a3150d)
(br 81
(k 0 0 0x0)
(br 82
(k 8 23 0x31a1dc48d371de4ac092bc8b926e18c5e8af156684638bca1a485070715441c5191b221633c1ed0315e31c3f8b90cb2149c88727a47c31c1f53b1224f438c2e93d1564d48d9d62e49087f12112412255a060af24c358911d618cbe91f2c638d510af36507156ba9370821ec7593d2564641ece336243420e49891086ab96129a2063391f0ee7783b8930f65445c91f25638d231841c419e65a160fa8681d1c6334638b92cc1291c442b024849c8393a441cb1)
(k 9 32 0x41c7183599627a8a95614c469225344090d17a39c438429723348f8592721c4748bb16e1561acaf11b0ef256298e910e4fc678af29a4e42ad0723e162718338914342cc839451b233c638bb1d65e85b90221a65926122628838ab095a1a59838d072dc41c578b921420e3a4868b111a498cf0ef3ac65a160e31065c9024b8858cb0ab41c488ee21a08559c719b10b247c5d8b712e8386598a4a4668e92728c85e825c3591926e41cbd2ac2497907f3143884b9820c26384b8c72cc25c8385d2a25e4938771b219c389021de2cc8c9230c60b49b8e312a1246d8c713c544628952fc2050d0ef16641c6c8830ee18c6389509219c4391a0fe2fc6391b06638c4a8391b213c62877a1a4888392905a31c428bd12255d1f036d79252164348b72ae314748412ac5990d09267824cc70b72a25e4629561c4948b319615c248db2bc092558eb1b24a4208b34e4236558278ef16110a8387f2321dc9326e39c8f81097e1c46384b96619c24857922122718db2e47d0434b39995844d10e544ba8bd0923642bc6795b25625c738bd0e26c4868bb2f65146c8e30af21a21c5d996232434b31842bc5e88a0fa20e5c902119215390af2342ccb39620af544c11512548fa061d20672443d8469c62dc9c8bb1d6124348e90722144a8bd342122628489b21226389f88d2042052141c9493e2c20e22b89d8b72ac135890ab5d41c48118a11f0fe488810ae03eaae48a0e1643b86597a2ec5b92905d0fa4684898a20e438830911c432c931842ea6590729a6c85786d9291966247d22a2ac4a8920711963e8b71664a4499153ac12e3e8d913e1245b88a0db32c4f8710f62544388696e2ac6ca720e24282e89721a6c494832c9720e234778bb1841f53907d16e758bc89212e2288512a11a49a3616e66894975304a9))))))
(br 167
(br 83
(k 8 26 0x3bc8a93124218cb093918e25e4fcc1a5e15665a062bc548ef18e3148fa0e272364909310c686849c959312ac97a3210312f38c1592b1323145f956a58b5a362a64dd8f11b3a441c968d90932cc6588b2a24648fabe43c122318532965842593721a334c1881116236418b92a624c878879de8588589328c1662ae558fa42c6c8cb0ab21c6691f2dc57c5449939c42c42c24ccd2365b88d98e1565f8bb1c62ca5245da5e216738a50fe14a6c91f10d2bc9c85591532c42c674a421c658819564a4db0468816c4228291121843e8719322ac20e7190f25642cb70992941244383e90238c338a30ee2accb15e2162ec518cb3a424c2f65b859ac243840a161dc1dcab15e31c40ce7304bd18316e55c4985d9de2a4458d912f28c2ecbf12243c28c8d9962bc2acc70bb39c32d2b10d36c13941cef16e4a4b39212624ac8d91517e7181c6778bb5f47390b1b61ce5192d40d3b)
(br 69
(k 8 22 0x40c658429892be2f49ca361468c959031a6287895849a3632ce912b162438659ce14643c959191965b8248b10853bc6ca1616249c8791b2169489c82bc4b9d242cb131246caf92917e2148ca262642946398d2f2564a68af2325949725d0b0ee1de43857aa63142cccf2ee43c5f9d210f4b49c8bf1c6524a689ca064288c9461466d88999619646c9b90f2164eca68e20c25b8748a12043148697527220655a622260c27491b24e52455d0d2724c495a52b085591b09d95f1667493725677855a8e4d4738e30af0c6518db19e1721f4b711b1fc3a4afa161de5acbb88dabe51c9a8db1ce33c318b72165d92748421e6593b0ab19689889abe252738cf16e42d51)
(k 9 32 0x5585c862afa18a7189c96e32c2dd1f2521ce4bc6787716e598718bea521c697a561571c6559075bc4bd4554463894919122334811291822543b8a51963149ba164341b232c5985b8ef2ac5796f25651440aa21b25290b2842cd4d2363a4464184e91223043888118e31a4495936a21a11250a7216b2e4c509114a43c2f51310f42c5b85595e18a959de14a3bc284af16e2cc8785b972a889793703f3bc879c623638c5985b99a2bc958e919621d29584b2a369492b2264bc8190d2ce4ec196d890b2ce5142b8ab52459575127284719820e4b687488d184da8284ac98d304428b914a44c3c88125238ccc9192ea448b29192de4ec9f97d3125b4ba861102244a490774425e41c8d95759454861122624ba96d1c4bc8a4a5a4d420641c2d93b0da39c4987198e2dda115744c5d5b52b21443882509a744949192da5153918a11940c41d472b620e9d96325644c94889ade51420665a162324a4b91192dc44d0f1192042921564b8ef14a81a5e27271aa221638c54440a262fc7395f19e2d69b8c725e43c8190d10d4648d891103524d90609524e4bc8710c6234544db1266247793516e39c96937151464af92907743c74a621572ac5f9031022e440d1b2722268689c93217628a9a98e2267189591332c272a887f24e46d2912936c3a444c2cd3732c6d97523285860871a1a9789495f12b464b713514949c2ed2f26e58c46d530922a651c9794b33232cba8db232544530cf20c5b8ab9514ec46c4ed574e471a0e1962cc5b90721644c71a1eb089a8248e341c9d90f23639c858af966131294d925e216608898a515e2e497aa21d243cb718a16744ca48831665dca995f16143c4093b16e42c7392f25c54432cab2542be25d890ee23641c5290a18424ce918e1de42cbb1134e436d2f16e0c24ecd928426ea493124e58449d5f16e5650d12b26e44c868585132924e486b0a94a423e8b1)))
(br 83
(k 9 31 0x10d1ce5d94b14a5d49c97f10b46c8f92f1632162fc8f92f2964dd070bb46446c858bd23e1fd1504b26483a565bcaf91b1320fc8a84f15327c5c89718a1fc4acef07f13e334231212522dd0b0868c65287789f22a42c668a520cab0c121649c4f8e72441fc3bc9589f41c459195cc578db12b13b15e8395728a46c298911ce42c8c85794a47c46d1525e6584988b2de62c5785790b252334a943c46c5d88592251824c58c7f1de4ed2f0bb27c9e88ca6e59c958a32361428a88aa621562dcb91612fc58d0f38c272508bb196236748c523e36cc18a32321f487065a5e59c2ac5e8e72fc49ce312f1ce9583e8993bc4c4a512f18228c8d9274e4524b912b21c5ec4895e2568c85ca3e8189d9750cd2dc9b8db20638c40c50a7219693881a3e0a34e4b109d98b4c4bb87b10e49c9c8a126e2c4524e327a1268a8db0b142c4f4b725226222a489028d8a99030674fc9690f0a112243cba9574ec54c3396211938c19cdb17643c9f10d3644646d9612042729d96e1762ad5f13917e2943f8db1022451b0b11535450b41c26ab08658ef2ac6051521e28c32c9307f1de8584995f196598488c727c32cb72322c4e95e42dc8c8a50a336c2ed070db1f457c9d893334878434525074ecb388b33e5dc958e71b656cb998b22a658878e72be2a6a58cb25a56c5f52b07f28c18d831534dd0b027d0b1b63197316e22d270cb2bc1fc46cef15341cb98bf29646422a4999627c32cdb2ac0fc2ac6d8fe334638b189624e2ac9f23e3bc5796625616e598db0bb46c578e70b332c7790f23243827c4852f2de838971072844ed3f07f62cb384717e2a652d0f16625e868a593b5dc4bcef0791765b8868a2a3295843d4946c4ec5f9374e4e311b21a0bf21a5153b13b4ac3045490e16277843a361de5ca920cb5256307d1c69c86ca4e0bf2725587d0fe27c5c9070cb36cad90b2a61ec41cef29628d190db10e8f8af40d6b)
(br 152
(k 0 0 0x0)
(br 144
(k 6 21 0xeb2524e48688d031d1326e77a3639c59828d132fc46d491b613928ce30c54f42bccb1751d25849ca6a2a61847f2a21d28588796e1962267787f4ac4ec858bf2ec32d27)
(br 181
(br 76
(k 9 33 0x1492ac9d85727a47dc125e13d2ac8f89f41ca69270e34e4168491022729b8e0a1e42cc69152de54ca289187f1574fc97838d1f454b78899d61c644cef3acc589f2964d43ac6327658c9392b2261c41fcef24647c438c51b28385e91a22a5b889a8a16e2e50b0b70a338d0f0a316e7384ac7594d24e7790f23e4bc518b71b140c2b8e716632c6c95ea8875a362922250d06598215e598a6b0a4bc8d81ace352432c5904f8fa4089597215e32c89089aca388ef27216e8f89594d1128693d2f294871857a264347590b1225bc4a51531c748525512e625ea58872c64f49b9271462dc9694511944c9485cce343c2ac869492be2f4778a34e41569d93510e8185ba161c62e6a292d4ac1823b8c70fe1c45c8470d64acb188b18d3bc938758ef1422dcb1a1e28c2ad032bc15e8c93920e4bc8690f1d62dc0ee878b71164ac9310f42ccb103103256a491327a4dc5b90b15e59ac209310e658ef0e92bc5289f06595e2a27588119a1265b9451b21de4895639c20e7790f2c61ec4888d11318cc711310f3bc3f8898a8a5643c9ba0e4fc8faa620e544489451b247c4590f0af44d2312b15654c91919091204638b728c204638cb42c3ac778a50fa47c3884396e598779732b6234658c528a1fc9f9490e218e8f848ca14dc8c8b714a9c85587f16647ca993910e8187787f1962449d8790ce44c4b89f10e2345184698e3145991f1292dc879c61de42c5587f1ce41c518b746d81)
(k 8 29 0x7382fd132c247ccb18e2e4558db0a11724f53b0bf54c1c5231de252869272562a69a9451664acb295326e4b45d94252c3f9271964a45f8a5a1e2346293d0e274857c658eb2467490f28e684ac92729a38c6293d1b255c5495114648844cab27a38c5f8a91223649395108528c8102aceb4e4598bb1b65447194b24e43c958d92c432c50842946a48518e315648c9d8ef2562050313b2a621a7492316649c9693512740c4289aa6e27654ca38e714a2a4468a31b22c487a262269593d09da2694a3619628c758b32465b87595f26e40c5192722643d0b))
(k 9 31 0x5718e4fc9187d08527a5444a94d27e4e4ab1ce156658b08ab31412c7496e16e38c3b895272204cd1030214893bd130c62345447d09239caf09127c2aca30a88892ea4f4a28b31c610e6385799a4dd3921610a9f90f0b2234628e72841d69c8579221881129c90718e2446121608caa238c8d8c26588312a1f4b289e913284188e9294204628b71d23880ba559222a25b8a89c631c2494d0f2285590cb1662726295213944c5b95b11a41cd90cb47c196334598c51844091b22643d0d0710891062cc55a5a465291071d632c8190b2ae23438cef18a28ca98b321e47c739455242acaf1225348d8ef08931c418e919a216294b30352dc2acc51190c70fe075392142250f11a308950a11f434e9c8f2122188591612a23344888b15e464710c52a22dcd91611153a5590629223343e8a15241c44895108a0c4578ab05b8ba2bc6119a2a24689c8f20f26385a21615e898e32363343e82127294820c30891584b98cd00a2340e88518a1e41487707a4642c91f1b2524188952b25482a46c8fa454258a30cb2144a84a99a244816044ec3bd032462dc18e28ca2a72718912160c242ce91031f4ac88111321649c4187f31a1f4718814a4b9))))))))))
(br 121
(br 108
(br 103
(k 7 25 0x494a08489321843f8712cc1665c50b0fa9b88d08726e5a8ca4c42cd0f03928444c9a97a1334dc3b13748c1944dcb1196838285371622485a925312544388852822340ba5893d2561ac389410921f4994a42649313f1312569496e26a126a49290b142c9094110f2265a92b46c4a45989b1372a519095a362525a94a09944c7495e2b653c42c9a8752ea1e45a8a310a22c5e88911a2a4498972325c4988ca1326590726654d03)
(br 101
(k 9 28 0x16e3045494b166388b3136314998a70ce22c4483b18227e5a8a90a92944f1296642dc3148114e2847f0b50971fc5704fcb3264528c11493155f0a50a54fc9489222e4c49991362c49494852a0e978af8a2a3244c96a3e13f23e4c8712424c4488a125e2043f83f14e46446a6e0ca47c52a0603bafa89892a4e0ee1fc9928229e53977089a7e465a72b62a2958c3a5e4cc2945f44f45c98853ca532e0fe9e92d0a557c1088ba32524cf97f2d6484c0913136c5849c4f4a44fca7a6e2dc4944c95f16a0fe4d93513f2dc3b89b94a09e9991742cab0a08c11424c51714b2649d93323e242939072bc2043288c95121662c3387f13664c25c4f0c216e429311662a5290811192dc909312f245c8988d1425f4578a51222cd810b31dd0f0a121e2d4528b724e16a29c3f11711753cab12710e9784c8a594a4e4958b724e4644b95e1824e4a091f18a2842653f07613c4585094a27e5a852a324bc2d49311f5244bd2141ce3)
(br 98
(k 8 30 0x17222c9b2e2544a993712220c26d0f07e4bc2dc7f2724c42f51910f1164f84c89f40c22c8d1422a415343d513025c474949272564818912624dca70f62162dd1b10316e5189b83f89f10e598a716e5584488d0b726447cb90134a72dc8714f23e1092f1812f45489f27e2443d87745c2cc8395e15627c1425590e46c21c990ab0849d9270f2244578599361369f84fcb741c13287a96272519c61021512cc8d8a11022ac990a13ac284519362a2578278b330428c9c91a11a9883944c0c1282244a287129a8b8530b63ac3d86b24e42c4f08724a524a89310fa2443396f4bc9b93f0991565144f8eb0762b25c9661568d8559031fc2ac5c8911520ec2987b1421ac98a261028f84fa4613e5b84f93614e2e45997113222c54a1e09aade8990f2bce7)
(k 9 28 0x15614141ca78990814ac9c9290a745c5053d2365b82dd0f13e9884694210249d1f26e16a2325596614f45c21cb521e47c3ea2623e26c4dc8993127a2dcb326645c570b51665182dd290ee2cc8383a4ab14247c9193b44caf18b0b72849792b26e47c4e4a31624649f9412364cc465171172ac45d310af1021364ca1e0fa599c629e5ba4a39c558932a64f41362b258a9e5ac9d9231024592b0e941c16e41c5486b05e4c44da829f8a78b32944dc2cca0a16126838911f4504928a510f544839314642cc41d4127c4ad3304d93b2624649b94943c318a929c2a212e5bd072dc22cb329227e5493924e8f827c499664f48c87127e47c408ab25641cb52dc8f8912c65b43887712e56c5592113e22431853a3242c9393f28210695a2e2164945a88111618c43c970e247c5493122e2c51310b11347ca30b32a297813c4f96e45c22d1f07d43c8d8b3059ade46c5194113e544a293f2664e4938b726c55855a26718919590cea960ea9ca0e2d4262499512b2898970b72c4504999520b738d270e32ac2dd172bcb909b05c8fa4bcbe89f1252d44589908746caf84c8b94f4172a797d33e57c9385d15248d192cc4084f4870ab2445c8a91622d4a288d0ca2044d94e25e51852a3e41c3f95340c27c4dc95925282464a88fa0e71f4a30e32162c83f0e34bc2dc8ba3e16e52c548972763ac8f91b0f652473a1e24438cab226026d232664ec309411f4528930964d4519c62ac504b72bc21e50422d4f27e26cb70ce4bc3f87b14627c5394915645c8f87711215e8991b26e748929190651fc5a91f25e12c4dd0f24e2b2a9849a36126a08488934d446c4e5131721d89193e2bc4944291926a53ce313529c24c898b513e4bc258a72ac43c9596e1c64844c94a5981f4529660ae39c91182604b88a28b14e44bc2c47f4ac4fd41058a728d85390247c8395340cbd))))
(br 116
(br 101
(k 9 29 0x49afa4a51712229c2846686b0e25b89497e25c4cd5f266558a731e21c5d8b712e22d8b27649c46422c5b17e09e9796312f4cc81099a2e22c3f23e25e75843a6e33c09e4a55716e2ec4b9331224dd3f052862929112578a70b749cbf8b0abe4b449a2e4ec8f93f31633d7b12f17e3ac458b323e33c9b8af16e4a45713716e4e49f8da1165844c88112e4c4928fe26644c4f5612524dd21292156334628cf1763048fa8a14a22c4b89313215cb695f12a2a46289119e2f42941f4a910a2325e8548bd3044689898a4086696628419429cc51669ba1e0971764ecaf9022a4335370b32442144918248426e54a661025083fa521022eca510f2528b89489726e2eca494e07f5049b9130aa1a4449250fa45c4a89490e57c334408ee0b6628a71252f4584a513f28429cc1091182a28528a748458c9592e55a1611929c46949072184294a914d45c4dccd1792649f8a2a660c2928710bcb0231a26a822f29c8bca422e25946346910226cbe835b42608529191766641fc85982184389394a50d0c9835afa264ab1424ec2483f12929c296559212dc5f92d13d29242c93b162523491f19e43d15)
(br 103
(k 7 23 0x2c48b0ba0971949924626c3344903ba9e5051b0a943c585131411f426c878b34945049310f2fc2c4b715e24a2b285a522362364c8932842bccf8bf4cc2dc54a32065265150990af1a45885b8d62fc514359362563351b0fa19a2a9212668683e9453126049c9712421a45884bab254c9191909b43c579332f453c0a498892514b881d962044c0921122264a5)
(br 95
(k 8 23 0x4695225c4ecaf1f41dc4289103a2bcab19a4f42dc878ab15e4645ca4a2be8a88a98a2425e85e4a9182176c692b41c244b1040ac2528bd43c7594f2761fc3196d17626224860c9f2a45885196e17a628a9a2a13e4e45d9150fe23442a522ac57d1b0492bc2f4b929c21e9982716e64c6691b2464549589f28217a9288aabe21a598a0a0e4d841ca72369a826d3315e18cac92d27252c3d855c372c65584c49cb1649535139434435191394fc58d411631561825bac221e1f42492519a1145b0b71062feb194f0c6a988a9394841261c4b72422c44292d4a517)
(k 9 31 0xa782e8bd43c498a519a12521e2650b56433458a2624a9c85c96b14a5393111348408b21e3298a4c5191314a42e4c106909129460a1a06644c9892b0ca4a46690f45431483b02294918b1276879312421b4ad92b1061fc264ab14228c4b93f0c527c2c51f0b2a2e29c9c92727622e9e85718a2c4c11171164b4908931422ac4b90e0bd2e4628992321064ad172bc5645c8c525a604bc93d2e215c329212c21844ca2a1360fa53a5213225a4ac8109b4c44186924a2628f9390821c41c5710933045999a0a7272634c13022c450921434b704f98a3348692d17a13e12a8f8ab0c64fc418971821fc669291070cd47d0d12b45c3044f9362165996e17213e628bd1dc24e8b8a98b324e67ca7a564b45194914f55c4a51f2d64d420d3b2621dcaf5044fc1823ba9e2525789f16e0c155c204c5156bd8458af23eb584dd0729c1f5270b720e153204a717236889a360a7282aba1a29244c83af20b722cb189725e49c9f89f0924b48986d334635250ab141334a489308109b12e24d412ca1e4b883f2f40faa798220e29d1f07d434314b90aca0e9784094a17a58a8a1572ac4f93f45430427cbd28c27c27cbd484bb05ba0e4f49491524646c8984f93125a24c4b87745c92937086a7e4a4a28971460ee9b92322a24c938fe2265288b96226e4584e49aa2e5785b8bd0ee4fd2b25e20e878990611162bc978a713d43c95919252454869665e42ac2dcbea7e46cb792d12228c5393b25627e5990f1172bc4fcbb25e62841cb710644c4889713e5244988688b2cc928a114a24a5d92f182668608bd19a2648ba3e75824c3052b29653d0d07e4c4528579722c43d895a1616e538a310f2f44c4c503fafe67c6690d0d662c9790f23e8b9372361dd33))))
(br 140
(br 96
(br 76
(k 8 26 0x172878770d629eb289127249c3f87b0b714e718a91461664b92f13e21e12e1b43b89b4348b87b226578a897a172818358920af434cb01696638c2e44e4e322e2a42489120649d6b0b332c9ba3e1724bc8f8cb11338ca791721c1e41246b3120925b9d61272cc518af12e4e4a296f26e48c3d8eb1962dc2e9ce0c523e538319961ec758b50b70fe2244a87b0ee3143110f0fe1dc8193619671862a5e2a42dca30b727c1f4bd20438c38d2f0f6204b783f99616ea78899ce40c1ecaf18b21a4b83fa1627c09ea796610a39c658931725bc979031acab)
(k 9 28 0x2cc224c526216a16a28ca72722ec938871565c840cb512443c9495e26a89827cb91312ac5aa2e10a14e12cb983122e0d4658770e2172598550b24988a1031b647c29cb717e4c42d8bb1ce5c9330fc10a9888f96a7585a92916613c0f82d2a618c5b86b0471121245b97219c3f85592220c9b85790e3e84f8a722e4b8950931b62cc989171174cc5d9392267185a89716e2a431a47d4125e43cd299928a2d47d0b527c4cd5105a9722441510349c898870bf0eb27c938bb1561fc5496f67427c4cc9326c25644c338a91761dcbf18b39c2d44f21e3142dd1f19636c3f8ce8a921d4f0b91564284388fa1e52c2dd2b0934bc4ad9d09b40c40cb19952ac93841cab4dc6748f9ce19621e7390342c2a447d0324e9994e1564bc988871593141d444cbb5846d85399612686858cab64c7186d8e347c2fc5d51f1365b86749eab226c878e32526148691f6941145b90a28a584a09592524f57d45c811025b9492061ec8f8a312e22418a5b8fa0fa26ca90ea1042fc550a72442664a47597e4f887a6e2820b4b32262062484d8b716627c489b6252252499ce0db12a2144ba1a27c598512b21d45395e0b7204818891222549b8cb1b625c51965282524548af1664386d89323e5a8838bf18a0fc2789f0811525149394912e1249b20632c4186289f09a4c449875aa264c771131b427c751591023ac9789f07e4482d95e14e0ee3e90e0fa3589393707d42d3304b95e4cc278a615e3ac3e96a29e1f44d8a925e5984b9311021d42cc3e8321544d9225583b88b97e4bc24c7f2722728f85b8a7156578224af27228c8b8810f443c970b3156504870b549c24d1338c5d1172161028f93711744cb783f07d2a24f50f11f53c1f44095114e9783891f2b25783ea8227c42c898392ccbd))
(br 84
(k 9 27 0x265611252fa43c4b4ab27c3b8bd0c536c92827cbf16e2e8cb126b08309221ce3c8739322a642975204585b10408678cb5cc418bf25652c1993308142cc550420452c62887a665256126a6c41293962c0612ac3f16438821cb926e8f849436d3312247cc515367c47ceb076122328b721e44c3ac3150f12a21e3284729233c6d93928244d3715e1c4529655c43140c25587e5982fc8123e594a4971166196b9a5217e53c8f8bb92950487887a666645c9a51764bcb69652924e467a1a1220db0bd4dd611262142dd4b09114a658999351c432c9923e4089a8cb1842049baea5b412565086a964dcd499534a5f49a96d10a26eba965362ad85b8c997e4bcab1610912ad49025932184408bd17612465052ab2524b90c52f24ac388b92665c45e903494434678bf17a28c328389729c88f9571960943b88712633c5e8c50771962f56109f52c52d2508524a33cb79796044a49918d40c3153911f10d33c558b91842fd755046b09c9564dc6a44d2462e43088b9b622e6592922613e8789990f15e52c6596e16e4988b94f1262cc5c8bb0fe1f4a98a31b65289b88b21e67a620cf132296948ca2fc408a514b2ac494bd10f2e497)
(k 9 29 0x488811c647c2f48915e2a2b29790ea1841952921a2ac204302a2927122544b190f2964dca792f06533cb50a54342dce310a2ac4bc770ab1c61844a88925247c7f14e0a525caf04889723e1c45296a434a78850ee29c578328526245b9660fe47cbd1366580c29a95913e3585d1ce48c5b8214489370c232c3f8b5246b9a821532dc5149b9ce3ac2587d1c60c45a913204204538920410c23599e0b738cbd0408612de584259364d45b94f25e0523e95615609f194718bd19e358a20a25198a156544719261c44b86d1172945a85388119c24429c812ac10a41c4b939434918a64f8f2528a70ce1dc505390922ac9491710a3e9490850e225ca48b51a453c8b8a728241cbd098a2e899252fc9788f89b94e1264f88f96a20c488ab1366d8126988ea5f49190d13e18438cdb2bc504214c592926e52440d571765bc9c8b28e25f89724e514be829d0325244c4b8bb282a89250c2738579320bf45c3c94524636c938612c22644f8af11641c2f4972dc4f45e835a3e4c4c996f16e5ec27c5e93622c578e70c236d0f07d14547c8707d42c49413e818d643489845a1e1221489792e4a45a8612625984083393e28c878290911ac204990852dc2ec2448139c204a8a5e4e42f43ba820ee1249ca622a21664c94947c244308b72bc4e469314b9)))
(br 96
(br 160
(k 8 34 0xb08a495f40c4557520e5b4be92128a23e9c840aa25642a4348b93149b92904989e2ad0b1f42a47f42c5990312e46cb1ac25c4b6b1a764a29510bf2e42041508a0e42a48d1621644a53912a172629991220298b22e8813222e4b690a1022e58907d2e21fc4889731234855a928685f93712249cac90b27c41c54ce32c223e599452564dc739030b313e53d0b09f18c42c9ea5223e5648a87d15228c719292c240c810b99572dc9b88596627c4fd491511dc334e31512bc544970972c50d0b32f44351b2644fcc68584b74346292728a166ba85caa212640c1a50d20ec482fd3d39c4dc3152b564264bd10d46cb510d0b72fca29ab13132cd09752fa4d44c55b10d3144c5992b22e63152b131252738949c61ce5a84cc938e316a5d43719639c4b89535e9e8ab93f1ce38c9e89f26446d390b72522a42dd5f17e65c9a97547c5e84d95940d17)
(br 144
(k 8 24 0x20e435871874a4c4935224b689f1621e46926e12649c4fcdb13724eb788d24642d49055a92428bb1494545245252716e5349a91326e2c82bd296c4434b327a02ba164b95727626e86873a26292af89b93d214214eb17645414ea493e2525ccad93d4fc15c5995eb582246924e21e858b72e44ba264d4498af246544ab94d25e4fc44d2b30a5244bc9ba0e26e428bb162455591371561fc2e48792e16e428bb2264548688d28441c9b90d4e44e494a660c3aa24ec9a94e5c461caf27a2c4d89951d6234349133262ec9ca621c64d42ea9ca6256454d8715943c4f49cafa2724f54d28a4a517)
(br 156
(k 8 21 0x4bc4f49f873a26226aba9e52467d6b19627cb095355c8191b16e19629ca98fe61c990752ae8f88aa522ae9b82a83f93f2a628cab41c23644cb893526e48c53c9fa0ecf92713671853d1323e4dc1d83f20e4c48185c94e26e7191b14c24e5acc49c6a29325ac899a330e28c5c91b2621544d869008a9e29c449a12521a4268fa1325885ba9618aa283ea6e36d0d053d31434ad8e728a4a47193d13247c66c6b26e0fc8d9354cc4ccbe93f16f44c434afa6e2d68d93d20e758558228bf2a62e6149130fa18a989652c24d55709b26411cb089b3ac4f4cb11f21a948b0a8a0db2e43f14f46c998a98c538d17)
(k 9 29 0x14e21e40a9e1026289b2465c8538ba1560a9a2a3ea9e2dc5908146cb883f9031a42ac29e8790240c9d93f2a4468b10b084d9c654c3891b19aa7b52534172ccb2a20613ea5871ac22ac8da6616523e6354d15b32e6a4daaf6172879a714d5d455c8aac22c29a8ab8c5ab29e85baa63329985ba7e21e2c45b9c68b8b6a6e16e4cc8b879189584109990d25b4468348b7594b88b69624dc6da1a14f62c5c846a365349b8db1c60d28697116265491a922ea564b0a2615e434b189713e29e07d45d310db61c5f86b2a44ad6b10f54c4c486a7612f5ed6f17b2ae8f840a3621e0a75c5572de262869151c64ac7389eafa14f276c6ac221eac9530e3534b7044a9e132a492f2fa204a68a491726c8d0abaca2ccca9852a6564be9492565aca688ba7a0fa8f8eb4fc09315e5b8971f44f8292e222e228c3b2a0fa389491492342dc991c616eb594d10f4f54b0a6a1a5a852d0d2ae59435e2fd3143d3313b262898bd91f51426287853a7652c2cc8d22a1c40fa879c62ca4d88f9ce276be8be91f2a65bcac9714fc7049f8eb3161323f93129647ca48e72ca5652b14b26243c4f8e714e998b7a8a5344c59517d4bc1fcb51452764c5135453b2ca564b19531320faa596b16a5345983f36a65cc599f2fe3269991b12b5249e86b12e16a2a2999632e25aca591713225d3f21e27d0b24e166434a68b514d2042cd5910d44c42cc68fa27ecb96121e47c988db4dd29))))
(br 144
(k 7 24 0xa341c9593d15e44c659390bd2ec44c4f4bb13d32d170b219698844cbb5e44e45391a1725a85b9151310b74e5172fc4dd2904e4a12f432cbb2f228c41c4f88b24643cdb0b22d426cbf22442c1e4bd22a598858bb5042628ba660bb2725344b87d16e5c87b0a2174348710fe184468ac9962d50d09ea725e4950b533c4344e42e50d22cad90f22a44c284b514e14e5f9172624ccb1)
(br 92
(k 9 33 0x8f8a8a1a0bf544b08b113e5593711f44c47c2caf629c5788f8b738c1d4b322e1161845a8a514e28c429451363c8a890b2ec1366690f36c1c44090b2a4256c5a2a22e3344b827e8689f26c4b97e1528a88b0c538c518630e20f222e4085310649426ca715252c43c8b12b39c4f851a3e1461a4971425b8629592bc204628a216e5646296223e284489490ee2a44b8af1ce27cb30ac9332961f48b97e47c3888b16610a2c4c540c26ca0851ab24dc16cc52ec14c669030e21a455ca897618c194a91462bc284b736c664878c52364dc959572ea4cd230612dc5385b1421dc9791f13e25c5449121e38cbd8672041848b8e20c25d85b91628c40c5b8fa0f23496d0a20e25885d8e328222c59a9a1366d81c4cd2a49305d8359522c24d85b94e5d4bf12e1844594a125564544e716628c9188b44d3117a1512be30a86aae1512dc6b0db28c21454a0607e8381f8a95b454d1311f1664dc7385396e48c7190716b28c8998a16e504a886d93119a2de1f8e20a5890a10ea2243883493e2940dc930a91441a42909f16c368b12ec2fc518e316622c6d8bb19d2f46309fae65049294916638c9b90715144c4cd230af28c9b1332068d8c89415153905d9411ce2dd4519a272c48851521aca49511422044b8af31a5ec5a89121645527)
(k 9 36 0x4c42348699a454262468fa44c3d82e8e209e8d85b90a116338878eb25c5e48714616e4f86593621a2829893725626c9999e09725e6589310e3343c93926e4b45592758413622d3123e53c1e4cd24e46c559372566d825ccb0ab2dc4c4cd24e42cc094a21e27e4194f0e221c43d1f26e26c26c7f14627c8a913204454bd91324e47cbb09725a08b2cc939513345451f11b43c718c2594cc89313e28c578ab2a615286892a5256431495916252a896d032a4a5b853c49a1a2b292a72166899154c424a5991f6c449447c9282912e8694526e2628d892a06454495130b742c3b9510c54e4838629c65b59d0b709c99a928cf2164548397608b2cd6b15309b99e11f494cd4346295922a4e48390b50415215e9c8911c686aea58865853c2493f2066691525a5d43899900bccb32eb986526a57cb695b3526646286292d62ca92364f4b095312a2269ca6216e7191f1592844c4450fa1612dc6b06d98a57c548ee136314659768b82dc5786d26a988a312e214499610fa27c718ab1022625d8871422944a89129c2bc29c499231021a5310f22b26749191314a24c969992ca5b4ba95122a48862a821c4315171172ec5b85e4b196e5bcc796b2565845852d2b65d42dd6514f2944a5591314cc15919a3ac8692b2dd29694a98baabe14a2c53926e326489491253149196d2a49a97e07d32c43d890ca28c4f8a710e45c5791f2924dc9e8e313646c3125859709745c518af1265f8bb22609b0fa5491f176bd8c496615ea89270cf1368596a21e161272564cb125604b70ca53c978b513619c968870b729c428539ce13732c4087129e44d7113e1962b25999e2928f83095e49c33c8d8a72c426d512642c46588d0cb204b8865a3e334c886d842d0d334998a75441025497e21a4c9270b2448bd)))))))
(br 115
(br 108
(k 9 37 0x12f12f4345592918e43c999171d647c9b92b2162465984f2e61ec318830924ec9999105d40c9926a3145c881a5e1664f87f10218a08a2644585310e4a4419021eca393519e55848cb331c1666796a47c21a959392761ec8f8632664dc948b52be4d4a715e17242d0f10f12b434eb0b319e434638af23e5185590d4c4206166338710fa5c8eb2f26046290f15e8c84c898a068ba4a05448527622ca2a064c4a387b2462d49a91915e4dc59a4a45cbf04ac4f53c4f95f27a5ccb1852a1e24e43c9b0fe29e978af10b21a7593b04f21e27c9787b2b699891a3e17a5385997e28c9c96e1465bc3c93717131c818971451ec548a896a166628b88294c7264850992a214441099246294958b521ac8892972322166a29222a249519191172948508911845141fd5126a47c81139122314468932e25f89988b1222045a93718ed080d255a4a98852a428983f94b2d61ec9991f27e45c2aceb05589e20caf1132345f8b710b46442c9f0eb29c31c85a1e10f4942cd1348c42c8985990b43c3f89f14e22e5f8858564983b89296643c4093b14e58c9708d1322f45988990e5143e9291724dcaf859a324fc8f84ca465045b8a713e9c82bc92a569385c8ab4bc0fa2643f91f2524dc758b91022445aa265183b8871320c52ac9717a2344ac930b94e4898598ab27c62cbf0f60bf27ca30931f42cd4d40cc1098956294498b910f29c6787116a2265182d52114e5244897a21e2acc10994ac4352f24e2624bc67a0616a949410a6a6256d171311472ac608b924611a498b519e2425e88117950457d2903d9568b97e10243c5196e1562dc909292ce43443c7f42d1b)
(br 96
(br 148
(k 8 27 0x594b3abe4fd332422cea297106b534b99491b14f4bf9a313343c55c8996a2269885ab2a0fa2ac44c558eb2561ec99966224166878d64fc2cc9f1132bc43d3126e28d25057a262a46d8b717643c5191913e49ca6b0e0fa4c4bf0b30f61ac5194b24a1529998b27a5cc9b93b15e3ac204cb2622fca70929962fc9392b46c12b53d571466545791326e8a89d83ea268f84b98924e4ec3594d2e646c5f93123e4ad4112b19697892a7233a57c59ca79312828c9392964949e83e8930ab59d131592267588c83e9522d44c4cd32c296a6a3e1066d92745c29ea88cb0fa49c988a91514945b9490b929a8592b12b24e8d8928db47c2bd3d11b4bcfb)
(br 140
(k 8 31 0x31c4ca6251c8b83ea9e11426266ab62a2c983e90e558b71462f464c8109326a5984ccab2a44b8bb14e26a3ac3f8cb2a251cd38b197625ca48abafe9589ca4e1d69f91f28236c2cd23051849b0657c438438a769c19c5fa2e1ed570756644ccaf17a8184e5175bc4c44c9394dc3961569989fb4e4dca08bd28a26eb78898cb45c2e47d07d57c59cc589f1023f84298eaba1628a2e50f0851722fa2acb793213ed08a48991242648917a099694d896f2eaac8c58761172ad450c898a6385d448aa24f44f4a292b62c388591d613e2a88b927256438628fa4fc55d3512b5048114f4dd2513315629d2f)
(k 9 25 0x53c5996f18e5ad0b2fe2b25783fae60fb4f5171174ac18e95a7e08120ca486b27e28c7da4a09e3b89f12b2fc24e929351522045f8929f6535030bf0a33ed1b0a922a8f8638234c7454269650fb09231c87a925d443c899332eaaf8a4a4a22a1c8a488b9564bd6f1591e4504af88d46c1569a85598a5bc811594dc4bc21eb9a3655c27cc529e0a65788da5605d2344f8eb14e1a48d97e5485991b11b204638b50ea9e88789791b454b709116a0a4928b31d62844688154444c5392f0a945c7d8a8a0618e318a8ada13e62862a4a4dc3151b10f2dc1d5492e53111222655c5f42ad4d2145392f1962ae9b8b6a361b62150f0b54f444d2b1590b54ac7d92e26a27a4ac7d92e214a09312a25145bb120cb43d4908b9f65d84394f0970fa958d2a7a12ea485c8872ec7591b42c0972e50b49c53c7d97d0a632ca09990fb2922b2a78cb33251ca098e5ac5bca7131204505370f28aa4215e2e44189304c9468d93f1b61f68b89b97e132a288a96e02b9322fc999974dcc495f24e5149a8b72a22144194124a24cb303b29c26444c6927c4cc4988d10e28d030c52b28991b266524a08ba226a38a3b4213d44c53ad611a5184dc9910621c348a7282b682248d24c096629722da6d88994725e4fca4aa207d44c5ea6a18a3ed271152dc58c0fa7d8ba19c4dc77282112a689b99a21c5c95204544c9a89aa3626a8b92519624a438d0a6e2f46d94217227cb304529a27a438bf15e16c5191b40cab06b0a3494c48fb0c553caf8c4a2e20c598afa620fe8d86847d28227c6297e0a624c4c8b328257c8b9d626a3ec53c871463b87d97217eb28264c54f4454b731d39)))
(k 9 34 0x2f22826349694f2ca6598506587f13e33d5728265d31098ac62cc51a925642aea08bc8fa564b710f13e2cca388911a33c5ba9a14d4c45399a1021f45051b26445c7d93317a264b38b713f5959d009ac4a62ab8cd5c41c486a7217a4383353124e4cccb8eb27a2252f0b72bc166a08871741c9231221243289297a19a5385e8ab20451840a5218e578931524c86394a47c2650d05ea4a3c8bb17e0ca2a47112a07f0d6282598a72d68587121a4e48f8bf2dc494409122729882564ca1a2264fcab17e53c67838a722262051703faa225c5d93710e314b88548cf0fe25c9107e858a2a1e152132759514a42ac6291214a244c498e28e0ba204ab494244628b31565e9961172643ad0f4bd192420bc98e434a88612e24f48d90a2361a44d9762d48b81e48533c1e4c50ea2f446c9994f28e514ac89a99657c8b8b898a49c53cb70cf4353905e8c707d28c53cb74e44092b21a634ab9515d4176638b89562ae8d8a89023145792f0814ac1254921a2d48910d13946c712843345e89b1022442464d8628912cc6689714151c5448129229c97855a529286690625e498a092918a6d826489aa25089c8a5136c882cd251061ac6d9a125e244c7099136644509291c4544bb1510ea9882ac812fc9081fd3127a52c6295b27651c4845f9252766dca58cd2dea0863216242948909760fe3882fd312a42650f1b65149385f89913631c2fc932465bc978a71b649ca284c9429c94946c40c0bd1f47f0e256c3196f1365f89916a29c9183596625c5d93b0ab17a284a69522066d91f1f617a9784c98e2328784a52542ca312b17a4849e923053cb1923544b78a955c938974646395f1b628c4f8af0a726c97890a1e21a4ad3111947c4a4a78cd3ec1fc97a362b22f43ecc728446c46cc54e42acbf2dcb9)))
(br 109
(br 96
(br 125
(k 9 25 0x911644284d9511271d4629722f45b8388c528427c50a720d25885e8752623e84085242c2f49c8b10970fe409521222fe3f89790727225d4f0ce31c9b83f9ae2a226c54a1e1424e4b08c71dc631390b954454a3e1361fc491391a52728690728a1445e85ba42172c685c8ea3142e453c9b1268b85ea162422dc3156d21687895846ada3148592745408a9ca3e083204a91e42e46a481a6235c4b8488b95345643f0499725784085b972a085c840c535849f04d0a42e629a98972cc82c8b949426c5089232c55c8793d2964ec4f94f28a32ccc9891264846913321e5483a8a947c5043fa0e2422e48b90d4bc2e453d59131534b8840aa241c9291f085970971462ac578cb8a78c64d83ca722b24ec9e8b91514e43884b8c631c85b5a0ea6285595244a9e43c498670fe2c41c4af29210a3c8578d215e5a8999ae4ec8f8750930fe6245597b21618c348c724a19c22e5789f2e62ac4086912e4d91210a1a48308f90242c42c7516e49cb916112e0af2dc4b89e15e9387f0932ac8f8fa21e24d2f16313e2bc4b8b71662ac939520971f4cb09b0fa5182dd8914635c5889da4e9c88585ea6e2dc9587f22e0fe9393b45529)
(br 90
(k 8 27 0x54485a52464978ab1424fcb58811222243a91927e18c119c61c6a988c89b42c4f92f1294ec46cd713b2169589094910b4a5370e32ac1a458a1a4b84fc438e325ccc93b41c41c4d87d166284b09570561b81d52910241c9f8ab2e42164d91f16e2f49b84f96648c508f225222e32d1911947c1f89f0a12dc4a4be94d2ea27cc4959172a096d26a17a8582890b5245053f14154432c9b8d714259c5252523e4349e9711254c4166c69511964946b90d18a4ec9e83ca62284288b75842245b96553454c2dc4f246ab824d615150f04ba528d84989b196504419991651e4505612464ec5054941d4b04f1621ec408a783e9591fc971235bc5b83f95645c2443f25e2324a890a760ee4f8349421c641c918b9142525651172bc8fa4e29e2329f96b23e28c32c718c61e46b89f1492322e44387d27e47d410c54bd03)
(k 9 28 0x32a60c9da1a296a786b16632c668e327a564548a6a6e0fc10a5789f1462842e4949522444c4cd0a69725988ca8a38d0f10f4fc272b993747c46494a4e21e9182d99726e216a5935246ab88f8a58e32bc3c93f2468185b9272ac43d1b10709f5845850d1d65449884f94f564434af1034fc8d83aa1e0ea2f444a322325244dd4f0bd43c50a1610a2bc6593b23e4645e89d90638c518878ea2ad290ab049234276989024643684b8ea1645347117a09a428408d75442acb08810ea9487190d2cc0ee4f99b09f5643183b8f218a4d972107564a89422286b9291622ec3b8b90b127c6288c9120a6a88948532ac544a115125c294948a88185c8ab38c2c8bd176136958cb12e08a9788912a196548489621961f84d8cb2bc15e4d8a91622ec5bace0a91143d85b0c62343887710625c638bd1122545b8b115e3f83144503486e2bd312c21311147521e2f444942296126578a947d171890ab1074548f8c51c64354128a18a455591035942f53315949410654a2e1522ac8f90209e634348a2292a88348ea2822dc499720a91a4791120b726c148712c25449b92b26224a8588117215e448579760fe2ac5b94134a45c5e92b12e54849a3e16e978c4a362162a4a307f23e93895937455290af21a2ca8b907123504d29450af20e5e8b0aea246b988ba5e25e9f8579650ab2f53308517667c288550d62a44ba4a15243c5190215e4cc4da0622e21d1f46421e9792526e31c1a4c52d646c13d0b15941cd090d0838e35048fa2a514a88892347d09f16d0ea2b2628a0aa215153d291412528583f972282938659412bc0fe42a6626e978fa4e45893d0c52fa5651711745521)))
(br 72
(k 7 28 0x1962cc9ba321965e96716141c204c5276334a92a615c7190d0ac90a5c94510754415e21c5c94914627c5e8cf5854103fa321a822ccb2d61dc4f91f19a514519152762bc1a95117a4bc58aea62418a5c8791c44647b11931c2c55729a28433d1b)
(br 92
(k 9 25 0x4642ec8f8ac98ad2851312544a0a722942ad2f28c0d29c92b2c24dcbd8c5142438a891f29213e47cc52f665c9fa762c22325186128a55c588a12925e89c8855345651713923245d2908c90a6446689f16228498a1e25e3151510f48429ad29971262949486b92b26e4a4a08b1242434a346c1311d45d91b15228e5e989131294a314f43c4e51713907e8c85e9361a49fada2321a48f8bd26626c5292949c434292428a118e1dc8d8bb0a21a4589034944f96f27e8584bcab139314314a909098a538b519a18a27e27d2115229c8f976055a42628a726c1fc0fd5762422c338932822a455a3607f2144d8832765ec4f98931c18a3f8bd2464ac969372765bca48810b54bc8791f28c19c47d8325a52427cab10a10e6249b12610a538c705db0631ca514111f19cbd15124a29da7040aa24e49692528d1941c0fa4293924243ca894a0d28c86d13f19414a428f214cbd03f8a62943190f22c188308870e3204a086311648c9b09b20c47c629252321d42f56125e1025493928c4848b95e1c63148f8811662a43583f15e07a4d8528b614a348831c426643c8f8690fe628b31362943187d1062a4a11174c44f8838a31332964343595727e4d8429424bc484af24a47c2ae508bd14a26c459612829c84089494a8c855cfb21a988719392324f89c917454c70531460c49f92522e1a45096215e21c29c5b10a514978ab1292042151f15246445c69334b7)
(k 9 29 0xcb117204558b32465bc58c4991f41c75892946146584678cd15e47c6b83f9968183885e9026c4a495943c22e40a5e1d628c5b8711074dc969332e2a986585b88783e96a659024dc5993317121651885a5624a7d840a3229a1c52d12512522559092524232658d710f20c5990b10b28c2f6878d724e42cfb29215e9d89f0a34b458c388974bc4f48b90b24c42c65d0f46d610658e21fc4f8a71331f61f5250cb14e5b8831661441c4bb2143ec8b93745453c45ccb1ae49cb993b26e4cc9f89f10b4ac8c8af23e4b48a83f9f6a0a5219635d1b33cab1d647c578830f21945388113e2dc25cb30a335c22c3299a23ecb82dd61465291372ec62855a0698828d0320e55c8f8eb16629c9b91b1f6455391425487511a5442bc156ac8872246b8ac99e4cc2145d9022cc638b505910a5b81f6528f25d4350391848b8154810f24bc168a308a628204a54f415621c578bb19e2242286122e4f4a890a46c7508509231c678b518aa488589b90ab88518cb16e5e86296d24e2ec8d8d715e32c528a7b125e53910b1394f422c5da0e2d44b8d217a46c4698d18a5449b8811c5210bb09a92135c4a5332162425388b28c28ca507194a5b84a4b726c1c4a08a314e3ec5ba0e2622dc3b88920e24c8f8eb5d44fc4d9751492847d92f0d219c6b91f2f44c42523f89f16e4da4a16e1362dccf2bc29c4f89b25e40cac8af0f62343b89314252441d1b1294e4ba889334b1))))
(br 103
(br 116
(br 139
(k 8 21 0x691066292f12e2fc4cc4da362428588d97a226318898831b24d4b10c70fe1e4b711312169cc99332c231ca783e8832dc1f90d25e5790b4cc6350d0c221a6c84196e13f4cca9057a664848793609b2bd2913319c5f8899212524b88986517e254878c615226c9317a1b417e54a3615e26c4bb06658578499964a47789b0c63342b8c722c2369594b1424ec8990f25a42c8c885ade5f45f48c95e10b32c5f83f21e63d6111b15c6285598e4884ecab25e56c9890d0f631cb6858a365ec8c93328e53c9391312b2bd53)
(br 153
(k 7 21 0x914dc928559426444dd4f2562968c8710b331c988c9a36262948b102b0a958d410929969d92127219a27e4c8a29392945b4a11b22725885ba164850d11918e2bcb09294e49694d31646ca29292c21c9350cb294488418d926451cc51291c4264264712cc2848d9292f42b25494b2c49089c9472324d4628584cd152464991311a4244b124230a261964a44dcd917e63d27)
(br 146
(k 8 28 0x30a598bf1492a5232b24fc52ccb11b51ca7891a5e3bc558bb2764e49a8ac853234a131a3642c4bd0d257c3bd450a25342c5310d91746685898a1c4488639311845149944c46d2718f1454352b26e0448bd44cb12764acc487d072335291131b25c5190b1504146868b32c648cb70d71571222843ea8a3145e94f1962969a83921e49c9d81ac6cab29b852c55d411764d5231ae5fc6593b26e2249e94f46c5bc4c95728c122a493b1b232c5d0ab17a3651914128a8682ea5217a2cc468a91460b4878a08ae32c5092721a5b8a293b44d0b)
(k 9 35 0x4dc6525a24c3c87d0b344c9d86d20e2922361ec3f9521b4b10b125c938a515e3345b85191331c18e21458b025085992723624c6151332c246488a94542464b5812761ac3d89711620cbe93519a24c24cc71961e4578c21522548595916e314528598f21f41882e89b2448a93d0da18e8788d8ab5dc46d4724e24e4b45b93d1956113f18152444d2d19746d9112325a19685a3219a2cc85a520722944c9422a4578a312e2fc5b8a518ab089ca6e16e328548d912d684ab0890992845b882176a483089918a8a8898a3a92348b086208d31c4cab222694889a320c72bc264ab0d2294910ab122288499160a944cb105ea2622658ae2296454a293f27a4dc2992711346c979572e65249c91916e6845d96613b4d4364c89221565085594a17a514490ab2dc2ac9d9622c28d858a521228ca1618a1612ac9c86d2844e45707d56418919145194288498899322949111622a42c5d92f2720ed7125265a9e0b888b126454a39a127aa794d4a4488491420fa9c8e22169081dc6c4991ae588d912633424ca10e2272264b706151c4e4588a32261143894a139284a49593622a46c8bf382144948fa292ca88db22604295211968685d91b4c417a246b38b109b22c318518f62bc176588af1563085f51b58c364b712352c294831494350712328a35c9589198a1dc4193d2f64846c93f4ec48c5da321ae162092308a497659c8c93d1329182f47d1b29b85e94a17a2b95919a146604a28cd31448c5596e43428c14a8396d2924f4a796154c3b8d707260c259372369da160bb17a8d8ab27a464669260a513236415c558c51a4368a312a24612c0f89513242827c652f486a161165b89319a4b45796618a2163649909928c3088b10d2dca3852a761668c893296658a28858b32dcab93d262524b095f27612c3bd3725a4e4a592715746c4ac8d9460a542d1928e5cc49a520b715683887106254598cd32e2ec9f92931d41))))
(br 108
(br 141
(k 8 24 0x2cc910b12842fd0f16e28e6b9664f49b90716e2fc548450e21a4469a15e4284b510311a24449a6232e24c98a9e04996a9894a262294589472be2d448a262e2948b68ef2629986b8cb17a2cc9b96d16a61ca793316e29438a1616a2c44e45496e5244c84dae21e4c0a1a13944c5e94d10e2c45b90b20e43cc0a420772564f4214b7a465986bb5e0ee46991049503184a79375e4a383292631c53cb707741c35c4396216e2cc9992310735c9b10b14a51cbf93729e1ec4992b17a31c8389b24424a2c8a79375e4164d72ee4aca485184a206c88fa1362ccbf0a51774d531252a08284ab0a11334c4cb21643517)
(k 9 37 0x42c5984acb32e649cb19131514e4a9829a66226a2886a061290fa9288b21e33ab20ef14649d2528222c9d8f61c40caac8bd2822848505d09655c9d92b15e42ca098e0f618e4a43293b2424b49992b28c4594116a4648784b2aea3831cb317e54c818af4d42849313f0fe2e89715e2349692b44c2a8692a652c9381526e504259570af4344d848a762821324890a24a4589312506b942504994cc2147b1471125a8ac93542c8c95621a0ba85839342654a795327643cc789328224a99a9a0c744ca5027a2615614669cb315228a818d703395626c850a32bc5f8b397a9285596a02ca8257d254dc40d331034644c4712a643d2302ac6521a4c88917a1ec35cb506543c6398726e4652f09915e1f51713307908b30e9488d2f225c5095329a0a1494c721a85859a1e21a988869264ec31c999464f42a4938970f24c519141142558359410b30fa778b114229ebc93d2625292f04ad4d2ad171172bc9c88797e5b82dca30518b726c438bf15e1e4588a0a8a9189ba9e18e1329b92144c162928c6226418d70b743444ca08f61465a8898a124c0fa86a06838494495355044589b112234529710e24842a53908d2842843b29a4bca389314141c4e449092a525b82ba622624a50f049464294459831522844991345c25d030509591d4c898109614699895a62214499172521a42888d2325c42e84caf235c2343d8991ae5492143408b2a4b324421a4dc819524d4499452fc40c40ca908a4c424c579422b2a09350911428b8988a135c264b50a922e1144189b3121d49ca320c2264a08b50d21549089b1428585096e09b28453c8ba622429595128242c28e89a6e27224c418b5464264a88a14bca52accb))
(k 9 30 0x2fc3c8510ca1668794927a2d561052a3622a5b8bf29251d4122e0528e245449ac245c9992d2b24f49ca2611b2cc658195611f415cd707d282564288921688789b85789344d6122a1dea08b0afa234ac89c94a1d842d5710b4cca98af12644c1ecb510b0c41ec510cb214104a317e0f6449560cb176a398710a294ab94f2fa266a094d2b25944b94934a276c085b899ac28592b43416e8b92521e0bf494b295944c498518c49362fc9f9570bf2344592b27a504a7889a2e658c492b22e8a83e90d22e97a6207107f254cb0cb22c4f89710e2243e830ae20e2224b510b54c16ea097921a8390f10d2825185650d4bc0c22c2388ba1a489a52196928389672f41366589321a1745b9310fa3144a88909328c308ca1561572ac5150315e0d29493316e2525ea4a0c448c7112643425c5a88b2ae43c22ca922e166a09270d71c418455a062c24a50d32c3bd53055865282b092321a9b85585595225c5b92d28c54c48c545812c215ea995632c2948306ba8a498a31790c5545030a90c435c71137435070710ab5452f13721a26e8994516e21c2bd0307d2cc388cd17a9c9321072a4868838b7184289390923ca322822cc148c51de5245e92d31c9088684990d0695653317d2368b88696e41ca48b52844342ec5b857a562269c87717a9288b14d2cc8a92310b25a4ecab92343c8184b52945c4a52f13125e5a82e90f27248c8191552440d751031161ec4489912328ea493b17e2f42a47710e8d90713929a26c3b8890a141c578a31574cc2dd1717a4b4a4a425881031ac4193209326492966164358a909a0d62e89b32c3688b10720c4482e92a1525295616697883aa6156518bf12531c3e93101a4cb11626c519031064c87b24a0541c98a126668bd46407f32cab0e251463876214a685714246c91)))
(br 94
(br 116
(br 131
(k 9 33 0x16e204a38bb077a822bc5f92631c5c83ac931412dc8c87f21e21c579461d64f92f0d92324d4589271ae176628610fe52d2312314b3ac8d88713e2848793f26c61c5043197652c918991ae2823f93f42c176126b1a164eca98d72b24bc57a9e2421022ec5c82c88d16e5494b0815349c8578930fe53c5d89b1849f849962a08c114205198aa08b914a2244d8d732648c3fa161263aca72ac182564558fa21cc88b12a60fc458a321e1fc77a2615344c1fc8995e4b45888122ca294b2be2849789f27e5587724e2269d85c87d3bc256459272964ecbf0931ac116758f604590a2a4ab48c27c5b96f1de28275a161de13e919760779569191326c184c6b0627e42c4993b29c1452ed4158c3ac9087110e43ca385393658c8990b1768d8c0842cb7176a08af17e43d190b39d62bc8793b24642c8d8579de29c3ac4d96e1ae58840a324c87785ba162ec9da9eb58a988b24e4ec3b9933061ecb183da460c52e49f12326c204a72923269b91b07d16e55827d6331cab8a58559265785794616e54d0f04dab22bc2dd212825244f8a71212ae5144b9562ec6391b3ac2e4a98c747cfb)
(br 133
(k 8 28 0x5244389991b52c4b94736245c3e84d952166a9a9e6042ac632be1ec54cbb13c4cd9330609e8985491324e524214b316e3f8538b71134fd6307d96e0fe598a717646c524eb24c1666b9411769185b94616e08c96e2ae6b966278eb2c61ec2dc9313f44c2ed5f146b78a99131293ac49859c652cc44c9188b2ac7d89b94645c2aca71292dc4844a4b296e1dc559724f8898a928215646c529291422dca28a292e2785487e152318c7ac214e2be49b0249c0932044f2ec284529660fa2a4a332c2424089f16b54c598b10cb46c758d78d71af2cc51a520bd9ae40861162484c48970d746ca496d1665385b5212525ca1e09f96e55d530a789b10e68cb724c54ceb14e176588a99572366b87db2628a918a2a262322ae5d94629a5150f0a092648c528b714e598c69195b45053513b28243c91891a7e58ca2a92282998a9849a364ec898b7ac61aec9859a66b082c49715229230889284ef)
(br 135
(k 7 28 0x2c6205292da224429f63bc9296f0cb11664cb789f2a66384989b3ac52d490fe0af4a5131531424eca30ef13e9b8c5081040a9665a3208530450a660eb204a49522e42046b8c746c44c7d8cb1524b48d945172284b68e20ca598448b9226918a492314a2e4639590bf2045112316e1c4a693d28a3084f83e91a26ca392309309753cb58a72dc4f51748435c758609664b4b2877ab222c518a917e314b1)
(k 9 33 0x1363bc24828459ac2304a49d61764b84852f32c24d290559de63877ace22c266508c726e272c98b0a4253d3528e4cc5288114246c658549391fc32ca78bb0fc57d3f1de5583ac999563d8658b0869102458a389e0fc8f8ef0c61ed8714f26451d811930af22d710ab1664f859c2787f132af89f4a4302b0899a7252c4594524246c2ec7789e2523bc9b91b30e13c5d8871326b890a7e2663d8a79961328f84993e9d89986055f514968bb296ca87784dd6d15b4d47791f5ac5d95f276a985494526e4d4c99330eb51c156759471023d93b13b32c8f9f60c727c7da46898558930ab4cc5992313e265190559570a2a8e60860a965c49993f18a264548af1661c4225350ab46c305390a228e308b90b5a72604a10ab1826c8b7862a8a4a41c8812362e47d96218a2969aa768993d0a152497a4a2a61769794e1262ac6587b12e4d4918a51234954116e02dc934a44d83f2c24ecadae64949587f09ca667593f13e47c0669997e1260d67595e1d653c95ade1262ce9496f17e25c939393bc304a09612422fc9c98e1960933bc93a561965f8428b147cb78970ab3ed9309492616c9095b24a1268cb061b73ac9593f13e56c6391923e2fc4cc7b54c3ec5f8c72425c8a08c1266b186586395e314af89710e18e1593f23e2c257c7f0ab1ec0fc9f16229e27c9c94718e948278c746427c5089709f24cef0579de23263aa6126564b944c5bc27ab9a6629ca79292be17e778659f64951b45c2a42ac32d472a63bc7d83e9764ec2ad3314a27c4d8b90711de2e4af1328984c9662264b8a717e2dca3))))
(br 108
(br 131
(k 8 28 0x20628ca492b27e3ac9e93b21621c57b022dc5643e9493044bd7529a928610bf1c438c638a51721c44086096eb584096a216588608928fa294458b90c22fcc0a7218224a9c858a926b851c9127642c9184f90b5ac308712722325b94f3141f46389b13e2d69192b11b1621c6578c229e8585ba4e18ec58970b52fc44cd71373ad2102dce31f449871b1657c9793b16240ca71492328f86389193e0ef28c2d4519c625c28c8b2dc27ceb12316e46cbf0e347c314518e321c2fc31d0b2d652c9f92b07d3ac930c613e8182055317231c8d92335c13213224c7d0b7314e30c64ac6b9372bd41)
(k 9 32 0x2728d8c116a1469d8519de65446d3322e898488f61469688da5648d5129622eb38a8ab6166a795724e4ccc282ad514f4638a889b0f62cc9a93317351c919271deac93b28a46c9ba4a1132a27787f2464c8608bf25a4ccb714f22e46c9a92d0f648c5392b2a249c4b8b74842148d9712424dc2cca31ae226608b70ef4e463abe256a085b8c112253c296c094729e4d45b989282615252e28c8c99572722e4494c72525043051917e29c2cce30e35ac38cb70ce9f824c4b96e3044c92511231d4d092a2614608e4c95b23226c9d95f24629c5f93d4e4494631671ec27259c90b3a1ec3094131c45cab09935c194b324e2669b94d18a2dcaf0e327c3ac90a5e13210a518a522e2a45889717e27c6b8a71665048c8b747ca4827e7187b0c730523099182a397f2ae4dc5c95327624c67426a9292926e5988d2762a462a5e22690899a2e1725b853cb318126c5f87109b2146bd291212dc57d130b12a51b43c27e958ef1654ccb6889099aaea787711935c3187785589b2dccb9630ef48c2dcb926a2443029193331c2cc879169285b8958ef12b2e5571121dcb68d724c504305572ca2c454d294dc5048cae2182136639631264dd4907924624aa48933ac35c948931251255242049909b4a4ef0e23042cd4f0ab24a5b87794f24a878499128d8608c744c21424a429193225c4388b12a22924c93516a7789292e4b4559461822dd2142c28215648cef2262c51b122204a98971c629c494bf0ab0e32e46b8710f6514a9aa21c6265590e34640b67191b1562c424c9297e204489461c63c85994b17146c38cab4bc47c6b843a5e57c4f89730503))
(br 140
(k 9 28 0x1961464092258ca48450f2b08a70c627c3e87110e24c2ac629762bc3146523e13d494d713d54c1023e96e0e2d083152326640c32d8d50410e6298b0e21566b91f6c41575844396e47c504d718a41c9b8c6b3a494490890958ef0fe859232c22243b91f226408d710f0c542c2a4b732c38c4108107d38ca29530d2294510658e3604d889f15e8b8658b31463145492216e38c5192d042922659b131c0ca6592e18e32c9b9532462ce518af23e2cc71a8249c25c51c8b90238d031410b510235c32871a82c082dd81584968a0b1a2ca1c84f8f229c4f4890891c4204a90928393215311351d513121a45b9170ea5943c95726e514d094118a31d390a91c6244578719464ac9b84898e48c5d9711662ad2f089b222ace8999102684a78a728a5b49499531a614a495921e10a8592f31245c929071070e34dc9983154535a52485a4a2164b55114724a94859a4e0e22a2595130f2314428b720e9c8a88b74ac2052f58440ca2862b1a31a4c93f1464ccab93912554494a825c8ce885849a1e0fa4398e10e62d6b2be07d52c9595721657c40a4618e3d92715225c13c899ae28c38c26c810f624cbb06b0a731c9f0e32468f82bd072660ec2491f24653caf8670f642c4b92513e35cab96140c26c818e31462448f8b532c43c7191f1469789284393f44ca78718fe5049990314e42c4f92f1965581f51315607d1fc9793f38c1763ea161c68189f0e347c65a2e12629c5192312e27e4d9512961c6998b397620eb795f25e0fc1f51f13e0318fa8395e43cb715f21628c8f8af25e27c1c87913225c5b90f2ccc1)
(br 144
(k 9 29 0xa33146ba269c916454938bb27e2fc4f88a9174bc5a84dd592be3ec9187913e43cc7043ca11248115e08b4e44e4a70f6204ca96b1f60bb5ac7d91329e162454a318e48c4915e5b45a94141c28d9905aa92a689716b272108448b103ea0e44c63a724544b82129a66485aea27228c6b8bb0ae1945794122e3ec3e8b514a2047116107d4e4c496e14e9488503ecafa361acb39472465d4b72b225a0a65b44f98a8393f11b5249b862a562c28a864cfb2461f664c8aa0e5b4a49374bc28e8d8b685393622c388a341c53d2f12f544e30459c648ca69472761ad271972da57c9b9232d64ec35a7229e998b738c9392f2b65645893f2c610c9d93314a284a287713e4e4b68af0fb31c4ba2e2ae16e8399d19d4a4b69490c746d0b08390a1c49d9292be42c7d91713e25c9ca2623628c8a9132a226c8b8e32fc21e5b99d2da5649f93710f4bca894915e1fc8a92727242c9e9132cc20e42c8513e4cc5389335cb910f2b212651cb089aab28991b2921129e8a48878acabe8394e4ac0faac8ac96a6a49e9154dc292af9376542ac8d8490d25ec9593d2da4dc8589b24e7d8525072ae31cda9472365ad230b68fa2145a98909a1c4635152a26d49e99126a24d4126627a4d4879412662b27da2e2e64545387d246504a493720e9c8999171f62723e96e12e1fc6384494e43c5a85da7a0d4358d71622dc518712041f6bd96327e5449789eaae6844f5712664e424d450859f6a48af9135ac2a24d887a16ce87d8eb22e5cc8d0fb2a2292a7ab22a23ec8a9c61f693846c8590f26c438978fa29cb70409f62d43e89f5044547da562be455374a4c1)
(br 148
(k 9 26 0x12d44c929a5292514c69652b249c5845949695742c8f9390ab38cb7051aa64fc9393b25625c5f9590822dc2dd4123e3eca4aa229e505151852c21e42994914e44c3ec2669c887156635610f2778d71c61f6b28309162fc3bc7d8b3292518a08b71fd1b0a79c60fb2564ecb1ac2236b987f2dca293d18e35c8f9492664952f0fb236a7852a2627c9788a94b4ac9b88d93922c44d3b5842c846c9935c46d490a79f6a0896a9a4941f47d94d0b21966ba161130fa3bca78499f6b092545c42c6154118914624d612922927d84992b26e28d150cb6344e47792d3325eca6a8eb38b386591b16a3ac9305728c28c410760fe2bc8b10b294236b09562ae4e49f91b22e9289e96e1967db0256428292819a7a11c32d1317e45446ca79f62c24552f12b24ace8928f22266b9022ca8f95208146c28cb917155c44851c7132c4dd2f2926450f147146166758ab12b35c939150b342c408bb0eb1ae38c93a3622e8f8bf2c424a43c9ead64547591b25e2ac718fb26e45c27d1309995317644c9fa162268b8e30a90fe25d2f14607f26cab0e209e35c3592f21c810cb2ce35c718ab11b4554906307d1121525d8cb44c4ccc71155eca481c55154c32c5d89f28c43ce30d749d47089a2e43d1f15925e42cb311f1d626c4f4d71761367d89f10b1f63aca707d1333ac15cbb07647c5395e0811fc8f8af4ac3ec3c82ba265988595f1ae6383e8b31f64ad1b1510fe234e324c53c7d91b12e4943ec7d0c61ec998a32560fa9787f13e09b4f45198b2a214e92a1e0fe3ec4f93f2564bc8796622e38c9e94121c1368b95e24a3581f52b45438d1f2dcc1)
(k 9 25 0x38c10e5588f9162a4af94626ca593b13b1c699825a4a0aca0e5d4a69652a24f48f94b38cb710704d9462ac899de2667190348c0a3265150a1684c38a90d2166a0925116146838504b72ac289132668d8558931166b85b8e35142dc71a2e123126518b30f222c8d8558fe35c8b862a8a5889996b24a5048b90712540c918b155c644b696527a144a29491524dc4d91b11f41c504929372a2b08d71632ac5451314e2c4bf05096e2244287f11f21c4d93728e27c4548da4617e8b9330c544cc708593247c819630633ec9997522e0d25d9bd0fa31a524b38e3166269d907193326ec6ab216648c6588b9c623e818d70fa4cca9883a6e31c1fc5b87d1492cd1b6649f9450fb1071f45251f1962cc3ecab0ab2a43888112335c3eca9a2e46d15028ce31622149389111a31c9bab232c408565671fc3ec4923e27c6b9610e23a8a288996528e9a883ae632eb08a0a465249e8a0936226548276d09234d5250ab2c62cc91a4e0c72656d12522aaf85895f28a05493a6e1c6998579332ae8182dc7f16557c45d2f26a2d6918b6a8222699a368394b26a57c9d96b24a59c9f95718e27c998eb26e27a8b8af16635c8191f29d3914126629c4d91f2c21244c8892061d647c9f99f11f5044e5150f6226918b725e7184ca5624a7d89ea9242ca2aa26090f))))))
(br 133
(br 85
(br 119
(k 7 30 0xc71572e4a885d16e49495a82224488b50932922dc991465c4d299314224a948628b7484282598949232dc3f8912e428c5b9492a4132ab94d18eac886a7e29aa889736435c92ac22c42c4629760b7365190eb11a204448771760ee3e89514e2644d89314a2c42e48d89914e494d714118a5b86c8a91324ac5296327e2dc970bb0fa214a10a91d62ed150d928c3f8913a45244c92134661c7d91722646495a5a18e3ac8995323283903)
(br 79
(k 6 20 0xad9364dc5492908544c908b119a0c6538fb0ee226132839ae09b304e91292e41d23ec532a61dcbb1652423ac6b87725a1826ca661d2172408c520c8186c8bb0ee20ca315916a494b3)
(k 9 38 0x7481dd672ee244948999ae1ae2a4489662be9385992e2be2185b2c63464ed130c191b2cc870a918c524438a292e2a4939212824ed2b05b45ccb08110a1d2529722a624cbb0d90931b221cb918a2d419c8b0872a42ccc11f62667486caa62829087d9422a69d8bb2dc26c6c8991422c45c9471262948da061720d6a88c11965b8872e25249085b08660c629810a740c46953246ab85c96a4dc898831511dc448659521525985c9422c424c5a8cb26e21c898c13641ac6092216e5045389128e524a98632462cca59d209332c8195322629c970d90548ee1424389714e658631061b4a38561933a4bb04da823a42ccc5176284a88c112229c4c8b119c304304b70b54dca689b8ee2ec3a51311351ceb0264b74649d821d1928241cc112e1dc5052d2ca40c28260a922c45d8a69961823ad21107284534d9141132304288891222c43b8b52e410241c898691422c45b9d63644b86697632c25c9117214e609d21fa7e16123613f4ac519410c21664986694e48c7daae3a448ca120e5b8a51191234ac9b9b21824d95f0c644c1025bb022c45a9490ee0c12cc46ca52c618ca293f0fb4cc1f629c318891d66045290a3652106ca4a8987591341c3eca0a2a2d46698e40c264184266b09413a48a99a2242488d0994a43a84a4a94949395112724a12926541166608af94161c226749f61452ae4548d93f3a4a09032a252426d2953c334429031022344494e1593348c893112144308aa0a09522e90330225c488890ea544368930c23e8494a9091264d90468c258c538551b249cb704d0fa44c8711924a46c8386329e534948871b25a89583486d2c21aca290313218c9f90724e29d590e952453c752a25082264fc2786d1022e98226c3048d0c21a425cb51b25052132c7f)))
(br 91
(k 9 30 0x4ec8b99528a2c52121aab89093d53459d1b20e352929912e215921aab9072c22955109d90d27aa08a309a242ac8acaa21e42cccd14a18491b1220ece8bb2f2664c096519626632c5186587d21a51490847182a085b14e5bc504ab8a34ac4d94e1ac4694d24a4345a8a52de264548a327620d8732227a8788793f52c3048793d29a5fcc088714a7d89f9760fb1fcc7095aae588598fb0fa4f82a4c9842906ab8971763ecef4a417218242b521a48b9912e2132ac9812ca6646598a0518a713e694b94848d9331765446589915296828e4985987f53d5714f32c2cd0f32a5c42e4690cb124205810ca09e5d8878a9a7e628ad93f4b443cc714b21e25c918c727c334a598113e5145a8bb2de25c5192315231d250b91162945850f18e2cc3e89516a20c54863b0221c9189717677896a0e8c8779413021943e88d20e4ac5496f29e0fe2ae584959192ca669070ab89e15c8a9331f6132254468b92a629c4b88b3343ec7f0e228259a9e12e2a58124c4549d92712a9083e832a8a25c869961964ecbb0549969f89494a136588459212de53c9f8bb11a2c46589514625cc504da1a2768388ba3248c5992527ce90b907914a625611d22343a9650d22ae4acb293d56492874996264a88a92841264b83f24a29453c4b8c12cc388b12c618e5093307d20c29e6087505e19c4188b43424c7b15218e518609072463f83e93e1de878a08b30e20b35354f0fe1ac69d190b33041fc830752c42cd0f1421269984ba4a1164f8549251064ec4f83e92e5184592b45cb90b314b41c4f9d629a09e27c5352131c4b9510752e43bc8709f43427d1912546c8797114d53c35e5c8ef25a58c6392b4a49b07d0971fca791b25a4cc878a532cd9)
(k 7 26 0xfe60860a424ccc086089f55c3291b0ee1264ece935c3048714a09f35ceb04b9825989103b9666288b0491324a4a895911624cb51212841828686529c52435ce922e5643f97220e968a4a0610626c8193322e2e4d90a92f229c9b9471de1c47598114225c9d92d0ca2e45991b334364a3)))
(br 113
(k 9 28 0x284872642a8712c23049698a1824a94f14f24e4b43594112e318fb07b0953049fa4218a9884b0ea509150d25cc279970c64fca088c9321b24689525a2d4ab17327c1f41f4d922a4849894e10a364538590ca1ac3889f25a94816cd92949091b27e4eca293907d1c425c592822344a89902e608a70c10fc484b51de27ca692610e1429f81f0ab3144689513210a284938b52c24552f07e484cb0a719625cbb0c52c43645644c9731b25092d1de1943647116a2724a929095464364971622943bcbb27e0953049307f0fc2644988729c4fccb13e7582647f18e21446c970c12d49f8a713e4b447cb993f25a4ac6c94218ea68b117629447ccb20c464464c10c15044f89525a2c48a97e2ca4a42785094e4845bd3109909914253ae625e9694129a0118fe558fb24c7787da3e2c41fca513e29a4b88f88549412ea68b78ea4bc534a513e2849c8a71626c8594a29f65049d92d0ce59c358d910631477a3613e0fe25d631314948d92d23e5f97213918ab99273025949991927e1264f92513232c9b)
(k 9 31 0x2142149c93d2ad651612a69d86512b26c4acaf1161f696993040885272434239210ea22cb918e6c84a9de1825f8cb0c705cac25156318a29c77a562b2a793d12a7d8b184d5042e43c93627631c2bcb918c3ec9909946c0c558c8d8cba9e7d90d1d247c77a720e22aca90b918a4593f0ef1212bcbb062aa62ecb11610638ab3ec53a9e2c65154b27a2ec9f9812ae19412eb191528a68cc991b4ac7792d4a4296b19b22761fc6c89b25a1c4588970b647cbf12b21a47c7d93b2946585f8d90c517ea085b25a54c2ac8b2e2282908810e218a5093b07e4fc87853cab95e1d2282bea96584c595f23606b2a4bf1320fc46d211024fccb13e121314ef16214e2fcc123eb99060b658c988a094b28a4e49f9530c527e748c120c8f86097610d190cd1f631ceb0ab0a59822bc4f9361ac6c86c8ca20c3ed53032c4f53ca99a332e5ec3f92d262b393514f46432d6b016c4392f5ccbf8a7304a78cb4ac24214f3049b5cc5887f06b3643295f26a8d91f0973bc4ac4345ccb90d67d89923e17277895a3211c22ccb040ae62e4a90991725389893917211cb1334334182959f646c6593f23e2e6a789f26a2a677a7602bc274ac908a903e57c4193b25e36418cef1421fcab0f60ca2193f23eb182c25c95307f3043da3632c2d87113e25c5a8e916247cbf13d14226c20c65a565d85d84712b26cc70958d603a6083ecc120c4f48d8549d665866a3e1825d820cc12c43a5210cb4644ac758b93641d6669de172334bf64c930668b607ca99452962ac3d8c10cd57c5c88317e0ad9362d46c97e3051b18e43c3bd2f27e47c2bc284236249524185796a1b43e8eb14e14e668639192143a49b16b1425146389f90646c3306b15620c8789b17e2d49308ca1a15e29d311d259c95a5216a2bd2132c43c4d92b1d649c9791f19c3bc6093e062942539570f643c4988309390a5f8c715e47c7f0eb256256bf87b1264e4778bf18d33)))))))))
(br 134
(br 100
(br 102
(br 121
(k 9 33 0x8a88d8a7a561668f9611574b4ac90f1574e4a90b32be988af87f4cc2642e84918217c4b91323e1c4449710b636d170ab024a822be2e95913145c608692a43a8a508f4e42297e1667482e82eac216459a520a94cc94899a1e1c48991b07d6249d8a522e1144b8991b6318578ab15433c4e8958fe52474939252154318db12e23c8b176049a3e3e83b09e29e8d8af2e617c5d95b0bf13314c8f1452cc4c82ad4f13a4a4548931291fc5793129651c2791656417e9da1e11e17c178b12b61ac5da2e0459621061b5411ce35a8f9475ec8b9394ac455072dc458831425c4b095927e4c4a58cf05b40d4f0c61ac878930951262825994b30e36c54ca392f1571fcaf4ac2cc29e3f882b58498cf4cc3d9370951267382092e19e8988a94125e39c6784723c57c5749895f30e5ac4e94b157504b72062062dc4b99e1ec5fc6b11e4dc4c50f0af4cc2e42cd4115e9795b0e944c36c95a2a298a78cf0d6304738972242dc8f8891ce8b816e8f9152e25649486b5cc8b87b2c223c449490c65d84e5613028385d8970b31626d89926643c9d9c611e204949150ea224498b90831261841a53311e4e89709d45c5d8a0966294bf50c2769493712f27e33c999030e95148aa56282968a10ee2ec4a51311241d0b)
(k 9 36 0x13b3a529074a52558a90ba294449711422c41f4c11221c44784a5330a924c528971d22ec4cc95142244b3067a56a389d87b0fe2a4388a5142244589712964cc2ea585332cc6105b1191524992d0c2294e30a70d63bc174c11d227c5b8719061c44892d23e1dc509321568384194326e5649892730257c5986114e47c50c58c8f94946450d653162bc31a8ca9e27215e5248fa329988c8f629c5092d1412ca388448aa09729d274bc49c9c8c12669d853c7f25eab818c3fa4e464c0a0e6d83d9650e34cc3053944c05b2ac2a47b262304598e912697a0619e25a1de4996514257c558a916e4ec8f90314e0ef26e678891c63da5e8d84e52b0c236c185132622c43888f28e514348771c640c488a12364583f8632e254cac94111e2648a90f3ec1329c83198247c4f92d1562869389caae282998c4b5218294831af65b42b6719311124ac5389f25247c4b8c715e5c43884ba86978578a09c61821c53119e31c5f92607718c49abe15e4a45f8cf3bc0e2a19270c123618c988da24cb68c72ec1424b4e31de4ec4486b1162ecc08bf2564a450c4ca8218d590db0db304388af2962ae998cf11618c5cd430c14ac5d89f0d24b4c0a322561f646c5153924c50c2f13b1042fd1912b4cc8f8432dc224112608b14e51305ba5644ce945c2dc52cb29064989713b604c39592be3ecb695b14c24d551224fc2cd1522e6149b92728a0c1181504934ac624710ad92b2dd2d077a5244c7b09d8c116c410932242cd1b04c9260e25b8c126e8c84c8c140c31c7717112b0ee465411a44ec13a27c771de5d86b12e1c45297118225612e7796e44c224a70b92cc489d22328381693713245c998cf2850b029c6391e1044b8892e45892715211926243c9b9272ae6d88309914caf19e2dc36d3b0fb1ec20c8d9761523b89391b42c5f87d87112246c508a09b69591309940ce7))
(br 87
(br 121
(k 9 25 0x4b52d2c26248a8388aa1224acb90fea08aba9a14f4bc8f8892b2b88a312d3123043f8a11124c89694e43c4ed4908ba82525630524554ec5c94d5e42941121fd43154504b914643cac8a94a425a454738aa89852845d712fa5092b2525e462451a82584608b08539420fe5289307f1f445cb716d282174529792345b4c115414e224498aa5ca722822648b88b2ea534608a0a564a4b095714f43ca58b927257c6591351c2445249c95919d1542456128e43c24495a2a2da38838b1228e625652ea2c26252d02d3054f0f68c82451521e56444d1725e4b82da4688f8970ba1ec9795b1961dc608a313aa09614ec3f9472264652105523250c628b11725042fc95a06484cb9291b552c478a94cc4ac34654a662664ed293125344ad2f13b1b62cc948c4a564bc1994d362a18c39165cc832a62dc598a52521066085d041926388c78ee176a3838a5e13a5184e9731fc4548d1811525cc9c92d23c2a45d94722c1b6478b331287895a9aa78ab93310332ccf0c482452d5850325e2769994d22aa08498cb0ab22c368bf04923420c9d07713ac688f1a337a4881355743c55cb914d58c4ad3312e8b8a18bb25a8981348ab0e604ca96d1164b4198cf28e2dc5d94d48531)
(br 115
(k 7 25 0x2829091522c95aa658ca583308349c499f618c9b89596636c5386d91e51c8786da2e0a913124c389f629c5b96312e4ac9d8bb19e97824d2f2241732be2dd3925e1ac499f65184bcd11ec4e44bc8f1462dc41a322fc2324c94d0fe5649387b09d454a3a0605c93229e469274e513)
(br 129
(k 5 18 0x9d9392e220c8394107747c4ed15302344958b31762fc7786da6244c8c8e9)
(k 9 26 0x7d32c95859a9e2245882a88a88d2645581551528c29c6306332c50c8b1391fc4847d95531a465270f62724784584c9664b8658a791e18ca0a8e172359b61391962acdb16e25ea086312b29cca9872f24cd310931466884ad432b62cc4bd5310622c7d8a72ec8984ca8234459a5e57c4189594627c468518c712f24c50cdb3ec5f85b99e12b2dc9c9762628786d8f6286274cb195131234c10fb1312dc4f89307d2ac4c4bb1325485d97347c27c4e88f37a224978a31326a4b185494a2725c8614cc09750d4f3a41269993923e51cef083053106268631de51c598a79b625e5386d91209a8c8bf11609a6886093217e9b81f4cb33c5d86daa626674a4e14f1065b90f18e65c9b8991410c66585497e5e4448a714157c2652714615350c2dd151b21843d96319643ca58ab2be13ab0865a4e4bc549f61393ec1567d8e926e1ec5fa827784189925e29c468a192628c5d93930414c3bc9889d19629c29ac2344a786313924c678bf1d228caba6611249c4b8931824ccdb4ec31c518fb176182af8cd8cf11a6585db0e49c24e659560fb27c4c8b117e53cef0ef0498faa78ab25627ce944d29041855d2b15649c1986d11525249ca68ef30a5848321e7d9192dc319630a989320c8c96325e23c18223d5708615c2489750c318608632c247c8c9296344ad2d14349c23c3a8c10ccbb0ab0831a25849691925e47c6c89d1265b98e0d13ec9908f2fc2724a5431434643044491e4c43b9b617e23d330ab33c8a94b182a19672be534ab8992b62ae558db14333c12d3308358408298b0611e688a1941312584a589946423c99a5e1562346d8ee26612e9784612e22c570631065658532c6844687f11623c979291274ccc68b111258ca98b929e24ce914d27229a608c7176262614448d12564b4998989562b9610c154c11a65a862c418c83048a864983b8b11261c4c495f0c627c4ed433a41dccf44d17))))
(br 92
(k 9 28 0x10627c9390f1de3a44b85989d07d18e2748c8994ac4491324d290b34b43ed1b0b314e624b293347c27c898d252427ca112b22628c559271f65b46291914246cbb0ee40c8385049096e2944f9074ec3f86312129c4b8513a45989112f1f6518a0a362526881dd4f28a24d190710714a48f13b10652c94a9257c31238a2e13b485750cc96e4c838826559504505451424848998e07d0c22dce913255a160fe24229c50d33116518ab0c523c318baa160b1143484a34a44e51902aca34ec4ecfb13a1f48c90b60420e5d53b08f9623ec999194e46712f0634ec3e88f0e28d84aca6a5e4ec5589f0a33143b9194c442d450248615049c9c12765e4505592ea5249493225e4645049945c939b62561d25d91b0925f8948949372c685853c9318a224fb0fb071264db24e4ec25ca713e236898bf2061f61620c87f20662c1d45b86b2364ec4089d9321e88d92e44c46d0b28c0e23094b0aca824c8bf24e488bb39c24c4e849966264878988932fc4649107714e2a8ab242102504a317d1e411e8c8a38ee4583182f8e24b82ad1926651c50d171395049092f29a43d4513109118c2a85292e2fc504a33121e44e8e91765349cab20a31324bc5d49113a25c4e4e74655f0bb091156518b32822042ece70d229aa289d0b3264c50991391325385f9261a428ce727e43c278974ec25c47a2626e26e598a783b9a28c93f22e14629d2b14158c39d2907744c28d3b26620e116baa4285822c5887a034b023e92e18a408409464cc368a68e91e450874a2a26422c4900fa49b021b49715620c5188b0ea664248796c4454a6a420ea1f44785f4e424c3a95715623ca78a70b339c4f2dcf3)
(br 91
(k 0 0 0x0)
(br 82
(br 137
(k 6 18 0x12e32c598ab1763ec479330e21968b89694640c262ac94d2be6f43458925a684cc955129584a901398b3cc20ce726645cd0a721792344e4a946c5144893322e4a5270939564c89484b9e62648b9d225242cef)
(k 9 29 0x32c534968a695f28e9c95914e4cc4897b3cc58465a2e1e645c71059a324c84c88d0f6a08465571e65c48f1473a4484488a1196264cc9612b25c48d94d50c166909a91425048d9611321622cd5f15638c74a5e14153c1c45f05f4bc2892d0cb5dc1858b11256431c59922236588a10e92c239c7d8cb4850b0db12e2ec8ba2e6a49493f26e3eca2899abe29aa58550c6252a18a2a324846d9962849690312f46c4bc1dd5f39c344978e33422ac538fb0f623c418db6246249484a51723c488b11f65e439ca31c445c7389794614694a9e0a94bc659794e420c68838d8b116254478ba0823e9a12f2106538539b60a2ae8b294d4cc108a190325a2844914d2321d56d0b326e2fc418951421f45389757c0d25889516d1d53913329a90810858a724682526896609e538972061f42c28c9762728b8be12e124a697917640c6db1227251c28d6125e1f44e84912f19c23668a9a0ce8b92909123d4f07d18925c713cd310932364cc7187b20647c838993bc514738912ca29c40d2f09123c33c5fa662c44f8979d226619655a521ce3f8949331ec32cdb0489562cc9921621639c978a12e647d21071a5e83a4e36253457cbf0819062ec559a104d28c488a08c2196948fb2a43122e8aa13a4bc2a5291f631c53a660cf2523ed5f0f320c998c71c426679a0e12e4c45d9b61294ac518fb26e36c4f92f20e31c8f89128a43c29c318e329e43c83a36a18ac9412728b8978f312e28c5584522e39c488db2e229c638a12644e4ac8b113e25c838911a29389c96d05396227294a860c2a683d89e1464b85f8aa49c55a420c70a90e2aea8253c5d85533a51cc4867a8622c4b9450a22445892114219e32d1b0a9344484a70bb1627388393e19679a1608da0e858a114e274448e32f22fc949313bc42c9087783e90b20c539764bc4e50708345c879330f2244518993a53b))
(k 9 35 0x19e5485497e49c4a43cd391b249cb31de252858c713e1e65589c87b11a2ac42ca12ca4a44b85593208b21e549ce116be894966658938678bb42ce9040a52634989752da514d08992fa2fa348509b260898a3622eacac26b4bc9952ca554ba96b22a5348388d28646cd88b089736c4f8af91732a524a291b0f68c8ef17e2ca8986d9420ab2aa4eca69791b23bc5fa4e45cc11ce236689811465c4388f32820db32c32c14cab0c622c4e8a15c477865a822b25f845c5d4ec2fc46ca724e40c4589d042284549596540b49311a0a932d4d11731c29c6596622e3049d8bf27c1829db3a07d304538cb5944ec8a9461663885e4cb1f640ccb92b1b653c0b447a5e2fc4bca31a227c508234cb29c0e23a93b67453c5718e7385193327630436d411ec0f607b5945d2a41081085d40c46d79034aa6458a7a8e2069982e8b285d40d710b30a93454d12d09e465410cb1792cc7107d14e60827a261ce2f24aca71a24b8548c513a2c46091945c1828c8a918a50cb68712b250431435454f34c444c5950b3a491))))))
(br 148
(br 121
(br 102
(br 133
(k 6 18 0x25620cb72ba2a54f13e58c9994b25e4dc564cf0a94b42ed130611d22e4608b119e59853cb702f5949689f2ac2ec4acb74ec2dcb193b32c4545853b1962cc4fcc129622497)
(br 161
(k 8 27 0xa917232c5785d0af1d4b885c49b26411e4e9371d615e2d96215e34853ccf13e5985c8aa09e36c4289915e608a593725c2e2d297709b6ec5d8db22e1544b85896633c470a097e2644b9812e636cac81905e39c1a4af0d2a56418cb1532cc4cceb1774b44cd3f1653028f8959bb4ecb705789239c2a8a51262662d97113323c1ac6923e25d63061d632661329b9650bf1d4958b726c2fd4927647c5bb5e73c1d8e329254c3d8db11623c5789912e2ae4e59f2765fc2dd2b23e4dc5b03a96e2a8608d20d2598da18254439cb29175ec5ed1514b2744ad8119e0b6cf8a886e5bc75895a7e1249c89fa6627ea48579962662662da5a1d65ecb7a762f6598c60b3152a591525a4ec8f8cb4bc5ec9f89fa9e4e453d5709f45c5849c96e2fa16295937282a89330812fc2c25493127e4dc9297110a2243c93a09f4ccb99591062743697d1c639c4c8529662dc589a20c229427cc13a47f)
(k 9 29 0x544328fe1d4b104ac99aa24d95e4c423c8115d20c2bc850d647c0ab1fd511f41624d92e1362ac9f15115e6589c94a2fc085295511022c4d1089af65d8214a52cc54414b0213324c738cf0cf4b4658bf1e44e8690991625244b8a48d23046897d1121643287d04c962ac82988b1740e4689410ba2c54704993b58d3302494a988bd82958f0fa1781913a17e449020fa1a4659390cb264608590c11942cc5d15e4cd5726e5480ea5589f9321265883d0be25c9293643c08b9251a25f90a4d88b1b62ec5984d91e4ec8991f5ec2fcc1055aa24f92f02d1a4b904797214c928592c20d46587b0ba144248790d2102608aa07f264184af0bf2e43c88913e4dc4e8bb166294349d215153c8f8959312964cc9d86913ec78a927e2a68b8a793a5e44c43a49b0d68788f8549d6658a7966058a2eb996128225a998b793f2c2644ca98114f17c75a5608f53d530af59453ca59ce14a4c4cb0af196344b990f4ec4fca890f47d7b17b2962cc4ad312724fc8b86899613e74ab225655c738ab96b2724d93313f282658969412cc9d89da3e23e4fb2e17b3126847d322604b89592c22cc4e9311a25445eca08691523a427c8ba661a2c48169720ba9288b93a12e3e8e720445c752fcb7)))
(br 117
(k 9 26 0x4f89b3044287d0ea1025a98111e09f36cb914e08513e6096e28c458970b72ccac89d14a39c47c2084cc8123e52961292544464ab0a52bc2a45d0b53040d25042e90a204b70b916e738a193b0a7544549412723044ed3316e5897e1892a4a397b1512944c4b10b617e2ec478a72dc304529661527390b2342aea783ea264dc958a31722cc4184f8d64ec2e4a70db47c409322722ec74899166968a88b32dcb58a91562e443d170b320c4493b16a4cc898448b95441fd0b10b29c29d1f13e0ba53d19304545812b22745292615257410655c812864e4b882bad62bca4b022324c9552ca132295a918148426452965242b0824d8144c464b08aa30246474ab215ea88264a18fa544c10ab93f0b743c998a1a32624a495224aac8af2a24dc3aa626584e889a9e4992d2de25c5650f15147cb30f61624684c90211a5285288f94e5485896a2b29f839d712722e4548a307a45c9f98723e4f8498fe126b2846a7651c02b13e8c90a4e4a195111a1b4c48c796b0da8f8b107539cb092515917c20d3b2fc27c499821661f49884697e126609960930ae4f86d2ec4ec3f89f4ccd1)
(br 137
(k 8 23 0x4b87f2944b4ab13e0ae678349320fa6082954725a4d84b50f2ae579524dcb1256534598812421ecbd94b2762ec389310aa22c6587d0498fe55c8f88b0ae64c738599322b25a8e319630a1e852a9a14c5d9a217e27c5297217e5585c982a884d8aa97d27639c599066dcc5858858a2e2ccbe89f2bc748990711366085f55728e5ac9091a1a22d4a907b0c126c7f0b322c126608e90ca4943489b32d4313725a13e23c4b94f2cc348e707d32ca68ab18212e5c9550b352d0b)
(br 92
(k 8 24 0x13e45ca490f25e0d25793707d2cc4e87514e47cac88f1cea78c10b74c45ed171462d49089f2c62822d460863544589491510ea505331310c69b84c46916e13ca884d8ae4dca989f2968791f0b70ea14c609330c22d4228e726e2c53b2fc2dc3a951292614ca9ad2fa4bc6d85fab21444f9414643044b8608972045984491e39c710bf1951825f44594d15e144b72a406122eb28a916e5549c8812fc4f91f0694ec908b125e5343894a25616e2bd4f14658c998b511227c3693211e1065f89592614c4590f0bf2669d9370932cc4645388f2762fcc38b513e2745191721e52cce9ce2729784c8413044bca909d96e2fc598a947c1364b89f2ecd1024ca71464cc9f8830e723c4da9e4bc3452b26e524564bb15625d0b)
(k 9 27 0xc593721e26c2a49b8ab2fca50ea0a92fc810a52ec1845f02097ea88248a913e608998792c432da10c15242c4db0cb1a227c998530fa5e48785b2c217c499711620f22ecc12825b85f858a867385481f57b32c408712e2504c482ac7f17e2c44f937286609490a939c24c529661826d865a4a22c2f65492f26e678d20e91211a42c5710d12a47190629e998bb25e19e6da761731961828795130e504a48cf0e239c9b0521842c86930242c908b51d2224551320bf2c42c83907d22417e4e4b788b13e25c690ea4d86f45f89f3043059530246860afa17e4e8349664841265f8bb2fa7481a47d10f17625c9b302494478751165b83494f2d411e235431462142c88b0fa2cc5b8712942c49990f25e2d49d99e08f8e34ec208fa23c598a52643a4cb09b11e5044b8cb1612822c42cd631612fca983e9822c28a8a098f5943049314e98898976548a7931092604599212821c4348cb1161645a9610c21d4678aa578294678cb26e50ca591515d634a3834a825c4205952a209251c3e8931821522e9a239d312920ba3a8891d219e4c89696a8c8294454b119e989611d22249c93f1764bc9b87d05296e9d868a3202fd8d15ea58691026f45389b0d8b1a4dc2fd9d3326545893b1ce5255d27e4542bd254c452da10bf644c085f8d1584a90d7aba6f5312d629ca927e4948a94d25a21ecc9713024e4749970b61d4a89962ae8583453b2d42dc9913115e224db0b148559)))))
(br 115
(k 9 32 0xb12322ac3340b93ad3932a22c9d8b119a49cd113924e6d8a18d927636c5586131c8c90b2641a24c8e21563347b0ac8cd264a90b31b63ec9d093057a262a4c697b27e43c9393b1f62ac8c8d926495a8e2b24bc8d016631cd11529c8610fe29c1fcb92762ac6d9410e22c4a39321268c90b55c264b503e83e957564308712826549d8cd28e2d49933c5f8bb05ca8e2645a8b107d1431664c8b108d4c42a8b93441744c99e1f65d91921e47c2c50b10b1a23ec549262a650c859311362ec4b0fb4bc1765c8b136ca310b2262c4d08831261a44592b1f62ec558db19a4081626794621633cd90a21f4348eb04b07f2049f0eb1725585c85c9023446790a19e3448d0b9162204678831763885a8d11ec6542299a13b2bc5586b16a2be6388f21647c7d8689b220c3e8a71664c86c88117e10a132a89722ec3906caa257cc498d2925e4be8fb3424ecca8710822aca0823caf2c4858550791a26688117e1f45d8ba08f0b12654313a4c49d8710f62d4518b318e6da4a02165c936a194f264a989f14326cdb2e623ebc87b08322c36d3910b24c54519334a68711192144645893a13242c4e84c99a664539391f490885952041a564c92529a484ab12b3ec2423e8b113a22c4c9b22163eca309ca56484538fb23e49ca88b10ba36c549662345a85788c8a78c742c5793909710a504fb2e431c510af1743d85791624aca85ca7615e29ca790f23e518428aa16507f42c3e9724087d8aba86988544933342bc9896a2a4469a22ae2cc9397e08b334bb2dc1f40a65983e97e2865cc5993b2dcd10aa0fa348504cd1843448134213916668ae2102c080faa09712aade8e21a25a94d09b19a9283ac9389724a29c992823ec2a8712c64ec898a317e2ecc08ab16aa88a68931562dc2a50f0eb4fc8a842aba33a8c868a4e5443a9251b6335310a91a29785749b22e5347d92f19a4e4928f2484cb)
(br 109
(br 96
(k 9 27 0x498ab87f1562243387d2e4419271ae2ec4b89f1461ae9d85196e0bb1f51f09732c18c3f8b31c6224338790ba6549d89d8d61ec2bd2712e32c3689f04d92699ac6b292f26e578970f22241563f94354c419270f627c2bd1f2163ac42cb70af1366585ba766686388f13e2cc409511721b44191f0f232c8592727619cd70af2923293213224c428ab16625c2e86b95e2ca4c49b08549c35ccb2727d83e83ac7d1721ec518651964c8518aa49c5985c93e2881896a1362d457caf156095a82be857a5e19a2283f8ba2928585ba3e2166ba9e07153d6532a29e242c4a861264f85c8b71069d84f88b95e2aa4d95d16b32c8a96549c2669c92513350c52d0b10b65450d2111f5746685996e1129593b12149ceb050c452d49386d0e2504659ad15e5c45588f12e204208b70ba988d215e0ba4c88303895e28e4c93926c24c4d1310fe2ec9793916620c6d0ca8d72bc44a4a24e8f85784c8da11e299251064c447cb3334112578498af13235cae9364e4fb0a4afa24c368a49316a4a08711026b4aa84c88a0648f95129a5a85b8d74ecb1)
(k 9 33 0x30818ea0a9e12534a638a560457c928ab3023086ba161f610aa78530fa18455a42061505192e45995112e49c35ccb0a54bc8589f1161ec35819106124544b705255c4b932282928310ca2a23e93913a2cc13223c5b89f2e4691196042e4752626680c25c8852725c49298e25c938cb19a5847904f946494bb04ec8f99a2144f9312321c4518a89ae5c89794e32cb094d24225c2e4a513a4086b92733c22a9793907d2ec929270f65c4b08cf0b93344e9121a52b2528b919e5c4518b7112604989211765a80fe668a891e1d4c08a72bc4b8a50ce1e43d95d10220ca68712623ac494d716614629440a5a1ae9d86692607f1464849b92b1c6a18712762e47d91f1ae2cd2f16a0e25d86b92d42c33c5791f49c15e4b54f1d61c43293929a654ac866a8e19a529850a387129a4944d26c4b93125613e47c67a760f25d8e32dc33453d4333a24aac92b1c6224cc92115d124624a511f242695390ab3ac50d3b13619c3d9311ae2928586b8e22d4265271a4b1))
(br 143
(k 0 0 0x0)
(br 103
(k 9 31 0x55932154d719a4ecc095928e50c3a4811332949889996e1b22bc5588b23243ca322e0852a42a4811062cc6b84c8af464ac835c20ccd0e2234a1932534928810712ed510a0b022cca19390e255c449591a4282a7a4215e26cb1055ca32a49d90f19a5448c8831ae2bd310b31ae4642ccaf3652b04c8a54ccb28af49c49c50ca32d6204b292d0f64ec294b73443649889c8e93348f095a1e5494110f6649289736e2ec9f854a2a1028c95d0f29892d27226250d272e2544d48ab91924e1e49693914135c0fa5592f1ae152388af106999712a212b2865459120455d592942868bb0211a9089898910a26e92898a2e4e4689b213309b3448aa4e4ac49d192644cc4984da8658d6b1191333521f52708b4ace90529462bc4ac830a524c5cd2717e1762fc4192750c24c6896a4842bc4c9b29d99619612732c928b335c58d3f26e4ac0d26b94116a20cb289953c59cb70aa26ec089bab23341569994f26e31cc98971162ed3b0749762d459896962a185b89726e224af94d11e35ca486690a365530cb28c50465a3227632cd142c26c2c4af08d04f95e2e93215eb28588f64b42c5810564af2643911e25a1629287f29a2d442902154156928b11a451cd70bb08d0fa9c9261465283e83f8ac95e42c598bb0aad98ab08d13ac08690c488d2ca2d4a92a2345310af5c4344a50a921649ca89ae6582c53933445465a420b15c4999392ba4b4409171965342244792d10a24cb59331962cd51151584308550d725ac08528fa0d26685197b2ec639213a513)
(br 133
(k 9 28 0xeb05d132194d70ea274458d2182409431a9172979810599ae74854a762d42e4bb14e5645284c860a766686c9464b4264d1052cd124e10a7d9412e4608ef0c10c39b225c368688218b1364b32665c9531463ed4f0a5aae528aca5a1021ac574979a2172278a08d24947484f9b25849f8ef24e9d85c85c9f6638bb09723265820c5ed5711629c598498fe3bd4f083554b59911d24649295d25e102344a88a912e1b44f93f52c5046899729e1a48a95d27e4bc22d4b0923869992b09e9d8a193b0a6c38ab877a769689da4e2864cc9799631ccd085166574c796f2ca27c9393b0d9066982a793f2a213eb28aca5a60454d3b52c364973acb70549271fcac93227e4b94b26e6682ae279613044b9d619a638bb0994b43ac8f0eb22429d3b0419d677875a420853acd906d06688555c6c92d24e4ec7d8ef2dc5d97219623c6394a2563bca31631d64ec9f0cb0c129c3588f29e0b7304b91b25247788918e9786585d1d62ec3ac8f1de2e4ac8a544c11e759620931b2978bb18e2e4d70811662ec204cd2c61b2ac87511a1826389d99635c364668ba2faa48b14944ac9d95f24a4dcb38ef29e23c4f89ba260d23bcb329222432cd70812ec1a4b10851966c8528479024949793b24220c358a3256534a49511322c4b908114e1644589d1322945d83f99a32c4196e15f2324dca58b325e668b51b2224209493322c5593a4ab)
(k 8 25 0x24c2a41c531286578a549cae9393ecb588b1561c6638579765642155725a6045f853531099344cb0a0a964e4968bb27e1c6939572d6c78ab94b272604ac8bf19363c5d8e34ac4fc9393a17629e498989962c49399a08d4c4a98c7065a5e6889f2e25044992b1361c6608e91624b53307d11e53c49865906304d907d95e55c969592a624c2f67da9a31ca18cd24e27c588d913a5c85549388f14113eb98ab4cca786592b2d62569999308e54c23c6b1193bc3bca70b11949317626632cc712b29e5c4b290f2c2294ca93122a564c092724a4b4639f62ae0993041592632c304d925a2c42aca738ceb)))))))
(br 88
(br 121
(br 160
(k 8 30 0x2045d9721c4be96d3122544685d0bf0ca9363f8db1765c46246d14655cb69652ba989330db53416e46d312666c44cd3b33c242116519724cc2e87b1261fc4a88d0722a467a7228e254388b71162e49d9d20d24c845d310af264c11212d440c5d999052332518410622ae249332da1729c9213525e4ac83912e2d43285d0fe234549a21d20e24e9592761ec1b48b1324e4328950ba2d46d8cf0fe42c6088d2a2315450968a9302514b696511a22c518931b69887395e5344c92236c4e8af25ac49790f6064188392661fc2e9590922a43286d0db184488bc9822627184c956152d88148d215e1b4a389baae1fd3919e1256041c5390ba1ec858b71825d84d933524cd11f24209f604d12ca52447cbb0912fc2ec8109351c484ab12125c3053106917e20d3b0bf0db47d5711f3a41824995717e5b85f92118a4e45d95e1174e41c48591723620cd1262738688e94b4eb)
(br 184
(k 9 29 0x4d89099e29c266529120f29d841067a425a85d9d61d64c85644b8a12a64ec7392f4c44f8b32662ac679753521fc4c99a096947344a7ab2858688cd21645ca194f13122eac9652766c4189810822945082923e33ca896e11213a9897e1363ac8995122e6083c8c10a52f2908eb1a425aac94d11a6647593b15627c5089507a1c43686114e5d46098a45cb699729e989512be56ca58a394524aa195307f4dcbe94d14746c8192f23e4ec40d333621160714c4cd17e23c4494a26617652a4213122c544d125e3049289928c28427c538a69163c9851a213130439132224908bb17e75a720a68308d214c9095b2964b48192f27638c3145f94e266bca6222cac9b10a149451a720bb4845f8c5082334539172664484946925c4c95e2a6034a1ea395915e9294d13228e3351b23e22497951216a485991319e1392bd250eb47c5b82bd3b2ba8a867a9a42c8b92f3a41e46089794e22a5149698a45cc0853a960a6ba87588d3a440c8b0bf1841fcb511223ea890b19a26491)
(k 9 35 0x1c41841472bd1717e1524544912a234294a719e22e608696246d85d1132eabc9374c44cce933252c4ec9991f52452555034b120a94c4714b42948b8d14bc1d6334558a315e2449995d22a5255123645c978db18a304bc93215d4cc5d98929e45c3124d88f16650c9b92f2561449d88d9162eca49214c422e9ca2615e928578932244c426d255e44c55105198a4ec7391f03a8834e4af1265c84accf24252833d45272748578eb1ce40ca788f152314b506794a0930cf55ca94c42a5650894842251f17614a0fe549d61065543ca760752944c49d2e453c2a46794a819a20a91022cc528599b62ac4ba6248a9a2ea6645289b46c819632de38cb590715753c7593f2862243aca7a3e54487867a561525ac690b949433caf0b9152628519222d54d131242624488a73042ca2969c8b9344488af17e31460a262424c44c490a263ac624db18a2fc60891090a9aca9151214945b4b525aa3890a162625d4cd0a6aa244ce913232a2e49c8d114247c4489925a55474a2ed685c85283a972688411523148a9252922646086796d17246ce919a2457d1470b993721e928cf15d4acb289b94e272a9a62057c53494af15628c5d9b108a22c6d945057a4a5c8eb14a136bc9534841a421e989452265452527229e5d8c52ba2252d05f94e14e41d255242425f8cf5ac14e988cd08a41c4492b14a312a79392ba33d2f1471164c90b067a8e4ec5085c96e3343b90f15126e96831a9a41c26d0309c9362ed1314717252c758652a62749d8cd17c2844c8b316e19aa98fe24a33475913206548668b91212ec5495d42c16666a5e1521123b875102529a20cf4842fc68a265a82bc0bca90ce23c1749712222c2fc4793a2aea6a622625d89699f2aa6c4a190f2c62ec5a94b28a5352513242d171531252bc4fd130bf4b4758bb26e2e45385ca2e4e48592f3a559)))
(br 115
(k 9 25 0x97897a2e9888d0ce46c388668579254c5412764848588d9b2282be8b3075534579322349396b17219c4f89b2161f6264b32262042bceb11351c1d4a523628e40cbf3442bc24cbf2d444c9b3643188b2a612ca493b2822cc858cd1024c49090325e19c46ca533c2829892122609c1c88115e16611e4b9410d240c9c93b08f334578914944944c8e2206244898fb2160e44493b0e22bc75ae25f4c51310d94bc7589910644c6d8672565e445cbf2e24ec68871282314a8aca2ec15e3ac98a8e12e928fb0d14ec3b91f0a929c3650b08b2ac12c4c5412cc2bd2f05c95e4989c8791724c48d94a1d65a8db0b92ec489461d63ec0974c53b15950ccd07f1726889313b46c1a2989594bc2e4a31662721f6578eb16624c5189d12a24a408b51160a4aca82172564a0a1615e334690504713ec4a88f14e2bc8593b1664ac42d4d16a1a4759521412726684b95e47c598eb1b63149901d50b2e4d90b52ec3ac1d52b2fcb7)
(br 133
(k 9 29 0x4cc93a4255c8993b5348a9910b952c2e49909394b302af93b5149b8689215e450860a0629aaa95d08f13228c68a5a2a45b46c8b5a8a2e45da92016a92194c69750ba604458d116e6c8b792713f3ac6898125644c6a53b02d6245d8a12f290915090a929285c8d15545495d5f466446c939b24b43488915236cd088211a5445b42ecc1534c082e99e1d65b8678d22e4409d2312344cc90322e2a45b9792942847591712619c458a315225c4e88d0ba264d92dc5a8ef0b92425d8969b61a2528ab12d146604a994f27e4bca19032ae0ee9d99e1de24a67a9214623c5c94d2763ac52a2614533ca493f14e2d4aa94b2764dc978a51d645ce956416e5c96d1d60eeba8711ae3045654d3140baa485f2764bc5a86515623c3a4b309629c408890ee41c958a52aa4b46d9590752e4911250a78c546cc089317633c8aa920c14953b0934ac1a5212b225645ca50749ae4ecb9097a76294678eb3440c1494d714a0ee8d8d12662ac67a06312312aca5aa0840d411892a4959070ee284ac88d972224cd)
(k 9 36 0x304931c649cb70eb2bc969594e43b8a115644c52a2e15e04e49b3342bc8f12a33c5096e1734e4eb18a58c33c8309b2e43ad3308f2ac4cc772268b82dcac8930e244d171722ad2b0c138c51a620609262a53124e4cccc8cf2dc2dcaf18a23c4c9250c146c898499c62ad170cf10438ca10ee40d470418eb1261943d91b13919a5d8530a738cb720e2ac51a762242bd2112225a4ccd7131524bc95106b94625c458bb0a747c08328cc516a25c718bb1d64f85d94a13c8789115e0e42e69899a2ac28c278c61a42ec8916b2641ae518ab12e0f2669430d22725b84a95e272264891495942244c922608418a115e2645b99e256305270c51411169ca0e12218a15e5d8cd23c8f824ca335c272988821f628d2b1390ab564a70d72b24ec3189d1f62bc468cf25629c488cd17649c771491ec334e31390c229d07098a4a48451d393045244896a17229c3f88198a244939120c135c5780a91a50c5b95925a33c9393214e3ec52461149265654bc50463cb1ab26645d8ab8a198267c8f8eb25611e47d3328229a6b45297229c58c62ab211629c8f93338d39131049565651732b2678b88a72251736c46c2dd392fc1313ecaa85b8b9272a09250ee1264e49393b1428d87daca47c2e53309938c29a52c9796e24c668b924a54ca196313aac84d94e8b9131662fc908a31d65e4a89073442bc8b94524e20c898a511629c598bf12640c518b51d6544488b91827481749598128620c4593116e678b31f640c718c117e204a888bab244c488eb17224cd9))))
(br 160
(br 76
(br 116
(k 7 19 0x33c165274f321623c4d8692dc9f8a316a1563aca51565ba162bc478a5334518b50f34ec1c45b56545c09d3ccb73ac2a4811515e42bcb190b12e204368b52763ac6114533ccb0969d640c9989b216598799722a24ec8183350b13a6591f15e28c3f92d35c514c7)
(br 140
(k 8 26 0x6d8b94bcb686d8ef2eec89ae2166689b0cd45c6888594a4fc35d3915d272334cf16e362ac88b9d610b32d4514320ea88a79632ee51445d3955c8184bc9c9b620ea895719e196a2877a069b8a588ba721967596320e4dc819512bc35c8d93f272334a29790ea5451f0b1a364dc4f9bd1524fc5985c8cd0c53acb6a722564e55112b27e5b90309cac6a185b5392bc40d5704dceb23e36d7319e2044b96525650d4f14542c1a2759462869785192f1d6514678af2066258d1430a355c97989206ac9ce0db5646893f20639c4d8cf2362f2a79512ca614ae91f2722ee2dceb4542dc629370c22acb694926636c188a916a15e608691c632c23eb595712e27c5782e9ce1964e48f05d4dc1f5ad12b564a48274b3344eb1452b2b18564b92723452f0e733cf3)
(k 9 28 0x3220ea66866a9e0c29d8ab1e60f351c63cb729a45c24a629b64b44128a1463e86d1511447784a871a2a0725e44bc8a88d18cdb0390cd18d0b02bd3b1723bc6354445c4d98a16e53c8ba7e12542c8b93e10b22e1c9732ae624bc831a4a32ca491f3ac18a0fe0fa3b9912e427ceb36c9f8ef5ac2569f93b1174e4cc9892f22a2b589f2922d62f238ccd47c4acaf066a3e32c5788d21618c9589d89f174599630cd45d9713f2542e4bc8cc9392c25e44899506258c8b91b045ad0c54bc524bc9ad13e1082dccd0fe2ac6586321645c5996323626d153cc3345c8eb23cc103cc7398a45c4135a0843e8ef0da335591572944e8cf0959e647c1895d2dc9b933196a89392da58c9789d22a31c2725b8c145c718cf0a89e64bc4f93906240c659170ee2344e8e319e9d8a90fb12f2666795e24416e42cabaa22a49b87711e27c9292d28a624979150c145c578a8a722944889d1c631ccd0af2a220c4d9031464dc5449298d11e27c9b91709240ccd12b294bc91f236085544a28368ea5982cd2524457c3b9632ca4bc4787f3322445199633c122b297931c53c2ccaf454514454912743349d9527389f97928e57c3d9072661e68d91f0fe172638af09d45cb28659461ce4f93b1511c45ed1504b2343122a4e742c668e3182759a20609722ccdb11e2364a8af23e15e9d87111a1042e89b14a3bc9f8a925a33cd7)))
(br 64
(k 9 38 0xe71a227c5d87116e6040b6dd96e6858117641c5195d156064bc991624605a90f353423e5b8fb20645499879a564b55125e3bc5647589f42cb91522d44e8bc98a32c468d683f99a2142767994511e26cb183fa363bc5a93709316e7592f0499e65d88f93e206929722369885c8712164eca686698a32d17122234c10609e64c45f9170fe39cc094d0ca0f32fc42cc118145c9985f214304690b92d43085c92232c6289d11a2c82fca886122e5c94a0eb09f1f6669522dc3a86111a6049695128a39c5d05b88f2a44689235c1a926c929032764c42283b922266bc91f17635c3224ccc13524f8989462163e9592e44583107d604304b511a25c528668c21744e84936c2ba52d1704ccf3635ab161514c79152a2256c096b20e2628d83a85d098959714609e641cc297d28aab8658a79828184ea7e28a4fd1f0c14dc09f4c49bb1a454ac98123ed68c682eb02c489b8d116e32c95a161725288b9ad32a344be95d2b2978308d113a454a2849152544389ce3122be609ae8c86d8912541b613b5e4ab11f534a189d8c613623e759e61d45285d9ce27610a738ef2865f8494c51e624a314db5641466d9ae1ce184bea5e5c8490c10fa35c628a51ce2d5193122344a8cb13a9087993b33c1d616e9d97729e2e4b191b45c2989f20628cbc8bb07d07d2e4ac9810bb25666855a4a22e4f84299e19645c4b8cd1d62145c94a2564845d91619681a1613b2dcbf0268712a4659371565342142dc2dd1f1966693a17e9088b8518fa6085c8ab58c1f44e936172d089511a25a6781f4a91829d81f4eb1520ae668ab1725d9e604d9e6156658419761b4cd12e0bf3cceb0b94bc468c2020ccf2ec658932068587f1165dc468a30ae27c5f8c135ce9)
(k 9 32 0x454c096d2c61643b8bf45c274eb1332624acc08bb0b2494a88a30821f4e915646c9298112525647cbf262454eb06936c2288b3cc3a4bc98e1824a94513b3144554904e9d2544a28db2724d860a1619136cd710b5640a9454629492b2274af4bc2bc1e61f485af26049791512a22c692b23152109d8a90aa524a28952622ecbe9e631461024c7d3cc2c89d0824bc639171764c46b8db1c424242c5b9171b65149d18a4c43e99e16513a798cf2a26888b84e9ce1191c4c48c4a622ac1c54d08b1049c8b72ca6d82897e0851ae3ac9b933045aae1f49d16a8c92d31a4ecbc98929a4e4a903893a678310b721625a22e25ad4aae46cc088db324dc2147599942c3884eb125484ebb218922e7392119e8c85b84eaaea682dc8523641c07d89157274b915715746c969190c65857913b2369c87391f25a33c8caa268816e3890ab8842cb93bc13a2dca92726c4a68ab2a21445c9211b61c814d45cd12dc8d12a10336c9c81c57939c8b8cd2e233c6910b2362fc42cab1d616e2565f86699625638a2e0bb42c7791647c1c4b5067a16a282ad372563488597219ebc86b8cf4849c85aaa27489084b4b942c5794326245c668bf2c22f2678cb0b92329c85d36a08f2e4b88af1b67385c99959436d510f63094a15636c5f8e731a5441c86112a274628b519a1445c82bcb0925344859b125a6348a8c51721a4a92441ce2ccfb2061a2578e323216e5f85c97633c274cb05796134459ab21a40f62dc6594a7582dcb91762fc998b30f64945190715e32c6793609d9332dc5190312e58c778cf1962ec7594a858ab0af9ce308429ae2726688596a3144a8912923cc75)))
(br 82
(br 178
(k 9 31 0x3cd9d38a55454545362204565173420e29e632c6b94b28a205196048d92f0d21e4b885c8d719a31c5b87d8622324dcb72a4853622349795f3021841c8493ccd10b91e610a548a20429522e4b999127e4b55945cb881528c90a3483cc6946c3cc9d8311ae3346592f36245c208c48923c88c86891939c810fb22e32c714c40688b92dcf31c624c9d87b0c22bc6baa24c815c548a726657cb88993448387995e1c497922232244228a30c232cd88bb3326248392f1ae5144c45d0b91cea89712763346395622e1469d9071e64bcaa9992b22bc6689115132cb89b61f6344cc8af1961a4489712663cc8b85c952a68468a90d14bc9988cae210a4b48d92f3cc3888ca8a36c6c5170d21e4a68bb33c1967991b22635c979b1302244cc979352564638cd17e2ec4bca927e5541e65488125e514a88db4c4a693b58432c584c719e664ae8eb30219d544d2981122184819131d6574978cb18e49cd8979312584d119a2ec564a92aa5350b09922e1245c8951762acaa9712c2664348db28a42ca105d8b72a25c41c4f3232a28a294e2a442cd71515344885095e2e4244bf0b71223345fa2e554e9)
(k 9 32 0x10b1312729d86d9ce3ccb88cb19e131624308b90ba1d4819454e4208b53cc8393f05b9e69581cb3211a1d49589d51c9b93324e42c908a28e315e4492f131144544813442a5611220d2196859391725e49394f0b5a426791f3a43a467839c39d47544d11525c46d92f13a18434932272276988811324bc858912c27d8c89992e633c4c8a919616eb095723e2bc488d145c18e6d82e467a5e9099d2c22a48c86592f1a2054a626899e8b89088b1f619c3d85d22e34489171264604e90b95444882c8d699d1a28c8b51761a43c9610cf1a25089d11914b49ce912d2e41965b8fb0921a48b8ef1d61e4598bb172a68d89210cd3a5a11192a41193a4cf2424489592219a2849391713a534db08913a2acc742c0cd464a28cf27644c44833cd1484a68679d28589d262bc833c32c5ba7623cbf9714c48596b15610a2e521058d312d69d9456745149909919e49c9093104b932144d108328640c939310e43e8a9464465a114316a22c3b92b3421443487929e3ec0e499534464a684a16e157345212748b84849d4bc146979127388b93b1764bc31cdb28a5342c6da99e2ccb08d0a4224233cab0990e44bce91529c82a5193126049b90b11651c9d99904497ea88b525e584aa8958859534648988b22ea288c99e5c445d4d14219e9c92d08511632d210392162cc4d856c850ea22c9d97228a10a5baae17e8192f12218c4e47f08928429a9095d14245c9b92d2965a820c4e89a5e49789111218c83952112b881372e44f8972158b25e4b4bc8a710638c678cb16a2dc362b69952ba989073125141c971464d10a1262464db0a289b9720c45a91327ea889d1520ea9c8e915e1a4b88749422326d91725e2249911716e0b2988490f2274548af0d22ac5d89ca8a4bccd3cd59))
(br 76
(br 172
(k 9 32 0x12d3350b1d2454718b318a274b714228c5a8a90a8a3255885a9a2164953b0ab4dc45d13016a6588d20e50cb88ef1462cc9b0eb2865ba1616a2dc410b33442acc72a616e258510c52e2344638ab4ec18a4d93e6c840a5e0eb42d490d14e43488b89385ba2e26cd122a19e748690a94641968b95633445c9f11e524a895e04b551344b9885a76454b73323ac978b513a124d08690ee44c818af1de314a48a11d25c82e492aa2166898691d638c6587f0b913e4dc8791725e1dc478e319e1fccd1122bc544e922a19655842d511122cc510d15845a89d2562e43f91928aa88a71d64fcb187b22e4dc979131124547189d1422ac5a8a29d24084e4b9314584490759a244c5a8c519a3c874952362a49e60668fe20440cd927629c5dcb311a558a316a17932d1917214e6289792d2ca2743f8a93442bc9f12f31c778e32442ca634558b30928c8c512d232689724fc8993b35a2ac59851a721249b15e3ac668ab1475f410d3916543c898a1a4e2cc6d011494204cf0959722cc578cb534288344852161644094223262aa2151344890859a22dc4d88131a328449651023e8a891a2d440c5795d2ea0545b8f309231ad893a125545a10b728642c3441a24da1692889a76534968810a215e2dceb0d22443ed2f0b76443ad1712f24c4b45bae26c88c88589f1510be5b8cf25e2865783f8fa1dc19aa889132c194428d929c2dc8f0d931c2bc66aca688335511e642c34841232448970cd204244ab0cd314465a11744bd150678b3364288eb1e645c2c97916a32c669b1342454629191025488c925524e703aa5e2bea88f31662248a81661a52f314518b713639cbc90b1d63cca29370da5c43e88b85ca5e668af14731d1915118a9d89d19e534db)
(k 7 24 0x55831cd112632ce716e3049993b1824dc878ef28a2d46b913156a89725c48d873a920e7314db0af47c51c408b72162e52f32a0cf1d62dc579b2b085856d2a433c5b96d3a433c304db1a28b8608b91664bc5a86113a5e4548e709b36469))
(k 8 29 0xc10349d62cd39136216a4982182b289890218a908753122981e69c93124225c530eaa792f18e0b708a42ca28933044b9811b61d4c48811228b84ec531d231c892b22163cc9d12722c544a48c708782f4c4b8a2e6c8608a88e92421d4448cb12e1a48992f156364532543cc6c8c22165d86084e8d945c859522622a4d70a39590c224cae9d24cc6d8752ca5e48b8952725249886b8af12b45cd92a2314cf0db2422ec8989b22e3acac89d3ec2dc548fb39c48409b46cf319ebc9510a939c6c8549224bcd1)))))))
(br 138
(br 100
(br 125
(br 115
(k 7 26 0x5b49598308f5ccaf93522e4a45185528e58c62a722529889d0b71d68d846ceb0f22044489513a42c549a215e31c6292126242c9a94744c2c65b8af1a4504b992b28e2625b9172164a4c10cd1d63b85b96f26e4c42bc9498244c4e90b53c28c5b8552621a43b8cd12a3145e8b115247c7584c98229c9b8491024fd3b0eb27229cb78b721651cac93b27e1fc3ad2932c46ca792b13e1dc688599964885b8872462ed27)
(br 141
(k 6 14 0x4c449ccd07f57c6589111731c19631cb8a2e3145987b5fc518156949472e45f4912e23354f15f4d4932be28450d4f0ab5cc11e55a9211e718a199616e518af9664d45e9d611e8991f)
(k 9 35 0xb916e276504549472e66546385c93e2ec9b91327ea18215655fc1ec674a30d12dc2cd4f15f2acaf14723c302b89510c716e5c95d1815e4e918527e4ec2049f8af242a1ab22f61fc63cacb0e4dcb8aaa10ad486745ca86a485b88f2265e8558a8ab265824cb71462344f9b11520a34ec758a638c43c7f1961ecb8913156988598d11969382a9312e64ac5598209c8a32e4ae8672e62a43b88113a4dd3b06897227c548951022743b88f26e7593d0892561fc7585199d2b61fcac9532da44cb984198e4dc4795e4fd430961121047b1391a41d6272b791f2dce305c9733ac3b86927a38c9f956172598344eb0ee12c9f97709350c579760b73acca8691022642dcb911f1fc9f854cb71325795d21c4dc9d96f58c2dca08e31394f4cd1130b726e668e33041d644d432442da1dcbb26a58c60894ab23344889e8fe0eb57cc711a146a1862a7623e5b9d21a25d52748c838668a88246a192b1fc40c7128cb90f61a42bc8d0cd2a42cc9d88114627ca392118e4a4c10b924415e244468cd4ec558a94c44e4c50a0a729a843d3b1432e50713b32c24471a4e6d9314ad752ce58c208812dc2acc71b62627189e959102c099d1312e4c2898b2a14331c9109f5fc4f5230aca86908a090e242be95d2da0e23353517b16e2257114f21e23ceb047b12688a19322ae126b79962de16e558609432e66389e9b6156718aa97231223caf9d61c52e4c50694d43456d14b32d391411590eb29ec09631595b4a3a7215e9e8c12ba4d465b321852c65c53933a305290eb0b723c5085710253c6689518a0933acb90cb3042143f92927e31cab13d2642dcb10cd29c4f8658ee7489d8cb49d1709087f1a24a47488921e2845e94927e1464784493e18c4884f98e252358429b6282559721d259855941334334c112732d0b)))
(br 139
(k 9 27 0x14153cf31b64ec9185b8c4a72718a92da57c8582e54150c304a71892726889c8eb32c31242c749973ad1b0e328632c8d8bf2965acaf95b0b9574ba8c114e5b450a4e9e88d866a869a89c8604a119a4ec939d91021c448a7a1522864e9591272bc4f8a7624588a09821ad564e90915c44bc8d55438c5649ca7a284588c10cd5c4438d114e272a78cb2c63ac5052d32a142beb0a0bd61529062499504244cb0ba11e3881b8af3043a5a12da12ac08a71425d5a912967426a554da9a12c61c4e89293829c9891826c40679029eb020feaa8cb14e4bc248791526c44f4c10c11723ac9a9891629c874b52ac857955182488c092d2aa3049eaba5b42e4d10cb49d2b0b79965f43ace308230431d430748cb1822553d27238c2d0eb5044f4d114e4a4ca9590ac90a4e4539721c62a8ac97e9085b4e30a917627ceb0b72da5c49098e58c33424ceb0eb484af1021c6688978d6aaa5c8ababa2de748a0aa68f84785591b2da5ec7499a19c4185525640ce90ba4a4a08c526a1c44a88311a39c338973cc2ad3b0bf21450c6907197243c5085b1565b873a4e24e5d8114f32860fc8796f25e1c4678bb1b631c50c8f16e5787196d3441c625c4f8831148f97312a2ae5cc4191e5d43b8949e616e8d8db1761c6504ab3ac11443cb715e15e798bb17e2545590328629ccb1291412acaf92b18e46c5d8db27a49c419952ea1a4ae8953041567991b2e251ce69952864f4b682913a314468e908d0d22bc559961a29a94110a2e43892217213a798ab2be0e25d848a065c45482dcbb0bf2ac4790318e57854cf32342bcaf8b74a450c8d92b1c6254db11b0af2accb05592227ca98772de57c8d84911a4a4628b717446c6392909238c748c54d41c65586317e2dc5d8771ce27c90a4e1e60fe558db09d1dc718938b729e50c8f08f0f28d99a18738c9792b0cb5cc8d92723e18c236b98cb23e798a0a6a57ceb0dd31)
(br 104
(k 8 24 0x14328c9784ad2f0af21c3d93131c28c9d1311311744c8a746c479070af1ce658b708da5e2a673a4e1232bcbb09d935282518571665445d88716e1244088f26246c93b2a24e71823c6595e94829c8f42c0a65190a4642fd232061d49312946c0c6898ae1b41c48716215448c9596e1fc4785ba4e41c256be93b4bc4f89795f30e464a494b07e48ca185ba1e4dc4f87f09920c2ec8f16627e8985da4e40d0b0b74c4b92da544d48b94bc3d87189d104bc9210b952439d414b48f97d2a649caa94f11f39ca4947226c185787f146c0891a7611f12327ca312e5f43f88f50c28d35091172ca84e8858da948388979724a4909492722a48513b09316627d2f4c411e31d0b26a47c9c9472762c45f9310f648c7387391f14224c2594625c4a4e346c2862452325e25e739390a3254508738fe1c6439270a342c9a875154176638470d620c508991222a447a0e05f2a4978752da166489812762fc5d8af32ceb)
(br 83
(k 9 27 0x4e9b60509222c5491024bc245192d64d52708d8813cc3aa6213a36d210c3a6231d290b31b64a47b1070e30db204909e61249487b1543a44c88f24c262c395624e4f8b7079a964dc9e92b27e57c2bd3b0d640c6d91b13e2529798121c488ab12d38c4e8748aa28c9484795e2042acc121e7995f08a252588489261969d82bccb8792aa18c229293ccbf0871e66049d97631c5ba9e2623cd3906d8fe284c6aba1963cd0b0c512718a6d850a7212255879aca24c11e228912423182bca32c42644652f0a8932228b14a424c5513903310e978bf1fc3cc4c8931662ac3f8e325e5b8508af18e16c3b92f10e2ec3f89315646ce90c51222dc4c93e1622dc2ed21099464a492916b31c564979b616e31d7942cb908d4ecba87713e1d4498550be5bc9b8db1664a49794f272575311761ec5b8cb2161244c9ce0ab544588b1a362a27193119d26294883b2a26abc848a762625d89d96e2844ac5e4e32362844a8913042525d8e311e43c488c70fe41d4f060a6a4bc98a0607f304464b912231c838a142c2ac544bb3a4cd)
(br 152
(k 0 0 0x0)
(br 76
(br 102
(k 8 24 0x282558ee304498b72560952ac419c62f2968bc9ce16e8f84798e1d638c47c6d0ee25c4f8ab06d5449697210b24c24c42c772ac898e30b931c44ce709330446d1f53c1fc978cf1d2818a08b90a21048192b1411c444c770c153caf2265588115e39c2dccf08f15e2ac50d3750411ea098e08f2ace30db25c23c9d06b27c544510821e4216639220af1c5710ab2a4468559820932dc5592a13a2bc6087725242c7b5ac16b36caf18224c890ab292254a1)
(br 92
(k 8 23 0x41a462b228c7f0db42c8d8b2a4e286c395d12309149cf30b5aa251cb71791c41d44528e4e55113e1845655d3820d6d88a3b42084c398911b42d1907593b2b2574879e6be8758f30e238c5793b09151c9c97d18ea784ac2155320e46c9b883aca23c5e8c725a27d8120412736cd897d2723ccd189cb0e4ec4654f12ea882127e42cc4a5e10f2cc2150b1061fc2dd230b35249695d102594558c73a4674a188c8c28984a4b49bb3a2ca42d85025604ca95d12f1e6429595448d8429a93a423c5114f4e43a5492f21052904090a2844789105a25c4f90b292114c51592324e88d95f2161669789396e4e420c8d92f4ec2fab3a7e14348c9394920e58c4fcf338c2bc638931b6478979074dc4ec97a3e3024dd290b70f346c4a4e30b742c9692f53c61c1dd2323e0ee8595b1e620e244ab0f353c53c9c9662362152908f20e5b84989f38c5752f3ad41)
(k 9 31 0x93a3623c6586b28e6748192f182624558a08c10fe40c6d8831960ba54893156168d4afa6d440922274638a32e222622659847a3649c50ccb08f30450d4117a5983895224c44c851b60b325e7992338c5181a9020ba2ac8306b104638c513a48a3200b5415245488113a28c639712441916e4e450832c8d88113a28c0d4ab46491b021522acab90f13a2dc518c729e284b89393020d660a762163cc5592f16e284e903686a614a485911310529050cc75ac838e929e40c6589128219e558448412de2ccbc9e619e4b86b1234ec0fe32d4f4a43a49491327432cdb0e70f6104b393527651c958db09132c448a1252275272bc1fd5d08c8798a9aa2274a3863a6a48c9d8a91965f4518051c62ad6d032b89650af2844d54935227238c7485091e2a45589d2f24655904e9370e236c9189f604638e31565e447995504152168bd0be40841c3595e3a48d82b8e72a244ca186b2e65649588d9e63a4b31370a2658a30b32f4234c5102274718479564884081e47196620cbc92b1123a45588f2a2205814a4eb)))
(k 9 26 0x8d059a6e428ab1520853ccaf0f31dcbb85f4912362745ca3238c5dc969852ba48c73a7a1434f42e51b4ec46c3cc57a3e1dcb393711b55c718412f2ca8908f31962fc468bd012094208b106a1562e93519e2a5072f26bc2acc52ce47cbf90719e2fca190a09e90a3cdc51c65c8bd1622a4579212aa938488489662ac6788d04a2c4f31521746c51b15e93848b020d2909571c631c2bd070a9093214858db0428ab3cc9695726a39c639661e6214af1191e6658e33ad8902ac8590a5c88d1622a4490599812762bc678c713a1ec5597d624c29490e31743b94f26e464cd0718e22cc8c9353325f4ae9d10aa50c624b92ca53c62853cb30aa6c41228c8ba40c2e54314f47c8385ca421729d90a165554cd4bc1722f44987f12e2bd891ad23213b2e42bd2317a2fc978e70b953d3d0b9654851552c44681c50725221c638531c62ac55152156232348a917427a4789d1266685c8825b88c85edc512659ca193b16552424c8714f46c2a897a0e5548511b3356303f92f4f4cc89ea922923d89ea6a29e8c9210bf2bc9b8718db2926048599513d48c9091e07f2425c8f341c1b68388f15e39c5b8719e66d42dc90a7a0feaa9bd091334286798b95ec4f52f14310736c978599ce2dc9088113a1e671a3293846c79999744de9c32ae4847392f091464cb5d45e453c6291908f2c4b90854ec2088f91a2a539)))))))
(br 94
(br 140
(k 9 27 0x49c71504f313525e4086926e0fa6b88711348c2bd712521635042446932a43c5687b1e624c5d8a31962dd0b0b7048d4125e9293f29e4aca992d5643bd0b036d2f495211591594955d1ad1c424485871282b2853d254a49c80912ac8f494ae94f1666b8798be9614944955944c15d2cc7d15226c4ba4e2b4b903690b09a1e45694f16535c4842052f3cc548ac892114209390ad14624c5113e5c97108126c9a94e1ae1760fa91a8212279935316574a78498b31528589f048a162bc9c93d13e544d4a260d4a523e8af1c649c4107d1273cc4389f18e23c9a92929eac842c63a82564519532062ac7188112548cb58ad11257468513113064208a092215e79b2a21610e23c638ab16e3e94e608a084785747d44c5685796632c8f98226c538693027381f46b845082b094109149ca98b70f21449c869087564569a12ae43c5dd7115e6787185b8a2244db14e172598790f626d590e25c414e6d91e25e54d4f19624673889a6e226609352521e62485ba3629e1c4c700cc3697226c3dab24a4a78e70f2408578db20e5846094723e4d49790e2a2204b883e8820f344c739225042044925e5dccf0810b627c598970da44c5c8af02cc8f3cc578289ce304a384799636c38cb9102488bd86d982948408a91652c24bc919492458d036ab21363e8b90b624a4e12309651c8791e1f4518db16e46c408658db21e2dd650922e26399526a5241a55d0935dc36d6314e30418d4142c99)
(br 103
(k 5 12 0x2c2604a889485d8d2589950aa89a6e4a4b09950f246c549ae1f4a91e62cc5d93d32a4952722e2bc63891)
(br 144
(k 9 30 0x6044e46a5252924a4ca8851a4538be8fa22e2824bc8b9430fa928a31251e4918479b60d49c88998e21431d611c64a5591492526b88b88207d42c524948b329e6b96b13d45cac845cfb13e24ca787da464ac558e32bc22e4d8fb1245184094f14c1368ba4a4e47383b84b91235c568a12169d8408f20919c64dc59a4e35c26d4f18922e8583ea524389383e9ae41c979492722bc738e329c4e4c48aca528988b94914e799820db28649d2f22ea092f24e24cc795714e644ce892ac279838d415242cd3d12747c9b836d2f31c15e79a5610a28c4388f32a58d0b10b35c8988392523e2fc9b8c727223c7195953c45c518c73ec14126c4990a2cc5889f14e2b245c5394f1f644caf10b28cce8791174e49593768414692849a7a42c9799d4ec0fa5b8b122e1271845385f8d62ac504b33167999d0f324ab08a094610a6b8928424b8858f322e4ecab875b22714ca89ea92675230d48ab20e57c9f92f42c5886391e29c3ac409464ec3c95112556429d6113b4e45089f0b70d623d170fb22e16c9d9071465788593d12f50c4fd072a2584ac82125c61c5d5412264e425e2869dab224e589a1282928ada2e79afa2b427c9d9170db23c9f9592922ac14e95a5e0fb42ca328e1f6a0851a6e26e9c9134a4b9)
(br 148
(k 9 33 0xa09c67583e95e1a49d8e721e5c5bd14925630249cdb1f61f6929620b12c27590216246c939ae272544939350aa1f46591b44c112898711de50c575c12925046b9770e73ec3ec958b70e232c6b9a94ec2cc6ba460d6718ad07d26c265270b19aeb08a7063a5638d173041960f221e2b8ab2ba6082e8b62821297135a64455c410c2de85d9620fb0311f4c10c2215a90a1aae9d8599321823bd7b0608fa9386d0b09825188998e06da4a265bd0aa2ccd49d685833ab59551129289290215685829a4a23cb595f28e1f4a98fb25a1054f17e38c9193b24e5b85baca574225491252a450495a5e22e3c9591252c4302928a8a8662cb18930fe14e9788f12556423cb10852ac42c7913b2a46b844a4e6d88b8a0a9e4fcc48b12ee58c1e50b22623c6b959292c886d86daa21fc8b849a9e49c898a92b448c9586ba7622e7592f26e44d390eb21629e29e598c72be2bc42d4133e2fc7195330236c4f84dab25b8a090b49456421ce35dca48ac94328e1c4a30a32b2b188f0e32b4564fb0ad1b66b85190b4dc1b6a185b9365249b8ab49c20513584524928958e316e4bd4f24e28c1fcdb05ba9eb189291e1b66b93b17e3ec5891346cb9)
(k 9 28 0x1d61727989b26e21c2e4588ef286624b195927616d170639824bcc49813621327583f94f176234978a91d6314779624dcaf06d8ef5649e9650c23ad230e215e6243cd2511747c2ccdb11e58c495592e436cb10eb3bc3cd070a78929e65649f9723bc468a920e1f49b26e9c8578f349c1e647c9da729784150426c810b90971f6a09ae07d35d0b02ca4e23c8b8ef2be2348591b0a626c1493723e494c88711ae48849c36c93a463cc7189931243c48c910b1a169285790b4ec1b63e8c727628cac89115a4ac87aca608a7082184c08eb524265130eb0eb2dc594758890f62343087d26c778392262c46b9421ae0e43eca91425842a8791125642092f14e24657ae21f647c9d91324a2dc539ce1b62826b857881264da9910af45c739c10d7744b886baba4f4ce8a727613289a6a1b626455812f2bcb95ac8f85530251c9189b1594940e25c87b0b92149288d1362c4478a7a261fc495473cc9aa723ec564939ce1d69b88132a42d51)))))
(br 88
(br 115
(k 8 29 0x49454c5bc46c8baa64eca91174e41c80dca92ac349470ab4942ad49053a362ad350a95753109888a11b1a5255044e57d13124a9ba625cc3b94f2da4e49b8b31762aebd90b24e2628989c98a26c4c51b10e3ac569351467d80ca98a72a8889062a4a4bc9c8b717e2ec2acc10448693045b95e29c7586089b2049a89c92f4dd2108b8668c49e6a09394c4898a08ce152388a099e4ac9b8fb1411221c49ba4a5f49a85496e26a568c2093a6ea49172ba3ecac94f24a4ac208892267049909905d0da194a0a72624568971373343348910b2dc90847a9226e928538b746c335351026885494927449460955262099304af17e24ca08bb15f45c9a85794e2627d89196e1254c4d11b649c2bd2f13117e8d8438cf0834c53b08f1a23ec4c93915e2ec978a31b675853d2b24a44c6088f1a92ac26d311172ec36d0f0b73ac44c988aaa56798799254bc4ad1b33529)
(br 121
(k 8 24 0x61d312724a44d89d99e2745b824450ab25549587715636cb293123e3152707493244c628bf2bc3a45f9d6149262ac8ad13a4a44b9722e29089499a17246c549a91326c4b785ca721754c4aa99a5f4629292b23054117610f2e2748908af272be9490c218a98898a821b65589597e1d25251b0a92726682bd4f2b242c9892f12b67c2cd0f10f44c43cbf0990bf5ed3b0af28d2912f25253a4a29e8d855ab216cc492b0ab51c9f9410c115e1a5294c42bcad8c524a52c858a150c4385b8932162ac248912e44c84999a1722bca70af1363d9270ab12933426cb73ac4ac3149593629cdb0eb2a68f898a422ae21c758c11313348f91b2ed17)
(br 133
(k 8 28 0x5b8a320e24a478ac89d24c4c93515211e60833d6f1325f4ab2e46b9272463ec9588934e44cb885d26a674c4867a922a44c8ad1263b85c97162c4ec3ba6e1723350303ac695045cb3215933c6b8cd2a64dcce9a93324d44c8712844dc5646b8a74ec3ed2716e26c5c8eb3a4182a08a329e16e5c8cd2fa4d475a360b93ad2d0b90a48a4a863a49193535c692a60b68986793245c5385d9461ae598899a22dc2eccd0a316e968a4a4e3ac14e9d9572be36d2f0a895550c9a9712ba276a48c12b22ac2ece91d62564ed2f0996044bcdb12f4b4930d729e4ec968d146d29)
(k 9 35 0x55d4b4e44c963246574ac97518a5bc909353ec93825cb94ec18a5ca4a2729596e1724e8579820b955c9da3624455a2e28c4851316635c0af24e3bd2322e3449892b33c2b53b146176498c114e15e7d868a262e45552d4a483850c958929ae2bccf1462444992311229c5ca5e066a2e4ec4192b146559392268188b9032fc4a424c53a622ec508af2b6484eb062a825643a97115625c4d8691522bca987b1d62443092722e33c668449212ca5c48f8eb15733c8f26a2b48d8a095918922e6744bd252a6b99491734ec28c712564d445cb70f616e4d89295a22e59467a721892b29d9173ed3102bc8da4a484878eb1ae4793909b4dc9393b09b26a5692b0af1c47d81067d95f14e1723f89b35c8d8a91263ac5994611e8b8668a71f65b897a5a9482861b52506a1522483fa3e2749b99a0c67d8b3065314938912644bc9aa0e2562b27d9252de47c3353721e26e19aca9174a42ad6d094a4a4ec55d171575bc55c532a69889494610293849c531369084ed6530a574aa9493521243297d11e334b68393165c4ba95706949450c90a4641cb592f26a6b898a360b326e48cfb11206552499244c10ab0949ae62c234450d22bc0d26b95219a5b92715945d250d75749a8eb2ecdb06b894a2615f28e9295e244a984185ba529d96d0a115eb292f113276ae889a622269a89892f46c2bd1733c45cbf1f615e608b91d629ce9))))
(br 148
(br 115
(k 9 30 0x11712726a57d4f04f97e53a624642fcc492f2ce23265949166a0897a6e23232c9b92f264a91552e221c8c95d24e524ad159544265131f619a9c8c71594941a489065a4a44c5989295e1134957f17624cc49962ac5994926e42c5f52b2321969883343c88aa788995a29e54aae1312bc44d4f15a6383e8935744dc9d94f262a086d88f4bc19695a2e0a92bcfb0fb04d494a78ad2624d4ae94125e674a49462f24c44f9952a21fcae866a2e5048c9e607d43c4f87f11e21c9f87126e5048b889a6219a928bb1b63ec9790219a574438c725e5051b02e99a538bda4e6088d89c857a9e5443ed310fb45c53842a821e41fc46431932668989025745ed273047589b1d4334a08416045641a43e87108226c57965292494c891326a29cac87911214e40a322347d93a12b2162728999a28c44cb332a55433c63a3619a9d89da6e4bc46d270af1352cc5f9d6154304fb0cd1d6928408b74c4d109aa9e44c4790b2a215eca8ab9961e4979491023ccc08eb13649d21)
(br 104
(k 7 20 0x15e12d45c38c45d2d15e32d4f3125b824cfb2e45789b2325b84097628d6509915c264450cf5dc16e4c8932ee9187b02156503f902668a92dc334410aa6549392d26e5250b0af1264f8418cf1f648c57a761522b44ea2612619a2b4519791665b93515e5246587d152988eb)
(br 121
(k 9 30 0x4d8fe4bc8783496e11ab893b08d24a43ccd10e196504c288913675892b2a29cb08505250b22cc9d8659d643c429320fa38857ab216e264812322325d8a30cb28226c4297e2621a49f8db10e28c408b08813352b2a4c095101268b89f2fc6cd0f4c42fd251871520cd2b0bf52424d2f08114124ccd1322862ae4c8bb24e43caf1270e32ec184a916e43c8589b256348389411560c4548ad0c2204438b72d625e92899464b902462d857a5e43cb909926cbc8cb0fe8c865a2e24d172a62b45c8549560fa4094b1661569788b9b617e4f97903fa2eae94907f46c2982094e9883e84f9722653b1170a1a2e43cae8b32e60fa6d871a76126658ad4c44c4532922644f8d2059a9e5c90e2622622ae20ca48cb16e2a4569260fe4d88153c2e4a708da9e1ac9902daae9d8a79662b2156a78b715a2e4538a7a862ccc691b5ac2e49f99f2e61f4ac93b19642d5d4ac0fe66917132248578a70761c64c883102262359792aa2a44d8b313e5188c84da622045b8af49cc109d038caf3045988c8e24c8a8a4a1962e4610a923c2bc4990b09932c558ad13a5549288f0c2438ca8cd30223c5591a1825d8879022ba4f8a788d13e494bf05c92649c5686919a2bc65a62898ac81a443d25126335312725841a43893226216692a8210f4949591a0fa51952604a899e16113e14ea49630e242cce9722ac5988f2f233c658ad11a274aa8eb24e44d2104ec813345f8890cf19a4694916132c2dc55aa248453c4098211a264850992cc2744c94e093204909311822fc5995a1262aa469432ca2245eca5a5611a3e9392ba17eac85f95a5849086690e49c27ceb24a8b84ec7d2ec0d64c89d98b1325cca89262ccb294915e5c840a5a13119e4945586d19a4e88929220c2ac5b98229e5c8989662b44c9211a4e9)
(br 109
(k 9 31 0x6354115a19a504c699a4e42dc4912618d265611ae21432c7158c4ac9399e19abd8ad0b72928783e8cd4ec312504cb10f2b426c492ba49c1fd7b1f629cb091b19a988a32a4152938569ae334519666a43355902dc6910aab9761761c4519a932e614b08a710235c4e89b16e4aceb0eb54432ca89121561a43c8450fa194428a30e2204598cf2b2c08758ea1410a893249cac9812bc4988f26266897a5a1e49c82c95a2a41881b4992043383fa362722684c86691e2244d92b3222b47d9311a424c439272763882d9460b1ac297857a4a46c204ad24e4e4d704794e21c3887d214b903493b2b22b24082ae5b9d622e9895d10e24c9f92d23633a61d3b60428cd70989025685b8ad112214968a32fa554ac8814bc505392e4b885d332638635612e2544b29732aa20cb38b301d4990d6b581ac5793268d2b045554292204ab9555ac7d16520c59895abaac88caf210f25e42c4bc8514638d593369284ca6e1266b8114cd099464428a326ea08594a982dc8542c9184ca7262caa93724a179564d88d22b4a09727d86b89913619a578b1a1e156cf9a90a631cae9171f628c448ad32c13619c2487913e4dcae8a3106548b302f8af1525e4a08fa5c87d95a102668b8a4a24a6b84dd43236a4826c7d1ae3eccb4c425c16c27c992e46b8578519ae55c59c9f2922a5430a39f6504a4aa25ec264cd0994d45250f4ec2e49883f1ae45c8d8af2869398226e2562b20a32e53b15549c63a862cc2a657881584c089d3ecb58610b729c23c60a5e32c8b85c95a3ad21)
(k 9 27 0x498af15715e06926c4098e5c84d9d61ec2149f0871821a44f8710b618e3ac932645383e92e1723c8a792b132204a90639727484f89198e644ac8e90a963c539213024684787d9364e85795a15e3ac548c12461a4cd09b2ec2f660a4e152152389612421d4cb071a9e5c4569272469685393b0fe57491a56234748b329e1b49da561328c8a922e504cd24a2767d8bb2dc9b82d9de1de50ceb0a94b42765c85c9d6234c724e2768981765c9824ed490811262a46687b35c2dc3acc719a35c1a4a90fb24c4b4668d72c644c49a324f8a78408598eb31c5d96e2242ece913b2b4549490ba2341566096317653c9b13e49c27660a264b4850b715716e524aa8fb58c9b92f326152a187124228c478b324e11e8986087d302334a88410c22742c8632821c43c89921c4bcd721e65a160812ac938e30b64847489f1961d4bf02bc4d9522762347113b204b0a4a0938d2504b08bb2165649b10248c41a2e4e42a8468859132049c8832366689d9610fe1b4578a916628c478b094111e3bc92aae1742dd2d292104658851130cb234b287109615e5b8c714646c45c9326a2043a4cd2c2988fa17632c511251252be20ca49354c4ad1270bb3349d8d72263c83e8ad16e2acac93b0cd16e2b48128220c31d0b14615265853d413022acb326413227cb893a174568a91812bc658ae8d21326554109952432d2707d5642a5310cd4b51907f0e92b440aa2484cf)))))
(br 154
(br 115
(k 7 33 0x688a0931262594bd90f2fa154aea325c4ac9511124ec5d8b7152334810a213e938c495e608ad11a2ae348688c205f92b2ac9e99d13e344539822b48fa2e15629e46a720a91e6225193ac2b4504899310922828c9821132723eab215e6286119a63833ccb0fa564799170d228c5b833cd146c9d09ca9e32c4f86116e45c7994114e3ac4ea422367d89c857846a2e6084e47d0f22749b8a926246d131a10d4388ad122524a1)
(k 9 30 0xa784c99a32c598712864c89313e1a4a092f236204b188990e2ed0b0658c733e48c5791f0ca46c598e3146204992dc2164caba091264a71120a4a4e6793b19a1e458d191520b313a858c728646d131121232bd393442dc66a2e2341f4314264245132ac334bb2962cc32cb742c5f84695e2168d86698e48c33c3342cd0b264ae93b5ac2164c8bb25e4f82accd0ca52444d3f13e4ecfb0ab26e53833c63ab2584584b745c1225250b1a45846793749ce909916e504689172722bc8d8e314643c63865a265242452730423442c585592f23a4ab19e38c3c9371132045649d232345210e9054902679810d25449090316628c91867a8232ca493915a3ec60819e4e47d3a48d35c0fe31c5b93b22650c1e52d1462ec8b8a91ae8588d1964e4908bf1a2758658688ea2b4ae83ec8d0f22ec87961236244609412061d4718d145c898d72f252531063a862cc549d64e4518b719e32c448711762b4244af1c648519066932b688198158c5055d2a235c9d92722e4c41fc4dc264e320e4f48ca822d6b68bca7228c878464af1d49091715a22e152718ad4c445cc709918e2453b1ae132ae9823ec4e9b60c516e2fc538bb2a6224908ad464719310468a09320fe4099a46c264912ba45c124524a92ba1a45689f4c49d91307d28c38d0f07d48444d1913129c45c4c94924233493941262132718a715a5798229e2ae4c9a92b24ec568970c22a4ae92708d4c45389110246ca48cf2842a48d8bf3ac16e4c8bb17e2cc4682fceb1662ec60aba17e8b8a7917256264499210913045084196e44c5995616e2aca71592364853b09722e29c4ca4e07d304488d219a6584c4cb1d62fc269211762ae6695e748216488eb0d25045b91f0c20eb1562dc4f903264c50cb22490a3203b9d68c8af1f45d875a6236c5f93b24e3348b88d274f3))
(br 103
(k 7 28 0x4642cc558a31230e71668c98e5044b4b708229e3cc6392b2464b4748cd26e578638c227eb18978e204099a2cc57ab2a88a0a920a90fa1487511a42c77966684910e2204b28a096e33439d2d091196a888509d2bd270ab102508ad12721648cd1264156246939032643a9650f28b8345414e4564959132ca1e43a4a90ea524508625252a64fc979412a2be92726e4e48da761266b82444d90298921)
(br 96
(br 104
(k 5 17 0x12f39cfb24638c818b30f632c990cd27c1f4a305a484488264e749c45c9b0b715426d31)
(br 152
(k 7 20 0x10210a2dc811fd170cb18c2a53b1664dc2e45b0b95e42344d98e2762e4a31171f648827a6d99a2e46b8920c51dc5b93d0ba254578a60b91460faab88d204204cd15919a3f9270ab2bc488b33cc31c798912b251c7da921b62c8488479728c82dc8113e464a48ea26e334cc89517627c5191724a1a4e7)
(br 116
(k 0 0 0x0)
(br 164
(k 7 23 0x2466d84d8cd4dc4ece33325bcb093d20e57c8c91b08d47c2bc5649949c2d649c9927e5bc4791b26e2450b36c4ed4f0eaa085044ed1f0598c647c57a4e23e9f879264b890f3cc4dc9d927122494d70798d21b65792548410b464ab2de2469b8fb18e46c909ce24e53939)
(br 144
(k 6 18 0x216428772aaac9272e42e4519174ec3e91f0558fa7988fb321241a58905e4af4ec389853223cc8d19535c4a853cb91ae8c8e7)
(br 168
(k 8 27 0xac9321b12646684bc8c932234478bb112858aba262e42e473af6558579131ae57c9da4610a67caf99512f2ac4989f2e49b895065a4e2049123ea08578ba10ab68e70cb1272ad3b11a224136aca722b2134cd1ae6d82326b90226c4989f2a62ac578950b92642e96d29e4e4ce8a10b91b68591328c11a24e4bcdb22628559332102c48892761729c82ad19272738ea1ce5385589b09188ca5e28c4ad395643f91f14109167d2729e2ae658a099a19a2bce726446491a26132469613cc26448d3b15e47c0fa5c89a06b265390990b94e48c9b63345099d0264db1e6284839b13826449fab247c9d8cd1414e45397b594938a09ce5b897a1e092aae0b4bd88121e47c9b93229e4896521635d71)
(k 9 29 0x85a7653c3f92f1ae2344a85c93e1b6c499909f3ec4d8719193625c4c499911a2544d89348c4f5172043344d9e6124d48af0669b6102558cc9892dc2e53b15e1b648c7989d851a1653c334f3205790d729e33442887072d484699915e289521b62ac590cd4e41ae11a3357927a5487122e584639190b22445d08d0b953c8f836cb92169d8cb1661240dc1fc9d99a164a9047a2e14caf1360bb276409ae276638911a43cc4091715e47c9da4e0fb2ac4649391f2dc8b89512e2ccd49390d22bc6b8ea232738352629b60af36c59a86276548ef0af0db0db38c24d171f69d871a462ccb71032ca4fc4893758455c3f8db20685879a3213e19623e5987995e4885796e125270f324640c2a457939172b293622e42c8f1271e640c9193d2b646c659952ee59c8f8a32c624e32c4f8a34dc53d3b39c17b15693af20fe5b81b95e5dc9c8bc8b609b8fe54ac20d25c893b120b61b60aa322ae9d855831244cd26436c7984f4f32144fc770e3594778c724e24e658a9a8e1e6a7848d571265b89792b24a23ca79232bc51c899ce1561742ace72f26689d8cd24e24e31c4b8a319a26c859651521fc5988592f09945c4896f2a64fd5736c45ccb10724c106be8db17d264b08a32ca644bc89b24e5b8939172bc42c978ba13212525e5c8692dc0e88715e3a818c9906e574a98bb27e40c2495527616cab8a33cc172ab93b27e2fc7999124e59442d4315e13277a461e61723cc63afa3bc2e50b11e2041884d1030a955c578ef21631cab1461b62bc488f35942ac5d16412f24c3b9721d4ad8ef17e38c25e4c9e64942fd0312718a2ec5b89326c1f4af09132c54c408ba2162654f09313442ccd46425e15e9295631ca99cea082f6bca4e2bc9791a0e715f36c9598912b5b4ad8d2a864f40fd610e753c36ca3a5e1967984952b20e40c6b14726c49491a2614231c6d9463bc994e559)))))))
(br 144
(k 6 18 0x1e61b61e69da4a26d4f1564ec2ad193323cd0b08f9b65545d9991267d89d9b148c126ac91f45cb913a32c579892924e473895)
(br 152
(k 7 30 0xc5176c087f12e5945597235c464bf18e1e68b84791963c2e5590a19b69d88fa5a24a5847d9170e24887b04f87f0b625c5593b36c368c7122348c08ea2cc5782ecb921417e45c718a31f64bc2697236c36cc717612e6288b93612431c6905f9723ec4d8c53321d5591662bcb70ab8c70b614c368a30fa56497879922164469021a4598af1ae0a92e4cd1f64985d0f339c4a89d0b734465949)
(br 156
(k 7 26 0x8c9431269190723e4dc7791b2060a936c7789f12638cac9d653c6151719630e344bc95b23e39c2bd4f20e23e8c847cdb11e32c968e731432ca92dc2dc6294617250d610be9d6598638e722e5588ca5e11727e27c3f88f276084468310e2628cd3cd411472465093244c6b8e9)
(br 164
(k 7 27 0x4e98a31c6698a38c4995920e3bc799563443a86388227c4693228c5d8bf0f32bc24a8c9720e346436d1b0ea3cd231ae4ed4106117e35c9d8cd2b23cc3caca1593cc5589198e1d4568bf19a1a23349286898e3145f8ad39c32ce91ae1329d92215e50951)
(k 9 36 0x36c4bc314f33622143cd250979b6308fb2e447d2725a408af19a126a7835c558a358cac9a726e172629710ab1d4598c70a1a4a3bc7d9072aa5e44894f27a4fc9b8b318ac092d19a654938cb1e685851a761068b86889539c2c9a91530759e6a08a71261e6ab87995626c8183ac62a3224e17c4993d19a4ac3e8872744d8a70ae28c8d93712f2accb3020548db1d6658ef2ce40c5589f2564b4a8953464669372bc54d130314718ab0ea2754123655c498b32268ca462823ac958a72a262c4888f1362cc5451333219a8d90326e36c93a161253ac2cc7d1371b646c978314a915654c4095b2469389f574a98810fa46cc09232ce47c6896e5b431551256282a3891a7e0cb3148725a2369ea3209324658c3fa824ac9b90331625ea984bd412464dc818fb256be88113e3cccd14625e5386d92b1373ac7d95e44ce715a0a097d2da574c0aae6548189789299a6d85b9264b4578d14645d4be8d115a6744296d2ba4b479951624564753325e4b90db29e24e3344f9591721e4d4862122c099d10a14136d0315a28e36ca790310a604778fb21e41c959372bc19a344778fb286665411714bc9599d3025b866a5a44c9e95158446873858457a4e59c4f9030f2604959532264b4919512162b5195943144fc9794327a489272a648c4bc810969025b8ef0b99e65986589d2bc2bc9f09d104e910f15e27cbe91f12e4dc8d8a314e2b4918db1962a2628e74ec42c5b94206da8643c838cb3424b4a593f27a6c49797119a2cc248ab8659b627c598759ce2bc9b91f5045689f8ef15e5949e92b1594bcab09d2163885c89162c604d115953c5e56d09144d190e74ec748a131c1563145499627ca990b040b0214124c3486d10a4ec718f31565c8490b949c345711d60c4d88ad0c72844e8610f2282548c52dc738db45c99))))))))))))
(br 140
(br 100
(br 139
(br 150
(k 8 29 0x8123c8996d1a45f8b713215e6393d3a454875ae24a46d9031c62623322ec248bb97e36c5b95d1a4718bb95215e4c834a8a4a4b09e62425c84286919a1e65488a2da4a8558579e638c5d94e38a58494894b3a5283a4eb14b44c9f09914a60535066ae21567584909f38c1c4c724e53cb68e91722c29aa7213d55c9c9a232c54c988cd152674ae95727e264a293913e40c5d93517228a9485390273823d6b2960c553c409e629e8f89f14e1d69985d8ab3bc244ac89f0e24d4688db19631c538a916e718a78c49c6938cd4bc3bc5d85299629cbb8c725e3350b)
(br 154
(k 7 22 0x152988cd0e21564c9030ce3144e84a4bea864ccc189332c33465a72579411223145f869131092558bd1120849c9630ab304388992167984e8f31824086584499a7184487125214a798c11023154506795627c738c71293a4628244cb27471a261331061c4af13e38c94881216264b704c96b3122ecb08891221122684e9026593909798a1f47796e27a3647118236c2dcc70c73a49490b0b71d244c9f0419c64e46294f2261826c8f32aceb)
(br 158
(k 9 26 0x21ca78e90e93ad2119a1c41153112216e2422bceb2865149d17a14f184871721c4488489ad4c4228cd624528a91a448c990f323e2dcd1091304ae8988528ab1522624894313a272ae8611a44388108f114638a9a9e4fca595b2ba114690931e6558c510215e638a90a912a5b9d629ebe8ad95338c50ca9a2615e4c82286933571033081604cca522a63a4b8850d53604248c15645c450c574e30453ad310c22641c64c55714e668b99b62b6c7894a3e1d647ce0a662e421c498af31e55c8f8313442ae7992753d2f0cd1726049084897a6249797142c2622faba95213123caf0cb2ec5f8bd18214a538ab99a1213cc4c97211e1a2758cb2ba5c45da72262304c739c24438ceb16f53c5e97d2522ea9984c4e92944a5430eb33453c98a5e1d63a457ada081246c096d26625c5297214b252c08e32465d4ae93325e4c86244c8c72b64ccc2aae52cd098229ecc87597d2ea1743a8be94a3cc5e8952ae3052105b9722bab78b9ace57cc7a4e31a55c3ad3356541)
(k 9 25 0xb91121b21dc4f844c7d2f4228a70933344a4e723e608448c20a74e4c50491612649d0eb0eb5049891332c504584e308f5f4948e72725285e8c5143365950b90bf504659951b22f438d5310b17e89875aee254488a1a4e13a7385c8bd1ce53894a6217a348938a9a263045e94323e39c5f93125212a5b8ba1b2484b087123e4c4a53cc1e6948749570ab3cc5b9450a53644ca8224e47c1098d28a2249cb121d2ac85c97d3124fc9197510a2e6b195928662d810a22faa7897ae20ea1f44e85bb021042dccd1d24e46c8c54c43a40a95c5310c24e45b497a8251431693afa2821094a10eac898b0224e739892166582743aa6232c7193928a14e9492718a2f4be8891b2188a78559e62823a4ac93149c8105587716e2241dd2b18b2ec858e720636ccd1b231cc104295627c5c8bb1714c42544c8c50754a4b71533cc4a47194b272658b8902514c48548a98ea196c0ab2654604605615f40ef4a56142c60427d3139c184428a911f1042dc711752043153932a2e41c4a513131c0fa5b9d2176b385b93e36c132979560832a4b98a523e156749dea08b98d92664799d3163a4b386c9de2a4318830aa42cab12a31c6d8bb13e4ac8f8e7196609d6ae8af))))
(br 133
(br 117
(k 9 34 0xa791e2a4669510b244c359431de57c7387f1b615249823c910fe5984096e10453d210b31c4852b61fc838590f61744486b0c72942ac7715225cc484790644c2dd430e239c6d86251b28a4d43b92d1ce2a4b31432ec2cc99abe28218a3bcae9566246d896842aba598bb2469786c462a82544548558bb584c49430b32dc2ad07226224529e66746113e28c574ad859a8628616e598ef27aa7894aa211e64caf8584ab9667986b03f50c778db4dc53d210a18db23653c9487b23cab95f12616e7789f5ac2ac518b748c53c7708f44c8b18112a514168412a21ac3d8630e212c668bb1122442f95f25225c55ca51412743f8a313e2ca5b9d2156608b0869047a862cd412da5445949313f44c4d4ef0b28d217cab8bb91e26a5b9511764847385508b156408ab9de36d4f0998932ae558e716631c6d8ee2c2334a5a5a10a2a4af8832ca0851564e8a513e748e708128620ca08925243a4410ea1612ac4f89d144254710a93042144a8c5182598ef12d292a8aba0b74a44a921182236214a525a2444f9b23e8968c7066aae24cad89108b4b4ab0839563a44ba260ee4f8498d650c4dcdb08f20c1dca312d1222045c82f98e2dc850770930c74b52f16e26a8d8489d250c4b48513e5984a48f2864dc638cd22628c4f8893043044787f25a22c6698914525c528911462049189d08b31c6d91b39c23cac9492da2ac3e896aa2244204771522baa084e9d22e4609de4c84789f1462544089e89531254438976126274b2907264246499571022544e8a326a8d82a8f60632ec4987f3cc5945c89a1763cc5b0b314a5485c87994a2545488127e1fc4f89d39cd1)
(k 9 28 0x2de2f2c08b5a9650408f604b32525443896f28e48474a9e11e739631b614e504b198e286658a79412744849705e89231c659760d12ca3bc9909f96e2869797f2b616e5152d15959c4bcef16b46c23cb5a0e2464bd6d5dc25ea190728ab185155110a28ac389228a4ad4114117a3884294525229c5184b48518e29c6d8e71411deb18c092e6c48186126456449242177565610a89a2b687117c5446885b93d326c58c9afa2a29484933268438941242185331431e6c08a34ac3b9490b346ca394b1de0c29e8db0b2a521dc850e71de2cca28d14cc2cd030f32ec9f83cd6527a9b85b8bb41c36c59ada286908a89654bd4f2e454879859a82ae8c10504b72a2a78ef19e4b4388c70ab922ac89693341c24d1b04c92667c3495129e4cca08775141dc5389919e8181f4308b72ec639811522441fc558c70f61dc538a90624bc4887124c6d90758c544959ce1261f48198266867823c9109125c4293217c518490a612e45833ca795f3cc7d13e16f23c364a912e27c529ce1224e865a4209732c3b8950fa196999022e21f46906b166688739723bc2ac6789711e4f4968a319627c41cb92ec156998d131c4b45d99a11e1ce53c7d13e2ec518cd30513))
(br 129
(k 9 26 0x67a4698aba91a361764388d96624e505890815c44c45cab22ba5049991f36c2e441cdb51c41d8511b5f46696101b252a82584688db1025f44b94717e8da8a0fab68a70b953c10228d310ea584168c119a41c4c8668a3182584492665b4ac94f4d410e7487494a4ccaf9711ce20e689312860a6518912c22645393a1412ba46cb193501f51b1762a44fa4e104c0a721ec5197111b4c44cc489d217e2a28399a9184ca9e304264a72ac0a32e4e712726234466a465782acdb4b42accb03b1a20850fa5f8ae92319e5dca78d146caca622a61a28da4e2fa2749a95929e49c599711827384ea8e2ca514b68630ba5f43a8991822f5410a2a82274688a914624e4893521c4ac585272fa57951135182264ba95d08a1a45e90229e17e8d821d534dc53d332560af4c5230e757c594691312b21acd788b1b65b44395f50427253ca0885132b2a3e06d2ed270bb13a23e53a8a0a32bea09665c8a98a98a31a2544ac87624c998990922cc579474b4244504af09129422827848966988a797229e5d8c5848933172c78af2be14ebb898a46282a297e1962bc7b2acf309d27228e8da2619a304e3)
(br 131
(k 9 27 0x6d972244bd8c549cab14b24c28293ad60fa5d8cd0cd30451921071a4e24c6697b07d2ec9083f94108527c6389727a24cc591f36c51a5e4d4286132a98a34bc4399530620cb99d624e2dc5d8b919a51c51a360d949c47ceb5e46583e8771264d4558cb33c0cf5acab10624cc397914650c5d8eb2bc0c60c110a2dcab15e9385590617e498ae99a919212fa4d45191b1963acb0a6613229649d5d07d334bc8af23638c298cb266b18979432c624c4397929c2d6544db10e5dcca883302286bc8a319656c8d8af26649c4bd474b42a618e499832e658c3b89714621cdb2822dcad86309792623ceb2362bc4193353c1c6b289f0e349cbe9750d61ec9691b26a3ac659a22722ac1b44bc57ab228c8f8aea464f431eacaae2ba878ac8acaba99897a721a4909721ec156244a19612a64cd651a21565c8a914e2dc5e8cf08529452c719b247c4bccb0b0af654caf1432de90a4e0db49cc795b26e484ac9331a251d2d0694d452cab92724263c1a2659022824785d9412e40f6b288154c50cd19572a29e8519b613950411ea4aba484a893516e55c499562ca126558af0aa2048f9490af36465a660bb544908b71b2214688a34b4eb3cc27c1e6a58bd2723148d8f62461e668868a6a43c8d863a72b292107b4b44d57527e2a29e94f0d24cd13)
(br 160
(k 0 0 0x0)
(br 137
(k 9 30 0x1e62d61e643b0a6f44dca28eb53c6f53514f56c302a7a8e4fc102544f30991c45ad5717a24c5e4e968427ea799e2524b49fae228e116878cf2a24ac9392229e33d432424c4166799a22862ec68a72126608b58e31a20ec5f88317622d2317b129264b58688c54ac759672be31c2ec968bf26255c6c823d8f28e54498a52126638a7abe0f32fcd154c0f32fd2916628c4784c98e4e43b97216b2569487e2a63cc3ccbf1d23bc638d91829a83bcc72d61e6294bf48c2ca4994306d3a43b8a79e62425e8d91966783047d1722a8a7847ad66688a1d225a0e2919324fc9093115727268896a8a1563e84ca1e03ea524c99e1d24a487a8e17a6093e15627c748c715e334a38c14cc264092688814a4608e92721e68d867ad60923a49f04995e2ec6589f2b25d4668c12424e49891e15e27d330d162454ce310257c2a8a517a364a28a5a364c52914619c3b8bf10e1b2678b593e266ab8cb129304ba9393125584e8d15b43cc558bf1762f4718b29023a4778d9182918798d104c8a317633c559e62fd651571a2948abad626a5e8304f326a2f56d1b228a99a8e1e632c6791b0d1085715290cb4d42acc10579a2c489892315ec38918f33ac2867992233499a7a3d875875a462a24585519a57c488a1ab243c4e8a9a4e1d69b845a424c42644e8c71ac50c4ca521664a4344409e63d8c08d11f429ea893926231d6d13117e958bc8ba97e8d813253c6895721e4dcaf9664a44e85997e7989f51424c948a8ad63ad330af29e46c4c448946312af898ab22e46393319a4e52d05288b23c3589d14717c628b310e6582654f2362fc518c713e4ccc10911964cc4f8af28a182638549332945985792b26628c668912753539c20446c9184f57126a35e48993246484f30cb1ec8b1354cc4f83e99e4c469)
(k 9 27 0x32ca90cd1b62a6598c117a9489d14e28c294e70a51b6b589895e19a5b81ce29eb0a36545292e407b2dc6d8a79ce9495b07792639d6b14913254cb594f17e8d8659a238ceb03accb39c690949824f85749696513a31cb195914ead8eb2c24c495aba684cc898b1a67cbe8afac662c5652d27a948910959a24b4af0cb5ac4c51b0539c62cccd0cd4cc0e32c6a8aba4f4608bd15e32c629653164c4db0e719a9a85999e97815e7589a996738978eb23653ca2966196a388b1c61ce66a860408a327a294eb15d544b891b2c608a2954f2623045383ea6613266a52244e915728a1725e8d925e2ba17d311534b4b882a5311b654d650bf071a625144788a2049788f96ec585c92f2cac485985985f9a2484b09724c46789496e4b46581f531595770c09511825c4bca7a5948f92d0d14c49109d07d4c53514f2665785655315e29c268d90ee24c2d96516e33c6d90e25e4c4294a3a8a2bc949ce2ba17e2a4d128a2f4608890a92744c83b13d244bc8574a54cc244871023d8a9823c4f4b34a4a5a9e1ec3b8274d10ee2bcbf24257c3453512d56c2cc9aa8615e2ca94a3e17e46c1f49d11e21ca7a6e1532dc810752c224c988992e423c2645c95f574c3842a365fc4087b2863142ccdb18224c57a5e758578c09d61247189d2924c4605352422e4979331a4f3)))))))
(br 94
(br 137
(br 115
(k 8 27 0x14324a2cc9584ca521329b881a8a2fc214c709b46c26433c9b0aa1a46289f17e2cc20aba4cc152408fa0f323c40a2e10a558a3a4a42c9b92925a4f4ae862848956408a6114b28928e21023e8b31250e49984ca2e156c884893d46c5297213224a24a9e8e2314a287d2fa45d390be95661cb594f22e2949191b0e22cc969454845c5351431e642ca88a88ba1169a8a1b2a48c9488117124226d1b0815742bebe831082144568b32662bcca9390e2146909513420e4918aea6a92823cab0d64e4a1a2e6c845c9907f1ac298410aa1a49488726a1326283708a4945992132c11e1f43f89f2ac2bc228d624a9e95d13d2641d45793d1b25985198e11e6582ac8f45cc1)
(br 133
(k 8 25 0x14a3a44c82d4bb26a5448113e1042ec511353bc102a88bb16a4ccd708b99e4886b9561d44f40e2b88ca5984d4991563a43f94729e194a289b9712564fc559a1544cb1510990fa4089213320e4c8b0ace6380a25c48f5449a907156ca89693d22e57c5d8cb09225ca794727e0b524438a6a2ac514e962427ec99673045c4a892d1454f4b0a4a0d722c5b4b5246634958b8a4a57c4795125a4f49988548441c638ab2e445c1729289e9824296b29e10aae84592e28c79810a3d8fa599711213a424499996146244cf12513e4dc9f85524621c528450fa5d85c83e9823a465aa2be8146c08fa27c4797633c6387f0f222c9996515a176c089912e12e2ec3d2d61433054b514105710a2b0226469145071544478812666c8495711825946589326654831e3e9256046085526ab082645a8e25f45588b2c2364548ad27a528584c72e529)
(k 9 27 0x658ef0ba608691ecc0a2e2941c9231811520f63a5171321d25287490e176608949ae408b90c49020c11763d8fa0e55727250c638bf0d23a55318148c3049915a2fa5645583924631c5d9362cc6b89e95e2e452866057a2e2643026790248c7b11729434a6a1172a4448639822e46293e0928fa264b2a2e252528e90bb35c37a9492d0ea515811723149e869114264b086093632cb2894b02252678d70d222e528a18722e44103887d14a25c4f8414a4acaa21d230445ca511726a5783897235c348a21432728b85ca7a19e6c9610a622c4f8b529e4cc3653525a5b432c679d25452105750f2fa4fcb693929e4d49695924a4c95126636490ae21320f6a88b508f0712cc23ce31760fa5f89e92e0e25794554c4e51715315e2e24c89b17e1dc49a5a1535f449959484928408c09591ec348452e22cc4993906cafa54d21161595890992421c4b88931524f84f84c84c93ea88aeada4ac9e87b28a494264549475645a88122e91832c891b233c5f94318a6d49e89095e595350af16a1c63e982798be89fa465141a52b1456c42d59923649c26533079043aca8bac21b24f424e79aa6c484c865a2e3652d09f15f286c4a4a0f624a2fa3d96545c63867a4627c5c8b089f305470cb1e646c3898915326445cc10ab40c3cc9f18e9a85652354448c3cd53116624b29335c491)))
(br 107
(br 147
(k 5 17 0x2ec9b15a2bc5f89724a29cc488b1962acb089f2522cc908c1)
(br 133
(br 187
(k 8 20 0x2462464d8528b924c2e58909340c24d7d0b52ac0ba4d98912225c5583eafa9286592f0cb4cca989715236c204b9156538b7a420658ab23c331261025384cb2e102818d9252b887489322c4c98225cc487532a1031957d10a1a4c09711160f29087112613252890956244214b92cc07d204a51651814d4b524a1241d245afa16a6387495624a5c8358ab1669984b83d11e22c2d8ab18e4b4998b929c5c42890f09222cb78711714b4609522c25c43c9652925442053d156ae81b48b2364bc658b31722ac2d9490820ac91933181172524a94a463)
(k 9 20 0x2ce9e881a6a43c59d1b15721e2e4af92f50c83848a6625e2ca99aa22864ac9995325e3029a89aa0e266a48490ea545610b09d2908389210b32442fe5495f2a25c4c4a0641ca1a4a12924a4cc810de9023e93d2926a4188412ca322105713625455d1292ba624409212a22a2a08a38820fa9a8ae8aa2a2d083e9264f4c10d920623645845a421169a96f08f1655047d0b2a664d4909034b41d29094e1126586c96a1d2ae852c8b0e22444d48910a1244b9321411549a89a8fa0fab289e95d1e429cbb08f244c15b41329e8d29514bc4f460a5225eb78b292f50c16a94b0a5f44a46053d29c48c87a56151695332c22560fa97895a462a2a59670c2aa2998658ea302878b097129c544a0933356beaba12e908978a716a484549762568183d89709716a244ab1b640c6387797648c2a4a09611322488d8ea9a98a4d952266558db3121c41a5290a91f4538e90a72ecca848aa227a90826c7d3041ac4c94b2d6654c489f24640c629721763a8558afa8240ca49b292ac625250454c4f081584365630712cc32c9a922122be8a1891064204a09252e422d5114348413c5389493623c408cb3042cea590f24c264126a19022944f8ad0d62425c8a191e0cf50c9b09332c3043e8912fa598498d92ac9709118249533094a4a5f5230b593248c998ad1b22c657d2516536cc492d1264d46154309932c4b4b540c5bc5995315a1ec2d4599de2aca190324633c498a506d22c50d5f2ed45))
(k 7 20 0x28a54c3a4bb12e2bc5a89796622c9b95e2d44bd5d2824d4998a7116494b093710f16648d1b05491e22d7110726a46c29d771515150307f1824cc6298e087926979726d824d632562e2979530815dc999511724b52904b5291a4228bb28e50452c999534bc81a9e1525589f)))
(br 147
(k 9 27 0x33c132a09ce282a18d9102624929591963a4b08a8aa62362e45795913e152559230e717636d370ab32c13ea096558423c67aa6798489651c626c9e8579e66085493d2b26243a88719e49444879132282488c12d4584a70a0a062c22445a95d50c9681c6658bb296b0a8a12f38c81b4a282a981c54134a9989982e5411c5390629221c45b0489412acaf8af15a6c8504a925a5145599d0b62641c88927a0e2408c798a2826c9e633263d2309125631e999672462baa19530492c236c539891d4448a9a525b42bc5b2720e2a28aca5a695b108113963c2247110e1e66c93d0f3495a112b2c250cce9a530a4e4694911395949496d342b18928a527a7482048f38cab28661c9194b08f1d44489193210e4b83d95a15632ca70db57c9f8ad9de14ea98478872dc2452f13e13e7385595e10e514918f32862bcbb304494a29431b62b2798479962fac6897ada4cc629611d290a2e13e2440993142a48f6c4b299917611e268811655849c86d9721d44e4d90f330419e91ada1768f85dace3a54106ca822249eb1228217636d650cb4f44386d9829789794e14548c3cd4125e9092d0615413cc8199d2ce3043cd2149507)
(br 103
(k 7 22 0x42c6c8b32a2224229211072ec4ba8a102878478749022645190f12e3e93307d2d4224411451c426438922102364518b50e91245d92f0f25c4b09594a42066593913624c5d92f2423a5172945486504c881122528a31763a4c7)
(br 92
(k 9 32 0x3d09e12b3cd0312331c15a5848129c5ac8ba5214e3f82ac912962dc8d8b32c64a4244714cc20497038891604a8a4a3021c4929b1252ae93910b1b64e48d90317e2ac4e4d912e1324888d9020db2729193341c23c459e60c53cc8d90721621c7d1291b6244b350405613c8b2161e657c528932a651c9710b31cc69512825841e87148424650ce728e41c282264db4bc4dc4d92b0d213e4c92309141c5452f18124a624a8a8210a228979232ccf314125e54d610e72064392915d0e30692821f43288549463cf3604b089f0b1aae488439634bc2144c88a3621145392f15e4f4a2867116585431b1125170da8e72d655ca49370c60e45b8a32824bc62a4a28ea88b32a6634b686da5a4cc95923485591292644a4db2b64fc6293d0a266434a94a668591f26e51c4cc5f9473124acf310b5244cd5913d0a3264e702fcf323e45cab947244739675b451c8ba5a22e348a9a0e11442c4b5174bc5f4206ac9610db50c208ac8a2c09a925a6645854533a2cca489125e928205651452662657d0825b49594916647c2a6c0a52d0836c2fd031593cc8d96523e4cc839024bd5d2721252b29e92d2524e4d095d6c4132a1856a5257452c968972dc9e95f0bf4943bd2f2b24e5510aba4a2fc4acf32a24dc9791b23e0f32fcb290713225c3f8871564dcb390b40c778c710b25e494b31811171b69e9451b231c5f91f4a4515390be9451b6565252ca47c9793939d4114131a514b78ad2c25b48392f25a4e4959334854f)
(k 8 28 0xa985b8bb45c0fea0a8a204718a32642acbb0322c23c8a2ac65c42255117d2a2908a29ce0635144992e2141ac910991c6ac93914122e4b49a9230a8a8a9e9592721d4449711ce8194a094a8a4cc918e712150ca512225c5153923640c718851461c46092536440ca925e10b10b1449c95d0e24d4514d907610451428956296b09712942aca909912d25e4949c9352ba5f43b8a7196a79591762051715f22e908e3182798102658b314656426451551082364f31c65289f0e24bc739212e25746085990a2a50f09193d1452445f4891456843a94a56426457a8218e3cc719b22a4608b0a5e83829c3b86506a1ac4387d2e25046087126422e39caf14629c6591b10242c838791452449292123c978a290717628c539a52e248438a3e2cc2bc8d92f19641c719211221343a88543c4b48b90f2a40892bc7384510e4dc538b30ea41c8588153c90936314db))))))
(br 148
(br 133
(br 82
(k 8 32 0x10a15625c428b714e3342d4891462ec569962e41892d43893313a6584915a1ae6394b0c72145d90205a90228c7499631c5d8cd09a67806b2f26148d93257c9b996c09910a24b5a10569b63489695210245c569b216626e558a306b9522e54f2c64d4268978cb56489835ca91762dc3e88b2b216c6699e3cc2e49987d0eb4b4678c70cb35c9f9630cf1aeae830a6a116a89b20811b2659d2b084c85c8c219c5a8a30f623c638693321e4548a78e23a47985c9b22749e9262ba4f4a291b1d609916e575812a2196a297d55c1ae2a4cb2045d84297216e6c96109d09222c5d87d1b224c5a9d216153c710594e9514ab9231464f46699ea091313e5e4a195125a4fc9988f2cc9791b2ce29cbb9632b25049a8ad16a24c2685b102594116b28a925a5c85699e0b6658c72be334d1)
(br 76
(k 9 28 0x855954f22624cb911ea891b15a124d882dc42a9e1435949f94b1e60fd59165654549825246c49f9892925e4c89712822a53d0f34b42cd5d1de1562d4cb0ac9ce2dcc70b51662dd810b34d424c604279ce1026595d26aa28085594b914652c2acc71363bcc11a21ceae84926a4b4c08790c7274548fa02496e6585bb1e24cc08972a209b39cb91630234fc89956286a0889a5a126778ac98e1ce504a896124a4dc9a8a1a464b431d131de5ad670278a90da5b8fa10a39c9a89d2263bc26cc727c2dca19161ce0fa5b8b21962144e9d266828aa08c727a46ce71025849796508529239c518a912e6086091e2cc584cb0cb5749a92d0e26d85e45c8c73347788f1665644d9131a42cc4accb0d23a44d4cd33c156658691520d26786594125e23c459952462ac408052925a85aaa205d32c5998213a184b913e6b86387394e2dc9794129e2742c8739433341f4ab03a98226c5393307d5744e91e2860f666a8a2ba31caca922a2968539a22d410a609452a246c968d12cc23c918c744c7493506716e36cc08590d63a4968c71ce334930c111e16e5645c9ce16c5598125a798968d225c4d4389852822e4689252927783349328a27c968e935ceb)
(k 9 28 0x4390a5594127a1c4308791133cc5b8db0214c155c3095125e6689b1b260452c3c94e22c3e9810e71844ea9e5bc2ccd91462ec24c6c8892ac4f5631b624a4f849a262922ca5bc4492660559035982344cd2e45246ca6a2261265c96a1d69685a860956658608ab35c29e28a7387f1de2b25b84cc969b6504c72265c8b51993cc4b8584b714627c798552be6c86c95227407f1d44285d13a2d4d92ac165544595a509751477ab21ce2dcb08b087aa18f33122b26a45b8f235ad09411414f41564f4438d12a217ce7176898898ab1e62145a89f1366c9823a44b4548a311255ca785c9ce24c7789f2262ac2665b9b224a799791d20fa14e28c532be3a439cb71e631c358db08f50c4f84942a8b92149b14f126418558559ce50d1314b10a6c8419de60809e558db26e29cc117631c3897924a5a89d04f9ce689d629e57ccb05c95a3044e8b5055a8a659ae4088d8549962ec638d116e2b4cf06d9130e26594925a2144f8c7055b02364b90cf5dc32ca09ce5642825ca8a2d62ec6385d16a7585d8cb1729785f54512636c9e840aca1242e93525a5e4ae8ad16a564b88bb19e32cb70c08a94f4ae9453342dc678cd15a74832c812822e4f317122469)))
(br 139
(br 121
(k 9 36 0x2bcbf0ea3044c43a8750e2ab97e104116348a244c7590f12e5bc9383893e52cb59470af1b25bc93ac210aac985038a626087597607521e49d311829e972182be85b8b295e1e45d87516a56460889226144594a915a6147397d32c59432ca91741365c82493a6889889d1520d2758d14d42fc36474aca08b2e45d8491d4365850a9174364d12fa224609351f4504688c116e1e44489d15a2a4748749964385d8428ea6d8a09132865c4689594949682b4b90e2275450d123e1822fc5d8cb19134489b1627ab89412c22ba515310b717653c5385915623c3e8e917e928718cb11e29d270a915a9686589b21e182538b713e1528f8e325a1362aca597e41826ccb36c0a93ad8b14e1263d89f17e9a85c8a2a6219675a664085a8b70691a24791f0b54aca1868a262244d8478b52a42dce31ce23e6d8a713e2ac3e8ae89312e27c57855a2632c8f9822b421e5386096e2ac5786b1161c44789d24a604b926450c228af3620e27488930a5f4ac9470714d41c52d0cb3622894510f23e71838d77204568999592dca982280dc878935642a47f08616c1d89715d4cd31112262a292d2265f8b292d2565bca99631122b4389593622a4cc95d1c69785c93e0bf11401c9f2e63acbe95916e38c1ecad25e6883ac49cb291e2b28994508e3442c8e923e6584e8d254c5c93229e6d85f92d2eca5)
(k 9 38 0x6a5334c4a59671572bc1a54330a43cbe93f1131434c53d08988a9a874a5a226ac8605435143e8a0a4a2629784e8a50cb26c5594511e3a4969671161f5271313346240e35946926a4f48f8c74c44c9710ab5846094b15e3444cc7194550438d6b09322c6682caa19472be335312ba5045ac504cd52c9f92d1412b299856a8a6582bd432826ac9788b2d6334a58872c63047b0c594f0a594aa1aca2969e8870d958ca292d49c52c5052b24a4bcc984bb065ac218a591e08f1564ac9d1731c54f099a82668a798228a4ccef14e2e627eb59c67596e316ab86b30233c688b92de58c4b8bf2ce43ca78cd24e3a495849a8a18157452ac257c504af0e34b41569590615659c77a96156458ac96717e3d96e10e56849a261c64ac608cd15e24c5692f28a9991f0e350d5304c8cd24e574a28a90bf2dc690662ae228d11821ec778ab9d638c8f88fa869180fa758cd13a3449396e2d4b18c715e2b4748bf2862863a51310e47c5593e0d155cc091f1962acb18cd0f2574938679522b433ca525a224898b92ec4bc9f9410f61334c4cb0b0acac5860b0a2babe895ace4f46942b265a4e61cb19711614c49f8cd362a1832d27266574b5b3219626257a6a15e0b66590f60427aa1a3e286a28b18c14945c4b0a5a6d832ca29832e64fca088f1364f5570549961365da861822ed530658a924cb89672ca49cb1855a8a22d130e09823442e8cb10e5f4d09710aa3345795a15d32c578ad1a444c989331b62ec4d91f1452665cd2b3ac22660a4607b3aca18cd4d4968a18db0b9982344514eb13636cc8923204b893525e5049f90f494e7))
(br 160
(k 0 0 0x0)
(br 137
(k 9 30 0x16b264a3889262658cd0cb584664a503d996548b08d136449c658cd2ba51cb98b331e2ad330fa0ca34424c9913632cc48204d919a3da3616b5946ca5614a2a45692b1322bc659460a8932568b098e294408ae92d2ec598d91967483d86907b2047485a9b29282864c996286518ab2e254c95866a6618f112694990aa3345155315e53ce89a12a26082cd572ba3e8559454c45e45e55d0ba4c5471532863a8ac8814b45741024ca8a2ba2e4668d12e21d5471811751b0ad099575230870d1264918a33422a65748d8cd304565712629e8658b311b2fc8b01f55d1a240a6a0fa4cc690d08990ab1b22298222c4d8cb19e2fc578b30b92b44e9b13222fa664ae9a20d92e42d04ba8a4cc43b2a2f26682646787d1b2be8cd17e654bc8af166308c08ea1c42cee895d2be5645988754434466ae20872b45d0ad4d42e469494e706797e0d15743d9062d4b310225c4d8930d112d54cbf0c2684b994a1662b45489b19e7396b11b0cf39d4f041aa67186785288520c2fc6796129e63c931ce3a456aca19e2945a8d22ec25a688e71b423c2fc7d2ac39c55a4a06897920cbf1c628c679351122a4748ab0833045d96b26e4949f06d1ce1fc5c88f22c5eccb0c1151184389310cf27c7395e15d0bf4b4b994f2ca25c3c8b9116146719611761a4a514f3645588924a2bc748529961d2678349ce3044112d12d29eacaae274b88712c24955d0b328c2cd8933e46ca38970fe1ce479812e61ce558c095e15256867aca28a308478af2d4408579c610e23c53cb3286102c094704e10422c7f05296a3185999e0e25792b32c2bc69264f3)
(k 9 29 0x8b35cb512f36c3d8af0b0a625253314e5ac928b2982102214998af2a2524c492558c36c8912d21cac81f849982a783da8a14a7184bca52e4172988691d42e4519d608b294569d20a294a1fccb15e5249f95104112f294cf0fa0fa608b90cb564718419d62c63489586935e194599251722bd4f2644bc6093d1465ccae98123e21496860a9e5dcac849a8a17234a60952236ab8d917e15e748e354c2bc58531172a38928e91b22e49f1312ae54c9291b10e564519631520c2a7867a5e2e46087513e3acb705c8a5a624d4bf26623e758528eb4dc595730c1524969251452644cc4c8b92bc2d4408a98692a43a8ab9724945389910ea792f11614a1a4b89252d651ca485d25a4d4408a9a9e594579b226e63c62d3113168c8f9472c614aa2898a66116bd89887b2cc2623496b24a4b4a88b32665783d9822ba979961d62e442861152574c89713024c43489794a6d819652a964dc9795310e679e60ac854c853ac4b9492cc2e8b515a3044f9450b947cb28810b29532948f97e14f3accb09f1b24b4a58cb2dc27c9b12d0993ac7b0995e4679e619e2e62b42e88f16a58c638e326646c5b91f294608b94c4579a214a057982644bc92d256574c08eb13e5c48f9b65149929e3a4988a71a21a4cd14f0d1182ab89f15a28c1d4609812e24d4b18d93cc2dc812ce31c6d8cf0c132c3cd470b94cc2e4b3a36102348ae93f0b34ac6d895a364cd311591d64b4b28ad0f646c798a311e4cc578cb4bc36c658851122b44e89f15e1ecb196708326cc88a91266949a868a7a4b46c55d0c25c4c0869262668668eb47ce7)))))
(br 154
(br 82
(br 121
(k 8 32 0x15216eba93d1b629c27454a1e3644c4b30ba28a5585fa061a24393915a13a2fc7195e071514b514515a448198491161f4388b313e33c2f8b73a415a6882f9d22dc9988746c45cd08592663a50b09d1022a4184b70cb2cc7184e9a228c559711b64c8988e92ec0832dc1ecbf206a28e92722b46d8bb1562a5070b297e13a658cf0d954c33d0b0692c22489f0b339c9c85f9c61525786c95a15e2d4ab0b53a432cbb44c59a365946c96f2a61ec4387f16a0e24b89f146084908a70f22ea4088908797e204a90610fab085d077264be84c95e2b432cb71d24e4274bb15636ceb)
(k 9 36 0x2dc31c770e220ca2a86244b188b12625e668979ae2cccb055a165683f0fe1069c850449a5e8d8659120d719a858933bc8f89f10b0770773344487d2ac8f89f2a450d31098996718bb032c48a8a60c5f52f1d617c3f85599a1566c99522e8587123e4c41d89f3a45184bcc716e334b893113e47d230ab2fc45c3654518e6888589999687832d6144c1d265a0622e22e364598d113a2b417cb727231c4506618ec490f26e27c8d8a18a309924d2f13923622c5d98116e3a44faa622e9682accb2861fc449170fa22c514b696a12e9782108b12438817ccb53c1fcad13e05f2043896e5642cc3e9d20b6638a31762066686c88116e54812e659322a45d8c710636430a2616a274ac8d726622c30a423450b33c14345c418ab2c648c5d8a31665b95326e46c46d03226af816ea1a2e58ca98331262cc918a317640c899371c65786592d0a933a4c8bf11331c75841b0254ca18b724219e688558d21068d8978c624c57846ca292613aab88119a9184ca0647c71a0e27a35cbc83192216a33c6b8910cb19e1d8b32a41c85a8ad16e3084f51b2ec2a4308f212615a308cf1c629c2898e2ca176818af0a20e29892d18e27c3c8920923a868471224909b608799613aaf99d32a688890eb364ba865897312224578ad18e20446cd90ea1964587d44c4385b8cb2ac50c63a2e1a246c638ab1b297832c3d88b0ea1a43c88334222455a26365390ad40ce7))
(br 76
(k 9 36 0x6687d10631c2f8b52ee22c1522d44986944c628ef14e1248d94118e30225a678972c63bc7584b0d254c4994333433c7d0cb0fab282b4cb0be40a1610b3145389128628c59a5e12632c71089a5a63ca095721c24c658a084e8389961d4628a708231d0b33e6687d19e5b8aba4618a3bc0b332c96a165dc1896510254c4b94326620ccf14e28c4bc9310b196b5822ccf41c2046327e11b26e33451aae918778d231cd714116e28c7591327c31c33c5986e5148394334a2b496859ac227c5388326e8585143732c5046909f31c4b86335c438cd0ca08442d0f2721e5490598cd42c9b9590d72ca4dcbf95b1de5c4af94f2b24896322619eb08690fa27c25c658a731432c3e8899561a4a088714e8ba0619645cd123e1ae156898cb2c6206a78eb26e5784fc83956244bc8b31960d6898c51121dc8194913e35cc10c10ab14e282658af21e20e6392d179206488638ad47c2bc713341a4652ca06591b2d4518ca206538ad0912cc318cd081a366096515e0fe6044f8ad14e2bcc710323e27c5192529e2c28792f1821241956b05a9b8b28328b3184710c71963343a86398a4e4978c10fa1fc498a71522cd3f1792acd70611e44b4838b310f524b886399a2dc388c111f25e3051712620e24cab1172bceb36c15e45c8f9453344fcab13e29c438a31662d4b289196e344899c619615632c8998254c8f8693025c46789d0b512225ca491f0d2308658d39d6494a988713e28c710ad10f44caf06b037574b194f28e33c85a820911572cc9d25a6884989706b286758d113e55c748a314e1f41f46798a47c810329d64b44993d30233cb28cb36c1827595313e19416cc52c647c678d12dc12f2cc3fa6e56ca09392a65bcaf89716a4ac5b89322658d1b20638cf3)
(k 9 40 0x1961a27590310e1a47393a1224f81a51320642c988ef0f23ac4f8912d432d070af2ac33ca309329c2743acf32fc4dc679761560d92625596a4e45d8b29ce17e8b8793041d62fc609b23444188714e5b847cb336c262679132462fc459070c22ec539ae1d6718578e70ba4e45b8558eb2725745d85121639c439826848d868a2635c348fa0559d644c458912d44f8d72621a47187927239c6d8cf31427c0972bc1f4e7304b095632a6d9810ab244349710a21c43cce31ae33c890c119e0ea184819ce3142ace918e3444e8cb1b22244e8ad18a22c309332e22ec9095d3024b4ab146122548719a21522b46899e1ce228488e727c0fa679d204f32c6c8e962439d9509713a2b44fa8a15239c3045a93e2ec6c8e317c244c092d12633c3e86396a274688ad15238c4b4bb21c39c39cd11164fc838b51d210e6caa615a2a46288b1c62ec7487395627c3a47d17146c83aca14b146488b54c43a47390b1b20fa798a348c2445a87d1543048b8a940d13062a261e6262489522b4690b50b52444bc5a9b227c51840ca91f43a48b23e29c609ae2dc3bc17c3f9652ce3149f8ef45ca18d71c631c5f8548514cb3648d8ab2a61b2718c70933045189f15a50c778bf0fa5b8858ef1c628c608b717e918628d715a2ec638bf44c2fd2d117344364899222be35ca98d117e42d0f10f47c22e27c559e625c979372561826592324a1528988998e15a5f85fa860bf2a4a08d114e21d1b0bf28c304498cb43c42cb739c3442f2499962ae3ccab12e47c2ad6541ceb204244cd)))
(br 160
(br 82
(k 9 30 0x852e4930f61ac7185b09a6d8971061dc81a2e0eb2068b9453642dccd16a1b640caf0cd24423cd71a22fc5d8b30334b71d638c81a2e19a6d8bb0f62446397916635cab0b73a45189390316517257cd08cf1164cc5d9ae2ba499571d219e9e86b95e364688bf0d92dc63ceb29e838b08b72424e4bf93f17e57c5d898956938c70832c2a796f30624e364e319a2864c4db1d6266a284cd4527e8f822d3123e21c7594f19a498a2a068b9791ae2cccb06d8eb2ac2e4c715e2fc5d8b313128c28cd91436241328ba8a2dce70518738d733c4ca061ec718930d12146d8d91312e47594f19a31c6591f25e2ccb08e916e8d8214b90ab08dac6658932be3bc2f89d0fe27c0be22c95932639ae2da59875ab20db2e4bb0b92dc2ec4f4b739c8182ad3d2865e431c4a9672f2249510e25b44e9031762cccd10319a19a6392216522e32c3596e3acd10c09ae0d2144cd242204389d216a4ccb08812864bc909071462ecab8a92b231c688b733c3a4a78eb16e2ca679213642dc54452cb70b73a4d90e21572ac9911b48c35d0709ba367385bad645c3a44dccb16a2dc9089092320e2448d8cb26e6c94f33c0ef6ad33584102584cb0cb19d2b11b0994dc839212462ecdb5150b)
(br 64
(br 133
(k 8 24 0x18239ca294f3022d439cf304ea8a6c84b9321564f86c9de50c1b2928a2aca48c3153d0c13bcb712f244364a30911ce24cc70e70e7304db1a211e59c999070fa12e4b8c5364549252861b43495917522e4846c90a12669d3d2dc3645b9462ec28c3f88716723cdb0ab1264f8758db0fa6446887113231c7708f16e286929e62b2a1b0253ca3917126514a988b9e629e564438ab28a45d2114348c48d652c636e998a7a564fc57ca28872c654d1b39cb91451324f4959330ab594979431262ec48ca987f28a244458c724225c4f93332220e4986c8ea1c4a19723a4609ae1333acb09811812b22545a9431a231c6d8a313e9b85fd594f497963256ae82ecdb26626c4a8a30ea2745a87f1b21365595b1d24ac7993f1de3450308f0ab2a42a4c513a2eccb1451322a432d432a640ccf)
(k 9 32 0x23ea286d93d3acac9630eb24c305210eb2fcf308559447cd70bbaca4f4cc93324e3bc90a5e246182798c727e274688a917e4882fcf326c28a5c8c50f626c489b223636c7999e1b21d679a4a28a244c289b18e63cc088f9d6658a2a9e26249c5d95b2861824f883266ac92b2ee1fc479272a25e4be91f24a798738bb2a48388b11f0bb27cdb0305774c4a30939824389392a1762fcb515f0ab12a39c4885c97e2a4f32c260cb88a1acaa7853c959ce4c83ccbf5144e82fcae8972be47c4a92524e2d4519e6264d10609566c8e30872466789285199e264609ae17e7485a89d10e2eccb40c26c2ae4fc934c45f8b51230a1aca999570934fc4f8bb2e49085cb022742ecd114b12e274ab93f10a344548a1b024c8608aa1723482656516513a758fa1b64bd2709f9d6604919432c6274d9055a5e3b818a759b2928498b924e27c870eb47c4fc5da061313ac6c8991826582d94b0ab58c9f98110e4882cab0a6248cbe9252062aeb39af23ea285d88f12f2acb787599621c4d89399924217648ceb49421d530cb1252e54539c13132ceb24e3648f9d216e27a36c609562ecad94525628a8f82dc8732c74858cb94c41324789313a47c738db2a61ce9589f1567585bd2725655c999250bb0be818b094557c9089d0c51fc9b1311524849293d1d23142d89d2fcf304928a0452ac6896f2a648c4f8e91ce2ed2725e2dc3892133d17))
(br 133
(k 9 24 0x514928ef12e1dc818c515925c9799f5943043fa9e3152528a46c9b8db246c084da061ce3084d925334b907557456459411545714a498e2066782483a93a6585c86daca494da87d30a2a4ae9450b460451839c9fb3e5b89f28a17263881ac619a1d4a794531246c598ef26c1155d09d32c548cf17c334798ab2564bc4acb712f24c6583127e4ccaeb5a2f2604a18c50ea544608970be2a45d0cd1812cc4f4f32ba2caa28b51522ca5b8cf0ba32cbc8e921c4ac9b94323614324c8daca125335031752cc7795d19e52595083a8a0e731d6513a4f4524f30ea3bc2e8a91652ac658cf24458c4f458d1b524a8891aae196ae96b13e1828182ccdb2ae48d4513a30228ab28cd33c2ac63863166428b18cf1d4206314db156152428c1166ca87794f24cd716509116a31c2e4db1665142d4cb182334ca9ae2deb38668b53a4738f35b40d66244b95316e36c8d95d6044dc4fa4657c7787f15d4bc304aeaa22ae5946895313739d4f1574fc4dcb29431de5853312f24c544998f35b45945ad3724636c838d7514eb)
(k 9 30 0x33c5dd57137344a185c9361826d89d2a62b250d5d0e7272495630b9514b0859a362d48f8ef1d232c0be598a914621c4784e95e1667395315636c53c931271841845aa8a24e358548fe1b64f88d8e712323cad8a333cf30b915648c9991f2ae574a29611de3a46599a38c184b927a6d8c530233cab9b513a1b666866b4e1b6b785ca8a54c3046794540c50d2312b1030c54acdb066b1e658c706588a2bc2d99e2564e9563bc2dca190338c27438cc54fc2cab38850b7314659d614536c71a3e16e47cd10b727c4bc8189b10350c67824cab32c36d1f39c21cb28eb24a4f4a1855a4640ce90438af15209149c5645b9d24e8478e213aa185ba8a47c2dc9332c2bcdb0831365c89f0373047384e956302494a28e911eb185b89b344f345c2d49c8c11666b8759270b92bc3bd2f18e065ad62ac679e62bcc08c70cf35c28c678f34bc370d1a0654d4f1810c116b36c370cf35cb3a8a1e61d64bc3723638c4e8f611f49c758d725e4f85752f0cba4653ccf02c2bc7586da5e274630979b61aea48f32ae2bc8f0b586e17c278608c66044789b13e24c9285c95e31ca78ef2ce1b69798f2dc2e48f86b19631c9787b2362a4759a24fd07))))
(br 82
(br 178
(br 133
(k 8 23 0x32d4516a2b44bc9596e4cc5188520664c5847532c4ccb1a3616e538244cb2b432c4b89b1ae24c428f211b26e19e919330c6a28852b228cc70924c84895218e2ae51c9b93332ccc95d0912a5130c70c72b22a4813ac2ac36cc722e5645192b25e3cc9e94f16e5c86b8b91d631c4f84125e1c49e85ca5a2d4bb0548eb4b433d172c653c102a28cb12295863a6e48c978558a92d631cd70cb2d4ae9b20fa1564b474897a6e5acc39330ce226428a3097364cb24615673835d2f14e5c8918b92dc4bc5b9d60a3204bb5442e44ccb72ba4b49b92325e33c4e84298e5e444cb50f33acd1)
(br 121
(k 9 27 0x67aa646cb0971262172545130fe41c878eb28a2747d2b212b4c444cb928a4dc838eb1261ecd11892e25a8308d21e4b0854922172538a28ac8a91222d5031d67497e1132d49994521e2269888b1ce2b4cb1b614717e898659b229c54cb938c0b532c9992b1b21849888b15a1f474a8e14e2a4bf0bf39c4f95e15110a838692c233c558cb1ce4b4ab8af13a4f4c291b0b93acb892b2625b8678a29592663ac3d83aa262b2a88911562b48d8e31d25f8d915d2dc4c8af2e236d230ae8a328e989792d629c54d611035c4bb0bb1c623c5491b15633c2ecaf2624ad2f05c9520370ee27c4987d2a4274b887b1841a47f28a25c4590f0b633e0be5c82093a39c719b20b926c81ac69880c20848797ed39330510ec3e87f11e388388ab2641c458d312de54cac95e13a17e559612fa3ace90712626d86c8692de5142ac9915a22c758db1c61fc539531ce27c5492208727a50ca29591d2658db1b22e4b519d1325d40b62296e2b4b884f8b928a2744897512e7185ca5e1ec5a9a210a1b65c9712ed17)
(k 9 29 0x97854959584a298126220e749312ae4e41448515a4bc6d8211261ecab23e1c4a188f143126639710a29020832c222874a865143646925e5bd3104c5732aeb08e21b2498a198e6585f8c71b227c4091f48c286658b92ec2dc2a45c9023a4eb0cf26250ca992318e2b43d94517e2147592215b2fc5c85f9561442d87712631c6c816e549834c4969390a2604b790f23e3aca299605fb4e0ecb728631d7112271a2e16a20e678a70f622d510cb0d724e43c3192b4bca285ab0246c115230af54c3d8e31d62e408115a8b9732ba54c429070e26d91b1461566b8e312f2e47598e19e1988b9451ae48c7591b15a156638d224622e9390f14433c2bd175c406104550ca989d45c638659c628c45d475848f803b02544839230660665c8692dc990989962bc45cad1065445f8bb0fa2d41fca315141c8da260564e329e52c50d450ee29c439960418e32dc4526ca987192f1369589d0c72fc2dcaf2462b5171462e448c9f1162624989ca2641c759a211733c4e8b915a46c5185f517114718d70b92eca88d117e1ae344b586620e4f8e940c11e4c82265693926444cd131c5484e5172e431caf1171a25f8569b62ec0994e4b940c2064cc55875342644489712a232c4592d44c5d94f23e5185f91346c31c8d8af1d6274538a943c33c45cab3125d45795318e2e491ab218e2ec9394f26250d2f12f2dce7)))
(k 9 27 0x4cc122a2a164ac5149ba063acf3027a8a9f865a5e1969381ec349e62ed2319a31c2a240c408a99a2a28488d25fc97913152678688b92ae1a45f8351763a4248ab19eb685f92f2461a281a6204c9a22a49d1811224089190b28e688cf19aae8911162ac5daa22a2b681449913a344cb02a4853cc54cb94c42e52f0812242485d39c574544e710b1d2408752e210b19e4cc8155cb09272625b8af06592f09a214918bb19ea896115e5b45493136c0f3176988cb0f64e92f20636c858e713231cb08b932213a32c74b021e6688a9ada0e42047515e8b83024c902d08798d126e32c8b8791022a4e293324e4c49784188791739c5390310f3cc4485f9223342650b18e2623c893b1222ec0885a0e4284c9451e6684b89812ba224738b7102348993cc7192f30259c839271761a46394704248c8b8a91561e4e29313125c8a894512445c33cb89812bc598b524e116758bb19a2a25b84c840b02859d2302544a284899a2ec63848b8a4c45c9b69e8ce83cc2ad17151302858a8a8a659530a99222ac838a8ace2bcbc99e4c8b898131c514891c60ba60433d5131624cb783b072134548e32f21ce2dc578a922e4bc59b3a16e639a210b39c4c9722a24f4bca621792a651c911ce1f41e4b909a2258903e881544bc99d09a2245f91718e1e42089215211328acd8f35e5614b439d21))
(br 121
(k 8 23 0x85152408b51c605a28e25e16d172164882d4912ac49c628812a4cb0812e4274629660ab2049f0e328c39c8596e0c52ac5a8b316e24c8189708142d510b90b90fe488b593e60445ceb0c60fa478b71665c4db05452f26e75a1e0930c521cb516628c594510971a42cc9b2e22dccf09784ea8e27c739232a64b44385b1724895e0e72e4bc8b310e5bc9e82cd2740caf90b1531b65ac85a6e2a21ce24d5d44c2dc13ca19729582cca18e75752304f9722cd2f0770ae97226c4387929244cc519624c2c8890d6244eb0ae9ce22e938b7126a282ba89956102758fe26e32cb291343c43c2e52f38c28e5c93d15627caf304b714e21c29e5b9260ea4884ac91a864d93728a1dc969030b232c32c5ba4e1027588f02e52f0fa26c8994525a8783595d42cc687b2cc1f57908f16e2e84984b9d62dc1d4b90b7214a48ca14b24e0b4b33025947188128e21c3f8a3274594a911333cd1)
(k 9 34 0xb42da43d2f01fcab1b65c88f1de08a758830b625e3ba2e1ec5149f196608628cb2a410a8b8cb08baba49c659234bdb10524ab3066d99d28a1ec4f84daae66841d2f0ee4b4a393316a5d4a2897a2e25e658b32f248822e658930b6488b333c19631466a2ec08678a18cf32c6905b92545c2a4cd5c40c12a624cdb41c759812e62cc659452aea886589195f28e5acbf93f16a38ca194f19e0f66586936ca98ef166818628b31521025aa2604fcab2e49ea7e65c3c937152668970c628cca98316657cc12e219ac0840a5a05a2e42e4c131c4b463a261725449f0594c1136428820c72ca609221023b8690c107f244978b714629c4b96516650c24466a9e182b089d11331c1064894316643d450ab56c2cc410962263485f10e658409de172a48c09070c7182ca862abe4944493d14b182a285c85ca5e2249e98124a8b9712ba16ea889715218e348cd1966d84d8ab14631c598cd2a6584ca8b7292544cf06b0609b64fc9192b2ae4b4a29722a43044b8b331436ca313a54c748cf40d0b06089f45c38d2726e5e4a890716610709e4b42e4d796f08653c2e8a355cae96e0b44f8651665243b8cb0cd31c5493742ca289113a44c8187b1d668849443d2f36c4acb71a228c598e320628691891aa21d22751312f41caf10311324440ccd24e12426c48952196d89a10c5544518195130972444d97f2ca51c8b88111e334538599d668827a85a4a48c3ad2f07d36c3449798d3422ad172ca24a628492e422624cd115636c4b90312f33c548cd0d145caf15d19a58cb59752de5b45454512555c2e82d0b95242e5650b94fc14342c59a6e818af089b2a55c81a461454cd0f14532c32a9b92354c3353d25628e9392f12f24a44da70a294e50c978a79b632c918669261572ad130871d66389e95e0855748945cc110b06299a216a9b66286238b2afe51c2049b1962bc5452f10b4f44e9272dce7))))))))
(br 146
(br 133
(br 148
(br 117
(k 8 30 0x23c2ac278f21664296e1b29188313550cc11161de518548fe2864b82ccb760450ca70ab1025d8599934f44486c93a16e5a8304b733450cc70438a72ac6394352416e6c8558c7524b093e04f8d23054935c10a4f4b8aae45d130c12345241d24dad64bc365570234388991b6a0966a78749462a2aa8a88e95742823e9521b6cb82cca2a8628d7114f05b9664d8a912f28c919820b31a53d0d70d7305611430c13bc891511821825994e2c25153304fade48cab83fa9e8985b8970965fc519371024cc4f92328644c8b9725e8d109996e224418a310e1a24c8a726e44c468cd17679823d4f15622c8988712e27c4e8c70c1204668214c110e2044e8b53441a2a794e1664d9790d12269e8608a7226604aa9122865445446154b22e5656f2265c8608c71352cc6d8cd17a2ec2e4a74dc3f9ce0833bc4b987326106a196f26e28c688539ce3cd3b)
(br 107
(k 8 28 0xbb0c29769d96232c458d923c5987f27a22c5389b15a1e4389431825a8999521524682e8b11042ec4b0ab26412e6cad60a195244d811664cc4c841292654534b59621c4205452c25445ac5acb131e574d0825aa2504b09b20672045b0551d29a99e1520bb204cb2c21026c8c11f433ca28b19772aa2d49b1769185698e1562c4cd0b113212c9197215a1a46c8c71361366089a8ca4f85484788b13a27cca8659362b4aa93d2665742b4811a46383d99a2c65c8712a2584a29b62c61b6182b18e90c148c9d9131f4588b7972172304a915150c3659903e8329662ac548811362e49187f3646d9b10b30b336423d131bd48c5c88116336d5708f1d22645896a0db2c425c5249b58d0f04122663b0201e30a918368a18e21f457c568990e23648117448d5118530409ea589710c364ab0ab524182218816841d24092334212e6093d44c22cb90279826ecc388117222cdb5142ac468c109f1f45c8a94ccbd)
(br 137
(k 8 25 0x1230598bb342264bd5141c8514cf39c5c8c7143304654d10bb19e9583049b17257caa8f32fa2acc795d214659610a94cc3453d010e4c87226ce712e32c548ef1762a2798548ba2a267843b0212e21c3c981152468678fa24658ab22d639ccd17a5c93d3222c42f8e91521ec09ea28972be50c6c9823bcb08d10bd33c39c830d93ec364f305e99ea885e94629e50c548d119a2e47989f19e564bb0e90c155c365811525846895132c51474899162584a896714548caa94d4ac1ec2be6c99e20c4f8e718d2e533204166439792ce17a2344e87f116344b19672aaa78a32464ac668bb19617a999434d416233c798a91f622c5190258427cab07d4cc2ad4b0cb63c204c708110e7783054b4d43a45893515250c6594f3353b)
(k 9 31 0xa7ade5e4aa9772964bd5122e4ac4bd0f1525f4ea9bd161634d085995525650cb3a821a4d917d31e5dc87961256c08fb2dc4f825cc115f50cc695527a5f4d88713025045889b14f20453cf30b3344564a339c34a50c8530225cca9611e62a45894e12f2ae43cb72662c4548630b32ac43ca32f43cc9982f4b72a246c998c12cc5190f13eb58504a90bd14e4289b0861022243a961146ac89f36c2ac4f8971a223c9796b2362c4799761ce60428cd92de638998ab09621ca595f10615628c7508a14425c639321563486313e2c40a72154f36c36cbb1e63ed630e705688f0a2a78348993045889f36c798ac9b231c55a920d620c4ccfb15750c9592f4ec5bc878bb05a9187985584d97a3ec418a72045994908b0f32cc6d9622ec38252ce709b524a793b304102a79491762ac6d82cd6f39c5eb423022f45888b98236db109191718243cb718e39c6d8f34ac16639c478c20c4208890e255ca49230a22042298d16a564ca8c109736551514b90cb26e4cc9a8043184a932c32ce912e2acc394b10a296a889d94b304b70cb12e22c4e94530229c599b631c18e2dd5716645c168bb2e42ac748d127c1de5d96213216e4d87b1162ccbf8b92964dc978bb0e92ac5889f3cc0ad4ecef31e36c799612a22ac3589b1662a49599e0b89365447988314159c95a8616729d33143304468c08fa164544958d64d43ccd10a7a669b85699628633d3b39c33c50c6892b2149e8ad15263c7794548ccd))))
(br 116
(br 94
(k 9 26 0x29212328eb8a8a1a45f45d1474ec938558c12a275834b120eb515a90a29ae1ae208ab24e4f4a793b1d63166097d53451495a6e0b31c45097217249c4b8c10ce1ec3694f1561844696e1f45449b8b14d44082047597267c9183bcd70b92cc7d8cb286a78349de57c799630b632c5d8b51464d86b84d9723f84099e1768186b91ec085ca761ae5bc75a4e28e162264d727632c5b8510b12e42689198a24675a8a1ae684c48a335250c3ecb913b1d655c9190328ac086bac629e268a2a4e3e849cb38fb514aa8b918553ca1aa20b335cb79272a251cca8f31462fa7596728648d370be8452923f9631de2ac9d8b925e958b187595714b58c818cf0e22645ab021329d875a6e166939511829ea821762d43ad451122345391314627ca8857cd75c4a68a08b31ae4bcab0eb12c5044f8eb4ec3ad6b17d2dc204a0a4e1ae21c5b91723c2cc102be96e35c388428b35046289f2a20fe509721b2314a1933226224205452a23e8a787d4d521)
(k 9 30 0x8193712227c798a724e5f46b91b07d33c30a2dc20c9b0c13bc9595f3645d851a762742accd083136658ab99e16e938268c50fb1dc9f0ab0ab2ec4f8c135c26c658d740d410669565085b8668b32ac998a311e2428985b8a313e2cceb13b156799990cd24e9b855a0624449d4906135c2ad51142089956a892111228c4f8651522dca4a6a29c32c4793b1d64dc819271ae524c10d70ab334939031663cca495d2aa29c508911128d91a0cb2dc32c44c8199a364508912ac318790a129c478ef0ab2cc21c3191320629c488a149ca48a08b724e4ccae99931643c539372922449d86511227c509513ac504919ae0cd2ac6b933042284599512d649c3c9134d43ac898479ae5a85b8d710a544819591425c8418a71961969b84f9562cc25e6c9d624e4dc8f13518c3c8c794b19a605131032e4f314924e2e42accd206282658919471726b8a71492d45089146c9905d26d7d44c1dcb90c21c433c911476b42e44513e28c2685d3640ca6caa21525586d11a2d42dcc117629c49cc511210eab8628a099e9d8478b924e508565134d409f314b32768189dae23023642ac650da1c44688135215426c1849d1321b44689f2ba292a58a955c489350bb1b2a88c10bb4ec5c4a10490ca57c4c87f13e2750314e302176a28912a22acb505128e48cb935cb1))
(br 108
(br 94
(k 8 24 0xc4844aa217251d611de0c6605352ac5449f05d23c4cd3b15128c9108f24e6784482ea92a28184429224c8558b905d23c458f31462a46785ca762a2938992c410a4ec912c66385c8ba9ae3883ad23644684be8b130428c288391f429a6b9021a41ae4d94f15a21c758a3a862e4d08e71332ac53ca31e65ac3ac1aebe8ba59820a6a908979330eb12126ca792b28a31c548990a2133286908ef0f2408c1534ae9350656445f4968a91324d4a5ac21f49d96e30226e1666ba8a28a18c818d72e42cc9114f2a45885bd4f28c4bc59923122122a29560eb53c6b8ef5242ac5b8ef2061de9188132e3ec9b0d757c2cce70ab1724f8a184084b1ae584488b12e48f0b30ab292438eb0593cc2ccd749c35cb08ab2ae6aca790324e3cc5194958c58c599352862dc2c8f3146678a288531c33c558b718a53c7789f1829da8224223c679572763ecaf94b25a48cc895d1455844d54f0913bd13)
(br 88
(k 8 26 0x9d35c9386ba8e1725b8a4a364dc102a88b35142053b0d748c2e80fcb32c6204a29551f650cc89230b95e448c3288f1025e4a39ae16eca8ca9453041aebe8772aa5a8bc8b714622d3b0baa085b85ba4e28cca93b344898166274cf49c4882983c96e7989b0b650c3b8632264ac4893720e3a97245c2cc4e8d126e3bd031f617207f2e49d22c33c5f5271223d85c8b728c49c89a761e61723295612e1d477845c972dc3d95d15233d8b0919662dcc10cf2d44dc5d56424e4c8c110e554409792ba4dc2ad5116a1a49095915144c458a31a22dd35)
(k 9 35 0x4b89e2841ac4b9223bcab11333c33cc70f31d64f8b72361d632c1d6628af972194318c12ce41c39c6589d12e41c832561724d8fb2c648caa9435043045c8c524432ca108f14132c9587120e2254d0c53bc08f3ac7d92b20e58d412263bc4d9461f468823c3cceb15648c778670fe49c25c4790a6445a89f13a03f3cd6108734426ca30452a465a824ccb71591366386594116e6790219e32c448791062d44b8a30eb27443a9204099e6588f13665432c4798a284638b913e1c44290715a304d702cc2cd2733c628c12444f8a0860956a282ad414ec5189a98e0ad35c5f14139c2aceb03a9024d8b193b10e1ce99a8e1ce348548fa282344166a08a115a2d4ae87d49ca293b3cc30aa084d99e1e46887d1ce918304314eb51432dbd15a6b4cb8790c560421d892566a49a87114233c688c72dc5bd1311319e23ccb26e5144e88105248c1887f07214c3c87d0a2104911161562042287d21e48c9b04b9969589f14939c1564789f1ce6290704b15d4dc9188b316688ef0ab1de6388994116a34844d272fe5bc3493526e5143385f10e2cc2590f16a27c638ef304544a30ada9622ea296e13659cbd9b533a604ba95d2ae544878ef1ce33c44d6f28662d4f1750a496648d6f29a25c1dc418411362244091330661c4294d12eb08a30fe27c5bcc118539c115450b72d4304598910fe284ab08f1ec2ad173ac2dc558cf1a231d3b56499)))
(br 84
(k 5 16 0x13b4ecd716eab83ea4e6641fcb914618d11a428772763cc4e9d64b45a89150449ccf13d2f4c4913)
(br 144
(k 9 36 0x5642e4b70a198228c959ce29e50c5197d23631cbc9452c6cc8cb19e35cc48f313a0ba1dc688871de5aca38c114928a51c999431461a44b88718273862b3a2fa5143d8ab1365bc284cf1825d9170cf2668985c9491ce345810be9451365daae17644d2d11746c5e4282b79452faa48a135c156738d70d71a46786d8d75f42e52d1a2284898c21472b25c8569ae30435ccf4ec33c9d84d97635d712c435c628a3136274968fa25a6049d9d625a2dc738ab1e627485087879a2e22ea79751ae514508a71f643c4f88932a2b4cea862aabe98f2664bd9911749c0e42513d524555512c25c89e94362450489a5a144515710c49361662fa6b88725aa49510b9504998a30beb124b4aa95144c44d712c4172b39a92ea29cc789714343cb58bb32a5bc4f8adb6a644aa96118a54460ca09432ea29cc89332a22254f3125c4eb1a109b504a29610695f4388bb16a1423c83491231c289711043525f4b918a2247d19528a6097a16213623ce72ae2dc65858a76156a08ad09b60439d990b2113534690a32841e49d08f3445e8a08fa2f26391b14d3ac8d05593b49c739a931e55c5e98118e0872ac4e8bb17a1f4568558d231c53cc144c564d123615939cc48bd3ad35)
(k 9 43 0xfe5b840c6589f1ce3a845304a285d179534c48aa9e618228cb509b0d24889d0c12346b8cf5042ec33c204e70d140c2258b0b729c4b88d564544c4a9a1729d91b13a44c488d7156514bc9620b119639c538593047999d10a4b46798912439c29ecc97910349c519630b955cc10c126c3e8818e7634188a0848d955649387f2e4bc8fb39c478ab1de0972cd032c636c3e8ad16a3ad510599ce3b816e5caa296817ce71e629c7792205b93d5644f98d1166a4759722243b89d23658c2e52d20657456b021412dc4b8690e21f46295d0ee2244e92d3022b45399a068aae4f55925a6385699e0d12dc6791b1222acb10b72b22b4668b11595bc6787598e62c31c9394f5342e59d2c65758915915a62c3453715631ccb0692460c54510335c13d130ab0c1564678f33121465b8b14ec3093207215640ca28771063cc518558d23146b49f1b62c4b919e0b2658610920c4468d75f42ae5146898125a29a759324ecc486691244d710f212716f2fa46c519ce3bcb1857c919625d9a24ec3e8eb14e24e6d8589ae1aeb8852cc12ba58c428bb2fa1749d98e33c5595128aa48334b118e2dc898912fa274a1068ab22b2738a896219a4e9a92fa1f48186909966455855875a36a489eaf231c27cd70f24ec89a6a135244638c1176154a38b72b22e4be9550ab103264938a31a216e9d9450ee1826584c92262436d4909a1829a8489e64b44e8cf0c22922e43092d19e2144e892175410f32244f47958435c655490e24ecbd))))))
(br 139
(br 94
(k 9 31 0x6b541141314611031e6509430db39c1a49f1411d43143111208a5044e450847a265541690e1046947d15924426d03145584504a928660850ac610eda81e6a299134aac879b02244b10af08914e23c4889b15e264ef102272639612065ec5b1453023899503e9132061c448b4232cca9b527a9a94d0b09824d45c844cbf11339c23d272be0c46393b19e3023ccaf07d0b09565c88921444c410cf264684b1073a2631458b2214e758af9232dc206478c716e29ca187d305590b70c538c7d91f15e39ca185598e33c38cbf0ab17e81a821c4d90a592b23e918a78799d63ec3097246c31c5b95f11e53ca1a7211a538bf19e1e65782fd5958c14b3bc8fa463d8cb0ef12d3ecad92b27e33c5f9434ec46c3ccb949c142112638af172ac87118a898558bf2c42e5033a456457821d89224568c72843c8c51474e44689f159684286479621c4b08be85a32a17658a9a2b22e8658ad4d42be449d215631cb08e92bc66c738823422847d44c11e898ad10a5c839cab18e156758a719e1c44f8b7364a091b0a09723a4564bf1963648f851cb11b21ec898e91962ed432c2147564a111a0ab3ad352367983588b16a3ac5d8c717e504388cb0f623c49cd922627c26cb704f936a1853a6a2342c426d591b244c469821d60fa26d276243645c9434ece348436c1fc7798215f304204ef0c2624c884d8cf09b2ecb10460cf52c9e952152305390694d41c4264811f5130ab14e6c81fc810bf1ce31c4f8db26c538b72e40bf2c45c8c10468991b16e2ec258408fa36d4314f0cf1763ec608ab0462e5130fa4f44e491afa66448ceb1391848795e0fe48d4114f28623cb98b715636c5dcac9a927e609890b958c56438a7216ea292f13e28658c5da82176589c617261c38830a263043ad2f1135cca08af58529)
(br 88
(k 9 26 0x3344b89d1122e4d115222cd48771f61a48f87d9430c65147185153946cd4a6219a55854922304152918cf2bc20c5fa0616f4c4aca260ad2364ac5b93933ca191f14e1c4508d11f638c20cb91826c89186ca262d44384197222c608a717e46ca1863206748ac93b2364e48f8891b250c2dcaf15644d2105796e3ec8d8ab4a450c5caae43d590cd5c49a9411315144b8b51392b4314b70c1aae5343885f1124aca18a916e6089c97617293866a763123058d18921e8d85ca3e17290840d3133c29d2915714b08653cb1a5211e318a719e484af36c49c558b92360ad36c8f89f226a189114e40c5a8830bb2b2678479b227246caf83917649c9a97e1726289196b26a4ec9591319e2b4d11591f636d2110323617e898fb08f2bc5d8cd0fb36cc139c26c5b92b23638c55866a7217e5d89c8af2de52c9091b15617eaf84d9292ece70bf2a415e6693936c2bc4ac9b1dc4c4c5a060b93352713117e4e52d12d09b2fc1ed1f25639c418a71c62dcd10992de5085c5391315644392b2de2244c98a1364e4548b51224b44b45f98a74820d1b1c627c898911ce2ac2e8b50b61fc5487b364f3)
(br 148
(k 9 28 0x58cdb0c09722a4ce9b65c4ab95e4c452c6093f2ae6588d0af48c2dd5950c50c6da362627d82bd231f632cab0b9364141136262578d229c56959131234b70af1744099b0db264832ee2464f8c492f0cd50c5c8ab96e12e6c97713e7186d94d0e35ccb396f2e21ecae9232ee27cb18fb47c2dc1828f9572f6a68452fa2ac6885d1de23465855936a28958ef0d938c6698913f32c9a8e91a220c48d1f3ac32c43cb713f0da564a590f2e42c65854b176564af1591969c865865899256204b087114e5b8890b72e48f8db13e282668d13ac1d66c85d31e36c558bf11a16e65a8a1d62bc43ccd2722148d9451a22ec4f936798b088113e89853cb709893644ca92c23442bc5bab215e9a8899025142a4cd1de678132638ab29a2ec4e89721ec093914e2b42864d8bf1063f87d913304b884d88314e46cd109199a468898bb15657ca795e15750c4d98f29e4fd310fb226758af91b1d62e8a19b208150cf304d863a862b4b917625c50caf14e2ac2ad311d66d8608cb14e334918f313a60432cd14d4e7)
(br 154
(k 8 31 0x1d66c9270fa3a8604a14e41d4c13520a12dd314e46c8670f64c49089f18e50c3b94f112246738bf19640c585830eb38c9eab227232d130958559963a8e31d636c5f9e60eb2b221c8d96a2e8ad0c118e4fc8f9810fa40cb89130f315e658db26436458c899562fc568db17640c8d99e03bccf2ac538fb1d61e4448ea3cc4692215666830469122194508ac9321d66c8bf0cf46ce90d918a3ac3c86913a1c4449b1322284b887d19a4c46d85f9d2548468910c739c9c8990b72bc32ccf3440c5196439e625e5b8911762fcb88ac8bf30231c908bb5042dce915a4c42fc7495219618e748fa2062b47499e1d22ac6799a0cd2dc5689f18e584658a91d23ac4c51330481)
(br 172
(k 9 32 0x7498240c719450ea09ac085585c8479822d4b707527c2e4759e61b22d85c9363344e83654b3622e4ab88d25a40c5a8bf3a4314af13b19a67a8213a3bc4d8c515e2d42e87509d3a47193d0d93cc910f21e639c4d93d19e2bc3c9a229c19a3ac469030b93cc9693d0d2a08412e2172988c11a25481722a4ba8850c648ca1903504a39a116a2bc3a9821e4db0c54e4448a10609b61b608a608f30fa2d4a292f35a629630c52dcb08628ba2447189392d0e90e3304c50c118c55d2313d7142e8f328611eb1a8218e2bc26cb73442dc6d91a10663c5056311632c799e63ec7790f24e0c42488b0fe1e45a8a710238c658ab26c0c92d2061a22d9131224f42e4db1d41b6608d11c64bc3cc870a250c2e9631de20489018a54afaa090f3425c4469452c21d47393a0b6a6866854a2667841818cbb94129e2a45b869127514cb14539c559e627c688419823bc9d9631f648c818504eb1a23049d8fb24643c4f9c61568982acaf33c44cc73649903a972364318b514e274798af19e1e4448d122628521)
(k 9 31 0xc118a468911120cb29e9891319a40c44849d213cc2dd7d16a304e927a6845c8d92c209a13b2dc4393f13b58c4ec830b749c4eceb0ab46ce92c2514488658813447181d25b8c549c2758111631ca18bf15e3ec989233642bc608ab2863342ace90e22fc3a49b0d92141a4bb0cf2a42bcd14e43ac2a4fb1c62ac9f0d940c1b275ab65b9272be50c32d5508f4e4265610b718a5491b0748af314ab0e21564896309928a7185b97724e69caa8490b657c3f8af2c66692313e3443a53117e2ecf30fb1e63643cceb2723442e8bb16a15e67a42062a7629a96871a3e2764b84c8851f41a49f1522bc22c9d1e65b8ca97e1323b8718e91772acaf8eb1f615c639b240c5d972a08908cf5ac1329c8314a2a82282758cd15e23e3f9711554e4234bb304304468ae1d63d82e4c1132978428a925e6544087d16a2b4669711843c89d026d9119a234458b515e25c4ea821743c9a14c4c48891426d82ae53c93afa654668d131212eaa95f08150c578cc9b66b4a6850c8126d410f22fa9c8a08d11b2315030b518a3345d0d15c489931112284b59ce0b90968af0ab4ec758559ce5c89113a2d4658638c8b02244d92641365b90e1813645d8972fa3ccba98913a9084c89b33c46a821393124cae244c6d93111228475))))))
(br 115
(br 129
(k 7 22 0x1355251b3321f44c4d91432e448c9b15f2644d4668b92824fd8107da36bb8bd1314e449d7d09395f5044c57151426aaf93b21c5794f13544c4c52f0cd226a889893910e504a2a6e4ed2317a364be89789f17e264a09722a26798f2fe53c48c9d2be50c9a86c95649d59)
(br 160
(k 5 13 0x16e57c5e8cb18e3149e9732424d44f5431461468f92b)
(br 135
(k 9 25 0xa48db14e564cc97d15e1362b2599310b12bc358a718a36cb919e32c518a29821455242dd590b246889171284638758af26434aa3aa233c2885b90221c2e47f0b97142e57d5642e8c70b9524a78710eb2346685ca621d4d106c8cd142ac8b91624e8688639b29a8538d91a236c608811725f44c91328e21c5ea3626a1b22c4bd29214525d59030962a68870c72bc5eca394f1d621c51d132e43ad2f2560b33ac8f8a719e32c9593d18e28e8994f18a5c4c489d1a2284bc9312152112b13e1f43591f26619a2e4a78a336c9a8a719e1ec1465896617a4582ccbd3ac4ac75844c3a8b12ccb393328e5154b0b30e26d84290664c2dc9713333436d5f0fe46c519821824ac304b331c2e4f30468fa658658cd1664d444c871d62d41d45bceb3042cc3a95e0993acc18c12663cc518b32e42a25c8e215126c758c751431c679bb166274388a290ecc826cb909b32c5191b0e22bcb73443cc48ceb1321f45e93509912e608b7a261fc638cf1570b75643e95e0ea2dc9aa621364d56723616e26d5f36529)
(br 151
(k 0 0 0x0)
(br 164
(k 2 2 0x4d49191f)
(br 144
(k 7 30 0x2c42e8cc9364ccc09752ce62c4e9571961ec49c8f09b57c5194318eac93d2a20ab2c54d14d1d412eacae2a386c8c22bed48be95929a9d8588be9a92de4485923426c5788f0babc8ac9272362b2478750c553c315571273ccc88fb2aa9c84093d1b218e5f46c9393045f4b114d46c2fd311593443449d0ab14f2842fd1b0ba5f47d4d44ec36a5e93d04dab24f4629b24c49c9712f2a385d1a26244e8a121513)
(k 9 32 0x28e0d12624ac4789d18e1a25ca8e6646c86c8c12f4304574c295f2862fc4d88f0992e4348608b92ce1c85e4d95442ac579a52ce62cb10c74ac0e571145234172229a217e4ea8e27698893951132a6ab20bf19e32c6394313a1f45e85510e23462ab22b2989020468998fea889d13629658ab2574b31361fcca8bf15e2d4568b90ea334589a20bac79910b12f2534ccb02182d082ea622664ed713121c422c688588af17409d670f2664608608bd3ac4e8b39b213e26c3918563c50c690c717e544cd1671f42c46094f2864c46887109b2bcab88f17e5c84d8b11c75445f88f1161f4639815754703face9586088d3021f45789b0bf2c46385c8b317e47c3a8b1344388cd5ec18c3f92b31e154ae8cf19a1792e49b13d2ac3ac8d0cd5542e5310c15c43ec519432c418ea290e544814a51309625263c8f96e36c4a42f421cf3142644b8862a62234364b114f28cd893319a0ad364c708732c6887589146c4e5550af15a2045a8ab0d222c5e89f1622b251834a6214b304559d619ac08a595f15e6ca521b231cfb0d91823457d0810a3234489391423ea261b2236c087514247c9f9270fa2444693a4dd350ac862972182588aca8a65cc482bcd128c668cf09931c31cd90579a227c3faf61222e4bf1592042fc4e4564af2e46097123e534bd13a0bd31c6ca6a1512ae565432e617e4f428c57aaebd93b18b51c344a3b0a4ac1823456f0feb38a18bf09b344c715113b59ccf04f8af27abd9670b62de7d93b2565c8a89475744c4b388328a5cc4d8fb1514ac6393b67c50c3ad4b13a4ad3504d9975ed8f1432a28fa52898db1762dd23)))))))
(br 121
(br 131
(k 8 34 0x13f32d2723e33caf87711655448903256a08a314e04096e47d413ac614af0b5534d909d4845d8ad17e44c668db1560eb3646688f9a24acae961152132ac9393166744d8ab2062bc50972282a484d88b25a2465d85ca3e28c3d92b10333c5385ca7602791e29c4b8990fe1ec959b2274af2aa2ac2e4db1512fc54850453972af8478d9072344be95f2764acaaa2614933c9105d9a26696219649c75955176534668938b91223ac5b8a719647caa9a22fc6d8ab2c2bd84ec99026c7189f1726c8719966a4488a95046da7e5745d8bf15e33c558a11621728192f3140b7484b90a0962172a689918a9394f0b9624624a3a2612717215e3e96e47caf8ac941314359132464bc3d8cf14e6c83291f1c64dccea762f6488908d92b2156a08912aa7580d6ac92f0f6204a48a716350443ceb0e24dc679b22aca912109f3ac979425e84f93b0a14849c8bd15e525350688cd6249c87d17a18a2bc4ea822a48d)
(br 129
(k 7 27 0x1310504b95442fca8a6226e5485fabe9196113146ca182e49ba9a4bd311522042f89d14265523332584538bb23662846cb149c564d90cd24e67818aac96119e598812e2334991960b92b24cc3ea6e2d43f89719e21c418a719650c4c898a3e6d8ac85d1021fc5394f3121525f8bb19e47c6d98b2c22469794d2e25e8518c4a36364bd94324e9d891858abe32ca197111a4bca693b5f449c55895a362b45e93913a584a7a6a3164ecaf)
(br 160
(k 0 0 0x0)
(br 137
(k 9 25 0x1d215e50caa8b193e5440e2a89d29496106891a2bc4c4a918a9c832ce92ac4ed5925a1d227ca11b214b286949350d12341dc6795a26a508e31462ec5f85148d2ac47c48d2927c284748a95cc9685f89918a32c988af99e5346ca76cd85989f11a4a47506893e11a67a422b243c9f95124e314af97d0ee534508af2e426c2ad351524ec4c9611423649184688f1362fc810e92e44ec9128e5e83354d2c25f45ac2ad472aa4f49d91f28a50d29123176a88912720694a4988bd2fa5c8a10bd2a24845c89126248d5903493220c9d8a908a57c2b8911422f457cab1462bc5c8b32466c85590f2ea6849e8751322f4ac9612a22445082fd2948cbe8349612526c86ca722fa33d214d45642a5291c62b24c8b9345890e306795e2e9450cf2442f4b52f62e92b272484a292d23e5f8a39160baaf8870650e447cd11472741753b1472528d8c514d18a5583146c92951cb913114733ccd0579291741c88d0b92843892d23e4ec4c4a92ec19e5e4890d22ac5f8cd1222a45c8a68bb4c44853b0cf3a44ed2904899e2aca39b24085e9592cc2cc68898a8a2e29c8579b22a2488bd0c53a42727498b1b221ccf13917238d7d0489c66685f8bb15147ca38e92564ed2948cb1)
(k 9 33 0x1592c447d292dc358772e4489913645184da7e1b2a48a7026cb15643187f152174b32c25c411f2e5292fc544c505732c468db19e1ec1475c4cf2961225f89714d47cac88513a292578a115a364564b91472dc5387d2c217b26c09b53cd92dc25d890fe5c42fc850f666c8f85799e46c468814a426c5c9b614d14f3a49b2b65843a937286314af8a712265a6204ba5229c488a12c227c9b93d1b65c90e2b2162a696b1b61f4438cb17a9086588d0b13152f04da422fc2e51f19e4b42c57125232c43a8a12915229c7b15a2145f8cb16e664af854856cd92dcb911a1624392f122688584cb31e5749f8db33627ca28c519e1ec979231623449912f19e314be95d2de2fc9b91b1a2204438bd4d41a23288f92d1366bc4494b2c4a48579591ec1232b24fc978870fe25c469371724a4b32c48f88928e2fc428cb13c5349490228427d3514915e3481c93225a2845799e16248840981129234e91290aaa528f89b26e32ca488d26a1ecc292d0fa1624c9b6057a524cac26685b8bd16621c4f84f9022b44e8bf0bd2a43a847cbf2e46283da6a1b22e48f9432b62b4438c517a3482dc629021054d0bd0af2e4710b952419a5649928a56c96ac20cb4d45e92209b27c6c92f2c2244568c5196988949b617e2e49788f14e32c438db13a9085b84a4cb3a4568c52b6264a892128a2448d05997a3642f4cb28426a4dc96ab253cc09452424c4948264b35444d8a11465c4668ad16a15cb592328e2043d8bf344eb)))))
(br 109
(k 9 36 0x2a426d8925e35ccb162162668870ea26419654a9e214638604a695525e3897a9489487710a31c6585797a4bc9eb5229e4481fcb12625c8204b93ac96858a8a1552e24f4aeb125e44f9771d648c4492d28acc8668b933a4bcd09992e21969892d28a21c7598926aac85793128a5f4b88750af4d4758c097a4b4638cb2dc4683129492f112668b929e2d43e97d0ea12e2a4bd26a21c2649f0e3234bb898a8a14475857c9587b4a42c5352665ecd719631d490b11366642c52f3140d74a44486b95e5888d1962155119b1ae20c5a8a310e27c5b87531a66418c1525796215e0d2588b529a3343e9354a4628b70a6996408ac89f1d5310a91ae8f85b90a252a78b893209f1d45884f1c625c2c88911aa881d46299b0ee35ca797752c428cd1025c85797a17b4a4979d617a262afa8a6082bc6097b16e5449884d0b62242ba521d42bcb904c57b26e51cc296726ad28b92924acc49995640f6b19d132a21c208711462cca488517427ceb29e514bb87725ab089a8a9136564a114f1ae2e475a42878a09352ae5aca79452c60a935c55973142224a48a49722aeac89197a53c3a8b130435d890a33ac58d4d136335070918668a4972af97f31e47ca093f19e1c69394f41c75a721410e3a7238c589b11d6608891420c71822f4b9564c497b0c12a497860a9213e66866a6a838cf29a5c4579292624853b058a623049394f0c54ec438cb19e1f428a18cb119e21caf97d33226c3a89920e5549e9ae182b08578608b935c4d9610fa21d4909ba4657c4f53528a17235d390991844e8cf196a084d88d91f304c495f24e29e9a96128a17c2c88913221d4d0e3236144468a4a761c646d413121b43f9451792e433d590b25843488913241ccd1452762726b92726a5e84c45e97f2865355907f504a78e324e584a2aa22622ae47ccd19e57c4f563132514be9072c22f49d9274bd03)
(k 9 29 0x25214548c4fd352c2598a89960ee25d2f083204519ae51cac82fd2908d46c4e8a92c44287b16e584b312928c639370a32049f8518e91ae65854a8e28426e94a6a32e4a52f1231d5310a291b48c3653512f4dcb995921c29a749292c26682cc8d9452969487525e4acbe89910e24452d3534425a4f874874a5a10e6c935316152488cd0992bcb10a913b3a48d0a311a6889c89f2626384f8a29622a4489512f420443c1949b26a156408bb11e4ac519521462a4bd0a922423c0f4549362344b89d10628c7113113a6c84f87b2e24e4a288911a5684099a1961026c96a09f204208cd0d24c85143e95926a5e88154407f32c7b26a0fe5e97d2e6544a792b5841ec2cc8d34426d39152578810a32ac3d85491246c5f8ad11e11e204d713e1ae2fc38a761b24384d87b11e534a894310e3a4318c22865644688731623c574a6ace224a28bf1ae4ecbd0ac9462a4b306b89b2f4579760e925c3a4bb29646c5bd2b1322ac2f8af9122fc568a912323d7309b334b14a5130a2a4620c628b726a5843d88b12f2bc5d8ab19a2350709b5040b158ca8889132919411314ec3e8872ee53c28291a8a0316a491b2c53148d712b22f49c8af2c244d030b3484176485072664c47494b2862cd27))))))
(br 129
(k 0 0 0x0)
(br 72
(k 0 0 0x0)
(br 144
(br 133
(br 147
(k 9 27 0x25244c5d89f0bd504a98be92f29e564a99791a2654758d94fc5094716228e32456a921966d8a3ad619d44cf30d11535042754922653c5f53341c4fc4fd4129e95aaa5249185f5072ac688b79d258416e6c93a1d65c9470b956c5254f10227e2d4a38d1266ce8a487597a4286ba761496152b0b3256136588b91e66747588116a585591492b236c438d116e3ad2916d16f2f4ac92932c2767d8418d11f654c918b3364458eb2948b81026a4c4b3a5e85e9d2564b688d32248caf85e94a344588cf44d4d0959531725bc60879a2645c75a9a2046489fad67386c8b92922d6ac92f11a5e4569611d215941c9594e2566494f0bd0cf2ce89a5216a16a564e75342de958830f32f2a98d72f648c48d8f306a08a98f34ec1b29795b106564659130cb1b2a69610bb1966485bd9d2c220c6492b2b25b9410c139c44ca52767d879889ac239ca08b5a9a56c678db14e2dcc192f2768ba8a17d32cc88be8cb584b694124619217694aaa2c229c6510725cad85e84fa2617a838ad16a35c559591330a741cc10e9156508d167444c21ca11ae4e86b8b31825acb79231d23cc678eb13e2dca084faaa6c85b56b16e53ce72769a8748cb0a12663251735230445c870c93444a4439ce28a6b8448e9142c2894af2087145491410e945cb91451ce48c7993f3ac266678f34ed3d)
(br 93
(k 9 35 0x53d453245b8f325e5acc587129a2d48b8b315a4b408f12e9e943146648db1ce1ce5389ea5a5c8598ab2f450450ce932c58c0ea64a9e39c79a923042ac7386594a7d85c9412c629cbc99d196524608a1a9e8397107790708f4b47397229aa78cb276ac88d041d455642096d0d21c4608ad1d22d6649490c94f43a8c4a9e1f69688d2e25085c853507514a48bd1823ecb110725a29c8d8c12aa1627793d2766886493b12919614a7d85c9de39ca493b514554d113b1d413cbd1822347d0a48fb28e48c589725549697d2e25645e8588cf29231460a0e3446588d2764382954114f1842e4588ad2d49e85caaa1724585cad6172918659ce3045aca794e1823245e8873ec2b4d14ac1de50cd097d20e39c64923514ac8db27a55535015f53ce928248c4f89e2dc9585f19e3bc7392d2b214a5088d16227a8b8fb18e52462a8a14c6899d1825c44793618229e1f61123e8e923c3c8749661d2af88b14611e3b8449421d21f8a387d27c45d6d0e9654bd08f3cc21d592f208911e4f4bd0ea204b507714f4a4b11de17c1f67494a1265c85e98e162678af8cf12a6883e94f10657c9189725651c9e83eaaa45c798a317241c27a7d94f246ab8d1276156969928985085c8a113668cbc85f236524ad0ad2d44587d0b150429a4785f2825e43e8b941c4d5610ad36c1728391b12e4ec4587d05ca0e6d8a11c42c4a099e0a094a5c90a1492d45393d1ec54c5e92310a156ca9612aa2de83913286085504cf09aa9e554d199d29a44c9d88f1062244a8ad1724086794f5e453ca10bd29e0d255a9217a3bc930ab29ce907d16a20c539072f244c7d9960fb29e4acbd27a4ec5c9791b64d4539826b829a838c12a65644d9455049e99d2f22922829e94d336554ce88353c27a50ca2a8256444a5a25a324d115915f344a1043a823045b8a31e61f420ca725a9d85b9ce45c22e6494320e5e4608aaa9e3a51314348ceb)
(br 75
(br 192
(k 9 31 0x9486597a2844ac33ce92f23ec4482d42d4a51f6749961f6b8879a6a39c294a111a46d450cf2c432ca70ef5046d949102ce9912f2584a49b331e5b4aa89f15a286529471b620c1d22c57d2cc9a93d0812844e85a99e0db32d850bd1d22ac9335c1e66c8e923636c539552822c5171610a532c50ab21d22cc6d8b71ce524ac8a1162628898ab0a32dc5e94925219e588f327a1628d88998a9d812cbd1622cc5b90732450c5245899215330650c56a9e5e8314b713e20cb5a0e2869d8a30ad13e2c4d705b9b2bc8a7a262268b8599b62867389e94e192509d602cd3d214bd14a284a39171b24fcb195927644c958e709f90f2ccf30b32d44f8fb14619257c9f8ef162538478ef3145050713b2b43880aa40a82584ca87915a43c22ca50bd5f48b8fb0fb39c508a0a765e44e8a78a6a765889d9411d2648315451f43ec28630a825546487d32a5f56314f22e504738a127e3143e8fb56422c9d91713e22eb18ef33a1c456845a1e5e4ac8e70fa3ecb0a525b83a4bd1262cc558559de17c8789e9491424789f35cb9)
(k 9 29 0xa9b0e9d91319f2e4758a6a1e23c4d52912f46c45ca1abe1ae23cac91b5544d4758ab18744cb68b9236ce8349592daa484987494e4ac77875ab24bc54d1720e1f44d4fb13544d7b11317243c5395f0b95549e98f4fc35c524514b92865ad2928e1262ce5ba9a3cc524eb1455c429c8b99229e9f89f93617212f35d2b13660c7d94929a45c799435043ec6b94229a1ae524b3a822d45388d27e45c4dada22e21e4ac9f947524a1a7a31e3ec9e8ef4d435c35c47b126d8cf1451e628c8d9ce28a10a3e8e71b633d5910712b51418c611e629c9a9171f61ae9e94d2865286b86bac63cc6754311a324ac89b22e39ccb08ba9e27c798eb0b33bc6b8cf2564f4afa261f650c4a4d719e2866586794627a798a78ef1f453d1b0c952428a6b8fb4bc514eb4edb70932762daa48c931667435ca732a1492d44d967252a689d9162924ed7705988b13e6b8ab2f23bc5b8c916a5c87d26a5ac4ecb592f3ac10c9d92f3ec33d170ef2763ac798db19e32c83ab20b0a92aca7e27e32c528c91d641c4596b22e51cc393d19e57d131132562929d91b1d657ce764c28a60c7994d504598cf1de43c24d430d71d6e395316346c5085b8839ae95849a9e292658b9196654a498b1365c54311e3cc749632b21494a50f20e46cba96d28e1ae97b3a16653d3f12918f2925e834a9a5b45b8932b25a82f50729e43cac8d90873bd3502f55532c648b913e29e759871ae898a69430569f66b8cb0ab5e4509351922823ed4f1d657d3b03e8f315658c4595f16227c5c8ef44c75a2e2762864ed132da51c9f93502f21cb598f2923ac3b91b39c16e1c8ef2523a42f55531621c4eca112b31e6591b14f4d432cdb14f32453ce72956f))
(br 66
(br 201
(k 8 26 0x9d8e718227c4a89d18a2b4658ab17a17a1ce2b4b91b23cd1313b226ad845ae22843ecc90b9504539490fb0535fc6d96b0fa32cb78612662468989da1e33c5388b4ac32ce90a197a2c6749892e244c204c10fa5e4538db14233c459ae14a35cef1171434cc1ae505555244a58131e4eceb05299636cb895314e314a092917a2dc7d8ac9724bc7791b0cf1b64ac3ea8626c2aceb29235d2d0a52661922dc798cf1962b4538bd246968d12c625a7d88d0d144d070b90a511e1d6c385ca76a08891815c423c8db1262c4fd771415346043304e9aeb18b394345c4b4c49790a689899a4643c9496b0c93ec2d6759420fb1a46b8bd22e1f635d6d30421e1fca49172d64fcbd196314b88fb1422e26094e0eb294a48898eb4a41fd413453d)
(br 183
(k 8 25 0xd725a53c29eaaa821d4c48d94fc738f31961e4a38892466249792d0bd19e31465a761726889d98e0d72e5130bd30441d495345f45f4c4a266483a51323429a5b95515729a2e51311a172838c15642cca19072e22544d8ad2c2524448a11823244692313b344b591725e8d87d87da764bca48cf2d614a44cd125621c36d071de1de43c658ab19e39ca493b53c4ac8d1423a4a30aaa9e43c8b95f2a6654bd96b2ae3cc9192d0c918231ca7a264bc4bd3b0b94ac2e4e90ef2768d8aaafa28644c9dac69483a43bd07504ac887ad6192a498f14151c504a6a7e252bc92f1822848b8e7276344eb)
(k 9 38 0x948d7a265e4839852d6ab95513d54431cd10ef6844d838e55d552f2276bda52a78c4a8e4bc44c41d614cc2f4ab8fa0c94ed6d13b52421e9e93b3acca889ab21d6b88748b90c4a7a344eb0fa4ecaca7e0a88b72ee4f4d09714ccc915f2d65c889a2e5e49d8a71f61612947996d292544d88532f232cce9ad32a2dcad89534456a5a27622614ac489f276648beb4221c4d8412e2524608c535a5e4295592da2b26c8528fa655750db13631c8d0fb29e292999ae1332f4bd96d13e2525b8cf18e314cc9872ea332529952ae224524d70a24b4a88314a8972bb9710b9252ac8cb0bd4ecc482ac24cbd3ec35d0707d9722dd5904134477895a5229eb58688a2314344eb0bd45cd90529a22f51313d1de3ec204d71a2608950eb22646a9a27a07f3ac599921569d85999636c504c716e2042748713617a224d718a5e4294fb15a5342dc11e5e9165848991714d55c36d291ce2869d835d412ce5b4748d72ae5ecb18c70db1fc51a825e9171e620cbb8b1a5244c9d89d9135f49f8a48f343c35d2314f2ea73a7a13b505951411f45055910727a5349499d2a6554b08d72b24ac898ad4b41754f496a823157914f27e4b49d8c51ae52450d070bd5b48b85b9923a4fb2e42b24a48b0d70b717a4a4b18c71467147387d1e6564b9276a08655413a435c5588f1de4fc628e9252564658b31ce7d852af23248991736429a3bc4f9164f40a69725e4408c52fa758c25644fa82116898cf0b318e3145e89f1ce33cd91961d67487d5ac0949d658cbd1b653cb913a314658d72ea5b43e95f25a144ac94e27a1721f69e94a3143a8d72e25083a8f30be9929e8519de27c7d85b8ba1d62898914e16e838cb19e2b44b5133443bc535130d14eca492923581)))
(br 48
(br 192
(k 9 30 0x16e1b62ad07504798cb07d3a48993b25a4f4b89351122268b8738b73ec5e48d0db2b42b4a118a29a53c5b821156174469891421c4ce91315a3ecb114e1363acd10a705d294c91290749d620c6d93d22e648a715a1926588387b1e653c658eb156528529ae2c42ccd10a133c0fa64a6a4e8839292921c4969550ea4f4628c71b62f45389d11e1b27991309b05d2ace92e2344345351421b25886c8872dc1a4ad2d42825e9292dcb905335c4487b0b92b44787511a1751b66b4ca98928223d43294508b11a213d5d44195f30a36c638771422942f87b2926482ac4988d18a2dce90b35ac5057f326758468ad14227447875162388a08ad19e1c4468b15b43a46785c9ae364468a50e9156778479423444f4b716214e27a9495a27ab68468e28d894887afa57d6107da5235ca0a5a28657c9697f3cc1432f4528b1504538d11422b4b092d41c282958749d64f46b8a515a27a5392d554324558bd44c514294d09291f623c589611065b8749e61e6a48294eb24620c7d8ef11e55d3d11212653cdb13a14f2dcc50c54b4294e71a21ce2953b0f344c23c3eca522618a588e713a2246395612311e5299ea682b4bd0c52c464ae227a1de628d11423ec50cd72262f2838cf4d48b)
(k 8 37 0x12633c558e929a5c96e2ac9587708733c6888915a26c6289532631dab36453c7511a1722ccbc8c51b62acb114d5ec44d8f14218e1b2898b11d21f65c97a136b88c90cf16632c4a8f32863a5411130b72e4648e913663c5093a1554a4b889b29a4bc3eccb1b22f59d0b739c53d4915f1f62dc274e91de33d3b1411f628a8385597a2aa7485e95a6b8b881581596a2f45c8b725641cce8ad1366c8a10b53444ed412da3252d067a262dc568d71d29a8a08b522e3449792d0864ed1b087a9e26a4e94d1a239ceb0e917223cb8941102274468b11a23242dd3b1b446c2f4e920e50c8785f13a26c678a11a22c46484d9b639c43c529231de4d48392d1623445f4c91060b328620d4f27648cd919e23c7396e10e33c559e62264ec9188323650c688db18e3cc3bd07117226478e73ac8b))
(k 8 25 0x55c22c5e93b3a45c96e20c738db50c5b5932c6256364cb0ab16aca8958794bc3d88f045a5679851cd70b12e5490b531c18a5c9712b231c6baf216a3a47989f1de35c678c744c32c6389f1562c45b82ea5e8db22c738d916a5c8d725e7d84084d9ae31c648b90fb2dc26c8f0e919e91a0e0a68db1e65e4969721566b9168d8898b91352dc53d550b726cd10558b316e48c898d122c6d8c71ce75835cb10fa2cc508b712a136166898d712a2847909316e27c2b113172558eb236608658cf11e2c4738b91b63ac9791b16e2a679a2e14535c5c9412da64c44c13623d4516e608951425045c96a32445ceb1a246c6d))))))
(br 131
(br 121
(k 9 31 0x36433a5c8b719e4ac3d8a3344658bf1021721452e4b117e28cc08ab2ae32ca4a8224e748a11820d109b515410d12948d032ca50a51966c88d514749491421d47d04b1725044687494109f2e4508c11b2585272f40fa344871622845c8a315664811654d4115638c324b949ca38a52bc54c4bc30e97ab223e5ba8a324468af136538a09a90f6294c497930251ca9a7a176968938a2996504a185557927a50c9c95b47cab92d3029a81a25885e87f22c6ca4e29a3442744aa82a283446d8bf23e58ac6282bc85ad271a24689388d3a46346891f2f2528c1023caf1569399228a538504bd4f4968504c91823a4a18694d4324305352f226c5f8d91a22825c92d1f56d05e8cf17621c3f93d04794a4489b5343e9791820d949d4129217a578a11411762fce925a0cf36449c890f228496962112294749413329a96a14d2f45884d4e31a2b585d94a2d6658294d12342e4c90cda6ac38678d91822ac5c95f28629464aa61a22945c97e8982e4584cf29238c55a4e64c9b8cb25a2fd3311e1f45c992524ac84b8712c4448a526a0f44a89b1562b41d2458a096e43c3b86b27e5548f97a17a4f85b88b49c508a08b736c22ca30b732c1722c4aa97a5384f4969b2bc85053d27e27c5887d28a4b452874a6a0c24283d34a564bf0c90932f427a5e95e27c3c88914a254568a68b727e4b4939625849b8db1962785585e9623245c93d112254528a14e45f449d4d2a61569b94726a4b4a8a660ab514538af1622e44293d2aa60823cc916222c508751265f49795315a2e4a69a211228632c589392923054111f29226c9e8bf25a47868a8a1429b86494d1a25c8a50ab1d25e893ab20c627d7b2c211a898a72eceb)
(k 8 28 0x25616a1562bc5fa4e44c1852d2b20bb44c0f689a9a688519272e42e4e31411f414a2e5273ec534b748c458a729e3ac142918a50e95aca485ea4e162898d11b253c65a8a25c48c35d411412f5a9504b187f28a978a28d254ca489f272176588a0af2282b585052f2d4b90b11453ec891792824588d123172938be9413042461769397225ca39852d66485047d3ac25e35cfb192508565451461d44b94e14a1ae9c897342274628cb2da6749687911f49c624bd0bc91249cb112d0b12248f89d322584eb0eb1f653c518cb3253536c38c294204d70d724e508afa5e53421cc914114e759b61765791355449c524968e92d62bc6c91312722c9985d863d272f46d94912628ca992d30264a46282a38284d753c538eb28a2dd3d))
(br 135
(br 75
(k 8 24 0x9b3044f87b29a2765a86096e13536cb111e1466788d9422b41824687b32c6c8b906591b22c5302ba9e3bc469553a410a649a250c32a6d8b91d632436d454bc3127591b14d36c2d4cb11b19626c599a21a24286d8b32f21ec898948d132c8b065a6a46c4d8af1b62dc9f8a3256b58658d14bce70b91d638c5294e2521962a6539450e344c4f89b9d236c39db727eb58a284d93b09b2f4359450b346c458cb1d2898b92d44ec9f9773122c44d54725e56ca994d1d2324469491722dc75b2626a9e8388aca5217e648a510a3045b8b9136226589a216229c64a6279827649857a8615e7987b25254d3d1c658c589590a50f23243487d16226c758b090646c7187997217232d454c42dcef45c20c26cdb18a3a4298a32a250c45cb09434f436ccb0db4bc36d6d0db4d48d836cb7294fb)
(br 66
(k 8 24 0x1ce18945cc929219245ca995f2263ed290c90c9295611891cea1828e6492654ce90eb3cc3a479af20b9324324a52f2688a996d286544d89491b65e4be8bd48ca79ce5c4508e914e604918d10a545c2527392314f45cac97a1d2b6873a5e1f625673b2627a50c5b9513cc25e5e92914f45c6d91a0e74a4564bd2042e47996f1d2b1822d4744c988d75545dc8b93b33c2ee5c92f1d23ac7d9311421f622e3eca15642fca709e8714a4aa9792926896d0a75c40b73243eb12a188b9de3146ba5a0fb196314799921f65b8758bd19626c798e345c6b8ac8c91ae6243d89f1d60aea79b62da53c5c8e32622046588b93644c6b88b95a2cc2e45312a6088b89d2a22046c8b70e2192d49491163149889493644c918f32340cb22d4f39c678468cb25245c6c8b71b633c48d2b08b1b2738c11173bcdb9935ad4d)
(br 219
(k 9 30 0x11703696e2cc6d8bf3ac2cc611362944f0a71d67994306c9593cd7902dceb13d2303c875a86539ce2aab582c46586d16e26c528566881e45b8f2314779432465b4aa8db3ac9a87da261244f2d63445286d2f60c8a79ae1293ac8b8a71c648c4d8f31b62e4528d72f6038cf18e0bd26a3a43d89f44c364a68711a2154798e9294294b104f35c184949726c4e196a07c2763ac738cf1ae4ac6d85a99616aa78c902b3ec0acd138631c7908b8b636c4986d96638c8985ba461f69a8a695a16e5a85a8d133c16ce705b16a2dcbc96b14344caf85a9a2799c31531b64ec659431e629a98846ada5f4535351c61622f4948c929e3ed130870e92e49d8951e445d555ec44ca18e71e61f6b88a6a9e4d8d70a795526226c628cb10638d171291f43cd3513550c918e71a214e568db3ac616040e73acaf8c52862de9a987172278609362deb692d28a35c5294d1b2123123166b789e14e79827a625b429ce719e1f663879af20e729c5311729a5b47d98222e4d8949792922946caaa302524bc94f1b23e8b78b91f63ad2d1555ac5342f4b951453d130613446b8f26945aa3615a32c748b11e60799d24d4588d11840685b0658fe4f44f87596e0fec283f9ce1351856d2aa31cd96046495909246c60827a758cb1c62fc598f30eb36c4f2261826b8cf1925ec6d0f44e8a3)
(k 9 30 0x2361e64588d1de116a18c50b1172458e71926c87b11e21c22cd12921164188b98a1165e9d61662dc9891727c2cc68a5e1d645ca78c929a1ec658bd1a2608538649962cc798da1969581964996d1de5843b845966759631064c4629433ec51c2c63ccb745c9b049a6250c95a4617a7184f865a9e3ec71a261e626c6897e04d9166899e23645c3692b24655c9793b0a12dc798cb19e6d8528c922639c9194319e344c712909b1b4d709f0f329432ccf1ae182918c50d721c778b72b64ac718fb0cb45c588529b61962628b9492522b46b93608f294b90b92527496a25613a1b25385ba2e13a6896d3ac2dcfb09d38c18a5b8a717a6584e8d126c29a5c8c92aa4d4b68561962753109d1e68984e8f32fc274cf0b91d66d84e858a9a1c45e8b90ba23c5694a08ba9a5c8d925629c748b32aa2849a92317a44c23ce719e3441e5431290f26598e29a1029d8c510621c364b0a26056a28db11326abc85e94d224a4836ca52e426cad0b73a4b504d42b1725a8da2e228a46d290eb1e65b43e92917e33ca79b21e651d490d92242c4a10f344c50c3ad1b14e2c25b99226a16e528fb0be3246394d22616e348db19e2fc1c45f8f31061dc898692c53b0a50b746cce87129a53c7191321c3ac648f3226284628e313629e5984094e2fcb097209e9e65b8ad14220c3ccb318e44c778c52462fc9887993633ce922c32cd709e8f32aa6c8a68b531c3648d0eb4d4628950bd102568719f6136678294093445085a859a9a5881c4d91173ac7d9135c4162529b614e294c90648cb294588830a52cc5f8588d926c45d310b33143ccb08db2ee11e584a50a624cb90b10b12e46788918a3884da261624a89a9712843cc29cbd2b44d43cd891ce6891635c17a948ad14d2944a8752620754a5610bd5b4688a10e91e62dc5099218e36444d292342f447aaa1921746c9292c42b45888d1943cc63a6a2529b83ccbd38caf60461))))
(br 137
(br 115
(k 9 27 0xd128cbf0c927c4089518a1465089d16a2c44d4b32be2e44ec6894725245c0ac5ac6d23628c5889c8664cc409374d4af84396a2e4c10c5059a6647ca795326e28cb693b27aaf92d2142da9c9365ec2d55117f2d614ca78d116a17c4a8598fa2fc25487102938519664e46386389e22c5a8a512a2c44d8c55341465ad4f3522fc68851a521ec1474e54f17e159314d45ac7da4e2729b89c9572e44d494a7a135234a3b022749695e1421a2428c21662ac4a8b118a5e4518791423644e8b91022946489b25c1ac1fcb58fa24c4a45c860a722f4628b126a7d87d8c92d6c085fa360c748c9b08349c4a4b305290a252609351626885f8bd96627c52851c854dcb589d28a204938f615e2f44a94f276129126609f618e508b313c172344af26a5144089d14a26c2cc7d2364b84d8c224e25c5196a15e24c3d95f17e8ba8607107b136579a25c43092d0d2514438b322e2accf03aca350ca397b17e21c308518fa45c48c3e8b528e204b586b12e27d2719e18248cb30c12ac45867a362aa544a50b52364e4a292722e4d8324588a148d6d0c131428d2d23c2cc5588114213a3045093d0d12242d48115614a5fa6a11e5e85344692e4cc478bf19e17e558eb302275290c108b12e5084ac572cc5f85293a6489c9290a33447f0ab17a17a6498a1891f45a8cf1a229e9489a8a114abc852a6614ab8931085564a6a8e1392849b32c1625a97126a2842acc1089162948389351663e847a7225242847cc132c4f44d8cb1b22aa5789513a1b25a85791a1e42c92922c15e8b83ba3e33cc91351392c46497e0c12d46489f17a2725f9721962ac4789f1422544e8d90ee26c3085899e2fc1a4b909b294429392e22357904e91a126608a128e2244a9590a30aa4dc9895912a14cb11232e43f85996a13a3244a8a3135234bf0c11742846499614532c4285f8fe6244a94a14657d1b344f3)
(br 121
(k 9 21 0x5a8e911a11a2b415e3d88f2d4cb29a4a4234c9097192a9842946624eb54c578572f4469290b511a5084599616a43857cbd136d19661461ec5086933c5d8bf09487b38c624b30bd54c2f88717e0fa2f4813040ea204b51424f8578a696a16a2fd4527a5c816623c8b1c649cbd25a32423ccf1762565f850cbd25a3245f8cf61cd184b98217a469312c40eb324af0bb2ac2bd812860fa26c4f9892e61927584d95e2e4bd0af4a427c5785f0fe2f6afaae17657d1f0a52b24a42bd351362e4bf0eb17617c948a395e0ae4d9430c9604ab82acc127c27cb95f447ce90b1192968ad9592a62c4af9450fa50c5a8b925a6c84fc8d3123643255725258457c5f8af50c4b55905f2be674b993f49ccb45c4d41366c9291c628660860887204508b90bf27c5d84499e17e304b12d4b888d5e414d23ec58529960ae7586d1361d641a5257c27465ab22722144e99225217e9a9462522fcb98b52b257d890bf2e428ce309a91a32462c871291c4235311721922095914d26c9e86d2ec49c5649494a14a4685713627ccf09f12954d2d14323e51c958a6a624e49b8a1afa17e9d8a324e3642ece319e30a5b52d1292fabc8a12c4d1)
(br 86
(k 7 20 0x1294b4b10cb3646b99e16250855982204184890d114c364fb09f22c13cb90eb14a284689812621645c9260bd1c63ac508b118217d1754c45c508c119614440855cbd07e28c65a522e4298599233448d90e0cf18217a5093117217a4f8a510624d171a40bd4a421c890f21646c8bf15e29498a2e3447b0558c71363bc4e867a528b831cbd28e6f4c09451822e45da9e2867d9d222e4d4508b129e3047d88b5c4154b5)
(k 9 25 0x51a52688c51022846580a13ec8d0fb24cb59822e46884f8d11723bc99849a36a1891a4e2566586798a6484b8c5116294658c14d4276469432464d45098913a27c7d06319e34828c28cd13363ec8d93324e182778e319e648c50cf2ec16664b12176508f60b695e24cc095718a54cfb1462949d84a4a31f617434a6a32c469561a22ec329570fb1761c4bc86791b3452929e49c609332c432c5896a1de624519432a225c5288d18229e3ec3bd3b28e578b326649c2acc509f2ec234cb19e2d4e9234579391565443ad4f08b25c598e317e2ec2ac690fb1ec2ac5094718450d1b16b1f69d8a1a661d62ec5f94349c3a4c519e336659891622d4bd09b11a2861d6508ab13911a4d98e11a9384792e1d20ab2f4891b24a4498710bd234cb0c72543a4638852b220c60971314127234b78ab2bc6393a3440c72ad892d42f4939721434e44d8b53425ecb687513a31431c8f1a257c9389727c27c3a4af2a6514a187916a18a4784f9423647b16d0479124a46894f2c227ab5893142274af286314a28b93bc2849185b23e5e87d10a31cc111611a498950ab25c304d91a22e449d5313a27ce30e906589f324388a11b24b49e8b52bc688b918e54ca50bd2c415e274c92c25b42853927a15e9a8718c915e2d46392311ac48508f62ae234ab0a186e58826cbd2c24f4238711592c43d8ef0bd2ac4e8b54a4528d125a2e4bb0ab0c12a61c4688b916226c4592d0f6578a52fc2f4a396135a2ecac94527a15e6489e9b227e9682293e2faa984da462d4688b133d17))))
(br 107
(k 0 0 0x0)
(br 139
(br 117
(k 9 35 0xe31290ab1de5592656c998aa9c6254b684795e64a7a09ea365590616e638bb1a207196e9e982302514b68c532c27460a6a0b93029e98332a564a115a11e13b2c251cad92726a1f4ef3a46594a2664fca29e60c114257c9396e3d83d8a512e57cbb874a9e5e82f4bba7a266116799233a4504c51762843d8c11a25649b0bd94138cc58ad0f612e7486297a5b4528f32bea986093339c38d2f13e0e72a64b4b99714f42f5291063ccac89f29c2dc8d06296e588c493d17338c3192d24626a4b4a28d79c65549c95908d53499871aa61f432cd108f584b69920c12c49b0589c64b4bf9612a63a47b1532be9789784b9de56c9a89b1564f8659ce2e246ca70cb3cd311350e74ccb98b790611a7986296218a5c94525225e718999de8f8498658664aaae65d47186327660c9a92d28a5ba9e4fc4ed2713920c1392dd551674f52313b5844c42dd3b1ec48ce70ab1425b4b383bcaf96d24ccd86353c418e746c554af93b18325a39caf9352aaa7a5e11e38c738cb17620d1f04f92f2dc448ad0861c4478d13a6304268569b232c7497356c31c57c5ccb7324538bb0f6344608ad16d1c42be6494527e224688d92da39d2314f2f4534e325a1c653c7398aa99f608f5ac998b927a314939232b25845b89b15f46cdb)
(br 92
(k 9 28 0x10a1276c4d48504fb4e44f96e1395552f0e33cc3ed9d1432b4608664a5060a4ebe9c533a324569021f6b08b697d4ec55460b2a0b73ec9d9332462acab96d1764e4214f313a3055914315e38c9e89b1825b4568bb3bc4ec608ea15910a5ba5a24e236a796132a3cce919d23638c49c555435cc46d8513963c50c429b21f68f8aa8a79c6ab82725b9772bea29636043ed2f1451574f4b79e60d29f610a938bb3023cc6c95750c55ab217713eaa9571733ec5598531e6046cac22aa53c9ea5a0b746c7d9232ee2365d9272667785554f302654be88326647c7993d3a5290ef12f3ec968c938a47c3cd6d11f674ca93b0a5564b10ca9c5324b689b2863044b4a54c455c3253115f24c938cca862866c84195e1260ab38c9b13e5e84c4e31dc2dc4c4f314336c4c52323c2de53ce3176b38798c124e738a787196d4ecad85697616e79a3e15a31c9c8c91ce14f2151b0e73046289b162949590c265c5055b27247cb799511f58c644450394c454d451534ec0f92708327c2052f0219263182b4af13e9188f96f55cb70e72ecfb055a5e48c6089f16a22438c8113a5dc5888f15a4cc4d8a524e10a5d9de12650c9d89d18e4c4998f33a54d)
(br 87
(k 8 30 0x14f0b723cab8e92764d45287b15a2526589d3ec830c726c5f89e9ce33c5e8db2e6127252658284688c912aa78d913a7d832d892b22f4328bf1622ec6ca761f62aaa79ab2ae2b2b09530664ec3e9350c66096d08f4bc294ad064a5218c9d83193a2fc6796317a74823d2934e5dcc58572da58c4f8b117a274a98db47d430bd1d23249795f25a4d44b86553c4e8d91a227c5284d9ce5b46d9f658c678bf18e2b4930a196f554a39352d62fcad873a9a364a98ac8bf4ed23056a9e2744d96b2b648c2b87b0c677814a91a7a1232dc969a72ae0e92dc60a762c424cbd1ce29eb196d0b74d42dd2f3ec658db2ac4f46d91f2a69986bc39d7350cf31351823645686c91e3441a4a196216267828631d4d3ece70cb17e7986c935584234798bf19e584e904bac22aea787717e15660927046aae9c87989e23c31c23cef0fa31496935126274c189a29c23d6d0c74bc3ec4e87717e74855996196688cf32531)
(k 9 31 0x7d85346116ab78c513a2ecaa8b0902989890a68fb365391824e4458bf19e2ec738a68e746d3113a3645e94126a2acb10611623451f11f1b2948949122860ba3ed4508d32c9a9920c91b25bc364fb4c45e8932a613a8f91b3122aa9488925c1e4e30d915a4e47d9de25c648bf1365845694a1445153918a11a948650da192344478c516a3c8bd0e2204718ef1120d932c408c92522246d8e30a508f3248f8c53ec3459317a2ec611822589c8cf0f353446c4e88f1f609353cc90c95544c4bf0ad2044e49b0fb2242dcef0e2058a8a9c9421f69494a3488d84b90648cb78bb1623cc7790e0b71a23bc738bf1764e44d94a2046798914e254628c1142428798c51b2324679353a43364c46785b9d24d432cf31b62fc5d82fc949351144c48f1966486493939c54dcd1312525a85db62252252a9935344a5182624a0a7a0892825f438879a52694bd96d2c22729a8bb1423bca510a674c48c11d23e82e6419ab2945e8c113e2ac588c917e1435cd231761966d9350a194a738b1891ae660c871432de27a949613cca989e8659e659c5895b2a663d450bd28654c688bf1e639cb9b3a0a09e69e9231f66c8798a08d5a7a3ecb696108925229c3d8ab2de1e4a9b3a0693ed8f2f42f8d10f33243ccd925e2fce3032c6da861d4629362fc5389513e2ac4e96d145284648a50cb4d4748d91f4294659431236ac7987d2c2674718a9ae6988649de93814a5da622fc6389525e46c658a115a1c4308bd10e3647793d28264c34477a523a4c093523e1f4428c519296877833c8f88332c5f8d11922ac5f533162286b19531754bc32cdb15a3bc324988db12e8d86593519e5f4779262824f4bb06c96e9687d8ef17e9194a3053b))))
(k 7 20 0xaf8b70eb1469497229cc58c52da16a9a9ce1d6778bd0cb53c4e42e4e714d53cad95725a5dd2f0a99372be7392f29e3bc3d96d25ab78528b99ce588a694514539c478cb2de25c468bd18a2dcab0638b329ea287396e63c778b12deb185292b0ab3acbb93d18e988af9372ee50caa9d62ae5c8c52de2dc2dcd11ce648bd0b74bc7196d0a52cd2313513110e6485ba9e23cbb07598e29c5d875a522f49b)))))))
(br 133
(br 101
(k 8 30 0xa08932ae9599a43d6322e10299866aaa29cc18fb2924dc3354311219a28627a76156598bb1ae28c35c4d96a14a13c710b187d1262782f2c243c1c48911e2343c8499024cc3f8a310a5e85d94327617a4988d16628cc10ab09928a166998a896a3f84dc5723c2d55522e28a544fb09917a35c3f0be8983ecbd09b44cb189d3225849b85b0a618223c4d9174cc4f4831b24eca4a4e28a504ab8d90fe26e1fcab1272dc2dd0f13b28c49c4e96610f26eae88f24e4d4598b72869991733c55c29422537544b88c114e12e8b82baaa5249f9330ab20c1f4609490d2265450cd2564dd410cd43c16e41a76798104a51511c43c8b714e1fcb8861182204c9)
(br 108
(k 8 32 0x7d10216e5e87f07a2f4ef2be4fcaa88f2924dc7d8459322944d92e2345683024cc7d9bd332594a297a308ad14a1c4790bd58c1065893a116ac89b92b2ac2e45590a1de166559170fa265130b71d6214c10810e2184a292b4d44dc5b8349450f22945b92b13a5987d2b258d5d0eb0972dca3059a8645c7d93727c2cc6096a16e26e458589664d4ae8a3316226504b50fa4cc4c9493cc2ac518852261842dca510e9d89b91322e1f45687b10627cb38fb0c13cd270589410924ccbd0571665a88f13e58422c4f8fa0fa498810b32e44684c95a182ca89d0832ac2e41fc9b156529ae10621c9987b13a1e44688510223c4f89714658c1849b14f2665742652b10e524519350612ccb126e564645270a315626a588a5256898588872b4155611451463e821d4f0f2234b88b10ca1c4478ad0a6184b096e45c2c4958ad4eccf)
(br 94
(k 9 27 0xe217644ca499d49cc89711576042264d9411660bb204599510e20fe3e879294a48459324cd450a08e249cb5059976608ab88b14a518a706b2a2504778a70fa4acb88c12c214c998931465b82eca52261ac5ba762761762051316e55816c8114543d812aa0d6a88711531b49384b96648cb72c258c9d83114e102558598fe12e3c8a190a4cc519132e40bb1dea2a2655c5184da922e433d3b15629cb104292e504608b117b2345d8810b71f40c25987d16a3187b0971fc264870b71665387788516a29c4d87d1762941887118227a4089f24c3053309b48c5845d946181584a788d0ce1fc1194326a1c4528a305e1ec358812464cc3e8a74dc614b0840a9e4cd1309f14e4480c2499de0fea798324628c898ae96627c224b107d14a9a87798216644ca4a8a559d60aa5c48113e1843494109b2c45d2a26bcb084589f0866bc4397228a9a850c632940c643ceb24ec981fd430433bc29c9f3165244d95d60c27cab1611412943bc9b13e1fc1849714e2b4468b11560f25c9660c2264538b958c22c408b544c2822e8a52c223c558ce176185230b51d650c898b33042045687b11a1e44489794e44ca189f10f0fe4582d1362ec478a5182498574970ef26c4f8a524629c2ba2996a1452ec4783109e1c4d089f1321b43f87924e21e608c61569a88996115648ca08899825245c89954416c278970da1e43f8b518248c8989f132218fa16a49c558b34ccd7)
(k 9 28 0xc11653044d9431167585d13a2245686093e13e598ab91a1565283f9320cd08b2ec8baca4f4388991666781844e8873ad490bb14a5186094e27a9390a2ca6b855a9a2d65646096219227ca4aaa4d426d4516e18211a14f50c4f50f26652c918ab13e4bc3f8b308d5441f4c12dc5399a0f3334850f316e304568b52ec14e5b92b10e08143c6b0b953c1845d9f623c2665b89915623c428b50fe2349b5941561fc5389929aa7a920b311ea786b10e20c4e95516e26c2ac4da7a334538b51762344f9d619208f59499956898a508b16e27c4b89d1c43242745b8b90ca759621722c423cbb13e304d724c282c08b10fa1069594f13e2b41ae3bd451413aca186d15d43c2ad4f24c334a70b914e4dc568cf1ae3c8538d73042dd3314f1571266ba261267d8758bb2d45187793d0f6524588cf13e55c2dd631ae4bc3bd3313f3cc54d370cf44c7d8b389f1de0c26ba862260fa5d9462d83c8449921c44093313215a9e9551e649c7d8c11723ac2aca72153b))))
(br 139
(br 121
(k 8 30 0xa790f15e5849e84715a20c4c48f14313e2042ac4f86b272ab8711472c4b08ababa2dc2bc33426cb72745a84514a2625c82f8e229e8792613628255491a626156309e92b29ebd9610f6c7855cc586d156668b917b15e87ae65f86688f1565749e8853241312345699a3245289926620c5aa6a19a53d1f0b723e9683f8af26a53829cb908b53c8f96325a4d4d91312869388786117121e6689f92e29c13a5b95e2242dc9914f4d42055917b4bc29cc109895e64899941182938409270e26c8938a52d4584938c115620c8714147ccb0c90d22bc9f93327428987102264b092d2a61fc23c989b23243593516a5b85b98220c528b11721365586594e13f2dc4c8a51621fd2723e27ceb0b29962943acc11021fc588b916a2ad13)
(k 9 31 0x17204695e2b89f1065c5130a197a23d4f0eb65423d6304097a3644592316a1444c89d56450ca51434c459d330d623c6388311a1a49795e2d44f8879365042f4fb10227444c6511348c324a515a4987594e22631841a4e15944cae92d0fb29c8793324658c408f618249c2bc8326616a3251332c26a75a362266689886313e3049197e22636444cc704dac21fc26c77a7a4cc4f48311e2345385e88d09326c5388f53c3bd352e21dea08a788f14e44c8b3ac4d53109a98e9585797e1132f56713532c669561922fc0893bc7d85f44c5293128221c4189d0c623c5c85c926116a18bf25e13ab8875a5a1d6b28349312acaf2c42e4558cb2e22e24681b49330427e65a620ab4c4830cd1ec6349c94d2aa55c9695d27e6554113127c50c978a19f69384bccb0f627d6b07d8d25ecaf9852ae4d4b095528e27c9793127e29c3d91f24e50d6309c9f61729694b19a49d5304da623344f90f27e4d4a195517a47c938a525a9185792723e5886c83294107f4ac3055519619ab887b13e2c42e52f2c21964bd6b06b13d23c23aa6256194a09351f40ca7db064992712b0ef54d310822563ecab93524e4b49fa46136539d619a2c62bd2b2be52c3d9352aa256758cea4e54c978b12463bc96a665b8a593f272286418a1a2629e9a92d0cb2869e953098aba4e4a59434cc0cb5cd31226ac85bd3117a918282959892265593d26a4b4cd0bd3bc1de9886d1b26244c8c72ee58c50cad17a4b49aa361362869787f49c594559391de2dcab8d924e5749a92311646c5292d2c4cf))
(br 160
(k 4 8 0x2e45d8c70cb2aca99230b323495943)
(br 135
(k 9 26 0x4485c8fa15e1845c932204174b114b28a3683e8f21965f8998b729c2e49f0af14b226c098e09f3ac59aba0458eb5746127432c598b12661b45f8a70b70da5c92f13c1022c44fa964cc438a7304102308579723f85e9460b33bca88fb1962ba4e8a32fa27c8984f91a196b290a15111e1de22cb73aca389f03e9266584597e2a251845a3629c9709e95e1de598fb16229c2fccb29426416e2983d8813bc4489f27a29414ca724c5f99a13b4ac6b94b32a334a99870a8aba57ca28a8b0a4b4c8a2652457d3d09b5e458859a620b32945888730e54c668a32f25b89595116e5249e931166918b588997f5ec9d8d719a262af8bda9a4bc2754509b4b491a6629226698a366785c9452fc4d8ad1623ac47cb50cb22d510aea623484d93221c4dc8f93e13e518a894e13632cb30cb1366c88104d90a6086483f94a1a4978ad1815342fd891023646091a15e0cb4cc9b10e2cc4599e13129a4cc758b50fe4fc57953184b896f1850f432d4518213c4c49728e4b452d612dc1c42ba264690c25b8658ad1324085a88a29cb08c10f64bd3d0468469923044f8cf5451309889f2a64f4408992dcb88af13d58427d4919e44c9b8b3334f3)
(k 9 28 0x779267594529659cb194f1461fcb294711a18ea18cb23e49c51c224469733ac418b911612d3bca393528aa98559961164cca19461324cd3b0a99f64c4969351824ccc7053126b28b99552ca4d4bb1661122ad2308911618c528b312e2acb10778af54ca38c726a0da589270af2a2468b28ab32c5988f53c2acce94525a2d6388a30eb18c5ccc70af304468b327c5ac5ad6514f54c99a5619a2c229456aba534585a125a6442054f1655c44b56b30211a27d510a517614aae8e22ca2e251533176648b3081176544a68ad1661a4b894514a27cd497a0c206e4d89d2c42bc5886509728c6386389a95e2743387d0fe49c4b8b1146388194b320c2c44b8c713a3085795a0af0d21f4b98e24ac5686119a498498b3136b084992d10a364648a318e4083e8a50b326ca28cd1024ec3348d0cd31cab264cf16a32c510f61ac32c6c8cf1c44184c96619e4d84c8b10922157902927c1c4599460e2ae85893a132668a7ac20b3544ab102136569310d915e1f4b90cb2d432c5983e95660827446992364588ad0995142c4b90cf1a4409310c92ac5a8c215332416c932462ac5889713e33cbb3cd1314e10a3045d88d2ca978b7)))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001000144080000000000000000000000001, 0x1d500a000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001000044000000000000000000000000001, 0x1d5908000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000010400044100000000000000000000000001, 0x11d5008000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000100400044100000000000000000000000001, 0x111d5008000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000000400044100000000000000000000000001, 0x101111d5008000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x200000000000000000000000000008044000000000000000000000000001, 0x15d5008000000000000000000000000000) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, false), (119, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, true), (104, true), (136, false), (140, false), (148, false)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, false), (123, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4.result
