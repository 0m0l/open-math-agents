import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 6 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000000014005000000000000000000000000001, 0xc1048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000804005080000000000000000000000001, 0xd1048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000014004040000000000000000000000001, 0x10c1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000204004050000000000000000000000001, 0x10d1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000001000404004040010000000000000000000001, 0x10d1049010000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000004204000000000000000000000000001, 0x10c9049040000000000000000000000000) :=
  ⟨(br 141
(br 119
(br 133
(k 9 32 0xb74d4a318e57c9b9332a24fc9d85da922cc4a85d85d2fca7839a9626e524890c70a53445f94b5542a2c194d13a5884c8b13341cd2f0aaac24fc8394f26e4bc9995f48c2fd8d056ac2ba85da8a1a2c89710b109b2fc5b8a910a2744085d99a31c634a50cd2643347326607513657cbb1562fca598d34415a6689b292494998a111e19c588a322e19a5d9e628a91a5206b494d098112f3b4c914928a5a8418a114a09e648950c926c338a31562443f88b8850ce136334b716f28cb38ab04d8eeaf9761232dc2dd1712a28ca78b52c619ccc9671221fd7519116e2ec5498e09b3cd3712f38c45c878a324a324bf4c43222ac8f1521462ec8922e1cc9193716a3cc838771c61465f86390e33422c398cd32a26e8b84f1da4943396725e31c648a895a0ab28cbb2dc5a43993529a524319290912cc5495514a2b4478b51424ca5a10f2dc598339762fc6399125269c106468a30c6194348790ea5b44388116a668948a12b44bc56a9e224a48568b30e22c69288914a2d4508ab26509)
(br 131
(k 8 24 0xbf24c264a31425dc45c519610ea12cb390f17e5d89509b52c3225b8c60bb2d64fc5793327294a42a99292722445d8b50a20fc3a8792d645c4a8a70ae1465f9a225613c8b8a2aa624428ca71172fc3a89c992204cd0632a627216e9494928ca78a72661d4458bf31c1264ac53d3954c9994b44c2a61769c95b3064dca793f22616761c8992135e4acada8616244c8f08f29c12c2fc9b1a450c9f85d8962fd452dc4b49557c2d42dccd21c5545554326e4944886514e2529c857aea53c11d4928a918685232962fc95891302544468bb18e484d3044c8324c438a70932fd3b)
(k 9 30 0x2ec6985298e2fc458d116a5589d8d117e4d49314608f1462d45f9562b56b05f90eaf8499322ae21c770d318e3381f8770ae34c6304f256252a29432fa2beb08893221daaa97504f5e4345510c4a8ab888b1252d6ab89aa422d6648af9692568e84c94f4e4514b501fabe26c49a7e5b892844a6a1a29ca4e26a2a6928a7a5252ccb86715323e5b4ba96f29e2d4928b12526892114555c3449ca3a2ae5985888b32454c8727679832447ae2524538b3156192988b10b738c4c4bf1da16e17e39a3a1623f8798b749421ca29432b65245f96d32253456ac210a2344c86b25629c398274b32fd290ba9452fd2111d2565a82dcab19a2c45f9a21212bc3b8d14cc214798e316e474568af16a4a4c88ce14d3345898925260c909252862b64a4c192519229a5885399a4cd4515a2423cd6d1252dab0864a921620f2478b70e611c4292d5a45f9768b829c21cb34ec9185699a2c44389131615cbb93f26653c2e97d0fe1e52319a6b45691d30652c58932344126438830b12cc4d8670e24dc909311a222c9d9511925f863976242242968a6a622144ca2e10e8985994314f2aa91896aa6256a68a6a9623a8988f8ed4d44744855f2c20c69a94d2ec2ec4d55f26247c5f94b26e56cb8887246162a6b0616f4c5172dc4b4908a7a622cc44cc923e48c9d8a6a6e26c4c89c8994d42729095529c2aa4b4b711623a5894b0a62543f8a734445d331a679a1e0930e626c9696e1fca58ab26e48c28c4d8c91263065b8d12fc7985594e1928f8534c91665542988f14e47ca89792722d45186313648ca59c615249cd30bf31c99a5e0a3137094ab2ea52c438569924bc294d30ad2525785dabe2c64e821c932d42eca2a2e14a554d10b31925f84bc43a92224388a122e17e9493213245ccd0d125633650ca69765bc5c4408691126691710e2645f85f8cd3249b8ba9554845350f25e24a19a26446a525689d2dd09)))
(br 121
(br 91
(k 8 22 0x272a78a795509b4fc1fc8b07762c35a6e19426cc589e142bc9310fe6188b14e2b4db95327e20cb98871264781d84d86662c3186b14648c988a72ec3249f9c629a20a9c9753225a4909512524c41869ba8e4052b10529644cb314f14623cad9470a344c9f8831662164599a1313348289a92d344af8c32422649294f10b4fc195130c3116a385595f29a544a792b4e4202a394e2a20ee9a94d37e57c9293f4dd1f0a392926a5351f20a13c47d25136264af19a279310cd17c5399f10b4dcc18e32022cc534a292b1ac2b6ba96f2463f8948b352c4b4870d11372c457857942324989654942bca5a3a29eb0861945484334719768b8c1847a6e69898831917334598a70654749089ba8e262b28a7aa648c48453d974e453c4753752c30ca792141445c9ba7e18614e68a6a24230c3b8b3192264a79051a22b6668a6a7e3223289aad214e9ca3e2aa6bc9a89933232466cc32ae8984dd2134d0f)
(k 9 34 0xc928e2626188d14a4951f0a623c6496b08fa6a6192310653c1929394925a48cc890f2cc4e9750ad9664954b1252524e44d4c944c29e5d92751c0ee8f8734cc2c44fcc345caf09a95e4c82c4fb2264d41768798721c4c88324c1fc47cc94ac2cc3b86b1162244193510a2b4ab8652562044889d11724c23c4a9862a4cd045d0f30c21cbb2d451d0b08d25a6885989909c8c344c6891d2e648c999312b61dc59a1e4ac9b0488a11521924399512a2740d86313645c4c95e1dd2f13516b0fb49c4988b14a5d92b11f3342ed1707f2644d48316a26c97956125336598590c61dc2cd051162d4c292d26624c80946057a5e8792b34c2467d9c61a626c58a6e09289529e4ad270a28289d15a20a8789b25a2c4c889916a23e61893a02186c18afaea21e9b80e63f84f1322ac878af0d62b55f192644b68b517621d171c607949c19b324a515618c7f1622645a88915a2143989b4bc3244289a9562c48d0bb25e5485992624e1532d49b89d10a13c4693b26a5249890529e878c334ca7))
(br 113
(k 9 25 0x10e25e4040a54bcd321caf2765ac8b828d2732432d3f0e215e22e9395a11759c898a32ec32c9321613b26e9288b16659c9f8388992c4324ad0ca0feb689d2164385889915d170b34d4202438a39052e247af226481a2e1fcbc92d26a274599392a234c579262f24d4a388f0d64e4498af1921cd2f09924a1a68588b9164dc338af5ac08e4994e10e2bc499171172cc5da120d22868b96a0a74bc939465f823a5553f07a5f93708b2d49c88913a1cc598a114a26a5786317626cc3049442c43962a38619922a2b59351461329797e2951f10a26e3228f97327e34c12cbf0cb234a79471063ec50c18cfb30622c4d90b0fe17e8b90921c1ad2f0a521222c930a51a65393309b14242cc314920220c5693a25e1e43f8ad18628caf31c5c4a29210bf10e4dc4e499404c4889b2a50c265270b52261012d52f10e595830bf4d48f8c71471370bf4fd133566548f94330c264a28b542c2d44e4992624b459a9e23a51d2510118e21661a9a18e25eb392317e13c9f92b18629c59a5219617e538b306734c57897a9e50c4793f0bf0c66189f9424948f82e99209d30c5913723a2345298e2ed050ad17e51c5d8a309d41451d211252aa918569314dc234c91654ac52d4542453c918a7a0a61c4bd3f17323c3247f0cba3a48537056aea6044e88128e474bf11d2ec938ad94f07f2fc83056a62192a28851764bc8e96f27e534a392b12f4144b4c724ac583f94525632c3388526451c6484796a2ecb145cb7)
(br 125
(k 9 42 0x16a618af17663c769851928795534e2b4429212ee19c518cb2924acab84983f98647ca70c35f430d372ea08743d4d14d4cc1625d8811a259c3b8670c669c5789926e34c518cb29e15e47d4d4b411e9089929a8494511f4c492819243925342204a292d1423444c9752962c453a8e2bc519210699674e42d4b113926484847a4224223c850d349434c4d943256518518ce10a264a730c15a29cb1937266334588a9186a39092422bc9699683821c21d470a516222c8f15a838568ce11e518af02c50730cd10d332c8994b4a418324c6489b2e258c5392b0fe618911520c634c4888d15255c14a29c50a0e2c5472ec408a39a253c65a0a1610fe52d0f0aa28e658a915a21e5d8d34d410e29c1d8570ee154c32cc2bc2d4768658b32bc3193734c34d470e221e5892b15a2342cccd1363246891f4bc02fa72af8932ea2bc9694526e438af94e344618b327e4d5230d112d4d44688520622c5d94f30a18c548671022cc4989b2ac2bca4830d211fc408910b151c648d12962546682ecc328a8289b8e21869586196612297848c873122644996326e29c648d119a4ac579211868389492150c4fd0f1714b41623248f152214949231563b45692f16624d3145c41c0a329446976438b11025445591f11e344a389925e93832c568b3102166b08d329262c41865a962bc4790e15a54c5d04191f2124b4c08ab15e4388f60c2ea4b4872964a4838af14e4ccafaee14b51c968ed19225850c8715c51da10d664468931153484054a8a7697548457969292534b294724a4145992d15f2ac938319928b84d8939564b44690719666854ca10a215c4085d2aa4d4319450e260451ca1935324659911a2485131470a108f295430ce156438829a210a4e88ba9628e9684e99a4d4c309aa3e18ca597728608f30c2a51f2669b92728cc7)
(br 105
(br 131
(k 9 31 0xb091d2124a4d08bf0ce644b524a6041e8750e22442bccb096484a885a90f27e2a48e9792ea4149392d32253c958912a2484810bf2349985f94e16448c63095147414a18b525a246909132ec48cd10b095212c4846329a1c44e4969321024b49487f30e1c44690924cb389c94d11a47490a02544106a59a22562ec1e8931521fd050439325f8438bf10611ca30b51a22a43895e0bb5846889923a48d25051905674a28690ee1fc5f871202144498af10e2c85a8359060b4ad88125643c4951d0732ec4852911d102898c78960635143f8d11325345707f28ca112b2744fc62c43953272af92d26e10612d470610e650850a460beb28929792fc5194e5b85f84c93f11e534295050a92fc4149d2dc488828a52ec3392313f1321e4968a526e4cca494712a2d4a70bf26c24c56cb729614c5f95eb589282793f20a5b8bb1224a50b08796e4044885b92521253c3c9130ea4cc5494226c4e85314e2fc8598e28628e2046894a102518af113224818bb10f2d414482aa214608f2643c8bb23a29c771a21d463a0210244c5f8510ee514438712024945916929a50c21e4796b59c5355308f4243c89b10a28c918590d1514539052542949c9452a256ca38792062ec3b8bf09521c4d8a71812bc38a422a62bc5a88110a0943b8b708211e3c86713628654cb4895216534aa9792be4384a94e56c638478812be5185d88518e19c8997f51454c49a065085f95312540c878a3274c3)
(br 135
(k 8 28 0x8f2cc2ed6704e92d59c0bc9914a619310b319c24430c8731c35821ca74bc10e53a6e254978d107651c4086323c3c87f1364ec59923212474b525620c132498bb32c2ec710ee0a7294a88d12125249a94d0e21544c91a2d21660e65387f10626c3b8c70d69c88d0478c74e4989356043c84ca0a11e5484c9961c45d95e08f18631d3932a1dc4088d1da4248ea260538874e4aa943166204993021cc5d8a920a274a890926a2349897e05d23c4a90523a4d49687125e2344e8a916d3b4ad847aa248d2109bade624b095b29e544a48c30fe4243887310a2ec418598c32625f98126a4150b0a90ca23a12f5553930a44cb508916a2e81acb55c42d5650a11c4288c49214b421cbf12d12d17e9c935264b4840897ac2264264bf0e213490b1a234584329350922cc584978ba1c45f8511545bc2652d2744e49890a1522564289f88f2644ea0a2c2544a19311065acb488d29e1dc61909534b7)
(k 9 28 0x3365983fa56cd8a311e20c584bb23a52ca190128e1dcb70a908f0f21d43387725e2cc991465f84fcb72564bc5987e25e25e5ba6e09f96e32caa93725ec193315c2dca398e08615e52c288a51466396f0a19325f9052522ecc312f2a211e9387712f56c4194f2665bc23d4712f2cc31cbf136b5851c9b8c72fc52a7626e1862e24d4259550f24c84f06910e548a32fc404cb25e2442dcc71da1065285b9711da59830cbf11a3a8bb42c0cb51cc195f10643849d5f0594bc4c8670711325789393a5b82d52f5bc858c32022725b93f132a3861a0a4b498893a525cc2dccb2925342dd2f12218e2dced2a62cc8f1134ec4248d1763184a53f18e498488b714a4c4508b324e2ec21d0148c1351528996e31c29887122254618a79965e42851d136085276899662724793109aa265d92d12610b4dd012ac53829c4790b31c6592307f24e4e49a97e14e5a85f9264ac31d4708f14e61820435859099554bf11a4bca195126251c768a114a2153f0bf2ec126548bb1c503)))
(br 129
(k 8 25 0x19614e3f9310c34fca793b15242c5592f26a5a8471222a4a788d2f22b41326590e216358618b21464dc64956196234568689569889aa3e146b5826cc32da8389793110b30c569625f89aa8627e49811c4c46b0b25b4b58932fc8387f17150c50a2e08d5444e8a11362645a9531564eccd91726224c9798921650c5490a09b30c4e4bf0c617e4992f22e234858ad2862a48f08f93530cb324e2a51f25e1569b9134148e9131365dd252ca1848095b28611f4c4938b2a6e5244dc612022ed0b05194b47c97aa626e9d8978a615a65842cab106404d10cb11e2cc64a2e22e5e46491f146554ad94e0a625e4048b9652ac47c9897650c9d88f53c13a9b91f19223e5193530c4d4424c928a26c29ccd1522746891711e15cbf0c341c1922949a89d2761dc858c357c8f92f09b2a430ca70c920d4713b0a94bc9894717e20c5593524cc7)
(k 9 31 0x5aa1e16e2d4a90b71fcbf8ab2be51cb10a94dc234952da2443c843c5d87f29e57cb69252765149493530e244b111a1e4918ab20a4fd670770a948c498b50b12ec558c32fc43c850b117eba81dd0f3066ac9195f26e2441dcbf04f4cc3b48d4bc1644bc7711e4382625b93543c488ab10e2cccd1472864fc2ec472662dc51ced1054dc878bf31c2768796d28a5d49b91710f0672ea8b8c314a14a638ed16a1da48a622e24384c8c741443c9b8872c2404648c716a2a44c8fe2ce5542dd3710a5843f94f27e31d690cd4242dc50d474942c44c4bf11a5f4828732462ec64a922aa948c218e26a495371664044287310e20c5d94628e60c2dd5f2a22462b9491091269584a4b75dc5253b12942c4fc5f89330651c438af8c35e4949091514ec3f92321617e19c204b70c62943b889a7e2a4578afaa22a242c5b8673b487ace4cc470bc8c327261d6711a4ac3b8af1163449494f14e2a4d19095b410e768b3992204688204771121944996e10eb685b99a1865f85b96a2c82388d45c2dc62d1705ba2e499771463068585fac62768985fa1e1dc4dc7f2660392dcaf1ac57c5091e4fc4e98629a8f94f14e2bcb990f106306898a188324c484498d1122274578811c43f8afa2e2fc25a85a960a730ccd0aa94a5484d95b1262a499a722c242c56896a020c26888112230e9c87113a3345494929ab6851a4e22e1924991a0d14b48e8690fe4fc8994b2d653c8b894a0a4844fd610aaa524dd0911609e4fcafa4a2c25d4b28ca0d12b6c18a315e1fc8f9af065494a788b4e4b709fa8642c54899aa6298518619a26453b010a508892c653c898cd2dcbb19626cbf9550832349c85085b8a920c932ae2049d96d1222fc53a8a24a4a49c8af0af52c1465296e29c294c30b727428c5d15a45ced31d07)))))))
(br 156
(br 131
(br 99
(k 8 24 0x6992f34ca594232c4d96e14c488a917e40c538c90d34cc76819d0327c54c8b15f2ec4fc909f6063484808518afa4a40ca693312d43c82957284176c1a262ee5791f11323a1443295f20a534b715322c284698af2ae5b4328e22be4a4a691f0e2689861866684589492623a6193316143c928a0a5a49c77a7614e1da5b8fb2b428c19cc906744ca589b0673ec214931a21f65788b25a30c52cd305d0c31364cc459765b41e8a71da1424f8d10a12bc248510d250426ab22426684d9412dccf)
(br 71
(k 8 32 0x1e65b9592ba51ca78308af1f6a088194a15e99824cb50999f6529590ea234234b72962fc52c7d93333c52c7da8269851c9f9e635ca387534d4b1365242965a9f624452cd11da186648619462b422c6199e0d32bcef13e15914659d732ecab94f15940c2ec30cd319e998a58b72fd250a314752d2d0bf4eca883ccbb29a20c4f93b1a22b45a8bf2524cc9b89914a2dca28d309b54c81a4e312564a98991a2544769731f614730c5d8b726e4146b9532eeb796524e322a683ccfb4bc5853b29615e99a1e24a34c9b9532821429482b13622c288690ef1d42d4952a217652c34a6616a5784a99a266468910f32a422c6693214734ca50932fc22cad0cf1e664879a4e19e34d2f44c2525ccbb2ae43cac8fb1462fc9793329640d1f)
(br 57
(k 9 26 0x29d0505ba46699412ae26492891a963b440c8b2ce1a658c768c320655c6594b2ce63d590c34ec2fd1329e13e3bd2b0a733c40d2f14b2469994d0ad0af264528a91f61a25a86894210a6185949f15e2dc968cb1da2fc7789d877b0e4985b9ae30c1c4cf2ec2d4184a51323bc458a910a53cb488d1a20bf2dd131f633cd308d28699a5215a3ec5a8a5544648678798a899e8995f14e53c97851a4622c3ccd70d150c44d3b10f3ec35d571251f643c9092314a3444589b40c334648d112229c5a8ef2fc1c443cb730c26ca88929de9985646890f2dc2d52310e0fea182d52b30c61d2f08b53c52c979f626c7784c99e2fcd354c14a699554bca695f1464a42ba79a422345696e2665386186a2fc4f85b9de31652c9999e16e2e8899921593451d12149422c578ef10e33c5f89116457c46895a1e53c5792f11627c898a926626c648ad1463bca11553b44ac688c319a2f6aa8bf20a60c4d8c913e16e799332ae918618d30b24945095128644c56a060a1a42618af99e25e769233ed37)
(k 9 33 0x6982dca11ac349472463b430c9f20632c4684f94a27e388750ce24e0ee6990e16a4a8d10a3324668678a196e3f8668cb2a41162dca110a544a70b71a67784a8a90fe5f8529430c1ade919652025844bd5112b3446497b29653c7693325aaa8538619a632ca087115128c6488d3ec4dc0ee9b89b2dc5d83f92614a5483525e16e6b8a199a2464dc929410ea2ec9d97e3b42d4528a717628c668d10e217e43c9f8d72664754330c35c798bf21e4749d92306b30ccb0d31862ec468a909929cfb0d32262ecef08d0872945909296a5649085b952b391f194568af01fca528aa089b0aa08319e308cb214294a70b73bc108310a2518a51964fc979672aa47c7d83599e1443f8551766882e95e1a25a9a906516a2c8b0b4208b584578a71363bcc89a960420c5389315e26cc68b5484294c685523435a0c252ac25485d8651d44b4548bf0d635c6789b11a6684c8592b4132b08af11a2b4908e227c50820cd70b734c2ec870f327c2eca30bb49c34ca716734497861a264ec3029f8d32da4eca78d725a47c939411a24bcfb0a73bc2a4265ab32c3cc65aae142678908d12fc2ec6192d3342843f8490aa19c2889b0a52a4968cd17e1a44f8991165a897a662b8568b5085344668bf0fe3bc4589f20a29c4d85291a644b0871545290bf0ed19491))))
(br 129
(k 9 27 0x49c49c9995112534c49d1d19655867a8e294398d721e15a4993f10f1963444887314a0932ac9a9050ab28e4cd2133c6492b4bc6f44bca392126a4956113549c5290f2ae89889853956328baa9632c898ab28e33d2f1762c29395127e35c528c926a4749288b21c918a88fb2ea264458b51521fc43a3e21e49c689412ea58c9f94f24a414649332a255c8e92b2b635c9191f3cc4cc5449a88b2ac4d8d721e6186788f24644cab9631565dc33d272a228c2b45a84393228c8986515248cbf0bf4fc3ecc3097a1ea38a888b1a630cb194727e49cd70b1a4e34ca8976a989395729e3244f8f312f2ac35d2512133c2865a8d11864cc4c91e19e51caba2629e35c8b515471e621cb294129a414a993f2c65249995f14649428d2309949ca88a88c947c29cd10cb4bc47cab0d72b4494768919321868792123e11e6b8a995a5f86184790e89a6e0874bc9d855d6b2264dcab17611e9393f14a27e49947196718338af99620c7d86589b8ce14e979560a94bcd318723c44ca309f24a18c898ab0a534c8715f25ebb85692f0ad58d3b0d354c2ec414a90874bd47029c8d2c24d44290f2c6494a28ce10e6999e26628c9313730cc7)
(br 135
(br 99
(k 6 17 0x873ec5795a5ac538678d72ec969331a61ae4989792d27e1f62349f32c3ecd109f3343ec599929e8d67692f29e22c82850a2627c498c919a2b44d94b1765b8898a130c2dcef)
(k 9 33 0x14e35c2dc9320a254a48b325626cd31922fc978c32964ec9984c9de33c2bc35d2b2b48986789795e7d82b49325e2344a89b1da3ec389331a22a8528d7286a8811c979a633c8e8131924cca591324214c534ad21453ca189b122284958a5186344c78750a6254a68c9132414a58bf27644c578fb19e4584bcfb12f35d670d320a15a30cd725e44d6b09595135c33d4312f3ec898ef55c16e2294b12a2a46692130e2ec114ef15e2ae7d8c90fb30c4eca70c952456d2f2667984b49e94b20ab78870870f329ca39f64ccbb96b34c468910e232432c771775fc509010fb44cab9674bc2d4b28d13165343249f11a2bd3112f0fb2ccb586b1061a64c91349c3ccb70b33340cd27a9689692622c989572ce414468ed16eb7896a4e5d8ad0bb1922dcd712709f4ec898932623245d8ad2965f832466a8e5645b9312967782b8aea8e4047693f0f34f52102d52d196a3869a4229cab9671ae4fcc30fb07da5e6994329e59cb59211ae1365b87d8b62a2a58a68909e65d85b8699265f8968b722c5687da2612677849a66a985393b15a2dc998bf47c8f14323a5acbb94d16a564a393313e06b88a49c958d1262284a18c328e5344c88f2dc4756b2662f64ad130a39325f8769361324ac9f05ba562baa9a5e0619325a84f94a7d9a641444c5b85b936284458cd1f630ca89471926782dc8d10a564668390ea2444a8b596a3245297718315e618a729e11a9984c9433eca38a692f23c2867d9332564f99611e25a34cc319e5443b83ed5926232c9e9212a25386193314e4d8711221325488d12f324668439051474842849b2c21169889fa26262a884596b47c4149091e52cb70b71a6939e60d116a24499865296799de1961f6678bf0cf44ca38ef2b537))
(br 137
(br 119
(k 8 22 0x1325986495e2465a84397e344668bb0bf252a38558bf4ec2aca3893146344c70a634cc72663244689328a1923986991e1a65595125e25428cd119a1a64c8bf0871321ccb533c23c678a30492ec545270cf264328730bb38c2bcab0ab344f315911a474948ad2a64ec6395d19a28c688b52664bc5f8990baab851d2911648c2bd3d17147c9f846aea5545655d29e4bc1953509f942958578cd17633c9f95d1e648c9aa4214251cd38cf2565a84591f11f264678798c228a688a28994a45145596aa08b99291255a455d712428e89a8b5544b7)
(k 9 26 0x23d3f294958632962444a8a10e626c4596b0b72bc47cc309396e9b8438ab10a1cc9385b0d626c9926617e5183f8bf0ea2144889526622c5189b26a2ac919964ec294918bf29e23c998a110e47c93a5e08b2b4488451362944288914230c9299210e498928690e21d49d89111616e54822c87324508930b596e19c4589311e26c9d96d30c9998e0c72bc19c558b798e144ac87111a15e47885152978bb18f30c15e2645a94a2ed47061a6e23c9392f18e2ec6597e3360e34acb31424a4828714bc6706b4741458311e50ca582c92f2864943f89932c458c311d4fc49ca793f0fe808a188f51c22c8308b2865f8559765b89f92f1569d81ac928ab2a2404a088d2dc998c309951c5d8a38ea26c2649105d2542029b9431362549d94727e4bc469410a22cc34ab21322345ba6a679a60979925791f17551c399922844297b16a50c9a94717621ca585da7e176338218af11e19cc733c2a623c8f98e5281526395a4d433d4319a15c688b313f32c5a95125e9d832c870cf23cd30a51422bc5a9572a24d45593712a6183392f0fe5182ccd326421c4cc578a9116a7867a7e49865a4615e939f609495e15e5d94331e33c9da3e15633ca7a4e15747c7712911632867a8e0ab2bc67ac212753ca39432aa22c39aa616e504458cb136264648c338c49ca391e24e2b65595328e194fb14f52c32c2dc8f28647467a7e156a284accf11623e9f8939562a4718cb11e9b89f8af24c51c67927156514719374bcf3))
(k 9 34 0xb506195e3ec488cd29e2146b84c9213024049994112230c929a622ca885b8bf1ae3353f0fb2ec2ed274148f86b82ad2715e52c49d2b28e1ae9496b2be24e999412a222c61a0a4944a54f0d7069a4e5ba6e19a404649491f64ec978b754c2bc5d8830c255c5a92714e2ccba89ba4226497a3e0b71868289325e3ec688cb1a62d45d9532422bd3f10524e719e656c938b526624e919612521aeab94b2765589b14e5fc929432ce57c6485b92118647c5655115e4b4a185ba469b8b30b7a025d89baa627665835cf34bc2dcd31c62fca302bc80925166798cb1a22445723e0b73cc730a1324698ab132678928799f6544a99332023445a880a760be8f88fa6e23e4c8799960d726e80a5e19e9684fd1f30e5ecb98992a652c9296e20a35c9792d16669880a8a25e4cc2dca54a41768f8529f6618e317e4785f92f1a64ec48cd716549c9494f26633ca8a3a1965680e25484f976324578529962cc619f624e5589b99e3446689325a2dc5692f23a638ef)))))
(br 135
(br 99
(k 8 33 0x2cc4c48e9171f65246689126a404908679da5687da2615a44c408851c4498d312f06ba5e3ec8f2bc2424244f9f62cc4d86713344c7790611e34cbf0a190b14356c3b9a612c8f94b10944c4d94f1de45cb70909f64c49e8d725a5248e85717e1944996b19e34c5250b15e45860cad3b498853112184458a103653c848a51ae3bcb593b21640c9991717e2cc44cd115215d4312623c6489f2ec2060c65851715542c9a88b2942a8599a613e4d8488e22fc5784f95a1222a48d054ac2408898d121653c2894b15a45cb71175344b44c51729e4245791327a4846b8fb0ca66996065a5e4d4a99494ec8195f11a4cc4ec32d0327c419271312be4d8b309f2ec27cfb1923bc6794e1066189685652d19a295910679429e8b7382124569491a221414232d2f58425e9e9994144bd01068a6e5245f8cd2ba5848095f1264cd810b093d30c538a98d31962ec549f62b49385ba3a4b44b52f29e52c4590548507)
(br 155
(br 101
(k 9 34 0x31a6a4c09572c43895120a4249e92123c8384914a25c23ca9079a5ace8a709696229c2494d3024248e935264265610a633c50c205032fc16a479a618b2042e2969352648e9312dc2642d5612564ec548cf16267499a2616e578ad12f14345c1dc8ba164f44bd1315140c838859f611e99885a760b725e539172164cc2dc9991e0ce818a892e58c63cd30fb2d4f309516a2164b88b95e0e42649b0b12345f8a7099214488ab8b713229c29c9b15e5699e398082588d14b45a5350715448293d1355842d50919d23a9085b93d214650b711e29c6687913e25c5787f26a102c093320a2168489a9f633aa884a94d4c442858a7a2d2214b89512626883988f4845249889aa42b09865a8cd2da2fc858d30f24245b88908927c5789714e0d44690512f4d42d51d0c911a54884a5629411e25c3f88b1a6b893311a5f42090514a7049a9322ba54496a9223a52498b02157674b8a2613240896881a624ec8489216e428a691d4f42145a8c319e4f42355114a90842971262688264b712f44c4f94f2ee16e799030f34ec4f4a395930cb28a4a164cd610d70964cca793b1861dc398cf08b25c2a4a70c3286848af45c57)
(k 9 36 0x8513b1213eca59350fe214c30660e68585ba5e29a4799d03ed4325645c9891d26a2d44587f296618af25e42c630979325f97309b4cc2125b8a51522bc5f95527655c9a88f33a22d1305b9a71168389112a294554a714d4ac988508a5262619670a9a5e29a9e9432ce4c89790723c41c578a70a94bcb393118623c30d6b35658c25b060bf242a1b161532fc4bcb52564c49b12b10722c4da2616a9986194d19e1c4c093526213c938a93ec41c5b9312142fc5b8fb1864cc3ec8f27c2d42fcb742c58427cb54ecd326a4b4a893110a484468619365849e8c92565345092f2dc278910c31424f4488e62544b8a914e2a64bc8592b12f534a78a71862544d9a633c669491492c4578fb2764ccd70619a618c4f917216344649352622625fa0628e41c9590326a4ec8b89f22619e3988596e4745a8bf2b434cef0b10b89a2584449172b2544b714a484988688cf214136264d12842856d0b727a4d48ea9a2444c49692a1164784c8b529c26d9d0992a428e554a8a4253425a534b513aac88d12133c249272665245351d0e225a4c93527a3444293134c1365b8a73242b2968aca3a4ec4d9553b25241cd4d15d4f44c48512d4d45ac4da0a334a5852cb744c214810c1a5a132b49592626889892d5442a27d84a94b28ea993b2ba33c8e93d4841f69093b29642c4855127a6844c86729a524459315844c429a47a168b9862ae13b4849a8fb29a6794928e0e4529171924cc8e88b11e5683993d2961244c48529a324b08ad2661a22d49f3bcf3))
(br 169
(br 71
(k 8 29 0x334a48599332d62bca68cd1922ec9e8324b31323442c4ac93d2ec699e625e498bf17135c4f49796e1f61c46982b15e22c524792b245c4996b17e2ccb38d730d2d10a25eab86bac241c4bc79a0a1869e88bac2799571261f66b8bf1a65742dd2f0d35ac3ccbb1432c445d2d05b9e6ce84bcd33b43b5270a19a61e65d861a0e55c53a8e1513ed4b12727e56879a7659c2945ba9e9083ecac8d31ae2fcb3a5a17e5694b2c253c82a160c31f649c5da422344f4a533a2b47696b1323244993b2ae424978bf1de8983ed2d07f30ca192729642c9e89920a0acb39092ae41c5f8969de8f896834d432d6214ab88d16652c9da424bd010f318647c7d8932162429d89927e534a49330f34bd03)
(br 171
(k 9 31 0x2bcf30b5204a5a3e44c959492c21868382e96220e5f85d9613bc30c474b71766b84d496b122ec19e90ac27d9670b705b8f327a215a910239a9a0f319e45884a164ac9d8fb13a13c5d8af2cc48450c4e9e644c93903082214a393f20ece8a185ba6a51cb294b14a4fcc892d2922ecb39132022268e880afa42483816a9a56848491a8652c8b93b24e4ac898b0a7a2741c50720216e8494925a47448c14c9d2b46048504096ea690625650cbc96b292604b091d0f34f4a58bf09d1fc2789690259c8990120641c3cd0513d42427a798a921252c9d89520a2fc898af15a41c9185fa0620e7d9164c8938b70b74f5212de47cbc9852ca564938b11a210aa89e66042dd2b31a20e4f50903996e808c4a0a2646054904090a8e84f479b122b4b39494b40e22153d21648c4f4b724e6043452b0b7186968c093222e4b5496944245b8a51e62a49f9132560990d620cb719e458fb2061667786193a1765f88ea0ea188e92d5342b4344b09212dd9d12444c1fc334af08f9165b92727642ca58399de14e3bc3b9767990313f41c4ecbf2ce2b84f4b70a52cc668bb27640ca486184596e679672261667788f89510a5fcb98ef0852042c49920a5848b94b29241c898a5a4e38a286cea3a798798bb0cf4b4fb19419e3f8bf14e35d2f)
(k 9 27 0x9a98649c4fc9b1ae24c598d117e0646989a96e2a44d43ccfb0a541d2f1231263ec30d354f441c8b0f320e4f5032ca1e68285ba0213d33c7788b4244bc3887995a344768a511649d2d0b108b2dc688ef1860ae968bf2122cc2ccad0b74d42dc69abea1830cb71663bc998d11a6414850ad286a4835ca91a23cc4ad272962d481885292414405072124ca762cc5a85b09e22c5484c9da234528532423348b8b11ae3246185855b08b35caf8711865ac8b8909514aca68cd08733ca59131365b85b8d312d2645d0cf1a6858968b11667d8575072a2294588c926a8185b9810d7484688c91f64288e93525a778538992c216a838539272cc3b8c911a14e528a90e2136588ef07f2425ac4d8a6ab608a9696329642c9396e7990210e35c35c8b92b32252c4da165ac999231160cf5ac772260d7334c8835d432c69e9212262166794b2dc50c4ed2158459c484d73ec2261ae7d87d90e2264285b33c76517152292a593b2aa294b592b2469785b8678b74bcaf020cbb0d64ac35c95a5e5b82f2ce16e6790b2765ac7d8771363bcd30d705d34c7797e19e15e3ec959a645cb587f16a544648bf0d32dca70931322945394b1666183ec6ba8615a97a0615e2aa3eca489929c2c4c91063344b4d325e26a678978b744c34c5888b24233c9d92f0b744d431a716e4d89a94315e618564618cd19e9a93d1f61e4b193b47c29c8fa0a79834d211322b4b289b256524818af2c65a42dcae9653064155112f52c2fd3b1de276898578d33cca78a4a9a47c2145892b0d32dc4c93b0d34bc4851329a1f68f8ef0b140c4845b9e62a22651d4f44253341c73)))
(br 142
(k 0 0 0x0)
(br 78
(k 9 31 0x2464d53d1f6286978125794d449cb71433b45ab124fc89a426942b5993b259462569292644488a49322422dd09090aae44c9f9332ce42cb196b2462b4b4965122e28849a25c43cc2cccf20a44c9f89e9865c44f483121644a78d31324cca49691a24289f88f3222c456d2f29e344809092164cca4ab229e50c829011164244d51316a344858c3266525510698a72dc40d0722626a389592a22b4668699e61a6458ef11333c1c4fb1da1e650852d3d30c4056916a1133cc9e87d95e0b550d2f12f2dc51ca19361e6ae8568a727a1f6388a51da4186190a186828419161861169e8cf24e16a978851f683a422462be20d4329e42cb290145c1867d8b31de35c9190b42434c33cad20e4253313527a30d490c326a68ac21431e6344b3a6a5c4242a1a4617e8583cd350995748995b4bc24e82a0e2bac684d4698d1584d298d2a2b689f9352ae634ae951564b48aeaca0ae8b8458fb4248f92b0f34cd9d0fb1352cc6b86792a11e698bf079ac25b8584f3079a869088517e55cb394b2066183cc751864f45b829cad1444899a15a58a624b42dc33c292c89711526992b19a25c5ba5e4c442c69856a664982dcd36744c48290a484132698e21a62b4fb1332be214538d116a5949e95917e34ca39361661a64f43994b1665f8b723c1a65989796e524c694f2d2544769091a2334908359f62425aac2286918584a89332924c50b3bc2dc51d3d2624842b9160b72ccb588f1a248c778bf55c2c2544ad1f655c33d3d44c35c57d352fa5648b947246584c30969f634c4595b23e49c9595919d4ccb287da1252c26d2315a19e8985f9de8386187da5a186599350a60c32dc8b0652644856d15219e5694f0c345c30d3308b2444f44d94e1864d4d312d20e2646996a0a74d4d13cd6f)
(br 176
(k 9 37 0x13132c42c57a5e1e46488719a52c2ccfb1424045d897a0e26281897a261a6828ef13130c4fc28e98a7a5746695929e41c99951226798a695a0d10f329cae8bf1429790529a53c9988b1863b484aaa0872cc5692722e9d84bc5d1522b4b50b70d22fc3c87511a2545094b22e2be6b87d9da10689865b1628e578cd2ae1966185aa0616e568599de11351ccc96d3064145393d22e2b2b788b079544f30af9e634c2d52f1ae5647da0e908578b71863349905790b1da174de8852a24041889f16a2b52f5241e4458c587919aae8a517e44c2e8952645754f12f0f419a5bb0212f32cf31da0ea458fb4d46055f2b213222c7d94b2bed2822d351546b48511314b2dc48cf319ec6832d3d25e9d82cc9da7a3cca18cd30e5ac8594b13627a54879a9e3ed2709e93b13642c228ef1ae3b44594a32d5101e94e116659920d32654d0438cf1a25f4648a10aa334ac94d2cc44cb74240a748d350b33cc7d94b22623c8312345c17e2541a87f302634990b333ca69431163bc7d85511a3cc4f9351a233549065a6a6183b56d2d40d34bc45955226848c9142604548c341c32c618870ca24c48c89882a86286af96e1543a89f0c313432c950ba1c4468979423345f8ed0cb19a818ef0cb33c2cc276678d32be5a86594a23434ca91872dc1e4698a71262a48b98711e2dc9f8556dc16e4bc4a94a2489f8c312a668713cc49c32d2f27a1366689518619aac8d70b52fc3a89799e29656cd795111655c5393f1ae53c9e88d5b482a0e9084bd0915216a6589a8991525248b8b510a49cb34cc81)
(k 8 26 0x1ae2a4932122cc93851d3127a4ecd319d4cc32cbf17621c83850d3b30c25e6596e19d054a62a695f20262cb69892664152f42c7784c5492425689d90532642cb295530e45cac8671a653ca69491214bc999e61593cc7d96d2ca5545f8d32662129790544c1054f4f347c4243cca58ad16a1d58d2641f6a38c316a1e5473cc3b88707526cb3840a4e1e6648a70b32ce698588e21e650c9388735a624a49762165f85d9de2166b82ecc30d350c8f96724e1c4998bf2be35d0713d1874ec8bb2a18642c4faae28616229c549961c42642e8cb0e26988597e4cc2653b0b34042d43aaaa1a63cd3d4bc2d45f9712421e4389172ae22c588c917630c6b9da27a28e19697a865b86191f286216988ef0fb4cca78d714934c5255f12f4044bca19171deb385e4b141d4d0bb1693cc5b9071a13ec528bf2b52d)))))))
(br 129
(br 131
(br 132
(k 7 22 0x1ae518a097e1d4b50e259c8fac6554a392b11f29ca18958b53ec2d5531532b42b49589f4dc4ac5f9a624430c2d4d328430cd10d30c354ca50bf2c21a65a8d715a45ccb0d719e30c508711226485189f186544a08d10c3254489231da324528ad2ec2ec9d85da2e26c584ed2a614620c564a114e266bf99e1369788111719e648a091735c6589992634caa826d5f30cc7)
(k 9 27 0x4f98e29c3a98113213e2b4bf0a92ec2ecf30613122245289114229c584bb32454c4ed79176588548bb09f31c798b115a3884f8f314113655d5f68421cd108f2822fc4f98616a44ca789125e186b18bf17631cd30af99b19619c538c72d69795717645c8f93b2564cc4599e11e09627c5d86789f5141dad619e768a519217e17e6b9024dc4bcc70b1144324a949c22e6395f0bb2c4a09472561172c4d715a18e2eca532a14e4e84f96a13e13e6597e14aa9811e3a89f17e2ec6b93627a4991f22e618438bf0e22ecd30564a393667c539171a6619270cb2a4bf87f1434bc468ad08f26651cbb0bb24c8f9e611652c58cfb0bb5642ed1728e186af85d9a62fa929272561531a65aa822a22d457d4708f2ec4691714e30c5f94151458c49cbb31ccf4844bc9d89f1e632c918d31762a6618a924a2641e6a9858b2248cab9222a2938548bb1922c44eda124e534c69420732c4618a51523292b28e1629f8ac8c7196276619a219e3ccb50c76051d069aa6584ad93d35ca28b515a29cb38bb25e16468a4624c639472762ea998baa8217e514768fb19234c91a4e4ac58d171815b459c8d2aa50c9b95152433c8b88b93d2ec6198924609b24e1d4468a313aa089f5845485d88f0a931c5f9471a61d4528518698ba584c30b09869b8cb48416aa09372ba27c4595a26e48d4905f8cb504ae8ad14235caa8a71264cc618a914148c990b526e27461a56152a686188d1522ec9194d1e61864f8a547c19e1865298e27c9389916a4ec9594727e8e818e56a2e2ec26cc32664fc548a732501))
(br 121
(k 9 30 0x58c3c8132478ab15207927d251166584f8ce15653cbb0cb29c23c4fa7e0e62ac5999214eb1a2e544294568a91622d4668c911619c3c93f2ea20c4c8570e62051f13a055a6e14a57c4e99911e8f9332764f94714e166b98ad9964ac29d5130c47c93aa624e0b34945d85a906a787312e24a65857c92a9e30d4514f11e4ed7f2b624a9f95709d28aa39730909064d46497f2ee55c3b8c32b62425daa61165383595f2e62ec1dc5b25e58ccd88b47c4152b33c29c338b316a4bca593b2fe56c9587311730c6593f19e50d1d13614349caf94b14a2a4a793f25e4dc9190b186698828990814fc9897329625c4988119a4ecb1256192264549552cc4c4cf24e132828658a7484a888289922d450cf24a50845c929272463244b9629b82cd6128c2c49091754c16640a3e11e5288b8a9a1647c919351964fc598932b412622ccd2be25c518a714a4944c93a08f16625c519512661c55f27622c2d83b33e11e858671362ea98833a5622ebf8ab99e4fc4ac80a3e61840a3a34cd7)
(br 101
(k 9 25 0x50c928bc94321624ab393110e23cb89552024f52f1860ad4bc718ab44c4953f0998f24dc5053f166102929311160588c62b45993e15922cb997e4f4978318e340427ca906509e55c488aa26227d3f0bb4954309f29c50427c5da423244f5011524fc618ab0ceb68b0864a4a5046353127e26ea388f1312ec4bc5f8b110e264af9572d24dd7117d0aebf8af9330ce1550142c2b43192f0ab2922b4a09331a2294668b51768592127a29d0945c2ac17327d3f20a5ecb494b45cb195126622e52d5714351caf8c34749588981928ea5e4c425d1326a29c33890ac227a849560cea182356145c53cad96926685853a7e12f42ccd94b2264744881548985fa165595b10e59c7f14e19c8b93f1162eca1a4a4ac2c4424989332c68592b12a216828a190144c2c48d084992a8895a6a2b213e97a4224253a8a13e242a291751ccf15f2aa4d46997d0bf0c1a16979210bf584ab95f10e4f499a6e0fe21cab97d13e56c6992b26e239470592aa9f85d9f62cd232c49b8cf2165d4c8971125584a38cd0929621628ba0a1629e9512020e61668ba622465184ca1216245d2105729445c4d8598ce2944f8512026189b858a424fc808a30b1494a08a52125848f04fd1721222c4b8a713648d452ec5691d35c60410e2ad2f26613e50d471334252129a414858988524ad262a194127a3ec5995911e8b83c8ea19c4244fa4a23a0f27692214640884a2634c14692913344154af8d32125ac8589135c4d492856a124f4988650ee2142b48ba162044b88d09f29c5985695622ea784f4672a44146b85f26c4dcd311712f2ac27c674741569791744c45c5391e528849170f22449a913334c7)
(br 146
(br 81
(k 8 23 0x1fd8317e9a9421fccd98611d1fc990d729430cb11a22d435cb30c72765d855c3f97528252d1f2ce23c8e92b2ac47ce31350ab31d2f12f29c14e639812d21fc588b51763186b8c70715d44d49d2c214355c7f2124accf0978cf50c47cc0a6a4ec95b120e318e8f89a8bf17623c4d47135ca1843a5ebd8649370c72825f8bf99e1c68f89793763438c678e62feb4887064a3e618339764ad0b08fa8618618663a6a2eaac8bb0714748486325629c9ba6609d2fc2be9b98e4d831c9f2562ec31d3523a1746b8990f213a768b09922c44d84494a1022c26b8ce0b5614fb13b50c1e4588a51327180ecc70e32ecb094113a50c8749c23c638650b52fca9)
(br 71
(k 8 21 0x17e3b45388b15226ca494b424cd93f15350c8589b0a134c548a78ed2fc5391f2ec634e311730c33d8f15f5649b8810ad10545c5387924e2a49b89b18612134c679531225acbf15712e29c939c647c6884f9130fb2c45595f15249c2b4e318634c5385f0a947c4d8692ed7f04f94317e2cc3f8d114e2a57f12234c24456a162044385d99e6380ce5698e5286191706142c4589f1325243994f10633c20c174812fc538ad0cf2ec53c2e84da7e61c568a513a2a44fcbb2c430c30d214ccd7)
(k 9 32 0xd308b96650cb08831943f8750cf274a985994e4dc8f8630e221c4d8a916728a684c08751675849b97e2944dc8b98611724e26ca787319e2a43f89f5840e2b0945274d084e9621625ad5331a17d2c4911230c230cd30b5966a08a10b316130c6798b1d42c4918a94dc529ae25626c528c3122688558d119e8e8ab22e4cc9188b2161e4b31124ac1f86996a27413a6793e4fc8f9531f64dc4dc1fc67a2e6188b94a0d61e4528911323249b9ae13d49ca70599ae4d86b84f8b533d430d32a44acd104f8a716a4c4908872165585306747c4d89728635c688a52ec23a5144f9660ce958559f618ca987927e2944e8d123e4dc5489b4bc34c5653114309b2163399109f4bc58cd323a509490d7504294891452d25482a46716629e5d8ed10e35c69ac22ea294a496326214438927106504448911132a4c905da1649c27887286684325750f230c328d304db0ea08aa14a30d210bb34430c4193a6390a1a625e45cc792726e1028fac62244d8a72fa5645d85d94a17e3884c4a531c4384fc913245892b38c33c2fc228bb12e45c848892ac4d45faa626a85819d351da4c8b50ba12e19cc90b350c9186790e2944d47d94e17e2d48f8539924fca18be9624f88b15226c45cb591f2a614c9f85fa5e25e3f89109742c5a85f9765f427ca51360a64bca738c1925f9334dc26a4e8909666b82a48512e1424388e9365044488309f10e6785294e0ce4888993b2ec5fc9d04ea421225f88710625e8e876a9626a89864aea0a54bc9b12f45cab31cad)))
(br 97
(k 0 0 0x0)
(br 76
(k 7 20 0x554d326a44c668b123a2ac419472564048b8ad29a26a1429391f13554c2d54d12f4ac38849a8a12a58895a7a14e6983ba3a22ccf084a2e26e8f92b28a34cd7067a3a3eca096129a404d109a8d333c34d6129a4745692322e3ec5489b1ae47cb308b869a3a5848089aa2617e93a5e126848a528e4aca69c60ab4d4b094527a41422d0916a45c404e322648c8e84f96629c33cfb0bf34557)
(k 9 29 0x1410a94c44c51f0c74dc8084f9c622ea58718cf4744cc8b962192474871091414c455a1621245c558459925d4a58b15f438c93063a6276847d093ec0a666a6a19e958a98768a30a32943587691e2044d820d5f28e53c8b8a39364f94b31c2b4b316a2c41ac3b4518b512731c18d331e44ed6316319ca888127e16a4594b1272744844b256678908ed17e2d49f89d17629657c274b52022cc4853329267890a6a22c57ca3102b0843851d2120a2c45a93124e45c9d88f27d37053ccf484544bb27e51c8985729228e99851a4e4149e863a12204958424a34dcfb28a14145c9b94b2b241445d2127a4d48f88ba4e10ea98b513613e5d863a8e4cc2b92b38c26ea087196327e52c38d752be26c418a31762c4298ed16a554a893326a5689899e4aca2a162822fc9e8672626bc9f9991222cc27897175484ad26651c6488b1764fc5993527a414cf23a1312b4e313142c1fc389551362a4528c91624148493d27e2cc9a91d17e898570ca2049594518e49a8629c918d30cf21647ca582d49f38c38c910cf20255871a4e17e49cd30cf09634c638ea2e2156808a51da55434cc722eaf833d170e3212988b110234427d0518e3b4aa8d3524a38a6817eb5a2e17e31cc92967186499e33421cb32261c6908228468a55ad090e314e42c668cf08a2e88f91d4d438c678a651c33ced0bf19a2cc33c4126a5248e8a921629caa92606b33c8594715225c9b8a71565a95a084a4e57c9b9012b43389322615c8e8b50b534c5893621295923049846a2e534ad16657c9a95525615a8f8a912e48c4d9271a67d84ed13554a897f12249c6494d20a4d54315617e9894927a242545011091dc31d4b12119e8e8b584fa762a4b30c742c9b85993313e0ecac899941154a88671563445882acc70ee3164f9132fc42d3716a1fc54a3e16a4cc559c60d60d6678a929c31c9b0cf4ac7d92328d2f)))))))
(br 132
(br 131
(br 125
(k 7 29 0x99ab24dc4f8a31a22444e89515a2d44c92f28613d4a547063ab28f8494cf32419e5a90213e2bca50318524bc688b515e26469a4e1212ec5a8d12ae5bc8f9752b24bc6689914e2bd231594ec2ecd330259c4ba4a27c27ca5082144969430c25045a8a31a23344a8478bb48428450ca32a62246889d1c49d8af14354464857c9b48c4a51f30c28e67894976242618a306ba5256923296324930cf2a230c6492314a4eccb)
(br 105
(k 8 25 0x634ac41893129264a888b0d20e644a56256408a1a9a14a2bd4708b23cb714721c4a8408a29326b89103886108a2d4a10a25344887912a21cbb0358c24dc1d8490a21142c8810d222c550bb1d42ec6505b88324e508af1a24bc288670934ac4c87512a2443191a28a4b49787932216aa084792a4dc468932425442c891176344bf18e11e2ec4a92d24a56c4a52314317ca9857a562a6418338832461d49903497656c638971464ad3315f5fc20cbf0bf256b18508339766b9860339272d42d4c315e9589b17e1592848318e24452c8f0ea0eaae8730a12eccf)
(k 9 31 0x931225d86b08f28c4d99e13323c5b93f45c345630ef136958244cf19428c810cf0c6265451471264e851927126a985b8af1264ad2f0329765345a8991924b89992b1025ec9784d99e60c9395313a2645195715c53849c8d1124b4aa8a51265cc24c5d9171024bc4948914a27460c910cf2b454d5544caf98e2be22e4f46695718e51c6492d2b628e999de49ca992f0b726c4ca860c726d370b51da2dc45ccf2fc28cb989615a3bc2ecaf21c2946495d19a4b4af8912a64dc9797529a47c9292b13a2642ecad0a554424cb514e49d3b0b70a11da468890ee1d445c8f18e21cd712917e5646791f0ef4948b92125618e4b8b727c28c648570bb2dc439571265145fa4618e28a2524b88f98e23c4397625644c3489516a2944e84b10254c4c89f17e4193714648cab8d722c1d499813c5297622c4d8a69121ae649472c60e45f95750c28a50a561769183a9325b4328ad89b2742eccf09b2542dcd12761462dd5104d99e668b530c334b08c92aa50c918d10678ad54ca09232864b49794619444c6797e4dc4793b27e0af44d33033d1325a5188f0c645c9f93314a2fc9584b1364194512e22d4b04c8ad14a94823a265f49695929a3221ae388891224d85b9334dc35d2529624215e6b9135842c26ba2e1292b4a583f9922ec998a8ab635c2b8651ac1842eca5abe9182dcaaa264fc408c5a9616aa285ba4635c998651642dc3a8ad122bc88998e4eccb)))
(br 101
(k 8 26 0x8113218c4f8d70ad24cac8c914a2a24a4319567d869aee15aa18579864b4b58699431769193b0d7186594ac9331262ac9d8cf2a25389d8929a66392b09f0c68b827c9189745ce305d24644cd690513234c638ab2be33c9292f2fc38c9b0b515a0b31334bd171362aaac92e2ce25d630a192e2d84cc6492e338335330c933c4f0951324787f1174fc4a4bf0811224fc45cab17e23c9f0d724620ca68671a221c668cf1842cc5696116a4a4bb09984f4dc4f8bb112254918e30ee5182cd2f26e2d4d312917645c4998e1652baa08a320a48c43856a5223cac863a5a5544c98924a544a542c31c4f88b898a164b8611172ec27e3fa4652caf89b95e4f445842d2f13e21c2a8bf18e69825d0b20c2044c99e09915e27c478672162251715634cd70ab324b7)
(br 91
(k 9 33 0x8f26e2d4519231562561cc5192310e1fcae96f0ee23ca58b54bc4f8c914e2cc668a195a2868f89d17e4fc6389b2ae53429e27c338a115a6b87320a4b4ac95514f45c2644fa6e1a65f89316620a9191308b1768f814c9f16626c668a095a35d2f04991a34c3914d1a62eca3059a5e528a292516626c418c91162b4c0927176106528cd4ac2ed3f0591ae324a389f0832b4269551a224e4793f16648c898a555c49c5049892535c9d0ad2ea19c5d8a513a5544f98e0a5a524584f16654c9596713e4bc50a868584390523e2749f8bf05d1168b913192334ab98613158c8598e2949b83b55caa89910b2b442d7b09654c20d4b16a1062ba569891fc10685afe29612e63aea21652c649462965785694b16c31d4708baae324a594729e44c27861a6e95842c94a86b08a5a4e2d63244f97b0c342c5694729e4dc93a9a1862fc57a4627e4d8649562866982d45d192234b08a51a147cbb04fa622044e84094a18451c409324ac4c4c9494e3055d1f13aac9832824bca789b28e1764c4a094f28e67cb7aa64fc5f8cd12621c638718871324bcafa862424bc9f95713238caa8bf1262aa51857c28976a18a193f51c146ab8aba56a5a261ae38d37089aae38c4f4bb45c0e2264ab24a2ec4d91712638caf0c725e25e928af0b625e559172de226a59af2624dc45c71aaeb08505571464dc3988712660c4d91722c31d4d0ad2cc12e418ab28a5d4b39250b608fa82ab96704550c9b89328c3354b03899a56866a8e22e6484196335c19e518ce29635c871292fc27e52c4392e4dc96a5e23e4949494731c104419132ed0b07329cef)
(br 86
(k 9 26 0x24651cb49810ba324ba85bcfb15308f42ca38790c62944c89f2849182ec711466b99907229d610fb38c28d31085a625f8d09314b42d2c89312442ac5f491524095324678793bc488c70ed28cb3845d332ec13e2524dc5d1366785989b11a23c439ae38c4a8ab12651c76a160ef50442c8fa4e5453b1252521462e9310cf52c6697525a24cfb53451c3bd131f69086384f8ba9de648a10259c6908a312220c768932be35c294bb1360a30e6638911da24c9f93316667c1e895176858779174ac26c71a9629635d2309098e14a519f60e327cb515727e49ca495f10b4cc4d9471262ec7d8908713bccd07794a073504c944c38c358831de24cb89a13022d49593f26626c4f9131f654c4488f13a28448932a189495626ca196f42c8b8932e25b4a88558c9112275410cf53429448a5a264a48678971412cd331f61425a824d41132274478ab1f626ca49713342d6518c72e62cc8b9471da294a9893286988498fb48453826c932bc2bc77a561321564b8711473ec9593f0fb136578a10c928c4884997e156324c735c4fc858bf48d2f)
(k 9 31 0x7794749c678932ae4fc8f8612e252c4b87f0e62442cc93992334534c71ae1c431caf05a9a635cbf10b0ab21631cb345c27c968525270824a4c88ef26e50d0b1235c442d1f13317e8b8b8a261a6958890ab1c434ca70fe2bc33cfb10b51c3eccd14a0814ac4f89515e26c5992d2926442096a15e35ca391f22e2ac2ccef2849904e97e28623ce30bf44c958264ab15e49ccf14e1322bc938913ec09129c409f62fcc705d15e6484c8c73bc490c25f4189630ce1a4148590a2684c88912624841c95907a4ac6496628a12234c6b9050ab4b4750721a45f8872ec12213a718611763bc408961744d0558ea4b4450b30c26843a83910e604538c30bf48c29621ca189123e48cd714e3ec7189b25a409590bf51c9892125631c5d8ca147174558bf166204718aa1de216699a20ef1f618c8f2b248439963256274418679a61765588118629c71871246448538c30e32165f8591f628e1424c92733c688908d12ec91840a561765596a15e2c24c4908af30c23cb32462ac132a396a186b1861a563445d94a928528899714bca695910e50caa88f9272d433c97a560b35acd711a0ba2944a93b11a5d8cd0732266485d8c738c0d73bd2f24c34c4944849d33c4689126e334448990e238c6485598e35c9f0b52862946489318e619231430a128620c2e8651272ec4889d11a638a1a4638c688d319a2cc5a89325e7d8598c912a24c5a88d19e24a7794e0fb4bc34c9f24630c8f8e31de554af0e309291f58c4a57118e102718ab2b25550b0c744c33cbb08d12538cc90c93b442c9318648cab8d72fca3)))))
(br 147
(br 131
(br 105
(k 8 27 0xb18952160ec2b94654ca196b0d219cf327e26c2d45293f1325384c92214a689672024ac3b84d8bf48c6b8970f32bc42c7511a18c1d4528971361dc688a72465d821c9b17635c4b8a70c6234578bf2a4204c708f14b35c1d84b09e50c274a119e42c13251897204114508b213a42d010a1112549230a593a35c9693d25e59c578972024846795353c2a44e94326e20443ab61328e89297620242c898bf25e1a41d95b2fe286b1828d0b1dc484bb07759c8e96a09d504a68812429583b8af0b2a885098e2264a48295317e1dc5192f15e31cb388f2022ecd1097aa656c9594e5b8798909764bcfb)
(k 9 33 0x4b95323cb588726644c918af25a4749489f15313e2bc2dd6b2262744097b1ac2bd2b2b64ec24a5ba162867786b8ce0ce53892953324638bf06484495e928950c74cc668929522b4504ed0ed27c31c969de19a91827cc710e18e479f615e4a499054a1650c918af13e2dc6397e08f2fc6714e16e5a9369696a9591d2924f49991f25e27c9488f10152c4b85b13611e544c910e2b4578a914a11f0d61fccf2662542054b0b135c4b85b0b74ac4dca915a2bc4e8a594a0812dc4a85ba52689e615a09b504b731c4bd430b72524dc8f8a915e4f4a192b14a4cc54c8598ead8969291a229463a7631a544958d723a4b4689da13653833c9489515a858d114e2d43b48d10b26444cb72ae4f4a197e1e64b49595b23a29c528af25e31c4f9de0d7264668ed19254c998b51a25bc9b90b14e3bd230ad12115e638d116a21c589f65185483454527a53c5a92114e20ca491e16e33d410a2a4a504494a32921e69e897106a68309ae16233d3b14124a6484797e28a7686494113e11e859f614d23c9d9de0f32865cc4194123c7d89f4b42dd2323a29457c0f24f8ba1623a86915e1fc4189b14e21c25cb72822fc918d709f11e7d85888a27a7687794a33a534b08c614a2c4a093f13614ace9611941627d9330a323c768e20a73cc194fb2a44cc528ed10e2827985916a33c2c4d10cf3bc4907daa2284588478b2484ad4a4292858318d150442ccf24253ca293d09f4ec2c699ad650c324833561928983c94329418c4f9434fc42cb731cbb))
(br 133
(br 121
(k 8 27 0x16e8987909f30e4ec2787712e51d1f0b7334a4868a56296a982eccd51430e4b91f3245453708f8832dca494513652c978fb26e45c4bc674b454c1dca09470d6899332924c43195f25e3ec4d89f58c2028992b26e47d3f07f1a24e83395f2cc2cc8353c3185b29211ecd8a794231ad784184a52ccb86b08325c25d2b0b328c2741fd4f25658d8b13326c4bd3106491e808c29053368f847a5a1011fc404974dccf09b91e6985985992527420c6707f58c1564b95a2943ed5107f1365b85ba5a132699ae12e28ce3)
(k 9 37 0x9516623c1fc679621e4534770b721c35d6114d52c918599320998ce568a92024b8a59a629a8291306796e4d82054d0be63c5356f2c20ce3f8870ee16e4b8ed266524bf95f13a23c9494619e28c8293e0c24cc898d731c53c649c62fc23cbf0ce4c4ad8a911a12c2b8890e2294d304fa9e5b887156214c58770b325c2cc6b0992b434d33069a626385258d33c35d230fe156b182cd7f16e58ca308f1332acc90d71a72fd4712325a4d85b88f0c728c5a89b13a4cc9193129e80833c40561504d291710131cae97f0b751cce8ad31a4a51302654550445cc91a66349495125a2d4e34bc31c4f8bb22e2cc898832ae2744c88124619c548a516a344698c91c67d8c692b2c253c5f933226136204638b397e26a8f83189b4c45a52b58c102968c72cc2ac8992b10e26cab8b32d65d8648c75145a53705f8962dc318871132ac4c85fb2225e5285f9622d4959c60cf18e968a516a154b089912e0bf4b48993319c688b7176478678b184f962518791121dc1a26789b1fcd08b1afa19e4b840a2e2144ccc710e23c264c596e5fc2fd4717d2d4768a527417e56842a6615a5d8991061922c48f0832dc23d2d0b58970fe5f89f14a25a648cf1762dcb335c4cc04a5192d10e44c479312962ccc710635c35cb116a4bc718993ec26a4f8a2a8e2c6518c89525f47688916a15cc592b14213a6786797638c2fcc70cf2ac10a6394a0d61566b85f0831549582ea826b45d8d116a10a528a091221cb734d25))
(br 139
(k 9 28 0xc612c324c713e428c9102286478ef2ae4b423caf13a27c68a4a166a980acfb2ac494cf1251f62ac6706493f3ed3b092a26b588997e1250fc2c46711e2742ed433260ccb995315e52cd714513a9585996e043976478b12a633c44cef13a18c948ab13e2fc9588604113e62cb748c4ac778cf2642ccb292323a44c55a661f60974cc8e9de9785b83ec8323c598b4a5a4a498833a9a1e43bc648872c418d6712a0b14952108f16e48cad97e24a8e8809612822742b45885619c47a861762765f85ba262549094323ad085f88730e274494ab524998479131622b852819cab27e2247d99297855897264e30b70b11fc478a5a7e2b452cc90f21667d85895621c3249514b2d435d2f12f13c3451307d99229c5a95e25e4f8264b70992bc2dc6b28a4fc9684093e6683c89d2562d4338fb14e2bc9f92e156192599de0fe25ce30b10d72dd210b127e48c5b86714a4a425d8b26614a53823d8d1f65789293e2ac28689855a62b182c52552411eb0a0216a3244fa822be50d1d1132544fc4f8ab11d21c57a4215e4f47da5a11e286c39132be48c568651563eccd2ecf3)
(br 125
(k 7 32 0x24244cb794928a4a4a093123e1aebd857ac22045884f0c64ac418b312129cf310a27c3ccd129a2d46385d853956524325412622c4908651ae4ec4093713a2c657c9f94715e664c728a2d5251320a513a2a5051323b44088d16a534979a60bb3ccad12150c968e3)
(k 9 33 0x2dc2dc528c19a229e539470a7132a98c90992bc9794b2fa2a6679451435844e9230b31612dcbe94d2a6284d09012f24a4918a928650429cc90b32bc4e8a198b26613a9594f2526795128a1a69089999a12550c8e8c914e2bc5b97629a3226895126651caf8a713323c53d870f24fc2ad531253245353b0bb33c9589d47d051612d25245a9292a267498867a3e16a9093b0ab2b46492309534d3705b94f3065d8af282264e33cc4bcbf18e3bc2c651c51ccf17e929510569569a89794128c51c4299215652c5a9c61568084d96e1069096f27e674c99a72b66245b90158cb495111e4dcb094510e6346b0a391e828b4a560cf34c638ef1565d85b8cf28e31c648ad5943244d4a09a117647cb2ac625e9f92131a4dca285d92f2d633cb4a8e4aca890120aa98ada520a0ad6514d995b15a3249499e54c495470cf26c33c570d34bc31a860b514a4bc3a89b13224459a4a5bcb18af13a28c2ad2b1022fc9b929202af8978559a691854c77a4a5a4ae9452a2404959052be48ca1aae1365ac58c970bb4fca592b04cac620c2b92f29e2d4959512cc16e5d85f1025bccc92f25247cb58b32a24785d8f216e5193713a16e494af05da4a2d4a88949a220c9a85990215119d6b1352645152b09b102b18a89632525acb093f12e50d4b13516e9b85a89a9a24e89595e678688599632a2274d085313510625c4389b34447caf15a6792316c06b2dcd1256528928b7246284529c615a0a311a214b71542146713227457956067494429892de144a190516128458951202649e68982dc4d428c4bcab2a69289fa46534a291d1614a44954b1a6545050b72969093b0c928a95826d2513e5ec3594f1064848f8b4a564eccf19a24a01b9468f9324a49094d504f32663b45f8c715a2ecd7)))))
(br 153
(br 131
(br 119
(k 7 22 0x12d2b229a58858a4a2fa5a92f12544c204c74a4a897515a264b09592a64bc5aaaa504578968899068b833d255cc19e51a962169b87994e2ce9e833d2534c2d44dcb10bb45ca08a518e1551a679a521a631d2f0a727d211251424dc5850b12645c9e9812a2504c90cd1924a523)
(k 9 32 0x50c3cc972c6186638b525a35d4325651c53a7e54cc784fafe09727ea193718e2d43b95314e45d6f09b28c9d94b0949e625c638930862745a8cd24254813e5d8c750c568a709b4948b8a18d74aca58931464ec5f09289f28a274959e628c688cd27654c639f615248427d172de30ccb0799522ed4f04da4a45c3ec9f1269782ec9b2bc1764a45894113a2bcba93b20a5cc9b94b45c7d8d11464ac498cb234146bd8a197632ca68991432b48b8a716a19c5792933c4fc8b84d93d33c9799715251c9d84d9964951309f15927a5054347c4a46793d0979752942944d94b1f64e824cfb2b45f4b116a9090519d47ca6aa2096a5e4d8469769185d83a99e204484898b52b65fc518cf0a32869583095e077284bb0b5514c312135c4bd230b552c2bc4d8bb29e4bc5192e19e46850c4d97b30c295131f625c808912964bc4698e2a42d45799612f5849e87529e2bcba8cf0b616a4a4fb19612a5d89fa02414a292d256214a689924cd30d31414dc4095119a1429589d2a632c604a090151431ca92922826487992b1ae28cb106ba56388514b126425aa08d32d44b52f12d10654c5d95a22eb094f0c712f35c698a90d32d465861b2225eb088329e1865d8618bb34431d7f0c328a27663863a0a2c49789d0b135c9f0798e613ca98712ce4148989b2b232c6188514228a5d85d9460a6688c70a32b44b4c92c267a4a13e4bc518bb48c27c508b588f16a5889910613e2347d8991366793709f32c0a66784fb3a688b095234c2ecc70189622d4898a31a227cc30cb18619a678929361623888f1a619a5496118e408b092f15231cc08b525a1a46b94a26e53d234a50b))
(br 133
(k 9 28 0x32d2f0fb27c2b455a2613e9b9011373245d8ed18625e26e798ad1664144dcc92b21e65ac28d371562cc9aa5634c4d459c82a7e5d84bd674b44bc4a4ad31c534828c92b22547992d25e574baaae17532427d3712e53c6584bac620c34ca29e60ab4152b1611a4564a7a262c65da4a678a689f2be34ca092d19a24c61a8e2c44b8a914a2a259a522c6a08668aa2744788512915725c3b95334a5744795a25e32c4a8ce0cf2b4978949969a8c914b30c4bcc718319a4aca5a6e5d44a41cd3725e968589352c25049892d10a5d8b094f26e30c4a9751766990114912f684645952a6292a68aeb324d4a296512f4a433d4f16313a52d811452eaaf813a588cf13eab8c9136294322a58c719659c9710ab485982513232c50897b3227461ac20a14bc478c3196698678ba9929889697625a9ba4a2562b4a592f196a39ae0bb19e57d2912a3b49794532e59c4a44688112a2525886714223c41894976214529ae51c4d51312d2a44ad31056a526383999225a5a84d8599613241e4bb1462b435c9f16a1925885d9a22742c46cc639462ec8999e12e4ca4a77857c5d93712e6597f18626ea18334cb31c32d610cb55c29456a523bca5913063a5a9785293715630c3387913a8084f8989862ac1869892e196948aba7e1565d82ec9f3bc35d4b0974bcf309719e2b425e969963bc689612264049905d54532d0545c0c935c61a4a5dc658979a651cb793727e28d23)
(k 9 36 0xab2be544688cd25624c918c31768282ac808832be3ec4e88111e2d44140e2618cd1052ed352f620caf47c47ca713651cf30f311e31cba89b2f657ca68909f6494498c3256658bda6e16631d430f32b4778568c917612e25a5d93f0be52c254ce95e4acb185392b54c4a491ab6096176659231062d4ad94b256a284ba6e1924089d3cc2764b89f16a1765686593f29c27cb325e7184f98e17676825ccb1761dca98a111e4ac41973296274639671664982bd5f2ac32caf8b31de4c85fc6595b2c67991f27e1546383897661a2e057a4a4744a89318654446879a3e2525d8ab16645d050f30bb4946691f25e4dc538c316a2ac852c224250cad18e2649a99e15602a9e69a92f16657c53a0a24c3189b19e1053cd371522b4a18cb24659c779460f32468286199e3bcd30519de57c9291f17634c3bc948812b66ccd28ab25e31c49894aa25ec544cb0cb25e31d350c75ac15a5d83ecad31c398b3196a1849a3a18e5792b09313632c57932156264478af34c24a7791d28ccf0579f6cb89492145c19e658c922e9b855aae22e71818ea39a665cd29351325ec9b95122e55c659868985791d065952119410725785789e1da2d81cccb4ac2ac2b0cb1543cc5d07329c2a49f12f11c2626585499a388958c61927785485495e5249f89f106498850af2ea264ce93f10a91848c93122584558b10ce32cad0ad2cc152659761622ec5989950d1712125c22e2c45289914e7992123a2cc5da3e1432cccf0294cb0cb4b4b188315e27c2787909f3345089d45c2acb319247cab98e23aa88909361969a8a315128626ca393f10a31c5d92330c4dcd324a3ecd7)))
(br 144
(br 131
(br 105
(k 9 37 0x4b1e60ca439ad25e4ac5d84f07a1fc418459261644b94f23a28c308450a72045785d0810a718422942154a096e1e47d8be8408ca02a1a85925606a169250d24745141025096e2e828e79ac29485b9765a84e98e0512742a82a8ba1a4578cb0512d48909d0811422be3991e24c21caf0814fc4ac9715b2fc302398974a42d4bb30c0a9926478ba2043889b1812bc4e8a305d25ca58bf15232c2492a07a1cc3b8a912e1144086195e24c1a86b97e31c8e8cb0ba2ed050578bb12a204c317e3a8504b70b72748d0c99e64bc3cc9e94f31aba89e8a129e929130a7116a3820cb512a124c687113c2d50123a24a9582d52923a4ac3a8491121c4a095d24a3084a4a12ec2fc5d91a6782867989f9061e6b08959ae5b89304f2a6619130b72745789504a1043c86194616a14e7988f15e438a58a914682851b160b554c618ba15e2a51d1611d429e6b98e18e21ccb15b19623c5b9512824ac6391d27a9b81e8a318130c6582e96a4b4a886192e5052914f2d656ca08b52eca5)
(br 99
(k 7 31 0x1760bb18ca0b064a4c322ea18a9ac655c50ca309e56c6751f03514256c9f29e1632ec5b96d33c2947f09d234a58af17e1866688b95a4bc45ccb15922e2c294861a7e47c9b95d19a234a092f0fe2fca78ad57c1763595219758d2514e0ad3060e4ac88525a14c218a30ae53c41a8614a4d85294e63c5785509f234388cf0d713e5745794525a564278a731e5fc569423344e8518a720445ca93ec33cef)
(k 9 25 0x1960ad0cd23c548932ae25c22d1725e79833cf322e4bcb19412be2c2a899648c2a44b9de0d732c8994109650c319231de24ca552c32c9f14e26c32c2c4cf24629c4f8933ec334c30931c533a2b292841ac226cf328616e9186795a1026592914b2fc33ca712926e618619f606794144d5323e4bc4b89f17e48c2d4ef1131aeb089ea522de2526ba861027d8949962aa33c5f8a10cf2dca18fb4dd6307989317e684c789f33c8f28c25c548d702598623a54916234a58214b711a668950b728413aba9252c432c2e87988b282274a18c32048e89f32a5a828252cb712645aa622e2be7985ba86285370b099d2dc5887f196948a08cb2b413635c8996d3cca09252b21d45298b29e234438ab8972866189323c2b2658b515130cfb0cb29c0d66597e0b19167998325e2942d94f24a1fc539de9f813a6b9293cc13a4a4fb24a2dc898398c26782482491a658274b74fc33c5b89f162334509532c2494548cea5626d3709d0e691813aa899e5a82dccd16a3ec4d91e2fc2745b8a112a2a24782eada618799170cd2c4499de57867867a8e1268b88706930c2b4ce96e16e6b84f8791865a85a93627c5390a56450d0506a1ae1366194211a248479522c4c495f19e22e2c53d0ef4b4624ae9592a24b49f96d1c5450af28e5142850506556ca79572c60f2918cf14ab087d86755508b5845fa8647c6252d0852b45554f0651e6a387d8399e6a88af04b8653cc3ccfb4fc2b45285681a0f44908b16a1267d94f2ae4785087d90a2343ccb1152125450850ad295410a29e632c778cea8230d134a4336a2857d6f2c27989f23e56c564fb14a9289194119e6545b8a72ae2aa33c659412de57c918ad5ac714c496a0e6619254acbb)))
(br 137
(k 9 30 0xa18bd97638c6993b0a52f65bc8e8e345c2ec8d0929de3183bcbf1a64392313b24c50c8b8d34fc45cfb07da4a47cc30b74dc3bc4396f27e5c4235171a6286a988f18628c9b95508722ea38569c64043bd1d0b724cc70479560bb14722e199ab3bc0191f16652cb58b891731c518459561769589fa3a404a996e1465f88ba8624a7d82ad2517e439230519764048e92b2da57cc30e34dd570bf18e3b4a896b2c6554559752be51c5d4b723a27e4dcd318622e2b5012566589f8532be25c4d4ac88128e27e498b717e4ec618b350c23cd31531a615a2c53f2a22d44a8850f25d8428b1286b58af1674ac18e8f94328c4a45d9964dc34d1d2026782dd3d2ba564409631c64a4a394528617626a618fb16a2eaa09432768f845cbb09530c45c6b1423ec9d92b25c28661906286a585799612e2aa51caf282274a899f326186c39751064ec8f1864f45d9471f647cad87732e21d172aa176b68410c338c9a95105b20c1768b8ae24c8e88b89d23a2d49a8932a2578a991728a66a7e26c4fc8b8ab2966dc7d9a123e62cb7a6e15e55c529532464f4a884b96e4ac9d89b26a598ab8b726e3425d94628a2049b8832ba27e6189f8a151c52c6587714226c6187916213a57861a564b8a388f2ec5991f05bac25f4c59532c6574b78c38fe4a45daf61763985a9466783b89b16619e10a5d96e45c48c9e91d26a4ac508950ea4588d0b324c584a313f2bc45c5787110626c508a319e1e5290af22e28a4fcb75042dc9d08b96e66ce309b21c528ab3bcf3)
(br 81
(k 7 32 0x135282798cd14e2dd052562c49888d12533c54a3e5844052f1014ec23e208572be5d49d8cf1625842dcaf24a4acd716a1ae638ad07da0a15cb08c72565d88088d2d62944d8a918e24c768ab0cf2d4568b723ea58e31a64f43cc1a6799ae9188f90619a2945a8a915a20c5d8d32562bc6399616a4dc91a3a25e47c61a862fcb38ef)
(br 105
(k 5 14 0x959ae2a4f31964bc33cfb12f23c4151d1422d45f8c7079a469b8ef)
(br 128
(k 7 27 0xc715f32cb596314a52c598cd15e8b89b156578ad13a38c598610ab2dca9857a461c6ab85326e5e4ca96b2ba26cf312308b9967996a19648cbf0af9234fc3c8a51562bc9a95125a2fcbb0bb4ec38c4fc919e618e9e8750c729432c8d15626c5f95125a4d49d93722c50c5d89f17e2bc639860e32dd2b12b28635c9b91733c25a5cc8294f2aa4d4bb2ea4ac9b9470ab5ac9f8bf11e4bc4acaf29631d1f)
(br 139
(k 9 31 0x15a63854976504599630fe08f2525d92528a4dc4e8810a92c62849f8872a61cc9696f18cbb1066383996a2ac31cb30a555c6683f83f98e619f60479862ad2512618cb688b29c286659371860e650c619f69d85d97e11e24aa192e19629c558b119a0ae55cbb2345c44e8cd29e58caf8479765b96b1434bc2d4104b70f224a4e8508ba1542b85d90e20431cbf12a32c21c2a93f0be58865842a864581065b89d55c8d09f1d431cb1a3a09f32c468a70b72a45a8b317e25a5d87508d2c48e95a09f32c930a717622cbd88f1262d45f8fe0972dcab12508f25c659860a093e6587f15619658ada15a14e4f87f32e254598b5162979c60d74fcb58a18b738c3998d2c69185852324a58c31893166474a396b17e30c3f95e1f61cc4a8ed0e2334c48b116e2d432caf2a615e5996d0d758c32d2f27625c20c5995a2345f8ab23a55cb592352c021879162b19c6276968a51262bcaf97677824c658bf0ea204589590c730ca398b23a4ec46a862ac5996b0fb4bc5b8929de2bccf04797508b2ea56c5b49d12a2844982e96248c4f9ae2b466a7e62cab857c4596330c9723e2965985bad613e2ccb795f3ec30cab09716e718061b823353f2dc970962a4584d725e56ccb09b98654c4992f2b635c4f8fb19639820d4b3bc538b693127a25265961142274538b316a11f23ca385b11618c599292e632cc32bc2ea5b8b69532bc5587dab647c539631c61fc8d02dd532825795d0af51cb194507f1e4548a39de2c657c8fa8628216e9e92315a575570b72825152d13d47415c58d5f1252bd3f2ecf3)
(k 7 28 0x35cfb2be4eca391d1254ac5792315233423e5796e2462dc66a5e2aa23ea19512b64dc4297528a578b7126294a88cf2b61f6ba95f15223e4d4a2ad69f8cb18952ca397913f494b088fa76156494a18579962a471a5e29647d5d09d08f93a5ba821f6918978cf29c4d4a59662764a4c588f282554cc95127e15c8e95f28a584919767985d97e09b23e2a4fb25e474c7)))))))
(br 133
(br 105
(k 7 22 0x5a892a0e57c8f05ba4a1e9532760b54a52f156244598274c316632c274992ea2243088b35c4dc97947122574bf06b10221cd09712022529795225441c948a2a8e38ca9a4619152cb892f09e27c3a90112a20ccf0cb0914945993726258cc58c312531c32d3b5c4a89311a22d4408892763ec3b96319e24480ace11ea98418cf5644a9231cc254bb14d14d1e64ca7e10733d2b)
(br 99
(k 8 19 0x4f9464046b8c912232c2dcab166107494bb0790a528c839de1f624a458891294dcaf9470f260cad1251563245d97e1769f8d714c6484514b3b4a395507358c2cc4f30629a7189315d694809714bc322a48fb0cb56432d070a51e42b483a6e0f26893109f15632cbf0a12ed1713120e32c5199a20e494148c908a24caa9430cd08a988a11da404a90b3a4a4a42965196341c439430a91072fc978d7166da8ba8daa864bc59c8723c284599161f638c2a50766c52c7795619e38cc59072dc4c44e9251ae624490619762dc334ab13e2a459a9a1160ac928cf14211414d8b1f60922088ba5e4a4839012b51f)
(k 9 32 0xd7023cd752c35d2919b274589232564dcac9012dc24cc902dcd7286a598611e5589513e2de52cb72a2684a493111e5ac30a6e27ea989495951420d5d0612544a48f85658c398478b7494648a594216e5288fa2e16e494d71252cc559e61ae2a65b8ba93a4dc5586690e2c48389f2b426e5249f92952c568a1a0e24c494b314b30c4fccd0d718c50da512545c335930b748c49491aba5f830c9b92b13754cbd8ad1668f95f19226c4792f10708f494a995d0a116cbc9311662ac41858c43aa659cda9a7392694d79870b66646153732641c2386747ccf0f308355cb383995613c2f89113e23caf8b325226c568668ee4bc838c5a6e21cef1252525f897a4612f33c20cb70b72fc265370cf41c33d0112f20e648c352ca30b70a393752d3115a50c10e5baae22450d2313e17e519a11022625a9071420e25885ba025485193f15a334978d73ec2fc518b727e71819e9b92f252ab95d16638c5492332c3ec24ab38b3a56a291f0f3334918b3aa608354d91079a2e2ce8399608f56454c4199e1e67789f14557c1cccd246ab859c338e6b18a183ed1f2764794616723caf95a2ce23cbf0cf1173bc838b72aa2fca192360c23c30d1f25648d3f13f11e4ec9195316757c57d5716733c344ef14945c3ccb3a3e0f266a521f633c5b88f9ae146778bf0a34ecc19232acbb)))
(k 9 40 0x1760af2dc6589d35d2b166196196a5832d914945f9a12a44942acef48c52c47aae30c322929f65b43ed2f45c3bc52d2b10230c9192f474514a58c31022749b8fb25e47c95a7e5449a8a30568e616e9b88f15629ea089929a6256f2e22ae9e9552922d4c19312f24a46895b28e22e65877a6e17c619352a257c6792f52c9d8508a30ce24ca395f25e4744f8a71ae32d230a595329e5b45392b2b657c196a58e620c558a59472a4334b316f284ab93145c45c5ba4616e2a49d1861ae3245a8c3196b1854d5710116628266ade4a46191d47c32d2f2a21529a8cf2bc14e659f619117b29e5b84eab64f4a49311a28b89ea4a4744093b25e4ac2dd3724633c9a94518657c77a7e322162334ab2aa15c1268b8ad23c54d250ab52454d8313151432c8fa7e29ea38a2a464a45189285d4f47d95126a4ec679767985193619a2ed4309d9963ec9291f19e30c5b93513628ca198e34c2d63ecf30d152c6795725e2a45f8c328634216e2e89929a5045054b51445c5b94117e33c6189b2ce554ab92f6442841f617c5152f176478a9494a192b34c22ca29a120426c16a4c8c913e2c4408ad495490fb28c50c548bf2968f8246a085f9222c4688ad0c319e2c4778b73cc28d4312b524b4ade1a67d8a0a7e16e8f8a91233342dc54a2e4e83ccb7296a891d034d43624a695715a2bc77820cb10d34bc9e9e6184668c8a4625ed089d92332c4ec68a7e23e7d89ea8216e48ca49572da57c7d8cd45c2642b4712a529012a6993a2468fade23c9d8cb40414251c548b15648e93d30a5b4aa93f292264a1868a522d2a68a595e1f68b8ad0b7404a8a6e0a14746b9011121832ee51986574488a915a32c494fb0ef4ec50ccd13b45cc741c45c5b8cb1564ec799931f648c958284b713e23c9d92b09532ca48c71f62b4494bf2ec3bd6d056a2e4a4b69492823bd2f0b7474a193513652ca88af1a628ce3)))))))))),
(br 104
(br 119
(k 8 25 0x1371da1468e8a112a584584998e621c9c8930b74a42fc6728a27453420d1d31c2dc750a52e42348e92229c1465b93324e5143b88717e29c3a9212c41465f8a508e1acb592b1622849d8a724e2e44993e256a384e8a716a28c9584998e81842d250b62643a8b916e4249b88d24e4848b92f12627ca393923c2c42c485895242478258e21428e8588922142844288d12615cb708d0ec4484988d0be638518ca1424884a8e613e4e4a69612e4474b52ec54c2c5030835144853724642c898518ed49c5657908b4a42c87d0b61cc5052d0b14749c8b9041962264979132464e48e8b950c106529261424a428d392dc4cca091d25261c5ad271161da968952ecf3)
(br 133
(k 8 28 0x2b2ae9371225192916e3ec3a88331a3cc8b90125654ca48770912ec438978bb1534546392b202d98968c752c58c7f0cb02fa8252cbd89104a19c319230810fe23cb0ace4aca316712221c4789d13e5f90117231c146b39762a659d6b04f9469794949c4ac529892962443a8b113249c798871372ec3f88d2024149512f02edaf132294c591e574b3a4a2449589589697e2c45d88313a4a8519b32c25f45da2a0e62ec4bca34a5331913024dcb08c32b250419cc72fe1d44b5012be24ea88911721465f87f2961dc418f31f6ad84dd2b2ba21c28cbf04a946828518e652c4a52d0ea31c488b90833ecf711d1224dc4f91f20a4a47990112a2144b52b14d16e21cbb2a61fc8b)
(br 91
(k 7 28 0x246518ada563b43a92f0fe2469b9450ee24c5295305b264a58a518e214892c245c28ca120a2fc3887512320c7685116208a94645c968870c6508a517e1443885196294841a8a1dc01b20c4393728caf10524c3dc20ca324e4dc3a9328982942aa564081652322c5383b4f711d4a45d90f26e658bc91f17649ca18a1090946948931325142d55d12720452d751454b428451a567985297208b2c48f)
(br 147
(k 7 24 0x9494620c46a524f97644c359531024ac2ec509da13b2d4a51231e62789d21e2727b8518b609109f234bb2e417e5194e0ed27cc711d1da12a5d95e11a2fc948f714a18c978b12ce1769095323c23c5d91d0bf3b4474a318e4bd0309f25640c4092f17e56c7f0769462945893717231c4796b52c21e5888d2024ac3ccb527221e9d85f9da5348291d04e9492764f91d4a44a4418bc95e2c8949764dccb)
(k 9 29 0x121172312588a511d2444c85190a1e44cc90a8a242294fb133272338485395e42645da261e62429493a1f64144c94d1da51ca593b2021ac659ee2423ed0f129424a11721e43592f1394ac1cd752a6294538b112b28c4e53b2261767989907921419c2a9092028185192b18eb789590332c28c8193a1212c4848c752c18e7d86b1627b84789f10624ca08a52522ec4754717e32c485450bb4dc2ed3912b2e444cf70bb3ec4a45da1217624cc71fc4148e93943c96abe2bc2564a4b121225e908928ea4049c91d1295f410a949f624c2964e9da25425457a0a272488585210a59728e89d9624a4535331da2045844cd754142e4f713943c4a45da124688194b28221456494a7243c4a53714b5843ccfb1025344a5091532063cc5d8cb49448497840d592c48e8ab9e6958798949762345f8cb13e1728e88191e2527da8e0ae2068e92911e3ec829da3faa20f34a4a69332063b47d8910b09da474a595d25e45c90a2a30c485052560c3264829211f62e4638f32062ec4285c9222424e8b51151292fa909512c56d12929a4144892b48c4846245c90560c5089ca9e176504b129a20a60d610bb2729489c9215142443590a12229458885194214b09752742c48990f5a43dc9923445c8e85da520965888998e22e398258d618ebb8949461463b495aa623ac18909e614640c8b0bb0bb3cd051032fc4a4f70af1768789090f2ba2fca683cd21414a58a30f34748ba6e1f63cd2f1fc968414bb1322443a8c708f29457a0213e4cc4a4a10ca2044e84ea1e2943985893714a274af0c328c7b85da0615ea587991e1861cc8783b296274528af172639130b916231c7b94d10251c7692f12145c0ed2317b21c45d4b20625a879f60af2ed010c71462bc4988f1e644ca59031ee43c6b08793e28c619392261acbf18d43)))))
(br 144
(br 130
(k 8 25 0x518999253cc2e8851261146696110f2e424a7b9f62ea918bf15e2ec2c4478bf176c48b08b7b124048793330c1cc4789d14615d2c65da861c45f8b10712bca38ae8854cc4cd4f0af50426c2aa4a1727b8528b91623f82fd2549c49c9994e4f85d8fb0772bc91a2e1472e43f87317e6246692714a2dd391611f630c529272962bc929892721745d92911e14e5b9a62a27dac62042d90f29621ea985d08532cba93914e0925d4b114b2a2498478d72dc1e62dd37256c982bcf323e5189b9860fb2025bcbc94712a2c4a494b0b2bda462fc0932e49b9762dc55d230fb1c454caea1e071214669862044a8b591e2744acf70712c43dc9caea2b24744d92b52c2466194613a5fa861413cc9c92b4944743885913a24c2e83ca9630c5b8a314e254808bb34c8b0999361744585329e4bc3ed5b2d624c3dd2b15f1c44cca30a162414a9c9a614a584950d31763f86995e256a58698a327428d2712b2dcc7)
(br 142
(k 8 18 0x22c1ad37214449462dca511a1166586308e3989c942286c482eca5162778a186b1de5e45894114e40c4909f14e4a4ad12913eb38448b22eca517e2bc4d8c311a27c27c5308b1c41a44e5410e23a8a70ad2c4b90458f3196528750e259c589291371727788514e3284d8770772844194b29e0ba539490752e44581e8851769c85395a22634cb731c5b4818af1724a4a4894ace27c12c5688b26e2bc5b975186a18568e2624968ef45c4a44d894916294d7)
(br 148
(k 9 29 0x2da2ec2ec6929e56c8b16145c29463831cc32463ecd69532eeb0863a2e564c2ac62ee6b8618c74b41e8348421162c92f08b07313307334cf32ce2843cccd13d35c50d2710ab083d0b2504810af1a6a38b694316e5652b051902215150f708a97620c91ac24b4bb9de0a55b42865d9171873cc468bea2a3bc9385195e51cafac214a9585aa8248c6593e18e2ec274f75141ae4e8b54f4668a1842124b194f2045d85108116432c411432a6508b6b0a4aca88969614bc11a5088114e30c4f92f16a5457d0cb16a335471610ba1026692d5242d45b89d11aa286541cd3d274959471762562eca11c42047d83c8d28a8528bb505890469492ec22c539460ca578a29421f67b8beaa214a27d2d083654a09620a12ec0c25b98e3ec5049f24e11a8a84fb1a28ac084fa466b431c998a75242355125a1de528cd2b40b95b4c298916e58466863a2a4681e94a30a2283896a11a7787ba460295b5410c716d22d3d14160539)
(k 9 24 0xe39865bc9297b1f63dca78af4bc8194b12f4cc215470f30f340c7788b2e440c458af2ce3bd2308d32c3ccbb0ef2dc25e618fb196848a392326e53d2d0c32ba1d48099515e424969251de8b8978c32661333cc538c3196234819f622c4b5170fb4ac22ea58cb51c40cbf0a357c2deba92d05259c7da4624a1c50f1250a119a979172925b41e9432469b892976588ba8a395a15a958b514722c57830d2f3ec10a4f8a60d351c490ad2c44acb794615a5b9130ad14a4dc9599628656c830ad16e50c4297609b18618d2f16e146478ad2061fca99ae14613a528b71ae16e5d4958b517e408b39432e4588518ea2ea658bb1752b4186b7a5a15a7d8baa6e5152306995a27c5b92b10647c2dcd70a32c4c095317644d7f0cb2563ec618832a644c698bb1163bd250a309d0ea28c5789f12a4dc919622242748d08d5d42dc590918e6274ad0b112d2b4bb09d15a494210b9214106408931122b42057d13e254348bb10a5a9e6a085d52f12f07348ca394a2dc24a48c5194a4585ba8a3bcb085298e17539))))
(br 119
(br 164
(k 8 22 0x5184d8f70f328c53845276d78bf0f722c4984589294358c4558725a4249c97629691828e3089f50c4d8a713a0c561127051252a1aa213a24c6692f2964ac4398123a48c518a18cd3cc590539922648e9224549393b2523242d9172fe51c49b5e22c4b52b17e4247b8c72464089d9271722fc1d8bb126564a395b1922b28e88b11d4ac91a0628204354c48a4a05b11681a3a216968a098e2de31cbb08f24e4bc8596227454d230c6a4abe8a8a8a1929c9095e42e44682d5412644e88e9221f44755134d0b26653c4394b28a2e4938c72c25ac9d89d9162c6204b0a06544475470ad34c9c8c90ed23a61caf9510b140c859392c234cbb19912354cb096f1a6514910ada164bc6992326d67)
(k 9 31 0x15a40c478515042ec61cb716a51c978bf5444ea4a5b42844896d0a55844e8510a14dcc8a5a212a285c8ea0d29e86154150c9c83993223416a0e64ca828a8a09621ee544588998a342c615412c20d68982c8a11f45ec93a76322514b0a46176478388c096233459d9125e44c62da111ee985c8593cc22a3dd851614b4a28cd1812c46349caa24bcb6a864f4504b0835a9a1644e8a08fa5f49688f27a5b4abb5a9484b5412122faa29031413cc97892b2a2445042c496a524ec81aa25d4b6848a7a6b4515390ea272468b08594544e46493208215aa28a11250b22b5511226b4ba96d0a14548193d27276b825355119a2c29c8b513a694c69912da5d42b545151282968308460d42e42114d23c3884a585272508969391425d4b6b5a4f42842c841ac240c4797925e545090a1244544b10751422c51507430a508334a132434844a825e415cb112d2645053914b5d4288349222829e8508a3a822c448a2a189590b52162c2514bb12754c5149b2562266388b1274dc4e8a583fab28b92325420c9585650b4b45051512b31c28d3d0955f449885a7649c2dc478a127631c538b916a49ca8ac228269848a5e256848a0a8e21628cab8b914e2566992d24e2fd2907ba162a29692f21216e948bf162cc84a50b16229ca289b1163dc5c93b28e4249393e45c26c48ca329a4eced09332416a2fa4a52528c698990d32e41aca71413b44a4cd0a35642d8519331cc2d47f1161465b8c93cc3cc2c279a4a5fc505130bf106ac9271452c291895a8e31c494c91255344bd5112a8190217640c6397d04fa5a4ac4e9da4dc15a4eced27a52c4e9372fa938a69a616a325250a313614a5da16092ab24f5513025f4b08b92d244ca09e62122b42b4448bf5049912d48c45d451411721d4b095916a8a8a694114a31c4289917e2d429461246514388ad254494a08638ad325395746144c88b95a244538b50592e4324a11625651d))
(br 129
(k 9 29 0x91942b0a4a6985d8fe91ab2123504592f65a4a88564d344c5450f0489328f96d26615a29c5c8c7146634b49452a24ac5da4e2c25647116129a4f4538bb15a2648991a24e2829290f30224cac84c9a65b4a888f524504a6961256a3848d274ec2c6a0a2a2a64541fca88bb494c90a12ba9c83249925428435a8629221e49c6b1962d49185918e80827d2524e50c619692a2534c288f35a6644a8bb1162e4b11611962b2929332565b44588aa0249c2b292a9a16249cb913a14114e2b45d9652ba61525544265390b148c2c4469592941ccc93cc1224092728e5246391529a43c514a9a4647c29c5f88f1421c4798a317614663840986928524a890243c9193d16549cc291a0a12ea27491a12322544ad10a5a44c94929a212a293323e5855d05250957c9e8c728e534c08590c95457b12730a4cc9591f2f2664c096122a256a494d27a4ed6d12b25ea189292322c5748aab228223495115095234c38f711649ca8a727682fc8d1761092ed330962869d8589860963f8fb1962744592324a8b8498a5112234188bb0f2244ac8b514e59c2944892314e0c4acb320a19164eca8a822642e4912b2a99910b92c4295011421412e4568a496a1162a85f8fe172c8981142228538b91941646187b9721142b5a120234c53991101284c705ca9229231cd36b4544710284b96145454949d1d)
(br 99
(k 9 27 0x4a824ad085d38228cbe9994bcac94522a3242350b30a0fb6841095933245cc2a0a5a45a4a2a522ce8e942312a485102b2bf97229c27ca52840a530c4988321250a2e2b2bc826ca1414274b709b13e20c4988b29650c7d9792762348aa1e3b42dcc91055248104cd0b204229692720a622650851a2a55ca491f4a44cd5d08145c4cd4b08110645c2e8a723e4948a8bb15a4e54521e1a657c45d4d4244a88992514a4887d8c33b44e51d604424224c90622744184093e4749c9851394ac4596e30ec28c2a3a3b4418c90fe3ec4983113e2c85285111414828c2dca51649c8fb13e2082145927a234bb09f14d2ec951670b72244b49511e5e44191d64414a3ec6104226c1889d082254af11d12a4885d94d186a485ac912ba1362dc2146910523c3286725e1fc4694a22421414cb711e4249d06712213c9f0d309f2864d90229257972185184ae92523a5241fc418a328a27c4693328642c9688a3ec4a9170bb1467695aa083ec9d91312f43c8112a25e8292509b49c54cb7097aa66487689520a5d89392910213e5c89142c4cc42d2d22a27a7da2e27205ea989134c282529892fa2045d8a0a12324858ed22aae84f92f20a2542e50f27233429c5d023c912ec4699225230ca30d32bd495844e452d411860615050b0c354c5694904fa822bcc922a2928e845927216c282da9e14a8491714e34d01)
(k 9 26 0x619866049d9028483aa824e479891a0a1423dd250a5a12cc84a5811c4504518cd42c4885158120a29c618bb2723344694b24aa484a4a2a16588928a143c8e8409372864749c95d1492e52d0654044f49c8a1137404284a29762d41f69ba5a2ea578ad25416e4590f28252c8f96924e4cc1d48797244c8e840949172969151294e44a5091452922e4770811724884aa02c88a290f1464242052915e44c19a948ed07a28cf726652c625271252144957519224a9c89ba021024dc7712925a7991d15a4bd511292121ac648cb0761945b85126e26e2e499927112a09490949ee54c8295721e4249991524e324a48cd10f30c812021262547f12212a2844149490247448901176324a312911a4749790119257830ca51dc568b224a34c22d0508b524b492916a29ca89890504a32ee1e42d8f752ca29371a644c5293b2169689907a30c5793315a43c9393a25220428c830fe19c5085b28a25a3dc9c93722c3cc9b0a32b422cb914e24c24a2b44e90b2527b89514e5a44c91510a2c4fb0a33244dc9998625a4bc4bd0920a48c488b143c4549c95e1868089493932c20a5c8711492c44a90105a334658a32ec9f14112d0589ae9987f12216c4e8cb13e2665f89b9f661c4ec9984f17254c3ec7755ca5a1617615a9992b13a48c89899a1622aa294d2964f48ea8611e1fca105892abd8998e21765b85b89ba96458614bb09f2bc3082c8e22b2c387f11555c30d2d2de2dd2913b40422c294bb2ae4cc6189f29284835c7322a1fc30d0b20517)))))),
(br 129
(br 121
(br 130
(k 7 20 0x13f11e51ca324caf0cf4cc2d89f1668f857956242b08a3a8a48c47c991960af2ec658b310e8788f98613e30c4c8471521fc988531564ac65aae2a230c9195b16243d370288cf2a651449a161328f8611626b8308c315e484649592625249d94525e2ecb084ca1e48cbf09314543cd104997e3451b)
(br 128
(k 7 26 0x9897eb49174dc5055116650c9989bafa186a68458c49622ccd72da1414dd552762ea978a99374b42fd491374f454d4709f49c5648f8a4a4683857d171662fc2fcab2762169b90725aa2865a5606148c8f92d0ab45c5a9412bc4dca39270af45d1b12714147c6489312728a9699e1a2325610d311b2bc6d9330588ba5f4c48ab0b21a45493e2d4b08599ae2663084faba16215e259861565f83899e21521)
(k 9 25 0x2055347cad3622cc5f88f8af2ac658568421742a45c8d328e53c9593d1569b8c4a8a1762492f08b48c4dc6147ca99371ae24ca38af1a632c9997d25e52452d2b0af49c559452644dc5587353449c5995915632c5793717e56c4984e90b4cca392f2aa50c5dac22d2132c093719634ca792309949c578bb1668788f8bf28a43ca996130c123274a1a4e4ac48d4517655c9f893a1e12742ccf09399e48d4125e4dc56ca0a3e1ae23e67aa611e5588f97e09555cbb90f15e51c318d313623cc30d707311e51c658c90d727e5889988a11e61a8a2b4114ab11621e5785786197ea9857a3e2164fca288f29251cb19331629ba2e16217e8f89334531085a625e45a9772ae5cc9195f25e20c26a5f89947c4994d29223c9588928e49c58a360fe2249598627ca19272368f8409b628a4982b53524e6c49793b2824aca294333c1a84588f2362e82486193a9e82991a22e308b58cf5842749a8d72aa4f4658a31352253309989b12a2348128a4f41fcb31962ec5791b21433c4496a15b2bc20e4ac9d0b247c2386b1022d4274ad1666793721e0ad22c5a88d27c5f81c4bf1668b88f85d9165597209f47c55c6995b1569a95217654467813647a0e58c9d9310ae618491ae0c25453314711754c9892b25e564ce95e46c5a9629095e2fca793321c908d31223b857b0623e4497911f56c9e89313e33c35d0b10b4fc33c47c9e90e8782ac4fa1609b2ac9d162224498a995e8b857a5608f93e1565793125ec58892924aca18b31ae33c8793d2169381d49d1aea384d8a911754ca18a1a8e2866b8518c61769385492624e51ccf1a64782ad312f2176aa94914d41c678d328649c41d511274ac5442ed9d4844e85489929a9a84ca7aa2827c83ab24c441d511920aa1c4bf152264a394310b35c2c4db11f49c35cd30ad29e9aa6e05d24ea291f0ea34c9aa4623e4dcbb95111e49c448b128e34c514bb46d2d)))
(br 131
(br 150
(k 8 22 0x127176242618d113213e5c893956186648a39b628a24690a7a2422664d8c945c31c9e9022424d46442ad35202d389922e6791e32cad90f1465e44f93513d35c939431f62466d8cf132274568679725885fd271274ac998c3192a88485471214cc8094d13343c45cc717e2024d4af8ab29a699271514f5370b11012ac64823c5327c12b1c4ab30c4d45d10a1b63ec64a4e35c4d4cf1328f856d5f1352bcb58c71353ec5a830c69a02918a8afe202a789a94e26430c30d9f08134cbf8fb0b132c24499192a386197e12740453d5126a9d84d8c345d1b)
(k 9 35 0xc31625a4bf9450aea465d8cb0ba264b18ad13e6741629a9ae24697967286554a68938a6a7a3249128e2468b88116933c29ab4a5613e26a2ec7d92b1625a4cf2b651c6494f16a30c4d52331a878b089a962ac891b0213a2ac5f8cf11e36ca992f28a674b391711750d130af27e8d82bca986b89f22caf94722e1e461ad2564b195515a26a6388f31a5d48da3e11f0fe174be97b2962fe93858927156b4893a8a27e878588cf44c30caf18723ec488d851a4eb08879a69a9590a2a4ea488d99626a5752f11ebc83ecc185fad6555352ee52c9f95f17f2e457d3b07154ca389aa5e1749b86d94746c6991313530ca281c53556403b4d5275242eccb28623d511a21522c455838ab21591c4491126149b91b2a651c112ad8c7a7a29ce0901352a28a2b025e4b48518b5857a461ae9a88112343c22d852c651c2a5691c4bc84e94e1170813ec7114e224bc8db186478389875644052f1470a34d45d62415e4e8c31364bc9988f32a2545f8ab14e675510408e2ae95516a1ae2a455ac208158411ab08db1627d8c717e58c548a333a29c5a91721e5c82049d2c622c468a706a45c578890cb2c4348b927c48c36c4f8679729a9470bb22c808b52d217e53845a2e0e24d8a884592320245d6d2c447c5daaa26a548a3a5656a4209988b2e445ca71962d427aa895616a4f85691246c5795548426cc32d234c3c949132534648d10ba24485))
(br 101
(k 8 24 0xb121e2a43446316a2b45784cac24d436c4dcb14142c40af4dcb12d65848f0928c85390e16214e479860a743c7310f246408a1a260b59334b4c389ba7e5d49189690e588ad16629a5797d09615e61a2e2fc5a446896a2e6385892f25655835c538ad27e464b154418e5392b2be30c55853a2e8d84bc439174dc43cad16a5f45992b1431945448d0b335c8c822e3293e29c249621322ae6196b10228c258e62466d85f9232ac20c2f88746c22e5049f08a46c8c84f94e1845a8469b6344c742c30cb51162628b91b152244388150ea2624688798621c5193d0965f45796211a91868ac211b2bcdb09122e2d25387727a114308d109658c5a91b2b26388b88b9a231c549568086385aca716234d0f09f48c27c871232fc1e49507609f514572862bc2487109b35c8d96116a2b4bb)
(br 141
(k 8 28 0x4dc36cbb0750ad29c5c8439162ac404c910b55c14e618ab23c29d311352323c8519520724885191a2025a8d11471927da3e1868b8938a32cc4084389a84d946619310db49c468808a71a22a4ab13115ab285b4af56c26e10e8f9861225a8a742c9d8988af45c10a539171862046888b97250c28c8d13c47c9684d88351c8f31c618c931cb388b30e28e538b3226524a7885956514b290527645ca1830c41a3e50d3525648c2eca38c93ec9f9260479462d47da3e514599170732b4b108591f24e6d9471013448995110e45c398b32563ed2f0db23e2bc99043921292174aa89b0da2424598624c548b511a34426c990c745ca294329e4fc9388f8ab132478830ad2442acbb25e5f86d8af2421c4559011f630c2aa4d4992fcd3)
(br 76
(k 7 27 0x50c8c92d22622c5899e15a6b867a3e0e228d5305c9b69b89b15612d33d2f1431368b8a90cf2d41566792316a7d8399861192465886121e30c388d1282594b091e25e578b0a8a1622c297a7a1270b29aea993728aa185d31e34450c8130648cbf1712c233cd309110b2c4b094e09b2166b9331862bc2fd6125e4ac698a728a82850c9592321e9a88323233c2c4a315245c5a88f0cf2fc558fb11730c538aea7a51557)
(k 9 35 0x2a4af92d2a653ca38451268f92b23220c4d8c30c343c2486188133c35c3b16613e5589896a25a47c519272267d8b595e2a68b8bb07d89f47c858ab09aa5a6185188a1125a880a260c32251917f13e8b8ba8988f22455731c186808b108154cb5867a4e26e6b8638cf27cb0840956136464930c719e53c6b8811223ec999312266d8229524786396526e5a9011365442d8730fe13e4e863a1e35c1ac3190f0fe18e6793b122518408ea5689305a8d72b48093d5840d631c6d99ea982743f9463888d0a095126e5699215215133c808c92b4468791144dc6b95313643cb113718e2d5170878cf28e998224ad2d4589650cf414a893d26a5c816a5699e18e298b10639610f29993b10e6b92d17259835cad066ca39b69ba3e4f4598cf16a5848b12d2824cc3a8931ae36c4d95111a2744f84f95f0b91ae31ccf27654c5319222cbb16524e11c5d93f16a1ccb395f17224222c4fa2e4dc438c727a5f8458c70d72fc548b90c724c8586321e2c49b8478c726e2a45890f21c33cb5184688a38c711e44c8b8a924e26c31c4e88f24e234649762266d93717711a324959471265d48296124e15a89a661ae4dc93aa24f4fb50ca2844c8f9b610f51c918a90e67d90b0db13533c9394e2622bc8d14321c29c4987f324958478db2164142b9771f629c9b0469b60b2578c220213633c8f45c688484932621848092b2be2bc9390b0db26cb50298c712a27c4795a1845c8d12562a45389b2cc5040932b49095727a7d92722e5143099e1b62b4c71a238829c5997527642ccf0ad49c9592326e10e8f90f0e226c5796226e5249e9232564c423d1f12d2cc898539f6584ba9b109094e47d5108727458c9689d1c4548d115e558154ab1261c45789d2a214c648611a226cbf09b0c215e50ca09b618e5546da1613687853a460c729d370cf2fc31d132562d46889595619225a8f9f651a5e0b533cd3))))))
(br 135
(br 141
(br 128
(k 7 28 0x12a8388515a2cc9787711a3448589718e28a699122744288d32a5c43890515a31c5892f2165b89cac2162a68618d35242246989d4642ca5a8b306a5842c8610ba1a44287112a2b44690e4c45f81126990b17e20c4e96108a23434c692dc1a8ad29a1c4368af26625c298c72a4112a2a2e20e2d45692d15225c8b93111a42c638f21a234d1110b24430cc9)
(br 133
(k 8 30 0x3589b1dcb294f2624dc4dc9f94e54c619171465b861ace106a18448be2622449706996e2244d0ad25a3a89d041a623444b8791224646196a2aa2448709b96e5c83589329e5991f023248a6a698d116a44498897098840952698372222744b96e1552b659cd34b44d8ad1432b626c889312964eca30b38d6a984ca2e2ccbf06988d344bb1920732dc998b52e245c55498a6e1114dcd309526e4b89bac21365d85b9666344fca388956c30d4d1a71122e4598c32aa2d545068a62a79e60e228a19630d311cc51911039996a6853a6a23e5d8972c432445c308a716a9896d2c23449a85395a1a2234998a728c2dd4d05a96e2b4438a72c460448d712640e25b9310652c464a3277824ccb133324c7)
(br 143
(k 8 21 0xf32a66188d1222a46489916229c778b30bb18e30c5b9264c43cc3bcc49621d4c68c720e1e649939132a68888b7262b28619532862dc264932fc1e6618c08b120c8889328629d4704c54d2565b9552666944ad2d2ce4fcae9212a60af4b43b86192657c29a4a96e12a41d5314e3666385da8e14ec3a6a2723cc4cada0b33cc5396d132549f60b72c51909909730c648a720e31c58a761461762b4a712130c30cb116d44452d3105d1841c5050a959430cb712144c30c9f9e613f2dcb51321794cc6184aa225b42e58d232594c4899112a689a93134429c618b71e62d4594a91112641d4d14e4e7)
(k 9 28 0x34c9c93516e11c2783d149079554c30ee1a63594e1a68c94f05783534c238592324187106194e6583ba6e14e4b857a2650c58412669a224bc6587129a51429d2d3ec3ed8f12d0e2524569892766043c89da2253c345072260e2445390a72443ec9aac214e82873a3228630c589614842c4489925d816e24ca78832223444a90729c468c31021d49d9a625c388ad0b223ca18c92fc16ab096d15e2a47388322216261841a9e34c5f9212924dcf30548bb3ed170fb25a2448287522e21c8c9372764bc908812c624c50c968972324849d8af22e2dc4993730cc71470fb0fb29c5189b1661cc918538a69f66996b32a2fc638ef2dc3a85d85396e574ca88910e2045489316250ca69ce04393634c5380c64490a2c4b72ec598488d126e4649090731c5f85895e204b50e74bc26e13668979242246988832dc2d4e71662fcf312f26e4e5050a98c728e5d8ad20e2fc778a911a1765885916648c82a9e0b750ca69632962bc57d3f0f3514638872564dc978778c74842ec890538a696e1e6588872ec5f8b32da31c658fb1529690545c2ec5794520a5243ccb6883484598bf23241c2dcd318e162778a30a63449d048a7253c8891313a48c97896aaa14e7d93722e3cc2c9432655b0989925149b90725a5e48293923214e45c278912324c94318e444a392f0a193518c888c08852fa5e51928a264898cb1111962a828d2d2a45158d11a4145349d8ef4e4554710bb14e32c59d434c44d4779a21de4d48108d22229c658aea321a44089d32215e4c943226af9ce08f0e2a18c1a6a4ac464a715e2cc4d98626a7d827423ca71464dc4d8b530c28e4c8ef24c988911722043b8b311a6983ecd326a3bcad8a31ce2c44c8988d32bc619373cd33))))
(br 105
(k 9 28 0x161264264a709d4cc29c8f1275fc8095304797e404999534444484ac9f11e57842c579325491e444909452924ec9589b1122cc8087129e28c8713324c4443984793e514909012625a828cb513644c3592b2b61cc5f95315e2249ba7223213a889721324bc8588753421c5992f50c25a3a889136216a38a90e61265c8af133274f305e453a222bcb48f30a9a5e9685fa8651429d3910b32c99262484808b34f40772d48f09d2bc539f60a721c5c8f31962d50706889d1220f22443a90123c43847847a22538a296a4f84908f18425a688a7092448798e63ec48c7117254c8397622248c24697891a0e444a70e61644f4b90fb53c48c6912332c2e52b1372241ccbb0bb5ac56c224bb26e6882ec7d868912539111325a8898bb1a238844cfb29e4094d1650d14dc34444a6a2548c9050995143ed310a994624cae96b29e4144f8b09112645a83920427a9b94f2f24644fd6114d2e49185ca5e6344dd3120a3088887d9e64ea1611210e9b85a88d23c224730390b632c9190b1060d49b96111a54853a0a0ca174888851a44e87129a8096e0b7194688730ea1745186888923c5751113d11e4b4448a316a534a18b70e24c888a1609f42c5f9020d14b4f304ca323ec18c5b9474c42629ea564148985d93107aa19451074b44dc989e607f2052105b8a28093a6189692f2762224d88894e1465b89e881214328b09062c24a88d111484624255212242d490a8a12628c88a021463cc9e92b1362bc468a74c42fc3c87d8e638827a4c97e29c91093102224a988d0e226d3303289f20e1e64d933514bb1332225984c82b8a187f204a326226254c3c8af2c279895a221325398615d4c49a91913e11ca196914617654c978a312a2c84f90251444571112146488409661125b898a5a1121021dc538b36252127441c4d92f20a0e6888710992bc1649d1e64845a84c94e16e204b32e4cf)
(br 150
(br 155
(k 7 16 0x4c4204389121f62dc13267a1626665847cf323c4cca715e35cb10cb19e9085a43ed1f4842c5492e21849c93130c51c5c4b12429e8705ad07126642c5389f2924c4c09471026b4b126a68a8e2b4678a716e4645792118e35c5c4519f61f6a489b10a0ea9893a27253501)
(br 183
(br 99
(k 7 16 0x122204518b91521122443c95a13e5388712626642c27ccb20e2dc618fb034484809071f611265880ada29c490c322e2cc2147925e32c498b91d4202a697912228c5392f10232c3ab120fb244689014e41f6568568f2262648a6972194688aa2864cc83a7a0a310a2454312642cb88d114e4c48b8808ea4bc9d)
(k 9 28 0x11e25642cb593a29c5c8e709e93a4d84fa6616e5993b1f6136658659ae30213a90891262679011891ae1dcb10852dc5d0d625458c489710b74c54d17e26633cb30b12a43cc5355328c194350939624c8478d71662fc750b7196538ac9894f428c6489517e08126ca91223882665891e29c9095a27a9c8604810ca1c4989211ce35c5f87715218623ca32462cc25e4794e0b14cccb05ba8a858479a22486785b9f65c87d88f47c4cd0113c2fc22e549961192c4978c91a230c679314cc29a51aa614529a58a920d71669995327a42c438bf152a186788f19642c5395a15a5c85c8b314e30c2b90a10a5b85c8821463cca28a925e32c5b8a711e4f46897105d2c49908f1232e50708f4041327992b16233c0b4b7292146838d702d3ec0b49b10a1863cc679311f635c751664e880a722d8534f308a16627c4891e1dc1ce328bf05d11e6449e9192464885714e6585896e3245e43292a202ca8136319622447109310e568a18ef27a404a317211e2c4214a316e32c909016b433d350912029c8428ad12625411ec09221e498898a9a4e4b88ea12114e9a875262404689712b255c47923071214169ad16e27c9d2ec0bb54d432462a6858a1936246598778c099e6d54d0ef4e4978bf02ed3323c41cb72ae2044389321656c5f8cf3cc2cc778f34ec4849ca5614e26c5c9f626698845cbb12f11e7d90b35c2c4448999322cc5b8750c6658b5a022625c40caa6899931174a49191a22e4b10b11520ba204995e44c41dc32962484688b916e204390b109933c490cb40416a8090a2e24a858a6a2167144d15b20244842a7aa28265352461623894935a322489590c245c2c42d0b14bc0b59d0811d41a97110a3448093127473))
(br 169
(k 8 32 0x484b15a4ae89d2da7049599530228c9d8cf2922044ac50d5b16a5688fa6a0e2464991430753cd8911f29c2b418c79962254478a314e2422dd57089214a49672ec19e79b222b62b4b397f16950d0b0f33224649115b19d1922648595d50c3a9495c447ca48812b253c5d86796a324498b724259c56d2b12130c30cc714e48c644d75ac19e7da5e2d2292c89594cc5743cc7d8891c526571092644715570795653d0ad91f1cca496715b26632461946302a288f91e31c4092f5340ca4885a8e69c8799591692742c4892924e44093527a688858859ae4cc9d92b29e34501)
(k 9 32 0x366484b89311223448b8bf29e40450ccb1ae1865650714e196979390911ce3253b0a720e2dcfb10121627ca914d0408e2bc8f33524bc858cf16e5c440a9a0e2548c49712240a8ca0d4244850a69b134a56cbc95f30a604678c902a58b6a262215a10674652c4b885a1624c8b88cea624a8215a1134224c70c312f5350113314e2653507992221c2249f14e4bc839211861e433d01085b422cc419b110249c9a971232196c49621ce204448cf31c22e3b8871862045f8e20b13ccc911716a5b85e4b89622449917545056a0220430c90971224a791725e1466593b1f6194688aa0bb28641c5f8cf16e30c7d8d11922cc53899714518891220b42a8952721f63aa7a09f15a2dc8598e18420e3ecadb02184738b72ae4bc688995e4599231625c8998d114e6b4a287510a2e4959231321f62148092f1624aca3923132839571661cc7993a16e32caf0a310b31c798fb0a710131cc3053ae2404b718932c4a8809212b432c448a30ea2bc568911f65885a50b28e2cc958c310e5649188399245c4a8a91621d47783b9e62dc9a9951722025689d27c42c9e9471522fc10a689720bab88b50ea1964893207115a588c710b1d4308950c72241f651a3e6544c47998910a2dc9d075264810a3a4650c598a31434ccd68752f63ec638ac9472743ec9994e1f6ab8acad61768f86ba02478838cb4e58b))))
(br 159
(br 162
(k 8 19 0x33cb71de2a4738c30992fc478d714e4cc35d0727a404244b08891325349a88132c32c32d0b22630cc712f2622028c88ca9a264a4880ac21e69e8f22f251c9897126a1e6b08992464642dd3d21640441cc71014cc4d42c4f31f69793a2564644c838a0a302a68534cf19641d010bc9123cc3890120a2344ea4227a4644052104f4d42645d2d25b48288ca9a246b2ac22429891351c9b92b1a24cc9d865a325a497897a0a41cb0865a0220e4cd651052644054d6741f)
(br 144
(k 6 24 0x27a214479f647c2fc6789aada79867a7241c978e713e2dc3edaf30653c5393b0fb4ac45d230fb32c47d6b13b51c29c588cf1762b45b51f2d25649c99d11165482856aaa6188f8852c2114ca9112624e4b5053aaa5b501)
(br 174
(k 9 27 0x1534653525e48c3cd1f0b112f0bb4ccb916a2a97114d56462dc90b14dc4646b91e23214e9a87222230897aaa56c39288a92054af2b0a62172638a994d26e80815a18a6a264ce9552924bc838611a2448c89170b74c491949594828a3818a3e4bd39139091444b0a7a0cb27c1d4c31922243247110a15f216216a9aca5842168ba02224ad0988e72b4689612ec0fe889390cf404b5063a62be8a992f13e1944648f18639c778cb2c430c524ad13726c2656111760c498b296a2a442ccb1355f4f31e445c9797129226c9e98b0539f68889cac248c6593720a4048c8399372c248c204cb42c2168f93320a464589172e24e4689861194448b9612265b48293b24615a9a93d1534e454cb7119194344a713e41c6597626e1e68b9114c433c538ef16e0a644c8b99620c478d70cf3ec4bd070ad30cc707c4c45b92322e2629e95929240450c8095929e39c5b8a197629c5f93d27647c42d5332a1ce8b8b9246888b0919674292568a716e23cb098e2225245c88597e35c738c74bc2d68892f41c9d)
(k 9 34 0x14d0fb26242cc589b2b6c08489e61c46888f0b499529ac0a6e214ac8cb2e2674b08408585351a742c5a5331696746b98e5c4ac95b1620b99e65ec659863ec5354313656c8b88f90b4cd371e64ccc194b604838c711e4dc4d95f28656cb89612b2a987d97228632d8b44447d2308f8ad604245075b41e69895f15245c5c9572d254ca39072b6724b69712b25357d1592625c44d9431865850505e4ad11e214ce95b604838cb2e262cbe9232c2aa854d791f6744c58d736a5f465937224445011614f4196585351e648c8388f26e55cb8a2622260498a562564147797b2aa5b491a924bc186358fb26a26c5d8cb2024ec8992f113584958a3a4611364491a7a176a9a721374d4bc9ad32a31c5c96d2fa5644291333a4acb89012c2286a493a1962dc329c918e674958998cf06131c5ca2223c4448ba6e56450cc08cb11e26c449912565657d10b5c42256d04ead2585bd0b0a8635c9d92b13644c1329a99623cb8b4a56c809312924bd19))))
(br 87
(k 9 28 0x18311f54cb8979534aa8c713133c08d47137414d2898aae2ec5a4abac229c4dc53a9226eb68b91124f43ec1f68f9331cc5c8b30752b493899ac218641d131613cc3ecd71961ae61cc713723e26e4f5116c452d2314b4c5350cb12335d0111126618ea68cb2628c92f1310a73ecb695728e2246890119630c7989397610117647a462664dca389f2462cc535131e65b51f09a8e657c5493123e41430ccf20295a722ca47ca393d0c31a20b111cfb4d4598f32e21e64f5610d11e68990120a4e84689e93a13d4c491aae26423c618e729c48c4eada44c26279ab62244c4b12aa1831de2a53d13929c52d6d54c4c4ab95333c4cd4d13114e27a166998ef1f633ca7aa632c899550e457c2dc838990c333c9d29e5ac9c92f29a32caaa5612f4c50506ba228f84ea020fb2621cccf17e162658c31333bc93a6e27a0eac094f14e5b4a492f2c20f34f4b68b51323ec6894911253c3891f2c2d88a90c25a49b9132aa5c8ac895a9a8cb1a18926e24c589122a57d2da5fc9c91124631cb08b94f4538cb0fb4acb589a8a919644cab9052b25ac97af21592ec6394b2b64e4989372265ac95a3e1e632d470a739c4f90104a93922454c732625545690114727a4e8c7222584c30892d521)
(br 78
(br 177
(k 8 24 0xaf82c42dc5196f2ca50d5f574c695731298882ae2286b08b0893146634958913225c47d8d12643cc4ccfb13529ccb8a329e5ac8b8679323444ccc698618673a2214627c6189311a4145b98e286584829351ae514444fb52468a6a1a24c9371374445f8a922649c4f49d94724ed09912e224eb08c729e5248b95928ab4873898a1631ca394f1de47ca984c5433ec5f8d724e44c9194520c4ac9e8a1a3e49c9794522683858a0226a2cc8995928a27c77a3216d47c9e8830f351c24d872f21869d84acc32cc57d5d08109aabe319f61f6ad861a462868990129e45d21)
(br 195
(k 8 29 0x10711e4ac589592da29c4c9d5322524ab849c9a9e657ca18b8932262ab94920e3083cd275ec568185310fe8883988f15a16c5b499222188b6b7a28c525c923e0790fe8894318d2dc4c5c94f43ec798b32a48085854546441cc703ec7907933d111322220f2988a72b42e5572a65149b833d1158430c93a0e0b31e52f1520a34d5130c31ce9186189922e57cb71350f20cab09712b22fa58917132514549051465b4f30a31572c4689712924dca291920a404d48619230733eca78711523444cac21e65159d1855d0524ad0dc388a329e14c468e713e29c4449911141cc890120a2228c8d124442c2f6a1a3e2dcb295b29e26c7d91705ba6a9588bab21a29e97120a24eb0867a2620ea285bd1f26e799015a41f618e8f90624c1f6618e61f65189e93648c7388fad622248ca709e9869594f13d45c0febda8e40521)
(k 9 33 0x123039c7dabe18618a7a33cb5844ab22da4f88ba9e222564a70a720d2113d2c4488588891222157120226a8c86789f4c448c53ac22a651c6789f2b649ca793b26e5ac30d3529611253cfb41c4c5a511710729d052ca18613e594919132b25848293726a7985310640413e9090141c2157910729c2dd4f05bd212b65b94726224cb29f6a28a28cf5243cc4f93521641c4f54318e39cb789120268842d1126a3cc9909a883adeb68992ca222a495a27a1e69a8ad0f34c48c8b32869985952b1470e74ac6ba6a1729090120a04ca6a4fa3213e9b9452c22667981224a93e4f51f5a4136a2a5e0a6688c30d72c4be8d8ada53d353425e428c3889f3922c5312265c4b0898a460c308d835a4899232f24c41889535e0e42c47934a9985bd114ac344889220e2ce85c94e1110b147d692465e4b893245c2622645ac4d8ea2455d23c444b48b90a35f4850b493112435cb12c25c44c4312dc2ec4c8b310a644265352ce4f4918b4ac2246c4a9213111f5b49b83cac22546ba7a41c959ad0a72aeb29850f35f4b88b2ad2c684f8c312659c8b9a50ea6bcbc9612ae51c9584453311130d490520a2538b720e264ad0a71313ec4c9520a610a7d8a725623cb88d715d162988a912b2dc4489f1322fc6890724644c738989e69784cd312d28287d94f22231c2ed071466c4a38d98952ce57cbc9710ea47cb494730cce92b14e1f65c840a6e4c4be8134548a709544d3d17253c5dac24bc30cbe9372565847d95a9086ba020a34d4288b714e5e4489172e240497899a6226a9098d465bd)))
(br 177
(k 8 24 0x618b52463ccb392f22e9888919ea2879a6e1968284d55d20a1c44b89129a224ad056a6a4c8859a226eb48204f315aa9827d3110a2d45395319e4bc6532219642ca992f2b651c8fa321968089e8cb41c3ec798409862cc26d5307329c2d4cb1ce88845ccf1235844d4ef0812cc47cbf0cf39c136569ae1e6828a713732c1629aa922a64486523240483b0215a14e4049b1524bc4888911a24c234cb20e4f43894531c2b4234b317e6344a86396a2d25c895a92224589190cf26a9b85ca0a1623ec98a7a13e31cb08950b74dcd10611f628c3ecc71ae2fc5a8999262cc8ca3e0c72d5010d719e4f4308689622fc28c9e96e53c7d91716aa987d88f92e26c2dd3d0799f659867a7639c9789f1265aca792328e32c8b85aa02908429891534445689321640432840a9a31c554b522e202a4873a4626e31d050fb58431d1930c55)
(k 9 23 0xb10c317e3ec5989b12733c811121022a4a993513282849d0b4448c8a2a7a2624788288f5a49c84793b29c8f86586591e8082987798627c27cf34dc23c196638a71064644790124647d5d25618e4d869d1f5a426d27061b9201c95a724dc1749b829a1647c538992d21e6478e709f15c23c9311f4e45252b1063f85744c8fe24c548e72d223c6b93913732c4aca708f10a4e4808a71962b4b308f15a41c6598e11954c6391f20c375ec2fc2c4cb1ce22e6b865a0e1629b8cf0cb30c26c710a72142042c48f26423c5989b8ca20449186254ad9270ee23c8f90220ca989b0925a48c939112404538b32b42b4618b322223c6598e2d891858a622348f92726a4648884d8a29e641c899052324048f0b111e41c7113954c30c808b119e569762ae0b127d3713629cbd969112524a98bb10b11f4d51913740432c8c88531c4c48faaa25e47c9b98d4142ecb491e26a41c88a7a1522169788fa322329b95b192594899172022a6918b0a0a5541225688f1e619e9b93d4c43ec8ca92ae863883a3e4dc79877aa62da88868a6a32c2ed2b4e442c798589322326789aa0e2144c53d1a24042ec8f51473))))))))
(br 141
(br 133
(k 9 35 0x25c20e1522d438a0227e4c8971a25b8539866342653334c2fca32c626e4ec9a9472664fcab91129e50c988ea16e8b832c9faf2464889172441cc5195a16e53c8b95616e5982dd0116a28c988751722cd271161862aa1965ba0e5d91f0b70f22a42b93122218c4084095616e179710c35545f8a711a2664884f10e51cc70971a62442d45b8ad1064c8ab14631c5991f24c2dc28d072c434c5993313628c6386591126a4b48c9371361dca88bf0b25549102f96e398b123e978998972ca584c907712627e9381869b99325e4fca394e09d30c5a98e0a6a98539261cd1f073116a78af8d614e1ac970b705e21c6194f0be48ccb04598ea1847ca598e57c4b92f28a4cca794310a1ccc902dd5747c5d9712fe60c3682d4c184b2dc3f14617c47c8724658c498c32be244398d328a32c4b90625a21c69896abe29ca39652a625c9f92302fa8a15a9f97f2aa63d2912d4dc27e94ac22c21c4489292a29aa0e24e16e8f8732ccdb02ad7910654c4b55506b5bc574652225849891709e26ca296e62c5d89ba9e1465996d1a65fc4895f09727e1652649fa6e11c4a4b52a62cc5d84ba2e1a6a797e4cc47d2f3ccb712e2d44989ab5e5b49795d2464dc28d952ea57c9d851ae2146cf851b1a45c368b31221165685694e1064289885196e5b45a9e62664c45b9922a22d64baae12226a7997e1662fc19248d312ae5b85c4b729c448b520ea2825cf308136c5144588ba9a29a688ad14e4d49196e22e29d334a428c28d5d129514870c697e26a5b86daba5d4990d1192638438419262aa1e65a8689764dc918ad2dc2dcbf0ea28a648538c92443253307515a6385c4b71553449b8db16a4cc539329685d82c97e29e588c91663365c44c96e06536c871311312dc4c8b12d42dcc7464ef)
(br 128
(k 9 34 0xa39370aa98632430d5f04729c7732a60cbc94b28e21c53905234c4865252274558aa96224428c999528f8589a218c55c1242bca314e9b854a564a42c5311374fc2754512128aa789ba8e2321b83ba5e5b8488b115215e469455b420c9ba8625e11e6192e1762dc4e8af08929c9784eaae0e4278652da4e4308ab10a0e23a8539221223c855952638518d134cdb0b749c1121e448a4e5a91705a8a713a5b89b11628c2dc9086948c3a85a8f22b49d91701ccd30e4468690e244ca68af22e22ca91171172342c89b16a48c5793b10e28c3a99611e5e42d4a92ac488358b72c42345689118e2e84784795a53caa97906196e588ab12234c4685b9521ac9f85889d1561b4ab89110525cd10c331c2dc4489109091e4685b8c72a42345892925aaa94e6d86885884595629c5b8c720a2be909530834a4db2662d45792747c2a45a8c31a22ac388791222420c29692b1894a429c770c347c2ec6d13755c5348536c2345d0a92b42353b0910892dc5498e16e8b831a46b58318c73250705b89510e24463a0e22c5a9110f216a618c92fc2bc6989998e2ec5987714b1a64386d92e50c2bc6398612e588d11362d45b8bf22e4985b89395e14616e5595f12e2d49da3e16a4d86d2425144ad4f0b729689816ea7b5e478514e29572dca7a6e2ae4c4bf9610da2d49194b292514a889b24e0c596e4b9b70da52455a6e24cad893976c18548a2a2eb684589095e61cae8d12fe56c3694509e23e4793722e116a789304ba6e49cbf96d0da56c9b51c23e25c898ada6e2b68b96e2bc2e68fa562a24985ba425b436a7e07a2541ad3713728c9596d2be1b4298b336c4dc6195b25626cd305aa2e978599221a612645c1aca296e30c3a9a22b4348a28c332426e2d4b72a4bf03ba3e11c6488312665c4d8b528e30c2b9174ccf3)
(br 93
(br 143
(k 9 24 0x415331165944795715e186898ab8e74d424c5b89a9ce77822ce724416e73a622ba2249495529a5948998e29a4c49496a4e40e64e4e709d31c308970911742455f2ca23c5b8b52ae44d110712fc2a63894d2da51cab8b54b42dc9a85ca4251c939c511a21c649332ae2a248a0e16e22d4f0ab1de0a6a224e4b726a2444795520a798bf25a30cd105889d15a1625584e8c20c2489ce61c4387796a28c5794f1a29587385b95621c2385b9864c430c7917e34428cc92ca23c938ef29c2dc2544e90e0b721ca30ab344488930872342dc9691e2222746198e18e9989c94744c24c51aaa2ae2229995e146444a714d08d485051273bc57448a6210e18628c2394e4cc498499de10e6382b5351a42bc519621164ccab0a72dd1936c44424c21c9525a28e1e8ab0d25b82c4b739c22ca718e32a48849a662729f8a996714d57cbc93f2ee51ccf91a08d4e56d098a9a2ce9ca4e2624fd21012d571c49c82511a4442e89714e0ec5344e9a72be2acb72561212dd851574cc1c4911570b92aca305193339c9307911211a489e69a85454d2ca23c428b7414fb)
(br 153
(k 7 24 0x1924b8a71f630c3890708520c358ef23236caf0892c43ec14c779625689a96f232618a886193aa18a196a15a234a739c57d4f0db23c30c498e71f641cc713f48c25c8391312623c4ad192ac2927390724630c5585f28c24ccb0cb9f617ca395520a5fcb088f13653cf30b10f324c568a719251c8892315630c658c727e8b81750728e48c9a93b23224c7d9111963ccd3)
(br 173
(k 8 26 0x2bc2ac83aae4ac9a95f03e50ca289c8af4fc4889f8c92fc8c841a4e196538498539861247988e6344985705e21c830d624ea98d8abe18c3b94312745c2bd3f0932a2244889850910dc8b84913c15c619872ce2ae7d87709a95e539270af57c0f849a7ecf84d871514244b139c3ccb511909e6385f84496e4ac6485b94e16ea18c727e23222e989ce22e938bcae6192838838a74d4325393bc3bc648b7063344a308b95e4fc2bc932d6286778bf18e1e6558b504aa0e50c4d8a718e6191128e908af92717e51c798ab18641d1313f0c316e5787916a2447989324e2fcd3)
(k 9 31 0x76cd8f30578a21f69a9452325542b50519b2445145f27636861a8627e2fe838ab276909850954b4428ad39c488cb27e4ec5896b1a636c4fcb705130c798b32260be554b38c3226584a493b0da4e50712eaf83246d18625a4891e0b729ca69de16e6880c94b4798772262cc658db2bd571574c429c9128a4e429d271a22ae47853a7650c41cef0a6a5a4d4829312724ec0ec8f24e1866996f2222cc79ad61b84d4fb2ca32ca68b325a4c422d192264441b93b11e344930389ce34c658871e629cbf09d9312223cc9117e2c4498b718646432c499431f630cb39ce4fd5d0478ef20a484a18479f6838bf19623273911126518a685ba32554b28c315623253889a76262be828abe0b74c49092d1741ce9f8b74442be2f88f2aa5f477a0e2fcb513f19620e2bc58c95abe414888cb39c30d1328611a4785b8c334c41cbf08b49c799170b71ce5c44d4932865bc8b847a222c4969f60da0b741c9588d5148b85ba7e50c498bf3444d49385b9ce414889190e72bc414db2263cc39cbf55c20e2b8630d2444798e712e21c908b922e2441e44b4912c40fc932322fcb551c2725c4fb27636c9689108948423c8b0b734439ccb14e24c4b51717e6389c8a18c91a24aca991316249c41cd31513ecb8a8e25a799172ca28e888a395e4fc5f86d9de1f6498ab262a7849cdb15112e3bc5385d2244689317e15a16e5a9ce0922b45c8ab1262fcaba0a1ceb89170f21b69883bc5a91245c224e70ea2743c8872c420e23cdb1de518838c317e21c468ab2e239cc706396a45c989960db29c49847a323bc5b856986b0898858a9e4e4a89612e630cf310717f18e618f30b149c7788d15616a5c8559262fd130429460ba4689d0ea11a3684e89229c618a29a61125a85885d4b40ba83a7e2ae5783bd074e43bcbf11732c146838c30ea24cc734529))))
(br 143
(br 125
(k 8 33 0x25cf30a8aae23c1c97720a4ac9c8a8abe2648912b2c43a8730992bc63a5a4c4648578ea444b295f099144b78b792e0aa1c88f1351cc5a820caf1a25898615f274a89560c72dcb30b71830b754cc324c1c44489e12d3cc4595318e4143a8ca1211629aada2443029698931a4e425d512da57c5c8b1122a38518c72a224cb795f1625b44891a16e22c3cca315e1cc648932564e4488ab2da2cca91211064e4958c72be2444786b1562c44b88b0e62345490529e52c9993f28e54d0704b48912a57cb39052ba594ad8ab2dc649311622cd2709329c978544a326a4fc2788325e4ac2c4ab2a6242369472723244c8559720e64685b92122c1065b94e24229ca90a90a329c910a70732de4fcae955152588c94cc2dc7996a16e152558a757c1c4618b708b28c9d08926a1b52712d1224449892131ce7)
(br 109
(k 8 28 0x15a16e618950892646885896a10e2789587729c5545391e0c320c4c8d11192c54708d14e344888a94e42e4448b52442c4ab0c316e0ad16e839164e87388b2326484586913a2ac6484f12229ca18d629a11e889e61623243c92b0da17c418650566189908e2445c9ce23422cab29e34421c7322229c750ab0c311e29c908b50e6738f310649857c29c95aee1cc68c7728ca7a6612122c4485b9861d44984f1924cc48a2614b4649a94d1352dc6493125a3cc9c95513a7781943089d06652c3993316a518ef2cc04a29c2b49d5444652119215a5494d1a24c45545bc752c44dc3b0a31322cd2f08b51c57c899e61a21dcab1332be9c895a5a0b352c932bc0a92b5211132745a92d147464464a71194143094d2ea594224912220ad444c90b74c4c7)
(k 9 31 0xb74d43295129a4c451d2925a3bc9c877935146444a592d24c2796d0d14ac97895a32244264752762323cc5a8d12cc4a54f13913a2b44695f3365fc9595528e13c4494f0e64388c9924cc344c720e25a20e5185ba221cc28d4329624c8c9861e64a46894d26a17e4c8912a24650503cd534d4a793127652c9c92d29a2d4998b323223ca88b11865584885b8799431de5dc4a88f24c568c928c438970d131c5482645b92b17225422cad11e20c2a9261241e65446888f26249868a520e43a9465582dca30c225a688372c452c4e95d28e4e5210f30d128c8c87519214c488ad10e2e44c91212e31c2acb911e4e4aa8af9e6254648611129981dc970c928c9c8518ea1464c82593a14699828d6d2729a84c8799462789986d12a158c197e03656839956023126518970b71b411c9d27e0dc28c4f22c28c28cb11942b4c730c121224c313221c5f8c7262444488ab0a324c484a91de5a9ce16e1627989910e344838ab0f32be618b325e2fc989112bc2321115449d8b558ccd97f12e2349f9ce414b2955272152839271562dc2dc619572aa41c938a929e4d52b1660a3464839051566494715e31ca7)))
(br 153
(k 9 33 0x13a1122644887717223c518b539c9194f0c716a2e4489191566d8cb15212e28c50cc312248c5590213536d2f10745c4d839cc33cc5982044c89b12253c9195631cfb0f31b677839c7789b1564e8cb0ab31c5991a3242bc88b5e23cb998f18620ccd9652d62a2c193b44c6597f2ee16a3bc5587315e25d2f0ef4fc30c8c8ca4c43bd431362cca78638af06527e4c43b96713f244778578ef27e32d8339c39cab36c28e8994d2225dc4d93128632c5353f20a5fc5996f14653d2b1e61af2bc60c5593f59c4c88f0ca18c4887708d32c5497f2de50c9189b29e51cfb0b31313cc8887718632c63a2e498479771224dc8393110624ca391115a3ec398cb1e612e1b6aa8aaa6a12e799472563249f8ef06491923c14c750520dc228449f62d4688779312323ecad906264af39c2ac65a2e1073bc899191f62ac9b28611915e50c5699d2aa0d42a8ab2de4d4ad81aa7e7398622e599620ef36c15e4e9861dc7d8779e613a5593716669846426a51a5e2ea4792b27e1922e48d1962325487d953256af846906264464ab15f27e144b795530ce718e53c59820a578a398e48d192aa1226584b91a2aa4bca316611a4b4aa8470ae9b88c9526d89a8c341c4d84b84e4a32aa738b0abe20c4d8c90852cc638573bc15e838779b630c888fb34c3bc598ab45ca7)
(br 72
(k 6 21 0xa192d2562569fa8e73883a6e196898739111b6398659462a2ad8479561b6a789a9313bc0fb1cc9695b10e1741a88f15253c4c962978264b11169387793a1b66987397e15679883a2e2cc36cc7)
(br 148
(k 9 26 0x15714614656a0e2d49392f09b3bc81099144204f315e2348b8a9272104214c486d8971e644cad08b174ca94f0ea2e446a4224210239c4c9b6828568b511a2657109c9462144e42bca326411ea69392d46187534444ca28b3135146594a88ad3cc525051131e64ac8b9862aeb08778e71462bc689b61b628e7398e13244cd312b28e18e568d31de1a26d8b29452dc2b48f41c9d07393a34d1908b9ce584a38d11560dc9c85696a2cc2c2578d1099414558b304c9024b88ba421173bc8b3cc15e779b60f339ca304b0ea65830a3223241844c8322e6389f9a649816e778469ce32ca68c70ad2a43aa2e2d53108f07325653c7991724e13c36d5725e5b8b310732c264ef09b0a18ef514a788f186634b71560ba5985992b45c970ef11a3a81a2959de3cc3cc8f28c3bc39ca308332c988479e636caf14f16a3bc8b8f348416e838909de32c9387925e39c16eab8ef25c30ca32b4b11210b541c8b828c750971ac399622dc264bf0bf30c638ab0309b62383a85e46b2c45b4d11554e4a29510ad2d44791939c23c9087308d2325189315e26c5a8c708e62c619061de106484484612561450707559cd31451de22e95a622cca7)
(k 9 26 0x106cea4244cd89372ae4ec0f3484fb2864fca78739962426d84791633a9b8e211e538389de25a4d50713106ea69751372568882ac478a18a72dcc68930dcc90f31f60fb25e44cc90b73cc3596b2ba1946587d94e1f6af8d139c418459de25625a7da0e2763254328c23ca786308b3bc3c8738d62ac39847a0e1de4fc39ab614e4987790763425c29ca34bcad11908ca4258820a9094d674ad89b0a732d070619234853709b16288860c8b27655d1309aaae7d8909134bc2426d9a615e79823cb10a693541c698fb20c2c8f325ea28368fb08b36ca788f2261f6618f313a50c69926a380dc4bc55a5a5189716629c838599de53c88877a8614450c96907515510256345496212420cd32721f636a4e0f328a5b45396249c369672865243ccc31f68b820c25cf311726c4c96225ad8895a8a2a4534893220fb51d710a7464224ef1195842a2588b932a9086d8a94e43bd310b25a839d5513224cb397e22e30cc7))))))))
(br 147
(br 121
(br 128
(k 9 27 0x1746b1a627c890d223438827c652a66748f8bc9461d4d10891624d87912209c96a4486909227c3c89496216e4d87133d2911a504a787114647c6884b2221dc4a8224650d21c44a96e2c4bb0358892dc468b12a44dc32a62071194d70b70572544587723e28c988690ea2446b8a91845045a9662b45045a95e1622bc8fa6616e6485b82dd75194888c91668b84586915a2d4368950c216e578d10691622b44b8af1fcb687512216e468589660d24f85994621c5ac50cb70b62de91891abe20eb08a091732441d2d0b12bc57d532ec27c5d8950d24dc568831452348b86b16a99841ca91222bc469a609f28a4cd071622cc22d1f4ec2c54b0b10b52443a86915a2ec4386111a2dc16c5da2616e69845992484cf23c11e27cbb08b1525b85b966166a08a30ea152438a39a234c5786127434c34cb19510ea25cd115a45c4187f02d8a312e6891715e2b44286913a5b8589ae15e6485d85d96e16e688b122c2468b88b2ccab)
(br 133
(k 9 29 0x2224a4d111228c5a8ad0ba5143592d27c408831364ac9e8b126226a7d84a4b345cb088b9924dc4c82749684f96a1844b5292c24f49894b28c2893f12d1622fe9b8a0a2623ea789b859614b093109e29e5fcc29372d23452b15141c2ac9bade4584f93612a274a092d2cc4c5170689562744498722e5d85883084a8bb13aa784c9a20c420c5d8be288a0ade1169685c92d27a52cb091328c095690bb45cfb02513a5449f97911f4444093d262124972dc1634d49581c4569169889b9462c2b4898a5a5b90712254817c9f96e2d45189f2be4bcd308b27a4b4948c3a3e166959613360991458b0b344c22c9d0b6a5644c5d94f146274cd8a9a3e3088394f226b7844c8faa22c84e845a9e47ca9a6212d47c2f95d29e5844d9314dc17698a666789496e17cae8189324087719b274328a89065a4488458f2124319c304765c2784592e16e228c90832c426c94a660834a4ab0b71842b44d89d1564bc4f95f12e5984b87f3ec4c494811c7f2cd1709f34cd7)
(br 131
(k 9 25 0x29e9487d82d5512dc9e8949362bc5f4d72c49b13e16cc195f0c22343b94f11e15c22cb715eb584e9a65742525a6345792b1a631a308b5129514389351616848895d272244990b71322560e23ecdb2c49c9352c24444a9a21ae14f4a4b14cc4ccc91352222d46d85bc8f28694895a663ecb90094db25a5886b0812dc478d30db1fcab0be8d32d5293445c95d1d34444a92e3254326a1a61d89a8b62869189fa5a0d65582d5292466bc648ab524af8534d10ba1dc5696112a324388912224d4af93953c4a49a89095e51453d5102534c91a662661724589d15a2542b4ab09f1dc6486996e266688af1444b49494d26a2663595f4f42bc3f95f192246478a8a0a1929f8b93ecbb14d28a2b49a92d1a6684ba95d0e216eb08fb272244a90b755c5c87f3443c89115213e568559461566b8af1054cc3085b96a16e4c89491116e58823cbb1aeaf82c4bb11e15c5c88711c22c4ccab54c26a5b93f1324ec579f61462ac2dd6b20c1ae4587d9462ac811392a664811694b0e1fcaf8d10652dc518ab1f61069593b0b754c2ec3c8ee25230e459ae6da3e11623c0c25c9b329611d430d32dc22c4f0f22224884c8fe1324a847823c8b34c9a8b113e4bc6b84c8fe47c4a93a1362c5330b128c6444c8d32ba9686b9292bc2bcc90a791623e2d9760fe568264b12c225a4f8c394613e2c8b1a422528f8b915e1761fcad12d242224952d4cf)
(br 130
(k 8 27 0xbc8bb28e5841fd432e49b8d316d0baa09752c20d43885caba4e4a6889a8e1e46489122c4852b1212c44d5311292a25054f15d2c24c8908af13e35cc896126e66c51d4f48c19e5049c8991ae4593525657cbf8af2a62aca696529e11689b0a13a5489083b2467d81762b49ca8634d211f63245589929e24257877256998a88c6a5239c699691562444a4b9051504599612564cc989a204595d5a4c28a8b624fc57a82362265350991444a4615512ba4e894b4a153145310a8a82345371311372a6a6b1a262534a914104095a4589a9f61e4308d134a214248991722a4891692c422c9a850c811622a4ad262574248678db4cc2246106a1622258908b21422cce9312a64d4c88a30c2214b48ba9084485197223c2e4b71412cc54ccf1312ac588a95d51f)
(k 9 30 0x5b8b91513445a8831fc568b90ba5ac6489b9228f855ac22045749d13513e26c9b8811ceb782dc9d2cc1225d91e09c96e8f95315a2ec579752242ed471475142725449e8b35043099e0bb23d4313713527a4e85c976286a98cf0458fe224b514351c54d6f09d48d2105b8ef344c388f0c21567385b9020c267827cd1282205ab0f208f504af07f2da54ca788f33633cd09430f2a28a985b9a222ca78b35442ac275452da584c493915a4d5214a41345a9292ca2bc308991f6584a90b692f17b242a1a52286a388f12133c9f8af090a868f8bd9214f4ca9850992a422d5d1893ecb10ab0911622fa5d85d35a27cb194129a988988ea6441c4408d15bc448a28448b13522cc4f8ad2264e94127e644b48a9262174b1a421562c4b916954c4b45da9224634461d452da1629683f9ae51c4e842a42684166b69235042ae9e93f2de534b994f1521e4c6963292242b6afa29a98a52094a62589410995a44a49d15657448835d2912ca3975595171430ef2bc2bc989ae998d305c8a79762dc7393b1a647855a925fc2753735e11e1a69b9331ac5cc9b0cf4ac156388570ca1ac2649d13f176274579730af2e41dc47b0e1d83f8b289d2dd3709113a1fc2989715aa883f8bb11e324438af1842ec308d11d42544789715a2eccf15330a1e45688112e28c3a9068f84f8cf2ea98833c3b1565984dc4799e54cd70bb06896e2041dc9f0c920c5c8af47ca38d311f33c2eccd86128e27cbe8cf4c4b084e8cf15a5843ba6e2624dc9b161116598679ae2883f8870ee344418b326258822c8f1622cc4d8a696e16354561161316524bb16123eb48419ce16e2ed5306791e6b852c974cc2a24588f0cf26d370bb1726988f8678b28a6a885896e39c6893a26698827ca096b22c699611764fc574a594133c9185896a255210bb16e2ccb6a72a1853cbb1ae1944b94b1564ac5bc812fa2664e8b345d11)))))
(br 131
(br 125
(k 7 24 0x6395f1062896e2653503f8a2a285baee176578a899223c9f9491214f420a5bade27a9c89f95f15e23c569392665483b0af4b4a189990b4bc18c274b72162bc2788b48c12c42cc747c1766992326e23c5f4b293929a5849b8a311e9e8811922a41d94327e47c9789921c9d89d8d32c65249796f27a4844bd9725a6b458d3f1a2216b28344a347c47d3909d50cdb)
(br 109
(k 8 22 0xae8a72746996311122c0958d18d144ba853a721924e5051795242649ca8613240885a8a27235d3d0b916229d2d0ad1621845b8a323e5d85684484cb1a6b88710a1165d89f1025149ca521ae5fc9b8bb27a5ac53d130d7272584bba8652c95827a45ad654c9194b58c172459a69085691f1ae2dc8995309e0d6538538c229a428538fe16e698ae9460764b96754412e58c9ca862a6af896a3e15aa593715128a2ac33d372728988988342c5449c92115a238968bca522c8aface22216ea89210ee42c2c89b34c50d2309f15a4ac5d92d139164a32d5514b4bb2ca584ba95d18b4d4a298d2a64dc205051562523a9110bb4e442ca709da728f88591f252bf8899531322544e90b14e1768fade28642c910ab19f47cb29051025149b8974acd1)
(k 9 29 0xab1112d4c72762c42ad8d534b5544a19761642596758c28c6b2be11e9b8298b6102c38888ab0964e8430531365785aa9654c9685aa766789da3e06b4eca98b722c584889322260c6558532761dc4b88311619e0fe5588313a3599d0ab47cc3a5616b13260cab27627c408ad19263cc390525a52caf92f16e22cd70cf20247c6388109928c5a8611ae2dc6497e0d62645497f156324a795120225254c22c9915a2c4d704c9aece89708b11c35d8309b62c1646b9014cc5e44196a19e2ad130d70fe4fc968c917e27c5b91318e2d4bb0458832d6a98bb47c1322d431d2d5e44058b1524cca31331462ac968a917e1dc4b86318eb3a160a333c2dc5d89f47c4d88f266264958af12e4bc7785d9565384bcc72164dc9688997e47caf855aa652ca18b39432d69d89d91e226408b11324acd109916a54c5f89b0d650c6488f15e3448704ccaf0fe574d72162fc9c9430534042b8872262dc688b517629d2309d1521225d88091a1765c9350ba2044485da16216b18459ae1064e4bf0a2a1656c579510834a42544e85a9521645148b08353c2d5792b628c1a8af4040d66889191e5d84c90b35c29c29d01172274bf2dc11e27e8099b09e53cbb94b2b65b8adaa62fc7793350c2dc559394bc1d4578b516e254538ab09c8b24c8b90a18ef2a6419022022ce3592127221c578a74ac4e53533cd3)))
(br 136
(k 9 26 0x2b40af47c53286998971a62dc47c990b7184ad94705a9670b72646b0c747c5d89b0b72cc9789c85d8611926d92f28ea199e4042dc579392d654c4189b28e56c9790110125c588c73442dcbf047c7111f2dc4c9b60ecad94717e4045991616a2dc9c90128c2ac5f88b05fad66b82accf2ec2fd7f06b956a681ad6f17e5e46b9a61ae156b1aae16f2b45b89936c244a890a17e978408711a69885698e08727426a6399e262b095309d34c29c6989118e558bf0c71566b82b55116a1c4b915315d2a6be96d6345049903fabe2ec22d9b10652c69899156a686b899266324d489b34a31ca99310fe9b8a217e26e6d858cab614094b90cf324408c72ea51833cab11a12269835d4131c5889d1a280a1616e2fc6b8af26e50c8c8bb272484a4a4618e2ed170bb15e2aca994b29e16a9989d13225c918d10cf22c5187f27629c648c723e2c48f0552a28f8c90cf23c3a9374cc2b4b11ae0b9162999134ac2bd170cf10c11e999321624d85da860b144c5d8af11e31c4d90622e3c93f1172264e8958999763084e96315e68820cbc88511a5445794f12a2044e8d711e45cab16f2c46799b18e52c8b05197f0a68f85b8a32ec47cb10bb13aa185593317c47cc70559162825d8d120c2bcd705895a9b89b36c23d230cf17654d471131134e46b9472fce7)
(br 91
(k 9 32 0x2885888f9571449b91629a58d690b34f49f841b3604a5a8958d72a48ba16059a5251cb189b26e4fd0b2a628c5786311ea58289a223e638549572e652d050a34bc05118b5342ca0a1764a54515f2c41456125620cdb1574f41aca925e2cc3444e9292d22a4368a318e5053522e23d1304ba52324418c72b64f49591f146a1850d2948c16a1524593742cb08af13754442d05246274534611a250c42cbb2ae989ae36c6553d2f219e988959a22624d88face5fc36d3f2be5cca7851a6e23e28c9fa9618c478a69662bc1468598e4bc919434b444c6ad512c223c6392d26255c4e9232de56c8fa3219e5bca8845a7a176b094b2b64d48292313547c9592f48442c8997e11f14150c22d511294f4db09d26c9593104e9b64bc6b9211024c4478652c444d2312f2ac232458c92ec2c444d1f1364b44793125e48cd11292d4e706da261a25588313656c1954325a5bca98c9152514324c7113484b092b17e136678b311e4c46ba721610b15448ba162ac989050c64fc478d11762fc9091927248ca715714635c5d93f11e18c919131a24e4a1a021432728989f0962ec534a19a20b35349694711e2fca1a522729084e52920a46420d2126e2bc2b8872562acaf95340444c94a462169784f93a262538a69ae6985d8d122648c4c95f0a2a26c296f15e5a41d97511e45c4f48f92b484978d71312b65454314d23e2ae8989d26a23c504a29610ec5351716748c535691522dea18a1a424bd050db1761766b94e1062ed2d05d9511561fd1311e4b4a18a92be5bc9896128a48c979214e4fb)
(k 9 29 0x1132ac4a422d1909231c5108b0ec44cb51194c4c282051f4cc5482ecd71de8b8299172cc4cc4a51323c39c6d882a66518a09f60ab544679694d42c4a88ef23e5044088f1f69685052d2a6264948638f2244204b11292e45d5050d73ec2053528e252b08408fb5444d47d95685913136b18d11161ce58c639b620a18e6d889a3e5d86daa618e2ec5aa8e21c4cd1705d99e21c8f059a2e6b86d9174ec2cc90a56226698738b13ec1468293225251d2319224622e90a62252a4894a7a51444c4a5331130c923e2753328ca788b17f23c959472462d413a73917264a28d346496a86262484389411ce224679511350cf26a2bce70cf51c558fb0750cf2b4db04c95e2fc458fb1522ccd30cf3249185197689a720d344c8ba0212e05d0ea4e4264ad1522d450cb126c9a85909b2cc26c9f44ca5858a462662585194e2666b8739561de9d8598a31924d44c84c9ae51c9e94525a48d0b0505131567395e24645cfb0990b139ca185452944c688fb1132a29a9230fb13a9893d17f51442c7da5a4e4909b610b28ca388991e4e444c8c96613657833d132ac28cdb1ae3ecd31292b64fca49192421c4a289d28e54ca588f29e3449d93322e50c579234052f)))))
(br 150
(br 133
(br 99
(k 7 26 0xa1a0e32c27cdb13b22e4985190e11228c458ad0d21143a9295c44a4c30cb1c44d4ac9560c341cb71722526884493d0ea24c5392f32415a1ac4e8b32d6c08c91de5643a83927a4bcab9471224089f92f202a085b9f629a9886195f17cad98b1222d436c458d65684f96e28238828d413bc548619666445f8a69561566b9171413ec27c6b861ca30ee214c315245c558c09f61c50714e13e2dcd10891a297848a6224d1f)
(k 9 30 0x9b04895a6b88b9072ac6188309f48c13e6b96f4ac264570cf2d435cef0c92a458cb911724c1226b9663ec25e569b625e3bc710d718653841d4513e2d44a418683aae54c9189313f58c27cef36c2f877898a8a54c7710745c324498b116c4888f9ae1de514b315615a538838d72fc16ea285baae4fc4f89116a6786b9f625209ba525b9172de9f9312a626c2f861a3e26e6784fc8f89f4a49890616e6b84a9663ec3bc5b1222acf322c15ac393d262554649af3164ac50cab91f0b94ac4a9311926d8330cf0cf3bcaea6e2be32495966252252344d796312913ec38b7202ab8c92764c4c31070db0be4bc438b717233c3b94155c9d93116619e19b3611f33c598952622749594320c15a9497e06192b2e23165a4b72ba9baae20c4dd3b13623e598aba5e13a5f9313cc2c4679630c64bcab08722c5a9411a22e45987710e13c499552be5bc538db1de2b51f2862fc9daa610121c2dd552c63243b8b59e641d4b09d0992d4538c90cf30c5589f0c61c43b8bf1723bc50d634645648097125e25ec58abaa62fc988ab48c12a2e4d994b12659caf9de20e679312464645392f166998958b926e5c49d86328648c999633eca30ab9334a4b59591261dcc391910748cb794522e25e684d728e20e9f8b732c1747985b8711461f6798e607141cab02e8b51cc4286a0ba1cc6b9963121e461a5228a2ac2acf30f34a4156798ac99e2dc599620e66d9470f31064ccaf91f16628c47d291b62ce28d071452442dcab0cf3ec6509535c41c8b996a685b95f0ab33c224ef1b625229c791352fcad0ef1921a4558d11623ec0c28399e5c87d8458d1266838569ae10e35c771232fc5389f13511628c4f8611a229cb493d4a41694516e4e97612b13227d371222ccaf8a70cf4bc4dcd704f9aea389f8e21e651832c992621c4bf12f6244ad750a348c0d6186574871165e53f0992fc4892f0872aa918fb1ae25e558b389ba9a52ccf41cd3))
(br 154
(k 8 27 0x8b48c618fb26e1e464a0e39c4987d99e12941cbf94719e19e5d8b31ae58822c919551a652d0728e3ec4095125ec488386a15a0812b4c329e4cc348791927992b0c20af28e176a88c709e2429992b41c498e21e61865d97f06a1acaa87919218422c71256464ef29a2545c93717e1ae4e8c70c24cc544588611f658db1126388393021e6254558b11762e4598799b14ac3cd4f0b148c2aea89b63ec5506a312548838a6a565b883a5e29c2045d0544f31f62ac5d9864acb39230bb36c678930c313e588d71ce1863cc7da6616e53883a5e568ef47c1e6544a993713a204778a747c47cad1a648c309220a8b621745389f1222e494a3e68848ca5a0e1625792f2ae266d889314e51c679a11a620e488fb264544688c71529c941)
(br 131
(k 9 31 0x56d6950c5184098e33ca894f2ba4f4a58564c34cc27453cb151c698ab0c24bc538408a7ab22dcfb0d69592c4565b14dc51c2b55b2963cd5f147137564951292d43ecac8ad2a42b4b91470c72044f8ac8ad33c27901112194538b716a6b42e8952144cca38b3955564575011016544042ba53c8f2ce554998915bc4ca7a0ea51c68a72174a483cd6b14330ca784ca7a162a489094624228d872ae156998b69a22da9ca520ab4ccd713927a2de5594f3ed230ef167286524ad9550ab57d230af4cc2785ca7e1624089093e08556537101174564cf4ac3bd3b29a0372dc14e16e4789d1594acb68a1a425d8544b72bc324915bc408b783296e244958b52c611e7d88352c36ca58bf0bb39c678832e42dc5a8911729f830c7d96b29e50c5f8d7545570688fb2dc5a89131c09d5445d85d38a6b4d09212f648d8b2b25bd330b114e58ca58a59562bc5f8d713a4cc5c87d98e54a3e089484a59331562a46382a521276254a6899a5222a8a312136a289d10a2b42c56d3222ac4a8909723244c8790bf124a4855879a425149dad20b1484b50b613613c810a5a427785a8b716268845aae2b23246789b0ef2ec588ab1029982e9892964ec658a49f6534c89231561c4689222662dcc709d0fb654a68c91212045689114e31ca90b79e63bc9b8a725255c2eccb2564fc5494b57d17)
(k 9 37 0x3ec1265d89e95e4fc9196e4ecaf93317e4a47396d0ba96e2fc6c55f09b14723caf15617626d2926e0a92bca3ada08a2653d0fb17e1f639aae29a51c750bb15e2643a88527413a11e3895e524a294d0fb1cc2bcab0ca2444085b8a94a5891751552525785ba8e4fc9b96d17ea58246224a489f2c4d72fe5644094b26e296498e72ae4a461a667985ba328b9511b61330af192514a69762b45c9370d14a42bd2b1335d44082ecb755c274b30bb22c275230d152c9da2e2669084a4a7a2e176958a91724ec56937102244a89212461e69e91216e3cccf14e4fc30c176a99e64cc7389f0bb33c5388319224ca58b30af4a42bc8b1332045c93727e48d1f08b36cef02ccad2ecce97128e61cb68e7122514948ab06b56cb98459ae1ce958b326e1572dd4b0bb05d936afa667986ba324ec53a2e1365f839cbb33ca88c31b6b588b8448b69f62643c8a90e24dc8f96b28e578bf1a2544778a99b62dc9d9234bc2664a4ef0db4aca313350c45c5985d8a72da2a4fb1de4bcc705b8588bb2b69f92b276252a585ba6e4bcab8589522ae538948b757c35d190b32562b45d8499e69982e8588f221c5a8ad13e2544286b0ea55ca092b14e2243b9372bc08a9e9f61022bc7d9568b84f4891f6638a31b650ca89964e41626b86b95e32c4cc9b1662d4688c30c9544544bf09b33c1cc47d3f29e51caf8af08b48c2285791e2ac62d372dca2836cb70db644908631661dc2dd5115e4fcc385728a32c5f89b2764ccbb404464a69292ea5ac4093925648cd3))))
(br 144
(br 92
(br 136
(k 8 27 0x47ad6838b5aae2997330e504b38839b62f28f93727631c5f89fa2e57c45ca728e1b6a785ad070b3a5653c1cd3707355c1cd2f0e71761885dab64ec63857ac67d87d8f315a8b8156459e69e88b93e11a2b4a75b40a6798a72dc29c9b8fb25e51c999a617d33c898bf16e2b44f89f91627a27d3728e4bd6113d0f323c408b114e4acb389f302614568fb28e565230a1a0e53c14d4b30e48c9d87da5e2464583a8c69f68f85d83a9165f51707529c39c8392f30e48c4591f17e2c68b8a711448c9e96e25e4ec47d416b41e6438ab12659cd310722ea3aba1134cc31679a3e27e2667391f2fe2fe499f634c2753725e2c229e33d4315e614a897f41c34d47038afe0ea7982d15e0e4559850521b42284a05da0e4591f5bc41ca717e9a8b5)
(k 9 27 0xe62592327653ca087d8ea16e8c83a9414bc8b88f19e4ccbeab2184ae8a9093274468ae96220ead858ad21f65755113345c47d471515149a883a7a3622747d8b144c08f4cdb148cf303a9621e6498895543ec2fcf31a633c9987da0e418aa92b05796e82897a8e57c4acef12614741d4308f09316e8284dd3326c2bd1305b92644d9d09b2d42bd571662acf30cf126544298e70fe4bc4d93333a20e558b314e16e4192e20a514515074fc24c24cef26639c558590fe29c24d4719e8b841c9794716aa198e11f55c9992f15550ca893d13341c419462ae8c90a126214438cf07156c5795108514e26c5a92315e25c20d5b41c24c8f1a60af24d130850a741cdb0750f42bc7f0710d341caf9562b236c48d072c425283838a7e2984e8db24613a5786d91e21c538b69512ac828458feab86d84e90a5193511f464bb0b593d3cc9b85d83999e1767d87f28e1563ec5ba9e5fc3ec94ac659d0708b28c9782bd0729c3cd550a72d450cb393b25257ca79592fa4f49f93710a2cc638ef14e51caa92314636c49a6646561075133204a388d2a22bc828b711610441ca727c25c4589f07726e545330fb31ca39230470ef0ee24ca39e621c16cc71066d8ab17e23e1a4b716d2c24a52f14e2f251c0ed512864cc33c8107541429c40a521165fa0e1e62dc3eccf03d36cae85d93320e898a7126588ae9512d426c62c589761b44f8ab14e33c575071554cc2ecc725e2bd170ef464ad))
(br 88
(br 136
(k 8 27 0xa99790e2c693f25e6a46bafa53cd689f0b1aa635c4fa6a2d4538cb0d708a25c998a705a134ad09b1022e85987990624ca193b25e29c24d352be4680767995f1fc9198728e27c5699d25e478a9b020be8e6a88492d632c4f94f1350b754c9f93b28e2b44f93a29c3298d5a423c9192f2664d4a9897afa0a55d16f28e47c4398b0e233c998a9867916a792305327c4d5c11531cc26c291663a81d49d0944cd85044c714d45383903b1261544d0d71f64bc53839176b697909212e5446503d0b42d49b07113657838abe0a63a9560b68e2b493d1ae2044f9b13029b895895865a6e3889f2c651c9793b2662dabc93f56404da7a234712d227d6d1ae614a38b70d75749793b2864fd17)
(k 9 29 0x5c45bd1727646450d5925e4141ae55a6a27a41d0109d9761162054311e25c808d725ea286ad6f47c2ae35d5d2026a53306da024f4658d726a47c99a6e15d2adbd1070f32963bc7d8cb2fa614a793d4acaf8b714341441d3511935c23eb69194bd510891025c41a826c949e63bc0a4b728620c479c12e29f82353f4041fc4314316a30cb893b1f647d790bb2c611a9fa2622651880a66112564af2d22e29885e56d2aaa88a2a321e6404b89b138223c44979262614225512323a87386ba2e20a7d9510cb44c5148307525e6d82e88d40439c574d71f647c778c311f22c6d86d96e116418565532bc4fc9d8af544f31c59d14b0ea0ba5d8a32d230e58d352ba4f42253d14e55c2e8751244f96328e034d48212e25a4225351565784093d07428a2e8ca2f64e8449294141753108b95e414be95d2a6274298a304930c6d8b51168088088d2f232c2a84e8a2117274650490e4a28a916a22c35232015ed5a7ab693b52c5b54516e2966584f0af28e30c8987d8c31355a5072b24eca28a5a9e4c42ed4311735c3cd5d1175ad6f16d276b18679174bc08393a41aa62a65189e91e4c43cd5d09d53c20247a2e1f6978ab0ab32c6ac3cc9d19658d451aeab82ec48d17274651c40e20baaba266bc4d51f08f13cae94b0ca4a49790526229c5aaa2c48828f30cf25e7d8afada574418db1962dc3bc4e8cf09e32cc31130a9aae5b92309e3ec558cb22c4bc51ca99162ac3ec970974a450ca30b49874a456d351566185b4449162889a8c312f5553341c26e6c4979c128e4fc2293335a414c2a0e604b88aaad20e289a560cf1145ba6211641c99a0227e47c174fb29c4bd1916f0cf54c9493714e2aa9993f45cad))
(br 84
(k 8 23 0x1662dc698cb28e23c4084585688929c23d471022ac1aa0e2667985bac220e4cc41ca72742245696a1267d8b695532a114bc8ab08b5844cc932ba3ed130a708396e4e89314632d3d0a7040a525693345c29c468fb26635c6108b8738613cc899074cc438e222e39c224ef16e8c8798fb3ccaf14658c22cef0fb31c5f87d9ce4ec6b84593e1e658cab1b1184224b50a318e9989995520a8b87996620a2752b0cfa724686d84e96e2ba798b508a6343082d56d4a4bc894a7a0e2116b19468991947c22c9f820e9c916674690f31a64fd3308b21c5783884596e4e89f1460d2574ad08b96e4a89987212636889117116266b089c9262248d0b711224c5691f17e45c6b8c7266a781c4b708d36c610aa9b632c9591f13625c598af18e4cc9d88b93e24ca70452d501)
(br 64
(k 9 28 0x21824c5184f9de35c5f8ab1ce458299054cc14d2f09215a28d0715305a4d45f89b16e61889ac2948310aa34d074d55707234c91905256504b3945079986998e71ae4c45989a96e2621c5170a30a34d5890bf20e9793a22e4144588a12610a4e85ba2e0854a42498626aa38c220e4a8ae9070cb39c598d311a23d1113305b93f1de6193311626c639311062cc41cd72741865f9331962cc6384f1073bc4188f2aa5181c4b725244a7a1262249b87511626c478c32262cc8b95527e11e568c73ec1fc44c1fcf32b4598930932ac444fb04791283822cf3226948970a320e6389f8b745c2dc16e518bf3cca391727e4cc22c9f10631c8d1630b336c5bc499e650c2fc971111ce998569de4bc6b89a8519333cc6b94725283821c731843cc24cad45c2a2569591462dc4a9112142dc83a56166166458429f645c1c92b17e1850517913e25c989912b26549e91320a2dd3f2751f12917924cc482e856926084c4aa218498831112154699612225a831c8f8933ec2748328e35c958ab16627c574498ab23e31c24c958832c65ecaf94318e15a4d8d73ec9e86112b23e59a6618e458798d725c6987985ba264688f92f15a35ca30504ad26a4c4ac93d4cc4b8d3312584459de39c5f831d3f05d28c418d328e08e28c4293128e4f88928a2cc779861e64444293f28a3ec9888925655c9791f1165a8598fb45c1865684d89596a2565684197e2acbf8d728c4acb712b2667d84fa9e13a2dc449290a31748b13345c22c8d0b70c32b4c741ccf)
(k 9 26 0x468468aa93d20a9c88294e9b851976266948828aaa0e15e7d894a2e22c2dc808bb116544539291cc619192bace828c1f65795114e46aa657445b120d2428949332721c4428d711629c7d8c332c0c21a67d951252574a788b2ec1f65d92e4041ae5d8db2aa25c9487329c2ecc35142141174fca896ea288bb3a28ac48ceb2a1e64e53709328c0a8872d415e2dc808b50e29c91922e0cf14e1fcbc89f2353f0bb17427a674738cf252514498630b229c8d184175510422146188b23c1f633c8d1de4ec4992f10e22e738a708391a6d8c311727c458898932146b901232638aa8db0c30e2634c28ea19e9a87f08f2dc27e948a228c1449a95e12911eb6847aaa4d49313e2f245ca08ba2a6ae82dd531864589a845c7d92e56cb714622e41c9f0ef20e6788b95e21c5051910740419e4f8a26384790116e2866d88c92644c44d7d0930ec24cfb0211744faa25684b84f8971de5d8af13615c36c8d05135c3ecd30ad28e45c5798e176248618fb21c3cc2ed072260c2bf85683189627d6b08322c7d9350fb21c8b91933c11e3489f15a35c73850c6933c2b84910e465570828e22da5691922e22c4788513ec486d86d91a9783488d0fe4644d8d329c39c2ae3886302a0ac1a428abe1851331c569292b25143082b38a2143289b2fe22c53a2e14314415a2889736c43a0a10536c0a91915ace8458829e62b83ec71256634468ae9a6604bc92929e1a6618429362564f5510a8afa5759d26a10a33c1e93f26e544ce9050ca45c4694f2b214d8308d29d0710113541c8291708391625c850692b489846a96282638a70c324636d5704b0ee4f84b88b15c2b4af0f334d6b0db4bc27a7d88b22e20a45c8525e0a2698a762426c618ad0b234c478970ca1dc308a70511a63f885124b70798af1c4ac90114e0e2ce9460fe1f630c4787f18e2bc3b812d4527c8502a0b49a88d0e49d)))))
(k 8 28 0x11e2e4298952b62cc7799e22425c930f34c4a994508e53c5bd1915628e2d4599551e63ec9c84ba229789794e2262bca994d1662ecbb8a741444c9c8932ee4fd2909728c16a888b39561ac2e4fb15e564539311e6464aa8a94dc6b82eccf12f3ec8983cccf4dcc28b311353c5189315251d0b0f310b4bca393f1122d4478fb1022ec8291332c32c5d9192aa4e44d88f20a26408e828a73bc6d8c348c29e55a020724449a85d1563bc4c8b92ee1362ed230991fc2bc919e60ea4485552329c4048888d1568588990b20442c558f3252978579ae12b222b39391514a4b092f113172a18a189916a28c7988123c50d5914e0b917656d112a6584fb33d07))))))),
(br 128
(k 8 25 0x5346b9130998c11cc61861a3626e458aaac2919470a9186558bd8fa1364c49790a23629a55856ae2604c494725a545191195f467848c93a5a46d0705595aa0826cdb5142b446cdb38c4544d98e1c62bc1f4cf28a4dc398c12ba22d430c11534641653128251444d7b0ad18eaf8979414dc3052709b0c238c9d88b16218e678f71422a4a280dcad454ab8db17635d430c12ac468988ad46c2a4a4a0e8b89b97e988c72465f499846d8349c8b85f8c75142ac7711f0ee4ec939952b64dcaf93f4b4ac817eb8a5ab0897a1e28a958b0ada2a22a2b8a8218e4cca08a31062343e88b23230c9f04f89331c51a8611738c5587318e3f88d9ae0ea2824faae0ad4bc4bd4133d0b11715621c9682fd172822ac61a2a15a46d3f11b47cbe9610ab48c959471170a935d370afa365849f95e50c46c2ac9ba2e51cab92b42c50457a4e1564dc3ea0e33cf3)
(br 140
(k 8 26 0x20a22d0b26e4fc8797716633c8f89992b0924dc679ee2bc5d94710e26a6d8a087610e7192706ba829d827d0b12221cc70faa18619561569182bc991612b4185230324cc1c94122a22428c310691244140c491172a888a8991122c8569522669a811473156224a287d0452e4549629285444502597e36c51cd742cab85390b2ac494c70db2c42c4af0c716248c87082a3e618215611a51b04f13155cb68b114e28a0da574613262ec4a8b915606424a822a44898145c42c48d3711b0ab55c9f9432564dcf70f7534534bb12347c9394716627e9d90f1232167588d885aae77827cab30c5f4a98892d650c9ba2e17e2ac5390f1de7180ab1d55d6d45357928651c9888915d2ae8d91717938ca49414d4c1)
(br 152
(k 9 31 0x1e42696915e5344f88d22e1223a95120a21633c3f88b2822fc578718b8a2a4acab8af12533c7b94129a104454a10da1e442c8b1811251e4b127c42c8b92a0af26c458e31d442c4947f30c50c8b8a1b022a49309b1050fc8b90b0da5584194e2ca31ca894d2764d45f85150b63445d570bf48c31caf1628d81b4a710213e4ed250f21b63a84092533c24c4d9862a2a6822a2e12627cb10db3922bc490a9284a0a5e568918c71344295329a5ac1c8bb10b5044888d24618c6ba4a1d44984949150c9587189397e35c8b11f2467d8568c730c4149a9611c64dca70bf4542fca18d72a29d830c6ba4a48cba8b114e4555712726a55ca682052723e8293b24629ccf21e0b166c9589b246564a190f061aa285885b6246c4149322a16129c929222a52f28c4cc598ab22e2fc2acbb12738c978299ee5e44148ba3e1528a87191526ea185f52746c5f4a18bb0ea5e4b29054ec5f43ad6925e5953509f2861d4a092f17646cef08113645cc31372d64955105192f29c8d89b92722e4fc9793312a26c4f97e1865d81f8e62a646cef12f51c1f45387322e7b82c4810eaa182cd1b21e4cc49899ac227cba9372d26ba1660824cad0a29622b42c5370be48c9793646c8f8b094123648c418752cc584a11b611535ca31171f446caf0c096b0ee28c4a8a92fcab1610fe51c9b8ab1624584fc598af2fc4d86b1564aca388b2a22c4468a130c2fc42cab26e14c6194324e2c4bb0c324647c2c49188d15c29e859662fc15cbb14724c578733bc3bc4087322a8784084a95a284a98bb08b28c5794733cf3)
(br 160
(k 9 30 0xa31de2bc4f9791145e45d2264fc614e310b6549792337a134a696535a22431cb2aea684e080bf6b50b11a6248baea4fc898bcb8256c4890228a3cc5f8871de30442cab26e38c57aa20995a4544f308d5144f8812f2304d68d711231d1f1a15242e42e4a328c798b31f651ca59632ac42c990af12449d3311f1ae958859c63dc4dc559821cc54c81079a3eae8ae91f31297879a4631c1f495afa2c647c27e8f95a3dd450a31b6495131131695e56110b0b91828f8c71b6a1850c798af2b47b8e49822d25c8492fa8ba6a03995a5f8c31462cc5d8ab2561e6578e316258ca88a8b1231c30e7995326e55cbe8e336c898f729245d8103168fa1633ae193f4bca98c12e25d4a288594530a3bc268b92a638c318bb27e92877a761829595b29e24a91892a9a18e898c5a9209915a8f927246304a4a6a23e524598679628b85f8b315e2242fd0b08597e558bb3cc1c633d7926624e918f75852d0929711764fc50c9f45c638af1ee27e678a18a624ab595125a0732b4db0af47c08a859461632649f9510c219e554a323e3dc638af0f73052f02189795e5ac67895264ab8552a23dc50d1f35223ec28da0af0da1844889911a2ec9f97130262496a2ea48b19752862bc1dd4f11f4b49d8a8a7e17ea2899aae28a9785c96651c4fcd72fa7986792f13755c798af48d15)
(k 9 26 0x5456133d332e22ec549591a12c4a1a4a62c639370cf5144fd5b0a89768d89a9c62367b9470af18ec088389aa3633cb69453429d879a561624d44997126e26aa282c5452ea634cf2366845d87790a51d230c6aa65e4128751265a4958f72fa43c9b8e32a246cc10e326a3dcd087528e4cc798c145c2467b92713e50c878c31464945e4b0ab62469989199e28a1c8919122c283893a2e176156539373044d4609c61662bcaf9352f256c918d723622e3587d1593cc0b4a91ee50c8396228e236939255452d15f27e0b157d570eb26418e2355f46c4fc7f12526ebd88da8e236b28af9372f66d9810c741c48ccf0b15b424a60a8613210228a6bae251c838a299e1625c8af0bf304559e62a6a8a2a0589c635d25053aa2a98c72fa5845449129a46c9b8a88855141e6a28baa669185888514eae835d2521e518d089f186624719472c21744d5512f243d810a30b326c798fb10a5549187d28624c5492b1ee266a290f28e9781e4b12ea1743a95d28e2a4c0a2e1351844497926505))))),
(br 136
(k 8 31 0x5e41f5430eb1464e91b27ea19172de24c1248f14e22e56840abe196a394f09d27c14c7d0b323411a6593f1e61f44f8a315a3b8af5245248b07549c282458e211e688a10710fe45c8790723623e524e71d615a5d98d0815f450c312ba29c59850c6911a47841c56af293826ce3176518a094953cb916f23e5b8156d481e95a22e3894f1a4ab9a13020c43085cada2da4087596e2f2ae88d07234450a6a54426c4ccad0e728c6b88f16e32c22d3507529c0755257d36a6a47d13530c10239c4e8af524b48c31240fea4b820a35b47994204f8ea799a21e6292458a71a26c4568b72e43ac9a90753c1243493f13ace83cd69102c085ed431a2c6a5204e87f2364a46915e22d4924e2dc5248d0691dc0c85987247c388949a222e38c469d91663045789f072b48a12a2c488b8a48a4ab64d8b68c22345247f0fb166998579a21f44a4ad8d2292af96f1d151c525a124e2dc5087131a60523)
(br 146
(k 8 25 0x46cae8af99519e22ec2902102c08a4a322a6b48c1b122d649c958bb5042b4ae99d32a0e3615415bc465c50a08e31de204548a72c60856b29e43d1f195342182a093e276624bc89f6342867193727e464a7ae227657ca4a620569c6158cb2360892b43091b11a1f45197616947d5f0ad23e87877ade1725785d8cf464609070cf1ce2bc5386093e32d3302293e54a6a1694d460d6b2822bec289aaba08133c39065624c68194892ed510871023cc658a7136284479372a2684d7040a861c6b188b31a1764bd7914325c8799531a4acaeb161fcaf8561962b8658490ab12caf26e0f323ca4aa62be8d8bc88c9969a88d8ad1a26153315f1352e5810ef41c15a8c8e22f2608a48cb0e3574a90469c629ca595329e39c6793b26635c608ad176988d491b15a2ec228290c20e46b931142234608448fa204689491561c55151c27c5d8a89e61e677846d472a4568779ae26e678b4a0e19e51c8d8e72e4b7)
(k 9 30 0x3a839c2dcf3224559a22cc3bc8d04b40c4d4a129e26a7d8689522742ba5ba2e26a3488b87999e404404d12529186b854879a5645c8090f1ae33c2a88ca7e5458b16e141152ce8549e6464a892326a578548af26a5546b95146c0e323e479411e6c58cf1a45043a83d2462048d9b10d22482ac50caf3cc958409174bc2bd1b07a56c4d50f2e423e9594315232c808f357c2da112a0855a8a1d51f24632cb38878af2b6545430d14d43cd3129e2a26b81f4a91a28086ba32c4858c939e648c8c94326233aaa9570cb51c2e53f0504f32466346597d6a52f1b146c4bd0126a545331512d2714aa93541c7113e1f6818fb0d22249384f0ee21ccf1562ec75810ccf13a21cf306147c33c7d8934fc4a4b710345c8d90f12e1462eca78a110e2245b89713a7787d96627e4f89b8679271661dc811334d4558eb0973ec5252312621c1024491f292464949ae1725b88194932c8d8a627e10c5b96b0e21664e90304b3cc6585ba366182eca49de1c48c8fb1d613a618b315632c8d8b722c18c3b828a063bc3f94e13a38c5d8cb1ae14e778798c22dc8785d8cb16e8b8779861028d85b9893ec04b524ef14e2dc8c916ab822d6d1725e4a798309713c0cf2046111225c3fa66051224249f61a446c4584ba6a2844ea2e0e21a40d061a6a51c918811ae25267aae1162dc9f05129d072b413445822c6920612d690a71ce2bc3587f0ee40c9b9120c41a8ae88a08a0d41c9194d40ee818aa144274448ca2dc123194890d226a24c798b75a49f03ed171dc491191355a45b8998ca29c9b9de2666a4b30654c440823654d511e630c578bb3ec998ef13a43c228a728e2664f8b30a289a4ec2285122c5585594f2da554a98a72ae5448c86509323c5b844a8eb4834a024c5790eb0e713e658b30452dc5784f94e4d4879520c611e818c30472364644e9161125b84493e232778190894dc22cab1661d6409311d4c1))),
(br 96
(br 156
(br 118
(br 129
(k 9 31 0x47c9792511f2bc5695d4d45988327622c9689903aa3e3897209790e9a9c6186478ab88735450d3714310e24c9692b25e47c9b91d31c20e51c1c4c70fa21d3509f50c41cbb26e11f4d4af11d1466588796a2cc4cabe08714657c47a0e47cab12f11e4741aa8f96712f38cc717254c9b86395608c51c8b11d4fc31d572762cc4ed2b1e62ec53925167276495070a713e5180b52f4142bc23d2f20a2f43e9470874dc10e978a72a67189d9728795210610e27c618a347d2304f84f9e63250713259c478a710e38c47cc720a1529b9310a348454c2a5571462b4338a708e43d230ab14e23c4393b1c61f4649371541c64c88f4bc27645887544bf10f26e4845048712355c4f887a8e4ac585072624746a8e312b20e51c5585f31c48d2526c41c4dc5489191e0cc9a85f0f22d4bf27a534828990d24f9051122449689b2ce4dc288990c64f42292513541cb90ab29c258414b92462b88397a23e798558a71e627c4789929a438839964bca393b023c6590727cb3abe29c4893b0cb4bc57c9b28e4dcc70c70c72acaf87994e4fc8394d28e4ec28d2f07d3244c855a3a15691aa614123a5591f38c28c639aa0c62fc448830ce3245e93b25e4dc8f85714e3cc438e343d27)
(br 131
(k 9 24 0x9f1e65bcd695f29251c5498327647c9a8a889b2be5249b8e60e6b0832a5e0fb2662fc20c498912a62c85da563cc4d94323e1349f04f8da548b52e42ce2a4498a71062241b94b2761f48fa6a558558549354ad1b09b24a14e828739960ca9f8329760ca5783e95624ea091f2ce8d98b282584109431e660ca595316e1a4a2a6a0674d4c306310524aa296127e5549f1374bcbd12728247c4d98327646c55a5a13312b159574ba9532e4b395523e5247993e1f4438ab17a888584a90369529a8fb26e47d1d11109f49c928a323e22c5590526646c9d91e23a2662be938a34d49d89aac250ca8855a4a2929b93f1350bf4743587354c54493a5626a27d0f0654bc18c47c751562647d9431262a42293709a1b4b91252764785847124e24e4c9374b42fc4f8af11f2ac5386b09323c2a8870ba2142687d2a65d4aa855a3a2f51101eace8d9a20b716c52c5ba3a46c9384bc4f86311d5f0b714c16d7303f93e0f83993b3ec54d3706b27aa184fa662664dc6893525a4448d91f2be4ec8e9562764184749f27a24c538b51372dc5598615b54cc18c914e4dca59770fa5cc9a87f0ae4b48f89aa5e50c4193b2fcc7)
(br 128
(k 9 34 0x31d2f1ce1534844854f2b650c2b68295531c31d491674ac14e919a213e9a863865a66978488ab14e28c9e9552ca4d4979232f423c828e72642ca47a7693891873a2228ca889b15618e978e627a2fc4acc738c15349d0526aa282a49ea4e4143988898e2ac9a9552dc63a862fca79492964f4b696529a5644c86b1494442ad332ce4c45a47193129a594b6899266414bd04f8b72da59453923132938ab26624e5f85a1569d93504f4c7246939054fc5e54518624697a8e146b084f8bf3cc30c51ce716e4bc488991a231ca6a6e18e16e978bf2cc39c4dd2f20a27c5b8c72bc9685b85b8fe54c569231a62ac418cb28e1e416e548bd25e9f89795e23c4f521186344598af843aca20a5593d29e16e9f8549261e4414c317f3264449e92d24e9798e28d1b0ab1461669094b3161e49786b2ae19c214909352fc4d4c305592759ca72861162a459893156484d309092f2aa48c345675bc598a725a5148f08f2bc29c90a364fc5fc8d8654ac0fea583fa8e34c29cbf11650c388bfa4212151d270d34d44452f31c5645a54d25e9ba3e1ce27c568bb09f2dc18cbd05e9212dd370b72a454d7b1455245989195e1324dcbf0830b729c568bb17e39c4fa7e23e4984c86893e10e548c329a4b49785f9665149b91f1454848f0a19329a84bcbd2f61a4a988b13d48c2bcc311e49c524bf0af5349692b38d0f)
(br 135
(k 9 33 0x29ca78932a4a88710c650c9b8fb25634d1b1760a311f10a9094e1542e8670c6126959aa0a73548308296e4d9490448af2dc6516a2445689d92f20a4444892d23c242214b71aa3a839c932e42a44ac9790e2e45a89b1767185489f91e2b4448913242bc5249b16e28c738d50ea2242e8b50ca2e4479320a926e9f854a6a5249d8550ba194568f316a1d45c97e15e6184bd3510525a1115652b0fb126978bf10626cb906d23c4ac9a9525c459d4908f24e438a293f18c0831b53525e41423d4516a26c7d91d2225c56f1351064aca3059c5f88f194b891f1f62a456a8a908554319472a650c5f06320c49c8f1f64bcd527c15a4f94926a39c5791b26e2dc4d8e30fa2a54d0e32aa1129282a9212f651c6a4291f426c53044ace4953d0e353c38cad167167195490b52921a84387d2aa9b8738c347c26c4f871a9230d4311b1123885d8e30179128d90613538c9b9450ca2c97a15e0ce4f8579262ce4793b1e61a6214d502a8ea264b90bb50c26c9f95317223ca1aae1261e64389791e18ca907f13f24253cad95e14e549531a650c4da3609b0b29e99d31a27aa799920a2bea6847a4a1aa9a84f8ca26aaa8479322a6a2896a562f65e8b92dc1526a85b91e1aaa19350912e454d2d39cb309a9322e42ec751222a44d87d05c93e4948f0ba0c621c42a5a47410a4f8439221664c8890a728e2242689f2a42e5510a71e6939aa0a20ae514990e22e5610979328d88d8a72f429c8ea6e0ea50c1e83f879214388699464d43e9612362cc224bd2a20da144b930cd1)
(k 9 29 0x5489095124e2a4e70e731c2dcb323e1325389fa8e4ac46c959272f6174568911721e48f85b91625e579712920b32e48f93e24e46d470b715327ce70b31ce47c8f11f2ac172938f323e4ec3e8ab26638cbf08da4e2ec598da32c5d8b308a1345185d0ca4747f2763cc69834c991cc10aaf97523a28cb885d1542e49307521c34cc305fa3e5588d9361325547d12f2f4d1024c4f87934e5b4854bca394915e47c47c50ce73449388b0875c49d8ab12229c244a33540fe438ab1a62f49580f2af8fe4988b08f27c57ca70d3292244b50ab3ec4aca58ab0fe21c2bd2f17aac84f97215515f4ad2f26c21c21c9f49c10e698939565f8978b30522e45596e638498f30931562fc5b87d14e3f96d08f74c9385b93d22c2a8478725ac2b5431a21e4085165b50ca2fe3c8f319f6643699d0d26342cc47aea1751fcd515e2dc9f03493e698a312f24e2dc798ab27a4d831c7f23628c458792b625e4d8b6a8634c9387d1a28e89397a90a224d40ea5388713228c489411361129795315a1521ccbf12630c0b7112329555149f11b4444bcaf0fb0752fc4d9370b74acb90bf2621647d9561222dc4992f1864cc57911099a9e5591b23c2fc7d9312222ac56891266494578a72cc4844f92b08b29c888cb0cb51426aa99661564acad0ab2fc444ae9351665c84f8b31164f4aa9310ab4945c9112ce5443389915a2448f39c2b42b44d92f4aca78632aa15c26ca911e2fc3a8a726e4ec8d86990e1364984395e111136499662362ccc90b3136558699210d357ca98b327623c4885499246cfb13526e1d34fcd330c1d41d4ad2e42564984d0ce2f4a39250ca2bc5589f26e2e47d9270e226cb731d05)))))
(br 113
(br 106
(k 8 27 0x8b22d5d2dc5789328e4bcb494b266122a0a224b4565252ca0532245448b4d42ac5789b2ae24c9592f17a23c990ef34e1329789530624c598a923e4cd190b71de2f45098617a49ca70aea3e5dc4c95316e5a49092f2564b49294f14e46ca0ae215e47c4c8a74742649a91d53418c494b729e9f88fa6e12b4448f9f614e1de5c4449860fcac8751460a890e9a93727a44ca292d54c9189a8c32644d54d0d347448c30d3523a1863387726e56da324e1352bd25123186224698b324e23c6315111e978a3a9e3ed0f05052b0ab47c918b3a362f27d853a8e474a492717a4d49084d26688a7607d4bc156264ef4d4479331763ed03)
(k 9 33 0xbf8995aca693d1de618a396a286df88ea4a55c9b8a6af212607f2f4c329c21c7729e87857a0223a5b9270ef3244785197e11d2f54112f1922644794f23e2fc9894914e5584d45da1e5247795223e3bc90a5612313628d1315e29c908a92028c850d1d1527d93b0a70a10c60cb25447d6b21c1de4a90a1de4c8579261de47831a360ba918778fe12a8c9861d40ea9196e1861328f89eaa646c898a98ea1863f84191e4844996557424c3a8915042f53310f3ec3ec8fa9e16e53cb28831464848e93321e15c47a4e2aa2646903bc951426184d0ea55c3488f12653c7d9191a626c5192714e458d68ae846cef264a78c30fe5b877a1e5242dd351262ec9e9331f622c658a332412a5b97e09b2b64c4b729e4cc30c7d0a5a56579411834642dd550ef2b430c8f24e11e5f8cb0b734c4d45ea1e10f2f4a32421327da5e10621c4987713623ca49211161164283a98d26430cad12129c2bd330ef2fc7d9560992265aca08ad0f228c4d8913bc269728886186188782192f3bc4d92b21cab95d2661863b88785b23ca7819a7634c5f83bc872ac34c558bf11643d270c329c5ca223ec2fc9d94b27a46c8096f2560fb1148091923a4d4a69452aa4f4b092d4bc474c324a5ac9f96e598439a109311f0bd5ac979190c6404c323649c6993313629c5fa2226647c891f611b30c7d92527e5645f88925e2f53b31c26a1123893d16a4656b136494d1933276266978a727e3ed03))
(br 128
(br 130
(k 9 27 0x2f41d4b7574448cb17e5842dc5715e24c5192f12f53c4ad531ce4cc9a89f0a929e17e4fa8a17e2363594515e43c9a92b2665989aaf20932cc8f26424cc70d313227c5e8264e718e21c3f8b72ccab063a222f45b828a420e6798888a994f49d1908905a3494d14f5645353715324c98839d4f27e2bc2dd6f26e958a78e743c2f45998326e35c4793f21e2bca68b72563cd1b0a398e46c5492b2b22bc9890f59449d230bf1ce2dc2f8d71522f41d50f0b71ce17a4c91218e57ad6458558959e62dc6b9230f354cab86ba8e26a3c8998e62be2fd6b15323c714ac92b4dc256b39610f25549891911e5e455aca23621c5995305341c989cf26a484da91912653d3f0b743c12b3cd532f25aca88b728e4fc4796f0f34dc4850721e738a991909f1a4c729c2aa5b849a0e5749a87312127c558b598e236658909432a62ac8f1454c421e8d96621e2a64caf211e43ce711b11b41c9190f2b42dc8d95111e48c878ab284c3)
(k 9 28 0x47c29c28c8f89aa2614ea388f90e48c5f91929a558d73cc4642f447d593cd37055a0e2588392620e17a909272ca5348c90f25e5b8a9a7631d374ad5329a2fc9f895a5e26a4bd6f05e8992ba89b320c744d3330657c5a49b9e62b29d9311132625dcc193b2665e4b68a93121d4a6a461534d52d0bd14e30c4f89326a8f89ba0e28e48c9892b2d62a45baca1352f52721e137265190d10b78ea5cc9683e92154c5da6a534538cc88f97a31c509310a15647f0894dc54c9309797a5b8c49521272ce5e9535942cd1914d264ab39c48c49d130ab4bc96854a42464878c75845fc4bcaa8e716e4dcf308c9e689889a4e52487a8a13d29a48c639210f34bcbd46c5649191e2464bc39c14e4c84cabe48cd10d130c988a12ac4d81f459142264538d72f453c5da560bd1574ac731862fcbc96e0bd073345530d2168a1851a4e4782dc97aa62f479a7e12f1732d22d4b58bb2ea55527266a98c312f4ac5e8a727e43c578d723e5986b81dcb71a249c8f17a4a82dc54d191862d49a955144508290511e413128e47c619162b49a8bf2aaae8911a42e830cab4cc1262d4e757cb587383f916a781264896a0b4568b711612a6197a22649cd10bd29cc706195f59c2f50f053a1ea985ba4627a5585e8c32a643c918ab60c3c92b15f0b730d2f0bd5544bc619a214725e57cc75942dd1312b166348bf05faa617a6b8692ca30cf346d11))
(br 93
(br 106
(k 8 28 0x20a8894925650c3c8a327a21c92a4e14e8f94f26e18c498929531265e4a78852465b8908fa24a81851a6a1264ccbca2613e35c9195e2061264ccd716627d410a73cc29c2451124a738494e72461ce8891316e7d88c9052763cc81844a6a6184f84b491a3e1f49e9532868990310623c9b8fb0c626ca89a20fa2cc29c952264149e844a4a20a3cc7912540c1fc485192064949e92b2862dc3183f8ae20cc30c30fa2264f90351c21c478950f214e3f8830d232431952091a3e4ec5994727c13e3f88729c4191105e1f449c8f0c66886193514f2dc4f8a924c4fc5b9033ed0f)
(k 9 31 0x14722640c8c931474ab12724a29c2f94f1ae2fc7797129a4648185251d3253704d49091d41cab12626e44cb71071cc4dd230ab4645789b9867982f444d373cc650f32e2574a68af31e2fc54956206649210afa3a9a87312651ca18ef62cb787992544c4751911348d1f1130ab41cfb0839e6a2883a76125057475071652f25453524e48ca68b32a6324e702a4b711d51c5192d106214b089114f1744f84b15c918e72a23244993b26a8785491e13e2f4538d11e639c61851b065642ad210d11992f43c8c91ce3a855aca1594cc9393f17a34424e559de1863bc8f54c2f45992b0c33bc4ccab08f34473a7a88873839c889830520dc498a327c778a91a29a90305f9210f23a8933cc1368888a0ea89873a9a1ce7d8852e42ac40c518f31ce1568c8838e632c24e40c9f20e3bc9ba660d24794e13e24a2ac0e88f0b23bc7510a18c9e9723242ac2dca90fe26c8189572c1cc9193311e5683bcab0ab27c5989525626c3284a92b13e514b704aaa2478429722a22983bc3c89f16692992228478535044984852b17249456d0712623c4955115e5947991d27a1de888a892b43c9188395639cc30b714539c30d2128e54c599031ae7d85089192a112284a708a0b22b85389f2663c853952030ca11b4ab09a1943c8a3152928254451cca088390f15e56893079a6e4889b89515a24ccb2f505))
(br 143
(br 83
(k 8 19 0x9a9331729a8ab14746c5193d2624dcf311b24231d3b13f4742a50314721e4dc8da4e0ab9729a94548c4743f91b0e623c639271a64ec55ace0fe7d8ef10f236514a8a3210e1543f91924e3bc4f92113546ca389a9231a223c595192541f4f30e71663ed9b0fb4f4558c72666a84390a23c288ab34c2ac2b5673bc2ac6aaa215a9a8254510d628c5f84d0ea8c8b50a32441444a8f2266798b38ab2641a67989f1563543f8ef1325c84f8f33362fca386a956938498ef15a26431c792f41fc2a90714623c8d83f9a211e459ce1662f4738d51f511)
(k 9 26 0xa39251c4578ef25e51c3998659c495370ab9233bca88f326e8989194727621d0f23626a3250724228e22ca093b28a2e48387323640d430819074d51d0d52a41c49a98e1527d8b38c723a41c4593b1f643d270b59462bcb397523a31c5493b2424bd191231f63ccd309190f3548d8fb20e4ec48d190d64844391e18e2643549f35c0e2458d516a0e444c9f1423eca18a92564fc3388f1922261f63445a8e22a4af8c331c918d723243c4c9ce11926a6b93b166152a38732ce2e463854a5e27c1dca398618e3886bade1e6838688b339c31cd30d523c39d1b0d52e21a69d8c926a2645786190e1d42b9470d51545e8f315618e73869a0e186354878a34f431cb91ae8889a8c351423a354ab0a131c2bd2311e43c4f8908952f62f48793f13e799111662d44ca261a62cc5788f103544fb24c3468e91b2462fc48d251e64846b8e70e623ca08c715628e0ab51c439aa16651cf30bf4842a249cae8a30725588d8a328a50d350c721c4788e97e264919ce2a22b4508951521a48789f2465145c8d5133484478b324d130738c71a253d352be34c478bf10e26e798ef25632490a5e0d10774d4f30160dc3c95502456f4d4a891d1ae50ce72564fc64890a3623c5c8c741c43c3551d246989190f310f39c779230e610c3b88f1564bca087da3a67c6398607d2f4698792661a46b8bf14727c3cc559320ab1426888b39c08a5e8d7132a7815cf31de51c9191d1ce27ca09922ca27cc308b15d244ba89327a4bc3c84990a0b4af8a112a1429984a9a21865e94f31c39c39cab2de0b445895246544fb11b18617a558ca1861ce5597214234c4a85309530c918a31332f44ccd721e12a4ccaf84d27c0fa9788321e35ca3a9e2f224d4115f2e412a639f61f6489aa08b1aa7387395630c9f9511de48c8f4447f))
(k 9 28 0x1728392f1aa9a8c30e232c3549b1113ec31d5f0639072269791e0ce41d5108d98e5449d95f29e3ec6a9a6206798819ae4c441c41d534ac1ae97a4616531c48d2f1e65dc7da3a16a30d1911b23a30c1fcd120e27c4749aa26236a89230b90fa4d4a88b515a23c6583f98e8881f5352cc1aa598c713e8c9ce13f41c4750f24a49c23a8d8b897a3cc5f9371563bcc49592ba9184a8750ba0ba6a84d8b70ea348499221e46585b8792f43bcab0b339d110ab29e4fc618e75ac2aca9a0623c81a4627e399110b74dc2cd1b26249c8e8618d21125583498e0720fe5b9aa0b32dca119639c30c779270741a453cb59125e85e92712a3c8428fb08540c599532d617c638a10f23540ea4a08914234cc30ab49c738620ef22255923126488284752463bc214932e40964985ba3a54a0a24e4948196b2464ecaf89285d15a39c548aaa6a24439c9905d49c1cc9f09a9ce5949e85d09ca289aa322e4478778671e62fd2341413541d0524635c938c72d60894144c97a17a7996112c57c8c92313635c930e720631d1d09320e53c7792317e8d81fc8d9ce7d870505342564a8925166344a494f2424ac8e8b5a4e46c6b84750524c9a9aa1a220e49c5f8fe32c5989397a2bc4a88f18e1e648c478c74648d8939192426a873a7a13e3ec9b08f1533cc739ae136464931051e66986998688a6610714f195351264f4968b0a3a27c194c31212acb895911d28439d670bd4c4779272062369189a97235c40cfb12127a2ce8e92510e4d4798d72666a82a50331c48c5251b0fa35c4854f0394c443cbd0ef2ac30cc70950bd4852712110a838639f688824c4face5743bc55a4626293892a6a4dc46cbd0931ac26a498bd26e73839c6b126838558e74cc4c4c71ae15648cfb0cb9564745790f27e4dd0314f3cc1ae5e9371f64c4b58499ce6585e8659e628a4f8d30bd21c778fb1e50551ca7))))))
(br 144
(br 140
(k 9 27 0x8185891f2829b89a8c32a2878af2fa2825b9131ae16e35c9196f49cf30a29e6d79c52da2ac4988b13e29c6b8899e620450c79a1e9a88094348cbf9752a22a2a09ce206b088fa364941627996124a2dc3cc7545c11f3cd1726e22ea9896b1a5d49d92b14543c4dd0118e2ac8d96124aad8e310f0618f324e87a3e584269952fa52445925057a1e5fce32ea5042ec79a261c656c750c726a9984cc8126a1fca287524a22c5b8a72de6b8b788fa06a881529d96910a5392528245c9988b39c3cd2b047a664ad233542b29a88524e4c4b095124a18645cd529e574a0a5e137204ad9432364ac9f8bb1aa564918af2823bc498e702fcf314cb39590e71766a94f13148c39d430c61dc2b52507994e4f87995e4d453c931234fc494ef4cc1ce809231625b8a88f3073a66af89ba0256c9f8b330c1e69393f25617e5b8b79ce24cbc85fab6204a09031de2b42c58d22c2fe5398e18629680a5e1e639ca192b2361749192f26a5044d48b35c5849299b11635c5fd2f45d05)
(br 92
(k 9 27 0x13e7985790341cb59252c228c8d8b321e59c544ad29ccd8408fe24e4e82bcf32ec4cc68aaa1029783a88f84f2aa7987f1ce18687a2e0d124a41ca38ab0fe46ca993d14614c7526618d134d41ce5388a2a20af3cc1544f10329c30cad0e61665da6a0753ccab10a2a44d8d324c09d3cc978452b22a44fa6a13a8796e0878ea9a8bb14e91873821e539230f30ea1b45782d22c8ba7a564204452dc4f4ab15a1ce9992f15521e5ec5184515654456899a8e6185fd431363bc284b727c39c27cb749c4cc9f92b15a51c7783992650c698450c33329a86987a0fe4283faf60a722e344a183d10a2a9e61569394f47c12627c7505a2fc688ad0933cc4d8ef11e5da2208f13a14e3a8890f34d414d4125e2b491a6620e8b84fab60892ec4985747528429c8f1662667d8f32ac2ac8b0aaa66266c68930aa25e9583fa861c43bcd31e643cc31232dd051831f62b45d88323e15c5588b28226c4486392640c8990f0b745ce307988790a24c8284929c5589b2b60a72229e95d0e64eccd86320a5188fa0e10413e2cc7992308a23c47d591265390514623e1fcef0a61643188b28413c710250ef0a1214414cc345130c311645c9383fa963c85791f40c47c41c5e4f310f4148b94e126a495207f0ea4f84790624c5587390a1944d9761de49c9790322e54445d0f1365045d92b38cd5)
(br 84
(br 118
(br 180
(k 8 28 0xd327c8294727c5384fa1e4284faee1761cc229ce0d24184148540421c39a360a60a82149f0842dc2d0b71240f48909a20234c6389b0e6494518af0832ec1a49f2f42864f8f212726a45cd093e2148293b2365689a92647410a5b89d17e13a4f8931122bcf312523655866c1121c8a10b2318230be7148e93d0631ac5390a0b4498d315a0e65e9355c4274ac9350522bc5f85f27a0d4b684514e1e4b11130f246cae9911e61cc3ccbaa2e2e22690324a5249a9aa0b116e53c47a1e5fc8089a93a2ac6988531a2ec5e97d23a5d47d07d09f23a46c5247da2e1cc2dd1310f5ec13c8f1e621e9d83997b2264ed370f335443c9997e3483e8520bd1a4ba8ad1e64ec4184d23a2ac3989235a4fc8796d53d61)
(br 196
(k 8 31 0x5e4a79532968798d13a40c569471562f44fac239c14e2de5b8e71a62ad3d15e57d1b053a365ad7d1533cc57d6d11356427aa3a3e10f5bca58f323e80873aba10e5f8c70f329e47d2701cd614f4368ad13a1f473a9223e9587985152723a56ca787d15a5b45f8a311e59cae95944c80aea10f2568d8af08a2c44f97f23e5d43e94b24e2f4fb20a24e24e5b84395e5b431879a5665c2dd5f16d24e54d6717a16e8d8fb10f40c49d4f2ee15e5c4b091b256564af95d51c2064f98e26a514aca3e21e08148c870369aa8e91b3063ecac90511b4ac6cd1f12b236a39cea18b78e72fa162a48b697a5ec5b879ab2292ba8baa8e34c43d2b15947c7d9170fb17e51d450fb2068e895a3614f51495a0a13e3cc31d2b5752f)
(br 188
(k 8 27 0xa38f32fc598e315624c4d51f09f5dc6a84fa060da578bf8f327624cbb90613e5d848c9f39c4bcfb143106354268fb31c0bca70fb46c31c5c4bf23e46c7d93b27e5684ec930b339c2744296e2fc9287395e26c0fc4793e4fd9510a28cbd94b12638c8d8ca9aa4ec60d452ee1a4bf84fa4e2be739490e723651c6aa7a438349e61ce4bc4794f41427c9191b20a13b214bd9263cd6d069a4e29c4395a87823c3488743c2c91f2ea48ca48832063cc44cab1f45144fc9aac25746391f05b90526a29c691c64ed2715d39c35e278ad4bc1ce4289f93eb68738938d23e88d9568083e94309e4bc8d95f0538515c5352063ec8280d072354ae95927a5b4b1)
(k 9 29 0x8993b28a6556104fa7e9290530a5b456da11a147c49d2b15336a685370b725e3e8a994512427c97ace2a61a6b092f25659c8291f66c4bce723a17e99844c9f2f639c8ea8e1ce10f2049babe5144057510310638c5985124629c73b062869d84f9e61f42049786d2c2136a297a21e7d84756145c22e4f8d3495490b386917a2264296d2fa524268816a42c28e926126bb94f11b28e4dcba96b24e2fd2334239ca1a7a089aa627da91712368b98329e6849396d23e5dc7395615e2929791b17e47c6a50f22e3ec898b3a0a4749e94f2c445c7992729e47cbb863a5e25e7394357429d0f26e49ca38ab5244f92b12f494a18b71ce7441c84e96253c8f9a1058a92654c894f3425b5012e21e650d5d14945c51d1314746c82b924d42668b93b25e5b47994726e4ac1cce3087a8e44c9b90314e45c43c5ac4b20a5b93a09f0455fc850ae6543491d11d2dc8709b90a3cc8b91f2ac0e445cab21e3cc498a713417e4f8c71e41c41e8730ab214268af0d6474438932245185b8fb0a9a868791f16124c11e87a5e22655839a3a2ee2ac43cd314e3ed3713340c43d2b1b42e68789315644ce70878464acb10b715615e9b9051ce38c13e8198e1ce40c639062a638d0f2f5590bd89aa26b988f84b51cca863a06226518898e65244092322e46cd5))))
(br 113
(k 6 23 0x4994e8791b27e564a493726647c558ef0ae354a99252fe2842f88716618cb083f43c6388f45c45cb71254bc22c3551740c9d8ad0ab3ec95901)
(br 106
(k 8 28 0x10713e16e2394f13621c55a8e44c398d15ac9b9532c22ac7995b08a50c519130a70e42c49517a9a93b05348c97858a3a08e50c9b9312264ac7995b25e4ecb491d29e8d84e85897a2145586522c5e48fa0617610e53a4a2ba20e44c538b7142a391f20612c918624a7275170a707312a9895d2aa0ee459910e250cc485915b45c598a111e0b129c9341440c494bb52424c3cca713623c5e8ab1ae3bc8f92f23a06a8984d13b40c3bd171a749ca48588a4a2e4f8a492f4944152315922668a661161a6838919352ba5ac2cd1712353c3994e2ac1165ba2621e49845ca71568f85b91710e92849a921768e89aa663440e68b88b25660d0318923e284e494524a1aea495d2f53d)
(k 9 25 0x23a23a51c839ce564ad94e3449293325e16e7d91f09a8a72049f20640413729d352661f45b845352134a487389322e2049995d28a51c8f89d2b2214328d27983cd1f2da34c7d8bb202558ac91f28e57447c8b09d26e799430f314c2627993d286a990108714e45cad8bb1f427a50d0f1e69d88ba5e236405230950e70f322ca789312a7141ca020731f42695b22e6b4a72da21e5d9130f328e204bab2a11b39c44a7a0a71f44a91747c5a4bc9452029a92f5c43cc1ea3a16d1de2ac9789541c565354cc564998a9a3a8188988da2e7d9629a93d1965146395320222eb093b23605743c5b88ba0e40c1cc9f29ca189ea4a1a94fd71081ac223a2c507286ac85389f1615649d9f621e1628b880ad650c7da4620e494b091b27aae8a3961236a78809592ba494839432924d53310718e8f899a5e13d44c44d1f0a10e62ac45a0226a54c5093f35250c5192b26e27ab491d1f61068b8aca66102a4a0e29e5ac659170a747ca18bb20287853d014bce706ba6e4d4c493b2d65648e88109f4fc9791320645c5789313b26a8f844d5d2d629d450d71012dc9791726a8d8224a723e2dc698af14228c4fa1e0b727c399372ecf32f42dc08124c5889f142538c751c5584e8839768b8538710a71aca197a2a62752508388e46c509430bb4942c88f10a274890933ec4ac7985388f2aa24c9a87992a588ab1433ec8e92f03710729c9f10745c1f64dc959692620943c9551265888a2b44bc7389f2f41a5254cc5741a4329a129c5588b16e0241082d0a7107574aa8f31140a7515a929e48d7113b1474aca789d916b48aa9a92f41e69985a4f329c9a94f2465e487a621ce4dc5ad0f50c97a0213550ca78ab1ce52c405070a7514778c72b246c9791762505))))
(br 164
(br 68
(k 8 24 0x2ec7f0e60f450c5d96b20e1ce4a89f47427c751072ac4dc215592361cc409e60bb3cc9b10f1ce3ed3b2024ec9795d2f4a289d1c623c6397929e494688fb1ce9385e86b9e646c7d8e30bb30c40a4610228e8e9271c62c4ac88f13a4cd17039c8126e4748b8c741c9189d50415ea091d40c3cc4cd072022ec4792617a69843d4332a24c4d8bd15f1a12f49e8e72d624cac98e0aa30cc1a0613e578d310f3ec7987994e2ac1c681a2e2065fc87a4a768ef)
(br 60
(k 9 26 0x2a84f2c48f03a0ac9b8e3176344369da28a798769ce1c629cbd0b110e3e82ccb123638c418c624e23cd50a897a27c8092a06a93e0d527c550598aa5387397a2541b4ad0d541c2546349c3990210e15a4f98612a2ec20cb15644985791d153079902af92323a46c6395929c2de43c4f25e46c9195a24c998998499da11e24c4f52c22e5d89335414e619c62b28089b8539022be4791b2862b42ec9f05528cba88b2c41e639cba9021f43b4c72c225441d371aa38c28d0109f3ec39c8f49c7f1762fc3b8b314e35c3b45520e444a39592c21cc6385d9aa4f89515e1ac718769864f44990a1aa29c999010ca2021761946928e0b4b088f08a1448e8459aa4f9510fa1da21c21cf31aa46c83811e6593e8b8d709f2cc13c930635b445cfb2560e6539622be32cb5865a2e28c478c70f360c598d50f335c3552520e14e2ea8ba661ae7d9021264a9360279c628e53ca723631d1108f354399330c340c4f83e9767782224f9da404b086b26e4f47d90709352c2b4730fa254718b3107354d3)
(br 36
(k 9 30 0x1ac6b9430fa41c808bb092a1e1029394125e2a6889431f61022b50718e5e88310723648c238832863b46390335410f3cc5f8fe2b4b30952bc2b4738b31023183cc2b4bb2f4625012824bc9b04d90e31c5f9c610e2022ece70d529c5f93a0ed1fca383d20618c2cc76a4e0fe5d95928224e4e8af15a8b82f50734c21c8b9473bc2548f04a9e657c4384788329c4750f2d653c22c63123404a0855444318b32d654cac91d21e41c1e94125a2ec578a31d422c43a8624e354a788f2be81818c9524640c9390f23a2f4fb0632669d85391d2b497849cb31762bc2d8918e68b85387d8fe18c5994317639c5f86511e34822ce71112fc6b8b327410e818b312d43c7987317a1741cca715e7681545389d444ef2c40fa8089d1da12f1f479a222bc589311592cc2c4bb0d50bb3cd0312714e8b88891e11e26cfb111206779560da22e2c47f14e57ca38369da2227780d0b10813b46aa8a05d17a368d511e3b4348751625d877a5a28e41c8b91157421c1449526620c479411023e85d85d92b22e8893a12a21c478ad20e45c551a640cc3)
(k 9 29 0x2ec5988f10e2862663f88f10e7395b11628c274c3126155112361741fd3d12340c24d5115a1aa2fc49caf8bf4f48105d92a204f30d534c878558d52827185f865a4e4dc7393b1e643c3688b1992bc6a87d04e93e354739763ec23c3f96611e27d1705f91749c2996b2ac31c8b8d50fa5d49312321e1ac7186d28a4dc3e8fb1261cc559a6768938b315621ea18e30ed4f41c640aa221e6986192a28d1d10f088947274d52067788b8939da2c4bf1e645c3e8b31172ec3b8768c71667384f9861664585d92618e6a8afa36136558409ae29e48ccc91b1661cc4288118e4946a9de2f6478619a62be3bc2987996259c6596b23623ca712f08b2fc9591d12634c50ced18e7186b88313a30c558619763cc8e92b2f61ae7d91b17e39d3d4445e829d270b12ec2c53d13d1da7987689f2b439c5f85b2761b479a9614e51c9288b1060946587523a50c3b5af2564282792b24c09ea198632a7184dd272862363f89f2f416246ccaa227785e9a68780ba9393e3ec538931a63cc6a93d06513e2fcd999707d0f45385b0e64ac4996246c5e8ef4cc1024d85887f4f43cd2728623c4f893a6630c26c354b13bc4f43bcbb28e50c9393a1623552f14707f4f49304e87710624c458bb1fce70ab14e69a0e12f2fca397d1665848384d9aa31c538a988723a4ec48c9d28e0aa638a1ab217d3b447a822c49f08790e45ce30d513e558599de30d031a408b0e631cbd07d39c6914623c4995913a214176a187f0da3444196d0bf1764f84e96613a4d8af14629c60d6106924ca8829c9d2b45e83f9431d443c939a62c28e82b50f1ce29c49a762ac2fc588ab15e799da25501))))
(br 172
(br 60
(k 9 30 0x32c6388f2aa4ac71ade34c6a8c31de444a390f34a1e65f8b30ef28c1deb78c722e5084787341c2bd0503ccbf15e1ac718c3256768711264284d8850ef1cc810bd22235495151136214354a198e38c3f8d326a3bd3308b162284398c71a62fc3ccb31463440e4950a11a638c878b315e28c934041fc9a8a29625b48889a8e6256778a31da50c69a3e12a4dc438f30af28428c579ce1863989a96645c2bd070448fe638d30873bc0fe8f8e32043549b17e1023bc6190108928a5e96215e404498bf2154b0731e648cc983a8ef162278d307f17a17869a021de2b88392639c1cc6593e05d4047688926647c4dc408da4b4928ef4d41e65888926c3cc8529c2844449b2a22544189309b23c718414953542fc751660af3547192522e514598e713629c328cb29e3b43489f0ba21c7f11210e2244994726e23c838d522214c6196218d4dc45c5893724a3b54514e284368932c23547197a15e1866a84b0d22fc418870e624c5891724a2cc518ed1c629d351052221cc254e326a584969de5d88b82e98e1da9b89513720424d050c30e23684d91e1024284fa8620e31c50d790ea2c4d51053bc4146aac209db066a9c60af51c3991720e204638a72f503)
(br 52
(k 9 26 0x1fc4f0d638c5e89a1010d341c8b1da4147788084f97a4d88f94e16e87827d1712641caa92323a2ac829f60e69989b89a956818559c64487d8e308924c224b70ea5542c8712861128f85b91e11e808a19daa581b5792fc23e2696607514e4588f09f154a189b07511627c7308b22417a2a90224c1ac6191715629c8f8a59121de818471662e85e88b93e2cc408ef1941fc839433ec26627c75444b10a723e15c2249f0ea1643684903f93e558539c626a3b8bf2060ee419611aa1124987691e26a414ef2222ccbb05395617629c768452dc20c491331548791f05e8e61541cd05246a2836ac20ee2ac4d90f4dc09e4449d9230e241c2a93320a1ac8f93e47847a0617a718414753bc1cc1ccb717616e558ba0c350c8b11d25e4442e94722e22cc711f11141c638ef21e6982dc23ca71d42e8399da22cd528427c444f310147c7784f8f344c64d2f1b324a1fccc97f41c47c7984f9da8b93f08b3b447888a2e2249792520e2224d4c30ed41441ca7574b095b1c655431c799051662fc97a024fc3d1072260cb1ccf31aa3bc5a52b2820931ccb897f2568295f08b8ef1cd110ef51c3cc39936b783b52b20218e539071023cc30c79a2e44d4b0a743c1de448bf1621dc2c48f1661c42dced13524c6a89b2ec404448ab0e622c5f88718e2047985d8b310229c458be2964990f14c126768d50ab41c224c70ab29c4d4c30c745d0327423a26c5b9760ca13618e4f88957c6188b0a2a1e3cc4fca088b22289888a5621e2ec208a72964ecad92b23a7d93711131c9896e0ca819da0b72be4f8e20d54451f09b32c0246a847a229984088b96671844c7996e39c828531262ac9988740423e768c71864dc7d89b92f21e404918bb20e5b82749f39c1e64da3a18e8188290211e26c7990320e51c3288323e2ecd550c85)
(br 176
(k 0 0 0x0)
(br 68
(k 9 25 0x3cca32064089ba024ec4cd230a745c1083ccab2d6284578930e43a97b1a62dc475430f32ec7790f24a26617644cab18e47491868a025747394513a2ba3cc814d41765051d1162748f8f324a29d4710309ba06799330e619447ca71073ec7785d94b2ba29c6590310643c798fb45c22c8b91e2a629c1d4f3474b1031a1e3bc4092515644c8188b9f67183986190e26c39d1d0f32dc2acaf14e13e819451c623a638c493509b40d170979c6404a392543c1ce9792322e34cfb1171e612c6987329631c41d6921e40c718fb47cbd13313e23c5dc9a92321e45c439472b61564f91d2a61f614e5589f2f4bb0bb2b61945d11613e26e5ea022a623c931962a60ba30cbb50c1743cd415143ec47902275054d50f5ec9f9412764cc828fb25634aba99318e47c43d030e6404c496d23a57c57c38d0f08740c9a85ea3e2068e88532a4ec7d85ba2e978979a619640d5d09b9ce23c7d82394b43c8f84295e38c63863a06a189b91714e4ac8f8af3cced)
(k 9 23 0x10623e598718618ea45c4591d0e3176514a7935544544e725424c4d0e32ac475470838ef22e3cc739792545fa661762dc354408fe1029a8478e21345588fa824749f0ae8ea8087f2ec404b31961c4328d518e20e9994f28245c3b8bf24a22ca384d156828ed07f0c71011da166738c728e32c9991f50c9f0630ed2cc4396e20423c4089f2ac358408478d51d42f8879172563ec918f320e204a38bb2dc358730e232c930b718e2bce31050c3354459170e21748e92a428b788baa60f354d0126e0d4bf92523e38c689ad156186414838ef17e20e478c71432144d49296e22c718ea0e62ac1584fd132dc2fc7396615f2cd2b0b731c8281c88f45c5ed0f0d317e21e5ba9610a18e2145b8721e8438959a22ccbb0c713e659da18638c5f8ab18e818514f31ce22c5f89aa664145b9021e62cc3888f18e50c8792b0872ec698104ed28e5b85985328c4088b0ba96e21ce30ab1762cc63a06414d527411ea182e9012dca38ab0e22028e8598ab03909f1d4b709f50ced1074ac43cd310131c4dc55a3e0ed6d42dd1d1a6718978731c61da1ca8a222248478b311647c818ab20e31ca78770fe39c9d0829761fcef12b11147c9b8a392543c444ef1374cc799230878ea8e8558b71de0ea1dcd341c23d050c315e81843cc31da40ce3354a1)))))
(br 180
(br 68
(k 9 32 0x4dcbc8d74dcaf87327e1fc4294b16e1ac6ba82798a0a8e167186214a887341c9a86b1aebe88b89f17629ca7aa61ae658a9a86061aba2dc79a2e0942a85d2862156f083a6a5f4c711e27471840cbd4942261f4478e30ea5f49a96226e5eae209d3cc8392543c2c4fb0f315d4d489a3623e1515f4bd4043cc4f8ab2821e65b8fb4ec16e7994128609e254be87f1761cd070b146c27d130ab49c2c4a091314224c5589a93e20e5e8a09f62ec2a89b95f29e54cb8a2e3a8404bd31c5048f0bd43c4e88539c2544dc8b15e24c4ccc70e646c16e14ade1562fa5b8c31a14cca090a15e8187997611b2f4e30e72a63cc9f4740ae2a24ed012668d9410d72c42c8f31762ce45cab0ab5d45556b08b186358b3a4a23626661a8623613e999f622e40c7791b10122c8f08b8ef2ec6b88b0d626c5388f1f64049d4142aca991d15e28649c5e96e45c45ccb11741426e659ce38c23a8091323e45d1b13d23e5ac239a10fa23c4d50331c4f4829f61ce54c8291b22e4f4a598d25a9284296f2064b44b49f43c15ea391716b22e3cd3d2764d496925344ed)
(br 52
(br 78
(k 8 19 0x438a126a29c29cb30b722c11c7d32228627ccb0b753c22c9b0a71da5f8a1956888fecf96b0a71665b8199aa2862dd8526e21e4d8a18b71da4584f8e2428d30d526a35c87899a0a7789991f136404778ee1e616e8b91f1364dc3cc8b25635c5f50707f09f50c69937136568838e71ae7d82b49f24c26a8f9051dc64c5b9de3988291112b39c5b9712b63bc2c51f11138c4ac63a8e22e414d71da20e808959173cc2cc26c7f43d4b09f08b2ac2c84597e2842226a9352cc1166a9ce166568459173b451c558d525635c8091731c4144390128e2b429c9f1dc3b427d4f2dc21c3b48503d39c299611c64f4cb0ed1965ec9a85990527c58873a022857d0bf9da4f4fb1171da38c798d70fa51c3b88ba7a2228f90120e3ec2b0d515677a4e0438b32fc6303917e3b8930a630c6b8a711e13e5b89389a11e3883326e0fa23cef0b116e354658ed26cbb)
(k 9 28 0x2f240414e8e96e2ec26d3723e38c47892a2e47a1e51c9b87d98e49c928f311d0b757d1b09f50c06523c9f2ec26ca18c740c50cc3214699da20a27a3f83923e23c778d32ac1268d8830b61cca788f20a0f32147f24a27c2f50708350c328d31d450c5e8f35c428e4ec9faf252c3b44133238cd4a220ae9764749f12634c5b82ad7926c3b57d1163526387694351c2ac4f8ef47c9b93d1c6a0829c8890715f44c8293310618c31c9b0ed22ca38599c61663e84da0650c4f4ef214d507d09b2dc4f91f0ba38824c6388b2c25549e87510e428b318624e738ef1aa4443f8d31e439c3e8838fb22e43c9295513d4743b43d03d174bd0a197a6181547316e7989d94723ab883992623c3b449ca721e6a83eaf217a14e27ced0b721c6993b2d62060fe6a9261aa2f4354251e41cc8f1d41663a97d0665ac928d31b549c718c71de1e44589b23a5d41285d03aababca225093508289623c23c1fc1d4c727c3c8a13b434cab0ae8c33b4aa8794443b4968ba11f0c73b49f2c24dc1e9051762f4388e34d42a64f9031ae4987687f0ed24c9b1de568b581cc9f2c246ced07544454cf31c61a64984f8932cc23cbb1de39c6a88b10126c4d09a96610e318ab0e214e1fc9317e16c4454316e17611cef07f53c444750fb0ab1d4418932863b49f03a93e1da3f84f8f23bc8291e29e29c53cb70711744f89f8e624c1fc7910513e25a839114d41f54303e87a27cef22cb1))
(k 8 21 0x1aa508ea3423541aa23c3f91f18ec49da4f86a8d31ce1c4930c313125a3a92a12d354c4a6a0ed62480a0a0724a98d0e61747389f32a042a894f1a23b5891163ec8297a0bd1da27c479532c23cd892024149a8d521c1aa768fa2624742e8871c61648095a09f05721c1085d97a24e34c7513b24c15e6a9e62b45450512747c9ab124040905f8e318c1265e8e22a24f8a8aaa10e5e5350fe3bc22d0509b2beb784d84a13638d2708b1de45c8f07314f5e44f8399163b4939aa2da3bc5e9352ec26c22cd50e31aa768c309b4048d8e71172cd2d2c42c41cc24e7799317a09e8e8aa165511275545ec768bd0ba27c694a10946396f05d2ec1d4850d51c6134588c75d42f52532234511)))
(br 188
(k 9 30 0x17648c3284d4a715327c8988317653c4d48b1f65896104fa0a9989189f23c43c79a7a4bc46c9187328e3450114547c638e30399270da32c5d94f2dea89230779752c5550154b1204aa8bb4f438c950813cc1d439a3631d11052ca71063445784d1861d49989523e3f8730c628a5d8c7202738278878e720429cf314b34c588bb13649858858a6a1a4818e72023e8888738c31d43e942102408cb17e4ed4514616427c8b27a1d4c68c3026d4520c2b8a32beb792d08294ea585f97615f2fc631a209b2fd030ad31c57c9192f18eba88195e07f0c6329ce24e39ca29421861110814155110e1948f92d1534d48986327c9e91b1c652c579011a222c818da0da1365392607354423d451a231c7d3b430c3cca394f32a4ec7393323e15324653c9293b514bb2be5546193e38c779110874f43b4932c242823e6183a9a24a88b1661544d87d0798fe1f4819421427684089996622c278579da5885d89b0d247c4089321452c27cb13bc15e439c61e6699aa11321e2dc29e9a94114231c558ea0e6318bb10a13547d2711b28691853a76738514b115a30c274938cc94e11ca294b15e9a840a6629643d7110a2ec26a8792a3448d9e609539c8f97110a46c91a5e0e709f41cb13ec30c49d1f11e1e64e8ef40c15a7d89326a5c45791b14351c27d2f04096253c3489d0ee4d4a39ae48c2050f04fa66838539de13aaa8f305ba0e2c45c4ef23643c918e730c29c61a0620e50caa95d11e0752c4369252043988513a45a0a38c51c2dd270ea28c4395f106204568931861ce558af12529c21493ab60f32ad1f0d353c2dd5d0e621ea59030b738c2bc4799616e28a87a5e10f5bc4295d1f68d8438c30a727c558fb34413ea38c31262dcc73b489)
(k 9 29 0x4e8a726a4f8a30fa2845888f2464b48288096e2bc8789390f514ed0a293543c6398626a8f8b78c75042dc97aa22ac5f4545431534b46388524e25e20a31d4314e47c558815743b54139c2c4918bd0ee32c4e88114e4b4a28e7081a5e5c4ed18e47c879f60e708f3b49a89d1f6505431262ad3d1450ed23c638ef23e2ec718ab44c4f4a593b2461cca892f0af40c5d8d714343c558a71f64151d1050b22ac618bd08e5d45087f1de2dca08d71f647d170a391d39c538e32b65b4809452764d48292f12f53c39d1f07d95f574c708290a4d48ea1e3bc0b15bd7130a38c7795f085514aea2e8d8558e72ba4ac9394b2a653c40445cbb20649c9e86b1ae9a94311d31c474731034bc53c8128a23c5bca891b14e5f45d92f20630cb690124e56ca296220214e9a858a5e2ec9591741445c829012742de7385bce75048da3e83830c812822268b84093a27c6889310f29c54c97a022867682f53d25a508af1030e72051f13d0b743c89a3611f44c3b8af2e229c3e95b09f2ec51d010e62148e91b246142a989aada4bc0ee89a9623e819052acf3))))))))
(br 168
(br 129
(k 9 28 0x17e1e51d3b49b93f29e25e1768393e26a7988792728e55c6193f0b315d0b09f3543b85595e23a4b4d708b38c998b8a5626a3b52510b5d441c53c4f5072ecb485d9ae28c939aa1aea9883a6e38c891361e6164af035a3e274c294b2664ec718932e427c9793742c42c8f1252fc2e4ed0b90b941c9391f1628982bc9a9252ac9f95525e23a22c0fa558af1624388108928c5989b24a5d4d511d1594d4978e62a64748f89f44c54d0b09fa4a44d370858e25d57d0ab14671992a0a6e3244d4d52b24f4bf98d2fa35cb08b90d554caa94725649ca693b21e274839133bc22635c894145388784745ea1e8597929e1869f847a5e3bc27440a4a23a4bced25626a174778bf28e4bc719491f62747692549c1648e9560e35649b83ca168f82cc27cb12045591f1f630c2acbb17a1dc2acaf0ab24c4bc4f9573b427c7311f38c95992988224d506341c4988e95e2cc4d8ab0b92fc4748590f26e354959431367983b50f27e4ac8389323e5384392f28e23c878bf49c29255a622b25e86a895a4a779a2073324968af1374bc4f8931275f41da4d4f32ac3256111e17a324e3159192a6876876a1e9e841ced4ac192a98c31a251c938508c92ac5385595e20e29d1f0d720e47c578d11e51d04eab22f46492d44d0115320a4ec53ca712a1566a84fa922a6414c307191f5ac47d3310f30c779370e3354a78ba13e2ad5f30a1862c4a68e317247c6a8ab5644748f895a9a498564ef29e1744093723e3249593b1aea083a8ab1221161f4b12824048e82744b35c18c518ab32461c9f14124c3246a91d2828f88294e21e534b09571aa324a498685820c9f1372fc658b32021624e84f9561ae498c5a3e21ea68b90d750447cd516b32429cbb15d14e4dc32d0f30c35caf3cd19)
(br 93
(k 9 29 0x8e86193f4448c94f1114cc41d670fa20ec894707d44c32430d491461aa578d717e10e5384396e44c55d590c9225351134143244c4d52a6464354910652c4224fb1115c44d55d1421aa30c7693a28a2746a9113223ec8ca9223c4c423d1123a47c9a89d10f159444c30c9504325250fb5244d8bf03a91d30c8907329c354474c329a494828bf24e2c489a3214e30c899411da4749286d071284454fc4d448ac20c320a49c898a3224ab27c38cac8af26247c51d0f1ae4fc42c8791320a495371110951e4d50795142b28990b24e4454110b1271fc8789f1ce6497a1aeae9052be54c9d9310ee1fca0883354255451362841ce3c97a1ce2c8489e65842c42593a2b24148991f1e649828a3c89d29c9f149222478a49113b417e8589f15e2f4508e70e71cc7999221e49c739f638cb307687694643c9f0ee5248c86b14e4f46184fd5932260cc48a3276222598c329259c9e9350ee5142892d1e44fcbf1565c83b4791aa10f1e48f05921ca684aa3a172474af079174274210521241568e84cd1f13610e1e56710f28c9e9550fa3ecd53520c65c57909f24c5c88f15e44841c9292b56451831a8e93e21c4789b43c41cfb0839aacc94d20244c559a908f0f2768b90e441c6a9450924cc28d0b1f616423ced26e2bc9ea821353cc858ab2663ec8e9012f40aa18c5e87928a4ecad8ed25654c858952ba9a8fb26240447b1209aa1ec486aa3a4047d8a0a2611228d0728e9383a8b9202124228791222548e97e1da2f4928a9a3a24d493442224f89527653c2b4a7105464998910fa50444823d271424c4ac88325a47c3e9562e443c5e8ab25a0ea12ca089f3248985e8a225a2e892a6a2322b44505129c47d11172858325252564c44fa9210b4648992b2662169a91124e27cb1125344ef)
(br 147
(br 12
(k 8 33 0x1462627389f2a644c8283b5494d44f4510a72dc13e9aa8227a224a696722638ca0a5617e39d3f11111e6a83907d93f27c558d31c629c3b8d527a494b91491c643cca93d17e3ec8991f23a5044e8ab16e1f64f90120a598808fb16e4cc95022d1127c9e8e312a2168294116e2264d48792d3b453c3c97d0920e4828b74044d4895e4224829de3ec891965148d8d50aa2b44e8e31ae23c5f93f0fa14c1c84926629c778b30826a40e8ed08a2548e9312c42a673873933226798bf2ce4bcb585916e2763548f9530b24bd3f1c613e8088095611125640a3a1aa4a84fcb10b34050506a93e778888d55251905096622c35c910d728c2c49b057404204cb20e1024f8589f63b413e899560b35248f08f27e1dca49c60fa1165994f1da5f882858a2238cef32439c51c449563cc898ef0726642c99527a47ca094d0769025c8879aa404d1)
(br 39
(k 9 28 0x10722626a2824758927e23d0b1c61353cc9ea02448225355f4288b129a162828ed1de2fa3b53110144411e25a1e69a9024048893e5848d8b31c65744d4ab1debc8444793543b50b1ce8895324a1024445faca3bc3cca9a6a4b49e8879a224a8e8fb11141c205611114044446891e0f22225e8b11ce4382c8a99629b88d8956842cc7790138c1244788e9a2404ab0a70d714e858ef20e6a8808a728623c6b868a1e38c778fb3422c48952439c47c344a397e3ec9795521e3544bcb314e4f92b1c63bcb904d5411562843eb1223a5e8d520a3ec928e314e4fc4784ad41162b497912a3b4989111665b84ec979a92a61aa8e8b91ce17279873a022ad1112b43c1e6588d52a647455a92256898ef0ef38c92a321ce1624f91f17e2843b8b30b123e478572024dc2ccab0753543b4408aa1da4ac5b8d54942cc2848b42c7187388b1f635c3c89f2f42244085308a2cc6d0599ce1165b8bf0a64ac718812f232c9788713e4a84d88b0da1e4438471122c4a490f23e2fc7988126a20c6590712223c7d0873bcc9)
(br 30
(k 8 32 0x2cc2fc8897210f1e6448d717e3b488a6a29c718688b93543453d5049a8410fa2845695528e26c3594d23e2fc658b31ae29c3a8e34b427d2b1491162cc8712b11127cb714926a5882ac2c92f23e68a3a1da1d495a0216221c3b8d723e38c4792d13e1645393d07217e808b729a4a814e04a6a084408b124a312a08b713e3541c845a225e8539de12a23ca38811de8282489a9624ac7789f1f6404768bd0fb46d310878811aa2848b0ee47c5582b86d0fa598658d72f4414fb07713e9984f856a6a16e959da17e2f4459c627e13ea488923c414889de64835d2b1332cc2c4e70b21b48788b0ba9954448e8a752427c8911d14e39d011111114fd1f058a22414ef12b38d19)
(br 21
(k 9 27 0x3c85397a4b4b38ef2820954c43a8ef17a5049f2021c68884447193d20aba94514e4c4a09aa2dc5585b8b22562c4518ef26a3b4a99920ea5c853cb31de5ac5b95313e28c4ad254643bc2248889b2f44f9670b22e419cab0bd3b45b96a16e146178af94e1a68f94509541c6b85997e166478ab1473bc4913113113117aa4a8a4ac5b8d51453244c50512f2245153d1493ec325250b147452567282149514d10892024149d04ea6a5c85989d0922e45e84e93e8884cd5323a39ca69410b3495191331a22acef66421c4f8490a496a2325387d24a5ac524d520a202bc96650459c8907d3247d83249f0fa2742c8a113623c1d9da1f62ac898ed17e5c8a495328e354739a21f629c438d12544645c96e2823cc648b30b339c28c9f13559c27cb910f3452b0a71562d4688c93bc6d1010c90c92cc998e72ce54c9289f1723bc2e4b51da16a5ea221929e94125a202448a09a215635c478d313629ca593d1aa1a24389516e2fc77a0e21627c739650723cc998b51a229ca691f1da988989f644c4d5051011621f4538ef16a47c71a32ae91129c5f8bd1724bc5b9431c64f4a088926232489888a4a35c495070b314e80858a0a10542d4f1e639c13e6584f9063cc898e32822dc27cc93b4444ef079125524d109f3ed3f)
(k 8 29 0x2368d96254c718bf11e2ac2acef2ca22d1113e5ac1c8d10f311239c2c95d04494e2445185913e22c8997a9a880a8a2222aca38452d66841c97913e165250894b441c8890f35423c6b8699e632c71a822025b94d09d14e2c44d88b0ad27ced0fb1da22c1413cd352ac538559aa23c9f9492ee02d27cd113d4ec2fea0a5a222344538d62762acbf1de5c88892f27e3ec8390f17e2927393323e17a719691da2dc6a9a10a22c41c94147427c5ea0a0814d4958ef13e3ec7690f0a32f5310831565dcaf91d0c64fc27cb308f21c4450f12b3cc3bd2f13339c3cc5595f1ce8f8588ef21e8984149f4042be4f8898a74ac3696e25671a320fb34e59855a4a1624f88f94613e448559c64045e84f8bf16e7682384aa9e174448cb1f42acef0e727e27c404d723e13e5584a97e0894fc8f1053bc32ce322cc9)))))
(br 165
(br 57
(k 7 23 0x7395942c969352a632439c6aa560fe2e25b90b4bc39cf30c923a6b88fa6e23e478738c941429c6b9f626a54c9ba260b34d4bf069a568390723eac94329a1565e93f2c2107224d50e73b447d3d12d5e41e4bf0ed5a49b850d0b52439d3112b494478fb3441a2738bf20e5c8438b3a4a2165b9352561865395510b4b44bd4927625644d070b92749b8d7141414415310d74cc689de1113bca493713742c8e8859ae4045596b0b744c2ccbf1263cd19)
(br 39
(k 8 30 0x793545a859444898b723e39c82888a92a784a98621cb799108e50443ce30a72d4659661aa2c53110f23e2167390222430c254499661dc658af1c66489fac22924bcab0d535c2ad010c94dc14e9290f20244c39d1f1aa1c62dd112f45f8a4a0e26e39c39cab09341c146739aa167156738b31721e4a18838ce34c584c325e26d0b1594042e4bf34447cac91110b4bc53cb722654c829371ae41c4091e0cb83614e2e85a96216e839672ee8893525a4c444853a0a44c56451c5ea224b4a49352ba5044457111244c8385588918664a16216c885f8d70ce15c5b87753c35443cc3344ef)
(k 9 29 0x4948f8a4a161ce4097a4b44dd2b17e41c2f51311f504186878a0a167189293135425e47ce320e2fc738b70bd2044ad4f19625ebc8719922d455a2216e8c84452b23e4645f93a23c5c82b2408b71a923d0f0af164444bf1493b496888a561e6828fb2264cc4cd4110f40430c9790b47c4447991f15630ca097229e2fc439012662bc8f9921262f48f96a11d266858af28216a21c672862924785c96e13a8082e9922023b9ce2c26586a84ea166b96623a43c7992b2660e720e8e92d28e4dc9f896ab25a45c94f25e85855a261aa41c7710f0b93b4af11e10643c7997e1aa2e4564bd47c51c8e857a56a08fb07911e8083cca70d5216838af2242248e97d1f621cb390f2924dc478d514eb89a225e16e324534d72822b4a38bd3125c42ad4942c8397d26a4ac11e2e443a1689847c872ce25ea38a714725e9593b17b2dc27a38ca192b1860d8d54949aa221131414945ca166883550b1ae18c978571921568388596e1dc68a9e77956274719790fa3b4988d524a32c888124af5244d8811a642c224a70cb41c404d716e11242d410af16e32c558c30fa3542f88fa5638cc915d4642dcbf17215626a738451f630c8c89311917e28c5096e05e4a83b90b26c2fc6b8fa0ee57858906159174464b50ae1d4588c9202438928b5a325384e99659826d4905d03f204890be1da5f8769721123b50f0b921e6a9a216d3246185932a504a68050362d46596520a2245c91e10f22261888971174c29352262f45c89b847574838aaa0a5244bc891190c908950488a162f66a93d0895252511112b2c4a48591122f4b507715642d4f042d1919d3311929c4d4d13bc3d)))
(br 57
(k 9 35 0x44d3517147c474718d511e112979432561a28f89591f2e52d12b4f451495a4a4c4495491352f4474d710726e4bd531492028c89a92f232554958bd226778959f64148886b882913167474aa9ce4bc4bcf31f622234479a0e29e3cd2b080a6a34444a3e262778324ef2568ca6625e186738bf04f166af88f8d717e4388f0871567782794f0ef4d4959072dc35c4447d9ce41c4491f226464478d1172216778fe8d89783329a8f32e51310e30c5b8e314e35c25a6892b25e2cc71a3e13e8585c89b61c4444912a25a4484493740442cd51624149887392d46447cef11925a20e958ed32444cbd111256a484451325e42c829312e2928a785ba5e4dc768f31534f48590520e3449285c8449a29a8a48c920298a3615f4ac9790113e54c9d8590fb4c4859370e33bc46cbf12f41ca6858a6a292928809123448f89aab226ab085650144c16e898e714e4f4798fb1c62268f9252e44acb996d2b642ca99371c6554d48b1192a084dcc941429c8f9130e72cc568889ae38c80857ce71a635c5391f26e38c619594ad194fd5d09f30c5e8cb2865245b8c91e654ca29914fc3551d33e59c518bf1a260c599130899a242c8ea6a2767689aa6e22244cac90749427e8f8c93bc2268890705ba7e8587716647d2f1792562e4a48c923a4eca0a7a27e7187992b26e28a9a88990b2fa4dc8c91f20e9786495630d0109fa164dc928b123e988898d71ce4c4fb119226226768a71f6495050ef26e1aa474738d120e9e8e323e4bc4f4ed0c92c4928858ef1ce4f5310c91de5f8838e71de8988e95511e2fc7191f18644c83893072164bc883a024dc5b94d1da4949896a14e2f2889011123b4618f219235c478b33ec224959010722dc798ed1623549d13724a4acb90bd1661e5051051373bd1946d6f)
(br 174
(k 9 28 0x2a69697d1ae5847785ca3e2ac6a8a39f6254bc8bd0aca7e9793712d172688969c62ce538889621134b44b51f1a22c45397912441c41c77a1644853a4a10b4bc9d8e315662cb093752425a9a92b4044fc959254c482835c8897f42c4fd2f1e663495a321314fc24d0128e4ac7d85ea2244c3548920e2de464e71961254fd051da2229a88f92b202c487797214e6245f9a20b342c53d1127a41c8988910b494658ed20a3445e5350d12e47f46c1ce42c7792f1e64dc4a8e34b4589611aa216648fb24a25a98864a0252425e96a322f4829110c91a22025e888a920d13b46a9112e44d4891255844ad1906aa5a7789aa0a3396f12f2762cc5e93114e3b4448e71a24942f50520e3129aa3623e26a8d86a9794442cccb3222d413a244208752e655458a224f839c7790727a97a922b26892510b2242b24fa26222a08888b71c629c9b91b2563bc9e8d12e48285350b18629c8f91b1ae4dc71899a02222958649113bd194fc3d)
(k 9 28 0x1bd1cede8d72ee60ca68ab28e54c114e711e44c3c99120a7d89a9da0daca864a4a09799659af2256a78899971ce5548b14f2024485a51f11e29c5f8ed24a404bc9a237a5c84952b46424ade885a6a778aa8baa4a2c49592f11f4f4b88bd2d2172ac82e51116451d0b11225e648e311347468897a024dc8291b11d20a9888591f23a4dc8d913256494a4a324d42f28f861a5644ca799128242c8388e9a24dc4053109f1da38c839f622241d251014145045a9254646d4fc3bc989530b15244c59511d38c142618f22d454c5a94e2927681cea497a23c8f8794042dcfb11f1313245aaf222210e649134ac22277ab2047a924adbd22423c655bd4644ac6a8bd2024f86b8631ce1924789f1e624c5b8d50b1464ac96612b26a4bd112e41121e8c31aa0a34d4449252621645e8b5154a39012b2688a98e314e3cc768b71851344f8499662227390122622446cd113122247876a560bd524448d149454d590c93545c89292b4644144c5251da3cc68a6e0f25245caaa36a1e1253b45a535262226858891252e4778a49aa172958fb0d141c79892a8225e828a09c146545)))))))
(br 150
(br 128
(br 104
(k 6 16 0x40c5f9270ed1ac2fd7318e41ca289aa1e57449d1b0af17640cc300e932a68b0a5e7697716142c4991f1862c29189a8f226aca8e718b53426453a3631d790ce85a27569)
(br 118
(k 8 25 0x878bf25e2d458a7e26a3c8a10ea14e4e8890e228ce48ae9322ac42caea924ac9f12b23e4748d90f11e4bc71b120b0aba4c4558a327cd309f26ca584fc5da1e52c43d5304e8bf54c9f92f2927392b12b47455869a3e46cb304789d2924f8ab2369385f91b2c25c4a992b23a23ea5835a0e12239895a7a23647d2f09784fa4e5844d92b23a4d4c96942d4524851e4c710b11e38c5592728e21ea9937097a163069398e18e48caf0a48ca2922923296126e3242788e2cc11cb081d29a638c48c90e454c638b2e28988590c7574910f313627e47d0b27653823d0b28e32ca694318e1657107906494942c474d438d2b08f13e1cc4e8a395638c618b0a3a48c49d530e324e8584f92f1866392b18c24e4f8c71c503)
(k 9 27 0xc48b70b41c8631464dc9f85d0b727439c2ba58497a329f947246246958959e62325d8bc86193281a9a1192ba52c919624fc7193728a46c5c52b1a649d491491ae5745b8e722409fa166845faa643c8fa32554bc97124e4bc72c39cad2e62a64c97128e1dd450ab2ec47c879862e29b8a9a4614e30d030c324eb08264ab13a52c49cae8a3254958a4a6e2ec4dd0312f21651c6b93727e2ec349272c2a99e60b142c464b738d3503ccb323e64c5c5030e74ac6907213e40c7985d2243c85747d4642758514d25493ad22f2524c719512f0724fc8fad64c48589324e14ea986188c9e64c4b889361c4c49399139c31c5ad532c249c249375a423263b1e2c2d4881a8e156918654a596962c2ad6112f3cc95b121e68d89585997e2bcb88bb13e5b84984fb124c41c98d3225d4449b534e584b88559324dc4ad1b2d40f335d531032d2559a92364c53312b16e71a3a10b2cc5b90f07241c5f8af2da23ca68a99ce23e55c5318e2da9992b0b32c240d1d0ab11ea7829a462163983117e4fc4d91b574438470ba26aa394d25e26a7988924618ea782658340c1c879a56136998588b74749513725640c558e318e2c28e8ee0e64ac9388528a2ac9f08f0e646c9b9571ce1561cc9f8e323e5984752731c3cd2b11f30649c9d88c86339c2acf31035348d8b3a5610b46c91a7aae91623a2ba7389aa0e40c5749e98e23a39d4b1712565790f18309f4d4bb30cc9)))
(br 140
(k 9 27 0x11d04791d2622cce30b711e38cbb45c4c8d708924c54c3255b43c21e7188ba663bcbbb1a0c926617cd48b745c9288b1324f88798622e2b66a9252362645594e09f18e819171565a4a79852da57430c225034d4a19452368f8719171352ecbf8d731263445d1f0d51d49d10309528a15ea6a3e46c54d3310350c40d4909f49c644d70d752c4dc8b256162598b722679840c619671de8f95d18e46c718ab24e2dc355135e4534719790b11c66a8f321e9d85145c8d522623c8d8991025248ea1e738878d51592c2694ae94929635c8fa2e978ae8878a716e1028995b35a27c8f98511f2a64dd5d10f38c2c4d745c31a428bb474a48c964c9d9852865d4b494527e6b4a683a97636a8e84f05b8e64bc9f93114e13c4a85da2e5884c858992ae86aac21932a6398bb6844c45d84a352515792cc3869783504a59cbc89d2ae514b09171462e54b08111e1028e8c90c938c4e8b915647c17e79a6e1ae6aa0629261450d1d3422a64a8b4b5a574a68b913a638bf84b0732dc4385fcc9224b48b91461ac818aca1e13ea686a8951467184c94e2ba6b49d0892446b8ad0bf2ecef05997627c818c71de13ea985da261565f8819ae4bc1464bd9b162ae897a9623617e9b94326645c898d709f4bca59e626e50ca283911b28a24463896524a9961324354b94d50b)
(br 152
(k 9 26 0xed56427c9f97b2b25889524a28ca18d323a52c18eac88e9ad246a58a311d2543bd9311d3449f86489545c3b52707799251c6b97f28a5d53d064a4e1da68842a92b48274ef1da2cc23d4b1a24fc29d17146b88938f313e46ca69712b25886b8a717e2ce9f94326e344779232ed0b12712752cb493d2be1de8d85fa465345189f127254689590ed2ec798519aa24e5893f5e42b22ec3254b1de5d45f8b10ef28c2ed6924e85893a360ef3553f25634d1f1a50c927a5d91f1c622e938958d663451893a9229c6351d13b2fc4e88b8719475249b9592c442c6182e95945cef1a2878b39623545b93d16723c718a49ae2b2af8a32860d764d1b0ef4dc1e4d113d5e46386ba9619291864a3a175564c88ef2f252d3f08517652d1f42c5f85d4a493333e6dd0b2be4dc23c929611a628ced28655c57d1b29e1768e8c727e4ac42d1f17eb48e623605697e27cc911b2c446d1713d5d42c591141274a58e492a0c757d7911756456469c488d718e649aa24e518409a222e2f66a8bb3222745189f282778b542c42d23077a16a68858c71e64fcaf9372962fc45d591de0ed60cc911750471864a46a4aba15651c718af2b223c9b93f0c935c638bf23a1e68784f8c747c48d2528630c38c9b95309f11e43c9f8e32f2275492c216435c5fa822826389b9471c631c928932c2b4831c7917e534a19613b424a9396728643c9b94722e2c479992858718858ea23c538a313a4f44dcc33bd03)
(br 160
(br 129
(k 8 23 0x20e4ecc911d354354f3063524b08e32a62e449c55a2626418c47d2751c47c93a5e56449864c559770ea768d718e1e6459531c6162a38899274bc4ca6a0ed49c8fa4a25e49c6393307218c479612a64f471a2e1ae47c76a4625e25e5586b25627c124f32b61da4593f28e1da6388391322e474b097b6a44749191724c32525064ace20e769252ec7193625e18e584ab11f4747994727e54c8b8bb1ae2a62fcb11720c75c48e9c68588f87d2162cc7d96728e54c4782248f31cc310b19235c9e94726a50c718a325649c899070e311e41c9d923354ef)
(k 9 30 0xbb054ced2f22dce70bf4fca78a2a962bc4bc930af45c27c9f97627a1ac5c9350e73cc4c8ad49c1ad2b0584c945c50ce727e34d3309f27e39cc744c1aa17231c711a22bad49790f34fc598aea2e8989a8c7256474b69436d43b4d32b22651f2922aea382b2a2ace514578c33449593b0f322c4d9433b413e79ab61e64fc95895a8a2dc5895920459d4713223e738bca4a1a28e8514899764ecb98b925e60cba95d45c4d4c908e9a213e47d2711f0ea3b89d1024945a517116264589aa1da1724753558427c8993b11f2ec9582ea2e998689431434cd4b12552457c939494f4126a589797e4ec8993322e274c741c1764acad93526651ca485ba9e47d1738c11f45c6a5232a660cad8ad2ac2e92b26634c6385d95e35c5c8b516626c4c93b11f27c4aca316e2fc359471867786483988baa63b49f05a55d44c2a62c9ce35c928bf23e598738b0a2e1c48504faa623c8b056992638a993511731c648c58a347c9791222654cb0a7e18e23ca98a99da4d4418c92464bc2ba5595f25e66ca3b2658492ab2156bc84f8e71ae31c8394324aa481647322e4bc5f88527a2a64487692251c47cc72f26889791329a47c639de0ef0ef3255d28e48c418bf38c1132249e9533249a8daaf2102518b50a32ccb0828cc94ec4e8b11133b42249916152428cbfab22c26888b9e6a5876871a961aea9863ac28e83b4448e65e4978bf27e31c7795928e296428c936ea28ae84498e4d431c738b128ab693d13d45c929530bf2a6a48bc89d584474e316717e1169e96d1ae18e8391f2d63cc5ad250b7584a29929381da2793e3bc4bcc309f6dcd69353364f45b85fc63a4e5f8778d61de2b4852e42fc275170b11da324b30c93bc3bcab0ab146449250ab51c28cb90b32b427cc30853443451d2ed0b))
(k 9 25 0xab27ca68bf25e4dc7994b2f2574938a1a0e3540ed24e4f83a4cca689112656c44afe46c49d551354ac42c634ada9664c8da3a24e7d885a7a2b639cbc8f327a4750f076a1e5544997909a4f4778769861066a8b91224ac3b54d0659322ac24a3a26644a061e643c9a8ada4e24e2389b31a1348eb4a2163b5470c191732e6bcc68408ab25623c7195513c9b9573b4b6857a8e24e1662a6c18e33b4b696b18622eae831a6a23c38d4b0e6588769832b61d455a0e246bc8aca8a16645ca595d15631cb68c34f43b47185622e50d3309ea0e8d8879de0f354c27d452864dc499071de46c6185c48baa60452058b32a46c9b87323c6b813c8f1ce4483a8ad2f2638ab8478ea2da5f9c62f616d2c45d35a0e69a99523a48c2c4891460882ad3d14635c5f88b92a0ea918251361f42686391227c45c6b95d26e40c518bf26638c55845ada30cb10b411e558951222c4494e71466a841cabb1a5b44746b5842fc598c707d2ac2cd5d0567682fc8118e4fc2b9790b15149e8751123bcbd8a2a4618e8d85ecb335431d610ab17e7187688941d8342cc906a8a71e44a8910d21f4568ab2f24d4448751072c4216878d128e4ad8b05650714e48c6b96d584a795b25639883a4e38c7787690b1ae4d4448e714e2b4588ab1aa41c77a8a1944e8b91593ecbb)))))
(br 180
(br 128
(br 142
(k 8 19 0x9f8aaa4e524738bb2b212754cbd15e38c5d93b17e5bd3f13b27c3e91317547d6b16b18e2eaa9a062a629ca49031c632449cab21434c1e48294e2288d88fad6c6846d3123e4ac4f93b1e629a8195527a49c4ac9b9ce19227c589531c646d3f2b22aa564798bd1153311f25611f31c731762dca48e711f40c8391b30c0796645f903164548cca7a5f41924293f52431ce308546c10a54c9da223ccab91b152598ba85a06915a5487d58452481b1a24e31c9f8ad1272a48d955114ed)
(k 9 34 0x27e1da2ba14e819571624ccb393b42cb0831d652765f481992554a282be98a165d487957286585492a61f46886396129e41c4e9432aa54d8923e2162f49f1536552710b2c243cb393328a274839372a6a38c30bd05946942d3d28e59caf8a330a2caa981169ea16174caa92216575a11671da598ae95f28ec48b297e17a68a360f313a23c6394b21e8594314e624b38c32a6344999071da73879ab21e695839c514450895744e879564195492361f454a3202853711e50c51d3f4f45f8b32be47cb38859a528657d452aa0f34c442d494ed1b2ea3446595920655ca98e72964ad7104651b2565890323e18d42d0f11b1a45789f0ea31ca38ed1a22f54d08b13e1f4a38e71714ac818c71a247d1305e8c715627c5996749c9593b08a54c2c47389f232236599a11194ac1628c96e3422e845895a3664a8a5c455ca190727a53d5913353431c31cbd16627ca38af17e2a62fc5e89f4cca68e730a564b89da0534ccac83255322c5e5472c223651c49aaa1cea697144c28a959861454ac8d93b2d65650f14318698a0a18e50cafaba3b451d1b1a628c22c9f1622f48c84f9862bc5b8a5aea5f43e98d04398e5b44d8b723222d6f13f35d4d1760b24e8a695638c39c64aa629a3c88fa762e2b2895a1e49c5742cc5ea664eca389994b14760c2f53b2ea938e316743ca6867c93ace8d8639431a61f446d2b595490631421e4648c316e275550af94b13f2c4a99710435641f4c91714ac31cbd1712ce6b93b18613a2fcf30c72162169fa3e1332fc2fd2717a558a357427eacb3a1ce47d8d17117a2ad751751e450c9f9491da1f4b89895942dc31d0b38c2c46494933e4acc187931a5f461a3643c274b8876a921e4648c30fa2f5554c43b4332428ed1e46188d97a2ac4e95534511))
(br 136
(br 147
(br 118
(k 8 29 0x27d7f5248594d0fa28c508aa90e13e488290670f2214488a123638c4595a4ec6a8b70721a644c8d8e31aa13a2dd551132a69f8910fa20c508b222ed686a89213f524baa8e08527c6a84d05219c4d85934427cf307d2ac54c524328593448b89b07f174de87d23621423c391c66947993217e2158509f0bf93e20a594ad2fa348d5226244588e31462ac798d10faa084f9051564ec8ba4a1132aa38c790d25d8a393b34a878ba89934a5e8568a316e2c44c8a11566451d)
(k 9 30 0x8f0ab42c0d21742284a5745687d10b23d650ab2ca8f85385331c11e5b8d604a97eb28852ce3548990546c1923bc659331aa1c94925631c8b9c6179226558c910a268bd1312f2344284a30b2192a491913204f8d224468a265242657912a2268c8899c629c13e858bd2aab387388328e4cc5d9920c947c718d104aaf28597e1c665aba0ab31c4f87d142174c889a9326f4688f32324ac8b8d559435412a648ad1ce2ad5d0aa164524a323214e958858ab47c5544a93245c264d117aa58488a11e43243c89a8e32d64fc958d122e2f5a51413542fda10e32325346a8d144c27d670944d45d9a541439c558570410f26387193218e959173424142acbb1a2354851d42f242c9894f694478c92660c48c94d1350ef1c6ba8245751745bd4717535445c755245684511f10646c358e31161d421c3a8ce4a8a48fa3bc6922e0b41c92b1c6354c893114619c2084908a5545e8ad09a324458798d529255442c64a7e51c9992b11b1568b8159c62f475069132554a49311f40ca558e30ab1d5195741221f4c8aba1acde9651962b42485d0f204a5e89b2661144f8ae92a22c0d08caba1a4148ab08a1745187917a5d85391f11b1aa23c7d0954cc5184f8f21d42acbd15428c21c3e9920c65584a9361547783e9225d41c82447d26623c4185d0ea22d1913e2f43d2c44fc59823e798b74d44d57933a554d4887a4a4c8558fa0d22ccbe91620a2644581e8ab2ec71a2e1767782cc4ca6a1c6aa96529e0694d41e916059af29a9552da244268557641de9aa622629589987245cd49620bb39c558b71c647cd68b1464266348e716e38c9298e0d24c48593329e27c51941162284d50f32664a865873a662ec3b8599aa41c778c715f22e654ba97d18e254518bb1aa20c9f0d54642fc4f8b234c538588bf38c2fc9a8b317628cab5241ce1ce4f8f30ce4c84b1360844a8871aa0f45d8a13449d))
(br 165
(k 9 28 0x1b31c30c3110e1dc3e9172322fa29e42c9998e29e6a847aa616e71831d4f27e132b8b2251c47ca78ee28e4cd1712630cc729e6447690f1e65548e8a7a5656c31d471c60d90a10a262769491745242283549d29e429de10a44c76b1a29e4cc9596223e4ccb891959438ccb0b31c645c588c89de9a87d88529245c26a859191e69981ea3a1462148b94930c53842a3e0b10f5590f2264950e71da27421cd513232cb2849156688488c92f44fc68862d3345c2b52523a22e9590f0559a28f85b88c93a4a8be9250c314e8f9353bc47c4cd171de4d45d149075324bd0a393a43c8e94f1da4cc3b8a72324acd504aade3b4cb0d517a414438450ba15a2844e8ed28e5542e83111f5c48e94926a348348ca13a2481d4c92542823a89d11f216989252ca475590530ab42c9d88722e164769222168c85e9962325398e10b5bcae87f14330cb38ed1f64cc4991f165322d38a71671261dcb2a1e34ea788f97e1de2dcab0c332ce30ac5fca79910bd06c3450f15d5c48b93f26a5547992b19f51c5d48b93f5942ca718638ea23ec5871afa338898e325641c7791717b51d5300d96512a638718e71d44c88b91f24a5586615618eb28ba0d221e9292b1c64648b9aa3224d88591f2322544d8f321e21e9a90722e4acb10c71c68e84c51f14947454d2521e50c4953f2ca2648b9da26247ca38bd22e4ad8d0e332c4f06195a12a8e95331a18e45ca193f3243b49fa9223e45cfb09322e4750713327e41d3504d1dc47d550953cc4d4999a220e2a673a5616e12a13cc72f42f4859052fa54c5b8d504d324ef05e4c942c4992b38c73)
(br 135
(k 7 15 0x9dade2569291d1994c40f2989a224a4c5a50bf5244753f1492c4534aa97a11d4c4950b14d41f44c92b26a464a309aa8e8285649d12a2c460d350b12fc30ce311926a534a992510e8b88513f47427e355594ac0d23555b41413e928d13b41d4498b147cbb)
(br 141
(k 8 25 0xa69492860ef1cc6395f4ec0e64aa662665f899a0a25689831ce74742be1a639c22eb58aa18d6f33e2dc778b3a1607ac28e65e4a386ba3a095351352da54ca79470ef2864d55525632c769056942cea687791728e3444a9132324e9054fd130ee29c5089312221c594bf0fe0a44a84900e9664d41992b1a22f44a96d1de332898e651c45ccb10b28c4d50511707335ca38e717e32c990ef0519ae2b59119641463a322564fc8b9051da51c0f4cb26c1ae9994d2aa31c739471c647c958ef3244d47388b8e323e39c730c5a66658569da5dca3ace04d23e8588b9c632c438bf2262647690528e4d44f05fa92c28588b72323cc4e97f2e24aca19310d728c4289520a44caa89953d5d)
(k 9 30 0x1491055344d9595bc2148faaa1daba8aa94956c27463afa1313b5531253548c898a1618534a2642290a8e85f9134d44d4b107759442cb888fab22fe5895f12a5f431cc90c95248284fa2635c798fb15941c26c4f1aa2768b9471993169589a94d2644c55309d4942de8fa32ae8648619621e479943226226d285b9da1aaac88ba3254c6b84e9de28641d0b0ed23c56489a3e22657cfb1432a641cc591d1de44cbf2ec27c44c92a1654cc19053224644d87d0ee1e45fa7e136b39530d618e2e8f312630c4c88c9562ba82831d5934431c6891e14e3b8649531ae598354754ac2825f8a715a54c958a108215a92827d5d4c44d86b2740741c8ae8ab2648e85d0f2c885651945c42d490c713a4a90a0d21d448aca07527d3518b1366585e91929255ca78bf0f326c44d0b10b41c8f8958a9a2e1e69f8c91192ac4656d0c747c838c89ae22e54c9d90524a564a78e720e6a8a98f319285aba10b31c464ab72447c35ce71863cc31d2b50c47c5adb715647457c9d1e69a8b384d92a5648e93b30a5049294d02d524415b3186156858ac90b2f42fc6b8bca0a59c89a6a10a39c4e9970c623c8994f5b42f48bb1a17e13a9a8ee30a5fcd10e731a3cc95a86b78e622e0ea639c616224cbf94f2864ec768f321630c4d8c90a19ce16c7990b1922c44d8a13365cc7d9910ae4f8ac95e2868386aa2652442c8f11947c354bd07335c54c9a8f32fc11e8b8bd2ac44c164b6ab2688e32ed33)))))
(br 152
(br 129
(k 7 21 0x22eae9752f4c68ef0c643c8c8558ef30c4648f1962b22ed250bf3249b8479c65e45943a8a114629cac85d28e1c6415791862549e887a3a23d0b0a993e10a244298cb1661f4a798e17e4d84f85923c4fcaf0c730ced047cab23a51d572a6464bf90f0c6664be90b26e58824ad394f2a62ec4793f28e41476a16a184f8a31a23b4a99371961a25f8c90bf0e66b82fcab2ec26e5394b5f449d3f0a743c579e613f5849990f23247c93)
(br 125
(k 6 20 0x951923b51b1c624c38d3f16e5ec4f96232260c7920a31a5156124a8b88d9464ecac94b11b4cc9b91f183049a2e9e9271a24fcbf9612b234cbd93b13e494a18a329252d0f)
(k 9 27 0x4d4768b2afe504ac89a9925c44fd551bd474a7899a5605e8931928b952664b89352566953d15723aa38999354ec4ad8d1271de62ca78c3282164499192f213a959992e24957513328e24ca788f17e266504bcaeaa2851d352762556112750c3b49ea961194ccf305d59cc8854a0a4dc9d94b3546acbd96726a52c9da7a05916262517276344a5aea2eaa486b07528c634790c95045d5710a327c584a5a3a2fcac91f0ab16e2f4688a11521e46198d266354ae8828bd0ed2fc508a48ea27cc90c95642f49398d14e574688ef1532ec5b946514b8a4a22e60ccd8c326634c7187195351c7385da6e59c3b51d13e3bc5f91f4fc5841d4d723a8c83f8bf9ae22ea299713f2dc5149f11d2fc514bb13762c14e8ba9e29e57c5193d13a5646896b2ba8f8538ab1665ac3c93f14f2dc9a89fa3e3244d845a6e939e60bf5245b97114952c7996527e4eca3a860a711f35c778b71cc3c84a88e3229382397e24e4d45d14516ea785c4bf4942fc5893f4741e4739da2be53c938d718e45c9f85f992b285f91d2144fcb88ada6a59c8b8648f36ac998a791f35c67c8fa762dc8ea7a8da1621606b9622fc53a361493248525614e2368585924a344ac9aa5ad6f11751c29242a8a46425468ac21a22f4618f316245d370d513d25468b4a10a55c79a3e19250cb58bf0a39de45d0b26a2f4519c622e4746347197a27a6a88ea0a17e3e885a4a24abc8859172ae22ea391b0a738c29c932c44d4a393e28a1628d92547c6895220a20a12657c418f32c453952344414c32921d49d03cd3520a2f48ea1626aa395b1964f4a792b1a247d4b14722e59c2f53d2864ac515492c228e648a491e2929b91f13522e718479ce3452712b29245c355351652f442d4528e4744758d2f22fc1f4b11251e66185f51715224c8ea7a1aa4f48b89b23a4dd571051aab085e9170d51f49e99224a5ac7793b2923448f13747c30ce32ed0f)))
(br 140
(k 9 33 0xbb514039414538b311e1aa778ab17e2c4799434cd5904b43c2ed61103524a68b793717231c8d94547c4cc8ba2609671882839cb113245cb0a662bc5f91b27e31cb293721e23617640cf347c2ec73a2635c6951d1891032c4d50d522e71a6a256524a690f0e747481899a6a2665d8f31ae1ce26679a3e49879881a3a4d4a1861a3e18ed296f24e46c7390511714ea296129a43c5d0898b0a2e43c8d94b26e50c4c8b356c2e96e1a50c73548eab20844746b10a5e4c69750aca6ab2806b0a26a548ac9de1e6828ac88a1ae3cc4cd055143551b14b08743c8294f332514548d74942dc8298d574a485244d2ca1d54d564c38852ba5acaf94b22659ca7840cbf1ce9b9171353bc6c53f3524cc3ccd532a2cea4835aea2b2c684dd1f2da24c8d93327ebf85150f53427c910b729a6b845d3527e4cd0513529640c418912b25ac87a4a16526ee09d131a5bc54a3a1353bc1750f10f514c693313b5fc5d51d11739c55d1f17f21e9f8328252a59126426a1e64e8b729a474995843cc5151b22e5d4d095f2d627652d5b16721ea189a9762364a8450ae9174d565143414b097f31a53ca6881a3ac488993726a40ca78bf23e26e2969a8c353426a194d70ba244ef05fa3a2444fa7e26ec6845d372662557f11f27e4d461a8626a3bd1b1b10ba5ecc499d30a524ca95f31a5f4a794d23a8789a93323a28aba96b0953cc40c43d3550c4d51b0a7266cc899a92d088795d2d66a4a29752fe46c2ec6ba666344d51d11f3cd912c50b)
(br 141
(k 6 13 0x10b094a921e13d6f56f29e6445bcb293d4943255d12517e21c7990a23a2ca9a86b11251c659613229384f53529c4d49d10f18e2165f8d538c474fb)
(br 160
(k 9 29 0xab8838bf4fc9b885a9238c565031034f4bd95310b2aea588399609bb16839033b4624e714710740cd52f227a2e6ab9471a759c71a661e623e8b893a16c988f95b36e5f4a39712964dca49795ac41c8bac222e4cd2b05e5072c22e444b0a52c688a5b120cc9b96b306a287190b50c2a6b593334e624b08ad35e4dc64cbb083a8eb387398e161296b3a2e37a818b396627a2ed1f10350c47d7115f4ad1313d0bb4d489883146c194f0fa52c9b857a062cc639cb17a534b89da16e71849d0327e514a59591321fd1f1531ac22e7191f3bc45cc310723e3bd3b10724e738719a61cea184e8214c919b40c5e94b67c52cef09d35c3bd450c71de27c8192713a3583b49f34433627d2722652cac8994d4274daae210e28cc342d250a9a2623e8b8a33ec2249f89f093022d994f4891aa2fc2249f14618e5687d3b22c81ac8515a1f4a685d0b2354c48d37245c47112568410347c6191232c6b87f1761dc458b724e27cc28a317e2cd352c203915a769c92e228c2688a1da2245b96f17626ca58a30e27249eab217e10a4f8af0bf27a5d84f9460f49b8449aa216498939c61da9f87d52404921c892f44c88390b27a2bc5b91f22645c0e8bf1664d4d48aba921925243d0d54fc9b8e32c51d09aa7e1ae3ed4b1134ac4ad4705947427e5c52526a2c4450bb26a4f4bd16f30a9d88baba13545c6a99d276214b697529a5ac7d94f2ca5e4b0a8a25613239c59a260e741cab94d1de8b8bf91e50c7da6610b26a5e45b9612de53ca18bd27ca58c71e622c494b328e40ced0859ae27c5692b0fe0a65d8a192b4cc4ad1708b132474798c71765b8bc93523a45d470859122e844d170b74f4fb0c726a51c458bc9e64f4a185fa062f4ed05910345d6549d05)
(k 8 33 0x29653c9f8e31122f45f89fa3a254d69652ba276a69922762e89d12627e589570c943c59c9dae221ea39911e611755c9d9932e23628e868a4a2e4c88e329a58440d4713a19249c8ea1e9a84fcc92f238cb28a713a5c57507698327692885ae2a1841d1d31a51ca19712065d53708ba6a5d4bea8a2863065c4bf26ed0859426c5c89d14ea5a164d45885d1262ac6194d28e3cc8ba661929588793f2d6514779171ae5c4a695b01acc952cb58d714e41c778c322e51c38d0f2ba5145ada127e124a6a1616159d370c915634c9a8e722e1744994d4cc7992b16240d3d045d2549cbd94d0d6574b694712527c45cc314b24ca29331a650cfb)))))))
(br 174
(br 128
(br 136
(k 8 29 0x50cc716f34e62c5e8a729e8595703fabe42c439892ae51caaa3e26c4c899a0e4ec9a869d3320e2668f93b2ac52c6498954c6b8a989aa3e50c8992b29a22d190ab292918b704ace70e71cc2d4b731c898d727641c39c5355947c2be76949162478f317a262a98798caa166489a92b2965549908f2a624c5e95529235d234fc254838d117a2ac348b12262645645d8c713634cad9771865fcb79494ac1ce5ed5f1a62f44d8c321656cc795729e2ac5351352c464639ae4ec50d2316ebe84c8af85ea764ac998f30bf51d491491492aca30c91491d45e89f1322dc2c8f30724a863aea1569185249d5542caa49431467249a8f333248cb5a621355e4c4aa62468c854d3544c15632535414be96f29e4c92b2665fca593b246594858e71da0e4558d116a2b45086910a254c48c7262c8a4e0cb5241ccb30af992638c30d726430c4ca5647c30c91a3213268a3614f2dc8594729a4c491933186464e3)
(k 9 32 0x192918d70a952c33957186152799732be152828cf9ce4dc4fc9bae20c727e8d9712be2f2a59911ce2e231d131a2a2891a0614b1924149ba6a83848c1f5131061d4488e34d42265498e2cc6851b1055c46890355442c89089a8a9585e4a9183324b3a3e1662c2b98bd1622fcb595f2aa13e1e6bca0a9394b18617949d2309d1568f8828bea9650ca6957624624266b0b3251caf94d2ae224a194f39a5944a94b54c47cc909193a818539052c241c7307732a28cbeae217e71824682b32224b28b12ce52d374d49591b35239c99133047d37156ca94d28639ca29531034ac1dca989638c5ac9b96e25647cc714f52c4dca34d43cd7f564a480c5b52b2a366bd371965ac599552765d4a19611ae41ca495f29640c35e7699107244c5b94720a938e726a226998838b717e2ac618bd26a4eca48c95644cc324ed20a2f47988594e284ac94316e24c618e748d3d11f0bf4dc29d1b16e53449d3f18e2462ce8d9ae162324acaa617d26e8d9232ca0bd1629392a28c31d1f0a323ea689197e286aca1626e31cc30b12b24ac9387511f324768cb2ae524a19ce9886185f8d72fa44c4794929a46c990992ac4d4b72561329f8a68ab2fa5fc32a9fab228c4796528a738739952465344fc819ae38c558b710b4dc5f8cb29646c518919e62b2bf96514526a9589a91f30cb1085a7e0bf38d351ce30ca28be8e34cc2a4f30d740c4ccb31374ac39ca315647c42ca98c346cc913312a52cc70bf93f39c99899a86324618ab2c213f2dca78ab14e585371372fc50cbc8b33cc2fd2313717e8d89b9ae28c2ad4b41450c7984caa65ac5b93f49d19))
(br 136
(br 147
(k 9 23 0x5bd4d1462fe858a1664538b717a3b41d4ab14d1623b4912366945354712b38cb69552c47394313b2fc778769a62cc27c5f8a32ec6b85f5331de5548f0419ce0d2998b331c27c6b8b31a22466a8bf93251d0b0d08993b4738459621486a94746c29c7789921631ce313330630e2ccbf0bb5cc918d31c628e6a94b0b3246438ed146558194b125e16a778ab20e27cd08c72f41565bc3f8952765f9da60ca58ab2464ac9795a35c778d09661da42c6bb3228c27c6a9761da7187697a46c595242dc339171221564f9332163446b8bd2d65053510b0ab524525411763b42ad1f11b5542cd4d0ed26698885b121329d8a11352dcf30e30c714d27ced0b7624538a59e628c3b473a3e1413224d599166354929554141224f8bf1a23bc5688310a5d8478b323e3cc5093b24a28c979472ac3cc27d4d26a1ce598cc8b34145b8e30ed31c77af25c84594b07517e0a6999055e4c484d5792ca6247d045935156bc8a7ada27c95838d35554b103a84f962858c728e18e3bce30d52ed490b11662f44f91f0da674da8853925d498a8216226638c3688518e52c4cc7d5245d859142414daa2e0a987228caa89f5e4b589b11f2844d51b24a52499324324162324b7a569999b1de46c63899aa64bc918870b12b65582cd33494414a71162dc324325172562cce304792b192998c735c45c6b91f3cd19)
(br 141
(k 8 23 0x1492161568c8b50c353473828a3e232718a49aa25e53cc9464618a30c7186438e317a2c48b88f1472fc2e4ef09b3cc2e49596e2922928591f20a4f42c9ae5c442c8c8b71de26c188488bd48c829921e8798c316e45c7391f16a25482873a264c8a494f13d246429311622d5550b2a329a842cd72e238c5688294d4ac276af97916e5c482a8e1e68f891aaa216988588269c642c61965324524644b1264644aa8afa16c2851d794d42be958269de31c5989b29238d1913c4cc739191321fc538e303d4f4cb077917524ad9652be38c325351894ac2da6b92b4bca98b690b26a4149915f47c5249997920a6cd4d0859de3cd3b11f15f29c5f8772562dd4f0c925e1f69eae20c927a7792b28635c7391f20a2c45b56f3163449f95f2fe53d550931ce8984bcb714935c38cbf0b745c3b8e723e98853d1f0c32cc77877a162dc898e3464730a317a2c46990b10e4bc989171792dced)
(br 153
(k 9 29 0xe725624cbf90729e354918c30d32462fd1f1674645e8afa2e18e2852f0e722e7988988289506647c3493e1ac0ed1e69f93e5f854c9f3442ad490ab2d46b85697f23c13e558d7119524a398e38c0725a93d20a5c8a49aa15631c4652b28e35c71a9e10553ca086b09a6484f4951ce2fc68a46428858bf29e4bc8f96209f16f45c598670c331d191531a445cab17a16216531c4f9266488c95950c1928588b9366a82749b2162f442cd51562de5fa920aa8f831d911aa9a8688c31262f46b94934c39c0bcc711e2fc3a972131214a48bf11e5fc27cf3122768e30f42c4245532643554935c2c4670ee11e498afa2e2925384897525e724ca96724a1dd191da17d1aa1dc478a725e5997f27425e59a960b145cc31490c927658a7a14f22e95a0a2326589e9311ce5588ca3e19242d071c615f254859192822b43498e322464b90538f3162274b789b18635d2b11e3ec8384acb947c66d2f1c635825658a3222e27c7727e41ca190b0c36545588f25eac8cd9071ce31c7188c95a8988391f24a59c6392f2462b4cd8d731a324718b32fc731312f2324a18b113157c358bf2160ee50c619072465bc7993529e42c8b8b11173542c5831920ee9e84e97e2ace71c613e41c8f0bf226564718c947c1626a91935cbb)
(br 165
(br 39
(k 8 22 0x1a62ca51ca09da56c4ace308562451d2526a262538a095a28e29c9aaf226a624bc92228e58955123256a48baa56a694f2da60cb2979276244568bf2b6624aa8a726ab88be9e62b2354a4a160ed29247c82a564ecbc95512a2f4588f326a3ec8b90b05948c989714f41562843f9de32cb28bf12639c838568832be2ac5f91f20e6389a92553c16e6a962162a091707f3ec4c8988919c61de8fb1626220e858e354c17a3e8fb13245c9b3242dc59c4c9772be53c8f8c732431d6514e4d48993f22e3cd19)
(k 9 25 0x1322462fcc91234bc29a718e70fa3551f0e724c2e430d3d27451d591172568c89897b1aa1f46894d2821a4c484d11f5648c8f329e4fc9ea1620a2fc4389929c0c742d4d2d416e4c9313b405e7683f17253c478bf1922469e9250312462f4e309347c2c5350488670fa7194f16a2b24e8daa7a7789794129e724c48d526a1363e9233222d45e8d134e858a984acef38d190f43247693d1863cc6a8bd02d57f42c7d98e2c4c59651234ac3b5171cea48cb04e96e324559530b145c8382e52b0b94fca38c94f43bc6489942c2b424cc914e264aa9132465948b8b923c4c4bf0644ef12a5b8b91962cc3bcbf29e524b38a738c29c498c928619c8590710e38c5f8e747ca0a8e38cbc871a9220c558c8a4a2fc4889595a5c4799550994d445c5b8a14f43bcbda621ce5948b92b16547cd39313242cc858bf12a38c8f89e8ee256408d11e6a785b88f14639c768bf48c274cb1fc25659ce34644f48585c9494ac42cc914f38c1865c91921652471aca22e5054710b5c43b4739961ce2f24bc8994112a26c5396d51d5931c2b13d14914129254cb2a7a9592f0c32b49d94d1920c93bcb28fb22653c9e9c6256ad89ea4a28238d351490c91ad3117d1c6324b10635c44f4649e61de2cc738d10c931c6dd3510629c438648d23cc9191342c1c64949585b8ea778ab2a657cb293f1ce41c798919da45c990ad0994ad1f18b21631c4e8a717244c9f871a563cca99174641e641d8d2ca3bc8c93b24a60cbc90b56473))
(k 8 21 0x4d4b91de50c588cd97f0c955479af223eb88bc94e57c4f4d30b15343245889d16a32d470798e71628f95529a324a99322623546391f13a44cc894d2468589e9993b45fc648af9723b4aa9471624c5411412cc6994329e4f50b1765547d93b0ed4ac7984e90b48c1a6ca97225e8b89ea4a1dc62c92a8ea48cd9913065acaf90b0ef256918c195f246a088593213222c859e654cbe84ad410a14f4ed11f4ec4f4a997f4bc57d170b7b2a50c7d8951625f46a8492a64ac2fcbb05db2a9ea6226227c76891a8ea4ab225e23e4c4a6afe56c5c90522e23e4e91324a4d491861a5635d19)))))
(br 131
(k 7 30 0x768aaa4e768631a22ecb389793d354225054d46d49327639c8b882a8a20a4f55b1271432e51315b2ded4844ced23e9f89e895a3eac850d1315317281a8e1133b54b0bf15944cbe93b22e99821c519030c69a89b1de2dc99292a08a7059d352261f49d93f2662ce6484cac24f463864a6e525410d723c4d5590c349444cd114250c4fd1f17d2a50b13b5e48d895)
(br 140
(k 9 30 0x27cc906d09bab25fc2ed4128a24ca1a6682882a9a20a4c86495a1de8f85598e26673881a6a46c13757ca789327e49c648ef2924c4a0a6647d2b0bf20a6b89927cb140c5c89313729ca69491522cc9585593545c27c8b2c22bea994b2f25f4a291b11f14e93899997126584a291b2966b84f9ce1fcf30f34bc1ce494b5a0a3bcc492f2a6534919351e689850d0524a4c4a796e26a20a55cb58811325d44992f29250ca0853afe2b49589a9e6585330c931c6b8b72364c48fade2267185898d1432ae2be8d9030c9654438caa5e1c68b8ca9ce192638960b72c53f0a289630c539a92ae494649761562dc8d8a71432044e94f13e514f30e320628a20ad49ae0f34dcbf2363827794f11726646c4a9591c656d9129644c45d611574fd531371e618c3f89515230c5891b0bb3bc3bd570bf4bc4989f10e1925b88f9ce518519051375645655729a21c898c4a962927785fa822b29785f94d22e5486484f97e2544391331c2d6a6a3e39c176588989ce30c71848aae58489a7e2824c44fd371e635cb70589923bd1b5fd0b)
(br 188
(k 8 33 0xd684fd0b1714d4c68ad18e4bc3554909f3b446c7510b164525250912be67ce729652431c48afa306998a942c42c49c6bafa584a597317627885a7a1f61c8859861ce26c938f32927689393e5d42cec193b23e9294d0d755cd7992988a58bf1464f45891f2be51cef131564192524ab95f17d134778870ea322a9a163cca38ed23e10b4c53d27e26aaca4623e4cca2927312144a3961102688779122e41d49914b12f48c6197d1313bc438d70d758442cc71314f46a88914918e23c938a71ae4fc6a93d10e928b913257ca3a0655489905)
(br 92
(k 7 28 0x47c9f15a66cbf94724e6245d89318e1fc478e716e6a44145d89d1e62dc77a2ea692f2ae34ca19d90bf624458c71de3448b84f95616e9e8ad0ab2ec5a92312f47cac88f8e717e7989909f16e6aa262564ccfb0ef186354e3292a091b)
(br 141
(k 7 27 0x6a52f24e3bc63a9225eb28b70ef48c4bca795316e61cca961324524bf055962325b50d5274769350919929e8102c39ce4bc27e73ad6e4a6234429264a4a2625fc6188b14e21c519a12c23b4a68b728a49c92a6e51c324324e311729cd09772fa3b49995f2c231ca991f0598d74c48f8c7534689473ec0d704d0916a4c90c92c44e8519aa4f46a49bb920d72c54d0be8d75259917d3b5311a24d43b56142ca3955256b388931244c82899)
(br 76
(k 6 20 0x44d131de9a949105564c68a0ade22eb2889a8e2dc2c58911f48c47d7113524c4bce32c2494688a7044d9919256c778d123e0f36648fa7e50ca4a82292a5889a66137504b8a8a11723ea0ab2858ed)
(k 9 34 0xaa893a0a4ecad92b1ae5d4a18c72245f882a96344d492326e594999490a199b2d6524bf8c9276a0889a564bc91ab214b52468893a6a54ca191329a564505451494dc35d231051235253342c24ec4a3e2262966493b2ea4dc7dae210544c8f9174fc28c9795f22e5ccad8b31962d68994b20a4f49b863a86296c8844b369a8a3ab21764152b0ef48c47cf30ef6a4a4a8253445d2500499b2aa6a4898a99e6a097e1124789191f3125c45a8fb2a645c929ae34453a060324d542c7995326a8b8bf05f83e8f33242ccd51da20c3b4d342c2ed2326a54c65820491a922ecb5953296a69432aa9381465b8c71de48cc9286634cc9551767182dcb155c30c8ba7a22e10b45d2726a5349ea8a21613708bafe595272c4639972962ea35a924fc524ef2be34c9e8cb2ae2fca1a6605952f2d693a16634a993b29a5149f93317e274b89353329289291728a49d1f12f4ac4fc998d524650c928772ae4ad5905fa164bc2ad1f24e22ebe88b9c62166384f97a1232fc42ce32a612742cc72b226c7988f8c745c42d8d32429c8b8ee1c629c45c5da164948f91e1921929b9ae12f14e35c1daa6a4e52d0b2a64ac54d230588d245d3524a2f5990c925e524aa89f25649cad93d3bc3254340d310216a0a7a514d094929a40cc90d624c538519da2169a89eb126646889d22641561064aca5ac5f9233225645388729a0b7534aa9710a75f45c53d085a5e32458aca14e45d250c96344f54b13f0ee59c3595717e6b4a68a30c952c9393d47c9a892ab229a52c6a9591de6d4c68a11c64ec9e8bf1264948fa6600e51716e22c3ea16588bf2964949d1534ac2ac5e92f26a354aa92b1e62ca64885ab224e5185f9c612f42d1f2ae91a62624898891da414a9)))))))))
(br 162
(br 128
(k 9 30 0x6d4569622fd0b23e8c8ab20e2dc349612264dca385e4b149c5351b14f2929587392b4c44ed7f0a91326a4ac9334bc21e7393326e41c8f8bb23627cc318e34412f49c458c32febc92b1262322585b9621325989394758449d3f26217e5651f14746ca69e62629e823698a1644c4bd3502c5356ad1f18e34571093b062161569388f9e62c28991652cac80ce1c8a69988d8bf0965348784791b42c991350b32652f0e711e4f89a9132324bca798e2a6618a98e75fc59431c9f81a9e873873a669599225660caf93b26e644a394d09f4bc8f88513d0854bd590c88794d4398bb2921f4be94d352664429a223e63887841d2734abc9b528e26a9597d29a47cc884d352214a90d0a7ab08096c99612d655ca79473525249f9b72de2ec5fb5644ca9ae210b49d31095b5231c4c8d124e0c94f59946c2b28999924e5244c89f2f247ca6afe7685482dc4992f1ce2ec5389d16627d35156232619e613e2a8ad1491a43cd3127a43c8d8ee15b226a988b29e2644f854a0e4fc4493d11b4dc9d8c30e725e30ca1a562d618e54899464665a10c91375c56113720e4cd5903ca4e26630d191b324e35c991922d66389392f2be4fd9904ea4e2b561112232ac93714f4acb8a6a1324fcc69912c2594978b594f16255d0b0b0a16538b0a0e27e8d854a56226b883b98629a4aca18d728e27e8d90725e1328994f08f30cb8aa61929e92a26a98824e9a9524fc4d49919214e9892b12753c5e4c31375844495943d05)
(br 140
(k 8 27 0x739122ac658b31ae4c45688113e25444c9d0c92ec20c9993513338cb129639d172f222eb28c3077a2e31a1ce958c919927c4c8bf1de99899a6a2dc6b88b4144cc9a86a98e3bcc18ab08749c4d4548812964ac43d5724a8b89930a35ca710f26646cc29414ec0bf2dcc914e39c4f96515a35d2313322e4acf30798a9a4e13e639232c21f5331162d4928c331a2dc5fcef29a1022d682a2e35c45d0f7041dcb38aca563bd1f0e35243bc6b8e713a5946393f22e4d45944ec8d9333cc6388b9de2860438b1644432a44296b03e96f2c44e96526ad08c2a825ec828799252ae4eca1b262465d9ae4fd5302196213e5d85d32645d9b13324a50c8f8e763435caf8829590ef2ec4ab561ce5f8afa2e4dc8f8c727e22e9a8a9b261a935c82ade44dc10999dea5854c5d2c252d0f04d21e2ca8285693a31cb914f13345caf91b24666c0f92512a4dc778b90a98ba8782ea3e21e9f8c72250b)
(br 152
(k 9 34 0x414588689260ca2561624f5170da1acb897a29a2567992f4140a49d0292ec45ce314d47c20a53af21e61628b8b71565e4ec8fa1628d90545c42ce32f25c46997323e50c7991b24620a4bc8daa62ea95822e5e5a943c7d30e53d6506d10529d35058a2e48c9e91b2865848fa663449295220a618589050ee5fc9e92525e48c56cb588b84aa0a2b406658971156284979051065e9352c20f329d791161624149d0d714e5853d42c3e8d124a548e302f4589250fa39c4fb6e1a48f95b0da20ce28b729a23e39c771a254842ca94d4afa1ecc849c41497a2e48c598e323e3bc1141145e90545c2988b10b21e34832aea20cb113a1debc80b53d6c443c2c4bd1f42a68598e10526d2b2a46188581c98622c29cb10b145c5ea6a2d468b120b12a4063096588a71ce0741a84d24a2ac3e8810b1274a90dad48d4b824d45695504230c6889216b4142f4bb23e38c4e935012084618811642e814f54c2f52722e5885eaca8584bcb12ac54c9303e9625d85893a10a61a922ca1528290f23617461897a92534fb13d1621768294d13d5e48d8829174cc43ce326a312a392509547c108548a992a4148789ea8e1241a45893a12a10845ca94bd0b058a2e2e9aa0bb1e65c5492fe4f48d95520a4aced2822ea584a784f517061a7a87ae217e7187197a1c67d9b1091a0a4fd790e30bd45c4aa360bf2a51f24a1c6a4882a6617a24e2dc2dcc7414739432f217a8d92523e524a58bf3b4a081c8ab21e61c8f877a464bc43d171e657c5c44081c9522ca4a8d59654f42846b09b2ec3393713c27a8b92324e4cc35a0a23e26c930a99da4bc3b441a7a2924a86b24a4ccbd0bb296296a98c4a4e0e4255051832a408cad2c44bc799655050b0588c342c42ced28e38c48d2b12f47c22d1b12745c49c830a90e442c549262a6a58774d4c9)
(k 9 28 0x2262cc3b4d110b31ca68d70c72a6649230bb3544c8e31272168f893a56192355171471a238ca69de1560f349c8916659c5f845992116ac8930bf22e25e8f85fa0e5c85c95a16749cb13268995f2ae56c9b9612665bcb38bb02545c2e91f51c45c2ec5f88b1c659c598ad1628f8e610b29e9394754c52caf92f22e6b84591711f3cd231272263cc638d12962cca78ef25e23e5c8c94ad350ad26a09f1569a9991e623e56844d35324565671621166b97f0656a4aa89b1f644842d99594bd08593f1f64dd9912656ca596f0932ec4ccb309f31cac8d709993525ecc8ef2da5bd2b2ca0896645555945c26a4492725e134409652665e8b99672c253c6b96509f4ac1c9552b64c85e895932204b10bd24e5954741414b4d4d0885a4650cb08ef324b288b9ae1dc5c99120e5fc644f32aa4ace0a920a58e72b257cd597d42c358ef256684c920e5489a97d32241cd088546c2be4ec7988f2c2648649da878978bf0253264d4c495f44cba9651255244a9a51232c442d1b10b2a442d591a21ab4d47d8950ba2c45da1e1c6a59055c410e648e71aa274539072b22f53d))))
(br 147
(br 140
(k 7 27 0x202978ef11659495a2269c35cf33124ecd09872be21c3ccb523e5e4b583bd111aa2227189da5622423e589e6a0835471962a68c2839cb319631c448ef1c6a493127e53ca694b45c06a95327d332028891f1e6538a0888a668e85048b9c65b88091d5842fe4ac4f8f31cea0a2622e5e44e88949422e558d50531525886b09d56cd493b23a5f453895a4a174918c92da21c5b88b2c253505)
(br 136
(k 8 30 0x42c4ac7f1c613f2e5471aa3cc6b8c906d6845e49d3cc8f92f26659cd097d1aa13e7689991f4ac54d4717f31c01455b923bc8b8a397f26659c9591f6142e4558d538c6b83f992a08bc8369daaa8738c92542ce54c779055e4648f31c64acaa8d51e41e6bca62262644a71a926258876876a5656c8f8ef22e29c588952cac48b2a022f41565882c4c91ae8589d1174ac1555b0c9624358479da13331d012da18e718639735e45c8b69e6554a3885899987246808f32e616695876aaa1aea38539c613e2ac1fcd12fd5317d28217aa989d1da5e41b50130e14c51d3b14634c438bf90156c51d550d34ac31c838d127e858409e614e71ade26613e538589663cc5e92b1960b34cc418a317e28eb79ae19564d790c1a022f45398e14e6984ea4a2a625ebf94b0bd55428d2b0a73cced0a70ae31ce31231ce2b69f87398e2464a96508334479a16c5823c5f87d1ae2ccb13bd490e31923551d)
(k 9 31 0xa093d324bc89d32a1c1524b588716e45d650c926482a4a2a6798b127e858fb10522e4f5331aa624aa8a724610529c51c1c68ba4640c9b96227a5ac6396727e5b8819e60b72c44cd0516a5049d1035e44152511739c2f4978a49aa2ca7985e9c652ca08979171e65ac549621aa5044892f1e69e88b8bda7a25e9f8a317e5ac38cc724a14c819921625048293a85a62098a8ea49a20d1192a493f2a66842fd03132704c890535232cb592b1aa50cb68f331248caa9da13d42d1f08f60cad933152704ca96526e6a45050b20a5b49e9a12c2648d11254ac5391f162354799553128389889ba162167190713a25e63961131554828d125654c4c91f40413e0812c51716e31c8f86b2aa4ac64858a06292718559de0852a4bca0a988991a2a6841c2650328e4cc26881a7a4dcb09052a62fd4127e45c3c92516238c1dacc9052b652c9d8592da51cb795f2aa6249b92b18e4f48b92f27e2f4549c112a649653525351d13f14731c8192b3123cc9e8d12aa48c6a97215318e20c569371c6a093f1de3cc959173220ed5547792b66426492ac248c2e85cafa1e4336a08569022cc7792b312554c92da70428e768f32561e47791f2aa5b4c497a172a693d1413446a8951526a513)))
(br 165
(br 128
(k 8 23 0x64a3a63a562ac4750348c638c315640ca79052f447831d1f42c55cbf0ab29a79851ac21526883451d20a48ca68b3a165e55302c9c67684c8a735c4bc8f8c32664144bd532465e55513725e48c4bd2b52418e9590b1a20a14747990b5c4c497911e48c4e8a32a6524e70c91568388e967206624af9230e74ac1dc571e61a4478bf2a626e8390544c5348c9591592e6a98ab1a218ea4863afa22654c31d312464bc9589d39c2cc959c61a6aa8aa97941d1105491d29c2e28e9da2e29594f0c730c474b51473443c9111235253d)
(br 136
(k 9 33 0xb74ac204b11222caa396d2f23ccb88b8992504aa843a7a16e348589330c942c798e32aaa48699da0d6274d10b51e61aa488a11c65c8a48951025344c91f0c95c4aa84d89a216244930813448b891a6626638c5ba5618639c38cb717e42cca8ab28e4e8859e627a1e63c91f23221c5f9552f251ca70cca7a8e899a0a0c942c5d0a09a22acb391716e26c369912e22043c93d117524ed214324524ed2f41c6a395b1a247cc885d29e2d4ef26639c324c714724c31cb327e29c391315c441d490395544ccf311f45c54d1d0912f632c5a8694ac53431d0b1e64ac0e4559a618e8c8a492b5f431c4889a2328b86394214e4d8b709598e71aca1493bcbd0b323e0fe958e312b3bc79834a8e554216a497a1064c8409492ac479622664648591f179142a38689de2564a971082a5629c488f34c44656d10b1aaa48a49055549d0f31363bc3bd712f21e6a395523a2663ec619921de8b8858fb1625ba7a2ce2b2a693b22e6245e8792aa2641b53d29229297897af248c4ac6657b49466463a3a7685626216239c5397104d38c43917524a091d3120c32cc899171f6344958a71c69e8c59e622e4e8638ef09a25e7191756431c7189d46434459c718c74ac9293d47c4ac8b8b71de23c6493223e354998e32165c825e7189b32449949102274688a723e2c5791791621b4b894923aaa85b8a70d22fcc488127a504839910b72e4638790f35242cd0b1225e4ed1cc354a387182bd1f27e6186894e42d651195fc1a53111f4f43557129216f3bc71871ace54d7917927aaa84c917292489050a110b30c8393f1323ec9596522e6489f89f9263449192f2aa2165b92b22e7386491f1322b2718c72f4474559e615e2fc4ac7791f2548b88b9565545e8e71320d25b88f2c41644c881141624c68911255e4aa9492e23cc26468a3a48c5ed173b44f)
(k 9 32 0x8ea264148b95b13d2768f9a931a282bc8664811ae2f5491525e4828b928e9293708947c5e4b50c92647996d23a6243245e94317251cc48f32f29e89795f2ae2dcd49371e651c9f91f22e4756513d3446aa162f2a688b9492c442c51d0522e5949b95b09d47c95831d1d38c204b13823ccc694d56427a27a8f84d1623bca796125e274b2947292a0ae229caa89289b94e4f47191f1ce4fca487782757d20a9289312a1868185398e5348f85d04b0a947cd516a1de5e86497f2c4634d10b14742ce8fa7a28247d3f42c4752b1033ed3110511f48ca789327e23a415172262566a88b9922fc44ce311f35c9784489b962534b28d30b130c4a86493221c224589ae24c474a70bf962292539aa1055fc9d09916220c324bf14e47c5651d0c923c438932465587791f28c5fcb942c38c31c8ba1659c4bc9323e6455b026c499ad3326488e9522fe6b8929662544e96507d2ca30c5a89d31c518b942c9596e10b2fc318870fe4bc8291737e56c578a996e4ac899e68c823a7383598e17a4fd051e620664895a5e624a4a822f2c88dfb825c4474a4ac248c136a093f23e274bf0a098e40d3d26e45c5395529a7689e92b07d1493b481a4a2845a91709e93b504b113d2744a88595256c68835d251ce45d330c9266898779721255052f0ab6a44758903250b2ac6b93f1ce2a48195b1413b49e8f312635458af24dc4951f14e55507)))
(br 159
(k 9 30 0x1592fa216829132c22028c8e311247caa9250caa028e83cd494f4354d11112922e8ac9da2324f4ac97936e50d7f11912c4c54925e4cc29d010c90d44f52313323aa9a1623a9587990147c654809a919222c979232a6464b695529a828325010fa2049d9471e64ccac84ea624bc8b8e32f2584a48d51dc4cc8ba262262f28097d2e251c1c9652aa4c882972226689250c91ce344999431324ac919133ec524b09253b4475072a4a08324aca625849294d1322e449453a0a4f4a491311f1da4f45e4d71e64acb891d26226242ca9ab213629c578d716e6a87790b524254859928888591d1e656ca19532f244c9e91f224216bf91723e8c89192f26e474958d140441c8587690b524224538d72568c8538ee2828f888aaa2323b54d08c8c9444a492a1113b4d10ed47429ca4a7a1023243ed0527a988769c61115349e91d44c13e8882d5594748c8992565849e9491a23cd010d120a5e4a69724280d48c94729a4cd0b29229c7197925632c4483ba0247c918fb24a4f44046aa262e444cd11da3cc839522fe1375fca191d18e41d0b11d59445ca70ee2e4778f311948c9592511947c7d8929da22e9e88f8a72f2256af9490aa32447463a1645c39c64a322f447c4f8bf1865885890b17a29c8b93622e48cb70bf2663b8ef195192524a78b74f51111938c232638bf23a89831d1d25e4649891f24611254ce71e620e5fd3711d3b44c49d27a5844654910b38c464ad404735bc2a6504539912fa8e96120a42c45d3111d53448cef1725e4a486a8718259aa48c61962274af83513354c4dd5b10b4c4b0885af21c647d011728c8a191949503)
(br 153
(br 129
(k 7 19 0x564648c326e53451d411725e450d0529e45c858859174c448cb6a921594752b20e47c584ef10b1593bc6b92b49445cab86b0f2584a18bf0a09e69b8599aa1867792b17f31c4dd010ef17e6485891f126a783cca08a09aa55cb124a6b877a2609f2628b95f25519)
(br 183
(k 9 26 0x1531a22022e86b1ae22e958a4a7a22e828738d125e47c2328894103542d17153415990d141c66439cb32fc13a8b92b12a5248f8e3246344618d31dc14166505226778a09112921ac5f8951da34498859af25b4808afa7a1a2698a4a8622e47c71a56282778b91b44bcbc8a4a2247c7d9972562f2af91314945c584559792028c8afa8620a778959726389f45c6ba22538c306b93e858d111e1ac9b847cb139c4443511765447d430ee2e44453d1f622e898ef0bd1de8284dd0b11d45c538a094929e8c8afa3e2e43b88eada23280888a5612a68873a8622e29d051171ae504ef11122e9e8889f623289b3213625e5988b94e20a7791f14f44c718cb09535c50cbc89b1de9e8828d523c6d10b1de50d0715f1de5f8b6859a1639c8f95f1592a62a685a2e21626ced14d44c54cbf12b50c50caf92b4f442cef31c731671de22e1f46aa62216b09431323ccb68b930a2623cd2b2aa344808ed10b2fa4dcc89732aa51c5e9310ee4ac76a925349e892a0e3eca9)
(k 9 21 0xbf1621dc63d592da24a959012aa256404bca9a2b24c46a91715e2fd491052e45253d1da47c6891320e3ec4bc738af27a524838d71074ac4ad43117136688a4a9e47c344bf17d1724655f12b54c45c988a4a325b48093d13647ca190711f286958858b335c2acbf1fc444448bca0223a22eb0a324c44c47dab22ce688449722224648b9972daa48319132be45c9f1194ac18d4331c21629c9893d24a2169191d20a4ac8f9131f641c7f1190e750caf9532bc54c95949105464449911315645257910b4944f8a71f63b4564d131ca917d20a554a68e325647c6889920e44c414a93bc1ae8b826cd718642d2f07f3bd531fd171de584538af9173cc5c8ab0ee4f8778e722e478888e753c35c50ce71de9b8a98f34ac45d1f0ef2fc4ac8ba0e2be41c8f889a3222e6b88ca5650c5f8989551724f4a49de1ce808ce20253c3397920e26ea49432562a48f83397e4f44d8619de6889b89ba2e2167389f1174144448ba0e554a78fb0e344c5f88ca3e50c39d2b1133bcc71cd93)))
(k 6 15 0x58a622f4c74049e897a26149286768e3494478c59372868f8d51862b2344a68a7202858649de2162fc538a92b6324bca0a23ab689593d57c49442c63a6e26e8f94111f6b4b5858a622fc47d1722638d19))))))))))))
(br 144
(br 84
(br 105
(br 118
(k 9 26 0x1f93e23c8286332a6384097f2865f96108f4bc13e5f86306e35d231232bc2b4fb12544c27c27d4743c31d1b12f29448c571a210636c2f88f15a3448786b23629ca309f17e4bc8792328e2f48711b14643cb30b091e2b49315628e21e4381f50f67421d790874645093325622c8f8a711e24c4b88f92b35c4ac8fa022c2948a19294145848f94646c35c3c9292bc938ab3cc26ea295d27a2868a9472325ac9a95927649427c9598e58417c3488d26e8d91d1372bc494bf1371264645150526a584aca5e29e25697894a6e474459f62362fc93a2620a29eb594b2a64dcb0882a8a564928bb91b25eae91513e11b415711373ec3ed1d1014f53915b08dab64396b29e4dc4748b08b65c234a308b15c5789f0979ae498978570934ec8291e11a1f453c928da6244f9050d65394513744c22c53cbf51d0f2dc0a3116ad84694e599132a6226a38a39b611e3884790249c4a49f13620c499231e62ac3c91f12e31cd5)
(k 9 35 0x262288871729a85550f474a718e2f4d50974944a46309d48c4f8929c62945586b1124bc4ad332321f480813ea394e4bc234e309f4cc348478ad2622dc978a399627c930bf28e438ba8bf4741845f8ad2f441c890471962dca186b0c61644f88f1662242bcbd43c38c5e9890e24ccd08fa12b274164892942749491d2ac2ac22cb711d28c348cb13913a4f8ad08d29d0141416e459252668984e4b729e574b693f2ce26c4b94529223c21a5e474958772be0b283844a4e54c295334144753b26e35c5393d22643cfb09347c24d150a715a25299939105114918839161f441c930b920c4a463a3e1064953d107454978d39150a12dc918730e228c97a3a0a72fc9f030a0a8c84e8ad12b4a51309315317a2bc6248d20a5b85388b23c4f8599462365688da3a34223e34a66809b622a133414bea02564274b919627c4cc4516b22c8e8838bf1ae21c8a8ab23e27d290af3542bc2ba809165b82e4458af18493092a2a24d0f0d51892dc5c91b2a636c2dd4b2fe5dc91891a6e4744dd2910f4549992b04691e9388793e35c11a9a9012528f86a8cb1265794e79847c9491d18e2bc4392327a5289f22623a808a71f6454d1))
(br 141
(br 128
(k 8 32 0x1331c64bc5998e20c4d87307696ea7876aba1533b4ab276156299230b722c2dca714625216e286a39370b74bc9d88f3b432876ada2fc9985ba46464d70bf26e7985291d18e68897a5644c4d93d03e23ca78a13b43287711629c8f94710625c558db20e4ec8e90f24628c568f324c189344db28a5744a9711ae53c8288714e14e5b8539da1a23e8b32c429e5f9852aa57c9e97d133474498a50fa3b44494316246826e8295f41c41d1d0691b656828d0557436ced0934cc2fd231334bc28c8295612f5b4ae95f25647c4b8a726e28c568bf3cc34ab594f1753b4af9430449da21cde96b1262849899d27648d391674142861eaaa26eae88d2dcbd0458389628292926620a838d725e344cb)
(br 125
(k 7 37 0x2a63b43b89b10e25c5387311a295892265245195520e24c9b94326a57c2dd052da2aa2a67698f26a5b45397f12657ca49ce4fc5793315520c39c50c9b93f0ab35ced13a1945398e0c72dc50d832b419f54ced15a50c3296d11a5dcafa1e2e425e6ba5610532c5596616e7187683b88b2dc5793324a43c538438932b44fce30cb2c41daa79465e8aa8cb18e45c8e90f3442ad1f)
(k 9 33 0x39cb11532f2474bf0692e4555290b724c23a99a5e25e4dd5b0f30966a84ac5389623cc712953c1aa638ab26e28c598b717e2c829c65abe6247994326a2fc9d13528623c2c94f2b62725f91614e2fcad1474942bc538639261665b8e71563cced0c70ad10623c4ba3e224588439e64dc95865a3a26e5b88e9da54c4a4c994716e2aa458ed0bd47431c8eace252a982745932ce744c2c44e88e9123b517045a523448f933156778d70578bf2c439c4cc9332c478a310a2dc928689b61ae36c20cd50ca4e8a3a560a320ca729e23a9c8999172b445c8ea0a0d139c51d5f29e8f82ac29ca327e5e82528a274578bf0bf23c5c85f0832142c88e9770ae234a998e16b20c3186d10a234438a513a24c688591724d40d92b136474399aa26645c22c9332c0b28ea0a1a22f57d1531ae50cbc96128a274a79393064ac5396e94a0e0c712e1969ba0a45c5c89c9a929250cc493d1464a4bd1173545888323e3bc5f9c60611334aca288915e3cd051aa4d4588b912f2fc2fcad1063bc6b91f46450c258918aa9624c4a19962842dca311223c4d8af2d622e928a4a7a14c24ccb1464ec9892307a53913136142449430e214e5797a1962bc830b22728f92f0af0af354f308b9aaa78658b11f42bc23c6594910a4e44d91d39cd10a716e5684f43554729c4e97213d23a4bc958b1354b305c9890fa28c478b329ce305e86b11e26c5791d27e59cbc95510650ca294f24a274a485b9962cc9c91f4f45295b13558447c9191d1dc3192f35c4748f97e17a2dc4e843af222412c5396223c528259ce3cc2c8a31661c65fa0a17a15a578a38899665b85eada4647196111714e5dc458d510e62c21d1d0a625c4d89d966232978b094a2b4418af1022c4b692335c3452b3b50f)))
(br 87
(br 186
(k 8 26 0x288d08d0a8e524a72b62944149327a2dc8a8d497b16e224d0afa47c71898a020c74e4ad292e892520239c6b8932be27c5597916e17a2fcf31a23a26a93d2d276847c5f1c645cad97d464bd23e38c4795315a5244f48d2563cc688bf0d53b4918539960842f52f0799da828978f35b43b45b8bf19619427ce320e2ac6a9130ed47468a7227a0212f4ed49447c1f50113a414a56240bd38cd4b422028e8b92d252468aaa081a72769251f623a978d4a4623ab48929e646447879a2e1da6a8539961aa51c1f4a38711aa9ca0a1ce3cc6a92f555710d71a2196828db1ce3b4624bd1072fc13a249311aa798658b707d096988652da2f4074f32329796220620c4152b0c74747388297a48c5f8cb15345c2c48f90522a45d0707d98e26642845a0e2e451d1f1254542dc350d532c9f076a72454588e720a45c8f0bf25e5f44989f1ce474458d522e1aa5e8209721da5b8a13cd59)
(br 159
(k 8 30 0x60c9f22653c5692325e45ced292464d52c228e5386aa3e4ac44c650bf4145e87698e18e4489791f3ec3b42c476a1e29c7d9c623a3cc8b96b1964bc1968e8652562945e8b10e22b4b08f322e224b6a1ead87691722632c6a8e71f69b8798799125847d8ad4cc2c48e8871e62b69b91f13323c82a0e24a4743696119624a8b8fb2925ac83a7a25e464738bd26e5a49e94920e3cc65939404354449721da3cc5e9bd22e10ab089e9aa1169a85b8da20e50846afa17a7d8e309f0534cc5d92f04b29c768fb28e828839de9488393d1790aca1e68919354b68db13314c45d4f0a527a2dd290d14044cc3cd2b41444d711051f47d88996d1e6768288d52b4179232119535c4a4a4a1aa10e8b8e729c9d)
(br 156
(k 9 27 0xed14743c3b46586b29c559132522dc4584f1294042dc818ab30aa787d0d53444a479aaa1da7d9190f341c224ac8654143cc51d054942ec2ad351e64bc354bd0a14a451d7f0ad4744a50718940415c5fb6a13e2f4770ed1552f4d71e66a9231ce41c9594f0c64cc558931ae27c3eb0a21e2fc6b966266b6883a7a1aa6582252527a3b4b71332e44a4929a220a7d8da18e0d67685714749431d070ca3445c8e312523c65a2a24651c4499d13d3b48f92b0d52669496d20625279865a023ec8c90725e0d63bd5503baaa82879852a0a928828db0bd3b49e95523a1da998a71c62b25c92f15a3ec658d10584ac9136053530a226bc92b17a554685050724a44a4d13543ec65ada368769250ab2f4568e31724bc688cb455ab06d0894d41b52935a22ac2905202296bc88eb421da9e94916127a92882aaa302b6857d4b18141447d351051da5b45e90326a9192f21ed88a52d2de89b8b91565b43895511e44c35533232454658ad20e176528b729e17692892a3e27a7190101850f3a2a392323a4ccd094b2be0ef4cd553125644cc3913e4050513323a978659051de47c97865a0e1f46b84597a1426885b91f0fa3cc97933295290d13ec23c7989b94726647d250f35b4414ad0f32f471829d0f354354d13b58d)
(br 195
(k 9 29 0x18e529052463cc5886a97a694438798a72fc5c85e8c71aa16c4596e24a1068b9961dc2597a15c7d8a70454ab3cc95a4a20c2f51d1ae24a2488711f2942dcc70d723c31c6b9da11e2248d0ed11a2f45b8c701450c45cb728e0fca484327c106479a20e32dccb0b71a232ca5868a2a5e46756d2e24f4a49621962f5230a71962522c443ad61e4368658b145c13e8791d10f29c959a21251b43097a3062dced3540d0bd09f1da2345e9310da24c1dcd5049a923ed2b0b94544051d034ad0f315a1624a497858a3a4648b90512f38c769aa5242b4fb11221e6b85697e065354cb0f311d3b50108c84a4c4a498920a554aca060bd0e22b447d172563ec0ca28a4a1c66588b8721288d69448c819050bd3b47185e9f6344598bf1964046d0d512f40c8996d11732c9288f9e61f41652923216e7d90512538c808ad10518e7693a1b617a6a86aa4632c5894e24a23a638f317e23c2dcb124634465a2a23a1ae2b42dcc71aa8b8bf11732ca18d114e39c82a0ee785b8588ed14e4f4d525223c27d2f1f6252808719962862dc9787714e404598db1de2fc63a0a15a2dc658929aa26a7684d30a5b45393a25e738a191f1062a6828cb41c3b497a2aa7841c2c50f2fa284719aa2aa4787d1f613a45d050d536c0726aac222e354b711720a92863507196b688b8d53cc634ed08d13a39c9b86890e3ec7189329c2ac128d52f42628f8ed16e48c3ec5b9c613e9a90123a5683885e96e2b42248d24653c4784397e39c588d11968a89e8584ed4949a8ab3425649491d0d5414588568d52f4104308ee01a1e4a50612842b47991209f584658f31f42343b4ad2924f49a92914a1f4590921292943ccb117a494568d51c4494634d51ce3ec8b89297a294656942b0b71e6354458a70c724c4a8ab1ce14a3e8870831ac3cc3e9b61aa6882ad0549447cd70930fe1ac558f30da1aa5b9da1da4bc9493d196474838a52fc85)
(br 138
(k 7 15 0x5b85b85ea0e50c638d11c453c8d1434945f45b8d10b75a4db05718e2e47186a1332864f4b12b24789190a23a568b4b4e214f31432dcb684491e16e2fc68a9606c49497a9e266a482895a12f4959119f2de9183cd292e2de9da0b12dccb)
(br 213
(br 94
(k 7 19 0x928da2c28392f2d25b9492621da1c63691d2b45a427a4bc9b9551c50715ac68604b7352918144ad4cc31a1b4a495650cf318d0da1162388d0e350c8f96f262494d52867d91f25636c538ed06d53c248b59e645ca49310e32b412871a461692520693123e124d524a4bdbd)
(k 9 29 0xd520a0d524cb917e38c929733b50f2d61f4438d12022ac2dd2560c47c279e64dc8c9030b71e656ca99372aa24c4e92945c2061e687b06528c192926631c4e95b20238c9b9961433b4fb1ce09e43c45d3341410e27c35c4560d071591f64048c86b11e41c355793122b29293105d9aab0892a922b2828ca0f341c31ced1ce36d6d12520e3cd2b6041e6c097f2c211c21d250d524c4148913132c21d0729c30620a36c8f93310635d252744f9292560d5415430999aa73860c9d2924a49e96d3b48e8929e60773542dd4309a12a7985286a31a328bf0fa1aa22e5d8bf1e62e4828e22242507109d3545b80691ace85b92b23e4047d9171ce644798920bb117274539aa1aa2286aa3a1aa2489b9051e64cd2532c32c4a4d51055ac9898916b4f44f479a2e0a754d2514f19620c558e70ed3547991a16e1c51d214354224ed262214a492b24a56844c87a8e4cca793758410a4680685b90a228a794e4d48f8890bf27408e6a90e1121142d41d690ad20a978768a71e647c6b92f08f4046bd1911327a8b89aa0e1563887695a1ce10523c9790726a558718ca2465384a2524f42151323a35c9308d22450c9f13513e6589191720e35c6a96e1a29586888b1da4648b9050979da2ec631051dca5049a0e50c659f61561568396d25e0a4298929da04680883a563063e8739253ec5b51903917e3cc6a9254144148390129c29282828a524d41390710526a1c8ca4eade05287923c4f89b10f20c20d2b1c612a4588296e20ab783c90e29c249aa1ac468890fa0d53121288393a35c5f8b72de1f4828fb1b626e5bc6aa2e31ab68f325e2fa3544f9690be38d331c4b1))
(br 231
(br 78
(k 7 29 0x4a46a83751d3541c5d91f2624dc918cb1f61aa8b90320221c5592f344d785b9b622e82824d830924f41f91711248c6592f1566bc355050a136d330612aa7986a9052143127388b9e6b68799052c221c5b8d51f6298388852aa4c4a48fa0ad9aa9a8f320a7682dc2310e568288f303eae23b4688fb2a62ad830f34bc234a992f27a8b8874942b450cd50d541c415251333cd2b07688b8873548d1ce41ca7)
(k 9 26 0x7121e22c3e94a3422c4951294ac809611353b41843927a0fa828b0ada1aa538c189a2f4415251252241c476901112568b083893523e38ca78a712a5849894924a6a9011948d12627c294b116129c558e708d2f49593133a17a3882c4d52dc97873ada3b4474f30ed1894f5250b091a5688b92f26e57cb697b0d55650514f1074f48b92f0d5494658a19f60fc358959594142f4ad10523e988b0a321963cc9794915a80ade17a59c828e305f196389a90d53cc508ad24a9982523c9aa17c9e9070ee4045282989a23c5b86b33a17a3885e4512b41c4e71292842b4890faaa84753325e4ac4745ba522c29194f12b6241a8bd2924c44a48790120e14e2f45b9011f6c485b9969e8799da0ca828ad0ac9aa4a4808b91c65b45399d20aaa8309421a229489087a3a2c47d0511aa9284ac6846882832c8d1128e87d1263284494a3442dced045d3d25238c651163b48e9aa10532c24cd511d0d618ced07723a194f3189345830448e332e5ec9887da92c18ed232624b89594bc41c3b4f31161e65c8d10f332c4bd6127ab68a393325e5249898927a928998a51f622c4f4d124a3cd2b0f320e224928cb10e3b4a72144a4799372021aa9892b25e3447d844cd54cc43c7d8d150c4cd070bf23c3cd6d08d0e217a798ed2242e4ad117252156998389ce17ab68db1a23b45fa9e16e9e83cd3532c2b45d8db11227c43cf31962dc8b81c4bd3ec76a0a0ab6245b9372de6447786aa322b2a187688952c464c68c68a2a48c4a7a9284f83897a17a354b711945cd085ea7a23c50d2917e0bb45c5b92f1da25e5f8891c64154f0ed24c3b46aa460ab2f4d70bb2cc3cccb0f32524dc6d8cb1ce17e43907142538539292e42ec1c50715a214478cb3ec3cc76a02126494d15ec6d))
(k 9 31 0x2e223a8786523e54c5395b26a694d524a57cbeb1224aa79371614c44dc6a93d274e48b91614643cd6d2aa27abc8a1a9220238d0525620e35487856a925e8d885f50f624b125211d0348c90515a23ad2850d29554a39a918d5249a8252b0931634710b0b1a4d4478cb6240352506a91a2fc6589516e4749a87124a29476a7a04a32c8b8ed16e3cc5688ea5e4c44c51912951c2253512b2e4d4894a921616349ab120429284988d14a2dc949a91c62ac808fb26a3b42947124a5253d0ac2482dc4a45320232d613522e24a58920a5e498824a9223a568b886a25247846ada1293ec688e20429288394324a9e8da1172d6b89492f22925693d6846749e9352aa58829cd526a2f24a4d48ab2024dc979a21766d8bf161194958ed0688e2b691917219636c6a8ed2dc5e495a0a27a92847a9217e3545395a4eaf60494d46a92b07681a584ceb4a21eb891d2523062626a93d2c20d108c5393a113355c50539aa24845161234404651553129581aca3a6a768989351aa8282c24eaaace85849d5b4354bd23abd8aa89d2b41aa9e955286206799491da27ab092963402408535495690ed1432f4498ab20e414738b917e23a388db0299da7986594e34458448c7120e2e45f91f1a24788b94f17a4f4474aa92b0da6891f1c62e48c876a526a8988719f62c27695a16126a768a72560a29e91f4954b))))))))
(br 159
(br 78
(k 8 27 0x10502b5052ec839a223c2f283a665248b89b354438b490529445b061de2edaf08b933246525834f418ec1a3e16e7186a90f3526bcce9350e26c42fd0511658830845935195010b718e414811610712dcbe9b110a5142889e91a5dc738b11de20450c5da0a28a978689aa9484583924ab8843d3529247c3552505f4046391710276816e5d4230d54158322e585190318610fa3cd8322e1b67687691e3bc5f87690e6bc26ac18d51021f476961294194b144c2c43cc6b0879e62a65f8e72ec41c811c620e6b9750bf4bc3ccb31072e441cc70e725e2c4ba99620e7782049f2b56d056ada7d82dc465050bb41c4a88b06920e4cc4f95a26cd52462045c84f98e2ee5f88b88c9aa658839b610741459a5220e3548312535c235011f65385b94325241c92892a5e3cc4bcb916d2b2554ba93d26620ea393b24a48c5990f1da688879f644d2b)
(br 33
(k 9 28 0x38cb697923a51c354ed14e32cb08d11134944152b25e24a8b91f0cb3ec2dc224bd1764e43e8a12ce2543ecb69552921f4b124a47d071354643cc738ed25e3445891d404404ad0d523a2c2809392f23cc9786aaaa2ce4ec4f8891c69992b0839aa6882c4d51763cc9d8b72e238d170c73b44e439d071da5391903896e3550510707132c9c8e31dab69025fcb591f1c64ec91891a862668092f2c23cc8c9131a21f47685114c2c2839393ec20eb693d20a3548f0d51da1f5250809e617a838aa88b35438c6b0cb29c29cb712918e5f49e9733b4584554d545c2f476a4a464494fb0ed23c355311133bc4945e8d54142511a1121da585131f6204bc90111a56b4a1e645cb594311338c8e93b1ce524538b125e4e4be85b83891e11e638ad0bd354448b94145e4cb11347c2c435cd517929c478ad0bf3cc8284996e47d0711717e2e4659791ae47c58a320b71426b48e9da0d2458e31195c45c4a70fa1ce658d1405754145e93d23a4bc9b9291264ac4193313629c5988291e2b429d0108f47c778d711732c44cd10cb39c5c8569f6266494769aa14e23c25eb08f317e948cb1255e449445cb735432d0141c6d0f30a98e22d6ceab24d4978a7071344a79611724f444d7908f5248c845d13202658ba863a0abe857d0725e9485e8e73ec20244ced14e32c5c94f0fb5e48c95a1854a4779052e24648991f12a252a3853af22929e8e315a3b4d511749545)
(br 69
(k 8 25 0x2dc8fa0e5dc4148f1533ccb88d11962527389ba3a16e2f4d508397a20e5f8d11962dcb8b0e14a2dc510cb25432c5e8cea526c4d48e32f2524529621aa414ad04a51d2dc839434a42b8731391f4bd1022d67992507147c23a5b9da1da4148f12a0b74e4a50949965984784f90247cad0cb38c3cc949721726888d0718fa2f4b10c383284f5e48b89b1e635d471de50cc192b2460c6718b322615a7691920a6ab4a1072fc41c1ad0114a4148988e9da5b853a4a16ec1865ada202958b891d2b43b4d10bf47c4a4b906a96e2b8829c614a4490a17a2fc39c79a0e2347188f17229c5985729210a5b879ac23b45f476a4a25217e808b136c41d050bd058af2538779232e2948689da45ca491935447c36d7123241ca49052b5450bf16b51c809071072c4798799965e49e91f11316e415170ed4ec7d8b30ed35c4f4b90b93444f49b8ed47445c7993b2464647690535575)
(k 9 25 0x7685b8d551c404a39e62544e5130b1095564290ed4945b51917d21e4946b0a52524781c4a50fa224354bd2021123593d24a838739f623a0e26a87d1f6988929de07d2dc6a88f0e282889905202224ad04796e1da538bd0a74a43589b10f38c3b45389f4141da8791724c3b45b9e614e448768d53165bc9b89f28e3cc4792935c16e6a8892b441d010bf11a688599f6202494a38e332c6d09b9131e631c7d9da20a5891d1472a68385387d20e32c3b5052e253c68a0211318e7685ba022fa474a71963ec83879a3e20e6a820eac8e230239962128af90100741c7d9391695c53d0bf16253cad8772f24f4659611ae3443b5170b344c23a768a7196344654b128e808719f620a5c883a3eb785653928e3cc6b8b91a23542695b0ed20a448b111e3ec6586aa0e162bc876a3208f15a76876ae229c6591d1a280889a3e3faea0e21144d4d111e36cbe88d20a2b26a85317529c4d54f09a9623088f95a171355791751f429d610b129e808bea4a3ec3ccbe94726a17a8792f08295aa49591a9162d891714715a45ca49aa2929285e9f676841d7d2469e8a18bc9aa94a8a1b5351074a48c90f30a4044689a9e629444ced0ed6544ec2cd0f2028e845ccb5b43557d0ed20447836a7a2924f41b4d517a9283e86d1aa828355791124a4798899da2523890120a4954510514e102768bd01a45c128892b453c6a8479da13c328b31292fc2528b97220a538fb1ae2b4928278279da20e3e8f30ca3ec53876a4a082568b91a43b4289a2147354cb1050bf27c9e8d721e354528050a7474569024288797d2523548e9051b14047d83ea0e1aade8a711a294b10928d520e47c5e91722628e9e88931c738f30639da6d88e9ae1665887197e18e18e768a51a2808ac93324a3eccb5d479))))
(br 78
(br 195
(k 9 35 0xcfa1e27c7d97510a134a38b89294ac8c90323e40424a5b97f08c1ae5b9076bcb58531060b73548f12e2b40e65b9230d621c9d94e2568285993622e718650ad12335c8990336c41c5b956053344598d715a29cf310728e4ec918852a65ac1da5b89491e3eca9a8616e928ab15a6b4ac88d45436c59ada15626c7985ba1e38c56a5e11a5c841d0525e43cb88539012dc4388111f11f29c949e611a29c459ce21e2dced1592c417b3cc4f9713b423d2926a44c405070a629c2348b29eb68768db16e4047182d116568588f3043a1e0e64bc8f9e635ca381b08f01451d4f0f362c47d713b473894a0e2b5152fc2045b8768a38d62dc83876a6a29c829b613e8b8769c644c2048308126c3bcb30ed24c35c8289f24a5584f501256494a509f1da60cd508715610645cd51b62dc44841892468898a79aa7398e039cb14ad0514a13b5c58311a214308a394e1169a8d1082a02248ad1015841c8fb24a14e6a86a93520e3ec5f9250ca9e853ab213e1946a8f345c2c45f90f14e23429cd512649ce30809ceb6838959454cb)
(br 213
(k 9 29 0x2a6839ce1ceac883854d350520caa39711072dce7045a2e4cca18d12dab58aa91748c1968b94323c4bc32d172062ad591c44d441d172342986582052928e0a43e9ce29c6b90a16e30622c41cd14a48b93b2464ac8988111745446895ae229c9995936c24c8191314e2349392f2b24556106581171c47d11ab8a5e4cc7d9031a2588ab2c241d750b749457c5f40d6479a2294710b15748f8388b736c45c811352343456115622e59858a661a25c8ac8529a25f8455172a64ec1c91f2560e26dae216e538528d111a9288a8b3038a2e949ae17e2b28a8a71662e4839132025857512916e2526585297635c53895262429e616e5681e6538e724643c404b72fc5285f91e20e248a389f15a4ccb90bf2cc494c71331c42666da56246a18a18fb4a42fd2f0bb25248c458fb21e50c99b0612f2dce316209f4cc7184f85387d39c12cb722ea38d7b120961645d82114e27c4307d23c2342484296e3b85d5472524d4c48bf2945685ba4a65a0a04789f1ce8a9350ad414c72c229c494639760d72dcfb09498e5843189311a8091309343c2ecab11721e598948c7344918454b72c411c5389f11e22a818ab2521cc91913202414bf0bf5b40e6688a19ae4dc9d8a70bb48ca392b1122ccf33b49f16e57c9d88f1ce35c9e90726e17641c799232b69a892a860e6778a99052b69391910f10e7192f09f16e768458af9da588ab022d0f196c18f31de5992908d47c495030a71da6384f84f8db1ce2acc74cc14e5d8db1162cc818c198e0e6d78930c64a44d88709f2acd104fa0e4148786da4a13e79882aba1a29785150f3b52b09184623c4f91f26e39c768c18722ec559af10e3cc50c598ab18e6891744cd5)
(br 186
(k 8 24 0x459ce2b25f87990116614c9589318e0a25b85b8e21242dce306512f20e4cd2b072084b14147d84690514e8b8ac87d23e40c5989710e3bcca9271c62ac9985322e4185b95a20648ca18b31622b29991323e454be93d22e6d8389ae20e68a9248c7190323e44c2b5371262ac5988aae23ec829011ce60c8b88a94929e2b4c49192e22cc8f95314e514c19171f66b85b92723e9584949f2322cc36d2f11a2dc7389b1262e2478ab12f45c50c8b90635c4bc34a022c27d98e0e253cc19192460e4bc96d2b25a4a481a9a2589da1552c463892ab222c558b315947c494ed05f90a266659e62e22fc830ed2dc574d72021ae4056127a5282c46899636c4cc9598e1ae5b85396614e9e881a3e1a28988c90338c226958a73b4d50c717e3ec568e7246454598b727a29c7184ad05234b9)
(k 9 24 0x4d4bc95d1c64f4b71a243c4d4a513608b20e6d96d13b3cc0a232c878f314f2fcb70725b5351352ac26a9485ba2e2947196d2044552f5845ac2fa3483fa6a6d89325e57436cd11f629887829cf31de16e6d90f584978248ca4ac8ab3a19622a5b9ce1022dc8b8f32c5072c4f31de31c9e90321e1f43065891f0a251c9e9ce14cd08b69161b63cc6907d5c41e622c97b065b88115d0b13452b17d1a28a8839f63886d85d9e6928ad056ccb624124db17e1f624a638e229c22e3495a18e4085b9c62024681f4309270ca659491f645c5d96215a5c8404651b62b48f12924a38c5b8a70e5050c710f0352b492a2a63427ca72e21769586da962c43425f8a28dbaba6b887ad617eaf8ae9152e24a4d898e5b82b89313e234a58ab1622ed6d087a5e404d1117246c089d9275a429d35006d4726e4a4bf24a27c5598316e29c4951f22e1a293852d152f66b88796613e958893cced035c29c9f2ec43a1e17683892a321e65687696b1ce4dcbc8ef28e38c899232dc1665386126e46458892a7a44c4599621e9787684f88329c6888110f21c3c876a3238c5891f2268b8898ef4a422ea38e313e4a48393723250c9792541416ec18ad15638c29d0525e4b86881ca264bc6b8ed31c3cc4c5052524bc769194ac2469e88b10f3b4c09352324148b95540cd5))))
(br 69
(br 195
(k 8 21 0x162838cb5b45b91728e3cc1fc658ca1e6b085892626e41ca995b2524f52b0c18808ca5b8bf35c50c4acb73b43b4ad0a1ada39c95a3e1da2fd2511f2e4718588d116b23a2c46ba523b48b88f3544142c45c9e628e41cd525221c568499c647c928ed1072fc2fc838d11aa21c5893e20a0ca6a9b620243cd729c1ce0e24fa5240c9284f9da28e9b84dd0128e4ecbf9e613e39d2310745c474a1a7a38c41c4ecd71c629c928ad47c4147391724632cfb08723e1da5b89744c15a76858a0e39c658b72025f829d6b2fe224ac94320247c768bf0d538c5c87696e0a256841c716a44041e89214e8e85694552421c28c9f16e45d2543cbd)
(br 186
(k 7 25 0x2e25f90720a2942f5170b24ac51c9f1472ac4988b90538c3b4f310728623c498ed14e6a8828f310729c419ce2cc24c29d071da1e68b9232dc3b5191171e641c478b313e4746a8cb44c2c4ef09f3ec51c769ae27a38cb908397a3b45f93b47c3bc838bf1ce3ec899a21ce28e769612d648c5889523e2142dc4a8853cc569451c6474478575072fc5984799626e2f4a508f34501)
(br 174
(k 6 25 0x1012fc8084fa0e28c41d3d2fe2de898fb22e0d741d4f2f42fc9524a1132fc850ed2b451c8099617e718808829da44c8f0d72cc778808f320e8f84f4bd0ae564b90ed29441cd10cb0713cc778b72c429c778ed1c627cd5)
(br 162
(k 8 26 0x1da44c828105372fc6a8d11172fa5ac9e90123e1ae6a8f317e8388b94732c41c3f8f328e3b4b59ce0bf1fc39c8320e20e5b96b29e32c32d1710735d8f1071051fc899172063cc7191f15c4ec2c47f16e77841d1323e3bc53d192aa4149b92322e17248cd12765acdb1490ad4148b88f9e636c38c539aa29e92835479a5283876ace585270925e8b106a26cad94324a44c439610e22148f9011da26e6888f1de17a4f8ad0b32e46b8588832fc2d6539012dd0f0410d552451c830cb3ec50d8b0a75844ed250cb1ae798828ed2dc32c7994325635d2911747c38d1914f4042b46a8d736c4d4588658b14a46885ba0247c414bf41d6f)
(k 9 27 0x4090f11721e5e87d0ca495810f349c8f8b0a6e08f1fca38b726eb487399629e3b47d9271e61b62f46896b41c8ba5210f28ce31051373b4ad02dcbd4a4b90b135e29c1c50f08338c938ed3543f86120213e7690f1c65e8768fa1ae8f8ef11e2cc4743497e3442dc4f8e311e658184bd3543545f8b72922247d9892c42c2838f316132c828d524a408a39171ce414558b311e344408ef31232c588d51f647ca50b11aa4a86d8d517c1c45248111738c41c7f23e404ad16b1391a424a354808fb2f4768a60fe2885f87d1c41c4448512b44148086a1aa3b43291e1da2fc950950f31f4b109c8ef2dc1a91f29425694cf86589e99f21e3b4a39aa47c5f85c8bf17a23c5b87d23e4045886a14f354a18f30be1cc4488f17e38c808b123e2983545584313ccf91f1721942696111224c928e31c45842c4688a71c64948c89ba0a6a8891253b48093123e4ac21e2c56b1a23ec8f8ed29e28e829551711f4928e2c08475690a3a866a8812e2564768409e64642056d0d11373b47d94f5841026aa922c2988768d14ac5a4798ed41454cb0a4a3f8c48ed1c64ec8f9012e2569271292022246b8659f6494568ed2da3444a48096636c29c1a4539da5f824d292e42fd1f0ed38c40435c5f92b1461fd2927643c918f329215a7691d2f539634b78768768654dc7791705e5f449876ac22cc7988f16120e3cc479ae2ac52849a520a72dcd5129344354658ae0d68f8a99c614e5c88e8cb22485)))))
(k 9 29 0xed2c21c41a8e71aa1941c4930fb1a25889514a64c3443442500d2f48385329e1668f8948fa1a2518659f61966b8bf161404768aa9052b40843ccad196538768d54958d1611611c69484d1173544482695a0fa808d11da368798979431b629e44cbf23241c6b95a4f43b48f16639c9483451f1da6a86a92622e6596106395a808c48e323e4649488ba0a44c7988712e3b43b4bf20236c598a711a58a8a14e26e658e313e39c768350bf23a5847d9171ae48c4d8cb2b408a399621942fd291492525646b94f1de39c349072d63ec5389324645cbe96123c45cb91292cc68a2a0833b463892ab24f427ca329e5842fcd71373cc7d9170ed4042fc79a52294598b920a2028392311225e498cb1aa07997e76947256554658b31124f4809a2428a7414bc91d2c24e477858a0e36c29cd1137142448828a731c5e485065962478a30872b4344b30ac9628c883a3e23e8986b8cb15a7d86a81c46aa2e47cbd18e7189d88914a5e4b90af91723e6a8b11f69e8659531c62b4598d11628a8478c714a284ca8871ae3447192315a8089d88e94e5f86384e4bf028a722869598e568a99e628c49c9b94e26e8e863a3225e27cd112f45c738d707193e3cc938e706a1c46b8a51460e46888f4042f4fb0712c49e863863a3e6a86da26768298b482198e15a5e91f3b43b5132323ec478aca0a41c2f47107697e5188297227a6b88a9a22cc45ccb0959da2f4a549575)))))))
(br 104
(br 60
(br 136
(br 92
(k 7 16 0x618b10af35445d332720d51fcbb07529c1fcdb13341c2ecce90f23c19923cb14541c4598d32f45640cc2688f1fc9da3e0b114c1347f2766141689b28c654498b12925841d54722a2f487a5e0bc8b0a7a14e9c91a298631261628f8a313e7985e8710b12761b429939564798b090a1d46a8aca4a13a9a8588934f4564b0a2e1aa27c50cc35255b)
(k 9 34 0x509da4ccaaa5648c9392f2762dad88235475d4998afa3e11a9a93a26a32c2687d34a1142e97510a3b4491172f450d1f554b48cb16627e5d89fb0249c9d9cd2664d4769aa7645b44bd53286cc81d5590aa1f4428bd162da84cc6a93a3b4dab2215b5a44d97529647ca3875322c485d4b126ac282bc5d8bf0e234c538a31966f49d0756d4d6991302214d28bd30a5d4c6a4a10f20e6355938a5bc979750ac8f32746aa6627eaaafa07693aac92510a32830647d2524652c9f9750f34ccaaab261443c5d8653548f0bb25652ca39a510a57c4984eaea614b6853aaa6388f9332b63b45547346c4942764958d4cc2e8873122d2a384e9264d45655536a4bc46cbd58426630ea39623b51d08e8c33b4950b14549e82be3cd832de2fc4b88509e9e8a997656c354ed09d29c2869e89b23c47d751834bc3283aa2a34c2be87ada27a1952744aa1e41cad92f5f452d2708ea7a638a58a7a5e12a5d8c289547c91ab223a3cd331752be266b691d1624549384e9a69d8498e728e2aa7796d2be8d8aa90f20e51c4f92f2b61148e88e976454938db142b0836d552a657c8a8ed2da5f49d9335a42aa2eca38f335e13e5382c9a64e8c70ca0142a89523a1d5355e439c5f8bb11756c4f825c9d13d23c6a9170d551c8d9332c44cd2f10f24e4bc4f8ef12f51d95147065a8eba9151f422e999b60fb28628c5793a53c9f92f21e162398a717e32a4784798e7686a8658d527e46c979629d841cd54741aa8e92a09b23c8d9e60cb27447827543354799862aa5b4de86d12629c7697514746c9e9152f413e4e8f31466986a9270bb36c4f8c314e3bcd295503a1547985d215490c308d94e5e83697619447c9e91e1ce6392f0779351a66188397a36c798e710a4985096f45411e538c7126174bd8d324e354738873b539))
(br 88
(k 8 21 0x17a17aba8478a39da4dc939170f329c13c9f16f2ec778ba0bd3b54510127440d2b11749c4b88d076a02798be8caba91321e2ec1e64e89246c3a86a02e88d5d43982e8c6ac8ef09249c8da0e1031454057521e44c839232fabc84e8a31b645c498972865a4ac80513e554809374d441cb90a33525544e9172753325c259031961cc418bb1463529d8ed13744c7d8a3a461933cc65a2eac876a3613720eac9472362e4b4a6a2465b4578bf3b25ec9a9a93324bc3295f24e4dc57d072366c5011c428c1a92f3625243cd3747420e3f8579ce4bc2f85510749c20ca307d06543ccb12723c20c938b94d439cad88f2cc55493a3e0c6ad29e92d28a554cc94945c52c8984ead213e5791d1260ca5c9890aa15e4585d9b61f45651f09346c5a51712e40c7108ea2e44c9593624615e4988b12e12e4f8a328a6549d92f3bcd5)
(k 9 25 0x12a6a88d35a1745984a9e64d44f89d05789f1aaa499629276a1e48c6d84522e3ec899790ed47c34c9317a2a24490707529c9c8a2a6a0b20d41681aaf24e42e8452342061daa493a2248991f17a21e9d86388d4bc2f46aa2e05d2249ca6a25e4e4519f623e355070ed2062f49c94e1c813a5d8bf17a584499070ba1ca2a2362ec438b317a24c2e87114e45444a3a01d5794f4a288d2c25d4d797d1a6494b68bf274448bd0bd29c2ed1d22a28b122e413e9aa1e26c439773cc97a1e4bc5085d112214af13a928f30ba4bc698bd51c2fcdb10f3bc638768bd39c13e799260f33b41794e13547ca793715e2fc47ce712650c7792f1b651887a561769183ccbb14e2cc1a8930ba3bc5092b2464bc63a3a1ce475331231e623c4488718e39c2e92f18629c2fced32c28e6a93b05393a51c6a8932724744bc951427685989b17e29cf324617e6d83b45ea5e2fc53a3e14677a060bb32cfb1331463cc4752f2a60ba3553511f36c28446af226a1d49d41c23c4949a89b32c779070af215170f30979da24c8f8c715e21c7987514e764ba88f20e5849d0ed4745985d40559)))
(br 78
(br 92
(k 9 23 0x214db1e623c639071763bc1de49d1126a0e2738290e64f8918a62521b6839861b61c8575112b230d250920a72fc3cc939b624c27a6da462228bab28798645ca29512d20241c8822240e23cd1127c47cfb11144c81830d114bcca8888db11117620c3588930c2fd071f613e898838a631d4111127a5d492933072544a28478c64ec799ce46c0a3882618bf20e0e44789b07f13673a220c341c2988f3ec56d134a48d14620e23c2da221e647b161242348510655418d2b18b28c21447a1e21e4cc93a7a1863f8879de1461c894a4615530c7988f45c28c949f611130d1b1470c624c9191707531d1314725649441cf32364ccaa91736c3cc3cd3324e31c7793d40ca536250c9e95528e48c3cd0f2760c641c8f22a5d4710f33623a87988f45c51c798a60442ec4908b1d48783997623eba8baa8e11e8b85da4649c51d5d12945449d9910f1169e8e22b256cc388d28e49c298b33cc2ec1108d0c451a222220c51b0a094720e46c8786524e60c714d4148798a30e414ad88f3184b1)
(br 148
(k 9 26 0xda1664284294220c1ccbb31214414c59a22468052538821f44589735430cdb01d429176468d502431c6308d1b6478468e211a3543f83905f2ec930ed1ce1f44592b23e3bc6d8931aa29c3f87128c0a431c932c24443e86310623c658570a25782886a86a942298838e23ec8d91520228cab025e3186d444390422348087510a354458c721cbf1da1fc439231ce31c5786199645c234d50d52ac4187d22229c44cb311e0e6518148c33ec23d1527c41ca50bb0832022ec4f89722a6183904a29c438af0a536c890e71da4297e36c9792d27a24c2fca307210a528a11072bc14a5fa360932ecd508d0ea3548096d14255839d0124e46c558a518e34ca896610a0752144dc8d554a2883b120ea5d8390db3549194b1da4f4c30ed09f30cfb0bb2d646c658f30ca29444d2745c1b63bc8f8fb1da388e706a2fc59917072195351951551e66192f13e2aca386183f9e651c6392f60c50d9916d1943cd7f0db1475558d0cf8ea234559ce1e62eced1990f32d6bca7a332306578a324e5a4d788f10e27cd51ad27a2684383e9aa3cc638ed1ce3a659a568881ce3aa222f2a098528a54451d0708f30c658a34545904f8e249c27cab0ca3ec778c315e2ec5f88d09a0e23089b10e2cc8a8a12c413530c6a95e186808f324e45436c388c32ec1d42cc579aa51c808599e622c478bf18c51c958f32362266a9da1760a26199615e918808438a2194768cb29c176aaa9e1da3bca30889865083f8389aa1aa6389b07123e5f8299663ec508a32ac0e4891110aa99541c1fd3530c64cb315552c3553d25a61454d130c310abe8aa9f62566394a10118c0764792f08325c518bf2561fc1fcab14a15c7107107118cf307f49c1fcd50978e23a89387515423cb30388d51de1d41f8f311123c5192f18c610478ea1883187f2922942b85510e1ac25c938551d48b2c449)
(k 9 26 0x5593341cca8a526e266799230db286818e70af1fc444d30f31b68985d8c345c30c528bf4d44ac5d96628687879aa21332ecbf99510e43c5988194a478ad9461e61aa6383a9862865d879aa213e7789788e1de50ca29371cc57d0f0db18e514baa7624a15e11c714d41d47990f17621c39a0607130c3bc8f45d1f133107354a885da6a31c7399604616f624a518e2ea958550fe194478d310a8088f888a9e514999131561e69b8d504b91a4d46a9432cc26e79a021e6404cb1131769585f883196638979371373cc878cc9aa28692a0608d32c979471e6494388ab45ced10318614c2f8359461fc30d0f1de4bc9191b1ce21e40ced0c332c2ecc70a31245086d8ef08f39c768c710e27ca501b52562463959156294a708791e14a518bb0c332caf1031da43d790638a32945790a448b108a9512663b48197507518c8083a8b135440406d1121c3b56103e9aa6d836cd54943551b14722e202a7a0e1111446a90a162518439122482c45d8b31f6404492ac354588d30fe4bc2c5010491ce29c599314ac0b50f0b148c4044190f22e619960724f855ab224d49)))
(br 48
(k 9 30 0x6746a88f1e65896123a3b49c86a8da0243e8b08d526a2f48708b24c4685d8af30a4d46388f32a5f46a9992f228c3924a1da428190522842c826abc8af8ed26a26c2495e1aa42a72554354bd0a117a4585eaba17ac38578aa1aa2c86391a1426997d00e4930a72f41dc631b62fc0e45e91a3bc73a7225c42a3623632aae96f2c4255610bd136214598b79622ecc689311a45450ad288822d1127e584aa8f32f20e41251d1271644b87683934c4e42c89727a0f5350490fe0e48e9352bca892d32a5f48094a0c315e29d3926a4480e41ccc3284518291961ac5f8710a517496805214c7514245893a7e052518a51934b41d42a95e58895a8a14e0fe5889328a3286d039126072618fa04950c938090a73bc3189b12642a228d9861c4658d50fa1b44d88f10a45c3a8c70f32cc5284b9f618e898148122fc8d0538d31965144917e2346387d10a18c498249864180a41548d2c4428320b32947d92d28a44c5795117e2c84f450943392674d89a9322654b097d444a495130a4b47d93528a2268e92b3b41645f87698e8082149c94a4044b9130ba31c8909f9624e4888ed1aa2144b84d8932bc449012ec5b439d1d0a709728d0122e2fc0a4750db20c29cbb113544234d313909229c4b84b0ea5783894a14e39c892f42bc3a9611064e4638a71a623c17a2c449284428768b2225150c31622722fc4b92329434cf31451626a86a8a312e26cbb07529c354bd0751b42c515085584294892e529)
(k 9 32 0x2c423c2521942486b1861ccb110e20e558630ee518511064e430c76996449250af4442c4a10889623a8578ab31c224479725287f12e49c318c70930fe29ce714614429cbf0d543c29cf322a4046583a85c94a598498892ec29c448ba1aa148252579722fcef0a52841d42bca521c2cc6393e14a28c1c4af0b6114224510ba21c498291161544cca10a318c2bcbb22a618318c70c722443852916166148bb08726c295270aa24ca49da0c626c518e72b21c45089313e4a90a1b63b4d326a17611629c1889498e18e3f82128226c5d9723b4bc9010a24682ad392a229c3a9491622e427c4a95e25cbd0e70b31de18e5c8771012fc4384593e2821413b43590714625c8f8e71aa1f5430ba1dc3295e2ec15e769421428a8768934b422d270aa1de1ac7686a976454710d51da5042b8f312e15e498452ea32c5f8a30ba30c468fe14a3b4579270fe4490a2ac5906989744423c3ccbb2ac768af0a11292221fcbb0ed25c4594117e2cc5784902bd0709245459a520845f8572821fc4b90a6191d08d142738799261da2223b84694e2bc598bf0420e4a0946142504888751260e42245d0822fc578458e71060e4979010ae24c5f8af4a4bd0ab17a38887012c798e234c10897222248a111e2141c8fa0fa658538494b92ec1285d092134438af10a2ba3a88b1da24cd503991b1562b2798a110a619950ea23c2851117e35495061b120d4229250879e65e8298fa504b088f10a4a4209111aaa4815e888d53265d49293b2824a43983f4e421c1aa4a91b11e2acaf0bb26c8091516634ca08db252248591446d))))
(br 128
(br 176
(k 0 0 0x0)
(br 88
(k 8 24 0x12e2bc4bc5d45d4db41c30c7999613e768a98bb2cc7184da362ea9388395a16d3b44591b2b24a4bf10708b414968ed22a4bc5d90313e2465fa1e133674ba9ae17e22a618972662ec38d0313e578f20d21e8565752dc5d589018cc31243e91f24e0d25b97120a13723e4bc87b3a41c236618c6256d891919d32c0c66190740c54c951c4524c19191064a4d88c19b6458739660715b4d715d18647c8392725e1169486916e618af1464a44f8619b649d2b12914c25665a9e3492f2464b49a8952622343e96924e664ed0710846b823c4952419624adac483c838ab20e2949490aa1d4bf1050fa32c4f8176c489267c51d590522dc1891b1ae27c9b89b0cb464ed1942cc798db2926c4ce865a6612a8c89f29e8a86d90f1962fc8389f116454ad2740e732c8d8f31664a4618939463c8d715e0f44a98916e538bd)
(br 68
(k 9 28 0x30c439270a2388ab0fa47c798144b736c8785b9ae2ba1cc558f35d4438590da25c30d0314e2bc2ac8513e768219760299b62ecae87691653c9a86526640c3b8e20e25591514e414438d209d0c240cc303c93e658619162ac06641c3c8e26383d14e24e252555392dc0f4ba8ba14f31c5792f36a24e1b65b9da15e999230cb2ec32cf321e1969d86d95615627d0502b9da274aa93317631c829ae4294a04796e7690537a0943e8c314e3a841c5b93a36c8a8550ee184b491b29e29c09f30c30d032a24f43b89a94e4a49d0d353c8d827c9d32d890fa4e48d08291d1e65a48a91b0c22948d0db4e49487f08f27c4597510a2866386d93649c3b4d31ae0db2ec578e30921dc46d891a62526389d2dca102898616e124ed0b21da8f84e8d21da6b8529762726391d10a0e43a88d0ba4a86589788e95e27c3489d14e23cc30af1966993f24e09f4145288f20622d0f0c347c36cc498e1052dd4f2ba25e31c938b70c198e15b524c31272dd4314347c7981a48513e9c8294468a23c8b58b723e312a1a6a11b31c8cae228422cb899912731d453b4ad0f308b0ba156388a713e0ac5d8731b42a279a5e0e28a8970ab2b40ed6247115a574b4b6a292be841c7110e27c4b85d1940d6579c60d26382e97507a4544f8e30c729ccb0799075643115d15a3b44757114e5b839c8b1964741847107130c184ed0626252908d8a49564dc2ac5d3cc568e318e4a46585116e072ae915124bd)
(k 8 25 0x175139414638bb0c72ea8e8bcafa4e45d3b56918e53c6197913a5d49192f2dc2d2bab2a0c22b5711a41a8348e2164519990ed1e65c49193b25e5e46385514a2f48e88b624e88850618f22a62a85e9162ac14e6193a186578839a6146599451c61da20e6d93f23e22c558af13615e978d322a48c5291e14a6381c46915e1dc9189f08a29c9c8350ba31c8e8a517a5b87688b21559024986038b1224c3c91d30c1b5390c3414184a51366d8af9ae13d1c4ed0f34cc1143ea9e1ce15e839161560da3893e16e1f4418870e613c538a79391d436ca506627c3c84523a63841cc70c72dc458ba1c606d28c491ae31c9793f0d22dc4f97a09f1b6838a31e623a5b8ed10e234854a418e25e286829b616e618639362522a86b9460ba6988d2ba0c34a4bd4e4be9711596246251d1293b426c6987d3125c4558af16e2f42c8ed5d439c7987945439))))
(br 88
(br 78
(br 106
(k 8 28 0x2cc4d54f0ed10e10f1f4b323e2ac6b8888e63492f2460bb2555920a41c41c89a661da23223d4f0244cd0307d524266598f2266948a78ed29220c8d90326635c8387f36c464ef10222241c8b0391ae204818af20e36d41049831086524889050e63e83f0ea38c4385b0c623c4a83704707218c5687f11e2544085b0a25647696e25cae9032624f85b8319064c44d87f1020e4a4834916248308b70b71a42a87910e1d41492912f1c45088b1028b86b83492d0e4a293d2aa5741b8b4a2e1daa481cab212a29876a564c41a48b0a28c2a08a0a5215e41c18c9f12a0d25b8479164c4408fa27d2b0260741383b34661cb586306e23c4187f2961cc8c86120622ca08492ba20422d591593b44a5171c4cb)
(br 136
(k 8 23 0x4a4db20e4788728e43c938ad107524bf05314f2aa1f43997e4f4878e207d2052308f2841a49508f45c51851c719152ea4f44085fab23496e3ec4a42523cc492043cc4789322e10c3f9490a12dc6d8b48b72b41fd471562ec555231a42048d06312e39c8b88f0f32342b47117651c7930c2fc0c44a88a83616e28d0f176619de17b0aa3cc23479086618ef15e2fc8994729e1943a86d8bb4cc7d97210743c23cf315614c51861142186c586190653c3a9270c321ea483895a36c8b0b708b2923b48a84b8f24a49a83a95a3bcbf22e28c7d93e0f25b41a46530646c2049b2aa50445850c6920e2fa2ec9f14746c2049b116a488d041a924acaa8a49163cc4a44d1271545787d8ca2343c8111240f27388d2cc0d2948bb2dc4bc5b9c62ba12a5d88b1ce504c1a2615e8b81a4811162529386122a2b29193d15e1da5d894a3638c6a4951c4cb)
(br 86
(k 8 23 0x5e54318643c4d8a0a0e5449a827d4110622c409964c4508a089222a30c87905116c18ef2464bc8d8658db10730c408fb28222c4f8bc97e118bc8db5b403fa4e768c31565f96b0bb41c4ed0f22e1764d8ef236a486588b1862846d8f34ac9d9964fc5589710628c5d94f11e0f2318930ab17e5985f93e2068b879a261da8791b0bf052618ef1168c8768348184ed1665447792311530d5f4643b4db0920c2bc91b11943c7d9071165ba7649c5b91f22648c8b8793064543f85f13628c878972fa24c414ef0632ec4149f2563ecb9)
(br 56
(k 9 31 0x9f0999e639c9a87694643c7d9051e42fc65a3206332d1708b87a408ac8db30c20465a361767785788a9b63b4d088d2dc4a88b06593e36c23cbb12a5649a86baa647c3b50f23614c43c4097e30c50cfb1053bc458d217e56436cbb20632c878d70d719630c8112a2481b6798c61b68b8979de2dc8d90f1f622cb904f83e9020fa828659f61b68f91327c5d8db06a2345192326a544ac8f30927393d4a415c610693b41b64098643c30c6b92f1963ec3096d45c1a5030bf0fb2ec2485d9861863b407c57a0644c45c815641e50f18c41c6584a5071a48b09598617630c459b62fcef13505f90232c6185f91647c204fb08b45c328af22694840a1e1e4818bb0bb17e32c9f06588297e9495520643c5d894986248522541a44f8d71061c6259031863bc5188b4641072ec3b17e14c828838e717617c9589712628c4f8c62dc878838f322c7d9720f24646b8af22e3bc4a86b89532c5f96d46db10b709f22e8c8258ae93e65882a0e40c418738b89daac84914136c40c399860e730cb95d41b649cb596d27a53c458bf4a44191f2360830812a27998649c8a88b9ae0d24f94f41c768454813ec27c79107186ac84fa1e1868183b4838c322e6d8fb2ec5a46b90525422c2041e9054a49396d2965643291516925427ced0f340ccb0bd9021964f92312e1961585ba2a0293b47191b23e43cbf15e14c3c8bb2063bc458834640f23b42d93e2fc6184fa1e254455190bf4142ecef04fa2e2bd031070fa0f430d2923229830c6922c32cb49f614732d1b18d89)
(k 8 23 0x1790cb5243b4bb11e20e454f30b745c1950f0974c45081a45b98614c6d92b01b3cc1e643da932c518619060a330c7511aac88b90529212a769ae20e2dc65ad20819da658fb04711e1e6454cb1b648cc307553c792626a4329332ba49c3e9e655479196574a791f24e4ec778db4ac4583d28204d8f23b4f310622c8b87994250420c8aa9211e5c8619462486590346420cfb0939e65a4a49171de828348a30fa3bc7d895206464829ae0fb1467693e039455710b91163ec6b87d0e627c828bf2325baea0495d44ba361660632fc618f28184789b36c948550c21d41e4659020f2ce8468521344908f2e420d350633bc49c950491728d89f0ed26a18c7799d10e4a43e89f1725184bc5f88f28a53d292dc21)))))
(br 48
(br 106
(k 8 22 0x459191c60d2658650f22bc2328b98d11f4b4bb0cb28c2325d847a5a4f45993110255477a660bb4cd2b0bb0714d49895130a204819812fa4749e9453b42d25b8829465389aa8217922c5187f12e23c959c128a2942cc839760e2659174a4116bc8bb5741a45988112a2483c88712a5e85546d2916644c81ad2614d898113d5448282526217aae92328a1454a4492f24b41c8af2841ce53828c7521e2b4af8651425b8538db0e23bca095e08f14257a0616e11c3c88345c44c459661465d85d85791e99840cb30b339c3f87122e2dc418bb15a2945759525cb9)
(k 9 26 0x6584151940c248db0ea0fe5e87997e17aaa8819ae17211e4a97647420e5e8cb16e3cc478bf1ae20e6d8634bd2ec41d450bd45452a5228601a3c9451161865c8bf12a46cef0bf0e617e6d91d0ba35c818951764b81da3c91932c5d8464cb40c3b4b312e0898e25d9b616e7184589211640822c8199620c8d04f1941241c47911a22c7194259832458458f229c6d88122e4bc9a8519de0e2508b708b4a428a3891a20a2490730c4a422646c97a527390f22e29c6b814251a52838f32f41e44588d26a22a948491de2f4bf1470be39c618bf04f1b6478b712e5c89567432c6b935236464458c322a2f4692f252423c49cbf28e46c11e7994f0ba4d50708f45c4991d0bf36c3cc24c8b0d23bca70bf1e628c508c31261a4bd09335c28e838691c65b85e8878bd2863bc7da7653c9a83991b36c2f51d11b414499170db2ec7192e1b64d4828a111a2044a89b24624c1724b97a4748b9471c62dc2192d10730c6593f4bcad0799862f415a6180465faf61745e92e17a508f217ad48518c31241fc5f8e307a3bcbc88f1792464f41fd4907a4a4c30c35748b0970ba14c3e8a115a3483cd1b25254cd711b12925e618bf23a5b81e4568f311a459a90d74a422ca50bf11a4082948b0f422c490695741fc95149454cb03c8251e636ca7b3232c5b95d1514a4479a91420f44a8492ec6045d84d5a54a4b7a7e1022ec658a4a362345f9a90d22dc4a93f0e417a3c86d97e2ec4a4f30c32dc6584912a5785789709738c034bb0c33bc0f2948ae129634d70bb23ca08651290aa5f8d2845b1a5b85e88b1761e828c8b96d0ca4f4a08ad142148974541e4cb05f8c31764543d124ae8951c511))
(br 60
(br 93
(k 8 25 0x760e26186189b18c658479033b47d835c532cc564a495527c5547d16d544db2f2464719892d24c4a48a300d2f45988f0b332c545051115541f48b8ed3542f46aa7a23a44499888a2e778599552b58d09a93117d0ac768732a6b488f146252a891915a0fa798b911d354544b69291f653c229031de30c3eaf21866345b40d0faa486585d07231a568d55549eb7a3120fa32d170f344c115032a22927684a54f50c625790ed14c82841d1719624840ced17a5682e85e9e661a8a25245ca285793e0af27ccb14626640c8ba0e1b611e619333bc23c438d722e514468e61b630c519720c6474ad12928a1fc578972f43eca18a89891f4b30ad20e45c578b9232196b5a6e8a8438db0ed4643cc6586b14a8b8838a620e21d3511710f3b49b03550f20e4f8bf1ae14c6d93118c1c4c30d728c1f4b315a3ed2d)
(k 9 28 0x2de2784d8872fca398311727c2fc8397a0e673830d6f0e72f4f30c34ac4d410e568e61fc478399e6234a705691e7785d45552932c9a91d0e22b4248204f35149b91905741423d131f61e68385e97217e17a569b619671a4e0bd3cc418a795a27c618bf1de23e479050f347432c5e8e228e71a0614e13b25e2348a8b92364a48288fa227988ba3a13d17450a1e618479b62b4a787993e38c7789b0f321e44c9a94323a27c7186da222e49490708f30c8d876a6615a5386da9e5f8818db15a2e4718fb22e39c7794f1121da4f8a112612b20c2992f0aa2e8e24b82b4bd2323bca18bd91e40c5989f1f624cd704651710e4dc938e70e75248e91651c9790708b36c43c2cc971ce3f859a6647c2ccef0cb14c768949ae6a9294451527a2b4958532961cc9b9963b43b4d50cb40c35cb32d647c7186b94e1028d848c73996458971e636c32c2b48793529c2e49f0a71b621c7f1353b427ce32f432c52cd54b42048f89a97a36c3f9110e219625847c810ea4785f1166188a8db20e40c538e31661f4a78d73bca31071b620e10e388bf1860a647845a0a35c35c9a9961162f4ed0798aa36c2eb4a2de8c89e17a1285188893e7d85ea1e1432f51305d0c336c4f8d505bc5522cb90d52f46b92e1173547189a8e243c2e8718421172ce6a99623c5f8014cb35c4ac6ba6e0aa2fc750bd47461a0605e972388cb26e222518350cb1747688f05730d150819da2e45f88b10330c8d9294b4af))
(k 7 26 0x2244085f204228478c62e8110890a43582e9420c63e82e81a0841a83195a2bc2bc952222a2948cb0af1b62ac8c88135c45c538ed2924445588f27c30c691292925985183a92915ea48692f430d450468b31de36c9188915a6187113e13e7d9172e4172478ad23a27c358750a20e45b8cb0fa1c4bf))))
(br 101
(k 0 0 0x0)
(br 80
(br 60
(k 9 27 0x494bb0fa0c224c3e9aa0d341c8e93d24a1744488f15e4586aa1e3ec2ed171da1767385c90a0ed24ca30359163ec9290245414536cd329c23c428f313e354d70d32b4175072d254c8d9371024a45c9a612435c530d61e6599270ed48c3b43491d25e204ad09745c34cdb1ce1ce518799120e25d88b9c607528ca72f41f645c6987115a4e44f8e311f29cbd15e3cc4288f1122748704cc930ba5989f0429b639cbb11723c22e4e95e22e5681d4d515a1368287323a1f42e8bb10e298928ad2243544491613e276529f638c1a64794e0d324c1f48b8e24147d857c9341c5d8e314e224bd31c27c0c643caf25e1e61762250727c444550c739c59a8620e518930d207514a3542e85522a13a88a862cc7681c50f38c38c6923e13e4992e1da2745b457a8631d371070e22242189321c47c5d8ee1da24c8f14e1264787728e13c8e93f0d61cd0730229c5685f1072bc798fb24627c448ed07313a47c9ca1e11e11e4fa2a15ea59a611e43c9594723a48c3987709e354458e31262741e6538b311651c5f15a20e4289f08f31c739032048b815b5852925e21c9c8439b645c2ed1d312838ad9461065393b10248c20e6aa06494214818d52764bc91a8e23a56847a1e2068f85784495a2e4e312322e22e40a2a2522724150708521c9791702c8e64e84e89348c1a44089f29d113bcc3)
(br 78
(k 9 29 0x1de22cc32624b44ecdb27a5545543550f45c35483a8e14e5588783621e44c888ab1f645456a9e16e21e769ce0e6798888769b65d80cd1115d2ec444ad10e30cca97d31c1cd0f3b44793f12e2ac9b859a2621e73847a0a1dc819071de07330d1f0ab0732dc4194f0ee25ce30e348c23d330ed11a414599031de5d8468c345c458538888d51de5d46d96e16e8391720a2ac1ccf311548c235031030ed1de6d891a0a1dc968f31365d8d21431a6d387f10a38ca391322a20c4388d1ce45c555111152dc458a731d5908d1da11e2dc5593d23e28c8d91310a4bc438769866d8d322456423425cc325e22e29cc744411e618888a736c4191541c41c5309734c22261a1e2462bc738310e628e699e622211a6190f2dc519720354a711a2255930c444c70d52dc2cd050a33b4569020d5166b49ae0d222e2cca989714e4cc7d8a7a0e6b8751074448f83491e0d2778830b72bc08f5f4db1265d88d1160498d26d9722fa4283880fa3aa9e5b96110a0fe4688b106256408a710e25e558839ae224c71450598731d4538ab10216e7987691a4289788e27a4b4b688f6242056101ea865445589311a1c47997625e99839a3e20e10a95a360b71cc4bc9711e1da5d8a718e12ea38af444624890439de9185b841a8e46cb697113f444458710b73cd170890e648cfb30c4f4a38318c70fe21c2c92313639c4986396604318c59859a9e5b853a4e25e41ca79a6aa81cc83aaa584918ab22299895a8a2aa9685ba263b40c61c8c71068b8418ab22c236598972663b4a39231266b8f335529)
(br 48
(br 148
(k 9 26 0x8da0a21430c41cb71365b4a892f2861c4579b614a458d32260e20fe5197a1767984759d11630ced1272cc18e1c59d1864bc6b8f32e249cb6a2e10a53c918ed11e35c828a31a609e5e859a5e1daa89f61513b48b92310739c7994545445c399150d309331c4b4bb47423a249861760f48b92338c2ec8f1171de126638b318653c91a361464185e88aa5e7685d8b33cc3cc5d97216e1f629d1d01a414418f317230c3ccbb0494b430c8b1a5610af0db29c718ef073a0e458619061165e8738bd35c35d3311d34c31cfb23e2d6798b30fb0e753d130af0fb414bb0bd17215e638f3455390a396b24e5ec77a0e1161465ba9e214998af08b0c31b68392711a1fc438e71ae3cc5b94e29e898538af4b44743bcc317a718538ef1c68b8ed0ed2ccd514e25d5f0b754429cd30d547c2cd850691b42dd7d0bd38c2dd152660a7354af1a529417a5b9da0a72dc0526b97a8283553d2fa6d857835966738638638a32f56d0d317a114458db1aa2943d0db0a71a47392320c20c25c730b71a4cf98618624c698aa96e1fca896d1b616e768aab0a41431d151642ccf30931de294468bd18e2bcb496d2aa2146189f829544719761862dc20ca71a64145451513d36c1e8bd0a735c2dca39da1867983488d0db214bb12511)
(k 9 25 0x29c29cbd1c614e24cc31392dc2f420e6a9a65c8458e327e828d25442e22e27987114623cd315e8a86388a95a15e798d31b641c248a310a654998a511e0a75c5050f347c8907188b22abc8d30a72944592b11a30d1b22a1cc8d0e63ec2e8a51e64946188b34c368ae92e22a31d991a422c69a7a1862dcaa9252724f45513d0d24cc5551f4fc16e414e32bc22cbd2a288814638c9992535444a723cc8b8e71392dc31d05139454ca8a53a22e4590568459aa4b46187116e454468a310a16457ad24140911115e24cbe9170ea0245e8638d2574b093713f16482834a6651c30c8b9c65141cd2d05d5445c97617a4441665b89b9b62f4d311a12e6185b9ce1a64788e9110fe5d8a315e1642f57110a768888638a329c99829ca3266354bd28e45431cb31c622a53c738f31b651c528d50e30e3444a724a5b82dda54fc5e5050931112dc3551728e1aa528e70d33cc1ccc30c747c174490db3b453c9ca2a0d524a3497ab48929721aa9681d41f25a5d814e38d3946c9698d266454768bb214a888888898635c5d9552624b4a8888ad2584529952fa272828828923548b8ed2bc2f43b48885b8d52fa53c2e8a51ae3b44ecf328e6989dae2b491d15e28c42ba223a47c6a9331052eca891532a744768a516439))
(br 66
(k 9 31 0x578ed0ed1242e87528a2345c85ba5a5b4bb14e40c2e51115a21c13744c8192720e5d9566d81da1749488936ca997621c5292f1ce4786d92d1de21c5692f1da8f8738d7156234b330e5d48d85d946154718810718710b618c188f32e4b898925204b29c599070e218c4191315626ca195f46ca385909f3b429cbaab21b626d3f0e314e9684b8a60723e86da660ea28d1f3542ad1506a8bca0a1c8a52ea46c3882507515e15e27d051f646c59a521aa8f93d0ab4546d4ba95524a5149b98927e2949e9031aa46c828ba236768810a70ef4a4768ab1021c45d9460834a44a4390ba17c2d8948c61cc4a4a31021acba91a03a9c64ccac85323e2ac4686d0e217c149152bc1905396e3bcb914325c06b2bc2e9761563a90323a1cc828d51da0ea2da4a4bb22a5145b4ab07561c6a87356427c971461c6ba8b910246c590ef0aa2ac2985b1061de8e9430e60ea518970a518c1dd3f08e9de2944b86246c23c529b63b481912618164ed11226c938d722c11b0e4c30392dc189332b22228a88b07196e5c89c9b61b68b89f0c313d4741d50525a22c6d8b22ea4fc9388b19f38d1f0578fe7381aca71ce5288b817559454538db1ce47c8909f9710c4bb07785b827986579271d439883a7e1c64087107d96e30c399331722cc4188d13f38c6b0b71fc1865ba0a1f452888a3e16e6d88d8839861065594e0b7414bb0b71b629c89a5a18629c8b4a456414c4f5271393bca725626ca18b7354c7)
(k 9 28 0x14f4a4a32ea1465c8c704498657861a4645c16e638e21862c8519293cc1025b97518e6b86ba4a1112bc3989b13e1c43f8d71c69c87985e96e34830c9ca22186578b90fe35c8f0f305d18e2224991d0b20ea579862225c8b30a32f41a4468fb1fc2e52507323a1d47d0b738c3bc8934c36c5e97912a1de4985d624bd2ec8887f1da112498952dc4a45ea5e1564f85589297a1648d0bd114252538af25e27c3e84505d3ed3903b4892dc4a89311a8d8449c607d91224c3587521e494969592dc769021ce1750c4b72f21c4578e31ae4b8948891264582489f9121642a92d0731566b9790838579766d8bd1de2544f8468b25b89492e0630e63bcd746c7184f8f322c1ae9490212e156578fb0bb3b417ca31361742a97525a22ca28810b2455590a42dc2dc4322a1e65e97503e204248e30aa46c3f85b8d725c6905e87d96e9491723a24c4a4f313e22c0c85d8d2164558af2cc1465e8b712e234b905791a22414c2322a252348971024bc458e723c2ec5b8146478b72244a51b4e423c091395d427d6109f4441a84485da52248948e2176206449da0232ec5185b9e6252388239da0ee20c498961e6398b216e17644853a3a22e7187108f4f48d8828e616e224ed17427c7187716e0644788a11e1125b90211e2bc8b11512b4a4829112da08c5d85b8b25e446c4f14e4b84588f16e1d4b90a30e25e84588896e2228b95f08b2228385d2064142ec8d22a2f46930c11e5c852d293cc4a49315e44c186234a7a525b8e31113b4bc84a5892242526191120c2dc9f09f3ec1da949ae1da2549b88b1462bc2bc592362e43b4811c68785b8769124cc458c310647c444d709f3cc518b92f44a45e8db15622c3e93314b092164c34743b49487690244c4a51b26647c27ce30b716455966698da05793928e3cc8b8e325a5d88b26647c4e51508a3688d0925a44e51109c911154449a60891a4c70b7204be8a51da568d5)))))
(br 48
(k 9 26 0x43ca9a6a50c978619b62dc29d0705e9232b5330b739c22c51a721863888fa261867188f10a29c3a8539e656ca7a1e1a62dd4725e28e818838d39a6998e32460f28b913029d0f0f25a49da7a464819131264584295e1261a53935430c638db15e39c9c8b709226a3899510a23c89028c539024cc349690e746c8c9072266a86a94a1aab089b16116e2bc718d52f48b8c70e445c8f9f60932b44d842842a361aa4b8499e639c8394e10a9f89f8721c45b83a95e15a10c8f0e31b62dc6188f22c54ca341428a3c88512e194368711362244fc6a94a28c1086aa5a1aa579512ec24c0c7176aea4a6c45189315a8288289e94a5b847ac20ef214568591661b45187511e20cc308f1763893a25e4e447cc317e4648984997a36a8b8354935549585f9431aa25cbb1354f42bc3686911e2144d8bf10217a449e622e9d923059a3e1b65d9ce22648cfb05795d4cc9285514661ca2845a7e82831cc31ce18e8b86d0c322c598af0a534c39d250a523e6d93a2dc15e25cad16626c4e92338d410931021fc7788f38a4e43ccb732a106918390d21148b8b0afa2144ea2a08b1d48991510641c5d8e71e61b41d47994125e6d83c88a143083224c329e48c4ace713611e30cc71433cc30caf8ef46c3cd2705f85216c25631a0a0cc328971e6514b72141de618f30f354c978b75841469597a0ea164a188f1bf2ec4191f1053cc48cfb1661b6898e70e71763cc368fb1c62dcaf0c31462f45b88945539044c838b707a30c931467786d2864dc9388317639c4b85797a2cc44d1f077aaa539173541e618ea390a3ec8b88f0fb30c5e88320529)
(br 78
(k 9 22 0x88894a0e6191709314c3cc36c459861c49e8e30c34acb70c349416c850b20ef30cad12939c444ca84557d27c238890b263818677a224948791724639c79838a4e26c8c976039a22618db0d33cc1ccbb0f240c44a6a15a4d43f8851ce57c798bb2065f85d83bd2913327c4a4bb1e6618839f61869287997e22c8785d8539de27ca19c618d41c7991724e26c698a717e1dc87ab61e639d4741422e4bcdb236124a08a30e60212b4a588391b45ca09861b69289a8851267985690f28244c939a618622c929032fc3cc8b9411334bc8da4616e16e5ecc316643c7985693e0724789491610a5eca71171dc07a5b85b90aa381097682823cc31f628c879191e621e31cb709f2fce705384f9165b92325e0cc2fc9b2d64cc8b852cc724c45ce70532ec31cfb4447540ca89371165ac6392525651c31d432461767785447da2246c3687726a7383a97e1de2984b9a61160e24f90322e31cbfa0e22e4ec298889172ec45d1320618683842a8e4bc4f8a3a0a22251d1b0a0a229a9b608511e6190543c4ac8b88b14e1a64ac61a22224918a097e09610888866077b3e5acc327c45c959b627a9a86989d9868784ba0a18651c6992b12e4dc5786198e49c8b91338cb740cdb1cc9794324e51c30c9390f23ebd853a6a24c738b70b21868b830d7b2cc0da6191222e9188883722615c3b8e720649c918db0c32dc5382920a4f8a391611f11e6188896127c57a5217e4549b95b25e4a44790f34cf323411e638256639165b89f23e4bcb085b9461c427cfb10720c918e70ef1b65d888a1e11623cf311125e28c554b722e54455477a3e23e7991920623e9283cd111069e81699922e4cc2388f41c46c9aa5a1e627d6113d1174450f1110d629c6391b21e1e46d8f3206a38638a310a0764b8a71064647997661823c9f1de49ca383717639c5b80eca71e644c979b623e3b8c72fca5)
(br 60
(k 9 28 0x4f426a20cad1364b47511624c0426390a10a5188f09a92e23c4f8a315e22c0884109a6a83a8fe544bd13e24a8f9492864bc3f9231b646430cd50d54cc898979c618e8b85389341c4787190a14e528fb0751aa28c5e9b50f3584a2a0a4085191213f0842086d4752f28286a95e224a897614a104348618ea20e468829025445e84e4a309a58499a6a38c31a618bb0974cc5d5511071d422caf0468ea928e73544144091e10736c4f8e314724c7d9170962045e5350bf14e528e7085590ad12328d15040ca8a0e4ec8a84d9b648c24cf30bd1f62fc4d8c74cc5d88511eac9050bd38c9e86184d1164f4d51c422c7391f2aa25c5288398620e5388394620c31cfb0e32724f883ac21ce918bf08388512e61a2a22a8b828c3891730c198e32762fc918e722a544bb0e744c27c49c8116647c4589323644c8b9e607f28c5288d11224c538750810844b97a12e09741c9394f2265d84ba2e22cd54a422a294568578fb27ca986324639caf9051152528b8fe26c798850c71461c431d1713606e578ef0fb34c7985188390a4592618639ca392711a2f49984f92e31c5f94f1362bc3bc8b0da1868b8691144cc22cd50d63cca184991e1264d8fb0c32b4530631171d47389b1e631c17e8a93e4cc3988549436c2466191e31c518930ea123234bd0f321436d270bf26c1d4179173bc30c7f02a98e4f84290529430ce729c14c578469860ef2664a48d2a21cc418971ce28c4d94e1463ccb308531c29c9f0ad3ec1fc9e951294544878af0a62cc778fb0972fd5b2ec24c2346a8770ca5fc9f10206a598750d226c22cbd25e3ec2bc530c32b4938bc98e45424c851a618649cbf0ad29c29ca338d11)
(br 54
(k 9 26 0x27d2930c998e715e25c2288207529cd517e0825e85e89f1c40c61a45588f0ea28c4f91245c1c8bf186115150d538c11e9f9760f31122fc6a8e23ec458e30d20e43a8a70711f636cb70b711725c6b0db062428564d51154a425cf313e13e3889496e22625cd30532529c8699f61e638c8b1040c4454db23c8d0355392922098d2f2544798358f31c445d151b62ec5395a07f1a42147513e538ef0a63cc698771ce2dc9c95905a4cc6a85e92e28c410921aa1c86a9760d22bd2927a0ea215150cc93916e454ad0ae3886d84a4bb3542f84f0c61ac798730af2a24b829cd52f41ac9b12f27c7d88b07334c17a799070fe27d1502ecdb10a5385395e49c898e721e26c4f89709e4788a8d30d336cb70ab1c41aa578bb18643c8b8209167191a88830ca70d62366a91316e2fc41c1fc1fd1147c9494125e2ac4f86a9c648ca31470a347cdb0518db22e6192928e0a4298b72665d44d90f1c629c890539862fc6d8b72665682a2619462fc3aa2a1aa3cc9481cca74448c8444a74544552329e186a08710db0c31c489044a0e99891a2616e7d8e334c81)
(k 9 24 0x2220750ab1fcc314e699290b7204798888f34940933cc5325c5d4710971142dc44aa20832f448cbf1a60ea569460999b64a42091a2865e86516e27caf02b50721e888811564a4898893ec2dd1714e494889b627e2ec9b15a5d436d1b0a398e224719754141b62aa8236d112b218ca19410ea154978812cc494234bb11211caf08f48c4b8a301f90329ca188f0c638c8a92912e28c9192f2825f844426e579766d86d90215e9293b24628c4b8a62fc8d25e564948691661acc397514646c4089711224c739e61ce7d82b40e4fb31c38c451de48c528a314e5b86d84b96e5b48c94315a20c2dcbf24638c878f322c1252bc519110d2294539b62048d8539162cc7d95625222c4b8ab2aa3cca394112614ebd814db34e491820ca522412c3908d1662b4918ab14a3a88b8a715a43d2d15b1431b64ecaf87f47ca30a1a2228c81a96031d2914a53862504bb046a228a98607516641cef0fe3cc419370ee2948b89b24e12e8784b97612625ce708b2dc1b65d91e11ea185793f2368f87794621e0ee5788124e222ba8829e60ea4f4db07715e5d834a5a1664f47188322c47c8287741ca735485)))))))))))
(br 138
(br 136
(br 105
(br 104
(k 8 26 0x8117e14e51841d532e24aca48838a743ca593225e23c4f85527a41c5130c308752ce32c5984383c93224c55873136136878949420aa4f8cb2f41d485a4e20215e4c8a70bf27cb384c92e1dc5a51f0e232c599270ea4e82e89d31c24a4f94349c998bca5e474a09312e25f92b0a72cc9c87317a46c4991f1562924e4a388130c2aca10af4a42fcc73b430c5789708329c6385713924c9e824cbd0632144e90f2e424c8d87312eb389c9560f229c9f04289d2644d89713e1c49391b2fc27c753bc156498a313a29c5f90111e5a89385f9de4f44990120e4749c8732364c43589b2561de41cb50851324cc9d93d1465388d829a4e28cb30991462cc5aa3e1323884e8ef20e28c8f11f2ac61c619412162cc518731060ee839270ae2d43c8838a724c558812e41de4e4a30ea2ac598b52f446ca596f2c2524a98ab1de4744f92913a1de13a3a94e2364b83a91f2ce4cc772bcdb)
(br 92
(k 8 22 0x9309c94706b1464c8ad21e274319833bc4b98612e9d9270bf3cc2649296e0e6858978a315e29c7791f24e4ec3c9392ccb283b8a72d455a3e3cc1b55516541c4e8bf2865045e8b28ef2644989493b5ec29c4ad551fc2cc730a49329c88391f2866189396e04e96e958bf10723c264750994e52f0ae96747d3305392642c8394325e17cb503f93218cc392514114c2b8b50a724c798ab16e579b60930ea20e5389795a6045788f36c5b8c0a8e0b29c86da162fcc7)
(k 9 36 0x15a5b82749f06712e46c858b70d25685690b0d229c5b88724a939292e24e41150709f1f4329b61de43cbd9472ea95a4e48c4389715e47ca392f3324e4838ef0ba1242b84e8e6614328b514946c114b72522089c9690a436d010db09f47cf311f1de2764bc9485d13e4cc4d97e51c9c8930ae1148e8f35b42521dc3487f0e619c438491de4e4369b651c838f3164129274ef2964742752f12656c4b8a710f25eb689796e42c7d93b26621e5dc4954720e4bc7da5611e8f91b30c47c779560624041b64f8ed1562c8f30774ac0d4b715a4e4c287908a46859996077a564ec999390ba27caf9470622d45251b16e24a838490e4978a192f2521dc50c8d28212479893a8e16e4084196a3ec4a5075848f8246cc92907649c611961748389713e1f4088810920c45906646d5842048d95d24e3b4b890f5242cc71ab22b22c9397044e45ace34042d44f8b70d626c3b91f1ccbd04b1b621c4bc6d95e41c3286d8e610e40871a1e25c1fc5791b2522d4a186b0ae51c4b8753bc478574db16a1b436c812161647692b0f24e85f9961de54c9d95512e51c858f31b649c5b91f13a4a44787189d2fc578959960fe5685f8ea4f8ab1c49904f9390ee1b4928fb15343cb71ae51c8f90714e3bc2c8550ba4f49189316a1e41464389316e41c1cd0f23e25e4f88f8a19de7184caba2d69c97a2a68582f52b3cc3bcaf10b1264e86b8ef2ac478958a723e1de4f877a8e11ec184ea5e12951c67039a564c4339613068789715e4f45b9865082f4388b70409864385e88216e3497506959c495850611b425c618ba4f415a618b242c17ab4aba27c4e4ab284768bf1b6524c7)))
(br 141
(k 9 29 0x51aa22dc2cd2f2e615eaf94324e35d2b122166a482bd532fc1865996a1662bc918b125260c9d88f17e4bccb15324e5c8a793b186474999312e251cd489dad224e6485ba522d457cb9a7215e25e5baa61552649c91f12e2e43c97e17e1565a93324e2bc9b15d1393529792724429d4912715d2dd4305fa924c4648b9252146a993327a50c31a160b1524579011424bc3ccc92724a4658b735cbd1394cc4989c99242c4e84e2e4338731061dc56ced0bf2f44b94f1271ce2d4ab1530ec16a738fb18c26d2b12732c42cb304190b2c49e8930ee53c5e93b1662e45594e0ab4bca395727a4ed1f18650cd10b3073aa62ae9d9292a25f8a8a7a0d159d8b29217e8589da4e0e724e6889797a30d2b09da4e418b38a88e624c518c596618c858c316e478324b115a4ec95961272554559272a22f42c4b51da29c578a316e6b84c45a97eb9861cbf27654cb392b2ee28caf8b715e2cc47a862aa2be9c92b1555744e53d16a4ccab9312868f9b60b110254c4eca39a212e5e8ba9ce9388d12b21cc18af0c90d117aa494757c57ca796e16d60cb288114757c5ba520b315ea48b72ce6d8649294bc51c5cd494cc16e5c9494f5170a88b1286524cc8ab53cbc84c93a2b45bcb502fd49264db0d20ce48cd19791561425ba7217e2aaa49511421a495aba2722d45697214f256a985f9b647c1e531156244a71532628b84885f9172e53d0930b12468b85f8578ea4e423c5712e1268e9b64bc2fd0b1392acd109497a16e509ae7785c8272469722f4db2e25744a96910e13a558b52160948b92f52f284554949ce262408409174f42b45588f2722f47d8e729ea484e4ab3442e48598627225e5c8b529e36c408ef2dc30c5b8d140421c57c95095344a78afa2e4f4a18979862666d8b3899aca3450b068abe574a797e22e5d527324286488bd32cc7)
(br 87
(br 119
(k 8 32 0x107524d128247c8e9310d1332948688ba24441c3112a264791261acab87514e0c44b8550b92c41e4d107a1c63081c4b951c3451f0e32442e51720e5e8688b11325589496610e45cad10a1625a83c91e16224ca89432ec13e589ae095264b70b11325085598e15938ca89430a2184a0847ce321e45c1887f52c50cac8a1274c184ea92132174bf07910e2545189d2b42753d0992925a838ca195728e4c92b0d647c4a85516a644c197527a45c838a32f42649492312a2dcb10a10c2639860569325c89f12650c439251662466185896e16e5d897061a468b8a991e286b08911ae1724a4bf0d123e48c618ba1725a8919532ac23e688b95acdb)
(k 9 25 0x13921e1b69590708a648a31e629c958db1269e9612b22c44a86513a38c4bc8b92b2e44e468a6620ec289c9472aa4bd2909192b45c3ed5713e2a6aa8c5a8e28e22e99ace5a44cd3916143c48d1d1c6a482cd671e629654cc70fb0c72752b18541c1629985ca729488ea1e0c72e42e42e992172ac895162614b492915a8b84a95514b5c4c293951c8d0d70d72f47d89598e4bc5090f0db1ae1989586397264c878a113e2751f0ab13a2e55b0a10792e44e9292cc5a46d898a961929e9411674e4518cca6663cc290f246b58598c72fc67c27d1725e43d530b12541951d1530bd1ae4a4aba2e156738ad1461927986b91751c5d8a11231233ec8f0d764c4bc9ca1e1944045d8ab11a43c9d1232fc4ac998831333ec4789517e6393621e52c9c92b12f4cc19cfb10e48c4bcab1e651c5384e8ab14e192479ce25639cdb18721e5d8649ae2fc5547d92b31c2e4c99693065649985f2e231c19ca11e6554b793121e8f88f8c72568e8feaf8b38c316a2fc6b8e3136614ad8e728e27a4e50f19653c9489f0b11863246d8f313639c5a8d74ac2e4478ab2824a46b91f3ec2be958b923a2ac94a9217283aa207210a284469925445a89d13e13e4c8a30e312b28cc29721324a8db1625b8718b3a46504b48a4aae13e17a9194718692871b0a4e417a87a3a1a24b8b718e2728385fa524c441c949f62ce998439e625e6b85d9b647c27c43d251f62d4bb94912a1948389d08734420d232662ec4cd470d147c4bc4bc9d36c6589798e13a31cc30bd3cc31cd74ad43))
(br 78
(br 104
(k 9 27 0x10b0ef23c2c827c8f2e43f85d8c631c5a83f9025a41869790f2162c9724ec95986a196d0da186539171663bc42c2d20232aaf85cafa4c8858af9325c44a95621e21e4c88f0ee57c4184cae22acaa91f0aa17e3f8b32022ec5c9462522644a8bb2e25a43f8b92142aa33e4f9072022ec3188125e2cc8b8ab36c638ea32c1724c91715609936c751021242c8cb18e388948998b314e2ec1d4b90a20b45a8919022acdb10b28c3088f18e32d2708f0db24c9b095147252858a10a3a1655842c995bc6045114e1021462496a12942c1d1271fc2a8518ab1c42d45193617e6582acbf31c156948b55f45942cd491e4619ce0fe4781a99619c518f25d4ae8b48e20e2a083c8ca0ea1f4d6882132be81063a87d17e724d893b382208cc8e29483a93165406a104a0ad24a4190794040d5a90420f42a8189594cc8f2a49c92ba504d48720ea9e8809292ac1d42185506321c3288092a1469582a92e43cca84a4750f220c5193613632c198fe17ea389488f1661e41d8ce12a40894894aaa388389560ca0d63a82d1664c89208307a3883189224c1c8552ca0e23c86519941c23d4909f2646183110b2cc1c4a32525c96237a35687829c8519928c47933086584559471fc1622fc7f26413e5f941252554a385f9766542c48710229c48cab08531d270b913245c8f92f0f24ec132a4a8e5c57509f17624e5896114e2cc6189332c49ca19912da574308592e22ac409413324a4711272a645c8f8c72522ac618a716143ca48b32e2b588394128623c598a7246292878a4a762862cc4f8215742c8a49991e44ed550db3062ad310c74bcb8a161621265c92926ced)
(k 9 33 0xb93bc8ba964ec99899a0e2b4a8877a161b625277931246ab8811231fc664d6a5e5542c9de6748389f2664ec7d93117b50d2b30c20e6d85d9deb0852c9938c1de6192b216598619da18648ca194f2567981de4c84ca2e618cc8e25ed1f0b949c1763492a22e0b277ae212a26c938b314e654b0a0232a48cb59610f350c2048d14327c9d92f0ef42c9895108f25480a1e2c24c429c2d1723cc429011da5948fa8e0db30c4c9ce17d3bc9588d0da1e4bc8972862cc738b92841020da948ac9ad1024c840aea2b22b55d0a15444ac1b4b312b36ca38ef11a5c86d8a8af2b896930c808204c3254b70c31de2645b9562463b841c9f23e39c9103b856a5e6242a83924621c9987112a12a9893d0992445256d1492b23ca2e26c3f95128640427a58859a9241c3b8e706d3cc28d714ac2c52909f1462545d8b3164cb10f1552dc739292e24cc7992f23e12713b50d552622ac9e99924a4bc4693310224e292b793b1072aa9784fa5224e5d8b2ac239c41d530592357f12748c48d0113d5c47988095527a154a89271621e45ca3e6d84892a0a38c3524b88ab03a862949320b15247903a0ea4884c9721562c89512729c176949751224693d1952d41223a855b325d44695d17649c9ea4a4c4ef09785695549c918f323e2ac739b62925d90f2e2254a39da5f802496e36aaa6049993d0db66436d2511f13e53c4d8ef2ec0749306b42c2d476a92302a38a492f09f45c779865c81a4db5a41c5711562d239ca10b48ea1c49504ac912925c46921c284438429b64bc55a5209221c6d90216a244bf091404c7))
(br 168
(k 9 23 0x24411a929922a6588a117225c7d8a718635c658b723e494a9a865c44995f0b947c49d470a32ad472ea59c5993d3025545d8ab42c27c8f90f4ec658a18ab3ec47d410519722545f9690aa2d49e9592dc097494b924e3252f15913b52497a3a1566b97a0bd17e6147390754d3914914f2f49c97b1425c4ac8fb20e51c7392f4a42aa978c912630c4ecc3927192166b392f09f12a5ba1e1728f8a5a5251c1665e9291922549392e10f38ca3865102488f31670c354c948612de245070bb39c2dcb50c935c43ccb4ac4a44a4bf2ba5045688f24a4bc9c8839021644ec49d431024ac5e9720bd4a42c92e11e2e4c316e2965049e93939c2be4bd5324e1865c8ab32414e5d8910ab2d43087d1868f84888f0f2809b62164bc5894f16a4a4a38a70bb9466187193e41c2d47105a9424f4589761562442c8949766d81665097a2d49713d1622ac2c96925e5641e5292fca085a8c312241cbc94117e36c5da722722d4af9271564785d8559226b828cbd2720c4568972dc11e6184790226c9389f1221025a8972e4ef)
(br 186
(k 9 28 0x648649224e4539610bd2e42fce30b93bc6886891e11eac87998614e6587d8492dc1725e8b10b92044285c9222344a84894b0d14e4248d71960fe6495920212235864962b78779495a429c7789c9a25244786513e2e4524b10b92042fc9154c3245c8911422343bc9319635c8088f1642e56107d142234648fb38ca3097059324a985b9b64e45c8d20da254b893d1ce4044982490e1646d8bd102244558bf0b929c244ed0c917468864a9232cc70533b44088712a234498a71f63cc8f94617e2e9010f32c44c91707793b36c8f0bd0939a25185892247c344b92cc2cc494d12624f57d0f3284344850488f354ce70d113136c39cb315326449847a2e3ecc91ae2de6589592f2963ec8f8e70b925cc30ef24a48ca793325618c9d9170bf49c5396d12e32c4790110a25e648c3136718f21922c4af87933230c5b8588c92761e45989928c5089f0c95f42fc1b45894629c3c88f0bf1344685189127c2dcb3165194619720b936c8504fa5e51cc094910a66483a560479865185e925244b88851ae1f4ef1960912fc264b72162ac6488f10b1924ed490bd47c4289719630ce3048a72136256838fb1472dc779720ef2e485091404284950b717ab49490739f66485ea166383ecb72da2fa3255f2c21e4938ed0fa5244c8ef0c925c658b698620458a2e14e14636ca094949ca38e713645c3982549b31c31c2e49b5f41726d9de20e6183c8c942c1748534467)
(br 60
(k 9 26 0x730811532d4bf2f48b91f0bf41c4a8910e22b4970b11943a9010db2e416a2343f93e7686d9ce059a522fc971f6648204bf35c11a6488f97e4785e8d724c24e3bcbd1ae4f44794e22e2e46d8ed2142fc2e4539b62cc859a21612524b8ef11e54ca48248fe344c316f32c2cc5e8ed2b24f4a58710bd2b48f827d532ca4744a95927a4a48f8b91da5f8a710a284619c625217e565432a63444a84a4344b149d492ca1b6c586dac224e50d4f1831532fc3bd591b645c125492c2b4893a8e38c3bca1a7a1295a46da165d84096710f29ca188797a30cb51b63b4870b7a46738879e635c7d83bca1a724f45e89e902838778b7a8629d2510f10f5853105ea0e52c91a5216a2c42a673a6232430d4313d41c3cd2916f4bc6ba161923ec508ed38c3451f1432de5843453149c54c36c61850a525191f1c639c659271ae9581fd3910b49c3b90714e07e95851a7a1de318851e612647c9588311e2344298330cb90b914b3bd170bf1ce172a191f4cc49c344a9a1e4a48391d1534ac38d1f13158465ad210f4c428d3d2664a4bf8930d139c9793923e41c29c85093a1e5fcbb8850ee29c839de404524d71961922e4718e71de29d2b0bd45d4f0b90f347cc388b8a496294858a4e4742345ca4a25298901117172494d112b22e186a99421de45d3d1530a9a4ea18b4a56878b49330b1266a79912da40454d3d23abe86189f38c2fc6d8ac9422b480ac25d89e899a9250c2f4b0ace604325650b3972ac9691250d12fc658d75bc3a8939de11e6d868a3a22e5253107517a37e6488511a3bd291291ae30ca107997230ca1a560814ac5e894a2e1865c85c9a22ce8091d12abe88594312b30ce325d99)
(k 8 18 0x1626d99210a5c8a71664f41f4490b36042e4ad0b125449c4aac212a162b48c924e508234db12a3242e4d10fa2b46d0bf192718b0852ca1071264174b10ab215290d1162408cc8ed14e2acb90ef24c3245c91f60450c9798616e30c5f9c619217e5c8b11565846d91a4b8298c906d13b36c5f4bd2647d8ed0b929c738d71961b63492217e23c738651622523bc8b8d115a2cc3b8950b21a430ce329232c971845745889f0b736c265811562ccbc90b2022866888f1721321a4ef122172a496a0831725a52b14347c50c5b8933241cc538b71866d8af8e319623cb597345c4f436d2b23a4bc30ada17217a619de1723243b56d1de4884984fa8630c9794b1de838648ae94218453883ad251c5a8e71de20494a161928087790b2d2688838ef524c7))))))))
(br 128
(br 142
(k 8 27 0x3f92f54461861a7a4b4988a72922d4b089b1e6558559520e72ad3306897eab8d30bda0e0e6a4a6e1b640cbd9491a629d2313750c5045a8a71865b834c6185496e3982b95e4cd2b10725e6b88394917954c798e7256938688c58a941c8196d1513cc6995724e4aca1a3e0871b6a187d14e2849786496e2d42c8d31332a46898e132132ac9692f2324a094912f49c539c617e1334acc71623ccb890332c12c6d8b11121e4348990ba48c598519ae2ce264c914724c59c6da5e0d341cc316e16a4bca495120e61c98a562764bc4bd5f16e34c324c7286a98f30bf292324b58d725631d2709916e1ae6d8c325e1a2a8861b625e4555331375c4988f31fd1b)
(br 121
(k 8 19 0x232af97e81859a5624cbe9272645b8bb05649d2325243c97e1f4539b62546b8a12362a44bc54d192e22d41e4a928620e5d94909d39c4ccd724e25e2a4cb0d72dc13a618a7a5e54c8d9271b69596216a28447cbf34c0a946d1f16529227c9da4e2a6398a4a4658430d2f0ab2369c8b4a6611244c6186b1462fc5b8550c258458a8225e5049c93207116a559432fa264b0ab25e84b48f0db2bc36d1b11b2f436cab0ab2542bd330ab40c54d4f039a066188391f4ac2364bcae9322bca90c32ecc9)
(k 9 29 0x12d206504ac95d23234ca4857a562ec9c8b512f2a42a44f97a13e324ad06898647cb10bb49c538d704f8265412fc2a4c9146192568588666a4c929625a5045f2c24acaf1132ce4acb3141192be868aa21a42a2578ea1323e84e86323e618a195109b23254438992ac8ac9432a2224be87d2ca254264c91622a48d0c331c464b097d2a631cca8a94cd2f0688bf18ea0a7215e344b5943152574619331325e8a710735cdb0aca4641cb28d70fa2a42acbd21e49ca785499229c5a8b318e5b87189d25665828c6ba5e2b283859d1f2cc13a83a0620e5594909d1762ccb99192824cd530504db2c4648d12a26acb287350c2acbd19617a9c8504db34c17e6d8b720e9b89ba5a38d3b028a95afa5bc51aae214b28c90d126432c8791323c5459912b62c36d372922829c84e4732f41862f46496e3444c8a90f2a984e93919232cad11f2ac2b2c38af27a544a092d266838548c911f4e4c708f09b19c9686d95e59c2ac3448f54457c55ada1363284d86daa239825cbd2dc25d4509b09b36c5791f2cc324c709949c2a6544ac9b68c8a88af2342f46d95206731ca29370cb54457a561452b2544c90a92c4ca8651e42a6aa8ab26e654a28959524f4968752a231c26493a824ea5e7385f825cc31a21fc2643445889911ab89194bc265852861a28384c90754c5947d2662762be5e91915e544a994e6d8464699b61dc579431361fcab8691266243246316653d490994ac36c4c93914e5e45094f19241cb71372a2514a99471a62d46586d96e29ca7afa17e93829cb125e14e5e9ae31d1b)))
(br 104
(br 131
(br 148
(k 9 23 0x8993b28c638751762ca979920fe2a4bf2a45d8a70752fc4c8d68a12ac40873b920fe2e88733e7688d8a885f952c1a9215e4ac2ed491512fd430959dac88518a3b1219c1fd4911e1f41ce38b620ea4c84fa3a284a196223650cbd076a3a1566497f1962ecb591349c054a3664b06284c885a9622745391317624c4396b2fa4bd0b11b1964b42ac9d15e8b842d8531e514a49272664dc9c92b2a62049791718e51c9689ca362bcef07692f50c7797d2d66448b85190b15e2848b92f32495845c9d17625c51893192589861552729791311e2fcd305f9321265388715524e29c9d0a72ec6184b8aa2924eca399927c17c929460ce27cbca5e3529685854913233aa392f189514a0939172162548a9a4a13a969de0b13bc4ec9b96d1c4b09252723242045d12b2d428d4907d54c5caa217e264554a317a2ac548b934c21c3f8b90ba2c22c49f2723245e84f96a46c28cd30bd17e4c8388850742fca91491575ec428a9132324a392b0a34bc970cf9062e46191b28e2d2594af9512fca9a76a18648b91912749293915658440858825264324589521744e4d323cdb)
(br 160
(k 8 21 0x5d0b11375244b4a31244985912732cd488f14927c3a88508917a488c0af208593a5f8a30b12ac51d2d1a6186578a390a32c5e9320752c45792d26e495510bf09d2c45784c8ea1142e8ed11e1964884c90a34c518c717ab480eac488f10a31c9b9124942c96117a5d85584f9b631c698731464ec4191f1610b11c4bb10b30c5d5791433ec5a8850db45c479720b92f42489915e0742f92527623a3a8e70915444288e96a2ce69a720812fc42cc312621c5e8bb1763b4419221649789305d087474891272f48b899216558408921d40e242cab0ab2fc8f9550d632c6194361c2fcc7031ca98aab394922e1cc658831862f4478971322e49f17517e4b485038aa239c6395e146204358872c4c9)
(k 9 25 0x204bc8554792f211e318922a68e8ab1960779468e9551a62ec6596917244842c9693725e2d44a8452aa39c4493b2c4408e208db128eafa0712e4b48790725949b8ea15654c588422564ecbe92d25e4dc5099507326eb28590722045a8ba1472e52521c2a94f2861e47392b1962fc618ce9220ba5784a92e51c5f53717225e2fc2aced2fa4ac54caf96532a21c478bf2c442cc30712e418c5595e172bcaea0ba3a8ce9763322852510b27636ca191d2aa1468d88d8ab15e32d47624c911b15342c7392d2d626ea386393b474474cb10b45c26e2445c881162ba91e1ce42c7691d25a11d52d370c92863f89da660c94742749d9da9384dc95ba251cc39170634ec57aca2ce778c48db25a4acd32644cca391727646c5e92b28a92a9222e54c6553724e4eca290a1da21e6a44989f156644a896714251d1d28a45c6a5332d25e4594b916749450d890794bcbe9555842f407f5d4a4a3a2143c88917a2e45d88e95e4ecb28753249689783ec338790fb13e388bb3251d0fa156508cb14e2e49d8b55442bc5a8c71322ed430bf30c2648e96514e30c69c871562364ac87864a5eaf86b51b4ec30d2d07f23aa888e95318e23ea394514746ca492525650d891472364ecbd3b424c2f4db34c2ac4dcdb3bd39)))
(br 101
(k 8 26 0x12e26cc394b28248c329032c227431a465c4979472f61943f98f2625844e9512364a46197e13e2c57d047992b58a4a1e17a5384f97d2da2d45387315e1929b96113a15e948c345c1764385d51727c48ca31122445e89394e2cc13e979172bc2c4a8939112244710bf0874bc7f0bd97e619da1625485492613a16223694952252538b516630c438948be9925752f0c94745245d09f1d4768bd0949624bc5e84994e2525185ea3a4e4488b304d8ba5aaa22a246ca4894a460ea9c85d1da9d8192549625ed1709311d5445e947252988a289b09b2754116f276544495491514a428c91a36262959131292cd2739c39c5d8b314e24c5a8a931c2924f9392e22249b8525272824c97d2d64ac5989795e31c5a8a912643cd3)
(br 81
(br 141
(k 8 23 0x34c7f36c4485e95e16a55a3a1b64894f0913b42f93b11e2a44e4b916630c5f53712907f204bf073aa223c9d8a928642c9383f9222644a9a70ce23ce70be2ac3993b2462a60997e30c6d8b312e6483386d9923b459a3e0ba5d439ca4992574a791f1325884085d17a2642fc898db28653d290c91ce9387392e1ceae8474bd1394a4ef0bd2444e8b228655c558fb22656c5c94f17e2bc2b8ed1924ec5f477166418949532ee4e49b8949534bca78c91da49d2b)
(k 9 30 0x2be49ca08bd27a4a443d3b1512ea9b92b05e9da674b792b29e5052309f5ac2ccb11232bc6185892e23a23a859de0c34757d10f24623c7386b2522a459864a2634c2f49494e1fc474bf1431862ac579da25aa789b94315648cfb077a4649873a7625295a7209390e2463393712e2acb892b14355cef14e26c3b8b312323c2f8c91da40c9d8e736c54c4e442a6e274a092924e29c498ed0fb39d310649b65eaa21845386b12619c39a3a2e45bd230f2594a192d15223a69a721b6286918e762c48cb788e8ada825453713e2e43bc936644e48f0ab17248ca18d32ba49ced1435a42ac648a94c4504b11022742824acae93d5bca88e726225c93a768f89380f25e992858d32c24e434d2314336c5d8af14e4ac192a4a1e0c950457899246be8738648969cea489da6240c918a92862e28f855a7234c5792b1532722f50f1415f44b5613b421e7397129e282b78b926e2ac5789b8489925f85ad0b30c39cdb0c947c9c92b5442f44ac813bc4ec9b9390e744c6992b4a52516714348c4b9572261662f4e70649cebe86d89d4dc3b491aa62462a26da0617e1512fced49c2ac5449f2c42fa4dcdb4ac5e49c8b391e2649ba1e15227c91ac212e36c47ce72ae6184dc4793b09f43cbe99224e7696113730cab8931622ac438db42c2824f8a0ae22829c8bf2464ac4e9de1922fc44c44d2d2965592b1524dc588ed2aa8e8a88a991e0fe4e4ab21e5849b81fd395c49d89b9a62eaa089d9621a65489d4c447439c3f8933244e8c31573b455d2b1b618636c4788517e2e44e8933bc5490b4a52f))
(br 76
(k 9 29 0x3b4aa89f2261562f8bf1722f464894a8659c5090f0236cc96524ae09494a47057911d13e192aa94928a285290825d41b47118d49417e9490a2f5992fae886221cc482fcab10e1fc538e891d2bcb289d0ca4888e9292fa274b28ba9dab08cc8189274db25a489572465f84949d1261fc6d9ce1ce3251717d3bc2445c90a1562449706d2f46181728b8649229789d24639c7795e13a6991d5044bc2cc5fa5225eaa8b912b2f43b50f1754746489229266459ca0b125f4b2848a3a324bc96160424a5f95f29e13e959270e70924b42fd0b3244957d0e724c46ced23e51c87892a2e21eb2894a96524504bd129282b0ad23125142451b22639c3e86484faaa9795d0c959446c42ad217e3291d2c2024ba9520ea2f49506d097819cdb23a284a58fe57abe44c4a88714e04886314e1f4419560fe6d8e757c9293b13e5f82fc3243b95e3682d2762542287d0ca10e2ac4a92629c9289f2a44a446d2f2cc2365f88314e2843897a5ec21436844a5e96836c4f8b31424a4af50c48c59a1e17a2fc2b88511e2ac5092d0ea29cef0db17e29c738a591d1fc9798611d2fc490bf097941214769b627c1d4c31562f4d34e41d44bc27c249b61de918c34a45f418a823b41f51d17a2544490f0ba58819223caf21e9c91724a49c7789f14223a204bd14e42c4282bcbd09f2fc859273b44e43b51b166b485e91b5843bc4e51d30c26e52c9da7247c779130bd4bc858811b62ccd311d6544b89d1625f479)
(k 9 27 0x25e4a4af0ba2cc30cd30ee25c2bd3124650c9d90b0e70caa5e768898c94a4c724e2d44c4810ed252262548b91b68b848ac21894f5490ed29c24cef05c992204bf0224af1d42bc9f09230c5c4439c1284698790a49411d46197229c5a8a38813024f4ae9310f22e44f93a15e548948c9144b08b89291de39d3909c93e4bc42c912c21444e42887536c21ce709f2242ec599860f29883c9022d2509da9284bc4fa161e45d8d316a29c5486495e5b45549491357c24a649b608713e928792ea2bcb6989102ab821c8d98e4a54311b584494ef21ebe8558b112634c818ef09893a8584e8af5441925789d13e3a864a4619213e63902153324918649b6274988b8a160e24f8a924432442d5143c1264ccc92469c9610c918e2246d9530f2192989391422bc2845ca060ce27d611431436250f1612a40ec44b2a13e948c4a2e7680ea598ab1761768b9922e442d292462722866495e12f4a4550af172544539b60c710a2acb0a822cc618a108a29c6d8b94b4698a096a2745483a89194123e4dc9d90e2042fcab1ce312978c32622922a4db14945c275293b445c2fc63a1636c618a71ce284b09391a6154368b513a2a53d05c91f206a889da926049196907f4e4be8ef22e584288f2928769230c94bcbe854a622a25887732a5843254912f4a41fc830e749c778634c926e5fcb886b24e29c4a8c7186252768db1de585170830ba3244a8d31da17e63a160ea1fc8597d0aa272768b12ac2148117105d4bc399232c20ab4bd3912f18e45cbeaee15e31885aaa17e2a4e72451b23c8e8bd)))))
(br 100
(br 152
(k 9 29 0xe711b24e36c7991f21e5047389f0ba3f8468ea2842a6948b72bc2345510b142d58a98af2e297815246c7f3cc738a3a664a4a093b14613623c6b282244bf11b36c494c729e1d40812fd3728d0b17524a508858631e647caf8a9a5e0ea739662365589492643c5b89591b21e504b88b8b122dca490325e578a62a68e843caf2ec50424e43d0b3063cc34947142564558db16e2bd2506b4745d89513e96828cba8c716e55c9394915d46d2525624c8f9c616e05b88a8d96b36212e2a90a3cc929590450951252f04292a558bb0c705d4f52d0852e238c4995a25e3ccdb13d1b657836c8d0494bc6d0ad12517a2b49712a2ec7906b06588a3cc32c22a5e46c3f8f231c558389b629e5788d96e0f256810a8d8492b218c4088a36c4a8522eca91228b82288da925c44a95d13e53ca08b70712bc12a8b952152148c497628c4896214914c624624a38af26e3c9451562ecac8e316e27cbd142574655295440368ba598a125c9c86b09719c8f90f20616ea889f1b62365f84a8db24c4dc4b4852ec1172cc9486728e40c9b8e717e4e4a991a524790952ac43c7382fd0b40ca304bcc72868587f21e38c8b89b97e14331cdb05a5144995a08f2345095e25e24c518cb16658851a3261832d1714335c8792924a22e4f822e54a361dc1fd2b0a34942dcbd13e738579534e455d03157236494568b78955d45798e7d8254c709545c959031026ac45cf306d2bc1ce5192225665833a5e18e40c658f311a4bdb109125a40d39081137254790489022fc5b8af11a9285f8e0966a88428c715e49440a920f30e22ec5594726e2446baa206a5b8cb24a47c9c8c715e5e88f94526e2ac5e8e722e28a638a12e20f4478a290a2bc5895a22e1fc2e9531ce1e4958244952c445cbd23e1392f4204911391ce2e9374bc2f4af08bace4e4ae98923247c6392b26e5157146ced)
(br 160
(br 87
(k 8 25 0x918ed2524bc9c9251662640519329baa62b87709f1266383695623c4941fc9936c0c49b0ed0db2651910317a31c298592d24a4be92516e108b483121450c9b883aa61dc4f96f2fa3ec738c715323c0ccdb24431c1dc5930c264428429372462ad030db26c1e86396e3b459861471154450798992445698913757d490710f357c0c52f1b6244a494f1968b85e8819f630c76aa20b936c36d5308f3cc5991d18e48c36c5c8f315323d430979b635c9988d24641c63a5214311a6396e25e8b8a190324636c50cc724a45c9ea92049933166478990ea8989118647c5c94924640cbea323084684f8ba0c4b1)
(k 9 27 0x15515a09b92e97a2e0e24298109710e8184893e22e494e31371fc408a2ad636c1b85ba2639c25c8f0871b62b4ab05f966948449171ce21c8583f96e1b62149f08f30c2b4b30823022b46d09f2443b4ab1071b64998e26e18e5c8ab1322443f95f019625490e31da1225e8890bf2e438c7f08931c2643b49123422e4296e11a2c8448408da22e4b95a06a40c7d889072164568d71ce2dc928c31b6518798911862345b848a2e0dcbe8fb0b22145d0c7042862568b91462f4b487a1863b44b89220e2b44887194615c3984913220815a4b8db10627c590d222e27c2b8e20971c4b708126c204ab08191a36c3ec6d0ed2f48c94928c12e468812e454cf308317a0c88e92617a1053913e5686b20e20c6195d172524368931b626c798ab0ba1562dca308b8623b4712724482dc8d18e174438ab1f645cae86b2922b436c892142cc2e4c715d2fc4f8db22e38c9115575036c9f2ba3cc5b8bd1c41c4891562cc2e8491865d820e3cc97154469452522e4478cb16e28c17e2a88d204ae81d08a2ec248750e21b6309621b630c1ccad0971d4a98e31030fe4a4ab05d23e738b91221ce598cb0d72a65e8569131f647c938ab2ba2e4838710b24784885e95a39c3b88f10e2cc8e8309024a440d251560fe6d8174610e2588c32fc2a65996e0739da234408fb2522dc838db154448c327c36c40c6716e2e45e8839f61da4882e8c2368558c30911da2f42c9663ec658ad16e1888391d23e17ea98b718636cbb544156638590da1dc4989f199524798cb1c60bf2e4a325208f31d5308945c228639860b928c5f8519762085c8938b9062928931e630c6596636c2a61d4bf10e27ccc9291124c84091722632c478bb1ae2cc5f96e0552447192f1b61b65c8931964a4618b71ae3082e86112258823c5d09b31c4f88915340c8b88523a2ac498992b52d))
(br 140
(k 8 27 0x2e20b8a925d4b32ba514812ca564919290a2104388890ad0812c44482a92a21455895a3613e2a65746591b39c913b44ec6717511223c5b95d24a214519862565d87686d2bc0ce4f8e717e4bcb78ab12638cbe922598972362bc9b92723e1fc5687112a124991b12569989c85faa638c558b126630e4b53715e48c8f8cb40c09b39ca30972fc56871061a5e578f31670af4bc2e4bf4945d848a661462bcb11510b14ccd724e6d8478215251621c49c8912fa5151b20625499952073aae13b4953723e3026192f13b53d7115e0c3205290914ccc7)
(br 88
(k 7 24 0x2048e8911da27c474b29291868390f0ea0aac488f0c315a3b4791961967d8bb0ab0b943c9b91b1b639c949460a336c615245b840b3a0f2204308e207917430949312244af04b9751122e42a8f24bc5b8db12a545590811245488d)
(br 60
(k 8 31 0x1031f609ca524ed071ae1dc8d8611020911daa997a0a32fc8f96b29e51c448d724a2bc5ca061da7984f8bf2f239c4d99623c6182e5290da2444a8f317a6daa21da568ad20e3ec438931ce475511361f6a99370bf46c2f52b25238c172519b60c26588f12a15a4f836c8112a618850b92ec244315240914949593b186a893910a2b48e9431e62e4544408c343c8d91f1ae4bcb302992299816640a924e48f87f11a36c5e8ad12a4c8468821e61024d86593e2544789915a12630848a1649c3888514414f2cd4913e35c468711962ec579692b28b8a9)
(br 148
(k 8 27 0x11746c188611594b4b2b3251431d1324a22eb493907a146c28d097a18ebd94b12e5085082cd2f2bc4f94b4ac46cdb00c52f302508ce16632e09f57caf26457cc710218e28cc0a5a15ed28cb1e62be9c889b3a18e928958c75b410a8baf60b346c6189f17a8584d90b36c1c656c8511a4947d94f2264e40e2285172263ec469391b45f8a317a33ae20a14b48d8920ea0290314943087988ab89852845c85b8da2f40622f57120424850a72142518449b62a8959452f65e4428b935a52c9b852caf25e2362bd1717136cbd8e250c93b620ba17a9290717e24a5c876b624e4284af0bd22449d6b1071467d857986081494db5444ac49c639424cc5f9171b630c289760e228c5c428c854bc28c8d0ed1c62bd130af17a42db12960e25f8579b65eca904c81ab02544811122e41e8511760c419c8504a2a2a58af125154938a92b210549)
(k 9 36 0x13e31c10f26e63cbd92d14330dad0b7615810c721c40c990222a4d89426651d25e4ac9d8508b2aa6494f309594254cbc91d2664949691b48cc4851db508f254ed11d18533a39c9d92f27a53c9291d1525ec912f427c6b8ab23e2ea4dd0311e46c598c713724a46c44ca99ce48d4715f24656c9591f25a9d87695f5145e4a78b31c62f4478c74bd7109124a114b291d2864cc619791726d85988199926e23cb28a12543ed711722762e4bd16d51c186b89e62a6b585c52b53cc2843cf315a27c3ba4a0da4749d89117a254db544122a192330e55ca390225c9eb0235c9b94f2663ec18819ced1865ec5693b1f6ba86ba4a302308494a321e27ca794512a738408aa4e41662b4959375c44f95d2663b49b171286b68122c0b1243c5c9450624f49b86127261c4b93b57c474511762bc938184a38ab42c28c6d9865745954f0408c27688393e15a5c9390752bc494fb0f31ce2ac8d8cb20e17a93881a724dc54d2b2be4ec1751d13e36c911250c42447696511e32c3693925430c1ce4888f4945109eba21b4cc945107254bb5442e212296902102ba8618ab0622fc1c89b11e36c0886117409126e51a5a1fd0f15a1445789524e4c84b42650f2448d8af26e3b49390a15f46ca18e729e4cc7688da7649cc714f0ad494a904dd0b5c4548cb26649c8e882a482048593d46c244f321e27c5e84c9722ec578ad15209915a53c57ae241c7694b1846252519649d17)))))))
(br 140
(k 9 29 0x1511d41e631cdb2561de2b50b20440c95a46166ae8504478bf31c558751462ec598f325643ced0b742cb32dc5c95d2b24ac5d8ab13e768cb17e28c292858b89533cc811130bb3b5231390d2d6834c85ae232c7988a1da52440aca1434a45c48da6e49c778949ae2ec8f9b61614dcaf95729e2cc2095d2b25249391f10b0db35c9598eba8798389b69885845f8ed2049c8ad0e23c8a995e54836d610a3564950b917e0a90e232c4a8ab3b4c72442449887915e204999ce17442c504498a7034c810a22bd412b43a8831413cc2fd290bf49cdb21e1431665c50b24646c9c8f314149c94a92252282859de13a8182726da8227c2dcf31da2cc879032e41da524811b67382e2574ad5048d8f32ae524418e70ef47c8193921e254c3053d2f2ba34ca590328a4b4a093323e4ec91897ae2408798823b4204e756413e2fc5c9a64b48d8a913a5644e5030f22fe9484b9033cc2b45c95e2064ec97a1e39c7110f1ce6582dc578b35c46189ca5e50c8792712939c65a560b320636d4124499079a5e4a49991b0ad3bc108830ba5243bc9116a28ca19270e22e48f8af1761410fa97899a362645a85f96e5ac518979133cc204b90f32bc3cca70913bc2ec79a3e0ea2ec8d9866d8b88ef2928782cd2f26e23e9d83c93a1865184e8b72b4265290bb2e4918619de27c38a560f336c418ef236244a492b1465489192b23e1fcb58a315e27c1566d9e62745d8b32520b71e66d8ad5c439d5713316a8d836c712a42dc919de14336c4e9452563bc5492916a15a8d8a3524d715929e55cb897d2a643c778c315942d030539ce4cc4bc9f226226768bf11e292938c312b43c9b859a3650435d0332cb1)
(br 92
(k 9 32 0x2a27992f186104d68a892220648c7787994644cb384dd330612f4698090820d4328852bc34c5920e24c992a21e6928b509930c348bb0bb114a293b36c25e8398e4b5410f32a42440ea5690713220c4788d10f2dcaf0b718e388b086914725ea9a361b6208b0ada17a2c82f51b66416e2b4c75ec618bb05e95e2dc4c8a90c25f84d9612869685e8f20a2244878bb54454441cc74aced096a0e4ac87853a6e3bd8501e4ed246b2a920bd3cc30cb71de31ca112f28e52442d2716124ebf9370c34ac1daa890b2f428eb09de09f0fe2fe7795124a6d88d24620c8588f1733cc36d7909f3ec59b021022c25ea2e28e1b651c5e85525e409b12d26a43099b2361d49598e0598a1a8e494db604bb86191a20cb48778d26c4c892f1563cc858a92141e6a98618b745cc88510b21d40e24c9de4ac429ad292aa83b5851464ac7790b1513cc428c3292152349ad2ec2665e8c710a2ac4f92b0e22346187535a48c584ed4e413a6190b0a325c698ab0c33cc4785493e17a898bb15e09f45ca393931ca11370bd2aa515531de1e68b81326d97a44c671394b41849d0895442dc545071f616e938a315610754d0b1661b64e4a88ab11a2ecef29620e79879a2ec285e8f30e245d910f33024b5490d30c23cc8391720436c9c8f313a45c2f55115e97a829487d85e9322ecb1)
(br 148
(br 88
(k 9 30 0x39c28cbd29e2fc4acf313a12b3cca91f61962a5170bd151155070bd0bd1c50b0bd10e1f63f89214f1c4b88cb1422cc8f07d0d21521072bcbd11732c968e21171de388db6441247797e225b1185196188ce85197a3ec5a902054ae2554b294507146c3383d0925440e9ae22e6588ba824b4538388aa2cc5f85488917632cb52a62e21896e1472f428c4e9ae2d43ec490bd4ac1c41c52b1667385f9e60e2a982dd9d45c53c4f9170ea21c4688f0aa19c598a332c3ec8b9b107a14c998b50aa544bb0b504333a548752a22840c9c530e228310a91963c86a30ca4841cbd08397a3c97115246c478ef08f45c9188b9e62cc2a45e99611e45cfb073196538519021f64e85045a854ae20d45395509d3bcd719654c5996e30c146274db21648c8b8872364c4598ab1e62dc478cb1521961365b9ae0f31142f4c31522dcbb0b30c336c5e8659523bca7061a2e2f4fb1241c45982dd7b1e646c3a8bd0675243f89f14e23cdb2e20927787d0a48292d45d1965fb122fc3c98b14ea48ab2d64b4579232a655c3a91d1b146cb892b1e60ea97854cbf13a388548a7a5665827cbd45c2bc2f4bf25e7783c87990b1b6a491e17a7d8234bd17e5984acdb057a865e8ef1e6618890bd0c33bc5789f2841171c4a91460a4449a914219c968b52dc99)
(k 8 31 0x8106da3627c8f2b24aca391d2962ac0d6598ab0e64e9310c62249c8ed28624cd70fb27cac91d2dc16e9796a1b68984949d91b2743b4d71de164539311c64e411e4ea16474bf07689f1f645c5a8ef16e3891d2162cc4ad3121454c9584c51b31c9c8b320e73841c811613b445c4f8bf11a4ac9c94f25e524d73cc2622acac8d21042f8e710e1b6768bf2ec17e7988d1da35c738f20b72461c4228a716a49c9c90e2ec8e8f30f227c769421ae089ac28da0e5e84f8932564e4838ab2c22368e8b31e63b446ce716e2363bcd728c2623c839c79a5e5651723a23a518bf2266586d8979da25e478bf2462c29390b0c720c7982f4ed2c26b87988ea924ad071253bcd30f322e083584b897a5246d86b8bf18e214448790b220ca48ab13e2ec5e9da32caf0b894909d3cc234ef1c65f8ab0bf2bc204b30ef4742cce70b232c1e45ba2e2725847389da3a2c24f88da2e13e57820a923ecbd041136524598cb4ac99))
(k 8 30 0x17e2b4bf1ce29c4091b25643c4f8ef1465d47d91717a1f4578a78768bb50c578a31435d45951b1663bcac8f21652fc2b4bd2442bc7986aa485196a1e645c8589ba8647c468ef30c2363b43ccad524524af0792445a87794630c46aae1755243f9431e65148d9960925b99d11b0a187f11a0a6858e60f22b8ef15e5e82847930c3ccab0ca1964789d01d1b62f55d11b0692b44e8af0e42ac090f30a446cbf0bb12415a8b876a8e4ec275410ad5c47782ea164754905d8f21a86584b92a5b82e8f32e2254a488a2de1e5595a42f44e97112a5745b89b17e2bc6585596a9787991b19650c24995282564518af09d6242365789f1de2544d83d1565e8b517e114408e22fa2745f91b08f0fa51c5e88d8f332d751662d43cc2a638a2e234538b52dc1564aa3a17a32ca30e711e714be8b531242c5185f9ae0a6ac89203e9e64e8910ca5948e8e721650c998bd11a2d4518792eca9))))))))
(br 90
(br 156
(br 136
(k 9 30 0x53836c930ef2f44d8ad1962fc93a3608524c124874a4061344f32ba528798a72e41964991e0779a22887d2ac4cc632864642668385c94e2b42f45d11e48804536cd329c368cb1a43886985e90e2e45588f1964c86585e9e62b4389530d22645ca8e1722bc3390f2922f4a99072526181322852928e4d94324e738538bd13222cb709e8b929c4385ca3e30c186698db10a5086324e50c7794715a32c738b71a21c4c70bf25e57ca195121e22cbd46c3987927a5948392b05ea365784a4bd2944a49f10715e49830cae8e2638c289939c184174c723c174498a309f2bc185271a62545e879a36294d10d10bd49ca713f2368c82f44c96554c978a70a223c738cc98e6d48c85e92a554529220d318e1c86d0c628c5688514a46424871132558458bf0fa4bc948a78c22945382892a30cbc94112927c478ab2dd0115f0b918e9f84faa221c4984aa4e18e1c852a3227e544ef0c31ce8086397a0da12a35c418871cc5505289f1261f49da7e5445388717e35d290254734fc638b93444a44296e24e3bcb291916e2e48f0b92acbb10705e9968d85989512f06b88324e5e8cb15c51cb746c8385e93e10627cdb23a236738bf264294c704c92a294048c34640954fc3c91b2648f09f0e62dc69069aa6a484c8bd2ac30c22c7d89923e23c1d1660a4488ab0d25c8618711141ae5e8b712a5246d91d13e09b2f55310a20c5388f17630c6393d1563685e8d311e6d4bc82f55554c2f5013324fc638690f25444293d4a4ed)
(k 9 34 0x5046d82fd3f3b4b38e343c3c8cb2ca4bc918931760f316d23a514a92ca5e4af8cb1761e50f584638a715630c998db10f2e5190cb0db2944388ca36024a4895156604d092d0a2174a0838c7985d1de2ad1917e4c92225aa88999510ba2dc71a4a0b93cd1308917654428a52252508bd0a09da0a11766d8a99263b4368b09564aca89991869485c9322824a4890ed2443b4b70ba1425e8b9a3a83818e8d92724647cb395d2924ac879032a24b4ed3ec1522a24b4db16e4745e88b41c9197122643ce70931290a912f4a4a531253c2f84a97e23d0708744c578c71de14a1768393e09f089474a543c29c8994d252152499ce14e1e68192912924e83849ca728c318d31de20e4997a1267d9a20a72365ea6212b47c0e617a948ab1532fc498cb44c4a51f12d2529384c9074fc2a25ea1e06b3448f12b51410e898bd31ca49ce40c8c91b094a5611b4a53f13f2cc2529fa46226a085fa3e6843455912a23e8184a91b0a549ca88d316e244511270c2ae89795312f2a68d89794620c47c9312f1265584b13723654d272f41ce9192f25a4cc9590724e2cc30d294f41162dd6513e2a4ae89546446cb5a927985e82ce97a3625ea393b24617a2891f27e25ea0891a062065044792b18e54c31d2f13f2952712f4a431d4b0d712c0124a86d22c43ce72243122f43917409123d2f28e22c598ab0c720c40d232760d64bca28a225e49d4116d4a4368558e227c5917e16e518a086d03592620c9e89490e1241c97a2b4ae9491661042e8bf1462546111f56418e499032322942e84513e3c825e9fa1e21e5e881883a7e938ab05baa68d9590bd4a426cb30b339c4fc5fa3e1668c841cb712f38d2b097a3641ccb26426417e878d324e17e8f8a72ba5d53f27a25e2f4bb95d46c41d2b15617e43d8912f23e46c55953256b3869b4225e5982fc995242464c9492568c89f823c4597e38c9940c664bb1671614a49f94731ca93b501))
(br 150
(br 128
(k 8 32 0x4bc264f316e5f8cb1262ec698ab09930c524b31032941a64c91b1762cc9d8a54ac30ca110b1624489592a4643c897903142624bc889196584598c311f2ac718e726e8e8a488931c524d10b88992c42fc6b9810f232c9f8b11261b42488b13d524918a128e798d30b12ac264c316e23a638cc9496252912f3cc658731365044f8a315e584538a99371e5032864646b83996638c2ccd31032445291b1414ac7384f9262ac4acb717617e2dcc317913e508539031ce21e5b8ab15e35c8909f9662fd29129232524072c4892254b88450a20845f8448f20d42e96131ced)
(k 9 37 0x9308f9e64bc9988f9b632c9488bb021246452716e13346438a26588a1030a524db29658a526845383913a43c2053d2ba5c48191d28ec484ca8214d09f4a48113a16745c878e714e51caa94b13e49c36cd70879e68196216e508b89292925d8b89a6858a68205814a5a90e2204978d73128c9532564f4b685350b21e0e4ca82fd0b196b692b28a1b69eae2014aa8a10922321c4a510b48c17664c819623c8593022964c8c29ce05ba3232cb110a2ec348490f26042286d0b2624aaa3a0e2a08588bb2664947190f1de34c9ea92cc85245d9450ae1944e94727a6d95d0ee2ac4a90f0cb40c162a69021445c4a511d504718b31debc84c858a5244842cb12662ac718d317648817e6d88b1864744a48112a124bc9492e232cb10b2224598ef28243d512c231c35a4c9612a228e1b68c902664ae9721860621172c48112f52cae8b70821c4295810bf4a46da322149e87997621669894aa20812fc1465899634d130811624a469885176448c71722e292843c995842dc511425055913f0732dc2c4870b15443c8510f32044648f10f5244286b9461ae448799221b68d8cb17f41c44c5792921e27c4090745c10f0d742c9915624d191e629c7385122e5646195117632cb309131c50941206768598c73ec32c42cb72964f46d8851463ec45c9591f28a31cd88852ae5848d8913b4bc891a0616eac83ecb117e36c692822b492859156988284858714a4ac89520624417212694a1624a4486d88e95638844a86252308448b93bc17142d2929c0e2ca93a4089b893a5231c5c8ac91e32c42d1b0db23e25285a0e1a644c8912904f3ccab1f617287887ae221653903294284bb0248545272e20525d8a76c4a58fb4a4ba99d30250453579072524b1081162988c695323622438830a3a14d1749194321e5148e8a689a724538611126344e93d2a20d5492c2494428b91e4d1))
(br 162
(k 9 27 0x1960898c2624449327994d2c243c718a71764c4a88b891714732c4652325e39c49cdb10b2626b832c9da3224c918db1c651d030618a8996a68892e25242e97606217e2dc81196564aa9711124bd412c42a485a7a29a9285050b11b594b90a72f45082044e9e639cd11f617a83889879a4e17e20e7399622e44cbb1171743cd231271e68d8589ae31c12717658893152838c736c2a525107284534b90812264287185f91325645c558a12e235cb126441c3cc7110a4944c9652e28f841ca914248ca19270ce22e1ce898839b648cb12a25e85e8cb10717a689f60db3cc4989934c16235c8117e59441cd30da5442e85917a1628d9312e21a67d96e13213336c918a9aaa2a4bd91f11f5c435d17153534539621524788398e4fc27c8517d3cc3ccb90db276284a197113a23c9f9532622145c97615236c8986718e54c2e84c93e21435d4d1765b810cd71e60b4a89410ba92a160992c4bf91b0b93cc958d328e2dcb88fb30c42c5f8a791754ca488998e2165d92b18647c9fa329483884288f27e5346d94227a248c8b624c441d511075042a4990c33cc46d710a9564a485d2165d45696121e32c819da2b250497a265649792723630c588a0aba2b2a492b26442c930d35f41e64c92f2dc54c9511f5c45f48191228422ca918e344288688c32765653d28e23624e859132c243c4f9c515a47cbc8993b4714a39d923e5648992b0a390a63895b0a23624d4911f4644ad7d11f2562c4b89490b146c2cd191742648d84c96e858738bf18e2c4c31a2948504b14c501)
(br 186
(br 128
(k 9 25 0x1071a22a4b39332d632c598932ae30ca98548b126e97981256644625132c2216b885942497d1330922ac818da1a64ac5912b49c2fc912646387195326e1034bd9918e32c8f97a0996646594a2b26881c4bd14a1966885d0c42248188f98e27c5993f0890e4489da27e40c48af209ba5e34c638b31a2858cb52431c9b9330ba4ac7389313e30c54c9b9032660e44f9e6664528b723e5e507504089564658f30b7124599070722b42e8ed2f2a0aa20c34bc162819e632c4bd2b0f349c244c7156282264b702fced264a90f316e4fc768b1122122cc8d724e584a52a28c89e87997a2dcc89610f3544aa95f079a9228457955312918589861e42a4990b8a7a4ac3c8992a27697946c5643449592f2ca2b4838851169b854d5931c31d030c70c7565790b712f4fc6393738c25eacac2296505891562a48d89f92f2b21c65f8a31ce47c64cd120632c2dcc713f59c83863897af23451b13f55c31d895542f28d8ab1c65944a8bd1126a48ca4e0a92f49994b24e3029f9c90a22bca08790ba9e84fc8923649cbc9532321e4b0aa28e885828d0b1c44785baae16e0a8ab05a24c6588515a0842e979292156738588922066183c8a2505310bd0d10d15248d8bd13311e214ac94b1ce274991868592b0d12562f57b11b18627c769a604197a6b8bf12a1666593d2be4c45757924427e4c88f262344d48492363882cc859321e44f8e716554c27d411da4ac5245893a2948ea4e1a2264ab14b24e32c6b8770da1f4428d31662f5890a99da27eb092714a46c4acf308f2c455a320f20f24898e0994fc638bd2365b8a4919156a88c291d27a5c4ae8bd28511)
(br 136
(br 147
(k 7 18 0x13e6d899a5627d7f0db5e41acf309135d0b0311a21e65c84905a2685d10b51c39c4d863294558b717a13a4c4558db16e35c5eb122844ec136214db4cc9894709d2ac5e8b729c23e6d8b74645941468d8f352428d530e24644fcb71492162f4389322a23448f0d147c2748c92b1b654c5ea662366a57d0d12acb104189526436cbf0b111b4accb08fa5645c9115613e5c85c94131c544a10992f4ed)
(br 141
(k 7 19 0x36c57cb11e6ae8490da21491a160646987792629c42d9913a5454902f43d0d2aeb4a1c43cc428ed14e2fe859721e48e84887928436c534ed2642ac2fcdb1de1b45b8c322e2f4524d10b110b524490e72e42e4a112b2664c845c791322e45baaa2624f4a88ed4747313b2aa1a44bc95a92344508b90a7a16998319e645c52547095a5e51caa8bd2264d89990b2e65fc8b95f3521c4b897722647d9923a08f23258a6217242d3d1192dc97)
(k 9 26 0x11e32c38999292204768638bf2f235c4ea3239d5d04889e8586594e2f45b81c51901923cd88cb2fa2f4c094913a5897e6d9a63bc4d8712b651c9e9170a223c52848a92172798e71865645b90a2ba14a5c8921862e46994212627c4e88714a2f45891d34410a262409172563bc638d733246430cb10bf24465ade6943cc589231daa48bd2c2274790778bf23e45c658d717a4ad6f0816945892508508f5c4b28b124aae8699495f4b089d264232474aa9593b45089d17a122a4897972344604ae9794f43b485962153172c08d117a5648c9491e45743b4710b934c4c85514e5ec7789d17a2c51f0b90ed2456110b0769a68f885a0e3cc8b8689ce35c42cb1136162264b70d713a77841d1f29c3bd491552f2172afa7ab784f84ea5635c5390b0b94645b865962554368bd0925c44bca123aa88e61a22f423c83842a8e0e66b8f342c2e4210d124a525a90992842043d0a48a498e17e4ca162be2a8ed13a32c2acb92442c41a463a1632c248215741a2558c70f2e488598d2a65244e92b1e6ac82fd6f21631c538268a49da4f4205811a24285ea0e1721e89d34c42c1ae4d95b29e39925262584e48769a6694ae83d10a47c9e89d1c46145e95d024abaa48d3544524639171962f46889925c2cc47c4c9b613e5c86ba561ae3689312a45c1b62ac95aa65887699611d3b45598e8ca660ef2044c8b116636cae8ac97a28e68892b5228e3495117d524132a488327ab8999068a8e3bcb90ab2dc1328f8bf1968c88c8a109b2c4a886d9de162618618ed2e43bc838a354c3bc990ef2f41c4689ce13231cb74ac54c5f8912c231c6893d4744946d93f22e1a6958bca6648c4cd193cd4b)))
(k 9 30 0x47d0b4744f95528e4ec478bd0a190b18e39ca893f564478ad16e5749391b4c423a859e612542d711313ec42d1705890b2063c8590cb4aca397110a2b492a922f2b083457914a5249110313e3482365889f1221c49592310251c8b845cb13ec348e310b2dc4292515a9895228e5c8146448b942c4e88514b2942f5031961745881650b4c42253311d24c71869504768990f305f9da898d72e20e25b88e84e82b4813b4979255c4275411561da2ac63a6616679831cb755c505031410bf3ccb908146d0b08ea1649c779491ae2fc5584d13a49434cf311229c91085a5e13e5b92b38c4bc31cb71e68b840aa223a3cc1c93f286634605654dc274ab42c42c9fa3e1e4cc8c72a6316bc84c9c624ca684d1413b4b091b2a26183391d2064cc4189123620655c4892329a22c8d95116e4bc549e623a244a493f45c959272c42bc5b88f18e35cb895b14e544618b132c15232c40cbf2c5314641462ac658f35e46393716723e928a92ba5342e96126611ea4a0e102584d0971226224cc93d0ba2949195922e274718691da2643452506940ca1)))
(br 168
(br 128
(k 6 25 0x2365b8cb1c64758923e449370c491d09a195592942844505216e1c89313f174274350a52441254905d1e4b08ad08da9288828af22b24acc49493b428c8793715649c8f88f23632c568514c43b519)
(br 104
(k 8 28 0x1621ce256658a705892741cbf1565c4a58a317a9490f087a4aa495361d3f1262ac599551124948f86cd0746d2912a5c4ce82aa93a0e28e8eb122364fc5918952c5e93336cbc88391f1122f45d9891e428e4bd0f1de4ec6d93f2524cd5910f14914e5e88791b39c6da7a1071554a48794a24c298492361145d97d29a5c84bd2929246ca09552e21e4be8932b24f48f0e74c41e64a46da4a5f4229551764f427e49c448a72669498912a6751d12623a4a4ac95610f6251b10f0f32948f049529205490951e646c558a52fa51c4999d1125e81c4bdaaa474ce96216f1b624c4f987474790589e61a68389108f2ecc497128ea68295892b254d790710794946d93d21e2ecb911d2365544992f1550e7534b133a51d3142c23a2f52911d2c4fb)
(k 9 32 0x40a322324584910b3bc3c8cb12a41cbe8a117b5542044ad070db0bb41c95b0a5748d879a1e2328985c9a625465a9a1e65985f895a3243c598ef2aa41ca08ba52414936c85999176838ed12744cbd86d2e22cd8910f0db4a5610839194fc3b80a48117e1e4538d31766d8ab1de252b897916643ca08450da624b094947436c2e9221da42cad085a525748791f1c62ecb885d122475250ed3ec9e8cc851caa8a7a569490f0a714a23d790db39c26c5696623e39d7128423c53a3225223cbb0c33bc2845d9ae2ac34c4f8620a11023c88f10e2ac6b92a14aae841c859b639d4908113a1e64f88f2ba1c45297e125204b715d32c25c3cc9f97e1944e88107130c3cd1b0714645585f85fa0e2ac959ae10252ca30711467787784f8f24786b89f1192fc77979276474aa93d2b22ecb70db23616e778a309f91e5d83e956624ac8a10e222c6197d5744ac8e8bb13e244a38d725450c9499658859cc311f4bc3b94b1e649c594a68ed0e255ca792f20e6d8971ce14a3b4bb15e2ca2aa3c8ae916274528650ee4949e97e10230c66432a9a7784f88f186126778fb1660a2578c61b62cc619565ca221890a153492a522c81e494989292216519626c44896124a2b4658591664ac7da621291e48781250b28e4bc7123e27c5f835c791dea495d4444a88894d20452d911c62928e8ab0ef0e428d3d0d73cc4a55926e17628479a2611b1e50f08258839922674b087d90b4c4554b7097942929410b25e8c48b923267489)))
(br 136
(br 140
(k 8 22 0xed2662e45391f3625bc558550ef46c0f4b115310f2e4bb030a7e1628d9ae2ca4581b4ed10a1865c87d2ca4cc3b471099204538bb072188978bb2ca4cc4e8b116e12e8d93f1ae5c446c6114acc822d171626587698e1663027689d24e23c498499de27c538c7332698184810ed286494ac94b292c68ad2e20c85c8920d34acb08ab18e1324fa021da5345883f096064a08b912605531cd68cb162408b288126435c274bf1de45c5c8bb0c447c6b9e61a6504a690b11655c8b91f1dec98348859022ec459011621624c8a093a17e31c8b89f0fa2e5650cc2fc79a1e01d1322fc5da822c4a50bb49491)
(k 9 31 0x1acad16635c5d83592627c2ec851f632c1e6204d11562eccc8923b4228c31012f45294d16e13a24e26ca792f0520e46d8bb0cb2fc7d8939ae27c47876af613a23d7d04091e30cad8d71b627c9787d1228584094613e23cab52423cef16e54cb1085a92205250e26045e43b49988faf244c61a3628ca5941091274a3893ac21612750116f56436cab11b2825885e8a38918c64045897e1867390722e2026b8618d323c51c7693611e49835c8789d12628c6195b46c46c91a862cd0b08da1635cef0d72ad49055c8712625d0b1ce2b46113a23c4bcb38da2164292b09d3b54911b5f446d17296244b89810e247cb0aaa16649c998d31994ac4989d1862fc979472aaa9831871292296859591962f525264216254405270fa214538bb28e15676832c9133242c5d90715a214768d215a778248ad52d4906961c42cd30e26058902f4398c220497b326c42486d09d0c218e248ed2fa5848d94d1a4939012aa244a10c30bb16636c409e60e249c256619167686389f26c0e64e94d146214529ce1da4c8ab181332c384ea3612736c9e94e13e1c4d899947c2449302b86929c8786398623c598ab34c24661861a3e504ef2e4102248310b12442451b09142c7789f96e1c457c569171de2dc8f93d1da1c4b8b3234c808d13022f531))
(k 9 36 0x40cbf16e4fcc49271de36c6b8cb08145c9915a6c49782fe85830a022f49916540c1022f5c91de2dc699161011e630a7e0c2465ad404d49b5342594ac8bd6c4838808e325e2ecd0947072114a98d362448c308a232a2f44598130e588808891c5411815e4089204990e21022b4ca871124bc85117a18844965162624408d212b4644052314336ca38e727613297881a2e32a348bd2ca3ec879c92f26257109913ebe81c89925e1a45888fb0213240c8791720e4bc34831524288a08c228256979102768b886755912632c5684b16e20e264ed29243d010d2cc84fc958815c45d923266224a484c96216265858a5e548564a090703216ecc932124188510e21a4be8389524289794b28660c9996b0818bd3cc899473122ec718c30d24bc769235048b97d2f2b081e62f46584c9ce0e50122e36c348ed1192c5411122a4108852fa5e49108c9960db4fca94c42c48c8ed1122651b08934430c13e4c82048b8ef2864c5711b6858b11e621e899270c35045844c4a095742cd72068c8719961a62ac6d89f1ce4893328e06b9da38c558c31e64c4a0a325d8b898e0d25e8d15341272f426503038a82768d11625c42653f23e52d010d24acd490f22e46cbc8cc952aa82c41c8611a2664489070e22a49891b031238a46cc96b262505711e6808931891446a4c4ac217a19d6509d564bc8810d29e8858ac902684be94714e4f48f8bb262225250b113e11e548db22e4bc838f31262b4408692c2264a69251a25082ac618549e630287887ae212f2a4ed0799325645da262b21968990321636c518f30c322cc48912c424a53476a6e24c5897119d1910f1e64ac999652a648c4ca361e613276ac23ec839551424f4a510f1e62ac6d8ef27645caa8a114e504494bb03cd3346503081a328f8769c651c7d9071ce4f4b9)))))))
(br 150
(br 78
(br 128
(k 9 30 0x12302497e859711ce2ec5b87d1e61e4b114a1842c83514e5844282cd411412562ccc309797e8185fa4e17e5b8798b205a659190b722610740cbf21e48c2dd430b72c427c2b10f2cc1cd570aaa0624c8c82b16e24459a5e1532fc59a961e62ad271ab14b44c588a332d351552a620ea08b32c2214398cb236529320239b653c6589f0ee22c710ea51cc08b324e2e25694906a214308490b21e56914109ba6a2dc992d2524348951ae2ac7391216247c9f84291323e34d7b0850e71cc0c241c5592f264bf0991a4264a50bf35cdb09932c1e84fccb49c2641e69a88516e30cb88938da0c42cb321a42657f14a5845793e16632d4b0cb2ec4bc894a425222c488e2584248ad12636c3a87931c1f41863aa5250852c0730b497816a4ed68110522822086521e6559915e20e81859073604991275a42d231c4a8e24482114914a588bc8a229249c738f31e44d42c52721e31c578c31ce1326d90307a1c430892132332529695d41b69490a68829d89156249691b62942d16e684b889f0b22d2428624528b711e44c68912388931420c75a4692a2252d48448a51e41e5790ea112184510ab1ce27c42cd152452411e1c4492fc5d8389a23cc8d893ad22cc4d8b733a27cb11070711942ba4f96e35c5797515542c2dcb315d55c3ccabae204625232a922929585b94e296166a18cb34c2aca293716629c958cb40c990ab0c0aa64c9292f231ca492f1491e41c4b123618eb49514644a41666b8cb17e0e2818af10a4c8c712a0c4a89695844bc264cb2d21e4449410d231c5d8b1244ed)
(br 104
(k 9 34 0x1291492166d89aa461b6998931224aca3845cf328e41c9591f2cea5839b020f31cc5f9272fe51c57a822462ac939f6061a0e3992f196ac8899712a64dc5c92b1de29c8d91f5741cd0f1590ef0b50308f9956641f69aa9232c9e86594e28ebc816861127124a3a520e2639021564a44a4c31665255111f2d25e48b90714e46cad93d5d45652510a28e39cbf82e49f13524e2fd5542c17e9495313649cf30f344c4889491f28259859a5617eb8879a462bc44ccb10721624d030a0a166388990b46c39cfb0e721641c978872768b8b88f343ca51760b4ac92f544e29ad2e2574c092b09488214497a8240cbc894b320e6a483114a134674610498e62642912a1946748113b1320a44a8810fa21c959792920c4528421722a8caa4e1024d8e28f22161c8aa8612d2574c09412065e45290f10e1e4a4821124524b8aea5893110b09f5c48d8db126112a48e710b31c528af1662c4524579362b238858a4e0a75448392722e39c6d8c69662c4489021022c45447933253c978f32d243c8f8921352920cc63847a2e4492350449c5910b10b18c99099584106294538891428388588f30ca38cb24639c4d8b31073ec5191b18e2bd290db1762525994315e21c63844922252b88a0ab24ac4d90f0f242d131251492528592313e1649391f23645c559133bc27d31354172316a89d12a64dca51563cc4394305a1442e431c47a824ec48887494b888999633242834d750b2bc8449aa0591f65282d21eb48af96246c1aa588f245c35449a620f240831ac22644bca3925155664a29372563ec4dca399941c25e3192543c43c5cac224a2c4bb10f13e32c7d88934c28e4cae209242a92226214aa8bfa4e48c44cbb11f3ec64c44d2745c44c9b29634c8d9474a4ed)
(k 9 35 0x256768e71aa30d7b00a29c16711e4c9130e2858d517e399790994cc238cb12a309892b21aa8f82b25a57114e4c91f07a2143a8d512a1443124e023186858c19572dc9995914a296768309e62e4958618a52b63b4a789f45c6585b88b13e47cd50b88c26245ca0649cb102e50b16e58856a6625e76858a2e5d4658f30b16249383510a494b0b3204d4ad30cb126640c659591e65d42dca506a2149289a9aa10f1ae27d713b4b0832132248398e70733cc8f885077a166a9271ae3b4638f214309622e6a86a92629e5b84aab22d2184ed07d0715a49f0615242b45f862588792c20d4429251712c2529761ce3bc8f91b1962e444c9995a4dc1c4d712a31c3551714a0a7265030ca18695892976c0830cb11171166a9032761aa8598110271847d172aa54c9384bcf311e42ca98938b927d1309f34c464899aa2aaa486aa7e1132c44f88323628c578a722e354699b61192fc538d30b2354459ae09f2046a8711b64294705ba163ccbb04d4bb0b7554db2fe3cc6b824e9a9622bccc9471da29c6183527c6048110a5842c8a38da8388b8732c234c4294b0b12cc5d9f6172778a088528e524c74a4389164f98526646c0a48123252436cd529626659a521b6b68651da3ecb388caa62541c84d50b20e5c86d86a57436d130a5236b090f13b4ac56879a061aaa092554410e2c4999511c646c9297e3b46591724e2e45d8c72441a64c8979de21c4f90306b35c5d8c71aa1e44a951122448a884096250845c464599aa124a088baae48c958db15940c48d490b71aa8d8798b71da65835c4f8ed1a4fb08115a3c96216531)))
(br 72
(br 128
(k 8 25 0x1b639cbb21e35c4dd070a726454d2f2362365782c4a70ab2644791b099344bf05fa3654c4988926e6980885a51d1192c4bf21e2bc2fd1b0d323ca495a32c1d4294294ed1b632885083a72da8da95a63883a829c8c70ab4bc858f332a5a4568b4a3a5243c9190bf20e9a85f8499a24c876a3615a2649784c97e43da113518e3a84ca6e20e3cc4c91b286224b10c71a23cccb66432c9190f1a62fc589c61a60f34d40d679a3a27c6897e1766b86ba9a43c36cc7199232624349da14a65ac21d13b4a1)
(br 104
(k 9 26 0x5a40da5c8579da28c4390b196107224878b914644cbb0c2216539aa2a2a68282bc8b90722a82109a1f44a9c51b55a4545b129a9a81c49f584d49310f30af08931cd53a24bc9198d063a0e43c8f9752962549791b3b43546392f4f473843cd532c598bf0ed2e43b4a74e426a5c8ed0ed354639711e6474659312041749a8d51e41714e4879da29c7790b17e204a51ce8dabe24a9d8d651c2053d0894cc8986322e32c23cab1aa2e44385c8f322e2945091d31a204b08bf1ce36c65a0e3322e53904da16474611512bca685584755111645caf2923cc598cb24c27c49a6209f2fc2b9170c621c658af43c0e25f818d0b28c878cb10a21e6a847d0721c43d2310b3cc27c438af36c6351709395620c508af0d650c4d8ef40c31c859510f32165592322e8988b85d4c45446110f22e3cc77a7a156354639265d84785183549f59ca39752968388395e10e8189b23624c638898899468582690215e6585796609b2bd2f063a0e2bd1f0af27641ce722e23627c55a6213e2044986b166134638e711e5c9da6482e45589b16624c699da072538ef17e44c1b54926650499)
(br 80
(k 5 16 0x5d22c5786132a3ec9994d15a2165989297629c354ed14a47469859)
(br 125
(k 4 12 0x899725d8d33543b8871022948e8b319631c32ce7)
(br 100
(br 133
(k 9 33 0x1462ac458f32a254c128ea174208b392f18e59af646c494730ab48cc084bca08e32cd6b2661368b8558faa48558e213d1d55d125224205b51033b423c494c726e5d88b891946214c696d2aa46c189693025d4389721160ba3b4ab1b45045192624a146459aa0621792f63aa822e2c68ed3424c8cc8979da2ecae93b08b6d45c88532a2649f02fcb306b28c38cab1746b8990fa24c4f98d2f23b4ae83eaa2b083541748baea084505330c2a49621160fa8b93325452c588bf2662cc9d8a32362651d0ed05f9663b4f329636c3ccb10ab49431cbb23a15631c778bb3541165f8db28c36c598ed50c35477a461464fa6229441c5c91f2ba52cad96d292554b49572e2282a18f30ab54c44897aa22941c4c70f24dc4a91b0bb35458a6a23e1669788b8f343c174ef13539c166b595d2f23b51b07350c1de4791225e584770a531c10a9793e0ed584a59131766c4188b9112294caa4a24a40c6b87717e2ec4a8db1996c4da8b914a585510e747519)
(k 9 26 0x2ba2ac599c6478d715e0e754ca310f4d44ac930e352415b43d251351564f49f94115e45ced2eca3933089a72464c094347c2c421ea992b28e24ca09da3bc9987d15647d511b613e4bc5f8e747440a1e39c779271ae2fc6d88f22e50435c49a5e634a394924a4cc9902bc8f966478ab0b12fc6b9e609f38c769512924ac578d71ce4d4cb0ef16145d3113d28e38c998ed1de4d53712531c1da898931412bc718739760a66385daba26a8b89b16219640895262524d506ba6a32c5c8d52462ac4093d23a4ac778e711f36c938bf18e4c4a48e322e51c99a361560a318e4f9473b42e455a5e2c4a493b11b39c0e214c4393b14a26c9e8751622043b9495044a9aa3cc29aa89b60e29283ea2e2c22c4a48c21372a25d8db12a294978d53bc2ac9941c5043ccbb1354cc9c8559372a28f9470d7031a82309aa10247ca30309aa77879a620813cc55a320fa525250d717e2bccb11738c35448ca31c63cc778bf22c26c7793218e26a2e451a5e59c4bd271625542ac9a8a095e2549b8e347c26cb316725e52c79a8615e989173b503))
(k 8 27 0x1568e95d13631aa19711161e66d92f22655c5c51b24e588bb4644d5612fc9285899608589923a49c3997e24c4490f2a22ed1939c32c7983eaa624c558812c246d4d1330c2a08a09c619619638d1945c32c2ecaf1ce29c858d721e1a4ba9411327685d9721da35c65a7241c1ae2fc7990f464d31031352bc458871ce2646b8a709d82a9da6049793d2e4b49610e218d0f0819721886da3628239c4f8b234c8e971102254a491720e32c859aa09f41cc7))))))
(br 54
(br 100
(br 93
(k 8 27 0x2bc08f40431d291da22e8e86b2565089e95e5042b88741c73831ca12dc4046d8512625044393e06227cd509f1e4156448d521e38c9e9131061142993724e53c768db23239c5b8948d50ae6894620e16e36ca11e61e47d1662fc8195d29e54c6d86326a1a46195626a738a11de5145b8e306895663873a921a247c9893921e39c899aa46441c6a891a4e11e38c6a88928c8993e13e3553313d142465170a32cc2fc4e4ab16e2cc7d25427c508318a1156518ed0a2344b90ed0a21849b8731a22bccb)
(br 99
(k 8 19 0x11b1562044f8559422fc3c873296504618474a1a1625ea08ef26210e8c845a261e49395a18624c5589f26a4647695e15a27cb90b91423b49389f12a464988af45c302458c31da21c3e9611810622149e9724c442c95129284b713312a5243a9310921e4478b315e3b445cad3544c48094125e2024fa061162dc4a93515a0fa7195f2324c49d8db28e1d4618d51da9c8618a11412bc4f8ed17e1125c8568f2344404950ed1a29c8398ae1dab08448a124d07)
(k 9 29 0x23e0ab41cc3224418949372a24e4398832fc2025f91f1d4658808752a2134a788308e59861094a0e46c8c927226214418cb16639c8708785ca0e18cd112a1d44f91e0f21d4d70689ce32c6b9260c342c808bf4f423e80a562324a4599312dc18c8c97e39c989021e4238279661664a88507224c6184a95613ea081aa2f90f1ce4f912126166858ab24e2fc8c89f0e64784f9312dc43c938b319695830c87912112688b721c166809071561c447c9f35ced10b093254db061a3e43c2292b2363549b84992a36c8c9271ce17e2988f1ae53c5995a1660b3254658ed0c62647515728c2fcab03d27c55cef1262ae2e5390d51da818b681a1de43c6b8932062144f8810ed2e4570479462365f8cb2720ea6a93d1da30817e59a32254779172a249ca393d15a4e4b70f319653ca193d17e47c9c8ed1aaa082dc2dcb32643c90114f2ac4f85b9261f49ca5215622e3bcb708228c808619ce2026b8790d740c5642ad132024f8809964484c91f0ea2546b8ef23a45ca491915a204989472a240c80a56458344ab17243c7788f95a156278b30612dc2dd2b0519ae8089f284999472523190323e1dc4584103a126388569aa2ac2b89f22e3443e84791b0ba3583888e0e222e9b8610d14a4c489f2a62b48d8852249e8a891b26e4a4b095303a1e43e93d10a3543a8ad0c64c53908f93722e5843e91b0d6388512a64a4808aa1661668c89f10a4c4a89413b41da27d4328447c3089491f2064993d08943c18475262284ef09f1da1844c8ad10a5845097227a23655c839431ce4bc9b96727e899192e228c9a94b21e1dc289312565b95e0ab08b27c9d93326e45c7794b25e56830cbf254202459232764a4978cb11e18476917101254870fa12928c958b323643c8b9721663b85187791e0e49589f21428ca109f2dce3)))
(k 9 42 0xe7404ac9493b4928d50993cc2c8611561d41a6948470e653c8b9b62b44f8691de1b6181264558b315e184929a22ba345430991d40e60b43a9462bcae8ed142448a19aa1aa4286930c6b830cd11aa684c495922e1d44f8e332c2845e4a2889236688f20ba1dac4887196494428751aa564a49762f22ac4794910e4ec928cb0a245c6a8e70e23b4ac98e1da62456822449c559da1864c90f27a132809a2202b886115a684c487516627c34a924a81866988f2642648b25651c8787910632c308c72040af34483880a1e5643093215e5588114245c778d70ed31c718bb13e2b4c486958423a6aa0e1cca293711e36c7392f1e63b4659791a61f4599a216422855872124e88812c2144d0844a52494a489f3122b43aaa21de564978d71ce29c4c83bc6a89923618c9e8ac9da404d1143214c30d531c4f8750d2684c484c857a02948688c749c3b44996618e2ec798e70e74a4508690ea27c6d90726c56a7212731c9b8e30924e4799450c226535079051c8e93913644d291da1dc3b47d0d346ca28ab15323c3c9a21b6778818ab29e4cca391f226564878392043bc4d9161da389321343081c97638c3a89f0d24d4bf04a4b339c8f9171de27c6982bd0120642c779451ce2045584495325623ca30734d44f91710a61836cd12fc32cd509a4f4a885f8c21a42ac751c631c5d8ed5043541425589b126204ed34227c3a8710d2624a0a621da13e3b45589324e3ccd320239c6d84797e564a893125231d190309a65b82b43549f12f1d5511120e43486106a8630a21a4738b725238c5d9131b69ca820e25f83a90a0714a49590f31a0c47693215a63831d2728e408839a610210b3b58d112654a889c8ed4bc204e715945c638569331764e53509f4a5190db18621e519390519da30cca88b22e146859471a615e959410b24c84c9562ecd107798631cca8b7216664ae8c09026c43b551284b9))
(br 66
(br 128
(k 9 29 0x3c92f0d116436c6b885a9a22c959412dc9184bca147481834cb73cc26c4643889b24e2dca532c2dc4f92b0a224c438cb282344bb0db25e2ccab09914d2dc2889328e48c798712d2464448cb1765055d0ed5243b42947692717627c718391569487523a1c43c91916e5f8768d12f21142888729a5c48c8490f236c2c942694658bf2964bc938211562e21c845a724644981908216e4485b9da124288794a4ae94931c0598d64c8af3448c8b73124749588908b32c344c71760c42a9312ba1c4e710b1ae27c478791765242b8e717e38c8c8931122ac288c7099474950591a422cad0a316e35c5095d0a311b2dc508a510e51c99aa624c2b8890ed1ce49d2b0b31dc4fc8791f2be50c8592925e1d46b88914a9b868a0e17e4f85988b23c2fc4f93328e41c2b937126a48859b612a5246d89f2b42cc4dc8c8b252439cd116e4ac4f95e1664dd0309f16e718664839da32c799452522cc8f8af17e2943b4738f32522fc51a9e4f49985f8a618441cdb282146689761ae2cc9794d20e42c4d8b72ac1e418849ced27a1764785320e4a85597e12a4589e95e2661d4ad0569160e82ac9512f5c44514f1294cca105920e1f4248979daa082c88b294294d131cc9)
(br 100
(k 9 31 0x25639c8b91d0e322c5c4af1a22642049ea921ce35c9389f0d52ec6183896e284579da159344890688af3b52f0bb0294894a48d8b9344b082ec5915a264610892dc0e8176a09de0ef2dc5291f4a44a49b146498344bb24e23c598ab16e2b4b08450d1256498a20b708aa08ad112144959251324e46d8ea272345591291765e4518b914a264228d10c42c294a322522828b8e7232998978b8a521845691d30228c999c61a21a2449da132136768a31a2172719021aa2dc7186b1b621cb08210af3b42283e93e4cc4a4798592ec38c8123a5087688124e3449e92a8985d98515a264ae89312a176254d11294cc4a4a31171d41d51f05d9a21852716e0af146689173b418cc29b13026849e85d83910e1ac61b324742791f0ea4acae8952844a4b0ab21262825d8a125228c6d89526c13cab9592824f48f96d15a3bca39332050705c97612a49ced0bb284524870bf464838610993442fd4107522c7788f89517628c719592322e4a4851142344890b911f3bc4c93115a28c931ae2322467792f0ea1e6a184c9da2849895e8184742ea5203b97e1165c9de0ac839172dc478470672ac08c79204750092b42b42514a2543063aa6212a2b4989c61722684c84213228ced045a522545c9313441c4d70711a22884a93e2821022789f24c50427cd12242dc779421123443cc68a522e43c8950515246a85196e24a50d310312628c9760bf28ca49572da4fc8b8db132464a087227a4a45682b541224bc9610f2074a4845852912688391494c4072bc8d12548c84a85d204504528d12e441c9e92f1b61b64bc752da55c4a9421a25045b86aa627698e14a17e16e948ed27a4646a8b30452948b17b16647cc085fa5241c8e8ed16e5185d0a3224294d111935c2dca11850b)
(k 8 31 0x1769c94918640c1891b11f1025246aa0e29cb0839d1f57423e8185191f41c4a87693e236738778ed44c34cf30ed45c28a698952a648c4d93d1ce3547694e0a25d9a20e722e5248d9da2ed710688f31da40ca70452ec3a9420d523620e9486a86348c31d170af44c5d8619e6688ab16e4489191738c4a49b91712941c739e636c9189f1261cea68791722544a4d50f32241ad4109951c27cc70b8a92564ed3445585c4d52ec3a8b71ae8585c4528991726891714239c18cd50d22043a8b70c3624ca9a129a38c4990b43c09f254498d32e25046a8493b53123a1325c4ac84d0ea47c718ed2921a62dc605851812e4b889f204578c70612ec98889464464ad)))
(br 93
(k 9 30 0x41c36c4988b93e26c71a523ec87838d2920e3b4cb0db4c41aa2a647a9a0c4ac93540cb114914949c8e8fb23e43c8984103a1c4126aa94733640c8e841a2643c958a71e69a93154431c525512549289385c93711e878d510e1f4799852520fa8f91d2263ec209314e4494294438d5146648b212a1c41c40a4b91469a85d0d2494658f326221d610d50cb2c40af4d5511aa649250b235c4a8c72243b4638ef18655ca18cb079a9a3543e90b1de1046193e1032c4af07126a528534cb07453858858a9e29ca309f0c43548906a6049c9610b24c44a92546423c5f9252266147d8a70b2254438a52b4272a894229a2541c4ed1e61ae5088f2620e3324a3137063992839793321a4438f327a4a42e9191626185190752441c4388f0d431c4789aa66b08a78589da4c4b087729240c639960a34d4890c34e411e5895a14a53a02076a0e12aa8a0e4e42c87722e3ec4d913354254cb06a1342547d0d522e329251e623a2e93127c20242c7691726226c9f23c224ef0f32fc3b43195e2cc5389a8652e413e3b42e9951b6a88c30d62cc418af10724c4d86191e2a21c54517223a43d490c345c26c4f97e09b54441d1d2765fc27cf311e2fc659132460e2858635515348bab229a9896218e2d247895284d1)
(br 99
(k 6 28 0xa618c4989b4043a88f14942ca783ea264ec4591724e46cc92b214a949250db4e4524b90716444f420493a52508649da29a3245c8a1344344d508b94d2b5310d532c2e519)
(br 87
(k 8 21 0x22623e8789f22e124166528ed11227c9c89b0a536d011c619223cad09335411e80a320c91d49c8591da2fcb91011da296b084ca6e1845c89f1aa689310c328417252422641cacb024bc8b935324b48993446d85c9f61a22a887a624048c89f2c51d0e21924d91f30a1629185905ca729a8a515a284524ef14e132b089a8a691e80865a3211e4649aa2e1865649c8a51424d4649e64c42fce340c135404a517e624ac9512a623c988179a227c6a8a11c62cc95)
(k 9 30 0xa487d0be42ca994b12647cb11b62248396126e284344b90ee172539391c61666b84c8a52fc285311192543ecad1de2720b123c9b9a235494873a9233e318779026181188710f22647c6d876a0e478598b218c224770894d430c3f03b17c718588b929c4a86899609517d2b0d51a2778769ae0ef264688ed2fc610991922c4718d711e4ac1ac9296629c1ce599961da5f88914220e2367390f2b629c9c89514223e41c4084796228424c9914e52cc310f18c23ccb0c92fcd10cb0d12cc718bf26c224538ad3bc3bc2c92b13e38c538bf09f2cc204d10c65c8e619214e408db1a23b442c9f29a4745885891e19f4dd530b949c23e6190e23e598649c632c54cd70c335447c859610c913e29cbf0d13b49c93d09f3542fce30d11868089591f48c658d743c2e4688b31c6284989de81814294ada60c2b8a321e29a6891d246294498f310745c186c18d11467386899617e43843a561965385f9571e62ae5691911b3242b5171de2027188f94a10e2fccb0ca17e2b4918fb0ae15a8b9720ca2fc68a1e13720e195811961186189f4ac64c5f94e3985f89922e4dc2b87710726c49841c7127c2fccb09f21c27c4c9ce1de21ca508c9965389e0ed2e428d071c6254568a713246426501101294988689423ed39354738bf0a63ec879612621ac2fcad25645c13e8791715a3248d9192264f4cb0d12c24c8a110e4042946112a1963b82c4bf0ca354798951422b48f0bf28c09e5891238c7783082c4ed32ca749c22e3549c91911e544798991da4048f93e2545089321630c43ca326e10e8386d90b34415a648d10372645888720e254bf08f1dc42c6a8a51c67789a88c99653a06216294538a125232c809ae0589ce45c8f9012b43989b2b24d4348951722843b8a51320cc2c4870bf40c1d4ef0ae1de04e5f8b938c405390b113246c9310b2026b82e8d114a2e4a72cc8b))))))))
(br 156
(br 84
(br 128
(br 118
(k 9 25 0x9789b85b88e34c4188295651cc71e64ed1b2062b40d65797e20a2fd0f0bf22c49c594a98830b74eca69470f34bd1b15a15a4597a1373cc8d8ad48c46c9a93b2064142fd0f10f34c7388b2cc46c69a321e610c7927e1a608f4bcbf24e26e5b85792f4641cc3308b2c234d230a291a1b51b0bf20c1fc8d86d166558478f225e0c29194d2762ac938930fa4ac5b89b20646ce30af08f2fcad07312f10628c939c621e69869a3641c458ad23e5e9322465d89b831c872b48792313f3cc5984388b1245ecbd07326418ebd96e23243ce309da1eb08bd8a71e6534978bb11a1e44bcb73122cc8291e0e6276918bb2c243dab0db17a20e639221371c6ba98926a4cc838b724e43cd5a8e13711e8f90524e4ac2fc47a1e2cc6389310f2dcd315f23c9d8f35842189503e1cc198a711648c4184188b2f44c8639264ac2c26d92210e4d86388796e5986991a1e51b1a428e36d1f1460e25e9931a654c478bb27a24e4fd0518e38c5b8a299931e6745794d2da8d89a8db23e2ec4dcbf2ac1b654c9795546d6111f4ad29)
(k 9 26 0xab35c4a4bf46c4a4792ea312698bb95e2cc988bb13e4d42cab59350694a4478bb09a5144fa3e23695891a060b748c54ca78b74a4b596944c35c94a660bf264d08b2a529b85f8999ae26e689350994fc83a5e1322365f8ad1764cc69a3225e27c9a98e1a214a9a89499648c988ad176226578a78af15a5e848cbd57414a9a92b49ca482b51317aa985ea7e27e6384389d8e687832d4d464e709f8359161166b94b13e2bc979332f46985ea0e0fa5d8b306b32c0668d88d97a41c64d1306b2dcc494f1765f88f91b29c46c599a224e36c5f9692a61a28d92f26e52c46d2311f29c51d7b17b4ac99a5226a5ac8f93716653ca68a717634c99a32798839432262ac4488da56514718438a31a65ac7d1c65b88b0b729c4f8690b72ac29ce714f1325784d54f4bc54c4bd4f4a4bd11b26e53cdb15513e49c8995317753c7392f06b1a49482c91a0d22389b04c8fe1ac8f14a14e4bc9f8db1ce23445ad64c4bf0698b710736c194ab1c65f8a51262b43e8795e414e1465f88f0d23685e87a5e45284c96e34ca689192b634a285e9791a648cdb05e8479ce41c5b8210d234c4a84a88a5149929aae8948fa1e4610469a6294558931b639c4587d2cc25eb5979089a36ae9071e651447822d4539c49d2932c234ae8792ec5745b84dc7d53c4988d9b6156528538bb5ac2dc6131c0ee5789798e2322bce71534dca1832d1318e2fd0724e1b61e6839a6127664bb4cd05))
(br 104
(k 9 26 0x28c39cab11f31c0490a68f8b392632c4fcbb13f27c234a12ea6a83552919224c850499923885994615e27c77929265130af18e768739e61ce2ec2f97e34c5388e89faa62462a63551d2ec1e53d19624657821cd510a2fca28f351c5c8a996627e2cc798bf19628ca28794d447d3b0a34bc29d1b0a71da7387683ea6e23c658b934d0f0e70a521c5c91315636c4f88992614e6584c9de11e5f87d9124585f8cf92967cbf26a534c495d3b43b49908f5d44a4c90a397e23c7787746c46c948650ee18455a3a26a998264bf2bc3247789f2264fc9992f12a21cba8790c92bc930bf15302b97e9484914a7698528a1949991b0872bc498d634c2e49491d0b93cc578a111e538a18af1a628c959332264bca691b24a2e5370f332c26e3b48d94a15c294ab14e11e468870724748909f88f1267698e09f4743c8633124ecaa894a4a4d4a698d2ba5dc579451565da0e0a743c6d94d1452ec99a6221e19212621cc69aa36c3588917232c4288f26e5788e8b3196534479161aa7789b94729c3b53b16d07228c6588f26e2667788ea0e1263288e94e23a6d92b5d422c5f88e8c95d4a38a51722ac498d525e7988f88f1962e49b94d25e29c79a7e1963cc5393f4c503)
(br 100
(k 9 29 0xbb12913d4cd8121e5aca2889a9e38217650a0a2644a48b08b38c474cc9da3324fc638d5082414dea6a15e31c9fa3257420a3b43b51960497927206ba841c1b53526e2fd811b63bc959452ca53c4bd292d626682845a261da2851f2ba1423ece30475811ae2fca792238c779452ba87873a328d925071b322ed490768e756c918fb27a51c40c8c94747ca28d525e4d448d2910f1533b44a91920a4ec5f92f1b61da559652f28d8978979f63bc4f97b09f43c46c9798e47c54d1910640c3b8ab38c31c948389563548c8db1c64bc4c9351ce8988f8739da1da878a3a0613e8297915e36c2b9161ce27c7d9032ca0e31c49a9161da4c8af09f942414778c71ae9489faf24988285709a40c3488d1aa36c7993b12635c778e725e0e4898ceaca63457aea5240e2768528d715e20a5f8c71de928899324ec4fc28ced4642bc6b8ef2763cc8b1b61324988d8f31263487691a39c4152f10f3ec6a8738d50e231ca4a6a3323545298d079a4a1b4412964bcb296d29a2148c88792a1ceae89f8952767d93d47c915c43c88989493720e5796b25e2264c92728a26e24a89a3a1ae41cfb2ba28e44d1b113126684799072b256d991251e64bcae8992368c8918429234950f09318344c878a4a4646cb595d4f44657504104a4950f232684999662ec5589a93f2dc2cc432922f4638b394b41c9484bd1b10a8e8598bd28c20e3088390f2922dd1d4f423c9508327e23c4fd2f27a26c5584a98e2f4712b212f41d75041a3a28cba87124a81851d0f15e4d494975156474bf3b415e929590a63549d9232d643c93894a9e6649791b1f6574ba94211b1f64a48e8b33b4a397510f4f4a78ab26e524778571e62f4818db24e2848991611e24c4f88725246c4bcfb1563bc48cb72ea1de488a127640ce35842bc5582fc7d2eca693d116514718718d5916828459265748c891a361e646c40d1f1ce4ec71a6610538c928fb5d531)
(k 9 37 0x11b2dcb895f2762bc9bac2634b682452f26e4391f12627c2dcb798d1265b4478e27689796d276ad94d0bf292b28a992f2ce254518ef0f227d1d14e2241e4bb0ca40c7393315636c658c70f344c2fce3024d3f2ca2bc9392f17139c349da2647787394e1dac68979662ec448b72f232d05018533414558e34c454c22ca325e4ac7791318e4cc8189923629c8f899a0a224189aa07d41489857a6e4bc414ef17e17a5d8d727618e26a46c8e8db30a1da9fa0e4cc3c92f1a63bc20e8e92617636d1324e48c41c4953f1a646cf31aab084f92b2263bc518cb1f64dc978991062ecb09c61b65386da3e0e216b2f4b72e248c738a310a1366a8b8a8e58424c51d2544c2f4d312520e8f8639533ec2247d95620e4585395e10a22c518db0da34cb31050fb2dce31e618e6b82153f0e223c518fb1e65d94294815a1eb221b42686510a10a228b723e3ec3486342293f10a322bca522ec149650a21344491a0ad4cd3506b23e3eced034b22d88214a11c420a288ed28e2fc5b88d0d25650f24a057a66498359f617a718891762fc4a51f0bd3cc1b53508b3b447c2f4ed24a8782f4ed09124d070e304d244716044149e93f1da41c518489aa49c8f8488e2133645c13625949282b4319223cc8f92515641c478a31891c58133220a349590f25d50314a12536c6a88b1473b43bd2306946c26a5b87143c1e69292f1c643ca10879aa48cfb58408d9da5946126627c559035848f871464b9))))
(br 72
(br 128
(k 9 32 0xf45f9352ea2ecb09b615676923222664578b307e12c14863a5e1843182a97624cad11a06131c5913515a7386d9111b42ac7194d0db20a639422c218429a92021cc73b4ba95aae8294294e714227cc70d235c2b8a311a458428a31c61d4468ab2a21544146d2ea18eae85291627d410ed0ea48c4389f14e24cd30bf14e3b46b9352ba34cf30d31f416638ca39652464446989b2fc2fc369b6194468ed25627c9907686d25e638e311a1d44c9491e6574cb08f01d54147c26a3f94a49c3c97e53417e4c907126234a9a2617e5792b21e23e7683cc768932564d4a990f544579761da1dac4a3632c4bc8d98e6885f85fa0e0725788705fa3624c7993227e544e711f27c1da8da1e1569188f91b16628c7307315e2acad05595a0e4c719612343ce305785746116b2fc1856526468a364cca89350932ac4f85f9c623635c730999b6638b295327638c6384da5e5449a89f28240ced584449110f30d70fe978bf0558f326e6b85595e28cd48751162b839a461460e45f90e0578ae518f30ea22c298a10a44bcad1961a60ae49c4597e4c8a889397e4dce309795e2fc9a92726e87854d0f25e2bc8f93524e09954cd71e64f84d8cb0d72bc438e321e2b4890d323613e45a0e15d1da3887d20a1125688b196638a88799074dc458c70c70b2c48cb13224ea993121e48c2a9ce09941454d110995048193506d2acd288b13d3448d664bd)
(br 104
(k 9 31 0x5781cc2e4d527c3894b27a1a64794723632c2e451cbf0ed3244684f9aa7982fc9f4ec1aa324f31b414632cbb2963cc4793714a51c6311f1463cc7697a23e2cc494d315e4c8768b323a51ce70c92461928f90a15e4d52f43c6389a95626a4989aa6636c0fe2ecab1261e6a98b918e46c6588505d8c71752ac57a3e6a87987f1252ec388b914732c9797110a3a8b889f9761084992526424c9aa6617e354658851325284683cd352ec24c3ccbb28c9986d1965344c8b890a5d4c90851aa3cc99a7a89822cd524634c388b31b62ea4c86a9ce584a98f305f2fc9b8b0a5e2666386399636a42a820ed0b9a3e7990f4d4cc9432c231c9b89aa6654c9d851a5608f4948f8ab18ea594d0f326a54c53a4e07a4982fd3546c46ca892a1da1ce5951f0bb5bca895307a584db0799768985fabe5ec468750c64ec8995624c7787913222c9f86495e34c328a70c936c8d85f9ce32c798cc97a28ea987698e8e88f8ae85587a155351de23c899274bd0705d99217e4f8e718e54c9794d1da18e558931b69889191f1073b4a68192a89564fc5089b1962ccb5923474778c7153246578468ab29c2bc778b920e31d470558d5474a695d282554a993725644c8792327e5b4938b911e26c778634bc47c5d8a736c192838d50af3bc474c711d36c95857a46264ae8851662e4798a724d03)
(br 100
(k 9 26 0x4d8b305ca22264464852625793b14223231c41cbd5d439c83aa22224f88d9de236798cb07f3326d88b24e4ec3691328e3ec838a346c1fd371ce0b90552bd3508d1b41dcef14235c9313e08527c4ccdb17e0e2778b30fe0844d4a52ac2ac4cc8895e5045c873a4a1f44598e1161f4950b91562248e88da0e2544f8a5166126474a11111749b8a3262264bd47c46c8c9071963cd610572622e4929191460244f81d14a1b48f1263bc6d95e39c6387513623c98855a7a206928299720da828cb21e27c47cfb0af2842bca30af2944a88b3540f221c6d91e14a9b82512515127a38a7e12a1883e9560f22e8174299562a89a94120a4fc8897220e7d836c308bd5444a89f28c48ccb13d2140fa44d3f2922e44d90314a184828ab27a36cd513722226e3087d10e39c1f4d51961b64784686227c7d8739661112acbd2bc0c26a85d1ce464929071b623c26c5310a2acc72ec20a938af2620a8a0a28cab11e9285da3a13e196a390e0ab2bd6b0c74ec6a89397213e9582f4c724c23657a5e18e2bd1911b24e17cbc8931461ac989371962ec4388f2324acf312f48c25e83a3e08746c4991f1e65985e9ce08b2e439cb312a146398870b32642cc399ae3cc4293711e15e6a85eb4213e1ae5e8d526e23d7104396615e8388f1ae4dc4dac287820e578834d49890512a20e146579562cc659370e620e354c740ced10f0bd0bd3bc7d8b314aa888b2664ec2f5231991664397512549c214458612922945980e4b30c24c84ca061665184f9965f85589396653c928ed1f61168792323c32c77a6e17a3bc478b318c47459d112463b47d90f28e49c9da3e2a255c77a5625e0c28898e05ea4a4f92f2762fc3a8a514213e4c8b3a3e3545c9271de9f84384597e8d85e8cb12f31c4c8ab24ce3)
(br 136
(br 106
(k 8 29 0x612bc3a85098e27c3b89b24e21c8781d0525e89511e29c5185e8932b4528538a11261e4478e70c621c6903e93513e1dc2f9262c830a8214e7d88b1960871260244d98e18e5281905254431c792561a4699da0950ee1fc2b4a715e2669591336c4789b13e11a2264a98e43c5284aa7a0fa164bd13f12a4745193b4c4bb08b14111626c939512925e9c615f19947c5d857b0655c3b9491260fe2aca489b126234a735a6149d9b644c7d9351162ca82845a7a1165e9720ab29c5ad052264bc4a87d1310e424c612821e45686910e31cef)
(k 9 31 0x17121c5592f2666149a8950ea27c28644ce71568f93d13f2ec2b836d1d1671daa99ae12c4381e4575dc8384d8ad31c5d5410c718427c8b0c75242ad1d2f41da639ce0bb2f4a10bd0bd28c75039cc70e5190bb1da3485d9511b64fc359751161842aced0ea1cc3c8768db46c8d0db18e53b3203b4bd0fa558a31361e47389f1de1da59b321a43b42f4ab0c215c579762a6459191f629c9311b26417a39c9192f03494e558571e61ce3087d27a1d59911b2644f97e15a1261cc518ab0ab3b43e8879e61da4f8ef0f322d9910e2cc2cc990db2fc7d8499350ee1d4918871e627c4c8b329ca39a61993b49185bd5f2f4cb01325f8ed1f6b399715a4ac5794912f2ad9929e1329395714e1da6393b019c9f0ae264bc93d0d222d992ae29c639de51ce306395a264918e70ae3cc6589f23c3285c4e32de46c918ab20e1dc7384144789f1ce1c45d8b229c9a87931c23662c9e8e31766399634ae8831d752544644644f81644f9666988328e47c839270fe29c918ab0621964a8da8e2768e7176ae85d9e60fe21c918ab1e62545997e2f418e5989511b2d6534b899623c1fce72463cc31cbb05d8b255853cc738c29cbf069a663b4d497a1562bc539430e22fc3f8bd2642ec2ec8daba9ab325281164f97e2661ce11a5397626a8f8539165049785d93e14e499b61ce29c4f98e08b1263bc9793347c638598a65e84f89914e5941093338c01eaea4fcc729643ccc8bb1c4578ad14e39c2f4a31e62cc27c8f132768738ed3ecb9))
(k 8 32 0xab0d521e0d65e95f28e3bc738c70f32fc34d071074ec9794d12636c3cc43c389da31c778144ed39c7d8d317e18e27cbb0931763b43891a0da2ec558bf0fe3bc6392f2b423e578ef093184458e709f3ecd505f82bced166c88d0a822a8fb1a6224b28421071b4990f30751da1fc359191326d8d310f354a707da5e20e6d9131de22c44cd30db31c2f44c97eaea6a7193d1561d4ad98f2d651ccc98529a2349a8918d512626627c4694e39ca3b426d4495650049c6c484d44c89f2f4ae8b3a1e48c8c9271f650c4788d0ea7684695d2ec0aa684bd15a214738bb2661d44694d312d88590ef3421c64c94931227e5d91926a03d2f4ed2eac0892935083a4a5e86da4e1d48c885505052e41b6698da97e5288f819961294391610a52cc6910f5c438c76a3a25450931)))))
(br 60
(br 104
(br 128
(k 6 19 0xae9b9230bf46ca998615e3a8799372ec46c930c321c4d84c8bb27c4dce70c332c09b29c9951436c7384c946144264d31cc264514734d42bc7388f2cc2642fc8d1ce2bc478bb214444c710714621489)
(k 9 32 0x5790710751c6188f1962cc738f327628422246828cf32f44988713e23a998db14741c1a699a6a5385cc53a224746a88731c1375acc4a3a36ca389326632c838fb25648c8185088d494254c711e3125c94d1d10aa48c87a6a18d136234d50a619c4986d1724dc388db2463cc818a89471b621c6397e32c3cc8f1de11e838af17a6489290a12a2b65c87f13b31c48c8f1421aa5e889a6636d11123514bb0af03a95e20e2bca710a27d3317a22c5193217a02a93e24c8184a9de6a8751ce22c698bf166c48518512e443ca70d52846245d0a31c4624c726e2143548f06ab128d8625352362bc638a129a47507046b123125c9f62f4ef2aa4ec9795f24617cab8b3172234738fb17e29c459070a31aa9a9451451c428cd30f34dc44cc711e2142f5315642245d8870554dc3e88787f3543a8c69263cc28c6a8da16663859a8a2144784f90f2547799217a23a3f94d0a33542bc9326a46c4293219211a3bcbd13243c9d91d0b927c5084f96648c799430a712a9388d9672fc438e70992365ac4749330c30c730b927621c5e8c32ec3244391d13e39cc709515f2bc5d94314215ec18e718e24e5985da766a81d4951a52e45e8994d51147c2bc13e3558d0f326451879972246478538ba0bade85c97a4d417a6988b5142ec8543c6385781cc5d28cbd8bb08b5144393715323c474c71530acaa29a8390732542e54729a2644793e2150715109f10728c5da6a4742e47510e4ec2885e93231c4d9231a6534430c34c44ec9892306a98e8e94d0c721c5e8990994dc29d4540c08f49c958fb23e2f45193325e5c88306350c3f91b1ce2bc2e87d19617a6185c8e611a498870bd17e4c8468e721e4d8b691b17a57cbd88385391ea994707f2bc4d92a15f1d4438e70c64ecd502512a29c2e49b31c1444c9272142f4d3444ed))
(br 100
(k 9 26 0x828c203a8386d08715e27c494ef2be30c495052460fa5f9761167182ccbb43c12a5d8d51722b42e41725d93e29456a0e1760d72bc935ac718838e717e5188e9793b428c578c311e2945e89f1661452504984f9da8384a0619332ec6d0c41e68f8bf23a39c3694933620a39d1b2aa4583b49f1aa23c828bd15a2944d8b304a28c13c6f4ed23e6348b0c22926352543d510d709508d15a2a64a93e1071c4b90b92cca498507396630aa21c6208a4b1a7d82f4ed1c64ad750518768a32e4474e31aa414ba8611de35c0db2e5350c25d48e94d226414af1254dd5108281830a8a23a1c44a8d091d524850610fb126948e312a2b46a91d2ea6384786592a54ca4847a66514568ed18e5d447c76a3610f2564bc8f93e28c938ef23624c919c61763b4854c42e49f1069a88f17e2cc128710ba1f44d4a50a531c4c93d06208d2bc5c87d0e2132158da02b1b4ad26212628c9507115e57c6193114642863a9219920a4f8639361865784a9de1f65988298d1f4254a5135184bb0c75d4116958569de2cc47c7798e28c27d2f08749ce30bb1511164f8f31ce36c2ec7518e4bc6b8ad89f2bd570bb2361724c45d9261cc4cce32ea132518c72f511)
(br 92
(k 9 21 0x2b2525611056847392f112624a682f42f551184429450da948584bd1aa1643691325228830cef17e49ce312947c2ae7980e228aa28383695a286918779aa14e3486394a226739050a7515350e720a7d894893136294538af0a22f4a49da3388b25e135544ad11223c4d89314648c54451ced1c41098d14a2148286929a8783cc928e70ef30cb59474a49191321e40c36c5ea0a17a528850114bb4143695129a4bc8fb321266a88d9c650844c82b4243c4486d0ea624a691f1da8c84789306d90a298298fe4f439cd51053ec2eca30fb29477831d2922c14cbf0bf3cc29c252499b647c7d9a60932466a9c61354a4a883194b28c998414256643bd3d16634c4a4538a116624c568a531c27accaea21418c4f4932a2a48508c710aa398614211a5385398e0ea5184985f93e29c7991614e1586da4e1de24c730c31469797a0252b42a80c91a1b4738930bd086388a393615a578f31aa0da4785e9461b61582359912623c528af2ec23c2f422d271c620c4793e17631ca507123e498c686d4644ac368a515a5b48d0fb2564daf61f62b45e8732861ac528490a628c8c8d5136084293b511)
(k 9 28 0x4bd0525451857a5218e3a8690c76144c94240c5982651f24e4fcf30a512930c28905224468979232b41428295930a4fc2ec1fcc336c8188d1b420a5d9ae30a18648c6392a3ccd30451e66584f8af0ad38c63a6a26a48c6d94d1761a4938c70ea39d490c30c711b30cad0d24a46b8450b21b45d9353b436c11a479da3cc428e70da4a4bf40443d311aa2f40da27cda9865d4168571e63b46b8bf1de36c248652522522927794324e1da1b47107f5d42d67791d2ea7197a04a4784f8db23638c518a198629c9381a4c33bc30c870bb2cc0ac9907f18e38c3492a0b2528578e735c236619e60b2254d507f0c738c1cc931de186538719324bc38cd50a99de2548f849a5e354ba94327a18c3f9465e9420e32f417ad196b11e38ca12f2087264b31f61ae768ba95e2fc56876a921323a8a494e0932f4718aa1428088d34c22c3687195e9a856ca11ae464164d31e61ae31d0104a9867785d9b6142254828e715a30ca7062524468931da2fc8544409f9352bc69a0235c2ccd51424c82950110a28cbf15951c2695127a4a4638bb2622f561))))
(br 100
(k 9 32 0x11138c7d90723a144498391a23444f8a522640c8e9050ce254254392323bcbb1261764942797227a5b86385d94a3cc4988c9863bd1f0c72cc2ece313d0bb4a5611612b44c84f8d123a40c288b3132184ed4fc3b4a3039c9b4fc464ed0c738c3a8ab4c407688a1b4528c247c2dc7131c4c8d125212a618bf0e31122649495327e5c81fd112aca4838d1121e44c8f8d12cc083584718bf23e4fc30d7131c8791312712638d110b9525830ab1466d8689de0ba2ac76a628d84fd2f10e1c62ac9791d22640d1f09924a30ca308ea3644871aae2524f444d252066146d8950fa5d843839186ba84f9290ce688948d112a3545586123638c552844449f9295b40611f64a58512534426c891255c48195d0bb3b45c4c295a2653f146a089488d16e0c730c4389314627c559c62544a450c5ba229e84f8231c413c2cc613b43b44f8a515a20c4ca560da18e718830ae4746d98555c18e308b927a3cc6d8ab13e15c4aa922220aabc86213f3b4829114c438c5f8c71ce2dc76876a623a86394208e20a43c638d50ea1744aae25244d8a51721445b9121da2cc948b69266882dd2906259cb895d2b24942ad192223b45f9755048b04644d8931568d88da8612a7d89f2da2368998e15424cd717541c9388d9de6ad330c725e25ebd88727e3ec6b9070ab59c8d971068836c9b2a6554c49591e64bc7523a8982ea0e1fc344a522406b4f5112c227c508ef57c8190f2622820fe688fb08d1324ac8d8ab172345671114749f846b7e44c1268995f0ba46c6d93309252c3a87f3bc2247d91622246d0f2060d6112778871562348ea4a1071f63f86b10e50850a628f83bc892e25b84746d464112b8a0a25e4154910715a22cb890521e40c8c8ab16e27c469412627685c8f320e4ac3588f1de24a444db1ce30c498b713e2e2294d510e4643bc44a0a0ba57c438b717e36c768fb2ac445492ecaf)
(br 104
(k 9 27 0xa70ea494b91425342e95b25e1fc578698a50ba5c45088713e4ad131962cc468c74a4698c341c6593d28626c5088d312504b894d1262cc8d9e6126918bd873a3e87853a0610f20e578c31a62cc41cc73b4172579133ec2e42bd1f3540e223c4d8b31ce3bc6d92614a248751292fc0a524cc71b626c24c26ce72bc1fcd511623e519721862fcf316d18651c2e89f04a5742fc6d87f2461cc4f88714a3a9750411de9e84c9ce092308c709b354264510995c44794e1321247985d24e48c4f8630b239c898db0ea4bc30c3f8f31ce599420ce14a458a38388b331c1648f2a649c878931466985523625246c9b059932538948ba17e17e639231aa41c418a70c323c1654d132154af3b51108b15e1ce2fc6986995e15e2b9321c42cc610818b26389485708a234a294d13e31c3986511e3cc598fe1664982cc519322bc7388f18e53863912808234db24a1ac539670c65041e661a7a24c2889b1aa2fc518872023b4bb05f83098646c6389313e8892a0f328531)
(br 92
(k 8 27 0x2ac4a4db1322947d8b710730c5059912340c41d4d1aa20e4990f2ba08b1d519031c5daba509751a62bc3888b2528286a877a4643c819c6186538e72324ec318b711a3ecc71320c429c638771de164d329614e23c5f93d1f639c638559868f85b8c31b42ac9795b29e534299411f651c468996b41b46a95e0198ea2346a93b29c8b0a74a444c368a317ec289e8ae84651f16e6986655d22ca72f652c898af0a751c56c590fb4bc2aa51db327e9486d079a7a6188a2560da7788b2526142cc9318e27a619c60db1aa538ab28231c7d8529865da220d5132132509410614bc0486d0622ac3889e94aae84d11a4ccac86da52176c28a0a32b081aa93845a464fc5da223cc8386da5631c7d90321e1a11d5190c75341143bd1130c9298152435489)
(k 9 34 0x14e2fc499012cc404af09494a6d85051940c4f8ef0a50af354444e708b2ac778b713220e21c4f88a164a38a50c626408a5396e35d1104fa0255888a464bc444f334c5743ec6ba225d85386aab661821c4acb710531c56cc311610e29a221de55888a461468e8bb27e40ce32840412cc39c3bc4bc9591f2367189e9a6474c309935c31c7797636c04530c59354a10b746511206b88229015844bcb891f0ea2ec55831c7f1764145923a40d310d315e22c8f8a72c20481743a86b0c20645d8590752dc798e304530c6b818cc32648e942584a0839232368ac8c2a524c46191d2e25048886994a1884441de50c9593318e5793f30c4f8ab1b64c42dc5d0ab35c156889765086d9a624c2cd1925436c1a62c91d196584b313e40c4a9da0598a536c6b88b07f14e27a5b82bcdb2ec0e45d85930d1124a1ae30c80a0a29a1891d0738c3132615111a63bc31cb70629487d9aa5096128224c7691a0b2254949011441c6889011411846904c839d012b23cc8d8ed20a28c2dccb132124404bb1aa34ca50a25745923a142368091de5c44a8c32241ce7d9011e624c4f8c3111414445851015d44053f0da3bc458444bb186469031012549294123a144768692323884045d88712b2dc294c313336c4cd31284e884911629c289192823b4348254ed0d23ec898bf10e4ec619312e253446aea55492945059414b091d2b422549)))))))
(br 84
(br 162
(br 128
(br 118
(k 7 20 0x2764aca1846af21e6b288f16e15a9791b14713a31c6a446a364cd6112f5d42e29590a256a48c284c8a75e46488f1e6644d08d328646cba87149cbe85b97925e2a6898ab2c234d4d107236b484e8a9a0e4d51329229c9f8f31a61acbf0c71a66c51b30610a9e97718520e134e729625e41d1f13f26a4ac8d4a42fc83883a4e5e4a48839b14a45252f0c946c42c53c4da366384f4b74dd05)
(k 9 30 0x10b1763cca58712ea11f3cc23e1c455a369489f264c89612ea52cb390327e4dcaea0e1552dd270f323eb884c94f2369997e1a6be8948db166a690f1350db0db26a5b90309496e79869a9643c9910a2ecba9ae14b1a53113509936c23e9a9e64cc5d95a06d97e9482653547c9397d21e6889f84ac8f9326d85f9e62b52f094a4e4bc6b893a0e6585f8429b614e574b58952dcbe8469a22ecb2832c8b1764fc6d8d15345697539c1963e8a731c1e439d352fa50c42cbb1351166d9371294bcb294d2064ac6142653547c8784584a97e8c8948b297e8d88c8949ce4d4979960e732c6ba62216535752c45c41b6948b711443ccb2ca9e89886d88986d4a4ce83108e2beb086b90a1ae398392fa1c51b1962324a4899ce2262fd350e7226a686b897196a183cd135b43cc9a899a6e8f82fd192365684793e1ce32d2b0b28db46c9a89f31c4f4b897d26a5350f04ca6a574a78b3a6e5d43cc9b8e72529f8c707229e9593d2dc2be13d1b0622363c94733a5349596111b3445693721e21e16e85a6a2668197526247d2f3244ec9a9312522ac2752f13539c4fd8729e2dc2ac2fd3f1e62cc538e710f49c49c89996b588d85251b1e62cc478392643e88d94e39ca194d126a9816e5f90f11254c49ad6534a489f15674cd315d1369585f91b36c16e34caa8a128623cae91b0bf4fca9854d2936d6b2568384fc5f9c639ca497324e4c4978a71351652fcf311214255498a9e17e559434dc36c4284f93a256a697616e0fe558e725e32c4f88712613e29c498cb136ba83315a6387391929e4fc4b9271b62c4a188d13234c9b84995a27c5aca70e73cc31d07055a364dc8992720e4bcbf0ab226324bb4cd05))
(br 140
(k 9 22 0x249e6093184b92562244ccc724a18e9486b894b22634ac97f21e4acb70931e66489488ba0a658878b71352fc638858b735c594c910f19222ca6926b0822e2748116e6a97d20a132958b29ae47c1288929a3257503cc648d719648c5bb021ce415292044494d1aa1a435c3ccb097e5f49497529a27e828799723542055712a1950b46c4d4879c60568c92166a8db17e309760c91c4859e6414950b70d4e099113e2269585b976176268a712b2642dcd70b732c35465a0617e3c8a49332364fc9b92326a45c7190b0cb4ac8f8859ae105354bb2744145d882a5620a7990329a3bc9f91f21636c650d513232ce099111e2dd0f2c40890d72c216e87a6a4a463a1627e8290238c209a615a5346d96108b9765344092911636cd52ea31c8188199616236c498b71763bc55885a2e1e64f817ca755ca682091616e71a0a0f34148b8ab0f336c7d02dc7d22cae9330ee5844a56510a2b4c914d0b71f4538ab2fe21e7992b46d31)
(br 148
(br 137
(k 8 24 0x3e832c8916642c810c936c6a8b908131c5f841cbf0992f4978d50bf2dc958b93b446c6388117e2e427d910bf3cc7f14332c32cd51262ac979071714949f13620c3085f9e62cc1c8651724e84484f8e26988f95729654c979c62361923547d91731c17ce712e47c4587f09b1564784788520434c9f0ed2dca1023c9d3542f4768e22144c9b117e324798cb1c63c89a85f93e1c43285b9e613e7788ba9a1811f4d884522e64864a562241264f97a09d32cd52c41167685fa4a184c986b1261fc46cb11aa28424cc71721369588d9663261362cc8b25e7983e86b22e2246395f08b46c978bf24a26ccb12b34cd10838498be49c8f91717e4e8e336a284e998920a3bcbb)
(k 9 30 0xa1a7e16e8b89331c4d899076896408b311e20a6482594e1925b835d2f45c53c831713cc5f8998e72c4204db1de8d85892f1deb5841947191342829352929388b91b16e24eb595710a3cd310a792f46c4d1050fb4bc2fcf31de5588b94b2469284bd1734427a8da3e0cb25e7d93f1b639c5f8bb2aa3bc9593b24e48c4594316255cb58f31a6bd98529a0bd24a5088d092106428990d72dc20c511591aa2dc9f05b942388f31252fc54ca38bf0e2308638bd11a2ac5b8bf4f42fccb07927a5d85f8f317a34c2f4db1ac10c7393d6c416e6b8db15636246cbf0b75643cc8d9964f426cbb0d751c3e96213f24a4acaa89735c4c9b12865eca38f334234c2ca5e0bb23e6d87997f2fc24cb12aa2663cd2725645c564938c71962fd6b08346c564268cb51c3bca3a5e34cd109f415070594bf3cc6a8ef22e31c5e8a104c96e10e5584798e1564585597e2f2699ae0bf1666b94d17231c508c20b745cbc89f2c43cc5b8c722e2f4a68d55ec10c8d85ed7149446cab11b38c1f4b105b8bf2053f32435c2184f97a2e446c929921e66993f4cc3cc638d329c35c35c3e89f134798c93a6262538c294230abc8c2a662926987990aaa8c486da4a21c829871071e4bb1551b61e4498b318e162478b908d932354459922143549d0b12ec798b8a7e29c9b0b71aa324ad8bf28619297899a0e11766d810d53cc1aa79a7e2626986490212545c9194b2862fc7992f1a6b885b90718e8d8d75ad0b))
(k 9 42 0x10f2748b84e9765c48593d1021ae21e0fa43c4988d2c4cb1b60b11c4f3071584538639a205fa0a588d70d123c858bb18e2acd88a72c24e89590f2dc344851571a26a8344c90c456832cc9102354558b73ed310918b32e227c308711322f4a191f42c688ad17e07138c798e732c8b8b713a09d13e0e65b871a9a2ac32d750d512c4790b0e35246d8879061b6354ba92b3cc414798e328636c778bf40c2f51f4c44c96213127a6494d1c645d6120e4581564cc3e89e2fc9ab5e16210c5595760ca68e3324568b30ca4ac1ae3541283915a8597a1342fc6118e32d311323442c51f11f3ec38a858f31b62f44c84d58413d42d31256264308b10e33ec5593b0c947c8baca0f32162f53129c42c58a0a1aa32c688c715a584828992743b8891da51c83a3605349aa0622c125050d73541162196e1165587988f16e8d88ba561e68f96221456a620733543697d2be524bc881216594a693d2d24d4768ad132878216569023548788527a49c978d13626487710b1da2749eac211a508fb20ecc84087d9a2ac80ad46d0b2662149e8cb1764bc6899229c9d92b10b40c7d90516945c3251f1311962b49a9023b42ca345311f622e9787910e1c44090514e224769913540d549c4f95733a4bc1c51711b08d14e35d175c40c26aaca1e6818a199628e9588da3e1aa43c8190528e9aa62344d896212f10f22e64a622dc408bd10e4ed611320ee36d2320e534aca7e1aa22e4c8819b617e4588909d2ac9e94723e08527eb89312565646891f3243451b11a2dc3b4bd29a928494ed34c5c913))))
(br 92
(k 7 27 0xa69351a28988f14636c2582348524c3cca510b1ac3c8689f611a3486a9da1465e87996e0f324c2dca511220c958a10a32f4610a327e4f8558f320e50c8f8e716e1aa4f8a117a2365186888b22638c7397e216a5889a56085354fb1c5290899daae844ced1441a2998f316e684cc852b0248c978a68d2266928689da4d4b08bd0a33ec9e85121eac8879022448197515d41441549)
(br 174
(br 128
(k 9 24 0x12343c9b9735c47253b2d229e4edb1292286b286db128d891a0a1b6838e7082a4639ccb2962ea092525890e232c918612c2246538d11ce9385a5270e748d130b099249c8995f28639c5e8cb4cc0bf1e69fa4639c6b8c73121793cd2713f32c22c56893a7e4dc39a0e15350c838cb43c55c519271161ce9ba3e1431ce2cc6b8a713e5e53f19631c87ae29a83883896e194658d88fa55449c992f2236a499d29a3cc8f9621a638c21e5ba6e31cb48a994746c41d4913e47d2b07990b3245f8bd14632c36d231a60fa308ba89239c4289f95a4d42dc4a8588ae23632458946192a688d8b736c46ccb14d39c3248d95a1944291629a27c6d8bf1ce47d334c44ac9893718e55ca38d70421da87895b522c41e69aa3e2c29391b08f0d22dc98a7a26a7384cd0520e27cca95333a51cb08ad1e65f56902dc4ccf367c638ad0669a84fa7e26aa98899b62625890f18939c414cb2ae46d790c4a36a493a1a629e8592314e54c59854c858e74dc4f873a3e1ce458919ae29d3f15328c21cbf13725687856a962469992714d32c46c2dd4d24e52cf31130ad0c744c6b8a715343c8fa7e2fc24ce314d52c998a31962ac79a6a1132962c53512618c828ab1e65f49391b27519)
(br 105
(k 7 34 0x10f5344389310627c4094b2664ac4892718e1de829590b703ea5e82ae22ac2b45b9b616e918a708797e36c9194d2565944894b12635c939e615aa6a1e4088f31a5b9652925642cc15a599027684ca4629a9281163096e6d8590bf20c4bc9f13f1c443c911560ed2b4c70f32fe9984d4bf18e2ac14c35a5e6b8b88b34150b0c71b6564799432468fa3228422d3128e20a6593d1f641c6a8bd)
(br 130
(k 7 30 0x26e26e64a36274bc98d1122c44f86394d204958b12be2cc6d91b1925342dc5f9dab88275814cc3b45908f184488894fc3249917128c46c9599616e5e46d94d16650cb89e616232c99a9649c5da32554879473423029e8a1)
(br 131
(k 1 0 0x10b)
(br 158
(k 7 26 0x27e38c4793314e2ec658db2ee5d43289d1ce17a58864aca236b484590a564689028b8e726a4cc5396b4c48588b2b227e648452c212643c5b86114e45c07a21e4588ba7e2d68d8514c46889b11258937254214a30685313245b89893a4dc409b621c5e865354d898924a29476913)
(k 9 39 0x4c51b312264aa8d524a5649194b2a610c9784d50f4fc2fce30c9584ba8db0c90ae0bf08f2c51923e534638bd0b13ccb28d54fc2fda11194941c96e35c988fa278870b12445292f15609e244991314dc16ea1a4a1752dc5fa7627ea78929660b294a928953122144cb321611f4391191942c47997a12a6a88c98e10ad08639771ae4fc9794f55c4d4308911aa2f54d46c47c2fc9952cc68890b894b2c26ac2fd531de16eb29ad2fa4fc2b4c7464c48db1aa0e49d0989164fc2049956455c46c4c4b096e47c9d8bd27e9a8bb18e354a707119243c308a75550b08b079a5e2fc7d29a2542998d0ab27e38c478b32d25e4534c917e32c329652c44e9192264ec4c8bb49c14a16217a649251e652c4f8e74c497873a6a15a4bc919654fc3cd5909d2ec2c51342c9392b0ca962aa91f29a9985c5350f317110b13f2ec649aa1c6659594c44c864aea262b2865aae624b12261c6236858c7192a6885a4a14f42c43d4d24a6249da4e2a6a58564a693542d330d547c5088cac28b80a34945f91942cca98d312564a692f324b09a122e2ca9f8bc97629c4489d0998ab1c645c6b8b312a23d3117e6c4b28491326244e8cb17658a9209fac2604798a326652c5f8192978a71061974fcbf5848f927256306b894b43c10b4fd61524534b10b72ec2e2a6aea13257c8b91f2465d45d8db17e49ca794b26652591054d3525e8792323e17e9991b22e4ac5389a98e49c9d0bf21e4cc558a32562448d85ba9a2051313f13a5d427e3888910a54c95ae247c2752f2663cd594645e8a12aa76947025425a9a0b42897131a59410a161b44e9692b2584c48538971de4ac4884a98e22c1b4c929a2244f9aa214388cb28e21c4c844885aca5349aa4a294898ed3442626489f14e31c45cbb11b2dc45c9d1a239c439471da44cfb))))))
(br 128
(k 9 34 0x9389f97126243caf94342d3d13736cb29032922b44152b056a0a8c856cab96729235c428c729650caf87d14e4cc82a1640c738ed15a32c8392b232ba85193111a294388b720e26282aa60db27e6147995326649d1b1925d43cd0529259483aaa0bd5f4464ed58427e27e69a6e26e6d8ad17641ca588d1ce2f49990325617aa48cb1373cc648b58b721e4eca497541468a9a2663cc82927216898b38db24e27cc79852f654c819492c232c568e71e64cc95a8e27e2aa988d12564cc624aa92b4ec8394747c13b54cb884153d4fca715631c10ad38731622488d1565ed3d13e5948f8a50f25c4a593b2a6584ed11f28c5843284923661d490c211b1ccad0c713b3b4298a32d647c7d1270852928d91316247cb0af227e958aa8e226e4fc829890fa2ec5e8c90e224c4f8e718e2aca391f296988838d723e2bc63a0615a2fc638d313e634b08b14cc3cc8d8a320e2dc47cc730e27c584615341ce639968e88d86519641c2689fac20f311b41c76aa62fa5b89e8828e29f8cb2964e8a787163420e39d8929e4dc9fa562aa52c9b8a99bf30638cbe91d26eb092720e50c959134cc3cc838d13121da8d9572e252cbe86da0a32c41d2b1611245853f0b70e249c959134f4b286a045a7a9f979256344a5882a662aa76b620a71164c4388c491d1f49da3632c54cd8a664f454cd109d5ec4ad8d0af52c345711852c232c8e85eb3a1f4b2a7e0fa5287a2364cc6395729e4c4a390b26e47c1f5130ed47428ea99b6226578a3ae25ec32c939162369e8ab876ab6112b58bb3b22ae5395f11b584a18ca96e2c29e8939616c4a7879835a0e51d7b0e732c36c7d11b2da68a7e19623279a9642818e8d91d0d22348527a39c46d331ae2f4588a329632c54c5853f2fa2f4998b141c41d7b53529)
(br 140
(k 9 26 0x2451b494275132be45c42d4b10553c9d1161141e8951122155909d43c13a9297640cd082169f90321e2649d9351c51d0716344957514e1224751f5c4998858bb5947684884898e2dc244611964d4ac92953459549053c929171c44486aa16114d098d17629c3550f5c44751f09140c635652663b4a4b0202dc9aa521ac55a161aa2549d23a3883488b24c2749914e09344ce309d43c4a4a52065e435c5d9431965f4d09272361aa4d50f1491b649d4d05fa169981ea06276718c2060c6143d352fa5b4a494d23a1b6c682795745c2449989d2ecba88513e0c26383125276ac229e13e2ad0b2ca18c568cb06da0a998b092b24c42cf323e2529386aa360d25950f0ab40d310f313f0bf594b6a5240c8590f12235c32c2dc659052646d80504224451a6a0cb4d45b4bf29e1143d0f326a5d85298d47420a46c878ed2dc7992b22e28c226949960f45db7a4c416eac90320aba842c991e613a82a921312ec82898a5211e8584510b1ce2988bb7a29c42c6b90f31a64cbf95928653c4496e13543ced0b721645887a3621616e82aea6a8878baa1624e5d929534b1)
(br 148
(br 78
(k 8 25 0x6d95320a20a5da4a2c49e97f26e4cd3f1de634a19310f31b62fc4dd2510a26a83898a0a2fa9e88296e8583bc41a1617e79ae232a4ed550a98c729e8586ba2e57c578e727e0b70e6414bd94f2664fc55a162c4ac85917e778d1196a58a58b73ec3bc4954b26a4f51302269aa66c193d2e24c45f9051a652d4708385baae26a79a2635c7d93f04d8e2829432629589f850a0e20e589311563ed1f11309f0ed35c9997f41c11e3597645c658839973cc20ea98f35cc54cd31072e672c5991728622e79a7e2867d85b82fa2ea38689de1e6988988f341426a83a3e9389d8659ce36c2946a98e1f6439310a742c234bf2c211255885885847262594a797e3ecd70d32562fc98883a8e11e7d96e1b67684fcbf3cc1ce41d2b4151b)
(br 66
(k 8 24 0x12706986aa7e98855a3624a6da16236959a1071644a38fb20e11b3244f8d326e2368e9470c941c4689914e2166a8ed5844488285f8fa1081acc70c736d170959252668d8fb44c19236d1b2663ec6992b23e11421cab05b8fe598e308d9924ac468531f66382f94e2264f85991650869882a626586a84f8e22dc528fb2ec142438930ed2663244fa260fa528898820fa8284b13223445c659f620a988988ca57849889a3616644cdb11341c658739461b6a58d31073cc4fcbb13f15e438324992aa34c538229b627c4594714a2ecbf3442fc659071c423c930cab08439f64ac208f31ce41420e2ec958e71e6ad93e0e451c4791a26439c6908b9e653864835084c88891da28479)
(k 9 29 0x449611421c45e94320a4c48f88b10724a4c4b08769f611d1434148597a344d5117216528359053cc41ccb4fc20e9f8fb0b72c29e85baae1834fcf315e20e928a310724e2568ea0a0ae89b0e0e250c98893112146508309aa344528839621942aac1a3a0e2b88c1a8e1b69582dca3b067d8859c61a27989a955286898a38d118336d17131312196b0a7a29e5ac4797914e3b43247d14a4950546c42c998ca84707144d1b11b2266588f94610b194988871427980e2d89910bd554b11423b42b83902ba36b096d27a675070bd2241a43e84f4b11c48e86aa622f4768a162426a8d91d11b3bc388870694ac9897122e2c21e638a7eab83893527a5b4bc8a71da28e1647697a8283551307d62444d0526247cb0a9606aa364dc8b92b22c798a527a38c8f86aae22dcb0839cb0a368988da6215ea582f47d8ed23e5649ea0e9d86aa1617a52c8e95922641c2096d27a2bc449420b129e42c2c97a1f498a0a218ab8a10a12f4388c89aa5649e94b1074fc829310ca3452509a8d71de8d9611de8d8d1256474b88ed28e3eca526e2ae92864a3e09946c9e8b745c07d44c6595ea58528cb1924ac4f96111b3bc6b94621679821d611a22848e83941c42c2bd4b35450c8390b23a5b53f0898d54746546c738c912636c478f327e42cbc9071a20b41c8ed089a6a42d611420c26a9651122c25287a0d142c8b8fb2fa3b4216b08b0a263e88e8ca0e21f52b13451c41c2650b0ca28d6116247ca591d2f40fa4747996d256354711324c505095a51a623441c4ccef0ef36c9d93d24a2c2a591f0b0865b2638c23ca12bc69a261f6b8844caf4144753111706541cd113b0b1664698ef2862841e52514e0d71e428498943132594ceb323cd332e23443e83d42c54c3251322e2c45b9912624f4658fb1314148b0c7a6641c769a32a64c41de99a4a1de45ca1b7a1a46b97123e42c9398755d8d)))
(br 137
(k 0 0 0x0)
(br 176
(k 7 23 0x9ea3a2f2988db092afa858a491624ca9ba627ade83d20e3ec2386129e8d8859436d40c23c91736a22c9f8b723641cb6955654134f311d51c4948b97728e50cb693338c474d503d4d40c28ea9a1f6d08c69da6482166497b1141e8bb14e32c1490362443c9d)
(k 9 35 0x1310b8931274468c93449391f23a4140c2da89513a1945b87a132324490a12b40f47129a05684abe95722e244a593323e554da9811434f476861142534cc8d5149344c8b1a1a2ac83b4928bb08a0f4268210c2224a69a28388eb421a515706a957274d28791e6878ab10554d1714622e9b86a90b4cc4cd4b06a93a9383491d3ec5f49ba061f60e343c9d26640d2b03d13a4d5434c48f86886a8bd19236c0ca0f4d542ca9853c48a169d8e71333cd3128e1aa8e8310d52662f49d94932c8288946c8e9bd30a5b49e94f08a554538ed0fa28c7d90b0864aca192706496527a2fd3122c8f85ea363442444c49515647c5f9032861aa6590510e2243ea6a1e6ac89d0f45bb8a13a8382dd312862746250504241c68b1a6c42364e865264a696205317e34c5e91d25612a2c46884d2566a89ba3e13aab86494626e3c893871a2e4f4b70fa988211051923882628b9aa4cc5191f3ec4c8ad038d312c45f8c724e6594302c49da9e39c6a885b2a57c57c9d9a22d61885f93a5e44ed652560f22343e8a71261c4b99331c62f517039a7e554aba3a2b53108e4145c4cb2a6224a3a363b42060e285a6236c799531a23ec5b91d27a5645289d11229c8f8ed49435c4f8ad1963cc638e326652c818991f64ac4c46a8e315a31c4ca2e1e68f8a52a63b492b221c6508292648a513264458a1645c448ed20a1c48fb6241cd094d5d408a4742bc42c2bd0f156c686884546c24887a7e355312063b4c914a26414f24a858931f647c719c136226468992294aa94d1dabc9071312f246c76a0a19238c558bf20a21c4f8f329a4742089914a36c5b8a114e3b48b14934cd099113a22485)))))))))
(br 78
(br 174
(br 128
(br 76
(k 8 21 0x59962414958e715646c46c538d330c39cdb20e286186244818712c46b80a86310b1c44447f20624e838859e6414bf0b1196958838cb18656830cd12fa35c828ad27e36cd310310330c6109f2fa55cd49892b224c8193b1964ac8f8f314318cb350424e249b10c25b9810b719643c9d9471866048d893af220a2fd5905a3627697116240c8f8d15142b2888959132b642d4126648c8f82c8b324e2443091f2363ccbf1564dc32d030cb2c439c47d2b30d19088a0a44c5884f97e11253ca3a664dc2ccdb0b74fc2dcd7087a7e918cc93e2c4bf1ae21c4492b352624769230d33cc2495749c30ce329615648c318d71464ac7190f23250c588b322649d03103256332588d716624c49cb723238cc08c312e52ccb14b1625644dd8134535)
(k 9 36 0x428b4847d69236768768bb1165f9490fa43cb11261165586d92b46c262b4986888498ab34c06256b3a1860748d96e11f12276b525c403a98ab22369e823617e999b618695ad238838839d492c5050a48d34448f9230fa30cbc9532b20b238b120ab20aa4aea1762fd6114951410836cb71ce41c6b90528a508888a1184428d206932c5f8444750b312b1fc4388f0cb27c690692ec244350fa1946b9622560485880ea5630c710751dc2ac6d09f9624ac6997125452432ce70522dc6b9374142cd610e71845045910a8c86d8970ea35c15c8b111196a487393721e2dcc30cb2ec3b482911284308592322480e232c8ca2239c768870c22b4428d20b4b882109230c4c55916e638196638db0692b4911860b2a88350421242442ca0a2567990716e0cb5d55910a1c45107116b2b44894912636c5085910a5846390740c09193650c3f92713f2565893323653c4915647c4289313e888938ab16634cce9893624dc8992b23e0c4c088fad22866589b236768589460b21483a93b3cc488768e20a20c95128a68814e48873996222638c308b0625b82b49120a1c5572c213e40cf31050fa3b8888b28c8612a23448382d0421253502b4c72964eced0964cc2dd2b24620a1da4f9961da43cc32a2282a4861a0616e31cdb14218e558768b75149e8818cb28c23cd112b15a31d1b0db2ec89))
(br 136
(br 92
(k 9 27 0x50cdb0d139c9794907f2cc958e32822b42c4bb22e31c698a1877a925e4698f30d34943bc430ef2b4c30f350c9d90505a0e43887a21e778738ea3b45882c449524524ad0a534c2b4997241462654949c1daa092524e5b8931491de4f84f8a58ef24646c8798d25e54ca19861b43a80e98e34c8f9612828c84c8b7186344ca8bfa9224a528a103aa569e87792709f634e31492b4074b10592267680e2999324145b95f1c63bc5891f1054f43bd170698b279810d49464310f317e29c4b91716e266638b2986248528491da1de618b12ec414979172b61d49391924a2fc654d113232a7184d9da878878ad2d60b4248f328248c4c94f24ab0b322361b6345230bda929587689f1321891f0e22dc4ed271a6684b09415544f44cc9580c4bf1642fc7518e0ea24b320925d81894f5546254701891718e44c59b328c8214d436c7385327a4ac3f8ef1c63ec768b322e18c3b4c71361b6264459261b6699221fcb6aaa27a9f8912ca5fcaf98d1873cca08ad33a56c3bca39411e657d2b07522e3cc4794f6644f8798799621628d8339ce56c4fa3e1de5049293f55c6fc929760d9a469e98d1e64944fab228e2fc6d91713e3bc9a9552364c8a5a321de54c488bb24a5044f94723e7185d85f9e64644f90525620a59838a7a28689861a2e0e26d8698c71b6af8638db5e44649b19d2c4b68838c31ce51c45cf34d5331432320ea4f8b728e5ac4d848aca5eca792322e46caa8313b58103b49f11e13e4597e4649785314a25c4f4b70da3ec20e6d9860da3cc4888b4ac29c7708b1b63ccb30a711e2fc3b86197b36cd313b14e1d4af8b73bd51)
(br 76
(k 9 23 0x1490652c4599613b449d4124a4d43b50f0b322e44c1996114e295332a616634cd10d31ce5bc838ad06b2dd0b1332922c51b1de24a4d434c779663b4b29b647c27c49cb738c332598ce13514147c1c8492c45190714e12727cd32ac3cc41d3f13e28c438a70fe34c5b8ef13543c4cd4b15ab084930256ca093f08651cb49591e64cc43d2520e2ad0b0a1a1621692ae2292aa8a18caa7e4ecaa91929651d1f02c97b156465051620b24391f0b34cc19cb70a5204e309aa2e2acbc8a31a236c9991f2464bc8c8e746cc31491714fc52ca51462de928b706890a4f8b116f55c564664a5a6a8783091616f494ef11f266c58738a59de8c85b98d2aa3cc4290524a598688db1667687792323227c4950f10f25c7691f38c52c8c9352922b48f89f2ac24a2b50b27659448ce31da13e99aa60c251c99877af23cc878b31ce47c7189aa328d8b09471a22c2226584af90527cbc8a4a8ebf868a4a28ea98588924d4878b79495546351f17f28e8d8b79da16e718a78db2fe4fca39491da30859a3228e0ccef49cbf)
(br 140
(k 7 18 0xef2fc4fd351022cc20a5fb1a47c2cc5ba5624ed384395f43c7984cccb1da38c8fa2e0f32fc5189726a55afe8f97e14e6382a88f2ec4d8ef0c70e4298711461621627695a26a4fc2fcb342c18e598bb24c45d0f09314e6985c53508f97649cc72ac45c9886591f4d4699e648849)
(k 9 32 0x2de564828ef1591ce2cd0b2d230cb88f30422665284ad3f1d43bcaca62256c084ccbf1463886a8f347c4bd5304ba625085fb122dc18e9590b2b65c456a961668d8618b724e718a48e35e434c51d1f2f248c27d310b315a3f8b491f50c3447122e46c9388116e7683bcd55541a239d3f15614a3cc8ba66624a58b74f422ca4aa21841461de25617b3447509a155552c42891720e10e538c7012c8f2c42c4872ec3b9610bb17e45c779070d6214638a70a730c3ea8e25641c538bf09a1f4598c70be408595242c4289562945b8768b7284388f3124332528599422dc7691728e54ca885187696f344779991c645ca38d312627d490508d3332aca4a059344798ee58448a1e4d427c24824af65645257d28e14c7786195a2ac3383a8cb3cc9887113d2dca98988750642ccd51490922924f8ab12e24c438712ec19620459a923ccbc87d12a5544f94731a2b4e48716249a84a8a089f97e4f94b0ce22e878b32fa54c1cd1b11707a43cd50cb11e1da5f89f2b48f84988f1aa1fc4589b36c36c5f9e621e33aa391f4ac16e2fc7388f0f44a94930c354569313bc2365f8bb28e26a6a85d99653c4fc9f12b54c2dc395542fc7987116e35465b1ab482fd4917632c074778930ce25d310ef4ac6a86d96e1ce1c87d0b74d41d4778550724a8c217e20e6d8639aa32c7386da2e1767d9051331763ec778872c44d43553351c16217e6d8c229c29cd50cb3ec36c7f0b13bc36cd30a727c2cc7d956a48498fb1643ec7106391e13d524cb1e616438838956294599162662c453d670b22cc928d347c4c4639da4888f8ad1173b45882b46aa6285861a7a53c4f49998e51c2f642c77877a4e43c4d9135a4bb0492d255c638bb24e24a51d4b62412a6392203a3b55528469))))
(br 80
(k 5 15 0x2d2858bb1162ac3ecc32c4bc90312229c698c74c4c4905)
(br 158
(k 7 24 0xb3524488e716e3cc8b9750e25c43490f24e2fc619a91029897925e48c8f91b2060d4d89892c44296122629412543c959732261255919657cd09952760c32245c8b12be4cc6d91320632d3516e1aa7d961292a886a93150483905)
(br 104
(k 8 32 0xd505c91f4d4ba94325e4cc858f31071d4898b943c438931022a66191313560c65892a665b449497a560b2354bb0714fd5908593520e47c9fab21849386a90b43c23cbb0e414e5c8bb2665f489892266355990a55e42e4928ab46c98aa2144b089881c9727684c44a8a33542ed892565645c90f5241da98ad22b24c83cc989071de44cc0ab231cbc8bb12636c919492c21e631cd52aa51d0315951444c4d51f08f92b17650d3514ab48db2fa4bc264b90713b4b08852ea20e52d8911e113354c710b39c1252333252481a821aa3bc9896223e3b45c91318e2144790321e48cfb)
(br 131
(k 0 0 0x0)
(br 164
(k 6 30 0x30c4c4bf24e6b50b2b228cb11312ac538ef1a6306b08891ce55cca93b25645c63858996132244248c7302544b5961176828979721612052512b46c505551aa1767d83b4b0a3287947)
(br 125
(k 1 0 0x11b)
(br 106
(k 3 3 0x16942c8f917)
(br 72
(k 7 25 0x2cc993cc258a321e27c819e644c294ab2a61349f88f2360f50b1ce5f879996282216588931a656856a6245c264e30993b43ccb94640e6349761132c4879472762ac8589f1de654c49750e21d45285924a4d482aa231c6d889)
(k 9 35 0x42cba82e2a896245c2c84ad711de17e148baa6231c8b8b8ba2206d68590d20c4b48e21244c8618c719664495842c6190f1da2e5b118e47c79a5e0b13cd330b148c4bc4926212b22643c699173cc8156519175654d086644ca32b2860d5141413126630c87887aca55cb11de31c42d0336248d1922e5a4249953421644c95a214c482628c9131ce51c9d92f1b642cd8aca1c4d09051da5c5450b949417d0a193720440d3327e26695ab2256b28ad08135c99262099414611763b51903cc714656928e54581092972b09550518bf04b4fc65933256624a18a30ef2568dad254cb10b49da48c28d0b2661dca9a9615f266d89891061e865a0616e2fc4a88d9de40c8b8c71a630845ccb1132dcbb05fa361c85b46114446c8103b8b32644091f2669788189f16650cf312f2e42fcb482365f92f2cc9992322e2064386b9de38c4a8c7184529051760f5610834c51904202dcbf2649984c9a645c658c715630cac9c91ce2ecd8a3292844c8194313342c1a88108b8c3266588c2286c4a32264799252c2414aa9596640bf1ae204b70b4ae235cad0e3146658b891b20a1a44092f1562fc7686d15a145894647992513231c699610420c84fdb115a6b4438952264141c989042104289a11022c826519124079a064c91718e54c42c6991b27e32cd72ce4ac4a84c8cb44c102799590a2624638c32e21043692519657cbc8e32664ad051ce4c519176554a3b025453510b09f11644c739271312dc8b8bf8d71463cd2f0b996e4dc7991f08f40c990c320c5c471ac2162a18999034ac44c799a62664ac4cd031ae3b42dd3f32c0c44f9761862fc8b91f12320a8197214a414c746410b35c5bc65a6e3b4638999ce2068f8afa962169fa321021464c8e71b631c89a5e49ca8a6a5a541038cb72647785b9a616e6b8a723e43c27ca09da2ac5d8c712a54489)))))))))))
(br 168
(br 104
(br 146
(k 8 25 0xab13e5c44b9470672065992711234c998cb2562525d87695e624538899b623c618ef1aa11f1daa386315625212f4fd4108f54c505590c339c5589fa6a51c659e613e2821ac4899130e23c5597329676ace0c336d8d05cace9585d8f31aa50a0e28ea4839d1346c0ea14a1d4819e65c43b48727a28c3cce70f347c3cd471472243cccb0af355590e70973ccb591b24e4c4a295b2864ac77903079a8e15e9a88927a21c528e754c1d4210f320e32ca396509727c73a5e27a28c9a9aa14ab8b1207923e799021713b54943c25e4dc2e52710f39ced11221e9a98d10f29427d0723632aa381e50f28e29cc6891354224810bb2ac23d491074a42865f89f06d2ccbd91f0ab40c6a88909f17e61899a0e7982250f5c50b)
(k 9 32 0x1461121128d9711562ec2252f1da1d430aac8b2388b30bb5e48f9532ec42cdb10628c998632d22bcc1844a362c4a592f1562ccd50d517609295a921026245f9410b22252709d91b1c4939720bb43c9399610f5248da6216910f25eac8db2664c4a5a6a26a938879da1aa8d897a562c4f310f14746cd49992f247c578b905145c8cb4d50f23639d892827d8aca260738b1306878ab2e256489844a161127987991f26646c839721da1c4fb0ab21e5c4ac83d2aa4c4578b316249cd54d4cc9696741d4978ed2f6224408cb15546c958859e615614525d9d10b1556752715e28a44cbb11332c3ccc31273b4710e71071c4519f60f36742de83a363ec5d9371cc46c15e8d88f14a3ecbf8ab17e6145557111f3cc7697b1de2ae858839764dc4d53f1c4b2b6214e42c959831363bc738a53260562c52712b25c49cab1f61b699879a36136978cb0b12bc5988d9466a8c48619aa25c5c8ef15e51c9a8cb1f6a5a5221620e32217e9f9e652cbf83cd3f5ecc689aa8e26a5d9530838e2128af09fa0e768aa9de0a742c439aa948951131e46250f10b10b43d490d55144a4fb10f4c5610798af1769a9272924acac81e4d517e39c5789a9621d42bc390c32942ec590f32e4a4a1e1e6a09130d55853d0b140c2b24688f08950447c750e732c768aca0e11aa297923652424a02038a2649c8d971164a4881162234b28b911235575))
(br 152
(k 6 13 0x42d192fc42d1f2361aa878fb0ed18b42cb711f21e46d1b1e623c6d8f215a4a91930c5942528da6ace86a91b5d4b124a1642c4a1)
(br 129
(k 6 24 0x23429589224ba8950ea102998ef15e23c519853622ec61971414498a513335436889464b084cd351242c8b90a19271568ca92494768a1)
(br 128
(k 7 24 0xbe9052d20a40a8ab112488889e647c8290b1ce28c79051165352b22b4168b7051124b88c304d4c3234710cb1d4768444db1661e44a8752ea2b4c28d716e50882a8a13320a49cb48931c4568ed0ea44459a820ea2e282a322b2464a5)
(br 68
(k 4 12 0x9f1b65d4108d7196164a489515a35440891)
(br 72
(k 8 24 0x1965d4828752c24945283cc47830a923ec578a72cc3188711a24c1662c4bf2e22bcc083e9763cc828fb27c768598ab34c39c3b4b10e241c438bb23e2bd2b0ad10e39c4f9a90c25045988b11e3b4589611e628c8f87136c34c7689a97e5c8858db172494ef04f9761da6d9aa8884f89310e3c8b903e97e0fe539b6254528ab1ce5c4a0873a4a2da8c84f8951e6458939a6196768a79de185110a9a322ac7787d0b936c7692530a5c469a261667d8d55e42e4a1)
(k 9 29 0x2160a4db0921b6a484fa66ab893b0a0cb0a4998810924bdaf0715c436d990db44c8ca5219630d6d2ea2b4328ed0a191f4a52b09491b2aa44c8f92742c658c31b64d43292b0925984ccad2925946187207218426895840aea8c9470e2186b2849176104aa85f8bb2526a48c895092196958ab09f1865983c92b5d41e5471161aa46cc18cb2522cc7387506122d5552452441c7929e32ca38811332cc4cc9f1162dd354444643544fcbf2b2604a591f12e30c6b90212442cdb07141c5d935504256a4a7a08990736c1c4c32320a236a522347692b0922b4a08498479764fa9226c5b88b1551e64689f88b1e657c8c94116e31893a8e0a32ec57a5611a8d84987a25c1e49aa960f226a5f8ca06daca9a8c334c0626d8ee13e2ecb306b13e38830c34d2f22638d3515e47c4b92729e22c6d4440ed14a52cdb0c222c499614a49a84f91a0c4a48b10922b459b0a13f0578a62fc2fcb69da2c457d4936c4b87696630c1d48b11317e4bc3b85f91629d83445992e4222294c323e46c309851112369a84b96e44c2926182ed2942c4445b8a3236a78ad0c34644a9620714a53311134c2dcd714f354929de17103f8b24ec558872520e43cc47c939763a95503a2b4db0f23bc0ee958b31de19c3a88324e53ca38ad2042dcb111b22d110620ea4a89288d6146b8d5284524958290e61e45c93b14e41c4f94526e2ec2551f24a284698d724e1629e865a26172a09f61662be9583c84a96513e4d4c314932a60c9795f0ee49cb91aa34c1e4cb16d464b8a221592321a65ca5660c739251e62cd6f0d51624d4a293d24a77a1e10f076a5ea491b24a4646b9272cc6d8438b215a368a4aae1dc4a48b05886544495189072288a48c2142388588952221b49a90724e292249590c31e42c90f24a7788ca8215a0aaba821362584504d528e5e4a488889246c928f326a43c3c88891932c2c9591b64083c94e34d05)))))))
(br 128
(k 9 27 0x23624c5b88d9625545991f4a4988234895044d519142d897929251cac85104284b3448184909f096588892161a44ab3a13e6d8a185f94f25e8f894a4e1b60974bd3528624d130d724e5882fd3532c25e41cbc92947cc31292826644d4db344a48345135f42fd0f0d146c4d4309034642dc8c94139c99036d1f0e232c5d89316e44c264a79670a255ca18bb1868590f0f3465351ce31c4a89a9121e60566d8c716e51c9786921e49c3cd791ce0c44a94123616969262284ad08d0c327c5988390f24e2dc30cdb26e1666b94f08d0fe23ca389f16e184cb2642b5710598b7264850b72542b4a1069162254bb027c671b646c9b8cb264349692e22543897e31d05065a2630c6390327a4c4839692364643488d95325ea489530a3448faea24e44d3520611a8f92b1b60e65b94314334c1245911f5c449cd7264638664993441c54a49921447c6892b2ae4bd0f13b1565f4b8893929092225c5362a48b892f42c5c51b095912a08429495a4504a4aea112ac8949424c4ed0a49326041887918603083096e938a710e30cac8898921a6878d1264a48313021e53523624e8c89518e25e46cdb2d24f561)
(br 80
(k 5 21 0x11320e4bc49a520e46a8ab1b6254438949022c43c9a242c8190f20a2e4b08ad)
(br 104
(k 8 32 0x50439c47cbb08f87d4a4929430f25f83ecbb35451c5598e3bd13113584a4836cb9224d54a4a18b911e3bc469761c4ba85ca5e1b66994b13532c2346b10231c4a8790f30f326a36d292761243c97e17e4d5490bb5843b48f8e718645cbd9332b25f4a39291de92a0e04da2613ea195f19634c938c72e662529046a265d8c31aa16945d350f2584aa88f292598938c8892224638b90db23c3c94b24a5d44a96129c4a4124812ae49c958b31323b4354db09f3bc5d81aa4b82f9135a45f87797626a938db1694ec264311912263084cafa948625292e450cb3a92838392ea1e4b105f8ab0ee5851325e26a3ec9f24a6247795518623c5394948c18651c39cf31b62e4588d32463bc5f96514e554c4a529e820c958b325e9482cd2b44c5593d30248c928f32c245d1b09b24e47d0308ba0647c94a6226a5246a84d5613b50f)
(k 9 31 0x1960f25d9470bf4cc8f842c8d91325630d350c3196408184939434d4a491626a8ba52066354898621e6ac812c6057f4a4e089a932252a98abaf2226b684ca9240c1cae20d523635cac8992929a8a4a860e49591f15a5d4798b6a2eb48a48a3ad28784587d2865e4979232362929981a56942cab92a13530cb92c417e51caa9851a623d0b1962ecba88515a3546386d0b256481a8258435c5a53520a38ccb2060c44589905d9aa6b86597e196618ab0ad2568d88596e1a130c658b70614144f9021027989993544c26a6a8bf322c29621494144908f93f25653c478bf20630819095a262fc859050822489f18e13335c9591f1aa6ad3506130abf8bb50435c949323544a87928646c2c52b1765841e9134d4c68828b2162288811c42d29a89513542d310b1040a6a858bb24e4c47385dab647d0f0ab91f2b4264f31a624c4ad1b30a5c820a409293cca08e716e0b42acd530a30a4ac6993f1de31cad8d544c20417e55c994d46991b0c33549f8ef31a1aea48c742c27ce317625498b021ce5ac7790f22e5696248c248851c61c4254d523e22e525651411aac887196e1b4216a18d525656c7191f3223cd350f34a4c09610b2cca32042cc31969491f17e2ec778b91b65888f21e2146a9032c21b42c91a19116e23c35ccb1722fc354bb0b712e2ec4789b012504db1893bc36c4b8625885888149cd08c710a838fb13115a1232c48ba9226a8f91b38a6c4389411f641c878ab2265d4429850da164b89612b2264ed09891729e30c5d96917258858a9243c818a4a0a184998a71f61b42c88512a5d4b0a7a06ba2e3b46d8d518649c8f8a73325248390f25e4c9120ed2e442c812e24c525))))))
(br 162
(br 128
(k 8 20 0x31c449030db2cc5d95d1ae1e4659410a21a48c94917e24c4c8891dc9915f1144b96e1b4558829b61165f8128b88ab98e8295a1422b50306d905296ae8a15345345b90f2362fc3b8db11b4658509713d2dc8d0db13f284bb0468b23c8768769662acac8f30bf5c443d3127a4a45d927524c905f9322ec8390f18e2b25393d1126881f4558bb1752dc8791f0e74649399222449cd708b5645f86114e34c6882dd050fe2fc8f90725e184b89324a8768d71991da5d4504468ed2cc8185d98e1125585584c96e0c25994912a4588d8c70894bc5d942648818c729c5344a4ed34c5d)
(k 9 31 0xc20c71848f9721c4878d713e8c8ed17651c27d251c65c41268388f8991aa48c8d9190990f3205131815241852f15542c2ecbf2e425ced0504a39025a4719551765ca0a166b8a520f34a46891f6047054721e32c6b9022fc438690a23544f8391c62ec768711e413268912102634ad056a0a2ec184a489f354979251da35caa97128eb085d0494091c43686d9a21134a4b920610b22c990ba5d4288792ba08b1132e476a524085c8d1156a490f14d5843b4458612b40919175849595a2645585ca524ccbca925645d839112828948b30b31292dc9913624a584c70a209b2043109b1c422cab13e04731cad1412b28f8a69c62825d9750a09722b4391128c9920621a24144a48299220a4a4611ce2926a8412ba0e4348b70e2644b94f416e6488117224c64897204658e71b15c461840897196cc88311327c208d507f3b44c8638b93442cc5c97e16e718ab10b29c3445c8492ec13234cd141d290a20bd8689817244c9929493d0be92912640cc95c426d230d13542e84132229c610d10c2b08858392b48291a2324a82fc302858e306255d3d15a2ba7d8bb324d88490c91e47254d2062d28289e8726644ac4aa920934f4ab09a1845c5291a629c8ca622161121ac2163327184d9122dd2930a63842c9913e2049588925c4a95d094916769921da6887d94e2266983c8d341c3ecb8ac216d324688631b627a9f8ad2ec2ec5ba1e2e281842c6a89f0fe1f4a79331029488b2ea41c368892b2644d88990f2254e095d14e5842eced414a1))
(br 100
(br 136
(k 9 28 0x4d4a49330da17617e7197a166be8519262bc2bcd51410e65888d8d5142b28cb0bf18c4f91d24aa48aea6a17e2e9a92325843b83c8ef2ec4d45d8e2162658479e60cb2c49311b1dec687789f21e3684d89f4ac508a48778589aea790f20e47c3b92513e32c2e95e05d2c4c69351761cc368cb11a24cb303b89f3bce311f1c60e6559270ee25c1c4bb07128465865a925e8fa0318f32c4ab90724e584858bb36c46cb314629246c4b98510e51c8790723e5ecb88ba15621e3997a32c2ac858f324e41ca390f11b47c51cbb0ab5c4bd94113524eb78771cea785e8ab4942cc578a3196958738d715e1845190f24a6a81f4b117611e938930af46c59873062778588938bf2ac3b8cb12528c509c62982fc928ea5042a8e3062354368bd2e423c2c5271e639c6b83b28e2163bcab0e70f22ac5ca3e1e63988791b1ce498cb07f21e24c928e735443c778b338c8b0958bb11a584388a123e21cd51722cc35c8f0b12ac35cbd09f38cfb)
(br 140
(k 7 24 0x7789f2ba85a5e2bc2ca53d2f414878ed03a4785d2ccb893f13e1f442d5d266224528b915e2ed2509f5342c230927276474a690536c2266d90f1da3bd1b08f1da3882e8a99461dc9f8db13e1c43111b0fe39c358751122c48f8711764a8878599250ee39c8f22c4ed2b11d32c102858b91c64ec6d8932662ac3ea06092a924cc5d0b11f4ba8af05d15e188589b60ba368a51032248f8bb1da4acf3)
(br 152
(k 8 27 0x49cab04b4bc9988b42c3997e38c54d4312624a4f94d1b617e38c498b10da254a4a0a2167797d10b35442c42c8b35c3cced1f61ae54c938599de36c2fd651c62167692f16512c498b2a9e53457a362364bc4789f4ec95811681a3e8e8518b3092a163a89f1b54ccbe8b110b354a38931da4ac8e92f15e2eca69ce2066581d4f305d8fa5ac688318bb23c4f8479c651d0b1574746b8cb1ce2ba4984a9aa26e5784585d2c424c9d8e313d46c6a8e728ea786588f3ed0f)
(k 9 34 0x20a43c7788d13e39c5053704b93725e29e599ce2925d88928c468ab0b335c508a54940ea5f8d722c28c7112a36c7789f14141d0b25627e5d436a2628221c4f87f0fa19c5792f0672ad1d0e73eca686d83e8bb25621c4fa92284308a515e43cd512f141474931491491f4598929761053cc610bb3ec9587129a44c8ea6617643c8993723665840da50e628c5c94f27a4fc9999d3124dcde92f2364ac2e9752ba44c878f320a58821e49ca08d542c7d88728c3e93327e4aca68510c651c9d8931de2ac659c6125266559b10f34dc58897ade3ec9e91d0aa82517217258a6a20c7d85d2964f4929aa204474e329a8f81c5351362e42e8408e72ea9293d1161ce598959ae7686a8e710736c9993d07142c0fe8397e1567d90f12f2cc2ac6a95326e4fc358fb1662bc3551f27a13e8797614a17e558db1ce236599e612f23e40cab1072168793d1331e65f8839de1da418839ce1e62167396614b28c76aea0833548991b0e247caf0509e620c4d87307a134a189f2a646c8990f12f42c7386b14a2f4894944942ac2e8952ea50449a0ea6851846c5592742cbf12e21c5793710b41ca38fb25624c9da9221e24c8d9961072ec5d48f95613e878db27a44c2ed531de1aa858a51022f45988391f2fc494e70fb1de39c9e90f2a62fc59a5e17e2f459a360d527ccb05595e99a3a6888d852d0b25e043d4912e4cd0b1d43f94d03a574b31da27c8f87385f897956858612661dab288907547c32ca09aa15e504871412ec0baa093d21e354c687910eca88dae231aa69a21492047d0a4966292778711123b48f89a1e646cae98529a4fcb89051c652a4a21e7d840a261663688592a36c8f))))
(br 140
(k 8 21 0x1b62542fa85962a0858aca534958ed21e474ad10f32c2fd050798b942c3289514a24cbe94d2263b465aea1c4699610a523a15a46c5f8e71532665896647c23cbb0bb4ac42c699c61e6558b90b914623c27cd30e21742b40a7236999021e65c9625c43888713e5f8698b20c61625f92a24e4ec8b36c46c858b91a64bcef44405c9b65f86310e414498ab14120a8595a27c3891d2c2534518cb40c156294bf0a532c4f8751a6808598ed10242c6b8ab1053bc81a4a2ea11d0e4318e30ba0645187944404e6ba9a194768a71265f47d)
(k 9 32 0x1330c21023c9532b5335249e89b13e24a518af07632c05949485a924ec4f87d38c38c99aba21638941071a927d8999561561e4bb12f216205a90d722c1c51f2f40b24085215a1ae3bc8782995a5e8710bd4f44591f354164a50db29c7685d92729e5d44094b1962eab7823d4f27cc385f94e17a29c8eb4a14e7184d4bd3ec2ecef09592732c8b2c425427c1d44697e47cc289314a1644a8ed1aa1aa5d86aa6a13e368e314f3bc354d31e4aeaf201c9de14c878ed1765e8a711e1b4a104797e16242c4f8bd1aa1ccbe8e3256276878f31264589f95e216a58e712e1b62fcbb093a9e26c54c8d12611e998770db1fc408498bf27c928284d54ac35479ab625c3cc730db2162acd316653853d3328e4ac5997b20e1cc878ef4bc51c4f85ea5634cfb0858a32964f49d93322646c978671366d8e311e1f61aca711643c354af12e27e5e84b9667697226a13d6f46aad21721123ccab055a6a4f85d14632c47842d350819465d93d15e6a828d0b165890559aa1e41d4b92065388389f23628c658e70793542e91a3120aa53afa17208797285a4a534478d5196408a48ae9a51962eca4b124985e94a1465f4398d527e4cc1e51b36c14b21e44d8911e4bc2f4af3321c4be8898d53521c4cc84b5041c4db0971569e93b29a37ab497232ced08111a11b2e4d55e44d4210bd36a0bb24a879413545288d10253476ae21b639c5e87514a2bc4994d1761742bcbc9aa4cc43d1f03529251c52aa61c4558212820f30550720f4bb0bb43c978af2361cc1097d624ba8a52a64486245597925e294895c42ec539963b51d3444449988e8a50ea46c156a08610fa38ca48ad2f40fa5e8a24483e9662fc468ed2f21354444a9491e4444a140417d5d45d9030b2a365e46b8d323a2ed8929a494879611c62f2658710ed23c7911d414508ab1aa40531))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000014005000000000000000000000000001, 0xc1048000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000804005080000000000000000000000001, 0xd1048000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000014004040000000000000000000000001, 0x10c1049000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000000204004050000000000000000000000001, 0x10d1049000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000001000404004040010000000000000000000001, 0x10d1049010000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x200000000000000000000000000004204000000000000000000000000001, 0x10c9049040000000000000000000000000) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, true), (124, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, true), (124, false), (103, true), (131, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, true), (129, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, true), (88, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2.result
