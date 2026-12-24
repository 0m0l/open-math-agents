import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000001000404004040000000000000000000000001, 0x10d1049010010000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000004004040000000000000000000000001, 0x14d1049010000000000000000000000000) ∧
    ClosedState 0 238 (0x20000000000000000000000000000c004000000000000000000000000001, 0x10c1049040000000000000000000000000) :=
  ⟨(br 96
(br 128
(k 7 27 0xcb13e838ab312574939e65ac2ed3f11e46c57c9f9d61d6a792f2e21165f8af28e12728e224549d65386996624c1a64f93743c4dc1d63a93e2bc248b3152214b70850e44dc174892364bcae961126514658ab3442dc5fc4e4f326e4f89315e29c4d84907228829c8b35c30d17)
(k 9 29 0x46cb7126082559030692b49885b85593e17e2dc9d0a739c344ad9e60826188c8778d23cc4795a232274a389230ca993724e1b44587709e1fc692361cc498d721e08b39d4711b2dc4791209f1372250708f49c9d96128a2ac1d51915a24c3cd030821128d82913aa88a8849a7258424827c73a6e449691511a245d1b1562e82c8689e6069274e709222e3ec730ad1a26189c9261668d8a25d82143b9d639c4e9031663bc7d84f9e65c8710558ef1e6112a889f2ec388872841267395220439c20e538532761ce5584e9962225f85092e1764793e26c5185f89f24c3ac8111746c3ad230ab34410a3444489d1365d85f90228c9789315e798579f61ce29c2acf30e724c518af08a1b4a909f2cc45c4983a94e284979512322a44e88940c24cd30a391228c5f8a92062044287993a34c758b313648c479de1a246c8c89b27234c3ac9f1e60b45988ba0608f564ef15912426a348932361c4559422a612c8d8ab0e24dc3f8a322226c498e712e25e5993a61a6613a1693bc564f30ad1422cc8da061567d8d26841d55104c423ab22acb594712622c1c9e649c45cfb1de42883856986248af1370f3214b70f31564080a32aa50c538bb1743b98d4dd5925e24c24d1b28a18640d7911b34c11e4f8a70ca3484593a0f32756909308f34ca387122e1fd53025cb73cc9288722e54c8122424c15e29cb71de4490315a134599170fe10a558569762843cc9d2e41e62dc9d0da2243ccef2a44ec505031262acc294528e50c40cd3464204928ab15e21c5388b22e4641a4852fc1e62749b8692248c9ae13a232538ab15209ad088f09d3ec3685f8e228c2e89590213a6b8204392dc4ac8d8b91f6344988ea14e6183bc391525087982c97646d510a113a29c5c8fb14617424cb711e13a8d8519022a48939d1f))
(br 104
(k 9 28 0x27c9308917f252518b318e2fc578ab28e18488a3e1c45381484291a14438894872014c894136a4c4c091f24a5752b0895a411a4489301a1f41a9792525482a44b124a485b4a29492c2949592820b4d48390fe24a448a92e40c215e5a489062064208ba1c4a8879ac25e4249410a22a44a4392922e55515115231c5585736a124268610fa214a4854a520e25c842045c8d2243e84696618463a3e2fc27ca90e24445c8b215224c3d04982e93e31ca10c315c288611a6084268650fa1861c83e956524a089f90e32c5b90a4449a93718e10a77894b120c2458ab1b64945fd591f631a81894a360853cc7d95554474517262077912ac9412aa5e42d129052a2844a9224a5c81ac3cca10ca1f428a52b091a186249760578ba17628912184a49111592e426a1e08f4a4a49b105a194a896114e0852dc26cf315627c1c853a225c941129624194511291f4448499413120a4a88891c42e8428923a87987993e19d5549795108a5645796e45c10a469b630c1ad610bf1441c8c712912501)
(br 92
(br 58
(k 9 26 0x116569b62cc5d91b0c728c2488f10a51c5f92f08139cad836c531ce51ca091a1c63885985d9165586390e133444389610ee26c5695b1c651c5588f16618e4396721e498108a495a4d4718458e261cbc89788f1ce8890f11151c4bc5693728ea0827c4d95b17e38c5689d0ee10e2c8a6266478b33cc41c4f8e315a40c5992f282a799e04127c428cf2ba1644691b13a4443896e1561567991b16d41c2353516e1e615c4e91b20e36c4711127d1f0bf15e66c6d90f0e631ca7953069079ada6154131a57445826d43102e299e1b68d88d8f339c0e44088741c24c6796e08539c1e8651412dc47946252b08c212f0d25688896e16e4bd1b08516e5e5ad05510a44842ab216e46cd687228e1a4b091e0db214758c212638c818429d656487aa614723c56a0e08f36ca3034a7246c4fd1139ca704713f4bc38d1108641c458eb1232dc41c889b616e8d8389ce8b8bc95b266116888632aa2ec55857a2e1568d86da0e15611a678815bc2ac41cdb15a3f8a324e28253c9c98e22e2726d8bb20e33c799ce19e2ac4488b2c229c8f08b18e5b8564d31592344dcb724e2225a53547cfb)
(br 34
(k 8 25 0x1024599e0d65583d2c21942151f14694855a4a43c15615ebc92312e468652ec22c9284a11a1e6408211ce4382048b2b4142298ad21e23c9794f1ce4981048b1341ce428e231a33c5d9270812c62bcd092b0e4639f615a8b80ee468721549c82115a1b63bc699350c610a34a520f43294e15e5b81264d8b73cc3b8492c21a423c5b90718e568568d310a678438b21028784997627e538af0b7126388928ca2846102b5291294cc8114245c9f056929204468a10922dc1287108d0e4a9)
(k 9 25 0x9784ea2e6790f20e1164f8eb0853cc22c972720422ec9d0f322c8884d0e64a49f0c224c428a646c46c5698e0c23cc299a60db21cfb0fb1763cc2191b2727384e8ad19e3ec8892726a34c4594e2363cc2c83d07e0849284b93e5989c84f9e65084f827cdb1a61dcad2a41842b42986536c698f31661b6c68a11240cf45cad1e623c879251f613a738a90b231c7108b1292142695620e50c29e94916222a08134569166d8a0a7e0712b48908f4944ad2f06d9168b86796e1a61c8268bc95a7d80fe6988b33c2a8a30a195a22c5b8a91495dcdb18422449a360e210a948611467387d9030531a64fcaa99d1521ac5588f15a1ce49a665844fd250a90c28f87d946126a388889f08913e67844a4a4584b8ab25e39c5f9330ab1333bc7392f14c2fca338c25e49a367989284499e8790238a16e888ab25e10a838212d233c65525272224b089489993a34cad8bf12533c33d6128e062558678532dc13a45a3e0e649824d6b042a5299a461269c85049d13624c5b84928e38c9491f224f30b727224c3f94723e222718352c253c4cc8f27c2525b88f11218ca70cf16e29d0f08b2d624c739410420449997f0920dc31c3913e4e420649d7f21e3bc27ce70ca3ec498a624623ca70bf41c274458870fe168329110825784b865224bb06d91b222604839452b64cc9a98513e33c9d11f2dc1a82bc8d8e71561ccaa86e2488145c16e1f66d82092639c9d27243c559171c48d)))
(br 160
(k 0 0 0x0)
(br 128
(k 9 36 0x1c62666d84bcc311b0bb22c59a7235c49c234a329ca789fa66252579421b61082727998911e9486a13e209190db08f41c6b8bf29e33c490c332c36cb718e09224e50a2e13413e5d8514a12348d8d31d638c33cb321e35ca7850a2e31c5f8b71962c8c48ca0db1333cc639422ac989492a232ca28452ba3e86d8c330a45c751951441866d87d08d22c6388b96e2fc8c8e21421c46105146916d4a4c894f22499836c8f29c2248b01a1a649c8c8211e626c458b70ea3088db1a112979810539121246394b2fa43c8b9a533a6c49392f31ac49790e24c49c9510a76142a2449455c4228a88a25683488727e2cc23caf1961a64f8ad0db24c3085f88f8d2458a317d28a55456a5e0e25b88902dd4f4e4126aa9e66949b899b3a5c4ca96d30a45c8d05b91a38c8b83d2e2184348af06a21c4995325e5395211aa28f32aa4bc2b89f0fa6d4e88112a2624b881928428459072129285330821241654f1595748c83e8e2184568210a224c3a86d8d21b68b8b72142246d85116e53c0e2548fa2341c48b0b711a49c6391945c092ae8ca2ba1c47992f28a1845189f17d2b45b9312aa545b10468711a430cad2a250827c798db2245590a13e2a4a70ea4e961)
(br 58
(k 0 0 0x0)
(br 84
(k 8 31 0x9f14e468650fa1a45989b2f2115290b721c638fb0650999de2568d8a254c348c711b3ec930450f44a50705143c5088f14616423c29d332b41126d8b71f64082bc890844cc49049c9f25e55cb489314c4582916e29c328fb0fa0e47388d2744e4ab0cb25e1149c8bf0932b4710b711a43c2fc8118409f32c27c8f0e228c568614cc4390f2722dc2dd8d3125c5250bb91b2242044493e13f06e7988f146554129b60ee744698492da1643886d1463ec8c9690fe13ac495a22e4986108a04f9e64e8931a423cb30b711e21cb191728e2bc1a93f2aa4bc348930e413a5698e09d3ccab0798e27381f4711ce27ce89194ac16e4f94e1122b44fb420db29d2947c0d22529c9e64ac3cc7108728c6746106949424c890f31256248d0ef0893cc8109343c0452bcf31ce29c638a306a45c9f0431f622c5792317e43c2289318e45c8d8d314e4bc148612b4e3)
(k 9 28 0x1b608d1864eab2176578ac8fb1167984e90e35c4f828c8d1392bc2bc838a32ec8d564958368b235c4585793e2aa048518e315eb88438cf18c082b894524c1c63685d1a41f44e90f1765387190a4480ee4f84e8d24448d9762bc3f84a29e40c4e9561762748d8af13e63828c4e8f3234348931ae5b44f92b2cc246618e20bb22423c2c93e13a0b4b694535221441c392341a9111262ac599552c21c46baa217604689328a9c8850e346ca887222d790d227c368711140e4638ef22e1f4228e70d2584a392f21e35c8d9070e223c81046a4a308408938c311c0e84308918c4fccf0e226c3f98d069274224bb0c20c24983bc891161846189e03455911256114ad0838731c64f8eb0c24bc39cc723e27415e8894525e31ccf23628c3bc930db1e65986d8e325e2cc498cf14653827ca721c27c8110709f36d4f0af13e6b8be9512c638c9791b11f5b49a8f31072bc6b88da9e1a4408799664ac23c9b2ac31c67861126116184db1de5684389705922c22c538d22ac1ac9b08f24c44827c850c22744988914e5547d0bb0ad1cc4b8b315e22c369511360e42d0a71762ac43946272224498e32225842bcbb1e623c29c9f09f14c8d30d29)))))))),
(br 136
(br 135
(br 115
(k 9 32 0x26caca4238c6789713d28c3890b13622ebe8518b213a5b9026044cd691171b45a8478812842c5190770ad2c46b8a726433c274e316a29c910bb14e51cbc91f286604478a316e5c830c90915204918409e632ca693d23242d630b1182174489810aa59498879132d581ae32d7d45d3f05754330c5689117227e5d96d2be5a44ccd721646430c990c12dc57ca754c0774f49f933262292a1a2e8d80c1524a6a6658cab93f29e4f4a18cf1ae8b89118654cbca6a2bc1e44785522a09938c46a922dc1d51906792723256c9793d1ae3cc992bc15938caf15ac093105948448430d492741aea994932a2853f16546c46c2caf227aa383ca6a0c14d45a879244952720e60cb2746796f2648f9390ad1e458c4e9172c4264810a71942ec8592b14647ca68590d65c85d8731465784289d0b727228c4a9322bc908fa0af3cc4d8eb1262b4609424c42649284e94656c7984b1764844d91714e2141fc3c99605da2e659227181628b93928e6591e4f85d89b0e223c42cad09f32c468aca2e236284e306330c2845a9394f44843110b4544545507118653c4f8cb23e20c0dc8d0ee23c9d048a365181ac4d88f27a2744994f38caf0625172e4858ea102464284ad1845b98e26a1861324e86193324e4789084e8c28feb793532cb10cb27c29cc104e9322c4a30c116429d3912b13e8f81649d42c42c518c325632c5896e27e1e4b50c313350caf06194e0e24d4b11821628583c96a47c5ba3613a42cc70a710b27a5889e93621c4f85195e45c42cc72e4d1)
(br 121
(k 9 35 0x56d5326e262d6893827c9d0c88e327c57932b487d095604658fb09f41c49d4f07d5846b4c8a4a4c4c484f89930652c498a315a4891b4d42d2d68a129651c9191b2b6704c48c126261440b522baac89a9722c24c51508f89f2da2e4998cf09a32c7d9074d4a193122a2ca9ba721355a4478811c64c4ac9470c2454a991b5c424a1324aa6a56440915524c685b95d4f4b913e24c3b9350fe234a98c31764dc7191b04a4f4658bf0fa2b42687513a2bc3086989d1c4285390692541a66189f30433c8a96e1612844a8750c25256906917e4945c8b712521054c4e9270c21f45a9022b29f8e326e30457a42172a691b1434f4b48992625882644893e2d409f1e587524275890aa18627ca115912e6082d49908d284488da176304ad89b2e438d630b11725b82c46098649c4684c8b11fc4f87199624c564b70e30e65c82c93a40840858a928d84f8992bc16e4d8972fe5b49997d26227c4c54f0b72fc9a92709ea9e7584f8bf38c56458996132196b6a6e3ba2e162162ac8e31355a44fccf09faa6234498e323c244a989f09145c57c349624e87d8e30b154cb693552447c85a3613e9c84695e13e0fe2c4e31262928d9352d20835647d89b24e4e9393042742c5692dc234ad9271620da5b93b26a47c53cfb0934e467892a162d4b92cc2fc0e68f92527a4c49d1362cc8d86109f26632c4d8f21325094716a10712e57c7f0975741fc9f1462a65992707a46cb105889f1fc32c992dac08608b126a5c8494991594f4b702c51f2e5210b793d236d78c330ea49390732b25249982345aa6e1d4839a60ae93e2553323ca382b88f21c58858b0627e274b09210b24d49c8d310e2484689f2e423c58a7a13a2e4c109f172b6847a3627e34c6085909b234b72ec23e3c8b530249c468b124a2dc26e69932132ab8b48ca5b454c4e97d11a2c49a9332625e53d07227a2484cb1a2e44d51b42cd1)
(br 103
(k 9 30 0x831a626c8b9350fb4ac2c96526662c3c9232164087924e3a83f0ee1ac418b530a42c1d84290213a8b85109d24c13aae9690a26049c92217d274539622bcb308b902b78c312522e2c2599392842749f14917427c908a12c2519010959191224f95b0561c45b9812961ac3689b21628c9c89318131a574b48a35844fcfb2642b42b49916a2ec284a30ca2dc2a93915e404951490c317e1cc579364d49093913e4ec136a19070a64e53317213e8c9270ad2ec4cc7716e1422e4265332863ec8387110a404489a613e2ca2549942c5a49585524251a6e216134418530731e426a5689958c2fc85a2a4e42e5810561069383fa3261c1542c69a8e6b582e4524ad1e49b1391623882a86d12a1fc5aca148426c3f84907e14c2e8b9272464439660ad1424e9460711424a95b0c31fc2a82124e26c808b9162162908b32bc27c488a110a4e42e8c629228c4f94726a1dc808ad2421c44c9a6718908a10b9216564839ab30e172c09026841c6488ba2163883caca2923084d90b45406c4893a12f2e48a8620c25783c82510a24c9f12f2dc216494b92325649087114429c2bcfb13a50c8b83d1262543085d0e23a89c94630e42c5a8c3404c7)
(br 97
(k 9 31 0x13550d071822c459842c4e94229c284b314d26c5b88d0a14e4254a989d26423e4c89d14e9a81749a8af26e2d28b893284288872ec1e4409627d87d8b318e1029a94352429c6395d1662c46587d97645c4d88ba922729e9474842cd190b88c11664849c94924623ccb2661969d99529a4c4a988722e2bc8f8bb27c2c50108d05727c1b88312609f27a4c94e26aae85d061214a484395a16c2788da2e26c908289821824784d09f119304bb12e1424088b97e22e286a49620e28084289f0b692e4d85b15e1fc5388d13542c2c51917e5985a4ad13d4e44289b21614446949232639c613a22e2fce314e24c5b8a3352184368953024e5350b746c38c5709d42c479321542052111b2564f48b95913a1fc5d9492d248440a7e27e46c5d13d1c4be88b96214e23c5b9661472748b8650da54c3c89518d20447939232216719821424d459ac2162274ae8a1404eb0c10b713622a7591f16542c9d9311262ec908af27cc194d27a4048d9a61324f4538b311e6249886329615d2645391b362604a182907215e2c91f1764045ecbcb1a27a8a83ca622b2c484c8926989b8318f22cc388a312a2345649928655c838b712e9d921029d8d26a4f4b89322cc5da9222a638b893b27a1368a86b23e4044a8cb4e409d2645389f11e46c2285390a6989a8fa17411e4c94206134c8113d16e5d90112aca84ed1512b29c4acbb2d61369093524650ca5895a161a64949794324642ca5a8e1a64e50123e4385b96245c13a27a438a32ec8a88a8612dc564811170f2588bd8b72c250cac93925e4d4990991a62741883f0a21cd1f051d492753b13d42cfb16913d2b213a989351e42857115313a2c49aa921023284f95313541c590a746c1c4248a19351e4ac92e0e69c85d8539a64045887f23c4d5173acd1)
(k 9 36 0xc115309905b1fd1508a9027d84d0a31ac15e3f91e2e2b0827c7f51c4dd350d12ecd32360724d8608af2542b4b30992fc3082ccb91252649d1260a9a3e4ec9591b13a1324787d1f626a4f4b32626986887d91a9082889d0d32e5070c2254a713f2566a4b797d25e6c49d92734c8a8a7136574c49693444dd4d2620b934c59a6a3023ed6109f1543084c93d11a53c5a95d2625345d89b12e2484c93a46c4aa1605c91529cd32965a4b287d20e53c4c8b50c24f44a8d213f26a4f8b496625414e5c9350c61c430a7a14e958b50b34545d9d61d63049b91b26a5c49894d2ca254308711022bcb48d11321a25da2e17234c5791b166216172698952751909f1250a71329c90721626eac8b5344498610994ac3448109945c4e52110b464599960ea24c2c91915a1a4408b523658c4e90b31c47c858b32326b829c6089718e28c4d895344349191ae3ad0113d049976598af16f06b8b354cbb14e266658a1a361668ca2e2a6a388c8409665b85988156435c8d93229232cd10b32369188b97213a25c46cd72de4dc5c89942c1a24395341c2be5949d27c1146589127a0b32747d2fa25c274fb0cb12432c54c7d2de3c85b8c21962dc4f05c96e8d83c91735c16632c47a7e46ca71532366082be5ba2e45435c7914627c659470fa47c8590213e5a89906320e25c5d83f93e13a51871132689d60ae29a23c9f0498ee23c4390b30e538a323630257827c694841f48b90208d29ca192724642c418a315e2ed8308714e49c2489d26a174858412661823182e92e11e42cad14627cb338cb1)))))
(br 117
(br 109
(br 92
(k 9 30 0x4f84f94e28c45d8d0a72cc4d85da26264b394314311e47c4687f27e45c63aca14ea589a93f22a544a493b1a654ca1917296838264e74bc2a28a89e94e15648cab8572862d4344852325dc938770e2504978a31320aa2b49f47c27e8f98e13f29c8a94f2a648c3b92f15623e93a3610a2a21e48f29a4a43889b18e27ca18bb0932d4518a193273a7229a4e4588b32dc41c8d8711072145d94b0bb23631ce70bb45c235570838fe4649b0b218ea18369462ae59863a5e22e29c598592dc4fc5b86930e2843c93e9584d8598948d65b89f92124a2dca09232364cc8f2961562ed171267984f99129c398b52ca4a4a68491a2234574992161163f88147c5b85313614e8b8568b73cc45ca1117266c29490b71643884e4a712255c3b89f236614a48f329e2ec46d1723c16e26d2750c1164e87f14e11a5d9490a111e27c9331c2ac4f88c94e1c45b95111f23c47c9113924e568c292742c2d48b8a72ec31d1b39d7f)
(br 104
(k 7 22 0x13e9487747c2c88512a0b41649d12e0ea2489393214e8b8c590214ebe87108bade34c8f09954c0ee4fa5e11a30c9a93910e0fe5384e93e28c4084fcb154ca588b09d2ac2c5750712d427c80a1610e2d44b8ab11e69a0e04f8fe2ac109624bc4a83d0965c4428590e228c27cb539c0f25d85da7e2cc5aac211e16a73838a2e42d1b)
(k 9 31 0x558558c70f221cad07522c42ca70fe34c4b8639361563e85391a1a63cc9f11928c22d39244249591862dc2dc8f8752361ce45c5b94320e13a3998b0539a68f95a14eb08568ae93a858618922164d8bc85ba2a47c9990221623e8d9ae0d34cd7d10b1ce5186b8a324c41c2dca7097274458d711a1f44d95618620e8a97d26624c8f8ab1221e44189b1fc99042d1b0726b87f23e28c2c8490f23cc8b89d11e5645b9660b70b74fc999151261d46b84ba365ac6988b1362ac99272524909510f220c638bb166948498499323cc4b90713335c388a71765a84f4a70ee25ca78b525e27c2d49315142c568592c213e9488590210a3f8698ad23c30c9d08113e29cab07125223c5689d0b2204c70e718e1ae859172ea405711330a6b0a57d3f079544bb08d1766545846927229cbe8948c717456a4204ea424e46920229cb09950fe13e5d89b29a1328593127a204be951574a113f0791534fc8a9ae5442267393a1ceac84c92e15a12e6b8b34bc2752713d2668b83489d055124ab1530ab27e6b96f22e2a29394b4642ac41c8091e8f84785f53f2649a9272a22a64598b2422042649d2622a25a8a327c0ad20235d6f2a64792b26a5392224c458e72f24c49a847a8620c9e9153022be39d510e76b429d2b1752a2d4880b1255c2b831a4e11e264970e742c468c48e2292798a49272049091746c5745748f2624ac3e92713a2169a92111a4544093d2dc52425c524d70b527c45dad2be5b46183f9764ac318a71e451827c7997929a938525a41f42491511627d2108f27e0feaf9691a48581489ea425b83e8b74d41e445a3225635c4d9692643cd014a4b1)))
(br 115
(br 104
(k 8 32 0x28624a4c8fb2ac458a98f247d470ab4f44297d1474a42fc872362be9c84298e0fe4a85c92e13a2ac9b0c20fe2e4930b9156478a59395c42fc1e4bf9330e624c9e89b275150499825084c8ba93e58827d4709f454be9712363049c9962d41642e49f28c20c9a98619627c4c8fb0d647c3a9070b2172428a118230d2b09d0bf26447c9091b2e4484b12fa2d46189a9211622ac8f92713e2d5291411865648b0b513227d3f0b117e27c7909b5241331fc479624f46194712e2545a8c132c2e49492623e9c9e61364ac8391705e27c9285d0aa1fc2598929e48c608c2a3e2668583a8c14c44c4cb0830f22353514623ca7)
(k 9 27 0x4893320e79a3e51d3f14d5f45bc6512335cbf84c8b923e93885ae22a216e929712044948392352448c2e449d534d58b0992e2194bf8a10a1544b6947292948999294c49f09ea7e1869982529f8bb1135445a527153574c5aca2a64a5470f32a6544a1afe27e9893e2fa29a9496927a4592f12947d2b05fa66614a69491ae5c44cc938bf54c4aca712342c2e51f25e4f498aea30e57ca398b33e04c3097f23e4f49792963413e958130ca1729f9470ae1241693d12b186949314e42621b49f13a5251512b1493044c96f23ea585449f1164f44989d05a2345b8492961c4408608d24a45895614e08b4acc11422ac5892907e2325f90b22a2e51b11e099aba30c7d9025a41f57f1b309a52c4683493a545250bb5b423c5c94b1648d85748f8d229c8b05c89b5b5290d99162e53d1350b10b14a48b1844f427cc125409d524a39021f49f858a5249420d351491b4524772d22e45389213a8a847c8d9824f49993522a1c4a58c31729ca421192b4538b10798ee999592522664549f89995a11e8f88d27c3cc9526a13e23e60a562524d46093f096164488ad2364584cae21e69e88a9272d42c426c9f15a50831a8c92916a5945695b11a2ac9f26a46c4a89b17530e2345aa2a53c4a53f0ab1822853d0c11dc45846a3e6b8a984693a13a9a832d334644fd5713349c4d52922a5d85089929223c22d1930c13e958ab9765fc2ed2111f3cc9491b2e5170509761e40fc9d12214c284930ba1841c48b0932d46585093e23c2445597e10227c3f95a12b2841768f9152b49488f1964385d9862dcc7))
(br 121
(k 9 32 0x2fe8fa4223e9f89b1964f44fd610ee5c49a82d0c34ac2e4b339a132be827c908792c29392322a5c49e93926ac58610b6a4e9489595927a584949712724d41686127eab84842d54c4a5470959352dc30a9e08f8d149ca88914d4508b911e48c16e93a7e5f4b095313632c2dc618cb4ac47d1528e5c56507716e9885996952c5a468830d1f23c2487912e22cbe9611324a9490b109f2be3c85b95f11e12e5989493e4e849c9f22c1a4ba94953c29e4c9492be44ca393d4fc4c4c10af95612e6593f26a9985bc9d17661c608771332aec588b1664fc38a3e8b845ca78be1dc4398710648c618a7899272524688c323c858d323e8d82ee4f9432be5449a8b51362b4608b94fc9c94b2361232164a45a8b911e26d3f2360b43094b2722549912925c4c4b70d117230d210991fc8a84fd1f26225c5b8914042ed4909f16e5985c8b751c1321fc85a6a5597e1022fa13a9391527247c26a5fa5211f1d4b90bb2d49f0832c44e44fc8322c2dcd31251862845895f4842d29a97d29a51c9e95f29e1fc5b8952ac4949aa961621725d91509f4aca58955241629095f0c34ac8f8ab9165d4508d317e4b8b2890abe28c6187f0950b44b87711616c6984a956184a591e0873049493322a26ac389f13d5d44593f2928b85f88d12728c5a8b91762ea5885fa86132228cb0bf16948450cb11292049c9861252fc93a1621627658abe1352729485da4249424246a3e17e49d0b1215f44d48f94324e3045fd6d4cc4fd172564f9a28389089192910661c518972865441e4bc9232625f4228479322929492127c38962234264b70b21263693517e16a8f8950ee11f4a48a9660b22ea2a9561226988aac207908d2ccb116e1b49a93912a8d84991611e1665886116e5c494a0222e47c4987d1326084d56942cd7)
(br 97
(k 9 31 0x4e9325d4ab92327a524479151664843f84fc9f0c21c4478a3166284d10d6544c69391262328d829c854ac4bc5386b2dc4ace30a140442cc10b9a565d850d3f3ec28c958810858d312e4c4b6a52534a085d2a24cc4e48f2322fe559152424f88598e1a228cbb1390c2544711350e231c9095123234cad0c72161c45f9c6216344345674041355bc9093e4645992b1c60fe29cd13044645f8a146d1f0b715a344b14d4c08932a64a45d8b32ea13e2d8771562523ed3f08d25c318710fe266978812f6156a58b698e23c56c9e8bb15a5b8b6a421765081643c9490ba6089a46c2dd150b31025885696a8b85aca70c61844786b102644388a303193a5697f13327e18cbb13f284ba8959a62864fd3927a1a65ad010d31025b82dcc11345a82e88d202a88a690117685897868a7e25290962242256a69492024bc9e93561c234c384c9a65445b92f2168a8509352ce0b6358b713f50c2dca891e256698a49294057d11f2a633e4e8b110231c8a9513ed07)
(br 99
(k 6 28 0x16e4841b88f0721147d89514e14c2e8cb0e220c534ad1761246b97106913a8c9010695a4308349421720ba4cd0b0c23ec59272344a4879)
(br 91
(k 8 30 0x3689592128e5c92f4a49f2a228e4e91b10e2d43ea2a0f44d4ad09208229c772ba22e9e841d2b24e51c7d83d15a4582749f9324089586b24614c7d8192a2264931295a43083b8991c46b51908d87da0e4bc9f93508ba56598a712e13e3288d0965c859ad21352624f88ba564bcd68b50969485c8720ea4fc491352364c827c4525e22cd68992ea45c9aa325882642cd354a45911712b4fcb095d29a22e53ae218d2425047d85b30a5744c87f2c469975119544558ad28e454428590e21dc459ae10729c2c94116a1c48aa722522d4bb0b31325c451d3531a35c8d8bb20e454a5a1625e49d011352162744549c8b32425592a16913f1012cc9d11e1f4368d226ca889513f0ca1b4858a892a2151911952c1d44aa720694051b07510a42c498fb1461b44d88f2e40e48d89512b2742546d0954d4565170a3aba5c89ca422889e81dd4745c859562b226aa390209d22e2e4be88f2729f91b264c1)
(k 9 37 0x2648fa4e17e979070d12662ed3513535ca89152361a29486bae217e8c85385719622e1965990e116a3855a4610649853a1614e5689f8658658ca614daa2e4a48a9512423449a92b03a8aa4e8658fe50c2ac4da0e166858a30ab22e4aca392947c22cb927c2ac43821c83afe4a44693527a0cb1824fa8e1669594b27e1fd17202256519512363182ac858d21e45183c90b2cc8d8710ab2e42490215a15a3048095652c8d93f2564d420e0f93120266c8d8b3296659471f648d2f0c0a7e4ac20e939a24849a84f12618c5988328e1a250c5189330e5f4488b31061cccb11a42c41d510fe146558ad0e2304a99761191562445392b27c4092f10624ca787111a50c858872a228c6094b23622c1564588749ce30e46095728e56cbd94320e07345ccb30e20c454fb2ba53c26d2b2821f45a84da4e244569790d25444690b0575534fc2d8252218a129e2448f1065b4a190b2a241d3308f1942e8a4a2a1fc16c938830fe4092b08b91e48ccb15d2b44fd2127c27d3508f2ac182909462920cc21d1b03327a4648d98729220c5089b4a454d0b0b62acb304fc7954c55929264389ae5881265d846cad2ccba95113335c8587193e58885196162538770772646985689911e50c838d319635c8b17e4b88d9191664a939)))))))
(br 138
(br 104
(k 9 27 0x1f64a41894f16a1844a96e1642523f92b14e6588f0e62ec4b87915e31c30c698a311e3045c8a1132174a093327624c9fa7212b28e948a11822d44a89d8c318e615392ea186b68859721867d84ea421e5070c316e9183a8bb25616e9b96917e1e44f82ecb731c93a3e1862dc30d3925e8d82fcd35240993ecc345c1c45c89716e196839292c426421c4b91b1660ea538af0f20fa49a560841a68593e0ea1f48d87907925c4988f0e24f4a09621721e85b87d95e46c1e8a321630ca092a10b26497ae20fa1329c89f1642e45890206b1965252b0ee29c988b313624c9189723e2528d8fb2e225e8b87111e4e8248710f24e4b504f91e13a8b8a096e28cbb09492758cbf94b24a2529d9412724f44e4a4a5624e4a93116620e6589c9563ecb8923236419b614924e4c92507d12c2d2b6a5225285825832132e08a32f21620fa4c85918e1825084c94e28c579065040a24ac4907416912460906c48a48b1182254551692521481d4908592ac308a116a28c588c10e413657857a4e2fc5097918642c6252516a3c81d492ad23881d45f8cb2f647c508c1264618b54e42bc9389718e4849293107a254259891025a45a49c8831021452916a5b8558c124a47c909311261311fccb09928c478a4a462dca08264b74e449c9b10b2726393e73836d070b25041366da9234d01)
(br 109
(br 128
(k 6 21 0x2543cc5bcb145c7908f29c26e8b94312455d1b0952b4518a0af618463859524254712a20f2368c327234c5b971)
(br 92
(k 9 25 0x27221c6348d1395b448828cb19570f233dc11254fc9391b12531c489022722056b0811731029f8a315e2748d840a5e236249272c22449913f2529989288127e8b84884898127e409a91654e4a997d2c2a0858d6d15a4a48d883902286bebaa22e27250cca98d24a4a48b9752fad6a6e13f4944c98e4aca592f2765f4ba92733a124b598926e5b5ad09f544489a909145c625393aa2c93d05509d0b66989322e27c264a7056a665784088f09f41c7f0ad46c13e4792731c5bc4f8c728d490fb36268cbb96b4e52b2762047190b2c24ccc897d24646c4ed271255042caa89390fb5044f87d9c65cc2b50711e50c8d95f1025853710762431c9f8a31c642cc388f15e5045b923266ac8959633528b8998bb0630aa234838a605a5a89113246c2d49995e13e204468fe24638ca888d0aa15a93af611e6388388f0aa31ca35258507da561c67989d19f2bca189312b4cc14c478af27c50493b221f691814d252ec14c5ba7224620e4694e1762bc53a2e2864cc8b8b11361c4a088124a568408a32d521)
(k 9 34 0x14899987072204468fb126166a195f136a48538ad54424d3d11f50428859a720c70fe348c21662ec538fa02d95a1cc6587f5241a4a08cb27e11a2c92f2cc5d89b0e24f51702ac690e60544f8395243f8712725a8544795f413e83923236244798fb26e26e9c9172ea6a48f841ab205295828649c6d6b4518af1f645c8fada1ab4e4c392322e35aa087d2be4fcbebaa4f434c590af24e07723d1f0af4fc47d1b09c8e29b80b47127a958388f227e4f89c8b24a8ac87927a5a4bc84a46d2b52519d1041f441c952d2244204ad5844a4a58d3181564494ce8fb4fc8d89113d4e44dd611395e57115928225c9f9372a61d44f8910388d65ed390b55cc1b41695a5f4564559022a62086590726e2549194358458d1b0b2c284b83f9272ac6989394622e39cb5107186a1841cd333c38c50d2b27e4dca08e709b2b44f84f99e2da50d3912734caf5249924207f5648f2044690b1462ec5791b24e024d09b10c21a4c48910620a4ba9372da5049e9512d26a44a44a4919e64ac4a5872ea27425cad1295441e6949310a6a584e95620e9b820e6b91e468798319569383f9071e65d879b161567389993710657ca892b3167d85daa60be11a478b50791cd1b0f322e49ca98e713e2d84d83ed3f1fc9399603f91e3c89d1962343b8ab2bc1067390715a29c3e9510c22444f91b15e0f4298d728d4903a9950d71961851245d15a11e27c6b9462ed631374fc57a924f41d5514841243483911a1fc858911047049096e0469e620c6785793628c5b47f08f5a4308095244a49f1220c6569321596a4ce8ad31a644c096d1462bcba9c12ca4c4a893d0796144c91b1c4b1)))
(br 99
(k 7 23 0x718a330ca124e32c5b8ad28e07d96e5cb521022dc6197942c484e71175c45d5890c246c39c30c3889314e32c5ba7e9c85c88d10248834ad21f639c49ccb14626c2a8c320ea489f8a1272216b8949236146718b70ea32d2909493a5641c57519624e3ed492722dcab11711a1743085916632c558b698624e7389313e11aa381c48d1c626c67ae2254a495e27e808d7)
(br 89
(k 8 24 0x678fb0ee25c9383052715a858858b923e5b885a360c138d1711724e4ac4393f0e32b4a890b14e47c468c123625c911174042c434c8f2ec2b4af10b2fc42c948d332c2d25893f2ea5c49e9412fa42c5596116e6b9ae28c4fcbb24e504b089112723c908e31562524b89f97e54c24ea9a3e2525b9010b719e1d44989d2e4504c10a12bc2c457a3607f55c518bb12e7d89f8b72162fc8d98607f27cbe98b09f38c478ab1532faaf8bf1275b42c47192913a4689593d46c6b8af05a92e5c8579963164a4b745cf3)
(br 139
(k 9 23 0x4d8524d72b241c5c92b19e25649ce71863f8fb04d8fe23c5f9c646c13623cab1422445c87d99e1365f92e2b209d564f315a35c710970a11742d95923413215e7986195aa487da8220ebd95f24e25c5d8d70993922acbd9ce1a4c482ad49244165212621228083486191a264609272849527eac8af15a48c9d92b2e25948d9a91825a46588d9f635c929292624045d96e15a2ac4e8c109b32cb78d70b88792927985d9962ac3f8592be235290bb2de49c8f07f15e1565088f2864c8204792522646597e2024a4b704d9326783cd4316e4046093719661849cf31822dc5787f2e432c5d84ca8613256855091404234b908f624244632ea7193e05523c33c7997226e524791821f4988958be95307f4ccf32de2e55f0a109d2645b559079a92588a49361e65c83cd5f2da32c4a8f24685c95f19e5253f15f29254ca58bf3122646196f26e32caf09927e5b8559ae0ab0b226d5902496233cba94b2de3047188113725c9fa9212e57c991962dcfb065a9239c999a1322256af8e31ae4c4c08713926251b0e311e12e2ecf325e21c5f93f0e346c3cc9f14e196578559ae1325b8b949c77)
(br 144
(k 9 36 0x27c2a65085f97d6cccf0731d44994725647cc38ad0cf1c42fca306b27433cd32e42965a8ad28e2345f9734a4f307993e558204b548c2847d07994252c5687717e524c30c20b20ea5c95e29c5645c8939e6718cb04b9410fe5c95311a30c2c8a315638c5693713a7d816a948d3204d707d88f99e1d45397234c618cb1765c46b93d2dc11a2c44dab24dc5b92727a50449d4939c0e752cab1ae24c4f97f35226c5b82d1621025682dc812e4154a115e1ce7198213a0fa13a7d8a7304204ad16a2bc58d291c6144c88410e25844686d62428456430c56a52798a70ca1f4a087513a1e6a4ad20739070513057d564b08b705a1d44d99d24e5049e9492540699e69489509399e24c8f8bf2e43ccb7204a38a89ae17428471196102569a93122c64fc6188d1f625c5aa922522e4e301a19e38c738d70ba32c2e4b714e1f43a8710c45645c8b215457839c810ba608509765a4290508d230a4a8b907993e4693d0e29c83cc4188d16230471ab22fc5387527a0618c1204e717e34c9f8cf19629d4902acb1524368770fa604be97927a1c4658a71a62dcd70a3584b48bb2722e449)
(k 9 23 0xcb13a1649c95339c5d8a12862fc2b88f17217639850c9b1066788585324c204b50e72bc0fa8394917220ea1883a164e49183fa4e2162c85f8bc93667867899a0e5089995b2bc2e24e99619e49c9991e0b21e494a62798859430bf41cc313b1764cc83a3e1e62523c88f35c4e4a0933252494989372e25248089998269839c49cab524508949ae614245b52fa1964e8a493711a1e6949022e41b4564812dc15a7996f2c620455a4630a5d8b7a3e1e633cc30a791f50c39d5114e4dce303f9e61f4b396d26230c3489711a4bc5b963176b8835cc28772a6524f316e49cd3061a0e4bc678d71ce07f39c6b8bb57c19e358d70d2938a48812442450114328439c9c9691421d5510f31f65b8408754c42ee39c751021a4978b518650c5b848a729e8578e72ce47c388a716e4e44b8cb2a24c46b8a11764683495114e2d4e49a913649c4889e8f22dc4c8d726e46d7d25416550d292a2304588e73163ec4a47d151204ba85c9a91444a49304faa2264c58fb5b47053113f0e7262798c11c632c618bb17528c69891a5e12aa3894a0eac860a7a1622649896e2ca5a4d742d2b)))))))
(br 141
(br 109
(br 87
(k 8 24 0x4d43a8f32641753918e484c495109938c8d1274a42ac468aa1c6a183a92612b1e6a898d24e1e624879b5a2d435d8124258835c939624e4bb1372721e49089d11f2ecd31290ab93a4c8791642c4b713d1c43024c98d10a30c3697112a164638bb4642da1d4a6b1a25e4989d1761328f88cb4a4d428673b02484a88550e22dcad0bb08d16212ca71e62564dc3b83d23e34c8c8738e23cd3316e2568b8998a74bc24cad0590ea24c39cad1e6272559322d4b907930a2542c8712a24e43689989231caba022562869c8b72022be69880a5e202ba85da4e2d4d1)
(br 71
(k 7 21 0x2dc50d212025245b94345c2dd2f26e1e44192e172a88638b90e6234e70b91c49c8a188d35c1cd191011b4498508d11722868b88c96e5d8249491721728c9570b12346894608b2e45b9510c20e422c5d05d2843c89929c162162738e32722e49f85718c598bb27a47c8b8c724429cb08a32a24e49985d26e4fc2ac9110e534a487322650c3b8970a1484d3)
(br 47
(k 8 24 0x4388342c598ab0c74a4b78d70772c45449714614e5748596e45c18e9f8c30912c50113f484c6825ca716a4dc618b91765bc8b88c96648c6987715628d330b52020d263863a66234a985baa22a28586384ad332ec6a4a722645ce757c58c5d855a7235c2d49931234c519012929e84ca3244ca79354cc9495f15149c2c45727a27ab885113545c25d0b0a72dc2a24a4b11ce2d425cb74ac2448ba020ea9c85893548429cd34bc2b439c6309929c808852163cc388af9760744694f1720e4698a324c49c6394326a4643b8e738c2641cc8d0b120c45856a1621c7182e4bb24c2dd010a31623444c87911639c5594e186234408b7232638388b926a6147989924416e428a11221cc4188134d1f)
(k 9 23 0xee35c5385728cc99330a35cc9b95324630c49c289662921dd1707724c2ac35c971cc898e30e325635c538b70fa4c4948c70d749c38d1339c28c28ca714c2dcd32b48083b86e4e45a83b926146719130b514c2dd731e635c558b30c726e4cc498ab2a22cc688d62322dc439760b52ed5f0870ab39c51841986398388d11461e45700949912a284770a238c4887190e1ae808b30650a20ec218b729c1e45392915c2dd4303b8762b445843a862ccc290b07738c6c5010e651835ca31564052f0a32be4ac398bb1663cc2045310615c930a194215c85985232244288811ae2dc2850131c1f0ad2564842b8931421f4388f31761e44089d2023444892f0e661cd347c79a6a2145b85ba6e27a3891904b8bb35d3316f28c4a52714314e4585db0a1768584388131c176a198526e2acd889d0ee28c4596f24ea785b83890e204618991447185b92f18e808978a110a4988c8399721722050b1a22c435c990e314e31ca30b918e29c24cb1202344550a304529c4e88b09d2ec639012dc4cc459e68f85b895932244318811262cc3991310e11f29d3725e25cd30d714e2dc93a2e1f84c93516e262738a78fa26a2acb6a666242657f18e13153d170429ae2dd010b116e15a5da860c653c5babe22e3881b4d72e21229f8994644ac5988329e498d31371a620c9195f1ce8588b9c629e4a4718c70d63444c90b31a938538328e728c5688109914e22cd71292f2ab81f4a74844889c8739461c44c94f2865c8508b91866383b8991a234c518c31cd1f0a70a739c1564998e14448cc31020ee25c7d0e61c45b873972272688ba89314e23e9b93224e1ae3b8c745c47cd34bc4f))))
(br 115
(k 9 31 0x122a48b51761621c623c6b92945c8f94d322b693309991a574a38ad16a26c5d8ee22e6085da8622eaf87116e08b305190731165255108b13325449c8c91f244408a396a4f494a7e2a212260a6a08145c5b4911194d581058aae2d445c9128e465890cb1821a4b11e6274558b51764fc5f8af30aa495126a21436841322164388954840812be908b5266595291355444893129a5d4ae87712a5089a8a18b69362dc2c90227ac0971262594a695d2ea5443688511a2b43c89124e28649ca12322657902fd1710623c8f8991c65948114e2d4368ad28e2ec8c92315e2dcb9038c558b71864d44e92f23e40a424a45a89314e252458ad1762444c91928c304c48bf23254448856a6a9c90b09d16510228cc897211a4893312632c24c530c21265a88b0bb30c10e24c631469a85c8aa10e30c4085ca7a624710b91c6ba84e871aba938aea1611a42c409290e232cab08b2728c8b731c1cc1625c9312924e457a5622c5185892b28e32c6093917e2543590612b15e23c9fb2249ca39230e61c44693a0972e4a48a327222d5b0518922ac618b7262614a6935052256c09390f42e494a3e0c71d458872182b882e49716e4a4f314707107326d2b1820e67988b2ba15e2ac538c718c3046d1432d45189c9290c25253512114e47c5a95d1465b89c906498948c742c32c3689586e124284c712b55c8b8b508330c2fcf31e44f447c6c5293cca19471961744cd4d0a712e418949334e420ca3264216398cb164d1)
(k 9 24 0x1322fc16a7d9765449f9291469c92717e40459829cfb2e46350b2ae5b8bc9622564a4d713d2166385b8c29ae24c388791722bc458b50ab31c4c92b46435d490af38c25c7d8ab1964fc578599ae20448d3326a2421ae65a52242688710711665c8b516e57c5f8c745c5b9a229c7187d91a2844c84b15a4fc5a8689294842bcb121620c38cb320216e6586597e17e4080dc2a8631362cc8588f38c8b0692525249788126a24c5f47da862dc8591931c12e2fcba935524958c716e4051730c38c2bc5d8634af2cc51c8f13338d1727e25413345d495d42dc9a9272be9b845aa20e345cafaba13315b2bd1726a5743058928e584699511c69085ba9e26e404578934e429e6893f13f2cc698915e43ec0936ccd12a62b4418870e61723048b262272b28ab8ee2bc28c4c921254b71c60b92dc4e54f1861e44885d16a5989093913247890a6e61d1f05c8d11464988716a4cc52cab0ab55c45c9905d51c57c45cb71a69189aa16272525370951465256513730cbf0a891f2045990b35cf3)))
(br 147
(br 115
(br 113
(k 8 23 0x3f891095982559164c42887911a284679292862e421cba98e08d15629a662421425d8c207513a4589115e4cc519292c42522b48b0f2464608b9286114658c70c21225f8304872ed1705887922c248af1362ba23d1912a28c5089aa522baba8508da2047d08b17e2e4609190b232c3e95b2664bca184ba5622e1745c8bf12a48c7f15e51c519322560ec659791825245193513618e2888f17e10a909430fa2e499a7229a4c9424c48c87d11a1a43a89512220c1ac5f1361328f8770fe15a638639020d61fc2bd251395fc8f9172e42629ca5e0912ac639290991f43599613125c4ac772c4db)
(k 9 29 0xae9531f4419822845c85ba6a4fc488951b61b66b8a9ab650ca587984c9062052b05b9a24789492e2b444c5c98e1465f8790132609214ccd10d14a44a4db0d131c574ad0a145c47856a861841961dc2a91925218d330cb28c4085b10e22c8f8db11e3e8518f32e44a45c96e2fe12913289a8e2e4a497e4e89b96b172284af1390f236c4792117232ca492954436c65a4622e32c9b1490a38623e8a126247c5741d07d1149484911e23e2523e9752561244cc7934409f2563e93111a284568911ae28c688af092b48794d426a52c9594f5a4a48a3a4a5f452d6d26626c518af09290847aa223e5c8479131b64b84a4db2a6344ad86da6647ca39231e612958c6082d10e544c295d27e17ca799635c28c6d8b71ae24826c658fe958344cb23d430db14932c5b8a32be21c594688f327e949352ea2ac45902047a2654ca48af4cca18579ae22cad8d79968b9620db4a40ab1f46888d136588b787d264264972621566b8911850fa254c10d1124304a10f2b495109107f344bf14119636c9b8bf15a4d4a30bf2e42e43c98e13354c9f94f2624d49589d0cb31c9b86da5228a1614231c4089b07922c348bf1432c44785594b15e1852114629e48445a5246452c26d2b18ea48348812544dc8988b2642044e94325e4a45f8c74fc24451a462862d22ad6345ccf00e428aba5b44696526a0d68b93a0ab244918c722c5049aa6e0ec274570610d22a856ccb1e62142b8b70da2d53f04899614ca996d32236cc1957076214568f204ea6a15ca18c7135164369655a4988791c41964ea4208a50c2d15e0a20ec5a935242a888f8d397d26e5952b28642c1c858a662b68b87930410e4a89213a0d2639312a24dca11172d2142909334a41332acc10e25046d81109f284248c72522d53903b89f18228c6b09f26cbf84697e17ebc8929062568f8af2e4bb))
(br 121
(br 148
(k 8 23 0xb70a4b1a47c4c44b9231fc48d7b0d1624524550b7694ce8bd95e0af6359513a6d86b94313a44c2c94f0cb3442c48145c54ca48d12cc16e4789f1ae204679a611726426cb114227cea8cf1ae2bd3f09909f39a32c9b98d3662646d9a238c5794729e2cd39034d332f245d495f427ea4aa248434467d170d12c41a22754313247ca394f2de5096529a08d2c44ca92144524310b11242b48b9912f25ac6594d14634ca78991a2408a49872e42665954310219e2e9872e671c6596f0a253d5108b0d15a4b30cfad280845a72b69a2264658b715a2e4288a9ae651ca58b7a6e2ca3e9a5157544d893329223ea7850a621566b8689392cc4848116919635ca789945d35)
(br 92
(k 8 31 0x9722ca189f2dca586795e0eaa886308b1b44885886792550c488972821ac4791f6cc36ca31360ea6999d0b73045585891a0d234c3b08714319e4f88f15e13e41c6cccf2464e5212ec0ec7704f97612267877256288a493904fa72634a489b14623c751622ac9905312e20c3591f14623c6984fa4a9981644b88f23ed999d18226ca58ab1460ec69867a664084f827c69132534a492111e678812d413e36d1f12e2dcd104599e47c3b96513257c2894f29623e95a8e16a47c2bccf2cc5449f9351a213a544598bb31a28a1615e8b8a089d0a12ec4889b1460dcae85792e19e5993313245ce3)
(k 9 30 0x2a626a25ca18b31ae3c947574b093f1612de36d750db52c4d4e32da2966c4ba85153413533c838c1166ae96513226a71840a16404ab96d5f490af20ba9283b1a232c508d709d33c4786896224a8584eac251cd89322baa189289a9322485582525408f15a57932718588751a29886b9660f238c4792545c344599175349085d88595307647d070cb2dc42cd705733c0ed2115d2c45984689f50c244650992ca2445991e0ea23c5993753450ca7a2e132494e31a427c67a02b481c8d105693232c242a19622bc32827c6923c2dd1718542c15e56917122718c28912425d8568950e42c4bc89213e6088b96607147cd10b108a1b501262b48b4b6212240a82122142204a98c19c623cabaf216a8084ea563055109289916224a5d88f96f2745bd3f0af124a58cf09d12a2cc8f04ea668b86508f932164508c111e2cc5051738c38d7d02b4588a1094e48cb1256d4c68e3614aba6e28245c1da42132b084f8cb53480ad2132ba9312a262440b520a79c613634cc394f4dccf2a641c2b4af0e351c4c53f26a1ae608839761c68b88b8bb0fa38cab13311732ca197d2c24dc838d312a2f2678e323c32e679661b64ac9a94726654c599611c613e2cc5a92e34c518af0b13045586d976a88329070922bc598cf2a21842c895055a2e1a46792258445d3f12b4dd0104091735c4f8e3166286678610b12ec1c8af1a64fca884a8b29082ed0110254c6986da2e68a920591824f88328e544388b513647c348a11221371464ad1f1226985b9962026b8b31b62bc5bc3442ecd309596e45aca484194db16614726e5ba621224a8d70a12bcab0479216d4cf0c10c12845789b99e5443a8710b42ec2448f25623434cd105a32c2ecdb26a2cc578f215626c5183e8d72843c8cf12426e678ab15e54c990a138d39)))
(br 109
(k 9 29 0x15e0452bd392824ac2b97f17615a3489192232c1fca312531c9785791a20429cb12c625c2b49d12e4cca19622ac2885d0e22d4428a112a2349c85b85b9a22e4ae8ad2ec50c830b12040e25098e2524c84e92215616e5d8a89852d62d44a93713a2642ecb72bc1fc810bb2b42dc8303f24427c4a4b72c4494a098e8f84e9511622dd2b0af31225c34875162574418811227183f8639022ca2449f0ea18413a5c93218e578508ae31a4949708312a2042898d2a22cc8f96e2862864b9622322645b8fa1625d99e898d70948fa0f2194b11c6042ae8810a724428853d6323e2d4ae9320cf16e27d79252568b182dc991f4a983eabe4c4a6a5631215a949ae1c6079574b68a2d28b486b89d2657514b31c26a94828af2a885345130a2dc27c4fcb7256214b2aa22de5186797631cb942c50c50c50d5325e4fcbe82ecd15349aa5213e9d8c6a46149594a70b124429e94a721622e52b1232725a4428ad11a22cb08911322ac639ae094a6e2dc9c89944c5383e9a635c9dafe254a585083c8e22c44d84d9722145b83ea4a16516e34aba286568588a11224083e94e16a1d8459130f226a948b1146204979322521e45a8c71764dc158392a22145685516515ad993e0ae26a5c8a26785d92b1722a29c9911294ec13aaf98e2a6a588147c4a43e95116f0fa9a89aa4a172c28a8a6e26ec68ae89a8d2264639914ac6ba168388984e8ab2ae2dd2b0ee48c5a45793f10e22cad29e162658b32fe26648c1fc97a92538488b962419e558b94642341accf2ec33c5d9ae12329c6388713a15c5992f15e1fc2c4bb10a16265a5209b33c25c7f15615a45848aea0fe9791919661c918bb38d17)
(k 9 34 0x1ae41c979561646889b0f253c9fa1613e5593f2924d4a5885a560fa2784f8b683923058946438539a64c4a18264d335c2c4b332c1ae4ad0b1a629ca19130f24fca492e1ae9088f18d1324aca38792864089483e962458c48d72bc8c85997229e2462b42cd0b2865887f102264e312a11e18c09922c8f26664cbf8b313a5583f2964ac23d1310e5aca189499657c9793f0ab2bc6889f45c2742c4d70af38c538d312a5d85c8588bb0d34ac5a87917238d0b0b12cc4a93f1a221c8ca3e176344bf27204e9328582564c89d42c518490421c4568a6b1a1a2ae885aea256839a6256408688c21a25c891a4223e9c95112927648c9890b2c62bc8f9430e254c5588f10a5d84f9ae1232265447d09d42c5c9621ae4a8658d72cc15329e4fd072161244e4b5594b08712fa2ccae9410d235c9895115a2744aa020d142c899011622cc349510fe55c27521172608b492945c2526ba325b847cd1276252859492321e48b8e31726389f8a88505a92d2c28a0aba2a2bc94d26210294895a6a8583c92a1626b850a4248c4ad1723252427e898b31024789094609127c5aa721722449d94918e1629086114e1632ec8b29626c5750b11f1441728590214b292958fa1025f814cc712122d4305a890972458912166981c4a113a1fca89350a2124898af14626c3c9211024a86388f14954458a022ba91a0e08393e9a8b48d34ac8c98d095ad24593911e45ca48d72464c81624887522c8f9290b22e42c52b15e4e4368b308baee42859a5e08145cad14615a4e451a6a1662b4518af23e4a845cb10fa20c3f85910a1b4568af15d2cc3aa021724851312b17e254569231a64c85c97925e4a4aba160ea22e29cb91461724097515e284c738ccf))))
(br 144
(br 92
(br 88
(k 8 20 0x7d8cf0679020af1c4db24644c45949252958a70831f648c8f895aba4d4258af2dc1b69f8a327c19ea589727e2bc9291e1a2a388f9660e20e251c4195e25c598a713e7184fa2e0af22c688e31b611e6795f1664dc61c38a3e16e2bc3a82491e1b6498a1156398578b72b6518578b727c22e4b82995e2cc478a326c50456d512922845994307a4a4be8752b29f9e624a52c2dc9719e19e2046da661fc518a72b48f91621c3583891e1dc1484906215a20e388d21366883908b1fc1c4af11738c45ce70af12e23c8d08f2cc2749f0ad28cbb)
(br 52
(k 8 21 0xa183a95a2be50c8712e10e928274fb14e2fc6392620e45c8d056a0e559130568ea23e4e9172dc2ec9ca6a19ea3845d6d19e94854cdb22e4d4a38810e22d45989717e2aca0a7a0ea2ec5f8a70812b4468ab38c2b4838ab96e4f86998214e2ac4f84291a1fc25c8f18e2d45b83a85393a7d9ce09f1022ccb08ad24cbf97324661ca08a12ba1ac4593e298fb1c613e6d8b19172ac2ac5d9ce1471ce50463166678275351666084e4a099e2acd313f08125c918ad2722c26989f1264a4b713d2d4f3)
(k 9 22 0x48c4f4b50c745c931821ac4d8b724a22c36d071a623e39cfb1165054b2fe1cc26c559ce2824192f15a51ca785688f27c15c4f8e72d439c2d09f0fe2dd251796b4154bc8ad4d45ac4f8899775fc9794f16a9484fa2e678508999ce27c4a4a312613e4589e98e13e5f856a2e1e6608389a67185783f8af36c6388b1a61567d87391e4ec29d390d318e83853a521a24945396e0af16e41a6a07f39c4e95b2764a4498af28e25c7d8bf18e5d84ea2e1b64f84f4ab0a654451d0726e126738e304288b5b438a3e2525b828e5d95639c5ba4a1660c414c7327439c25cbf17622c8f91716e4f82751720e4fd2305daf26142ed6d4e4f323427a6d845a0e29e1c49199e11a5589997e1f69785648b27a6a49497d15a5b85b9a204ea927d8499561b65785d97e7385641c54116631c68aba6044cc8d4e433c28ce718ec283f8c723e304518b71764f88389f16e39c5f8af1c634c5698529c33c27c198af1b6a18b73524a416e4f4655f41e8be91a2b5171392c67d88136c4bc9c8ab15e678468cf1a6718234fb13a3886795a13a2b4208ab1461c439d4f11aa08ac94e2fc1a67d8732c61dc3ec81116498838e706c36c9f0cf20e39c6d5392529184f9821f62ecd10ad17639d1715313e50436d1723e0a6468839172fc41c429a222e10214cbf19e66c930bb146344e73cd6d03ece719e36c13a2c9e6614204ad16c2046889320c53819882102558104b72342488f8e21290534cc9d146204458a72fc104ae871146304248389e69c827ad49c91f6bd8c12ba1cd174d475)))
(br 104
(k 8 35 0xf3047c594a43193b2661ce4989493632c698c714ebc8290bf584388fb2826044a42343cd4311a1467389b956948acab60eaca8712d62fe6993a0bb2349796330c34ca11291142e89ba722c8698321764d84e9262525381e62c98d2346085226e31c610c7584a084a4e72f2184388d31764dc60a7a2556d0ab0e212a288c112423e4692326e604b092b1f645c579410921c4608952dc4e58507992a2145089d2faae839cb68af2ba25461039275490e711a5249789f1894f445c5b4739e622c1288d1d45e4b70755045b43930a564ae8190fa1c4b116d2722525087d2825742da4dd292fa1f4739853025745913d2dc1e6948bf16647ce49b5196148658921b65892f22e11a09f91a5b52926e2845918e39c2486d96245c274cb5a47d8711821e64aa6a28652525)
(br 96
(k 8 19 0x4922e44c5995b0a7162ae8fb286b78ae93362c6b8fe4e423c2747f30c2844e423e4cc2eabe30d691fca4aa60591d4a4a6e0cb1763fa8e061ab22fc978a49ce1746b8fea8873850ce72da3f8931621a4539c610e2ba13e5d8873cc7d91317e27ebe8a729638cd307d89251c898e322e1c6799361022c42888b8af23e30c459512ac2c49b1260e450842a869e82a63a995564be8b13b20a49194127a644208574854e49b96e2f22c44e8af91723e35c719024f438d511951ae4d8d302d1452507988f861ad61567988f8662f2a388faa661432cb116635c47c8b9c64dd691a49e95112a20535)
(br 91
(k 6 16 0x618a74f5291875748b86d99d1c4c284e89730e194a78cf2c6a084d553494e0854d2530a6343a97d27eac80f53512e4a537014a7a5181495e07a1c951)
(br 80
(k 9 23 0x5e4e71f638c799252ba0b42285d56411a2045b49d564a395d16a45c5f4e30e31243e82485d4d44984694e6343904a34c638e713e2bc5a8bb1061fc368710220b5591364941293533c308b102c4db1162cc4f8e318e29c79a6a574468d32b220e57cc888d26a38c11e399ce2b21cc971070e6698c70bb53c2cd2314e4e81fd591162b2698612c2234538b315a0e692b1a11a1fc3081fc8f34c61c4ea6a1c89a8d34e46907f0590611c6348932b45785787208141cd31132c43e8678921a6468a30ad35c3cce707315a5ac27879a2e6543fa3e15aa78a7113136568429b68b86d8392bc2c85d9ce15a4d58727626a50c831431860ba4588d4e42b49d0db0e32bca31131ce9589d8d2a9ea892f0ab1b61b63f8959ce15a5d8a719e8f88991f34c45c9992335c2bc214bb10222e3f89719e0aa0b24cc8d1862046d0811242ec631512c42343f98719e3488f93718426a998af35c699e6b68b54a40496248d10711f0973ccc312b1e6518c70c318e5d8d706191a9c88392323e478799260d25a81b5430d226c7f0a19022bc6b9a62262349aa9e23e5382508b16636c6b88116257cc393545d2908d1c53d)
(k 8 28 0x5d8db0cf57c50c8158c4d44d49a8e230a3f85324a5653310648caeac613ac381fc7752c50c8109d2cc5049a94362414c62c9193a3184b8cf22c286458cb13e2cc57cf309d23c21cad163704bb02747f0972b543116a48d22be2743b92f14339c7194607f204398bb0811b64e8b326ca88bc81484b89b9232beb1a922f2ac93b1174d4274bb099b52a885991a3125e49aa9e146c383a94eb68798cb14e2347391f13a1f45688f22c0a54b4a409f4d413e29c9aa663f8d2174468b194661ca887212913a0e4ca9853826044088d4d46a5492a25653f02ecdb28e4aca186b1ae20d490ea5f43e87126a27c4595e1364a42d54314e2cc5e51f0a4892418d705d91e56cbd98727e50c6b9c545c1e64683d1266244e87207752440963116064148a31d41d5352a21c53d))))))
(k 8 30 0x8f93e19e2753727e4f94918211e4b8ad1421a49486d09133c249762d4a380cf23d4727c8f93744c33d671132bc19e89a6a1311869f9190d626e67a1613e284a711f1a255826e44c3e99e4f86b1466749899710b59c538c119650c44c8f8cb2924e9472a69584c8949563048f84e8a71765f85f8fe132a5847a4611e408750ab42c5aa0e12323e5f85f1565c8858a399e634a99494bc13e9f96619e7d82de8f9371027d89717626e3b96313e13e2b48589d24a4a4a185c9764e49d93d29a4d4ae84ba7e89826e8991f146678fb2a650d2b24612b13747d773cc54d0109f15e6888f93765cdb12f08f47c9b8bf172524e312b14742c4992f20e3ecd7)))))))
(br 88
(br 121
(br 148
(br 138
(k 9 29 0xa1aaa5a4308ba2e45982eaa2ce84906158c0b49d4849880c2aa96d3620a4ad242382d28908aa5ac1a5710fa5645c551204484568b90d445c308120815c499a9e2342625445d32a4b4c69712ca0e82421ba2ec4822e4b8731461363f8cf14159445c9f2b427e3091b17625cc496622ea788d15e5443ea9236236236257a925b43c88d2646c54336c858504993bc36ccb36a292b68d708f2cc5c8a11276446c5330af56c89847a624aca793f38a6741de4c9315c4285212a2228a38598519de46c97b122364685b8e60e6b88451965944857d0b30d4ac8990622bcc30448a1264b50b8b3e4fc1466c47d0c258c4d9ad27e4b54916a644598810f248444865262548b18a48ef20e5198714736c8b87914b67c28ca98921464e83114b1c1544839715ec524a08bdaca352a89431492b53f09f9521e40e8350ba2bc148a11025a85195146c544a199d15246cc684fac616cac86349752d4514923648cbb1492469981fc519332345bd715a525)
(br 146
(k 2 1 0x44cef)
(br 128
(k 8 35 0x2929ea424b422ea7a9a1494b4909a21a2a288da7e1a25ac9b8cf2d24585152116b5b45190b29e1e48d95a2da35c46c5087d45c4589f0f21a85484913a44c919ad23652cd892d186484a49d60ad45c2994525a2bc3c93f0fa27c45a4e1a252435a568d145c5d022d212b4758a91a2958b4a821a213c678af2d441c8d8db242998a31c616c398bb0fe449812161044843111a5e4a08689d612d485ad06a1142f26895230ca5851a6616e8b85490e1174fc9705d1466b86d8d11528d8b695a05d2244694215348450d171a4296908a922ec48b693a2bc46c7967433c6b844a2e2843e88d06a2a571)
(br 131
(k 9 31 0x6449b9b65a432c518bb0965a4d10ef5f45784b8ef5ac344b70b69453443e9a92929f86daa613e1e4b78ba3624087795a22e22ca486da4e344292459321ae5485495e1a2248a488f95242c56946968a194925a1834fcd12b26c4bd98906a2e4ceaa24ac31a8b8ac9450529f88d05d2ec229162aa998ab93a116e092d15ece845b62524518568811462bc438510ca20c4e88d184224d29a931a5f4c08612b21a4a11571814cc515171f42b44b4b4a66bc82ac8b30c284408c36240524689d1421f42852d03427e4f9a215a2bc1f4298c31a21cc8908407f1746bb3a27c4389711a6241886a15a08d30c8b8d15b44fc5d0621546d92d15e5644906116945cb90a325a5493d16a908a8840a2e29a47c858549325949ea7e27ea988f8c322e95840b5a27e9982e8b71026bc559572f693893b6227e49ca293a1b63444e89228e2a613abd9b6544d6b121b615960c5d0b745cd796d1329682652728a194c096d2564cc9f95116d535491330fe45c9f86112e16e4586525628ca48308422aa1a93d15230cd889d484eb)
(k 9 27 0x6889925cd16acbd86519e2cc5d96351426eb189d2da51c3c8920af14549d9136233c3a9794b40846888a14655c3ac5ba9a4080d158d4d26e51ca283530e1e44e96d11693b1a1522da55c57892c08a69de12d344579810d13ad410ef097205510b70fe0d154c5151749c4b4a317628a4b8b493233c778af17454413277a4e4b432caf52c0b73ac991ce25c59951176116a58ef15eb88969173025c4ad0a996e26c978598a30ca7788faa25b45c4af46c7f13e5045b8cf14122e2dc6785620c5f4b914122e23c8d8a319e4488b89b16e5045709d0842b43f91b0a21a88b8922bc32845c5095a4ec5b9472966544697d2b65448d8af6245485ba5a02922cb795519e6c493af215a4b4c305d3442bd3d0fa2d5211810ab19e4c48d97b29e62c5b9510ab54c4cc5a94118641840916a685ad176240d65b8932641242e9de31620c2495522e3ac5d8a793f1329384ca965f453d1b1176241fd8d0e74cc779a226620c598ef2b44b43ac6b9321528d88319e544264ef0991dec484c9a2b8a16090aae29e75a262bcbb890ade2b448537077a369787796f48c5981e4eb45c989431ae33c8f93f26695949)))))
(br 128
(k 9 37 0x6245348d36c5983a8ba20c4383126d91e5d46086b10621c59a062862bcc31072b40ea8ba4e28c40ccf13a30450d890ab1d49e94508317450a4253c4dd0312b6c47597515a27ab294d09d4b447c8ba8222a484490b75e427445a4e29a4891b048a2ea48938830ba2dc3114912349c90a6616e27c678fa1692de8b97128a27a5652125a1262b24e98226e489532f214c8dabe16e1434848b23640cc31690e31262284fa660ba8b9791221f48da1634808a34ad228c608910e45a846d232fa2cc1c8b28b509a1f57517d1541a8a48fe22a23c5d13d6545d5a10452b2af9c50cf2b4575c93626745248da9a6445648d9b133a2b4d496560408f08a38c75aca9893d5a45a47111b23448d2d16561449c89af21532b2aea163c8a09073441fc578938a48c4a423ba2e2922984857113c7183ba6626e514b290b24e4f899921312c2890afa36c15341c679372926249ea4253c5b51b15a42c9391626e1b68d969116a6846d4d21649ca792b4b45a8489b1206116b494550416e4b92d13728c4858925e24c5349f14d46c4854912d41cd12242d61349b9164bc839151651820e262457a62574aa8210655344851b2920b712e2bc3c88a38c8d86a16e9392345c1b6b58d707d2dc4991514c24eaeaf213e454aa9451d649c1089888b10e60a9e2741175749592f292b894d65429a23ca98fa4bc195891c64dc9087104229aa289d05a5a493a5a23647ca28a3216216d49694cc46c8d09b91f2367245992f24e5252d34415d5c4968e25a8978b708b484858b51a241c8aafa11714d235310d24b468887242274268b5124a9)
(br 144
(br 160
(k 9 24 0xd222ca4859aa648c2e55b09723e4085bc432b669c6099d18933a2e55327a1cec297118b5a4174ac81c56f2a6ca8c10754f4aa8ab54430aa48612e267439a7e172053224db06a18c3e89f0721746095e8a8918388e61d46a4b31162041889f1964e85c8d4889614c4a8a27e49ce306a4b9312388ab13e274514c1166be89fa6e2b6689790970e311a124b728e2866d8b50fa24d951535f4b684f86530454c3d3622b44b43053d30a5b4a38ea13eaa8bc88d51449c519532863ec544ada4a5a4495c50e26c48b8ad1748915313e4e82b4db28e0ea9ea6e1ce5585f447cb715536da90ab204719470731de568e71174f41d43508b95e4fd2319e1164f8bd9510ad5a52502d352bc97289847c938ad2e415a93afa15a15ece93d30e26d530ad51ca4838a2e0b927c3911f15e2e857949116494ef0d89126b8449820a1925564c3861246779272fa3ac658d70ef1245586b9b6275370731530b657c238a290648c659124bc5597d1de2758907f09f58c9689d0ef2e4274710d724c49cab1a503)
(br 172
(k 9 25 0x28a92a2e274998608b951c559311235f47d89992b54c48c635316251525a38ca893b1171f62869992b30a51c9895d25a51471a3e6740711128a9452fa5e4c129223c718b91de9f84e8b92924fccf1571ce45c5993b23e2faa19451c65442a4a319e28a778929171de5c8a28b32da5e53f1893acce9494bc56d3712313751ca189795e554b692b1462da28e57a9628a2ec95a2a15e25ea5b0e28e54ca28a31472ed9d05c95e524350c30e2ab89596d2ae25c519492a661c578ab0811248a8ba25a758a39532fa296d8937286998449530ef51d3f0b9044a4a145530ca0f4495b112545433a58c8f9432f25a5952faa395727e614c69453124b41aaa218651c7596b2662ec578cb06a2a44e8a28fb45c2989f14722c4cc6b07d96e8f84f8cb1141cc548ab15e28c7d08b48c2ec618af0e4c141c038a4a57952454ae8311472862a93b26215e495490a9a4a4493f2aa38a3ec6198211e2de38857aa6292ae87313e3447502d0c11a43a93a28628c778b796e5c8388b74dc305451b11f6152ae8d12b6182a48b55f41474fd5525a47cad9310839de9b95309726e0973054550c4b5250892bc5d43c41d4345458d45116304c69853061d4ae96d25a4ac98841ca2a2aa49232762a650d330c125aa38a295333c55c5150736262460aa224a30cef09f31e47c9788f9473bc6590f15620e6d9490db2a5370b517243c26638a2a284ca9312f2524619892ba27c6785d5f503)
(k 8 28 0x19e2e8898651f633c9289f31a40d9522a4f45e595154af2f25a53d11655cce816a5a05a27cc12564bc50d0308d4dc568928a8a262e8bca1e2a6b684dc8ba267183045d11a1c48aaaa2263045682ea1ea28c49796b48912d2ba2ac8a8c115a22851487af25b4ce95525e084958b515a4557d2464c42aa8b93b1164bc608810d222a3e96d12d624a2845c9691551c7db8a28e5559503ec712bed68a3b2aae8ca8aaa5a4489696a28a575b10d6a2a38ccaa4a13f514718a311644c8d0c4a5a2fa8aa061151260f4a38b30320d4be83911ace84d2be2241112f0e2a4a2d4989032aea3af25487189e8ef25a174af9552a22beab96d26e4492b15f15251c9588b1b62cc2a4ef26e8989e82227a50887a622b51b)))
(br 104
(k 8 24 0x9f24aac92b47c9f92f22e2623fa1623c778988c32168183c89221621696a8225a4c88b9721f6535490e75f4286859d6176a287da4625c5c49f93d2aa574c09792ae1d4ce97d0ba46c14723c9992f6bca995b2464fc4f51b172514bea92878b797d23e4dc3889929a5d45b8ab0862e445951282514515035941cc28cb925e5f43f9892ca1e4248971de51c4b4992f24f44fd1b1d62a487a2613722e48d0317227c5b89728a28a2043c89d0922ac5c9c535a48d2715243c4c8eb3125f507)
(br 92
(k 0 0 0x0)
(br 158
(k 6 29 0x1155248113a1123a91f21644c5257926ea08b50420d44c9a531a5145255d0c2604b49510f2234b284529a494115c1)
(k 9 34 0x1de0ab524968d2544898c2ad2574be89d1c60e49b854cbe8ef2b2d78ac88b9c6878ada3629a5988b91b60c1fc81a561022a68b9232fa514718a48ef46c51c45d3f1493bcc4822ab22b24089b9454b456cb31496050f1174ac43c0e887a924944e9c53120af45cdb2fab48f220620693a823120ef54c2a68b93f21e35c93847a8e2444b8930b3304790124ecba8ab15146d491535f4978baa82755150408ef16640c7592b2fa45433d535642051b28a5a50b073a162747d8ef25e45c3e8510f20ef22e39c91b1a388d4a4a43c495371a938c51c51d271034cc9f95d28a2f624e0e2495692e6a99450ab014afa2a16e4bcae94911a25c4fa1e09d45475881a664fc3c8615d425ed495333a014c48ab2ba22d7d12721e9b88b89f12e5d49988311654c8f8db2564fc579c60dea4e625a92768daca07121e12445cfb236236baaca184969492162043d00f430852564c08c6830a2a3e8e32920522488b5948597517d204ae88d5544549109b8c13123ed7d091afa559c51152baa98cea4a38c1e86a06b86e22e7d94f14614ca988b25640d650c242c9995d2f252446b4225a2ea23c96a8a266b1959292206558938eb4dc25a58ccb16e8782188f38c2d6328e315639c43c971465544998211e35e878792aa55caf0e314f42d1b02da1623457916a69529880d28a8e313648c9b96d5243101f6a5154fc22e4693a564b294d0e34b422a65a9e28e6095b14624a578ad95652c45cfb0fb5f44553b15f27e2dc3997914652ca193b29a38cadaa628e9b828c7d8ab122235154ac15ea3846a069188b9d61f62be514758af1de8aa3610f5ed5d11608a1f4a58eb2363bc518a696625c4d84f88b24a4195f0e72ac08a8b9ae27e43cfb42d312260c4679515c45c48a9d92aa7249f92b26e6a45155913f5e4a49122e252499)))))))
(br 115
(br 104
(k 9 31 0x1294548393b0e65b83594e204438ab11532ca4812e8a935224a6857849065aaa0c5152864aca68958b742d2914d2e45949a8e23a85b8720ea41c9691b1e4534a916922a494ac9792924a447ae20eb0fa20ea39230929497112b604979431f65743c93d2642241366583f96e948770e22e42dd210f2898a309b174b88191521964c9412a21c43ca2a27ea68ab09e26a57865ae63629095b0cb1fc3ec6594629c32d4f091a36778908a3a824a462d2b1428988994724e3ac999231ee0fca28db13213caa92b27e32c4388f0fea189384ca263dc8d9352e22e4ac84d11a50c51a4a1ee55caf8791022e43b96910e2aca785b12507f32d2726629c3dc4f1161962e49294616e968ef1d62624a51b42c061174a692b17258c26a521550fe2e4d88870ea134a99352242254d28aa889a8f20cb46d491292364c9752ca0fe6249d93f0fa2bc4c8791525d4908714541fc50a4a8390625232c0fe949321e45c894ad24bc4556b28213a409352421c5170bfa261b66595d1de0e69a92b08596e8f865aca25c4b4af2ea24e6a5251695c41e531113282918519d60db2462a45b9252c651c95a5a83812d4a49ba0e49495a161fc4b51f12e50c57ab225a8b8968659d6a2841d0b24e9f892a921564783f83ac5793f2663bd072644d92701214649ccb0654940c91f1421d6478391491e49881e4992a51507d26228420c4da8623ca491f22e4cc759ee112624b49592621f4a495508923c55889a4a4d44e83522e28454a424f8484cb246654be95312130c5c8a325e29296865a6a6742ca2e93f1463dc968af26a9891321646c25e618e218660c8989b2165944c96e09192f082274a28394949a861152a49155c50f)
(br 148
(k 9 29 0x1c62ec4cc4f84952b24e1fc5691936c36c990db10249c998ad3bc5da2a102a185691524630c5d8313023bc1ee8b88ba4627e618bb25e929511d6a487792723256c538af29e2649994928c146524938f7454469431026584f91922c2866d822e77902264538972b4c487d25a146538ab1261de4c86d88a2464d86ba4e3aca38cb5243bd510991966188b96a8a88b46c1ae0f24c8778fa4c5152a436c678bb262554ac85a91e32c969455348f8678cb4d42a42dc9f29a54ca58eb24e28caa92d08a112b185ab124fc0d64f8970ba4c84ad570ba4948b12724a6b8929de2a635d1b08114629c048350893621884929a3bc750929ae8b8449760b714646c92902534ad056a2e544778611162ae538c494624ea7853a5614e5b88d8ad49475a6a8581416a4448832662e917675211230b70a10fa3ad714ac498758cb24e6d892aa622e3ad430cb2a451d4d15512d5b4928c315e62493a6a15e2dcef027cb7624459552662a45c92b1429085552126a2a44d54d15a2d4b889922a494a30929de1249a91f1864cc4ccaf1d616e5492116a8d84ccad29a264d88a94bd1304086135a5691513e16e398a88fe5a425cb50ad1146c45685aa365a4a30622365489199107d2a4ac9472d24544f93f0fe4c88d9472bc45cbb054a36a682e91b0a9534569474cc20c4787d1125243a9ad2b230c9984b22e2045245d1495442044517651ceb14528e27c0e8ad1762bc9f9331c16742052b132136188148ad0c61f45c89911445d4d123051a86544db46c30cb71492367781f4758870fe4ac26c215349b88113a124c6952c08a49b115e2924ac6ba3642c998a4aa25a52505494646c46cb705122e2ecad08b87f2b53f0ef4cc1deaba4a15a95a6a1ae15e4783f8af19e26c4b85194e51c2484f91e1768b88b9ae2d4348ba4ac0baa79552fa654a293d3821845a9791865b82859d195124350a76c4548b948507)
(br 140
(k 9 22 0x1361b6929ee13e5b8a3125484279331822a6458b888b24a38cbc94d11e658b88aea5697898a6a5151725a51c45cdb1174bc9a93f18628c9d93316e484770db1c6a184bd1511532ca1832a9a25e608d709a4d4a914d26a33c618bb26650c938a316e4846b94747c24aac9712de5f4549573bc0c4548ef46c574928919475348d92f0cb45c515790cb29a498aea862423ac8d98515e2ba0e9b61261f49786da9a48c5194315750427d2d08b3ac8b8a89eeb88659252da2e84c89f0db2dc658ad23613e4cc8f2f225aa18a312525a3ac9991b1963052111451c5351b1ee454999212a4514998579ee3ac908a0a861c665a6a0b74848a8b92c64cca28a31824bc5491b11b25ea68ad26a77a261964bca38539c613a9a8718a71322bc8f8cf1cc1c68b9361961968b8ee0e238c6789715e57427c9911e54c56a661331c68b97605d9c68b8719969285d9722764cc478993bc2ec7195b1de5189785ba6a8988f93322e4d4c312d0ef5742b4a72424946198d46d0f03524a45c32cdb12513a4598905b9250c4458b92642dc5d0cb16e3885593f29a2e4ad0eb28c4fc5352d08a28c7b91521e6085c46513a778a68ae89d862779892668d84184899646cb88711462dc5689915d27422c5d1720e86089888ba86658879460e64c87794d46c558be93a5489582747d26624a5184995a2249f0b71dc1c63b8ab1ee6591b03896e0fa608912a438c38d1b3bc3123985ba8a6d84f8569225a4b94d50b)
(br 76
(k 2 2 0x5243a915)
(br 144
(k 9 32 0x71a2e5488b1862d4a88e227a38d7914249413e4950f22a1828b8479962aebe892a561de9b855cc129e2d44695d2a4890c121e518b494312545c499791767d8348cf1314547da5e1825f4228978ea6740893111a28523092a8e4bc918a1312274308b50fa3ec8b91511a1c88b81c57d32a8a8e3071624898112f22343511307124aa98e32de1c46793d18651caa8d71763ec89127525570814cc1c444996226248eb11329291892a562268f88992526e7784f893a4624c6ba2e13711f26e4f8ef0e289a865144552f504186a38d72464ec9794517914e2d50f1550e49b8a3a4a4ac08887a622a25d8a146c8383e8a724a1b6ab8fb21e28408141d530831ae8d840a1e14e718878e221e8b8b49f64484bc878a9a0e21e778db0e345cb694122627c8911727447cab28ac49311890d73ec7188d87116e25c498af0c21144e91743c6a48d0715b43053310f51c2751313e54a6a0e214122e92b525e4be9492e413e23c659251a4454891352a42ec83aae1d632c830bb33ca88e314126a176839f613341c558cf133494a593b23e38d4715714741c7d9512664c47194123e5ad2b1471374cca88e324a5054311524a97824644a0e38ca885592551cb893b25ece80e2298af33a8389f11e20c778a32e450ca58872d6152c19231de1964d90716e0c63bcc32be4ac50ceb0e32ec9d865a2e1765189594f14e196608c31de4951514328e8f8204a333c494b943d59)
(k 9 35 0x4483b86190b204758932ba62435d2d26a8b8b709a9124589aaa22ea9591309a912b48449496a4a284484522a56471044a6abc855d15149494ef13511b1230f736c659153126cc1966d8d71254545d8f215aa096b45c38c9f13b544be80f265839106234a89ee9aa9209f45d591450774d424e0baa1a2e1c69a93b29a1028d8f28784196947c388205171355741905d4791021d4928af24e2ac1dc9b12e50c454db45c5086593e1c4290f723645840a9a304be94b29e6f4d29233020e44593f2a254c9b9270524d4a2975282a495d0a64bc389de2b213e1fc8d9968583a86090b1254d4790db2b42ec8b2ca4bc7d9415e43bca32e209b5343888b10207732c8326e36c558af0ca25c24c3891b1366b86088b90238c9f09b4540d49104089143c7d94723e3128a82454d31e59cb88ab0e2454afafa0b545cae8db56423660aa613e7791e11e2b240835c8f2d44908aa36236858a725a22c4bcfb28c3bc878a6a9e56429d8910b6740d4191160927d88d9020ee9b81dcd745c28d4323411627c7d1223ec28861102124388958491ae6947d8a72d246a6a5488d87d1163ec36c8f26e27cb74c4838b9))))))
(br 109
(br 148
(br 86
(k 8 33 0x4b4838530be1a4bd8bb24a6042ed1b16627c35829cf722e2648d86b0ea2cc5d877a668a841a4e302458930830e61d4458b60f241d5111220e5189688f24a604d6839b1a24e8a89f2364089388a8a49552da1cd173dc8d8a75142663bd1510219e5180e8b61146311522e5b91f1c109f4cd130f7464146e085b8be30c45a161320d240ae209212b1cd0b1762244994b12e2fe16e30a2e08b29c45c971ae8d82da320f71c685aa213e45c67a6626646d1308328c1722ac8b09f3dc5d8af92e112838a349d3509390723e9aad213646c5146303228c28c491126b4858b72d28085d88991629c45d2f1152869988325648c2252711347c408a31962027188f8d714e8d85088113632c6b89d0be33c5596d24e0e64f85b89b30c49c972564545181d48b29d071070ab22c4b8a10a71a44e8934d521)
(br 76
(k 9 27 0x22a3447b9694549f96315513ad89a25a49fb821843c87bb2231ec092d1d445c8b1494948f825d1520e51455a360236c51907513a1250b11502786222c858192d21fc752321857107f25647c3087911e55496a2607424e3a8972324b45c893146284838a707542c3f8cf28a9a8a496a0fe5488d99f23e3bc938a709396e4b8eb0b728c23c9d1072163f84e8a38d2548538b726c51c9599e0c21422e96a20e1fc1f4a930223c679352262287787791f2dc678509ee2a45a9192e24590612725a3dc8329245d41145097454839350fe4648f91312f09b41ceb08e06451877ad21ee9980fa68ad2224a48510ba938939151e42fe2f86b08e0b4458512a451cb89554b40fa1cc5ca2a2246595e2925a8e327c4d49683b13a1f44787325660424e515352ce24c9792b31e858a4a4628c57893a7e24e998ef0b71564bc518af14e4ac158631de4d51b0b72161151f09b1562bc53a2e2168c8296c78890fa859692924fd7110b504d7)
(br 146
(k 8 21 0x1ae6b91b14e0d723c9711b2bc3f9432822ae91a2a32c28c958d742c20e46d1551c28c35c41a3625c08d431161a25d9470bb564545192dc7191f0408ba12e4189d15616e4c45589d51c458a11232864788d8ef2be50c85919166284d70bfa0ebd8559071a25d9ee1765248d93d29a42c8385da8a4acb48cb08f345170ef2d214685a662c62e25da260f72dc8c91315e28c28d710b7344c6844ad20d29f8790f72a4a288394321625c5788b23e1fc8c91311427e5ba9a22a998519964f8838a311b42d35)
(br 166
(k 8 29 0x3a8d71462364b4c09231ae28c4f517404a0889902478758af1de45c4094519e35c9593f47cb49510cf42c3441f48b8ab0c2146318459023bc2aca79ee0e650868aa21ee3f88b936478478eb30c95a0e1ae27cb511b22615e45d012d254485a664d420e4f8890fe3acb68e326247c4b883aa25a47791b2d64cca08af2329388d88da161ee8b868b1a1f42d883a4e3025a81a9721a246d132322364d545117172b484b89a93e758a2a021d649cc69451ee13e1a8510c2204a93443a8b30822e4148092824fc258510ae27ce48610a91f4c082a4f7034679370a95a40e85d1d626c408ca1522e427c814b4b70af0af8fe2ac7193e52c6b8a2a4646c47835d0b1165eca388f3dc1fc8311363c3dd3f0b71a28b88b87546441d490f72169586b84b1ee5fc3f93d404cb)
(k 9 27 0x604249172a6195a932a5b4bca4220c7b9c108223c2dc249012d245c838651060ca478932da1f4519a25c41a25189f96528a4588a8b61a2b889312e22a484a710732c6b93308112e7b82dd2128a8089095e16e8b9120fa2052d06311242ca104b9121242868394635cb8830a2e112809130409a25146b8cb42d1b0518521f44509714520e3dcd29164b42dd6922e1cc2486108a284858d22663c91903a86b912148210a228441c8108a5e43c85b96a112a0853a2a1ee1125b8a116a28c759a219141c19155302525711691968b86b8810ea34407d1723c2dc46c892ec27c22c4556323653c9a8e315e4484494547c96a4232a54c27c5d92f0fe448790b55546788344c136344894042425b91b1ee16e8988a8f2236b885ba2e16e5d8a1216404690f722a8c83f87789b13a41897142216344a30ef23c34485a5e1465d885a021de42cc310b14e8f87791f4840ca5189d10211b25c51ac626a3447312153c2dd271ee26a514968ba1de3c8cf0d11fc4b4bfa8e1065a8cb0a316e6ba0e0fe2bc3c8bb18628447a2622a22a0eab48731d6504d12422d2c08790ef24ea4893b5a2022056525a51435d351072ec4d4cf09b1422ca9791b20e17667901175171258907d0f20491fc808bb12627c124831d4aa87927a5b441d6911735c41c0913e27a8094103244c8f2a20842091905d2d41e48b07929223c7d0cb1a228b1226a509711722a435)))))
(br 104
(k 8 30 0x4ec54441d491d4a6897a0651420ea8969151236938af27e4cc919632e24c5350755642aa3aa42102968a4a4a0ea22a5c91b13a4c4248a913285893a8221646ca69452764fca78ab27a5c44789d90b4949688589296ea0885a06216ac823d491153bd230f721611a5b8ef4c431283a424184b8a28b92dc5489944c8f2162d45195d2aa4fc8f9451230c41494d26a6c43dd0718156449c191134cc7592f08a87f28a2e48906a2be92aa22929684485d0e41fc4c8f21ee54844c894841e53127c0a34550b2061247b85ca7644c455070b946cbc82e44ba0e2dd35090a0ea4838a5a4c41c4792ec0af0f26592152432d311761fc3892f0969768382ed212dc2aca1a82171264ce9750fe4bca292d24a5045ba562a5170f72a64bc32d4911f28c4f4c49523528d88d9695345d54514941c1c85490b4b4bc88d9232163c9211171ee42c83839292514a094d56501)
(br 128
(k 9 25 0xaf13b1815c490a3644c8f98515a5740fa564819450921c48fa5e6148a9ee22c23e4799e11552490a0eac91b33a1c456991312604ab9650758623dd71186292988b89552868a90725a20ec28aa9492ba908aca6620632c3f84525a564388f715a1a5410a498629c838cf1252309192f2661030c541464c08afa624f4574710fe07ba926049e91ea1840c315c4564574a493d625210cb24253438ad21b14853712141c2b2909492860baa2a2a2be4844858946d171212260b8b3a4f4328cb484d8a2e3dc8d9070578908e2acb1215a18834aca5d40c54d12d5040e24e8490742e2c4a5e5b833c5baba29c9988914645c4e97d0b756440ccb0895c433ce311746c9790742c06a25e0d435ca307ba5a658ca25ea288b96e0b416ec691a0fa4488b8d74f54d03e8f2108114534cb11220c258a325a2dc651c43484d0712745c414d3325ebe86587d2fa524bc9451464bd6503887f2fa12c651362cc8584d13a20c448a31243dc4b93723e12160c275172dc8583e91a624558a322c2f235c4191916ea688c8f723e54c2ac9f11a514349212163e8194d72ae234a293d2423dcbc9695c446c96b1212416e7b91b28a5a490a2ea788da0e1065d4448911164dcce8210fa42c3c90729ca9)
(br 140
(k 9 28 0x659250ea654568b72a27b9372a646c9d855a9a53cf72824940c5232a64eca1897a364c45b43dd25286534c692d25ea48a5aba5a4a88e35c43221fc999373dc989a131a4b4bc9532365a4a88a911452589049517322a498506228cba96927646ca89722762a57d0ef28290855a6a09a95a7b96b24a504bc969292544ba9211525f49d91b5141725ac9b97d15e5bc9d85ba6a535470e622e7185daa226a998575274bc5c49da2a2a27585b92f15e8da261760a92426252f1562e49294523e8a9371c632d590771252e2534d71c61ae494f70fe26e5183986524238cc29751521fc47a3e2768d84fd7124651c5c88da6e5389a86b94650caf143564195271472664d4618a912622c3f8af1453dc538e345c1ae478ab1212bc518ac94e49c4f893a4646c8a95132d03016e7b92d1d6a697f32a1d4152a6ba25c4be8e616e2e4a28912665fd3507b8a2aba4dd4d2fe6b4c693322a544ba808ae2568398d70b947c77a3617d172544732ba2a43fa5e1411d6ae8192661fc388612d2114978790b76145155916a0242d4a90ba168678ef38c2dc9a91b12ea187b85b1064549f89ba365a48187f14629c4f99614d0c428c5b87f2a6514be9312a43a85b8cb11446c388b926651492b4222e3c8b8b120715748a92516ea085d1950b)
(k 9 30 0x125286b494b15e22e9b892ab24cc1c51f1d649c2c645d5713b50c559273ec2b42b46940c148719460e345ccb12d24a838819072565548a892103625491a92b2548898a946c46ca29035e451c7785da0e5544f97222635d5308aab2be88181fc7793e1d44ac711075544acfb15e4fd5919635c5648f8e328a2a4a48cb24a8b83a95a1748da5e117564a194520e5249e88190727a5f4a48e36246251315a91849925056951494ae96d27a5bca28a99372de5b97d224224cb1250e415a44892143495c51c51f64acb92465540ba33cad52424a1ae57c7d93d2ba5558b28a8b8b92a2d488b8ef13eac83ed3b28c50d6b0b92925652f2f21ae0ad2864794545c9789794613e65897a4681a820e215341d6919627c32c54af22843a820c6909246cad0ef1967186b8720892b5d118b26e2a43a838cad2249791b3628b8545075644944e8fb2065188da8a11641c9287317614c9787f0e22cc5789323608e518ab2aa28441c8d2e42b41cd691741f620c9d0ea27c5d85d09f2b42ed5928a2246795104495a124389c619641d1b08fa3622c9695113e5c4ac89d2c651b129a8ac8ad1de5f42994d0fe4bc8a923049ca2a5e11e559410cb4d5171ae1fc758a30a70cb534ac94115660c9d88da6a1964f85399e28e23d2f08f5ec46ca340c779510cf0ad31240d1724a504558290fe3bcac9531468aa9211e5751f0c499685815a5350b2e65f47592d2be5249d856856a6a8d96511e3c9591465057904791b574712425c45b88f8fb242124a69230d72f68188aa4e2365b88fab238c40d4715e3bc4bc15692a2a46cf709f0a70e22ccb70fa2750b16526642c5994d12640c48a2e1ae0a28595913e24451d8310b3dc2ad37092a16bd95f0a7216938958921f69d8454999ae124ac92529a8b99614e3dc8f8b72364ac1c5171229a95298899)))))
(br 133
(br 148
(k 9 27 0x2dc51a561e42487d20cea93723e57c2b4cf24e4b430d1715624e718eb1ae13e13e4c94d1461028d92d24e2e21d46b8bb2964549391b29a8b8958a32a249c6794d18c3bc95abe0b72653f0ef1243c86222e2566b8eb1569983dc8132c07ba5a24cad16e20c4b89f0fa22c2863c9312362744688b12e194371d6256518291252e4810825985184fa2e3bca692727e46ca88792661241461fc5c90249cea8992b45c42ccf732c4515704920caf8eb0aa49cb189d1152b420477a361669684112d4cc2048b22e1d63dc77818a4a184991712566588a8f25a5ad14d22e47c3594b24e1ee9f86596625c4592513f46c3dc4c9de1ae7588b95624e71846c9688b535010ef28ca90cb1ee29c318ab18648c4187ba5616e2e8cf2a23bc30c9594612c5d89f8619de27cad14d1d680a0e2ae29a1de5689d15638c8314d15a658c3015a9a5c4aaa2e12d62c4912d0f724e4593212d25658d4d12d32c6b84197625d8105658155c53c1067b9161968ba8a56c61a861764fcc08a925625c778990cf1de32cf74cc49c65ad210632ca3077951169534b71ae7584f84cccb5fcb591f1d624e5b93f09933c568a717f22c5fd2b0d71844fd1713f30c28cbb0bb3bd0708b15232c25d171864cc558eb2c635c4c86ba5a8d8535812365e460cb1a962a44f95b2d292a6a12f20e20c5589388127c1248726e45c5d93d16931aa688aa4a0a327d2d32c619010cb46c8f8519de25a32c20c5d1321ee9191723e1167783e9764bc838a30f724647c9787325a32d1b0994943bd691274dc1de41a964046196e1462a29a97122e3dc264c33acd1)
(br 131
(k 6 29 0xfa65aa23ec7b8eb0ea184458a106a274544792a62acd102e4872a62748d9255447b89719e35c7108a1722049195324a184a59851de26c4b89d1d65b83eafa2b48b8490d2264a293d22a3043aca9)
(br 128
(k 7 22 0x23ea6a2e8d90f45cb72662d4534530ba614d70b32ec4f4490d74bc4bd5915616e46ca32562e261854853a2e28ce308b96ea085b9a21755c4a688b93310e40c7314e624d686b898a2e8d8491195042366bafa13a40c9f94f28e48d8505c4a743ca088738c2dcd10d72ac9399626e0e65b99e0cf1966249390f26629c30c9993712238cc4a9aae9310cf114ad)
(br 140
(br 154
(k 8 23 0x11b62c4dccb19e68454d331532ec22cc308b9ae09a658a920622c5d8c310f17667a8a15a45c5149f20622c5192f23e4dc8d91317675827d0307d2cc35ca924a186659060cf27c40c9690f264a085326220c9f32c458a08c12cc40cc30cb4cc13e4cad213e2dceb14713e1dcef0ef1522cd1b07d15d5c4bea5e0833522a4a5aba32c8d9031664ccd098528221ea9a4a132266658cf22e1845ad2f1374941dcbb0bb46c27c598930fe5b9ae4e832cf715a1968188b1763ac388658eb304b487ba4a28c28d1b2ac2cc7784c94e1dc558cf02ea4a4f854a5e18296860a8a13e659c632238c6792f286504928311911e4b9)
(k 9 21 0x43c568518a695a818818d73044ad3f0d74bc8d8259961ee3acb713725e1169289d2362b4ef0971168b840c9d1c6544544cb236a384887705b9164949d1c6544274ef0ca32c4b4a309f22a55871a3622e32c7b8d7246154264ef15733c264a30730e5035c40ca4881a8ea12234848996174b314d04b32c568f22e4182758399961067185199e196304d71722562ccb71762dc659ee1566b8790e20cb35d030535031663999e4bc33ce305989f1cc9fa1e1160735acac95f16e4fa6eae91b27e40c7325e0627b8350678e6a98819ae46c9887d032072a88679c607259ae212661432c67ad213e608b302ea8a6b47910321e7183a9160ea1f4558820ad0b438ae216b515331728b81f58b2be4cc1c8610d21e40b4b491524a1f46b9322b45b9de0cb63c4386931222e136778e256c1e4833820e2a09711944525cad264718a713e15d0b4790932465584c9de2820884c97117438cb302a0c28d8929957440e336a46d710f24c86236a4885a4b78772640a455818932ae82e9221067181062e98d2d24c93e1ee8d8b89662ba3c8ef53432c49853a4628c28cab07112c1e51b02a2dc2e8ca2820c2b893a2e41d0ab1ee1334ac3050312e0ca499ae0967184bcc129c8d825c4b2cc3049d0d707132d7d07f0a73ac4e97d12e22c274f70cb20c4dc4ea261968d96e0a738c1945996e244ef12b1d640c9892d16624c318cb28ca9))
(k 8 28 0x27c519251762d29b8cf224bc84b9562b44dc27cab2641c44c8659a24e9315042051714e32c5d93f3044d57908a1dc45937256274818b3156112249c90996a46a559286a284d54138c8d86b846d4d1d6246a99171161cc6b84093e4b420cf70d72749b877ad226e7d815ab25b8499c614635c6306b9663ec7b9372362443b9ad11a29d5f1560d721eb895f2f25a43dd5929a13c5a8af88d5141f49126e1ae4d8a314e0fa7187b95607d4942893e6582f87b84b13a6586b8911de3dc9f2d2166758a7146999520ef3449a91b11b2dc5689b8eb0732ec568a754c6b86b9355146789a9c6a887b85648308a6844d8a913e10f20c3a9963ac2cce309730c13e20c24a6a4eca7083344196a6979236275330ad1823ecd709a84f9c6c58d71864bcd091b45c574659592563448d8a713a5a55f09f19622c488c312e2b432d595d467a622647909292d1d646cf717643cb9)))))
(br 103
(br 151
(k 8 23 0x14940c4052320e30c4b8719de478b90f74a444d5d15d58c27c811f64ac6b90f10104e91eac8af17243c8c92927e9088787110f4645994d23e25683896a261668085588925613e9da0651862475232156808d713e2bc4b90f256a38519490ef465350b597d4c42048ba521c44a52112151c262d094128e47c969133125f55d11322a77844890a52b88908a4a023bd23089145525351331de43d190ab2062268c9720c34845c9f6568878a30b31cc2cd130964ec7d96e10f24e4f8b718d5247b92d2464d4619071f640c99)
(k 9 28 0x15a49440d35464d4965103534c088cb121eeac84f09247c87887a0222629cb71c61c44585b9023ec514be880ada0e4308910814ac5649f2ea4f49296529a838968f2206176569723624648a94108b5343c8b91c677813c30c559592765fca341c2b4bb16e1464594d2e20bb41d350b513e504539ae4049f8899ee2ec5595a1e44b8af0a25c4a78f728244cac91f20229c5a9350fa22d2b1432263dcb30ef4640f720e20e95a9254cb29412762465b971454a18408204a19de2ac3e8732762d45d9ee898b8a321669a88b2d247d2512138d2904f09b0ea3bcf70f25749693f186256458e3159116818b71f643c3b9321de49449d0316e3ec8aa6218d4a49a9210ee4641354a44cd1902b48450d412b44585683dd254643c9811163ec5ca8e125286568e31f640c8788b24291877b1ec584e87b9151022e49695a4c4b2b421f6ac90112904b92950c7795a5b4514275032668c87bade4dc4a4b912738c4a4448c314e25c71a6a0892b6a1871a9a878458bb564206568f7232a087b893a064fd011f61ae13a568fb21e90a9204d8ab2aeb29711f65691910353417501119224acaea0f72322245c89727e4b4879132424ec6b8fb0acb7055b16204459331c42264487530a404488b9062464388822424a4571132bc4647187195615a4cc7712d30c38c8b2b235c878b71f645499055a522525d8fb24a24a6255910140ca684f9294d4594a6a961165b9750792bc4b49941d17))
(br 168
(k 0 0 0x0)
(br 72
(k 0 0 0x0)
(br 139
(k 9 31 0xa1a1e21e1aca593b12e598890f712332d011161ae7d89b2261ae062449760a2976a08b326a4c4d10d74dc24c1ae54a0225c3a8ad06e304248691362cc5da3616613535ccb11323612e5788b2eca2a4212332c23cfb2a644ca696541c5c47b91b0921129a94d12b5648a9313bc1767789ea264b42464585b296658898e612135ca911b2264987f166152938c08310893442487f1521525a84d89f2360b6a39252562a45a90215f1845395a7ba520d732c32cd11521fc3b8ef21e3ec9907d9ee46c599212e41360c20fe3a96626a5d838996226778b51012a42de65a1e7b9692422026b889a768c811e5487111a554f70ea2042a5351122646b8fb0a2a328788c89926a968b5a8e4dc184b913d5a435d1b2422622ccaca2a41c67422c9909923c9084f89911e8393109a9321a8634993bc498b30991022483aa9a069264a90a9abe6ba5208908f3049093e41c9b976758ba8a19de83a6e1a49e94911a28ec489ba6a50c7508f4944dccb09aa6e454ad0692ac234a4a8a3122e287a369083aaca5342427d93f302574389352265a45694525a15a998689d6534928cb206a08a0a5624a34439957286594309750ba2d4578c12565048387223628ea18ef26a40d3112f25a46c23cad20e304388891e443c4d44bd4129a564c695d1164b4228ea4c8535030eb43d190234972049a8ef23232c3b91313222ca09c60ea08110f225592d218c5a4ad07116e458b30ad2848da4253429a879752868c88ca56206988189a21e8758a727e47c22caf0fe25c41c8f0eb5c42b4b307f44c929631c69483b83ec774949688b1d640c3189a8ef0e283883a862428d89324620611e839a208f224458732364c4b707596e46c49a5212622c3bc772065697607220e2e8ac9361fc49865a1e4a4458b328638c4b8b7404c3)
(k 7 24 0x564ef0fe46c4ac9aa1e448e31213ec538af1161de8984513d41c29c4f166116242838b34045654d26212f3bc8091322a46c569071e44d4ab0a697d3bc8d87794e4dc658a688741c718689f61668088089b9a25783bc7f26a348349815c441cab524494539012364fc579070b732c8f8eb4a43bcb888a9d63ec8d8e307540c3095d15a0e66093223e4048a92f2362dd19)))))))))
(br 148
(br 128
(br 90
(k 0 0 0x0)
(br 58
(k 8 24 0x1a2798a30d12dc6d8484b72b236c518c31642285d0532b4242569792b23685b8b314e688590924fc518f715e468db4e4164ab04f8db1b565161112be8c48ab1ee274b090714631c6da7a0612750b0ad18e1212b4938f72aad695921632cbe8b727a1f4458310b23485ba9a0ad484b294d0b22dd810f34b40c7604ad16d18e36c3e9791ae555213922fc5996115627430a9218e18e4b5491ae214858591e442c6993f06235c758f70b2184b089d15636d71)
(k 9 38 0x3cc0ba154bb22c5984907f1528b8bf027d1725a548d30fe33c36c6786e4e44195a1172b49d0549263086d8ab17e21d6113310718e55847a2e49c8c8930ba33c5d8fa11727c3e88c9b60c4459120daa080613dc448c72b47583312e22c2e84397633c3f8b336c558a129c26646cad0921172845d42c18c969390da22c8d82924795a124258ab1261fc4389717e33c958f313a15a4f9a632c859192c2618a381f5392ae5a5652fa31c36d210a74f41893dc8592b25e6948d94727e184555691251713922ea283088b15a9686d84b8fa4e53711233c2e9411865b8b48268b30a72b4798cb0db45c458bf2a42e8f211b20e34c498e318e13e3ad0b2a44b4ab1ee1e699879142504618cf53442823e908890c21428b9330aa945272ce94f2662e8851a6504f30b8b3a858558558b7485610799394fc4286d1212ac3cd33256504eb0a29652a54910b06989f5ac4b87f0328b24e4b296e0b29b97d24623e4989d2c216e2a4610bf26c1969c912799a206896e799672e25246582c97e38c978b321645c2498627e2bc1a242d1b2dc41cc32ce0c34cd1711b52422d371362854d05482ed5310a5549789b23625cd108545c16eaa85093755ca994b12e908aa9661429e9e61552dc5493f112858356689e661c538bf1ae38c3489b11246c6989d14242d4502ea2ebe8514f315238cb68a71422fd47085525270499523c8246564a397d28a45913362184b0a4230c8b8b70f2524cf14d1a21b4a4879156284839393dc8d016eb290729e1fcaa92f28e4dc43895b6626c1ccbf16652d393446b9c93cc3cd172e20fec0869092468af1211842250b05d33c638169b60d24e961089214228428da1e451)))
(br 104
(br 133
(k 9 30 0x6d87787797f27cb191b0530cdb109b2ac4ed9f07317234c2b8518a11562489d1267992f0fe16e3697108d8ab18308a5949f9e63e86d12629ca90a316e22a3f8d31ee1445c84b14e24c2e88511222c1905ca2a958518739e61a65585593e36c22a2c97217e20c5c8890be104a59270731f4558938fe1164d96e172368b1a56b487789f12d22c9f93314e49c7b82dc6d0fc0fc5d1529b9169baa22e4429172be146698a72462745f8eb1261e64c85fa6631c07d2dc5f8c749c999ce1e64ccc3079a7e979710a88d313a939671ce3acb88c36343cc39c75a6a32c5fd6722e4bcb895626a9283cd272ae634b38c322e26c9b91f2864bc638e752c4fcef0b71123bc4988f86997e798778cb2ec20ca71d62a463a3616e2ec166b39431a62ec7593717e4cc9f0bf55452cef15146c2dc6118d41c9785499631cf701f498aa250c979071962a44c99f26631c779ee9591a15505c8992dc559e617c258d605d2fc590969e6438c69d61e65849314d0c2448249ee156265150395c43f8ab84ca2a958c713e07391a3dc5fb1a6f4d2873a6a24ab285d22a4b417442afa1ee3ac7994b27e2ac8a92d2fab896d17d55420c534391252247b8bf2d417ea08ef16e39c7b83909f5348d94b0f31ceaa85191236c6191525ace81747b93e3cd890ef1ce4ac21cab1665084f8698934ac2fc9388713e2acf32e42e45f4b288d1b65541e8b32744287d14220c7bac2a890215b2641321fd551434ac4910e22c2dc850c231c498659665c42745b9e601490a3091a17e164248db0fe0e4bb04ca2a4f89588d534634214e71b641cad92f2e42cc4089b13e21c4595724e1b43f8f73121f42081ee5b9723cc1889f0871642fd272148a8eb072a88a8912132132658852865f4ac843853a6a7589309345449c759b608ba4e4c87d0e61845d93118615449c5f9a65b8214b714e44ad20b70b71fc55a2a4ac7b9711e62147588b17475)
(br 131
(k 9 32 0xcb11713e2dc698919150b74bca38531d42748da5611a11e27d17064c311711b234ab15211a4b5391631742683a8612045a87f1063dca885183583f9512423a93e18424e2ac9f2745a82049f15625c4e8ae1325384b8538ab264450b513e23695951242aa81d45388725acf93e5344297218c979510ca1348d8d30721ac658451562d451a720b7264309530ea28822cb72421cc758a31454ac1e85393e6187b8a32842dc5a8ba0ef24e4e97616e549b609717e2aceb0923bc3084fa4e13a519210ba0d32fc558c30ba534750db4e4156758ef2865544297d27236c449271a658c4593f1fc23c1722993e32c2484793a49436c850ef28c22c518551de2c228861174172559a65d89a85d1064ac4e8872b251c918971b62045594215613a264bf1b65482b84f85f10623cb18d309f4fc778bf22e4684489954c234b91272c6548a2a56132408b09865b81844297e4e46d94d08a1442e84c9562ec30cb74b41125b96a79830c5197d12e4d49d139224264db11b2ac0bf2649a92b2743a8ab32c2b61fc549125b8a39510995649aa661462acb19550ea2dc4c9890924085593f13a106548a12a28a8246cf9325782dc3f8af292645150c2484a885591a2e832244932968958c311e4fc418af0cf91a20c6b2460ea8f8a11464b4a708110a5f49092d22a0d43e84908a1745489a2d4e7)
(br 93
(k 6 19 0x4f84d96e16e778c72be45c7b9491064cc0c25ba3634c778f713a14c638eb27e32c8d26616e8d8b91a613a6d88f0ba3a8779422d432d15)
(br 137
(k 9 27 0xfe2742b9024e43dc3a93e16e26cb7102738bf23e2cc3f83924a25c2c86d93e2d44e8ab2e44aca10448ea2883a98645c54846cb70d896e8a873a3e1165f895a6616e7784ea5a22a46cc309ca4e9183aa2e13e17e5c9d618620cd30cb17e34c4e87393e7b8a105c9b654c1b63a8594e45348509f34c4e53d15347c4e49313346c9685c9273dc4b51712d2364ccc32bc0731f4591062dc369524c84554707536c9a9230c224c8b88323631c48cf724a2e4598a116a1232645c8db16a4288a03696e6d94b0e62ac49c264e70b758d1517e154458931b146c75873a5a2d28b85b9ee484a886118e2cc2145b96a2e89189f1022d45486105d20c4e92b25e24ca30639ee1560ea65957093274b192b1434dc2acb906593e448499062a232c810a919f2dc5593731c20c3dc9926c5088d9351363ac9189311f2fca30592562363a986738d323413627c890fa39c548a309f4842652d25e16e618a10a32d42dccb0e72ac5985989b24625cbf09b97e51c2a91b0bf4bc458a10d649c2fd1f1b62ac5a9d60ef2fc5a8cb046a365b96528e52c930429d61b4a689907793a9392d45c1574b43993216e468cb17e2845d1270b715624c4491a36c508409632645a8c31fcf3)
(k 9 33 0x958e7634991261844792d07a12e09d20c20cc32644986d8b734c46d890990e4228b30544ef4aca30ef4bc2648f0452ca9c81f4995842861de5b839a4620c5c93221c264932bc4995529e1ac9589723621c5f9ee2042aa4dce706d36c998550b634c4089726c30951049274184a72d231c598ea1ce1d49c8c72ca5046187f29e34c979372465586d88d986274408871522d4598c708124c53cab2c27585783e96e164448b916a2a4408611442642642dc830c258459943186248739522fe9593924628cb49511a60ea7592516a6586a52f1962cc558932862dcca832d690891562dcb48b31245c8ea0f430a2e8a8308124e7634a392d2144ad1f004a9c89d15632c1cc9c8ab39c61865a2e1b6979321949284bd252051529a2148f93e028caf2b624c3f8ab17e15c1d44184917e1fc658ab39c1ce6d93917e20d690368929386c4db09649c4985f8fe7b9320a346cd30a73ac638b34543095110a47c3dcb51744ac5b91a11e908f3)))))
(br 97
(k 7 27 0x9a88395508399e01499e31d35117114ad25638c811261e61c81b4a313e22d391231841247981a0bb41c3508f2722b4a31663ac5d86106a1f4448af13e0e49c9e639cce91745441c56a360cf31c4f8e710e3ac0d6569a624c4b87d11a46c458a70bb1171392eda912e1cc8d8899e615cca89f1022ac4591e3484085d84f95e8395906d29c6d82050733c4490a5087513542ca48494b694d105411411443c931)
(br 92
(br 133
(k 9 34 0x9924e5b48a8db1844485907256413763451541146568e71433cc5985925605b8854aca58472fe256a593724a6d94516539c59cab17e568b322e7b87b93326e25c738ab22e8384185696e2868a96112e28615a7b94527a534991662153f12b15441cd308b28c454f30ef1e625c558b32c645d1b1c127e75b0227a514a0a3e09328aa0aaa408690f70aa102368830ea2ec8d0f72363ac9388322a28c1c89312b36c4f84f86999e2ac1a8a70c248c4189311a4c8c0b4235ac8955176514349420779e626656850a2e45436d250b36444f9023c86793f2fe126638b314215a4f85696a2ac58c9922e968b0ad23022085347996311a31c8b8b30fe22e75b021deaa9273421e6b48298a32846049f09f2ec2dc4c8810642b4790ad51495a6a1324d4a292d0721b618d2648d87b96329646c6da4a35a454929e6146515d517d67449427c9958426b0219e3c85b89699e4284c9254d48104fc7bb023ac798a324e1345389d1121e48db824b41a85b92d24e7242a92b53442afe132aa8410429322c8428d22ec3104fc9b0299b69a95a236798b50f32cc15a5393316a418a124a14eb18499761e6468568f333c55816a22cad1c628c9694f12e3ac7989fa66554704ef16640892b1212524e408790eaa68a701a15a1a8a127c125282e09330f7214a18e313339c8108128c79a56a882dc2dc6b0f707b96a4cc8d85f1ac779071464bc3f9b61465094f0b745c810f324a598798db2aa4ac93a3e04d2049a95616423e569ce0341b61b4b706b2b42dd4d20e2ac8f85925639c690590d4a9)
(br 131
(k 8 28 0x12b2a249c4cd21121584205350ae31c9c8bb07512127ca4822aca624d6853a5e2a45a92511f24e46c758b70fe28c449152c21d4a38a925a12522c0c49916a1fc9f0a915a4ac5aa5e15a909026d89091b1d636d1705a99e1fc4282b88125a0e42092f0e65a4419324d4758a9242184518a713a2eca106d11f07f2d48b8bb14214c4b88b48492836c2689d23c485390bb27c3a8b558423c549352fe204a39432567594d0ab12136c4094d12e428b09352924c85b8a23482425791722a23c998699de678750bb24e4f86798e3dc5491b1d64691516a27c4b8a31122fc812b62341424d93f4cc928ab0cf22c9c8409d61049a8bb15127410227d43144266a1a5616a6c4b294d26a494c69692723adad0a12a28f850a2e15a548a992f16e4d44f848c4f99e2288d04fa662045488b584584a10ef4e5213cc45c3ccef286176999512924d44d49f0a72a429ca325a14429cb70a9534568b50892362bc4e8a7264e7)
(br 137
(k 9 25 0xa09350e3266266778c0a564d4810b72821e49992725e4f4aa9452d24d5171432843dc7786129e51ca18b72822cd5112b1262cc428b54e455c2865691711a67a4246c0ea30a2a26459d331162aa9685ba364948b9450ef236959025a49c84105db5a508408ad1642dcd792b13e9a849c815440c2409452d24ac2c89992d604189391422ec419512142643a91b14151c5d85713e2829c88ba4a07523c4f8d222813e568630815054306a1148b85b90a2844985ba36909b624a1261a4ad08147c7792b09f45c9788d0b20d49c8a12a42a4638ef1262dc9994122e2b430875095945494a59d526649c6d8e0a5e18e8d8ef0ad4b44cca920449c5ba6a11e2349a8b7484e708313e4e45694d16a4945493528c568931d64ad411414f4cd9891211d67392f0af1164f84288a16b104509514e455854aca282a68498695141b4510bf0d28d8a79174d44e447d1b4942fc77a2a17667855822d211d61b4b71ce0b25f8a119e242479152341162bc8db5a45ca288da6a2827589d264f3)
(k 9 35 0xa4827d25282284ce8bb35ac085243c8c20c224c504b72b45589f06d8ea5943c91b0518c21fc4b89f204779e636c4d92b1d62cc930812ac484a74cc2043c8ab16e5057d17d0344cc4f8a710e1fc558790d43cd4f079902188282778c231c958ab1ee46c4fb5a0f224236cad1465a8a10a89b621c544cf164224104a716a9c8478f7256274448871562dc2085913e6b4b4872127204518a733a164d6841142228109516241cc510409e638c2c9372563ac7b8c731246c5b91a06d9ee3ac8d9022dc204f30531e6448a70c21023c89d0db28c504690cf28525036c752da909911661e4188450a2624c08a10ad2051701d4db18420ccf2561fc2046301a094348353920ef3cc959890d2d883cc8b8ea5b8971411045586d8a227c4e88d2d24e4188a12651501de228c22b5154642144c8ad39c0f31062ec3a8a770421c47ac27988929e2ec539de2cc4689f25645ce48bcb5a624558678524a089f3bc599e63ac3cd171562dc2649291b6b58104c88915ee087f18d15a678a722e132d68320d627c53b222921a8568f25a43cd390611042724945d8a39e6584cf22e31ca101b62b4f71e646dc11661652506a4e5510b51de2aca78e310e25c759411462045387995a45d21454428e71b416ec0a3e0518ad0c724c7b86d96a2745b87f58436c494f716e1fc228d24ac4cd390b753c584a714245d1523e39cc094d23254935))))
(br 140
(k 7 36 0x1b525604bc97d29a5b4498652fe15e35c992a4db14632c4d84191e15243856a8e132bb86d8fa26a4e8bf0932d444c4510b33c26485b5a1ae598c70db524a08c22ec4f8ab584428591120c4454b18a59ee2744584f90b4fc9581324185495a27467a2a1142e87517627c55819062b084bcdb2162ec5f8c71663acab9415b4ac93506d95296827515224b4ae212f454858cf10a2745d8f2514494a28eb45c98951)
(br 58
(k 0 0 0x0)
(br 160
(k 0 0 0x0)
(br 84
(br 64
(br 133
(k 9 28 0x9f11b18e116ab8eb31a45c32c9f26e554b71a622e5852711715a27c4d88905a41c22a2a06d2b4939150fa4c87598d1de5189f9151329588b8c09329988a89923e38c5194319616e8d8c71d64cc2b4d724c2644d4ad22e194998454b43dca993e47ca699125e2c29f91355c27d332aa09f08d2d0cb132278390f7194264eb0b334c4dcb095920e1151507195a5188aa562c64ac2b4f71963ac45571226564aa9a504fb021f4d291f494890978cb63496a4e12546c7594d20e27c6586ba664b4aa9275142cc4589b12e24c5192b0ad27d3136c4cc8d8a329647cac9352aa35ca29071121eeab86b9d649c9684f11726622515181084329ce0c1a4e6d92d24a5fc958d30db28c4e91511a2aca10db0b51324d48b8e327c2791f25e25c15ab091531c25cb30ca24e518d31d60db2b51b05a88628c29899116958508ad4b44689317e2584c93509a2842fd3313f2d44585ba2e22426a9696131a604ad17911b2b43911a19655c779171812d54d13f23e35cd30ab16e1f44f88b4c4264a684cac2278651154ac52c77917494f3)
(k 9 26 0x8931a1d629e2d43492f14d45c5352508a6da0e0c71d64492125a45c27ccb089285132621256047b8b52424cc4798d58445c4f8fe15324e21cad13e7182d4ad24c2b40b55949f06d24c31d330ad49c3289713615a24aa99061063e8418898c72aab298913e0b48f0ad0ad5951704911ebe83f92541cdb0831151508f0ad27c7591b0fe25c598cb25a514509812425348f88b12c08941c7191b2d450d3324a22ca30cb16e1693e24c418a312e8a94928a22c2292b3226046b87f23e28a4b44ea0e45cdb0ae2fc990838830cb27c32d1329a1947183fa2e6d8a12ac1f42490723416a47c3eb5a2e2266b0981654a28b091a0ef17e2ac8b89f96e2b45191b1120a64ea2a4ccac98126e47d251312c24cd7d16122e4953504fa662dc9305195a2ac4991722c2fc8d97d12e24c3e93726a49c6b8c8a2e47c2b9320990ab4cc4591727413e4e95a15a4489a94549450a0e2c241c46d812663ad4d3cc2b427c7987b8b89125689994289856a923022641fcad41c2b52b0ca09d27e674469330c2685076942b58d24e0db11b24c4185b1462caa79a12b42288d26641c24a2a046cb510c7995a1944693508a1f44598124647d3107d484e7))
(k 9 33 0xad2561649c89c95635c29d0b13e18e07d11e0443f9b646c2888992665432c490c220e39c870a723445a4210e858568d7264a684ca4a3488394627241c568ef09a1944cc9b0d6484611ae09d26489865136b587d12e20e5588a93eb08b304ca2a5a88a8b5242234931211612348b06b8bf26473a3608aa9e4dc458ab13e25c6b8b5585711071954552503fa2627430a3e126858893cc2669c84c9070bf16641c43a1631c9c89f156b09716041882366d98e11a6b8610ad34c2b4b308d41c2d48b24a1f45389b08f11641c5996b1a6578479561ce5194220e10642c568ef1162ca9288a90b3ac5a825e6d8d23e8650ef27e46ac239c4d5390ad4ac2fa8a93e0458358ad42c6107a1b45984d0ca1f49287792148c9cac24ac1fcb53cc45442d2f28e27c799392562d49304c8f342d8104549696316a4856110b41ca292f1841854709d24242c28e30ae24b4a68a328a6b8932724ac73a361e62d456a3e0fe1164844b90b25e1fc9d25627c1fd1f12627273a2616a2c8739120c4b7085836d152644783090e2aa83841a8e216c08570db0f4184d706121622ac21649593931a27c558e73dc26e24aac96109249d0b2d63dc308a72aa2362169292f12624a4fca70a74dc4951f1ee51c9596e1565ac538cb2664ac9ba46142478959ce625310226909152b44688b1a47b90b11539c3e8908c22acac94911211a2847b893342184484ad13e478508f70a11fd710ad6c446c569962421a8a6b020d29285583f8f714d42c369232dc4988da5629c534e711e2849ba6226517))
(k 8 21 0x5a9e62bc2483f8b52b4468e305d93e156468439b62d427a2e18427c9309f5dc3cd1b09d04da2e5d89318e46ce70b516b3cd391174bc0d2235550fe21c6b92f18e2aca29352c214ca78b51f40f31028393e31c478b50f34b45592f2da38c49855a362cd3307991a2b4638b51b6518838f30e30f320e4096a1841028391a15741d1709ea0e95895a5e6786748d29cf32b4b508a4e45d893146234558af0af1f4758e70ad71427e79b3a31c778468c208d24639c578ef16a9988123c28ca716345d15)))))))))
(br 154
(br 58
(br 104
(k 9 36 0x21e39ca095112344c3f84f887887a3e48c24976159304bf0ba46c389471f639c27cac90f0822cc3f96e20c44cab0ab15927d3909c96e4c9493cc46c89a5e156658618cb16e5849b8c71722cc9889f29c236799134cc23e0fe9ca262ecdb06591a1824845b97243c9b8c72361a6998c30a99e64a88fa464bc1723053929c254af09c91b6249089726e2bc999ce0a8ad257c1a9432aa0a4c492b3664dc4a94b21e266918c711a5855915e39c3c8389b629c658510924e8918f352413a9990207f4e44e85b9b64ca0e0e72422343b93f1123ec618b31768985f9e63bc4f88718e32c9185c96e34c5392622643cb08bb166564838c13dc186ac89918e5c4d498116f624d894b12151c4853314e1e44cd4909946c2ecc0a1e2d22e287b4a1ce7b87b91b302988a4a9a8b8758408204598a7236bc85bc4f8559ce93961236c4877a9a5c821091174618db13332c95aa224e5b84936217630c6991b1961c424937224638938a7156274b091b574305412a64cc4196d2f22ccb395b49c3988fa2630caa92b22e3ec2485cac236c624e729a226a18a718e32c838590f2b485bae22f246d310559513ac6d8a7262584658c716e4aca5ab2112264f715943d0b)
(br 96
(br 121
(k 8 29 0x4bca984922475a3e5e4be87f1765bc998e312645d412622064dc5915616e4e96111711242c399611c6216ac8d220622c9988712e2bc7915948c21644d2d2b225c42d692fa2d29b85b9d613aa389b9562bc42d3313348c7191726412745c2297910628c9ca82264459612a221c49cb71032bc958e311739c40cef10348c2bcb30b734cd2972147264998571a61248189115a25c5b89f22e1a65c89d26e878898439de4ac8191746c17225cb78e723625a1cc9b986186719125741a49d08a1729981c6c193d13ab49b104ead2d79912ae43c98a2e18625c878fa0e31462bc4e93125e24c34a1e58454d5b11f2e4559335640fa30d132869ca4213338c3e93d3626948b831a824b4a8a921ae13a54c3494326e2bcb08558feac8ad1121165c93929e1561a41f47f1125f43c8909729994921626507)
(k 9 30 0x8c94e2bc718b709ba062faab96b2865bc71a2e35cbc92705d8b70eb264a585b9065c42ad794b44b82ecab40c2245b8ae2323bc81a7e0eb25e5b9a62862d255cb729e4fc35d2358452c2ad031b41e48b9194c45042ad174cc38c7586993e4ac658d70b2224d28a70f25352742c1324c50b22e1e4bc9331721a44089112b2acb8a3628e13a8ca325b90332ab49852fa5b4a69532e25944497909938d0b27a46ca793310b4bc4092343c16e56475a2e2049783b9692b27193323e226559794843124643b8571195a465a1e22cae9131270b942d411190c350cbcaa6266cf8448b920455cab0a0a169b8c48538b5aba8c889ae2204558b92661a43c92b22e8d88c9414bc624ae88b12d5e4a39b110f5a49fa9a4c4e71411d632c6b8a71ce44c908792365855111322e2162ac7583326e8c91f11739c27d331122328d84ca061ce3489121e1e4f70458a7256738878e3236584ef1662547ba7209d22e619832ca27cd284ead249c40861af2504ad8f710f4c440cab27a545491210539331222ac3ea362b44f97d11f54ce713a09f5a44aa2e13e288810eb272ac89e9594dc46c558911debc88d8f213a1128b972584a48f713242d07))
(k 9 38 0x59c9d264d0ac22426d8ab06232c2ce50c6b849242132978db584959171c409989f485a136c2e895362534658c30da93285ad209f1a4459e639c4082746d89f10213e679172e51f22e33c4c92725a5a4659071e623255489a663dc2365c90722e1f46b8fb51da118639c8583112a6c4a6b520d097234d6114e27c3e8e74e410b4646d96920e32c79ac23c8388f310228834a7a132b283907d8391161fc9f8a30c25a47995a2748190b161205510fb0389211e69cb425ac1c9692160fb41c8f98122643c858a74cca691713246836ceb19e4b4978e714e48c3ed1b20643cb496113a42c1499508c9de2549789f32236c799321f461917242c4842cf725e3cc3acb18c71c64fc699c925e4cc65899a166247ba265949382fd272861f45989539259c638b71ee9c92d1395443acc311339c40823e799810d62543e8d7166d492d2d2204e485d2ca6c4518cb1865850311718e39cb290b1327d93d504282104126298a70e2145390320e4c48790510f3504505870fb4bc8183954448421141124ca820932534b90cf0c41b4812160e66182092a4487b88799e40c8d8a185b9b51dc3986d23630c8189513f27c40ce309d09d4bccf14e69444a163429c832d0b5a453cc09b6b882648d8f324e03b8c724e29c4a9712a2204ad146678f30ae1a4d8a061e6879072ca3098929a2ac9c8978a216e33c8d0ad1e63c8b098615a3ece70879723cc9085d1465c46190b224658315e427c1b6126898eb1e64c8532a225a51853a3619e8790312f42c309722741c85d8a21a42757112a45c1f6519ce1f61564c9175042e8559962cc638812441322c25b92f10b43c5d89f464838f30714e4071ae250c6d8bb24240c71465170b7234a88a08a21e4408a092aac881820e679192363cce88b318e2ec73a721a4409712063dc2e92245c65951282a4931)))
(br 76
(k 9 37 0x4486182acf31264cd1f2462bc6b8b721e1868d95724e1f48588594646cac88126e7989728a2ace316b29c7b83cc55a3e3dd07079a3e818b48b29728b836a7a169216798b72742065647187d236704859e612330c892f2ae846cf316e29d711272063bc8b8449ee4cc5f8e315e2adb116515548c40d1324a5645390721e46d61304316469b615a38844ca391b266584458d320e2ac499e66146b8fb1ee36ca134a1721e69c89122e1f43c8711022f2508ad3625c4b08db1ee29d2d0618933049b8ab0f20e4408fb20e3dc6d89d5241b644b0208f93a5e52d26e17e9f855a4e32c48d330ef36c47c9702fc9d2ad1715e1869c8daa3615e7d82494522e554969392365b8558d318646d0711b43c1d64eac220e2445c94e21e20e9988127221e918832b62445c8ab2f23ec79a9221615e6d9ee1415a4c08790b29e9a21b623e2722f21c98245cf326e40c4093d1ee42ca90ad2ca678610b92065f4778d725e54cae8a71ee45cd89a52d24b4e482ac915142b53718612535c5c93728e50d610b0a161b6818c346c504618ab0b271825e35c7304251c5ca161c434ceb22e2549587b9124e4584cf0b227c9b91f1565b8b0b6a02b4ef25e8594746c678619c62ac9c9415c40e605d20c48a368591728e3dc1293917238cc10318ef0ee28c448cf0fa254048bf26e6d4d4a1645c45c859671ae0b4b78ef1523dc46cb70fab883913e3050f03ba4a19e4594334a514b492d21e3bc25a43c658d32fa18c539235c41c4f72dc2dd1b0b71aeb08790858c647c9188319e5e4a19860f722643d5d0f22ad2f13f28a33c9f032d4140c778679ee0e25b85ba1e4cc8d9a5103186b084fa5e0ab1c52d28a21e33d690921e48f88212b2dc6b89f1061dcc108990333cbc841a8643c28cd71d63048d87919618c349220e219635cb087d2462fc2fc2325e27cb72665b4538e31a640ca927519)
(br 140
(k 0 0 0x0)
(br 164
(k 5 18 0x1f67393924a5342ea661065392717636c43c839593cc5a49ea2e1b67b9a22b4a0860a06182348cf)
(br 64
(k 9 32 0xac9272dc9b92f1ae32c9e8952244b4c3069274958bca4aa08bc8f2609a90eb09b9e644c558c362c9294b12720c9fa162ae738608970fe4bc658ab24a49d2b544182858c305ca1696892b02a0879abe282a29a21d627c2252710b30c7387990b2fa32d2b0ab51c419550f28387984ac898b316430c898c7224248609722169285cac2688d715a998608609de27c999c61452dc2fd5920e2acf718911f09258492ab27d8504619e634c658d718e1fc718f725624c969453026a44690722622655a0605b9132245c9e63dc8390316631c438c31564ac348d715a8d8aca1e0b92565546b9031033ccc124a4c4b29610b2694625810f2184d4a46044b16554c12ca574569431ae494988b309a4f42c9a50b9604d48790c28b80ba4955107a1b44a93d1462aca087d0c23dc348ad5e49106885d15aa88892845e4a919e186083946799250fe56c998eb0f32fc3cd2f1332b48193747c39ce311f2cc23e7395616ea38449260ef0a333c3f8971ae2f24f8e72243ccb30d2186719610cf31c388739565085b85b9ce8d84d0608778b73cc659861444689319e40c9b8c73529e8610390cf224fb0b70504b73ccb69031d68f8fb09e4cc718cb18e6a4678ad1a689813e4e8b721e33d591c68b8658bf1665843cce32aa15644cc115710ea388fa061c6878608469ce498ad0b58cb3cc1c8372ba1149b92f29e3acb795b22643cc49170fa494638ab0f338ca393e1843ecab94f11621c598bf18e2ac6b9072764bc41d172dc1c462517266494b0a7a0923ecd32a41e62dcad8fb2c635d8935227c5684e94213e2a53308933c1ae7989a12630a461174942f27993e07da4a7992f10e51c638b315634c9688b22e41c3090f33c3f84b86791747c918e72dc28c2113d5843cca08a0a2e39c2a9260722247190f12655426ab20e35e4c12e521)
(k 9 30 0xf30111d64cc24d1b1132cc53aa2584508152448cf2b2152819a10a94f4b895113ec482fc658a62dc5392f0cb40c5d8c319e39c36c2a4f32c627ca335a928b0829cdb16e4e8549ce30c5d8cf3425443504e9612a49783cca9124ac8931862ec739a1112348518ba1072ec798e2034a3e4cc049a1282514b88515e45b85494e152a386399e32cb09c90e29c8c496316e46c799133524e438c890c291834ac23ec459471c616e3ec67a2647cf329e1142d289a82113505510084f328e4bd25764585c901a4314957924639c505390bb2c65544fab229c4e51b2e521038a820d25092f2fa514b68a72366c4ac8a91960e4309550ba8b88d97919e3cd311ee0cf024942494e71f61122e41a850a72146248bf0a21f4499a1152152494b73cc1f547159172388a38712b2285170f317445c7399615230a42878388f242c2dc9583fa1e1ce658830c224c9e84f859106898518a716e1843c93d2ec36c9ea4612141c87913246545330e75c419643ce720e7b89289d0ba8b8b094d0ba544aca620c73dc999272f27445c871236144b0a1616e2e4618fb272a085d85d94720e54c87a720732c646cbb1661c45b9b130222c5126e24a4e8a39261846249cad211214890a7a2a24f44b86b0e6084b490f072484b922e27226e4489d5041c4288f22a2858c48795846253105ca724c46596913a5c44dca32c2548879074ccf33441e61565d89d1524cc7b84fa1e48c545313025a44e41117258438851a7a45c2e5413443090b0d233c91))))))
(br 160
(br 76
(br 140
(k 8 20 0x2b40f723ca19270835d4616844f8d710b57427e4cca69272c22adc91d4685492e22444cc0e327d1710635cf729225e3b9251575146180ad1d49f146ae8772ea24c5b9c524a5150b2742ce23cb88d0a4620c61943225390e71b633c4cc9ca7e30cb88f70d32ac4eaf228a5d449465a5651c48d7109d2ac3a8618e48cf2255d10b2445e4c140c4e4e30b647c6081cd3f1142dc510da4f84189216a4884a95a1826b4b90619dea4897a8e06d48c7b8e723c2e54505b8624e8928cf40c33c619562720310b44887d1960623dc5d5c4a184fb0a0246554909f2922d45c88a2ea1143092a16a2554512f2861f57d36d15)
(k 9 31 0x15747cf30812fca38d6a5e42cb884096e112919de2a6818266a99611065543e9de6188191e4dc55844a2e494555b1095156a296d2d24ac0751f625c4187990251caa8912068a889614569720741854545187f08d3bc5b8ad1160f725e28c3f9332468a8b724e3044493e2ca958e70725c8b2a2e42cb89030392044a8751b41d4b893a1532e2564349551228a9694f445c1f4aa96b276254f30c340c978931ae4dc9596913a4fc759331ee5b5492ba08f03928cbc83cc624b71a64ad531d6244454bf2f21133cd612042244995e5145e4a49271ce614ae88b1021ac8f8112565581563a9151f640c69883256409721020c49d085a7a4fc4e8af1725247dada21654c8a96128a2e445cab206525330b71ae13a798e72565347791706a094428450ba0e9823dc678db4b412449495b526247d82488bb52624818fb0f34ad1f09d1fc4b4f707f01427ce48b715e3525945bb0225a6091209d4b4778819eeb884e85d29a44d3310b23ebc95516908d274bc92225a244c09891895a4ae97d2aa4cd3d12d2ca9c8750b487793e858f722e1b4578c117d51c45d2f08313e4b4369795c4216c489f1b6aa831125604a482dc4f98645c30c4b12620c7b8c09b691827c27cb72aa60897896514998a31d6092659250da0641884faf25246d87208f27c5593b0da9c8518b18ef5a43683125e2bc1d4b9272388558bf2441d43049293d2ea47caa945624bc9691474e449855ad636c4949c8fb2465797d0c13bc2724f8831965144b82b9462acb70519222bd2f0b70fe25c51cab1d628c4d98673a2a68861))
(br 140
(k 0 0 0x0)
(br 152
(k 5 20 0xd120471986274d49b116a4dc638d7454be8f71b66049196917633c30901)
(br 46
(k 8 34 0x6741060b7624bc98627c958eb0a3312968931f622a8baa635c658799ce2b2999122fc1fc859664dc50c9b89b1963ec5f8b35244556115924e5582ac44a2a718a49ee60902604565252022026d86105f4d102919457912515691031154043e8611464943a8311a2488909172ea5148a8310c25a448872047d0118e3bc14871744110d11947b92f30a5843491515e3ec229214e41530a326e35d1528e5145f89730446835c688974548b9ce16e7b90224671828c5690326e35d150e62fc3b8c70120745983108a1b50b1762bc1a245c918d311a4ac6b8b722647c85902558392ca23c6d9010c249442969272248b5)
(br 70
(k 9 32 0x2463cc8b824e9285b9252ec698eb44c638a29ee23cd10db0a62dcb939248cbc97544cb08312b25c47b93a0d49391a252d133cc639263627180e67992322e27d25116679331394bc24a14d131ee1141c85127a24890a9209e9722bc51cb497d2a64dc4a8579b627ce4949166624f3484b094d40c30845cb727238c2bd2f2f216eac844a462743488f86d96e33c578352c24f8bf166525010479722dc499792661d4248e3092972684b28cf1ae38889a022747b9561a21a21b47b96e8582dc799122bc9f8fb2424e45f8b31564bc8998610122e36c9990b1c631c2491235c5f8c32061841b4af2921a455996049972042344b49232b22dcc48ab2742a25a4b6972554a194f3123ed3d13e908cb27242c619790621443090121444c0cf44c7188b2465c85ca163dcd0a4a524b28458d126630c978f71f642d3d0d145c6589d0c235c2490223e3dc3e8cf0e245c494d11f65c44090b2441b69c8c70d49452f223e3dc57a726d88fab251c1b6c2a462cc3cd034944e4928822463a92f1de2724bd330494af3cc6787530e27c3f86d0aa6f46153f2c6125614ca93d25e644be969115170ca83499e10a9227e4088ba0232c3e8579861844890b4541132249090315e7989d22a5846b8c71c61a235c7192b12e2dc638ef24e494909b63ec6a447d0142c40ccf0c320455891121524a3)
(k 9 32 0x10612722a678771f621c558c727e55c9292d1162dc3a95a1252b51712e1de518818929b64f856a5622e898b189e8aa2062dca89162a29f8d48ea0eaac8fb2661128b824e21a4a08456a2a3364f4ac89b22a6988197922abe8655155243ec6789fa26429e602a9e64b51339c58447c9397d2de5649f8d70fb2a679a3e4b49797531648c6b89fa2e8a85b91e0a99468a9de22e3bca692d5141e6618fb22e568bf8d347ca19131363ed151ae32ce49a928a45c9fa664ac1e656a064dc28c5ba4a448aa839c1f6ac96e5851525a4f4759332ba7988324a242568cb07d35c1f64ba2e4ac4dd031241ce519c62fc274b31152ac2f2798c30e313e07992328cef26e4ec4d8fb11725c559860e72aca38d349c3ccd70e72fcb2a2a5b54909591339cf70518e71961fc4b92f13a1ce719372ba49c7b84fa2e16e9f8fb15d4ac6b9122ccb08ab42c1452dd1f1c62ac739252ca4ac9e9331211de8a8999664bc485230555211ce6a49594d25ac293d2ca8b82dd175743bc25d176244946152b3dc13e2246990b3cd030bf1ce2ac4597525a4947ba925c9820a99824dca29172dc6d96529a11e1814544fda911e22a8b93e2169692b10a1513dc7dab2554182859811d4b913a08a9722ad0b28a23cac95530236c65af222ae48624b725624855917256a490304188b98240c4dd0b224c314d08916a929493ccd102cc55a2a494c129a47c6995120659489868a1672423e6090b24abc8109b633c91))))))
(br 144
(k 0 0 0x0)
(br 190
(k 9 41 0xcf22a254208490f246c2288515a6241c9492f28c8db3223ccd09610c2344a491b0d1292c491336a085810e25846190b24e4ec678e725e214ea9c937a1244e9a5234312548b71d643cb89592f249c8d87109d16e184468b51e64c88515a0db265616341375c48a961265690b8a2a60480ada22a134809a15d42025244e84d15a2443895239cba8512baaa85c4bc9c92ba48cc29891a21e4129692b2a6a8a1ce5249890117416e8a8611223482b27395d28a0727b94932211539d0f464b49473425846b8912aa5c47998211910f22a738d716a2b4991b633cc08690e203122a50c7d91328a46c995c43090b1e655428891152404890534a4b1a104d296913a206ae8a315d29c6b9791b61c4455710c22b46781c4b4861464aeac2232b688cb021564893242caa8634794c4799011d44cc8b95928410f39c4590322a8c8510e2164549790c2244509552163ccb915954413329655d1727e202565031f641c624f314933c878690302a4a368090f30c1a25647593f21e41d811d431280b6239c4c50b0eb21eb4844a26312565511315d54d2f249c5c8c122a9e85455929240965)
(br 58
(k 9 36 0xb922a1b4a48cf11636c246ae9471173dc8989f8aea0639c13a4f9d643c7191b17285832cf72f251da51470a6a16acb0a26e43c8d93314d40d2d25a2ac4e98d29635d0b24e1c68789f9ee4cc658859231568db2213a1ee0ee38c46cab42db11c41c6a689d17246cd28f725e4ccca9231d1635a11031ee6781882d36c1c43bc6da269c8858da22e1ee73a921c630821e30969534188c11c61822acb88db0f2286308b913a5a50b26625ea49570da29c9cac22ba5a44592d30a3dc678db22e5c44e54d1ae39d6d0ef1b65e48f93327e1243c94313e1b4e094918648cc2a2a8c821650c8f90729aac98512a18471342654c48c2a2a1b42b89f2aa39c209496041c53d0b912a7984aaca057a922cc639894e43083c92a45c859711ce1b48d0c35442881ee8c9962243b8f319e4f4808b32a2254328c71762e49126211b0b742c899031de41c624f31b145c4c5490c231c34c7b95929240c7790718e45d811895a45784692aa69852da5742356532a0854c571131244738c113a124448b922a68881)
(br 64
(k 5 19 0xa88ab42c899a92365144891a48c8b846a92184bc8f309124c96a9a274d1)
(br 52
(k 7 27 0xad07d1822ad5927a2e4bc89d0c208199e2d5191522b29f819e568971962fc5a8a72728ca762ac978b931235c4f93d584304f31155941829294245c4884ad1f23643c91a0230cc48c71de564819752e25a42a50b1f645c22461132a6880ac239c369152341013cc499711ee574ba9912321de4947d8c710a41c5d93d1663cc5c99e5654d25a454738c1524464db)
(br 133
(k 8 33 0x3e96ea6860a3640c5386d17e2d45488795a16eb8873b1a2a64f8569b615a6792a32c7390f0962dca392b1462d42e9451125643e91f0b235c711610c138ca29474545e4ab0719821de8d92528633ca28db1565c48bb124c8a38896041822ac638955e4d8879312604b4893246584549a11124884d0712749e8bc88b29e1445c5692b22ec618894045c85c4549452365e53d30a5745692d22a494b09890ba304a116954446c988ad0da614ae9892a24549285d182b28544818f71221cc309530f231cb2893af246cb08990f722416822551604aea9a72429649d255a42489d17243cc492d22a404d1)
(k 9 33 0x22e266c085d116244b489e88b32c4290709995e7985493e22ea28711761312a4792a21b64484499e12346ca994526e2ccb58f71a12668f91321e33d390952e2544148508b22d25448fb12184a28792f24c4c30f314428c36d39112614a48cb166aca022721172e246cd88c4b025149fa024dc448610a2549692b2584a89852dc7d8e724a13b11210f464539de20c4589f04525e4dcf313911e4bd4709f1593bd250739525752320629a8b88ab2a246b09821c43088199e29a6d981033c8a95d1c4968db31a4dc289790a68cf6d4e31564e4539d14640ba8c9550a2054969121c67988ab2a0895346b8bf2721142b89f3922acb08f3119454618a914e5e42d08929a1c87192b1ee44c3694222aa2ae22340c14e450859564b90cf2749e851c919031564bc8b89d1ae8c97111a2a45c8db3024f4798cf5240cf40c878c12468c87d11a45c912645345c87b81ee4687f36c8d92717939c3dd2f1e61ee9987b84a3ed4d4e4524a6ae258420e2dc7b92f18e3bc129611f640c938e7246a6a8a4c43084d13a202a8820230c77a9a5445c8c728a29c269271ce5c5391f640c87b1245cca84dca99691824bc918b72244f85923e2ac799952060e71e61e6d991b296244309c1266644c09692c274444d711522648d27648c8b85153498a4a02ccaca025ac2e846cbb48c4984fa262bc778c710120e3bcb72e249d391f639c41d2512540d4d04a45c524612da29c2692d1141e69c88d1890a92628b94924e3ec5c9790f739cb48caa4a1ee45d1311747c31c79a062d54d1c54b53d22a6880b726e684b581a80979042549692760e4a492f157122c68992344f4512c2724ba94530a5754d0ba39ca89250a385d1525a4998b73a2574c09612e22d41e55926214525202689151821a20929ce3ccd112249c8d9132643449514d4fc3cca90ac9a26d8cf0db0c122a929723121e64c91b19e2e47395d4bc43d491014c4639714e565)))))))))))),
(br 144
(br 96
(br 115
(br 125
(k 9 35 0x4e491a3a4dcab85f2262ae98857a7a58c4f4b716f20c55d772e2574768b1a4623cbc93912f51410249aaa25e5887089c9da31cb1aa68d8af8b75649f84dcaf13f26e91a2a102474498bd27e48c2e4e112e4ac979495044749f24e09396f27cb18bd44c3c8a918e4fca493925632c978e350c55c918e12f618c4b9590ab4ac9c8b30ee53c4f94514632cbf94328249c9f97625e3b49ca3e04fd1f27d412725745da4a2c64e4958e109f4946592715f50c97a760af3845e93f0aaaae5493b2864f41348d89f27e55cbb0ed32c2a470a3a0cb20c5591d5d42a453cab0b33852f0a1aaa9385d93b1566343a9493365ec93a4a8b8af8aa9c249c5d88f96e50c5049f162352b689bae23423c849aea3b4a79312a22822769591d2364c4a287962423c8d92f266bc88e996312ab8a895f176928bc8ba17654ca28b31262f45b8c715613ea88a191e28a4dc9fae2176b185daf2146ab8cb23aac85985485593ecf84b093956268bb04d2e42dc7504493e1d45d16f6148d91d0ed4dc3b4c74e505)
(br 128
(k 9 26 0xcb07d2cc9d8b724e18c4cd4314325429ca483fab229eae8a7a8631c9989f06b23c4b8509561562ed1708f14e0e4cb2f40491f5191170fa3486d1423321c85904fa2e3c88511429c3eaf228e14e33e3e9554d40e46313e2ac4d52f1432ea4ac9e8ab3525b82ad491142fa718ab0c620c5991945c4995223e3124dca90652f44bcb70a757ca89433325e4a38595c41f4bc82dc7d0732f41c8710b21e4368c713e1262283c8a6ac88bae22145107197a27c498450a2174599790b25a81744ed232f41c8b728e2aca791712615714e44a6a072228791d44dc658a793b1514acaa9231d69783f95713e4dccca668e9065648a98d246524aa88f044ab25389f0a224c2f41102d0342e823d592da6153336a0a41f5991434dc2a44528a5e539029c65a664ad391764c48789ba8a5449f91f24e166979472c612a9d8b70cb55c4ed170bb166a1a0a0eb2242c89d2f21e4518cb292196828a93442562667187f24644c8b8712f4bc85910a274418950f208a1fc9f0bb24c2544f94626a4acc7113344d5)
(br 130
(k 9 27 0x538978978294ac8e85906e544939632cc274a293732c4e52511f11f4ad4113923e4dc5649d10e2c43c88917a23c409953b427265a8e2724ac4aca724a47d1b11d2725444b9192825649393124a5eca782c996518a291b1721d4d10a31668789886b26647c4784392a9d88da2e1563b41d4a712a27229e4e4d58a112a49c57a56599510b3504879171a25ec9d93f54c3b45b92528e4e49b88f0cb4cc2a45195346c47d3b0b32fc32d1750c24a51d2b1533b447c4e8971aa3843a8b91628d9171962fc29c8c92a1525b8932ecb32665445491d26a57cb794708a55c639371332fe2849a9510562bcb1956286938aca1e1769d895a3e14e6a8538ee09d2cc931462fc479171a24f821c558a60ea4f8932a213e23c1c93729e21c658b30752ac8e893204448950892a44acb103745c4e8a997623a26e5d857a5627e8789f1394c49289c93b26e21ea993326a4654f0b75445d44f81444b63c63c7517e3f94e2864ac5393124e24c999a933211e1e444a4a4bca38959960d629c1948f1961c43c88917a9c8bf0bb4dc51c753b4eb)
(br 137
(k 9 28 0x17e3b4598638e319658cab91d0cb53c3acb313924c4f4b52a612a9da1e23a9584ed0f48cae9331565044d51715f0aea363e818c7d1627584f24645c51d3b0a9a364ec8b9da14746c7711718e9289291d2cc31c8e86a8fa9c8638b322e2d82047d1662546b0a1966bd83857f15e2cc87a56418a188ca4a4e45b4aa97d2a29a92323a354464e115d2da544cc8eb1425e844ae215728da915d2542e51709591b17eae8e122a28ca790f2723543c97123a4f4b6951624384be966102768ea0b743c284eb28e58c958b322e12e5e8b9196688a988f12627451c08e298e32ae59ca92829983ea7616c3584992a15692846d3729e49c9e9431254d4319531354e4b8871a7643c91946095474b50ab45c1acd10ab23a7688e9392cc1ac87af616e12a9a91d2e21667684e9021da5584189312a57d4722e758558a9272658578ed23228ea790f28248c2ad3934e1c69da562c8a65ac438298b610c3197f0be2fc3ac8f2f650c2e4b702991231ca19370fe18c6a89d1721da4781b28c1dc508bf0dc2fe9295715e2e4730370b92824e4ab20c3b4708534ac55c4d4ab54c50c5e8b71aa5acd10d11da3ac930929da598498d12541725592b2d43b42ac530ee4d4498eb1553551d08f48c24e55a2e01695620c2788512e2a450b664cc398954ec9f)
(k 9 27 0x2b297a564e44bced28224cb78c717e4dca89471374ec4785499617624c41a3a1fc256978aca3a2cc5d9392825582dd2f47c4bc6594657c4bd270bb17328e95a4a2ae15295845126664ac84097a5043a853a725245a8709514742f4cb12f494939c60bb38c29c69d592ba14e928934ac3853919657d190eb04995629c478871626593523e64c47c9293e25e5988daa648c46cc49c626610646c9a9c65544f92358c32d431572367089d85258948c21ce312620c38c771435fc574cb0cb1c455c4387e2826a4cc94523eda8ae8932e450d310b30c627c9713b4940fd5f04997e8d9761432ba1dcbb12e5d4539250ba24c4083f11e4cc7592f1968ca2e12f3b4a191b0bb28c6896b2be47c2365395927e4bcab8af083176a197b1669a84a9314ec2de9aa9e2d44d52513b0fe21c4f8930d620c59a3a1668b8b79350b14ec1754311e276bd8588772746385ea3a65832d4315e54c9189351c0ee8b863a36544c7963102564498a796332c8e8a191b48c58c18c5197946d2f11b14ca3829cbd4940c73851b2d45b45e8e124a5ed2b12523a359c61462cc4ad2f0b132c14eb794915e344768b746c215250a92f44d48b9230a723eb59761da4bc9aaa21da4d4548bd1662763b8890ea23c5ca7213ea391d3ad0f)))))
(br 118
(br 156
(k 9 27 0x2be1433429b87da3a8a97724e09594623a5d5530ab2fc4d84f9f68a9312ba49c54d3d28a9185f2b222a57c7084998e256438cb4bc9a82622ec2d10e2fd154ec9288d97127a2f4bb96b2864fc9a94728249c9d96e137454bb849a5e8f8598b729e1d4a3827c891de10a598ca31a5785b9521764985192f31c27ca395a1d651cbf8a39763ec8f1774ec28e584b71c227d1d09f4dd0f0479522cc1a44b0b35042dcef1453ec514ad90f256262918af2664f854946256174548479764c48d8850732cc5f87508f51d5304fa823eca9a6e15a0ca4f8ef16e2bc51ac213627c54d3725626a91854ad63bc9d84fa6210a5981cc9f2b4ab09f10e23c4990f0f21943a9251c23bc23cb70a928c9a98e828474a926a6a83a84366c4f877ab234cab05226e3c842a4611249849a365842aca90a31cc27c690851562cc6986538421c578e10d2112a98790e61568d9372c2038449231a632cbd05ea464742ac932365847d0b191e3bc6584b27a49c8d92351c2ec5f8a313e1063a9aa1564d89393720a46c5048298d27a1a4a191b5ac6aa4a2562c23a8a7a3654c9b8fb13632d2f0af07418e11e9b91f0d621c9f2ee5ac698bf16629c5186391224ecc8931473549a87d2561de978cb08746c5f0a310e3bc5992f05f2a42891b1762ac5f91d07548c6d4a992618e4dc918bf4cc65855ace26e9295a25e23c3ed3110e48c6a9614ed03)
(br 164
(k 9 25 0x13f27c419a110e5dcc497f28a4c448d2b35a49c4dd412b24743eca998e1566587da4a26221d3b05854328a919260af50cb99751de4cc266d5ab6312c593d24a5ac2ed3b25e49c638979961762cc55afe09b51c5fd2724675854c9e966708b095f47411e5d92507e2cc9e9752ae1fc6391d25e32cfb45c54cdf89b16d3ac22a91b1211548caf9475dc48cb12de31c9b92b1434ec24d1d1173ec584a31175fc2f5250589521664f8a726e28c578c74bc13a584a98af48c5987f1de3ed570fb25d0f17e5496b24a50c59891a2e24a989331471f62acc709b5042fc8ba7628224c750b115656854a3a14755cb193b23a708a3a5e0b327d2b097ae657c9ba9e2764bc70aa224a45c8ea4e0e150c4d8a926e3ec890fb28250cb393d29e2be2b49192651c54ccc93d29e48ce118b4ac9d93112b494584ab34c4dc5588113a13e274d518e3845889197e2c659825976282518a18a39aabf9de25e474639610b21e4b58d332d03)
(br 172
(br 125
(k 7 20 0x4ac8b95f105584a089714e2cc45d430f259c9992b27c8798e0d21f84fa4a28c8e84989593123e45ca093312e4749f4bc9d84492f097a2ea29411154ec47d05256474b71960ae26c8e82b8a92ed5708f21e1e49d92b23a32c5d9621764ac4f88b95255850d611c24ac3e889162162a092525e43c4b9571964ed37)
(k 9 29 0x1a617623cb08b31d62749f09f45c27cb797d0fa5b850859a5e1042882110a1f4572760f40f421d372c42ec4907920cc482a55d3544dc7510f2563ac8f87320a40c2a48f897a624f8bb8924ec26c5d90f26a4fca78419d64ec6597745ca083496228e214b995d2826a8494ab8cb22ad58d496a2f43a8f22861a2959615144b063a628e851c9f15e23c5a89316632c5909f11f2dc8913322e32c8e9312565582ecc5975106a38478562ccbb96b23e43c8e8b0a2a28e8189f8eb45c45475a5e07945ca38d525e43c8e94116e4d81fc15a261cc588eb0f25dc8791f17a3363ad2f26a4748285da2e13e2ec5b9661368187206d25e1f4a912489a56198898c662cbd96116156c5d53f2aea3889ad624c63889a3a2cc9a8b5a0a25687882aee47c3ac59a5e1d64bd17026d372c255cb591327c8ba060f8d5945316624b59171625dc9a91d1d64c454898a06414b091f2ac2dc4ac5150523e43cd309f40c4784795628e758bb14345c51d570d59d6b08962be4bc5582ca3a20ccb5fc45c50d131474ac2ed3b26a4cc5a8ca96b23a5c4d309d1f42749589211e45c598879d64cc575130fa548214a93842dc9d875a2e588478a39765e84ac8aa864484ac892ac4d4978c70632ecd50e12862ac8f92b276a08112d0a269b8256a193e34c9993b156256aba0a03a9764f89790a2d43e88927613e588831aa3c84f827d43152478d30e64cc8e93511220c20d5b1174ec97a0602d4ec43c5098b29e97875a2e2565d89582aa1e6a88aa824cc5050306915247c998893268282c95649aa62a626a256a997d22657c5b881a9e1069d8d122444d6f12b206828448ab12b13a778450fe23c598bd1242750f12e2ecb08509aa1534cca195f22a4bc6a90f27621e1e4c72a4a3))
(br 84
(k 9 34 0x3d036abe5dc8292316254c9dae21a49395725e07aba836912634be828d1311347ca39271434bc2ed3b2faae88f95a14349c9d9f614358423a060bb2c23849d2e22ac1288908a8a88997522a2684bc50d7f05a4eada2262ae87a7a26a46c97b9a1435c4b08a127a5784f8931aa454588f215e6847086922a2b448d5d0a9a7ab689f2fe53c4552f20a49c9d90a25618e2fcad86b1f63acd09571474bc55a6e47c8b92708993754cad85fa3a9d854d712bc2a65b8fb1c263c44c55abe5ac47459a061de1f68d90f48c55cbd27621e2f4b8a2e9e85f8479765e4b1027c9baeab08871265b45f51510a274979051c22c53f6a4a39172ce5ac5388514f28e87a7a2a6b898d30a5f424cfb13d1066a91f2c6114ba89f0b0a4643c7d9852fa46c598c716e1aa13d3d12634d4304fa8e29d0317d2e2584ba97a2c22de9395a2c224cba9571a62dc6391f2e22f5151534142ba9187095ab68b11531431aa91a5611314e34d3d0e155c638d51265b44f84515a4ad1d05855d1d633a958d32e25d4b68c714746c8190f50cbf8d523e2aca793a1f62c26998b1663ac8f95309f4148191b2ae2baa791d15e978a98bd1232748e8ad30e21c6bd4724e55cae8bf25e15d2ed1713d2acad8aea0a21e8f9034d58913511317f4d5472ae28c93887a865d49593322a2c4979031f64dc8293b32253d2504bc8713523a4ecd489b10e3492326e205610b2312559a11c22c47d)
(k 8 28 0x2ae3ec3aa7a126879712da58c569450fa47c5892b20a21e9a847a821d69189593e25651c4d941196474579354bc20a8f90315648c8793d34c44c54d0511b51c87882a8a57c5d4b68d14bc4ac7d98e10f34d2308324644d1712323616cef0319535049e9171628188b94732d430cb0930da5d88124a55c8f843a2a2068284ec8143c978d10a731c4c47795b1a251c358af86d26c518a718e20c5f8828bb4d45793e10e2bca991b2b40b5432dc4d84fa8e0fb27d2f2de21c588569261cc27c8109f29c27c8305b93e878419de2bc43cc70c709b24d030ef4ec2dd570d348c2c6a094f2a648c9d93d28e5588199621e15a9d9052463ec7594714732c55a361623e912bc961)))))
(br 112
(br 139
(k 9 25 0x3bc8789b11e6388d96e66cb88aba1e236b185ba8614e999c623626cbf14354c09b43d1b2a616c3aad613646420cbf0ea8987185c96e918a495e0fa46c8a85b13a2d45e8872cc26c5bd0f0ea16ca994115229cbd91324c1727184d0ea24c590630932c6354a194120c3991d29229c87a7623a51c719130ee25caa847a7618e4d8a723e8184d8932b422a5990325e1365b88194e2d45793e0ac9065b8b921e5548d8af0b74c49f841aae1c69785ca3a1cc5993d03716338c4e8bd14e24c5987327e5488e8f2524569f608f14948cad8171721061faae0455049ea2613a3a8c192e0b738ca701717421c4b0b717a9d89199935421c355235ac28e5f90f12e5ac2593527c47c48c832be818354aaad63182dcacaae7d8930af08528a35423c751724f89717a1263e8b315a1536345c8d5312548a98890790d4578972321c62bcfb0bd514b105c95227c2e50308738c2e8bd4549e88181bab26648c8ef16625c1267d93e4ea861622745688527a3bc2c8890b117a514b893d15e17a1b8ee15e228a493d21c5b87902fc7d574989522765c93546cbb)
(br 125
(k 8 26 0x13720a35c4cc12657d4134281aa6126c78bd1532ac8f95724a12657c4d8d312e29c1ccaf342838558d317427c49a2643c57d1b09cabe69c4b8a72ee624bf97520e43c3f8d72fa55d1d16f21e4743b91338a6ccba98f0d354c9b89cab22e4928ab14e55d3b01ccd31465bc3e863136408bd0ba43c9c8b92362c457a5e2364bcb30ab856a5e46d0312e71850c932ee40c5988125e11e318479c607d2ed5713929c63d0709357c38c7f2261ae9fa469796f1c62cc558930921122c897aa61fc3e95f24623c28c828ea46c27ca912310227c8309f2ec54c4a88115246d1312f4ec27a46ca8b1238caa93147413e5bc5e9122745595317d44ca781ba3647498b3209b4bd0f09d1551d4419131054ec598a8a3643c6a51d2e40752ea54c8e8724a8a911d4f45c87d4e4b7)
(br 83
(k 8 31 0x5584ac8702d8bc9a65148721e26c9ba2a58caf8ad1ae25655a5e08295ad625e5e5493624744793f0bd4f42ec43b4617a5a84787d2cec38519622ac20537149654554d5262575230bb4d49385b86b24635498a7623a25e8785da76574ca97526a49c2e55727c15e978b726a8f827e97ada5d4ae88328a5249aa324cc2b45646993e2bc6b88317648c48cac9354e4588638e3474565191235f44dc4bd356c45f53b0ab6150310f0954ec8181523225c998b124c5648c871a76928332474568751524f4bf8d5316a99331366995f07d2ac1f5231de1365f855a3e1564786395e8384bcd31565644acd515e2fc5d88391d2dc4ac5d90328c10e698b726c2dc3552b11216e83926136af828d311312dc478ab4ec4c426d392f223cba88913355c5548712f1ae8c81aa0e918598ab2c505)
(k 9 31 0x1130ab93e5591f23641c17e899261565185595e3bc9d8d716638c1943a8a31362e413e6986997638cbb91b1412ac38c5c8771469d8a922427623c5c889a824f87f0d22cc504bd1b44ec9591b0ea21c7190a096568549aa1a63c8828b3204414548811c62b4d68aca262c42a46921e3543c9394d42dc6989f1562c450d1511b4d47353b0d34cc4ac569472722ec8d8972762ace30e30874d5130592925145c842a2aa088a92844da947418e4f835abe8181265fa0a4fcaa8a313b27c9b8e3256a9818caf2be4fc28cbf16634c718ab48c34c779ae354b793f12a9183196620c48c8f26a1ac48d1b08f44c48c959c61aeaf88d92e47411e43a8e0a340c5e8a9106474c70a09554ad4f17e11e246a0825a9e1d46a85d14625cbb0a34ec99817d3b10625ca388f2462ec38c9b0bb16640cb10bf2468d8a4a3a20699851a0e1031a49d24c4ec54d1d43c28c6b8d31662ed251750bb10651c40949262ab84e547574999272fe14144d251131629a840cb146c2ecd513941c23ea0a5635a4949aa5e2622a4a4a3a55851c2ed5f224aa99118e204598951596649885da3215c6246d18946c162454bb2a44ec92a1e13b574a79510ba6546a9192aa2269a94125ebc9750aca2a4648311b1528e85e84124e254518591529c96e3e84a957071a86156156698d75f4228a1a462553b055a7621caa8b1206e284ecb59255f4438150a24ac6b89516211541026c8313e5cb2a13b50ca08ab1745e8ab9412ea2f44a8810a08d24e93d24aa486992b1de31c6b85f93e8382e9471ae27c4e90f15a4ad190ab2464ac5e91912e2cc5f8d710e8d8a095127a2742590713646c4f93b2dc0544ec1e4d327c8391b0ad2aca489d2a21744551910f48c31cbd0d72c440c5e9c62325ba5e27a162839511a61265f8b7474b5))))
(br 106
(br 139
(k 7 29 0x1529e8b10ea5d8ef12329c1d4810eb31c26c8d97e15751cb59560456247909eb125d4a295517a1d4919a21f42e8549c65fca99332de2e4ad91b29e26c8091d25e558952aa29c4b96b0ef57c4fd430af9764f82c85d91e1f45885da8629caf14731c1a4588589d631c7793d0b22e846ca70b61644f9020c61768d8559c620426d030bb63c50d6b0aba468091d2fd4909d2461b5350ab1c61b4a397513e4742ec4a90612a5889b2021f4b7)
(br 104
(k 7 25 0xa30f2829522b2ae945143665231794d49e95124e5d933206146778c704b0f25f80852ed051462fc5e8b75649b23605ea46ac9d612431a5744a99148cc29751524f4bca7212704d2a4bb1d62fc9585493a4f448cb710e2f4a887511340428a9195d31a43c9e95f10e2f4baa720c651c57a06152248c76242dc256ac99931d2f12313a4bc9d93517a2554109ea8256480a922824ec4193d21e44c758bf10548cb9)
(k 9 32 0x13e4d44d4a92b24ccab93f2c21cc97a0a58c4195f26a43c50c5d8eb34c2ed2b1c612f1362289d1ae20c9ea060d21e4548e326a9d81d44504fa5ebc93d2e4114a38ab46c146298a144d2518324c31a0ea5c84d13a2a282a4a54c9eb322f24ec3a95920a2b227d011563ac0f4d324e38c5ea4628e0ab2a655481855a8eac93b17646c5325ea78639351a62ac938aca062a51d1790a208290a2be49ca12269989a95221c288a62541565643c93517a298a921e21c5bb420eab88c6a3a4f497a722b220a24c4d8bd10e2dc8992326a24a408290e2134a893d09d8e316e409512e453162645413121032c44097517a2aca089192b0b21a63bc5e52f2ac4e55b123272a08ae976ac8959392f2438256aca06a78808ef10240c939852a20b2a093129e9d85e4a9aba5449394f5144ad2512f43c2ec878d70b2274778c715e17e31d5b28e2049789c9012dc1263ca363ac2884e881a020a4a39512ac1e4bd4d453c9c8a1052764e4842b12664408a08b2544588954747d04d8c63ac558439471262f4246ae9565549c8eb0d22ec41cb106969410e818f22ba9d880aa25147d07553c2acb905927c34ca914313e2ac6b94749457455b12081b2a21ca29892764947d2a653d1b07f47549031a3a1624f53513a23c2d8851065744b92711d1cc9987592b0a941c4b92734c38c7597209343c4e46311e91875a9212f5549b0439525d81a559176524ab04aa724f84d8ab18e2dc518d31762464f97906918e9a8a8a3680846d3524a4ac759331892549b89ea465d42a51d10e2ac5c8e30495253b0750d22f41489b10216e34cb90d35e45483193a142215010bd35c1d4bb04e8c64389704e9de5585593e5445e4b1414a7)))
(br 130
(br 94
(k 8 19 0x8f956664109194cc40d532762dc9188712b2462ccc690112a34c9f16229989097996236232a18812664787f15e29e5b8509d62666385da3e2cd171010cb22589202205270fe19627ca9044a3a5b85d8f2276d08ac89f54459d1f0932bc4e4b30a9a6a48cd718926a5884f88f1ae2be978b115e4cd1909531ca717629ca185d96e32c938d30524484492e2c5595655312e4ec3995516e4bcc491d08a54895047952408c495a2b234c548d21266b9613ec2bc5b8698ca4dc8d8a71462cc224cb0a2284d1)
(k 9 26 0x7d9520bb5e49f08145c18d890fb274a7947047af29285486521c21cad09d2564d4269452da29c5692615a29d990929ae4eccc98926a224778979964745794722e2ec498f21463a84a8655045e4318a993e2fc9b9172826643aa6646c478aeae253cb69512d64d4aa94107abc93728a7244984d0aa6243a8950e2228514cb26228ab1947071574a086512f27c928538ea4ac4946594513a46ca39ae0961d46b89f2bc27c4a8752ed19065851ceb1962b53314c979411410ea204b315147423c9f25640c5ac27c2150114c4e93b3126385f8839024d4448931429191e4cc9189d2024ecad92f16615a4056b236282658809521965ad351422326386591247d1707593b172228a30a622e59847a467784ec478a66988d8a0a062068b858d174ec2fd5325613e69923126174bb1390c723e1361368e97e16677ad64c45088f8ef2ec2ec9f17d1fc172408a1112318368ef10218c978428918da4f90123c224b129c08f3ac6315a2cc3f9ad1232e418ca92c64ac5d93918e7d956344276b989f93b26249c558bb29c5cc5909358c2c4a89010ea228554eb14c4bcb30b95044ec4ecb595745d5911b14e2bc8ba3212f29c9f85da8249c8e93b28e95812b5056f1175f458a4a1769d94f126584a288ba36a18539412765846394523a53cd30538eb27c5d8b115615c8e8a348c28c2823a8a32241cca91726884f8d3176584a291b15628cb594f1520e434c570a26241989b0455e4255010d35048ea7215912e47827c895144e51b2c20b2638ac9a22721489b05185193e11c7514e26c9c8b31422bca28c71a225cb900ba44a8a4faf21121d44b055a8212e4f976145102448b912413e2c8a21124e84096229e2de4ad431764e4a93ecb7))
(br 94
(br 142
(k 8 26 0x14f1dc8b8719594d451c9b0a72dc48c958960faaa83510754c4d4a30895c41499507f5b429d3d1891c625c9ba8219638c224971665543f8aca2a35cb507909ba0e26c9193f1c635ca891714f4bc8927a29e8db322d653c9aac21022d4d30b722e57caa8aca564bc9d96126e34cfb0e349c26c26d2311524c46cbb27620e6852709b51c49c7915f53c1e45583c96a6983e8c4912a08b591b0fe38d175241f44487f11725c57a6607f29c8b836a5e0d34bc3d28e4ec9f87da6e0e6578aba6a31235c698369267249ba9e07d1a4c70c71122bc5d83916258439ab227c46c1d0c709456824cfb09345cb087d26e51c11d232761244d04092645c45c8713e1126387f0b444c658d314614c4989f0d635c1e93715c45c9589b0fa4d49193719641c97857ad6558524ab36a6849387927e5c4ca95514e4dcb68c72360f4451174cca90e31d64ec8d9230a740c2254116144c4f84ed134cc2e2524a743d39)
(k 9 28 0xa4a2a47c3f94f2662b4505b517d5255d0f2292574b5ac66346842fa5db12a28515435d41a4c4a022928d8232a091f29eab93f7242be524ba927625a919605d13ea491910158ca7a5e2862bc574575892028c91b1a29a8ae94149417652415caf27ebe8c4aba4d45a8814f4072ae98d2ee24e3485da7a5d44053522ab08a191b26a4bc8a8a4aea2c450d4124a202b0b3214550cca8b11021d48d95334a38c32d27554112c485105d85593e09c5b8fb12e096659355f46907a2b4389191021b4589520b70932a491afa126a985d8933321c479115654598a9a328784d8494fb07e4ec819232ec4bcaf0aa27e758bf8ab38c2dc57cbb6341549a8d098e25d551022862aca995b28a20427e5d89b1267187f18e3ad470a9aaa3ac5888c976598589152b629c8f89f29e2f69287f26a634aa8b32ea4cc494eb25e07eaf8af1dc4d4a18b30fb2dc9d8c71d68784790f13538c638ab25e658658731c60ee4d919266524af855a6a2b612cc740559))
(k 8 21 0x14716224ca189b17638c1562bd5355c2d8af0e61b44298d2fa2743aa324ecb886a24e0d4588af0ab44c9d8eb4d42589aa7a1d65c8588b90891624f8ac88120c2145928a4f4be8bb3ec0fb5c48c9550bb5645787daea589521356242253d2fa494c29553528d8548b908a1f4938719532be58cba92727e5aca725e0d298854a6a454589410aa98d4bc9aab28e8b933229c4555916a1551d0810ea2485c87512c3328eb3614f4544509722a978bb12a1154749f0a94042a49d0a91445788a8ba46561)))))))
(br 112
(br 106
(br 129
(k 8 26 0x498b111e6793a48c4695514a2869593925e106779a22460b22465899e24c8b0cf35c1169c8a92545e4528870ea176a092f31c24c2ed2323a1a46b9361524f85ac9325627667a6613a56426a5d84fa76bc9332821044ec592462046884925e2344a8fa0832a458820c9d15248c8991f14a1e4bb45c1592747d14945ce30bc8d214a2c48b2ac27c4585586923c469910a62546788134c45c458a92b423cbd0a093b06d27c52a8648c2eca08a51642ec8e89713e5489183995216caf93b14a7782395a1521e43525e19e29489a2e24627c7793619e998438a09c622ca30bc85515a2c8a50da124ab0bb1061b42d89b15648c4b83a9de2045288b95a1764f8a317a4788b8d11de8f85686d14f2a43c89b34cb9)
(br 137
(k 9 26 0xca1e44a86d3322143a89f136134408691625645652915d2dc5592a55418e2dc592944f95919e2ec2dc1e53519e204d289b04a1a5250458a92ecb10a54a414a2a621ca92bab995f17b5542543ea1e1165d83bc8b2ac6783c8a912a58a9e25228ebaa821520c25043c88128c5d8da15424c07d55d3b2525197d2aa26c4584d0a92ec558cf215790498e721e5f89f22e33c5587524a46823449af25044387d0952dc5586919e5542695916208b5e4bb22e176948750a44e4ba95d3122c4348269525682aa9c933282ec85da52564411412f41463089f0930590c21d4368bf0a32864196e26ccc8519c614a4788e8ab2ec8b05288f0d215cb70b61dc5d88d15626c4395f19e6991f0a90ea6649c9a125a4f525022cbf0fe4ac738bb28c5892527a1765289f504504ae95b45cb9015cc71e4b584910225454823ca92dc959990ea33c569171554cc2093a0b732a33cbe88d172bc8bf1792ec3e8bc946644c48418594f43a85645f86550c3f92d2ce254b122e12aa08878bc9764e85652d6642ec5c9390bb46d1f179282614b387d4a4d1)
(br 131
(k 7 26 0xd718e1ae1ae5596723e8d92913324a2c83ea9e0ef5ac6785c95e1d45895128a4fca792511e1f4aa89d22c2ac5b92e2f23c8aea861855d2b649c348cf14a21cac89729226c23c790ee31c5588d0fa25421e20c8b2a44e8274559293125249b89554c5e96325e33c998c753c929a613f2b48795b08b4acb191b13e4744d8350ab35c9791f6441726989510aa085b8ab0fa47c5e9330a931c5f8af13e538d1)
(br 130
(k 8 23 0x2566d52314e27c578ea624a487d07231c4b8951232c42c4348d729e29c4a8ad15e504558c716e2049d1492624e4ac8b918e0e4a79251a229c519522462745b88d1522044a9911623446114317509d50c9c8950791f43483191a1524c4ab0a72b41f4d748c35c68a5e47ca794124abc85e49da92246aa8d70bb50c6d4bc9a22569f89fafe4c435d750b15042ed1f29e4995109b1492725f9533324bc26d431a2116a292b12335c4951723e5451b04c4aa946918a915e25c2fd1b0ab31c4f88d9a2998ba84683095216e4e94e126999410a94943e8459361725583b99e16e4f83482c8c26385b8a92540c24a89f1025642b4b92fca89a610a2395e4983516e204518ab0bcaaa5393312e24a4f91f09f45c43c30952504b90b92341162c4612b41d42a4611b43e83a85925427d5112322e2dca388f1262044a91f2661f4a0959274e3)
(k 9 29 0xd11622f239c11e29ca948ccc8492ec4e4412eca3574ca92d2aa664c49452a298823cbb14e2c55905b976c88568469522c87d0bb08b15e0c641a463c85e8b113b2dd1d08d96e4ed470d10b114a35c7933c2765199523a4dca394f0d133cb90e71ae9789aa4a1ce4749592f21c4ac4ed3114e6645792527c272308bd14a6241358d11a514248752a26642a89893a5643687d0a91723c8bcb2225e929a629e29c0ea7389f11e4dca19761f42e4bd135494958b585b4bce30ad12e2947787f12a0bb2fc9b12323c23c9d0790bb2e49f1231721763189f1620fa5f89729c11b2ed292dc22c5299e2462a467a620cf10e25c87a865d4739731de27ca784297e6885249891d25a4d4b88a946caa92f14e4a44795e10f2ec5f9991a24c42a4810ba2dc528af0bb2864187315f21e2fc57a4633d530830fe17c5f98e0d12ec3c8bf15e2d831aa482fd4951ccd94f21e4b4bb1635049a91d1495d43c9b10fa674b88aea629d8a18bf12927c1c87f0ea1842d93b1a2204528ef19e2dc6387d12a2ca2e0518c22ed39035c614e48b2a22f45889d08b2b2234528bd2723c8989525544ed2b0a91042f4699c6116c885549c9452864595d1765c92613d18e8d93b4cc2ec5aca72c62e45551714534438d1b28256c9592f2668f8ab)))))
(br 91
(br 156
(k 9 35 0xca1d4a52261fc3691d06624c418358ca2c85d135344610610242943d06214a2b4aa9d105a288568920bb1845f8d30923e98d02494a9e856a8a38c2952908f0a5254294af066124738bb1264743915612a1d4290ad1542cc6993d0ca26c518ab2b224c2291d0aa2bcb913e0c236c8991f0b20c4958ad2621048c8e30c728c5f87d1f629c4f8510723b42e8bb1131a218e949190722be5d88c8a22526d8bf1da27ca512a2ac8507515a3485c8308d22941088f0320c4684390a24642498d27a3b44a97a1b63bca38918fe1b4598d32622bc5d8950a28a8948a98bf1848d8b91761a6459251f612944cd11b613e34d07129634345150d112a1ce22a7a15622c4c45c9a68e84749513e24c418731795744291524a2d6328692622e49e83331c4a48a8a714a1f4bd173069a8e878b5a0a4a49e9da17931c6898d1da124da93d1834a45c85d8db1f6ab88d88b1da1ac5690721e27cbf1ad24a3b5150692f42f4a767ca9)
(br 146
(k 8 28 0x829c633cbc836917514689121c6578391465f45284498e0a522451089454188718aa0d2408528c217a8d84503690523644c8a9121a42a9352f220c5d8ae0ac98e0da5d8c4a8a5e4829120a47186908920c2aa821463446251b28a20c598e31f62fce7020cbca264ac598fb5044091f23628e7392f0fb43c51c87a2e18e3444789b1162cc7d8a517a4f8899172b453c4b9752c643c4f93f276505052e41845796228628e38c6547da2e4f86115f49c43c8ba622769694f16f1a46a53f06993e44c838ab21e9a8639891128d841d774f426a3287d1a25888a90f10534d2f2a41175f49f92d2a48d93d10f4bc7395128a664569412d40bb504a50ea18e2866d90a1b47181096a21e33c811434b45046926a2ba568a3a8a46c14a5e4c722a1b4e707511b36cb117117246c9f97d28a6849a8ed2f519)
(br 86
(k 7 22 0xbd1b634c8f951262c48698448d2bc867aee1145c8c4b322c45e51d1532464ac5796f26253c5a91f16666471a5e1a636c95a322ac2ac5c91d11627c5388caae8282f5554a448c718ed162474948b32fc0c25e91d2f22743ecb91292a45a90516236d1b0574fb50c2a88ca362364746110a17e768b52562742e4d319e2c5130fb1b625c5a853893a463ec3ec6d0a922cd313e2c4254254d333d07)
(br 66
(k 9 26 0x34a8622e5f9272ea5ac5585fa3e4741fd1320e1065291909f20425c839721430d63b48b93123251c4f8692fc7516f43c41455a562322a4a89312562251b25e1b622e4542d9c62d4498a30db2948789797d2ea5e43a91d28e41494a3607336d0707d1122e85d8768a916a959561365d44a50722e1568e89da3646513076a3644c15c612ae2f22297508936c55d1d0ba28c8387520c45c8e841a82514958a32be2568d8e708b43cb931c44c286a0a3243c8e88da624bc838a0a4649ca892a3ec13a7d91521e45c2748f18959c57461087a86bc895a520fb504459762f222852aa61da455750af12e8e84096a4c44a99e146a0a0e55c7392f23e45c8286d93e43c5052d0db23c36c7512917420c4fa8e246498879362763eca09751262824d87527e51d131291724b84ec96aba4bc309173326b4e29290ba1d48297508a4c51b28a14344c54c8daba3b49f87f262554a290525e4ecc70aaa525142284122a1f628c5393e184b51050a98512a55d252554229510ba5043a9452ec144919050ca4c42e94528266447845254d1)
(k 9 35 0x2d4226549072464148b9410a395212c589172821522045912341c82ab20dacc82ea321a48eaea1d44a85d5592241745507687d20e475750a92f441ca51622b22a9c9059664958bb21e1d48c89204490f0b236b3a474349072f2294464b51622e427cac952b582322f4ac86a1657504221c4d86909243c5594512a0ba4488c8ea4ac344b94bc1525745a9796a40da5486a724cc87521e4ac5d91946c1b52903583597a6144089218c2893123a5c43493d0410b346c4795220c3a95115e6149691d0895d44917517436c678d313e408a9a822ea9888db32236a28176474892f4ab0d11441f46905e93d2a4e3089176204879714646d1752ba1f41289f2624741e8450d22c97905d0b25a84f4968d20d48a86d25e5444f8890a28925ea521541542e8b52c407d88f574ba8832242248115e4c4a90ba5044f9292321d4a5069112204528bd23a4ab121526443e95d0d24bcd093126a5c4a89411626645a9c92f22542d5190b215226c5896b25e41c5c8cf1a22f43525617a9481f4bd2364bc8e86d25a4c4b88ea1125d90f14a30815d1a4ba93128a564c283691214115d1a54314e39c5752f2363583e9662624d83690f33c33c7f03d2044a475162c48925543ec8c93e2e49d)))))
(br 81
(br 146
(k 8 28 0x9785ca8225e9b854ae21b66b88aa56174505392922d4718b12563445f94326257d3b26e1746d92f56431c5d91310635cad8db2fa438ad1992942725599e09ca8259d2b2be8389c8ab3b45642e444a822b4969494644eca0a6a09c97a49caf89b1562d44498d1625fd131a22e49b92f39c44c8c89b1ae4ac9b9771b64bc73a660bd36c5a8e73ec13e17a95a5e15938c9b98e286688b52ee55c588ef1ae3b4318bf19e4e4458bb0bd39c8994f43c50c9d9572a235c6d9492568d857cc709593e5d85d8b94ec7787f09f34c2e52f14e15d27c979662041525d95625e8784495e2b42ec0ecc735c2ec3a9ce17631ccf13b1a62b45497e10a2a811ced2d61343a8cf1ce4bca08af0c22246d0cf2c505)
(br 156
(k 9 36 0x1263a842a3a1140a8391da4d46d8428d11dc2e87d0bb2f2ae8832625648c8411f46d9a10850fa1153306210a1c889892634948ae8e719e4593d3123ec1f46b9292da43c2493d1163ec698451b633cc69890f4768a08c6a26689770434bc33c5d0cf2bc0b21f41e9051da12c7392f185752943ec5c8ed2524543b4d12ea0f49f0d10f246827c9a8f22a810a688bf2e46d0b91da4f4948db23a2ec4f88183e92f5cc3586893e254768aea6a0ae8d85caee2ba73891a7a5b48e8f222ac483d068a525d48d061524124a5079464bd05e92b1a62ec931c6474234cf11e17a2488e9da3ec464a708d2540ea2346111452830a5e19e4283690e27cad0e303690e5d8e717e11a4149f0bb17e0867686b0ae38d150d111423a438d335c1f45f91d0d644c9489f2f42345392617a27cb909f17a21c3d098a2a4d41e95d14e25e11c5385f07e15c1e8c21e46d86b1261dcc709311a56830848c611f44698d26e1165c8bd27a3b49494a2464a84a4bc94a24c4584512a234538e31b63b48290a5488988f1232365f8950825249892b12f40c20cdb1030cc718bca0a34c458a497a2e422d410492b47d85d0aa33cab)
(br 131
(k 8 22 0xd719e25e33d7512329c5782e9560a95d4bf1a219e5895931d1d2c4368350c22042c89312a0f2528a91a62d52b09d1d41ac3e94311e344a497a0d34a45289d112414d89791524745d4c717535c5faaa12f0bf48d891f64749b94f43c2a49f03523a5c84984d99e2ac95854a3a1565c8688a71726d82fd2310533c5595e09f31c36cd120a2fc91aea17e504474cf35c31c6d85599e2e52f0cf1752d45d2142f5350469a62f42ad2f0bf24c4f88716235c184cf0cf224ad)
(k 9 35 0x36ca891d21e54c6888795f4ec5f85e53b16656cd799923255c58a2611d2fce70d123a3b4ad8ad1ce17ea89352668284d49313b2b44f4e74a436d2b0d721e53caf9f612915a40c7695b232bc8bd0924d49e8b113a20c9596715e174988b51ae3ec3f95618e0492aa4ecbc91b35c9d1192d45d5590f22ea5e8879a24a435c818d1236474a9063905124454bd0494641251d0fb2768788796208f124cf16a1ae22a9591d25a2eb120da224b908191d2524c4bd8772a45590512a35c4e8af0c7294274751054643450f1f648c31cb90c739c2d4cf2143ec818bd0732a45c92915656a5e0c717e5488c8a0906102454549ae1aec682497e1da275710a9554274a88ed5657508c96a31c468a9674294af1591e44a824ca48872d43a88d174624b11191ce31cec9990b252453ca913e4d4a08fb16a184bb19d19d43cbd05d2929485490321e44c9d86333a4d4918e71a62042e8fb13e2542ecb122424c4385b0aa5d43586d1161cd8914a0f4409492320e43085ab3a5c44685da1e2bc639551742049f1232a44489513abc81b58906b2943087916a2545e9792b2234498448790b22f452895174224a48a913a1e487aaa27cd10b124627cb915313a2e4958679ae17e1266892d0ea40cbb1054dc4acc708aa4629e81a764cc17e5d93e276948979c621e73835d0f25631d1b12318e2742fd7b4647d8528a916a3b44a93b18b16a25c7797620c27d0f13a21c2eccf0cf13e21c5a8c73441842c91a898819372564544d93b102524948a916a2e4718a098e4b41728aa5e2a68d831ca54647d9b60891e4399370bb31c71852a525248c88111a2e90a1521523683a88118439819a3616a4b4b90ed22427c5f8bd12646c5ca661ae7d82fd4921e3ec448bd2344ed131134a436cb12b543))))
(br 71
(br 131
(k 8 28 0xa390e24ca286925ea097b0d626c7d89f12e554344b121e29c568d707d1ae43c688a711627cbd09b44c15a699561ae44ca98832065a8898ab2fc504588bf0f244c5692a18e5791b0b91562f45f85895a29c29cd308322c3458d0ad1d434d5506115a428428ab092cc85692a1ae2e85483a9592e53912f2368785c8bf2bd230b91a211a6983e9150f212c538752f44f867b321a65a84da3619e5f82a4db31c16a4da2612e16a699561ae3ecaf4a41d42acad24a29caa84b13e43c8d8d11622bc6b8970db31d05)
(br 151
(k 8 23 0x13e2ca363a95316650cc70b639c9189527613e7184f9f622e2cccf0a92c431cbd0819b62cc970769b62f4ad09b1665a82f50322a1b6638e30b612c345231ce0ea7d8a90e321c51cb10d122e8d86d88d1645a95e0b533cab11b0db2f45693b2a62d446c559f66b8719251da5644f95328602338d6b2464dc538d109f3ecbd93b43c1663a8155150f22745993e18e538a3a324141d4b913933c5585595a0ad40cb51ab2766b85988290e2e46d97b16a47c6b9f610e32a4f8c743cd3)
(k 9 35 0x67854d3b25243c919773ec6b8c78119da36c50d4718f53c08d7724e5d84396217649c948a92aa2bcb6a2e22e4ecbf1562863ec6993e1a62ec4b8af1662948b05d29c464a489c916544538ed11a2c4bd09f10e13e6796a2a45a89715a29c578d338c2e85716220439d1530618ca08830ad2cca789e91649c2c42e8af1ce35c688b515a438b914a33c558ed036a8e2a4664aca2e1725f85c9a60392fce309fa2ec585a9ce0a5504c71171dabda261761ce43d6b47c45c638e741411750ccf1da39cfb0c728a4b425c4f8af20a31ce311f3ec698ab36c1763ed4319e4545a85051934c5690f15639d370bb0bb23e504559a727253cdb0c617a4f9790ab0b99c63b4828ad2a4bf1a235c6986d8b3a2ea285e9f624e44c8b96a0bb45c3ec8927236c6999e20a2e53709f14f36c9b8d322633c6b98e1c63ec698ab1052eca2a9216a73a769282ecdb1f60892f44288b17217331c3225d97a28e6b8639022cc204651472b4a90bd25c3ec899560ed31c930c72541dc638b9274690ab0ea24cbf16a2944149d9230d72ac8789da2629235cfb0b32ce8b81fd0322e3ecba91f2262cc3a8951022944e8ae15622e5d85696a22cbf10312335c598c6a982b8ef13a12cab9372765ac4b89b0ea51c448952c64145c8c721e18c5e8bf0a191f54c8b9b66885cc9b9763bc418b912a0fa818448a934445cc71392cc2e845c835d42ecad0bb3ec2ecab0b344c528a4a1e14a2bc558811522f44b9132fc8d0d10929a22865f4b99372326d9762466b89295624a4a4b51172fc45c44aea10e5c825c5993a5696228e28e548bd2a2464579232a618e8292910f45c43cd10833ec4b8ab39d1b)))
(br 158
(k 0 0 0x0)
(br 86
(k 9 33 0x24c126549292bd532f4348830e326c46d4714a25451c8d12e4ec22c2f85e8fb2464dc7692d2bc3489b2526d86da662041165e88304d97a3a88112e294469720b936c1dcbd29c25c5505c9b6204949231da29c850bd0691722f4db49412e36c5248d2f42344b93f1267185dcbb14a25cb910217c2a86d94e2324287f0a73bc4d51d45c2e4474278692eca995615235c9f09b126093184bd102598458db2662349285c94e44c4187315621477a0e1b62ac7196a0718bb0e63085d84a0d21e8349721544f91d24c24825ce30921cc8c9392462945d90a2040d2b696a116838949521767685aa4a29cab8829565f82ec7517e254b1021cd70872bc2e9510ea184528308a925c38c9f0aa2acbd0fe2c45989525a3bc428b54bc35c0be2d4871c62cc5586b8ee2544b8d21fc5388120e27c978439624e824c558bd12e8385451d2e436d7f0be47c87883a6a14c4f8ed20a4ec4b427ca94bc2a68397e5c45986d97624a8c85c8bd1524ec2989f14a2349b92f0934a4a28ab0929c85592544c4145a93b27210f22cbf1522f4448399762e4838409b616a36d2911944d4304b20e234af84526629c3f8a196a4fc5985325e36d2334c2e418b27c9d0da172b787daa615e9aa862fc5985f9a60af1cc9c9da0b945c4e8b32ec0424e88b88d2ec8c8b10fe25d450b906123458a4a2464cc4a85c9f644d3709d204176928852ac2863b4810fe21c1a523156474b50fb0ef40c9c86dade22445d1926e2062d4ab0b31622ac9b94a43d2f0b3a8a4d49d9371a6474969512725e495a522521a65c82d52323a414469261d439849272224578348b51842e49b24a4d4588bf41ccf)
(k 9 28 0x5d9a222e5488121e4642fd130e73ec8182ec930d240cbb8813bc2fc971c611324c688811564aca996a0b939c4b0949523448188b12638cc68ae15424c890ab17645c77093254254630e728a4e92f10e22e2bc4387f2725e48c90326e38c8f9b610648c5f90f1f625c4486912a204979ae4147d17e2bc4191d2f220a5c83096a1169d852a5e1ce8c9330933b418c769562be47cdb1730af0ec5d93910229424c9b11a1393b4a908353c5ca061723a85c8aa2ba22c8911d16a274a983e96b2a662cad8b910e4cd5d44c25a9d947093414d125212d5241d53114a28694a2e1566b98e50cbb36c438610ee38c46a0a1565388291220c4ec47d592ba26c34a2a4644ed1311317ea08899ce1766785d92e20a19e5d95e0bf2a46d8aba9239ccc941112464898cf12e5151706d97644c2951b34410538c8f8752323449998e45c6da5e0e311509b43d4333a10e18ca931c44cbf07511a504af14159c5385923e1c64b84b9560ab2948997d0a614a46829541256a38469c6276cd8559410e48d8a394115266c718a091736d6b0cf156348a08e312c59ca18ab39cbb2e422c2e4db0a92acfb13b20a3ecd705ca821ce4d88aa7638c978db1f613e38c40a2e5aa4a55411b2d45497e24a59ca88810961dc4f91f0cf22cab0c21d44484da56254438d10cf1562d48f9550fa204a291b1362a49ba0617e4b8a705a9566b844ccf27414a2742e43486b13a5599e08a688810ee1f44a85793614a4f8a712e2a4fb04e956978a1833c83136494b51565548e89714935c9c9b62525645ac6d8ab1ae53c77a825244ad450db4fc4ad630db1dc44c4193615344d5b0a99494ad330ab19e36c2f8a713e26d030a09594ac9494f21ebb877889a82a189b9432524948793f2b6af82944911a2044f8cf24a43d2f0930ab4a4978cf2261d4318af1741b6548b94144a4bb8af1722345a89ca3a4951b31d07)))))))
(br 128
(br 104
(k 9 37 0x2764e8e725e2fc9183920a29caa897354698a316624d4913e13a15d09aaba554a49231034bc4d8aeb5a4ec2ed0505a26a57af2744575b12566a89abb2292ca96d24e6a4792c421489057a0a4d4518d512a454bd1051c43548d16e2ea4d43c8b34e41aa514b117a184ca9610e22145b939664224a51891645a84686a8db1ce4e44bcb720a16e5985991a25c04845d4340c538bf29460c5328a5740e22c8a19965a8a18b516e25c9b88f33a6d45906a29c2686508a104289850a64295d28a0c816644cb714e114818db1d62ec3890a2743a87a02c94a42aa219e31c498eb08a2345f8b31961d46a8b51fc4dc8293634c17e6a8da19641cbd09d0a415e6aa6a1aa2a84487319631ca296126a354468725241962ecd50bb234828f20a28a1aba25c4d9230cb4bcab87f2066a85d0cb45c791231b650c679951466345e88d41cb683d0892d4c497516e58ab23121b45282c47108a1949ba6a45c42858a924e4469520b336c1fcd504490a0f4c496112f354b70da0e41fc978c717e1149195208539c6a91a0714bcd8a5a1aaa2857c6d9aa5d81366a88d1524e97931234c9a96d0bf0ea7399111248c9697d0721145bb3a11a1764f8b32fa064918bf11239c2283916e21c530e292f2146a99d312524a29614142fc5d8920cb30e5b8ba075354248510aa46c675a924e28c328a511a2dc8297d2f25243e8890ba0e75b5892c42b2528d520a4d4be94928a584cf15907f4f4aa94508a39cb50b31aa1740c252b0e2da679230fa10a4682909214cce86d03f39c3a85528a9c846c6d1760525183d12e1f4b097d14a2c25a89f0712c4584d52f529)
(br 88
(k 9 33 0x5d9b627cab92f20e4748288f15e49c4d8eb11a464548f20318db14a40c2b95b2ae5d9aa1a45188d12a1d43545d156458548af4cc0ee6a97110e1aa8295d1ce27c3f95925e2ac57a2e15d1944b91b20a5f8ac83e8a92625c46a55d2b222ca28bb32c4a50706555d5643b87f24e45c1285109a25c5ac5d0ca4ccd50a922e354bf08b2b44b4aa9452ba248e222ec48554710f423c14ccb15d1f57510507d2ecb309a93133a4148e91b252625170cb1f4aa89511a5b83e88b02a43f8e23544393b0a94a47d22e1b6b68a306913b0f48b11a65822ccb49c4b851cd522e8189f12a22e1b620e46c8b23245c7109d91639c22cdb3324141a54924e08b23c41a5245c32c4913e254d50230e22a4210958713548d8a310332c5b8aa92b2a48c88d0a61a822cdb5b41c48c85f2b4bb05b8db2661f4cb0a60d2ba9660b7196354258e7206ab848ce722c839992fc36206e234cb13e2548191b45c298ca032cdb55ca789f20a254598fa6b93a1aa0e622c57d031031f4354af0721749391d32c22d0515513c4a89f09d3ac2b46d96610e1964588d13e2545f96e1072fc970d51145514513b5bca98548fa5f4838d74542ea0f42295228c348a112a084ce8752e21b63e832d0526e4cc7123a0496253517d5548c999252174568d52b25e8624a916e2fc8e8212361dc9391720e25c578549460d43c9050792b46a94e0ac9aa1aa5d86aa0e36c5992f2da464791465e45b8ad07a624ba99e044ab232c9892d2aa38c9b8ac8bd2aa7389d1c41c87928a5241f57d0714740aa1e4cf1748d84bc738e21e5290a941cb5)
(br 80
(k 9 31 0x1b415a3493d0725e88511a0db2f51723a39c9a9051121b44689510a2cc9885398e35c9695215a1d49d6241a5791890d22c85b8478a71ce2bc598a310a2dd054e44e4146ae88d08e96e554468d25488505496e1743a88529e35d051f44142f5074cc414a513513523a348a72e26984145e912114468a5092654be9332f2275990f217a29c5699d31a5d4c480914a27ce4859156664518af2fa6548e89722e744b889d3543545b95f08b4149787509f4cc31ca70b73ac1f50327648c54d1711a14626a6a95f26623c8e9511362341f4b70349768b9b616e59873a2a23a36813a6a98e474d30518bb0e64749787513e24c8b8971a6368d51125eab20a31aa31c6989322e458bd1664bc564b70bd5744dc090370e42f4691391aa2cc7915a4543099e26a18e2bc4b9b613c9b91d31235c9586d1552f49688d24e16d2fa414bd11a48c2f4cf13a1e4bc8591061aa578839761aa348b5a3a09736c49a362ae7391616d2aa1b4bd25e31c5b9232a42dc4e91d0fe6243987912e24c469270da2a420a9c91d3022aa6a847ada5f4ac97a176418ab0bb214354d715f31c2dc2a5391766986395e538354a719e34c718ad25e2dc9f0ad1350a34e4a710a598214c8aaa6a4c08aa96d57c4e50526e48c468479ce20a5589c8af10a57c46ab217a599272fa1aa698aca3a18e96a662362be554478a715e6d89311a54c9991324615e7389f0da1aa458429665f4548af8db2ec354cf3522fa2acc291b24628a6d95a17627a638cf30ac48bd08f14317a56ada23638d2f0db1732be25c5e96eaca2e9480a51ac3f87131c4f87d2dc55c519ce0e25e9070712525488d9122b4b5)
(br 106
(k 0 0 0x0)
(br 68
(k 9 35 0xc72dcad1530fe429472ea2b28b97d2763129e9b60fa8e95106e2aa3087924e46436d3529422c36ca51c436c2ec3e94a4f838822cb724e4643c93514e184a539c1f44cd950e431c32c852d436c8d07125431c5a92933a4b41c89490a5d4be95d2925484a5552925b4ba8513125744a9590a52b53911748c0770d651c565172a2428b68f2184a53624d4469390da0a42a85292a25c45c8e9352324b4a89390a65695d33c4748f89519e4a449029e45c81ab2639b115a5286123648c148491d625c2a852a6a14c539150da36c10a45cb70b72b4298ca9565149687d0da39d291392542b48d0ad146998ba16e39c9a84923a2543e8292ba33c8a8ea038a5233cdb23a5744a8a916a6b836d290fa32c4a95916a274d30a30bb2a6196568aaa3a15cdb0db4cc2ece70ab15a3688cb2a1766989f11708d18422d4f33c29e234a989d23a634ca97d22e5b4a52aa5486584e976ae89992a14a6ba0a1a622c20e4742b85d0d239c8b0ad53c8b89b1190c61fc4d91e29e97855a662342b49713334c1c4611b408e568af13e474738eb136538c70e72d4574cc97d2a25d422d71097ab25a9892325b8524610a52d42d4ab0a523c474a701c8923e84a4e719e6253911a34ccb0cb2b225e32c8f26e654288690ba5c4568c72fa2dc30a2a2a62b45389ea2e39c838cb13e4bc4a54911a036b4222c2d4e432c5b8fa05a1c89c95d19411e3e88b2522dcc094711a48c9e92f056aba9a8711248a8d88414739a11ae674d7a525b4c0a72aa8d494711754cb889caaa0494152f36a48c9eaea054c7725e2346989218d8914e4cc5a8610ca684b8afa06b0929e9552924cd1d2a4bd)
(br 130
(k 9 31 0x29c598739892ba274428a51566589f38c5d90f26e49c3994315d21c2f52314e1b6838af16624c468e714a27c8f05e94e9782495510a2344a8652dc29d710c48da1ac5b8571262942f4a72e22542ec850f22cc4f9460ca1a42365390a32c5297e11e2f44f8bf2621245b95a0ad17e949711b65744e8c208b554b68210ae0421c645aba2745689f12606322c6114a3885dcdb34239c1f4b723a0145743d0bd2942c89f0a708422d710691845256d2f20fa32c718b72e236c8f96d2ac17a9c95e0212f4b8aaa24627c9f94f23a15cbf0a72cc38d315d454c8383e96e2fc568cb09d29cd302ad891f49a83e93e0d27389aa8e0d221c658ab16e6d83e94624c28ca51552725d452949684294612e214e948ad31c1463e9231261564d89512e23c1a46114e27269834c8f14a11e4986113932c8c89711a5e8272d08fa184989c91260d2d4832d554a4710c71c639c6d8d327c34c6585e9265684b8659ce34cb3051855a0e298452ae27c3881c9962b4528a72fd3305ac979432e22599624c3889f24636c528b6a6a28632cad1352dc55ca1aba23a0db4ec524ab62497832d3b28ed48a516e5c51b08555517)
(br 94
(k 9 29 0xda5b88713e53c4541a48e95a8b97d26eb0851c9996d1a44f8935d445d2f05689307218432a2ea48a504b234584350b3a3a3e88eb4213d59cc5a0e21eae82aeb38d6b88b39461966b91f0691562ba108770d627c9796d1264f44686d0e216e5691e1532fa50cd085db1a4dca4a526544dd711777242dd4711aaa8b0a3225e31ca995512f4649b92913e26e518d4a0e2353503ea362525b89f11a16e9a97511d26ad49711464bc6b90748c554be8918a993f5ac32c9797745c62438b2a20e29d3512f28d6108b22e454ad1432a69982dab08b73629491f11e17f5855511aa784a4716844dc4d589574624569555c44d42c247aa645c389a14644fc23ac4a7aba80fa8d90719628caf92f11a2bcd0afa0fa8e8ba8c25541aa926d8a4832d49047aae4bc538e30c650d8910e0fa518926041b5713422e24d4710714a44d51f1292baaa91939c1c4658bf1361949191b302294468b715a51c2ba739332c248cc0a6a0a41ce9ab1231239d3d0db26a308574c4a6a3e94922a5d539)
(k 8 36 0x8d8d24d4258e32dc5590308a8b89b20e574998a314e08b2342149488d45c8d8432be14c53ae2614a3838b9a5f48c89a95a4e4969752c25b8290ad2723085baf222e2347d0b093545c579562622349aa6611d1176a4c497911e5b939294ae99610623c7390e0a545c9f1ae12f1610a1a52529965248ca2e35ca99071460a40e42945198e196559192922bc7d0ab6741f57527216e5684cd291174749c9532cc31c498b714c1fc8e94e1ce474870c72664f88b93d14f4749d88ba6a35c539390a72b4368a315e2cd890349964584788f8a726a5b91711d41c53c8b8d726227c8c94a14e295391532b45197615a4e44291a574db09a91a28c458a51ae5752311d1574a40b74a48d4e422c8f0b72ba55865aea196b084693e23a568c495f46c8397e2522b4498ab13627c54c8f2e2574998a307d2cc639a618e46c5193728641c478d72fa0d4b5))))))))
(br 104
(br 148
(br 131
(k 9 27 0x5142ecd893a1746585316a2bc2947f25e28c27c5d9471965049783d07212c1464f94a15430a0a20a2484e854a0a1084e49a8a128a524be951176679b111a1f4549891142745d88d0ca1748a9471262dc8f8a11452d4aa8610fa5884f8bb2f419e51c918b72ec176a29d609351c9f93710e49cb593322665830a0a17a2753515212619e658fe1d6c38515551de48c898a932a95895a5e6a8b185c88b19655cc39aa4149193917ab0813e21c5e8b92ec2ecaf14231c514eb09d32cd52da28aa08918af0a12f4438a32ae2d64faee246c3832c831fc44d530d54bc2e55109d2c49cb3a1aa1a6528b113a4d45e91322a3a8fa624329390b758424cd50ba1ac5087504f8b95fc9d14e1aa368529052146ccd30971272865b8a72ec10abf90e0ba4e48f0a313a6784e8b15142142eca914a54c414a30a92746992f19e0a916e588d52ae95852a720ea3686a90e2384b85d08a454538c49621624e85c9636145fccf1a63f83549728a34c5d9152721144b4b16642c42dca932c0fa368892f41745e8932fa5842c8a113a2e49694510a1440fe429612c66248d8b90ba194a52d46c451c8292d24654c58563354978b6a5625ea4939184db)
(br 130
(k 7 18 0x2859d2dca98cf17a2c45552f13346ca4842a8a08546c36c294970872e4468de98eaa8d31623a854b1231211a549472c23686daae10a11a554a932c18e518cb24e1fc2e4db30a514d506cca9354768cf0b710eb084906116e5e82845711a21ca08d5174504cb1625d8354af17616e1466d9521422ec5fb3216e978638aa5145996105a34c9f)
(k 9 29 0xcf27658cc693950c224ed0b22aa2c49da5617ab089182c59d2c633aaaa8617a9c8a116a2a4bc94f19e584b70c49b6a49370b70a924c9c92b1468d850cb7272274126548751428d89f16a428b094a17631cbb95f23422a4189ba563b4cb095a8a57cbc937282584a788d2b22943b539162524aa88a85f4753125ccafa86162a09631524dca79792925644544f8b51525b451ac2075454851154e4a2859196294db25a9785b818e388ce90a8d85ba7221c2dcbd16a36c598cf1964bcfb05b8cb19e2cc5a8bd2824ecfb26a4f49392f29ec492f5549e92329250c5c94f2724dc438cf14e2fc6d89c966256658b517a25897a8e16eab85b8b92ae53c9b8b517e2cc678871962c88a9461f64f9ce35450c5c8468bb13e22a5b8b51725ac8508a942274750a996e528a191b1532fe2bac20fb1a628c4589b2dc5d89d08a5044904f8bb0fa24c8a8c716a508428ea1c43f8a51742ec8704e9766785ba46115544aca5616e2da548cf0bf294698af30a2ec514b922a585390cf282234739392f42a45d96b07a5845785d16a33c528bd32c1ce4f88a96e5145e841a365888d93d2e633251539191272bf94715f2ae2786517a4dc615410832ae5144f8cb17e1f4588bd0e259d89063b066546798d17a27d6113928eac85d85d8b2968b5a561d4d544c1aa4f88995f4e4538d32ae1769e89ea821d45e95125e554958db47c1fc25c2741999f46cab83f95e1b6938c7554768eb1915b49a9150588fb50ca288d2de24ca983ecb715e16e4da3633cb085488d9de6a88d9664cc898eb19314a2d4cb16313d584ed20c4ccb186a86a87a6d8b324644d6b13322a3ecab91b2de3552f11305bafe7d94928e3ac4e9332ae2266a93e1b619e658a70ba21ca089f04d89711e4e9610851244188716164cd51122dc46c185451625e85b82e96223457c9f284514b90b69da21cbe94913627c6d88931a564aa8cb162548b52ed17)))
(br 88
(br 84
(k 8 24 0x22e2ea43c4197d0bb414999372064548f0b74b423d312da092bc94909f16e1b6389461da45ca4a4a11721e7693a20a4dc24d7d32c4bcc4a0e2ea2764bd891894aca49252aa4c51b16d0cb20ac493120e5f43b5591b645c9687389f2746c5552f29a93b08e3294922e4145d8210921443088726a624aa83b88f0771849d1360c29583297511621c3087713445d1f13b02fa1e40c3d09daba41d8d23e2a6aa9751034ac2888722e414711490c24a84aa6229cd5)
(k 9 31 0x4945150f2d43e873176634ce9793122743b4832360a1a0eac84e9065f4a29470ac8e725e36c5aa8a21e9b97d20a6584ea922928d85180a0ed32c9788717a13a7393520a20a8d9370e263420d0749428c46d89174174a386505d3b4ac90531abc86daaa3c811b48cbb20e04f555350db25c5552b10f4bc17ea1a7640c26d0510320aa484187d45c40c8ba4e25e8f8f2254d50951121084487a0db45c91891aaa29c989511594bc738bd2825b433d05352292cc8a526a2b22e83d22a3a87683b4791b6769172da55c298db1de49481a761aa91887a5e13a4bc391252d4206929752dad485da3e0711e4b69f62da8382107aac849282414494768bd1ce0922ed1725e46c3550512a04920c254779763a83c8aa16f4951515922a4b45d0420f42ecb50490cb4945e91543cbaa9231a2742a8b52ea125791490d5414ce9591f646c318db0ba0f42a8e72825d45a88922aaa91e0399465e428c89848d554d49793b24e6a8fb0bb24a8285fa2e1b61c48f08f2248a86a9a91f64d48296b0d52bc538db0ba4bced0bb1463ec5f87f1ce47c9d89b20a44c9899924e455371e4ba93e11b2d4b70790439051f665473af224c8baaa2f4769a90420f49582916e1c4ce87691522e6542e91b20e415250ea30883881a4a24a9797d1ce43c89820e9193b2fad891333c8d8778554af26ca287f12e3ac6d9510974ec26d2f0bb2aa4eca30979051e59507920a388a524e6a839c8f5045644e95f24e1248d8bb09341430892a825b5170d514e2fc4f9591663ac478db5d41463881c49d1de25c8f0f28a8529a9112234ac9412dcb9))
(br 172
(br 130
(k 7 24 0x2252b2e4598224b91663a9792a22fc6389f0aa28469828cb9112144bb2922f41c86a86ab4a074b68552a63ec3f9723a8c697a17a448bc88523436ce714e34c40d250bd2cc2e4c71e450c2c9da1da31c0e5451725b847836a6e5846a8c732c294174bd2c231c6a87a13331c9b92b31a39ca986520e2245c85d8933541128792b32ca9)
(br 139
(k 7 25 0x8791a40cb791f29e6a4978b927610a5288721e3ad251260fb08d4ec979da5b87687591e2e843c4793a0f45b8710aa504226928bb0f248ccf075a4a369a51d444c7585ba82a395504e9770b958c9991f2da5acaa96f0e24692f36c23ce70468871b64e8a92aa13a528451ce1743c96b08d43cb092f32c57c8787506a5242e9752c250c4f8550f25e839d3b25a48c9986594ac684e8ed2c213a5287517a58d35)
(k 9 27 0xcf4bc28d2b059a5e256a09da1b6bf98d13b25e5dcb095b23e4aca989358c5045d0bb2f4aa85747551c25e6da46076a86478af2aa56c959232a22943f91f1de1766386da5e2842e45799e2565e82bc592fe5445e8b5aaa5f9aa2761872a67396f26e27431c9d92b494b094a2765d84e85b9ce5849c9531264dd470a39da4ec5b91a14a2753509f2f414a6789d17a918639251d411a5d811d3b2a42ecb723e1f42dca50b7284274a398e27622c5b97e0ed2ec638b71d45e811d2325647c51d8d2e463539355130ed25e48caa8519b64d4959f61ce17613a819da2725b8af9062262ec6995117e2dc11d3b126a38db25e2064bc5d9f62565a8bd2aa6585a8b915e26c598658b305c94a678d31f621d2f04bc9d33c5d8b327214a7384e4a31762688748c49421d2f1441aa7391e25e48cb708a1463545b88f25e5e8a287d9454bc9b8730f20f26a8bb5442ec468a51ce2a4508450a219e448468aa4e45b8bd4d410a738ba0c71d62be5d8b70a932c274cf13521c978a70a3284a89aa174288895e42dc6a8ea05d9aa5497f2ee39c4f88d25e1545986793a0d34ecc70a92ba9c8b0a920fa152368970d633c3a9491661542cc9d0b431c16e699524484eb321762766a8f228e2dcbf12f2bc1c4354a907d2dd3506d06d494bd3b50f0548db0fa6a84fa1e54c448552a21749c8a506d99e31c698974bca38274bb14623c4295114254c528d328e4387592f2bc3546d8bb32c33cbf0792f4c68275430fa574d51260f44384ea8222447976174528a2a06154778a71f62844e45c95e19e2bc3c9460891e4bd0bb34c4e47d89325622ca948c2a44486da5e14a31ccf1422465e9352dd07)))
(br 196
(k 9 39 0x2751720e36c2e86317a6a88511e4543549295d28a39c4b87d3543548713e4547d92b14541c2fd3b524978c69461266581c94e2cc45c8a9072f41444f90a174790ed2f28293513d2264948192f14e41c5192b10a5b42e8b30954149a91a0951432bc3e8871262345e89714e4c4d51464548285d2822084e8bd0f4108b714a1c436c28e4d97a4bc54caf0cb3b43b4c70950f23a8234a097a4f48b9231ce4bca39531da28cbe88313e31cb705d21451c40d4114e48c8393b20a2f4a50950bb2742f4710ba2dd35224126224bb0752f4958a518e2cc5b88d1aa1b4a109d10514a12b2945d90a11b2bced26a32c890bb3548a8b317e2c81f411e1c9121ccbd05f9450e49d2c21c48388503c946678224bd14417644a6a0e6454be85111a4f49a96e0893b45b9612fa5e49a85510a1089791b08a1449d9071961745b90531c31ca50bf1766aa1e1da4f427a9194a5b4a291f2365cc69847a2a2825e85e91539c3b4a988d0ee47c538b313e3ac698b71ce2955f0b72367d84ac8990a6385294943c40c46a7641c2f48d94508531d2f0529da6d86a8ed36a1d487a6a2853907d17a46cbc96a13d2941132ed2328e2ba498a71b62769a84d58328e8389a98e40c096468b745c36d2b35445c9a88b96e3ec878a320e48c958e70724388788713e2ec8b8c722431c4a917084978368891b639c4292f24a4c49a87d11a2949589f36a82915046c930da1f52307d4bc6d94724a12f27a10822a725d41b55d30a1ccb704521c4e8389aa16e2244a9030b2096164c70fa2fca50528428285b8454d41f54912f07d0832244a98510e31cb70b70fa4142289513e0d4b094a1641cd250872746a8368f21c80853d0c72562ec5b9050fa1c8baa724d48d3b4a9)
(k 9 33 0x40c959550c648c4388d524d51ce27c879b51f644c8a88935216d21e9788d24a354958cb0a721e4e8578f22725d9da1aa838b096e2d42c82069782e50736c9d2a24f45f8af10728c658b739214448d79063a5e4ec518430525141ca7220e8f8214a544c5fc5508d2544e45d1132f409f2e43a939072574a994a14c9b85933a514659ce25ebc8bb28a23caa9725ec938b70522346d4a3a7a5742a89f12e41ce48bd067a06a89490722540749d354126578bd14a5e45d8a31aa1043885923e27c5b9da0b93544a8b70aa1b444892ac64b4c294513e51c9786ab926a45e8cb0d56d4b6842b3a5d51709d16e1449d8bb24636caa84e9ce45c2c94945441c91841af245c168390a21145d99d16e174b550452410e1263ec8a96d4ec8992d6b497895b2228ec091739225e355490a4ac2ca9da059a92769312da4682dd3925e274ec9c92be554a520e27c659520768961125d8795245299909a1643a8d536a12abc8a12a20e45ca0a0a914a152738bd19e4f5d11aa5e42e84f8f24148b99d0e228d35)))))
(br 88
(br 106
(br 84
(k 8 31 0x8b21e06313a5d8a320d593b48d84189a2045e45310f19422d3125e0ca8291d045af24a846c951dc5e49b0952628b86d92526a474bd0bd5d4565290b71b645c8e92b1062f25284e8a61e4aeaaa12a22c2908b97648c1489708a21c8d8e71d60bb23c8b08b12cac88125624c4f8a31da3bc6da9212a15d23a17c899061dc498ed10e5d8a305236cba92b17a1c46114f24a2548fa0e136998bc8950b7474a71330ed43cd70ed1475649a8ef23a35c4086112a4ccbaa0621e4948e93510f106738db15628c56451a62116a488394e35c36d030772928b8949172ba2f29a83b88b4c4554530ca0ca254a701a976ac8b3a561791853313335d7f06b94e4cc8189620644c9a87149ccb)
(br 152
(k 5 22 0x22eaaa868b8951b63bcae8eb2e2348828aa1768d85daf22bc389272a24d45b91f21e0648e8a3)
(br 60
(k 9 35 0x2fc9f0ee2f48295d1de0872ec2b90538c739330bb45c2edd90b99352ed990bd6245687f08b9764b88187732c33aac9b635c678a10cf28c13a4ac65ab222c938bd19e1164b88eb323ac8d90531244c3097d146da8b59474a4a88a52466043b9ad3424d48e90532a3bc139872b61fc711b638c6b8bf25e0e24e9332ae28caeaaa17e4ec8388b25e36c5e87519628d250bf0bf20ea187f07f24a24e8b8ee10326c5f8e711748c9d85f09b38c8388313a35c568db27c25d3309b20445ceb07f24e5e8658bb33c07745c8397611c3a8831ce53c5685d97e46c6d8cb0cb3ac4987f22c1fc9389b28c1465e84d99645c550bf0cf40c519dea488b95916b47441d2914f22e5f82aa6a4cc45cef1172064f8494bb1cebe8ac83fa925e8a19253b445c45d4720e44c8792317a5f45250526a565890d733c564a12bc2064d88b08b20641d2312355c54c4725e0c2408978fe1361fce709315426c3191f32a4ec459b615d1da4d92925e4ec575350aa1fc4f0834cc77827c5d8c625c8d90f27639cbf0cb1164ec5d89b09e67af215a2ba92828d2512620c5f8cf28e8187397644ccc92325243c8e8228bb45c25d4507514aaa89495d18440c929452aa46c9491d21ea8845cdb12633c8794513e7783062ec9f8871d49b0e22ba4b8ad0af3ac25cbd0db1fc36cef0bd2fc0fe4faae176678578db28c1c427c5ad29154a122cb9)
(k 9 28 0x96a2e1c48387d196aa92526a0bb1c54502ec65a5236d075441d4408925f4b885d88f12ebc825c918cb1b6bc97d0ea414939711a44a809e5ba2e33ca10ad077a524b8fe5d4ae82ec4ac6922c574679021dcaf89f41476850cbb12e8ba9220a45c730bb22e2fca38ed49c308918e25f94713b5ec2ed051d64ac558d70fe20a45ccb25a106679332be19e4fa521574a48ba6a19e77826c4589741c4387f23e2fc478ad13e55c8b8951025b8949424e84585c9760bf2ecaf91d25609c228a12f23bc6784e8c627cac9331729498944c0fe1166781e8cf2ec418ef17e1849a93a47c0c85d9724744f8299ae2845ea0603e9ae2ec539351de1243b8831a45b87f13e474898a11721c83a8204419721d4478cb0ee26d4114e0c2508ed0fa102a897124a4d4ae9593120811254928c25a94979312414929852fa7042554914269422c3e8604b909555103564a89352ea5781031fc1d47712411e18c3fa060fe458370db1f44cc4587d41c35d1b1052546551707f0e4695242046b89f12a3b43e9573bc09540c828ef06a1341e89f5243f8221571a42916e4d4310710bf0612dc6794112907d5244b0c61165093a092578949461260c8b92f20e43b4949ae16e4f91d1541023ac8b96e2bc4a89f1ae2fc5e9890a344c678cb0b92ed0f))))
(br 86
(k 9 29 0x8e8cb0974a47d93525a3bd2923252436ca3137494a983728a0a31b6479da1668d8679021760a6679960871f64a4598772ed170db25a5383bc8b9764588288f38c21c5e91712e464eb08b27c7907926622a5145e88aa3232cdb11746c4a8811c63ac4f8ab0c422c6797e0eb36c4f91507933c5f91d25e5c84a87a2dd172924648188f2e24144095723a22e658478963bc3ecd723620a928234cb4bc1765e8d748c33c479292cc32ca709722c7188c9d617a4a45d883a3622c2f8cb07929c17ce30ef20445c9491e1165c85e9d66d84988288b2ecbf05d9b64d4bc89320a2345991d12a1fc5c841cdb33c5388117e5b855cbb19646c4647926e0fe5e9da308919710734a446424c6117e55433d2913e08b52475414184ed1291366d8948a219e4d4928ed0ee41420a658cf21c5f85f93e3c816c17ccf06e22c8c8732043ec751fc124550248fe2acd689724a27c3a8551133b426861012052458830ee19e5d8510f236c710bf1761d43c89a95621c494b899e1ae1dd2320e1752ac67a6626a6d83a867a0a948679f634845d5f28a4ac7d88b20a124bc8bb1b65548396e19e17e4f8db2e49d0cb02785f36c14c9714e07336c718b90aa1fc51905196458519da3c86907a2dc89)
(br 146
(k 9 30 0x26ca31631465b88b33c449490cf51c5aa5644c33d3b0a320a4c45b93e14641897a1e4d43c8a904dd0528c28d150cf6d4968b534e1745c96f2ec4bd450af1b68b85648794620ca391322e7186d90746c44c2745a9c65f854852a32514a38690f22fc5e9ae0bb2ac2ecb73b41243c92f276084b898d13a20ca384e97e36c9992b39c1a93b45f97a5f976819131f64b4998b8a0aa398d25a564e32625487f12e2765188b86250440c9d09f1547385e8ea1ce418528e72cc39c6105d1ce5a84389f2e47784ed1b2dc39d2f11723229c5789b1565f42595108ba86768b323e1525b85da3623e4f85d9724cc738fb20e4bcdb08297652426e6d8a0a2e22e8c8e71034147d93a0a622c228ab2063ec308aa20a4bca316a224cf08ca8617a8290721e46c818bf16a6b91e1ce14945c28c8117a1025aa1e10645871a6263404b2746122aa388195e14140ced076a56b18d988b88b43c578832241c6419522922929591912b2a5050e71051064e8b515e2a4438ab27649ca08ed206bc802722d470e75642593a22e3c8478873b422d3b1590c28182591211e5e8458cf2d438c319520c220a548e32dc1523e88d1121e45e8ed26e2dc67a6a5d8a49071174c46a459a56464bc8fb2062bcdb08294628e23c9d85d33c274db0db2d4274ab17640c5e8af1712a42a53535ccb)
(br 56
(br 196
(k 8 25 0x27c478cf09a9752f4af28e1b645883051a2a5b84f92e1b65482f4fb35c1412f42d4db20645d432ec2dd451191192d4ab0b706933c4d496a524148c8b51da4e8718a92fc2066d84aca32f45f9290a92dc2f54510554428c7691716e1d42a9128d85e84088b08b36c3a98d2e62da8aa524b41a5350cf2825d4448b525a7d8a8a0a20a5447d0bb2a44a4bf41d5943ce322a5d4a896d2562ac38c4b0955c42dd1b28a11a24873a3211e44841a52106a0843c4b2f422e4190f33c20c20c20ccf45c6d89310e458259292a25050504f25676850c8d9067d84589a88d0ee8b92710f3ec5051320616e39d1b103117464ed1172bc839761b650436d071153b48190535ccb)
(br 186
(k 7 16 0x6788f11512d3705e276b78e328a1c64ad0332c20d430a91064141a44b41c20a4e8838c25c86591d09d20c5e8bf6640a9474a99471de514a88ed332d4a3611520a2e52b16a45d190bf2b20979724e99e19e8c8e71da45c41cb727c4648e8ed0bf414d7)
(k 9 29 0x8b8ed1062e4a09052b21524f8284cf067a06454899290a8a3282a8617ad486daaa1b68d86d9da51846c718af28d0f0b91b617a948cf4744649497e08b2fc176a199e43c064a2a3238c8e824a360e32fca905522446c4191d1b63ecb90db4bcb70ed1194bc8789497a11e7d93311b40c28d0511b4745f9ae26e2aa13b39d0f2c640c9a8ab19e05e38c9ba5e4cc41ab22aa6d819eaca869585d8b5286a0854a3a1355551b0db35c8284bd551433524ccb595945cc085d98d6d4b19371ae414664c6a5623689a5222e44c878adb5255d851171432ec7692b0ed35c50c8312b39c3b51b20a8c99613a1544b8ab2b223a4598d25a5b43c9451294d49788e88a92933c4091b12e7d832d850db5642ec9499e25255a9e0cf8c26796e19522c690fb2246a44ad5917a548cc9412a246cd096d28a474b526618532aaa945342544b68a097282a0e11b20c468fb14616e8e88ba3248c15d0510e16e738550f22ac22a578e323a4ec558771762a41e49f2f42dc8905e9b64148b89717e2344e97235c2ec1525ea362365b9410aa18446cb517239c1ce8b8ed2fc17a8da1e1764f87694735c2fc6ba0a26e2f48191321e2e4738bf20a4cd6b23c1b64795915e12c958751d64741522bc8c8e72f48a8ef1b62245a9460f2cc8519721b6308758fe40c4b89d4bc2b6ac8b52ba5154345c9b92b11744ca08af1564cc2f51d07717a3481e91221e176739f622e3c8a19b613a1b6114499432a515054a3a9781f52921e2049994112c474ed0ed1b68188e84c4a921e25a0a2de1b6949ae1355549b93b1352527d94317f53c9688ba8a4c45c5991335445a8ed46c43c20cd5a2e4ccb58af08336c3b4d71314151932d9d)))
(k 9 29 0x11912e27c32c7d89aa0627cdb0454e74a4eb0795e436cbb0e717a8b8658a70ee27c558970d225247a0e0f28e828d350924c48e92d15625a5d9da25a4c45d8951425548391d2d41ce2ec468818966589713e4bc1e9230ea47483ab21960db4a4612dc41c3a92d1061a41126d8fb2321da8193b26a44c55d171c639c0f50f1d66584542047936c9a92d03ca2a6784f9c622a9188ca061967685a87a518418d72524ec5590f22e39cb887507a8d823c4f97a1468a9071c64b84544a88f32c768d70ea5c45e94124e48c45c4b93b0fa24c4a88917d2f44f8691ce504b8a8616a8382d4a336c28cef0734d41e9761591a49682107f4644650f09627c9a8750e6224b70cf0bb13a5b8790ba43c5e85d8bd3ec20c2fc5e9764b49a85d26243d1b14605b99e4e8a923620a5ea561ce5386d91b21e1465e9da22e3b4479474bc20e6d8b30ed41425ccf17e6b84e91710f22e3b4958f201b93a14c4da923485d8fb052235410fb1b69483c94e0e72ec8b0bc8f25048a8450a622aab87da0e294348951124187687a08b22eac92910f2f44a85da0a2c6b68a70834ac6b95265892c48b90a18bd4ac1241da3128b8924188aad619e9784e937414cb0a19330a920ccb46c3b4ed20a554af9a917a28c328a52a666491865a5e46c4935c5088191b5e419620a6b8921f45088341c3b432d0522e1f51903ec492d657c9392d20e4bca92325b88a8659072f4678b72240a935c9589245c5b9190842744197210645c578972d647c819192362f482867a0e5f82a5792b22fc71971172664a095119e1551d032cd70d2a495923a5e48d8e722e22c418b723233c5d04791940c8e8e70b72322f51720e224b509d15208f33d2f20e17e5c8bd1422543488927d75)))))
(br 92
(br 106
(br 48
(k 9 27 0x23aa897d2ea282aa8a0a6645c20a4094e23c102a899523648cc0b6a2a2b08569b628275856a8a2bc5d840ca8aaa5d4554b720e4b4685452c244c1d5b503912625c9fa0a428705a129e494b092d1a42bc1d5051a6475390751c4116a882128a5748b8af2fa3c8cc87786914e1dc40aaa6d44796723e4eca508b88ba1e41c8181c9b654457c5da3acc81c8710aa5745917a1e41088e8d247ca393b4f45489e82d64bc8510221c5eb322b4389a52eeaa92d36a20ab095710f544a393b06930e614b09a122e8e925152575c920a4ec4b88535a409391760b4438650da6544ec828a7053a5e4394f43c2a4630810e448ca509312e4bca793915e0e45da060ad5f533105266294e70a708288e4cd552761949c93d0ee164529074744745699e11620aa1882a66286928be99e5144153968422c9d8eb0ee23c5f8af17657c1c8cf2ba49448c691ce89813928c851647595119e41c4b83d0a31b64188e94a34c5da82bc84b852af25081d5551521c68b85da7a27ac088eaf2294106474af9b54f4a786d34a6750715520ac28584a398127a3a9de2b4998d0a5628e5853903d1062a4568458ea39c998cf18724c4f4b0b028988f836d612721e97a1162aa22c958831ce2fc678bb11e4bc4b9172145ea8225aa88538bb51529)
(br 84
(k 8 23 0x16e878eb5e4a488ea7220c5689b25608e948af17636c4f8630af2924a44bd1f41c0d2949c613e2b43295b0fe4ac8189d89a20c83939053a5240c410e344c57d3d05334c55841820c532344f9032853317910f20a539392266555d0528eb042948ab30215c2ac9f02243c2c2555292ec136aaa3a23a508b3afa0d22345292d3020dc4d11d2048295d0528b84288d14a194a484d11d12c4f8ad21e14243c5b92b13e2acac9294ec9c842a0a5745d9a104a45804522c8baaa2ac5adb136a64497845d1308a2ec44c8b12638d6119146c4750708990ac2845d551b4e6a521174f5811914b4409752ba3886d92f21e44c458af27245d25)
(k 9 28 0xad08b01147145d552b24b48e93323e082538754a41c88ea0e0eaa884695943c25e1d48d40c5197911d15a59c4793b25e43c678eb1a6246838aa8e713e36c3192729c40d1f0aa9464ac8d91d15a998758ad31a1168ea2612e8b90221e14a256554810925b95b23621c9582b257ace558db1c640c8795d10226c7110333c3481b44729c16e5188f28e2944daf220a5091615eaf86d8720750a10830e246c979131d4af1c639c758a64ec34889860c539b61b4ad91b226aa92b2045285795633d330830a743c2ac508b7474970db2ba53c8d8e723a4ec3b9412aa44c108392f247caf90511d40cbb0750692ae136d08a714a5d83895e28eb18abb920422ec3908b41425d1d14313414e4b9022c2da8a11431361b62ec8d92f2bc8e8971d65242ac398bf14a5147194324625cef2c69490f45c46c2068e8949424ec8b2862aa4747191b4cc8faa242815936c26d171065787f2ba2fc258ea1dc5e8d310e0af25e18c73b4215c3f8a3142142a888317e45c9da4a22e4f8a50db12f4948293d14a45c2a8e704f3ac4688513e4088b8738a64b8928d20508a62b44f87310a998af33c0825793b14249814c75252544bb0819b645c2fc81176176678519a62942946936a23a3a9252ba1b6bc93d14716b11a83aa21462bc5d91317e1dc9e96b2524982bc930db13e2ecad91b21e40c93ad62f43f8cf22e2344b5952a22b49295d332388508a313e33c9482d0ea1a53b0718a1102b585094634c3b86911e33c6d9170712ed2322c79)))
(br 130
(br 66
(k 8 22 0x11712523c8f88b17950466d291411842bd2714114a2bc3a8be1252bc4391718c41d3f1073bc1a44694e22e1252ec1b8a72acaa8549ce4742a4b711d20e164928612042a53911743c2acad13314e45c930ab1de298a38bb16e24c8d86928643c2dc7191a1848b2fc4745b8aca7625624d410db54c5687da7216eb08a0a4a45c6552f0ee15727243c3493728a4cc3bb2e45c299ce27e30eca9610d21f65292f0b33ac2955320632a1fc4d8ad2a6584db11724c6553308d1dc21c3b92f126584b190f32a2983f94eaf84cc9b17ea384987596e38c5d8532ae778514a4b4218c499392b22cc2683d464c71230752bc504b3156a19532463ec599762be5b4770bb23c2ed0317e1164987d90345c22d2910743c22d1d0b34bc13cd095a25e22ca09de2c63bca29231665b8839332de5b4958b321e40c568ef25e45cc711712640892844a562dc5690f25ccf)
(k 9 25 0xad204639590e21b6604318974a4108590ea15a564a30818e249856a5e0a609623cbd102998539ce07536c469761025284592f33c1d45e84f95a31a5285d91d28c2b45291a13e28c9302155c2ece71291a6978568d223a2b4810bd46cfb0690ea8b81121092f15ad08810d26d4b097914a9286987d87d91e678c709f20e14cdb1ce28a564a08e709327c639612525b849c8f1272dc4905f8299a65b92e25e8182dcc746c24a3a9612521cc509460a091e45cdb1f624c738a52ec21c948348c72aa7d91711629ce891916e684ad274ad31cfb0715042947da721dc508919d615a8186792e38c5787d97629c19e5291615a9d840d2f45c12f2726995a1a45097a08f51c4bcad2722f49da4a1f61024790e15a23a38a360554a45081e8812c218e9c90f24a2b4a517610e1084528c23c8c8bc9022f43a91d11d6845843908f1242b5250e20e29485d43ed39294408af0a35e44ea826d823a5e94631ce7139052a3abc88f2aa09644871141464574750a54a4475a51295842f5450811545e50f04590256840865114508a093a0ea5f8638930972f4409ce5b8c210214a2728e9494a42485ba1e0e412d250b7061294248452925643c8421a42245e91e0711845908925246834d2b2f24644991b2924a43484391e4e838c49b1a284ba95d15e45c5388d04231c1c48b8971421cc5f84511a29cb713a5242dc63a4a0e21a8469b6204bc93e14327452976089524979a909f6849297916e474169a50690c29c8791292341142505218e4e8772b4a9))
(br 94
(k 9 25 0x25e87a4a554634791128b84504a154678308ea544ad06d94927abe8af11a91891b421492b41e90f12440d7505ba1e3886d9254ac06d0fb454b72665245682145c3ac792a24f84592f4e436ca18fb05799e4f499a4629c638a912e8391b08aaaa2b48c88b27246c25946256256a388b95a2ae8786da7244c5652314646d3b07d82a297a4a879335649c88f22e46c309ce2ee17e15a638d88612dc598eb09f2bd170ae1432b48d91a0e32668b8b31f63aca38d34bc1175b44cd553025f46988b28a569b61f622d071072aa5186787d95a9586d9154e427ce74a425c1525187da36818a4a1e4e43ecac86b44c4e433cfb12e2b4b38bf41c352818a8a2622ca4836a1e5655504094e5ecaf8cf17e25c698710a741d150612725984b92f45c48c8389da2e4bc878a70d34e42c2538d328e25d1507509643c5789f1162344492b15a544b39a532a454899553ecb747427c308a314a1124e433cfb2524f4598acaae524a88bf2aa27d1d08c896a184b9ce1ce9292f0b695d1844f8af11a3a88ea2e2ea45c5506d23d41)
(br 115
(k 7 21 0x1029293b14131c7d8cf28e48c494b51274ac3491d15146c4948d44c1f620cc70a54e54116b474af89713a2823687d9668992b13e2acb70a518e8c8a725e0a723c17e8daaa4751706390a5d847889a3a87823c97a2e504db)
(br 109
(k 9 24 0xa088b841c91a826790a284504b313e10a3a8a09a65542a4979171071d48f09294a518275411a61d4fb11e38c50979266929372a63ec548d313e4ac9c8a331c2944ac9ca5e8f88b840917294a3a7613a3ecce9751363acaa8af1a6176638a32764e491a2a1252722c88327619e8b8838ea27cb715a16a6fc2b45258127a50c5b94525a555530b34bc2949e92d28a428958c63028f85988b27247c302a19514ac519555041a44086325e5144286b1812b4504205532721a497a862a64bc499431d46051f25a554fb020cc741cce89c9a616ab095512b47c2d49f11514a10242869ae647c969551461acfb09f22a3a8838228d21d4ad66c41c528af14e47c4f88391e53cc08a30ea5d856a2e4cd29095a822828b87546410663a363362c255431d391a622cad0c712434ca7072564318458839f65b85ba8220e15a2dca398e2cc5388195e4286987da0e5184297619e9985ba2e22e2ec9b863a068d818c41d151072a49d903266698ad2051d)
(k 9 28 0x7d8ab95f102a08eb23251c9d844d292fc286a9a3628297826cfb25e4ec918971162367594a17e5686d21e2368e8ac9793526345f91530e14ab193725a54445d472be10a1de1de428af0a634c9782052f3ec0ee46a925e541142495071075849d841ca397f13624a5da8247842a1e1071de31c5993b232455410af28e8b96e14a0c2978bb27a9c8ad09315a1c5152fe4dca496d0a1a2ab092f25a44cfb0d35ac31d390fb081215411de15a15a9c897276998428711022dc8b0ef11625a7d94a12f3ed172ae0852dc9c9660d24e4a09530ad3ec2b48d0fb454599172ed290bb11614a2dcae9492d64bc8a94711744c8c85d88b0c28389f0a50c247a8224a4bc69902116b080c29794a4549e9251769c85290f26e584509234ec568ea18e0ef504b70ee27c458a085913e4ac508fb0fb2343bc9b98e11669853cfb2b5070a54bc5044596625e8b88192e22699a3a6784e411a1a47117e24c3ec0aa4595e4284096a23d070d32dc16a83a264644a51708d22e9281768391710711c9290a16a478b71a6464a533c8d841952558a3))))))
(br 160
(k 0 0 0x0)
(br 84
(br 106
(br 99
(k 8 21 0x41c4192b0ee4bd791264ac4e50510713a538a625e22820c9310227461097859c934cc8389f5e51d17a31229d3d125049af227230a0a9d84989994227c27c5f09259c9d8a54a4494ab06120a2f48709ca0a5b8e712526e2949d86116724cc89872e623a7798910e2dca9a2626a19653851a3614e5d9131ce878af8e70a708a1945b9064d45691d13e18423c6591315a2ae4e8ab0a14b41843723e29c5e9494a432c5ea1e8b88b9763ad8310f4ec47d3313b24c5185315623e8186daae27a4d89d90f56c47d370870834ec388632d64cc9b92f2b64a44d8ab34c4ec419de25a51c559292369588b94e47446d6717935ced)
(br 101
(k 8 25 0x1310aaa5e56ca493b26e51cad1761fc4d45e53b0bd9ce24ca70bb57cc592f2ce0ee22cad0412f50f0730ee2c849a0e12f29c14f554a743c8398b5ac24e9d91e1052dd430aa94e2dc479b62dc97af2624da93527649c5187713620ca48a517a6349e90749415a8290714e5782764983f92e4ac9f9352b44188f15e9984e5792ac0b22942f9162ecaf8ad2762bc5592544c25c2acaf11e81829c23429cb743c6db12204528a1a52102568ab23a2863085694914a2525d93527a4fc5e87721e2055545c4bc8788e8a736cd7)
(br 93
(k 9 37 0x22c625031ce2d68e97123e1ae2c227ca732a24c29ce723a878292aa272988478d711f4ec41c7188f1b62ac41c9d96b1b64744394e26a818b9a3e21e29c53cb71562d68194313657c8f84f08d14d1b13b0e4515e414ebca0a1064ec82a4a116584ce93530a2b48f9392e214eaa8b58b2948414b0a5216e9888d843a6a12ab588390f51c1c843c830d2254ca88f2521164ed052dc21d1d04194e53c469cebc846a462f236d03083a525e84594a1ae498c211a20a23ca712a35c81845a7a2d65e84f956116a784f87220a92893524234538ab2a639ca492323a51c829290a723d590214a7414469290ee0e46d9472461348e94f0a741ca18591461949e87914f24a418ab1ae2944a893206208b892523e684148a79255648d9312ba20e40c918e723a4c53d0e7554308e210f22c9489a89d2b44d88f24627c8f843abe475131af1a31065386244b4878395848291e494939c631ad09351364fc2e24789f2c6475292b62528984f50f18320c7389aa4641494a862e2308beb3a13a4a4b888f206aa8a4a6231257d1f45c25427a4aa1e226bf92709aa265ecb792723648d5d2e2584739730321344f89aa5aa18aca525ac2c2aea725f421c57a4ac1823c55a8e5ac50c89b3e49c9191b10f6249481448f4e407ea1ab612a9e86995a23860c4fa26c594913524a56cce891b128b88b8bea464d91d05f1252864795b15e81821c46923252478ad29226d3701b44f1a649c46a2628c8e90f20618d670ad0da2349e8850e70ab44c8b8b720c4f48b92a27a818a18521a64d8a30af46c8eb5e21e0a24ec8b8b71568982f8c491e81aae13e11e8b94e04ed0f27e419392aea18a722e4a45694923a10e8193713e20841a5612b24c439ae0aea86294e496758458513184ed)
(k 9 32 0x20e3b48d93d049a2641844c8345c1c44f88122c988b88a755414c8993a27647444c8b184b713616e066418960479da4ed131164dc979231c65543b89b09a16e53931266ac80a720cb19b624c7596e14e6993b1563b45fc8b93e28c10634c2785f11ea78eb2d658c5e84593e45d1309f4cc4749b4a41264190724e4bc989231de4dcaa9430593ac3b8e326629c4d8db0965782891d52422e22e419b634c2991307322e2f43b85f22cad8235134ec11720ec495527e4bc3093b2dceb07126c98814e71b1aa48a32b436c5b85ba2620e699251294cc61c9493d3b429d4926295834a2657c3891f1421d65388f03ac459da4d56123e126a1a762f2838bd2ae1da20875946294b70ed27c978978ad2be4f4418a71da928698c29064dc2f8ef0ee2589e8bd12e1dc5689d0a73b42588f0bd27c98b1211629ce705e8ed3acaf0309164ec768ef48c3b41d65b94e16e5785ea4616e9287715a4bd1b05ba7695877a2e31271a1e1073ac5592535c38c6b9552668183f87314a20c768a30be1dc43c9e91f11e20c8d84d26e4ac9490e1da56823d6112c2dd2f0b72267385393e14e71815c3996e5589b1b635c38d0307312a47c6b8830be38c4d8a126a1dc818790da29caf11d1424f5331351da92a720a70b712c478c2564c689d2561c43b84592a40c43ce30be27c2f23088131a1dc4b89f10e6249295a13a5586905b95a5789b05b94e256ac8ab13e948398ad1025749c8590f21c41b4950d22ac3b89b34c474309752ba23d3322e52505))))
(br 118
(br 91
(k 8 27 0x21e1162b41cc930fb3ac5faa639c54d2b0eb5dc3ed2f0eb25651c9f2f446ca316a2264ac5ccbb0bd454bc97d25e26a2ed0513d2d496a522cc2265d92b2ac4183588306929cbc9191ce3ec8f89f1661f64792f2a62d4db11323e45c9a93b1563ec9591b1264bc9d0b797e5d42fd611135658501fd132fd1d10f11a57c16150d3527443d3b0a1a76be93920a2725849ea521613eca38db2ea4e4a78a7a321f6958358ae2cc8f9052529789ca3a2acd308fa721664144e52b4bc51c8326a4b4b08a1a2e22e4ad1b1172565d8959153bc9e823cbb0e614c8c92527a15c359af1de276698bd1391052cd2b13b47c57a1e21e4551d13567c9c8ab0d614c598e708c1c89aa5a234be97510f4f45188b97a34c9d835a2a2529591f11b61446d1d11b22eab80cd174944e5053ecc7)
(br 81
(k 8 21 0x56a862cc4385a93e15a2052b1064744a53911d25c929a61cc2f4ab09f0fb2a6479761761766da3621e4bca19ce11e286a992f23227c8d9ae1532366b92a08f2ec97a0610f13e54c5d8c613e2f8830a50571e42d15a14e1c45ea7207d2f4408319264949c8ad1062381c4850be286398408f24e4148ad08e0e65e89314c206978930beb081f49f24a2b44988d0824bc8e84190215c3c8861ac352ba846a921121e9352ba1c4d0839d714e44152909b2f423cad12630824c730d620c2f92a0a61cc3588d12a35c31956638918a188d43c4a8919562465294f2ae49c9981c5232764b5030ab0e28282b90220a928ba8c22fe568829ce5f8ae9612b22944992d2664f4ab87f29e2cc5593b1232347392b23a46d13)
(k 9 30 0x7111a27ca99032722ac4185fc2bd1d25e29d031ce27c5fd1523215928e5757f11a1ac59a0a4ec3ec53d1d2868b85588725418c2f8ef29e2cc4193b0ae1f68d97612650ca39532761cc4f8929f6878819c10be1568291724a5249f9591254bc4731c40c8992727a4ecb08ab9565f85d8fb28651c8f92b2264152908b8e707f24c6d8830420fe558a72326388b2d421e3ec9d92b4949788b14e12543cb31b64745a9020af48c5995f13e4545f947292464979ae11a13e5594214e45c8e92b0fe4a47d8971364bc5787d89a8349f61fc3ed1f0b222e3593e1d65e98e25e1f62fc9f35c3ecb50c74ec2fd230432cc10a4697617625c3f8b313e2bc5a9260e6051234c72264a44908291750c9489b15e55c9793b10e1445d8611664e82ea4688331c6b8b546c2f4438a3857a0a2528a93b14e10e41882a3245c8e857a362f42bc4fa5e638579260be29c5797612f2f4a79352a646cd70872ccdb2b44944986d90e46c878d70db62436c6988b0e25649693d23e15d2912311a55c829190ae8b86993e2769784f8c60d6408a52261a61a63ec9184b27c8d87f08e13e5d90512f40ca984f9161ac9d85d95311b5dc3192f36c3ec9715313e21c9794e1b65842ecad45c144af16117635c258530fe18c8986b14e45c578db15a4997a1b6494eb12f12325e6d88b16a46cb3106b996727a50cbe93735e464759952c22048a9171172ec4d8d717a11a5689788b92f0e205c3fa86564ca93d11746ca788ba3247c829b617a4f4a495914a7d88b89325e5650f1030db4bc9c84b27c5241768b93e206978eb2364cc51d051474e411a3195e11c45c438c20432353b1754f5250931ae3ec43ca513e1f692a5a638918a997a3bc4a8a51363ac318b511535c3f88116613e69956055a4aa38aba2e3ac9d9532464a4bf07da3636c4d8a71562d44f8bd39c8f)))
(br 109
(br 94
(k 8 23 0x2565b8cb28622c4d48d2b4558958fe11d1fc7d1c949429d2f09b2842528a91e25209c43a0e12b4a41cc8f28c38c53c7d89e23a3f8a30b74bc53c3f9420b741cb087f15a3088f24a1e8928fb20a8f85084b10523e56933105312ba856aba23a3e88f2c24945aa3611f455191c915f5d48a89b94716a4e55524a464478475152664649aac22aa3f95940c6a423d4928e50c5842b5490ae4d5890568e632d4f0fe47c4bd190ab996ac82b51d6847252545c4744a5554f415a8b85327222e38d1b11527657c2351f49440c5712329c7391d08f23a9b89c9254ac38cb51732bea789307125214e8e92341c11e439465d825e38a0e2d44b893232116658a70e609e4bcfb2661968188a97f23c454af115494d7)
(br 130
(k 8 22 0x4747d1ce574c71462844792508d1a65698d1292cc474c6857a5249423a57a7224e2f82112912662c9b84287222c5e48d15ea78bcade0feaf84995a23ccb07d11e164cb2de5647791f11e4a49f9351022b4ae96e24c4385295e448639190d2624ac97b1562cc2928e86d5e4c6aee0539969588f9a63bc4793a2362525687d11b47446caf2ba28e4e98d116224a1aa610a23c2dd2923225c998929c62bc4493e11e29c928b31420ae22c8d23218c274ab09d11e4e49f12613a14e428b33420b4498b70a24e55d04788d1f494824a721444983e8c218c391252362ac739a145c2344f8a724a4485092928c47c638ab28e4c49b892a56116d098d08545c94907294bb)
(k 9 25 0x13e4d41a4bb0a114e20431c308d2838e70a2214529062dc5f41cc724e28cc089711647c9f05fc9f29e839764cd290492342952515e2cc4a42dc9189a91a554bb29239c97a2e0ab45c979150b52aa4bc458a726a2041a51726694996053a5258431d3713651c8f95d1a43eca50fb26a6593b2d6494998af1665c539045cb199514a4ad892aa4e45189caa69497715e2cc22e53cb98a32e2c49772a65d88d2464ec97a3625a4d44a44b4811460e67d93b4bc31d530fb21cbb89f0c71968a8af1172cc22a2a69a8d246cc09251165dc2997656816a31c408a311ec492f41c9987d9262522d48a95620e495470fb2722b45192514a4f88aae222a9d834a4620ebb8af1666b89c93513a4f4a98530c213e2153328e5c48a88b14e45c5a89a90634c2949297648c56a0625e25c9c841cb729c6044b87d27c1cca30fe3bc10e7d897396a783fa0616a2885a8e211a53c819762bc40c7d83896a5282384d96a6043e86394a428838ad35c2529f9372ae4ec7d89b1121fc428af14635c8b2661de5fcb593325e2bd1b0d32cc16e8d8c745c4bc206558924a49b85aa562bc19883a360feb88b70a74542929493d16e26c9393526651d171074fc454a7a7665a3a22e4d519)))
(br 115
(k 9 24 0x46cb715d4158912920a4d443cb710f1d64784d4a748c95a7222a21e5b91b23a4d417e518398a72dc4984e8b282ad620a1c43ea3227238c8911e3ac4e95313628d0512648c419195d44e48d88b1064284288d94627d330852bc14c2dce315607d4745e431a525744d8a517a27cbf14f2bd1311b11e7d84e50517a3ec878930b72ec2dcaf10a4cd4301945fa7a224948e22264288f2d423d1711b11d2521ea5e23a0c2455392cc236215291265745289f29e5640ee8da3a5aca3855c810a31f62dd1b25616ea3840aba1f64fa2622a1fcbd05f9462365b89c93e272a7a0a16e28c4f8930b751c9a8890811844a85109f2f42dd1514c4747d89f2d42149c9154640fb46c5aa525ac8c89ca0a2f44d91e20a2722c8931022f49a89b23a27299a5e27626c478408b516e20cb891d1264d51b27a18438a1e14346d1731c0a76247d82dcc704b46d1d09716e1e8a392f18c2948e842312c189d85e14a2c8c4a2e1374759d0a51f653ca387d2ac4746251720c2dd291891f645c41a862483ec6922e22e2585b90222e51c4785f294a188b90622e5d8459172362d4538e30a72350f1174641a47da2a24e11a4e89594a11a948959560731f49991210298a0a42846c9e90f2d623c8294314a429260a18fb6241e81f50f33a3ec5d896249192f40592345ea1e1fc989134d4114294d496a11e3e88b26a0fa4d49d13129e8a83ea0a2e2308958bb4a48c81fc5fa3a9982589316e2eca19f622e27a528279f6454831c414e14eae94f24e4ac99a0a38c2244797a286ac87189a1169b8308bb2767d93d22a31a454daa3a14725657d4f26620c24cfb10a4f5290832524dc414e326a26caf9192ac0a45545e5471640a55905e21eae88e8c238d134e4cb)
(br 130
(k 9 28 0x2cc2749489712f1f45188b23e3bc3ecaf2ac5381465d83e8cb20e28d2b07e13c5781152b4cc1f51d2ac32c611533ec5398e1568b92304bca51f62844a86928e6388d12645c538af21c1252ecab23c08641c274ab31c9f054cbb1164cc478cb1794e44949f2ac1252acbb1968b8610bb5b4698a72fc21431d071766343528b9964e451a1e2b42d631c9d1163ec9182ca720c2bc8190458c2cf81fc6110e568958c6a5e948bc92913ac28948529961e846cbd99687833ed08c22ac451170c2274539760fb2749c86128e4a57712f09d2b4469020fb12622d392aa51c918bb27e45c53a3a15d4acaa8450bb1841f53921e4745687108d2041ac254a311e4a4568931021ccc734c474948ad12515a45c698e3234bf12512538c9796f25255c838bb15e09d1f4c723a4e48b8a327cb71390593ecae90f2b222c24c4bcab08d1fc5688b0ad29c12caf14945c478528c691a8799607d4bd770478a311624c2896e524ae8ab2ee5d853a461c62ac3b88121c1c44093e54c890ad1551c45b8393120847d8a506a3ec538b716d4d4a39b534a6343b8292b41c5a923226a142084d491929253a720e42ec7d32a0a129d8915545c6d30211d2b4252fa1b10711b43e9c1302524b6a5232c1297d07167487ab204fb6ab88390a2204be836ab2928b6812cbd9c9644d091d0aeaa87705236ad48b6b124640854911d564288438820e44e4650ad2044e4a50ad49422424c7116e2949f18d1a43d03095a2dc3e85ba4a0f4528250422042b232d2b1252b44b13954c32c3925e0b70ab32c89236554508ad18e28d1d2921a57504793e1c4639372a613ec68490bb13e8788104f96e258c69750ae1284bcb70e42dd1b08a28c65869574bd)
(k 9 28 0x3d0a51391121e87d2dc3989b0a307a6381e9964cc32c930499963ecab84d946258538fb48c3ec1ad2f22a2d43e9560d22dc5387712926c8183f896b083587d1565f87d88daaa26c4989caa6524555072c24dc1f49d946236918ab2ec1265b81843e8e25d89b17e5245393325e578978a383889353d0735c28c7d8bf0e64cc4b86b18e29c5b93e16d29c9d8a4a9e0e69c92914226e7d84bd1528e52445ac222a4f8c71a14d49995a21e2aeac84eb120c744c55c899961291643184b0c25989347427444b061554a49a8beb121f64e975189574ad087a3a2fc5693f0a24bc468fb24638c4194e1f64a4a1a2a27e2742758911245497ac608d2e61022349f9232ded4aae1945298d22acd844cbf06254320cc18ab13a24c17d1332c9182d4832ea718899d623a8aa8e25205a5691d35249c53aa63120b9b12658a515a44d1d1144545f86324622c31ca50eb4a49f09d13e1969aa321064543ed1d0428ad234cb08a196528a193e1962952523229cbb13d25e31c11a9a89a8931f68e847a764fc4552f0fb43c8c96e1592ec8ea8e17e1c45b95d26a1c68789311e1267d847471554206258bb5840f45f956464cb09b0d622c7589324640c5593d28e2ec27a5da3632c8cafa13e21c4087f14224c448bf09f23c4d85711a5dc1c4b089b4bc23d4908d2528d847889464baa8608a91ed494304218443d3d10f4d450c38d0f32c0da9a8e208138c3d08f40c4f51349435ab68aaae6204da9d93920a4448da13ed893321ece82dc8d89b4a591143236d08c4a92234d482dc6d3128e9a524a5f46857509f11e5844d933292ae8ae89f16e454d484992905297b1a464ad2f517))))))
(br 148
(br 131
(k 8 24 0x7d8ab03e90a54c9e9350c26a830926454c705b98e3ec9d12e2ec3ec8b10e51c31cd715a20a16e5d85d89353c538639aa1aa8987d91f11e5197d2665e87782b45bb3a5549a97d28a5e9a614627d231390bb53cc48ad16e1760e4c483fa561765e8ad25a23c2b4d312627431c9c96e22a214813ec2acd513328c8999e256624454ad04a4749187d0b74b48d89b2aa5a8a707a5e8a99ae26ca18592f220c184ad13e29e2a28d9761365585590a08e98e3e89b0a728cb70ad0a71465b93a09394e2b46baa650cbe8bb2f2d18638a994eca824ca713a164568d717627c29ca18ad1a66aac628e2b46b89f12e2a28d893976214b50a996a6785a8cf13e9187798726e414388a32aa33cca95927a4e4a18ad4ac54c54c6923a4b49a8a9a7a1cc50cb78ab4e434d5907f1ae518af8b513d54c853ecdb)
(k 9 28 0x11b1ae4fca396b2462b52733d2b2c20cf54d230ed27c2f51b0fa29431ce71164cd431c55649a92d27a1452149693512648d890d319e8e8af97d2560da4ccad28a624578c719e21496a5e2c234c91aaa36c6a85e89798e3095a22c2b4ab16a16a234bb13318ebb8568a296ea985b8bb1642b8578ad1d64f86382bd432ec8a92d0b756427d671567d83a8ad15f2345585721412e36c4f9762bcb888d10a4bced0469151763accd933102638a52ee418c48b18bb3ec4d52333c29e979574741c65ccc71d6554bd93524e57c918fb1da33c2f431c4196e715434f412f1745993f2a64cc4995926a6391d39c1551d4214832dc8e8ab2ce28649c8e9361e4718b792713e2acad14e18e5e8cf3551711516a5b473a5e17d4f11550c53ccf15e164454831761f6638ef1164cc9e92d26a35c6d8d528c23a978ad19e9b86384ad151de27c5195931a0b4b08a726a5b93d2aa34c4dd1d2d622c998a51aa25e5ea721f65543ed2f12f39c758a31173b49d92b27249c6b8d347c4e43ac58d430da5b92b2362b29988b1de16e4784ad4f28e4544d96f55c4989f11d2d4af96b14a58450d170b32ae568769760da0ab8daa79172dc474a32de1da478309ce1765a856a3e16e2d49f11b1ce3c83e9434542b451a725e8a18ed1ce91831cfb1364ec624690b74e4a38a31394cc15ac496a0fb31c9f14f45c0ad4542b8a196ea99331a627d610fb2ac1a49c94f0b62ad6b1ce4749599e1d639cbc8e312628c5e82dca31162bc7585953c31d3308d27c184ad0b72749183099e2f26987784d95e7684fa4e16e1de6393d1164cc569351a62f4939566aa2609c97a5691b13a2dc4288b08b15a2c89cab235421c4688b1aa5787d14e17a4f86b9433ac184538ea0ea5b49789b1611f4a288b0b227c4ccad1f64d455453cfb2dcc711b06b97a2144792713e2cc3ea862867785ea722d6aa8c70ed4dc4748b2ed05))
(br 172
(k 9 29 0x10522e23c4d8479121e426c6902fa0677857a263ac978b30cf4ac5390f10214336c2150513a44cc749416642a2a48c9a91d04488f2ec6387102b8c74147510210536c450ab1a43ed2f0bb18e8e86d94e4550706793328e20450cc72561769d92f08543cbda4a4749a9ce08f4943c96a2764dc878ab16a2945993926a474d315d0fe2ecba8a726622c3b88d12e1768b85d93733c8292312320a36d0706a39c388478aa3ac7188a98e22a1d5390792d49a97a16622c228fb0e638c4987d1020ea214c703d18e2ec9d0c729c25cd322a19e224ed0812d40ea36c7924622c9288a9ce1166790516a3b41e97a5184388799e36c17621e698da26a598d2226a885d872117275150bb41c91855a3a19e4286da7238c33c551ce14f4e44e95d24a638474692d436c679152040ea1fc398812724743888e8920e4690ed6347184b8aa31c519512f41765a8db15641cc686daa229c698492722f4a50ed1f627c228730fb31c578970a61f4538bd41429c408fb13e27445c8e95731c21452a2634c23c699da22e3b4b507da3a8a81ccbb1da0bc25c8f16a1fc8e87513e5f4718c72f4892dc13a5b8408db0c71e4531a625c36c690c71f45e8c6aa229434c819160b23b4578bd2ac6353910f29cd5)
(k 9 29 0x4d8730bd34c8384799e234248a501c91e3c92d14615433c9d0bd2d42f51d06991e6b89e9252a25785f51b25e494ae97114a2744698e13a15436caf09d31c5283697a46c6ba6a05595e2cc1e4a198e6784485788931c3ecb7166206699b604f90a639ce18e4783bcb722a5843991b1022cced017c591e44d89d2ae58431d1d20e46c1e4a524a5c45b96abc8174b73b4498eb0e638c2a88d14e4d58909a97a6985ba0e2942dd1d0d32ac43c8b11b0f25a8d70274ad15646cae9151ce23d7931c599610920ad31d050e23480725293d19e41c9ab1223c4983e94628620a8d8cf0ad1514750705d2f420a4fa4a28627a18e9296e274aa9ce11746c67851d1d41c46d056a42f48e89234c24a6250523412b2da39c93a0ac4b320460fb13cb714616e538d307d2f42b5570622743c8390929a91206da36c48ad1267697618e0e4d504f44cd1d31c7f07216e8285d02c98e398a70c722c5586391e62436c414fb03496e4689f29e18e7389291e0c25e91d0d76340da4d46929c3ec7d061036912479160b724a5ea7a16e1c9761b633c2b8d708a1fc2e88f27a1882246d19e31c9e8870ea29450d350fa41caf0828c23882ac4799e24c998fb14e27a63853b1a3ac184d71a61f45e94613516e679070fa3ac4f8a71c646c2e2639ce35c558b897a6244787a0368b71845385b88f36c1c9890fa22c6917a1c45798d11228c4900ecaf33c698bd0922a86149295f25e5d4b695d1051142ed530496344389f11a51c678250eac4822571514b089288b6d424e1d45ba0a40c899b50c233cb30e74f4850ab06dae22bc3a96e33c818ad1a622c9e9331051a4474bd31a6a8124a28691a64d57915a3545e85d8ea6d4308429660fb6253d1e439c3c8c710a2bc6785593710a28cfb45539)))))))))))
(br 138
(br 100
(br 131
(br 118
(k 8 29 0x4ac708c497616e97897a722bc4e51d15aa886898e1c12a4bc98212f31c9b91d2a6aa84b8792c4475810819c242c558a10e24745888f5643452d0ba97249c9b895aa624e25685a762561fc930b15644dc8727233c544a993b26e43c54a3aa488191d47c3eca997d2063ac438930e64dc122939491ae51cab1764e44ed1d25e1229f85591f55c5bd2d11f0b74ec40d2f15e15675896a92276a993f26e63a822762a66390b24e4dc5e91f2aa57495a36a99472ae4fcd49412da184ca9850ea2ac344b917a6043c8c0902234be97b34238450850a5614256875881085344a9aa22da4ac992b211a1964c8ad52529)
(br 125
(k 8 29 0x9b95130253c9f88f10a4f4ac93916e2865d8b38a90b74ac2c4688ad1526d8b3a9e26e658bd0bb23c1fd3f4a4ab89117512716e56cb193b12a1dd6711e52c28d5d27e55d4121e2be2526dade2a5672b64f4a594f2ae43c508952f6214ae8bd27e244858b7a926b8af9d615f4a4bd8689414fcba95b2ae52cae93d0a9524c18a1a6e244c715e0c7156948db27243c488eb28254553063aca5f4c49592ea55c6d8b10bb5444a8bd10252cae93d0995244894133c19d5452951c0cea098217a28430433c4f93b31d5315e4acd88b116f276a8827ca3162244549b618e87a3a25223a5b95128e4dc4a52b27a5751b13928e2045897d1b6554a086d8cf4ed0314124e4aca88811724ed1f)
(k 9 26 0x9782e50b16e51847ca32f440c9711e206a481fc850bd2042e89711a6d93f04b9b65888199610b25e30465a821d68e98b12f4dc8d8a09561b69c850c549b6708a10e12362ac5496e06d9563685490a4bc40d5330247440cbf0934fc36c8d182182658a115a2dd790e12bc40cae89595636c4799e2922ce6d8b72f65645793f09f6043c8a92da4ad290cb12f36c2dd3b1c219667854a521d6508951033056b12f17a18c2588199646c524eb53c99048972a889789c90140caf94911f26e31c55a760d694855b461c2ca894a7e2762dc8316315640ca11461c2236608bf16ea988e87f2361c29392f0e1236548b711b32c608819424a5791552a63854f054aa65ac5b86da7e24ca794915649c8d91e1c24bca4aba14931c4c8cb16e544564971762a423cc10a32c44a4a142ca71fcb94bc508b114e33c5b8af06daa2819131962ec0ae97a724045486d9011525549f9471264e4b38b70c620c8f0e61c26386db2a0519726d89f16e31c5da3e0b136c4ba3625e969810a985da8229c9796e0ae4982b9520ba3880a96b493214451c533c14c871511d4204bd09c88a46c54d6d17a1d49f8972fa4ac9916725ed8844ca30b936c5385046d2bc5d8cb5941541c43f8ba2645483fb624bc9f0a32c5290992ea2ec638911522ee7145d89719642939282a4827d410ea52c49947286286554a0a762dc2ec8d9d64fc4297d0b94ac9792d0a325e3ac3989308a61ca59372ca5f43a92b31c2eca115504196ece94911e4dc5f8b93621c453a520cf13e29cdb1961464a4bf16e4c8284552c42a25f8db1261d44f8a119e264e1042975524a942cd1)))
(br 141
(br 118
(k 9 26 0x1c24ecaf98f0b8aa649d4f3324dcad84ec9b9a221c93aaa2cc2de47a4647448c48cd12aa2f4c79712264dc9395e0fe95832ca888d1ae4dcc193b10e9c8e14bc4ac9bb522a22cc978eb17a25c409675145d4a79d1286684a29770fe57c569b11822343459531259495b0a19626e9795328617c9d923216819171512762acaf8a5ae24e44b8a593b28663863a3a0fe818d6aca08f2cd2f12f2bc4752b0aab928b842ce4ae20d157d895153113954c9896e5146b8cb28e2049d8ab24621c7385f4c745c53c971514bc2a2be84ba8a50d2b05f17a898af94324e31c4bd512621241ce4bc5d16625c5c9533449caaa11a0d15449c8c72145e9762563c851d5525665c3c91d25e234c789910a38459c898e15e4939952fa54a521d62fe286a9863a761b5310ad57c4c4608294bc11ea194f5d4cc98924651c4caba2e252c9b88f2562f4a38958eb4e442ca915e48c2f5294644ec9c8fb2262bc6b887166464709033022a6b88ab24e50d1f)
(br 125
(k 7 20 0x932bc4e48babe574519034c44e4e70a917c45c60857c7f2a49ea9231257cd105dabe2a65b95d17a5dc8b95732e91863a6e07593d6248e88745c91a4e29222e91a860a1a62574a2b122dcbc9272965949c93723c40c5b94311e48c5e8d122e4f49592729ea3854cb31a240d5115e6893116251c3455515f0c754c58947196b88a714518e95875aa21ce518af9561513448f0af2a25e8b39532cc3452316328a50d1707f49c24e4ca929491f)
(br 139
(k 9 30 0x1555246a54515a674c69950ad55c24879362574bb8a29572e6e4868a7a52ca38638bb39253c57a5a0a7a926850b2e69d857c29d3114230442a1608417d7316e2644c4d10a7574ce8bd2a442d7d24627a53d2f12d664959430a905494e488371a22ae5b8c108f15b2fcc70a4a622a86398d18c2a47103c88f1222655728e1c41b8c72343055d1572c6c08ada8a19f2fcb392325aaf8549312bc11aa29772ea2bcb993b2465549ea860812a4448bd1722c4558711324b49193b16e16e478b89c651ceb0598beaa650cba9950c74f423c8d0b738c2c6228af12254a6247457c5b94e51ca5854d4348cae8991fc2865cd3d0a95bc969630c1524a284f47f5fcaea56c489e83ac548c39822ec5794b2c610ac6868932c4a92312be8a4a8a284aea4e19521453825cb72b42b54316b38c65857aae2be75898b4a2aece853d451b6654558cb0974c4969492ae1e475a1625a548448a294224c539b128e2acca88d152be823d452e22ac5392d28e234a490b2ec1c4569a149c3442492d0e21e454932948948c10ba2bc5c58927a5d4cc9810c22444c9c2262624b78ba96f2c64ed5523a2aaab85c57d17ea294711d262c083fa461c2a5898abe246624aa93b50c0d155c939552be24c5583fb3274463981276c494552501)
(br 104
(k 9 30 0x10b025619ae659c5454b14557c4b9b618ca389596e574c38a1a9215e0e29d96728e106958b395d2dc7091339c2beb397f16656c57c2ea624f49794b1c261d0b6241fca18a992f2d617c5e93d2ce4eca7a1629e4ece11314dcc089ba8e1ce958995f412f2555128a604a4a0205fa9256c50caaaa640c5989cb02574605012ae15e554eb25ec494526e91854c23ce108a2846393116e29c54a5e14415d5f1322762f49c81d942254488c70b72649889d9522a2cb8a99c27382bc4795f39ca78c62a21062e96202b9c223c658c74bd0105da7a1d69c9772ae514738b12aa9181b4e71b615444975162174428752a22054917e62cb195b25e53c2f94636c2b87f17a1d4418b30e60b317e489d62ec4486d8bb1121d428883254214a10a12c44eccb0a32dc0fe5193217d214a90cb1532fc7109125e574968891422a4638993850b5c467457d391c9544ca9790920599465b9131b632c4aca717a2fc7587f08920c5d28a09594620c499951765144b96e3881d553256554b90a317e1cc5c9d92f25144b9020959130ea2f46d8eb176448bad882285b8856b44b8a12fa5486555102a8a3674e295f28ab896228651499151162988215851725145e8812aa154c69310c22c4a897152529)
(k 9 29 0x2ca10115e919710bf15e6098711aa49131ce26e5e8a113b2e24045b9774f4be8579c2202a385e9372922bd1923e26e9789da9e1035e51d04ece15e448cc120665c388a135a44c2cd810a939c4bc60a3a51c5ea722ca2922f4a1a9e52ca392d25e5149c8af12f36c2cca14a42a4658c11b64f45792d2724044899523a95828c63097a321529197d05d4a44e4a112730451501153474b312f57c36d1f06da524f48e9232925787191d40c23ce75ac9d946af8bd166a49372ba4b4ab85fab647c48cafa025149e8ab1392dc36c9ca5e0db2ae4bc5fa761d4609871569885257926254d2718d2ae524a295d4644ec8c8bf40c2f25c4db2ce40c608b72baa889c9312322d6a8a56232106af98e1192ea2f2989b6be94f0968c62b46585f98e17e53c930bf18e25832d315dc67ce716e37e5dc8f1531532c6af9b61315c455898aba978918b58b88fea48a12f50b1392624aca48bf0ce2ac53c558fe2926587395a146c08518e715657c5f94f13b32c60aa20c12fc54d5f42c2fcc09321822a65e96e8e817a519021445b8bb0ad31c5c88d3920c42aa568f235a5485c4db264204b314f1242052b0820812a4469510c61d495854b0e2dc59a62151674959421522d6a8a721b62b4b14a4a7)))))
(br 151
(br 118
(k 7 25 0x1465996e262608d129e5e43851923e4ecc70be17aa985b9ce2564b82f4b31ce4ed4506b33c2e5410679462844f8a70c724c589511325144ba0619b31caf0b348c6b8858b323c9b84790b26e50c504c12564e45799612e2dc8c8e12622045e8a315254c2cd59286504bc93b31a2bd29028d530ce1fcb31621665c86891e51456c6892e132488949962628b8af8ad13e638ada8218e9b86394328245d1f1511a24dca195e48c11e438a335ceb)
(br 139
(k 8 22 0x5cd4553c36d1f20656c959430a08eb2dcb92a61c26a4939c6172057a82da91e638ae8eb1825882e4451e42864c8e72aa48838cb71032bca984798e2ac370b329c3524695216e5086388f9d62dc659a2a9996719432be5ec23d0b0cb2ac38c7f0a914e11e559b627c6785585b12e5048795f2dc2cce48cb3ac54c5595e095624af90b2ea36cb994320624c578ab31c10a478e3047996609453523c82e9220469964744a9522c48f9030479d63b8e713e33c23cc72be36c24caf0dc514428c7345310bd996081214548b72cc55865ae658c50d530b70eb32c930db16d3acc71711566c4e30b718e53850859a8a34453d410f238c994a40520c22eae22c4c68c1312152ae9751324b48e95a1961522dce32f649c4acc120650c578549562fa554ba96d2c643cac8af206c495f14552c5f4aa94328a5653b0559c631cdb0cb5044aca18ab25d01)
(br 104
(k 7 22 0x47cdb17a4b9c224c9389f23c428872cca793b2b61d69586d8b32e42a4c70b142c36ccf063830a8a23c5c85d2cca98af2dc4e45b94328a5052326e123252958a09d642c27c8f2e61d67393712b47c3ac770b10a71724c48126e2244a83f90a1728f84c8971c454c9190b1c2404be8b311e3b9b62161ac9b93b2826394614e0be9b92b0c72cca2a060915bc28e949520aa5e8a1a6e2c450cad96324e2dc7595e40ccb)
(br 83
(k 9 30 0xe64ec7382b24e574258ad262718a799635c28c1c69596632cb795f21e5b84a92221e499232161326d836c71aba1c6599232162446ba325144dc970ad15d0dc4895609915aae8912725c8918db27c5d4c59a12e21b4548b11421b654d310b915d4c4b32024e44891e262384558930c224446901272474c70e72bc54c918a918e474bd89713e2bcaf93b0a940c3590b1ae11e40ccb1710e311e708c70494ec6b85984642ca884795e25c265452be49c5c8939566daf22324c44ad4f12b2f42b53f1c215aa88ceb6229e9c8a795e94836cae93138c4797b28a4dc43d1d1c248c1c226847902544af8db2cc5150b0709c68187388f25c4ac6da522e448c4b89f2be3841fcb725255824ce30933048598e2a62e46395ec38a892d1b62be232b8a7225c9390b11a11236c9ba5227c5785c5192a45ecc71530959ce718db12e2bc6389f0bd2dc2f2ac8cd92a54863956708234e11322449c9720c21e44f8af12a2a4248b91825884e4a32f63844889f15e31c6088f2964ec3053f16225c93894a162aca10cb15647c4e4c740c15a718cb0e728c4783b9b61e42b57b21e57c5793715651463a0228a27e8c95523e2b49b97d5756b)
(k 8 28 0x488759721a43a8711ce21c2155d0b923c6b8cf11211e46822962252578b712b1794f41ce36881276704548792f2ac88f8a12f29c90f1222d65495b26e204af94f4f4b2859a8ab88564b75ec4b816667a72515032162a67585b94332c53ca396f2864dc2a47589154cbe8b8aca405190cf2324dc758cb4b40e11b4969451421d438ab21e481aba172166718ab26e3ac8f8599ce19e57a8212b1ac719272167048c8490f232cd88a92829482f4e329e2a4859292763ac9b8cf12e32c8f13b1714f43628ca9651c565430921662ac56af65f45e48113940c2a6a58e157428cb928a2d69485748f98b5c53715d2f6514478eb17a2c65789510b40c1463688f11a4f4578492725ca822ba26e9e9870f22449c9294acdb26456c03b9c660ab20e3464b99792021969e92d5c438d7d10e202564ad92b5bca284054525c48832cc1504204a0a522e4991ae9f8478af2062ccc7)))))
(br 161
(br 118
(k 9 37 0x18e5145c8bf17a1849d9131523844acd12a22c4a08bb05d9272a27d9410c22a447841a7633c578639d625639831d2b23287875b164fc5f91f1471554a5130eb1265c8948af23e4fd6f0d10bd27d4512b2ccb70708a11625045d9172bd230a115a2c44c85b9662a50b0c740c33c811222163ec568992de43c9d8910fe166638b71522bc4c4e10bb48c4c5411234e41acbd23e44c42c9c92b40c2ed273042dc5252d2a24c4aa8b72c65f96d17a574a787f35e66c7d9651c20bf4b5412fa4ace48a9ab2858a08eb30643cb99552ca3ec5e9592065f4958b72ee4f85d8b35ac11e9d9314e415d604ab9752fa58ca7a165043f8af16e44c7d95913b4e55f19b15343cbb96b25624c578b717a2a49c9134644651f0b749c2bea98a09d64649d8a09c229295854cbf15a9ca460fb31c870419770ce8588f0fe53cac9312fa5bc1d97b07331c818af23e49c9c88762c6b82ed2327640c2768192753c4c86b0fe12cc599e33a5046745faa644c5686b1f649c13ea88bcaa6504989a231c5e4c0a72272504468c71529da525189c94915a9b849c8f2564a45991716e2544a4bb26e40ccb)
(br 139
(k 8 28 0x15f28a94b6265442d7d27a574c496e2526255317d16e718d89893842dc989a12962c4ab97735a56cc48e12e658cb69952bace81044b96e8082ea92262ba8ac9291a24c8aa8624374c4ad07309f2dcaf1311315649f9771534eccc8ba9c22b657c452da55457d1f0c234435a5ba52524c704a57b27656cac9812be5b854cb70da989570b72bc8f85da46a08a29220e32fa254453324ac9d99d30a5257d5745d88a21c4b8911424049d9a13322f4448ad106615952ea32a12b54d49045514be9756244c4e1159059ab231c5d855162284e48910ea102a485d1965145f4954c4565990bb48c4fca9aaa1b8ca9752ba9e8958b7264246ae985332264be8c72b64eca58cb5045045055347c16e718bb1315152730431ca59451627249f8d124e5b4ae8493324f49d91f3121c6709230f240c6d891176524b9)
(br 125
(k 8 30 0x6d8ce9722c4db0ea56c4a86317a518579d624c524a90e615e5d8d70af2926083999e1829fa462b411e51a6227228c5b94726295860a8a282718c72fa32c3024f893246504688eb0a12c6504c09452f62626043f8d12f6639672dc152569b64fca48b18ceade4e4204989634aca30af13e24c5699e0bd54c959492ec174569621461fccb1412aa5149f8832926ba5213e3324ac7188130e35c438bd142234a788f28a2dc7585baa65dc9f9492769489119e3055112b0be12a3f86391e1724a44a49896e23c9f0a320c2ed5f09f0a32ed3717548c9f8ad09f3062f4bb83736c24cd7145264122548db1762f4a294716e15ccb0bb33d0b)
(k 9 35 0x1463846394b1b64dc718b112e574a48bca0617a6589487116236c8192d19635c20631c5e946ba93d2aa51cb194f12e8591f05e8db4a48f90b2ba40d3b09487f21e61c6594529e859032ba4fc9b93d27254d0b17a33cbe88f1c64f49d9872b65ec9c86d8914dc3f89514919e1fc4497b12a4f49c93b26e4285b8cf49c1b685851a6e4f493ace216ae9030cf0b742ccb50424e9494224e4b49b90b1225148788f17e2043c94727e564e115a1b644c8195e47c4eca913b1b6809321734a4a789520651c758cb2762cc80880a924e4568e115e2a52b1030b742cc12620be2dc9d85997a35c24cbf0a32c436c8f051a562526d895153504898bf12b2f47587912223c8786794114136c418eb17e1e44ac914e4574a092b28a4dc47a924fc5485ba0217e282859820579b6a0a8e4c816cc125636ce30812b45da4612754cae94926225259894a560bb14652d132bc4eceb0fe12b0fe5194536c16e25651a521b6a0ade0b719e9493b53c146a0abe4fc9b85d97e2762024e43a897162514db23c4a495a8e25687863a06226152b297d0b12ca2a45796f28e9594130e56c8790326e2544898932c54c5f4af88f2964dd3119604a949551310912154125a25227c428951654ac758c70f2604489891c41964a5312aa574a905490aa48a488113721ea992d1c219d16e27c5f94661d290a09464a4c70a332c5d1291292a44a54121e51cc48e11d64ca1616e1464ad3b47c11e5195b17e1064a8a993214640847a6e17e2cc9da924a415d28d5526e1e4488a92922548794715309f36c9d99d4e46bd2b0574a323c9ba02216ad8a61b657454cbb61c2dd4548cd1))))
(br 171
(br 101
(k 7 20 0x9890b4dc5251d1da51973226504a38830eb5144ad7d08345c4c4a296628a5b8688b71ce36ca394111e52c75875a2e26e2b50b0b325689a5221651c4a8a90ee252a29372828c89ba061f61525796f11733ca28bd25236c45c8f16644c464a72acad9632d654903296514899970fe5f4b69652724dc4c52b1314a44ed51282464e3)
(br 91
(k 9 31 0x246858b3a7629e4052b2622460d62cd2b1da4c5390551da4c49f28c264e312b2ba38cfb28a15e5582cc9594f28c7d8312ba2042d86728a38c438ab3ac4781a24288319e4f4ad94f23e508ab1c62c44384397a234478fb2ec23c4a48328e5743a8768e2504438689122c53f0e30d123c5e8812542ac21c418fb28217a27c8f0312245887192a252254ab2ec408b345c474a08fb21638c8b94728a4fc7f0b306b166958599d61544655d0a32ba7d94722e38c5694511e4fc6113125225295895a8e2a68c95f12b384758e306115e53c27ce30e65ac948959c22ec3acab0fb34480a2e25644c7da1625638c89a7e1a23b47d8a78fb28c8e95f0d127c55a766382483f93b1a44fc5f38c7586b146474a385faa6142388850a211a4f8570732ac21e2691e989230853845e4389321c2768248872026884a962096a2e43cce8a31ce989391f63444a8ad30a2a691898aba40431d7917a2a61c255a3a2267687d95d2f24b4899232e24ac80aeada81ac958fb45ca39131d639c5886110e48c4c9025f4264758a318e5f4a792d2628c859d5929e858204cf93f2b26d5711422149c88d15a45c214e128e1a2988b14a4a90890af10e4c8c70b32142a65993e2c4214a90e1246404859511514ac9509fa3e2829e8ed2764e4859510d6478558bd13e2cc539c12565448108f32e4ec7393f11738c708bb12b27d310a92b247c2cea9a4631c98947464c1)
(k 9 29 0x2764687387e27ca32ee1325582343f6b439c70ab22465e41698118e3b47d89154c14e708aa246246da91e1ac6d53107d85a3f9651030b354c6d96517a4fca4a3a05a3858b0fb24671855a8e1a2047932368691760da3c94711a4fc5e9c231cb90688819729182b9ce54c4786b0aa4c4a391d21436ca99371d62ec638e32ca1c4aaa822ce1c2b69530d66049f86884f942b895f17a554a3a5251420c7087091d0994ec6b42a8750a4358950a12343ed310e24a454d5f0599c2a09461521467091e4fc490ed3425940b5710ab0a356c5d8eb5042a8a728e514a7931464262af955292514c09230c25b42a47694514eb8876ad64a4a79190a9264ad0db1134a49890323e14e8e87f1563b4a493f05652928d2b043a82718689411c64dc949491567585691d3eca3919544176a985cd531452d69595b2aa2a6ae8af8ee2725199548c2bd1303a96638d410a74f417673a6e14e8f8708bb2ac42d4f055a564e53b11931c2ad310bb27e20ca78b310b2ac63941474a385d8c717e21c71a06057a3e4ac591121fce08a123a1621664fa6206e3894912b42c5acab12357c38c0dcbb4051714126e4ac708a11592fc5053b0e20852a5391232563f89bb2a256a88afa627684dc47a16474878711464e4988c723e1dc3f87395e1521fcab10b5444e4255171462442a857282718d73ecc1)))
(br 156
(br 118
(k 7 20 0x10f0fb0bb1725188f276919451234a46b98e2fc538d711e504ba95528a464a9a9e15548d2d14918e55863a622ce39c9d92312620c5ea3e18e9b8918b39f647c59854a924645688d18e2dceb0d132c5144dce12522ac4688905196e388548e12445b4688e162448d490a93042e5190b72da4645c949166568b595354428d7f12932c525314ac2a69d9230b32e4a294726e1526085f9320e6bf851aa232d03)
(k 9 27 0xb92f4052a89b62f27092332e5188f0bd114a285c88931c2e51928e2263849196e4fc1243ace317223e9d85ca3a13b174c11735145b9370a2a06524738a4a3a1c29d9130db4dc2768188f53c5bd3f16523e39d2b0fc504a28b72562f481851a2652d8928ab38eb21e4fc9d94f26e4755312b27e948384a31d61c2a99b52062dca10a128a20c5f88991e2d6c690f1d6a38708e723e1967188d1565248193b0a34ac6d8a92521b6af8739d6359320452e45526207f1b65189ba3a1c2c689f1565145e4c111e1c68789dabe4641ce9d9292dc40c2e53b47c1ccb586915e13e448bd0921b4948611722341c2b98992845489f91e1456245c92291836ca31122ac3f91911e6394e1b62a6948cf206252176554ad96e9181cd2357c658509314dc54c5ba8e504488252899ce1e46d9031d61d4a3895196245510449132dcb928a1374a45b9471fc4dc6251331c4ac4acb71294b42a494a462463384f97236ca285492326444c2644a8db59d410a32829b8265232568191f0bb2464785ba62176a39c26889895f302154a88b711a2e4948548e22a23091928e284ad1710a115a5193b23a2142ac6088e98e4c4738919c61245e5290db122474990c734464d532a4a08918912762846889d9291262ccb1945296739311311528e828ca95245555328e15a9f8a283a98e60854d37206bf860a1eaf81ce388c4b1e23448855a625495328247873868ada40ccb06d89f15a2549891f22616673946474a49030a32ec678c58db2449f873982252a9860a8e43d510c71234ac57c2b89f4a44789d8e754455831d6744c4a8948afa4653c89aa6256544cf05086129e4a5672be2a4389232a28e8a9a62312a390f2dcfb))
(k 6 16 0x1524045552b08f46459d1311d38c2bc5ba8211e514b311940c514152b3a6e688a48e324e47517162518971562ec5b8cf1660ba4c88d0612f43c8469521465693f1511b6344558b151529)))))))
(br 112
(br 96
(br 140
(k 8 27 0x28ab589325e5d5412ba20cbe8a993e35c8789fa8625e63965103106a38a097a20438cae90356458854cab39c18b38c69a5e264ae98930a5b42f53912620cbe9454ac4dd5f0afa8e2dc4f92b24a2cc699761275848189535a0a396b505854e45e9373166842dd7514124c4092b2da5651313946c0b14ac519952f2ae85d9a154c286959024dccc96d25e5d4514d71220a735d610e72baa38952063129c8ae85a8ab164494bd5046341643f8e74aca28b50e32549c8ae88a1744893291851ca1b163169f9532da2bab094b12557c5654526e2564dd650b54c46259912525eca8959a92fa1f49b85ca4a5fccab422ba818af94328a684479532f4684928b51321a6978aba6e518ac96b1474dc9792335a665410a3a62504af92a256494a09031614c4831310978faae95312a6b49f8915d50b)
(br 156
(k 8 29 0xce2fc9916e4c4264a992a7143e8132779552864c553312cc8b7a7e332584989a11722ed7717156454c930b96b444ce713e4ecb28b28b2972244149d92ee39c9d9a32629584184c42bd2b5948d8ef10f6b52f12608a9184c90a5482646647d15223c8d93b4bc2b8e72ce24c9fa9e172c28b08b5a7e61c214b94745841e4044a78fa539452f424695a4a22654c1f4bd25e34c919552ca2264945c8911264f9455042763e8a709f5045585489128c29c9327a2825c98e0bb15654c5f88310a1e4a18935845c9850bb27c494a926261c31d4f12a1135049794317277a8e23a16729c2e47523691855a761322b8ab85189121c5787517a9784ca8e06721cc709914e2449314127d030978a2a46a997f17f21c59cb70bb24655854a862a69d8819533322a44d97f25e2cd1b0bd3329583e94617a1362c2d58b70d25489f0825fc4518d28a4bc3e8b714e26d310592e4ed)
(br 172
(k 9 28 0xa7a164089f1c62dc9d92b2ba156738af01b9521f4a7a8e085a8eb093b1c6ba8ed4c42e54513d2644c55110f5ac1f51310f55428e52d6116639c589ad0fa45c5495b0b2574ba92b48c5149e88328e3b44791227a8f88fa8235a57416e98898aa6514aa8b945c28d2b0b2a56b58cc8ba2741144b8ea1022622c8fa0b548d7910f25651d4f0792c433242923504c28bd0652244ac9903d30a4c4ed06655548c9e8c2a765045885a87d2f4504ed1552a51f155091a2e54ac2a189590b21e25676a0e1c65843bd451a64ec738bb1454ac21c6982b9c65c889887a161464f98e28a22ea197317748c73951296cc85d91217638c5c83e98e548a38bb18b4acab12b13e5e9671651ce17e858b196631c898d31562c651c8992310e77b0e28a1325596215620c988b310b1de4fa822762fe4f92322e28a5885ea825b86989197643d1f4945cc2a4cca066b427cbd2b613e9f98d2e24eca991709f2dc2d43f947146aa8af13f38c1a63aa9614651d2318b10218f104450425742e46317a45c5584c83f88a2c8114b918e578b58ed41c5890b15522e4f854a629586b444a5629c4b88f1462f4e702b9a626438d3f2be1365791721618e5190743d2f)
(br 94
(k 7 29 0x50cae95725662c2992315e47438d1727a448450522a6838c71413b49b8a0a8a1043c9a12ca53c8d92504d89a18e3e84f95638c498a308f2ec1a440a7ab0827a5392b624228550ea25448ae208391d29e57489256594a295627c8b8d715e5c4518b31022549e9250f22c8b5)
(k 9 29 0xb921633238d2f0ed40c4fd1d16224440c892ae2f24a84090b23ab88bc91d53c166c48fa16a1f43bc81869a864c83483a3b4474a388a2063b45b89327c2e4aba7e23e122255231626144e87d1da724cc85da4e16e9781d2cc244b8848a46574a391d0c42ac6b8ef41d410559121f4214b531c4bc8197123a51d1b17105984c9dea09a113f59423d471649e81d2ba1e463881494548b2a1e5143e91323650c27d4125e2164a89126457553176246aa9510912aa2ec93925282574188694f4a384c89513e2ec879512aa51da90990994bca3a0604505246c3e8910f2104409320e32440498b22e5fc599432fa504938bb1ae2553d2a21a4aab12075664491252f2c28a9871a5e55c89871a2e2ac8191b1254f428e9289f1263b4a795313a5950b0e349c4f5891232542a687a86176519520e34945393d22e20cc710b12366435d2f206594af9432a6544a29412aa9b85499921e4bc4f8d718e544a788baaa4dd1d0ed0b520428e408ea2168788ba3a24a4dc5ab0a22e4c85daf22ba1564093e24a23a8b95222e4f4a097915443c5a86213d1d4594bcaaa4e849c9d10a4949791d6a41024f8bcb1a32842c8109f4744e93f09d5046253d1321021885daf225e928650652a4b32e56106996a2dc9d85990729c4f8ef17d254739470fa4952b09324a14345cae853aae46cd483ea4a22e9d8a3a5e1c6a7846c8139c12e7184197627c6996e25446c5d96224a5585b90f053afa20d0b1ce2543e8ab176bc850c8524c352624858fa5e4a32a4114b50ea174a08ed03b52f2a61f4878bb5e43b8818a94ec739a92e20541c91728e1263494123a1743a8ab16531)))))
(br 91
(br 105
(k 9 27 0x852b695898aa2594a093d2f253cb8842aaa2544b8b30a10ea2aa949192f22e871854a3ab0854aea33c2cc8e93223e0b6ad92b27c4ac98919252554b086d8b324614630aa625c36d710b54fc4757b1552b64f89591f2a467ac62aa478a59af51c55498a1e0fa1da161124d119e428508b61d4214b910f29c148548951849185ca820d654c99063a9ea384294711e36c519291562e47f0d129e5e8958b95142f46889f2e21a4c494528217a768aa9c8448adab2152b0840af24649c89d17225623c99095a46544989390baa28af89f0e620cb398d28a5989da9e2b24e4a091f0b61acc708324e44c598bf272948bba7e09f2cc4ac6717a31ca789590e25c5a91f1615ec9493f09f23c23d0f10f51d2f09f17e2cc6d85c8db47c639132564fc594a9a1e07523c95a5e68821d2912d2a2114ae90a6245e8750fa1134a4690c225244844a822529c94508f2cc4c4950854641a23993216a328a084aa32584989292264e9daa18b28aca56142256b2a522faa7894a321a2af89da4e13e49cb88bb50458c2acbb47c8782a4db48c4aca89195741661ac9e89f14e9594712e21e4785f24e4eca791f4bd2505aa5225e5089d2f218e344b908a13aa0853a3a25436c959320ea4744bd2b27e9c86d92b12a5589c9522d636d0112b28a56ca188f29e47c898c743d07)
(br 104
(k 9 32 0x13628c9f8992a656c548634a39064f51b26249c8f8b10c74ac5056311b4049791705f913172224a308355c978b10da204a391f0834ac5388f1ce9d8508b91d4aa84293e256878b093928254c8f9472561468088f0ea9180ea4c8b11422544789346ca095520243c4f8a92bc60d450bd1722c44a8b09022d88f85f9463f89484da8e4044f85b2aa43c9704aca90fa1744089907a2f5530c72aa979010ea25c5894113e59810a5c895a521725e89f2025184092a52c5784b09d8810c645c832025146387512e51c47a362c45504f946256184a90a32043294511e5a89c8144508ae4945382d0c71144f86513b23ca90c3a522e82285486d15c4d8730a123c929450e43a8948972f4284290a9224225410898aa588948a98a293957c9e9de29e2258708323ccd847a762869184292e272404a28b111e3bca88971148fa365d85487311e2824c848c1850114e4f44a8b910e5486717a0f42a85d0ea1b44daae25c2645b05713e25c5e9762041ac958bd1662043e89507f2a45da362be214548870fa504588419321722644a8b61524b9460bb5445895520266420455125162948612f22e44a4a913e448428b928e25458a8a28a29c2a4149460e44d8952d4db)
(br 103
(k 7 17 0xa1a8e41c5a8a336c578c71664743b4508930a326447485262544494af04c9565aa561b68090f0ef2562566390121e1428e97112e89880a564c8ef26226c588b311e25c578c713a1322e92a1424946d89909925476a7212e4a46384793a1cca993b09d48c5089525e2bc49a2e23a274ac84b4a14a49392312945cbb)
(br 88
(k 4 8 0x28a5f85fa324a4438891291544e8b9)
(br 99
(k 9 28 0x54a3650c52ce3494599012321729c89b0ba1244bc69126112185410aa1252e44787d126224be89f2141f4184b91d41c62cd2507a6042485d3325e4b09190d243c4bd552041c64ad2f27a5082ba978fa1129291b13b4e4e712d20e5049d8b9272a981b4549611724bc1f43a93e3321e836976504d48a0a8e1552510a54caaa5222624cb889f4741fc2f49c86d0fe0d4258fa2bc308690e311d2244385107f0ce43c15cbb15e17c34942194a92322365c88791e0a32a4478b92cca08a0926a789d89589f2aa97818a826b43a8b9113256949712744ec4a4494e320c8e94117a16c3095f2960e32a4db0e34bc57811ce321e52c9d0e324c494719662524ac5d9711124051b45c27e9c97128e6a42e91917a5149e989102224ae94125426c4984d86da52a588ba3616c5193b282474474ab28e27c24c57ca92ec4ed0f08faa645c3489b1662ec77820a5610a4483d302172308312ba5043285d0ea2548c9310aa419da13a1c620c89ac20aaa5256c9595d3525c4a90454049d85097f4c4a286d9024283e8832862c2c49a91614043294512a4c4210bd50452c38d3f28a4eca0af20bb1360fe508935fd590e312f2844193b23636c558af13a254a0aa60954bca295912644c44d4128e23d190a1604204348c21362544081a9532845d05dafe4ec4394115e2ac44ca12329283489290623cc08614f4b5)
(k 8 37 0x3320bb0e328d292ea624d489f2ba504348ed0b09b14a48c89314654419c810ea174ba811e3e97624d391b41543d0a329c1746c43fa526241fc5090f20443d5911e5a90112910e24c410a320243ca28110e61b4348b5322104610a206d17638c499570fe2ac7d13e0532ec3f92324e0a4c09194941b8ed14e448898a32824749593911e5c81763690f494188552c24e4af2f44648513a25650c2994f27e4ecac85f256ab92323e1acaf91d14f29c0dab093a39cbb08f2d44ac7f1422e44b85d8db10a25c918ab19c2f44f48f4e42ec93023c7d1425e86513a24c5588940440477a261728789c94325a4f49d85721e2e40ce409421ac498610bd4042f88910a5185d89327c13b1a5571462248311f15723c4f8b54c4599520c2154951320bd1c651c9195d46c16a5e9364fc2d89fa761722d4931131364f8404a92362e517048cef2a4ab0a7aa64043a854a2e1847692528239c4f89b2ccbf))))))
(br 81
(br 151
(k 9 31 0xed0ed23cdb2b22bcca876a46574465432f41844288f0b24e4878af2e43b44b08d5e41b6948b912a4e8564c70ed2cc870bd137262ae84b38c41c5993e0c25c4ae89d50436d1d14e2cca092321c3a8950ba2c23c89111210e2f48d2166844e8468962144f8fa08131ca89011c65649c8af24650846cc721617a958af08729c4b857276a783085e8a8a5617a87baa48c0d9594943bc0d4db2d42849c8a92ba5042b895036224b685aaa66842f559096274918b92ac4c89d89f0ba2d4574bd15648c4d86385755916b5bcb8836a321da9c8a721c2e44e93214e9889523a1124dc9f15616a83a5617a2565988f08f08f2f446941554938970a7474558b50be1664f9b6698142958479b65c48c88931c31ca712a1d4a086d93a2d431c948ef1122ccb693927c918af35c202245531522d4d096d13a264b102d8ab10a12c4e8b52762c553236494bd8992827384a41ad531365d4a79412ccb08730813bc13a598990e64ec5785f1361649b90136c36ca9a0609d2cc8f09131c1244e8a12ac252229622d69c99e0c72cc4c89f21e25c9b8bd04ca5643cad89c97726c3589718e6987720e18e53821cc72a44ac27ccf2d41aca789120250db304fa565cca992710e48c4bb1e1a69d89ba062625791b0c73bc2f45c8599322a24f85f12a21427c4099e2245484089f2d44c494a4a6d81fcdb1324044390f19e5889193939cd1)
(br 131
(k 8 27 0x1554ec359671293bcb09590fe2ac8086da4a26c2d49d87f1321729ca5643c17a9d876aaa43c4dabe2569e894a9e256ad84ac9f14125657cbb9de53c504cf0db2543590f13656d4313b0c723d1b1250fe1f4a70b5156252549ae2525788d8b39294ecbf0db2562aa939a61ae19e95a061262768d8a72f626c57c9d95621c31c9c99e2766b8aa9b62829390f0cf2269b8d30b54ad1d15504a92636d410974dcae8a09da28292828294aa677868a9e27a8d894a862aaac82592913b6744c87f4ad0b)
(br 141
(k 8 26 0x1230932ec9c8750ef5ac76a465448992b10617eae9311022ad5324a16a4ad651312a25884a4ed2344a4e70d724639c719012722fc4045f9a29d89ca6e15324c4ecbf1292c24049e97a2e42347508f0ee1fc4512920431c6313b2c43b48726ea785e8af1ae1725f8ed27631c3b45fa7239d1d153143595191312f22e43f94f2521066893b15656c6384753128615c5d97e122738a196348c49468a6e1762e4d495b2ea2545896d13a5c441a328582a50b16a18c4395d232404558b91c640c6d9652562c499)
(br 146
(k 8 29 0x18f18e67855a762865c49587f2f66d86d9412864384a54357c0cf4e4db17635c58858a562a4ad857ade2fc2355f1029189d94317638c6394f15633d7714126e0cf4e4a09312a29496110231c504e33bd291ae1b6a88af0fe464af8ed166264448bf1de5e4ba92d2c25c4988638b95044184c99e2762f4d113b2b2ad93e0c72b2b39ce1794eca19615742a26d9311522047395b2ba4acafa4e43c2d46889ea561cc234b10832e47389b9b628263823c872322347386327653c4a4cf17e5d87787698e2c45c9561762e436cd318e2fc750a92c650c939512761e49492b27a2e43f97a15736c2cd2b15226eae87f15656c594812c2286b78a0a623b4af8a8a26286ac895a4e2b29d93e2c24c4958ef18e48c3455743d0b)
(k 9 24 0x17e33c48c5d8751da31c8788f17e2466786790312a3b45e8ae08f36c679022462fc9329ea98a98a997e4ac879010ea2f4ac8db15333d3b16119e0ae9daca16a1744287505d24c8096312a1725e8d712233c2ec80ac2a08448b905d0b51152923233c54962179624508a92342144ed311614a42449d12712276863a56404578b317a2c44a4b927c34427cb91622345e88095233ca783eab2ba8464db19e44c8188131a4ec7690f2b24ac9912b10643c33a4998e2c24094f12e1a2152345612325f8c48bfa3218e9893b2566dc9f09f0924acb311a0ea588b097a2b210a5a8b133c5649e9572be504b19612464b45e8ba2ae574a89552469b88c96f2a21a236cb597935a2a4c285329e4ad9d16758d290d113a2cc5e8b927a4eca78612463b4aaaea0cf4acb190f2650b01f8bf26e4645eaa65943e89f3462d68e92912926ea789d94f31c3589181f9722544895936a624b889950448c4c92929e1fc4fa560610f216448ca12f440cd719e2fc5c97113e2a83ea622562ac29ca11662645c8bf21e28236caf90f2f22e4958a148c6b89b9412ec1f4cf13e7784ac851232524ad770fa5544689112a09154c9d8ab0d61f44a8452e2624439032f4b289f2325048e899262769232a4698af1661e4778cf122174638919421f433c34c572640f25d9131722a6959262822a8a08d61322be5d8b908a9d8255230f215c488aaa564f4ba97a2b65ace7029a52b285e93721e4f93134539)))))
(br 71
(br 131
(k 8 26 0x4e46ba762aa0fcb090f202284c71a221c4b8b515e2a6344ac94115e24d471363bc6785c9a61a646c6ba1619e40ca197b316a39512aa27c539b61b6638b192240434ca09ae1723986b8a92c434cb50d7206404858ef2725590f09d1562a46387336a2d485a761552726d8cf28a5e4a88b521e18d5315e97818d0b2fc2f46393f21e404aa9372068984e454aa61b6638972862d42b91313f26c5f8a299d0fe8582fd392ac57863a362166ba521a635d27)
(br 151
(k 9 29 0xaf38c7788915251c878a109627c6b86b0d70d72d47397b22e50c4f9031c64d84091a2749d8408234872cc27c2ea3ea9643ce314b23673848a7613616636a161c62044f90b0ac345411030a93bd4710b21e7698e16635cb10c71da2d4c694728658ca98a713742c2b89727643c919721664c8a59011364e43593b1ae678738919ae17a488a720616a4c93b1422027193910a2e45795617208135ca92a229c2c4750b24048c816cd125c9c8910d72bc2c51f0b92cc718973b4ab8c72862bcac9872a633a488579730dc2e54113746c31c7d22e1fc808d10d729c125390973bc8f89283c94e7184b89c9225997a27233c7191f2824948c9471724c85885b18e4f81f46b9522cc488cf2acdb0950891da4f89d3420b22b88d09f08142c53ced27613e9498d0395c4a924610a494ab07f2ea2d4a29a11a2b18164a90ae5145aaaa18e9c84f8ab13a4e4db0d728a4b86d94e33c51c2a5251a225c468a723e4fcb90b526438c8f94f24652caa85704936cb306393e1fc5a94b0d6a985c8491662744c8d713e29c9d8ea05708c15cb543cd3)
(br 160
(k 7 19 0x17e578779122e4891223497613e638cc86a1845c4b10db2bc1724690617a6b8ab9329195927638c579651a64a45c858a2e31c5e96a22e5c51f05148d36c77a721762ae5c85d9664ec4f9451621fc6389496a68a4a5744a89d)
(br 141
(k 9 29 0x1de0ab26eab8b12324e44b91f10e6d927126514578ab2260a6515230fa57425d71276929032a624c4a44dc8ca7254458991112574a29da2028b97a15e27a4ec96931272544a59452ba24c4b9b671855cb890126224c8c94527247c939765989c92a27212e2eced24e5c855876a065744297512a1fc718b924a45d4f0b10b10fe514244b313629e5597a664ae84910a49cba88112a1b854ced2ba40c8b8e328417612455c7d12a5d43f9b64e86102c4791662525493d122404a897a0ba4188515e5e45c8e32d44e4e709109317115c80a2e25424d792324e445d3b09339c2ccab2fc156a99320bb5442ed4523e2cc9b95d27a5d42ed610974c42cd0b14712e254bf0b31292ec832e228a8085a8db2a42bc5c93209d2649109d9b62fc214549762453910214536c6309b39cd118f1471b694863d3742c52cb2939106e184997e15d51ce7092a161a4a78d15c427a859791064e57516514728694a2e28a4e48d0548e74e53b0db1264e473a62404c7)
(k 9 28 0xbf13e284778cf172152a38af06d1232726d8831c63bc15ca38ef1365da76204419312b248c7790f28e17aae81fcdb0bd3bd892a42465d86d97a578b188d27e204939660ae0d25e8831021fc9890f45c15e5e8ab2441769f94226445cb28b32fc47c43d17226638204549b6688234bb1322ac6b9710ef284cf0d32d426ca585da4663c508b50c617a4e42e8a123436cd71322fc47c48cef16a2fcae965252558c719e49c87aee0971722bc450971665e9710892a44a53108934448d0f122296a896223e38c4d8b32261de36ca293f16638d2914345c44d0f27c13e2cc692862e44689112d27a3125e95228458836ca94c42e51716a1b650ca2a520da0466d98e17a938bc97e1b6352ae94527ae686d91917245c48b4217a2e4c08593125e49d9431122c498aea1de4c85e4db54445caeab217619e6d8ab1322fc5c8d320c51ca18a79da26eb893b27a5742a5313450b49418eae9171c6166688832762ac4989d15254ce7)))))
(br 76
(k 9 32 0x504978af21e4eca993e53c8e93714524a2143ea56678578fe13e1dc2495326e1fd031592c4275010b91669c82cc4e4d12bca18852ba3bc8e93b2161244094521e244730d141c2cc6309d20c2cd130d11064b84e4b32564ec3990129c1666892616142cbf092867ab25993939c2d4172689b65149b0b59072822fccf04196a598679de16a8985a925142b0897a022ae9c8631ce25cab0b522e718858e315654c1fd1713a1cc4b8870bf29c2acaf10b41c4984d9ce4ac8092f16a40c6d9521062d4b792d0fa54ca194f23e33c49855a7225c9f87514e2728e8b0a1e1024a9710932a44bc9f068a7642c49868a0e48cbf0b529e5644fd2527242cb309e96647c7694f13e5f4a590f0ab1069292d05ca8a43ca78ed4e42d53b1123448ea5625617e9ca026989f8678b924a43c4288913636d2f05d1da26e4f89d10f26c3bcc095651427ce32d4538930812fc1729292e13a5783c8b317e5886792a4e481a320bf344588a387f1626d945142274958344bf4045a8549c618c438e72322ad1b)
(br 66
(br 131
(k 7 20 0x27e16a8191b2762bc8585c99e224948d705497e4f85f8ab3b42d49112a0b54a45c8cf15e224d10548b929c27cab0cf26c3a9390d3234449011ae254489b617e1725a8af25c09b36c54972ac8948891522ac5393a16a6d9024f8932261dc3e8ab2ba5485fa8a2b28085aa82252309811412565c85594f0ea1da4989f19e50430a7210f276549012444e49505c9362560ba9c90123a5590316a5088990b28227c5784525e3b450503344c7)
(k 9 31 0x12912247c5793909492626c53cb69564043b8b096a57459d3109345c40952638790a922e4492714518423a5a97216a4b831c779512e25745d8b92d4488559525f8584b91d424c28e578ae1023f90b27648c31ce723e25c2bcdb0ee2fc3a8409724bc229a20fa5745c875272204688e315e10e5a8972463b4a10bb25e2bc5f85d90e6b89c876952468564c727e3bc591a25d846a722bc6b83ba4649c25851102142448610d225c3c8e31b629c1de4f82364191a584978ac96127c5650b112638718d310e5389f85598e6b84f96134425e6889795638caf04f9a642c7191b4c4234698ee2fa13e21d591a24bd5d07193650c948db1da409272a41e4449590c249c7384b24646c4188111a6a45786909235c718db3123a8a382c88d1572ac9c97625c399230a12bc258870ea144308811b61a4cf16118d4a4d49992f268444d5915e102718989594ec3b5391172ee9186109225ca08e719e1d4bf2322b203d114870fe59c8d86391a47c114a70c757408331d472842eca2a4618e5f86d8a098e578234679b655814d2b2ba1a49f829a52464a09675f4574574c718414e259470c65f4918539b61fc11a4d8a10dc5f8610d25051705649b1d481141067a86439a222434c4192e5c8578cc8af1222ecab0da3446b93f1361fc4b9170a121c538190a2184448691021e48c8e31b62fc5d04f85c9a231c778a71aebe86390213e31ce317e12927c565410a148c9d82e95613e6792f34c2ac949ab12e33c2491b0c248c488792322e4832d525))
(k 8 20 0x3b4ed1f4ab10324c4ed2b0bd124308a79426384f9a209331d0b097ac25a8558ba0ab2f46890325c2f40aa2d98e2d440cab14257c398ef10642ca706bb125d4688cf2c412642c0d49f31c6b8832c617ca389721e3bc9b16312e27255a4a15651c4b90b13635d1b05a99e1265c8a90be43c9f9470cf3bc4895f10e2c44ba2609b42c26c77a265f86d8258b5142538308b521c4ac930a712a1425c9564e431c68a062568f824d0353c4a56712f43c31c4a99e0fa2d54110b2fcd3)))))))
(br 118
(br 104
(br 148
(k 9 25 0x4489d10226c6718e23c1e8a717e2bc91834ca910a5d8548b21524e96310217650814c698aea39175dc2f44e54113231c7505b83e95245c318cf1b621ca88ae204598a715e418549410c633c538b3196204451390611122dc9caee1d44c83108a2ec5491b2e42bc388bd1724eca92ce1743e8890b32645c8a10bb2f44e43097b1d42a51713918ca3866066ab8428a141c28c8399e132114810bd5040448519325445ca3641866286959072ae1d4b70bb05484a479372ae41c95923146106448b094210a2e91719e1d41d4b913a2564084dd392c21749915d5305993214525c6999f2dcab84293a20e1524e98e1b6678a98aaa72578644970975546997a13919c62cbe8db07a63c9d8af2a621496aa2504af9461a62dc638bd32d2f04e599292272585b111e4c80908a0b42fc519570fe1a66392f15e1325b89713a548268990ba1d43904e9322d8a28a9284264890a92e4409312a20f42244e8aa2f49f12324a4ac51caf96e20498851a5e24a50913282524a297b05496e4b84f93a146274c712b2265b457a3616e2645197a17a6585b8590392bd5111b49ce7)
(br 164
(k 8 27 0x2561552aea19d1166b0a7257496a4652ca793f1ce17e9d885a622de939170b951c1d64c84793a13a6d8479a633c57cb79711122a4578cf16558448d8928c988b089f2cc264b090a2e29d8859ce9289292d256256cc85d22e21448d532e21a69f93b24e4c473b2a12a13e4e93b28e554a9a8214611e6d89f14e39c4b8a912b1b64ec539475bc5f9992c428654ca0931624b893b1714e42897608514328c9f0924e47398e272624939432ca5eca9a8a0fa2bd3710f17142c2e49b29e5bc5fd3f2560bf42d4712b106a28b79ce2a64953b09b45c39caf2062867d84e49f31c48c1e49b4dc3ec69a4e3125d88ba62256584988a918e1fc9330424a58971182264c48b7aae45c4b5611254e4216b793f4ac45cc4a8a1623054103931ccb0a08752e49595521e4dc25a9ba8e4e442ca3a4a2826789b94328eb084f98e26e9d8a1a8a24e1324ad0b54c5549694124d07)
(k 9 39 0x1662046d8b724a13e2bc4faaa58c5d94724a35ac08250c117623c519225d42086d2e4658409b613e57c1918372434c638b906258c5f8cb17612232ca88bb24d790ba8328752e49f0ba724a886d28e2ec11e2058308e20c2e8872443e8cb0e420419649b121482e92a15e7386241d4b93044a86d2a20c4208bb2dc494cc8a3175584205071962ec6097aa08194910650da4e86116eb28039244b95042287d059982274750ba1c4224bd196214d88a116424a304b94ec13a5c84496e2482564bcb96246583926e4b42e96524a3c8248c48a31c4928928ca21c8d8b712a1f42e86127632cb1051d253226a4a88453925e427575362584108970f25c87d17a1744a8a115e214518cb33c27d3101c4b9504ba9251442c46651f5c44c8a91530b38ae4c854897932698bd34a16ecb89d9431141325b5d11662bc51a061531a62b92f57c60c4ca7e1323ac6d8d348c0ae57c97932a38978d3863a5ee89de0a32649184ca8e54ce71652a61d6a39452c22a442891a6e4f8594a393267951069cc5a46b39753323ecaa91f28a32c5b8a99de2a62e57720e09948d1b18e4c42a48f8d315e2dcb689b1d62cc54d5b19621c67a5e2aa54c979ce23619e638eb17634c549650e695b1219e24673891aa64eca88549de1de46ca9aee1323285488a19e638638a323654c3993115e2cc4d88f066694779512dc23ca795328a584989262ee4ac8f9452a64c589091a6e3ec9291f14631c9893eb88a58eb11e2e428d032c2544a39370a326c33c6d9de206585431714ec1467793b2e233d231574fc4b5535053922e0a31250f45b8490ea1e460aa25f4d48850815745089d18e4dc544b10426649696d2c2744289711322a595)))
(br 80
(k 8 34 0x12909f55cb72f42f5251ce42c4683ad614bc8e8b0a5a164d89793025b4b29452ba15d286348ab24a5c43e9290ba21c518bd0bd0eb4bd6111a51559060ab22bc554bd1e4494891025d42dc408af0ba1d446887156224ad08d17a6b8a18d728e39c9b93b25e4948591d2f2604969751125b4b29452ba40c46a36199165510b331655c418af2e221c558b72d646ca29512ea234368d76a467823cbd3022565191d0f2274468af16a2ecb915509f25eb092d2f2514a885e99e21457a0e2c44c895)
(br 140
(br 92
(k 8 22 0xdb36c5795a20c898930bd27cab8ab1232829c85fa7e3ac08a1a42889323c36cad1625d823d233bc14610e5d94b36c0ccaf46c4e450caf21e4fc4389f12e9785fa3e1d617a27c349525b8a186b12e3ad2b4bc5d95922647c9692921643c958690625d49284916a2a44e8612cc1b6a395d2925645250b1261224bc9f1616c44e5a11496444bc94a8213e5d93f1534dc598c0a3e2864950f09115a9598e1de2f48f91b1d64ac598db1224c8568c715624c2b52f08a55c5990f2722ec2c29b91e5045b85e92b44ccf)
(k 9 31 0x29651ca4ae248ca197d05fa4a50c5a8bb2bab285d4288e29c9b13221026552f0c70334e49109ba164fc978b723e50c9c9532ba1f4bd05b81995a20c5d8bf10e2ac54c9f585290498422865d97123eac9270bd246584a195928c246a48ef1894b50b26e54d6123e49c17e859474fc958569b624a5c4abab23022c29297a28627c286a9ac25b5290610b527ccf07113e9c81985993e4889ca362fa2f4408cf12a2449c95d4bc15a9789132c27cb88ad25652ca48ac8ad42c489396c49905c45c53951c49892ab2388a32926c4c889c861146918aca5e1f414654d7125e2148104fac24bd2924e2282dca913a4a4968abab232ce092f3220a94e4912ba524e712d09d0ad2f6274638932fa2f6095292a616e9694912f564564948ad32a428638b527c494969022b22d459495264a91965756124e348b292f12f1762f4b889ba5247cbc97d21ea98b098e2a6a7897ada152858a19393aa6a49390f5244e52b0614942a6a4b0225e525910ef565a104fa5239cab8a733a4b4928d715e5f4bc8bb2ca33c978cb2da564389391e45649292326e5b4568611a60bd18e43c958592f247c498eb5c5391ae49c518cb382272c89430d24bca48b889f204892a24c4a085047d149125544ac94712e504bd1d62bc154952ea15e2e897b320c41e8990bb1b62824948f132488a99661b63286d85d9ae5a89d03c95a5f8498c20ef2fcb70a308f36c758bb1562bc0c49d32cb1))
(br 74
(k 1 0 0x143)
(br 96
(br 152
(k 7 30 0x58c530b24f8a317b2ec958af282a189123a153524d6a8e176149a90c75e4cc834cb34bc19f1d48b97b12251d4329618e7d9030524bd830a4a069d85d85d9171e4b10c729240ccb159195524e70b313727d57236584514214a2b329c8a395728245c738cb27642c8dae20c717e23c1653927c564e71962b43c89b12228c9d8810e41cc4084096624820d2b2760feaf88f1a632c5250b32a28c4751b24e2c44889b2c255854d5d1de31cb7)
(k 9 27 0x5b5eca992752427d571273bc5243490a28ca282c96a0a45c4c70fa081524bd107246c48818e22aa8f85e94b2ae4ec5190b4bc31c25d3f4744881a65eb122ac9293b26e4fc2a86390248c2048313740c4943119930abc849cbd2446251d057d7915571063a4a24ccc93723a574c28cb17aa491224aa882bab0a924bcb30c71562bc8e92326e49ca9849cac956778bf16732c5e4b71594fc248b105215e474b308a584390779552ae5f89b11221c488ac96613e6384da8e52c7d863a76112558ac8912ec5b97209f0c72ac19d490fa50c890d224c5988f0f20ab17f28e4f90a544578b213e514599321562dca189b1de1c4438993566343cb5a15f5fc2acef16e4ec7daae16631c4788716e26c31ccb0f218e2ac890ab3bc2cc63a362b22ad2b1fc13e8e89b1261514744d9564bc4781885948c9d95a1493bc638631362cc5b82c8ca5c88e88e8fe4ac1fd2307f4949787d847aa6878568690a22dc558b08fa4acc702d4ec21c499725481a49f09f2ec8191b276152638e71962cc318652822dc1d1651670b255899196544bf8af9ce1d45fc87276074499220c70c615c9d89f0a95c42d0422cc1e85515523a4ec752b22442e865072504a313b0e639c5d84d9a61521fcab0a32c2c6848a8e24a5855715343c2dc598d317626c11dd55142dc6997116653c8f90727e40c87b3225e9b84789b28e1464998e14665839d2f1362dc598bb2e225665943342bf852d7f14654d412f40bb11c3c9521fc1261494734c29c5d0a326c27cfb0c72bc24ccb0ea1a626c579510af2ec658a72ac48c48c9790a5044f9660a751427d5321e31c519de14e2cc659ce0fa2a44387513e3bc5196e0b34bc7794711d29c4d8b093e0e6a4971097aa647842a821d57f0ca1265c88a9c917))
(br 174
(k 1 0 0x149)
(br 88
(k 5 17 0x12531211440a925444f87d0494bb524494cb1e4b88910492d43899d3324bc8d8b7)
(br 152
(k 0 0 0x0)
(br 101
(k 0 0 0x0)
(br 76
(k 7 27 0x274568854a43a92d3325948e8c205e97233d390ce084698da1f4859c90bab09891125e40489f0b20c4ac85e89281f65e95234c9f8db5842a52d04fa8646c9292f256d085d1596b42fc5e85d2b2c285933205e94636a720da67a521e4488e2204a2981)
(br 68
(k 7 29 0xda41c97a7229c409252f4cc9852da5e4ac8550f20c45484092e3028d84e4b928c0ce5e8810a22bc46ae22822485493a0e26b82525e8eb13e0c457aaa5d4b68970921e44e9451ae1543a8ab2b423cc0a922365a85d10a1642dcd3)
(br 60
(k 6 17 0x1022a42525f8e224473836aa214449981152664a49725d89c99e2d42e8678db13e1b6408eb1512fc8b90b0d239cad13a35c69885)
(k 9 36 0x26e1deaa91309f49417cfb13935c4957b15523649589051cad4e56d08f204710bd0ad0fe25c31c8324c3385ba5e25e438979ae25e35c630bb0612dd1d0bb22e35ca595625e4dc8989727c2864bcc72a614627c5a9ae1fc4785f24a408759171252ac5b97eb08438584a324a2dc71102102be84eada2c2ac89da3a6997911a04bcbd176594cb96d286342918b3a3a154710ea50561048c9d891b4243ca320e4ac928a1a365e82886217a5685e88f33c5d92219424a48c979473121348db5a2b42a83125654c9f8210921c48d06d85a8ab1672fc9f0392dc4995233c4bc8b98529e41c8992b644ea827c979415842051727e614be92b2a6564a297a0bd2a48e8510ae0da228a70a927cb38750aa1944109d6b41528389d0c446a5228250d411f62fc6397b20653c5587f22647c9592d28c8391b0625e4328639020814a5610ad2d45b90b11a5642489d60415a5e97b2064fc4a4ef1031c40cd1b06d25c1890716e194248450ad2d4bc95911a0a34a45a97e2ed51161282cc9722a20c2125204a92a62c2a8815219aa6568644a90aa6044e9072342b51d1ce13f495413320c224863862948495912142ea920a08ea102949272162aa3f97a2341883908a664548492ea544208b516e2743e85d10a5c4ac871292148155290da0c72a41283d10a5d42a84923ca192f20e2cc1b459a8225c308390ca01b5ad11e124598210621042aa7225c8d972468568ea2a2a487d0a92d41c49d102174590b707e45c5986390e2044b8c89ae2748789f009724c49520c4678bb0b72d40c2948d70ca0f42a8b52161245389f17633c1889d312725070821d40629484121634c5da92245610b21752e5a90948ad13a35cd49c9292104739521f4538bb11a1645e8a25e42dd9910a174ac823a2ae16e24cc71022f459cd312e2d425c4193e94ac25d42f5650bb6a4a919e6642c8e2754d685e93950469)))))))))))))
(br 94
(br 128
(k 9 35 0x9b88caf640cb39852aaa08731a657ca992b23629c548610a0a5e3448f9431a623c54d1b4e4c0868847912a893d1411324ec698ad232b89b61b65548c88f1825b80e6464a98b720e0c424855504db152554688c124ebe8a8aba524139154db16546454867aba0a45951b17b5c438c8d83e9525b8b595a3052309916e1849195315232cae8d31821b69da8e29232cb50a9122524ab0cc9231b4265531562d4508c11c6ac8a08a914263865a9e0b5504af897176244ab91b0d22ac639912aa2c60db2444684899627a549992ba1557d08924ca3848a7647cb292b6242aabe9822b4ca81fd4318232c9f93d05da869390f09331c599575241325b8a395d2466091f1431b426c8d09b154a495f5642ac5f51b6051701652f12f5fcc12ae57c69853a0e504468609621120d21828b98e2349393b2825bc49ca09c6245891462b44c897927584264698892a2a985c5552a2594a796146c45c1b4a713d5ac52cdb2461646b84ca8e47c3e9272ca3129d93f09953c5095224655483a6e1573049f8cb14749c9d85f8e34dc3048d9ae2d6518b396b2ae33d4f17b36ca089393b41c48d555251d1492a248caf81cd394642dd4118e27248d4713932c8b8959374749385a8ab14e23c918959b61f48f9732be49c2ad7b0ab56c8c93715353c4dcd1153272aa81f4918b55ed411414fc2bea98db31c38d174bce7)
(br 104
(k 9 27 0x92843ce8a1624a7385ca56a489da7247c34c2e5514bc25ca3a6e1321744996116a2889c8992dc19e4c8b928e918514cb1828b8495491251721c5891325889b92f21e5545253b0c148ca385cac21d68b8b71ce16481049a462dca295d17634c5a8973122048b90b6044bc4bd3709125e8f89cb920a42c9b508f6644e5530734ac514813522de859551535242845bac21ce34c26c738b11026790b10b30497a46b881245b972514658cf1ce5c49b9615f42bc9113e1d4758d31462ec2ed9914749c0498119e19e304a893b07a554cc8d33022c4810910a58903a96e2cc588591462492326e0a18da9b8c1103514a98d30cf3bc36d6105214624a72125092b09532ae48caa8bb26e8582e828d271b6c4a921824e4389470ea25c588810522bc4f891154244978244db0fe24c4f8bf2462c4a315525c2483ab322dc699720ce18919c892d5410bb149244a292b1424ec26ce736a12240850a8e216aa9c92ba1d632c578db2722fc5094554439c6dd491b6d489c8b2182be85a8920723c83a9492c45245250b584246578c11422c44089716a654b087d0f2cc8b922e8d85385a8931251362844b8b12ec8f03697625d710cf4bc758498e21fc11e5d95e12e584408a108f2bc5509b142698a38c20e214e34cdb4ac4ac58cdb2263eca98b09261cc504778cf2a6584bb12f1c4538478fe2e455c5d95e1021425d8a71722a8aa9662166996e0720e24499d2261ac398b312e494758d30b21d4cb1730cf5f4698af16e48c62c3f96325e4dcdb07d2ec525992c239ca306989251c990508990b19b6578da14646c7f17e08a308919ce0ce97836a8a19e1e8578ea1b6758d34e42c4164b527d29)
(br 140
(k 9 30 0x5b13f32c32d2921e19658858a561324d85895e16a5d85509231c5244bd4729c929490aa568891715744bd7d0ad514c088f8ad54451c2c4a92c2604938960a34bd5906716220823d591622883d08116425c518ea11e1432a52535c2524c89495aa98389760a9264588bb14624a568a98ad2f628ca2ac208ac0a462464884c8a595f292074b3951206514a982128648a82123504b58a74e4db0698e623c9493e25e11423ca716233c9c90f13e26433c9103689136c4fa82282a791f2e460835c639891762cc5254130450d4f1412565b846d372ee58c6390f14353c5b9461654aca70b74fc2ec34d231ae2dcc4ac22b4264a097d14e658a488d962b888d96127e236ca860a86548b081f499204449492826a43a97d2362925883caa215a6582acb129d290b52ba29e4a4990ee2a24885f54121e5c45496229d2f12f15a2a48d972122141265710916045c52f2fe50c5c881aa24ac6554916e082948369b608f2c4790b1574305991711626b460943296548a18b3b7661c505030c7122958c88d22825b9710c1132ae8638a936d650a33221746d8b916230e3c858b421292cc558d72d436cc71913042c4690a30ba5b9020822c4a28519222e26d8a728257d7d4950b15108596228c5d9391e454ca4892a8e654a78aea6e4bc9f895b622faa8891a726086d1452724bca8922145245810a49324e49f95114e2ec6389c9592a25745192507a31c8f5c4644644d58cf3329294718e684d883d092604b88554a455ca794926e49c4891b1714e4ce84ca525489ca3e2a624a60856d134e49f89296342c4e4db24e28e9785756315428e609761666591f504e7)
(br 148
(br 92
(k 8 27 0x568a88611421e48595534c9c957056a4a126858a117e27c7795328c0fe518bf29c36c929d618124a408410e24e4a295912627caa88f29e2341885b94263812e308fb26e1043c94641c1884987f12e1e4a12b21469c9890e234d1d0fb24a5883c8ad12e27ca78568a34744950711e578a8827cfb584aa9572364bcb587f11a4e4588aa23a0c23888d162154b0a821250c2554558a1584a385088a142495232b226e4bc50a3a2342c92b053ac29c9520a72dc322548972042b48f0b24ac4f8308ea154a28eb1122342b47901a92e514959250b215c549420c2a08389628b829ac23095916119ca49a5312634164352fa0fe0c9a128a724208a11396049589f0252b4284311b123c4488116223499)
(k 9 28 0x30a50c5fd8d26e15c6752f18d51c265535841a55916122e5d92b1254e43ec9f04ddad1f6388a998b1b60c28b95927237a929375848992b0ab27d65035c205176356128e4ec9cb421590426d8bb13e42d7d07d95a4bc3ed4b27653c478858b51f648cd70d715c4fcbb0bb1f48b89f93e5649cb220b536c5903ecdb22eb095325627c1e4ad0b25245848b8824e555056a1627cbf04d96115ab583e8ad53c104a714745c555491496842c93b0af3ed1d0711f625c208a729273831e56a16474ac9892342b44fc7787f04a0d42b8d711e2b5610252d445d2511a0ad45cb0895a7e48d910a724ab884dd0b6640ae8bab20e23ece70a7a3a9c94204b0c232c27c670fe38c27cab1760fe6b8a391e23a35c810612b40ae8e84ab0a4e13e42c8e87d8a30fe49432d4f5c432c5902f4ec4fca71176842ca8d86ba4a3ec5790719627d490b08e22b48f17709f45d9107f49c35c7d14f2fc28c4091d25c1f6b095614f5853914344c1f6389ce235b1015a3f86725c3e881184dd95303255c15a928eb0fa5644983f9b62ac1e91d1f65044c89f28c1f47d976176478310a111d256758dd9761324b88f22e3ec54427c5b0fe2658706d88f0fe55d87146568258bb1f61f65690754c79024b765249f87322e2ac5f89311723c93899286754cb0610ad1e4508990761043887d1a407f23c7d2fa41c498cb28e564b889905d91e4ac838cb13244c4f84c92651c450a38e2209520a30ce50c7f19e1a41f8af0f22ec1748f08f35c1c49f09b2fc4983e88f0921854912e14723c8107d35235ca70a3284b52c414e3c85d0fa3ac338589961b430e92ae26c451c9296e2e22081c555184348549422e29c81ea8226489))
(br 164
(k 7 32 0x1472c52310239c718c750439d3704883a39cb514e1a63e8409321024492b236608609260fb0b342cc10c148cbd8a08fb1662255714132c4c8609a646c588ad1de8e9c1123564d283911a09191e22e779590fe27c878af11d35c45ce318e0fe7383485a514c10d35c48d8cb15a29c550da1823c830430561474a19552ea644959252a45acae94f24a39c5a8fb2565ec939432b245c408b1594208164c154421c6116533c61cdb)
(k 9 38 0x11209f22431c750522ec4c96e24c289750b2204b8a3e35c20e449574749b9250aa9129ca825945c5a50950e4e098215411d1ce6092f21628c4084516a0c446a821f44c8e21b409b27260945362744d090b32a5c47d8810858b21748e97115a23436871264b29256249112512f27250d411f60e5510af2d657c698ad27a59461041c6116650caa88d11e2dd411326d85799e10406da825c9a508a2544693d31a6b4a29551ce1f539040917122544568fb20e46c539124ac928db6244757107242cbe8cf2cac882492f04511d29e4943e9a128250c4793f4e42e8db2642e55132a204b88392fab09a527a2b4778512dca39a932a634a29552ba594208390ba5f44b90b22e2044884f5713225549287d02a6859172ea4e48e9123ec5989f30447447932495412cac48c48b55842485519e36c368611a4c082ac7391247c4099127e4949b91d2c41121129c83d0925c451c9916a45d1d21e39c65945276071a2e40d4149451d4311a136588ef2ba07d5048f9432c29f854c818d33052f0da1326d892a5611a67ab207d2be4f4a39372aa5144789f312594c11323bc6d88d28633c928f20c71760e51d32e4ec309251a633ca19420a70fe224c1362704d09a51ce0b73045592f65c95853b120e4184931de1c46d943122494a901a492ace2ac2a91b15a63cd28a914e2ec3e9032d665c4753f0db34c9581461b64ca8234cb92d63ac9e90f31a514549550fa494ef14215e494cf4e44090b16a2c47395d1f60e28b838b2a2362dc5a97b1de6a485ae25f523))))))
(br 115
(br 148
(k 8 25 0x8f1425a8ad11b45cc71f629c2ac46c7116a6244fd7914651c7d86132c3124089b2fc2b4419325484c949224c095124a50422e6592308f36c2dcb308f4941d48108111a2ac7d89914e21c478a30fe25c5b95a152979621252fc598c727c2465685893e45c4988518e1626599e0fb2844c9652f255453a721322cc3e8671d4918931b612cb710e14431c812161c42cca3125274678a708313a5f8958598be5a842c9d0972dc2a9510592d49f13913a6581244bb3a2d4a495f11b04932c4995f1120fe55c4496e1f5890312bc10e95a4a11e2748315528c5449f07f264b109197e2dc524cb16a5ec9f89f16693848d571464bc6b5392ce284bc8b70935542c5650b727c59459139214be9312a4d1)
(k 9 44 0x524495591c647c5252708934438d2f0592445f8a3a3236c48c97ac633c274b312e5149d91f2261a2be8710fe1a27d89325e3ac42d49504524a313662c71937156282a98a725609592f2cc9b9473051909f25454c4e9b62324dc9595e1821d642c9b9a266cc68952c64046597e0d1304a48cb31254c538ab256465651270ab8cb5050b24624c5796d14e26cb5a2e2c627c9290f28e1c4958db1362dc42cbf2d41252745aa1644ca98ab2563ec4d99e4c892aa22565484d942234568b78d11270d14948992d23e2ed412761191a29293e2ae4a865aca29249c569232d68b887b321a297848d195f44bc8c95628e9b8304b354c1968c8c10c15949ba561964ac9d95333249cac8bb24647c19d2f24a2b4db09d2ca6544697d13e1245d87112255426e6592f099564ce93b22e3ec8f8b511a2ecaa8c15c4c495212a196598770c14bc6d9551120f26884dd552a456865a92809620db25e4ac8fa32604345511822851b0249552a64dc4d8955245c449c49840b421a26da9255ca89472fa5045b8db8a927e5f45d8b7564b112b40413b12254a36564a38d124e544349d52165045954511b1d47197d15a0f2504719594942c86d18ec4854b322febc8aba3228432c6d865a565149b8e318e4fcae95315a33c508d12f297a6214518954c808cb5045093f256182b684c8d22ca614c09011d4988912a22268c89599e2eca48c715a9c855cc10808d254860a7e2846248114125e182808fb1461825088d5643c8659322029b88990b5bc2b2979c613ea88405572ec3ec718639529c84c48b8fe5bc4a9511322bd1b2f213e31c9d96f27232c918b315f4fca785495e152878e307f5445d89b24e2354910b0992a48d89b24e2345b97e18e2ecdb0cb33d1d))
(br 109
(br 88
(br 104
(k 8 23 0xcb24654cab90b20e46d490ba02aa9224a821890fa519122929297d0495140be2bc3e923524b51410642a4928621063085554322e5149290723e55c3f92f1e42822e9950ea1e4a492526e514b2aa21a95d4c49510fe45c9297d2364bcb913b25e1fc5b9412a65148d892ae21e53109b1247123c1a8a720e1cc5519628c498650fa2e44c89f15e0fe1cc3e8cb23641ca3831aaa15c75838892092a48328a24c4449520990995948d93a4c4b69452a216c1e8450aa2241903e93a188958c209f176194419461f43a8311322bc5d0811061f4498892d41d45949d15e2245d8be88f15151c5513e0c44c8b88710c2224a91312865a84c9515042044489916e2d54549529)
(k 9 28 0x91a92929590622241f4494a34642b5171292dc48856a025d9751022649789509922e292a28994a44f9513621d4389372329291d0992b4106948732325b84cb1a24a5d8af0992d42b4911190a8a4a948408aa282a183e96a54c1f45a9490aa5044e9892761c55d0192760e8910450e44a4991231e48e8409290f2ac84ad292dca3019c47902174274830fe27cc487d13213a5d8af0f22d52930a57448aae2322d49511716e8099e085a4a47c5789f26e24c4489d12a1654a47d2461254a51912945cbb0fe2448091d2ea264979521190a94a491877a2e2bc4888ba0247c8e9768d96323c8191b28e16c9386ba162ae8b95109d2524dc3889908d494cf28a28e35c5196a04e8a34a48f554106948d7156274a591b30e3f89f84e8a333d2b0b89ae978ba8e988f20c2a4d757411431e33d25524ce85d13222426c311d451c5a949346554c396b14928ca090322e5789b87f0a91252d5290b616a5389595e16aa09454645d438a3a2925680c52f2624888b89da36152978a4a3a464a2a021522d4389190fe224488ad254cb05d9592a4928312964dcc09752ca33ca994525e474a894100f47133c568eb0f225c549022b2449a90624bb1de49c4d8650fe1844c8974a47d87db4e2ca8d96f26e54c28c51d251f64ec4899e2525385d95a5d48ea921324aa0e22e0794a4449750caa495515a2448f8fb23a6645395d11a204b9))
(br 148
(br 152
(k 6 26 0x204b773c9f23218c8d8ab0ae13e5188b8fb24a5f48f31c328408b71465a82b92e13e3c84d8fe11e3eca19250b23e8af0699025985b89f2ec46c494a3114274558791362b4d599616a204931a2548518ba14667875)
(k 9 35 0x4293e3bc328ab0fe46c8385691e54831ca929c4b8b30fa1e4678ab9552924dc8c8fb0b523a31c5689f2ae10a67853a5e1a659863a2e19e8c8979c616a2ca7d8a72dd610a746c5547d2043ec644839021e4578b3114276408931466b86389b27e4bc499960c72762bc598b728662c6986ba961a6b19591614e4a90d31e41686388a684658cf4942b48c8cf0e29522e45783095a31a58ca39a628ebeac22322c8548cb4ac6646993e4c85a9252364e46b8cb2fa1a4890d69021e444842c812b4268519611945b8552360454ac5591b16e2b4852dc7188f16625c5797d082184188b2a4a1542c88508a144448a718e46d19196664b89391ae1f48eb0216520e18e5684096e2ca658af1321a675927172548639121266b840b5a33cc093a0931070b3b5a69a8e2748e8b71466c45788e98e18e4f92f06d4e4b92e232ccc9551aea085188396a55441ca723a3acb594123656492aa20aa91e2e49c91935a474a08e224c839991662b4678590da5244b8a70f2224bb024d7b12528cc682d8a224a184c70978c2208979ad64424a8584518e2dc28c5723a1a45589f3ec494710ad45c1849d1253ac11caf0712ec4c972664b887d1ae32c750b500a96a2dcb6a566744984eac22142d49f11e0c45041089f0730fa4e9612642563a8b52e4214a8ae2092a38248a216658c14519ca896107a23d2528e1d4a9902308a88750aa1244489d0852cc4785102496a5b8315540eb66499146184a895e0e210251c26c752e44b8a895e16a4f857a4a1542d4438921f44504bcaf1a6046599322dc24851aca10a328579120f4308870af5042b89f0aa144a2a722924e42282507f594a9139099594bd9451122dc20d4116a42ccb09d2ecd102dc33caf0b334cd10d11c430932604a883d28a09920e20c810679024dca38fb0fa9291b16e2b4718a71362bcb50b52ac2bc9712b1a2658688852242a8568f21a48e8d718e2ec5d))
(k 8 39 0x22e4bc24885062204678452162d434c58c7789f136be87120e1b424d652644a84f96a2faa385f4812242e42d05991f4bd7117916aaa87d93720e255a912d16648ca392510a154b8a921612d46049912a2285c8a21720d32149916a5b891848a769c8918a1a5e49c5b95e688264d31f64680e24c9022e8978cf0992dc9b85d1c68084d8578b7344939250ba5549c93732c1a65c9562922545a8911a4494c71ae1725da820cb5247515a176404ac9ad0e21225858516e4bc2c9990fa16ea08a49965c42e89510245d1d0808c72be49ca70ad45c6b8cb10122e468810a23ecae8b524a42cc88d12a40cf28e5a9250ba5f42e5651655c43c8b095216a308a38d30fe5c47187315623c7588512e2a4b190616a4889b99646c9c932404638751ae2ec56a3215a32c388912f21e4ac9390ea49531)))
(br 103
(br 88
(k 8 27 0x48ca18bb28e44ca78b52ca40d1913f32c4ad311f628232d1714524a5247d89b99645c99302166a893b0bf8779231492cc8994b5c49f94520654d190b58ba6584e8992dca1a160fa23c8794115e2edb116a50ca294914654d190321021c93b22e66480ab210b286a49372fa2dc9192f2a22644912f1594645149b88152479091a92494a88b725e68868892a462047d90b0fb5445684cab2234b90d1292838a4a3a09916a8392f2e261ca788f2824fc3bca493a184248cb0992cc205170b32dc25c28c4d8921cc598a387f274188418c20645c8a10fa2644f9a2077ae2518bb35215428c4903a4fc2ec3128e0fe0e25949d34420497077ae227e4b88151427448d4545c15455c6110225c210832bc544778839454ac2055727e084658fb08135d9f31a1a221c5087d1321a4b506927d2516b0b293e2cc9696d35a4e9450aa2ec4b8992b529)
(k 9 32 0x4740d0a3a50cfb4e46d1295045a88f24a1f44e81de94972a48912ba5c4518428d121e1f624d072e4979592063bc9396a25213e479661745f8839a60b54a4b70b913e4b84d89712424d7108327441c790610922565a90330243c3c946256348a4907244811632546585f5290ca20427c9c92b22ed689d0b313e4bcb689d0daca89caca6643a9031225744e45989f1032fc2489d8bf2745c494a9231249ccc8fb26e1fc7509d166418b59965f412657a562461064e97219619657a8e15e4acb71270a332c970f2688699b10b28b2c089d5648784b8a4a728e93225e27c2c86d35a0cc26cc70d24e48e875332574ad04ac27d0b11e26c25ca10ea4090f28e2929d85a9f6244578bb344569790f25646590312a4e48eaa20b342c8589d14643c6b92d604c897124e4dca38d32043487d09d1d44a4b8a5e25225615a4aca78af0fa274be9371ae94b021a4ae87515344c5d94750c10294aca24a6389509f8b349427d2f2a62dc6b8bb5044accb099256818409224e42b45c9570ad27c1325992f0b750d2b15e13e488d717628c2656512b1f44a84ac9940c9ca46252a8a3205a8fb0974ac929022bc4a57920643c5d89512232c3c93928e68a6210323244ca9897ab22dc9b89b08f2845189f8b74746987315a4c8aca7231c284690658b3264398a312e2ec578692722b4794040b32bd230c722e2820b231ca2b02064ab86d4941b4994a42f294aca16d4e51d11d1242dc8bb22246cc89d0f21854945b95323a4e5511252442a29494152426501146172204ad0c2254b89310fa32c8d))
(br 156
(k 0 0 0x0)
(br 133
(br 88
(k 9 28 0x11b091a3613e1025ba522525485697618c3acab2fc5044a4af95d1435bcd08599034649b9230ab46c7784095a5f85a96e92841afa1328e856ad61de5049fa0e252ab8a325e15226250d592a2174495491432645648715928ea0854838a624987d9254ec2b49585d4a44dc81ad61295649d94715a2ac2e8621524a48d951282074b711b2628e88783b96a2244c88d93121e5488745c4649b9452a25044885d2fa40c8e92a6589b20553102819271462dc2d49f0811a47d8a714345c6592b1192ccb688ca8a199464938a71f62cc95aa21e44c414cb324624c5185bcbf16e1a49d2063ec53898aa62ac58ccb1194ac494bb5642cc319321252923a83909d654be8659125141d4490f20485183ec8f0962dc4993f2929889893a41ca195724e54c9b952125504548a0a5e4ac156aca621525244cae224ebe8658996645054308212355d531031325c53718941c450a908a8d8a493728a544be91915246c95098a928e98212527c8197213226e24624aa493a674ba8995046643102d2a4264450bb1742e57d12f20e2ec5385d2627585d96e196d88448650ba1f43896a0b92ec5aaa218420c7585196632c20c509762243e8918811d44f8b903e8e25489296b102a4883abe1064ca521e4d1)
(k 9 40 0x25e3bc1d45c8a31d4b92a6146939650ce608931964fc6986d28a3ac4b8b513a4c88718331c5c4182779328c955176a0877b961820c15c4e59a709263460d0f264b3063a823492b15347409f23a399822fc4b827cd12e44646d1762d45691b13a4ac63b2a07f20c4b93f27a54c6386d12a2d47589325e5549691d1962ed1711913230840a621832a6256caab22ec8d8c7172344a909f2c64fca7831362564aa853cc145c5d9312a61848d92b1529d81a24fd412325c98b12a514ae9612a66548d8ad2564c5510812fa2a68c83fa563bcab91705131c31cb528a18e12ec08a91a65c8584811a651498aaa15225e699071063bc3a8991a42c25495747404a6b4be9724fc4b91717e0240e8672ca724c089f2e20c4cc89d2c6a084f8c72245d85389922e16ca28bf1f64b4a088918e1d4cb0ef07534d5117d16a124b88410aa144188611322c2548c71766881b4699322ea5217e17e5649193e4742a51b12e2244a89d16a166ab9071d64bc2dd4717128e6988199615251cb88b716a4bcab8d316646c65a3217256817253ccaab260465a3245c7d838ae295846d1d2ec4948e93b25a46c9792b0a324a9498112a2ec5698e0949528d89f24a4bc584598c723a5c45da824ac8c89515a988479ae5584c820e23c819172fcd68a498ea092b1965f45d9822545492201d4d11a62ac10871075174928831d62744b95928a5b9710b21a65481893e0ea4985c88a2d4568bb02acd32a48b8ef246174690f218ec0868932948c103685d16a2b4778bb23a5742296e1e44a9032f2a88d728431e32c7d8b924635c3e863ca59631720ce6b95232c56945494939a9056a625f853ca968410a989261e5290ba26438863b02544555412ea2448d))
(k 9 31 0x1314c4a94742e86521e46c4f88f28a504ae982154308b515a27416613a7d98213e2cd0123a2628d9620694c45088e945142664a0a0218825659982c28475010761543089d27e27c969451422ec3489fa624a838c9511e274549122b27786d07db12494cc96125a4bc958a1996654b291b26268828a55c2d8ab50418c71a3a254474ab9314ec548b1a1e126958870b30932a4b10fb34416c20c9913a4d9822848d8eb2041369795723632c5985d362124c28ad12a06090244a822a4c086131c1560c24d9325f8808bf0a92648d06708f2aa474850e6154c086d0fb25c308af1622344e92f1d65c829e54a365ec9f8a38b3136a18ef0da1967185b0fe162918b09721527d84ba56152758af0eb2ec4489f14212b1c6548b332e57c7d91b24a0a91c49f94b50c284890ea174c283f92f14727c51d5f09f47453c6127e0f42e9026385aa8a19631d4103ec832c425cb30b532c25c990752ec1d49f099131594a934418e2c48160529))))))))))
(br 150
(br 128
(br 115
(k 9 29 0x2324a4384a91562649aa262649e95f28a3aca08548eb48ca393b08f1793450f11f282ba8719b65b8549191e43683a93a2442cc948af2324cc3289b25621e71871a6e5142646d91f15a26ca29d6089266648ad31c28c910518ad31c6d93b246504428992741f45b8d113252a860f21f447cd12c423e274298e32a22c44d8639525b85ba1e4dc568648c2252ab8a72765d85b9292d447cae93f25626c7191917693815a26c478d64ec49ca89373442d8ab2568988b17655c27651a1e67828c31d410a6899272464ec24e5190f152689471b64dc948690c72b423e689132642b4538a92ba2651914115a244754e41572dcc724638c9989914e33d1d0b324e514498af16f29e4a49b9452a61b6149272b652c9d8478d66d45b82a51f3449f99215ea38911361664e8a78e32666386896a1322bc4990f24e56c3588727638c488b116a3ac5b89b13a5685195633d2f04591f1a257c56c994e44e51928a31c9d94916a4dca393323a5f811e999522dc58847966266638bb1512d459ca79d6132a196f11d49c4cd5d28222c9d8638a916a2b4ae89919e8989f8e34ac31c4cc5889a9162cd4d14e16aaf98313233c9da1e16e2d46395b1292c4479a21d643c6883893a2ec6d8c7514cb)
(br 112
(k 9 29 0xa308f2728787713a38ca315a29c5f86798e2cc9381662ec3e8a111e40cab8c74e45744c4e5291b61928f8318b510e2285695621ea3aa61354e44c8b510a294649330a350c22c6889d142224af9571924cc4c8b50b317631c99a868985591e47c6d94727c0ad4d4ae97718e1f44789d0cc27c27cad50c2293316a62519091474122274b31ad2fc5d8d229a344559131323321e4cf28e5d48f8bf23a274b1020c558bf132325131622745a95726636ca323e5248ea820db46410a649474745289124e1325689d06391e8f8b114f33ca08b511f28a4dcad9272525444d8c73449d863a1e9784e88e8ab91643cd49521628c8b09192d45f88f94e5046246250f0d3464a29321b667854a5e1a92822651f0ae952899a254432a5ac4d50f24e38c31c4f8611362651316236c678919a22a2514a0ae64bd431352b48e931232cc828c6395710a5d4a91b626a26444c8790a23ca39a24bc568552329c8688690920741895d08a1ad2ec4295210a48c9916638c5385515a1d497861324b7028cc908f16e2d4c74a42dd950c72da35d1f21e2bc29e1424791f21e2444eaa61531169490f2a4b88a988b6b422d9515a5d81a5292fc11f22cdb28e43c36c6390f15a57ca38d70ee2bd672064acb88b766c116a78b517e30854aba2522cd330db252588990bb8a54a4a3949302544ae9750c396e524478af28e26c59a9a40ca28992b6352b89a20a943c5781535c4d1116a198f0fa2446b91e2ac2ed6b0afaba3493308b15e5a8e305995616ac48b72fc35d0348c29e4cc4498316e64831ca7aa65c4ce983122559371622d428c598633444d8638b540c2d4e34bc1665f82848508522cc70ce17e5693b16e26631c4f0b321c266579b616e3e81f54f2662d52f4751b)
(br 109
(k 9 29 0x6382b48b12f264689332a450cbb32a504a2868831d532a43a8992565b9312ba0f23244e8aa2529c87705698e2ec2c47d1564bca08a7272272688649322a61526396e9a8689410e6514488bb5440994bca09924e45d87732a57cd70690b72642ed392ea698c58b693723e9498128a12950d952a20994bc3c8bb0ad22c63aa6332152998548da1dc4189553c4895d13315e34c638bb12f33c4bc31c8b1965185692f185350ae92928c7d0a78c74bcca94e25e3246913525e5b8295352a622d390d318e4cc50cc928a18eb888f5dc1462bc63a5e22c265432522dc9cb128c8b894d0cb19218c488c72a4a296d0cb25e146548459761765b88708b31c2c4a74a42a623264a522c4389374ccae85884790616ea99372be29c3b9a212f2dc6483c9621743895d16d4cc3a89115c324a7aa20a931c9995f28e1743a8a50c750c5989496e324ae891132348598a35dd1b4a44f93f0ea2646892b2965149b95f1352ac3252f0c92b41f4c71031dc13a8fb2a0e2a886306126a5b89b1a632ca393d19e83854c9494120e16e58939344568a10f214a538690b135c2a48daba0b12a44286d1565044e86126420e4c9a62369985b8ea26c54c5594126a58469a0610a08715eab89f09f4a45bc94a3e35a3695228641c631070a746d5f2660e2a08508aa2a69a8a9a0620e558479c6648648bb1a2604988af2a667a4625227214d146479524a44a4690cb4bc146478bb15629cc90bb162b6a36064a528393e192a894127e33c4a468a6a34c95a7610e15a22c3c85594e6487d1360a72a4cb04d98e2845492215a32cb10851962b43489b122308978cb2cc28c22cad2a25d88c99e15269832c519525b854ca91461dc309330715451b0b15051d)
(k 9 25 0x38d2f20e21c2b4a70fa2642ec5724e18c29c4993b17e4cd1b08b16640ccb07704a932278818c722c2b52b23e27c13d2f0cb25631c584518a6b6832d1b0d62ec7d05f9325b50714e558958a91d627caa9612f24fc6045498e38c9a8a994e5b84a9073325242ad350c232c71a8218131c4c8930931764ed431622264649f0a14d4a08a70aa11331c7911926a248578bb49c24c5d8c20920bb49c8534444c18e49a3638c2652f092226998cb0e351c14a8d8e319628c459352aca9054aa61d69f9452e20c453c689125042146126a284538ad0ea1545896e9486885d8a48932a51b14e4fc959032824d41062bc8d8b3344538532064ac459461352ecab266264978a182c4ab25e46c4d57b2ae1848785194e4eca911b40c29c8f2823ac9f9ae2367185495a15246c46d0327e344458b315a3acab8e31265f88d859a1e2ec43cd125249ca085b08528c43d350aa2bc9585195613e758e32dd231cd354a44588f0bb2525989927e34c41d0326e2465a94510731ca889b0215410d131c698694a4a393f26a5b8698b52b44d5570b8a2665820e81a4e97832c64a522c45d89112a574458d34644e52b06708529a5b9272322064c95725210aa98ad059af29785a9a60992accb12f4dd1d05da464d469a1e6789d))))
(br 112
(br 129
(k 9 29 0x568a18e6648d70a34dc29c6789f19235c299432ecbd81769195a264a091721627c5291e28615a57a662321ae1a4ad2d4328a689599e4089d88ca164e863485a864dcb10919172ec0be8c99ea282d45495911e5048b9b6718176678a350c7695923a2a45594109d35c9c8e322e598ca8474db1c6518811522d42bc51932514b91770ef1b62726794647c8b9453442ac54c8583092227ca29511122a28e87517256856a86274369592826982b28f9390a747447c9f34c2749391d33c2e2214a995933d1704e99e5884d8ad2fe29caa91f15623caf11f3241cd8b2864dc33cef0c938c3ec71946166324a889f28e26cbf9171a650d0b4bc4e44cd132925649e91721651c9593123247cc70db0d126c6d88315651cc889c9724744e92b26276855a922248b98e1924c864aa212236c3495b13a50c9d90b28e45c53d1d0ce44c7d92b1361dd8d15a5142a4568a31562e4b50a308531c459ae2c44e428c5713235cb30b522e16a478ad2a22c4e30ab0a6a9e126c48ef1564786895e4d431c7516b14c568778d15dc31d1d1ae10a31ca50ad312588a4863a722d45d043a9e26c508892926bcbf8931622941f91d1de3386d8859de2ac9b8b12262cd5f0ef14a18e2f8d710e4aca308510e224858451c614c598690ea1845287d1164ac3391709e6491f2ec264858588b5574a7a328d850c898890b11ae418fb1266795915626c7185589995e19ec49412b223c2d9452e433c5789f0b647451c919f623cbf8bda8647c5aca1a162d68b88b8a4a9e8d84ecb91525749a94114a1e49ea720b10ca27a548ad5249c8670ea2941a45b3622e4ac95d0dc2366884b24e5ac3a8ab14a4d48e89f246518688ad2a22a4612ec236578d10af504ef16b23a2f623a368a92e44f85ca3e42cae86134c5649594723a2443a9410d1524c48d31672ec5593931cd5)
(br 133
(br 106
(k 8 24 0x28c698a914e1a222ce70f22448bac243ca2895aae46cb587da8621e92859d2b2c24c4c789b1f6c489fa260b1344cf0d14a451d171171872561e94a27e28e68a6e14a538678872865155f09589328633c8b1464a4752ec2944c87527e4c4568b12fc34c584a90bf3444e90213a1f65d95629222cd702f92633c2588312215c3387711229c5593b0e621c4d8a111e4c46b89d3bc2a4699331de26c4583449359c4aca70bb11c4954311b4a48e8539ae13a29c2c88b0f25089498b2ce558204498650da494518ab2a42c9b14c4274a48ea093524409a1142294910a52fcc7)
(br 86
(k 8 25 0x5999e2667793f2aa2a48511e24c6b8a49222ec204a914a1cc2148b2ba5442ac890b32644a587162a68a885493f4a4fb0458bb36c558ef13e5c8bf008cb533c2d53309f0ea4e95d12639c2d55b1332244582f8cf1f66b82e8491762944797e09d2cc4f93208a2244089f2c21aea684c97e54a86172538b5a2e09a48c6d85d1511d4309b51516849b8a50d32645888906d9765c808cb34c436c5a88114a2fd17047b1a54a4a01cd434cc9594624c4786d91645c448991566485d85d89b1624bc4b1171522d44c92f1266d85199213b2fce70d721d1b)
(br 81
(k 9 28 0xef1491a64cc4ca1e11e5a8b316f33c31cc91b621e7d8a4864a32544879c909d2e498834441966b08b50bf1922e4850678e69484888536c21e4298e19e2e463a5654c409a2554b89cb36a1f4c4931232524ab8309da2924a4ef1495047d86889f2d431d2b0958c26dade2824ac7785a9a231c294c91422255d10f1a24ac5a96211e2fc535290d62527788998e0cc97ea4a1e252739310b34aca90852ba664b88d12c23b40f2c48d132413e6487d0c23449b8420da2143ea320793b45293a29a12668a521a22525a8ed1922e8fb2ed430448ed2565493105a174678689321d44ac5f899156528a11511525a83a8c22c417e4f97229a29c34d3714931c292639361cc2fd4314d3bc7395719e2c50f0cf18e584db0a098e4dc419232922c45641a8834ac2c4d10b919e6d9769289589b8b32c24f9550bb2a45253125232433cdb23a54d270d11832e43e88714227a548549da2743449905f9921849789b1613bca51331a2b684996a17e5587314949c5882867698e24cb596d093246688c92ec534a4a3a10e3bc7390f192ab839c9397e2a42b97710e55c5589b0bf3bc8b15f17e21cb30409a24945c9271da4cc2ecb116a31c9791d36d1b)
(br 71
(k 9 33 0xc70a62fc2a4812d61d45099d16218e6b8a50f210e3496105497e4c8ce8691325c9451313b45353708b1da8c8549563268b8b79b60bf244cd95d28a31ca58ef0bf464559661722fca4aa21763449393b15694827c7785b23651c53ae2296638d70a496a2cc639a61a69b8538b798e45c58a1e1de55a5e08746c4185d9b62ccb394122e1a27d85714e2ac738ef1021ce4c89f0b333d572262ee2d4bf5242e84b3164dc2c8891422445288713d0532a4d188b34252cc70ea18e5384f8a52ae5743a9512821e4d09191426b8459431ae4181d49f1cc136b38730ea21cc58831ae918639ce172678639b63ec8b8464c744c33cef09197e44cab0a91224dca29621a22c4528b92962a4699272cc2ce6984f95952449cb30bf31c0e4830ba33c3a91711744c345231de1726d8419565da4a076a7a4a4978d1262554a914227c5285d8ea1524284291618e6b83e8db12627c9926e15225e598b91765b5431372862e8a728244cc9)
(k 9 28 0x27a46c2fc5c959256428a70cf2cc2ccd313e4fc16a428cf136244db09b14e2ad5709935c34c678891262ac176ac93e54c7794327e6a46b89116650846c5d90a6885c8d31021e468ac224a58855859ac235c2fc5a8611124f47788746c3995712629254c498652ec1628da862366d85f9a62e4a90344bb1023bc69ab246cb88d7292292488ac9521122e9611661762ac598b91a67685d8c22c54d0a916a54427c4c99e46c4484f97255458a5e1722646b89312210a559491da2cc9e8b12a6a083b899936a48411a25c403e7697e29c458bb2822442c9130ee684508a495913e44a4a1126795308914e294aa91d09a5c8b531c2b2928a918e9880bf264a946c738a514222463854a6217ea88cf2b214a3b89f14e504c90b514d132174678428ea1845a8911669280ab3b4c71062044c90a1766d8bf0ea2cd1b0c732458a3201ae3999e46c558632cd2f1a23b4358a714a21c549470cf2325892b21e2244188b1262e450ca388314935c6d92f2b25049f8e714e34c4f8cf2149d09b0bb50d29)))))
(br 137
(br 106
(k 8 30 0x77aaa5ac36a563ec2ecd110e27c3c8cf26609a224a30d12fc344e713d31d5923a5044c8ad0564d110e23c4d83913e4758d2ba34ca68ad18e284a08994e43bda105193208f28c4f9722ec638ea1529a89e9222ae5d49a85bac22ac5089d98e3eca08992744e49d9550893bc6389130231a48d611615c42e5411f6c48a08aaa562a4610bb27a1d4528a11321844e8d119e2fc2ecb945c26aac8b715d3125496215210627ca31a61064e84e8aa1722a46d1991d4664274d10da2a4bb0c71523482ed5346c1b42a44fa6a568a091747431c998ef2ad29)
(br 91
(k 9 34 0x2142acab12610ccc8a511618c3595229e518344a9114256549ce2ae278ad0ea2ae329830ef29e23c7d93f4ec2ecaf9750a9324568c2076a525497ea983b45f9462a89489906b21e5d4569391024947195d1123ec738992a43a8250aa4f876a6a0bb0be3ec309528b8252ab8fb2ba27caf89310a548ed1320a43a8891422e42e97527a154129191a4060d4f20d292e21949595b0aaa987527a1368b8a9ad62769283a92939cba98e15931ccf0c721e55c45c9f256564af8ad1324e84d4a31a223c5c8ab0c248c5984927e13e639a63321943248b1124fc3b45185498e4293513210a8b92b2a2184678fb1a68e8549620d114a13c4595d1364e44f8fb23e1949f91713a4ac850c223c5c8bf26a2cc698e304d89f14a4ac4e90a2ecb88450624f49a98e2ae8e8b15042b26385191d2e45044ad510924d431d173242b2585533444f5750a31843ec284d12821d42ac8b2ea185390b921e928bf0a134c3b49e89eaa623c8d86922e1464f9321661726389939c2c29d8e713e45c8e95d27a1a29c8c71f61da8d9351a1184448768b0aae614309171f62148da521a29592516134ca90c913234cad0c723633c9d1b40c71a5291a243c958e713e2743092513f46445ced1621174a5411532644a44797e1994a44d8d327e2fc5089931a3b458a3a2528d84a4d1544b5)
(k 9 41 0x4e44ecc709f34c8c84f9da46ca8863a524d449463a8213e5444296a55448ca09592760d2559572862829c892b4263c2e4a531613eaf85d2524d4499760b51525f8e718f31cd082191e38c7d95b27e4acb58b310e3b49a9232b25048b89f19ea98638e71da4ac9f9352be48c8b88713e2cc678d316a8e8ac9291a2544b10ab232544508992d621c3b97117257c738e30d12ec9593f1663b41ce8d91e4d49191719e5043489f3244a49d09499e122204aa93933cc58a1106224bd8630ee4a49999231c9b9270c2358fb11653c2cd250cf4ac33c9d0b923c4289327643c2ccef063aa6494a90a099e6986395613e34cb50a098e43c778b538c08933c508b9192a995f15219291850c873449d95724a21e3b42e49316a23c649371662247d93e282559761724a4928ef1f63b49195f1322d426448cb69666782ccc74ac69b1216132439ca910a26a4c8ef24a1dec89191532e450cb509c8b5132a08ed2464a42cc8b1366897e1a259cab8b5172464c48e311e11e6392b0bf2da948ab1de2cc76a360a99de5ad392824ac5a8bf47425267989236589462462a69493f26a38c48cbb0d31769c8c91520da34c7d95d2863bc5d9162c427c5a85a9de23c9f8ab2be48c3491d1624ccbf0c92d65344e92b162ab8598bb1564ac4788746c48d250a945cad)))
(br 85
(k 2 2 0x15e5d88b)
(br 135
(br 113
(k 7 15 0x39cd545cbb0bb34c4bca32a215a2a5351363bc4d4548ef2bc4c48d95925e50c9d08b9764788e88da5e23c4946489f1311d48e9ce12f39ca311b0fa49873a6a2724bd5331c6349196a1761763a91b16a544638a315e18c548612fca497e2bc5c95329a474958a32a2464a393525e2b4b1)
(br 125
(k 7 26 0x1351da2c5171623b4bb0be5443448911733c0da5d93e0e650867a4a1aa3384495a272344910d12d46646793a0b133c990b0aa617cc994327e534498a523c50d3309326c3544d57723a5344f87313617c5688f0ee2d4b394624aa484da5e0b750c2a52f2722765c82d52f26c4ec9324a2726a84f95a1729f8bb976474152b09394d43b82648b1722d4928ad33cd3043a5e2dc2dd3513b45c21d571362c4a713527229245d2f29a474af0cf0cf2ecd7)
(k 9 33 0x1534742fc778588ef2dc4e85894e1de4385f99e1de6a8738cf16ca694548c31cbb91d10e4dc5fa8e19e2465fa7613746d2f07796e54c9d8a72a24bca79374d49f854c4d96e2c4ac96b29e2d43553b24a1233554d15a1a428cb90d129247c8c95121c2dcc91ce31c46ced4ac39d170574bf0a331c458c916239c9a9471354ac8fa364ec6791724c11e648cf17e22c639ae27c18e769771122e44e89c84f8571cc8f99b1395dc5a945136274b70d22b2588a993f23c4d42aa9dab224cd50ed039a729d88f26e2745c9de418d528635cc589128a664b69812e216e9c95f11e59c8f8cf6242dca68d521c535191591aa1aa539191367382c543126a38548ef2b431c2752b1de3453113947413e9aa921165ac6886a94d0fa274345532ba26cb71392b43553516a3527689c97215a9f8568d15252305a9260abaa69d8c72dc31ca50ed21c26ccf13e54450cef08b2b5610d50c94ed170a912334445cd517760c298918c61aaa18959461aaa689185b9aa60c3545d15a14c47916246738ef26e31c4fa4a172294b986393b54c5787710e3268b8478579422e48e91f17e21c6387d08514c5299216e224a486116a324a3092a862d48f9ce2c450cad1ae26a45ca89aa0ee2a66b8d527291858854a722443c89d2a22245c9493451b2ec1922d45ca462fc354648d724c6393b25e45c9589f19e9985acbb2fe534ca94f10e23c3e8ed09594a51c9a8d524613554c4e52b2a429ca393a5b82746a96e3b4a32661121162dc8c9334acb90b916e2449993717e67851a92151292a196a0a94d49c98926248c4d49194e1525d93329227e5f84e96a51c6795a1aa14948d2b49448c5195315a4d45b84d8d633c2da5e0a79da21d3926a5144e8b51721322dd2f24a25e9185f9535dcd113925e4dc6a9511724cd1d04eca911229c5c89d0874bca30549da10623c6b25e5b85b99e16ea385ba3a4cc112539aa25e9293131cd3)))
(br 105
(k 0 0 0x0)
(br 146
(k 7 22 0xbb36d831730834c49b13e236958fb1314ec9796b2fe53c77967136c185d9b66785d848ac21cea498d524c59731de3ec6aa362c26d8a29612b4584a2a621762c5591711455652b48c1cc568a49763128d88d9a252cac97f13e172958b72cc17695a32166638ca8b916e51c9e9526845f9aa13e51ca52621592a4b114917e569410a90b7174b50c74ac504589b61b68c9c68b9432664e4518d7)
(br 161
(k 5 15 0x4e49b4a4568b92ba2a62bc8f0d22c424d4926a1cebf86331221c408d5)
(br 71
(k 9 35 0x147054c248b15251b09127a5cc9f94f2a6ba89f2aa59ca78af136c485dae24fcaa89f316b086494f27e51d9b0e35ec176292678b51662bcd4aae2944f9752c27d848d571f61128d8b92dc192224c68e71368daee14946c6789328e31a6486a96ea586a8e3504ac83245d93146ced45c1da8d94510e294408a71de504ac97b2e652caa8ab9921665b8a29f61aa9f85488d98e504578b514a324e30b727d29029e648d25c4a385497e8d8b11ce2466a848a962365789f15755448ced2b2b58c486a8fb176349452a2504448b92b2236769294ec29831c324b716a2c44f94b15e7184f457992598ef24651d2f0bf25e354678b729e24c9d87da8e4c846c15e9799220c989592aa4fc4993b11b53c4d8a712f38c5b85da8e25e67827a718d22bc4d8a731c46cb112f50433cfb45ca989f36c2c24a44c4d51321312ed9912231a514248cf52433d2f15e15346cb545c2bcc92a2569370688c91aaab8a0a5e2445f8c72a28f824cbb534245391ae25e8c8a3)
(k 9 37 0xe70bf13227cac92f0d22c48e8d49022e42153117e5c4a904a16c2e9b113a08313e57c6dab21769499931c5741a88546c55c610bf264c096e07796626c4488b55c5385b126174c68bb18e33c4fa921531c62ec309290f2ab891ad62fc318935ed170ab96e2ec949815044c413e3ec2a5490da5d8b714b5ec5258111b5c4508d39494c5171891f68f8418bb5042ecc714524cac9aa136a887241248d8c70771b45f89b126548750b7294505590a16c4a486488d90a5c8538aa0ef19e5d93a23a3245b0bf18e4f87185497624c91af66043c88da8a17221c408a109d3ec38c7d95231cd502ecb72845d054aae2fc6a9328b95158445c639551ae27c538e317e9994d27225e35c458bb14f2cca305d96e474978870ee2cc5846485d85b8a517e264a91593ec4a4cf19227d570fb10c0e68d9b62363186a8b62366388fa5e2362363c96617636c1b8b31f62c42e9261312528da668b868a721724aca31c65786885255717e164b599914a2844c92f1022cc6d9a91922922045885d99236c5988746c2ed4112f274324670264fb4bc5292b0d61643e8a10ba2fc64885176224cf45c524c70a65348f95127228c910850aa96e4bc3448d89f25eb08913020ba9894115724650458ab22ae46db10a96741c65baea1e41c68d97e8b94d0bb18e6d4959512e4298cf0cf264598d71465a84fc979532be39c3caae5ac578912964cc498bf1b68c82ecad867a52184a28d4ae21c62ed990d5524499331661762bd1b09319e4288d8458b12ecbf0309aa2925da620369668d92f13138ca288932406124cbf13e33c9796a11b2fc224cf16a1748e8a52444cd1945c5194d2a24e4ad))))))))))
(br 104
(br 148
(br 131
(k 8 24 0x6742d49f1de52467840b6219ca29b31320bb59c938eb2164d4438830c72a4a88428922ce46c610711522dc6d09f10ebd84e8aa2e69f8aa9de6a885a5e17648c5a8eb1a65049788351c61d390a90d31762a41f4b110b14a5a8cb5545c94125e0d69c89912351cdb09907d2a42ec579122e41aa368c70c65b8208c208f2dc758db1742bca115228c3d13214c61d4914133c3acdb2ae11ebd93f21435442ca110b2646394115c1b43bca913959c659572663ac28c992f62a2a4aee1462a8ab8af0d514c5193f0d50f459c150a3174a093572417e518611324088710b14647d2f10b06328c6594719e21c758db14e528758af17617e1cc9187a14c3e9470d6204204a30831549993e0fa5899217e48c16e578bb3543548717733c4084286a992a086a9b615429c184bb27433d7f0cf1b62bc4e4bb1521ac638812a21549f04f8d52ec678cb11b31c6d857a821544088a152a38939494bced)
(k 9 36 0xd50bb54c5b4e7050cd52da544508ef0a333c598939712b25b4a889b0c621c4984c9de4186a88331c264671713ac2fd9d1a62ed3904d86aa36534ce8bf2ae1ad3926619ca910208d9465ecb70af59ca984928a5b90a1323e8a10ce2365488714a20439c28ca796e4ecb698e23628cbf1232a27582dcaf146678b3881236938a98eb1524ec24c8b2ae33cef1531120ae2fca31aa5d85d8214a10a33547388b0fa5b8aa648648d524639c0b63ac998cf26ecc8a30cf16e32539145544324a916633e7385b9024293e15216e33d711da152738358fa21c1f85510265873a6a2c433c738b98ef13646c508a9861236285713549d44ca481c9352da2c46aaaa02d65796e16e5185ba462fc759921163ac639ce0ca2a4ab9450b62cc7586b27c35457cb713e5d8b1143275131a636d1f0b796ea389ca5e2d40da31c490c20b120c9d0429aa2dc5c8cf1622fc538b31966484d8621329a81854749c19e514832d42aea98b916a274659410b52c46a8870625d85d9990bb5345a97127c49c4d8778b52152f0c723655c5286d8ae39c46c990c932c5c5471872c44f85d86b1de2aea386e2aa3b5330872669785896a54a2e19e1323688996e4fc9b846c852fc214ab8b716229c2d8890fa65828cbf29a4fc2a4cb19e29c32cb31f644c830a50429925c4a305196e21c6d1842a57b0a306d324ef0c94cc3bc5b8a711e5243e85b8da0be4ed1b31c33c478c74bc151174c91722c44c93514a534810a71270bf2149794631c4bd4b162758648b718e2a85b81b8a30d64ccda8e71432c4a90a554428ceb0aa4f8b89a60b893e408cb2365a86451b2925c44089d996504ac96b09f5844c92f27423627e106778cb2dcc90c6534438b916a2742a4b12ed0b))
(br 160
(k 9 28 0x4296e0b21ce449aa1766aaf21aa294e72565c9251961124c84c8b920448c9393a196af82757951469c5f93f29e57c77a764cc295511670b75445989d2864ec5daa62e2176649392ba56d610b89ce4ac5da7a2c42445e4890912e42ed451a62745e5430c91de2dd610a31aa585253b44ac6796a2c22c2a18c71ce764a99c90595642486aa72544588b74d40cb2dcc912a2cc4d8529721dea485505c936489a926a2564e8958649d69384949d27c66459d2b5644acb50ab96e5d8249628b855c919451765b93926615d4d4778a316e52cd525e2722ecfb19949c5882e4638d51265142896e3ac245352667385d9b62a6a888b96a29a958d347c1aa6492b29223c91847cc94bc4bcdb06332c48c3b46d94647c6995f2a64bca8a7224e8b8b51628182dd231753549a8fb1a65e4b59432a24bc9393951c246578a32564ec7d92f13b2463b4a39b628e36c9d11217e49ccf09d0eb3553512732c265450584913b4bc95929213e5c89d11228e325351572bcbb13531c4bcd30db2c218e7694526a5b84f92b1125a8664b91324d45b9512b258a0e0478cf244b783132449c9f0b93b44a827c912744cdc91251723b5810991246984949f1a632c248990a34f4a50492dc2e4b504d4cf27e4e85ca0e2dc9e8ef29a3252b0b91a6448ab8b551c3245c89d2ec27a5285c9da5842e49d29640c2e4bb11751cb88679173240e444af2638cc83d1765886645d8c92e4b88b154453438631ca317e23c8195f28e55d4354d0b)
(br 152
(k 9 34 0x2168b9532944f8db19e17451ac267493923362664488612a227445c590921e4a4873a7247c295030391529281ce5baaeca84e8c90f254cb1064ab22443c90212229458864a465149b953332524ba89d1f640c92a860a92149c88114a192c69250b22751b0c91992b2659250c946c1e4950926a4428bc9222b232c929030a946c2a49118e204a50aca1646c2e88f0ca1e49289136a45c590bc94a3084a8812064946984916a27c40c5a94631c488855249c85891b13e6d4d48b712a6649c89116a5e4fb10b54445d1f53448c2465492b19219cb713e2742a86d10260430873a8e494cc8ef13649c498cf2a65345e419c418510b11942dc610931b42c5330c75344d95210a67a160a69064cca913e2bc9d9b627a3244094d2668b8649222462754909154428ce4836af2162a489222e8f887a726a81428599255c6791f16e45ccc89d0d552455d5911716e929c50792c410b2c48f19e1625789b13e564928d518e184698591662dd4d14d5c4534a5024d0b1f636c9391f19e0e57913e354928a50b2664910fb27657ca391f29a5644a8b74e4ed)
(br 156
(k 9 27 0x1230992be17244cb70c726e549531a63bca894d56448d0715136c2466da0618d36c758af17e2ec6390f2268f87391346c544898cf4d4af9134f44d5790e76d4498b8aee11e4f84f55358423d590eb3bc4ed5111333c23d2f092236a694724e1768f88da062f26d848c8f41c2dc1ce89a9a1544f97220e9b88788f19e639920b88ef0e70f211b3162445798e54a6a1ce438cf136bc844b9216e2a477ab212aa988d92324e27677b1a89820caf891b6a4487910e2444a854a6a095286284c189119227d351430e48d9732ae554adaf23bd0f10f26aa881961c93b5e45f89110a1b45c9531366d47395931a5c47d9322be9e821e9aaf253ca894927a564c692524e26ca689314339d471b6099196879354bc246246c6ab22466485112f5c4438c7226819aa2460b31a64f85c9f64ec34d2f43c6b4b8a3e21e3ecbba6a2b22e473123534265271771b64ac9a8a72e225e87a3625e9b85f8a72ba918bb3065dc7d8d30bb57ca884ca6a26a5b955155564a792f0a314a2a45395525e9da1e36c4994d24ea984ec21cfb14328c5291b0aa24464852a8e27c7587595e1766792f17e13e91a1e17e4c89a9de24ca689b24e6a848c5351b1a64985c9b61665289190e23e92854c9331c6789791b11b48d072b28189a91b35257c5b8c093249c9784ca7653cac93739ced)
(br 168
(k 9 26 0xa56c53722647c8394b2061cc5d9451aa21e27caaaf214aa98528796543547685951c2dc2c8720af2241b4ed0bb1e4564210a56548d83928416a25e678db0592dc3988794b4ec8183d0aa1b5591661747689532a4096104bcb55646a895176a68859221245342ce40ca99132942d52b23e155590ed27c2046d05653b2be47c8189f29a519aa2bc5d95506d9aa4897228e5c54907912a36c768710922dc528a14d44f92a47c6591b28e0741a84514e2fc9784d09621c5c8b32b21f427c42c57ca32dc5f89d97217e5286d90e2cc47d2f08133cb08518499daa69472142245648f8a73544a8ed15419e428e72ae44c8795e0bb0fa4aa6a1aa26a2ed0b15e1aaa38cf1ce20e2e54d10b23e6d81e5353bc18d5311f20e81883a5e19e3b4778a71661da5db321aaa4887832c678bb6c44aa162161294d19944c8f93d28ab892210335412251829d3b2ed0b1b611ea388795e21e2dd2f0b70911aa6545d0e251c8112f33cb08da648bc91321e41c2e8db064d8d28c43d4711626c248478ba28e9391f10b46c28ea695e192194878af0d56c4ce91323e40d951594bc1f5351991aaaa818d1b5242f2a696a3c8a6821494b1)
(br 118
(k 8 28 0x19e50c5dcef48c13287aa620e3aca18ef1b65fcaaabe1aa54c6d9551541d687a8e28643cfb04f9556b47397f2a651d83051a1eb885850f564286918d52e2958838839aa51c92a4e32c10249c49ace1f47d8b311e5d49785d9de8b88792534d9f2cd0f3a255c958d30264b9494e70a2172438929b613e638930db17e589070b918e22cc906d9328b8cf9961964ac4e8c710e3bcd50af9deaa8bb02793718ed792b1a632caba8e25e51c699a92b224c9589f18e4dc879615745743c8bb1b15fcacb0603590e548891de1942a9b114318465ae20872ec638830c243c2488924a2645f8548c928e1945993e32c8509594618e6a92f20e36c658c90bf2c43085c8793ac8b8d31662148142c43c5551725e33e7d92724613a328274990f249ccaa0e32c1e459899204a38550ba18535042cb112a3c92f0a3214678c91021032c44596132c6986a8fb1026383c85d90a5bc6393741c42cb318d2e54d)
(k 9 25 0xb32c22e4a2ab24aca9897b160cf5642109d25e6d8ac9f619e8185fa0e1664f98d28646c534a2af22442368595f19e51438a4acaaa1656c5c99528a83865a064bc53457d1b45c5348db6211b2de4dd4d0846341468591725e48c458b9236a693212f23c5c9454942e4a290743c09f0e743c42d25194978af16a21ca91366c41285d28a1541e861102b881693a588858da42ccb1148d9814f40a84c8ba6c4ba9951121543e9552062ea46d7912f3bc5e50711b534174a68a920ea1840a4e3622a4b13245c424e0f4638af33c5893a1142a8951761343085d19213abc88910b10b46ca98c922e58463895534324e74d417e32aaaa4623c678db10e27c2fcb68aa9de3ec5352718d265170679f69a943061d355544794309222c6354d2562e47d97f12333c3bd4710e83840d1b1bf45c83a5e2862068ba4a20e3bc649372fe4ac7d891a5e4d55908188e09b45cfb2f25ec778548ef23c51d431164957106491e1222385895514e5c44c93a534438268b125e45c4394d28e224b90b11ce7585486a1b67d853a562566784985197e638a384b0c617e4993509346cbb42cd5)))))))
(br 100
(br 84
(br 152
(k 8 25 0x43cc1831d3b0d542c8eac221e4f51b2ae12a4884f8a21e57913d12a5653910b2b427a85a665388b1792b255cce9532c24e46552324e2b4c191f17127ad6aba14e8c8aea9a21e5284a90f2c44ac22d0b1c62164accb1b66847d14713f4ed4f10b63449c9595602ac85114cf90b6243e9a9292474a68ad8b0a7a15e8d8b129a38c939962161b8659570ab4f5330b099629c8e9220a532c558db09a0dc4f8bb2661b4a48a9a166a846daf2ea244ab8a731c4ec27a22aae1266589f0b35341c8951573541f4b10d55fc4f5270e317346c9f95f2ea2ec8598e2368e96e29a56a2e23628c9988599645c5888b2864ad03)
(br 88
(k 7 26 0x21e1c43e8d51190e33543e89f382244da84b55c286ab8ed0e232c6b90716e2887910218446438aea12a41c7681d31a2058118113e4bcab9071f45b8930a21a54d1c62ac408d52e21e8a4ab20719811f44989f2763b4bc82916741c2881d0e2a68b72b2354211491142ec5589a25e1226587d29453887865922998aba520c251849)
(br 176
(br 140
(k 7 17 0x2dc2ac60cab95f2dc6393f44c5393319638c2ad031b69a91b2ee24446cafa1e21e57d431ae32c205590ed6348e85b8af95346cae8d707122c9493519629d710b72264a89488f09a56a1626622642ced14a264568a727238c6d8ab24e40c9f05984f1a14ccb698d43c5394b1b62ac71a5e13338c44cb736a2fe658d095a59c4747717f63431d4d24e24517)
(k 9 30 0xbd8a32665649a98d0d74bc1da4093523a8383688238c4594d04991b14667c9b93b1da48c9a8da50c6596d14a2368988b84d4990ab45c9f92f1b49b876a8629445ccb17928ca7aae5340da55d351de4ec29d3d17b4bca781b57b47429e3b46d59ca6855d4f294b5836a924fd07052a162644996d14e27c25e50d0b2da368af06d126295071552928b8e34cc1568589910e27c54cb71331da8389306d08c4582055728c5294d0810e24cc97a3a31a196284c99232ee08ad087d2924fcb88bb29e5fd571534cca6a2e1da1c81ac7120eb690a9489491729e56420d071a131a53894a3a0e4458949da15e899790525749e877142294d512f2da3b55329232cb89892ee564769372864ecbc8998b72f28595d29eab850872266102858710ee1251d24e2ae54d1310b28ccc8a70dc1172dc45c9793d2168d83ea0e1045196d0d708f1f4a70a73545e4511173b52931c1da979352861e4ac98d0a222c4bc8520e0da6594d0828783b4a70c28181c4730f20a64188f2921a4248c710a2dc4397902fa52624b89a129a13c5b89310e45c8121e15545c8986921ec6835c9313e204a104c8821c820a065d4ad04d27a4889502ed0712350c6134e52c9d8cb09340c9b89f1c631c55850c8190717e6d5ad0ed684ba88b12a1f44f93711e38c6581f5072ac5292210315631c27d0f16e7687693508c53c4f2da388768bca0e2858d11b14348d71091a3a4ed270a713b47463971116634db0ed5642069193724e2ce8e959354184bc93544c12f5c4af8ab226355231b628676a7a29e2268e8ad2e25ac6a8ed25e4fc639534a539))
(k 9 27 0x4ec565391aa4bca197b1174f4919852365d444d7911736c8589c94622e9995d20643c9598919d10717917cb3a5263876aa650c5095916e32c2ea63a3209a41d0f0ee16ec684985714e51851a560fa309021da4ccd50a34e445d6d0a4a362dc658492d628cb69430e24e53d6044a8a505e54d26a4e4d088b132c08bc9a11846a89509562427a5e5391aa204aa9da4bc368112442469c89126a534c681685d49cb320b4209594645f851902768a71192b444cd50811224f48b13515a1da25e36c5d89327a46d170ed22c658a31ae3887698e26abc85694e4e52906d93d1c4e08830b2214c688b8c74a42689f0d222cd497908f3545e5032940ae4f4918ab3b424ce73521643498d1b64ec978a721645cbc92a0ed14e3693906a8ed0a642d29214458a30d240cae897a1e24448c9528422e4f476885a8632c2ac6592f1aa4c8ba8c2534811164a45684112aa4ae204e47d11ebc9420fa8b8cb1464cc4c8ed09a1e4368591aa524a69a909214439))))
(br 72
(br 164
(k 9 28 0x6b2620db25e518aa0c2a18d70fa28275885a5633c1462a93e0aa8785190f10f42c8b0a353c28c998b394e215190cb0a742c8c93510a27d1706a94e116d087d20e2963a93903a5343553531c43c4289323636c2550b22e27c588571722ac639660da2361ce518aa36c838539aa4c432cb313531caf051a1648ca88e318e50c999412722169382ea1e5348f051a324ac8793d26a1f45785593e4c88d85da1640c429330d553c40ca319e2161d4479171ae1f52f08b9768782ec8f1ce5e48e8cf1ae4bd4d0989769f885a561173553510b0cb29c818850cf4cd5105193d2665050b29a638539611628c86a887a3249d39048d4142d4311d1aa1f42e92710a33c7388f2bc2ac40caf17628d07085a061b47390f1ae6344793f26a1f43a91720e4649911c48c40c58a6a52c9593f1c61466d82651b2de4dccf9530e6514408d71f4474eb1475549894311e24687887a662cc4d4e7624aa8732065cc5c94530a604b89612de5ac1f84d10a5b44c95f1123425acbb45c53c2aa6aa2e29c98881aa228ca3971266c688798e2469e88d851ad614e6a9072660eb28d410852ec28d270eb2568b85391715635c939968586248e9395ac8b8994646304ca161562a65789923a5e4a89332061aa5393546c3389998e11e27c5d8af2468391910b23a264719432ae15c4fa1e23a132a78d54e41d64789f4bcef)
(br 140
(k 7 25 0x4793ea1a6a52c438932cc2cc8d9321da5587d10f4bc28c8b1c621627d2b0ed4fc54c979de1da2ec588b915e2ac9f8ef18e1f4cf0b09da2a6978e31569c89a91353c3acb59b614b42ca728e28653c26a518af29ab58b140c38c5c8c725e3b51d06ec60d1b605612a251ca596d28a40d331611622bd1711b26e4fc8b8519d6514718bc94a13539ca392f26642c515172c44c8bf14e146818ab10b36c4744bc6d2bccb)
(k 9 29 0x6baa631cad9870ef354a2a365ec4f88d9b65d49f8cb256858d6a6651cab94f23e1ad624ab8c3aaa65440840baa2c4a2a2e2363554d051a161de7694540c2a640c938af27e31c959daa187784fa1645cec95716253487a3a0d542c8b86210f22e6a9230bb30252c9b96f1165d43898732a3545f8b11b617e8b8af0a743c3bc53a068d88baae0a742ccb29ab8832ca98e7023a6a6a93b246196a688f2ae1aa9393f0cf4ad131b62c212aa68932ae8b865aa20ab44cc71174bc1464ad432262fcab8d728a31c55823cbb32d0b0638818bb4d4d525e55c8b92b2628f8358e30c497947c45917354989d92168e86d8af14a4bc9591f0659da9a9510aad485592f1b650c8188195e2fc599a917642cef050c6d11e3bc6bac229458817d993541b47708f0712e43091f2ec2acdb0551f436c8190203883759c3a95628c478831022e45f86795e2942f98e2f2188578611325440e8311022ce768cb27eb78768d70d71f49785f1021dc2ec5191e21c418cb07d2fc6d8b114a4aa0ea083bc6b8cf06d26a768cb1c64bc5fa1e2ac4d441c9b973302778e327e32c98a3a256196318ef1c6538265351ce38c7796627e54c3acef26291848c9f1dea08388ef1724bca08c72368f8a1877a4693831ca736c27c5f88f0bb3bc9f8792a638c658a516613e518a7063354978c71b64a88e8738ab22c9592327e1a46a89f13526448ca89de13293823d791725449f92b12a38c638cb1790aa04a9a93b12a1d4a69aaa0a2609946c15e6a8993860d528cbf4d45986792a15e0ea9a98d2a236c22cd52625585194e1661961465da3619c1889513e2866a85594e20e6789aa3e768518a712651c428ef13e354e314327651ca092f11f544778e32c254c899315c49b8388e616128651cc48a15e4475852e41c43549d94723e7789a94636cc740d39)))
(br 60
(k 8 24 0x43c1c4ad5449e9791723bc28d0712a0c40e28e8d52465d86d8e750c14a8189938662418a4e166c684596124636ceb1032567689a88206128d0b26a474b317e1546a8408b594f3acad11223a08b3ad0b2e415a2646788917213ca5a161887695d49c36c77a0e0ad28cc08439722a23187d12a224264ed0720c47784c8da51503027c5114e32c428a30a722418aa25d826475ac28b83b89310b22e49c8b02a9aa4f85791e146538cc85d1f429c43c8b2b4b1082a489a9513125342cce744c0a65191b27e2165d87d1de15a6d84f88d9768b93325e25e538409da35c5846b8b114e36c5845325e5789a8539de32c6b8309b683a520e31169488594e034ca95d22e1143e9351aa0ea9e8391da2544493914a638146819172c422c8e96627c2cc5d94a11722c6795d2b413e4a87228607240c8b93960cc70ad1622949c8bb29cab8769de2bd31)
(br 88
(k 0 0 0x0)
(br 66
(br 99
(k 8 19 0x3aa2e464b596126622e4cd0b1314744c54d2b241c9799911215a42c45d1b09e57c59a2e59cbc90b2d655cb896e1423e822a0e21677a521023025ca920951165b8b91462949793320641c42c530faa082041aa458e2a095d2364cc97898a1e40c839191411422549f92b2ba51c8c8db26240d4f1b121e9d83e9cea181de2dc8b44c2850712a5744c4512065248ca723021d4216a093b13d14698851a1e2168b8a0aa6302a48cf25412ac08a220643ca0a722bced)
(k 9 33 0x408c24385c8d62ac8f8e72646a8e31961442b8470be524418770fa1c4478498752b41c4892622621de5592a1665281b48927c508859ae10b1d4bf07536c23c5b8871c640c2e4a4811a0633c8111d1c41d52b1033541c85d1410841d4738cf15618885ae20e22283b88f19e2dc891372365c4738211aa2e4679592724a4b08ab062528388369164f857452916988459032842aca489f206768898154679da1da39a062161c93d1421da598678930ae22438a1e35c950872764bc67845a9a564599290b9504b88951422acdb06b0cf4ac33d0b0b73ac6a8a09ce4bca485710b1dc204cb0d536c33d031ae29436cab02f27c2046b97e4c94617223c49cbf2a24ac9789f26642c568b741c28c1c346d031848c95709596653c76a1e5644ace70cf23a564a69331ce3b5130d5049966a997728e33c7392f14632c4f8db2929483ac28e779425352919611e8c95945c14a779071490eb50c8397b18d4103088911e164ef2561cc419511561d65089f19628cb71172a25249ca621392822b4eb20614a40c50b3232c3ac999b61b6ab815a948e72a24e461232b890f1411dc518568a622e4f83a8879264587790322e5645086d21e5849c9192e4024891c4af0a5129544a08d529223c5b83891b27240c94949071354ab0950e41c4690ed27c14d1648b0da2948b9412244a4b311b19622c2950f1665145b88f18422c2bc6a8c25c81b4758e22e4c08559da22e878b30c460485855c9560c1f4390d212a9c9030a51da1b48b2829887789f1393b4a0823d413ac3b50f06283853ccc9de36c3b90f12a574599032163625453115722cb692b28424e1c4738cf0e64a4478a521644c228ab12a14d412362dc8c9310622844f90f28cbb))
(br 99
(k 7 20 0x25438859892a08a71294645857908ca961463889495a43cb0ae2252d281ce4a892ae8355412321c5591416845042488712646c22a061410c5490389163b4518a72c25d8d88a210b20628c494c4124988fa25229c9a91d2060948b8752366c40c9070fa2dc4494211216e16e5194212a769030948e2a08d50712b43b5190a216e39d314e435a9c83114e284b9)
(k 9 28 0x13e1612b477856aa21f42dc892b21044084ca924a4718d711727c6daae15a27230ada1325f85f8cb96e36cb908cae245d2b1932a2988264b70992cd410db28457454d131b62528b8bf2ac36c558ad11b45c6b8cb16e465270979b614e0e649cb316e154812264ac54c6d92b1aa1548fa82127545a51411411aa30aba04bd0b21e1343b8835847196636d3509a887264810ee20c7188f07a5985507236d710204992cc210a741c36c7110b2240945c85d1aa4f83992a0b318441127093a26a09291b62e45c4ad21e2a25054913541c310878b91c44a54101cc894d51311e113264b32922b46d8a74e436c42c8b16643c48d2b2663b4a11412a64ec558b724e4ad310bf12f12f5046d97235c5985395a1022a81d46112418c391411042823892a1aa475130449562e433c991ae2cc5398d15a9c856aaa2822053118314e50a0651895887a6a43c9b92911e2e453ad63ac658b316b4648d9a30949de4ad4f1611ce33c65971226bc8309da9c81d69c9de19e4ca0e1663bc4e4a114eb78598ef132a585998d23229d270712322844d5512668188e93525e6d856c598a15849a91b2aa5649e8598a13bc9390345c40c23c8b8cb206308e713e2ac6a830a0e1f4208895242dc4c8cb1aa39c948ed049a0613240c8b1841c48f1b62cc184354ef26a2ac4f8b30828b8388faa0840dad15a9895e04f9122bc7108a0ab2dced262262538411b640c2c276a0e11e658349661da518458a3184505170a0a725445056116e28c94917332114578350c23a829c499de20c3b8b30ce5749590b26236c2dc9520645c45c9890728614c27c989da4784488f28c459420615048b91b0ea3b44a5612e4bb)))))))
(br 140
(br 88
(k 9 28 0x2860a18712664e8b72fc2fca91765d4958a70b72d44ac5d42c2dced11355cac88d95916a17e818e32264ad2510b53440cb91252a647c988af2064cc48a2e47451828c5689117251445a1653c948a715e24a2a5172661765a91d2ea1744c9b64bc23c8f28a44c998ab29640d170ad0ee5982cd4d2442d5790bf13aa18494b513a25885a5e13a9a8309d622c5788591736c4bc4794610b2cc5191316f2264cc558e345c1848b28e4ac988db39c17659a521b628673a4e0a52746d9ae091166b7859a862de4fd3113546c6b8db26e7684c49147446c4cd170b54ac8188b9332b26d8a31174d48985da5235c45d1d08793235c4093113f26e5a89d0994d48e85aa521665b84893145c558a70adae244cac8d715692a165499613a2e2a194f252474a38d71b640c878ad94d2a653c6da5e07e8b96710203093a9a9332ce2e4ca92928a474a69792b42748b94521e59c2a8a3102115892625442748b11e1455345c93725254c6d85322650c518452ec16640c458db151244a313a5147d0ad2dc2749995d2062dcac8555d451c4e9031b62bcaca4a22e22e65843a161ae6d84793e49c54d032d4cf)
(br 92
(k 7 16 0x9ca3a29a0f2495610b750cc895723685834d0b51c33c2ecdb1a651c76a5205b99eb0a5e23a8185d854a9a1c6ab830a5e47d170db39c31a3b4cf23a1753b46d1526045f92222e244ac94d3b4979253126b4ac84f8b71c4a18cf17636c9cac20712ba21c67ac24e840a3a6c4c7)
(br 168
(k 0 0 0x0)
(br 76
(k 9 28 0x54d0b524a3865b164dca29952522b48e85accb0eb2dd3505997e8d8a99a613a4d4374a4cb2a42a4950ed4dc42c4b32a1dc2749f0bf28c4a4eb0813bc578768899ce5982054354c2cd2b13546c0c495b6221632c2fc812ac2dc4fc11ea690285859a5e69817c6114d2d44f87306226ccf0739529cae208dae254c738b8a523b48136c1a6678a915e1966da0619640cd710f0a70a334ca910646c5a85ba5e40c9485ba2e2ac34d1d15e17f45ccb09d15221c7589f15e534528b52b40c456b6219645c3b90310a2cc9388e95627c510b51042d4d70b310b32cdb10f1a61b4cf10f2fe2942884114e3ac5791d15235c7927210f4d42dc859a645c3b8a72362bc6592923a1963b52f11d1964388b83b52f10f42c8e88ea5259842cad3bc5348f33c1da858eb14e46c699ae0d32b45a9b60d32a489a7215e4750318561065a1654c978ed1de27c539351462a442c958978d730246c4bccb4d442c692a66349c876a3a2161a6399390ed21c4d8eb1de5245486314e24cc59451ae32c4791b43c2c267a060cf1843a9b627cb30274cf42ca38a5316474a987d10f23c4f89b14e13a558ad1de36c8f8eb1528b85489d39c0614d49d0ca578bc89d24a23c3091b2fc91)
(k 9 20 0xbb1b60ab4a44a4b724a858659353225342dcc708f1352fc5588e98e51d290ad2742752b0cb43c2dc958a710b36cc093e09b32c6105a95d302858cb346654a194f2662acd31611572dd3124a40845c5c52923a1348126218455d7525e102878bb272534e745cb087129a28c1968ba6253c8e88b1791025a93905b98e2965aae213136d030db1a635c5fa6611645ce70408b50c2b0a2623a2bc204e743ca511d09a902858ba9ce43c204691c64944287391e25432d8d22e488b889a8a5674428b895a16e92873a9a1042dc612722e28e8af1221225d8b89a635c8909596e2b29292f42d3f494a794b27250c5aac21764e897a6e2c210b28ca688315e51c5da1e22c8f0c208e8e24d4b71462e2a38811614bc10285925122439a618e2dc9a95f29654c6b95633221ec18bb23a55c9c8d32fc9482450b11f4ad17085a4a18e5b92915627c8e9531a6244498a724e4e4979b61532fe5744098e56c9b93326a28624cbb96b26e126a995b29e55c6b4ca96b1ce5c49b9572564e4a50c28789aa8e16e9792946c10234c9f23a46c2054d44ced)))))
(br 152
(k 8 21 0x47a4a1760a66a91b1232b4498474bb36c354630ce204759223b54916a03d35487875075494ab94d23a23a8d8ad0e6184490db54433c3a9461b65249292b26e858eb15e45ca2a9a43c23c43c5da4aac8b793b166274a29ae21e45cbf0aca2eab91f10310b52487865a2e4ad1b0a495a8e8f2256354711992dc40c39cbf09f97e5b91d1432562928d93b26622e7192712b28c4ecfb26e4fc4acab9b62568189292222e2481c51b474cb09294942cd714706e5d4624491b624c91887a9a10248848a3a54c45d3310b4fc4eca68915e412a488a708a1344084952443d59081081194a3354a9)
(br 148
(br 92
(k 8 19 0xc70cf2721426a8811ce19e63a2636c9f834cb72862fc5687787791e27cdb1560d32b4cf11b63c4742dd571762fd7b0b74fc50caaa5e2f21765548e9526aa162363551f05488da3a6d8ab2aa39c6a851a8227ca39592463b54908d91d31c5049fa162b4a389fa921526a8ab2a258430976176b992f036a824bd3913f474bd8550bb46c185490bb28e42d5114127c4745a95a04f2ae46c9d89f2ce2a4b9a3a409b617e292679231d6274548a714223a27c539b61264745588e8c2698bf8a8a926a85b95e77a0e19e15a524308991062c25d98d0e26d8478ad19ea68bf18510231c5496e51c285810a906e284758bb30251c2c9453544754145c354568a313a064a88408c22cc5b87113229ca08275490c4b1)
(br 142
(k 8 28 0x2b50b03cb2254c5296b49caf9c12da2dc2fd6111732c6a90b1613ec584d723e549391a64fccc9b13223887789f1ce3887697e549c90f234c4c93f19e664d89912922085911221645ca5883a6e38c8d85b1d616a8f93310a34c77b020a942c152a58cb29233c7196145c28c991de6c49cae215a598548519de39c698cf44c6388985ba162c431d3310b264718eb1f653447cd31493b431d2f07d39c2cc588db25e3ec438e70ad2647685532c14d2a5812248106588b9aa196355070cb44c24cd71162046985d8a4a7e859522aa7386a91233c6106da92a0836c7d90b31c2edaf0c729c41cd30c24fcc8854b0229434ced2da4e44c8538b708a22cd51072164fcd719e50951)
(k 9 32 0xd741c8586d9764fc8f85691b45c4d51328e2164f85d82da2e6a87d9173ac2b45989f2fc32c6790236208c45d551172fc328fb2822826b86793e47c16e67a0e2aa2fc6b87149c2ae9a89f2ec17e9a917354216554a3a922045d8620d51324f8bb16646ca0a264e84f88b9b6578679071ce42c46c20d0b22e39c538af13e2925d8b736c8996a1320a446d471ae2cc2ecc093e1068982695a06d8464e8b324647c8b91b0b66041903113c13ec087a09b1025e45a8d728218c9d0993ec6a93723e17438913184184658d719e23c4388115420551112b886a91b1da2d416e3b4d5584a39431da22c5a8a71324f4a395f2d655d712b25347796120446c7797e16e55cb125e49c3ed23166132a493f0b70d50c746cbb07151c6584929a1965893315360406931cb72d42365d9ce2642ae5b8cb27e5243196b1322aca397e29a0e25d8bf27c978d3863a96584a393f29e524354610bf2645a8cb1265343c9332b51711b16e05596e6a8932668b8b528429e18e15ac8a9649c51cb51662ec55d230d5604354fb0b52c42b53345c5189f2726d8779a61aa6b85dd6110e1423ecdb0b71426a835ca118e4f85d8b717e3084f8d560416a6d8a717e5ec4f9592ae5888da92063ac2349332ee5246b18151c554ad0ab0d336c810cb4bc2be93a7e8382cc5ecd309f1de518b505116624cc71431a64c8569964f4b73362e216ea58978d518eaa9170ad32c20ca50c26d83485684f97e409590ad3549e94d39c534ab04090617e5a9620fb20e49c899851c49d93727e604ac9491175845388529a32c55c9f9aa28c528ef2ec23c24cc71a62d427850a5e2fc4f8ab14a2c235863a6a3bcd742ca9)))
(k 8 25 0x3694111d36ca684c9ce282c08790a2282a8839c6130243c918cf2b26343485127a264544a129425ea88620610e23696b16e24c289590f254452ac207510733c288ad2468e8931a60841894d2442f28e9611b1544559473021a54911d2a44ecd698114239c97848cbb14634c509f60c4428c0932564285131591645494d099184348899510d24945088ea1e575610ad9de40c4d8ab3620441084d14a27c449570226ae9431d52328e2096d1b654428a826a8d6836ac22cc63891a7e0c2ae88eb622be9292725647c1071324ac916b51b091634d88c714619e4c89313e6644495d0ead695914a818791ad624a394d03cabaa88288b21072445f8a51aaa0830a92604ed))))))))
(br 156
(br 96
(br 115
(br 128
(k 8 17 0x2262645d828cd50b71aa9d9a252427d3f1232a444c91a8e2561d51913522647c3e89d91f4ada105393b264658bb1c62b46a8a20a62565493f1a4a72aa1c6478a111948c2ad1f05911e0e45094605251c910af26447c9a9d617638c31a1e1d66888c93532cbd08797a5e46a875a3e4fc93a5e2ba4bc2fd3322626a538d107615c9391f14923c349452cc2a65589314652c658bb2762325754527e4dc6aa0a08faba344c297928a4cd3527a14682868aca1332f43a90f28aa6855863354c7)
(k 9 29 0x14f475492e226448d2516e56427c65a8e24a5245b88711e51453b0a17a688979aa14953d4d0d1177494aca5616e344ed1494eca98284c726648c5185e8c70bd32d1b11b2ec24c50ca335417a999c62da2f49d94f1c62cc3594529c2562ec5e9aa17a8d8e31553514706aaf22f24acac8fa2b41b56d29a1547085eaa249ca2a6a2f291858c5e5254d4a28b92ce18e0d43b8a311e1347d5046845092b54c6845e9512cc2f4a90499aa5345e9a224a0ea5645194d2ae51ca28d15049931a08926a3e96d13e2e44c8a92a21151d0d512b0a1a9e644cd93b2b259c598a14d42f44ecd53452512b48c31c9319217a4c953152b8892a7a898474a38ed1928d824489ace23c388d131c9d92528654470898a56192a989896723e4944fa462ccfb1128fad6554ba8b31520fabc89f2a25cc9b9412665344cd1907d2664988c8b32643ac958bf1c691891b1a07d2f4a089a1c29e8fb44c988c925e3b55d0b914e13e4c4d52764ac8c8438ba10e5e87f10f55c29cd10d52dc5f873059a1e63829d0f32ca3891aa65bc9ba7e06396b2cd3327c5b8a726a21ea9853aae31c464ab2d618e5794f11924c2bca2976959470b921e9f85c89f49c1222653314e4fcbf04cd5321e5991e18e7d8a192712b5745f93f354514cb13f0ab2cd6f1432321c26385ea4e54c2ea6e1252f49f87726254c63a760c74ac75a5e0454ac7695929e50c9d8bf1964dc9395d1f65487684489129c32c8f0ed51c51cb3a4a24a708751aa2dc32d430a72ec23c930bd26431cbf09111e7da361264fc59cb347505))
(br 118
(br 130
(k 9 28 0x24e28c658b326e07dabe34c75a4a43c6393e66431c8796e5749a9331252e413663a56095966879350c734c7d8cb4bc49c97a8a25631c93aa618e498a926a26c568910be62cad89aa564dc7da5e0fb4bc8f12f29c0fe75aa62a6578a997618e2a5772e20c64d4958c72dc16658c9310a1c43286b0f2224568a995e2ec5393b19626cbbace26e4eca98cb40c1744bc8908440c6396326654d4746c18eae8d3166276778b915326431d65093a76818ad13e26641c5f8934d427d2b08d91e2fc2f4bb1f62cc5c82111b224959525585c5472760ae5ba6226232426cd328a2a62fceb14543c2cc870a924e4d4ab24a20610e59aee17e29c478479d64d455859a5614c5785fa0e1729289b12727e2ccfb27c0e6598a291e2bc1d4ab0852fc5dd253bc34c3a8599de978b29034ed230b316e0ad28a0f45924e5743586d1924f8c721e11e5784294e4d46589b17a11e34c7593718e3245b90f1662b4539520e611e698b72fe41c6584298e49821462ca924c5d9472762dc5392724618e40c8f46c1645691b20e664578a71364d43688d87590f5fc9395215a2146906932c11e3897a4386d44328e3843a951262174790168e22b41c46d3320c41c83caf25849884d0aa1743a9461940eaae8a92e445)
(k 9 26 0x8e953069a6a59d230f4d317650d352ce8d94d25e1aa8e94928c27d470d35fc3ac9792b29a26a4ad1b54c2dc4d4a725e51c1a8bf10a24c638ad5149b85191e09b952758bb1324cc9794d1469e8d085da3a5c89a863946244699372f446c8e88eaee4bc6393614731c9595511e534978d127e7da1e09f28c4d51b28a4dc9f89597226a16e5c93734428225937172778afafe4f47d89d88da6a3ec4d93727a6389a93d2fe3ac7d89318e34807548c8f92b67c339b528cbfb1217f1f4b388f0d64dc8793d1363eca1a8e54c9785b857dad2764bcc710e27c5f89ab2e1525d87589b8c73ed4909f1352ed230c747c27d3f4750709d85589f4d4a28959063449b9632864cca992f41c778af28e34d270c72365749f92b1a21569a88732c54c49a6210a4d47796b13616e24cc71c22b45e887a4a48c4946513227c21c3a9721262f44f89910e5dc8f0e615357cab15318e2b9412cc2369a8a317259d1b2963ec95a764fc478af17e4cc4f8b309a9568f8a0aa61761769a82b53526e214bf11e29d2309a95626a9197f2763ec9e95355c5447794f13e62d8d11b0ef0c924470a4650caca6220ea38918c734c24c9886335226a8d96117223c4d95126e1a6918fb2769785594732c13e558792761f4a985594623e499470429532fc49b1a13227cb31120fa4892f0b332c31a5792f1268d827cb321c1325f9aa34c26c5f9072621528f9470e14ec4f8fb13d34c1d52f06321cc747503))
(br 112
(br 125
(k 6 21 0x244932bc3fa364bc5149596e51c48c8f2b25049d88e8578b748d0511d47c47c9f10334c2ad070a92ce2dd0f10313e89848d3110721e8e91b35c47487a4a1a64953f)
(k 9 25 0x35c5751323e4ac554b311f2ac6990721e38c2fc27cd31c647d3b0631262cc7187548c28c318bb11d26c6848f0ef57c2a415087a8eb2855a662cc4d49f17946448d590751333bc6389f41428cb709f12323c428e304f9592a4348b90ca4d8d50ad2f413e24677a0a464ab2260a921d3511441c5c84515a0a65b85c90a31c594bd4ed25054c6a92b166299771069988f08f1462a48c90e2dc8192f53c14623d650d24644d8e32a640c24c5acab232254ac89b16ec68a890f5e441c87a662cc136558e321e20643a5e24a23226aba0999354755124e898ae91d24a9183488994643c8383d122324751f40943e8752460e4ae9610751568c94520a23a464850591341d4a88d328a38c958b318e9281f4912a26485449120a2dc290652f42668c895a0e4bc8faca2665ca8212627634ca311e12638cb313611e1fcab06b06b2ccbf10a1529f85f87f27c2ee368852829287191d232578a32a64ec228830fa47c4f8d340c478a3a4a12a828698ca2e408f38d032ac2bd0709f2fd6509f2462bc2e471966214818ea0a348cb695f2820b348cc688308728caf89b07f1aea38724ac27ca08e31ac9d83a8e34bc2fc59b6a31a55cab3bc1d45995713624cb28ab1a6152719451232a6c68149134acb71031265249f8e313f2dc152255233bc63cb385b10654c6993f12238c3a97129244c6528a1de4bc5791f22695a7a4c8a9a5e5ba5687895a4a2e41f51d17a20a63897a6e49c4ed1f2c621e9986993611e8385b94616ea58c911d38c28c4c92529241c9f88f26e2e4418e31761a4262269352a48f91d17a09a8ca460a943c4a8ae8ea5445e89aa3e17a8c8bc93e26c93063965414a491d26218e3e8bd23e544ab1251322548c81caf22a44f91d2a259826c5d92b48c5597126231c8e94917a38c8fa7a1272ac999371052969795b13620a9588f1315645193b20e11e2ac2ad670b6156268932764cd2340ca7))
(br 130
(br 125
(k 7 19 0x55c2ed5f0be1c43a8d718e4ec6582551b28e48cb70a396e2cc81a4a15254c16e549414aca39561aa46d510b7a4626cb09372fe15c478cb3062bcaf9472a646d43063a4a6989d8a6a464cca396f29e4bc598af1a61fc7594516e93923354e19632ae53ca69532b25043f9312564ec9789916614348c939ae31d3f)
(br 83
(k 8 22 0xa988f24a5d8751522649981fc7313e4cc630c93bd2311b0bb23d3b09f26c27ceb17e17e2f4931a610f2469589295246c57cbd15e2fc1a6918392a63245f8af3bc46c5f12317a2fc50a666a86992b23632427c1ac6335c4d83195e4dc81a5e11d26a8d90326e6582f48f06a8c632c6990335c48d2f0d74d421c6b0ea5e4988b319424c1cc4793b324658eb2362144d88d9aa1d43f8ef24a0d26998e0ea614b91270ac8fe7793b28a46c8186d33e2066584497a28418c48d672ec48d5712624e46c929231aa5944d9350fe474eb034a0646c8e8730ee5f81de9182b23a2fe9ab2e2b44d89aa3234c40cb325e4f88e91931cab0d52360c6878731662a45ad3f0665e44f92711e0729284309f4645c82cd2325620e4aceb06b26c5d8284295943a8d30eb4fd5d0890d54ac7795613e46d350d5474b7)
(k 9 27 0x9a92321e4648e85f8ab2b24dc918891463555309b3bc24d030d30b32fc558af18e4f855a5617a35c5d9b517e2cc9395118e32c5acab2321aa2885e8c7266156918cb51c2ac7509f1aa1e4568310a22a418cbd16b57c9993b3bc2ca56855cab5c4a8855942144545590ca2e43c82ad6504a0fe48cc88871b4bd0a397631ca186527e4ac698af1962cc3c8ea2282282993e1a5354949784784492b3543f9652c22e49a91b10e08a6384f90a34c27cb30c7474224bd2dc5c424451c59a4a57c40c872564ec6a86a96e1668e8a624c97a8223246c9392b2a617c9d8790ea4f427cc92541cc23cbd1232cca385e85e9d641c3b94725640c4da36236428478ea21e6982b8ca1a69d83986991e4f81d65e9ae9b84f97e2e41d64984d8a9142324398af27c50c3f8a90b626c2b8bd08a284a308921e43850d2324abc84da3a11e80857a361d63a86989f1de5f9aa26a4ac24d2f32c2fd2740c7795928a404a79632b627c2fd5328e4dc3f9070b325e2bc108890af23c8c84548c3bc91a9616649d1b0450ef2cc9a96517e404449970754bc4989b3ac1dc3389114627c8193328a2ba9a9a62022fc8e9530d22069e8b30b590a24c7713e5941648f2a41fc658b34ac52c5492713e2e4b2a761d6494cb9351264cc8d91d166509562d61361acef0fe2a44489517a12f4d51b12f1522f48791b65c1a65eaca4fc1949f0b32962ac9d8eb1de4791d2dc99)))
(br 106
(br 145
(k 8 32 0x1de1b559caea2657ca483682dc6d22418cd70652fca283d14217438c698bf2542245505b21e3ac2bcbb3453515d075494451351125b96f2e65d4c193b10634c3b94717e898af17624c4a8bd2ca3e869a662b20a96245ba6a538418770fe24d1b15926cc68fb26e0932fc5c85b1f61462fc9f17613e4d89a95613eab88f15e1d4c68d340c17ab28d132244c5b8a30ea50457c891342bab2a7a13b24a26cab8ab1428191f2ce38c5f87510334c5387f27e2dc4951b12543c254998a7292495354741de5350f2561a4a99492ba25460cc915647531027c3b0b65194b09635c2dcbb1c649c1d4d309f15c1f49b0149132924fc958955acd187f2f2684630688722251b05d94e34c718190fa28828cd11e4574690a323638c5fa662b229c999562ba26a9989f312634ab89b40c44c8790329617e4d871a3613540cab1034ac26cd126501)
(k 9 29 0x13d17e34c97844a9e8189f0d347c40d7114b4fcd08818ea13ea88a9a6e266878939474944cc9298e13644c3aa820fa2266396e2a65447192526627cb394e1a65ad494749589594920649c6b93321e808ef2ba02828f9124056b106558a914255453c928ab4ec44d2b16f2f2a983e9452a25751b0225250774ed132be594a892b52c4eca71412662262ed7f096594a88a924e57d4716129e44c2b8e317617e5391f06306344c2eca91a69d8998a705721c8d8aa236a385d8a393e92a1e11b11351c8908940c5454b08957c724a88720f453a3a10f38c8f95d13e49c638ef28234c40d1d2b63ad2f063a0227c3684b17e474a08958eb15652ca08148ba0faa38518aa2a44744b0a33bc8d9122be9383e92a5ba6a22613b25e519672b652ca985da5623c3f8bc9060aaa18759de5cd0f2662264994109351c9388990146c4d9033440ea6392f2a62545d8d31ae17c44ca487f2ce50c9f11e1568f893a821264bd3b13b2dc8795d27e4ac689f61f62be2dc932b24ec3e8b2aaa514ba875aba25e8f98910f5349397710f1a25654f2661a2a994720249531))
(k 9 31 0x27c1f4890d75942245325e29c20e4cd1b11b40c898b28a32660ea5f93b1120fa758b72ac1cd450bd21e5945d8ad2ba46c539c69a853855a662684c945684c68a987795646c4ad0f16e9893d0a93ec4f48795218e9e9f60b4e48cbb6a744c28b70a94d429c3916126eb5855a6621e59826649952268838a9a36c6859a9e0fb5245250f6845951913d44c564ad93727a49c8c82d10e53c9d96d13227ca69492243ed3108fa263ed41087a6a41cc389aaa6504524509f65348caa21561c43983eaa24bc6b84f10e5047d85853553c2a2b595f0ee35c1c92347c244af0392a28d8558fb2a428c2ad190ab49ca089a0a12ac9f0a92323ecc70a71464cc4c92f1962bc6b9990a71f66394923623e2bc4f91b49c8940c43c54c9bad69f85954923e0af8761dcaca1e92859a7e1c6a788794731c44ca7aa62264f8265134dc4d4919372a65583e9251232ca9a96d27e838b38b315631c9f9531c61cca70a716d44d191a1125594595670a73242a54918d4bcb889927a464a884fad6b089f8d72ce0fa1dca98990aa4dc5996144d411532b25cca094d2da58431ca093d2c24ed672ea4bcc693724638d330e318e4f431caf8d31362ec6b92618ea0853a764fc8f85189b4cc34c9f24a1a69184d95124e38c518d31962b4598a10ea14632c638d31362845490e0fa4485387e1262793d13e55a065e8b947468901))))))
(br 84
(br 128
(br 112
(k 9 26 0xbb12341c6985e94626447cb71661565744f93129e2ecbf1c61a667c7198d1b62ccab92f08b2ec3e93125653d0513629d2328635c9a8af0ae24c529611762644f89a96e4c4a785e8e34ac8f93743c47c69a521232f4a786b1350d65591f13540c2f52b0ad4a44985f9668985585ea464bc5688796e4ac48cdb07d5e4a392915e1fc599050459565fa3612f262a790716e4a48989f08da0a1dca38bd262ae8949ce36c4993d17f47cc708313e29c4c81564ca6a29c4d946292468519ce40c9585596613627c5594a1469789a95a1a6258930bd36c12f27c6d89328cc703d15657820a558e323e29a948a52aa638db1ae40c699272264ec469231ce2b44c90a99844ca396e4bc2dd1b16623691897a1e23428c14d1b2ec48d031552ea48c5395d05a2345793b41c46c4a5532fc2ba8992307e24c5292723e24415c951324bca3a6a0912768d9070fe47c5550f15e5dc43c9f15339c2ec48cbf16e27d6f10f51c46caf8871a656c4889520643c8f98e1b62dd2f624d1)
(k 9 34 0x23640cc49492ce4c93d2864c4958572ba29c59d2914b4cc9d9531a64dc4f85ba4616e8f907036a3e46c519192ba5d84a533156464a698e2360931222ad6b594d08a98cf84a9a897a9a2a6ae88da8e25e50c7195311e53c8196126a4ac28d2920e9d853aea4f422c4d907132224488a325e91847d350d24a5332f4196a692b10e41c9b9351765944f91f34462c9a8a726629a8d9372342fc2fc1a4bf164599432644395f15e1142dc9f0c2224498ad08d4fc538bb05397638cdb48c2ad310bb13f2dd270bb24e57d3708393252869a56039524a98a710e24c2292b1168d92f0b753c2ac8d8b592f4cc3acb71162949a89a91b49c51c8f1654a4cb0ab19646c7d11b43c5bc46438c9f1891a446c57574c09630cf989575271234d446ca3aee28e3088d91a11e9784794714e2c63baa623651c4ed230fe464c09270ee2348b12323228c9583ba1e56c22cbf28e1326bd2f12f232635275ac38c48c58d271dc27d4725e36d3703f8eb146ae9560ab5ac6d94326a4fca3a5225e2342b9222aa54c9395f28e6849b93f26a2769588da52256978c6a32a782bc9d93e54cc09753320e42b8a524e11e9b91b1262326d9292aa2526348d25e9997a2322ac8384894e15c8788793e21c2ac7d13315652899a522325b98e8282465ea3249c9589314a5e4a793f1b629c99889a6a256c493110a17a5692f16625670c9f931332624978aaa4e57c9d9961565d8a991a17619648ce30bd44c22d4713e24c2f4b715e23459a1e26a6885b83e8992ad1f0898bf23229c468a5256344af8ab25eb28691769b8538bf176344d791328e55c99a5225e2fcaf9352864dc939310879962bc9793b262284939534ac5988c9764a50511310e24c4cccb14629e948d10bd47c344a392f232528ad31ce7))
(br 112
(br 130
(k 9 25 0x2bc474b327651cab841c5331c23c7194e1266989d97e166738264e31b62bc938d31ce31c98956126474938e72367d828ca71f65d8cc91d49431c999aa2ce574778d514e3ecb7034c5390e3e86910f23649c8191e1564786510e258259aa09c5386392b2dc81823c6536c2dd1d0944a84895a24c4945f8934cc46c7186d96e4c89291b1b63542291623428e5d9f6048a920bf2645b8ad0e4474690eecc85136a5544ad3107d15a23d2709264aca2e40fa5d8d305192636c2352531c2ecd510710431c6d9721b6578648771764949795a14a4c8d288e98e36d3108d3425f85f8a798e7388d8c91793546d84398e2e4b71842fcab8a724e4942fc630c93bc2ac6525e24c6d86d851a46168e70e31466986d86541c234b913307f36c4792f1ce638ab8a320654c958e718e34c5388b14a5d832849b7a2ecd50870db1b42fc7f23667c6396e9e84f85d88523441cc70bb4ac494692ca1b65686da66176a9848cbf49c14e639a611e4c84796624c28e69a1e20e18e2c93512a4ac4c84115a2e431cb346c21e46d791795949589db525b88da5e0d246ca18fb30629c9d8930824cc9b92b08620e18c6393b25643c8daa65944f92f32443c5d92528e4f49d9892aa60457851244ed)
(br 129
(k 7 26 0x1331aa28c1365e94f35c2e4670b92143e82ec6ba3a7d891992146558779da50c2ac518d72668382bd1d4bc3b52b13544c41cd311f38c5988392f3b44f8db0528e9a12ca146309b528623a3398928e29caa9732562a68998e34428c5592b23e4f4328d11aa36c719324dc31c6d89ba469885d91e1da29e5188b1324dc919730a32564ec639ae1de5d93d11e35436cb908f88f2ecfb0854c453cbd13d3451b)
(br 131
(k 9 31 0x648c70990c713e3689184a51a6a4bc438ad15e35a5b82dc3924c1f45f8f222c16e20cc494729e52c4d15a6985b8bf18e308b9aea36c4d836cc729d7904d6341b6268b704a524c49b53421244686114e1946992b27e7d8b98bf14744c5389b15a2bc9992b1f62363bc6d88d48c69a4a06b31c9186da36688ae98d14e5e8bc91e56414a2544389d956534a3a3629c9386d9ae4acaa86d9a211a5792315a22c54c9a97e2b2478324b72927d823c5725e5e8bf9367687689298e9b83126d9da564b698515a5346988518513499876b1a6845f95d2e41728e9632364dc2655315e554478b728644c9f8d311d31c528474db1f67689bb4202ca468e9de4cc48d59256574a6a7a1612dc4f84f86390626c6893711e214aa84191617a918c936c494a79372aa14663a261b626c8e91315e48c9311d1de1929d8c6aa62469e83e923534b689193522c48d371992462fc9a94726e89850a565584294e2a64bc3486511a22c4789b15e26a688b927e29cfb08d94626a898fb2564bd3311315625e999a604d54c3488f98e0fe4f8a31734744d4a692517e1b51b04d9da53cb995527e55c4f8a75e4324aa9372468984dc5709327cd106934c54c5b91d3ec4dc4d8ef2562a6bba6608554c95a5e0da4d4ad0f529)
(br 186
(k 6 19 0xa317e34c5589f2ca89877a76574998d098e3454f17a2bcaf92726e35c9f8a71a631c99aa65246d8e71da56497931)
(br 71
(k 6 24 0x1254957933a614da8a53423ec49a1e27cac96505da369d91f2da2baaa85e8c744c4fd3d15d53446ce70fb3b44bd53031d252ae17e3f877ad63ed131672143bc831da29c5793f1a2948db)
(br 135
(k 9 35 0x14d2665243e89b1c62b495b1a694368fb1a2264ce96d04ca929a88d8912da264468c282288e9aa54cc28fb0e4852c2053b5a2fc698c91f651c4c8ad4759d08e8d32da26cc28fb1a21c92a2deea81268d8e716e2fc9fa3a354918d113236846c6491328c5b91f29e29c0c25b8a73ec1f6369761f65685f8991e469a6a03e9462b45fa6a0dad0836b0a34cc488529a354e311327e52498b7a0a69162693334a3ecb905c8d52921951d635791795541dc6a8b88e308da8651c6953b2665dcaa94f4d44f86387d96e97af26345e8b9312ae8a79462bc2b88313634c998a7aba634498790ad1b46a89a9f65c5791a22e49885b8ca1045288d0ef27e34c338d515a24c06d12a6a9535e45781f634579254208af0f43546317e55cd4863ace3245e4ad2569a85ba62294468c2116c48a7873a62474328ad1222345ca9a31a4d42dc7d0932444f8a55842344ed35192b685f93225642b6a17223a31c9a96e17218e2f28e96e128b88821723c8eb8fb26aa383093209a46891b122f452a4a56427c4ccb0a7639c8d891226264a985b8129f62bc5e8c707209128c3e8134fb2dc418af0a32fc28cbb69428cd107329c5ad250bf264184ad1470d754caf93b1c62364ace71332566892f575350775340e6458fb1ae5849f8d318e4cc928490ce2645688d12a8e88d8bb13651c5e88712244ca98990fb15a0fb1949596e1463e889a6607d094bd13235c2ecbf4d446c6b8bf16e1949f93718e8e8da262c6aca1a623a5d91b0922fc1fcb096e13531c8707323a91821d1b4942f463a8e0ef4953708d2e4ed)
(k 8 24 0x21428cef0bb3544f9370ef4ac4c93f0b9a9e2e68e94326ea982f4739461fc639352965b8b694d2ca27cb892b27e2644fd352869d8a982152952c4cd6b1221b4c193b0b9a52739651324dcd12ba0ef22cae9333063541de94a76aa846c48a6a5741097305995d46ca30c91728e95926629c578d31ae36c54c4f9472ec3458d27e7d8a98a5ad62642ad3b13b554528a3a664dc738fb2baab80ef5e4ac855acea389daca296b587790e2b2c18c3a565744ed711594d44d4fb44c769771b64dcafa4a2ba34495a622a6354aa95d2b212ac494d0af92f3629a8fe3bc9e9471b64fca9a3a33e3e816e77a26e194d5e418477ad60ca34db507f6341de899a229c38d332620c93ec4c89792b28cb593129a214998a731ad0892aae16e1fc5f9571b635c9f95f15e29c99a523b52301de9498e22c7d8990bd2449986aa6a16e5688d8fe8992b1b618e9f89faae4c51f)))))))
(br 104
(k 9 37 0xd28a784caa65b49a85ba3e48c57a52112147294ac8a12c22ec4389f0529a9aa16e354c90d52645e495694b987daca4dc0f477a462344946d02646d51d6d021cb711a94835a564fc52a7a8980f53557c06aada4cc518bf44c8f99d26a2941b4c94a4b289f2aa9d94d1470d32da47d7129a4aca985b8d624a77894946c682e22fc938d31de6254724627a5b8778e75342dc870d51462649f1294ac9f8b392324aac88daa624a9d8290d68990a0a32dd2f0a98e710c5788525e58448d47122768b284ac5e51b24a625a510e614b69553542287d06247d1aa9a9da4f44683545b9dac68769321233b46d177214694769831a651d2f03b51b09131c6a86b6943088d3242253b43c13567c1ea520a3a5246cc18fa234368850b749413493012b4aa99da2a69b89a83d18d48cc4b0a2a62dc990758cb11a22c5b9474a49298d29413e54c9a9ad07a56d5524a32cc4a7608d1da19cc48734a48d8b926e2524386515f2949d86d5b428e48cbba52a6876a5e8385b844848d0f10e49c979332562268f8eb19f24c539aa54c5c4a6a362fc5987119615725634c9195b2241e86612a39d6b11b1f40fa9199218e3246592f2c21e43889a0b743c499da2364c876a0e9a93d574ba848cb8891a5e123594aab062c28d89b43c3249326e306a9816e574a4aca46d0f4ec48d8d29a9884d454d4709307f27c75a520da4c89285210c4a8cb0a34bc4dc8d91a838912ca4f4998af1664c4db123166564a68991962fc6395328e24c9789199244d03)
(br 100
(br 152
(k 7 23 0x4cc8c8bb19638cb894927e26651c97a0650c9b98716e39c38ca7a1e1aa4bc999532aa634a188f1c69d8a793b4ac9389d93347c27a2aa9d94e8d82ccc4a0a4dc9384d0a73bca192f14b61c8f919256276818b70db46d2318320a28c4694f22c0d72de918db1ce52d892fe55ca795528e4ec31c8da3a2365255f091a369391f27e2568788796e7d857c6392b2b27d887a7647c7798d23236d5d)
(br 176
(k 9 30 0x9915f3ec17c75a464ecb78bf46c94a6a3bcb698d10a5744f850c4d5552fc8198527658ca7aa62f4a4a365cc15cef1b62369e83890a27a54d2712363423c9193e13eb685bd2357455da12b28384eca495d2ee8d8e314a53d0f13524e48d4706ba1e6a8a9891a6a554d0827d3524626a6393f3ec30e55ca59374a54f0ef2a6428a78b36349e89144c1da878599271565c4ae8852762f4638db46c9e93720663477a5e5d45246381cc7d40c498db21e2dc569131035b49a8879f643d3b1ae18c578bf0ae1fc3c8950e20269aa4991b60c3e9370991263545fa4626a89831a4e1b6d38538bb15e132598ad1b649c870c715f1cc6a93e15a29cd396712a27c44cb31325b85189e96e508da13e20e29e3b53b1961fc910710824bc3f9460ed4d5570fb13c2488b10725e4a8d516e28457d3d2da26a54ca52ac44c48d3514f41cbd05993b43c8189f1b648c458ab1232be2dd672e631c5e93706135c6a83095a0da509de26e1423bc6593323617631d3b26e4f40e49921eaf826a921dace8cea266146d83896e1b631a8196b16e22cce93b2663552713d5b48515f0c716e7d8a99673bcc296d4a51d02b4eb34aa99370a746c658e311e1da4cc778a711e38da72e251cc281b49310e2ac7188b13e8184d4ed23a3e8bd04ca0648c3e8ad25ec68a505ea3a5c44d45951d2651313509340cb88769a531a8792a1da42889889a46ba83698d5b425e9a89f57519)
(k 9 32 0x1e88f07d20a3688b0716f418a520fa5e8d512a244a10720e24c88e91a044b694d03e9421b5750921e40b46908f1445942ca368568b714328d751c623ca11ce1055d4b286d3546052908281496e4ec228bd14a1a4468fb1ce54cb2b4244d550bc84a2953529a11ab68c22f2038acac082d09494812aaa044ac9bd2da535b111b12a23c468513b4614779351751c4aa94d1341652ea529bd29e29caf8ed07ada89f09994a254a34641de6049f9033321c4afa3a554da96d3125d4a68829da1448c8992140ef474aa84111d1f4538490da5d4b690f206302b28692844c9d1362144269191dac68ad9551aa332bc83e86d15627c4a85aae80da11630a0a1f6739852da2548c85725e2456505f88d91e3bc5d93b11b4d46b84a9f621eb688310f47c2fd031c42f4e73b41423694e0fb1849d98d2da5341891f14a2542842b89f1162ac088671962b44a8ed4d5790a10b2a0a128d22f21ceb2a261f667cc28a508a0b4ae8671da2b4122cca0a1c8308412565b4c29d92ba2b4829aa1130da56836820cad13c2b52b25e0dab6836af2634188393ec538d50ed2265e8a54a40fb4a4a12ea6348d038a0a4a453d1321423c1654a4fb1c44d1790854a4268829da2362565b89f25e614879791aa2b4fb0ee0e44646111940c5105713e0e4168ed1aa2f4568ac82fd3536a1440e922368769191041c56d11a232c694d2ea57442932b88458b31de31cb392b05236cae84a84892923c508cb0d21046a92723a2950507141c978c0850a0a998b78c72664dca394f11d2a68d95727e57c8f85ba0e5b49391321e7d85c482942538389712640a1a3623d714143b8991aa2944888d23a44cc094d2ea3bcb692711347c06d4159f06619cc088d26e3542694d2da2950f0a541c61046c674148f96b2da67c939130a14749f8791de134528515e53d1052f24f44686d2ea49cc69190a759549)))
(br 140
(k 8 26 0x14717e5b4698ad14a769a52f25d49184dd5321e50ced0c74ac5d91f1aeb88b08d74d46584f9b64cc3e8b093228e2684d50f1a4818b2a46388a790f24647ce7020a479da6343b8cb1461a44c84d5c48187d0f25e9130519da5343b46d54714e2ac349255c43297531a48c14a6398d0332f4998b8a4a29c1087d0c22924c85d8c71a4594bf41454c7397214a2f4c6ac22ea265132441a65b4518af3b45b98d34213ec58b929a1da5e8ba971414658db4bc3ac828991810a25c4d32261462b4539a12f4414cb13f18e738768ab2dc2f4b9081ae2584658ed16e6da3a0bc8b708a3094d26e1f5051052944f90f2ba2ad31)
(k 9 34 0xed03689f2361349117a4f43488f1132dc518488ca1e45282dc2ecfb4750708e9aa87885584144309531da6344f8ab414ac841c6da3a1b67d85e91e28c2f4b734247c87877a262144743094a4bc828e224a342234c68d095654c4752f28e2dcba842ac20f42dc6d24a9e810ad0a7abc85b89b17620c4789320a308fb284a685645d891236829425949391f2061e4a795320e57c3886d4f48994725e15e8e94d1f631a288ed1124ec5284d6242ea4682f4510f4ae89f156214228488ad1c43298116e294ac86964430a2a68d8519234944949f2ca26e7d87d99617a8e92f4144c86384d42f5530bd1f4529da5b4c698508323a5b49a9b623a31aa98a211654da51734bc54c9f06daa642819cbd1da2765d9230995dc9793313e7788e95e1de9fa0e595611aa47c0b68c24cc4c8410a22fc6d1662945b5a524618c4f8ab5844292b44c15a6d8b723a20e4743e8695134944756b07d47c44d3311d29c9197a2143548d9610fa7d88986d10a4688e86a9f6b88234978ad24ac68a705698e28c4685591e51c7d8da1b6578b3063a4a29c7d96e08a5c8494c7214246468450ab214308a7355052852913306907d83ea36414c70ae24c6d93323a2e45983091a0fa5e88b28446cbb11b29c2888d9da4fd2902f51b414910308a14150f13212247c8d97e07a65824c510e248c8f93f292ba84faba73931))))))
(br 60
(br 128
(k 8 28 0x2cc4dc8992929e1743391933c264d30b329c19e518d3414328639c62063893b1d606d3849895d0d2414294a12ec33c5d91e1262ec91a3611323e48ce106993247c639315648c91b3424a43497e08f33cad12f2266585d84895a2bc6b95d09b17629ca10bb24c284d31352345988d9a22ee4bc8d89b28638c528d72324c85688d045294cb0ad20e679b621e344a38e113547c9393b04c9a29189b8c733c26650a521a2538db12b23e5d89a96526e6344c86d11e524a295d29a8c84d4a511e4a45088c98e829ce4ec5699e35c348730cb0944388313e46ca287f09524c3185510a38c2644294a36c4d87d01ae91852b98950954d44d481a8e4a48d8db23e1a2244c70cf414634ad0aa5784c9a61a22646b8e32be51c384d313639c4292b1961f44394d20a36d5d0c722415e688851ce5644689b0a79164d4a515a414949760af40c518d3284d5)
(br 112
(br 81
(k 9 29 0xbd14a43c8991b1de17a7185e93e1cc44cbb0fb1da648e70b335c67831c8da0e17a8e92320a192598509250fa5d89d92344c23ce70db3ec254d71331163b4cf6942e42e4bd1f62948189526a26c6b8cf35433c990c713326a8992511327c9891912343c7397e17e2a6898c717240c879a21aa34c8c91d1ae174738c914e2cc438cf17e1f44744650f2f4468910b93441f42f45d942354578bf1929a8544bd29a3ec468829723247693d1a28186a88397a234610c91a22065e88d26e23c8c90529a184951542ec8788b1a64bc12521c452e4164cf1de1850ee2c94223a538e712627c5f88d12a17e4c8ed0953246890a0b943c2f4db23240c6b85312b1226485d0c633c4988d16612613e6488d26640c5d8cf44c48cd50459aa4a9050af08b2f4929421ce1ce5c85c9b67d85d88712617a5f95925e176638fb0293b46b8e71664149897919e2847d06a89aa365f81a9664ac769a92322849912325e688da17634cc7294778499765c87d414165070aa1b4988638bb28420a6d9f618e818a996135c2cc6d8c729c21c699350fa31cb09aa166678439a225e294c90114751265c90a1660a49510f1da36c9395f24621e585072f41b6584b90b340c498a710623c3e89510a21e5ea3214a2ca354bb1922cc2152f1a63442149f14229c10e284b696124e48c8c8a54d4bd04f97a4a8ee0fe3249a8cf14a19e598ef10727c7d92f1aa236688a712a26a5e8862364c82b88792a2145c8ed24e464988e713e5f85f843a462cc2fc554b354cb28bb1252765c8228e72642942546897a2ccac84d1f623c9b8b927c4d44ec9197e2e49344d5d)
(k 9 32 0x8b14a4a48f91b14e39c4f8fb1b64946888e9252b69291d0ce1b43491927c49895a8a1f48d89491e3b44ecd114e1166b8819423bc0a723d0536c46c9103e94a9a97619e978950ed13b4949987f1ce2e41425d9c635c4a92f0ba294538db0ce5e88c9321f63449a92f1ae838688bd2cc5e44c8bb10a19c4793b2ba4fc6791309127c4d4d11665f81d5052060d48789125641c5d9d92622f45c8a704a154a28a52ba1f4428411a24d4338953241da5c849116142478899ce1422985c8ed43c4889519217436caf26a3445e88291f29c4ec8d94310644c4997622636c4991d1a24d45790e2f23b45ea322666786da5e23641c8e87d14e3448991940c2ba5d8bd27a2344788324a126508af0d126c829aa13b28e4289523a1349496527a32429d2f17a4d4a99192067188296663826a4a4a997e4f88991e214a589b19e294af9230851a224cb926229c31d050d53ec5989aa061326d84f8bd46443c414992329780626d88e98e14a2c97240c9a8951222fc2fcbd1323450709585093e2cc9d8db494284912ecd3))
(br 104
(k 8 28 0x14e498bf1662e45096b28e2642625d89b2da4ec57c98a063aca684ca363ec698a19269183b5031aa21c4f8991726d8a397a31224eb2a0e12313236d2510721ea38a127e4ac498fb2a6534978c956424a2e50f18e7382f45da468982369199228432848cbf2a215d0a625441a1e5d89323617e739aa1467d8519660bb2be1fc778e7236264d551469839cd532c12b355450d50943a98e1ce9782ed2328e39ca493325e49c8f85129a1d4698891262f43549915e32c929da0bf3b45d8c715e4bc50a0e14541cdb4d435424d232969ab121aa4a87f0e23124686a8a21ce648879da26a5989b1f62ba4c98d0da21465841d2351448d271b64bc5c90326e23ccf)
(br 152
(k 6 15 0xb3266574528a720691a568d8b32be11e829431da43ca323ca484910a2948789f2561ccaf097a366388d9de64925059a1e65999)
(br 154
(k 8 28 0x5daca1c4828fb29204a389668d89919629418cd51f61fc1b4ef20a1d43992209146cbd06d4a46c4ad13b1aa32c828cf082124398e3116254948ad1556102aaf24488f8bcb4a7684a83ac7127c5984688928c2b4a71553b432c56a9221e1b57914a09423640cc390529e3ec4594632c46ced14a27c32c1137a4887687d07d24c528af15a6aaa20e72b4448bb0ad29c0686ab7a1f4338c70a7166528ed13218e388c21462b4679b51ce3b43b4212da26491851af2044a38312ae1442b4d517931c20aba0bb2449488914ea282f4910c28c8a10ed644699a1)
(br 100
(k 8 28 0x154ef0ef2f4a194503bc8f14e4c8cb17228c6d06d0faa18b28e20da3a86a8aa1fc910994a418e4f95a0aa308a50a79d62865189f14e2868993327e1227783698e23a8197a1032bc7587d0aa17a4f86589e31c528392922cc5388a01151d3bd852142f24892a515610951dec4822d2925647c51881a4e28a3fada082a4e40cb290f0cb29cb69132b2b09430854a4769762340a32f505286234779071aa27c414ed1ce11e7d82b51d4fc4143ed0749c2f585054d3311d29d1b36c5548389f1de3328ea5227e3bd1f038a0e2e52b036a3a674b68850ef55c8f8611052f428d550af61495a062a62a62b4bc9071ce4fd1d0a33ed1354448c638a71aa2544c89f0bd544778b325643d5d)
(k 9 31 0x9f0e46d09eb29226342482d2f4328851962cca69b12f21d4c88a50c22a235a23e41c9485525e2844a53328a5eb6239c878534bd4644a42911d5e406d5445698d1225e44288d30a8e9232564ec5452914a9286a8911b60a4509f601d5070e26d91319e19e46a52354494bd1652449791d16431259c598a711a2145ea3a0c4544411ce0a28793315146446d8129a5854904998511a1d491075284bc8854141b424a4897a7683a883844c2524a2b5612a243cbd0d5214a68a88bd39cad90325e4646151d0bd6b424c211da524a28c208f184758e70963b4528410622ec568d25c854c4140754141d012b0842aa2a486a92914636883ab2252084168db1c4348a50368429aa57c8292714a39c108ef1d4168a70d25083bc508d3474475071653549d8929ce4142345512523a3094d0d3514545191332a2116a99454a4544519191ce43ca72f4524244bd3b4b968414220a1a65e92723212c468cf23c27c8294d0ca4747d89b11a3881294a4bc7382844997a4646985eaa2104528828aa5180eac289f19e508a3176294d512928a1a6584bd18418cb0821ca13bcb6836abe2526983124e46424a5e8e2144468a56b417ac68611461b54902851d14a23ab686aaaa514a69196144692f1ce1a48290a17676972228a194233c48cd527e5b4938ef2be644a988d09a1a43694d25e3b43094906d474488474778bd206215892261d4508932a6354a68615441a5192e44c839252cc836c284d5096294388511a1127284878ef0fe22c188410a227c388af98e34d0505133c8c972172a899129a3b55d0244254742a94529a3b4828392b24a4428244b911a4146a8da5746585922447495)))))))
(br 66
(br 104
(br 109
(k 7 29 0x7723e48c4f845404478930ea26c404a711a22c678911492bc6594526e40c508b908d2ec2464a4b89891965188d2762ec338512862cc738d34944a4ed07f19647c7789b1422e4d5094a3e254b88d51da48c979253ac2ecc90a11760a50ea234a6a0e5c8951924cca38911aa32c598af49c34cfb)
(br 105
(k 5 18 0x2524ac809472265ac5049f09f29c4d84989f4ec18e80a1e3b444cfb1961da5d8b325e4c43b503)
(br 128
(k 8 20 0x44c3584997e164a31328d8a72be40c2dc9b0d5224a38458ada562fc4790328a6785f89332c2fceb10f23640c3f9452cc0e144c3f89b27e528eb14e2cc8191f05b95e5d4aa94520e57cae8eb17e40d4121e63817e5288908a1443a887132238cf0a640c4f8614ec47ca9863a065247388f9664fc75a5e08328c2a89b1961ac8d92925e5344784c96629ca394523418e6a8e12542dc2fc354af25246c258b31d61fc538cb264254450af1d46389208d1262244f9072ba46d230522dc10959252144bb)
(k 9 30 0x27a20e11f3b473a4632c5989e8294e731ca2a262ee3b473a36928a295d3247d8930599da2bc638b92d632c48d5f40c28a48aa61ce40c3b87389f1de91a9a172276638991923b47d90f28a2469b883a4e534a999e14a123494529c2122768529121c24c9271d624ca68c91f640d4713d29a564678e12e254c509471714ecd50e70ca5acaf28e35431cbf16e166a68679722da9d99d05d29a5b41e88da8e142639ce19e7783bcd554c5d851d710cb33c5c8bb27654c778b73242bca19250c92ec2ecef17229859893136a284185311a2fc5d89b2da176508c938513059c7f1674942995730e514778bb1735bd130994dcbba560b744ca6857aa69383551309339d1f021cef5cca594326e3b48f95f276494959d60af24e384b887096e3bca58779d62e4a98778e113e29428cb711a2cd4d050a4a534bb0a12a66a85da8a898ed48c1662e25b98b1f68994317254c658b89460465d889a561429b95f24e49444d1f12b59c53a7a0baaa93f0b69aa18e7784914e2ec5c8b724a384a997727e3b4aaac20a696e2ec929464ccab84f10e4ac1545d99e22c2949f27e16e778cb15323616e5298e51c54ceb28a1765c85188a16e324a114e1532944f85194221c284cf28a51c539c21da1144f8a51960fe5dca999e2dc50877a4a1427095e83a52028d0f2dd1b20633ca48911de4cc7592724609310f4ad1b2e221c4f94912a57899112196838a71072e52f))))
(br 100
(br 99
(k 8 24 0x952ba1f6414b71b68d88da563424693f30a5c4624afa1e55ca08a0a2608d2aeb3953306694c49a11122becc8afa821446da3a0da4888ea920a38bf1664cc8ea522b4c093f17236c978911da5248d21eb68474bc94123e2555f40c23657838ca32fc5d8ed16e27c4a87d0912ac574a507d30a254b89421429888986120a4bc9591f40ce109315ea093d112684c492f1aa46c6d1562543e8ed1225248790303b46d2440e8e316e114468a111643c1da4893325443cb315a8e8459055c4ae8879034c4ef0306a995944cb383d2661fc55d451134f42dd1f4a45052b27e36c7697512a574a490321ea181848191d15a60498af25c445854c950da39ca091d3b4528c29721daa48708715742b428ced1343b444d4122519)
(br 117
(k 8 26 0x464911da48a5613e509472762ac1c4b715d354a49790b3256988989ce234939290ed4748f839d7944c1da59ad61229989594327e23a879f6082a5ea992930a39c91947276534b8859a264749884a93d524c182dd291c51b0615292649d90512a2445ad491235742892b0e220aa788ea323023e8a7a624bc20a57a662ecef08c830a52514ba94d17e2ecef1294ac558311192444f8fb25e3b4aea8207d141264ef27e244828950914bc4f5492662c276850946575070ab1612bc468a4a9e2b48c9712d647c8e8b32822ecdb)
(k 9 33 0x8d8778189510c2818db0e2504505331422dd1d226226ab83fa5646440d712621f623246d3308a2649592723a4a436d3d14955c2cc449da6742455531a828a486aae2458778db1240db6b51d0d8b062cecc8b74144cce1103614b694120e2669595711d44c40cc68db4641da829295c412450a6206140c288e1112a48c6933226226ab8cc9b6266a48449da31a459de1b6142414aa92325e818fb03b2cc6588f11d41c9591f1ce44c8c84cb121de6b483a825c42cc818d53b4911b423aa4846a7a5c4b688b30a2ae77a1e1662324146a8bf276474b710e23c2cccf19638c7386795615611e7693e12f1c2959f615341529098a1e46494ace47ca0867a0e29220ea99672b206d3ed1d30a5744cc414fb29291895a3e252a084ca320fb4748b2e26d859856a461dc7091d1ce4cc7d93b13e89829a8c9051c2b585c8c6234464892a211a224a8a920e24a8318318e27d81855d29438c46d0523eb888e8731aa384ed0490fb295311312464152b08e8c621ca194227648ca195920e47c469852da5046791965c544988e125eaa8388bf2e23544ec6144c5045b585292534a884f92a554535312e21aa76922819464fc08d2cced0b33ec508e72762ac67850cb326e4ec7092927c46cb710f13e4587711b3548f84f8d54fc4accb12b41c4754f13f256898244ed1492c2414a39a533a54c5caa238d1d27648c5095d0a34c44155549c95876ada55cb88579c21da4684746d22ca191928a32d03076a364eca38cf30a534aa9452e24ac5152920a5742dd310913842e4610955b4599de0b310327e1850717232c6a94d474738e12565545c4c28fb4a4a295d5040a341c6136cbb)))
(br 184
(k 7 30 0x20a48c698772269294224a4f80915a1b46d88fa0652420a4ad2523e34ca693b246077a0a5d95a2bc8192f1644149512550446c990bc96e6845d86515e504458db09a544308930b28e8164568991848791d1ce27c5598d12a8c8bf0990c24c4d50c7176349c20a5184a28650da2ac148312a25044a8d53b42885d82c98e27c7781d0e140c415410594745e4090ad44c2b44c97e1b44a8a2a922a26a8cb1664c49127a1c444929)
(br 112
(k 9 33 0x731aa44c3b8ad2920c2153246514db23e544949724cc9883fa3a464809130cf43c2626a9532822648e92a698678da05d1b620a5091d2a6354cf12343c8f91b232578254878af15a959c639c2acd70d50126719726a8d3474568db0d229c8c9451ae55d0307d10f20a28440c8f8a72aa4c4c295e23467929354768db24a464348ad1ae7786a9220cf2846a91f2ba524538ad1c644c8c86910534c9f10314624a12255caf10533c4046925215e8e88ea9e6d829c9291b0ee24c3e88d91624a8ca0a4c45b834a025049392923c23a6d94124a8f852491172494d31050da46c488a33ec1f647436a0646cd50cf1aa898678b912215c318930fa50ca092923e46c5b88d9422e6899de30a48c678d52923b4b089128e4750f05099e2066d93e5d83b424848a023ec8985ca0a2568786a8da5d89f2b206d474a110f2649487f12a9f82e4a483e8b9264ef0b95745d85d8c219e3b894857972a388996e09116e519012924a85d2b23b4348a51a65f828eae8a523a14d2515e2fc0494107512511d44c6115e0738ea14c45905494a126609643c3a94a24cb90b90ea14c558620411b48d2023553b13e22c438ab20a4c49790123a20a4948eb3224c2848d15e5044744d07529441c578b71c654c808b929e15e9988f0ab20c9f94128e3bd290cf0ab22cd517e17e17e20a2b69294a5c8af1aa17e6b88d0ca20c6109f15622c258871260846a85591a368b21a60725092a144141294928b21b44f8ab0ea156494a124434254ca3aba4741158529a564258a509a104308bf0ca144948931991aa4a48189f1562c85f8da3e82943921e24c4692f12a5381f46115d114c489f3a25845ca3214a20a4a4aa98510e808aca4a5348e9410a21343a8c297214a4681f4529426a82294e2482c83a8c21f45590113e1248ca921794748291913e234da9290b7404690613b4c7)
(br 118
(k 0 0 0x0)
(br 74
(k 7 19 0x19e5785f9222cc624bb15a51c63882a5e465010aea0a9d89592609192727e144459412322b50121e8296e132308514ba95d16e809411a453c355050424bc758910ae604a08af19631c890449aa2446384893e0fa9882108a174658b35343891d)
(k 9 31 0x1050d091b08d8ea2ed230826a8b317e33c2847798e16ea09230d2b094531a4fc598c72660c4d309aae9294142858123e44c8c844ca28eb1762fc9f8c70ea39caaa52354ac8310fb46c4a5612ba43d850db19ea8848c3bca18d3256465a1414e28a5312234c282655d284ac8cf2a28187d8cf524b9057541464948a12241322826a871033d416148d2a246c41cdb2e44f894912684c48ad21e40c2e9051b42881494f49911243ca88bb414658c71424ec738cf30a0e4568510ba1a44f8a524419e3546b89f15940c25e6593b16e518911752fca29051d60b76646aaa64fc6993220619e528fa0992522c86d18ebc84147d0c453851aba1a438844ccf11f19e6d867a0a35c2dcd50d540c50c5b92f30a6382366394727634c5788b25e40c4514a4a47d0db1aa35cae8e725e40c9d92311a265332842ea8288d14a33cad1190991ce1c4a88b25754d0829b6312918c721e49c8ca9230a2ea35451d6d264468529221324f87398e196063164a540c122c2b5a1a41647104587e2445981d5542ec6a91f2461f4310e7464a2852a0a256aea828081231325e4b08d3042508ae9232be1c452850a764657710551da11076043492910528a2343aa825c8aeaa2224504529222b439c0a299e94845a46464b92ee9591f2365849f90f2061232e4948e736c4484c92257456b0a3bc2354913e928136b387d9b617e9388193d22643cd5050a4ea99a113329269850a7e22643c6b2321aa33c354a13bc2851f06da4e3bcb69ad122226699b127e5245909d94723e4bcaf8ad2366395721e1aa43cef0621c441d3f2325b82c93314e4fc7788b0c2354a086d1424a5512e424e57c9f9732a64bc498d0a1e264a88ef292464519720ec33cab252194718512362b4b3113142264d09810e222ce70a4972828678db1d6144388d7196604528c71425248913e8e8cc882ab257531)))))))
(br 128
(br 106
(k 8 30 0x11b08d36c3f90529252c415430e131c50cd31355044d53f13617a71869a4e17a2ad031432829b88d85fa6a2bd1319626a6782b4bb08b44ce711b15ea382f96709657c4d51f11f40c7189b11b36ca48a8a0a4f4a689d8ab49c28d530ab1b665a664c42ac4d88d9324ec568690e14cc539411ce38c8292719e4fca9a5e0e12ec384c70994d4578ad03f52c8d9372624143852f14132d2b05789a92b624d12662b4d093128e38c8d899a0a23653871a5e0a72ec5112b22c3447f0d21762625388b34c2ec2a8cb25e31c890d70cb2bc69932878819a2254ad8ab08e2bc988a10fa1dcd993523e18ca309319e6b94308197e33c9b27e28295816caf14223c5f8ab44c33c5f9ce17a718479431326d82f4a334c11a1b4992b415f34457ab61742f88326250c7188f1362546b8ab116116528ad2ec2ec9a8db1a25383684a94e344a69410aa1fc9997522408b2ed6b1a523)
(k 9 35 0x8195313251891a76534a393126a4ac658ad1231764d5070ad34c578c71230ae47c464594a0a4651cbd11931c2cc29c4198e9a81988b13265891a0e2469d93111918e47c5393b4acdb1332467184ca8a232da8638ca08f14ca68a50db22c47d3b0cf4ac4d43691f2643e92722627cab12343c2f4344731750a3156cc9190ab5b4aa8510db32c348518ea23247c3d1262ea52a8212b2f52f08f0c74bd0f0d14ec28c5511a4c4a381534cca30c25e86914e51c2a8d134a9a89385111a464294d2a6a1a5b50b297a5685e92318e524af90f14a4d54d0d1194a29ce0d26245384c97a8d85959911e46c9d9891166d49194226a31c6984682cc4f8d32647309a0c4624290aa24657c69b422242ea998d2266958d089949c224a78c722c264398a208da664c8320f4bd05e8d31c64c90f25649c7391928a21c478950d20d2638c233c15cbb09895a2fc6394e0d349ca692b28a5943328caeaa084d46928505053c8f2768d92f2564d423cd31410db2369792b1ce638508522828c806d0cd532ec3488d19e2cc5e95a1a61ce56a661a64d4978e715638c9f8d70651c62ac9f97e2942bccf264ad8b246c9d92b1ae4bc818db05718c0944d0772bc0723092a2ec4f86d0a6199344870ea2ac50448c1dd4126acc8a090e1d4bd068a363e85987d28405d0fd9917e1ac8b0a097a5d48d94d12a1f5190a126a82855012a321485e91b1351352f4b28a50e482ac205d2ea41c8991b1564ec4a8bb2942cca10aa1d43e89f6d40e4a713328217e9b8a50fa46833c6885d2cc4f88d0ea2bc1cc6d2642fc678bb1332f4ad28ce1))
(br 112
(br 81
(k 9 34 0xa08a6aa65e4958db0bd31a818952aa4f41da3684d11e38cc923a166998ef5e44682a8ea165046a2640d7911e648ed1de1546114e0da569a90128c214c8e88d164a687d27a0b2295250c9635b505ea32a48474308a7292bc92512a7646d8ad14a6a50702951b18e20c4387d0ba9a9231da40c9e9a2030a32345b5292ba89a8c70c70a4678d31763449b87d27a494a10559753245f8929a24c88e88708ca925e8ad0e42ec698e71a24ec9a9f61190ed13eb89351de23440c8c8751926141893529418e2cb522ca508996d4a48550fa8289789511a1f43a92331a1b4a491d24a34c29e3e843d4911e5943585b10e23424c3d164459a92ea26a48c83a4a3b4bd18d0da25463875414254368b335c1ac418ad1766343689f11a24c5587d0ea0ea7699e2f21250f46786d1163ec979b12f29a94207d54c57cab1132f259ce72461dea081ac5d17a458a72fc0b33b41b9754641a8112a23ec22c2984d5e45383688b1844988c94a1da5e859873a3244caa8952823a81d42eb625088391a6481666486a694c68ed1a66a43a87d15e2fc4145926468b3212f10e5e8b317e5048990f20a2ec538fb19e03b8da31c8719e23c9d9531562542bd3317e0ea498299b629c29c7da9213341c8197a6485989511e0dc9387d8ee23a4ec9397a4f80f41912a2320888e97a27c1884d22c2f476a4a17a17a21d1d2b40941e8fb2941b46d8d714e22c4d8cf26e2bc558831de34c189320e623c9b8c70526d4a08ba9da134c68c927a59415c6d34443c4f88f1565044c81ca3233c4d5051f5610a506d2c2524da95f089b4abc8679de505350a14145381132fd355e5230594f4414750d13ec2f45786129a6d43a868a4a4f45505f8b2c68bc961292414458610c72847da3a0bf1361f4ef14e4c82fd132ce2945e8fb5d4d5)
(k 8 25 0x27cbb0a13bc8d92b4945f8508bf14721e5e98e14a598a71072bc4ed491251da8c88392a0d30954145091e978290c74742aca28bf04f98e1a4bd1f69a85d8e30934cc928a70bf2ac7d8d703b2346988e8ce1b63b87699e0333b4539252663ec5988711a3988f038cdb19e5d85d9262f4ba8950a70a6558bf1a415667a5e17e7395a0878a65e8ab1132ac4d97a1b4478bf12a0a64f98e156678a515a2bc31d030bf54415abc8a51844945e9612ec5e452a8215626a5e9511612ec308fa14231ca71030bf46d490770b27d9aa17e21e5d8a71ce26c8d8af1f636c599033440ed46d0517a39c9f89513e47c8988c98e0678ce44c6d92b07a63a0e344c908291e31a6985997e27c414959aa1f4634d10cf51499))
(br 104
(k 8 25 0x2ca51423d7148c44d410b3544938919a61aaaf8a39960cb39d1b11317257c69a761aa5951324657d2314617446af25c40f51f24e495a50ea1948d82ecdab4a4481ea5e0d50f4ed1530c90f4fb07d15e1fc3392f14246c35421cbb28c698cb0cb39c46cfb1662f43a87115414e7686511a2f42aa0e12f31c6aa821961766aa8a9a857ced18e246a0a060bb14328c929471de5444d8d343c7694d0cf40c28c930e732d3106794348ca094722649c778a50d54d40696d28a226bc94d25e4f47d90710334cba9320b32c21946a9714c4db)
(br 100
(br 130
(k 9 27 0x4c8ae27c6a8b59d63b499a461665951d14954495815ea19031563185517e29ca48a9a4e4ad1b14a284545810991fc126b089f1564cc4bd510af3bca28a12f43ec2bd271de36d070bf20e2f46a92a1da1847786908d95e6aae220624e8d91d1da41c5e9761611b640d6530a17a9994f2626c4e29893025c4528a729a132188950d22eca291d4643b42ac4c8731661d4eb14e224348a12e22eca2a6a2361de8387521e6387323c4c92b1b621c538a116622c5d49383111c4487731a25e0e2498c70473129a8cf0ed48c15cdb1354cc4f92b26236817a38aa62ecb592f07229c2bae20c22647d89f1751c4a506d43c0c25e9854742a6368c71163a814c712541ae22d6529e23a53a9225e11c5f91d1562543a94313e15c3d08f2562bca49270c240c48d1b1b64dc2bc8b0d71165591d0b3264538559f6232638c612a4bc959371ae2fc308771c629ca68fb23a27c998aa0bd13ea19272e40da81971292264878c7354a3)
(br 71
(k 5 14 0x29aa198e878d51564ec8f93f1de33ca09270ef44c6d907)
(br 140
(k 7 28 0x458b313e246b89465cca48918ea2f40687d0eb08e86b58440db50b343ca3264418892464dc958bd1762e43e8a739c6d075af27793111d26a2a8b69415442a24c4a18bd28cdb0e746c2e54729a11d40c4cb1a51443c5988da06658638bd1334745c9da0c71de368cb0fa46ca68a55d42ac538d20a52cc5e8c729a4c52f08192f14e519450fa3b495)
(k 9 27 0x3557720641c9d94d2a21aa9596f29e8d9271131c4658b312a1ce5e829d351464cc3b8bd1724fca08b357c24c9908985530e57d3527c4d424c29ced1ce6387f1321325988da8e2545e828d351ce2e4a38bf1c64dcaf87f20e4fa1e11b24e56c958e734a2544f9414d4839451721726aa5e10f28c354bb10f29ca68af16615c5e941206264978a0a0e4dc718b947c54411c3985513e31c46c6309f23e5ac5d92b1667685fa9615e6586393317e254938a71a53525e524ab1411072365192b06d264399371c6534a28b91331f66a9471ce6d87692f24e36c9b8b933c0948388d8a099f41c7d96d23e5349e85989f43c2ad1331a5d4a30fe2345849888d31a5d4110d69a54d4cc9272a66149f9612925cc8d8db354584a0a8a1469b8369c651c5ca4630211354c2ac5ea0612a83871a7e27a094b9544d681b4cb52412a41d512922a85e8a715e32c7f18d264c28d50558cf0c229453a0e234a98558fb1da2ec5388716618418ca517a234a30bb23e59c6d87d23643c29cbf1421fcd50632645042ccfb2260bd5849903d0c62344ab021f66585d9aa7581da5595130e48caf90f5848f811112284c09a51ad354a495e0a11b4c491b06a134c09470d52945e88d12a63a6a09a5949e85191f544a088f85d9f68387d11b20e31aa895e4dc146819c60cb2ec5f87d27a29c3f8af3542f4a10e31569987d9413ac1b49a8eb1b62f4718996944fd7549d1d01e8af8aa29c599454d4878598932822ac7585f8b344cd08a11b43a83b4ab31c264a48ba1564ac91ae223a4a88e97a22629d3b0eb172838132a0a3a3b4638e20fa5d8638ce4c44ac6386724667883a5e36cef))))
(k 9 35 0x174d307328c538af17e15a3ac5389f282478ab30a5e4da8650c2312246a08b318e5d54915a2342698930a634308890991d4605b109e8b2778c2a82256a192f3220db57d1b05943c93a0a2ca39c1d0d5103144839051612646458509a1c4544ad2825d42ec8d4741aa8e8bb23e31c9d9070d50d52eccf0d539c41d6511d44c1de23abc9aa39cb294348c6d083aea094d298d11e0f4568b08779322eaa0955141544a18da084ed0ed06d1da4ca3213e11d5044c92620a26507167132a3823493093474928c7146568b38b31326788f1251674744f88919e23cd508f9162cc479561050a26a89f23647c8990320e1324943a86d2da49caf1b12c28e94d2822828c83545051d684a348c47c8395129e414a0a5e27e1664644b246738829431de2cc8f93f0959ce8c877a0633c4c9da11e48c1ce50d0546c468ad25e3548e8b30ea47c4148d8b0a3a8186aaa220a4c9b65e972082882a3a2b4a292f584bd0e42823b4bd5c446c56a6a1a6348ba85ea6a194a50552844a931)))))))))
(br 162
(br 96
(br 140
(br 133
(k 8 24 0x1663e91b574a69432925d4ab96b17623d5313516a63844d532c255cb58aba9e77854ca7aba5bc65a5609954c851531535753f02757d1572862fcb754d231572461765e4ae9a324653d532be4fc4d56111e32c29ea9a6256cba94e26a29ea992b2ea57c6596f5044ac162958bb13a2244794314e57c5faa64fca08a1a6a5d4a596145c2ce9586b11e5c877a6e052dab59cdf8cb21e2597d15654d3316117232c988951de4ac2e51b0ef1725845b9311564adc11432c427c5e96f29621c5d8952363bc8b9355349b92e29a2cc779c110e27c4e8ab0b916ebe8b117a928a095f26e25c9290517a4cd51)
(k 9 30 0xb112e9a9411761f4ae8b524a2e48088985d0421c4cc9851f48f88f27e25c499231531225994b16b49c4ad7d09b13e2b54307d0890cc9f9252dc494afa82342639332f42f4a088315a2fc758b307710618c498390522fc538ad1565d897286115350e35843ac084b12ae1d655949106584a19330452cc5f90229ab28e6ab99b10252c62d233825accc9490b113ec497716623cb0871a865e8352624958d16527449d010258b31c643c809612dc3b89590149c1482965b936a3840883202558898e30ee4cc972642029a844d7f4ac4d5411415d4918be9231012b63ac479b72ea504d2b42a99330b149c1623e85d93e0fe4a8970522b4758a096631c9f858a6a16e4c9015342553113163444d61324102b28b321e6344e97216e23c919432ea49c1dcb31414942ec5b93e24c4b8b2ac210a9994b38423c8785899250c2589d08f594989968b84989f04fa864ac9985f8d312a17e229261a6a38cb059aa6559322ec1268d81d11b2dcac97513e0b71cd571a632ca705eaca66449cb72f225427da91de4cd2302cc99114490aea9a584658bb50426c598abaa65d45f8a727e26a989270eb5acb0875a46126132958b35f466c2ed2b50c2cc5f14132c99a2e14e3bd5141403ba562ac99196828e3065a568991b07d0b125d350aca5638c8f93123632470935694264558b30fa5e88f8aba0227ca729226a44d6f08da0a2dc498ab17a384a194d28e53ca08b12ec4ad2310531c0e29a93314e878a38a397a5052509915b1a95955d0b3384574e312b24c415b70bb32c3846589a2c6a085d0b28cb2ecbd0d594359453d5313c32c972ea09a5644c96b2464d54d0719769384e9414946485d97f0ee2ac204bfa4a23c9385f1d63126586494e1c68789292725cb1092a261667595324e59491847ac66356f1432ae2ac598718964fcb788f19647c5ad331a949d0145ce7))
(br 128
(k 9 31 0xd545cac9611f55916e2148d9530b3175171aa614b29922541c639c6a91b2a65551713327cbd96d13634d492a211726a34ca889f2ea6645a9335253129a0e34d49992f1354ac4d8b716a2644f84b2c49b89a8bf2a234c5ba7651c2dc73b522be9f82ac4a8d51c627c4988513632d1716a6385aca9a92564a695b0e251cd493d2da5440ba1dc9994b45ca694713e4c4a893b2be4dcc911731c31cb715346c564719aa87846cc926a938ac8cca562b27585d9a6544ba91b0b34bca99273528f89d84d51f39d791351a6838565172365e4cc8e7352688b88a1a564cc22e39d2b21e2869d8eb09aa2e65823ca18969988faca29c4ac8faae26aa986992b1561a6639aa1362dd071434f49bab2196b08584c949c1928b9512663451b0eb4c447c2ad3b1aa4c4648438b746c638e709996646d2f5e505026457d17564355910a631c4a8d29a241d3513553c5a873af2135564ba90713650c429174cca38acb5246c9386aac254513)
(br 152
(k 9 28 0x5f449ca9a1651c9f8c70ef4948f89a8ef43c216588ed1ce2b4b2a361c22d446ca72546882e84e8d21f4bd89105d10b2c442d5120445c7905c4c4a868b92b10b12e32c6994b246978b8aae5eced0a71da0b345d7f09114e254bb29e344344a8aae9a84085d93a2a61ce8d94b12a5444d8ef2c4ba9571dc4ac46ca192521648d1749d490690450bf2044a85d93e8b9aa1aa27454d0b31a216588739271175f49292b1668d8a99c2544ab0e10b31260e11651735212f45c4f8bea862e2929da1263851b09338c385510e125445d0f069244624795241c9050d15344fd473ec12a2be588979da10b2cce124a1aa2ba256938772c4274e11575545da2e22e3850f52442d4d1a247c82947124a08b716315350cb88d50ee4dcbf9752c239c4f88da5e3eca394d02496646ca18fb30652471a465943ed1f076a364bc71937266254a39652de1cca498e246ab8b8897a1650ca48e10b346d2b282018d8d2c64ad0b524ae92f23e5347d10512b4bd3f093a4647cab87d0ab46c7094d2be2e2a49410ee5fd3510508d94e57c6325e5347553307d21418cfb43c5340a42363682f902769750ab2c45bc4504513d6a49513d6345bcad5c42ec558cb26638cba8d534a42c918fb1c250d490953122b43905f57cab9631963ec878e32b6c48b8ade254aa9d129a1f4ba90a0c1abea494d49c0bb43ca790516ec48a12b659caf9d14d412ac4b3a2923524aafa3121f485883266a0814bb20bad88b88ed2fa5249eaba18f5c45c4fb163714ec94d3aa0441283908a1f44a9272ea6c4c699d2824d56145cc9)
(br 130
(k 8 32 0x1891aa09d2f6d4a5645cab96b342112b1aba0b9664a593b5d4264911892c441cab96b26a2c4224996d425645c3959429e9595b26e23d0b0b92d64dc7697623e2656d08f9626b94705d17220e768b128e5ad550fb24e53cb188f97655579068af24cd5150427c2ac16e83a564d4b1a825344d8b31d632cb594327a2829993708fa5659c658b334266cb1937574d294b28e25685ab216639c488f21535049a9472d632c8593d2864fc9bae22b451c6589143c49c6994321eb09231920c92cc9f85d96145c4bd0b17948c2ed0f18e107266699414d442c7d9235c424e48c8b8fb276625612e42245c86d4ac27ca093b26a34c7390b17e31c5989a975764bc844a661f683895aba4dcb085d8b348c194b09472465cab27082dcd12c21e42ed17172172639a92562f51b)
(k 9 30 0x1512cc758ef13632c698b70bb28e52c5b93b246354bd23e2b2899270af97f6dc6650712b1de4ec6a92f49c5e54b17f39c56468877a1638d471671f6214344450d21f43b8b31de42cbb0bc9769185da3e07194716626cb1afa42c9d2de6d4228bb1a28b8d716f176b88da8ed2f5410859123442098d0f23b45c91715a43d4d1711512f4b10258b31762ac4f8599723429592742c2244c84cae258471a2e1f64bcb717951c2dcbc8c74ec1de8782b98ea68778ed48c2cce70810da27c8b89724e6a89790b2c21128b8ac9722b2ae8e724eda8be97f0851143692b32e5acc28e71aa5743b971081134132a49f62243c94d6341321dc71a921cc3c844a2e5887697950418e858fb27e34d070aca2e8f89394921e3bc3b50754451c564fb29a5c4398812160f242c6a8e72962587716a22e5888392258451d5128249cbd3842462d60573444b45c52d7f1172c67382043b58f43c9d8ab4ac59d5b1ae1a25f88b8eb1a2eb8b09a631e2c50b0d554ce0895a4ea491f0cb41c1f440a2657441c5e5331792c29393716b4ac42c93ace2165985e50735c49d2f0699762ad1f11339c2c259c9945c42ca590755d410bb2c250c8b87729e504ae97925e52c43ca49c61c699853a0e22e41c9912f2c22ecb310f282648ab161246939c29a85e85acbb4944a89d16631c5593320e24a4ba921145a9c23b4a98a490a6245b8708ed5447d86397206952485971072534c48891f651c5b9651da2e54b0599c23b4c48bd26429c7083e9672fa52d172a2176a991f3243542695525666c1c9712ee274a38ed25e54c5c94d2ca764c48d1574899a946c0bb17145c7d91b17e265491aa1aa558b19da66c738b88ed4bc3c8d09722c6839c251c52455859a161c25d85d9ceac91f0d343c45cb72261595c48d9131c6a88beb326a53d)))))
(br 90
(br 128
(k 7 20 0x678e120e2549b89127651c93865a325e41329795723e256838312a20e1264915046888c89520e344a1962332464ce89f2f2714be8f22241329e8b124ea4931065932464a391f13e344264b712f38483a5212f1a69494719631c5595d12a5c4448b72625688b870a524651b)
(br 140
(k 9 32 0x2e852d251262ac5b95d2065644297905d1845ca16408392644495308a6c434865a9a17e4946585ca9a22427cbd02f830a9a2e4d893232c3e91f4ac494d7176196489995046445b8690ba56842aa246c2f46593315a4fc8793724a206bc91b09a5456126219633ca492928644c13132c5b95b1c659caea8e12520cbf2868b8b19b60cb45c33d4d117714cc95d292bf85b8a6881a6265a5614d45d0f032c95534bb1291966b867847aa2132488930cb22c32d0f08f59c718a89b6266a091f2f41c4659332d643c189991a150c45cbd1332524c85da46256ba94914740ca8aca08f2f4a391321e6849596517e20665a360ba55ca688b97a35c6783c9324f96215a2b41ca9a2e4559570676142e51b12b6244a44902a0b44a9491672fc2ec8b09a274588a69320c22c446d2911458c4f8cf10e51c4995d23d0b11b17c1622eab20498ba94a2e05f33ca391b14d34c5f95918eb28e309311b31c4089927e4acac94d1a633c71a1e13ea086794728255c36d851562fc6991b29a5b88587724e40c928b12f4e1)
(br 129
(k 7 28 0x3b4534e128e27c92a6229a092709255f41c8a48d20ed525890932b48d8ed0ba36c46d4d1562365892b23e4953107259465b322f2c085247924a4882c8b105227c5583117e624c08ed1a2495710e1584508712822f45c95911241c9e899)
(br 148
(k 9 36 0x2dc4c4cb17e1644f96d1ce2ccbe8fb0b71fc264a10b157c4786da0e35c6980c2658b74ac5f83084f35c2c49f0b128427c6b91e12e36ccf86b1f62cc498811414ac57ca116e4c820cb152d0b11728241c85065a2e2dc838ed1f6aa85e86582e96e4ccb6a2e3b4738c751c2fc8388597a20e6b86b91e2cc4f8d31072147da4618e2c46b8d347c20e6b91728e2aa5b93f14716ebf85e94247c7d8b349c2f49f17a224ac9831a62ac919410bd4950b2a617a8b931125284318c716617a6d8a48a20b141c6923e0742c86d0cb5c4738389da3ec428b72ec1962fc419021325e8b32a216283869942162a986d10731c2c8ed44c1ae45c7f28e684a893114238c5d85f23e2dc2dcbf0bd48c1628b9ce3ec898ed16631c42a360db1246c4be8bb32c498c497a0e2839470491172c54d1070cb50c5ba4a22e2c47589b1a62564f4a996d0b1624699b617aaa84508148d990598ce0be1fc67a2e54d13095a2e4282c5250c42f44093e22627c2288396223caa97d54410a8b92b47c10c6d820cdb12648c3896244d1b0b71960b34ad1717a23ce70bb12b22ea388319141c2dccf22629a4f834c810b403240ab21a61c4a395917626c9e88a7d84ac588ce1644f8e7144d10409b631c4f8992261a48b95a16e30a36c2fc6382b4811a4438b10349025b8a1aaa2e850aca24a68895a5e1065543c8bb10c2042918551d1729a2ac12e20c498a736c9e95308345c9f89b12f2e424c6d9761b6aa84997e17e8d82e98e0b3204d706d90a31c5989b1ae24c2b4bb4ad0b12b11736c558b92ca34c6b95729a3451f03c8ba15624c5383d2aa45c810d21845891f2565e86888519e4944b93311e42c2f4d723626c4ac939562165f8958850a1664b29472aa35c689a613624a5089d13e2acc741ce1)
(k 8 35 0x2161da8ba921a44f8ef2566658912a589b133a47cb897524a988d4ab22844288b97a5847d87115a2dc838990b20478b22f4c6a1643caf841322344509471625340591da479020ba498db13a33c588ab28e989170ed1245256511b47c1de3c88522e25c678ab1512055905217e10233c492b40baa897d41c49456885956284688bd0d1545710bc8ba0a47189b1564fc2088b2361665f89f1426442c95d1175f48392b36a634c493216513227d7958417d34238c43975524838c25942284936a6346998909a1764e8b10ad3b4a685893231c2156117a3484c96e708589512245446895d27648ce29170d2584265492e48984c88b91241c544b90d259476a820488ac9172562ec509070926c4aea1611ea8a4a10b49483aae292b08acb3617a3c8838d220e5c82652517aa18938bd20e6848f97917246d2f0bd39c5b9c244ca98452ca3b53d)))))
(br 78
(br 128
(k 9 25 0x2c53524ca191b25e26c5384c99656430a6a46ca39192864a51711f40c40cd70ab34c464c70c72245086043c9626884bcab3841322b493042926828bf1a65988d90709332c332148688f2124738950b224424d4911229c384ab22e6a85590a584bb02ecd52c2176498bf4d42650513539c98883a5245c568b325e4649f0689492b232c448871ce45ca38a725e22e559aa25258865a0a1c2428b31324685689a9c22c4448d30ad5f46884499620e4684f8ab21438427cbf26420e29d352e64149593123622e5f92f09131cbc8489ce51c244ad10524c2ec8f90f28e564569c20e332c2fd031a24c84f91b1c62928192b2c4d512c196598b221e6991f2364bc0a867264c282d17654c0fe949aa0b2638308d2132388458b31763545391a2845888c9c2045a2e658d50891a64f9190992fc5082598e252a98459ce18e3845f8c29a84492a5b847c1ccb718e24c468691224cc3088b0f232cd50d55241566593220a264e113534446c688bb2c42524c9660a747c4c95a26220aacaea58421c4889796e16623c9914212f234d108d38432c8f95611a354b10b71fc4a45b893085564c745cdb)
(br 112
(k 8 30 0x13525e568911f623c6898114e2ac4282c5173546986a89946c4c4c75243c97928213e838b714147c41c5bab222e33c5892f022cbb5f50b20e26a69845cb71073ec2eca4a160c44f9aa16e524a391e0a116e1e48121451c589a29484bccf1162ec538ab1ae2928d8d118e6c4ce8852ea2926a8559121664c91f28256483a061122c45b89a9aa26442a1e302204638b702c57b4a599112162d8858a1640c879791291e44a95d2825c4489612b2265890819612c6564879292ca42c5d8e310a31c2dcd350c558638b746c53a3206d464ae88d25e41c689722f2236a4a7a3125644c8ab0da2cc47cb71aa2c4224bb1ae2442cc448b9504265350b92b44a82dc8b95a2e4ae94715635ca08a718e8c85c8bb46c15a34d1904235531048c4996333cb390f11635c4b95a29c558a19a6256838b38b10926a8489121724c82497f6042ec36d1746c2ce6a98e15b33c4f8c74654918911b1620526aa92564c09615c505)
(br 80
(k 7 25 0x1da929712ea564b28d53443489495a2525b8d111e34c2c8d516e1a4638794a43697912a574d89716242ed3d05bb021e4c89892e48190f0b9414448912c20831021c433c6ab025b41887907229d293625846b8c721e1646989125e22535)
(br 131
(k 8 33 0x1251aa35c4089917e24e4cca3967256494899410da3eccf14e34c6588918e1760c64397e149620926d88f2fa2152921e27c2c86a8620e4124890b16042ec5fa4a196978928f213e24c1f4cb2642ecc704fa525c8d30bb29cd11491355bc4b8d317e1c4638d51a41264d4ac91b24632c3b88128e6a975312504928d314936c978b10cf31c344991721245591a09a976674188b92c4568d710a3544c8fb2aa2fcb28a71a632c448c742c1b44ad352dc1990c26442895938a6c463831312948928f22244a4b91022f65390f12951cd117b2c421e51c679a22e49916e2b4559da0a18712ed8910219c4c8cb1a636c978c7172489a10bb17229d610958bb2c46b81d28e204658d3112164368db18e8293d)
(br 104
(k 8 31 0x1132861762c9552ce948791432aa20c4a4bb1222cc449890f2252a4996196244992ea094976a18b30d544c4a444d4339ca383f8b2252358ef24e34c16289a829289aac216221c4d89f12639c4c8eb16647827cb312297857d252525d4aa92b25e22c6983c9628f84f8cb1665382ec2c91a714d886b18443851132204494468292ee54c4797b2ccc48494a41654118151c2cd1f25e092588791122f653961122768a4822cbb4a4fb05d8b1354489130b139c5996146c4a44a4124d52c251c3c89108d1024bccf07927c354a70ed2cd174c42c42c5471773bc494cf0bb0a49783f8b3276494439594ac46c77a461768f85d94e132b084c92227cdb0b11591a617c779271270be3bd8926e18c289792ec638b31272626791f2264f4b295327624c3551b0b34bc9595528e8184c80c2768bb524589474948d87111e4f46aa1e199362604698ed494aa8fb02a594a197921e122a496112646cb9)
(br 68
(k 4 7 0x1a62e4768d52922ec488cb)
(br 118
(k 5 22 0xb11023ec204cb08142c8d8b738a5d46a8850e251c559b128243c899712c256448899)
(k 9 31 0x1962b49897924e47cc28ef01244c5d8e094315f4c4bc856aa61dc44d7f24e47c6a4e70cb41448d332b24bd350cb43c4150311e5740994bccf1221dcab97f16b32c42c9989136268c65a865d4c3894af25745fc458611221dc978a58b30725649d99e26a8287d1655d44ca2e22e6849a8bb132938988092967149389f13240c8ba4a20a4d50f12923d4910b28627c6b88b9964bc3e89321e4a8b92c44a4558850ab32c4889921e5e4538fb2262cc2cd7d20a51c08b4a4b10fe29c938914ac414d710b254818c746c19e3543e83124a264bc9622ec205590bf1724f8c72ba1b44a8fb21e1645596e6149f3544186b11e35c50cad1a6216ab92f2aa32c0353123e1968d858a0a184106564aaa2e5ac8f9051051045b833cb12642c50b342458590da31d291f64f4928911c42e4c49252f254c428d513231c819352b2245412c210516e5648b93250442ccb12b22e21c4a8c721e2ec9a9ce08f32c1987d1ae6785c93e135205430c2a8266485a4a045c828e72829584093e34c32cd76043698524e2e4994a416e4c8d20cf4d45d8d718e4dc9988d956216659592824956126205997e8293125248c4086310e39c13545c9496624c7186317222c39c4d50b19e27c3197ea19252b25044d4b294120a18c5d8870a626a4581e4e724c20471236226928ab28e1665f43888f26e4c48d9330b35745752542c41445d8918942c478ab40ccb0cb06115a898a1b325b848c50d17116568b708b6243e9412ea5f4952c51904148589265832c8b1662fc69838976166978829ae1b4778c713e94812e9596234cb18d70ee3bc6389f17643c819990da9288f10a3544885923405224a9889295635c8d8bb2ba2545c9621dc2c9790b311645c308a717627c918bd9170ee27c438a72b424abd91e2142e4991a631d4913151c2048d07940c19ea492226245d4112947c9e9611f6414db))))))))
(br 66
(br 99
(k 9 30 0x2ec3c8b34a410246c7095d29243c46c94a0a252414d126cb091aa19ce1b47090525e30a5b90f176574cc96128420a708725c84097e1293849f12940425220a509c224ca705ba520a74a44d9729e82dcd14c44a4809aa09f1e44092a292488688689aa2029e8510212e48901f52935423680907216495810e14142888111a4c4a696128252448956202236584b91a408d13629c85b025c45089f156949310a22243495a1021ce2b489a520ad2c22cc6b9028297920232c2e89f15625448a323b410f226465810c241477894a5e234ad0b324c5f8bb14108d15a948a095f252448d120a43c4a50b1015d45052f07215a3084048ba525082b5291291b49f95f21e47c97a8612638ce10893b44153b046ae29e84058121e4f4769434c44c5612dc42ca189f27a224708bb1263c811294b02254988691292844083120a1567790305594285850a1e2fc3c8613542ec559221c210e116558d52862dc9ea0229e156458b311e4cc768d14a45f48c97f20a1a845d7f4c42583025ba525244a96127a414fb02ba52106568b318417caf8d72ea624708ad234404cc838912498a195f0c22245f93b1423848c9222522b4b90b092651c7946cc9)
(br 105
(k 7 21 0x1050b72b2458cf2464cc3e8809aa1c25f88ca4a5042dc991de2cc41c8f92317e4a44d8b32064c45d8a109f4944a9133442521c25096e978234bb12a5048392f16e859b6534a39b6948839321c45991323e574488810499b68c870a1e3bc818234949c26883444d112302948bb1992b448894a32828898cc98d414d50d14f4b90d132c4a487894a0a40c9890b0e12fc2b489156534488cb282354ed)
(br 117
(k 8 24 0x14e6a88117238c9908d32c4488323e3bc2dcab0ee23c4a89ba620da5688b855966a48a105b9de4f88d9b61292662acc18230ae3b481119584464ad15d1da988309b60812dc718ad1723546d942142b6832c8d23e59cac9312ba27cbc8db2ea5846a8b91daa08a795d2665048f9131ce8092e6486d90b1565348f8ed13e5048392524629c6a9ae1662023ed1b2c243c9894724644c45d2513e3544489504787714e4687f0c6659073444a42cc4b9923447389f2fc4f4509612021dca484a8a14c48387913635c5f8a71b62cc6885b9962628c8ad1192e492832cc93b4bb)
(br 93
(k 9 30 0xa995a15a4686321e0772b4cf13640c499170c26d88d25626c818fb21e8d84697e0ad4a4929de2522aca138407923525344292569221a29e8829294c42e4e704522e33d010d127c1b6948b941c153344949421c47390b0d21a24696e1a2a08cb1510c23445589589a17244894a7a0e429cdb13e2dc98901354414404892824c4348e72162b45092a0d20ad2fa1b4c290536c5f8a71ce7094116e2546589f4644044152929a584349412621e4a48ba0c0a52414e11220c2a4868a361c4344791965046a9da0ef0dd5120636c9d92322e5048786d3324f482912095177414b71ce0be1f42a9aa3023887720636d0104595627c859c21495453108799927cd108f07246c8d0d20720951568b8e720636d011f6344709592522488285b1e43548b8891b6464709411a24885b8d53b435471883184414498ed2624a45f9660c2404254b30b3234cb042c9190f2262b8730899daa98e708a1568096e1a29e86891a244a11492524646888d2e4c9)
(k 9 29 0xd11ce6d9061126a88b17e5b88292a44c2993318124c9886d9c61e43488d2922448590314e11633cad0b7126564a086d116204a486920636c2e8ed12a42c6a99614206520243c8d9a24c8a09021e436d4926227c4689112a1743490b2cc32cab10135c8c89591310532c8592f1da0db2ad29282204778e70db27c38d311314f43549890135c21645cab11627c2a88721e678bf1a204ca261752922e2ac2a8871c20993450109921658d050692b444c9f26220420c9504fa263181f495262184e32dc38c85850cb744c818db15a4686a8cb106184688db13248812499030a521f4658da42c478251562367187192b1ac8188ba1e5844a5511da012568718811261dc1895146424c40a621170ee18c6591a42c6d9331313b46b8ab0d208c8c87d1fc13e8092a26242c7692215112680834922574409891a227c71a0a598948db27a24497846c4096e2444a5010762b44f8e32cca132434411b4a48f9a2958ad29243c488678679a2418949254fc45d0b1131066487711321e46cb094910f494b304096e558a6a321162cce30cf40c53845d19282344899073125644686894920e4152924a5f84d8b720e46ca39130e72ccaa8bf21e2b4718ab206268d89492ba40c718cf2a29e82fc611664cc40ccf1562324a45094913640c2ace316633c8b1294f4538d13bcb9)))))
(br 105
(k 7 23 0x2ed0f525353123eca09612663b447cbf16642c2ed231514bc41cbd2261494bcd10e11da44c8f8711129e8385490ad48c6785d29a292a89792823b5250ab32c4d45e8c71761322046388f14d2ac4a9c226c539411961f44fa321da33d3110124a2f4469a9262344a110b24a48c679071aa234b9)
(br 99
(k 7 31 0xbb0c09aa85846a2e539030c26481769896127a64af21aa8f864a5e1aaa18538ba12627cbf29a11e4d89aa0e44c2c8649c2176525010bf50432427c8090f27624c7790b27a46c5097626c890b293e0843185d27a1a4679a90b21e48289b20e404978e21de4bc7090313145ca0844a3e44cb0907202164ab10132c414b30c92f413d524a3881384739a929a584988ed2f29284d95a1a25c846c9892523c708348892b519)
(br 75
(k 9 29 0x46c8b88f1ae5348f8cf25e624929071f64f4a88ed1a229242c588ad2642b4590be91e2b48b89b13e1a46a98d2ca1f44c84d1623b48297a0bd3549789f1ae38c828cf20e344768a716244871179112d486789932c1b62c43485313e9a8d712a1965f89b1561965986594e2244d48b9761643e84c9a21669ea0219641c2acd51021a47690b20a2f492844b12a08a18cb19e0a72fc67962534a08ed1a227d310892848d88d354a689f17a2ccb08ab10f5fc42d2f19e26a939030bb16640ccb098ae24ec5ea7a27a46d6b06aa16768610bb3444c51f13d11e2fa7690514227a4a89a86a3444c58d0ed534a18bd08f1f44f4890c28b89887695638885a820ab4d4a094323e1fc3889f0fa3b46885d2642cc9791f0c20f44f8551424d4e114144cc905524a5447184091e2cc558b1132134328ad2e4216558b322e1667089985fa36534b10ad41445cbb17216292858858932162135252a245c6597a151324708b1202a085e8fa27d19)
(k 9 39 0x27d491f6184419a13842a95129a4c52511636c92a3220cc28e7119149494b11172ac24aa18da68450c92b02162b885ace10b1112624c894d45c36a6a1352255112538c025311191e47d95a1943e8a71252347689a8929623b44689f22629c7d87d27abc8464ad0d410e35cbd0b25342c52328e19e9a9311da4143e8a713e2e83491b2541350ab465172b41b4a7404384385491494942b97913e3b498ac220a126bc94250442c6d91710e1c21a443a922168c8a6962648929a213123c508e22e41490a41a81d20a3ec5389f0da344089c20aa2c42e8bd1b6414209121843887d1da1a226aa49a11b62ac494bd16217a828720f29e93109b25422e3c8ad14e2ac8993158427c45c9184aa6214ca388ba1e9a91327a03f2c44dca72a28586d91e3124d4b28e31555252713523427c7109893e13ea893d344c908199238498844a2e26c82a8204595a184419c22c8154d111a164b90e32764ac829372362926893d0b222e9394d28244c8fa026a843c43c73a2e9a89aa9a5e47d95111210145d3b0c951c22e262589925343288711285913057cb145c3687111729d191355044649b13b344324589da117464bd08ba629e868a4a65828244c389aa4f90124a2f4768a11230c624cb909b1622e51b27a42d07))))))))
(br 168
(br 96
(br 140
(k 9 24 0x9582fc31a062f469a662566591f27e4c49782cd330a74bce30558cb40cb129a1471f54115314e5b855d012d415681a4a2a638c98a1e2e434c659412be51c54d330a72a64cc5fa3620629c578569662a69986997a46c574cb17655850ceb17a47c8d96e82828c6306317612c698cb2f42f49f94e21e5985e8ba206ac91d1032622f49f96f25e648d35848295929a3ac5f8bb23a504519310bd2cc931310bd4dc950874ac6545894d2de2362ecbd12f494ac858a824ac35d370c92fcef08105891e44c9f8bf1922ec530d329c50c4b27c12e408a69625642588523a5a88296528e50c4a96f24a2f45a94123a4acb70bb23656c8996b27e594ac9412ae50c50d3729a21c1ae9997a2ae9585e96a16a6989883a92b574a096ea985f8818cb23c5b8eb08f3bc3bc5313344c598a9889afe40d2b0899022b4a485ea3a25c5896a11b16e0729791e56c3253723a44c9889b93316a2dcac94125eaeb2a14e26e478932f24c4bb2ac15f2cc4f902524b942c4ac52489859a562984cc5343c9391f26224a9f88e92a2b28084948daba8297911b54c9784cc9b92542c8d88f23e4bc564aea025384bc4bcbd29c8e88eabe49cca94313e44ca6947324166a492b25e4fcaf90553c2a650c53504e7)
(br 100
(k 9 33 0x67d271032565394d27a6549985250b54c4ad1f10b7042fd13103166768a58cb4bc1c281a0e13e3b4a9a7e2561da818acaa6114b78389aa0fa83a821c24cc9793d43c2fa8193715742c49c8eaa626623aafac2102878859072063b49f8b74bc54ce729a14e12e2ec5991d43c819372aa41d1b10747c2251310f23a4bc819c611f1f4d287f1d649c5b8a323627c41d3314e156858a121e6a843ce313344c9593d2b247c54d5729a17e8385b9da2921ce898e60da6f5370ed1668d83ea8270a6a0cb2162ec718b325e9383ea3e3ac5394d2f258441d1b14239d5d11b26619927a53a3a828a78ad2ce9a8750f223c9b8b327a654c3847aa6538354a758432d0527e14e38c5d8ab27a2cca788f5acbc89aa3e50c29d0712726612a6aa062064289aa260a71331fc5554f10335457a3a2068f88fa264dc8788f1f441424c7d26aa684d4ab96b0fe4aca72f225e87933286a485343ea3eae8ca89997a634b295529a6149d97120a266ae9032f28da020e12821da46d1311b42cab91f10b29c718eb10321646cd513341450a6a2dc2cd0f3bc2560f2818eb1022cccb870a3632c2544f96e1565f5412aa17a898e70e714e718818819762845392f16e1fcd54749b88f13343cb895d27e7d83e88d90324e574958d71de2ed0b23e2668789795d4d42b2ae96e0fa8089f1ce29a50d0509f55c32c5d849c4aac28588f25639c54d0112f27e53c5d95743c384e3047a169989989f35477899a3e2564bc9daba14947480873a6a4ac42d0346ca711d2922aa4dd352ba4fcab88da5649c829da0934ac559530a7a3a4bd0327e47c384e304f91f54caa90f2dc46ce73ed31)
(br 92
(k 7 20 0x1a285a4a1a2a08ac9c12cc9d86a95624c4ac584d116624c5b9da12b3846a5412fa4edd903690b0893448ea4ae4859af24f4c495313f29a2ccb08a088990b1da4f977494266708ee1ce688858e723a6a8505254f43850f1071a297b3227a2169290f5242ec68a360da354769572662fc9d89f38261424d0b40cae8ef)
(br 164
(k 8 31 0x1c292870a6a58447a5e5cc9995f27a6844897111216423685a6a24a32d4714338c9f89aa3a23a9d885aa65e89a8ed2662fc9d8eb25e204598d31c67784796127c46d370b7aa642ca18e32da4ec8ea5626a1c28d88f26e4ad271472e24d4be8d323a6a8b593524c0ef2ec59abe5f4ab018d1b18b2c234c5d91b494aa9c224c4bced04fa4a8793b27e1e4fb034d2f15e55c9d85f1de23c9f93724e4f4c29432ba708fb044a3a4988e93e4cc9287940c2042fa124810e71d42e935384588929da3444f885a5624c2c47688da1639c4f93f47446c9a9371c665439cb123a87810273a3a48823658a1650cab8fb20651c2c5531da276478e31e45d4689aa988448d326623c9b91b17e23a2c88ea163ac658bb1561c27789aa1e26a7682ca4a1263ca0e17a1aa12653ca98d30fe4fc9597a2cc4f87947501)
(br 172
(k 9 25 0x23cd10419563b53110f39d251f641c49892a565f4345530b70ef2ac8392b25e40d1f08111e3e8b50ed125414bd16f2a6898508b50fa8088593f14224a738ed10e2a6a08809531ce4fc4f8a12f4b8a3a0871531f4bd38c41c2ad0b2a62269a889a0624a479410da1031f4bd1252142cc5fa0a7081c289a4a4ac44c7713543ca993f125135354858fa26a38ca710b28297812d0b20e43d470ef5344d4a092f4f44cd3b09b91f504998a719640ca9a0a16e4bc3e93b1c654c8993f095a4aa09f61251332ae58c7da264145327e43c42ca725e7386d4a997a2a6ce9cd2165b4be96707d4d51d1531aa574e69050ba28cca8e711326e4f8751134f487a0220223cae88532a50c9b93b29a3ec8790b23e494b510512514624c9992f2a639d0b15e2f4414d310f32c7d892a065f447c73a0226e899a24485d8ed4948f8b11c22169a93e3ac6589327e23ea98fb068a1e5982048793b25e68887a6a5e8419472764cc85a06077a16929354ac4ad7d06d10a2fc47d353541c292a0e26e898438e738c26221c97a3e4ac7190722651d8d068a6a808988d547479)
(k 9 25 0x28e8289a9031351262cc5693f1ce40d0b28e9889a8931da87849ac221e43839c813444c4439c60d146c39d1f3545844c482aa6344769572d650c288d52aa4f84985d93e8381f48592639d1308126a6143855d1312269f8e708146c719034945042dc38c839992de2154132a43c978eb474bc88190b25e5bc8da4a282475530e74fc1c2929373821d42e93b12654cae897a563e840d1d26e4fc7794e2a69985e85d20613e624d53164cc9591321e5f48d88595325e504414d50af1a63a86a90239c959134f49b9a239ce12164bc6589794e554a796f1de1c25b971040a366883e93328239c8295510242c8796208d9051066896e0d120493162094368ab29e40d890bb1d6684818cb1561b4bd0ab282928504819555e4e326e0fa2ac1a22ad7947c1f5250d123653883a4e2841550b17957438436b326a91d4d4474b522440c206719f63bc5a95304c49312727c9296b1954bca38ed30a708ae96220ac497108916227c4a91321c4154112538c50481956bc88e94111b5e4b708da3a5e4e71952262dc858e72e250471a7e2f213e769652c24dcd16a40bd29cae9072c29a93d11d2d423e4493e26a23e8ea5e1ce3a8538e723a2d45d27e23a818b308a53439c9788f26e44c8d9a93322f4d103ea9e0e49e9372fa594a695d08a2c84d4890d146ca689f0b21149f8b323a829330a24c501))))))
(br 90
(br 128
(k 6 18 0x2248f1562b22ac8391d384524790cb38c4ad1b2dd2f2ac44c8f0c2226938351a22442e8a326e3848d88ea92584878cf2f447519)
(br 140
(k 7 23 0x9997e92927262504a484ba5225442d2b113474b127e2dc598d308136c2c5750a19ae34c59a5e04f176bf8612562ac7185ea5228c4591d29649ccb1290979462ec23cb729211e5e84fae2256658659225942c51d0ab35d0b1da6788590a58417e768db23e5682c4999592624ac6993f14d32d0b0659629796d2ca1468e8b710a5845685199e2cd0f)
(br 68
(k 7 30 0x1671546b2941ad4116f172408974ac4a5712ba2bea98ab28e25247894a4e29a4a51b12b4fc32cd71222b50b0b90db0b13449283094a2ac4fd271ae2145d8ad4a43b8590da5750709788f5553b14d0929a2859ce05ea562cea69551762ac29a68aa6948912765745693f44c41c5105350736d1f0db3bc42c5ca7a042c678673445ca522acaeb1224cba8ad27aa485e8678e7564a495f1728786d8b91ce2dc2c86d10a624568a12e28e895)
(br 148
(k 9 28 0xfe959a213e2d651c384d315e2c45d8bd14128c2ad571965545ad8727695a2649c534624989f6226b29370b70fea198754c1a25ea920d13852f0bd35c11e7d86995a2dca49550da49c658713b42dc4ac584a797a8987116252465a3a5c49f8db08153d274bc4d83f9662ac4b9c213c759432ae39c1462b452cb3176256559c224a8e99e102388459621761644f97a15a5f8408ab35c2fd1b0bd15a2c48f07f25629c6996317e2ac8e8d711b1b656aa60ad256708a517a2c48e8bb4fc4749f92b05229441996146b88658bf2dc0fea181fd2b17610a4f9494941242b8b90c6946408a65b41fc5baaa042b122c6a6a5619c9f8afa4a978b189f2aa2929791e49c20d1b07f16f4bccb16352c12b174872fa3ac5e8b15c4d142c2b44ad1b47c0e12accf0fe4bc7680a9424fc758459ae1844b8cb17e13e0fe5184925e1f425e588ad10e1764f8699721ac4999e17246c9d8fb1625589b0d31f6284a7050a4e2ec569ae0569466787114e27c5591f1ae46c42cbb664156708d32dc184939960e235c6592e6d8535531615249f96d2d613e4284fa8e29a498938bdb0e528c396212736c4991b22632c3392e0a651d6f12521614693a5e3624944b94d4ac61cbb34507)
(k 9 28 0x42c15c5ea6e0a45b97105a36c43a4a3ec9396123654c554174ba8c20e309128e5e8b221c6d8850c2928309a22169e96116f08f04b25e6889342c7186da861145e97d27654d590878d10be2bc5d8e34954d08f2dce105652538579032a625888586d92515e21c4f92727e39d4d2c238c46d2f19609593f42c578bf1de4ed371c636c5d93d2a6ac8b092b33c4bcbd0b09a2a48ad1e449c8d9da0a39c64bca98495491764ac2c4491f64bc6da36534559c233c388b714256465a3a21e2160db2568595928e19c42cac90a7088791e1a2ae8fb1566842893f292475250d146c3880d14ad0b0e25ac8d8911764fcd08512922ac8ea4a9e93b1da5c88ea3e12f0850f235d9919e4bc938b112e4ec3e9551ae6da3a25eae8a48ca23a7798526e46c42cbf11e23a2fc9f0408bf27e8ea7a17e4a8959493445b9c28385c842c689c22f5252360d142ce716e4ec768b11968984dc25636ca52b21448f91327e102b2972244719792e22f48e8b149541)))))
(br 140
(k 9 25 0x6442052505233c458a72da0b14945e9611544a85e91d26633c399952ca32a4095a0520da36c5d97234c659613b42e82e4ed1961741e4c896d1652c4ad0b95f447440ac2de8a6a0a25640c25ca59712da5aca78cb2ca858a6a0a1f453840949172928e310358432d1d6345c424a58a3a5b4b28a4a5e1c6829530ad20a494978db36232c71a86286b0b4a0a329a1e94a17e0308972c4cf1da2943689512635c5f8eb42cc29131a6ba8635051055c45c94d0bd4bc534cb09297a739611711742e2858cb1ce414db03e8551025e833972494828cb3b4204a505f9623b57504097a36a361da534ba91d1c429a4090a9796517a24c3888713e2bc5d8458ed162674428ab10e2cca30a357c4bd4130a14635c6d8e32eab68ba92b25e21cc296d282a982ccba9461f4cf11b51c17a9792719b4cc59db12e255c4ccef1624fd050a726643ce710510a36d4d0ed44c50ca093125651c3e93340c8e842cb32562ac438959ce2822c4819b649c40ccf17a23a458c6a9a23676996648282939964bc5683915633a5f4ba96115a4dca9a662864f87d14e46d01)
(br 100
(br 142
(k 8 26 0x18941c448095416253501ea824a8313825b4c690f20a5d4d50895f426a6a90f58432c6aa9a12a71883aa626a3ed1b0ab4bc28c4c42628192f1de4fc6a97d705c90521569a9073324088d94220e5c842d9922638c7d8cca0629a4a8b32ae43cb091b081a0e49cd893327632c8990f15346c9e9cd063654aa97d19e9a86aa5ebc8678af1c625e5985197e5d4174891995344d4bb0ab0a4254a138436c126b08408fa659531720d2a9e414aa8fa59c128a707a4f44a882b2a206c38aaa0e12e59d8d10b4c4d50af14e57c6792f21e414839460bb2ac8515f09332c38c9f0bb3543194f2161668787f0bb33c4ace73ec1f66a8a33ac1614bcb315e2e4588c2a487256111225ea487d2ea1c4bd)
(k 9 26 0x55877a369d96513e1de4ad0f05daaa3ecb293f27aaf89799e07f25e8d96536c15546d0b40c1468590354c4ad470a491b57c58d6527e51c7792b19540c57d3d10b54c4f89b99e2167394349c36d4d10347c20e6a8a319e1b47388b15620e2ac3548d8cf156b0a1611b1aa859070d420e42cd11c42cd6b16120ea7827cd505742ca7a1e362695330d11462e24c4c2933354cca5617946d03362129d52622341e9811a23ecbe87d10b6949e98506d1076956106d6f442c8d9cd2aa614678e737a6590f5241aa83883b121cc598fb1ce1aa9788120655cbca820a9a0e57c989630db4ccb88a734a4ec41cd10950fe3bd0f0a26aa3e21ea6a6a26a3ec598bd27e3bc4c50334a26e87898a5663442c850eb15e28c818cf13e51cab1721563bc8f0b350c35507282216cc88192b26a4f4cc8b917aa69753b414e3b47da6a53c9792710b4c49989793520e8f8b111b21649c2a8ef2064cc979aa06aa3e3ac398e31163b53d23627c5887d1f66c483927292a18988989b621c4f8e31622acbd9851026a42a9c92064fc9a90f5342057541450446d6144c1495849791e0f4ce90325643c8981f643c8291334a33c4f852a0e9aac22347390b12f292c494d11b63446d432565197510a504e1))
(k 9 40 0x15a51cc6a4a6242b4bf2ae146a197d36a19451c8f16426a5685511e634d09952ae6d4c4b52254d899d2ea214a690719e644b082927a21e6a8a70bd15a808ed08d9c25081255ac8987323e4ac468e76249d8cf1e4a98db1263b4be90104689f20a284538cf0ea2cc5e8aa1cc1e9250e26f5350736d4328095256649b94d3442548d88f17e10892ae204a52880825d0b2765d88293e1764283445da4a2bc33c85284494fb29a24c344809b61763e89507097a1c497a3a1a29a89e93541c42c0e4d50ae27c558950ea474978d3116518688bb29424a2f4e115e4d4ad11d2027189a88e97a6589293523652c7189315615a4150125e474508a529c20a1568088f24e49487847aa650c3449f1ce5d8cb11b08b4747d8b5a4a5f4ba97a08717a9289f26a5d48e8ab0cf1a656a16a4817a9ab1251c1c8928ca144d08a495a4f44bca6a021c2508db6a423a5349297638c8388e93f23e36c8394310a254929aa4bc65af24483b4bd19e10b1d4d51472341d54d10a5c8354a48bd344154679725341e97507097e8382c90a254558ad0d126a8289a9a6474529020fa19e354128d702a9353554917a448b30252fc11b1ae50c4796d2aa5f5492258d31224aba9620bd404768212263841a82de8590520641c4685d14a6893710238c55a4a4744148091323a41c850ab4d420a39c7592b26a33c8393325e6891d0a338447caf14a2fcd50d132c588928b117e32c80af2a0824a8ea921a24dd35058a92474569021d443d051da294558d514240531)))))
(br 148
(k 0 0 0x0)
(br 174
(br 96
(br 140
(br 133
(k 9 23 0x3851b11b4d4b796118e32e2c2654afa6622e98877853a628d8caa8609d584ab8bb28e2c53f14332a97875ab62062c25e8c91ce2c54f12c28eac9352ca9b832d1b2ae2d46989f2c65ecac9412241ce63a562ae2fc538d312b2624bc9293e2ad2528250c988b5162584779350ea99863a960e645c5488516a56877a3602191e558b59c250d030b70d351c958b11ce3bc4d8cb2865e813cbd0e614e8182193e13613897ad62a477858a6a6b88188f16b4d4979432de11e9f92b0cb4dc65cc713739cc90eb1065d97d4acb284ea62494306aba6a5eca59372362b655d0317e2ac4793a4ac6586d1de654b291b4cc4d45895226a384c70ab26e4ccd399931246cb08e72fac68494e126a26456af21253bc3a8cb18e4fc499171335049aa0a0b11d42c4d70932ec9a85893e26a568990725e84bc8f15646c9b81d092494b50d432e6b86998e1266495b2861ae6584d96229632c32cc723c26cef15b3ac2748d9761614c4bf0a72c6738ab8991622243a8ef1065b896bf83e8a1a8235c44d8916d46c55c8f11b5e47089ab2259446d631662c650d2336e15b4d49ba9a179535a905da6e2869a93329e2ccdb96356445c9f8c935a6dc738b129a2d42ecb72b227ea1899b5298827c3f8b355cb7a56a984c4a72922cc9789f14f50c1cc598a926455d9b05fa92292a19376342a6998752464d47793125eac94d0ad13358c2a4b11c226a58cc71432cd250ef1f431c778b729e4bc4b9314ac1cc3e8cb17e2dcdb92f33659c4c8b312e4ad4115717a2c41596a11e24677817cc920a5f87d40c0f44795f1de1de5243695f1d417cc92821124f8bf2eca3)
(br 130
(k 9 29 0x266a392b332929891662c4c89412060a66591b2c228e4dcac90327ea68298b12b240cbb15954c4ccc89b10825852f1430b34cca58b728254c8f92f1d6af8ac92b2865845195729a384978b71d62eca9a4613e808be92610128e166a997917624a6649f312584532829a8ac8385474954f09f15f4942469294155c6596129a405751650452c4d7047ab2648c783acb312b32c1e4d34d46b83196e57c4ccbf26e48c1929a90116e52ca19470be2fd6b0b723c27426d614fc4fce70a308f2c44aceb49c4fd750a31d6d484f97935a08e958e7494644998bd13a39c51d7959427c5f90116e4945d4e72ca2f44058f09f5345e5a909d32ca5ab225640c9992f19635c51d532ae5854126423c5991f10119251d9f16163454d3308f23e53c80aae2665f83f9332faa18a98b92fa81895899a02274c7127045494a093f03757cbb45c4cc28d2b12b40caf89b15f2ec9f895a4a6a4bc9992c22665989f91f26e654a795f35c39ccb0e746c54cca88db32624b111749c2a69a99529e6a4a59274bca7)
(k 9 31 0xa383854740c758e31565dc6591b2a64044785f8af84f9a6226778bf384c68518b340411e9189f2beb28ab877a465b88987f26a32c6b98d2f6405470ca2c25e9320d7143264a69c25883acb131a5dc5e9332c255c4047705195748c2a6918d340c23cab0bd2dcb0858b1231cc69492ee7085fa62206156264b116e084408c708a5845ea8223e23ca69470be31c5f9415947d04e962a783b9352b2665251332c64acbf8b92a653c5f8bb2ca624a48958c7534408ab1530a7a022ec5311e2045c97f156ab82e55751c4cce10a3a669281dc5310e5fccb1251354cc95a3614755d4114128649491a4e4c4e702c42cd0355c56d6113e9189a9ce246af89a96e246988cb24a538b292b0f25fc428810b135cb092515a2dc8d8b293a634b525e2cc4392a4d41c54112e0e4428ad09627cb084d1322fc54d7d0871d61147509f6346345d9261c644854c6347d23cb58b388927c959012ac1c6ab8bb29c2cc4cca49c6166a795b2864ac4b89f4bc4bc988ab10e50c4490132c2a6808ab31c26a4ac49828a664bcab13232c50ca992b0fe3bc9799521c31d3f0ab05da464793318e4f865a9619f1fc2ccb52024cd27038c8f2ac5d8c710312c998932be4ac3f93f1de1764f9365e89d17216a2fe7592b12f31cc6855aca18e4fd472021625d89292b13e47c2ed3517228e9f89aa82584a792f0c699298aae3525fccf92b28e5945d90149cb70b317e0e42685b93a15721c4f976176c69771130bb54cb10b911e928c72ca28623d0311306d2ec2dc9b2c6162958ab90e71895898a824cc5892615b38d2f3844bc3999b29e60c55c21a861fccf8ad9d618c2e4b31265ac10d530bb65467d2312f286bd8758bb1dcb183f8958c93ad2715744c38c5589a9963247588fa5654d3339d17)))
(br 128
(k 9 27 0xaf99250d572b226c5e8b72d61434c53f131354bea2e24650d1313152ca386396f26e2469fa0a262aa864ac220a2e2585173422c432aa1ab25fcbe96b23ecc835523286c486a8e31562f458989524246b28d13362a4a59372be5ac325053226a45258908a27c739530c95f45895523e938af9172d651c3897713e5948997d25634c48d5916247ca6a0617e5bc8292b2b244ca78c716a8381f41f52b2762ec4388f9562dc4f815c8f9aa5fc959322fc758cb0d5206abab21132658912329c18eac891aae32d051052a444c1aa448e747c9586a8fa5944a89915252cd110327e44c3e97f29e345611032be98848d892fa192b084926257cac86255b126638639594fc32d990632ac55c7f1ab52c38c5fcab4cd1709917a53c3551f14b3245393f15914b3553315251c5ba0e2545089d0ea594b69a13226645e8871b441ca316e44c8f8d109941499882996246758b111239d274d44d439c91ab609f3550312341c40c699261ac658ac86aa065589b0a9a26a58a9a0a166ab86495349c41c9896e0bf41c588b729a39c9391f2de54c5a9574eca39495e416117ac49052925fd3d1475b4228d51622e24c5431b149c45ca499953c50d4d123332af893af247d1b)
(br 152
(br 133
(k 8 19 0x40c5d4998bb0fb53491812d0349431cd5564a582927e09310d1b09f49c2ec9794d6542b4b19621627390265457ca598d156768644ed2ec46c93076a4e698768b31a2918978a69da48c9b8c750458c689aa2fa28249d4d0ab4bca1879246958b294111e24c8d9ab176176918fb123654d75242fa1cac227e5b8998d316e5c41a6708932b239c918b727c9584187392b4cc758c73544d44997d2be6543c89f35c3548d9761aa126709492b22ec3e92b2e23454d09f9c245c95840a921c222870ae26545ec1b87f1d631c692b448c92b1a14d26a329631aa2743c8d49ae4bc32a6a94e1568d88bb1a4944ac7d1252ecb12a4919711233ec49d830831f65f5171da22ec697525eb0893ade2469b8939aa1a93b4c70539de28ce490326a2966393722e3ad1b04f11b31a538fb2ea14e918bea2e384a08ed5244bd590c72462fe8da8627e13310d434acc9)
(k 9 27 0x12732456893a465dcb88b7286246a98d11da31c0ed0e12054965412346d495942c4ad0ed4ac2046a8c75340d2638d527c13e638eb29a2aa6a97b24e3bc718bb0f232d7d0572fa48d710d5504524769561aa086768ab2821e49e9711643ad3505bd65524af8ab25e584b88ed29a5044fd352f6498588e70eb25648c9f2fa2ae71895a5e32c57d4d12658c3ad3356450c9f83ed57156664b097627a8d92b2fa0da6a8d4a4e0a955c8da9a1623a8559594d4a08959da5b8b119c4093f0b157c2c543058a9aa4857d6f67c535271a9162998c682229ad88e4ac22e2392da9c20770eab897b02249c999b12c231ca9b060508eaabab239212a589614d416ec69835f425439077aae14f14e2dd8d0ee3ec5c54323c23ce12be152ba854d8d14314d5ec7091e2465f4ef2beca83bd8d5244cca794d286498b8a7e49c4ccc18bb1c64b858a562685084d05a6942c255d532eeca9431570dc55c850e75d45d4d51714ad3d0bb0a111e3ad571a949c54c40a362b220cb0aee18ea487399608127ca99562fa5252f1612e2284d50ad1576a4b13b424c55cb11715d4be83aa4e0e42aecaa7a12a4f949504c945c0e12b43856317658450dc90725c4cc85d96e4d439d5945cbc8d74941a92b253c99aae4fd170fb57c3b45651765c45c9313d2b2cc897af22be73891a6a34c93a3e2ca29246ce126a2c29394127a0c946cb12a626abc893864a3626cab1431c2978ef1a625ecc8a48699de55c32427c4989b156b097e35d231571431c24f8cb29a4bc9b8ab26a34c77ab22464bd2b076aae46ccb92f0ed3bc69a3e49503))
(br 188
(k 7 28 0x11b20e354be94f5849987d1062b45d8e72aa27c7193f29a2aa565132e22c2858b52ae52444c44c8590628c50c41afe18e8d92f040a166b885ae21ae828e70ef2ec415270d72cc2922cd0b2b429258493a1639c8293e2965c5351134fd2506ba1634c899712c21e4568b720a7d8585232aa5d4ab90729a4bc9f89f29244d033846891f)
(br 160
(k 9 29 0x18916e4dcb79c947c2be554a18b747d992962fe2fc47cd319655417a2aca32dc2645caf62aa75a4e14342d63044a3e654930b71725d8698bf13628cdb8eb18e57c4f8b73264ecb79a933658c9b8cb5640b31d6d097f3123ec499722aab79592a6584c78bb45c35571155216a384c91f35c50cda94716e0d520e939591623841aa5190722444cb897f16e32c85af6312759321c4aa8e710345c45cc707392f4aca38d752c0ab47d8922625e9390b2ce18ea58bf166768b58aca0e9f8bfb324146b9a124642cca9912643a9c931e31c389672da2fe58d832f651caa97d4cc24e5b881ae24f4a38eb58426423e5185ba1632c32cbd1c635a558bb2244cd6504494607a5b8bb18e2cd3d0eb0ab225171b50992247d10b26658831c6b49f3b4559171ae1563e8af9172c47113324e45c45c99a7ab099208941c5990525e50ca593318e5f49b961345351710ca912344b088383ba2e648919ae414a997f12f42c40d594d4625472762e4d491355c5a949)
(k 9 34 0x1472764d424a958a32c6738b51da2567d89ab2245ca9871a5e1f6a498d1432929184fa7e3425684f9ae163564a392f1054fd3d14b5c45d820c999172924dc9e8a3972644cd98d0b1292958a4a5e12b2e5654941c68ba6a1ce5682ed2532256c998ac9564bc599a912a54c9f15941c6baae20a64826a9192f13e41c8992b3525255940ce11073440d72ae409233844c89eb422c4354fb0e15bc38547206274d89c1095b262ccb794f33a54cb59132ea2dcbf97119645ca18bb08926e39c5593b1664cc6a52b3842590522e27451d6527a3ed252462dca9aae4bc1f6a3a96246caab232445d3f26a85870885a8e2cc6b92b20e1ae919631632ac12cb118b3ec81a3612f13512345ca59530aa3545e93316a2ed3d13e53c1d52508b9a11d54908513f2e4fb076a6a8189e9492a422ea194f1f642cc684cd354fca4907296cc8b884ed8d5f4a199513426acc93d44c18e4cd35274e11a2b081c6b28d314672481176292a39b116a50c1c8139622e48d9032265ac5b905246324da89d0d0a924acc88bb2d648c5b8c93b26c4ca99926a9e8d11da3ad270d31134d555050c938b92ae31c2651b22e16454889384688e716a3ecaf88328e554899714f495b1207d0a326651ca5a4a264429950961123b9051f64bcc6891933524938a496a266819c254c5c870aca5843422c41c965172708fb25e4ac82a36085565711da3243a98922ea691f))))))
(br 84
(br 140
(br 128
(k 7 18 0x2fa638d31ce15a6d87d0ca38d4d14d51c558b120a28e5e48f9432fa31c518ab2c25b85ea1e29248c5f85fb6243c638b52ee8d933099a0a59446d4d32c50cb28a32369385b9922b459a2e2fc588651ae34c1cc639b60e69b93315728c644bc9333524dccc9710d28288293a2ac2c23497f14650c6b88baca658878ad2663241f55739d35)
(br 88
(k 8 21 0x50c8f1052e25f9532b20ab2162ec5e97e9a85b9da4ac8988d9ce176a684dc9a9762647194623629a5b9b6216ba8478db17e8b88d92b2463b47794721636d2f05b8858e25fa622663162de98a2e0ee38d351462169b84d4b346c494ab24e11750d4708f2f442c46c9b8a22dca38e3156258b194726a5e4c184717a45c559312be4cd2f15712b19c5da0a0fe51cdb32c1066c4b725614422ccb1da05ba2eb89b10b71d6ac8ed21e1dc49c98996388878711842dc810b8a0a6d46590f7042dc65842196998a33248597a54cc792b13e47c32d351914949f8a510b2ec2f52318f5249383d10b4c4ba8bf146324d7)
(br 152
(k 7 19 0x53ca190f594c684e95626ab08c696524e54c9f9754bc60c612ae1922749997714355ca98325430c25d4a9a1636c2953f45c2862b48baca4fc9a86939c22e42d6531657c5a88595648c6da9a14e2c2649752b25350b166194528b517e34c184a996e2ac8110a0db324312ae27579)
(k 9 35 0x11717326e62c8f14b36c91851a6a4fc6ac4148f2746ac9b9952fe0b44e8a32ae48c9a9da09aa167697b14a36c9583090b45c5950531a2164e8ab89fa2e34c6d9052c64f89bab211727c9f9c614642d0f11b15a236958e36546544ea5e2564bd5350c28c22431d2f27e8b91b13543c56a3e1064d442c8b24a2366d89f2ea3249f8a535c23c6591b2a628c918db0658ce8288b9052fc598299172ac2fc5991624a538459a62ca5a842c9d1175349911b2a64dc8f8c711e568112d6a164d48297a26a6b8ca85197a878c909b91308a34c5f95a46c879ad0c7414ed08293e0771565fd65146634ce86588f224b88790b75644285593254c5945b98d1322754304d26eba89a8d31842dc2dc611665e50542c20ca39231724fc8b9592a65c44c8ad392634db1351171b63097120a214c688a20a0d695a30a166484f86490e2aced604810c910b3b4829955240c94bc6d9da6d4c59770ca2f431e46c5f93f2b631cab93325e132bb93713a1a6a38bf90e5c435c9f1b6768cb1562f53524a25e5e4929432e255c649330c90da674d29b53224c92529a21c810b31245d860ced31c6f4d70631f42dc950812942653303d36c13c710a355c3293717128627cab87d1ae18c5293a1026588d9792ac29c5f97a9aa1649c1d6858bb1ae2f4bd95724a49c5c57725e2d4b193336e51d23063a8653ca59c12ae1f4428caa4623c5c8cb24a1dc9395345c15a26421e979772045d897b062869189f19112aa69da29a5e8ab24e46c928cb52409a42c3bd0f5344e84cc5b90262cb59231721a48b9276b44dd7124a44cbcb1ab0850d353823025191f11e674318ab0ca2f45287d22e26451d5920a132c884e90a18e32c2696e4bce7))))
(br 152
(br 133
(k 9 25 0x50c9d91732265429c12a8d8bea46bc8811651793446d24e274d51711c448c97ab20d55c43553b2464cc559272a6958306bc92b3248b93d2aad881b4d51531c43532a6d4c09b12de4dcd691b72446d7d2b2634ce8a713a4284bd792b410224c4f93f24e14b43c998d0a5e5dcbf94f2a649c30b064f57913a655610cb1a235c938c72de4ac428ad53423648c57cd721eb29591561f44084910a45cc692b0c22742b2c189f17658ca190f31a4acb10d526643d4d52404d2b4b09b50fa18cca98d22e6844a85391b0e45d53d14a1c45599214e58b521a22fc6b91725e31c1a26aa562562c9a90879aa31c6b8bb13e5382fcb117631c38a36214b08ca29a2564cc5f89f16e2eca19171d646c3ad551171ae29a6599d1a257c4f8bf43c2d4538b32ea4ac6b92f1a22fc4f8ee1762d47595624e1ae9792b22e2758d2c4d888515a585990688d760c5e42c8d7354b099918e2b4b28db15692817943d9917935c43c8f2ca6395911620c739230a336c46c3689d0fa5d824d0f0fe25c458831ae10f20cbb3543442ecd71b620427c8798e15697b062365984acd52b42e25945daf21842f2d394a24aac83f1625f8638d717e1f45a99512b2c4d089d1762b4b2b5212f1344088b0ee2b4ba9952ca1ac278491266493d051a1e1026b97524e54c419231a22b45d8d697e3244f8e7126539c20ab0722946d863a964fc4e9271661025693d1aa24c3552b3845f9351962dcd3)
(k 9 26 0x64847c52d5f1564ac7094911f54cb794f11e2e2978589ae2f2ce9f66a4524658bf16a4cca195f1de31d7517536c2567099926631ca48db2b41b664a762e26843089d1ae32c998c75842ec324e125632c63a9a1c292a360812b417e5696126a1c24f96e2ac23c599621623885f90a16e3ac639aa5343552f14d1574046a93310136c499830b108ca48a71025845592b25e5f4569961232fa584a4865a66a698314e32a404e112f1022c4d3ae216224eb9a361962c5350d3aae4cc939493544d46397d2c22666a9431025253f13f13f5c45c52f2be634a98e14f4c91650bf2c42c4db1aa92a2e1572465ccb12be534d89252fa634738e12c631c3253309d2149eab223629a6489f06a23c638648534c946d23085204bd8af95a34457c4bc27c65abe3384bc64866918918cb1921b4568d318e4cc810d125e4ec539ce24638c658ef18e34c5d8699164ac7394f23e4cd9f058a4631c97851a6a0e54d12f4dcd50ef10638c4e99914e26c598b55fca199926612c268612fa57cac9961c662c4d89f17629cbe99913a46c770771aa23ce71a95944ed3d0cb21457d4908f6c42c4bf15a31d171990fb3525ba4a19206a44f6bcbc957325711064ccc697d32a5346986113a665610a31a212a6a8a50bb594568308d20ee8b8b10c724c2fc8b9361469785a8bf35c28c8d992236524a68a32b252d7f13b27c28d33051a564cc6a92317e2ec4cd252fe6986391b24625e648d51622fc929c60b75dc2dd3b22e38c9f89288b9aa5d89296a24a589491ae7d9c21ce1628b88d9961ce9d851a461849e8738ee0ee184bf91b0cb1a4ad4050f))
(br 170
(k 7 30 0x246354368bd1f631c2fd330d525e2fc56a4e2469d8eb12736c4bc6aa2e25eab9d90e27243843551732465ac226e8292b18147d35236214ba8b11351612468b88f1023ecbc91310152cba8851171623445288111e3b442a1e2e28d86591b162938ad1aa4ac97b1242ca48b9)
(br 128
(k 8 21 0x43c5193b2c25ac6d94f2be4fca5a866a4a493728e4cc9381b50f17332e4ac9b9a905ab8853a925b49382dd1759462448c8f2e64dce10eb2e64ccbf96b26e6da361922ca5ccaf9331665c51732c17a919951954cc959132be4dc87a0e36231e1922dd0f33e2caa196b17e53cafb122368388da764dc765331ce49d0502c4c917e112638bd0da8b820a6396e87871a9629a898a1a661924cc6a55747c39cab9460b69992c26750f6046b8db26652c8f90554c43c43d434dc55817143ce31ce04234a2e13a638ab1ae28c39d1332c2a65b9330732b4658ab296bc8c4875a1e13a91870ade192b08cb17a11627cab26e2a689a0e05597e32d0717a44c8f8710ca594588ad1ce38c8b93749d35)
(br 56
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 130
(k 8 30 0x12514908f2564f4598518ab2ec1f4b28d217e4c8b70bb17e332ac8b91144ad2f0bb16e6a842d592242f695b12176224c89891022dc850bcaae6c4cc9892944f5810895c52512b4d418e92902a390e48c9d91720e5c4448721a46a92f1ce0fe5b8a512f2e4499533426550f31a25418ea497121e2dc9d16508f1f4a688b2a62941a97110a3ec4c88796e1aa8b9071a22e45f92f27ce10248689aa9e9920b72464bce10f22245e89d33a6048d8812e2534429da19231c349751722544e8931da2f4738c224658927)
(br 135
(k 8 33 0xe487742d5915a23cb891b2262b271885ac2146918859f617a2b4d50aba5e48c3b98d29e1849f94a27eaf86988592f08e624b89611c63ba8e179224919720ef48cb70b725e2664ac978a731c50d1b1f622c4bce31611241764f84496e0e4718690c259c509aa1762dcd115926421cd712325448cad0512c415a919252fc0da6a8e31465e8a98bb29665ca393b0d24cc9b89f25638cb288b325350e316144c3552b1595c4568a9a36498859671435e49aa4a27c5e8b11de2ec8389916e6844d52b31aac8ed2761a69191b0a344cca953040a6a4ec9990b16a2e408327d3521663989292635611613546489189dac24bcd708311223c6b8ed132254309535c42ec6393317a49a9a16e1b44087d39ce11430fb5247392f10a354b88b71d64ec508b1246704959952a62e49989287d91e2dc999a131a3b44e953564598cb29a8b93d)
(k 9 31 0x10e264598bf94b2c435c898891762f4a1a92204638d6a7a5bc6a8a49724dc42d2f1a96d4051aae50d7f332858bd17e2cc5b8a5a462569dab212352c5650b44c524448b727648c348472c4564a59374d41ace317d18414342ca5ab2b2a4a2929f82169d8a4afa4bc9a8bb16251d2512528ccd85cabe4dcb992328693850d0b5c428658d0b3066046d97326e57c529231726bccc8b720e3529a97125e4ad1b38426eb0992091ac260424657c698ef1575650b25e2dc9aa4a53ce11a229258892a7e24e4cd1309a831d6142c5c89316e2cc898591c6564c58a3a461a65686138442c8995f2ee664b2a7a2c4a98c952c44d7307094708a1a4498a50ca29cd0870a9a858b72262e4649532ca354978b146c42d711dabc8999ce040b1a23c5247f3625ecc084298e2924c92f12558431c5da7a1654948d8918d22c45f9532dc2b29295331246d71161324e11250da2045c8ef1ce2dcb88db1563ac308b1354998cb29a8b8236b08b091b4bccc88daf22c24fd231615c4958b08b744c2f4838479472462e4d68831664ad4917d45c999350bb57c2f49a9172f24f8ac89f44c5953f1175c42e47f0b346d25384fb)))))))))
(br 100
(k 0 0 0x0)
(br 78
(br 80
(k 6 23 0x2ec5a8d52ea0c4598b1302124568853845587516e16480834ae2162105124e113516e3b4989aa0ea2c870a5e5d43549a8b336234c678d2ac84987515a22c5a8ed1624c4b8aaa0d54c4d110518415a588d5494584b9)
(br 128
(k 9 35 0x1195f4478832668b93224c4d4e31051c4aa9962ec2c5490f22548189f23e48c6d8829ae10aa993709f34c6389a9a20b147c9a9552921d48c9130db2dc5694606932c939233325d42d445cb750ca48794f41965b8db17635c688c70b72b48915613e36c34c688c717644a0e11721e44c5a8ad2a635c6893248cab9792aa4dc9994914936c8387958416e82a36236988688db11e132388d70aa21c2ed2b1ce1623f8959961763485fa4e55435d3d23614148c8da9229c264ab0992b417e4c8ad45c45c458af93e46c91955266524938518ab50427cd11321fc8914319949d0508f17e4d85048910e1e4499272f25243f8a32662fcd30538c49b64493d13634c879130c224c3c9792921d43491b20a6381f4c093b156254828c0a2e44869157504d891b24e184bc96e0d2989aa14e31c478b51352245d8950621463c8b110735caa85da7a0c741d4910521443c9a87510a688a4a364c42648d9492b412c558b706224c4f8750f25e4348b115a4c430899354e1)
(br 112
(k 8 27 0xb79032fa3484094646c638349aa0ad074b10bb10a7d867a1e1aa14a6221668a92604564978f223643cc095521645c558ad16ab098905da92246b09594f48981aa46d6125e4fc58858ab2bca6a063a6aac9892924489e93530246cbc9612625b845c898979a635c5e4d54d48591b3125245a93211e28c46cb733a5d4878852e438c828992be48c8785988996e062829032be45c7390b0b317b4ac8983493e35ca390f1612d4a98479164dc5d99e13333c44c45946664b10cf18d2dcb906794626c8994726a25c5b8598c62ec718e71242b48510b2e244ca393726a63a8620649c791491de4fc9a9531354142cc9598e21e2cc9196e13e43ce30b721431cb90b30b74ac71a2e97855842d3131c2b53516e2e45889946d191350ce524858b923627c878a09aa20c6b8d115a2d507)
(br 158
(k 5 19 0x4c9aa9895328e39cb08691f6684ca9350e25c4264448d5504899071562dc8b905)
(br 68
(k 5 17 0x2e20cd795c4cf2364bc494d30b727c156a0afa196738b88cb3b4828779ae2ec63a325543c999)
(br 92
(k 6 22 0x4149788f2ae27c7783a1b5192920cf28e5ba2e164418bb1f640c8d88c8b0a0a92831d1943c3b4ad20e2366d955)
(br 176
(k 8 35 0x135067a6aab92f1ae1c49391323641c42c5ba4a0842b88c8b727c4d4979a635a55833d355f4464c090f16e0849d85732c0498ea1a4614d4a532a0ed465890f216e2fc6980514e524288b34146d8b51aa4c9793421da2b4b194720e46c9198d1ae52c9b8d324e4ec5292520a6850b18119e3b4d890707234c9f10b29233c4f9172062ac5a9b14bc9907a25eb89791b60842b8691aa409a9332035ccb13e2dc40c99ac68c99916a36c99119624838d507a084d48bb504aa931)
(br 44
(k 7 26 0xa190320a13e8b85fb525242dce712f2ac44c8312f35c41450d1716e44c71996a08ad23608c99e2acaba827645688c89f21654c32d37246c0885a360cf4645ba5e9a907067a325c5251da4c999073a325c5792aa6849885d4a524a51c5d89310e4d43891f2262047382fc2829596b32c778a193e40c42c83042aae33c4150328c2045b8859969288b88b89251d2f09743d193324c81920eac827c8797e6a879)
(br 152
(k 8 26 0x1194bc4654314a4d4464ed052216ce885a3665422e8cb9222e42cca93b282d488caf23446d821045c9daca5f4ad1da42c4791b0ca344792c455819685a32654bc8ed6645d4b70568d142c8f90f22e2945585691755c5251b16e2482b5170492ec124cf12636c4f8d118e4ec7797b1a60d2204c096334234c204a72ca858190626a8878cf0b124627c5d90f33a2ad0b1da47c0923495345c18919564355b11a5292428594b791b362684be8615242fa8591b22e294bc8f229c6999916e5c525)
(k 9 37 0x16600d717e928cb2aca18a70b35f427ce323616e1cea1aa615733cad464699024c8210aec081964bd192ce48c4191f1ae42c19e32d191aea188c92b2c647c6bade2ae8285b9c64dc1668291324647c3091720635cbf0cb2d4cc8212645d9075046d84d45582118e2dc8f91b2b2c09413b4196d8a166593248c4d4d720a45c768b29351843524cba222e6a4828ed2cae08d8b3a13f644bb0bda9ec483a8e254ca38658308b392333c993122ed4110b2d419155d2528e5f818aea0e71da42d3526e54ca39171354bcad0310f24941e45f9031c645d592a651d431051131569aa360c2322504cf13e0c25f97531251cb70290f45f47690310248c48cbf176414c48190e235ce089528e2b4b2b1a8c848ca3a325b4c68b7b5a24ab28ed07a2b4ca89788ca1649c7d9055f432cab12b25e43c5d8fb24e9b8b2a3636250575042a4840d251242464cc44c57d4150c41949464ba8e71b62267684913256482b32604b110b11e49c5254318e286cc91b0fa3ec8f91321e6a83528c8ad04215d811191da2ac82882aae2b4464738ab1f644c82b065b44659928e124c09624ec6d8d55e4d080ea16f2069591732c5385b97e4dc56842d434948d8a191b1c64dc569914d419ea0aca22e15960c8162c5045b8ef23c18445d412944bca19a622e8f854d0b35c46c409533b5190324c8db392664bc9050978a0a8610b2cc8b9031de2fa9794b1c654c9b8951351c4494770cb16aa083b8cf10e48c8290335c43d471841dc3a85110e18c3488b2ec32c85a3605996e30856932bc84940752320a3b45d8d71844f9373160e48d8ef23cac81a4264752cc4948f1ae5941a50528e4d446c830992b41c8ed12a204310ad47d19392604b11aab8955))))))))))
(br 140
(k 9 30 0x10292962216ac94708f45c499031662b43c93110b4bccf0d72ac7191b0bb0b7176858e322e6d80811850b534ac90334c33c6d8d33b42de929990b146c7688515a5f87688ba5eb08c704bc7d1ae588d88992664782ec8f224a3871a922dcb097a081946388b717e6a4ab9470622ac42c9b847aa62f44f8e32642dced17631cb0a8212f0d22ac8592b1165644499e38c5e87908224834d2f2821e4929720a099e36c878bd1ae24a28212aca634bc89f1da4c9612622b5811590cf18ea18792664dca491b1462ad010a6a164dc638e32c22e42dd1710f12b4fc5c92726231c8b9da6043c95912321e518568b70ad4dc3b5232f21e5570b72c46b53305ea162cc348ad33236c2c517061204595b504c9627188598e1625b88504f9022ac719b516e2149194a29643c349272ca4fc55af25845c84f9330d2c6a4a113216a698921e6043c8b118e2ac719591132dc2dd172c251c99aa616e2e4348c7312214b085baae17276a822ae2f4999372b228c3c8ab4042fc91891a862464989ba8e4cc42cdb16e49c48ced2da4ac80a3609231c5e88f0a591e21e55c40a6e29a5251b31a8589ba462366d86d91b17c34cb71652e421e4f9c616e58892956979c210211b2de3c86128e594b108da16769410762628b84c9564042246d9c631c16e80ac221623c1d8b31c616238c958ad1b61a51717a3b463865156584190504b71b62ac6398b0d28b8710f2134bc9311015947690b12417a36c81898a2e4dc558e32c42486910a2b4b0925664564a099916e5dcc48c72564c4b08ed604cb)
(k 9 35 0x28c23c23cd1534ca893045294790621848b81b6ac89319e3c91724e34c85aca604535993625d45589885ea1651cac90322e134bc8651da1650db24c818451a265a9a38cd89622164384f99e11ec480517a3c86d11b2542ca922dc568851320da05bd0b5e48f28e4ac34537085ab2d48879c611e639571dc598950ce2fc738930526bccca3616224826b023c97513b1b60b24788530238cbc8ab13e02c9ae4090f1763444fa6225e76895162a48b28611da2c517042af28988985895638c8d91726431c5591b2f2264428816245bc5f8ed29a33c2fd372a62ac4f9b1302624898871765689296e708b297719e4bc31c8f15627c3ca0e31a388164768165251e55915a41c3094209f25e54c81913342624508cf08a2ac5b8491dabcac255414915917a4dcbc84094a2c87923618e30a4a1323ec229531ce48c81913342b18b29ae3b4ca989125584aa9c29e8065315c43525e912123264cc8cb2662244dc91ab2292938624e146c988a1afa27c588b2af2555010592c228614348c611ce196898b71a22c448d8923e56445cb09571c24c49b8a1a4609948c4a8c71a22dc44a0e1568f892286664838628094d0d116245cb087123e97858b02a08095a36a4a62124838b12aa7088db121624c8a10795849e87107932c5b9712b22945e9412a6194638891a422e2ca4c90f1235e45f5811666241854d0c746c7d95914a1e48981e88da929e9c21c429a70ac2224b9))))))
(br 186
(br 90
(br 118
(k 7 31 0x14d17e20c5592f28631cab9c28584ca56104449810e256434c9112b2dc5181992f32c9384dce144c1ad1d12f50432cb1464608a19610b247c978cf2e44bd1b05941c7d8938891322a49791b40c9d8d48ad196724589812e2624ac91b554152d484114a0d4c08550ba2448d86110a32c38859382624449994f42e4a1)
(br 140
(k 9 26 0x2264ccb789118e54c3592729a13f24e204ac98526628291af222c5356538440d37099282958a694136c4fca92621825888193f32c2b501035d03202a08a918e32c608b7256a191b0cb256978a08b1246a58db196654b396e5fc989431314fc31c9112f1969388ea0223c584a995a1824f865a0613a0d64044b9032ac409310cb2c444d5313e29a568c733c52c638690c216e5293127e49c818912022c45994958c2b42151d4cc4945884da2638c998c72fc2fc5046113a0a526d6514b24c5884da062ca6d9c28b865865ac652cb88699b61224f8ad0ab35c5f86d8c12565b85b94b2064cc5289f1b61851d06323a638122b2a9a6049995905ba3a408a68b7184269492a44cc9589f09a184b894926e2744acbc8912665249b91d2653f0ab0779564097211727e0ac534ef1b627c2e52b0db25c5255318b4cc1169f9332969b84095340c9933c4fc9994b4c426c518a692f2ac6d84197e24a658494cb2a44a85191611e27cb71410b76b49d2c42dc524bf0a55945ca360a54944957115a46c40985326254b68928b7a5e4cc4b96b3262144e98152448c8da062664f8a0a3a29626e8191b5345c46b91d067534499176a44944fab229a4744e88daca2c5310bfaf29f88e8ad27e2748b3850b)
(br 128
(k 8 35 0x226ab92715a3042ad2f4bc679530a25c4af8850e251c918211412dc292478b0a5e16e559710cc2649f065a82738cc97e2746385b9a216eaa8a10e73040ae5e94a17e708ad45c45c6596214948c48ce141c4ccb892324e41c32c95a9254834549031a920ae8b82116e708a52ee2251b11706ba36a99370bd49c9990711b225a923e0cb16e2ac998ad45c14745d6549c10851246174a0847a0647c6b8d318233d311132a65248391f2aa345790a0a2e32c0a34cc5893725648c98a8219e2f5492de25e52491a7e5b46988b9c2cc84c52f47c584b70a4a822dd573023055913d0bd2d6a594127e564588a315a18e40c719374bc2a44d8acac29988399e25e5b844a4e18e54c31c590c72a5571712a62cc6b9270b8952aaa361ce2c5311595e446c9890712f584bc8ad3851d)
(br 152
(k 9 31 0x17e654558db29a33c69902214739550a48e732c5f8a68a319e1a49f8e132a4ac6da165882748122e6848d95a1524f8384a924c2fc22e589b110aa4a4617e1628d90b2dc10b32ca960422e42c1246b98128e4aca5996588cf27a34c1c42488515a5549ea062366389d6242dc22ea693332c18e2fc699524fce124a4f44eb3210b384c09890c71ce1ae31d0b2a49faf22c651c1242051b26e2dcb113e214b882134414d2764cd0b14d3ec9f89daca6599504248c679221024bc929712ae6c4da98d2aa48cd09891562dc4f82127a534cc86916414645c47831524d88b70da5c44f82fca6a2e39c959792464bc698c72a4688850b2ac8409032840fa22e48c4997d13e55c929c223caa8349ce22ea69790221c21284d5246885927a2dcc1024ca9384568a323665460a3e0249962165192503224c4f859524388851491c235caa92b29a6d4738a48e712a5884d304304910e122e564d13424f45257923e1625ba8206792a39c1495f1de6046089f0918c1254c089f052858910fe1f4388a309f064b10b13845b8251421642c51f09a6849e8ba1521372c49fa16244c489f1ce4f4508bf1a62b45b85898233d1d06d9a22c41962444fa2e3bc519032565847d8b315636c2c4d70d731c6991f047aca5e4818b10e14dc5c4aaa362f26d9a22f24281951b23e45ccc8e725632c45c850d21c53d05b9c234c73a461968e952284a5)
(k 9 37 0x448c76242255934254c718b92c25e5410c25942445bc45c20d0b17a08411ece8b328659cc10b948c2f44492247c45d1d11736c6ba9622e57cb091326e4bcab9232ce47cd08510ba4f45e92b1ae1728ea063322f4818d21676250710749c2f4b19ad0ba704a18cf2e240c268db0722e46b965112a48af8e74fc308206bea926248f962a088d8b16a440d791420558d27254920e36c5b8a30e44b86112727e4c8d13621b65c9133025e445d9915966d652460ccaf251c9b8412c24c9912fe344174b2a922ca83844d651a25ca82132da989071a922849b9071a22fa489412c42f5a10c4a9218e8399b3aa294688b9226284d0a7a16528e3ec4292320ea49a1199624529132f2c68292558b31b609e63a1657c7d96134248c9b9ae29241cc49132b42165888b8c25944b99926e684c498d5c416345d5947c594c69a132275412981352624588bd2e23bc8b93d4742162f47d98d2fa36c309470bd35c63a92214bc8b723a3445ca3670a4a12f2b229249c978db27a17d48cd7051a92a182f53d6043bca4af24fd0b36a147246a4b1a1a2594c682136a4fd7108347c2ad132062fa838b703f8a597d4948d8bd1465c4688a54f49f88f2ee664a484798b17e34c998a12ce16e8e8b929228c6b9795944952f117564819435842fc6990b2b4d08be8352b25e45b8d12c434c85384658e72a42a44485caf242c8d86116256555027a5e92b304c58b96241ae4496f15a4bc9b93f2662b25cb327042164c9172aa6c4489573826847dae2634bc9810c241c8d8b13522a54d)))))
(br 140
(br 83
(k 8 20 0x123584ad95f166614779171ce5e45b842c53d5323e9989f2c638454c81a6eac899903256cc8858afa962dc8f92319639c52d2b22e9888b8d726253ca98e326e26e95a5e2c238c9195326e27d2708915235a5899930a1b45c927161654488ad1ae4ac2c51d1614153f04f9122c44eada20642c9509f91742c4389f24a39c4cd5710358c40ca796b4dc38527044a162c43849d30e54c738e34bc192599651ce95a9216f564296918e306b4ac659953241cd0523a2dd01)
(br 41
(k 7 15 0x29254c50d3f52537192b59325844dc70a4a14b35a92892a7e2b2a79994145651f1612ca9389faf213e2c64c9231252169591f1792c65947d0b147450d491ae292aba8212b5ac54d3f0a953c6392740424c1c29189f264264b11c649503070a7e48d312923bc6b93f42cb190113f39ca08b0a3a09939d2b0418a342c6589311e48c929621ce7188197d1035849589fb26a98409571c252c899051414ac9891f2ad33)
(k 9 27 0x64c599594cc4e8a495a156b1848b4a16e588329522b280899a3a262b78a18a4a5eb588f9235344fca0a4a3269581dd2f2624cc2753f17f50ca08a08b354d5704799229a414b317e1925b9011414742049b1c29389190b282938aba664dc2ad0313742c58d2322427c23d794bc0e4e08448ba194d6a0a1c6224e701cac6928246cd99258cacac229ad4845d6359410b58cc2ab2584a09ad2741644e8b30426a458d65524564b181c9173258d09f16e54809636949324739612ca1945c89d09449cb282050b5e4910409ce44c2ad330e749c49d4d12a16539c5d12648c5349396e2de4154b0e74fc42d030b71c6534b39929584e96535c494558a0a2e32cb296131a27e818d710a2cc54a3a05f9c64a9171362bc40cab0e31172ac6d07327c4fc97a6e23c428368ca274b2859c9bb0a828739521853acb7149152b0a0212342c9295912e594be91d05d12a7384a8622745485496e0ee828892c499101099a024c4b2a4609f9c65845fa3a1644187f0961662ac489330e6156258589262ae52cb7b1a1d62fca0a921d656cd089317e2bcac96331a2dea593318c6388eac2648588a217e1625b8ba162324be93f2925844189114d0848e93215738c4aceb5942c49d1491c680a2e11718e1b8b792b096549890a20da4284f36e6944b845c811d62dc918a308932480a4e2de2b68ea7e266359ce22e3246b8d32922544e9650d72cce11430a9156338a311e49495a061ae4dcab89127e25cb08d317e31c738b71332ac4fc40d3326e0d62ac4c9570d45984b324156bf89720635c598bf9922c52b12313332458d4d2861a69b92b54c4ac2a55728c5fc5f8b72ae4fca996b10328d1d42c7d)))
(br 128
(k 8 24 0x16115724e0372f49fac24c42acb112b132b885eaaa1625f47d17a5bc3712e644a98998b738c4c93f2e252d4d05e8b74f4639432962243e9aa29a55d050bd0d526452ca940c1f55945c1c6558cb2565c4ac96b30e53c48c93a9654c758d326e40ca714914c152828b747c29d071712562f51311307319253864a2e65429d6b1363124485b92b264718a68b72d69f831d7b27e6248b89b40c3249794d16117a27c978912ae39ca6abe35454c99342284718893229996d13d1526983e8b185eb52248829423247383eabe04b26d170995f4264e30bd0e32645196eac8aaa4e8e85b98934441579)
(br 152
(k 9 27 0x35c9d8eb19634ca197924e57c718ab07799257c978779c253829858a069288ea822062068e9f612724a81ace2565b8558c911e554414e131c1253849f16e27464a7e156275490e11f4274938c92ca53ca09712ae4fcd511d39c55d3d13f16125ea7897a825c4af893a8e4eca6820549494a1849495a9258451d7912b3253313f2dc4145592625653cca9872be4dc9796f56427ac990332a61c929411033245198d16e624b7a3a0c9504928be95215299825a9228cafac61de2c281877a9a57c9592f1035647394316e5bd230478b12a448d491613242c4d50ef4f4494b70b339c2042698e0a731d1d12f49c29d3f52c0ab3252727e256698c70b14944bd2316e474fb42c4ac739a214b0ad13e474689522cc7398d0a95e48193709a2c42a4ab4143ea3e09f90227e2c96e4cc7386d1c207728606e9393a38424c251ce24e3844a89d1de0d250cd521655cb152410a348e123a58c999410e42aea489389f2c4fb15763426c1c2a195752493a061266893d0831c21064089b15a1f68e8408408528585b8d517e4f89e8ae32c4ccb29262ae2aa5b863634204499ce06e38d03038d3f24eb290b31a40ccc94949431c5790b16632c2dd8935224c24c7192739c2054d2b2494c689a04f9aa474371021b4ab0b710b3847d0859062dc7585f93e24c1f4291573ec3ecd5093254124a709f5541f52b0d51fc8e96228e689522662c43ea4e5bc549026b4568932fa0c42c8a12e20915bd571332143689515724eb089e8ab1ce6dc71b1a06e2aca916e4bc7094314d32c858250725c4829b10ab2b455d6336ec68952820939020feab8932163e87109225c3997112a5891e09f2a44794124e7045081492a127204b10b15c4d8b6a1564f44289331a7d8c998e0a49623ad7116113d655a907d564bea7e0cb2c50332517)
(br 100
(k 7 27 0xc70b71331f61f4b118e0d74ac6393b12a4dc1fce316b16e534abaa61da9f91215e0c7266cc95545d3d166448fb24e4fc818448e6134408971321129b8a312a2cc6589f9c65e844d9919945cac903585413820992547d8ad10a1f4819996a42547695259450a3a524bc971)
(br 112
(k 8 27 0x3693f26e31c5c8ef13f2764bcb28fb1431528b834d0b52455d2317f47c2dc77a0e15242d5917117f42ca314920e2ac8998e21648cac91f1ce1c69da662e22c29f9331528286394952d25041877a162664fa4a5c47396b0a944cc48bd2a647cacb1a40c2660ce919670ef44c4b96b14b5043bd0514945c739271493ec27c7da7e18e34c5794b27e41434d07226488a08b138d25206625470939332862e54927e1a6839371c622e7d91f20a44cad05e89926d4910e3bc9b99920a9288313e4ec4f4d31663ec9393f2a624c8f90313a224d711f2e2a682caaa13d2a4cc9371172966b44caae332898951a92f4a09890e318e44838d035342828191712a1642648929a2f533147276594206b094d4cc979572aaa9844a7e2c51d)
(k 9 38 0x2fa40853d2b26e59c9d82a6c99bf5653310b266b192f08716e939910c72465bc2ad17226524518a4a1627c525030994fcaf9570ab15f14631ced1594145ed2315945c2b2bd9321daabac60ef52c938ac9a24fd470a313e5ea4a08fa5641cabb0a645c51850ab1124fc768872be55c4f94717a9292217232a3b482871020a5bb32928ec956144d694916439cd12742e8cc905292428ab1723b4ab9270626c438a0a20c332828b72041697d09d344c885d6d4265471250a195f2060b4a993acc91f322d084c9aa2f44a8a49220ea82132c68ad1ae05bd0b55c7393f17aa489fa7638ca993717d6a4da9a131a48c5b8d522647ca5965332b884880a6be9228593720e4143e91f07a2543899903d40cb112b5b41aaacaaa1f642caf8d70af9122665c881276768b10ed59c216aca061128b83b4590d2664598fa5b41a4d306d49c3b59109b16e4fc598770d228ca98d32f44a8588d5264225714741621c8591a26d43884d2aa3b4b29495340af16e448ab042cbd29a554891de2cc4e93b2063452b15345c3b4688a358c6382242254b3541fce318e8e9571274bc45c9d9432a62c4a392f23eac89da2610549cb18ef0da51c2750722655cb9246525416242f445c9590305c98e23c5994328e24a858d71dea59570769472e2559951aea4828c42a3a73842c32a922647697a1896646392a16e2f4d1504354a49c13421a4aa86a97235d3327e6a53d0bd04f8caa929285592222e5e8494a487aac95526616e3b51d199594524d70ed355415841b4a901224093f20609f664a489395621c224ef30a2b252cb0a8e7687d1052c24c8e349468868a3e13eaa8b112aa08d51ae2b579)))))))
(k 0 0 0x0))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000001000404004040000000000000000000000001, 0x10d1049010010000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000004004040000000000000000000000001, 0x14d1049010000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x20000000000000000000000000000c004000000000000000000000000001, 0x10c1049040000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, true), (88, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2.result
