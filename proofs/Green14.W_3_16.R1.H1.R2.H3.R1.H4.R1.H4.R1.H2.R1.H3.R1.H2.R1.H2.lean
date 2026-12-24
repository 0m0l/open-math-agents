import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 1 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000000044000000000000000000000000001, 0x15df008000000000000000000000000000) :=
(br 125
(br 142
(br 100
(br 119
(k 9 28 0x4e44bd170af92f2ae4292314219c8b8a704d9760feb194910e29c8992339d1b05da36a184893351c21c244b317655c738a70ce4995123e2663148da0603f9268d88d9ce27c6888910330c3b8af1c44e424c75a521812c29c8ab1421dc4892544c50444a3618aa488183fa36204a70af0af2e45e9250ba3143b87f19a49c524a727a25455aa227246cc72642524f9472ae4ec8b893142604495311a24850f0638b0a524ca1a1261264d96210a8584a5452420ab2ecc6aae08b4f44845995310626c3592f17a19d2908b29c27a4d9768d88b99a12346c9c85b0924dc5c9621765084c4eb51c39c46c9b19a48d0d27623621a5d8c516258c55ccd1ce2e49da661372760e56f2f61a4a09571172764cd5b1322ac4e53d2462f4b18871d64acaf0530ee2642653d13627c508a715e2525485799a4cc68a1e129485510a2a525049ca3e17a4f45598e19a0a145c4d90d4842e466a7631c2ecab1322f50b2dc2bc5889ca521622369488b95e284eb0f20854f44f89b1774a4b309495e5b8559222364a5451132525d85795731c4bca70bb3344e45893747c1fd330979392761ec4391f18a8984e45ea26759412622c43f89126629c5ba8e2524bc5d8b314251c9991f276938256ab89b17227c5391f17a18c9293725210aa18ab9424ccbb0f62522e45b13330230cd08850fe338999660632eccd1622450b16114c668811422528584126e51d4f27a1724d8630f61dc2bc6b0fe17422e578ae16e58840b021025385b89249c4dc9f11246c2bc4289512247c5083129e4c4c743ce9)
(br 87
(k 9 27 0x2be3151721e0c545ceb0f626c44d231661862f4b70c11965388b8c32ec43d2f11f36c52d4909b2265345ea6215f30c6da4e24626487a6621e21e618218659868b86b15325ea888ba262cc53832c8b93e2cc938bb29e4ac3ac9314e628a8a621963ac8d0eb26c24c7583e9865b86585b9274f42ec9b0f614c978d113216e3f88f98627a5392b12430c65a760875448b94305749c5482494e6da5218a2645288d0fe6242482d2622425382b97628649850ca89492f64c52928c5b9ce40c21425273927312244891293a458844a3e24e8a881a563446288a9762dcb905d9152e61f8290f6838b38908cb45c315030da142304948fe19a8a8a51222062ec8a8a530c152609d60fe6d8930c31065883ea6a25e13e8a8a112236c588bb266748998949d63447b08ba2a4c8589462a64dc4993622e24c284458991261f4979d65b8b093b2ae3a49093d26e5bc299152a624c45c830a13340fca91462b6b989b0759265b86290322e658818d68395616e1862dd2f05d8e21843487d12216845891136314ab1664ec282174c532c5384e47124c1566289314e2247b01dcc32064cd2f28c4a4db0518b74a46d84da6650cac93112255d0f08793724e53c44ab61622725185d4a45cd333123355f1210a10b4e70b127616e55a0e1594e4bc941292024488710c25d45285d19a4c8938a7a7239c668db19641d174349914e45413e90a863344391329a2944a51f121144c08a11221846888aa824d422a8b9490c08a729626a7a5844552921e2c2899413a44dc106949866249d92311747ca788fa2627a9390d4e411528648c9597b26a53c8d23e449411a24f4a307b0fe47c53a0e22a9889090f26e344869070db45c898e70fa1812252926c22c5096e08984da86949124ecb68e724a29c5b85ba3e294454a31ac1343091f1a22945192921e1ac4291324a1b6538994ccc7)
(br 79
(br 99
(k 7 16 0x28452c89a3e2265d8810a34c45248fa4a0bb2848b9d230430474861a3e2ca5e94e505a12ca50c5d8db14644cba9811a24cc5b90742c2ec7190b48445c344e71314947191f21e23e39d0b10b14647cc10bb17a43ce90c31d22945d9331c6264a74a4e71d620e5d84aa961b45385e92210a618839b628c1b4b913226289887204438992522449884d9564d4468b717213653847ca74ec20ca33a42725b94334515)
(k 9 35 0x186658619762168988aa461828f9530c14cc44c4f0c12cc49cdb0539164bc3f8931a21b43c85e94a1612425bd1326614c47ce91265d81c4539272a4529b62c42a45d8e72dc44842c4916245c8987b29243c498db1524d8b30bb16e6185493214e2dc124c33052910f16e0ae8b889976454bf9431ce75848cbb1b621c93a0e12f47c9120616e3142b8e92261d6254739822643587d05498a6584594e14e438758a71264889390f30c24d031a21824486d9372c41d6a288726e282196909311362c5171ce29c42d2714d4cc3a515053246838a8a065d90229e97aa251c489752ce56ca29212764dc658c317345c8a860aa61769196f13244c45d290eb2c429d6316611514e839b619641d0b0914cc316758f622c3ace92ac484186449612924d4c294f12a344838b70ee2c45e88f9d629459a1e14a54894a7210e47cbb0c325243d1508110e7389b92226e4a5330bb2ac819460a336c20e1f4508e72064e41e9b66289b1a2114318690921e439ca522e29c0e228e14c6d41c40ca3121314948ab14e1628b897ac21d20ce318e722e4c48986b0b650840a9a5d84550f30c0f28389b2962cc6d93321e28d250519b63d8879161123144d93324e18c8b88b20e344508ab14e4c87396e2f4b90318ab182838a310b2e44890f10f30c599330934a430c9d96e0a23d85b9322768b8691071072ec2a4b70a4a8e50c688691868785da2e242629962c61365b89291628c3150322e264e743423e23e9788528c28d392a648c9d8ab1252062648f96729e48c9d9392cc3ad171861465d84a51723e3ac919650f624c9d95126652c4296e1322dc618eb12243d150b729c28651a162420850e29c9d61e45e8b117236c2e4a314e1391f5630c50a72ec870c0946a58509210b728c469a20ce4d8a193724420651868a72484bf8eb31ea086885c9b687828d391a2214a541ce3))
(br 135
(k 8 25 0x29224228c2589305705725254c3f91261849986489024a4cb14a22c2d8a117a9e8408ee1264d82089b2762a4589511022845e9030ee24824d4325e17a518a510e2422485e8ce17a4c8339860cebd85d38c22c46c449465c82f465a928394e3aca784a45eca987718a4849322a276a184c996759632662621369486305b1269d8a323e32cc329e2e4b70bb99634e7197b13653cb3149266514a698108214ca788911738c908b08a71369490743448527116356488610a61a48a8851466586093654c50849a0e2c42f65b8fe1463045e90b14e15c492262948d8b317274830cb734442c0fa9d8bd10a60965089534309151490c4a429d9470ce4946889da6215d4312117a8b8a1a3628628c4d9d22c2494870a741c5b98e1462e42f45ca420a3304309164a44a8639d24c46187f2a22c45492f16632cdb)
(br 143
(k 8 27 0x49ca2aae4c4669892fe1ec9794b12228c8117238ca685d8519c69c81fca30e32ec4995714e245070b7145204cb05c96e4a4a28c11221865395322e2b85184a43f9465391736c3a421cb7196458544a68b31864c49e9292ec8a88b24e738659394cc176719152464cc608a911630c5996f28a1669b9d61122e4948db1868988b88396e2cc5185502647f142176ab96e0fe748891493044d4a74546854510749c41c4954542c2cc518a529a494a58e34c442d290891768998e1120e328c4889914252c4687b30636c538bd24e315072a620e8b87728a2a4608b31964c503)
(br 63
(br 115
(k 8 22 0x4c90d22e3ac6889b0a7454a890718e126858db0a724e5b8a49472b6544938a3a7a5648b8db4a42e4408c512645c314db0c315c5b90d11742c6388692514346c938db18e94afe0bda0e50c8b8aba42176938d10d1224a28db5bc5bd510c532c63933206a688b93d12651c4c52918a5448388715148428cd1266978838b91824c43b8d114a9b9462f64985196e0964183ba6622a46c41a4e16e41ceb0a34343acb197310b41c86996176a18518299262643d936132176508a531c2e48da060b92145449094e2365184a4a33449e84c98e176528cb30d5f)
(k 9 34 0x931d605886e5445387616c7586b09610e97849956284098532ec21c7b21a50c4187594f38c10e71aa610ebf8db2165bc2845387716225e608830c142c40ceb11651c41cdb16646c24443996505270ab0f24c83e8b34a42ac5388b12655c388db122344908b12624a4748c145c48c49abe284a48531064349b8e30ae6ac129272a6838db2fe1ec758428a92ac999432164a4c78991822ccb79361222ec57ccb2521ec2ece91573345c8e330c314428631962845390d1321ec284ab0ab36c5284393610e2ace32165bca30eb13954c4092329e4ac4dc0ecbb10629e9082569790e718c594e34429d312828d875aa21d6bd88d8e358c28c718ee25e38d4512b4cc59420cbb49c1272849493d1655fceb4542ed0d16542c2848a8a710622c5da2e1265945197222e6685184c92620c598a730c0ee28c8123629a9b87d152166428ab1212842ca508d221c5caae156284214eb132434538978952a424c8b1866596e27222a48c51c8727a156b78c11b6434a129e28e989ab003942c788d94f58c2dc5da2e22a2dd2111515445d4524e22e30c468db116244284951152dc1825095626e2ecb30f22365289955c3a5250a10bb2ac458871a21ec4a8911323044d8b92242364343e97f1a2294ab13263c304630ab2dc6d9ab4cc07e4c8db18219c4d85b0f630ca709c8db22e63c909427189993d42c2945c8910f63045b855a162cc4c8859a25fd4106302e9565d8b912a1d253893a1621626c539251ec29c9917f3042ac4546353c29c790a13454913727245c5251b4a4c7))
(k 9 34 0x27246c2dc7193b2e62e4748851222244c94b45c38c26a28cb722e224ab8b91061364397652c9da0e19655833a4e54c39cb31b616e4d9761743686705a3443c9491722244184d9b61442f5292ae4ec13671a2e24255c8b9411424389112a2cc4c89395639cc709190d28a2ac9597651c2dd17122594a894b24e3b846c939172dc488851d228c448db1c622e6591617a18eb29272725cc6593b1b61dc498e74cc22c5da26071a722146094b19a2444c92726a4ec6d8c541d030cb09339ca48e920e85855c1c50341c4991724e2cc488ab1b6588558911960ab2ec2393b1b62cc4387b13252c4891b1961962926082aa0e8185da66538254bb3ac45c2ed073142645288d0a642821c4f14a5644eceb24610e3d8b921a5bc1541f1561aca194613928c71029c5595341c4899319a44c5c9870e340c8711a07cbd96f2ae51494933236498558db2a41c67594b0eb2f4b285da521d66589e8e955c45d310519c60ce5d86b0bd162758595294acab8d108732d1b0bb1d62e49393b10a38d330b9544236718991661ec5188d894a72484eb0b319c3ac770bd5eca8894a964cc9385e91b24e8b8269720fa868a79074ec6685d927087594c313b3444e486aae2362eccb0bcb706c4870d6518b303c94e3d89092a2649e8a50a72842041f92919c4e4a90992dc868498178b319d3102f20e48844d2910246c5398215b434a39512663ac544811dc24cd113925221c4885da422249a89098a49c4c503266043a065c93127a1dc5396f2264a5510933444f39d2f)))))))
(br 115
(br 104
(k 9 37 0x26419c3b95651422e4981c45c92658c2bceb30c2a86329e27c264c71161464d83f95614630c4193d28e22c4d8c728a484438ab0c2778868ba25e9383a8225131fc938713042ac4e499136468559521465aa520ab1fc77a0626a26c4689f27a2ac8696609f07d1263aca68874a44ba2631c9390d32c2bc559411d620697aae0a952cb729216f2862a493a521865b894849a5e5b4ab93719c3ac7707f0fc2dcef0618ab1fc7788927a49c408410f226c458cd1522dc489233022849914d31d1b12917227c2e5390c3182638b30b34cc4092716e8f95f2824eca594918951cbd89e8b2186318164af63cb686394234a35932194175290961e43bc61a3653c2ad510c324c4f935122254938a90548912acbf85495e63c4b8c71025449192729e27cc10e21822a4518ab2cc051a6e9c93d3124ec4b92725a2728d9512564c9212622ae4c4790329325489f06b4a455ca89025b83189f1d63344389116653c5588d98e6583fa3e8a85594122e5144090d2862dc40c992365285791b17d28e58c7f11520481943246234528b51722422bc932b283849c998fe2c64cd4d09f22c205430b752c49d0d19f4dc524a194733e204c714326667c4584b27649c438aba9e53455c6b5041464f824ca79372dcd98832262acc79595bc548b3116454438cb24e9484ed4b41c1725b89325226c4f8a91325244487f15677851d4d47d0b)
(br 96
(br 148
(k 8 26 0x97827c710af36cac9c104f2e4b19311868b8b3049a7a614618a18fa09e5ca2622635c6b13915625c3f95b26e30c0729c97119628c31455a7a625131170a313ed59732763acb2933099675431434b4a88a89172e292849a5e15f51c5f54329624d1b07d2364bca90a3adea4850d1715e3069089f1064cca8a4e4489795124a28e30c5a9272e65243887550c6d8a31662dc8d97a30a07145c93a7aa089e8ada3627c9d93323e2369794718a5445b86b29c4bc2c6af861a5e8d8db29653c8f8b32a24cc5786b4ac534b996f2825654761457840ae22869d82a54f4f45f5a9262494a495116e2425c48d94327231d5f1394dc9392b17647c598a614632c2a253c548b512e5c8551964f8a71851fc9584cd4357c8f8a5a4a4f50b0af28e544af86d91b5cc9594126252515)
(k 9 27 0x9794946cac89f15e53c4553713750c5a51f11b31c1dc8385b8ee46a5e0529e8979122d45981fd1b28c2acdb08190726697845d2f44c930a330c4dc46d2f63c2c655afe13d16e558d753c2ac898d722e32c5d8db12630d150898a30a6558db14f2dc4cc9320e57810724c899560e4918b716a2ccc50b745431499a7a2366b8bf92f2be1d4449492e253c8b9031462cc3f15730c2ccaf2642ac9990322a2bc30d1b29c45d1f0c527c0ee4f489a2a27ca497b0c63ac1fc9196316e2cc3d88327a36c3b89f3148b8b8a8649c44d1b31d3917129229c5d98f2f640c838d71224ac1fd8b23e0e424aa209344c3c9470af14c5d9073142ec6314631c41c7f0c747c565170db49c114a94e41c8a79024ac5b88992f46c0ea498a213e4c45784108e0e4548c5147264a72e48589b89ba0e0d65c8bb12d2165188b95e4cc63859a7a12681828caf26e41c4b89315247d1515f1528d82448306b5345c87d0ee4944f90323641c59956a0818eaca2a1569e91b0315132ac8b8a7236b488d8f22be564bd99924e234a1a6e22e16e53c9e89ea6e1e451a2a156838a0a3615653a72142a283f9591372bc4994d286a482bd1527c2bc4f96d24e2dc5392b2e40fe5c83f8ab204c797f2be29c2dc998c54ac63841cb90d24f883a2a28a9ea160ab41c5d913266266a694517f664c4840a7a4c421640a861128a855a92a88a88ab4bd21))
(k 9 35 0x9e9961c4988c713d0bd19654a3604f2843893153c1265493b2d251cce94b0ea0d4a89592ae5242a4850cb174bf8a4a0e53452946126ba81d51507f41c8683f9962a4a8a7211b2a4a79070ab87b146214539892843a8b50ba294a58c319a3153907f2f264498ab2434a896e25229e5b97f0ba1572dc2ea6211b2a59d04f28a8384285d56424d7510d53435c2e8a518e3346188d4e4285491e41742f4a31662dca58db5041e4948bd2d25242e9390a14344e4650bb292a09510a94c441cab2ea2a2a68c727c1d65099626c278d719a254618c5234454691212f44848106960428d0709f5342851b14a0a132c7b04214a4282d4a13bc288670ba102389512240694e4b720e578434a92361465d89e9125d4a688528e644838a72a2978504c525e2cc5a8a711b21c4d8af17a5649923e4941291c4819460c45099122e1ae8386d8d229e3c894a261262946b92924a97839052a7249c858af106252448c518e1f4928791521a4510a320e668348a156435c2c651862a661466b84d8ce18a2069988755ca59271412bd3918e0fe5290b2644bcbd0544c52829c89317a51496879266184528cd23e5b84355124a40883903142334a58c523e5645e90b52425c4349994d25e44ca32524ac5ba620ef5049892912f4ac8388946c12e286534a304089f2ec558492966745ba0e49c63a162bc9782ec9990252ce89a116a49c4b8bd15e124449590724bd5107115129a4bcac94645d2914e15f41c9785da1a2942052910722441ca717a45c348614a796e26c449072da57d0b2141268589716a216518af25eba8314669310c2284b70db1de4c4b692326a564a34e424c1fc40a523344b8a52ea31c5ea369097223e28c91)))
(br 109
(br 116
(k 9 36 0x4da526252727a1dcbb9530ca55cb395e2e4a3a2a29a24e9da3e28c598a905c98e628899262945250b04fa3e2bd4f0c50fe42c2d28aa3e26c508a512931c5496e16e1728a863a262cc578a51262a4870b713b13e42c63a3e11247d2914a23e43ae21622dc26d0b25c31431cb90ee4f427cb107724c44d4f0c751c2e4790cb294454a31662882cc4ecd327c2c485a3e27a638af1612e4a70a9093a3e8597a139252579334bc29c630c5137454548a112229c5c8a51262c4458af25e558618d309c8892bc3e8cb4a43b88712929cab89798a49c2c4b48a9142244ab8934f449c810811624b85947f51c29c5854f2de2dcbf88d10226e9796d1422523f9692ae908938938fe858578579724a493a2a0f618a5c8b712e30c5e8508b917a18ca725a63858c6298e126579568b829d1f1772dc4a89d94655c4896f24e29a3f85e92e58c4d8508d696e18e4b96527a24446893162a78628698fe47ca990e0c521627a6e1222765c8b121651c4b89b10e4f85c8bd13947ca508314627cab41c1824089d96e25c50858a520832dcbd042c9726c632660fa518314b74dc27c314a944c2844b8a911327c4889321c25c949131461a41f49f32c2f4a504098a2844a46b20e2c4d30b10fe1524896633e1122c5291265785b87f14b24e2a4948d313655c8b87916628ca498a18a5886995e2145e8a289097a1fc9384f8d24386994a5c8998b92924f48a89523e1724f85c946244318d32622845ecaf31d0f)
(br 72
(k 6 18 0xab8d24d9434c4a89071315244550f2c20da31c579726086090f1962bc8394623e2e52f0b129cbc98114a2a443889)
(br 96
(br 148
(k 9 28 0x1f4a796e13750c3ea5a5cc9d949196494998931724f88b0ce38c5a893112126518449522ceb98a48fe1541d49709696e3e84bafe2f41d52512525a5882dcbd1a442ca689f092454428b31521a49299624e2a43e8b718a9da1e29a4dc3393b22645c6587d24e8f822d174e443c26cc50879363584f98629e9c9252625243a8b092e2d443cbd05ea1e2e49c91225a53ca306b21e9d84f8fe32c24e44a3e0fa5fc3a956638448930ae1a4248ab2662e41eccc93e38c8fa5e43c939430751ec929732241fcb912e28c978c311538c49855a2e0b449c0a64f89350c878d20e21a4cb0852cc5843882d1861d4498fa17b24c71849072228242a19332624dc9b0aa28c3a8559c62cca892f2f426cb712747c2cc938a20fe4f43d8b70b625c1a43e892548878a193327258ca787127a938b714345c38d2f18622e49824a620763f9625784b89324e51c9893725624e31c29e4da2e2164f93b50c27da31175cc9289698615297897aa618e5451309395e2045047f25a2f4978934cc52ca893315e4bcc489ba8651828c4b93d5844d9b33124dcd2829a9a12e858b71252c424c4b94525a2bc5b8bd2a4585270549123152f43cd7)
(k 9 21 0x999510ee0fe5c8b09534545e85ca2e22a5789995614726d370b94345445b89ba2a7192713627ca596e2c62e4af2d20841362f4588af2a4d70d7434134469c62669b8a350427c519a92d255c818ab1ae8382790f18c4c48f88d342214938c509b1728a88aa2642c3c98e18e1ae3c89f524448639420fe4da2e2cc518a912627c3150d19a28e6b8b9a662a2578578c71622346b8a326e8a85c82e4b722a3c86316522a45cd70d74f41e49b09b38c1e4c370c2bc9794718a2cc2843196e27c8388d26e55849caf22e30c6b84f8f28188a8534d7314435510c653c8b84f9362a428e639562a23152f44d3907f16d43c26d3d16e2b2578a4a4e29221e989520e343d691153144c49f11542c13545087ab2a892f1124b87189321625c879121129e8b104485913d596b4525150692dc564af1ae27c62855cc715e4dc6b8b72e453c57a721c697857a66276454a489392b25a8593917221e638879ae22a24c9f0c74cc4cd2f1e41e45cb5a4bc6b8b727aab8b12d218c4689f04d1571e4930d690b266ac94215e9c830c8132c285491fc35c8793b2626249e85c9124cc4b4e32862c4ac93709745453c6585c9428b8bb98313e838a8a5e1c61122e51521a57b2e15e1568a88aa1e25c43d5931242c2ad1744d21))
(br 92
(k 9 29 0x1031ae42c14b4bcd710a5048a8a8a722424dd4315621cd683153947c5786299a262334a911f10e6989b10d18a6388197a24a858638c651887a2e07f1e46988b2662ac518af32e2764f831435d511d48b9411565950d0a30751fca70558fe5286192d42c42cbd08306926c458bd10a21c978c521687810e3c8a54e4ca8bd2ea514b3953256544a6a3e25a2c44d91714e2a450d0b18f1463f88ba4a1a6528578ab10634c529251465e8a7885ac24c49da1e24e5bc8793947c47c4f8e34bd29063a2e2724547f18cb707f16e26c55957484a3b5a49c9d9030ce35a53881b861262c434a3e0fe70cd718e15610e3c93e35a27cb98d68fe4084ed392a235ca39271029785cc9f65c5cc27d2d43c33e588a3946584510438ea3346b89f04fa4234a9229e27c34c9c8fea086399f1562c45385ba165e829a0feac98a2b2a89151622ad2112f0fe3189c8d247c5454705590247c54a8219c2905092f1121444f9151d5891391624bc4f8291025649d8e30e35046b8ab17a43ca541c4e513)
(k 9 30 0x5aa1618e7184098a2cc5780d44d1d4b889ea7221e898a50632269989c8a52dc314358750c224c718d32e20e4a893314e2d44b8b72f45249c8d217a23e45c25c6b93343c4f9130a20fe348931561025299616e4389b04b8a71262f461262578929a60a72dc850d74e432cb30879ae45c4b87b2721045191f25e29c4398a548999652da4d49ea9e2528b9472164e4a0832a2a47ccb2ea25243c8f94b4bc204852ae534a9925032c7f2a48f86318a5b95111f4c48385721a38c7142c838d722e4dc348711520fa7188d12a24c484b525e4549890310b1525185b9a643c294891660925e898a4a2422cc9293112a144468670ba2d5490a94e48f8cd1863c830d2926240c54492a1e1366991f04199a25a948c52722524d8a10770a3434d704da52618508fe1864bcba93324a59c8a9512ae31466a3e2724349495e21643cab92515e334a92dc2dc979c60f21fc4b8d31ae83841c4d8af2dc16a949ae15e6197519a2a4448932b22524cc8a9474e48194924a47c4bc6ba6214489aa6252558578972f4b1)))))
(br 97
(br 116
(k 9 28 0x147077057aae8a92d24221ca58d344c4e5573bccd292204248d31763045c9432768a94b25e51d3711f1a6a282bd6149c2948f8b38a53bc2ce89a8e1de93a5232e2c2a38ef29c5144852725c224244409230948fe4ec939493042bc6508947c29c994545e88997622a5c98e18e2be3b8c1a5e8d84c8629022e4588c72dc49c5b8af2e248c49877aa626e8f8c118e18ca687795615e47c318ef24a59c9111f4eca292917a29497a7a2e4609611561126388f92e50ca4a2a16e9d8af2821c45985ca4259c55cb094912e51cb29592829b94d11528e9488fa965142dc5791f49c5e8a525e9584ad1f10a3045e8b31625fcaf88909590219cac9492862c4b097623e2f657c4a57f29253a4e23e2785151f2e40cea294912a55ca08b13bc3bc2dc9f4842dc4991f52c0fcab0449de4ec90946858638a193929654ca38be94e16d1531e28a49d0b0ef2941568595313c215230ef44c1de6397a18e4b88992628e5b83faca4d8938b10af4f464cbe9292828d85798e276295390812dc4a440840a9626c930930a755d47051c89102264ad8974a4304eb27c1263f89f2e449c5e84995e778a38b713634c3b8951224c4958b914729d2d13927a1a6a593516e31c5c89747c2241240e84094e6744da520cc9684689b2f42bc770c763c32d3b26a14e5b861172255210ab09924e20490a7a24ccd05b9292c44d92114e16e4084918131c268631565843c865caf16e24c9489b16218cc109346c47c4c8a71625c8174a716e26c9f45429c25cb109525212a5895e2562c44d04b90232cb18b12ac12e4ed811deab842a4e24255cb904d3341345892215e47c10248a2a2f4969271721249089b0842442ac9495e8981c4af23e2e43f92d0924842087712a26c204cd2dc1fc605572428d84d88123e254b68992e253425cb71e4c50b093e1969385caae47c778ab42d17)
(br 104
(br 141
(k 4 6 0x1dd574bc454cb206524638e3)
(br 91
(k 8 27 0x62438d51052b225e4b9093584544b193b13e77896a62514868a58f217247d0f0991721887790f23e55c9887d14b3041d5750ba2946693d11a26855d0b2c250c3a87f27a38d5913709931ca290d0795847703f97243d210e326e49caf15721e22e8f8b213224e859962a2978909762ca25e9689695e3bc5289394527a4bd3b12f43c5144991a28a4bd1f1969483f85643f98e4c9212648b9430f620c0ee60a6e5ec5d8712b21644f95e1314dcb128a24c1f52909f4345987793623e5c82de8f89b29a4b4a3a6e31ca30992ae514a894727a2ec3c8c11c61c64a8a31729788683297646857a4e1c62c4a511532d39)
(k 9 36 0x8f93e24c4a46395e43c2789c9de21c4b8cd12209531c989412a21ac9593b21e4d4b092917247c49a2a0cd09ba2a544978650f64a4455350d607aac844a4643447c710aba2e2549e87f22a4989b9c69c87193931e48c9e91549c2795e20c4d81fcef2e4544911152cc3c88f8319234544992f09e52c47d0f08712619c3184325613c3b0af15c4d9470d6434a307f2522fa2261c4779292924ec4398f09647caf4e45652d29a48c27886a4e204a393e22a21a9791725c1de2252331ca38790ca59c9d96110627c4689b24e4bc359174e47184dca493b0ef09c9184f11a26c9392f4e4ab28a22a5988f94a1c6a889710224cac897a1a3b93213e43ca595719a57c3fa1626e2044389717224c979760e32bc8789b0f249ccc92d2921c625d5911751c8f838a4614649838caf43450c87a1625a126578a3a3e9481fd1f2e438c2bc9389b454a490b1594b4276be95943c4dd2323e0eea398e6081328f87919a5649e89511a294ef1822bc4092729a25e5d94522e4350307f23e534a888d2be4bcbe9172b229449c3288d10251c8a84687f2f651a52127454ab1152cc2ad0b28a434499961de28e2bc9b80c97250c8914a26c8590f12e1721c83bc652340ee778f215c5348121a1de49c9b94317251c8584ba3e25e8b89305c9de438e315143451c4b83692d292ac87509294879264b1)))
(br 96
(br 148
(k 8 21 0xb284b8878720a62249f49c25a1ca1621e4d84d84f92f0e4448d60f238c8d0cb44c4b4a308785ea864e4718724ac9e9492be6384b88905432c978638723f89696211a32c5184f8216acac29b94317638c97a5a1964b91f0b0a5a27c791621464bc5397a40827ccb35c2249e88d2ce27a4bd212561e4589151c647d3b09389c91a2cc988721f41247192b1661f52f10f2c4af046abe2a2978d9a8621e8589b1d647c8d8bf92f2365392609b27c4bc5192743c5cd5f25638c8f8bb12745c146448bb50c27c6392d2364ac9e89b22a1fcd711f1ae588a195f25e544868b1a4e4ec8f94ea385989f12e5fc8592726e4948da1e4849b01ad65584929432724b4a709910a208a309f14b4b51509b2ec4f4b10931fc45c4f54d47c2149e8814bc126979c612f0d64991f22a9584c8292bcb7)
(k 9 28 0x27c1e42e4812dc4d838ca69028783a8e31c421e46c811963f843c754f443c38c5d9030ee1fd591ae2d426c9f17428c5d91a21e4bd5108122a2e42d24dc792ec718cb1242ccbd0a70932dc558aca2a44c4ec631962f4818711644b49e8e329a2d4b69433321d45e93b206454469232c443c4bc5d13b1724b48124624c454b713b31c9584bc7911231ce30e32a2b482e455c8121a46c6594524c38c8b9123f88b9272562f496a161171fc7196916e4bc858b20f25645590d2c462443c54c892fa149b11696842c84f2462dc5aa7a9089197d10f50c18cc7236494ab97f10f51caf85445d2ca27ca392b27a48d2f0e313e1dc5395f21a49871ae2a48ac9ad0cb9230ab2ec890e22beb4a4224c2250d04d31c26e90a262dcaf0a4a4e1622ecd70af45c63a820e31e438cb91964bc44a3e15e2e91f22e5f42bd590f224c8902a0b49287196a2dc1043196215e2dc2109f0c4228298c70ce13c178411664348f94714626c1565d93e0b44991b16e4688f94344c0af24d8309e5b48d94716e55c712820ba2c4510c71134dc7589314e2ec1ec6387915e114288930ea2351707607527c658c623e24c5ba8a49c8189d85115e86886a5e18e2dd1b0e42c24f8892e424c174951031e45a849946286898539562c84344f8ba4545c9512be24c1fcb135d3907f1152924ec9195725a0c61e4a494d276505470a732c4b4b120624c1083c9ae9c8a895e2268f89ea1643c99))
(k 9 31 0x12108d8ee4941fc9b146092b9a721365590f10222a46c968bd2164489112f25c2ac28cb72bc21a9893d0722dd510491126c4bc92556449456d395044bce31490a44c843c29cbd2642488d9361365a849830932578929061265985782bc6d0b6126519324482265784b4e49792717a7784197612512c26c5992646c7f4a421e4a43f96e21e51c9392f1474a4448a3af28d8ab894a5ebf85250f0fea189489b1ae564a488192e2789491b2c621ca596d2e25a44491524e5649b93b2922f4818a6a42af85189da427788d94e2762dca187f0b64c83f93724e26477aea21e40d2513b0b746c4c88d89e4b481a7225e718f20ef24e2bc53a5249409e949272062245996f1c69c94915355d1f1270b711528c8a89b484429170b7564b2902a181fc28d0f2dd572062625e91f10f15b4852f17325e48c6394d23e2889789b2c440c8fa4a22a26da914a13e43c8f9c609b4c44bce346c0ea2f496ab220840d7317a46c928499c65848fa9210b28c8913225a16e13e51a1e3bc63871a622ec8a927047184908b98448ef28c5b88987f24e52490ac214698887a4a2ec71a5e21e49c968938fe24ea4a360992f44984fa5a4d87783294651cb98b0a5e2944bd3b0a32f4585970532c4a28a592f38c45c7791216e4d88ba622428d92550d2912913e43442893ae640c8f9255044dc246519de1268988929616e4f91723649c5050308916e8f890842932539310209322245a87923628848c5b90e2ac1893722e49ccb91b0892644996211252847cb738c3bcbb08b962294948bb0b14b44989f16a6b8718969412145391f31c24229c939de48c588b5176494af8638fe28e8d84507f294499369c846d311211731ae40926144a292d12f52448c3f1622949d89897a2641652dc931654bca293b4a49390323e50492a565c8cb))))
(br 94
(br 116
(k 9 31 0x2c6879610a60c516e29ca69434a4c5840ac20dcb792616e998318971a4519231452ae58425d2124e4dc5d9232662c650ca391726643c4993b29649c3596e0bb2dc490631764eca58a326653a1606527c9788510b25c216a792620c4dca72ae0fc5a51f41c12628d0706527c9488321e3265c4a48a126e4b4878a947c8b90e23e1f4a393354c28c32ca708741d1b11723e3142a9310ee21cb09332368985b8bd89f41cab11326e578b9047c7910f0dc9495927a41c8d90611f27a265533064a49b91b1422ac5328e0ab4a46305794e5193314318a898504c524e9188389f12e29c559831065bc9e92926654ca3899a265d98e1765980a2a9e11d0b2ec7d10a0fa8d92d13b2e425cb312d21c9384b9310e22a45c8851421a452a1e17b25c6b03ea366389887727a53885a461592ec4f8712d22148912713344c4c50f2bcef0af0ef44c5c90f11b21e4ec5592d2661ec6088b2461dc5396652cb104f90f1824c49e8a1089184218a188129c224ef1462525b86b31c578b2a0e4cc9185b8a724c528b113d23621c949252624849982f25629c9391313e2bcbb0af2cc3bc2c25d94124221c28e4ccbb15c6088553c50c9714e2e44a50f24e594a59171568593622e4bc4a53d2dc9888b95e27c9784fa3e28a5492b24c5193508b902284a092f2a6a38948b72ce2845493527655ca38a758412d2d255c9345cef0b718c248a3a6e26ea18879620b12bc5289b28a3bc3b8a328e1128fa260333bcbb024d212263296628255c6293d2762cca39370975145495614e1128f8c517663859a4e1213145889b2e631ca18a30a3296578830bb4f4538498532ce5ec318832922244fa1e15e8fa0e1661268b9432be26c188a331e49c83965196294a38c712f22e87a362b2918558af4cceb)
(br 144
(k 9 22 0x27c27c9189314a50c8d9422cc1c4d714e21e6385a4792dc4b8988421461a8af1594a44286987b14629e5893b2162ac2bc42ca31567185196615e4287194e2164ecc714a20e35c4b93e14657c5588398e2cd5909f21e4bd7b296698972665bc25c2f0ab35c2767193331c3155f12f29c2049393525a504c792b2ae41d0b09f1c628c5387e54425d1504ba5238caf1970c531c53a1e29e5296e1462624fa465c80f64fa0e3ac5086b09e21c3694f0872bc978b50d71c44b8bb2245a443959292184698ab1462d431d4d06a25ccb02bc8938ca48919072ec89871b120d2b490b05893628c5592f1c621e5390213e3c84489b1962ec4b92622a24c18f13c588932050b13e524919ae0f25a48a90f2161d69e89b2a25b85b8718d298e8b92b2263ac24cd714622e9b94914943c26c579491ae9e8348ab32c05d96e32c6b89e2ac638830f2a786b14e1762ac539124083190f2be524518ab14e8d8718a71d627c6b8af0d21ad2f4a4c1)
(k 9 29 0x136488588e22342eca91020e22a51f0fa13e518b30a316424aa48389460ef62458a8646d1514a4948f892a1e534919171175643bd1314f18428d4914f4bc28d032e416e38838a365482dce311b43c549330a735c38d491336b42049723e12246d1506b22a638aca261c61266b93660827c6b8eb0a94bc5793322a47cc1292494639769889e88789e9ae26c918bb29e2bc7788da5e22a8f88d8a71362344f9c60ea5287191528c46c4d8c21522ed1309197248857a4a9898118a428a292f09f584558c722665823e494081454a32dca49729898117651465aa22644388909306c52f24c24c53a361aea081509221e9296223642857915236b089789f2941629794315631c92ae20ca1c810e8d97624c538592dc264a391204127c1f43889f4bc519960a327c8986b89e96e25c53a36d08c682589321649c8a9322bd510a314e21e778b315638c5d91524eac8758a31251f46287b19604444858a1e052a691f06a16e2ec6b8e210e2948508712e2dc539325442c99118e4083e8cb0b18ab16229ca946c2dc8104214e2c525166146a69514c434c8590f13e23e9288794626c43caf10f56443d1511215e494a712f2ac454b306991b2dc49c97aa25044bc9f22a2bce309709335d13049a5e50446cb710f24eac8893bc4b40ef2056958428d3122a50c585131611e4c7093146146a3871a3649c46c812c4b90a708995927cc72162c47194f10f25c388878fa12729d2f09b2cc20c538a321624cbb10f12613324d2f22625ea382b93e29e6382b8811acd709713e8f84f84d87524c358a90e249caf07d11b28a4dca687115e97849caf4541f50b14f43c14e6ba7a1d6598498e326cb730529)))
(br 82
(k 8 32 0x43c1662863f96e12e698e90b118e4f96542c5792f10f4c481939016e58a2e6988747c28e56cab9410ee58a362965189c90b2641d216224269a7a28e42c42a0e47c9589b2dc598772062bc6394e24421e46d311d242ca90d71de3a454a660d31de748a71ae2cc5792f21a4e48d89114231ccd0ac877a822849891f2dc2c53913d46c818af1663acd10d122441c9304395904a8870ee4ec96a2e6889c962604a089724e3ac9994b2dc518b317643c578cd38c42c5788d116688592fe29cb08ab0fa4cc2829c9c65b8a32563ac4d8b31de62422e4b41c48588311a514d121a43c558632665b8859de16475825e8fa2e718859362cd4d09b1a6a189691f3224f457981262484850d146c1625b8af2ec2e4859ae22416e859d224c9da5221e2a4a189f2ea55c8d92328e5cc838772820fcaf94f25e2bc9c9310632ec21e858bb3a43a891126224cb)
(br 133
(k 9 32 0x4a41fc9492d13e22c5a87735c5988518e44c5c8950fa21c2c4cd1a632c508524c104087d304bb14952c2ed812661425387712931c9684fa761571fc9694f07f142838812144a41fca132c35a5596620e7183f9a62a687a4219648865c949ae1ec3287d1223345a8a71722cc878899965486387d10e63c4a463a8234c9904389f48448925152264598a72522529b8c719651ca308a90724e4a45a8b111330449c4f136182b7956334a58a911345c27d4f1162e44983049f10e5d84f9c6146a18b31a643cd10d147c1fc5390f166214ab9652261f4508c113645c658cd3a42e44c94d2761a4438c71624cc6689f2a250c6891f25a35cef17506390e52cd124e25cb90f21a49e9752e2314b489398251453a3e50c49c4f03e9a21725a46098e34c5d93e0b94b4a19515645349d93d43c59c2e4d116277831c1769ba5a949513025d4838ef26c49c94a4a2860d6a090f1de548a68126a5aca49cc125a3bc3b8852ea6b85ed5123e184428970f21fc938c52d22ec3488729635d570870a9254cb028c499de0fe699a252c196bca3e65ca289718e5a45d87921e66843c7d1365081de96a9a10f5e53b2564f45d83c94d35c43d6915617638ca18d345c5bc71933146a78878a7a76608779175d49387f03f94225abfa0e20e4ed8f0b88fe43c9d8b790f65c4b9ad10d2f2584be9412e26242e4373bc2e52714345c558b4b020fa688a696f29e43487ab2ab85592710e6048b8ef1361fd290cd32d21045ccb2768783e89090e25415277a8a41c9310f12453c24cef2e424c370cb172538879621de22ca296520e4dc5194b24e628588b919a3f8c093d24e52cb19712462c45195710e1a62e50f19645d1f0929623bd291332ac2ac9598928641c8a92124e32c5887d2c229c3c8a91424a4bb04a47d25c5487f11628c588ef1764f813c7d30455c9b3a4b7)
(br 113
(k 8 23 0x9e83c89312a4844b93d169136b993b3046984f88102c8fa4549d8493326348d93d1023a9a20c72429c87113646c408692d22ec5390e2341824992d3021dc4fa820c14849e8d314e1fc97a5201fcd34e4d118e1a4a089b3024c821c2849727620d4f1325bc4f8969765ec5a9620c70aa5353917625c3493d1624c494a3e14512e262b489b0da5ecb192759490893ade1a6968429272426084b9a212e58898a7607f564a088307e4ec4c98e25a4f91f2e49093d176604a126a4ac9d92d0154a13052f1215144bc612c21423885d11a20413cb50989a6304b10c14a43049928e504eb)
(br 105
(k 8 20 0x1470588cd3a4a59022ec93874a421d42049c9a21d64844187d0d2214af8cb14e8d93923e588853120b11024a9d232c4c95914212d205612821a247c6595941c8da2a1152365891f2c23449393959463418c98a2a15e688b994e19f1fca58a10da29c9298d3661e51f1471d229d0f0af35c1fd2f0af484b9069282a284dc3589cac62148d8fe272a589b9d62d44392131c8689682344e4a920caf24a152978592e60af132498c72ca1263f9451520ca8a86d2e44c49e90a1724f42152b082538b99650b12bd810831725151f0bb32c25c498990f247c539d215224c9692b0fe484978b13ad29)
(k 9 39 0x458ef2b632caf94f25e1fc6b85648a98e304b28a927a35c4f4b115b1212b23a59718226d430e932c2c4d120c43453c1565788518241aa6624314454a19a233460ac62b6b492f13e5d832c831811964ac314588bb50c20cc71812ac3a4b9132578588c56cc0bb5bd534b426dab1b363d2905886b982418b91d23ac668cb29c4ec77a8e0f632d730c10c7095aca5d8a7172508bd92f4b42c54131e14550d3b07f0bb3bc5c93b13e43c63ac616274817668a5a9482ecd11dc3bc50ae614e20c7487532c630972c24e4a78851362d43e86117614b2043f9454a4eb0fa5d4838af0d74bc9d8bb2ae4b44a89719a45454cc9a362a4c885914f0762ed393042a48d9de15216926ca987d25e1fc968ef2048a93912f21a6b9750bb0ec578b54c415e608d750c09b4a4c119a1825487d10eac8348812d25842a4949ae5145a8590cd4e46503e8ab9366085d9ae2bca28b519a4e52114d242558434c11ae508194c50eb076608cd1024c86699332c2c42a8610da254508791361fc5488794b09601c5487f3042acaf0ef156669d21ae51446cbd9392864ec5789ca9655c269471295146506e4ac8389b2ca1fc6097215e2aca28810bb1f4a184b07d4342eccd07d2ae8d93b08732c4a57308126c5c8b9a96689260d14a4748a91821153a4c70e93344a4cb2e64dc5c8314c752d1f))))))))))
(br 134
(br 115
(br 100
(k 9 35 0x8386292f0b749c8d88f11229e838668c61764e8a7226ad8d113123c9c8db112938d10f65a4b19372e241c30d0328252c595451272749f8cb09ca4e8d85d93124c224ac94e28a2c693abe1312ed2b226272504c551c49c5b8a32829d83f8a70cd4e49905da828b92113b12516e16e9b95e58ca48a92f65b4628bb13b40c4ed071254fc4e42bd3b4ac4ec4e47520e908c494727e58cb695d1865244955948c2dd27053ca31529d92344c1469891334a5b48b97d24622ebd9271524ac6892209b16ea093918a49cb391346c24e989968a8318a327651c9b92b189264a49070bb4548b8d12264fc65865a4e858a390b29e2848b89795e27cb8826ca10ee314a494315230c9924224a4593f20624a6391b14e136244389122ec1fc58c9191326222ab698642c4f94f2762861fc9889d12226caf28c46c8b851a72c092b13b24640c8da0e6c8578b905ba961443ca9e3444e8611525745641e4b117293868ae2272a08909470ce1e46c8a924e1753b10224289822468a726385b8fa0c2928938b13024ec898e20b93442e9a5332634d88491b2534308a90fe36c3c9a932a6849287d03e9a29794126457c5255924e264d499512552d150d909b455310988b149c8a93913a1f442cb92ec13b0fe61489946314a78bb24e9c87d58c5053f0a932d29)
(br 82
(k 6 19 0x4e44e461a624ad4d2be16e272a09a2272839622a45596913a4849d8cb0c729633452cd71422a49f91324e514b28939968584e41e4bb2dc408a11961ec558912825a44e889242b889894e2728b899)
(br 88
(br 91
(k 8 23 0x2827599a49c4b868b2a5c43ad230cd4ec2e44549c9a22345495e1a44e43f9b61274c4a894135c4c46889ca8ea68334d141c49c22d3949425c4e8a315e4ec7792330c28c9ca5e0e25348a92f07f4e5210971168582e5210991d4c50831362545090b2a25d8618b90fe35223c26cb9099344af07928c52c61b022a40d25794d0fe5dc209ae2869891515f1391fc5489722a4ec9692712723c564a1a9e27ceb14b14b4e5251312ed2912f20e26c7588f2be264629471a24851b)
(k 9 29 0x1b2344c31260e4818a3a721e45481d53926c4bc7702722c2bc619d61069184b96627c17257a0e2da5389c9b62724bcd72641d615e4d9151521e45992512eac855a0e1c4539491b635c5d1071472824bc898d714e45c8a897ae29c90b292494cd00fe68a8e4c94946c252564992d42042097629a35d2111b0ba4893103f8af94f4c4908992766b959131246112a390b2ca4bccd0b90b94bd2912324a4ec5490b2865642e8650ee44c5593e1211fc8588d13e174d11231724bc2493b252364af0af2441de5d8632162642e48591b33468936097a8e6694e2cc2e43f92309f4843c89125e4a4468b32166d868857a625a83453907f4bc3a9311722044c51b0d113c4e93b04750c4bc9894e2444b89791a0751fcac8631b23449492d26c4e4a89432424549184f0ee26cb194b1ae4ed730912463bc5594d2824ecaf30ca3046c66a8edd9232a249cd929a24aa88eb22a3bc918cd236b988aa82156548790272645046d9231ae26451ccd2b245cb90a32464bc8da4224244849cc322a0d23288aa623ac5385d0b935d291312464dc5c8eb15e4b41b26185ca8236c4f93645c1869c9254a44a52106508949d2f06c93930c4f88b0f250c30cdb1d62bc6b890a5e2a4484890d926430d2914d9712f1b259846c4c50309749c96898a2a0fe8b94119a6189f1311465588b0b61466d8b324611b30c6d9222824bd211123b83349194d28c908d90cd4bd4f0a38ea204389391322244896a0a62046d88919ac283354741c30c46cd913645c7589ca2a2b29084ca8241c50d511314a41e4b919d17241c811072529189f1292ccd10d142c8f0b91591521743b90315e46d3914d484c5))
(k 9 37 0x3347504fd0b2be5ca42594a48951121d651c859422745a86c9413144bd390579429d8790c318a488469891121d4d10a118a4e49d9471962dc928792161b268ae21b21b2ac8b945c234688a20cd2e46c8d211a2e8a705c48b8af25a5e4429a24955925615ea892313624e5989530c4f8689430f22548d98e272388610b325e26ca1061166498d712f314186a896a25e2d46290225a494a712d2a231565364a08b70544db22e6c4bc9ad322345392b616e9783924624ca49651022bc4b8911465c8cb03898a23c618af2e2524cd0d12749910716e46cba846cd14e49592724a36c898690f2254628892924c4908a145425a25e6c8d72645050b1020942689d0c22245a8a718a2ecd89a1302284349491724c4a90af0564a316e3e98615448ca589c9261fc4e8ac87f24e25c9da5e184216a190229cb90a36841d64e4d150453c4b49c9866a57114b27e988689660af13617c4f95d28e22c4b95f1662ac8589d22a49c989a2898a89314944545d1270ba0d12b24c93113a5186124a1acc71412a26d81d4a32ec4b49c9ae0fa2742a8c716e4548599612f4b4be9852f25540c95d0925249293f16e32c3e97132a4c4b513f1e41fc538b913a2ec6b84ca8254850d4b1b6c085b87918e49497889262348558689521a29791a08205aa5e688b71ae42c4e875a4a5041269c9462ec639720ea3442d12f16e2a849d5136c988693021e42e88d5340b715e31d4b1130e24294f2e453cdb0f21746588d25e5c4c50b70a789b2dc228d10eb4e4b912f49cb193f0b731c0d642c750d24e43f8a71261a226c418a725657c9f8af30d431392ec2144098a624248510ba32c46a421724e452c9ca4a4bc9f84ea4e1d64fc5a89f0f229c59925264126979251325781fcd129a2d43c9211724c43909928e4845598e242918978ba2a21c4409213024c43e91a04cab2688812a42724bc9291526251976099204c536529))))
(br 109
(br 100
(k 8 22 0x29229c8a9132565144954124248c41d6510738c66829d0742c584a093224e6089090f23c21ea489b2865a49b923242505331074e443c5188f29e4e4859431364dd290c122c1369892745c57c22a5bd73302286ab93b45c979792da2529388a93a1293056512929c49cb986b32c5189b9272460675cd2f0d69995e13e1fc508859821ec42ca32ae2164786849c94234871a9e43c4e51713b14345c45d272ca584a794d21e5784dc9b2ca5243190f0fe49c859474a4c7)
(br 72
(k 6 16 0x919624bc7196128631c5391722a15735c15e60a2a4bcb090710b1a6314638814b49591750411ea0ad212f2c5591072621d4b8aa229450889)
(br 96
(k 8 25 0x5348a8718cca5e45c8a9321c6b482e9122769087189913657c629515245053105c893166a086942c09a2ae5b93711e45c8a9035049887911240a926243189ca5e50c718b6aa230c4d86b92312e6693712366427231a420990c5136169ae38d7914909a1dc4586914427698a1e292858ab02d49c1fd070af2628b8668d722412a979073321c48b96d1235e444aca25e3344c95120e654b289724642ccb955104b105ba4e58ca389737a5243c9952261c69d88f13e4b46b8b0835c8916c4987f07d25c5a8ab22e15642896a4e40830ca08fe1241e94b2a613c3d83907d26c4b8b70ca2d4a686d2765784d8af2c46a4359964e42e9122c427c99a76654479153324844ec8aa82286b89692ba0e3664b49155942e48585895e968af857afa558b292e16298847917494624ca9312765fcd494f2e6a48a493143c1ae9c9260af53c24cd72264b41953b28215e71855a5612698a5e3525cccb1a529)
(k 9 29 0x484315411322bc879171414c4a48978978af2dc8589315629453857a2e16e4bcc50c50c32dc9f0c512526ea893215e9386290b24e5242bd4f29a24c4492535d29049d29082504a29472ea55c5796e35c4c52f142b286294d21e524b2a0e5c83154113a38c859173121e44485d2921d4b896533445c28e5b89da5e5942254d0fe26c93845a5a14e499174a44a54915112f16e619332062848f17b5d4ab89d99a24a91853c792465042465b99913e29c95972276a68c32520b72e4a8892a52664499ae52445d391290cd2dd2f0cd38d3121627617234caf29e24ca392f20616e5188192e146a489f50c0b74e49794d14e9487f20634c6687b22625cc513b41c1a697a9e5dcba877142554ac94d2625e4b71373344bd57136272629230ab9ae8a897a1e25250d5114338c2dd250d742c42c6b90f12e24a6692f41c0d29d8890f642c2947f1ae2bc948ab29293a420af16e20c598c512616c2089d14e156274b905b95e51a525b41725b9161ae4eccd0b725c49d070ee28481932588538999150ca5cc8785125a55c3c8772dc6296124a51c27499129224718aba161744ed0731c30c48c5397122e5048a86112638c4e88114a4cc3ca622ac2c86920e2cc448a498a214b28c7132468cb))))
(br 133
(k 9 23 0xa53441c63bc99364a0857cc73342948b8cd14249c6c94924a5c8a70d935c35c658a72a2196908899822267784093649451a5249c969a23bc2e54f15127453c2e4d11de9d8b50ef264286969360c518ea089955ca28950992421ae4ed291c631c5d8d13044ec4a4d7234094916a59ae2ec698529a2254a90cb8d71a6a092117631c938a53342944c8ee1a21a225ca29214bccb1425b89486689da5e1766b8a689348424ca73044dca316124e484958e30fe5b8a194a1dc2945b9170a34bcac97529a18e9f85b9261dc4b521121544c09a215627c564689711a62eca58b92922cd2f09930435d2112a1825648d11528cd908d1132869493b0ee65cef03f9a245c6c8d711314e9f996618838a69075245495913250c518619de11e53824244c9392e22cc114e9d860a5a1228b85c8d314a24e618bb1ae454aa95d2a22a48b8992dc16e9d8c322e14aab9a20d241c3c8d72a2224565271276244c8a915914e51d491494cd2508f24e3449d9172e244c388ef19a264a1051d4d25c534bb302344ac8b92861864ad2f0a68318e25d9a70d724c2ed950ba1ec348912be2649da0e176459171c6172698778e31a630ca33644bc23cd712f2dc4ed4327e58c38d2709345c1b26b9821ae6049b0d91ae8986ba5a1332dca54a4b1016c4d9551621e43e8b30d22e54949c779291b224e41d170932dc5645c92928222a4985ca0e27ca48c314a292b284794e5d8a09552f22944794917219ab28d92be44c948992769989d85ca0e518a28a1a4214624ea49150c3485590994fc27e908c21b2b2892ae21c44844852730441c898a52b22e4aa9811b21c4691a224a2ae3ba82226778519254a42524853b1425b98e1071229391332cc9)
(br 139
(br 100
(k 8 26 0x2e6a09572da4ec5088929e60543495572ce684509993021e4b6a4644c4ed452565d4658d115916e97850a4e2ae49d4d15941c4bc28a49d2f0f244cc08d120e2dd595844545794b5c44950f0cd1968d85d849ca10ee7198113f4ec618254c12c2564c08b136411e6195e1862bcc512718e5b85b9de28e6582dcc30aba4a5d8950bb304334e31961e49f91b45418e18622caf364498c544d391731221764bc8f1de12f364c30bb2dc4e5811154ec4542ecc10ef36491856c9fa5e2944e8389621ac779862dc8795e08f2ec7790f1b25cc790ef0b730c978ab2542542dccd31c2b26c8a3849ac25da261b230c878c48c329c77a3614a30c3651312a344cb4c4186658ab2c653c5c8ef14e1fc938778bd92b5cc988b9b1a4fc8a98112f43c0feb990f1069283e88332caf10f38c1acc70f21611041c49909938c9587936529)
(k 9 25 0x43cb125a608a50e34bc6285895e0579624c89c8af304315430b14952903b962c08989690b113653491a52b28b2899584093264564af24609447a521042e8cd0c138ca38b2a766344e89c9622722c51534443c4c56546c15e334ac9a229c6299609d162198b51712643386b8c721e27c65a8e252258a39a1132b28a5a4e2e2be8488d61324081fd295a44a4899270bab0858a46226204c50cb14312d4bc33937082224a68979561025a939139344992262e43443e89110624c448b5262314af24631c5d8af89ca860eeb191331e32c9391eac84c8d4857a72564b1191204b48c52542c4d336427230c658d330235c759271764c515036a6220c83961352234a59022840b94e58f14f30451d3b30249c286ac85b11514f4b539282988aa9592a44dcccab618235c35cbb1725c5651151a24c8548d70c15c468927132555a52c42ec6894a09c962a3a9a0ac89f26c344a509717647962454a28c70fa30c3f9c624e38c594a51329784e44c5592aa56c838e32c4a592f2d22ecb094e0ae9ae284b89992c4a693a2e2534619611c64bcc08812b6594d498a0b290214e608a79ae30d4b15e18638c6ba5e25eb8838d2f5043acac99625e24c2e54f3442ca53c6b9694bc49caf1d6494504cb22a605310d312e0eb534aa92729e4dcaf0934bc2829c8eb4b52d1722745489717651c6895b25ec48c2ae2126c6896aba15e4b565062a5a2729392b12ebf8ca98230230d430eb1396051514d43c534b795d4c44c5252c529054895962608a50c54e4ac875254b7))
(br 100
(k 9 26 0x14d14931c66858a2a27e92866ae2146618669252cc0c118aa495e4952f1076042ed451072b22ace312f28a294b899629251cb884f8b34ccc09de2dc68883897a665145b8638a7a5e8d9430b715e8aa821468986c89395e0c15d4c71a218e46ca318624e898a3ab224c2dc56caf4bc2bd0313332c958639c6988478c30af3049d93f10714a23c6893f32c53d8123614d49c8398e0b349c9d93138c5ec8d9812ae17c5c8690fa3044d96e113304ef04495e57c7793b33449c2bc63d272e6b79850fa2e438d4927650466a660ea3125ba2a9084950f13b31c24cbb0c315423c6295928c24c6c8990fa5381f4979b22c4265590aa9398109318e52830d6118a14c9c97b2864dc479960b113b1f428d593025a4ae89d30c4593918e4549993713b49ca78a92dc0e25b8c727e49ca487f21e116a688f24a2ac5d97212730c4d8751553730c35897a6252c5c85db024ec8796e2941ac93061a4e558978b719c1066189344c54c878f626e9f893887a264c86189d96e928618931325986194e09d2dc8983da4e14c6294109d4dc9f91508f13c4ed8514e65ab229cc39a909e694bd98b0e26545c9133024c4b19330c343c918b313653c8a9462be454c088aa8648c8987f09e18411230c3091514e1d44e8a52aa5652149c558c08b90d69c93f31c1622e49890f24a1f4359612dc2dcc130e5dc4493f092a6230c9d85ba9e9b86098e2625589904f8f624c55a2629c2aca68a6a4653cc695949cef2bd29)
(k 8 23 0x9b22a2acc12be3652149c48521146204c128a5645b8990ee4ad3714d226244558752b2294cf92a1826684caea0b709e939632c44858f0a326e44d2520634e252638b119a294535410ce5653f15916e3446c8d2a7e28cae86ca5a2e43653728a314a39034bc49c669031461dcba92518a24ca392f0fe65c6099618e4fc62927172204528b125e5bd1b0978a33648991524228e2e46c8b725a256d397127657cb11122944852935c146286454c116224c3bae6494495970b15d49888a9364bcef))))))
(br 138
(br 115
(br 131
(k 8 26 0x6289a9212fa2b2858ab1822645499a5944dc9a8c94e419a90a2e1f44dc9106699242c559362f4a081ecaf27228c282579569d8d9099889152494969171b25888717a4fc9593b26a162559ae13519a5596311e16ea08c119620464891344272504d72ee57d1b1412da6045893a1c417c812a21546685baa6648ad122264324a912128426aa4aca0fe9c86c8ca47c16ea08a12ee524b68ad14e8d85b93315a28c5391e1922a456937344204bd08b91eac82bd352822ec469591363145e8b72aceb)
(br 141
(k 9 24 0x2ec334c95c4b2a72192a98144c94c4438ab1351a23a96f0c723c0e29a92210e5e864a7e2920fe44c9e8872969a96f1314fc4288f132644689b215230c9aafa20411e6495f1322f4be99132a27e23d712ca24e6ca2e51c689554e4b28dea6a15ad389c93564428ca389ca2ebf8b286224e45c548971562ec890a391ea981f8e228e4c814698a6a8f93f14727a2ec2e8ad135344d389117a20428cc93226c8b19312dc34451c7f2e64ac929913525549fafa58829258a62264be84da727784c4c913951c489132fa25c6896d2f2608668b10b10913342ecc90b152c4d44d9ae152324b74c42ec870d90c3325270519a2658688c92643049886b9522b4438bb17a24e6c8524c31222741fcc91a221c668c7a06588648d960435ca3196c183245d071304939910cd52449cd11323653d3344b89d15249c358b731211c628bd146106648870ee32c51d3d23e17a639d61629c84c4baaca11ca990329633411cef03125c364a30b73226885188b8a32064d4c326627a5d86c95a1de4385492e0fe608ba18f30cb4a721523644393513a2ac1fc9529625c668a328e26aa48472726b81fcd12e651c818bb0991829e85b9922f82693532d6350451c478a318e4aca584c47f0993ac998670fa31c51abe1462c4ef0afa8252ca387d18e938a5a7e2eeb3818a3fa8e4d49394b1533bcb29551534c4c08c9068a8eafa26948478588bb0fe5e45095b49c5b875b0227e2f89393f5249a8ef12719a4a4c10c11de4f46698116e284759ae2de3bd390d15b523)
(br 146
(k 9 29 0x4cc8991717122e6190b2465f45b828cb74a45984f9212ec28d3b1574fc5052130cbe93b0c216c3889f16636c898871ae1e5272061ae2dc4cd2912928caf15931452c992c40b61064c84924e1e423ca31561ae569372062ecb10f62dc3e97a2146589d93931654485999262162a09230b144c5045049d9175649190b17a4c8b784e5472ac9d889a462cc2d8b730c2ac4c93113e4093715915ebc84e4b11022f4d70c50559532aa2cc408fa6a5132a22de6183e9ae0d25686ba621ae5d86592e4acc393f0d4986bda526084a43353b2c430d131d649c628cb0fa2249d02ac51a5225244c5e94936cc5977262484485270af504858c5304568eb13a6046698e0c11662f44dc5d15a334659514c44c9232fa2822c8a098e4ac4e88914248844c174b130c6b89f0b1304629390854dcc89312421c430c791131f44484d8711122264c87d20412ea097624e31c6284d8772b251d410c54ec505230e22828597a21649cad95f28e5e4ae939312524988991d40ca898a093635c759314a418e3e94211348cad05e9291366389115e6045d8c327a5249093728218230d7707f4c44a48323e3ac9d9466c86295109f48c55c9186714651c9b22647c9f8caa4e42c3b8a395705789d0f6214658991412dc599869393923e262a593f15f4cc51d132160af24e6190b18a262598bd1022dc9f8ceb78579031469d875a5627612726c49d3d504ae93909b2765748b9532a29892b4dc3ac45c59d13564a49310eb14cd4898a6e42c3ad2b0af4cc9f93b13a948578479862444cca116644c3589d1273344c4bb09b2265182bc9b13e23c3b87f19a274b709b19a858a09711411053d31cc9)
(br 156
(br 148
(k 8 29 0x3c9853043bcd11f4235212f64d42c83e98a29ea08468aa1a415e28d5926e6c4b496510e5ec478a717635c4d8acaaa6749a871224a884c8db2c4485370a54f0a2aa9b1155504c48610b212b304711216743c88910e35cb28eb1361122aa389621553bcd126a545a903498265858959644182345bd17635c348b1322548548893626486095a1850712dcc90ca164d48d93221a4a08518f21f43249918a214364ad196c0811a6095e32c3c8ad276264448779861845d8871363ad79)
(k 9 29 0x6d29e3646085d10a2245734259428d310cd2463499f0fa6a405a6496d0fa214448a71a24c4be9170ca59456b0258c6b857a260ce5044f89b16e5443893114648450851c630aba464c95f1374c42bd3329e152565411335f45bc9ba2e648ad0cd26e54c9188727a484448551464c4a39a22a68191e29e264988b6b125f48b8bb1a22dc5f4a1091992b288913d54cd485b84c91e45c5046d14e1e42d8eb176668650fa3a8a3861ade2de8998125a4844cd6d1ae3aca793123e344a31b22a43a8c0a264cc13630d71264478d12264cc4f946a38618d20fe9f898b961aed38bb16f14e554a59312b65fc5d94f2ae758b8aa62e22a46895e6a42bc48c7f0ee08f51c328af28c5d99a9b83252315ec485c591185265411330eb1632665191f28224d472962ec57921206624ac97d2a64fc95abe0479462646c9892fa565232424384786c9860fc628c92b22ec16c3c89f2fe3149f8bb305172c411ea08d90d22822ca5048f32429d170fa28e9893f0b691e818759530fa45d8908bade28d591411944c4bb1249d80fe6149927aac9371764c41fc5683f98213e234578ef27621ca30608fe6d9621335652b242558cc890a9e56ca492b16e9a8918668c315b2bc5b8619822dabe99228e44c9892b54c30230ab69924c53b1130894ecafa420fe688b89de1825b51709b1591fc9d8ef3222ed4111331416e648690f621c6d941186364758c54d4304cb0892b4c7))
(k 9 34 0x137324958a0aa60ea989650a251c9d8ad0ca2a61924c4c4a8225c49d0b15a2649d9622f429c5ea7a654c49712be246ac8c195f5cc4f5170b629c45c9714f42ca396523c2084dd212245692b27e0a926ea087b2b2264338ca282818504752b229c4b93f2064ac9d9174c41625988114e25c9d9472466c89b91728e42c9593f1022465b85793721651c5384092e45c9f8fe26281840a7644c23cb354c0ca3f8668ad1b229c3e9271ae2a4a79025d9822be2f45794f4d413212e669332624845092b0af2f42f48912217a8989891a5940ca3f8af12253c3a8b30a72042f48909740c5d9626086095a4d4ab0b705b95ea98a98a09864ec43a6e4fc2dc970c94842dcb315a4d41025b92b22e51cc48592424c4569352ac448d90b3524818eb344284598972163143e8bd1d61662f448caf1492824888f08936c2053107f0913249515925c324a114118a2f4b7304505651212824d86485b932688a095a4d4c709993115640c9097b126a09230c96241d48f0ef2466c846a92262898998ab51c3050b03bcab5048989b11232481923216ac836498a9e4f4618871363acbd0ab4d4162a095a5182c43e8cd484bc8992740a9304c089eab23ac9b869082194569211ae4ed4108f53c469310a310e1a29b96528e4ecb38bb0c345c36c7f27e648b482f9922f4569374d4cb)))))
(br 133
(br 116
(k 8 28 0x3042e4a311e0ee9f98648d572a62749484baca2b24293714219aa78619b213a6589486192e26a5193719a53c658b72ac364628ce2b29985196115a25c4f8d90972e4a788514229c4d8cb19a21cb297619a284a495f11e4fc588a734c4fca48a313e2e4db1173241a69a93315626455ccd18214e6488f13e1a66d8958b12664d89111a365071592ca36c648cb43c19247832a6a0a752443a5216e4e8a49721924d48114928427c539571a630c5b9172c445cd949c12e5895744c1869390f0c30b72e4898cd34c28cc915641d3b)
(br 131
(k 8 26 0xd356431ca1564850e2264559722443384294613f49ce315924c36d6516e24e5e8cb324565692c20c749ca98559c6172b18a316e24c1c69387712631449cc936c2ca93a9e0c71c628c9b1b65e851b0217a698cb5040a32e5411f42e45e853cb92ca1ac4c8c70baa08c91966c856521342494a38b727a4dc968911b632ca88a3858ab249c558911322dc65a82594870508d3157564b292d099524b918e32c489771529a8658c706093e51a760b9504504bb1422a46585898211e50c9692b1265dc9d9352f49986713a2ac2acc7095a426984992b2f236c9a91a1b2b28a096e242a89ae26a12624e5b89128e57c4790e27c21d95312282be9770b158c2e4c918e32c16e63a766889a8d715a2a42b4a111a3045b8cb1b65844c92d276594cd)
(br 146
(k 8 28 0x8b93d04f9921571acc15043253b0c759c13e93abe27649ca714209727657d412c44ed710c133464ab29e95b2ba938a112150c4f8a0b0258432c6498254c9192b33a4ccb88fe332324698cd25a32d470324c72de9385646da4e2ec5c9822b2b1971162a485bca38671a6234bc8911a413e909492e43c9ae24e524b88c154432428e648a9abea48872e2334968d70b12f50f1270c73253722627a5044c86ba922f4c49de0ef12e4ec6589f17221c488d3504899520b15642e445c87296176c09532b22cc23cd31c632c918d095931c51a822b2a48589612a635d0f0c724e2428799218e27c71a762b28993717d2b2779b210f1aea494126e45c5d86d94160435cd3159296638a4b3a2dc21e5cb1e16252d3b09b9723bca319644d29)
(br 161
(k 8 22 0x14f2dc5e92d11e779651c6324a48d90ef4a43bc4ad5f1c61929f8b0a2e4a44a4ad24616e968b1a8e242669862822f4a790f1b2488ac8948b296e4f4c33024b4568bd31c21e5f5212de5446c89aa8e4b4a092929e9d95f28e55c4a97712e274ce8a71226045698e2c4648a31264b4db087986658504a498e57c3f8ef2964fc998bb21e9b89489097a4b49d90f16131ca487915748ca38208b14d4604cb1214f4b289508133417c4f9b65b4d70638b08c32be77963246949572a22aa4f45092d276344a99691324fc519621ae6d85199253ca382c4ef56513)
(k 9 32 0x478c72ba4cc9b94f2765f4b28a11725d45d9b232c7787785989518a23c4e8bb31c588b910e335411134d4304d70619b23449f14e0498811e489986296208559de1490cb4fc779332a6504c126e1f49f31e296be8a59ae3146889d15253c9a9670ba60443a521652e496ac22cc65937304349772da604b888712245c304d7226334ba88d13a2c49a8a736c0d729e38d410f216cca8cb30463894ac63bc9e893aea5a4bb8a10b1364439133024ec878b92f40a749c9b94f5242cd4121e45caa91319a2e468992091982618db2da0a598648cc11424d5590ef53c44d371415d45893b14e182648cd28c19628d4127a3343649913d36c5895a0d10c91272e4852b2ab93513e0b0ab64ccc125234cc092726e4d458a5a5dc19aaba9e24c49cbd07d2d227cc09772c6564cb0c11762c4d70a3296878a12765b877824e325411de43d5714f2c458d7117a52c49cbb1274a46996e2522dc6697525c30c9f0c129cb689eab24ec89843d2935d511611921dc5886194e2c28b8870c13349d8639ae28231c4987b19a4ed5f0c111ea78ab86098e1f44991710e35c6d8be0c924e58c688931b6274508b155c32c9711753c5387d10e44c6b8fe1929a86595a2e4698a305ca2e192939332b232c5e89e9ae1de3c92b14f1722f5352765b86c93e27e2f45b53d0c34ec54d351962b4698c743c524419531b644c9986097a28c5b9351a2274569814a521)))))
(br 109
(br 148
(br 116
(k 8 24 0x30444a4e51cb892b15a584b99812ca24e5b92d09098e9d842ab20891a4c50b754427431cc5204276c08ab0992dc9094e15e49c49d3b2ca32cc905c8b71964e85126a28c2e8a719298849caf25a588930811261824c4569611325792d1312f6b19270af32c90a2ec48b11061e45193b12e1442e8639322623f8b30b1304304890c12142e43490211226c9312718e4acc90c90b13055903c8810fa4acb913a92858a5a08949ccb09f31418a5c9655850f)
(k 9 32 0x14130c31d272464ccc09312a6127262578d30c131c4e8ad31660453a6e182898578691266b8b19460af98258c8992b2a6b0b262f612149d4b2e64ac478a330254c919136244dc899624ec17a6085c98e29cc08b116e4b49da8e2262c26b98127645ccb049cc75849889310e35c3f93306932c538d31392bc9d8b2a562c53f0c31a657c1ec4489310a09b2dcb12bc3f8579461464e4c50fa1ae6586ba2631c256638578c70af4ccbda4e28c71d472c615e8b8564af16c35cca88512e28d7316f28e4986b99614645c579632e64acc304daca58c9896e15a2de57a460fa9689989344c31c5b89395e25d3b30419b2469395926a4ac9095e5252d15e5fca898d2565ecb792110216cc12a623c49d3130212331cc093112766d3f13f58c5655f12d51c594ce9592628b8ac898a2eb985b84493e29c5688135c4fc930a095e2a4b497329257cc09330ad4c4a39130f234c499592f42bc969460ad31c6084094618c418d327224d3b04994616e6992729258972a184e85649da7e4dc5895115223c9889d2bca388714e262519921472869d8518c72be2143da6e2744b86b9622a43e85ea621a44d89893327e29c588971231ec4288918657829c9f95e8b835c5888910a31d3722e478988fe15f4ecb3851ac6a489884f9824ccc3967162b983f8d732c648a394b2661fcb18d32a232c548b10c326257ab218e89a4a04c9821a5490c21c4c78810c52f4564b113344cce8609962dc182b18cb2966b8928bd28e136588299965246391312535c5cc810bd15e5c86596e4ad31040ab221c6b854a62498619134b42a5650c11522924f89b0754b42bd652622dc6289d49c51c618989364d4628d712544c4b8a31252dc499652a6c085e8929c64845895a4ed0f))
(br 139
(k 9 27 0x5c99156449989332324b289294348c30d3727647cb482244795e26c282638499822a4669724dc334b4ac640c2b2578b12c66484796529d394ec638c90fa1744489511a5c44b89d12258432485604304304af5dc3246693b2040c72bcc135c07f2c4b95b41922bca197f55c9696513a2c5270992825c535071a8225c8788d2b425c5799609721e4fd3715e6f4c89a72de1032c5573324e41625cab20fe2e41c56f26e60825cb738c274c712224a2bcc90b99926585ba6a097205614c42bc23c9b96238c638498912e4648b793715a878a1a4647c2bcb71121866597a0c12e44992d2aa50c9e93f26a244bb96d26e47c9d8cd12e838a193f26e4f49d87f0bd5048f8af0b12742f4ad05e972c882b4b94d426e588ba15a28657a4615a2c826c7527638c9b8c72fa50456a720714e4588aa9124685c8871ae26cc496f1e4272a09572764d463ae211e0aa5787185c9362ac9e88d2142d849a0e64816cc932c0c3564bd585210b101fc85564b913a4dc208911962c62c4c91655b44fd3509d986b8854a72102c88ac91a18424471061ab225c3e8b930443c5b8a70b14dc594b928626e9a858b3231c5949d1969880c4b918e9389893b2c62ac2bcad13a2e458d552d21922b87b4842e4ac8911522b4b8854a6215c4e8c1584e9)
(k 9 27 0x93a82609711465b449c5197a0ab49c6289d31638ca98b92a24dcb89922b42accb141494192504b92429c89bac6093992314c113a4b4658ad2ca898938c92a42dcb109c92116e49cb10fe10e57cb913a31c484bd35c40c6489d14658c939d203f8c74e51347c9f90f28631d590fa30ca393712e2bc2e91f0e22dc4dd630a092141d2709cada5685b939256242839710894f4a89412f2234a49ae14141ca88af2445c4a90b71372c49f89118e3253113944c20e6489919a35c899593322b4328c72864e4cb09f2424fc2bd3912143c5b5492822442e8cb11ab08388c90f24843295326e234658971662a4568c512607f49ca72c62a2988568c6159314b70b724e588649561a631c6487911a4dc90a0e74a6a17216e1622049c9466b8ab98e2f44e51f05ca724495924e4fc5f4a090a172548910c72646589084fd651222e4919251ae32c31c9f0712c4a9893504a38a3a720c74e51f0a9127564a497a608588c126e13e4087d12225c468cb1ae3349a8bd41c2824d4c70a341c14e63a4e20e9b83589326e28c71a86286a996311f152544939375bc24493a6624e15e9faae13728651a6210749ccb062972819922423244c95929231c4f883972878588b895e16f34c608cb2964fc3388724e2051f2061326385b88d5642ae9ba1e1625589d08920624ca88c526a1029390f1822c45982bd2b2e45599218249c5895323e31d073a53b)))
(br 139
(br 97
(br 116
(k 9 29 0x6c8912049f9711749e87f05a114495371592dca18a1a6a156c884b88f2e48d9232c426e9a99a1562649a91a15520446aca18a2064b4b910a5544884935214420ac21322e461000c5d08d11458c912c42c53707d3342e43119627d31098902584c89a9081174348c99622dc918932aa3344c88f2b42ac9e94327649cb2822aa646c9b9821021de2629b96249c6685698e2c217c669252aa54c9924613eac8b608f1b2ac9550b62bc46937342184386245352aa07424ac21a4564cd13b2dc205910911442656512a3057d04dca98ab2bc248d32364d41fc308d216c369621f43c88519a27c638b92fa585390569023642b4cd17232d210c50aa9822045b17234a9892b15a1d69b84b5372141127590e25a248bdac616293857a420991942652b36416e57a4a18265a520ae13d37627e55d7313e5794b2065fc31abe124a98c509f2043ad29089104a18819364ac2bcb708916e204a59352862644a98f2764ac4da4e053921156448990da5a43596d2624e4af08e47c95853a6a14e318b7136638b1a362e4c9)
(br 156
(k 7 24 0x4954b1b22ec5596532250c9b9555043089da6a2344a52115a2521de4849d8f260890b02044aaaac92a06d2c64c9353342b45cada15e9e93116f15e16ca999f26e2b23d93b2da52c7589495a18a818819ae3444a49326a0d12629b9571364ecb712916e124d307f16e2ecb91472be1b49689319a3049892316e8d9620d931c2546688d16252cc123e3147586391f09b2ecb719646c4c5030b74ec0aa304339124ac688cb16e579350af5b4c9)
(k 9 30 0x4f426581127302d48609a2aa9973165fcad8d48c119a60420a4a3128f92d26e24a1559913d0b221c5889f022104690d113d164d915a1922f4968cb0ab3643253f46c30464972a086091219ab282c4d90c12f48d8791122b45b86c972c8836426cb91dea09571964ac8f92d2362b450cd1112594aa9915a43529291b058992344eb2c66443c8895c45048d9914d4ce96d2ae5044f95b2a65b47789b564a59892d22249f832d5910e2f4c898329617a608d149cb28a09725542652b13a50c568b72362345653526eb089a8b900a26e5d54310a6a4489990b112a5bcd39552ea5c49b99918e608588b93444688f9921591c62386b10a2b4b998311a2b231c5789717260cb98e311aa0a4a1a23251b04dcb71e408323d591a25c4811695042c88d26a2ac0ee9299219271855b222143bca18acb1643c38cbd2ca5bc9b98218235c5388d17a1924a8cd27e8d8ba1532c4559a90b711e29c9f8b7a1e2ac5bc970c931d5713a10a5c9030ac9625e93712517ab493518f2862e4ad169344ccaf61c62549f08d8af324344b732c2c44793d2e234c9a863a362866589f15925435892a6e6c858c9aab2b0a621955d4be93b3025a42c4578bd112a199d32247c55c5eaaa5b452d7115f3649b860859162a0860972112089654a0a8611e286ab89d5ec4ecb73220a096e7188f17a4f8d493f18a52ca189b1435649d97d0f613ea08bd17450c7189888923cd90690ba2b6c0a7a928609412b45a45b8c94d43242bcb134431c6c88f1564f41086118a2745c96926e144409812e22b2928d15845bc928a1a6e564b0847982344568ab12e65a422c21821025889b9726744ea4a112304850c148c9a858992162578d10bd2b456493016d5950c6995f15e2749b9411a25f49a8b110eb2810a6ca4ac88a584797a31d1b0b295e46c43c792dc2b2b08d13022b4cb1810aaab2b08ad16e9088d9374b529)))
(br 100
(k 9 24 0x13e106439721d26084d96e364b713a2243888513219c478989d215caf0af13a172508860af50c5b8ba254172224831ac16e5799a26e086928d12c608f2bc8f94f0fe20c49d292dc50d1b1252e412d070af40c2e48193e5d85b8a9972304879272e62a43350318c0962dc831365cc5790316253849d2316e25416e9390e3a46684191e2e4819071625584196d26a50c4e85c8c633453a762525f45b5272de2ac2451b21e1564c50332cb72bccd23e364658812da41c819990b12e42bd292de52c3351b2ea264748a712243c9d9260bb2e44292726205731c8f93b12629c4fa4225411a60507126668928e209b29c488771524ec9c87f05da86a991f0d25048398214e8782e55907f49c21c8f17627cb738c18a265230aba46658579d22deb9820d252ac5d49c8c5102344508a91962f45d94124c32c7492518c26227cc48ce0fc548bb1022e4ab92540c31d7f12538c2acb1071a8231c4e5351d212695857a6e1c66c87195f26a24d2109f32d0705889c9d227c549291321743595e31c41d0324a5fc318469c62ed5304995e87821c931968d89d8ba93919327a6249caae4ec4c53517a2de6592913926a4a51b24c53c24ca7ade51c4f55f04e91b55cb108f2ec53c9f0bb1fd2301095923c4f87f08d41c9289097a4a4e32dceb)
(br 94
(k 8 23 0x1b4c092521e3ac17292ab24ecab8478af08f35c5c85d95a4d49b8852c211e5ba6232c8385c8c72d2654c09372c655c75836a628d8588ad284304758af10eba80ba549821e4758873020e24dc71887302348892d29e84c4b11d631ca588724421ea58b11821e4758cb0eb2a4ba8a12762449e93227e57446d1b0f627e8386735c8f95710753c4c892a4e38c6388395ea093b14b50c51d31131127764c49a94f4162989822520a72c4569ae1f44396112238c9e9751e446c9484f8f29a823cbb252182558b910a24a639070993ac27c4c9a6ac9b21dc209363ac23cd70d741c628b70b70c738cb90e35a4304930c12342dc4b9021b226e8390e125564b117d2b22dcd30c71822ec3093d284565230b71612e53506997226a838f226a2e42e5312b4123674b9a8634cc0969141161304b726a21c588eb26e9484dca132d21)
(k 9 28 0x1d22041a631c328d107527c668499561264b9722b413eb087926434ca71761ae6289093a9a829ce954c10e12a0ea4d4cd2d26888153c2724ca7619a9e863ab219a759270c235c24d3109b484264c50992745da8219a3144a8126a0a9e2ec2a96127a484939313446b87917449411e74ab232c4a8bb0fe35c349391a2548558a126258c498639a654c24c812362746689b1ae6045d88f2aa5048d13669aca43c4b97257424879069ad2b889c9762725489c879624265751391394845d93123c4c49d14f0d34e44dd4129649d431651ae49c7596f316408988d32e215e9091f2d249d991411ae2c69089b19a838a98eb2464ed571212824c4ab89927a9a875817510c4daca989231324949e9352849385daae3bc1b52d46c0f29c92521e16c4b98b24e2a4cc931097286478669765d5591552b26283ac812ca08d4c49d28648c4185ca6a49c4d88f1de749620409763283a8549762048f12e176ac87909249c334ab2c246c24d0f27631c334991723a4c103c88727218e3a8d110a46cb927a174548c112a234314eb38c2e4ac8810d32c4548a798218e3157f1396240b12bcb29234e4d705895ea18578e928626c408c11565ec628e31432ed630873443a496a4e0791523052d46c53c3c9811d627c468c515e50c6095921450d250af2823025ecb1a864948d8854c43a4989591a2658a098124e56c65953312196a188148529))))
(br 131
(k 0 0 0x0)
(br 176
(k 0 0 0x0)
(br 100
(k 9 27 0x5dd2713b0c3276939d21825b89397a54c518638d10fe504a88b10853a54709b1461fc5384da626f4d485b8a30b73acb90bd51c5989d9c61d21d29d8a7132304c310e9b84d8af36455893075a761ed0f1312864845591310e14ccb0618af18a87861a6e2e44dceb16e296958ab1493a44dd7115f4eca08a3b062c4b3863a2614331c549511562ec588af4fc65a4a15e17f4fc8798e14f3a4c285b93616e5e8d94dc718cb60451c93844d2730c588b71968d89f86397251c6c98b24a554b19131135642a8931969c8908cb366694af93d0b74945796d2ba14f0d13ad372565b48993b0b95d49093d332a881fd6f49c2a257d37316664bc94113e9a82dce951c156579b21255053f092a8224e748b7a42c488f9255242dd5925213e17230c49c9b0fe55c9e92b2dc5193f2be54d4309aa828d8b198525617228230d3716e8f93b09f54c5951b1564a4aca722422ec758d92525249e93923663c9289394f4dc488cd27e71a9244c9593b1473045b8712ba1429e8811220eb5242349f85527a508811822dc9d9d209b1762f4cca8e44c5c9b11d6625250899366c874a9e17a4eca7a522524e51b07493d604b287517a30c6c9292ae6c44fd132de4ec27ec0a9ea189ca6a2722dc9a8c313e6882eaa7a8e3ac6c93519a4ecaba82166356ab8bd4842de9c94324a26caf1391712be508d92766540829c9a21a29489107f48450d351652764a4b708f26aa08bd98216e3a54f13b4943ac9a94346d370669354e4ae9491862449e846a263ac2725d9d229292a3e2822426099d2922427484a9b21829f8609322925095d1594f43647494f46c485351592f657474a523452731d23)
(k 9 27 0x1390b127a2ac4e4448d14dc658b32bc47cb915327a28d4913b23e748810eb27c49d2913b04fb3e93a862ae3645c9210ce50c749294fc27c9491f51c136a086c9292c5251291c6ac84843398247c5188128e26c658b92f43350316d1469f8bd13b4a4ada262aea389d1432b44a4b72ca2729a8610a320448851a8213b0af24eac9824a812a4e55926e604489322f450d210be28c5693511e2e89090e13550cd10992829e85ba3e2b22b2bd85d2763ad250993344a45593b2e22440cc9919a254468b313f2b45184d89124e2341da8e2dc1b23f88e0fe3b84097619a2f84c8bb23c8f9d26384a5272925b4b196f46c282a186597a4a44392512a4f48d8519222524844a4c12762446c87b16e1b21dc8d87f28c969032c4d71394b56f24e4dccb947102182ce8432421fcc789d18f2c45b828cb12eac08ac972272286a3a9211a5682bd592c6274438d7292162a393710265c75a4a32e9a89c8eb24c2829c95926a8189a94147c172489370f223c2443b86d2c440921051304668b72522142e5271552b2639d225244c4a4b12f4ef))))))))
(br 144
(br 133
(br 100
(k 9 29 0x50c7489b0749868b98512653c3a4254bd96e156609231c666861a5211f30ca50a4986749de18c6092905c97650d171b22f447d811664ec48c29cc349ca5861a1e1ec3a48f91714a4bcdb05d14e1eccd10f0bb30c9487f15626c53d271422f4ba96e08f43c5b9c6176738d385d11227c9f9412864a49d86113a2e4668a531d450c10a74f45b8e72662eccb15718e18e4289f0f61dc55ce924e39c51a2629227e22e2e42952f2ec2eca723e2faa496955c2dcbd0cd2264589791f27c22d751b216e6594b05128c5c4e711716e16e738cb0e744ca5a8611755cc755445ca792718939ca09950d632c2a8d917a2e5070bd0a3334739272761725b828c5bac2ce866b0208787f2dc618d914ab08c208b49d750a113e4a4468a524e2f46d9d20b33a54b0e944c30c558a314a65a6a0a4af60ea8f8619722f6538e727441cab1a9234ac8468ba3645e85d9361c62ae6688f22c5ec5e8e713647ca30cd1724f46c9591822f4468b314629c4d98e05d2dc5588d4ec2e4a105252727abe94531218e668e30a218e518938ea1725e897a7619a7789d8c75c42e4ab08514e27429d1f1464ecc310f2c641d3522423c23cdb1862cc998832760ba3b8ab2f61ec7491f15f28c9aa2610a26c898bd09b31c50d970ef36426ce709b43c5c8998c358439d850c74ec2dce30bb266275070bd2865193e0ab146618a71ce41c9993b32d25)
(br 88
(br 131
(k 8 22 0x11234c9714e29e8f86d93e2ae558b711e1c6688c10b729a738a78a79265bc738b718223cbb0d32b2528558e349c36c2e4cd2663049b15724e34c5289b30a4f4aa92531258c3b8c12b2a0853466ab223c5d8b52da1852d14f2ae47c7385c97627424ce325a624608f21a636c60a921760712e44789712617491953534968519c65545a8e71826c8438ab13627c349631b62ec5397a0b9294498b50635f4449490f6174918db18229a5b85c94f4d429a23cb913c5f423c97ade5e823cbb26c6044b94354c20c4994924a554c992331618c9688f26654c9f1532acd7)
(k 9 33 0x22eaa85c8b72965048f88fa7638c1b2608b91412dc47caa9135a491ade1de53c8fa5614f3bc8fa5212e9f85b8d749c5f42b53b2564fccd8c124e23cafa1e29e2d44d88719a44cc08a52da2ace70c12aa2ac5d8c495a52c2ed412263649384ba7e23c528bd8335b494a2ea681a4448bd2ae4ec3c96d5346c8e314a5d4558cd0b7344510738b3a764acc493f2be44c2ac892aaa681424cd4d0b94ec59d7d0eed49992b42e49d8d3182ba860a3e256b686b88114a174689752266c83354d5c4b4b0a276252b192b23e3028989f99a5b52d06099a0d20d755c8f8d31863bc6d89d1c6c49291ce1e44a4b7534cc8718ab1a244c8b8896041a4510515d413655c6d9bd1a4c0b0a19a5184994a5b496a7a2de5f49eaf221e2da6b9bd09365453a92182292292938e710e2949d8a7972a697922e21eaa87b09396ead8cea6a5b430575226ac85d91718a30c998bd29211e6090f0d72dc30ca495f18245c539294ec2aabeaae17a9e88786b976a984b9b621e53ce31571de554ac94914e9f843cd74b44b93d53c9193517a45cab941312654be9710d25b44a8a52be29cac9530fe1746b84f92d30453d3b1362b24786ba264fce750c1866b84794f12e27cbb1a629c3f86ba2e43c5b435cd9252938568559ae3d8ceab228696843cc328c4b4ac96e0b72e4cd0bb2de8f8ad8a7a9a9d861868a4e53c9d828d4d2e4cfa9229229e6b98297821cab06925a47c29d4930c2ac9392b25e4cca594129236c9ab4e15632843cc315650c8b8a725a28c5e8d338c38ccd0811364ac5b90f13e524438e354c38c66866aa69d809f5bd6923c9a8ad1562d4a49ae06bad24eda90811c44389b24e2845a93a17b2dc62ce70a347c4788f89f25a56873afa2d25085197a0db28d492e422e618c29ae2745c89a8872b495840936065564c136525))
(br 94
(br 116
(k 7 18 0xa52ec8f85292f29ca184793e2cc47c4798617623ccb07d19449c2ec5290236c598850a730c49c8f21c2dcab0929862ac5b8cb2a624ca7a2e24e29c429724cc54c36cb713e5c4a185c966878949462ae28a2ec3ba3e50c2d88f1162cc998a344c2dd3b)
(k 9 30 0xa6986cea5229a268cea4e1d4a097504ecc324e41c738b71a53d1426449298221c18e5349293b13e24c25ca58ab91345d450c71868792f09f47c2faa294e39cc10cb21c3047b18910e568a2a0e2148913d28a2a8b498d0c1544d09412aaca844c568b720e43cc6b12c089e828abe98228a2854d0c1654aa935224a08408f21422a961056a9a154b89692fe4bc969614a4168448a10c21b4388b50f260442882171224515291f45a4ab08923cb782b25e2b45083d0f64cc3a894a4e6083a8a7186a586b10e27c558948f20fa6983e98e142ca8550c22144935c1b660ada1ae1a12249493d10a4b49294d17d654b69821b64386da8214436c6107207d1ae608691e4304284d714691a9220e04f4d4938e714b11f5b4aaa8235d4f2ea20e4cd6114d26aa188f84249447c8914f0812245085396e47844b2a1025057d0928b725c518ad0c41d4458c748c52cd48a124625c49d990f24f8185415246845b89690a5f4390d091e4d45b89a8ea5042251f1a42153f13525a14f26c928ad1c6a685691227ca486943c09734c8113e224a4839097214504a30d248d2f0b70a743c4b9330871666986ba860e243c9fa6a16e4f9230429b62865b98e21e4bca306da5ea4a525c81c43c8612561f4a18212d22044a4b7072136584a318d1d41ac6908b10a448a78852c20e5992ea2765a5b50ad25e9a835b4229aab8d0a0e18e1d56d2e45a58927a5282948f18e0d21942086988b1e425cab1c64cc5988f9761c44188511a10a4787190e44cad2a22d420c9b0721562e443c9b14a408458bb12e4986394632e28ce70ad12731d2308f1022ec8f8ab14614627cc71c613e4958f2462567398216a2b4a996111a26c27c6397d29418e5297224e9189198f13ea782ed4524c1e467cad16a69854c9739c718a341cd9))
(br 148
(k 9 32 0x14d28618a35cb712e24c99895a1e2d4b18a492312636d3f0d71865551729e1828981746949c1de43c9e98249ca2a76274514186779172be43c559932de214d697d08a53cb905a49c2885d12e5682ec8b9555649394510221c6294f0c12ac4e8ad0c14ec4ecaa96e9782b25249dac22ec568ad8d25552d25644c4b94f24e5f49e935136c78ad877a866546d89322e43caf97d256114a79496045ec2e8892fe63c8b94f0fa50c898ad1462ec5591a0db554c798112d2dc5593f12e49c8989b0ef50ca792b2942aaa28b395516353c468a50b949c2b5130b94aca4a9a5c4bc9851272f253cb1b124ec645352fe4f51f13d28a4b4538a31765fc5592f2c228a3e9960c30a332c4383f98e1965594a674498bb29225e3a88986d27657d1f34414c14d53cb93042ac6096a16a4d8a1a4634431c8d18a2742e87b0a691a5684b4ad29449ca7861a5e6585585295a9a84796155430ca33646746198114a28d4d3025e4ad96f0b730c3e8a69b64bcb895126a5fd1f0a5a7a5850f14d2e4a1893a2e3bc27a619712a257c5396126a234519331de2ec8b92614aaa859c9f11e554a791744c16e6593d63c1265b8a327e3bc878b92fe4bca196f4ec6049d91f2144d843cdb5246c844c9d8c33bc658b72ace9044d4d2765642293f24e25ca286d8b71a49a95518a2865fcbb0a331cb931214d304938bb35c31c2acc14ac2dc9b0d732c9e8d111a21ce7)
(br 154
(k 9 33 0x518e92a638c172448490ee49c1eca127a174468509173a47190241c2e42ac8d334598790bb1721ec718d91a4172518b31b2314710cb1425a49d0c32d42acd70cd0d92d4599531072e4494a993327e55850a9a5d42e9ce1963a451033a4b9722ac4f87d1d2124978a721e234998bb1465c46198a35c2e8692aaa790718e49c3c9612e2624bc8690ba5446b8cd1761dc968a71ce2cc508c21441293d13a2d4b70a1344172558a72961dc4f8a896e1e49e92731217428828a6688f9864097914244c9d89f24e544329d225c4e8d11b25683a45c9132f2554b087936425c8113e29c878712860561022d87919a4484b8c21eca985698e1565185593a172838938cd13e68816a3e13a3443496e29e3bc5b9531ae6048791f18e9e85d8b7286534388b50893a45c9421561ae5c8449a21448b8d939ca505b8a32e4468c513a25c3285d0a2544b88e31d26d85289d096a0e1a62d43f94247cb91ce16e5d85b92e1ce4485399a16e39c669462ac4ecd922625e47cc312f17416e718ab34475)
(br 82
(k 8 26 0x1b21766588396e4cc4cd2f0bb2143651325653c3655504790a68841d550e750ca312d2962849d83499650d6d05b8ee4f4cb09a30ce90976642ec510fe11e4991f31a2146386104ecc3274890ea33225640972172968779ce1611569e8891a25086192f2c24aca18619ae4b452d8126615a9d855a4623ee886194641ca78e29ce6c84f4810c23124489d0a26d86d8cb2ae70432d6d30a31c364e716eaca9a06ca565a47484d96e276a595513b24e9e89391e1d2998268b936d4d0db41c53cac92b2ee56c8f9b51551b635c698cd196b698f0b74ed2f25a17273b4215523e4ec498969ce6d42aca3246134b92ea055972ba8ad5e413a2da8f9672e4ab9552ea1352f17950c554969456646598902ecef18e17c618d12f25588f14639c1ed07364514135790c33646d86caaa0ee658598c31c4e90978b7534408d72b26d4bcad21561a43a57d4f541)
(k 9 41 0x4b8d715a1ac4787713e47c7187d25a4fc9987f1a615a638559461722ec9b11a40a822746589532a62427c2dca29d25e4468d72762ad272921e45a827c5197216e499613325a4ce98f0fa4b49d8d727a654c48cb2921e4c1112282b881765c8659ae27c3f9496845193318e1749f846afa1024d862b1e654c48a48d748c35d7125a6c856ce9172214ba9492d222e0c1234d913636c718939721b291840a56172234a199d13a1e4b70d958450d490c111a274919de43c55cd70695a54d06c92f0ad1b2748b35055505c8d90814aca48e9504658772c22b4448b50ba928959250d9514b48c893ac48748d724e6053d30c09d32cb71822821960c725c21c9d2f22ad412c25a4a896e2b424d8911f4f40e92ecb73042c90211a288a28ad1562746385930c4482dcb94b41722dc8136ccd0cd1b20a42c8870c71de28c598b718a6185c84f8cd13660855a0e4ac32d430c11f4204db1255d4c682e98a53ca482e5794b4b695512aa08b556427647cc110e3351314114d1662dc2c951564d10d9041cb916e6554d2b25e42087d0814944b81b2559025641892d1645985190713625a5b8970621444284127c55c9d9ae1024a949092a08792262746885c99a2d4348891b64f47506c86921e34c778cb1662ed591d22dca102de9292d27c4d92719a5ec3b91f2560c49194f1455b42482290a5542e9022b25b56927a0652e44ec850fa2ccd90939723a8349966244a89d2922d43c8890cd3445086cae244ce7)))))))
(br 139
(br 148
(br 158
(k 8 33 0x16219623c759553266155f29e54c2f55b26a182b38beaf62dcc082465b9355345e9625c5a913a6f43bd1b11350c690b72864e5450478cb224c9097644364590156348c9304659432245b88214e428a291b1a64d4938cb0bd5346c8b728656889ac212634c429391b630c538ad18f49cb085b99246ca19d234457c5797711e1732ce619d226ac08ef17617a56847a9e31c4085791f2dc2f55312736c3acb10c3316689451271d632cc90bd15a6b86c8d144ca5)
(br 150
(k 8 22 0x48c498c53122d48d8619362b2588d30ad4d46a43055914e34c1ae60ac630c7194515a5b85d82b2942c48d8c22966d861a9aa597b14d3ac9f90f058b2e8d871a5e2f6308619de5a43bcbb08b2366985d90f1a6c985dafe2369a97213636c8d8619de2a648c718a6a8229c5685d0d22ec4f99514a30cb196e29ac490a0558a726a628af1c62ecb72264dc5ab0232c14a618e72de2ecd10eb102144538450612ac6d84d98616e2e8b515a654348a59a618a1725e8d35541b66290a18a34c578ad5043acef14d4d4e9)
(br 154
(k 8 25 0x272cf81f4b705ba862ac89b3e1743d8a72bc5a84d26e18a4097f11236c5845dc2dc9f1862c4c09725e8a2a360c92bc589a223615ea19b22b63e90f336ce8d70c344c2bd4f28a2b4529551b62f43487b3124dc5a897069364cb14d47c2e65c86196e624c797f1b62342f51b23e32d91127272204a69710932946d8ab16e3245ccb8963286538294af18e2dc5549f156d58de9711941262f4692b425c7f15b286628b993f2c6684d594b0bd5f4b9143654324554bd33644d8f0b09726c8c4a3e748514a7a86324e7)
(br 166
(k 9 31 0x13615e57c6996353ccc9612d25f4b39771ae65458ca7a8616eac8b994f4bc5852715f2c6584db1591ae63c5ecb7a5eec8a7a721d2b798f19665c93a9e2945d8e335635ce091f18659ccc9951a25f4b495b7345851328a2c4738618514c125e408d308150c2b4db12f27e57860a721732dc9713a0bd2048f9132722bcb10b10bb50d810588b72f4104ad1ae2751b0208ad2e659c3323e102719b2061866608db2d2274c099629e73848cb934406623d4f19644c1fc3c93e2c4a18c30752bc6889d3242f450d5935217ab78d49452b46987b32a63cc094b14344c16eb9a721452f51b0af344739361532145dd612465ecb98e30d21264b86bace5bc9c9131592f6a28a18ef2e62bd5b15b624564a29772de5ec6492f6548f86098a15a36c8d9a61963249cb02268a793f2de27e758a7a72654e96742bc8f91b1b253c5fc692b22dc718ad0ea20447ca198232a978d128a2c47396a08f88f1565c85295e126224bd53cb095b08216e71853c1f2464bcada862b66b9270c3286898a786b2b6272898e324e56830847a3ea28bb0a197a3a48d8ab32a3148f8a516a6c84494f2b624c5b8bb2d2514569960c3294d108d97273b220578db3045c8c950c2951f0cb24e4fd391a61d67491b15a2b21aeb996e24ea081de5794533a2ecd599721e6446b9a524c192b78db48c325131a650c5055f31e38c4fd592ee16e8f82dd3913e25c9f99328a5bcbf91b1c648c6dac6126324e753c50c658ab1c65bd611430eb5ccc498b2ee47ca587b2b2514939131c6ad810664a9e6cb0a22635c7187f2461726096115f06ba9eb79a55cc32c3057356424e53cc139c2e6a7a365a4c395b0e754c25cbd92750c0d25c8852862365e8cb14f564adb3a1a65cd9514147c23cb78cb1a61627790f23e49cbb89d2b62f54b069b3a2eea199510f1a6b98a5b1e18c5645d92624e7391b1a23aca98b4a9e38c5dd1f4bd55)
(k 9 31 0x156082a18b51b653c4e8a5302272648afa3e164388a197217a5686096e23e365910bd2be32cc28e72c68d8a18a51ce3248f9a23229786494114a1a49789782bcac9825fc6b91328a29e5c8499452fe5695b31e6a48796f2ce2865fd370b70ba2ec2188f4bd9d19d26e749412f427ca189797258ca09c63440af304529122ec0ae4f89d1023a4d496131e46cc9143504234a1986192538619a234c344748a52dc2946b8a713a5699616e23c5e91b28658818236d5918aa18d315a43c7497b36e5f4a188b21e63c891622dc4d92329e1fc718ad2f6939b12263acaf9631595fca991b097a4ea08ce95f5bc58d610af92713653c778d71d62d4648b72bc6286b91318a324cb0af2a61a47584796215e4998516aac85797219630cd30b746c30c648a731c71a72b98698bb28230abd9712a656c4b87b1964dcca9771d625ea29132fe8f8468bd1391272862045d8b5296be86092e1826289d16224e286bea5e2fa8d8bd07d0aa2491213e29c9c89d10457cbdace162688a293926c224498af0f62f48b39d55)))))
(br 143
(k 9 30 0x1575c5394c4aa847a9e18e6697725e4fc2dd410ca4ec30c30d3d2aa4086192f18e494eb1710c9494749391b2468a08db0932dc988b12aa4e8aa87d3141412eca58974953715718a718aa93112638cab9636540972dcb11c6ba8af8589de5547188d1b2b689c9252e427c5c4448d91d65b4b14b42e4554b727a1e4448d9196284838409d26982e45d9921724ed950a0902a98cbac61926689d9b624a3645397520e304568c58eb5c4508db12ec485b9c634d450b725a314ba85caaa4f4b19312f44942aa4c4a29924dc6d96d15a5fc3d97518eb88e91a68984e5411632dc408c71721b296875a0e6546a434cd927a2245ba8a1265e94a1864bc9693d0649869886493e50430d3f0b753c32497a7615e4582d4c352c2dc970b72f430c30c9e87129eaf86191a2f42dcc531c2bccb05c992738468c536c1025b93914225cc28b538c32424c718cb20e4e8c50af304568d11b61c65c8a11ce66816a619761ec4988b12e27c2ecb90652da1ec4e92f2b64f4ef1ce16e718c52961869d8579b618a9f9620fe13d28a7793b0c14e49f96d29e10e658b91a26487b12e2f42ed8f15f36c314c71ce8982e4579262b42e8971023bc3d8478ad28a32c588c51726187497a192638629c67582bc6193d1a24790715a2ec3bcb90972d457d5317a1865b85895f11641c6d8bd20430cc72942c4408b92fe49431cbd0b741c296639b62ec2dccd0b74e42dc5ea8a162688388c3364658e334d4d0388cd27627cad92f2e434c5b93b19a204971815145d82dd9928a9c9891a239c24cc90b130c5145099615a6c84b8af99689831c97186234649a71b614a9c9d22764bc2b56328a44c74a6e0b91625b90711a3645e8c925e15a668eb38d35)
(br 158
(br 100
(k 9 27 0x41c2c4c30a4668af10a1e42bc830ea41c0a4690292841fc932826089d24a0fe2bc758778a706636c3a879162254c115746c5148704f2ae51422877a36554b49710ea66853b0224a1654114341c8f17a07191e2046198250c5597318e39c2bc9d16231e838beb020bd2145590746c134a726c1133055733206918230c9191e5dccc89d2eaa68be9754e49d9670c31b639cd693950c2faab89d17a664ba90a26218261ac228ac6840aaa2ea5f54149c1a4246c1a62504929610956a438d3b0af55c55c4706b15e5e853d4d49c69c5798629c33436826d311d45cc92ae2585390eb0bb26c5784a96229cb88ba2aea285d8d4a4e2de2149d9c62757d2dc2bc8d8c30c315e4794a0d25844a8a50820fe2cada0a13ac588e715e41c93913092494c50d114f28453a6a1822bc23c538bb2dc5e85790614e508284eb1822f49328644c18ca50c52accb0358af3ac6682dc9d1dc2685d06118a3687905b93a408bd1821565284e9891fc31c8909d49c215310af246314571862da112618a529ce9)
(k 9 31 0x659d22460973a48d8ef36448ccd20e2a6d08c72d2528ad14e36225c7494118e1868d94a4945787491b2acd90921c4568cd2d241c5ba6a10a30cbb1c61d26285a4e72842d429ca116e57d890bb94a30c638ab31231423d411426d8448618e90fe6a4388d315a29c9a8db16e5289514418646cd93326846d8b74e4504d10a114e3149288f2823a88d89d91b11b6244ed252267147385ba0e5d56918a34c2dc3914216e248d10cd294b68aba620b7494839b606d99a4dc8d8b75a4968d12625684ec5a55730c968a120e664b68e7246294790d31ce0c546d730b729c928ad1561a65ccdb11b30c38c5daae0b723c418931122ac249071a650c688a72bd3909aa366c96235216a2366c84b9c64dc558811b61d4929b1382614d08a6912554de9410693164dc718db2ea5ec83925272236449890e350d690b4a9a624a08db38a26c5399a588e92fa609450294ad10a1c4d91962dc3ad691372bc3648f08794a5a4793420e226c538931420e43c8c51a60975a4552c44d46ca820a749c364eb15e2da629d211e1c4428939d25a531131093931534659072365858928248c498e914e50cc109f89b1a636c5b90f27628589514bd))
(br 113
(k 9 24 0x2144ec695813ac4b9571b26242dcc30a294e48ca790f12e2dc9d98549c55c21c8f13f30c8390f5ec32461a862b228631cc9334204629891d64ec3892708f5645694516a6156d08917a55466ad25546489f2f4a09392d220441c55cc126c1dccd1572e4564b10b70429922c4c313e1827585ea62282c08ac99a1925ca4a0ee6889f94116211e5e92617b5157115918a50831d2517a304ab92f4ec14e9391b15a53c839852625c4ba89317227c5885397a6c8a294114541d6d10f18a4e4bd89f25e6048d9070b92d253c4f92e1721862e4c90c931ca087709b2f4b70508bd2dc2f4c313f63c979273ac10631cc5a4e41c8d8c50b12e4d909f07e1ecab92f4ec08925c639b666a9ab785c8b486185d96e5b49b12f2156f27617229c478d11125c4589d61626685e9b234d2d0c318e41c12e5c8eb1863449d96e2d425c9f09f1ec66a6a0b10b92f4938c71b2a792511e28227cc30d946c2e46c96f4bc6685b858a6a2e4a09454e4236618b7a0e25c8909f25e2ec3893915a26c6696f30a5b44791b25a50830c478d32c46cae22142dcac93126e4ec5554f1554e4668b932a6241a5453042b44295512e274b48b51362e45b89a942334504d1272be86083b83a94f5ccd08cd0ba604448ad102365351fc142538d928624c5889b0eb5542dc9f172334554c704e96e428ab95541c3ac63a6a0b924e5d98a1b24582e8c526a8d847ada6481d68d9451a23d8c714227cac8c914323c6092729e2b4628d343c5045885f1265a49a8a718621c5c8c90c723c8793b36d83)
(br 109
(k 0 0 0x0)
(br 105
(k 0 0 0x0)
(br 173
(k 9 26 0x27e32c3f89f19a31c6ba0e55c4fc650cb22456465a5e1561986b85c96e20e49a8649432c830c90cb224c30918931865b8cb19a8d91310717a3882369a8a0b025b4a193b24c2352314120c325130b89126185b99a7482dcd71593ac6196215e3ac4b8ef09530c388d719a1ec8d8b11dc2e4c102f48d2c2ac9252d215963cab892b12588aca8a6049a858a0e1811a4ab8ad30a584a288d2dc224850ac98244cb68c51de30d2d09a96e33458942142658b48c6ab2be8619353444d4688b20b116d1c56919664468a822b252832d852464c4b495928230ac09370332824c4bd161134aa89f92531c584a0b1e2c2b68448ef15629c6383f2369a8508bd0fe31c9285d1822145390228251424c439125b4928c31de478a295727e102aa840a9a504082a0b0a4dc2ae61a5e3b85b8af1963acd10930eb2bd073241922848f20e1c49a92d15a304b92ec2bc3f2ae6399330c3a8a125e268b90ca14a4e8538cb2042056d0c149435c56a3626a2b4aca6e2825b46b8a70bd3147790a0af3142bcc317a1fc27cbb0cb2ac638a684f94530c7598212529c4293118a4d51b11b3bcc91992b25885e85693e2c4b88cb1c432c534af1625cc4f8d71992b49286190243c198ef1ec24c618c92ea192318550e209a3f98f083684494a18a097a5b43895e2865b4b10d10af324928ad0a72ac6b8b922629424a6196215e5e85e8e22e69397157c2bcef23c282a686326e2945892541c30c5282bcbd2c25b452a4e24c318c52e246c9a8cb15a3bcb518920e3ac8994124ac281ed352466b4529531264bc8d9372861269897511e504928449250d49129a986112659072e23bce90bd0bd0a73a4c514a2c4478ef4b4d9)
(k 8 30 0x7388d1271929289513aa686491a4e4689860acaf61ecc329658d451592e4604cc96748cc8853d273024dc58d452bec68938af2ae52ca68929d653d8914d5c4186928c95043ac53d2715a588928c9614315530a2986b682f84795e18a5c89f0fa29c6583b986498282929022c4d706187f4949bafa1ce30c30d6108d624d0873a4e4dc24d7d1c439c494a687b19649cc32a624c534688ad1ae989710e2318928c9246192579de29e57c6b8712e22bc2acef0fe2347496d1968986193127665439c4694f24e2054d2265c441d7d15a2f4748ef29448c9294f2a644c30c23d4d15a44c6b8e9196308a68322742ac6b8ad14e156b690a11a324b090726e514898b519635c8b0c31c4184bd08b1d660c3e93b27e504a996126e2a6a792522632c6b89e29a3bc970c31232bc898d7315751590a55052d))))))))
(br 115
(br 131
(k 8 23 0x14d19328629a99ab20c95456d0931722ecaa8a73643acbd15f2942f4d71594b454c96a9e2a2a28a28a69d68f825cb90b969ca889f35cb10ba6241794f49287d25a409b217a6d86c94a34eac86c8c15142865c8a50622bc590b1136565490bb0d935c608c51569c8cb0a534428a5ca3e172648608b696221c3646917a1b2a183f94a172558a196e1822e4592920a53653919613a4cc5d8c52a22726c9253244ccd10bb17228cc187b17a8f9d6a08648890a89d6534b90b754c4b9811422ee8d9390eb1963251f1333445b4a993d266a784b9252724f4ab19d14d4ccd38a52be5e4aa94317aac8518cd2869b8544b9515350be899a9a5c8c493a2a25bd4f0cd2b29b89e8872942bcd90b92f42e42e54d1b22f4d70b90b61b2999731b62055304795e4589ea8a46d23)
(br 141
(k 9 28 0xbe5c9491925bccd10a23c778a30cd5dc5bc668b511254c9c8a14f4335310eb4bc438c2a8225c5088117a29cb993f18a758b6ace52cc49530eb0a1235312c607b55457ceb2625049f93d2a69a8499353bc1869a94133e5b83ad351de16a5b8cd5dd1f09a99227a4e8c112e2d4508629725e4318ab17a525451bd26c4cc62859c9f9d62f56f2c618e77877a6255c5c865a5e51433499976918589391632ae9189ba6a266b38bd09ca7a2245c8b51426082c53f31434e589495bc2eca093554cbf875a5e29cd70eb15650457ca689ca6a274c894318a2d4c314131c30cbb0bb61495875a661de1469a89d14e2f4c28c30813145292b35c35c514a526c50cbb91226e3bc9a8931922f49f94526247d3d0ef1562745c8c718a4d44397f2ce66ca98b7b1e57c468bd1922be9891f28ab18758d718a4d4518c717a4bd2336452c2ad3327a2f4a9a260c310a5389d1962be558a326652c4b8b996744c4acb725a4f4524758afa8a1628985bb121d659d3507d16e51a3e2be15f205810b55dc4994b32a25c898a350c5541745ba8a2c6a491327a4b44b92326c59c5251f256c788f9232ee15355489abeb78a292b4bc16e48cb93bc2ac539451de59c9a87599652c4ba7e0a1aee779332564bcb19531672a69f92335d29)
(k 9 36 0x11a09e5e89f0fe2aca681432255509f0ca9c8b3156949311434b49d8a897a5b4a2864aae16a1b294a7a0518851deaa8d10fa948ab11a1dc3f8b3142254b692d2ae4f533304182a687d262254668d11421fcb68c927a2f4ab8ea29450c2249394f1b6324408cd2f24c4b69572a2554c112948c6c89d9294f4b106ca7628694aa618207f28c30a46ba84a45c9552fa5b4cca721fcc088127a57c9b8cd2a225d350bd0a18cd48c2bd390fa544a1a522544b8b31569398529654c5454f2fe2866d95f304304b91391ac28d330ba07d2244a9922842f4d915955cba94514a47831d352a257ca988f1b62051f05ca66324468d930e5fc9e88510252c47829a4e4c10ca5787f11e3bc9e89b4a4252a1abe5140e4b6aa6151304eb09747c4d57514d55c9305125218ea58d92ea18c9d0c313a23c4b4aa9121028f93d0a3324234b308d5d447ca50c313a918aa97a55ccb0b11591621ec23555302224408b914321419d305430ea4ec971434b44ea525d4ab86389495e5d4ab8b3196275230c12849e8d91924d4284bd136628b78d91462a626a63a3e192332518850ea4e85196226a32c4f4b11943bc2c51f1dc3642e4b16141ed5111e26d25)))
(br 109
(k 9 26 0x638938ad47cc292d2de34c929331825643a434c1ecaf06913e658c917b30c3a86597a9384f8cb25a2f4c54a42fe579622521129ba860cb47cbf93316257d3f1331623b85453727e478628a693f27a30ccb0ee34c298b12869d89daae25249c9712618f22454458a6e4d450847a7e55c4989d1291726292535c5348f87d26e4b45b87916926e9a85449296e304b90bf9123156f1355e4a4862ac226a47c6399215a2c4e31351c6ac8b79732f611e2bd4b32625c9393b19a2952f047cb7a763154d2e213cc089d9265f4428970fe748ea5145b8a525e3142f48112738c4e89f96224c9d86b84d96e34c528b14b412629b0225e38d3708521c3045152f25c544938af18a658a499d12731cc90b11129e815f225890d615c598d3514a889baa60b31a654d894f46285343ea8a32cb889b2fa2bca488526e5449f13d5844ed2f14525eaa86286594a1f45116f4b434c2b9267485c94b1629aa52878a7282272b9a6a654be97729a6045691f2de2144d52710223c29c8f96113515671871aa625ab78c13345549b1350a7324c0a7a12d2c5631355141729a8851961e4a48c12de1a4d70a89725246591f1a625c3ea8214e47cb787712e23c6b97a10f08f38ccd17a1fc658c528a12c524d70cd28a6993f15625c93a5e156334648a593f31a5e44e8a318a5c8d312e4f449ce910210232c9c89711aa089a9ae43854cb91023a447d4b286214918919625bc32d272c635c4b95929507)
(k 9 30 0xfe5244fcd915655c4dcaf13f544688b90d924e4e89e98e2366289c91b4a450cef0bb27c31c7795f1964dd5b0a484da7a9f8ef18a27ca88a53a455c23cbb24c32c5187b1de4fc2f86391e2b2ab86c8ee17a4a551127274628930608bb49cb1282b78a19c62dc4d52f0af49cb795e5d82eccd2dc3e8930c72e449cbd26a0ee4f45e8b71263155f05d96e9785c8939764f85784ea9a6c84bd271b258c5789b1592e44998b2a64389e92710624c558af1d223ca50ab32c8da0e24e2e44f88b26a28c598579962949b82bd0755438c5d0c79761b2578931dc524ac9552822cc9a8af126668a192726a2f4534b926e5544f87715e3644398e5c54f08f4c45bceb0c730c0ab11e6089d2bc658c51264d51312f5142c46589aa369f82aca2a7a2729989999a3023656f0d950c314e92a227c618af14d49c979de1564e424ca2856ca79de758bd2c644c30d0f46c43caf0a295530453887246938a68afa1e6588d9462be55411e61a8a54431d132f629a778879d653c635272fe8f847c43c9aa4e3bd5f2ee1d2a993924638c5393e0a7a8a47d0f15e5a46594111b4d447d5527258cac9272c228a9e93304f48cb70ef16e27ca492750c31c44d3527a57cc094923e9b83f9a9139514a596f0a762c518a2a1e27c525590b92bc56d2726e97a5213d43c4f4e923e21ea29752da55ca69331c64bd3b24a64897)))))
(br 104
(k 0 0 0x0)
(br 146
(br 133
(br 116
(k 7 21 0x4bc2d4ef0c310e8f90f51458d3312211e5c81dc6990f5149f0779692665646d8c95146990f22433477a7645cbfab2284c898913759c4c96f2f65244d8a897a0ca23d850cd2742253505bb0a2b29ea8209b43cb91411728b85394521e36c4e8bd23ecba4e055d452ecc088512e77851c5086910245ccb8873bcbd11652c9393b14632c5a4939a947c698db44c1fc49d0f2824cc2dc618b31a6214a090f33443d492be4ed2b)
(br 108
(k 9 24 0x45c94855d2f14752c65a822143c8a3162618839a70b10fa2f45693e1029483116a22441d2314747cb90b9186a4858945186a882e8618618c71de4c9431424bd592a22c48fa2617d20cab8d31764384c8bd28697969514bb840a761d4898bea521e4d994916248cc79ae0c72f42b24a51339c9785597632c32ca495135c2c4d34cc2ec23c166ac9de545131621127394119641cc909f4d410e2c4d71360972c24dc9489ba560f26388956456487366162c784387a2f42f55d079214162a4afa1026b8948e32c29a8cb30c1612cc4789d17a6189f28e1dc718a915a284564b14bc584c943c10228ac49952aa544cc8b15042b4659614d410227d412e44bda918d2a2554af94529a684b0af226aa48419ce0b34bc5d84f98639c558c73243243e89932a16213d41304296284911ae26c43945172304790649414bc8f92b22e31c7387951c11e32c4c8e7205910c10c727657ca29512824bc4bcb108f45cc313e31431c4f992192548a10c32ec12e2ecbb9672fe979561662c4e71410e721e4c8b121c2c4609352e42c50756439c8b8c91865f46b8bd23e2c42e53544d27)
(k 9 30 0x1d44c92f4b48f84ba8a5241ace70939ce6b8ab9492a22a45591a24e658a897a12e1526b8c71ce2dd3d03188125ccd14519a5d84dd27175564a58cd15627c408969521c4d498d2d2588738ac9022c4a306b1862c428cb91ae334a4a7625e28c66a46061122a587925e4f46594ea09c639c6385b8e7334408489521ce6d897b4a0db5045cb3293816e23d4113e2929788949c3cb6214b2455d12f2be66d770b709d31c7791f58c27a1526d8738ef335413621e4a1af20db49ca115f28e58c319b128654c5e89b18687883861a1e2844f8e72765889d8658c31629384d1ce1e4669822c60a70bd14e9789d32a5bc5890716e39d8919a9384fb5a55d510a4a5e2c4214cd1962f4bb14116231cb18791495845d8a919a5753511f312544588a11ce32cab935136b48a3087a4e36c4d8c709b5153302c22ad27296488b10d224e878ef282a484d9421275242dd791123bd752d215222450a8a24e738408e328a628588c52e4304315411423e89399a54559087a92b899244c3044ac9d8ad25e524b902b58112e61444a3e2269795911f5246588985ca967384f5133bc27c308a7324c888f863a26605710b94cd452c21721722153354414b17a36c4e8a716e3146597b30c73933514309812c25455d033a26548739621de31c658e71725843f93725e27a2a4bb0b9196c085d9626b82dd4b25e5c45d8479ce5246595121c2dc2f51714e31c429512921868f9371b62c4d3063a2652d631131ce4f4b09410c31725254b10a0e7514c91464dc589512c64d858cb10812a4ca8659822dc36d1f0638d736d492f62e22e85751f3245dd6113d2141740d2608c95244296126c5844b9811622e5590bd29626c29c63a924bc718b326628c4f88523e3258f43d29)))
(br 115
(br 129
(k 8 29 0xb91369b959544b148c468ef28657cd39331322622c53915b5f448c66a921726b89891e2722ed530b12245592727627e8b891a7a22e89841cc91812ac9b98a20ea284e5072864bc559512e22f44793d1b6204a70992664e848ca19331925184d96627e5d85ea6229c4e84c9562265685cafa3029d89ba7213ea485e98f19248c5395b29250c9f982102478c897f2623046292315a4d49ca2e11e4fcaf89f24e4d4b497d13a30ca4945156a686189b27e4d4939431dea08ac89b18a3249d87141cd909f8ef2ee6c9670ef60caf9270bb33449d3d15f44d1b)
(br 131
(k 7 22 0x1725445895e62cc91562ec4ec811595dcc08db32232c18a758c92ee1c43a95f304a28d70b70fe2462e4c51361b29c85ba3e2bc4e8564eb32435c9c96218a9da82151504ac9455343248d0eb0c5364bd14114648ca8a921761462f46b9729a854c4e4c926e57c8b92f122ac92d27e4d48d99529a274bb98b28a204cd)
(br 137
(k 9 29 0x5bc8f96246c9986093b0eb236a3862a66284a28c717249c23cc915126a8f8334b16242ac8fa2e9c85c97a2742963bcc135259cd88510329c88510e44844972143224979d615f3051f12e18d2e2998b9a7225c8f899b2aa88a5b0218a18a5ca8a0af1724495a0e24d85f4b88ad14626cc0a729e85c94b274324613224c41fc5fc0ac6529626d392c42045155f27a624225431de1749a89b13a644c093107f12e59c8f8ef19222cb146d2909c95f27a2cca68c911a544c102c4558c72ae26c658b54e4428972255919a4b4a289d30207f23625c518c72245795722e4ec919892fa184649811292c4b924e2458509ca6a514478853824f4c08bd0c33021125e89396217a314b914211e64899a8604c8fa508b910a638afa6aac84d463ab223d310a5a6a8d82e5512b4204564558bd1ae2e54715945c4e569028499564390452fa2f45c88548c54c8d8712c45cd3115a1d4c104c8c715e54cc18488ba28aa88b32964cc0ba9994b2f4bcab226c5691b13a1d5910778ca31c388a395a26c579310ad4d426457a461366486084da969e8544652c431c5bd4723e57d1b4a4d9)
(k 9 22 0x27a26c314a114e1e4272609321925e88d26a27411e6096260447caca621824485d89f8c882ca829398130c30c9b89d3145051f09f98627c5093921418662aa62b4388419273bc49c9ca6218e9193536454caf84d97b1de6184da625cc9aad21814e4a293f262a184289889a9b256875132314449391924ac4d97228a13d504872463bca18a28d70b218a5c889116644758f213d102a08d61d62e9350a59d604b93227481514b393911a4d4658892e2c08609412ce5cc449350e222c6b9b615e6542e87112e4bc569620ad2c5314a42e4c50ba182778b726a2e43f9ae324669271172844884b88f85d9b2939a92724f4669810bb51424e9c97215665a8224e45d732661761dea2a461866485d5049c9b1322284c588326a5ccb89332a64a4c09235244a46c899172174439752aa55c4894d0cd5243645e8b927ea086cace5fceb17727a60428677a5230c6693323e1729c9492be5186c93f23e1b22b648c9c8d72c49391712929c8f89188fa52364ad60c54ca493727e55c9395d2b647ca197315aa5856a6a13515645cd95d426a8f99a1de99a628d951))))
(br 109
(k 9 29 0x4d46498e266949870c734c5e83051f27a50c4cd4d2bc4a56117f56431c8f2a228aaf84a4af4bc588949ae266ab89f92e23e55c31d3f48c4c48fa5a2624e52716324e15e49d590b955c4e451d4115e6384ecb15a41929ca3e13f5054509ea824e8608e963428ea0ac223e25c2c4b90e9274939452c2635310618b931c6498d30629c4b8b138c50c318832623026192f30e674459451455742bcd312f52c1a6a592347c28e30d3f1c61fc970d732c32485173172ac863a2694a2e2b234caf864aa22e45b8ad12f234428991422625e8e90a493a998a3b061492c45c8b71422a44ca6a0c9525790c932c57c9a8d315226c4389722e44c890578873245e9174f4324c515f15f17258451d51292ac85882c49b2f5313262dc6987f017a588d29889919221ca90b11842bc5e9ae28e30c4f9690fe2c6a992f44c1a42644d8a917a608510c22045b90a16e2e43a95118e3244294b0ae204a38c32740b92f46991e2e6898c707130c3f89d13e2dc6b96157430c6392f0ae4c45989f0b61ac5b89d0fe35c69a8a18244c6b98a16a2a4d48c130245c9b9590d22b4638b726209d1fcaf1ae65a5231c6593d15a5ec9a8d316627a388b8aa63249f8c129628c57471a624dc2e4b70b72bd290875244297713149c44cb11313351f43c1f447caf13655c43857a7223c47cc10c315e9184c55135c57ca8a262669d84c51f45c28258a7a2624b82e53112f3247194e27229c6b98a23e4d48989d14e4ccc18b92f24f4a098510e26c44d1727648ce940c17226c959635244792d27e24e9d8c528e23e48c9f8ac9922a62c493a762344ed471822be4d8a38e358d3913b4f411e5c8a114e2749e94929a545450d32065dccb89d31a4f46391f11f4ec4ba2e182544d70d728e0b9505514bd07)
(br 139
(br 97
(br 116
(k 7 18 0x28e14e1d69493f25a334305391b2244b491228e988a391b5049d92d1294e44e5712242c4d912225aa096908f4c42bc23c7f1de2dc698ee40c364324c749c1acb95cc57c7583ba6a1964b9532060ae6289a9a62e44a4b70894b51f051c974fc4a4c71a62528d90326c3345e84b902236a086296e2d4342ac9812e25dca593f252588939361129c879129162388539814ec162ac94d2e22149f91b182334649272453d12725a46c5595f2724bd2b)
(br 108
(k 9 45 0x17218e14e09929c438538ba58d6129a1d43493909918e4f82910a2241451741e4c129c3a9920965a8bb13d18258c9c93b29627c830a714527014e1143a8bd1124c913584584b529a27d2717607d28ab08853248115e082588b91392060914f45897f0b621455d4d0ea59cb193949c919532962f59112b162c085893728a2ec5e97515e27c6488929656d430d098126425e4c92e5d4ae8bb0cb27c5794b2722e5350b094e6444393d29a1dc3a87b15e1325e8bb1122d45c9a6ac8ac8a393913a5cc56c97b4a4fca2a4e0aea18b08ca48c564a3a6a13a1c8b99a698829c63c8182781ab4a0f48194e0e4359830ca16cb196f25a21ccb9ad332114a682149c89875264264855845d943162122684bd15e04c9024b89f2d41fd8115b1969aab21626989d0c91445c85962432c30442ac24f46987b16a23cc08ac8b92c45513915e25ca68e209a922539130972d49f8bb0ab2f45c91b13a43c6b8af31425c69855a4e1fc818d718e4e423cbb17246ca58c885d1c62e49c9232c4264af0c90af314a594332c25d2b0b113e2e4c15041329a8aca7a162208589a650c31d391635044e4c11ae2b248c9aa622960e29ea3616289850cafa7aa284e4588ab2964c91b0e235c578854ad29)
(k 8 25 0x9a820c4b82b54723e5cc7191e1c6879621692c49d13946d3107b3144287193229a51d8d27a1392c45789ca9643c3e89cab235cb089fa623aca289f8ad13240891a3625e44c854a416c9911e1632c51f4a444d913620e4c797d09648cd085113a19c568cd0ba214b091232c50453826d390a097a4e55911b4b44693b2062bcb113919a9e81d4a716e2c4da82d0fa5f491858a82514a693216e0831c658a728f8d092f282cc98d0992e42c48f9121760bb33a4493e2645585e94e13c718af8fe2c4578b996e13e4da5260847d3111a1c65c849cb127aac97d26a6090f276214438c71ae4fc388ad13e5843f99923e29c5c91b1964d54713a314449220ea18a63432d991615148d93913d52c6089e99aa08a097227a4e45c9692c45389e84890a29c9b0b127621e4289d2b627c9f8af23e5148d8cb4c44f42ed414ac584428ac97d11a6091215e182b08a71454f4958b11724c47189b4a44c44d8c140cc9)))
(br 100
(k 9 34 0x9113d36420ca72522e450ccd23e13e47c26d5344c27a48d5715e3149792708356c21c2ad1328a31cd90d94a423c5ba3e28a2528993e19a8397622650c20d532762dd4b0d918f29c50573152176558b71362c4948c613e47c948d9102226218b72822ae515231064c42528995b28e514628b75845390732c6ca724c4cb98d2c64a4a397f07e60c26d4529619c8f97327615e4f84b14e4bc4385796e15ea188991f33444c911271fc319233bc2829e8e919a4c51b0cb43c1d44e8c52722c4668b921e5cc4d84f9b241d031410792466c9312b63347489b25e23448c57a5214b56c4bcd944c26a9198e2ae46c838cb152a383bc979232bc6590747c089365132e648c8d8c720e4ed530a095e1de9198a0ef44c4fa4e2a61728f88fa0e8185052319a3a4609612624bc4f86b2b62465d96e7583f91f28a22c428c709f5649c84699a24e408939221765891b13940c878b08a0a4e314a18c120e2c4d909796e50c5388193610a5c85388215c878cd15913e639354c4e3)
(k 9 26 0x2e49c89689ca3e55c578c516935c5c8b50d338c879621822aa305411c64c82e5316341fc5d8af0b147ca59592c25143e8eb15638c5c95223e2e49d10f2a6978c79411822b4759231c6574ac93123e5148da521624a4408cb10638c870939620a93ad2923e4ec66a7a16228e5653118a2a4a693d2842bc5652924e3ac2c52d14e28450ccb0b11dc5bd230698ca8f9d216204da8e244778569a62b66b962988890c1664309612ce21c628ac94512b162418d708625e2c4d30d74fc565430d759c515230d70f621ca28eb46c4fcaf4a44a460898962d08588d31ae3ac5b97d26a46ca29612ce264448c510e4bd7515d0cb4a4309913021ec438911323148f961087225130584419ae3ac31c6b9726844bcc12a60f6515130b15052927640d4b020d811a6758d720644cc48572a64bc169d10c15648f8948896a42a4e31132c49d9271229e9411223ac472a62c4af9913025a429c5595211e579430e32e42acc714115e6a4459693226047589f1121e4504b11412e4d309f12223c778ac8ba2b48f858a8e9882bcab48c51c9e88115656c2c5432a613e81877a461e4979ae0eb5643bcbb1a635c638ad44c24448c9f12f5649a8af35244c4c98a12e10a30829d812644f8af1412b4ac85491e30434cb10af25e988b1a269485849f15e4c4448a391e3044d49112f6644d58913112c408e26c85c9422062066591b11e2469496313531ca18778af44c505270c71c43bc638774c423c989412e447ca11412865b8b13a4bd)))
(k 9 31 0xafa8a28a55cd725a28cc78a3aee58c668a8a063ac51d3112927cb78315033bc59cab8c728e4c494a3e1450d94c50329a50c7596f10a3349c97d25231d371032524b4af0e91724d49f95b18a4f46c8d74bc18a8197717256c988bb1b24a4ab94718eac82ed5123e4bcac93d15e6acad96f28e4a46394318aa08e326e7588b256524b995f19a50cb193f2a6172579332b62921dc75a3e5bc3bc5c8c1156a28778af1d632ca195f2de2e5310ab27ea38a391e55c3350716f38c4fc77959266638a48bba6e21c838e32de28a9fa36186214b197131e2ec18687a3e2c477854c6197663cc3851d3531c5987b44c5653709f0c331c71a6208947c988bd1c61849c8a91763bcc79772b25386189f13a44c5d91b18e584b90bd98618e6c84fa621865388fa8a13e5e861976a488784f8a711250cc326e09f47ceb32c43c6b431c4dd832b6a58a71d22c42793d30c998b92de1845d8a9a725785841f4891525cc53853abe4f4718c543ca29431de2e45d91f4bc51444cbb10a5245893327e2e4658af26e4c52305798e4bc4f874a7e524538c32622e49b8cb2ad2905790723e23ea29632de3149493d1c69191b2ae51c4787798e18eafa8249cc90d923e2bcef31c9a9312c22a4628871664f43b8cb206899925043bcb10c761c59d2f2ee55c9b8eb13f35c699270c741c7189714e9d81d62bc958870a74bc748b928a31cb38bb162236779390c347c9e9231c664a522845bd57157334c095911f41c9d8d724e4b4b7)))))
(br 133
(k 8 34 0x6c84fa9e3bc2f45b85b8ef30c2ecab11f1265384b96636c27c49996a2859ac21493bc5c94f13f21c5391710a978428d928a53c4995116e63ca4ab20b92a62e4ada8a59d81332214bb86d0928f8b50c216ea88a711f58c589590b1364a48872c232cd30bd0b734c8b09f9b224c6984b96e22c27a294d316a54cbf96325e8fa9618632c6ca6e17a2dca497f2c2554a189310a564b28b52c622c9b05c9de9982dc5386110a57c5894f10e4fcd34ec1512ecef1b634c5896126e23d130b926e51810e5b92332c2ec9b0cb1a48989e98628a6099517209e94e6189aa2632452a3e11f36c29cbd21430d59061aa2584d303f986294b109d0b926c3293d29ea486985e96a2c2618b94ec32d171171966ca4e14f5144b8c504ba4e6d89daaa1b628c978b52e21f46088914e4ecbd10a276ae93d1611625285c9921a6b28294939664bcd908132d0f)
(br 160
(k 8 30 0xab18651c2625e98115d32c4e87f15e5343044f4d96342ba9faca1b6a789345c46d23065b1a48cb72f6534b09711822acc510a1f4b28a51a67588323650c9f9630b713e26c569672364fca19868b94726e15e638a314748c9384999618e5d88b9b29c89889c9d646c5b8a347c18356d812e230427ac0aba65430d7715d16e628490da1de6c875a7250c8d86cac622e9393152c31d3317b15b13227c588c33accb8979a651c27d3f0eb47c998a311b31c2e4d928616f2dc619de1d630d77034a2e93861b2a2ed2d123514a893b)
(br 139
(br 97
(k 8 24 0x12d17a0fe6c90232c4986495e1929c858d711c4478b71123bc5395d3866c43699f2aa52cde9234e411257a7e364b1029d3f5644f8711de2bc8993921427e3645889333aac84919d29c4fc8f95558c969671de18e5b877b2a5dcc104787e8d8304a71363245a8ad17a2bc8f8b11265bc7794d16e988b189f8675595844495d2965548f88fac624c5f2ce17a4d92b2e644c5b92e0890fab089f0ef29cca8a52b2112408408ca11e34c4b96215e4e52b0b09262644b8cb13e2945396e17d644208651241f4224ef14e5349e8d91260d2564538fe46c9f8b92566085389f12e98852c4f93515ebe8972a64fd773ac4e4968538bd204289130d625a308329b229a3f8578e22c4a18528969629e858b220bd31c3f8d90b12bdab0490a73ac0cc8132c1962494d4c429cb70b11362dc9687131527)
(k 9 28 0x6108988f0d64d4988b92f4c73bd39324388b92622d46394327e2866c849a1e578b98b91fc4c51f0872b43249a9321262257115d2264e82b8bd156274319960b54c4a505597a2b44e8cb20418e43cbd2465c49c8cb31410227a9897a4bc9b94727e5cc6594315a4e43194e13525e44c559d65945393125a5748d86327e48ca196218a20ca187b0c6b185ed130d931e5cc9c92d31c2bccb05ea26364eb12d21c3245c89d13e40817a4498e9183e9320e2529911352c431a4e34c2bc22cb097259443c6916a18ca18830eb34c34c5a8ab0fa26c314919d6968629962ba18124c65a9650c9193a0d32e5270a59266c4c89352ce554ad92f28625ac597165406924c269d61263e8ab16265423c5c95e43ca188312e49cc113d29c48ca50b912e1022726092d3ac34d270c11f45a8a5196ac8608cb14a28648c5aa4e2b450caf17221e64a621822bc4b4ae94b18229c939d65e85784e49328e29c939d63f8a19230af34cc712729e3246092317a29c9883fa1eb189ca3e5b834caf0852968792d1312861844e89321e286a788f24613a5b97212650c9704bc9353d3908121c58c4e4d311e5746388126257ca3a260af63c3d9910c115a968cb0cb4c44bd6110e29c3f94349cdb))
(k 9 33 0x939825789926a4c4499712a2204c094728a15e778d91374ec28aa392f2863644995327632c5197a0fe9989389a9923bcad9432a64ec6c98128e5147b13b2a632c49a962624e44096129431c5793724e32c4d8bd1b2618648c75942bc2f4ef2c618e9a8c326e5587793b26e14d2f5271b2544b289348c2049992717a5944799357417663a5a06492748c778b515a17630c9397a31423c9d31c9784392f0d22746c9312cc528d325a32d1b0204a591b1162142049d132898605392bc938b9a62648650c548c44cb505d8db0ca5749b8c744cb90db18e3bcad0c91b62ec5a8c51262625796530436c6488527e49ca69812941924dc9393144c638b51722bc328ad1b65e92b27a8f826a5ecdb18a234418c31de0dc5a94b2a64ec4389328e3ac6c91b0fe8987592747c9189d946102558649661366993f2c45b85c8c128a5948f94d2fe44ca586995e28e5e849c8995e4484f90a0b12bc6088128e2dd2f042a8e4985e89895e3e8458831461fc498850d2628388c521c24c9389d15a2d45998110e544988d312d2dca48af58413a1fcb72fe5849888f1121f4a28479263089389d10e1fcc087d1361e44294b1261c4a50b724e24e529961721f43487b31223c2f49b15a2bc27d2713a4c426c6131c2bc5c83097a4ec36d2f2ee4dc9383f92747c2948d13a13d534b10af28e7584996607d27c9789d27a6282cd3b3bc17a584ae9d66043085c93a0f4584ae93d26651458a761fc24ca30b90fe274af23e32c9396e13a2c26095d1662f4184b923e63823c7b11602f2dc9314522649cef0c626c518b385990e6d89896531c2bcc0a76bf863a3664a1e1622bc5444d93528634c1a52744c2c4598830f22ac5187d18e5143f8cb4c44c53f08724c43ca51864b82ec8788da3e28c639925649d8af10f3040e88d9622e4758649361de5b95125a2b4a7))))))))))
(br 129
(br 136
(br 113
(br 103
(br 72
(k 9 29 0x2ba4cc2c8c524e45c9283ca9e15e45c388ba5e427ccd0792544b84f93a15eb284e9020ce15e8c9563e83c8b48fa5085f94a17e3484a8c52c436cad15909d0f23e91915a2bc62996524162928bf21e51c8d95d25a474a892b0b241c2c47b14611e528a10b12f427d1908f0e2b28cb0b113e284408bd196628388439465791617e32c27cef0c60ba6990710a28423c1e52f2b434c8c85d0ea2c4af29c17422a4754912e4c45f91725a3486594a29c2c91311d10a57856a9e0ea508810bf3145e8a79252c46108983f883a3224e898fa5249590b06b49451d3114745c4c4ef2aca183e8e20c64584f91322a1849388ca2e5e8388a106651c3b91d0a241c658750f616c4b8830c249c4a98a12a2ba5589306218a4f84f8ee24a439660ce41c4387722a534a18c506a1849d0438771562fc428c222cb289d2941163d96215624e50ccb29c1c45391d2824948392f26644ca3324294ac8b383faca8994303f95a6689391334c2ccb11490ab15ab28af4bc29abd9134ec3345998a15953c0dcaf1621ec8c86693e3146585897918a89a4a12721e92981236464a196b14a8589391321628c4f85d2364bcef0391a61043e8c92661c43f91317a334790cd162314165130a58f25994d10721ec08a794b4ac1f5411062b24bca50794cd1d08f23a0e48b93308f6041fc4bad63143c8ef45499)
(br 100
(k 8 22 0x45818c18c8b1f4a093312f264214309332ac0d6319421251f44d1a28e82ac671425eca68bd44c254790ab116285312ac9a94724e1c43c91b25650c8b93114255c878a725c12f2ad132742cca30b32262f81e47d12f22e2869989f2164285f9963444580e242ada44c9894109a464bd08541c22ca315717a28c9908b29ca504b8ab1133144e8fa14c59862916534a4842a4a2263d8a110e3483445388b294338391de17449c7b20e274629620ae4d4288930fa49c429430f224e4a82a94e2748c8558c611628cbf05b11650c3c8930e221c42a8e1742ac3094a1568b83e85b10a1fc3c85322e50c3888741c44c5ac7f264cd)
(k 9 33 0x29cda87b2f4790fe6549989513e184bc88b474478850aea7253c9994a20422c6912e2742b23a86b0ce124af08b07f0d25795d24e1e48593332c2bc29ccb10a23c518812ac2f23e88513a25ca38592d21274cc348971a657a261964cd4915115e6688aa2e0c245c5795a16b29e3487522e6285288a8f217a879572661b408aa9e5ea3a518698ea13e28c7f0851a4214ab0a532c28d6b11e1961f4338d324e23c3c86944cb28778be1664e8970bd2b444c0f86d2c6564198ab0bd07612c498a70a52acd30a543ca7845a4e14a4b88795a57851812e2c87b0ae4bcab19127d130a31ac00c952ee50c1fcdb11e43c5998a0da2b40ad2ad0721e314314771fc1fc478b618a8c8568e220e458930af28c534578ae06e4383a8ab21a528938f215a8b86994e2d28599a4c8bf0d31de0a12563c90747421c6b0af18c62831a860e2b58958ef15e314a1a764345644ca4a23c0e257b020af264539512ae28c29c632164d40ea4587109e43c268390ca204308af0da6292d33412a09257a722a8bd8af12e0a43c86131a155131490f21c4598c50729984d47945c23c458711a619c568a326a13e408b3a3a146629131de25d310cd0f245c4085b0d32ac5f88f1660b64389716919a45893aae20e2644787b2ae6284786d3bc21c9388f2861b50b2622d650c9693311645c98a1e348478cd2724cc4e8af14634c3094a5881672651d13a518b1116214538ab15a25c2a8559962324cc4b8a32d21fc49d0f10f50c988a188ca62a5843c7f4bc2641c8870fe20d4f2bc4645188515a5a43d89311d32d130b110a28ca1931087474790a312e50c479313bcd1)))
(br 109
(k 9 27 0x2ec2f44bcc116222c4d87117621ca48ae35a4e284589811765a451860a6214ecfa6e25ea785ea321964b95e266649570af10a1c45197313a17a658fe16516229c4ea9e4ec5e92f45c4cc32d4f14f0ee21d372322f464a2616262849c4bc612443185792a45c3f93528622e4bc16865022204229150924e4bd13524c2ac4893a1e44b845d2709218c9a91923a2f49c9572762bca707908b292184938452343195a116274c50ad1c42349991715a4d49c8712c4bf08b9432fc5389b232284a48990a72bc8f14113212718c478cb0b11325790b0fe2eca710224e608938d2464132bf9920ab49c871066683e89994f1461ed3730e192bb89709122c8e84894e204568cd136534438a11324f82bcad17e62cb38578d61ec4087912629e4d9190c14742bc3e9463144f8c911933418a4d96215e5091712524e9789991923c18c4943ca6e23cb592f2ba0f2b394f2ae0ea2483f0c153460ca6a4e0c6668938a224e2c83c97a2ba8c85e9920fa1823491917e3146489125c11e4d85697e8ba62878438608aa95a9391907f45c6294b21e21e5887708790e8e9430c91322c49f0ab28c44d2f064a4e5384b91e24e11e8997a23a304538a108749c28d2f11e2c4bb09718a45ca098304f90e5d95709e28c538b124e2f53b22a2965ccb498d24a454b396b2f21368795713560cca88b22611ea691912f52416c4fa862ca29e9691545c13e5584315a1c4938370c613c234830b645cc1a7616511aa791524a26c6289925e45c2ec7723243d3733507)
(br 100
(br 119
(k 8 30 0x69d6728e4392f2aaba88b2d6604bb9631a29797b2f246cad88311651c75a9e1ac3c94b0973124942d99b2960871743d9472ac0d92f0629d8bd8ee0872acb5875a5e2f43c95b4e431854d2726c3ac4b92612f2ad0b18a06749cb109712a868608d913a22c858930a52644d8b121e52ca713b14a4bc9689128e24a53cab13a58c628b126e22c9f05889b1ec7589d8e22153110d2722825ac589250f653c9796627c45859a160fe4bc2f4d904a1342549116225cab1731566285390626287a3a27212521c1f90a0c425c9921a07e4f8d144c27c1ec558eb0fe1a49b94124a44c68a5e20c4b86896218c4d97607d10a598830971222149f0710b6ad8a08c625e18cbb13a2c41f452857226308599820fa304ab11629cbf)
(k 9 32 0x5594b14610e45d432a25d4ae91b29652443d3524a4cc95887a6e4bcc110f32c528438a52f4334bb1561fc9c90d2aa156306978d10c655453c792721564a8870438f65d9430c145c29e27962216878b2b2a25e45c3f90f32c21cbd49c07b4349593126e28ca894312697a76538aba260972ec558a70a622e9795121650c32d4b16217a3d8a321a4f82263e93e2643b848a7642c4987f24e1ec8e8a31626282345894e04f26e439765ec1eca5a8613b21e264929434747592e14a2f810e5da5e32d2723222e24c9b0a79171625049293926e25c8727617c5d87b24e31821d2f21e3f8c50668cb0f6104489331065fc4c87722e4342e8fe28c29c970c62544d83f1621ac8c8c52ac29e4dccd23261c1fc950f250c3388d13619a4884f18a1c4528bd08d156898b110613a6584c8264cd2ea4ec27aba114358bd2ee0fcc387111a294aa94316232ceb0bb1564b88c91d13613c3888d0f2364429772a62946694325e2c462a961d6878628359d621c529464fa0e09f4d48e8cd1710a53ac5d9551a253cc1a5e24e9b88790e2165589b2825349d96b2cc10a244218cd0f24d41b9434bc10a5d94a13727c3a8a52542d8b10bb2744ec9292e14a31838843a5e8784b8a508612caa85b292254a98bd13a18d270851fc4186685328c2f48b0592ba0faa989f14652c2151904a18c1f96b2824d4ab0b33040a51f52f12e25e429260cd24c558670fe2944f94e156474899710e25eca189b97a46421d2721e22c3199614a32c5552702e05b13ac187f1b29a81f99a26a4e493a5e07e6291b13350c50d1545cbf))
(br 94
(br 133
(k 6 17 0x5543c588ce474439472ce46c3bca525a06c93e284609d6978598ab1961fc459221b24d851d1d4ac52c51a324dc9388f)
(br 108
(k 8 27 0x498a088f12f29c5297f18a9c93311608f1ecbb16620c3bd3b04394e9393713924e5598f0eb20e8b8474872263acbf12211645c4796324e44cba88a9572c663487266464b895114e4e4a38a19314d4a68a694a2e89c844c8b88b1664dd3921c21c838bf3ac2ce53a4e0fa188928899de4882e94a0d85345d0931667591d10e8790e2fc4c94b23650c9590726e10e8988307e12c45841c9124c4ed5b21e26a8b83a87d1351e4a51351de49d310871562b48793522e29d1526626e1e45693318a2645889122628c8387151c0f2538b12865343892f0ce2fceb53c1de9d9270fe45c9987b1762ac3bd075ec14f51c8728643cc89330621ac21c9326c0fa838418671514ec3f9d612f3bc3f8d327223c8c94f21c3ac83a1e4cc23a6988f51c5d88b1560791f4a712f45c4bc779174dc3bc9b07d2949f)
(k 9 25 0xeb27c27c914541d629d1521c2451305194ea8821ca116421d8d10f12226c899472a220c699411160e4930a393e8c8234779429d843a4e09141c9b94f266494165b51020e48a8a72ac4bc4658d22a8b822a518911165093731a49c9d917226272244756841221e42855111628c1e51309341d5922e4d443c778a746429ca791726a24c979d62341468cb421de43c9289122e4d8a88564ef0f243a721de8a98223215626c519822344bc531394cc464390522324584508326e0cca701c8b31f45394d24c4f8712bc41c538c21de27cc509c94e272146838d324e44c870a7544a083895e142998458bb18228c4995d26620c478ef14e4c49b0820aa149251225888392f04f98a5190f1d649c6588f1661a68b84787d14a5385889f2bc5ec184af09b29c4792b1de27da90a5a5e4f9432b24e49987f0f65cceb0ef21c8d92b18a20c698a194f43c9b89b22e23d1513914727c8997b19614e49d4f09f5cc418a7a6e15327ca793725687aa212b3bc8787911e5f49b93520e45caea3225e4dc959431421ec2445796224ed089320e13e8a8578c23142bc4194645c8ca764c81569888310e2c4911314642451323a25e1fc71119204568eb14a1265783e89b95651856d176242c48b2720f2248450c229cbf)))
(k 9 36 0x19a27649c978670d629e6691d3044b8c504682bd4923c3d8579822cc344bb1a61a24d8cd0cd29cab12f11e11e778a314229c969952b233492838a9e2cc11ea79824380f636a721765689d11a3344087225c11610e2bd491022744915a5f85792615610e3a88b18224c1b4ad06417e5da2e0ea5345f94f0c63346993b21a1a2838a10a421d0f0ef136474688a118a34c4ea16244a39822443285b26e26ca18951421c45687b21e24c8592f0a64ec4b84d88b2cc4e8599a61365d8478af3343344b8bb0c541c578c224a43c6996512618a22c4e9565f8668af4cc23c2b29397e8b8d211613145c7587b20e25c1a86b11a6084b0d21365d8b31a62fc44c9c8608bf4ec8b90e0f621c45c930ee1c45d8b33342345d883a862444d8ef17e24c8f09391e21e598970d13bc9d8d342c790ef0ce15e469570b620c2bceb0af2442aca708f15e438668a743c21ca30e211e182578a321e29c9b05b2962448792b2a23049314f4d426c60a8611e8b83d83590e45c4894314e6986085392223c9711d21e19a518d342c34cc50d32724aca781f2d66046883f10b3ac4983d9563149b89b2cc99117116594979511174cc2ad250ef53c4c8569461d6388779a211e8385fa6a0ef2fc3511750c2445fa1a25e184498ab13222c6888f1765985f91743c24e608632ca644468d12724d4208b329c43d0b12f13949c2e8ad34c4c49b8b321e4348d91326650c5d90713124c9b364b116332c13312e2ac4c98a4c48595721e4bc1949116945c3c8d910e23a5f8eb08b18a34c1ed0f09928ca890b0a62bccd07910e41c2849912219c479391b25388589d9de29c99966589191964f814325c698910921ec3087745c2e92731241cbc8870d34e42ec8b1b23bc184b30ad29c45c5391e10e1b2539a20d9344a32c427c5195e1f42c91913232ca5)))))
(br 134
(br 103
(br 108
(k 8 25 0x17e0c34fd1328e18628d5120e55ca783ea720f67783e8ef2644fd0b0951468c88593123257cd112f16616a5196515649444d510f22fc2ca3a1862324e94e18644cb68d309749c2c87908a5442e8852ec44c5990b11e2fc538d32c442c938b153453c518f6c89465843b96618c4085898623c458cb08f1022142888b1963f83489da4a4749c9332d42c50b1335b42649f09529c2c461925116214bb028b36988349260fe5f91935c42c4e4d113225e44cb317e2748ca86102254b492f1264e4654a6a3a44c2e8618d22aca8885154274c9)
(br 100
(k 8 26 0x295271061ec49d1d2f236c5598317e18cbb1162264e84e94e25e598539622642644ecd128c59c4c817c252544e9751b68c8899251422cc5888b1a423a5d8723141070a14cd6724e4199f07727ca398325e2263e83f87d27428c629260e24c84ea3214e6d8972bc12741c8988b294ef0cb14612a1f51d42c2263d8ab15e0e239ca31692849f84aaf214658857a8e0646c4311331e41ec4989d1841b44587913a2fc968b149c1c4a51311741fc308a7264cd)
(br 104
(k 6 23 0x27533274c32d21ec368b20b22a93b0594742fc851762cc294af13b1c48988c889ad24c810249d312744909d0e40eaac9421842145f8a31422eca18af4e4464bc89d2d40e25788b13230c859812c417479)
(br 88
(k 8 24 0x838538a50831164cc5592741d390f619419ca1a9215e1483d87215e8982d4792720ce4a8a713e6b8124a31ae968458b5146294598ef2a2494858395645e422d5914e544a78a33342d412a528699162ad3912e35d2b0950e212a9c9860a51fc538ef2260eaac88121653c194838cd1a4294710f218a96866b0a0ce1e43895124a30c96851a722d45286535c8f08f0d64aca498a2843c83933629c85861334208b30c544c41c898d227219c7117d2be39d430e72464fc1c8a715630caf09715e0f2518cd35c186075730b36144594320e53cef0c516a9693211e274618b514e22cbf)
(k 9 31 0x1655e45351d0b3a9a5292f095504475b106925ea48bc86213344d512642a96d2620b317b2749914e1a4188611135e46988b16a3e9810c30d2284989430ef2943886b91634d6916918a6d8bb028e509323f83f96a4c4255491510e45a4630a136cb28618712742a8a49133146985d2bc51d89044cb312a1325584d0b334c2bccb03912f294bb284628629ae18a618348991ae1c444ca512a134b507704f44c83af214a2e85d9b69c842cb513a30c3e8a5464030af2085265692ac988c3314318d308313a1d43495d2625043e8fe1b44b43a89513a248464358fe114349231a620c9895e1562bc6b88ca0e126618d35245280f4618c526471312292598bb3026685e46295614a41cae9432ee20c6bad229c6d8509962d4c096d0aa4c45d9890d24082d4af09d4bc27451d5131a898529021025d85d09a30c2d5790a213ab281949916a16cab86d0ea154c50af36c3151904915e464a488311e144528311862ec599813340b629cc511e5345085095e1321449d0c315e23c2e98d44c20e24c3389711620c778a711e36c4a9132621540c981196559022ec528b218a2942644b98d10b2d49c88f116334a10992743156511312a464578b514a334089862ca6d8311025e4c08d2ac8959864bc9195f2ae2544190714253c6b8558a7334284cb1ce50c1d4b516623250c658b32942741ec752bc35c61a764c84749906744cb69314cc2b229a3f932132778629860942685225e4ec73a1606e3185505095e44c208a512e1325a8cb1ae1642a96519a13a618bb04a134164c53025b4988491c42d23bca19071061949914e5b41c4cb29e604988630aa2ec2690251813b534899324749c8a72da5a49694a51ca48529964c4318d30aa0943e850872134669651763c8bf)))))
(br 115
(br 133
(k 7 26 0x29e598b54dcb691d09156d273526148c9472965044dcd114659ca18a18a31f4474bb0b111e1a42cc9912a2445a94928e27cb38d93ac324a50d123a538a489516a504d704293218c348710f22043f8911922b248c2652d306588a507b2ac8d84f94611b26c6babe66829cc519219c598d10a71fc5d8d74ac35cef)
(br 108
(k 9 24 0x52d2b2aa4dca794325e2862ad310f2324264af98332a35c3c8a5a725351d1370c18fe4ca4e1622fcd107b24e4e86187b2364bcc193905b474aa8c92868985f8d114e7584c54326e2629792328c3144a89d1621225f96613a3e8458c30bf35c3e8eb2ec5a82d445b061865189391e29a264c50b13245449d13e2e2538318b20b15b4d10b51d4af82c56d2a21644984d88f13253cc51d63bc5d95618a8ca8e26e132938a6a864fc538628b29296689932534a59672b21444087f11312a618a7ae22344e8790499ae23c7796216a1d48e88110a1f4619710a25d91913111e518a194f2fe688a78d12322c44a92529c2c4688a71921de5d8a318c6444c82898a4f84793916224c8c8390b362c7791b2561fd5f56c2fc4e4d48952aa564a8a4e29c3e9191474746cca307d16669c5b4a3a4e8989ca962ae1d6a588529e236a687d14e30c688a7a322d23f8a6a8e27c1c4534c549c49c6327e9889f858a0e264a591349430c3146bb56344314150b21f41564889b10a2ec6b8a315c5d45594e1864c861833932bb9074dd79)
(br 163
(k 8 31 0x1461924c9511de284ab20e4dc778a323648c648a7256286988248e22a2508d10752621169391b4e4b115b23650d710c34bc4e5130ef1e430c8104c8ae99255c3a84c9565897123a554a891a1561d48506693228429cc925412252429c792c4d70a709930cbd9572be14e64879146528a082c54930c2c5512324e80e44c87b60c4086939657cb89430f21d46b91d2d45244dc1d49b27e4bca18ef3249583c9ae2ac8c95910a204bb07d0519864c9271de44c478d70e21e4688b52be2882bcc90359622bc479863acab8d70a22ac30c910d12643c9695341a424ca48bb96a4c92d2622143889d13e1d42bc5a97110a475392d213216cab956122128a794250c12d2c57915e6545654912f4749593129c0e24c949144156bc90212f149654993964b4af93929a2bc3a8d70e22c853c6191d2464e493866ac62746b9322bd190a70c32bcc91592ecc5)
(k 9 32 0xa309299a19a9389324644c4686695e4ac1327785f19a1329f8af0f61564798627e598132618bb2c4cc98112a6244989d1c42c4a50cd28436c5923aa886dad21b6408488bb19a25c4588f12a2143e8b30f627c498a50a25a42c88135c349191590c32261867788f0a727c6b87f0c3334990c336c9781d4694b46686929a654a18970cd6449589fb5205d1fc32ab24bc9920e4e43696229a4ac9d0db1365082444eaa229ab4859142388928588ea1648c95e1620c324435d1d0c333430c9b09753ca689f2644e8af0e2b28082a88952564c9190c312f0be4888f29c989251b619a6b848a9a1c4348751443bc588cd0b35ccb592f1b65948dabe08c8a24885913a27c508692be408bb041c9911e24ca591d236524cd18644c2652b25e4b49884da720942b24c9622bc368692acc50f21860e226c1623198650c9f95d20e20e1fc3c8cd162928a687b5044f89d56c3e8a712d264519921861ec478af1ae23a2c5390991d42a862872204389890c6284538a30f25a824d51282294619710a22ec6492514e2d43c8a31565f8d1))))
(br 109
(k 9 29 0x13e0a723cb12762ac518c190753cc5196306618af0479625f8628e20a89222c45f94e1325a46b87d11e3ad0719a1a45190217e0c52642f8bf1ac8c8a330426450cb10c541c698cb1073347f0af1511fd5f035cab98aa48692722b87912708d2465f9433a41d4c9061a7649820e6299a5082fc919131961f461859126a889b94e1fc5793a0b49c8bf3025242c8850ba1d44688f2d2154ac8a70af11e44c9b9421f4628cd059092608810c11028caa21e46497614e41d2f16a09d19213e608b132a3a4bf07f0ab2a65792f2461825f8e919693832ca71464e45d8c331428249cbf4ec196939372264c889a9a0ca9623a47597e44c8f0cd1321448c88d16a136608cb1772ec664128c11362045883b1764b43398a1771d4bf14f2ee3185fa766b82c49389935ea797713727c4e9131961fcb594314f59c9d98f1564bca5b4e32e5349391317e1449d8c92d618c49c9d2861ec574cb13b154508ab1134bc57abe2ae0b69787113a19ca689913611935c4e94d16a50d5f15652c934cc4dc11e60877116144628a494e24c23cbb0be19a3f83f9866b8d31062669689b92e14e6594b25e50d0b)
(br 97
(k 9 28 0xd30c61191ac9d89d8ab246554af12e4fc364533462cc29cd11365342bd2b0af32c19c2accb11e4f84cc6589759c299a327248caa8b30c697899a2693831ae25cc1b2538a311624c6487725e4cc29c294a89a71925dc3653f60ca485aa5e31893b2a26e364e913312d25e4ec91a4e29cb119705329c9706b146b391a9798a26c3e85d36217c5794912a14e668a511618a294a308b32427c648ee0d919ca09532764741b8af0ba22c3b8a73443148f0a73a423c3153724e588214c51a22443e8ae558648b2828a66204ac9554dc4b86313327225c339592a2584ae9553643146c91e13a688999d2b897e1a615c689230af4dca69731774ac8982bd3f60c4d8cb2361fc47ab618a27644caaa4e14e4dd2b29a5cd4701eca7136344b593f05b14c2bce907761c27c4f07f46c2bc670d123c4b8ac8538ae51c4d85b1d658899a2613b2ac5989f0a62bc9c9472269792349c499732645fc51c47932216314b509311e5d8b308f1364b4b10c528c29a2648f15c4dd7717e4ec2e660c9d9395449585125a24cc49692c229c196a8a2634c44cb50d9654264cb92b2c24b49c9691b22ec5393b3143145d9511b229a6592a1328c89d97e9f83f88f18a14a8985f946b885a8a33060b623c59a7e27e5d85f2e24ec9989314e4ac859193043a42d44eca336496862a262765f93e6b83193f0938c14dc2652327204e8e92d0a227c52aa20ca34e28c773144dd711370593146095618a9d85449b24c1514dd732743144d9772ce28ca709298a28c8e931226325610c1464978b38b3b061f4969190b124ea885893a15653826cb165418c8b18317c29ceb151232288b9a9a32e498748b9a5eb88538bb1d66ec5a9134ec4bc98ac232a132ac8912da52c988c92c24e4545711235340eea5a7624c9698aa38b889f93227e9b94b14e12a96847afe5ac0a75651928c4ed1d0b3a5ab089ba4a5dc31651cbb9631dc4992d4bd0b0b12fcef)
(k 9 30 0xb39d63044ec0453055141c6988398a2765d857a4611a4e413e998cd0cd5249916624e5a87104c93e628af9230fe1c47915134cc48e90b514e4eca788f3640c24a82793625c479392ec0c55244ca662ec748d91a629c9335c2cc27c9d84189e5043887715b644959670f61fc498a698a26e6984c99a132968e935c2cd3f1a22ad0b0628990a4871262534c4a464d8479760c6a088f19a4c86b3123645d9390b64c44e46327627c930cd1d40cd146544938b55e4629329684c94e3a4d70cd12d3046c995256474a194d0933145a9392b215e3d94b26e29d0711634455a8e28e29ca084796a1e47486b9761666c88ea160910f69d98211e3a4928a7216364ab060a4a22c5385596a1d44f94726c24a5d98124e44cac91d0d2176698a890b24434d0714e3183049189f35c44d1d1161ae4d94715641c544af16a4c8a88609b222c298a70f6182c29432761761466b8e91421c54f0c156c5990721624c8e9d6779620d309e25c9c9622668385f13e204ac89514223c578a71223ac3486b8af334b48592321f4688992942c52f13732c1ec29ccb1562324cc15e89a5e1164652751caf84bcaf31429c5593614f2ecaf9132ca4cc4cd2718c50ca30bb48c2ec9309b07b2bcb10539966c877a1622629455852cef42c5789b12748c2545898a4bc99966334c932eaf88b0a650c969413621143c96b0750d92acef2e2036bb8afaca2ae23c3aa4613e3bc559430d94dc4b97714e3188514609f2a22acef11a594688b52663350709f0af2ca559962a2528759230fa3349b97114a32cbb1a613e19c3091b2ae1d427c8f35c13e2ac57cef0fe2763c8d32c4428a32e2a98998a21ae34cc50451a63bc930cb4bcbf)))))
(br 141
(br 133
(k 7 21 0xa0a3a5242cd2317651c9a8a7a6e1d26988f13626e6584ed3730c8c8cd0588fe574a98a527626ce95fc584ef10e15d5051903e97a4654f14f61466821cc7a6e6d8cf35c2926b94126a594c894719629e3f94b2be23c9f8cf23a335430688bb4dc594cd2c6474e70a7a7662cbf8a314e50ca595b28e23c698db19a30c9a873a3249850cd723a49ca58db19a2c467a5a1de4dd2f)
(br 138
(k 9 29 0x18747426e73ac656c30ca493711e48d5728e2fe2fc8e9672d64b4679ae5e435d5d1a219a8b89b89b8c32ba6257f26c30c8e9a62c635cabaee54c4753f1230994755f1635045249a95f4ec36c4991d2be33c4dcbf50c2844ad632763244ed491374fcc48d32beaa8524b58d926e21c9c96525e2344da56324588b69ae25aa195d2825549da9e18a0a26487715a1c4478971022c43a8c11421a4284cd053a6a524cb9572b62cc9b85d1650fe6188f244b389b9391872356d0bf34c5dd430bf3444d83c9b633cb68691425549d8451a221569352364cc9910d9276618c50fa1869c86d9761b2698cd45c0be5386c97e1823a860a3a59c524cd14923c5952b1655b4688c90a70be28d3914217e3149b09133ce714309133d4f04785d8ea8b97119e0ea5e8ad0db17c33c9ca7633450c365173041469c94209b2c473ace2ca33d4f35d310d70bf0933522f8951313145598648c598cb13a22e4d8c906494e1ae58a861ae4d48714217e48c9fa7606194e4899a57c186628d92be50c5089d1f49594f13b264e904399e2ae4dc628972cc499671ce2eca994b1394bc1f53113a19e558589a614e5f8e918225e4c429d670d2264749221ae2f88e8a11d25b4ca9792c2574aa92b292264988509ce4d82c49b344ef)
(br 163
(k 8 29 0x3344d4673151929e2b46888cb0a186b088f11949d132824b45388999a0c3314669754accf0cd674aa8b533c5a4a517a5044a87911626c438bb14e4b46688f182142a793908f364d712723a334b188f2724ed490679ae254358c91a2524a78cb272474aa94113623c9692b09749c53a8614e25c51ace2be30c468c513621cce89324e2da958d3292588aea4611e554a68b12c64b49a9852863353701f4c32922c4aa847a5a614a19ae274628cd1263245595f3a429e67a5e15b1134648e92f2ce50c5d8a74e4a083fa9a554a48aa9772da9b89b9132aa59d5f1670e253428c412be5e467889b0a50c244cd11d52444c67a32b285549ba264e4959492d4474af9274fc4dd2339c18f4dcd719a24c9f94b2be2ac9386b98634d17)
(br 173
(k 9 31 0x162524e70e729c4e853ac6474898a11461ce1464c91335c4fcb30b134c2fc93074a6e8b82647394e6494d0e757c11e4fcc332c1ec2f47d0b324cef0b3132304518369626688ba9e18655c9f8b5142574969352c6989552560c92fcc190e5c4a185fb221923345892d2aa50d7f39c30ce905f9271862d4e74dc49cb891e5dc0c955c9b8b5142344b68b11d435c8723a58c6192d2ee18d2329a16234c8eabe53c24c5f86ba4e3a4af91d3bc4fc9192b2a650c8c8c50ea2846494f2be24cbd09f94135a32c9695f5a4a192719a8b8c795f44cbb16b08f21c4d5192824ac989432fe10eca86188e90e9f88e91326a4c89c91d54c264aa9351372fd270e713f11e6182489329c458c61ae49c5388329617e9b9770f623c7797a53c2fc59cbc9895542fd3923a9184749c9ce49c658d357c4d48e89a898a821625a8439ae4dc2756d24e5f94f1a22645e8b31a632c7509ba6a322a19412da57ca7a2e1de2ec53d2329657c6991719630d4d36448c26a5d88b2fc658a702497e6b822cb122e6289a94214d55c5acb9a4e9582929aa62518be949246504969170c5244cd30229250435d5758c1b22c52731e1fcbf9970ee23c918cb18c0c94c53552c166b590e26a49d7713924eb68a494d0c5324bc8d92d24e4a59712fa296bb98f14b5b4c494153c192b295d1324e43597d30662460d4914939c5253f0f65044fd35464256bb8cb12b2fd5f0a71865f4b497f31626449d1928252cc096d23a63c919772be6981ec5fa623228ba860d332e26a938d716616aafa7e3445192d29e53430d6b28612630c9a9ce24e3da2632217e988b5a9e29ebf94324657c29e9c8a721c96963096a868985889525a2fc3e94349c324589130a5226ae92d14335c690a328653c58869a2629e5092216247449d835dc55cc18bba5aa584b84c51d60c9396b1ce1626b94b16653d3f3bccf)
(br 94
(k 0 0 0x0)
(br 178
(k 9 28 0x10e1ec912fa334334931921d4428bb1621223688b0c31322c4a305714a17e294910be2261e4870fa1d4b50691324e85a9311624785884794a1444296113a1f4490b112a4e44c8ab0991243b95f0991642fccb1312da17e2b5272268c88c8fa2622944c52b3244fc31aa4a4e2264c95f23c1f49389fa92978b4a2e3f82448c8459622fc7f0fa0c2568cd2045382b53112d2865897f31a28cb48bc9695dc4fd350795b44aca78a32d221c6196b2964d54903c9624087711357c2d45394929630c286a7a4e8c8245314bc2c51718c4649194b27262c44c9917750c9791734c98a2e45cb129c5588129650ccc84c92e44c30ce917955c29d192d21369184ace92d21865893923235cbf2be53c26435c4ba2e49caf82aa9894b2728b92730c1d5130a74648e86ba9a334559b617e45c9d0911864989786197e32ca695f3243a4bb0bf28c14e48897932464264c32260d24ac4ac992c42645248c98631a489990fa5a8a499a45ccf0d70b12fc958a71762acc103e8a4a3a9583ea6e2fc1f51914d55c4796d2622ae6086d1433342c48c8b524430c9d1791c42fc5a9021861f4c90bf2ec26d1739cc50ab9862644bd2b19618c6994b0a35344fc93aaa1ae3d8619360cb2fcc910e57c5b54f05f9868c86b95f0c32ad1309b97e4e4528d70bf45ca09351a6534af94f15a2884e46490e654ab9612821ae3185fa621ec4c87515345c9594f2be3e98514f50c30c8b94f24c256a094d2be464658a314e50c8994b1574bc5d4489410b1644978a710e52c89a9e6789f9430bf35cba9532aa2728c8a326a4bca58b6ace14e8e89b8a095618cca8cf27e4e45c55518f534535434c430cab95509b2d4ca9430c33146495f19e898a99632be52ca69850832b51739cd9)
(k 7 24 0xef28cd29714c42d5131862646295f2ce2be9c96310e2be50c5cd4b26258d352c249c52c89996061a7e8997132a244539412ae2be93aaa1352beaa8ab30a4ed371371414756d089a864c59115548c2621de648bb17e624a18914746292733a5f46594b2323a4899372da5854f17532259c6b89b26a314af8cb1a61ae61867b0a554a18989272864d4e709352d4d)))))))
(br 155
(br 85
(br 115
(k 9 28 0xb12bc428309422b42d4c114617e4583a8b218a3f89d0c129c3144ccc13644c45393322a688508d114f3147d0c11b28c8a7976162a886c8a30fa22ca89631362044e8b316a2626894a1464389909b0d92fc5a88b0ad2c42446c9822ec2eca50b5142438588873443da4e13345c304b50c52644893523226a2d4d910e2945947d0611324e86c85aa8e68a260c52145b4535332345f86d15a1f4538a51a24b4214468365132642949115a28c5786c8bf27451d631822923142056d2c4234a58bf6ec4fc8ba6a27e39eb9a4e10a25e4c8a4ab258c609674ac4d4b6a2ab29b20fc568a729621c518bf1a2304b192f03f26c578629621364ac358873261ecb99bb49c364a891930229abca4a29aa388ca5a1b28a8538d94d428e2fcb13bc5d0c127e4cc9383f1362bc5696a0fe3bc9f8af2ec60cb392717651c99af66184a8bb1623145689142c25a0fa9a9255a45385883e94236230971302204bc92525a29248a2a13353492ab224a93853ca122a275510c113a1f440856922b288a9a211e4d85652b22e5a457893abe6040fa51d4930245d6525e2f2968bc93645457c93a8225e4b4a70c51595a4c692f2f653456981136505251460b22545688f0af1ac49d53136284a492d22aa893213f4b4125544990da58cb887d13a4c4a398a524a08a32fa1d45d9354641dc358429364fc3f8a342ccd)
(br 133
(k 6 26 0x3588b27cc99466199f12213c438b31361fc8a93f12523c9198b15749caf84aafe6143d8670b534c1a26199a25c6586693b1764bd4f)
(br 109
(k 7 19 0x2b4a7335070ce274334b11272445a85386693e9985f8990ce2ca99a261135444892e23208b41d1323c2745d8539223353106709b4c4af14606b54489a5e20e29d3b08388711ea893116a4cd4d06588f14e9989720e4bc4393b45c0a74d4609174c4318bb2c61229795f2a2314438991a625e668a314941d15)
(k 9 38 0x5d8494689650fe0fe9994132c438c112f4c45d8a52c62829d992272698779b229c32527096a264ec22a579de2b4939510a12f46485797615e264778d61326085a89925c6c8a70d32445648f2665884ecef0ef544b307791707d55d3112349c628bb14a5649d9132fc20e4b4d3179282345651825442d92712253c978bb2ae28c478b32662fccd13927e5fc29c9faa627ea584ea9a2da4389a89a9490dc428a511e468630d9125310d226c91939192464b3951116564234478ac9b24d48c89b12211a8a8c915a29c4e86a53118c268a51314fd6508d1b2464d1048a2a504c09514949686284a5f83f8bf0ae48c12829c910ae1a44a8990dcd186c90e22c3689d16a3343d8a32c429c970454bf27ec18910d3564959191323449989f2461973148aa2e57819c3b8ad45cbb0314b6aca1b2978bb2828b8cb16160ca495135e55d63032e17c9792b26a3f97e27d6529a25c5d92d44c0a8a5e54c31856a6a8a8d12ce584ac9412564b4929192465f9174ec31431533059364df86c90e32ca88b106729c4f89b13148d790749b10851f4488bd4542b88713a2c4a69592764b4ef0a894b13ad38b52ca4ac9187f03b97ecd8cb27e13b19c2b98125632cb98872463349f9634542966c99b23c604ac97929a4e48996529623c9f92d33658c9195313215c7793e08519c91a6625c1364894e1f84ecef22e15a22a9797627c9a8a71b260812f65ca58ee58452d1930257897ab22b2176969de2f6338a717f13132ccf89b66c1dea88cd0589dedf99313e1acd799b13632c6c8a758c3bd2b0579de454bf89714e27c33a7615e4cc9a8ad44d471a713327e2d44b8b134e63c9d8af1decd97b10e14e1a25797616221c898ce3362fc9d9b248c958cb49cc3))))
(br 43
(br 115
(k 9 27 0x51c511b22ec5959722a1c4319861866b95f0c261417e67cafada4553306c936458bc93332e4c8bda0e2465ecb49391ae4cc8a8d928629a83a2e1622daaca821863647794115e9a8af98f2fe1e48594314236477a4a1769786684d8af1765545f887142ac8b32be4bc1f46c8e2958959792d4364999a20aa3245a8c50af5ec2fc3b17152c998d9256204688c109b1472bcbb15b1922d4af8bb2962043395722c29c6ba6a1165282a8c92922d2a39571493142ec710335e428d3507e66845c3a8872bc4b0d92cc26ca89b60be13c47a1616235cac94b25e55c4388b3bd4f08b9553142d5352da48c1d44e46498a5043181e51745426cd9116b285f9151442da4d94351c694518b313636d4f0a5ae2d48a784da8e3643b9791664d4d4a9a1762c43b83b98608526c528b32fcef0539363bc5a8b31b250cd106d91a1dc9f87f4cd3108b16a1d4508c914a214608479432be4ac2c46b2cc2565895e1623f8a193a15e3d97b0c14cc11a4d8772861443d9762563c85d8c32f62d43f90e34410e5da160b3564294bb10e35cd913f36d2708b18615e939311b6296609551ae3645e4b31652a25f92f1330b130c978d11512cd2d0d94d43642c4c545d13)
(br 109
(k 8 23 0x28cb143d3327644c06926cb12c24d4d710e4bc5446b8bb08114e4d95510e34c9a97e0d72d45651724a32c3a4c30f621e518bd0e9122538390811645343aa722ec29cc93142ca8992711730c438790d21949d92e09f93611ebda6249c535130bf2ec2c52d14f65c49cac9434946195106488d32e5885f122389351a64bc4b95e0c93143c8690fa3043149111744c9d8bd16a8384d8753065f84db2e4946293509b30d3117129ca089897a21c35c65cc328255c5185f21e9d8495314bc52cb4a2e21e45ccd0e9186b088b8bf17735d8505399a495070a31ae29d3945449c26cd717a50c9c8cb0bb1ac5a88b13329c4f88727629a5ed172aa34c9a92f20e25c494c528429c2043d96a1ae5d8a317a19631466ac211e35cc30a732443c970ee4bd0b)
(br 97
(k 9 30 0x254538791d232c2648f2da4c42f54b03bab2b88a30caa4e4385e92e13625a4aca98caaca4c45e8d9564a3a1e0a53bc859de5549b26a4cc8a877a5a2f4294510ef19c2b2cbb0233ebb85a8be24eb68a31965fc4b90f60c1361dd9528e5b4919832e24c43f99a35219c4f8c52661de958bb1b214466a9a07793e51ca586721ecb9151b228c4b87b4ec0b164c772ca48ca389d22a4b41f86719628c4ad7f2662668795e2624fc878970951fcd48d310e1e4314cd0b23a457865a6a4ed1704da2e8986a4478c12924b4458850fa1749b3763363d84d9961362993b08f21c2f826cb118a7786c9461463c89f1d244cd70b30e91a62964cd3f09935cab8610f621645c8f29c4584f97628c35cb51171c445c4d92e14e1c42f0a727e2f8a99171fc0fc4cc9922a5781eca7324314859572d277827c1fccb27e4acd712d4ec4c4af19227e4b52715b22eac8bd99a2f6778a35dc4c46689f0a310b1e44a8cd2f64549d09f3145a8a589536428e578b521d0f060d2729c6b833a76454bb9312d23bc5e85397621e518e92263348158449c858710ee2169f8a51161fc5887d08714e2bc8f1de2168a8778af2ec4b8b6a2e24a51913166688a5892a76276ad9510c54b491843a561222142e85110e3351509aa7618c2587f136294a30e91151466c8b10f25e83c8b11b266c1d8cd0b218c9186baa21b24d87f23c2b26c9960bd5b4a88d70a213aad8cb25648d330d92a24cc958cb44c136478cb45cbf)
(k 9 27 0x53c9393b1662bc44cd71132b6454bb14613632c898698a31026297e14a3646b9d219651ca70a513151c579154bc45533045cd73146086bada1e427e23cd722a5e8249a211e5d94b0a0ada4ecbf12b20e146919d21764eca394a176244528a30ee23c689b217e3bc92ab206b9368b8b52921a6cb84f8ee1363d88ba4629c3bcd11469888b89f1461e45292b17699826cd31ae4ac41c77a4621c538d126693826cd718351c9584ca7643c688a70672bcbf848c9b0f23a49da2e06e27c9d8bb14cab95929641d4f0d11ae49cab94b25628ca993b2a21a6bc94f2668984d8872925d4b687920e50cb293525a45c8989711327c538a322c0d948c9691535c24e4c93e44c9993114a22c688a70f65982bd152269796222e11525a314ba9964ccb29670d622ca5a62131136658bb14ea392717b24eaf82bc9f54c13eafa2613e5884f94613e488b309f08b996a792b1223452f0bb24e4544c93332a2f4af9072263d80972bccb22a28c5295721ea786b0f62444d88b9b249c5895321cc90d724e6b877a5617c8a89d25e314d89431227499730a25c25d3b21e1dc6884c936524698a312a52caca161a617f34c3d8d1102294991663a4428c1159274998bb11723c5195725e22e8390b17e32ccd))))
(br 71
(br 115
(k 8 23 0xa3234b10af30c30d190e20cd5ec569252c653c4f8a127456d270c33bc0991ae29d331de57ca385156c838a11fc51c61916182598244c311614e8c94928e59429c2d88513a6d86085e2f28386195e14e5098a30c99334b110a27c5285b1422cc468a310e2a24e9190f236c9b0c30750d726431962494518810f221c52857a6627c4ccb30c529cb50b30c1266ad91911a1070d62489152416a4cc609629c887034a66408598f2164bf0c313657c8c8a78ac8f69992734431429c9918236c5f8d1554314668a589b30ca4858cc31ec35c5b1332cc29c3153336c35cef0c513914234475186145314544cc5d53118a57c4c84d90e2d445c9f14b53c2d8458a309926c629ae09935c4f13123252826cd75ec22ca5a26136315273640c136c968d92961f4ac93e2cc4d87f0ee464528b514e3450b)
(br 109
(k 8 18 0x5b4b10c316229cc509b2aa8b986504668ea29ca088717a488989a657c30cc11411f5151432a23148c8a8982928a111914e22a8b87d15141caf8692642c55131a28ca692322e8389721e2fc578870b118a61ab2183544176b29ae45c8789b32ea78618af0bb2626b91744c07914c7515a17e2bed19250c65884f8fa15e4c8578535642c44f98616227caf86363c27d1309f274182469310f63a46185113e1c4bb05fa2621eac9311d24b4534c522a8b85184f9768c8d99a722e63cac94e99853cba8e92821842b4bb18129c2ecc30671d2589ae4bd0b)
(br 97
(k 9 29 0x688b118a5ec6b564990c15b432ca31152a214e978c634d0f04bd5925aa5aa628e52c8b0b11b24548708726c58c544512ecad831947132cd85884ca5e4b9231673064cd0b0cb2169f862b1e2323644c8d327c1224544c8590c2304a88a2132858858c621c21c9d1627782a242d0f13a3155912d56c8a9330ef4c4314af10b25c5387e05d95ab28b51822666c8c513248c2b462a2a2623646289919c19cb10994b44ccc196716226d0b35c32ca89190af264cd0cb18a4cca389713e52c4d9592aa898d987790f2b2d388593e216c784da8231e3d8878af22c5ed5516548c2bcbb09932d270c19a92c23a4bf8d325a988879255645650b0c51dc3bd23131176568589a218a4fca49332fe63cba9671a29385650f1de438878878d62b4938d71764f84399a15a8985d8b12bd4d0439b2296628544872c456c7f1960cb1444f94125a65458a661969188b2fc1311ac1fd2725aad94b13e15e1fc4f91618aa38ad8d90bc56857a321ae51c43d834cc495230af1ae3d8ad94e18249ccb0b109b1b49997624a14e96a5e0fa21e98a2a0e935c8ca165e8a58d927258caa91505fab627c2354b1964e458c8b1761d2668a721e6289995a18c5649b08a91ab48c18bb0c52fcd70b10d90b13a44e89f1021a4c513624ab084d8f2164688c15d45ec29da51364c87484f9363649f95517616460a2617a2b24e93915b2965f46689f29c56cd91335044b96312d43c5d92527e8c84e89b15a1a44889918216a29cc51b517)
(k 8 30 0xbd2ea5444a87d1323a43d8cb14e22cd728e52c87865a2a4f9071de274598289761ae6982649f33424619cb10d61846c87b2da1f48791920e344ac8bf24e29c524bb06b34ca58cb13a4387788b17e32c3195e05d87b4e42c95b0b1264538d9196464259330c622c749ae8b86c86b9625280c61acd725a5891905a8960fc4e86b11a2644589f1de294878690f66c4488c5166748a312a344a59591a6858454bd1324b4b295110e42c66a5e17e10e6b9752aa5945290713a4bd13))))
(br 50
(br 115
(k 8 25 0x24456cb315e1fc3d88b10ea6860946266618a71173645342c539282264998d951c5e4bf0b33142c4c30921fc51a9a1644e8c2a464bcba8cd17e464a494f1b25b453aa215e6884d8cd09935ca1893ab21fc688a314e3648ca1613235c4a9391462c4408db10e6a461829cc5464464ad0a718a6689997e28e30c30d191e42c4d10d118a13e6b8ef14685a5a1861b69386d8a31e4858ac94e1045049a9ae1623886c9a20873641fd0b4641f499860a4e60429c619b22d468932162464608a72bc654b898313698a4a13530c1b2519510da6b89f1661e48587b1b610e27d491496542c49b09c9825786193a13642ca899a13935c9792557c62860a2e1de688578c52161ac4f8a326515)
(br 109
(k 7 19 0x22a22a0cd4545a9625646910205a93e5888514625c3e88b17a21c791351221f4468392b2122a18af29e49ca73049f9131a66043c88511621c5a8bd29a56539139169304c50438a74545904d8a72c4388a69ae1f45e8a193a34c1ae998a312e4e4a498a6049a9320c131519061a2a27c4391314635ce909714d3026b8a72822da1f44e89b53c96893ab214e2f84b8c614e9f8a32861ae748c0abe4bd0b)
(k 9 32 0xf26b96652cac8d72cc599ae8587b10a18ca5aa2079272524b12964d8358fa2542c4b51161623f835c42cd31369292312a2342cc910bd5b4d9058936a3858a661828a89d0b30b534cc50699624943e88b13a3648a9332769892f0b49ae66826c629ae1dc8a93b11625c978d913a335170b141c42ca396d272454628cd26a1326990725e22ca704c8e92c46c9072662749790b18a518d10d732c296a38d91962cd1305b13e1ac3f91726618c1c48b8d30fe27427d2714e2149b09b22c97858a26334518cb2fc3149286118253c6b82c4d345c3051510a4ac9d87d15a254978cd1d2344998bf13a162518a716622c438cb2bc3142d51715a30458826cb112e254d72b61dc56c871a221e6c821cd72b651c3b0b111721e6295e0d72f627c6694b43d0b1174bc0fe6286ba1665cc194723216298833922162a08588635b46892f3bc52c749131f4274628850fe24430871102524438d11824e43bd0f1ae288629510f24bc8b8b52fc4c4518bf29c3ae21e4c87d1664e42cd9b29c4fc859ae25e8b8c78be2fc28ce91d73bc2644bd4710a22c4f95e13e0fc588588ce2bc348a30ef1ec6045f09144c1352f314244134358d71964cd512265b4988710af3a49c8a23452d042d591a2216a69710a754d0f0939b29f95b0a59969985f133122344a98b12fc2c66ca4613a2fc54d0f27c5452f0a5999564b19270f67782c4ef1461ecad8bf4ec24e9989f14e3bc9a8d34c44d51709d163544af49418c858a498235c6c86ca2e22e0fe669d2056cbf2f210c912661fcb490b27c658b30f625c6b89b14e1666c98a11a4e87480dcbf5ec3a54913a12e3485f8b31ae3c86ba4634e578a70bf3bc4c53f2c426258a720954c4599a22f22f234d6312a234588b31d226c6288ba7e3bc99454c3)))
(br 156
(k 0 0 0x0)
(br 78
(br 115
(k 8 20 0x10e4c9861868a8b11661621ecbb0a32fc3884d9a2b6946a490b29e2a2ac84c98a204588a107f2b4428d10e2668335330a14549a8f22ae166a78b89425445687149453c27d252c615926d2328e294a1af20ce2a2578c90a31fcaa8bf2c64bcab91726a898618bf246344bc95529a4945454f13e6c86292b21621c5d8ef2be324bd89f26a13555d4f2c644c44cd91334fd1911313330c44cd910e36c564b10b342c36c649760b10c3364a48ce1ac22c3f2aa3141b25690e5f84c94d50d27)
(k 9 33 0x10e6586b22a54cbf18a2d43d8a70872eca3917276142698454a399622e978b52f2564898689a654c919270698b52c53b2321966293308d0e9314899792924644894126612c9d9590be2545687116a34c9f2bc4cc538d91a6528578648c621c8b93615e6684cc45ca70e2578ad2b22d46293221e59869a16314539251a64d4458bb0be4bc648325334c51722a42ca895713f1fc29c8b93f58c5652b09525c4fc9b06b4eca484cc3356529c43848a7e48c5a8cb49c2645796615e27c62af209a94e658c52ae42c2f94b25e22c5987116a28c958531366c88b8a72aa2aa928d326a314234629191653649f8d32ae98898955454a88296b894e254568b306c996c18711a614e6299522eb1885a4e196458408c91b24d845ca72163248aa762b265c68d0b2664ed2b04bcb327c9388719a26657af613e5aa1e18a2ec8c8d924e898b106c9574c459541159544a492524e11a9d8428710d9234c513b2a2ca849cc929425e28cab9513643ca6a24e16645c38a6622c910988cb2ae544c90851029da2a24e44cac95112259c5a867292438ad13116a5897e0c517e4645693e48c9a93f2620c45a9152c626258927176779860bb06195929eaa94e4944d8b529a28cc515a2bc9883a4af10217e1dc9113e176a685793228d330ad2844cc5f8569d2264b10af13629d1706d1921a45f85b26245c6192e21c2bc4889b2be28c4c8872461d24f88b99a27683836ac68a84fa1615a12222c7497e22a0d69895e22eb186292e19285893a9e2b29d90710733442c8743cdb))
(br 115
(k 8 23 0x29e8a9473061d450d334c4bd96515f0d64c4b122a4d4b88a11e41e4875e42c54109f17e3885daaa0a7af234a161462d25d8b25442d4991173145b45f88b1763145094f1362da6b94e08d1b625a998592ca5443a8a75a45ab5226229cd10539621ec1e4539821822c866942544438991a219a85ab20c529c5d8ad09928c4d8a51a21aea385fa6a1b68591346426628cbb14e5c46895922613649c6293327e5449a9862b28b85f8bb162264ac94b24a5442fcc322cd9)
(k 9 25 0xe935d0b1a222c4d9621dc2ec6ba7659426d3114e0b135d4f0d728c3a49907f32c45d3f0be1162c46988599687898a5e0d728cac8c51161623f87748c18c6ba2611310e5893b41c4543bca184d8d721c9896228c538cb18a5f86285d97e3bc5186725a5642b4e90d74945393e1ae2662ec9f2166686c8bf262564aa85f24e4b4878ef06d06d29c6ca2a1a2b894d09f15129c699352464b48c8ef2642d46b8e919a52c5183faee1de2f9150c21de588d919625c27c19c4f88729c6c87f1623346ba1e23249d3f42c1513bc991d258c29d151622fc899314bc1b23b84c95a25e5f89b2328b83bc538da544cc8591152164c863ca745c4b477af20ce28c7791346422e5399621e6c8b191335c5646bafea384b8a70fa13e7492f2a245cbb1152fc3b85f27e2d4632561ae858929962a64c91317617e93828afe0d7265571620fe29cbd0a72169683c8992b236468877136a68878670ee17d470bf0cb29c5da2e1462ec7b4cc45c25e8b93f0be55c6b90f29c1161244b8592260ec348ce05c2587f12a45cbf1192d4a685aa562322443e9320d65e84889702e43cb11361763bc7b314c3029c69a2a6192709913e04caca4549126232c2494f16a1ec4d94e284c506b2a2898938c119619627cc30f644c29d174cc518619330f628c6582f30625c30c9b43c0d24d8a723257c97a1620e5d8454a721e1d422cbb17953c25cbf10b2646283a565464464508b10aa5b48a8bb17ea89ae0a250c5195925e41c6191733442c5d92714e1d25f86b99645c44d0721cdb))))))))
(br 85
(br 190
(br 138
(k 7 24 0x5657318a5e46893330226c649532462d258c991465b4ce8af23a4cc9195f19a61d4b192958475852e623cb09794fc6c868a722564bce90c34ec4956722ea88ef2ca574a09351764e4428bd0cd3044ac8724a1de578264e726c475791b218a6489299623c8b8e953c29c16c992da61453d5913614e9585b4959734e5331795044e5910af45c53c9d8cf2566889d9d257436c8eac229e92a0e1a220e478c91d23342c5351862cceb)
(br 133
(k 8 23 0x19c8e8539860609ce3bc87214244cf04d8c32d248cc08bb2c61f477a4a4789592a12a39d1916324e3d82454f28c32e3b86195a2ec598d12c22846c94f4bc14d4acc115a28c978c32c26682ec7d19e24c33927116184538a31a21ecc909588b28258c772f2464569612465b44d94d26a57cc389729e748ef52c978870ce1fc4b96d2be54416692a6a29c8c95327e59421d2307d4743353314b26c939d614e12729d6734c324a4849c9130223c3f8b50d63449a8a7a4a364cf1463a4cb)
(br 153
(k 9 28 0x4c98a73a5623447459abe1ce3f97f0d6122978a98aca566187398229a3d8a312f18647833866a3a9f8618648fa3446c92f2ec39c6793e2561acaf05d0774aca58a319a6589392b19267c658af0c62eca896d2d652c919532ce3449f8578cd53d4911d09119239ccd1822f433c4f88f30c39c6b08f0c339d3f0c32ec2ec670cf32c244af0e728d190cb06499a244a72ae6d8b3893a4a9d86d853986234318b51764fc5e8d11b2324a58af162284979d62b28b88b92b26c24e4e8275732b252caf8a12d659c478db0f68b8b31b22f20be3f9670cb154418b50a123c26428d190ca45cc513f142318b39a2364272b39920c349cbf833ace0e42bb4e24e24e979662ce3b99e16b29657b2e2f41dc339262ce4fc59ccf2c423cbb16155c45c5e9d619e5b48c83713a1843b8bc9861f457d4b26a19e4649508f0d64184694219e2c46c8b511e30cb306525646423cc10612846c98a0cf53c53c3e91a688479791a21f48b92f3225b4d498f0995349a967334e744c19a29e8994d11313a9a88990218a58857aa20c163d6d0c1344e70ae15e648c786499a3141f5a90cd2f6ac86295e2a25889a87d5b46899e504196648678c92464bc33d492b22ec8c99a2d433caf18254d27058b662b4ae97b24e1065d8d14ec3445092510a2bc9a8b50fa2f26083e992758ac86b18a1f463caf2925049d8cb24e468759362f507)
(k 9 32 0x9d91d33654ccc892a8223a9c877a9e38eb694b0d310e49891aba11e1fc2a895246758699d25644e45ac8b8cea6ad4853d275e4272d489b22e5e5571131cea9859c8ba0e4ad8512b7042ae4cb222725d8d109a98ab0845d131392cebc9913025a4314b5a56344315614fc20ebc91e57449c898cb14648cb68eb1a2244b496125658cae95915753d19093a0e5aca997529e244ac9692ba2be958bca9618a9f8eb524564ab8eb13553ca593f13e48c539b20e7464698cd20e0e4468eb136a086d92b29274aca12549d4d163232364538b31363ac748ef2a63143246ca9644c9d893a4a5358d139276a5aeaa4881149324ce9610cf0fa9784c8be4ec9c8bd16917525ea4923272324c30ac8cf47519085284334bb0c314e4bcc108e98a4ec8c86b0be53c9716925e6985d87d21c264508c12bd2b0a114f1826295328236c919361ec33ca30bb23c7589a8c6a4e19e9799624e127264cf1d625e739750e722c25d6113f4649c89c90e2f2ab84b9572325da260b133c6294112f2e66188713627c5392336429c32415ea792f2c24c87b4744d97331e22ca083654f49c585752962c2ae95930a2f2524a58ad30a5753930225e146a79272a65cc4d9415b4a6834e8ea924e4568a1282304aea562ba27d1903ea3a2bca688c98623d7b0b129a15c4bd4f146919de2322bc5d9570b121ce909a92f1f44793924621c4092b0cd39c23c8b0bb284748919a619a5884c95e23a314ef16b53429d5d09daae3bc69a4e1574e4959361761f4648e925e264eb1190bb47495a8214218a4748c8630c23e92f2da5244a8bb1852f26348c94927249cab93b1466498f0992bc2bd411852b43354d1161325888f0cd204cf41d51))))
(br 197
(br 138
(k 8 23 0x678af2164b45d89b30248cac8872ae42d4f2463045694b13623c929de36c6986704c856a5e19c6c8bb33c19c8505b3044d8af0af28c9c84c9492464e4a59de34d2b0cd3a424a5ecef2163345796526a4e45f91d0e71591a658d4b0994d49c9910af304748a325a9582bd2f61c4acbda66256c092330c53d1712512530ccb11d2b25244bd3911e4b49195f19645d6d12f1ce25eb38a719a3245f91d26a4e4b993322e75819266a4a3bc628d313655c25a62a664d430464a7219a9f86754f2824e4c2a3a1924756d0c91b67483355919e9588e8c934453c75af21d64756141c3269f91711e5acd382345b18a30ce714f2ec53caf05391a6d8469673ac28ccf0a722e25eb6996344272b694f0ad39c9b09aa2e29e7396b15e3ac6788f1464cc6305b25e1a2478489d21829c8479362ae7597913a2bc39ca33bc0c51deab94122e3252f2ca22e9a94914b36c4d8abaa64cd7b0cb34d31)
(br 133
(k 7 31 0x30239c6892318616327e534c096d2be25ea78e710648c2d466a3a678618be2b42c5274ac29cc10e721c4d84d93e18653c8f0e719a8c86691d10e29c618ac9065d8e912323a2b2978e73bc59cd31574bca79de614c09792ea61ca99712b227cbf96d1574d4668951d2594a695f0064743393323248c4fce73ac26a758c30674ac8c953266594648cd28c49ccb)
(br 153
(k 9 30 0x12f13a1d4cb1361fca996b18a4bc96a2e1867489305b2c42fceb13f2a65384bca752445c4bcbf49c49c97a9e28c4785f94f25a5449a9a519628c5a9191a530c578932f449d790cb15e324a08d912628cc18e92465ec4d94929655ca994f5343252525607f1825885f19613e45cac8932265f8b518a2f45392341c2fc618e924a4aca78cb2cc41c419270eb27c2f88394f24e578a718a4acbb09394f1f4668a12924fc335571652b449cb306959c2cca89620be528244bf1623349a9492964fcac8a35041fc2f95929e2544f839296524594631422c49f94d24a28d310a30aa5788b88511959c3188f1464acc315747450419d1d24c16649cb899127e52d250934d45f97b2da45c89a5e0554d48394e03f98617c9919a5a4418930aa4c49188f0b5132588af0cd22e5094b12b5ecc533c2da614b49735444f8b529e4b46c99112b4d429e4c8d13222d44e8d94944d4a7af20eb495492621072649683ba4a53c8e9352da4c40fa8998227ea48a695e13a5092f0bb0b66c98a20e53c95af60913040d26290a0e45a9352cc2bcbc94f22654c978b349c59c1265f8bb18a305071b22ce8988991e20e17153cbf3365ac89893aa65049faf2226274b39060bf19d2b0a78ce314b3464e7)
(br 168
(k 9 29 0x41c22c9c97e2948c94f36d192923bc358b10eb3a42fc8b2ec4d897a5644c2c44ea4a28cc91021164885d8e92563bc5f94e0bb3ac8992312226c36d2730441c990588eb41c4f8e924659cac919126504a492b17e2bccd077a5e44cb310714e24a479591073bc8e91916644ce70bb2324ac5f97a1072c49c9a60ce1de15e58873a26979731362cc564bf11e48c26c4786714e3ac89a4a162518a48bf2744f961232618cb163125232898979864b44d93913f48c34e9f873a5e48d2b0cd0b6a78899a61926585a52b07f1132ed2f0b648c838c13bc20e3f8e72bc1f4668c310220e8c8da1b63bca31572e69398a1de4bc899410b32649195f11625625e9a94b0c34fc4bd271165e44d51313e7389fa323a4698cb3641254bc95895a4636d070d94fca4883aae296b69631075742949f9492ba2e6464b3957256489130992c49c8ae9b29383e91d1b63b824458932738245271191f48b083a3a5382c8a51650c54bc4e98713f3bc475390595349a8d32644649f8d312a6c85396227eae897a466189a91d135294478a11b661423cb4aca122ae8b118aa784c8359734ac4bc852b2534a58979460c64f83fa261922a8d316d23ca08a5a321329f8a795d2f223cc39411b6bd89792748ccd06d4a11543589d1622646194d2bccf)
(k 8 27 0x5894f2262324d4929131de54d3f1a632c49c5891d226678e9125262a58739861de51893a460912fc979350ad4649c8a30853244ac9793224e464cb14e55cba8a512a28d4122e4bcbd9812d25646691d2da4aca693941c5351310719aa581a28c9960ce488d315a2325a86490a22c41c9c94612230c8f0c3192668c624e22e3593117e5646496219e07f264cd18223c49c5f12b26c9c9170db19e9886097e27433c459922f255c519310995ac588b544c34c738c12bc55c2751730c2bc898b52b24e4324c313a9798a0b533c334a51d621c7389591630c8b85f9a22b433c6191e29c57d132a65d819ce70af97e9792712723c4f849c8d29c39c630a70632fca59232b24e4a6a2e0cf49ccb05f8fe4389795712b52d1312b1864d8619a60c34e4a594d0e74ac5d9131a657ca7927314d90a729e464a492b0c529a619073a565)))))
(br 176
(br 100
(k 8 25 0x32c98a4e25e28c74899a625f862a5632e8985f0a353c19c9792736c438970cb32e5048ea0e24eb18930db08507d2fcafa3a4c43d8e914244c958cd15e5d82be464a099519a4eca691d2629995d10e615ab0cb29c5d89351c049a323e8971a2285072ce1fc988b28630ba28c9897e13a4d8b33ac32c30c6b0f60945d9851263aca38751271844c9b242ca492f0823387b0da59c53c5d12622c2fc8513557c1ad5109225e1b63f94222613a1ec898fa22d1914623a23a0fa31a4e4a83f89387f2449912742c2641eca114f142319311466683f8bf226334b30db142254c533c474851dc4185f12625c5089b0ea274898e93022bc15c9110e1768387494e13e29c7b0a70d66789796318a4ec938cf23abd8898eb2da314d907b10a4b4bda6277832d331d644c6d9252c64bd17)
(k 9 33 0x10a1ec47a660658f61f44589f16ad696503f1741342914e474cf0b313a1282b43914e4747f0ad36c14749c8394e33ccd03d86733c668a719621c598ea58c41c930cd42c5082844e933136358db13e4747592529e19614eb38751262bc8599a19a478698b994e27442d2b16a594a38db1d697865a2e19e2f245c8c96333a3e8ad1d62342b4d31362325e48f0cf24c32c5694255d13089a4e24c458950ee23c4b98123a3ac3e8859a626cb305398642cef0659222bc27c3d88f25a474ae98f1f4538930c64644689b1d63bd072642542bc678cd11e4c86108f3bcbc9072d2284499313447790b0c329c3bc5712f27c4189796619c8c816cef4ec0dcaca4e0fea784bcef14227c8c8b334c30ccb12e23c12755c9d94e2544f8a329e32c7d12536c990aa0ef30c5f13b0fa142bc94d1024945a93329e4ac6586d1a64bc77a0e27e41c9b11945c19930c309321c8bf2622bcc50ce9a236cbb00eea785f0c329c6588f166194b88a1314568619a618c469320e45d833c9934433c9110e0a3264ef0c326c30ceb17e45c33caf10736c98a2a2165e85f93305d33c4c88108cace58c2448f2ea4ec184a698a2e6ac8aca2629ab684c966165314a689f19e2f45a89d4c43144ca2a6185e89b13251c8987710e22c6885e8d62ec629de1d62b26792742cd90c50c790216cbf17a58ca68b316a22e6c95116751c438bb05ea627783acbd53c3149d13542c28e61a561de42d490d944c5082f4a141c4cccd0a12bc42ca49330fa53c898cd15e32c6d907264e9))
(k 9 26 0x5889b1b6938c92464ec85a9e18325e73ae61ac1ac9798613620d7f08a94e42c47a7e25e11ea7a2e25e23cbb1460d610e9398f26a52c9d95f16745c39d7f1154fc22a988eb4bc39cb98831922666da9e11949c9f9731924ec97aa21ce4c4a32fc4bc4c475a9e5fc9f93b13e1ac6d92e1bb23cc18930871ac30c3f16a22ca389721628c418bb18736ce909988aa624fc938a7a4a73862986136a38e92a22ec7597f2bc30c7b0132b294726a628d914f4bc20cad13527451c9799a1b2689ce24e5d93f0c11b2162364c31a25f8628d914b39ca695f2764b492a2e89839c9797e2c6a78e914d3ac5cd7f0a751c8a893a16a48589a60af062a4a8989b2823ac5f93f29a2da8b9811a2738979a610e8e8a399226a4bca79392823ac439b627e474759134ec918698629b63252711524a5e86492718a4ec6bc6b4cd070e9151127465790e75245254712548c3446c892ace9784752f53c364a312342c17ea890b146418978b129242c5d8a515e5348f06494e1926c8c12922bcd48d797634439c8317e988688d32962947395d2324949393b1822fd0712311d3445f89d2965b49692f1864949f9790a7a5e9890b45430c41d2725a454a79312763648598a18a13e928c31764ec314d916a2a2af99126252c495191473441752d44cef))))
(br 169
(br 71
(br 115
(k 8 28 0x3ac1e56d11624cb994113e668d1272554a792d03194e8c89994b51c22e8ca6222a5449b035a8ea186d88389b2bc5386d8933021a44e89f2644c4650a115e4884f8991268c98a1ae10e53947136294688b142c20c609de139116629471de20c568790b6464758d106b4cc85a4e162628a156cab88129616c7585798236c9796510e1644f87923224c4e8a515a28ca3a2618a57ca185789926c759332166043e88714a24cb50eb1311d64e4999ae294979271366c845c26d711271ac9f0b524c454db09f44c234d11192bc27c5a90e1a25289793108b8d662891a2a2863c8afa66262499625f829d191d662caa9810e258c5892729a4c45451306529a1445798a3bc4b4988ef2e24649b0b12fc12ca39a218a464ada2e0d6438978988c649cb8963125314494a89a9264a69b221e2fca4933454c3)
(k 9 35 0x5d85782d49f2fc8b8bd2c44992517a1624f8a12a257c4889523216274a6608314cd90d91f445c7b1331767584995f13345c6104f91725a3a4898811273ac4187b0fe588870d950c779192d456c8b35c3bcd113317645c6888b15e564cd0464d71b2335332944b853c878eb2c4579462c627c6889329c1d69189310622c5789714e1f4ac8a522613e779191a24c85d8bf19a4e813e3c9b269817e9c9692f25245383492615eb589711628cd72b2464748bb1b234cc51512624cd2f0ef14b34c35c69a5a1a6979172ea22eb293351c3ac5f89f22e2646095118a33469a2a069a7e9888ba4e63c43893a461332fca09692e65e44c94d1a625cc78872c63aca8ace12324a98aae24e5794b0d722e5385fa921732fca5a5e24a2a2699de1231de988bd22e5754705fa5e4b50f0d717e13a8b8870d751c29c9715b5ec9194b05f98a458eb0a304f18a364bf10e4d8bb0bb3bd1909f97e17e8b8ada9a27c1e53911752c77a2609d4c4b195121e27eab8989de51c91949454c314f1193bc6a525296314688d327e50c5195942c43c2f43e85793230c53a5e53496819a92aa26b889af224aa086ba461869c8978bd4c42ec83a3216735d330a68e929217e98a663065d93928250c9f9872262749786294e41c43a9e17f4cc878831a652cc096331659c4b8a72864b4ac93f42cdb))
(br 78
(k 9 27 0xd30ef26c4585f1262443e8850bb44c0d325e589d23443891910a578ad19a28c2fc438d925e1fc589231260f6454ad8ad3bc2bcb514626c30658a8e17648ca79670e21ec498ad0fe51ccd11945ceb1132643ac6988b97e43c5783eaa2264a50649de2c48b89b1b21624b82b53124a544518ef2265f89894759cc31170a61ecab8a310653c5d9474cc5042c49aa2a4cc568b51b2334334d322e265070618bf3244b8610ca20cac94319a26c698811222d4388991d22845190729e6282329993f28e4d42e24f9de3229893b0b9ab68b86c89f0625f8778b2a1e51877967324c304c4a5986b295526a4bc758872762ec7789f2942fce928641c5a94f29c1d65f85714e49c4d4978d313649c49cc541c4bd670c517e899911492d455c9385129a988a6a464cc44c8393b10ea79b61de8582c4eb136234a70e217ca08b127e3ac41892a86314459171261624d8c93341f4a516a099aca539862b277892a2606b44c0d6649d6334a7a5e16a4cc759192ec4bc83a461de162a19571b657c97a4e24a15d3344cceb4649186ca6a0f28a8b9a4e24aa7828d33524aa8ac9de26aa18779760e23acb10b126a898c52fce7)
(br 115
(k 8 22 0x938608d116a92853a326c92d0d70834650b10b28666841ceb454464464c313e17c5888c97e20d3328e09f2fc508db16229c6198a15f3042be609ae2c4bf9430d72321ac6314e284aa97617e22a6190b3bc9884c9464b47913e2d45089b1b6314528690a752c344870a33342b4388872965f8468a11de314a895525a0c6349761de97898a2a364285135c41d657d3328e334858c516a2ec52ca3853a663bc468c516a6095509b2662946910b49c28c49d310e24cc6296244c4cd070bb0793ad2f07928428c5f94125e49c7791336456c7796324e53c244d714a24a669152aa44c97932c18c18bb1162664f82d8872661b23443f56c4b8ad9361b28a8ab9132b6504c30a12646949892522a56ca713158d17)
(k 9 28 0x4297629c44cd70852fc2eca39d20ba8a8ad1221ae62853a660bb2fd4126a1ec4f8cd0fe47445d6935c438a6a0e2d453822c9b3142fc3a4d34543a4a09de5443a49188b26645c27d071071d25f9b21ae2f25aa260c55e46696915a0e2a893322a4b4458a74940f6698871d64cc3f91d14a44c3c8b519a1d25dab25881acbf22e1de699a20bf26245ceb12e594a38930b14cc644919331761f44591728e24c5a5310b26b8d12324546298212324a1446289511d2a2a19ae4b4688d32965646693f24e8582866b90719a43c228a72b22f4968eb116588d125e2fca31150a7364749132643642a29296d25a2b45d96528e29862a6259c9982c4d728e5185fc9daae4f8b985349c46423a8ca8e55cef05fa7e27e9897f1a648ca394d2ee59c6b93356c4fc87aaa17129c52cef26221ebf93b1ec2fc4cc7b45c4cc0d69294759d2f0d70b12fc314ef15a28c2f84b9760ef2ec9f44c544778778778a628c97a62594918778a35dcad94721e8a98614e13ea88494c52ba5f892a9e13e25ca593f0d75fd0b31a17e58828a9a24a748b3a5a2ce97973093aa2a1893aaa0d746497899a4eb285fca195735c93a6207597e7489b19a28c568870d22651514d13b4944bd6516a46449941246838608d71622b4438bb44cdb))))
(br 82
(k 0 0 0x0)
(br 156
(k 0 0 0x0)
(br 176
(br 71
(k 9 29 0x28e6b898a2e6c8939de4b412669a5e2829983c99610e5384fa2a151264af12742c56418842c9909949c75996454464658f21c421e4c8af2cc28c970ad5544945646692d49c7589322a42d5b2da0321e5310992b6698568ac9324543194d09221c5e8931463345a9021464d84a9ae2e6898bf17616610e22ca897e18a554b39512f4859471ae0bf27ca88b310e55c859832da51cb3a321ae4985e9362ec898a30c529c2626292a18a4689d07594e2d4a39326c855c9113a534b695b28e1229793124e44c5a9de12d5ac8b8a5aca4cc4c5470d926635d4d0c55545452f0bb52449d0b131454e930c4b4338852445d96944c27cbf12a28c264cd2da24a97866892157132618cd3143342651341c16c5d8b521c315310bd1544c499898a324541154920e4bc4652d1e44bca788742c41c338c625a24ea897d2ea27e9294d0925b42a9310c34545d90b3bc0c32449918a2fc5196917a454b196d0913342f2489691e453531176204248e212244cc886710a5d4668459752162149f12618a518bb15a124d710713127c2bea8a5e6242ed65113604ac83d8870c6a0827c913bc1a6989255d42d45508b196b6859d275342750b11324a49c8c88caca534b689d30c30d1509f1464cc9395112629c204952da214488ad13242cd73641d4a3915115204669512164944c94267819e4894e2fcab95d2aa5348a94125e1d25688d13a18aa18af0e21245e86788ca664c866a0e12227457a2629e508978cf5244ccbb10f42c266538af21e30c5d8bf22e1e4858d72263ac98a4a6d86698122e154bc94725a1de8a96d1b25543e8932ca09d2346c8550c61743e89b1021247787519a2bd3129e2845a8ada0e50cd1)
(br 78
(br 109
(k 7 21 0x2861e4cf14e2fc3ad730d352caa8929760c9494a12821514bce9067ae64bcaa9414c454432ca594f4c443a1e988a718a4d4928b510e30c3c9811d653c5d9550bf1d289a2e2a2c48b996514e604aa862a4aac8678af13f43c4d87497e50cb2a921321e48b8a31d6334284649252ec5aa0e15a20e2fc7915e12417e988cb3a45da2a25e33d0b)
(k 9 31 0x790fa24c27c5f88307d44cbb0bf3348788b09326c3f8a3a5e1d651832c234810be9984693127c4cc630e24ac4d9551663444d41ac4d9922b9862764bc6189b2b22d43892e26224ca11513bc2fc27c619270e945c5f99241c779590e22846698a2be20ea392f12f45cac88121c0c31449591729e50c83aca6445a89f1423a43245d4b3a8e33462881079564bc818cc35243247b2a22ec508e910e658b89de4eca71130bb2bc998cd146214750bb0f66983e98a2fc49c7911a22ca729a57c9d84090a1964185fa9e10aa186193634c4987116a4ac7484994644c3ad071de2b4598753645e49289998326aa4a2a12b24e3e81d1a225eaa88c8461941a8464cb18c5651707f24eb394b11a21e598669272b2628759464eca716a26649c8a95e21e4bcb38ad13e45c1d8931161ec5a93b34c1e45992e44cc328614e74875a0e1861924f91929e3445691315e454ef26425e256ac852c979673bd3b29a2aa439472b649c2cc9713613f564668ad13e56c75aca1de648d930c508bb29e3a4a1849ca688730c7494325665a1610e15e30cd124a3bc3891912723224c3a8bf12a5b4b307d1a266c3c95d29a24e57ca79662b2978264ac95e5356510e5b513079186668438a317e4bc4c827c9912516627c7b25e8990b059a4e77842c992b40f25f96727e21c51a920790ce598a70c621cc30791326692213e2642fd430f24081ec0fe998a30728c9350e23bc458d334220c0e4af25e6242b92298844c9111624c6195907d28cca96513e20441c870c310e5a848a9a0bf44d4305998653443b0217e2823aada0bf245310811865385995a6c84ec9925e2542653f09a628598812841f421c630bb33448821c63133334af131074b385d942142518318cd29c4c92f0af3142bc988fe42c244ef324cf))
(k 9 31 0x1152663145d8629d21a63bd2f0a710e4cc8c91d28c21d2713b2fc6584b84394e3145d8539b24bd170eb07935c26cd929634d0b04a86725e5385f0ee5644595b13614e8b8459de4c8d717e5b4c510e2f4264a30521e466824e858d722e24c29d1524416cbf0993bc4656d19a27cad0991de4c4bc8bf0fa6884749923245c9883113e32c2a96d1165645e88d16a3345f892062a4a5a82f2538d64c97122e5343c89a89121c4684892a17e8c89b2da344174bd04897e519b21b227c4ba262b645c898ef19a2d48c8899ae5d8a69550c54fc4385d93e2ca5f85e99626abc8b2a5e15a8a84f9de26a85899a263643bd2b07f3344cca33a4c307f28c8a94d09a4d4859b234c778698ee0fa9388511929c14744ca322a5a428ca70c32ceac97a25e1c43586a0419324884897a25c438f212f2d46b87d50c2d44bc619b21144297e1ae0fa488aa22650d6d06ca2649c4649714e2fc8a9512164a8364c08994647790709a454a89690f250cac8a72da32c9f08c897a26624d49690f2296bc8d70c345491115494ad0928872d428cd7186214bb07906b21cd102b4390ae29cb18ef13e488b52ea9884a824432cb50b625c9393214cb68bd25e6194f1ae2fcc506b8aa5b4ac8bd15a634a887d18a454a10c317649422c51af22fccd33c28c988bf23a05393f22e53c3f9228c94d23a44c92a665643a90713e0538324cc2293f21635c9887b0fe5d4928bd464c50994541e4491420c24544cc30d1529c508bd10e42c899d20992b4cd09118a1f48e85387b196115331461c45096a2ca4540963c942234a88c52ecdb)))
(br 97
(k 8 27 0x3444c99666a662ecb289b0c65c4439632820f22bc9fa462828b8c50e74d448cef13328d192aa52c5552f29a4542f2b18b9a4e26639c879551a65fca6ab212256856a5e0a72b50b22a196064d110f26c4d5810cb2ce8b891897a1677a4a135464a0ada24655c628d922a4cc97877a4a45d3b043b2a2b262c24cb333c29d3b06748c6486789925c4cc67a9a16526455d3310e2ec6486899e738738b30e25884c8b119e42c8a9de958b994b26a2569f8cca5e27c4bcad0ad45c4acc913615e688b38b31ce2bd1913f22e9d8979193bd13)
(k 9 35 0x4ec8b95f1d21fc8c93f2264aca892f21e254eb18a49c1ac7d1263bcc92b23344588f0928fa3448a897a6628c8b95919a0c94ec9791715b3445cd3311e16257cef0e27597648c3bc689a610e568b50cb24e538d9027ceb3244b87f1b25648c92b16a3144788712234d0b16612b10eac8bb26a4bc838488992bc6494b03d95e588a307d2e65644985d9061e4b398922e22c6987114e2b46284f92220e4789387b0ee5989192b2842645cc56a0e5885d9026689394f0af2c46287d11e928a19a213341c45cb5a865d4b198f15f52ca78489964fc1d8998c516c34d83059232a8858a7613349c8b92566c3252b19926a6a4958b52ce45c6895959424aac8994bd1309a9332b6928d107d4648388b36424e9d92b1134d4978b5a4a2ecef1591922c4339431b252465843a4a3447788f42c07ea789a92b352504cd2ba3bd1533c45c898cd12648c698999d64d8cc893951122605653125642ed5d16a2bc525911d219ea08839491223a45798d27ebc8aea464ec314508915543150f29a2ce998a6a2e19a3ad1514f24e3ac698c5226928438e942cdb11902cc9598a2bc9944c33c9506b234408899420f61acc90b315a53ca307799e588938b511a45c3e90e19e324919161223249b06b42c538629b615e4ccbb09992f44c3e9a218a8a899895aa225ea18b6a6a49c4d8711593148982bd135e42bc4589b1a25b450cbb18a8c83251942c4d51533444c678872ca48c4f91726a22c538b51926c89989b09b2c43344d9432a21c4bb25642c18c5da3222c4c8a708d216599230bb2d444cd93ace7)))))))))))
(br 134
(br 115
(br 131
(k 8 28 0xaf8a3a86648d70cf2e4ac9252465148e89114a3344088e87f29d511392d42955f0cf2fc51cab0c917e4684b54128a1e45a8cd1562fc538c92b246c8eaf22a2b49a22862b63f833543324bb0bb15e3345a8d71562fc9b04bcbb15e4ec41992778324a30912c4a28b91d6254668d717e548a082654123a2ec4da564bcbc96929219e4ed23236235650a3972544c50a793b32426d410fa35d1506897e0e26486492a54413a579321e46d8ac99a0d12ea46ca494e4e46487d0f21c49198107d504b911d14a504454c924429e4fce29b1116ac8a1a3a2fc5497527262852b222a26c4ca9c13422fc549813221d4388a52726245da5a8c85f89d94e574a68cf0c5494474b50911f4544589324bc16a8e9a20ea2c4409592e43451912f324d9)
(br 141
(k 8 18 0x14328e4ec2447b19a146a08549a21a238864858a824c8265412e4428474d925e0c3136688b951c3451513227e2827799228e186ad915256af86d91d50d390c928e4e44e57911d34460c89ab69382acd929a0f6648813145cd652a46292b13622aa09430cf56c4bc6c9de49c9f8504b12e226c2c5152d22849c8b914e3648f0d914156ca198919e4548508f1625286c88f1363454d4c44dc779712d235c6d8cd14e8585f8c914e2ce6189910b2e430cd90a551c2fcd1131314324324a333519)
(br 146
(k 8 27 0x1662164e4679462e44549d14e2ec42c8a89cae2508c53242e53105f8991b68e90a14e50c4d898a7243c778992a258864a9a14122a5353123c08a2e485ab2204564cf10b5c4ca842d4121e57493b1219e2f9b10b145442d3b15921644893941226a69310f2099504508b524e9c88aafa2164c4679920b942ca70114a35451d34428d511865e4858d72a633c5a8a32645652327e146a484297e5f428da10c32c447468a7627642d8115b1623153109894638833c4c8a8a7e8e87b2925f451937286344a9ad213217455953099545390b123c48c85a2a136649b22623bd2f)
(k 9 33 0xd90b11a22647784ca2a4dc599b21e4a78bf13a2d43d8d228451ca904c9b24887d19a9789ca760af264b91151526482b255a5e4b5490b10af265430b11a25c4c8ab60688a74e45c8c91364ac4ea8e528a3af209d9a2ac8c5172a884bc264b912f33c389152561a22cc578a922a2948d17e9c8911024c4850c30b1524448810fa334579690f62a46883449894923d592764ac388db14a32442aca22a03a92f2c44e9a25948a9326c41848a93710627c5c89d18636c4d99255ca693150430c988b348c14744c365511722a539139294918c925629c4bc4f913192a5835a921e4408910d95944a8cd2828e91917642c0ab989475431b651cd08a92ca2244e9792b29d885a6e5ac468a115936429c33c2fcc913b29449937147364c18ab2f2ab9694c428e5451d52c33cb1058a62235150a728e2ea97899574aa898897a96574858b12ea4dc8aa922ca5c44291916a264215413065e4a8915216564504588c92165648a9a296898951132504364548a70ee284b594b1b62aca386c9863244d87f16a152448578a515627cb914724c544a39672ec544bf059a26544538d715e26c619413bc50c5457557d1d16d2c42a461ca8a86464cf9591de44d2d1311a226c22519454262564b99851ae364a0a8e25aa7919226234d397d4dc364778c93065044c8a39522e4afa5e9c86194b0d12a2898678af2969788b2ba27485a9a27602e9926797123a2d5432f252c345510c31c44bc990a9454a689d43c3bc53ca948ca3))))
(br 133
(br 119
(k 8 31 0x2323349797d1ae2c4b349491947304619611762364a866a5e1865c8668ae184718751261862ccc90fe1923ba821d6a184c995534324cf05b4c15048f14d1d650c5c92f3642c4928c35440c352d412ea3343c90a24a3244ca3a1925048a9452a22d4a68bb19e50c8e8b912a3348cab21d62825893325e1b267855972334538c328c50453d2f23a564a18a711e35cce88529a5446194a232276648b5058a92464529690cba4a14a2c4bb8b312a4fd370b118c465510ca5244fd155642248d1195044d83b89b2763ac4997728ea696130c15652a9e1626c84ec929621226096922a13aa49192c22821ec8d961234d7032e58ab2324c30b514c3296129a61451c9b2ee35c9d94f1b24c85044c8ee4eca78c92365c85d8649590b3494bea76144a88a3132236528d7334e9)
(k 9 29 0x2a229e1724c9d234c658c123a03a91930c1524ca8a648a29725dc938d12a21924651d0e923ca78af84ca822ec4757111e6d8a09a6122a684f8e92562ec6c8b91a2588649c614d0c153c448a727c3f91d0ea1dc8c8c51c62cc688971b230ceb47c0c35349992b2d27488c9323243191b195564a509f98627c9b8d34ec30466865a5e23cab02d425c6d88b16a28db13122054111e1744488529a12f504d1294345510d130c32c3c8d214abb8a10c92c41e41962547723a28c9d9332361f4c32326c86194e07d1626ca4e23632c9785f0c31626ca9212555cbb95925e59c52981112214a18a11625445399a67861947266af97f30a53d4d0a6aa25d96513a3348c8588f6162ab88110a13754493989256594c10a55a4548b912746c96858a76584464cb0b194f264a685d12a204468852d21fc5d89d1a92a469895972132668a503191f53c4a9470b10c29186513a24c48ca50db26448cc30a5464b085d8c32c6959333a41fccb0cd29e9da821662c44a92b24e53c3c8a51522e48d87f4743a82e2748bb1493048d8b92c44a84c84498260495885474659552ca5a4b09193642926c93311a4ac968851b62946594133cd7))
(br 109
(br 142
(k 8 29 0xbb46462a72244668d3286172938a8aca17691a0e4cc4b8bf15e20e9292f0d746c878e323e654b894d12521e46c699132322445094317e38c97a6216a08112e464d7172628629462ec508892862828389b0bb18c5045d95e08935c5794321e25c544bf2ca5889894d38c1868ca4e2720fa2d95624e5252f0490791445c91947cc10928518f25899e2664649c99621e30e67846a664e4928939365e44bc5c92531431461a362625f84b9470f628c388c129a495071390e314e938cf14a0fa98853b0230d190cb12541d411410a333c30d391965e48c92747cc9)
(k 9 30 0x6335c4c5251562e25f962262c486108f1d43f85198a1624e8890c532c4c86499e29435d1b17228e5b5410c557c325151251828f86593156431493a0e34c43c608cf14a32c4494954413ea0862aa247c50428d0733c505152625d45793346409f132a094d26e8f85ca0e2be9689d0b118c2950f22a21e99899a4e1332444d87910a2e44a85d1472943e8b5141464348811411842945a9191364c8a893a4b45348924e0c68a9ae0bb41cab3a418217283a8244cab88913a4cc282608b935c7188ca8e3142443049f31246ca38ab13a28c528e32a22248cae218a4c85894e062a325049288d12e83ab21624dcaf0544b950462840a3213eb88af12223413c991c418298a9a13220ea099e34c14a535071592c5270c143c33c8794224e1075446196224e534918bb1569990f14e0a5234bf12750c2fd190b11a4564810b52642bc4ccbf5042fc8794720e11a6087d0d2154408bb172464a1a2a15150caf94f0aa59c4991b10244ca09a67485785fa663148d9410af33c4cd250a728c418669c628e1625054311a314668c124e839929d82649888d504838afa723148786699e1325085894a1133053309c9828f898a4e20e0ee8f8a7075186b68510cb2ac47c6699e13232d4508d22a9d9130a494e176678bf20e9385c8a719e2fc8990731432c718a70c546c609254c4c90b934c1dc5f88d20e43c4e4a795e25c5154314351c5388f97621eb19591611432c51513311a11a899562e245441d4d31a594b089734c29c235154ec2ed273a52f))
(br 103
(br 142
(k 9 29 0x16241c448388fa1ec2a86929a4bc928a09313348d91314214619aa096517e4bc893021465089727e22d4908211a348669521e45051b16d4c46284492a1421844a9410f22a84bc7188361ca788b3025e4a087917e3e851a26282528a0a320af524991570a329c93a666485487d25e4e43089998a0fa92898a262d4184990ea5c4cb0cd5442249c9861921524695112e29c5d83e9422d44e48908f9512fd41052952388658f61124c8b096d2be9788f95125e938b28f20b2946528990f61e51902494629c3b8751125882943888c9325188b1120fe498570991dc41d6327e0b9a7221ea1aa28985647f286928658b12464eca08930e42c4418c62a218d7714e1125483fa5e0b126465a4e1964b9312bc28c89851aa22fca09190f22a844c5187111a6c4598bf1621898112e134b29310a34645d9866882625291b28cd710a05d9a24947d2e25240ba24c7d2cc54ada3bcaf8d30825fcc497528653c8d88324a25c59a261e41263e8a30f25a8ac8b51544c469077a626b91902e94651c15cbb13ea889f8aca5e4c4ab0751312a4bf08316607f0e24c8bf14e6189da1e1ae20d230d250cb115925e1e4c0855232644538691621425aa0e1072848d899324d9)
(k 8 33 0x8c8334c950424e8da6253441c8c9312bc2329894532c2c4c31195444280924ccbf29423465946196a6846a4a2322a49395e2628d8793442324954129a6b8518418349325891911a2fc6487d3642c44e4710a71a225c235250c22d4324b112a578988d226247851d491393448f86930c5644e90a1e424e689452ca1a46191219212e1fd31594a38790f64543895f2762248f92d266282a29a214cba8a12c229c9285a8d213128c3d88514e46d39292548308c314e1929299a2be524668a12d21a492995139564c8857a822725a94541c262a08c9204584ba94123638c5188f1312144c5991315144c4cd25a19a53d490712845253323e11a2a4285272623bc5a865ab234c478851469c8c31412044c52522a3e8938d128247c31aa0a8644c778669520cd2bc9691324e29d65141274504c30a09928a8b51592c4629322b215f0b314e93ab224c38893a621f45f8d330c2a91f3652f))
(br 100
(k 9 27 0x49c92981126344999311b24e4c329e1b2144364a72764ac2bcb34bca0823261849a824c85147c30d1b09941c30cb5ac26045098a53c3e91323e1528394119a294244a71331325784c91229a49853a762e45893e22632c49d072ac5649c85399653c4991320e3189788c94132c3455f23e2c4bf14112f30c8f97619618222c4ba4e1568392523628c4ec8d0e250c25c7b13924a50c9f09f264628939363068789d89f24e266a3a9a1662651f38c14e156a398329a314af91917e838c1a4a17e2c4d91160d918a7193230c9991f2627785f9250c532e2fcac95f3126593f10f264295270bf304494ef12522430c930cb1de8f8254cb28430d810af0559de6192b17e1fcab9592c46885785fa3e25e7795750413eab9334641866c8ef46c162b895529a184509810c317ea096514643c4495913a32ce909994f364494b128247c68a0e2b2464469410c61c4628a91362e49d90f29e59caba2a1862bc494bf2ed23)
(k 9 35 0x3bc0515aca528a4bc969251413351f29226c8a8b51662ece911a1326086ba762ac3a9271b20c127659c3a8c50e92ecd70d71466c9270fe6c4978ef1d6a686ca622bc494d114d43c464a08af56447ca08ab0ea564628d92765f835d4146c3bc6c97728e4bc4495917e1fc23c24a4cc51132504ef25624a5f845b122ecb5851d4d0fe3ac9b92b2d62ed3f0999de9782d47f28e22c998458ce2cc4d8bb2565585589327e4bca68bb34c4fd3b15f05126e495712564bca6a3e748a893b18a4944d8751562646695925e3aca303b89b15647c478d72ca749721672924bc999d21d45592d49c28e348c14c42e46092b132224ac8a343c17e9895e15e43cd10594bf5251b2c45449f8d7272524669715444d863093234335271566084996a09129ca50891d424c7f15123e35c5198a126899452b22a214e8f8d30ce26c9397219a5d862a4a0cb43d311131ae5e43f851972564af92b21e5889891f132a6898a3623247c9702654b35c28cb112e59c9891b0c12bc658cd2b2a085197e09994627c9f9592e451d1324e29c9d89517e0e4b893124a174468a5102244b094d3bc162a391f0c11325ca5e08f99634c4d88910253853a4a304af9270892bc47c5f93158ca085f92e564272cb9632c449d612fa53451c93053a6647d2f1192ec8d9a218227c5652f13649c2be2cc55a4a5f843c5d09e25e9292e256a383b89b2562fc389621962d4ad8d311a51c4d8ab23e4cca293944c5445faea25e23ea495928c1792fd6746c43d4d0672621128791b27227ca385389b2363e89312b28c1f5190a32fcd73651d))))))
(br 138
(br 142
(br 141
(k 9 26 0x334658b32822642ad0b1023145886c9862765e84fd3d28e57cbb99d2ea0d95054f2ae9188393d18645cb90c521650cbe89f9a2608db132504a19632ae6345ca922cc4d89d9c632c6187f22e48cc91071a245c6b8a7a563bcb8a5a32613257d492fa33ab887132241c365791829a8d8858986b689a92b22e197504c4a7a6c4449710e33bc4f4a10e26442652d5a42d695aca18233d612264bc05c9c635cbd1a6508db13239c678c33020d741c698ef0c233cb12e209928c5c8c334430ccb0b92141de438899472b6524a18a72d63e9071362ac284e70b13245c8d11866c8a19231b6324679471ce19e6b8c3166a089f92f18a1461b9431b62863c9829c84bcc115b26c51853ace44c5c8b12862cc6d830c7f35c7189799614e6885c8c1156146618bc996344a18d716236cbf0b127e1845185f8b91f4619912eea084e4d719a1f4c48912c21c44299e22e31450cc953c2148b87b34c284538e725a344364cf3bd31)
(br 113
(k 8 29 0x18723e41cbd27e45c4d8811222bc53ab21dc4d9b131a1a42bd331322e4bd98210e6989899a272628979961825f82d24c97a44897a1e1462cc5f8af0d64ac489331567788b92e33c2a20518e2a88795f4958ab2f629c4b8ef264d102d624cb92964fc8fa722449d8cf2f4b88390d22044687715e25cbc9420a341c9f8bf21e244cb89730e29c4c91727ca490b083848a5e7791f21e4cc8b8a11a2304539310ee2fc4b8cb2926c8978cb12f06333ca70cf4e44c4a1a2e19eba82e4a72fc10e5390f304304658cf23e4b89c8a19320b91b53512f3442ec8d1412f427c979172ac132a793633c27cc541cc9)
(k 9 28 0x6d8d72262c45e95f27e5f4a792f25647c585071125e4508d91de34c324609a21a63bcb394f1d64acbc8a115241c9921639c5e44bc69aa230434465844c6998b3444f93215e62c6d9829c8679922ce4f4b99172f226cabaa60e7364658d10d133c858c953c19e9c92d2461229e9352b221c428c51662f45890b3bc2444c8c92a2b48192a885452f28cb492d2666058b196958ab8cb504c10fa4cc9c86114229c348658a33645889719e1366895305e0fc4f8af0f65ac77a622a242cbc96917e4d45e9591522043454113e152988549b627277ac229e0eb1de3145f98b59c324cf17a15e608649b69c862a5e2729a868b221822a49a8811b65ac538912a65e56d139192264539132f2ac8a0a5a33a5b4a88a75a416d3d256182b0a0e0cf1ce57cb594b1dec5923256664b093b0cf19283a925584ac548d319e6888d0d22c2408d72b65249e91f0ab4c42accd18a15633cb110a5048b8584ab2fa838710d142c4f8db1941526090b2f24ec504d91a23244ca860af9de5f92f17623e3bcc32921848b8d31610ef51c6b8c510a2fc499ae2ac698a11621a6b29312a20faac96b27629c998b311f30c1fc698af4bc4f5232f44d469192192bea72058a2e58421c612924f43d853a5e5ad3926227c878af1ae2c29987d18644cdb01ec89aa22cc539832960b130c5993329e64c699672f44d8aba7e4ec44cab1425043bd070c345c64a723344893221e09ca8e51851aae43cef0ea3345d8bf1a645c548af0e250c839a221e28c8b8a72be284558b317e25c4f861936334628991b2344c10c142cb9)))
(br 100
(br 115
(k 8 24 0x4d44d5411365442144ea763343f91711a42d2525a186314c08951424b44193213f204969361c46088ca2624aa88185074d45048c8c348d5308c9823143f96b22e51c9a8d129e9880fe68aa22a4608773321ec838c5132364579414bc3452b1664e41511ad07151494b495505fa4a53cb1875a0ea084e9a224a628a10c14c424a408991315046ca5e13a2f24892f1424c427cc115e428b32720b325e758a094732a6055126225eb68a91822628989898a42c30d35117135504a78a741c30c30531334570759310d2314d395f26a42cca87b13a504488cd15c2aa4ea0ea4a6e22e13b2fd192aa41c92866a6e2249a92b18625ca38b388c9863f8c5216276af898a26047186d39652ce5549d95f11221c4c4cd4bc9184c4c34e42628c8cd4fd1b)
(br 109
(k 8 26 0xa71414950719e9d87b05c9352e54317933454a0e5544ed37083494b893214629c92a723046585f85ca6a1fcd08c12e225ce9041d195e47488ca4a8984dc6594729d3105c9412fcaf0cf4cc4dc9a93343c4d813e9d8492e624c4d87f3a45791b13a504c3043d252fc9f9630f620c608cb2364ec6689928e33d231130e94c44084f9d617244c992ba196998e313513a38c6591b504838c4a4a8f81d65fa4a5644f9132da2444c8408ab29c998ac93130c3a57d0999d230c5fa1e1d6838a0a7213247cb39732be50caa93324a2f42f5410714c4b90539d28d84f9411821d45e86117e7185799e1724c41fca73352f13742c50c9d8aa9390ce50c4da6e17ea08c11c632c1561c46097e0914dc9b21e2e432caf0c138d3113133c2c507097a6e1d24b9d61c62e51f14133517)
(k 9 36 0x29e0ce1dc42a622bc749394bc9b832c9d30c26222653caf33c538cd10e4dc618e92ac4d8b9030c92a3e26caf21e204ab8e92a632ceb0ab15344c97032c668670890be594eb4dc3889b93e33caca461ac4189308e0618eb4948519653c8990e13713730c408fe52ca795328260c5d9d643c67a46604ac9132621566884728c244e330e0ab19e928cb2b224c71ace0a34dc3186b13a20c498471c621d351990c513e21c31861ac657c5d8b34dc9f861a3e43c3ac5cace33c2a433d192be58c899310fe688e31dc4b85194e50c44d071825f897861ac614cad891a9e5649590f2621aca191313629c4b93520ea3897851a625248c93928e43c838c11d23ac6193534e2e49ba762be4e4b993f29e33c2b9672ee51c4b91326247c8386694e8d87596d16213617297895504264a909295e388a717e30426c579961361d6a09c61715b4d90a09c69d83ad393145b5350cb46c4fc9d9351714dc2ad070894e4388a10eb32c4e85a4c346c609d213e504b58bb14e1c48d90715e668668af272a184e4af2da3648f8811c646ccf12f06188d1dc4d86297e20ce916d62430c3f16d1c4a089ba6a25e5496b12f38c1e4bb0c546c2fd430bb1062844a8af17e608a19a20c60ae2fc9b0c592a55855a3613e9784d8d218b26c8d98626e50ca3955169564af0629c630cb38e93accb057a5e46c3189530659c5d893106274538791625d49c8cd1a267a628b822e345890e35ec9fa4a51c8d8a0a6e5e49996d15917220eb685b51757c8da722da5e4ad95524a6c83aca11223a4b498a2829a82ecb950c3a50f2264aca89195f413e5988113a26c172518a70f24bcc08d12822ace309f3349f8539592aa2cca895b282524c3087986608cf0cf46c3acbb15932d0b)))
(br 94
(br 108
(k 8 23 0x1324cca195f21e24434c9198626c9d88d9ae2829b84e4cf4d4988a71d609715c4dcbb13e2b44983881b8c35048f1221865f861aa60a923ccf0a9132698a0892564152b09021a609334d4118631435d3507b5642b4eb2e51711711e4c4b38ad29e3ac958a322610e539560359d6778b10a58b31623ad2526a4ccd7182264264a30b934c9d8b399e30d0b1670a942c871862b44f9692ba929332ca5c4519352722ac494bf0cf4f48993114e8c83e941322654d48978c14c42ad1908f26262caa941256b58a393126a5684f5412044dca093208f35c75913262928a0931664176be91941c4dd23047a82248618a707d244d499526a27a8b88c81da6a9884d9462328989d93209b35d2546c20430c62861a623ac4d9561ec4c907082ac9ce10a4c42e51b2e250445c7113547c4c88f18226c518156a788318223cb1a82778a0a0e44ce3)
(br 140
(k 8 21 0x1861ae8d93b21e1b66789715e27c46cab8af19e4789d86d9ae264b0913494a789a9232629985f93b19e2ec4989193225c5194320e4d4b090213b2a4a74d4a096113d4dc53c4916634c50c9f0c15dc9f9530c13bc172778c51b657c9fa3632c46c9910f4ec2a4cf0cf28d0b02bd3b2266d8b31a627c779312ae53c8595603f946898bf13e2cc5389b91323c54840a9e15944c418b330229c85861a6a5581d88214e4e45513b5042ae44cc14c41664c8d228e4949b0ab186314598bf2a21c44e5130912a42ad252625785f85fa3630c929ae7382bc5c9b65649888f13e26ce3)
(k 9 29 0xef2ac35c8992523e5f91f1761726d8d32a656465836cb91d6928bea7a8b860a760eb45d230ab2824ac8f8792c26186d883a2ec08538698839ae3ac24a2e44c9293b11748c34c9297d14e30848cb930c4688b947276604918c30f217436849224b14e44082864ec6189f0db4d4b92463bc144490711f4c08574e45a4d31522cc659320be9d6172a08b0a5e23d39091982132224c68ab2ca6190f58c2e88132a53c899352769b8282b497230c899bd302654be95714648d1b0992443ac8d86b17623c538b09ae5086dae21de11e30c9b8acabe9c90f0924ecca89c95214e6b89110246ce70590186758619a62ccb915e918479ae1329a9610778b348c9f95617e3e8a72261b69d8be9ce53d3921e24440969142a888f85897e44c14e5ca4a2ae9f94727211e61858a3625c6b85c8a71ae9d8cb1821728793313604523c46c3318a34c2089b26a2ca0c20f21b697ace5c9351865685f819ace4288d92f14e2a44fa7609b46c750b943c36d250b127243cc11421b665858cb913616cad94f26a54c698c3196aca2e1de066608589523124789c9360292c47521e0b2a8860a4a2a24d4a111b314e71372cd3109312215e2fc4288718a6d86911a22436d591392648986da0e11a8785394215e478ef13e10e4d8eb38c4d446cc315e2a4cf0d72661550b)))
(br 88
(br 115
(k 9 26 0x45c9b89da4a664184538c52b233a6185490f304305254bc09b5a45d46d3113124a48c9d90b26a0e4548a72ca2ca2ca6092b1368d8b28c226ae899952454c609331331824ac89aae4947113554451c4f4c351c4da6229c4c4db0ba24c305172466a4c48508a927621c36865082ac88d8c24d4d89414e415d4d51b11e51c979512720a42444789f136664518950521244b87f0c21b4b4881504ad11b2a6838a096d1225442ad595f4504991122740a3aa65193b4e457889302654669410a9a624ed2509b925334990890e24085493a07f594578a914213a20a0e09b4e44c4cd46cd10b6b527044f9650e22a6518990ba51c2341314d58b10e2649e9534bc4d5a90d7525d90eb644c08a4b1226ab4898a721414c5991650a14f49b92b0e24ec5689922626c68a361ae28446d4148c674b693d5f424c44c8f41c2fc4d8c349423c644112044bc52489832a625944d9532ac234290822849c8408b32462857d0ab1864c45d08d1824a907564d9)
(br 133
(k 8 30 0x1867492525a50c10e6ca8235d41152304b49712564b5631321d223ca7a2e2fa50ceb1634fc5049f2a628c4e89b92b29e2ecab1631d653846cd71d60ab5c4e9132274478a727e59861a5e0e925628cc311e5244f8a12ce50ca79530ef3ad590b4a2e4dca09b62b29d8ac9171492e44d93b13e36cc50d70b189f35ca989d2564fcac9d26982b4d926e8787784a95615b30cb59594d4a193f29e4ec4f89b93b2b26089d0a736c879531a6a88618979d62a2879a213535ccf0a19de35c6789f26a564cd)
(k 9 30 0xc362c44c8f3644e8cd2fc4796d18f58c9d8ad26a46c495392ca59c4e51f19a14e7589d13927643c669a925e4946289b4dca7907286172688c10d926e614a18992361c4d4939182a096b45c2e6a9874ab65044e87b15a47c8d8d70a90aca5e61823cab334d48ac9b22d69c9131ae2bccf034c4698643d2f6643a49f89b4dc2a42362769b9862a430c971422bcaca2e50ca788313e9a88d8e226a35cc10779862588b9371724eca1a8e19a2bca34c41d25f8d724c27289afa262a894912b1872fa1d26b97255c9291b1494dc3a49b87525e2362fd6327a47d711372ae8b86ca820d758cac9820912fceb19a1d29d8519a2274304af21e1ae678b98e918b5645d90f15e1fc6986ca3e1a26687498a56c5096710653c4faa691822e4d49d9729c84d53930c4ed252261354e5510c22ca53844c92a72ac8559395c42fc60aa627429c7593d0ee2b450c792262fc6185f97235ca38594a0a5e4fca3a7643c2e6619251561525f8b928e2caa089793e9b833d2f172cc86b93b23e51c8788f2a6a4861ab225e9c84788115654cac98226c998568d727e26c9b8b492f1694dc5785d50c9281751b2a46094714328e9c83049293f62ca1ab28ba62149226608a4a3e4c84dd3912e29cac8cf0c128629c87a5ebe813e5c86d26e29c518eb0c244d3941c35c35c4889b1822864f49cb163ad1713b5445d853069a6e3144d93d30c41c97aa60d745c9eabe2a64c4665592769989d92f26454c57a4a2b23146089b1d635c61afa2b22ae8ba461ae1069da921222d29b9532be4e44dd2513e0ca578691372766b865d3b14c8788ba3e5444dd490c3664be861a4656445c5f87f1761c4eb13613745cab0b3a6e43d3308f9864c830caf44c35c9993ab886b88b9724ec548c12262ec2e4af1562fa4b89f0b92fc27c5f97d19418a4c93b54c2e4711534cd353a4db)))
(br 154
(k 9 32 0x1b2166778629d6584e95e4ac98225e564631a63347792b226524659510ef23e2bc668cb4643a5530b91042e4611173142ac1f4811463bc3bcb921e3349d8af182464899322d244c8c94919a1a45989917e8d87484f9324bc5053713d23243c5d09931446475a92182348b327625c1f4d7077a3251c9b8eb0fe1dc4b93b1ae5447525621e6c85387745c4dccb13b46d0b040a2e2327791329243c6588923e54c12240a462bc5d8692822ccad0919de2924ec658c12ba5b4c09692c29b891a363528b860a8254c524c8a3e44c8d30c62c8590f2b23ac5f9531322bcb0847c5f981176618d715e2351729e04fa1618ce928246cef22650c8392622e3bca98eb2b235c899812825853909738c42c9d0ef2845485651919a236919390a74bc8b9072a26785a4ac8304a706d2b43d8bb1d620c8105f2bcd484dce91065590f055986669430e932c3047509115a20c5c9b238d172f21c4598a313a2a4509194c446c5046188c89115728c4ed5929e544810c31a430c8d13e2bc13114e55ab29797b1191132044f8692a28388d93745c50489a6643cc106928446d390ab15246c50891352604205411d6334b49515f411a9885388d35c1825586094e28c5f9863acd913a738304c315e22e538bf26641c65874830ce915a6b9812a644cac8ab27615e3a45490f0fe33d310c204897e5694e14e30cc50a93ac504cd1414e49991a0c33a42bca730254442d411d6314898a099a224b499d27a4ccbc93917421e608a1a665643050727229c1ec610911c430ccb0d25c5190c117e3348b8cb2e225c2e8692662a4a085c95e314a88609124e4569c618213e5c8a31521725396312f172578b0a1e5d432c712920c141d410c147c3029b9d618a678538c10af33c41cab25e45ca891f3349911b274db)
(br 58
(k 7 23 0xc119a0eb344668579822ece71a632d4111936c468758b93644ed1311913a6b82f2779c342c6c839c9917e1592fcb19721726b84a8a310b23223c991ae6089b9af45c3bc85a9247c17e6c84c9a2274669d62c66586c91aa08246ac9323026891b2321443096d1729c8db30c688af30c7191b0ba28c4e93b1594643c8db14e2fc5d88713b204b691319a35ccf0619ce988a1)
(br 97
(k 8 27 0x5697213b42c918a3ab21b255d1716613e499821b65f89d1251de688af0c139c1029b8ef1171a4738a315e274d48cd166102aca5e24a8f842c811de02a8c9d623245d310b91ae3046c8a311918252c5199119a5255f25e1ae858b323e8d8584c14e4364cb049ab2918c115a2749b9de09d39cd11b226e7584d95945c4b8758ef2bc26cb311729c39c929391d225c53a3227a2ac4e8b09331d669cb893d13a8c999123524598970d14dc8d8d942c14658d3717242cbf8cd5944fc6295129246c9b9192c66585454718225cab8a71ce4e46ca561822e447a1e1728f88c9b613e5053b0ab15e365132641a243c990d148ca392f2da4ec3c95327246c6b91312b22646c6b96d2326c91f22e4c4cf)
(k 9 32 0x2ac83866a4a4b4858b33162e46989295336c7196128632c1ce608ef23e27639d310fe35c2acbb16634c4e850c2b5171ae42c8f86915e6d8a79de5c89d8d71d639c5d8ef0fe274578d341c65a820aca861c49d9b639c98a5e1b615604c8ad30457a8628e47c5da326d8608d21324d8409a61844c47f13a18235d0b50465aca11926427e5651912a2bc5689125e46c4e9b691842cab16536c890668d710717e738cb504718692aa5948d982d883050753c46473b5209939d990e76444ecb90564812be4fd410fe2bc8791f4941f4738c20cd39c62a9216335cca93f27652487823d4139d0b2d21aeb08564b9216978a70839b647c4f8cb0b235c388af3528b86b8bf28653c7192f23e3bc3f89d1a69881071aea09823ac3f90f15e6d8891961b64f94909939c539656240bf2e4db1ce29c929a13125f4579491661a4628cb244a909112517e09b1ae42cd492f12247ca894936c264e71de608b315e132758d32d2a087919522465ae21072e4858a32e248c878ef0a93ac578cd1667488b9420c52e48988c9ce4dc8f92f2462cc308711423bc3f98115934c658eb4e4182738758609ae4bc3484997638cc08b31a62b465931172a09b216626e578c10932fca191f20e2ec718d31962e4172758cd17e7785fa6268839c39ca0a4a4c9431960cd4652314f4bc505392c246c50d0b0bf35c36d3122e1762b4a98ab2622ccd9142678225392163ac698cd16633ca884104091b35c32caf09f3343352f0e21ae2c94f0c226c4c89ba461b6859391663ad4113a182508a70db3a48d))))))))
(br 140
(br 142
(br 113
(k 9 36 0x45c5d89294e1264fc1f9820c150d0f0a621e8584f8f60a1a1e5ac9d97f2722acc113ea391f14a1162945d89b2ea304539492ca544b194b10e2ee5592721e1fc8599621e266a394613f494ef06ac8b9562945c83f0ab314a193e47c49c5390e23e608a3a1e095226559de2f6156758931223645285914e50c628a31829da0e648af04f4af112438c551c3195b21e5143ca0e2ec3d8839de2cc0fa54c98a9651824c6298b10a60ca28d6544598bb2ee59d3f0fe28e539592c24ac2bc8f89f50c28d330ef15e55883a4a28e938c785790e514a89330f218254498879266a39830f627a7793f4ec09f674b38ab41c544ef10f4943f93344c49ca197e10e2649e92717e304a18a532c28e4f83ea261fc4993d1b241c53967262305170871de27d0b2f414e839392861e45187f31e2cc2e51f11743c668b50872ec608af34449c2440e25ed3909950c958a3a4e63c4b50f3449f9612bc3d917316192928a088322645c928752f414a578ab0fe1ec4f8bc90e14a4b8830bd29c62cb086910e1fc4c92a6585284e54b3446491712e8f8790a30ab32c579122ce52c489431252ee8793f12a294b30911472945998f1126849a9250fa5a845d772a659c9d91312e21cbf1070ab24e9289319622c4b91717e4e4578b53142644188912645c3c8c517e2cccd0d104532d3133c26c254ab2ee58cb38772a61ec27d0f28e1744c4a30fe4e4a186124e4cc41d1f22e33c33c8b9961465e89397e0cf324518bf29425c659711561f4838bb0d22f45287f14633cb5049a1e4fc1f52514a4cc6791f0c25e46595e0bd22c9d85da4a49c308cb2f269c998b52e245c3044997e17a678e205919ca18bb0912e49c8471462bcb394e24a26c9987b14a32c8b855a0e2ce5388394624a4f971214db)
(br 92
(br 131
(k 7 21 0x34c204d919a28c6095114e2ec55b1a9caa250c9e8a8a76644116504bb3042a5a717a173505170a3494504b50bf13e558a294758427c328548ce1a46486122e2acc513627229eb984385b2141099f3125386288518216a5f9226d84395127a594a38a512224c309430ab264314a886d82350ca294e132c886c8a718a8b84f4bb0bf5146d8294bb54436547132a09ce0fa29c5a8c93bc24cd1)
(k 9 30 0x22621c628d30389ce1b62ae39d511665289c9320af9831c4548c51662bc53a728f89c8420e2224c915617e29cbd0f21321f4310625990629c9a12ae0e4ac9411926549da621ce878998a0abe56ca792d28e44c559de3064ec6d8af2be21c558bf12e32487aa6518538a30944d86d15e9c84d27a3348b89716a2a4598ab11f2fc3c8610ea3645d8d33444ec4c90207118d504458a90f20e2ab9590722642644128c1c4d9112314538538af1a6314438c21a42646d90245c266a18ef3321848f8c5324850db1a22645d8c52a647d0b0bf1922f4910d15142261de21c649469c9171a62ac408a79b62ec9390b58457cb08544c512335c7f113246e08acb4214e53c670d71ce3d86188712739c699a10c24d46da1e1360d643c991ae998335512864e49f048aa2d8850c99342388b09761ce264af0e72fc36c204b09ae6c49d8c91222ac5e86b97e5180e4878b315642c3e943214d90994fc215170d717e10e51857ca330c4f9430f6334698bd1322b28b85f9922166d83695ea085648593225c5f8d915e2ec6492313d2d61849195f1561fc9f9271b22ec6996668a4a0630a30a22644986335c55ca7149664ba9862265ccad94719a1b4628bb24e47c9f29e0a747d3915e50c5f850ca30ab62cbe89916625c50c35939176146559130a222e5f83ab321c44f0279ae1525f8b31464387b0a730c13324ac58ea156cc8b32b214e4c93907544c28e35d133149f03a9263143695e2b224c389a721614e408c31126646ca1e73843c4b8a0a3e4ccc32be07524cc289b1523146695927c47cbb29e23e9386322e4e43694315e2fd5304cd0f06e56c4d92b2ea618a32b21f42686307945c27d1316a1b4938bb19a314578bf58425ab087d2ee59c4892722e2a4878b08ab2fc18ca32720bf2764fa860fa4ccaf1361173163a9532ce5a4b694115260d1f36cc1))
(br 85
(k 9 33 0x22c9388512a338b519a34ca386492e272ab8892d624e4e4c52a6302b087b11327c33d1715e18a498315251924d8eb2645d8d09b2027e939864c8c099e928bb1d61d6b587b10e2546d8d917d39ca726227e2cc5d94724e0ce95849a262829c84397a25c3e89b19213e49cc315e1ec30d612a61766d9820b54f4428d93162ec8589526277833d470ee17d44ce715e5846490b25631460946099b163649e9412ce664b58b08ce36cc12a62f4618a713345c55d3f1533bc688a306733ca297e24e13e8b853a7a25ccd8abb0644c3f97712751c9195f17a1226d862a1617d24ac590b362504899492a22a21869e91314e49d3f08a48c9995f28e0a50a3245570c94e422961226bc99e19a9584fd5722657ca396b24a5844f89b22e674b18870a53245e8db53c2fc4b82299e334a38a74c455c4a8b594e598584c91a24f4b18bf10e5799627a304c8951282254309790929411de1ec65aa26489291213e5051716a18245c9eaca1d619aa8932302a98608c91b65386297a1472054506498a192a38b518245c5eac21761b63e9790c22545a8a903e9b65049e9792be32c44a8e3bc87147244192a39a207d5e41ac898bb1462a2be98b3242449516a0b62f26495214a3245488a12a2a4cd151314244448c514e5453d33d07)
(k 9 27 0x123106196458870c624c6992226c758a39ae1132449f0c524a618511795049c9323346d8bb1132f421c5e9b20cb2f4ba87d19a2545d907544186bc9a21922a42448b84524a57cbf12a1ec3c84c96a12e5e85e85e9962fcd713d34c4986b96b36c2fa2a2648eb32d431763bc4f4504db12a5446ca0e2a24ec324839522f5a110709f14e48c778bf17636c83a4ac884c9a209f32c17edd8970e22ec5a96310e56c4c90b17a2ce2f46593329c30d5f3042f4658fe0bf1ae60a8612517a6286ba165e45d8872b655ca395f1251fc3089313228ca906094736ca09252f256c53a0e14e13e50cbf19318a28a928609121843f90745c314759134ec65cbd0db2a232c8709518a42c990a91864986586d94e5199220e30cef584304bb2166b89b12a1ec1466b8611d64b86d8fe0f28f83c92255c24a6d895122539171120db114c90c93646885d8938a31ae25c3d91713e5384fa3e2f45f8b50fe2246298624a114858831924c8a18db2264cc6c86b86b95743cad986314688bb0c345c35c6197e1ae7587f24c1262b2494c114e6d8d91a283841ca893d2ea504619b618a928d122e21c6c86194e55c4c91f216b186889920e5e49891f2ea2544f8839927785e8c534d5304c84532c5f8a914536c5194a0c52645297517e3244a8d139c81))))
(br 115
(br 100
(k 8 30 0x50c9289393a9d8a8a926c449d8d2c64fcc092b0a1aa22ccbc96324e5249f9334dccc98b0cf4c44c55d0baa0e1753652509d33c30c5d0e21864c8549372ea1f4b29822cab689ba622cd411370af41ccc8cf0409762bc3e8cd276928b348c13b2bc938c1594989131863354713105da869da5a2763050b0a0a4a1c4ba89293341c988ba9822cc628db4d49c8688a393741c4898b2ea68429d510a19462ce9c89d94e2b2969a14cc20ea1a6a5453906a62c9f9b11262749387d3022449686734245c918812ea4d4388856745044087d112264488d1494598be8a1ab2624689633025b49a9650fa8588389cb02524ab86b24a628998bd4c4b90811255054506c97e20e678a71a2304408910bf2e46189d8cd2c6a38678988d92fca30a2a166d85f8d949c59433d3544c44c8592317e4d45c8853151b)
(br 94
(k 9 30 0x4e42053d0cf2ce4f453a3627246d37145266838568690941c4a08a732a514053a8a164810620da2895916628d3d0d250457b021f4209321334f4490a91435158d0a993923629d3d04a11b2a50b030c81604a0a8a3283914328a24a9b939544264264712243a823d3d0fa30c4f4971335645989915236c29ca313d43c4f84fa4e06527a9b8db2bc899820ad54436d0b1462141c8c120e1d44492217620c4d8bf16641c104a72ac2044c444d072a44898a0c31ae49ca293921c28dad2864cc505313422ceb88518f214135cb295b2c65b4959332625c4529436446286b94541c28ca294357420c999172ae50c35d070c120462d89181494136928a9272a2a7a272236a089129e2b4999512ba1069294322e2ca8397e0ad35ca28914d426a4587d0a330c8b89a9822728389da4a899b210b46c2829e95149442d330ab41c5f850c6b8c50aa9e8891435443a91b0d616c3f8970922bc4284129c9c846c57aca1c4a08a34c50721e49cb19a531a714b491b2da0d4388a528e57453853a6a6849996533a2825699110a4e42b551071282988a889a97e146a08b321651c4f89b50cd905195326a538539514941e491564b9)
(br 154
(k 9 31 0xa19464c45055727a1fc5798124a1812865194718a4cc67445a7a6b9952b251c54d312f20f2628498832661f475a8615f2ecc325a6085c85ca7635c9194528e8d85593344c810c204995a9e8af0c15d4858b322636c3c8e20c50fa60a7207927a4999a15f46ca18a70c25284b8d20a51465c8af13e2ac10262a2613e9b85c90e2be304db08156450c8d9370fe22c3097924a2b4cd11b5142b4691ec1ae8d93a33cb881d4ca9171565c8a506b89d2051b16605caea19c5398127a5e4812fca288d92544c3086089d1c4295710a54c41724098a1a44c4ad2726c82aca195923644c2b4c325a1a4c094519e4948114a2e86c8124210aa6240d65c8898a31f46b8b6a361ae2a87049f50c811a1334685b115e6085c8a2294208604b91c49c89d0d25c4308608ab0b21546689d0c2174288691b25c4ad2244c405f8a63a8c30ca609313645390b19e27442d813225c42e5590e2182668a50bf6c444cad0c136c2b4692441468d85685d0fa1a43d8793025c4a29310c150c6785194a24445c5588728a758628c144c812722cca90ad0b913d1723a8d718a6084cc811744e8a50d229e1762fceb50427e2fc4f9d653c8dab6282a283059110e488608a724a674c08910fa3144e862ca197e314b90b95142e4690f62bd590c151c3045c96d2661724887110e89851ca51826d8608b9334504c094719a3142053d33d07)
(br 52
(k 7 22 0x1aeba8ad1b65744898912a30c2fd3d2a4358db216244ae8ad11b13a5d8712945989911b15e27c5f8c3176668750cd1b692a822b69c88918a06ba7a13253cbe8af50c6188719a4944950b1075143a88593d46c2ed395044485f89f152274859472661042493915a1d4d918a5c92d)
(br 82
(k 8 23 0x388cf13b50c5f8409760fe6c84c9362769189193b46c264a911b244acaca15711e514d145cd88a888da76d08a1b220d113a5f88932a28a50c9685fa76679a12a235cbe8a98b951c2bccd1b22a25d8b28cd1b29ea0e0ba91b50d3b32a5744792319e5144ecab13945d310711a246c46c991391b24788dada1328b8b293a165344488bf1664c55d15d48cc597d5c49c9765e42c8611392a41c537102624ba8a191e24417634461aca62cd913926454ccf0bb0a3364ad8db28e8d85f45691b5956d19a0cf2eab29b1312644bd93f15e27cb694f27449c30c478bf46c688eb2f65442e9334f436c2fd1b1b2a285f85c8654610fa5f89c9b25d82ecd913c3589507128c544db13951c2e847956236204cf09d3444589115e19e4ca0ea082e4ad16514150c558cd2b245cbb1a233d0b)
(k 9 27 0xa3345252ba4f4a189f0d141c2143e95213a20cad0da0d141d3328e36c27a514d713630cae95912a494bb15f0bf1464dc3e8d141c28cd90ba93e9286c95617635d1b12530c286499b65c8ac8db15258c359332363bc9f95d0ba2744a8cf42c50c4ccd71174c44592710b3ac4389509336c2ae5c8a30b927c665531332ca3ad4309f4dc21c8b12a5d85498d46c55cc30419560bf11c359721f4778c88aa1740b53d08b5b48d895364c104da16236678ab15e50c2e8930cf41c28c75a6613a59828c59a162a4579820afa4a5c9b605598a2fa0b53d2e20c1204d10c5244518b315e929233345c8c54ed7d16930c4a9a115e6344953d13b4b4a2814e9d90b35a9298d2ea689174cc57455b2a24a448538c5174246ca8b327a174be8af1863149daa20c34f45f52513d216c89373425c43f84893a22420581055a7a604ba95d10268840a8a1822e5511331de30c4487f26e2169e94616691aae24a174c69952fa574a28db0fe2bc6194350450d470ab93729e4ac8792d1b649cc12465043f8ab13a515650a3923282608aea5642c9694524c30c30ca319a24a578a918a4b4a390b2ca6786689d24a56c9e97913b3acb39131162a42a226e5c8790fe6d9252660d6182d49d60f61e86d839244ad88b314438970759024d84e87f28c0fa688c12bc3158b03acc145c4884f1721fc7788713a2bc8788b2a2499410b948c1f443896a2667a0eac93219e46d39))))))
(br 133
(br 100
(k 8 28 0x1d26183a53719654c30d452f25391732c919532d620c3e95b62c28d6709aab229c971672b6b192b1451968f94f14523e7589289719647ce30eb2a421e53a762f413a7494a1822049d8eb29e3a54309f2cc3ac8b9761d629ca18cd17a294db0618b5946929652822ac6d8bb28e47c9f9721963346887d0cb2ac4087b33c5145c94727648cb38931022ac5d98b12e4dcb189b1c630c65a3614512a618bb0ba8992ac6085597654c3d94f13a1571dcb3867186244609d625ce91253345489692538c5e84b8a72d6334928bb2cc3345985f06657c918ab26e11c4ba361513a4a094a0bd264cf0cd2e4ef)
(br 94
(k 9 27 0x17d3bc6d8d358c878e328632c2e51f0a70a525c43ce913e494494b926a22ea08544e914a4d4489de24ab08c0a36a2857cc32820873bc4f98214e8d8d318a1864b96521e38ca1a7613d0c346c3e86514552ca98e32764c9612ce494be96d14b364cf0c326e46c6791f1c653c55ae22361824388fa8226618243ad65fc265712861822aeb68244a916a124478489828d840a8604cb0248cbeaca4cc9d9b1092545454f4091264a295d2c24b462a362ca2c2a098210ec8ace10e6c8a08820679432b4538a51762cc49a7a1d4628890ad2e2549950c15f4968490e23647902a54146c46cc125a544505610e225ab39431261e44f4a2afa3280d6a08790e23bd1b2e42041755326e1d53d0f24888d8822e22697732a1f42454509959c29c3a89f2e4515a1072584388428a591e2b4d917728aa88a09821222e49a99513e584c549426e182a791e1528f828b2a1fc59d231454b4132a894732c3a90f081494634928c51944f4628998d610a3f8c30c11165d95d2a224c514a714a1c43aafa0d2264490892cac48195374d41169291b10a5c9b60e22821370fe9e95f6049a8a2a4a0e410647c3fa8a4ccd913d2e2879021813644114130409e6cac227c5c430243d655147793d13e304209952245155102147150453d371322ca1c57107146c9e85154120454c4947122e5fc358a2a6e5b58104d902b08548890ad204929821121346c945654c491e040a8a6c852a7a28a1349ea4a2c29a83905122457469124e935c43ca3)
(br 154
(k 8 32 0x3f8759de4fca392b0e30b93bd571222cca28cb1a627e2b2ab818aab80e5388b17d25c5694913e9b8610926649596b179306b08d943c43c6b8fe09f9029b9d22760992b5370791ae4b4b903fa6e3a4b53bc13743c5da4a51c9f97d1de132314e91a42ae778c118a2cc9f8970ce2f6659561022e51f0c508f93274a8a0a72649595b0cb3147786128235c8f8d9274c30a70752accd0749861ec718831de5289e8cd13d35c9da3650c35c07135c991465c89328a3a4568a90d25c48d82449929ca084c89f25c29ce311b294db14f1ae0a730c55a3650c3a8124991563586b84ca9e47c8793f0aa45cbea7a28a6d96d2b219a51830d811b620c969912a62d43b84d2fa2ec5594a27a43cbe87128628ca78db2da186294a797d2362aca0a8a658669c6364cf)
(br 160
(k 9 29 0x2b41ae654612ca6795113a1d42e86d8eb12e8f8a291b28e25c274670ea1f48b98615735d6311b2ac53c5c96b3bc0ea2cd4f2664dc718919569e84dcae93d3bc9f9472a634ca796513a5144dd1707f32c33ccd1c622e5c9431b6ac8a18ab9813bd3b0619ae4989d88d88f19a28cbdaae5646d8274cf61c488772ce51ca993708d9ae4dcc30288ba32c5989314621c5a8d319a2ec5493b2a629e8d9d219e364499591d62a47792e0af9867493e08f3a51708f13aa18959c61de29e749172564ccab0cb34446cb929445c5a89f2ec9b8931361ac488a336c6595714a56c718ef0a3364698d10bb097052a8a1745a9ae9b81d5253bcb594709948c3bd330ef56c35c569961de4a8ab94619652c9992336cc31230ab9ae928ef14a5c8494d7266a186b8db46c3bd2b08f061a6e4fa7e0ad30c8d8752a6274529171a22a45c88d98238c6594347c1dc6b8d10532ec68ca52ce25cad8d310638c1f87b25653c9f91b14650d3b036cb515a45ca5256494b09670cb2ec59cc30a5564b68d10c34eca18a333c81)
(k 9 36 0xc31250c332c6793b19a2ed510c21a48d9890d6972294668d72762b48d91f0b950c45d610a533c34830cb927e4eca18d723647c35ccf0ba0c42646119a3ab020cd50c4b93f28e45c6b8790d26248db2a2a2b88196528cd17635d51104294a912d099544548e20a50878b314e21e9b9510a716622c9d14aac91f1ae2b48d98624a4388794653c9d8eb1c60d65c8cd2642e5950b550c49811e5299646c919b623614a46cb097133ca92442e57d14336433c6592328e4fc2757d29e24c568e323e46ca19a227e18f27e4f4da88b3162e4498b530c5989f2765ad0f2b64ac43d4f13732ca98c519a38ca198229e125096a4a4eccb99f28e53cbe95f26e4fd3d29624abaab227c4a96110e2b5172365589b855848a7a32ca58872761ae6994f16a0844d8a9286b295313b2ec958ab604d88b319a1242089d0a252848ae2102928a28e208f35d5121e156b08611827485c80ea1823587f26468a6e5fc23d610b32744a8b92fa618b0ad62c267945091937294e9176334ef)))))
(br 139
(br 100
(k 8 28 0x30c214658952ec6c85d19a1865f8baa6213a29d430bb2863884e857996678898c513630c990c315e2fce90cb3045398666430c9d17a2a430893113364a18cf0d21c4428af0614e46d8d12822ec5745598213a8389ba5aa38a085da4a5c8a1830ce94dc684b947c286928eb54c2ac504c114141c2ad351071a45856b15d50c4c53909b94e2bce90b39865044fafa2962544d8e92fa24c8393a196274988930fe102678a751441d530cd2e5330c509915d314565312d6c18c1ada10a96898b1224aa98a71831f444c43ab659c2fc514cb50c32c898692a63353315d47c25aac95d23e335070710d213e2e4812823346da6a2ba4d49f91f304e3)
(br 94
(k 9 28 0x26433ccb14e2bc4d8629862ac1e4110a754c19832c9927c585a104c93e5483e89924c624d902152d245631072c24dc558c334232cad13d29e38cc1081182102b69d20cf1c62fc7d28a5b4528393122ad39145182644969953025b45295d0724f44513d26e49c9d9332ba214568390ea4b45d8c5112664248ab3422e49c8e91b234829c810811e44286287234c314cb1333044dd1f1611c43a86097612654d3d11f24432ccf0e90711a4d91392ae364b90cb172684368ab3121c42b436a7210462a8a27a36ce34c4315812c229cb687b2ae50c5d9472a4265b12661d454d3d13359410e89848a4e13e6c4c48971560889b17629ccb09113e2a47909130c314b096368423c9326219614e619d213e2be29c43d3330c488a99c636c26caf30424a6d8489a62c2718872625c87186094e41c998b09365b411d2514a1a423c9927a314c094517222ab23021520a92459113e659270721d4918d906b85391e32c35cd909da7a53c9197713e1c49960427ccf0af1ae585914942acb09233624dc438bb14e0e4d095a27e2b230c8f29e2ca49c7d1222b24f81c95e35cc108124a2b2609d21829cafa32214a408ab2c61329b8e33426745693936207b2e440ac210234856a6227a748b08ea15a6c86b8db10238cc116123e4c4a284098a1d49e8bf0bb2ac304529b24e45c9869a8a98d718632c4f4839c64dcb08b08e327e1fcc09b131241cdb0a9514182b098b122174a995b1074f4a287f23e15271871aae6244389a1b65c8b08ad0b919e839632fc2ec719991223a8578569725f4a28310ba11e4c8bb1b63526095d4e433c71a4a1267484f9311561725f84f98634c438410e920456d2510738c35cc136541)
(br 109
(k 8 24 0x1071c65589b15e2b4998a0a3e6342a4568951362bd4314e33c14341d4114e9e8584a932c2b48396117229c7b07b2245956b0b914e6282b45799e4d4668b90cf50c33c8788f38c24c9998223e3f83d857ab24483d94e097304a28510c208f41c7b0cb20e4899b3149905393234c678bf1762249e93118a3053904c8c52e4ac8b0982618ac8c10c2634bb8b0959505250991c60b6678a723e4dc62899ab226e24cc30992257101eca93143893117e3044d51f3a42d4989751432a42b49b8a717e4c49126a1269c84cc2faa3aca2fcb919a2ca678839526c4ba856a6e1526582d4991527184c8ab2442ca5c87220e9ea8216b2ad71041ce332d590990cf32c750811595c4890a7163264c308f9864c429cab3a4a5)
(k 9 27 0x9a88980e5132d49924417e548c514e5f49e9252a6274274990f26b86c8899324f4ab87924e4944507d1223645d06ba8234840a620698f62ac992bc0ab504ad20e2ec9899a11e9c82ac5fa822bcd10bb17e2bc41c8f04c92e2fc8788b26a29cbe8af1760842a4ab0ea658e8a86071aca22b4a14123d531412ca568890174568d2659b217e3349d0cb15a2bc5d88127c26265ab252865847abe47cac8912c65f4998bb1470ee1fc4d833d6127a9e8af09d29cd08851671044d85a98a9289b8a74cc2454733a24a66ab235c3e91f2644dc658ab2262fc6b94718a594568bb0e247c988d2224102629d224c33d3918100c499564812725c86c9392ae56c678bf1762442765b53d2722bec08248820fc4e5570c21d23899108113736541332282beaca17d4dc8f87110233ccb08f15732cd10999310a7244e95644e89c94115a3649b8ab2fe654aca8a1a29685f9412e4a505d91f204878af11229c2652516135c8997f1963a49c92d304156628c111318a35d612ca156ab8cd0812b45f8628559322b45a8bf15e748c58408490e224c989d25284f85b4558a716c38ac299860a720cb2051f0e90fc4f46091f0994e4529312e418a658a717e14e6c8929ae1323d8610fa4c45291f27426e4c9390cb44c5f8b919a1f48f8b08c24c5454d4c3))))
(br 145
(br 100
(k 8 29 0x4c46685d93a758c509d30cb59670e949c5d4950951c45ad8b061aae51851aa624cbf05f9965486591f2944c8bd11f30428cdb12714a6789b8a913a4d452a0e18641c749de2cc494af2721b628c428939964c49c92b1660cf49cbf2ee2ce9f8518ee55c4954512b51c9b883976314494eb0f61252565f9861464385f982196494a593f1821eca39270c26c82ec9987b13e9b8cb986254b988325626c598cb12651c32d3f3a47795604126e5195919a49c314b391f41ca297208733c749670d93bc6d8b297541c3653b13b26449cd113620e668b90b330c4d53f0b919a92883a8e3151b)
(k 9 30 0x9135c5d5310994ec2d44e95a236938af0cb2ad650b288a9a8244992a6c482286ca6a2f4810ab2723645293e1ae2a69aa4a13515646c594a5244938610b5152229a1165365070cb17aa885797d099334c58bd0839325c4a5262ac81c44caca68841d4f0548d9514b9aae32ca99472ce1664f42656513e20c4995114562c2ae51afa57441d6d0b34e42ec4191e12221ccb2ce106a99ae28aac8658aca0e1964c9672a628e9c8308992b5271451324e4518bb2ca2b49293d3440a341ca52ac21c3445489949ca589114659cac84ca7a1663a84c9074ec2955313a4a81051b0cb254a98914c428c438d12bc46ccd50425632ccf06ba963649e97709549c5d96726ea08cd1331b25f84c8a547c2ca2b54127c26e478d72fa14a3648115f2ec4393f24e2ac629d2051abe69c938bb28a1e49e91b2fa2aca52e414a9c8ab2bc49cc58af2b64dc74ab20cf265250e928a494504cf172778264d724a4ec5595f1de2bc4498211f2644e8bb1253645286c9960ad57cbf1454ec5c838a724c42745d95627e57c9ea362bc23e4c8a32da3bcac93133c21c4f8af1de60a6a272176b196b29662cc09771464c423c9f27608f4e5452b22665f8afa4e1044c4c512217e305250813640fe6c8672ac28c569721ae6585f84146c47caf14513e294578ad12628c2cd1b2622fccf2f4c3053c4f9d20fa5c8c111e314bb0861fc6689117a6254114f294a595f2ea4e4a495d24a20c2f6a0a7a4c4295510a51d4295350a33044f45a9122444f9ae1564c85da660912a28393613535ccb0a51022e49f89f0a55449998b0a62444d8c31372f46597e107244988c1074b2a26460a825c44e5371070a32e4bd09f2723a86b98a8f8a08a52a2304488751124cc6194713632c4c8a089935d2709aa3e57827ab693911b0a953d652ba2f2ac9675045f5710a34ec4cd25112544264ab0a9334579310bd2a24cc9393119a3145a8ad15e27c9133cdb))
(br 71
(k 0 0 0x0)
(k 9 35 0x998cf12738ca2a821aea79391414fca389b94643c49ca296529e18c5488324a22c519891264f55910e1464b84f0d22b45a95f2646b90f17e1ae204cf0a2a6ea3a0e13f2057108394e156999d21c62e87485a5510d2624518b51861c44f5412ec7190f12633c19eb29514e43a533087a6e9884fce91564e57114f1225c45389926630d2d2940c127e2d4718cd5645790f1ae33c699321949997527a5dc349712da494288710c518218c698a51c65b49e9332e24948126230c5c5391d415f294204cf59441c990ea304718a71864fc62a3609e19e5f8971ae2ac578752a24dc08ab294e3a454428ccf2ec35cc50d74cc2ca4c4a2881122678af51c49cc30a94fc60867a1e5e874896aa605398a838839723a4988a318219e8d85149938d6514f1a4305331334fc38c6793129e4fc7493350417a7184f1d2314539414944dcaf0b299e41c5193727e20eac8839d2624b89311822bd4709997e618678c543cc90bd0fa1c4348eb0ee41c6197524a21c568af1d25141ae4ca3e5043f89319e1470be47ccf11619e8385e94a1246985294628a44cbb0ea58c33d3b16331441c8999218a6085a8c94c43043a8c91266688f9650a557d370cf23e5f8628bb30d1b03b1523244c851d1b15e2fca79375841989f29c13e4e49287d282678690694f44f4bf1073142fcc12ac26432cab4cc0990c14dcc53424f8d0b4a58c9e84490e1fc698a709918447d3111f2f427c838e218a5588f95e1ae31453986182ac92509911b24d411a50716ed3311f04593e62a1e20e5044f4ad2665f82651f10e1d4b193714e5286249887d2b2224a524a4cc46c35d3924a585a109f314294a715e5d88391f0af2649993f21e4dc9288918a1d46907d15e4e4ce9592ea58451c8f9392ea62933324b9067a2615e32ccd0a941c594448612942bcb90d20b95049f14721e5749992527a4dc43d130c941c668bb1822865c883a3e3889b94e1922e4bf38d35)))))))
(br 146
(br 100
(br 133
(k 9 31 0x156658bb16628c5149ba3e2c46d8319271822c48f95323a28ca712746c09f2cd0f2e236c559170c129ce3151162524e707926e2345e8491422043888b0f654c3f89d17615661817471a924291d236514589de12e45c3c8a31ce4ac8e8a70c349d3b0915449d95f2462248e90f1465f4306ac99646c8f8b3116618a91761461e49b1621c48b8eb0f6214739a21491a246c46c68a3a1c438ca312f204911765c44e8db33c39c60c54430c750fa4c93b2be6846291d0990fa49d591562f6bea922f41e4850e245cb919a1460a338ceb05999a6792713a19e588779821de5588f9b613236d1709f0ce49c429431462749b07799a26ca28559d645cbb05193e5c85984f1de1662f87f19e73849ccf0cd39d2b07f19e6885848516238c6d87393728c548ef0b12ac274cf1dc26c55827a5e4dc4e85f32c32c598b909726e4d8d12364ac588a330d4115726e5ac9783bcab0c30d6554892c614d972ce20ca995b23628a8f89d0c32e411f224cb9865147792e50c51830d3b1564bc5e9cd12e50cdd8b92ec56c8f88949c4bc9b9491421695c4a489b2961de5097f65ca09671b62e4939430bb47cad8a33ac17647ceb1b6c2818c4dcbb2a23143144495119ca292711636c8f88b97a5fcb59432a614ceb18229c18ccd1620b129c5d97228c4895b53c4dc539661b64dd0f11f13745ccb0a0986264488a11461763f9271962f4598b94ace9)
(br 113
(k 8 26 0x10a3ba6244c60c2645dcab14e54c518cb54429c5ea6217e4b814e659222344c8a329e44c4399e14f33c77a7214b4bc4b87b08b33d1f0ab1734bd270679465885385f95660828c5d05d33cd14745346692755c9b82c429d3911f3446c8bd12f3051d18a555070a30cf2cc8389d15232c7589b1722ec27c6795612f33c30875162274758b92a65f8c150430665cba97b27254cb08a71412fa8394f0a756cc39430bf49c3154b2668e9372b29d8274564eb0a92445e9962821d6989762444285d0ce6242d93b4c4ac8eb4bc32c8711d29c4c4c1053ab24d8c1a362e45650704d952388609132645048e92711d33c7589b2869c89899a10747c538bf2c46344e8b10b156cd11568b81728f8bf1829a8cf12e0b947c3ea3a23aa28b094e5342e52f0b914e8b84f8b92369893308743c2c483871137504608bb0a721c879173342749781f4bf2ac3d90f13217a678b120e3351317b2a222e9390f26cdb)
(br 153
(k 8 22 0xbd0bf1d6739511b2a99071352e52303592b29a364e743c5257d0ef1514d46099a1565f4cf12336c8f86d92f2fa9388385ca92b4830c8393548c7798b19e49cbea7225e898ac97d17244d3b04c8d90fa2e46685d544ca93b2fa24632c9da921c45893951429a24eac9952e21429a8b32f2314cf1de2e44d8eb1864e49bac217115626e738a909b36c3d8bd9de5346786297b0f63455348c878cb28649c5396128a44d311530d924e3169c9792ac5149ca4628ab48791395f4545310ab2a69f8b90b9196614678a747c36498a1e262778a297d26273a3a15636c4189b0c61ec65927226534878ef15e4ece9)
(br 143
(k 8 23 0xdb4c448d45122151334cf05199a5494304fa8a8989194166454cef1232bc4c4eb09f17e1866d89714e2bce9091a62d68678a29791de61c83a46d0898874a8aca92708399e36ca0a6a28a11a6594318a3a51715f05f98650ca5a2e13e6d8a0aa2282438ef0af1512fca19572b65a4a58548af36c4b9d6262668618ef53413aa0b0a17136c9189f2a657c588cd29a4482755114e52c589a21b22624eac611293a6e12751498a722e653c838d131a09f1326c9415149884f9b68e83a89923a03fb126555114f2269a89ca4e28a5893114e474db0db0db2fcbd0274db57d1711723a1b62088950c474a49451315745795520e6297217949d1b)
(br 116
(k 6 17 0x5c83ac59a6e21c938b915ea89410af2ec408b913a1765588d15b17258855aa62f48ba462043590f2fc3bc758af24e2049a9170db2e48995360c30ca71174ecbe91b)
(br 173
(k 9 27 0x14f41c59a3a59cab97b1074d44f92b2a226c33d3f332514a18678c50f62446194313e564cb0b9a36938679492be27cac9755f4314bc9070f22ccb585f97626c524cd1391ec5252b2b24c4a889f58433ca794b29a5f4b595f28a564a889f44c5789896719e50c2c2ac9832ce5f5271322623c8988bf30ca98988cf2be2844c88946c32cc514152c33ccd0cf44c30c439a241c578b145c2626c92343c1768b9431463445993115e3146190f272524eb0b4ac24b49195f09d4fc5057d28a50c939492729d8504c30d91d617e988cd45c545070bf4e432d1b16243c9387b4dc2ec5790f20e504919722624d44c48ba6e5f448ca9a82264a482fd31146132a0a36262262518cf19a244308990f2364be8890f638826d4141c53ca1883a7644c988b324e314b10d90ae09f2ed41112524879822624dca68d92824aca593f28649c504eb22643c8eaa21165f441cb11666888e95f26a504a992722633c5889f15e664b895929e3ac9da7211d0ea21c8b93b07e1869f87d2625d89f0f61764e90f03f96250c9390f1d64c435891946474af18b20e89826c408b12625d89f14f28c618912fc2c4790a32cc2a25194e176be8d11325c8538b319a2fc588bb514e7)
(k 9 30 0xac93727e3bc4f94519657d2327629c6792721e41c4c5130504bf18629c7391346cb395908154c3c97d1324e4388a11354c446cc50ee8e8778773165649b9311462627594524e25c4c8cb19e52c9d91314e55850860a46449610e720e11328c758710a34c49c8979325044daa6062cd15643e93919a4c4cf2822cc758c3136558364e73044c46d9960bd33c598b916250433cab51433c4d50721e3045e8c49023443354d0bf514ca8b31de4e4758c3172b082bc4d9b69b84dd2f1374c4c502e53936c3ad411361a2408a08fa3bc2bccf159274b095319633432d3128a30cbb05f93e29ca78a9898a5e18a3b8af12f53c5854b1361decc86cabe4ac5cc6ca4e316a095627233c6292b2c636497a0e17e14e8397218a7381565f8450526c8bd0b2584508711de2e473a8a14b2acd133c309732725e4518bf24e36c958bb26a654a294b2c225e52d8d2622e6688c11422e42accd286a4854c344ab41cb10a7172584a29491614c50f4742e46d85ca0e26e25e518b31822744c8c520e474e713132c4ac2ed071223ac418b327e558739313641224aca79ab10e2ea7597128236c314af14160c4bcb919a2c483a6e474bf05196287832c9f1cea2855c2ed372fc9f9491321ec6892f21e62c83aa606354c688711ce2fc3354533c4dc3ac629562cc5799923a0c32ac598af62c275070ab33c2c4cd28a77a46a8917)))))))
(br 116
(br 109
(k 9 23 0x45c8f24e4bc4f8c310e22e579431171365145c87f32a6244397e22ea08919372a66b86ba3612e48c3e94521e27cac8b117e4c4ca93a26e46814658a4654c4e8990d7534a192715e9984b8d715e6543e88713e4c4469514d418c5e95910e152408d30af4d46294312e27c9397613726a5894112e224658c52b22bc9397328628a564bf5e4172578c526635d1314230c9792715e4fca59791ae3acb89392c6274a495128a54d3d2665385e93e35c2e47f26257c69943504cc96b0d7112a690f1712bc2fc5ca9e0b135c468bd21e2bd5308129c899272361722643e85ca6e3142e88926215e2e4571312fc14ed48a923428c4c8af1941326b8eb17e1742aaf21a41f47597111253c9893e5353513714e2d26ba2e8f8a785c82e4a145c22eac902538588ca14e2048930a10e4e8538b125c2e51b1631172e48f0ac94e53475a8a2fa4d85149b0bd2e469a1e29a30c4d8a713232c53c5f45091f17653452ca90a21e430a8a5e8b51821f43493505397a5c85483097254c5d89d0ce28a2f4cb0b96cc2ec8f1451ec27ca7a9645c08f2c54f4dc12e5e85a99630d1b504d742c45c2ec618bd2fc2f8c515e4fc9788d13e44d3b)
(br 133
(k 9 34 0x5a9ae1ae4093d18a3ac978a7112618504a693b15661a6a564a78040b025d5594dc99053956555352c649c8d95316a1025c8619a61843887589b986a08a09ae5ad1702ac8927a5f4b198621c4b8a70c236454891061ab225cc519a1865989997629a4e9532365145049b1ae7788d8ab28a27460a9211a204a10d7172564668ef1763045089d2a6a885a86b86726e5a4910f62744b98528653c458a91a628c2d66994326a5dc938c135a4bc479661725385a4c311253c4f95313a22c518b9204544ab061902102b1a2e2361ae2e8b913a1de40a761565a49398a0ab14e68ccd8d324657c23d570fe64c9d98310e7785327a57cbf9234dc29c4c89e1365156738625cad89ba4e61853b1614e5c9430a753c4189f2a627410e1dca58b912e61966ac8204b59412666ccd091b35c9b8d0a3e6a423e33a464d4275951a930469818d452a42753b09730c50cb92b24bc5589f2ecb10a684b35d0f1370ab26e48cbe8d90ab45ca88fa1a41f51f11e23e8d8b18eb2e459807e548a09322c46194326629c508a09355a49597213eca94d2e226c4dc8f0136a7886a093b46c544390b10c25345d9711b226c2e46925640846c5989b5041a4b127a0b49994d2aa6645d35c02e906a594315f29e27c419b26aca6840936176918b5b6a28411d712664dc959ae29c9e88918a1b25ad5104f1de61835d411768f8539561429d86b94f18a4dc5992b27a5c85597d10e2e459a5ea28a893d2c63149789f15608135d4532c16b35d450d248c204b943c1025ac4493d2b64dcda92b33a6cce2a8a07e5c8cb142304d09a932a5745154d2fe4bc5051f027d4126e6ba6a6648b90f49cbd)
(k 8 31 0xa09ae2844f4b113e1f48f8891354e447c53a6232c629590ac98a13b29c5f87107f27e47cb117a6044ec9f11f4c4a688f0b512c4fd412720965786291a9b840936136314564a72ae1e44789915f26a5044726227cc68b513547c9c9552e426a9e91f0b12042c4a71371c44d48d24e13156cc513f26c5d0ef0d92be4d4d725e59c5455b0b51ae2fc5188147c515990a88c11d6b88d92725e4a694107715c9d95911f16a628629022c456d2b11f35c2646a4b14f41949e8992cc2f677a669b82ae4fa3e8b82051f07f2c426c9f07f264478c52e52313d091a7a6b92b1395644f4b11ab3bc2bd2f11a49d7d0b10c545c58d3d46c5348fa266184ca6e8b9752925e55929657c9f8a491727e5f8c11171de4fc538ae334758365510b15e44b8c158ca985f8d60fe9888d2660b12fc544ef15929d351515343bd3b0bf50457d1b306618af2265584fc519ae5d89d)))
(br 108
(br 115
(br 154
(k 8 31 0x2442b9532be5d45a97913a2c44dc2f4b92b4b490f22e172ac891afa1722ec6ba160ea2e8859172ac4c41229895a8d8524912242cc558c211328c30889122508be91b4e421c488971662ec6195f15645c858569d619c9392f2b2a08448911a40821a461962224ac8a14f417a5182e4a310e2fcbe9372c4194970d22444e8c31c442c509572b64e456d1b2f24f42ea3a22628c28d7927a544ac8f615f15154ca09572162ac4e9790d74dcbe91b28c629021491492ad8b0d754cbe9390f69989b84ec6518aac9310812f4ca8ab040ab230c5fa261026b8b494146c5e57d075956a49390811124c4508bf21646d1d0d711328ca790f17e2cc2d4488890f245c2a8452b24f8a712f314508ad2e4c1)
(k 9 31 0x5f85c94626c4288593a4ec2c8c124e3441fc4d986216558619272160eb2469b9662a64b8a0a8a26c3446191e27c0e4c51592842ccad12f29c26cab264085902a593b24e4f491a828d8688c112718a3acab1422d44f517136899310599ae2ac4c9771234ecca95915926c5f92f21e08f544c310b30435c5d0adab22442e8d73362e44d8bb27630c9e8bf2864bd270a0902b4891a622761a24c8c311626c60a2629a2ec4d959276838ac94d07523c104688ba4c48387115a48d170bea4e4c48589b2864f45c91346cb102eb024ecaf94324e2e43e84cab244c315170969c9511d630c9d95f2865f54128a1c4c892f0ae49c479171514f4d49951176241c56921e44c24e408ef286314598990c54dc2e4290b92441048518116a27c891a111756c8f151246d484088f112c8893982ac88989f0e24e49da662b22b29ba6221e2b65051753444ca88899822b4ab15f2468d8a08a0a9e4ccae94d0ba13e758cba9649cd49690f28597a1792642e8544ab314244890ab5244f8d704897d2accf17d2923d859a4641c102564992d42acbb0409565082fa2ccc31364c9a2122388a092b3045f8228115510c24d8890b514e60822ad616a4f822822102508428e210e2fd07067514514428f61562a23f9272869786b9992ae4ec618c528a14283a4606b90e49cb39435049f9451424cc9793d5f430c790c13442ad492e410a5c8b52b65e43c9131423bc2ea620fe18b204c792319e27c62c455442cd0b1361744c8ef28c1d42e9412465e4a88bd4e4314688c10e22842593d0993bc5389ea4e26c30d232862b68585f99e32e48d3146d1d))
(br 103
(k 9 32 0x6197d1a62a52353417a2ce344ba8b52c661c3164ca7a166a181c93a685131420ab0e447824513174438bb2c42ec5ea0e2c241c4b10f53459d232969797930656d59113089b16ac8a48a22a45f98123e5e4a184e9ae9a8bc9272a60ab8fe9189924ea895f1de50c558bea6a5854127224635cac891b165853111327254c6894926258493a762c214e62cc30fa50c508a292735c5349aa622a64f4b98c344c345391276345151f45c30c4c4919612fe514a49572ee41ca78ef2f21412925496126a3bd8935c699272be47c89a362a60ea514246a2a9a6b4999951414d4b12c219749ca7a5e24e5144f12717458c87859d6132e55c8b90f2462d44e97f0b30ee9595b2f221cc31de53ca19535642c4ac8590e25e4b08a11a246c5685d2d2be826559135163565270b135ca1848aa624e8d8c0923515490ad2362c46ba76091b0a3454129e4d45593325e1ae8b97715a50ca893b2b2a582e8a09862ec7d07d13e29e4787b2861c49992f1122b4938a0ac24d49d97a2b223ca342c2b249cab1de2fcc7941244919a24d48995317625c4f8511412d4244418612c430c710b121c2c54508a0d62242c8a717e50c8f9792a64c43b8bb1625141e8451421c49c94116a54844cab0910ab20c5183d08a1ecb30b31d4a983bc6987b0ee224308a32165588b0fe46c1dca90721c4228d62364d4549512b2438a091b1565a8565452a2a191f1424c889898a365e82a249c5395615c3b87117e0e4a99452824889796221c2aca10ca11455179099174a98bd0f621cd48591120e4d08712724c48d8d223623648a0e2b22a48b87714e1a46657d272504a98bf2622468d9a10e22ec508bd21446c4188511625ca988910e2fc5e89f1760e45a9390e22f21a691861504509a12623e82964ca36284c89310ae59caf95135d1d)
(br 133
(k 8 25 0x5046889f23a31438cb913613728a544d72464ec8e97f17227c3e91725e3ac9a91f2ec1a2474628c113657c3e9de5185aa1e1ae1365d8b921e27c428992b228c978eb11e174628779c6344b311d04b93a6b91b18a2e44287d11e6984d52732c136a08b10e232c609512ce4bc5650f09b19c758879121672248fa2e2b2514559414ac518d130c27c4d84e91e2e4ad97529611e0c53ac32cc34bcbe97926a28430c6b2922cc4d8b92a2558d72d628d610ab91f504504505451412e4618ab1c6588779461d69b96b2a54f2bea08a0aae246339770fa574aa9671414dc3bca302e8e329a554c88895ad691450e435d3b21c52d1715105c9d6718a91221ae958c31129a84ed7d11b11e2ec1c95b1c64ac998a3186b5ac20a889b53cd71124ac718be9462ac8115149c1629aa1e0e316650cb195525647d4126a23c698c310f2e491a5e1e4bd)
(k 9 30 0x27c3ac4394e14e4787122625c2fc6449713e6985d8a091617e9e8c51d634c4c8a735c29cab09e8b12824d4e34e450c9a89aa62102a6a3e1de504758d33424e49887193e22e264608971462ce8385c8892042654512f3bc38d3356459869abe46c1c6408b31a628c4bc599de55838c9c93312d3b08108145cd71530a338c8d8ab18235d3508109cab68d88b1723ac3c84092228c3bcab13e91a3a07f47c565570bf5ec978712be31426453825e9394e17a5f8b505ea8a345412042045f8409ae1363a89f28a5ca3a26627c628872be35d370a2a3a2057d0a727a4cc5a9021ec688711a649caf98954cbe85e9592e4c088ea6252465a1e5842649d05ca3a0b513a4dd9b35c23a3ac3c9132b25549895d28c5e98318a274348b310e1c4bf04c8c13025f48129cb0a6a146151264a097910e48caf89f1464c459a3a1ec4b89399644cab09d23e4dc9a92728a5845595925ea68409352625044d84c51d1362749b96734c4f54d0be5dc8f891abe8d88f891a362fe5cd2713123e2fd410ab25c35d5f1464bc2fd5921e4dcb1049d1d2fcaca7623c0fe2fe53ab26bca994d27646ca593f11d35e5f8478c643c18a4797f2765748d95727e2fc3156356c4d4d717b2b66448795723654c9f95d13e58cce8d729a93829c8118a2c23149123a2b2608d12265a49a8d75f42f693b1a4e44f5230a08fe3151f15b2365ec3e88511e2b6629234c423c4b89d29a3885f41ad59264d345cc3))))
(br 104
(br 115
(k 8 21 0x19e186448599231992b42cca791b15944ccf15e3049904e95f2657d09224642c791952fa5c840867a163a853d415a42cc8989b26e2bc5a8cd1740ba858ef15e33ca288f20e27440883a5e45ca726224629d390b9216258858c12e50b2bea89713022d4a0879204a49392fa28483853a3612c156618912a22844398f33c33d2313d102a2a3a27a1de918c59455443350b1494cc939131514c429e519021022e48394d0ab2922cc9392b4bc2353b22e11285820c0648b1743f89715e21ca288908210e3285993a21628885a922e49912312742c8988117e4dc8b9071e41e531564b1)
(k 9 39 0x1025650f08eace4ac2254d1355923a15c2646b15929c2ac7511a6742b22ea925f43c986554a99431422a45a91b3bc564cb42cad88588e90f544af93b29a505271410ad30c8995b10e5d8a492e2fc838af10f4c40bf475511662b45787911e5a4a491b11d5049ba3e38c21e1e46698729657ca1955264a08779024e8618bb2fa50c6995329e1de5051d26e56c43ce30e3334a291b2262169d93f071941544a4a4e1024b840a3e146988af20e2fcb11590bb11d1322c4a994530cef15649c4b8872622bc5f90727625822c4ccbf13215647ca29331327784d8b32628e94d0ee23e5785449893315eaca6e618bb20e91823d531c60b395742c4795f36646cc0ac2216bb93f23e54cc7842d49142204569892ba614ba9a932a2c4c68acaa29392326424e4ca761324cd7d1632a64ecc898f2fa14621d235c442c588630fe1c44693b3121d4d791f224a1849097ab254850428cb48e35649d932604af0ac885986214cc8492c22b5511222a891891ab2282938a927650d450b3a4698813a588ab29a156c48af29e58471931544c191f1525f51308d1de14628a6049915141d590b347ca18b51421232ac590e363c54caf0ab58451455a820b19c64ccd8ab2132a28c092354442c3fb1e1c4564a112c1de4c8a4a86be82ad23124091174ab2a448d1b1594c51d33c4f4858b526221655885a3a13442c3909d60c42c4c45922621cc1b8a19e5d89eb665c4a686131a2fc5386790b63c2b2679c613a264538612349184c90b2c43c885a3e1325496b1128b891851899a46514568b923660cad8bf14e2464cc9d91b24e678a094547cc3014eac8c11722145691f4f46792330c30d2715250c4696b2828b821d5938d39))
(br 96
(br 152
(k 7 23 0x2464cc61829e58a6645d531171865893f24ead91318a634a48a91b65d89fa8226e5392f23a0899ce4f93325e0ea8b97208f314474a91732f4538b498649ca49390c523a6d4c68ad17e49c549723bd1f1232ac30c43d331de4bcbcac211d31491a36066a6a12e6291f11e26c978bd2864ccdb14e3bce30ac92717e3bc474e715a5d84098a1b67191f11a2c438d490e353551)
(k 9 28 0xb126e61a4639c2c5170588e72c63ac6b98348c5eae223ab085898a1ce2f55127629c30c73a6a5e415e2fcab11e45cbc85598a3e847ab617e53c7788f11d45c539792768d91f04b2a222e9a9c611d10e264289ce22e8f8e32e4b495f2362fca98c327e2ace09610a239cac9631ae23432a6a45c5882f5175f4b884d50716224e579c604c9729aa6623638c6288d13e2e69984fb3e45c38cb8a3e30d1d0e34ec23e3a88513623e4c88711e59cab9371ae39cdeaf26d85892722e1861522cc6195b20e2fcb124e6649fa360d746d1f0be95b6a426c488a31de15c658c31d64ec3aa166653711b11b29e85a6a11eac827ca90c6af23348ea16b48b532a2445f92725a2f46196216273834b322eaac89e9321d4089020b31ac8e95f25e53cac8cb22e2b46d8e71462c87387513d10b17e0d273af25899910b04442c2c4e71b6235490959de474658ad1641aca92ac17a2cc99152b081c86b8ea2ac2b421d4f39c4d8972e49c81d61ace70ef30c468cb42c8e9070b147c2e4559b61349a82c97a4e55104389711e11cb913e1723a8c595626a5884f863524564bd083aae9388b93d26c7783491a2a22c48ea721b60c63489b11a30c8b8ef2c21022c87205c9b6b499925a49ca88a30ad0d26181ca725248d8ef47c4f44745792713d3ac2288d13d2b4c19b62acbc83932a17a3e8b92b63bca90e70d71062cc9a92b2c232c4d89f5a4668598ad13648c4f9722c6bc8978ef4b42e53b11723e3bca9073972ac88d91f2ce5ec97b3225a9385c89f5450b2ec1b62fca890e1d4578a1a762ac5988faf24bc4787b1de15625c318b91b64746592709a23d0b38d41))
(br 133
(k 0 0 0x0)
(br 92
(k 9 28 0x1625da26519831365649e87b1562643e8b510a2a28e8c539c3148e91234c7591f03f87d10a22cd723e11e5d88f93e246564bf11d49cc30e715226c478c20c317e22c699272c48da761ce162578bb28447ca708f0c347c538c50963acbe8538d3285170698a914654d3538c5644d48e98a29c5dac20514f4544e30e248c57d1f11e28423cbb0eb17a62834ca717639c91883937246a893317e4ec71ab20c21fd412f2055b4221ca115e19c718ad10a224998d209f47c4d422871314619ad3124f429d7d282146314e31ce4ec991232b24d489917045d4f47cb497918635d8b057b169e8265415145051b266266be88b92720e3144d9c60f620e5189f0a32ac9988ba828e8a1a76589b605136cc33147586b05529c4b83c9ae8f9430db2ec5489b12f39c36c6328c18a5e90a13e9d8ada2e0bb39cab0a32741fc428d20db47cad0569ce48c5593b1762d28b8c529e52426d1d236514b10589230f650ce71b65849d8a723a2fc548d324e45c186284850d21449d89f1b65e49a8b1315590bd8c521e2a44ea4649c5391317645c6996123c11f27e61a6a2a44d8e71b650c4e8ab24ea084282f5352b215cbf13e22e8e87711d28c474af12e71829c738e31ae36c508879368e8a90e31c439c510c318c1d45e8ab26e4f86913a2c42f48f11d4ec938ad4cd31)
(k 8 30 0x33c2a49125e6788314e2cc778bb0bf136918af0a935c2a44923cd09351564ec48c8d94608d9ae19cc58ab28a9187b27634ca193524e2bc87a9224645cad0d72cebc83028fa4625e4098623e45cb493b26a2ec718f20d748d3911b19e47c71a3a0cf38cb38b329650c5f91321e34c77847a6e5e4a48ab26a4749d92f56448c9b9691c65649d8568bf25a5a453927276a9a6614630c4191317633c8e91b12e2366b943051a3e4dcc49272721a49aa9e2acac8979352764e4ac91d22650c4b86911f35d530c32fc4cc938cf2865783b8a711e45c938ad12e7182bd2331234ca090f24e4d9b615b0c54dccd98f2d64788122646c6d8391765a4c49432762b28b92f1532b49a8ab39c0e74e4a28e312551))))))))
(br 108
(br 141
(br 133
(k 4 7 0x35d57524bb94722e49ca5967)
(k 9 26 0x322458c322e2c62f4294cf1862a68b867a9e1165988ba869e95f27e31a938c9a5614f4f54714f25650c750e722e644bb92728e57c9f87d246c188b8e09ae1f4c888d28634cbb95f27e27a35d0728ea585c89eaf27046189e96235ea58c113d50c6887d0bf60d3b02cca186b1269e8d1092678d3067b125d85995619e8b85d8ba30c2cc2e9623049f8c95f4093932598b533c0ea20c9913629c5c9072c43bcc92ce27a9781672445d3245c8b51625f81d4b125e41c9e8b928419e9e9071a63bc5c96b2ce68864b3a186608bc8ef24e4d4c886497e4acb2850a7a17e41cc11650a14f52f0a320e3059d39c3bc9d92b50d4909da924ac9787722e7189f8d714ea48a513650d3d2ee4d4af95725e59c504e713d2fc388c133a5d450d1713d2f471873acab89130c11ae1f4509772ce2144d8a51521825e9430f617e29c55a2e5cc24d4f2461922f4c50c334c504539de08d124214a59164d4498979171ec294a30e248c214d71226786b86b9de50ca598122ea6859575034aea7453d13d52c56c324ef50452d771796742452f2920ce2866794122ea68a08ab27a60850d751de4d53f39d3112f17e3bc5989b0b30c126c930ee0bd41cbc94927a438439462e2898a097225e3bca11a214341c538d7182284b10c92942d65f92f22e49ca095f30c35c21c5e9de29c4194b2be1dc7b1410c332c6989e9de558898d083ea9263c2fd8541cb2889a7e16293891a624bc61444841d7928624a8e2ca8b84489910a32238a7a142076528991626889e93130c294a68d105d52c91883abe53c2fcc90435049a8ae0852944c8a3162504a48ef17e5599e0b52d6284438bcb2eb38c32da27a9793512f44c29d4314d5dc14e68a8e1a293851abe1a26843894b17e8382656b2266082fc850c33047783b94621c8989f8c326a44c5199e2b633883aee17eaf89ea4e26244d2f0c299ea3b0e0c352c83a2e14b50d4139d39))
(br 113
(k 8 26 0xa7a8e224419de07d62c870a89465051f1871064ec8594b59c2449b08b2ec13e8396a176939330bb45c4bc839390fa538838519de29c8510743c24e4d4a72a26085acef216304b32f42f4ab0a722e43c52a625243b8cb0cb25c27c9389a92e54c2c54313325e5189b12729650cad9453025e4b4935292538978871469d813643a0e8992b0cb1829885389b24c14e41cc110a5346291f22687850891176778978ef2cc8588b9272acc909125e10e608b10c92ac628a316a2e4bf)
(br 92
(k 8 31 0x17e4e4899572b24ed512be51ca08c128c628d721e49c4d98617a59889a86122838519761868b842afa1465285395613e3482483a88796a609411510a51250707520e0ea518421825047b0a894127a2849398228d7d04f982b4850c8120e38860a922823053910714214e5289b1661d4504610fa25e5586098642825cc113e2944d8610f64bc388d234222e348caa864e49da622824c4a89392f4e70bb142544688790a62fc3894951428ea09a61a650c5f8c32c43bd0b)
(k 9 36 0x4bc4bd1f5449391316253c77855ca31925f864a821ae8b97905e97e8385050734c8586290739c8f8eb4bc4587f1de26c6b8bb04932c24c612d21a4a08bf11245c548b506191f1de3ad2f1762fc29c5f9962a42d4a120415229c418972ae60445932344468bf1762d4a0848a0e678644cf2a226c25647c99166504c3142ba826cc329439d3904caa220c3c87d22e3144b89b13939c778890922fc5d8a920e1a4468a11c432d4d15927c204565670f610419849342082a083faa2244bd0838ca1c4689510c327650c778eb1769789f17e2ccbc8cf0c3524a68a12c48585f865a3e64a8a13908934445893142204a38539220fe4b9232765ac348a89ce186608eb13926c2ce5991757c32d2b17a9e88b96214aa7893873a8a3145d84acb19ce30493b1634c0fe6184b8850fe2343a9961eccf0b31424acb10e7196a78488d22f4648eb4bc45c2d4e721c256c594619ea9827a978450d23ac9cb162f4588c513658c608c910e2cca297e17a26a1fc9f88518a5e4c31660c334440947142658508e75a422e659220b330c65aae1a430cc10e711a2ec628b117a20ceb0d1316324418bb1a632ca394527e2a4872a626c32cbf44c16632c4189b1465dc6089ea4e45d8b0b34e4758870cb5154d14929e28c4f4cf5044f86485a99e4e4ef2ac1a2658608a91464ac770d253c328831352cc4f86594e18275830ccb1825f8538970c2194958a917a53c4f98a26c698979de1ed31))))
(br 104
(br 115
(k 7 25 0x1862a27795b2560a128c9c8549666788112f3bc5f94b29e4ec4d9724ac6795b166234b68a914253845c7794ea18548669592924bcb941c2a2838b95044e53107799e41d4d049a8649c2e88d30417d2ac51aa21dc77971282194b59991361fc6794d42c4bc20e22699a5e5245097919212445aa24e45fa8a05d2fc4f43e8a0a8e5a8b91021de4c8538bf324608538ef42d1b)
(br 96
(k 5 15 0x24d272c224c9c86325e2a4a79432924c4a720e38c578bf)
(br 103
(k 9 27 0xa889c9270771066488911a0ce54a0e29c11a518a944c2c5311471627783bcc915e3d89ca6615e9e87798642c5984693909245c1fd61026a625483ea8e57cb192324e51428c2ea7a152be90b1491922cc98a561510b2ac9450916242897d0923251301fc89244c307f0912a451895246294af32cab0e225e1395449594126653c192a88b108e1d567015e64ac2b3abe272c283f92b27658c61a920a959c4aa7a29c24462ccb2c62a48d036aa229c208951621f4a10cb11351c2a50727648c9694914ebc8b092b272194458671621f45388d09516283a4e14a14e619de0f61f43a8cb1625989e8a342cab10747c992869c9410ea264c497110748c2fd270c9584be8bca8e2b62a9491222b6a58610bf1de1ec388991762cd8d18d4ac2659114930c97855c538cca4e4c4a528e30c49d490f63bc91a7a31a186a3a260ba48c969610f63250b1311862844c9628d85984b996438558991462b24f45ec4f4ab3664ecbe94759c318a3a2621e9782452714a50897a5657851b160cb2acc912b2964bc3d98f29232449a3e095244439de0fe9884bcb107f24e658932348584aca31961d4a59590fa14b1c4932161fc468c90f6a18518f20ce49c5387b0aa4c421c7f216598c19431312ac3f92e2968d8a592f09341c519131221e428d4926212e7790b2d4e3)
(k 8 35 0xa30fea3a3e519953064ec488752c22ecb918b10e559867783b94a284234172839de22c939c62d45484c93650c24e718c325c38d0f16627a0c33bc9691f524a58b521e2cc549070b9136565432722eca702953930c5587510e2c4a18bb2fc09738c3bcab2ae2fc9f855a4e2a50713248c61883a5625ea1838ca389b186264c902ecc90b224cab24619c5f9de2d4ad8652869c8b30e343c2ad3d26625e8f8a73ac3bcd305d8718bb21c2ad8b2b652c4d8c308728cc90b24cc54d1f25634c599430ea4f428cbf5042fc4b4ef27643d3106190f1c6978bb29a504778bf286a284bce346c26483a2e18647ca695f2fa48ca08bb20e38c19249ca72ac14e618b315257ca4a1e14e3291b05058d3251732c10f28c5594e5843bd1b22e5050b03ea0e284248b32861c4a99310ea2949e85714e1942e4779461de2e4599431a632c9923e38caf))))
(br 100
(br 152
(k 8 21 0x3048baf643d171766295114d1fc5f825072b088baa617645d2f1174e43d8619461612ecaf1ce3bc45c254c52821ec9a8ef1625344595333c3051f0bb18207d33ca72721c43d8850db43c9d833ca728c29c51a5e5044d865897a868b89c98a0bb08b2fc878c52f228c259131d65043ad3313618a8b816a92658b127c779c623e18a979720c339c558214a1a9e504c4935226294668e733c8b8b10f618926a678e328c584718c3272674ba8b2b1a52ca69174bc4b49194f3bd1b)
(k 9 30 0x5345e42fca891f31229abc8b150c3d95b38c544851862642c57d0e34ac309570a316655c9f9693525e51b1172e4558af1ce2f23124aca1a8e56c1722bc54af28f8558825b42a46d8b0a4ed08548af1822e57505e47d124409672fc50d5912a28c1728f8bb18254c518cf132a8827ce31d633cb141c0e35e5073121142996129a2cc8588b1072c467c4f90b2f6a192b2b24cc6191f19a2b24c9de11b29c4c8bf2ce62ca988d9de27e6785398215614e65828cab33c5f8e708b3bc5458b14756c33cb353c2a2be96509946c45af2236588ad97950c3bc5990727659ca1a821071ec4c8e72822c4429721961ce0eb544ef29a978db17e284588a32f26283344c9422542889111a1745446b0ef59c4bcb318a0c633d430a120e5e5a10a32c426aa792b30441c978a32864294d0cd6849792d16262c878872f226a608b32365384ca9e2147588399628ca692b5ac32cbf06119e53c5f8b350428e678ef22ce304899e3bd0b0bf14d50cab9070fa1824c871a5e3bcaf8a747c2ac8d92715e5844f90f2a60ab544ef30d49099095a5eb09812822e43397916b50c588712ea124a688122e1968fa8a44c54421d411322cc5f9130a499e0bd2daa791715155d07041504ab05c97622ca70612c445c4c9d60b09266845da269984cccf11629d6515120e8f87383ca3e41c41cb119e5186191728253c4d98220e2ec6191323e28d5b0990a153c2886122e14229ead96714a26ca70c5524618899072c430cb0aca16260858a828d81725d91f22e39c4eca319e54c75a0e1de47c7593232c60a862862263d88f932a28bd8852962c4609691d615941d1728a4cc2f5431662865f8a1a3652427c609321d652cb48b11824581fccb282524999071325a4cf14728633c8d93b14e4bc5050728c0fe27c75a0e4fc9b08ba6a14f4d5072a24ccbd8cf44c2fc8b90724e1a44d8611420e26798a30e22c588cf113162504ab2362fcef38d39))
(br 96
(k 9 26 0x126718664690922e6a195110226c1a5332c20751160ea8b95e5c9b626a25ca8a3e1266b82acbf172628564e31ae2cc4b94d2c42fc25ce30d72e479054c554d44d8af1ae53818a4cd612fc2c4ab27e17ea991f126156758664ab88d2b651c9193f204a985ea3e2c4579ae1dc539521ae1228b8b946c0d72e41025c95327e9988d0b91a43c92f1620ee8f83b9766d8ab19602a8b8a727c2346b8b904993b2e4468e20b943c9b15e618718b917e54443ca691f22c3147d13529c4f897956a4817e8d943204334758408a92e45785a8ea50d3d1170a746d5b15b27c46cbd0ab2344f4559495442bcc311719550cb888d29a998a1a8e7384f9434f49594b24649c3589e97ec593114f51c4f56109f56c5457d10b54c2ecbd0d713e2f41f4bf2b23aca98ea04da7a5f8992be27a6b92b17a9982e48122e2d45e8972921d51f09f12b2e4c30abaa25353f0a90bf2acbe8b305335cc88b5186264a496204f36c5a8ab1961ac4985917217a36d8f05d2a4af8559ce4fc61a362a22e4598d71861669991f196534af10717a4ec988b308b47c9987d1320b2a885ea2e08a1c8409721463a88fa1671a8228e53c46d3d0750b93144d87b36c4685393210ea98438a394e5e8978a79b63acafac21765785389917e1ce8991727c2ae4caa20b536cb10b15042e4c3053aa211339d3d0bd2bc9385e9060b541cdb1134c444c839620e729c54951262b289b0a730c24e9e966006aae1b4db18a3ac5391b1465f85da8232cab06189346c5a4e715e3155b05585598a738bf0e72ecb08a7132234ad95318650c45ca98c32e29894d3162c439cbd4cc1d4629432be14436d2747c47ca78db13216647caf262296a186da4e0872bc6d917176bd8a08db5442acbf0db17e998c538d39)
(k 9 44 0x3346792f0392f41228b89799e19ea48679de26c9f8bf46c18a12e8ba36618678249465583f88b99e4bc6919917a53c29ce71b61242ca538b506297a9d94f1c61ae6da361ad2042051b34238c308510fa36c3489f16a6459513d2a238c630a32c455c30d1f19a564a393b1b61ce8d85e8a713618ce35d443c9d9492f26542492f062b2a73a861263145646da5e30c30d0f06194677ac20751de5191617a39d330a1976314588214bb25a2f5891c68b817e30c851162bc8ba7a34c589472a238c998db0b62ccab0b31462a44588f832962564a98bd25a7789f0875eca58a8a8e18c2f51327651862ac22cc47ca71361841fc779a62665a8518d70fe4282c51f49cc30d31aea784f8d72e62c4a793b4c42645895623e17a589b60519263141fcd311629c9393115636cbd2fa2d4af0d723e9f84287f14a089ad647cc314a2aca311f34ca794b15e36d2f06b9263068f97e2260bd24cb145c35c698ef16650827d5f1de5d827a4c9571860a74f46d8bf2145094934244c5d85dab2a895b28a156989ce0c214414a9e89b284498710d32c439c4297617f39ca32be24624cef0d722e704af94327ea385d97e8d84eca587794e26c28c5b1062ac6d8579164b4bd27e46c46d1724e2942acbf16a1465d8d32fa71828ca39c61c657869ac261c2c2a39ae15e35c04ca323ecf82908b1ae8d84d94e0e25f804f28462a9e2e68f8090fe27c5fb4217e27c3d853a9e5881eca1564075285a12ca47cc896a16a15626d171a4db0d094f2f44c83496a1763ab121465cc51d4f54438c6993d17e778a393d146264438bd2a25945f9ce83a7213b56c6b846d0739cc695715f50c09b15e30a0e50caf9311cea394925617e4295127a1ce9981b6588e341c99a2e10738c3e8a536a1629987525a45c5a8d3156214b09792644c4c306d9071c6146a38751769c9693522da8b84c9866d41157932a63430d452a655c9e94947d412e4858cb))))))))))
(br 119
(br 131
(br 115
(br 93
(k 8 37 0x28a6685a97253c9e85ca5a28a40899a722f458c1b8c94742e5410929552822954715e4f4968bd5bc4949693929a5dcaf8bd25e58c8ea6e0b9484a788116228c9f92d1824dd3506093d4cd1716356c565151732ac868534559834746799f3161b2968bd152272649550d9434b48b1090a3a8b95d2b61461f4558ad0751165f9831522c44750d5042f8c114d3349988ea4a23a8a892a928d8a0850895a42524ac9670d62368a95127a8e94726c334ca8cf15645c4095917a1172946c8bd5144d90d23a8c8538a296325aa185ca8e3145093f474c19490be26caa94f3649589513a2ac6793727a2a44dca0a1a4cc9a86ca321465e826d1b1722946250d0e26485b96228a569150a349414e1924188523a14c5189296222c2151728a9099a27a26a669828586491b1413643c8890832b254481142232668a184b543434a09722c658866a4a172334c114128a545334ec28ca78c917e4e4978c116227511)
(k 9 34 0x1392962745a8484504bf0812f466a3a1b2b595d0a129c15c910b55f42d54d18a45c9a8b111d0d929cb946ca986792315e9286ca5612b24cab0af53cc58bf16e1d44089926a49458a3625c8793f0be53ca994b10e2bc4e88d97229c2928ea2a22a959a20bf1022951b2822365891518a86817e9c95d12e274c693525a52c668c51623448692127a8d90f286a284546c946608284cf32426c648bd14e274a7846ca34d4aca320af24a6683d91b484969410d64553309b15e4344e8b128643c6794b4440f656c4788bace2842d4c52e4a99150ce15c2648b95d15a214a687f2ae53c5a87b27454d11090a6a4b85787b27c3444c9151b2474888b117a57ca30a320445c8c891a4a1f44852b22243c8e92d1024d80873245f95e4992b25a4e4248572f62045190614654c4949b0ae13c9599e05f9a29a955067a6a9c8519625acc189b1322f46494d11e25d1b12111b2fd4511d16245822a4954b0a5a2a1ecd14d4ae858a9a272ad8a6aae2441f52b13229415e9ca222429e8a3a8a26a968aca2e2a44451d11d2e44f51b1151a28c81828ca2a5e846d3522e2846291133c979568984f4a29492322e4a9956504648bd23a06091152d1314a3646493f25cb19831061564d84f0559265b84f51d46c2e45884f0f21ac3d94b22626c430ab18231825ca750c26c4b8a9ab2668544cd48c1564d49714e1fc9f05a9161568e99e043a6a2b233c4d8cd44d2111a43454899089aae8c9491371524548ca3a23a33d1b08d972a088e97a143474869471822369b8b936444c96a22518589b325a29428c7f0d22444c9151523146085ba322f4648499b2524a09454cc4cc8d8ce8584951327e4644fd0b08b2268d8abac619ca190f26648d3b))
(br 133
(br 103
(k 8 25 0x1350c74cc2f44d4c71365a45495118a2be5d8c4a7a14a2654d4b47487f0c717a8a850c9195914e9095d152176a092511a24a5e8e321aa2871aee1462a4749411b226c9b97b2b216c870a59b245825e8894d2b21b29298f13e8993d2821b23f8e907f6044b48712d22c3a5152364356313d266226638d9136324a088b2364885daae1c64cca985328a1ec9b94b0d62dc5388711646c92a7652425a29eaba6e44ca29631c648c48d2324251855a264944852b2ea5a4c997b0a355c308a1a2a54c4553727a4ec8c86ca8a63850ca354450463a1a21a22caf8a125a55c3587b14e2ec55953074a46484508b527a494539462a69a855d412923253705294912c538912c2a18909c60fa4b4509a20869da360249ab3646ace946c38c7727620ca89150ae5ec2d86721d1d0a11d21924ec294a111a4d4284749020ee5881f5456044d51523661c50d2d26e5d88c95731c29ce30b11d22dc52891152464a311d214cd)
(br 91
(k 9 27 0x1d23645054f0873444c9191192f4a30a79269f8484a32ac4653b13b2428d97214110d484b913b0d628c558d9464c7106052ab2968871362c45049d9b22144989da9e3a4419162ec21ca688d16225c11b2c4d918e9089e9525442f49d9d220c99850d212ec4ecc151492825cc92864641f4a197a1524388c94a38c5c92312d28ca891512d1762a48c93b26e4fc439a22b24848a94529a1a2508bd31c2ec6391922c45c688c929e4dcba93d2768d85d84b4a08ea1364385da2e909372d2176484e912d15b2869092529e54c9594722a4dca894617628d1909698e2eca098f22a1f5593651d03a92123a5193f2362ec4b86911a136648419d222a484aca86214a9923162668344284c70fa31426cab0bb3242ec4d92d2f49d89f93724643a3a574475512968889d2225199311150c9a8ab111304648e928a1435151d1434fc5150d05c9b2428bf8889468c851a361d29e850cd929663cc98a71564952113f1b2494a105314629c908872b217a21c471564948ca5a45c14ca5a7626e4b42deaca962140a6a5a762f53312f27a48454d3b12128c8d89fa662669692607b0ee09e0f9462ac8b91b07e4fc5653327608d8309b1561361ec8d9413249f9450b50da2152d146604498470c90f621c5189716a1e44c94222258896941314324a90852765c88ca6e18e8a84b51122a5e835835a8260c6491705b21c9d89f03e2b42a47b05b26c16a3823e8ad504bd09d1462d49307b1922829093b25c514a69152e4d938ceb)
(br 113
(k 8 31 0x9b92d26a5849e8a11628e896a262264bd112f452c831352225048d9822269f88b1a254490a825f48698f15a2944991122e26c5a85e9823442d88b1724fca891911e484eb12112d29ea594e10e4b8928a718a2264c8c116245c8694f152648908a72ae4344893d26e45c9289b152324ae915226192534b956420c4445290d23225a8985f10e18c4d9632b2a58a58ce544908909a24dc6287f19222c4b93e18e14e8ca8a2962227585392e4dd3b14511e25445a460b9484928aca3212d21cc108744452cb10a364c505872f62265e85c8fe29225d3f12d5144d85e94a2266490d27631610a22c9f9414b423d3d1252de604b693f6bc3044726e182bc860a6a292568608a910a5c8b11112842c50d29a2825a89297a5143451512e242304c53ac10a9f87598a3445ca3a5588d8588a1484968ad0d2214cd)
(br 102
(k 6 17 0x26d331d21a4608811422944591729a1920c62b4af892a264cc2d9422be9683e90a9085891a5d92313234451887)
(k 9 31 0x2151d24c979212824349298325a4445a9321fcb791b29e5244593d29a4349291d16a574589111112845489710a3a4a30851221a4448a91724b48b92508e9d22997a13e22254c8f1522243f8a727e3447490d304296608932421465c8e912a4751914b2424fcc192f0fe27c9292d162648a992526c0b28888f2b25ec60d2114b57c8e8a125a4348d98f28a2de4b54922e21a10d3b08f0eeab8a712641816a9a89f52c0f52d0c2214548971d22426288ca7a25aa2862a2a0fa5ea261820aa1f44dcc128c2e88ea920ba9d8519524f44985092a5143acc508111e314b91132221128e9d2055099926484b9344484a127646ca292521a2a4749622924444b0589820c11f51112658ca1933232348a504b972294298a322629a8e9692aa61c9b91b1d21728a85290613e9d88ba1a226515330eb444929b22c628c998eb22e44c4993629c1365051d2564dc928929464bc89840a224d44752d11128446533113454444b111330423a6c93f28a44c999d62224797a1b222e136a092d08129cbd89f2a22928683e9564dd1d12164c4b455a262269984e93734426c8f1872be2ac9b93d0f24bc9591311e45c4352d06329c214d12662268c9722664b49e93b4942244849fa264cc20c7f1262424fc9988e26644d4f07f156bd84d8ce06744c9f08325c4854312f24a4d427d332742ac4b9352e4495373acc92ec9185e89b12d0ea274a188f18a8888e9b24349289a8bd45412d2f49d9751a25651d27a2d46092f27e17d41091946a484589b146a585e91d1a28d93314b12d4448d93b26e13c3593d2861e4a4941266758918c7a26908304ab11154cb193312628c258d928444cb911d1a212aa083c97252c475212f64cc2aca593348c9286c89d296888bc9251762e4495212665ed1313d13252c4e95d12f2e4608a10d148418d252661125e9112f67599224a1728991d12a43450921514c7)))))
(br 136
(br 103
(k 8 31 0x5f88b1a23243f9232de2c4e30a126c3486b0f62c6bd8b50d931c0c243a5618e2b869a862564845194a14aa886995618e2acbb07d1634850d1634ec4ad574742fd5d05887498e9189f0e31fcb98718fa4d42952f0ce17a38c5b28609b38c6b1431ec6c92b0a18c61ecbb09194134c5584da564d49789f0f6b58918a51c63653b15b1c61b4568b52761fc8749c4ac519432d68a85f84a89197e3a45885589b564bd89f25e1ecbb8a1ad64949d9352569384f08528c5ad1524412d48c2d4559bd2462fc2c49b0ab4dcd30ae9225acbe89d16a338abaf61ec9d89f49c19d150e353c48c5b0939c63143394324234c5a87b22a6392b28e5bc9c8a352c28c314ab13b2ec13e5d8d20d2b18a19620d2718718ab4bc50c9d12d0ab4e49294d1621629a84d90e1565f89794f5842ac1ecbb27d270559a64951d0991364ec6c92f31d13)
(br 100
(k 8 28 0xbb1565348553cab12f4945f89f1a22744d49713618a24c938d154d1311322e2ec8e8a5a9e43cb98c625e54cb70bb58c5048309350c5453b0749d624e8989327243ca5875a425344851710e26ca98b124a4757d062ada6542e91d24a0aaa888714a52c489535844c84789096e1fc5f91729e29e4990f2821749c92d16f2ec9391d36423a156899252bc278a527619cb18b713643c6ca4622e174919532722646c90f1d69585d8c52ae4fc8788f1b252ca1a6e12648ca18834344346c94e2266385d89da4e5bc258790c6274a78978bb29412e5592252c4bd230bb14e6384b91326c1561563ea4e13ca388f25a4396312613619ca787f25e24c4e8b12c621c488a714a8b84b93e30e5b812e5b94b664c183116207c2dd412da55c25c7b14b27c2e8a196b30e49c979761764189114a1420da4a8850855e49289907e29e4e8d59221422642e9822c4ab05d14b53c4c8c727227c16cd92f4eb0a743ce3)
(br 94
(k 9 27 0x5f84ad532c645c9787d26e4ecd92044bd271221264383d8bb29c365131131d65893913e102918c51472464541628e828c8725650cd92969b8c50eb25c5d84654124c8b91334c1a6508b52464ec8987d1820a11f4bb0a13a43a4810e93144552714a4644895612d3649d8eb22624c538bb182314749151225784989912f34c919132762d4c70a9a2634ca389392243c28ca518e4545b8a723c3ac898612e69685d8eb32a8e883364da851d2d2a6a59491a14d42829c98a12f3acb115955c4e4a0a3225ac682ad4f49c4dc96b0e24e4e4a087916e31d232d625e64cab8bb18248ca796327644c5888f18a9283092729687856ca1923474a487923257453c4694d162654c38c72961845da263ac53896a4a55cc789ba1e0fa156a0a4e282b5ade24e37aa595d0621b2979570f26845189296243c298a710f64448d1d0b124ebd82c52544c43c559235ac51c879231262aca4a9e14e1840f49928449c564b58b2264c560c2ec4b4eb25e60c259630eb2944889b45c29c478a118e17b474a315a27c488af0a12ac418aca1e26c4bc9294925a26cb195326e43d4b14349c49cc1454e3)
(k 9 31 0x31435a3a11a136a79761eca884d91610e54cc117e1c6474c708e8bb18a2d48bade4bc748bf13a29c4589b18e55838caf11d25e5ed394ec2766c8bf29427618cbb10a4e4a989d4ac31d5d0af25c274344ab132304a989b17e21ca18a729e31d3f16317b2ed152829d8692be234979172a650c4198d2de15cad94718a274908971160d12bcab0f63a45f93f14e45495a9643c0793649d96129a21c478ab2d438c4a8a314e11a4391715357c8787191e21ab988b0e310a234ab01f1565d92b10d07d38ca992b176a198224a28ca192b29e45c8c94d26a38c9d0bb11a254e901a4bb364ad0e32948a87498e0750f416c2788b0f25bc959b209e5387190a2ac54d0f3024744b86122a274748a52642b44c9267585d8b195124624c6295e29449d430272be9232bc2ed471363a4ab12615c4e89c97e13a6c89f8ab2051304d5212465049294913226c2190d15949ca78831a2558d92862954b04ea262ec53cc525e244a314e14244c2acb52a625c3652713f3a4a18898914bc2ac930932ec2d50d13924e13a9198321a24cbf0691273a49c89321a6291734c434a98bf18a5b849cd32964ac9d93743c49c4e4928d90e20da4c850a3a116a186096e11e348939761764f8a19262726295e1392bc918ce27245c9393624e4b82bd212a249c4c8a721a1a48b89b12e2eca19a628e12e4f8a1a468785d4aaa4e4889394a718978959272ac5188f2862ec5b89f29e45d1505b9212fc21a3da7618c2965f9272764f86112624249cbb0c12ac3052f13225e4851711d5342752b15345454c8b8991b24bc9c92124e2ac4b86322a38c3d9a613a146718aa94e276a186c8e32725782493924e294a11532fc49cbb0992928a89791e22a039285392acd13acb1))))
(br 103
(br 142
(k 9 31 0x12d5e4d093d22a1ec1d58114e4acc71362143488708d48452868ae618e93889a32334ab8748a7314434bf0e92f4464899520e328c558d12ae44c488a50ee588156ad98e26c2ad130f25cc38c7f1271ec1fd512863349583fa4218eab8a9324121068a469c94928cc725e45ca386912250c3592b10e1ec2b861152544a295724e4dc8a9b227249cbd94712b4f4a89451d255c6ca762923449c889a764f4345270d919428d370e243443551232584284cd0d92c444d2112d32a5e4c38cd3a40d69593611350d152ec15b48d0d139136638a9a4e21a5d85dae624232863a5a18e95863a7a51c3655107d4543a4488b12a65584e4b54642fc870c71b2465130712422863d84ac8b3a453d490e929c8c88c96a0f663a8a0c762c8a8652f40e2588c716a294488bd38cd301eca9122689810912f42f49b0d25a44c96121a3142acc90d92942646c8610d2294698f222a684a109b1922f49a93b1562946896228228c508b12c2438628d1254282284d921a314348508912c44ab221627185385893613622d410a760c2c42c58b45c28cb50a334462a421564846893b2c22445295f44c2d25044d8529222acb08c5035a9264af22aea1a7a26a48c388b70f224454899272494cd0c50fa334348c914a152294bb17a12713226cc717a334548bb28450422c5598a282249493265f46c8a10539425eade15626d1727622e31c22ca314e34c5da7a0992851508713660464935226294b13a51b)
(k 8 27 0x6917a5e8c92a23a4a79361dc4285b8909d26c893ac617aac9ab0e31b2c08a290627c364930bd44c49d352e6226484ab0c74942c48c9460d3484484929c6668a089f4b422ca095126a2c44f86727221c968cd1269d89685292116a6acb991910a1326c89f49c564cd28214a9d8a3434334938ab18a2849594324609d1568c86910a5345093d17a8996311952c5893928a0c74b5210bb0fa748939192428a89b9b206b2445389ba5a4546694f0fe4e45894529a29a4b46ca426982748ca2658c9307b14a26e5d8d34341c65149b9c72a61dc898d61ecbd94929e3349183b04c9a62b4a58c916e2d92b27624c87068a261a29a94d14a2c4a094697824634d8110a3245151b12d3a444c9327a909331322a4515190a531e5e874a1a19ab9866aae0bb4653b0869d24e47d0a534411e529b228a3644ed0d26a50c628e924a4f5410499a63646494127646c9115745517))
(br 168
(k 8 36 0xc52ae4fca797b2c650c9594b2aa4f4a495f27643c4d92d12b2765d868aa618a759610b09d6246a0953182408a091e5744ac898eb1024b52511d3644849d1322865393705da4e4e4a99631263ac3654113e574aa92d26e09d94127e5d89f24621cb18914754711d494ab94b21e304e304a8344bb1ac3e90f2ee0fa539234742ed8b071a3a2c9370e33644e88f4642ac1f4bb1d624657871ac63046694b13a43cb70584d124a48d1d2322e4ae89928229c6c88f13a4dc24a5589916e19ca788710a48c2ac7f2ba58ca093738ca5a5e2a648c9f95d0d16049c9272964ac3453b06d162a489d9214b41328e8a50fa29caf0bb33428457a4a2429b8719822469789d4d474933)
(br 139
(br 100
(k 9 23 0x50c2725598a8993310623a959372bc868a70932827185796e16e4e42845393b21a3349c9c68d84f41c4c544c7496126e5048c9332864ec5b92b25a434278a71c6a387193925652c8d9b215e4746716113d16951d3916958cc18b0ab61fc4e4d911d5044ec6316f434b5889a865749589ea362262829da6625a4cc46471302284a51191372c49999a18d2e44e9a22363344f97b2c651c1f85d08620cac82ac8f19a1f51311312444d33096a262acb598212d2146312d2dc528528b73643048e94110624c5b9372bd212ec2726085ba6e504bb29e56c4e9732768c94b12218224aa595e1194b42ed3309d9829c94d1222e44e94726ab389e89e9c68e81fce312e5744894b266628a989ca7a5bcab9592ba282a5b0255424a9c89c9c6508559621622de7193312e6889991d3a45bcb594713a4f4a58af0b110652cb689f4cc38dab047b06c08318c144c23c5acb730e4982bc9d3a4142c092d1c6558a088314724c99ae6908498e324255c96869d5b64cb998310626c9988946ceb)
(k 9 29 0x14124c478a7276106474568bb1721f4968912764cc3acaf12544c2bc8f11d46c504ac97e27c3aca7364918454359b2093474d311e718309561a650d351360fa26a7589da8222aaa92326650cc109a1e4a28a913248cab94b14e3acb909e2246289f0d64ec8992d266554478b5176494a11670b92ac5d8a08fa10e608a097e1364b94b14e13e2e48f4641762a4b492b27a2fc348b113622c8c8994745e8c12964cc22a7188b2465c8274bb27223a9595e16246ccd04b91b28223c4e9610f69088b25654c5f93d1322c4a694b26648c2f88717215e9d9b224224c978850d22f44f9532764341e48d23a2645d9892d218c12d4851d2ba5848a87192150454c9ba7213d25a274a694727249abe282c18af88612138d7329622a52ca6a6629a4b50d3641762c5152a4514ac9352766086c86b0c64844e8a11769284a8a70bb364aca320c6669d65b845422a2c4c50b9484999262d46090d1333348c9d6296898bf28620c8d9231a6748a08204bd22622c918a09d61c669a322445785e95652c4e8cd1622848d8e90cd1d62ac91a4217a5f85fa1a344a5))
(br 153
(k 3 3 0x3352715e5049b)
(br 100
(k 9 29 0xc717a172498a12263443392d24a27c3045b9b224a578a78b72c426c90a1e3a42ad0d0d92825f81f4ab1c66282dcbb1d61d6484d90a22360b756c9e9761fc578284bb31c6113b2861765b92129c18aa087d11229a6ca560eb46cc18af27643859c6687b3ac9e9320bb15e55ca4af2674c590d3265cc509590bb60c958c549413249a2627216e31c578a126d2309d92716e54c9189956c7593e29e276314b7862aa6a092515329c9393713d4ac26513048a82919560fa44c958b11373ac579a21222e4508872265645287f24e2ac29d251134b45e4a79250ba1c442a7e18e688b10a719c66863d3b11b2dc9713e1411a219a538972c64fca78b713e9d9761561721e4b712a27c43913232334429615ac29d0f14115625a5d8c713e29cc1a4271a3a0eb2ac719430bb58c484a11214ac495570eb4b43ac9093d24a21ca992b4d4a785d8ce23a668559231a258c6688f1625794b068a3ab997d4e4959352aa52c3889131a5ac6088f0ce4fcb4a2623a878718a08ad96e758a529644c4e8af2c223cd92ba0ab3ac719321d62ecab90f27e52cb18cd13a44c2ed4f3a43444c8b72824d42ece34640b67189329c2ad0d0585130ab3ad390b11b249486a7e30444d0f2b2574a5a76a382eca7ab6176a38eb12361c3ad1913225c56c38c5d8eb53d270e357431d411234f41c693a4a52d2f)
(k 8 29 0x1672b231e9ea8249c8796b25e5b59933a0b2c48c8ad26844f9a9112102062b4e3e8bb2c650c51c6129e48c1251b27a49d413a41264bce916e27c5594e2ea8a8588c53025a49382933a764d488511229ce30419c629c439370e946c5594522a225490c58c5504184e922629c559722823ac6993723638c711430c896216e59cd92760b12e4e33522a646caf9632868aa822242ac5898a4f438ca74e43aca393d13253c4ed1b22614e184898a52d626c95972b086c8e931a6d49e9133225844494f0e929d191490921b24c8a2aea236518289874e44647d156112b086c8e25a8a0891ab22c45191b2722ac2c48c95210a9e9492c22263acc191b13e2acb0ace928ac8578a317244c978fa18450d4914f56c1853d141454494b10e20fa454438c515246c978b11724c9611562d4910bb05d91b316ad95310650c918d33223154f0a738c29d1516a494a1)))))))))
(br 133
(br 136
(br 117
(br 97
(k 9 28 0x1469a899274a4a5e4b49091d58434856afa132638951912f4264ab0569321e4b48810a6194348950fa474ac8ba13e528569213a44944fc9095a3b80f49d1765a84fcae97b604979950c22042a8a54a427c55877324484b10438c7162174ad47c2b44e8d4ade3a4ac92948c4a49f9232424b50d0a718e6085745a8c113a1d2428954fc51827a5e2f659c27ce193b2ee948aeb2231c308b08ba1225a81ad3f43459cab09f18e9aa9630627ec59592ec545930575594fca491d48d1904d14b14e5849d0ee0ee4789788f2ac19c8a84c94e0948f96f0ee634bcb2206b29c29ca34a411e47cad93e2142790e1911264543131c308189621462c45592911913a4389f0ae1dd231150c152458919174d11211230a72ac8c92923e55c8790a54459d5d2ea056ac8990672c42ad6f13b20c2b44a46114a204489490562f4644a70a717a294ab90611e648ab0912422543588727c2444788707a4a4570611dc50c8c90d13e2c4b70910c72944f0791590f24788312321cbd84c87a6089d9190ab4942dd2f2ee292bd92d13b304b7891a8624286826922132344bd8c20c2344528ba42a9628629249450d5952c90895454e3)
(br 100
(k 8 34 0xe30e30ab0a63e831096a58bd0d22448e91916222c749662944189514226c4a49a8e346c4950f25c6084b97629643c5ecc092e27c8f0e31563f85249d8bd26a4bcb089511612c4bd190f62945089d25c2cc9b5dc0ae11e488e92cc4a88d0e32844a49aa1e12e5e84db4e1665284bb0e124608b109722c9f84ba362743f8ce0ce68844c52d4f2ac4d83f13e484468a593a5dc878ee48c2ac48c5d8e30d6254bb88d21e3b84f1b21e44584e8fe24429e3b94a1765e8c12862c433a8e11e18424a9d89087753c27d2d1f44949491b2c22a84cb2a29e6549696116654d770aaa422c4b089b60413262c5894f38d430690c448d1d14f25262cca95b11e48c878358b12ce56c919c64b49f91d2c2bd96e1a14949092926a4b49f852cb31762ac8d9415e448d5d121254284d1125274c7)
(br 94
(k 8 27 0x24a5244a44d85b94620c5882b92f2944a4a728e44cb689153c26ca10a51024956104104b94929a3c91310a28c4987f53c9690f1063045889b2cc0fa29a6a4b34a46b9611814b4a48c10a72c4ca96d23a3284d94f1aea0874897136136588a310e48c43cb723e8d8c292d30252c5d88d94953cb511b24a5242dd231dc3a46c9492b4164948ae8a5a4a6c8a113514e748a48d95444a46ca7e1d24a5131254b4ab2dc3d8850fe21c498a506626c568a123e46c4190f12f174309230a3296a78a582dcd927c4d893142474122a5aa246c8a87f2ce598929560a54a4438a129c27c5396244c26447d6d23a5ec9492328ea48928792264a52d38c524a09672864bc9f92d2d20a1525150c14a4c7)
(k 9 29 0x9931c5088329e27c31c4848f92924a4b4214550fa5389494618e1e88f90e28e31ca7ade156226a593e25238c6717660852c5995629c7194310646c9094f2aa544968c21422c49312d0ee28c8d94b0d93043385894e50c13e29cb110e718524770ce38c8d89f14e49829cb126444cc70b10ee21c638c2214d10d910e2344c8c716627c7194345426a7194d23a4546c93b43c2ec899430fa22c488991063045089f21e6b8a086c9764ba5e3443c96b0ce1ec948710c72b47487d1b223c8c8831c628c4f91f2aa53c20c25e928d11324391f0ab23c4f94f0ce608978d10fa47caa94f1463644f8ad24cbb8559ae50d231130c71324bd5d2b65548f9432d653ca08830f23a46c84c9a21f48794a10e29c588611261dc2ac8c87709268821cd90e2284308931d215d510ab2944e90d0c146c4c86712e12f264c72861566b90f2d45844c8a113e2141989d12623c6384286b8a624c264c71825583092f13f46426d4f12531c8a88b08b50c2d49313a91848cc116153c74a1e17d2a62ee869a95e42086511956c9d9670a753c748a1302294434b12aa50c3b8ad2c21324ea96135286a592f2462c4509612362745586c8aa4544298114a474a30564409414b44a44957b2464ed4b3042651b0991842ad4f22a27c4e9c60a112622c5a92131c8d8b125cb7))))
(br 107
(k 9 27 0x2cd2928216611a2263e976558558aba425388a8b7ac6a8859829d212eca08912deb08588b78ba6195314f4dc1b22ea5a17a4f92303e8c12ec468c50fe574488d90bb4950d0b30972c623c284869262cc899761b2968c11221869b9535ec2ac6280baa09b22aa618508fa464538e92ec918c2183102186b096f2ec59867a26434918ce2641b2559150969565e89098a4342646c94a24a5d8a131c08f1561a4bb2861452114221c588810f21fca993718231c488670bb5744c96a03b96129e64ca392b0e950c498b32ec63a4218eba8870ab44c4f8c10c130c4c8558bb574489160b718a458c118e2f458858aa667c484b7182585411912c4b595d191554dd9530b14a4c38a1a6a21a8c8a1a3e67cbb07739c25c4586329eba83a455906b3858d411631f49b14148c4852d0338b548c2186315a4b4ab9692c24644b88b1433a5370bb4bc2f42f4d90da55c538ab1232dc2ad2111a31c2f52f0c7254194ad0bd45419c6394228229c638831b23f8bb8832d42ac970b73042f4bb06717625cb12cd1b059a52214488a114a58c2488f19130c25c810a52545a8c516729e3382794f126304b72f61862d816d4926c30cc70b114330cb596d4dc0961ad372c6c18528c506130c8b14315d4a4185372565244d9153a50f)
(br 137
(k 9 29 0x3d10e24a10aa198e22c09150caa8e3136b796348cac843aa21dcad88696f5fcc9863a562869783babe0fa31cbb0598ad1423143e95b2be1ec4f95620cb39af19e21ccda7618639cad96716748cb192f12261d7b09db0623c6105a85a99e5e4971925ec15c2198612e3b8b3ac651c2c23f9a72a651cab8b62aea7815d4f0812d4608c291e17c5689b0ab8ee619612ec15661861ace6882d47f24616cb489929e344bd8c534e62c338cf123274a988f21c184428bca9a5548e84eab22463a8689b2246648bb0b51924b8bd18a63a7e0c70994a4438618b30b333c5eaf62ae55867ba62b86d36a2cc5698d1b219e3656f1822845eb2208f63d0d0cf1c610e33cc76840cf4a44794622c28cd937615c71a4617a2ac2b9061922846889927c24663855c6b30c678ee06721d5f0b317f28655c608d10d6639ce08f1565183598e434b504c93623d3f0a33152d28e25c8f94f52c30431c18a51862956a59b22845896910a26c2c4790c71844f863a520d129ea589f2761e4679c63a431cc909b14b21cb3067ade2c4608871fc1a230a7e13552c9593f11e50c2b4a525c2cc6485a98e27c718cf1a43246397d25a494688cf2ec39cac92d2861e44a8bb25626cb59470ee2746c8a113e2942144f8a111e1dc7499217650cd10948e92ac870fe07753d3f0e72d47d0c728e18eb08e325618e6885d8e21824388116a10e568164d128c23c7716f08752cb10a52a20ee8688f18a4a4e930d21)
(br 142
(br 138
(k 7 23 0x1222f26c93f26eb3843ab224425c6b0ba27c3f8a309a97a3c85b9d214f46cb1141136c08638c609b31c584b3256254749590d2b58a794939c31cab2644d49582e9224b46389f29c2dc364c73441465e88118a6241469b90f2e25b4d917b4fc5389125619eac8e70bd2ac28ca88792544d4d124216e564e91f42f4628d92823445897616155ca38b327e31428c912a22145b8b0a1e50c4dc9f0a32f4c89231c631cc3)
(k 9 26 0x32216e5a8c310f38c3d89b09b9c6a782dd4f0ba458519062a653d572be21e565230c739c3f8cf0c74345042dd4f14126ca493b26a43c6485e8fe1163646495f2926889110639d1b0e91b23245086916e4ec22d4f0f62644d86d2322449b92516a5588688154446c738c516e9f853d4123e1629b9712564945bd3512a29a4dcb6a1e132b0821d1b1862c5750c09215e430cb11412546290f4fc364a68a11a29b8a6a3e584bd90e4ac908bc98649446d410fa625a912126a46da510f54427ea09921322551911b1324fc87a920fe2cc8d9d23085a8c91321461326395916318e6884d8ce1f431c8709b38c50c6398605d13c8caae09e9b85a9164fc174b48c915648d1b5bc465a514e27d2d04598a2cc2999314118a4c85197a4642654905e48c87f21c994fc294d29d2142538c90a4ace254910518ab16626c718a746c7d12130c4846389913746cb395721a29d810a0a364dcc0ac249419290aa20c33145e8b3a923246c9511d28781d4628a128c2649f246254538c928248495a5a428488e92b21929089087b1922dcc70c72c246d830c918c31ca506726c2928d97a16116ac9835b0627d370b112659c8c8e92b226c9292b54c53c1f4b71ce4ad430a128620ccf13728631c9a94619233d510c709532446ca32d626cac8589162945389f2f64945595138c21cb085e8b74dc488a70d250c3647d19219290890a7616e528649c68792e08b3645389f99264446cc511a146508d131a2546192d12d1b24ad5912d11b29250ca793b27ec18c51d43085296903a46c4f8ab2c45e42ac869495044088da8613663855a561926888688312b2acc30b72864aca48ab1a453c4ad6958453d3511b1925852d4843646492d544bb))
(br 97
(k 9 30 0x18e24c8f92131c5385e8b62c4ada7e49427d351494ac21aa498b50c1dcbb0772f24184e88355c13a51b0e1827184956f1464acab9192464bcab10d2564d5a1055a4227e8683bafa16aae8bcaae2f2a58e31f45bcb39612f65a4ab9910d14841e44c8a5246434a325638c97a5a1564b4b090d286156538b70ca1464e9571c65758d14325a3a4158b71624ac2c4be96121a5189a93a10aab8bb2ba4582ad2b0c95844889914621c328e33142965bc9192b4b4264c91c647c8685929225674aa20a0a92a397d25e29295891a7e2565b9431c68a828d2d18e2929091f12d5bc4d5151622c238c6389d0c750cab8a7494525230b714d4852b43c2d42d50f0a52543489596214329a5289512249443c4893a5d41754918a05628cb103d2d54b0a48e318e29c2ba962c44d92b3261fcc102949152cc99812d656cb196729a5243f94327e868979232ba18a9684d96a46443c51a5610f4a59104c9462d50d0958fe4a46896118a9f89e21a50cb692528e574bf9512325bc97860b0e27e558aaa564b46297614938c9f9912861569589596218b4ad7b1432ec13a4d9461563b818ac22fa4a84a50f27c28cb098a8a82ed2b24623c4fd29146494cc94b11674ab22e23046295111a2743f8c712274c748b12ce5249f88796a25a8684aa5648d370539431ac2944ac2ac4094e20c3883f1dca392918e50c4e9762cc31c930ab18352c588830c516250c3f22c0fc8701b08c8b6868c72dc52c2c4bb15a2dcb5063a964944e9a7292434e192b25e3a4588ce2b22ae31d4b21a9b80d63a4b715a4588712a38c9785d9564f8bc94912a4ac6896d2f6296aa92125a2deae8aeab20ba24c4f43d3b)
(k 7 19 0x2ec8688711929c568d917a18ebd89f16a33c176678339922f44988713e4184348d93f17a418c72dc50c86896a322d4b302ccab2be2b51b0b34fc9a951086a42c191953c504a787712e60ca989f2f65445aa6e358a713a3645888716a53c119074b333c22cb713e1dc4bd630b32f44dd5312ea58a188d90654c499a219e16629c8698e7182d4b713e2f42f4b30c73250f))))))
(br 116
(br 138
(k 9 32 0x3143ac5195930c30cd71761842686b94248430c4ca520d2608304c314643c5091aa485096b1d635c3e8c319a45c99a3a12930c9e8ab1494748d899a56252a197d05da922cd5925e1869a8a493e45c669262b25b9371461b42096130c928610c352435c8e92245c3e84893215a3c82b8712cc26d4f0c327c2c4b70692744b8a90c323430c3ac9717646c1a4ab1522742c4b92c218453c9131418a558619722a47584d0ab1a4b09532524344e88d5642dca104b12e2e24743e9592ec5492913a28ccf053a5214e558a305b1434a4c304b9264c8ac95507e34854ceb45c2dd0f09133c28d250ab19e5090215a0b91dc6b9622cc469290ab3144ba261352dc16e408574a42486521a1d65c8b30b7234679371352848782842ec8121e1256122e54c538b94748d85b94336654c5d8ad30626c898d71665444892514e2849733430cc155c30c8e83ac8113e1a44891319e628712a2156608619ae284850970993ac4a8a115a35c564a913628c598910971ae588588fe2aa5d846c9b1ae45c5d99e19e2e44b8c544c14cc11371324f8598cf12235d25094a3a484609491f4d9)
(br 134
(k 9 35 0x9b0610bb14632e9991b12e2e4758ee2a41dc619ae1765089d2a24a41a46b8b93054914a3344498511b09b1ae4a4a889d09d2ed49226334618a326667807730c9f8652c49088d2a2a494f1822046681444ca9e26cc922e182948a51126159d0c32662eca785d9971492ccc90ca224c28cd24c325a90c3176b0860861a3a1745d88114a4286796e19229e9b92f2522428988991b24a4dc7705da3a99889a962a44a44e8a12e419b4cc9319e61c3397d2be29c4886911a25c4c91b14a19e458499664dc4f94b35c1dcb51461ae6086782a4ab35c8504e9293245c94b2be25c27ca71ae0b44c8a918245c2eca5334266498852361566091719a4943b9d612613a9998d12e56424d2f1625444cd290774dca588b13345cb755c5048e9451d635ca89590934a45a8c1464504a52ba4949794f2325645489d25251cbb0ab24caf8539920ab46c690c919e3e88da7e44c488b50899765c8c103d99e24c9f8691320ee8d99a27c334559432fa2cc4e84f1722849f96e0528ce2dc5899728e27c979766185848d906aa854c4853313e34655899a265744ccb114150ca88898b1514bb1222d84583b96e28a6192f27e4cd4b0429862441ac691292c4a895928a28a5485993a156498a10531523b8464a52d41dc2997216e304d99532b214d3f17f07752c3195b1162cc3d83310650caf99a46ceb0cf1510ee46d452a650d374ec5e42ec9f8cf50450428a425c45c489342274504928991d6ae8475414a43248ea92093614609451725c430c895442ec2d4c313a1fc5189904d3ac508b90c33054d1971972865d88b142524498a32c42c464a368f84a42ba5b894a9a758d2464b496129228ca88bb0995b42a51d04da3a9f8678aa23a8d84e8c1102a289fab21292744d8812e42ac910c12a25144c8892923e8589592d4d9)
(br 140
(br 108
(k 7 32 0x5b8b72a42e85b92625c5189f504d09953121c4909692c24d4949512da154ae87907d020c7d2045596e46ca888f22e5289a91206933cb30c121433c91081254b882eca52b41ae29629a825a4ae8410715441363ea364ec4f84515a29415a5d8a209f14c9d88716e608a30532cc2ecab1455849a9172f428246cbd31227c4785ba4224c308c12d42dc9d)
(k 9 31 0x2948527e1167587110227c3c8d70852b45b86494512a5743099214a6b91d2ac26a49a5226c28a6493e09330ca989f0fc2acb70ad5c4bb0429924c87583388f132544a52448781768992114e648b725c16e544a51d616ca30c30c324c8e8d72cc32424c8546c604488990c2328515290e2484488b314a4e84c88e9565482acc322e2eca991b2d424c4c929186668be9820c351451451495125274948ad0ab35c10a5589d294bb25e0b608130cc910a194670a5192275331322a42ecb510e1165984084e9761ae5596e1769b89488115652c5496f0a935c2ad530bb0f621d370ab2d44a49d03b9560ab22494891126618b70d625459992758488c916e254598a73042dc458ad133514598651825b45aa1e1561026ba369d8618618b316f1662dc53a8a4748984f4ec4c8912a61fc9185b0449350c659c1897623c3d83b96e2cc918a74cc48ca9090986324599532264cd4b00ee5d98626c2e89916e53c548cd2362cca9aae44c8e88714e9f8971466786181dd1307109f30c9b9352c21449ea8a5d85d96a22614e5d86716e6085aa362a42ec449510e24dc598cf18214a5489913e2dc43a7652c1025293d25c44ca313b43c29c4a50f171252998a8a76176204b8b1e0f44d4a2ac228a54863d4527a24ca896125c4cd4104952c54c3596f0fe5a4b193310621cae87b26a1dc29cb332a4ec528a2ac28d852c87894a3640844aba21ea884b8825858108912620c2d9566b89f85d99327627c548890e22648b84da4a6845bd8d2c6c08850bb2525153306b902878a289212e224c0ac227a288c69468e97a3262529f9531452dc2ec97129574c18a2ac63266b8670831268d8c18c322c252a293d2e225cb189354418646d452c65c45e93727e54d4b11b19e30d2106499a4e9231462f2574488c113a2d4648cd43c28a618bb12e46c878a31325c48f1231122ec3d89318235c4f8a719a2d44b8a91465bc8d89d3ad1f))
(br 142
(br 141
(k 8 21 0x2cc6c88912a2643152334a3ac9a85d2cc4490e55c246438ce45c29e2a6559350c9174b330658c4492e1611925994e10a1567594a17a48c55cab28c48c770599232ac2f4a114a2c45c93364c282174eb0ee28c338a72a4136b08a79561dc53d3d0f64d42f42f49b22428c1a54f3141dc559b204b25c9315f2d23145c8d912ac88524529922e85e8a52c4bb05304720c4493314f43c2acb914f21e59844a6e26ea184b8a51742ad7d0b348c459ae0b92cccd0a90d91365889524258448ca1049162528b18a56046684298a156524c904c9414dc174ab2a6ab8529352460924d8b32f4162a98a914a2f4508a325c2be598a717a2ec2ccb092322e1f43587b2864f4628771129b85995654c14c9715ccf)
(br 135
(k 8 23 0x1662dc448771292664985b93616e458684b92526c84ca92081325590971724f8628b928c28a5b84b9725384ec26c548a56044487f172408a7166284cd1265c8c09ae3349987f14e26c448a306227c52841166144334a1292b086492214e5a44f87f19a28c9194727e5143e91727a525210d927647c448c50fe2a45e9490a32c4490a712e4ec5489f14a47ca48510b7284284bd09b13e25c25cbd1422948b9330eb2a43f85b94e4089115c2f44089f14629c85)
(k 9 26 0x19e252588b907d0b4494bd1362ac8984ec9e97726ab494f31229e9596b0c351ca18af95317d53d290b48fa5bd1f0d72be0892c4c312a5aca78b955c5ac612922be2be9dac228e2c64ed2b09753c4ad1f14f5843387b17d60c59a8216653c2acb89869b97609daf650cb19292eca48b919a26ca78abac22445899129c605591423252523e50c2287d362186b0892b22104584512922c23082a52550430cb112326c102459254f44ec6194323e5246694e12647c8989b2f24944ed41292949d60b325cb493724610a6194305c8ab214b7afa13229ca90972842493b153286294b709b1862dc7d13708530d930a7136284cd0a2861a3e4a89b27a13694861b02186428b491223e538bea86162d284dd4f284bb09914a2ae558a716236429ca909b2ec508948c214e30c7d185504eb4fc51853824cbb294294b711a176628b330e15f2ec4d89f0d22dcb914119e2dc970c316e7580fcb90925185d8a710628a628871ae33c7585c96628d490b928450c958b311a1846295f112214a49b218691826cc385249e87f11a3b87d30c5089329eab88992e0952ec45b2648c524eb0b90fa22d7f0bb1ec22c1dcc328c55d172ac35c66913141252604b89b24fc3f8b31d64ec2e4bb29215644895195210a7ab25ec3093d1122eca287b35657c5888331e1422c24dc810a92c429c912a624c2555f10651457ca298f08e2849b9762c242ad226e2ed291614842ae20c850aba6e3b9ab13624ca292b50454c2cd3728a2142dd412426c85c44a8d7204898cf16e2cc57cb89131225ed4517253ca0a76051961286b790664cd58cd282c885e93748d33)))
(br 144
(k 9 30 0xa78458ee45c9787b0c34cc478998fe0a25190f1d650c30c9312e276ab94312a5543f8b535c2acb70ab30c66830ade23c24d450fa176958c15043142cc5c8eb2da24c6694a2766190a28a4f45b17624c629565ec608972da53c6684b972514918a32663acc596f0b75558f13b28ab8842a4a674093274be8890fe44c518ad18230d4d0972825588511323c8d91a28a179514a58c530c518b517929423c89087544678a724a2749e9992368f8309421452941232954d16aa789f0fa45c99999236116b0841a3e28aa1822c5d923294598ad33caa860ae21d6468a6afa18a929133642260d22ed3d1d628ca533a3046286112e1946682dd3b14344c29449a7a29c28c2249311a3b8a2849a7662856b3a25c494a124616e58455a9e4085c54b2825b45d97d15a22662c998d2234b089da86102aa91b24a6c84b9452368fa6a18614b30c4b9851468f9512c22cc47c930c3112a189e8ba15a0f25294e23e186b799d2fa26cc296127aa696b13d23e75875a2e48c514514bb1d621c4b9611568993313b28645cc392323e9a8a191a0b35044d44985b4eca2a9e0c525c5191b31645c52933226aa8918418d71d63148b11a4ec1a44e96622e514a589b2ac29e55a26156308aaa666c853ccf18a3649189f11a27a7590a9482e44b87d29e348c11b2274679250439863ad6b28e174288a718a2d450a9216b55cca89714248c9794706350418ca70fa3022aea0861afa558b70a1292679331412929281131dd5f55c3e99d0c64f475ae205394b226ab9862948791b19a3ac510cd16e43c8d8eb45c30ca78eb14a126898ab08523c514a719e1865ba520eb4f42ec29cc3282a292b2da8f8ab94f25246c529451d644c91a6a0b72ec2266a45b9763acb4935494598b913545ca78a2a821562943acb90bb274a7a7a186948a0a7e2de5853303b9766789991746c53d0f4ecc9)
(br 148
(br 162
(k 9 28 0x13a18616e4f4692aa4ac568a54eca887f0419764993f23643c50d8709f292b5830c2dceb1ae9d88f1361624987d57416648c8d8ab24d4f09d9ae998628c119e3349f8a521c24c408c129c0b16043caae1c4cc84eaa22cc268870c235c4d8ad14a334928cf1824b859d3b50418635c339b331e44ca9a9646c9a8931412861f457cc330a29cbb0ad1fc9f9230a712330ceb25611687a3e11614f2562b98b14f26cb729212e629330c52742283488318a4cc6087928259853cbb2260ca589332924accf02e54f13e1ac4e8831361fcc592b204529560e25349a8c214a569b21761064d9231b252c2dc5392e28258aa6afa6650c4cd9309b46c87853a9648cc08569b20a78ba61ca725c29c4da4a6b89291e5744945d87d2d61e43f8ad2662181264092e2c4c51232a6bd87587d27c27c998569269d8af92330e5ac568b1266898758479ae4ec5b8c514e27c0fa929491ec9e8b115a2822a86b1361a49f91b10648c3ac7f2ac25caf86d27e43c9188f27653c6b8b10fe1e44f8ad14e4385383da82544878ad11e1044f8b122648c3f86d1361c4999721761c45048129446c1626b97b15a4cc4f84094a5249e9764ec3c8a733c494a589f1062ac5c93d14e25c568792cc2241e44711e27c2ecc13324cc9194b30cbd)
(k 9 28 0x3ad3f2d6ae90a534ac93503252529e50ceb4ec53d550b16644ec75aa228c18228c528539767588f0fe132a691710e2864dca48ad1364ac519862e426d550a735cbd0b09d653c4d8670fe0fe308ad16217a528b922e33c5d9b244c498899ae5acac98f192214bb19e59c5386b8cf14a264d907d2e25e94b22e2965b8ab85e9063f89da9219a28c4787b1869b9410d948c5840fea78ce17a538b728226aa194924a16e6491726e19a9185291226e619d699830c558cf0ba4285ba4a45ca08d70a79711624945b9ab292758759364eca08d711e5e89914624caca7a2820d716627aa094f1462c4b397a1ae5842c54f1362ac569b26ac54c5b1616543ac5590a146528cf52cac8c105e96129e50cca95919e304d5a96215510ab44c6689325c18228cc694d1ae6197717644c678b71262b495a3e22c2cc2f4a098127a524d719a47c2aa4d4b308720ca99b14ec5259915714aae8ab841a7654c890b924c29eafa661725189fa4629e24a598b91622a65749fa7a4d453c2cc972924ed550aea9eaf85191248c669d68d89b8eb27e4f4365490b747c16e4b89b2f49991709729c3e83acb765427c5e9822924cd8b0bd29e3ac628ca9629282e4d956452c5e5554ec2cc7599212617a4ecb71ae224b08599925644daba1724285e9460aa93d2dd3b23e48c3f8a313e2cc428a53350f))
(k 9 31 0xa31b216ea08a12a229c8f9491410ee5e8890c6a4655ca888f28e664508b327a4bc20d3b0a34dca9851a26558565370772ac5398616b1365e8672f233cd724651c628c952c8f86916e30c9d88712212ea49930c3282ac9510fe14152ccd0bd0b71815a4d70b747c9d84dab252426c539490fa6188f8a11b22243e89f30217a648ac93655c810c32869b8588d233a304cd0650c32ac4f8a9936335412ec3644d8772760d92048f8971a4598a705324644c3c9430c23149e8a193b5a44489f1862cc5395526e5e86c8690e2534b893d0f22249b96a14f544a10a12742ec308c1524eb5141c46082dcd722633413a509d61443086c93d0712c4629820ca48a8a6b412ebe91a2b2a38ac9462642ad351375455d15716f0bb2855f1d61fcd599d31e304c88691915545654915316c28c64a9648c2842eccd4dc55d511372142c4d9052571514a88a319244cde97a1469aa661022cc628a117633c589492460812f4174b1156276169490da214162a08d212e2ac991162742c4a11232cc28a5e96a1232829e9821622a84d8bb12e2acae8a71422747d0b1234d709189d3acc90c92441163ac774d44ec4c99a26a44a3616e05ea9212ea8a8a264174550d21f4d714627c2dcc51573344895911f3250f)))))))
(br 140
(br 141
(k 9 32 0x428678ee4c85b98247c35ce712f2ecbe92312616e668669a21810b753c5a92132a2c83453b6ac31c598b5242b68bb332528318e72662ec7192314624c2dcc72c23046691f2e435cab8b70b73ad5d1210c7294a58cf2ba33434a8a0eb264a78d70c6244af875956654438cf4542e4758e752431c5c92110e1a72dd3b0eb16e689230c72242e49117633c33d1f1821ae738a305d05b9a2239712c23042e48912248c1dccf33424c504a5515350d719a3ac5d94928a2e42e4ab09a1a47389d9a29685a8242528eb20c519372b6a092f0b954c8b52c2b10a2a4c28413225fc4d5370eb454be95b29e43426d250a59ae3ac48906ba8a5845a6a1f4242559a2b68a5ad232253c4490d58414a418d216e3ac5a8d129ec586b92316667868a5a16e4bc51a660d74d5710a2ac64cc978a30ea3ac8aabe1aea49b20c71b253c99a761b2514638a2a825c8bb14139c4ed2f02e90615628214aa7a964f4609452cc2dce70c61ce9193335c31c5c9a217210a608d90ab2648f9d61ce364a30930cf1d6a092d182276688890b747c4ece7246514cd4a45044a4a78912e453ca0b222829a85c9b21724d97d2e23040fe25c8726609b3053d09b19c294c70948d61d5410991e42883f9410f231cd90d94bc2d49797614a31c910d92ac1fcb935c5197a161122969450449794f467b024d4ae84ec449492d64cc3f88b1569e9720c45b8b395b2c22e496824a6a495210974bc484969632f22dcc09492ea5c4ae94b434c5813cb953c4845b90d26c39d2306382396613a539371c69d85f0e733c2cc5d1520fa274189250c221464c472dc2249b0bb06b2dd6307b48c1c431a9e10a8f86389b12e1ec4185b91653c718cf264cd0bb10a39c4087f18e2ac9a9821414844a8bb2fa2ea8691e05d2665988b13226c2cc4e96e25a608a90751265588308523ca487f1253641b2598a9956a784b82e98e294890b347c525233acc9)
(br 146
(k 9 28 0x2646541dd590c319e2dd1d4ccc085e91d514474ac89128a448e7031cab9225e9bd32a6048e86393339cbe861ab24d4a2a26176515411351862b4598bb28a6685d88b18e9d81c64c8c32dc454912922cc2685a8ea2966b8890c716a28cab0a92142dd1d0ad544335450b72eceb04f5510810e2b884c92238c3a8b32f43b88e9ce5644a4cd43c44c13e2d8ab16a2b45996318e64cb78a912e9d8a494734252cca9353324ecb49512f435d4113d04f1766444b889122584a09512f44ed590bd144759955141865ea1e0f20824ec3c97a428cd3040b65148108139d210ac98e1ce4591521e51c2f49d94b30c308850910753047188f1662dc759462ec2cca915a334a28d74b47189b3ac224ab2de22c5b8a72c6091214c70fa112d0842aa22665d89705d43c44d4502e885244a88b38b33ac5b8a926aa587594f2de33c3f8c72c62eca885496ea084cceb19e53c9d8c314e9083ac5b8d644c4f4852744ec59896a262dc548449d610a2a8278eb52425d45136226a784124627cc104d9765e8639ce0c74cd1d13b25a151274b70d22144dcb3334c90324ab10e1c631c649512ba5e93325a5a51317d1455042a46b2461564489093344c3c8870a94a45183593a2d4569d60913ac64a6a07d44c44c44cbd31ce704895d2526049095126a8999e29618e5e8ab17628a5a84399e2c24e867a261569a85e8912b42f44e8f21352dd751ce2fa1d52135c20443a3a6c83248f2824d46691d0999ceb383588510e2aca594158c3354f09d0ea4758109136439c358c327a5643b981156898669410ab98675a2a1d69d85aa4214e11e52c6193709a38c678bb1522d5594b4d1)
(br 151
(k 9 27 0x16c7186799a22a6195f02d8cf166cda66ab85b8c32f44cc5594f2443655d0e329e9e830cbb2463658f0bd21c62c9094a266a48ab8ce47c4cc28d2917a324b0899a922c69aa5a05d9566192d2462a4668b31b211c438bd18219c5ba7e0c933455c5655d1762144d4cd30c2ed492be63ca0866a3e3645e93304999acd8a4a460bd2e54f5b42ec969594dc2dcc991f15221c5a91718216e47ccd14a18c5e8cf25c38c38ca39460ce5d93322e2cc4a48b92e25a67899992898ac8cd23e45c6787b14a0b08d6ac8cd10e2b2d18b70cd47ca494f1b229c5e8cf26a2b2599461a23393f1c6a585d8b327a4cc71a7605ea5258c5a8692ec619350972e44cca50bb5ec4894b2824844c9ae2e21863353521a21c4fd3b13d2f44f54114919aae826a59a666b91f1b227a4d51313d4a419d4ed612d2226b39492da58c6685ea7a17a489912422522b45e8c9332485711b22526b86ca6a96825aac88699a4c8bd2fa67444d2917735c2acd92828a98e0e32ba53c62d332465b8d10689725745d92d28c1029a95a1721fc5b932132ac85c84c9566385d8a7926668689355248f83b82655724c918b70e22b4c598f2fa2e42e84c9024f41dca503b94962d3523e1661769498b26a484544910a5624b88ac96a3352d1412ee17490889214c305b94b2261346b8b31c62152d29e23e9e97d151504244409b26088b8558609762dc2445d16126657c5d89313e52cb68752145b4a54b430e45d2d624625752d625ca78ba95909f4b48f95f2924ccb38b713753d5d0d95043445dd5d5f447c6088993a365353242c22952d17b4a45a8d729e524ac94123e2a44b8ad4eceb)
(br 96
(k 9 26 0xb189da526693261829aa658c25261a2e16e718971460b74a51f07596e4eda716c514b5b0609f2048694f28a5ac2885d13420c4d8d712a3d840abe0b74eca295d26a2763a94f0fea085b89f5f428cac96328a45c6388f1351765c9ce02e9329682728a5f44d51f242a4826c5c96e6c89694f1ce5144185d06b4ec2ba2ec5b30cab14f0eb2fa53cae8c32dc4f8911212acc596328e5b48513d1154d426d290791f45d8a32f425225c5a9510fe558c32764fc45ca7a5618e99845cab27c2f48b89f1b2268175295ac4a48509725a454669ce57456495a8e485130b69790daa29671455d41ad490321042a89e9225742adb112d54445c9ea4227aa08738a5986614ba96d13e574758892fa1d4a4ab215944d4f0bc9862ec548971d62ce8b9211456c41ad4129e9d83ea6a18626c488e710a2ec458971666689d929434c91350b7564ca8eb28a5f44ec2e42769a8668b94a45495d11638c638b62152d13b5f4a28d62522e48f06690aa082dcca93251cbe85509a524a289143422e5589f1462b44a8c72662ec9d89b0a623c869b20851563a9660cd07f2428689718e2d86388e19a2a45d9d636415635a26136a484a8d923c22cb305d19a4299208130c428d935c44c5d93f25a18e64863a96282519292f561)
(k 9 26 0xf20c25044087d30c4d94f19e2ec13275845a522962a50f1766b82646384c8922cd612fa27c868248c311653c599635049e86533452d450948a9334238ab13e2d4b49810f25c422d0d0c496a53c814742a48797a0da4f5510638cd10a52cae915264950a51862a4c185f1561448a8cf1d60eb264b198113a5443299a5188a8cd0cd5444b87907733c274c70cf26c33d1d176ac9210cd21e1b44b8518a08993349f0eb184638a58a5a664ac8f945644504ac9294340e2564a2a524ec791612822148e8499164acd7133484558a593345c1dc22c8b90d24c218ab1021ae90a9e14b28cbd0a788169c5e8a0a3e38c504c711e1e427623a429e97226a0bb12e9aa4238c9989f1260b322c878412e46249b1d61c41063ca52296429512e210a2049d0d72a42424d4b928c2051d1212b45448e8d72f4d903aa5a2ec9a842a7a2741a44717a2c25494f04fa4230cac88b29e52cb904286d1665c8eb15229c3e94b13262c4189b60427c4aaba1728682e5514745d425d5118b0c25e4a7ac229e388969662a4a9838a1a1362e8869066699219abc92b10259c9b94b1c6266498851b233ca322a4842153f03b9869d84c89316452c998e71b21e591094a5a4dc8b07d1465a85ca9e051ab2618c729e338948c92ec30ca98a307d2e50f0c321e58d1f0c323cd1)))))
(br 144
(br 96
(br 100
(k 8 31 0x13622c6385330c9e97f0f64bc959434b4a488d0d613e4a8e30852cc16ca721e2c42cc204a74ec4ec30d6110a5b91b07510a3f94f0b30c729c4fa3e07b4ec9e9352c246c9794316227c5b98f2d65045391f25c16c8f84d16212e4484f90a16e9684498629c29ce31451fc18c9b33422c5d9b20ab4943e88912526c27d4f09f44ca189d9622823f83f8c752431d1f2da7585889f16629ce70bb0fe25c479230c74ccb591b1c65b43ad2d12525a8b83ea1a4d4544cd04929ca1)
(k 9 28 0x9a0c32e4a5a3e4088d156144b898908d5640b65c8620970ab2e53b0f229e4f87f11e2b44d8d205383595613d3b0a72ec4ba6a134af92322427c1564cca183d1765c855a4a4089a96a23452d130fa2b44a85c9361026b90d3640ea4ac4d97244d150d90d909b30c91a82144c487d1121e4850ab09b14622e5344f8b52dc4489515a282494b795629c810c31e442a5a16e1a410e558b94d4a10b913d2ac9592526648c63855a2629e13527cb91d4478ac9161562e46ca9a20c204b70439026b84696673831cc35241566c93b0b70a74b48b8873ac3f93314f28c50d5909e2143e8ab14f26cb731e4b44492b15a4ec8bade156638a093b23427642b2618e45d130aba265d8759235248f89e8eb2fa23e9a95925611647d3b21a21a2788d0b91364292f0855ac18eaca922869198608b27c448ad28a1fcc98bb1366b8ab8d910245c5d8a328647c4f8830ba5245387511a35c8992e2861a235cd92262151514f27a1f4598491a235c8f8830d24ac4d87f1c60972dc6b8b91665d8ad11229e5184d13b29ccd0b914e13c8a88518e25c3e8b710612e50ccd11528c8f863a2646c9e8a690e2ae55855a5611a689ce9487186188b176348b508945c5b87594e1ae3882242cc8b1c645d3b1131e44ec4516a19a5389b25c29cb4866887a6a2dd29129614ba85348926aca8a6ada17652d710ad146a0851c2b1763c84484795a3484a4cd1121766b92e2d6a4a3e2261366b933117266758494d72ec13c550a29aea49b212e2826ca2a28614f28d792765d4b594d24a1c435d1b10e314a489511e2cc898ab39cb1))
(br 91
(br 108
(k 9 34 0x17d17912318ea18ad514d08851464cca505d12b0bb53ca50a31a22ac418b129a674328c513e1dc490a11c41f44103e9762585287116a2c4598a12565349704f06122c550529763246914d2141f49b14f4351d14558419ea290d52c1774749695929a5e486a863445287713619d4748b8302c893f5046893353446d7921a52d4f1a12b40c24b54d15a958a6ac25c83154128a694a597128e544ac96112e60cd593b21c19d53c568a52e4d085f1063449986923a5045d852af223a8d93b16a21d3503eaea5845690f11a29e4d97117643443a2a14646ca190d18e2ec9d8b54bc3443e88b10e14aa089988a5f44cd3514f314ca894a8a434288c916a5c5550b9106282a1a3e5d8ab28a674ba9610e221c478c51722045685696627c5088b94f30e0ac5994b1e450d1d11d43c1e89d0a09612aa4590a434958569262c42ec878b626a8a85996118a2c44086b16a1ec3b88f0b664c8b8ab21a4ac4f10f48c434a7a664bcd705d906274438b321e454428c712e38c519591921f499a4a286276a08771c6276b097727e2ac8792f085027b06459ab1435044e8e30fa1c6978391291944bd1531e29a55887ac22829da9e276bc850d4b2fa5344d8bb25a28caa8a1282928a18919432b65ac9f9a50ca4bc9d96121ea792d167514869932668d899a3a45ceb)
(br 100
(k 8 24 0x2e42b2879891c65053b13b31caa92321a176312669ce17234873aea1725084293d2aa276b092e2b225c94a1e5c8490b931c5154b11d26c5d50d26623a5d84d8850ee2e8b899d1a41f48b8ab27e20c9590d092174688bb17c26d8902e89d69c1896f0bb5ecc382e90a27cad89da9610a9997512931cac98610231c4f89b30a1dcda9892a24349e824c852e45889d14f1665653308266aae2820ba20d8947c2ea638b09729782854313d29e9d9d628229ca284744754f2662ac8555c334e725a3444d89eb7a2e2918969d6104214a114f2aa5f49a93d25a605610b90fa8691f46c14b30c3d88f21e4e91f09e2cc3088312e27a4281f49d334588ab04126c215610c33444ece71424b525)
(k 9 31 0x9d2c43e8971163ac3691d08da9a4747190d3625d492989099af2b082ed1d514294618c54d4918510fa08323a2757126a3485d9ce14a428bca5a3c843835cb15a59909289d9862ad791d6142629611254b453c6289239d590b531c30c46d1d34405a5889713a584428ad18e204248a123438ca291b23a2b4738d75044ac7585094a4f44e8d7342144114690fa30ca08b20eb23e5889722a2ec678c713a35c2744b8d21a21883084123a4544b94f0d221c8d0b126c3e89d94a1027396125a215291590830ad0525889b1264f40524d9026042ec6912e5845288505115c3e89d4a41d50d18e4b43899a13b1990a0b4eb396f2aa5dd4d11cde97b0e748c4f96b0a6b025446896914d504bc98f53c4ecb126652c738852a21f416c4ba82a78ab0d229e68866af2294618499ae2c68f89e98e0b124c6192d2765549ea8aab8718d1654334a09234ac4aca79354bc08e55ca514d2c49a823aaa5acce979332062738a113e48c97afa07d0c34ed4143453426a9d84ba9a5ac478e73144e86d3061022b8a110a03a528a708b344214a6872282348a088218e99899afa09e22d1715aa185594d2de30c4395b27638c688738a709db6661c3b89b266ab8e31a24554f10d1f455ca7a2e21e39ca6a861ae4ed2b0c72841a2b39b14b51d0ab871684db88529e1d4689231560ae1b4d706d2b425ca196218e1b52d13b14118353c958a324630c8b13a1023e8a73149984b853c64d3d55c9992d21425d5129a8e8a093323629c689ce09753c2d91d10e30c5693324650c75ad69483147395b14a31c618795345350d22a4acaa8a125aac830c9591714e18424d4d10a4088e8c293b204c68392ea51443d4d1a2a78a514f1dc55c8793525a5145595b256ac8a593328a4b57b062aaeaa8ab89d8d7186948eb2667440296b1a22943b8aba36514a6a7a18a14a8e8852965549988a2b235ca1584b9)))
(br 141
(k 9 25 0xa08a08bb22ca2833d4127653cad11225cb58a0a4a11a29852a2e29c2cc8f0a518e25c3494929e4ec4d93523a5a8639461f41ec9e93522e25c519492e42e4eb048cb93645d926a7861102174a28638eb4745d8b529625c5389513a1e45086c91a246274538a126a6b87d0e25acc50b919e3ac4788534413628c28d3322e5c89994233c458c51412ac35d250d723c4f4948cf29c23c6c96a23a689ce26626c868d7116494c491d11a33c538a51a2174598ad33433c21c53923126518919661d65583b8e323c28ce71230a129cd70cd0ee998458a307711e309761765a8a294329657cb195b1c62aca795545c28c8f8a52763ac5388f1ce688449572aa5f4739412d223c6c9490894ed2515f15624a4b90f1c648c458a31a20c2758b308109221c24cb92462843b99a5696269c8924c1ac9b2aa2be7589731c8b94513d5042252504920c224e309721e57cb30892842ae5d85726638d4f09729e1fca497526a5148e99e1d6628b115724a3442be5989b2c6a09172ac2146791e13b1747383509214c8f9552922e4b189b29e5384188f1d638c59852a9658c5c82eb4e5d49298119a24ca7b7a0eb31c58941156918494999692aaaf92325e4fca5949125266b593b28258ca78b9434c9)
(br 146
(k 8 29 0xcf0ea508b50a70ee21c7389d2c438c9a8712665844e8c50ea2cc5a93e16a57cd925a2b41ce439172be2ecab93d25a5594512d1a43e9492760d27594105899e1f48f020d4d2d229aa49620baca8e70ea4d43e8cd18e6b81dc4f016ade1042d9450ae1f4b090d13e29c2c4ab2ec878eb18e1625183d0348d11dc4ea2a33438d352764b4c310a0ee23c4b93a4f44ad491365d90d2c212e3ace30ab364a791f07d4ec4345593e1132aca490f2be50c418c3514738478ab31c1694108f13e468cf08f2cc282558cf26643c4e98a15118aca8aa1041d6558479765082288d3341845d8d11425888f94e4d4c9)
(k 9 31 0x1166b8b518e11355cbb9631d61752e51f1265844f54125623eb6847c8166455d3b30c4b8b30a2174468cf08d06ba9e5548f8d1294d905293b365891892842854919a1772e429e5cabe1861e5490252764b85291a1a22e8a09496244f823a4652c30c9988b29e61c719232962848908317262ccd0b312633c47d410bb30c6893f26628c439494a422e618cd43cb107912928c2b91d0a318c48c851291145a8a38b62521c8a79ce1ceac83f0a0831d1d4a49185728e45cac98639c5a9a211a50894a76186a48679592922d4738ba186474ac88311609cb887f0fa3347589529e38c598b518a2344b8cf13e3a84f94711e24c4b8d219e2e4528e30d2314cf9452763ac478d71ec2e41fd170e30c328ca714235c35c9f16614f35c8b89f2ec14e434cd39c628739131ae678738b511e33c5c8899ae4b82787392eba96219e1ae5688b2e43a8a112a23c4699116a2042d8eb11227cbb1a24342b81fcbb51c53c679ce1f433ca293b116638a28cf1ce9587391d21426656ac238c629b2a18c911f0b928c47c51863a9275863942246cb95702ecb11925d43252d52443ab20c70b648c55b525043f8b551428c970a58a347ca5061a3e514598a11c46a45294135c31ccd06693328c648b512e1c46b941434252518c91722ac3093f28a1fc47ceb38c29a6184a4c33352b051a1a8a8585490ee2c68f8a71661567186494255c8a90d19a4ac678d7214162478629d62946789710a1f46494522e6c81f47714e1567588753c9d847830d492ec5385d8e3166518b51871fc2c51525a252429230a725c22e4ba7628a678a108522e162998a30b93449d8e316a6c850ca510238c2899b0f62cc758b512e284c709da9e45c9f8b316a31c618a7aae524ab2b52f)))))
(br 134
(k 9 32 0x2e22c24ec368792ba6089727e46ca7861b120c930c558bb0a289116c950489c68f83e9d62d46b835c75a921829d91519a4bcb111512a5848506094925e58cb4a364fc8a94553d41226136524b90b7604b089b28a38cb18c71765ac25a38d3b324c096914f52416c9509935c2cc4d8bb2c63ac855045051f22622557096a5e0bb4bd495641ae26cc1141584308eb22a0d24287922646819a9691f11e30d410e314153c44a5e44c9306693223ca505d8c91d61ae4f8952c21f44d92d0ae11f304968a799a5b89d9560d2679812b22444982694aa083490a2e4449522ce1266691f2ea44caca3a0975049d95916650ca79131022ec9f8b116e73815642932a88409461494bc28d4f2ee26c2ec639ae2aea698124a47475896a3e25a9f875893116544a1a76146738668454cd2c46486ba3a294618e318e2961626694d18631c629d6099266ab92d26c4cc53ceb22a4b4b913f47cb701c4b92dca889f11a294b08cf18e30cb385d23a44cb89250b9181504a321424a5b9512ae1e4a69131132ac4ccb10b15242669d94912e544969ae58435c2592d2264d83ac7d1a944c8505ba5a1029d94f2fa194148690821fc4496b16247c50d231c66688f92d316266899921865ac314b72e4c14a44ec254cd13216e589810fa25e4885d9721563f8a294a25c4bd3f23a44c7712f28428cba85c9430b7564718692c42ec8d1324b426cc719e0eb515251591f446c9102c52523647c9da9a2248a85d1224b4b491d35c23a9292d44c46c919152d22e43e91725a494c105b4eb2648dac21135148e9921464a8324c71722843888111a6249d91b10a33ca68c10d21f45ba5e0608a31551e4b712e31c458a952cb38ab19e3241713221fcd71a4b113b0fa8984fd81584315590c50aa31c6493b182a186ba5e08b302a797224a2dd1d4a4d9)
(br 138
(br 108
(k 9 32 0x6454326e1d69691d1a239c474cf0439562c499a361d6474bd11b2b453d2f2aa1d624639d132aa26c5e8ad26e34453c588ad2c2304ba8bd2964cd1b1331848bae22e252c3e9ae2aebe844cb094f11238c6289f2922ed593024aca18b70c11624ac9b26e35d250b09d65e87511a56ca18b713233d2f30a5543e8593025e4689490489d6588088b118a31c3d84910a3044c9850525e4690eb28e24c4c87d1022dc689792b64fcb092d26c2f49788f2f25846289f2be56c688b112353c6093f2c6438758758a917625cca8b12c631cbd10458d4b0588b728c6393f1ae23c5684098245c969330b10c728d1b2e430238d2518265c688c727e26ca59331355246b12f12f2ce2ac5c8d1176759531492c4c1851ac24cc59d434dc29e408cf2aa5244d8b10ab4944c88d56418e2ea9b8ab28c2c4a7ace38c9f93514f21c4cd913124b46255b0a3162a4851ab28e84892aa0844c58972524738cf0b119ea184986135c4cc8f07d2642042ea4a17228c67aee2c22e4bb9360d74958114f1262643394b1468d825c3e88324a46c338bb53c26cd132a264b70589722645549b5644cc4c89b14f2ee26ca1a6e524928ab14329ea091b0b90e26ccbb93529267ca58ab32a6a4b094617289850ca3604ac8ce94f2c4689d62365049b8a4a864acac91347529)
(k 9 34 0xc30ba2541fca91332e45185d99a31c53cb08978eb2662ec6385e9ae4fc28d4b14f50450d1d2e425e5eae20eb50d810eb3344b4cf25617a23618e51972286c089b143474958cd161099a5e26666a9e574b8854aee25e95842b2a0833343e9372563ac5ea3a19a4d8a79836043acd70b94b453c1d6b89612f54b2dc4bc8905d0d655aae050cbd2e56144c0d753ce292b132694c698511a744c48591125e4b495d33a2acbb8fa655250bb19e10e3091d1264d4bba9213544c0d63e9132c25e9820bb9d6979131712c2a594123a334c34a42143ac8994f0a70a33ac6192b2261f44393f21e2ecbd0ba16e66a52146a485ea4a5b48e8cf544172619220873049593d2861ecb08812a253c898cd1464bcc08b707910e1ecc08be96e28ca89720ab98616c978a94a4a888ba7a2dc669550c34944990f1d64ad2d0b92868e8cf5642f431433429c879ae264438c31d62aeb592614f2b44c8b92f41aea191b62419d13099a9e17d2e4bd2269783498294815a3046911e58c409472a2244d7132224898b719a92860ab2588770cd0b7282524518932a64d4cd21eab99519e1fc3387b099a4a2dc9a93f292ac856b020fa3888711e2661625d8870f623c3f94b1526b85bb2621454c51aee15753c899322a663849935625292365ac1f56314f244b6859a3a5d4e7093157286979372565b438d4f0b115653d2509316231cbb96d29e4d5492262be4dc5d8e33068e831d410ab2e4718cd46c4948d94933c738a49413042a4588b184dd1d26a0b666aae6745888f10e2ae6183106e4c94b11d4cc5e4c10ea2364dc3a9251824d4e727e23a53d0f14331c5d8792dc53c58cc32144bc3049a85915a5dc14666a86968e7236494aa81265b8e31725190f1822745d87f19e52c4391353c24c7388715a304a5a9223c24ceb1131863ac854a4d1135143474a1))
(br 146
(br 148
(br 135
(k 7 18 0x5b84388e9668f95916e4cccd28a1c42f95110e304599ce364344c703d10a574ac88f99a6185b827a9221426d1d1ce364690a90fa304bd05896e3344d8a90b30c4608c71021626186ca46152334738d934231c5d08b314d70a713627c38ca93061826c89e98a174304a313a12ea88a29513246883f8c916e668a4ab2758a793d23a56561)
(br 141
(k 8 23 0xa94ec152a28e32dca787111e2143356114f264a48a31562f46c85994f0fa16e438d914357cc185b885334324e74744ec4ed4f3045ac26c5d90622c2965b9660ba4385b98527622c568b369c54cc7a7a13ad096b2ccb09812ee39ccf91d3061529eb661520ba14cb15f42a62eb261664f4630b10f6668a9961304304470cf13229cc294917a39c264ad14f30a11c60976a1860a6a29e999ae27a4eca79a21362a4518851b22ad230638972f4428a299217a8f8a990e554918d926610eb78c399a344eb)
(k 9 31 0xd9604bd27a524468c50315812a4264b75042a4790411364e8a708358426d951121540e35047d22e4f44e89b11e44cbb99214330240ab2156618b098e04f96e3484529231c448551922ac538538b71563e85e94631e8987193d1465dcc324647cc108f1412c4bd5bcb598127a684bb2260c45f44713e1b2459ae1768e83c92f1f4bd88990e48c25e2cc5da827584093a17623c5898a162448978b12266484d8d71d64744385d96ea88458c911f2dcc30e70c92dc349492765ec324c30a931450cc294f13638c4393d2f4918618c924644ae2097504369492be3145388930223cc7029c5b9d65e95f10e09f204c314f2c42dcab0eb1fc2f59d0b892b55d6b0eb22657d8f0eb2266c9590c90c952c95834ab247d490eb16e918278ab31c2cc2f4d70d22dcac8899364b84389f15a14e2dca912e35d3b0d729673982a28559a216e29c2f638c4daf22742b46093e152324b588253c2c8274e7644304892461763f8a78b73ad450c916e4c85390a28a6384c9a228ccd05a4aa95f2cea78c7214a585d8ab97a898b108996126cd928a48c28a5d9ae041a9e5bccd0be1668983f9ae738418a5982274688d911e31c898c91522ccb0ab21a2324a298618639c6c99526a324b08d1296565490c31923043e8a908335c4c94b4ec2145b84193e2766188997a1520fe5e8b75bc16e669594dc2266095936453d2f2460c155c6b92318ea4991137544364d13ad33)))
(br 108
(k 9 31 0x26a2044e88b13221c38d1d16f3ac3acc914544c5183ac898bd19ec09891824cd4b12f0fe43c9993713a2d46b8c110e28c7d02f4688c152c998b11055d0c496626a558a30fa1328e8cf1a24888509794b6252d0e31332dcb73044093716a16655a965148b8bb02991e264a391744c25e62a9a604689d61fc25c7d13331c2cce70758b752c9994603f9321f4c113e1444b945176604408d229a5151d14b22631c5594521c6041dcb71ce31c508d12c22ec8ea6a0c19d645cb716a4cc418a91a238c73a1e176344439332c423c31c9926a67ab21222ac438bb0fa39c6784b98e604688a29629d91b08511b116156759222eca68588aa122648488eb19ea286b9360d752c438fa05d264438e719e2c559043ace5644c8d121e31ca8a3a1825649795118e51c9589b26658c96946a4810e458970ab31cd725e1fc5184c821d6b14b604bd15323c52ca798217a5187189910a23cb095531448c5a94f1828d8a59a24b4eb0605672f262caa96125e75a6a12e46ccf15728a1365b95528616e4b49926a1f4b18c719eac8519762762964ec6b25653ce7030633a362365d9ae58823ca2a9653c608852461fc4595123631cb199228a16255ca4ade604b18c512e3246388d976344a895947541)
(k 9 26 0x1526b87189b0a947c48a8a1364c88d8b228c6385e8753ac1d45e8912144ecab163664514c313b1d6a4875869564514e70eb13218a668911ae30cca830d591d49e94913d2f428ce74b45a42655954452c1664c89f3ac678bd082296b1838ceb4ec4ccbb0eb53ceb0ba62c9d96314e53c548772de1fc5d8972ac30475a8a1322a43e8e717a2ac3b8cf14e31c5109146c4e82962ed613ac9a8c20bb514b785526a62ca596329ea889e91b47438ca288d0f646c3b8ab19e27c5389d0c22a47394f12e4ecb113d04bc4f54f17438c6b3ac25c4123e39c5648b52cc58a5ac61fc52d3b0a28ba5d89da3623622e2a49b13b2cc26cbb23e39c3f8e3334122a285b8c1334b10b71320d63348517a1dca891f1ce2ec3ea3aa09920b33ac8e94244c26eac83b8b51025346391f11658c67a962dc30d0f0c953c468b10bb1864d851a361375bc638ab2762ec54850a368e88513b10a47c8e8b12a2a08279ce1522ec718c321e669130618aca96574509690c92ec5b85510a2b45aaa205d4f5491524ec19248b1a1d6a682b49914e2a4718bb09a44c41099112668614b4d1)))
(br 141
(k 8 22 0x588a08951629e92d33a2844dcba89e94f29229c50952184d11891ae294a68b92ec18155cb382eaea9e90a28228cb3ac20c9244308a92c231a2e9450c9604ad88d246644968d733464a824f4282689522f4509671412c45d46697248c58c9eb222924f5710cd2143456115753cbb85b9d635d4309ea825d56910e051a6e4d55727e2f22ea51a821622ce325496042147917518d3025054916e1d639ccf92d0f259c6b8b350d6f1411625d8b39752e2b48af858a9e5242c54514f5343c8712d2c89b229218d5242dca32c4a29572760c524cb08993345f4ab8f61452c42c46c95753d5b0438bac192d1ce29e428b39813245844ec3352d1ce688c90c9162448afa9e302be8beae225aa48a7a8a38d4316b0b124c5294d382324449873422145e8e71535042a458b02132525910c6aae63ca4ac21ce664d14f529)
(k 9 27 0x14730cd14b45e8b11b238ca786cac620c9185da6a1fc9e824d2939c538c39235444b86689999129e1d4b91622ec9f847c958992c4c48a1a5a6c8791672a4535691451629b82a25d8c712e51458a821e46c9921526244c86923e2f4c38651c62ac458971724fd3d0a33264aca78e736e544459a5302184a28688b39871a2589891ce584bb09b4fc2de968851521f4b0b5a1361ce29d3309b31c8b8611764fc588a7a762aea289fa5625a8f99a286184d693710a26c3e9611324b8ab0b9192584a685c9323453d0264971869f90e94850cc918e28c71971352674ad89fa5647cb093d0a0946584ad99d15661cc091f345752dc4f4948a316224c4fd3b1691261dc919615149689eaa2224488a123e19a688952267584caae5a53d28e45c9996312956c4383113e48c2c4a316a1dc3654f2d60aba7a94a3e23e688c7142162a189530659d0f1290a5364539512a638c4b9811d62561522c45d9334a4918c9091a666886ca1e56c2661333654d5e45c8c912a334438c32869b84d8773ac33a9b95717d4ad45095b3a45c345291c6624c8a5a09f28a9b849322264499632fa5a45098924643c648cd61413e969435841ce265294f445ca7a825bab20b92d61fccface564588949863ad49)))))))))
(br 135
(br 115
(br 97
(k 9 31 0x27a5b9432da574598af324528bd26a194c589098e192968892a6244534529892d644c3387f10e26c5e8b12e42dcd12922f69497f0810a7274a89272de224a48b910a2f6554a58852623052922612944c8f55c2529089aa86252919532ba4b44d94618a28a53a3a13a14e609232562c48f932262998a58b745423c8a95a28686860833444d7b14e6094514b1629184ca560ae4d8158a3132e1828d150f43048b03d5dc51d0d0c11168ca522322565885d16a4343d8a713c30425266899a56ac866a262262791932428e948c92143021f44e84f0fe514b89932329488519a388609452565744297135c4652709d13629c8ba422b25145695125648c8691750c4cc9a92324422464a3a13a0b152cb599a0cd564a716932a5ccc793f2d648cafa56266c184da7a1122c5470aca962444094554410e5389e2a2a1866d4b47c28e91aee28ac089490a26a9392112345c5151d11323a45ca3a322528a9a21362965ac5e87b2ba21460943266315234c52509f8c713f4a52b11e59c458a325a4c49a8b50f611f48d4b0ba296a19831435bc4ac23ea18622cc528b50ba5bc5188f1ac0ba9594e09d29247c459730a62623d893286918b195a60c5a8a751c1aca998a46511)
(k 9 31 0x9b07d14b03da2660a4a1325c85887f1262744c89114a2e48c9434cc5e8608d616e494d111d11135c5c86b1124d8b511f2621fc8b15355ca325629c4845cd4927e5ac9894b15b296918bb93a246aa95d1311ae9289e94d1aeb192b286106a28949250cd172244ada625884daa625257c52a6626228c4494926617519063a7a4acae8a917a514a18b5262232998b10bd26c6c95f44c52c898a747c2522c45c8792ba4c4688669294642c53328c2f54928a474648d94d44c51709493126a6b8d919231ca189d1268882dc539b28684c98a8d85b93e1212321fd252620ea4d49e83d13a35d252220f6aba9653ca187f0919a2ad8445232863e826d112ae50d9b1155aca310d2d42f4d9066ab6499170b10ab94649d292d6458c514e0aca2a58cb495110a5199316e49c548d919254c5c9192b650d330a9ad612691906136bd892a565793b02bc1a4d70fa60430a962c4488a114f3246394526249d252221151ae94ab61294f4888d624a908ad8c74742524b49e9212625144ea461923e891a4a1ac9b09314b48cad91629a286909720c115a9486511e54c4e8a512645557089a429d85b88fa4a454948c512655c9d86b14e86894933464b3))
(br 136
(br 97
(br 113
(k 9 26 0x11521c4f82b8791aca509f19c628b317a29c638ad17f28e4dc8752c21c4fb4e09b21c8504ca9626c528bd15a0f43100c46b2bc5687f01b26c5398222e304408c514e4a4c8a422ae27c758670fe29c909922861ac5793723e26c4dc9f18e16c4592a099296bd9214ac27808f49cd998706c0f55d0b65ac8e9470a19d6524a38ce2549593710ebd84f2c414351c438533264a57b2d66acc5863b025bca98458d3ace24c4f91710e51ceb15552c5ad150a1ab2928b3a3e14a968b5a561292d624cb12e25b48e92d29a16c23ceb0a64ac2c47110a98a462de15950ca492526a4dc3ac875443c9931212ce49d790912a2bd96b0c92424c45e8a51845652b11d68462849ca686304e1921e8bd24a29c3391e4ac9b99323a3049a8af2c42f4568951328a8608870795c41e5350991ac5284c4c111667452951256ac8359491245643d0991a49092518a0a7554929620d2132305595345649b92a262294539922a28ca962e8a485acad1794649109105d214c90918a52322344a87f3ac4991d1164a4648851e4255910c90489d64293e0fe214812b25f8a9852a5214e9891f3222d69a91526e12a48445cb115a2cc5385fb221d68a88b87ea18ac8c113a17e568c914348448cbd94313616cb1060ab24844a85723a19c9a89190e4dc5f8c96f43adab14e10e1624889514a32429c5111618c15d171514645d49c7b)
(br 138
(k 8 26 0x3cb2a4d48e8492c4628bd12615a03634ca183491e35cb10992cc628bd5ec538b7104478531024dc5986915a474498c517a26c9893e13e4c43590a2b24a840859252214bf0d12bc34cc70a59a25182965657b50cc592d27e286be91f2621462b450d595844d84ea5614b5eca4a6e31c910589d61a2a18a48d2908a5849c9950c2b8af14631cc89820d615abd94b0ac91e7589b1a74ac0f248ac22c26289b9822964acc717416451d492562046399f14b5bc498a5b523144ad21060936bc8a39a92b40b2408b72fc5bc5ec9d126c88a48792f250c4c9a247d23)
(k 9 29 0xa394b4dc2b22564c9625a82644896d275bd099056be89b9495844ec1324ea4e4f82d5275742782b90a2a215a4e83449d0f44296109e18822c4d9624acc98851740d63454713e4c4b08531a64644d92d296478a386888f1d64f94e6442deb394b39a6acc89a917e3449097d27e5b4cb85ba560612745723a4b41fd252629189884c430ade5f44893a5848c8a724c0c231627ade5840ba314a72649591916124a28ea9a965f452d371590f429c4890a15329cd120410abc94b24e6384588e9a259ccb9a91a621c52d3b0651a27589f9672a65684c5696242645714b1d650c9da922769082b8a71625342e99229a19258a562768c81924e99b52c2e92112659cc705ad272a64fd431d648c9891923d1f09908553452c6493a4c4610da34c578a58f2604a682b14d484b384eab22623f85b85ba6254c4c49ba760feac9872c4534850855f42626489917a1fcc08b315a9289d98abd8958eb13c146a59214d46b85545293b04e9d6aeaf69389a8d315929cc892529a28c9880f42ba964c4468bf14a2ae648bd3ac325211022a63f8c512659c9f1190a74ecd39533065644d94d16f4ac279671461f4c113b262162b58a3aba61c6285fae21fc1fd27127296b38274d128c49cd70a3aba604a893f2de52c9584e8fa2944ec8114d3325753107b2fd5904d96732e4fc599992e6588ad2a26543e9821552c468a4291856493182554919214b529)))
(br 100
(k 8 23 0xa793b08f2622641ec4397e4ec26c930b314f31d1d0ee91845a8e07d0b3474e327c57425c8b0c24ec93ad60bf38c8ea4a3442fc4f8b318e25c3a49329c09746ca99372964d49d89f0c65fa2e0a7a3a8d96e12695827c5997e3043d94722e0fa12d4a4bf1d21ac8d88d9664744a9212dc0f47d29a2f4478990ee4f83d92e60c4e8d118226c8b9c6166274a503a49d0da2144a9352dca491d1222945e8e324c2cc7f1422de38c918918b34a4368572a623c8d85d23a5891f3ac51c54c4a52352c9d859a6a22ca184792658c47ca7ada4b4494458bf28658ca893b2da3149690a49c8e88f98e4dcaf)
(br 94
(k 9 26 0x9fa9e4b49a85d0f68d93b1625448a9251270b32764c93109926c9294b4a4315370a35aca385888f2bc494c703fa3624c6396a18e46c92a5615c2764384ca2a47c6288e8af26e49c988812c42d4bf11d28c51c31d1d256929a61254a42b854d5b29e3147488323e1fca5a4e50c9d89314b2d49f1531364545795924e51ca195b29e4ec7494b12e2dc47a2e1ae474a70929b245c0f65786c90a2cc21c8d0f20924f88114f294365171a607d2bc59926256608a34a4136578949a61eca495d1462cca18a117e58894824ce91065798b0f22cc2cc9f0b72fc4a4a319113ebe85185327e49cae9170f62dc8705fa52b794329c264b502e94e45ca796d16a252a691d25a5751b094ae6252958ad16a8f9d626a4549691b04954b2b25b48e95b2cea392d286284959d607d24ca391d14a26cb391b30652d4f14b29e9884c8af29623c1f42b4912fc3acb114f10e598a598e918918d310659cae8439662fc53a4e2b61fca193507b2625f8c114726c9b94d45ce3)
(k 9 35 0xaf3067591d1222bc4d94d0ee15cab88111e4dc6c92b09e182a59164544b856a761c653853a3657c0f22fc6352705258d551b2614929432462624d55d0bf27c74915276535170e328c1167191b27645cc508b97e498458870c13ac2fc9b14a5989189b1663acaf85bd234ec4c493117294a691d15e30818d230eb2cc2786112e1828a8758f61c68b9952de4ac9b9810e34744e91b1264ecae9322de46c4789318a28cb508d96626c578a32ba24cd707198749c7593f15d4ec5793529a4743f97d1464544a55313224e38cb30e32c649d250bf0bf27c9d13b11527d3705d46c21c4d93718a2789d87592709e9189f14e2645189322a45d6f07485d23a294a493522a5f8af15a1ec518991661e88d8571024dc578a712645cd70a70adaa29392312623e8d92113e2a251cbe9535745198109e204b534c2cc1b2484d746c28d511262746395922a18e3a453a3a2b65791713151c28ca995d14e45c4397e11b35d3b0a5a365a86baf62a60a5a526093512a50c8e88f2c4c08a515a2d4508a9aa20ee1312529192d26c5996111e13226cb51812b448ca50a50f452caf36451c26c4387b23a61c3051704f2d56f166c981dd4f1321ac4a8a111e0c45190a2524986c92910aae85892e15e5851504c4d90794a44110a28c4951514e4e9d60d74c4a193b2963a48e8d911d31d1f0318a312e3a4304b122a75818cbf15c8f8a71265848e93727c46c9194b08535cc52dc3ac4e92b07b1493ac9b11e1a65388ba361a65a89529653c46c5b8954c427c9183d38c4289708716e3ac299712322543f8a715a2d4a30ad9a69d84d48a9372c451d270e24ec49cd325a5b42c51d04c962c08318e325c2c4951271c6508ad0b12d4162aa94a214af1310d62541fceb12e29c455430b129434caf13a2142c8a32fc3647d18231cd1))))
(br 139
(k 9 36 0x1310538b10869268a8498bd3644351b07b494b0849915093484a991b24a6b96e759630b938c2e49311e4844689d132126548b103d97262cd92c22466b898a3a104264969453345c86910a759372620dc3389717a4d96e16ea583d9c624638ca504d88524a46c358a72ae758e34ad2910d1c69986b89309d3a4998c61d61b226cd727627c509712c21b44e88512225c909061262766b9160bd2dcb502fa2648121a4ec9a94519a49856c935ac4e91b0ee162908a10e926a484258772fa5c8a9ac266c24c6c95326e584a291d21a284a5899234b724a20c7198a50c2529283da62284d3123126514418bd252454ad025a4da36948d315312d2a68d88b28e236999352861a6a2a3a584489592424ecb897e0e31162c446a4a0b135c9893604626c53a1a584365212864cc8a8970c627c5f9823442ae9485b9b2494a58bf28e304998929c68c85e89885895303a43354d290934742e82c52148c2752512123a4944e91a242474c53ac8696e126539631250a73047585391626c3394d38c474538c150c0d65b89b246314a18bf27c2628d8e92865649393b2329999216e14d17a7590d0611925c48a898ad24844848f0c9294e91224985b92d48c32469a4a49c48d4b1233041ae3249b8c13ac24cbd0c652c91927242494b12c61d652c9d92320ca19332bc3145892911e54c9593330238c4c97f23a4545348ca5a0c1464a296d27a4ec4aca293b4c42dd2113b4740fa8c932232b389498a2ce56890aaa27aa6aae1193050d13b13b27442857a2a314719331324ac86a861621623145c9590a6a7ab78e34844c91909e96e9495d25616e4a4a9a2a244869260794649d8b4a625e89e852caf302949151ae474a28b106089f4a4bd13534cb19430b127a9085798a1822b45b885192344b9a4609f2f4649c61929689489197a50d31494c3)
(br 142
(k 9 28 0x2424ec7910a13110a5b8a1a2a26c43972242b48af1432645ec6891510a584628b94a42648910d524454910990359a2b599b31635ca283d2a222c4d88518a2d475a4a1d69385c85aa4a8c814aa99471669482a51b14d085132a4a460ae4f9570919d6a19b21253aca1923166252a88990c21b2a68c728a5b84c8eb1c62443ad3156425c38cb12364cc5a89344c1ec5b959099524b911b16e2644cc4c51b2e42e52316a518365312a24a45c8a92ae5ac699832269d8518b72841b23e88914629c8f96726224cad93b1668c84088f8d94944c51b12353c5c5332761462bd130988c2588b189290e16c3086312e4cc4f94f29c1e430827d312142dc9714a5992709992647ca13a44a4589450c24ec5c9865e82c529099a3612a6045090a514a88b11a25643b92748c2649f15e51c132998429c66187191b12a56c589811265845454950c4955706c8bd1425449f1292bc8d8d109930caf8b1126758998992d648c6898318e9d87194f4841861866689924c8c8d11422664d83094e0f25884d921364484618d12a247c3b88513227c4d83da464648b13b13629cb091b1324a4a88bd33e465810d919a50cabab21625783145e9662649710d2a418a618619264945e95b159264eb2dc24c9285793b224484d924647c494e3162898458c516e2462dc9319a2666385091225c4f84ec91a262847d04d9622852515b126758126635290ba2346299d0ee27c408eb12a2956117a19a5b8a12464c8498eb24248cc08b124e2dd470949d68f87591b1fc19a498952cd3334a2f4448771022843347b2422c46288715e1fc4598123e5ac4b92728e27ca73a4c9)
(br 82
(k 6 25 0xc911e499231d235c4f831cc914e27c4e9665448f86915e0b33a4a38d72ae1a49688526227d4d1522046882cce92c42fd0d1a69494312128c13a9096e2b448ce31b213248cbd)
(br 138
(k 5 21 0x129564b895e26c5f8b310a2049689518a274568a48bd2966a46696324e5acb116e244758b923e24c48535)
(br 100
(k 9 30 0x1672c52510a2fc3b92d5244a8a918a2f49d8a113a2645c89295e18263860a6a1861864e96b1322845e95b2662ccb714b2622dc75a3e10a274578c72b65ac930c714f4845e8c527656d1b05b8c749449857a8616671892a5a184c0890a362a49395d1314ccd90ca9862fc5b9a208b2742dd251252cc8f9d21c62a45985098e57c1d4af27624a574d907124c2bcb71713144951f1320b751d591d224a28ea494d1d299a1a1a713e5ac428711b22c4a689b55cae85d14d162a78d126647c868a70892ae4ec3e94f0c32642246318e22c4b89b17e2a46c8b11612cca698224224261a462f42a648cb31531327594d28a15c5891f2628d826cb713b31426c909829580fa26caf17a46c549822c44b8609d6186598c513a2a6498d144c48c29cc321a2c44b8b913e718ac859d234c41ec588ab95e1b259a260fa95866a360bd2ccb70918892bc668a913a23c48ca295917a334b70d94c43347f09f38c4f51f18a2cceb0c5112344b795d0d14c4274bf0eb2dc44c669322c2344a8ab215e588ab9361594cca714b51447c4f30d250b713a08d2dc4c9131451328d859916172588578fa49891a4a21aa383e88b0fe4f83142f24c9688b2762fcb709314c4786b0c61144691f18221424c9b3361fc4485f93e49424c4c9252bc24cb108b2cc2742bd2544ceb08d8f225c6087f28a1f44e8811122c4d698f2b2494b59bf0ae49c5f8b711627ca73a529)
(k 8 22 0xa489d31e4d4498812760afaf25896b0fe38c57949484484a30ad17a24a5789f2de17a5197307a2043085790d1ae499272769497a334958d722628ca88a595e4ccb79270c2204498ad2764c8a490a24a1474844852926a5454928a52c33493a6615e4c442b56242c786752931e5cc3f9713265e8b9ade4ec434b99252de27c9aa8660851c988a5a8a5dcb197128627a758a5aba19a9aa4a8f8525294b417a5446289d17e928b926a488a18c130e5144a8ad0af5c43c979091264604670755645c8929624ec969271252dcd1))))))))
(br 115
(br 141
(k 8 35 0xbb1721410b511667ade334a292522e0a66493b172264b11112742ed852420a491126cb12422d52307d2dca191310612133c4c8b709b3249305899e558588991925382464456f27220c558932c45b8ca2de2e4589120b710a5244193b2ec51a320cd504c707b1465f8914e44287b2d24b440923292554a994d06b96a4d94b12a234474409422742a46b8bb2c414e4d99223a558888be14d2aa918d20b735c990ab192489450bb49c16aa594328a89855939143525250bb29a23a3ea7623a44c588992322452f0889768b84e4b52e4d908c94a282a28419ae16254ca595f29a1745285dac659c498a12864b4928b718e5189124e2323245089114e294cd47c2ac299211922fc504b90ab16248c77122628504b114e26515)
(k 9 30 0x3d8bf06ca965044c8c30c733c5886192f25227d274bccf2c4b3861aa23344f8b714624c2cd4356c31d4512916e51cc988910650c978b119e9f8a59291623352518a9186b0ad8c331ca889f14e9d8a5aa60a5a2230cb988914d4849293b2320f64e846892a524d93f162918a72bc12926cb11924645f87b25e28c49d2512629c2224d9292b69f89098e5147f056c9487f1223151114d0b1264a58a3112244c31b213230cc72763343654524a1323246688898696a462a48b11927e48416228c4c986a58891234b428d8524e8f82969496d28c939752d62a458c93a328a84592718e9c84c95624650c4a53928a4bc8f8931363648aa2e55c4b81b2a5a4a30c4bd2d1724ec6448b10a2948e94d15232433c55d290a30650fa9492630c284c70d949496849a3e1b2459170cd52c9d8ab858a4a5b4619921b22e42e4a12ba45c548f60d22844690a0cd2fa588c52c6534678c30fa31c3891d1922e82c4a329a988988669622845f87b276978929290e5390af29e2cc5a93b13a47c628cf13131c5294d099324978c350c4bc9702ccd90668ba9493222c3d85899228e6189110a48c51c81296296a192d09919a2445098b1164b44094329a52cb5923544988a549c4bc98a8a0648ab13e3143c8bf0f6928850af1562245091a364498588a322d4729e1f45a88117229428d4317947496929276908c28678c711d25257a7215e18e969432a22744e52918aa583242ad4b28651ca88c5364508cf14a27458a9e0d931c770968f62726c97e0d931c628c317e2544e89114a428628cf23e48c6187b139324a88a7a52296968854844b85594b2b6204469290fa1666786b14a132588648f61368b88b2a22d4614d705895e2da458a1262244c50479624bc579432621629c98614730c770678f6364bf07747d27445130324909431b2b99312dca78bf136464549872ae224938a117258c51917222454bb))
(br 103
(br 136
(k 9 27 0x4f8613245984596e4a4539231a62141d49d1461d2408bf16a27e1c42cce916e24e9d8a7a42246a08a708f2d423cc71462262a28e9322826245884c9925e45f85851d3a438cafa3e1d28ca365285d86d0b62524288b2ee34c5185296a3a43d94118a9685a89c94629c429232362dc5f89512f274649b20b11462fc91851aba3a51b15d34c23a8d961264132b7a922ec4c5172b22729092513f4b45f4b992d2467189087b0e24e49691717e28c3e8851d226440a8224ea888b8e30f65bcab8d318e4b4908a31764e5290c717628c8ea8e11717e2ed2723a1dc4b89918e28c31d1b44c2debb8bb9b24b4a39512ce5644fd2924a9b9362423f9624596117e5f43d8ab13e1f45448549c5384d9761642c43fa921d23681a4b12548c8898588ce2944f84595613ad887714e4c85d8954e41fc264b131424289ad22c21dc8c9392d44a47484f0a5254c08bb2721ec3585d2426389c94616a4fc638e31a62ed2d30c25230c318932942651309311d2ecd92be0fe9185b13b1324b84c87494a5182d44d88b2422ec4a9b29c82ed1311b28c918919561768b8a707730c066b79365884589712610a4a4a331448c528c50e959cab9212264fc458bb4b4d7)
(br 142
(k 9 30 0x3489727e2345598d4c4748992a4634208752625284c897a66948892a2184224a7875089294a496126238c349421d246c528692a226459a261d2284951d22dc9186d10a508790961443a461089264348e32f2254949192c2504c701c4a53a4a08752525449893908d3645f8c71542ecaba420c2144548a52d462853c53923166748b718a04a96e4e4bc8fa38d3104114a185410a1584b1874a264844c9921320fa484e949c1dc5d9170a11c4309621613249094118e544a384951b48c899332324a45387494f1234944293914e146a38ac8f6324d91231dc2c44c8a112a2947496e16e264e303894112a2fc5ba3644c930b70a13251709b899324a086ca4a4fc42822d21294518b796e51c8c95125259cac93922eab93612e38cab8d31761122425889946c8c89494609a314b896928e48c529592a22a4908a3284224bc8bf1665c45b869071504548511462c22e8990a16d42925088922628c5ba4213222690a52748598bf0ea2dc629512624a4853342545889b2460d92c44987b1362aca494622c938988a789b11225cb146c2c4388950f69085d8b32144cc2953b0bb364918364b317622489952236294ab0b11842ed4714124c2a4cd0bb584295213a4d70b11212822649c9592920ee17e9d962282b09d24c4c3)
(k 9 26 0x5b88d9522aca193b0c74cc5a85b9492c4338d71a6262518548519ae6c826cc911e5047d0a526423ca6a4e1468985b90a30ca48d723ea68a32e25044993b1561466186b8ce50c3e8bf19a1261625091f2945051b16e2261c4c709d48412d49c9b19a274898ab324e911b04f9d250469a7630c5194923e365191453a533044a42619592b61a44c9272261ae2a4b09594ec4292d0e917624c42961152a48618589232664b4b49a917e5852133435c668b518a2645188525a24cb08a94e4564a69420615047d0589324e48da2a146718919131461f43489314a1c69d8852d29880e26b83899a16c40a82134334529a55844e84c9d2224939312424b5191410b309991e5d8a917e2be53897226668669132822cc589d21424c49c93f28a49c4c81d2508bf2ec98a263e8294e91ac44c2848f2ac274b73241452ec5989325a29c3e9ae6ca5e0cd4bc2dc7d1662764c8ab115132898d313b48c23e4ca4e2924d88f93b30c24c529210b6518598972624dc9f91f09949c6394317e2ac495230d72dc5388b0b72269d8929a624a4ecc93645044c88b18e28c6c95124230d2d13b24e25c4589b1562ec49c8f23e2fc4bca31a636491a321524ec938c5112484668939364284c89392109a29c5b8811561a4a512748c6985da3e28c49c9d98619aa48529624b42ecd909f8bb4ec96939604102669491b21a4468a556417624d3b32430c4b499a4e162698a52ae5dc9b0c70931025d8d91334549391f30248c30d2d12d48455a2674a522362643244e51b276152529593349185d9561ec3252712d4a448cd70771592664e5311325cc9392924635cb10bb47c3341dc97a622acb087d28446cd907f12f2ec4b896a624ed1309b14a2648511b34c264c305883f986334d312e3248d8a9156364ab8b73a517)))
(br 100
(br 139
(k 9 37 0x272588c155cc196d12e669762aca789d312674b094d24a2669788b15715ead833b0250cb991109bab64cd3b11b364ba9590cd24e22c888d92524745c8a513a24cbf1223a4a5894a4615724666caf93629657c4e92327c9d8831111d24a40d254c5895e20c4ed8d28a4755713a5596b2862222c4488d91764985d89f1563644196b2fc56c5fa5e04d8b123c4595e3649694328a224630aa9292ec9744c15622d2916e2344f89d0ce25c3b883172464a087f2464c8304319592225d94310652c74899126538578910af4445b98a12e4dca18a730e57ca597324620d1f0e904ece919cb188f08f52c558c52bcbf8ad9162723f852caf26256d4313b4bc4ecbb05789d14e2445fa4e50c5d8b72d288888b0227623ca59893024a49291128622cb488947c0da9491f14e51c6696916e2ec99a5a16119a5b88913649c9889d232a285888924e0ce9c9612324bca18c6ae61275cd291360fe8884a48912729ca28954b4c130c12f4c48e95949caa861a722ce949410ab494348558c331a608888a718ca29810ab3643591f0a74ec22d2d0e22ae444971262dc19a4ba362664f84d84ccb1226618a70589364784d92e46c3c8aca3a162238630960b13048d8a70c6668284574bc4f889858986558a52ec2ec4b9272fce3)
(br 136
(k 9 27 0x7724256c628a394b50cc30990c34841f4a52aeb988e96e18647d3f07720c4ec14d1f24c51c978b718e52cab061ac25983e8a54a4c28938a523a1863e9412fc4fc94a3227e50c8f91924429449c4898624e62a5a15e6c861a6214aa789b093921364ad9471164eca091d14a30c52c15e618ab1b29396224c4858112909f49d6f04a57330c2bd4b3148fa462f218e2929098715652cb487f26e4a45f986614a789b4e41f4508a78a726c91848a7623a4c8988995bcae88ea8216e5884d94a31449d1f46c26c558338c715665ca589b30c4b8968bea4e4e43c88b2ae25d2909ca524c85d8ea24424c559b21761269484f8e218d4f1290a218c558910d62649298223a30c4b87513eb58638948c627c26c9318647cb3093a522625d98d08b364285210d92cc8d9620af53cc50ab18212222c4694f3645d89d1265fa2616b0c32ed1311d4bc5989d13225e8d86189317e638978c329c2641fcbf2965286196e28e31c9b0c723a4848989f15618e6187748c4c4b195b29a52c4f89922622c9292915654c4d92e0f214a244bf2722842786303323a4a94d14317ea58339232c42446924212318c9b12f44c29c5588994a274254992962264584594718e278458bb1c41ecc107f26c44c6712f09129c479622fcc308da4654c978970fe29d4f49ce3)
(k 9 31 0xe30a116e2925cca09c64649b85b9312922e43b91926e2366697656d3b0a55340c6499362764f89d9862bc9384d87196e5585da8e1194ed1f2260772325a51f1332862864ed1f0c215c1dc9316e5d89d96613f30ca78a6a6625d2f1362e605b51d3b2b625cc397d44c23223299a76524a098116e24c630a2b0250459abe17e57d1b13363430c29d3b30225c929411222dcab3a40c293941272284898d927e4c850d2114a54c524cd1022745892f2324c4c32d65752709724cac91f044a4e50c4644f9062e45283d93a6142c257ae615e274408c1264af86392615e458a58a3890912b991947c31c49c4f9812825744e8790c319ce91344ba7605d98e25ca5a5e3054f0c30f61acb58c712e24c4ec4f8932ec4597e11f2729da4a2e647c968932b24785389d91947c2ed4f17e25cb70c311e2dc5889726611e5d8a91161869384794a27ce308e89da4e5792d1432dcc28bf29e4bd3709d85d9d22dc4787f4bcab09095e6c86c8ab26c47c999252a624a9d9433024b42ac9294f2d64746392755c47c5793b18e30c8e9811729c8579b217627c365274bc1c42ac5da5e49825e9992613919d3b0bb1ec5589093e6043e89915f22cac84ca4e0fa24a44a3e132132b09594b4e91312764ba26948514a6a9650cb393714b0991e44892d0c216ea185b99a294c71812869f83f9561320718f6669452c629aa594f24a284558b731c988d94bc264989212965aca791925a3644f84798e938bf0b713224c4d94324e2ccaf13144c2bc30c71a9a2629484f9133645351f0b11b2928588791229985789124a5ac4d8fe15e5487185989b2c4cd15d2ac2c46ca5e608b784a4b331ca593f24e2244a52d14225a89863a3e2741fcab3a41b224cc72de0934ecbf054a3a5b88913a1414cc8e98d2de224cd1412e42dcb105496f26c3fa6e18e365270992ac244c546d23)))
(br 97
(br 136
(k 9 35 0x11e44c9d87f2864bc6389d38c468bf1262143387127e5a4214a7146528391593145c54916a0b606294e47c912f6358529d6939731361dc49ce309e1745584ea4a18a5a8b7246a58538fe14a38c7587f1262dcb791d0ee13c2e92316a5784aa6e31c1c6a58c715648c4e93723e16d2f0948eb28ea589526e5a4a0a2e14a4a47189b12689851c459591ac315131362542ea5a23e314a326422649c255433148c9a11d64a449ce31361f453a724845d8a888b8672460fe4d8d365c2ba3fa522dc5191f1471369c88b1392ec2ed2f11754c28c11a4db2e2ec1fd292aa8989483d9a658cc78bb22e47c47cc50534ec97b5250c75844c5da8e28e9189193624ec788b04d8fe6994b08f3ac12a7596e1562ed3b0eb0c65349d8d35dc49c978b72ee58c9d88f9a61463189d9763b8b69471d62529395b45d73091847906939130b64ec368478e22de644bb91f2423b83b94e2423ac7b07b0e24e8249762dc23c5da5e1224e44c89d45c11a478b71312ed2938c2bc4e8911c660ca893913b1748984595624e9781347b45c9f97e5884c9312964dc1252c49926e4bc8bae66242c4478c731a3ac690bb5a4545490b129c1dc4d067d4b31a56c97a764dc8ba3214b1f434a521312c452d2926c1fc2dc5350c15149c758ab22e4c48f834a525892f12a136a58c715e28c9092d2329189482ad270f68986b0ee2044885d07224e5989b028aa24a84897728e268b722e2a22acb697612a144a70a5a522525da5e14e24e75897a7216c5d9291026c4c69212c4e330449c5a91724652c134bf1364a43ac9291f28629c9b89d9a62bc3188b0d30774eca688b1361fcbd8b9ab650c75a4e24694822d292fc63494a5e226558948bf45c51962176545611231762044894723a8c85a96125e2ac4d8a71024a45f94b11a2541c861246908529264b4e9)
(br 139
(k 8 28 0x1134a4a692717213351d973043a91d02e9824c9a9044a52918e33021825b92f0269829d8a50995645f89b13917248cb18bb1a62144d8e317e5a4930c128a58c699272b24ec8106994b2522ec5ba828c86094d252b088a8932444ec305391729885c9290813052d02824a53324c9b860a3e5dceb30250c47d132c62664d8ab0614ec4a54b14e5644885292917260448a3a1828a82dceb1560954e40c86d0ee454ba96d2aa5041dc4989e1045f8a50c25789b08f3044896224a4e4be9151824a52708fa72458305294b4e9)
(k 9 29 0x1a61ae4cc9d8bf2a650ce92c4b08990a3544b1ae661c5387498e3aca09371332a228c8c8188449261265c85ca321d6a3a720fea18e312931d1f0a35240b14e45aa3e2e4a48672be4bd3f0b10a6976334e90b12e4aca4e19a0ee2fc538a52c64fca1962564b08b518a38ca8b024c45241ec5c89d9262e64a88d3a4a88c50932c4c08e34841c4504e917e5646291312912651c5f8a3a26272a89412c40f674a42028d213a489584264852625788f81d25d9512b226457962b98b52622e44285da325845f89b116172638639c63acb713b1621c66854918a544a09312445344ca5e2245f9792b21d42c5311462746295122aa48b912124c42893a3225e4089794a172464759632265d49f94311257c52a3e2928e84c8b11825b829634a9247c3a8c513a264bb89313619a589591592dc6b9310c144c5f9194a412111226d4d4a4559451224c4a49196040b14854304c962608911125248ca7625e3052d0b911226e16e52d1f24e2ac122a48a51a4c083ba764a4286a5912091524bf2c447c2fd451362acac9471494cc939212d48c89499a282224850611674cc1fd150d728c4289d8b73342d46691528a6392628231294a5a74a4619a24623e305491322ecb10e9224718bf02c54917e1744288123a574998c513a1d444a46488a2ab22528996914523a4dcbb9131ae29c5b8752b224657aa25841d25891f16e9c82a2a4a46988a0a5e266938a0a5a48525)))
(br 68
(k 0 0 0x0)
(br 143
(k 7 21 0x9d8e32cc5b94725e474898b509d8b71dcbb07b26449c908b313229c5d85127c1dc7d23217624a5b9c60651324f9d61131c61a6758a72321626ba728ba221a644ca28a10fa4cc8d8eb1524647485b9764985b94a1c66389f8b748c668b9)
(br 136
(k 9 37 0x1752ba23c459d650ca693f166464a0853cd946c9093b05129ca89822643ac6b0eb1d49b84c92335c4b8a5a2e1d6ac8c709924c1b25aa3a0fa1b4388751265444b88526e35caf0bf0989b24fc9d8711021eceb14e25c8b93a1c64a807d52d231267589515e4745993712e7484751b2ec2366b89712a274719294bc38c9194a11d38ca109195e46c4bcc0959142518e33143ac4f8d72621d69d86126e2ec28c5a89f976558909262763d874a82524494e309d8d29485d8a54bc2bc2b8a509f26c9b8912ba19c8b1233142d4628b31a638c3d929282262759372be9c83ad131234fca395d37a50cca92516624c4b8a32da4bc9b95923a4c8458a308b2fc718c51664dcab8bb12e4e4b714e034d4d1d6304265591764dd2928658cde99d312684a09752ba4ec088a128e5b5392624bc5289131a60cad92345c1763d86c93e22ea388b9364bc365230bb22e60c9b8b325e5f89d94712c0f69d8bf14ea88538538d327c2fd1717694827cbb0c24bc538b50bb45c23d2329e3a88b98a27617e304b9a2e4bc579c61760bb494bf11602e304691661825386c9a624a45cc51592d4ab0ab17e2bc305251d2294304d70c234c5982bcbb22650c488b31c64a47592314a3d892a5e1824c4488d345c1369288b16a388525232c620ca18e326e52c978072e62cc5d8d724a56474a9e156538c60558d29192f0d91565449285b14222c9f0eb2d4305430ee122538af07b08f2ace315545c2cd5923a4ca4e1ae0ce9c94327629e38c519530a348ceb0c1574305410b72d46985fa2e1532dc8b9764bc2624d8e324c8986c9173324885f89b11657c7592352435cb798a1d62fc69956294364e946cb1)
(k 8 26 0x932ec35cb12e626c4c91917e19a4b95903ea3a718a694a176948b911b48c252589191322e46c95e156a598a654a287d2c22044287713a38c9896915224c2c4469b21625082c450b525849912947453c98923236554929572d25857514a29a46c969551324e4b48a5266304b90791392c45d95313a4dc31ab21234c4ac92a1b28c89c86504c9724d84a9521042e44ca322ae6087714b4ec4e46326e4949199a758252348589722043048d2462644ed4114a1326688aab21b22c51d3ac4b8bf28620ce9)))))))))))
(br 152
(k 0 0 0x0)
(br 131
(br 117
(br 115
(br 136
(br 134
(k 7 18 0x162a18d91162a2958a51420c61d4d124a0b53648f91d2324ac52a7216a16ea190b2642fc2995f5cc2ed4d4b45b8af16a3642dcd70912fc4e9412161625d89ca9a1323452528c28c9f8bb2ac8b81d4bb17e36429cd11320c69585da9a1762884c95645c830bf32c2c435cb71962d41a2a3a161a2a585b8b554c93)
(k 9 29 0x18c29c4accd2645a9411a216a5f8b113f21caf892a4210b1e53509b45d4159cb725e52430657aa257c1ad432160b723299b1e2663b8365135ec6d8a19362864bc97097a4a5188b0c145c22a9999a47c1266094329c304b513915e4642bd333444bc908a4a2a5449c8b523e5ecb58db11620cab92508b44c4bc872fc5bb0644ca19213024e42a9590b71f45284c95a232438a31162724bc998b13044e4a70d945c4cc92a9a22a2de9999a2d44cc5792534421ca494326622cbf54c9691e32c5d8a18c924222c306648bb49420c9f98b1b2a78929461916553516a0830c6a19a22566591f06488313e2b4ac84318332c588d90af3457d0cb29c5aa6624a1769795321c2444d8a331622cd794716a50cbf07d1194cc9a9512162c46c85dada5644585a9a251c5289123e4989990b28e464a192f1968985d856a66142578b116a3648fa2e2aa25e658a7a421d452d5f32a28ea6868af657428cad8bbaa642d2507f14721618d4b59424d170b71365a85ba1e1254fd190188cb5a49796d29e664c4995090976454859922daa4849a2e465350b125e8982ec4ca3274c2696b16550c3454d16a29a9a85b88ca7e2845f99616acb846a2e17685a66b793a11e1834ccaf97320c319470a60fe2dc9308b8fe5d85cd676bc4cc5893f5e44cd2f1352ce1fc4d88364c2844188aab65185d95e1462729997e0a749457d2f22e16e344bc8a10fa2bc6da2a27e4d8b509b2b25f890b02a988a91716d4cc859ae16f42c6b89999a2fc4d95f25e4b4a8a262660a50ea5453326a28c8991d25e668d712625c9c8bc9764b5190349821f410b1a53314f4548e8a716222ca10bb1843045d0c12042dcb50478926888992f133544990c14657d09311551c8591313f59c6b82652f284264b108995a3045f8a71621425d96707d24c65c4c91935c5aa66216464a362cab))
(br 140
(br 100
(k 8 28 0x1f4928830ce1743348f19644c5053309d4dc2ec972721c4a884e9123142dc5312216e1244cc812a42a4c115319a2548989b13e21c4893213f2424ea2e2a625e479b611e1065f94a276264549460a3274274a53440d2a08a313224c929331412442a87d1812946691314136c4d52106d94685a361172744bc892664ec548a988214445c9d9221c4a88c1087344a18a315314c26c8b9320a3455952bc0c645c4f89936c2eccd09f2dc485330914ec2dd2f08f286544ca8992bc24c85a261362762ec9d2fc42ca309d344b9)
(br 142
(k 6 18 0x54483304929172822ac514933461829c8a1a5a18c24d83054893286a292d44c3149110b3444dcb99133644fc6c85326e24c24d391b68684354115e61c9e9250ca518a28a29433150f)
(br 154
(k 8 30 0xa31465d8a70519764990f09f4e4c109f1c44847b0932bc13c8b11f60427c9105f89e6885d95a16f2043d0bf1844b8518ab3342fd150559252045c93a14e13e609522161c43096f2722bc9e91512e2a4448609262ecd70c107f13d3048117418c35c9d2364dccb07d0b928c28cd111254c9e86122e1a22bd1311624c24ccb0cd244a50538bb1562fc811224ec338af13a50cc513d1822bea08ab18a1748a9b60ea4f49d8a92722ec99854956174568a522a5b85582ecac92125e4f48792d3045f90218a1762b4269024e44b86122a4f4498ca1764e8628c144c42c5d94a4389991f0ab2fc9c8970bf2ec2a4a514136c4bccb22a3341564098a24469)
(k 9 32 0x2664b45189d2ea4955115e2fc4b93d07f3145d91519514a9784d29245c114850cb13645c578621e42642e4813125d4578bf1764f5810214c14cc22c4e89b1462ac8da161d4308d70c56042e51f0a525c9c93d22a1f45d8bf59442c5290d25a47c9e92f22a4e44b8629161f49291715e624568bf0ea1845d04ccc53044e8cd12e604a49893424e43a93d22a42c5dafa2a26c82de2ac528852645192f12e32d5915e2fcd10c50d14cca90bf04e94e26c6593314a2a4978971461825590f0c54542e8af17eac87524438868a4211f09921d39276274544bb2164dc21cd92b22ba97857a662169285b8a31062b45793345446d3d05914621c2888b15e2dc6587148432cd110b1821266291721a3449e8d9176358629653125d4928ad0e24bc1851526647c3a9211b23449e8af1222ca608ba12f3445c97e0bf1769997315d54c868498c14f446d89085ade928a989e9829089095d1761729e9462a618c6c92525e09e498872e650c4cc5fa3623e24cdb1450b948492a161769e8a992128c364314910aa2a66883e96e2ec908ad455c513d0c14cc6b89709e10c9d9730b92dc0ba9b93b21c594db12616d4cc24d154bc2fc3f91f28c47c9993e2764fd0d0bf50c172a98ac9824545d94321a275216dc28c4ed532ba1fc28d1f2e624c8b9590b914a30451a422a69b890a5ebf902a084c8454812e64e4869450822e44bc9910e1262655313350c264910812fc4ea8208122a2ed4118c2dc5c8bb17e6349c9b21762825c915196334830a1933122a085d1410a647c998793146c89519a85850430972264658cd6244546c8ea06c94a494999492b2a089d0f2454578cb19a25444a4244c69))))
(br 144
(br 100
(k 8 31 0x508a8a664d4750c60fc4695e254528bd0ae2041f49714d10a5d8a094f4dc5043f9360b71f58719529a2e4578a7b0615e4497b0bd4dd6b0a5162284db14146c23c9f08f13e5f8419963166041854f2da5649a97532a4e83e8a218a438a30a8b2a3145b9493121768585ea9e0a6a68a98a350450428d0b0a34d4a6aee26a608a699a226438298c5a669782f499aa65345c8bb30642c4e899a6eaca4a0930fa714a194d29e27c97a825d4898a32723055f05dada5ec23cc521644c23c9f93736c2149f1824d44cc4199646d17025cb12bcaf91521632cd1)
(br 108
(k 8 26 0x1365e89f1725cc3d88f12a2845d85ea6620c4e8c11264cd4f3824b4af93d292544c396b302514bc989182116ac9621761065ea2e112564a893320435c5d87d2941025e8a51762c4ac9460a650cb69512be27c498ac96221c4194e09787f5449b87b182579a224a29c4195130e5e4d38d12be5f84584fa4a1024e91510a13ec886115f53c2c45d0b729422d4d13345c2944e87d22e21c5f8c122a578529a23123829288b15e1f4a48b11824cc4f97a1022e44e98a09316e528b14e54105eab289824d6727a5e4d18a2a860c622d3729a60c8b91321a3451d)
(k 9 28 0x17a538cd28a26cbe8bb18a2168988313a9284babe13a3088f0278bd0b7495412da29c8504297a4d5171251254d48b85197a1847113554426a408a88eace844a92216113494c522e275591252ea214c191717a3353314114647c9994b2a64bca39510c22824991326a5289991f11f28c9e96d2a623c5b89b075314539594e435c14c3149b13e28cbd1172ec6688bab2a685194f29a102929390810d25585b94a2b24288f8ab22c32d0d0ab23a6686593a23c564409722bc0f68989ca9a17a99979113474a98930ea629421172ec4b9790a087510e274d718435c791562544e42e43ca9a6281c5173341e48b14117227c9997e15e5e8a38bd22e22ca11331162fc890d752445c66849916ac84589729c5045389722a5e46b8bb25e0f22ec6ba6a5196203c9625392511611629634a822363889e8ea0ea2f5390bb28451c951411f4224cd08923418aa59722da26e2e4a18b70aa5394124a14e08a5d93e0f429cbd0ca98713e4094f2825189699a2f214c690558a645c8d0cd13e2bc349162da2e53904f15f2ec538b6a725549b87910b28c5151f1f53505c93911220cab2aa50c3e89515e284468a72145ac5587d15e28c9786926e2eca3862a824e48ba3a6082bc518a112a1e49c9622a2478872be1465585891a22c224970af1742accd0498e223c5594a1465385c8bf1461747b0a347c28d0b0a715e504851354542fd1d0890a7474c10bf32cd1)))
(br 134
(k 7 17 0x4294d1620f252d2b25a498a88bb28c4a85d9172c435c6317e2e4d9062932a0828d512944ec5044ca72594a68cd50c264364b119a32c4691720c4742fcb1362294a095218325aac8a522a17e8e87115215951d390b12728b85f96a28e42c2fd2b22e2148e92522a0ea8fa820ba2bd690a19391564948e8a92bd4d0a732cd11390b52c549)
(br 138
(k 8 24 0x5194115a2142b4cd46c3249d0d124427492aa21624c86495206d2c4a0891152264ab1351f422628cbf18a2dd1d09d1411246911a1462a4bd1334cc9d2c4bf13232c8f8591412f44987d1ae3144dcbb14e29217e6889914e4ccc8849a721f4a9226194474ab21e2b8a488da3a508344bc8ad1523154129e1e45388926e2ec559910c91646b87d1424084189b951244a7913302114be9392da2ac2a8cd0d1292b290b14e1a236c6ba2e2343e91e22e1522dd1b14154cd498134a65cbd96d1654dcbe82c55f4e4388c89362822051d11a2f2858a098a14e5d8a4942102689b21924cc5049923a2f4cc9b1352164a48410cb1768b86cafa1b2508208a22c4c895105b9929c8928ca2ad59)
(k 9 26 0x21614e68a362ec8f85044e4a314e8d85f9a2286ac8610e26c8519432f23457314114146c4c92216e4dca18893222343888d8af344650c12864dc9ea8a0c516e2d51b24c1b2a08710bb16a344c107120cb790b1462245053714e47c81068a728984089796e36ca48cb17e2ec264c129a335510bb1ae21c518d10d946c6694919620c5e8af1825086885093e5cc9e8af1414e4978bf1412ec20ca72ac5041f44ca3645c6891f2a26485051f12e2ac4088d08d8fe2eca313b13b47c4694527a265391412745455315126c2a6a08519763346b93342c14f42ca30f2264999732dc1f4bc91f11e53864855a164882f4a3604304325511062748591725e204a688d23a508858a290b14e0fe5188325e47d5123a23e9c88fa826882850b192898be93b3024d44588d322474a0814c4c9174e4c1933099474c114123c9b8649022744894d31452d4b42c9796e4fc969573262eca2a822449c8d298a1412f4388916042dc5c89125e534c8b2e09d2dc2bc9c9322ed330c544c42d1d10609954c9b89d0e23243094d0ac9925089110642d7b1530b942d491a228e4dcb993912e2ecd39450552b21929790b266574a693954c4184ca262268e83a972a89b2928b1))))))
(br 109
(br 136
(k 9 27 0x2ec0ec990b112e1844596e2425f8910b12b49592f0bb25e478668ae11aae87d23211a264c10c124c2649792b2ba1645393a176274c906107121a1164e9622648ca8212a2843e89913a244438a72d45ad25048846883264978950931a43888f0f6638d70a111a5045a9172ec274bf10e126284c908694215c3298d2a235c5f9820d2334878d71222fc648bb0833049f0a11325e82968697e22e29c8f1171c46b89f0aa58827c4ecc194e35c35906286274bf33e19a698870c124c5e88621a52c538b51763245e94609914e1445f93a2ec4f85391a21c23ca317a304588932b51f05f893176434908bd14e19aa88b2a5e12629ca1a7618e8e9250d328c434b147c464ab226176495592fa54c810e915a564d32dc9d8952d61748b85b9624942dc9291733454ca193527653826ab291724a4ac9d96ebe9910b724a4f8d712622e648b38b3aa618cb5893099494ab0912f432458a722fa324bb1170b72920c6569322fc29cab0e22041fd410ad1745e85e9922ec2ec933220832649f09914e2b4358bb4e4604b9a4a63a2a0d306993254cb71ae28c5da2a254324bf0ca2ac3349109d2842864c8e92040e9544bb24c264bd21a4645aac212123c6682c4bb14e2449d29a22c16c9924a19a9a81fcb726a524af88125e174d309d0d349c8f96a4b4162a08bb0d311927d2d24e8684185d94254c4bcd31461a6a59492322456104f9762c4c90a64c87f23e64c4592525e5044689f336244af8b512e2b45d86dd433042ec930c115a898a1b0612d2848988611e1325689312e132284a724213a8a91334c504c931c16a6398d25a4d41f52f2f50b)
(br 116
(k 9 29 0x1412aa3429aa1616e5d84d51f5442953d13d2145054925a2841f49a99209b146284bd12f0fa3151f14a654b099d1924b4b9889204324a093d51c42ca4885a7abe842d3d09347c628ab16e18c89a2e15326a8592d22e47ca70a72169c922b285b8fe59ca19130c69f94d32a27a27a4ac7f1068b93b02e94e2c46a49daca5f824230a7e4ec891172724988d8a0a7e4dc5f89e16b27a5f89ea6e458a58d74bc4f90f16b17e29d1f14317e3149594726e13c4f92f23e5cc638a322624c299768e82844993b2420c44894e524524b10c657c42d4129a43ca884389aabe4ed1f11d2a6172858b111d50c9d8832a224c6122627e484ac989272534a091f26a49c8994b2be5449ea5a07ea78c95e4ae8990a089d8ab122b291725e4849a8a3314474512e61266489f11d28a28a4f8c947c5685f83b94e5284eca0956a8847d411462444f8d71922a4315510e22949916527a4d45288d992514a98b711b4dc8ea168c826a2889a8c226a638449624c85b551234428978c942c3489e90223e8e84ec99232564b093d091475812721672ca4993712d2143523fae655c2751f2762dd1714918f2c4a1939644604265512ca1a48e9395e4264648e213218aa88a91f45f5214545044b4c50922aca88711826249e8bb09942c5396a050a3e2e44dcbb28e1125f82c51f29c2ec632a631d3b11f45c45cd308ba6e30460d2716e8588b9561424ec990994550d)
(br 140
(k 9 28 0x13f2e43f8bb13b2361ac9c979112544a50e22829a85d1515cc4e47513b4749082164ed4126a5c91710e3346289d8c531c2e8428ea47469a3e2161464751f2a22b44493514a2ac0d4752444754910b2425446285dab296851827d351d4594ab2f21561c855aba0ea5051708b5642ad5112d2ca0ea8f8a924e54c25454a7610e42c9f10b57447c85a5e23ec4842c935f4173315175648113528228cbb081494c10685212f29a9510a32164094e165276a08ad0ba4946689511256453a2a156244a09722ac3f87114a4dcc710e156a886b0ea33418a558a51a64b8a30c715623c318710b528c668a50ea1acd713618a548ad0c198a214b71351594bc891512c2538968b293752c8993f0a74ed1701f1562dca98890c644c4193710e544548a094626cc11412a25644493e1432942e450d1f4d46554122e26aa7847cc72c25053f16127ea489faa6296868a093546c52c8f96557c4b823caf94925e5056526a9b8a09374950b26423c3e89a8993149294308f2a42a51f0871ec1f48f94a13525e8f92522a4f89b0899530a22548f88323c548c107d27c18cbb0ea25d0b0c51514948fa3a24242c8fa2e2be21c4f83723a2ec23c4528cc9)
(br 144
(k 9 26 0x18945ca1935256434aa886a82a385391717a4744b54142c22e5e90b4541425ea2e4d4968bf0a2c098923a5e42e93928243cafa7a14e28285a9213e26a13ea09492aa638a09763145f8870d32f45185314e6251f0a985291750423c4da162e6ac89aa5a27c4d45694e22e5097227ac494953c29c8b8c711e4344f94f13a42c4753923e4685383a8afa363345d89728a04922cbd0c65344e8a0a6e9a85eb1e14e8e8b58a74b411f4d44988f21a174be87957c29cbd32a534c48971842fa5394152427c61d5f29e5e43a91f0c6508ab0a5a164f48a8bd23e34c284971732dc4b53745cb111f1ae31434c85a2e50ca38a32a697826cbd2b25444b89f0bd4bc4e88d0a11e4539892fa5e42f5350a1224a4a4a26a454a088d94147c47c42912172a488d3121128e8cd18917a14292976282628fa1261468f8bd1625049789a8ad1360e42297217a9c885942282a48a48bd564116858cd2964e4c18bb27a28c50a3a0c724c4d896a26284b98b745cc10931a4a097d2b22faaa8c4a2a2f4a694712e21c1ba2e2fc4f87d10b30447c89a4a2263d892aa622ab988ba6a0fa42d4311f2e62f44389f28c1268588310b53cb9943141535491131465cc49949474c9)
(k 9 27 0x494315412c21344286912622a5e88aa7623e8693d17621a45cb113b28e5293713910b1762ac629472a228251a4a59426c4f92611d24c8589f0fe1ac3153b1122765d9534344745050d18c4f4ac97a23a153505255244b45e8bca761368b9621765a49c89ca3aa198229650ca995131e51c86892af26988e915147315130a0a724752f0c723e4345c8a71624dc388872f25944946297a4bca10a30992c43e8c527a23a5a92704f22cac95d24421cc522628cc10fe24ab99350ab24cc888ba2a1f44e8b514e1363089912520446c8ea3e24a5645a87d14e264c697913a1848aa9215645cb109f284c08a51225485295128ea68a983b91f18a9a822a9a90643cbd08353c47d5111518c508a989f16231469d1f4eca685fa8e17a2c2204a888fa1626d2511e284a30a4a4a9682649d95327251a5e13949420cbb16247d1d0978a88994e44f94f5049311d44c15624d411825845052509d26c2ac371bd25c89a2e28217618c438bf2f247c239a711227c55a4a594a38c512644c7d04e8bf4544792d18a23a9c8b112e2ec519611423049e94f50cc9)))))
(br 133
(br 100
(br 99
(k 8 30 0x18123e55c9a92d2ca2424d9152be24a4f89d27618c52a6a27c9f93d2be4b4a58cd17d224ab9152765ecb297213e4fc8fa3a5e425e5ca9214a4eca48a15644955d07d50c25499093344524505212ec2f407d431262dc689251c62180fa662825953715f12138c2ec631261764a8530534cc185651535ec2e8c112518235a320a14846887712a4bc18c5f1265e4ab09f1562f29f9550bb23c4b4a10ab3044b86b17a8984d8508cd2642654111e2ec4a82d9a24cc133594a12ad11)
(br 91
(k 8 22 0x749564989f8d617cc3849a5e26608d4f0ab56c22a4c9461721f42d93e156c183588f2a64fc4cc9f0be2ac3da9618229654c4f9173262ac9314646c8e84fa4a49c119af13f61c9b93613f52c51a860b61462f8498d61fc4a89b11e4b8978b92f24dc1b84c8fe53d7b1264d8b62f82d89e0bc3f8a911723c3b89f03e22e4ec4c92e10c51851a6e0fe2f4d3a4a22e18426cbd0fe12c5d05f05b4fc2a49f04f5bc3f89d96f25c23c3f8c227e9b8d625e5944b8f608f504908a1095444519560ab53c3584c92e4f4238aea2e4dd7b38c25e23c772a625e4b83faf650c238979564ec2663b8c79372b24f4b295d2a249c8c9112762797b11e1765594353c53)
(k 9 30 0x770951c60b69795615238c8a86724a1155d07e0fa1a941089174898418689c619aae88e0ee51850af20ee284a092d1464c89087f3a4589562346093e2a644d1704693e358318c20be38c5304c86322e4742789f23e4b9260e3042891494529462543e851a221225646286127a5043f92510aae8549260fc6251305d264454b109145c28cc11133a42042e4a322e3452113d25e3a4908a9aca2c428d1125cab23c11323c1dc608852a645c5e8a111251cb29c64b40984323a0fa2243f93e11117a7186325a1b87193255823d1357c19c5308f4dc24e3f90624c9b05c8bd27c47a8612f44c45455cab27649c4d92e344418270b94fc1568984b45c20c6316727ea18242239152fa49c45d132224755f0ee60c45c5b1434ec928bd1130461f4ab07d25c1f49b27c25c4952f2ae5741d24785349ca3874a6a1463d86308f50c25d191214756f0772269b9761761a21a43f1821dc469551251324782ec9522e5a49e9552824d49692f0821dc928cd5746c820c8f0c613e5d8d92761fc5e90215d22e27c8f25e44ca58772a6156408b92a21e42788b8811fc45d951322f43a93b24c23c231471672ac6c89b1d24e8c1a362264b42191b1b29b9430d6097aba5592132a3648d95333e1ac2789b14d33)))
(br 88
(k 9 24 0x2ec5b95513a29c4093715633427d3518a4bc5052d1a21372dc27cab0ab1fc538749421022acd10a49a25052d09f19a49cb789718229ce347422e5c8e923c1b29384f9c653c344ab286089474c59434b44e92f11e2e47495526e4cd510a4a3a4cc9a84d11e4bc9693f4f45e4365270be4cca795513b504ac86ca2e2b25386c9a21512b26c91e29225c538b746c8a86894117296a1a0e34346293f22e2e4458971ae34c9e9690e34d4478a747c2a68e8ab22e4bca78992d222c4f93322628c538e31a61ae5c97a1562821726884fa5a5d8e318a3044589699a1161a4524a11fc28421d2d28c284a493f1462341f9a6292504970a10ba4d4a787f12e1725249329c1844d88d06b2aa50c5084525ca485326622c2ec9f1461465397a1ae126a088732638ca18cd18223c344bb1461a24483c8a613e458a747c45c668bb18250c518970a65e4284a726622cb70b92a6a6a2e554bc8712f656452d9d1a228c5ec8721a1764f83f8c48c26b85b941474344530bd8c2674bd2ea12a34c6b8bd4cc57cc109722cd948414f49c8e9351a255cb4869a7e51ca191354c999552965241365b93a12e5d86b8871822f43289b13222c518a71a62d483141159264184bb16a34c608951a229c2648f2ac35d2d0990d32dc6b8d909f2d4304670d76043347f0b75bc52c5591e18434d1f1a21b25d89392e868a78a725a25a47855a5e5bc29c9712f47c5b8d338d11)
(br 94
(k 9 32 0x47443aaa519572364ccaf8a529626c8e93f23e1724f8a29762c246c5c88b15a27d2d5044745b98213e4bcd73642b53d191182204d4830a5a594aa94d0aa5145293d174525350c11e4388892262842daa49272c2284c792d2aa5344d4a086118a57c8a9612aa535950896f429a348ad604a28a503c96e2841f4a50a114a3882783d92e4085290a22a25cad0ad13ea4813c8124c524ab11f29c1e42108112525c4482107b29c4299509750455ad224a1025389f28c29629caf89e2249f84593e6849b11f0a3524205350e4b90811273049f8a32865051d0691440d45689683fa6a5a49798f304a491f07953445c6129e2fa928a4a82455890a096e14c4196d2be5546b9331764b4a485ca9a25e56869a364fc29ec88892d661ca592d26657c13c43a7e1ac9b0b947c304e30a7a4a34c9695f176518a093f4740e4718a322e4ccb088b10e4745d93e6ca420b91a6a089323a4d4528b515631c509221552c22b4a491526e1468d851a5a1e420c6b8971121c43288134cd914e31c9a9131422e49914d027d151a69788a9463149993f23e1b28d893172295411121e48993d15629c9a8a0a3a5489f8908c093f5044f8b52aa574b722e22e14c7f09346c318c19062428984fa764bc999270a714f28a3e8a7a7e49c8995d2662d4bb02dd8150c8d845a3a45c898b52ba55c5593b24e4bc999ae28250d37049a428f88e9330909aea0a9274829697a9e1744187912234c508a709796e1fc698a738c34c13c9726652c53aa629ea48ab1272a629cd09d20a53653f14b47c2ad69286624249270ae5247d15a24c4d8a100b2dc5398b32654caf85b1ae2ec4b913266194608e91164f8b514931d11)
(br 143
(k 0 0 0x0)
(br 91
(br 136
(k 8 24 0x19aa98c71a716c5654d1333344e95b52c31d931161ec4bc299d214b14c1f0b521c5d84a8871333a4c987b0978a63b8218fe56c4588f2ac132c38e950c52c558870f62845a9553022ed83099182518a78c725c3044fc9794f52cb78a59461c4a68772c22945689d3641d42ecab30e6b82ed330d61ec4581f35e61c61d531260fa5184614b29e608ab0c2294e307929a31e9395b25a21c0d6a584cb162ac4396530256c49866a5a9f8a6a4216a5351d16f49456c35a6a2664fc8c91d24a4848689725a28c459b21655bcbb97f2b6544aa8a310e3648a9211fc4cc96a8e27ebd84b45dc14d33296ca97b23c5583c98e38d2f1330fa0fa868a72aa4644352513f604668748a12b44bd7b17cd3)
(k 9 33 0x12d28c474a713623c16c9514b29e27c3352d11664cc1896a86232718a308f2ac4b52f236554938998e32aa1fc4791d4949912f1594b5370c10c1474c08d223a1a44712f25c26a4bc9327a60c9b849941564ca8408954ecc10816044d4b513a1264b86105b1045688514b4751919a097a3221d411a56504093a1843884119a4749f9a61a65282645182794a51452c790c11463a851aa212e5bd8f0b0a9e5acc797f24a4fc9688f13e31c6b951282c08518822a2668a08d28c972276468a984c8955946b8bb06b31c3ca2a53450869d332fe2ecca95527a60c4394727e5349d84cc9314c4f8a0a3a5442a29aa2a07f4753709ea324ed2f069942c089fa861264eca3117294939d223a14e334518c515a34c4392f142142a6851061464478a54b44b94f08714228ca787f2ac34ce911a9082044954123649c4689fa1a5348a8a123a5649b8974eca9038d25276ac97d17d1026992d23645423866c45c974840f9c723650c998409a610e8a8908d61a62a890ab21329684109f28c23c4714552c24262b0225e24ca193325a5649f91b4ec28cb950425e45d592a269c9697b27e9b82354d2d2674c793b26e564e902331e1d46b8772862ec969591365284caca1252364dc2e515116654ae93f15d27e978b7a8aa081eca54cc3a4a798114b5143895b242282718528ea304ca98924a8b8aea5a8c853492ab2484969191463050d1212b2132184428a51525e45a95117649d3f13f464b383fa8627c49827ce34b41fd2511b28c21d3b474d9))
(k 9 29 0x2d82c84387f13e4489515a2e44c8a70991f4d118a35c478268770993350d05d90e174688a332663c4596f24e334569810fe25c4a89d484102a090a18e484a105c8c7484a513308f50462861122274568b51725944a89914a3482245d2a43449a88512a2848e8c70952646b8cd0d22a462959454146a0915122146538c721a35c3b89a96a314811126854b1352e4344610821a2184a512e18244c8512d15902f295131594ec8a8d118d5045193218228d2112a0c12646289693b4d4b795f3125f44d49f0fe668334991a410e27c811ae2364f48f0991461044a8911a6344668b917c3f95209917460a9209f3045a8691322146286112e0c2548a52de1fd1d464126434d110a4bc9d8a118e4549091a14a1723452d27a35cbc93b2920d28e965121434474b510d2a54d0c1113060a66498b955cc08a08c14ec4289d933122304690c11328688d14253430453a3a0832264fd191462828e8aba2a544509761722eca5060a821829a93f4bc5352111d524464b53a41d4718a70b61b43388b13a18c4d88d07e17c4287f2d2564748691ae29213e23c51a321fc2e88d2c2434508669ae1ae29c4787f04610c518932822d4e90d718cbb09325c23c4585f13a4543e9272d25644288d0fe2844b9a613e2546885911e24c8687d14635c9905395a35c7196121a5a4ac94913e4889f8a10c214c458a724a0c4bd8b50ba434af844c9f254a49212824d49d8299130a135c9da5e6384089b0cd4344c8692ce18c2666691327c524538fa0be5184fa5e14e38c3493313224c3f8bb23c594c730511))))))
(br 136
(br 100
(br 113
(k 8 24 0x6384854f07909d93e2f47d15323c02d2f12f47430a961fcb709725e4384f85096e5184f94a0c25889a9a217a21c8314b2a651c9787730e16e0f9330fe2c4c109f23e4bca38bd1ec2424ba2e28e47ca195d2ae4b49c9270974ec999130fe23cc392f2ec2844849aa424cca1899296a78c68994bc1f48f1776546047923a5b84d99a24432c9790e0cb2dc7b09725e5281f4d4aca53cc099519a2449d8a52744bc2ed4f196304488be2868f8978ba2d85b88b8fe25eb297b09553c4b8a7af20ee1f86310626c2645e42b8a10be59c1f467146ae82506a0fc9f16d22e624a094f10e2c44652f07e25c25d1314647847866aba5cccf91d16214c3d83b0aa344418670ee11e0fe9790e25c1f93b13b5ed272ac4950f)
(k 9 27 0x4bc4e51712e18c438b118243cb995f031a2a5ec365612e650c5ecb132a604218bb2dc3645d89927c3645889f32a2ec5297e22e5445d9252668982fcaf1425cc8985b92e1622dd5f143174a78a50bb45c01625c9396e2fc3b96b2321fcaf9131764d85b92643d6f16f20c5183a4a18691a22a25088f1171ac6c8850fa125365190d928e4d89a89b65419695935604af08d1624644d94a49c54c0ec5b10e5cc3e8d92ba49c6695f12e2947f060d335944c93b14245d336752b25e4648b9552424d49284faa643c9d8971f4504b1034aca188255bd26a4bca18cd1622a68a90f53c23c595271424ecc08861154945947d5ec3646a53332c5196e10e276318689261428b95705b05b44d3f09f49407d1514622a4184a92f13e32c16d732de9997608aaf6595532861192dc9b2d632c898bb106106688af9352ca44c245255841d49da665f93a04f94707644c219730f614c1f93a1749c8b115d20c2146689f23c20c554cc5182bc9395d10eb29132762764cd392f653c928a307d3444849705312a5b84985f1065085747d27c5745089728e2c5170b71462548f2ec1d227d5d0be25c2554754c17618d2712617e2dc2ca66266748af93945c49c4e9a21069aa2a0af1622942e87517e1f46307d2545e8c113e2649b2ac21c0292bc8f24c3d94347c13e4e8999761d45e4a9a722845584e93623247da114f23e4bd270611562e97b13f0ab4bcb5aca08327d5f09f50c2ac4d96e126484bd89f29e1744ccbb117254286579a21265589989a92650c5d9493a44cccd0bd15613a67c3b2643443097e1224cd250bf2fa1d25588bade62ca98535cd1506b44cc7))
(br 94
(k 9 28 0x9f0c216a454928712da1b24894d1822841027492122a588358f224a474a70814d5533421625d955048428c4da4a22c8b8b514a14a9f8ae94e2b6969b224a3c829cb722e4bc3f8ab4cc8e86c9224089f142685611152fa2bc4593311a27c4986505229c1e4a1082294489b51626845d8ea0a1564244790c26383887947c45447ca089f0ea304c725e1d258a921623646b83b0e215c329432aa47c194c14e42949787d09b45463849a1e32c32ca711a2bc2848ab4222a8f89f1624c84f8d30ad2bc3f88111f1d45384d92f13e50853a4e2ce4e4b70b150c21c50949244124ab0fa10e27c4988d24e10a28c4bcd3264564af23e2b2ca88104dad68e851b02142878939226244ec43a921a64188b9568a821c9915e20c9d8bb15624e488a726a24e6083a96e50c5924256c9f322184ae88517628c4596f0fe1ec26c8705d34c9386994109f4cd3907d2aa574928b20af52c3f8a5ad6bd8a989f5cc1765b45b13ea784fa3e25e8785b85ba9627c2c94e11a0fa6997b45c1c4699066c9c61b22bc5d9432d224c5b85b8620ba5389787922e5343645114e484998651621fc9f12713e4183a8b732c264a10af28229d490912f6174969130f25545915613213227d2f15e20c878ab0d922d5916a3a58d)
(br 88
(k 9 26 0x5f91e0b75944885d50489887106308c112f2dc958651024d4a491d0b734ca6ade5a8998b551c25e4cc3d91e34c9909d22c18231a9e29c9d89f01b25793a11e5f8bb29e9794d2761764f93914e6885d96f1a617e0c62644f91e57c4093b2ce97ad612f2da5acad9730ba53d1516d5349088b27230457c4197629c6b8609364d5170142348712dc4193a43c518af0ca4ec2e94f27226c4f8a70793045d8d724c4bca0965187544328a08d1454504a193e28c4bd130bd96e6992b0d311e49895a8e19d45423d5545c9d8698a896e35d4d05b9a630427cbf14e35d330ad1a60871a4bf4d48e88e94122a10e2d46ba6a29e99890a2e57c35c364b75342fd512055309914d4cc2e835242274409390632ec2fc950da1064f81eccd45c1023087f59c458a70cd0cd23c5388715e2745188b25a508508a734c21c3f88311635ce916a1762b69392d0554cc21cd328e2349a9a22f260956050533286a584c8ea5b8710b70bf50d5f0634ac2dc264cd28c2fc7b0c120c20c9329a17e6885dc832ec2ec14d3b14624ca392e18329a5b9a608b27c22cb70a69b2a9845aa217ea48a9b061533446107929d2102911d242a38691023a4ab0bf17627c69a3e0d352c1a6a58bb18228ea097316e2ac96a72176aa86991f3a434d590d32751743411a4d44d9821325b9550e22842ac3097650c53c970c147c3c8308993645185b845956538a091734c51c97a1e26a29c9f0a195e25c25cad27620c4a9171762ac2349791e27206a9a94e1564bd27344e3)
(br 108
(k 9 26 0x77294658750cb07d294b522a28c4b85197e14a3f84c90a29a4684c8298a08bf1f43107d21c34c9992506c3bade28c218791166a4b51252eec085f85fa5eaf8bda422428b83e8852f63a449c428792b57d1af4ec2ca4649d933544a0925242235611650d35ed59039082a689f29e27e12f504909a649c34d2b27607a6a53332c2c224e484998fa242539a65293a24a5442c96523a464c115f2ec2b44c8a71162344e8b50b52664641336558b5045852f1196fc4bd2512f6bc90890af618b4cc771594b421c998774e4458a993950cd302db162e64398214a565a50c1aa622c5a98113a2184e8990fa53c9c88d34e24c21cc114c2de49a2e2ec8f2fa594a7b526541a55525a4e44588529a1c40fa5f9820852fc550c117e22d1d0c12341f4e904ccc111e50d4b26417ea588ea7225a9d8aaa9e5186089d16ad28968991e416a5452b0af4e4458a7153574a79256041a6a687508b57d210d314e32c9f91d2724b559176868c190d2bc52d670f26997b28625ea9849a9a15e9d9170af11ecd88b88f276c389d91717c11e6989e29cb989b07927c52d4f092a9645c9092e13934c8e9952e6534a79270d3484528fe22e4cca688f21415ea583593229c3f91730e5ccc103b8fa304979462e625c9d9432ece3)
(k 9 31 0x6b4cc8e88b9c62662bc3189332c38c851471fc5a87192e1c625c6397621c38c4994e09732d5f21e1274ccab28612151c9692724a2d4978a69210a552c4e52f14e2b28b8ab4cc38d1d13924a4cc979830696a48e8ab32a8a9a62724547194607f10c5bc879430464ac4384f10f1fc43c9f8a632c4b88515e4bc6b169196998530da668af12e0a73021f56512e554928f213a4392f30a474bd8478659331594bca98a8aca2049d08d2b48e8479428a8454cb19427497b2222a9c9a611e29c9b1160ae99a25c8f10226c14c9d23a12e2747d29a434274411425582c8aaa2a6384bcb3a9625e47aca2665797b15d4e49a92515a0ec538998fe69843ae610e4bc47a2e15e9d94f13e26c4749298e05331c9503c89f1ac3191725c559c610a25c8a86529e2ac868571024e4c289b09e0f225c9d95f25a2aca118e29cc091d12a498508669190a74ad653224ec9c92d0ca2aca789514a26c4f90d28c5a93222a15643c8e926604b090d14a1e45a8cd2326b84085e463a96544208a5aa69991d0931fc9788b10e28c484429432a221c2642541a4992aa5788109a29e4da962668b8a594e29e5182da3a3363f84a88f0fe4757338c2844d88113e21c499392e623cbb0328fa2725183ea4a23c4d8b511623a5383aa66264ab10d1564ac254428a352c3199a1562ec328c711eaf8b2a1e6084090d2fc1845a8a727e49c4b90f29654c3288d1a623c4e95118e15d296b283496a25e2790d0fa0f2a39a53262b26686384c8612744d8b52e6bb863a76296a789094d0f29381e92719a19a3f94f2762bc5b1ae0932ac9d8a118e5d83687b16a1f41ec7f29e24c5d94e9985049092b25e1fc4b88f2aa4e93b13e28c458b50a221ca88792fc15a275172f653c2989a93224e3e8791ae0fa5d84e87d27c45d8123a11e29e4e8b4a664b48b99a1422644794e133274bf4540d616a1ac4393a698a897e22c6b8a3294e9)))))
(br 139
(br 100
(br 140
(k 7 24 0x9f9262bc8994b25e1c48e865902302ab93b4f45052513d5643149118218a485610c50b7364318fa13f24c5d8835745646c8ad98a96822493264365391350e9504908a0a7a4ec978ae8c527a4dccc8694b4314cb09f25a20cd94cc27c304c719621d1f12125a24450448a7e1b2b98a998e25e25ab399d4ec1564f94108331c4baae0692ae244c532c8f9c62ea6249c98d33a59c4b52523a47cd1)
(k 9 25 0x173474e325e4dc494632be555392b6272141474e32b6ac91f1065ac2bc9b9d24ac302a09391d24dc20cab18ea582c53913a5ac9594b4d438c4e5535744f424d390932ac748af9068d88f8e30891629c9a21b2314364e327a3444953923e9693315f027cb76245089792b57cb69262824184bc9325a558bb1962824887492d24a4dc658a95cc2a6389c60e257c32da91523146115f34432c3099d1a29a8564e91425b468a66282284d917318a38c6ad970a15ec28899092ab233ac091d11438ca99732be554928e211ec48979551566246112b5b46853317570461442a82152688b68d14d45048d4e51509b85595e9c95511e27c234d11254b4af84fa962564b8c72b63a499a262660af16e1a5731624989b02d89d10a9997b136c78b989ca2ac0899a5a17454c6313344c6084e93316e9e81ac4991e204d90af0972351f0ab18e53ca085d1121dcbd8830c62f4b68a093619a9684ba6a47ce307f26647c978432be2bc06d131265d8498349c644c2b91b32c3064d94704f38c364b71552745b53323e1416ac928593140b25b8c11129a826d7715357c9f0bb15e3649c93335647c528cd142468fa15f2ec248ab172174588d913d2bc1fd7b0c71543a53309b38c2825798a17631457996056d7b2bc558e31964d87f1b23182bccb12e2ad350408d958413c13c8d0ea27412835a2a5088e87211a9281f972352a081fa7a14f38dab0e311a174411413122c8a7849a2a748b9a665b8494750a13649a8b1304450b708357c29e5b96118e2ac534bb25a2c28e92611a4482f5531764d8418ab176bd84d8b710c106318921062e84d91b0972dccb0c19768983a56d1969982c5133140c65d8cb13726c23d872da16e4e8831262e421cb10852ac53cc492e1676254138c24d3518457c57c899332ec2bd3534521))
(br 104
(k 0 0 0x0)
(br 91
(br 113
(k 8 26 0x272ac92d3064f43d88d2820c54dd212ce1726985c8c1242979151152a4184548d6242aa81a49e89c9a62b26291513a9088e93b2b6978699721a6a78ac91a23a4c8a51525084c8a9142478608611764ec4c8a911e2e4b113e162284971594352f4bd392822728c8bfab62a6bd91b0d34cca388aa7663ccf85ec7f2a626e23947266b78c3a5a232b9810a9c899474b99af25e5848c94107f31496a7e16b4dc4dd3f0fc5045291e2322f8658d32f6a7847835932928484d32c44f85888d26e47427d7b2ba23c8c85f25c2c50d3642145953928251c4653d0994ccc0860a5a4944b91527617c4a8a9172434ab)
(k 9 29 0x508c11724b44d4991591b25e8ac96211c9b89aaca33430455a76132a289ca1a0cb4649d92d22a2c44644d2aaa086b8998999ae5295525a2bcac8bb22a1d2638a121a1b24c93519a13660860a3a03f3649d8a998257c5092d26a6448e96232c63052ce92824fc9ca3a65c4786cb0646c2bc638ab4b43889d29a296b9862961176604a0a1a2c29a83648112f2ac4a84090d2ba748c711e608cb8e94cc1e49a972ada5eaf96129e4b4aa93d28a624348508e91f44289515a1b2608a093a05f204a70d91425d8748a145417a4757308e275971bd302565830bb17a505330749029a89a8bd1425ca420f210a0fa4c982634084b512a1c4308ad0e92744d53d0c51ae348a70f627c274a909698a5cd1d13327a65862972095304bb054d1d14e409212c2434478ad1726ca3205cb02625211974cc4346cab23a49d8a5a5622ab28a5a3a1729a82f8473042e423945326968af8972ec8d96249860a4a1550d615e9992d27a0ed2103fa2a504e91960813a56512116246824c3593f14a22d212f44f54513d14e13c4b8851964d4a691b28a4b4a593f25e1d4498bd19a2d41169b9625051d08e942634aa87513a2c4a69453225049f93217a2e5250b12a414a74a1a14a266b299b31254cb59c71966acce99531e49459d2f2724b4a294f242172c091d4644acb29911d221cc194727a26e1fca2991204ae89b91d45426e5895f10a8d8b79153065744387b27e4f45f1155046448aace13d4fc579672ba4e452a32282b089c8e953c4653313909e9428ea5e23a43445a5a1ae4343c8a723a18450a4a11560452d472e65ac51d590a14cd21364d3))
(k 8 23 0x54c9b86ca3610e3045889b1a629ce309331c1c6b39561a61b29291526a2c4810bd9824d52d08a8934e44089b1c65c86c9670d6554628b9102898294d326a2c45c91f22a48834cd718e50855855a2631c3b8a114e35c9f8c190627c6c821a3e74858959102654a089125e998589ae2bcc1af625c5284494e5cc20d1f08b0c21fc4289724c24c790e30e347cac8852e426a7189323e494aa9612b2a38b088fa7a1366b89e9624e4ac95557c27a459d21c629cafaa617229cc98e326e1a4528810f231c609591673a442a661623a48d0af9621629aa2a0e212e589151c64bc8f9332840d6468471ae29cd90af14e26640853a3a5642acb10b935c3c8a10e23645d8e31966282e4931c63641fc7b11614d25d1f0712241ec4392d31e52c9993612ea78490ad1122945d09b167194af01fc7b0f25c8690ae1aca785d3126384b9961420fe2bc4696238cab34d21))))
(br 94
(k 9 27 0x3a4908ab03caca5a4b70e94ec658a484094313e31c304832267484586996e24c4f8b11969085f88314e34c5d9151c6558879372864fc5f8718d91525b874a8e1269d82c4e95246b845a3e298938b49d24c824ce91c45241fc4f8ab3a46291523e5a45489091650ad61944f8850a6909650e91490d66c98210aca8508b224234853b021825487116b26438c4706232c450c50931564ec5b9810e927c52c8faea32ca707193b14a2dd6b214364a90e91c44c8fa244364c904597e1765b84f2922bc29ce30a72a49d8a38e327c8a8c958422414e748449653648b04590e1ac7f09e1029f84088e47c488239621b24c8a49923093904387d1a12dc9e9821ec558610d959cc48a123e6d4628718a118aac86cad624451c9bb022052513d0a396213e609b22445096a1c616a588930b2264308c699234e9e838c7f32c5f84e4719920e31fccb18e644c51ae18e5151f0c913227c3e9613222ed1505a8870bf4e45909f96ec882913e28ea485ba6e6c89c869ca313f4e4c506208a6c9490af27613c9314547c4f86293274a821d2644718718e93643287496268c559392424952f)
(k 8 26 0x32c24c294b39c63e89faf256424d3d22a2c4184c509f20c1f4e907d50c4ed1f1461c62242dc7f1b21365187192e2a42965b9961d28d8318cb071aca4991310628c4489f21c5445ba5e29438cc123e4c85b91b1565f8a1832c6c90238c3d93b2648f8b10932ec9785d97e2f6558438ab46c530c51464bc898bb07d24caf04c8b725a55c8d94b0f225426b02584d086b1124849f8a51824bc9e8bf1761c68f98e0a12142847d2a217e2a26c93b314a48891412bc2ad1319627c2269c9270c64ec9b97631c1fc5581f93e26a9794921e718558e320c38d1f4942eca312611cb787f2b2524a089724251d611270fe559370c72844889903e956548a50a91765784f8a10d65888a89317e15657aa60a3204cb0cb46c1f44649f28613e5885592e1641f8c721e718a392f18e32cb789915e2fcaf89347cd1)))))))
(br 115
(br 136
(br 107
(k 7 33 0x1572ac8592b4ac348a532a62cb69410e21948b91913e2444c8792ae1fcbb9532c69984f18216c19a0fa9c8899324742d94f2ac609631765785bd331b64ac919430ca1c4609812da244898791321fca98ae1462ec8b0998992ac8105191e6c836cab4fc25a4e4294932eca98a39462449f8cb43453c8e886a5632c4791325c10b5f43098127e25c8e9564ac6da2a08f36d0f)
(br 102
(k 9 31 0xcf0a31fc979430ae29c5f91710e176ab94b1b61769f8519362bc14d2ecc929e4bc4f8db22e10c388812962642eca31960fe628ad08d2bc264b11a2be86d89944c4cc8a8d12a22c42bd572b2226658a71b6266858998af4fc0d2608a79352848e8db2325d85647f1768b9674cca791511351c538bf25e604a58b7136474ac8898fa1368593f10e32c6dade1761328a88c89f0fa33c2f86795e4ac464bf1512849f84b1760ba2ec5190b564164a709932c28d4f11326a1768c8b709f42c534cc1ad1d62c304254af1364645888713a1844c8431132f21dc4094731646492823242604ac91527e4746d8bb14e3f98a5585585895e2dc538cf19642c518db17647cb191615e26c4f8b717e57c678a328e564b18464af2a233c4395d0db58cbb9472b22756f0ab4bca4899a8629c8f91523c2b25f4284bb286324c489b2564e8db139146458929029189593f2160fa908d124a22c6585314644c4bcab25c2de51847c9d36d0f1472ca494c59772a2564b69632ba20436d1512343c8f8ab96328e4ad0b13523e494a58af2c69f85590b4cd5312b13e0a10f62266095614c478ad2bc4cd1508ba26b996327e2dc539430ab42c4cc5589b10e2c49291922e3244e976266485230430bf44c91996092a465d9432a623c8989e15e2646592b2b25248c9232164585d9b6132454588a125e474459211a253432ca1a7256458ca726a5242acbb0a148c6d8615592429283b88115621c9789f15ea789c88a9b64785094311e1ac8999251a6e0a74b44795924a2143f89d29247ca88c5102294458525252c42eccf08324442cd127232c28c9922e0b12ed3f0a32ac45c6d8aca164b8918a32bd0d)
(k 9 31 0x10d32c8589a84288e8c925a4644c8910fe42d0d48c5053914b2ac58ccb1622964791f28c22d2b2ba0c51b28e92e274a993304e8ab242a58859b2156588518cb05aa72314609562723481ec4f8fa5f85f87b23c5745f122137244610c107f33c85033c7d28c430bf12d4dc2fca51922d8558cb5f428c4f4cc21c5f89313a1e48c8991b213c4887f14a156478cb22c24c304ad9470d623c8b13328c4e8b50f20fe4c95115a216588464ab2442aca51b2325570b114624a6793617e4e49595d1061ac4897b30658cad89b28e42d5306486293a2d4608d10a62fc2ce1ac8f16a3645f8950c64dade27c29626d7b22e4d5370c118a4288b89d33c2664ea562562ca9c95b28ea9854c6120c18a478bf22c4cc2d48e96d11626c5f860a2e1823e8a54e44948524c8b86324a174518bf19e20c478a512a2743e8b22721582c83b1844d4910b134433c990b78c118a9988b2a68c8484cf624ab14b09311a4dc8c88b23c4f2bc2169a92e8982dc26e519964ad1d2c623c4e9532668a8628ab10e2164b94f15e60c9b84ba86274a99334fc2bd0f0a1159116504364bf26a28c9792b16f0ea538a096a286348a1a72246438a0902136a88a1a5a45429cc11412bc10e959564951d1252c448462a6626629c9d2ec27e4b8a714632448d0b1214348a89916223c4e95323e43cdb)))
(br 140
(br 100
(k 8 22 0x10b176314448a711b09d2fc4c8a72942ec690b91442e4610992044bc9192605a2165c92202953b504bb1f446c9b14114629cd09390bb21e4e44ba9e26c8a8a936c5d44c99d24a27a9c85c922276a98970fe43c65aa226e1769d9231231b236d410a33444b90f47442c8f13314e48c4d83b2ea54cac90d11e578214db10b2665d97d21a1b69c85d10e2729198919646d2111d3044cc928455591724952108217236c9112119e97848a2e1b69d88f12148c24a909394d428d1b0e204911e8d9232920b4ba95129e5b4ac85d9b66085c925474cd083050cd128cbf15b146578344af1ac1accb13331424aa393612d2bc7d09f09f24cb904d91e8b84f8cb25c3050b09f36d13)
(br 142
(k 8 22 0x2c62ae4dca31451ae26c66889182a284da7224c5155110b644b91431a44a90d0a3139364a5091a724bc5197b14e434969521825649b97a28a658388a9604bb0c118a2fd130a0a8a494b497b1024b4a889c94e26ec088912225cdb029513106ab97b07e28c678bf25e32c968db2ac4e45bd0b246514d10c128248c5e93d0ba2944c8898ca176678678995445390d2bc28a5d85c9b654422e4098210b2ec5b94e4941065d8bd12219c5f87f56c2165c9361764ed0d13227a216418bb32c58d371a2126558af4fc1323054515e28c928b911336d0f)
(br 94
(k 8 21 0x8baae92a1e4fc26e89a3654d812664e45d9b115e1333652114711b42c878af1764cc659ae1025144cd212262bd2309108998a5cab21469789189125a4549c9520833642945b89f1392a433d2307d1165d84ca7e4bcd726e0c536cb908332c5153314656457a8218146c5c8bf22e29c6b8a49962822448b08b21e27c53891172a28a28a721e6d8af1452369ba7627242c628539522944b8cb22a22448a6a1063144851312218c245331762bc519560ab08f2bc9e9392928a8b72862266c94123e10b36cd70d732c25c5594f2ec2bc48aca10b35c5b89f156244aca8a29cc1)
(br 154
(k 9 29 0x29c871f43083e93e1769d8a78d713344c3584b9462dc27cbf23e0c11f46ba2a14653889a461ae678246654c122e57c8d8bf0a335c684aca765c89fa6e24221cbc8615145b84911610e27c459525d8549964085b8cb17628c2ed212742041d4b90ba32c549a20bb13d2ecb924c4b8b70b920c2dc8b196a090f10b344484499571a20e2a290f5b42463eab22725d53303e9725185fa761a236c5195929e4ecc488b21eb292d0f204d2a4308a71762e4344712043442e98927236c6b8bb6742e45f91b44ca502ecb92364ec810e244c9c9791161165485528a13424c6112e2266884393a1022e9152b42041f45389da3655c8789da6632c4589988a8fa6b853a2e0726d8a90b3972454629561372045d3043082e48105d35d8106d2b42b45113a172529121822e42ac5c9262dc684a31a122622d230b9504ac85d15a2465495e18a2365f85597225c878a70c11729d88b14a15a15a528c114e6585291b5042fc628859724545589d35c25a899151525785c9b6488b681843a9a22ac4f4c10894548b91362447d450524c12e5a11524dc5d55919e6685f9592be14a4e85295614a6d93b0b925c8786b91622e658ac8d7224205130a92bc32c9122a1164cc878b70f24e44e88915e244c512133469)
(k 9 30 0xcd2ac19a5594a12c91a6658c0469995b32c3a9891ae276294294658c14cc32d7d09b29c305150fa156c099e53c8f9492ba274478ad2262fc294cb1332ac5499522a688b18c124ac482949948c32c750d14e4a313f14a6d88b9760852e5210ac94a458529211a444c6588b14e35c5b86313624cb18db14650c5d9210ea47c97029cb9204cf96327224c388d946c0932eca19390bb4846297525e2162fc5d9560945b841165132484a188531a4f4b794f36c4ec4c9465c88b19e32c2e89189197632c28cb70bb2a44f86b19e0a32c6298fe0972ac658b7176494c48c226c42c24cbb2b41b65da2e1822ba8d91610e4e828c679650628d89312e27c8588d8ba6c8ae93927651449824cc54fcb19672461461463fa6633c36d2f264d70a28314814cc5b897133242858628d21029f85d93f36c4e972454678cb1161755905d8db2a42a4ab1161066589711b28c569511234e435c5fa7e27aa785589924c90848c4198926e434bb27221c204a313347c35d210931468d89b08f92645cdb1454fc1ae9096533e55c9b93b27e274998a342c1849710b1b64c9720e21f44787f0232fcc49211062b4cf13d27246c9d821cbb15a4cc5b93d59c4a92f0b72665188d99e6c855922528518518b94ec2954512e22c8a9a2a0846ccb0cb14a36d5943c4cc5b88a93b13a45c454cf2864dc668bf21e2e4538c5242ac9411161a44d93f21a2ecaf)))))
(br 144
(br 142
(k 9 27 0x29ca194e0e44093505294e4488529a2d4a12a21942d43045344da7e22c96a36858a6a1a0ab29d59044d6b286608d725e27c5f9591e41c45599e1422ec5792353c304b48c99562bd170ab0b250d41044cab2848b9410ca434a389e9021c5450cf14759cb494d2c62fcd083b2da2ac5786521a505390bb2b229e6785d89b2d4b59412269b83c90b36a33ca89632da6443886512f22424d1b26e2829c860a7a5e4285430af48c8698a11742c5392b2c636c3290f15e44d1507d16e29c2145da2e1026084b99a0614f48721e28c898af1414342ed4f22a544c908596a2fc608b710b32c294a712e1962b28591315e6682accb21c051b124495625cbc8a145444d4534407d10e4089b0a624c4184d8ca45cbb0bb16a868bf09ba4651851a2617a5389592322628cd70858a790d2e6389764dd3f21e06329c29c2f47d28c26cc519245c6885acbb30457cb393d2f22783f8d233c26ca09ae13659d0b0388a72ed3f07f14622c498d113f2dc538cf29428d131891262041fca714621c898cf1365085e8b543d1b0a314343452871182544af3642d45e443a720578a6a1830926428431560a72ec830bd5d42ac5398207b3147d0ac976324a094617a52c87a9e2368b84d85f8f62bc26ca348c1ec8ba2612b23627c8794e57ca696e0611022844f976684348631061f4184932262f44d85da2e3884985d81d4874e45094b12e13cb50bb53c5392b13e2dc29c630712f425d1736409b4fc6b8fe09e51831887126184248ab0a61ec2de6b84f5041ec9f06148c26ca30fa674284c107f324bb09752c53cb70a68492ce674609172ec1fcab1ae3345ba3634210a408c113e5246494e858a788715e48c898d9344b9)
(br 107
(k 9 28 0x9c85083745c48c8594a2742acb145cc6885b062721465ab0e4bc2d51f2a2246a3a9a0d93122d4a522c5349c9470b148ca88a31261482d491a9a46c5308aa72308bead211e3e8b490222e42cc10859452f48b8bb29e4bc6d8a31025452512328e1565285ea161b24e8811822723ea660a5a662ecc48b52ee5b48b8db11648c3124494a1944949d10b4354d0588e2a285a8b220460b2a14f1b251c9197a16a3d8a31825444992f52428e48c35648c5291b2c5330bb12652d0b15631446cb70f62142ec5887225c2acb50ab2f54d0c22043e9725e452417624c4a96225ca48af13a34899946104a283894a14a1c84e90216424a518930aa51c8d828cbb27421c850a323c1d49f0bb25c2c44187e2be50d170bb314266519390f627c3e8c607b1d4b70bb2bc5e9722f21362dca30612c4578972a217a18c9992342c42c9310b26650c5e89712648cbb0b10a41991a51b10442c8d93a0a32c54911b1761062dd0b17a5c8a291b4ac48ca593f15e54c51a9e17a1024d98a6c84b8b12161ec5195632d41062854c9f8db2d46686317e20c5b9628d88b17728412e8da4a272a0844b0245ca285286922e16c459452825b45a8972ac6245892353c2c44493a0668eaca8930929025d9170695345bc4b94d2942962ecdb57c42cab10b156534b714f0615dca296d0632ac14d4d2d245cb10ab22e57c2ecb510e9c8bd2e535)
(br 102
(k 9 30 0x34445cbb1164e89d1465089b2ac478c5272a6ab21f45384e49295328aac88a8d246d3509a94d11e2748594226c6286211a208468422fc10b275591444e4710c20492ec578512245645d07f27228c8d9230da1c43e96912a454b70ab1d45c8be95914e1b44bca19351b346c9191328c3093f2662742e4b711329a87836d5925c1464d95e0a336c8d91315e17429c9b0c245c390b71a442c4dd3322e46c918611165d84684187f26a2488b13a5596211329a2464488b2361469984595e2ac48d0d1392f229d7d04d91e294998ab2b28b9621721d4610349622949d12a2143eb4203a89767cac8d10e228c538349424dc28c43912514a8a6a19436c8f0b22144a8b9304123564b115e46c958589761423d85d996116609515242dc2245086916e112588bb2369a8ac8b1912a3849489a6a46858a5e50c3052308a9563e855b3a04a97632d594cc49447a2e236515910bb16e112608cf23e1d4228c513a2545087d0b2d4828cb11c4308268329622245f8519b66748f82ae92a6a5d8518e21d43097226a1728b9b1055a662986138a6757d14a214810c116362457d250632bea39810a75b42166796b0fa3045b89710b57c3a93711e69c3090f15ea79131252b250c859332726242749b99e9a84d4c194e4cd2f10e0c2a685d90b1621fc9c95127a1846794d1464d5230af09d2ec3f8c145c45c5d98946cc9)
(k 9 35 0x6920c9194a1e43a88111a284388853642bd5903ea8a4385292a4542f4a713a4d45f81c4a529a14c928a72d22f4ac94911658824d1b1024d43c9692925648787b256678a29560e2448c508f28c2bcd1135304184c90d918224a9a88f94727a54ca197e0832954d0d95f4504c9062a1621664852869364a88d12a6ac82fcbb2c45e84950b2dc42c9294329a3444d8b727254c8d8b528c17a8591b52c14685893136216608851455f43a93925e538628830c24e42492f1362846894d0f623c588a517a51c46c410c615753ca32e62fcab0bf1822f4558a729648c25cb72369590f0d90c153c5395e5c84d4ab29624c6492f11e21616210aa68a534e4e55916f48c8b892a6e2f45654b2e453cb194d272a985e85ba4a30452afa15e95895a8246d33139162086a825d9250ea5348f8a3a961625e83f9474d448d9f12551445c5391f29e2dd3f03d9768d9721461f50f0504bb1824d49c87f29a46cb94f42848b12e454db05d9421e49e99612e0559624487b2bc23ccf1392465187910b0af314b90fa2722f4b50bd10f2c48d9b617a528ac89d10627c4589311a36c6790a116454bf0cf0be92326cbd2166c85c8af071156589a214a2f48a8ac98a2fc5a9960c52865144392d2d6345590b148c8b91b172608358a3936454af9512464cc9584e8f63044188129a4dc678999961468d8db21e42cc907d2a63449291727a5787b0da20428ccf17e2945e8c52ac455371392d42c4b90bf1e43149d0ab0f43248b85d184a28185331ab4e47f0d4946304c99812be27433d4b46c33d7b14b0cf28c4f0ab17a3443e91b22c296558b92a65ac279873261dc4595f13e46cbd88325c28c57a1e14a1fc544c526628e3e91532c13ea586119e8588a85893a2acdb4d513))))
(br 134
(k 9 34 0x4eccd36c5292f22e4fcc908ba865d99112d5443087d10a2d44ec629812be45c6787d3222144d91b2f28e8d708e96a33d4d13b1b654ca591519e3144089d0b946c4ec9c8c519e2dc3198d2c4428d705c9925185296aa08ab9392bc46c2dcc94ac8785c83f89d12a2bc8a8c5504668d72a2b488592215329e1728582c54333442d3b3245a9511ae2bd490a32ac53cba91b071142454ae8af2a253d3919e35c930a51423149c99615e4ec8d05d9721fca68c0a3a43c669171429188b08d9724bc6d8ab1ae32c8e9912a222c8791519e2c45785090f12e2bc458cb21648c40891334990b5176a28a793911a2649d891196454858930c928c4588e9422ac409912a404d46ca892d14e5189d2565142f845a9653c544cd11f2e42365196213e2acb18504a333c4794f42c3245c8b716c34654cc896723e5a448a363f84190b4fc32ca092e1468786795e454d102ed5125a6b92f12d28c28d5911d1f41f45f0d22164884c99212d48ca895e28a35c9f92f24c2fcacad20b51425d8af22a43ca58912363252b0a11ae2648e94b2a64bc498649461f5390bb1462c4a68750755249c97211a0b94e4a893f21e25c488a72562bd1d344d9)
(br 138
(k 9 30 0x5051b2260bd1870a35051d2263251b0c95e446c8129e6086b91e2824d8899412ee53c9d8bb102604b49371365888d84d4bea669c94f23a62c4e5370c95e45258108f5a4308a7922204cd09b9130c114628e47a369c90b1025085f49a93f12e66aa20a34ec2b8810fa45c9989329e42ca096d14f44d5315b2bc2826b8ca26636c9f90b21e25c9a92b1962ecc593b23a525590a32665044785f0d24fc4286712e694a489ca362823347f2a612544c958a12a6524af11d62c46c898cd4dc47492aa242c1f4a0af223a489561322269289322e1244294f15e4e8658811130af0c69a92b25a24c10912664a48a126e25440a3a2ce9d8b719a2a43e84c8a915a2853926625626a33454a265895603aa725e43ea6a244b194929e32d690813240e25893a23c0fe5249a98d2ae4b462ccf16e2051d1925a51b055a161228d8c910247caa88f13a2c4a9933504d113b06894128d1d2ba5ec26d3f2da2822ce9d89f23e4bc2d93f58c2ec4d9411aea490f12e09926c9111d282a58a490b4cc28c8f1494ac26d1307f12e43c4f93f22e26c5d90b2562049793316235c930bb53c2655911b136a9826c8f2bcd9)
(br 146
(k 9 30 0x918a131465989156264af8b14e4b482e541142574879461820794e4b118a18a4c88121eac8c185da4651465aa218a51c8d13b15148c8d9120c51769c97a13f146a094547c28e4746d98a8984ec51c8fa3636c9594b18a2369188d15f5453926e4f44090f27e9a836c8d9465389d85bd8322e5f49b8bd2be22e958a723e4ec4751b4e423e9a9514fc16e60a8a43d731350c52e45789aa2628c304cd1221592c4a11912343149b11317244851c4da725e88d92b29c5151f21ea98a996f11d46c54d7d27a23c57d4128a26caca922746794d1990bb504524518b146c504c11412de32c9f9375444eccd16f282a991303f93b11b5bcb92fa23a608475234dc47c678c552c4ed3f15954c4742ecb953c36255d232bc16257a2615e33c3089922e1f45391f16e3148d91e9c9922a20b72c44288f11233c3e89908f0b923647c6794f4d5a10b144c4ecc51375453912219a6589db2a26ac88d729a99862c36d1d3025442a68da8a2765894f5042ed3319a44d0b0334a6aa2654c493528243c6793910e5183d95e17295899a7625c42c8b1394749f86691d29a62c5b8cf2ee5051b11b5142926689b85fa66a884e9066589992d21e5ecaf8711922664e8ab90e5146691b2160b1544af8972e51334442c21616e8ea825246785babe3151b10b53cac9132a211b44d2d11b25e514898871ae2c4af8c52165c8a702f4b94e4545132bc2362369c9372f65643392f326524438912ba44c5795728d3b0608c5172474a895942c9711343c9f82dc5eab29984d8b9236958a090b26e4bcab88b13e45cae97b29e29e968c52a2564a285f96f16f46c45d4519e5548f8ad1ae28aa792f0b94ec1f4979172852309b13e64891a562369f8aca6618a26caf2ecd9)
(k 9 26 0xc250c9da82282c894b15e2ac4d89da360bb2d4a10af4f40fc8da2e0a2448cd03d845ca124cbb2b22dc5787d2a22acc50c52f44c85e91b29c285130b90a74f446c3f8bb09950c9198a28aa38ad9434dcb92b255cb493b2da16a22d5128e1463a8a3a7212620cab1454dc8d862cab2a2156a38b52fc2a44e4a312e4fc4f89a2c69ea822c642c4b4bb09f87d2722a54151453a3e09513e5d91f1412a4a288d15625c46d0b27ea48968a395b26e4f4a08b54e49184914e5798222e082176d092d053976a894b13214e51972204c58c113b14e264a596f28642c608cb4fc4b80754109b124628cd2ce2dcb586d19f29c26ca10c1524504990a728d1b32452c658a3236194558a91122bc678cd14e284910bb01fd3d5042853917e1f51b2962042d88d946091a36a08995ac4e4a70575649689115e545810572a253d0f12d2722045b8ab28a4bca0811a51a364ec25a5196529e59c9587f0b197e4593b32ca185aa161266483290e20ccf0be946a888d9434fc4b841959172878af045a3624c608cd10e4bc5b88113e43c579592a22e42fd4548c2965186b27622c87a3e0b55bcab0ca244ac8c917e50cc596326e21ccf0ae634bd95711625c408b921e515133442765c88112355c5382fc9ca825e49e89d923514bd92f14e2ae95981139184a48711450a32e4a1059cb948c9d86b17e52495aa25d8c293717e33c539172565154b13b27a216ac94f13e5bca094b25c2fc51a262722a2524a095916e13e28d2317a5c92b14257824c8717e2bc5153b2ea2b29793927a52d3f0b4a7a28c5b862ada50c52d5f1411326b4ba8a0a7a29c9cb0214328c9118f16f31e5a4b597916a5fcafab6c88505394fc3885f8a320452c9ea560b72656707d0a316ea08912962d4b39952d660860a2e1415245096b2ce2ce458b522e35d0b0bf0b533c5b8a51724fcd10cf44d1b11b43cd9)))))))
(br 109
(br 142
(br 139
(k 7 17 0x25ca712e5f85c9364ec5b850d0b22c4545e98e17a52cc50c75bc31c4198317e67820cc747c19e2846314a21d370c743455817e9d94e2c4a794721618e8f85099e23633c4b95617e22a9db26272869260ab33c4fc9744c594498cf10e102628539722fc5889691f22c2e48d94a0935cd2108b244d3)
(br 83
(k 9 27 0x27e26c488c607f2329f90e2fc6282f56522c5945e96e10ebd90d42ca98299a62444d97332224c5892728625c51d8329616e5f450a7e17688a9e08726ea78bd2e6464968c1a4e29e25d7b21a0365f9396c449c31cc527e9d8a3b2a0a151c9ea5e26e4ec97a2a0a620c8a93e24e3225e8a4a2221d1f041aa62dc3147f0632fcca89314f4bcd189f2ac236d69212222c44399e1920ba21cbf24223421cab062ac24845b8632e44ec4894247c6782acc918a3e848ac604911a298b92a425a548b92ca47c21ca12b233d451811a646c548a111a1549c897146588a28cf1534dca191923e528408b712e18c9b0872e61dc214ab32a58c5b91f2323f8c194514533c8f8438fe1528c89742d790bf05faca26e0fe9ea9e16e9f9272f42953b0d094f4f48592265450d2f13e24e27e9d8d347c2445e8b724232452864a1a1065897314626ccf0bd0c733d110489814ec4d85c8fa8a854d650855cc4f8970fe60c1f4c51761228a89b2ad87)
(k 9 32 0x4a9760fe4b824a364fc6988507f10e558c70a947c26c588b718a47cb909191f21626c6341c99e248c72fa0942346121a2546088896e144318638ab2f449848cb717a62828cbb10e5d8b296e26c9397a52c698284bd25cbe85eace0fe9f8c70bd47c1fd8305097a4985da5e28209a5089b1524444888933c24425cb70942f48d84997631c8f89718421c5b83299e49c9f8c718c1dc4989b1464f8528a219e5144f97b23631c4b93f296558518b298e27cc18d314133c4b85e92662a9e3e84b8468971262ac875342a4588ab2ce6f53d0bd23e87851c21ea7a363e92718e27e43d1f17e19c318b49061ac9e8b11129d8534c510b21c2048f8c128c348239ae2544b89b08d1845889194a13e0fa8f8ba14a4dc4d8b918a9c85e8cf23e9e85d8c619e8688d9232ac2945c8b714619e144468b731c33c6310b13c4f86787e19e31d1b1371760a65c8d712a438679621822f49b10b13e4b8a191f1a654ca5ae626e89821d0b2222ecb28910d22345884393e2dc6383c99e47cc503b8d735a67956a788d93913d18a47c8896113ea792d0d665c89a7614517a5d9931565cca99130ab25c54cb9a3623658889a5a34c1365f8631a65cca793b52c4ec85a4e1434b4a990d2768fad61192c2514a48d32a6b595924218c3f8a9a4e4f467a1e45915)))
(br 136
(k 8 25 0x13e4fca8aca558d33145090b32a5acae89d097264568b11361922b52113f2f42eccf12d19e63858aa625ca68b726a194c508b2fc2747d09b18c274d31922f45d8a785d13e48c8702989148c9a8d322a2fc50ca74dc2ecae8969622f5130a68bd42c1a4c52d434c2645a93642d0d0cf14e2d4a991329e63a4e14b50c9fa3e2aa4d49695d37a25cac843aa22ecb096d1231fc638b123ea0826c67969126214ae9572c2b289d2428b82c450cc522a1dc3145f94e2dc5e8cf2c61162184198e22a3184197648d2715624c51a762a619ebc8b122658c918a32aa25cb085aa1623cc690f2ca5445452d13b29e5585da7e454d7)
(br 134
(k 8 32 0x9c85b8a116e918458c6678b193e57d4529643c2766792349c2ec9310a23c488970cf14e2828f97e21e51833c106b297618c93a8a5cc4b89797e216a6983272214d30a793b2964bd652ac4ecc90b7264a50c2454638c105da7614e4845b89f2ae2ed0b159324ae96f13b24e42d1f0b15343251513b2ac10a8f8c9264b905da9a2e4a492d1421723e86914e264b50859625046493617214aa287f1021a446d0b0cf4bc5850f11a264264910bb25c6089b51c2fc648c72c62444e9652b22b28a90b12e33d1709916a1268594912b0bb4ec9c92f47c484cf0c11742648111a16c3087d22e1a44292d091aae2be9088b0854b4b792f22e1628d88591a25c63a82454d7)
(k 9 27 0x5d99e5e8c925a4d4978990bb314208512ba2d438861093272a08a7043a7a938629821222ba64855932a88b282058114e23d4527e4b4ae93518e54497a3e24e4d844ccf45c514294a093d31a5a4519515945a8c51824bc4889b26a1949f9591922150b09e90217633c2ca67a7628a5e8a2926a089ab226342048913d4bc9684989797a6091709aa8a28291a1624442d5135c2d4685350c245c35c6914d49c628c102110213e3492f31a184a88c52e44285b9171430a547c8b9ae5542e5271570c2a283b8d748c48d7310b1f455434a5e0632e42fc6926e2ac5b8cf4d54109a9791793128f98d0fa5294215a294ce8c522e2e49b09aae65ac3495318231c4299d31e45cc08c519e898a3a5a52447c9184786296e1345183087d14624a160e4878a128e12e2857d1172245a8528b515a28451a6a236504499a32c62ac518532a60fe33c5d99329a28e9a92308b49d4f14f23e5a816ab692735c42d8114a24cb08ab146c48429275ac292b5a8a9e97a0c694a5e9492aa4b48b89aa4e53848c9d1565f4b590b2aa27c5083ea6a25c1729a94e0fa52863a2e46c2ed1314643cc948448c8588b87d44c8f8a525e468b109f26a1ec2052f21624c9c9650ba24e28cb1136214349131511510b2aa2489721c48f84e89a89aa5ab0a4e2ca4082e53b6043485c96226c9913509d4ec349912ca4bc60860a262c49c91a0aea764bc99099604858bf1760ab4eca727230490a8e13b192638972368b8b08b135d15))))
(br 103
(br 136
(br 105
(k 8 25 0x17608ca664d9210c54b42ac8f176898a31262dc5f8898899365f4b10489352a289853565146274a4961654c096d17eae89390e24e484a68ad11e2ac588b72942fc5d9162ba8685894d3225f44ccab26a0ba9684ea4e322bd84294916b1ec8b98e1b28695e32250c6394e07b1329995e5845189114a4d49b84084c93a076478a50c60d9890a69768584088f13a3e89ab162babe84c956bd85089b10a0c49b81f0da62d170c5aa226e9695d23e5842ac2ac3f976176184a10bb0c44dc408578fe298b5ab614a0c4acb1609eb184ea5e998c892d45c4d57d59493818d3308f4b52313525a458a48a543452c3191728e4bca18a18a16444394e1365645387d10621c4585591e58c294bb15e10a628a8a1a2e99a15629c44cc725652d1d15d2a24d4b290d2424b541)
(k 9 36 0x691fc4f956668611164dc9594112648431d1d0ab256564a548c9a84cd234ec4cd150d757431d4324e29e26c4e8ab2de52463866aca294bd8a1957156524a8a5619a518930d714a2aca789699a31d3b12b306578918a089f19a45a422c28a8ad93a1742b91915a254a799a2f4a08b125624c434d70d219a9186b94a0968c663c91a9e50432519256294ab09d56468c958aeaf65348a93549c48cbd91e06349d370cd14a518b28c9097a9e204a3943274498669422f4588bf1060ab284d70a88eeb18b79361624bd271274aca08a619a4dc5289e0571562947726a9d8242524532324d43f8b294226ccd17a2b4118978c65dc4993b1465049198e99831d4126a5849b8a30a625a3e93b22a8e97619a14662c998672322bcab22a4d49b9272765754b12325a2669da2e13617631c2a8c50c745ca88b109b1465584d8c21b23184da4e9693b28e26e31c5e8a50ab1a428c450ce18e4986cb1225a2ac810ab2c424c610c747447a960f60c6968c526e49c51850a8e0f65ec4d961126115512760c65853503b9762bd2f12f1761849593727663a660f628e99a4209b14d1ec115512562c49b8bda2e4ec2c2a8a5e2f690a6648c4f93a898a704655d22a61c8f8810a14d4be88aa6e1845692313358ca68205694844ac8b29629c6299a26e4851d11e0a1162999232a2484a089990d2944f89115a2f43285d92310659c4f86323c4c9ae0a7ade4acab2d64ecad895a6e5f49195f286156b39872c626e2794b13e8984d45253309d504bb13e23c564991231235f48b08b52c22d370bb44c53a4e8590f))
(br 142
(br 139
(k 7 25 0x5cc5595e1226698d0ca2426289097a294548d928e8993d153454585570e22c4a08b693b18a4d4338cd46c1fc898f62ca17e8da8634a63c3c9632424ec319160a144d3714342c4ecaba1a1322acc491b1164b44e59134227246c692821742bca90a22fc504c50e226e588a50c54841a44c99a0a79169688519a488b194d434d3)
(k 9 29 0x27284468b7136174648a51812c422cab0a36441f53b0a118e2dc5299a14a2c4af1130ab0a754c8596318e1426ca6e51c8f9570c749c54c63a722269d85891323e42d910450649272846c9910d2334c70992c4528a90850d26285088e2fd1b0b11ae2bc6505796286af20ba214108a50fa324629190a165c3ca462c21423687d0ba188584d32762945111b04d94e27c5792314abc89b86522cb393b14213629c3e95615229c8a94618a29c508a50ab3250b09186e1848993b0991f450b624883291b15e294868e20d3294508cd1922ac9384b10e2bd212562ec1f53908e32434a362643b89507d4b4c884c9ae27c5b9271061aea28bc85109f14a6c88312a5d83645da3624c648392f22dc9b0d9236698af06c94616e5d98e041264648a52ac2ec648af1362544c8a288286822c628c948d3d08b14a52c5f8ab0bd25a3646496716e51c298651564d8af1ae5888d8a90c6a365888d26e1369c9672a6136628c70a92ac26d0d0d32bc2ad350bd3242f4930a2afa4c86390d0a92aea294b04c93635ca38c90fa8d8af12d34d8118415e5e8c516e1b252a42a088d8bb21615e5894d28a50c2c42e9160fa489890911424d59108b216ac89c83e9a61c44894a11691846a260fa51c8694529a4d4538c916230846c35d231464ecbb524295190aca265a499042d132c6d585d88b094bb8a390b50c1f817a17a508fa194bb19a2545594b62424c8d0c92262e88d9132c654ca196f22a0fca3b8607d234648bb28c11b3252d216d68d690b29cac8509a610d284c49ad1562bc549320fa1885784a97634c628a215e2ac1f44595770c698c50f242c910910791f41c85129561057d2346c669351a62dca385da1a14a5584d98e2bc628c92269082a41dc4992a17a3e97628c698af15631c514549b207e42845bb2152bc85791a0e21266c94a08d1843b8b109a648548410e22c42c49b242d693d1b12641f4c55054f))
(br 134
(k 8 28 0xa3504c49192a2284be9212de91851a9a236a295921e574458528918b29393025289b162544a1851504509590ba16b2b25054522c504530b397b35c9baba00994a154979331ae91a9a5d8b299a31c1265d8c094148ca69211626486495118e454428cd2645388da2e08b0935045389b514be8c70a61844691734c14a324bb1234cc9d92b13246d271231dd592ce6445395d19a464af953514285370bb4848b89925e1a44294a324998ab8b149ca48d91192825f49b94928614c219152363253b04192b0961749197d14a5d92719a22ca99ae08d94aa29592a24848a9330ee364a488d10a49cd342c324958832a62666994324e22c538992a228caf)
(k 9 37 0x8b167052a362a4ac9351023e8530c2116c885285ea8a624acb025ecbb1321ae5195d14e0d703ea825297b2a64d497a465dca787b4cc1c4c912231c604cd0cd5841433224cd65156655452761029a84ccb3a8a4d44389f302264a58d186346c26659d452965b9532862a6a7a82266a889dab2236518c51613344889d992858a19410c229c505332c221c9b93914126e51c9c97d10eb697726a2444d9591261ecb987725e6990f1451365d4ae9332a25848f89149c3351705317aa58c51b22544f89d1565bc8b23e43c6391b26e4e4a38458bb4d45192b12623e699490a51ae918a08bd23e4d52725e17a3085e8a69572823144a89d126458204bd0f61c4448930a62fc6389524e2b44e9b22ac698b58a528453d1f28e17922d3519a52497a8a06117aa08a512634c9790e1a626a45d0b29c0bf2043499a2948d09aa6648c3488517a604a08a51262164d9173252113529a23e4690f2ca29eac8d724e31c4193b1924ac4589b17a28caf0af1333244394508548c488a324e16534c994b41390bb295650979925952d1596044bcbd2428c88ca1617a5f54505e9324b52311a19a2a45e8d72422b4438bb0fa42c244c514615ec78a2a765e4919514d44d4a118913e5844e94514a54c85864b02a6a262c42c28995118a2a44f9810909a654c6389995d44c35689a9e15e2dc6b12225e498ae90e2fc4fa6a1a4302559922269d8648b742c16e8590618a204569461132bcb10699872be43cbe8a3292464991624d84d4d32b24eca723626a42cbd89f2763248da4e23628cd70978cd1f44187f23227c3c96d10e2b4518c9162604909512ed15))))
(br 107
(br 133
(k 9 27 0x2ac90972454888978a6534b116a5bcaf93d10e1a48c9210ad14124620c499614cc86a221a618c4194f16a529762668b88c9322222782ed0d47c1625d9174746088d05350d22a45cb126c2e49999a11e4589f08b09b12621c2788b0a65bc4194305310625655a665d855a960fe4c8a7a2e1768a84c83f92712713c9ea3a16a9091103ba32514908b94cc6051711723a8a89083da2e5352f1171b22c44ea1a2ee53cab34c47c4f92f4ecb704788726a2044588d5049d89923e2951b0b7a821b2b08a0ac62d48b8991216845045052116aab845a9657423ab0a7a28a9a89094f126a9856a9212e2424997217699817250a42b48bb824a82116be96b2ba45c48d632a64ec9984ba6a47c4c86b2968d89092725e48c4793527c49c5fc9186324e63cafa8245ca98a791e29e4495d13d5342468e96f10624ca1a920fe4856116f4ac48d332d227c9b1691455ac8baca13e11e5d9332ca1ac8d8672ac2869e9231322c6a0843aae24c47d3b121584514b72de236a9825d1f52c4f88b88b23c23cab25e2829985153323a47c9d93516a25c528990811b2a092f13e2ac585815951914129e264b112708f2ec20d3313e48c2d4ab444bd)
(k 8 34 0x2762829193f11f31cbb332176c5849ade52c5c95313252ca79552ba16c3286b26a2acb592b10250c4752111f4fc50c7f2c223a8c890ac656c9188f2765ba2e0d948cc497d29a17452965232224a587b11a2645895321a2ac9b2a22569989f0c72ca57c5093525e204588ab21e21c5d8971325749189f16a898a31610458a088b16ab291d2ec5a51f2c64848785da4e6341fc294bb54424c6510d14a6c81065da662ac4991e5b8478d944c23c53cab1321943f97d0bb4eca192322647c868c20d92dc4794926a51c5f9572764fc1ad3310a25c558cd54c4ec958d32262669185d8d32ac27c9728654c23c488b549c4cc868ab302244810698c22dd1721e5888f89b15663a221635349f93a0d32c65ac9392f29612b45d1d1621a64793b21a274b713e44d1506ca3a2ec5593b31220c9397d26a58c8993323e4651b))
(br 99
(k 8 29 0x91a6622c4452d0bb2469095b2aa6693926a50448d1d27a2bc498d90fa5145c83149aa26464898970d21849596b364504a7a3622428c56c9b048d411f4358530f24f92f2265d96505191356c44ac22266085954f2842c2628a13063043154129a558498ab29c46c3151345c14e24c9b27e4bc558a11769e8315130c257851a3e8e890a66246266898ab21e4ec458791422d4268a723e8897a2462ed0d12204f9191561fd1d11d47c5b9212e62764192f0a626c9597628cae88d9322740c69d8a34cc14f2423e830a825d853427d0d2ec5593a242888a309d2642642dc509894853d09b0a32b29992714d2312116346c8fa2e2bc59426c8c97689992176474c194b2a6192309790c65b4a187b2ba53c45d1b0bb29c2dca324e2365c89f15944c4ec7d45453c0d25089924227aa097729e254bc8ab08b95e8aa3a56c9992315a2d44e85aa4e514d3)
(k 9 31 0x12327ea692121a4d49695122a294438a710d08711e5a88b0d948c365591333346285894e2664549a94116a3e85291a14a2ea4e1164885dada266574b08a551c4d89b822c668312f648d5f2dc5792f0ca8e8a991f102234bd90d28e4ccb29151461fc5108f2665b422a48c334a71625b88714a244b588b5646c85389d14a408348812b42dc9596b0d69786512315e4dc4885b2d622d270ba14a5a87b08b3144d93208b2044c92603da2a25626e8a94314b2945a51f13f51c284af12d46490857a7a30229c45ac227286a3a28e1723f8564b924c9e88714e258868af3343349093a19a3648c92123e2f89083188b27a29466881162a5a9e22291827511296584508b1282435332dc4da2e46c2bc508831361dc3184e96a8983ba3a4b4a592115e8b889116274ad8a32a24ccbb96d0873148d89b2262945d9231222225a88f057a6629c9694f2ee668852925594513f07f11d11648c499511225884c90a204b90b117c2152f04c92e22c5588112249ca091363c2658113a3644d4cd23e19a24449899444548558a731422289a3216224c9994f142364a491f0fe2a4938912342e48f13f10a2c43589911e2846c94a11e1268a95a2225a85c91f14e4cc3e8d916a142b288f05c9621251d22233446a1a34e1b229cb491532a504498b097249c3283fa228e88a8be0a54448f25e0fa32a52a3e11116a93b060d90f256436a222885c88f94f4fd170a14f453d330b294a2b28b91543422a47452aca11a0fe5294255813a9fa8a4f49791526660cb08ab2b224c88a320a74449a9232aa4dc8e88b27a53ca29191722ac86917334b70a507d22e274998a72e453c5599d26629d4b0a24d421d270ba1b25d85ba2228a2e4b511a23e444cd18a222899494850b)))))))
(br 115
(br 136
(br 137
(k 8 28 0x4ccab53caca521f4a99820b327d430c21a24586092a2664882f85993e4e868942294266608810f62ac458870d14b4b507b2529a8478a608518299a321563b85994d2864b4364c12b417d4709d26c2ac6099a15a27c4787726a3f85984a54b23c2988b1424d44e8d12de51c3b9922964849704f9822cc5283a91e4a411e969362ac49c7f2322325698e0ad52ca19af29e25c2ad2119a1dcb79230fe51c9a91f28c1a94a4c487d0a665c49947304488a12d23649a847a321dcd7)
(k 9 28 0x2a6a1a4a2c4b686091f26a51c9f94b56c4a8a5122284aa8479922745d82ec50c5d99a324bd8589b626d2909b274204a39332dd4329cc12b224a5d94126654c4d98b16e5b4528912cc36c54c4689f142648b713a47c8f08f25226c3089312a274a48b119436c27c83136b78a1abea782ed6f1dc2924e8d915323cad06519a8d84684e8a7a525992311f50c4a87b12627e8d8830ee23656846afa11e4d85993e294648812de68818247a4228c55d7f17626c6695610614e518d908624ca08559532cc334b72460fe4d86689950c588a99b60ab53d6f0b33249f853a36b38479211761023c866a521dc5589123e2868d8d935c2cc5683b8599a227e5a8bb13f2b4b693516b2be938a1a364a51f14b13e4d8a1aa64ccc70db05b90a1b659949304c08972de2b4528ac9a22ec1f46084893a6684a4cd2ac334598559326b8b392d2fe1dc6898e26650d410c74743426692918e2cd350b318e4d487066a528f8344b78cd50c5b95123a4a48f8bb156504a311f0d126c2987718216e478a31ae918a18b694e16e6b85b98e2824d4949712da244cd1922ba91a368c851d4f2b614c26c5885910aa18830f62445185b9850fa2543d8a327c278588ca31c0865b91d2d65bcaf8db11628ca7923236524a0a3229447858a3e2d45982d4c728431c7703896e4086694135c4fc669760d72c4d9059a962842a85f14a1ec4789f96222c519190fe4944fca71434b42cd4128e59c136504b12ac2c4cd3450d))
(br 146
(br 135
(k 8 30 0x4197a538a129227468a424644c85c8b75648e88b29a1069498f2f63244d9a30a7a522425e93529a234508a7943324568d110e17c2865b94910e52cb394f23d530c136c14ec18ee0bd1724193e0a34a49a8c92922b4d1a3e2a628c4794d13a2e45a92919227d930c11924d428aa583aa9e948b7a3a5c4a6851b3e192ae8970752f4484c515a0293243146088d4a4ac8ad23c3449d2cc3043a92129a2348e9351b646ca38bd19a3188f9431a214c6088348c286ac92310e4744092726a2b69491b28e47cd9094932474204972424d45684193a18c5449b2e21b2488a1246234d7)
(br 143
(k 7 22 0x2525bc9d9512cc44864a5231c30a963143249d15a1922745194714b48cd106d9722b4cd0a32528d8598a325c2cc5c9ae28a36c9a95129c504bb13b28a46ca1059a9623c86947252204418c597648c52d452366c82cd4127a938598b9145246204aa88910a28d291b631d1306ca8236c648c70c92cc468890a34d428d1b0a628a898b891e176c48304bd2842f42f4a11b2304479855342ccd113529d21)
(br 79
(k 9 27 0x4c8c105d3445686b93527448d470bd65c4489094e324324bca262266385646b89dace598a7102316565430872f450d2128e2761aea38c60992cc6494625a13268a2622a2f49d91a10d50c9da3abf8604d132e224558632e2544c58cd1065644d92328e49c9089aa262ae53b1e1920ea1669d92359c4d95b14e1568e94346420c67d1345c2cc899232764cca1a5255d3326a0261365ba8621c3b8ab1b225c4282b276122132438b713a25c1acad0911dc9088511e26cb311318e3d88b11348c3184389491544c50d2120c48c5b99a1291823654545c26d4709b11e938464c12262f455d291b21723b8409354843349b149284d708b11e19a4d87722418cbb0b916e4a4479211021fccb8ad11251c4d4ab2462eca35bc24410c5e85b116344909130c63c88108f2ac568771121062083c9360d12cc5d0d91a23048c85ba42518264429a24e8608b31062444c9ae16e6691708f3243044c8b513a324db09b04e96642976135484668db29d4f)
(k 9 34 0x1451924cc6883a9192148989111216ea88b51131664e8a11133043c86489d0ab2dcb5a422965384b9130ee45c3885f4d42426491a282568b895d2665a54d03296629c4c97a1b62b460a9210a2642dc5f22626c648279561426b8bb15a6c80eea58832e49b9192e244cae957156434a303256f31c318db31e17a9089b9465645583345c8c91b6a093d29a5649094530635c770d74cc4f499a26242468a09214d418d170c915636c919061b22de9089b2823249ba4e17a538fe28a2dc609332368e85a54b2ae574bc97127634419d330a7266d78abb3e29e8a99309b16636c6c86b2dc2e4d71572962ec428871124ccc104ba96ad822d4f296454cf89d0d621c4daee2969b829d4f45c3d83388733e224e399710626c539462262cca19572de2e4608a35fc8da5218236d4f2261fc50c9717d35c6390d16648c5185c9361325a88913a172308609b21020c10fe36441902558d2132ca9914a418a6c8ba11b22a2151918210e6c8ab0ab28d4102e4995046c8a3182388654c11952e5510991292824544b98a2d4a289d0c1225710812b22d45984b0c75f49113329e264259430f22ccd10be9130f25ac4b90229c1dcb70ba48c304db1411a44f57114122a8c8a0a9210e488c097131c264d11d450853cc51821226891317236c518ab5343045b95918e46828d4f0f212c2e87b10e44c638b72862cc6893311229c4e8a14845445993d2822e4908d111216e5083c8a13040f25992224218e6d8b72742e40523a96627436c4528c4dd173248f))))
(br 141
(k 8 27 0x4f48f1ae5fc4995310629c4dc5ba3a4ec9489b8a1a529f8b7a6a2828692d12321a2f894a1e47c68ca489eaaa23a8694d2de136a08a194135cc98a18c626a57c9313512e4a4ca95f29a5243088b1ae5bc3e94154c1468fad61068b923266908345372b49310e2ac4e8770c225cba9410c135c6d899a6e19a36d1f0c8902b38608e214e48857d2926c4a84a4db28222ca996d2ae4ecb390f13a26a489811565185b9b223e28c538d90ab304ad0990db5046c94a0a74d4519a22ce57d210af99a2446888f5c426c2dd4323e648a089b95f1b64849a93b2e44fcb70b730426cab31d19)
(br 86
(k 6 22 0xb714644c8a90f0a528aa1a326094328a3348f91335254452a6a115504691415fc23245c8123e2864cad615f50d2d15f6645085bae22326c94911a2c45e94d)
(br 96
(k 9 30 0x2d25244496d2ce5bc9996b2260b31a4b691d32a5ac5353317229a89847a2e1143ea4228e47559153226a889eaae4dc29ab585509951c9189f2ae44c31c8d0ca54c478b910218eb68ab956688558a713d55d6505391f484474d12ea49c559652b6564a894129255c549374d42868e99229a23c4fd3736455c4a4ac8c929251c8ba42364a0937514ae844853a7a44cd484a51d1566885da6e10aab89ba4e5752d11d15727eb4a5a5ec8ba52664908bd85d5144b58d066ab2c2835aa210a1d57d09f204b694f2922ae3349982912a9e866aea12d6956516523a5b4ac84095667c664b35bc33442823c40aae9e8aa0492ccc906511e50cca85522e4756b0948ab2665ad6f3642b222c898acb62ab8912da25266845afa6544a56515912a6886549927a5ad4515728c0f5d11576445fd515740beac8594a72664748f94f292664689d136294823ca767c474890655ac2047f2fe0c507e225595d427a40a1e102148c92a41661d48714648466a820b913c2e4cd2d613e8e8c715215d29c8119245d350a70932044b4a313e504559172ed19)
(k 9 28 0x8692d07f47c4091929c2b94d14a5bc478909661a2429490b15042cd5d0ce1624b8668a51f429cbb05288d344911420b31f423cb111a1fcd914b1b24a4668db47421a949522fa242949372f41666896a25264810a4d8c90a24d4ac8a7172204564791468c8d91415544649f92714a23c54a1a534434b106b8c760c668a313748cc9953266146141264cd4644fd1d086a6e2e54d02051929a36d5729626e4d94521ecb845951282c2a521234dc9995d17a2329a99114f504454d713756caa840a1a5345887f24eba85650d09f464a693523a0ce9f97f2aa13e2cc9a95353c878bd0feb588793f29e68c9997116248c5aa7a23a264999421330c2a7a4214e29e0852649b4a4338a10b5364649331714dc3d89e8fe35c29e869511ae324999230fe4782cc9b9872f2515292421fc6b935266b783884c8a32764dcb8902484998544cd29c6b8a295229ea083e9b28c859864a6a474a68b12462d46ca1ea18599371dcb7))))))
(br 107
(br 109
(br 116
(k 8 33 0x2a23e97d2c21452ed412a624c3197129a18424c2f91b29643ca8aca10e3b88f0bb52459895122284285110812b4204c11361412ed1d11f2342eca28b909b4348791b22a4745096257c899431665d99b38e49ca386b10a11c3b99d05316c5c9253564dc4dd57292294468b529626d3307d13a4944789796a4b8288972524581457125221c598b511a53841a2e23a23a5098f2224348c8888a24dc8b9292dc2ca2dc5488110a4e8b12c224c538ad11226c4b9191424449914710f28617691a9e45c1fc83143474498a1a6616ea984194315c43d6f22610250c3284957c43d3709308125d2f1450b129c8ea3e23e43c10a48d8116624d4f33a63c8993324a136a49530931665ca422863024d52929a5548e8a789a2c4a8953444bd)
(k 9 35 0x7f29e8696511e2ec4b8a712a2749a93d125204528bd0b21825c84f90a24aba82e44689517a2528e9824d496a9a1413054308517ab08435292dc1729491d46c3b8ad14211b17629c27d252c2284bc97217abe88f292624b885c89f0ba5a43891f2c48e8b7a5217a4b4b711f43427c4d8ad0ad2f45d88f14246cc14842e4910a723e24c509132ba5acab887a3a45c5a96526e448515251254ccb795311e2529b95f29625c18292a1e274304b914a24a9a8911621662469496e1828d8ad1425484f8b311e25c3b892942244588931124f489a5e24a53c23e17a608b90bd194bc871494968609629484a4bd54455d651374d48989312f11e27caf90f2862e49bac2072428ab9122b43b8a1264204568892362a448a2a0639263052f26e50c5151f0e229e29c4ba361765aca490a1725045492114320450d292a258449b0213223ea18b313e2eca50ad22e1d45b1431494bc8789710646cca8510ba6043a8498510f222c5390f12e544a29324782a29993253c5d91710260c7711b10a1295952f13629c294ad12f45d2d094a5e172529355f424ca790d0ea2cc668c55c4604408992dc43c8f92d18e27d1d0a7a824a48e8a090a92a3212120431ca787f4945e92923e2cc2b85ea3617a5889291e252868868c723e488508992dc4a44792d126204488b143c2cc5d88515a1665ba3224e0fe4953309f65c4352d0be23c5d91f26a4bca196f18e24a5688fa360ca20d1321e13e21e3589317647d1930511))
(br 94
(br 116
(k 9 25 0x514a99512c25545c89f0b750c53d3514151c2764d4b394b166c396f36268d7d09753429d9524e4bc919330b92faa48a49431f464ca9a2e1815845bd5316114a4dcb31af1531664ba7a12e3194d1765744dc9ea4e1175848314f0fe9985ad4931e54d4502948c1168789310621e3187f032a9ec7887abe2662492f0712cc1c4a512745c524b793e2e84f94531e13c8b94f09764c2995126a5745c8bb2468f85989b14b50c52d230c22dc5d84592654c2dd3322e21a5229250452c97a7a20c919561454a4a193713251c9188b9372969a8b50ee28ac293315a89828654c530972ec5588d0ca48d4f04ca523497f0a71046844a4bb14e544559362a2134770a727c53d1f1850c247c9b8d64bc4cc60921142cb89489b1471fc9784d6d41fc878832a621eab9332761768f8c08d648c5592f4f4614214209432a64cd4f06243c388a790229e908beb5247c158790994bc46c20491b02cb8a283f8fa608a0a6a6ca4a28649429c40a3e52427d2112945c1ecab09f1434a455aae16648c2251f4dc2cd1b09311226c419232862cd0f1431614dd3347446caa8aaa524d4998949814945687725e0cab084092f2ac4a55f08149c1fd1312924e4f84591b47d11)
(k 9 29 0xb728227c8f89923e65ca489b364a98c71561b25b81ad4b11f25e4c9234a41dd4f06b2e407ea090a25e505270fe1234a5130d943d2512546c244548610da4ccd0855a922e44097121e56824c549810c257ca7889226948b915a4bc489514f421e0cea795729250cb891f11d4f4449134a44a51b0d94bc638b0972214568911e410f2b4a78bb14a2344988b13e1fca191323e6c9291121729ea6a2361b29789f25243c9e8b94b45085989b12625c9b8ab13e364b10c594f4bc3892923615a58858a1e2848993d2a28a831c5384595a2dc4997226cc483da5214f15a24ca08694f4c117d284ca834c9345c4f856a261692263f94f58410aa0a9211b47ca09b222e97846c42a3e3e8a7a6617227ca089b045972a4853c8793626a4f9b20a713e26c8514f2b4a895532259cb096926a4b81f481284364b0b2a2fa1b25b86c8e25044291326ac4855ae292a422d236444c90956242a490f04f8c144ca487f21e29c90a520a14851f14f46c4849b1332c511))
(br 88
(k 9 29 0x9511e20c31a1a0fc6990f2d42d89304f9821b22985f2d25243fa661848b8949724d45252114124219c9a91d10e25c5383f0be43c94a360fea18a105094d4ec535492be55c96a7a2364dc6ca2a16e29e1941e4d9304c096932e5540b73650d12e46c52c9330251466a52136a188787e4d45c8a12642d51303498244c2d89313e2e48b89922a4481fc4b9214345388926a1848b93d13d474a1a3e26e9784cd1323e1724b54111255ca48a0a6e29c4c95a13613644c509913525f4b793b49c8d91524223c53c8e8b6a9a45426d2d12d48533047a6629cd496f2769490f10d2368f92f26a21a26cc4a8230a46d690bb55411e53c488b512625c168ab14e2cd0d1a66154908f236a188995a88853cbb18224c5588f08f21e4bcbda7a454304a713245c698a993d091525371411b213aa497229e4a445c7f4d427c8908944c1124f8d312945c2991b47c53ca488992629c3649f0d91948b848c9309ec285f0bb47c194948534ec47ca4b2e1368e85a9128688e8b496e5085a84da661765ba221494cc5391f13a3048b8b72b4e9)
(br 143
(k 0 0 0x0)
(br 85
(k 9 34 0x2e54f142214cd292364266a797f12e29e5984688b2dc4d8833a4102234e910a244638c519c13748c4f24e46ca292d23a4f49508b136224628a513a24c9e8a125a5248c9173269085d90e11614c7b119133444ad11115a898548692921b27492d10a16e468952221024cca48a72b44488894925a4f49b8d3152364a10b70a113ca501dcb73a49908d152af89104f14a2b4908b724624cb905328268c4c91312a10c8d911106458445132423a4630319332e4418931768b88992127a4b4a48950c2284468ad9212ce2dc9e8b9504c523c3342643198e2e44e9210b53a42b8a905d10e6c88927c3148b823c430c6998c58a7a4618f4659724216e888a6099a4a5ec49a9e525a31334a4638d1831a9e524a391126a6989489489291e4eda308c2462789f0f616c638d30c6c1821d2513e1d29e8c70eead822447a3231c4e92912634c1795b2944644b52922a48c8ba6e0b92645285490e2744994d27a1f44684c8e91b294843a6e5984495d28a5449e94d2822742f86712651caf9934ccbd8a64ec468a525263cb39c322e0ccdd84313318c9b9832465d8b09472ba48cc795b12d4d49b91527a5148b94d44d2f)
(br 116
(k 9 27 0x4fa524549094d26a4745984725e27c3da9625e1995b09d8474934f55322a4bc3b98b24e60c59a1e126aa84f8a88ee9285991a09323c8a9272422ae0f94723a2cc166a593e1fc19a1a21a59c43d1713e2d8a58459669b84e869126454568b2a321262893d2422768e93509d94b2824bca3aca4549a9272b64849486509d14c9b9026988e93d28422c434d311e0d69993704f1fc5d94a14e2844549d50c102879291a60b6869151768883b8a7aae4a4434a692562c9388725e4f45093721e222a1a461a627c4687b0b650c2647f07f23a455371110a62525054b11664cc191523c0ee2789f2f654c2f9370f69188c9212a655c871290792649287b1361dc8a894a3a4449092343c2424589f08649c5d87b23a9d8a792509f2cca1a5e25e4749318b2825d49a91528e52c9395b21a4751708f11a2b4528a10c24dc13d530fa1711425849b8f22745494126a2948e9322ce4649327611e8b8b38be25e599434ccd9)
(k 9 25 0x9d84984faae5ac6992313d534aa84993246cc18a7a4a4dc97849a2a50d29060a524752d0932143b82144993251453ca897152c1329a92326ec087927a08121c1dc598a71264c8c1b165489a98265443c9194f13e22d2904c93e50d1d12f2968b814ec396f36217c5a84caf2ab9412ce5d4928c39170b64f85bc9f4cc5154304cae29789493546c4bcd34ec2ca2d4750cd2ca4c8b0879294b891d4b51914d25246c69894a1e4b49792513627a304aa92f1761fc4389d4d48ea4208f2046988716a246979551231a69288c92f2aa4ed0f10f50c4aa222329296713b4ccc384da4656caa98b2a2ab91724e51c4a54f236252a188d22208c8d66994f08e5ec5d89f06b1dc34c9332615152cb309343c16d8b0b948c43d5b12350d2f09f09f4951d12509f4d48890f2e24a48e9554844844652925a51c8884792153d0d087a4a46ca394d286434948fe1532662a5292824d4bd85b2461a64bd672860f2598b3a2a24a8e91717622c3fa6e6c8909110922744a91d11d4f4a1)))))))
(br 99
(br 136
(k 9 33 0x21a13550d4b30ce30be484a487f2364cc18686a7e36c16752c16d0d12662c5da7e54c718a12665384fc9996e4d89797a24225e50d4b266286b39290551224783349451c4653f34c27c9705099a558b38ab0ea554bf9250a50ba718972cc27c9f92314112e47855a5e4a52704c92f13e559191c61ac304db0ab2144e8929760c1284868872321e4328950d650c5a9a216a4bcb30bc8d31a29f8e213a4bda10ab1a2464599550e23f83a8bb23c4bccc95a13f2aca688711638c358ad13a25e3f88f2945e85e8b34a5130d39432ca275191425fc9394717a5544648f57c4d44794b19a64d6508f48c30c5b2be1a63d93b28622c4b8978fe11e4f95a24c89821c499b62544796a23a0d65a96627ec284644ca9646cb499124627ce308f0b65a43d92511a22c3f89914e2cc919822ba534a495524e36d290c313264860a4227614ea58b31a6186a494d06d4a430d5518257c9185516a6884b8a71d4344909760d1324568991c65082648c9864a44b93511349c9784ca7646c6992114b57c3d8870ea284a50a12f51f0ad2421365b89512533430cd11422ec5e94928e29c6d8ab1271674bc4aaae57d15)
(br 140
(k 9 31 0xb289738d1726e1752924218c439712be2ec5a8ad14e27429cab11225e274569371569a8952264084cd290c65d4af842a3644c4994a1dc4dc2793507e27c5589f94e494a1861abe9d89f84bcc32b248443856a7e529350f625a60852a5225e9284999d45cd11350852941883f0a224c2acc10f61a49102044f9132ea46d6512d4bcb38912e44493f26a24c9287736ca48604d112936c23d1727621c6086084d0c14a49f0c12244f44eca52442e4668972929a8c5ae21823344b8b31751f091a3e0c6a185b9432264f9251175841fcdb0c22ec4b8cd13f314348a54744bc2944991e15a1dc5283f91e27c5a89330c50c55d3529c2be8f92f10e27c5a94b26e948948538be608a094b27e4a42988b1822541dccd56c26e6183f94eac8528950952d48a88714e7186093644c24c454e32ce5e45695f13a254b30b38c522616d2f12f2243d88b15a274af87f0be27c46c9b14e5586196147455c978e30c12ac4b8ad45c55c1dc1e4934bc55c3f19a25c2789698132a4a460a6e45c55c9689b22a2748690a25aa189b84f21a2acb788b2861dd3b04313a1848b8972ca2f89f1431fcb70850ee0ee274b726a2ac669130a74b42f8969b64744fa4a4c84284da7e18caf8a51563041ac2f96610a278b284ea7e3f8608b60a2484524ab25a1ac718930c63489fade1824f860a2e1374b5250e34ec334928ee15625d13059a361b6529a722e2ec4fa3e29252cab859959122b887189326423c38d7116c5643f12544c16642abe16625c719134dc23c2891314a3485b9711664845d8ee11e38d1703ba6e1fc3d8532ac4b4689212825242657113757d6d0d127e1dc5d94314a9d89d9212e246d1f4bcc9)
(br 144
(k 9 23 0x9f8852de51cb926649c12e8da2e0b727c50a4a57c5843da5e11f214a195923a4d45d93324a1ec8913d48c524ab0ba11f4bc4eca191f0b72f42a64b9769289305ea3e14cc797f0f64bc47a364cc23d5f0852ac4f4a19252cc50c97a466488d91f24a8688f95f22e564be935142538648b90c923c5ea2617a16e2f44d93306257c9394713e45c27ce325e17a27d2514348cb911a17a9a861a1a44c7105c8a72f46188726a27c4e8409121ac4795f2a618c998bb2e45399924626ca51562cc2f5130ba144b888d3125684289e864a3e478e30851a64b44394d1669289293623650827a2629c9a8ad156474d10a754ca196118a4ed4b0429269e8428d617a4d8509c610a5985099213e0f8a28938bd4f47f0b314e8685e96e14e25e5995615315624e59abe4584f84f48522e2398f03e2ad870bd48c2f4c7a261c610a8f89f08554c918c3842a962dc3f84f276a18cd91e23e97842a262d86554b29a6bc3d8d124a29c45842b0e10a5e96d28210aac93326a474a29694b4c1)
(k 9 32 0x29257d1d12547c4a94d14e1a4499651fcce98f29655c9d85f14b47c4a88ea5a204469821255249f14923c10a648891562544389314e2349aa2a08f966648e223e5047b09293629c3c97a04b8ab324b28931c62754125a2546288917a4d4608b54bc4bc6883ab6a48c4496513a3145a810e68a828a85392a3345e932294176a08a72366d89d86494326e644629594bc9f85da3a60427e718b225e9e9652dc25e25ca58e312648ca4a8230c5395f1325646d89f322584192a483246b1d416c9f0992044ec5849927a29d2d085564188648db0c9524770992f41ac6096e1923c86499a6052514a5c82dcc14348984c9551725242789f0be29c4d93d30257c46d1729a47c0852e49e92355c899430fe0bd2e52f27617a8f97113d514ae8ab17117a26c8b9410d152cb089da6e474c90b711e5144d11f282a483449791d27642a662763451b49493868a1a24a4dc6d9451a260c7193b23a50c36c648c198629c2f4e347c44c7f047a3e9e8ab13d57c23d5908f23e5152f13725e14e8f93d2beae9820c111755c5e8792e21366d8a51325bd1d28a5745d8610b33246699108960436d410e2584478b925e9fa520532862cc318d34944a95f22a1e4a68ab10e1a48694208a9a22e43093d5043c8691122845b8a517a36cad))))
(br 91
(br 155
(br 116
(k 9 27 0x77365574645895527a2e9532f64a45e94325e28452d3b24e2f68a82f1a713d2cc6c84757b1dd0f1510ba4647f099a32252454d9162564a691e04c8614a4d926a27e1f4bd0bd4742f5511191442f4c10bd0ee9d894a2a0239028e942b0855c5d17b4d4ad08eaf62ece196f0fe674c7997276174a98ab98634c519431810fe2cca88c136525129364928a734cb89411271274a5531814f48b92f0d94646d8bb15613b1b236c3e9170b6d192552c29a47a7e1a6a283643b9a68a82ccd918a2046d83b8b6304558bb0ce2544591710c36445477232504364d328c1b24ed250fa1763b8ac9a6508b09512e25148c93d22a24a50a663761195755955d4f08f14e28c878bd141494608b11a6284a18ad2d44fca78a7a324a41dd5719a49ccf92f2860ee8aa461b21f45d8cd14a104468ad22a324a293d15927a3b82849988b1dd1d0a72a69d88e93d16a22c289530be1f49495128c26494a822ae365350d922a9188b856a2a1fc4594527e474c32862d21769493315a504979232f42845e982b284788d23a2c4a093b08d162264668a31161dc3f92314a1b6ab899982284ac94153c34d2712922e29c11a698ee504a18c34fd0d)
(br 140
(k 8 25 0x14b32a294c090a1dcb8840a4a2ae9184c96a30226ab21923493f21a46c8a89da8a25e304d88ad0c08c12051b4f43884ed5713f38c6087f4d42b22ac328410922cc718610e22ae9e90a4ed1d08b13f0d352c584cd3623629e96f0fe172878a310f36c5952f3421922a5710d31669d90a1863488788f186574918b549436d150d319210a608e29485683245daae1724ecc31b634cca8eea88608c786094352c3055d3362babf90f22ab2894a7e0db50d810c1474214544995c423c710612a23342cc9f98221eb28ad11e2e89fa1a23a1a4528bb1a65aa5a27e46c6096511e4f428c9e9670d64289f82cc2d87b15a22c4b8a314a5bd57214cd1b650c22a4293b2ba978978fe27e71a820fe23c52ca51922828b87114325e9485c9821751f428cc515ab88b28f227ea28a1a3a10216a438b092e2b53514f4ccd9)
(k 9 28 0x9ea5243c9794f172182b090a5d4ae9552361573054d08f604a2862cc090a152a591b24e5148e90f494cc8a526a5442524f48514510a9790f26a4fc4a45996524625434a3a1448b99225e25e518c115112f21e26d4b26622a3f93d24e2952910f4744a53f0a593f25e949525e8a584d9b650c5c92f4b43342aea7a524b4334a294d1945487f0ee5450d01865851d11e574c08b34a4ca9172e2144a790a2e4a28b50b94349a95125aac817b5852924e928648ab1728a8abaf21ecb788b21e25427a8794e14eac88aa5a5444a50d15a1c63ba7614311d26cbd94d14e09b11e96af22e4d4a5248cb791b0fe4bc5694f1c6588a1069ab267cba9671621fc5e494aae2b2718b89292ba4cc9a96f2d24b543115504568a32365541fd610be296a788f0a7b3a59c5684cac25dc50a5e544132b09592ce1323882790245c2082cd4124630c7714d0992cc3baa22b2458479821665842088b366204a993330a48cab0408d64e83b88b65c1329798123a4a4a59c623a23c3c8c9284296ac8a7a520fabd9672de5041dd1524646c1f9531164744547f28c2f4ad0472b223a5a9232ea504a882f94659c9b4942c43145d8d3186478c11291624cc608f21815656723a1623f8a891d166ba81f45f25a46ca3434d9)))
(br 135
(k 9 29 0x2f4ae9711724544294d25e5449289daae9e88f25a24a4b52114b44449c599653262c45c89f26c264ad1251dc4944b52917227ca311d24223c9792d22a2c49313d11654c8d98122251c9f93b2d624a2e9651266482652f28e6c8749652a25dc5c9610ee26cb798b2e223c2ca1d4a713b2043b86919226c479595e4ae89fa3652c182408c92e29e8969595ac908968d94944f52f4644947493b2ca54458890a5236488aaa19329c668bd2aa1dc4e8c9a363246c94d25e8b8c185e9712425848d89fa321214f53b2cc294539190fe4955302cd3d27e5a4bd0cc2f4db0b62762361d22ccbd2ae9e87724c4ec495574541dc9db861d229cd304853d54ca891926c09b494e92ae5088c9291a64786989e93b0ae2f4b594b24ca895729a284a387727e49c9aaca2524849391b1623a43353b27e32447a221352969293b3654f0b2a7a918c313d24a1d20b9484a716a594bd26a2a69692f22a08e8a625c3f8a554d190bd08b14cc908b17a13813c3345354d1118b09b3146493a23226c9ea7e27c4ec4c8b130c2142e52123a134a885c94225a33861a22598322628b30ae4d48e94b25e5942e8b527e298c33642645385e966444c5890a3a4fc6c8b146c4bc9f94512a53c3655925a46c9093d18a294588ab8462424445723c13a4949b1621463a87f18a1d29e8c348d43)
(br 139
(k 8 32 0x27614b2362789f12134cc386b0ee25c932de23a3f95732660ca692525e2425745a945232628b5132674b78a90fa27ac396b0c156c0f8a74fc9391b29a474aa91504f494494264d907d464b28fe28434c4844a956a78cd84aab2868284d30fc24a69895172136648a127c192a78c52ca63c6c87b0d6242b784fa324b9c61a627a9787f1b21369288689b53c17c932963a4c188613d48497864810a609021fc4bcb51522b44a9562341e44a9325543251508525c528b1142156869c652c2ace923c2424fce321a3a49289f29614e4bc471a614e3a55b2de13e4b88f30c5fd33)
(br 159
(k 7 17 0xc338cad9434644d4b51d2316a0899afa54450d5d29a594a2834d116cc9d8d318654d290d938c4856723615652cb2a9a5141c6b0a5a2ca444a29213564b43e88f236918718fe938888a7a9a514649352665055517d4744653d)
(br 151
(k 9 27 0x252232c5874a7a0a6239c329610cc19673769992307768c139430bb27c59c7b05b36cad8970a09595c4d31861a64b490911026a559514cc9e9872d65054f11b4ec4b98b0a0a524d51524237a9684b93e12ea1a325fcab9111564ec5187753c2e82ad5723cbf92108e4b42a426a6630eb59b309750c25c9f0999b25bc5691927a4b4889a630e5749e819aae5bd2949427a4b98612908cab20fab089d1623155d1193a4529452862e54f25a29e675210bd28644535186a589a89ea82564a684caba6749691124e5542fe5dd292b22745c8b7ae29285691930c27c8a8b959c5848c955484304a093d2ba49cb38a11d25345e955242c894356cb316728a65ca185e95a1669e8612fe276238c32661dc2d8bb84fa86a596516a3581f46442e98b28a564d90d94d46097109f13c54828aae93e23c3a9352e216c559922e5250ae9b23045094b2ae65c90a465945a813eaea4a949671590c952c4f5351595041dca50c32e452cab91b24a4b4278fa2ce2cd3b1bd484594ab94b242918ae8471a648c6c93e8c82cc11c9f13a2b46c88f0d911e2e4d324609e364ab3163152505155d182928c51622945c9214a45a8a112659d4f02144717a1ac9f1462cc6289906611ea585b09ea19c60c78a8aae134908b089d444584bd0794ec25cc30beb6e49c619512de514d995714c2853d49408f2aea793d494b889d2fe3a4b7ad60d323ca2a5a099364ad32e2940629b219a888b10fa4b89f0fe24d4f2fe30c68d7724249cc592d32e9496648d7b)
(k 8 22 0x4f93e928c51822b45d87b2962f4266a784c8328963a4992421997a1423a84ea22a7a4a22c4396629a264ab8a714c12eb38d631e998c54354b05e6bc4f870c86a8a598c130e13ea0a9e166ad9361a63369987e16656c9489730c5545652538c48413ccd2ac1365942b9571c644499877156a7ade2ce434515552fe5044398b0c30f2214528a9162284649c61b230cb09213a453c74895162294ac8a12964ccaaa9a33a2ad1514b4a4434a69292226984a5335945655b23c434698bf9c654ca0987038c6497723a34d4b28222c6696b27661d7f2ce598ab31696816c6c89091e928929861b23b823cb313e428929421665e8a728e24a9992914f26674871aca3f82522663e9212965644cca895914a4c93634c4591b2d6a794509b55496a461d22143f9212764b53d))))))
(br 135
(br 83
(k 8 26 0x8d81e43e9c62228f8b92d65e8911122a4485590a93446288f9a65842f4e91352524444f961292564aea5a27a121524bd25221c4995712247cb08c51523a4688d34741c694a6e08f3a4a18850ee15c3d89f1c68a88882e96624c8b8889a615c4f91a0b93449488ea6e3a43d8572642865c44f9c62a42e84f8b3444748a149425259859a22254568749a65291904a93238c719024b46898112e8e94512d3346284293a1325c8928b31c694842a361571c646d1924c2524293b23e495211252345288c9252ce57ca191f2364789b91f18b3444742395538ca188f18a2746688d14ab28a192518224a4c95a23a0b949425d1b484bd129097484b114322e2cd1518b1252867193f1620ae8f892a4e23e9d87197a23e4ec93a528881a24644f13a2868888926eb38bd28cc3)
(br 79
(k 9 33 0x11e49c49d1f2764742b5451114a449489316618b083a84c93a47c8e96618c419292a68c852d1f0ce3345728619c4a9872be5344992f276474968b922a484c312e5845684ba3220ca30b92525e8689621574a4909190675849789736c2d42252513a2e46687d3a422236c971a208c6c867083514318890b622c4985993a54cb58810d123c9185a8aea78598c917a364689231dc59c4bcdb0b13a4619a628a27430d1915208955cc2a5223e6c88f9a22944a4bd25e2c4748631a64385c86b12918ca188913a1325885988e54c2b8810d123c2d8930bd2d4458a19251025ac6691914a3448356c2225e8d129e3243b8a12320f210a9780fa6c8ce2845e8270ea11c4789355c264370fe4844a86492528c18c870c32b41e49d2cc30cb51252e42d45e9111b22145703b9925485691f33453ca194a041a229a81acb34945a94515a4b847d35242254c388f2465149693f16a4bcb11a67184744951138c5e8a11520c347c5295912a2845489929e3444e8b51626c854992584a28770d11925c8c112136c8a8e951c1ac494e304664c2d85e8c63444996b0f650c4594710624a918b126c55d17)
(k 9 32 0x9091b2225996b1021945088929a50c668950fa7185713a0965c88322e2d4244444b503f3242b8950b32744082ea7a4844480d88f932314239152424dcb10852e4519861672868886b24253c448c517210e5888d126284549b224a3b8214b326c25259859a365144893d0b32e4548a1102324bd0c91ec364ad020d1112a11c519862e49e91726e56c358c914226ca787717a2b4a50c9162264498c32362cc888a4ace2222443887b14a2b464a326d8234194949324445843b89327a4849488d19a4dc548a11724e8b10bd2b4b30ae204b59174bc23a1b692890951222948b113a598572d62d43e91714a3348f8813a403a92e2a458895324a6818c7513a4c86d09934447c8c8e91194dcab94a0c62c46891a5985b0d61522b8ad04b88f93223458992594508c1314264b90c520c4088890e48c3d83649910e498b502714b2861929b8a527a2ee948ce15a1f88ca3e26e2383394625e52c5189e06e4a8a18931466055f1191674444e8a30c64389e8d117224c4a97b27e294948ae0529928c88906328c8f851abe2e4a6892a52254970c194d27a9291f49c5888f9292b25ac8892f1a227a929190c64fc44811af648d2114303d1b2599274542d45149293234424cc125a18c2d4950b3274444bd91648cb581fa8615c50ca508729a56818d1127a588265294fce330c3aa4a584468990b606c509652d624a8895729a3a45686498250c4088b0a648c368b918a1ec2b8b51264d818d2f22a444d302644d8409469488fa924bc3a5672c254525064a3e8c828d195942d894926234568a78e9294588a116725e8884954922234c7704d911324508a5152166628b11d22b497085146594528ad142304a68b12ae4a488a5a1294644dd2522256491a2a097324618b1484db0e30d9294589210b61dc508931d254cad94f45c8f)))
(br 139
(k 9 30 0x92a329694726a534b29932824cc6184da4225a5945c9c629e8a896b021825e892a7605aa5e2345c8c123c4187b28e4d44c8412964cc4a9b25584795a25a508928d655423c218932a661c8a8631865d83242ed2514a5545a92918b464c093b16f1224d4428992aeb6896afe6191308338c338bd0f65ad1f12f2c43444d8e30ab25a24cb28b11c647c50a268e8588c30cd5050d0ad2522ac6494f13a2a4484cd0892844993b17229e5e861b2626c58889aa6454939d225e17a71850a262c48688f9d2698558ad16a2e4508bd2421ec19c6492117a3b8a692547ca98929592324845091f14a2c4e307e20c25219292a3e61858ad615a6d86da361563a47193612118a5589b27a5945495f23e2265c8990428d90f2ad953226748b11b62b45091e08f60c8f89312544c9a93b21a4a48e86da324dc8a9760d60bd97752c8a93d276618b124e60c4f86b242ad8ad0f636c5d94f0e934c89a5e4b8464b39373163344a92721a618bb2b223e5e89b11d38c2fe618e314547c938a125a929210c115219c6890d12e57c9b89946c1fc8fad61563d824a52d29236618910c14844a85d0b62a4468a123c46cbe8d12b24dc8c87b0fe0fc4f84c91e494b58bb54c0fe8ca6625a344a5042a9e59c999372326d84c9a6099494204c12b4564b49620fe4fcb591b11e27c5895d2aa53c19a618d331264c8da5223a5089b8a14349389ea6a48430d25061a968f852d654644cd571370d69d86d8c309625caf87b116c186191b11e4cc9f845a524d48309e9192b25544f94722a59c9092726a63c868bfa4a27e9d89fa3e23e499863345094f56c23cab9a354c53c9b3a4a7)
(br 143
(br 79
(k 9 36 0x15753c132214244d923a1a45094352c9692138c5488111e274868cd11214325ea58cd0f22d4af87f1521ec2d9a20889c62cc2f94f1121dd4b1524fc9688f34c316588c11522243d8b549c3344c8bd2b428e55d4b2ce25cb787711262c568a118249c90a4a147495450518fa2945492721a334568c116a344b90668be1dcbb0bb3a48c815c9724a4648e96726a0e2968770fe4fce309751424c8f12920cb314a20428c8c9722a44e8b10993041f55f1291729381f9122ce6884ba8e12e2385b2463a450c3392528e2e49d8bd24e2ccbb3242525183254712e90858a4e464748c122c34c3048313a23c868a51a224c4585b0f64645d8ad1d253860826a49c8930490a52132a0894a9a1324e89528a2b42248f12225c344d9143127484918a517a26455ca712e5c89299229a15a5c90d12a3b8929572427189482952916c479412de254918831a625c4a4264970ee132439c61c6154408a52423346095a888af856d2527650d4b23a51c2463ba1a0ee6983b92e5188889d91d4a4a28ad17265cb389d94521c21d8b13b38c908a30ee8c8438bb040a325388ca1a59c1949708728c514771451124a48f10d51c22494a4e14523cad0ad1411024a5212e4e91510b9484525471214d417c3b93b0d64082ed454b42249d14b44452cd116b4a44b5190ad19a214239c69798629e4844a52514e2e2a38871251d44a54d14d23419ca688726421c908a79d248c44891194224b1081116b28b48e94d429e3296710e30c1f547504484264749723b83589314e57c9a8b12922d44c95a2de21c6189095a6144a527444614484ad4b41dc162a29128e8748a2ace2a24844894e2e497a322861442d44e8a14943e92d0ea44449d290d329c2243b93224e61919434db)
(k 9 28 0x17222454811e259663045696215c1292cc5c9625144a8cd15a59c99058946304b388928a2ed1d111242928498990ae7485e9622445a98b102275111725149692111224c5d8c1129494478ad63c2f4748572942f48890e4644fc225290ba214174e90e92865e82051959446c2e96225228e59c9d9433a51d0359293a50d0c12ce3281889fa1a5951117f11123d8f1112364a4908b11725989e85d4944a48d847a861a6bb9370ada36b3849aae49446d471372cc3055f0c12224384750d26ec79a2132464a19571725184c8891d210e4451924a57cad30c13d29e9297a15cc7947102224568d31262942f8e91a246447af608892515246d292cc1669ea6a3445688128e294449190ae24c8b03a535092524a39a711a15c86840ae25444651d11b1222b5110754842ca9e97a618a11522745944c9723b87b08da22224a393d0b10a329ea1a5214f4653510d55c4a4b5129162628bb0812f454851a3a112265250928ad2a5450852226545a58910e5dca39852e20c23c9490ee252214891760a69391924a9088d9492842864948e9112f42d8409062c45a8908b1252628910ee236314a31112744790d0a32e450d3711126a568518bb1064384a4890815949a91d2222c44885da1a2e4c307f18a0ac3d9190771865198b12916c8689d172296a785e96a1ad83040a52122528b121a1625a894a22474d33a4db))
(k 8 34 0x2ec55ca3ab62244d8a116a34d4b19c548b91110fc9f24214cb587b068a2221c4c91e1a62f821d1138c156868791762a45c88728a51c7f05322255cb5abe0d133492a9e10d4455508899a8d89291b2526d8475292ae4b49d8b929e23c54a7a1864fca7a6a0c34447188913e1ec5d8b929413228461a1a62423d7d0f64541351d0b638c5a9351122a46286694f1b621cc487b4a4698b91113441f96213f3048d860a225e8444618b9494688bd27e57cb295a2ae29e94a6e1b61611125e92515a4f486856a226184f87727a2c4b311114c2f4a129e1eca98c594f4cc16630c9f1b6ab8569930ee4f4d30c327e284459331762cc2987727a4dc8d95711b2f53b0db29e3045f11123ce9)))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, false), (123, false), (121, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2.result
