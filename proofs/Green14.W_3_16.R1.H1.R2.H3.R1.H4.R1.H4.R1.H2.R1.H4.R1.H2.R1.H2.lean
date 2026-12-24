import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2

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
    ClosedState 0 238 (0x2000000000000000000000000c0100104000000000000000000000000001, 0x10d5049008000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000040100104000000000000000000000000001, 0x810d5049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000100204000000000000000000000000001, 0x410dd049000000000000000000000000000) :=
  ⟨(br 105
(br 106
(k 8 21 0x2844289b2d20fa5886105f1b43dd3b26623e6d88911a2b45f49d16a43cbead6264a39351b6132b38a121e50c9989c9660ee0e66da7627629c4d8f31622acb50cb20e5b89d93e5785b46931a4f49a8b52660448896913e9389aa1a09c96560415d6d2bcca82b9662fc12c7f24647c7ba0618d2644f8999034ec9089b15625cbe8b706119e508578793144f48913d0fe5a846a6249cc31350fe1b4888b720e1a41dc618cb40c40d6913d4744dcb331a1692853926643c2c4598614c4264ae8b2434e1)
(br 134
(k 7 22 0x1351623043054f0e24dc59858a761b62c49d1864dcb11362ac2c53516627c4ecb72fa6b89a8c32d45258d05796e5650f152286b48aca4e2fa6684dd7123e4ecc69272d2334878a917426a6b857aaa5645aac20d213658a72292678f7)
(br 141
(k 8 22 0xbf2564ed7129e19670856a0a254628cd0e12cc5a46192357c6d2ca0bf18632c508ad0ba368934745583706d88e92a3699e2e232c3d89315635c9d1324fc40c0db475492ba4e42bc61a62c98b2afa10e2cd050618b12bcb48951665b46d92310e2f898ace0af2544e9ae0664c859cb12625949c849384444384cf2847f12b18613a2bcb115624c1dcbf1032645489c87f17e6546696b27e2ac4c95d312554a4a0e162538b32d420a579312221862cce113a26c384991560be798708f328435ccd09541d33)
(k 9 28 0x5f88396a4844ecb71715a42c45f12133c1ec7b9662c652c91a3e1393850f1212724ecb793d5ecb89c24ccb792312a56424ca12ee54c1534f4e1114584a987d24e4c84cce167449c9f17113d11a708931ae5885a5272665bc4fae61ae8187093d20688854c451522544f859334444b898109396e9e92b17e2c449d532f64cd3b0af2226d84d8af09d9c25b85b9f63343850309b54c5f8235110d2798a98af2c408a24c34871182be8b735d3115d2b28f836d6f5249093a4d42a65b90705aaaa4f44b92b15509d604b717e2aa9d89d9660ee989c22222767099e20641c9594b19e5954f1032769a88398613d1cc619112662cc9d9bf35c35c5f8772a62148f93b474162888ba97f30cc786728e2dcfb06d1661a44396526a186c691d0735f44c839af629c8793316e6d81fca198636c5f8b329e2226686724620eb586d96e0da8786693a2ee30c8891d35c490ad2866044488f9b615a5892b31e4f4b98c9a922144749e96b4ec1fc618b71b68884a8c10fe4fc87131276818264db15e5f8b592b2fa1ac9e9611322fd0f0c316e8385b8af2226b81ccba9393ed4f03496e33ccd06ba6221c4b93d2562fe444b088516a1fcbf21e41c40c6d8ee16e2a47d0bf10e27d393846507721e23a6d8369c2304304a90af13b52d032d61c230cd71ad2061ae3844ca7654cb30c311d36d070d71b63049a8b331640ca99430fe30c4b8fb4c44e4aa9672be59433d1d2465accd15d3717d15e12e304c30cb5a45982c4af2742a48710a20e53cb50cf13530c4d93214f41d050b74ec4cc2a4b10b54444282da0a6b8349894842c6798a794b4acdd92116654c1fd3707f5642bd3d0f319e4d83f8cf15e1e6908cb4fc3ccc32660c26b8508c99e64282d96b4ed1d05b91a1fc5689d29211a5c4f30fa0e45086911d12aac89099e12a28939334ab))))
(br 123
(k 9 28 0x8d9472845f8cd2cabf92b1320fe5592653c8f85093e29c2fcaf0ca272a387091e1ccf309c9c2335230970f33345588da3a47c24e4bd1b2565643590f156484af0e627cc90b319a47c909491924e84acbf434275432763ec24c4747318a12a648ae956132b08bf0a111e59879a1a5b8708af19a1e664a0612240c4ac5996b2bc938e14d456c5591b24640ca18fb3542bc4f42bcab2928e8c90b34d4ac88d8c92da668b6aa62a6a192705096624ce10a10ee2bc8789f12a1f4489355bc2ad3b11b2fc19a7d91e1c2192524cd26a918318a91c24285489ea3a484569352b2b083189307146c6489f17e4b8578fb35427c83135434cf0fb11e206558a90e615e678989660914d4c10cf24c354bf0932743846284e966a989d8bf1aa9185250332448c5f8d50c13ed2705f47f3044a85599e136598c597e1b42ad21276554ab8c94743cd0d39c1dc1062ac4799262caf0ba24cb28a91220af2a51d0e726c53ca39655842a45999e50c32454a3627249d0d17b23a2d4909572869a82a51d1925645a89b2dc0a3ae65f49a95e3b85890656c508ab16a50c5b9aa1213544885d17e29cac8c11662a45891b0911362cc8f88727e55a06334cb)
(br 102
(k 8 24 0x1031032bc8389724e0d25249c9650fe4fcac8ab11b41c5999e19e4787d96e11a1fc9389715e51c478932ca2dcbf0fb43c324478ab0f62dc9c96535c24c474bf0952bc5a8a91ae2dc4f8a496b27e5649c88f0a91665b9567988d86048d0d2244ab0da4dc24cd713e184618ca6186517e1e6a996f0692443cd591421f65384fd5327c524cf21e2be838a48cf35c0b4469922e22b48d9431422d53d09511b2ea9eb6a1f64f4a78a130a236679071e627a3ccab2cabe8b88a199e9b86b8f330a5d4559692b21a4a98b52dd1108d2bc559233164dca991b0c625c8790714e554c916616e7d87b13e192ac8a92924e89e899ade62c5f51d0a21368d9961961661669884e996594ac89509d2dc25c59aa62a64f9e607b2bd371372625385ba0e1268e846cf32a69c83b8b32fc46ccf21e708186a49925f4b293911b35d0d)
(br 96
(br 130
(k 7 20 0x48c9f8af13652c9586d97e53c4b8c30db46c655610d741c36d1d17b11b1fcab2a649c2ac8d9532e24dd330cb10a254a70c311e474a78d727632c2a57b2ae49ca990f13a7382bc7f16e48c4989f1664fc62847a4e5ec7389d15613e4d88d8e60db2bca90af32cfb)
(br 100
(k 7 21 0xa1ab29387937aa498507f2ac5657511d2869087326e13a8682929398d2ea5bcc293365446d1d26e2a8acafa27ab888e9712b240c868955ec156ac91b26e59cb1849d3d2b2c494f2761cc565432faae8908aea4e2f68eb522b22427996e2b24cc4dd215545c4619530c35ec81873236174a18a195f24ec58a996e0e727653afa2368e84e95f2ac30d370b70e657a620db156909272ae4ccc49590db43535)
(k 9 28 0x2ac694c44c4c314f484ab9330af0cb1f45983e94b2ac3311b21c4fcbd8a9074db16f27c2aca70db3ec2aca10720db2bc5087f13e9b82b82e9566189f8af2dc30c348928e82345b8e717e1244fa3a29e32cab9352bc3490321e22811a3f8798db2bc30c9f474d485f0921948190f16e2885491b26e1dc248bf0ca32c4f88d98641c2ad0314e2dc87a761562dc36c2969f95d16648c658ad12e40c9993b1862d4ab4d41a4a7236236a18e616715e19c488a14d4c6836c8d1fc5b8fb15f5f49d8998af16e48c798fb16640c9d98a2d5590cb12e27c174c32922fc5b9360bd95f4cd1d3126b824d3b1425945496b27e32c5b89f1952766ba1a2362ac4385126e4cd5311e2741562762453715e4ac30c774c4a595728615e3cd1b13a2ae0ca6184c46512657854b321714dd7f1bd3ec248d721e2be478de8d22754917116e674c698511e6b4aea1a1314d53d13d54c26255caf2a62cc2be6ba663ec2ac4988f12e618578aa276276989222625b84b8af1f66244ed0328655c8d8a94f435c86a1eca8a48ab1951f44890e1312dc7393553c4f42dd3715654c8d82543e952c88bda9e6146288721a245a910f0db17c9992f29e48c9e84996e4349b15f2f6274d68c52c650cd8989276524d090d5541f443c9b8af186d490d0aa244e493d29e554c8a720db11e11e7dade2629f9070772543189f29e2fc2bccb0db3cc524a18c554c2bc47a062928784d93aac88d8bf26e32c59959136292838fb10e27c5389709226e46c4b98617ea986b96e8e9620c3564738d72c25f44689d1614d527)))
(br 142
(k 0 0 0x0)
(br 90
(k 9 25 0x244064869651424ec6284895643d5915932ca993f0f24dc4e82d2361f62626592320e2066b8738af09b11e4a84796e1b4339070770ce6b9862768689d05595330c5b9e61423cc9893b18a2a51b2c41f65893b19615e79a9e0e74d52704eb0221a48afa2862dc7d84f9e639c2bcc50da1969386285125449cb30d71629a89a9272640ee65a7626a326a484891e4f43153b142264c084dab2162559530599352a648b12127266339915ec3ed430b98634d473137079144b730d110f313d17e8d87995e29c30d0709f19c2568896b39c5bd59058cf325d5309b1e646cc50af4d44990f0b308f07b2c627aafa6e48cac92f1375cc9a83c93e2be6b82f8fe2b68f98629d0307997e26c9a8e726e9f8478c32dc35c7393a7080fe0fa4d99535c95a924e42564e4450b230a3d9611322fc6189f332594369c2088a669e90f2fa4dd5d04e8a710e27cb28ab2926b8e74ec30cfb0e214718611b35c738f3625490c34443697d3229383cc4c8963b8b329e47c3687911229c4b8bf13e3d86bb0e1ae9f8a4a0e1e61e6a59ce1ae55861a5624e7d8714d44343cc88a4e53c35d030634e461871302658b0995171604605894843ec658e72661ae39cab0711f65987da8e9887d8cb2dcd5)
(k 9 29 0x11b05896736cb889f1e65f8a782f9861864d5371354ec4d89b95250c1b4588e7152274598931e620c4d9c22be2aa6489b0f66b83853326a2a4ac848a626a47d95532c2e24bca785fa765556d2d651c4a8991924dc30d5f1521864f4e10ad1962fd3946c624559352769095e0cb13a36cc48b332a3ec498c32bcb19110c32b42bc9b1335642a49096526e4449a8c335c4aac21c2248384c31aa274a78888a79aa658579f62c430ce706a9869d82c4cb10e24c6193735cac942135137484284d52d2384624992ca0fe9e9312c22a4af0ba152329590a923c30c950af2622449d5f4033384b39711ce524999350c328e9b9591562c26a9630e726a4dd4f133324184998951223558d0e70ab59cb107129e5f8be9374ec2c26aa422a4af132629530b109d2fa4bc9888914265a062a45989513127c4c90510e2c44981969793a4c432cd51266d86a89929e564498b118a384bf08f49c354e70db2dc36c6aa561c24cc9093d256524ad94f206314a1a6e0db274b09f62c220c6d99e14932c384ac9892566d93929e3550d2bca9a1e05f862937584a792b43c8d9271661447d995156206988f329233c569050db1052ca659aa04e9b639c798b3126445552641fc878e12365bcab9b53021b4cc8fb2aa49c4c99220617143cd54f42e2ca96d0db60449a4215636c6790d0c9385592bc85))))))),
(br 125
(br 130
(br 99
(k 9 22 0xad2b4428a314ec9891069274196c98392a4122565931ec2be34c3318a6a82489b28e60819e23c9b64c8f99226229e8985527e28c6a95913a3e864c872ae355271270c964ceb064892354609860d213e1fc4e92739c2751111333c4451b0c132c69afa13a15a21c4ccc51923264e8a90ccaf087135272565130aa2444d9111921fc53caf064a3a27d5f1473ac274d509b23e618cc89aaea4fc4e91b49ca109b07f2842b29fa4e0c24e87111d3141b4910b227e285350db34c39ca90ab86657c9389d1461f4489590e22ac628a947c990c5122474958b30c55ec318ad27a2e24f4b48a7a924e44888e8ba5486793724647c7b065a264f4acb1215e46c6d88757c26a8989d0c11cd451132366989193532428e53c7f3ac48d2759c2569889593653c5593502295e548a598a262b68872362669385184da66a39231532720fe33c30a9e1ce4d93712355427d312c22742149399230d130c493a2bc619d62f83ac184c92748e9592ea4c42e8c31a64e46084e8952bc564db0af144144651593142bcba8d30f627c62a6a0c24d44a93223a5685fd2b1825d4ae843a6a2bc9e93909f4c4c48a32a4b7)
(k 8 32 0x13d25630ca887d10e4e4918cf15d27c2a54928646c36c36cc328619ea495d4dc47c4c5371564ccb0a6a15a26a50931152264488d519623c5589f272584a194b13a36c8da8a2564cc4ea76122304b38c510e15a2bd374fc4fc4fa6a1fc508c92c250c5b99e2743d89327632c6196f1b64ccab8999ce52c36cb38e716e24c4e96126a5791b1468984885d9ce44ca596f13a4ec618b726625c39caf2cc2269f8c326c26e95a9e1cea389a85893f2561ed371463548d88f23a28a355592762a4a39231969386a8ab9863145989fa4e32c5b8cf1b653824cc30e60e66793323651c2b8a314e186478a2a7e2365788f85b95e4e88e8619b62dc4383c99e6a8474cf1b62bca793626a444b334c12a4d4a28d309a18c659111425b8b31265841f8ab0e646c4f88f2a6524eb))
(br 136
(k 9 25 0x2ac2bc7329e3242dccd0b75bc334cf0bb15e3cd1b0c319e4d4651312743356711b0fe334630e70cd33d3f11b26c2ec5594e23c1226a8cf10e50c968af11d0b734c98a6e17655898a7e23e4e88f0d326c28c4acbb39c5ed6d2464f8d330c798cf15629c4394f12258c3cccd13755c998632965549f8cb11e9d833c98a5632c69a1e27623619e9d95f13a23537246564558f31aa23a739530cd2dc6184d96a5981e5371aa43caf88516621c6588e98a55c9f8c913b2744a89115639c4d9b60579867394f10f2ec518cb1a65844e91b1aa0db2bd3b19a8184e85b84e9922cd2b15e194c593319651cb796111e48c9a8c32362aceb015ea78d24e84e949334274850db24413a254af92310e1842d2b412a5683899ab28d314f3143345b9860aa9a8368c32d4192669421864c49e8cd5642441c49b0aa34c3d84e8d218cb390f16e33c46c9f89711e27c6989b16e568c510e284d50b51352bc9916d2b234c5d0ba94319c30cb71362b425650853ace9689699a0e74acc09832bca98538c38ce2bd1f12d26a24460caf23e25cc502b54f2bc8f8971369981fd5f0b333c6195318a8d83489913647cd34741fc2dc3f85112a0fe308a49422924c91f51c47cc31352d450d5516628e538bb2ae2bc478913acc7)
(br 142
(br 103
(k 9 26 0x4dcc39761269a8a1ace0ee8f89b8b623e338a296e29c2ec9724215cb794711b52c1cc9f1b60fe06626aa496f2d21fc568e65f42c4db11f2dc4d8cd0c316e47d2b14228a256b4a360e653d210db1362b9a604a8652c4648692ec339810734845b94714e52c24c618bb25c2b8db55c19a27c4c8c34dcb495f23e1ccb38912ae24c4d4bb192564af0f339c2365d97b2ac1a62b8738e636c4995916e2ac919662261569b8909491223d86716e32c13e9bafe16e16ebfa8a0a4aa654a3617d46c5253728a4848984da962a6958b715e34cb31732a69d9ee1a630c30c7918a154308911562dcb195710a46c5d9aa292514ba92126a438992561fc508398990843d86715e3127389aa96d38568a20ba488ab8bb0a229cba8af19a51c5bab20da4acc90c91329e8b69710fe4ac648c52be25669a3612231444c993544ac19c578f75649687b0c646c108b724244c691592362bc398ad2462d23242aca1132184212ae4849ea9e1923553115925a6b49a8d31a72bc90981292705430c511b2a4649434dc25421ce71761ce8991f1313342c86d0fa0e646c971862445387b1591b65785b91b286318b898a4b4550a107d1a4ab87f1aa1844c83096e0e66488d99a12a6285b8992c255ca19750fe1eca90a4a8644ca591b2bc55ca791f22630ce70ecc7)
(k 9 33 0x3243d86d3244d9272925c439c418d212c538d318a6441ac4288e32c3154f09590e7b826cc9144c70258d2254730b72342dd3b13b08739cdb0b71ce2ec7b8ca24c18a739561b6b082dc952c439ca91e61a61962445d8c31824b4c72e2182354b70d54ec5984dcc91ee9085d8c30a754c730b71941366a956192a78b11523122dc658730c731444cc116628a498a712b2ece70c911331c49cc316e15c5d96116224caf0c51ce4ec578b10d32dc499b61ce7993e142354579490e616e4c8ab14718249c4d46a9655d44c8cb15e15e618609a6638930a4abe55ca794b28e4ac324aba6e44cf70354638f757d375c4548304730489862bc25d330c148c2898e0c331c6509f35455c6397628e559ce0e70c92acc736c39c579e63f86687307330c9b8b109f1e6244ab9b61e6538f71571b6578bf93739c36ca99561b66489db1218629c738871562446584f96e2ecab9aa24e34a958bca6a4b4988648a22a6b88619762ae51d2314539c4d4618e762415e95a9210e2b4608a936c51c549561aa51cb4945262324959491a654caf8af53c324cd31d1f09ea4630c324ab16225c524d515e2ce538932ee60cb88f315254d1b))
(br 121
(k 7 37 0x8f94e5a93925a5f4aa8972b650cb796129e4fc6588f1562cc2a29397654c4a86aa4624c4d4b719e16e2cc6996227449c9b0bb4c41769aa2626a4684c4b33241cc4d8ab2366086991b11e4fc5186199ea3834ccf26a548499352bc16e5999a19239c939610ca27c2ec8f484244db)
(br 145
(k 8 21 0x18615a305130ab1fc5193315316e39cbb0f75855925a5bc4d95f3025dc9593327a524a398e0ab1762351353c75875860a3e3dc9f89f19e31ca78aa8db44d3709b9ce31d2713a46c6685644ea5628d131d633c654ba99a23d5131a5b4998a8a762ae3dcb69732a65655514905a55863a862869e8a4866a7a4fc95865a261ee9d8e70e728661895a3ec4867a3609d524598cb2ae5449d91b26e938898612064ec31d591d624c4c89f0a71763ac6d0f226e518ab4d410a3487595156466aca64857d3516e2cc4c82652711b18c9f9532722ac26a4fc5b95630c2a89d32a1651331c2845689b29e4f4a895729258c5891b33c16eac9b628e95893a7640cd5)
(k 9 32 0x264818c51964ccaf89318658c2a4b70ae564244ab16629cab8a30c34c434c2b8c90fe1cc8d4d48789d1820b714e8f86986396647c7b8bb14707f2ac9385d99e57c9d82d48734c59853ca12b257c628ad11a4ec4989f2dc3dc678e616e18e569b689829c9f2ae5c4678b711a324658b31a69885d85099e24c659571b64c4519591472dc21c678ba98e2dc55a3e58c13e8fa760bb31ca70afa3e284659630fe292ba95749c31cb330d35143274d513513134c6388f1822b24c44289d11e43cc92bc1ee1ee2ecaba261a45089315625c2a84f99629c478b33548789b95e30c1b69b8b518225c4c8bb29e3dc8792716621cb70af27440cc90910ab36ccf2365889b0c923e4b45992b0d21923993f26e4f4db2924ac4e8f716a4fc8189355c30c6319e20643836caf13a4ad8913628e5f4ab06d8ab2c495ab222630c4b87354c30d7528a2564b499176136264c713108d4ec9109b0a344c9e85ba766a8959591aa4fc908bb1669382d4450b51b45d8c70b22a490a7227e1cc518638448b115a3688191a578652a62ac4b8a90b12443145796a12265831caf16255c658c333c15c4dd3118e53c559332ec21c5d8af1ee23458a4e1862ed450c706396a4cc49a261125688d16240c62863a4e2dc538679662fe40c599762266d9573553539c758cd))))))
(br 97
(br 129
(br 151
(k 9 27 0x11a5856d0a1354584eb11236c234ad07f5ec2a2284c90c627cac8953cc5549906496d234970f320e6085fa461324886a97612e4dca99451767383c96a19a6384c8d519a0ce2648898e46c3555114e32c4444c97e086468639824d82d4a10af5f44353b1d60923f8bb2c42bc2bc952c23544b8ab16a3ac4c8cd242628d5564a38a113e3cc5393128a54cab818cd51323c8bb14541c918e710d1425885887912461c488ce544514558b11b6758ca8b14b415eb18a5a62155111591d6354b18490af2aca991a15621c4f9231e624c538bb17d2c4c1049111284b09572fa304a298e9a8578d6965254758ab28a664448c91622ec6a86a85796a324588a10e69a8254c50ab32417cb52762c83593512a3243e8891422c446cbb0af584194eb2a65143145a93b1423ac339131662ecab09226c3d09129c5549e84a85a584a299a03c96a5a4758ab2665789b0b129d711550cd1422454b12e1245893b2a65144d8bb4344ac4dcaf13741c2ec7713729c2bcc91362cc4b91339c28a508508da4d45787f0912d4244610b5664184669923544a89931ce1)
(br 143
(k 8 24 0x538998a89774dcdb06daa2a9886ad61b6a28da84931c2bc5f83318e644c38b50639b6af9aa1c216c4346aabe5086385f9aa43451a5632c1c254c518d7354868a718e5d80fd5f1424cc4c96b0d61b6d489b9d615e958cb17c384a990d2c62852d0508c51766a8b52ac31c9b92b1ae5d49c92d1aa34c2e65d8c732e4ace115714eb1a465ac86ae62ecad9572d22c45691b0e615e558950975144d4d72624cc51c868ad20e9688393123c51cb994e0a74d4469632624b5530ab2a65145a8d30925f87582ed35514958a315e5246093130e23cb492d27cf315110d384cd)
(k 9 31 0x3247f2fc3498316251c2fc870f64441dcab07728448c954dc89893028c5f8bb4dd3511a48c9f13736c2229b8d512b384aa96d2a25acb1863abe5782ed2317e479590bf08f17e88913236a9870863a46598ad8aa9494444d4b115748c8da760d3384ac97d1b65445792e2b64d8cb09d8629322543e87b10e11c44463111234a38ab09f3842fc7f1769b88f2b232ca71e62a21422c448c8f089abe3b85aae616ab086a93e7084f91a0fe254db03c93e57cc906d91a60857c4988f384538c113e6989e83f0e14e49b11b0c91a6244bc9631664b460afe57cf30a12fe2544ec9f11b3546489b162888a889b2be34cbf35c3848982969ba6a5ac96863ab6578ab28a26e4789baa211a4d52108f314ac81ac5995e95863c7f27644d570e154c384b6a6626c15a9a92b1225b44988f2b25145589b18a264889332fc4dc958599592da44c43a6a26e9d9a70c70f6b582f97f0fc4d55712b3cc44d450a135c4849b14723c23d531352765fabe0bf4dd2339c384af8c917e36cac999292354b08c71a654c1e4079384a31aa1aa6293e1845a8959a6154608ba8eb2725785d49c95e324e712b0b54ec6d97e15e99a6a1371b69a89f1a658463a5a17e57d2113323c4d84f87312b354b493912b584588ab1352bc515212aa26a9988f25a7982d2c3aa22d49e8d717e3acb6858d374b42fd5d0d55644dd3313555caa8a393754c6389d94723d110ab26e2fc5255f46d07)))
(br 109
(k 9 28 0x8e96e57c182868fe23a319952d221c47d0517b27c568348b134c309530ad23c2c497082a6e2c46b91d2a6468499c20c224c4895310e55cd51362644346a8d7324132568910d61fc2bcc119225c4d92d1262ec7098e09da0a2c45f89d95e1a6888c910e50d1f122304ab89723a276a38a39ae23a319230c74bc65c5f8ad1ae2cc57d2f19250c8d12f2ba26e5f85798e544599c28d93728c6585f2fe24ca292f12e18c639132be4f4958b317e29c17c9d88d2b4a88998c72bc8682dc6393747cbf86327a2bc959761924d89939c47c5d8e73144b41cc29cc70c72ec60a3e26c31c9f12213e4b88f94613e9b8a9af6182a384fa2658c478638e14bc28aa997e10534c518b125a51c8fa362be46c9a88d13213e4892b08f28ca984aa5e1cc28d1f17e9da0e2360d607b4dd1f1062ccb11552642fc492c21123c9512fa14ea28978c21714bc569350d21ac3b87f23e20c4997d12a2eca299217e6284baa612e3992313e0d32b45189f16225c5996e2761f4a989516627c5390517625e708ad24618c4b8d318a2dc8f09913b23c5f94725e2769b85d96225c25cc913e26e27ca341c2362bc9785881698a5f87091e9d96112e1fc28656aa25f44f9220da2365fa1a0992b4318319121cc978bb0c91545b97d0fe1a64789312e27c4887d31ceb)
(br 99
(k 9 29 0xd711f2648f8f623c9685f34e44c4fa0e266258872e209a8a195e70a0e5ec6b95710e3586987b57c12150d074bc24435c8730457cbb070a0e3345d89125e264cf0bb2e24dc4c8cf48c47ca48c928a4bc9186318235caf8cd0fe558479132a63043f860a5e5c48692326c33c6b92352c143584445812d25249c91328a83883a422cc43864ab21a6a992f07d3043f9234ac25a2263054527a9a9572be23c3f8cf0f64444d8592e223aa490d083126304568b3112244be9110fe21d2b0662dca592319c52c4d51d1c223c67850a561a69189b1223345b9571263249788e982a38568608ad0552445d95b04724c4cc8f1a60ee2d8ba8910ce3e8a48f6838a59ae48d050ad033a264ac9699e22464816689b0e2e2568630fa5f4938972662549ba5e0ce5b84acc91fc4b55f051a5a8f81fd1f0b61ec4784ba4e1425b8451132cc288a30951943e8ab13548cc10ad0fe3243093214225a4c9112d451c9593710e264968b32725549e84b0b61ec9090d2922ac2f88f2bce70709420ba8e92715e1fc648d725a47cb888ea924348892325e51d1b05b95f10e5088e92a5c48288294e24c1844a8fe1642b4510ca2ac47c9b92725e4ac4992d16e4c82bd1d08329ca992313e1fc5b85f092164328888d220e829a60b74147d1271765c4b28b70fe2ac578d32244b42851119a4886986311248c598bb24e4b45b85692314e414552fa2443ea6a1222224c96a12b1b4ae87b0b21fc4f89926a25c4a8499661242bc6115629c3e86502f8c22648d8a12a626a1989f24623c9792d0922ec4d55d2d415e308a112e0c4598672dc2244a8692ba4d43287d0c22445512b33446d0d384eb)
(br 89
(k 7 23 0x10d334889532864ac9b8b126a24c5b8a718255c9984ac9997310626c3b85b17e44ce715c434d71560c93cca98a726e32c2bcc146c18497931236524999532b2444499371966a8730a9a4e25e8d89a95a24c2b8a11113344449396e27c4acaf24224e7988d9560b73850d3ac39c2d47348c444cf)
(br 134
(k 8 27 0x57839ce115e32d1f2729792d06350c2e8bf2a64cca88b709da668f89b0e135c47ca30c94d431e54d1f2ecf30a312e29c4d8a10fe54c4794725e32c348c149c4d4898369272c4d301b4c93cc4a8e716a244590509c25f4498c946c12739c6588f2c22fc538da26ca191b1ae3cc2c8508aa184a399e12f39c58d1f2de1769395f15652c5a8c119a2fc9991b48c3846b8978970d626c5184a9ae604a991311e29c308bf19e39c488e13cc8d0578cd07747ce106d2fc334f316a758798799272269d92126e51c9785d1ae48c5a8c11924f8799370c649c978b709139c898c919e1849905aa2623cb089b14e2fc6586d192264a392f0b535cd5)
(k 9 25 0x490ab32420e8f834ca193341c798611220e63c839ac620e608c95142be838a73ac91844c6509733c608a324e16c8f8d71424453711f12e1a628c799ae244679632ac12714e55d3b2662e6a989b95a5d83ccbb25c2d4ab0ab28ce70f30c144c699432463ac518731fc3841dceb24258c9995929655c2b52f24e16a738a728624c484cf1e657a6a0fe47c1dceb2b650c39d5313744c49c3b9ae182798cd077266398af055a6a6789b15c8d8228cf15921c1a6438c10f24bc51ad669433c9392f0f341d1114558c908678d312e4bc828bb4dc25e49caf8cf226285370d32ac608329e658d3512126633c5d06983c8ca839260f333c8f9270ba25c7f1373249184749d95109248d3725a55c1f8931874bc8f8f3142444b713326e484978a32461fc6491b1d63984dc5797652c499530af25c58d5d1060e62dc2b94b47c515330b557c26e5899e10e4d8908912ace74ac5c4aa97d23c3ac23e758e610e698af0c12ac3ccd51961e66785a83cc5d8c549c5389125e6a8ab1ae156609822d4498ad1422344c9112ea4b4518af1aa8383cc2d9aa35c5599e1565bca589711a1fc5b8d714e1768f8cf1a6398cb24612a2ac0f2358890fe25c5d8ab514eb4d4304369922e214547c899273cc65923312224349071ae20e558c908d3ad210cf176554a197530e55c538bf0d720e938b7a3e12c41c6b095524ad94b1561a6609530e69b82ec4487f12651c578b74ac3854519633c91855a2649c33c88a6e1c22443c889182468399926685d8c923c9f))))))
(br 83
(br 153
(k 9 27 0x54c5b9ce4dc196739c20ba8387b16144475832ca94d428c930b323c1c25999220e39c588bb122274608cd1922fc6595611d47c8782ed0510534d070e151c579271ae4bc6498e20e908918878af28e4c48e89b24e638b73542d648c4d9692c22acd69950c751ce125e25c9a8d543431c88a36036af66b84a91b474a989793641c938434772ea29e2fc6a90734ce106b8c626a608d32bc2dc5f89a98a2c4a18cb1ae759e62764444d4d719648c638ab079932758738cb4bc31ccd1352a4265431452c254c9b83d89b88fa5a5585d26a1544d455992246ba8af0af24cc72762967984bcab41c5993f0931e66b8628ab0c90f65d9ce70a0659caf2966a4cf84b2ae54c8f8d52222366b8ab2be1767989f88d12298879a0a58c40c57a764dc2bce7047a069182ed7120a3cd1d08d97e58ca189318a15e639a60f32ecb709a9c223e8e95920a13a888b11372ae9189ba3624646c9ba8e222a189baa635c5b8b33ac35ca18f326cdb)
(br 167
(k 9 23 0x13b39c55873a0a3246a869a1a23e4154310f23e75875a22196978cf0a98489aa15d350d32ac4e8a31363ac478cf8eb28e8689aa962765785d8c67982eab21a4588c93cc978b72a64447594321e434434e120a4fc67a4e04a9a655c9d8398ab13e758e715e3dd350b74fc978cf0d34850704a9c20d54d4f30eb4342a65d9ce4844350f13715649c2a90d19a34c82a7e918548d720a33c8896727e41c75a361a6236759712b238434c930ab48c54d1f27e23a9388e9ee24651826ce127c354bb1ae1768785599624e1563852323628c4786324247467a8e24633cc910d4bcc702bd0d26e26cc90af2fca9888a6227c8d88f8a391f2865acb095e1928d91109b54c478648e72ecf30c932c4ec4ed1b48c46cd306495e2748695313e314918e72645c4c7135136324ab0c91ae31d4507996232c6b9d6286668a98a9a4626e73883956584a293912347c214b0a5a1ce14539cc5196978628990c54dc2ecc913b2bc5a8b222239c8389523e4bc9f0e71ae32cb094516251c9b8b55744c44f8c924c19a2e9521763350d06295632c64a6a28e2229b8264c911127c9a87d0aa25d2f13541c3251f12f17447c9315343c51d7d12f48cc738503)
(br 195
(br 109
(k 8 24 0x23a23e26c444c71242ec8ea7618e9f9470d34dc31c5f13b46c2ed512c62364384da4618e6b86995e1ae13e638af2b208935cc91324449d92f0c741c2ed5113f2ac5686496215e698639362fd030870a19ae63881a3e2b49a8d32a627caf8cf17eb388396e41c5f24223e8e88312650cc990d13a23c8291b1e6236be88f87091b314569351521f44984896248441d034ec17e8f95e27a18e4f8c548c4dc26e46a3e444498af2ca27d5110d26e234a993d1622fc8890528a4ec8d87f2862bd670bb35c26e838d72ae444b71667583251d13b2bce7)
(k 9 30 0x27c3dcb73853b0d54d44d4910b32343dc990c12c4648af0b34bc43cd718e0919c231cb1a1e4bc439961ee4d891a8e1962a65d90d28a1ae4193112e2bc4d9ce1763546392113615ca18cb47435c638632a64bc9891d26e49c9aa0a1ce4ec4f94317e54c9391d09f47c979354445247b92f23e2fc9a95312e498598cb15339c498c713628e698d61a625e9189da3e26c2f87f11e25e908bf0ce2dc6590522251c4b93f21a55839cf70f72465593f13b2cc66854cf738427d270e14dc8890552c27639c9789119a4450f1361a6919371ae31c478972962accf0638b5a6a4444e9c247c33d49057334b192115e1aa58c6397626d070a4a3a4fc8287319658c4689916251c439272764446b8679522cd1b11103ba3e3dc2dc9f1532c446883b2e49c2a50d4d44448696616e24c59a0a21a87882a3626e0fe47c4d50d162234e148c1562dc9389f4d43855347449c9b90f23e31c9190d524909d628617639c6b8cb1a64f82ad3547c47d2316649c8d83999e2bc4787082ed451c22bcbea7623c9386ba3663c598b724623a909522424e821cd3142324909aa0758ee8f870a5e1eea182b95e2dc67a1a7988888889b1762fcf313a2366488695e0e74c5590f31ae4988f90e21a9a9610d74dc6386b89e9624449795948c39cab13215617e8f9d61ee668658af0bb35c64864a1a5f49c93126a26a8f8978ab4dc334eb0530ee2249c93d0be48c3191f04493e4f53513223c5790f31c4fc18d0f17347c18cc717421e5d8ab11e4bc4d8f31d64fd530d725e4f53b0ab0ab4bd070d70f350cb38ab23e4ec930c51ae41ce738503))
(br 181
(k 9 30 0x32ce710e24c6089da0a3143188292a2464f8af19a54ca188690534c276868af1ae2c4a49d621a21a739aa09d9c22645a8c123e26c4693516286a4e13e35475a221aa90843c9b9452724f49a83da4e708a32a62bc6093f14713e698570c64bcc704d8e139c3692124e18ca98c72862bcc9063a3e54c8695611e24e4f870ac20fca187f1ae31c5792f27e5981a69193b43c658888c74dc28cd723e4f49a92f1562cccf0c70a924c519431aa4fca99b61d647436cd310e20a5496316a304668b325e20a6b86399e4346489b2462c493a362462745591f0a8a3e86893a86286a39490b346c2dd531571d646cdb12115e698af93d2a64c4a594715e4ece719e7989791f04b1ae558b32e66486497634c3b92711f26a7589b48ccf86393e27e9d854ce11ac2ce7089f2dc4fc9a9622e64ed4915a156ae834c1dcbb31c9395d15d4ecd50c746c35491a4209b15456811a7652ce711f32c23e9197313e4dc4c8b116e50c909490c73ac9a99f2ba32c9d9270d62b48d9521ae8688e92126a35ca189a9aa32c869e67b8324d721e3ac4386b92f1ee27c488eb21e5149d1ce4d4ac898aa658434c46a1a1d64c8b898e1ce31cab0c923631cb092f1562b52319a12f09d32d0f12f2bc6b93b262262be94526a27234c968f70cb43c6b86da865d4c71233cc314e707b1592251f09e98e3dc7395613a0aa18ea39122a4588b34342744bcc72463dc879631661b65788f9e64ec59ce71dce140c0c734ce116e23c5791f24e4ec4f8639764b42acf309f16234cc10d3484484c925e0bb3cce70d32fa55cb190f28e4ec2b89d11e3045d92125a4bc31ceb40c0ba818c933454c799aa156484bd8911365244f8cd276678678ab46c4dc708ab12d2742ed032b21c248875aa258c4bc8f12d23a9d88ea361525885d9aa1a6678c936d07)
(br 188
(br 131
(k 7 18 0xd34dca91a61ce708e61b43cd2108531c4e875ab22a6888698c733c6a84dcd32765596315f25e26ca59434fc27cc90a912f1ce9a91f11f3ac90a0619224d1b09909d34c474bb10313a548a315a1c20928897d31c2226299e2763845d96e1c26485b8c925a4788e93f2723251b13b354db)
(br 95
(k 8 34 0x2a47ba7e1c2638738a936c799210e14342d5350cd2742a5050cd40c11a3090d3246083a1232a4db10a8d8e126a18c738678e62dc638930ee4848683115640c8895907a1841ce4c93a1326a8490aa09211a3099211a6686a96a3042a4638db1d61e48184c87a0c4910a44fc9c90f1234d4978799b639c818b899a4841522e85510a274608b513b35466a1a10a3ac828919b634c9a8af1924b448ce720619a88a6e27e1aa2d4e10f351436ceb22249c879812ba3342652d2722e28e8708b539c9090347c350db1ee46c324f319e3345b9050922ac428e71052741928d91a354ad)
(k 9 22 0x1c255c978f31264b418e88a4e0c736caf19e304ac8d519a26e8e86da360db152708ab1762dc9691119e222668d51826b83dd2f2462acbb8c727e0930a50f1d640c6d91b13e33ccb33c7087ba5e4fc638a48cf48c385030c74b49093915d4149a84b55512646c48d3928a5648e92113f4d56112f1ee6a83dd3b1b61c28193520a474678eb0a9a4e40c758af3cd430eb12f3dcab0c91c23dc8e8ab1a64ec3850f20a1b6758c992f4d44ed2719e9b87584e8c936c57cc7152574968638eb4d431d2711a4851f5cc23a6786d9d6192668b70c949c474f70f73cc27c8e869a1e3dc36ceb2068f86d9aa5686d85d8a919618c599232aa2bc9b9031b623c5321a738638639ae1ae6d95d23627ea489ca0a4b4ac8cd1d62928e881a8a54c31c87870a463ac5b95d25a3548d8f750c4fc5c479a5e36c8291d2a65257f0c749c48c3ca4214935c7589927246ca99594349b1270f31927b8eb0f35fcb68a9a7613f24e4ecf752440c75ace1e68289789d8c948d0f2361ee43cd517f2dc32ccf16736c27e4746d903182b997f2964b45593539c48c59ce119e3549a8f71ce1d67989daba1ac8d89b43431c9193b0f7276699272962768791123618e6d8919d621e828b710f33c17340ca99c24ec5194b1b62b4e74dc176708c70c7474a591b0bb3ac414799a60af5ccb50c733c2bca90c99c29f8c10549c2668708f349c3ac5591a2dce13265d436caf20655c9f8c118e33c48d0f25a52c3cd270e133436c799d627682879a221aa8db0a1c22a46794b16a36ce747c77)))
(k 9 25 0x1e41f481a6a2224f84394213e4bca913524ce113120e4f46091f15e2a46b9ce5242a43b8892c42ac758f34ec3cd1b15326a564a88ad2922a48d92727627cb2821ce139d230b31c2444d50514344442a4e11aa5b921010e6a88f13a26cf321e31c86a4e22298898a0617640c5889916e33c6990528e41c439b613723e3545b8a919243c46a62414a392120e3dc439ce2222e28d86da762dc4ed0f0f357c51c8919e4dc1128fa0a58439c79a6a1e631c9aa4e26a7b9ae16231c8392d2a6222b290318120eac90f16e11e939370b318e1669b8b74142ec818f71e647d3524275888a063e9a62ec4dcb713735c18a7b9ce1a66a89dade9a8839e64142d54713526e3f8cb1073ac51c6d89b9ce28c639571d62a45b96f1e69686386993e5f89f91e33c196819a916e2fc838a91d628a9f96126e4150f13f1e61aa9a87598e1fc5f8c928e35c4fccb19e43d27096a763cca8a1a70aba2222dcb894921a4848d8892766691d))))))
(br 90
(br 112
(br 129
(k 9 27 0x23cb11464d4d708f1142c46b0914bc18c8307d1ae4f85f40e9aa2449b05d93e2c8489260f63082c93311e106489560f62ec4f8910fe3dcb309a91b27e4b4a39330e6274d725e1b4438b12845149b95225e4c89509913e0f65989a92220c3c87391e51c2ac7f1466289e8b0a6a4e45189341c1646b8c50bb27d1f1371aa514a994725e2644989f18a8787998b2b24ac358951365f45988f2c246c4c8870b324c254ab2bc1f450891152254ac8ada461cc9b8a322251c6151f21e41ccd0b1156174889232a612d2ed0f16675824c3e85d0da25c308992620f6558bfa720be968494d423c9d12d15e2ba594ac9570a223c4a88a554575310621069a9074442c814296a6a548c487b9422ac1847b93d264968910bb15654850a6a978c497127a334478a1136444ae888a628d84189f35c29e968979ee4ac8f9372ae2ac8d9391ae6546a8a7a6a26aaca46638888969371aa31c9e8615745786b0520d60fe888f727e53c6ad3b0c743cbfa8e07d0fe2543989b18e4fa62286a981ecf724c4446b89f1aa478a987b2f22cc9b93f32a53d2309b11e5585d84fa222ac31d231662467b84aa6a0f627cd704ea625887e2461626ba3626a24c4d54741c2be4992313127d1f07f2464b45d85da6a12a6b89c95e5643186b93e4ec27d113ccd3)
(br 99
(k 8 26 0x2ba1ea8e39c1889112a56ca28a1a624e49b8838e74cc41cab13d46c9f97116628e8f85915244c44cf707b9a647c284969ce1a610849ae608a838ae9535e42c247d134dc44d4311f1ec34d331072bc5f8438579569f88996612d2cd2709683b3dc9f97604a9561341f86b0c61b4612a61cc3149117e1224f8b305f1f42489711f2a4eb4d444c9595b2963dca2939266878a591335c2f2758afab210eb987304da26738739aa25644cab1132d6838a189b2e639d1127e1ce998839531ec4fc8396e09939c7ba1e2e64451b0bb2666ba5e2b621e56c9f8bf26ea98699ee0e6978831892cc2cd7323e1368984acb32aa4fc9684b39c24c21ceb16e5d89a9aa2e63ac979112ac07e7b854a5a2ac624d3136312878f621e1ee5587b35c3ac4e52d46d23)
(k 9 30 0x930772bc1cc872c225c514f31360e6518e70f3334165185d70b23cc668a310a39c4888faa655855aba13b0f34d4b718a25c2b8559ce26d3f13f18d39d2f0438832dcbb8f70fe164b083125e1cc3d9451422c4d717d08a4e89b8d74444791b09aa4e2fc4d5733543588712a16ea288f13a8f89b09a9e69787706d1322741513f51c259110d329e51c3594b28626c9c92f1ce44d0f02f24c18a5b8bf41c34c444f335c0fa6a9460fa12cab0d30e67583dc4ea7609302a9a88525e1f44b8310b279913244a39a652c9694f27e1fc8883549d43c398ab1363cc8f92f20e1ac7385b8913143146a9761222accd04c90e28e6a97e2764d5a51874e421e4e9a54c52b0898699769a8af13139c9f8cd0d64bc6288f0a335c2ecbf28643c889074dc9f0d719a51d230b78bb10a8989aa4622625c8fa5e49c2ecbf12343c508932fa2463cc9394323e44c49aa627e24e4d4d32fa6554508faf24ecab89b19a8381cd530f624cbe9130bf514e71570d347ceb07d0951dc4b83ac772fc5090f20e21427e9a9ce2269788f2723353702b89f4dc21cf715624c3dd1f3121ee988a295343c2fd2f0bf41c264e74ac27279a365481e643a5e2543f8cd14234c23c9f1372bc2bc9d12b1cc54d1309f35c15b3dc6ba5a2bc7b0d70c26a88895617e4981ecd513a1aa4f89311e1aa8984b86a90e3986a9ae0f64ccab39cb3)))
(br 106
(k 9 26 0xe724693873a6a26a6997121e3cc9d8188998f22dc308a134a6f4af03e9124e4a487935c48d8116d0771f5790991c42bd370898ee2c8ac8b106435c9a87b92648891b2a26a47c5787b9791e651c9ca261229189b0bb4bc2ed07222256878498bb1072bc4d9112467386989b2fc44c9a8919353cc889ae4f82927992325e5849c9351f4a28611429084384d9261ec4f87997e15e659231131cc9b893a1e09b39cbb0af1fc888a29ae2762648885a1ae8d82bd0f34cb31351a64186110a2244e8990bb1960d4a187f21c519951268988f0d33cc34d3b0712cc4b90f0489e65f848aa60932262cc5da6a7389589093d4bc9b13b4449188883d8e70b321c1ec9f4d448c9b23613ea181ec9711e46c5183d89f26d4709108327c5188f1662748da766ba0605d8f72449f13651ca18d707393e8992f16e222699331961848da6209629e47c819135642e8b70b2226508c08420e43089a84ad3520657c916242845bae21355648912f5143dc899ae2be1ae55a460e21965798124657c4d93225e25e81a361ae48d0f073a4644c564af236938d089924e26c9094541c27c4e8932e24c40c29a93226cd30b0a6a2b2a48698ab4c45091b444c7)
(k 9 25 0x18c35d0316e23c4992b15e26c244a397e3144c48f90f13221ccb2c463818a9897126628c43962a985f4d726a918a496d49c40c989811354acbc9513125f4919370493044a88f13a4349087b13631d1316609f2a6435131492a2938939762269a8c1262262818628c12bc54c9192731d592fa58475a065bc8d8519510fe34d0d15613e2c87b8c118a4a82c52b2dc4ec9795213d40c51d3b35c4ec51c5fc9daca434b10c2244d693d4fc063524368ab2c42c49535a1ae8684516e2887587b91f122acaa61ee1466b8b712a27c9f9d73822449e9ad32a1852309f0d70a11ccb11360b44885fcd758c35c7592a21cbc8ba17e34c65a6a0b7314658c10c289828a959629392108f1ce49c8d92f2ccf319a0b73ac9a89b1ce24e798589372bc34cab11e24e26a758e72921dc69a0e15627c479ae46c4dc8d88d8bb35c979592c226e738b093254c3cceb04c98a55a060930a2244f326e1c44a99a1ae4bc3b996131043976938b713a7389919a1d6c098e08f1262ace712735c628d31d6264578cd2cd11)))
(br 153
(br 41
(br 109
(k 8 28 0x47ceb18231c5487d0c644c7f15a2ec4794711135c35c8991a0ee31c8d92615e658a30c71ae2269795626c28c4d88f48c304798eb23e28c47cc702f44c47c690f61ae44ce70d723c490638929588f87398e54c354d72222cc4d92b0b1384799231352fc51ceb08f9ae978be0c726ac984d8495cc8d91d20a3cca5a8611e2344c4758af1c22fa6e3522ee639a61352e6514d735a1523ad2f0d74fc6a95308d1562ec6a95339c3048996f2623543397b1c224c5197351c27e8f91b2ae28cc519715e818d34ec5bc31d1113123e6a8598a9514525390d75844ec9906911124c23e638f6234e10aa9c2869530931492bd2b0a9a229ba1e15e21e708b326a4745f8d51ae4bcab88f9ce51ca990d2c255491887a6e28e20a51c57b0a5844e863a5e4ec514a3a6212f584bdaaa8988992d11347d4312f0bf55c9593509d3cc9d9113acb7)
(k 9 26 0x384648d30f34d43ac4d4af19a26c8985b9353849b92a23c3842c53b25e44cd70d732c0ee3850d1640bb434758cd18a2b4f31b42dd1d0a30ab12d15e19a4751f26e5b8a30ba324950da1925d89319695847c1dcd727e2b4939e691897870a46878334b715628c4bcbb21e8889c9aa1562bce70c90f32547393532a9088f92323a1624fc9a8514eb0fa2e95321a23c23cbb136244f30a496224d1b0abae2898a9a0e26a2c418c2c44b8ae23c3d9a617e628629262343ccc126e1372bc4787d39c39c5d91b27e276698ba8285f8f325e5c4519132c225c5e45f9712dc498e713f32c990cb43c49c8f8d733447c86875a4e23e698d70a3a1a8995d14524e44d2b15d43c4ad370bf46c335071231713349ea7e1352fd530bf27e739c25488792b132384698b10ae4d4668b72461a64e90d12f17e23c3991d26e35c968af3ac5591b2cc2766b8c516647c978c117e29683a762b46589b352254a29470922766a4eb0bf2a42a4a113f3043856108d334889e61922cc6aa462ee162839471aa3845192354c1c249a1e4dc43c888669e61768393716648c7b0839c24dc354d727e0af69c6ba7615e479310c944c35ca913f514a992d18273a061ae09b57c1741064d8c68891d12f50c48d830954d46a897a0a1d6939921233ac499322468d851d0324e46ca192b26e2fc1ec64a5e2cc9f9c207b4bd0709325e3548292732c4151308d91f26e284eb25e14b1469aa2633446c8f94754c5992b15348c47ca992b474574cb2ac2848990721e6989584d496aee8395f1462cc4793f22612141cd511143c222878eb32c444cd0af27e97897aa61a64bc5188316656c34ccb48c54c87a3e304b708f9c21265792d222354384c917e2b42e95f0b718c32c990b71ec2bc878912cc17e70a7e09aa9e8993928a4449893d28e57c9b92b2a65249f8bf2422ccab11125a43cbb39cc7))
(br 48
(k 9 32 0x2ad3523e49c428b7082af2638a10eb604658bcb5a0b73cd1d13514f34c658f33544150f0579227389aa060ab15e82847ceb36c5090f1cea4897850a0e34c8790d2062ccb093615a35424c6a88f2ae4bc2644993515615e4e8c536c508a989ca5e8385096e63834d1d25e4ec908eb32c43cb309d35c6ac4e88795e48c98887a0a4ec938cb11a35ce71351d67990d04d4af3546ba0634846c18a55ace53ca49d654c478ab97e49c2488da462dc6a8cb0af39c838f30c71aa54c9b9552d2604a2a0618e4849b0eb4ec5149d21e1325b4838890c726cb194523e2849d90f24e1aa8991d14632c79a0a20636d0d32418e6499a2bc9f94527a574aa92b28e6396909d36c8d9811354144d5130c93cc41cbf2762dc468ca95510551462857a6a4b4eb05598e2ba9a9231e635c5f9ce20a57431d3521a35cd50e712f3accb0bf0d54d44694632a32c9d8829b68788287398e9889f8db1261144a854aa613a254c71324dc6a8cb17e234869a627a44c5f92b2cc4bccd075a622565b93f30218ea28e72ea2d2969550f323ea98798db6444fc639ad5e431d3511335d1d38416e16e5792310f384db2b64bc6b8951564b48e86d8e123a59863898aa65dc8e93d25e25e969d61ae09d3ac7098e6684bd3d41c41c5ac9f98e9a84d52721e48c559ce0c534c4a9e62d651c2bce72be28e2ad3511e18e9789b8e11924693b1ad17e57c2293554c36cbbac213b4d4d540d11)
(br 102
(k 5 16 0x54b42444ca9070fe564989450da5249088f15e254468d7)
(br 76
(k 9 33 0x40d2f1b6878ab12a574ad95f2564449698127a2cc899c223c9b90529e54c40ce72365142bc39d4515a4acbb97527e35428a3b9b64f4a492d23e2260be70a361cea989793614940d111134d44bc9a885224c709698e4d44889b0f22c44790f16e628236639c25f84148195626c40d5317e51ca491b2228383f8819562c45b8bf0f2918384cb3cc0e140caf4ec226444919352c226cc749c43c5b9130a4a0a549072a61672a46da6a1529185489a95e7982a561292938a10af2542dc658ad24e4d4508951a419670a2218e43c919271426a870966063a1e7093669848d3f25626c9a9532c249c9d85b9e646c1666995e8e8468ad0af055b02639030bf57ca189b0c734c330c74ac9390703d92f2745f1990da508478af2540cd3504793a4886d8f217e9d857996122868604bf26a4dc869621b631cc50e12064acd390d1a632c5089324e31cb3155276414918c50ab524414f31620f231d3514533a8e8579352766995225e382109590db5145091123a4b41e8892dceb)
(k 9 29 0x2bc931351d634cdb21a21a658584db2424348f02686913a6088f35c4149706095e638414db26c1824d48d2a418e548ba0af2345d8c72842742bc2ed3b40c2e8d30c61ae6d8a11361444688921a6a8518878cb36c6a89b1e63ac698d720e254e107391d31439c83952224468819963844884fca79761c44d907292484288691d62548888f35c314d50e128432a54c448592ba2542e93112f47411535384474c5070a6ab887112325e39c899351364750509d1c2ac82f8712441a4b495e28c2889192f1c24d4a98970e636c124c50a12bc0eca30b217cd531c47c9789b0b99b68991b2062ec698c726e41c47923304ab09334c7093712254c9189bb4247435d352b21b68888313632cbb0d31ae798a3a0a0b99b65d9aa23e9581ec772544d5270bb0cb40ca990d1aa4785798a15e32c629d61a64d46aa0e1e6514af91d1a64ac9392d27221e9895926a41cc11350af11e48cc114711244c919b6314515032222469b9530bb2066a84aa4e41428ce139c3546d85788a24c2bd0714626c7590f1c21c21d6b89491ce51c888951e626a445030f334c9b9ae1aa4dd1d20a3696227639c959371a6444514f325a48c9c8574b09114b44b8a32b24e4e10db4142c48d0c147448c58a6a0e1434a10db32c2544149d3144bc9aa4219626cd504504509d3845793123a0831463ac4d942249211543d82d0452ac0c424ca11366a8db0822623482a8e12241a4c515f3042898e26a2e2589392d223e6d9230d341434ccb15758441507069a0a8789c91d31c1629a91d2ae4eca984492b39c9183f9e641c9c9c21b634c4d4af1e635ceb2a4b7)))))
(br 76
(br 181
(br 117
(k 7 16 0x81a3e2a49b9032bc5089b2a6978b118a19234c9b94915e838ad0d32dc4dc628c919613e8fa6a19234cf724e0b73146989f196524b314512d48c1b430a6a2e618d492fe24647d110e128a5845b93522444c6989d2366d89a91d15e8285f49d2ca4745853510352c595870c93dc5091b0c54b52f13525e2455909195d27464a4e6389a8f30792dd0d)
(k 9 37 0x81a5e6591323e284568d51622dcc295d1524f44a90d2922c2969072a64141aa879ce33c36d370af4d44d94523a22651c5e4568a129e41c7398128e9685e481a6a4f4ac9491aa52c206a59c2226739812bc25a70a1e15a32c6da2221e44c9b12b1b69f86588389344ca9a3a09d4bc8285491336c67935514c707393f31d270e72264dc4d888a4e28444d1d26a414a995114627c5b8cf1b659810c5249d31c5489b0e749c17ccf0e74745884e96e58c3c9510c743cc506a90327e5944a95d2de5149694921a49d0f4ec1c2524a780fa7e1ce2cc5591f1aa4e81f9366389694943c40cad13744c07ccf2c65443c93b20a9187093d2924b49b889a3a226508731064444749b15a4ec8f8cf2462cc5895124e28d1b0b71530cf2ac3b91f28c9393f13646c4ac6495e524658a491e5146a89187089f8cf2cc6249aa261f94f28a5246a88995a23a4d89e949192b9859a5e25e5783b91351c5955d0b314648c4795d29233c4bcaf2268d85799663897a1a0ab4d42cca12462b4549672a24ec58a060b30b348cc72742b29592d17316654c56b021e49e863a962445642a53d1aa2552308957448d4908ea265193b0e127a4e89da1a2b29395111328e5784bcc7226819ce7b83f88f11f40c6a907057a066491b12a1526786787b9665184d8a916e48d0d1b67983c91d09d2dc474a907990e23d3b0d50c748c8289544c1cc6a96640c19e43d3b1664fcdb14724e33cc399f2c62cca893d2be524958a127e40c9b88996e43c9d95525a46c49d1131a16e8e89d8cb3ccaf1351622744185190f2465dd3b1366243588f10f36c9f9530c74144dcaf13551c2751123a18e6a8679662268d89aa0615216681830a5a26c35896a1e5445088e90a5ccf70f73cc2dc588cf11e46c8e90321e44507384d3))
(br 167
(k 9 27 0x26a1527b97d0f751c4989a9aa48c4b83e8cb15a23c4f8970d32bc9189b18a5b9370708b734c47cd50cb3cca9a262568692f0bf46c34c8d8970b255c4ac7991b28a548698c211b26e578da17c5650d05489b2769589f0be5187097e246c0889a3e32c4787b8cb1e61a65b9232369f8b993f244cf22217e648919052923248890d43c5fa6a1cc588b29e646c4e9232a61a45083ccbf5249695118a18a4a855ab213ec095511e26a56458a1a17e2bc4d8630c2314498f316e2acc9031a1e4bc338971262dcc091f1365548d88f444eb0f313e0a134ccf15a23cac89d20a444878b11926048d8d511b525070a89ee3544a94927e2fc6591124627ce70bf1d62e625e6a97d0e146c6999625e51c699ee4fca993b12a1d66289d9461d69b88fa4643c3ac1dce11e68886aa2616256851ccb21e54823e649d68385f8e1156314e740c28c33d812be09d384215050a21c22c91d1233543885d12a1983849d6a44f430257866be83d8a30e148c388732262f85187095e8783698112a4d89591d50c27c5791b49c575350e11d64d48e84531460439c692b444c519030ba4444790712732c7584e95609b1fcad1072366789aa1a314910444e11148296e0519ee41c4f9c228eaa87ba5e5147381fc429c2bc93d2921ee41c738972fa8e8a3a1e1ce8295228a4141fc678ab12e23c438d30e628c9a8ad1121f44a871246174498b7664a10af0f733c2f8e124e4bc4d8bf23e4ac6586a91b19251d5d0bca0a7582852f23c285230eb44435470a0623a738979732362bc82aaa26e246aab022228789192720e40c0eceb21e6054919917d6053d184c7)
(br 174
(k 9 30 0x8fac25c4ac8ad13a638a30db0b34d4d52be54c4d53b23618e2dc9da0e0f27b8a29e616e7381f4d354432ca392220a4da26554a493d0638f31464ecab90f2be654c089b1ce89a5a32488873865a2641c5b93b0cf22617c8f8911ce0e46490716e4f91b0ad3cc2a6599ee16e16e698fa16e5490d49c60c3dd3b0b747c4eca18cf43ca495527a4dc4d52d2ee18e36ca88790cf3cc4e8d354c2b491236276414e71924447313517131c598e717e3247991140c2ac12663a6a23c888b31072fc46ccf1032844b4b72aa25a8795124e4ec3c82fd1b20e43c4ed2b13b4d45452d13b2842cd0310f17e2ac3693523640d1134c31c8792717132c898792a241c9d9ce11b34c939e617e17e54959126254184b713a3144acb320614640cc91272064b8818a91566391b3dce101fc9a9b65f8e110726a638888da244658c50631814dcb30ab08418e22aaa11143cb110f26e4785889aa223252709693a23c559712ca5149b8a1162564658c519213a6389714643418d352dc2dd130bf2228d8384d32265486989393a2442c23197e13ea489baa21cc558a4a3616e46c34c5197e2a50709b98eaa86d8c92c251c629552a22dc9ba1e0b749c8f4142fcc089d8c27b828cdb1a62a4564c518e4d49b8ab0424b489a3e1923145f85b8ca4b45593511f23c2dd2722623e658b321a46c51418c9d21a166c088f2267b9553cceb)
(br 117
(k 8 23 0x5997e2ac878b72a45249a93725a6989f05ba6a314e12b2444508114613245248888f1fc27c5495e12a1e8348a921423c910628b3514cb0978bf2cc4f865246244698a91b44bc7994322641c8f93725a48c648cb274514514b72e255ca988518a2224992311e274514c93022e6aa92d10552426a709231b44d4912b26385452f28a4d45486b26e1c26297310f48c444bf25a2b5030aa9c223e2de9a9832a24b4610bf15e4d43297b1ac11a3849d27c2fc9b9a60792a48f8a31a646c7f0d31463988391f1a628c9309b18e4bc5198a2a2324c09492865545553722617e4d8549a628d2312f2cc34c63857952274ac96e1a626e649112464b50f36c24e9a88526e46caa9232b2544a48db1364b50d)
(k 9 32 0x1074fc578ab2b62fca5a5e57cba8792c632c3145f8ba98e8188197d12641d5506928a47c5f97127436c57879152738aa863a6a254508b756444d5115a09a9b6639592aa828828e146c36ca329221e9380ab3849d23640cc098e544a4aa626a96841c63a5e33c558b19274d48f94925a2b48da2209b236838559420cc3d8bf24e47c598cb47444c4fc5990309352c4e8a316e44ce726e50c558819b62b41968992d17e2b48e9274d44dd050f246ca8a4615e7980a68f8cf12a3145b9491526d98515a4b48d9052465149a8969ce41c7991d24e9d89d8548af18548c82a6a554a4896a1e3cc26a82a4e226c095313624e1563ea2224e5149a949564146515130fe31c3cd072a62268d8898da2362ac6392a1e69389f9668e84788708531c4fc639112464e8cf12a1f43f8a31552bc4d4d52b25442bc3c94219636855a062264dc8196621e4d89390713646c5997e709a626a27e7096110a24ca28a119232c1469192f26a59870a361231dc9793b17e818385353126048d98e43454c9793b39c236624b995925e25cab2a221c369aa22626a7992f2bc4dc698cf0e72bc8da9224e5685190d26c3249189b24e39c97a5a24627e2364dc5989b14291a924bc4b4b72a65f4b0896863abe166919970c633e3c94930e58c156468d55ecb089da8a18e65a6a063a46b397d16e28559474f7)))))
(br 174
(br 130
(k 7 21 0x2ac5899e1526d88f23639c4295913a13e6a836cbb35c3ac4389311a5bcb08c51aa23c428ab2b2274cb0509764b89391f28c36c35d3511a1768d8d554418a75a9214547c888931961629388d11f4d43acc512b26c41ce129235cd30e14d48384f9c2584958692d66251321e5944d89aa4e57ca983893524eac8629d61561451b13524c384a3093524c7)
(k 9 28 0x162226938e113f04f9aa5d94314646c479a92062e2758d71524f89112a26e50cdb12b28434c9d2a231433c4dd315f44c4d515723c4b4d70b7224e10b10d72627088f22646c9312b1c221c348a10db24493ab218a2dc8d0eb1b60d31d6594a496328a33d0f242234868ab10e47c7ba566583852b12d22489844a0632c469ce09892d32a5949ba1eb592115647c8991b0bb10f38419cd527e0a66995910e32c739b61564682593f23e484758d719646c4a9eeb985b8d73040d549c879ce176898589ee24ca191b1a640c2c48991a1b6348eb194206a19371ae47c8d9472425254f0d70e653cb288911a544678a113e385074ec47c738cb09f3543052d29240c6987b93636c44c7b97d126584509512921fc6289728e234958d333c304b88e135c47d07060a261626b8e146c0fe709d62b21532dc9f49c2ed213cc1527098e17b1aa698969b624c75848a7e314ab824c6a93e35c628eb2427b87b9961ae1aa4fa0619e2ec69a0e0f72dc5891a07f2ec9088d20e284628970f72dc659ce20e40c6b8898fe3dcc105d9aa3ac8386a9a6938558db1761ee36cd520e20e818cb0b133c5ccd31d64b51f0c10f71d6304629560e4314511aa20e5d8558d233cf30b11ce11a7b8f312656481821cb1304b08988a22626a89898a49c1626a8a92423cc4b8622ca7592d0971a4650bb1aa5ac142678d734c2a4b715650cab8970bb40cbc9070b13dc759210d258479a8a0ab2e23544b56144c6584f8ab2e257d2b20e47c818549b616e448710899aa349892b2484758c50e11544886a8a2304c74d40e12864fcdb2ec7396520e1966a9350db35c4288d12a28413e2c4ad93f2ca354b394743c4b93511a47c508ab1ae41cd30958e72ec988f327651c468ab12a4d4838d740c8d8698d533d11))
(br 99
(k 8 37 0xa2a263ad051ae2245597d26a818d724e41c75896a264fca18439a625e2d8470e747414855a3628e2f9230d3414e11071d640cd08679a64b882a1e54893044c9f9a51d634ce13222dc969752ca5a444923067a5a8e8beae25483f8da0baa28a29352ec8692111d524499421562244d8150d321c628851263085b945105284690a226a142828590c21ec429bd0a25b4550a38678bb4d45b91b11e43c4d5050a270854a4625449871139284a3181045385590a9244152628a307a164ac8930a21842a8851422244895e17d38496849943206434a99c52c248c969591149096d274284ac8af23a4c44b85514649c214e100e13a5b857a6a1cc2ac708a326a628c88e12445c470aca5f44d4a48920d2878428a20d22c89c890a8a4749a97613a2bc6d06916e3146110d26a244893544b49890d3344c4c1)
(k 9 30 0x18a1625784149d2dc3ad2311e35c5c44d48d9625d8738b115e28c4791b3046689a83dcbb25628e8989739c838cd13634c6999e19e958b728617934d130af5846b8c11965151d1072fa8d90f14721e918eb10f25609d0965885d23a234a99a639d0509d85ba625892d0922842bc28571474ba8ba9655f42928eaf211b525232c24e4072558c50f63dca99071ce33c9d8bb4d4669e6698a325655c33d1f24e48c33d071e616e6b96913743cb08eb19a1566585a57d27451d1b384a901c9620cb1a65885d90e1a691841c57314669523685d8ab19a23c510ab13a2c44787b1ae3344d4bb1a44c411a798e64148d85b99e3344792613a39c668cf11e41d590669e619a75867aca23d111aa26228a0794d4d525e274958709d6256cf88f09d2dcf312725e474aba261e691851a6e26a3ac8e92f22252466a8e16e1e68f8cf2a63544794925e2445093741428e698989c24450f0eb0bb33c708d525c414d70508c54d43cd3f41c41c3b9730f656c6b89b1464ec478cb2de52c9b91324651ce727c1a67082bc6b9590da5144f89312e384aba6a1262c4bb33c384b2a361a42c4234f73543850f1731aa9188d92227444c5c4b130434ceb05496e66a1a08d4d42a51d0d290818a23c589567384d4c11a6798a389a88f3cccb0d526c44d5305798226c26a1c9969784bc9a9965d49b90714735d110d5276918799d61563148d9372a64ec888931ee12e838e738427c888699ee46c838af13539c43cb108f35c39cc11351353cc7089721e4447389b1ae6a844465ae647c698f311e3ac5593b07b46d232ec444384bb33503))))))))),
(br 113
(br 131
(br 133
(k 9 31 0x4f13b2d25d4aa8a952cb112125a5e95109d29e294549413241469699a5149f09f26c9b8c116e16c4ec9aaa60908339a253d9f29244cd787f26a2a49493e54c9b94524e2dc6095625231877023a969a2574a985f52c2ad211524a48d8a5a7a49c60893a9e29e54d3714b29e2d89b96ebf89a813d4f2f44385ea926748892d34c2aa17a9b94920a27d4f2825dcb595b09f51c9d827a5a2ac2924ed4f17c17d8708330eab8a492151453c90afe1dc04f49d4f19c8db1e192484a28a70ee22c6692e0e625cc30b58fe27aa595b2ce0fea084717f17cab94305e8c952d2d26a25ca298f31c0fe0b753d3528a9394329616e8c95114946c21cd118129650ca4a42236a398f18655d6f0a4992162324304ab0a552ca1921344484470b625c2824b98e31e4a5770ab34c4384f9272dc67c4192130c1dc889215bc8f0499112525145ea9211952c9f31e6bc52d210a3156264d59932de49ca289310e9a8639821563b44a94f13e324a098f2a21f4d78cd26c2224b4c719a4d49094f16c31c9089f0ab324b712112d3458708f18e618a2a6e9785486894e1a25a863c8f0be304950ee1fc119254d32dc24c539491064a44c8b12821a6829432f42f427a5e96e5bc8990515218c5e4ab4dc1a62d40f96e2ca34490982c383f8ab4bc0fa5382796e4d8b483fb0e2944185e8933044e84713655c689921353244c96b2b21743584b1262947688b1a22b45a8b70e64f82846093b0ae5394708f2ac2a4bd29e294ac8609da17a3f82a49f3242852f0ab44c93a96090a964f9591324d470937050a6e3b43e8952b24842b8a763c07e5e9a620a1fc4a93d24e2649b94a16b26c2746093d0f23f81f0be4849689f2dc46452d1d13246c9492103f34c0fca703f30427ca924c52c908a70ad34c9b85e0fe27ca59214bc4b49792116e4a48291e6385a8ad0e21c2638c13353f)
(br 118
(br 129
(k 8 33 0x9a9674e49688d12d50c5a5871692725b5112ea126a889d0f6978969925cc2d8831562269982f4499411565189c95e4ccd128a21e5a821d6735e66ca796b26a5eca295d2b655c9f9332265cc238832ec50cc188330e5ecc794f27e24c8995d2b655ca28b52661ec4f94d28247897a6e2a29d843cc795d2824443399f59cbd9732ae56cbb84f16a5fc4594f13618321ca327e9385e843a723249395d1fc18251aa624e4ec5792e1362769394e070a965244e95d4446093310a2d4a293f14e11c4b93529a296899960f2264b489515a2145444989924e63c9f9822ec558a38c1324345452a625c3f8b547423a2f4578c913a304548bb11e978a9a4e24cb988329a4dcc7)
(k 9 41 0x5499230c5289116a16c888851352ec28cc109f2ac5b8549132362d4af18f0b715e24c9f22232c630c909e1fc4b8a71322b45895115254c4f86910a5a49c89116a444951422524785788517616ca293918215e549371061272a4ab0a593e5744a92211e458b514e9f84d443a4e4653b025eb3a1e30c872ba4ec21d110fe2aca797b16b2dc305530852a42dd3f043a8e4dc9f92722c264549351354a44d8ab16e5784392225e43cb512f4cc2229695d2da1fc709572ea61ca08ab2962a49f8aca5230ca993316a2dc9f043aba4a44d4c112f4b4aca260a343c3189b96e8d97a25a25e4b42dd434746195709fa3aa989ba7253c16e4bd9b49c1864aae625a49d1113f1534bc5794f2d65150512f27c49d3304646b54ca49552ce50cb593d28a4b45393724ea585b89325c5ac83023ad630d1b31c5e9650c64a4a699524e9687512a21417a4f9961964c85eb1e294c2896af62729f8b691324c24c429434ec4683caa21623d81e5392b42f45689390e488968a197a0f49d96f0e62b56b1471432c4a70a75142bca90488932bc5398208e17a4faba0b127d5305895e4781f4af4dc52c5e85798246cc395d28a1ec5488b11e5cc4193714e3f84f8b125c10e518499526484ec56c6321cbb83b13e26e4b4a49892e611d6b27e29c4b97b2ba5d89f8a395e53c9987f07d44c4a95325223c21c5b17a27693860a2208226e4393b1645295612f3368c9451194b454d111874a407d331065cc4b93723649cc713723a12a9692716251449d2f15525a4a50f1492b2ca8b992d19f254a893729a5044b51d095114398972ba514aa94911ab289c91921e4a48e9950f23a8b38ab18e2344448f15e608968952942b46089d24e4a53530cd1))
(br 112
(k 9 26 0x54cc71332ac54d2714153c49d6926e2329d88f1862bc232a2a1e14232d130b751c3442dd354bc9d0ad2752f2664ec9f85693e24c4787909f2dc878a709f2bca28254508af11e4e98622c69aa22f42dc618b127e4dc5190f15a2845e88791110e22215e879a244c2d9370f627e5b848956232619414bc4bc558c3276938488c316ea886191624e44cd34e44fcb386d1225245e8579a28d816ea992f214142a998e1b49a93d15e30c58835aba234649494a42f42f49f04fa72658af28a25e63887ad24ec8d88988514227c47865a5e13e9d8af2dc2dc9793b21e27a6599530e5ac688b11744eca090529640c9a8a715654c9310526a649520d35151d02b4d127c4d4c314a18e4c8229572a431d391571745b831d2f21430ca1083282474bd0c324e4f45ea762ba2ba229434a417a5b8af2a25249c9a613a4a4a894b27a4e49d92627213e1a2498a12761d4a313552c2283ba5e156818990b11463d8819571424bd1313a2262964f98e18e4bcb7186bc86391d25e1ec2acaf12e3449d8a707d52c2b53d4dcb504ed6b11a2c4d108f40c47494a8e206439050b130e11e55a5e22640c8d92929452c2b4ab0b595647882a1e4dc69a7e15643d592222221529798e18e27cc909f0c723c878b530ccd)
(br 130
(k 8 28 0x4eaba50c539830cb5dcab9512f64ec4e52f1394a45449ca7e2225442a88f2521e4538b11a6a989fad223232d4915d29e5eca19531a62ec5295112a8789792212a2dc8c8ab2ca55c5093b2a6a2814e55a7e66832d472d650c9f91912e34c9b8951562444e9452222b4a891611a2ba2dc2ba5ba724ecbd28a54466a3609943c43d3912e5744592914223c4891b30c4dc56d2f2662724dcb58af52c4bd8708b25c44cd3097a329f8a793f2ce25d1b31c31d1d0b70b71332f48e95e3346484b8af33231ca105ea8ec186393f24c2f5531334bc28e5b83ea5e6582acc91a62f5490ab22c28c5d8cb15e4bc5897919a1162bca921c54c53ca88fa324639432964cc5d88e96e266578a7a5e5249f2a4658950861ec2a95123652c999771462bc8c8658ab11a588b712e2744fcd319a2b42c88f0f22ec6394e08722c5248f15e17a5d89718e2544e9190bd4d423cb11492326488c8721422c4b996e24c4bccb30d21)
(k 9 33 0x23a12e579861865897712613ea395304851d30cab0c35fc4d463ade23a9d8488c714c2f890aba2523f89aa1e24231d4f05d8ad1861d4558c712e162668911825bc144af474429a223a4c85d8c74fc12e4aa0628e458b591b29c5242448914e0fa344908da1649485390a2ea64831c7d53c27d330a756431d5d132103121344224bb10a3251d12f44c68ca1a9626a9d95723610e93855a7e2966390f1324cca795d3049c97a1a24d46690f29e29c9989928a28aa98b111d4fc8189d2725288e82d92a53c4749715634c5384a4508a510e2547d07e27c698a315e114ac8a72f44c860aa2132a293913a5b8638971862649d8ab1a247832494a5a114328c71a26644c98d2b25dcca953276594aa8a516e4bcb495d28a4e448a8212f274ba8ab0fe184478af14e5a44ec978ab2d66a4949952b2474529a222c0fa57a961cd3524e2ec8785891e1843b89d8879928186894e06b2c43454307d294538770c25444aa8e11e4282b49f5744d48b036992184528af13a5586493619250a5a192574aaaa614a32c5393d11a5444e8a1176164ae84f92a13e4299a29a4a48e8cb24e5449aa9228e698578ab1421643b87f11e1624749495d25e1fc4787724c4c8d130429c588c7853a1e2c43052f3443b89f14226a10e979760794d4368c12de474469512bc13e9c93321e5a49e95129a4a48ea9225c1e42c9292326689a89699a529862d654c5789f31c18e25c538990554e44281f1564a94111927cc38a09a65b84388d2661d43349f0c12ac2c975276214ae8a52442bc96894ab26ecae86095343c3f8969a218643cc08af2822c4ae90e5343886114a182488554af12743c3f896aea16e9784894a5044f5330c14d42154d4e410a5b9410fe28cc90968da4cc9788d23a5249a8c927c25e34d550ca6d4ca8b6a6a47434d5d264bd44405e16e3897a17a9b8790bd2c44c897a3228ad2850af240cb51210b6a424294127a334a9)))))
(br 135
(br 133
(k 9 35 0x369621664e89308f24426a51a4246c4d45990317a64859aee514548a28a3304304450b314c27c370c225e2a48d8ee13ea78689161161dc5996a16222d2709798b2462f66098f2d650d4908f3449a84108722c5e91b30c3041a2479860fc51824c8f2d45485197a1584f8c10ee4181864f9662d49f8c90ee28c5e91b24e4c84f8bb92730c2f4a31fc21c50cd119225e9f90361c2b45885197a2745485e96a5144c92327ea385189512212f27cb513240c9091b0912a43f9270a321c9f9451822b88888f28e2ccd326e0b114a5145092130c5692e14625c948790ee1fca690519253c9f91b18234c6199a19227c608bd16a1fc6688326e25c9b081aae4c49489f2421828d8991a21655244a8a929628cb59212622aa9493531e2a2888609322ae5689f2f4334689a6162334a513d2528284787d5847084444f15a4c49b8a11322f44b89130c182a585ea4e28c4b9310ce182222a5b1e46c8293f2cc26a174bd12a1e468860962152828b319a30c224e118b1862b4870c323c2625893725a384a30a156421c988570da4d45ea2226426436a322462aac098b2b24c42f52120a30d4950ca70ed0b520612d60c3f8a290a25a3042a98328e41470b325b4ed19a0ca548969222923da5e1daa98304874841c2a4a3625a2d4bd1375742d54f02582597a2ccb788546c4849b9ab11e49cbd95326a2b47b13e458268691222f4c314925c2c4909292f22b4ac8ed2622946198f2a64d44f90329c524608a499230c4d4990c921430c91252334708bd444bf)
(br 97
(k 9 26 0x127127139264b892f1a209f32cbd0f626a484ad0ad2544a48f09108f49d6512d334264949710725a8668a517a25e4c929242ca8278a19168da4618c54422d2114a5a4a28cd15a4dc8d2321a213e9683684c96a274658a71769a866a9a4c42b432c912f44d47b13919649c3ea322568d893a1a1969482bc4f9a22b42e8b51925344391e7082445f8a492b26a57a7221a4e89c91e4845d84799a10e07a4d4af26e2ec4785e94e122708a199a234ad09f09f29c978bd32d0509d15126a8292e19cca95125a4345089d15969cb8853a525346489915e9184791615e3885796a1929786891a18c8c94516660848452d2f2bc21c48926286b9857a6e49c27ca7091174184bd0e21ec2d4a11491b426a49cbd0e213ca28631662344e88b08b23c54c959262844d4b530415a2a64fa6a2f43452717e16a598710a71ec4691911eab8608b325611e3393526e29d2d13911e10e538b331e4ad1b09324e1c4528951221fc4589a95e4ac5f89f16a2b83d92e7685793e4ac1b91b176122578c95449388f14e25c45846d0513a5982cd513064a4b589728e3c9190bd294265711954b427c2752b25a23d5307925a294a396b27219cd28ca13924e4a98209f4ac528b315e1665884392a25a538bb0573041664ea4e1821329c97a332464974d414e4a90504ba564f85724e6681e45787b21cbb8aa97e51c18c570bb49c1e46711e25c29c6099ab2823c4b4a7292439712523845e8479162cc4c89f11a0f22549d09d26aae84a99a2ba4d497135134334a534511)
(br 145
(k 9 26 0x458910a9196ae97e1543a92b126254c9065882932548952f4196ae93e17aa884fa5a1222c51108b0ee2544394217e5281529c91b31e53cab89d13e2fd6b121544c392d2bc2bc5f84f8613244795a07732cbb0b13342746697113d2ba649a2058a4227e2b4255392a43387911e33488a0a27e578889222ec5289d0a554468834a5a538b505711e0a532cbf19a272334871421523b82a4bf3245a83b97615a2fd110a91964445d9772f432d4d0bd21a8d83d98f28e1fc4393614e16c4e8771321fc648b510e4981a4a925653c4e8d116a2c48692d2bce10bd0a495e27c3852d3449e96512d3249594d03195e2f4988934d427e5495331a4acb699530e3244ea0a4852f15132a2d49c8d30b12fcc1060a7a3444c89e96218416243a222342f8710a91a247853aa608711e17c8988d2964d44d8bb2ae63caf4bc15e18cdf89b32e5742baca4bc498fe5dc5a8304bd32a44ca79872ae29c2bc852ee23c868730bd6044695d19c23c50cbd07e5dca98b51324bd2705497a46c488b50ce2343f98f13226c3192f0bd1162a49689d14210e4c8b51362442788d304498f61112f4969512422345a88f27c222a388d1262642b89d0e622c5a85f0fe2364385a94e1a26085a91e14e939a617a4d44e55511e5744e89ca4225688844a5a1326084ca1a5f8608a9324ed)
(br 151
(k 9 31 0x654873445f8319492b2524a9514a886d25a484bf1a213c488a31424385f8ea12aa689b12617e2344d44687f1366086110a13521c688912a42fc950852ecab93f2bced0bf2bc4e8bb0e60c42391b15a1d44a84f2a626c498a33b49a93f29a529710ee02b4bb2724643a86314a688a90a92c48f13210e5f85792a53425457a6a4fc2fd2b0fa7082bc519a24843d84f2564fd2909911e1f413254c9593f2fc5d95282825a4788d2324f4a6929236304508a916228c8727e4ac909051266683046895917e4a4448a911a1c4708b3893444af0ed2ec938688ee0bf4e44298d11a49ca18a11f63242e8891264c8731361323d97a0c1054a6a2944291b2564844a90e5145d8a111a1325f9da1dc2fd050bd0c4398cd02397e3ec6896208f1cc2e83132423d272cc3345f8bd2d40bd345390bd0d1444819132d65e52d1660f2244294a926a2742745e8a14b4ed04897e1228889d264114768ad0e14b4b50790ad2229689113a17a5a96209928d4d0ed396264a19350ed2b4a3a8a11e25a9a94d17a90815cbd1221dc4e94509a19ca8a0a0a34b43e90515228e4d49088720a29aa28a495a76842a2226428cb332409628ca69111922a45684717e7099a4f8688648b107093969451d352420eea284ca2268854a0a2b49f0d12f42986104f9925f89316a49ccb)
(k 9 29 0x14e4445e40aca71111662d49f8ee1464793e1665e44724231e55c88982222318609572324b47b1211f623cad09094e1668887129a28d4312d1c252cac93d20a4a4bb98710515d134c295114a6543445da6a222c394d1433ec5dd292fe14d2b11925a4789597e4844d482a262966090e10550c25aab8cd44417c2b24214c50c909291ec27c7727a13e4793f182648335110f644c768b528a4849494d1115449726e49c4846681f47692107d15c5f97a28422c7695a2742f42452d344344cd1131da5a8969110dc12d444ad09b10624c46a425393e17a4442d644ca5a524142c5312a24fc29d210694d41a4ad28a1c28193e1165f8b532c17a4f9212c24dc668bf1dc27c6592e1162261969092d312584a1896a22286768fb19a4f9921052423841169c96129a54ca5a523343b81b4cb0572a4528830ee3e8ed10521422cbf131242568fb16a25c9f18c152554bd1924444b9320b12f43b8970d62a4538d312a2b26894b27a2648285e9da4dc34465a4244c5f95e2da2d4c489d25a59c4a90d0ee544415392228d81325ea22544c10e22a4bd14e1829a88d13a2b4498b39350d22a4e126e17aa59772b20d128c608a92b2588588bd4844d49907097a4dc549772b2264950c151448454a0a0a1a0a539492225dca28e146c13e90a2625c4d496858a3655455cc111b2aa8897e206414cd0bd15e1da6893520a2fca50ed29a3044b8a914946c50c82a4224c4d8a10fa3ecc921c2f4ae8b117e44c2f4d10bf2b4318609791dc445290a734c3b49b1f663c4b88899a2866496149d47)))))
(br 99
(br 151
(br 145
(k 9 27 0x18655c888a49c22969a9330bd4fc4d4bc94a24e5b85e8c116e30e5d8ad26a2da4e84e94a6485b9270b72f4554e10a696159d191111a7464d11890ed46d3f1654b44f52b0e154c3053526e2221c296a261522dc7088d9112941b4c317944c508bd26282a7227214a619432b2464498a92161fc4f99a17a26a568bb0ad27c524ca95519a4c49a9521264b4a112d2dc414cb12753c3b49a8c93452133a4c8b72ca5644f95731e6ac4e8bd2421494ccc92622421f54f1a524e4e52d09961c4159513542c1f49ca820fa6682dc7715717a708a1a6a5a8a48cb1922dd3d0bd192192384994745249992d44432a9387532652c4c89f242242578e1088b4e9c84ea0a1265bca593d2721263b97a272528a59394ac272529053343844c8bd23a1ec4e953256464b51394dcc30569ab12c9396527a55c8d893a5a25a52896aaa52c16a93849982484a5a7e296958939494e4594525051212f4ab95525a47553139122305113b575)
(k 9 28 0x344c91051052d626c579527685ba824b42dc7316a5bca185989f0ee55c079410c11cc0f87f42c69485a061926684784e8ad42c19c9910b4a440c85929304658769212dc1828592b226264bd12153c5b0ba9211a2c38cd28a4d48c9270ed3244389920a4cd1d1052569c8c39050829132864645e92d15ec389526a49c9996e27c4c847a164e4e108e8ad0ed485271ec2144d52d19a3843b47b0c22844c88744434421c0bc6b3b41649917528440cb30bd2bc331110958a4a5a4f94510ebf85d54949c54870a6a2ca2cc35a322fe3449aa4215a50c7092b23249c6088e2322bc5691e12b32477090afe8289f9712ee5647693129a464819350c15a4828cd15a5142f5211192650b16525623c9a8d116a25649a9ea5852c909270da268569272a64ac4858767c25aa59695ac4ac93aea29233823d4b2d49982b50b51449d1d02d47952c9903f8f29c8af04395326a11c42c9112a2648c8b513524c1d4a991e2aa9085a97aa585b11d2bcc99393043d88596e11e8d9860b29695dca1112254b8a8a16e5a941136216a48c346ca785a94117a324b889d07e26cb48af29e89842c993442f4c12a6272a592923a29252d3519a0e146c9a8a2a169685251b25a474ad16714542c968c316a4646887d29e5649891d2522ec9a9531ec8188da4229640d434dc1692f4858cb46c4e52920614a888cd0ce4fc9a8790a917a5783f92753c8e83d9411672949f8bb0621e42a86711b2bc669c22741ec9f18248496844c8d95324e174a38b312a2f4e10e12649a8ad1824ac818cb1761cc8e96a152324474991c241423c415491968c89098225aab88597a182888af3b4bf))
(br 163
(k 9 32 0xa28a1a366484d98232c2c896a5210d26ce1129524818b506496e41424e2367d96d324828a548c4a54128634c49ca9903222708649a22d44f048cc91121d4529364cc508b526a264708971960f8498bd1822d43490620a4584994e0ce29c9088b0f6258384b70a92a62949894327a4ccc929240c309110a6264304fb1061065e85b99622c538b515cbb85a8ae94d2ca4346689520a9192115a30417d1b09330e858858318be458499212665ac8d85e2161c2498cb2d6a5815d13136414d30bd27232c6094e3ec41a7e28a3043687919a2d453885a368e813c17a86860a225b8b50f267c548672dc571a609e0f25b88918c2149705a89e0f88890d0bc4cd490b732c324832ce0952f52153c2583f0d614a4592b23a29c81845a16768871861952fe828fb21a4848e898a163844b45e8a51864e4b99331f6384949692ae4354312611d2168292312a484286918f225cc78551392d44e8a290b06b5cd5702f4952152d2dc4749c8e125a42d0311312b294ad92d2062524b4bd1033b49088e8991da5b84b0ed20c9a92332c52c2dd5d2521c29c8d314b21c27296a860f247443a1614a1e5591234141065392b1a22166199a16e22d134449f08d9c22728294b13220a9b8a0a662944f849a0627289896a6a10e908488e1474384b504da3a23a5b8711322a4c11392966184dc909af0cb5fcaa9432924d4b99872de55ca594121c4f9331374748893125216c5388b27e30ced1210a712113676911214308ac986236708b68b2a224f53912927248460a96272484a913f44c272bba0a9195e19a11b384a50418f621c5045a9325849a8711c218c909572f422c6b17f27c0d253905444444a2921112768919372f653ca29292da4d4899271271ad390708cb222438a50af5545a9350d62264449f0b542c9092d5e4445310a90bd2644f99210e2ba859232b42a45a8af08d9522bc87304bf)
(br 147
(k 9 28 0x25a4a4959332aa4c41993727a5145a8572724349091b05cd3926255c998d354c9b94525646c8c90d2424f4b708891e53d41095086a522924e4608aca965048da2234d7f24254d770bb9825e8186a994327288860a9e34c6591b28227854c9c8d31064cd11242334b68b2a1a2e62f94f28a4f489ade07f1823b4658a916a5149e9832264856f2ae4b5351532829f8a18cb18646c8194929666c6692d3064451d17e165042a3258423cac92a4dc89ade4a4464b557425567226594ab93131e2d4548c933233499937286b7aaa2baa48b3a7a4d45bd0d1114742952d13146c2f49c8ed19652cc19290be525211750ae25a5b8991522d44dc5a8bd26a2643f9820ae768a1a42a78658ed24252c5d55723a2746487686493a29d110c922260843a3653cbf08da8254c9c8ed0ae192968bb1065cc57565045a865d51d31e9fa4611e192888c19863b44b93714a2f44fc6695b46ccd82961fa222dc8d8d35fc2369f8be0bd16e3b53f03c2f4bb8ed2fc26c570c311e2dc7685ba224385fcc134e48caa9530264fc5099b5bc2dccd9b7096296bfaae27a2364791312e17caa9592a652c2d4bf0ae504ab96f3850b)
(br 136
(k 0 0 0x0)
(br 159
(k 9 24 0x2aa5cd4d11e2d5771294dcc78949592329984f44aa6e34d1d04b60ca996e27ca089891d44c05728223c86aee09346cd316b624605832b24c49491d2425b89f12244c66a0a4d409950444d5323a63ce11393b44e49f11d2b423a27cbc8d130a23cad196908cd0d254c9489327a53c86ad623cb089124263c8e8cd13e8281dc9e8b52dc570b713e16e968cd0ae4ccae89909524ca09921d720a5753916a2742d5750e14b45d4cb1da2fc568cd55c3242a41a4c9484709391322dcab876aca2d4ae8908429da324ab95d23a334572822fd1b04ea422962f49316e54c9c85489116a254571325748984c97e60a4614e1262f42d424ca72151b13d17f2360bd24c48a7a608750f24144a9da1923046991e13746c5e93217716b4dcc5a36ab85e97716517a49a9a13223c5e9c208f46ca50771361f44986091b1fc4a46109b62c19d2315d5041e4b50d323c5147694116a8e88eade5b8b28bd27a4846694b2ae0fc9694905e16e4b4b316a34418c8f11629d4305e94e1d43b87129a50c598e10be2445a89914a0be5b85b8fe16617d2d19a2b82154d15728626cb72b22540f86b17f52c2dc4b19a5a49f02b96b46cbf42c17a27c2b4a5182504ab89948cfb)
(k 8 28 0x20a1752665352319a8e9192824aca488d93106197a90919256246899051393843b4a9123504b4842a5a52caf12327230c7094b0f234c8c949286246236768c31c21daa69411394a434ca194d3ec9a88d9212a45048d94929a8294b2bd771230b74845d9191ec524ae91942caaa165244e94d16a334ac9412525149c93325a2166192111d0e12bc90a5629a2788e94d2525649096b50c5a4a095d272334a695928a4a4908f63ec3056f5fc42c42d6f1332369183f25a2f90308d986ab8c781ec5148746c4b87113a3245284caae1cc5d88b1da272609291649a8ad07b4c4304631052aabb86b1665f82dc909192e65245354b5fc5952313355c6190325aa981fd7712148c48d350b754c54cd32825ed4f))))))
(br 95
(br 147
(k 9 27 0x16a2ae548ed2824a4b710e5b92b2f64a49f84b24652496a8e0fc1ec8b10d3043190b10d2ac4cca096627e42c988b32ee4ec76933256648948ab2468c88595a09942d030649564ec818bd4842f44a8ad2162cc768e130c5dcb69a7186868b516d51c988b9a8a21c16d552564dc919da4b48c96528244c2dc9886b28e2acb38cb2f223ca49771864ece11a12cc2ad034e44346184706a60c5595320642c4a8b30c33251d12305ea461f8a096e2ce868439860fe5285296612314e9da7e19221c1923db6e384434c327627e5b86b51c62d2b46c52a5a5e49888f12a4749988d15a1e4958971761c45984b96221a2f4518e10a52b447861966166132528539624ad770b317a559221392c5351a713232c5195726653d030e11621f8528b12aa162869310952443b8b325a1a43c93a29e256458518992545e8b311e64859861a1a2aca79410c322c1f899a066682344388f01e0dc568a71a61fc3a8c922c3b8318772aa1f85892a2cc959821825642a93114e214564c394f554919191874744ccc90c94ac544c32824b4768598c2384264bd2dd111030ed23c5d82a4a49da51c9490e54c4b52323246c3051d0ee17642c4c9c212a1dc5ba2215264852463306a7831a6616e5a85b99616e518a0885896294264b10c64b49a9532324745a96612213f2a4b72f4474a294f2aa2f52105908710b28cbd08e484478a91ec2dc8891d28a5944a85691e4b49089997a4c4ab0a51532f44a8b513a13a9a92130d2f)
(br 159
(k 9 27 0x1da10d2463385993b2dc2a8b512a50442d1914a2d24fac22f451d390c91dc23ca385496e8285b89f15a2d42b8ab2162642cd1938416ab38b73168e86595323a27d331390ed1c2a391d21616498a26065a264ac9486b20a4642dd3b292548bb0b72cc2cc6726a4b4095384772bc3b52109506b0c63f9312964b4588ad1662bcbd03ba4632c9692119a2ec8e896151264214b70bd10a5a876a722565983b51311a2447319a2ec9f02c93e4846093b16e132858bd1664c4ab4bc4348ea060590b74153916b0d45990b1164c481a6e2ea4cc9a9521e4289510b64b43a98b17a1ac5a96e264a385b9961961665ba5226e3b539039a464ac9d89921a544a292d2322544f8911762bc458b326e21ad99c254c414869375ac22c2d52321a2bc419371c22585398240d5704796634c3841323ba76304649290994749187f0bd29c4a96e20c16a2b9410964ac9c9292464cd470869c265820a549512724ac908952dc2585b8fe5242a4cb0a648ca3a5e28e458539622bd1b)
(k 9 26 0x4ad19242609230f6182a495513b5ac30c1acb755c55d7913928c8981234e5135548e8b32165e85995a1234e460a6217a166709a128e16a8583d8871863b89187b5045044f0bd2e22344c4a91814648b04c88b14e4e4a08b1186a489d966152a383729e44caa95141423282a4216a2648296e17a4842e8c916e8e8a52568d846ca911b5b44685e89509530c4fa420ee0ee5e9c24a4244a988d44414a3b92d4645145a8ed2aa4c446ca897a484a9a6e0fe2144f8b51463384c8489112ae514aa8770ce1c44e9862145493316a2342b8a52cc2a4b70cd24268cd2993152304428bb18752c415390c351427c2755111d484a29da19a5148e8bb10a48c4f842a42ca89094553c16e8c91b17a5aa5646c6194129e5647697710e51c4f9230ed28e554a795148494a924ec339872222766dd2d121222a58cd42c1fc5ea269789c898a462b4658c12765744bd450b355c3049d1372a44bd0b25221688891a9e266828164548bb3062f4579532de9795544c4bc9985ea16a388b12325a22cb998119625c538a327651c85a429a89a89aa2611d25a11c558550c62f52f12f54c3f8cd29e27c48889544624a92f625e304a78cd152514ae88b16a25c53a162229c82b49b8572aa56455a5e304bf96b1965743b85321628ca78a712e22d212328190d)))
(br 91
(br 147
(k 8 21 0x14316d2f12f30c4747f30a294a78caaea2d43b5392ca28e8d8a299624632ce117b27296957055a165746092907e152a787f2424ec9ca6a03492a1dc978972724a4a0a6a1845bcbf98648c6588544423c474c127e4a4588b508f3b463d211661828587da9e28d0d0ed0ed4342652308f2cc46d0b1334841f886a6a10e8891d34c1662557729e4845495727695890ade4fca797d1564ec214ed0438fa859871a11da42d37304484968c20f64fcd313515a28415ca30e12244395227e53d410ed3ec44c9f90b1125a8608b5474564a792911a4e4a88a513634c548b52269986082796a1669c92111b2a4438548b61767689098f3ed2f08891d0d65cc308a519642c7f0c128c568b525e16c7d8d3264bd)
(k 9 32 0x34c44d4f23a60491a562ec46d2115742c8289185dd2b28651c8c9292a49989d15d182a995111b48450c7b07e504c926a19242d2d1214ec61828e4aa564149d9292263b44b5350549a644d3f0c355ca095e0baaae2c53f25a4d4829212664e4a088da563ec6193b2cc3240fe5388e94244c1fcab1360fc284ed15553c42c27afa2427d9393048288e92d1842143f9461767083f93923a41499091a0a236a09132a6304a393b1134a42653513142c214d32a41c24753f2d40fb1464b4b59828e93b2464d4828b292b4e444c909520c14848d135504254e12bcbd095986324ab890ade1829a89192612651891848cc3304c18909f6384769332bc5149186b2221ecbb13255c2bd2b13624c8c91321628c7927c4e46ac9da42d785d89094f3242749f66c1e4444c112127c63121132272444c10c13245189d0508b59925d8a308e2649f2823b813e9699218c9c8609f642828a0ee5d521214c90c630ca0b0e10a5588889c986664ab9052162729a89d13e38414642992504b30ed25611c5d8930a659424c3b9864442d8e609f2426484a9da18259a7e14111a44461a466581429c88914a2743f84a9c242c3998632461060ade27cb50c395746c2d28da7e19290864a8648c8c94112142c24d3511b4e45782d81dc9948c949962d4a908991d4b42d495a725c4858564c91429085a8ce1392d53509c8ab2d53f0a11cc4847f03ecd2a3a384892ea55ca88693261649f8475214ac46d3924644c2a9112bc112554484c93ecb590b2ae3b423a42aa625a9a855a661125a899ab22de4cd3f0c91da3f9393044fc27c9196a42c889412524c89586487da0a908e114a2645595326a2729189a98227e8989b91b42c2bd8d16a5497a9790d))
(k 9 28 0xbd05e9da5649a8cb222434bd87737e63c3ca46b78a511d2fe708bf9564a4258a30c1236858b782146195111a16c8590e026a991b34450d2110b2a44ed0d0ab4a4bd87b11640c2b85d8c10e12cc65860a06132234948e114a2d481a1612d34486931166588589462ae548525112b490b1e478478572a611e2fe55d0b2c22d41fccd2424d491b1e32c5f28e2362161f88da525ec28c8da1a51c908c9aa628e3856128632c15642cb11c211e5d87f19603fa166092d0ae5ea220b11a2858478bb2ac708d31110a59828597a32c90b1e4ad4f05e8a39628d9532b228e9c8e126a32ca1a7e25a5b4275350a58fb474244499a240c7d84715660aa2242308a1921214255391490c22649ca6a23a4d4a58a4a469697a10e658968a18a8a2210a468baa460ee4d8ba96910ab297a32d870a5aaa948a489689f4d5571354642f44c93917655c9488d2324d43c89d08e32ca51352969b810a1e4d129213e5d87d92288888b0e4dc5244c8969128e821d115a43449d12d4a432c59a321a221d1b0992ace1065a465485587094b28653c2f85715a46447a462cc9591320655c6585e93e5a88988513e5bc8c92129611e0fe5e88d2322a44d89f1964852314b2422cd030674dc0ce4dc90a465d84d4214bd11a90847a462424452d1215fc9b89a92147448c5186b2fe23488a8e1113449089107613c2d88d26a65868aae4a42ed1912d44c8d90e76832c90a465041d96927e46c4852b0439527d8264a92444a86709f93221c7697126a2ec708a15442964f93a0912f4485332625e4a088f12a2745d8a11dc484ab1668284dc5fd7752c304bb12313c52d47027982286488e12224f45da562565a8478cb414121304658994ad1913712d3ec9184f28e59c671511f6ab891b2613e13d3313746c2443852b111344968b51821668c895a9618c3883b9234d44d4ab25229290831a8e9c986578c9))))))
(br 99
(br 150
(br 102
(k 9 31 0x29d1928e1f46892214a4491d0d12b50b0ad28414a1448d94128e4892108a1242b86b13a1d4a18795e4a493908e845294689232ca5a4d695d21a524b89411264e48d8464348912b438a2225e5943188923c285290a50d25b8868492925e4389292723a98612214e23d192821563188893a22c1a4470aa15a15a508f2156388538ea5242152908b14e4a4529361f45b9b60b715a25e4e90d13e4a4318552da2844892714e26c5a850caf9270c64bc9496d10e3c89114e28a22554a088910a1868e9453a40ee5b85b86b27c5088f23e16e5d92f06ba4644c8fa6646426c6b8a10a62ac8f85ba5e85894899885aba3ea0e1165f85d88b2d2a08839b62cc0f6458458ea504939370755948384d08b1aca78b4a5e5684fc4fad64bcbc9072828e83594a08f14c4e84597e25ea784595625e2b89f09f29422c931852ec294b2a828884f92b11e24c4191f166112388ab0bb2165083894a28631842c492428c8858b326e47c478598e20fc43929112294318f22162dd45145524474889492464a4a2a4e619920479426d98a08a8898f14a2ba9f94f28e56d3934a222188b313a2466889cb5224e30d1913f5344fca187d18a2d4a38a116656d0b23a30a64868a8228a10a9fae21a29b8a0a3e3526248c8c514a2d49c8914bc1642745a9555752913f25250cc495528a314214a10b247c9b923282868689122d26243e88f03493a869852324bc48c4512626c21a998f22ac114c92721641aca51852464a4b52dc46c5d8b50ab28549053927206af86323a21c9194118a1ec9784bc7914a5b81cca52fc599960b529c4386b11d2441f48e8ca2dc4989d147514a084e99223aaa85a89126e10a9495505a2dca6aba21a4486195d08a534550bb4bc2442483916a1443c8b7141114c50c51122d4593a4e1)
(br 179
(br 78
(br 129
(k 7 21 0x21676a5e51c73847a8641c325110e22aa6042d5430fa114a28c910a4c893996226444bca9a24e7485059524e28a2d693a5e09948ccb1952243a8688893b447c9322650c3a45a9714442247499270a224bc358713025b4af8312f21643487091249c5f8552421324790721652825650ce7445191791563a4c5)
(k 9 31 0x2262261c243864a469a97f1f6132c293d12a0ea4786daaa0eab485914f12a384569192be504aaa922242d25682f96e23c550ab2d2524768890952dc478a7194464c51d2132222558c918a5f82224ca1650c9a8265111f654c35921196254ed11130c24265a922842827691226a714558752b42268595f41c524a98cca226d87905517e3045694512a4acab8893240d6659133845341149e953384e952c978ba8692624f4889410552921a44905125450876912192b48e91311d2aa8710ab10e29ce114f1da908ca8e127aa18888992da3a4222539c213e8f8ad0e932c6b93711341c1f6ba8ba9daa18711472223848587b19641c9b96e29e4448995f11e4dd5310b16e194659cec085b93d2e254d1925e312132888ed09796e16e889191da64852a1a25e14a319a20b7232248aa2842948929216e6d8b88d114a3b4538b326e1da8c8caa9a4c4325491124350b0c114a224711d20ab114448c90992bc538e929215e46cd1385a508990b5c476846d4727a3ec959132c241d811d253486919282a29474447394f26e47c9588f2ae504a68c914941c508470631e441c5515a1c4554e10ed1c2658891433a45c5190c128e3a5530e74f47da962925e4c52140ae6484d4a095655c3d8b323630d0b15d5a419285abe21625842cc92f253c9795f2b65b86b2322161922958326a554cba220c1324e913504330c790b712a29c1169197e236c281548720c4bc838b728630c4391b2963193711903f47cb508ca22559da3564448988985ba8228a9790b60c5389f1da32c29d9716b56c8f85ba6a70a4e14a484a48cb29a18627a91953216192838f22844888905150411ea69851da34842ced25e1967083e94a464628898db10e2ac4984391e0fc1996e2847d8a72145142e6648cb0be3c8552820a4584692326248f8a5107224464e10cb2445fa6a17e3b48c8e216a624a09d22b4bb))
(br 96
(br 129
(k 7 18 0x13729d0b11d2b46d853a86324132ba95e2cc49ca10858d22445f8af29ec288f9261268c811c859863ec4c87d254324768b8a622447112355442c5f87b15e29c4bc4bc991b6768fb31442c88a1a1492648894d15a2f44a9431112bc445190e232839c631da30c2fd0b12a2cc3b48f14e226558e91261868c88e98a1c4b5)
(br 165
(k 8 20 0x724d323a4dca988fa1634a3b4aaa922621617251d49c44c919272c2bc8bb91306542ca1a9a2bea28e08c314949c4e51116554ca2a6a53cd31355b4909711132dabc889b522f28587da3a2229380ca8a4c439076a724d4939451c424e76873a6a54c5250b2ca474a78fb3144c48896d352474790db216594a795f27a49c30d5346444441ced15b28e9a8a2a1649c42d190993144651d1a72c2448bc9455c44f4a98afa6aa48cb94714e524a78af2f45fc6291924e8f84a17a644bca660932f4e917110b5849891f28a112938e913546457549039126bc888a9e20e2bc559da3165e4889712ae554c28c34ccc9)
(k 9 30 0x909311ad31253d612da1da6898518955448c7126e192a69491d229a8c85e931434264c50348ea30ab48d2524449331a23ec850750b4444951d22224c91918a4d416e9a88916629c358e706b16647cc91d22f47d0c926a2089a88513226a8c9491d23148d9315b418a34859469222264b090a2ac9a8c93b4444b50558b314e4c8bf17a5b4ca93527a2543b5691114645e5232625247492220e09f3253f13f264264bd29244c2d28895b286a6889a9e352b08bf23e34e2dc618e717a62c64869112132bc8e94d442cb2a6e434730bbb2a5847688894f1862dc629c11f64d4deaf2132448af8c50fab4876a921da264a487d2ca444bd039a6ab68a4a623a42b0992fe46c8f93d14e2ac264c91f630c0d2989da1926b89ea0e246888bc9a90c5464b49312923a4911a72362fe2dd8b1d2a38325111d25a4a493121ab689eae84c93527a4c4af96917a34c5b8a3a6e50ca99610991b68d88f98641c8c90d0b6af62dc4fd313225a40d25bb5267ca995706b4642550d09146c53a2226a2ae919476f5391115c43b48c87692f5e4749495143a48c94947444442cc311d1425b8bcad62169186189a0b31ac570c30c327ca70479864c8839792d646c9b96127230c8c94529e4f4ab19511d30cae9373224e4b296b0e23a48c9692241563a8a112a2643e96128a2148e992314196b59072ae4dca18c313d46c5b84fa5e14e42d533b527)))
(br 90
(k 9 29 0x12248cc492f11241c5b8550768b25290d02dce720e9ca6a0ed0b721c3b4711891f4229374e4b697a24eca935132738592865148185b9da41c41c91a4e16e8686288a1ce5993d5049882b4478c312a2ac49872122768b731229c98a2208950d710a70e7264490621da244618bd14a224628c59452a69a93d31240c4451321a4dc568b709941c2cb0218625e122888bb16e5c4529da2242287d2da5151911916e3b49e88717e2f451c5da5e122ab8838916a4264ad11313f17e8c94725e49c24a224c450d710620d744423d0710757c5e91f1192fc8184c95a13297856976cc83b48546d0b05591f42c2452711115549c229da2943b4448b22227384c97a286b88310ad17e4646588926e1648f96120e25423b022262145789f2dc464bb4740ed17e8e93255ca099521a46442ce710b2b45148f12f27c2ac4ca0e24e40cae8bb1da52c9e98624e46473a7219642cbd1815c48da9223a4444e4489992925c44784c8ea314ed0e71ac4291914e18a10623c9924c4d4a50e6132618c08a52dc294bb1123c80925e9321e4132c496e2f2888710bd1329c8889a6314a10e714a0aa888bb1a62e28c9a20b7444599d214e2fc26a9ca3e2068984c91e0c43a44c8bf1b439cc7aae2f4b8889a861ce47cb3089932c484c81d4992623b4b895763c5917128469c439351662f4b8a5e23e2fca1a9247421c8994f26a47c49d2f46411e3c9a225e3a53712f12f4650b13926e3b48c9131562cc49d0b1d224c8fa3608f21c9b9470554bc314e925611c4646b2dce1)
(br 66
(br 93
(k 7 25 0xcb2ba239190ca224a993d07d2547d84f9d20fa9783e8ee36a6b84ac9f4c44185b8d6156628318a1262254358572664e4738cb10621c488c517c2243f1660e93248f0913442f48e95a13e294bf11d2323b49c88f18a42ca7)
(br 153
(k 8 35 0x46d1b26486895142232ba9b129e2c2ab9312922f44744911b4844888f07732c5694303bae25395d0775048384a919192888aaad23b43b48c89929e444a38a71115a4a094912c29d3d1473ec3245151d15a314d68a729250579062b4a444e905290b0f62cc319210f2525a51a52644888915a222539410ba689531231c244c3850b1ae3ec9e885a7e14e2541acdb1ae474a193d0f688855923126444e913714e47874aa62222eea3a9e13f2fc8995326253c478ad27c15a68899145474e7044a3a6591f20ec088e96129e55ca19531b6344738a3a2242c568fb1da46483a96185444ba9732ba35c449490e13a49b8ad23247c478c520e32d03)
(br 213
(k 8 23 0x2f4648e71daa18b32562168f91b0c62364991329e4bc222a1852a32524708913442bea18b32647d8cc93f51c1f6888e114e51d730888539322844912a1a2226c2ad2222aa8a098a099222ccaca222bc859495464314568a12921a44c9315342f439cc51a2284a49223a432521574a98b322d4342c6897714328a8e8bf0d60d34452b08351cad8a394354c41c7d11129c51d1b14323a51d370d33ec44c8d8a753c51d1f1472926586d8539c274b022362dc748cb23a2cc34ca711d14e419430b318c54d5b15b4bc2dc6b49c17c5f88f18a5349b94316647c284e925e25e6588595a3ed03)
(br 18
(k 9 31 0x8d8b339c9c9492323a498ab665c2951f1392a650c4185b98aa385baba1321a8a994115328262a461426d8225411d236cae8a125ee082844c92f5ac4b04ca824c4a4848aba4e52705b91634c388db1222849c8659c23a844a7a10610655ca090725e47c3c9124643883926227aae83995d1f4c90b328248c4e4a52e254c8e8a0ab64bda305fa3a3244f8db1d22443e8ad08b295790a98a1a7a91a9e15a2285586912a1c44884519227c264a527a2b83e97129a1442291d1345749c979142324598d623a0d65b9270e234c5094d0b7294fb0708ad22c5e8599321f65091909a3a448a221922644a85129a1c2438459662b4d105992220e4e4c504594a23cd10be27a57857a922320d652b0a1323a9210bf1e45b83c82b92a6486889caa650c1c9071064c43a93e1323154508b16e48c909792924643c88f0952bc2694515624462903194ed08e9d217a8890b15a2322382b18a2168d86d9062cc2acd305ea163849f0ed32ca7)
(br 228
(k 9 28 0xa12844919213d324ed0d22b43b4a50a750c1d44d0a7514474648d6216498710a73a4124c50a74645c4a48931ce50c8c8ed2240322b4d68b0a22cc9a22d613d3b474992314bc8a114e464978d1484384d68898e16654f0ed17a284534c53ec4c476811a8a092749191a23eca49796c43243b4991421c2a78fb15a1326888921a3a4a48f232a32abc91f306226a293d17156ca78caa8e22648c9e90732c1dca796927a13eb995b26ec28fb18526e50c858a52da53cb095b1434f59f123216aa8b895570c24650d4730656c3589314e4642f90b11e2864753711d41c51d1f46c33eb58fb2e23b4c5604654324708b70bd264598d10bd29c738ad142c086489515a1ac538892924647489217a28ec2ad212a26450a9a189614a6a42126224538bd1d2aa8a7824a9a4dcb59492da3a48c93d286ab87098aae84c9475045d43485fce10d27687688239c89852b3e1426285fced1f4ab888b12312de8384c55045d48698523655d6d1754c4aaa7229a44429c9517a0632949906b2842658528a23a568a1996222aa84c8e7314324889d22561429191318a614e11f6a58a692f246504e0874b2a42c568384a7444384529113443447108722212aca88f50c4853d053a228c87390b55432c74a8a3ed03)
(k 9 31 0xafa3aa4b32584839372264acad9310955348d876a8e5e4665431195141244dca70d43b53d0ad0920d66887d11b29c76868a7a1161551142c124711112161da8cb3e2d639c449791d24f4388ed0e74652107710b29c689222d63b55713d232a78a796b314314749f620e27a51c95a22314698919ae116748708fa29c9b883a3e24651ccb14315a15ab587d18a2844485594e2224c8e715f32c445470c53a45954f4fc344508a51262ac6291921615e8388f26e2cc4dca70b347d1b0e71da314fb6042b444c768568a750c598ab28e888fb1434ac8f9570ed1569193708b39c658444990aa708648ad099284448ed1a23851b05ea36384c51d2ae87692313e1c274868a2639c54d2f20e43426470a221c2ab862a321c25088c94e18a5988895a119226224599416643194d17a4343894a9c8918c520e50c50d7f1661a289850d0728e8588c95a28e34d531473ec444e70ad0fa324688fb55c2f4568fb18a192748e1154444384a723c27c7393d1f665a9628234c3a52314a4f41745fa162228983a8c621cad92f0cb03f22c3b86594a3ec6885f15c29c6b0c92cd27))))))
(br 54
(k 8 28 0x7da823a971262514ad2323b44791b22213e3c8cb0fa1642547108c889282b29852aa27c7693524430c6903c8891da859c9292216a297128255429d3508a6a4c481a50b1d442c769a61a238876a7214e8c93228214e858cb1762cc930752aa4f46984fa16508569113a40d68889f2e21c43a89c8d32844d4990fa3b4db05f93223c448bb0aa524c49190f61f49a8e93842649a8bf2ae444a187910e5541c288966302a285f91e1864f8550951ec748a58254c322449c9894b0923a87913513c818319a2264ad03c8d1254189811125d83a9431074d4af324c48995b49b9610626648d9a9044a6a8e9390fa03e8c634c539322b422449194288238b24445083aaaa4c43483a83aa7248822c751326483e8911c4284550c92aa228449c20d25549c999132604229d25e8498a717a36cb88ab12a4d4838711423a4c5)
(br 72
(k 9 33 0x1862722ad0712642c438833b47392323a0d44bcc315e3ec2a8590839568d883942444bd16629c2bc8f036c9191d2f4c329e17a458a7095444ad0ad0c3444790ad04f9121dc8696515e63ca69111d5410a10a11d4e1079344174474890d23286888f1162fc444e71661f4558a7176384498ed13e8c820c6514e23c5f8b315a1566d868aaa4c869d071961868689514e4441d569083986188e70b20c3206a19f620e264b497a2f25a4ed14b1da30c49d690991cc5380e20e1967d97623a5e4a109914e50488935112708858e10993b4d115722241c30c9510e144c294f11129c4788392f2643b4e10993448da3212747c4f89391e286444e115e458738839da5348c9110888ee3ec61a6a1da444951410ed48c888691329389a94e06644cbb0e11863a85914224625e76889a822b444ce71271c41647692714e3ec61a222065d876a0e254444ba9851a2625196641c436c8f0d12fc568a717630c4a8ca12b444a1a1a9c94a0a7112508570fa24c4c9d20e12827688f2922824644a8db17a1a48b0cb2723b4598830be4c83d88f1a61aca389515e5f8738fa1f65d84994e1668585289941c29ce90e1284c5)
(k 8 27 0x39c41ca10ca604694448592f1da30c0af2656532a5a47394d2546151d0458c31ce3ec5b8950fa9c8ed0d627d352425c42854905f93229cd10c51c230c478d10fa272444a112a41ca497152c16e9386b2b4345191112d2648939d20c930c4a8b71f652c658ed1ce24cc08712249980ec499321f66548e97128453c2a9c226e998c501d93273818ca53b42b4739a235c3848910724e2642fced324132598b73022243d89342c4f04fca78e72569c93232c8e8c920e14a8889f1f63a46888c89a8ea42c9195a1c2448498a794a3ec6287d1a23854b0952fc42c3851f29c26456a5e398498a114e32c8888e8e12cc2b45f11d20c4443a8c514247853a9e0ea28e498e918a53c7da9a11214e629da14223c76865112344648ad099254388c52bc264768a72fd0305b90724e1d28e9390ba2245f93e142318651ce21c1f4e1173186528529962cc628fb0d13b4254a70e72b4bb)))))))
(br 91
(br 66
(k 9 31 0x28651c9995715e53caf97129a15e254858b30c95351b0c94ac29a23c65937484e721a0ba4ac6592726622d2309099243864af21da9c84a8144c942d190ed34a166a688710b304568c510b41c3b4bb24e594bc93923243479165216528c09451da1075147d14a1125e93318a434c8a522565754113728e39c868872827d827c8916b304254fb089644a08bb24e8e860864a622b42291d14a504998949f688842c8e8d325649c7d9390f23e9420ed08a2f4ae92b27248c739412224c53d11d304b509f07d15c62469264708192918aea162babca7e63c1784f25224e2ed4f2d607d0ee9191e2526993d1232165a81589909353c2b8c51167384c8931761ac47a221ce998938992524e4708bb0d69b817c4f9ce222478a11767d84443b99b31e9f953474504b5888a9e1ce9592926e5788588b1324aca792913e83a260c52648c84f9160be3588c9da46c27d0709b13213c528ad0ee8583c92926e41ca785528a604a089515a2948f0691c42bc4c9421364ac4a8ad142295390ed2ecdb0bb28e4f4ad93312a4442a90b0cb3b49b9071531ac53cafa361c22846949936c69476825a9e54cb4a422b52f)
(k 9 27 0x31433689a4e08a12344d2723c5755f1955c40ea9fb0227e1892b1274349a86492a53c1f414c939921c49493327a444618ed1322f84d59912a97819460c3855d0ed17c490994344d47b07e4ad271296c41253d302d280fc2891216c4c8c927c44c51529222748708479426d86485912b30c664511b60fa50871112282434e90ca1c26283e94a2227d8ed2ec2ec0fa9191326642c8d95526241c7483f1164a43a88925e27c2a945324768a5484578528899320229c228e6d92f2646183aa229c80c8fa1863584a9d2116264ad0e92e67d87393742c24c569920c5254ed0aa0e61213b4a52244e8618570874d4458990768c3166c1ae64ac9f85b16b13a7488ea6e086918af8e9196a38768d621a7d89b9231168589fa7a9383e86b20e2243885d0ca266529871355ac1f83eae64e43846d8a114a4c54f22211d41cbf92f23213e2a8890ca294c307d31423cad11126a254254c514d42c7384a95a2248e8a79f62984a9da5d8f244d3f25639ce48fb23641cdb8574e753c0bd2247313f2643c9c936e46d0b04f55c4dd5f31e27411e48c9591d1cc2f90e22648c7393e51c4a8ab844c792522227489e2be5148b1652c29f8b0af62c24e87089957457c9fa7a93844c891d238428a475132641c49f04511e474a392b26a4384f92a1322847493a0384a8892160e64393d06227c2b15e12a3a52f14f25e55c4a8ed0f25848883c9d226a2f4ae91d384225190e91643a5792ec14754c919373848c85ea224d49588c8fa142ae90d0a14c44a8e94e4b5192224a69792526f4d483a8fa53c8caba2aa9c83a86a226228479321211f5350a159439c9898a039a261ac4e8ea5944d93e0fa5a88995e5147489c8c528e5349884f2525949a8ab29e27c23c731290fa5087915e514db07d0b349d2f02faba21c275231f622c8889f1323a44483e8f22bc445391b65149504f474c1))
(br 69
(br 147
(k 8 22 0x1432260c92fca991d0a73a5232b6306478708bf1ac8f82f48d89d14e41c5997e2b6304d324655ccda1624642c57041a2217e6485fa4628427c6994e2cd5f0c910b48d3d11f0bd2d45389f0c9304418cb286a389188725427c4c4b51c21f46889d1223145e91f23250c8d9072161324a8c93b448c4a8b32942d648c6290d05d384428a546c9c91d1da1132fc31a2211314d3f13923e35c2b87514e00c4193e1a644d072ac47c2946491e3842b4e922248cc30beab8a526e00c3b96b0ad1324785710614c3d8cb16657c9f88728e0d208e18c9a9823844d8ad049324488ab17a22244c919194e43d8cb2fc304648bd14a4a8c311347ce7)
(br 156
(k 7 23 0x4444da2229c709472629195b11153c628918db46ca4891a6a23686891a5630c0c153c95a2624ccb8ed26a57c9f93d11348ca39ce2228c8e911b35c51d370e72fe2825fc949c21ce9a8699862542fced0ccad6918a6a328f853c4f93650c748d3123254fb11b22244d07)
(br 66
(br 192
(k 8 24 0xa512614a858a197a236448fb1da1266886293227c3b48c99623674832cbf23e7089b91e2d650c8992b1962227695304cafe246a1a162529b8fb4fc47c36d1b24632d4f07b11e2f4958cb39c264444bd15a14476871112344b98a541c858d129e648ab14341c9492b0c948c4ace113251c32453a2208a388e70ad534264ed0e11da658359f61b63b4c509b18a42c5295f1d24648391f11144c51ce112323c5987da6e8d84a11151c8f86da863b44f4cb10b39c708a79073a4a2864a6e13241c8888895b42cc18ad1751d2c4888ae251c51c859711f650d550e1192a687699622273a7e19225688a320961b67498a0f6166859070af4747090d2564dd1b7241d4192919472b47688993d32c8388c9a21664984d0ed29c6d85394216a2645291f38427c384a712654c9b9d228e3b44998ad581ecd30e9384239191361c4768890ab46c26ca5142132598cb07b39c444ad0ab3149d)
(k 9 28 0x859210c91243589310b22427ca10a129c558e7049049284e111b3447688887511224c4a8e91664c84f84e8d2388388fa2c22d646d651ce4ac9b87b2b6216ab8711dc332748d726e4ac568b30e22580c91d1ce1251909d126384ca8ed1a2a689e87732c2ac7687109624cb98d141c2747492112629c448e10493441251913228a444ed6c427a4487512629c70849932132508b31e44441a53d0c627aa293113d192768cb29a2ac739190fa47447c5794f1ce4c4a69471d24f49313d1c448c4b0991dcc11473ec2642586d8ee3ec769210772fcc50648bd13224225853a221f84450b2923ecca94d0aa0cc259471ce3249f1113a44a85689f14e2842f49936c27c748fa1b632488a9e2221923e93109d5b4538be13e4fc2f8db16a32ced024cb544ca39c222209f1d44918a344124991112463488891b36c3847b09d16a154e70c948442cad11146436d0702f30444c9194f2b64c4630c1232768769965faba1da36c27c8897e2547486b0232946985a9c231436c7494e1748f))
(k 8 24 0x2be9f93711320e35c44d1142c41c8593e20e50c2b8c31d29e8bf2562267387390753c54cfb08996a2223c85a95a29caf8bf1861ed230a51c22642b4e91da2d4a18fb1ce8f80ea3595a24c538ed484216324568db2d68992b23e1d2838838ad4f44a8558fb24643843a6e39c2555f0ad2fc6d12b32c4d436d2910b44444444a4623e9083e891262a688892350c31436cc13b44a4888751128986095713e738568db0c13144a84f96a4c85999626a54c649d21868593522211c3683f2ac31860aca23c324e70651121b4ad1365541569a98a12a508598aa0d25943d8a11924443a88f2aa155290db29c47c508328da314bd0db1561642a8e718a1b6b48952324f4a48e90be48829c5993a2249e9da1e81e864a221ec4448f29a53c6d8c5236226749473855d))))
(br 80
(k 9 35 0x2296a0bc9319653c4c8fb17644416a4f9061a61b88e88e10b47c771292723a43494324e3ec4c87e13e5384745689d25229c4bc8920e8585ea4e3a4a78fb2ac1134bcbd23e2144185f11e2bca194f13e1f49089919720e8e85a9d21e56b10b23e17ca78af27227c938e913a23ca28851321e49789610a2d44f94a27e42c6995d23e17c4785a93e24c348858fa2724c8af2421e44289d21d2f2d4bd29a1d49488913263c9096b2be2941d85308e2ac20d231a6274498b305529c3b937069a3a8f88890717c2628891e2fe9e86088391e2b45a894a7a48cb291142c444a395e6186084909796a449390d2294a785aa224847d8889d21e40ba5e8a5264a283e90a2742f88f15e4d81b45d9862f430d5d0952ac4392107d2741f48514a1124c89306d13d254115452422144bc9914a12424c5515727454d1342c48c1f52753c5142648517a28a498428ea2944382a93e4d9920bd13217c4888f0d6858a50f24ac4394f16a3ecc516904ca16a696d10b524a29852e64e4a595327a4ac2b44c93d1761f53713d0eea389ba6611e698514bb2ba5cca38a29a62ac529334a431e83a220c347d1d0c311134c4c95e1a64a434d7322223c5291d2964e4a98ad27a9f8a9943266a782647528a274748ab2562543e8790ee2148e8a517a5384c88198651c23cbb0fa2bc5e93915624d2f09314e21410a3c932132a68bd3141f41b4990ea20641cab07d10a4e4af0752f41f4568aa17a9e8a526cdb02590a0a6888550865742685d28a294558b30831b65384c883272574888791b62cd130cb2ec1b64c98a2743589310e4f414e274449561ac348870f227c498aa9221f45e86d3a429c2bd1123c13689859a5e4f50b0cea2248c8e888a064f44751311342ca289e89f4bc6149794a132b883e97a5a846d3d216444445730752242655530ce1)
(br 212
(br 47
(k 8 24 0x4c49a8c123e4dc8d8a68b4a22a39230f223cab8a5a0e8586d0aa122304db06d932a288504c956628a396a0b52668883c9231472fc6d8af1662b49918613268835a3213a2453517613944c86921216449ce18a30c948c13a413a4394f0b326c13a749562bc39cbb07929c8584e9861326889194f23c16a4c8ab174344538e72142bccb06b2261e42ace92162fc9f0ab36c32c8938425455c83a164ac8983aa3613293894a9e18691891a8207d49c851351327389b13538441c4ca220822548f94d1562644789a8fa514598e1344c90792362143190721639c4e82e9821ac3044c90e384648a691b484264838e11923049894527c484cb1760451a2888819962568397e2722ac5789136ced)
(br 93
(k 0 0 0x0)
(br 162
(k 0 0 0x0)
(br 36
(k 9 28 0x3584387513223a3249511e26aa68ab24242c1e4890db1d25383888a5684d4ad5049491112f3b41b4254a706d0c6534918ab09a569a20da14e1a4c48510e24c455855242504ad194324768a73843847486919229c4c97a099324748db15610e5e8751f42724c91b0aa32c908e91662ac578bd3140e721638476853932b28870ae1c4e49110aa5e88f0a73443b4c909a1f629c6b05eaca344538b2a465cc3c8c91c21c4419032bc599330891f612a538692723a45588595a0cb22434caf10e1ac2a871192112748e12f58506d90b1a6539331ce1e4358d102b9da2cc5699215a8c8750af192344e109a26e42c9185b1ce2b42a87122575053886a164c90719639c598af0bd3a4478713148505345eaea2542ad271d4648871192bc2acc507d2cc2244a89b15e23a3988e8c634c389192ba1949f06912a23a6d8c911e568888c92ca1956d095222989820c12328e8a5a5223a55c8d85eada39c9c8a59864c88ca22014ca84a8fa23c46c550891c49e8a4a62222688e908da4630c5589f2621343e86b0a24f44d4e914e344889c25a81f88f17e0ac7512f524838c129a5e44d5191a21c43c88913515e27c0c91f32474842d071a23ed8515d29a384658d12c24f4608791d22283ed1110b4bc65879112304748ca1544453125208f54cbf8fb3154b0e126aca89a9da10b192c28c29c208a768769961da4a8e71954bc43464a22266568b318a428385352d41a4989350b5384304c90e71f47d85f94e17e20ced14b25e6189a95a1565989a98a9384650725e4343c88f0d111c389490953045a8890412642549b03da2270829ce10e226c8c99620ec28a69d21614bc6589522241c8c90a13236cc540c9d)
(k 9 28 0x18a4892f4e4b49891862ac4f9072924a41a4bd0ca254272539732cc5f89f17a17e438db0fb20c618d25245a8498b508529c988911e42687711e0723289c92a6085a8fa09c9964889511e5c44d91120e484b494a1c217a888c34340bf11e1944a879252349da36c4d9711962d4a08a526a14e709112742f4888b50ba1da39c918bd1b6194cc834a2241d39252274290bd2225684889d2d230ca089514a1225e8ad2222d49a8e224e0ca2425393930418cc32822bc4d8550f22d44a51d11d32c26c859ce1361544f91e1da8382f5b523644c918652721b4910bd25446c4a48529441ccc9294d466447873ad256885a1a15e7091208896a73848a6a1f42fc889c21662364298a1ce574c112312c4bc9c90329a47c8d897a164454718f23641c6092f0e742c558a724c09b4a4a6a8e2b46b97320e46c7915d13a2145a8910c51e45251d1356048891b29a5c4ed10b25e5289790b1c2618314a713e46c2acc109d2bc708ad22243413a9a907294db05286289e3c83c95a1f48883d1824a9320ab15e2cc61a364bc5690320e5344a836a2220e47c599572229a8448da95a398568c30e25744298520e3054b11b062a0859a52156b288f85691e9382bc791c24c84d4992942ac608af1f4c9)))))
(br 58
(k 9 21 0x39c32ca59da8f848d2744c6495711e1da2fd1b0e729644d290e7434908af93d1274a48992141c44c9392312623c9491b20e97855c8912a2ac5050714b24e9785d4c13b4bc8978bf1dab485f93246ca6a3a15a21c1c49f1952bc868a736c15e499210ed4bca98a9a4646c48ca709523a5583c9b60ed264a511d1b6838768a55a41564745a93239c52a5215e5e98a0e21da938c90f28885f89920e2224c4a493757c26654c918a624d1b11127c9f883a3e0ed2fcb30b317e27c5694b206ad84c84ca96a68c19271a54cc6185fa064dd2f07d0792ba4ca2627e4bc41cbf10752c2789ba0654c8896a29a29a46c88931292ae93713744c47c9ba9654c3149aa5210a54d1d08713e30c9190714e2a63da4e1075747d0b324e4bc9ba0660a162165c53d2e25a4a089d242768550fa59424d070ed4d42244ca461b6b684c95a1328e83486b9328885e969534264cb0db09122244c91a725345e8ca912222b682756d16a2152914b474c134c2264e91b1391643485998a4f44456929213a97852a52222438538fa30c186578831663b4c909927c2fc4e51b3224748592f2224a44756d262132a48c0ae2132c496a1925e88d91222244c9793d17e0b6448bd32ce1)
(k 8 22 0xe7073a520c536d3509d504318571124c8550859324286d82253542c9504c8ab2744388598612a1c8568c31ac1a273b0a17e5d9651d234c30c539b6888caa0e224484bb15e9a8444953447491b10b23cc289aaca23689861a6220642d4510b2224282bd3553c2149aa821120fa4ea4e26a13a3e895264c903149939cb50a70b527c4d4990a709f2d4578e729a2cc558c3274214892161668d8558992fc17e7499213a9e89491b192a288d8559d21ec6586b26a6284c9b67085789386944418d070b53043450b0b3214534c910b5143052114d4d452ce106893e304cb0e1122274539451822cc5590b2645d8a291114541c41d81166222988d32723844c4cb2fc16a46c838ab1824c8913142bc29c9936ced))))))))
(br 144
(br 100
(br 116
(k 8 19 0x29e28a14c474db25e2063e8fe0fe6198907d4d426a214630d4524951545e8453125f4348ab27a21c4f97508b28ea28a392f13e8e89526c4744a5352265b8508b7045a3a5e90323e30d2712701d604a48bd26a614ba89557457c429531865544a9353ec554214bd13f474214ab17e1e4214ad1552ec27c49d751f4214610ca90ac285e84a9425b91d2148d87907a1545b8cd1562b4819313125c44e88a0fb27d350930fe154c309b142524a38c34f523)
(br 96
(k 9 24 0x16d4a454c63d2953ca282f3124fc1fd350be08450c599ce1363d848d491ce85842d4923c4d4af23a24e0ea24d2330a2541fd051232bc1ed3709f2a636d1303d4d42245e90526a2543fa3a29239844d6b42c54d2b0a12267391608563c938a90fe56ca1a5e14f24c43850d0b22c0faa68bf23242ce708b44c2149f1664bd1f13525e26cb58a923e654be90b23a17d032da3e8e738a6d4ca83e94929a136c78fe2924785e8530dc5f98502590a57873a7a07b5541f54d5cc136578752162150307398f206aa88a11e11e859292aa54c23ce71492fc81aba47c1d44e8954d45cd0513e99827c8929a21c278771662ac4588f073284284aa8ea1142dc9a90b2542ac7b06b0d21d48f85b8f64e83da46156274578a14dc514979234ac5350530c1f41ac448ba97a2acc498509b5348506a10a4e8c292311e3a84f94f5144751b15530a5fc559452369f8a194d17a24e4f8a92541fc4fd7324e1ad051271ce8191f3ec4bc47410aa4a8a53454d352b4214350ba2ea3a8a4b2a15a598e70fa13a5b89311f2ac27c4588f13652caf09b0d64c48f8fb06a24cbd1450fa1a45684109213424c268f228a2e97d2a4514b0842a5e228b091f16e3ec4d9372525ac4487523a40c858a69471ceba93561451450d1f46c2bc7d92b0ad2f43a89d414ed)
(br 131
(k 7 18 0xb08852bc5b97329230d2917aaa8950c31554cc4a92b26e8d84cd0b5d49f98912910a16e30c68933554da91b30a574ba8955342f45791f0ee254ba98925e40c6da6a216568afa7a29a1374cc558fa2fc1f4b707d2bc2bc499991424ac531331422bcceb7a15e28439986133524a695a0fa30299b4e2661671f450a9e27c5697a82830cad12a1a43e83d326334508bd10a2dd1d)
(br 141
(k 8 26 0x1523d8d727e514a194f0aa5543a8355245286b854a6e4fc978892325785789792357c3c8c328e27850b3229e958478ad47c1455246912a1343a8a508f2845d0a914229e46447a921335252f2564d84a92f09523c5083da0a47d890d7072246278ae8ed1a22947b42c2a48f9491424fca99895cc2a49317d2ba474a68a695d0f42a8750ba5541ed7512a5e826e4fd0530ac08a923a4f49886912e302aa8890aa20ab985492a1524988ea8a17a978cd2dc29e4bc9593153450852a52252aa86048942c57d451894f442d190d11554a54904b8ab17e2848933a514a49870a1292238ed4744749e9452ba524599434dc27e94ae626636cc1887156524458932a662485a0a2be4dc5b9f626e15e2f54326212cd582f5773ec508bf11e286a98559ae0f6525190aea8ec1859cbf42c9789348c85)
(k 9 27 0xa50ed14942c850ea5147d876a3e6149a89591f30c29850d4728a5b4898c2a3e4649a90e23a5584cd3f0ee20c4d51f1862fcdb09a8fb50d4f11d49c116574618ed24e60d7530a4d4818bd48c51d050af13c9b853d2b18627ee091315f3ec39c7dace27e44d9d1230919367393f11d4cc4aced25242c266c192944c555271471ce0d69f87f2f410a5e95d12a4a42f8ea23aa287da6aa18ad8a79335d4618ed1f62784d95f0af17527caf84daaa5149aa861dc3f85f5ac534b309f97a17a57a6e2d63ed8f2dc246568af14a1143a9af19f07273852ada13c8291e0fb4cc4d9f649c2699f26e0fc2f8a517620c1364dcfb2bd4331e24c515490275271762946893350c579490e624d7f09a94950c2dcfb31e1dc49ac20999cea19495ac2dc8b0baa8e818bf1ae0c34d51f11f42cde8f60568bb274274c30fa4acd281d49b1ae2fc498bb16627ca787d1e5491272dc23d3f039d4d2144fd0523a5e8414ed17530c5995e09b1e4b5a062ce29aa797d2e2334ac92928656cb08d723a9982b5453442bc5690329426ca48d12162fcc390314f2f55504e8a923c5354547c1845f88f8ee5546887d2862cc9f92717a24c738d74d52f)))))
(br 118
(br 96
(k 9 28 0x548b713f46ca390313642c2dd610b7434a5839d4d4f49b9270bf156534274a70e61e45789b94d4e4868fb27a4dcc58a3a46525a90555b46a50b159584535711611271a43c93d29aca89e9564282f45b85b89651c854bc28e4f46921650ca6834903124534790525842e8ab0420b4b895a1b52c25345b83921a0842c8d254856421a105a927a3490a5c4be82d15a12817ac49951d4355d41562a4478d113651c2aa9a5841a9bd0ab1d11456d1f428e42c9398927e5ad750f22c2a191b0fa6f51d26209d0cc51c198ab10e2be39854966066a18499362ce8590a13e24c790ab1f427c1995a1566d82ac8508521c6d84e92610a3e8350851e45691613a2b41d0b0ab2524979a12862b454d4d1942862fd2914e2cc49d472362aca9893a165249b8be14e1f665893152be847cad2721f47398610a2e65489f31e26c4496ea28a98b314e4bc4bc7d0552b4578a68f2206a182cd290d42e6514b691248c4984b2962bc1aa722529e83e8348bf114ca88927a548b74d42bc3a8ab11d2e62c82f95216e1c853c93256b386507516e3e84903f0ea4582148f9265398a27e54c3ec24ca915642ce70a71569393732a10a39c1095e0d2568658ca9365b4948fb2b25e87394d0e725e658c515e2f5310a727216e5789d1d505)
(k 9 34 0x1ce49c1e4fb0b70b71a4c393f4bc5e8d300716e578478fb5c46141a4db0a38d28283da5e1e408aa2b425b4535711752f48e8b712a5685b98528a9482465290a0f65591f1b64a424c3da0a28ebe83da5e0692f4ad05297a24c24c5eace36cbe8e20924785f0a508f2bcb702dcbd29497aa621a48d0b08547447c2f8b75151b08f84d0ba5c45396d23a36cad0e240c5587904a1f42743517a39c4a8934d41965b8c30f606327c5d46596e26a578a705795a61835b0a1965f93a14e9c8318af46c13527c478b70e625c578d31ae26c2c84f0721f43285d2362a90e10a10e5692a2e23a8514ad26a0ba8c939072194948f210a10a5b95210a49839d3928a10e8f89c92311d10aa2873a7aaf89e91b1d44bc22d2318c624538c31524bd290850f61ac738cb1862748f92f2b22362b56d2bc48c565336144bc930b728e4648591b2da5d4a28a916d4bca79375844a4a995926e51c47d4521aca84e8cb15221432d4740ca51230d351c9395926a2b48e89f2a624c859031ce558919611164282135a684cc851292ba92901a2c2ae81d09a0a24a87d05a56416eba99627a0c8a38622c22a5951754bc46c65042ada2497d0b7434294938fb21a10c698490ca1d43d16d07a309352f48904f88a0a38f64294a5243c97723a0e4548510ba54c3a90b15326a49829a4294a184b08aca8a0e49497d0921e45d8949524749aa5e0a924cbe8a70b9a363d9530e722c6995d0a6ab2ba86593e1743287926a9c8a491b30c2bc5298117e29c5d89f30a4f49a91d11b1d4ac92a07923a6149aba20a4af8851520244f95a15a559a211b1242f93f2e259cc5))
(br 130
(k 9 26 0xa623c8585b8bd0af14e36c65a36918a9a7e292a686d93527e2744f95d14a8383e8e60ba29c658b715a698b310724c739395549895b2ba2ac1a54929654c46c6996b14a54c9a97316ea393f13923a4dd2929a16e958479261266589f0b739c17ab3a162ea34d2709c97a2ac5b8b323a13aa48ba9ce3352f07d2d6136498a7a9229c6589f41c10a5587927e63c7390707d2945b8529962ea2149305b90a5e85299a19653872998a48bd31234c9a89f24e39c4e4cb3ec53c8588b24e4bc348548ce88b4a457a0e0bd48c838e723a4bc5999623c568af8afa6e39c5b98320e5b49389593a17a858b69294fc4a42a9b132a1dc958ad13a5d4b693166454c8590752533039c47a662989f2a642c838bd5642dc979391ce4dca996d24e2f4c304e57519aac9890d24a4549493562ac4acaf30e35c4589d15a1868d93f17a7d82166188541c6594e508246c7842a662ccaf37a29c6183d2ba07232c8e84912310b10a4d46987722c690498fe27d3319d3ec978ae986254bd0bd14d2962f4c195512a4fca79f629e4588c92b54cbf96b1864bc859ce09b3ec498870af30c39c9f045254564590db5e48c85e94e2a84a8a1126a28658959864e83f93715e46c30d2317e2964ac5b95f4fc26c5faee27e9987b15d1864f94d0a735c29c99a8e2666585383f8a994e5e8c317e938a98c30954cce704f88b39c919772a646c2154d1ae4fcfb5ccc1)
(br 94
(k 9 37 0x16e2a42b459d1b13e0c49488da1664cac93920e236be8cb29c15240c9389e94a5b4d097d5a4ac8bea72524435291755345f8b720e524a684b0a6428830a25649c8db2fa0d422aaa23a4a854a6a28e2dc6d93f29a4bc1849525249c9a9d2112de8538ea9980fe53a364bc9a8ad0ad2a4748cb61c0973a4b499910e10a449493120c44fa3a4a4be95908d94e4a53f0a718429c7503e6f41953506153c0689223a25417154c938732b24a4890891a4568b714a4288da9e5349a87a08942c94aba1334748d90b0a92dc7495d29e1d443065099a6a549a626a1d45285288da162a48530e34c23642a9e10e5789f12a564710e910b0db27a434a523a535a50e9654da95508a23a4a8750528a7126448bf15e56420e4487136c9382251d0d62bc308a518c2bc4f9271961ac8690b2dc2bd4f29a4291622627cc195316f48cfb06126611627e5495907a15e9796e1521ecfb29a574e70d295a3a43a98608515e8e8fb0fa24c5b8c315434a1f65b9032920544384b1866f48f92f2faaa84f86a0943a87102251d5541c88e9d24e49329e194ae88e85527226c8993f16e2142dc919d24a84e49791273841c752ac26c5784292620c619b60a708559c8f92f29e124de97d55414ce70ca5487382a89b27e2ad952522a442a161b65682ac57a662b44f88f89f0e95a44a87f15e458b4a5e112738738e95745343e9314e425442c8b2daa4816e3e90a5481123489526a1d51d2fa574a79492725381f49515a2acad90323e4ac1dd2f21613e838af1b639cc30c323e2ba6d95523aac81d25b94d474ac9f6ba98212e24c529352e21848e83312a4fc578cb1ce154289590ea2dc4598a03042914a94aaa0ea2aa8d8d30fa304693120e4ac8a48a5654266309d223a4a85684a0ea255751331244f84f94e1ce7d8609862ba2b50b152314a1)
(br 116
(k 5 21 0x50d4510a29c4a47d186348b72da1451a45b8726242883529a6d8ad0894d4ba8cd1521944a8c5)
(br 82
(k 8 23 0xcd28447c8587915e584b985d06d89b986508fb2dc2dccd13a9485b85091e9786f4ba942918479a20db47c5790d29a302918b71ec5342ea3a16e1b68f91d11d05396b2aa534db604ac973284688fb21430c83a0627a5cca2979272568be9b618c4392f0ea4498f0625641c9290f21748e94d15542c0cd030db2dc49a6a1b62565b91d1a2548cb0a916e4743ed4d25e23ec381acb72663e85b87d4e41f444ad61126183589f2bc5348f135196458978a92722ac45875344e7)
(k 9 25 0x224818af166272738ad13a186539823143080fa5b9822666d81f4509ce5ac4990b0db2dd451a628a214551451842166091605510a6d94e14e13a5092316e6182745796e14e274868aa9ce4284e9421f4890932162727383d9962bc308794d429a214559a5272508e726a2161a6aa883a6a26a3e8429f629a4dd950ab29c1866da3626a2aa7393748cc10a103e95e6187910a5acb693313e224a11660e45392b3042dd1b13d42cc0a8607d3044ea5e3a89f8851961d46199a14229c2dcfb1164d4c08cd0fa62a5210a1661ce274b70c32ac5388fa16348190722bd290b2464c10ca5d429cc50c50d23c8cb0c51743089519a2b4510e70bf27c224ab302564148392161849787920e614ba8cd12a2b4d11031163ec2a4e71420e74cc42ca71f61825b92f0418aa618608b70520e4ac860b12614890fb084554491692f2534a495a15629c611d41d4538a91f630c168390aa0d25083508514e284b68d3332514c4855186228fa0ad1d5350ad2aa184510e7156688429962662b4659590c2144458d11f63285d4c13125e443949156154a28850c22a4951493342dc4589514e10a559bd19a62829a60a920c129c9f2ea39c9984487d2dc1fc950a13342844387d31e1ec4b8951863051b0a12b4284cb09f20e32c4f055a664d44a8872be61c27ce72a42a439c54982334698ad2362acb09f612741c5fcdb1ce32d030a115a2ac6d92b16e3146688515235c4d93f23632d2f0c309539cd11751d)))))))
(br 156
(br 118
(br 96
(k 9 31 0x9b18a27c388872b62cc7d81a45e87d95e9195b266d4a0a2e6a78a389396d286918db13f0e22cc4792b4f45b8b298624ea9882a9e2d24f416a9a8d886a5213e20a9199616eab8938cca4646c5aa6213e2a45793f2622ca4dc95a3655c689352522cd2f0978cb1368d8c316629c5585498a674ab97526a3e89e88f26e4c44f8b318652c6d9432664d49592917e4bd4513d0ea2d49499d29e63ca595328a4d4ab93313d48c931ce52429c4bc9e9552be54cada4e246a384da9a2a49a97712f27a5344d8b31f656cb497f18ab69430751f4a785f256819590979491962143f85f2ce1bf1165bc3f94928a4dd5f11d270c32dc6d8931592ac4185b04fa065f87d29624e9ea0e1222be578b31fc27ca725218c5590a2524d82ac850f41644d01207421431059922368350d32b249c750990b40743c98f1225a829c59aba348368694c4166ae96e1891a4de82d0f2a4898a1a10a50cbd14329e2cc5e97d16e434a69312ba228344792b41a649cce94d2fa4a5590691b457da91471b630d0d06d24e2bc750f26f45b8bd09129a5953115a828be886a0a0da5a931252aaa2218629636cd32060855b459cb6a8a3ec9894f0458feaca9a0fb214c48751c453c7d86a1b69483a97e1521d41a8652ca40d2f04c8eaaa82992b1b62d2a790725e29c5f98a48c0642d8ab15e4bc5682f1663164384288a53d111492464bc438ab0e22f45f8c32d41c473d9328ea19350bf10e156b388b22217e6989aa0650c17a4f8a715a6193749d1f)
(br 90
(k 9 26 0x14ab298f05987e978a091e1e49494f094a7ab984d95e8d94926a2fc14a0b4a91a62bc458793423ec59c69a8a8f85294540c2a5810c32826843695326a236549811561e49ea320ad47c83a960a24a865ab22364d44991f25227c478cb2822fd0d22211f39ca187907928e86873a6623e81821d474d44987396e2ac4fd5307922297888a0e23e578a588fab2698c096d4643ec529192225743323088b2ea2bc0c9790963ed6d48c5645651f25e6a4c483da1a41c9a92315a4649505156721c8f8b38a50f62552f2e64445b9292562aca990d46c99047d2315a4646190e27c6988f0b22145e8478d64f4132aea220f249c69a1a41c34c5e92a0f22548688717a578a3911093144d089921a4ac2f55314a222358792828d826cbd0332a4818791274d459d070bd5f452c950bd444445594bc910bd4c424e48c888f20af0bc9192a05e318ab0d6174338bc91e5046187b16e0b70bd2f0832a42bc6127a2324a49188fa7e2ea9392f2562dc4d90e2824bc6189195e9b80da4f8875943a9552da314a28b70af2549a8a7156294ae85b9522225e88a246504a392f08f26c958b392f47c574c546c40ca991f2cc0d68f92323617e4393712a2225b89b14e186958b334ce1)
(br 84
(k 9 24 0x1ce10515e9f93e40c3147b0ad1e4464d30bf384414bd1262ac5292912712b52469a4e4d4978738854dd190ae17f4653f1191ce3084d853a0a49849b3255c948bd12b2aa818255232bc99049c79414ae96d27a4fc739f65141ac2942ac9bafe4c8ad26a27e2ac4f9f617a1884c81ec952525b44f93517c428f2132a78428a526aa28b3a4e28e48c559a68f85353f09f47ca087b1265dc4dd2f1360be215031574a416caf41c2bc838d317a5b85f85f9055fc4a89313f184b485b9573ec24e4c95616e47903062132579411a68689f849aca2b44d8830f61261ec418870d65e85389190e2dc998b329e166558930db20c3c8fe27e4a8af849a569784fcfb09a2cc4184a94e248918ab1231a4bb94f1263448697d0692646d92910550459c7b0b34bc838b72bc1062be41438a460381e96e27aa68b28f64a45952f09354c20d7d0855748687923c08326434cb759459c2bd651ec559290af5042695317c4dca694730241c9790d29ea286984c90a21c2295528628e6049514a2cc59d2f14d24c938fb47d1b)
(br 72
(k 9 25 0x2aca515d11ca68af0b218c708164d2a4e1fd272562ccba94f2fa4c49e85d444574710ea47d9915d1c255c57a0a26c30cd303da3e9a8529322ba1e86d0ad1ae0a2528ab206196888389360e2418214875941d50718f22c9a8a39072aa4bc2c88d91f48c8883a8870e4950168e25f5050ad136414959071561566ba6e1555f44c83d34a34c4291f222a68528ab20e22c53d372d20742b4871232bc4f82f34a4d481ac25e857828869294698ae90a22c2f90509a167164a99050594f4c49410950725682d09517cbeb320d21885d0fa25e2946507a26454d350da8c8528ba8ea194a086d2ba1b62944985911e39ca38892825742f90a17a4c9351968688c91b0db0b221c9905929423c950951ec36d070994bc2bcbd07b10e9384d8a72ecc5085070aea4fd1f2a649c4593d09546c46cd310612a5584190e0955952307514aaa8990751e41561689910e1c4a685f0ba34cae88512a46c3a8ca27e41c8c97515e9a826479434d1)
(k 9 30 0x1350a512311113252aea4c4a6905254265450ba32c2648b1a614e8d8e7025114264af02e9a526e4c89329a1f48d92310e17ea29a21b629c8f09193520e6f47d92713e2bc9f91129a4ca921a2618128992dc0a7314938e714a4c91104a8682b2cc8b214a4a9292245d88388c862a3e4c8ab26ce1534a092925e23c53a3613208f46cb717627c5981a0c5265230309c24a49197533212c7d8ce11646c890694f40b219c5f875059385990d2236b088cb6a47c5994d294165030a504d8c25d4bf88927a5e9232bc15636c9926221c5b84d9c22cc4f93d34c29c5589f0fb19c4490320e4f42f4af5241c226e938fb2062ec91aca4f4b69292325e45986225e254a493d29a4a42dc991e459426c8191f34a5e95936a48c45039c996641651b2064bc3c88194a525450bd0f2464a191b1a62dc4d94d26220c4793d2ba5244a8b344409b4bcaf12f40c7392b0a50a5464b324e166a98264bf27c15ea392a166ae85f91217ea2820c9f19612c3d90728a4a4359031664dc8d93d29c2243e8bf48c5d9a211f3142652b16e5a4359310d149c4791b1756242fc528d331246c9895d0d22ac5e8db12a8883449927c5d4892828685e8d7137246385670d623c7d93133a434bc9451664641647929a0c4229492ba4f5052142365e90723247ca08872526d4be8612aa51423248c8523e41ca291b2aa30cd10a52641e50d0a52ac2555d20a2ec9a85b98a0f4248e2232294478851192bc698514992da8f80708526a4493f12314a47c6909946c1a4bd0890f40e5892820a51a23c83d4442321a44586b27c4392708e46c318db1862dc3880d1560649e8bd07a184448922eaae905262568348bb26210a04b2461847d9192bc9917e54c93846cbd29c9884518a30c314bb1072ad6509951431475159252464988e128a9e90d068abe2255509915e8284c9664d46d)))))
(br 115
(br 96
(k 8 31 0x12b0565233143a84b2864d4938aa8820b448c6913551c1dd3713553cb494514f2964d4a19234a51f2a6099564fb16e4f418a50875114598bf0122245a865574564590621321d46d1593442dcbd14f50c568948fa2ba534a91450d448c5e8ee1232f4d38ab1265349107d98a49ca390329ab685e87d2522dc3c8b51662a42f49f15e515351592ae60c449bd2da3456915d0ea9e828ec4a9e1ac9996927a2b468a5e8981d5234c41951903143928a2dc4cd4f1b653432d7b15346449d3544c4652f0b4a32b393f09916744c2654f4ac072ae9673ec4ad3109930d0504293e2ac618af11320a4cc4fd4f2ce3eca68c64f41fc54d2b17e2bd650aeada2651906648546493059aaa4f461a86262574b508f1260b23ec753521941896e07f2445589f2524648285d16a1145b8d14d511)
(br 87
(k 8 19 0xa091920a604bc94f2b25ac9993128e5545b93527a2062329ea462467d8548295412ca51c948959b61522154d2fa3089783e2569e84c8a3a065a84bca52b24a56914d34459cfb0919f69a87d9372ce5bc6d94711e3444897514a4d498a1a8985a89b29e4c9421a4ba87506d11e2fca19c22662c94926a46410a4c8b51c26884bc8c8b72145a90d29414a9e852a0a5243a9356f42b45a9492565344ad0d2441d45a88694a3442127e14359c294fb16744c4992b48d11)
(k 9 29 0x9488698a5045096528e574559320771f61848892b2645593d2064cc9888691127aa196a4d41e50508b095a828f9492065742845aa224d4e107f1269785097614251c5cc9326a4bc3f85a8ea26c264bf0f61265d83c93e6584f87f17e2d44f5331594bc4794a28e47caf92729256c8192f0f654c388a110a4d49e894a1a174479a72a4444414a28912ba505731521229a91f00e294ad10d09944c1e4cb224384529431a253c4d5450854f42b55d2a64bc479a70fa22454a32067264488cb2f433a5a8a50992223c8a997a465230f256c548e117a5943095326a554a08b544ca196714f4ccb795f0b34ac9e83f88b29e8888290d16a3ec8f08557455882a3248c5152f2dc0fe508d109a879244a511f116434bd0cb15a4485f91115c1421a24886d26e136598338e2b989997a30c3e92f04223c248479123a82fc888712fa4bca696518669c7517a414568890852ac2b83f94a4c83846890e294a1888a6a4344f8ab093a2251c9991f2464bca2871264264bd027d351d4ad2d41fc258db09a15c108b514a4d4a9059a2222452847a464ac3890d1564143e88b23e4643f8c313e2a42a42a4b50fa294618b307923c9924c0ba48c3395d1b64c80e94a116a0845a6a11e4bc3c9050fe4d4529261165586597a6285489900e0ecac8751124345084c8ce1246283d2821c25a8434b54449e888aba0f244443467232294a09232145e96eba8ac85b43c8ee5fcc48e11965a4a78b9a4e17f2d64c8a10f25986b2868f8659273ec47c948cb29e49c35a564d4988a6935464a988c9b62ba127294afa6a4c4ad27a2dc3ec464b34144652f12b28648c2d58123e24c9a83c96e2aa1a4e10a11fc5e5190a520a568958a553c294214990532d4d10a12f25acc195307948c598bf29ebb89a9192a62dc7d9562b29783f8ab16e2b5314453f)))
(br 112
(br 159
(k 9 31 0x31462959214d698128e5949e97554c1a51109929a5283aa0a0911a5491270572953507f15e1b65384117615c289050d22284886226a5d44a822a9a1645d9291e45745e4a72324f84f88daa624844447d353124a5791842646d045246294488690f25241e5351f4222538948fa5e824e828d24f463d3509914224d5314e29424eaeaca4c44d51f1055dc9495208508529c21c8f16e3a41f4a95745299a12714348c598ab444c096d09a8af14255d792925944a9a52fe5b4aa93e4c49b92b16546cac8a9b1247c14d2908caa64a53d12927a4dcacab62baa389a95d25646d772d446c5bc991660d2ad83ea8e5645a8a6a524d42651113d32ca184c9b620a5b93114347c47c9f5ac1b6889433065fc828a6a324f41074657354c5e4538bf286414b5a4e11354c571794c49584a55313d414cb91f1a650d1b26e2e64ad7753c119624a39324c49491b11b414b4859a224ac9ea5e13e4d410a88aa64a4b5889a8e15e9789796626e47824d1155427d1f05746c4d4ab1652229e9a22ca32c594b9a2659ca78af20e2dea69c716629aa98a9af224e44d3708da262947497a2362f56d1134ac5952f16924e94889aae226aa8ab89395328e8992b48c564a38b31b65a51f11f12332c839052b624e978af12655c8c8b34d541)
(br 105
(k 8 19 0x17a3a85d1561e4598838792842283109217a308ba8e907a114508fa1562dc5781647f29e49c991a22fc5544991928e5390a15e29c5e93d19449c9aa8a4142dc3e93d20a49c5392308f87a30891a260c25e83d8450fa5144f8852aca90a092254c6885cc852a4618790ca9b851ca922647c918c313e1a2578959424dc24668ab22f495444838b72822545e883abe4d4a78ab15e17ea389f14e28e4986188d8ee5fc959372468f8be9350bf46ca49592564dc4d51951423291a7a2ccb5)
(br 141
(k 8 20 0x142a39075ccab0a12dc9b87b17e23c54d2f1a212f59c9495e106618b28db25e51ca9a820ee9189b9235242625f8b72265cc9e8c32862cc9587b29253447a2232c20eaf9412ce4149583fae632c5992311e4988897717e26697897a5225eb28839860d653ca198525ea085fc459561643a8af12a1b4498a51426297a28a53c8c96b0f6504b298526e50ca4a3e06951c9994f2ca1ac1ed4114736c8391f1a2222a489b865a46978b304b4ac444c78af29e5b84c8bd30c3b)
(k 9 27 0x17323e49c47c93a22282a28e90214a11a28391f4a4988a9a5626a55523048a6a246aea8e13e2fc2cc9941420a184854bd5530a36ca397d26a152368aca564a44ccb58b354c24e4294e0daa78b298625248cb5083aa68c8aaada10526a4bc4396b28e93a8a2664a4565275fc24c938a9252314bfa3e2ca5e4a594728653c8f96d4444bcbe9192264aca397f15549cd11e4124bd089a46504b594f06290a4445284f9421564886d0872d46886310630c2dcb3123525270a556c41d4316769c28eb394128a5ed1f0a14c41228f8470cb2cc3587d0a20a6748b72861a5351591591194d51f2a60d68993d12741467d67099ab2838aca622b2a784395951c61482a6e07d534a90a113e1ec4384fa261dc29d2318a07729c889b630a9e87609f49c5e56f1b652cbf9432be4c449cb49b52fe50cd196f28a48d1f0cd30c47d4d14309f49d0711f6fc49ca1893a0647d4f1354cc47cb316527a2dd375cc7904f90a5e8264911424bc59d0720612f2943e8f23ae27d350a38b24d48f92f3144444b1ad5a4618508b9922a483d061942ae8598912fe40c429a21421e452a7a1a22489791f20e5a89b92f20648c8f8da26a1228897a33aea186186958619334bc444aaa0627a4bd230b7a6e25e2d5115644bd4f14d11148c419432144bc889555a44bd3113d2a44448293551c948978aa95b2826049982ca463029bace62cb48c29a75fc0c553461aeab784dcbd5242646d89f1265245eb321b6bd842a8629225e614c096959dbd15f29c48d2b0db246445350854a42522c9432d44446d47caf))))
(br 109
(br 97
(k 7 25 0x528715343f86326e50c1fd5527a26e82aea2ea8d9292220ea414c10c114a1e88fa1a20a15a9a9a6048a3e3b90325e0d6a192b14e41cbd09517629d5d0d31222948892f20a5088889912417a41c28883244cc8a12ba2ba6992920a3088c8c1135294ae8a107a50486a8a17a4148d87f1b446c8299a23613348d372ae51cb7)
(br 83
(k 8 24 0x15d48c499431a62948c8575234dc2d90311b41c8f89591f20e3344345b11f236ae93326e48d2909583da4655c6b8d34144cd4f28e40c8396b5dc236548ae26e40d530afaba31448c5ad292a46687911f34c4dd0714a26c8c903594464b285e1561a64ca2205690d4dc53d1b1d240c8391f1a4889220b62a5350264698d21945f82d4144d91915a4151b10615cab8a113e35c4993f2da47caa952236a293112320a334a522222257cbe93728e2649112943447c888914d446c8c88daa652c67d051364dd071192ca818348c53a579)
(br 76
(k 9 26 0x14a4ac48c6925e24447cab9bf12f51d350910f2d88a695d12f514be86d21a4a45e81a55d2a45742146925634c48a0a308314608ad17a5643ab820ee46ca51ec10420a568a50ca20c4d8ab2445b85295210aa28428ae9526288fab2a084bc52b82448c19190a4a9a23eae94515d4a46b90711f46c8689193741481889705a314d0ee564948850775745053524c4f94f123135286a391b1264644d52f12f53428e8993f60c24c8d89fa3255d071074ac22697a064dd530a09221a44fd2f04da5e5cc771373044a4a90774144f84dd2926a50c818d354c4a48da1ab596d704c094d34e5f4ac8b72ee46cab94737626c8684bc7744ca9889a5217e8294313e4aca78698a9abe51448d192869ba661134bc9f90516f4aca59370c52ba8f84dd7313618c8299357c5b88292f4cc2dc8d96528a314ba93325657d5314550c1aeafa1a07746cd310d142604b39492964dcbb96513e4bca98d32be5ec4a51f286a386658940c20aa6941266604b69451055944494320647d195fc2da3c82beac869284488af95e2ac9786d2864644bd350d319441caa96e254c10a125635c8d9bd2322b29193326a828509072562564f91f2661eca092f26ad484147f20e5ccae92f16e5e8828c2122414ad0ad60511)
(k 8 25 0x829291375249a90d12948c8192b07b47c2e6a09ad18a5942f55d21a10aa68949a617a9f8951074d426a5e9d20a54a4791292844358915f2ae4649192b0a095e4a4a9a6e41c59d3f16e1e43a545177284c49314146109317a50c4d9051ae20a10a5e87912a3084106e2dc6088708a604ac89f2628884449aa5e4a4244608f61822b891aa621a5289f1d44148899a11b24c252df9194fc0fe8891347c2856f2ae226a189494f0c62945b9052a61128c91b136c18514bd93f26a94a8e28e9b93111f222535230ab0912f45f8611361244787b2824a4414850bf27c2ac510911d424c5091210517a4296e1566689195a2324443ba6aae847c7f12a488732ae54ca38b726e4a48d889304428d328a2225089498a28e4d88895a16e6689494a28e35d055ac8b))))
(br 130
(br 97
(k 6 20 0x11e48c4393349c48d571262f45785ea360ee3f9491074d441d11111256514ba95717317a9b90729c49cb30939824ad0d17520e2eaa482c87a30424d452ba1f51915713e4d4a48af21a7d824d7517a5acd30790fe46ccd)
(br 91
(k 8 27 0x43489ace2ec59ccb2f61968687302bc9959caba4637a9a8a783ea8241d3f1665482bc358530420b44785d2a5750954444984fd0d13f4bca1065952ae85295a12f28446ca395f2bab28932aea284c89334c264c506b0c50ee4c8531425e86285094f266428bbaea1f64f9410f634d5904515e2f4289d210a4584c937091aca2467d92926aac8b2ad628a168bd0b296b564498d322653c478b322c26c7b1592264ac5993720e6b53325e608435272ce1f43093727e3144cca11525ac4ccbd0a22ce9192f4c455ccd)
(k 9 27 0x1969785d47d91b1964c93720e49c4289992f0cc9b94f2643c8fb24e41ca09520668895759c2e63c83ca22a9824c334ac5ac0cd4116629ca7a7e1220cc3109184d43d24c9110a458578ad28a29c9f013c9317e2bc24c7f2645388b06227c1d07b09112626c9911e2b4658852363a8cc9420af2221e84f8f24a8548a12826685389343424446d370b397e26c9f86515e2d66b83483229e48c9986727e52862ab22b48693225e126b393728ea093108d95253829d6714a4c43393e2360ca4c9071f410e1f4a929e41c3889509927c888ad176248a38ad14e5744f83149948c8b09f13348c438932fa24645846c8512a308c526a748ae89109f4cca100c8690f646c7f15929c5849e88b48c1c5331334c424cddad60f62bd3709921c4dc910912663592f304bd08517a3ec2f513126164528938ad1162bc999421422bc3f89f1b4ac89f91b33448c748fb1ec9a8a984d49149ca4a0e24e94869a1a1420632852712a1c4a493515a24c991352461643e9792ba504388a515e5951918a1a62364c89f2b644c5f5071660b32649f9260fa504e91233ec668839421f607f26c2b8951662851b0a63a46990a10a5d9520912cc308a72621dc568fb12a0393349b17a0fe4cc97897932508af0bd34d1111324e4643a5230e94dc62844c7f24c1fc538b798a26c549422ce5e84594d4c42fd330a727c3a50713f20ed18285332bc28e88893a625745953705a24c579072ee4d57910728e28e938bd2324c457a9e142594328b315a5bc8c8bf26a26a83a8a1665152f09f31254cfb304ab)))
(k 9 30 0x34d590a72f4a08a514925e9394316e29a2951914b4a42a62d4c094d13e16a4393211f2d4aa85937a6a4c10b52ac1265744d8630ccd289529a2aa4f47b21a0b2558a10ea10e4f88b2441653121a6249391b1a65dc43943246a39550f6594bd90705daaa5d5530a6a8e9e92b0b2975294ac93117a4f46092b4fc2cc86a8217344c95955094ab2256afa7e1829e9411312f444d332360a148cfb16541c568710c2ae96e12227e4c84cada2dc5985b296464b28ab14f304bc9334bc286388d31321e4a58630fe1a6a688fa1a55c1dd551232dc1ac3f84a9821e46a4bd37a12a989292da2952725e6181e4953451118a11f17a3b89f0771fc698532be17c5394b2860a51862ac538612f4978a5a3217a4a86d15a132304b50791043488c8a592244c2d8bf0d21e45595e0914bc6311310e698d1444664a39f6030d6d30427c61932889bd1a22943c8890fa5652709114d6a4c0a7e0bd445290bd3a42d4254a520e1ac628ad252574748890fa5645e96e9a8a90122349862945595f2522143a8d14446298527e66945))))))
(br 162
(br 96
(br 118
(k 8 27 0x23a4341ac3316654cad15663c2f95d2624344c8fb0a9a7a4bc59a3642897a6626e9594d05f16e59d471974d44ac1a61ac868b7262b2a4e828215270b2a0a8dae62922dd2912923abe883894a562ae2acaf8831a663d1b266252b994921a4983288d8988be2ae8e882a5234486820d272fc2dc49c9f23c85107236498868b610e959161052fc838a725e50c5a8b323624c3999610b50c948bf2d64bca78ab27a23c4e93129a414e70ad2ce5345a42cd4d20eac8259332fc36d1b1332864ac85a5e10a1148695220ea589892715f28ebf90b32a50cb491b10b4345f1573ed1f)
(br 130
(k 7 23 0xa789d284558a61924d48c8979ce8984d0bf15c3582b8870e65bcb716b14d44c6316634c14c8d92b0f21c46991926a274428b30852dc4f92614242c9a97321a46c2b89913a52c558b323225e498e730c5943486507f2fc5989b23a548a988d98644c8e8899ce7d824c459310f223c9584293e126b890d12ab28b313a2a424c6192b284a74bca787b11e4f44d97f2d61cc5f9372624ac9490d1d241c8c91b17349c538979869989596726a464cb)
(k 9 24 0x2161b6b28c18ab30c5252916605d4a4b98b70b71165642843f1294cc5689f0aa16e288c336c328d204ea520bc4288fa1634967232ab8cb094a8616e4748593318647c9a8d25ac559ce26a08339c6593f0c342c5f8931568e8b99b658423e618bf2964d46da0e4c430d0d06d8c31a48c89546d5f05d1121ce2e9161f422d1f1b60ac278852562a51d2f223a898459962d42b5190ab0bf4748c97932232c5aa360b5474b71a243832e61a3a16e4a4e70692a4a7895aba46c54cb0a161ce989351a24654d06189516a27c838c517e2245582e9b626d1d1524c436d1b29e186858d14bc26eb288391f2fe2929a913085ad61a9371292a6958aba8e2ca4dca78c1ad651d1b36c42d0d13349c20e8f91b25654c938a130c42caa97d26e41d2f1651dc7d84d56520e584ab96f2265241fd2f0b527c30cb70d22a4428c527e2fc8da3a32c0775344a52f2ca254cca8e574ba9430b730c252a69672ea2745f9374645350b2d67393211d2a69385596650c1491dd1d0e65c4ae89d30c53c930fb2dc47d3309b17e9885751f5cc4bd6d0b712730d2b19508949d351531ae49c359372ce4fca19312664d48f8fb44c30a3ed1d2664bc61a7a13e12652499aa62dc4a8771868c91b4bc3b93728e2ca8f86328621c3488f8f61544a93d0954d4bb88b0a109947c9f11b4745688d9866d84d51309947c8e8c31692527d89a91d0fea3861a5e072b588e95749ce71530db50c619592965841e5270634f45585997e2867384ca261ce44c93a6623e2652f42cc9)))
(br 102
(k 9 32 0x30c8f883a26948ab96e23ea18a4a6e24ca38fb1054c49588286890b4bc42d072320a51b683a5256426d471051c4498858e125e5b84bcc922674847a1a4e856856a3e256648db0d213e4287b1592fca389316e8e88c84f96e434ac94925e41c5488f91e25e14a83a520ad47c4f8bf474294648839422e8d1050c851525350716e7085b90714a38830d1f15641c7d8b72262a4979d21921528290b0c320ab88951c226ec28d121a252748a18c32e22a49e8b70c34bc868bf1a28e8f2c385490310a1165c4c90a9414869490a547c2a49d11d20a838828e21b6324a11a20c316e8e949149414859472627084151312f49c8f0569522dc6486d2e2a083251d26647c4990325630ca493122674aea2322d62d42dd411a28e8e12664a44ace924e5cc7d90d0e21b68f86d85aa3a2a48c91f1a28386d8e116e479490b996e2b4538b31f62be9986d21a52505042a824cd2f13311e42c6d9269f850889192614868a4a0a34447c710c314908569c2e9920854a48923e3142249521a3a48c85cd7113a3a4999c20e1475851a23c8568a70c91d2558b707b38422d1d0a14cc5286492614e278278e153c2325590b2fc2dc4991e232414770a111e6188c90d47c2dcfb1a2c08ab91f504a3aba2744491f0ab2843a4690e14bc538509b65f43254d085294b08b08ba30642cb098127a28585052a1656894b8228e4a8af9532fa3144a8a72e2584569555245050d0a72be4345f8e10a52b5050a515a3a444a0e0851c224c4486d16a5c48387e8e87492f216474709860b8a0a648e2052aa64cc5390a1dc388569d224c7b133166384498bc92a1dcc296e1c2688c21051266488291e1dc47ce10933a4838949562561663b96e23e04723c93294a946c4744bca5232574a489383094717e8d96b20641c24d1f0b74bc2dc7b14131421d1d0a927c508af8a529ce10748852dc8e8c514227c538711123ec3e8ad1a4cb)
(br 90
(k 9 26 0x9392b25e15a284618974bc9910b1445299735227e658bf4742a452a7a4c413232ce729230c5fa1a09915297a3e061a3a4c91319639d3509946414261a0e09f932858a915a32c890a522651cbf9752fa5ccb59492064f45684c9ce564438b709e17cab0bf1865051b12f11e2dc2dd0b0c341c5591b12b2a6574b59071a646d1327a2fd29089584564d11d228229442c8da5e2fa4bc50a0e13f4742a9732662fd4910725ea184591e23a5b85f8b74c44bc7385096e24c52a561910d62543c97d2862dc9a907292bc85d49c2ce47c8592b2548d9272822365289a90e16ea19834644d4be9612d624ca3a962fa2d6b0a7a25e2dca5a5216e4a55915304fa4e9a9372624f4a091b13551c4a4ab0554bc47c55a7e5645b9d27082b44cd0b41cb888f10e2dc2fc5b9124c4a394127a56428e8f8b720e6583c84b9324aca0895ab25f52f0991c442c27e568b712e8e85f16747c699521412e65488eaf24c51b12f23e564708bea0e22c46d3d08b2fd29097a3a4d4b99491f641cc094b17e40d610b7434ed)
(br 84
(br 105
(k 7 16 0x20aa4a364d429d072865046591d11d1321acb714f05389b414b288727a4c48ea3649846c9907e2ac2987d2864751f053a3a5088389911f2ac4f8cb1c22fca593d4a42aca391b3447d88516e3142f84d46c9488d92627c9a89ea165f48691d286524ed)
(br 141
(k 8 22 0x26e2e86606620ea9a0aa49472ee5045282652f15a35c938e10898fe4bc449432149baca1262cc27aae25e858a993309a20ca39411a244caa97e25e25e35ca39370cced27e23c8f8708899431066d9734dc9790727a57c688fb2ac10a82a9a294415570930664bcb09693b48693116b26e2ccaba1625e8f89791351d671611c219236c53853a523447d90a1b6a686da82192ab8999da1c23a441a3e08347cab044c8755c8fa8e156268a38ee2161dc9883f11e50c26929106534a08ed5f45f034a2625e5990b1b62ac24d6511326e1ec198ad12e57ca98c609aa1859a662ae7d96e2924bc4bd7d16e166ab88308924c524bf13716e86883a7e2fe57c838b318a3b454cfb2ae1da538d117e4cd674742b4838948a79925b8870229927d899a3a22426c930db3a42acc51c229ca113d12f414cb)
(br 159
(k 8 25 0x2647693d2869b9332324d4498958b651c5595f2e612b1dce70b35ac9896e11e949490a12ae4d49597341c2dd271f60a15344a86da0e8f8bf0b722639d2f1a90e74bccb157171284a198329257cb595327a504978a726249c9a85b9961428f8fb3a43b44646d9071e4989050e6266979411733841e4b312f1b6748ab09910e89897a8e23a2647391923e15c4bd0510a2ec55992166528838992e647c93059a3a2ba89897a661ac27d7316549c8396e3061c28691f32c3a49992b14251c939772d657c6592f292256738649054649d073a8655c44ca0a5e42c55d8517341c5ccab10728629cdb15722632cb714123c2847394923e2ac999732be9b84c8a0a4eb585b9471712847d8cb3a44311d12b23e768ab87d41c2dcab8ed414174e911f324478d108f38450ca71f61a2294cb0c567)
(k 9 27 0x8f91d12f36c708474db3a447849a0e1c25088f91d132434384e92263ec9f107464284085051c227ce70e109f264cb11d1da42c4750523e4648394a07f0cc498d711e39cb99493241fc528c91c22e63588921623a20e939da1267496e12739c828b9a0e474a9873a861da9784150742c47c8711f23c4d4074ed2b42b441d1f25e6d8499ae0d709942c5241d0f647c47a5e5ccc908713e1f47d8b9a2674832d132564648391d11e3b4d392f2dc2b43845d0b729465887224226859272ca21c8694f23e3eca166426a839290fb2dc868cb12b414b589a9d235c41d0b1195f44a53d10713e47c73a3a1f698883894a9e44ca10b70b742cbb85b96651d3705b93216e8590729223a7691f1a24c52f61c20e4d5671670ad4bc8594726a2cc49a3e528db2ba52c259531664cc4991e15a739431a916741d2b05f32c36ce927a2168285351f4c42ae8293528639c294cb2162b40be21c74a820be8283a8984994214241d290931b614a6584b0f617c768e115a198709051d20e94ac9a95f24c508a09564dc989432163b50d0388819329389510e51c738db2623a4958ad5f4264829070a542d1916715a65447d350793b46b93d26249c4bd050b3a5e8585694223e7097d25229a8c9920b3196829431f64ac53c7d9432de57c4790b14a266829ce4f4414509430d242c268fb4a4438ab9b629a708949da13e384509d222639c708ed26e41d2f2dc9d))))
(br 66
(br 91
(k 8 30 0x1f5051961acb283911e13d5d1052b4988ed14d61455cafa7a11e3c9290620fe3888591208a8e8228ba132438449b61324152f06b192554a192925e41c4c93123a708c28e120a42cb48712524644494a0991b6ae98a0ee184569071ce4aca98db0ba34c2641d1c2294c2889082af28e9692b24f4265291f65082cc6590725613c508fb0d64c438b02157414c90a1384d88ed1124f42e6ac9131b6236ab873a4e41c44c709960f2768d8a7ac288e8622ba30a64ad24bc20a4c8399c21325088e9922367d8b2a1623a42c62a322164984c8a1216738a99432264f43890b1424cc6989341c0ce4c8c92864eb3225625e948e718a25e8e8c2a164c49e90503b93250ae22c824d1d0a22745696910b10b44c4c91d0b33ecc29920a1474611120a14ccdb09934c34c499c222c9511b15f20a3c88b1da1267094312b5342951d0794cc3b43110560426670ad250456471262045264529691a43b44a8db2250d)
(br 179
(k 8 28 0x3ec4986da8653c9992b11e236b889ea5e47c2b54105592f1f68d96d11650c4e932192ab8a08e2156a688da6211f324859ce25e629590a532c46d0d1a223650450d1d4646982ba4ca162842ad1d41c18c538a127a5b4af88e9432f6574818932e25b4899413249890d13e34c939d223623a47c4f95329e49cac93111242c5ad2f19239c36ca506710639c3993110e5f95617c688838d623c6594308f1965d84bc9928423e7494e7086d8899d20fa27c6b9131f65583197e1b6ab84c8e61b65384e9262a65982c88f15a55ca5107534384cb0cb39c2d64cd9929e1e4b48611662ec568a519639ca092b4bc36c499a68288e86da36192978ab10e414a68e111b32c385070da23e6892b2b22364c88d88917e868658b3314ed)
(k 9 26 0x10509f09d3252f0ba1767085f86223ab096507495a3c856a8634c3a4a70ad2947d8649a220a7688e8ed20a24c5295925242c708c517634c59a9a0b2a4e3829795642c9b849a3e156598d12e68d87088c95a3b55709393e1c23b4bf32c3249791d20a4a4938e11563143145993242ce706994e3a45d91329a464a188999242c4a91b0a19da4147495a15a3a4db0ba10b0e64c8e9314344708bf132174e7099192598be3a4709d25b4c91b640c44d070e957c384449a623a8f89d2ac26c49d0727c1fd4d11b21c36c7094d0d623c9587310e27c8690329436d570db50c41cbb1471766288f9661051f68e95a28e1a62599615a294649ce27a21a529472de3248191f2ae534a18e70a736c4788395a21d0b0c50392e253c528792061ac6d89d18a4d9072624f49585297614a568874bca108d8a397e5585725655c4f857cab14a838528ad1a257c768e121c3d86292615a69841d1317e46d0b0e1132284958a529a5242f84e93ea9846cc914a12cb30ad23c294768b350c13a6d89f0e1284528ad16651c498d129c18a1b68f93720a5588d99226c4a85f11e20a44c9f09b94e5082295a29259864926748449051c2658988cb2324a43487b0ae24c5f8ab2163844c8c539c8b)))
(br 48
(k 8 23 0x14d41ce12163b48288c8f25a4948931960a5264e704ca0a39ca793d12a0d48587d0f6196164858f25b81a4b73241074d59d2d20744aa5e16624c265032e632d611990a54643c93d21a254b48552524481a905176294598bf1344344d4e11054bc948e71963b45da9209944c828bf12a134710ed0a5196a6895344114a106487b0d223217c99114114ed0776141dd3509920ca48648aa64428435196194388790b7224324d112a5688f94d156254898649361c28286da1a23e4989798a1c44bd2712f2dce9)
(k 9 26 0x829d223242c8291b25e3a45b9293242245b8cb27a4bca097108a4a4212c220a508350691c48685914a3440d28d92909a0d48c90d26a344369c22e2292859291da40d350ed224498d1156504ac8592521880cac22942947683123c868768768626584c8528e2838bb0a4932708165293a43844d0c92841967485912726432919415991570708afa0a998829f64648583e9ce2c26188c8cb20e4bc352ec388ce8e72ae4c8d10991a25f850a361ce2ec6194d0e124cb304ca0a5c4a68a11a20d46d95a252538ab8871364649487d14e42c618bb112324a5149176768b71c229c108d21b6a48891a23240849b0c92b4194e911f254254829421c4628869352923b49486a1d22c82dc99294266708891923ec688db18a30c53861a3e2cc3b89314229431047a0a3a44d25c13e4a4858a19ce384528a71b628461895a5e4ba961da25e8f8bf15a32473856a1628e8696711e4f42b51914d284384e940c7908292b1261c265ac244c3b51f2b24645d48691920aa68828b702a2aca995928224c1e4db3a425e748b215a68897942042948708d1112528688e10ad12a4f4628a520a42c8c8d2738708e918a2542a87d0b22948c8769924a4a086a1a238ad210b32451c53d0514316e6487a20a6590d14d1a228444a36256132a59c204521a4143d3b40ab2648d91f1b650ca686b27a21c5f96f1423844487a948a9886870a362245091f1921e9d22325284145593223c6d8b08db1491dd3311f44c598a51072aea98768c915a1a85592623e388348e13a421ca10a123ea18628a12dc35c42d375dc4dc5091f30c47ccb0ad13274ce725c47c22513113252748711a23b48c8ad2ec20e8c9132ce2846d92b27a4c4868e940d81)))))))
(br 174
(br 96
(br 129
(k 7 19 0x1552326d89f0fb39c5551f07730c5388f1312c276a4626a3589a99650c9e847d3517f50ca696927a49c98a16246a381aced17e8688f91941c7487395329a8989882aa4e27aa389eabe50c49d1309b4ac61489a9a16513a73a3214949d070a70aa9a8998899ce1ce9889aa4e24e4392316715641cbf18d11)
(br 147
(k 9 24 0x64a524cd5f1a651c918b308730c51d5526a12a6484d8874a45584a96e8882651117a23e6196b2ea314aa9072a651d432c213148d1b0839da9e84397f23c3f8b327e254648e74f448d111295bc4f9610d356c41c888b34d42f4d71372968f888a62858948ed16e2ac4ca1a0a20b32543884d13a4dcc28890a7265590aa5b43e8618ab14e918b518a4f51911114f133106888b72864fc2c96a2a442c5b8e74d45ad850b70a3a52889232142a44c92a2528685a8454642b27390728662855ce7322584bc90d2465b498aaa1ce4a53d44c41c246558af916858838c927c4a5a9153192254aa8b50f68d96107555c6585e42a9652aa2aa98891b2a54c9a9070e24f93704d32447cab27a22248ca98c926a4f50b3b448c2164ad110d63149b9352d647ced27a4644890e2222cc770751962ea2d44f85510e594aa8bf87b18c9aa22166649ce5f8838d393728e54c918bf13e5544c97955c8d855c995848884f96511130c13eac9ce324ca8cb464594649536a486827c89aae41c9f97317f53c208444bf14273873a6a2228682093d5948d88d8c916e27c4387b13a15430d736a4b085399608b284439552f4284ab8e71864fc658bd18a155104598a117a1b49926ab6a520bd4a4738412322dca941420e2dd291221ec4393d2261868d87d23e4c4e9)
(br 141
(k 8 25 0x4a53f22241c9595f29e2fcb28912864dc53c4c8e920a254888552843b8cb13d16a5e8348cb1fc0f51f09487a62c5b53d17e5f4648e9186a4888a9a2263a45f8b5216254aa8912228689496d16a6445e91312a3a47d01a48b0ea2a69992336c9b8aa9da44c748274753245b8c34c42a48896d16a4146593d4642526d894a0a27e17d572ca252888c512250c5b54913d35c54c48943292252b2a0e222a6848a3e4dc3b50d1654646549496e2ca4148c9920db3a47d1131ae48d311492ca50c9e8b2a46246a38d712947c2fd311494dd0b21436c262d69912ee3144d1ae1ac8396712a306c289b0951b69b88c8db21c1f5130b33a44a4a7a0a25248c9b8bf4f42f4a490b1321944a8c520a2248c8e92444f)
(br 153
(k 9 32 0x23e2ea34d1121635c9b96105aa22a389ea0e265593525a4358bd32a3142c94319218aa490b0330d636c89a5229255c6296119644c3b97e2268386d9ae2224ad3d2aa1a7316ac93d25217c83a3221646489a6e2923ecaa87727a1f448d9b1ec36d1f05ba2244d3113116e53c628b509f4a44493d17e554918cb099464465432b67390a1194453517f0a7a222528582f8b7464b596112b2f485129534445312aa4d55310d2267489489520a1a49890d1da3eca18e91354f44c52b20e21a8f864935464a911f23257c919862b24648f94d28e2528888fa620454650510b43465836c3f48c1ad771d21368981ec5f11154c5e8c924629c4997753c4448c84a90b0c69192918a614aa891a0a252838a19f6216898899112324c8e923c2ae8c869a2227e858e920e29c9588ca3e32cbf0f442c8c90514e56cbf86babe2ac4194b1662329b885a9a4f4a1891a622ae50cfb10b0754dc6b1292322f86191927a2f4a184fa224d52b10d2225f8859052d635d1319626e44c57d4329a6fc988cb03589518a4dd5f4acd786d89553c44c57082a227d847a462265f9ce3a4284b98b71863b442d1325632d0715f26a26aac8ac8a94c4a48bf18a1b68c8e947c73)
(br 159
(br 57
(k 9 31 0x94965129524a197319644420e85a6a4c45e94f09ba322d4448750d28983a8be4ac5947d1a2216538859da25642d0d10b07d4a45705b926216478889b61ae2b87748c2ac918db2fc42ce7054ad642c0fcd334650c22285a262b244c53a461dd1f1231ce7d9da838965c4508bd1962feb08e921a62ca78b729a156ac92b0d2256465770d34dc27d3104b39ca1885a7a15955c869612869182489911f5645b94d29e41c42d2926a2164d5310912b2bb88fa563451113d105464959310a6534cd8a69328984785f1f45dc24ce726241c958ee0d639cfb7244ac44c9f129262a99431da29c2f90d05e5ac6a4445311074a50b0b71b644c104930661164a90d48c5ac499ce14e5f8359f607e44c1d48713e2fc629972863a51f11f56dab09ba0e222958e72462222b9311f62460ea42c76a2250c7d8e947c3b50d1350994445fcab44c3b4a75bc284749432261b68f8e71132dc9a9311961320d2508fb44442c5ba7a0ea17c658a129c6a4d10369328c8859052325341f8630ae53c4389316e36c738858bfa3243495932324324fb0a74f439cd159c7f)
(k 9 39 0x23e464858baa62314465350753244ad051534a4a788894f2a62b4b094348c4144a8912842b29493114ed488c90d2523e91309f3ec44415c24c8742c5994721a1dc7d88f8c910b23e565230bd414598648db4ac36d3123217a8983b51f1b641cab1d21f8859230a136c8f08f2164d48385ea6e4ac768411191f42b96e1660fc65841a463eca19ce2224d45a8a71661ac9e90d2263ec26d2b16e2168c850aa63a42ac73a0a4c4594c917c42c444db0ab3b4649232c210eab9770c91dc444e70e732cbf0f42da4c836d293147d8629da32417ab6a0a0d25089892a549a72d620ca59912d25cc548b759c3597918a5fc6b8b310b47ce888fa9a23e7d95b0511922643194d2ea0d47d8c51daa18cb20e54c4f54f1d258447c2cc8fa1625691868a9a2f2e88b72e656c65d4f2c232c74a5220e2d68fb522922ac7d9052ae41cb09733a22cc24d1f0691d473856a9a6a4a994f136246a18a118a3a4910fa23e0c659ca191f42d6d1071d24f4a7a6e12254c9e9371523a4628d10fa3ec82a261114f5551110a727c48cab1922d43e8350ee24639c479430723255307d16650cad86b1122d46299520e5cc9496e4f5191a920a252b6a1a14342c738ed16a3ec2f52b2524dc8f87d11355c658e94c485))
(k 8 25 0x1292165849e92b185534ab8a91295544d8989493144c4d729e28e86895a0a132a1895a3241c4a442d1f4dc4c49493d155136889da14f43488afa1071dd3511127a314a1859d1147c828d748c28e44c618a718a9587d29223c988a3a462622ae94a162bea188594d28e50c7d92b4dc55d0d0e7246a788291335c2aa5343aa62252a38cb112324ab8e925650d1f11341c2929b8c91868c80e1862528f91321655448d3d2da2568c847d2359c6b90708f4dc4a4ed13d50c246df864a324a53511f11f2d4629530c355ca79351ae988a791114f48d7d27412256485a8e4a49b9310fa26e478948e757c7d89ba1a28e6b91929e2ce838948ed17a4c41a9230ee554a49691964448394347c0d24c90d09f3ecaa9312164f4539072847f))))))
(br 102
(k 9 38 0x88a6646474888a0e1929889ba961166b8ba8db2624348c9371c2958baa3e4149484288588b1122a84590e244444308859423245b9c228255845a0a5a4948a949c40c9b90725647c558b720a4a58706590d15344ca48ab384a685ba8616e3a8a11233244991f18642c1c2a48fb2263a4c38d6a3e12aca943127464a693d1274a5111112b46d849d4916e4f4a18db2168384452928258441ca094f1522857513d28248d5512752442d4d1b650c12a5b96b14e2a54718a16ec2823cb74dc444ad0ab3a43a4930c5141554c290532c2ac74868a165f8d70baa228fa66024aea30c5da222cc989372865045f8911752b48f88c95942c42d850e9554658c540c9d22648c9595933a624ba8650ea20c598fb2ca2fc538b50ee2a44a8712aa2529e90d262ab824627c6d8b32be5baae594959332521d47da9a2528f891929232448d11220c927ca10835245348395a1c247d431653a4284598459c208b24638493931292184912ac274a70bf0489c25393e30a5685584294e2b5650ad10aa085096a25247c938450e151ce90590c9254ac8652522d42544e9d25b85594723e4c4489f615a2d4d144448c08ea09232624a43896e594418a109f29c5f8ad1522d4cb4fc4143140bf5246111126c3b87d20e558428961363584912e1d43a49d3845988c8e23445688f03b91123cc30539566d889011e9b8d724e349471d241c2692915aa490b2a451c3a4ab08f30c388ad2844645490b47c23e8896509e36ca080c22ac85594ba8952321acad07e0c650856912384504b30a14a4aa8388bf4141eca93246586288925241c5986b10e2d444c185112162b41d4891192d4618c0aca2ac5f06922c444829291861ec8f04e9c2114cb08529e38888b622223b85a9525b89f89f91f324488d10e2284448948e12d416e348c92a42a4829961ec384e924d1b)
(br 78
(br 141
(k 9 24 0x12928e2ccc58c32ae49c5048ca6e828224ab3a45b882a9a48c232504871190c34dd0526624ebb89b92b41c415290ed5b55f1570ad119325491562dc30c5594224caa8e920e4a8a990b4c423d1312b10d51c919571234dc9891136c2ea709a7306624b89532523249394722232d3d0db11e3b4d742c918549b63b421c4d0e1214bb85b942286648458961a6a98a712608b2dc470db20c7d8465232863ec538b313220c4995357c2641ae5588f166828829da2848889b8ed1ac9888ca2610e748478a114e6d8548a132416a4a4a09c24c4938a91da48cb70ed2243f0c929236c43824c7d08a31476875132444599c21529187695a096434a70e11da4448696e27a254891fc324324ab1532dc224648ab42c2dd0d2da2169885ba5222242ced18b5042ac9918928e114e90a3aa6898be2264f4748ed32d3f0a112656c6591106da923128295508a2843a57712a3b465855a223f83d95a312178b507b2dc988b69051d257c93931232a98b38a39562dcab8a713232c748be2ee54c254912da1ec748a49b62a6178a72ae1d25a8ae25689a9e13613326e55a165cca98918c95044388594115241ca795336c36c450db55c6597e0ab434598b52e22a443885a62464a08c497e0d224c6190b4a41b6889271527488598a44d1f)
(br 129
(k 7 23 0x282a693124e2fcc913224e4ac48c6931e27ca784297e286bc8710b225624e5f9322aa64891947534185311432629a89a822a4e52c9ea32888889b61592f24f49a9ce1c28c93126e2246da261134d44c4c947c449550ee444619534d4a489b18a384a083a8ab222385272ce1b69e94b11f50c5353714211f57d2b09f2224ac5088f1762b45fa268389385fab24c4b393d23e44ccb11313e4ac6493118a47ce9)
(br 147
(k 9 25 0x8f1191131da2468291e5a417d4f082a324a93526220a86aae1ce4143593527cb70e71fc9f8bf292ac8b321a53cbc82fc994a470943262132a48618590ab1c4568b726a4149508715a4a4a109a2661249b098aea4d4c91751922649490521408b244b38b35647089b1a2324949432da214cca321321ec948c910a2dca194f226aa8415290e224450898943654a4941232b48a08872324d49493112a3445096a1132645594f0e72fc2b4951412dcda9052da16e29e4ca6a30c414c9129464614440ed2fc73913252464429350492542ad4f14b30c5556914232a64a228f83d98518a554444a3a96286a08a5a6a20ab38828829c2ab888ad64c48685ac7d96e48d131052269e91f0750612645a8452624cc9a97e11141455c7090516e8988c8f65249e8445331ac5ac8308321c5b4aca7e26a3185b96610e3854339c5f4d38b509652c3d919246314bb96721a2fc44c919190d282ac2658699732be27a6184a9561963f94f0d347c2926189727c2ac69a962963184a8ed20c444a495709632c698419925f9430ab44c30c8294b19244c558a154d0704fa222225b86530a4c43849518a0b712a5a448a222851312943432413e5ba822450527a47ce9)
(br 153
(k 8 26 0x5342b4e744cba93d26a5642a50b0f620a91853d2923c3848913550c4a4ed08596e648314e710a286898d74642dc6d87721a24c99089a9a2d2a0a3e29aa489f9432465bca789929a286a4ac22ce559bf27c36cad13623e3d97d14224ca089f9762cc48c4a8a111e5b84d5471f6a989a986192384a390521ab584a8192d45dc7da7a1c236d1304a88ca269f8c926a12e359432528584a8c916e1567088f1322cc27d6b21636c255230992d4e744439c498738b71da4f8a0abe16e224fb0f64fc6b89aa3e222bb92332c132738d726e51c828db10d2ac4457f14758426d572a66a4167465111a642c4457f2a64f97e16e524226888952ae16e4785b89f10652cc188f24ca789a97e8c88c9052962fd531135ac2dd73069a52508bb99608261861a3e2a695a0e2821a48988f0a111e6d8ab1ae2ee839530b73ec5f8c90f647ce9)
(k 9 29 0x949c231454895abe5ac5097312955c2cd4d2aa2cea4889a6a56c4a464a7a2528587b1112465689491e196a78559d22567d9431ae4dc8c86d91314942d070cb03a96d48d411426a4948349d2324aa9072864dd1f02457518a5551f1d232c6ba621132dc5594b13e50cc195f10a4a4a4860c5f883464384a589520aa9937143524898ab41c03344d3510e52c648ed28659c9e8852525257310528441c55ad620e34c9b8d72965cca788336c44c44ce11524a5311113a457ccb1132be50d0d1575dca3843851c82a2220a8c8fe55c1788887e2fc57c9f0d336c51c830d341c55c5ba26222649434ac2e68888c96e50cb694f1965ace7113096434fb13d0e7444708448c912a1f450ccd91e0fe5084d8be1267396e11e8285348527c27cab89b0992d4bf04ca1651c7398a15a4d4738e118a4144f9220db4449a83d0ee2847094e1412a634cdd8b52263ec4f90b4445b95615a16ea09352525b47695215f2dc628832921922dd110e23b45f9762222d45049aa262a411cbf32d23173029a0e26a69889262444db0ad51c4446d919252505230fb0c520ce7056a46224548c51262d4b690e135444549a91235ac6997e1a65cc6b0e721a59854935222658264ab44c3b46489f50c36ce947d3f)))))
(br 84
(k 9 29 0x15313e2ce2268588726254cbd28e3a441ce12522844d48c94d0ee21c95a0a106648419131423a4ab16623e918509ce16616a508e72dc44c4f92608a658348418ab11f36d0728e22647ce9105324988770bd3843b48f08f24c42c3325211e91842d072842b4988e11d25349aa861c2254988e928641c5e96e16a2dce7129035384cb10c2fc2fce12aa5dcc48b50c621ca38ed10b1b65b43f848c558bd4fc3f8428825c4d79da4c4a783497e0b4254b996919670a7a10a10a4393f23e2aa21c349232fc658930db2dcbea8210b09336cbb97d16ea093208548c348429da316709812622f4a3a9a14d14d2143592a3b4319552828685b49890a47c5090b17e16e214e12fa9485044785717e53c6893313224cb387721a4c4508cb27a709550bf2d48ca261b6594258933a42522644397d17a2acdb14724cb68a12ce5345ac7d2622ce36c94a16434534952263a4c5049d65264b390d1894f45a91312a1b6a68ca1332ac6913649c12c772b65548392b16551c991293ec525410fb114438a3a261ac384b708529c504ed0fb32451d5307d13648ca497d2ce4dc488a717e5e83e90b26629ca11661c265894885a6641c2dd191d25049313315341c5989f92651c1fcfb0ed3241c4b726e9ea0a8d8658938af88932cb70bd0e44ccdb10b52432ca10961c24989592710532d0d09393f3854307096e2f44f90b1b652c628a748c2ac9989f19650c91a3e17a2dc938b50d22245385b8d6568a68a696e7684a47690e0665e859c9b90e4a4ad8ed1ae29c59a1608736c1d16728223c991655cc2f453d932ac43436c5f47c262b391f24c41436d4d2624a4a0afa20a658858bd2844648690527a4c4258410fa1c2414768be32cb746cd3)
(k 9 33 0x7689f9ce16e44c39d4914942c50c5513e248a18b746455d292c2132838ab04c9da8d8254992522c82650b1c43e88584a446ced5b44f892564224e70d62541253d16e154bd0992b22360c94b13e618249292841164c9132824cc158712861ac8193d03aab224935236464d8a22159284498993a426a4c8318990f62dc5f9553624d43a89206a314229352b252cab8e720649c74a820922684c8b20b28c8248aa13e3e89527a144e10ac8ab2824d4769491253109a9c22b48c959126049384ac895444d104ca824343588526a2b45b4c32521d49e9131562dc738951a24441263b8b709917e4d8b312e29c24c59a521192924c9910121649489714e41c8191e17e41c4f0ab252464a093326e51d4b02fa363581dc4988517a51d490b24a8a1a6a2229e9c2252444a102c8953845e8fa252285310898c396e52c5587b2622228d93d09a4a453c5f88f0f6428932067088921a47c388a13a4610670b0ace44c44c33095444aa93d0aa4d4e10ab144464388ad19645817e4c94f2a651cb28e1312c98185110fa1ac2a86707246cb28e1116b393d12a2ac989352f4264ed0e11daac8889351da2649f1111431962ac7690d2624d43e8850d6254d4a7e7387695910e4d47388b0e2448af89f5f421c5593722627c9e9033a412a27d1120639c4487117a1d24c9862842824c8a49032ae50c8da1626a7086b27a3b45e95918621c988ea488a385f9a621634d0729e232918af8ab4dc3b51f14b30c524e71111313b4cb089132464a493115f41c9511f222222949431ae4dc870770c220e8889314239c8693111944c19d5925225c8f8cb1760f88b0e11664c92929e48c7da222fc2648f2d6584265071335543b51f13550c2dc750ab1643e82653524444cbd21a1229e8709423444f49a8a115647c8692b25244847d1139c2dc4495a4c44a54911132d3f0991a60fa709d240d81)))))
(br 180
(br 102
(k 9 28 0x4a4a0a8e41c8c92f2da61498897a7a30a4c482a1a1074a4988fb30a3a4a99495544444cd412168f96523a12f30c1fd1d1b61f45b905064a067d881a9e50c5350b16d26e47c2fc97a2250c4bd0b18a34430ca520a20a7d8988fa41c8ca662163241e51d4f42748294950432c3848f8d120e8891911d4f430d2b14a50ca70a3a3a4c4748cb2864647093d26e41c8f8a6a9222286874aaa31441d0b1110a941c8591d4144311606194e8697725e26281881a7a2746552b11d564565531a223ea091916527aa4897a8693aea4cd491d25846190716e314528952b242cc28d12864dcb290324e1c242d3d10550424e2ac6194f2561a4828b72868899530a584529372aa3a427541434504baa3e27a8c84449d20a30c8587b26e2dc8393d11149cb2a5207904fa1a47d5712740cb292b2a6564459955d41e52f1751d2b88b888b4f4949411525251d6f41e41e51122653c1f4db2864dca090b61c29a8891d16624e8286d973504658afa8616624ea996e24c18a8e8952324f48690524e898325732262226d9a32ae41caf9434ac30a4742fa22524dd9a703b87e24d5717e47c36c8f05332ca189f0db1f47496b20e54d3311130e5249396b20e978428648a513e5b90d23e2fc3e8a925e15683a160853849395309f41cb993d0a52b447ccb16613ea18e929c196a68850921643c99d2da5d44489530a41c9e9550e22b4d11113ed3f)
(br 84
(br 186
(k 9 29 0x29a2497d13f39c2e949019926869192c20523853d0738e11d2324478cb23ec9a8210a3246d90318251c739072561a43291f2fa5e8708c90baaa89794209225e5e882afa6283f88917c1924a92f20e49c959412325ba4ecaa9a4754d505052163295b0c997aa985baae29e5294b3520a3a7ea088fa9665cad91b59c05ba9a9fa825ec9895314149d7914140c4150d15328229e1ce4e96e1c2528c110d59ca58829d242c4150710517c97a6616ebe88d8a7a0a27c739a92fa47c869275245045788f2da17c9f92f29eb089592726242cc490d0d6b284748590a4ac978e710e53c52912161474449493125dca98e725e21d55131063474a111d2542942485f3144bd191f44f423a9e91b21498885abe3144ad050e120aa49532325389e832d130cb46c3c9553848c90d344554738ab2be13f46d411473a444d3d29250ca99f616526650cc99671264bca9a3613f0af4dca9a3651cb714349c2dc8cae613d14a54d1b2f47394b08daae7d8c113f13d4645051d41c23a97a0619f504a393724e50cb88691c246c175a9182474534a547c3266a4ca94d0664297127a51c60a9223a41c8d94d55446c5052f182628a49570db46d0502dc955345f9892c25548291d434ed)
(br 66
(k 9 29 0x10e2364ac999b620e4f8649ce47c3a50d1051d225e2cab59031249588da1a17a9e84e9564c45951d11d11b5044cd3d2c2274c90c923a20e768e761424a363244f91f2062b4688a729a39c9790d19644c6093151c0d2648e11ce4a84752b07d594c29610a74f46090725e29a274b09333b48196d2266d8d694d1d25b4475051562f4b88ab90520e5354114d324b0824a62cab5223a2f4b894105d21cc504a51d29a50c9b93154c6148c91d1f63b4988c95248991f03349c68864a5615e30a5ea1a196474e711d27c28654ced1b639d6d07d25e4648992b1b60749e91d21627c538869da345651851823143c8c940c1055047d2864649e90311b3b46890e23a4349e92710510b304c299221c8181997a61c70aae13e434b68949b640c9b89b9924c49e8bec98858978cb46c930ed1963eca501dc959191375054d29413e8ea0a20a9393107f1da4c4448932162e649c498ad5048eaca2567d8478b326244d3d10b20e32cb0941226435852dc0db14c73a663444380a68d8c112634c5bb265e86899229429e8992f0c946c20cdb29240c538871a23e94b11d4fc2dcfb554614534d124e4145b44cc7d50449d551f629ca48a698a206ca844cfb24e4fc0a5332e25e4769570af0fb55d4114127e83876a5e5351d03524e53c9590326629c68876a7a614b6a3225e39c29d1d2864349e88592698ace0e127c1c94921a3a44a8c530a5b44883f27a3ec3a4ab05d1f627d1d14e21ca1)
(k 8 27 0x20e828931f623a5b84994e52c29cc110e27a474c9093344268c494d3b421c4aaaa2925e846c7b10e2245e95a17a42c708ca11b27e9e80d20a674c492b1f647c6581aa52474a594a20a15359c6110515a539290652dc29c9521a3043ec948713144f4939291127684a86518a3e8d10fb0fb0b74751b2962bc474ed2323443e94a20a53c7daaade8254fb28410ea6849c8729a95931504b592f2aa828a09f65f4648d114e1ce858951422aa2268293729649cc295f28e1a2859310708d2a08fb14e9e84ad330f64dc508a39ce20aa092730a868a0a3e1c24f44f48592f4154911b16e504ed03b4a5535190959051f65b80a89217c2294b24e41c608609ce20a534cb0a51ce3858523e28529030a9a1f4c29611b63a4a49311f61311ecb08cb20e3a49f9271f65255510e62832c4794a14a978db24e464769312922846485290d5556d2741c24a85e98a29503)))
(br 66
(k 9 24 0x5b4b78e93ec474db1291f44748b0fb69447d4f03eb2631451cfb34a254a9a26222538d10c514d1f64c462ab22166d8873b4614aa9a510b474c9a9216e34c4d90b2c235cd2a0a27e2aa4152941c4148e9294f412a82a322264649e91120a69442c8f9da9782f873a9e624db95f34a5944f8b70e70967d87d2a661c4384f94e34497a561652e2949372564bc9886da9e11d22d1316b266252a79492862168f88fb2a2666b95f26229e9b86d90515697b2634a15e5b9f63451b1652624ac8f91d0e221a6291940c564751d24bc6487d27a5248396130a8e888a1a53c948b695923247494a9a14e3b5650bd2544744507d55428e41d3317a4bc8c9672163b5050ed2526883b4d30a150c38953136314fb52c17a27a6489f2867d85bad6286738a3a2240c5ad532321563e8828c914c475490c916e2ac4fa161112ac2f50b29c5552f0c521c44434881a7a1ac23c8716f1e44744513143442c99a0a23a6489d088b0a435290b7314ed09f34527)
(k 9 37 0x1cc284c30c65544d8ab0d229c12ade87524414d4f1f62dc1d5272525e4148a59191144cc7d98a2522548c90d224474888871b62dc4aa7e0d65689486da3a3e89887d122328d10ab34a284aa89510e30c888b712636c6494d22c2f47d8999072564f4819866945b85ea4e20a8c8828b324e284692521e4284a49311051c4b692929a1e4c906e2064649888a126a781c8a123220c1f88f2521e42e89129c29d3f0bd0c9474989191f44488c95a222414488890fa3284a454d1d554a692b2924fc9e903216444488ad1d414e3ec3eb7a2665b98a3445505ea620694c50d2e2344c290723a4f43a9492520ca23a3a9124cc569da09517a2a98325e57c55832916286b289ea0a244555290b73151b1312226a4ca89120e4349f9612925b42968f8b708b44c252938db1869885b9114147d9075544143aa7a4644bc959292da4654d13112a20a648ab46c16e39c693149d0ed12f474af91f2864ac98869474c49b33161746491f2263ecb697728e594a19cd2a64bc4f4b989b25650c9796d534a78292f23b4b095914d3442f50d13125ea48699132924f4738ed0db4c4979435542f4978caa581fc859552745e8a692f0ea444c9922654ac8ed4144dcaf94928e23a9f92b2a61e48f89d226344889952621943124aa1a05593a1d5310f2324cc8ed2a66150509558417a2ac9789f20a8eb4223aaca4e2161124a93d25615a555272920d4a18aa93132414e4a8bd24e8885e8e209526caf11119503043a3a4151909d31575))))
(br 186
(br 96
(br 147
(k 8 24 0xab8cb25647c819231f627e40c95a86aca3a2d688854c4cca193d40cc4a3a2b288aaa11d585671532564f4a78ed312445650bd2a411e5551159c9e8c31f64dc659432c2918952ca56452d1f1221f54918a17a554d39830ab2967695f2d62dc89a1a196564be86516a314c49493a4474888b54642b259d1d2224fd05111644222b687d192244aa95916e69caf96120abc8a48910a4a4639cd891f26e684cc95f123584585071612f44459114962455c919daca888a0a2163b448ce714952c66d110721328284c8b9a9222c7909d57c18662485932c889191320e42ca59120c9524b0952b68bc96e20a74847d331d28e847d572c214e659030cb64c5cd4910548c474b71372f422c738ab224648539d2aca6a0a7a6a8895713f554d49590c92f28183cb322f2659431031867488995226a95848d9552429291aca17a86873a3e4f44142fd1142d31)
(br 153
(k 9 33 0x859a92565497d4c4215592a61372a68e8aca0acc853d9325e7699114d5e48382a4a7b2657c91a6a3264d4bca3e3362a50d1352a644854d1d2e229a888c323e5cc53ca195723a54cac9474d4990fb326b08325571ce4c439d2315630cb9814a229e854859a225e454d5931e2bc8f8cb2561449b93f28655c2a68898f15e2d4ce92b19647c9f9bf35255cacada2a6b0847593215190a9159444d0842a3a23acc8c508eae2a1854b2227a674ac9235844753521a21a4442a5315e44752f20e06a8584d4c94646184653726a534ad9c727a444898bfa7e53c7d83dae611e1423f8a91562dc598b397e226978c339c226ab9231864189790b35c3252b17341c658e60e72ae5557323a4c42a4bd25e30ca191947d6f1612b24c4a193508e8e65dc549b62e66488398654c3ed3d3a4246b98ed14330c9589ba3e222a39550ed22247d0d262073216918fb26e50c838c92565ea92465071ce50cbf9612aa534479572924c423cb519669c8685f8ae35c57883a56056af8afb1e2624f883a9e2ae4452315f05607aa68a6a165e4b08a9aaa3145e53551c4448c9494bc534aa8db1da664bc94913e1c4b58e725e1fca191947c47ca49712c25549893d12a25e39c8f96126a4f51d2a439c1fc4d97d2ce4f51118a50cfb12b1423441f4db2ce3a4415792c21a6aa9491494344c45f064ace524ed0a11924d85098a23aa191921444ca797f27a524828ad1864bc83883a32222958888ed0ee4651f10b2329b827d5f3ec60d731cd4b048d792869a82550d26e50d4d2c221a859550ed4f483897a2639c5e9311d21234d4c92561362549a92f27a8889e8c94643266497d142192ac9a91664644651f0852a49e84c4c9534464b51351d451d0b47503)
(k 9 23 0x29a1d29e9492461c48690b26e50c4dc9ea322b226cbf08714242c5e90a21a2f8549434c44447518a0a74dc88897a3a4ac8ca6a2fe3b44353507b3eca1a3e2b24344f4a90a92aa98868a6a192564988ed1a28e8a79592225850504da22434fb2a6088a9a91898a5617a4c53d2c218b48c88a6a0d321688a2616e4ad7311332c44442d1d2c24d45bb1eb78888ac90a4f50714d15241caa8ed2de434b6931524222bc8a92565249e90508553c414a70b54745bcd14642aa8894934a23a2168890a314694b7a322169885aca1ade9a8fb47d3f32627e2b22164ac751524651d2f211d44430d1918b6fc3ed310c336d4d131352ac9863445e97929e324b2b3220a41cbc90b29a9b83ed1d2223a4b997911922217d4d1ce41d5313111117d0d2860be2d43aa7a23ab084f5232624dc8c95925e265492aa07d2f23a8a721a4646d8ad98653c68a6a1535645252f27a4d4b09da2c253c888af9114acbb9372b2e39352ee62c3b9532aa674c78e90af55ca396122235d1d11d2be8385ed1d26a4c52f13523a3e87494922286afa083ab2698fb29e52430d112f20e29890d1ce4bc2149b13d3242750514917a3ec988e729e4f4538fe14e20a7d952314a1074a7a50c9b9133224343b5351113244896d33226e8c89b93f5e44ad0703aa3a4451f13d53c5c5550c9316b088891f5240ee6190318a50c9e90b17e44c2d52b11153d3159d4b)))
(br 90
(br 147
(k 8 29 0x76816e44ab24749e90d16665b92112a18a0a0e0e49f991026c9aa824348e9122cc28b1210b5251b2c217426aa48b72363149914944423a15c995e429244a324c44909a892688a50439325549e8e4942708435490b72229a83119629c268ac94209e6884391d224434af8d114aaa8cd0a39324284c8e14649e870a623c81c29a931444b690d3125649e94124629c448993a45049f991141384658e93520bd4f42f5552daa49a121a11d2253506b292b09192620872f47493e044a36a096123247c818cb26a13ca50359c23c86248939c4c8b30ed314268a72a416723654c55a92684b0ada1f4264e116e04923e40dc90890c468ab21341e511262284505553123a48c93d14a4e88388393d5248f8ad0a95e44c87925623e8e8cb11d39c52497ab22fa47c2654919625e2a4e74d458439d356a4988768c31968c85e8e743413232d3504f254c4876a32132868bd44426427c513a491)
(br 141
(k 7 29 0x27a548c4a5659c4a9a9137286b39472ae53c8f87d2566a476952505711423444dce11711e44ac9913d694bc8bca7e12f25654a6217e4c50d05556d50448ce12622ac3c90d524124708bd1da888709d211d264749861c22a488861a3a5e48f90d3342ca55c68a7a4dc8f866a7e57c959492c226519)
(k 9 32 0xaf8ed1422943196f13d385111114d43b4ad11d32c1969f87b292a189f8e126a8f84c8ed2ac4fc97a0e2227482253530c2a49a96e13539c888e227e2dcb792f4dc0aa8196f20e50c8992b27a27e8ea820ab8f27092f2461ec9b87111d2dc9e870986504558911529882153f11e1ce65848a621ec558e91868689f89782a48921cb7961474619491da3842651107141c2dd371111322ac4487b18654c919d25e8838b31ae5bc2dd3712a47c278bf226264ac88fa2223c41d412921c29889e91323e9797d13f23e5550d073a864bc4790d2822fcb782653f25e4f5111115246193148d0b137070a163b43b48516e5646048e9322b28f84cada2a441d410b732c604888cd5844f5494fc619654655321627c318870ea144b894f2d62f49591f2622ae7394718627aa18a1a4622639c55859142344618a91c242c1a949262c489e896262504a4a5e25ebc87385ea16464b08d11425e4988792e230ca48ee5644ac8591f2860d4aa93223a47cfb11e24647ce911d0ee8689a90b07930c4d49d1563022484c9a61868c8a717d3b44fd550b3a329e83aa623a40f69a9592624f4be95509948c4651d3844649e8a5156524d109e9c26684c8e127a3a4a14454b070a161c4478ad2e657c428cb20648c25e2cca793f38461a222a44bd5917a3a47d8918c325e69c59a3e0e12e62b4aca3248c65ada17a6b870a6e282a38708ad9322244d50b1d25649b91944c44c9e8388e14449b9232165b44c9ce16744c919592a63a461aaa28e1d48fa561d29884c8c30ab42d0d0ac9422945e85d1220b70bc9596128225c990499863342c9432cc264ad1a225e5487d9432240c62b25049595b12a2ad3f2dd3715922216e25d3515a4f5a90a9a6e3d8a70b717a65a3a2864bc8187127a2a44ad1920e10a47483a1615a30c4a9a91329190d11d4441528389ea222dce13b533)))
(k 9 27 0x29a50c6287514329460d0715626e648539c211d262504d8a9653c9e8a94bc4f497aaa11d384889d214352d0d0a729a26e83a0a1c23a4828ab20e3e8959031a2658a391f20a7d8b708613e42c30d1111115a8e8d711d4bc2dd072c22241e441ca91a29e89891152423a4a9d21591e51f07d12f4f414c688cb20630c85a0e2068e8d72c247d191311d2475550e91313848ea1a2aa28e8287550416e4e919156434c50869193848594129227a5348694928288850a0a14e6d85989f13a648bf11d2e2568568b7614444fb0e1344550a11864f4274d1185224548b71f62e2464c92953311618614e4e8b721625444868a3a2fc474ad0e1214274c9105244434ab09520a27a64952152244a5070905244428ad04b3a4464d12161224484496e3248b1ad04fa62868a510e262aa9850873a45853d1a227a8c9491e527047a0a083a0a55a6622412a3e9110ea49c4496e284464c90978fa98897a7a0ab4cd0b0e12fc42d6515a29414f5352316b4f45ad31256222a08a0996282748a0af25548b10b0752ad0d08b08b2dc5f84595612a5289f1928e85090d0ab524215311112164f88913d3a4414ad1521d2a1883aaa32ca71113ec2a49e91d21a1c4569a29f8bc91123e1948594118a2b54d6c4314a11711f4538649162e212450a0a27a36824aaa362388aa9d20928e824a1a0b268889059149186348214ab384384e90ab35c5350b1191c29e9552621443a91d112488a69111425f4959052ca5c4b091d2aa324a094a2e2474538c32da4447488e92a5943e9612f24c4d68d121a0ab3854911d57c628a99892ee2dc859792d657ca39112da59495a0a2222cc529431424146293712242c9891d1a2a691f6045e4a98ad1714f45c519171224b6905059af2465852c215aa485294e1b430cd12aa4347485e52f474324bf1e43246d84d11242c508b71962ac8f91d0a1314498a50e134424ca72a51b)))
(k 9 31 0xe924644c548c51b6554a493723e41485882a624649490d11132c5b8a494d21661c4cd3d1d24444a899a06232688a6b0a27aaa898a1a4e8a193127a4dc4394d1923ec55cc320e2dc68a3a22d1123a6248c92921a266ac93118a5b4aa8999295cc4ad6530e14d4cd23070a22a185349b9732da99af20e14f4949552624348588915a5a818a9ba3a56ca78d70a950c868ada524c4b68715ac13d2b5232622d48f1195243248294223229e568b547c2445694e15f2e6c28ad112252a48951522aa5a8828e22225b8859928385b94d1f4222b29732be51caa8c296d4cc538c516a7482dc4f93318a1f4319c221c5a9962862ac488892da314548a126e32caa94921a44c8f9313ec5948e89191e434569a29f82d65592312645826d0514a538438a515624d0b19621a8f8749792864748f8a721a4c51113f11151cfb1291f653cb706da7a56cb09472862dc8595f1c21853254d18a29a94891aaa4c4868528649262245484496e32c5fa3a47d330850f66888c8af91e47c8e93d30d1b))))))))
(br 134
(br 115
(br 121
(br 129
(k 8 28 0x1111321c42e94d10a4c4a3a465d4ad9431661acb49452722553928251c1097516a1245384ca8a16a384509754442647929a29a1629c8a61324a8245395a44e45d0c31c4264628e12145d48905f93ac4a562465d89c8b11352d4bd052a8a4e4888b51566885f9111622cc619492d22d49c94615e2fc478bb30654842c9f97e4dca38552861c415e5898a4d4314e11415242fc89053a6e51cc31392962fcbd05f9361c4709430bf4fc53d836242c4bb0d72b62fd910bf18ab48618b28f24d4954b45a4c48a92f25044294921615298854a7628c545234743442f88f08f30c5f8af1ae2ed21)
(br 133
(k 8 19 0x23cc2a6e52cc51132f49d8a91454743f93522211e9494329e0ca2f44889712a5444fd4f1468f82dc890ee51ca791112e5bc8e91f65c514bb05e9ae9082c49911116e294ac91d2d44449d13f4a4b485aa8a14a5d8a29052525485b96928a5d4b594753c9a9310278c1a3e9691d2d662488896aa64a4a794e0929097e0c22ea22c8514a14a488ae96a2b29a8a5a3a4844e8b52fc8e96f30255c458792f217e9f9211645bc3591216a2a82ac9d25a29569094a7e5482d4bf2a2215890992f4d1)
(br 137
(k 8 21 0x6ba5a0d65a85a97a1548287d2629c8b52442f56f12e11a2fc3f83a8fa2c54b12d26a36896aba26e2464a4bf274b482dc5a97ea28132a3a8a2522d54b147444a191f1434e42fc772d26584c92d16e2fce115d48447c3f89f11e2bc3b94213a28e458c4abe55c5989c93217a8f8af29e2fc2d54b2a4264555391391329685e9162347086d0f25742649d1424a42fca92d213a2a54508b484498c21392ba4595713a4b42ccb525653c2d4b712925a5785a97e0c2a58a289d1160c29c9292464b4991ab15623c948af13a4698a09d27c9493728e4e4234a889d47c5d5211522f42cc8e9232a652cbf8cb28e484770ab1fc1543f895a7228c908199525f8ab8a395657c3f92322c2fc9ca9e16627c3d945162294bf88917a1dc5594f17e4dc4a4554b4d1)
(k 9 27 0x504a8888a5a644388a329629625a98b2e29e1e4518cb2961fcb9b165342646b973274574a48791a42c5430852241325f94d0e21fc469912e60e2a88e114250c68b121ae4fca59432625ccc8a520bf4fc6898b2e629c65ab213627e5d4bf19629c4fd472ae28d6f0bf2ea9b82fd3f13a50c4d829176634c08a713e2bc3c8a326251ca90b7a8e26e5f93f155345211691414e43b85496e29c4fc3faba6444e8970a727c2f52d0950fe618968be54426ca88930890c32c47f0be27cd895d27e908ba8b129e4154504293a294a78a917a2449a8b53442942be6893a6c4628a916a4e4a087726e18a9f8688a70ae25c3995d14251c3f89d24c3154f07f2f42cc61cc32bd4b08b0c315912214234899162ae95b2823445aabe5142c55710519c5fd2d2a228e28a498c51422cca88a52b61525b85888e28e5a85d0ee9f89f87f28e0fec38f2658124a92a24b46184d48d09626c514b10792949d06b27c27442a4201a4cb2644d8952743c8c32dc5046195e13a214b30aca8a4449686d0c2484575290ba5a4450228d610aa39371661d49496a5fa561ae2fc8f08b344a797928227c3da721625a8588b532c1e86110a1624e89a92e12e5584c92a306272ba9520fe12a548b50c52ac5386b2a2ae85893f35c4e4c30a713e5d85d4b12f41c212cb14b409d3029faa22540a4c510a27e5489ca8e11a27488929574344550b14b42343f896a566189b94e514564bb19526a5a97e2a253c2a53511a2ec6b83f97e4dc9193b28c276a18acaa22d24e4a291a10ab68acaf21a2548468a957450c4e55f2922247d15929c5b5294851f))))
(br 136
(k 9 41 0x2444d92b2443691d264508290721c42c9291991247086116e17e3c9811d4b484534a14b4ac938914142fc9586d25229c5584516e4158507540c05592254c59989744de9a949c7098114e504919590cb2dca193930a4743692b5442cc970a115448caf0a8a0a5d89892b08a2dc8285536c132414bf2ea3859509109d414c31050cb244248ab12b275352ca03caa24888f2624fc4c8b71624a82450535c09914ea88691da5f8750aa2c45085f9662bc4b83c9762542648b18d13a5b8a889d12a2c4c329424e4e8a51222bc6b91d2625944a9751c24281469392b216604a18e1214a689595e30c2a91f246272a091d26a594529691566882742c48b146658b33522729594f1b62ac0c60ca4d8790795949909d1843d8529460e45b92926a5f83c92a0529324a4bf2141d49ca6209b2fcaf0bf6244a4bb0aa14a708528e15a42fcc31292ca2bca195526a1c4a09810c21f4bc9390529322acb31620ca368c309d154b49a296827c19c478290ca13c258a732c689952c42a8770cb16629ca48fa25c1255d0c22144889503a9292fcd70a213927c392a21ec23a4d84799642c930b13b435cbb093284126589232aa504ac8390aa1048e9512560b4c185117632c3b85f84122cb70b130c4b5710b72525585094a1772be2cd3f059ab215cad8ab1466352711e2bc528971ae64449c65a7203a5442289d16e968938e2256398969f62b617e9598613618d0307747c28251c49c24595574bf0e625d0b18519694943264b5)
(br 101
(br 156
(k 8 23 0x2e64ec5752b57c6193f26258834461a56909830d633230ca19850ee829470772be22ca384f90615c61a4e141664ba93f28eb385993b13655c9894728630ca094d30659c82ade2be4146192b1da5d49898917a504a69832cea884ac7920a1acb79212ae51d4b0bd12b4fc6ba5a1052a29385eaea59ca3041a4e2429d97e0ed4ec9492d28252c4996729a478a08ba9a211aa595f14b3b4344792422d65f8589934ac152c18a10a64fc61a8e14652cac951176285431412969da3e12622c5f9830b323c4f86d15d23ed0827d355d42a445a0a0b5afe0764fa8e50cb744c4a45e96b1292d4a28990b14ec4a52109360c4d51312913552c90a8e17a528b5945186a68cc9511a24855d0790da1665aab2045b32b595117629c948550ce214958c34150f)
(k 9 25 0x548990a35246897d2824149a89fab217ea295b2d21468e88e92d0a67d8958c526a41447a5212d4c4a08aca8a624a8a260b9932276ad8a89da2e6a293e3ec5a8b793b11351c4195b0ae45851af609f1ec9d92d356af876a562b65bc479669389d8a52fa5a41a294b065645e54529259c48d4b1492b29a8ae8aea5229d0543cd147d4524613c5d83d0aa2f2429a51f65d42c42c499146ae8a88c22a2a093111f2562bac097514648ca909f94b274d2a6a2a24fd8914527e8e94910512b504618fb5a427eae9134a45647d85b9165743b8d13122f422d29292162628590ae90a414529520c2618284795452153413a5892109b0b14ac4c93e21425cb714a3145e851a5a2d42643c96617a2645994925a61895ad22ba54876a5213e4ecfb282132694a09652d25d44298926a162548bd16a26a4852934543052d23264988a5ab22a45fd432d25ecad8db83449a87d3849f16a41450d7b12d30c47a4e1131262f49f57c4849a8ae9692a25644154523a20a4c88f15b30d271264b4a0889a462aabd8a2ace45827cb78bb17e939674ec05f4ecd10ee474a6941296598ac8ae93249cb794315d2a4bf858ab651c4d5312d21cc59a7e0a90bd64d472765349089faba1215755914b48c4ed4313f24263c5315d2cc1e4ae8aa2425045994326a3485fad22b2264c347c16a5f8b320a284589691525349097f28a50c4da922a21435cd2324e242a28a2a7e47c59d2d179242c28b892134452454a6a33a2f56911f14549c90ab236e72c5889f27e26a6889aa8a52496a760a94c49095b2965242998f2ba2ecc289326a29c619431435ed0543d6b))
(br 91
(k 9 29 0x18a4dc329732be26c36d4d2262bc3e9751f65044586909d2641da909ae38428aa68b32169f89f92b2524c49a8899c256453a1e1521b635d212525d4539621c29685896a08b4ac5992d14e14cb588f0ee6186d91221e17ca78a322623c59a4e15e14e35c3b96b13228c939522d49a88eaa25041f498a5a3842a97a2fc1fc22c5a85f83e898a72761165995328624c07ca30598b12fc518a62565785ad1320a4c459a1e2d656c56d1326a4b4a083ea5203e44d811274dc1e4548bd4c4d70af2ec2c4af94128a4d4988b32a614c539432562ecdb04aca28f24b41d482a6228a4683d22c3f8a52862f4428391762bcc50bb16a2a86d89497a508898a913e24c49d4f0af4ecaf845a56116a986b9762cc509433ec07c3b9869c8a084c84c97e116548fb4e4ba85fa3a4c4c38549534fc5652308b5742d4214ba9692f52d0a75141e45496612a4b8930a92ec2d25e9c217e2bc5d9b62a24e44c85f11e2bca28852844e46d8b7a4e3ec8585a87348ca183c96617c87859a7e24c5189715e58849c2c52d2525f8b52d217ec494f11e5d4c093512a11c549510734fc3894d0f62bc8793a10f534a08ac85fa56475451762bc1324a96a1329687695b3025147d9272824d49682d3661ec988af4e40e20e65a84b0ca19c1785f0563c89c95e25c4a8969b65885092d5a44e4bd3141664c83e95224e1f4851391e42a4b52ea1054fd8112929a4e5311291544e4a523a23a15e4c9392626055105f90f282bc93b2a64b4a693f29e24c9a931093932414a69352c49ca8a1522f56935d57)
(k 9 22 0x7682a4ed2cd2b15e23c4ecbf1131ecb58949262ac4ac598bf1052aa5d4af28a40cdb1ae1ae2ccfb08525643c5297528a6883f8a717e294459452da21e9d9bf0da28494986185294da9a53122f4aa89590f3124986296a5d43c8b12865ac2e8634b42145795318615e879992a24fc50d3720a40c3e97528a29448a8e20a4a45097d1da162524ad95116a1f4ab11340c414bd0ab17e27d530ba97e689430a50c517e2e8d12cc1d44585faa26192d49c564df8458b54a42e69fa761b44fd550c55445b52d0a96242f4558850392d4aaa820ea3e8538c32944ec498c3282294a18a951457cbfaea18a2cc9f9892a22f45287b13e0a661a9a0a630c7f0bd2851f12d2b212d3448290a28448975091166a88bb0db52436d5d14f2b25d49496a1a22d4790d116a524b48990b529c891211213444855d11f5d45654d13225296858a922d4b9986be8ed1035048293b1294d46d8428b51c41c49b8da17ebc85ea9a17a29c9a9664c4508368bd4843ec478a711a1fc908b31365885a8a11625d85a8991e417e4c8949a51294b4bd1565f4498b11da0511e53504b2d4694ab94a2ea295213453912d2521325f93129a2c4d708b16a4d4498a512211623c938a52c46b9310bf2cc5d9432a4a3)))))
(br 107
(br 121
(br 143
(k 9 28 0x5549b9774e49697a29c4b50b2a21226d95d0da11242c948a74843c84f93a34ca28a30429121329987d32e2663b8999260eebc84caba51429c7b30444c950a9334206449110d328c4a8c299a5a832d4508a42caa8a513333428cb532a27c1a89ca2216a5e8329b6254b10608a920c919812ba4dc698b10c15144b85e94e294558ae92a28c8d185182598234264b11b61e49b8ed16a29c534588b526e3b48e946c28a095f14e4749d9295fca48290aa62814cc516a2241563b9810fa294818b516214c9fad6055a8ea08b52f436cb303b98a544cd0a899aae82ac9911228d8f11328a3a4b58c119a5e49095d57c484970550fe294468b117a314578b51d22064b9215dc17a4989fa22698598bc8712649f0c52262f4af8950bd36c908b313a27c519da0c52ac5a84f9821161064f9524842a4950fa1543145899a156294608ee0b62f49b8fe17a2a46095e2a22a24c8af23a504298750c2294498ab16abc89715d0b527cd30a31291626289d3b4655cc2644e8c50d21464f87519a3b4528628a928a4cc9f93b216254b10cd57c1e44591a2162c4bd0cf99ab48628b10ea66caf87311615e498891062f4c089c94a2d6559450c53342c49f14e6d81823b97a29cb28950f2274489451a64a45898114a28c888cd3a54f0858c50924749908a2824e8628bd156444b28c22aab48859414b4a289c94a4d45244c8ea48427cbc8b32d23a43a8891562f4c489714a17aa094904ca6a4e9215441d49687b29e152528db2424e4545112523c82a888a162161a8a318a2a4b50990c52149a89d9522ac4e4a2a820af2c4db12125d4704908d1a61e5390af2422253b12136cab8548d34cc60c3999f12a294898332422ad3f0ea76852861334bf)
(br 155
(k 8 26 0x4c96e0d25585b9d24e45485bade1044b48914607923c8518b17c57c214a915f3349a95113b34c214ab6a44b8528852d42dcc7aae08f31453cd352442c9694926a1ec5585598a2d8969572929f8628a9366414589212de57c69847a164d8a78cd0c523d030db14e28c13c8596e14eaf9822cc2a453d5125a4846991316625cbd05bade56c6997f0f625c2f9475cc1365e8be9525245395312118c305290a91342f4528b62728988f13a1524b8a319a21659858a063f823a4c94921446d412722ca8989997a40c90890aa213a28d2d12d1b65052916b0c2698898bd25a40c9c9292d4264919572829a8a09292262d8ab89a97a26aa490b2964e49d9513b4bf)
(br 167
(k 8 21 0xc0a665449a9472925a4989412ca9690b0abb3e4444693930e504b49471164fd2914626a42d4b13329642d8312d1d254cad96f2d2574ab9832ea4a44b53f624b98bf2a2206609814d4588819465342355d25225aa08469da2660bca719714e5a82fc8d10328c610a53342a25a8b117a154608c4a5a312a3851d2d5b45b5550e94ec5454129a2ba2d45795528e9486091a8885888d2224cd3115d1a60aaa89752ca2eabb8cd2be62cb0a96918ae8889824e4488cd4144e4c496d1222d4274a08ee18a3685b8c65144683baa222c608428c50c51e45f85f92216e44852ad217e5e8a88833045354936c63c4b57734c514b4a1617e3b4519652a42eab29810aa1a48889128a272529d20bd4e4588851825b4a494d21648c4e9454146ec829412220da588e93351b)
(br 171
(k 8 22 0x17c538609622f4bb8a913f2dc48c48c769335845e8b11662d4538999122cc9aaa64c4a587b27648c398a70bc16a54846a4654448cb71394d452cb9ab61069d8b694519a819311949f0a709e36c3d8a91262cc5313a5b8830f61d44984f8be334528a312e2cc275030c222c7704fa662969493f2625cc44d232bc2bc17c5ccaf19448d611b640c3b98a057d311d29995b0b625d9712336c3589cae651c6bc4f2a613ec58a320a4d82524fa662dcaf94b2a2514b9ade11631e198cd15136c3d89198731e5b97f2de8d8445132a24b451c89a4627c1ccb723a2ba3593126a0d681898ad624676894ade17a1324f8359b619c2d4b72620d62184d85e3b426c5b8a60a917a5057f1dc65c5b09b2bc41a665f896856c5ad4b304898cd1da4f8b518a5dc5b89b28e46d0b)
(k 9 27 0x9492d15b14d2ad392964d4524a98ab4cc4d50b2be5ec15e96961272514ad94140c26d3108194b2924146596125256c9095e46d3b1452be2269c92116a4b573057a5a40ca59611da5049493332e57465d310af44d2311b0bd25a36d332722aac78a0a264d4445290534ec62c2dcdb0fe9184d93b2dabd8299134c436cae98721607c5a876b1628c4b97b65c48c5d52128ab997e2e6aeada2f4a3975133484b49112824d4a99390cb5fc1a6bf99515f5cd2d121123222ba8e920a52c4857f524444b28ed2725fca6921282aa8aa89199a48435a3a1da2daae93323a4d4a59692a623abf96f272a89450bf26636abf98920a4a49c9491062669094b1669d8969352ea32a889211854755b1162225548e86695d0575249094d1da918c1ade1894e5531834cc4cd5b0bbadaa08a8aca2da22d4705fa66bf9450bf1a65cc589231069da360ae65c4e9211262c4bf8ed20a4a49a94734a52c3b55b2be63c4fa622aa32e5a8c1916574a6891ac217ea096b1976ac4d42b9513065746b15d15d264458fe5fc9884452313147533058936264629261324ec308e90faada062461394b55d1522f4a691b2424c48e82a5232d216e9693512d4e54111126a2a4b495b2424e49891d29acb816e4d52d1942651d2465a89c9652242c29095d0b25444c88926a4c4ed44d3f)))))
(br 118
(k 9 29 0x15d15d2d44a5295dd1f2d49a9bd04a54c24e5a87a152ba95d0aa0b72fd470b51b42a6a390a14a9085ba0a14aa08949273ec98a7227224e4fca491f265450b12824d4a493123a44c9390b2461a422d1f17a1545a84c90a1b4c50998bd2ae54d1321e4ec4c8a326a2ba948fb0c50ab13e548d347c4849b26248c2aa9a1661526996513b5749395723e2726287b0531525e86d0bd2d4918b4a3a4c42a6a694723a16e9d8448f648c5a50b26e574988b34841e42f52136c2dc54862a422cc5a8b15151b0bd08d8f624c4f85e9b609a5a8ab91e13659a72236b4854a2648c910851266645e855292244579760a51622d426c6d8b12443689f97616e7d85aa629c92944414a2f5272c22cca494d17e44cb297126206d9329c88d2ca5c51b23a23a5b8c52826243696928a485510b1252224579312460b12dd21146264a889123e2d45f94927448c27c6524209f5ccb112326613c9b031a462985889b1762f4931661328d84ca3e24e2c4949692dccb)
(br 109
(br 116
(k 7 21 0x274a511647c42c9da8a5948891d2524845348e88d222154458f21765392d12a16e1144489b14a2fcb126a14a9c85d92325a2444a91121457c9697a1624d46d0930a31944786b2365743c88913e2d25448d0498faa289d1355541f4aa8aa1351f44692a16642894a0a26613657a3a608c29352ca23461)
(k 9 31 0xa3226488b3089a725bc8e90b2dc4154d0a7a72ba899b025991315627c4d8492fa4c4c488f20a2dd512ba23e2dc8292326247494949092574bf12e1540f49d2d2116a29210a3122538bb0b728a272244a52242c46d05185194eab94933413a5f86294a18a1fc9197a1a4264b109115c274a70c51626696908d22433589179312132589232825a4b715d0bf2746689716e22d0b0af4751b15110b0d25249d0e229c9093920a4d48e8bd176154368cd2522285048d932132558bd0bd2bc2652313617e264890af11b3144d90a13917e488ae28a20a9c89d11b4b42650f58447d5f05f93257c4990b14626d5709917a9a91d25218a3c85e8852cc4e52119a2ec6116114a4a48f92d23a254558ab9322bc2c4bb1411fc4a54d0991c49a88d0b72f42dcb31225247d0a72061754b4a49692729991312e2cc8f9051764d43088b057a3e48c3e8751165e85511a1b48d8af8490d22ec5b8792143350b07113227c478a30921b4598b70f22ed5144428a9a88513a224b49290b13144e4b712d2762520936a4851a42dc4894d31444c2d0916f44a496b2a554206ca9394d44a834a0a2162dd1b0c50c52148584512d0ee3295d20ab681646286b2fa054bc95d2e2625bd236224d487912a12282aa208541442d1f25a2c44da8a4c84e8bb95e2a89499a28a275310b14745943487f26a2ba948bd15307f2c53309923426d0b2d20ca2642a9122d22551d11f11f1dd110851122ec5253511128c8591b13a0b74d43c91b266554a38892425885d89d1621e49511b5154f1f410a5b93b1122444a86310640c8f93520a1325789313608946c8f90f0fa2dc6695d28c27d0b09b4742dcbd22cc1))
(br 130
(k 9 28 0x8e9824e4bd28a4fc87885a3614e184a0a6217a498b4a521b424c9d2ba13923644a42182634ba92110a1b4ae8a893a9184f8f210b46c6098a222668a789349c9f14625c7911a2444794e1044e4890a34dc8989d29a29a0c127d3926e27eab9f61821949501b46348d1b06094e74824cc142c4445791b2921f46584e8da474a293215e274bf0450e2484bd0cd50442cb306327217a3d84f1452524e4992820fe15e499f60da5f8b311e299620ee2543884497a2cc5d8a30b1534544e918a4a448c9d08951413a42c4592923a3142197e1a44993217a535212ac1dc1dc9d0c61129085308922c5983c92a15e4c9650a54441324e9212144e4bd18a24e28a9d95729a4d4908552e213258889a2222291820859624264909316541e569145132448e925208921448c9f17e3a429c734744fc3991312618cbb0992725a4919111d24a449aba608474852ba3a4b48c51624d49892950422c224a713a14c3a8490725044eca50fa136444b11960f2598c5334b7)
(br 133
(k 9 27 0x12d19a29446a222443e9750a3982554a293111e3c89693229e3046910353406d13260a924a82644f0c68d85f89f2cc4749485da9a2945a89f2a446c5a9120d32468f93309f29c24e60a064448d89493a264349d20a526a5f8bb08b23e2ed11123222b0858a4e32e1ed4707d5342a4c505486313a5348f8b316a2c51b2ba4444b93216a4f9561822ec308a72ae26c669110ca584528748ee22c59926b386b2de1fc8f9550e255cc19892d22542aeb3982604224246cba924cc3191d3325a4e193730255498aea18259c35897282b088f84282c96a22cbf0e22c4bb87f1828d9910c1122348a4a9a1315ad4b18925a8982151317e54810a99a8e49caf89f23e23ea6a4229648529099a9e5249089f12122c4cca929a26eb4929135116544b48850634cc9b93b2424a4c112326623e8da827497a11323c6987322211e4589097a04c62c2d93e24c598698ee4c416c9b32e126a38330d311c3a4ab16748c3a49b84c5274448d9971470ee2a4c093731e2142d87b276b389daca0a66985ea265f84a888a4e55c498a901193e2a43f8e917e265331a322c9d8668a624e3b95b1655144ed2153cb7)
(k 9 31 0xab13f23634d2129649c45903246504484fb0c55ac8f8b50ce27e46c818fb2262549d92355c2d47b0b75442fc8d89727652c429291664dc4994d1d24c8b10aa0b71f43d93726214c4f89b94e1529a9292921149d95117526413e53b0e0af254429f6151224b530421412a4c88d23a624c10aa4c44ca3a4a9a53045245511a1643a86093b282428a4a6209f44c9131a6044e460a5a272c497a0c12f56904c96e624bc9690b22ec9d97e0fb03f93e8984c97e0b526460a925e822b12122b49790b716c1c8f61b4244898c2051304a302d49da3a4b49912d654c09312d24e4790b726a1442c8610da94822c8526a3482ee244b5264710bf05b9a51062444d9329c86114e25451848881aee5944691d26acc9892522cc4b9810b732cb48bb13e24ca50a517e254ab0b28a26680a5544513024743f8a89651514b44791d3341f54117a5b86110a1648d85d07d2641c51f2d219a49848ccd1a4ae94d0da234489d20fa0fa2649b04d96a3a84d8b61c429e4fcb55541155329a16a9c8b394a0b64a8939472f42d53b00daa3b0a4f8c14d42d4ab12e1f64d4bb06d0792ea0a49f32a0e44886912e504c293b1564e45299a0ca2943a89709548c0b64f99a3f83f84d93e4d4558971761225e9262462548d0a98ca13646d3f23e698938a992322625c5191f27c1f47f07f12c1e46091b09619c8f85f12a4fc3f9032ee5b452a662367d82447f4d449d3b07b23407d32c9f12e698558a619626c3a4ab1a62a69d841946136298bb15c0ca3696719a0364f926b982bc69abe4d4a092d32a4fcc1832a762529183ca2653428c992361041e4c11d214cb7081936294609660ea19c5789712234c5987f11a2dc3d85a92a13e5e84d95616cbf2c511))))))
(br 135
(br 118
(k 9 28 0x4289f15e4ac59828cbf2be544488d30a32bc5984c96a24236c938b32569d8599262ec4a49096724e51cbb98a11224468986332a2a720b327c578518bf1ec3895f30215e619991b65144ea6a1b64ac90a9a2529b8970a90a961c3853f4a42a93513b514cc8a293a5f89c99949c4dcd3286132a88b88bd4840aa5e8b324c34d65143284142698fb0f236c4c93926a4dc4789b5341e44e97616251495921314274a692930c176908c307a55c4b8a11322a45a9352a25796e28e1a65146d937534488b514d1529485ba6a8982fc5e8c511e4ec938a39862cc49cd313b29c9f9374e44e8c7ad2272908518d313aa689747c26434ca926a918a68bf23e1b630c5ea722d451c910fa6c4b28b2a9224ea28948af126534d2a0a24ea18c294b23e9f8949452ce29c828bf26e52cca95306949cb089316e6c5350a71462fc5f4b10c624c5b8adaae50cb894926e286828db29a6c53b0b5a8e60cbe8bca52654b89892fe414b296966427294905634514b095316e50c9b93531a244cca2613e2fca195f0c636c939371452dc4e54d30a0b55b589199594b8a5629224e9caa20d228629a9c8a6a8ea28bca7e4a451d371955f428a34b0a2729385dd3b5b52114d127484aa93532a9198215e4ecab84d94d4dc26ca397a28a4b86d9a21b669860aca28e4e56908930c4e5990a3a72a185b88f4fc4e44e4af6240f25b851952958599392fe59c2f88f276a98a193717a2648f8932ae594959912ce538a78478a70a753c49a76594c781bae644c4d85ba56256ab8c49422d24b826d692f5050a948d1b)
(br 130
(br 97
(k 7 19 0x9d9652764d4c112148ca716e2cc9485bae65245186685ba8a24c478af2922d29492132c5ccb397e2864b8bf9274c45854d0b0a7662c50d7f46c0765393526211e8d8411662365f94d4dc29ccf89716e4dc2658706913461d29187182514670bd6552b)
(k 9 33 0xa388b0722449faba34c4b96219628a9599623cab8fa124b08589360e249854a420ee448550771526687090a3161364ea9e13a2286693b1e462c952dc2c45b9420b12dcc50a69625d85b88530422c6097a2942ec699650d224c488a5182524508c507d25c5e8458ab9824ac6986b19a24c9b1666d85949d973146a38cb0d65f834c22c9d2dca38c11761a4a9822cb736c5e84897e29851c588692a632d452b25445e4932922ae9a8a109136c305291793145652b24616e1524a49c8a332ca986d29213e2fc9f9621623d9511b63142fc91142ae8a294a16e2fcbd2640992fc749452b6a799530e32c528932f233436cbb1841f4ac84d8b294744c1fd230ea1161f4931423845284d96260c2dc8f0db2465f89d0b731469a9e2ecca95e0bf1eca183b92317b50c3e8919965b89b9b6246a9851ab60ee23c918bf0c659c519530bf36c7318317f32c9a9671b65cc930c48992725b9830be4ec264bf2468d85f85b8fe274628cd022d472dca18a332c32d832de132ad89192659c594db0a92d230466b5a0932dc91b361963e865abe1b61424595b16248c5196723c2fd5344c28c11a4e8db18a2c43145d09654c4d89322cd30c793a2fc2dcc51122446088f28648c428692a616e6d8cd1420911fcbd14c334bb13f17a274508c519a34c4988b1856b1791c248c48c66945187384caa865843a55d09d126518b0afe1262869da3613e51c5e88f0a628c2b95316617a3d85d26e9c8589672564dca98531462f58f09d1432a43d88913b53c588a79260854ecc114f1dc5ec990c12842a46097a3146949195f0f2b288d95d1d22fd9511b1bb4ed791652be66c5152b27e0ccae98b0f6bf8a19931669b96e14f46c658b11d22449c953126528918a18a19160fe658b117e14c484588a128cb712630650cc598713a51d3f0a34dc48d530b75fc2c45d8d3236b398f5aca7))
(k 9 32 0xa527c264449212f25388d8892fc484b716b14b305290bf242958ca9610994d4b2ab228e2dd4d0b129a4a45f92d23c5344a56b47c5f8d10994ed1f2a653ca589b2261a2958470ae23e428550c226a3e89d89a93e518a68992dc2dd5d0993a45ac5f93b16e44c8b08b4c41dd2115716e8d8968588c10c61fcaf84897a3144295d2fa18aa6a725847484588e1823e8cd16e17e9091b13654c98a8e27623620d4717e59cc314d2ae2dcac861a4247822c478992360bca98cd2dc898b315d1ac63d1f1132065789aa8e236618d11364e53714709f26a609950ea4dc5285f9d20ae6989b91e2aeb284dd393145fc275531a6182519310e64ac28c7f09b1f45986089d1ac5d895986186294cd2dd2912d16546c544c10a5484ac8bd1762ae958c0a9a334ca85892929aae83f8c217e6184594d47c5444c8589826545e9d226a68a466d8528bca4224495913074a42948cd1a24b8a8824eb091f25650cab9323443485859d5e428a4c91326250c95ab22925498105b174cb15953450c658b12b21552f26596d2864ad450cd5249b895a622928f89595d5345745e447a8a5445952d15e8d861a9626e17a514a7132554a89590935245652b07b47c2f54d3a53b02769596e20c4d93a44c3a44594911e9686199a344db2d213e2a43c84e8792dc5556133a3a41692a4a709316e564578a322c55d792c22342bc9d1f616ea685b9b6344284cd2141547d8d118636d950b717a6282a4cb0cd4b4a50cb4d52905249d32c5f89511b63c32ccd2b213a63ce9189292a88a88e95e498853a6a1620c6658b62a246c46ca32bc32c518af302544668274a751c74a862ba2ec61a9a2b222452951196264628bf1862544d579151332575a517a6046696e17e274a948ce1)))
(br 143
(br 95
(br 43
(k 9 27 0x294524db0db2f49ca363b43b4c114127c42d5f2ee1469488da8e14a4b82a50b5d43b5590673829a91d0c112936d570d128e46c9d8b514a2c49a8a90f66582a465aae9184b4853125bca593f11a34ca888d9522ae668548925d4e10b10db13b3845894e5042a4bd14525a274991461475146d8c221666836c8e9222c44c98609130cb53a451c5151d0995049487b1a2564918c307b2d43b45a97a16a5884f9b6169214e1152ab8770fe2643495f0974d4c38599354dc234908a91da5e8918f60fe124c308d2c40ccc513529c57cd30ed1375ad0b03b1451dc6189151c31465c8d0f634cdb0af12225c549c2c98344ed0ed4e4aa96525a36c8e862a6a1462e8a39c213a918b51d41dc0e4910aa36caa86888d4744d5411495142746111d18262874ad20ee7085196a2662d49095911a3142a8e12f5510bb8ed28ea297b33e1da909292b2624b58a391b4fc29d3314714e9c88d9462ba29c9b99348d3b0c31a2314308e128e2d4ab99a7984c8b110a3444a8c12664a41d5850b311a9c82655155c21660b2a23a5456507f186114a50911a51fc2c4791661664689d28242d3508593a1a28d92e0aa3b46196a09f29c798770a72345987b0772f46184e92e6984a8f31332acab99a0ab11aa88bd10a184689551324a44cd4938511)
(br 79
(k 8 20 0x3b4cb0ed0dc5185492e2c4238a52a21da4cce10e14ec2a4ab09936c26a6d87514a2ac588bd48c29c9c87316a0dcc30ed2ba12ea892919a384558bd16a2c5110c11112642f5392422ac771111da3845e8c314606744476a4e1dc4b86d34c30444888b2e5242cc6649d1124a49c897242468769110bd1dc619a61a629c4712d28a7086099a2464d47695211a25c9d9467981ac7924e3164286d11214e418338f605c178471161e63b8970992d63049194b5bc4ec2d0a32ac68c545272522a48192125a514cb84723d0b0c113a49ca28859620e6798549c213a4b848a2228a6689097a2165a853854a06514a50b11121c24ca821c242c51a8e0cd244368b530ce9)
(br 187
(k 8 21 0x969d24446684c96a2742bcb32564a4819452426191d07b0b330ca29031352a46692110a4b50b0b52164b4444b128a338ae8cb28a7683d9113040ee2d4669869c83f8539d2132b589d2420ee234c12ea216ae8a09232d22ccb989d08d1a642d5d44414c9d9861d29589193951c2f45288e272264b5a6e6d813a748b320611a6094527251c629b62a493897196335570991332ba748d11673b42a4e10b304ca38cd1861d49395614e6045045394715d4cc8596f2be9d896a0628e908274ba8b51d5370e155ca28c494125655ca290325c48c1a6a0a5a42c52896a8e2568e8b6a722be888c396f2ba504644a726e9d89b92b25c63c29cdb186998578d318214aa29030c14745149716a42c5052d13951c115570bb122708661394ed2164c274ab04ea225245653909d504aa8368914b4a28a2982484444b554413a5589994710632c4b87927252957334f3)
(br 175
(k 9 21 0x17a51c3ccb31a659c918749161b6398832724445589aa8a2744dd2d46c9c8ed25215644c64d7351c8e899a462ce1b6468a5a1638434d9717a2cd1104c9662f45587327251c698af0db20cf316a338798418c18db51c672062cd87091292206858371494e4238e949c2742386da363cc3a54730c13a618a52221e4428a91322343988332c3cc91a6a1cc5e88514a48c384830aa2745798923a2d46708b11c11d4715249d5708b0832ac19c950c21623c836932514698628c1214184af0d326e30c93a721234dc2292755c19c488992d4479211212a47b10b175256152748b485d292768cd3cc32eba8e1132ac87494a24ec485e87b2149482951b4ec216a889d19a2ccba8a49e68892e14908a7991d2521862727989e04c13d3308d55c1ed1123608a30d2b0af1224441227990a20c9c87b36c2f6798693068582c4f30f3384618c11d24a4d30418d336c7916b05342cab9161e6162ae92d31230c8593748ca7)
(k 9 28 0x1731111462427983ca72106b392b29c445330a323ccb93f0598331dc1fcd331659c274ab14e236608799762d6a597b1294e421a6e08f1e6574a090b312444771622d8608c30773cc548d327e11e85879b061b6bd8d6186658539b732e3d81863fa2219c448469624d43c92908e3145482ad833b42ac88982222858a890b48c16b1dcc310b48c532561465ac428c118a2a45e9235cc1da5592128a4749f91b44c272629352423044e90b24611cdb10b12d28a429c20992346689c8fe2a4c390b32a574a785e9460ee61870a8a1329a83d8c349c154b512b11c30c9492e7484592307b1c241aae1861864592332c2f63b93936e4fc9b84f07b1dc1a4830d6292279372642a8d116a28a7693f1244885e9c21c25282f04c98a09285935122294708ce27212c3c89d1a23845487f26e588579862722145488e1c21da629b62724d4b49212ac1d4aa9490c14e43c889122a886d4773341fc7087919a214548c31061eccb1213121328d9352525045155714530c973cd47)))))
(br 87
(br 43
(k 9 29 0x6996a61a222342f4551113442d4ab0c31b4258444bd12a30c9308f1e4444cb18a15652c4d44f30457c61a4623a2f4748796344e41243c96231446b021629483a4c35a42f5031110451c44687917a528a393b13e2342ad692145349a9292745488894b07932c918851623a4e10e1236969210618f62744a86294607b51d372be2be428b30a323c57c6713b25c28c4eca724c2428d9471562c5772ae11a2cc4b93e1a22349904c9a2304cb0589a2888818d12ae5dc5e8a70a724d4f111286919da1821825188997a1626883b8d629c2c48f1435a44ed1b06d0c11548d1c211a2f4d30e914a3087493a18626e609662d25445ea2213934c7089d214db12114e08b4e41e88514e2d45f11e32c17c9f0c54ac55cb3089a8e6d8538c51323b89d0ab184272a396f11e4442d9861864d49717508b0c53b56924248ca90b314144c968ed2662d4908a72f424c9589734c2cc588aaa42544ac85a8bd1a627ce90b3077304db0b11593a4cb5dcf3)
(k 9 28 0x1371824ec4c9da4b44ed432561ec7482a9374d446c61874a5a7085a92125c4852930e2068e83046732636c299131164aca18d313a12e5a9871668884b99626a2aa9993b2827986d8b30d623c458972562a4658c5296ab89b8f33129189c92915224c275110c35e465476982614445751515a44dd1d1392cc6252d0ed4844b52329c14a9c93f2964d44c858a5a5a4c48852a21261e6a78bf9393b46889c922312b49953043b411cc166c3154113929a2144e8b112629c54941242468214db14a504689591dc29ce91434743ccb507f27e274a887114e888629c225c691565449693514a4a41fcdb0ed1ec2c44524608a3889907b3441ed111972342353716a26ea08a0a3a1527089086714e49890b2a5e82a43b4888f6c293f2566584456713936c3cd032864b45d53532a2821d2c39792223b44b943252b68264d129c48cc511b24640d2b14b1228e8a5874a0670986a38748608ce20c4289d16a0dc9185f1661da658258671966549192d1a26048889d2de9a82f91a182344468ee1da5483b8d13842243b89d3cc48c689760ce32c6d9a61061dc6596f2222645d8f330c2964ccab913544544f32523b45a92125c2c45d8bd0d128c418f31865593e1e61da15253cbd18a305210a15643584a9321e69194126a0f32551d0ba9e616c4b8bb1a63b45284b0f61ac61a220ca658d11390f30b6344a728e28e969572e648cb78539862729b8bb05ea424b8a3a3a5883cc4a91b2764dca093325aa89c2272274658b12ce2ac5d8539a62a430ce125a4dc9d9290a748424cc10ab4d45a51d3a40770ea2987d10a484798e14ccc489906b3b42f5470e95044e4a71891325a4908a7162688b485da72888a893920650491911256484c31511e64e83ccbd0d630c7091114e8d8749111e613c4292134c13e6883485a1244e959242524b309a9d21a6504f32363052d36d77))
(br 79
(br 104
(k 8 26 0x29a19c3a9b611c668a516a14e558bb1960793b4b10db4749d860a4623a28c6097a23a36c4b4a317614a908cd30c48c538c334c08e5e8c31122643c861a3a16c5a8b10bd27222c2d88529c698609562cc5d88f276938a91271572cc2f8a725a4850b0c31464b82ccdb23a30c7708994712e6a4851392d4214cd3023048e85a8d31da3c86091a2d234a9ca8619ab284294a14a16ac0a6a8886688d2a20e4528c30b2264968910f62a45d8ab17a21444877384304ae9b6264770ae0bb384cd1355d41dc3314a2d45e8b114e42c36d230b357c548244a732c2b2af9730b6908589a6276234b494125250c529352221dc970c11522d4668a72ac57c4b92315669d1306099a6183b55728cf3)
(k 9 27 0xab0850ed5955d1112d4444cd14a474708a68d64e4304f30f355c2d4bd1032463b45e85e94b304858b551c2a82b8939a6b983845730c1f4618b525c3b4264b11866d85386b12e254cb87d2ec3b440c42946284548609d21ac3a85499a2940ca609623842acbd1431865d87485daba154a1860a425385d92e2723345185d91a79828c669b6182a392714e3844b8a917aab9122cc2ec0d35dcf315b28cc324214a428528f21764e8a91111d2222998452f420ca713211e1fc618999353cc3884291234c30d2715210a539821d234c1acc314542cb509194e07f36ca58470e249c2a98214e5e89711e34ca08a302aa225ab0a3b9da22c5e89d0ee28e949731523cc3a88d2824cc3e89922238452853820d4706529c3b98236cab0c133434ca396a0ed17a34caa92d1429c87719a2947490b1c250d270a317a2a82baae0cd2ac538db09d17a17c588a919a9187091e19c6097619a34c9753c16534c9493525a514b10ab9627982aa3a1826d8598ee166b986d9573342c5270b32940ee799520993cc97055129484518e922248cbd145162708598cd1322825e8a31d222c548d62422f4889512d24a42786599a25c4294f0db12a3a4c1152a385e8ed1523a44c8599e65a81a5110a524411cc10ee0ee1348911d5a425d8114b4a43b53914e2422944a8a31d2798659c224e06e608e125a2449930c50c9189716a2a4599290ce4cc538999824e44b4cb2ed2b))
(k 9 29 0x13a1e66093914a2d46689b9761e642d490f315f3049f8ed1c21d2458a91372f466aea1861565e8db19a23a608bb59cab8908bd16a274669271528d82ac3cd5536c3a8690964d44b8572be51c4991b1210ab1768597a1567685e962162518a90ed34c4c84784a49910b28cdb17a3845d87995625c4e51b3142225889317a156798770ab2ec15c5512951c4c982a78cb1662ee5db121a43c89128a4d414a272798a32525d8aa24c5a86b15211a6989919f314474c115d57c5888892e2ca8d8ed0c12a20ee5a8971525e89c8f31d24445498b1821b65e8669621ad4718919a2d44e488aba234528e11760f3624db0bb1b65e8af92e2228d8818f324628c5488d0aa2b836cbd15230547046829ad27992112e46cc553c658588c51961224989d0f32425485491a1d44c8a51c2156384770a52ec4d49498910a2524ed391766d85d8452f46561452cc08f30cb1e65286d8971e45a4d31332cc3cca3a3a4d49d8c4894aba2728d9272964843cd4711b30d5f27e1b65d82949d1e69186196524213a91a5a11136c5b4ac1642487b1562345a85a97a27236c154a31e63848e8c211a8d82c8f32446081dc499862ec484bd1c24482d4930912cc468f219a1a69c92125a1fca283c88a4d4334a51c20f2469620c11944287b1222eca907908528c3cccb2364449c8329822c43b4a90c12f45593219a2c448ccb07927679866a361ec768ab17a1224c89c8f322234c668b117a6d87695914a908c15dcd1))))
(br 147
(br 95
(br 91
(k 9 24 0x5a8429822a42a8cd0ea216312ab9312ca46c275110b31fc2a89cab210a254cd129152484cb07f3a4444b50952c4264428b51d45f05f16a222274991d222c47a5a15927c5983f8d20fe9484ca4607f2651d07731427c3707714c264950f61a632c5294e0d27683f8c13a41fcb10ac2942142b2f40acc3132608750aa624c68a517a2c4348b514542c9191104ea222145e85514a968358514991dc6187f0f6154968a554476931242334b488a0853b417c772161a6b284d25a46c9c8b50a52f43b51d13b484458c32242743b44e45289d4446919a1461da4590a164266889372cc4443104c90a0c4952d21da448349d22224e4748b61573b4749232365484c9112b248c4ed1d0c61fc448c51dc3b4298590c6594548772261da2d49932c0b557c4289544418288932314a2a5a3c8828e9112152ab87518a694a795d054c8b55c998750c62ac851622942aea29322f42652d0a92cc4c48ea3625a266294cd1141e44ca220a73344489917aa88519da30ce1)
(br 79
(k 8 29 0x1392524ec538971c21295b4989824d45ad453b42d91d0692a4264e12a22ae9d8cd15f48420a58a72174489960633b494a92096b090b13916129cb58ed162384ab25a09d3b48e8cb40c4e4258c11dc414708a92f42445484e9a24b4858b52944e4348d111225c5a9861c21961a41c89510a24496939136384479322f42689c9a21a25588584e956608478750d332ca386b1225885a8f61a63b42c4c110a0c6304488b112a2949d0a5162228a389d0d69684e8bf86b14a2549da16598c30ed1825a8ce12326c4687690332c26c7b0aa2f4698699c20f6418bcaa630ca70d11222c4384792ed110b1105132a28a718614e5287910a2f440cb5176304e9)
(k 9 31 0x42ca593b42cba84b44444505099474a29652b26dc16288a7e1d28186690a62c5447b13b4e430ccb1823b57f2462762d55d2a2888e110a5d4694cd152514aa91d2d21869c854a0a2060ec5b0c3274694bd1393b4908344b11522d6528bd0b53b45d89698621481a160e942c1d98204e9d2338cb2d23b49c84712ec5ace0672cc9d9231820066bc3dace26c9f98b176b9847aa626a544b392d2725fc2f51d18223c669290ea1d28296527626c76a6e082ac2609562765152b15355c2928d8833064cc8985b2e64b464c1ec2c420d9b266544ab06718d4f14f65c414709b716a2f458a2616a5ac8da7e88853cab25a574cb87b316bd8428588a32aa4597b5fc42cbf9d220a2f5390459232965ec4e85b19c4194926612ca98a70ab53cb297312e7688daae0f672d3b1cb10628c999730965ec295b732c08a2757f1962aacf96f1465449c8b9a926bc1ddb70e15849091b30c264d2a56a38588529220a4895444b11d24e8cd2422cc5483397a1d22385892e0f65a840cab3443a4888cd16a1b448cbd28e484c19331565fc9589d1a6538112319621ec6582f10a474909371666081654c51b48cd09372fe44c384608a51a22f45a8968950fe2ac6096216a4ba222f6a38888ba96264c688b514aac84294727e4147094526eb581e5112ca2f42f96140d0b02c5492ea544528c62ac5e86590a5a49b9452422a4ed0ed166485390692ca13296831a922425e8b30ba4dc2945e8b53a45fc5991b14c2cc9682c4e146c828ed23c19a74a060569c9860b548c998a755d5f)))
(br 83
(br 79
(k 9 27 0x20a2146685e9c21144e94b50c5098f0ee4cc968b521616e618ab106524818d1017899216b08b530a3444d92b2d653c50d651431865ac5a86b12a264bd0bd284415350bd3b417a5b89d11e50c8296b2f2ba834d0510530d3910b4b430d030ab2c4c10ca5b9231222d4588a108516c9482d8d640c4c883186132cb8d11560d61dc7b0d116e0cac291e0ab304bd14326c50cbb05b98224470861ccd16c4c94b09b2ac50d0325634441a9e8882a24d49d89925a474b71da3445ea4657ca588355c0b69185b9a62945887099a18948cbb1a330c3583ba0620ce916923a4d49d8d112b66458979088a563c895ab23ec2645ba725aca492911e2ac858e92cc4145e9610af93120ac59362c226c6996e2be198768bd3442f49f9931dc1dc6095125a16269a7626652c769434ac34c4e5335143ec698b12863b4749c20432f4ab9393265147689d1312dc7096b13b246a1832afe0aa3b8a1a560ee7da8e0fa2141dd050693849488f0fe5984149d19a294368bd13b17a414478993045098628e2f41952340ccb)
(k 9 31 0x11b2d60ee658a49654dc13c670ab26c7d89da5624617d43139286a988e8df8b315cb797f2d654c7d9430da5248b28e1568185590608b2dc9586989d8c14ac458be18b17cab04cd2b17cb30828be7d89197a13622ccb0ab25c2ac8357c1a25581e16a162156858772d64fcc111a294968e117a40cab9431d228c2140f260a22123266279573845488293525a444a310534c392458c14a434c8d9350774450b0229821a4bd09b1467696e11b2ac830772ed4f10b25214caf8b11c240c16eaf85b13212c81885a462f8d114a4ec69abe284a493926e55cb597f2565bc8d8a317a3eca19032763b48b12e2cc658bb1064749f85e16e0950ee5b83b18240c4c8ab16222d4f1963d8c304444448b53c4698525229e858698752145496e222508222c28a12dd3b0c53b41623488d2245188313712c4c84594a1c225414dd31123ecab0a92ec27282933106564519431d255c9687516a4a4469111b413c1a553222618b30c31112acd1020cab1662ce618fb63c4494340c1525b8329866591e10311e558c31a22d64c87b13614c3b53716616630d1b14621630ce90c316622c3b8bd1da4fc589960e132cc5a8e0c10dc5297726e4e44855f4ac0b668a8615f30c186659c2524198a91662424445197a222528b10c3414428a116b2ed6f0bb0ab42c628bd27240c2991b1463a4a1a9e0c144462ccb2362f4d197f1f6484a28e92724dc444b2a8671c444a1b3a2a69598f12b1f63145d82199614d3311105b32cb30bd1c24e43c89d2563ec628cd2225183a523286448c32dc7f))
(br 79
(k 8 24 0x26d11334548889d228411e2d5113042caa293224655c44d111d28584c96622234d1d09513a132ad87f0d65144588f384254458e9152284bc94f16a4b8be26c3f8631164e48894f0d228c3289d0fa2544798715707c4b9da2ae2d89489d9233164e42da0a384969f609b1f47d9232ec414a195527e5ac9a82a5613ec4c8a29da15251d3909d1764e53b105132748a2a3a48c275110e11da234b292323a154194995443852d10548424276911276264a10e11622a4cd0991164d99614f04318235a8655c55c9b2d6252888e90198d69c84d8aa1823ec2d8a91dc16c88a16182598829960d6968e12f42242253b12d1429584e83b9668887d96a11248c8f09d32cc3)
(k 9 27 0x1a63b84cade1ac265050e14cc265650772ac4dd23029a66588998f61a67d84a96a2be768559760e1334444c10f62d42cd2b1114cc334fb23a1827688289722223a3b9430a13ecd308b0a957ccb13c4445996107717cb58ed42c32c598772f4618a30850e1444508c50a926444c4589d222768589f6145414999292860c658882afe1528e84ca223b45e8a11474ac4b99617f5cc7493f2a61da899290c622ca188997a26e0c6066999392caaf9531f695961216314c116126619ab98749961825e888a163ecb30c10a3176428550f227429809660a0a508cd2163842f9121662944c8e92724847d937112618fe414998ee57c4587b0b3444948653365942744a875142698b12ce1613ed232a62ae46d3701dccd4148916a0b3266c296142c34ced088ac21d26593730c988888c11c2156858772b259414cd318a32c7d82ed11262918608cb3b450a260c31946944497d2b225ca991614d4323c1dc19a1dc5f44444d0b1771424b4a996f4dc2864785e13744cb7a461667d8479da116658bb23a2f49b04daa62a6478b52be4d4ab855c9b42c11688882911304508628ee2ec9b8a91322f49a92148c15f4447091e2a4508770774dc5304d97a09523d111c250c9aa662221fd2b04a93614c548c13b4334304ab05e2a4ab93717a2465d8a108f26423cc514757c1dc3308b25c1dd330c52d44449b1da25a4441fcc10a93847682acc125a1dc9b12e2ae4e4c513d1308925a3b4b998b2564d4998bd1626982caa18d331e60c5956141463ced3364e49a8b3aae306478b125a7d8a284299a2d44c93924242c9a84aa2214255834ce14b44446317614255c8890b3041a52917d4f))))
(br 95
(br 159
(br 91
(k 9 28 0xcb23a399332a44c96651c668d31122f44d84a8852d451c515332823ba562ac2f45315154c9a82eab49512ba51465a669892104ca5654c9a88926e4e470a5a14151d7b09b60c4444cca39da2ac5e8aa9312ccac96517f4dc9a870a5a48416a3b8a62661e654b0216a51caeaa60fe66898a72898298cb17a5856b04e496aa62aca79972c24ac9091d44c2ba888ab1c260c60ccb17a4a49685b272485471a65bc1e4a38ed1c21dc9c8d62569b8e92d64584acb29512725bcbc953264a79311da14c4798305365c4b55515622cb39734ec1a68289915255c708bd1da22ca71112ca16a4d93b0e62a6538cb1c22be54c2bec1a265bc9d89d28e4589b9392f45cd211a63562a4999668d82763cc5290ad28cd09914c234b10608a6b789d91206090a8896f19ac58445a51dc2258109da3a7484297a1970f23493b0bd12c669410be2ccc5952858182cc858aca17c478a51512545e87f444449371352a24dcae92d30242c708ee08b2748d06911a304a911d1962f5211111d26682289493a2c226d0b1574dc8d92154d23)
(br 121
(k 9 24 0x4ec4ec570572364ccaf0578562449997a1323a8858418ae768a0a92276708aeafe16a2382669db4a1d4a50e114a5748e92116a4e423c398830ce2ec2b93929e969293464ad770a89471dc2bc2cc775cca78b51dacb85045a9322f824661da95cc4452b08e5acbf9621410d13049695d2fe2454726653cc0873206214548bb2ac4ac9193e13e13213e3b49d09f12a599452345a8c508d2f4234b10572bc34a2d4570ea2364c494af2174c789d25629435866d2b4cc9b0912ba214e11232a41dc4d8892d6294af84f8ce4d447099a065fd77504a29592224a4a882b96a4d46a4e11963b4238bd14a1d49997f272a38a785dafe51c4ac834ec2bc1dc8312d570aba5614c178432462eea78a799715c8d8ab0fe57c32eab93b5cc2cd1313b42c544cbb0e5bc370ab14725227c27d573444a88f0a62d4cd0d113234a55ca508d48c48d650cd246274258be0cd5ac5ea8209d2655909905726cb513114a484ab949544246528990ce2e6b5aee25a9a8428d497a6749c8bb13a234528ab0ea17c819573b537)
(k 9 28 0x2cc33abe20c4689d1823a4318d327622213629c3398128e4d4669512424f8e9121294968a395e1dc4b4bd1c2918532722220ceaf96b19a4e49d9670ee54c4785340c9b830433aae3344cc8f0ee2f49c82b30e14c9ba2620608689899a8ebf91b0af24257457c282708ae29d1b25a24625a70a2220a3189f0c15dca3822234a36588bb94726ea98969062cc2427497a26e9c8b093944c48ced08891b4cc769292b24e47480f06e23cb58bb27659c539775fc2727691d2265cc5e87726e819561770ab0a929c2362b97a4d4ac8550573b4368bb59c8305726c19d3702b98319c6b334488b52a640cb58430b634c458bb20a3849b84b1dc15d971662763048d855a6e334458a61822949092d2522c49d9592ee3b4b58488a51623846989b32e14c5d8b34448f08518214e2ac708b516225a5e9531a6156298b344466b160675dc6988b5fc09959c588cd14a154358531c2888c6166294a78b49212f43845eafe1164782f56714e1dc4585326a574ab04496a514b13a414e22c5da2253c94921136304319232a614e418b327c2ac25ac596f2ee9988b1115fcd999711b1ac4da8e222156bfa268586983a8993b427cbd2fe5cc8987688e14e3b8588bd2944ec669c246ccb)))
(br 121
(k 9 23 0xa786687947494913246276b58ba9492a21e44689094a2a87493a2921dcb29033042748192b12eb9842c7714a29e91a362163849493b26a1ed2d0bd1352d4548cd0974ec42c9a8cd6dc25c850150ee9683d91b0774aca705294e0772649694614a4d84292e14e4686625a42c8d98612b2345893a09e2263b8d117a558249a90c65bc4b93909713aa893536d470bb1823344e89b17a2d41ecb107b2a41ecc50be12d570a49822d44e859a7623613a749751222d43c94925c59485a5a1a218a2942946913a6d8b10fe0d2398bd156156608959861eca70489212f5510c112e818a490310b4b42c4d312e0be5a8b498216a4b46088d17a9d88587488d2f5511650912945a89d166268ce06e2d46199aaf89696b13b42c9091d1492064b4908d364c4b4909394a44b5511030c14852315925a21670840d4948c8e92b5d44ac4b5332462d48199abba82d2a5628c46cb309e56465d130b61dc4852326632625a6d8b33842cc6319368c8195313b12d13a25c3c8c136c919a316640c769590b6a88ba96f12d44c91a6a256564305352462e6818819565dcb496b0853b42665586317a6d8e7aa62c54f0a29664a50b09aa56256ba92922642ca095923a48c908b296f28242c4c8a928e4ad1b14132e9cb3e1da4b4429a31934d4ac846aae40c9c870aea2eaa38a492b48c4849192b2365ac4b1031214748992d54d5f15c1cc216608a29524cc4e90a54c31842d452e248c989294ec2984a4854b40f2a292d0fe5982947754414e9d95912e5cc8d9754841da9989a3344b4b527225a2aab49591d24e4a88552f42d42646930cb7)
(k 9 30 0x2664b48285b88e8e121455c9194a484a892d1622bc504bd04f0ee22c358730bd34c59a9216608a5bad28d8969573044755926a182948a89211c24b4b28731162dc5a5130899328284ea46282544908c12ca4b48991d5e49a84ea52564db12b0e148d5315717a362528790a538448d51096132a48c12262bc969592524d49595329651865cbd11332e28d572924b53911d10b514908bd26a17463d4911b2e6b5885afe52c968bb2b24a495a761b63182ca429451692f49684145d1b62c48e88b13212d4905714e9d93946ca989d949246484a595926a4a45d9412a6474a32ac11d2baa495119a294524e1182316519411512bace93916e6cc63d1315d594a286da762e296a3618ca997351d811462243b90b28a48ca597308d4eca99472624840d5712ca5a47091d2b24d4244245392b24d48e8ba4a446d2b16e0cd46cb28732661ec5b95325296986272818aa9592822d44ed452ba5442646d84ca4634c2ad331162d4294c30e12c51b0db14148c588a51162d4619532b252ca3ae62d2294339512761a4ac8552965e8a2a6a23a908608cd2429489d8bd2469586d9212965d4ac93516a57890a0628a5b89591b4b42dc5e94512d46c81aae10536d393a41453044ad392821848529248c9d90b18651ced11d0a63343a88f15e17a9193b20654436d2114521616cb71394b577)))
(br 87
(k 7 26 0xc1152182828414db2ec2a4608b146c1dcfb4cc459652b228c1525e9652ae28c60a9e2869189c9320bd4e5410c15441143048b31436c3e93a2726985d93930c48c8d8994ec9a8b48c12ca2c49a95930e5e44c94f2a24e44e8c51a69f8ac93f2d4152b49212a21f69c8479b62e65d93b08f30ced0a938446d2d)
(br 71
(k 7 18 0xee44c46c1dd3328aab9391e62ae9483b9452865fc7d8e90a64a4dd8894ec988554892a256cac9531f64cc89a428d94d18654caa9790a65049d9130c1614ac9511d24a56508d9652722ec618951943b8fb4b57522648ca88b50c5564588e90a6aae999411452ec605291314e42b2ab99a20a90889a5a1bb46d3b53c0ee668629161b66084c96548c4e48d16518c384fb1662ec9b)
(k 9 32 0xa7923304699511461429989496a4849c82f53f1a626c518b146c4e4fb12b07746ca395f1f6c78cd029d0b4fc949351c24149896f2be16a304988cd2a6918970f65149c8a7a5628c7daae0ed2148295f242384318bd25635832e5e84d91d304218534fc3d88db1e334698a328654ca3ae625250d2d04caca19a9992d2f22d4768859163164145455b1d24cc46cbd2b248c9f9531a62569a8bb25227e85a9e09b0ee2ac588e94fc5193916a4a4908532464b45e97d28eb989714f5bcf31231a628a6090b0b1182384cd08d2ec4b88d9332165e9b61b616a16a6097a214b292d1f625a668668971d46987081d9326288e8f31f625c3d8db55c30441499897252575571a64b45ea1625a38450862a162f4214ed0c64ccaf8d6898bc9291da4d4ac882a725bcc09330a134c7085499a504214bd2cc3cc8da763049b0c14aca08710851a45886093a4d43a8ab0fa14e3286091219c2c8630f613229c9513529a504770f32d4518971050ee384a093524642ca910b2562d844ca11f62cc9690b1731dc9a94134c2c4bb0598991464d8798ee2d47d98a15211229c9f8fb0ee2c4828549822643384298a5086da5a1523025085187b314968ab1764a8b290b25c4b4cd0a08733cc4b8fb246ab86092d2e6254318e12b2604254cd16a19c4b8bb2ae4da9e20a3cca28afa362ec85a762f84b8aa92a6185d88e94d27213220a50a8a4d4948899da4c4208468d260850b021761dc7913f2524e49095912e514a08691da3843c8aa294458b111b14f10a415970bd264a08428a73b4285452fa2944a9810860ee4593502c982858b2b623843c85f2a42545dcc12742f43c8a9302598305653ec2144c8248f22f4c519a30c7f)))))))))
(br 85
(br 131
(br 129
(br 137
(k 8 23 0x8895d27a25a4fc4fa3a08e5785e94225a528ae96a4dca284692f13f474bb020c9f0c917c9787f27251c7d16222c5a8ce97a9a827cdb11121c608b53a436ccd14f31426436d2f2824789a8a923a314ae85e9222d46693d11e70825cc919a2f46098b0b2284544af18a12e2385f25a4f49b94511e998a08549a252c5893d06123c5695d173264b093717a4ccbf2da6092d2a64f4c58870c1624ae94512e2b4af8b51361fc0daa387088d4d48e98a0fe508314af0471fc4d97a1391f49f11123c222ae92d27a18a8e9351165f9ce2a25fc24d5f29a0fe9f8999ce53c1f5611452ec52c9aa3a25a9e97d14114149d3713328a28a9aa8e26a6d89389f54ced)
(br 142
(k 8 25 0x17d1362d423a5e0fad18a123216a9e96b0a895e41857ae62a2a092d07e12e629271512964b45092f2324f8418b228e52d1f12d24e538a38af12f5440ed5f1a34b4a289708329cbfa7618a1528f93b2fc57c3b94b0bf26c9eaa6197176b984717a14915aa294e2e647dcb0cd6d41f46291f34e1d829d4518451453a8e1c2cc8a49472a4a88a99491124f45e8992d44889b15e67c609894fc13e968cd066a7e4b48caa22be9a8afae626aac97b2ca1521b656a8a53423e5fa96484625610489da9e89685aa7a73823aa613e2965fa5e24c4d84886725c0fe9f95327a5384b51f30d8b)
(br 136
(k 8 24 0x9f9275843a8a52721410b123d1911e4a88518627d331c252c4684f88c93913247a4e11eb2896a5e17e4b45e8ad294384b512729d8b1272a66545d93310629c4f9812b2534b694b12753c30d195cc5243346d26c2ca608b55f420c2d57d14a54d3b0a71069a9470648bd27c608292ce1923a88511e2ba5246096a24e6185e9351fc5784e92e34624e41a762944e4a493512e464618af29a52d651612a625cb3a5e51c7d0c593949c9992f2842549a8832b25b45288517a5249e8b3aba4ecb99472a65f4e9)
(k 9 28 0xb982fabe32ab5ae66145156d3069a97b2fe19229c478bb1a2304b58459b6a7897b0e2a2b48a119a266b385153514d26a6286195e28a2145a97514659c3b9695041ca5a1355cd4715111a5acae9692b22a4998e152c574b299b0c54b4515692b25fc10ea098732a4b4a798f37e2ecbfad617ed19332969f85d84c97e419490569732bac594d15f60ccf86da962d45ed672661a22fced1354fc10c57c8b25a4cca8a82052578c310651d3914b27e13a1da4d53f09d4bc6092d33e13e4585e47361c6184783e24d8b15e1e6438a58ee29c52c830836645ed4769c2342e8bd08f9c226e5e8bb0e131458a6a0e211d2d043a6a5287089618241860c8f4ec668708bd4f45f823c044bf0bf17c5aa825644c9bb29e2544d54914930454c9aa6e12ae98b99862a608e9a9e62ce9e8a2a7617e23c508b529e4f4ae9062a6518af841a762757d3b42948f967162594b48751822fc3b52d18a214669929386287d12e2fc648a72824d8e7097a9e51c5396d10a5149e92d15d68c6885452f5341862754d0c1162544b6a6a4ccae92d1124f4a49ce17d2be739061ce4d8334e911f3042955908d34429cbd13511c5eda31062a451c5e8834cc1fcb107d26cf313517a9384288fa66344b38c507d53c61992908708908ea564479272822644dca31351265889a8aea665f85fa5a0e117ec5a3e14f4cc5cd1f2f6d1862b7628241829eae93a5946092d13e648cd13910eb389a8c126e544a99b62be26ea9a961e659d3d0c926e5ec315351865acb395329620c66a9a1762fc514e711e2d46087398a6fca88cd27a9f83854513f39c9a8590fa25c4ccc31924dca9a761b6304628cd26d19))))
(br 109
(br 137
(k 8 26 0x5fd4716f30a459351263faa625254c991363a4126a994f142595450949531fd4107f126ba8a78a14f42b52f051c7f4bd5113934c62d2d09aa5e338b994f2a6af8a292d4dc326a782ecad4bcc196f0fe27a4d4a0a5235c4a55361c26e628d119a2ec39c9d26a4b8304b9a524b497b3e2a64d51d1390be25c6b93d07f2841165e97e59c53c8f2be4dc688508bd3b42fd1d25a8d83053509f4d59b3662b4d38b494160c27ca0abe9689aa0a3363f88d11154cac89aa3a25a5856511d5444e56f12d4f41fca111d2c25e89aa8e0b75044288f2ce284609812f22746699530e53c3e8ed2be344a2a3608f15c474bb17a9b8c5868af297a7e27229e5ac6987711aa29372a21422f4ca95130a5d54d19211e5283e9a215339c5f8e90bf2f4324770a797a314648c217e9b8d313e9a850a7a126968a38934fd21)
(br 141
(k 8 25 0xbf3b48760c68941183294ba91d10a0fc5394520c3187726e53c2fd5311908f9460dc5f88b20c8f08734c54db316e25c2fc17e1411cc874fcaf96725a8f8ae8bf5bc21c609da252314a705f0c229c688c916220c1b8730a719c46926282bb82ba6e0e657d4f11f1dc2be4992125c2fcb714116e25cd30d310629d1d0a0a3e518438930c529cbb87729e2dc6b93714682ae615d126504398a317a4745f8832ee2723bae651c9e8fe057282515532762421a69494e59c9683bb063b48e8670571423986304720c2fd971732ee17eb392d14e1fcb799b24234d1f19b4dda3)
(br 165
(k 7 22 0x13b47c47d830fe54c58431620d1f12654c9a93b076c1a7e18c47ca99462a615a8f8a9a229789a8a74844844e92e173242504319114fd0511931614e909e618b1734453f17a5149e9410ee25cd31050fa59ca08ed2764d45058351c1dca794717e23d37344c11c4748d728a5043149a9452fc584a912e2c4a693d0c234c304bd14e28a29ccd19218a90876a6e4bd1d11d25a3b4d18e726e4bc9b)
(br 151
(k 5 16 0x2a2a98a49465ec398530c25943393b1534e44852d22228e9f8a693247c53cf3)
(br 157
(k 7 25 0x51c5d91f1492ce4d464d4516517f5151f19cd381828ca72be93712d12967d1d1190dc54a3ab393529223e5398f2da41496a8a17c318b72be23cd397d27a4445194f26ec3888aa610657454c3a43890e59c9694929e12653867094976334391534442a68c88ca525456108323e5f88f91a28a4f86291d3124e4a694f2be5449685f030abe8c8930714444685fac254c730a717e7082ec732dd7308310cd38634fc46497)
(k 9 30 0x73a6a5bd5317660cc119a29c4289b106584cb8a117a594a49470a49692ba152738e95cc5b8cd14a2845cd6517a2ba8889aa72232b09474a446462d3910a65ca396517a284a49229f89494519c335511460e123a9f9451d25b4b08a91225449a8a717a57cf313527411d2d239d8b18b4644d8a39062be79a7e9e8a38b084d53f17a26c8c95f31a5b54f1353a44144faba5448eaa62baa489fa7a14d28423c185452eaa483098a2a6429352da2340faa398d2be534b69752b22ec1fd4f2f43155d0ee1475253d13546427e5bd4f27a464c199311e7384788e9ce2f4d15ad2109a95d2d2514649472ca2f53f049a32949491e64f44ea8227e53c37a14e948a69a760cbd8b993e2c27996509b4f44a5474fc464a397e18b1843b9d32823cc4f96917b444b099353d6b1469682199716501aad26292132e384c48d4a6a948a789328222c3b8e717e5645315a2825cd472f6292b795108357cd38708cd8ae8a91c21fd290394b43b8bf2a25dcac89aa8e25a538aea42b9862951116a084a45f8a7116565732925fcbd8ad14563ca89213365dd870d98734fccd8233a65244187f11e4849c98314e5ed6f16f464d38a08612fe53cd59872325a4aeb1614e5ac9a9411261cc19c9f07628a4198330a6245688f09f484c394957cf319708657c47ace2a24743b94d28235c3388733e4b4c392968c5bca30c534d1f02fcb285eaa654473ae65744da7e10e2145687d1e61b87711d19c4b99f32e2d63994705f0f32fc9494f1424e44652114e544738970eeb786985da32478285530ce25c5e8ed1ce4743999717668d7b0c628d37))))))
(br 104
(br 143
(k 9 31 0x9fae630ca497729a5042992f2be2ee564ca8b5302294768cd1415348e9271a6ad821d732be2f879b06282464b487729a4bcc195d242b586992152c2943cd3f6a43353315b2164cccd8d331e4bc5d873a7eb388c8c12b62ec8e92d1521621ec5d97728e30c531c55d4294b50bf66c9085f92112a51ccd94f162524f3065065474a499a1e65049a8533366992f09793e12a3356717e17e9fa6627627e4849a8ed3cd7b0e71daa5a8a2664fcb590b15115956c9a8d323249cbb94f2665ec538972be4bcf31d429c112b28bf1943e8b99212ee57ca38bf276a28a50589e63a8a292d292574d799a15e6985f92116228d0b1692ca182ac9261625a92f0f30738e624cac8d32429f897146c184b88f10e6189698308d5944e45a99a2ca618b9a8a4bc1752127d2910b28a15e304ed1462fc908c946c5f94507e11c8e94f26a0be7388f29a25ca09e621c618cfad6186b3843a4e28e56ca325e52c859832669a8a70fe564ba92f1922bca3848a96124448ad12e2743cd4514527261893a6626a5889aa420e66684889d2a22641c4891924a89a8a32a44d493853aba2a4b527c27c17eb99e648427ce709f5ec64879a16474a5839ab63a8458459e62982b69a87659ca515b24c2f45791134c5349c92d2522d42a4534e74d42ed592b665cbd9272a23342d4769c22f424cc931e2e6a3829a3a2e6a59a3216216699454fd8b)
(br 71
(k 7 22 0x6194a39c8585117e3846487d1761241766692a19a468ae86692a368891322ca588ed0af2764b48d92215e2ba9d8e72a45947692919a1148d9213042324b55d0b246c948711ce1cea58cd08a4bc2e8af112244588a52d43849d92f17620c9992d12d3cc618c11da48545)
(br 62
(k 9 19 0x94a8e22c96a6a514ae843aa60756fc4648726625c5286d1763f8a39534bc5cd3b0a9a2615e4bd6f4fc264648a51229694b2ca5d4908972d2244a31122d4276649523356116b0834cc939a325a2d44b94b16f4fc9484f8c354ca2a929c8cd116574a89450634b427d0b14549c90829aa61e6334578534fc1dcae9820ce2a69787f21c36ab61131dab095d49c5a8aea5a4f8b9a3228e578a3ade0af51c4857d4749a8fe4cc4f88310e4fc9d91939c2febe95f276ad8a393354c4cc8c92124ea285792130e5bc9387730c5bc5f54728a4745146117649d2f0cd09f274908e717a22c6987f08b2bc9759c0a2608609321224684c952384ba84e9622a2648438ea162908b283aa226684649f092252978970b22a45796a0922a4498c9132474334b11144e42c4a9182264668b55141865188b1322bca55e41ce4a4af12a2ec6185493e0fe4b55d04725c2bcb519a25a09a61864926182324af09325c30c4f93f1d4384b524e2f81b83849d0e12d44c88d09d2541348c99a2fa221124e4298c913e5e8548e72958b0a395e2549495d2a62d4a290b1c21dd1b)
(k 8 22 0x11d09d17e272488a913224c6519219a3a84b4570ce39c3353f13f21c5491b12e22c49877192528388a52324448d9211821242f86d0ea1dcaf0a519a3044c8752ca2284886494a1d4a2a9e0e128cb511123a2a4274769321743897509d1d4648cd099594708bd0652441943d8a305e24c3b8c933a17c8906113a20ccc8a919a4b433843877514a50e71c220cb514d1da25d1b07f20d5308c318bb27c3993f15324c3384192f21c60caf29634c2549092d19a49d3308e87f62c439ce3b46484e58107e578bb4d43254d28a14728d650c925496a260ed5ac9688c9ce534a393b19248466aba16562c1c51317a4b88e8a3a5e4e4b78bb0bb4645bd331a649cc311d2764fd1b13f12103d475351275049993b19a2d424d2f1215a45252d11313e162738832765f51914a3248da1604651c5783f28a4fc938632660e251c9398646cbf11d67))))
(br 94
(br 144
(k 8 26 0x3047991f0fa4a49792d29a47416253c9e95d2c2b590b2258914f2ba9c8b3b521e6ac83ea3a19f2ba3287b35c5644d26e31439ca791f126134b59594a5350c52845648e88a082314798a723a654618210ba2b45087508a144348c208e08e9f8c31a628c4b88d07653c978af07f0da3e8368c32c44d8c509f29e524ae84face1a41f4a123a5484fc5798a298a99591465f853c6135d0504fcf314e30d352521a4859d227e46c948c525e534414af27a4b46083e8a31ae8e88e9d24282249790b17e24cd28c21c4ac97518a284589052544149f92d27a5341f53503ea52628952b2474c90999520f657987082a665b92d1761d4648ad12e28c3884585196e42c8f8751d2a784494e116618a6942564a5)
(br 150
(k 7 21 0x93b168fa4e1126b8608fa3164449115f53c27c9b08728427ce957422cc51491dc97893a3a294698b712f1ce2ce42c6b94b28ec491114d2c449d492521ce11694a3e1826484598a22247ce90b51dc1ba6a292575370cab1651c7493b2525ec8f89c96e2ec6289b26e26a8e8852bc4441f52913921653c99a260721a8b99331a68f822449ace1c46b89116422452942314a48c5929176142308bf3240fd370851112d4e916723e56a7e1da2bd1b)
(k 9 28 0x5789f0b69da415272964ec9ea8224e9a8a509f2d46989e95e548a1050a364ec6197d2ca1a4528f32964d4e90b526a284b4a6e1350a35749d9892d2a0a3e1da4f49a9922ba2ba8f8a526aa68314ba8591425ec648d32ce5252723647d8d0b524e97851d1b29a52c9d9356042ea4f48f81518a548a52921529a8a10da12c6489114e30d1d2b207d1c2ae93325e2bc47c8292f162314749a91c29f85ab1a5648e8a54a423e74a2231226aa498b10a5a447d5908fab24455d1d22d227eb3a7a23ac688e9132b24448f9332962d23ba5e23a8d89389f25e444565354140f493949222508ae85d9d24bc9e8c307d2847689a8e95646f51d31a0fa998b54a4c10bf28234c2dd4f0c1a4e51d3f2964ec14ea99e616549cb51472bc54cc31ce13e9980e4914448f8a393b30a39c948e9222b6893a5e2522e62fc4a8adaea389492c254c54d2f0715f4a5905076ab65847397d2a6414538ac98235c5b8d3296438a98d71061766193b34a182998d349c24c4398a0ee62c5f4d729614c5389518a4a45b1293a5350b395b2da56449cf35045096f26652cbe8579ce0534d4c113f3845cc82a522526985053f46c3856526e29e9ea261c227c9f8d71422362446995911324e9fa0a12727d8318612228cf327657c44ce909a9d256c8da3e1134a4e70a11c22442d850a524f5110e94cc46c2149f2542a4b38e923e29c798a31864ccbf5740ed14a20c872a42ce708f326a5b8af1352c4998a11222523849f0baa3e73842a224bc6197d53539)))
(br 144
(k 9 21 0x58885a6a608af0fa2742bca489625c0a129d052d65348f87d334304851ae14e5f8469d22662149a8af23e4b42299213907a8285089312f274c90539269a88591210b4d51f0c4a0a30885a5a192a689789f1462bce90969e63a45b8c5334414578610fa4292a1052844e8c509f2c43048939c29c308af29479a0a4a46b86512a4d44d4bb16e28a8f8c51ce2341a4b10c52bc748a79a61620ca348d329a2dc6296719a1353043150519a2848f8f31f40a6828ee29e2bc4991f0c264864a7a11a23c9f0938fa4a4854cc4cc18caf294a90f31ce2bc9a861a0a2545286116e24c54a3a23e23c2584694e51c304314a723e28c4b87b07b30c30d5d39c39caf08f2946b88e99a1825f8be85288a34c5194d1262bc748ad2dc2d61745752915e2142dd531426082e91d30c14c9316b2c48588e8b129c39c4993f15e2c51314a35cf307387711e5ccc116e1ec9694914a2b4508af19a18a47cd31d2a7828c629ce1cc8d95b15a0a93049314252452828ca1334304f31ae18a35c8588f34c619274148b)
(br 84
(k 9 32 0x3a53310a6ac5b93b1422668f9bd09aa324f4648c51da4dc508852764a4459824bc10539cae94729e3a44fa6a2265d88507f24c9d92f0c525c508998f31c28f84c862a525249d89aa3e2dc7683930545058a6a304948e120a2525b96711354c64b0e232578a5ad23345249d9751424a45d8c91453048f8cd25e8e89a96a0be2668f91311e69822c4148f8ed132628b68ed28a6095f1d29a8949452c254caea762325d89a8ed14a264ae9bf32656ca59372fa504998b11762fcf31351824a52f0772d4508a28bf2dc3569a89da3e54c5d9ae116668e111934d3905d11f1827687722623e79897085a925cc79aa611f2fc3e9c20c14d4c90c90ed304850c12841c8a50bf2dc284d320a9382bc458c6264a08851ae2243293928a2d647cbf1a61926087716a8d87994507ea096709aab6bc8ba92753c4dd491422dd7331226ac089a893292af88fa765843141dab99613124dca587ea693d08f9e69c849aa62b61e61fa661da94879a5e1da52c5cc4a4ed0fc69a32282624998b542c2942d51d07e4a44a92f3842945145287e2dccd0c107e5a4c9099ae62bd130a098320c708d31e623ea694b2925bc22d3d2c254c47d0b25e23a8988fa7222699a8e1da44c8f8951a63a4578e10e12fca48c10bf4a44e4cd089a3a648a29494f43844eced23a5aa3611e4cc2bd1313e3cc9b93d1ce264428ba98217ea28629d21825b8579a618a5d85f8f3232a48a11693245ac23d49142668304668a11222ec5f89b192b589947493a0a09d9494151b04496e8c8830e74d45a88c92a1893b43494719226a4190b47c214648c11ae4a4a289124c464648a127247d7513752c0be498a123e6989496738417e8f9e61353cc324bf2a634c82a4e2662d46b93511a49c8ca7a105324cd01ca3e748414798ed5cd135753f)
(k 9 27 0x23a9684589d1050af2942b89730ca784e9da14c5392214e7487d0c31765889984e49130cae9c20c32746b9391d22254511f34c2fcb71323140451dc2e8c2474188590af264448910af2c41dcbb0ad23e498e72d416e13a978bf1323d8393241dc47cb10ce464349812f212447c5f93223e7094b2722d417e6191329629c910c32ec7487f08c9ce2968e9270a342c5d8b39862169785d9e60e6589050bb3a449c9ca520e62d43ba261762162ca2260816a60a722643689d3022ecaf0911323a4398fa1622649c9ae1122445892e10613a4c87d09a06a438e90e225a5d89696223e5684e9461fc4b4af07b25c25a4e92a648568938850bf1d2398b395a0e68f8871532c417e439060fa8993a0732453915e2261f43984311a4e448976132798949423b55d564459452ea59d1f2c262c3183a8b2272a984191e1da26d331532844442652d15e51c8ea2626a978244ed2ce4bc3991d14e8281cd8b11923aa988f106a58999132ec0e6539d2608158b10c626c5093912249c459ae1821d488894a3a4643e8911322544d8e12d40e6385112b253c2e8569e663c1cd830c62ba89841a6621644d4712a10b4cc3908511e3e84a9053243a4ae96a66a7e4f91b)))))))
(br 115
(br 121
(br 137
(k 8 28 0x5a81fd6b22cb88a90ce5144c89d0b50bd22ca789f2e2264c10939164b54115949c44841a729a89912a2942b8ac8ee514588a88c21b4548ae9292745145149d5c46acc393703949cba8752964a55309f15a574608991629685a91615a2a2b98ba03926a609510a522c9ea8e6889a8b51525144e8990726b82a49794f17e2353525a544578299822844c98a14a304988458d99a29a86115a284b290510a139344b515e1a2588951ae8886288916a18747c97859a96688a11ae4981f43a95908d224c1142254428458c22944b84b96235c4786097e142465510ac8a5344508d727457a4224217c478990bd2fc3054f0c52d4b7)
(k 9 33 0x23c1dc0b28c90528a9783b89e5f87d14e40c07f4653315a4144d89513319cb7899ab62dd3717952c4dd4717a2844dd310a9a666b8a692f4a42663b9034744644755b27c4583b89b31251cae897a0a5149494f20654d3f10329e4a4a38b5a7e4848305f93f14e284234c14cc6b8b711626cbfa22292464908d713e29c889660ee29c9088715e27c4191d17eb98d14dca595d132524c791909e27caf9af08e62c17d1137e5bc2988332e4bc2f49b29e2d4524909ae1ae998588b523c40c5993320a2d49893f3144dcc312151c0feb9976938514bea3a18227e688b7142314a288b11e9498b1294cc54d1917629c2ccd713f2f4464464c114f5149689496e20a52d1d1192b49888ca662953705e96e17a9a9591593442d4a515918a598bb08730488a4e14f49c81a8e1ae2ec6887d23290a1613f31e24eac95f10667c3529993eb592f04f24ea7987053166bf8c5aee2bea294709315924e485371391454854714a4448e85493f0ce9a893b161a95149f5cc13f6fc9a9892224744aae6bd8d484f8831524d58b0ee352599370a68585ccd115d2429f91128e242df92f152948a691d2424a4a103096618268862a7217e428bb12e2b2a292f12f4d44fca29352a44e4a30a125462c5249c8ea5eab614d0c31d4c112a2a42ccb513a514529355bc1943a8bb0c11a22f53912e27e938a48c22324e98b26617ea289ca5a1144d52113f14625c618339662ec3b94a31428cb51454bd510cfa7e1374d5212ba504a389aa222429489304a9215cd910832d6518499292825248895915f5358b1732525748c9272bec18ba95d34e594948d718a504a493f5ec18a9fa3a16f2bec1a161375aca797b2424a52d1212be53c4c8e10c32c4c58ad12a35c4d4c517b5254522d1f))
(br 136
(k 9 28 0x5892224c5389b07b0e49507a54430c6d11a56436d3906d95a164650531d49485f8752642cc17e4ea4e3ed050a99865282fc4a93a2484e82c9512fa0a554d3913a1a4328751325bc829224a4610ad13a12e599c20db2442949921414a6194217e294d706d93a5b85987715e2ec458a72de57ca794723e44c8589b27e27c5b96a0752745684d418423c3a892ae8970ba3e8ad27a2c4c082c5391c4b512a0a48e84e935464ac88d16513a4c84e8b2132529693442a6232af84ca5e8994b28e2349f96507527e344a397b2962d6b2a3e2a64d55b03aa3e0994e51349c4644653524e3b4c2afa2261a25fa1610b2620eeb2a4e14d23d1927e2341f53510b11a2151f53c2c49f91f29c36c2349ca3e42c9688508f40c539160ea2ca469f623e2646d8854a43b49996e2ea264a49192e627e0c5270e64e41783f2d62a25249e92d0ee4e4a994b2fe654318b756c44d670ed1323449488d23c53889848a4e9988c88d40c214fb0754bc8f96614b47c6d95313544c20d0b06740c4d46da620ee1069a9460a75948f0538b1614769661324b45989d3440b31d49914e0728f8650fe23eb994707f2844d53110322c264d15d444cfb27c2cc53c5989f44c9e9471da30c2cd3f25e29c4fcfb414124ac885122474969512720ca4c8b72d4c1)
(br 156
(k 9 30 0x10330454ccc85f87d92753caf8a71261fcc127a2d69ba4216b414910db0753454110326e338a094d1272b62b44994d27a4c5052ca9f8a985da4e9a826cb9a4e2be9ba5252c2e65f93b1ae29d4712920a2cc988bd1a236ca594912751c9e89ea9a2069a95b28a19c308829229987d94d20614c6b89b2b64f49f8914bc5a8458db0f6152688458a92f4214671761465a85a98615b5bd350b9952a292107b0ed30c574b996623c4515a59cda94d2ea2d4a499934ed18cc92956ca7830c8f20c2fe949264645fc2769483fabe9097b0ce7d8a6a6e186a38768b2a5251830a9d8b532251a6a6089f8a6b06306b29a516f5d43f8670e12b2b99472da4d449ad60ed0674d4a59b514f2e65b4ba98511eac8a13049b8e1332505330a29a24849a92926e97a3e097a6a5ac124b334a26a2d5b52da0874ed651353ec4bd9912652c99a3e51c819532fa3b48293d16ea889d85353b20a2943ed492324f45b94b28e4fc9b8bf484af1293225d4b393d1b64bca58b73264ec819534b428c2f4912ba24c4489b1422b42bca91b65445986705195e0ce568a92d4a285e8b3162484d705489128a2c57908b47c428d72624bc998672fc2a4978a313e244588ad2062cc7d87d16a4785b98a0fe54c8f93325e49c518299a227c1c9032a217e368828a119c5a9322fe53c2fe3f85f15e45856b3a28a9984d4af2625bc9b95328a5743b88733a19c6d92714c1b69491e18a23c989051525f89a8ae9165aca5a3e0fe4f83e9662b2166949472664c8a989f1665a8ac94f28e2a65b9f60948b39125ea6a5144c9a217a54c1a53527a4152f1750b54d45ea06608a989a9530d156d4f1834bcb594b08f2b49b89f12747c579314b513)
(k 9 25 0x16230c488bd09136c6b8ae9f652c828244ad42c9e9310b7232899590db4a44a5210af27e22ca90a795240ca306195a4784c8949c22a42a4af13e2448191f1764282ea99a424ec2cd0b132464b288ea6e242be8b9885a6e94859a8a26e9a82f5211dc36c478478fe27c5985e8991dc1ed35046a42428bf84891ed183b9860ee23c1c8c53163b44186526a1524690e2e62583f9f626a4641d52128c0ca2cc7714630c3f89111e3ed3707b05993e53c3f95b26ab99651061b6518c34a51f13115342c8ca0a1214a4484a3967614989532965f49b87d95326a2c427c4191a11a9987723a4dc988ad5144a5690855d4a883ed334145a4099472624147512926a968674d12642149aa060b74a44c9512da52c9993717f36c8291d2624d45998a2524f4af9372064151944cc115925a2661f647d214d4565451214a447c851c22b4484a292d16aa48164c13142bc9b08f8bd304998af27e4a47d95228a53d27146689031032b43ed37103384628908a52065e87d8d21a22fd2717b4a41dca910a4fc47cdb09f8ad24cb31ae26d1d05a9212627d93f2825b849c68a5a4d4a69414642322fc9baa25146b8b72525a4548af11e4b44e9534f41522f4598bf484a695b27a30ca89192824fca4a0a0d1304a292d1352061cca98a91825f84990514a7d8ac9292d440c6d90a18236cb706d96e2ccd70b1142304818a93142a44b4999124a45697a8986294b24e5248f92912a5141dc9715a149474a089d1124a4c316e15aa982249d182234195291511d45252712a688968a4a4e8c844d452a444d051511034753f2652f))))
(br 107
(br 109
(k 9 29 0x7b1657c9996f5ccc19452321d2338a8a222425188899a3242d6459310da5dc669511424cc5898a2626252f09d2cc4ccae8a732653ca889a9d219c8f88fa5a1b43a4910e947466854d2d2a23762dc5da7e888485471470fc8f8bb26297a460bd24624c42a7e122152458854e4369511514444449999a1223384993a2223a52d09927a5bc2f5510a92229989d133334a994511125c98a5e25e4e442897ae24449fa3e0853a5211192522246291f17e51ced44c152479111422741521c4c92145992d12228a2a4cd0a919a4745089d5b423c669620992fc5889520a2bca291a3b4284a7015ced0fa0bc978bf16218499897085194a92f43343a85297e3b45389d0bf3a45eaa22a22244e87d1da2c4468a0a325b4a313332e5bc2a49f85f0ce21c51ae62668c93716f10c538a88a2b2e2a49ba8e13a598cd2dc23a2943e88c8d25486d0a727423c45a8a1469684bc9d1dc2a4bd17713a474538774842649706d0d258823cb1334265510a31162a4429131325084c8232dcc546cc98fa4588f0712bc948691265f4a92a24141525e9512444d49d0891d4968549495142fc9994a26a2a4950a908d15e4e93215223e57a322822743e96613f2a45789d23228c4b9622842ba549450a9214968b11122663a830ad2152294428e2232a899229c26a549512ba54ca2891aca4b48e9111472848c896a6e2462195f14e4cc2f96e15207d5d4528ed28a9088ea822645390529e4442749126c26410e074a947c264850694645084c91b0c246436a5a2922a446c9baba13a9684294648c4b46d2964ccc90a113f2a53120a31a69442a3a0da47c5e9692924e5510a911e24c2f8a10ea44c339626282c54107d3241f49b11a4e447c8d89514a4444284d9922223089f87651c4ba6613aa886286923a27c46916162488b7334f3)
(br 94
(k 9 28 0x2a4bf25e27c5794b09ea369f82a4308891da2bd1b13e4bc4b9921da8f854a462ba949052a20a92de1d4ae8952461ccb72ea1f651c2290a175474829234bc0ea8d897112134498578c26484b48ea366286983096e94842c26d1b2147d9295352110512111f2a4ae90a1a4979314e44147692d216474a6a6a15247414a44817a7e8d94b2d42a442c8296d1a69085a8af4b49c9512523688d8ce0da58854c8516a8881f44aa421242bd4f51caf13c82885a6e5dc4386287e57c4f91f0634bc46d3f2d6534698bb214338b12a24d4214b5272a4822c612724bc9697529a27c3386d2840b29c8bf11a26c298fb05fa728288b16a2ba4142951126a44ced0d2236236a8a162a491044a92414ae9692222c4338198a529622c898a720a2fa589230ee0b233a72097136184b520a314b488d1245b85795129a4141485928234c9b9312661f4ae88b141222489691c44e4458d209f244a1076b022c29995d14a44d21044cb54e4a485092a5a4978771734851f032821121624890924bc525712824c488857a3a2a64fcb51391c4a689ca0a12f224692ba4284a89fa4225a9791f324126458ed0ed14a9099315e2425b94b29e4cc5897d11b2d45f4c9a5e284a9048a662a44284908a4844fcb713e5f9e61351845a8908b526a19ca5a162bc49826a549e624c9995116a4851f05aa16918bb1392962bc5b92f2a22365a9212464cd130f35340ac8f86132e5245396525e1144a899a6a8e84cd1d2ca684a08b51629683099216a948ca8b114246ca490b08b4d41693d29a5b48e88d12e29464a22414e9)
(br 144
(k 8 26 0x60c3e8611160ea278a698a5b4a2899afa2c29499211e192548b72944f82dc8b13e2a4890a51c42a497a6a266274b109528c9c84d8c516e24c5d8479462fc53d2f0fb2bc3485193e116388b1166828254c92264dc5793f23e27c948a991322c5d9d216e3ec5789f1d222d1d0e90e92dc5894e09521612a5b9925249c82151b11b2842d9611266248e85b95e524a91392ec28cbf11b2c45989f3b44aa3e61c4997d2a217c47d5d16e192508650b71d43b5051332bc3252923a12a5887691f2cc9784e8a49932a4ae8e90f6544bf11f1da4b4a513f19247c7711f0b127e3e9053344f83b45096e574d30b729cf3)
(k 9 31 0x1350af27e5f8749921a63eca311e192428324a8a6a768799161da2fd3929a13a6288596e46c4bc5f55d14648c518870c52fc919290ba10aa28a08ee18d1b11224c698ed2961324e9355243b48d89f27a59ca991925e44d3907d2964bc9c93d1f63b49a8650e224c4e96225e5b8314f312f5a4af0a0a362bc699750e24cc5ba3a11e09a214d30ee4bc5296a042a7a4c48c8990ee1a4a0a3614c8f8a0a725fc4f87695e52c46ca297e27247c8e8178af0c547d131390cc314931395241f89f042a3e474578c514a54c9a9652fc234a114952cf30b74a43cc629620af4a45154129624c8c95f2a62829386489b9e69188da622329d8fb23c3b48d91923a27c7d85f0995245293b2522c43b96a0a13cd2f4fc2d45793b2927495213b13e49c9d23a46c508854141361945188311e53c298fb12e5889927a1dc768b71261323090510a234528a10612fd1102d5111624144e86d1da9a97623613e29e4589713a27e5a9531421d44888d14a2fc4a8c90b7a364793d25a798588b5444324a310a1ec2a4e90732dc828a71f642ccd08f88b292798a4a3617e27c54cd34444dd0510b3a4264668a910a47479a5e14133447ca911b22ca595117b4b4a68978e611625d110cd3a44f99217e274668b78a097e9b96e0b12445088d93a162284a491d12a4a47499a1da8f8a906111619a3a8ed12664849c9914e534698e916ebd845882af64e415264a822c417c7d0a92dc1f8ed0cd1225f81893a26a4f8a4a5e79a7e10a27e8892726a4f47492f1e62948e8772d4b3))))
(br 95
(br 151
(br 91
(k 5 10 0x308fe184992ca0c44a8b899a484518b289d2a42a4bd)
(br 167
(k 7 22 0x44c9aa4e149a23cc7489923244c5952923e2b68d9216246293128a2362984c9414dc28a36c8589f504ad8bd12a484ad14526a2a44f8db2b24a4578d118a998a493726a26aa889f18233490a0a0611674b482a465eca58cd13e5a49c8db9b62f46893b23e514c38af13348494aee0db2645153311f5ec859510996243393d12d4d4908cd145137144d106727c2a46892149d47)
(br 104
(k 7 20 0x2bd350bd2cc4f51d08e182a4852a062062293b15b186b28578870eebc843888a6a1dcb297523a1ec8d86d0fc17a2c8ca24e8985991b1763043d86d4b430d450b4a222f49694928aa381c49c92d1e62c88729240c60a6e14762c9512116f4e4a5827d474b49493b0c35148883ba368f830d0b0c34641dd1b28a4842ed1118747c8f)
(k 9 27 0x1515046da6a4a46553d30e44459d1f09914c908952423a48890330e3041fcb323e9a97507f26459c7492713214c8f8852d230595023a5a5d4b4951182334b791f27ab289392d30ea995a26a4b5370a94c462836c6495a384609291e654d4513521c2651d1271b625abc8244b319c4cc950612f49485186e0ee438a2a7e1328e92146c2a29191d30e5149491109926e8d88e91b54c9089a93f49c43a0a0bb2b45289d132624235352624144d49513e2f426c989052bc43847d41262624428992a45e48298224e9088a1c20e12cc8189f1d22c45e95a36c2b43ba3e15c98891a6e1664fc6d98726e132a996514660c9189b2428d8c490e16619c1dd270c14d45796511b24e5e84ca6e21d0502cc9193228a81ace26c2988711b61c9089d888b32484818c517a2ca8d88749c9884ca6e2f648481a3e148206dd8c210515ab38531b64c83f12774cb784cab63266285716746c98891a6e2664d8870dc19a599652ee23e819230f626a4a89b13e2a45e8a9a6e2469087090e22ad61832a68d8b3a464744cd1109925493894a3e56c2a4a31271e69a89993e26628c9a8ada4eb58a284ea5a1b42755111f304b58cd1145252115b21d4702189d21c819450be18c14a5986328a4e4478ce07518a438633343d88fa8e0f690856c6728c2b69688f14a2da9088d1d219c4c8b31dc23c4c8610dc40c6689d06e1dc7f04490e19c2a2488fe4cc5887706e18c248e92525e84883da4223c4a8a390e2060da3b86759c3189d2bcc313f20a4f4479311662228d85da8a304968ad90e2caa99030a992d2cc548bd26240d2706133513))))
(br 143
(k 9 33 0x24630c818889da48c67123444669511923849389f1522f4909352b6306858919a226a898c369c3b52903451121c99ade2725391d021cdb2662f46484e9a2335112ee18236ca711115e4742998626a70856862d1126a6089d3b430c4e4870a748c999131772cd6f0569da48c475ac14a3256b1c22748e8a92163b8a08949da9b866847982a28a09231663446287713e4a4938a39da9684d460885096338609da13e4e8af15d23c4444a88f1663445708b2ea49c70a6e1164dd2d08f2a43b89386094e22cb38af15d4dd6f06747423d452644d44d422c478c14449125a5145489b86110a49cba89f15a69c53932186908f61333242a4e1113043a52ae8d3a724c459d1105753c6884e94e2ba5053326e6d81b6aea52968ae92914e51c889a33666ec6885352426eb9a4242c4447096d2ca4a45e98610e4dc9388b18642c514c90db25a709668d85e90b1a22748d8851354b4908528529a2768c5a062a442c9c98212d344909772d65b46093520648c769921828e94609d07304f8e6b591652ca39a709d29ca7923122122479b60399c29697a2ba2165148b2a42f4a317348448d030a30b397336c708c922d351770db4749c95d2424d4544bd4cc514a509d94136c8191d09f4d41dca92644844898619a889d226e0875744f8bd1d4a092d177464618d11a928c40ca717610a9083b47542c3143a8c218a21c1c4752744b4e112d0771d51d07f14e2348e92228e3144691d2546fca509b93a244999214d45b4ac83aa224c44b4bd1923844dca393f2b64cd3513f26a2729bade26a9085e8b327e4dcb79212948eaa22ca2148e95214128e3248e9591da4d446b522544299d14a2ec9c8e15142ba4a4a49a2184628528c92a481840d374ccbd894a42166af94f0909a24a462856a8a21547334f3)
(br 147
(k 9 28 0x31454c2f51326259c9d90b16e60ca95cca3aba14c8e98d2a24ed2346c48d2d15d2362f4a496604597a5494616e2cc648a517a4a84c8bd2462dc4e8bb28e5685d93e29c998669860b30b33248e93f46c4fd19226146828bb14e13f4744791926257c952662369185da7627d6b0c9276315211da2ce2f46088f1da594d10c510511d350b62464d50312d0989165049492d2f4619791134d46885da761a28c8439355242beb9a0617a2a4ed1051133845b08b17a2a4588d1484414b29131624b448d0326a3445b9822364149d91318259a721620b110a244750991843f933186598478ca08b23c708c9594518bb1651326881dc5b96d15a30c469664e8574a99665b499a6206708b2cc58b1654c25a8591e29c29d311862ce51a061921d42c5290b314c5193913130c3d8b712a385350851c24c4ed0911763343f89d1da23c11e669a2528598c314648c9d8bb08523c998b707e13aa3860a62184574cd41414121c912f511)
(br 159
(k 9 32 0x15a2ce60836c9ba72206769132b64785752d42c1822f5232dc4e42ca6a0c148d290b71da44c5ea4221619c2f5132cc8e857459b1625a13a9a8bd2dc1651d18b20656853182334bd94b27260c59b4e4ec345971765bc214872a656c265131da478769414144b44794908f2cd871135cc16e9194e11e9485ba8e888a382ed2317a29c909472069c8a3a1627233870ae6474c507092317a2a4b74cc2224388596e2bca493b28a4148c91d24216e9998313336c3457714e2f29b93905951c4a48298a5cc5dd035fc0ce40c5395323a3149ab162222986096e20664888ade4a4549452424dd311112162cc5e9450c14744d4aea062222ce81a5a2062f44f853056334a7029a66909390c12a25d49c8db28e4ec9091d28a5cc968995fce911108f0bb13a1fca88ce3146097514e4d5671232e624660ac2316829212de514c3847a6e272949531052dc29c531114cc4b4b310347448c29853a422dc829452ba7488ea6256ca3ad61322148592912a474998d4a4213a11e578a93b44f8c389d3442cd770611473448999a2825447697a18a3a4d492d1664f4a29532fe4c48598740c6a4a384799a53c4c8e94444cc7488911e4e4599652161dc6692112a182548bd2dcf30b31230da4ec9d10e47436cc10b32dca883089a1c23b84e4db2545784e8af5044ecb38b73340ae4cc59932149414ae8db0722bc8c93127a54c8e8b109932452847896d48cd16515eaf84289a0a0b1e302a387310a57d4927a2bc690571144383b8874ec184b72a42bc53a422822ce999511663145b91d2f408c9185392323a384bc96716f57c17aad96e16ea98949051321dcadb2eb98a9b4e2a6c785ccdb44408c5b9a732e3f85048ea922f44f4b72760bc4ed672cc17a5b8892ca484a78a724663d0b15e04297a5e4c78430b70be1dca95cd8305e94e484599a729e56c3b90616e89831513246a391615e2ce8893b28a304538bd3451b)
(k 9 27 0x12305795229260929242314524a8aba2265ba724749d9450db1161b6538a95042b8b72a26489928e282998cb9461524d95b22630c5e46688518a7082c9a22a220a53c8f18a44c6195e8d88d8999b63b49c9294b4272458c329619ca8853a5a4f4768528c91125448e8851628288d9224a4c589ca265e848cdb22656851836d5d1929195b22652cac94128e5eca99450a9414618ba9052f6515212523b53111b2be132a08b7a760e6909771da5649497b2a65981b8d112d122598a50d11dc5386892a2f42b2d18c30c65eca899331644ca994b0ce51859a8a2929886695a2dd0b0c54d413314ec5977302564599134e49892d27642ca28c940c1b6538a7a422a4a295b0c6384858a3166246a08a493230c485532960bd28a475054cc324908db14e51c619332b22dca9aba2d62f5350b62ba2429a93340c5449095e13a42d2906da36969d21a92922ecdb1192dc709510992cc858908914d4518335791226885992d2f40ee03a3096f14a36c68a363b4a993516e548948892745949a8aeaee2c44793d1865149694b0988fe67d5308f50426d0b0c125a42ce910b2cc6698740cf3)))))
(br 143
(br 83
(k 9 26 0x36a6a46c4e8b30fe3144c9b65642757118216b1353043385aa364dd392965643449aa8a0675144f9752ba4b481afe0d34e44b8a517a2148192351ced0344ed46c528bb17a2d4b292d296464668b126a48d2912915a46c5290326a2ec235230c225c6689d1321391d462a42618968db162334a28b52527081da4d49da72314c112e2745d8771c242c7b23a0349222c44e99a12a5d8a516a3b49a899049c9f26a5442989d4fcc117f13527cc30b119c19ac59231068584589d1ec54421d4946c2143445d8b52de4a4c12f427e8d93b2be12aa89a72b252c528b51a24749a96688827a5a52cac9472765e89f142264a88b114a5141dca788f11254438491903112544bb0fe264468b136c216429822fe6985d92225a5a85a87b11d305350db46c2f51109130c11e709033344d453d29484e90a296a16230c3b94510a9684e98a2ec608b308516a5e85aa6a2d64dd590a79b674891ade13522c469294842422e6a39161169b845a9e525271bf13716a30c60a8e8182923a5bf57ca791926a444948b318f4dd0b068a8e4a4bb92736e464988b329e66cd187726e33685a364cc49c1a29c84ca5a4a5470909a22944c94918a36c6188f176a2894ade1762f54f13508b514e912d2de91845937316474b592340c4e49491126e8d8588299b6485330c5162042484aca8e4b4748bb13347488868a6a28e22c36d4f2ca27d29125a909d10e30c818b11822cc255210a51dc8e94225a3a436cac87726257c939374d48d945068a6a11a6d9c2464344990b310e8891d544f3)
(br 79
(br 148
(k 7 23 0x1760e2689324444e8609b632444d4b19a26a6185496a0fa709231a6a38514bfa8e448f306508351c6892f5dc5148f14230a1465e8c919a5147986721634c8512f05f4849713f087194db91315e34c2646710628abb858a5a27e9c94f142b285a9352cc17d1907d0ac9164ec8889d1a69a98d2d22fe9f841a9216aa584b99a0cd3cc898c323c5089a966272448aea322d628d2d0fb4848e83388351527)
(br 197
(k 9 31 0x7d16a11c5e8c1046912344344279f62f44e86896a1f62d45e8e92a4668d351c22419d4f05c224850d10489a22f44287b51c858d311a3343992a2ce11d770769a21da608cd1c240c5e8c921647527041146334398348cd1945782b0f630c8309c84ea22304674645085d81da4893311a17c6728a0ce85982384bb83389922640cb51034c4648cd1d24bc6188923c30c1244e4670e23245f10a1cc17d11040c5f2e633a32186bb82f93228e3489399a24e4483d9d25698220c978b291e3a48890b162514708db12a1fca08af1272747d8c910a08e458bb1523345e8448fa0e23a41c8a92d40be328830ec244448ad0b51f62b46494630c6687512a2f43988f344192418a318669c8192f24e8c90e0bb49caf8cd17a2be908b995f63c5149aa1615a27268a2210b60c9094531e4d4998bb1d2334b5a9211953d9715f474a695b15f087485872b24bc918db3cc4bc698bd1861743e8991130ec388850f6484938a300b42c5ccf314d47497)
(k 9 26 0xa68369324e4748b51762062ec429f60688ee6d8cd1763a4238871161945a85f1623ecc10438448ee979860d1384971032262ec7b0d1a5e1ec59a1620c2d44390b23c34d270689672ee1f46da9a2726990b13930c4b8a11927689085f0d127eac91315b5446a54f1354e45342fb7e4bc99870aee2ee6d8bf9731064586d99a798db304648850fa22c7683508b0ed30539167444748d324627223d131974c44fd73030d790eeb590634644c419731da22c609391ec23c2ccb590e53c9897315c222bf92e34e4e4bf9f60f625c1dce911e15cb59232644cc8893505d26a598a2a162666d852c7748c2226892326a898b3a42978908a79b64e48995b18614b4858316748cb58d1a5e0db4e4648ed12ebb83b9f651820d4121648cb98a322265c3284723257c9a93925e44ca785f26679844c6d12a42c3ccaf93b2164395b09920c7084399a1e6238af9f6474618609661061b41ec872f43cc8e88893a5d82ecd125c34c4e8c11dc3cc5d48723a42d45139222508b39920f357d2149d6f)))
(k 9 24 0x9f9210549823245f1a6a38689c23ec47a6a64a464c45a847903384999192e64843448717a192418fb59c20d771231062f4459860a68db4e49f843986b39332be48430d775bc4e4a694b2de23c8c8db13510a274772668885a98b25c5d49093525a3162f44794f0ce15c62cd10a330c7da7225ced1215ac5f106a3890af64bcb795b29e2ec2f4672eec591911e25c819330ee0529f9e628e1da56ca89491924653f0c528e4c4648fb2925443b52d48465cc30a9504978459c21c251cd11411a28882f513085304528c902368c8c97304a97abb9b68d8978c302914c998fb2be5dc4ba3a23612110a458909524bc748db1353442149a9871a62f4688a516a19d1313f21ca5841a3aa3844d2125c48cfb14d23d291971a630c8993f26a4841d27093340c91846c893b446c244c3146274908c116a4749a89734436c9f889a3629abf97b07b40c225210e94d436c9193523a51ae62761822be8da9a4bc4bd1d46537)))
(br 91
(br 155
(k 9 24 0x13513327e8e876a9a08eae690a8e50494847aa61527d92f10549c2365188f1a6504a692f0ed54c5da761924d49391b27254c17664a7e4bd230bb82a5214743a55d2a26492925a2343a55316a4e4325351a6c08648d31822a4528c51134d43346990a1fc5a88b2827984149892922649ca991d16a4649793b19a14c7d952b289f88520a464529510a95145a8c52762769a92d0b3334e104c864a5a29a50a7e3346092f2768585791e1cc4295210c339510612b44589914a10a538b298a08544d2d0b9a722a490a3614e5989b08d9132bc9d09715e97814282ab24f4595450af4c4969350d22a6949190af47428e46d4f4bcc111b12f4b45399a23668c5392917614c8e8b32d65fca992f1d29d9b614e142474229132622ce1148b11a112999822e2284348e918430422c850853b4c907738438541077061484114651c23e8349f610a3eca98b30fb18227a5e139304978a727e3849b09fa163cc4fd1d2365a811b1f4a094f0a6448cb91634c7707e284228fb04f2d43ed5f0909f6978ed2a44fc505673163a49489fa265446286da5a2fa4f49a94f4845348d9da266564a69513ec474b52bcbd)
(k 9 24 0xa099210a4c8309c21c24e8a08fe4844ed6b142182999662d4a7834d650be4eca90610fa284304b305991690860a663b45a8a92f45847691d11b2f4fb12d2222cc9d965070952668b2a0a5ec4b4b29920c92655303126c4b4c50428fa2724d8b31825e8548bd13a2982ed1319a2664d95b17a4c49511344d134cc4b5412624649e8531466d9230c144426cc913249cbd90b20a4ed4f0ad84d95e24e9d8532fe4653326236c4cd0b24651521151030a763351d28e504a78c7aea2749c9132464f451d2d222166708a99522764154512d594fb009e43aa6226578e92f4b54bc2cc11260a5e25e9696f28e4ec11653cbd0bd314b293b1924cc499812de1cd3f0b30c549c9d0bd2bc25e5e95217a484a292d3025749d9112727d813c9695d0fe5e8af0969f69089798217c05f0f64a8af3249d12f314568472ec17c3b94f34c2cc44c7736d3516711221c4e8d319a184628b30be2544445e9c20b34fc9094212a4c8fb05323ca7))
(k 9 25 0x1610c11429093d25a46c305372662deb595948c9d92d12e2d4bd0bd2944c8859a21628184fd7324230c3f95f262344819490a54dc5e92d2cc2f4584b31a22d4a292d14a4648d89f4a448c2f4c32067d94710b15f30c988fb4d41a614d0b2424cc8191925a4e54f05083e91b2f42243393e6084f9f629446c994741ec28e8d88f28a564a79352524149da721a22f45a89d2b48c8488b628446c9913934ced06891e27ca78bd16670881895166344216ae8859821823a87b23a6685693a1a252824460a324d4b097f2361ec5090e0b3334850d107b184588599825a83848514a5d84fc9f16613e4c88f34c4c43f89993e51ca793512a5fc4d8bb414184608b11a22b4bd444166948d122253c2c55f17616262859a0a2541a22ed4f12e4143492110a47896911206618a79a601dad62ecc118a4b45a8d116625cbd02326096626c9887d122b98a797a34c5d93e7985e89b94d48c4449889709b9b66089d1521d25aa2610a2748c9921824f48c93117ab48c5111089ace608c51d228ca5a3a2a23255b252137272919c22a231e9f99d2ca4ec4d94926e52d051474b4266829031d256c48d3548411ea78a7a3217d2de48cb896918aa3a26484c38873cc40cc308997a53cbc8a10be17ab393b11e3242f464a5a1b6608a3a0a2b6628c30999364dcad99518230c9d93123a6dc888c912621c4dd671b64fd4906da9e3a4b39313063cc68cc323a4fd2146c07e64868a22206474e10bd4142f4a91034c447470a6e33e9689098325a2d4999492263443389092e8d8588919c29c828c7727e19c8191118a344c10c12722ec479372b6384948b3a2265c9d81823ba42b788892e46cc33ecaf)))))))
(br 78
(br 109
(br 135
(br 118
(k 9 28 0x13b16e5e4a393f5bc9596d2fa2dc6ba5e4145faa258448c4994d1a64c82dd353044ad8516169444d371231423488931a46c525690508925a43c9992da154308af1761f44d4e115d6140caaeb1a52c97a52060ad252438961082534978b72da3841aa525489489526a8f85088d96e3445f90323e1a44ac8f95a12640c8d88f16e5548993b142978508930a212c2c95911a15255d0506a1543293b23e524a598212b2769aac2a289588294529a46c51424d5320a6089da5e28c57a5232aa48a290b4dc9191112a42828d07222514978d71351c25149596e1325f8af185214654950d71863c8d2982182a484d44a8fa21454c9a90b5142a9510b73848892b169244bb1532c21c4208550995147089140d2d0d10a923c3d8691c2224108a31221c4624990b7414cc8b694d41cac95129410a5341a9821542b462d451262bc3087123e328a79ce1822c8a305f8ad1362a4c14143c8971ae15a508b11450b34ac6b8a34bc16e9a8ea1525284ed2f20a4486994f256344618cba6e11e6095146d21)
(br 104
(k 8 25 0x14a4a456428a94aae27c438cd0794b4838d3214be88d92a10a564ab9071225243caaa2c2248428bb38441c3ba6a0aa9122a4a512f4a4968950f23882aa8391b4847519d25a5888392123e4aca78a9a3607b1ce4ad694f4cc9491496358908d3043042cca908f46c3b89aa962264b8a595e152739032642344a49a9922cc588751c2ae897a921d4c88b12f29a8b32c22a4c48cd2d25749d98521648c479212364f4428c12b43529d93f2962c4ca9bd065624d289a8ea2144a896ad22aaa48591822345749933210ac695927a33511)
(br 97
(k 9 24 0x12f1ad2b27a2844482f2e6256418599ce11c1fcc10a613e5fc598573062fe3f99725e5548596e48ca38528ad47c3d835a6e0b72ec3d8972bc5189785311a252448651215343a86492a346529531ce2cc4bc529312e260cae95511247c7394b59c62894a0a48c2cd1123c26eaa94528e59c578c52624143f8e72225cc9a89f5ac25c23cb78910f65dc9d8970ae9b92910e60c4992b1062aa888478fe51c8f8af46c16e4d46912e54425c490ad3242c8792964bc52c8908740c52456a8a25e26a888c50b6414a291f13e46c990b7484bf13512b21c5b921153544cf8a4a5e60c51d7b0a14dc4d52d08739c4ac9683e86921c28d690873342c89f1295146084f8ac90e4a895a920874ace713547c5252f4ec5bc34c534c54a44ed112ce2948292123e478544979832ae9d99931639ca49110995149096d18323c3d92e05728e1a55d12e4dc6092f19c2c47089d96e534468c912a29482a3612616eae9ab0a1334b78bb1734dc4ec8f1294144a57f11a54c62c70a222ae20d1b0178769783d89317e16e5d8a6b583589f26e4ecd198b0730ec318648b128a68c4718a25c2991117e3848f95740d07)
(k 9 25 0x14719a4dc7492b2964fc2dc6497d514a4a521994a52312d2e24853b14514a664be8751455c4c49232163344ab8a1527085b83a9463244987f18927c3849715e9a8a684a9623849aa6225a23c4d8cd1295a5110ab91e324324af2228284b8ee41cbb0ce28c8f9050774d427ca90ea14c20e5b9a620c2dcd71351626485ba364dc4d8c512906946cb305b8714d43a495123314384a928a16e4d8750b72c48d82dd291261525d8c51926b85b93528a6985b8b12cc2f12d12d0bb4ed5315339ca493123e18c414628871ce33493106306888a2a062c2445230d746c444d30b128c2c4b323d5d09f19219cb990310e46c56847ca90e62768187709f21c55d052fc26a899ce14a6b8930c128c4ec4eca90fe39cb705496e39c8f9111924b4484a320624c6109b2061365693508f146609471ce2ae2b4a389727c8884b9472fc30447d0341c27cd30aba2634c9190b1211cc2695112e4443f92d2dd4f046cb111f27ca388709f48c25a398632dcbf1c2135444ad0949d216e8896728e20c8f89b20e69883a26152324d7111284498738b728c41c4d4b73155d22c2fc8394512d46c7489696e25a9592305998a10a5b8c94a40c2b79a628a26a1e92d30441c1993715a47c1fd1b216644708e71d240ca9060a6a2b45b9c114a14f4a4a91355544b58d12d44453d4953453c578a299235c2a4c10da6b4cc98d22231491a0a29e12d53ca996e20c25cb325640c8f82cd2912d1ac42d1105e47c588e60fa5f448a46097314e10b324c1a4890bf15240c3d87f27c2dca30bf3240d25f91b246524ad574991570e628a4f8c90b73142b54d08f3849188914a25a948709524ad2f))))
(br 143
(br 141
(k 7 17 0x1ae3b4b88528d725e9485297e2cc2fcaf08717e132c895215217e23a622c414a5f8ae98631457a820d36444488d2826687687514a5244689907b0c45694e18288822cbf0ee162518d30a329c6689494141c2bc9353cad14a11a588570fe1dc599771465344a4d70d718697856a2220e7684388f42c23c931cc324478b30cd30ce1)
(br 183
(k 9 29 0x9f8325992b213ea6aba334ab8e10f22ae449a9312222a48668ed52c53485171266c689a8c13145344fd555a4574e91752a4528a1a6a624a48cd1d2ae8ed29a314978d70f3554839a927630cc694b14629eb48a515ea08574bfa7e384a49750ee19aa69572965c4608a3614445810a09e613222d111462b4608950ea19a5395f14b34c5292b26e296a19852ae4bc20eac8c52d227e648d32aea6852ada32a748aea921ec61931544574a78850c24c4749111c2162b68cd0f650c5298125e28cc69571735552907b25e2a4554232a2324c48ad07b1e60ee838a715a4c53505d8f6428ae8ca26a7692b0948c92b2aa8ed2922a4a590b2beb681929ab2a9d883883a6ac28c510715a614629752161d450cc10eea786b9350ee3445d83e9922942ecf325e2b41ed0707330c1dcaf0c13154d17526674a421762fc978e12e2184ca8893963241e6bca0e2f2618e717950c324504a92b42a4c104a95d1cc508d316615c9b86197e0f4a58cd10aac85f86194b1ec4f8a7b065b495a42356a482fc4d20e09a6098509f265291412a242c608e133a50c838c1b0ab484c84c98241c7714d25257c6ba621372a29a94e2162265d85895229a6284f9a63844a4a73a545)
(br 136
(k 4 7 0x1ce21c6695f0e2384b6957)
(br 148
(k 8 24 0xfa17e5895f574598c30bf1462cc731431e63a46112d2ec4b4324a33145358d0855fc1c2428bb5a43154b0a7284b68c925e1e44290b099314688bf296969690d22da7097f37a4c4acaaa26a624618b132628cbf95f1c250c9798d2aa9d81155d1a2668aa97130a4d4a6838a7e4ac9d8e92945347688526a634979552a414d564b6aaa1a2428a90a56c441d853122aaa78a70bf1862c55d0690aa20e618a90ca608c29d214e6283a8a914d294af989216574748fa06141ca78f326e0c2a18c99524ec53a6a26a50c529da9085fc304838991d2588d317e2a4344bb0d43a4bf86729634c6694e0a920c22cbf0852cc538d5a161955cce707b1e6a385f9a62586094d0bf3cc628c9286384214a5073b269794b1422ba66ad21c21d2858bf152308838e730d45)
(k 9 26 0x738e69795d0af50c438578a311c4ccd71354ec574e91321da30c52c731ae4c4a086bae6a682bd0315d2fc748cd48c14a5d9411863b45f8e922428c4792125a50c698999765343d88b1660872fc893cc2b44c8ed29c2b429d0330a2c46287310a2ec449411d226a798a919a709da344478511123a4628bb1a630c34c6903fa5e51cbf0ee32a3a4c91475643b46995941c30c768bf10a41c8d14d12d42c870d326435c618ad17e4bc74874b6e9d83cd2125a5385350727e21c348838a6a9e344c12ea4cc29ac29da19c5389915a738428a90f3324b48671d2264a51071a25c45088914a2a47484c99234c628bb0fe4ecac8a73842ec1d25489791a42c4597e15abf8930772ccba84f879abe6883ccbf15a21cac9da1ae6682c46495242c9ba9a25e3a4c509f39c39cc312b1995cca58d113b57cae8ad1862ba85a0e08d27c1fd0734c344618c92b23a4528bb1664dc628d3385410c12ae35c4394108d3249d9431a63146183d26e182738a51032fc39c4f8d12ec544439870922a43f9471ae22c9d9e61322b4610bb1322a4a702593223455dab0b12ec2484c982132ae89508d2ea2b48914d2a418a4c8a51523445d8bf29a308698bb1dd074d545)))))
(br 131
(br 141
(k 7 23 0x8528a3146084710616230cbf29a1623a8d106917e28ca69329488d15729411c4ecc490b2fc1a4d329e2dc518539424ac3fa0a0d22fc908a525651c589a74dc1a42fd3d3246445f94729e9684282a4692fc4ed452ea2ba9687f2a24ad411492763b8284c313b2dc548d325670834c8f07330c4b8b115210ebf92612a28c5b8a914e67cb797f2a653c5892b1ae768302a9a764ac1f9372163247694d24253c7085f88e1fc69869a9224d3f)
(k 9 42 0x14314917650c4f90a2c2bc9414b43a87d10a2844fd552ae26ac588f2926644689b21618626a94a862bab48ed12a8886983f1869b97d14f5bc2dd5313f29e54d4512e2ba3f85faea0b7a860fa2dc588bb1da9fa520fa9b9820699370f26144a8ad42d3f334a3896866a22186a289726e39c5193b1e654d2f0b093d1824b4a08d14fc4a96d2a6252b792f26a958ae895a6a6145295518a4eca293725aa584ed3540c26a4b4584950b22cea996f19a206ca82653514e334a695d30253d3f2b214e4bd751d28898518a2948294526ea88619110834ace109faae17e3249aa924484f8a525e2ec4997d1922fcc19931ce1ce5b8cd12e548a2840caca6a9785f93263c544b99351ae34c648c516e54cbea8226a9b882b021429489495f2d65bca194f11e16e2a44b8d14bc54c9596d2ce644a78ad11a4d4448752865455d09b41467d37222324e70215291422494d2ce1d46693711a1dcba9692225449faae0c128a534ed169284a08c915d344284b10bf4d4748a79320a14dc4c8a519a344648b16543047713511e2c25fa2213256a5a4f42dc4b50b19750ca994f28e5bc3f89304525c2655115328e5f90322d1304f89312e182668478cd1f4514d74a42dc3ba6a12e978a28b75343088511a2944bcc515a18a33460a0a09b284628a51626489b94f1624bcbb0652264b4749032fc13e8287b16e2525084494a2343a94e13e61c1ed2f0e74ac4989710b25e224a988728e4ac5b8a711a50851d355cc5349788910b325490a1a92828a3862b3e818b092f2925cc23d0317e2b4398c125634d3730c1624595111e1dc2ed2d15a25a248c110a334a48738b11263343e8a50ee3a84bcc9151534c195d14e4b50334521))
(br 115
(k 9 35 0x25e4b52314e2a45b81eca317e1da608a99235b44589b98629a5b891b06106b581fcc144c28ca7484534a3ad213b2fa9094d52c2a65ba7e17e28640ca788548423c7b12229a9b8a1a5a29d3313d0c9186194af8d126e5644dd3b1134cc7693513529cbf96b4844d52f292b784bca198517e2bc314a54849686712f4dc9fa5617e4fc4f94326626c628af31a604a58852d262c478b725626e9696f55c1332dd135041ae2cd1325a0d144d4326e1a25793b17e16e9f92b0c1574a59892ae4bc62a5212d32423d2317e2ec5b8baa5e244618a71693b42a52b2b42b244cc11862fd050b106b1ae5b8a518a1dc9e89b12b2cc308a708f344648bb18613e5694126e12e15a608c91ae51c618bb4bc9d889a0612b3049b87917630d0514725e4b4538c32764cc818ad2fc53d3f51425a0e6978a78614a444897a0648ca1a261454a42dd5d11252c9f95714e4ac99aa60c28288295a266468a32924c9292425b8912ce5b4aa9491292c440d432824d423c7d14216e4488327e2cc5252d0d74f407e5b98a21c498a70ee25c35c9b0b3252688918d12b42b4bb05893e2ec4d8d13245044c9350ee29c5d8b71664a4a30b71462be9e8fe2fd0b1490aaa5ea89991514f432859cb787f48d5d282246428918a7a92504a191354c544648792922cd3f1135a45453520a0b72fcae85b8fe2bc9a92f09b53c429233164fd2b050aba554575132464bd291532ce44c5b8b497534ac089132a0c34a4a889150c4a4994b511)
(br 107
(k 9 29 0x1329788712e182478a10ee1768187f10a28aa089494512a74885a8e2465b85da762c29f8a30bf3cc48c5b8b326a2525f95110a4ec9f94528228c79a6e2ba9e8749554c4324948a305e2cc4b4bf1e6146629451843a4a71163b44fc48c5b9432d2949454142fc3a8329620aa1d4749810ca9494514a4ec2c50310328c4ec60a6a4142dc919da0a148c818b329c2de5fc3b8974cc3d8a70a74dc3b52f0fe304499031667989b90b28e45a422464bc2dc8193d30ea395712d2dea798b20a26648d7d1234dc48ca32d6264539412bc15723cb71461822dc7f0b71571cd3f16226e5989706932416e518b3061544af0a714f2dc578c94b42623f85091e4183f8f320a0dc228530621cc544b334e42c9188308353c1cc8b2fd1b14127a4842160b74fc6b5845f99727a2828d9314b41a49490b5744fc9315122420c5f84b95e24d731531dc3a4978f32363045fa8e13e1828591627a5cc324af2842661529792350448d731454a44bc4a55522448d051414c425e99a7a13e2dc8b09491b23caf8b11e64c4b985b95e4bc9189312e27c599da17b5042154525a26e999292fd5713f40d13)
(br 95
(k 9 27 0x4152126a5149e92d16114125aaba265246a4af14e2567496b12914f2aa2bea2a7614f4a523316252b69130b74ac4a53d13d5d455c750a74c4908a088b5244ec9095e28e58a361323cc9a94b1daa885b88d945415670999e62d84f5232524b43a94f16654c5b9132a28589a90b27659d0307496e21c48d4129216eb481cc8296e9883593129c262aa8871a2524bf97b2066953b0aea365452b15d0e6338ca882922b0898a6a2f23a4584910aa25464840d356a4989954b429c5b92327a2c49690b4a51157c768f30ae244989472d226a5790b186264a09551930eaab93d25a16153d2310b59c958a884cac24c4a995f444206898af22228a9a8b3a5a1d46710b0ea5552912128a9d84b8aba8a112a39672621d45bcc3222304515211414b51b15725a5bc919511822a44b4ed12d42c749212dd2f12f1332ce30c4594f25e968a0a0a25e9d835957141414968a746c504b99671da4d49490522644897af61a6578908a08e622c539592525ec969d213b46c82a920d31864c474a9222697a1603a88b18a3288f2c2908c9132504858e940c54442c8b13129c688569862ae528990694a4545411412067684ecf34d43b46189926a9783a53b2dc544af48d37)
(k 9 36 0x26e4b4ac8e910e3b4458891321cd132de4842ec9f2ba25c9f8d3152604b985b2761375152b1e62764b49187329e614ae8a927e8d83352f2144dcab91122621c4692d27e5082de23513324ca8b30c92a44a815a4452f25a898d12ecc28709131da564799352624fc9194b12d44481aea30269859897a5644c69a42166618ab8aa9a24449f8a90ca6144a8d326caf099a26828ab91142c53854885296254a18a897630e165411374a44a55d09753cc281f55c8285b1132524b50b12d1429182b8c625a414528e113246d8115d12d1144a98a236538858b795f46cc30b0a8241461d2d50c4bc5652348420a8989ba4257848d1b28242cd312d14d070a6e949412368989bace26257cb787f2a64154512e16c618a7242c789697544442c2824c4d7a2660ca1aae61c8285b14226e949212222522845789918222d2314e2366989b98a9f96e24c08d8c6b789925a6ac39989176564829533063a42992914e4449f9332dd3b0bb28244c6287713250c3d87528a2944dcb10ce25c518a713b41446ccd12627c888c93cc24d490709768189b89ba4246cd10c5112162414c11da614369491a6324548d12064d82ae9785b18634c9f96e4ec2dc398d31268d888a1614c6889f20a29cb323c1414ec918c32162bc8f0a64a459847a5a26c908a72a64d41868d8b31e62ec9aa5e2ea889730ac92915e29ca997f26253cc5943306ab9731a65249685ba42444688c917624d3f13e26681816e4c8531424f44888915a2943d8b11a610a668969162163ba6e16e4b8a9ae6444819832de24c688c90532ed1316f16e24c5d93528a3148289f2221dc53a561fc3f019240d134bc908ed07748c4ad2d2bc458c327e1863f84dc6894b2564a48993d1521944a86132a294a28c519a3b460a5e4d8748b727c8590514ea3883)))))))
(br 129
(br 155
(k 9 29 0x17e4c8c305a92324e314f30f643ca68c107539c578a49ae2545da6a292a18ba9571e63341a291ab251ca296229a264a9073986182234238af1d5071d22ba23241c4a92723e44c5386192e9a88528625e7989b0c32cc3b88c9763a45488d1a2334e108c92316a4d4b112323430d1f2c221434434523384234c511924638499061a3ea384c92e23217e9a94710a284d79552563150712320e4d52713517687818687a5e48c689710f62a4a091929a384a39270f339d0b0969a22ec56a861752c4e910f20e6685d8798a94d4d712c1c2689553424bc3441e54d5642281481a0fa3ec618b54d4282ac842232384850791a2588709d210a20e58a420f23a49a8911a45d4748850e12ec8c9121763a4799711c2548598a90f312e0fc619411525f896a0e50c68861a9a15e708e9264a51411411163455515249c42d4511f1d26b8a2a3207f16257d2315a5fc9d94712e5d8b10ea254629331364d4919192ae85aba2a2246979192fecc8a0a562ae6188ca9a4b489822cbf4843d8ac9752425790f07321ea1835897a1e2ea6195d28a3348989524e2a4858bb12d0ea2149f95728a5d46695d12a2a49394121c799c210b2fc48cf33042bc9790f17e4850702ed192fc919270bf304a68a69161f64d94315e1865052f11917e4bd4507d95e2b5130bb42c2fcd70d5923504bd99704615e909572b62eca590b24e304969467399226a53451c969862a625e8988d152648a3a822764790b14e55c99842d2f47c5d52705a90b2fc990bb16a29d230bb123504bf96129a52c978a924e4b4959073cc4bd310c926249c5a8e717629cac8f350c23c328a7159224508851ce234548c94842fcab873a0e4b43d84c8c329c29cbb13625a4785ab5214e429550a74c439d4d304ed)
(br 190
(br 115
(k 8 28 0x4d5192b430c479e642c9187990644ca78fb0b326c4f8a70ad2ec484ed0b350c3d88d08d28c1e4b511925e348768790d24f49a8958792d45d89f11a888618a2af24ec9595928626c538a5282544aa95d1da444508889c244c4f8bb41c2cc6183896a61430ca50c35147688d264464a488d2266285989e9625489a89a85f24e48cbb35c654535351214cc2bd2f13549c1ec7d92f24e5743b88b12a55d7512f444628a928a1ae4c8485072326192b10f15e2ea4ad192261dc5490b28626c4f9272b4c9032890ab22483a9351a42d4410d70c621e9a8b314e42c7d3522b24698d0e2242254a91323140eabaa322ea26a34a7a0925649e88d26a53c2089918aa884c9221ae30c6753515a4aca78a71da6943298527a2d4629195b4c1)
(k 9 34 0x38448cc328e484a094d26a2c4648932be0938fe53cd70cd23c57cb317655c888c33cc49c8893528e24caf8c916a4b86190e26a958709952ee52cab94330a2d4b68a909624caf8a529a2469a921162324a08ed2561ae4451912351c9f25e1223b43295f32a5b4c494d14a564a0931197484748c50a526a2c474899282444f31354acb389796a29cc0848c53a423b474a8e25e9e8e1232578264d7192a28a891118a52cae94527a4d4958e9232294ab9531c249d1330cac8772fe54cb38932b619cae9570a992e9987f29225ea38a3ae61e6418a308f29c5fcd728253c95864870a820a5484518791329a8a10d22be58861a9213e8ca4e24e4d53b025a4e238618a899276851c53a42578608a694126a8ca7a0d13b5130d126a54cae8a71d24ac628b50d2264a494129e4ec9e8e152c1da5d89799225e61864b1a2c428d750c32d430d811d22ea8c87f17512f4d4318e12b2254c698122650c8c8d12bc29c6199a88a0e19a1d2648c116a23c918bb1c2344518ed15a444978c342c324688fb196554539450cb2327089329644c2c465a5651c2624792b26a344264a748c5152f0cb2949e885a422cc344ed0aa92a25641c3895329657c659475743a88d13214b32caa8fb306306838b33526244b86918252458a6a314528659072d44458d19a26a90890a7a256a2888a3225e8598612f0cb48c229131924c5510ee2ec349591d22cc41c9523261424cc51a2294c693d1622a45a8ed2bc29c5a92335d0f))
(br 176
(k 9 34 0x29a2aaae9192da0c087d264631661c4918350aa5644aa6a224628c124213e2fc4d94731a2142863a4c688519acaa1e2baaa9191523044d52f12b48448c5fada10a5557500aa978a317e48535544af0e929a51d8518a6488c8991553246282da2ec5199219243ca695329e4fcaa91325e31a221323882aa863ec238891822cc62a6a16a3148f4b407d13643cc90ee21d1107f264749211522d42bcd119a3046288f0879923445a92e2cc9303fa224d4a70e91322eca689b1965744789114e3ec88859ada6043298518a46860a7a5141d25dc4d88f26a5c4c795f18a13626a4ca5e11c59cc108b4fc30c9f2fc49c832ae11a598618e92324b88715929ca189329a51d0b10b13e2bc749ae25a5040b32fc6292f26425a5fa0e25454a6a20e17e4c98626aa293d12324c35d0b04ca228c8264bf1825b49e8cd5644cd211071aea689085452f4d4ae899143132af8afa223444454f12355c5b53f1235049589aa322a26294512f42c4bc9fa4e22cc93cc15e5795a7da5e56ca192b2b29a98d1355740ca9ab2a1833264ec459b103c9f6a8a6a52c7488a132c28d10c915e4441890a24e4a84c96a1866298109a9271d2a88d118aba8a904fa5a668978649f650c4a96729623c74947276a288d0af13532d3d2822224d5191111868584d4c944c46408e518b54d4a694511a16ab5888a8e344ac8cd09f324898a904fd2f232315352bd0712d1764cc21d2b24644c9312726a599c20b525a888baa420494bd3509753c4d54704ca5e5b4ac993116534a99212ce8984492229c4b52b2ae2422bc5f92f0b315aa885f8bb1222d46892a5e43852d0c16144785a932214aa9112b28783442fc478c943c89a5e51d450bf18251c4bcaf2a42fcae885a8aa0825a6492f2a630cd08694d43298914e234ae85f9322d44284ca8a524a09111415644d4a941ced)
(br 87
(k 0 0 0x0)
(br 162
(k 9 30 0x2b22ce29427cc94bcbf849cbf5ac43d350bf5dca683849f17e26c3d89955ca18258a5186344384bb2fe5342ec7b2864b88fa8e0ad14a9793d2325047495909f2ec628469626580d65885f2964f8832ba4f4548851d22844a877136334688c516a23d070c30cb1861dc7d9752865751f1362d430d0715234427c8c95d1865f90e24e27c3ecc94ec11e8392b13e1dc4194f1f64848989b19a214548c50e13a46492617e12742cc32d650c2b87711932cb30839863a4a71ae1764d5192aa4f4ad9412925d45085f24229c3f8fb30c4d8852861626b8b513e2cc2326195a18a8989092d11a5c4569410a544cbf15928293843cad324859ce26a5349e93129e5c45a9412562a46284c94e3a4648739662fc8586492135c0ee4c8afa5e554a094d04925a5890b18a26a5489a91a2426b8e90971623146694f116a38ab97b1ae17e6594d29e64853d7329d1f0a0a0e13e18683a6a3247394b38447c5d9260e1294248ac88397e0c28f93220e428a595a15a5887394126a6484f92614a6b86189f19252c6ba9a15929527464f30348619123844d8a15d45d8a490722649cb98fb2825684bd492b2878568aca0e738a48d1142538978692cc27c2fc710f62eca395212156468a9a23e1e4798a122626c5d99209f2e247cca8611412342892d2b2524bf0a52245985d9924c4508e114e4281a49695911e554a791f16a5f93211e29d43107083a6a5055f1c21ecc18f328e17f324a1907292282ac8a111a8f818d5f1c44d456496a3e25a9393213e3cd7110729c1c2bc8c924250c4d95111e1854d32ced)
(k 9 27 0x3b4889763143f89313e5cca68f31323a48383aa6a3b43d9271e64c49194e59caf94d25e24c468b11f66085389aa1e57459d8b1553ec29d2d087a0e908b98fb48c23cf314722c4bc909272fe4b4999232e62ed5f0fb25e3f825e35a0e4848c8aaae64b4bf92327c9898624e4849992d21650c9f862a1ead84c8fb09094e3ec9f0973454f0e720e3a4ab87b1261fc9790b0a623cad8f31f63b848c8f14e50479879a0e444cd12f44c4bc9094b26614730c870bb39ca08a918a1fc859272864fc9193125a53c3b9133241ce5394114655c55d2f2664c43b4a097549cad9130fe41c9b060496a6a1862c9492ce2ba4fd750a724e99861aaa4c491a224848984ba9e0eebf8444b132a43d6b03fa221864f97532a5684ed553a444430d2720e4c4a89212ae44d2f0c90ee5fcb388714a4f4162ad8b544453a160a8a325b50728261cad8c51d255432a83a425cc9892d21653c21d3f3cc28c5ad1927630657d072422ce222c3a5e3169197313325e5acca8c52769389e97f2e648c9aaae0fe53cc192f44ce70aea0e4bc9d89b0fe52c998a514e23c8592329e59c2ea93a9209f4d447a2655c4d5311116046549aa42222575410b38ca968f33b4bf0bf0fb2c4898739925042988511e1ce1fc9694714a25d331072649888d15749c3d8464b126a14e628c11190fe4c48597e242a387927e798258a343c2324b4e7176498648b13a427c5d8e948cd7))))))
(br 104
(br 115
(br 162
(k 9 28 0x798598b147c4a88728e41c8c9416d4969490f2484a38839624a42495d1825f87b13228614e839410f65acab9513b42fc9b1b50f325c3d90713251ca789b4bc7d85989f43c5d447d4d3843845887910e41cad0b32d411e9094123251cab8b521e304568ed49c5048c8498ad11e49c339621ec1e48d14e0e2528ac86724e5c4318870924a45383c9e62c8838ad43c29cc107324e4c986162234709332524ac2b51f14343c3b8671322145489b29e24c4b89f32411a598a91e6464a184b93221c0d65994a2d46497328e41c3da2617e4849d86d11a60cb38c927a52cba85653b26a93879a562425454311920ebe83092755cb8890a9a2565ac93a8e17d29a909da1e62cc9392b4bc5a88c83c9c22be798a6a964cc3688d27629ab88ac899126bd82c54d3242c5750a94bc64d4306111aa88a69433b45a8a188d25a5248c9414d42eaac94149d1f12f129484fb0b10716745c48d1c20e23c87714e2d4248c918226456a1e1593b42c43b87f0ca498c90a92b44d8af87f21e26c9787718c136648f60e22b8998c910a5284290e15a368588a941c2b57508d3040d47685990a324529322d447cbf44ccb)
(br 183
(k 8 25 0xa68448313622cc1c59d0af5348c889952529290922d270830d355744a84496a2321529a89515d0c432d810a53cc5a8792c4054ad1755242fc5990a2924a49187d1225a42c8291d429499025c7511e5689b13e1e49082a8452bc5180d057aa22345886a2a430c1a94a14ab48ae9321465544390a0f64a8a093d2424d4bf3242240a8a913260849c60861a1e4fc709595745682492a1e4574cab3226aa58aab1a1965a94d15e60452a220e2ac8a74d43a8ad0baa6ab68c21d4d898d2ea55caea9a2323e8a90a9112544c11351944c89095d2b2a4851c7529ad48ca96d2145d58513530a55c8396d60456491181152528b6935504614978c1232b48aeaaa33e26ccaa2226a26acf9554a4ed)
(br 190
(k 8 20 0x4d426a50d5d1da8c93b1e6534282a8a7a4dc2264ba5e4a4aa9232165887314a5644a88909218432d2915e1862c4324a939214a30a0e1e6ae8a714962411a548a514e2cc76b020e21cca3484544449592525d4b52329a9752e23b49487129a5644c96d2aa2bca093d25e5a43ca220b32344c8753045643243ca224f48784aa46246c2895ad255476891a5e2a24d4c115224685856c64a22674c28c1132534c693d1da50c97a520a907f3249ba6a2546755515560ccc86514e3047692b4854b)
(k 9 34 0x6b2ce8c8a717f18c2b84cabe22c5c4771c243c9e893a5e524b30592343c84f96a0d64783c92a14a3042d659a8651c49cb51e648ca792f28c2645a95a1fc3044d5110f24384789093e4982b52d1325885384ca224644a8871624845292e2241cc538a52a414a15c248792cc498b528e48c4688926c28c90a0e3244bc5245a9354444b48512a12d444a5097a32b3888a4648424688ad625eca893b0a24eaa8358999211cc95913146838358bba6651ca793f27642c4857909b44c4792f06b4f4485553ccbf19f121554a89111434d467d1917e4bc464971322560ea465270e625cbf8fb5d44cc9790f41c5449088924e528a1896a224858119f2425454b0b315a26a5f89a6180c259aba3a69085655d27aab87b0b31824d49084452713225cb106752c1555955406aae89a04926aae9c21664d86090a0852ccacb0a10a5a4451692ba4f40c83525a52cca8752824ac5755725e5f86187daba504a49792966544d5590c21f4c68971940614d59f15552c0c985085234554990994b44b81996626c1fce129c41c909432bc222ae9431961644498d2da48cac87b1265c43883a9824bcb5046aaa4f4ca82d1924d4588e12a5290ad2962b683859a3e44c4d87f1472bc32495a4220e2b47990a1e693856a462969785795207f30c5694e14e5a80e68c89b16a7992b24e2329191f2ce3629a8b30a94bc9497e11a60816296a0e52cae84288d1326086095249c568913b537))))
(br 131
(br 118
(k 8 23 0x1814d41262348707d11e2549f09310a4b84f95e5d854aea25249d550c14443f8a71c22642bcb10ea2940aa3a8852564dca099515d614168951524b44a496a8a21e464a50f34d45055105b1e64ac8c9351922c53b15e5fa8a39982254ba96725e67ca592b1625aca187b26624cb790b1162b46491b47c9f15e22c529753122b4a694128e4cc499190af46c27d2715d2368f82da6e15143c94af61262fd5309a87e4dd2b1490f28885192f22260986094a4eae98114a52c4d4c0844c850f65343e9554a4a48c351428aa094959c5152f13b182cf8a2a5609aa5eb7aa22924a43c94d4444457d129464352948513022943d8c92222c4538af2325452d14525a4d4aaac246ccb)
(k 9 33 0x58423c4d5472a64bca4a42574cc98d2d22325744d4bb1f4229ad04a2643f83094a664115810da6488d2921e4ac864ad230466a2214ac284a4658a50fe1e49793b3254d12d15d0f214c97a6a3046512d26aba81f5292b2294851950bf32495061a524bc7507519a2229a96209a93e618cd12a5346093f15a12a5884f8731865d87b0c91624785f8a90f609a51aea1623a84f8cd24254430d1f0bf4ec549570f6528618b11222643188b14a2a4930950b14d43a8a521c3f89494e0ea2942ec9f21430c4b4bf34c2fc88aa62763ba1625a4448c96a514149264b08614d43b94d30a092ba88512642c8d84bcc34644a861a222966991316a14e3c8890b54a4224498c9252aa8498cb29623e6989f1465882c49326a21c5395213e29c8888895a2a4cd14a26a2c4444b52bce10bf09a9862ec7311227e5a87f29e176478e10e129c4c84c84ca222d45891f1c21d44d5292424f84180e24f8451ac3a95527e2a4318972fc3f8671321ec4fc8f11129ca512d09f97e888419461ec585210ce5f427d4513f554a184b8a612e4794b0fe29d7b08f222458324872223b85f846aba3345551128a12c548c111629c708ad21417c9312104693e9a98b14e15aa58b51211114d49997e03e16c8b05d93e3b89685dac21dc4992709327d3f05b09f20c7d09aa6652c9397b0fa22c5a92e14e3163581ad4b0f69a87d0a751c294b1121232258e11215554509f4ac2b65f93b12e22c5a52b145256af849b1627e9982da5a8f99615f44428a294ad96d2fc5a89529e4dc588a32e654448a322328994d0fa50caa92f12f49c9087754c162444970b132ca785897e28c3b84c8cb29c28e8fa860bf2645a8b2222514c308914d2c52d07f1f43848f34cf3))
(br 135
(k 9 30 0x9a92d1530c31294848d9950dab089095e2a4a89692ba6488885392f4d42287b27a46c2488742c48c295111c45a4ae921152124b10b107b1466492a0b12b29a8ca216162888ea0524b44a5210c32942948912366448861ab2222bc8cd2a252454aaa143092648891354a45496919a23c8d8444be84523e1dc578a5152ce8cd55432d2f0cd4f419955449525890618b16543244b8a95b44895a1355b4489190ee324578972364bc1f529152664c683252d25229c4b94a4c8968568ea254c104da5a5745d9192424289683ca225a84b48c9965b4a988715a42c9a8c16144bc32c5f93246d452de9392b152654c293723e664c696919a14e968b512a02932c3b94725a5c4ca88d2d658545119214655530b094644c548b116a2b44289b4bc2766491e12d4bc4790e08d29d230971762145495e1554bd0b31228a4bc32d551622d4ab92326a948a292d2942b45d8af31a214574b5129554555692b225466a2212a34c57a367084b45888d08e5d84f8a2a5e28cae90a10a5989708529c304d313b2b448ca1a3e25a0fc479862162151b15134a2a2b6896aaa28caf097a6a8c8be85f8a54a4968952328884389f614ed)
(br 95
(k 9 23 0x23e0c34bd2304a4b112a4655d25e294668c0a6a8889393f4f42c41949a9325d44aa5a21624eae9231465441994452726a524a797127e654a0a5a4848987754c0ea6186194a1869192b27e1dd1b10a26a32c2ba11a222ba32c9f96155c4d51330227e8d89693f4ac2ba88b2a14a8f89090b2ba6542091b22294857521252ac99224623647d0b4dc25e4fa8a30455d2926a32d1f12923c48c94a4226a64821ccb2645a51904fa52258a49294444b4a2935226b084691f2229d84d49093e4ac2d94918c4448f92b2264b4b09451524d54112112355cb109f2aea98ac9952aa4d4b6a1623e294648a3ade5844c94612947cbf8672a2584b791130c1648c84fa424b4514c313648c44caf13525a8f89aaaa25a4ed0b096aa688a5e13247d373b455c4b4358b8a3225aae9230a50d6768969374d44fd815e425a2152f27e3469d99d2c24f42313b12d42d5505912944d7312f2262de8c89fa8a6589693544415325d2f0994dc8d8c313e44413e858cd28a324872464792b11924242c9b91b16a256889660b2538a88a2a321e49b8439120f2468c11712a4c484f89725a2149913b1469184ca362565149f8772a2648a099a2ba8883a8aa99a4ed2947cf3)
(k 9 28 0x2dea498510a4b4aa95126e30a9493d28a12a9a83f94a0d62152108c8e127c9093710a28d3b05986b4447713528a468708ed42c42d1b0a32ea2346591b28e4f44aca293d564528768a548448465a4629e32d3514f42cf313527e1f65b52136a242918a89356943b5951755249d889919236968ba92a1929e84a88da4670891a56242aa86494b176888909190ca3842a52b27e1d529091a225a95e1c214e4c84699625c5284b4a29da3845689a9325d44a94715e2948593711661870a82186a685d962256978548ad0a5384c912f0ee22c7b0c30575bc998f31629185385796642c3b4f346c129574a71623245291b19a535110c92224984a8939e62824d4ed0e124e144ca88d62c3cc939a64ec25c79ae216639966264699190a2294238570e61ec4587712a51c7093b214464cd0f31a6162269521622a43988d14a4387987695a5385696a0cb5341e4549e6524bb0c32e26081869a9da294428a915e4fca5852a162ec3ccb11693842c52322229a246aa95d33424c52ced18657c978bb0cb385451b12225aa5214514a264919966243b89522230c569921965c4268ad26655cba890aba2eca08cd18248c296b59554442bc5296a192a88a68ed1c232491893b0a8c8708bb9da325450b10a718649c49d6b32c49cd30871cc4a87b0c94445a8ca95e2922bcb31111dc49ca34d56f27d1f)))))
(br 89
(br 154
(k 9 29 0x30c9394e09799643c53a224ec9b90b2ae464518cc98a5b832c61a4e7982b4cb47c44c5b8610e647c8790b35c2227995e19630cb50a59ae7684dc8f98619c6b8a30ee25e55c8f9373cc234ed1163325b8889050b69397e1e67397e3ec9991f24e1cc2393d14e2543cc8f92f08e39cc30f32ec1dcad09f28c1e48c8992c265856865a328985a853a1632c4b4e72b228d0f0cb3b42264649b9273cc4a85721e2ec739ae1e649c978ad4144b46588c9ce18656a92489210a507399655cb713f3cc57865a3e1e65f85b8bf42c51442d574bc0f26595a54817cb71965d4b58972222229385b9114fc3f8af17e47c519a60ad30cd38ed28a264664664bf2dc858132a29869788312f1fc43c930b72a460d2110f17e4dcd310f29a1f48f8e725e4f83385b97b15a2450f34e27c54a861324843e8d335c34ca59461ae5d84f50f15d28a2dc5492139c27c5b9672921e49796b4446b8469da6596223e11a9385b07a4fc5d93725e2a44ac2ed1f3cc20c4dcf32fc27cb10f304b1a4d711f1ae2fc258ee25e42c4f92605f23e4587697e43c5a9111861868c828cb11f4464a739c12a7395f1e64cc4f92f18612a9d89d9da4444c92d2dcc112b22215932d1f0e722293873a5e25e628950a74145183992f24e5b86586585f39c8fa2615a28c1fcb74dc222738a72ec4b48f95e20a5488f89f2d42dc9b97715e5ac9d94334ce1)
(br 144
(k 8 23 0x8796d05348b08c948bf39c5adaf13366424c530c15641a44b4aa8ea046468950e724c2dca518a4dcc3093873a8626c9b9615148d858aea1e64a89b8a616e9798518a18499a561272dc3e9a62524bc4d9f61614a42a4f312b27cba94e1f69589b2c25ac1f8532362b43f8b111e498a70c189646c3f8ad13e14293986096578bf1ae08b4ac4acc312b3ec584cb159182538588754643ed3b13b1421d4498a65b83b9191ae2fc578a33322142fc65a56528589a6828234a70691421641e96e12e4f8af06096e23c519ce16e6b8698c221e5d84ace712a3cc6997e12b414cb0a70c139c144b72921844b8491ae32c8509b9a616e73879b0616e5396d2a460c538cb1765285289598635ccc87997e5b4698610ea28c53a3276842c9b90f25e948fb13e254e9)
(br 149
(k 9 27 0x5a899a3e33217e7394a62cb79130a52bc2bc979135f4266738f315e9484cca54dc3cc7f0b525c20a52a1e21e3144bc2b8851451164cc589963cc9685a8cb4fc47cbb31643c4bc4b98627ce70e754cb08798fe266578e919a4988288c94a19a8f94e1268d84c857cf34646293f0ac9cea688d26227e948215190fe5289fa7a4ec1dd0f14e14d39d331192264a80fce146c39c8da5e14532c5750f10f39c1528793f534ca8e90e744c4dd331421968d88c97e28a46d2f4144143f9f65b81aca1a52464b79532765844b8951192fc5188f9e6232828948f316a504a2830d1939d371452a29788fa9223e39c8c8952a426e5b8fe2ec2dcd311f29c16ea296d2864645352d1462b4a8a1e21e4b46591f46ced4b4618b52e254c3a9192820ea65d750b52644985a8b1114468e10b53b42d4969491c2654e715e12a39d3d0950ed2fc7392d4fc3b56d0af0b75d54d0b52ea978236a0aba464538af8aea4eac89399a4fc5753d17d4c42c473a924bc57a0a0e710f27eaf93b2a63cc618e157466866a5e182ab8ca94e2bcb694d4a429a564a493d25e3b5750bf2a6254a48af21e49c3ca0a4b48d9611d24284fd7119639ca092729a5d4948cd2945d44a55d47d11)
(br 159
(k 9 31 0x13e738bf1ae43c538b50858964c85650f32c42d270ad11f2aa4f4318af25e659c221e748fb2261ae07724d1f3cc39c628cd1962264a4f30cb47ca50829268d87989985f92255ca09ce1ce878cd23e17e8d8264bf29439ca715e162658abac21967088f8b134d1110f1ce2bc8f85899625e6b84a45497e7991b1194dc5849ba16216538859a676846499105082932428b24bc188c09051e444cb11c25042c246c504f3615270e723232d6f10b1da4648d88caae2c46998225a29ce90968b246460a5206097eb8a2218225a4ca1e2761c2899310e94cc978b8a3643c948b8a0a444cd0aaa2226e29ce125a3b45892a20a2761a6858e6284304e71052be5d447073a16c08f30bf21ebd876a2632c2949e92924e414e12a5114149f29a57cc09592de4f49d94525224cab8a11521844a53123608527cbf15711c27ced2661da9b85f9ce1ce6b82298a0d255444559111264948c50a143c42ce90d7222828949521323153b10b25a738e608b6444c8e91da798768e72226584f5272224a4a29051ce46ce1574b7)
(k 9 28 0x17e27c24cc30c3126739790fa09143d0503a9ce5a86194e24ea08a192f252584578ad1d2414a69c212624e859374cc7d8a883a84fa761ce8795f574a68fb25e2bc9e887a0a20a5f839d551863ec4d90b2864bd2923e215110a2a322ba878e14b42526b88ca3e4ec888739112de3a4a29512ae414bf1962bc4dce15ac2fc618c11374b42b54509f4a426cfb12f1825486194218239c9311f38429cbb1ae23e659da16a1865f87708e4dc578d70e132d1b04655727c9e8a5085a6e2769397e9692712755c5a95128a4f49883f12c27c93a6616c3cc7709f5cc2fd1b0d71daa48a111b0ed44d2f0a70994bc29c9f38416e9d85ba5a1828c94d16a5247694310b29c4dcf323616e9791e17e57c8d92f4140b65b876a36618618bf09b2ea5349e96e4145245b99a5444bd331272142aa93a8624e52893a3624eab85296a5fc5549e94b20a27d134442dc27a4bc8891b57d5724c4bc5c51b3ec4a42164789f08b2fcb710b12c304ed0bfa529d87695a2e6a1893a0a24e27a60a2210b2fc42d2752c17e939135bc17c3b4bf2ec44c8c8ed4bc52c9494e18249c978ada229989392f30c18a979733ece715514e4cc6b94d27a5147694925e3f81fd110d30dc39c930970fe978ad8e61dc6b8a71292224bc628e92dc9b89484c96249c5751113756482a1605b9863a4b113e52446ca711c30c1cc9929442c8896a16e7d89d8d71d316e9485b9365ccc2897a9625a89820a8616e7385ba6e20a568ae92d464ed43d53)))))
(br 84
(br 144
(br 116
(k 2 2 0x1767995d)
(br 118
(k 8 26 0x5b8e72dcc090b1161924389b1ae29c0d8f30e648c690fa1431ae3567988d26e5b8e70fb1ec9383da3e2c438a6a1aeb685b575214a48254b71e64dca19760d230ab6937136284a48b123e34cde82d30416e2868d99229a21e4ec451a62c4584c926a26c50d493047982253b49c8f8584b71926ba8a0f32162341cd1f1622553b2922bc7397e17e252428569762dc6ba5e10f50c39d4d3062bc7992729227c5385397e4bc8d8539ae26a1a44f9a610ab68896543ec9d89495e5242bcd312f2fc2fc539ce605050b70f32fca5)
(br 100
(k 8 29 0x2464c430851c534b0a9e0fa99996252d78460466088388a0c26289987d14c2626586b3ec48d1b15a25249c9d9851ce22cb707d25422c4a44294953c8d89b26e2fcb08ad5142dc1f50741413e49cc48b12a635c9b91f1ce1188d35e15a2289a97e3155d1354bc4392922ce71425d423d050864ccb707e1ac3f89310e0fa0411f4359964f8831291ce7d8b595a25c8d87d8e72ea2b4af0531334144395341c3ec2390709496e9997b2a622c4ba6e0e732c43a3e0ee0867d819a465140ec7307724c299372f654d2f07d8e71f4999360771ce47c4388322641c4159f26e304a98fa5d8f617527657491893a0a41c6299621c27cc11f62a621e9193b2c24a4a293709341cb71750cb2dc57a5e29a294b08c225e2bcad1452fd2b0831ce1ec41c7712625cad91313647c22cd70c62fd0b12b0232566589b8e72ec4a8b69ae11e4149bb2a1963d9bd13348ca29872f623e2564dcb708b35d5d0612fcf3)
(k 9 22 0xcb2c29a85098229a859552d22140d2798bf10e0142dc468cb0a61142590a16e1962fc438bb39c410b711ade83e85a0a739d6d19a0652dc29c8d29a10a3e82d0f311422c4d136a2a5210a26a22c8d13e4985b8328b6a6a738150e748cc2955145116798930e74cc24842c7d0a63cc712c439c79aea1a635c5f92a3141713149e88f17611644cb71ae2fc439ce0bf2561ecbaa660b14cc4b996624a29e61333cc8529425c9789b96e294629f60108852dc7d1362fd0f20e26c628bf26e54c919160d20a87707d284a483588f0f61944d8bb12e054838ce8a6096a480f95e5882561a47d32c4793718254c5789b0ee2fce70c28d22dc2dcad2365d4578a129253808a539ce2c45790e08a3145d8af25e23c4d8a9a0e4985783c9892dc3e8872923145f9290e2124610b71424d4c289b0ee214a488727e46c5789b9ce314699f61e650c539070a75ac8d8332464dc4c4a28a10a641c5794d2664dc4482d0c21945152919d334248212dc534b12340c220e266578fa658659f64dc4d92b0fb2ec628bf29505))))
(br 159
(br 162
(k 8 21 0x8d8839622fc4f84a58343c99897a5617e32470a3e16e4bd910b111a988951950c94a4cd04b3a42dc6b8a74f42fc4d4ab8c943c46c9d96e2ec4ad2f1424dc7d9274142be26cb08e917eb988faae4bc6586344c22c6987d1760fa26a8396e1268d84b1292946485b97e06649c8f9291d24dc99093414276abad614147c9aa660bf47c9d8933b4f309313e2ec698898cb16254cc28692dc8f8a7464bf41cf309f2eca192f21e414a483eaae23e55ced13b0cc43d3713b3a43b45d94a10e3f8a114312644c508d326241cb70c926c1d25b8a1292538e142c51c569752a643c2fd0b0cb4f4b593726a254a19332ce26a2cea09912ea29c948a527a8c8658990932dc7d8f318a47c21cbb15a29c29c9527a2fd7312924e3ccaa87d1f626d0512b4bce7)
(k 9 36 0x17e16b0d42dc7392a14c254695d4428452823142c426a608d2828828c227a7086694e3ec5b49911a079a2652c438b14d4858932ae4dc5083053514e8f90f11324e9e92b09526a4ac8fa621e63847d91f19629c4389911a51c255232828d84aa920b70b72346485b9c2246caa82262b894912a0f35046490f216694a58a76b4385751d22469e90a24632c8997921e0fc7494914e3349898a2264ac658f313747c878e9292a68b894117e41c21c5bc9947c959ce13542c504e72e21ce9e94930a1cea68738ca1ce628cd14e8c82fc649071a45b88c8fa44c538c10a7334324e11192926989da4e27a87a0aae821c798d21840488d2fc699992f2324a59a52e2264a494d06a2c42c5751192545250524650c3251b1820e2168a9aaa0d2ca8b594915344cc288525646d811133855d0fa7682fc458c11050b4498c921e0b0b3e20ada5348d87999628439d3d082882588828352dc2147d053b02a5885a622c2708c499aae92f4a44ec458a0996464a50b5a524cca992f27616e3e89992f5544f4a70e73ec535491292aa2dc709b52925355d0c912f3853112916eca842c8f947312ae90714a534b09752367982da2bc5b9950f23248d92f2152912a5544654d3b41daae8cb06a4a45894d1d24bc2f24cd4d23eba8e72160ed1045293132a5f8768324850d25f883a962c4978e90c21f4a688a33432c6550429426247992554c50c5845a7a94967276674a18cd18a17e7983b529304568e91f65bc8988591b5049892f2ea2a6aa8a0a9a17e738608cd15a5d44bd4d1da8c864a9213b4a52741569))
(br 149
(k 9 26 0x44ccb27655ca78af12652c12f41449ad221cba8f346c5a49f0b722c5a49e97e1414151914147c16e3ea1e29a4ccc12462822669492324e4f4e712308d2dca7132236414919813ec4cd351273b42666595725252c5882dd292fa314a194f1322c4a69372625051b09629a8c8509da232a486492729a266798cb29673894a3e23e4f53b10715f46c8f92648c1c219664a6a0b74a49eb0a1946244a4854145348296214e3b4a487d1494147d93e105214e716d19a388698cb2644d46498a2a68d8e943d5d0cc458ad1a624c6285292e3244a93d0324e70935fccb14a5bca9a26126978989d225239d1920a46c13e22d5d12e8783b9761ce438fb0bb3b49b824eb3afe28ea78ba94262c989431d21ac1f882a0e4ec7096f0e720a878135134a4414a3a360fa4dd2f10f3ecb706594f10e739360ed47c829672a61e68393116e2ae938b391f106879610f33a49788f84c90e8d84c8b744cbf10f0738b74d447cbf6144a8cd2624f46152910f4148d85f9771ce9b89b29d45)
(k 9 31 0x28a4c8658fb23647c9389521620a5f84998248cb109535c2648518a099a3249897a1e21ea38bf24e182919ce093414cd05f88519a2c44a8e735e1182288528e5a4ba8772ba2fc9e9550ad39c838951c20cb5cd0510509f4a50b55c10a414878464bd99065a1e4bc9197523228a8f8e718a26c8d8f620a5781155d296104588cd27aa099229617e4289328642c9194d2ea59c978ad15d504588a291928248d051450d45785392a286699da0a70592924c86a1a429d3118a2544c5051071572dcb787f2ce414af9473522b427d6142c768f320a2b4af84fa8253c35ce70fe5e5271c250c2d68286b32c32479ada3ec988948709965845acb09670ee53cba96f1da9395344c2a6899260ee52c5892316f44c4387397e2d652c931054f51914f1612fc3fa6e065a5225527226534a18ad26224c9190b26e3cd1f0ab96e226588bf0a69c2658650aba4e8286b8cb39c32c5684ca0a1dca98ed21639ccf93766432d1f18a1295ac899a91ce252bc9190ed4dc49ce1087134414d341d0f57412309a8784a50f22642cd71e632a5f99d18252c9890726eae94912947cc0b4a0fa978a510b12943c3cd2725e3ec39c7992f44c1e69395f2ce5247d933049a268f832d1323e16e708e71da8388384514a324708fb43c75ca98b10b755c7390f46444c6294b1c2264858ed232a68359130bf47c7d90f1763046495a14e3ec7092a17e44d616140bb2fd1328623e538d71a64ec52c898e70bf415194dc1ce34d0f1e65c424e5b89f15a4cc414bf1e634c2fd3107b264534ed44cb087397321e4985b9271e694894aae25239d0b0cb10539d8112952459c82a7620a32c39d732924ecab89d8c22865695f0e743c94a32b58899071e642c309610f31ce5f87398a34c7d8e10cb2b44d51535))))
(br 79
(br 159
(br 183
(k 8 29 0x53906a28f32c250c3b95505b1067394d20a1343c8658892b4748e10e7324850a710c2ce4296b26229459d2b07e23ca18fb18c32c6b04297e6b842a5e0cb3b4429052bc4ac9a90b25e5ac749411322fc69962216444918af08b39c9796e2d447c48c608a71e68894524216ea19492c2534749310b734c7085f9921112dc3e8992da29cb08e1192524a1a56246978fb05a9e66b90b1cc39ca19111d23b48285aced2fc978958732dc47d0b0bf3cc3ccb52ec2225f9052aa5247094d2862c4658a50ee4cc5d88294e4bc6b99a2fe4d4a98572863cc978d715e898698c91513b4958fb14e5cc3a4d70d61a64ed7f2860b67992f1ce2be1a65f97314e35c3b93530a514c79212a63cc14e6990b242614a28636fc9d96e28e5ac9d92114a4bcb69850873cc39c76a462aab48aea321e6668a390a50c4ec79a8a222898a091126a55450ce747ccb14310e47c3b8c58bf29c7d8e70435245a8f32ed27)
(br 148
(k 9 29 0x9694d2c4768a70e655c8894d2b2414998ad8d650c22d811c20e6242648fa0faa58a59322bc324fb4d41929690a504242ca8c9182695692921ce5348385d9274b4a58af21624c304b71075642fd8116210a648e914b3843ec649350d7534748e129421424242a5ab48538991d23cd05614988c08e91c2444ca95925e6945d96a16220e3cc2c8888492d44c97e3ec3e85f9ae1323054b12732c0958505b97e11e7690a1f63b4bb1351ce55c7d9121627089a855162648648b53a449c2c4798ed2fc6b9570bf524a58769760e63cce70552144988c8b71ce4447d1113ed055742dc608e1162444348490f220ec094923e32cb58e92425349699a08b2fc1cca70bf3b42fcc91963a4214d31ae10a4152125e1da4848f94921639c8285f8b74ec2865bafe28697a4e12610a3a4cc9075750f064a9a3a4608bf266216538e13347d8748c11323b4978932d419a3984294e18c41c931961ce9989997e112798b52ed45)
(k 9 27 0x83a4e10f50d2d664bf4c48294319941c708a501c473574b515b43c4b57f0bf2551109897e7985fa5e3ec09924e8c92d3043e90f1f617e919ce0732fc939920c141c968a7a4e3cc979231f6158398d352c214a18e720e6b8969231194cc8594755c41c8985b9ae4987d8bf484246648b508e1627387f1c250c158839132ae48cb70e742c41c1c4d724ca58a71f60b7214d360429c8890725e4cc444bf20a35c2ba5b8c91f429c9513348425e3e9266681f4b71d230449ca715b2fc3ccb51574bc998e71f65d8484264af2822fc1f4cb1820ce49ca98730fe24c3e8832864584a9052b448cd725e648d314e20a4d44d5110bf2266484d5816145295912d3a4114cd079282b88a895d0c442c155053042a2889192d656438935182224950af12b3252104c8fa9796e1233249090b17e9984d527256534a092d24242c9988399a24c4892f296304578bb17e79888864a0a7d84c96a0c92324b422c65a6a5c4b72160a749c969764bc49c66a8216e528af9734cc4bcfb0fb2bc49cb53842fc08a42992654325051e620e4b4e11195446085fa6a16e888b5122063484ae88296e192968910c11c4888489c22d4bb0d70b552c4293276ac217e2768c85f91941c34d1f1054842c50f14a0b7604c91d21a6858699c24bc1ce5f896a164c48f85b9e6524324ad0bf21c4c52f12a29c1a695913133465050c916e908649d20952dce11210a72fca52143b4b589ab0629cbb9472be54c4493b1c242cb48e90ed5248f81ad211c239ca3ab2116564708a71a632c8510711f2c24b50b25e384738589e62d5410e12868c86989d8d682a4e16e2945391f1e624c14e5b9c232ca48b112a20a3cc7d1414bccd0f30c141c484e712f4cc3b50f0ee3a423d0b2322543b5051c21ce7d83ea3e16e448999431d210ca705b8e61f44692f1923cc9999a19642c3b91f292464449771ce5ac9d8e90e61c4a98f32fc2c4b52ed45)))
(br 149
(br 135
(k 8 28 0xb719252cac864aa244c578919769a8a71353eca99492b24b51124e264a58ac9764644498625a254750b12b65a84b52730432ce71114bc4d4cf89aa9644d290e7186c6864864a225282ec738c3655690e7484149654c933422239d952143044d45b9513245aa8a17e32c53b0a0c32ce4645b9591a658457a6a39c2b4c91352ecb492d16144c41d851d24a42b45894b196a685d90a06930c6992a1125289d8a53342225da5e0f22645692f0c31ccb5384264176a8a0e16c4b91f1452142dce70fb6145291116a26a534c108534c54c8896f49ced0e91922540c95747d0ee62cb712329c5283595a14e16ead97e2463244995325e1c27483f29a2c45188d0f24c4489212ec1cea798219715c134930b71fc24c970932ec538a68a3196198575270e63398617e4a49a833a8a39c575851827685d95e192196445992922bc6088526505)
(k 9 29 0x9aa2225e0f34b47da6a2149d8cd135564a08bb2222ce4b4a0a6657d1f2ce88879b2e464b48658f35143b4b111154cc588899a18c214a50ba93525a62caf94747ca99821865d8889312be47c9d9452fc4b44a88d2a651ce911123e3ecbf8e928651422d3b1c264a4e1c22943c8bb5f425a4d52758423e97a42034dd31f628c9a9da182214c91c252c3a58547c5a9112669481925d51109a3845d93b0c94d47d8e901f32c2555714a9398528a4849496e23e11f3b49d93525219c8c8f312e295451452ec32d612665f4a99115342ba66429c79a4262c484c149c49893aae19ca68aca8a52ca482ed5d28a24c9d9ad2965c4a693529219690a322aec28fb1d24a50503e89510632cb68a54449a85f992514574a28bb2a6828ba864a8e768d59e60b732ca88f30da2552f44c13530c3b9a332a694c99134bc69941132384ab8b716a1474bd111764b49995e26a57ca88f31054cca58b397e16430c59cbf54c445690c31111f54d15d50c4d4b098224e52d491352d450c44c7d15e948a68a6888a92ae96d2f6294459852966682d5273a426649c5ba0a9091f1290ed564664cb1055a43e94325e20a8994924224e5b8e9082a4e5da8a15b4d43ccc28b51da4ec9931252474879a3e226a692108e51d2d41c2dc53490a962fcc092914e574968cd48c2dca494126a5144491925244c3192307322c8f9271262ec418918bb0b707359c248710c63cc158d62b48f86708326448c4711149cbf0950baaa25395f0cea18134a197f20ea995d10e52c9499f14a514588fa08e2a274c41899a8a1354306512e264648752824d46752904d51448c671474b4418fa10a4585d8ad2ea2c49a91124e52c9189747ccb09397e47cb50bb11124e5b9f62bce7))
(br 154
(br 93
(k 8 27 0x11125a62c578179da4ecab98111a574b702592725e3e91107d53c3b83ea6650446a0e226a28909ce0f68f8a301f44741cc3324488650c924642c5185f0ee39c8f8e12261ec8902f912388448b73cc5a87697e0b730ca70ae9c22c4518879f60ca6246496b2ae092a094f07d2c41e4452dc4882454d0d4384f3048a9a7387d8e20ca244ed07d4441f51f0b11da47c999451123cc4689141c8c8bf0491c2539960bf44448c828a7224399311111ec2246316e1c45883d9491922fced1261962fc8f91a44c29d4f1051dcc1)
(br 57
(k 8 26 0x1070a4592dc1a94d0f67388d1462d43e85392219c0c85b93223e6985b8e22224a87921e3ec43ce125e30225c6084511a22d831325b9571f620c2d9112924ec7396d0f60bc3487d962648a50791a6568828ad28a43c5a84b0694843cd3129623225d2f1573245288d11f28c1c4fb0a72dcc3060a0e5845193b0ee144569112321948286914a22258820cb111a28c7915730ca08619052446986196e20e39c8f9160f234ca292125248c468b71da798769112524645b86715a2948787929cbf)
(br 147
(br 75
(k 6 21 0x99996839451961dc828a8ac2484988ad14a2c4255112fc47c65a262263d8899e62267388f9a61960fa18dbf0cb55c7394f1f6484b7079a2652cab95b1f64cc2dc7b10660c858b11ce54c319490f334d8b0bf35c35cb5)
(br 21
(k 7 19 0x1864c8ad444768f315753c444b704d2242947716716e2c4e10bf4142225f8c33242fce70b71e6414d7051d5b444a58e71114a4528b0a5a2229d85fa5e514ab9963ec1da5f865823a761a48f9862b430d111752c44a4c915128a2c45a94f2bebe8978b562c47c828950f628cf30ed35c30d530bf19932cb741c0ad415571f63cc73a460c947ca78a508914a324cb1ce3b4224fb1624bd21)
(br 12
(k 9 29 0xb08d312a3b46b8c117ea893114a6244c48f9920ed5455915160cb68b08e1524294888e169416e3bafa070aa23b8ed54c384529590fa5b4e70a99da2dc691592c44454107729239cb50e11833245f8d31ae1c4588691349486195729e54cc58b11ae20c7d93116a32489889ac247c47d0b1e62ae348e71a61922b439cc12c22646b8619e642c69ad61923044a94f1322c47391f22617c3b8fb0bf1ac798ce0d2266659132ae97819265b163046190b2624ecab96ea28a88991623b47d87d1ae2542d4591121a49110b20a2ae8884d10760ca8888a821943b8ce9ae196768768ad162348838cb2fa488659c20ad444d316b0cb44c17cbf12a112348771f65b8a88ab9967382fc87a0a4a41dd0b16a44c554b68d34447dac22b21064c9e6276584ab90f21691aba17e32c6b8b50d620e47c504bf30c60c619062c26985a9222527983256d122224768b73044a8768f3076996cc94912a3241a56111f5443cc8309a1dc4bce11cea288892f1e62dc4bcd754d2d)
(k 9 26 0x4c9492b41447096e254264d71452c42651105b9322c8922fc116368b70ad30c438fb2ae2643b88d0fa224528bf32408d2645189519230cb72ae524b682495a5643252904929c528bf5843324489928a4a4710b119234843c4923e4443495d34c32c1329691f30c528892440924c96a11f2f26252933a2245d4a98b5a3eac88fa0e2f2d2810529262255111752b497855d295f418d49129064882b6a5a2264bc9d95321655c6b92d14e30c8f8d31593cc5b8b59ce1ce5aa8a08eb084484497e29c619072c24882449914e324a48ee6087984ca5a838b7052144d489116a5d4e114a0c426898ab2414858ada761e65151f05939c12a555075243cc988e135235c568b755c524ac9a920a41c528a4a624b448b120b732c6b90b2921145f8b518230c8288d12a295610a4a5e304838e72ce4c553030d992648f89117e29caa9672ea6245a869a963044a8a54444c441820c3532c3b88f90e1fc5b84a8f629416e658fa14a2dcd73255111f1da08d2245693b0a2112648fb0891f41944514a1da5899623e3485f8d739d21))))
(k 8 22 0x448588af484538b50a71dc5f8948c94444ed4515a25e8c94711941c35c5aaa61f6698c308d08390f1da5f932222708c311330ecf92f09a2bc2fc4ca264c47688332c44c932ae6248593b070a22a486191147d5114a20e55cb108939c444b507997e6b86183488b15a328590665443c97110e1ed2109790f54494894aba2262fd1915d6042fc770bf20c5448c9ce1968f8999112325744187726211656aea2525154b1830b71ed210cb2942dcb11ae2264844491f1ce5bc8c92921e2343b95e6488f8bf34c97))))
(k 9 25 0x3b5431e606930ca715e20ca394f22625a838770ed47c329122146b8e729a1611e61623e83e8925d821cbb3b4458c329cd493314a5247396d2aa30c988b0a8a9385d88a17f5149386a06949cad0389da30c568a71541123b43e8c34143c9490b21a57505d852a461dcb70fb2bc5690a659da2dc5d8c32620d42245512a1dc4187d10a1143d8931ae1e43a8a525c28a6b8e61e610a3cced0f329c3ccb596e0653b43a971276114828b74bc19453a0e5f851442853ccb18611c6988f0ee5246b8bf14e10a52933414891260d424c0ca3e8d2a68ad33417e16e0d27394e51c418890cb234498799862467da525d44a8590839ce24c5687717e35c9892f24e51c7d89d945262534978771f6224b70a73cc4a479a46828349052c422450c939ce5344a8852eaa485346510a1e69392f14514928a1965f92f12f53c690855d425e348ea28ab6ad628a2fd95097a8ab08830850e6569311292c25643a9750cc32c15815a922925d99f16e39c968920852463491f22429c73a0a292a89da19a14320e8292713b30c44ab224ca694921e47cb692f25a8c98207d2dc47ca73a45347d85b9072665b49791f10549c3f82ecaf21e4ec6b94530a47c529f62521b81cd0f1ae2fc8b0b71168584610706d20a938a50cb25c3044797648c2330c294ba8bf16e3042948539c0662dca28731051045d8a285e20a8c856aa2654514bf08c60d8510e7686187920e2b44288a16241c214af23e15e73893b2a614a282f87715a23c1f50526621e49ced1f61f63b52f0d641cb70b714532c6b8668d63f86b88f1061dc568a320a3b50b08b29450c5b8ed11e41c1f53330a294bb1ec20a5d89d83b88f1ec23d2f07b4b4214d71436bc25c50c7b664b710541c28cc307b3043ed850fb11f30cad17e4a835c5ba163ec22ca529a1f69192d12351c8392f3a4c9))))
(br 74
(br 149
(k 9 30 0x21ce71110ed3249897e2623a8428ad286284690bf25c39c838ae0e6538348e246c41ce90e73cc1424398a17e668e10e12bc21c799a628c39c39cc10b5314699263242485f1da4447d91b0a643893a0e2443b4890c21cc304330af1d40d6224499ce3f85907f1c439cbf0f2192444938732363043f8c615c10e6094e1923b4588930f24bc57942073a222eca192f1a61c43c8632b429d1b0438e72b45d84925e564a28632428380f8a624c1785715e22c691452224b8315190e71428f91b24e15c388b092e23e8885697e222579e60c6384499466183498520a4ec2c8b528a4844146186956491888942276448709d212f414bb02fa0a22449ccd53c4bd3f0e94b4445350692c4284968e924244c8289334c30c30c57d193845d88c9820d2588e9111334334448ae878938610e14644dca129e16c9f92f12625a428bb3b439c544e12222248295e0f21a4108af2ea5442b8e928a4d4248590e248496849982628318b11363cc888458b24c4bf0879da51c3e9071e6414888838fe1c2938878ee21e8981fcc31533b4939130ee73842a5e1e617c298972763143c8750fe5645190553c25c9a8e1316c28c48b130a4bcbd90f1369f80d235aba304890771364f451a461865f80c6a985e1fc768a78ee0b6574bf12e33424cc322c1fc2f8459c248c979d21ce246c090528e46c93935276176889f60a61ad33324b7)
(k 9 30 0x232dc91b0610622c4d92304dc97a465ba2623c9e8890e625c4189b39c4bcad1ec04596ea18f6618619460918f65b88f15a7d81f47da4608f2dcc321c26e3da3616e3f99208939d1f091a1e4dc8f9d20c324e24ca98cd11628c7b1768381f42dce90f64cc9791f324309e6043cb748c518791d23d811a1623e7997926625c5d86135c5f8af0690c348cd3069194538a18498bb41ca781e45094f10a154618591261848f20e5b8a493612623cd70978a12dc9f9f61423f85895e05b8766194e1622dcbf0490388610f25b875144348b110e73821c890b72c46541453c1ecc30c09130c93ec7b1360a10ecd707b24c5c52d12d664458612dc2dcf30c08f65684d8c90f654cbb15e03b16e4494e1753253f07111e1fc498a715e5d4438490f24fc8296129a35c8f9a612734c6502c4f3194bf3b45443845f84eca492d1a45798647c248bb0b735c891272ea21ca491f15a2d5790b21861e417e618d2488a68692922b4450ea0b71d4c10e123e49897887a9244c9091f25a2bc498191f658821e4bc8faf21fcae8bf10e24cc488b0b2618690b1305110909124b49790f15e6c43b8612f26a43e86192216e888578ea2d4a287908a1452666191329e4fc978af38421c304b724c25a3491117e588a296f1628f87098a8c8498768c31165b8c11e629e25c7d23e24e1768389714f1dca4889a222765883b92620c2265b9ae20e79844c5f31416ea798212e568878310b717c2d89324661817cc328c24e5b9f60ee9989193b2be39ca486918a3cc888b1186458444b71ae3f83ccbb47c7b0bf11139c0a68791128628c4996e2ec39c14cb71f435d2f0bf4cc43cfb04597e20c6086b1263ec22c8730c30c6b90747d5732535))
(br 144
(k 9 24 0x1611da41c551a43b86b90a08e5f96e10a1ecad1420d4a68428a11242dc9a8521864384388a24c3a88d09741c5b87d1066183997e02a8e661a3628c5d49d8e71429382ba38a525648c8ed10620a1299615f564a299a1a6228a684788a068388838ea108478bf5241c4668948924647686a093464ad2c439cc508290a2849a8750e22c84681fce720e348349ae28c6286510a2b453811ebe87711a2fc5544526a3ec3f883a9e348349264146296e0b10ea348a75242c51907f0e72a61d49693518a5b8931860ea5185b99a142a48b20ca20e738949961648f84725a464268a12923144902fcb71a48930408923c9688314e35c438772f25d4211ce24c4b87f23e3141a87990a52816e949e67482dccb1125b85891e3347b0d64dc3b8871061da4144990b12e1fcd707b31453c9b0d70b71eca310f4fc1463da3e21e528938c55b421e5b87f11220c5289726e3ec8f85f0c523c1ccd710e28429493946214e70618551361fd0f10f3b48d8872164fc5193723e568b097e1ae1ecf30872154d28646ca39370ea5d4938f30b718a9f8cd10f28c8f8ba9622b4828429051ce4b8738be18246cbf0e72952b094a9a35c349750cb5547990b3125f48f8509822b4428a53a4c9)
(k 9 25 0x186414348771d23843094112e26466a0e1c26286195a4386594a57ccb2d211c879290ae334258a50c319ca384b9263a48c9621964d8888ed28ca78ae8fe196538c924624e0cb41c7f3024a449d1b2ae27a8784990f21443d2d04684ca0eae8b544428a8791910f2c4648ed1e650443d114ec2c52310530a2d4c091b226334a88c4a5a664ba9452823cca3a9e25a4ec768a718264cb792730255c888cd1e651d5310722215d3248c8991c23b4c58fb15351462a1e0e65a9810c95d4a38c125a9a857ccb22246c6692324e4b4ab9472ce314c307f0ed25287a6e16f20a4443254518254496a1e64cc086192e20ac78879da26a4b4528fb16a64cc08e11869184690a5042de879452ea4b44b94f3266055307f334799475c4b70609862b4418570e218443c671921dc30c9710a10e6293f04ba1e2229f843a3e24ec992332c4149b10f31624e3e8fb2465b88785baba8988f91319262c9b95316ea786188fa4e28a65865a0a24c535671f61926286293628a5085ba0e294538fe7388285ba4651c93851a0e46c0ee1645a97126a28cba96e8891f13f0c61827684719247c54cad1222c42c4b521c15a8289a2469488f89ba463b54909ba462f8488690b247c43c8f93732443d051274c462862a4661864919252264d885f0c68986193520e29c07e9697544491888a5232c5151f39cbf)))))))))
(br 71
(br 109
(br 162
(br 102
(k 7 22 0x7b2369b94f23229e94861a0a27ca086b9e650c1ae3e90f44c44c35d2d4cc818504978f31dc4393747c25c4f93722c47c6b94e5b4c32d653c79861a5235c3f8971361a25d8690c32dcae88d08d1f44a4458f32a23d88787b2a24648fab222646c8faae2724dc8d94e29244c8f88d15a4849b92d34c0d66185094e1f45b87f1763cc3051341507)
(br 96
(k 8 30 0x18624c3b84d0b21446484a9494b4568890da0daac88d98a2769e85510a162348a68619629c861a4207727a6191b23430d311592164dd330990534cd1306307f48483856a5a4f499913236199264629494e4548854bc30c5d885a622142a92111a3e8535312362654f14d1160c94647d0b14e44ecac932226a985889d8fa9087398623283aba04d1625f8549762cc998c915725e534a186b0fa73839ca92dc1363e8aa4b441cc30c30a9065114618892649693e045264458c928416664873a6642a521322324f9a21ce4844a483a1e27c5f9332621764dc87a1625e3528d9214f443c2b51b1594e499ac221e46c54ce727e4dc5690b06d4c42c8a6a428984c8c510a969da2ae21e9d8d71954dc3f96f1ce1169894b1764e42647711353c4a4c30551528c827d4329e4fc8da66166b086b93748505)
(k 9 31 0x4b50730c5b93d0ee2cc4d8bf0b2224748ba0ba709610ca02fc551763a5211e49995a5040da50a0a20a2b44d8bf29a252768872321fc328b3282384610653444847d0972344144b9670ce21cab9431ce534798d732430c2b4652642b43b4791a2264d30a10c39752360c41922e97522d211035c44988d2c4368870a229a308f30d2384699611d2264c5064a365e49494a0f24a82b48b1a62c415a5f8b120a2ae5b8bb25e3cc2c469a522cc790d12941428d89b16e24c3b8f31d2194c28690123844c8b30da16e4a95d11a2ec5292f314a0a721422348d8970ae504318e71ae22c4a89b20a16e3487097e142628c91290c6116348c91843e84f86495a7483246925243c768a716e254b305d992688708c51d23249489b23616e5090e20e414879260c94ec6b8a716643c5b94a42841d4115d4a49e82b5194dc2b53301f3a4206e5a5e2923b5210e12523253110715a5089d96e12e17e254991d23cc3d8a513e2325b8a6a622a6708429a22b42b4c922c03e22c8597e50c4d88799224c998e71d282824c9902b92e114b10934c425d190d22cc8f88d1612625f8d112a3a4428e106b29a4ec8788317e61c858e92ec47c879921925684dc999764c48c8e94147908f8b321c42d070fe4bc2b933126165314a714925c508529ae0c18d25f8a116655c3d87d1da50c5396e10e25c838a71ae74a360b2a36464852624cc43c20d1b4ec8f8a712623e838970b726e4eca134ca9)))
(br 155
(br 130
(k 8 27 0x15e2b97660857a365f8578f24a42c97114608b4e494971192549530c11391165490a15e4b822c855742fc6086912230ca98d6272264a99ab35c2146b99a32e9d8549e617e858185391ae4a47991b146244458ad12e3345494215e264568bb14228c648c321625c98864aa24a5491230b74e4518b318646c4893315e538a8899860aba2fcab87d116544a9a267388d8b7a922fc609ab2ae544c296b1762529f8f312944c7393b07393b30e3251912e28c668c354d07107216a58948cba3654c85a1e2ee1ac5796b29e284a99ab15d2ec35ca71ce28614ea994b23661c60a0e17e2a6878e73b4304c78f34cd21)
(br 170
(k 9 29 0x1b10c323e48c6893f20e1534a497a1e608c68ba262749610a92644a541043d2965446855236428948f2252708a529a12322c768a71a63a4c69990ea30c2a9410da9e87094129a488649132964bc8d9612f2524bb953282ba8524c140c1d2988e11995055113b252ac88daba5a4af97b2a66aca5a7650cba93f2a222c8194111b4bc799231ae28240d130d6226998a723e668be8b29535a4528c329a5e42c4cd2922647095960446c3b51305baba46d0b0859765757711b53c42ccfa662be44d8115d18646cd5a7610a53839d2f2868f846d3b4c446c949d21ae2fc838bb3cd2d0c31592d68f8b5b16186c091329e57413289a822266b894a661c225e87a0630220661abe2ba3b53111f15f4bd1b1e606b44c8d95f2f650cb594f26215c918c31435bc9996e0c347ca715d21e46ca9a0e9c8cb92f2be12f5659523e1ac5d841cb1192628870b73cc4cd5315929cbd8266ca9ce32a9694f2be0f6668a70e756450d4914a2868fa522e22355115312d1d4d31293a521)
(br 178
(k 9 30 0x8f9ab11644c6b8d31e69c96b2164ecc38bb29e4a422d4131a654c08709a21f4235511924c44c4b4898a724a4c11751323242c4d1186544a511b20e16c6894b20614a8791f3344a4a68949821dc9188d1233cc41d031c2252668a9894a1648d3f11939c534ab86b1e654c919432a240c83a762762144d91323e564488d118628c3b9071ce40c70951252a081e64a58b47c898b720e2267090f13f2ec48cc10589e68d82c5230b7505771412b273845a629caba0b74a44d8972264648d89515a344186488a72c4648538c92a43246894a1a27094111b20e27e8799a9e88d8575232d62ee8d9611434fcab9534e4858c5a1e232a78a0a261234e48d94f4f45a481a7627aca88d8fa5641a46bd391c2a48a994d11f48cc115d2e2245310c11c250498aa2768838768439768185715e28c8d9431032a62bca70ed34c43d290b74c41428783492a3a4648990ea294948bf29650c8d9860fa0d33b46b44c44c538b71921f4519291824c4e7011d2f30c4c8e72ba232768d330244cc28772623cd1f0489c22dc508950c1534314ed0994a446c284ed1924286494a23ea586b90f40c50d3142d2d)
(br 158
(k 7 25 0x690ed11b4e4688d8939544a52ba5247395d2545f88b2662ec508893423b4589392b4565711190a5335c50da1a5294850cd1e6648ab88d94a968bda82186948a594f2a6908768a69bb0d69d8f3272272818aea164a489864939484544909392bc4e4e708da264ed5715d4b5850a93a4564614c9252162459231da244349821825347390725e0c352452a3614a6488d99a55c4bc46d0b4b43b43b4a911b5acae94f1c2898428c94842a45295150575)
(br 174
(k 9 21 0x2345249514255c26476a26504254a90952828d8ac8a747c2150f0ed39c29c4a8a923e50d3b12d0aa1d4468e12b2282535851862c474a160912c4768ca25aa88a68774c44b5291594842f63249185fa621acd288d2e24eca792a4e49092930430c30cb10753444b4535190ee41cc112d5c44b4e116e0ae3048505ba725488f8a91221b53111f334565410e71821c29694132448c48ced4841362dcb11ce32aea2323849d90b0c34a45b846a421221d24a9622521ec7997711a66873916588910b130c4b4669c22dc244a71392340c485094a723046d24229230425ce13b5c511b1da548709291524c8c90915042c44c8691da254284ab8e724654894ac20d2989510ee184584cd11a26264883866a36a085eca92463a4911193859507694e5644b8e71821dc3b4bf16e3342445b9c225a8389191f1865045fa62152649215d4b1252162ac8a10e22b24a9513021b45392d10a154668e1099184564c90c12343252114125a16eca8e111a484ed614c5)
(k 9 28 0xbc97127617146d612ea252164b89515a4544bab2a1da06085a3aae253cd08f32be4a5490aba765844a50b2ea4e442d6b61440c978ed21644c5d90f54c29439c8529e2ec9c95a18a4ed310b314e3cc42d1b16e264304b10ee28c9886495a3425292a0e9132324d091b1c253cb0a5a4e41929690a5042829c8d125a42c998991793b5851191854b49caa614a2dcab8a111a4cc334c90a54e44c8e9282a8846585282b88548991c23b4a0a920c9162969391da60896a620c32c44c84c8c112e4a8d71392dc4b5710b23247088f99a2322324894a1622323a9a229248cb88b72ae2464a9ce2723b4a90488589823aa62152335410b714a42aea1a2614988c3292305292ae8788a4d8b712e30c5d8b32761367384d86202c4c57112d5846983da323a4a08588738624889690b1412dc771510e7115ad1132162324b50f1ae46c28ce91a64a84c8a49623289686692d6148da0e2145d49d98d1ce304428cd2a430d1f3154d))))))
(br 141
(br 131
(k 8 26 0x15343c648d120a18c4c94129e64c0581f28657d1f5dd2d276314528a1a4263c11d672ae2dc5745720a0aea987730c28c8f8fe44c3346b15125a858384348ea294358cd0c21fc3e8609da5043254f1522146891320c62c419261463b49d86b216264a095722650cd709312930c595052821325b92d34c34c9493b4fc0d2698c32821869d814d3b14a1fc69aa6214214d116762c8997e10550c2dc414c512a2524c88d15a6989490629412c419da344a70418cd4eca1879185142949652ea30a4285392201e3b8e92a219c97)
(k 9 31 0xb7ace15e272b3a664b95f3a670c25a76266d78abb3609759d531130e618d4f2420bf2dc2ba7e0ce298a7b16166c38cb82fcb359c7f0731861ec0586311614d7f30609759c6b15720c264b390e1068584292628c5389d84a55d20c6893f2661862a49997e17eb889494a2ba238c933618a4cc57023ace5785f95f3cc70894a1625261cb3a5a0cec785bd574bc4b4578c10ad574518cd1dc2fcaaa8227661c969311824cc979411867682581f5351f0a711f15c498c320a65c3d94d28254c898b712e1dcd303b1e62de574908cd15261c230c622c418d30a628c438a748c276aa91929e61c998aa8c91c2a890b25a2cea694125e5849e87712e2dcab953246bb89186310634ca985ba1659c5985b88e272438c30ce2ce4b843afe0fe5bc9c96b2a655cc593f25a5fc53d0b186bb84fc5727661c5b89960c55ca79261a63589cabe10e222314c30c342caa8d10ee28c2b844a522fc3b5571574c4a7859a7e0ee69a3e066986b386324628ca696b0fa3b44986b0ae97829eab9675349893912d4bc3b8b390e27282a268782ce91b760a69996b30654c1462bc608b753da30a72ae25cb59831ec28c0b16770c14c9999766cb788b07f27a4e4a099314f2dce19af2163ccb79832d655d8b07f14e504c196f2a6c38428428a112e629830c621c858c120c4cd7f0c91ac18a418af4fc2424ba2627620c3d854885124828752a20c2528af0ae2dc20c8b2fc14c57829a461cc54c8b21608c418979461812dcb29512764e44192312228c8892d3b4464cd43cd708c93f20c9e8c91822cc7088915e344699af12e1ae269532462dc2dec38a716e2bc688d335e57d4f18711d43))
(br 148
(br 130
(k 7 21 0x16115248439d0b2621f45298114e2aa182af8b718629c69a721cea18a1a320f2305111393a42a4cd166a99573264e47393d10f60c538bb0634ec5b94313b46450c1f48514e8887694328ca08a198624227e60a1683853d3f3cc3046253944c2dc6993919a25c5389c94344d33)
(k 9 26 0x12d0a4887282384448d24f4ac9da5343056d0c229c508908aa344648cf88b1a228cc485b99a0969165b8c94f43e8990b729c2a4689622664eced1660a94843393f2fca50f321e41c3c8d32ba39c9704e507484c32620990992c48caba614a18669a225c988e1226070862ae8af132614334d112329c5751333221ea48ea1321a8a48ba2942c89d95d29e50c7990b2260ca8f94b12e34c4e4a713939ca90cd1a62241753d0ea4b4610a90893046d06d1ce35c518e113625c588bb16e2bc458a92841165b8c108b41c4b4688a9296648ab8ce0af2948715d1523e8a10bb29c1f4e712e4283045d9a567ce58591925646687d0a31b4548972625247959421410a5b94b43c7387d0da23e668668e590a1f4b4a0e25aa495d035af629c3e9492ba2ec648e71422c44c8790da228a79411da264229534bc39d3308b25c41c5284b9ce2845883495e1b41f4791a69086685bd0f19a1f8292cf87e8381faae42c0fd2f03f39c9985f8c106d3b45390b26635842839cb730436aba14239c971d4624574c10f22bca586b2162ec9c8971526b8ea34ccb97b1d25acae97f14e2ccab9112964ec9187f0968ea8f96117e3849990b30c2c5310a7a3e0b133460a0e1868791306994e2e94106ba9e9985d8cd0af304368fa1428585893328222c9b07d29217511066a727083e8b7214768609a225a528aaaa85388b08b09b19a47c748710d619a53962142608930a734c5d853952152a084fc5316e2a696a66cf8cf94a0d62a69693214e0da2a94629a0f23a5211f425a14290b3e2cc3e8a914a264ed0b29823349fa621da0c13b5071162cc518510ea27e22cb10a929c3048521e1072a4e70a12dc648349d21427088387523e43c7099a1812a49d91323e28439cb314e34cb690f1075645653906a4b4748b72655d1873324b81b50719a464b089930cc5))
(br 183
(k 9 28 0x21c5751924629a574768a12924ed5122625e878919491529e847ca925e50cba93f4c44c4a0aae1862a50511927a2469f869a3e9984655129a214c68f20c61d421e5d95a888444ba9232ae99857d315546293b30a5949789daa218a1b89896e2629f839d5d46426673a7a29a22227d1f21c48d050a693127a69c1b92f0fa4fd3315e59c43a262624bc5188327622cd70a8a2230ca68851da10e8f91943c2969793d41cc11231232962ba8793347c6b899a2621e8288b054511246ae8a327a4145b94e14e4f5073345d8cd182264b694d2f2838bf25e286689c530a2a62ba899772b2314b29411425253f2d630a4f54b2ae1da878cfaaa2966187394e22629d4f08294d445330d74ec27e89a622a652c708f320a5345095d15e62c9d93f26626c5395f05f91368cd5aae2cea197748c29aa88489751315245494138a2ba2a9ce286bb8a695d5b41322a4708ed59c951752ca62860a1e27659c8b0c555c39c458ae94b27c5fb0a13e6983b9851622ec5f8688ed594af0bb18a2323b56529c3b416c870a720c5f9132969f8ae87398abd8538d11865283b8871622223a8ed29a57c4fca79c21ce6084a877182cc85fa5e186538539e6aa8ae8bb18683a3e9c84eccd23e0c2162548c50a5214a88aa9852da3c868a3218a3d8e9534534c2b122aa3488f88515e3043c8ea0cd5557d14d10a5450b0da11f14d39c579621dc4293d5d4544554e75740ca2e8a798a624548a727a57c9da9223e41cc39130fa6548798529e3cc6895d27615e5287391620e9f8a7a7a25e53d23324214ac93109c95e528ca8a525e3a8c2b325f42953d2a24fc3685b92321629c8f8a9923575753b44ec6093f11627e838c30e74cc5792341521)
(br 143
(k 0 0 0x0)
(br 176
(k 9 28 0x17e0ce5fca095d27a52ca79572a2858a916715215e304ac96e25ea8a2615a4385fa7622652889a7217e6289789fb1260c1dca7a161824e4570bf44c2b420cbf2ec44c870bf0fc6194318a9189ca0a2324445b8c525c4cccd13b1772bd2104852f2fcf314e25a10a1f8549212165288992e13225cc512a25e16e8989714e35896aba29e544518a795e4f44b87712652c8594141442ca0897a724f44b8cd55c4e44ca06444d73a4468a918a294345211821264d8bf33e2227687f21629227e91ace05da5ab395a2ce3589718629abf94b0bf1da30c90a7a1114b460a321866846b97f0d74653913b2cc3b4a7852a42465130aa9523143b52d0768d69c87695a2923e8a892e5c4908cd1672466889c93b296304c395716e61a5e24630c9c8d72263343e8b322282a1e12a21e9d876a925a44fd9527a12a898971a25044bc4c98910e55c7994d2a4264648a95743b4a7099232a984c92f15255c5294b42c535211212761f4a78a72863ccae94121644cab89723444c8c90312655c9e95d384324518cd11a245111652ae444a491341507)
(k 9 23 0xbb2be8994d44448d672964ec818971674ccc19210773ccbb89308542c828a090e50c53a9e4cc9093b25e1494bd5f0bb0dc67c9328629c2fc899491fc484971215dcb38968ed55c17e998871322dca095125a25d0b11317e4858713f414a589f83996e2641d4bf28615c828a513e42c27e3f95726c2eca18962421f47b14e17651889a5e919ae2462b4618c90bf4445b84c51309526453c445574cc619430fe6089194f28c5449710b1664cd4b1230a7aea85a420d7614648bf0fe48c9e9af3a65fca49192422be858a710b53c8b0c1242828b39434ec6ac618d12fe2cc9094329e15c28c9313348d2f39c6149d8992da5244b9551da0bf1ab1fd392424fcb689c8cd4f52f09352ca094313f24253cac96730a5b4b295512ec18978ae35625cc394b27e8282fd190fe2a4bb8971ce3b4c394b2824ed5d15f24240ca714942caba0e2aa4f42aad593b2fe48c898b329e24d3913910e53dbf12f294c19510bb272ae8979192ba25cc513b0bb48d8513d16748d9515d0d714d53c2c55d3b4648871662fc24c9916722c568d11869685d9134144b50b15d0c353429aa7a7662c9193f14f4b44ed3d2163a4599134850f))))))))
(br 129
(br 155
(k 8 26 0x18228653483a1e2bc5f8859d24c43852f056a322bcafa3e26447d3913123e4bd4110f19a35c5f90712a968a78d70970bf564b88a31662a45d8e12fa29c5fca78b349c294d74644e48d0d75345653115947c979e60914646895528a2a431454d395f429442a8214aac8b513b3044693125e7384bc9dab2908a98c144c564b89674e4608b10c628c9d93d2424fca79ab2bc54c999ce5ec2fd970bf26cb087d97617eab90b070a721869394e2aa5045d9d21821d2859ae18b2fcaa94d242544504cd0f62ec5388b30e79a4627628a2165892d2824c43a85a9ce97873857962a1891a720c150d7112d272628878e75341ce6094e0af2c4598a73843445486b1161ec6292d14e5284392d1ce42c991510b32d45d94f1522449388b0f679817e4f53b0c629ca987b49d0703150f2729792318249c2b4a71ce23ea0857caca4e8389390b4c441cf312f0f31ec62a426183d8c144ced)
(br 176
(k 8 31 0x11103056730d272964ecad8fb28653c4444b85b10652c87a0e53448d3327e1326b88392622225a9397110a5d4609452462bc8595918a4e4a08a94bc969432ce5349c9834bc9187f2b653c30ccb0c315253861a7619a46891a7a25a22d4511125c49cf316750462887a32087a4e5d92f12730c9f1112cc2445492f1868582d4c328a1fc538ae98a2145494d41c25aa789f2324fc448ad1a22a459926708488cd1a216a4c96d10a186ac8c528a18a8593d0a9234bf2261e6908c18544bf246152ca9812b2384a687b0c150c65ace2cea08f32a64ecad860a4210e49860a2627c0b33452f0f65fc898cb13e50cad90b282ab8919574cc4b54f12121e4b84b45d89713e12a9e8c31c2978c52b263ca69331e6505070bf1a2888b39432b24844c8b301e27648c8707e63c798cb29ced)
(k 9 35 0x2162fd272421e648487957196978ac90f31e0e4be89f1f656c9995729a29c49d0730c4e44292f19a8f841cc311f534a512f1864986b94d16643c9984ba5e2fd3b0f312741ca096729e55c8793f4642d4484b321e2ae538d712742ca09ce1763446193b13b4643cd1f0e91e61ce8594e19aa086684b0f2214548a541ce116b2f65045d5212b622c999311072ae4fd1f2e23844e53b2a20c341d2d13d20eac8664bf15285868a9a1c243cc505aa5ea183392d2641864cca195b29e264a68c5152839e60c349ca712732ced08b0c61071325f9da5344b8cd0f6898ad8384b2a225e41eced29aa193112e4846289326630ca08f329628624ca59591da4c4c79332423cca69412be4bc9389b2b673860c24e60ca88d69c9410ae574a68d7a326fc38e9d94e24c5149c88b2ea574ab8a74f49084712e12e99899ab66194f28626d0700d159ca743cc7a5a53c9887713625caf8c52ae21e5344b95f15a3a52124e56d0b0e729e2ed2302d5572ec9198f2761fcad97f28625c5394112f4b44f93326253cfb097a8656ca78c12663b44994118a42c918f34fc3b51316b2162b289889a5e5c49f90f1d205a88a2b4b289ea5e5889f1592641649119a1164286894a24e4644388d0fe6185aa6216a5e4a89312ba53cb6a7652430d550e7216b8a2210729e8c9e616290839d132664fc57c3715f41c2c45549f32655d2f07f59c4cc5710730c60d0f32a5c416a6197f4ec24e73a1619549d2105525c799da1d259c42ce748cbf0b511139c9896a29c2596b0e2654c12e25042fce90fe2144585880496a4c8970b128c50c85a9a2163d8930b123449c4c942216548889314eca288598a27e528534889ce8382fe88a6650c9f93124e25cf309f1e649c27d2328643c748c131e3ec538c517e6688597610b534798bf176909aea98af)))
(br 104
(br 115
(k 9 30 0x12d0aa4e409b444870fe194ac8a710a2b60ea6091927c4b88b1da5346183e91a17e4c8c90b52a42d43a962ae842851982908ae85995227c11a5992e1823584fa1e14a6187d84b96656854a0e152588ac8b117e5a8464a511a2543c95125a53a8a244154155712423b48392915214660851a92266578548a35742347f123152294a28952642945788b3241d4578b52b44a4968752724849987f15e22c9187b14a2b44694e14e4b422cbf28648c57907242116ae9621411925689914e24ebd8b115e24283896ae22944bd6730d3712715f16b2ceaaa722caa6893a761392ea41ca1a3ea284bd674f44bc88a9623e182a2ae21114bcfb11124e52cf316d24e464a2883ace9989992742c215290c11555445798f1924dca090b2324a4a6a462b215a9391913948c858b50d62ce56445a221da99861a7a16a2fc950e12522650f0a7072a284596216a254a9192ae86484297511629c658c3294a88648a91e45348d08d4a43b4a2975072608ba8ed2ba58a42b783aa32599592464a42d51128a3041d49f1da484468990a72a41669e9162243f8a89263241d42a4870fe304ad0a31662243f8ed1263c83c8a725c4a48c911246324a29212662655d1592424a46b0aca324850712d2324a83f9111231e4a29331f62b42a50725e49c4d8972425888c893ab64dc998295a944491859d1111122d0b13325e5988c93b1cc445870c11462944d9511fc46454945242544f32fc246538a31591c24a88d07d48458848896aea43ca50a31fc28c468550ea4a4c108b5144bc9995b20e5049491111a2649730d53)
(br 131
(k 8 25 0xb110f13f47c255112165ec6095d08d2deb387695e2442b44a8a92522446690a1dcbb0f30b14444288b0ee574b396a1d41d45a9c22224c89694a0854b4c90589763344f9291822943aa4254c1e4b512a4f87090a3b46089106690a528709522320f699aae094a222a64293e25d4924246c564948a511646d1f0a51c2234a30850c14444450b14a5143845b0c4514768a294a4c81e43f2c42d4da8949625148da5a0e12143a95112a4b4c913310e5797e15e15e7694e2164a4a692d10b0a73cc4b94d444668af34c26653511242544a0888afa4649484a92612a8d827d1f1624a4a08c92fa24c750ed1221c2a88c12bc584671112422244896d16250466855252968335210912bc4997b22252897893222a981dce119242c528ed4dc49c9091f514c3)
(br 135
(k 9 25 0xbcb14e4b50ca42c1e457cb51969685895a23428859057184368c14449b8858b50b51822951147c2d40625a90b2321942c8610da2b4b288d4455d09118225c5493214a4a814a9ca222ec5493725225caf11116c3b88518110b16621c4f8bb214248952a21e4548992921b42942d2ba564c90c35141293351125e27630c978938a65841752924613f4449509192f21d591110ee27cb288b5f44456d13f29448da54e44451f0b546c4a53702932a2b54515d1322442e8a52764dd190a93242529f85b23e5b4618792a246c48a162920bf21ca793b1868c88916269405aa22b28b154c9d9234e41753706d26415e4295d2462c444a5246c265450bb32427c919711964a4a994a969c20a92ce5789f24e14e918a1a161a6b79712ba1234e51f0a95f45b521165272a98ca84286d2c2b2a2222227e9ca5211129458a3624247c468c92ba2643c9951d40b4aa86195e4b49087d30427642829a5ea283188515229c3c8bb132324468b12a642c29c9f0f64a8919110e12b42ed2f15e25c2ca609323242a4a296217e528b316c42c2bd11614ed)
(br 95
(k 8 27 0x16a2729e9534dc429553846486310e27c4e44653b3ccac858a421e676965155123132a4939192594214ed2429787991b2169488c8e1252504b38b11322bcab9612462162651b2729687993b13b4a42952106725c4f98719a22c579572ce2d8c10ed27e46ccb04face2ce858664bd96927eb392d13652c5da5e0f621d5711627e668c130e25c21cf3444232a996f09f2c4444cb07f5844e5890b50b52c55d0874f42142a92d3b44b4c909c90a90897121095444c3055304554245611115242d55d152484608c91533b50b0e14dc30c30d1146d2702d8a54dc9f91912f236939651daa284caca5045299530253c48d3f2e25749d93355438511316464385290b5152464b109f1864dd270f342c48c5493b3b431e70959544654c10ed48430c4fcf31c28d89099225e42c948d311b3ccc08cd246968618c98c3a36798a88f34bcba94b1274cc698c15151f)
(k 9 28 0x870bb27c4c8799a62be588a508c9966181892d10ab38b78a562c1fc50d192cc1fd6109f51410676a422221669d8b6938939294cc3b815e9094d13653d6f2a64b453c27d432ce614a98c333e19c4da221dcbe88892f585231532be50c9f94f46c30c3cc88a8618ca796725cad8618e13ec1dc6186319621ca197b1ec444444c142c2bc30c46ce148c998fb1a610a858f30af2cc2bc974dc5848d926242464549922ba464a8899a4630d4d2eea6a6e1da9793b31e2d4524a884ca6e62497aaa26e8d8aa91a2b2ae891b0a292798b14e41ec9baf60aa9225a5672962c48891b152a085a8c15c41dc2bcc31a6174c78f3246968539261daa285645494b29c2bced1c211a668469869480fc589661ec4688b12924c52827a4e16c2951142c59cc90769822c45685394a4b4c49750ee4bca68c948424c24caf21646ca28f34fc0b12ecf316652c8890b1da1466492315a3042944c986132325511221765a83853b25262cd30cd122264708a50a32c41e4a914d2b4234c110b52c1c22d96632461ccda8a30e48ced0c31da698a58a29a65aade22221c384b524e7d93e0f63cc4894125e2a4a69210c3166768c925d1f)))))
(br 144
(br 84
(k 9 28 0x698b117e3349510e29c4f84b2521a60f32dd2903e99639c42cc133a13429c8b23e524b10a68fa4aa8a0b10d24aa461ce2344a4f32da4c48516f26e5b45391b2521ecc509488529c5349518a498266a69e610a7394a26626250c9398726e3152332a25ebe899a1621c2fc5b9e62e22298903d982ae82ed832145f41f54d5b439d4508d8fa2dc8383f0d71662dc970d63345f9852da948254534f42b442c952460f66289f11b29413c5b9e60d6429166489e8a50e74a49d84d8e7276a285692a3a4538b10ca34cfb0b71374eca18a31660f679850a0e49c97864a1621c16e579f627c6586688d29c304e711b24c29a5b8cb1491960b4599813065790b0bf1a4334971af21c22d5d0b70fa9387d93e15eb685094e16e2bc9488715a56c9b95317e654be8b315f29d0f14941c33487899a7629ca48c520e2ec5d0b739c41c738a726249b3e20e116878e718a2244e4bf28a26e4294a15e26632cc91421164f8e712621c7d93615e1965b8a298222c59c9793b27e878b314654c1ecbb0c12342cc2cccb39c39d0b0e73cc4cd0707b3142dc870690c253c9309d96e66866887996314a506596e324438a508b5b4bf5ac4ec8793f0d254c1c89b29241c579a68285785786491b16ec1a9a4dc415490c5584214c117618a2988915a6145f839d05236584448bf15a6144684294a0fa60ada15b2fc62b1a5d9051f647cad93729e0b42682508a44c9c9610ba234528bf07b6bc690a55f460c2fca51425245d87b4f420a3e94e18a634d30299923cc8c94914627a5996b14e2ec569372723141a4d314d2945f82fc0d4149508d14224c7393d1b41e64e4938ad19546c8285b98244c4e4e71a48f8c55742dc5f8e70a68aea764289da0a1265687d3041828791330229cbb08535c49cf315f1828d85fa3e23e08a5684153b2dc599a629424cb097114a534c0849a7639cc5514ed)
(br 89
(k 8 25 0x51a5e2348f97b2345f9ce1265887324e2da8586287d28c2c45b93e16e458859052c25398218a4b88c8c118a27cb08af0da1dc3e9860c12c41d4ed2b42c4214b71191da7392a16229cbb1450fb2b2829290fa6586108b13b2dccd09719a2b45f9e616e698a50ad16e43ce912f0969824f88b10b4ec39cfb08b3cc30d490ad1f65784f8ae2263cc628ee25c6053723613e43ce910f2264b44288b09e16e8d897a9a2ec518c104f2fc30c85ada21e7483f9f63984f8fb1165243e8b749c43cba8a2a5e5343b5131f62bc4dce703950c186979e61ce294629752aa4bc7da4ebd87381848b3b42b845ad628c2b4fb0fe27c5d873a663a45d16f0c54bca18ad0c51e6a29372368f88c90515d4f44b8c532cc9)
(br 69
(k 9 24 0xed1a4692fc289121da5087726e25c8384b0d32b46b91b0ba254668f315e107294034611da1b4418970e2093a72528ed2842247505d1e46988f95a15a48c948f315e41c5186b2b69b87692a20e5f98618642c518d71a63b4608ad534284c504f9853b44a4a524614a858d31863cc2143aa0a2fa2a8428ba14a5f4088450b632c7d87d0e229ccd0ed1e426c32a9a25c4a8ad18a5b85d4e71464e42dd2313b19518a9489fa9a216ac9821ce20e6097e20e24e608b59ce52450a0a182315450bf20a568f30c507b2dccb09696e41c6199a2543cc41d052940f6618ad19626c949230ea28c668738c31e61d4b714a2547d8ba0c118aa290519d0d24b51915a2fc30c8914a254ed2c416e529d212a28c4f88510f3048591b0b708532c859ce4dc27c519ae0f628d6101accb1846b94a14a5686b9e62da0f23d85892e5785b99a1821da25c799131962be4f8fb2dc5686b9132bc3cc314b739c39d0b11930c4f0c51e61fc225292168f8428c112a5b4624ad0ad27c768e72fc2bc5b8f31ae534918bf3a4c9)
(k 9 34 0x16e4e41c86b942174798651070ba2c8690fa1a67683c87d1da684c508394235c9384998a68428a921824381e5050f625c3285d14e23e1c8591da3cc8d055464568579d22fc2dccd0a10738da13c3987f30c30cad0ad1e42dd4f0c32fc2b4ed0e717e41c669850a64dc749464fc39c5b9f616e6b87d3241923e8fb0c30c41f432a924149c96214e1425b8398c9304328e92144eca50a11b48f8d7196a886330e26c9486527e1d45f8d30a899a41c9f91a14e799750698a71428295a16ca68b70e21f63248394f1ae32c5f8a70ca1d47910f20e47c7994f1ae1943894614e1766490a09192a20e828a31f626cbb11a47c659290ca089324851ae3cc698a72ea1c43a8fa0c92ec8c8651ae1d48f8a31862fc28c9515a768e70618a1334a50a50a717e2b45b99a1f4738730f22a84fd052ba4b4538552ea1d4528952c43ec8c8a715a26ca793f25e1dc324d717e41c4a51f0cb0750964a4a739c065564790a2574668bb0792c46496e23e2527390a19616e7d861a3e16e7391a1ce44c919672324fc6491f15a43c8588753421e4386547910a67451a4e47c5858513939c39d4d08d0691ce4296e28647c978ea14239d23073a4e2dd050bf2464bd313b4c127c2dc74882852a0e3b45387f146584c30af1e43886519a4645f8c50a22b461))))
(br 89
(br 159
(k 9 27 0x1132d624426a5e44cb088542c6085a8612ce889330438c2648b39162ce768af0a993eab821ced2ce574572fc7d84453b29a50c658af47c282858cd28a304aa88519647c9d97707e5347683348f90e64a3609949cbf98108746c8887d1da30e899431f68287691f033a5e21cc9196334a28b11c254c3b90b24c2bc27644c46c4f8bb0ee12ca293925a3351f25e2528590e5f9271961f4459e65ad4147d0b2b22ec948cd2ee4e4608d31f64cc3192725a50c3cd5f2265344a5532320fcaba6e13b27c859371264cc7d8af1da538948858cf8a919297897a7247ced15d14d2b5452622ae514239620aba5e4eced1928d84a4ed0a642c4da0a0859da4389319627ca58fb16746c69aee08723e8589f29c56c6490517e2d47691354c1da439590969b8529051dd0f0771260ed2a48525a3a43c8879a638479862a4e17e34c6109944421449a821823f8549960f32224b4ba94d2aa4a4189050a6a0830a5e34c2c90f12a6684451929c60ca990b3365fc46cd32ee69cb39430b632d3308514a2c47985b27642c69860a1e0f24c84c8b20c2548a099629c2b91609b304669291da3cc828a94dcb7)
(br 169
(k 9 32 0x96a6e265270e942c1f84c90e10e5a8c50432168c8968ae25a7997e24e5d85b8fe2267689ba0a4cc16eada3615b08657cb89830da15c3f98b2fcc305852d464a702dd113165152725c4444ec1b4c310a22ca59410ae1fc9998f2fc414a713b514a68ed2264f5671195bc23293a86226bf82450b0fe2ec4b90518629c99b020ee14e96937167514bf85f9762529996d27a534324bfa163b55713d2322325f84aa5a222ab93717144c5d8648da186828ac9e61c2548609da97830caa86330a15cc596d2fc9b89ba1617e7984bd1b51442c8da7a53451488a0a3b4a1a920bf25e2ecaf95714a708939112dc429051923b47993e097444fb0c514e192ae91b05e174458539f614e5b8a50a93b446c214b70c114e968aea4e16e3b858a9230a888a542c0bc5d8ad932978b505b91129cc30c296e5449b8771fd0f0ed07696e5487f29216e335110aa16e438bb087414538e12162d493042c910a515222cf315d43c4998a2322a4b715a2a215c3a89798a4b8969392aa4c4398fb28a4a445986116518458a912629c999394f426c9796a2a225c5a9134442b41dc5310e0a64997f1861f44c92905b9296dc8291110a5144984b25e28661a3227c2b50f13d2d444c4f50f3b41f44c90f1da2d4c513d15c26e8c94b0d24c47d94e608444829192da5549e94556ca089396e22c768572ae2ae51455cbca720b69785712710a2a54112725a4c4a2aa225a7694b14b2d65fcb7a1689897a7629667d3710b4cc13d672fce7)
(k 9 23 0x18649c2b8d22363b834a5218c0d22e8c917643854a0a16c6f4850f325eac97e25a3cc8d885043a163cc692b21c2ab870a4e29c2d9431968c8acafa0b11e6ac93e186ae93d46c428c11623244f8cb2fa50c2fc64ac23cc8294d4440c92728da5e564af0545192224cd2f3b4444fb098a5e52c9394525a1323b995312564c2897a320ed2fc2fd2d42c3cc4fa9a24ea084293b29c32c5a9ad16b4bc25ea29da5645ad4311949ca6a5217e504c28972be63c568b527232c3b94d0b538457a3613b16a8d85f92942c698e110a3b51147c1690c214e8893328253476a322322d894ab215d1f1f626c8287724c24c175052ba0fa1164c896986304428e930a648ae8aa9868888896a192254fb12919f3144c84f9112d4828a90934ec4b8a71860aa589da21627cd343c47c9e8c92624b48c8a2a5225eac88faea12f43d57157266a68fb0aca3e7981749ba7226ea58a72ae5b44d98b2fa4f4a292d5ac4a4b7a822d62626289999228c12c5754330476860a9a858948cb12f1d47d95124c43d050c1444e7)))
(br 97
(k 0 0 0x0)
(br 84
(br 164
(k 9 27 0x798538cb39c8382fc574d72c4838e711b5049e8588a35356b0f32ec1ae32cf34fc174658f618a1322e90e33446c588659ce828176438e711629d6b11b32ce111b2bc39cc11a62625049e92910a1e49984518a1a42e91925e2c442cd711b32c8286295e15e7384a8b13049300ee9b97e798949ae214568af0f332c5d84996a1468f8e71393044e460a1e1cea9860894a0a4f86089386ba36ae9051a68584cac21ae6685f9051165d45891f29a39c3f8a30b529c658af17670a461a62769c89918a2548794d11f48c2b52f1ce25c4985f8d335c41d3d0bf0f25187094e27e2ba3497613f48d0508508b57469a5211f4e44dd232bc1320e76a53917627c34cad1a42548516a8c8738d31f4514358ad2ea48cb694d2166541687d1324f4c13b45749890a2b4b393b1e647c9ba8a252c28e70862524fcc5129554a085fa320cb39c8b14617e3049509518a9182549719615c4389b14624d1b04597e2557508d86b12e4c54506958458834aea62460843849a46428ed0875a41a8b2929534514a68c1252aa821d454f43b49535c2365f8a32623ec9184f9164dc514794141aeae83c92a305070bf1e60c23d9413344c48f90f2bcc9)
(k 9 26 0x5b82ba948850bf5044a4c92dc8fa160ca588264538b142c329260c942cc50c50ae90a64a4627a18c9510b27648ca50d318a5a89199a16e2c4538af20e2648f9315d49c8325570d62622ee8d99613e5d865a862842fd3b0bf42c8f81ccbf28a18ca18a119a4389c9261269e828224d3b1165b93d22655c4d94323e8384994e246578254a290f14e5b889a4641c24d1f09342c48d3d34ce10b708fa36324bf14a26c5092f13b25226c4990726254c97a725342dd270b717e5d823eae97e2844992f13650d2311f11f2fd1313123657849cb732c4ec6492713e2945a8cb13748c948a112641cd73cc55c47d0b16e2d49c9750c91dc55d6d0a532c3253d0c66544a4359694ec978af4644bc5149b8c114e26e9496e3ec79864aba2ba9180c4c11228c94127229429c7998a21e4f85144886946c578fb28226c9991931e3cc629a624615cad98b25e4c4b39291234dc8585b13b21683857a260e134d0f09f214bf0d305b2264dc5d8a119262c4c8bf2dc838a51369384ecbf10e27c539371363ec4999a828428998839ae2ec5f8d31411293853b57441d6d25e244252ae94223235c5a92f1222ec628bf0b42525f93723653453a3e2bc4195e27c2689336a654538d314217e9d88db7a47c10a8d92723e29c879c2604615291193142148d9191624f462ada1c2aa8915a42145685923e1343683508a5548298205ba828d8952aa604535191f417e5b8b5126314a508705f90e9d88d919276294b70b754c5a8fb1762469790711b3cc2fc21cf347c25e91aae17e34c9f06bb023848391f16a5b45292612320a534693053912f20a3046493b13d4a46287991353c2ae9b8bb276569071296044a4bf0a7276614e49ab2f227c5f8a125241d2713b4cc3cd1f514ed))
(k 9 31 0x28234ca18589361ac798cd1922543688349d1112360449d312662e2c787685b272898fb1232ec4cc415654bc3046699626248c7d8771969d9491272aa176798ed2468f88f8ed1c2414ad891a161a63b479a4e4bc34d130b526ca18609963243e8798bf3348711f2be2be659490d652c7d8832764cca709916e414458fb1a6a68464a49392863255f14e5dc2d94b2822dc828d31113ec9d88293b3ccd7097ab653c9d8d32824147990b2622265ac9d8f325e5bca89052163169c9311765f9330da48c4148c844c4c97e192318571a61b5111134bc3253b1e69383cd0b2265348294b272bf82fd192624bd5714f25abb85b85b99a15c368871a655d430218d349c8594e1767d88989693130a49c498a701626d5f0cd14e9188ca6652c9d8fb0ed34c3b46d039a26799ae12f33422c5a8852fc49c571263cc8585aa66534648a741d530254e155457444a723b4444991112b4265492da19aa689798242c22c609921162fc3a4b712a3cc7d8489da26431e708912d4352769829689c89caba594a09490cd44464a0ab086156930241c419331322dc2c8b51855b4368228fb27643c8f8a70aa3cc4285a9da2c23ccd30b13843b45f83896a5d8b299616a5b84c8cd11a2c85a94110a57ca590f1c228469a16105334c9574334a509cb0aa6835cc12863843a4d319a32482a9223e3cc2c40aa2296a888691761166692f2e216aa4858a1616e334c10c11b4304ed076aba64a5a9485385a97e17e768d70d729422c6b962142828259761a62c4cb10f25a3ec999271ae4648f86b14a2c4368bf2ba2b4c908ca0e04718c3b8a12922ed2712d25e8985b9a624e6588294e2266b8fb0a712f3b4a48b11062fc69a1e2528f98220a2928c8a6a1e2944157112a6142fd1f0b12d44cd2f33545))))))))
(br 141
(br 57
(br 107
(k 9 28 0x428a74fced0853243288313625c5f8cb0c90429da4445f897a1e5b8b9a422a625e5ba1632c8f8b52cc1368892143c9090720a4dc97a1653c5f843a3e194b28c506612c659830b35ac5a9621f616626d0b5240fa648ed25416e16e2fc852a4484ed48c4447705485f90b214be8771f617c4baa6414658a123e5248b08592a2dc7b06495210b1dc9909a0fc4885f14225c5388d17e2d4768549621528f92d222798858879662149c8c12423249184c8851663047709621e4386093910a3f8830e925e2244c8a09221fc6492e12e314a903b9664dc359832d669cb784b0ae6981828589e53855d0f22c4bd1f09785d1923b4a18a91a622c6314e9f8cb059a225f83f89f89fa224dcab9a70634bcbe84f07625e3b92105d54c9b09b3244dced09626e3d89791f25c458a73cc11a428751421ac21cc118a1828287f07e34c3088796a20a2d4a994f0fa4c8548d326659c9b9292d68984dc4f4bc1125a97e5b97a28210b47c1dd2f2646684a8c21421dc2c47d0d22149193f1066283e89918a484608a92f42a44b8c119a2e65e84f2de10c9790b0eea783e8ae18a4c44693f28a4b42725e87911a4fc911212ae4fca292d2c4ed090a5e3cc648cd0ce214608572464dc8f93f0c51fd3304c9822a42a46b0c110cc1859a161461b85488a25ea084c8a94cc2a46119a5b85484305e47c5090b10e4582f4a911d22c3d8b72fcdb)
(br 131
(k 8 29 0x15260c12b2a49094357d0f0f6196319ab0be6745cd6b0c9085284628cd242a9843d5f26eb296e55c9694923e2543b429c52897414a08b723a618618a92fc24c438ed0f69d84ac5ace112a32d3f2de53c8f84b2921965289724230c770b712e4ec4d8a31864b48fa160ed30c2fca314e42cd11863045490644cb993725654c6488512634c4c8858be5043387f07f2dc34d3f1160c525c458cd12a20c8f8c90d33046b11f14c2c4948e119241447c6b05689a308570c325c4ecb709729447c7f0a54b48e97e18620cd79872de5ac9b953216474a29412be19c30c9116210e668c10fe16e699215dc08e5ba9e12e16e3f88b14a30cab94905e24c2988323e19c648fa10b2dc3350f10e3b83f847cbf146548a5344db)
(br 95
(br 135
(k 7 19 0x1c2b391f2d64ecc39132b60fc5283a51115c9b97a1052a4b70c32762dc588794844ec2a4b72461fc2b9113242dd2b13b2225989b8a98ae688598c312a2a4918c90fe9785483d90e254528888ae116569970a92dca79230b71fc1fd050ad4bcdb)
(k 9 29 0x2462622cc528e11390ee5144288b504918308ae6d845ace1168e89c94519a3044887506e1e4278a529c16e7096a19a4e457cb511656cc306da3a9688e94129230c74a560a2a82308a316e4b45891d0a929c9d8a509530cb592316a798568c3444611621ac2b88910a1fc29288a8212219a568b127632ca285710a828c107f28c36825cb33244d8309520bd282958c528a554969052225e4b70960fe324bc9a13cc54d2307f0c325c2989b2462dd330a997a3d8b389728261c5895736e6941b84516e4e4548b28c2514428c136c0962dc958db25a5546153d2f0a718611629e5395d11d5249e9532da30c518d32f42345e89ba0a3243595329e4cd3b04a94f2ba4ec29d052324bd371463cca98a5292429890c3a3a6dc9794f4b42dc61a5217a65a420b116a5e52329e5049480f0870bd29ca9095324a98571230a93240787706615c5a94f1c29d8cb07f1a6888459662224d88d0e11e62cca50bd2522c4708f3222324bc93118a23459860835855c85196af93b08e5ac9184b11d29c4492b2a48885a9211624ac539231964d85398a458708f32942a47f2dc2d429c5e9524ac908c9166998568752762548896b0be65c178670c115210c8716215c4194f0fe294599b61623ccb384b2d61525b9052462343f92119236d2f0a914a2d44a86906290e1c49129e26c2dc4d9230ce254438ae0ee21c349160db2f42f49b3a42a464996122538c29f85e8a30db1ac1eca72924b4588c316610a2383f12e1b63b8cb2226880bd21d3b0c21fc3b93336c4a8439661b66186daae282708384874a45a8a312e29c3847994a09136cab8970915442ccc114a14a688cd1c2888aa8619b69784a4db4b51f))
(br 91
(k 9 29 0x508538b3082a722de9094514e9584aca938457d4133e3f8c3044c7f4acd792133a5ace599f136798a08ee17a9188b098aca20a958d319a5cc2f5211922c4a08ed0be5ad4f07f42c0ae4cc85a9e6d84ad4f27a36cbc967166ab83595f1ac799230ae3844490a0ed2f4b59232163f81f05997a50c9883b2ca44c908a50fc5886483498250830523166484b584b29c08929cc115434a2947f18429c324b32463c84acc12825d4a29211622cc3093617328644c908b11e6608db17c2f42f51d21617ca09051dc36c5993d16244cb98a734c17a428a10bd55c8c8e11625043f98a17a5a85291916229cbc89b27232416642a5648c908db3353f0a717a42cb386b1669d857c5f4b44849f860a5660c17c9329e4cc2a461093334628b89361526582244f18a3b8519132f44dc64d651fc126958c517a32c17d2125c36c2789330c4dd2316a978325131664ccad8c524226c5e94f16a1dc91aa61123143c8b28508471265493b22208926cbd06153cb587094617a28cc192f162514568a14b4c90bd1523b85e90b2d44849d8a78e14a4898b32224bccb054a0a4449795110b1dc628aea5a25ea9865b061523c8b12641422384c8ee4dc5a96b15353c57d1334c262458b50f236e9f9373162cc53d2913d4ac918a3132294628629624444accb29c24cc30428fa2243189312e0fc2b87716a6684e47f15211c9b88587f1ac6685736d0f)
(k 8 32 0xd24b9190f22a4528b109726456cc915b18c38a1e13c474850b133425cd1042c3b8a723e8792e2f8572cc258c119608b14e3ed0f24c7d86314a598832d63246893728a1c4489392be2b48889910a12c2b8931963047f0f63cc91829c278a1aa6878689213ec21e4b87115a1dcb307f30413459d5f2ee3a47094123a3043b8f34ac2845ac85a1e9b84c8cb19a9789596a1326d85e8cb0f64598603a4bd2565a85a98a534828550ee4bc30d451a25a49c92d2461e465a1e214648ce0cb43d4f0870769668f933306594a98570be474918d11269f8599360ba9214fcd1967246444a707614e3f86899619c2c5371364ac5991d04b126828630f623e618771e60fc468e117a36cd3)))))
(br 50
(br 109
(br 107
(k 7 24 0x5949b9853048297512a29c5e9810c2214464ae8bd43c305210c51392649e89790a3044a9520b1314359332a6484484a70c22f44aa5a14614e5e88e0a953d0b28a14e0ee6099a0a914e5e92e132438488a915e2545d4bd294214246258770f641488939264968c110e106529212662bcbf0891521843387f14f1ec35823086504768952661dc5383fa7e11343c0f68794628e9b8a72161463f8451373cc2191618a1fca78b114a48c998612fcb7)
(k 9 23 0x17a21c9b8ed47cab94f0631dcaf17a76a6e304af25654cae85312689823e45a6e9f847cd311626e5494e0af4dca307b0be26e26e5387720a55caf11f34c279860afa2622628da30a66cc799492569b98712697829cb70b753d230a91a63b48309916e252548d324230c36887139244244771821ac8992f3140852bc61a72314ae86292230411ca927e514b99231fc1ac344af1a61dc970548851ac22429ca9165264a09132469b89b834d3f1ac3086d1529c83d92a0a63f84fd132463145391600f4fc1e47b53c21c549061054fc748a388310e2944ba3a4b4aea4215a27e5b9333041ac3f9672464849591d2269782c86b23a4b4d103c95d4b4c307f1291164b4a70a72b4a0853a6e0d629c7725e21c384af09129488a3e5f84a4b2a3e23e458c118611c22c5706e0ad47c6b0c61ec28c8705e4ac898971491dc9799a0631da15e688e9262315130258ee1fc488bf1a215e438c534c2fc130ed17e8f82a47b17c9184b4bf19a618254c312e44c8586b2be2444c85705704c4387714a1fc319160ed11a458990ce15e698579861ac688c52563345305712e2a4898588ce4aca695f2ee21c3e8ed20c2bc9312b23e51a1e0be21c53c2c4d32ea3343b4ad0a93448e8bd29c314548ad22c264770cd1865288f8b143c2a44b8b11223f8264bd14e14a548d11122b44a8cd07492e5888789130ca30ad30457c4b90f0f2484bc96710e1ec9689f86333428c9f92d3142f44307b29c1f8878fe1823b83f87d0772f4d31865b84882b87b2a44a848a3e60c528c30834b421cc116e0874a4538428bd4149b93d1864b43451d34c22c5b88608b315132fd07))
(br 104
(k 7 19 0x1114bcc28499c218c51c24d1d41c4bd210c11a67695d1071c265857a6e15e879530952224745298612e3b5450a70634bcae9851a61da65a4614647d270c10ee2f4d29851162a49488516a858589e60f316412c4b4f30f63583aaba2f24287984ca3a7083d92a06b3cd450a314a618588c307229442d2d1453851f05948cbf)
(br 94
(br 96
(k 7 23 0x3cc769361fc549050871e65391f0b49514149c95e0d71a4a48e9082d28579061d4654ad13928c2dcd30a732c42c3f88d21e61820a2216e444950ae8da18698995082444b516d2521d457885082484549492724b44a8b72fa272b2a0e0f3594948950af414698579da28c414cb0af4444e4949132dd8508515a4e42c89516e17d414691d229a988aa0b126c539692ba6545194913921e35cca8b748c85834a6225e948e90af2a48992115d4447d)
(k 9 31 0x32ca317e2b6578ad25e3a4a48710879a63e8bf0bf474a491f2da32c3487d91635c992d24fc389310fe3a44e4e10ed0c227e4484126211226ce107d25a95863d394cc4fc711493ecaf06927e28cae949126568474992565a4ae93d27e22c2dc692625390a0a32143853912a2a8971612a648cb58af90b32a5b422d6f0b72924b853aba828474b714e0f4249392ea21cbe82d25457ce90af34c2a8a315a1d462a4229430c5389c95e25cb110508915e3a44687f12e368a55440a50a090ea9a5a4c854d2f624d293721603f2644a8a717e9f854418d6d265490891114fced0a524e9e854d272de6949f92b4a4294e92622723b4de99523a664858312625883084d8950fa30c3b8591261269fa7241cba8969d222ce10a8a3a624a4874a7a4b842c991da44c799a927a3a45384d87d2c44289522225c5b8a48aa1c45b4410714c55d2d429249c095a520ab296d30a54c1ec4bc9308b2dc7d8a32a62fc4fca72145249eb020ba5044d11d3141f68e84753f0e253ca4aea43cb697d18a988b290505d3152907d27a4a4a513318f3ec53ace07a0942663494929e29c59d055d4628b112f3ec94a4220a35ca99412da48c49879898aea9792927a11670882a4e43c21507052a0a5f8a74e44849c86110b5041c8b110b29c504fb1415845d53134a2d2595290635f44dc990bf38414a90adade8828fb23a6146b8992ca0165394118a368a49531754fcb50b70b73cc388890b71f4428c50bf4144c45b8695ac2dd230b717e518cb13129c18c7b04d1f63149d83916a51c899314a448c799365b432c93574a9))
(k 9 27 0x66a7226430c9105ba2296869a8a1114e54d11a4a84a84ca22384a5070b0a6582c98a0b716461a820cd16461a5210a30c2549119a828214888b2e083a511574295210f648c4fc978bf0bf3346295d09529c6b9e60a522d0b02dcfb23e24c358d31e64c416454d390d229c30c6594a33429d1922c90a561e6ae82d4c33a419a698b52d62566295327635c659114fc859231dc2342dc5f9165dc2c92f11130c214114b74149087b2d648c859820c32444ac1898219c938971a635c3d8932c441c23a25c429852422346284b4ac5895e414254bf2761ec858a39e60b1254a70c332c2c56b24635c6d0a38950ee6190f25228c2fd5316215e978c104992a8888f9e612a2fc9714732c254668b129c9087b21612ab592352415e498d6709962f2a083fa6627e9782297e30a179232ba224388fb14e0c64ad3704b28c196918ad484b70b71265a83f9232424ec5390754c2fc4fc9b9230be62ca19072dcab8e10c68589d8bf1ec384498af10542d49105107145414b730427e24cb107b2bc6598a1a60a28ee2dc959325f83da3e16e4b8b50b754c14c498a54844585f91f1625244d99a23e5384acb749cf308e8a08ee5345889725e29c3f8ab94f2bc4fd1f3cc9e89f87711a2d442aba0bf3cc5889713628c91aa632cb39ae5482548704aa1e16a708cb29e17cb714e4bc9084c9a635c32c528c310e34c6b912182294af06190e34c9789912e488608e10f62646d0b52c4ed))))
(br 43
(br 107
(br 109
(k 7 23 0x1ecf3304a313744ca19161c428a54a820fa22d87045982bc847c8b3342dc6b08d5740fa579921524143595d19a114a287b14c22c830832c44383e9660a908e458518f61c44888d2da146588b32a221c918833b420d0b0b11062a44286917a1ac3e8953141525e8599d2544488a30f22865b84198a1ec07c4705e17c4fd2308d2bca71370af48d3306114a1ecbf)
(k 9 30 0x4e454896598ba2bc669b709e28c539a134628ea985f2a2152458750a744415e9f8b3312648a38af1163197d3cc10ea4899992918ba8b113d166649052220c49514125e4a4918a99660c2888cb2dc23a1166294d2222242a84511a7990512a3b88283e899324458fb16ab384a83123e2a4658af28e2145a8b1246114a502dc5791634ca920a2c43388310e4bc918910993145189b222544968cb16a7682cc32442936544968912222d4448d314e21c828775250b0af20a166858858c929429c870a72a6918539e64bc8e826e4593b14e14e518710fe5b8b118a35e2165b9522ccb68cb1a67684a8b71a632c18ca514e2cd330a90f3474770ed116324fb4840b73247d8832549486d10e0fc3f94923e2942685b8c92bc798bf1623d82793717e1362c4549211f63b4489a607f53c698c611114ca39370fa254528ed08618ca79431169d841d431a626c58a1e47c43ca709108e9a613c608ed21c3f86311626c830b724e1b42997317e50c21ca93244eca799616e50c2dd212bc2d64745f8ed252484648a92dc264950a62444196f23e32c5887b15e8988984d8b73ed2f0631521ac658c91da29d3312f2ba4dc5b8af23e49c319532cc264528b517e106b398f0d63049388b13360c18722c4689513221c9b89b43ca716e17e598418ae9668f8166444bf2d45b9a626e97a160c11052449b18a51c3b81fcc12dc22c8508b1ac3d84590610a20ca913729c5a8aa8b347c152a68b32bc2a28885aa1616aa38a91924845b97e20a27ea691f13b2fc8592126e18c5b9a62a651d2f3ccbd))
(br 147
(k 8 36 0x5985989ea6e4d8e1085294588791522d4a198f2a634c34ca70772cc2cd3b13748cb708e3ec4185290e47d3f1862166887b03f28c4a4970a710e1786185385b8ee26c518972f43d8649a283830d111662a4a98459e6504be98f1c232491a9216741ccb08991628a4b47997326e0c6ad87b27a55c858cb14e2791f08e48c4181f2923454f12d1662a41365babe42c6991f0a916634c8594e34429c8710622c2dccb0b748c3d8be12e9784dc548972f43d8c322248c238fb10626c488d129247c7f)
(br 131
(k 9 30 0x4a4314ed0bd30c4b5210fa878d10931a63f8879465244194514a1accd87d12a6d87f1324cc688d32428f84b91626c29426c9732c0ec8e89b0be3449e8cb2d42ba438b51a226c428cb0fe254528ce1b630c6990f10f17aa991d29c29c548539a64ccad9371a225434d8f2be14e4596704a96747c970fe54c54c9b0c31926589e1b629c7708305246096527a5343ba0a384bc93351c3192110617c29d0b23e1266d8d10fe698951929f80a928c9736ca895f19a3842f50b1321b66487b0db1fcc796727e18c338771822d44da9e18623a5049d8c32f46886984caa62944a84f1464cc688c338430cc91370bd5045a8a730217a998a50d117a9682787e16ab28c19534ec2944eca347c20c690a517ab584fc5d34c618b685eb02514608cd0d225a16242162698910a7276548418fe18610a24a82122a8830a26162968c136c6597e17a1d4829651c25f4a68cd0ee2641b66990e1b65284199214ea983f94643c43ced1471268f8539411a6bb834c8757c458499360bd34c631532d421c5f9961533149094510534c28c9719a474265510d32d421c4a89914670824cc523e5287730d2b09c8af9a524c659450bf54ca1865aee95802a4221e0f865a7a0729d92d21627a3249d825c7d07a2350507d30424227a161820ee908fe152a6882a821da1845510f4b422c539414745a83f8a916a5f82553917e2248e93d384bd0898bd0866ec9594351c6990b3065bca084f0d64fc3f8a08ee26e538a097e162968c336cb7)
(br 135
(k 9 32 0xc50c52f44486b0f620a388619c2234242618fe1dc4bca91b651ca993728a2958f1965cc298a39065aca792f24661cab8a70a389e1fc41861aae25c989370831865396b1210ec0ed2f0cb415671210a79462a4669210bd29d0b05632c770e12c42f420ca921c1dc42d5312e2624b44c9c24a4918c51625a861a5614a2a4db03d9a28997e1f61c48989518c12129c9587f32c42cc322c2165e97320a324298e125e1fca991308336d3f08592f54c21d1328614a918c90cb4842fcd11da4ac458631261dc9b07b09942c5494529a099444e103497a8289b2fa48c6585a89130c498688693b429d211231fc318489b64acd3048d055ac888e104294e56c3f85f0ce2648f89b1267684852353cc9824d211c24444a8912ae4b88289da4248c7b16d0a92f4698bf36c7d86d8e12be6247693728625c2f476a7610a6089527e152589a2126958c19131a212a6d92313225d2f0d10e234c1e9930c636cab8c11c26183245e8c529248c68b024c490862a0a4bc60aa21c23b4b5089ad624c34491a22126a78fb1da14e3b43b8d31964bc3056d1552f4a78fb1a24f52106305f22cc325611a3846989312a26e618ed36d392bc0f61965944a8e13248b121414698b519a2fc126a98c2a0a5485f8fb60c9b890ad61361ad770769370f6b28cb4bc3345e4a92864c55714d12b242828ee12f1da908fb28628c70a8e058a5245a5a14685850c851534f46295526e4c44a92f27e5bc4b92b2a20853b53912918a908a917e29c3b89487717e5a8d194312913260c5faa68584dd0b34c44c62d3914654464890a86154628c1414bd10508b0b11a653a424bc2fce11da4fd3b18317e3243b8a718234c8286499a2c51102c46594e4b41f4c94852312b1162fcc30cd1a65e4918c329e28c608bf36cb7)
(br 95
(br 143
(k 7 15 0xaab26a08c12222e2a88cd2722aa30c4450b1a2b386d94119a1e69c8c9222b28a38d34ac514688db2ca948648949475552104b252514599311a65a8b31823442348519a8885e9512764a45484b5041e644c95a8ee58628a911a65c5995112a304db0b11522d4668b311419aa08d118636c88992ae84c813d0b2565e8db14a18a948b10db34d2d0b50db294504910f65241dcd10cd3242d49512e444e1)
(k 9 33 0x2462ce30474868aa214a9686716551454d39167484484cd05325c7b0d11acad851a56242344b38a52cc334505470f64849196b14a444c793326c4acb50b30db0ee5a4969832ca4143f84b0f648d6742c44c4b44acc91e64ec589661664a8a09390d64ec098c928e214549872f425855cb330e2987b246484870a325617a5984b27660c3d84da6642c6d9232425b8a491d14112d4ec2785a8d147459cb10f6a38c92264bc4cc61913414505a305e8ba304519661c242caa94a0f630d2116b1623245ac6497a484f30e123a132314989212a4384a50853242149b2ca2c434a4614e14629cbd1360ee5a8b31865b86295f0a523a709411a62cc51c8e87f1325945a891272504c30649862686486e1c24f47907f1322cd1311315f3cc4d9b34bc294d14ac07a3d88d0e12a44290b0af10a0a6539a61864a83892e0ee218998d61224ccb305e9525b8689826da6e06d9a69d95f12ab9860a221d4c590e294d3824ab653c999130b52cc14e6daae14a9b8e119213220c7f06d9a629c998e92aa42d470ab9669784197348c21c5a4ae93928a222699061fc828e125e099346858db1a2598c90d3304325230bd1061a4b159c42cc093b2ba23aa39231b62343687f1a216a4a94524229c608c954429c1ad4712a2942cd3b16a484608c91394bc21d1329e344999230991fcaf0c116a10a988a52aa1ac2f4e91474449589b9660876a52f1a22bc9b04d9d2214cd025b522545a8e1246324468d493d29e4749897a4846d89595b0fe99842911344174649231b69b85a99a4ecf306997a14a548950772cc3f96e9f8cb))
(k 9 27 0x24c252599e64443d84ca1621661869aca2244287714a18a5e94f0830d22349b9510ea2245289b96217a68858a5a216488d30d130c4dccd0cd44428c9b9666d84ac3593b286a38670d144c3cc870d12cc3b8a31292ce6d87b1392ce1ec4398605a8ee9d8f30be4b45886b0ce24c948e134c4a4fb1551e6264b58a52be444a709d9b69b86892125c4844855f07534c70825cbd192184598952a426442a5a12e53cc516a7695e2cca94ac5a9261f6d995723e166999a324260c4d8a31671ec1c2598c6126a38998ee1673ec5998216616664a6e1a22a49c8c108725d1305a92e4cc6094f0ee44cf30548b490e1d4db92157c9d9510ee2ce9c8f328e5bd3f141139344648a936c0eec78499f64fc6da46978b092b18620c498cd10a614b995d11226c3b94729e10a689231521fc5e99605f0f34fc3b9431c21ec608d321457d2d09519212a484c32bc2154118148c8593b0fb27e3b427282a9e5a43054d25a4c4594998b2a7e29d1d14f4eca089fa162727085796a5e84daf2116384af94324610c15e3b8c617c34cc108953c10ca70af1ec29d3b03d8ee668449465489c8a90ed34c708cd18650c858c50c529c9f9b61821523b86712e4b49d9660d2264428fb1623243c89728a2a42a45f1fc54444c1f4c136c25c931361269093f14527230490abe12e2a4b33061362cd33096a424cc3b8e12be60ca8945222594ab9132e22cc4856f1214e4fb03e9522cc24d8332c25c6087907d2a46d87d8f628ccd14127e9189589597a314599320d61ec608c50e242cd198319628c919372d52f2dc2f45a8cd0932a4334e116f28c152708ee17a3f8db05a8a92262145997a4449d92e48d53))))))
(br 73
(k 0 0 0x0)
(br 29
(br 109
(br 107
(k 7 22 0xee4c9370b3504304a303f982324870a13b466811cbd2a64f49f94e3e92f08614ca196728e21c50c7f2ae4fc8995307f43c3b9070d66293305097a5048c83d9922a454499146514514b10bd2cc2f4a70a73349703fa9e29c8793f48c06b3b4a918a11128c358fe29c3b87b25a154588cd0ce10f514ae83da9e6089b95e5b8488272419524c84290e5441f8308b12a6a78419821dc4a897089932578309664cc1ac798b34bc0d64c8772dcbf)
(br 131
(k 8 24 0xfe0fe30c7b23e07b57c870c31dc2dc4721e0fe4b8a502f14316ea387f11a11a5381fd0f1da304c389514a1dca0a3e2c48e9461472dc3fa2627617c3382f0ee0fc1dc7f14a31853a7e0892dc9d85399a1dc608428fe32429cbd1a247c6b08508529c474cd0a72c4648c112a419414e4b38952d655c9e93723e4a43c8b114a2dc53854a3a30c574549530560dd3b09154434d2110510e4742595109a1ac9d89115230c9708514a5748e9a227696835883304bf)
(k 9 33 0x1734cc5b95e1370ee5795d0ce8995330e48c4e45b9211826985b95217a2dca303da3e5885b8d129ea184bc7b32426e3b9331da2c4648d14ac2269792e0d14e479913152324608b70d328cc392312e3f81fc8512e5984bc9597a324185211822a45314123a82811f2bc9996b4dcc384309e48c828ee6185e8a31a64a44889b966444a991d24626e6190512e5385b88f94e9f8428a520c11f44c268c91e69b95d08630c2f87f24620c214a71414fc8709b8b329c438c125e3243ba8a06911a244a390523a11ca707b2649195326650447cc32ae4fc69830d1f2ccb08c12261ac9789792e0bc4ac773140fea094a3596613c1983715e0bc308892662663f93212c8e8b12a648c264830430a920ca715f1664b88288ea6e2ce4dd4734c29c3f03328a4c469853a464747b0538b2254238b98d61dcd10969111a221d511522c41eda908e1dc449930fe8983d8589191525387f14c4dc2765892929c3b84c94a26ea08709a254464caf07b44c264b31414cc4e51103b92211c3307714eb38698a918434c198d126659c2154118296a3e0ee2be5ac3f92928248c7b0a920c9f8472a6a781e64c8560dc1786717a134628b114a154448611a61663f87712a25c2184b24248c8994f1411ecb701acc78ce2a4239b71a253cd1a66226cb98711355c22619a82226018b10460dc2193716e1212bcf304ba665984b0a648d2f0c51552764bd390a7574598489061222784492e18a2952104341447d4516e6197e23e2c4a086b27e18c3d89713b4bc59853266344cd0bca263265b8d30ed51c2dd5d0599da5e5370d31668f8578be07b25cd11131dc25d3b1130eec182dd1354c9184b8b70ee518574b74ac1823bb0e1131ec9b8d12e621ca295d19a314b79535ac51c5b889a6e234919531624ac1dc9753c47cc30c320c34c598c30972c42cc911c2166568b70872a421c4b843952324308e10ee6285486b182485052fd0f)))
(br 91
(br 94
(k 8 28 0x9190f2264e457cf317e4a441ce11895d41848d03f982aa8708bf2d41ac318bf0d2184a907b16a305110850551c25f8b5504246978898fe2cc13cfb0c241c22cbf2a2182614549952a2878428aa05e4f4b395729e304a38d314615421a5a25c3842290f29e51cb554c1823f90f29c272549410bf6050515e07f2a4608698d2474a892d06320e578b506b2fc23a519132a2978ad92f14a49d371c24f49884d252154ba8a523a25cb990f28622c258a31fca892d16a2a65f8660a14dc8387716a26c5794310534c16aad8cb286878fb1162fdb318b17e1dc988af3cc3cca74ac2fc4e4a325e2bc468973141ae1050525e1a40ba64b2a30498864a4608d4152905f95248ca50c914e3b4879121051f507057a6e48c1f90728e22c3f853ad62d65fa3a10a4742e98a28e2fc3b8af3cd21)
(k 9 31 0x5542389b17e4bc2e97523a504768ad1c241435c21c318771c21e64aa7e4bc27e7698228282820a4c8d622cbf1460bf11629d3f1423f9521162fc59a7e0bc21952254888a10ce1663f83f94626cc90c10a9414b106b9390bf2cc7d8a32a4a50bf2241ae5795727a2b42a4a123a444448e125e28c6489b17e30829445943166548c91da48ccb12e0769664289f9e610c5f861059a7e9d8509c2226658658c62823cc598cb1163f8670e11dc384599a60fa4b857cf31a64ec2cd6b162134338614144d939514a88308458d638453a5a12f3045f85f91619c3f8cb3143041a4a71f6184a092d1622fc708cb1162a8c30e10a51961c23b905146548c115d444428fb18620a538973341dc7696a1ec4148891d0cd2a42a4c90a996a5f85a98a06b10a548c50ce444ed0ad0ee2bd4115305e7d8a990f10f41c5293715e26e9f86732e458359271f622d4305f0ce1dc0f313c2f0ce4586b1f6198798b79160d84dc9786911a648c114605251c9794f0c2264349450ee508551164443051314a314578fe1371ac18a57c8e9110be798b11fc4b8b52a60665f90713617e87854a5e2bc4c49b9070c64bd411f650db30bf29c3044fcf32ae4449685514a2d43b90717e51c6688798a50c4b06332c1dc1f8af0d24a48e8bf0be57c1f4f325a1e65385a8ce085264768b111a3f8cb222698ad8af25e1843485f0ee18c668a730d2b0ad0cb0a32541f5231f66484307e1c4608518ee34c3f8609861921c4448d32bc22ca50ed256508658cd08b3246909babe2bcf3097b320d29d92d14e34c529660c12543f897136294618648c22bc658cd18c2541a4cd2c40f69d89fa3a104214af0c91ae5ac45aea2c41ad4d2aa15f2152924623a3b88292332c35ca50af3cc1968289d9925f89193b4bc5ad072a521))
(br 121
(k 9 29 0x831214fca892b2be17caf0af28c3598f08718620cb30c3344938a3a261629b8cd02f47724e3b51f27e63c9b9a626c979230770d69d89b0be334a8a7e05c5a8670a90be544308a314a1dd2b14111c2cd5f0f60fc618af98f2565e85e93f0961ec4da9e12b2a45e83399248c59a5e17a51d3315514a334609451522d44d8b3162688588670ee30c6886e0ee4bd211210494aca709d8ce0cd2943da5e16a4384389648c21d211a62565ac608b557c1ec56cc59465acb795f136a389f8b32d653c698a314a0fc0b8cd16a3449989b2a40ee9594e9b89695718668c598372565ccc38d32be29d532fc31857c12caf8b316a4fc4c87b2e6324af10e30c938cd47c8b04f10e3b42f4b114a13f0cc2392d16a5444c9a32bc2c4a314e27a149264bf17a16a4d9272cc51c439163064bc88a3217e4fc538962ba22c7b1491624bc2fcbd10e29d230519521842645197e17a578ee1622946692720a444768c90f61165e92a0bf2f4ab8c52a249c3191311628c53897966a984d87f12a2d451caf1da0ee518a734c30434caf26e4fc978bf484d7)
(br 97
(k 8 21 0x3d8a75751f2a6524b58c941c669210f217c8710711611644482a1e4b8838fb07e32c6311f088a1e539661da294a08c923a48c889a231e4ac6702f196978538ee0a54849691f0b14e45384d0972243a4c512b272948a884b2227089092f21e384b29073242423d8a310e19c8386d3b4254c112b0c129d050b123e3147692d2d4af029ced1c28fa4e09a4895514e5e870a5a4744c8a50f23022f52b08b3242f52903897a8884592b12148c8890719243d0528a111254948790f66688f888aaa11cba97128a2b6a992b34424422cc51a65bca28d103d4845289c8f225cb1089162174958388952f21e44388b44422cc514a5a82c49915a20a888a52ccbf)
(k 9 36 0x15226c0af414314772a4838d722221e41c3f9210970a513c488b50e211c51c7726e1fc4bd212fc4d84cc28d2f16751d491116dc59d05129294af04897e2945a90f1922a45183724250c238fb48cbd04d8648a30f2908a516a6b8af3b404751cbf1f647c839730d750c4b91322c52411d4dc5aa4668ca991123e304bd105222578ed29c2a421e4b8a32ae50c999a32be1fc4d84baa65e86b94e146978e124e41d771ec5982fcc905f9924c94320e47c9c84d1f628c324af0ee2245a8418a3a224141984326e1fc2a44722d5d2fc96977192474c39410a097ea98830fa17e5a8c148c43d4315d44c3188989e2bc314a30bf32c44c22cbf47c7d891889aa69797a15e2c4a28cd1462d4358c510732ce103f9ae43ced0a723a0d68892f2d60a7174c512f17a5887f1f62d4578e11da598278a728e2cca510f14e14a3243488d14e14625caf9622242c4224a91e42bcc13b44bd1d20e10f51c29d1f25e26c2e95d19ab58a3aa621e9183a47f15e47c9d8c50d611c538cb2262cc9797e15e7da4243812f4e42385d05d324b30fe10cad94726e3ec4bc48441b068986499a2424bc7687f1426b85fa0e1aea98888599da5384ed0f26e3ec6314710a4d8770b315e709430c91c250c508a71f62d4888ed48c48ccb21c69a7e2be2265f8a399695814614a5f9c20772bd111453242bd070c94843f85ccbf54c28c8b06148c2bc648a328a254609232ba54c3f9da3d85793615e538cb1666884b893a462bc6b8458a71ae1ac4748319a24622c44992246278a30bd32c87149162598918a70839132f48754c11229d231963b82fd212220f66b94a0bf51c578d326647c9d9c211647c2bd0f20e1fc3b9a21a215e4b8b318c25c2cced0f660c384a11121668985993653ca091f2661dc918a486b2d64cc4d9411665f85f99612c2bc630af17e68a5e13b2cc35ca719622c938771c241c258d31a29f8259534ac3f)))))
(br 109
(br 107
(k 8 25 0x1822f450cb30c12bc3047f08d0972bc8530a09521e48ca92f45393b29e5741994d2521e4668b11429085e8ea242254c10894dcb71330852bc358a719a968548af166184589921521ac3a8c112e184bf08516e142668668ea22c4a9491232fc4c859a5a3050b1750fa154608cd4643249489717e50408a4c87b464588a71973b545027982604308a112a4e4a29415442bc3e8a323a5146094107d335050a71524a43b4990949165b8548695845851d20e1324b84c8ee152648ae91d0c22344a91f25a5f85ba0a16e1525f8972f4c5)
(br 131
(k 8 25 0x6185e8ad15234c89a1e0ee4b8c50a953c112438be1124c86708b2c4358619064fc4a4bd1324ec9688d1da5941e8ad0f2af8a31a630c30c970d3214418cd13f19a8e94e1622145e9a210e30c419920ea6083496f12e32a5498912a12e2724c8a932a6244ab023242f51d07b1342a822ca91a20f64190a15251456a8208710a54a0a0d12a4ae91d27a594ba8b12a21543a8c518622c3c9c214e2b4a2949112254a88750aa30c3c92d182218628b144cbf09706330442c3597a1823b92d099216698548ad5041ac238a322c1429f95f18a22ca712d3341ad3b0c10c2334430d30d32f44597e19a25c9090f30cb7)
(k 9 30 0x1652aa0f4508950d114617a4c8a1192428234852565484292d18648d5720a5788318a1672228f91928648c47d472524ac4a52127a474a71212ce2f4648d122612a579490c612a3ba9e0af2aa2551f20a48c418b786134c2bc55544a983151f10e224568b10a61ac8986316648c4dd5f18730c688670ee2f4a72321c4468890c61d4568770ce21c7089922620c688b1186458c95741d22c49b8d10ee5388718632433a8a14e29cd313214cb58b32a2574af8f327248c829410da2c4688c94dc6285b91620c33a7e0358854dcaf24251c4b46730e51491a5e05397a21c418d328a08e6894d1921323147712130d1f0ce2ca5b9231fc05f15e2f5370a92ccb71861dc418a725c04f1dc898af25a50c598790aa1fcb723e20cc115d08514ea292d08714e458c108e1924a842a2210e246539730ee474998f3226266358b39a61e6958b30991527089595d5053712928a4dd210990fe314a286b1623052f08b26e3383b869ace54ca795d0f625421cb30ce30c3f96e0bd1c29c85ea4210e56810e2285f1a24cc348d628a1a48b0a759c1c41718a5485396206921cc10664bc1e621c6b11129c4a8432dc10e5385e92a4ac4488e0ad21c4289509e0cc9e8471a259821ca920c33a7e0bd10a3587924230c688770c329c579511164444192e5f8234a712e2142dc9514223e438d13344a42cc908772f428c59992166ae8aa8a30fe68883162514484c511f30c34c264a29131120f66990a4e410b12a7686129e699525ac6196e0b32a4c11130c94149493b22242ca992318620c8b0858438690961dc898af14cb383f0660dc3393712e4584c9061526984c9a2152588908f212322c2596e20a598a292130c22c254af15a154628794b42a4439825f85b8b31822b4588532d61666191f3350f)))
(br 104
(k 7 22 0x7128c6698634c418588bd22c28ccb0fa2cc2543a95e12a568579362a429c5793926417e8590a5142bc5186197a2643d8853b42d44d87d19a1fc548cb0ce2b45983d9625143a9c210a26c5683f1621743a842896514658b33244ec5483d9861dc958b319a4b890828e8fa562a4238918ee5541dcb30cd44453870aa65f88b0bd26e49caa9532426982a4770ce9f87d3cc4441d44a92310a4bc8992b2bc5a89b06b32c218618fe3cca28b321649c63)
(br 94
(br 144
(k 8 28 0x7d0770c90d742c7d23a32c79952136388ad06d2342884b91210a3a8428fb18c508b107b0b42a47990b0ee4bc8788d0972cc7487b17e2bc698a116234845811ca91f44483f8c60d42888d0a91c43a8a12dc284c30870c61d4468b11421d23484baaa4e41b56d1542a418c215231868e8ad1422c42e9390ea5f4c494d1da2281467d8b329e574c91da0f6548ad11225e94862b7a114b6871142624be8c20fa1a4588a111d3a49510a3e8298d234c618b30c925c3b81512f1acde99109a3122bc919120971da4bc5390a3083e86a2462285491a0b32149192a0c226c7512f28c1fc5506ba46224258f30aa30c4aa921c42249195d1f64bc598c30ba748b165425425494aba42c7698227623a0c29996e28c508b308732c22c1ac871662dcbf0bf3cc196a78bf4bc22c1b5232c42dcc105d0bf48cc30c929e48c428b108b2dc579ae25e1432dcaf1ae7d84583692e2843eca90d732c1f5513b505)
(k 9 31 0xc506122c3e8990b707a07d2645108e1c4b48958af146648579122725794622c7695d0fe42c2c88724e47c6590707a1366488909b34ce1095a72216438d75b447c6b8822825ad1d0b30411464145689527a5b89c95e15ea7835a3a4cc28c579e65f82cc692ba4682885187b2644694e4283a8af5443841da359270ea28d2d0861343f8a71a62c45088d1555445512e15d21c798a30712cc6184b0992463a41845d16628c4b91112a5f863096a164449ea1e12f2644495e0350bf2a64a8a1116a887d25a1ec3895d2525b89387b29c26c624970630ac7500394225e4b8aa0aa4744f4cc861916134a993f25a5ad492521c4919620aa76829c5785b9121c51d1623a4ae85ba8223a2bd2302d174888ed0f44bc5d464d1d5249593f0e24a43e8e934a17eae9111da428214879072ca17e2cd5d5243e8b71161442c83e9d25d42dca11da7087495d1962cc6b88b087284588890a330c285550852fc1dc9914e25476a725a8768768fb15a4bc9493716542c3d9955043b58108a0ed2eab48e932ac2882992352798b49c25f41a5552462d2a485aac259c27eb49810da48ca99951c29e84fd652aa4a4368632ce5b49e90b302cc83485ba0a16e208b52da0892dcb38e916225c9e9c226ca489e9550c94a4748f32fc8f85a87d35c4a4a75746043e92f0fe35c5798a11634c628af2466049495512ea688284295e41c7688b0b728c0f42d19629c6b84697e05435c3ccaf1232fcc507120a31862ada0fa1a87996a2ba1164283e9364f4e14e41f6b482289635c648a729a1b4b094918a6041415a4e11f629cb58f316912c6583e91228ea487998a428252b4989554a18c5169504a498166491a3a5484dc7d15d35c22834a0a0b335c888889512dc96859a3e2aa2544c8e925253829d1f1ae5aa4e0d229c3d05a8cb18693a3a0b749d2f12943c4fcaf0b72a4c1))
(br 89
(k 8 22 0xed09935c3b4959412ba2826b96b3224e44ed1116a42c8705d10e58843a9229c2642d4bf1da2222844c8b52bc2e94911142c3b4a705d20a3252730c0e95acbf15d4442164c9863149d8631da7081746b8569962d4228e114542c282648b5142a98649624386704d4dc2fc770b129d3f12f0548ba2d41f9111169f8af1821ae768174c9484628ad9861111520fcbf15e4e4c494d2a65f49785f88738549070992314be8ed132958619621da5382d4609ae939e64c8c90f2574e98b10ed04f3cc8295213b43c9fb4e54435d390ed32c2c5110cd2be968a690b2ba4b5670971463352f045952708508cb1a63f8c08859529b8ed43c6993920a3343c8fb14e50488882a4e152708c0a6e19a618a29113cca884450f4b52b17325a4dc3a96b25e28a658208631a69d82e98a26e5389b9e6908708429321c25492f21630c4a9052222c4415210fe5f82a45d0ee1fc8892d304b7)
(br 84
(k 9 29 0x279922143f93b1064bc4d8649ae3cc5f88e94e2c42dc6495e11a6585b8fb1923185898a1923ed1f0f304a962278a28ee23ab38af28210a70828a5f8a32ba4c907112828588c617e668cb524384b50c916e16e659530c935c2c51d06b214324879f6242628a494e16e7994116a18a4c8798873848b0428e10bf0ee8296e26c4187f09997e2bcf30b73044484a962192268458af18c1425b8f329247c514990c2304d30b73342be3cca992713620c87ae617e08487b4e47c9792929e2282646332c1922fc4baca2844bcfb21e10c2fc7f2921326593316247c2dc8fa0e2e8698bf23e5a82398a25253a56057a4211c2f94f0861ec4acd32765b85b94620c284a7064a568285796216e6089da5e12aab889a4e41c2551f2aa0f6628b53b435c5786317e14c4690a15e829432462c44488312a28a608a121c14291a6e17e385270c111243c4688b1363b85787e06b264319a61c2324418c141c21e34c8724e35c4b07983307e12c4494f2863ec9bad24e46b8d324248ced0851421165684b2761166b86984d0722847d1122341ac771053040d64297e06134d330d72c4142594c91ae2fc7f2dc2765b92f246524508fb16235c4d99a1673844494f2864cc6692319220c5b89d9162c45095723e18c76a160769a62646b0a626c418b129c1dc1acb714e1c4448b110a5a86487f13d2464287732c20a4c8b13153f)
(k 9 27 0x325130fe9393f1965b8838bf30c4b4afa6e17e8f8b795b2be2b482a1e0c930cbe9052223b46d0970992fd490c328412c618c12bc2843b8224c1105284628c31312fc1fc42992222188648d25b82848896e4b830d11139414af254324cd03584298a2ea3b88e9422fcb710e704a48af2623a44451f25e7984444392a22452421c994742555307e12a4685b8964fc9494e0c31920bc1c95e4644d86b0d64a8509ae5e48c9392524ec6588d2dc22d450851c42184d0951d41a4d30cb23a42c22cc30e25b4698692b42dccd0c312a448578c33a416e41d5d19a1b4c10b70af05120a5b8f3254748ee1231465b86495e4bc828579292848585b9820e43b85131412a4a4c90f24bc3b8890e91823351d1e64ccbf074a3a624254a125253a4219630453953292444918829112fce08a496a42c278b70c112e3b48f8b72222d49392a2724848893b24642c5b90512a304278b7ad2d6832c8f93f1e60fcbf16e16a8885b8c628c6baba11f22c254b515e968908c31c21546491119649c4e5451822d4968f2334b1)))))))))))
(br 148
(br 57
(br 96
(br 115
(br 162
(k 8 19 0x234b30ae27e9090708b36c688b34fc508632a623e6894b22636c8709f96636cb70958db232338d716e2ec5887e0b72842845f1c42dc2f8688aea184acb114e798958bb4bc3f84297e166828ed0ba5388d10636c234bf15d3246153504697e268ae8fb25e44cd718529644ca7834aba4cc4c8fb09a62826a6210a2cc2696e1f416e768c910e414538990d429c468ca54841ca70ca21c4289593214e458830a916e2c4999b634444c4c8852be42cb30b314e4846b9192661acbf0c1a262be83a72096264469391621ec98a3e0aa2146882353429c358b5106344f315f0f61fc44d433ec9f)
(k 9 27 0x27c2dc4988d17e27c508999e64284f8aa105234b30450a924cc50b70f44f4d10a59b6aa8345072762c4a69570b315c7d895a460468985397e1328c8618b516e1e8958831a2798a59070fa464a927c5099522632c5f86906a11c318db09f35c3e83e9523ec98889aaa1266282b90b1572fcb34cc4fca597a2765641f4d11662f46d9130f65fc4489314264d1f57455c628b325611a8884996e35c4accb1f613e6948fa0e1055b4a914f6c44459911f4c435cf30b31f42151d22c4dc8591f3524bca191d1b65185984196527c27ca70854742647d2922d4a585998a14e9a8c30b7224314bb0871323ec3c91d16a1f44494618a2dc9308514e30c8e9a296844c36c8988f9662fcc5574d69990c618a5a92d27a5941149f2aa18a36c6d2861663e89991f2f450cd118527e55ca695d3261a422d53296624be977246444bca6a26a17e4f8bb0bd28ca18d114e30a5983896a1322ccc50bf36c4fcaf8bf14650c7f5b416957d591112dcde9ad17a4d50503f033574c688f87d2149e84d246414349372a5390d11b62cc428bf2be22c41ca71e60715545b8b127c27c6527e1668581a4852a47686a48520e9e84f85fb3a2a6538839462a69b889b121460a8cb32a2cc4e4690d150c234f30b6aba54883a5a27a27cbd4d441ca189f474344418599520665191d534474a186917a0d27985e8ea508539591422da5491d0ea2342a8b32866286d9891862a52f027d332ba838c31da3eca78ac8c520e50cbc9551e62a5390b34bc4ac768fb2669d90b41521))
(br 107
(k 8 21 0x11642c64aa622c348990f34d49f84f99248c5b9522848e88389f414324fb066a7e4c4b6a220ca3ec468aa1164d4498631122dc298cb17e28c6487d045264750a91626285084d2d44bc9a93723e4fc5a96616526a25a4855d42c7d859a3e4fc44d111555a45b505082aba4b46913f08698834a725e96e2a42dc6526a5144985f23e1165f8bb1660b32649f146266264a102e9452643508b1126683145e93628c548991423e88fa3a07b13628c7d10e27c551454c4514264a1414db)
(k 9 35 0x698ed0cb22c2f4b30fe2ec6184bc5e8b51860fc5490523a56c5390b11a5bc3fa6e22c798598c516a4d45e90523a24c6995f2e61fc9d9112564e53f24625e2f48988ea7e53c9d8c312690895a8a5b85f216444a728a1fc47d7f2465bc418e917a23ea795327e32c31842ca72cc216538b119a54ca48d1152ab93d20a44c4ad2f1361866d82f07e1b86484594e32c3183f91f2cc4b43f22609e978db05e4385e8ab9191624ec8e96e6342dd2d22630c2f52f14f25631895a9227e439451a20bc6711930a10643845ae657c29c5711965c1942f15f5fc1668f97356c20c7114258447c6195f2724845a88b1a234c53a5616a4d88f88344c47d4f08348c9f1111da29c628a91961862b92308e34c15d371b6a584fd572be3cc899c32e648c4993b2224d44fa6623e23e10a2a48727ca788b0f34dc2386725a1e68c8b516226e648891961da4d833a662ae22c4cd2d2dc47c2a4ed29c4cc4ed3f13f46490a0a08ca3e4f9051b611a4d8c91622ba4c53325a8886d8b725a4cd1311f28c3ccd48db19a2c45b9334bcbf0933ec47c07d4fd1d2a457d13266464a492d0f31732dd2109f96e978548d329228c96a160a72a42a4bf1b40bd110f31266881ac4d96e1fc4184c8a121c8f82f0ce132518bb04724c2fcd136c26432ca90fa20a4d8a1266154688c623e22cc38d326e1f45a8670be20c539861da4ccc905148330c6d9350bb3444cc9b0c329c588b514605f29c3589b2dc22c5a8a33a4344428bf8853b4538b11d228a5a835a66324bf27d07)))
(br 150
(k 9 34 0x13630c30cb13065b4798fb23e20c3285f1a619a538bf1d21865085718a5244c84c96a57c58a1e32ca58658429c24453b10617e2ba918a321c2425b8b5196ad86b0b51322843588310e32c9b87e16a49865a5e50c9991d056d0f1d250c9caa648c419111964bc2dc870d68985b92f42c2fcc30a71b47d88593f47c4fc9195d23e4e43494925e3b45752118615442c6d0a32c42fca592125e2c4c50a34d4e70cb34cbd0b685aa224748f89326a42c2dcd30614845f8c52f43c8f30bf324668a335c21e588bd0852643389790e19a9f86b96a16e70822d0f284624a51371ae538508b15cc2c47097e21e4bccb08b30c42c7397347c43ce90e73ecb30539ce41c39cb114f18c648cd2a619a618589a62ec39c5896608929c9b0a314e368738be0ae90abd8630e121c294b111154c5d8d30e726c444b30cd22cbf09b1f42145393268850822cb71763c91f19239c598a308b24c284a510e176428c31a210a5e81e4b72642942ccb719c17c5088b1b42dcd30611365f9b617a2cc3683c9620e741c768b7324324a31f610f2f45f9d2166688368bd264294c305da0e26ca10870b7264d30e917e2c49790716e2cc2c4a335c16e3e8a1106444438a723e3a4598850a7294518bf1a230ccd026962164a18fb11648c8e90b1a61f4a28931ae1064c8a710a0f2264b711f3846186196616235c5b97a1322f4e705e9327686b8994bc4fc5995d0da2f44c8713a42163ec9b16e1648f8a719a34c1c54f18621ca12d49f)
(br 105
(k 8 26 0x5496e3144d8532d614e7493723a5f91912b52c3d943226264498cb0bf19c858fb0d11e64dc32d4b2562cc9f8bd1b61eca6a3e286534a590518a2642dce925c50c858b31b65342fc9f2725ac5ba8a1112d417e799523a42dd2126e0cd27d0b0f322c5988f8bd44c658fb35c3447985cc2d4cb2dca915f2b63a44d9772a65152b0f33140ba5497e16e6d8a78ce27e17e6889596e4dc2dcb995217e6d913286438af9860d20c25092e1393cc5090b12b4849f8db47c22c4c9ae2423fa0e0b52dc5086d11a0ed2d44690a166668891b63145e8d104496a3885b8a72641669c88f9da36d450f61b69b8334b728ab485ba9a17a6b85389d8ed20a5ac5e8db2dca491f21635c3d9312a435c2dd4532a5849a8d117a4dca491f2aa314a6a4218636c5491f29e1868288f98a33468a0e0852dc7094d2222645e89b0fe2cc6b8d132d0f)
(br 159
(k 9 25 0x1b64e45289b17e29c468b31ae3ec2ccc522232c294484851ae284bd03094a0da214bd2242942cc6290a2725093513e35c308bd09b1ce35c3a4a719641cbc8749422cc2dced1f63cd2113911a2f47d93d1962cc368613848b0a51212f4d10b717e1b4438a70d66241e8f322c7da420cb4844f8c90ce52c55266504688bd1d25746b87f2c436ca48fb1a21972dc689350be19d3920a3a4588610da35c4f93217e27c1ac8797a28a32c292462da1c2a293d222b9842a3a166474889ae1662f4768e11124745523223a2ccc51391e639cd12621ae43c959370cb39c8c85b9c22726886b9e613e8386b9d223227d1f0b71ce62aba1662f43c92f42cb5041cc91766d93716a31427c852863ec2ecd70d72cc5e80f93d1f63445a8bb0be2945993620e458324e732c41c3592123a48c7694e17620e73a0a1061960d64292113b10aae9490db47c5756b13b39c31a0e35c9793316648cbf0cb18a5082fd6921648c36c5d94147ca58e720a2644987f26e26c458cb09f35cf30a712f23a7389f4c44848281f8ca29c242648f31b629c9b8649055a4514d717610c6b0851b69c86d8b32943ccb503f2f423a5988b2665849a96b29e29c838b0af254cb28f316a35cbf0b99772be2c47394516a8792b2a61b6c18931954f4999050863cd5d10532a0fd230bf25650c798b326e4cd310b50c941d0b2dca909197e2ec2d46893e35c498c916608b41c4f96216a5387998a14e41d0b0a14142fc6595210a444438b31766d82957108529c0c4931522669084599632a415112dccd)
(br 195
(k 9 26 0xbf18a51429c514ed24217e5b95213e2a85285d8ce97e14c21ca72a42fd4b11a1da5085398a42890ac22ee29ccd09f14e74847d210a327c524e914e2ecc306196e5984f8519667d8628d7136114748c313e4c9110cd0cd3a439cb32d41d25ac538d710e57d211ce302214b70599d2256674bf19216e438530b526454cd708539c3a54f2bea284f89917a8883682d49ea1e5044cabac484850f2464dcaf965132445610bd1844856903a52b484a490b0c347c918d11f617c4acb317a4449b8d753417a618b750c4445b91f3342565f84384393720ec0826d812fca499312e18a538d71665a86199a21e4d4790cd63418a4291120e6d8d10c25a5570bf2fc5b8a516224c6287114264d071ae3ecc18584b744c2dc9db120c92c25ba9e16ea692323e16e4c8b596627666883a865484f8739862dc539e64585f82dc22cb55142a845887124538a329a4dd2b062344648d71760fa1d4978bf14a384429661d221ebd96123e5e842b1a1112f48f85f17e0ec610e296a3c9690b336c67)
(k 9 24 0x2c4748c312625c469211212942d4a11213246b8538bb2d62d4619662423a43a4c325e0ed41d391e64444c9b618a2c4648b5132a482dd5f25e186838c90e732c5f85a8db21436d114cc1923159d0852cc5296512132cd89115a42ec524d714e48c628bf0b74cc658978bf3cc285372d63268f86752f43c1e6a1b021b61b6b99330994d4b691d27a28a828a28e227a5a92b33e5bd0715325656c978b317e1665b9051421ce658d74e4a914514e36c4385393e242b486daba48c9b8b311f1962f4d709f2144dcb711323e48cae97e1732a6838fb0674ac9b92339c8883b4aca3e4dc9089bb3a28aa187da9e28a14aa796b44cd989b91f35c2a6768ac9ce1ae3e96d0bf674708a51862864f9b35bc27c47cc312b2dc9bab69c86d8bf1ce2de9b8b72162a6838972d2db854c6b849a9e2fc3b4c315b47d07090a8a749230994449b854ce70b711a6b8e114f4acad9051da2ba53d110e732c9b8959862a691a7227a5156943c50c6b874a3e66c6582dc9f23e7388f9532fc7d87489316f28a83a560d727c47d073cc88847cdb31242c41cbf2c22cc7494f2223ed3b24622230d071d232ccb873a3e9596115344c54d4f08faba414618e11da4d4af95360c27c2f9265acd98a9883a762f4319b335e24c5996b56c44cd709f1aea18739e63ec2fd234e444ca18d7166272958fb13248c7989721647d376ac8b))))))
(br 43
(br 96
(br 109
(k 8 29 0x368852bc3e85119224c55d110fe0ca574b108541c4b54526c9a8750f247c698578b12660d48893e1a64186b98a21c7384489f2fc2142bc9f3442c44f97613e6184f8419ce4445792f16e55cb290508943c6b89b03d1ae0ac688da4749888599a2ec22441a964b4628a58f22f4a30628fa5984d83f90a11454c9f1a62bc5d91f17e2cc418998960ca0f84588526e8284290e08526cc50589129e84586a136498a185f8d622441937166314224e709b1ec214af0af1f4224b70af2f4ed08b28c17451485344a9)
(br 104
(k 7 21 0x5f9e6658b30f32fd1f0979e6b684293614647d0f04f9da9182349f2ec47c9306d0aa8e8329861f4154aa95e1134d4518bb08a4f49789b11a5944297a13e1365787697e2cc2bc7d09230d1111f0aa2f4618851521f50b0990712bc750932d408a59832c6528c1944c95e17e8e85509930c28cbd0ea2d4e70bf0d61ec112768e7116438c317a06a5183688e1129e8b505f955224750a32cc2648e9525384f88d126214cd)
(br 89
(k 7 17 0x10b17a32c26d111861214fc659e64744985a9054bc26c85a66272574939f61ae26c3687516a4f8799ce2ae5785789f2ae39c5b8b0a5e898769270af25e7d88894e1da548c311d2d53d0e714e35c2e9571e62d51f0a90996a455d3b106132628750a61325a85a8451622a46496b26221c7916e1fc998d4976334bf)
(br 94
(k 8 22 0x1d52d5549f9850d352c2ed131d223a828348aa2a64448e8c90e2ac8cb214518738a9a3a5883591a23a22cd4a92127474d49492d423a358d721e47c329522a62d44593315e25a9f88e9d227ea58550fe1d4898fa1835b4a58e94d42aa5b9351651a4555bd15e43c6b89a9ce1867489aa3e16539c7d0b51ceb6a721f647c4fd4f2169889388593e51c73839cd729e8986b8e74fc29d050e95640d630c69b160d65b8e70fe05a6b8690fa25a3245b8695545a8748d7595071611ce414fb0cb14b3b452ce70a341c3e85494e42c564a59861ae9f8659a621674a3eae85ba3a0d23e90f1ce0a4a397d554ae9bd04a09f3ec738a31622a889085564584ed0beada328c30b721e859a90a9a0e5ac9b8c31f60f6a78e71071fc578578874bc50d0b0cb4ec2dc2bc8b35c87a0a0b729c3e8a31d521)
(k 9 28 0x2144995d21641ca493b1ce47c9396d0f625a518cb10e34c4187689c9ce0e72dcb11063cc698af29c41ccd07535c61842c4f11623e6988d0452146481ac2fd0b574b70c2ab25b5390452bc2b2ae82f96e3248583928621c8e92349c26c468589123b4234bf21643c50cc908522c6d0ed14624c3b49899635c5b89c95e324414265112c42bc76a6628a3b54b0cb15e2a82fc991141466586932a4c4a288316e6181945f906444b510712704b21c4f11622420c4302d4cca74d42969f89aa3e1d252c5889b4b48e861a1626a6498d5244fc5f97611a20a5899a14e14e3287f26a0a42683523e1ac368c90ea1e6588710c920c618ed1868f8cd23a53c3591315e4ec9992321e42c6488f9f64fc82861a0e21443cb71d24487687da0a9782e8a70ca4ec1a95d19a21c9a88b0ea1c416c648931361c4348af414859ae0f31ac4184194e214bf4849f10f14510f146a49230a742c9793233a525331454e40f24c91a28a0a618a0a1ce5b8a58b114539c5b92320a348a491f21e28d310b111f52c5b8af25e3e8388c51120f4368a5a922dcd29390fa2bced08d2a642c7387d1a63b4414a71364f41fcb715e224429162e68e96915d2624f432479aca14e3b499899414414c50a72c43e822d0721e2fc9d91f29aa28c18f323a414988da23e9c94b07d1392652f4fc4bc9e91f146c685189f14e2dc64905196668578c50af32c4d843a0e0d641c7693e18a518329a61923341a51f2fc114629ae085224b715d15e054368450e24f45f94f0af1941f53316d3b444a6a1e61241a86d0ca2c43cc738d721e47c691454e43e9610e71265b85ba0e334a7484a9)))))
(br 150
(br 109
(k 6 14 0xb71c25385f186458429a235c4f85299217a738bf1a61132149a8a51a621e888b72bc3144e47909f33429ce114a2fc334b70a30926983e8e211124cbb07d3a4b10af06d10a324248751c25e84297e14a3c89f1a633487)
(k 9 29 0x19a19a648fb24e3c8459ae44c384a307134c5d9870791e6a292f0d21e6b8879a3a2ba669490b53b48587089930c294388992ba5c4a49122c23352107688b10630c518bf0ba4bc669451e41e5211d20d4248993249f0c915e4fc9b92720e444438a716a34c22cf30e12ec7390a14a112578d30ea194418871ce29c6105893e29c6983e96a1465f8579763684298a08726c5f85f8f22229e885a924d45793312626e7d84ca260cd2fd1f0bf26a19a8591314e1048309b1f42c4294cd4843346b93725e5c42d55d29231485921584b314d0af1060ba10414d210724492f0c92ec628448d24289786215e2c8648e252c22c2bc9f19641c538d716e094188c31667484fcaf264214bf08914b2649b8d720e30c9a8c51662bc3d89b12669829c8e8af0663245b89f0c61ac028750a7384388a52424283126a518708428af2962ec879851853a4538650653843a8c2192628d326a2a806911c9b20e3a4388530f621c3b43246b28c18c9f08916c539332149a89223a294708992725249f9111d22bc4fd2f1ae30c384bb17e2226982bc650ce1d4aa8831d20b4709464d42a87a2c410a4584d95e114588749c20e2324550b11d4598c50550b3264a30a30a3474bf10734c6d12f14f54c5f87127e196a58bb2ba25e3e88e8932c454d3927a13e2a84c9da1328883ec518a7126308b31da5848f9c20834442a8c311635c4f91f14e41c588b31121c4e92d4bd0d307690a3247095e334858699e6132598c30af16a5d8a382ecbd27c458c341c10a7089c94a17c9d84c8af32a3b4618c90da14a2d4e1554bc91d28a2226684f962132598bb2fc41c5a8af0af4fc979261362d44282f97e146444af19365428d1d1275149a92139c3845289ea4e674668b116610a4c9451762da3353929cd1))
(br 105
(br 102
(k 7 17 0x16a2fc538a288b2344ad3116e35c7487991217e35c4b8b742c5988790721647c3c94955427c468b74844845b8b341429c4f98616662870853a1e35c9b8b50b147c3cd1d2161393cd9d0b741ca48588655342d56118a54844483a3e43cdb)
(k 9 39 0x12b1269d8bd0833b4a91391c42a4cb29208f97e2f45187b196534388d705a4c42695220a1a8511311955d1f61550cb2a476959214d116630c7485496243c6b1e6534888cb13e3a4a18d70a947c83854a4e1529f89caaa25c47d4b0850d42145b87b14c2fd4110b4145787f0d12c47d8c35941072f48510e42c5b4288e95742688d00a0b4349120ed2fc388670f235c4b94d2861fc4984999622c5746513e4445987096230c7488a0428d22c4064d14e42a5551661e41691d0696549905f89c94e35c16e53a1e2bc574bd06b20a998829da548328792c4618b360420a798da0bd0992fc42ca714652c6b89715e49c3cd950bd32c1685ea3a4c4a90db3a429c6d11a2cc6198a1da17e1a55d2223025e8b31b62bc6189c9620ca5b8e91392242244904a2ba709a932a564988d14d42c4939712ba26c4b94927e1b4598d11131554ec658c52625344b865a3a42c799430a717e8f88293f18a345270f308941c870ed1e64fcd70cb2cca90853a461a8a1072d28290b22229c32cf30da22c6d8d11d23845b83291217e3c8b31863085e89f1623447505988727a588bd1543ec5e8cb1e64cc9194329235c0ca4f95931e4445e8551122bc38a3e03a9c29c8f341c2653731a0fb4e441c5e90e4dca38612962a429d1f2464cd2b079a8a4d49e9233444445b8bf2663cc9f9370b2224918c510f32c29c2245f47c514d70f32a416e5f91141c47d4b0713a55d07093e3a4b314522214e2cce12b22dc74a162229889388fa7e41c598d1474b5105105116a294d1660bf2a44506a1c4174ed0a912428a5f8da20e628fb18606d1b6a29a20da2dc3d0a28ca448368769522dcaa94d3521f61a4768b7082328d1105474629592f41a2368ea16227c458d107a184598b70712f4ae8aa3a521))
(br 159
(k 9 32 0x5f90a6d86d845a8a20c1a9271f64d4c511235c2156915314d2dcbd09f3243a4578214a5057a9e49c9b85f20e6496e08522c6d17e2e60f2539761d29c86daf21c461452a660a72dc578bd2c441d2f08b192768589e63ed211050e92f55d13916e5983e8d74442f44595d28a4c8a289195e484d105e90616cf313642c6883c8ed27c738432643f93107e0d22f4218a60cc2fc490be41426cc515328648c9987d0f239c3f8ba24620ca719219249864b7e14a3cc879330a5344539b613224c9c8a72cc3cc599160a718a8388397e13e799312142349e8798a65784684ecd710a2fd0717a27643ce715e29cbb03e9b64f49790b25650c4293324617c64835c7d2ec4c84f8a71ac2f4429122bc29c6b92610a2247103ea762ec5794a2cc39c1ac9f2fcb72a456483888af24dc9187d8e143c24ced1075b449c564d147c4f4b30af31416e4f88b14e24c22cd110a2a43e88905f95234444a0e52c42c4383893e2cce905e9590b442932ae91d054a0e10a4f8749664bc264930a5345452d43cc27cb10d72cc5f8548932d42cce90d729436d0f08b1d2538838c514a2d424ca92562144d93710732424cb31b614a27c5aa225b8598bf344cd)
(br 87
(k 9 27 0x4ac504958fb1da47c6294d2aa30d39199113222615694cc27254854a3e444c782555c20a9cb7a0db2a4b3079154a48de94a35ce93121b69c96d17e0a536c64a1e21e6591f05ba3a50cb69954bc10a5e9ce0791542248514e518c28ca143324750a53b412f324850923325e9bd166235050e73cc4e49999514e3cc2487990a54822cc925639c598c330252c1e51d20a4e42c8a93140ea1c45504a294468491b62a4628bd2c41ac7487497a36c6187494a35c1f4b11523cd4d4842142149c8db3264bc9d9330db3cc8795755495816251a422cc64a0a18ab28a4952264888da17a0fe528e12661d488957162112194a9132688748a68250da192748b148409e2a96f32c39cf30554441555718a3444c84e46d2a4272739114cc1ea6a28e4ac4f93b2464cc9b92f12b3ec9e8889a25a828610a5b86da9a6489a9d235c415810fb52c1125b94a0899f65e8e21f6618a717e0e9146648c314a52cc511f2cc2dcb114723e798468b317e4bc7690518a124538852a4214d14845a89922255d87)
(br 195
(k 9 28 0x13e29c584d710647c3ccc509717647c628a5162675070a71e666829c9f3a427cc30a91e6598fb0971ae4c827ce92d41ae29ca913e67cc494f18627c5d0923cc708c329a154a28b1192314b70b11b4242093535453cccd06496e39c850b726447cb50a684d9132f4b71623144c9232c229c418d11862d50f0cd14a2f46186696a264428b116674817a5b8c943c4b89f2d250c619071a233459aae1522d4668c917c8b15721e2942ec9083cca929d0708558429ce91863345a8b32fc324539271323ec618484c51a21ce6485390a30c4843f96e4588f9d20f230c5d8b311f35c9f07955c0fc4288f926668908c32fc264c49611e617c4f8d1166154c68433322fca196a5182f483870a6a39cb596123a48c799430c547c598d12d4a685d9b61fc6702d4a49523c8a30b53342fd2103e9523a4448c916626ca08cd36c5e8d14bc28a648a717e146628a512617c4853b0e933447cb50b52641e49791f1f62649385521439d5d17aa5821e60430aba24cb511a264648a50cd634cc94b2d236c1d2338b72cd11)
(k 9 24 0x181104ac8b310a0b11e65493d16b2dc324db1a22cc6184296a0a22a8878db10e4f4688c316630a8a10ab785e8688991964acb518a1848285884b1c22f47689b106344a90a916e4f8658fe15947cb30bd36c514c31131b62947685520a6ba721ce2d45888505ba72c190b1660bd4e4588b30aa35d0513936c61b120ba18a16e6490a5ac47cbd13d43c2aad2272264b59431e61fc598d119249ca28da21e2f4599273a5050a63b45387f37a17ac68d70aa5143685118628c5988d0523a435c214b73240644b96228a2d6aa9e620e62a4215b1861f45390b1c22ccb896a3b44f4d10b21843f8c91ae5a493a2203a56b49ccb1ce35c5a421521186838878839ce6d82fd4547c3a4b31211352a46d8c516226424cb31c422c53c8523e3a4514c50992c4f3099a4236c53d6516647c588994bc3b46288e9622945149990f1691c4939522d65982cc8b1622a45296532c1741c445a8a9a8b59d21525ac615532659d0d897e2cc6b8a713e214b52220a947c2a4bb13218a4988d12b16e36c8b11f27c2fc4d0a91454ac9e9052143ec9e8c32cc0322b6619164bc7689f1763a442a420931868394a09e3145393d11a0c4c68bf0b22cc28e709210a32d64cca191327a2cd052464bca50e11625d84596a2ca57cb699d2aa21ead88fad66345992f27a5488990a65827cbf27a2964ad6525e36c2c5051da2142ca222421b6588b51166ba720bb1ce2cc5a8bf0922243ccc51d24854514330c484db1271e65891152479)))))))
(br 50
(br 109
(br 96
(k 8 25 0xd7264448c50ce21c2387d2625b8cd22c2647b1624bc2724c95e16e0d22145e85e96e4c8a395e1121aced0a19da3a46b8871529e82dd531f49b05495e8f87684596e34c4286710e3f8549690ea3b43e87f17a21c9e90615e688112ae8fa1394d49910615e438710d726c574908fe3346883d9da112828c528c1ec2dc9917a2143a8af20a39d330a310e2bcc30a32663b4438d12ec50c448224830e22bc5889b11f2fc4f05b9321b84c84d8d6548a18870d42fc450a49da238a1a6607513c4c8a93441da8fa962223b48509b13950d0506919f1951a49907f1042684cad62ba9094b266154d71761526684191f30c35d31044b36534228b13a49f)
(k 9 28 0xa9a6a20c5185911635c4d9ad2920e25e95d16528a688750fa51932588d717e27c614791762142648b0aa1165293d0b1384264e908565428c750bb5142bca38a734c1a64296e9685288b1ae1f47691d1a65246889917a4f4ae9121c230c6889697ab489703a47d2ec1e83c97e2f43895d1163b43a8d110a908214af16e114288a32625743e83e8a5262574888e117e9a8750bd12d384748754e4384790852644b85b9a6132ca8c3099176a28c210a3a414a34d4348488a0a14514a5b88594e52c2f4878c325e35c529461f43f92104f2c42a8538da0a7214369c214e5d829c851d24b85b8a712e1d4908b15742c451ad2628314d70c50c529c8b23e27c3088916216e61c1ae31470a260a69d84b2924c48f90b0c64585ba463ccbf08b08539c878fa1e6a585ba6618a9789a95e13615e4c8b710f57422d872861361a43591f4843684592121412c6b8fa30e5392f2964ccbd025916264498a516225c4f92f0b735ca305b95e24c878bf10639cc390714610cae97620e6882fcb72624cc4f93b06b35c8f88316217e29c9914a51457827cbf3cc4984988b29a50c3e89b3142fc5f1334bc29c214bf34427c838a512620c9b97617e2dc2648324687a7e17e2765b89f1392242f89b0b72bca685ba8616e988930bf11f41cc50992f424c972666995220e51434c9b8bb47c34d0f25e1466b8550532c24f44d91128a24d3f03a94696854a0a214cd))
(br 94
(br 96
(k 8 30 0x2d6574918b696d2c4a72865187f65c65dd107d306be891aca6c4a59494d44d41902343f8af1247d1d44d4691612da768c1b1a5344d53d07d21447c9188f95355c5950f22658488b5214d214619432227d85b8d72722a85b829c8713e154e713230c888ed27a1c4b507396e1325a9494bc3b429cd71613ec3f92f21e2bc5b935286828b693508b5747d9bd0ed47c5b8b68fa1d4429a5292535211052425349693326a41c618af3a41f48897d16e1d4b290f23e69434ad20851862d4c68d327e4451f107414595691362dc634738c6a0a4bca493d29aa18829f60ed50c9794d1621148fa4216e43ce95645744695721e2d25494d2662d531)
(k 9 33 0x2bca310a2dc444af0cb5246b85f9814d47693210a5385f84294627ca58d71da29c5905faca2bc9a9a22265d93d13f4bd2d18b4145755916514e414692620d209b24e42a5a35c858b73a420a30aae90a2647111118142c8e8aca0ab4815e968b9aca2ec9b8e72d24bc838b70b715e359312145352b0ed29c9a9c225c0cb27c22cb710e1a43f8431764bc4d4af1d244874a5a34c518d148425a688970e24849a8aa0129121b45188b484748d70b26d44c9852ca1a4888e123416e968c31ce35c3f8a715e16e708591a61544696924225cc50c5135264748972c45285951d0851962dd051335345f5212920966288e94a2ca9a87da5e28e3eca7825c8b0d63ecb713529c97933292d283e8a703fb62114d292f0fa29ca48d23d81f4851490f4af1651ce4c82266b96e1ec414cb23e3ec39cc510734c5b539262ae82188795e48cc384b1a63684d9050b74c424d1d25e294a32a43a83e9531a21a29c89c932132528b69c227ea097d2b25844d4e910b246384c313523e48d2b070a5a42c4c8d12b22bc8f83d6345b426c9916e44cde9ad28254cda98531a4f4528e10aa5f4c09da1c2a487489944498843c3e9ce42c499130a92dca593d2c244447d590e22227d88593f3a40e274a620492c45506b11276aba1ae56cb09412a68e8438b6a7e63c988710aa2bcac8a92fa524959a54bcb5))
(br 104
(k 9 26 0x28cc10bf15e4646688512e19a518d31262225891d1ac1f45f9521da474bb07d12e24c578b128a1c4b506b0b52c50b07d12639c5791125a708196359c20d6888f31da1c44c94a10b13528c5398219641d2d17e4dc5285930c6094e44c979210ea18423835952334474e114a1c24b82fc6991d3cc3a9111ce5a85f8e712e2144384716a518b48992bc388294b51f439c5792619a384bb1492ba54c9b8bf1352ba96986185304264853b426424ca90e258af216954ca29211064fc999372464d4898a6a562ca27e9689ca6a514428a29da1525285da4283842a1605aa6a5153930e29c4ed2d2422a4a993f39d4301fca70ea48c3f1963045a83cca7146438bb0f30ce4849705894e4985191623a1825385f9521524c89596214e9f853a8617e8985a92625ce705aa7e5289a92125a5789689928a294ed0a719a2bcc30f30f326a2e87d12e21470841cbb24ca395f2220b53847989734c235231320ea22c518b51621f44b9ce27e5286595e1452244c85512e4743e8a511a7683888e91a6193e8f8578889621965491d1da2944b8830c130c2bcd30b543c5d8618b1384fb)
(br 79
(br 159
(k 8 28 0x1210790999625d91d2823b45385b916659051d210a5f8491325246988d2ba0b11ce658d3296214858798831ce5f853a4231648c4c8f315d39c8b1353ec3ec4c9391a65783e97629a52879a0a548798da0359364c83685510e19c579623b434ce10d32a45385390a1d25d8930fa5a90643c8c9312424443f90515e48c3392f1d216ea18a996a3ec538b591f22235cd30b59da50c9199624e39c91a961ce29ca90ae9ce99844483246858319361ce10b2646308334c3884c9361ce4487f13b4cc39cfb1454142d4b72c417e3197617e17e278589ae2e66585a9da2dc2fc8d0ed2242d4850fe16e459211112bc264a92661965d9e66084694d0b75742a54520a2147486d0830f329245982216908748b7294cd)
(br 149
(k 8 22 0x3a42d4c15dccb0c12c5390a733452853b0e214548499760b6106a39a60d33cc9747c534b70608f347c5ba4209ca3e5f883126282658c311f4745b83c88b3a447d4322633290a0e22230c588b50c36647d1072ae484af19b17e30d3314525e2dc998a94c40b53049189347cab9330c14c44c4b705497e2c8608b550c3e8af12e7385b923222136978d33ec1822788712e272708cd10a2ec9788891f3b4578ae9961f420cfb05398232cc30cb186334a51312a4295210ed39d0f)
(k 9 33 0x39c6904b2465b4a6887106589821f45191d12e1ae39ca90da33222d810ea19622ca694a14f39cbf08b1ae498798939826048990f20e4bca68bb2660b74148794d25e474cb3344146086934c126738b119a1f4b587547c1e64585fa0a2682d6798549ce25cd88d35143a8cd20a51c5a91d07224cb08e929aa482dc4e4bf224738d71460da2dc8d176474a687d12625ced0ce060a0a22c304ed1ce20a5b8e90529528e8d30da1d5212bc7091108908b14e41c918e72ba79a5a30c24ce107255c9194b11a2648290b0b73cc5187d2a4338a28a29a65a8574a961c0992fcb54b434d1902a4690e24447486714621ccb1fc5145145497e528414cb1ce1a63c89208d14a548e920a2fc2d4b135c2fc658b10b50f234c44a8a19c970b71e61341e4b114a4b52105aa72484828e71525786588b032234384a51542d4548991b45143399f262624a692106242c828e90da1a4388490aa464ae88d30e23e5a97624e2eced09c9d224c4394b24643c249111c2414c08a70224643f8550da3b4348972ba2344c98624e2b244ca1a721da90888aba10732c878b51ce20c484bf5141a4a90348e71accf96f06b484578a92d62d488833abaca8258279da1a43f85504f1da539431955ac918458990645cd6f15e17e5a8799521ce858b112730c155110a92ed1f09916a16ac199f14539c828b715d1a4888278aa0aa594192966b822c4f20a2ec5a9d214520c2c4bf28e5248785f88339c57a6260a6a28a1520b71ce7d87da0a22c3cca721648cc1484988e91a61f47089916a59485)))
(k 9 26 0xa515d30d2b0d2614858610f639c42834842a4230cc10a721c2d49301d0c14845385914a468438e917e2144b91d2863ec3087920a28c578a52641824c89311a146738da14a708384608990fa18490a56242528cd11429c3045a91221c4e4af1ae1324b89088d12e7389c9213a42d4e10c14fc305270c29a82725a8c114e8f84ca8a186878b709947417e5b8879da1fcb792323a385131452941742292e5a4828518a74846698a1ce3a43e8750fe1325f93d11214e6086119a414908a31c22bc93a9233533304b710626c5d8909ae21622c518832265f84b98a07b2dc859a609312e828c63122c4518c529a2651d16a25e4156506292643d2b04ad8d2dcaf05f95e15e32cb716a5286089a13f4145f8c10d24284156b2da4f4989212561052dd432c25346ba461828f841c8e89aa1e5b88eb1214e42869a9a47c9b8af08548c5284511a4bc8587b12e708264bf07932c5d8a310a22c57a9228e26a8f824ca7484318535072bca089ca6e15e9988f9452fe4cd4f29624226a3fa4e15e53c5a91f1652641fd5d12124c589ae2764844594f54c4845aa5e18a16e6586091616e6693715d34c4c8b50b50965f83f9761264da7e23e484a59051c23349f8bb0419325f87f15ea49e617e13532c8b09331425c69099574315530934842fc8d07da56588cc946132a4862b0e13511a459ae0a36645b94d2ec314314bf2bc242468fb08d5942fc8513250ca592f10f0fc2fc9b16a28e4984d893116629310934153f0fb1164dc5b85b8fa3144c83f94e08b1f48901ec314d4b294606420c4d04191a989827395214515e5b8c50ea2952d)))))
(br 109
(br 66
(k 8 26 0x27c5f95217e5387d1064442a4991e63a42685e9a228c6485e8c2458458aa21e3f85497607693e5d94216e4b8b309b20a2a44c8bf2223442f4a31211d26495e1420c65b93909a1d4458bf1e43323d84d8d23243a84593207b22ca90fe6283c8c50f66684c8359391461ec4c94721e28ea28b31da548e90bf47c4e49f0a7152578538991da5089ca960892a44ca0a20e29cc50b725c4e53319a69829cc509a1d41d48b15e0d20d2539c21c4264a109910e2fcc90a315e738358bd34434d3319a27d2d)
(k 9 33 0x1321b4888549924c4708791620991e6a28712d2534a182d9a6284978670f233420e4d8358a927c514bb09f5a4338a497e28a5898201d2a49089b34a1c4ae860942c283cc608d12b2a288318641c3c8839421e666847d452c4a582ead2604aaaca0f60da79a7203c9761426086710e1849e8bf514e92220fa51466a5a2bc450b113444825cb110e20c5188b14e3244d8609330f222c5b8e9332614a109739c579110974d4574710b119a9c82c48928a0c866a5a2a8b2916304a792b6f4d48c91a244c0a8af1662c48e89092e0f45f85d0d25644d8a1132614c09691121149c97a17e17e3c9692921546b95d0a73345b9351da132618669a21c43e8588bf08791230c668b328c3e92d0890fa344579326083e99219a4b8538aa9363845985512e1c45b87d2f4308ea116484a293114635c598d328630c5d87d13b3cc2f4c90ce2bc5082bc2f55d2a4698ae8dac49611d244427c3b4892224845185d8a91b499876a960da618350a906913c991592ba224710471d24c46b86b0f4174449592620d4598c35a4c1045942574d48e913217ea2a7209e2ec6989b12e2dc4c87d1923c8508c13343343e8aa1662bc7541417e07a4c8831e620e20c4c8e70fa608d32a4908750a91b4264a108b28c598c30d30a922ca703d19c14e2846d0fa9684d8992dc22c258c31065a4598991461f42643e8c316629c518674b4790aa2ec284cd14525e334b087517a16c7486725cc5))
(br 89
(k 9 23 0xd247c335112a60ba5e897a722844e49795e2b2c889d9d225e4b88896215e214cb07d145264b507691a538519c21352a628a3e9923441f4b52321d2708bf1320fe6b87094e1c23a86090e9588516a23e0e83397e0bc6883711f5ac538972a635c265193b44147d8d12c49f0cb1620fe29cb08af304968609322c2938d10a70ea90838a323142bc9ca0a20a5f860a6e21e6685f9d26187486497a17e8884598223e53853945135444d70909d2c88344bd0ea1744296a1422c46290518634c3085e96a25c25ca910a25ac09321ae1545d8a919a2146293312e414ac94527e2c427c9f992a185f8e93850b0ab86620c46a3e4dc618b507f444a70a742c2d5610b52968c83347925c21d3f25e2424bc4c86726a55ca49112565788592b3144bd3d13644c1322a51f11f0dc5a843a1644c2d86195e16a8884388e2142bc972425f82ecaf22219d050229321965a85a8ea2a66493f20a1824693909f3343b5210c12c4d73cc34c4587507f0ea414888a71a64e48d0793a47083c92d2c41649908b13b414698a125e584a69572aa5489d82a9964b53505fa5a5e89682090a3085747514221c4687d0ba154628a9304b70458a73045082291a26457857a722724293f15d10a5489c8f227a57581068a6a8583a93517a19242a5a12d304428a90da42cc50a91828c8aa93925a26c50a22182214468429324d45489a96214230511414214136459e62dc3c8a70b713410e29c33304305430c119c19c4d9761822644187d2722142a93e0e12846289916e50c2846715265822c9916249d2d0c14bc19c1994d2862dc4d92ea28ae888a6a5645f879159264564c115d47c50ced0716049889389b514628769521e627c978bd3842641e4a130c26aae8aea5a2baac97d2865150b2d4e7)
(br 104
(k 8 24 0x3f88385894e3681d48919a60888b0a2ec484af11125c0970ba5745d8a309a4b4b133436aca06a9a83a93226a308c9025d3532c2e95213e2c4548992fc29c1464d8649527082693e1c2578614416a4908578fa25c28c8904bc6b23218c4487f2262a4a6ada574768c92641925f899242ca864a8a07b2bc909761552f4908aa334850630a69a9ce1ce3a8588f61e6c396110a5ac4f84f81f55d6545ea220751f4110a717e8585381ad5b12e20caea222a43e9c210a2c44f99a1ce0b2538bf48c4b47089595e978b681697a1e8aea3215e29c3a9821628e82c44b5144b44b4d3152664608a7174b5)
(br 94
(br 144
(k 8 20 0x41ca717e32c4d83f8588322a8389d225c5b48906d3241924590b0fa14e9690a3b439c608d31da5483e92d1622258109728429c2a47d0a91c41b4b11360aa5b8c31426283244d93518629cc51352c44f87d11228460b522aa2146904487f146428bb1a61a4748c10ea2c401ca118a18a2dca947407d2a53508e90a0545f8ed186224af18415e998579f625c6b88b17e2dc5545188921428428499982ae841cc1266214cb0a10a13046598610a30c3248b19628c610918b71ae25c6188922c3d0890ed2a44f93918a3ec6b96134d05)
(k 9 25 0x1ea0a1435a4a90c207a3a94926a2d42dc13e9f83e9162fc9e8b68c60e2ac8169320a63d96a1a448c51a0a2223a848d05088a0a5656d0fa3a40fe5b94614b28ce7022a4e42d0704f90e22c588a309e1ecb093714e24e3f986608ac87510716e2d4ac94f12347c534e73042d4bf2ca16e87876b028993f2dca586109e1d45884f99616a6b86b95230c2a4a70d21f43a58117e25d3307b0b522c3a8b10d21fc46889196584a69c2ae8548631f61525346495722c8994325e4447489912e28c8507b1ce628b48a326657832d690439528394d132284888752924d42a8b534c554898af16b2826949997d30a284339353521529f8448a95750508547c2a4aa9da20e28c5b8ed13219c6998a1d4314308628590865ec53aaa152cc8350ce0d6698428da1d4588a126a47ce1186a792723e4cc2191308b0e27384526e26a3b57b0ed34c65c538ce5f4c28d29852ca56d2b11f4fc3853d0a3266116939135742dc7691313e9192f13f35cb50a716235c358590c20b4509350b50ea70a2214e10e588a11553916d10a1861d4a388b1d232458a3a0cb474d308e8d34fcaf0b1182ae8448978d732229c5784b1861c44f96a16a749a51323e8438af22252c5f8a9b22724748a71162c43185d13e1684c8a71a42bc22ce91da4cc9791309b2d4a48c31a632c3385393e14e2d47d1621d2368353841c25a8a70fa1d4608b11141965a94b1866a48e8b71c2524348e914e2a81864447d0b747429ce127a154b534a614a10749361b429c991866281d56d0fa2bc308c92963a44c84586a1a47085518a9a853c578712d403e3e8ea16a4c8c91d210e508e101e9160ea439620cb22229c8990b38421ca119226447d1d0a74d4610851326285528d2d))
(br 79
(br 159
(k 8 28 0x32c7492f2b21fc90839246444a694b1763b4ae8af16e0174995142eca10e252c284a90bb4cc9188a608a489a1523e8189121592ec648e122252c748af16e468768a114e42c132a294d2663cce71d23846482596248c8884d16e28a9686a0c948429cc125a06a5889887d11a564908ea2b24485da329a82ec698192661127d9824b4458af15454c2a82908a1f47d8a7176176998f30ed2bc918a29a6192a685faca082ae8990894b43a90a1422fc1b5354e43245886490a668358a11161325b94b0872ec7d86095e1762a81fca132422c8527234c1827d8992c4324918fa16e66a0a0d620c7d94307e3cc1e413c871166b86094e1627483b4d32841d485085384214a912d23a1ac5095e11626c4296e1f42c452479334334334852ecb5)
(k 9 28 0xc10bb0892355d0d25640e80d0ed11630c4c8da2ec2e85da8a0da1c4988af1140d48295260a6a20a5f89b09a25a6485b8af1762243a8791f4114a110a5a42141f49b0a21762e96109a0d45146b25a34c1f4ed26a0f31f464a0e1524683487d11a2082686b2fc1143f9860a13049a94e116514b10b11862fc751353620343e95d28a1da5082ec5b8ba1d4ae8b1414b085111a3a489484142234c11da22c618e10fa00718632c28a422dc5d87d11a584890831426492d0c92145507d1521b4a988398610a698bf0ea4b44ca7228a3a45186b0e22bcc08d72721d4ae89912e30c5089b10a12e5b8bb17e5a832c5d8bf152908a716e3a4708c92ca4444292d1622d43c99a1ce15232c508b71924bc5d8c319d1e45a94d0b53a5452661e64840a9114ed22617ea795d09a08a4691923e17e5a8835147d85088920a4845398615947d3504511a1d56907516a5b8a586d28a999820e7414af06088916232c53a8a5a44585ba4228c0c94b1212bc5503497e3243f8751452ec850b511f22c2fca915e2ba588a2a5e9c850c4da0e2fc988e90b2654a79410fa47c5a860a922a44299a1935143b5212722d4d3169276226a28a298619c57857a9a1864c8609f60b7515351452c43a87696a18653c7d8e74e4304cd0ed19669890873a8a538b783a48b61d5d43d2b))
(k 9 28 0x4d8c328410b1d4c10e223439c991862848887912e58830c589823144c8a11ae5187684d8c51ae32c3d9111c22344ca725783144f15d28c888af132164938972dc1e439c5395728a444c11ae2bc7484193225c70a6a0b13145506b0992fc6186596e29c188ae86590e4d4e70cb1ce4b89ca6e0fb4e4af2d42fc264b70ea414348e90c53843d84c91a222a48224a12bc850af18412e3c84190a1ac3687126a1823e8609322841b442860a6e4fc308e726a2641e9572bc6b9920bf41c4ec9592132c0fe659e61e6c38a311208a5384386a1343247d0e2798e71061f4908a111208a468470e717c0da628890fc0d4630450fa3d8469da0bb4d4c90bb17e8282e8649214d48290e14539cb580d2161ecaa8ed07a315693042fccd12110e3248509910a1968292f08b2fc348971420f60a88d13510c6696e0ed15526664889214ab865a9610ade9992ca26432c709554e46b8909820da9a8958c9314305492bc2c432cb718a5a8234450cb41429cb52922763685a9421321ecc503d2bc414798892463b48534c2422147f0e21f4538429c22dc384348d611a9788913603596e4288910650c5087d1923ec6b8c121c2dc46a6a1162dc9a8d31824c89a89a996a58cd08314e5888f8b719a10e5083e9ce32cb507d2924ec918c11e610aa193114217e4686906d2c4284e719a3ed0501993228e48c22cf31da334508d262a7e54813cc118a1852d)))))))))
(br 155
(br 57
(br 95
(br 121
(k 8 32 0x15168c538afaae2a46694111f2b45189c93623e57d8b1a353c98a46514bf843b262bead857d232729789f9355ac5b88fa7615a9e94b2a641c36c5a8124ad895246d4933296768a71a230c4886899a1a23a93513364c4bca5a7627e5ea3a13318a3a51d2823248396909530ca78611a204ba8a8e9da4f4ae9512729588e92b1b6544a98e727641c9a94541447426cdb20e344a888fa6a2dc749032723252d04291f36ca589c8b52f436c9511f34418ce70d113547c7716f4ad1306b15d28a4ec8286116a4e45494b31481854881892d484a8be26a318439ae2dc1845b8998ea1da9d9b61922455109110a688b58ed3264ec3aa3e8c89a92f2be1ec9d91d20a524739231761465e88710a30426a7494e1124d8b109534c40d1f232162bc8608a72a457d3f12b2665b88c9535ac47cdb0c90648b2ac91f3444ec2f88fb2615a3a90512a18242898976464a88590a92942f4b73b414c3d8d335d21)
(k 9 28 0x22ca082cc853b45a87b14e20a9ca4632e8996926a54444cb512e27287854a5e2aea288299a2ccb70db52455c2b52f2466189c8bd26a52c4e5051665185b8c3116968518b493328a2549687b1b616e89aae5244894b4741da878db10f544ae853a5a6acb588b059d2d55d1d296414699234ec2465b8c32a24642353311357428d2d20a2544894b1232564153939c3b44b87696e28c6992d0d3574a788b26644d2101fc66a5e618a510a23428d5d0c336c998ed2421da5893f11322c25e4385726a2c4528e72a51f0e734419297941152314b08b121e21c2c51f23257c6d8978b53b41fd7f2768188c89fa3a59436d452962c43b53b14610e819310ed4b466ca9a262ae4b56b1611ec3b4ab92d4e418a9d9130ea2c481a4226a272918ed1924cc3d895afe232b58a315744c22d05145484e71351625a42c53316a29c4d49c9da28c9da3e11a40c2ccad1b61ec7387712228c4aa5e6086186d92123aa9836c3aaa640c2d4b106b4bc698a306a1b65288d08b30c4d49114132436cd106b2420d6a9a3a4cd7911d4ac0d6818459b626c31a5a1463445e46b38422c40d2f2be2d4a98b725a8986d8c310523a73873a2622676896a1e50456d2f10f40c2a296a762a699aaa27647422cc12061b49c8a90c336c998548791133043a9da2564ec8ea8214615276992146244510e71824cc8e91314643c64a0a1ce7098a838918918a312e4b52116e4ec1168e9334ac978619212665984592312e2cca992b16e4ec610c3116648438db28a574a79531524ec4586b2560fcad93325a47d030a30c23186089ca925749794527621505045a3a23a61a0e1164b45292f1c2878619232d4e9))
(br 115
(k 9 33 0xd61732dc8e94b25a50c255192ca9f93d33e53523262232358539e665c4fd6f0b7324474d70774cc48cbd14340c64c4388295f41c9d8f32069082994302e64cb794d0ce22c8388c96e4c429c6b1ae8584ac8396e6d890a5e3ec41c7b13c4d83152b26cdb0ca5049a8631c23245e8530c2224a193314211254a7e17a5a96e4bc7d8d71a22443d8870fc4c44bc29e90a462d436d0713c2646b14e09e818549a20fc41d7f2165184cd4f13689825611a60a66244a097b3466cc9a953296216818bd93d4b4b584acc14141828ca862d429d392629f885afe65c5d96f1f628c07e97a422de899660899822d4b70db16e4d8bb0951dc50d212463cc42c5d8fb2463cc459ae1520ce3b8991e640c6888b53c152245192421323a8e109934448c7b1162d45d94e0ee2ec6087b1ae978be157166185190c61b47d8d12062d43385185190e3ec4c99f2ae4ac818b316e9788d12224628c3f1166185d84a85b9210c941ca909926c818871f610a264a74fc978c322628c30c5e88d14a2dc428aa1520bd1f43591a16e4c91913344c1f44c8c614229c6d12217a50c8388d0c615c951231e641c3588c9ae1143cd2b13218c2b871226438539f62462f48989923252c43a5e13225e50c9530c2423e8bd0c952ca9831986186bf94660818a5494e1943a88d0aa544528c918618c5b88620e59c81939096294618b10fa3ec4d8c92264acd11fc1525e89089da6a2ecc109f97a1ec3f96725a5254d09a9828c86098a1352f4538ee04f29c528b109194e51843a26276cf82f1431fc7d85f2ce1dcd10c50b326a474769821ec689b61821dc9f93514e9883b8c11122652f07f07f11a4d44e49928ab78a5282292574b536e16228cbb13515c2cc5f25a29c5bd430f66187682cd4d3048b099b465bc5d93f3cd1f)
(br 107
(k 8 23 0xe90c11fc42d1f23253c8793f0c140c9088f89b11f42d230bd11632505059a1623a604b597a12c9184da7e2168184bcbd15240c8292e2166988b26414e5ea7216640ca313f25e41491846945282184518ce21c2649186b4e42f4e90ae3341f4518a12ec2ed4f1394cc4589736c28a978a90f24fc5088b0bd25c539da0fe5490514e26cbd0f22426d853a6a2ae5991916a0fe7692f0bb1469695b0db3028583fade27e4854f11612f2f46d86da324c48293f2422429aa1e1b610521450966226b28be5b8608474909369f95110e4d43d89703e8fe8991915317a9784b8be34c2a4a311d16e8588594e22c5ac9f90310325d1f08c8fe22c338b753cf3)
(br 143
(k 6 16 0xb342cbd34eba95f2d650cc314329410b14cb32427685194348c30cb2a7234c2ec819e62063d94e0fc978db)
(br 131
(k 7 24 0x5b9e65482f23242cab9354fc22d3b0f64cc9688c843a1e4a8a329e16e9084a8a730c4ac670c316e4ac878be16e30caf93b25c0d66197b0c316a44c772a615c2f8a309e19c4d8b74bc2de42cc31361a49689d9762149f8d309e30421e61861ade28c798d3282474898898bb57ca983f12d1422ec5485f2829f89694542cb70bb25a4bc4650b53cdb12125e1925b9350d23f83b8a31c2264528a716217c458d30a330c1f87d12e6889785395b43d03)
(br 167
(k 7 24 0x17c66b3682a469f9452624849d90f1134b429c36c608ee48456889464415391231da42d2f0770a34146995f1924bc55d2315262c538bd1da9589713d22609e99842a321b6988c0a422ae9792d26c14e4cc85a325547493f1422f44b5132464c49d9e6256484999532824645a8ed12156c36c8ca1611a5487e242242918630be4ac0c25eb02464978cd1fcb712a344818fb)
(br 47
(k 7 24 0x11a5489913628c918b50e129c851360751323230c5a84688a28c4d2dc4b836ca124628c4b85725e9093529212e16e539232169d81045187d09a2244b96e3cc618b221e2847f0a125a2a48592f2765247d8bb18c4bc3f87b13629c6183f1e62d8648da132384958c925e3045d9210b736c5053b186152918f31dc36c951163442cd03)
(br 125
(k 2 1 0x29cc3)
(br 129
(k 4 11 0xed1861dc4d8570c63849c9530f62b442cdb)
(br 63
(k 7 23 0x42a3ab2921304529352a5392345088293228ca8a664494e414164991da0fa229820a730498a1625cbd04d52b2f4b312131442d0f02645393107a23435a7e5e8b312e28c628c2334b70862ca43c8e90b19a1b4d3136182978952923442f4c3)
(k 9 35 0x1a628c4b9532cc2cca9059a9a36c55d2d0a716e2f42b95950c2cc5aa5e0c5464978ad12d3244b4bd1a216a6193225e988768a70db2b5210771b650c4b9c20a3484668990aa14e36c668f219c9fa0a20a4bd390e10b736c909d28782f490853a162ec6da7e4ed230e11661668c89194e998629e60514a9182859652a648c1dcb510b4b4216548b524609e9699a182b98609760ee25a5ea6a9f89f9b627e9093b47408a25c5192f42c4c8b5097a1e5e859a660ab99a598a12de25c6d9922de608859e61392f52312d2462324b4db27225a518969da3cd5d10f2ec2248794e1b41e69992f4842cd4909725425ca91a234c9b02d46d93691abe03f0ed08d3245e8672cc698699c21da4cc9d9b64d42f5411861daa9860a5e0ec21e4387d11c4fc5716a36666c5a97f26a30ccb96f01e4ec8b0a928c5d88e95329cb703f0d64b82cc458b52ea5849ca7e36c9099323225c7685ba5e25e338a30a318c5d8d309096ea993609fa0a5b93314d4748c92f13f504618ee0774744d90528279829d3f23a504a893b17a48523041453a763b49ca1e4749a887a9a5045052f12e25e4844b8db10e57c6894120a47499aa621e618ad9e604f4fd230d60fa5606b18a27e1973055d0bd4bca089e33413c4c8b114a3cc958ad0aa1e43184319a3143396a1529985d93357c908608a2a162f4c095f2665aca08cd0ce184b30a087d376464a184cb026acae90526285857346262cb854ace2b49598b13d3f2e60ae919bf2d657c8b12e0db2a65945ea7e09b114918e1574b5845a82182768a10c22663c899a5627e9a9210cd57c4fcb512e1f96e1521768794604c8a108b1ac918bb21e14d3f242504528612d62d443ca90b510c4b96e57c5185ba5e15c871a201fa1657d3f34cb7a2615a4d4959211b6534899391514bc2f)))))))))))
(br 80
(k 0 0 0x0)
(br 43
(br 131
(k 9 26 0xbd27e17a53853a6a2944585484a9821e6458a318a294e705b8fa4d4c905d9466885197d34c20a5e89f9ce6d89a8e74bc3cd2d484b29572760b74fca98cd3265bc5d9690871322b25e8d112a29cf30a752c22c53a4213622c2ec531fc25eba92e0f64fc2f15f1522442dc9917a5041ac9b1a251c4b9a61b6484a30a493b2a4668b512a39c688df93f54c2d4bd1694b42a45e94604c952538bd3a429d212fd1d0bb09b3cca989518b42c538bb4fc2987b2420bc4b87f0864cc5196e1764395727693818a29c519810a65e92d0be5b8d12ae524a38e70b74cc9d92f12125c54cdb53c0e72fc99a4229e79851a5e14ebe8b52ca504958ed1325347093b27e8185b8ed0f6264488a30bd5049089f9b655c9996f0ce3444fc6d92f21c818688a51da2245889b12a1b6aa8bd05f2a44ac5496e3349085da665f80fe5e88525a42cc781305e5b91617a4b41552f1ce51cb7933242344ab9030cea782f4bb19a484458a925c4b42f50b1393842fcdb34d1309520628c5285b0ce55c7384b9b64ec5e88b16a2444c87724e17a8e9861da0a618c4c8c317351cada5a5443b8979c216e8293f0a4a72a9822cb71fc2d297a8613b2ecad9972f650c628990ee22c4d8a31c28185452f25c4b49a94e1594142b2829823a43c95107d324a48a390a3449692f484344244c319a54c414c12d21869c8a9a4227a6492d0fe25d270db34d0f)
(br 116
(k 9 36 0x23e22c5192b1f6264a094f2be1fc3191316a3046492f20a2264d4968fb23a2644d48b2564ec504bb1921b69090f18a1b68288f94128c5a95e23a99890aa63346990b05e94e2c5270c532e5849e8bb29e2c45a8991827987096605d8c14149aa26574628e10bd504698a31162649693b07720a4bd0f10549c6483f8bb1624ccb793b12e7987994e3ec44c5e96613b384cd0890bd3ec708cd28a4b45996b24e5042664a9414fc518224bd1fc3ed6512d26453a3a0a94fc9790f28a29e3b89f99a8584acbd2d4b706d8af20625c244669c24e4a492109517a7988b47c3f9412c24f4958708971323ecb71664148598613b2dc549392a63349592129257c3186711f21c4286da064bc3fa4636ca28672a24e42a94e484288890e111a629590d21524b905182294318c31921e6588bd0c32765788fa5a17a51891a561624ccb30a753c11a54a8225a0e120a10cab87b5149991f296234a98a317a2bca79232a4990a94bc4850f0f311f42c3850f2d426436ce117a2bc968691922ec5b86316617a87905256484610a90539b6528b10db2345986327611a9889a99224697879a422425e85da564b487a065f85e8a1933132324af0a728c4fc9996e18207f194bd49c2bd2f09f95e82828d1d4f44bd0f10f53c2dd230a533430443c6d96e21c3189119285847d0b2d46985e82094a53c588b70ca5d8358b529e43c828c924236c5b8af0c226a5187b2665f82e8872a64ec8592f20657c2be9eb4e2fc579392ccd7)
(br 121
(br 95
(k 8 25 0x4d4a936c4c87f1625049f93b2be25c3182a51f0c64cccb94f16257d031361ce8287689b4bc5d93528c3d941192344998b11354845d55f20a384304a91a623e9f88199a9180ee42946264b59330c64fc548b120a36c4d97a1034d4b517714e574cf96f27e26aba96b42c224ca9792b24c49d8cd17634c5195154c24635d212dc42cab94117324447d5d11f4b41756b2c21469c98b2764f4a589b2a6242979052cc34c4fd234ac1823444916623e6d94b12d1d454cb50754d434cab87b14654c5996b1822d296a7616a305590a74844ed230851592f467cab952256b79212465b82a4b711221c7687f1312eca585b96a3444885b9669f84ad331a266a3a139264304ed0492a45b85b8db2142a47b0ee2ba2a45b9711924c48293527a1329692128c2c454a820f6298589931665d87089c9665047689f8b72a4610d133513)
(k 9 33 0xc118a3849c93d08e14c5a8b10be9f94e314a886723a4b43c96127a4cc958c10ee6d8a31223442728f86d8ee5849e92b08e0bd4fc5496e17a708b51465983b88b33417cab99218a2dd2304c8b325a5e4b49390d23243350b1465b89fa422a4a490326c18a2d43588526a48460a3e2645e87b13642cd3066b2e8982f0c593f2723343195b3025cc998db2564b444d232dca493b2061ed4f0991b62c45a83b9c2438548b32463843c8891623342f8d31463f84b42f44d8b54fc2f8851b65b976081a6a5749c8e10c2538c917a584244b11390eca593d20a1668e8d3176334178632a64ac29d5f16a22cc325e12f4845a93324e48c1824ccbd11a21c628cd18140c918790c62147f12d44c1663f9231b61ac1f82f2765b85f123226488588f613648cd314614636c698951121125aa3e1622dc2c50317a36ca71231b62a49a8a72724c45b92d25e22d4f35c1825b8279321dca493520648416e4148b0459ae1dca784f286ba93316a52c629522c41789110e3442f842d3f0b7474959972cc3d81dd4f28c4849194e30c2b24c8a72722a4468b11595245d44b1594fc565211b751c918c907744c1dc538b527e448449ae24228c5355911a314898b11951f0d11362244a88511d2d45493120a48ca387b0fe53c4ca5e1524cca09510be2c44d82f96a30c539767384851f1522d4428bb1a636c648cd0fe44c97))
(br 96
(k 9 31 0x8784e50326a14c4592114e25e438770c928c1ec6288d24228c3b53547c9f8769664cc4f44bcc912a3445d93948c2a44d93d0a947c9d8488ee29e4a82451f22c598a8a6628cdb1210a90fa7683e9922644a8a311348caf93b16a2cc8e93318c4bd052bc8589da4e10e2c4d31311232648590509b36c6491d08525a40c9ca2614e214649130ea235210991dc29c95135344234588439b669826cdb19210e4c9662461b6ab90b4cc214b510528cbf2f44a8a32aa50c2d8d328a4e482876a5a2bc2f9530e24cc988c923a48c6d95f1661dc4d49d94719248c4c90321e0accb8db0e234c1c54d2728f8631162463f98616a1fc8293524e0bd484ed14e20a1da908cd43c53c9791321e51849d055744ec99a461571dcc31051525f82f52d42c2be8988ea460d285889a1e0ee3185f17e34d3f05bc4f24e5e85ea1e4cc2f8bf0bd4fc44d0b0bd1dc4e4990ed534b284844f24e2fcaba3a08525e898fb2bc919361da4746696f0ea13644882a162ec3c88984695e548b12464ec23a458ee30c0ee459466d85749915226c4a85b13f2f43f9392ccb709b14329c5792f20a28c44c99899a3a11d2bd212dc2ec5390e17a4d4b111d4fc1745b882a764bc588b52cc2a5230a6992818ae947246242a79331334748292f36c24e5e9214e4d7139087272918a2a3a15e23e598a89462a54d0b323a4c8998aca725e89991d55c122388c54b411a5795f26a36c5f9451164e462843854a7a1dc999668989995d2725bc5d8c31f654c5193f2dc36c8e93126a4bc9fa0a0fe1dc6891310e2fc598532ba4cc7696b18622d2111327a53c5fa1626a42c9892120a5385b95f26a4ec8e91f1862ec3fa4e0fe17c618530b619c438688c640c226578c336ca98bb27e1ac23eb99662063452f50ce7)
(br 91
(k 9 25 0x12a12a6d95d2622cc6288d2f22c49799a116254ae96b2c242d2d0856649a86da421234ac22ca30cd2cc1f8971c2234318969622bcc902bcc94b4990c90c90994bc9d89f912564ae90528234c852f417a4c9452666a49188b13317a3855927e49c2650b2d42d444c4fd1d21657c28c9994e4bc9392312e1ed572422bc515991a654812e64a4217a2425788908b5cca90299524c8c5090ad2474a704a952bc85cc909412d2548fb1941123ec851625cc70899564584b30af0b98bb21e4fc6da424289094a504588b31324d89992721e5a85d4c95445e43145e95344c2150f09b2ec324e10bd16a858b31b6276b99274b54308e952594988e725a26c5993b14f4bc4bc254af92f4747694f18643d2b1332824c44d92d166bc88e8e121e7d8504a95742a53510f2262344b8fb2625049e9351135746d97a11d5e42a4ae9928282f48513321e35ca92640f227e458d32a50b0c954433487ab21924ec5789b2b25446da46a692122639c998551661e4a6a0a226a39410bd4bc918899b63842a48787f2fca883f8951ae28ca889b2ec15e3c98610a69828d0f226628548bb12a18a29c8b1a636cb10853344bcb5054ced2264c44594315e59c7392b2f45395f27e2cc938cd4b539)
(k 9 26 0x17e344a189b226a8859a8a35c918c91ce4144bca392b28629c8186888d48c1ec89943246628fb15f0a6a46122a094347cc30ed35c4bc1851f2f435c598c31164ad531132463b5271232a62f49387941430c769a622625e8191f24e87a7212e28a5fa3a0874bca18d712f3844bc7727639c8e8a39f6324458a724e34c61a5a2262dea1a4654c9ea422468f8989234144854b11f262a093b0b996f484688e113224535091a0ab085ccaf47423e9c96a2069586891f49c54489aae15e2d44c9391b687839d391a22f46490f1c24149a8972564754d10f42c234cd29e23e44c628a891f2565e89c97e52c51d0f192292858a395228e908a09ae2d28e8578c917a23e358bb21e7d848caf1ce505050fb1622d531036d5143c8f9411f64b82fd513352f0af13936c709a623e15e7390b1762e642d1d1a633498897a2630cb088fa720e74bd8f11d3849585392f43c2bc5f14349c9d8739ae25ea788593b23a4d4bf4b4a3))))))
(br 109
(br 95
(k 8 22 0x5691f246484a71e44b92f28215a428539212ba5050711215a618bd1d222c26c4b96e1d21052b4912bc29c488ed27259c5b8e9294384568b70e21e44495d14a414a29210bd504610d320e6889793b16e3a48382dc8b1952bc53961226969331134ac6a476a4634a272a2ab2272a0852a0a25a858972644cc8992b23e48c9093911328a40d4108b2468288195e18a4d85787b4bc1361eda9276799521321329184ca5a2bc4894b24240c22ca923e1da568564ca91f26a4c87527614cb112d1622bd33176344c1)
(k 9 28 0x18a34c989362f8d117a39c6b85b02f89941c9892323a2943385b9ce3445e8871ae4583144592303e4cc4a8a90ce5b8b11a639c438ad30453c0b746490953282839570ce40c6b92323a21c8b0bc25c338871ce344528bd11212c6b8630b61f84b88990e2a45e88d14a61cbb0d610e0a61828591d242459231ce21c4f2dc26c5f0b710b40c9594e20e318334b710c22cd10ad05496e48c9c94e26cd30df8b729c5e8e72c44e42f02796e48c4d9ae16e0b71ac9b0ce524748e74cc2945386b11a5da7e1ce21c6b89914e22c818f30b148c7b0738b7314908d12622f4608bb24625c7710707739c318bb0f625c9590b1ae51829d1921661829e5189b1ae2787b2d61461f8a919a2ec335410bb19a35c9709734467c9c92320655ca59860ee26c42d2d17525ca49031ce2f82f92103e2ed874bc1a61326287b14a22c5e96b23a4d41869a8ed23a9694e2726b92f27615a2345e8852765d8978ad4842ecd48d711a2f49d84491618a6993f3cc2f4e906b8695744c9452b21ac568d113530c998ed1a66085d88b2a43843a8a911a574a69412b24bc798b10ee66a3e10e28ca38c31522c49790b0991161da359a50d318c1aca912f28c668548d327eae8b592b0c64ed970d35bc16cc30a90cd26d0b2dc2ec8589b1da818838bb17c2644592e47d0f0c30bb0951aca925a344768569361d439ca70d10f64482f4ad1b426cb11050774b4a494111a0da568d315234447c689133b49a93203b97a968a511a26c6b8b72d25186b8e91da47c3b8d316253c9786b94629c568429a29084b46195a22c4291312e28c6985f13635c548b124440c1dd2304328e4f51313543c1524ca3e1da4e46b01e90347cc308c8ea3b4d110507b26d3305e92a2a4bb304af))
(br 129
(k 9 36 0x23e299130f64b49090f2fe15a25a858d117a4c4514a92fa5042d53d19a4ac899214bc25e5fa4622c59470a7224642c4c8c51a244c668bd53442d570af50c4d848ce11164289d91f17e214ca95926a42ca7085a3e1ac2f93f11a57c4d97d2764bc30d0f17e5343b84d8c66089a92f41c43c21cbf1311c24d51f139182539450af4b427a9193614e48d2b11f17e9389793b2a62f29398b0fa52c99897a563150705454723e978bf44c29c4c961286858528911fc30c970b1089305210609324842646097a5142fcb50bf0fc2f4e10963142650b214ed04c8b10c64645a9864bca394f0fe21c8787b27250c968bb0859d25e89a95e15ea690728c29c5e9ae18615a438b54d4629a7162124998baa162a4a597e5dcbf89aabe53c47c5f19a18ca993b0bf16213d0eca348c0fc85a4e2a648c1f8f65341fd7d11625a29c9b05da4e8385fa5613529ca593d09648ca7a320a32c44d8970bf42c8c8a724217cd71412624b4958972165fc35d1f51c5dc3f90b25a52c9d9432565f52f3cc2a49c8b127e5042fd3d286272978ed28a5344f49c84da9a50caf0f30bd49ca09452f221c850b14b43cd2b0af10e1ecab95326635d131c213548c7092717e2825495a18a21c3d858982a48608d725a29c5f93215e2fcd789087b1c226d7927a52462a0e25e1fc4bc5fa723cc6097f2be51496986176858588a310e2941f4d113626a5d9411c213b41c628771414e4c30af09530c5f464e7)
(br 94
(k 9 28 0x4d8bb4b414e4c9464146288d2821c4225591b4a685915a104988369d22dc3484484494e25ca08a08892bc5192f08e95d224fb0991840e4411591c4988e915a4282bc850c212e588aa12f2ca504851863ec3e90b23a0ba4e4a68ed4b49a9a213624613696875162314bea7241c5b8891d24f49a95912e70815e4c8daa88a50b70d714a7988f8d315e5249909930c26452a163b44d497a1e1323cd610f3226708c59991c243d072622821aea892b2461ae9993f3024e49790f15e27a7092d3a42dc999532ce4c49f92d2928e96a1160c64d92f12e34c5794109715e70851ce12b45d4550a742c3cca318a146484e9186294a88b15a40d209e5f92b15a11c6286b8fe0d24b92122c3b91f26616e9181ac632ec5883f8f63844842dd1d13948c7395e08b08b2724cc7f2dc3d9e61e60a63d94e0632bc459360af39c6b8b70fc49ca311d1e61e6ae9212864e48f90f15e698919434bca9091aca2dc24641d391f4da96130a4f4215130584691626644cb522caa48e93a20b4a8a1625a584879992a20d2b4b2a2725a84b56923e48c51859332544a48a91322d4411751549089509393f1f43488faea4b4908ca91f242544e93a29a81ae918a921e4ec8989ca7a3ec749a12162dc20b524d4cc9514141a4738a716e544a499912a98830d231322d4ae94d1673b4a486b1f641c28c4a9492ea48d211a21324151302296e7986185d95e8f876a5e24247c4a897a6a534a493d1f64c4e7564c1)
(br 104
(k 8 21 0x4c810a16cbf3cc89a3e2d4588ad28618c2387d0ed1824cca387507e1763195e0bf21c608b515a1dc3d8a908525c4ecaf07f18c3e9a622c2fca3025cf314641c3f8871625f87d15a5285384689914627244857b5e62c590bb14a3e84d14e4d4f323a4ec6694b2ce1320ed2f18242c918ed1355343cc4c94a2c487a3e2724b44b51d2be4cc7990b2ba49c1f8a524659c3f91f2a6a198615e11f2bc8e9864cca994724e22c318bb3ec2549c88c9323b4a28518c33042544c95e1d430cad07715e708618961da2b54105192222ca501d9c25482e83b8f65a86085f9461d45a8a91323183c8c32c4e7)
(k 9 25 0xad0a6958750af2642649b10734ca18a31e647c5389a8ed23a3165f8939863cc3087f12b43c74861a0a5b8304b71ec2442dc9918625c538591d24682c94a1da414d72160bb2c417e5b93216a3c85a8bf3843b47093f29a2449188d20a39c5d8e92bc9c89f90f22626a91839d3518642c8788d47c1863a88d27e1887395e06222c9f89a9ce30c579390c621c4ca0a186a68488754b4c10911a48c92f2d4968a31762344bd1d22648429c30c5389115e3a49f8d660870a4615e30459097a3a7d90f18b06930c5899915e5247d9812428285a9da1465fa560d22649c9ae0ad20e4886106b2645b8f30b250ca2896a3e1227493f10e35c3d831a423845894a25e0c14ace71c23b4858d72149514525a2145384c9ce2bc7685ba264fc51c73a4622651c2dc7f3cc34d0f2421ec8598a20e27e214b72764bc30cbf21e1b4908908ba2569684b09524243ca50855041f87b21647c5899a12e22c5187705389d9625f94116a22c9f9e61fc4285695e1625d89f87f0f62bc34d3516a26a5292b3845247999a13b4d49f9ae1362ec458af12135c5185d87d15e214b58c528e03c448a713228c2347b30426ce139c42cba93f27255c34c9d92f214be89da825343cc9a8a321e6b84c9822ec4fc959620d610a699c21825782948b12e34c42a42145305050e113b1a4cd2dca9))))))))
(br 87
(k 0 0 0x0)
(br 162
(br 50
(br 109
(k 9 27 0x25a4591323250c43883932459412664c43d91d1c25b89f1364bc2b4bb1ae1fc1a49711f041c8b3845d89f16e16e6990a39c6b94e1f42725245b89b1e611434c7f0d36648e90b0da3c96216e4681a64b8c517624c3b8f21644395d20a1844588d4841a63c91214e14e4c89325e21e4b85889f2b429c6111a25a6184c91639cd106b9390bb2245f8f21a45689918625c7483d1a25288384f9ae0f6589872562568788ea3e16e2192f0b75042c44c93310a23eb292f1e6504bf0b72344850507916e7481e4992b429cbb022cbf47c7994d21624c8192b21e7089d88197e50c798bb14a474569413443cc748738b12625b8991a229c828e115a1c22dc798e908d264b090b266262979212fd3f04584ca0e538930bf26c2384c8f617e4f8838be17e7485692e53443cb734ca90498ad4fc9688f90f27c51cd112e1ae458879a623e40ca7068962232708d32b2414428c508714c3d89d92b2325b90b0d118697868a5a8399a1122d64d42a51903393e8f92d2642685709f15226ca687b4cc1524c92a1523e81ac9f34426c7f0269525d82ec8930c2ec8295a2722dc4ad672d25e43e9432664c427d132424ec64d2d05f8ce2642694d0fa3143fa3e15a42c9692152c6184f9767681ecbf8352643194d18a2b42988d0bf1524187f19a2ec3e852d2d26c20cc32c4c1)
(br 129
(k 8 25 0xe10f20f330c7d94a1b46888d0932642ec9b0b53b46596a239d24f95a2544486711a1963f8771063ec4d91616a89827ce119a8784bc3193f13e4390f1a21fc30c3c99a5885a8f301ed1d30ccd116264a70cd1a222d2111d0bb384850cb31414e14e9f91d32c6294119a22ca90951322c4548c50853845d9510ce4b857ca590f2ce25cc318a8584c8e918611a668850a51522649d93517742c47d210d15049888ead67983151d22c2b44c84689959c484970b522c798590a5344988c50ad42ca89da5f823aba91f13b2fc9a89527a52c909193cc152798cd3a45d9ae1521514745688d0ce42c474f32fc87853a861625d85da9a18a9785f88e96a618af8f315a5347f0791a24b83ccb148417e4c8d12142d48c8a1a3a2ec938831f642c4d89f384e7)
(br 104
(k 8 26 0x14e568953342a48389693843a3e152569532564b447d692924643d8a09072762ec9308e996be89c89906747d593840a26192d27219c2a8991625288396a126504852264842fa8c89cab26550f0a68e62fc9f27e544338871161545686996a2249786117630c969c21445288d2429a8c10a9083a962a257c5a98b564a785f0e42582c4cb4bc41d470c315a2649787f29429447496af25f816235947306658bb44c3848509faf249806a4e40aab25887126a2542c4a909622c3b88d0e12b46189f8ad2946086c4a51825f86589795a2fca88c32644ac909350bf504608529865354747c20e588bb1f4f303911f2c4272474a72d42fca525e21e93854a2607224c7f0a946432c9711a196564a694925a5443d91d0a29086590a30c264c139c0d30fe43c4293e0e64698244c29c8b0da474a68459c21f4498ad1862eca083c89f25a39c468932c4484970c2294ed)
(br 84
(k 9 29 0x1a61a6349570c23ec3f8a729a22c1625f87f12e29ccb0ee2145684fccd2160f26586593254c4152110a614268690b1256162658e910f24c3498509a6996e17e8f84d4b72d41f68297614349c9c9331394ac7d93110f3a4a08878934142fd2f0cb1268389f9434fcb087f2825a5272724f40b669a564c49788913f4cc4d5530732f2ab84750524cb7066a3a4e4989330863ec97b4a20e25687a9a1620965f94d1f6504a185d14a14e668b525e8f8a491f42c0fb32c9f2a642cbb10f16a0f234c9f14a54ca08096bca4e504bf11f24c5d8cd29a42c978f67082798a0b141429c5b8bf116064b292f1961f43b8e94d4c109f0ee32c5b87b0bf1fc5a87d2a6464458bb09d8d32dcaf94b08e20d2711f5245752113624c1e4828b11355ac418e12962fca709a866a7e48579149304538abb1650c628499a614e3351f13f26a4ac909411132425b8cd2fd070b70fe51c524bf0cd47c908b514e4b84f8bf19a2ed2f3cc2c42345044d5134fca68a0a3e0994d4d32965f444d0b14f54c6084c8f2116b493914b4cc9884ca3279879a5e0394d44b941294909ae09d96e5f85f9324cca192f10a1167984c95a2eca685a81f91d1f618c9d83c9c2235350e125c5689908b4142b4ba8b15241fc828bb1622ea1ca4214d2655d1272aea099617e16e89aa617e22d0b13535c1e68f829ccb4644650f2ce23e465070994742fc9527a23e9892f179262568798a74842b470a9224e82a7e11f12a414a69622343e88b032264268fb304e7)
(br 79
(br 159
(k 7 22 0x1625f8831432641f8269a61f435c771265a8838b7154828690931d24287f1960f32c5210909623a4bb0d32244684c90b25a14e42c968ac9e63a53529a4cc29c4da0a1123cc8b0f30a726485069112468fb17630e2b22b4d8a6a664469612ba2247d889abe30a4c95106d4c4485491495a42645da1e10a829da608768b51d242c7089520a1fc568730e92fca516b1c215a53856aba20a9986d2921623e92f0b15041e4b5093254cd)
(k 9 32 0xa714916b39ca98a716e3cc6b8fb22610e8f89316b224978a18d71f624c7386d26c4b84288926245844a5a1f451c978d70bb12e6588f8cb53479149614a89da1824a849cb50fa24c8386996e3cc738398b50fa1344998632c13c7f09922c2d4969610a21644a97612d2c44987f1e630c711271a434c8911f0a48ed11f3cc6949c2d89da722263cc2b676a3e50c6b90f32c12c968588b549ce703ca3e3983c9761dcc10d725c34c2b45d92d0cb2865849793925a609da1f442c95116112798772a23ed214d416a0d635c7311f0ee60a6a5047387f09922c4d4cb0d20644b927176215191ce214a395320e53c9991327642cb294d0a2114458279122864c8351ae1da7d9825a42c9312823848d02b4c30e2485350b535c798691ce16a47cbf0fe2246588b17653442a3a14e66819a698979821124587d2763ed21186544898990c11ce338e123a828162b992116a3c90528e5d4a98972a22322a8310fe26a458951ae30c5685399a52847c484a52923c9131a61242b51d1122c46b9051053046690f10a748998698cd414388fb06730c2dd210cd2b48f8524cd1868e8448b14b4414969320f2384551073422643498b2624cc7d84d24226cc107094e1f47d94115a42829463cb710a2b4a49193841dc992d42a6a489392121449897996196a38978d347c384c314a1c2264b53b4332524908cb2b2838a718234c9a9af31e0b61dc659af31e52c618e970c474bf29e24c4852f0769351e4b985a8ed2fcae92f11a14a619411268f874a264c4f3121041559083534ed159264538fb2625442654930449cb50cb17665439a1e474574658bb4642d4e10b52944989739d2b))
(k 8 28 0xad0a709f95f24c7990f41c978e72262fcb50b12ec8287f11a16e524b28a996244c2c52d3044b8498e735c348a510f2dd530ae24ca19352763cca486d0fe3342b4e123e3a4304cb1a61673845688c8d25387d18f1361324748723e09939cbf0e75043cc43d590962b42886d0fa538712d42dc5389322408a4c91d0ae1fc3086d2d224c7085914e468568e917e2dc3185529a1f4468498f2184448f30d23b48284498216aae87f19a61830d1d1d22b42dced20a234538f325c3b44c83c8e73143f83c8c226c56825d3530c4494a05b95a2d4e107925a49c8c8f330c24d1f2260992d4e70fe2ce5f8150d308a2fc3f85929a1c4448ba25c1a65a85b2c425e47c539e6608568e72342c4bb09915a16cc09491261a442a0a186334a52552b0a516222c6592f1ce5344287718a07690a6144d97d25a224a71964d48f94929a2345892f3042c4ad0f33a521))))))
(br 135
(k 9 34 0x27223e36c5a82d5874ec54d4f4d4a886da7e52c4e51313b2dc2d436d392862cc53cb70e29593d07b0772b5212e21b61425b8fb2d230c2a462a7225ca8a9a16e9881c25b8f22546889b1662fc6b8a72ae224a483ca8634c36a5a1a265823e9a8f21325a93d23232d591511321769f86725a1f44987f24216a4b8fb1ae978548db29e3ec4c9922ae9092d2761ed4d10e2545089f1362cca998305e1ac8f94314f2ba5d8a70348b12921543395125a9a8a72ca385070e12be9c8ce8a71b41c4d11211fc26a3891f1354b4b50a916e9786493b15229c7092e27e126969327382fca50e73246585296a34c6ecbc95923e4e4469531855342b4a910e2727395d3842d53121426a8389a992344306a697961c5694903244496e968ad2d28995933227a1362d481a5a2a43f8b34bc41c2a5352b2524648a71354ec688a6a5610e2dd212ba9f8968b526a3389792e2d23242852154422c314b50d12a49913509596e9d9a629a41d1f0991352dc7390729a55c6b85f8d347c34c9d8ce4bc56cbb4e42649c8da768529391861c4b887b196324614b8a5a564cd0b2a5a47cae8972265c4be95913b4ac9888b1662949093d3a459c5685682396e35d4312d56c385310f616ea788308b16a3146694e1162dc589d229a698538cd1d28fa161210a1a624595d2ca5b8b318616e9d89088717e41c3f8bb12e5684d9da5849e95709896e41c528bb0da384428674e404d1e48b08b224508971523244d8618fe1862dcbb4ac2fc6189092e9786189b29e2722699a11632c4ed2b16b2dcab8b5a0e2169f95116619ca705748b4ac979d218732c6496b1b630c6b95126505)
(br 143
(br 109
(k 7 22 0x1fd070b314219c5d98222cab88195a18666861a5e11d2cc8385135c35ce90c11e4468e114a2a42b8d619c4987f1d21f45d8769ce1ec4c8419621626b83f8d11324645d9664f81acad1da2ec55d311322c40f84718a79821d3b2a253c8191312a4cc3d85cd574742a45687f2a231459a8215a304f308b1692a5751394c427d2f0e13a455cc314a5f85dc7720e1fcd3)
(k 9 31 0x2b4464a716a242658539a223a668908d12ec564619c223a698529521864e4474c11c2598348619622b4698e12622cc970e7276485a10599ce3cc548e14bc32c2949f9ce34d4113b0a939ccd95f30614a7992f2425f8344a70492ae4ecbf15941c2cd2f3b44ec3cd2b2ce5749f8abaea2cc23a58850ab252cb491350c3429593f38a5744b96d1623b454a9a17329e2ed4d1265e4798a7484988798bf5047484c4e711d4ac798e10ba97ae21862a43f95111d3344985a92e1864585f966186a6a061da1a6908c51c2334468a50a730c2948e8e128244cbb16640d0b0d31d21063423ccc32068e85d8d22422422ed4d1a685861a820ee41c568d10d130ce1061a5e7d87086194a3044b0d11c22d49901755916a618850ce25c858d31765985983ccc10ba539a1116384304b515224c4b931282738708a718639c294bb1825f8668c11262fcb105495a2426090b0c114e384c30fa2942f8b10692cc2fcb50a516a5084b93934c304304c353425cfb05996a4c9da4f87989090324c3cc4c93e6b95a41ca49132b25d42f94314e19ca687f13220e30c6093e42c3b4d31d217e65860a5e2ec41c1824f89513229d950a71b45d8ac91a17e54a3a1865285f8c221629c4c92e1521e46589320e4ece110316629cb5070a7613b3859334e294c188d14d42c908c125e2a430d410ce3b83d90b35c3a44c8e11121b43045d8ee22c628a527212c5a85aa0625c22452a4213ea08658bf2a435c908bf18a2648d3cc2ec538979da7d85f8b32824bc3d8c30fa29c144438a72c40c1235732624bca90c11527984699620e4b85494a20e5a8799411846ac79877384344fb39d35))
(br 131
(br 137
(k 7 18 0x9a8a0a5a1768e9572564bc2dd8736c2dc5892f35c26cd30d12fc658998b716a16e36cc108b32c2c4d11212e65f89c94d574e740c548db2d22b45ad850a94d42a48d1694f4a98d112d5344bd2b10323aac95d0a94cced27c3e93f14a2b44d95714247457cbb1ae152979650a932c4b8d31573350509f17e25a688bb13f2a4ab8a9a724f42a52f0bf25427c549ae23a12e7395d4842dc5f92d36cf3)
(k 9 31 0x2a533414294304b113230c39d390a4aa642c9310555c42cb54d4659030e72d6b795b2f2176858ad1a6152508e9105524344f31969f9a11594e440d5d153286a78c348407f13e3445aa6a4ccac90314242d4310553c4c97f1b6be856535286284858e92ae30c99a9a17e24285a961529e8658aca0a958a784fd192169a9572961e6999732569682a4e72064b45a8992929782be9a8bc9594fc968db13f53421d4313f42d1911a4bd3b1512166fcbf8999051a632c818f34fc4fd4f11a4bc96a821032c46d94b2b2504859bf2de1e6a79050fe2349f92f594464265350da40cdf96f0fe3346d89713957c5492f384768b38d295118a34c90953070a76a491932e27aaf97e1da3f97b05f9a23b54b1675e44ec2fd5f2ea55d0329a1ce14a3a4b59592822766897e256628cb1ae2566182a52b4f4698a48e94b43849da9610a334548fe2061ce95b2e0f30fe958d32f640cb599729654cdb15916e36d2107f1da2d45392d2be2ee738c31ae4f4935fc3142a52b0fa35cba8ca9d256457c4f2f226490a6a1ab4d4b28a516e224688a923256c3088d1da5649e90329aa18a48bf1b65056f0e10bb4acaf8cd0f652c6d8339ae2dc16acc92e0930bc25c5765c30ca596b2f240cbf06d97624ca589e2f2908a49211ceb78524c11525447f0cd17652c5f9d29786d89f42c40c1ce3cd2d6d4b784c9192d440c850bf4842dccd16f2a43345f8a72d640ce109d9ce38457cb3ad63a490ae60d619681a5e18235c669031a229c3ccbf54c15235a160935cc484bb1ab3ccac92f21669c4d95336c0963592b1a23cc5f8b99b669836ced1a232c5056b1031d211d671422d421ca70b750c29c990e927a2d4668b112a3445f9a65685f84993e5640fd6b12a2946d87d1ae14e5d8610d3265054fd1d))
(br 115
(k 9 27 0x3cc5f94f26a504768c311917e8293337e1fc9fa565bc3d829d1950ca693b1da2cc9e98235ca0831a6625c4d8a6a62232968b79213cd0b0c51053044fd331865bc99121116614a493118b3cc6d97f29e26cb99411863445f9352aeaf8a784ed1929e73ca08990ce3cc6187f4ad3912b27650453d0517e5bcaf99614232c598b74bc4647987994e2fd0313b15325630c4387b4bc4f8a520626c4aca73ec16e3253f2de57c6b835a164146889e88b1321dcb989f9ae484a495714d4ac6882dc9f27ebf84f8553b4279822561acbf1671e63b49995732c1fcc30b315297897861a564b82ec61a563449a9571167d85fa068e82cd2f2644590b474b795f0be2dc4f8959e62fca088e9c217ebc95d2a61da9a879a063444aca916253c989392d412635c65d354bc9085b93e25e818659a206b93ea99161a2b7822c3089f2a45884598a4b482895206a785b9b60db60c998f32fc3f86884ccb12fc3b8a192a10b55c27c54abe2fcb30b717e3f85b8ed132978689262424ac688979326584cd2b0b34bc9e8cb11657c9090b07714ca130513)
(k 8 32 0x238970a91b6768c31c22ca4ad0511325a9a84ba8626c17ccb0b64ecb4a5a2a4b093d26a564b59770ed0ed2152f12e52440c8999630c4bd670ed2ee9986da9616e9d8e123209f9da504618cb1764cd1d12f44d2b0c313f19689a0a16e9c8e92fc2269f8550b71a22644b90e16e608d313e4647f10509597e32c5489b2d6979732b650c4b51311322c3e8d12ba9082dc30845a263445a8971b612a61895a421864f97e2647712f0b70bf1269593d12f4b445895302574b98d12428986da665dc8191953c66d0b1190db27e56c6b1422ecb78da96e59c2b679aae574b98c91664c48288ea161b62829f84ba5e2ec9986d926126588b50bf13e7686d8b70972a4f313316a1667690513e5089990b57450c79a6a16e3cccb2068985092d29242c81a422162169993f1da4bd4f35c3cc8e88ca16484a70cb0cb474fb))))))
(br 115
(br 96
(k 9 31 0x4f5232064e43244a8a49224886330636c4987f16e2ecb794927a48c9794d5942cd3918a2a44aca78a7a1614e9d8c312b4bc9189f93941c2bacaa665888516513f20642d4d2da4cc991832664acbf93b1335bc97ab20755356914d192a889f90b2723cc95a0a8c8918d2246988fb096ace3449e98317e256ab895b7a2be8396f1194fc5552315f2ee3e896b5226a564af8b70fa97842cb2a324bc2d92b25a2469f97353c4f57113f13f56497a0a3163521668c8c32445ba9a216554af8751da4149a94d15462c5b9773242662359f0634b45196b2ce5fcaa90725e11a8194315f42c4cd2312d266a7868adeb689a95916e4b42dda921648caa8d225640cb69051664cc858b526a98a222be23248c15cbf0b34bc2fc7f09f1a4564551f61f53908b2ba988951572624bc5fa0620653cab9922a2a585b94b42d130d71230bf4bcac9732f6535552a22b29c8c4a5a4ac2f53d12d42c57caaaba3b418635c5992a2143e9391da1c4254792322244e42a94e07d214a919529a5543e96d152588498c90fe0fe5e9492a21125b9792064649c8ea18627c4b4a70a7224134b11396f4aa9591a5750bf14e9d8ac83e94e3286495517e25679a621da162a194d20e1423a88d31474c4e56b1864cc9d90329a2be799bd25e13929c254bd1f45bd311932beae8799436744fcb78a329e57d0705392aa88464b10d2544688a317e96a6a0a62d6216b38a1a7e67ca712b2667d8a307f30c2552f12b3b427c6a44d53c3ec57ca7a5642d3141521)
(br 150
(k 8 26 0x2650f0ee60cb389527a28c26aa68911a28994b05ba569d84fa821ae29e89a5e4fc30d0312b25e4384bc4f8d12d68791348455c2dcbb48c2d5331f627243c9194e2ce858518a716655c859b72ce5d4628d12923ec8984f10f21635c992be4bc10e146539131ae879034642dd2b0bb1229fa8614e2dc6894312a324978be1192dc8997e17e1925d838962116438fb0751624c8a70a31626b84ac8b30c4d45296e192264610c32442fc28cd118624c998bb12a42cb544457c30d830914cc5385ea16216648bb25e0b127d210d74fcf3)
(k 9 29 0xb312b1a244cb530a2729996d2d225c2d58d1994142b29c93d12e5a4799052ca6044f482b1a2724f4851226adbd05193ea6828d2f18a4d40fd050e217c278b720e25c9995255c448c90e2464708d110a4f4a328224641c898d12329c95f29a3cc4bd4b090a062cc7d91313e504a694b25c4852b079a4248c9ca660b54e5110851125b890ad2292ab8538a90b72cc2dcd708736c4bc689112964ac999353242dcc50b51266185b94d14d324518e11da5949e9572964449720a3c86b8db166254915d426a564a484f53928c8cb3218d155210a95341549712121448a1e11129e3ed3919321e9595716f222c3883a062468584448c9832de40c53a7248c85b5620e9d8499224c429e5b9230d742c8292b2924ed210d70b710e2d46b91129cf322c16621e628498be30c5e8a72669c93b1394bcc387f2642329185b826a0e48c5093b20617e688bd2b29c8a68ed17a43cc18d117e4149da421325985489942c7d8a7a2227226c5486d1222cc5f93b1f616e314712ec4e52f0919524bd3312f06ba46888a1aea5a85fa621a279a7e18a0e22861929789aaea518b31163152114926418a5e89c9a22548593114130c799350a741c4d4bf2440c3294910fe36c4b8490da35c648991168882ea9a8f25b83c8518bd2442a8f31f65d832ac4a42232ba86d25e444c290516e9e89f8f320e2240c4c30a32fc4b8c90920922a88b16e2ec88aba12a2644f9230a72f42fc899665e468888a660e25b8459e61a2858265234fc44d312d551)))
(br 131
(k 9 33 0x5184ad511b66189729a574b497513921455cc110f35ca486199a13e2564fd5b3065bc4985f92a0b52fc9f88514636c870c11dc3f85a92e44c2fcd714e1355e46d96e1b629c5a90327e66887a9a88843cdb16a698618888bf2d4c38ed18a272898a50c3414428ae99a186a68ae94e304799162561f4c912b2969988782fd2b0bf2d4618c12f24fcaaa22324d1089a721da9f95d1e6414538d31ae4cca905452b1d28893b18a34c6897929e524ab90327e2a464a821e62663043857529e5bc116bc9e655c8788896e08b4fcdb0a716e2da6a2ea34c3495912636c71292226648ae9521a2a882d5353b41529aa0a2ba2d48517527e97830d2f206668499515345449fa7614d4ec43ad215b22c688852661fc9f0b626c4c87d444a6882a760d60c11ad112ee53c6685f8e24ecdb09f25427ca90b10a32dc5309f24ca483049f3024ccbe8a50fe3143d8d1126385030b51dc62cd315f2e636c445031e65946694935c5385f8d155c5353d0a884296a4ecbf27a4144eca311624c36cd313b29c5b90e1a64bc819869ca320db2968ca1613e2a22dc2dcdb1529f8d129216a9d8c929a1b65e46899a27e264768fe20616a2dcb7aeaa08a887f296c686d93f42c4d5430bf19a2dc4c9054bc1929d897216564a68cd2d635cab9515a429c76a560a916a33453a7e25c5f8a589e50cb49a618a554a694126a1dc279812f6664ba8c114e0c15449793e61a3a060916a7895986256a48e913629279861ad61868e84f8f329c5f86191d4bc4153311d1e634cd111d2be2fc30d5d1160faa78d10bf29d030f320a3346291d126284850978a9284b70a5897182509132864d4b795f42d21)
(br 107
(br 135
(k 7 20 0x40d1918a6d8a92a210a5f86dace0ed4653d0db3248582a4b750c26a768a1a16254c5a4212d36ccd0b72162646d9032ae52466b2a146b684c9351264e51329619236ce90b103d2f41fc2ed2d36c17ced0bb2fc36c2eced0ee40c3a899126518769a616e3b4a70cd325230bd2223245988b1d2634428cd4141766d8bd11952c8296f0b516b4b53912e1da2a96912d1e46483c9522da908cd1113ed2f)
(k 9 29 0x798b70ee15c4391d1132962662d51928253c9c95520a4d42aeafa6210357c85a862aecd93e2be23816a9993e28c4a87b1d12f4a584c54f36c8291d16621c4597e0b5a0642c96a6650cb986317655482aee1823f92153c999c33021e46d85717629ec997b10e29ebb95f0c11fc27c2dd210fe36cbdae629e1fd032962e69c8cf8795444b45f15f44d231a61334648e9130fe34c9092e04b521292a790327ca096b2aa11c5d93d12e216a59130432fc3fb0e2724644850b5bc2864f8ed242414a596f10e474899f60c90ea2a45f8b51764f476a4623a52c9e97a23a7485b89f4c413e34d43254264b30bd15d16a24d132ae9a85d88e9823a4a78791164c45991919a325050a92627985f9391d2324c496d18a34c4d89528630e798a729e1669e94b232968829790b717e48c1f93544d2105b91d2f4828ed0a92fc234bb29e26c598a61312724d49e8b31164851312160c7991d25a2228c96f1266d8ae95f36a19f57cf34cc2223245da867d844d6d2f6266a89b328646427d390fb414bb879a42bf848d1d1334642a5912d23a49c849a0a56c48d2d1162cc6d94b262b589a93309b4c428688a5a066b583b90e29e11cdb09b2668c88897e2fe50c898a61367485e94e48d034fc44ca7896a4236c42d4b2de5fc1ec6dabe21648caf9554cc53cfb59c232798bc96f1e67685fa224149c824d8b2ae4c4298aa9361da898872869189f93332448c76a42027d3f62ca1a4611c6d96f5ac5849198352c0c6908792ca24c8889925c1e44142f53f2aeb08890f621c9e88897625cfb0bb1525e49c89aa42a789c8992cd2f))
(br 105
(k 7 25 0x618870873a4359832b61fc2b52117a1c427cb31b642c4989b08e534bb87717e15d534438e92a22d422ca72aa246bc89596625629c599354b43b5210b342cb718b2421c2438c317e24c85853a9e5dc3b83f0a726cad94d5ac53c7b43c79897)
(k 9 29 0x12325a1a288a26484428c105ba26484ed0d156ca785b8f32d438444d57182484c39160a91623145e8710b736c2dcad20a4c460a263cc908ed4e42d4e92d64ec1390db48db72de5b95b0bf544d39432ce30c5343b5572265a52b11361c8284ca3a0b729a95a420314b52725b96919a5bd132d637e5995b2429f8ab9e69781869591321caa92d2ba5047693b24660cb3a9609a92b29edb8d1ace2ccbf4cc2ae8e92f0c359c99923232484bf94f40c4cc9685ba46bb82225b95748c9691930e69c9893b2665fca72163ec1dc958ad15d0a1a16689665ac618ed11616a2226194315c2563baee10b55c3e88b26c2d54f1113ec3d86493f08893e3b87485916222c9d8a926a294648db0d12cc629050d62226190e0eebd89b2fc1dc5f8c31fc10a18b48c7b0874644da2224c21ca30e13a42ae9caf2166769210ad42c0d1444572be40c5693b0574ac1e5350a546428c748c32062cc28ced4b411874916a194e2ae48c2b4c312b13f25a484a7a463b415cc309524c2f50b1162cca708b1dc22cdb29a238958b309129c6d87f2644ac5f82c86daf21b64394d4e41896919a25e5988c8c92a457c42c8b2f41e4aa90a2ba2a44293514329a3b49596127a55497b0e0f24edbd19a90864862a164bc9d91130a2724ed650b55442f53510b0a72269a91116656c7693b5753f0930c91ac214bb0ed27c539110572fc4acc30a72cc5949199a1766d83155f2d43150b0b51464d4a789f1b62f41ac572163243e8a72652d2dd0f12125e2ee70911286594a68c920a344bb91d1b61e56f3266055109361c6647090529a5dd5d2ea0fe798fb35626a858ba8f340c30ca7029cbf1e62645a8bd1a2a892208897ea894f216574a08fb1a229c45957334634368b514e574a90bf4cc97))))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x2000000000000000000000000c0100104000000000000000000000000001, 0x10d5049008000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000040100104000000000000000000000000001, 0x810d5049000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000100204000000000000000000000000001, 0x410dd049000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, true), (99, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, false), (117, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2.result
