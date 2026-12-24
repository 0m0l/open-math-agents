import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 partial colourings with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3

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
    ClosedState 0 238 (0x50004140000000000000000000000000, 0xa1118000000000000000000000000000) ∧
    ClosedState 0 238 (0x1001050084000000000000000000000000000, 0x1000100a1118940000000000000000000000000) ∧
    ClosedState 0 238 (0x1000050004000000000000000000000000000, 0x1000110a1118940000000000000000000000000) ∧
    ClosedState 0 238 (0x50004000010000000000000000000000, 0x1010100a1118140000000000000000000000000) :=
  ⟨(br 133
(br 154
(br 123
(k 8 22 0x2562562569d8498cb4c58706cb0e5f93f04384ea788693715158c7f13b1a427c434a7ac24f4a986f27e43c53d37282ab9590408a7926959651b227c838772b24ed331c926e9183f89931cb31625945689907f2dc698bb10d53c99879937584b783cd371dc3493b09931c4ec9f44c4ac53d5718e46c918bf56c50c9b90d0d953caca5e25606a4f88d122256598a71b62ec87887aa60ee8d8c70d948c7305703c9025b8b511629c6d8bb49c2dc568d596a29c4392f13216a53d570bb4ec2ec9f24649c95)
(k 9 35 0xbf955040a0a26c5389198e5444c49312214731c8f976176a9863a1a23e2c45b94721e41c48a7e1762c53b0ac92b584488bf2a618e41c95a6e4344d9770e629ca30aa92b47c988439554fc41863a46444ab32c16a639a116253c5d90713151c918832d24ad1329613f44d3311f22c2aa838ad28e2dd1b08789da3e1dc438ab20e27ca09572b2658b127a1fc88865a8e52c32d232662ec95883a2622ca79862764c88784ec8114e54449a6256c898658b725655c9d888a1e9b85b8bf46c2dd0d1562268389590f4ccd311317655d270a19111691861564f9872aa48c29ca321e236a388d96e8f91310f4ac4c54f32c16e408ab20c2b45faa621e5c82082493e21c4492331c4ad3310f26493ac62262ec4493d316244569552c648c9595129e564879272363648fa5e2222569385ba6e5544dd0f28e4fc4447303aa1e2dc4c90527c4dccb15741c499b64dd8313cad95528e5ecac9630a3574b78b90e61368796e50c86827cbe8752aa21cab0de5cc54d0f26e51c33987027a7e6587747c2d4878b92cc49c8b2a252c23e6c98b46c9d8931610ba8891725443993f47cb396e61caa94f12643447d1b2b627e6593b286ab89b8ab1465445c87221e1563b85f16650c1661590e2e68d94713644cbb0cb13228c5a9131362cc9b92226e3d8ab9651b2544658b35042ca3645a51f49d2b14f21e6983390d16a24c568991064ac8993f24e28c9b8d34bc1846851b25e58c1dc4c96f0c62d43389f0f21d4618b31566bc438518fe1868788996e8f8a089352c43d7310f53c47c879472ec27a889a605643c47c5710f4dc9896131e5cc41ab21a6434cb2565f89590f4ccf3))
(br 131
(k 0 0 0x0)
(br 152
(br 130
(k 6 16 0x123123424979030cb26e879ee2345c95321e5d4a098e21ea5895a7e1dc21e95a765e426e65a2629653c97a9a1030b34dc5d84988d28e22c5b89f31ca9aa21562dd3f21214e2650f1031625c94b47c30ca68f31ee27d27)
(k 9 31 0xb744c959962b45182593e0899267bae615a1f5110e623616e7ba1e2e434cab0cb31c25e1bc488750db1dc798873dca38a9a5657c3f865a7e27c4c85ba6e0539ee8da1e1ee5c85a90f2a646caca760ad4dcab10f28e4fc2ac4ca6e63aaa1ee5e4268c719414e26e9786b28e5fc8891b16650c6587f31d0310f16e2562b45d83915629c2acc72be2c40cb58da129e4ec2795f0ea2aaaa2440c757c5aaaa24c3988b2964fc5c8b717662c4c93e18e29cc30ca8f813251cc725e1dc8991f1863cc7512358488879aa616aa69ad0ba5f41322d4468ab1b232cc79111d51b1721b24dc6388b10e1d4235030b61dc698f309f15621c9588b47c888aa434228652fc14e3dc4f88f9561ee6d8ea0720a2558f31ee36d7d0cb1e65649193b1a636ca325615a47c810ab54c5444294d2dc14e6587525e40c9d8a893e2646c8f70bb156364a59e61cc6d91a10f2049791f4f447c9b88721e0612dc184f721e659032764445f89f17d6d40a96a4a8a690321e2ac428bf2e647c63a4e13b2ac9f8d9184398d325417d2b2ce92a3cd5128e49c2dd0f1b627c184f70b212a3c84a8ab2b42ac3096a11f234818ad28644c9d89329a194889271866381413647b92b10251c9796e27c618db02a24cc494d5545a8a216e2e84a91111a164368d915a31d790c7122268499114f44bd0d0b515a1b45390d28611a7b9622aa2dcac94124e4eca38491ee2b44095127a1341a85596243463ac22364c853c9f95f2de2d424cdb17e21c5389910d27c4354711b43c39886a564f4ac9ee28e2fd1113f2b25588d98621a9382fd1b47c47c5f93b31e3cc978732b251c4090f1b681832cab11327c2c8a395929c29c930c215a3c88b18649c5984996a638ea0cda3e5655518e24c699032f26749e9111325343284d2e575))
(br 134
(k 7 33 0xb5176959334ccf3205550d6574a393f2d22fc45ccb1131449f0b54bc27c89042947244358cb29c544db04996a8d89f8bf19661895a22186918a3029c5f8a32443f9961c4799562ae5b8aa8db1ee4c85a89f31d4123e49cda9a530a5d45c8b1)
(br 92
(k 6 28 0x24645c899271361a449895966244519110c2aae87853a764c8f7296244b995f15a28c8892f16643c9d9e650c5d89d93e16e8f8bf20613e638b12ea2ad3d0ca0d4828b5)
(k 9 35 0x54c9f927034c9f9031ee3cd8b2968b95f21e0933dd231514ac40cbf05f99627e45c5b88b2ae7988194e52c878b293e1e642a3e17e979274f44ac650bf102b791b2fa276364a18a732a574cc836c5f8854f4569432765b56511a5a4be9b530a17e4a831a6c93b1a6a097d23e5a4da9a574428eb495d26648c5f8ad2ee53c8d996122d48165245bd31a6957962449cca88523ed88ae8b6b164ec8bb020ab8db4147b89f2fa66495933246a08d32eeaa846c568db1961fc438a732a5f46989f2564cc91a822aa4a848d3d1e628c438a72fa51c3291b3024acbb90a4ecb2aa21694ecb1049845cb723e55ccb1123dc5fa7a2548192707053f2d24cc255270e69e9e613d27e22c518890fa939b611f61551162ac834c9515d2a2569471ee224254bf4253705895514e1265b84a97e0934ad332869e89ea26614b2859d2b10f49c4990930a24e8295520653ca195a1554dd510ad13b10a2244a8bb29e9590f1a613e848b703aa56a889ea9a2fc539ee26e49c6998528643cb289e8e615a7b9812ae3642fc89163544a782cd3d44c5890948c53465236b082141e49f14e1849b8b72343b9530e61c45988714626c214931232042dc8932c27c7b96d2124ec5994b2ec2ea555873924ec9b8b32b621d0f17544c51d4d08d23e55d171632b69788f84bc7548d0308511404b47c9dac63dc9f9372ee5b44f88b16e43c898a3264136569869e9050f746c27a5589949c4dc6531c5a85349b9962cc429572962ea878b524649c4c90316134c9789b8a736ca0862cb7933534a08615331329b8c29275843cd0f0c2a6e264d32464bc5d8c3095a6e6d96e1e643c468b5296574979272ea30cbf03093d1b252c9992b2c25b43296e2c4534db0ea2ecac8c2a1e48c2045d9231461cccb20616a6994154c2b44ed3d11613e4688531c1815343a9472da43d3746d11))))))
(br 123
(br 109
(br 141
(k 9 26 0x2c43194d25624c56aaa2fe5393b28e614ca8b18b9a629b89aa4e53caf135154328498538f61944096a27624c8308795e08a4ca8a07995a498af1312c44097611a2b495883122122234a70e61624b94324649caf9662a623c2c46f1312b49595f21e2565794732c15a6588f1322cca392325e29c2246935649cca8612dc4c42649a95e1de5a8f3106262569272ce26a9b9730989de4ec2996f1314dc799334bc1262c4399575ccb393726a6542a8af2cc53c5d83e96259c4c4ef24e25c4c53b112262a48650a72544c85d95ea685c457c5312a9898f0ce20c47859a1e14ea28af32ca38ee16e4c44c8af2562565998d276a08958751120f49386f0d255c9d89595e204b88d09512b40eea29412ae6344493b244308bb2868285d89396e2c43b8ad41c41c9590a0bb5340eaa894726251495851d2b1ac0eca72bc5dd43098857a5ea693330212f24d5324657c5b8b12cc2443488310a6044c84d50424425d2b21e4dc4a8af16e2b49985130a11a8299616232c2bc9714e6044c8a895aae858d3728653454d4531a5d54909949d190811410b54c465926584d29852aa2246049da6a10a4c853a8a23c2bcb713b09a91e5784d48f32c5989d94e26aaa96249d0d)
(k 9 33 0x2bd4526e21c359694ac4ad392f26053510228a428bb0932ccac9410aa19429ea09470ee0d4b99592762765386913257c379220b2a5626c539325b84d49316e1dc42879a665a8308b127655c999794bc5bc5a9968689c91a2540755256116e5f4b995719626cae8a715e554a8873272255090be897aea2969a855434ac94d28257c3293b0ee5249ba6216a4252310923c2469b95a13705695e4795b48c348612f21944488d102514848a28ef2624acbb16e2cca6857aca1dc658932925050527a12f4dc4787f11225c4c86312b34ca98399362561fc3989b2c428a3e8ad0ef66cc29590ee60c9888f2bc2144084693d1cc9888f2dc4c4b515312b05f2ec3a90d4bc578b12cc4f45d8830ce2dc329792b21f45a8a9a12434478d2276658524ef15521a3593709534ca78869062564d8cb09f59cac97913d2764dd3108d2cc3b88f1e69a854cacb625943e9492624ed330568911762cd3d13d11e5789aaae2a6515071072c2828408ca4242bd3148d0f09e95a1492b4ba95330a5149304d2dc36a8287d2f2266654a093d176164a795b25e4ad510ad094544950aa43c4292704d27aa2887b0a5781c93d12b24c1d4ba95e0e6bc8612cc17649a1a28a23cb1034859266504af8630ba578490af534a496a13326eb989521a2dc5a83090a3289995915321e5a8ac8ca0b4a284cc57a1a4dd4712b14443d8513323c23cac8c612b655411315341432b5332568290732d19))
(br 91
(br 101
(k 8 32 0x2824d86b30a45c289752aa154428899170a2634359792541cd39117256a988721226a23d1f10623e8388b966256828998954641b26cc9b12a18ca981f9050c6a88b309a8d84f5135842348d94e11f3cc3386914e4e41083d1062ec930c58511262ccb388f4cc4652b23e50425cd90f21f440828a0a134b28ca29a2368296311e254b0909136448219132bc5844d4f313d45c8c84d91922e3985509b4143288d92e29c9c95a11a44cc721a2262e25352b10f414a89592be20a8b9071454642c8a2aaa106a988686a0fe4389a9160e657886966262232998f323c24c8908f47c4c48795f0b21b49f90723e9c84e48d12621c2586d1125388b89aa362a84d5050aa4649c8792b4b1089aa653ca490921a554b5833a8e6acca84995947c8388fa7e23643d3315a0c62369990f28e4fcb299528242483ae22624388da2e5a44345fcb108944c8390f22e4240b5192d2262309650ca9584d50d3ccb5)
(br 121
(k 8 28 0x30a27c9f917042a9e5451b28e55491a625bc4493f22e564930a2aae9c85f95929e27224c3e8b128289aca2362a828a9886155cac94111748cca9852ea5944488f0aac08499131a445d330a394b515652e62ccd297d31a654589614ac9c9592620d4ba9550aa868b51a110d5953504fd732ca91a0a28a2ccaf99d28e1f4439553025dcac96327259c4793f26a31a98a9211312a9ea4e13f55ca4a1e2360e456d573322269e8aa9722d68b92b11b4149c8651134351f11b26a2b49c89702aa364f49a93648c9f91f14123c5550f11b5bc4f88d96615a8b89aac22364484d91329a0d4ae96d36a694c29952ea594b102fa3647d05139194d9)
(br 105
(k 7 19 0xc293d32a5d45a8ab93d4c4aa88ca0a59444d09157434498a79762268b8a986b2e54f17e39a2e54429aa2a322325889f2c21a45cc58a1a0d65a89506b2624348110d0be8983096695810a958e62cc478654e457c49a6a13129c5149ea1e27cb39132a6116598bf20e1a523)
(k 9 30 0x259b225e8796f17e45c2184ad7315e1ac4792622e43c671472564bc4782d22ea48bb895aaa43c8b9de16336458c932662bc16a622d65cc879170b62bc999311cc24c8794748c4d49895a132434639191022e4c29326543d90a1842648906a21e5883593f1022148d1471545697512a2d408a204994d410657a9a055d4b20c8da8e1945a819d451724c4408732a24e446d412ee19454d6316a9589c9192a26b41a9412ea4f4328950f42e2288b90fa2c44488121a4ac9f0419329a8674a289f4ac9f95712b4f59517716a19ca09af15116a9893d2ca54c31d3926a53d4d083083114c296518b654ab93926a5dc4fa460d6264ad24c0ca43484a564fc9192735e464a0811a3eac6ce94f2b65e41793d07d19c5684aace165172be8984f84c95a4351f10e10a4ac848553021749391b0fa2ae174250851848784284d8c25541263093d4ad4907221e2682354521e232a88ca0a2ba81ca0a13e4e43f96206724c9391b0722c48c8792b424d0d1574d42a2959231164643c8ad13323ca991b27a11627a9592313e4290d12b4e457c3f90d4d44cc95ab68f89393928a4348486110d23e1749197215a32935282b284ac569262342e49f2ea27a2a9411362c45953544c1054d4b9a56424ac86126215443822a3e1628994d2925049c81628d8aaaa8250512141545d27a194d92cc13e9e8510ca18c5a941212172869351335e45689ea3e0be338d212308629d1f08f08cb094529a11e4188ba9204085154cb09654ac4f8a713631c6308714e398b121a10d1124248f9054ac7791718e23c9305691e2c4af04b8af54c58853a3e1cc468958892a63bc8f89712f20c47d9511f1148691720a4989a98d1632246912b0a747d2716320e91a360a208136a9892a1cc9c9352ca31c24c9b09b45c55d4509513124c8b95e16a1690d44cbb))))
(br 79
(k 9 30 0x9392b435652cc4d8550652e443d0514b1d4174890f62544bc9a96a7987993212a5249c93524eb083d8932c42d48512f23e47886a8e2c25684189b2321cc0ac8f15a57c4c9071620bc438690b947d2309312b29650d3125e43c9a92713d5249189eaca102588988f308548d610b11748f88f8a8a625945a9071220574c5130d22ae9e9192e448ca1898a0a5848482b23255ca390723c55c5052b28e24415d1320e2245ca1a5d89792310d2143492729a25689899212464839472be47d3702fc4d86724c29a264bcaf90711e1ec9b8992922b4c709b93d2cc5694126249c8f9472d641c848c722e434d90751322b49b8771062cc5a92312a57841c1728f90d23c3d82987b44cb08a1a8a08f47d1711f20e4352706b48c47c86ac62ce23c14d1326c21a5c88705e4d4a389724625425d6128a9584782c90228ab08c723e16a8690a5d88315a4dd3b03588ba8628ac19650ee2be51cb294912643c47ac25d89b23e2c2c98a691f5cc4c8399452ca1f4aa9191324f4b90bb1510ea1e43fa9a0bc3184090a694b503595f27610a8b8592aa47cbb0812d44cac62bebc88715a48c418af26e7789d83d92647c2695f10a00c418479e648c4c89b1b216c2ed0d0752c4568498ef2bc2ec870bf4dc8b048cc708d10aa296516a4345c85c88f21a488479452624acb589aa5e45c8ca92292598978ee5d89197e4dc4c88312653857a661622043288f26211ebf93d058a46b084997e095465370754242fc4ecb14344647703da762551304092a1dc8c96121a428ca823d0d24c9a95f0b132a9d899a1e424465490aba828b887aca5a8478850bb45c2ed2323445c57c3f9732560ac98886a2e4bc4188ba92428391624d4b3137264d3)
(br 160
(k 7 33 0x15328e0732361fc868ea4d88511e4146988128a22c46c5789619c4888708d9874d49888b28a1c4b30ce2563f93b27e1bcb4895902236978598ee1664d46c91a2ca2d4850b528a555170cb2243989b91e21a9985fa460832cd3927a26493045cb524c871490bf4ad050bb34c4c49e92a49cf3)
(br 88
(k 9 28 0xb30b324d311364ac379650872622bc569590de1d52328e45c839131134e424d0d09b4d443c9594710e4149c88f4ec4ba764d9631d43884795a11e8f88db5a1751d55109891f25c8d08f6143cd7d001694ca847aca1144c54d16d1392bd450af0ba1bc40aae1732a28692609724c4095f21e22412e8786711e2244690e21a3a81a8f656446c5512341c2bd1310d21e47c6f15727644c774d44ec3d8499e62869189b22e46c838449172bd052ec25c4487f05d1dc3e85d93612646ca691e45c9b8f32d412746c5ca0a434ca93730a56409a2283121e1f54516a4cc2cd1346446c9913129c5144ac5388f21e47ca8875434515392aa2328289593b4c424c9da6e0bb24c95aa612611e5790f4d424c8b91f2044ed5f0a2a1a7990708c86f27e584b29592aa4e49328e4ec8791713726cad03b9260f6464379370ea59444a8e41c998ad0534ec5795f08145d131470932ec5693523e43c958a715e1543a95f46ccb04ad175145153b2a222e5d94d2661fc9c8b50ea4d44182054526a57cb9a1a2565cca6947172126828750b61bc979234642324e52b4dc59829d172324b90705b086a76379371064bc2f8b507e19c599190fe8788b8ee09b45c9189744cd3)
(k 9 41 0xb311e25caaa6269cc68d946c8b93308f4e43993f2b226a45d0d24c6595311b11e2643f8cb0e65dc5d94327e4cc87a0a1a4939e657c236a2a8e042a2e43c348828a890a8c91311a564479550ca5c9a620a4484ba761a6378a398e23617e31c468610ca554b902e966214479222ec6c88948c578550b311a45c778cb1760b424848a1a564b084caa657c9d94718e224378571a63a85983b11e1134d57d1175c4258ab8ba22c2cd232ca19442810976564a98ef19634c2a96b0de57ca393b18e2244b8f625415e15e8b97e4eca186710f22e6385f9062320ee8b9a60da4886f13121a4dc46cb926a2364dd492764cc45cd30734ac2147b24e4fc878970fe364f313132c9b01490975d4aaa624151b04250c47d352b24e44e51727a4fc5452b24679926176ab8d90911fc4486f14931c9d9331de0479264dca897520e4244191911a4345d9552e45986934c578954bc22e2628290705a1243986f06f43c9b9a61ec3a90d26a21a43cc712a2bc9c94e2264343f8972d41311327998d2c6554279652b24149e93319649826a5a8771121cc358bb0d256cb19572664f4f347c2d52b2a651c9f95f0cb4ec8490f24e1669182cc9345c21a5995520a4bc8390922e1549f8892be49c879471fc3ccd31de31c0f482845d3d22649c8d91f2464c4c690d2641c8612aa234449090ca1545a97216a4a86f20422626e4ac379965541fcb30ca1e647825cf35bcac832cf34145c879a4654c9320e43c9384ca2e3bc24caf2324249c8a707b31cad006b24c6049b0fa23c839322ccd310614e348539174ec1064c92e0d2aa8352e42e46526a1545448d0ea126448829de2b43b8d917616f2ccaf88926e56ca593b11a3bc53a3e20a65895095a1a5a8c724e2bc87))))))
(br 108
(br 119
(k 8 39 0x1343aa6a0eaaa89aa3e10a5393711e11b2d62ed450734d497a621a43c88b24651c2b8c71262044793d0288a6aaa0a40298d2468d94711e1e44093d26c51c9926e47c4b96e18c2ed0f0ea4684c9120932bc950af2269d88795a2441234d4451021f4249550f622c2a89b1370d45394d04929e2ec21e4d8ae44d310bb23cb1030a6391f0aa5b93513554c3a8bf1765851316257ca688f4e428a2c69196e8384785515e2c51705351b2566543e937102594ac9470a357d554242dc8710722e11e8488b92620c4d8991621d4458a713b47c5f93515a2bc9b93e13211304990a1541395105a8d8b12dcb293607309946cb74d4214491352043f82a91e10a4493910e49c8f88992e27c15c9ea2e1263a88983ca3645cad0ca01f46510a4fca497d2dc4da8a5d4169350ee2045693d12e1c44488f23e21c9389f27210a4c9462364888d917254f3)
(br 121
(k 9 31 0x1350ea488b129a54c95939156544b328224c4dc58cad1061f44d8934442ac650e622c4d4c328a1664e485003e5586745ca394f32c2a9352c620c978931361fc4590f25481887a4613504aade554670ca2151f12648cb08912a22b4459452ec1969a95525e214489032561949189328a2ad31087a3e8288b8cb2564bc989350fa214398ad16615a3c9511164dd13236224222559321765188b826a5544890527cab2a64fd1f0f62c43c95111620c2ec9b256194498a32362648d0518398fa4ad0526225c4587f2d254c4fabe4cc558970e64ac26c5f09953cb789f0fe6348d0b232c1dc4691e246b2855447a362828989713e54cac94d2ca4acc290a26a1fc6592b156204b49612da56447a222cc2145d89711251c26ebc8ab0b28289f2665bc4dd6509ba36478b349c23ca2a721454dcaf9472564fc3595b166a4808a55a269e844c8d90a4c4565352b422641447a6e13526ca09ad33a654c694d0d62cc8997546ca489ba7a2364149f84951c351372b620c358492f228a535311021fc535472a65bcca9852ea5944f88f0da5649c93d2225888888881ccab1dc4148929e23c958b34d42153d045132569392b219610aab91b16622c51a2620a1c8b147c4f49893f1232a6aa8aaa365d48281548112e2ae4c8b31369a89191b66427c392da87815a9fa7a5d49ca2e1791054dc479492348f8a2a2e564d28afa621a43c88121e444ba96d29e2cc14565194b7)
(k 9 33 0x46c9c841449d3110330c898af21a14629d3931c1fd2b13e2dc889320d441cb116617e23623631c9591a83943145434a093d2121628991132c2062aa558ea8f84ac9e90922244c938b7282468aa16240c8f9492221d48494127a24c4b89b1662ac81053a064e44fa2e0b731ca38872922048487121a17e1d482949282204a788328e4448388b1368183d09a1741c4898971a40ea4148888b40c478450e22bc4d8da25e499651865d86588127a27a58a1e13e08f2222cc43a625acca88b1762c44984fa0e3a95a15131c8f88b11e11a5b8970fa11a9c88112643c598c30f2328186819324bc1f91727e12c2c88b13e32c5693931c3294e18e5b8872a62048688f12e14511e40c8490d18646d072ec4985b8a71862ec2192b1964244994613230d1316642828c9c91a4244589b15e434a089310a4f489046c8f98649c5d92f21e21447847cbf276174468932264bc939374c483a0625c4f832a1a2b49c922046c2ba3e658a308a444899370ce1869593b28e2c68b88891a1ec4c92f10641d0321228a9c88110343c568971092bc4988493e4a935)))
(br 93
(br 109
(k 9 30 0x5156f2ca2444187f13e63cb194d29e51c3384e5571572f24c4d88a2aca66c515532de46d2712a5586f0ba5943d94f0b21fc4f88b10a2b44d5472bc1d442a1a31e9da2656449813528a89a7a9891b2f228a99857a1a236a384b9e65252f10555413e588b528a15e8685aaca2b4488570ce3cc4995b2cc0af2dd0f13e43849a06098aea262262baab215953c8292f2bc2c50d13346d0f2ca03c2bd0312619c8f0ab2362ccb293311e434a711b50c122a2847a7229a9a8ab21a4bc524438b749c434a2a3226a4bc8caf22c42d893a0683844c8690526a5bca3a7628a2328690a2323b8a290254c9e9312662dca48978af2922cc9d94346c49883a063cd5104bc9d93e2d44f48520a2b4b993544caa8ada0e2768488490f14e5554909f24c1cc49a3213e5785790529a22ca886710a24c9791e0b54c428d451452c44c54909546450c2556f4ec54c9d9020ee2dc8d24e26224c8ca5e2925c42295f27663c6903aa9284893846a7638857d3532a63cb887129a4ec268a8a32a08c2899a8a2248546cef)
(br 121
(k 9 28 0x24697824d1316650d5702e93e1a409f55c5508655889b4e19c5245fade0aad783297d22c2e4be9732465544295d6644bc9a93b2462553d0b196e9c82dd3d54c17298a068f89aa9e172a384151f11f4cc9394b1a65049c94f23c04f2ac93a3e07725cbc92a1d44f9650e22c422cad47c9d9430ce2cd5711f51c918ab93915a2d4ad8b1a461cc9a94b28240c9d93328eb788f867246a784f97234d1113d58440c49d4751416e6bc4292726616e5a8971461514c5990ca4142ac910b723d1f2464eca29411474bc4d8ab96623e6188f9628d84d42e44893e664b28750ca8f8b124615c3886d10a444a09452628689e82fd3927a53d1f1394344f4b91635145d48f04fa269389e85f93e698888bf10a24cb28a48ce32c21833a3e1a69c92e46d170bc90521a555311574d40b6a7b325942348da8e292a29390b713127cd30658aa47c2188528a1492ae4ec8991f040ac2468b64f8ad17223e5889a8d330c5a49709391a19669911664b28754f44f447cb711426c7109e89d93e5643d95b22e54c868b5222594328ad122ba9452cc1a62b4978b912228d3d08f27c8f90d16625c870b0a7a52c9c917246514b28912fd0f11b10555c4d85451327cad9771312dc46c4ccb723426d472ca26aa98a9a7a28e2828dac206547d2711f30c2265c88fa365882c44faae594aa933292a288f95745c1cc9793123e9c82d89ca2e4782d4aa84fa0a4d4618b713554c5522e1143886910a5148d93943cef)
(br 119
(k 9 27 0x2a222645c8797247c448752c20ce1d44909746c1ec8b07b4c424c570451741724b95a13124c9b099a3e51849a324e407b25d3b11226c2e94714620cb291f10f2363786711b0ce4988b23c0934f44d97913359c3585153124e594979791dd131274244789da3243c23c23d3d143534188552f212684a2e1572e64d4bc93b14553513544286848672a28f89d847d494144583d2aa1629889883224c1a8912ca2d418d5122e16aa688b8205494143d90f226328690a30cea28225352348c8aaa7a5c93e28a4d4348730f646c388930da2b44a95e3064257133a56cb687b0b255ca088f2722043295154c98847a3211a2554514523e97895a6a28a8396118e11f2b69896d05155ca094f28a16a28aaba3226ad384194d6542bd8311f0c6544930a892ab884291f5cc47d0909b06d12f2246328aa4830a2e8d8459512322bcb0a0a13d47c42867266266b294126a162a28cd93546c2a68f81890611c93056aae168a2a2e12a57a265b8ac83d8af514b29050c60ae4986709a1544582d08f27c5b9610ca28c2e85111714647c810b78812547504a946a988993631c41c2451f05788a4797d109584a8839a5621e47d3511f24e82941153091415190c744cad0a290222e26c2d8d322650c958452c622c752c4c3)
(k 9 39 0x26246c29c9ea4e4eca09532be45c4587f10226c91a764696f29e1fc3d88f08127c58d4920683811e61a0e2d44fa4e21c4e491a2e26a23d1b17d214a2941055a469e891a6223e448a89452e44d98e04c52756c4c51f27a50c4f9862e44148d25e2d5190c3053a3e9d92e23e4bcb7048c838830e6504939532865593921256ca591711e1748d26a46c3787b2ca2d4bf0754341bc6189f1122e44d89112a1ec5ba2622e8888fa5612723d3315b23e0d25384b20e174a28850de5788d89e91e47c8b9072a652c9984395e25c4d93525650c8992f272434448b916a2fc4689f51c53c83855262174888a3102414b1051523272534c59790b15bcad9172922bc2050913547c0caa2a3216e4ac468bf2768da0e21a39813e28a918610f64696522e424b78ad2f24348191b2b68398e504a193127a54c4799614f0752c4af0ca2243b91318e50c958831662145a861a0e1965b88194e15e4d9650b756c29c8d0b915e4f93909f4245f89143c0b3515170de464919352624f4b084784689e8752465f48f13d5849f05b2245a8a796e5942052b0c34342cc4d84fa1a58813ea38ee4f4a1a268788b8870ce23c538b71cca984bc9522e578b90a395329e879552761d43888113645ca1941262244468388af2624443b98653459a3621a27251c3791145c9e9611724b8988af40c45c5b9352461bc4388b1224c44f91b14e17c4795608f0954c4aa9412720b4a693520a4445596e21e4690d09a4f43a96511650c5993b1722445889b18640d5b0b091b12f4654909a224525652462666593928a4344ccb912b15632c469221392aca29790f65945b95e156224b12068381d8af196424a093927a4c44390d24666c30c6717256448823c611125643a90a20e2ac869232b22d4439624ec4f94312f40d51091a1e5f9a6057a5e594ad88517253c568912668194722e2245b89f1962c493))))
(br 143
(br 121
(k 9 34 0x16c218558cb31656c7f09f4fc9987307f1dc8191b0e22642651b4d4889392ca4f42d86b21a244670d61323b97b25659c8b83113746cab0a315445d5911713d24cb2a060fe4b87916a1564dcb196615632c4b90d21c2cd4f13e5f827cb321427a4fa1e22c25c4d4a38872643c85510a28cc30468911325faa6156236555791221a43c88db1a1268189934219c3a88711645c9992721e2043595312e30c950598879052221448b86b2666593e46cad0b31562628191b1164ec9389723c4c43989f09b9474d4bb86528c8193d0ce2149988b2e40b54d4bf09a9265c88f29e55c8193321e2043f85193e11e9e92b24e4ec4591221a0734dc1029f89525c2050d32c5c89906228c32c11aab939154188431460e61fc3493d2ca28c3903110d204b512a5580fe1c9510c626e899170c26590d166264398f20f203932cd586b29226441498ad60725194f4fc18b5e0ab2a24dd33196434a78a30622d82643c86313e14c408fe12c2b88512a15657cb992327a4c44388512a358b30b61cc4b855972338398234cb25c519121332622249307616c2989517e2cc4794f226126868612a6bd858ccc83b0898fe4f8632ea1accb21a1844c8a317254cbda1e1861864c9331961124a8b31462661330863f8a312a19cab24616c9356c44c8699d0692e4308998872ac5991607d534184950f2204468b93425440fea8a0a0f22553908d224868ca0950a63f8aba6a1323588127a5cc8790511e2e4bda4e1754c49f9510ab20a939174ac5349896b2be54c959052aa54412a49913179112c188f1869a898a9e4342552746cb7056c91a6a49898a0a54c958c321e25c44d3d24e4e43a93b3bc20a32c5988f24e4f4ae9751052665c9532b29882dd5b13732d0f2062aa8b8aaa3612e4c45585530c2ad1104cade9c882b0a2fa22823c7527656c558392565f4a98b922e3bc5b95159486832d3713e54c8d88921e4ec958971de13c3a8ab2d4b1)
(k 9 36 0xa992b1191620cb0fe52c5191e54c8790740cc327214686856a6e20e28cc725e163266214619965349387712a23c9f0cb25c0752c44b9965344a861a0646c4291620623cbf1071952fa8d8a311b4145688da7657c9192f0cb45c4387f11654c9b88124423c54cad25619c4093724c32c8791b17e4ac5196a0a732ca9887a0646c4991a18e898b913524625420661ab66649e9571224cc5888189712a2048889328e4bd1b1162e4898619032bc23c6b2560a740cbf26446c9590d2dc2464f91b1624f44c90d226256458911264484e42e46b28c8b826449a26a38ad0c712328c3f86f22c3a891a861131266390f2662c43598614e2d439a762441555bc2de53a7661893096276a986711a2b45a85b1722245b97b23c28c3986311a25c5a8b92764bc8b92316ea58498650b92a29188927225d2b08783995e9187f2924e4a592710e1d4a193b18629c9f058c578b12dc449872ce1dc9394631c878752762451b11b1232bd373bc2c45f861a1e5989184886a2540f9692fa1145a82f91a4149b91b16221ca71232b45199622c0c3554a723c4dc4b12b2bc2b52718e2048384cd594d4869110a9943525090b14e430c478af0ea9d820665ab24ec9596345c22c518af18649c9f0b524c14e5696e44cab))
(br 88
(br 153
(k 9 32 0x61a8a15eb28a2a0a2d4a193725622c4194d2a2272aa92b0c220ccb11a4d4b086b0a746c3e95317215e5584face50c27d0d1632322dca324e26447a0e22e2d51105150732c9a8ab11a26ca191724e898971264bc43c2dd1b1461964f93513509b32d0d12e54c44c86a5e21e29c3189928e5348d92f4449184f89b91743c8106b1365945392f22e20cb90af30c13e59cbc90d2325c44690528a8b95612b0e24dcaf0764349c8a70ea15e9192f09930c4588d0ae20455a0e2324d49e9310b54445b9052364bd5710f09f45c4596312e4c453a762762aa9b92325e54c0ea4fa1a2e4a78ab0751174dc9a8b91564bc5b88310f414af07555c4588b96a2d89334c0ea1969b92f0ae55c5588d12e29e9a9a623ca888b24e2326188194e21e8d8932cc23613e5b9390af2369a94527650d1319624c479232060ea4d42bccb1832cc265132ca49c9b84ba5615e13d2bd352dc28a445356142764d96a10d26cd30b510d1d44088f28a4f83a8991361dc3da068788d88c93543cad13125e55c9f857a564dc9e94328a24d5513729cdb032c9f16e8b9752a2126a28545454344454f206222988c1a4e46c4353b11125c2dd5711122e9589d957414979e6173286554a988326e48c931b649c8783b91746c46cf311b226614a290526a4645c9834ec0ea6d89f20e45c5693516e49cb293d20a5393904da36478b992b2265184ec8f0fe4145b8a709a22e499860750db43c8f29a55c1d9171a626243d1b11b4ac8c89a84d51448d0508b12312cb913724c55c1ecb927c1121a63e93d0da164389724e51308f0ea0ec832bcef)
(br 163
(k 9 29 0x2462bcef29e5340452bc15e7792659d4512e898c310f23c3a9431054ec48ca70a291e5d503098a065d4aa88b10e54ca894d27629c9599613d1e625c938c35143cd55159534c0a2e1960919de23caf414978518af2dd1909fa0a838919132625a847861a0e18679a7211729a43c6188f32c464b724e4bc4b8931e68d82bd1311641c8da6a087a7a5349c94b2368b8b724e27c978b91864d51107709e96e9b84f4574bc8c840a0e2de16e3e91911a28c4984bcb711a29cdc89ab0255c498f32064ecce8762044b91746c4f481a8621e0ea8b92f2a667425d4323288841d1b10e25c4991127a21e8b8d609b4bc53827ccb27615c818af43c95a62082a464091926a44cef0ef13b0af26d0f10650c2bd2b11a15e5388b12e2dc58d171e622e22c4b9262623b89aa3613546c8191724650d0710328a1c48785d0da545192225c88791320e9c9a6051a8a6593523225c9892f24e44c5b89f9264450d60c958c330a26ca997129a26a4c88b14652c515232865d44d55515723c32c6044595e8d88da7e29c1969aa0e23611a658994642dc4e50f59446c4f4af262464a183bada4ac53a762ae2be46caf28629d270879967984dcaf087a8a47a0627655c9592f2261192bd373bc1c4464ef24cdb)
(k 9 30 0x9584bd351865e4c291921a2d51311626c3588990623caf0db554568478a332c10c8c83387d41cac96f1354bc3594327c32c46a724344fa0e26c4193b15a272a585aa32554a18b326253c6d88f0af46c9f92f48c13b4d48c88f1355650726250ca709a83aa761fc4f9712de838b311e4fc2ad2f2864c50511b21a7982ac5395b1164e55731e50c479812e62ccb290d1862b4658f316c554595052864348c93b1962b45393518634c930931450c61d4169432469595f10e2369d88ca6e28a4f88d98d2e4b2891a0a256b8851a0e26e3b88f0b188346cbc88713e51482aaa276568698b9a0a798499864e4ef1170559976649889256c979b126a1a63c8310c23a88b14688808143c7511e3cc9f32c4bd850cb51425cc309b85c9329a94d1e645cb70f349c0d31e50f2c618413e8b8771cc5188b2a24d53b0519371144189f16e4445688910f1d4618ab11e49ca712b2ce2ce6d887af222693843d6748c34cc31960f29889b91e5781d49786d91e2869d9311715844bd3508d2e50f15651555034d4543d1903aa4622e9b9352564c44094325e21e36c979371024d53b0b91174ed13145464ef1170ef3cc5593b19636c57897a721e69b83d14e23c259111062b44f95523249a7a0d303aa2e10f1d5230752cd651722041648d12358c899192864c44189315636c54d75091a1e9782047549c798938f30a736cad11128a2bc3508795e2a826b0a9e90516a41d03)))
(br 129
(k 8 30 0x488cb27e9fa1e174c323c51467172224978438732b650c839a6246b08a3a6e1328882e49b932958830af07256845c6710630c930619172b22bcb088311624c8f22250c9792b26232c750852341d4b30b92fc29aa39572c65944196126649cdb06585c47545c8ca7a2e44f4ad08a22c498db25e41c419112ac1b69b8b328e41c61841d37464214b92caa8888891a0e45d1b00de2690a1d4aa965112146106428979265ac51cc322245c4dc8b91111143ca393649d3d14f46c9908b8ea5583501fd552924c9170d60e4378830c323c4298514641c8d9192ea5698e21e44451d791225944288d1a62fc5c88919428e6d96a0765bc3f9770be43cc714626c2384995e2b4938870d650d471b61844492b1662ac6191717e59465a0a538f3)
(br 99
(k 5 25 0xb18a320e464a28652121fc4b89b11624c5c9051122345a92f26e4348889f22e2cc6591b)
(br 85
(k 6 36 0xa2a3648cbf96f1a64f48493922e28c3fa6e5ccb39432324ac29c970d62449d845c911164244c93916e48c95a0e20c41d2f4cc4cd5f1171d45989f9861bc4389f15e49c5f913)
(br 101
(k 7 27 0x20e99a2e8788b1365b8910ea1bc3d89da1a19c4389714650c4fcdb15e13941ca191b2fc3984890d2725143192b2b615c398a313e1ec4394326226cb089530c16e9991e24ca704acb729c7f02487343d3d10209745c9894520a79913)
(br 136
(k 7 22 0xfa5b88d132254518b924ccaa6e6849a87515e4bc878bf05ba1e264b29230fe2fc8b8732a6434408b91e66985ca1e22e5b88b126539312c253c5194317e154a988115a25479a7a09f43c8b8710fa204568bf1e65992709744c43cc3)
(k 9 36 0xa0883a12464879592721a69188712223415e83aae50c2dcb91164c486813291a0eb292706b2824e51705b81652b45cb29a623c2652f09948c595390852d4524910d31d44187311655c3d9274cc16a6da7624ca705251b2469b92b10650c6d8b53cc24c8b94b0de21c9d92f15e22c519190ea1fc87845d0f1e66989724e4d82dd171164d4a193b2624248c89ba1e28c9390715e4f841c8791734c49a8a798af232424c794f2be54c9da3651c8796525e16e9187991b45c2dc8290216e9c8799060ee26c75082965264911191fc93a660b92649590e04795e999952d2184b290725e43c9387f2a626c3993710228cdb031a56244409471e64e49390f0a745c24d650fe1bc4396a05cc7996e20ca095f22e8d90520e4649392321e1649d8991b62443f8754cc8d13716e28c28caf21252cb090721e49c4dcdb27cef05c9de1172ae7794727cb094f27e28c9794b286434489370ea8983bcdb09d96325651cad90746c9b8498ca5944388b13e1cc5c8a329c4d4f30f34c49c9090f345c8786da261fcad0ef26a51432857a1e49c3b90d13e5f817245ca69651221d4d308b89d88b95e4bcca98529a56c850465e49893511e15e4a87723250cd30ea4c86910f424b089329c5f88115a49c89822e539a60d42a9350ea584a98b713b44c568399b64dc4090917e778699e69e822e56cb59a62d43d843d3d0c24ac3d8971464345c95b4ec4585ba3649ca88af1265396609da1e21e4787b2b22dc4994e1268b88b8ee20e51887ac22cc5692708d9451b648ca7107424569272824e498a8e1cc0995150f4f415a8b812a348e6246568a2aca4142442d0ca0941957d09a11e255510ba5389e93220e214938ea26611e8794d212174828710a2b09de08f2bc3b897236a9877a2622e408a288f21e3f8b28db13346c389732261f440a1a3ccc3)))))))))))),
(br 100
(k 9 40 0x24a24a2e4a692307a154b092d2ba5049f93729c3388f17e2dc5194d0aa22c618cb1b648c598590bb2846132a24c3c81f83119e24c4b86914d12720e3bc46d37584610e51e42c8b906120426e30872244584350db154518aaa46468728611158d36a2a4368a396117226c4794b27e4dc48ca72ae2444982d10e504a508f97251c65049a4a4288fa8614a7b824ca3059d0724a998653422cca796d19e5d8146838ef25a295332da5785098e0fe9b85d93614d46c3e89b18e55c9f91724e2cca79231024dc429435842f6838daa464eca19a10ca54c9792729e3bc9b8c70c733c8fa8e2ea7b8ea1ca4ccc88c736a6141951f1de25e3948f95527648c3688d2e43c848d5529e1e4428ef0ca2046393729a5b4b08ea0b90ea51c3ca0e31c9d8812c2ba88f9ee17523e48c839764ccbe88f90e4dc644f7295510544a6a66584ce9270a146c8f8bf2ec266399862864d89db2220e2fcdb19d51c20e5d93e266544c39710e55354f1612829b85d9ee5b44b5232740cb61d3305336c142529ee51c61d3b0c33bc4ccb30c309d2de53c59b0e9385999e2ec29441ca1aa63bc9d832c2bc32c4ed4f2ec7354c1a49d17e8b8aa883a7e6d9470bf1de9381d48118659b6608f1ee58cb58672a62ed6f0c36cd1f1330851a53705d8db1a4928b717e4dc519631666381864edb316631c518a647c2ec5188728e498f70da274b9014a5ca6658c4cd5318e49cbb11e2fc9f8a98a152c4589b14336c2ec5ca0e14a36c9f155142658a9a6e494a38554cb24e1d4f71fd3d)
(br 93
(br 131
(k 8 27 0xaaa861caa387516e286a685f94a2868f92507f13e9988d98612930cac94724a16a4e9232044cd3d05aa3e16e3f8ef13e7187192953c51c4a5431122bcaa961534c896711a29440877a8245c4493d2fa14c94a662664f8c1a4a266a78998fe186919420e34b4b09330ea5c4af94728646d4b13317e4a45b89f16a2a48b8189025584288b94a10a9489f1122744685d0ca3947187f29e52c928a3a465c88d8564a923e2ac5788d06a2a25344297209e4ea661963599e09d4cc8f94f1722a4a69732da50c528a112a978b88a6ac61552d5470b52441a4ab0e62864e8449ca29448d4f2962529684a4b512928450d611411cc50cc310e2c24e9c60e550c9695d0d65f4ba92314a978a3a4a0e62aca69294f4db)
(br 143
(k 9 25 0x534235434142a53b1255542485c9ca1025642e90e0822fcb50871d44284a44125450c9d947274534be94f25e1569d95916e254a38561c627cb88ab17c11a7192925e25c5b89f0c72d49689d2763481ec39bb6274aa94f27a2841ec6917e252cc8a6ada2dca9abe2aa1c6b6a964cc09d5f44f4b92e253d3313364c215530a914c2e5050ba1ac1bca305c95d22429a361332a45c9660b52fa9994b23616a2086b1a452d6d1472fc54c9e90e678ac94d28e494ae94f27632ea99551332cc2ac830ea14cb9899a4e4b471871a8610e4a8a1244276ae92f2b24f45092d266528a194e18d2843888d8029c6aa9592a21564e85096a2e6b689d94e14294899a9629a554a593b51c29c9493b28e2085a85590a28c2e9171265c84e8b715628c528a7106968a695328e2dc71853276096558c892a5b42849d07b0b950c4ed6b16320c718b714e39a7a618a898e2544b917252284ae84aa9a6a43f96d224a78a1a7a1424cc7b14e0d24f8a993d1af0de328a713e4a53b12909326657cac93b29e398a552c2249e97e2965b816aa990229694a5a24a4b4948853521845f93d0e243861533052a369d92216e4cc20a5094b24a4f86538ccb)
(k 8 29 0x16a25d4122448ca138c48c9d0b527ca78f72d22acb19c69d8e520a29421c8336d432362544f49b065493a867190514a3dcbf13d0db48c52ae62bc4f5332be2768b816a51ce35bc579860c30bf48c4b87198e17c4f8f714a20caf93322ea194f16eb38cf0af8378cf54d171535fca888ba5231ce496333a5c43f89116a46c9199612317e53c4a8b91865348298b106a19331561fc5795f22e33cb38508f724646c5a996aa85cc5fa4e53c5756914e2ac5989dac24f4aa9712be29e9989112715e61899ace2a6658cf1433dc96a4a27697816136c2fce32e614a9e8b916312a284c349c36d291265c5430db286598a1abe18336c94a9e54449c8299e14250d2f04f4a51c62d54331c50c7194f18e33d67058527274638bf1862ac296449c61862d4912e257d2513d5542e29d9551726344e9792d631cb394d25245c6792f46cef)))
(br 114
(k 8 29 0x8b8955e4a88a72b250447d1732cb511a4f4204b713d1161fc5b8b52ac4f85a97e51c5f52905443a87913e8f96a6389e93623e12e9e8852a22dca793720e2449993a32d1b25251c9d88d8d659ca7899a3e1c43c8c317e20c4289b27a31c4689f33c5788382d5532364a44689d0f28f93d14b2525f84e99d1c414a8d92223625ca70c32dc46cab09d214578c728c2aa4f44d986674a889ea7627a4e9611434a417e8da4a14e2993711226e5594f20e5c8a39b618e504ac96f2a251ca7907156494a19334bc47c5845c89b15654caca86504a79370db4a52701569393a2bcc314e24c5f94f0a532cac94125e36c9b9660b50b523e12655a660b4cb09a274468751362cca392f15e2e4939421594dd23)
(br 79
(k 8 37 0xba9050c74a43f92d27a8f88b2f629c5b8b30b52fc4296124a16a494f712a2acab88fa9623eaa9c60a947c6d1360158f61ac3a87d11224431c9d2ae4fc4a8ab10a52c369c61724d89196620c53a8657c578549252962ac4295f2762d53708b3bc28e6789541c28d2714a24e2969e90736c31caa85190a4944a8cf32c32caaa2e127244b894d29e50c8393d33e494468890fa09e174b912e6342d4548f75543585651f27622c938f74142e54715e2dc4a9231b6295330aa9370b51d4448830da718ef22e2ac5289524a214839272964cc488a71b62cca1)
(br 163
(k 8 29 0xb187f47c529bd17138c610c70ac4a95713a4fc1128dade25e6d94f0c72bc47d530ea1c6938519274ec7b871a4616e1e94b10a16e36c9e93b2862949714b24a60caf9431022949d8970ea12738cdb10a5a84194e31641c9b97517e26c23ca72aa4bcb387f14606309e22c5189d46c9393b2ce5785ca7a53c7b84d98e20a2248333c05922c5188f2d43887911a20c554b92ce24d3310723e4945c88f8930ce28c3c83c8ea12e3b8519792be508bf14326c1de47c578ea3488f8fe143534bea525a83a94e27a4a48f8b52542bc5c90612629c9e8c7294159494b524652c3f8a735a47c50d4d31a4b43088512a2944193d274c304b9c616a574a694b1375543197e54cba833a8620c5789b10511b2d4c709b4bcb094f1ee3bc2d5270af172838a50c1a6e918679614ec2fc839b61b69e8578a34cca9)
(br 103
(k 8 26 0x1592ea20ca987b18e49d1f2822828d852c5aa3e4dc9d14e4a4579c64bc2cc2cd3702448b38c8d95f29a53c9785347c348af4cc53c2a4e323620d8d08f8b52c255c539292822bc4e94f38d7f11b26c5644cd632369d86753311646c938692524ec298c70f26184885049117247c968a338c6195913a20c9492f41c2aa5ca7a1592444d89d25e28cc697f10246c938f727a9284988d9221dc3888d1362fc9e8c3106274c58ef0914ecbf825c93a3e5849b87f14626c5793d0b541ce308312249463889236634bf90211755446d1f24e2cc3396124a25c228f727a5c956038c9b91b47d7908941c5bd5122e2acb51361225989b9ee1b4388488f216a408449464f4cb)
(br 148
(k 5 9 0x13a498b720e548a713d2cc3a8c70bf2464cc838a753c46cb9)
(br 184
(k 8 29 0x718cb2ba2551f25e5049d89b1664188b0f22944b8c313a5bc578b503228fa0a41c658720b43484aaf233a46854aaa1d423c8f88399621c5c96a1722d41d497136574308a91bc47c4e94a1c6579221962454f1070b511b2fd1f29e5385a9550ea4cd230e319653ca69172824bc38d3310e26c9d8bc96a2bc4ccb711f2e4b08753dc13a41cc327625c5792f16e2a48d94f3bc172565791ee1e4a789d0912fcc693b25e928aa8ef0ea1e45b98d2c258c8392f14a4947b9b60a992f12abc905244ba8af1ee41cae82fa4898653cb90b55543aaa22aa494c7)
(k 9 37 0x28661836a1d44796a83951554528719726342d4b09512745f855471a0e2d4919464ecaf92f166186938618b995910e50c3b9692be45ca689d2d4c68ac94a2aa5f95d05593a2943a94312e96838ca313a5c841830d33156488a517e8d89f8cb22e3384989d1725ec659661560912ad63316134414bf0bf2d44e8b92ba54850cc326693851a5e09d30d3b47c2360f6998b324630c93ac65b84fc7516a5782dc5a99649c919072761d54f06191f38c38c24d0713a49cafa662dc9793b1522248d94f3bc38c2aa7185a8c341c518b313348c505a929e4898d1062dc5792f14a6d8a993f29a274a92de4b44288d12e5a4ae9510ab2d45088714a2cc93858ccb50d1f25e48c54c8b11f2e49d8af1365846d8753dc47c08747ce311e3dcae88d2445295723645c919272764bca081027192223452a8627447d672c21c6a789d8f725e2dcaaaa217e598719722bc778755fc0a1ac646ccb47c9382a5550ee204a79ee26c12a4888729e5dc8d92710a26c5a95320e718488b21ee4e93b0bf48c082658e3266598829721c6578b74dc1fc5e4b52be5647b88d1b61d45b8bf1729285294d14236ca082dc5f90636d072de4dc9391715e52c9d8590a330c2549d1729e850c9193722eaa8554e308346c65a3e294c701468d8e3554928a52843c95111a224bf9371562fc0cb1ccbf8571c620447875244b509310e5483d8c32e428cb7083274a7))))))))),
(br 137
(br 129
(br 103
(br 139
(k 9 32 0x2757512e52c588cb3323245dafa5bc9e89f0d25d4648bf1522b42985d19623caea4a23e15a15abe9222b258d6f0ba5d46596a1926385686f11e5745895327a5bc468371521746589761c2544e45896a3c8beb4a196ca8276baa4a1e4be89519624ac3897176338ca8790c92748505997d274358c71562a62ad1f2bc11aad8adaa65bc1a53d0ca5e44f8ca90a27a409471760e65a88f5a45bc2bd3d1994cc2bd8316a51d6115328647c4f4ab2de52ca38b196f24420c57a661562bd8717523c4f479176aa8998c92764e4a398a28e5846385d1022d4399a615e0cb1bc4f87b2964a8b514723c1e4c71562fc245892ba0912d455095204204b309f0f2ca8c53542d42cc568bf10a4f4488971e40b6569070a625cb88bf1564e8cb1472c416cbb15e2c227c338c72762acd330c24a24a4653d2745f8910c52a45d9690d62ac2ed631432665a833aba13327a33aaa106574ac82906656c5d92506e244b086b15624a5f5a716a41c598b3a76578b18af3545ac5554734cb9)
(br 131
(k 9 27 0x928ab4cc3498d10a5345f94f18e27c549513244949d28e10a18156cbc85793a59d251564f4554baaa2122a38aaa66a083aada1272ec998cb29e27c5792a0a3a82654408bf184d509ca6a2544896206b504479352ce568585472a22bc9294f27a57cb491b15a49c4f5532e42e430853574534c50cd95d4ccc486b564282112719790ea578d50af2a44e8658733146d8579062d63595f1552fc2fc2fca350c2fc5691e1412bcc70c534c50cb591b15554cbc9562fa29e4a9622b62a68d93927a27aa7967056a6ab789a88f18a4f5334945b42bc910d2494ca9591a63555d1bc5aca785553329e2a4b4927296296296adac61c69c8a69b65f54115d2b69a84885ec9126aad8550d21ccbc9bd296a98998b6a9ab78c50a0ada54c4f93550c2fc38caf13e584a18a1a665bcbe97716f4d4a58d511e0e62449a8db274274bb13515e2acd31795ac54b021332bca096729634c9389d1625b4b194311e2a45db2a0cda8653ca9ab629e9c8b798124e52cbba6a60c4f90e2b650c2ed4157c5c84393517946c718419aa534b08a59720a1a6a438b927438d390871225884e89115e9989998aa396a15628c4f8489760ea46cad0d5634a895908f274bc89e96212231c6a9415c4554c50d313a5f4b90af8d35e41225aaaa654aca6a2d628eaf8d31563589a85da669384e8792822a6488c74e4c3)
(br 143
(k 8 31 0xe30bc94d1022acc88bf1125a93315a325271855442365a95d31654c399b52fa2b4a89693223245fd334d42d229a5a95d1922b5271a4266ac8bf2e2644a894f26ace850c4d4891262fccd9335e4c88c52d22b4a897229e2a617230e5dc20a360c26a9532d4998a39c6266da9514d4b38c7554b6857851c598a357c4b96d2d22ac718de9e85aa961122667194f0ab31c2d48711e2fa4d4d50bf27459d4b02b57d2d5474e4286555630f6286c38339222a65789d13549c275390d25c4a796703298e38c50d7d09d54c5f55f565872ba2c4cb9693366342b8c92c667c554670e65ace698b18a6dcd389d15e1726382253565454ccaaea5c43494f46c61d3d15f52d250ab1594d44d5532b62b6939250b94cc4d57d0512b453ccb04ea8ea589397e11e2fa1843a8f231458a7232e122c28bf46cc3)
(br 147
(k 8 24 0xafa9eb49766a95d2de58d5b2f636c718ab31615f51cae9872b2b08d78c54cc57cc90ada8e4cd9b2da59c4d4aca722b2928af9356444e4a38c50f22744896d2cea982d45e4719bd13e47a8e6bc998c917e49423d4d2722ccb396d5f40bb51ca98ca2fc51d6129a2ac398c90c94cc5f5391122d6a793d133645430bb28605b355470ab314ae8d4a4a28ea9861d472d45696d46423253d471c64e4c68baada214ca84aa7a27a9a89e979494244a38812722ccd516732541)
(k 9 26 0x2761aa59cbc95513e20c5788f1dc629392864f419c5bd252862ce2fc498de23c4d4c327a10615a6d8932aa2e2618d510a1225c8b19a632430c8d966c38a18fe2ce5787189cace6584d55511e5a90e166187565674cc32c5d8ad11e27aa98a5a72286b08bb8d315e2ed55062aa28d8a59552a2b38276238770469985928246cc925c4ec8d93926a604ac9832d6494b78419351265648d85b56c0b64ec870a62d42591b61c1e4c30c334c2a45aa960b636cc50971664d4ac8219065d850d2513b4f49a9552e4c70911352d661cd594d1962f2488afa9e2c22ea5c8e306f1ed5505936ca5a662f29e82245da665546a84895232c5185c8aa1a4698c21ac2bc5cace31c0d25d90e06dabea79694ec224378791024ecb39432b2354308b11464f4638d310e15a46c6a8b92455d0b90de2329d93d314ad9752d25642e53b1122ba2f89529a238c70ee179172a1858ad2214ce97d2ee5648c90e266575670972ea1aa69aaa36c08eaa95e08e1d4578891045649a94d2aa50c2745794d35699823cd515428c412d20f4ba85791b25c354208630a64ec568851025c8578b92861d4ac86e09d2ec3c87534a2045f18e2c8aa96115b5f4a59672325a44ed4d1355ac2e575089104ac8d618523246d3b31429a9994b18e56c11d612d21d48c85caf25545783c90a2f22e8cb1aa0c21a8d25a82bd7d1690b15f4b515d53c358ac98a4f53905486395ea79970379762ce5792228c4f82ed4f19656c488c72725693309157413553d7918e564ba8478c7224b48a9236574b50a88de5e57d05495e16a4887110216ab39350c2196479c60c72d49995d31a5f4308a913a3491904a9229ea821a62bc488b096a31a3095113a5e44ccb10b513a2c4b913d31423cce91913e4f44f4c52b229ab0a761aa2d4628ad32c1dc5c88f15a1d4208610b52043c8a78cb33a2b4b109128d3509d18a4f53930d47)))))
(br 131
(br 113
(k 7 32 0x4f89b95e658db13625c2784a8d22823788107d1ed4709f2d43f8a38ea26e4995310624436c9d32a5bc0b55349f0db314d50db2b42d62bc9f2a215e4889d1062b49c95618a36c8f0cb1565182bc55942254309251b62b4870459b6314ae8a314267c3f97f2de26c578b12665cc5a8ab13e494bb1350bb51cb917f33e1fcb78ad17254c5184f956bb82c54724a20c9c8c516a5dc5d9a61262b4378a314d13e5a8bb15e2e4c7)
(br 98
(k 7 22 0x13908b1d42c4b694d13d5bc8d8b930c55430d472725dca59431b64dc6312b28e5649b8a91a6288b792725654c2953717eaf89e8db32c1b69b94d27c13930d4d12654cab1552724acb509b8fa63854cc1ab692851cd52ee6448c9873161fc4b8b91592aca59374cc5bc5c976316698c730e5545785db4e2969b9534f4c081894b5b4b18a3a722da4e54d0af1f464827ccb1562ec32caf4cc5fc639955644f4a38bf56d17)
(k 9 30 0x33a4e4bc94b34ea3a6a50c9b96324a1fc5f91706712258cc58a397134ca18a114d4e53d14708f4e48d8bf28c25ca9057a6a36cbe96a29e2bcb7a660c330634d392ac16228246cc195e618bf4ac062172a78bf0ee2bcc312e2a4528b50fe56857833a6194d0e6174b68911f45652531650c549626483253317e36cb19aa0ab4cc8d88b15a2443f92510227a548a30812d4cb0b115f1625e45a8a915ec589b0fe24a2bccb14223ca18b917e4f857ccb1464cc4f967286196528650ea254ba8bf2b623c294db10a10e5a9125540de2fa5098620ca59370b59625f86b0b7a8ebc8618a6a666a8254af55416261ca9986654a08bf2d4324631722728b8ab0b150c5492616d2b49c9432c663819c11e4393a2b4509b60ac9aa5ed4f24e4acc30c362c30c932fe1162d49f087294186a392b2e430c47aa226a28e438a0a564e493afa1b63f827cd532c2c29a9431472aa2f2af8528fe654294d52565ccb6a821b6cf8afa9a29e4986dafe32d1b13528613d55c938c92e65dcb38a5504ac93916a55830d4724e5cd6f0a0a8e4f4a788319232c5c9631262acb795e0a9504cd8b11723244997f2b24e4b797725649cbf0611862e4c71412ae92853d3d14f2f662d8d2ce50c4487f3562fc2fc50d4f34cbe8b0b4e5bc504af1414e4ac96324a8b826aa388da8253c9c86da8655c9396f23c648a5049da730caf0db1fcbb8c714745c53c9306dabe5dcbf56c27c60caf0ae1ec4d8770c32c24b8cd9260ab30c5789b126c7833aee11e458b90470b65bc47a2e5443f8834ccbb)))
(br 139
(br 99
(k 8 28 0x1046297634c2fc870c620c3989d8d62c6598932d61aaaa9372962b49c824c598751764e8a134a3c96d2a62e63a95b29a5ac3786a97e14a548811662145d98a14a5ccad9532ba584b48730ba234c388116634cb9026ca52ecc3831ae6356358b7b522bc398d3166176c5852ab65ad7515a5541ac5d8bf0e62fe4d85291e63c2ecb965414c8304e4891262a44b8853144195515a21c468820892743549b1721045787930e1ccaa96b10634a7a0478af1361e4a695332a2153d2aa629960de6bc4f8bf324274ba8411a62bc4b89b09d53cc30bb2c62fa555390fa1cc3c897356059a7ade8b5ac6a589e996296b9865a6e19220c258449962e58713d30c20c6595e0e6ada3e08909ca7a5bca98ad16a5d4be93a8f852afe0ce21493173342b192726e23e6285553d26ebc86f09d2ec27d3b09315a5f8629965045acaf09f34cab)
(k 9 31 0x13d2665bc559611370ab574af94d2de5c49283caaa1cc51cc92fa24ab0864aa62b4a095e20427c479760de12a62855136134c086911e1cc3e87710e184d5023d472fa354aa96d28254caf15ac381bc6a95e0f2588612442a69c925286504be9612fe12c308652ea2046a8bb2d450c555372825f4b09971aa5f9024e9922842e8951262144d8b08851266649705611e2cc4d87e332588be9531624888f85da9e63da71991dc27c6285691e53c589a723e4e4b513b15f62cbd82b3362b42d86b2e635455b2604eaae4f94b11e3f85d8935bc47c9e90e08f275ab14f31e26c57d472e647cd584fa962985d9992ea3d84cd4b116314589531e423e5ab0e11627aab89b2fc274628b1141272ac8529aa15664857cbb51c498bf2bc122588c91026598658c2845d80f251c51d37314a51665553d0d21f427cc30d894a5c8b50e621c4885291a28e2d45d89114230c9d0578b51729b91214ad3851d3d58431453ca39392ae50cb5a7a1ccb896316a2e4a68bb24a1bcb106a93a4dc318c32fc09f4dcb08b92da142584bb4f4b19551371aa30c3f9a713762c5f8950fa2745d9632da6289e8de56579027caab42408b931e5ac5795616a5557d34c09e9764794115a47c4e8932bcc985fb7655c1744999317655ca595f5c4648b91024ed5b))
(br 105
(k 5 23 0xf238c5f851ce32d43b88d2b618451c871662e49e92511613e379670f62ac6192b1222ec5895f)
(br 99
(k 8 27 0x16a23d9538ca18a514d2ecdb0fa2b49c81371d4b532619c478ad36c38d4d0b532c8d8a560c2b5510db24ebb89eab61b6d39710b39c69d96b10e1f4a92aa0fccf97f0c638c3a96b2de10e0bb504a91125ac3e8de1c65794d0bb5749d8ad04393b2ec4795529a5643f8550f21f45796a2e42e43e96b0bb4ec2bc3e9630f2224a889d1462342d4b927a7193ea3828e6d8933065ccb693b13e56d413246552502ea4e8de508b90fa1dc5986b1360a6aea26d473165acad8770fab984e88e0de3f93909d25c3c91b2a22bc9d83b92661ca598614f4ec1d45293b36c418d51761b6a695b2d65c4464464a7a7614a9b9791aa5c452d390cb4f42d46151c9298a04dcdb2a64ea7a558a385a53554c64851c875642ad550e360c51c9f0ad5c45754d2da5441765a9254e40ceb585ad4727d7314d2aa5cd4f035ad661c13aa39762ac8d98627251d4b0a397658cc39690ab186b5855b065b451d4f1969e851cb54dd1f)
(k 9 27 0x53d3536ca088f16a3545185587195d36c36da71765bc5a8b7a9a29aad8a999553cb8849d3d57cbf09d1aa314478a34cc5fc6a8e316259c6288f2a6c189ead60b14cca195718a6486d8c918a675470bf2e459808ea39392b259c4ac9ca6615e5689b1764e85d9791664acb3ade12b51c5353d2662d45d98a147147282af93917e578c1b5663c5cd9b15a1bc2587b136478a395f29aa984e8bf1762ccc908f2be3245f8c525c4f45f93e08a4f49c9562045c98629e57d510ab32c31665cb39570f661ca78d52c6af99b2d646cc188b02ec7715a24c9c88b2da53c5f8c52964f49387907755c9f0872fa52ca388f0f617eab823a6659c9d0bf10a23c5187b1962ac9723661861aa630622c5d866d2757c4b8bf27a26aa98930275730bb4f4b48370ee2b44b98654c498354cb21c45a8e1cc51d1b0bf2669b8b92bc284af2ee619271022e49297f2c62d64f8d0a7220ca586aa661844e4c502748d95ea397f2c62fcb109d2eca19371122acb50ab12e2fc459521350914ccc797724e16a9b95605a94b2acb3ad624c9393d5343145acaf17246d470b598a3d86590e0bf32c8da9e33654cb997626654c9a99729e49d2513912e49c92933156479c68f93b))))))
(br 101
(br 103
(br 72
(k 9 26 0xbb0559aa26ca68548ba236a3855afa4fc448bf08112a588db2a20ca6486a8aa176428c20bb184970558c2544a78a313e728559372b49a8728a19192829e81aaaa15a5f98d0724e43083291227a2a82a85da4a5883948d25c0f5790b11741ca6490a1624a81ad413541ee2869e8ca27a4a8bc8722f24289a82d2248f8b12a46f14f0ab0892a25689e9aa3246f166578838af0ad13c9c8970c2394c308911e18c5486b0ab0c636c3ccb30168fe2aca91792bc0c62a8350ca1dc5984d1045d8a21123c838d7d144ab18624ce09a910e2ec4b815082308268220721122b42d0ca1e89a84214f17ebc87334241c3c86504210a4492a12a0e4254610651345e48f0610f41ac4117422415e448449c63585d8af0d42544709a0e6a18448ca0372247b8e302a41cab1a446c0ba4a83d06a574e30692b45f87703924c1744d1661c60e47b11b2ec12e1c98609722e4dc7b8510ee22442afa478dc8891942f2be8c22c82c825c8905947ca99432da644308721747246511e18c3b8b315207b10a4492aa68c897d0ba1844395522e51c9295926a534811590579c65bc5591b2ba2049d87556d5445db5a714268a8a9a8c85d89aa0e1569988f1070ac9c8af8f73cc2acdb1071747181595e588282bc93f11e4ec5f97d29a4e461354b5)
(br 60
(k 7 20 0x1922542c8f31ca27c598c315a28c1a4610692d4a888916231432a578c512a15e1a49c96a2b4b68a3154324588ad2da2d44f8a32ba1ec871172da544650af372de829ec2882324548c322e54c478d50a6882628aa8321aab080c9621aa5f4a6a320fe168518b50c42a4690b15b559)
(br 52
(k 8 24 0x650af4f411425ce516e24c4104bafa57912234aa8578a2568310f30941944a87215a4088d88112627c4797628621424c4a85510a2346f21c076077254b38511cc2d8f70fe4482d0891941884a9021265583987195e1127b8ab1b623e8d840a7e6e4ce92e5a879825c7191b1561fc891521dc2787b0be5a84a91e2f23684a91a21461024c731ac1a94b20e102238398b215a32857a6e47c4797928e27d170a90bb4f4308ab13e2bc7288d26c061224851762824682b447d3d494a904695e47c552da06b4dc2bcab17e728428bb194c9054a7a1544f87f15e504ae99510a10a2b4ca8550ba15a4aa66102468251175641c8871c42665d8871363cc5f8ab16a6a8c3)
(k 9 29 0xc086d0fe3cc5d8ad0408e62bca891b27e5a821cb56743889f1363940972044498a1129a862a4a12e2bcb50b50ca174468c90e2314871aa1622d4328c50e2354250b10540e62bc4d1aa2d42c48d15ace840aa20e6188e50a91920c4224af162176928d510e3946d0428730da1362bcc50730e4a90392542a48d0b22b41b4c18caada234b106f21c194b51ca0c42d44d8f315a52c5d8e50d56048b8312c2408cc9792da192a0aa20cab212518a584a92fa1841cc5056717d50c4cd6123e44854a2e4dc102c69aa2822a4be93711a648ba871a4ad08548a095a5853503554f1bca188fa2e38cb39372fa09ab09350ba8ded084ccb78e653c2bce317652cb089b49559062a722ec7985bc7332456ada1121345f8b313325c4284b9e62ec318b708618a1345595e24c8d8d50ba1943096a2862b26294b2824dc2bcb523609b3140d6314450b20672d43d0ae47c7185d13623424912325810e216a308d521c19d2d4e50be3cca388926a2345b44495a0c44d8af0c2a884aa7a20810e7288224ca389f2721b4214ad0c241c388a393f28c254af1aa6184284498a194ab2962dcc90af1b45f8b30af23427c590c221c379b90fe2043149708125438d1f0518872244a8652b4388d508112a26c2696212e3943283115a12a4096a08a32426d170da0a25687f09328c2245d0851bc324650c90ca144379790c91ec8d05d2540e67b90229e2248704b92a2cc5593904384f224a315a17c9982895e134b51aa0af1562b4a591b10227c5187f08cb160427e7293d1622ac8b89b13e3549c9070da2b4388409462bcc30438af1ee5a86d13e2b49c86f27a1c49f8578ab2865746194b27e46c5689b13e5887b94b27e6484488113e324a35b455))))
(br 123
(br 82
(br 52
(k 8 19 0x324578b7176316b791f18b16e5e47994317e61cd517916e999410f34dc2bc5d8b707a3cca10bf15a2ec9b98e11624c6324a24c5798e4cc9289109123c4588103798e5a8cf88157c69857a6e10a3184086998e234b7236448638e523249447cb511e5e44695d0ce34c4b88f9792a41bc9106f284ab1192f234c4087912227228627ade25c5488d97604a50d3d11a0623985d87d0fc2a4570e4244574a0a2e4dca993b2d25b457c9d97658c684c91564ac72823d5d3cc6d4d0a723428f8258bf2be286a791f0624dc34aabad24941042251f142558aba664ac4dd414f461)
(br 140
(k 8 29 0x10e1ac2c95116e24c128890b154cd09793064ac9b8b12c622c9997d04f585b910a2dc7996b0bb286af8998b2116b6969133544654a188f2a6575411845045bc2446ac63a869eb725842c8b996f54413d50d532ec122bcb1e0ae5e5c104a1256e4b111220e0d6af90a1435e4a9a365a46f08b89316eab831a9e5984788b147192176408b7256614a88648950845892515edc8890f26288b8aea8e05d9529e93727e4cc958e50615f4194c96e45e455d3d2564cc2dd4f2e2164850c528e4ad412d25b44503594313762c3188f1221c48956449479847a8254c5d53f26e1e418c892da4acb5)
(br 85
(k 7 22 0x30a6627a8b893282494d7848b162144f58d0b1893244a89251ca57579048a7a1662a4a8872902309590542a2308820ad1ca4e449a7a504b39790fa4ac4503e90a204390f3094394428839224acb509e8ce2b83112509622e09e189ca184518d30e52d454847922504959120674acc50479123163284115a3148f8b30fa648569411922ccaf93312a2044792b1e624469837935394a1)
(k 9 27 0x2da34a0a945cc75cc2c4639391e651ca1aba2ba31c9e8e50f24e44530a2baba96f0872ea27ab99672f255ca19852561169d9392b26a89c93f5f42dd330b9a768d85cc9fa2e4cc3d91e14229e194458150922441aaaf94f26e4cc611129e8488a8adaea84d5612e647c4791b3824dc2096d112164450dcae65b49a93b4e44ccb69175f426e57cb08129529e8bb2365f4589352da26aa88895e4950daa7a46c7297d2ea6152b2ea5b4d098d2fa54c8d92a324409528b92a46c9b8e508222cc89532da5f4450310e46d437ac212a5884ab2a16153d5113d142bc95926ab489c93d2c251c478508aa3ccb79912b228e3c8912fa57d250aeb722be1e4a88c91cc23ca12d62722ed5f14251c9c8411529e9aa13d355c909d91e9984f5732bad984b8a3176284810b6abe8d82a4955a42ec6989108b57c310a3a36928285730792a4a198e2f24949c9692ba164194c5266c880a899a7a9b8244589169a8890f42848d99931a4f49d9512da1bc2f26a830a36545710bf5f464c8f13b25c5b55d2564e44f4c913954c4e5371022254102ecd533255d5f12631c2d92535e08b5e57311e25c8d97d0c25448516a0452a2dc86383287725c4882f0f422c4895204087aa8baa24a9c8ae84a26e284548811222566292a116bc8f307215258847c97048a7a22e6e5792a4588c51411644acd30be92a9c89e9921aa324a107931c25ce51840c24892b16224a4096a2ba0631e4af8f32de2d44887a2bc408620be23ca890a16a1ca638b717e102af8479e618c438a915e4488f8c50e228c3b8b709157c5f8c90f325c588638c520424c798b70ee31ca906f1aa5784ec3857c138d53ccb495929e45c564315b926a9c87294221499879a4a2a6a085043d4ac5847986b0923548d8812a2394951b919c25c548890f22bc4291b3247d))))
(br 106
(k 8 25 0x930548c54e4ab1a628c438b7179152308bf0a92bc2a4790a116428462a560c5214549920a1314c38c925634c458a30aa1a48109589a164638d316e1e45f8a31761046495923430a549220a9122bc811146614128792725344098d26a2fc4d8af061104950379171cc468710fa0579225491711e2dc629421222ec9594d2724a8bc8912fa6b4b4879102624a69391843144689328228c488613243914120e2ecaf90b2b228c4d8af27e4cc5b8ab2d45a9222fc5d8410a91c44397116e152958c9272152b485484a2bc155350915643c95d3222ea62854936204c6b420d61522bc9106923c3c8c70912fce8854b2a152518b7069204584c9054922a184885a2862085508b952266558b70aa574958a31e6152a083d1a631ca10a906b2442a88130e28c63a3e3153d)
(br 100
(k 8 25 0x9116eaa96d0ca54c548a12ea348b116f2ead995130a2d25d4b687a1840e6579ca11b0e62998a0a1394228590825642a97d31a2c41cc438b10ca214c55c416e62a320b757c3b87b2b223c9d9714cc534aa818ca917628cac93d0f69a8e5232b082365b90e1dc4993b1ca28c22caf0e51944ed330b15c453c5b85790e47848a1626e79b0e26a0aa3e8af1616741f4652ea5c454ce5232276998a998ab58314a915e1a4644852fa10a4883ea6a2fc1463b88f12625c1f57f2561229f8ad2ea1463286107d15e628b30af47d33073272729560a12ac5b88b0921541e879126204488bf0c22cc104409331222842c89995e1849e83f2862fc970871225d85788f0bb2447308f27a4680d2cc9124ecb68b328655c9eac215e568b103e98a5481f4e519517)
(br 91
(k 9 23 0x2242eca126a2145646396a2344a808250ada2344290e08228262820a6a1129989aaf21123092b1395b4438b309b2540c82e93512a0ce62942c08798bb12a2cc4689b2564d4509330c24f45490205a2ec564b52c434c3cc9596a0ce588368961623987198a28e8d8c715414246ca99390af1158126a5f4468b10f224c5f88f1a6236b68628552b26387996a2c8604870ca55c559bd3526348b9252565b45653f0894cc5647915226c564b127a568548bb11215292892a561523089e90a1942bc950955b4142a088515e4fc458a92664acb50731e44f492a7211231c4088f12a2fc9b0ab0ab38c8d85598e24ac685090212e468791a92a44d95a0bb224368c711e23457879152ac8d227e4acc88308b10fe38cf31661b43c87310a4e44686716a4d4af91723e284408a985590a799122c454d7904b51ca906731425c5087318a1422d4672722c4255ab66412e3cc9c88d12a718731642048b0549252241c8c516251c9995e1524cc5891e1426983395f2a68d85094731c7d)
(k 9 30 0x61c872ea5ccb082a85a85a9e64cc9a9252ba0ce4ad4720426c7991e5884092e0928ae5497e16a728b68589025d8548bb1242aa23cb109e4e44b8bf1424884e49a91e5783e98b14251c4587711a23c2b86d10e05304e4389d94d3cc8c89d92a4fc23c5f89510e4988396a4ccb110a71817ec596a3484dcb504087f1166ac4a86910a2a4b51044681511e15c368bb1940aa584368910fa2049b87f1951e645c9526a1e62ec5191754c8c962194728851cc10e23e2fc9f9e659c999c657c8b858aa62a22c44486927a57c99a6e2bcad0a390e2044e55922e42cc50930bb2d49a9952ba27657d6d2662bc54a3631c15f4dc2253f072488c50d626c3b86925c24467054ce50fc610af5ac5552514d21446d3b2d418a9fa2e4f424461cb513645c3596b2b42b22b4a692239412a661ca31c62831d1f0722cc3486149473021c9714656aba08947c2991a13b1228f9372663cca98770fe2fc378af11e18445d4d1669c82446b16623c638af17e1cc46a82019c8f8910b64b86118a5a94d1a6408c710a1cc9c84512a2347d0245172b47104291a1221355045a8775e44984d47f31eb189b27e10a8b89fa4a23cf329a4ec634b0a720651f43f89b1261dcb692512223c890970674e53d12526a244af14d1c6629521221cc9d9350b52a4ae89993b26e4fca99174e4244af15a2cc6296210b11cb59531732fc5ad2527615e534a097f11a2cc4488127eb384ed6b16f63c5798a2b52b15f2722faa093b18e5744092b1413cc628ad09dabe5044ed570e53cc8588f2ba9283eaa61ca0de638af12234d17284ab)))))
(br 131
(br 113
(k 8 23 0x3198a31c568578bb296588932a603f0c64f85895a46c698611765b8a38613542bc27ca915a0fcc78bb0f66548b07d27e52c57854ad69985885d96e5a86295e2c42ecd30a13945182aabaa385b92623415e5bad615e5485bada2d427cd50e61523545896d16a1fc910a9b1eca8518c742c510a992e63c5ac9f01ca660ac7295e2dcab1410c64e4116a58930de4393508b34cb79a716a354244338ad13e55a460de1ca4e53f0b648ca99571624dc559471571520b65592e46c2ac9114f21cdb09106715a153174910ee65428448a9a5784b87727c535331332acc3)
(k 9 33 0x8108707f5bc57c534afa3655c9993752c4f8a9272588439171cc2446513725c46ca895e13322e588a510a2b4518d3057a724aca591b0fe36c918ad14654d552be5e47289f12e5585b82ac8729e54c9996f15227c294af2c425c692da9e84985b8772a23245092b16213d1b13e5b4489590f62668b9232ec0a912a24657c6b4f4b792b2ce184998592b21345a9762845587d354a087f12571454969085152319171766744f86503eaaa6a8bab5a5445555d0aea6ec291912b6a5470876540c6a895929421d6d064a82b889f8c909f504ab1912da6054d1470d5adaa09372dea58728af2da54cb88d516e2ac2949f0e62ed7927229a15e8b87309f2ac5fd6f0b7184619591ca28c8da661161a60ce5794b12e1cc519531922842a4bb16e5287f05782ab685b90a9e98a16a30c4f8ad19245c9e8d51521522ec6488926e26aa8aaa1945597e27a63c8d8ab30e59c3c8a907355cb787d16a22e9f95324a13d27d370694e45693531c30c12e5f44f8c314663d3f09f256604aea82157256c995d34cb982b4b51ca34cd0a662ae919561565b81024b8ad162324c798735657d3f0ab45c9193d06528c5b96b3025749292b282a98a9a8e1460feb095f58c2d4d50528875845a97622e22e728b693e0ca5456f13f18c4fd4d1a661cb0973056a7e564529612e65fd351174f454d6b2c6574928bb2466383247d1aa4ac9e8b12fd0b))
(br 139
(k 9 30 0x810811aa6286915d1f42945f0d50da9986b27e1dc398b71222d4558152558c99ca2b4499330815844fc0b6ab9ca0acbd9531ac23c358861523c8558c914a2d4730c531a5e59925c14a4489f98a5a4b58aba4a4ec5d57313f2dc2ad3d13d1e42242253f61c2d46109f24c30e224548bea3e23ca508f2dc19c6114324d4731c2443c95f27e27e3594f34c2dc31ca5136276a99410d31cc4897616e1a65d9aa858b08c70bb2843c8b316a2dc3989112a45834d4328215c3e91f2c22247293915a3245488f1561529f97e27a3544887716e2345a97d2c21cc1e5332bc04d976494c388f20445ac21cc9c8ad1222fc559531332bcb10081294294c954cc78579aa9e96724615f5bd4709f2f6355610d564c6ad4b2ec24d3f00b95e558b98578bf4fc15e529554f4a589f2865889f98d2ae354d0847c971561cc5b8bf1aa5cd3d2822c50b3cc27cc50a657c5086911a254b68b70d6554558ca8b12bc27d3f0592fc2587334c49885055962184910d32d4648ad15232a7297d2de47d37)
(br 143
(k 8 28 0x8716260c4d49f0d78de29a27c970b718e18c5297e17eaea1627e25c498b119223d870c709f55c2dd3f29a46c6495629a5c56b0ab10e5acaf0bea8e9c853d3912645851d570af1ca9f95328628cc30c316b5c54b0d5045a8e2ae6198738c54d6d24a15a5596f18e2953d0b394b1562d4618a596261ce30e654c494c71aa46c45a7657c10e9d82a96a5784132e24c3693d15a54d3f0c22042b85a92e057af24953f27a51cb713f27c30e2dcaf27250cc28fa28eb595d15357c34a4e4598812be50ca38ad2d557010ed59c657c9d95e204c30e316e55cbb04b9c62dc38d3f22c09e6197d17f2d4d53cc544578e527e51ca591b04f9565185a98e0c738d3b15957c15e4ec639c65e4648a527a4d5874dc554be9572966dcd194d2f616752cbe84b96e4dc9f27e16726e4fb1e23d33)
(k 9 34 0x15d2364e4549c63cc36c62d3d1fc5099731a23c928910de30c4587727a0a95c54738c2bc6b10e54442a7e04fcb736c618af3cca394f15646c2dc8725c26e2446188729e22c2b9c6a587987197e534618871565449f0ad3943061cc4f539296574558974dca697134c15e5a86131a5e44789f2ba3cd67043a7e26e4b94d0910471e67194d30250d472aeb7818ce33149d86a82b47f2a455a1627e2b418a46d372dc5290b27a27c729262162acb59231861fca30c0a8e2dc4f8d30e21ca408a316608736ca989b0ad2bc5a84f8ad2dc5185b95717e27c930629352822fcdb16eca84653f12628d4d0ad1c42765789d8a3a9a54c890c2147154c52f20fa06f36d3707a504b788f0fe1848709f1ca4994215528462ae21512b430925234e30b735426e36d5d14b2ba9289ba325bca50e52ac30e504db1aa3063f8a3166294534bf0de33aca8a393e4944fd7104496a558b8ad657424aa3a768588589d9b6534b794f2da4dcc18b69352ea294505471265749293727c36c858c218a42cb50db13e288c195a2aca909f02793e29627d4716614a548ab10a554c504f94a9c89b95a42d3d31c0872c65cc5295718a2acd313e2bcb11474fc2fd5110a15eb78e52960af2fcf312e28c9d90b57c38c2acdb4cc52c4f88b1aa294bb))))))
(br 143
(br 119
(br 139
(k 8 23 0xc915707b3146195b14d52cac85791230a9dade27a4cc57c9d14251ca1b32296cb8225852f25d44a8a52862cd7d08907b29a4ecb1ade20c2bd7d12e18b2bc8b0ca51ca58815cc13a618970912bcad0478ad1e6294a39865a89c96e1cc16615927225cb693a5d8c932ebe9912d22a49d95d30e5549e99e2ad6f55c3289113a648c8a9a604ce9792d2574ac98b08b52c61861a762d467859afa51c55456a865c835657a7a5ecad9432964ec52cb58b54ccd5)
(k 9 29 0x2c631c194b532ebe99e2bc6287d11618e618b72d61dc56d730619e6654448c52f62bab58b72f2ab89c9aa1e6b78ad96f18a5e55518317662c3b95d12e5e4ab9550ea5bd3317215a56c449334fc4fc30d7332a494ba8c533658cc78c72f62725b8cf1735ac2ad5526671879aa21275f4aba962e630c0af1869993d2dab58619e6ab8bea4e1915cdb107196e4f4b696965455d770998f718e5a4b6ad6cd96713d2ec6782e6cd8c927a6ec99b2a9f85553346c5ac3249cae658cc18f317649d5b15b07d4e55d0892d210e61a862d646d4b534146314aa96f185354598c327a5c4c39674cc5589115a5b4bc94b24a0d5564648cf236a1abe05db166a4529675c47998d2f25d44e5273061c6ae8ac99e2c6cd8ae9395a431d5b093a4a5c4ab87d14aa585f57524a9f8be84faba1fcb896b2865c95107d2e62ec61a9a16a495552be35252c62863916186cc95f14a9e83b861ae624c719672be50c9f9552f236a9e9aaa38ac9750c9554a394d2a25e4ad95d16a0c92a25549fa361ec57cbb28e236ad8ada4e5ac24e48a6656421cc733c9e89295527e534a895b2f25745aade15e718c395f15b3cc7189f1565cc9e87b146324598af0fe2dcb90c727e50ca69512f256c5c95d1462cc5a8651c651c31cb71f431c244bb2b624e274588b527ab58c89721725189f2f24cc59832aba38c8b0e32be51c6385a8ee2e631cae8ab5ac328b327a6a8b78c28aa95b5cd9909d6bc2e5c513e0ee489831c628eb395f2862be998a889d16249c665391225685d9332d69e9869a8378f32ce52c439692ba62c1ec559c60ab25c9f93333c46c8b2b623659c5c95b156af84b825ccf24a5751b2e63243e95b166bb83395f69c2be678575692e65ac4596f5dc770c917646c1ed2516a7b88d8af0b53dcd517730c2ecc185596932ab68c90c930c3e82ad6d4e4c70bb51d3b))
(br 123
(br 155
(k 7 19 0x579563162d5632aa146568a55ac7297e1ac2d4d5013a5597eb58a117260cb316b66c2ac870912aaac8ad12239435845a724f56b2a24d4438c738c0f65f8971167982fcf32d68d8ab8914cc2b57b0b54ec17e2e4ab1e617eaf8af3365ec8d95110e4ecc9)
(br 153
(k 6 19 0x15ecc8b128c4b8b935e55c4995b30608b2e44799216cc591b1220d51522bc27a8b8a920c4fc530a92b29c8bb9c65b87516327c4887715a5585c8c92cc27a57cd512e2b4488b11162cc8da6a61c4e53b)
(br 139
(k 8 27 0xbf55431c418b10d666ca9a861ecb395b15b0932fd3f13d53c33255c488652da9e89d18e62c2ae5d9ca614c913f1992de2ed3d3142c4648ab61c11624a214ab31cbb9931623ccdd9ab2c659c2e2639932de1bcdd8912ce5d89729e6d45b864b3266c2ad3f18a9c816c498ab31d3b0aea7a54c478ad1622d5571575342dd3f12e27ecd84b972244ab2de1acb38b7ac616b2de55a4a2ba3066fcd9872a7a70cb196f55c9305ba7abd8558834ec2554f0ab56d730c710662c5c89116a1dc5f82de9e95657863b0e5ec122a997656ca79432766a81125598e25c55cb73365ec5d89f9a158cb38b7aa62445c85f85c8832eca695350c3d863ab62865989f89f98ebc86395e2f2684d55f418f14a5bcc08732ae554112d232454c1a59929e624c088a0d2a68b7ada244574a698d30272cb496d65c294ab15a58cbb16f24a2ae6498315e1fcb494d0f663c5ab165f462d6b2b65655f)
(k 9 34 0xc70fa9d8ad17e4fc18e3e8bf4e453cb596213e5b89c8a7a76bb89d8e53242acaeaf227e7993d0b11263244f83d8c92dc358a989110e5dca18c946c2bcbb17231453d390b74f555054d3d55409e9aaba0509564d56b4e425d4324e4fc286704d39761bd3b13b27c4d46296a26a4fd790a99564f46389f38c2ccf322c56c9d88f31624c2b6b79e61e67185598e26a5b8ac97216eab8913069289e93b3065dc729551553cc5ace329e1566489da361925cb0e13b2ac5ac294c53a2b593d1ca554379c31424596f36a665391572ec4f4b909d9c65889dace276ad83155d2dcb1891093272a7856cab2762e48d96f2a61265d99217627cb50bf5e453d270a7aa64ed3f0ab9993365fc7291b5ac4896327e56ca795516e9286494d3cd731552a64fcc897132a5ac4e89c93f2baa68aab0e0b538d3b24e16aa193d35446c2a69e93522c26a5597e5645358b08b50c5189f1e6354b78a98d52762dcb68b92d42fc0f65fa36166648771552a65596d2e62e46294f1f422ca7a4e11b3365ecad8652b29a93d10221cc594f0ab4ec5b9832ae92abe0b797e574c78972ce60c718c90b51aa38d530b531c2d487176116325774d4ab863a7e2d64d4c39434e42b65f84ea861a4408b138a1ec508b91435dc439832ae92846c664ab2fca688716e60cab96d2b22e449cc957d7d))))
(br 121
(br 155
(k 5 17 0x6346ccf1c61ecb52de2ac2b86d0fe0b546cbf116236ab8c927e17e8b93b)
(br 97
(k 8 25 0x2d8bb1aa5445285d8861562ec910bb1fc4085791e2e41024b85c85b11e4f9ca13e2ec718ab89722e5787f2745bc2ece364c5a49f93926a5ac3e94332627e5657311e4ec8b0b113f2ae204e317221c8b96a09d27a51ca8aae5f45644f5170eeb48abb2623c9a95b286c2827271871ade578718fe354408b90af23c27535286c3822d3f33654c5795b0ee2ecb7057a7e13e2795a0b6678ad813c5b2bc2d4970f65f8574b796b28e69c3950b11e2fd3d2764d4c38cf16eaf83b97327a2dc3d95f15a518a68558ee0baa98b517d27c4f47913965c26a5795328e718565833265cd3f16733ca18ab8af2da1d44f9432b52709f96a55c428bb13f38c2d4cf15a15e9d85c8a114a28c5a96f1744d4b715169d1b)
(k 9 26 0xab2e4d5a7a5cc489632ec24a9e8a9aae5642cd7d13d62c5689e8f65795b0bb28c2cc9cad654415e275174fc8d857cbb28e1524e4b72a29a98705ba6a272a394d13945c4fce3091146534c08b515ea998b1395ec28c6cccd9064b816a92a8e5d8a3abe12e45cc396f1c65347b09728e534b6aba216b58b79632a255445c9a86f33251c5babe9e83a8e52722e4aa88bafa2729f89fab65bc71aaead976a396f302654cd8baabe62cb984fd756dccb8a3ac60b2a896b2e22aa0ca5baa6534b695746cbf13505b0f627e51d252ae5c4b684b29a2ac8b98b2165f96b13f22c51d5d18b1c69c85f9661562ba5b9672deaf85593e3e80b94944f85c92e5bc438672be272ab8ababa544bb0fe61c56c498b92725ecaba7e22e5596b2fc17e5bcae9512ec8f13f1f445a862de2cc8da761174e456c5d9352ce1765ad471c65781725da2e4f85da761552e62a45da6a8d8ad91b1461dc3098d27a2a4398c94fcd509c88b2dc2b222cb495e27cbb12a1fcc38e32f22d52711b0b915eaa90b322604ac95d15558c4f84ea7250c9e93b0574aa95346d3516e4f4ac94357c674d98a9ad69382fa54c6aa86938488893022ecbc9912b22e459d551060a6afa6a04bab2326ba869152859251a55545554d28e3548da7e23656caf0bf1c69c8cb9871672ed3b2d4cf)))
(br 82
(k 0 0 0x0)
(br 113
(br 103
(k 8 22 0x61a764f426a4ba7e21c5b8a5a4a14c52c731251565186f0852bca78a58c35ac3d84ed711ca2bc5b9631252d652c555872c653d4746c4ec3d8c34e40b54ed4b2a24f431cc32c646c378af2eacd88d9252aa2ac31d872a64b94b0ca2a4bc8c728e4953f16d53c4ec610a3a7e5b89f9af1bc34a5a8ab2d6cc89fac62363d8a694749c2bc61a6a0ea0f65896d0c2604348a94e56909715e4d48d99b36e5dc9384ba7699864d1b2a62ac2454b34a60451c9297549c46d7111b57452d391755ec4e4938a32ee1ec3798f2e252ccd97b2a651d67139296b58ac8b70af535330731865349c9812d6b6afa0d615d46d4726613e9a96d24e4fcbd93d2a22663d8b6a962ba9d857aa61332443993516e5a44393918537)
(k 9 25 0xbb2d62765587f2a627e51cb727a12c2ed2713b4cc2ac5b07d46c5ad8709f52c2ac8b07d1ec27c5c43d96e22ca58e610627d0b13b156204a589d1422a43a88b1ca1cc42c9f24c5d8af1dc15916ab89fa1618c9d83f07f12e61c8f0912ac55c5715a2ae02e5790e1ec21c535332165b820cb70f22449d8e530e2765da360ab2bca3a4e12712e4e9331ca2da5d93b236a581745b88f2161ec971561f41e86115a09122c938872ee66c9d87b32616d391471224cc5593b2eca59626183d89d93e0fa2a56d0fe4f449c8f0b74cc27c9712521c4ed8729622c2781f4b710e1e46528c13e1462bc61a9a628578c618a28cb708354c2bd3b13d15e4392715a24430cbb26a5c84d4a327e1d44893d0b730ccd85b97628e46c9e93f2bc1bd27058d572bc1f4b72ac2aa5f56b17353447927176998b89474ec156ab91b24e4fd4b13b61cd514714753c2bc4b91b146b58b51474d4bc95d24a10e9384a86942c53d3f13f216ca84a8c32162ec51aa61352d64e47512751d9d051cc32364396b61c5344b86332a27c568732dc1065b9770b75547f0b596d2aea587b0e61fc379770975ec518bb23614752d0b092a7e5b8aa925575710b71722ec534b513e2bcd515307b4d454d5716e24a9f9565f830cb995316e85855d5352cae98729e2a6cd92702ea7a53c9f8b515752c4592551c6651b05c9862b4a3ad62fa284cd8b527a554b68a5a9a9c80e4b9b329a85b9a70735c42964f9391f427c5a8d261c6511b1674d4b596d1352daa696f13f42c565b110b26aca95d30e2d622d3d0b558ccd9530c349c58d4f60c5b45a823d6d30c519b330e2968d88d24a9d98e0354339572f2296b685792e27456ab24f56b2acdc98309f4d4bd85596e21c8d9470b54ec4eca994731d37))
(k 7 15 0x4d4830c750c1469db0e26a488c38b925c54ca7a4e276348928c730e2cc4b9274f452cac8b90c758cad94d0bb4ec4b98745ca193d2a657d6333e25cc38bf1722a69385ca76296a89560ce4f4518b929e21d3f09f94b25c2e45a89e8f2638771aa244a78a59764ecc3))))))
(br 157
(br 119
(br 113
(k 8 19 0x15634cb793f23c2ac48cb1284999765044a93f29e2b86b12616a2ea2449d282704d517514214215648c48b3a5784eaee6181f4af09b2ecf708f1863786a8c321c34c97055cb526a5098e35e31ccf1572ee2c4a384f9a62ac5686d8610ad2d4bb1233dc4386a97231a34c2d4ab16236c548971f42ee3b8af30c30c358b917663b161a60f65d8578b927c798ad05c92e2c46999e2de1d4a39192b65ac919412964cc488cf0c2618618678bb2d4c708913a42863855aba34cbab1ab399d56430d2328e12c4086f0f60b62bcbb2960af27cd30a92b22e4d50b1186ad81bcbb36c51ccf05c9764acab0ab92e498a598e46cc5)
(br 141
(k 7 17 0xb089994d2321a6b094b18a60d972ae2bea08c72da50ca78af0a5504bb1b73245cd33296214a68b8aba29ecd8952d62e69aaa22aeb385057715a18eb994f2de59c324a1abe254588639aa18e629ee17612e494cf2825cc3e8a11aa59cf3)
(br 106
(k 7 20 0xc30db166998d327214d5bc9e8ab15d34c5098a10a26626cb78ab275930b498a4386997228e4cc8c9411364f4598ab2ee21c930ee1414f4c709d2d53d2ce62cb09592de13c5c8692be244bb8b510e2ae4ccb38b52725649d5ec6f45595d16a5bd4b05caea3153f04193a2ac598852de2a43389318e6781cd3329622c2bd3d1561dc274c74d44cc634c70c72d46985497215e9e85a99e156af85789d314f7)
(k 9 31 0xa398d142b08abab666cda93305c5332ba2aca15cc50d7b28248caf85d4c92e25fcab9ab19e66ca695d2465a46389b33e4fcbd8f315656d6715d52c2ac3248b9335845a82845598e23c9316227c4d4cf12218e33cb914357c31c9b3dc1672be11e8c94b2b250cbb18e14223ca189f1862e43c93f1ee07a63a8e1623025084796a50d3914354495ac2698648fa6bc544bd8af1574ccd794b246504af91715659822539314574a39331622ba2d452976244578ab99208b3256b0770529625d86995624455c9305727451d2b30c24c448b5314584d32749f9973225ecba9771ee11eb995f14228e258a5a726749a95d1662666accf9c934a6449a93f2bac196918a50d250abaa2a08a885715f3dc7d07b9764cc3e8910c92bc5685d9022d4584cf15728e618b318a0ab3dc629412662455b45c3dc3dd950c557457d5b28e2e68b861a464d49f8a3a961351a45cd714cc54499a325c82ecf70bb51c9f8a3a4a1f45acc90cf30c5ad5b0cf504c762c1a6372624c892555d612f674ca58c51224ccd7a7a18a5d49589b12229457c6385d99e50c9c9690974fd251755342ed570cf1e40e6678c5122a88678b52c433d5b0a535e2cd3d09736c18353c92ae66ac31cab19555c4886395728ea58792be4fc919862d224aa5ad60bb5cd5d16d18e3e80b65d4629762acab9232742a9730f28b85d859c5999b18aba89b22e52c971472ce73cd79175cd3309c96213a45cc532255c45cbb1171cc9288b8c30fa2d4b49510ee4fcd89952bab98a3abe2e61f49708722ecb8a38a7ad2b3857cbb36c674509af16659cab8c527a4fcc8a660b349499823d252a22545296b29e2d4534645d4ae9191363ccb095116a22e9e8ab1624d4b918e578a184385d98a26d2518e24c26d6b0ab22e2c449ae61566488ba4618e126648fa12e3254f3dd6f))))
(br 123
(br 103
(k 8 22 0x2865045c95d11e3783b96715e24ccd991282928b38b3abec58b391b162244c896d2a6176a78b60c9504830b7936628af9a62de2b4af93d13e314b691b2a6558a08d32a61a6a798e14f59cc596d2a65aca191b139504bd8b78d317263b0e35450c59d250e5675610a098a9b91e1d49b8f310a5b43489b93a1e4548b10f322420d671af13e5d45f19b504504799221432ecb388d9372c2798a357c3ccaf15f15e7285598a5a84945d8d091e51c25ce55a42a4a38c21e42e47719222424c4d8ea3264a8b109b16c5a88518a2bc48a2e2c246d33)
(k 9 31 0x69caf98f2ae624358ad1412043254d54c45c2a452a9eb48a0ae611e468a192662c9a88baba15613d11455a2e2aea7863c8f64cd88a0b2e24c5a5432be1162f9aa2822828b93e11eb784b9460c529e5bcb6aa616f3256926a29eb08a305ca9e47847926156ae9af14f5cc3249f1bc2da575172c219d23c6295913650c4f9512ba295750451bc564b90be16123ca08a52a2564b68a12864595f1464d52308f2da294508912d429e648b98c2116a18a50c8a9e379612da59c3ba3615645ca08a10a127d2508f0bb27c5289b15e5c45cd1b0bb64c46d6b28628627c2ed412ce4185d85715e394470b909f24c6f023c770cace8cda8611ec587d15e5ac569673242a45a9672ba544314c1a8e394c98ad116c3821c3791e50c57ab60b7a2e4945a8ad11621c3e9471473145291e56c2f93f13611ca198742c22cb989f96724a61d410fa5ac5794629e10a3548313e5bcad90b55c1461dca0ad215a9f9172d613cc385a464ab65783bae646cab15715e1aa4f4ad96718a22c3149f0d526c26ca523c13ea094616a27d4308f3062d451b160ab1163b89f5ac2bcb78bb17c22e2ac498a326a1f56f27e2bc2788328237a46638529352c406967c9f18b314d39870a15044b8a30de28e27c4195d31c3b84f8871564fcb50c71222ecb90c50a12ed5f0d50afac2284bb11a3154f14309f2842e53f18a589a60b55bc4f8af2da2ac184e51222c4a08c90d353c9595f4dc12b314565391422445d9561760a6214c527a18a9288f1562e49a9b10f24f823d6f61c2c47286717246c4b8a928e1ac518810f618a558910d21dd6b055a820af3152521c16a51c9d2ba2a4439352d66349e8c51726a88d8ab0e61bc27cd30c51aa5d93f67c5c4a387b4cc18a43a9e2b453c9291a0fa16a3498e2562ac729c124a5c44a8ad1622e49338c0c923c508951524f4d513e25c9b8a515a5ac5c86a9161bc589250d557cf3))
(br 103
(k 9 31 0x56c13a59c34861b1a2245889c98a32ea9ab27543ccbfb1e5dc1125a9b63256d05cad29a8b3a662965a4b3a4a18627269ac2b09673465dcb599d12a56c9f89130e30c585bd2e2354a69352a25d42de44abe2ceb4862aba0c338c5d93e1592c22994b08a534ae95b2a25c4ce88530e30c6a9692e446d4315f2666d8c296f2ee6d46a96b1675745a54d2362ba52d612a2316ba827a8628624a8c9b606a97259c9fad2ce96aa38b3079863873544d48c38ae922a38a3ac21e65c84b95e504b504fada14c3d91b2c23cca395d38c6498d27a9b84e4b528e36c5485a8db1aa5c44a85a9c64f85999d32418a2d8b312a20c6a9530ced782d8a926c4fc3b89b87726a57c5a9b6588648b318e5686393313e34c690db1af2cc639761c62ecb90bb1a61cc338d518ea185d8771664d4ac9bb2a65bcb594330c4d45d93330e85854ce32365ac9b95e1c6b3a9e27a2ea50423d4b27e2c2998a58d62cc728d330e0b662a1627ab58b3a8e2d657859a6e0b534d432b624d17)
(k 8 37 0x13928e0b523c4fada544a397f4fca693506d8b6b995d14746cb58a338c30e719736145bc574a7a8e2245196b2a2b085ccdb2ec56cc396d09ee089195716d5a56707298a64c5694746430d4b0232b693e24ce096738c5ad472ba23c528d515628c64a6e2ae61c9f8af0bb56c8b0c38a5aaea3a7a14727a7186d8ca9283154b15d5a50b0ad9c65ac518a533e604c991b29655ca693d2a26546a90b2ba2ec4f4c92eaa0853ce18a793d61c9ba8e2acad87d24a1bca096d50c8b98e2c4998b313d08b9424f8314a12b69f86395b4e4a889fa664ac19c910c72e41172750b1a411e28ca52a21349996112e2c44a8911ca146558b5256448b084fa7e4acd5855a664e4a895b28e4dc478db1dc27c5048f09f4f4999aa0d50b1142cb93e62c488872ae1145c8ab2ec18ea39ab32e2ac5d8b08bb4cc25d3f2fe28c478629aa18aad8d38e6544af12546c2bce334caf8f3))))
(br 171
(br 59
(br 123
(k 9 23 0x22c548ad16222e2acb317d4942acb514146c2fcb90569569585493e53ca38a994128e2042825f94a28eaf85296a53c8d8872565d84f5394fc51c9fa162aa2c4a388114223c9f89f3bc13e13e5597e5c43985f9722841385d10221ce303e9560fa5a8650712742c49511a26e4889b8ba28e7185a91e16a2748b97e31c2ec559726985d8559ca2545286b0e52842fcb30b954c3e86396a316236488ea11e46c5089138c48c5590e27e858a924c5553932a544bb2ea3169e87b11756cc38a998e166b593f2561169b845ca50ad0aaaa97e0812ac9192b27e4dc599ca14d504959171f45048b88f42c58449a9e6485f8a092a17e528b9139394428579421acb388b09d1ca2ec9590b1022e4b33cc16442c798ab176178a0ace2941249f9721c69b88b92a18e508ad8ab2fc2aa1cd790ea164b8969172564c891730a584aeb02282a78aa8f321654cb794f13a51c7d0aa8b92d69ea9a29e4f52b11729a1f4ae94f14d555393545745588d12a274278850e646c778ad15251c5289315e2e533)
(br 113
(k 8 25 0x1391955749f8ae8db4942acb526615e2fcae9552a24f4a098627e36d4d0bf2ee4b83aad642c29a3945c857a4a5cc4b8b52665752751c2acd30619422745345b8571ca234af043a8e6d8b90fe2fc5493731c51c2a5411aa284b39332d657461ae20bb2fc9f1d4b59590f2302565470e624c2848711a2244885593e2745c97f2c6394548478d50452c42f96313e5d827cc336c2bc7f0ab1762d4589a61862bcc741c22c3947d21656ca88b12d624e619e61864946d8418bf2ec6a8b913e24c494a913a15b17ea696a1e6a5897141176274928b52ac61c30cab17e2e46a89f12e46c4e8b75dc36c29a5aa6616e8d8ab12e5656b17129a638a68ab34cef)
(k 9 25 0x2e45992524e41c528931b60c741c5bc5f8af36c5e4b71662827994f2662f22ccb78ad11e294ad90715e325170bf3bd3d09f59c9d2aa12624651cbf05ba7a1fc2dcf329e5ac3cd5b33a2d5172de36c5e49ea4e18b1a6a3a7213d2e5070d32cc16e5a93d4dc3bc8b98b2de24c4793f14a1de5c8b326e49c548734ccb104b9a645c2794b1721fc438b728227c5f93f10a5bc2bc558811727795308f49c4e4f31aa31cc314d1231712725342947f51cada0e13d41d270de24e22c9295e20e5454f0c754c57c9e96e0a7af2554db2fc2e4bea2e2b6b385ca7a2b45599d24e32440a2e5749c86b1862dc1bca12ce27c6d91b2a2799568ba0e52c4b8b50be204379770c327c45d7f0c357c5b87315b49c528a92de24ca78c94cc45c5c9770a513aaf8f329a2ac2bd6f18e56c8d85594b49cb68a695f2aa5dc798ab18e46d7529e0bf2ad410c32c2958488b92da61457d335442c2998999b649c958ab2ee3cd9508b8b0abe296b78bf18ea3a4a2aa232a398929a1644896d4f4ef08bab64ccb32ec27aa384b8ac98e162af9232a614a6d82a5415c44fd2b08f4cd0717f17c4f49f90e0fe4fd17166102584be9a731e4fca58a91724f84393f2dc4ccb092b34e4fd4f0c7a0e53d270c992e13a9f9e65bd0b)))
(br 87
(br 123
(k 8 24 0x1692943c8ad07293a28e555410a546c45d3d3242ac224bb2c44385d93e13d554b711753c54c5597227a51d2b0b911e2ad330bb2a24f4b314127a51c59a4a07324ce316aba91713e48cc28e528e316aa96d2ba5bc5052516a5442d52b29e2e41de3f94729e2ed3d15f22e1ed3311b117294b3314294604b79332c62d4ab1ca2b45993910e60c4289f4dc27c24c54c6f24a45c548a51925585d11e2b420cb716627aad859a9e30656cbc8831725452308b51c54ca3a3616e7198e2822aa2c4a98a515b4e45697e2cc5a8aa96e2e43252b3cc18a4593d2be27a504ab0459565c57905fa72798ad8228bb1e69ea2e60c3cc5fd532ce5345c98516e8d89eac20825a855a662462e4ad93313e2dc8d9472e23ccbe94d13a4f4e313d53c3149e8bb13a2369994f4acd5)
(br 113
(k 8 21 0x16b0974fc4ad3924e272a99331a608d1b64ac9f9de2fc619391555a4728b90db54d7109c8dfaa6a6a0e2729194d2ba2245ab022e4b49830b94f4929410b94fc9189cb7a30a534ae987232504b4907316ac92751c9b85e4bb0c32726d8a10bb59caa8618b1314498d313e354a88498ae9b69b89b8a094760ca9a0e1a62fc25d0762c41d1b0db4ac870c191627251cef0419865d8619412d6919370c331c49d2b08734c2ecbf1270933bc5f89f0e62ec919aa18e6551b091a4e2fc21cb8a722b2998b69a74dca6863a7a28e4e4b11732ecdb1d40e50e553093af2919631a61765f85c52356c2fcdb0b94942d4b71075ac5acef256282a8830d534f449d332ac2aa5f9950ab564ae86da4e18645846d3f5e451d6b0baae66543995d2b6464aa8a95042fc93a7a0ab30cbb12748c4acb90c32dcf3)
(k 9 26 0x14129a62cb794f2d2938c72a656c9195504faf21ec4947d18e5554723605098648c4587d49c9f9aa0c7186a391e18605e5d96e2669b9b613e48cc513718aa889e96b45c5c97d26627c5993d09f5841acab0e531458ca39aa8b88f16b5ec4f54f2563069f84fd4746c1865dab6019314c713f36c16eaca6e22e3984ad4748c6dd5134c31c8b92b106254568691aa2fc4e8839521e4648c312e2ec489471662dc5892603b2e69e85d91648c9c96f05fa2ebd96b2565549f8db15627e5055b0fa46c274b50c32dcb39513cc49c302a393a3ccde8a52da162b58b90e631c6a8ab32a53caf845d5b19251cbc95d0ab1a658c69d475ac45d5f1b616f0ecbb1951724493f1171aa4586198e11e928bc8aaa8eb0a7a2fe4945295d32a57c5c96f5c429e628c727aa091b058a8e1cc928a397246ca7a562d6505510ae91b2de5ac8b96d27249c5bd2b314928fa13e23c2ed3929a53cbd87318e5046a96b156ac8ac94d29e4fca885da7a6ac4595b25622e22495b1627ab0836c49b066746988b08d3545a8c511930d470c1ae620c4b95f0d534c5bdb32b6bf8b895546c354354c5176a086489314d2ccb94ccef)))
(br 73
(br 119
(k 7 25 0x1762dc554730eaa08ad27250c5892527a4acab1415ac598b8b0e12e5285592229a504f30ab38c2dcc70b71e65c84cc9d18e2ee5d9860c707530c2d8799221f47bae638c5c85c96e1b63f84751c0ce5d85598e46c548f712e244799060b538cc796b2564e4ad93d1ee13a3cd4712b2e422c4e9560e2638c32fc2ac2ac9d2f22e62325fa7a23c5485dade2d41729e98a192a08458bb30d17)
(k 9 31 0x15154c54c9f8c7294324bf0eaa386f061d8151c9fab65ac2fc5d96a27a4f89f8e61ca54c7d0c516a2ec47aa26d8a8a461834f4a994d2725ac39a2e13a488b594d2e467cad96b13ea585282943ea82244b08d51724f4a684fa96282559470c71526dcad8d52c69f88741c5692b0be8585d81d44a8c51728391727c36cdba7e2b45f94b30c30c48c8b94b1222b4858b513d4e49292b10e564a3a0eb7851c5d85d98f504379b652cb795b46c17131c3a91717221c6a90b41cd38bf0c75848da9e0bb12230c2acb541c529622d618e2fc4f9592365bcdb4dc20425d3f27218e6d88917e4f49585aa6e0fa7285a8f25c42fc9110e27e23c4885126e5884f95a08731ca909f1865c8a589b97e6a89f8bf2ace31660b904eafa2c93f25627a3d85d9665f96f2d6204a887d1c61c65a9370b536cae90b1aa46c5488b3cc31c2888726e16a79863aba296928a917218e6194f11645c5d96e4cc2ec1422a4d513a5f45295d5042ad252561812fd370d54e42b489040aea2b44f88515213e4493714a6493f0b797e2ed4d155544152aaa7a04a94f2de4944fa8623cbb16a38c5b93725627a5593f1521ad1903e93a22c5a8c91422045c95d16e21c5496624a2865a99526e1390e65f4bf0da2dc5517222e494a52aa5749f8a910e5884f4bb29e42cc38812361fcb58e30fa2d451d2b10e1769c92510a17e5593f39422e294bb14142c918398a51d40fac0b0e282b88508bb4e448c8727e2729b8b891716621c6b14710e53c9ba3629e2364793f13e1acc59061812846483f9065bc5f95663820cd54ccf7))
(br 95
(k 0 0 0x0)
(br 80
(k 9 29 0x27e718fa50cc70db2a438c2a90a2169289112a11e528e51723242ea718e50fe234398911723244a93a3545582da549b6354648ab17617c5292b186628b32be4cc25c5843153d1062e4c715b53c2d4890b90c74f44e91b15657cb70412cc584bb13d23c1f4e325669a7250c48cb72965f44b9772d62cca98b1a164aca38ab0db07f172294c72162ec59afe0fe4582993e1aaaf85f11e4cc7291749c16758457cb729e69d172c42ac21c6d93d08f294428ab24e618ad09711e5c8890b91fc45ce51520e62866997627ab785bcbb13c2ac6a93e18a1225483f0fe25c2e2478ab5bc2acd50c321c5347d0b134ce30c32fa19c409532de2ac4f8a9176928618de0aa25c7293f1aa46cc912310b5042884fb0254ca685d98618a9c97f1412729f8a909e9765c8859aa0b919c6d9c62f258c648e527245c928ab1f43949cade2ea2e49d31d070e305b90738d552be574cb8b12da5bc598998874f53711716a2a47295b0fe38c2dcb91aa4dc6d9e626638c38d7719236c9c82a93a2821a44a87514a30cbb0ab224b68698bb45c2ec8b9e62aa3e8ada861c6588b9ade5845855f09d2b49288387193e2e43e89389f1d41d4c70de1fc5b8ba95a1045f41a55f2242dcf329aa385c8a91553143e8b09aa5b4928bea723ccb78ab4acef09d0a39726283e8b72724dc5297110e59c0fa8396124a14a8b9562b4a798e1765a8a19552724dce50c929e9e864a6612b13e2e4479564f4d513d2cc2ecb112210b2ba22d7f1561cc27d430ab41c42c8ba7e53c598bb143156478d512328e9593d34c1768b8ad1412ac5993f1724ac2b4b1266778504b5a4646c21d471de54c9593f27a32a9996f29e2d4e30c93ccf7)
(k 9 29 0xad27a5e425cbcb526545492716a6d86d98a2b2a684f4ad2ac2ac7291220c294348ab1cc8b98e13a294550e34dc27c31cab2824dc9c92b1ca2543d8a5266324618fa0aa92331ca6a8e4e4a78c92824ac9b933604488b92be15a3942793f1aa1bc1f91e3946a94d0e22ac5293a17615a4e8712e222c5598e1fcbc8478c7082548638fa2d41522087d0aa6288587f16a2ec830c50c736c7912a1162746d95f18a5342e8951522d43a87b0a527c36c4f97651c8926603f2ec21ca90ea2ac2a8790fa224e30e317658ca89220fe22e619728385e4a913a18e4483e88e13a49c5689f92e10e548b5266718a8a6e29449d5f12b1722ec6a90b192559172dc2a4b304f51730cf305294d12a27c569512ec5c82be5849d2e2c29950ca93a929550fe266c393f2f2172a89862d409e5c98a0690fe4e8a535436d1b0bb0a254813eb7a7a7982e4c313e11c3f84490661ce3052a2e4b86154d16e63856d990c345c30d3f23632aa88a88e613a529252ac51ca89220d22b6448a530e4fca88551221f46aa82778348ab0c513d2721925591e2747792b2825d87f1c61529285f06927c2ac550bb254176548590ea5443f8e310438c549251f41525b86913e5a8b38ef10e4ac9c98b28627c3e8c911223ca509d2b4192628bb2cc04545c919924dc9f96b2662b43f87d3942464195310e0872de4fd1762c45c5d93e27e2ecc595b41c27c7788b2a254ca79415ac2dd1b28e1165c81ccc51561523e98b08f29412c6b10e0532ad7f1071fcb7987166858459c66382ed3d2721fcac87514a4cca88e50fa494568890c93bc910bb3ccf7))))))
(br 87
(br 185
(br 123
(k 9 31 0x31c31c33eaf9872ce134b59472a2a98dbaea25541117192aa89b2ce274b5a8257cb79792ea2a4a8a461af0c4aa9792d69e8a0ad218e675251720c716c48c9b116136b6864af628e5c89e1252821ccbf4ac1641bcc92ec22c48d6d050aa6a08b924a5355d08f15328e6396a192504a989f16a2e4a395f1e62dd2712b08b2822d4af9569b845cb72be4dc5d8639372be45cad96b3254f1551564dc928ad1e632ad78a0a56584a88afa9a2d4588b946c27207d3248d917504aeaaa394a78b924e4dc31ca512a1565a8e324ac182365b8ab146aaa6608d96eaf89b0e317609e638b11364acb793751c57c9bb2a26e5049393d1624e4504b548c25646ca695f2c4750bf3244dc142574752be5445a8a910a918b916e246ca8a0a7a282b491b163534ab14123651cac94a16b07d2dcac8630a2a089594a19260c8d8a11d4588c71c6394394b50ab29a5bcb88752466753927a53c2dd4754c5542ad3d30624ea096f29a53ca3a2e628498a794a674589550a08ea294729922d42fd3726627c91060cc551cae89112628e9e853d3d54c2dda10635e451c4288f2ba284628ea2ba306244752f24f5230a38ea48cad8b72d44f45fabe2fe46c4795f16e5d89e8a9aba46c192839372f24ac9e89117e49c2a4e313d2dc2fd5f08b2ec604b5504564afa66558ae9411921425a9e619d28e3797130a4cca6899ac24dcb787d1854e45053d0b753c5d8a08bb3cc9d06293d2dc0e4a79475ac4e4f345cd5)
(br 113
(k 8 25 0xc70721469c96326618630230cc732a5654101cb0646d6f2ba0b73bc5191b32e5ac730c31393bd670392ec28e6191b0399b66395d1762c4750db25c22c3aa6e29a4ccc788913e0c351cc39b660c8d93f172654378972a60ea9b89e18f4fc1d53723658ca98bb5b436cb58a323627c5c8972445acb69c322cad8a3a7eb88b5b2a6dcd589cb0666ccf8a096e58cb78b79832ec9185c5535ec8da0e06b0479862c46316ec1a4e2d624658d4724e4dc5197e0cd9b71224f47793f31e4795d0de28cbf96749c056618b693f314458bb1225050712324e5b89f13928227d370b736cb58504c54ccb19560a113527e2de9c85d27a51c3c98616a4d98b11a938b92d656c11ea397e24e5b8164ad9632fcb595d0de1dcdb2367986388d8bb2dcd3)
(k 9 37 0xb784f51756c6396b26e2ac54c1526395627c5b93528e8398b0a3ad667c6195f24654ccd8932de56c7b0a0ab6458699074ac3cc3cc5b95b2ce58cce94f26e8b9075ec2dc31d4726e18e4fd8b33a2d425d551371f4db1370c741d1b00c89729a5846a88f26e51ccf8db34c4e55d2fe57c9a94f00c9a65b84ba3618a274b90c54fc398a910a5bc648934cc5ec299761e628251ca992b6bc51d8b1475e42546a97967430c7d29e59c5f95b2663152708f1b618b4cc16e47a66564ba95b3565a4db2c622c5289f51cae97608f30cd325648c4e51714d53c9f94105d2f656d550c31f411e6484cc8f234b482743530c458a324c30c5b88b11226cb50998c9246574a689527e0772ecc31162948f0a52840f6998fa5b49586d96a1766996217613a6d8e613a4cd510d792729a51c4999f16e32aaa91e34d3d02151724e6485b93a48caf8a31763ccae8b52e42c49c9271765f85355f0db4d4ada3603312657c4584990613a61861a0e28e066338ea4f5330ee49c7986487d45c2dd231a62fc5c9aa27a27a5d95631c534499230af96b354630ae62c1aa4286351c288afade1d4b392712e1866982756f2ec1169e95f24a20c5d96712e534a095613e49c2ad7119258c838b72728b89399127e48c48d5d16e4e4a38b911719c4187323c282458419566385589346cc53bc4e441c8b98a18e9e863ade26e31cb919216236cc30999a64f461883ade27a4d5c90c727adb8910d32c45c88b92e4e8638d35442d646ca383931c850639b6548a397649c6b)))
(br 168
(k 0 0 0x0)
(br 192
(br 123
(br 98
(k 7 21 0x5d0e61f4504c591b2a631c512242141047d2a5332820441a84d2325a4929391951245493a2d41cc3e92a15618c26ccf13e1bc4a8ea0de2a65b8aa9922282a6a6863089174b70ea33c4f864ade45c638b2152254d50e315654cb595d24e2a43e9172da57cb114131e22c598bf18e5b48c95d4dc45c648bb1ca4e44f8aea8e22e928518518c71c6a99632d2395550a7a824dd5f2842662782792b554559530c94dcb9)
(br 149
(k 5 13 0x1412e22144e9331665ac5d81625f89f5547516b3942fcf312a15a928b5)
(br 78
(k 7 19 0x4489119262c136b397623ca68649473244a91e25c998ab12633d1706f13945c9b8d626a5880aa6496e2ec728952f22c49b83aada5082c2939aa1ec5b96a11724cb306f2ce2dc54a4a6a89324620c588910ea2d4778951ca4649b9251c65b47d14129e1c65b8ad146224b68e50aa2fa4285b8934941f53716a63892864a4e5c85e49a9253cc5049326e09b505233162ccbf)
(k 9 33 0x1f45899e45c478b32a622c4cc7d16e2fc72b1a48c395271372665f4679222d414c939950de2aa5f8b75e45d85c98e5d43242f2a389e664b08513542449505fa8e928bc8ad1a43554113311a2c46a81105a10a5c8ad07989a3e8428c916623c5f8ad4dc2b4692ea1ec4a95217d3322a4b085d2c46384f2823545a8950d210456a6a0d529ec68bb1225044a91716a18ebc8b724a508354a08b51622a4128fa1a4324911551542d4e524e614d685048b98933a5a4ae8b51357d0915d4504999794943542acb12669a84895a1224ab6a0491aa154da97128e61cb5858afa2683ea6a394554ad28217e31c5ba4a2553906b0498f31766489f0ab48ca395d55472975099aaa53d35147494504a78aaa2e1569285d15a638490ef2440942288b2660b43e95228246ca795d1165ecc58ad136156508914dc2842a8e5122bc85492a08533c9b8ad1461ec938911e65a85b9c60cf5549b8c72e40c46392512e2842a87b16a4dc91842922478558b507b2d628c569925f81e646c5b8f63e8b51c62e49993714619e2e84a9762843248f2c42ec5052517224e4d8239e653c5085d13e51c2e51711e48c3e9372363bc7183793929e494c759c890b10892d4568a91761392c4bf05d324504678a95e56d0f315616a678b90d22dc2c4bb0b11748b8aaa6650427cc70cf2b44d42e8b90d2548a09332d6648589232d65c4b49532829c8d56842c6558f315a2ec5988b9420f312228e4991711723c56c2499734a49cb0ada2ea728a315ada802d15447849554cb8b333a6548ca82d08b6ad65340ab2c2da8a30a2284dcaaa51c2c22455522c468638922b4b8959049534d296b24ec699215624d3316b2f622c598bb27c16a4888511e1a42c9692b2574b085589b1c6509a13542fc950bb08f1e65f84d99e2445a8e32c475))))
(br 113
(k 9 24 0x60c2f293aa629e2de9b9b623c36c4189f2dc49c8b1413cc504bb1274944dc33d5926a22c5da66136b88c58aaa9ea6860ccf266b58a796718d29ea08db23262c999552d631cc30aaa9e574be9612e260cb796729a22d1b0ad2723ccb88893062e46396b2aa9182ac8dad621c61d23176534d30d332a236a093929a31cb88f32fc4cc93ab615648ca796731631ebd8d312314f33c6aa4e16a136a0ab630c554a094f1262b66394d0ab4d49b9632f6354574b91522d8505272ec5052512722c8d8314bca82b58cd8b70d623c3e8a116234c458b929a19e628c31764e53341c1e6938618f32461d49295517e5acad8d35052b09397e1e66189aa4624c5c8b718e31469891ad616b5052b14146c36cb8a66778db266534d989533e2dd9b12e28c355071061225056b04f22c26a6d8a91862c4cf97e48c3cc495393365744958319e25cb7b0e0cf4d4c397d12259ccf9332aa16e43a6e06f5045c47d0912d41a4b58c55348c8f31764d89c89cac6ad8798bb4ac69c26ccf16e53c69d232825fc2ecf32562faa6a4e0b3a6660ca79411e62783e9524944183b86f25c5d88b14f30c58863ccf2445f92b46c56c14d1b33e4dc2dd331363543e85051b26e4389f2464ac41cbb34d47)
(k 9 30 0xa984729a4e8d51768382798e2e4b599e1f4458832f257408931cbd99ea08a098620e56c3e87b2da494b197933e464ae9412ac4b8a09a6136798a0abe0a799ea08d346c34cbf2561e646cef09c99e8b923022cc93bc285271462de2b65d88b29a584959552ba6185b89f2ea554ae99f26a30cd32820c621d1b16f24e46cc515d54c45c9c9273541924e8c31721de5d85c98a54c4b99f2364985a9252b62a42fa9297611e5f85aac634cae95528254c458d52366d8359550b90772c4d311b27441cc516354c1bd670f35bc152a09b62c64f86aa2e1b65a81649d18a5353924e6782ce698b92f2214b7927152554cf31d4705c8b215ca096714223c5b86d8d628e8d8a398e5ec938a32562ac5985a9a61f44596d17e9b84e86996e28e5051b15a1551765345699e5c85c89d23425c2c5171ac2eca902ba2e5088b05a9a64f8a08d30b745cab05920e504568a916a28445a6a2aa0de559921792362c92612e3e88f11b0cf13a838a11622a41bcab1372dc4786997257c458bb2566285482749b2443e88f2be2dc628c91426a84d8830cf1aa46cd30ae1a657cb70d318c2dd5b09f24c9a92b116a78569b549c2ecb30a319e46ca796f1aa23caf8412322b44286992261846c9a94d2e21fd55156156588930c926c48828e67aaa5486793a6740ea9a9251625089396626e698649160734dc508912d43e823986161284a09192aa5e4499aa0b2479b626a19230c5348f0b15542b8af8e6b094f0b093ab78b90b9314554be8db35411e1923a88951c5c92608951c5c96712e8b8b58db1aa698555174e451c92a322b6554b3a361aa51d413bd33)))
(br 93
(k 8 24 0x2dd550e357499aaa294b1a8e1c63dc9d1564e4958a7a4e28e508718d524e2ac508ce1428d8528f72b224c9c96d3142acf303dccf26a3154f13546c1167b8cf1565b8e31e6a98a388d8f722c5f91e0ae8f322c56a4e9184f4958a6b7860c458aea32294b095b2c64f49ca8e49c958872d22fc5592341c1e6a39952f246cae9231565bcad8e359c3245092b0ef27443823d7d2446d8ac96e2deb68acaa62be528d51232ac4f4f316734c41ccf0a146cc30aa95d33e28e168648d20de489ee5ec568ef26636c1bcdc8750a9314a507ba8e5f8379a6133336a394d10e49ca796717e2ac91a0e09549c49ccf236314428a52be36c77986a085bc6296951c2c2799793121bcac8c51754cd5f17e0b757cd316f41c51d6315d5b4266a397911e49cb78ab24653479ace27a23c939475043cd5b0d353c19256ca091e59c122a38a53542dca118a282558b39721612dd4f3dc2a42e45904aa0e4e8ab33d17)
(br 147
(k 8 26 0x7793318e15ca984d96b15d3148b8239862b4cf0ef4ac2567799b2be33d4714719e314b705306196f18e1fc459429e8b51794cc5e4ab33a0e6679b61564aca38509472ce7989e9352e49b8a9a461aac58d599e28ecd867a661e633cbdaf21862dc679b61e62ac8f0b731c2ba6297f246246a38f315a31c9b38ccdac2b58b959caf8530ee16aa985ba2e1642ac7d0be9063d88b16b4ac5049a89d1164ac99b3a0ab3549588729e20cef2460cf26d4715d12b2dd7b062956c584da6e0ab3157912323c26c5352b246718719e62b4f7)
(br 84
(k 8 18 0xef0d48b87997219e9285b92a16e24c4a8db22c4496d554c489996d1e636c4891e0f751c439071de2749b89516145cbf0690c951c7794211e22e1a88b16e5b45c95a2da14a9298e11619eae8db14a19e798bf15a3787189a9472c42b9070f73bc51c9d13e24a6d88910a1566386d96e4cc5c8fa16e17e718db18e282244ab1262ba9984e93353431c8919e8d84f8ac99e3dc9b8bf1065b4a995f0931746e4a50a548c2ac3389328e33c8708322c19c6f0cf45c22c1f4ef324c5)
(br 156
(k 8 27 0xa554c919372da2a6a79ee2745f89116318e2793f2f634c92858d6b2fa61cc596711e41cbd93f26e8b87b8ab2c45a84285298a9984e8c71073144298624a2d4589335bc27e8b9e608b04f16cf720e4cc3d8b512230c69863937336534c5162a389f9372666d8588690c93dc5588918e274698c52da778648b50d32541189e9222741ec8915619231451c3795d41c2285196a30cbd8489a65b4471672d6064638b23cc2a69b9b608e314b133c53c31d3708b27a8b8f314f56c9297b1535bc3cd3f16a22e3bd3313d34c4ccdb0b50530ada667b9415645bd6d09b45c9f8f31a6678e62c2504b792b1422dc564c326e4fc2d4c72f61ee998528c70f220e6485096e5c44a8b514d3142acb11253cc730f71624882c55b0b14ccd315318e4cc8b8a112228c554f31865ec4589e18e314389611423542689d0f630c958f32147d)
(k 9 25 0xfa28e8d97b2461369e89d16a19e5bcdb27e27e46d250db2ac5bc9185c91b51cd39591074d441c9d29a2acafab620e45836d3d2f6a78ae81b6aa8c351c3155933c459352f64f433d632ce56c5bd4d0cf57c574ab1374fc36d4f4cc3364d8bd89b34c4593f34e23c498a0ab68b816ab799e20ea794116e28238d3711626e6d95f17e1c6698554cf1a68b8929173245bc629de20e8d8558db4fc73067a8e09e5f9e60c53144791226e5c84194aae8950b54d44e9c92e205933cad135394624ae9e613646c529171e656c5b94151c2a64dcc52842aa9994f2c409e5f85f96a16a798ef22e2dc2d49b99edb89b92228e2b299a4a12a294628a114124a4cc45ccf1422be5b94f1cc2b6279722453d14116f14a21cbf8b71f4728ad0ab2d48b88b29e46c56d4731c2acc93dc48ca39074ac2e47b85c8b714738ca987ba2e48c9b14a16e778a99921121125b8c922c136a095f26e38db70cf30c574ac94113e6dcc48b1aa648c778e519230cab07baf69596910728e9f86a9e616e51ca78a53165e4618d511e2847796336c4e88b95f1ee59c918aca6e2469f8f325607b3bd4714714733cdb5bc322a69192d258433d3725654ca0a360ab4f42ad6f1de1f4ad8e329e16f38c61a7e1461d94719546c274a513f2e42b2a087d2de4d89e8a791760c8b31c85))))))))
(br 103
(k 0 0 0x0)
(br 80
(br 192
(br 123
(k 9 31 0x9d3544795317648c8b89313e0b23488b04e92626a5d885324568ae8d52e413a4989b1f427c2364d96e54c8584f8b72a49c83098a28c2c8a09163945c8ad17623627c9c8e52d6b68da8ad3245046a90b28627c839255c421c3949b14620c458bb2da2e49d1074dcc70c926a1763544492526627c568b92dd5f020c6389f1bc3e96e18a5d8ad0bb3245c862a661764596d0b74ac9bb1a1763bc3d89718a21c5689b16115a2144b95f1023bc4387d1aa4f8ea1762a69596d2c418e3e91b26e2e49589b2f22745889596e5984d4b70732ecf307d26653ca996b1463061ec9a9530c748c28d1b24e6549593312e1365a8bb2dc27c751623cce315f0a998ea09065744a9611165b45687b13a4d4bc95f16e778a988b13c5051714149c589250c731495863a6e2be99863ade18e4f88f0a9116718a9972117504468691263944a96f24a23cbb2ac11e2cc751562a44488b0fa5e45692516a4884d87303e96a2cc21ce327c4dc8d0872e44e8c712528c2ec8f07535457c3d96e16e2ec95a9e1aa28e58ae2266246a08531aa2d6638c511e4945b956143584a397d13a5049c84d98e2ad1716128e16e5845ca6648cad94142cd3)
(br 119
(k 8 28 0x116478b893a5d4499860d224c2a972224b189a9872962a4aa9921463f84e8d336c324b751c4e44498a1cc49cd50958de36c9d19924c3d87730c5b8891521fc4b84d9761cc30e2a46916e2cc429912ea25cc9034986698b798a18a186518b508b3246a8b314734cb903a9762dc309350b73142d4d51043544e9251f42724e8b92453315548c2d469a820c517618aa7a66244438932ce5bca594324a22c798d30fa8d8428d512a24c9587d12245c2a89d1462c49c96b24655830c4e9252f2314bb0fa5b4558d32d648cc709ca4e13961cb1a9e25c2dd6b14616b5e4b6a9626ab78b089aa9a4e853d414ac53c95a3618e698a79411a652cc39672aa1d53313515b49ccd96b12312731d8325618e6989aa9a282a58b0a722c69984e83aaaa3157151ce3)
(k 9 29 0xa321c27cc986d8612dc1f49f1872d43a9c60822f83a8fea38d531c4ad9529a45c598ab14326e36cb10ab16e2a45193512653c16e8b92526a24c7d1b699827d1715524a354458c525623c5a8db51c56abe14b31cbb04fa6635427ca58d515660cb694331c9594f42c4889b8db1bc64851c63ce331c9a97b2563145f53330c286c1917272534558b12564ccafab60ea1fc60cad38c27d0b2d62acc71b14ac3d8b11222e4598c90b72ec19931cbaa9e0fcc790b18a2ec3d8ab30c51d5f0c9186998719aa28c51d4318315a51c6703e9b6728154b723c8ba4e1c60e324649cc713c27c672be1b69b94b2d628c8d80d0f624495925266b7830c6d861a16478d510b2dc53c6f0db1fc16e2098a4ac9b93314d28619cbc8c50ea31c318d534c56d1710b21c0d336c9190b25649c9b95315a24c4e88763c6395611b30c36cd32824b85594125613621c6a8c92ea5742f98a26a3548d8b913abc84d9762569989126e25d7f0d30859a6a0abe1760fe53cd31aa30c2be69963266be8a795a1862f88dade0812ec9314328ca586f51c58ca38a0a964f96f29a48c9991b31a51c4984795a27cc30751cc548618bb29a4dc548a68e66d82c63a89d2d47d05da9a488b914618a26a8d93913a5b8549aa17213a5b84e95a6543a8c62de27cab0ab14f2dcd313314153d7107d16e1a45c93726a274bc96f0b53542ec698ea24455afe17218a5b8c315a27c8738c29e16a0fa5b87322e3f9a61ec378ab2de23c7187193e3245d9628381caa3a2e56cba9632361fc719371b6354f3)))
(br 119
(k 8 23 0x24aa394d16a574a792712732a1f451ade1252ec6d95d3cc51d6b0ad8d33265d97b2baaf8a39aa14d6a4de8d50fa9c89722e61972a395f13e2b48b8a91b61b66989704eac227c9c9550fa5c4c90d3224534c515b29a4e4a585c8db51cbb0d31765284e922998a3a461525e541024a9596eb89170b657c458939767b81543e8a52dc5c86da6a2444d8751a65bc79a360ea18c5c5231864d44b8a3a9a1f4505952d66382d6574c713e2e4488d31767b91b2be49493862a565bca585ca9a4d44e8b12ac48c46d3f26a2a44b94d14165451ca31472c49c8b913e0c322c5c9e614730cb694d2ec2e4b698a18a30cab0ad1762e44f8bb96a254458750f63982e5474cc30c5d89d2444fc4b84897630ca38ab2466d84f8b534ce3)
(k 9 30 0x2dc8d82ac8b96e3245195b4fc56c2e4b6a7a30c3e856d4d53ccd84f1a65343a8672ba5ac4fd5b236c18428e55c4e31952ac4f45f05ba7a8b98e0d32dcb104f93531d0b14109f16e8b8c926a24ca790b1c699822e9b8c514f31cad92b1124d4d30c742c1b66386723c34cb515618a498e510a52818e718b8ab62a44992b1624cca3a7e46c859171bc1361f48b98e354588c90e34dc528b92f619cad94b2164ac3d91b146b782749b8b90d53149f8732566988f1ca28cad88515246cb7abe16f6a4bb06396e5bd2712217626653c13cb915632a0e63393f26e2e48f34c5488d9920b734cd51262ba5549c9171b6628204bb236b78a393e1b62946190b32a17c6656f11727c6987d26e6382a66392742c6f0b529e54c9188b12732a2b4c31461865d9870c3b2a6d8a692229a4a8d50bb34cde86195631413e5595b2de25ca79720b931c31c9f28e2b4728a398a2446314118a5f4a689997230c919395c4e341c1864e90b17624c7191b2b64dc6d8d53cc0ce13e63817cc720c588e515a4d83f0b112b2dc859370b753c27cb534c10b27cc71629195309c98e39445d6f12a4ac494a90b5294568b112e49825c933245b41cc6328c13c6984b98a28c648b11d40c23a97613e0d2294bb27e16e4d85b9465bc8d8de16e34c4f8b908b1bc22d1726e176a78649532828591b57c2dc458a0ae2136a38b90b734c5895338c354f30a995f2c65fcae96d0ea2ec95a8227c5c90b27a26c3b96f26e5ac79831d3f1765bd230c745c478a09c61764fcd32ac4e453c5a92515224cbb244f7)))
(k 9 28 0x4941f42345132a575712ea2549a8b52662ba6a8bb17d30c2d4410408fa09d2ec4f8b51a4750b12442dc4d47d2e43dc7183dc7d16242cae97e31c5d9562f642c6496b2b630c839372668b89f84896a1474fc5699f2c661c9192512552ce316218e8587ba2e28e5446d95d25625c8b9de1ec52cbb2660fa23c5bd332f628c3d94b17e6182fccf93d3dc8589f26630c6dad62ba8db161f4a393f1aa7b93527219c8b8ef10a25c5688d97213722e3eb164f451d0b09b27c5494b04d9ee5d8494f710a2a4858bb2dc1f4db10b22c3246b3cc2fc4fc3dcf316b45ca59720fa518778f7244244510ea27e2fd710a536c244c326612260c859232a64f4294f72964cc5b9072ec1a4951171173cc318f7146588718b11724f4478972662d45d9560c751c3587b12238ca914b0fa1a43890b1b65bc9f94f11e4cc2e4b51522825d86b0b92dc838c318e1d4d55e44fc2365f8519de0ea638a917212e52cf338c958778c72ec1c631c648ea0fc5c94b2e2a784fcf32e216aa0aa20db4fc8d96325652c838f31aa244518c918c10738d8313f3cd390c713f29e5c87797623d3d0d51765588394142c4fd1701a48f1aa1cc8d9de45c5c90b15699851cf32d65b4a785b88917ea08224691442d4751473168b8348b716a5bc518b153426c2fd4138c0d247976192136ce87d4e453c504b518e2e58709f2ba28c568391525053d08f1729984b92515a4ac778b517e2c45b4e316f4f45d9332ac2fc8b8ad16222e649332442ec448b5254f755441c5451b0ef1b629a56c478ab17e16a77a0e20e5194715224a5c9234fc5c4778c353c41d590b91aa9989f947172a587786d9865d85c8a088b2b65ac22cef1764f49296e1d41c4ab0a91566d98e18e2727193328e9b86389f9b64d86d89f28e52c5192309f28e5e45493d34a5d4ca9234fc5bca39de4cc2acbb2b230ca50bf27a8587290b45cc5)))))))))
(br 147
(br 129
(br 87
(br 143
(k 8 31 0x16309f2d41dcb99792d259cb68ac87729a9c83c8a131c5689ca0e618ada4a20a31ca710729a99860d5f20a4cc5da9e5ec2ad8b031d5b57cbb8a310662c4f97b2c6438bfade2e428e61835a665b4b1aa61735ac63925266314b698b2f62e53d1350ad4e45c83d8c751c9293d0b918e19c2587353c2e4d50ab0f21cc4e89718e6181047b18e5399e11a2944a97d27a29e5688312228c314c92f619e438b90c327cbb8bb12e5fc4796633651ca6861a9e1869996d15a5fc2253927a2cc8b05596328e679c606a8754e49a8c930ca998b2f653c5d8c72fc0b58d21c42898d3025d44299508a0b57d2748c86a89a2725896930c30cc50ba324bf88927aa68a520a62cb78b94ac0750d51dcc3156464549760ee648ad1121aa9e86ab16192bd87308b2e45a8830832fa2a4259853165aca69670a922cb69391aa678a69392cc3552b3cc2ad37)
(k 9 30 0x2be24a14728cb58c514729d2b2744cc23d2553d1914a4eca097d35e2c2b79632464d44f8ad1e6324b30b124abc8928b30c54ac538ee2ce558adaa6050a8299899a7227c569632562c256d4d2f221d0730c4485092511e2562acb698a1612fa4e9667383154f2e41ec41cc50b90ba9d9351415e42764e9661062ccbb1071ac315471aa6789a859ad65fc4792f15b4ec30d4713e26c5598e14e6d86197e15d336674568b51724acc295b4cc6a96f2825a4b697926a31c5993b17e5653705da824e4a798333656c53d7f27629e504519b618aa686797d41c4e53713931c122839393542d4a6a8e3064ecad0e74ace3062a4612330c30cc519eb68cab0a2b65ac5d061b1e2c44b8ab11623c71a9a1c62fcdb0a14d44686195a09d4d4798ab13e234ae8bb19e224458d22a433c34879a6a53822d6d11e3cc5d88d14e2a4348ad1141a426a349861865d8a94cc2fc10430ca102a17471a9a48c9514f0d23cc5d92b14e56c5ac3488f3122ec6d8e32d229d4d15a2a48509d2b636c5e5351632ac9b92217e3165ada918a31cde85d32a928538a798631c79a2e047a9e618e318e154418a32fe2344d8f31ce27c5884890a33cde92b18a5cd470068508524dcb98d222c228410aa6f4b48e319e2cc6284ac6da9a6248b9a12e648d952ba6a85ad4705339c7985398e17f4d4799a127656d252e429eba9252d24d49b85698e38c479672ba1762859b09d12aa68489aa3cc3552b28ea082cc4f8831162fc388f22569b8959121866d8bb1412ac18a5091e1426a8628c72a4176618ad28e4ac9b88f244798b12953d))
(br 78
(br 97
(k 8 25 0x17683a9e23cad96f0d639cb095f4cc2b69c99e2664d54d1532724958d17e2cc33c8c95a31abc89cac63cc1ad471392be2e627d7515f20e1d44fa9a3cc284615393222e46289ca9a20e999762fa5e4a394f61c53d051752de5685d94d4640714e4538b3564ba94d2ad1f0b7a3e5350b15b4ec0a393e4e51f2c2a69252164ecb78e71722945fa561075f4da9970ea53cb98c914a634738db24645c9dada1761a95d59914722e26aafaf226ae28bab122de799392565b4172ccb420bcade529992c214f5e5350ead682154f1575cc9593b30eca84d452af22aeca92524423c5bd1f1662fc7992b1224e54d232195244a78bb34241c6d8a51023144d8b3246464d54f44943553d2321f4598cd95a3cc9c92b17e15f0711022b54f13e9e87d166564ab93b21629eb38739e620e9992b5bc564af8d523241cc909ca0e2fd5313d51d41)
(br 67
(k 8 23 0x39d5f2943f88f9562b43392f0d52fc56c8f9411566487391e15b31d3712209298e5d93728c1065a93e0ce5889a8da22c9582ec9a90b2b626a558d52fc4588112e4ec4d94714631ce314e17679853c828448792b29297e26c2fc3798e1764ec4f87f26a5343d94e2829c8379252841ad0b1aa2865a87d1e651c649b6355412325f4bb9232b256c9b9351254e4b387d11e54c978a12562c45c8c923e838ad8a088110625c5c9762729a8ac8b915b2d47994f50c56d3b10551c23d0b0d50aa2c4638832da5845ca7a17e7389a885a82464a39c6286172719161c620c5f86f0b52445194e2fa116a78beab22ea8c8aca0a3369285aada2fa4953916342c9ea3e08f2ec648b9214cf)
(br 77
(k 6 17 0x3545f96a6d8a515a1b6588b919231439d190858ea2e462a4a26e39ca090b41442c9c8e32ac32463a7614a32533041a8e2ec3789e97e4bc8586d1624cd1725626e354f3)
(k 9 38 0xafa6a19e27aa39531c64bc9d89d9ce41ca19195d44f5231e6634be8c910a23215328e53c7b0ce2343b85394f0bb31c330e24ec598bf4145a8a393b26653c4f20e1ac5193708338c33c5d86488a738a3a4607229cb99231ce28c9b9e619251c8b962ac86492527a6292b0e70d4a4a15ab190533c33d3d10551c9586798d27671873a4612533cf35842ce564bc88f1624cd2518a50c7394715f14e18e598a19b618e3a85f956214478539069e8bfa6e18e6a8f30beab259ca09193244f4bea7217e9585589e89f0de2d4c718a20c959812725643e88f2a64bcbe93341c4e4a994717e354ad92b19242c2b8ac98a1bc31c7d30e4cc3988311653c59a3e5280d2638bf09f36cea8ab0ce2853d0e620c958ad1894e45897d0ea54c6487d1195648f88f96a584294a096f2fa4bc4587316a1f4a99592c253c95a161927986299e38c4aada53427c39cbf1191332763cd2505dab28286651f2dea68cc95f53c47d6d1474d42ed07030afa9c86488162c1bca39c603f2d4829166787193736c2fc2d8bc9b69e85f8559991c6678a509f36c518c91426a85a871a4a0d4c68955049c816a7a54c8390b276569890fa0e3504928d61435049f16f1c65995b2562822d5370bf5cc2d52310b57c829470bc99e5b49e94d2c48c8a11430cf2d4a994727a53c3f9070fa29c9ba3e19e6489ca2e19e73841ccf1c61c45091724a3c8678b31ce464f358c4942d4368be9aa1aaa088291262c51d1933c494c91426445f58d0e319f1e66d4408b7a32679470e30cf2fcd50a628464a9a19e33e6255928ebc862c2fa3d96a6792b26e48c528c90ea39d6d0f329e51cbf9731424dc648e74d43546789aa0e6d85acbf16b4d4528e34f587033d9f36a634c09792e6928ad26a1ac519231ce16a7996d2e491))))
(br 69
(k 9 37 0xc506197d2d48c93d102156718a9a8e28ec686718a5842cc8713e6785a9aa26c27c558b31c6ba9370cf36c2446294e18627c598a725c47cab2f256c9dac611c6287d0d65cccd8a106725c3b8ad91e45c9b9070b226c598b124630cb906f14e284349231122ac5987d0ea27c6d8a920c2a4929ce073986b098b26e29c718d54ac29c7391723ebf841419c9116a194479521d42a57f1363144b8c3172354ba89b8ab1b63549f0a94acbf0e307f30cad15314723ea193b1ce42c3b87d15a26c5597311f30c30d2b1b65fc9e9373cc3148594d2ae5043d88d15a4d4328852563545594723e1026789a96d244739922a62ac8f8a71aa2a636cc5294cc8618c6a3e2e49d94328e5fc9b8d51922cc798e71b62da2ac6a9791862da6497510e3147999e1c62e4a728c684af96b2a65e48289ea6a5f4a094d32a0ba508950c3314b68204c5564c084d8b919e448314b93242b432492922224750d51229c8168b6aa638c1c4b92c414e558b9294186839471aa3cc4aca79ce1b6538a1aa647c5f86d9c605a678418971662843b89b256314528c315a48c4790714e38c5f972ba856ca194f2c211e634b908f51c9c85c90e6785ca0e354bf8f313542c27d2b1391aa62c5fa7a1226d84f94a1b6538e71531ce7184f8a720e23c378bf26dab0b913d584b69252562ea9a8baa764e4a0899afa1aa5289591951c8f8678db2be39c4d96162c2866d9c617e1728f8e354cccb7a037a3e678db0ab5846189b25629a838d522e1351aa678ab2fc2fd5312b39c36c2fc911aa2e4e358cbb)
(br 60
(k 8 25 0xc30c327c958619661a45696f2c61fc4689533cf30a92244287d0b53142ccc90ac98a42c6795336c314971ce152528418b314e488859632fc3145f8e74dc19e4f9aa66423c18653ac23546288910723e6792b061a725f8b30cf39c47d3728c1865b4a392528c354912c62949b8694f416a5888d3325d49e93532a2143487d12e2b42fca92fe4ac5085a9aa26c629c621627258c4fa7a0fe438db28e33c3529e86194a2fc691522dad083a8db32429ca30a1192ca8a3ab2216448679062c63e8a386b12542c9b0b50db2b4e309b22e14aa399516a33c3e883314c7)
(br 51
(k 8 26 0x3cc5685f25e26ca723e38c5f8e70c31921125899e718870ee4ac2f8bf13e11e61861ac21c68f8538fa25e508651723144a88393629447cf30e339c15a678c92cc33cd561c9b8629371c6354db0629ce11e678db20e2fc4ad4f1475042e4309c62b642cbc96b2de294568e71392cc26d4f102136628b926651c33c56a2e4ac6486da6e2c2798244cf355870ab09138c3b8a1102314598b913e41c4d8d51e651c21c4fa9e19e7391758c0f6798911c628c568c90d62543e8b126e2fc6d86d98a539520b933c7382e447a4a19e798955d4958c520e5f453ce30ab1c62854113e2826a85c8cf4cc33c12533ca7972354958c917eba9070de5b4a091f1c62987994e0b92664ac8f90728235453aea5286a8e336c29c73a2e16d28423cb90a72b4164a50a7324588be92e39c2b45899e26c314d530cbb)
(k 9 32 0x20e618c90c32fc73823cb133c42c6790e192508628b309d92e21c858a31222ac47d3933c28d5b25628e7389b0cf38c38cdb26e1c633d07085a4a8b8224912fcb510a0a70de2cc3d8f32c232482848aa61c65c87195614e428a38fa26c1f45f98a17e528599aaa197f2ce5649c92f276534a387716635430d4f2465ccad92b0d541c33d4108f99ea989b04a97e2c44bc5689b276929c620e1bc4f8891423144d8a51c64283551f3cc5ccb08a7a46494838652fe62cac97d10656c2e4b7a3e4bc718bf29cbb14f0b91c65d87f19e738ad8a799e8bac623c4b8862da1254f4494892e41fc5d90b22e0c41ec5923e30c598568a61f41665d87f17427c5d872528529420812945c852a2e2846187d19e3885c85687a26820c5587a224ca8cf11a1ec751790ea82826c8906213e5c87129a33c5098a1560d42c8e720a3149b907166112508e31b633c6189b09b17233c4090e17e258528ea1f46108d0c21563f9aa0ba282309350ca1f46a8308ea17e858c695a1cc8393719e648b685d0f64bc718e728e1cc628b90fa1fc678a707d17329c2951f2164142893e14e5683d8ad1bc56d1706124a648678c922e6a9522160a68f89ea2e18442c9b10b2d43787d056ac6ad8294c516a47d4710b28e1bc8b8612ea6485fa821172b425cb533c27a27d1f1b626c8398628e36ce3154c7))))))
(br 131
(br 143
(k 8 28 0x1fd6933c719872de2448297d1795650b10b5ec31cc52e619b19e5d8e33165ecdba8618633d390b589115a5e4c39252ce4fd9b2ba57cc695616350c5d96b2be2dcc6ab627a38d4b14354c38ce513d2a69a8458ab2bc2ac1762ad4329e54c7193933c629192e652c27455ad6272c193d0cf4d438ce50fa2b25b8a54cc2866190b26a38cd513d15638cab9732b64d47293926624441afe2b22ba50ca598e354438b729a54cc905aa162ec518af1ca4e4bf1ee0b6a9a5a49f9564e52b)
(br 87
(k 8 32 0xb9ade20c9d1414a4378619622345286b11619e4f98b0ef29a5dc9eac212aa99370832e4978619562dd3317e282534a78b510e4bc4f8b731e7b8275233544e49e8bb5fc1d4254565232fe56cb194d3024fcef19e19cc517305da664195355c156ad9ab29e2b4b58a731c31c5d9ca27263c639ab26c1624587299e63c564678ef15315b30d8115220c9f862b1e5589c922234604c78adafab182b255858a6a5f5390c327e458bdb1e58c5489111ab9855afe0c32fa4d49bab64fc9e98f282234b395a07d2845596e05a104349630c62a448c9111a2825b97618f3158b0a795d1522b411d8f24a60c5399e48c5d9362662d49b93f26a5c8a68439762dc629aa1ca4e4b68b915a24463cbb4bc30c568a70de2144487524a22c62855d5b33c284a69ca234c586b31ce30c32822ec2ecad8b71564bca9a661333bc5ba7a28c6795713631c379920bb504538b52c24cc7789f1724dc9e8ce94d2fc9f95713330d2b)
(k 9 27 0x7f0c51ccdb12e33a61894aa620c2956711e2165c8378b91ca21c4f88327a23cab09c9867186d9de1b642d2b0ef4cc4cc14acd86d9123325c8a919e1cc33c872ec27c790db19e15acc8ef2660a263a720fa1862945c87d15625c40b3248c549920cf18662d0b12a5849c93713d1b6a195323229ead820cc34cc1066793738c27c5d8fe26677ac6216958a193d266534628e31727290a0cf2ecd08471a11f4448b113a23c36cef286324324ab2445f8c55f5434a43e8a91565fc4a4bb2824dc6a8c912207d1162e49a8552ba2de1fd632fe948c531c48c4e5431225049a9de13530c672ea176728648c52a62dc9484f9aa09b36c7d1222ac5c9ee49456d2b12b2bea58b39612a666cb198d18a2cebe8a0a4a57c438b91aa2826198514f5342f2a0a524acada1615b534b08ada8653c519232ee42c9b94b2a635455a660752d45849ca9a29e7289c9222c4bc8a6b0a176394b194d5d4584b38db4d42724d4bf8b91ca4dc9d15229ca58a321c36cd538c42c9486d96a4f4a18ad11e2a442cd503c94e6185a92229c6486710e42cc32962543f8910ad1cc3d86a9162a4558c527442cb9041a165d83e9621b677885a562b6998619392465fc728a71762ac3f9c621614e10a728ad1624944e8b5152314379b64cc478ef1c621c8955c10b504b093926e4fca795b31ca99431622ea998538f620c519691c613e2467189c8e33bcc39750c732448d630c742cc6871aa62869f98610b5755f0c7354958324b914618a2e4bb3dc2ec7b8619c657c915cca1)))
(br 133
(k 9 31 0xc087f4ac3c95b18a051d4f0fe3798f0f22ac6a93d4ac728c917256cb713d17c9793f2c26d97d2f262cb996712a1a4a98ab1222e433c958ad0be5fc5587f1aa51c4895d38c19e2824ac9d1769e8e52665cc8297d28e48ca70cf25679895abe2d4b792f55c3cc4ac53c5d94eab8cf27c5cd170619c614e7991e16f4acad8e326c38c9f89f14a26cbf8db31c29ea39412e64fd9d0618e3172324508a507194e2c4518b93cd670ee2ec9599d18a31c458afab61f45997f2de4bc9f814e6799b14251cbf8a94f46493e2d48b9594ec52c4ec55d4b16329c3f86f30e5bca38aba825f45b9c610aaf8719b616ebf85394a27c29c2b22cccf2a65bcb1a7631463ace2de57d2b0c594e5fc9796f1562445c88f1664ecb39172843169d8b30cf56c5a89f0ee5fca38bb04fa76798b725636c9b0cf28229c29ca11c6a78a094722e2dcad89f29e31d734945f8718a68bf04f8e51a4ca99e9e8b196a1c6ae86795f2b4ad82c694935332678534e32dcc596f16a3554f1691caa98a9ab227a1063497608b274c915305f95914b28cc315619d6317d39433c8b1929f85d4be8e32a62c6ac90533c5f5351351845f55d05da0a648a997d4942d69f96a1c6729732442dd7f0bf11e1d44b8c71223e8ba94d11630d4713f27a1f4458d515261c5995314695867854c718d52b62e4cf58c539bb3361465d8539923949597334e5fca3a762940e359d5926a5ac94820d830ca5b8b58b527c4ed5d3165fcbc85aaa619e9285ca5655c2e53d0cf27a5d86793d29c4ac9f8bb2ac4f55f09f276b9871a8e14e51c5b93d32427e6189593e3e8b795f16e4a4c594a15f30ccd9352e64fc5357d30e1f4ae8a917328e5a9aa79a3e282172a796f2b63cc598db2fa4a4a983f9331564fca98bea8253c5994d4ac36cd519e2fcf7)
(br 130
(br 119
(k 9 27 0xa69392d2584ac85098a28c1912c2c096d31650c40a9a2ad2b1222aea384e92e2b67b8949661423143b973172548528ab0f358494891172143284c306da8e958494f31b64a44309c95d55c8b973266ad8428c34644acf72ec5ccab8a31522ccd50c31356052317e5754d2da56447925166246a79672ae5e49a93f22e504628bb18617b5bc9a93929a5f451d2b2ba2565c8a3a321aa479414cc24699a6e2825586d8c34a4af14f31c2dea18b922e0d236d250c520c4a92f09297636cf31363544acab16359c50c6d88f34664cc18d510e5cc4dab628e355191434dc2bd230bb5042de64a662d21432ea272d595d56c9a98324a27cbb37a4fc579863165844b94b142494559372cc638a39392d294a7629a244cf02bcbb19e4e87710246423cf313652c2b2cc8772e662cb493f26a2bc5189b0cf1862cc8b97327e4d4acade464b90db4ecb686d91928653c61ac218653c99a52252558998a799e9b813a61a9a584a0a5628e36cbf18e738256999831561626d4ab95b33a5e4c288f2ba35448a8652cc30c30bb1866493f29650c565632fe2b45bc9d36a1866a8b5a569d84f92b18b1725d9ce0c9564628af1464fc17b5cd5911258cc28a315a55c9fade92849461a769a85685f4ad50ccf26e2869494716f0b13425c98716d33c5593f14d30a998a3af20cf15eaca4a4dc172538cf3540f62cc4489f95650cc91064cc3993713e5e4738fa28c948a197325659c2bd5d2da4d4ab9a1146184bc8b1252619e610651cb18af2322b43988731d1f)
(br 139
(k 4 9 0xf739c61a663246a8b729631c5f923)
(br 99
(k 5 16 0x5ccb69292724bcbf9572825853b16653c2ec9b0fe33c478bf)
(br 145
(k 4 10 0x998bf2bc798b74dc3dd472b630ca7929)
(br 95
(k 5 20 0x2ed8d16627cd087d23e494af8db4ac39d4714e55cae8c32f24a46789584ea3e36c6a92926ea195b)
(br 121
(k 9 29 0x2a5432f652c568b71562ec3e864ace1dcbf833d3755c9d814e5da326a87b94336c18b3dd6b2f62acbf8bb12550ca694b1b63549d9660a71666495f2865bcc296d2d24dca59530c94e4ca88b27e4944f8e728295829a959434cc478bb27626cb6961166618598bb5cc1924d4998f754c30d6f0c329a3dc7b14d5f42bcb5b36224c588f324448a7191186a684e90e294468b10a73dc2e4e70a71ccc286195d50c5684793315757c652ec15ab793e1662865395d1062b57b13b0519ee4d43a8a92a62845892513a1fcbb20430c27d731522bc5e533352176c28ad2ac2bc55a7e133534b717b2ba61c9a94d2d21f5470a9ad69b82748c88330e29c22d6b162a19b5119644579a927e12a5f57905caf29a89fada1729b8b6b162865d4b68c329a2c5850a991e29c2996326a4dd5d33c302324d898d102c887f1523dcb68b111262c5ba562864fc27cc3061a321ee244afa561dd4d28e13a6786107757425461b426aa3e2e62deb49a929626cb69852862249c9411b658529)
(k 9 30 0x5bd2b13e2c22c69b84fa4a67c9495327e57c97a7625eb98a092b2ce5ccd51252140ee628fa176568176a99732fe958c934e1f4978a326e5785d936136998b10db12b284b712f25650494953266418ce84ccc90a53149a92928492979286a788f12b2a64ccb309da5661cbc9290fa57c9f93328e54ca79372e4286494ca99b31e5f4af9592ec9a92926e54cc39790fa53c998b347c54cac8a189c8458a5a3e5da6636c16ea696d4ac4dc95a826289105d8e547c239a933a23ec29251565bc9c979055a663b93f15e6187b9252de52c5b859a6e5e454d1f53c2ec9b89da4a2dd610c323c4ec5d9360929725d895ac25bc5888f51c26c61a5223e519ce0db4ac2f9832f217f314978b7156418b112b584b694f26e5bc94aae4cc7b94110aa195312e6a41868f95f25e5bc5194166cc688fa76186728ad2c223ea394f1732bc5b89b11e59c39d37153324ab8534e706294d39c57ac25bc5191f0e72e4be8c294f30cab9331925b52b13f29ca585dab635519030c5996327221ccb96123e73a862723dd4f15a26c36caf0a79ce2c4a18b710e2e43588f15a4d4b69612ae3253712526ea58a72ce56ccf)))))))
(br 140
(br 115
(br 98
(k 8 23 0x54c2ba5d9c61ee2ed2329a33c5751f0e330c7287193b1862dca99231766054714d186186ba97213a395330ea5356324662cb587b11e3244f8a9a9e394c297f17e1569b93f1734eca395e32a45c2ec729412be5acae8af30c2e5331b66f4bca7a17630cc09411664dc504e30b90aa99a56087504ab9692c24bcac87d2be0ea9985fa2e23c1d4c30db5fc5bd3b1592768f8ae95f51c18e598db12a2749d82a23e2fc619531b65fc479372ac4cd2b294156a185b9c62ccc68c905b9c62cd3308527a38c5d98626650ca50e327653ca3afe2c25a4448f22be3dca3a5615e2cca18c927a564478db1865885d4a527525)
(k 9 27 0x2cca5186504a985d8c947c5489e9b623c9b8bf0294b308b23c3e91f3244d8ab1172fc5c8295410fa7248f9a527e634b49334ac294b715353448c9512b614f704597630c6491f51c14129e5e4a52ec918db27e2bcc70b718e2e4e30a698623cb08618578c3294a6830d5925430d6911f2ac2fc47ac22febc85da7a18663c2057d11a71aea17629a6194726647c5b53d75414a61830cb08ea6a4a68529920e330c8f14d47d756d42ac122ac89b27a5843598614a648718bb2cc8b0c32dc5f45288a1925c8324bb31c1925289519415e618bb2d25f49998113e428618fa4e86349d1432665bc9e9e613b534a093f3bc5f8c918d53c6393718f38c4f861a8e0d6578a9895654d28b933c2ea2fc6d94a2bae889da7a6f4d494d179134b485dada14a2a84893b1c65348f84197651c9e97d30c4ac2742444e94aba91f26e4f4a394304a2562cc18947286244552d22c22682a12b6e4ab91f342714b496d13a574450a91f42fc584c36143cc9596e1e621c8b95d23e1f4b696917e684b90c32545ac558af12a2eca3985172679592c42869996915628e7193727e4f48b8478a3a869d8c593e1c63e89d96629ea08a7b1a07d51c6d93f14723d6104ea863dc588bf192bf82759b29e1d4ca96f15e4dc528b31b64cd5328e618c92fa2e430d5313b26cb589f16e5fc9b8ab1765a438d8b2be2cc51c9baba19ea18678e350422430d332947b8afa7a7987195719251d2b49448c2ed3d2c23cc3ccac93d51c2ccdb05ccb33253307b9662dc638ab23c29e5993f17e6184789d05f2ac3596d17e1e69b99e0c317e2faa396f50cc5847ada634ca9a11661d59d0599ee3e8678999862dc638db09d2ecb0af247ce5))
(br 143
(k 8 30 0x29c5a8bf16e1aa0b760c9d9c62944ed5919956c38d4713b5aca987195b5f4c31873dc565790ba8c95645653b4cc4cc5b899aa656ca6aba276394538af2a61c69999e28e30c5a8e51564ac9993b18e3244f8a72d629543071a9a69cb798b2f65cc3166d53b2f658d751756846556d63cc19773163dcb79632ce5ccbd8ab54cbc861cc35f40b92c4ac9a12f2a196d5ac5f4a98ab1522d457a561aa528beaae29a648b71692f6a3838c50d5333d5d05ec91186ac93b14a2dcab8ac9562fa648acad62a65c9b52565fccc98b2de2fa6aa662d6575371570832d6a68a6b2a324bc95d2669e8e53cc5ac5597b30e1f4649a714a5f4c597316a5649d95d26e2b29989baa656c9594b18a2fc638e557c4cd4f)
(br 87
(k 9 33 0x12359c504e33dc5888714155c3cd5f13e2e45b85d8b717218c5287b2d627cab8f34cc16a7195d5e491192614b698d37e5ac6295f17e1e49e9865a4b08314f71e697871a9a091aea2b4c597f4cc4d88711a2e44f96b14a5a4b694d1922e69ea761762fcdb1530b738d371534fc2f67999d2ba504b488915226ccd98b172234a688717e36c5295f19217e7ba8e266a78a982ad531e6494b49ee534a3a5613d5cc29d3b2ae53c9f94715a324958a9abead82e4648c30c94f4a38529667993717e1ac6d87d2b6314a79aa17b026c4bab255caf8832822b456533096b3a7622cc58c916e51c1bcdb0b35acf317653c55859a6e1ac6295b33c3cc2ed3327e51c3cd7316e53c9d8cf45c30cc706189d93a10679a66166b593f29a0911622da4e88510664a7a162324bb0bb1ac3549296f192ce98b04893abc82c45326c28e478bb27a458b99462de3e89e9561766d9370a69aa5d4b90a393d2ae534f30aa2949b985146254358b90ab1f4890bb07d2acf7051cc31729996a1ee5f8b092331c1f52b14724a5744598b2fa26c20cab2565344685a9b612a274bb1472fc918c738cef)
(k 9 34 0xb78c914351cc69370d626e2d8b11752cc0b6798f20f350c8b27e0d2728ab16f28e5d8a998616159d3333c4284e879ace1f4478b3122574928892561c61a5592865a49f89f14a28c6a9475bc3cd4d09706938c6d8a914622c7296313e9e8799661864195f0d51c6b987994d2c6394bf89f2e64fcb695f166b092b15619e9ba7616c5894e5e42a44e8b11b65fc55d5f25e534a598b2f254c959471c64fcb794f16a23c772b61762e4548b38a082b4b393a9d98727e6187f0bb186458d22c42b221cb795b1c6b38b39721865d84d9165cc5b06a8cf1769d8872cc33c5db164ac2ecdb1251661045c8a515211e33c5d8d26046a99219e2149e96d12a29433c6909d30c9b8b92fa5749105d9922ea6793f1b64ac970649763b84ccc31f4584244618e333c6d93f2fe4ace493729e1dc6a9b516f53433c999810b35855b1330ee36cb118b33a2e4c3969282355470f313e2144ccd52562ec44ae6162ae96a10abc8a33bc38c27a6a86a96d3bc3bcc91ca1aa8b8a34ec429470f35f438d5d48c38c5e4852b623c678d52dc38cc511717f48cbf0e30cf14d4f42ece31921f462d472f2778e513e638f7))))
(k 9 23 0x16630c5d96d0c35f4558bea522526a8f7048cc339c30c9993b29a52c4f9661862bd6728e0e730ce50b31e67b859afe2860d25789dafe5d8cb976b385d96614e5594b28e4fc2848f0f726cbf8a918a4ecd50a71ee5b82ec429861865781a4d53243f8ab93b2ac51d790c328e5aca598a61c0ab2bc79999324a38772965e45ec9d9869189993b50c26cbc88927227c4b8af1521761fcc5166296c383f956254e73bd3d073a7663cab8b728e2441729d9332b211273891157504c3873a961564d9de16a5395315e678b095d15d5cc3f8b733261c5854714328e5c84ecc33142cd5f0a39de1fcaf93f136a589e8c562c09d296619de61ccc8a714b2445799e286be8af8cf2fa4fca59613165ac62af219e7b95349414b2ec91a7a638918355232529e96b3165845b92518e33ca98f753c14f2d62bd231de2ccaba7a58cbe8c72a633c9297e19e50c0c948dad2ae5a4c48bb2c62e6a78a12fa2869492f1734ccac94d16327aa59de286928919ca31d5b))))))
(br 157
(br 97
(br 119
(k 9 28 0x2de5d82dab63268fa2e22e2449a9562c6464d5062ade354b911934c2ecb094f4cc23e2d247cbb1614cc2754b0b0aeade85da5a28ea783d93334d17136c58b6aa20a0aea8c96f48c2ed6b17537a4b4d591e2ac126648e62dec98c510255ca58b097111e11e4b58d1265d84586495e1744a9472462048f8cf18a574d50bb2e459cd345cb196b4f447ca397b2ee55c3385dac671873ade5cd3d18a504ac8b51026745598b17347c584cf0ab2323154b11758c4f4d311f22cb58e32669282b2b39412a256c59d4725a4f43e91f4ccb48b33cc2c25d93910a6ac488ad2e65ec4f4d50bb19ccf8b519e47d431a54fc60451c8f9769592905dc3da3e2ee9583ba6612ab395712b39ca888f9565789997211630845ab60d52bd1714f52c45cad8ad2ae53cb392b27e4943a96d0c2534a09611628c9430b194d47cab8a196345c339830934a44a57b2a252c46471a660e747c55c773ccbb0948b94ac8b9a68285ac274bb2965c45a96347c6786724a55ca193d28e4e4c7)
(br 115
(k 8 32 0x3942a62cd170b92ec4d8b59e69e820c79a7a998a7abe18e59d4713d29e51d6114746c156929392c63cc2c54732c176a7a861471bc678c724a4cce31611614cc639435cc59cb497329e3cc67a7e24a828a1aa24a425c59c9d18e5cc2542897626a46cab0e36743144eab2236236204bb14c5ac8d8a53945b4a8ae20baa385d83ba369283d85345c6585da8620a4d45da9e17652d3d0b8a9e9c84cd170b622c5d87714664a3e29e40c45d610de52c658a31224e4ac963252544ab93f28e46d230c58c540c2cd3d13d2bcc39632a638c9491f27e958604f32be99ab261c7298d2e65a4b692d282534c19510914fcc98db11f324a18c711f58c495471852be2c2a38cb2862d29688fada50438ca1864a3ea8a36326a78b18c519e8b85791f4ac6049fa4623e4cd3d031d511a7564b58971434f51f14e2ce5797b28e14ea789b14d4ac38d232ec0b94ad5119258c538c709b2ec53c5da6651c8d95340d19)
(k 9 38 0x1251665b4ad96332669c5187d14229c58469c3b30e9e85335e19eaf93513d314a59250fa24a59a9e66cb19391921664f85c54f55d03061d030bb23ccf15669ca5872aae1ec51881a362bd8b0d609f40c9b15950c5848325229e2969282e4628951622d4584772962b42da3613ca98b310627ccf11b5b433d671671cc5753d11b58c51caf2722ec5595b38c51c3b9392a628c4f8b311656caf93d2ce58ccb04f48f28e29ce796b40c5d95714634c52d0b28299869ae61614953f0b3a8e1ac5994316740cf311b06388dac67196b32656c31d3d5a413a5d9811562c4b588f46423c8b08cada5788d85d9c6488a716928c464614a734e30ea89532b21c6928c096a12e51cb398733cad9431294f4f303d8bb36e564e32be324c991914ea785d8af9a742c9294f27c64c2bcafa36658694e32a62946496328e4d4ad8a724a3cd3f0770a8a7a8ca6634a1c65d88b32628c4b8a70bb354a993f5cc9c8658c70c75cc53ade16b272574929c631cc9831d6d151684528c946c9988b0f628d4b04f85098e7189fad61ca499772c6294605471164cc5785b5632ba51c528ab12229aa595346c538c9272c1a3e27e12e858bb1469584d45b42e49127c188b10e624cc185ace531c50d4f0f32b253c7b09a8912bc728a31741ca7199604b95e718a35dc12a58959172274a194a17631c65a162ce4ccc38a11062ac6a8970ee464544a1a3653c9f8c729c196b78bb23653c558c713a6485bcaf1e695a3e34cab9034142bc29ea39c64d4af929166415230b32b214e2ec929a715d2bc3b8b512e2b25588593d58429d4726614e244d09592c6324a38b5172ad8b094f465030a79470d658c9c8c940cd509e91923c9b2a609b53c678b331c14753c5396131654cab96340cc38ab296c98ac90631624a31d0b34c17634d4f28e31c57a361024f54309723633ccb2e64fc33d1f45c40cce88d94f38cdb)))
(br 87
(br 129
(k 9 26 0x5588b98e2cc488a399e27a6a89b8a60a333cad2721ce6488b88ba8e698b59a714e5d88b8e750423c5751b1265ac5c9171762ac6a9160c733a33ca736c18e53d4722e3243245885314624cc589f1aa34cdb2825b4598fa16239cb514f4cc39cf3028e8d98e9b8cf2d60b531ca72825c4558b390623c9989e9224e45d8d538c53c2c46a84f98a23ca098b15aa8a5e0cf166314af9374f42cd4f08b2666a87d2825644893516a0ce45c5687d116504488b52665288b9762c49c8c91e6ad8a79171ce12c3793514a16933cb08c54f4a989ea6641431a58ca999e2ac5298b14223c79a5a082972538b32c654c8b91b156648979b61c619e3254f31c31659abe1c60b933c4389d14623cd38f314a5996756c31c4bcd31929ba4a2cd6b1a62b46396328e0c945da72a657c6ed371162ac504a305a98e8d851cc75fc18e8b8a726c18a5389b2c42cd3314119e7185397618e4785a8cf36c798548c90a73145197f31622c51d3704e98a4d95315146c558e318b36c2cca08c931c29c8f39d190e320a1ce38d752720e35854d25a22c9e92509c9ce4dcc7923126294539411e65a96f2b634d2b)
(br 130
(k 9 36 0xa78b7963192958db17618aa083995d53c5ec532de4e4489672aea982b4258d532c479c60e65386590658c324ef13e12e498ae9460c9574ab071a565c86595914a29c498db1aa394ae939122a08a097602a4db4dca38bb325233dc38d3f14d0a759cb095f2a62ccf312b34c1c6564ae88b1664a4c539c146648ae9962cd1b048cf71de28c729474dc418ad1961965382718a2cc6984dcb69610d620c4998b11e34885272574e331c574648648a71a695a5e0a6999170aba561a49f95d29e2725045486915a574e311e28c55d372a6564999170830f7284b486d8f2156589872de19c5d95313e658779e624445cd30e32cc38c3dce712645c468851222b49a8691e65c85598e12b3dd2f117325250891de39c978f338238c999911a63145daa228e38c8d8719ce31c2b299a461c6b68778db19261cb58cb2b2a68a3a5628e39d1746409e4ccbb16b32c26a658c512651ce28bb30671865a4a19251c4e8c530e3543b92f1262e4518ab2361e65ccb58d515a32cbb2323d8568e5192a78648b7ad6958354bb24a2b49588d2ea5b45487d29e5747192215214223c4e87911228c548ad32432d291872e43552f1264ac588c529e4fc9b94e04f38cc70a69765651705d96f5acae86aa2e5b4565250e620c5589507b3145b4e30bb22c948aea6e29a958c73bd1f)
(br 140
(k 8 27 0x19238d2f17662cb095133caf892ab646c458b396a29a6a8a091b5cc2be67a9e0b199299a4616f29e7398a1c636cd31234f419e8d87398a48d471230c538d3f11b25e4949ea6e2366585a89290a2a4a798e1661766787d0bb29c4f57313e394b188b1362c4639371568b873a560a698b1c679ad66049f8b6ade1e62de6a8b92d4b484fcdb92e2a45d8a733c99817238cf32ecb7a7a3146394f22e8f81e66aa3e53c1926a91b2a22ea8fa660eab089b26e0d514a7993a2d6a382a9622545652511f2ac1e4b514724a48c9b96129e504ada5623e6384f56b11e1f44194128e31ce31331332365383e9225b4959373162ac398e336c4f499a2e34c23c29c5a4b346c23d1712a34c5592b14d47c718b92ecef)
(k 9 39 0x1561ee1964e472ae658d17014239aea584a51aa274b687d16a2e55309e8ab3dd332b213d1767b91e2366785d9664d44997f0ab22e0bb4ccb3136564568b126a7784f4ef48c4947798715a33c4986aa4654cb1ab65440d22c2b897326a4b4a697f2a65053312629e6286f10e32c196a78a111e6bcb096b2ae39c998b998a7b86a94e2c49189d0295332ccef0bb2e43bc930ef26d3d2368b8adb3a172c380c53d18a48cab11b1666787b933544c91461710a624a649de26648852ade58cbf8ceaa24d46a8b518539cb68ab14f32c679b6176948488928532ec739c60508b117259d2527a5d9a63cc57c738e30bb3bc6a93d51c1c615f4ccef28e9295127256cb6a7e0b11ee2ac518a522e494ac96d282648cf07d38c13a8d8cf2d4b386792a1ee58c3e91712a59c4797f1ca27ca399654c23638d6f12e394c18ef2cc948c51a607b9b653c4d96b12628cb39575745c959282254b68d318a2cc948e3196919870b34f4ada6e0718ab9413dc51a6e28eb88c546c46cd316628e738628b333c9f87184e192778a7aa24a4398b88ab4f44956f27261cad98e0e35744dd510f357cc895311b3dc2beae9515b454d2526628e9f9392b2534ad8658e353c0bb2c62d4488bb9e6a686f18557d1b11b5b4ce8a6a7e176a98a9a4a176998ad14653c5c4e30ef1c66395928e56d730cb4f4c3a3e18e1928f8b111733c629292665fca78bb06aa6e7188dace34cac8649ce56c3dd252729792b))))
(br 77
(br 139
(k 9 25 0x31c34c588658d261cad85a543196678c1ade1a65594113e7b885aa62d6b18b32962b6818b0863ade51cad8d51a6b98a90d32ec50ccf11e4b4a09870a0a8633d0b15648c2ad6f3dc48d4b4b4a18ad1722444995b2e62ac3d98711e34ca5aa62de56cb30628cb39c4b94311623c6a8ab30e31ca395b5fc09e5bca58e70de3154f34248c31c8f0b32b4a395b40d3d0a38c92ba9e9cf1662b47296328656cb586f19e32d3715332c6797f26e58c5994b494739430b99812c64dca5a4a2de738b32baa08a7b0a24ab087ba8e25431d032da53469a36282093494cf166574b694d272354a98d320697851d731922e4a59632a634d3f0415612c654cc58b0a6e324559671665bc73a0628e3796b14333c658a3ab64bc9fa320c62ccbd8a716a2ac7b9371aa25c2b87318b28e69815cb32ce28469a3620c3e9de0a52ecce98b13e2545485999e4143e8b51aa394508c52a62ac32d0b0cf3dcb98da8cb2a66993f25e46d33)
(br 129
(k 8 34 0xa398a18a19cbb18e46c6995d17224c31ca920a1e4d89952ba3245589510e0674dcc69af32ec3a8e53cc985336c5686b0b91525fd613162c44589127c3146f0c72ec27d2b1e653827c3e98e7184f8a50d62ec50c518b35745089e18e27c8f0bb13718e4f8d327220c488ad2323cc958a32d427258cc7176a084dcc713d27c58939306324278910de4ac798d349414aa3ab618e282929971a660c2b5372ce1bc418912723cc4b8a51924ac58a5e2ba38cc191b29a544a596d16613ea3a162166a933)
(k 9 30 0x918ef27e38c6d8d3119504658a30cb16153cf70e3123464c7091a32c38a3aba32c729632fe4bd051de5ecb78971aa2e4598911624ac648a329634c324f34dc2eca394d1964bc588779b65a82e54f1ca2b44b8a31565bc5a8bb1674bc799531965853313329e29c4bc4726e31c3588b1ca51ccf0cb2b61ee32d370a3a6ece8979c654cb78cf0f71470cf2c2ac99126a4e49f95d25a798479c654c50a6626659a4a25628c658d32462ba9794b12b25e9c87b9765fc48c8f2a24a44bd3319229e8c98a18a4bc6a87393e324598a79b6564c797f15654cad95111e24a8c92307ba5e4647294729e4e44b8a338cae87ba6e2d463a8626e19e32c8c96216222c489ce28639c519722a251c53afe54c418658b94fc51c4896a1ce5d86787ba8229c5a98e1ee9185c49b9252c56706f18a3dca506f24a28e7b9192e654c91a9e0cb16a7b86798e54c9f91918a2ec930cf2cc3dc9b95616639c5da5e28631cd513708f1aaa393f1765ccb39e616719e20cc7892a7e13c458c751c39d511562a29794f16664867a661622cc628a12ce19c418bb34c1cea89371632ba31d250bb22c33d4f08f1b45388c8d51f438c8314f3dc34c9294232e998718799a63dd670c74a4ef46c31c998518bb39c53d4329a54c9294719e9e850cb1987116678a71263cc419330fa2845a92b0c51624a453c4792d30e5045a8c1a363cc58cab2521569e8928c515a6799615950c7997230e6385d93e14a27ca712b13d50cd512d2ba564ada5e2c233d333dc4cd4b11b28e50ce3099a5e598ce8c54fd0b)))
(br 82
(br 119
(k 9 28 0x1331b63cc5bc6496d2a2b793d23e8c94f1421bca092f16a204274c52ec9f84b4bb28e638f709f06918e8c9a61ee2ed430ba885142204bb14727a6985daba22e4793f0d32aca88284bb2662b44288f2b67b88b96a1675d4f30c51e66a8ba9b631d6126a22e36c3e8b11424bc6988f27e2b47b89e95650c2ecc516a47c63a4a11934c8fa6e4a42ac428b10ee1172a4b31420b347cab96d14e1dc2e91924653ca08c531c488e71722d42acbf8690b0ae6b89a914228631d250b8a4acb83157363445d6712d2a25bca099229e59853cb0a4a50424cb34cca584986b2ce8c892a6a15d50c4b9712d22e21c4652ce5ac39d4b0c76a4cb8ad0ee3149991947cbb036d4f037ae2a194b14f50447da5173314999352ed290bb2a247cf3029cbb1671bc8ba9e2d45885315621c478c718a4d4c197f0bb4948c9511e64dcd314f1ee4a431d1f3551b0974ac14e2b617264a2e24a959352a23dc4a85d10a192558ad2825d88f1414a425262a5e1764893f092ac24644588f1666d822cc94dc2cd230730ab4943796126e53cb187d28e5044bd1931c47c5c92f25627c9b92927e798978bb15b0b14bd4312a2864087d11e1728c9250912ac638b334d05)
(br 115
(k 9 38 0x2aca78a794124a14ca992f152598951065d93928e17627d8b08325c54c891254ac188998f20b92744094e0e6508a99160bb4cd611032561662ed1948c4793f059ade6d88195123e2ad3731425e5bcc395d22e4cc9291f17253d05246214f7040cb33148c93714e2e4b11232447282ac614bb1161564e9191b65fcc525a4d4a09612ce5c4488e527e1bc4793746c7985988f95314262cb785311925c54d4f13e2a6458338ee5847987991b11f14ca71431cc4cc8f96648cbb1b611b54499a061669b851c4ba3246c6291e11f20c46ca726e23c799ee11f2ed2b32446c9992328222c4cd0327e4143e8ab28c1475742ad43232564a89832724f51f29e1bc66cc59532c26345197f32652caf96315661cb595d0fa4949b8752724bc6496608747c3d8730d64e47287d0de4fcb097312e27c5588926e46c7ba2e23647853cbb1424bc229170fa2244f93719251d0308f06b0e6629b663840ca89172ec5396a0650b6b0e20c9a9125a49c9591664f4a7a3e5ac4f5532822324f5332c21712c225c22cbb25a314a0a3631ca789f2724f5251194dc7992b0b7a7a5b455d410fa29cac9672d64dc9593925a4d4ae8b548c2668f88f24a4e49593d18a55818ecfaa65aca585f0ce1dc5a8430a648c598b898a1942a97313d3244b89126629c2445a91e2deb097f099a3e9c858a7e14f2de20cd0a7a2ea5494b2b22deae9330e52822cd8d14e2d4588c524a2449685f30e4fc479020ce4cc4287914e61c488970c73949f88323e2cc9f11f2ac2a5372368b82ed1b141464bf95730e3ccb386295245c7b94f27227cb088fa5628e3dd3711f2a2584e50bb18a638b08b0b6a348ab414cb)
(br 149
(k 6 27 0x798cd8828ad2556129c828c55042ed5b53cb9865b0e5c4196a79534e4314b894635456c495412ac42d3f0379967989f9b628261c9f05da0a20a94a5e2d2a886594f4dc354a98d34b48f9ee1ee9e8b0a462cc8c903)
(br 123
(k 9 26 0x1a65c54f2dea18a985a4a115345c354c553c559610c52ceb799610242c3483110a4b4a08a713a2e45691e18a3245c8bb0be518399432ce2a4498a32e258c648d329e1565d98e2c253c8ba6608311ea19711464ccb793e2e20ad31c1061e94146c5d49122e2ec9c88dae265885893366414ad9a605d9128d87513a34865a7e2ce42c5c8bb31646cab14327c29c29d0b14634d2f0d308332cb793f1224e432cab0d24bc8f0afa364b49793913e56c5c85ca0a99a4a18e34c47a4625e0d21965bc4ea4a4fc4a92f42cf301712ec5f0c3912658b118a63c478ab46c6993f13e56c97a4a6d80f4c53244892514e2b65691e6ccaf96318718e1a44e87512224c6f0ad39415f2b4628a912258cdb17c1ec9504115a494488649b62846395f2ac36c62a5e18718a6d93e2c2414b11432d448cb90cb354196568b93cc9e8d34dc20a2521128da8620a8b88da9e0cc45c6490611b2d55315a0c729c358e65d854d1b16a1f46494618e498a8a6e1127988f07299710e44892b8215ab484b95d5ac224b508953cb8850d5d2a6414559421221f47108918e53d9115b30624c728f32d66d4308b529e4a4b893f6a42acb4a2e4e4cb1052a6998638ab4f441414e5dac62b4cd9292e24fca785da6a5644f8e5272324315171e64dc4893d2663b82acb893546c659373551f)
(k 9 32 0x27a4f92923623e2324f50523651d6f25a28446d7313e15c4187310234c2ea8c9672b64e49a95d2b26a9292825d94e5842e48d94710254cb0a4a48c439571532363554f18a2ac2ae1ca6596116652c8f88fade58c53d7f45c1a68b93e57c2ba8fb0e23e5595b13d40c5186a91b1122b43b8b9ac62a4398cb10e20cb788b12a61c519e68582a48f8f32b65c49c92330e52c458d332c8f0a398a544af8ad1ca4a4558a34dc47d3f0ae9512725044392d1424944197654c9b8ad29e4a4518ab18a40d2f1b618a15ac584948196f50c37905232232494c52c20792c61ac9193729d3d10e206494b09191ca4149c93a13d2325ac508812465398327c29c29d3d1ecb984955d2a25848cb1623651a8e18a5589295b2ec61c4e87912e4b48d9631922ec3985f1568b853d4759c51c929964a48f825ccb06311f28c498ad61c2d94b15f2ac47cb52b60e547c398a712611ca591722432c6f2e65840de658ee22c29d4110323d0b08ba16598225251766446d9a911e5b4c194f23246c8b8e52725ccad91f25297840c40cc524a1d4b086f20a2b685845a7aa3862a5e4a49c8a3ae214742cad92323250d6309e94e4dc8c8f211c2f84f90b2728b8b9166394d30db4fcc7)))))
(br 103
(k 9 29 0x56ca392d266574c68b12a21de38cad9331ce5752f05ac6738ca98f32c616a9995f0b539c5995d14e8f859d3323e11525147266544b7a9e4a44953d1470d30a91c64b86b204b188b1762cc5586d0f3234388851224a4d50a18b0a4a224a99767b88c98a12f3cd3726a17627e464a79371662b44788b0de5d92d0895349996129e15a3488726e7796a16a22c538b34a414d350e349449450d8717b29ca792d0b54642d5372be23c9988b51c6485a8892da53425c538b31122342e94d26a4cd51151584949e62864dc4fcf335421429d256345889a9330730894d52516a3bcb594f2740ad2d4ef1572ecab033a862c43b8d516611e778ab0ef2ecd309b9de50d1718b0b511e5d9ee1522d4359630e65b48b94f1623dc7793711e29c458b315662a360ce8ad2d4a88851aa4f4baa3e23e50cab96f53c6493514b4fc7b96115945c4f52d04f98e38c799b515a58cb78c2a962d214c3096f116ba8b8ac22de3791b25a15950cf726a9284f55f2b299a161a65d4308c932a54cac84f9622d42749e8f32c65ec4495b1c6c38ad89ea9e5646559d4b4a8892a6a5b46b4a799558445da50e32ce23c2298f126cd9471630b551c59cba96d2c65856f34a2ea51d2d1a14bc4590b2b613d5a48da2e14ea8a862d223cb38b56442d25645a96153c4950b2365dcb386b2ae27a7396f2a256cb694757c4947185a91ea582cd3316a22c419aa13a16f50c93192224b08a7ab62b6ac84b8a94cc6a96d0892d456c6b13351c53d511c68c8286b182e9524f9672b62eaa382d5754646489d31503)
(br 99
(k 8 29 0x1a725e6347b8691ca184bf9572d62ecb08a70a88e725a4f9254649e8538469068b820a8f9c62d4a888927a29c8b92324cad820a4f925315370a19763949f93722e8d88f15a26e0ad2d4738832ba7198d2be17115a23c8c93ea7862aa221c8b862a7a1144286113d1ce46cb1a4a0c538c928ce1ce494bb2ce56d0308ba3e4f44b9230f646447c819ce10a4786f15a1f49b99213e13e47d250de4fc574f714e48ca311b0c94dc8b91617628c5a93712622cad92913a29c8d86f1c659861c40c7b0de2a4399c62b46496111e45c29cf70a19ee25cbf94b2069e87babe1dc47ca30552cc4595b27e8583dc8c8e32528d8b523e2b4a385da0a778d3)
(br 86
(k 0 0 0x0)
(br 105
(k 7 24 0x42d2525e534949512da4d442d2d2ba48c71853cf71e64bc5d87b94f50c3dd674140ce959252aca597f16625c488592b258c8ba0a57420a4acb119c5994b1052eca893326a3cc5a9de1de42d3d058a4a4f49f9231422cca192b57c3bc5591e0933cc354e313a28c4194f2562c4598e524a50c62a322329b88c8d50e350c9b8e5216494a3a3624a4bd03)
(k 9 33 0xf308d94d252b38929350ce1cd1f11f4f4465431254dcab94b27e1334649f92929650d2f135574a789f1c67384ba561ce548628a748c06f28c478c9315050e70829c68f88f1e62449e94f3dc468719de45c2ba8b8f711e0652a5052661ee7787393a4a4a8840a3656c46c58c29ca19ee8287790a2364158510554c50d612a220a4cca7a3248c236214b192f2ba829e60a7415751174b42cc8f9ca1ca2d23dcc88b345c919532c25d53d14319147ca7a6a23647c8b8b325e27c4795b20a9287b8e74acc90e70ef414e32ec3cc46c62845cef414a59232564947997629c45ca924c1b445ca895730654c14e1851f0fa29a4288cae223ce72b64fc3793711b22e534e5050a0a27ce30bb22e77839d054ac3dcb111f2565187b9173244988ba46628911664d44695610232453d1715656c5191f30e52c7193f42c0a728e59cb095b28c999433dc0ee1ee4b9292b627cb49591264b49a9475ccc29612ec47899a322869187ba560a72a4ef1334f41c68d9190faa7812e5d88511e21c3089313e1cccb8e30a320c9e85725652ca78c547cab93324614cb314342c48c8c93728e8b9aa0b99ee2447286f24a53c73a3e564a393f2b61ce9993724628c8592b10b38c27d1925a3cc0812ae4988fa3227cac92310e23c5c47d0f66a8591ca17648823615d730f350cad92b1064ccb09aaa688d9561229687ba165b4448e75449a8aea5214e28c9d2d4192af8a92865c4a59471e62e623664a0a45d1f0f756c3255307127cb084996a4cc3dd4f10e2345893d2464ac3dd0b0f74944147991f25a4f4a192316a494a7953464949764dc53cc797f2b62844991b2322ac9b8ef13e6a93f14645827c3e91905d98a5d54311a2c459864a4a4dc2ace3151244829350b193e5a84f95213c27ca310e13a479ce35503)))))))))
(br 97
(br 177
(br 131
(br 93
(k 9 29 0x26c29c254e70ce31c928b113627451902286bc84e816c85204a50a712ab78b98e70351a41f9260d24f8a68a6b2227d2d0c50c0aae4a93d25a29a348b12b627d550294ef2de0fc5684d0829684e90a67c6b09b14a2385a4812a20d2a6862a7a28e5292527242cad9332568f8a68b3a7a51cbc8472b647c6281e94e4e50303489e23e31c4a8ee18e1a4b70c729c38c9f09f16e20c1a4c72d451c8511f13e2550b0750db06931c5b88251c4f8be04138c4a9de117254638a720a4e8634e31952746388b4f4274504c749447c7794616a30a0b70ce40cb095753c8f9251042689498e33a8589494618a77b0227c5882593a4f4810a095d4a4c68c524a2549e90b14f58499863ab647c47d031ce29e8d8ef294a105045d30a554188ad24a718c51161ec428718b70f6214778d31cc4f87107621c498491aa13a5295e15f3544f9852f256c928ef1464cc4cd6115a1064e8438d21023bce30e32bc9cab213a13a1066394228c628a707798e4d84293e0852847706921c29c4183a9424083484d94a55482ada14a284b1324738a547cad90b256504a18810964f42d49529e10e2e8aa8e31c42bd232be05d21d0305d29c274918a73545689b0e30b64e40f93328611c5093e151354b795b2724ac7384f9c66d85289d34c20c538930ee27cef0a728c910b08d2274638d52362bc2742d13e1aa274778e70775bc9104a902245030d31aa46c9b1470961744987715a20cbe96125231c5a88e678438174e339c49894a6618c6a88b13e29418c4589307e294ef24a31cac83b9a62ce47ccf15b41439c69a2e28eaf82d4c714e38c24ca388b25a438b894a3bc21c4704727c6a87795f4142e226c2133c5ac738ef1aa4144e8b61426985c579232ac88288299e3146a89f18e21c58b3a1de10a67ab6a1857cb889b33c238a6ae646ca78999a651d0b0e748c1cea193323e95818cad92b23e55c638cf4f4ac8a39aa5cc928b540cb9)
(br 129
(k 7 31 0x5286aa7a465472a26543a89f3164f4b98c95342d49eabe16a16a5cc9d4ac4b4caae213a5c8af98714d1aa57ad219e6985792b3144f5612da31cbe83a89eabe27a4395b16a9185353d55c33c63aba15e244a88c52be2d4568d355468ca79474e43555902bd1f4f46549d13627a698c916a314a3aa62362725bc8d8c55351713d4942a24889d15a306284a797510251c3b8cb1362b4aa9254f45285d49d2fa554698cf29c6485398e1f541)
(br 156
(k 9 27 0x2bc639712d228e28e579c6c296114a50c48d6d0eaada9f85090534c274acb3a54c691c629c588b0ada32c5685d2b21b45288517e5057d0c75741c62ba50b6a3a848b4223e2fa998d355438ca98954f414232caf1a6628a98d315e1743a95513338cde95d1334149e8a994a2e2254c595b0e722c358af9a632c4cce32c41c69998524422cc71412566d871834a5254c9e9174fc7310514a2fa4141f44aa524e9232b230a488b0aa64f42c4c50af942a08c70c75542455d28c0a1615a93425a4678ad27a2fc628de96213a13a5794a2faa9862ada14a26cc7153554ac8e20e656c2c57320a5a4a08c517e1c69f871a3e36c8b95f2564f463a4a095b524e89b2c222cb894737a36cb684991f2fa51ca693d19e574578579ce4ccaba5214727499a4623e658c19250695f4828e713a554e30a520a33c3a94d342574aa8cb0ee10a62ab21c6534528d30e32d4910ac99e38c5a8c725227a5f4a5136a98f20e30fa0fa4e95e24ad59812660fa698a512554c3b81907a1847384590a25233c718ad1a4aa8458a995e4882bc9510a5647386915a47c4f89115938c7312323e638920e74cc9e86daa63024d8cb28e47cc9)
(br 183
(k 8 21 0x16a498db14f29cad8ad0a090e29ce30e717e29ca98c533c958338498e66581ce4e95346c8596b2561ce65a66099a56398b929a51c4a96e08715a2dd1b2561ec771234f439d3f0b509e33c3b9362461b63bc9d2562a24f55b18a1ce2045fa361b656d292160e22545686b18a174ac8b133c28e6793f31a4f4359791474a45f8c508717ccb11b17e33d5d039c6f4cc6d9432a256c7786dae626646d2313f24650d5f0e72fc1c44ccad33c2dcce92342c0c42b51b4a4730a39ce56c919292565c86592915f27ea995913a2e45ba3e518ce93f23e2d4a789eaaa2864d85babe0f6c189fa2e2529198e56922a98b714a24cbb8e722e51c649230cf2464e96b16723e53c928c528232a718aa99e56c5fa3615a33d2912331c1ec8b93f23e54c948cb09313a8d8cf1c639839cad88d9c62786799655451cc52d624c398e209132c6784284f38c63894ab635871871848a36279472525889189e8ef0c4c189d4acaf)
(br 192
(k 9 26 0x13d47034c4f19e5a8679461464f91f4cc51d2503d50439c718d34642b638d41252c38418a72bc2741543a87d1aa36c19ccb13e508a510b18a5a82099e04f07746ca988b1025094324a1ec46c45925274e30a35642484595712b3bc5197208146c419550ea2bc358d2428ae91b38c1d8bf13636c678ea42c2492b12a2b4529431022e4354d313a28c910c508132c7789d0c536c2144d1194b49590b32407550c94942294498cf13a1a45c8a095a2ae649232a628260c5c94d29e47cbc92957446d2531c5881d8b9147584be899a5626633d532461246a8e30cf4a428d4110653cab8c395b14f5045a8bf1de2324ad6114148c8f8488a35b44ac5091f2ae1d48285b5a429c214b920c9d0919621064e8ef14729c5050b10b0ce4895512925a9584e98a14e25a56cef16119c9497d25654d3309117225a2e4b533cd314714656c998ef23e1026599214f554142948ef1161745c90648cc71843155529e46c5c8a31b61ce958beac242c4ad291290f45cd5b2e25b54d17e57c6387792914d47c5e55f0c75ac5a5570e745c31d9d23256d4306794d4ccb095556457ca79172166992324a3565a4518cb1b634c638a7a5218e8588d93333c2bd2b1335c464891ab610245d1915b1c6bc862d333bc5f8c782953335433d1b17e28c9109157d410c78e195e9994f06e31cab86b1b634c5f95f54c73)
(k 8 24 0x56c57c69a1647c3b94f09333c31ce30aba7eb59531af2be21c5f95927a6d894a4623e5191b0cf2aa0822d434ca114a6a87116e24a5c8699de3244f91f1af38c51a5a0e228c418a196a7387191b1926583249318a16e4e88d9c61465c8519de15928ccf11b2be15a6795327a3bc4f93f244146858e31cec189e89122e5384e8b955c50c949532ce1f4678b9a2e634a78acaaa47cc288f8d3a169e89ea4626c8d98e42ae69999656428e579c6204518e712353caf99651c679792b245c5f96d2bea986797236c0de29d332be19e63ce746c29e99a9a28e1ce99a860b54cd0b17319e2fc5c9af2be5b4b39410b539d2911b1435c4ad9552e62fc859472be8f820cacb862aad78b92e6928a0933252698a08afa364a45c95329e47d870c58bf1a6a095530e48c9496d2862328f95f1022b6584a30af39c39cb94f457c5792912947c9298eae92b))))))
(br 139
(k 8 25 0x2ae46442cbf246684af9731aa54c2b653c639612a69295d51c40cb1036a16a58b3a662eaa693f1474e44654314339c52cb30e731494818eab8bb356204b7a062e4a994f2b651c9f85593350c314a1a964a4728a194f28e4a49fa162dc2faa18c291916a50d4d24a266ae9932de16e9f9472722ccc38bf2e6176275033cc62cf31aa2d49296f0d6559332322b42e899aa64a43cd4716956c4e53f1262dca78c719e57a3e1ce286a58d337664c3d8af2a648c8c88f93f2a6534aa8ad13656c9c8d34cc638b723651c83062a8e05350cbb04cc9d2ed1f29e52c4e52525a29e6a89b15d296ad853a821165a4af0a6b163149c97d31a33c5c96134e286a09932ac4cd6f0b748cef)
(br 133
(k 8 23 0x13f32c628d311620cdb8a190a6794b09d1465f8b724646c99865b025cc0de56cc724a57c798d319653d470a34acae8a397640c156644f32b674c3ccb51e6558872ce2fcae94727c2fccb1355bc51ca68cb2ae40c5a9aa29a4f5291032aea78c791b17327cb78bf50c3cc3cd472dc55c51a5616e40c8b11b52c2dcab85b96a27ce30a18a32d665d6f28e16e658852d222ca58c514e9f83f2e45a95b2ba5648d8a3a6a2b4b695104129c4d4ab1755345d4b710352c51856a864a49f98e0e346c9f9061461565394f27a2362acb11932544d455a06156368d518a15a5c8818a715f31c5194b1c64e84e8a318e458830d51564b4af94b28613e639771465d93f33d1f)
(br 129
(k 8 31 0x3ba8e21c2ed5f3a629ec585b0638ee2bc5cb0e18b2d59b0c75cc3989e8ad2ac236a3ab616a2a69e9571ac2bc4f4c76444b44f4c752c4f4b688714d55c9f13d1925986289d2965f4af8558c75cc56a720e21dc4f97d14a22cb593d32e13aab8b915a52cbf04eafa2b6aa9952a2464b59791725bca98c1a96ac821d470b14e4528c527a658ad8a696f53c568bf33255cbe93917331c6589c956314a70c512d54cbea4a4142d42a65a95a4e44f96b0a753c29d4709d4f41acd506b2ec29c598b5076558665475cc2fc1fcd5179122678933161b49c85d93e0da2d8b7ae629c55cab0af61c0ea57881172208ee0bb2e455cad2b62cc274cf17529c61c9310e2bc1dd1b31c29ca39969aa3e26c73818e9e9a739d2311b17551d410c58be9762746554f31e5dcd3a9a17e59ca795746c46d41172584ad8d32de48d2b)
(br 105
(k 4 13 0x3bcaf9612a62bc9495d1564f49fa6648c5b8a1)
(br 141
(k 9 34 0xaf12d15e2eccf1422dcb395f51c14d14a5c4c1b0a33cbc9772aa5b4ada5a5f44a543156414af95302e9c62ce3cc7314631cc3a6a1c650d9118132c4d471aba16e25aa3a4a1352fd6f0e30a69c65ba662a251cc894e8f82fd472865acaf96d2c24149294f30254d1916725250c9a94f52c918ab97918a6545287d16e5b4af955232285410bf1332dd2b0314c5961142a6a665b4bc857aa22327188ca8e28ec988caba28eb78534a992d3162d55f2f65acd19872ee60cc995d2f25bcb3aaa17e9a86399e176dd946398a73065dcb5aaa26ace98b2f25b45354312d27457d930772140fe399c6266cf98715f4a4638db92b18a57c1d8a9b265a859d332a62749494325653450d6d18ea88508711721d4ce8a53524a4bc85d9c6274b69435bc0f628c538ab14a274b3a6a50c958c92fc50d5d06154d2be41457d534acaa8aa94d4b4df9872d6286bc95d52c54cae94d4642aa52d5330a5c4b49792da314ba98712b50c6dca598116e1c44ccc915616a508c5252a68a998e142c98a1ade2a6ae8a995529a274639692a22dd056440772ec5d2964a4e98852ba2fd470a30912d4718afa5620ccb47c918a18a8a566749488caf2554678a1a8e5bd4139c51cc69832a208750c5f0ee6a45095733a266aa86f2f25b4b08ad1662fc4cce329e15e928aa9332dc57cae96d1665e49694f15a28c52a525bcdb)
(k 9 35 0xb957ca798b1aa9594133a4d4ac95d4cc26695ade26ca5895a7e2acbc961067266ad9673bca995110e2fc9492519e18f36e2cc678ef4ccb38ad17e27c4e8b71aa2ba5645595113e2a64e80e23ba665799338cb68798a8a6a5ac6a96d2f254c5f99313aab83b9534945bd3f18527e38c871794a43cd5b29e0b5b022ad3314611cb395b29e5c4ce8872da5a4949534ac4ad4b0e30bb09e21c598bf1464fca595d39c4f8cf0f322c56879aae53d4347c33c3cce332c918b395319f1dd532b26dc968af2ae2b24f8b51aa2b2778870f30e31e6998871de4146a96e25ac0a3e266598b594e26cad859cc09e6574b08c513e4f44d95b51c0beab227d1f4cd431432fc928a99674ac0ef4f4968b920a354bd8b516e69c47d672b2314bb30656cc397714314656c79b6e51c5fa9a0e33cd410a095360454d5d48c176ae86a9dea7814e9e8ef2ecac99d0bb51c2ed8b0fa3145989e97e56ca194f1362ac9294164c2a651d1f52c156579331466585b871b2632c7294315e4cc73a7e8c88281cd6b2964b48328e4a44144115e57c518a515656c918a72821ca9e93924a638354918829c6778cb17e24c48ca71624949e94325251cdb)))))))
(br 167
(br 131
(br 93
(k 9 36 0x69ca095530616cc585051b57d0325266cb6bae584778c732615b206d3ade20c2de919ce08f46c489a65ecab89ea3e28ea68a39932ba274bd9832de45d250e738c5053926a14146d0b15f5cc236a39612f65e4b78e327a494ab89eab61422544891e048a3657ca6917504ad8b7a7ab685bc6296d24a81ae62e638d1f0d31a75bc7197b2ae354c6a5229a48d351410db46cb7a164e5ab16f18e19c4f88703b4f4eb84faf655c4890b50c1aa40ab204b58d27a0ea638d3aea3492930a1266283a8c5174505250db214a108a252534a09252ea184a8885a7a408c294d2ea4949d04a9423882d4c28af136cd87115a40cc69392ea5556d0812deac8969aa2b22d4b15a408175c738ad2063245896f11e294772b22e2719834cc48cb79771b631c58899a86246b598f13355cbd989306133102aa9691555acab8db232a68a696b25255d1b08f18d535031731ce2dccd93347c40d5f13d45c4a49992342c4f5250cda4662c8d8db1b1206c68d318d2da9498314d55c8b92511b42d4102de3a94d1734a4a10e2294ba8af27a3482107614d2849d0cd90b50c532be33a9288708f24457cb116f40d351430a513a9995f10a48c6a8691711264886998a504a8848a1631cb4ab21225849e88f1b635447cc7236246858b8959322a8992ca86a840ada56457857dcb15a4889b25212a5556f18e6782b6a68534b4a882c8d51a66558d18a294535751ce5c4b0899aba5b44cd190d514a34d5911923e24c96a4a4f44b421c2b52d51c6799107e8189489ea06af860d472f65644b52945c1aaa394d3665b4ab9712ba56499858a3216aba86a9922de9ea8607e2c4ac89f15945c0b48748c24cad961302674c89510e714c8191f14729a50cc89292a296894a4633d351572362149e91f28657c9196f42cb9)
(br 105
(k 8 26 0x999532b651c3c845a66509532b65444a8a51332449327a4fc5ec6a95e15e15ea3a3628e588cf1332d24f49d11b2864fc730af13a244a18c519e4fdc90c52664f539009e5095b35657c4899f19ec0a8e4f4a8b2627a33a9c87331624451d712a216a6a89caaa13a5391b40c2364b84cc9a9512d648d95554b488599e56c4cc9aaba286c98a0a064e49e89d55c534bc9692ae1aa4146454d60430a9c8d52aeb893d32a2e6b6a522a216a99823c9727a24c348a116e33c19c9115e133162c087d16e544b551c24425c8327429c40cb114ac68733629686049ea722bcb590324646cbc95131c09e3bc4e89118e4fcab90319e4143999324cb9)
(br 99
(k 7 21 0x53a7e26cb595714a4f4969030529928f8b893f27247cc693e45c4f4648770c254c9a95b48c2d49eaaa04b48cac834a8654c5791922e1dc8f9030e25685ac9fa3e50494a360fa27c5691b20647c8295b5e42523c89a94ea885689eada678719510ad4f45292920415ab89252a65349a95b1c6324325052e44e448cc90fa5e45c91f18123ea1894a365444e4a19c622c4a471a0a09b4e4cf10327c9d)
(br 90
(k 8 29 0x2f91b13e184a896933655c4a9c633c8193f07513642c1a8cb42cad8b70ce3bc4594247c2c8830755441b68590e1c64f839a2e33c4a9266c4228509532362142296d2b40ad2444a8cf38c498b72062948f048d3329a35492aba2662daa8895554c99030c24d47901e8ea2066790207511e22c409032361e5553144e814262a662741c6ada7e57c8b91f4e457460d852e26549691b045a72b6979102948a6853473a6650c8ba7242c8d95f2464b44cc4984595e25c4d96105509e5084d4911844a8658af11725c968a120c38ca9a72aa89ca06464b108193e244b9069050aa62c84786aa66315ab2be464a88b7ad25844ccb908b5dc33d5b0af2f692899a4642c2de488af8f625d1b12d36c04f4cc628ea5445c8cf18148c8b94d2d257d5d1694e41d446d3325a2e4a512d12d22cb9a862de574b085cad257cb99834a433c33da918a42c9491950547)
(k 9 24 0x12ea393d2b61c440c7323e1f4354a70cb18a5288d92625445899a7212319d291952d22543a8c90ee4f89c9060c929c2395905a1c4ad1471333549c96b3bc1e42b5031263bc5093924411c1d57b31647862cb12a640cc19512ba4fcb796b14e07522cc519216ce70b7a7a4d4db8b13024e49f856a662e2332c0865ade2c4db9392825b5531532662828d87d122d583a89f1265bc3488d922ca9c615a1624a82c51b2441bcd50793142383c8b61167399e1b62bc2851b0a11032de544750fa3c83eb2621654d331032d2ac819ca71624084a8b124c30a8191b244284339160792bc6288b1b664c4a8553024285796914a4fca98254b122c4cd5b1b6282818b0abe9c8529352325a4ac92929a21492834a665c8718b09054cc6d9232d642c5c8970db46c4cd1920c36cb7081a8e4f833d8516f5d42843cb1a4a48d867aa25a49e85a4c093551c9f850b1a2d2829331192d2ac88108a3483aada20a51cb9185214ad052a5a19e2b419c489ce999190a63bc4648d95e236b58c5aae2722bd5b09126c4cd0b0b712e6d85c93e1b61b69ca7ecd87385884f40c439052a657c8b9692822729e8ada4655c8f82bd035ac51cdb27e12ea18a08b92d28d90b3249d)))))
(br 129
(k 9 34 0x315532a651c6a84798a2b63f85f0bb1dd170ce27c54cad04b17661cb385b62d3d14733ca595714714e39cac993296aa8b30c4ab6294a69592ae1bcb98e72962aa5aade0bb2da39c6999124a52c598c52aa9ea7211e6d9512c24d452cb898b2a656c33c57a7a1044f8a995a15a8c8db1570ee48c3d9765cc4b5474cc04f6ec7b1471ce4793629609eaea8b9cb24a62cbb2ae17652c5d54756c7384799e2cc51d3915e17629cdb2a24d4c713d5ac2949196b0ce5bca881cf4f45791e8b9512deb897e20a282929551b62949189b18a25aa3a360a74cca399217227451d334ac2be8d8bf2ce52cab93d11b5acae9512b248cb093329a4d46a94725685848d3d13d3543094b17e5848d83c88722e5ac5395526a19c9e99e27c648812164accb0c512612254451cb10fe2852d07762cb982bd4727451c8114764c54d352de07146cbf0bf2e414c9f1472165c4c691e3529293313555c5654b09714742cab94b4f4326c594b2ae28e5aa2e2d62b62754718a2e45293326a4948295927a5cc5f91721627ca701d8d527a4d4af0af27425cb915f31656c9a91e0a64f96f0b612eb984ac9755c6143796f29c1ec6495b2b251d172ec176af86f2ae70c5f89730e52c95a720f22b45ad550b225a26aaa9760852ec50a7a17692850ae22b657cc916b2b25449ab1614e23c9f18b2be9c85acaaab24f54b07b27262c3889f12629c9e8472bcc70679aa2d42d95722e19e4f8c90c242c2bc7f10252c5f8af92d46cb78a732d1f)
(k 9 39 0x51c51c568b5a7e52c40a3e23c9994105351b47cabb1e2949a846c9995726a2b43fa3e5bca38a515e2e4e51924e44f88d9b71023245c94b14a27c9ca561dc538c793629a5d873ab25cc2aaa39715343987f27e6dcae96f1774cd1f30661cbd973296294ac93926a504af89b2a622cb713f147286294af95926a4fc959b747c51d7b0394b58ad1ce5bce316a5dc67a3e584af94114a5649ab0227e3c95d2e654c4d8a0a964e46497e064cb6a368f8a730654c739c6574b795729624c46cb72d6324529732b24d49c93f32c28e47ca595738cac871a664e4b093f2a64d4c195f25692852c94a3e8b8302a9a3e8c80ea99aea2e45f94b2da5e4c295525a4d4a193f28e1fc6a96f2be4a48291b48c4a4a198b2ae63cbb9251475042ae8f993282b5894a962bcc195f2e654cac85ca465bc9a823e829c666cb889f2de9f93914a32447d17232638a392929a4d4599791425749c8bb266ad8236658af16e2149c9334fc5095b18a2ec9294709492d19254c57a3616a8c87713660cb795b31cdb0136a595750c5f88f1431ec3c92d2a25d4d584eb3e1369f8a5a3e254a99472ba61c458b71965bc998e315e7396b2b62446da7a14269824d4319e59c539a713612648c7b30e5bc2bcb70d355c24aa19765ac5bd051b61052bd3310539c22ce30b7a52534b4891246504a58d328655c5a95128e4b45da562564653f0e331cef02ae92a86678bb2be5aca692926a294918b727e24c33c658771262dc9fa7a1c65f81fc564a596b25c948a54fc5395731a4f438c9e9a733262c52838d3d20a948948fe7284595a2d64a4528b746c565250a5a4a5ad812ba05355cdb91b2ec4a55f1572aa12edb98b2b6574568bb4d51f18705b95947c9eaae2ed731351969983093d32433c55d3d34c5349e85da522949193531a504998c92840b532d1f4ac4cc196929232668da8e36d0b)))
(br 131
(br 93
(k 8 27 0x1175041aad28bcaea61440d552baa384e98a15eb68a3a4a5844d51f10b2be51cb895b1de28c6795128219e69a861aa38c5c95711f4d54d151534718e642cb095b2821262c424c5c8e650c4d99e18a538b715b1564784588f0913bd730ef66c818de94d2d6ab89703a99e214670738e647cc915134c555470d50b9414969252825544a82e44ba5ab79610b938c458ba12d1cc1cc751a65444e9022de25aa394d0a3a5a7784ea862eea8853a0611e5cc850b12dc4baf61224b4719510e32ac5c8970c941440c4f07707c2e48b1460ab2e4cf27c40c51c8f48c08191e48c6982512e2dc5283238c3d83111624c4e96232e488ad13e314244d52bd330ab2467046d94313a2947187109d244518c51a631d39)
(k 9 28 0x1ce65447ccf09d09d2b4538b711e314b0832ce74e43a89f16f3bc27455a5a156648a9aba1565c94611e4b8c5995172aba662aeb585c9725bc559611922c29c99514757ca31aa55c92848939192a989ca6a16f5c464a461aa5849c865a8e4f83551f18a5f896862a724949a8b91aa67864896a8e8b8999475043155540c32c99828d3311673851a3e27c4cd6b27255d3f15b04599e9999538c554a994126a0b29f98317156c22d1f13f654a68cf22e2aa0e29c89f2ba244d09512f26540ea398244cf4e44b9192c454ca5153324654a98911ec24433c79354544a31530ad9226789f32a4ea661332469c91727e2446a88514a27cae865992558584244c92a64646a9234ccbc8b8aa224aa08a6a5a12d56ca08cb2f2a38658ab27c324b68a72f21ec55891555032bc28c4b96117222c499471c645c8f9232e655c28cdb42c1c651c9727e26633ca30ab5c4aa8678e747c59d5d50c69c2a6c68e62864f99314348c13a2b4558770e685aae544bc88295514a4946794d5c4544b8a0611f286ad8772de54c8b9231362ad3931c24c9684b95e0c44b50324615542ca18c51cc2bc968b8a06588678c7953136555332be28e8193f18a18a398c74e4d3))
(br 145
(k 6 22 0x39d3f0f626c6d95f464b98aea6645c50cc711932c4655b1761dea58d31332be818ada7227e859350e75549696f)
(br 143
(k 9 32 0x1851764b413a7198d14656c778a72a25cc3b8b714317d59c4889d30ebc833d4325cb384b8bb544f31af6343ccb73362a2b983bab613e59ca715731677a3206a9e62385d324d494d4cc5e56f0f30c528d550ad9e62144f82e9c61e6458cdb7a2d53f0c2a6650cb69790b5977544c6981151574b393f2be27ea994d464588b3a5a31427e39a6a554174c930e2d4e70b5162314a693f0f3324b795526a6581e4e3061c9f38ca9a32554518c9196a58b98e351c0b962c50d7d29a5bc1cebc99754cb98a98ab13e33caf4cc299471974fc464cb15d2fd170122d3aa69995f2ae0ad55c0e24e95538d431331745e4a31962d441471a964b4589474943162ec711621dc999c12de9c8a589fa0a4b49c91731c386a58ad14310a314c594b16f18a50ca587109f16ab897910a2b425c91316634639c62aa3cca58ee31a52c8b4fcc28a58cf49419e4fcaa9672f2798910ee2b4ad95d1629a8c912d18b4fd4704b95511e7198d1aa1e44189130a22c3a87712a314588a514e0c508b08614c9692e544b530a2cc588a733c648ba19e204628b132c32cb787724a614639461674d4a38c72965da161892ea2e4c1a6a6744e55518b3063154d18b52c1dcaf96f5b41ed250e194b62c0f6afad64b89c94e2968b831d3913952da714b2d6176ada322321629cace2a24e4544772de52cb897923269d5705193a2ae57cb38af34a2d4148c91aa32cbf18e554c68415f42e6cb9512f260cad96d23226a638c919655cd396731a45cb8aa615e2ce2ce48a3227cad8a724a6a455c5cae62a29a89aaaa2aea585d8489568b855a9a2ae65858a72998ba9552a6714cb95d2f22fac28c551d03)
(k 8 23 0x584b98ab2968b8bf06590342c504d330a28e5f9052c24e4a994326a36c73859d034cc4ccef494176818cb14634c579052c25349a93926636d5b2a22824b4505032c2544a68274f3176beabe176728a339d431364b4585030e72cc39cb70a734cad8739172c2778b0973286a58a3857a2ea9a6614333cd50a1a8e5f8c71b68c819e286778d515a2d44f8cb15e2fa39d4724a4b5333ccad9552de2e2638bf38c42c8b82a2718c516245d4332c7788bb926a4cd8c931a22edb94b28e554b793925a2bd3f))))))
(br 92
(br 172
(br 129
(br 155
(k 6 17 0x4bcaf18a559232be4f8d31620a52d54710553c18a4f84f9ce57d2514745c5388f90514a4955b1511162ac6995b2aac5856d1f16653cc90e323e998a385392531625c5888b2ba45c64a3e4ccf3)
(br 131
(k 7 22 0x19ea78f69a89114a2c445cbb0a728c4383397e2ac45a3e19e7388face14b33ce30b1a5e22cc59a62964d48f171185214ad88b50c2ed2312f51c33c719aa07d19e2ac428d511656d9d09a628116578a90a62d651c8c9ce678ae98a61c60d7324652c5289b0bb25c2966793a1ce228628c919e558558fa18a2ed170e328d33)
(k 9 30 0x34d2f16324420883216584ab8c52ce554458c92be2bc8b83142968c99e22c858ab0beb0a575173322bd71336554978d526a26d3314f5bc4d5531433cc2d49a88520a314ab8a52ce57c6496f22e6392d04cd4333ca587395625e5c46797e22c9685f95e0e750d670a72865c4cb8c91362bc9696731c33c7386797652ccb97f2d62fc63a9e14f554ab8c917658c10c4eae259c31d7325a15252d0542c14338c41a5e25e4b50b1924384bc912ae2fa7396f57c12f53d0b28631cd30428e727459d992c65fcb089aade5cc458d32a62bcf3042ccf17626c698e32e2a7b0618b06d29657c3d92d14b33c5d93a55cc18a1af22cc628b12de584a9a16216a78d345d251831ce5f4c287d2c63cc488d318e5b47196763450c13a9288f2aa2ec3595f10e67ccf2ce2bc9a9731e634c71ab62660631569994b39c9a92d54453c2865d9cb2c66ac7186794f5ed191a631c9790b29656d4701ed1727c5793514b15d2ed4f2b61dca995113512d17945ca912e20c27cc51352bc24d8d097274a88d4849a9e5399e29e228b109135418b33c8ba9e25ea595114f50c5f9922f614a16abca5a45cbea8e1554d4a59432de5f4b306b09f20c858af28e1cc448418f619c3b8b31f44bc4183e93e2165384f98a34aa395126a60c82ae619227ca30b52ac49414ea195d2a255457cbb1632d45197e2bab68af08117e678b996617e8b9a928e7986a4648b114a4486510e53c3b86795e5e4a596d1665f4c6829e57c58a8663427d7d2962d4cf3525b49d0a75cc224c52a2332968a328e45822d4f33655ca19512be5e45594b0653548b9532de5f4cba66674a789125a998c53522acd69a532a5b4ae9c9342634a5963162544b788528e2946a8c717e8c83384f99e4cc6284f94611422cbb16d2bc1f44590e10e6a857ace07b25c3b86790a28c6a96a26a59d2d0a78978fa2ec9f1462bca888731c2d41f52f51ce347c53d23)))
(br 133
(k 9 25 0x8b9261734bce30b8a5e838b99a620eb687baaa59cb095b07b98b29610e7199913a654c18c9494a99512da2ad2d0e31eea78a1a9a06311e324b3a0e2ecaa9532c25bcaf89f22e50c62ca68d52de54d2d4cc54ca89672c253ca69552862b44f8c91072a222cc73069a829c7b98f14626c439c916e10aad9b715245c31d430d353d072de2fca58b52aa9f91750cf7342428c51665bcb09531a652c5887726a4bc4d8102429764d452ca784713620c772ce4bd072da5545f95b1252867193f33c1a63dca99672a222c5995b16e35464ae679827c22cbb29a21cc72aa51ca789116220c598ab1aa32417e2c65d94b50c4bc5689138c10a4e8ad20c58c5d956354598458e330e9a820ce315a3545da5a22e2244fd4337631c559071c62b4a7aa6678838d51fc55ca9867a7e2dc498b318a5bc4f87f17e41ca392f1bc38c5a94610617632451935162354a88bf29a21cbd86f28e53c41a0e2ac4504f85aa9a414e32a62945885a9aa2ac598c91f45cc5192529e554a38b11223545b8831562cc31c8b29c50cbb95731a5b4aa97d30e5bc398b31c62dc22c294bf2c656c558c94fc494a309d17e2c54d0b527ea382fd3f0ee544d53cd1f)
(br 131
(k 9 32 0x33ca3a4a355790ca25c918ab2a22947284514e9994d18a266b9899ace5d87d0a92dc5f9350519de5ad3727e147296ab93f0de29cad96b136a1899aa626608f2ec678b74b47b83e9620ee4182c87d2442ed670bb17917696a46302629532ba50c27e4949792e54c478b993352c52d230de1165384e99e0be5dcc697f10621ca894f25e5f49a93713358d5d0bb3dc17ea5ab631622c5b8cf3323544088915629c20c7d4b44d92617629c4d8a313a314a98831ca19e3b8b612233c628bb12f50c8b8e616e2ac6a8912a20ab2ec5314e45c3e95b07d3149f9350bb394158730bb48caf34c33c33cab12e54c518b726e4fca5891a5a42802e8f6628b12465f4468628b229482a6621c9a8ba93524a59ccf25a5d8ab08b829a8610c578e52a24d4969762dc5588e14724a5b4b594f28627c3d98a4b49a82999e4dc5b95114629c930a898a61cb18cf25a2dc51a962a24d93f2a61bc3e88f17e7384b4bb031a467b94d22e33cc703297933ca596f08a2946a9251253151f0930979a64fce50728ab314af0af3542ad8b05498a52c2bcab14629c3493e093395430a3916678579430d51f41f54d05921c4d82a9561948284d10a488588498fa48c4d8d51564185795a13e48c9b8cf27e2b42dcb595e26cc703554729a56c5894f2469992f2865d8a795d2e61563eace1a60d319e2b52509f39434d351160fa5889b5e42c4bb18b4646a86aace0fa5594d2da96822ccf28e4fc52cb70af2aca98459220fa6a8ad26a24a5da3e2d62ec4e92515e4d44d8831221bc518a739ce3)
(br 139
(k 8 31 0xa387385c57d2aab1976a19ab30e394bc85dace5cca98ab1533dc579230b34dca389b4cc0bb4ccef1ca1ccaa93724669899ab61a623e73a964fc2145da5a19248ca396e12f34cbf0ae8ef50c5f42ac69a869993712f16a15a9986528e8f869b4a2fa2fa39c9d3425cc2694d2aa5e4588f739416a8f88b2c226c69a7e798c70534bb16a51cb092d2aa2ac6a49b9555e42a8851623147b8a19a62bc4da664fccf0d327ea7817e8f973166a18d329e55c1a65f4a38a92ba2044695710e60c429792b662c588b350ca79ee31c678c515e4b525)
(br 140
(k 9 32 0x18a18a5d84dd1f28e394539c615e6a8ad9de1374cd5f0c528cb681f4e732438cbf0e32f64381c699a6e3942ed232ac4cc5a8a51ca704428c92a629c9b9611aa1aabe8bf30a55d43082aba3bc38ccf1ca53cc297352c314428e713a61c538af53448c458cf05d93e2743488910a5a8ef31c2445fc9f2da52cc794716e2b46488f97e4bc728a598e56c4d8e729e9f8918bf16e534418cf34c928918a705faba2869297330e38c2d4cf1aa34cab98d2b6978aba965ac6142a6829930d62dc4f96f3248f94326e2dc4d88b3022149189f5f4548970691c49d34a1462e8649437245a83494a392ca8578a51caa88c98853546548299d2eac68a18a99766994b0e75753312526638c6981899e544a694b11648cab91f2c4f30e317e31c9b86515a324a78d31aa51c1358d34a214738e524a2c52d06393634c5582ace3125156634be8850ab5742148b1a6798739361a69695b05592257a6e1572ccb88ad1ca51c7985999e19e4d89695734c6055b0a31e6548854cc47ca18f35342446491f1ce534b596f15a51c9ba9e12519e5b4ad96b4bc738d329e4b4bb11f32a4bc968e729e9f841462aba4bc5756d2ea56c5b4baade50c574e71432ec18a60d5d2a24284dcc75f45f53f48cf7)
(k 8 28 0x24c54c2a55712e51c4d8bc95e2cc2fc9a8e3274a5a6e2466395b0d515b31c6494b53c2b69ba4a09d1ca51c4d89129e3bc59a6e224e7053a6608b16e5ecbf96f32e51c5793f3cc418bf11e5b4b396129e494558a755ccf0639c63cd8d1331ce5d89a96328627c5b8cf0f714650c3dc9a8852ae5d9e60ab1f42fc895743dd5b0e309426e449432da5747b9923544d4c71433bc54d8d08b1e626850c20d79494aa84d31a3bc57a8e534a58cea7e274ad2eca597733c4695324a1fc22caf08138c31e718f30fe65cb387727c5544514a1c6559731aa1f45187996e1e67b8e74cc2667187199e31cb3055ce333c7b8c719256ca3a9e09d19e9b8998f719e2ac428a350c2ccef10e2bc6a98d29a53ca38c727e17e7394e8f852c9b8ab2d67186b2b622c1ce5aca795338ca39ee23c3dc9b14e246a184599e13e1569195b2d629c9f9de13e3dc4e8a92cc274c9044a66204778c714a48cbb314116798af2465ccd3))))))
(br 129
(br 103
(k 9 24 0x4f4d318a2f2969995acba89eada5dc6482d68fa2e21c56847c7b5c4225252eeaa892abe25eae8aea0a14e71897a3625aad896ade58446d5111f192274568870a650c5a96f1c622c5f89292f25a2fc6a8579164147192623c22cb0969192414bcb1e56d5318b07b54ca58a9b2a2d4c7864a0a29d330a58aaa2eb594314322cb68b513a584a893310e8582e99135a54c4f4873025b4ae9612a24ccaf8dc86110e5448588935a5752f0a724a4cd050c50ba414d689ea2e5b4b495d2c25458f0ad2c48109e9aa5544497518a28616f29cb58ba1a6dc8f6584a895d0c257c2ea20a6621c34e969612ba5a85d91615e588968dcaaa2c4c3a5e14e15b4b4ae96a22d1b11f415471751162be4cd3d21627aa595b1556a4c085393315eae86116a04742ca995b2d66e44e95f30a5d525143584286baa5e54423c56c5dabe39c9995331661cae9912968389295532256c57951166648cc82285a8f6449bb36a1162a8b318e0c96655b13338cc38d520a0665754b5472be4f4c88bf69c6052516362c55d0b47d35)
(k 9 40 0x19945d3d16a27a929a62b4ca85382c94a55d3d2ba654d391b13d31c428b52b68b85f23e5bc26c50cc70bea99732ec489612a255451cc929614b21d350a70d32f6a3a6e15f31c8f0bb0628ba8b8afa6a584b787311724ca885b10e4dc4d93e1761ecb998307614c3b84194e54c2ecc91a610e8d89b26e08731d471512c52f25609a90e8f91b2f25445396f07e56c12531c71236584aaa2e4dc4592b09b92f1c4b12fc11731cc5a7a52c2952f2be4dc488ad2aa28e2ec9f0bb4d429cc907e1764386397e4ad230a388745cd5062a0e45c4d8c715a2d45392b2362aa5d88b19213e8f95e04e89f47cc5a5e56c918891aa5845891926e18e4d96f11650c95a0a0c947c13d2ec4198e23c4ea2e4149b89115e4ac4f8b12cc9989b84f9071362d4a5a5e10e0fa6989f1362d5471021ec9a84f84590e5d84f96609321cb38972fc538a194726e1f44392531ce30bb05d03f26650c9292f2ecc516217621ce30874d4152bd89d26a62c8b8b12868285ad3d2fc51c51d0526669cca82d2be48c1f8b111a2949296d10e4b52b11717ea58910af031a0e17c4b4a72ec9b89b2d652c598bf18e45c4399214e2fc2bc638a53155139c4d4978d52a251c9988f2c23250b))
(br 133
(k 8 28 0x41c2c24d4294bb1232a2a3a0e1cca5892a5e25e959a62964296f1520baa664d5072d25bca595516638c979aa0bb41d4313e1554d4c18e32864bccf0d310a554958f74fc4a4494cf45c2de7b99219e0fe6989f07ba2e392b997638c5a48bbb6176af9230d352d3d1551aa46c4f88b246414b79352ea4bcbf0971064b84b5c4bf13e5bd6b0cf20427c7730e21c2a4a71622cc27cb70bf24c728598cf31433d9d09e94b20a655694942e2a595f30e29d0714a27a27a5d99219e9a85ba5651c38c5d9250de0dc538bf30e24c2d84f1ca9795b09d1fd1f)
(br 113
(k 9 27 0x4f92b03898a5bc9295e1524583d094a5626cf70b21ee22c9189b20c1ee9592f2b61ec53935296ab82293a2b44884b8a916e27c51c8b0a948cad87b2fc25e51d1f3944aca589715e6982c68f96e3bc5789b14e4947b95331c266ab848a96604c78a708b27c4d94726e56ccf0b392b27e534bf12f29c408b30c64dc15ea392f0b72844d8d31526285391615e274698b32ee2844b8de17e7784dcb748c51d4307d21448cbb16a32a15d60495a0a5acb89510c6176a697327e1472bc5d8b316e4fc5493347c4ac5488b14e4cc9f95125a948579de1eea18b98f648cd5083296584a894d07a5541593f2ee48cad84115a5d4628ef31c2dac792f15e55c266a692f2524fc598c747c2b4499de314cf1550c519ec08a907a664428610d256c4489d2c292a3625e54c4b9ca26cd31161ec33ae64dc508872b64bcae92d14ea38a5a3e18a948a908b27c4884f9761622dcb78a71522ed230a12d45cc3d96f12e57434d470d247ca98a9106245050911764683e90a2460de22c284a727c284811231a44284889b10627c9f86325e52c9316314e3d88d8968a134c5d93513e52c8717308b2bd5309f1268f84b8a92dcd50af1aaab8ad135096a965745755b4bc9e8829294dc5693f14b47c4b8a715e50c8d89b1162965d8c1aa613ea695731c2a41a43f93535e61c9796713620cada5a0af47d0518e11a4949993520a568c513e13e314164af1364bd3713552ccf41c0f72dc5f8a71812bc3dc912de57483a0a52c4293509733c5a8c70c726c918439292ece7)
(br 105
(k 8 29 0x671730934b50726e56c9f9330974bc5745b0b196228e498f61ca918728e62466048ba9613751c5b52d18e234a894b46c2da9692212e3149995e55445d174bcb589b41c9e8968fe1dc2f94b11a4b9190de54c2b68395321c5389995e15e918b311e2fcbb09794b08d8bb4a463c3e90e5ac9f8af0c61769794b24c51d5f0a145c51cc08af48c5ccc541caa8bf3543543dd8129621c8d9552461ca4ba0a04a4616044ccbb15e31c9f93729654c50d1b17945d2d12e14e33971166554cf1171222ec9e93f12e17691937123394a5891a6a19eaa92f55c29628e8d8969162bc3da0e19c6052316655caa96e25a958ae86299e26c2851710e13322e1bcb58c52ecb98d50b1244bd98726e26c932aa2ae8285993728ead86aa320914b5231294ac14a4a48ba5e314aa88729a3545accf25648d1b1472bcef)
(k 9 29 0x2bca199e2c4544c946c8293d1362bc4e8a716a4dca188d9224948b84bc9995f1424f4589222bcef25259867a0e4d4528338214439ee2d4528a928652c3d91715e24c679666288c93e14d24a7b95d27a3bc4d8cf10e12e2949a87b1363bc428a9122828b522e73812b18a5b96657c9e8913dc948cf2ba2a4b593528e2d42ccaf13e4fca590722e418778b319e27cd509595e1162c4499929187b9732fc25a3242cca53dc9e827a8e2ae678a912e1cc3d96f2960679668d9de27c7398e13311b5345288741cb59712ba54c3dd692be20e20ea69712ba1ce9796b2a6a196d10731c19e0de5aa5e18aa696b13e236a38e546433d6129608739d23039d4d4cc7b88d90e23448ca52a630a27cb496d4bc5894b1ca948529232fc3144bcb515f2945796b28e18a739611332d651d290a528e8c8599735b45349f12f52cef067a5e2c5550aea0e3dd2502ccef12623c638832468d90718a5c4ae894a86584aa9830f75bc3bcaf232236a38e72a647d1709d22e4b4314af1ca1169489715a51caa8bf2e64948f94d2ae3bc7ba7a2a646c5a8a51422ccb098d2de56c1ce7b98a51c5c52511b4b4d394b2be1ec998ef11f27cc1923252958578a12ae4a48f94d2e622c5388709e31d3501dd2f28633c418c912f2945f89b12f4acb38b346c5391718a0a19ee8da8e4d49994b27a4644f923354bb))))))
(br 129
(br 113
(k 8 28 0xa988d1225b4ca9591535ac2597727a59c598bb1164e4b98bf47c928d314e504998214106bf8c191a12ca093e11b3149351c25a659732fe56449a6a5b4315770b8a8e60c8dad66545da0e26e47cbb973166282b58b529a60c2e85452b23e2354714727c2c4bb26a564c58a72a64cc9289b93617683a5e18332c9298e063afe1cc4595b35e2c53723621c2b4488b116a6585f9aa11c4b96b2e25344793317611e929b625e4dc10551c43ad223461d834ac63860d3736c47895a66738bb861ccb066a38932b646c61c9711f49441ca991f2ee56ca3a6620e2598308e0e2254d316611f5ac4b8a930650453ace2666d8b59ce4bccf)
(k 9 32 0xc91aa4f4a998313d47d4711b2c452a8e5644dd7929a14aa082ba324949c87f0b14f43a8658208c911f20e1d4b19226a8ad162284929612ec0a71624b457236534b588351c34d070fe464928751f5170b51aa4e819546c873065accb08e47d510d523e5985449e99647cbf17916a29c3e9260d509b93d51cb8996564919552c61474dcc924a27a599950ea47d1713a27a5d89317e628564cb1263981968b90718a2462a9191174dc3147f0f21f43a9aa49451cb11262d44e93e0d50b34dd7b24a97891a660bb20c2b44889f162097354418b518a4e458a2e162438571926584996611f18a37853176114671912be14c64482919354a098b274bf832c8330e1552445489d18a6a8bb316838999074bc51c3494d2b24142a5552be5aca898312e4d5611591052752503d89d23237899966b782a4648ad13a2c45a848a32a392f16645c9296d18a63c498325195051b08da0e4e46295127a2c43992f24a69851d1b1a632c9c9612664f49a95930e20ca733c23e1aa20a355390a92ec3c80b29ba8e5c49291f2c4aaa2e6592f0a541c4993315a478588a3a5e27a554cf36c674598c50e628e9b98b2c256c2368f9964cd2b095a8e17e51c4acc90db5453722e4cc0de1f49d2cc4186ed370ec3149287d62c26e3d8e62665fc5306f5ac5ac6daa626e2f64ac9298a9785389d1331ec5da0e0f65a85987b33c0935ecc50ce2448f39c1663d89c9b646c36c4e9420f28c862aa21b69789ea4a41c3155506739c45ca904d94e1b64695a27a4948310e12646c9a98725e39cc588d9a62aa6d99e14e2f222447887294cb052a7a1f449865b162d4979510d221c3c8db19e4f8828cf30611c5f88331641c33d5124a56c508b33241a46481994a2843189f11261cc587309ca2e20ccb08329c29c5ac8923660c3998b0d227c5499e236498418cb2fc33c4747cc7))
(br 131
(k 9 33 0x9d12d1161643e841a66314529573362eeb98872a631c9193f46c4f814e91a0a4f45d95b08304a9124f8b52de29c568bb16218c50a525c4a6829c139aa678458e629a1aa1ccc199e29427824a46266c3858b6e0b6b786354c2ec8702189e9761e4419aa54c4389f1122c42d88b45c63ca38bb0ec9f82ec490c5176648b11531223245d91713c214489aa1cc2829b82c8de678588631921cc6a8cf15a5488b8c50e650a362fe29c628e51ee6399618a0cb1129996e23c2189d1621ec3a8632d629c4392f25c26e31c7b92346c9305b9762aa26c5aa667780b2644cb12e26e5b8e666cc39731de24c5bc9d25e23cbba720f616a16a3daa62c44684a55b2dc4b84b9363028b96b24625245cbb0732461f4cb062a72554cf04b98a14a14a348a0ada5d9712ba302508ae8f21764893f16a8d8528cf31c0751e4c51222dc918b519e142398b1ab66a9a6041aa69989727223c4e92910e27cbb9172d651c9792d2d224cc38c72e68f853812a9198a949ce18315926e4f93d51c9199535e4f9572d63dc9f97b2de18c9c94d30656c4384f93d58ca987312e658a39a616c12ea3a362465d84e46596247c8dada0512a45d91a10435610ccb27a5acc70b593e2ec69a5e16f14115a1744a8fe13c4d88712e4e4a39961e44984d57956ca88259391361cc499590fa2345491206a2351b0ad2740a920ccb13625cb104493e6281963490510a654589421f4b695912e7284b822a4a5d96e1422a44b8850962ec4e4b50a615927c499232d621c4a8bb22c979ce0632c448c9f09f2349787513a2b48289324426c5487310618ca389f1961365885491615a1a8b78e22aa3c92f0a947c15427d5916aae82c85aa3e488b5ace26658c348e71594dcb6891153554978a3a3e9c99e18a087604ae8392a213c628a92de1cccb062a46458750a92ec48c548bb5ac2eca709f07348cb509118a4985d8b54bc21454883116604cf354e3)
(br 156
(k 6 25 0x13319231cc18cb19e51ca992f0f62dc4a52b16639c8ba0a534ac8d51de24c488565333244acbf18e1966788289b9965fc479472b25345b8a554c4ad2f26a7b96d17656c9e91f)
(br 139
(k 6 34 0xc68bf2b65bc299591122d4ef136176d38778f619c4ea825ac5b88d98a23c4f8b126e31c738e52321763245b95b2e69e85299651c6795325e4fc8f8d3)
(br 141
(k 9 35 0xaf8d310e5c45b98f25a4ac4b92f51cb98b329a2821963545488295a2ba698a10bf3145a8c70c72144b82748d32a5a4588d318a1645a96e9b94d38ca989ba6625e94829d371621124e8cb0892a44b81d4972a21fccaa82aa8790e23545895d0b12a4c589d20a26e428b30975c4b6854a5e4a4a69c612e648488a726c25cd3147314a999e2d66ccae82dd2b35e19e96a8e5bc9293347c54414e6a9c6494459232ec34c2d4cf07f2fc638a910a14e6a8b99768c838c2c4b09292bab8a464b4c485b98f53469c599ab25a63cbc89732e2c43552957c2fc928b51922c4871295dc2dc94ad629aad85b98a2de4a45d9691625755112313353494a7e24a65462a6e7782eca39af27e2ccdb20a4ac4ad292a623c4bc5c4ef4cc25e5d95327e25c6586f16a2dc639a628e92899ab61a6b38c523e52854cb1891166634604db2be3154d2b616ab78a6ae25e4324314b73bc54d6114d33c5288c90e494b69372a217606a976ba8c724a224db12620c5d4c911e1d42cccf16f32a634968a11aaa98648fa122828b5a9a1962e2494959b633c19d36d9b58c5455f18154d5508919e324c55044ac36c998d518e2fd8125a57c21c4f0e30ee928719221ec32ccf12b26c604928cf25a498b887d6dc528bb08d31666c5f9672f2544b494d1c6b18a0a320bf10695aa6a38a69550db09ea38e31062dc779531765b4ababa26620aa0a521333025b96d24a2945997747c14a598e312215d4dcdb15d354a9864a661aa958b511f1661f47189b26edb8cf4bcf7)
(k 9 28 0x2d62fc949b6544478b11962664d4abb364acb98a11665dcc189f2665ec4296b065a56314258db1ca26cb74dc73897282282b19c61c69289595d26a2c44cd290ea20c72a564ccae8951061d4598a39627195f0c096d2b226c729c65b89593a23c20cd512b3bc4882fe9ba662dcc9099a8e4987397e7b85bc738c92a226cef4fc1c62b47289311e315372c61ec598c914e534a09251ce4fcc71372b255c6a8c513a67832c4d4299410fa6d94d2e639c478b31267b84b97e1eeae8ae87b1262a4648c531c32d6f0659ee5d4a696f4cc36ccf27e495530919c6978b5865a8e33c9992f0f6116638a747c2ba4b4db96b0cf0590b31ccdb0b339c5f89998a9b9472ce07520a494589b62d4a09b717e56c5b97123c32cc729a2ba2cd2f0b31574cca3883126664b58caa56535c912b2664d89bade2565d8b794710e31c5a8cf0fa4e9ee4fc1331cc4e88728e7385f91e1227287d0bb5b42ccc716a57c828cb48c4ac4ea3e27a6aa3211948cd3))))))))))),
(br 137
(br 146
(br 105
(br 129
(k 8 21 0x73041ad652cb90de18b25c3793a314b1a2e36c53c0e69e8af1862ed172be29e45d67163272b288ba7e0de1764e90e25e0de8b9566789e94b0b3a9e1ac59d4b2f26793f1963b8628628cf0de175171765f49f12f15f514b1aae0e51b64fc6792b1fc2745cb2e2ecc69830b35bc1cd611171f46297e1574fd1b0cf17e7188d93f2cead85e53f16b4bc5d94b27a1bc458db1864d455af25955923627aab85db3a2c6a788b87d4e42eca7ace15e508a593956c4fc978ac97246cc50c54ad07)
(br 108
(k 9 31 0x2ca19148c9a98120ab0a7250c9e8731ca16459491132296bc83989625c5b93b2b2b98391761b4a189d9a12ceaa8ac84e57c5852b27e4cc8589fa4619ead85faf22b25b8d89614d433c25c5318619e3f826ccf04e7789ca2e2aa9189c96e19e52d5b6050d1612b2b481c49d20abe8a18a399e2dc3993b1de8d81f455d594342f28697d27a2f2ac9222964c84910d12e4ecb493d142394459071cc5d0618ea0566149d1475e41d5a907319c7284d97622c4897d27a5645515d29e5a49594727e6c52f0f72724fcb58244bf48c3598b21a13a2bc399352be256ad9a90f22ec4b92f2b25b93b2167185d8aa8fa4bc2aa869610de274750bb5bcbe83a8aa13a72837a564fc4ed1b0e32963dc8d93f1329a84e89993f1f45d8972dd950e3166574338910e320c6586117650c4b89b25e3bc50839a365282d6958e65fc91939352434bc96305558420c22ca51a12645d2be30214a3c92e0a520c9d25e1391f44ea8e3722c84345d0e64882fc5d14f2cc2a8a139425c2c8790b48e62e93f2b2be8528710b2ae8869762568da8a1961672cc368af25e4fc9b1860f628caf93d2864fc8b867097244cf28a2ecab)
(br 101
(k 7 19 0x3184384386138d07116434af8ab28e18417ce30ae4383b9220de3d8438ce7b87ba9e15e3f88b8a526a48c8c87f1124f4a197e1452fc9f94f0c52bc718e61ee2ed0b1172cc4fc57c9f9792ca398bf15e4f4164e328e5b8342a386315e1cd0716e8d89f)
(br 87
(k 8 25 0x1c64e9c69da7263caf8272ae294918870ae4ac4e4ef0cf27c56c779862725b8729b61c65f813a678db4e425cef43433c4d8bf1422dc5950d45c33d2f0718cf2664f43155712e9c95f1454fc368db13d3bc9789113e5589796916e1ca164991426c421c910552344349d2e441c6784f52f25ca790d13b45c33d3f0495943c86796a27e718b4aae19e4e81bc919052ca4d50722e33cab9722722aec58e31b633cb70c51c65f8e628e274dd835097414528db1062dcae8511de2fd1b0a3a2e2f2af9050ea38c8d8871170ae2283bca3b4a4d53b1591171bc7107b2743bcab10716345d2309127620c4e8a12946145586736c2245288b9425b8418cf236618869172fcbb)
(k 9 29 0x22e6791924669ca197b07327cad8c78cf0c527ca79ee362115930f74cc2ba8b9194bc8d8458ab0c527d570ef19e9f87b8bb29e9a89f84889d45c9190523655c45b0e13e6d8274ef19ea388690b14c8c93524652c5dade38c0ac5d8e312e3d95f2b622e9e93309c94526c1d47d24622c4892b17232e5d9ee0f659c2f90e2724ccafb4e0cf514309551c642cad93329657d7f09d1322ac3987b14527c27c7d0b921c7195b2660ba5a8db186ab83389f1fc25c5d98b0de22e264a78572ca5844389b5546197913ea385144e90d45c618db12e5f82fd5506a4e40ac7d0d65e4b384c89b17e7ba7e0cf1f4bc86b2ce2cd1b01192e2ec2f95506a2d44393f0fa8384d53b13b51c5f8db24627c4b83e95621c6186b3bc7705a8ee17c19ccf13e25c8d8b32964bca30b90be4fc3383993e5b89f94a13a21645c7f1b64fc618670a5a2e0c241841a7e19c4d5391765b8ab89d0e64fc51c9c8750ee9190e05f3dd3b16916e45d2f0918751767b9561351767b83b96e4fc438a516a4cca393e0b718142c5d89f1567b8b924617627d3b1454bc3153f43451d1b0a312e2948d84f96630c629691567785c82e47d1b648c5a8a50963f8998f72e24e85c8ce2e2868a39de14a3bcbb1614e41ee3e9560bb45cad8ab1b6ca89f594a1)))))
(br 149
(br 176
(k 9 25 0x2d4196a783a9232fcf71393cc998c314742cad9270c340c434e314736c30d8b0e315646c5d9de1762bc6b0bb1962be9989713e266649170cb4f4ad883a16302c58659662ee32d030cb0a1204d48b712e4fc4f8ef3161965983513a7b852d5513546ca993f27a51c859032fc3dc4fcbf216274399b323256c8187115a49c1a9c62a82c65789f32ca792708d324324ef0893dc6c8578b18ab22eaa9952163648197e0da5a46591920652cc307799221a6192728e3587b8452cc276658bf1de36c798729863028d8398b35c4204b494b1123bc5786b61428e5f8c30e21cc859c627e868ba17e32c5986d17642c51d812ae24c7b8c31071de3dc64a7640c875141522588b32c9189f1427b87b87b97e6c84389c95e5187b93a1964fcb51073242ac838a39523644f87119227455d6518358c3fa2e1ee8585fa4e0af0ac9c986186c5848cf713a5c48295310e1bc6195f13e28c9a879a4e4ecb30c356c4fc3252736c51c858db4cc81848cf720a57ca98c3052cbf16d470e242c43927123274c58a327640ce31f43cc46c872b651ca78c327e4cc2b8973161fc9386193a27c868c39073162cc4f8cb36c32c5797e0869265f9072764cc514af13f59c5095b1b262cf7050b161766c9de1761714349c9691b24ec919ee3bc569c65285f8aa9c63dcb9)
(k 9 27 0xc9b623622e48690b2a65f8aa9762a683838c868ab554c197720a66cb98f31865ac6d95f2463bc9d96360454c83a7a17e819170c528e4ece48bb2ae97846c971575bc42d810f72ec7784b8a120e30c77a2e17d2ec9f8ab27a66cb999628e352a78cb15542c528b32ce45ca905da8e55cb7a76196b188baa60a94fc38cbb1663145187321618a274f748c81a8a07b9c69d8b30e332c618bb1722dca58af97e45c4fd5b13f4f45ad6320622e9387189dade40d2f0aaa7e8d849c5795730e5c4ad94f22eb2aa627a85862afa24e192778f72162e48193d2764bd3513b2c60bf3dd170f756c7193f2a649c778b9a5e1969e94b20617e54c7193d16f17e8585925e6ca8ab484e90317136c6c8c5196624b4a8a7b8b29de27a2d2a289228a32c6d8824fc28c30d450bb284ab0a2956448274f753c594ab8410aa2ec8193f27a56cb8a0a1531eede945206a5817eb7a8abe8294a298a1643b877986364a79030bf14ace93f19628ab89c622e868839331452fa1128b9ee36c778e35542e65157104d6848695535a40c9a8cb3122aa4cd7d7444f4448e321aec8554ab27a294c599d1665c4868c313a3641554524422e48d5516632cbb9650b23145157d1652742fca514b4342ad051554d438c515550d644b521960bf1227bb4236c30c4893f24e718719760b49de71a0a1dedc8da891624cb9ad30a5f4b887194a40c5c53d266c8855d6f1e652c5d9710489ee4ed0d1235f453cb893b5143dc5b96529e49d5b20636c5953316527648ce30629ee5982c93a20e2848b87d1562fc56c71882434c311716f55cb996324e5ac4e8aaa9e2aaa599726640d91605390930ef2aea28919ee4bc5949da8e32c9985fae240d19))
(br 61
(br 123
(k 9 27 0x4d89f21a16c4e96f27647c3f8f31de38c4ecab0af56ca198511f53c38cb515a464599610ee24c4885488f15e11a8687d11f19c434590ea1525582ec8111e1fc9115a1767183cc350ba1d4438ad3642ec4896a2be2ec598962be0ee378a291e11e438a38fe2ac8f8c2658514224830c632caf20e204858b48b62b4438ef16606f2ac2bd0d1de76c5988126c2bc5584baaa3b8598ab52c16c658af2441dc2eccb23c2d22d8772c649c999472f257c5590d16650c5b93a27651c5694329e52c599712c216d1b0cb0cb51c4e861166be85a4b0ace154a38590ea2cc8b89a9451dc1dd5f0ba2b62442c9912d214d4f1452c21d48d88f41c2044eafa2b226c4895a07d584a79072ba51456aaa6c8a3943464cf0559165ec514711de11e3b8514ab3642d89312327c2ad650ab49c2b22aaaf95616c6592714a264a18934d4a78b707733c2bc458cb1222944f8b512e2a45147724e28a6c8c523e595170bb13622c6598f11aa38a78caa96342675472be2b2235431635942358f15f1569a85599e1393652743423c514a18ad3650b07307147c0187d0b671857d5528e3cca1a361161f42366c85691b47c911260ae4d82ea8a3142eca52ccbf)
(br 114
(k 8 29 0x47c49c2b22e9b258d3d2ce5a4ab8c52aa1c630c38d1f0e22753908f25e244c925e364bb22e26c3696318615e2c8470d62ae718c551445c931274d43cd1b11750ca593314605fa7a554a193324e4e43f8c915e4d51f27c3cd3b18128409d2bcc340c5982bd45082204628e324e284db11742c3645c85188715e3250341c0e63cc5f8771466c89118652c8d861a8e0f349d1f1274cc0a68f9c61768b86ca0e36c23caf8c51662a69a8ad2e22e28f94b1175a430d671171dc2a68f87729659c8715928a5f4b488715a11e9e8c541c286ac9074cc54cac9174e459c8ba760e62ac564911c623c5d8db4bd030599b21fca58a322e4d825cc50c52aa5589d2bccf)
(br 141
(k 8 24 0x4ed5f1b22c29da8e56c718a12f622c5590312612ea195333cc796b2c256caa89314a1dc618a9a8e38d6510352c4ecb3033d2740d3507193547c6797e2769982fd4714224c479b618649d6711f0c633cb706dabe464559872e6644aa9692e253ca5933276415570cf0cf40c9a8af1925bcab89309da06618a11793145147f24e1062ad330c325c324b714736c2bcbf41c156b28db16e33cd4855a76302155610d91fc3658d13b38c1b629a662be47cc08b72aa33d71067a768c859c59a76a284ed673ccef)
(br 195
(k 9 37 0x12f2ec16549d4730256c499b611e6c94b27a14a1f55727615e51cb38b525e50c8ba3e1b66285fa1615e2eccb08740c2bd070db204518b30c92dc216939551564bc9e9450b21f45a8c511f55c498a32764cc6d88f07d41c4d9031967182ec2895e3cc2f87f10e2449d96f1462ac5a90b1b238c8f9170c941c5993a0e311649c4d96b26a50ca590b20e24cbf1665c845ca589c97153c45cadaa629eb0a0651421a5149d2729d81f90328c2d45192f2c6718b728e2061469c88f09a2b4a28b908f2ec2c9550be83a069cad62fc5b8ad20a2729a8338b2206b28973162a65d95f1024bc2ed4f2861225993d10e52c4f50b22e1062185f28a2065c94749c23e5d8a33cc3f8338408b70ad2cc4b8532745590d36419c5588f22e41c2cc7d32c41c5193616b59c9d8572be53c439172ba0fa9398b12e3ccbc93d09d5142acc50ab47c58d0d0770c6a38b72bc136578972066d99e25e12e2dcdb10524c799170bb1bc4c86106d99245c8fa4e5ac36c7d13316e4d85789b5bc3648110e1b662823e64ad62ecab06c976a58629461b214a5d9661763645987d12e156b28a508b4f4a98c50aa1e44997e18a2ece30d90562964e8bb1b61dc4b89b33cef)
(k 9 29 0x19e40c08f992c895f2761341f8d928a779331350fa8185499613e22c730711b45a8bf0ef48cab1031de5d88f8ab14549cf31392ae5843a9351561fc2a8b525e0fc398c3266186a28779762fc45ccb2064783e89e91e2dc779b615736c9385951c55c6d8b0a6609114d391e61b63e97b25e049295454341425d96b2e40aa2063a99245cc92065e41682983a8fa40d8304b6a4379af38a4f44d43a97d0752fa2045321aac9192ca0a91f48f8710942bcdb17d514cf0731b65986d8a10f21f4b71790ea488bc85da724f5050679765a8818db23e2448c8b7126364a39c60e2154a50cf18d40cb91331031394ec8f8bb0fc23e939e62cc408779b60870fd4b13338c45c7794551c3bc1fcdb2dc49c508b91364646c8db50c4e43689a97645c578811e651ccf30c41c30c64825142779810fe4bc558b316a1cc5b8e321636423c6da062e42cc6c94745c30d1f0ad216a1aae0cf52c4e4c68d9142939431b63cc14cbb33a5ec4f50313d4bc999192f209a0746489c8e31f424cad16a25e798818750b52ec5294b0b55903a8a5564818b520a5f4910b71054f4939790ef1fc3252f21638c8191f32aabb224e8a285d8b712f2fc8589913624ce310736c2fc8ca4e23e32d5309390e5146da1a09f47c8595611f2ec7f2960bb15650c829352de5849f24e81862946274144828afa4e264438d91062ac8f8bf2bc176ab9032e48b82244889913a1f44d95e2e4ae98116a28c5987f10e314718578a3a3e4bcb797e3646594b3cc1066c8418c65ccb88518b652cad88f9565148b88f9762cc2cccb0d91dc4cd651172e4718db09e9222e4409591522d4448550a61723b8c50fa1cc54d5f1b632c29eb794523e4f897a0e15671855ac28184186f1360ee5592f0674d4af95516136c868f32bc36c869072961845c91f24e38d4733d63)))))
(br 171
(br 184
(k 9 37 0x54a5e2ec2e8a533e414568c313e1cca79032b657cb58b712e51c5997e5944fd7b14746c508cb2666049c8719a732a34ed5969172554b296f2b646c869052a61c672871a662a4af8a7a5e8f85f99250c0512a4af11625c498a116627e818b717653c2a4c519630ca19652664e4c09b61c69d865a160590ce272619c646c568c908f2ec2165d8cb36c51c9993e2fc2a5030931b6728619728388f90b45c1692ec9d12214351cc309d2fc38c5987d286548998a3992b585d8bf25c2fd3f14f5ec2fc6195627e30c868e309112e5d8b34ec38d6f17d2a6604ae8e321a2b23253947c1c61f44c87f11e2fc931862ac4f8b30c236cc50c0a668d9de1260514b921a5d87515a5f87345c1f84b13246c12c3990e14545cbd96e1224f88695516632d6b11756c48c389452ca56cb395f1423bc59955236558499694ec5143998a13932d330734fc2f648c2f95d27e2bcb495f2fc2587f2d6264ad8b30912ac4f8a127621ce50cb0cb21d0b0cb2a4f7)
(br 200
(k 9 27 0x9e95341c6d9432fa52c5596530caa89f10762c3651b0db2faa786d855a7a2cc9998a2a68f90524626697899ade4342fcb70af2f636c36c8399515a2ec8caa64cc5649f16b2dc8d95529e13ea58aaa4613e0db4f4a79852aa5d8b74bc1869c97b2ba5948d94b6042453f11f15621c4988129627c8d9031b2274b08a91f42d69e8db0fa0ab47cb5a7255440c9ca7e2b2868c393f5ec49d8113f5844fd1913952c8d97e20e24cc089c986264488d90f21764e88390620ec39552362b45a90d0fa9d9c60e523d170c31b6858498b310e12327e6e4bf2ce45c4f8b315a2a4ca98b102594af9562d4a79331694ec5b8b990d2ec8d90b3dc1f4a988b89113d2722dc312fa13a6187534e1225589cb3a2d2b28648faac86c8ad3aa53ce497d352554b096917eca88b8c360457d331391594f4db27e0af36c2ad3d1b24fc5985a53d3242ad391b34cc2ac7d1ee9d82dcc312247c9988115232505049ab24f4ae95505a2044c8a12f26047b8558931f42ac9f3141c6628b71862fc366719612664ec869760a957cdb29454c5758d2aa978618b49c62fc598931521f47ba327785699509f2ec5289eac61f45b95916347c8194317e276294b1a7e0ab3dca98ad27a2443dca5206565170e30f761c5f97d11e2ac4f93d13d40c2bc8bad61869987ba3e3063f8b715348c40d0513f36d3909f15e2967b8b717e47c398838fe5f49f886855a7648c12ce31b64f4b4a722b281b5216a2ecc68f7464cb)
(br 192
(k 8 26 0xc338c599552be52c3f89f6f46285b95e20e2dcdb06d9865f83fac650c1c69ca3e15f36c8297323e13a83a8e0c341d2314542c58c5f9451454e4cb1430ab41c6db0e272514c395513e2dca396320e8b89d89318620430c7d2862fa5849d1662b45bc9383fac225cce88b34e5f42bd0d0af2ac598ad56461d450592442456314b15e5f8a38569262ccd93bc1275e5472e652c6594f23e5a4a18ef2668d85588f4e4a28ada8e5acb785493e5f4d38e323619c2d69c9566541dd5f15f2b445cb72fc50c4893221c3153b2162d421c57c9d87d514628b51522be45c2710b1d4235432d22be3f83fb2a276c689c95610e568a3ac66586588696a2b4be8ac92256c4e8e315e998498991c617e7289f0e650c5696923e21c5b90b1422cc9993b2e4f7)
(br 92
(k 6 21 0x11f3942fc3951f2d24cca785fa7e4ece318a17e4f8499692bc315191692dc508b334267c8d95d2ee57d792ca464ac88716e5a4a191f1422cc9993b3dc858c9)
(k 9 36 0x694718b9a8e22438c30c64ab215e5297d3aa1c6a28515bd3643bc48aaa0e524e71844aaa3155d0e642c4f449d452ba4bc30a0620e28e7199615d294db5e428e1b2918992be4ec4fa8a394629333dc15ebf96b2ce69cb7b9228e324728751e43642dea2abe754398ac9b627c7b8cb14b22eaa8aaa0a2aab98aab4a28a54d7d0365455fdc965428ea997d2ce1eeae93b2aa724b7aca2b228a5d83e9922d43bc71aca8c98d18f22e574c694b0acaca60c858cb2b64bcd28f72ba2b2db98d2aa03e956aa95965440ca54ec4f52716f50cbe9535a438c17e3246295e558b313e2b42e891124c28250e36a43bc6d0e30c4123224af3524782d8872d41c45518738633ab20e31c4d4ade306be85a8fa15e24ebea8a13b1b6578cb22e5287181f8e32bc598b39b6de8779420ef17e3887d2fa2445b98f192764658a5166284d904f85b38c224db186284598f21122fa306b78e32fc2cca10e32dc4f8c53dc0e20e4ef1ee2b45d95b2fa1cc38d4516a2dc439a914a27c1ccdb3b22446493a0e261c9d96928a47c8ba0617d38c8189d19247c598a11b65a4e54e40e349d4720e3dc778ad1924ccc693b2aa8d82ec45cbf514a990305d046996ca9232a6838caa4e366d68b5083b2a64853d952ee49ca992328e618b392736c635052fa5941cc838b728e1761f8c927a25c81865a2e07e38ca59862a61c65f94749c38c4e50723461c7ba1624e53c9d9872462be869b6ac830c7bb2a9f8204870bf2ac4981f9862cc6489f10736c8595d0c31b227cb490516642c4790749c365030bf09f49cb709d9ee4fc81a2e3e8b995f1b64ec9f87f18652c9c95d2d2464aa8579420bb51c4ece31b23dd4515a126598b514721a5f9053bc2d26d8931421f430c8f1662b42ecd90c31524fc598872dc9c85d90d2f271859a3242c2ee8387316e6585bab610d4e4f70cb0f752cc393f2362bc548db2b641cbf29561)))))
(br 72
(br 184
(k 9 32 0xbb1567796527e41c3387323246c8195b26627c8588693f236ae8f72b226c2e9453cc0ee8fa5e1523e84388da3e24c4153938c38d3d0f750c25c798831524788d89f11b174ef11f2b42f2d49432723bd650e09eec087ba1611e838bba0611e40d192fc3dc990ae9763942bd810c925c3185793e1265590b05d40c839332e42c8a310715e5142bc4f4bf45c47cef2ce4344b857a36604a188fa66236a388d88b38c858818971de4ccbb30c1dc4989c9ee6042c94517230cb311f0e34fc8690b1e627238ca39333bc5986490346c30ce50c32e49798713e3dd3b0c895501128eaeba2236d48728ee206be88da321b528c72a762aa5d8a393d2745e58d12f082a28a297d6047b81f4ab27646c7b8991362ecaf15301138cbea720e30d45688f11f2063dc4b8ad2721ac7192f216be8990fa1cc590af1630372bc4e8772ec53cad0bb57442c9705d27c3999d1325c83393916740c478ad0961722b4d898147d050c08aea76a39031924e56533c33c4785d8cf38c7990b11b54c47c9f07195333d0324615e41c9f93d2fc33c5795620e47cb394f2ba06a2c94316615e479454e45545ccbb28654cae9232be27d0d0ab1763dcaa86121a8b863ccf17e1764fcaa9ee5142c8e611a11a5949d9170823e88b14a1fc3782995628e24c3188b0de8d8732a4cb)
(br 140
(k 7 16 0x24e4f4cf09f1929f8a79e648c49857a5e13a24e5793f2c68b82354529656c9794f27e7050709f9c61c6c8b3a0cf564564af25e99857833d73324ef0a9857ade59cbeaba2ba998e313a46c83aca17e32ca19ee51c4ccb29a528a6353b)
(br 156
(k 9 26 0x11f15e4cc519072760fe5d9870af22e65871ab62cc2d49713e1c62ecf715511f2aa6042fc604ef21c38d070cb10e7b8458e619624e8685915ac79a527e20eb1b5254c410838b238cd0a062de2b21c6b1bb23dc23d8f15e2964e87520a0b2a389b27631e51d5b09d5ac9a88b956156d099e1c60bb1b22a8cb0ba45c9d873604b28b5392434e882227e2bc40c479966942ac6590358c09223d730a64fc829232a653cad8872aa71858ccf05b19e174af1ee3bc2d4bb14a22d8b0cf08732c2e86f0a6be8c08751568691221a594c90b19c60bf38d591ad3067993b2de719172ba2cc47d5526a17e8286ca4641d870f35f42ecc3077aaa3f854c7f1c63987199e1929982fd1f4f430c6788f8b7a7a798529c63dc8f05f4a5933564cf40c2b422e57ac62d417cb190333c33ca90cf4cc47c8385e18f16c5dc91ac625d7d0af54c58c9d9a52467183dc8921c38c569861532fc5d9160369962fc0a87f15a22c4188221cbe89307210e22c318aa2a448c4587f10623c1d90531654c5485109a1543536426aac875324364b3041c4d5645bd174f4ab0266bea4e0a62c87531654c47d6f27a0ea7188f9ee126568459b20aa52ab24149d64432c4785d17e0aa4487d0bf234174d908933c6c5a50af58c598be93a32545)
(br 188
(br 216
(k 8 22 0xd47797e23cbb1263b9851362245145517f4f4918514c945c2a4514bb15e48d070cf27e4f82ed7f2d42ac8399642c5fc8d96527e718658af0bb33cf706797642c6c8a315eae86590b05d4f42ac93a864cc3dd3f28a10e41d531455cc206679354bc47d2306706733cef06728a8b8af87190733c3189310e05432c890cb2944d8b3172324a358c54cbb97d25e3dc8d98719219e2e46199d31e3253f13ac689a9450e319e2d4a1ab22068b867a1648c364f739417423c54d5f11a46c3094a14a43846a8627e3984d0ae15e4f49d13d20c49ca288d3944fc3093d0fe1748daca2b23e8a98892b248cb50cf0553dc778b552cf3)
(k 9 29 0x394cf2be4342351756440d4315e2743a8a19de47c8d85149994331646d4b2069384ccaf92351cbf94359451c695451ca2643a95f24645d731171176ecb29d514320c6c91f2c64348d95d5543dc41ccf15625c7289d0aa9ee578d918613333ca38af3bc46d1f24e19eae8b914b40d3515ec38733563dcc99672b640ce58931965ec919bd0bb2a632c52d0315e564d3a7a67469cc5a66286be90d0a5a66b78999534bc19e41cbe9a54cd55040d5328e38c9797b326274579653869e95575450c99a361072ec23cd90ee46c9785548d2bcce92713a0aabe84494a3944b81751740c22e728e6a283dc7786117c2ad970e627452c931722468697b0cb42ca991f20632e9392f27a5f53509e9c617e23caf06d184978a316627c2247189b1665bc9e93325e5143f84494627c5799e1c633c7309f24c27c4bc8f2ec3942a8cf2e427a54ce52864bd0311b22e4cc5990b20665abad089e9d116f2a6af89ea5e48c174f313d754da89d266316a19c91d15f4c6840d6315950dbd15f60450d551ee4345ccb790336a4d48396515f62c58c8faa624c27a72a2e22e7989aa1aa586186796b29648c47cbf1260a6618cb4f4ce9653025547b9c620652cae97d2d6324b18f331a6f493a362ce6245a9331ee33c6591f38a2baa9871afa40cd293533a5953f05192f20c266ae99650c598718c31963ccbf06f1332d48908931a6493529591))
(k 9 27 0x594b919e1e638ca98f735225e2deae8f753cd08b2a9632c9a8a5a761ca2fa64a66d8847c999031965ccb392f5f4a9ac630e3958507f2ce1bc2e8e50cf2e43590d16630c4e87d392744c488d12712e58cb38b920e2ca8a10e28e4587995e40cbf82a99242c728f7104aa8555650c49535948f844afa2cc4e8e552c9789a8b258c548be93334241d0327a744868bea8a615bd16f10b1769995d25e3cc33d631de12e7b875152ce8be9430ea4d4998be93328e55450c415949e85f8be90351454b3a615c115d145614de9b216350ca29871962967b8ef1b2be8ad1e64bc3e8b52764f4d09896c49a9c12aa1043a8174599cac2b4a2aa38c2bc52ccb0e640c5f4e51de1967b8bb2244582ece33644d4bf045afaa182a9870ab0f72342045d0cf1cc2248b1054507199e1c640caf1de1967b8e516459862d4b08950c8b9070b251d630798ab52c9d95b16653c5795d28a28644a1a2b61028193a10d6ac5789a93a38c9d82ca661ca8195d28a618798c315e38c9d8b326a4cc5fc8f97d2aa51c718771ee4ec568f313530ccf2e5810cf0e620e658b1a062ba718aa99b1e69d82d8cb0e523d330553242c68392f1333bc52d170e522eae88399620e45d0b13b2c67989d9333dc57cae965166604a188b15652d270f31de42c14d2f1963dd7d0f30e533c298cb1cc224618bf0c341c659550fa3dce304452c1c672a062bc15a619762668588b0bb32c274728e63dc50ca9ac62c8a18364bf23ea595516a2bc3dd3b14b38c3b89b4341deb18c92f66945796f2ce2c6a990b20e3947193529e6f4aa832d4323ea586790725e9d8798ab2767b8448ad1c65746589eac62ed3310591)))))
(br 28
(br 184
(k 7 18 0xcf45d451ee1e4568b316e24c2a4d498a0534e4979472364fca197e04d514bb0310db0624e90316e3140a94a2d213a2987d2e43262dc5d93a2a4269035942ec0c4b29722946a45c8bb2fc33cf7097314610bb0a536ca105f96e33cb3917156126838550b22b47b86d14227c439960f22343f89f13a48c5f97d0bf5cc5c91f33a284e50db1763bc83852a7e2e42e86791723e728a11961f4c3)
(br 176
(k 7 21 0x1b229e10e818229b23368b99e24c11e819732fc17e43aca08a6486d9420da08a398f715a27ccb3949c8db16e32c498a12d25143685d2ba41c6551b30c2844e85d062594368c224e58c6196a08d2a42066793a206478a2a362362ac4995d142aa832c671fc2b24e8cb27c4e4b513b45c3dcf31f42be549ad2fa2de3dd392665cc9382eb1a575470d91ee778618779761865b8e322e3dc21c4799627c3dc5b10d2fc20d632943cc13a8199e2fcb9)
(k 9 29 0x46c9d82699249cb18a297628a818c519614a6c8ca8ad27a514a11451072ec6c9ca13a3e8b2952b4840d5325e2ec58d3511f1e6a189ab52206a285a4a294a658b1a7a28a72af21456146d8e534a6b42a98912e2ece893d2b66a417e2855321a4f4d494520a5298d0bb224a785faba246bea7213e2f232c50cbb276528c508353c8c8cf2d43dc33d2719b4ec5f8a299613e29503040c712741ccb51a51f454a721de4f49d88112736c9994519e1ee4f87913a0e68c8ad0c4276299ca14a1f4d907d17e5cab20f2274728839762d2ac82ec6c93319e3888724e1743e8b50aa51472a7213a1f5791de618678931871ca4e44989f0f22a65f8e31b681881a362065089996e13b4ccef1592be6345c97d07d5e440d8f20a5a48c91b28e50d270cf1767b8528810b31cccb0e513a61c7b8819863f87b96947c2d2ac8a3af25541cccb1874e4818e52325a81f5592725f45295d063514568bf365a10b51b61e623e7187f10e45c5b8fa0a94fc6b07f42c40cc3a7616a274679ee28445c719071ee65856432539274568791541cc531e61748391715a3bd592ca2dc3c89327e284598db1922fc9705313a2acae8a912e6c85645313a5d82ba2049c8c910e364a91f42a84183e9922b49d35209d564bb1390aa4b8438922283e84e5275648c9792662b4aa8ac976574564b505a618154629022d4106548fa08a1f4d91862082748f8b52ca24c3c9932aa42cbd89ca0648caf94f286ac865a324bc9a93f5f438c42d271764cc40c9f92e0fe7b8a193f2726757d1532842ecd909c93a5e4718ad192464ae8b51766194a0e34ecb29792ce2aaa19232be4d46553f25e4cd0d13507d083176aa9a92fe3cc99b2a58c8c95d46d91)))
(br 192
(k 9 29 0xa3871ab223e6785a98a514508558bb32c206aca761ee49820844a8e2ec81a361ee9182a91e0a47526627c439450ba1644984116e33c6286704689f33c628b70752fc8b8930ce4482e88d2a432ca10a911a418b995f2d219eaa96a14217e4793a11a13e44829a1a2745091710e20c458da0ab33c992bc51451d27286284659030bb19e9a90227236cb595f0c215ea286da764149188d26a3642dc23cf732c41d170cb50c2ecb491f1b22dc658b995e58c47c9cafa272828ab099ab241c5790557c8d84b9271062ad3514f50ccf12323649c9c9171e6196a18db20e5f8e619e19e11e8189632c5784c84e24e778870ef24c6d84c86d1262ec5d05d2dc53ca115945c38c819451273948d9022662ac25d1b24e56d0730c2bea39050c536c27ccb1ee0fe5ec8d85b2c6414309653cc50c7320619e38c798cb2ca9c82fd392d43dc9ca46276514a1ad22764e4a28a95c449cb394f20a56ca193b2e25a48193312661817ca91b62cc5585490628417cb511b28e20caf0f72367989f13318a2ad6306124c2bc6c93311a9c8c35547d0f304b95e49ca195b236a28b30f738c33d3b09330c38d631274d4508a2a164cc3950313b41cb9)
(br 184
(k 8 28 0x8386b1b647ca995b1062ac2fc6588358caf25e50c5085d91615e56c918a7a3e7b8970db0a13dd3b1320974ec61022d452ba47c5596722e5789dad2b988388f1ee32d3316927254ca797b1071b6998fa1762b29998629e2ec6d96b2b64ec8292f08f45d0309d16326653c678f713a25c32d7d0af5ccb48b9a5e10e9da8a30c8f8a2a0656da92ca1761ee658c51874cc3dc792061de6d95303c90326622c4f9961ac648db176578658bf1b623c551861b630c9c903274a514527641c7b9052b68d842d3b0f751451caf2c6176979070cf192818598bb12622d3311730cb9)
(br 200
(k 9 26 0x1c6584ae819655ab253cc991930e9d832d1f2ee36c778cf21638cb290322eb18b1abe2ba9794309d9734e4af92f434554585592ce31e838acaca2fa818aa9122c28c886a7647c979792ba62c4354327a998ae8ef1562fcaf89ca3e42c2ec6195f4cc53d171872729d8659352767b92f0a550c4d49e9432beb4ade17d1b640cbb94f2165acd297b30e206b793d2d22de1acb195d1ee2d4458db30a5f55f1391f438d1917d434a1ab228497a4e2c24ed1b15906c95659c838a511645d39067a069e91915950c8591b27615697aa612624d6313953caf96515a55559018a4e9e8a10e329424e9c96a2728689396f2165948f857a6aa9814aa9a72818869552ec1ad1915350c20ce508315a50c2725f9ee116818a11321ee529b208fa4e57d592aa5949a9236a43251b1694bc1968f8cf4ec4e440a662082beacade47cc298b20a5ec5ed7d17b1f4ea8b7b4a2be558b0a325e486881aa650c565652367241caa9ad227a978b49874ec584b48565335bcb192f55595)
(br 216
(k 9 23 0x2e44e4b797954c4e5432322a6b08a1ab623256caf9ee1034f48d96727245c7bac60fa9caa6464779172164ec9195f2c25e4c98bb25e3ddbd1032a62723247d49c26a47c9797b1e627d691765cc5c9192ca5bc9e8f716550d9515d4cc40cb398715e2063cd272364647793311758c2de93a7216eb09230af95e7b8618f728448ccb514614ad9392c646c829351b24cc40d7d21a674bc91f2cad48af9531614d48297315d50c9191f25e4ec4e53d17d2b6b2a9e133179314618db05532cce95e13e678458fe2049d85788b1733dc779170498e6658c31725d832cab21a4cc408ad59436c6598711a30c47a061272ac2049f2d25a85d87321a514999272060fa478ad0641fc9982a95e1c40a903059594a52465795b29e2349e90721636c7794327649c4f84f9ca15e64864a662b47918b0c92ac134db27615e5d88f95a09a618b914a2d21e56516a4b85d821c33a728194327624c779450cf3dc9d0b099254ca188b1262949d8cb0c958c0192ec4d5142bcf31232864ec7993e29e7b84f8a5574514cea7208149c32d451264cc7793b1e609aae9390a2188e52a438cad9531ca49cca85d0522943c87b93a20458d3d1394ec9a838a465e44cc8195b33a5f43eabe2662b54336559)
(k 9 21 0x28a9389317627a308a11964ec48d6f2a616f5649eae627a514bf8ad1274d5030e34145146cafa24e4ed1915d2de185551452aa654b79c90f24ed1b31a30e5fc5153d57dbd3563dc49d43145364b996714354c47d6f0cf13e324caa761923e8b7aaa1c69a8a991f0f74ec9385fa8657c8c96b28a8d85f8ad12f38c8c93d20627c648bfa6a52ad22ba30eac93d28a464c6a661f4cf0af314498830cf2b45288b0e33cc8b8679662d438cb710332451440c712ce45cc30a132c5f82846d0fa22c2ec9f15925c2fca516a3948191219e40cdb15915e3dcb789f1ca614bea0e9c8ada6aa3a8a41c8b84e5472ec5cd5f1725a4a995e2e69e94f2ca1ee15eb9a6618628a6d9421ee53c919532361845496927a2fc8b8b622e20e6d8a11ee56d3b0b517619e57847aa628e99899abe2ac41d231165a49d9962e61c6394a38ef1ee3cc514559b62e65f84e5732d25d95e28a284b92329382cd272ba59c8d867a7253c2cd4514f4ec58c394c345d0305788b5644797728a1de5287d08f32c49d0b0b4996104f70a52cc23c5295a11671822d3924e5e45991b2ca4f49a97e19e8187b8ab14542c838bf14557c48d3d0414cc71825ccf40c730648b72748384e92e206508b314a24c8b88b30c3dd5d36561)))))))))))
(br 140
(br 129
(k 9 38 0x21e6197632c274cf16161c4f50716a0b35445785a93a2acc69712de13a5653d10627ac38628cf2e445d051ec51ce3027c579962fe999872c68b89303251732db110f28e6d869aa230e4b8ad14526445cb31472e45189d1c62c65a83da0a9b88b94730e2d4b188727628e544d350c107544a527a5a4b088b86f0fa15e6185d93a22e648679060af4cd05296332a188b8db1869e8a391753c21ec18cf3125a46da7629eb1a8a2c61f4d30565b14dcb89690c228cc514726e4a89b96a1c8ce8bcb724ecc68c6a0a624185650cf5c44c8545331d44159116a4889b8af94f30d57048ab25c4a38a3a0a5dc9d8b54fc51c718db2d6114558cf1761542a25e49ba6618c5993713e998532c622c9f89b2b6314b2b0624c6d86795e50c558872ae20d4515f3724a8ca8c553c3149915127e8284cad21b6699615f45fca38b52a229e64ada14733cb09052ee4dc5c45da2e2665a95715161cb68d357445caf8b51c62b48297e05c462967594c31662ce5d9572de34c9ba764fc7195b30e2d4bc95d46c56438c6295e28c6591717230c5d8cf28aa988789916624c5489d19253c314a89714ec5a86797626e719172b64f54d1670c34ec719374ac5946c4648b317e18a362a999e19ea6867ac246d450aeab2264b794d1b6324459772aea1862b1a2669b93f0db5fc564b595f2ae664308991222d6cb9b14f41f4618bb4144f4324244cf5149f8c513e50c3ca2e19e5689e8ab58c958a68c51532bc959c62c2314488a91464ac23cbb035af221c5d8d091e2e4b694f236244cf0e336c4f8bea865745e54d51d27)
(br 101
(k 8 27 0x9f19e9d93d2a616c4787f1462bc45cab1c62fc7b857a1e22e246a89c52e2564be94d27a50ccaa7e14d2dabc943166694828c502a8c252d9515f3ccb52ca16aa386d2462a4ab90557438d6b08b5145742a54f19e9e82948b09aac850ca51650f413e54a8a414b68b358421e5296d0aa21c5588f08734c5991b68443c698ad15627c8394615213e6993f45c45c23ca909f314698e308f2d42c8ab2bc45c0f4798952d4a293d1460ca6e2462fc698e319e2d45994321e3dc518560c520e3629e8cf1532bc718459ee4153713b34c8b8a315a398879172ec36c2ecf70c545c7186996e2d45fa5626e26e4089ea7623c2aca596f27e1bc679c61027b81f8cf2dc18aacba22bacc8a1a362b2be84dca54142d4698f745c52c5486b0e62b25b8952bab0867857abe19e488b0a7634c558699a145c4ec730cf28e648579ee4ad454cc4ac4ad0f22e41cc3)
(br 87
(br 178
(k 8 26 0x2b299859c974dc25cbf05615d4dcb19331e6399232566bc8f3165e44899137a0145a4150b2664aea4e0b29e86796e2b22566193314f0f29e94a29a57443cd2ab22669d92325664c9e9a613e19e4b93d3262acb88c324627415871a4e58c9589ba761a6398d615953c458c334a49c5b54d27a64845c164b513a2656727626c12b4dc7324e5e4368fa1283a83a91226c5f81591e094bb09ea4e2decc8911372ac7197107a46cb08528bb5445b54d1334ac26d3b09b9472ba9392325634c2c93b2a25a86a2e41e44b8d0ad227cb788b1765746489151436c5648d8930de244c916e5488b869a664f4478f324e0ee1f4c30e32fc2a53707183ea66a389f1924f4cf41428a45da11a12a4a793b18633c25d5126628eb88999571729e8514b88f6ae85a4e32364aca28c32e21c845c970fa2ac4ac9f17226c5a8a334cc5)
(br 185
(k 8 27 0x7a1475152727665449db112e2a54520a4bca893d2ba5f4135590ea372b699e20aab8618a92dc4dd9d04e9de528d288f32a48c8d86b116534979762da2664a92315d4dc979b61231546dca52764bc8b93333a2647549561422c6187518953cbe83db2a134a687988b27a30c4ccef4141884cca78bb186a28aa0ea5651732431651c398f31566795711e48c9396a15928e3247d2e446c38c9e92f20eab87999e19e7b94d0731ecc50972de2645a8bb1de22e61a560b92449b844a8e2544e87313628e6d8ab07318a4f96f0ad8e6b1897a3607a9d8619334ac4ccce94f2ecd3)
(k 9 27 0x1864cc0f2a296f2664f4378378f65289e8ea26430d4d0bb3724a825ccf2ce4ccb50a52a430d2b0c92de244528fa18619299a0a2566284b94f18621e3e8b51766985298a30c8b845917294c48f7176234a6a8a4cca795d32229eac81f54518a4a8990b95a4488c2ae230a5ac3149726e4ccb78995440e630c9b94f1ee5bc9994a0d45d8b9122234ae86d132ce87503e86f2fc458c326e25e5b90717649c23cef12f45c64869a6627ecea0a30a544b516d32256cc498d30a254be89e8be862a288bac228e5a84f479b22ae8175b90ea2d4b4b8228e4ed7109eb22a68f769557169276276798c925624e7b93308f2ec2542ba82a9ab885e4b53a25f4b68751644f5910b90f21744a8169271f43698a15d244a51a524e2c6ca93b28e5c49e8bb1725f4528951a65b55916f26e5e4c697d30ace86444eada5642e85f8c9294564c52a4314999690624145d8b52de59cceb4215949c9d8a912a2d2b68f733a294ad92b246b0821e1895d15447883067b425844584f98a93827c30c9318a2a85d0da2643d1470930f40f4bf27a22c61a0a3624146185d3240c49389598a4ec590ef1e6324d895211e5d89e82e89d2361ec1e88f154468a924424434d792b202ab09a12d24a8574e326651c7b8bb122ce8b489127627c5485499213e4ec798b736c244d30592eca55158f)))
(k 9 37 0x4cc649de0e66d8d30d355c5653f25e4dc4381cc679531d4da8970aa3245c8a911e4f4a1a9e0fa8284b94a1b64ac5bcd33143bc8b0bb11e5a84bcd32b654c5488b27e1de5989799e4dc62a2e30c1924145a88daca30cef2da48c6293752c46c33d4f2b64f45c89f18a55c778bb11630c959e6099a8e6793725e2ec959571a67185a833c8f29e5d848d8b30c51c7d14b3cc2ec4a9522da4f8679720f6878a318b18636cc913f0db41c518f325e27ea6ace0ea1b6879662da2451711b26e21c564599512364fc9720a48c5350f0613bcd30d30b343d2b534a893d2e21fca78264ef4cc5692b33a4ec9f88126e48c378b910e27c5e5170a53242ec649565bc1765f87f29e4cc9d0719de2e4970e61321ac3e9e629e8784c9660e35aca791726643c798bb2a42a4a791711e254bc92312251ca893f16a29e5d9333dc4cc61ace0af98625cbf86b1525bc8787f13e53c8b89d95f28a77976838a59450f748c8293b14745c4dd590b54fc4dd7915107d595330bb4f4d355c770569de5c45a8b321e3cc7b92326e514b0aba2ca5bc488958b2a9a414ad89b89d544ac856a4628a4585aa0e2b2ae85994325c5bc59a5e4fc3cd3d12f3bcbf0c92ac3dca90e327a6d88383eaca36cc507b92b52c489071de38cae8ab1663149797221e51829e2ca5e25e598f720e50c4583dd452ba1fca78b727a4bc83a465d89598620a30cae87794a2545a8c51324bc518ab1b699836c3e88718a878b91333bc23c5a8872ae4fcc309f27448d171332aca58a31c69d8478b720a3cc4cc4e92312e28cc309707327cc515628e27ce30b745c2dcf75cc93))))
(br 156
(br 139
(br 134
(k 7 21 0xc08aa8b9b020baa59a6245332b224c514c90c93cc2ecbf0b99a66283799611a574b695928a1dca51731734ac4ec2bc3f12e12eb58b712b34cacaaa1a6bf8b989731434c6599e1a626cef11f574f73cc4b8bb13a5ecb193f2ae3145294b16a5643595d1863bd531610af1614cd7317ea3833c9b49c32cb98af27e3245f91f2a69b8959370cf254d9)
(br 85
(k 9 26 0x14b0931de5f8959a650c3e8ac9653142fd3716a2aa3151f13723e49ccf13d18f27667a0e23e0de9393740c27a24cb29050ea5ac5aa6e31433c818de0de8f8d915a3cccb02b46f4ac778d911e4fc678b9ab22eca584a8c547c2ecd33dc33c4db3a34c6f13a1a6db86793249c564b515a22c1a6578fe19e4b94307f2cc244d923e23c24426c6f40c6643794b2c27b83986f2ec3dc934cc254568e516a2444e96130c2aa3e8315992da0faa28bb1b212472847c9e93319e4dcaf0ce32c4d87d1b23a88a614322aa83112e184a29b10a92cc728bb5344889d171584d68ad1452563bd053242ec5b432d5527a64864a8a24c4c87f16634ca107795e2b4b089d30255c3ccbf0ee4ec34cd927e0af34cbb0c526c398b50ad1e64fc4f99226e8f82fcc52aa2cc6c8950671de6986997617e729ee0c55943589f2c2284cb8c5a3e18ab797f18d2344c86716a4fc1fc628b515e699271f43bc6c8bf23e6184f4d341c18a27cd332e55c9f9651e623c5f94b16624c5a91f32d23)
(br 57
(k 8 33 0x2ccc5961296644b9967286b58ba55c50887276274d305d4cc33c6f116083a66379960de4cc4ba5611a184728830ee4fc9789b0fe2744f899a0e5282c89f19e52cb193f1962a45142c9b22b44ac831164cc4d96e09d33cb505a46c9a652d452665d86c8b748c1361ec458bb15e6995513d32cbf13f24c19e819920af13a5850323c9386590354c2fc4785b9b22d4659e614a2549397334a5c4a583249d95314a2fc55c9daaa958892e2564a694b14b595452ba26429a312a2a5652c4b8d327e1fca183f96622854d2b1d43649f9730551b25f98d2ce59456869aba055515551531d52309f1652e65f9ca24629e578c91b2478b499e1453244acd94ccf70cb26e40d1f)
(k 9 32 0xa516a53482aae5cc4c96f2664ec6785f95e1de6c87b9924f451c33cb9a663650723e0aa33a828b527a50841452cc3585030665834f46248d2bd03136659230b495e3d8d917e5ac4994b2de3944e89127e2b92b16a1fc4b8b316e9b84acc513622c164a113e1d4468770fa1b127c5799618a2bc65b022de675610bf3644884b9660af11665a660628bab599e12b11ab08e517627c2c92f27a1b21ec1f98621c488a53322665949e84516a5783889207d2bd3707d19e298d49572dc3644cc7b50c2d4a28e52841645a9232641d4919451ca2d44f8379232ec4886c94ab789ba064e9a624617e958c918628a5090729a4f49784388b2c64fc4987f12e2cc5b92b4dc488c2912a9832cb692f1226998f142604378a919224c8faaa09592651c8f8959b22845cc9199217e9b93a32caa8c53ccc8855d3327e53cb989eac2186aa8b513e2665990710551c3bcc517b54c3cd2f09795e30cd914716e4f48398313e55c9f8b3176918bf10733c2b26198b14a2fc97969126818618b314540c6c8b72da6ac728a512654c9f8bf1653cd4b0934dc0592bd372c254c2385b11626e528c90de52cb78bb16f1761dca588b48c498b707927c6795732c32c5f89f16622c528b89911b21fc4ba7e3944e85d9862dc67a3e1422bc2aa5789115a284b297615e6285da3e4ec998d919e29e584cb3dc8f))))
(br 153
(br 72
(k 9 29 0x25ec8ab249cbe96b2ee7193505b12a22c3b9a640c4984d89536c33d450d32cc58c730e315e478818cf1b623c58d775344d45350527438c5994b20a40c26cd327c5dcb396523e40c6789d19149c47a1e21aa389386d8a333c4586193b1162bcef12615e4d49e8a50c32d50313d19e87838ccf15a4b8718cf15c126b796621ea28b78950ba1ec4f88b1b651436ce312613a568b32ec33c5a8e60db2bd6306709d1dcd30c312e28c478a53065341dcdb0bb4bc93869aae47c4ca1a2c8678a88e31653709510d4d4c887520a2944982ca0651434d371451cc644ab1050b2719b228e5c4559452c62a29b8a38a38b240c8f90f33c9d9571a6658a884e8a39c65658533224ca19352aa362564aa8cf28ea285789714a23d37137684164aca7a1c6b8871b22352274818932ad07055a6a544a693d2aa26a868a53241a69d87f16623c4f8c8859a8a27c4c89b8b2678679de19ea38a51c67b82e6c89990de5f48788f96538c25c558f755455505534498a19b6146458a50b509715e6a4518f70cf554829c61cc4a8a517624e2982b82b34c458b616a15532ccf14a4153706592711614c8195d3420b4be8971de5545512611e2e85588f14641c67976294b29055142ac414cf4f424e6d91f1ee4dc5187543432c679051de1d4aa90d32489)
(br 82
(k 7 25 0x57a1e28c5487f16a364648c50ea584598bb0e627c5c41ed3b38c41cd30cb09f38cf70f712630c4fa1a1ee38c5996f27ab591f12b1ee414b717d20a9383d85d97d19223c62b0627c2d4cb16e4ac698e32ae6d89e86c9a62ccae9651a138c434754dc2d40575cc631662768289b21e6986da4e24c8f85da0e1b63b87f06f40c34c9711e3252f)
(br 62
(br 192
(k 8 24 0x5843b8a38cb1ee9d92726e24eb586591a2060890a61190312641ccb15649c6189b60c43c4eca30a33bc9f1522645987712a3644d84111e274b085d0af0d92742d93720a39847a8e40ccf0678aa4685585499e308448679de22c558c30ee40c718f749c30c30d031de33c829920a33bc718cb2847b0770c627c58c3b0e312c0b47f07f15ca284507f2cc32ca6a6e13e4585b8c219e4e81e8cf15e1dc4685713a3d853c7730c41cab16121a1845d0c30a32dc2b34c4dc878d9186594939071de674b89832c25552b)
(k 9 27 0xaa2ceb2a76254959993a2544868b73621c6684558a10c2aa2aa9d10e308f43ccd8678a341c2bcb79563067b8a3b0e306458a384ea1e69887a862aaa785ba5649d6116552d3510f0750aa2d6b096f554c189d2c623ebb8b0ae66359113b2ca6c8698a88d933c4ea5e1635946998f1265ac5b9910aa4bd710719071c4cc95116e4ec38d2f34a684208a126a30ac8955107107554ab24e828665551996144798a29a1c47b9876c4cc8d91ec0aeb88f720e1dc229a62dc469051854d4665c52ca19634c63ccf18a2dd9d0cf07126c9a94711e43487b0613b6c5d11851046744dd052d65c4cc8a3b0a4bda1057b0a6844d8a911e2dc6187713a594c909795e24c0f72ce58cc394b342d88ef61433d35206b589ba8e29a69862a76306649053a2594891270cb51c49ce316624c33cb710f30c32c9d9ee36443cd329e41c34d4b1832ac1753758409b1c6d09071674bd3b5541862c25b9652aab5a560e23dc938ef25e2ccaa86596e2ca8a2d43dc20ccf16614623c25eb98ce26e3f88d12a2d4a5865a1e24c5985a8cf2dc41c3b8b32741c6559863321995cc8794733c548b3296418468b21c8718f72ca274a5aae332778a38ab8cf2aab29920c333c2bccb1524bc598b71de38cc889b0ee28cd908d10f49c29aa28c89512c238c818c34d46c83b9031d4584b52c6678678838e62cc6c8e30ee5181e8a93bc6146c9ee0e22bc1c4a33140cf674a311a15c5905499e274458c30411dc468ef112648f625e07628a4e9370b6678518ee30c5b87b06795e41c7b9561564488b0562c2ab81e8b713e4dc4b0ab32c2ac8d34d59))
(br 172
(k 9 28 0x478839861852ca33c658e530c114530c331411247a8a555830cf6bc5146f03799e9b85786199e275cd1c655c23c658c300d514628952aaa6824e6db062cc518d923e3dc978e31de3a86d8e308f30661867a6eae8618b09c65a823c718b305a55c7b11f60d3b09a99e2249e95b13e4dcb586b23e5dc978e327636c7b94316652caa9560322b4658479b224c2893b0f61642085d14538c519552ae314ae8551ca1c6154728890da254468b3a6e1969a90f0f71964ed5505532243c9b8db2742744a8591b232c9b82d1765344688923caf0ab8f2224b50e44ec9726e56c9387716e5a83d93a1ca1b86794660c8788b0d62ac228b317624c2ce5789baaa26e43ccb1261dc9d9571666d8578cb19e838558cb3dc47c5d95a1562ec23ccb1b65545947132423c4496512632c4a8c78b72d62cc1055d1ec569570db1c632d770934bc2ce3d8972aa9d8664cf1c624cf71bc32c4d5b116e6c8e61522744688914514c3894312a06a6c89d96627ab282d0ea161276d89ca2c25a95526c0c32aab38ab2bcb295d0779c65a897aae1c61fc448793142bc5701932c46829a6e1de0ab1bd6713a25c3886b1b630c9b0389862aa379b22765c42b85513b514aa8cb26e60c590cf50c32c8b10f2ccd3)
(k 9 25 0x26ea699e23c509672a2414aa99e20e4491f16e43c9b8f70c250c2c95724ec193b1c63225bc938be89718649c7b8c1aa28684353b2844349309aace49cdb15b2dc36d37041d912ad0519b2ae7188212663c2aeb99b638c9d8be93a4dc63c9d93712623c958a6a1a21a554c520a61c4eade2c6bd82ad8f34a2dc5988f1c65bc9b9053325f5676a42b68695723e34abe93528659cb788f26e137535835dc5340e6c296f2b615e7191230c598a120a59c1a61a67b8e32de2de678869de544b18c295ea689ba0a208598d8b224e9435ac5bca198520a43c4994f2b655c5b97726e4359d0a6882b88ab8828f715738d555944ecbb8bea0e5ac3bd432de2d460dad07bb0633cbb96b16a879270cb1554ec274c309d6649597753cc68aab0a56ca595707b59416937372b081c6a6912584a1813631a6abe871b3a5c4b295751c40c314db09d14218a6d8f61462eccb10511443c931b21663086cb0616e4c83d9160818f62ec9b92f33c598c91b61dc5089339412683a7629e1c69d9ee29a2e20aaaea8e36cb299d14d2ac9e87190d4bc60d0517321a5849a99e5542c2a392f20e59c879554ec314678d328c25ed88978c9394434ab10d33cae8b895d362628b08aa4f4675051c55546f0b7089156414bb1066bc498d911e072648cf181554164c18698de434410cf0de3888a09533c992bc2ac43c6d95e15e7b8d91de41483a5617136c7786594d035324aa8678e22cc7184498a15e4c8679de3d8bb03b9472866784c9c6314449371961ec5587f12e12e5783b9b6698958d91ca274778d3176508718ef19e32c5d8c21a6459360db2baa383d9c625ca1869a1e21ae285930629a25c82a5626a2ac71871a9a415272aa16e9e843d4729a714a193d2565550730d45)))))
(br 167
(k 9 26 0xbb2062069ba7a06f4f49b98d14a5646c9a60de38d9708f16338d4709b28e3e8c196a1c6ab93b03ea06414b39550718e26c84e8fe2ae4785a9764ed511052a6ad8b98678c51765ec37ae24d43f9372aa3650d06790336c2b8b3136166378bb0cf23c7793b21a4b87b85fa1a26a9d89f25e51c5a867867a1a324f30590e6818679033643dce50b721e434ad9863144ec6189f16a6ac9e8e51761dc4b9355bca58ac9960b53cc618972ee2dc5347b1762d630e8193d12ea3865a7e4bc2ed3b0cb1352dcf715952ce347cb089d9052aa2b6a98544db4342bcf32da0e35f52f12f1b2a2881b0612f60cb78cb20a604799614dc18638c81ab6a68a6a7e0f32bc32cb703e8c52bc552ee1844c8d30930c52dca11812b44dd570b725c778798990de6c8274c918a32ca98f34ecf74ac3dca98a51535bc8f9872b62a68796117b1b65bcb08f72d656c6156956440d35072aa64d4c298f13e2648f89d1e6b9840ce34bc364ada0a1895a4b7a7a2e62fa8193d1661dca196f13a55c6ca8a36254c3dd4d4dc1f5470b995926a1ddb131e3bc878db2ae3649ba1a31221a54cbd8f7192b690d34e54d6f0f730ad498d20643c2bd5b2c628ab4a9a29a1e627c6d8772b629ab790315b5a56d30654d471532d2c88a38e321ab0851ce53646143957d56461430d4d1475f42d50d3221d46492217d60c2dcf713e56d2b14d3223dcc294735e61cac8d914528eb9a6a3224dcb0a0a1b63cd5760527)
(br 181
(br 97
(k 7 26 0xe31dcef16663c5697717e16f3bd2716752c49cb718b4aca18534ef2ce5f4aa943296a282bd6514a544a5a0a24e86893a6a1572ad0305fa068793b0ef10f3cd5308790349d61038c778e249c489811428f9b72ce54ca29612064d54710f2ce18a93a4615e658939b617e3bc48d5734c40c8f8a32a21ac4b94b1de32c5793b0ee16140cab1a638ccf)
(br 69
(k 8 39 0xc591a5f4b28578ea918c50ba54cbf12e0fc2f8599325c40a249a9a2943146f09343ca184e93e28c2545796e7b8b520a18315643cd920a20cb994d0b63144b89f34c7987b9421ee9d834d773225cc9d8a116a9a85f4798a52b254d572965b4cb8972c261cbf9350bf5dc9b94313e4f49d8a132417e7b94321e938918a695d20a2d4b18f3166244ac94327a9393b12e0ab13d32469a563642e86f1665644eaae26cb090f16e779030bf36c21e7b8e326e3cc6d90332c0c554cbf16a50ca58d313e1a69b8ef10f4d46d8f32765650d28e1592aca68f315e25c9a8b528e30e20ca58ab09619c3086f1472fc3b8799b217e7293514d1ec254b514728cbd89738c27cb993d15a51c5a8558af38cef2761962949b96e1963cd0f09f1962fd030e31471c43585f27625c518ef1e62cc508a52751f)
(k 9 33 0x9b814634c52b3262b420b434cb720a112aa86d11f1dc5985b8822aa26c6997e11a535cd1a1244685b509174434d0d145364a889b8c528a33c208d90ea5556d05447b1cc9d852a1a1fc6c8912aa2c9711830e348c9a93b29a33c5588f98b28658c778b334a48c2bcbf0e334c9396f21aac8911b22daaa871a0ac889390f28e4ec818a50af33d6114528412223e579c63cc6794520643c699612a6434cb0a312b23e1dc9b89b9965789d21a1de55857a6a23ea590f11f40c4ec4b90f1222952f1372ca28448cb709d43c4bcef28e6982dd23156b082fd5125e2d2564c536c3cc6da4e2a638c978558f31c6296819121c647c9110f4ec5f85189532c0feb694b1a924477103316b084ed6d34c47c489de6796a4dc7b94710624c7989f0b250ca59451520f31565792a3145a97e43c4bd0d0d92cc4149d12e1ee518a10e60f723e6287d2dc2fd0305a97e6d86d85b8db2b6274545674bc4dc7f12f1bcb78ab28e26c9a9430a39c67787798a12a2bc4d8c528651cbf14543cd30bf1de2bc514b749c13a918f315617e5a92f0ab36c4b8a323e1cc1e4554bf38c1cc6c96e2f89e85f8e324643c9394715aab8819260d3104d90d32bc2cd1f1653227b820a8a28c9115b12f24e3d8d90be594b793d2c64dcaa89ba1e50ca58771ee1a10a28463e9812a24f5832bc52c7b9375b438c1c68f95e0e286a8e24e15e3d93615e0fa819a619149c49c7d54c1d4c885aa3e1f45694524434cb78ab28a9d99e4c8c9)))
(br 97
(br 195
(k 8 28 0x2bc798c50bb2d25cc5d95e3ccbfab233c5b9c611e878b29de0af54cc78ee36cbb8bd8d93365dc3b8db4d459854d6f27e5943396d2842ceb09852b681862a7a1834343e8911e6312ad90351c28e798db1de16d431650e317d1c5511514343654b2b6296434410e319ed08b69320a2559892aa2b2d481f4cf4d45958f1572b6c1855caa9652da2cb022e64d4ad886b1250caa98f21e52d911472da50879ade8f8778719162bc9f9691965dccd98f2ce50cc18f321e4f4b78ab20664571064aca4f49aa0a34c2847187d0ef2bca88c51b232cb398321e40c274db1573cc59838d531664f5270e34fc86a5610d47ca383bade52c9a8db20634ca99452ae2b683a7615e2f656ca584395a28424c9b19d5cc56d070932dc2bd270ab1dc23c5596a778bb10f55c6c93b1962a647c22cad9de37269d272ae52c3d9c61de2ac71a561560af2acef34d23)
(k 9 26 0x718338e324652c438a8a1e4d4a1891ade2a2b39de25c55c959430a143c4b93f41c59cd90579c69382bc959c6c189196517e41c5594b13f24e52c9d8e538c9a8971462ce4eca89762463f88392636426d8323c5c45ccdb27624e41d570b390f36c4b8a31762768398b69cb4877a9618c24624c579de43871b065349aa8e12338ca385b2f628c8799612b2e671a1a1672bc5b97128e544b28bf1564349d8cb3cc2c29594b28e51455a0618b3bc28ea58bb38c38c9730628c62d6f07f59c25d0d1913562ce919bb336578a58f307f2ecb70ef4ec2d2578559c650ca593b2ee2b45b9962fa878558af40c2bd2747c62c5dab24d4a299138c8f96d136b396160c8695113f206284498a55dcad87190d54c55ccb28619e534ef0e34ec59c599431420872bd1f29a21a6796117e79859d7d51c1bc2bcef4144d5551470af3bc51857a4e364ab8bf9963941c69f96f1ca5843d89b14a2d4bd9272fc47cbb0e551459a4617e21a939b62ae47c5d8a12a25ec7794d1665b8498d90fe47cc18a51e633c81a1eae815e919672e652c1f85b28655c9a81ad2328e4d4d930640c3bb462565593b2b633cd3))
(br 174
(br 145
(k 8 25 0x17e23e32c1de2d9c654c9b96a1b47b94511a364568d89590e2644d4945314342c185f8bb2ac0b5a92f64ecbe9530bd8c52fa1eea1b4223c50c895145f4a98b20e2515710e326c509550e32aa51450ada2da47c6c95b055082314e36443dc3dd830f62b2154e321e54d511371b63bc7992714634c879222aa36c6c8cb11e1d45aac245826abf8771222d4518d95645bce882d20ac8955016aaa314a89c55b493b322cc5f8d30aa164bf8610ee4ec489550e32d46c9b111a5bd850756d4564b88b72aaa98d08d31b13146c8771960e2c29270c551cda8b72da5c54516d2843dc939370eab08fa1961ee34c9f9472c215eb887717e4f49390538c38d3b0cb3643dc458509e628c3b8b31b239815e439c6514878f70870acb18b313610e208490aeb78478d336c36cbb13d196a987988b4dca5)
(k 9 34 0x54c122614b693d28e6789b40c528a19b61b656cb990555c38c770cf2cc2bcb714d16a5d83e959286584b795727a51c478bb1161dd0f0c5284534b990519e7782dd7b15636c5d9e61ca414d90ea2d4398a51e656456c7d2ee6c4bd89b1661c66993d2fc5196713d25c34c9f1424ec2bd271760d94d4be86131a12cc193d15b4eccf15b0fa5b8d496d362778d08db2ce8183e8a55c428a5787f21e2cc778719a633c6d8e512e284564b52064f4c518532e54ce89590de5fc8687d2b62ecab93d2daa3a5e1365cc4596514a56c5096d0ee2ecf7044a6e56c6d8bb2fa5549d8b554465872452b0a35e2944489d922534559d12ee665d907b1163895527a0ea041276ac98a30a32c7d16a2241f4b70cb2ec6c86dcb533c7295526a112206678714bda119d0c5b3a1c5590d94ec2a8e527a4d5b10f30bf51c978ef16e3146793d18426ad485a85ab3a4f49aab22943885da5e2767b87191655c6f09a9224c8529422a2052b4ad8ab2b68c78a529a4f44eccb12f2de25cbe88b24e1bcda97e116aa8979ca25e5b93517640c6c89913509dab23329a9c6434378c52da43c4bd551ca67b2218a2dca695934a51cbe82948b21e33c48877132868e55c51f))
(k 8 22 0x4b9b62fc838f31de554a890d56c559912961dc379351468f86daae19e5d8798db4ec36c5b85924c36c779421672bc55ac208328623cc587725e26d2710e3149b8a127647d0316f15651cd30ef0d316e5788f48c4344792323e5288f8cf32c13a5d8bf1e612e868579de284818cb4acb6b025dcc68a51121b660d733623026450d1596849b8beaa656ca5834d2f5445b4a111f0cb2bd5517328e3065a51f34254d6516d16760d611572ca6044ba5612f2bc678db14a32c5da7616e34c8f94b24e2ec478ef48ce3)))))))
(br 154
(br 168
(br 149
(k 8 21 0x3ead621c3dc34c7b9769d88d9875cc38cb713b2e459436d3b3240556054f2de1ac59cb592f15611c9729a12ec58a98d32d45ac64ae64349d8ca93b2ecaf05b96a5bca78a29760d45990d32c2fc2a8398bf1962ec7784c9c64354f28a302489b232a53d4b07792e36c698bb0649b63bca3abe2e6308752962645590b4cc1968392f1668188784e95e2fc69b16378af1034ec2090b674a9857a362e50715509d21c8d9261765b89709d36c36d671c64346c8cb2962ccc3)
(br 105
(k 8 25 0x156ae86ca963dc5294506143c64c730bf4dc43cbb0d92dc2fccb07ba769f8e515541c678c32b2a78a50fa5742b87f13e2767b89da1e38c25caf0af15d43cb715615d3dd3f0b732c32d074cc1f45790b13a5343094b2761963595551c4cc338aaa7616a8794b1961964dc33d3b1c65cc7795b5744ec8303795e5d866d330e66c88687d30d1b0ef20e21a87859a6651cb183f9072fe43c729671664e8a79222c69b84e88726e8d8b095629e21ec397f28e5acb18971162c6999122c22664ec5597630c4ca8ab2851c0a61cc6d554458a30c24dc4e90f1143f8ab12258c43d231ca294b91472aa1645d93d06b14d2f06d8b328e46c3d83599e2ed2f2e656cc588b2c230d03)
(br 61
(k 9 29 0x2cec094724666ca797b2b657421e678ef0ab14cae88b1866c8a7a1617d1ca58caa8cf4cc3990d2ca2d46187d2ba6d87baa60e65f8998cf0e68387ba6e1ee3bd6f05a9763dc930ef09933d4b0f720a309473bcc989b14627c3989735e67cbd8b510733c3dd4f29643428ec5b2e0ee3dd870ef2aca996f26e2cd3b0cf12671833ca29550a622ccd8a997e578b91562cc2bcef0db30c30c5d92627671833c8795e2a6499ee56c33ca98b313a1dca58bb58c3bc604f72b64dc839920e6176a39b215e30c718ab1deb3a360734cc578ab0ee27c4885d8f70ee2dd670b722c1cd3b33651c438bf13321e838c313352ca9883ade4dccb1612b25acaf8a30fa204648731ca2e41644499e2ac7191b1074f44395b33658c5993740c176818a795e62cc893d14741c5b9372ce24caa8b54bc186325332de40ca78b52f62366789f15f58c59ccb0e33943bd8709520612a779870fe434a7a1e146325370c915516a46ccf2662e440cc303d20632d0f0e35bc40c730af2dc51c324973bc5744b947364154718ab13e4bc154ef1b232c1bc6199e1cc5a9232ed9905d9c61763995b0fe32c558af14a2e4bf0679768582fc3e85515a21d5d0bf2d63988787332ca789927625c25cc90b50e6309ee10f14740ccf1de21e5b88710361c51c528ab21eb184fa66206b785b8e614638d37216246364518e526e4cca793b16a7b8818578e62d4cb6bc2e6778819c151c1dd0f15619e56867b4e1deb388910332c5a8659ee0cf25d3d05a9969b8458bb26e32c9788717230ca397e28e25d0b2451f)
(br 72
(k 8 25 0x9d2ed0730c5dafa67a061b69d85331620ead8bba7a5542bc2ed453bc1dd0b0cf2ac30d0d10f48c2ecaeace1b621a274c31662245c92629648c4790d32c1de498b90e642c5d90e21e5f93715b1762bc659373dc51c878f726e2fc2ec5f9de6c8555070bb36c7785a8cb2fc51c5b07727420eb995e196b38659793dc554d915556c56d0305aaf29ba363bc77192394b194f18743cb5861a76534d3861a8e192918d913e19c40c27c3f0af2668d96b0ce176598a313d2accf0c397640c8917732c112778c359c2e50d08d99e2cd370b51b225c5d9ee09733c30ca342d1f09b8fa4cc1f51f1de2064c84c9b22d433d0b13341d2f)
(k 9 29 0x9d9de28e53d730b715e4f46755d43c858e30af14a8389d90e2363e84ccdb1cc33cf70af2fc1b62ed332a630c9e8ab15d35654cb52766585fd7320e2665750f0c354cb48e52c6555650af0cb236458871866c8529952a6b7823cc310e3dc5b87f1662fc678c22c227a41d33112514398991071f4458ab1c621c598bf40c33c878f714a1ee16a39996266818ef1ca208718579b632c9e8ef48c43443c7d1caac840ccf10351c7789316e2b4b38e317e264918e52e41328d85ab2a53d3710317297818c9d94a2ad612aa58ca388712e1349b89d12a4344dd9d2ca5ac2ed792b68d8658821474ccb90f729ea28399331f446cb2aba0499b633c5787d4cc5f8cb26e5bd731070530ad30c6d84114a51465a662663586790e3945f93716681887ab219216c65a4632a1ee2ed1f28e1472ed3315957432ca50b32360ab4cccb1b6818a38bb0821c45649514a618579450aa1045292e27412eac8a52b42bce510b06d15a6793720e23e778a512628c3987d2e43bc878f720e10e39a460cb64c8f90f0998fa818b31ca3dc5f8ef2de103274c309d2ec91992cc8999951c64dc7b87329e6bc9191f0551bc5f9590c31c4d90cf0564a35746494f16636c5d94514a0fa40ca79332bc6cb32206b7840c7d2d64cc732ce2064b8cca16206878a7a0e0fa778614bc39)))))
(br 176
(br 105
(k 8 22 0x17caf2ba33cc1b022469d8ae93b43c5749d8f25f42bd3f1232d62de87aca5cc4dc8799621e21eae85da8a33cd916f0d92ed690c3394a3855a0618b1ee6dd232065cc678db28e19e51caf106b189f80f5233dc418e519e51c819692c65a87193b10333c9f90f0cf36443c5f9070bf5bc818cf0c3605471723bd1b0a394f4ac97014caf2ec2dc57a0e42c3bc9f0c61e413d0f50f21638d5d0c315e4b88d85721a678ab043d771dca389736228d3b17320e33c2ea7e12e53c868ef15e38c4e8a51566c85d89d0b61ec4088b1121e45a8b30c20b33bca50fa5f45caca16e1365d99603099e4d95f21e5144f8c087a2dc528cb3dd33)
(br 149
(k 8 27 0xb18a91b228c599a113e56c918ab3dc3dc8b20e42c9e9470c3a8a4b8a79b60b546caf96321e36d690af0f753d6f0c93bc53c2951b2ec42c2fce327a41cc78649ee3bcb98d949c284aa8b192716642c6da9e41c5a86dae617e7186490e30238c7d2763085d85d99651c14a5da4e1422bcef0b742c57cd915615e32cf715f38d3308b0fa2ecb910740c2665795b3825f4599730af41ca99551ab51c8585b92728a48cef14d24c20e998be24e3f849d7d2be48c498bb14a5945c99d1665ecaa94553c206999650fa36c5d8932362e4b788720a5a50f10f0e349c8197e4ec40cd910732cc3)
(br 61
(k 9 29 0x11b2bc38d3b2f661c729631921c65b89f21616c498ef0af21e36d2703e95e7b84dd1b2b6564939650ae2cca193d18636c8590528a33c7197e2ba2b2294a292330cd912719e38d4f10f32c3bc3bd2719e5c8a38cf90719222c598bca1e63ca795f49ca19371968182bcc315f0af43cd181f4af27ca194f0d95f4818879666799b0f738c859550cf1272bcb38970ea6d85d8b91b633c619de1920fe678648a236cb70679ee58ccb4cc36c30c1dcdb51c1f4cf10d2a416e6d9960a249843ccf364364e3057aaa838a386dabe28e678b340c558868b310e05f4cd5f11e2d6e08a1156574c898b0c35cc33ce320e2e677a4e15d0e619e294558e52aab595b33671d331767b82aa5499e25c5d85d972394528529de41d9d14f28ec78b792717e63c6589342c5e4a395f54c1f45e4c35a430d050679929b851d030af36c20d3315b2665b8b90c338c4ccef17e26621e619b21920fa678bf3dc414618c09b661c9346c21e9395d2aa58c5aa46ccaf25f4869671425ec2bcbb3225cc598ab0b55948392736cce9730bb32ccd8830bb1522d50f05325c55853caa99e32d070791962ec5c94220e2dc878c299817d271964584585e52730d3d061a0636d5b13342c718bf061849147434ad8b91562fcaf0f225c309de16a9b87288795e5553b08b0b74cc858e316619e6585b1767b8704c328e2a4718db34e58c5bcd496a42c5fad21de36c6192610f1922ec9393712e19245905106578498b61765088708b2ba5286d96a1426184997228e36d030cf38c1267b9732fd1b05788b0e657c5b9671661ee308a51969988718619e818bf1c66c87790f1761167b8b548d83)
(k 9 29 0x11e1ccaf20e998550e6574bb1062ba558b314242c33cf71c621e28a399960db32c5d88795e5a86d8399423085790e2be528998c92e42bc57d0309d2bd335944cd0720a21c5589999e332ad893aba54ca18a7a8e38c61d4510332c859860b533d3717b0e533c719371923dc3e90b63c336778a38ef36c25c9399e57421e57493a665b8a6ace28ead8ab2a642c5fce318741c9bae61ee29a36cef1966749319b081a0ede8b317259caa8e51963dd3b15b27a186d4861a8e2a47b96316ab485a8b988f16e27c8b08f2ac8597e0cb0c336d0f12e20c4986597e63c4cd6514749c5593708922c41c552b60ea0aa5a88b106594e08611924ccf71de1472bc9d94a1b6b98998ef16a56c618cf2ec22cb90a395e32c498f71de2d49b95b38c33c23d5b1c62fc394b52764dd0346c29e4cccf1de2dc7190b1963dc9b89985f95d26632cc31de4dcaf099916399b21ee16a5d95521e2ba9e85d9729184a84aa8a186528b3ab21b627c818c90c32743f9652aa42c7b8fa2065486494717621c188c228a15e619034ec5742bcc36742d441cc324c17349cc316627c9e8792163dca11272b42d45d87332c0a39b6578a63628388790732c598479450bb0c4c30af1522485292e19e5a8838c23dc2d425c613bd330b3043a064e8e52c638c5797223643c5f897276554a18cb2164cca39371ee3bc398ad2ba294d907d29e9185f87b9471f415f514a19761f482860d2751c568e52aa28e8799530c6c8d49950552d4cf081a4eac89b90f14a2caaf8bb12330c5aa9e1871765a96b13e324829031862b4cb17703e99e5785798642c25cdb0cf07d43d470c31967188794a5741032bcc30a233c858718fa93843d273bc594f71032ee24e6c8970cf3dc32ce31cc0aa5782b50330c718cb2ca29430cef2ec33c658bb535330818a11c4448811463945786d0e31f4b966439))))
(br 188
(br 192
(br 105
(k 7 20 0x555070bb43cac94b4cc2ecd92462ac858918cf38c3bca7ac626630c0aa9988aa382ad0732c2ac4b9ee0ab1862dc719692ba124a38cf364611331ee33c46d4715d43c868fa03d1c661d5d1162744b96316a564a7a6e17e3dc878af19e398319071325acaf21e2ac618ef4cc828e526e48c3e8610e638c8597214351d03)
(br 61
(k 9 28 0x57857a0a11228cb523c8b13e08f124ab2bcb48d912e24cda8e328a1844e8b309f1924d817e8f8cb2063a98611630c6d07b8e622c22cc30a24a85788f1662fc4d91a2a81924d8aa1232bccb15657cb29632aa574154bb0952fc5a8c31bc19615e478b312a61c378bf13326c274c310338c4cc45a8a2aab209d0e330c678b50e340c658af06d58c2ac891548713229e2668f8548c399e87847d4740c32eaea6e29a83843ccb1067b8b190308943c719070ee2852715f10f2a45790728a3bc6d94b1965f8b285316622c619630c261c4a8a12aa32e8189310f3dc558ef07538c3bc8313a8d89385798636c8f9030da1cc1b4a919618465c9d146cd83a8cf06147cb48869861862c8893242bc43d1f1c6918fa0c22d4619593a22741559939419e24c4487d1662acb599247cae824cbb30caa85da1e28e5184590f40c858679c60cf40d631552642bcbf1ca5c84587d0c2394438ab2ba46c33c6c89b20e15e6494d12a99826caf2645a8938ef30c19ecc8a1a362e665d2726e8185f8aa9b29187ba1615641c439472a64dccb14f2e611b1dccf146176448b193e10e559371963dc1668d97e48c33d0b47c4cc7b8cb23e2e4918ef24c91)
(k 9 24 0x24e51c28e6597e1968f8d912742c43432d074cc42c8397208faa65f94726e0a2a79072668181f45a95e24c25cdb0b52ec36c8b08b42c728aa95244847c8d97e2844e8a7a4e6a483886a6621cf707d1272bc298479de21e6784f9ee0512bcbf14f21c114b90b939446cc35142fc33d1b1553642ecf71732864dd030af1862acdb21619e2f636d0f09d41c4590d15f40c5c98b0cf18443c5795528e24cc30a619e24c459ee12623c46cd93bd330a3a0e2069383b8a98a932c6d899a0653ccf12714c32c931272fc2d68d9ee15e19cef2163e833d2719923c8696a17e32c2748d90f0892062e44e8fa4cccf11b14c49c6595621ea78b59ee1533dc932168f89390b0b53dd2324433e8f872a4e3dc47d4d2d641c1d430cd399b20ea39731263949ba361165c9c607a186274418bf2accf4dc8384911b30c5a82f91e1cc5349d1d4910bf03420c450913dc2742520a0ea7188296e28e20c951ca16a028a39431224ccb79072465fc87a8a186394b90c328499)))
(br 200
(k 9 28 0xcc8722863d9b52fa434a523652c1ed0f13f34ab294d02ec65b325286595217632c9f15643c8daba7142fa24e819ca48c9790d23625e40c6797642c778f714d2ba42cd2a3e3a260c9305fa063dc5fcbb10e5285d9a532c1a554d0323e2fca794d2fa574658a6a362a62690d43c19e32c52aba5944c87d1ee695d51cb29a294e2b9215306a13a878510c35bc4687d0e6d29c92fa4348d94d3a232cc924411b2dee88731ca25ca59c92442696521a21ed28e31420e5664ae94a698998938c302e89d3955f1960f4228a911a2ba5d8870e21f40c4c9123434a538a46c53465a9641421a8f847c875bd0f6c419613ecc89d2b252c248620642888719e2ac3a90f0cb0b39275748f1266c44e9c536a5f4911925343e91b3922a84f57f1ca27a4fca18d330d6913308f9224b87323652cae8e31425a42aaaa0672fc3b95b29e3bc919072aa27c858b710329e2fcbb10321e678839a61ca30cce94f2b6554e30ae99e32469867969124ac89992253caf061b2e508519830f634c718a116e294aaafa07d1c620669899574778c91429784c88198638c931de3785d0c62cc3e903192054ce877aca094e290508a5a443c8b13210343cc30a79de4f87792629453c699ca27e71827dc50ef324ae85d28461c42d1f0e6aab325c82fc2fc2ec7b08b3dc65a3652c9f830d9b49c2649b0f7284206679a62aa97832c8f8ea264b50d338d6926653c49ca506495520e3dc719a729a4bc46ad2294bf94f0e49e9593aa67595)
(br 216
(br 72
(k 8 28 0xa7afa11e4398669c21d4d02a2be274b50871cc57c5d66c57c510af0a241c7ba662063654b19b48c31830cc92ac2a4cf0b506a1743693e0358da2944686a459c503b8f724e2d44586163c3dd1f1b22a8e894b1f45f459ccb1261dc818d923e4f4a78a5aa621c468bb1652063649d153192528a996a19eb7817e5da8a0ba5294b46c294c1a1abf8990cb0fa36c779331531dc5658708727433d6711f2667b8b29875144cc5aa1a2164cac611f58c938c329a28a5d94b09d4f4950479b613e658b19ee5341967b91f32447d0b10b34c42c819b22064c8b192a9b833c999ee42c6195d12736c499231a646c8f85f89d30e564a18ab26e36ccb89b29e1b69e94526627c838d340ce5047a3e24e34d0319621c3dd1b10351450c25d1f33c564950af91e6c86791f1ee9b88f8f716a8685f8cf2ba2d4698cb1cc19e61cb52650f)
(k 9 25 0x295a72662d4618ad8bf1a73dc7194d2ba3e8af9ca206e086791242c26ea2ab249c9987f30e3dc8d8452a42e8648da1844e89916a20c728c31592ec3101cd8f2bccd8b51ca5644e96312e184550cf1b615933d032ba1925f8a11691bc2663e9692b2658298af0de5a47b9592ec2243e8a312a284658610aa5a840ca78ab10e33cbb0c9514c30b48b560c2a9ca1c87184a99e1de508f716e29640cc317e0c90d4528051de4f4618b497657863c81a6665833c7295e2a8f60b19775955d1ca4344e87325e25c4f5030731dc33d1b16906d664bb12f2061dca5ab22664dccb0c26983e8ac85aa6e48d832ba414da97d2d22ec72871864b0630c324cb061b0632d032161927794a6651f0bb10e274155590b724e4fc818f71de46c9b90d17eb18ab20a0de678ac9860f7294e5332264d902d4cf186614af0cf4cc5f8a928624ce894f09999e30d0314f26e6593d03e99e8f87b90e1968289eabe1675149b9032be4f48f85499ed484347d0f75141ccac8cf4cc2fcc30c36140e96920e4f58307d09360c610193650f))
(br 105
(k 7 22 0x30c28c50ca288b2ec4c86c92e1b2398a394540c910c325e9e8a1574b29072f632c244992fe30cb19ab1434cc63d55048a8a3b851c915cc11224839862ca93d1451969182a87d17640c7288b1865c82ac7d12e5bc4389913d1d4aa8b91ca50b321ee51c9b8b916a1f483883a06a586c87d1332e481850a5e6549e84913a434918c20af5ccaf94713715657d0312e2ec4dd4318628e2943eaca1dea590b1ee28e6593d11636569)
(k 9 31 0x58cca861a8e0552d5551722c6998619334f4574ad8c35142d45147d0550cf2aa284b28cb1f44a89d6642d4871451841caa294b27a554a384930c2beae94b28a18c9e8a3986286b285a90e528ae8bf09f65451cc31552ec8789d1cae88998cc8e530cb90e42aa515696a4514aeab20c338cd90679932feb292f28632c8d867a8a2b2c193d2aa05aa36aa8a50c252ca2ade159695630c328a58c7d09b11f2361361f44ba8a678530ea2cc33d3d11b27aaf88195641c49d0b4cc2e42696306d5144a90b1963644490e0ef21e67b3a2c64bcc197b24e4f4a2baa09b0c32fd0312608f33c672864bc3e85306710333cdb07342c1b635281a8e59c8585f8e6514559962064f4858518af33c6ca6e1465c8338a31b277aba1b26942ac8d99647c5f9ee4881225791f07d38c4589b16636c859731263645bb063066190f1ca2845ccb51052e4991b64cc3999e8188715642c5292214c9e9071161227b85d9de284718b71262061cc5b9070cf43c7b94b24665836c911ee38c879551ca124c19990916944bca50cf2ec29487126414a908f9892462dc938db2061732452f26665c718f757447cb992326643d9d2ca4f5d515914a6c8ae8cb10e2ac6784d0b519e32c5597d244da9d513a5543e8aa041d335559965433c5285536a40c3e90d13a5946105a99e564c999d27a2a482b520e5244a195307a4344e84927a38cd28d92641ca51cc199b29699857b1e49c9190307d4dcad82bc7d2fc4149951414cae88f10e254598ef1ee2dc7193d13622c5288f95d2fc498a109936465ad22062ec8786f0c2274458e314228c528e52e417333c829836241585f97b31ec98ef2be434918508d938c64c46d270fc246a9b3a1b2a18cb0cb2be2e6779b6312674a18cb0ee838729691436646c8be20e4149330c7b)))))
(br 172
(br 200
(k 9 21 0x5c8bb66457a6642c3eade69c2ecbf15224e6d8839ca2de7b85596a32c49c3dd0f54c3dd230e5246554819c62e6868aa97f21e4344385296a16a2ecbf16613a17e528410aa13a2c8b51462aa3b8b330c2ecaa97221e16a6d8fa10f5bccb15d29e5946d93317615e378999ee21e6590d27c266c195a1c94b093aa6176998d89ee3bcaa8479b12ca604449920c93bc7d0cb2d4274729331922b4d8808b1653cd495533c19eb995f1566a4a693f0cb2be879550cf17632cb50db22d9916f14f33c32d3331609f32c530cb22c33cef20424e8f9232164cc6d86711f276022578771762ce729555bc5689192620e6598627e1b69390f4342be33d270ee5349d9550e62ec568930a321c4b8e520e42cb9244266b79270de1f4458b52166a4394cf1ee336818778cb206a994b0db2ba24c9da460c949d0d0e538c2bccc8999ee3948392f2d2aa8a9877a3e2863368fa0648cc58b79b610740c5f8db22c2d633d533dc3dd0d08929a5a881a5e2de65a1e3d8718730af2ec3e97316a5fc3bd5d21e50c6752f2d252c61ccb21a40cd3)
(br 208
(k 8 32 0x155062578cb3024ece09651de47ca19129997f26e19558ca5a060624cca51a57346052713a24e8682a45d90d61c9394b32a2750f2d2091225450aaa66ce80839935553324ec0965224529d10f2274ce90d76438c47c894f421e554caa66d49b103c90236448969137224a18b557432c5bd33023e2995623c4585d9c6106a2a66294438f61141c8bf1c44ec4592325e52c939832060af554531265a447cbf2e42864f50f17e52c8686ca4e3bc4351f16930eaa8568f2326554ce95e12e364d3097394c308933a554196aa89791f20649d730d63bc6989d28a66d331552fc5ccc1aba30c7d)
(k 9 30 0xce2e47193b28612eaf9972ee12658cb70aa8f68f8f716f23e5589d0cea3e1567b89d2862e59b4cca99370b787b4cc578f72a6266b18b1a6e34d0f173514674a2a462c62a44ba1a5a455441cd352c306248568678925caba0c347d270939372064edbf2d252ca28b91450d32e48f88f9c621e2282e93e20c618c91b22a428a3d90323e2ac418c916a3e85c95a1924e8718a29a65dc4e96324e2b4954cc59dab2462061ed6561410324e8f88f2f653c61b0a5bc8594b11f2de99899b3a06a49d450b527440ca587321634cb91274347283dcb523e918ad08186aae8d924447c2c8712660e26a50f16b163352ae93311f266c382a4713524dd0f302ce8528592d423e0526c8b314acca4e35e2c624e16aa9a1e3242b53f47c43d2313f34cae94516729e99b0608b2668795f2ba6248394b29e49c9114f0f628c1c8313020e239887a66244698b51f413a48d9d0a56a455847d9d24e9b94b1376940282c8fa605d90f711f4fc47d271c63642ecd312252cc0a1a24e47c22c86a9e196998cf30209a5a8b28fa32469945225b119d04496a2b44b8bb13a49c728e086747c36d6f1ee624408ef2162de434bf13a266ce96a16a104c31ca5141a9220faec9b108a57581053c54b3acc8e21225c89991f6a42aa43ca58f7276c098516642c9f9453524dc86903286698ceab61220c53d133365d108f8d94cca79c1312434434b52465a52f)))
(k 9 32 0x5fb0626d0f13e2b45186d50f2ec1c84d8ad20442dd11555bccd86ecc9aaa718e50cb294bf893b32c88aab522360bf17610e40aaa2942083d9ca2364e97f332c896a0fa46c2bc5cc7d0ca96a8d8aea6e68cc3aaa294d489734c1960fa8d8db27642c93b2a958208b99423088d82c85d8d310f59ccb8699ca5fcd48ad0f71a671abac8829142322cc83d94a0f69389da56378978e8a1e6c4bf9471ca1846c8bb1c451c22d9119e5c851c468ad1ee2d55d1b6124be89d0d36d4d88d92564c8aab8224e0b250d876144ac196458b943ca695b29646c5095d02a8878fa56ccf2de08797e8f9ee19e5c88da5629a6990b12b11f554e308b294a188da9629665b22b585c8938684bf19e284529721cab78190b91041caba4ace0a7a0b921e2ed912aa104a38afb4223e23eaa80c45db2a2e416a1ca4e39487b2251c47d3d60c6c87282321e2eccc94b2861d45b93b23651ca510b2e6c088f8cda0e2ce938a530a0bf47d0f043cb947d3d1ec47c51c87852b62605032162366d85d9de2e8839272b61b638c64a7abd88791b20652ccb09ea0e30254caa95e30e7789ea1e95856caaa36364508ef0fa69986256316b592f14a50d45)))))
(br 134
(br 162
(br 98
(k 7 19 0x11727e4bc29ac0a664acaf0d332cab93b1021e4508d48578792844a82846d60438ae20a91bca309192628c65865a861469595713334c9f8998aca469d89ba3615e38d2722c4bcd31749722e52c1c8355c4448951026840c8a924e0e31965488b5e4a516d12e2a4610999462bc6994f2465bd5105194224c9912b3025446986119624cc3)
(br 34
(k 9 27 0x1c6b2b3671b32939c935e6c4af11733c30857a5e2dab89812161767b9512862a242c678f74dc33cb299d186998619460e62665d8a332c30cae8ef1924dc8b92f4ec30c5dab249c9d89b17e4dcac83393a6d8b915329e7b81196e2644388d93330c57d172163cc57ce3061a6607293861a763cc4d06187d1324fc9b89b22e5799e2e22e2b9a5e0734cccb03d17649c2649d2d645c2ed5b0bb38c2eccb21691b061e657ca596f2b243cb595b13a42ca88a79b6704778b0a2e2b6c09431174ec38ccb1323dc5453755c42c7785797621c1cc7d1991dc4cccb0bb38c4d8990bb2fc3bd231861de8b84ba7e52c5e53707194760ccc87192e28c4d9c1132939b20a994d3dc2968ba8e3644c97e1b9554c08891b25949d9925443656b14610e7187ba6648c9f8719862aeb988ba4e12e97879a6e16e14f5c55343c584ad90b28e49c978cb36d2b0bb13b45ca78bf1ee1ccab85ccf729e958aaa7e15e1e45c4d94bc2766ca962566589d93f25eaf85c51748c4bd5926e2a22764cca192f2ec518cb43cd3)
(k 9 33 0x1170f742c3bc9596319e42c26d7112653c87a661eea98585331333bca78959862e66789916145cc488baf2a6899865a2ea1857ca149c0faa68890de16448824aa62768b95e2564cca389124e9f85fd0f3624fcc49792be5bd510f321e55c8595525658cd08a128e57c9da6e0c22452f12b0f74ec979172be6c9230cb1570db2bd4f2d60535fc3d9274cc32c5783933c33c22c7734c1cc998960495e40c8be1532bc6f07326424c534af1966181ccbf19649c2bcbb13233ca38698e330c25639b023bc4ad51364624302029572e634d792e20c2208da07332c264af2ae24c6c95200217630836986508ab8cb16e43c9d88313e24c6185908b5c4a88f70ef2bc508d31f46046c8659162f28b84d9661b2a78bc9860c6939222e8a88364bf0412ec5b8a10b626665b062964dc9392f21e36d2b0b2116133604bb5c43645f0cf0722241f437937132208710b20daa895e07d2a44389924e04cc5d014a90dabc87f1ee1642ed511ec584490d90732ec508549961767b95106455c22cdb1b21bc970d907b08232c338e66c48784592f124d30b08925c4bc8611262ec449364684b8af1371742ed271174fc34d3b1574bd5928e43d3b18625ca594327e53ca99590ef18c53d2325619297861a4e24eaf93710e1e68b8a30af25e4dc8b9a62cc2ec8b8d30deab830c599372ae27c932e48589592f38c1925d9ee11605e6196e05482c8fa5794b17642d4f0e349cb58a5a2e5f851cbf0af3dc9797321649c9d88b13628c2fcbb08b36c1229da662dc718309863b87188b9ee57c3188711e1e4a105d96f1a67b899a2e48c9b885952256718ae97e2d643c39ab2176a88c332ca5)))
(br 92
(k 3 3 0x12647c578a1)
(br 202
(br 151
(k 2 1 0x5cdb1)
(br 98
(k 4 10 0xc0a3e2bcd48bfa7e24eb18d321e46c9992b)
(k 9 30 0x12b0b7276998958eab08a13526249b9790b549c1fd1f2ae0b71ee45c7797f19299899b2e574ac899ade12a2bd2721615e8f8248b25e42d55709511b23ebc91721636c998c91424ad3700d91707d2dd331c642cb79791564dcac89d34c1960fa5ba661a6a1899b0a2e652d3b2fa32436d552de42cbc8592b22b29b91f02dc7d5e45f91724e2ec6497d2c64ac9d84155c19604306b09c92ae16a939375b42661d56130257c5854b13b5bc8b8afa4e42c4ed1f13f6646485aafa1a52be46cb993f0f74acac98f2a652d6116142cbb9c92de47d55161624ab817d8123e65cbe8bb1925b57908596a53c4c8db1a646c8b83aa66744958c92da9b8a62664acc493b1b92548f9570698bfa1e4ac939551c654cbcac2564266b9b062668d867a8626650d6f17942c4ecaaa3e2361a6ac9554dd812dae08236d88af1424dc9395723e7242c8412d406125477196614268930621a65644cccb1b61649383aa3e5a8104b52bc2548d12b09a50b0211f0a62081d1321344911724e4dc8fada03212617e6588715e062b696a6a45844107792a508493322643d07d1e40504b1922dc4689daaa45c7ba761e4d295f13b43c7d0f717e4983e8fe2dea193f07d664ac82558149c859571964dc2d51f0e2164d484cc3083e96a20c2cb021de6188727e24e57af23521c45853b2564cc5d9b5192d88b0ada1a89983928612a2665aa562ce4ad3b0c08c360d1f0af6e426eac963266ab8bc9a62c2b688a1811333dc4cd1707f5bccb8afa4e4fc0656d5846044906172433d3723e1e4aeaca07b4cc7b88ba7607b9a63253324e52c7d2da1ee8d957093554c495915747d5b0574938fa60c256658af3dc1f59712b1ec12ce36044edb113a12433c792f255cb68b6a7e2664ec9f9272ae124dca361c68f89dab224e2c89904ac9987b104aa91b13a050a4e45cae8310db1fd610f63e9571275e5810b9b021bd1f2da4fc750af72591)))
(k 9 27 0x11f0d31267990f2e699a563e81093a55cbc95915913b1f4bf96347d81352c28b0b724fc32c2fc9d95b11217e9ba3e45c4dd2b2440f7605797145e4c896129e55cac9c522eb68a10b085ad81192999371375b43caca4fc5955111f51c43c43d3336c6ec4dc9596f28645d81714ac8ea0cf47c8796729e624b195b322584a1858c95b025e4d48a938a2ec0bb1de5a937142c09a943c1aa666d49f85953f2a2b6844ab2266be9716645e42ae998bf28647cb394f2f251c9f8b2ada2cab98a7a6e0416a4a991f2b6584a193f10251d5d1d427ea88bb39234cad8a11964ac9d9897444dca592b11a54c549c13a251ca193f7151b0d4ae2584b68b093b08b0b71263f8ab0b536c1fc352c69995b2361b6b885d85f1226481bc6d8ea2297d0c314b5e56d099ac2a1b022c29f89bab2aa816f5949f95e52c9b8ea1815955d11f61450d5915955d2708f836d812fa2dc498bb16128461a66744da98928e2e2a1899a7622e5c56d2b24fd55254062b89d130a704b993b15d564ea8a14bc07996a4893f2864cc9d92b2c666412871312e8895ac26a45e43e98125e7156d127114648a12e2564b2b622da06996a16a8b8ef0d35c438d57306325336046052731224ea384b8b51145b53f06147c9789126e574b2b4a12b27e13449985544cc98915e1cca797122e4dc999a52ba16a16a1963088253c0c9171375645089538a082d2b022b2bc8604d28826648d8af28e0649f9796a43c8ac93b2a49786045790b1b6ac8e32ca51c8792b49cc5))))
(br 90
(k 0 0 0x0)
(br 158
(br 139
(br 184
(k 9 29 0x1563bc9d8bf13e62cb089794f13a184c98b71b257c4faf250c2fcd930e3bc508b71263246286148d4506f1de76c34cbf286314aa9a7594514a905796f2ecf31470d328e6c95b2a65bcd392b12625679a960ae94f0ee5647334c2ad4b1263cc9717f16f1b214a5092b145664499a717262d2f09f52c7986c992b4852cd35cc4bc5b82d97e9f8a2a160d929e5bcc696925e534ac9b72aa698c52162aca98932764fc64a0e0d92b21bc50a8a5745f907216594b993f23c5748297333c2d2a197930e1d4829a733226c34cbb18a534b998b2a617633cab11e2b44993f40c0d32bd2329e174a38a516e5ccbd96913a1a6a589717233c4990330c5145d85bcd35749f8cf20622ccb08299515a6148f12a5543ccc51922cc4f8b72962a4364cf1723163cc3999939452c9d0a91968587287998619cde9991962ac4a89d2ec1866d4af1166645bd4b3bd1f0af8b906f5942ec9d29633c5153b09d364ef1960af30c6c89f20e33d0314b15541d8b0cb1de4ed610cf0b31bcaf956206554af8e61728588185d1262dc2e4ef32a29439ae6176958628a12862ccdb94b0f24ec308a52b216e6c8cb34d33)
(br 176
(k 9 33 0x256579964fc4b89d1b24ecc195f176a297702951cae8831371d432aa288228abc8e50d61cab28a2a7e5cc173654a38aaab859ab2698a29de2760d6578cb0af284398a296699857c731665748589310e51c9f9591922fca98959562aa67b161a65fc568bb17e1cd030e52ba2bc6c86112a0fcbc8b31652744cd772d26183953719227c5f8cf1de266aa9050ef4ac3bc9315a5c8578c58598cb4ac5d9a616e619531ca1a62bc5b8bb186bc8bb93a2b45e4ef0cb3245c8bf29403faae5bcb583ca8e9593f2ba699035b43bcaaa8615515a2a44f8e50e62ac4d8a14cc5650312663ca38779922cc6f53b179294b490b2da2fc26e8193b14a6591e0bd96e3bd2b13e2fcaa88f2f250cae8bb27e798bc9332e61e6bd96b2b64fc6798b0bb40c40d430f332a4145c89f2845e42ecf328652ce508f2fc1dd0b18b4ad270ef0a11795144ed5d2b250c50d472aa1764a81bcbb1845747534c664f30a5aca9f9730af49d23)
(k 9 24 0x186294a585ca4e2d633c5b8ef2ca2fe9392b1e625665a8a1a63654305747b2951f12f1b957ca69051566a56d1370a552c4ac9d84dcd312e30ca124e1a6394a3a062be3cd2f514276a2a8613e69cad97f286aa897aae14a8f834d2f13e25e818bf23e0ee7989319241409747ce530c40d271053bc316a295d157554828a12bcb968420a0b58b02e9ca0da578cf276234cc84984d11f5bc550bb40c5097218f5bc7510349c1de619031a652b221ca31647852aca23e5943989754c9d9450b49de156798cf0ee938b79961e640ca38c94dc4ec1ad3734c47c939532caa189509f28e49cc398a19e32caf8d3176704a191f18a9982ec4bd6f152745333825a44894555417f4ecd324e324314e52aa24e799c10bb24c9f86999641d230f316f30ca193b26641c30d030aba8a778c9091976658a28552ccc291f1b7322aa89a0d32943688113a1c43249105dabeca8728aa614294b3286122558a9882514d95642ae728b691e24cb290520e0da665030af2ca5645755325e779950c30c33945794a19e1de9398a0ba294d919b122564528b7116548918f332c14a9794b2465cc548d912e49c5c9330aa33c8288b20e40c730cb091176578972d6284818a51b22dcd312f0ab2fe2b253ccf25e34d031032845b8930cf36433d1f0b92de7785baa652c27c2d64fcd32bd2313332c47c2acb795e1532ecd929615e658c53cc2be5296b34a2dc40d5912661c5653f0ab32c9194b34e54d8d6c47295f2164ccc494d2d663cb992f1562e4c38cf0a52bcd310319663d0716e66c798d92969b834c7295517e4bd8b16e32418a979e62066796b0cf09d3cc72a4e216a3899a962e640ca3861a962a48395530e275530d348c23e1dcbb28e66cb585b2461845494b24e2a62ecaf3bc594ab862a4e30c799592a615e91a8a0af54c2acb995f36e9999611628e818b585090364cd892f2fe698b49923cd3768579)))
(br 97
(k 9 22 0x1461c65787a5445583bc3bcaf5753b2962de508719b21ca3b88799628a8385788714f38cbb15758455ce328a7793f0e357456d6f2ee28426c9715636465843c9733c33d03126284ab9031962ac5bb062f69d97729e14a718829722b2a28991035ad0710742d332d21470e2aae43cbf40c40cbb27613a5582ac9728e5749f95e28e4085c94f33269c998ab33c51c879960bf2e4b7b0e1962ec67aee16f40c5c95717e3b8ae85788328e1062397622c9d9332d652cef15d17652cb70ab42c19630e45aae33c9984baee52c568ef34e2dc2dcbb94f15716e7797605927eb88af176664cd95929e6954738d1f0ca90514a5085a56f5542bcc51232e440d3f08727ea384b8fe1265b84e97e38c43d4b14b1762bc4989d3bc12e819669585748f18a0ea38caf1ca478950e53141646ca8a41c6d90321eac85d89d4145bc71a9a1ca43c6d94d172514d0966172a18a28ab284284274e342c2e41dc3a8a51142bc728b32fc5085c8a22d6d88aba160bf38d1f0b950c1455ccafb62ac85c96d5644e9c1286728612ae6545096914d314a29471b14156f0229b15bcd95e40721ecb79590a5245790fe28cb58b92862cc778d948c11e528811366a45589508289b2956f12320a508afa062d657d9529a32e40cb90a15b436436481966ac8c1969166958878af08f40cbf087aca51d43584644509592b527)
(br 153
(k 9 26 0x2a2c698721e122829551516c4c78b9a161555856b0e32c2ae8ab9552d6978555611552e48f8c5286574938a957c554b092729655cae98f2c65dcd096b1b22a53734a1b22d6aab52276b789d90717b4bc2beb0ad64ac489c551434c6ece197738cb08558c542c6554d152274574e53a26a4b7b22038c5cb2a394550db244498c55441725ba9a2a2648829326a4a298f6642e5650b92aa1c6244154b91321c6d390f0cf62d2f26e32a2e50b13a0936845c8d93822a4a896b29a8288285ca5ee8824cb916e5acb191f1b232c6d89d6c414d2e58f196684ab90b152704818d96a40db38cc5aa224cc796f16e6a4d092a29a5cc6c9051267285cd4d2d6b08c796b34232d451990da6843089112632c19236a8a1d4ca9773825846dacabc847d2f12f2e4a198b2d624c5b93b37212f57d6f1055144bc18d791962dc450d920a5085448396b16e829165848596529433c698db0d30cf36c7796520a47c4150f1c61b6bb92e2061b2b586c9921749da0e1764148392613e41c38d2f2ee36c5994a20e534cb14519685833c528a29a63bd2f34e28ab28db1964ac62d4d16524c5cd0b2c25bae20f20f66c89117336c5dccb09f4dcab8c90ea0ef1d4aaaca2e612e49d4557c33cbb9571922ecb29270c436c8589327655c488e339450c4dd7306b32ca50bb2e42be62cbb13625c9d9431962dcb293734c332aa98a53c4b95d2bc4089313a26eab9770db6bca198b1661b68191f0cb38c5c86d98a34c9d89b8c93645550711f2ac8591615e10f364244b9a064ec5544b95e1c68f83947b0962699e27c2867289716632c3984532440ca50cf24e778b094d27665c8592f0913bc1d5771965d83d8d92dc514b91553326285d86c92e698af93718a2e5571bd59)
(br 69
(k 8 33 0x8195f26ea387329e5dc4799655c4a87f17636432c4b8953cc4dcb730e15e5589d0a32e4314991661429385791f32451c5b9b61775ac498db29e24e2bc5d93f29e36455192514314a18b1a3eac9711962ba11f21d792d2274ac94527e4dc4d94f51c5b97e2ae49c648bf28a3166da1e15228c5d8db2d63250b137156244438b916e2bc5fa0e11e1c68f87716e28a648bf1b2778c5a761deb08d305fa962dcbd8cb1e617e47ccc953152a79371b615e26e488b914f1ccb0a7e1de518838cb14b2fcd30e31a65d853d451e63bc409592c234c53cb943c28a4788710218a5c8d30ef1961ca2ecbda3e2bcc887b3625acc39c60d33bcab1472e64fc9dac215e58cd096b2f60c2699610f62a53757415e628911732fc779610af3252748c544659633262fc57c7315f5845190324e5c52b)
(k 9 26 0x6c9a616e718ef0d325c34d7734e2baa38698ef48c2fc8fa7e1c66781c697b0e818679034ec40d6f0d320683840caf2de4fc4ba6e1a65bc8389719240c9b8cb43c09738d7921e51c5284f8db12a26caf1421dc514d90bb47c648d89723bd2710b26e2e5570978b7314698978678d3514498db40c5f82e55512a284af1b20d353c4bd5d55c6c49d90f2aa51c8195d1b25943aa6e0bf2e462a3e17b4bdc10b713a43c2e69790321e698594b941c43c69a763cc2e4ef1651d434c5c85920e4880828f9ca34c5c87f2d25bc34d4512a4fc4fcaf21e206ae99e11f394d95c408aa29650f62da628b965412e5bd2f20e2a45bcdb2da3cc779272062452b0e51a61032aeb593f26e43d4529657433cabada5cc19e3993f10e64cab96f17253c3c87f09a2745fa3e28a6c8514a69850de24d2f2463645f9220b93bc4d8af0e6364b69734ad5109d21e51c578872ae15e5c8f311a9790b20a15e2e4772caa285ca4621e2342d1033942bc750aba5e28ca39651726284a8e515e498628b928428ea29b20bf2e51f06d0b31641dc8f13636c5792f0e32fc6988fa462e44694512648af24c961)))))
(br 188
(k 8 29 0x34c8b8ab13e23c8785183ea0e5544b95e0fa8b88f1669989f1c612ccf19214733c8b8bb10e2948da0626ea1899a1628449819e51c4789343c2ec3da0e11e858d904da062ed1716b22c51c679c621e51a6622e6994b13750c5c4c196b28646c85a9e6584f9035b432c7197e55c072718729a6918265372ba2ecf30cf0ee0c2838bf19638cb69571e661851ca68b333a594192b2ad6998d31c62ac5f8cf2da55cef2a617b0c6554a889b13e2fcd320e364558b30d92ec8583e8ee0fa14f40cc591b51c1ccd933c246294bf12e33cf30d945c40c3e8b31363cc5b90b14a2fc3795732417e7192628428c699de9784cc6c8378b98fa43c53cc926667a0628e778cbaae29a51ca109f29440d7d0bb17c91881a5e2dc3642982294f2bc5597d34222c4d889176184978993cc30c8b8878c922e1843688b9ca2345d99ed881eccf41c1ca6788b42d27)
(k 9 33 0x1b15a44ac5a4d32068b8990b88e2618b2a7e24e5295d1171962cd230d950c4fc83aa227e8d834d171969d8a10575711f4b593b2ae1b4529990b27041c4e08de0c453d512de16f2bed09712ae40d173122852f14f2249b84c8b9a6632c57d7b1726a4c493f13330ca995d15d63c958a11048d90f10e27c3e8b70731c4a78b317e324798ef2861644995309987316e34cd9126978518d3176184b912f55c53c9996b2f646c55d475745084ad1b15650c3995f2a6658af9861de36453d2f2965cc5d90f14f41c508cb48d7107192b2a6396a7ae242c5f9692ae266839236044fc9592f2669d8999072162fc618ef10224ca397f27e50c51d571716249d9232b68b8659814dd550658554b1a56364d336240d170d933cb985f93238c32cc32b615b45d6510746c46c6197250c4ad3f0859874bc8b9815742cad894753d9d14307997e41d4f0ab8e69f8a313f25c16e91aba2d6878a799e256818364b719e40c5090717e28e37a4e1a624c52cc93bc5d834c8b2569d871891a7e27e6981f9e655caf85fa0650c658b599e29aae95103f4ec5450f30c2fe53c41c5c8b35bc52d4717e3247784e8c2172619830c956d2b0d35749388f19e31681867a7e50c40d3745d61)))))))))
(br 147
(br 176
(br 97
(br 108
(k 9 27 0xbe9254cd070d626c4f50f15624abc94526a2be8285ed0f2cc41cbb28e8189c8b328e5349a91754c41c9f8e528e5351b29620e9186794542c2fc5156f0d651c2047d4ac28a958a293d59c42d3f28e5342cd3913d33c2cd0f3cc14552c9f8bf624b795928e4cca6899a0e2669c92312b43cbca9e35263459d0f4345143cd0527ab683cc8293a4e4c28a70f221e728ab28a4fc5f9232364ad4303e9052ca6791723648c3a9471ca4d4a1a5212551459850a3642c29c8f2f24a48789fa865288788788f21a2cd4313621ab689ea4640c82841a364fc2cd7f11b1dc2cac89453064149e9174ac2cc27e41a5633d2508310f21a95a9e096256358ab2b61fc8d8bb146af84783893a2c63e88709d4ac3c89b2fc434338e52de564bc8bf246579ce17e30e838858a1a363cc83a8a30e9592303d8bb2864fc9287741d39095abe634cb9532c64ecd99692fa4cca19070aa3cc72a9a21a21a7390b4d414e274b192b4345f90721613a41c8f0f22cca1892a722164ace556c48cb1a7a05dab27390b2ace3)
(br 115
(k 9 31 0x5a84f14a20414ce504f2bc5189712a20ccc84d84b8a6a782790e28a918bb26608b90513cb594b2fd3d11912a4e4a287210256443d3d1b62324d85da722325f9052362d44aa86123274928a32362d457942057a3216aa3b5e3145094f15a4d49c93d176718464478db27246d43020d472744793f1834e41696314a0f42ec4ed391b62542e9632bce304a89e08c411392d4176a3860ce320c9c87184636c5308b272306578d628c116479361993064e9232c612a578918ba09e6497e868a785a97e3b81893918a534a38952521f45a84929e60451c295392523144a8a30392d45345ab628682fd2340c1c6919431e4434a2a324156d10f0a11734eca588719c6644a8555642545119e3cc51923266183434d7a521e49c8c387f4f451d2505d2fc12a2da35a7a4349ca2e26a5b5050cc93a13c6d8ab0fe1e49f84aa524e45190550c3cc1c5850ce5ac3c98a0ea4d45350f2725a8a68a69456bc5d882af25b45f8951452bc9295914728a3c8bcad28c9de15b13d2329d9de204798bb1251043e92304089514a5149d246a187798a15e298a19472fc2fd031b628e4d45789546c29e4792e24a5a857857981494a793d27258c5d9c60bf4949489521e72aae0ef1634348c8f315b0e4cc8d2a062dc4d492a664e89292e3147182750f18f2f6575452d614c5595b17e5b40351711749445c87a069e88b90f1721f4c28c514a574a293926a22e928db24638d572cc69d3b2ee5345c86b50c5b96b26a4946d84eafe24aad8971ca57c9f886a9e21a2fe9e95e1dc5a8a194d26a998afa361423e8bf0c688a2fc9d9331e62b481925286a38a58a510d51c08a60d0d514a98ad31a4949c93b2664f4e30af12a294829252668c82ad1707712a514408714349291b16e27aa389ca064148c98a0e62ac819332324148b8c52cd2b)
(br 129
(k 8 26 0x534438bb2ae5bc5c89aa162fc9f94709d42c9d9b125636ca3a1e14c359230ee28a246b385d1b62e44a8c511e55cbf2d217e5782cd0b2f68b84783088f26a0c49c8b3394a70af2842169592328c5da7a17e45c919470fa314394af1924145d93929e2d55b0bf46c5a44f4bf16a4ec828ad93d2bc5d84799e54c312a2a9e32abe853ca14d433c9d8a10794f48b96914e598d49451594f539266928b48b593f29a3ccb19571b65653d3021e63e8bb16a51ca7af20f215e2d53312b274bc94710e10e3084b976254598b291727e51c95895166cc818ad218a29c5994533c324bf4645d40f29e93b43c3e84da7228a508478a710e54ca789717e1f4d194d31a464951392d49f8bc9af10f33c23cbb4d44e499a4a2ce2841acaf5fc4e4531531234e57309ea6a534a2a5621e2ed630af3245e4958e091ead85189c9562849589b29a19c1d48f16a58c5c91b0954644096f31507)
(k 9 30 0x11683a969d9767793f0f253c798b30fa3b8cf0a2a321f49d0e613a41d052560b48b6778cf21c41c971071761348c9431661f45693f136274db0bb46c23cb711b2fc5384ad1b27672823c62a76274a195f2562fca793f2361cc5b8a712e8b8728728db1dc4ea161192cca1a1e0bb19943cb1a0e1767194728615613a7193f4e41ecc193f11e2dc4ea1a10f2522acef28e2dcbc883a46574a7aae27229a3089d5b443c5ba560f212a7192e20e21e48c9d4142747188f20a9e8718fa28e9289e9e617641c9d92518a2ac829291e68d8274f31b641d0b12b24a29e8695f0e643c5994327a42c8d93f12e8b82753b20e23c3c9651721f4a29052361cc9e8839c625c5b871aae42c8714e5088c90521629c4b8f31fc0412de868770db41c5c85526a41421ca3a562de9281e423c6724a7794e4f49d9420ef0ee25283877a564949e93b2843c8a25644b87d1072dc4fd1b23242c3f8f319e51820e9996322e61c61d0d0fe2ac43cb98954f44ec879e62ca5ad193bc2c6838a2a2e1fc315191ca0f6878bda1a1dd670f353c3bc9a8a723243c86873266958948478f34f4358ab92a37e1c89da1a266a989dada2668c94f2565d88793b21a5ac8ca8e2526d84653328e4a49a84591e4348796920e3e82cea993d3bc8397e21a2ee4794729a1de8c93d24a0f68b97913d16cbe89d0fe53c378a717e156958872be20c3eab608bb4e26a9d89520a28ac08ab045a1e948628ab4e4ef2ae2ed231292760fa36d4721a45cad90746c1332748291907d18ca785d18a25c4a90614c43c6b1ca51c8b91b1e66789d89da1a53cc385129a54c9293318120eb195f1332768c93f11951c514869472329185088f1e459c8694714e60c54c9d99e2fcb495f29e36d390a393546ca291915654c9d9394ac7285155904b4ccb49472de2849c9833cc48d3d38caf))))
(br 87
(br 98
(k 8 27 0x1924f48b9de19c3dd1b2ac48c95a1a22e948378e653c8191911b28a3dc2ad3933c40d470ef4cc33c4793624a2464944951b12b2550311b4644f8b92522ac13e8c87215623c4f12311e294ac93913e53d0d12b3bcab9ce17e33ce513725613653a1e29e39c9992b2dc46d471475142293b0a95349e96f08e9585f2b21ec46cef0ef2ac464b50ab4e44ad0317323246c8f11b29c51d3314f13691882a521368789c93f1735149e95714e4ec3d8ab20643d670a733cf3057d1b21cb38b527e33c9995314739c302a3967106a6892ab20de5589588b4e449420cab2567788c92b40c465291194dc1ce8687329a55cc896926e40c94a9e394183565391595f49f94f21a4a48d9692325345ba0e2b24e5230a2a325ec229672a631e604b99531f4919332ae4a44953b12a2acac93f1de53c9c9e64f4e3)
(k 9 30 0x2465f46ca1a564339392d2a78ab0b99754355d2d61b687886a2e21a21a6d923116358869360559b222cbb4f48284aa324dc8383f8db0871368d91920e41421d1711613c36c7b0892dd2511723c818a70fa2d454c62cba8b514736d192ce604b98d90e353c494a79ee41438c73a6a176818515192062ac53d674ac94838d234f49b87192b4e446c9193f14a8b88c85da364ac4654720a778829ca1371ac3ea1e1253dd0704a9761b6ab88327e4ac9c8ab90e14f19c529252ba7380ea719b6af8918bb36446c9b0e35cc2366daa624a558a3a1e1de46c7b11b45c58ca99170f67b873871a3647907434bf14622e46c8191925629c5a87d3cc1f4ac8b90e64e45d94f0db43c4ed3305291b2be21c87a1a5f86da4629c4944d8a69995b12362c1f85088e14414c6310d5e44189194e21c9591b3bc4ac739460a736d6706d8a328a868b91de574999233dc4953710d0a92951920a133123434bb20a1427b91914e1f51704f9de8383884da2e4cc6d8a917e1f42489d10d1de4644d8f619cab10f1de9e88d8bb1173dc9e91920a41c878a3266394528a723c46446423d1b0fa4152527e53436c7793611eb9845d254e4365c12ae27e1dc1f5472664652b11723255c9f87d5e42663e92329a46567095a2e9e877a1e11b23cc39190fa2e4a71591427b9e612b2eca390709759d0332438c28e8c8db1674ec46d3f2b258c5589f1f44a8e517656c2b2a38d613b495071192ba51d331032a659c8d95d30e27c7b8bb2be39c6d93329e51c82a6a1b629a9995b27e51c7291b20a948c595728a2ec9d8b3a664fca396b2ba53cb68f72b636c79a720a74153d10327a14e5c8a32ae2ec6d89d13687846c4599138c5593b16341cb38839924cc4f82e699a0e5d8c6a32236af88d94e29e41cf703a9c66d90f4342a64cc9b45c26a8d93d2764149c90f4dccf))
(br 77
(br 108
(k 8 33 0x56c631ce5f94d2721ee5995d2524dc20c7f2a650c9e8ef0e748c9d83e8b30fe7985b9460e71054ad251e6564a19232165d85f92a43c43c5da661ee8385f94e4d4998b320a5944a98d29a3bc8db066bc9f94711b4a49c89991b4349e88590d236414a3a8a1769d9430b320e434a391b27250cf71ce24a564829e624a28a4eca388daca39c4a899a0e26686985286c18a7b5e53453d292721e47d1336644cca293732a6bc738bb27a3bca1aba28a4a4a393927a50c9d8f35b41f4b390d266538274952161fcaea1e678779330bf42c4954511b4dc828672ba5b4918a71ce4f4a18f32ac24ac190726629c39d2b40c5b4e3)
(k 9 31 0x718b69e645c91a7653c3f89f20e2d427cb710736c3cc5ba1e1463d85997616e2766d9171dc36d9915d21e38c5d92522e6643d87716a2dd7304b9b619e36cc18bb4ec3cd6d3245f85f98313a4fcd787990753c9985f96a17e378771071fc4fca32da46c574ab10e23c5c9171661b671a060c913e2eca107d2dd2b08698a1f45a879a4a1fc9191b22e5345c9052524d45987999e4645f9ee13323619e22cbb4ec92879b0648c7189ca5636c3d8a316a2fcef0c518153429e8684e84532479a8a1767189d8ea29e94862a0a1169b9431ca2d428a86a722e49e8719392b22b27986497f4ec729051472fc8185f98a1466d8b54941669187797633c8d9431e68b82e82a89532a594232b22b43e85d94a1d462891a723dc50ccf15623233cf307d38c9b84e44f4bb45d030ef119514719372868d89c8a2976ae85f91b41436c6288da2e94891845aba5185d89ea067285d8db27648c4a8ab29e3947985d1462dcac93720645cb55b418b53422d4716b4d4a9859a4a2dcbf1ca4e48185990d1eead819259a2e9e8f315625c5a8db10f1032fc6d83396a394798a696e41443d3d3152b39ce527259ca19332321ec7992b15a12320e62902192a38b52164a440c770db2ac8291721e5cc4dc7321a46c5f8a51723dc778b711b38ca7))
(br 67
(k 9 32 0xab22eab8ee13d19256c4aa2e1165690d0a93142b4e526e16627c5585997e33819c3897e7185f895274478204ab3cce701e6629392a4e721e4149a90d2161ce46cbf15d27c3dd250fe2e47d1452cc9b9052b24fc9c93512a2567b89d15a2fc4789f0c550c9485489738ce70f646c85a9e1c63dca720e053c8b0c545c8c92b13e5485997e7392514e51c5c8f73bc314b70e312e508284e328627c838ef1ce2ec5b9460ad1562a4a19ce42c46d4f27e1ec6348f12a25c4f8a121e41ca38a314e3cd0309b9562dcb51371de0fa14f42c8f30e2165986b2f20465188393b46c24a7289516658c3c8a930e7189287d464a385d8bf50c2fca7aba43c1ac9740c0ce5f8e51763dc878819723cc2a4b321a17c9b8c512a3bc8b08da062dc218951e626e4594e1162b2798bf1ca58cd496d3024d446507272272878f72524349b8ef2d42fc9b93f2b250c38d3927a13b3cc4f93f1522eca19594649a8928962868188ca9e236828a684f26acc8a79652fab68a792506f2ec390f32d4879ce6784a892a362ac2fc39d4345c4b89f0bb4ec4955d1592462ed031434144950b0ef1ec2ed0f11713e3bcf307b24a166648fa176518494e327e43c3f8b32dc838799ee1562dc7b8f329c41c42c9b8bf10b41c539454944953d0f33bc4955d28614e8788da1a0de2ccbb33cd9)
(k 9 35 0x13e10d1b65d859abe4143953727a4a411630a0e2043c8f32843249d0fa23c274bf0bf38c38c5f96e2a43ccc51460ce284ac90b2ba4dc6293f28627c378950db4cc5485b1251767183b8fa23c314b305b45d3b11728e3dc3f93926a4941f8752364342cc23ce32724345493d2ba1fcbf12e2761d4434b32c650c2fd1724617e36d1b12b1de45850a7a0ea45d330e32b4bb050a7a728398950fa25c4189f2862b447a1e07526e649430fa46ca31173cc276514a395d11225ca911e1f4a789da324e43c9370a90fc798e30fe2fc3a91b24a6286d8c52dc2fc5da0a738648e529c05d9171c62948339c3b86d2fc2ecab13e4cc5b90b16629c878a114616e40cf320e17e7b853a761763f8738b716623246c3f94d11223ce70de4dc839432b2294368a711642ca398a7b90f15a4d44689d14228c5d8f325c2ecef05094622cad87f12e4d4a189f276232232739662ac778778599ce14a3b8e50f323c4652b2b22569a847a4a42cbb12b60421e5d95926a1f4828ab14e8187397e41c464274478a314e22c508c27b9920ac8b642c4d50321e51c1c42108f32440d432744f84f8ba0aa4084b9121ac558a189d2b4274359431b453c495030c9464718b71f4176a288b15616c858b31036349488196720e4fc9b9474947f0f31de41c9990b2862ccf718a29ccf2e44a48391907538ca18630448a107b1d42e8bf09d184db2ec8b88f05b28c7996a07291b2c64a51712e5d8a305d966828790e723c9193716e41c9f89d12338c8790b1ee1f4d9)))))
(br 200
(br 140
(br 150
(k 8 26 0x20c2d49511f0529ce5d93b11f25cac8b527a12a2feb483111b2443387b1362d4e30caa3e53c7396e15e53838c5794f58d0708116e478a192b43c8b88d95a1220d65da06618528953dc5488f8e331a5981865d9c69288191b053ac6174e30f6434bb95311e2645ad2916e1ce8f8a1a0e2b27b86d93e09f3dc719251b6958958f725c3dd170af1b639c478958e32748b9072066185295913f3dcad0db21a8797e020ca54a4a993b296534c689594611e47d5910f2cc29c5787f29e929862a4f30a9a0647cc31531d4818a727a2650f09d1f4cc85da525b46650d29620e8d85d8c7a36db8ac89137ac68ac8ba2dc2bc8789b36c54d2506da1e40c9f1c629e1c64a94b0914942292904a2f25a8aca9a14f5351f091102a19e61863dc5a57527a1e4cc9652525699e1462ecb9)
(br 178
(k 9 31 0xbf564d39052ea2e456481a866d44e8cf2b619ec597d236434b38c5abe19e50d1708fab2315530b1a3e54cb395f22e414628a316a2e4568772062babe91b21a6183e88d8db0a21f4bf83a8f330c5f922314548b72d22e54d16f13d5641d4b6a9a2869299215d3cc5c8c336e5f46d892aa65346551b3aa59d4f16f17554cbea1e11b2be54d1f52c324928f32fa2b4b789d2ae48c878a57241f428636d692a663d6321e30a579a93aa94829c64a9a61cb78b722e1ce5f8b90ee5b457a566344f42ec2d1292941d4a698641420a9e96d1041d5872d60ea58d172a60ba5c8408b93142e47d21e13a9598d6644f42ea9e9875bc564e318a24a6187d16f22e3c97d08fb4a22c838f730e56c6299b3165bcc297d2561e42957554c24abaa9e754e484eb1a4346952909b0fa54c958f71de41c4e97919e0e74a4c319250c8191f20acc85285198a5c83cd5752d330949875a4a695726624492871b1a356b7879b4e62c2ad170a543421e1e6c3b4a7549296354c59d1b0a535248cb493d0f354d75077a9a958cb9952c6754229753922ce928a527a4acc915933658cdb8c6b0e45cd69533aa7249593d5b4294828c92e53b)
(br 234
(k 5 19 0x33c5b4559e633c6d922075244e31862545c8c51836642d6b693a2da54a7a4a42a47d16a294a997d)
(br 38
(k 8 33 0x2660ab0ab1c636caf24a48a7a4347b847ccf19220e61a36102a989921a40c30cdb306634bc85d0994f463ce32fa4886d8f2094229d153424492b0a08fb523a957206cc8a68fa20a4e8a9029ce30f2a699712e27c3b9572de3dc99810a3e23c3788713a2d6c6848ba21ee5f9a108fb2a434b71955e4b50168811f4c504d97643c5688f09f0e34ac6790f2f23e98531a56cb79a127ab484883dd2508f53d7d125204ab9690af1d4a591f0e34ec5a53f1532c61ee558ae9c655c62871ad24fc5485a1734ccad9872ae47ca593f0ea745c50e35340f75749f99e3142e9572d436c718f72de5e4b997d24655c73a1a16921c2d49115e4bc9db0a0a938c648c34f42fc9d038d4d0ea62b1aac818a998b7a762665d94b27e24aa19790e73dc8f84ea7a634868ca96aac9b52ea234ccb7a0db1c63cc7d27a9481e8ab2964349d98526648c6193d13d2ec5355d36a0bb535752b22ba489031c61b4b9)
(k 9 37 0xaf92f574548b317262c8b882aae4a4c28c5256252a794310539c2ed030914ecbe9530fa2d40f439c5d430c30c43ccf2d59547c2d4f72fa3249108a1531f5051051eecc8bcba22ba4bc6796d6a41ee489722f2c68244e308a6145ca7a4a46a4c553418627e95a9a02d98646cb192b5345989f1eea19231b62ae97857a662da30c798579b62b671aea274cd98d22e2b65496918731aac88fb06a685dade4cd3b07515e1757309117673838ccf11e30d3d0e327a33c33c738af2ec9b0c31765b87389b15947cbf2fa15930c4510f1e6274c68c31c64ccba96d2564ed030288be99e488b717e8285a8b68db2fa43cc34a40772d46b2ae2dc7392f2765a44ed0f33216a958799b629ac6833d4d56c1b85137a1a514d3cc73a3e634bc95d5b44f96f2663dc2dab4a522765489b08185d2d4bf1f414eb78db1ce30c06d8eaad8519ce30d7516d47c4e85d27aa69032fa094228a92b2648ba90d2564ccae830d3b20a34aac92b31a6647b8b72524bd4d11a11a9e97d1051144db0a12248c4f4bf2fa204648ad2e44ec6545c92f13e43c7994b1694ec2e5575342e53d13d6f4c50c41322740ee2bc538bf1d45750315a48853db926c20969186102948b697211462a7a18ac287d2fa5640911b62fc63ccf654c6862174228991ad274bc8c536a5d4b505438cab94f2522e48697d2a65289503244e8e324438c38d791662f2648bf13b52ca7873a862f238d0313b59d5918a188ac93b15e4fc5656f1923e848b6a09113a18b161435657d038c564e720e4ecab8abac62cd3317e0b1ab279ade3143115950c9f975256a98ab10546c2b2739ee29525)))))
(br 148
(k 9 28 0x45c48c5d89198652cb48db4f49a95f29a54cb396314d29632a2bd3d18354c53ce717216717e7796b2bec392d25e8783cc5b4c34f4d90a790548d5b1231b21de5d8e52c64b5430919de9d8b503da1e4ecab8ada9a998618db33c7b8e302463a9ce36ccb8628bf43c7baca37629a5f93b27e5fccb8878fa6d4c692a18a4cc9f0619ce3dc879332fa5e462ae62dac28778a12b6528082294c32ae5d9c604130ab68a536a9c8b681156d1765f4d8a7229c998a1a2e43cb50a52e42fc7195b1720fa9ca6a868ca84d8c30a74b49197f2d2a18af0f31f49a8a79728d8ab8a116a2a430cbb13d2fc3e8d912d33cbe9812ce4ec7ba162160a199e55d0523627a85853a7eb588593e13f46c9e95e1de9d8b597e19e9a83946f2767385f9ee29a53c8593530e3cc5c9c61573cc3b8bf1ee39c718b91f40f333c77a364f49d8f71c64343950b26a3658f0629e63945d0f331614e9f94b1762ae42d3d02339c9a8f713e2e439d5b2dc4d45343e9e65f44b55b43c4f49d95b2ae52ca18829de62c4f95f09e9e6628e52ca5f42c661a1a27a9a8bf1ee5282d47295726a618a52d23cc9e861a9e9ca3e0b388238c594db0f2274c31390af1c62098a4d45a85796e2fc2fcf72860c31051f02da9d9332365788d1045a89f15a67819c4f4bb1570db0b53911b2fc55c9f15a6356d09cada5954d32ad4830c3d16e1466d85792a3dc129052842d4a78db21e15e5d855cef0ab91e5085096e1e44383a92e1de4e86da1e13938c5b95e13b2ecbf98732a8f85790f33cc314d19e998aa15a43c9c82fd390db43cb39435344f93d1340bb1864a89f272678a31de1867185d2ca0b430c7507548c19e654c31463dc5f8ef21c5b9b225a16d2ecc327e54c9995e4f44788725e48c4d87912e4fca994315228cef1b208727a5dac613c3bcad13327c36cc5038cc316ab6a721de4e46f14e3dc5f94a1862949694d13e58c7b89d11f26a678c52e507)
(br 156
(k 9 27 0x41c3dca693a2b6878a18db1e643ca699e15341cef15362ccc93316724441d7d24609d1673dcad94d25a22c53a0eac89198a2561e67ba2e266ae93d2da27a15e6194f16f2fa798bf10733c30d5725a21e73892899a7a2cd1716f1ee41d3b23c49418aad925316284b196b22e2ecd787d2e65a4ae94354d0302fc4c8a136a2950330c9a97b13e1072ec9a96b33c5bafa3dc778e727a5a44d4aca1e19ec5892a8656c9d2768f882891a7a39c7792b1b62b27b8b6a9a0e74157d099afa50ca99690acaa6c38a129a5b50712b1034947d13324650cae96b2563dd5b05ac79a9a21c928839632be6fc9f8b556444afa50cad89597334a57cb58bea6a574599872c656ca193d4cc7b867a761f4778e72de8f9562b2b68ef26a14ac28de8f633cd78a189b60c96830d5941c564c52ae29d3b2be0ee878acafa21e26d4d0c32cc26d170ef08f9dea6a660aea76928aca866c8969733dc3bc61857d070cf26c96ab6276d492510750cdb0db2fc15b4d47b8a539c998c91b24952b43416e18607d61c38ab27383d2fa2b2186738a12ac2dc9515b18a28c558bb3bc978ad97d4d42b67795715e2dc4b89514a494af9b6302998928db2667ba1a29c2b2c189d829a0661ca187310e1ed1f31a5bc5655b13636c5b82ad591326849133c434a1a5a2f6a7855a7a5a49189d85a8a795e47c9d9862b43a9b51ca29e3148709b1162ac9d8db33c3152318319e2ceada6a1865386794d27a99830d3b19e62c6d93f2a62d45b9874941dc24aac99e4882bd5914e2845a89d29423ed1977156266919832be1b66e4c183161c30c5329e50c26830d812847289da4a4bc81976838558f329a57c5b9232b653c4a8494388f327e2ad5929a48cc31661f4978e52066c854d0d18636c538f71325a49e85dabe23ea68b714d4ac4353529e4bcad9232fce3)
(br 188
(br 146
(k 8 19 0x9794b2a645ca18a91434b445d651e639595083a6655c8f886a5a40c5781d4e322e9e84393d15e4b47287b2a46c535286ac8778e30bf40c20e548a5a1a6d88b86d93e15e6498a1b616e478e33cc0f6b48e30fa58c8683fb626189f97d1c64f454cbb364a50e32164345591b29c4349a89aa161c6978f71ce19e5953f10b3cc57517061ab240d2d2b24d430d1f31a594e1a061ca858c922e216c58b9a664fc2ad4b1de9e872873a2e32461a862ae54c2ba9a90725a5d51f21638c6ca364888690b3165a4ae9572665bc8295f07d4d581)
(br 98
(k 6 15 0x12e5c8a18b93cc5590f2bc58ce310f2164b838c4b8e72e4e50af29438c728b691e54a7a27a2959516a564c087d)
(br 150
(k 8 26 0x919653364bcb18f31c6186394d08e326a59cd89812ca3dd590bf42c42d5736a2fea68b7ab63645acab8bf26a8d847cbf62c534aca96206a188594d2b66d836d4d244a797b31e50cb51575dc9f93d2da69433d2f13d5bc919590bb2b4cc85d94d59436c7ba6a1c648c8d94b1eebf830ca52e42e49f0e314a6c8558a58ac8af534cf1765b4b18b7a163642fd2314a2dc5c9ca83827aacade25ea194d2ca878ad89f9c61866d91f2e617e839351721767b8cf2ae43d0d)
(k 9 36 0x6243cca19032161caa79232e43a89510b25e624e31b95d455cab29a6553d0c594aa588295259cad9530e331629a3a8a523629eb78abac627aa59672b634248c9507554c40d431ce4897d0e50ef4143a8f721625eb78db13d38cb389e90547c2be9e9232ac5d5d5052862624b7b4a46cad852a966d4be9535744ccb50918ef1e62466490716f30c53cdb1c642c29450d052de61d1f4f41865092a56ca9839d3d52c5aada0cc8e322e9eada1ca2949991b1e62446497220a45c5589120652c5195d2fa46cc32ce18f4f5952b654c5aaca6043247d020661a4652c6d8ef4f48388b99242c7b89e99e1f4b395b16b47c5aa7e08f82e84894a144268551162ac2286d40c31038ce52448390f2bc7382e9529e8d2b2a56c978b5296206a19532fa254b298156441c41cc30fa1868f93d05bd072b661a061425b8619732ca144859590b547c7b8a90fa29ce3036d234f4778c92fc29a8d9ce1731de4cd1f43438c5f861a0639c6d90d2ce46c1de8f90d1362e4979231ce27c48cf727a38c6d8bface564ae883a9ecd88da7e578cf0ae97d2de2bc911362acb28a52b256c2e646ccf2be839050ee52c918b791b2fa2dca595915e48c8298617e7b85d93d36c2ea38d1f14e2bc839721925085c85f92233c5595939ce50af2b2284ca8db17e41c1ce5ca9e5ac39d4d2fa5940d8a06b59732b22dc518b347d532ce0c919530d333bc66440c731f454cbd92f1ce29cc58b72ce48c5f91e52c12a8fa1624686a1e9ab7a4bca79b12ce61cb193f2864148b9a729632ac59992b6634918cc9e620ab690b1ee41c779692ba604174a536a59441ce30fa5f4a991b1951d4d9))))
(br 172
(br 146
(k 8 22 0x33d9b30c818af10e2fce52c6206798ef1b65a43cd2f2be5fc2168fa7639c968b194f15a3247292f30e2dc738ef1364ec41cbb4f44ec6294f17e8b83955320ea5842d3d0f352c2b8af1b65fca7935266206628b19732964bc558db29e364bf8c541c41cad041a0e23cbb38cf32c625c9787f13e4ec5287990e52c778e730e4ccc193d13636c618f71caa18618a191f3065bc5b8c519e57c859c62bc2c6b98ef0718ef5cc979172165d8db1733dc5cc718c51867386dabe9d8bf87198316655cb3ac636d2d02c99e15e6d93e0c94ec6787d14a31438cc30cf192858e705d8c9364528c325a248db0f238836c618c92ce4bcbb36233d350db20e42cb79671fc2ec719632861fc6d8af54d0d)
(k 9 26 0x15213b10427ce72d45795f2ae59c8788ba7a21ed288f93b42c14a59a0622e55c8790b18a0b24e9ca0c538c38d1f41c16339d9513b43caf95715e4a8d88d7847b6239ce52d22546282a1071e65cc73a7a40c858f713d47cc28b717e2256d12322e43c4fc9d2d61663bcab2b62de61507286b2855c5bcaf8db156819852169e856d3d41c1c662a9e15e63d3f0312065ac7788b27e4cce72ce47c435430fa6044ab320a50ba1b4568e50312253d09a1ca4088d13a14ae68664a515450c910fa604b92a62be33c43d6f27e3dcad8678a7ace8386da1a52c2fe56d0d21e9d8678438cf5bca794d276818778818114c947c859071de4ecb91ee36cb3b5214e21a618b52664f47396f2ba23e819562062668f9072963bc4f53b14f36da702ad0319933cae94f47ca59231b63bc868ad30e332ad93f1eea9b2a53ccc8f71166bc7396527a2e48f8b30fa29c5a9332ba33c5f90b20671838d572062bce54d42cc4798633c778e35bcad8532d65949194321a11e434b497329648d0721627a8b8a711710d534b49b1332634ae96524642cab0fa21a694de86f17e1f47104a986394568cf22e29c2087d6143a9533642966794d2ce29cad90f26a3dc738af34e4ec54d0310f53c43c6553d35e42c9d8b317eb792304fc9a90f166b7a06336a98e31ee52c9daca15343cd910f36c0239c6b38ad23e618db1ee26a5bccf0c32e416f40d1f5ac47ca741c27e2ed071162dc5945d99e2cc6d86da4655ca994b0bf986738f709f9c655d1f2da19e58d6b16d27c5ccbfa6a1b687a1a0cf2e6869032ce2e5170e32ce106599ca968618ad9ce4fcab89f8623642e88d13f2557d))
(k 9 32 0x39d5b2be1467389721655ca69868f8ad91e09590f30cc3aa64fca5ae62b44d8a99037040ab8625fca6a3e61b5e23e599670c0a062dcc5a0e15e6d85185796a7b84ed0f33c68c6552b38c47cc288f85cb0a15e3e85c9c646c569861c642c672843bc42c2e47ba3e958e32ce27c73cb515a4c81f4a995f47c7199b21e55ca5aca21e4fc5f83e8e327e4bc5b96530e2a47b90b2b62fc568db54ca594a1862dcaf8db27e172838ab16a2b4678e321e5382fd3f27638c2e50f2a6ae88288fa565b47983cc5fa3e26a67a06062738b785c94a2fc4b94f0f22bd0f0b90af294ba89545c18640cb909545c83942156548db0b914a4149d04515e4148b88f1072741687512a2a46d9320c541ce30b917e2a50b4f423e5f8b527a40c879071e627a2a638d1f33c4d415340cc390b4d51f33226a5c8f313538c8d89ea7e52c192654879032a69aa9a15b38d6730c35243ca98e347c738f730a2d4568f35742ed1709d53c2754318a268828b78c92d63bc818bb294d9042d570e3535952ca14e8199927a17e8d85db7a236a78adaea27ab690f09fade5285d97210b36cb5a6a236a188590f12b36c618f30bf45c81aa633c5ac5ccbb0c34ac54d4f08739c4f8f70a53cc4fd7f28629e5bc67a1e25630d6d0a52e4286685952162945b8a73649ea3e11b5941b653c4fac62fc5b96b1034ac9f90f654b785aa5e13b1549f97f4d41c69791b23e27c959775b4cc84db162e5074b427eae88faae36c654e331a2b479885a561754d4958d918a52c7190b22e635532c61c647c27d0b4b4314f71350e34ed8112f53c5bc4ad1b50c52c316a58fa2d61f5431434142acaf18b27450d4f11b25657d3f13b23c2bc7796331e2dc6daa6296838a992b38c6058713f28652aca23e26a8290b4f525))))))
(br 192
(br 188
(br 146
(k 8 26 0x77937137574839af23e38c818b5ab629c60c819ca364ad97f42c7789b9e639c4b4bfa1a1b256883a661c64dd1f0f345cd39355641e663d0b22eb782848194b42c8f90d22e2b2bf9ad2ea5745693559c4b43dcadb36b484dd0b1b62bcbfaae10b56438d4b3363cc869172b61c696abe26e8288693520a55c3cd37206b289bb1a0d9594ba95d2de41c9695f20a38c8b8779375647995b26629c81ac609b5142951b16b2fc9b96f25a2b48f8e31b6a1871838d8f02e55d38d87346346a58a720a5ec30eaeab636d1b11b45c36d4317b22e6146d9af4b4b98ef11b11752c56d0b51446d6f11756547)
(br 148
(k 8 21 0x6d8ab55c738af4d54747c46ce72b652c9b886aae236829172165f81dd3715483841caf1ce998919471e6b6859cc18bf29655c8290b1caa7a8a23ea1856858d0714f38c868e72fc8b8f34b42fc968f71de43c568e516628c8f8f329c41c29e2ad0547cb385c9c62d48791721a20e998a994f29a3dc99945296858434af36ccf0e326e41ca108790b2dea7896a1a2d6b995b10d4cc5156d087a9e46d472ae23ea186d8ad15e1b68794314265cc696341cc3)
(k 9 27 0x2463dc14d325331ee26687a1a1055151b31a087a9e29a4146dab6a28a116a5d8839ca15e1926c9e6266b38ab8f7246ac8ab8999b2858a69c640c30ca5a3e58ca188389b85999e728f314d43cb980e5192a699e30d0740c1b638d4d19e114799732ec5ed4b10759cb69630bb0af38c4c96321e9185d830cbb38d0d061a063368d8e517239c7b9731c621e5f8c7ad259c5294b2fe5b4b1a3e17341c9b8ab172324cb8bf21a26e8797f1c63cc5d8a2ace1e6b48d0ada48cb1a1696838c8389b8f321653cbf8728bb38c46d1f0e320e61861972a690f15948c52d634b4b99672da55cae93320aaf81b2565451ee42caf9671233bca68cf266869051ca29a879031e658cb994345c1de2ce6d8d91ee65c8d96d16638c859992ae15e83a8a1ce9b8a12063cc8f98d2c650c72aa62b21c69195a14d60d6b0a2ba8f728a96a3625a229ad2c623ed18b6ade4ccc290b29655cb988fad216547cd69c529a36d5b12d48cac90f22e54caea8e1de12330d0710d3dc5f89699e14f3162fcaf14287896a1621648c719b20d953d05050a9e38c838ab216394a707b9de33c6d8b1a5a1b6878b910738d3710d2467383dd3719e142b189b9b219e718a5ae620c568c317654d1b0a295933c8d90524658c6c90b40c53c5748292d2d246c7299e21a8799b14a564b78f713339c77841d4f38c122738bf0f65a47282451b3dcb99071c620a57c5ad0f2b22d2b98729c681843d0320e2dc5287f42d5316f5fc54c85a6e8f85a496a065ec5a8bb16e39c38cbf11f30c4d8b5b1619e8788faa6172b98a7a0a5bc9990b2963dca28db51d35)))
(br 134
(k 9 29 0x39c5fa9a04d96a1de578e32c62754d1ce6d8ad88fa6a3a87392b2667b82be284410eaa694334254cc51b95cc624a531a49439c8b95729a22e62861abe2e6678d914d2bed48afa661bb614a186725687839da92fd450a12be36c7791f1ee58d670db26633c104b324a294b19434dc968266628f70f74d451a9a16a9b9d90d49bb306a692b38ce69732ce6d4a192514abe84945f5632ca23ead9b750c47d2d2be2b636d0f10f5cc50d4f2ce12d36d371731769a8e09c14ec705431b64d4b995f244a788f16e4dcab90f14ebf86d8a189526a5d85213b2ec619b23145ac7784518a0c34ed1f2ae50c9b8a72ce574a799220e4f98d2720e7164578d92ae54cb392522e30e4953b0db42c4ed5f2e61b69b8ab2b66349c8c561436c2ca461ee38c628cf2aea286d91f0a685ccaf4e4cf38c228a50af1b65f873a2e4dc33c5fa161b65b85d94f2862c67190e09ebf82484e4af58c5486d10e45c8598a0cf42c294579b62549f0e31de3dc5b9430cf42ca710b16a36c7d0519b625a42c559c645c9d92263450c4da1e08b4d45295d22e2b6ba8250fa50c9c94508a314c90e348c8900b21aac6678ef08a294bf8bf21e0f4704c918a2449198d2e5590810410bb30c3798d16a4e4478a71d42e8a913a2341de3dcb195d15e26cdb11e2cc518a913a234ab8a72942948908930e45c858c33524dcae97e2664e4b70a197e1ce9c8fa15e36c6199e14b246a78a12162c6be9b5146724d99c12e64dc5d9674d42942d4d4a7252c2098a0bb1ee39c6d8a71d44798516a2729a95618658c679720af36c1422098625c5495716a29c6c83bd071f436cbf19f1b66786da722e50f0c315e53c9a91f2be4dcb693b2460449761bc41734da8a696a0af36d0f2e66349689c94a4a86780c83d156124db1b223e4b4bf07d2542953927d29)
(br 146
(k 8 24 0x12b0bb45c7b8cf1b638c628bf8f741c59d0316547c51467a1621625657d354dc4ac9a95e0bb3dd5d0569175748392b634216a598b2b659c8fac60b9a8a8593b2de798958ad9952fe9d97713e3cc8f96326e5952d0728b9514598ef2ca4d4a58f72c62fe7189da3e5f423e5da6636c38c6788f2662cc56a6e3cc13e9da063cc598b915a26cbe99e41c7b8b7072a8a4ec59d374b433d1f1452ec55cdb17e17630cd910725a59c9997d58d0b56455c4cc9ba062bc73879a3e4b4c592b3522848d9171175154f11b1de29c6296f26658c4891f1c62b445d2b1ca22e798a59864b4448db50c0c33cd173162de6784eaca2ac999351595f4778559c636cad8ac8be9123dc958ac9b656c5f5451b22fc6ccc32d21734d5a91452850706d9129ba720ee56ca78af1de28442d732fa39c9692b2ba47cc59352caa38738b729e2ec9c8bf19e47c858b4a6a256b79333b22ae5093728e5d505)
(br 182
(k 8 22 0xe74e49d9a120651c4e51f29a5d46d8a3afa13b2062b6594db2ce3dd39216704a9a0e52c9188594746c2cc6493b2be33ca398b41448ca692b2867780db5353919e8391f20a46c85a6e18a30c142619650b751477a361de41cdb30a1124eca196a2b62cea7a4627647d0b0890d942d370a141456c41d4318a3cc30d1f31a51c9bb821b2285174a5172952b11b39c8f8992965d467861a0a35e9b8a712d28c30cc50ad14a83840a0624447c839232bc0f74ad2d3243bc8393b23e6c48b8c95347297206da5233d3727651c77883a8a1de8294b13948c3654316345c738a3a062ca95ad6079a3e2ecad88da8e51454a5276447c891372d48b8a3a46394ba90329650d5d)
(k 9 28 0x2aeb78b7a1e56442c95a0e63442d5b1072ceb289aa9e51ca69ce57cb493b2de4dcd89930e35344c8a71ee6a45094b1352063dca594d5ad1f11f4cc53cb391f3bc2d2859032666c8c510723e20636c892e6514b48b99036a4a38e70db3dc4d4d90d91b65d8839de0a71ce2bcdb4ac0b28397e1c643ca99861c65344b59f3465cc7b9331ce3cc5353720651c55d1f28436c2b29b99e2cc5d8c328e5bc738f71deb5a7208730cb59a728a57c738f316640c7798b21e53d231531c15a46d863d0717e564679c1266a2841ca148c5c94b29aa18b988fa9eba85bc50a0e53c52840d0f4dc4094724642c8f8a9b825d45ca0a57436c26e3d88251cb385198a20e578e727614f104e507b4b45a83d94a20e2c88f8b38f639c969732765fca3b5e0f65c8a79994142e442c9b8f31ec9dad207b1646d9674e41b6272b3a0ea2843d4d23e4eca28a51a95ad5d0e0ac6a186d90b29a5742a8e723e0a51671ec43a0e51c738f30462b48f90b30c42cf701e8f66294b15d15d1ed0507b1b69b94215e33c858a294f36c5c8f31c61b6a68919ee23ea387ba865386290b1762ba2ed1f28644a5214553c1b2a1aca4ecb995d2ea534ad95911e05ba725f8ef2b6514cb98f266664b788128e3146190b1e652cbaa5640d17)))))
(br 216
(br 140
(br 150
(k 9 25 0x2b24f49d94b12e50c0b731e5795930ce30f328c5685a8c31ce6d89ea4a45c15e71a0e14d2fc5a9530c347d030e35144f43cd290bf21a6da1e27c16e5ac7396d47d2b0e33dc244b30f71ce36c5f8b72b61f44d8a28a52bc28c45062494619922862864dc9d94b27a46c46cf7252798564f332a5b42a8b336c2d4b706d0fa4f4ac88f28c2b29b93e2b2648618af1564345996720e40cad8e309543d450b590f5145a8b7192228564e30a35149ea4a146494ad33c5645b4c9206534324c32e4154714946107245c618c929436d4d0b720c479590c925236c184a512a3a8648c34ac1d45295e11e26805a5797e0ea678c91b4434398a32a64a45b92514a38c4795926c129155952ea568a68528755a4a2b320a522c6188705a25c2b82c87120c38cb31464342546491e0e22686f1692b43687a0c22945a4db2d415912c751921bc5b8832520e44f87b0c4072529720963248911f1252f247c868e31ec8b81ac7b30c37823647d4d1ecac90d27650cb51720e35d49298528a32405a5f96a4783694612a294ad244bb)
(br 38
(k 9 33 0x43c3eaf238cc4a9a0ce1e4f320e4cc3a87d1064fc4589b15612c7185a04b2d50d56462d3d0556642ed232fa07792227c538992d4cc89b36c47d2908751433c27831a6796a488a70ee5488fa0a09140c829450be1543e97f2c61bc43c8721a4ac3b8488b538c7788f98648cdc9292fc5b8c18b70bb2442acc323e17e9590d0ba1d46d88f0fa13ce70ba9221547387d23e648958cf04c9e648c870a91e43b8972661d415d0311f38c39d73186154c50e70f333c5387397648c5b83a91f3246d8b53dc31420a469761b4b907996a2ac4d87d14530c3793d0da0d4bf8a92fa48c5b96333214510e22cf310f29cb192f27e4dc4b98a19e1e6618aa0f64f8718a736c39cbf08f88f11a2a97614d3dc8f96f2661453155324a4ec5da561233cc9589f17633d050751521b48f8cc98a1ec8299217e4cc30ce308f2ec08f4953332436d370bb1ee8d88d8ab1c66783cccf2d41ec6490526e2ea2e8990c946c479852fa8f85a8c92564dc9997d30a5141d4bf434910e319e3246286d0e22645b85d2e4af)
(br 24
(k 9 29 0xcf0bb2bc2e8518af3245f8c30f226e7b8469c6ac9a10e731e30c9da7a46c40ccf1b614e479370bb28d5936a1767184342d6844953d173664564d4a3e1996a4918ba8718af27e4893327a40cd29950aaac82d30c40c1cd252fc1592bd753dc6a49e9ce3a83c93b1141591743508a5482fc8f82bc9d9e64fca18a32066345d99e0ea6182a9567455902231ada89b2565a8a68b502bcf328643ccf1b630c55ab2265690ef1b6276649731ee28c8f89d96a5f45b8b497927a2b4ae832491564c30bf1156d0b5a9a4f5850754a41225a93b0f334aac96908f27c26d0f0b52fcb68450aa4accc8fa0fa29a53ca998615e5f9a12fa48c534c906493d30d6d1528289e82fc958b339c8185d1c630c3e86131e4f45ba4a47cb683ea9a5c8718b719233c5a86a491aba634be9750aa5a46493727a4acaf0b940c29da1039d291e6d4af20de36c919522d29298a17243c1b446848cc51f4b68a71321e49295e0fa48843c558e30fa5186a0ba39c4c88d12240c8b9595fc136579b61362290510f2061075acad8991b65790d19248cc30e7192186c79832de40d2b10f2fc1592bc7d07a0fa308c91122341749116e414a90518551725fc57ab218615222ad24149596d4ed45)
(k 9 34 0x2d648c5ca7a0da1c43e851af268422e73b12434628a7848864946739161e69184783e88f3dc9e95ea28b50a28e20af154b38a32da2069e9220a32561f54518448c5bd5338c032cc93721a43ca284592f22e6145c94516e5d8829464ac6658d53409995ea287d2d648c9f9172de4bcc193d14e57cdeb1e4144142296339d7902bd032de1f438a8a184718a29ce1865194a1793243eb0661c8d9232f6246b795d0da0948692f27e14abc8452fe634b19ce1d4515993dc30c091186678e354ccc9852664f4958cda46a28978eab98519993146544cd4522e3dc53a4a1c65bcb507b91b515a16e428a6187d19e2fc628dc95e2e4528b50f629d290b78c514f5f5452be2fa9190d236684515372c64acb68a2a523dc9794b02d0fa08426c5e4be98a4145d8b70ee2fc95a8a1762bc9e99511aa698d0bf176488578af95d4cc7b9bd25628abe8a327e244ec96d2e6634ca9922d45149ea4a0ef2f25bd452da3dc8d92f20a2d4b9963685b91996a4a91290b687d11226407d4149eb327144f5952454d0a72a45686d34a27abc85d16e57cbe98515d4a44f4a5266dc81d59537a22c4b8893144a8a196a6a4d0a3e08f32406f245891452949193f1926345347526628a929436e45aa761e4b4959))))
(br 156
(br 80
(k 8 18 0x22ea99071ee3bc558db34a27a53cad9071ee36c6648293510e2ccd2a0662464a8a18a9b852a1a07b8f316a36d252d248ca294a47d7d13d38ca6845d656a42ed4d434799430bb4ecb492d2be4dc6c93d23e5f438d0311748cb2ada2da40c1b630c731dea29251b21f4be89195626e8f8618629b63650d0c53dc47c6d82950d174268ad0fa5946c8e512a154919c62ce294778a729e4bc728db0a560c7b8b51b283852a0a062b0ea6873a6a3cc728f727a16a8192f0c32ec918a7a2e3649b9056a585)
(br 68
(k 8 22 0xdb1ce2bc5b840cc52468b93316541487887a3e4a42465791723e495850c6a0e5b45b9c622e9682dc2d2766148f95917605a9292d26a1921c65d8a9294778950fa868838928beab26489a23e23eb696521a2ec9285acc521aac93b122135a90e72465648190520e47c5483b9b63945d84d25a2453d41c8f8f32fa7445390f39a6d4d491724a3bc029290aa1345292d1225a8ac90313621aa68b725e4a4ad9452ca2568b92327a1ce828949b62068785aa0e1561f4ef2fc14d38d0716d62cbe881a664f456553103514c292913d45c778f71ce4dc2ac9e9071ce828f30f31ce4ec1f51f2b28783e93528a868838af36ccf)
(k 9 29 0x41c2fc45d6f0952ec8f1b631454d432562069b841d852b2634be9c610730a71a3e18a54d0f12f16d53419e92ab225a9ba1a13d5752909aac656c958e50aea4a4ad892d259424486b0a2cc799230aca0e9e8928aa5b42ec5fa2e17d1b671a0621a9485d8db20638c92a8a20e5145f4b9987434ad92311f59479879a2e40c598b391f4a4c30869231cc15e519c645c1f52912a62b5222e49471830d5941c5b4450e662c59871a1a3245b46d96d2be3cca994d29e5792510e1692921a754dc98a0bb1b21684f0ea48c308a926c1255a42e9ad29a48cc69992daac9d51542ca8391721ada8951073949a848cc522e25585038d5f0bf41c364b2986ac8a19ce24ac78951925ac40d8502d3cc728b2a764a49aa3e43c828b49592fa2fcb692309a27643cef0553dc9286153b43456491a0e2e67181696d21eb29050c519230ca794320e49471a062554510d28a1ce4350f20e2d67b8beb523bc5146f20a24a9b86490e4d4718db4ac1468192f1ce3bc5589f1662a4a784d9e626a7192b0e72fc5ad6d1353242a4c51ee13540c4d4718bf18a3bcc3199564b696b192206958719ce1c69785f9ee3ccaf0a1a0e918d489ab0a5ac91a0a3e8619170af3cc8f93b1b63245d8f70c341c1e65788b97628c6e50515247cc697d4940f34f4b7aca24a53ca1a8a63459599092aca9bb6a24611e8bada0af30c628db38c39c4ccdb1865650d29471)))
(br 148
(k 9 22 0xef26e38c3dcb49b229e4b4f309ba5a858a6857b52538d4a4626e448a68e51865c89baba352a5841d5310f56d3b1372d23cc7789a95e82859c9da0ea2860d0f39c3ccae95b15e41c56c44a763dc5f94f2961e641c4495d26e394bf9c68f84bd071b648c7294550c2bd1705c9e646cad92f1ee36c678e325a0a2976294af2c64fcc79370af27c56a0e26e2ec7995b14a38c8b90b16c43c8293739c46c172c196339c7990550c0a54d49f8a72fe418529ca2b44f90f0bb3cc27ed4a9a2551f5e436c3cd1714b30c36d0b1c64ec2bd1f20e18636c33d0b1c61867990717e1842bd1711719e179294a199930c6294d3943bc8f8919ce2acc793520e186718839b64ed8313c186a285797e5d85ac779862a4918778cf3cc5b8a197e1e61dcdb16938c14a45a160cf2bd171ec33c25451986314990678f35141e65296315a4d4719862166d8b723e1c65f8a929c3cc30c919ce38c4b50b27615e4146299e5c8b48578a530cd94f458cc31ce3dc9b92f2664ec6d95e2dc2ca61a1e28c4b8a91a933c39c87a9a1865d9bd17213e6c87398a2550d)
(br 188
(br 146
(br 83
(k 6 23 0x4b454ab2a295f15e5bc5291f1b25f45154315f4dc5a8f71de36c4f4afa0e22eb288ba364345748d9652be9f8aea0a0a556c4f8e526e57c9990b20a56535)
(br 61
(k 7 20 0xa98a989e9c64dc54d4b41ca28bf0e3434a1881a3620682917067ac64b49b94527a858b28b297647cf721638c5a877244578a123e2e46c8ac9b630c5f91b28645c7b9ca0e323ecd9de2864b417267a3e45c7791b153236a286c9ee0b94f4af1172ac564e31b679845caf15d52d8d)
(br 193
(k 9 22 0xc91842fce31ee18a7987999e2b42fd2d1ca0c5184a107d30c5f8c302d4f4a1ab2778970832ec448bf29423c79b420ba3cd450ef63c2ecaf94617e4f842d5928a54c7396535228a8191733c2ac458c32b428a52a5e15916a6788f8e330c838ab2ba46ce506729623cac88da8641ca2879a5a286b299217f21ab295d2b23bc9e9534d49108314a33c5d8550bb3246194515ab48648e505d02e8e7564e50aa2b49114a2342eca10f72dc30c488c528c3e88b0be8ba579720e357c318cf15625c469b60b716c27caf28a1032bcc916650c8b88f9de0db324970c91845f84f8cf1de5a88d90b1b654840c96ac62bc618b92865145b8c538c2bcf713339c6a4a98a9a7e6c840d4525a206ac93d20e1229a8db3944cc59d3d12d52c8d88da7e25ea29430b745c6d9e6278ae8458e520e2b4b1aa6206858574c945c52d5f1b24dc52d2d0610fa2446d92d59447da90b94f457c1d5372b66f48b9751370755d54b09125aa28b985d2a44dc86aca266468395452ca434434d9296be8869ce26e2fc6495347c0ba5949690d20e4887d0e2234b9286ac8a98a14d423)
(k 8 24 0x54c9a88917e2a44b8d90a31b2648968aa0fad485710d5fc4fcbf95e1e62a5451452ac40c438ab1b2514e30529926a53717d63415445d594f445c36caf39436c6195a23654cb788ba7e5f456d4526e2b28f8d39034d439d2f26642c364f70bf16342ce30c915e4dc5d94b28a4b4718f741c1d447c0b55302d40d5925a46c4f4b1a6a1634d4ac8ce236d48a995d25a7188baca14b595b515911e2bd4531a2ca25a5945dab27984f4999771b2858b2aa64d44b5450e328c8b89ea0e6358f0af21647c47cb393525e81afa0de6d4be88d05a594ad33c4cc8b9454349117d042ccf13d45c578baac8a31e62b42bc8d3aa5740d47991f17e22c3b9070c21f4ea95f2ba648a9aca1e61c63dc7389f1e62dcaf05b9925183249139450a7a26c559c52c638c838cf1e621c3797d16e22c228c515a1f4828a5142594c313cb9))))
(br 150
(k 8 25 0x236678e315a5ccb196d27a2e45d8c306d9374f4b58c90c25a45a96326a56ca6a064fc1ca9b94d2c65fcad969316137394e319209b9ca6791725e52c528c91e6a297526a1c65a8bf14b2ed0b0e8a1638c7b95b36a614de8a517630c878a69e66c8af8b925e19e36ca695923638cada064d54f0a6a1ea191739c8787d15a29ec58db0aa58c3a8ab2963cc858a31b23dc5a91b2b63249aa462be4d4cc95b1b2324b58e8a9a53ca18bb14d46cc58729721e67b84c9ce17287a3e12316a7b85a97640c6191f1b24f412247c649692ca58ca187d46c2b9bd33c2b236c5689b0fa819992464d4528b70ee25cbf8a10ac9766185d95e1766c9c614d2ac2d4bb62c1b4619720e519e50c478b929adb90f33629461a8a838bf8db16648c30ce30bb28c5a8312c61c69f8a7a3e2b616a9fa1626a6c8858db4dc42c9f14f18645c4c88f8c358c8389713e36d4b0719223658d15b43d0d)
(br 154
(k 8 22 0x23e15347d1b073a8a8693d0719768390b0a110d514db11f0a52ec618ab0a53250309f1922ecaf8c329639d591592b41c639c39cdb28a5285290e41451559132534558c327a7289e8bb17e2accc9371de434d910d1af39ccf0cf1b23bc40d3727a47d0f0a50c31c68f883a8a43c5f8db15933c56d990ef2366c8a28fa2a8e719e26c4b90b1c64395907195241d0314b28c0a83119e8d90711e3dc46cdb24638c4dd0f16a2ba2c686ab22dcaf15a1ce72848caf1545083e94529e25c648e530c434186a2a0e52c738b523e5d8d927ad485f9632a652d6b2ba2645a8b199e8d8c311f1cc33cdb11f3945354f12343c21a5da6610f47d0b11f41c11f4fd8329e564a293724636c5d92f1ce8184dc7452340c6c8ef21e294a59654f43bc8f92313d40c3bce70ef4dc4f483abe42c39c46c839ca254cf23c91)
(k 9 27 0x21e4cc46d05186a28db1c647c7995e0e3515590c2064a58a2a7e26e0ada3617691a8a2fe7189f2c6868a2a7e4cc8f9ce14650857ad250c81842ce320e22e43c5191f1c6738629de1422a83142d14a2bcdb0a522e0888191710e678cc8cf14a5b8818a323e52cb596530c56441c8f9c662cbb041c4b0db48c1c88714e2b4308c311a1542d2d255848c2d1425748b9c53120eaac82bc2d5bcc798b6a445c52cc51172fcc58b9ad63bc2fd370734bc43ccf077a4655848d0341c2eca110f1863949b9b62ca2ac1886da1e3cc45ccf56441ce30c4aba2fca590f2b285a8a16531443c0c5232bc5d95905523448cbf15a1ce528aca3e08b90326638c838e24146121622c568a12b2664448af394b94f431e16691936b787b1168190b23e2b4e5123594a58afad661463d8b0af1ca9b86190f26e62c3785528641c8594d23e5c843ccf0e530c778e320e2b28592f0ee574a588d5140ab3942b94328a2b457ccf186819b69e97d0c315e45c7997d29654c38d3716527a5d89192f13e3dc9b88715c8d89b966528d09452541d4529ce15e648b524405d14a1694d23e43ca589b92a05a5da7a122cc879aca0c329a4bc5f91f4f4e32fa6d441d0519254c3e87513f46cd9))))
(br 166
(k 7 27 0x27a10f1349da8653c0c49dab6192b689a88a868d91632545b4711e66947285791710722e7289d90b2d259cb195b43c169434f4112c69a52d26544a96d1b21c4ba97d0fa2d48fa0608aa28d498aac8629427541d5b91690c2064d583d17e2ec4898928a3243e93b2e4285b508d0fa4d464a0a594c292d)
(br 172
(br 146
(k 9 26 0xc33cc164e52ca41c41cad2c62243cd1f15b16354c7b89697653c6d93309b29e2ecbd95f266b78618f350c23c7d1532ac2a681a3e17636d7d1034dc23c8f9c625a2a42a45a9361866c8590389b21e6968db0b540c8f83894530c2d44d9c61642309b3150b0b496a2a441ca31123dc0e2439b20c49682c9ca1cb061920bea16678e7286136324db0d92ec2ec190c91642ec57862c184b4bb30c2a4388590e50d1170a92062bcbf19209e5186d9e615e618819760c313cb51b25287986d12d22e18650c4587d146368c50188da8fb06136868be9ca5c823c8929e26cb792f42c2d5671ce514be99e50c5f8af0bf11f286679d110239cbe9d940c2047197d30c15b47ccf186b28618bb2cc4ec2c86187538d0d0c312d3dc718f31ce2bc6951708122c47cad11750c3e88591a1ee869721862e49e93728a206be90d70429e6795326e4342e4c31de1ca71a0e36491023cc329e8192f16313d47c5188f1032eccf0b91922d49b92e1c65682ed0d3bc5b88193e19e6288f9661c6a1858ce32fc40cdb057a1a7b881a2e2a638cb797d2be4cc5b8db0b96a4628bf1ee2a6a594526e4f50b0af1221120dd6717230c629433942cc3654f1c61dc559172862068f85498a23e5788b9863bc6d9e63d828a85937394514892863145d50d2fa3bc2251f10328c4b4b914f22e38d650e321a838648c306430c5cad21e67b8618ef1c62e4798db2bc33c79952364a7)
(k 9 28 0x3247191f21e41c22e22e4dc858e3394548b392a9e88b14f41c9a8b51ce1035b471a3e2e4cf16723e2e4738f72fa54c6d8e316a5d84cc8f95b20e40c6da7a145103081664b91032ac28c714f48f83895e206968db59cbe95308f8af2ece316a6184d48798d06453d2d06f4dc3d9992a65f4e684513d1548b9b210f14514545c26e1d5033945150f59c9a89509ba6a394d90c339c26653d352de8fa7a5f45ab5220e192858fa21e5c85199e1dcb68b70b94b4e6872b6e1cad09c112e2ac2b87110f3645951f22e2a4514bb0e322e5f86190636d3d2cc11e8394b21e53c2cc679ce3526c89d95627a7187d23e5f4a98b526e778738b697e1c6a795d22e11238d0b1632fe42c71a7625a8f84bb1a0db56d0f1351c11c62552d33c4b4d9036813dc13646487b14a5b47130c10b324bb96519e43cb1975186968449177044a8a97640db4dca592321e9a9732da2546cb520da5ca1a1070e31e6578e71ee2a44cd17594ec85a43a8a512a1f43d0b20942a82a25ce683cada634164e516a324c514509a40c568c91e658c7291f0e50b913f2eea2aca0c5992ea5f438d6d13d7347b9d916a36543))
(br 146
(k 9 34 0x1751432b64dd6522e71415a3db0a30a8388ba7a22e2a8230a34acd297d0bb2fc6294a30c578ad04794a649c5032154828ab1b302ab6a6484ed1b36d9505512d36c82b0a192c79a51374f466c79aba055654b288f08f3246f0354d4648c32a645c97b2a33c829b93666849e95d2ca2342e8c52ea63c3c83247d2ca23c6295d27a3ccc795e26827d8509419e0b48f97329e50c799b918a63cb2b2a368654c926a6148295232a2ca655535f439c9a8ad366734dc9c520641c8b98f20a1749e859aca574c29a52fa6c828c45cbb1547b88d19533c5296518a2a4368ad2047104f93b26a2bc5586b0e650cc2841d2b3065d4e29b922e5688f0ba2a8390b32863641c85d23e4d4a58f669430adca7a5f403a976ca89f17e9683919e324d297d0b46282aaba0942b46d152e8858ca529c45c19e8595b2de38c2c8478ef2e640cc318a2165186795e19e838d09ee3883151419258c958b745c17652a360e72ed031b631445c64a1615a7b8a594315d1ec8d93d14e14a9b8ab2567986182b9b23e94228a2762681922fc618fa9a8618622dcbd89a9ce36c2ec628b70a45a92f56cb987390b18a47d4b10b53c8b9050e71ee40c718db35e4ac62aca2964dc9f9b220a4d479aba4f5a911708b91f1c64f48139c5f8cf0bf3dcbe88f0bb22c8290712d19e58c5590516e2fc8f85f9ee4f48388b1c61e6628c219e3248d07b11a33caf1172b40aa958831923e8a71531e62fa858bb2064ec8b88d17e6a4d08811b4b9)
(k 8 27 0x2ec2e5532d6704b9a8a4fc9d9372161f4f712d41c778e315347c2fd651460e2679a918a2a4ae87190b05d48133cc393f2fe38c958af5145756d0b92dc968628b20af5148197e20e6d88b8c5152528294c52853d03e8a14b4be8a70a5704649a936417ec296a0529052beb589927652c5a8ada8ac28a11b257464a6a2de45c778b28b283d90f20e4ac7995d4ecb58b34f42ea38a0a276d48c55144ed1b05ca7a8f97d0bb38c14a9e89e9c66c88d96a16b47cb795d2b638d5310f27a57c5a9a92fe4fcae8c2ab652c8190b18538c47ca511e14a5991b4d4c3))))))))
(br 140
(br 172
(k 8 29 0x19524a3ccd29652fe9d93d1ee062a288194b2fc2fea28bf45c275470551f433c39c9d50c2bcdb19547c1066187d07d0c42689f05a2fc1c4af1ee1e822ccf1b450c9d8f32feb582fd255bc1b43a96f1ee53861881a8627650d1f13e1a9595471b659cb502f9e6114b1a6e2ce2d4928a528e2cc7b8a313a23c4098d2fe24a1e6a284ea1e1d43cca523e204c31a72a6b18799675bc33c4e93e1e636d371e41c62cc9794b2867983c8e351c51cb531a7444084092e1653cc4082a4dc2bc9f3146490d0c90f30cf09b40c6daca6284da5a13a45ca50a52ec4b42fc4dccf594b50cf25448d0d0a518a33ce30a5145325330b50c4a903e88d28ea29a535a08a58d6514a47c294c531a5b4b9)
(br 162
(k 9 25 0x9b1bc9e93734e1547988711e22e598a330e2948199e36c448ef0c50fa738f31ee1365d86794619e2a88194a1325789688295e45c4b5830aa0f44141e94ab589683d8af2a4315e422e109c57244142ed174ac3dc45ccf1e438c33c8793645c2a4f314a4ec4f92b1723dca70611e61365d93b25636c51cc51792944b43113e2e457a4a15e998bc8bc88f2ec2ed3b0718c21e831047af252c6d8bb43c0bb1bc6120c1e4f317f4ac0d4af30c17422e7392d18a3088d8fa22e9985294718a22446a060fa9d8518da0fa5c8c303e9331849285521a4ec185370e74ac185432ce2ce8183091a1b44093a18a36caf16d72406a308550c4c91172ea51c828628db11719eb585997e0af1e4c30c321c2bcb90f419e1e8872ec15427caf11734e4ccba852afa0fa4689d0a3314369bd2a4438519332e4204c33126480cf40d5b12a4ac5f90f1dea38af1e63dc4b87732a2ac3155f22e29430c578950da828548af59c11257aae53b3228e306bc98b13e2869595f0c345c17e47a0652c51c61a0a256e3883b1e0c340d670c31ce5b8968c32cc30cdb0bb28623cb789f21e51d3b15b15343c7b94b153594828b6abe12a8b89f1250d657847a8e11e38c7d33c4ec2dc4d15e1ce7b83d14a1c61865d8b31e6b29472e426428c57aca134ca8a91655e4276518e311b2cc7b97917940da913b1544ad2531569)
(k 8 29 0x66d532de1435a49d9c651cc683e88205290f54d6913229cb585a4db3dc5ad1f14b5e4578618f73062ca6d85d8bf1ee66436d6510e3cd6d1697442f2b2b7a1b62945518525436d2551c9290f54cc69732fe614b197913229c5a4b52da2bc5b95f65430d171691af2b6618b32de9da5a08b8a58e716661ada16522eb6af24952d0f30c45a451d656f4654b2a8622ecc89695e27c8799e12b4eda9010a8614a9d9472e46549295b23e3dccc8af14a57cbf97920a48cb192b4dc184d293b0a527633c23c50ca51021052523e1f47b8a732a0ea1e9230dab290515e6487b8b931a324408b5314998b28b49864145c8c5a4a2d6628a3822986414979630ce3145788b2d66e48b82ab324cc538c9294186528f2156665950672ae4b5374f42f2de98d2d2be8958e305a90e678529b605a97e5296e14a33c9d8db2bc5e49988d3aa6d4be965324629a916d414a9)))
(br 156
(k 9 25 0x13d0bb0e6a2862a4a5cc2ad2b21e47c21eaca1a159434839c66345157d11f24641c86a6e1b61b64cd3d04c9b6918ac9561de8b8f70c93cc3e93b286286738c28db4ac2950718547c1de3ccaf1ce27a838671594dc62d1f16f1e4624e51ee14a6d97d28a928564af0b658c738b717e57457c839372fa8f9c61d12b2928a523e4ccb194336a16a36c52b0a5142bac290f6e44cd370db5f495a1a15947c8694322e2fc9192b36a4f52d2242ac839652ae4ac9e8c69c65f4729861c60faa290f0e347c26cb32c630c9b97d5a44e92b22e0fa6c8870cf4948f84dccf4f41155d6146d8750c2a8a5748398a6f48292d0879052bc47d0320e4cc5642bd0738c38c9b1b20fa598db1850af564718aca7a5f8a292513a5d8de9451c636c5d91f4ad6508faca5bca987d32424a2b64f4a192b24a4dc43a8a575850ea3249690537a2a8564a99430fa9288388f93538cb195740c176a29e628a95895a0a36c5150f5a45a4ab96f6149295f2fe38cad9073aa5744f42eb8aa289aab24b40f64f50718550c4f5231172cc878db59441c87a562ce828da93d0aa8f98630a2b2928af1b225496a1a083ab2c290d6344ac5bd072ca4157d12520e2ecda92d06da0ead9471073dc82883a6e2ca4b4478c34f440d1f083a3e36cae9c617645c738c3185514bea1a528e20551464f4b19863949691724608ba8a5bc9192d30c186a29ce578f70b3986274b18b309b3bcbb12b3cc494b50f328a5b8a2861a0e6d91f13d4dc0e641c82a4a4dc1e86d1564b44e8a9892a8a309cd3242ae594aea8a718648b525a4ac4e8d912a16a254c337a6a428cc54343bc594e32465a4615031173cc978f71f4a1)
(br 188
(br 146
(k 9 26 0x51caf91728a346ad8b346cac8a39e640c26d3327a42c838728a19ce47c599ee1ce9785d86cd4730c8f99525e42c7993d20e40c729c622e26a50d0323639c38c5f0e32bc17cf315926a54d1f1351350c497afa1e62a664aca0e346ca295b23e27c7792f51ccf02ba5c8aa284228c532a286648649b921639d452ca3888d1650e41ec9e95d28a39c8196525a45c4189f0c46544d0f3176216468f713a0844908d26414a5d93515e4b49e8233523a81767397325a47cafb0638ca987532a1863d8da0ea5a85957f55c352648fab482067291b1c6678b51662dca18a30e530ca38a111b3bc628db1ee10342c8291723e50c5a8c318a284f329c2664e89b91f14540c9685fa6a0c538d3d2667285fd4528e17e9a9692ba594509431433dc831de1ce6d8b59536542fc7196a0db2d47d07d12d244751472164cca594327a414819171b67989690327a1dcbf8a128a244738db28c2fc2fc7b0ea28c9689b02e86d05b1ec5997e3cc910bf11421c770e319e40d5716e36c509761660844888d0771eccd91f08b97e7b88f16e29c0287d17222c798a118a28ca505593625a514cf17e36c3b91f2162668384b50b4f428e4d917122286b28298f31ecab88197e42c2ccdb20e20e9e97616f5148592d10b4f4839ca648c237a59460d5b34a6d54b30a5acbd8a54b4b792f2ae40c54d331bd32a8d88d92f50c2a8859574dc1f5d52fa2a6b482a8e31ca0ba3b89f04526c8182644527438cf310b5f438d0714a15e244bb5145a5350bf18654ca19171562cc4f8492061b41b4bb0308fa2eca595315638cf309a0ce51c7514755c564e557417e7193713e50c968f70838ba7293514a1925084929cd9)
(k 9 34 0xaba6640d170e715e918c195752c40cab95257c5d48bae615f45c919472fc55c48d452ac2be918b9a6617e818b2ad6d382e50342c2ec678ab62c2e42748194b514ab8a30aa2442aeb2a1e18aa3a861ce2cc172799922bca118b0ce2a4738a558c3cc778cf47c43cdb10b054a16af8c324671a7a5bc8d87395d43459ca5aa60bb1925bcb48a9352394d395717e738ef56c20643c4f56728655d452c647cba94b2de54cadab204528e8685f14a154728f32d25b4d914b082a46246798e31b631448a8a50c33d0f17f43440cab91f18a3655911f12340c678a11b24148d8f742cb49534dc2d69b9031a948d7d09b857a6662ccc8aca4650c8f96914542c50a7a56c4dc829732b2a58d90fa434a9a0e0aea8a55cb996315e62c48cbf0cf42c2acdb1232c671a7a3648691b14541c3e8b6aa652cada5e2d433c8d851c9b94333cb521a2cc4dc9930a2161e6a39362d65653d16f21a23e38c839035b4b488f95e4f42d5372fc4dc564b52dc20e40c50d1b2465a90e26e254d907d2ea648b2856c8393717443d5915648c4389baca458f310726e3cc4394739441d431c64bd450bf28647c858af9922069b89b9e65149e8871b252858ccf065c9142c81a6e2fc8d883a8648c38d470cf47c152678ab13e2cc8f93721e28e6d8b543438cd90950a1394b708696a2dca50919927b94e0ea39c558e532e58c818f32fe8b82fc2daa39c66150d1e640c8787190f4f458d7316527aa18b194341c58c4890331eac8a3ad221a55d1730d2d071a0e04556cae95340c594f71de39c3e8838cf2fe43d3709128a39d0d0c352c27a6194228a19e9b99b14530c87a5a12230cd910d23621a718ef1424ccc790320a43d470a995f32a56d7520a43c33c1dc71a8e415031ee1c68388194e17651c5092d20e85854a6617e9e82a9b216354c6cab25fc43d3747d35))
(br 172
(br 182
(k 5 18 0x45c6ca76bf99b4344ecc316a51cd290317f47c325370b5a6e7989ba7a3952d28622e5ac149726a46655d)
(br 146
(k 9 26 0x1ecf30f63a9650756bce28ab13a28e5c8f328a6a5c90629e68b9370f342c04d5a46d8f68382eab4b061765f90b0bb4345c8c1a8ebf88f8b317e071afe41cc793b2064dccd8b372456ccf1e624a5a1ee2d45a49d0fa154a388925a1c881969021514d395326eab81c640c9b86d11a3147bb922492d0c515e798c31465384e86d1a92343a8d493e4b4084af0fa18859486945104ec82105209e47c4595321a388810bb0c45a55726e28c5d5a90fa2745388932441ce502bcf345c3cce72064dc3cd1f1ee38c4f907087394538859b6112628f219221a5f819e81aa63dc9b8e72165143cc5516a1765f9471c60e32fc3689f1462ad0d2242eacb98610703147c8684f9ceba9890fa59cc290326e22e66d5d10b694b910b2ce728729651ee598a590b1de45cc3886ab64d42687d2663cc478a3aa609aa198526e40c9e94516659cd2b82488718c30710527395714e1c6488a396e176559670bb2cc2eccf13e4cc8b864a162860524b452a167983249d1c6818599ee394d9)
(k 9 31 0x1862ca10f2e443d6530c678951ca57d451452ac5f90b25a13342d37064d0f4cc538c336d3d18a28a4d41ca43d3d2feb28ccace55c96a465bca981dd3d38c59c614998b92465fc7b95e5acb797326e18a5387d2868381a939c39d0f14633c43cbb1ca41d4514338d3d26a5bca993712d42c324c50fa2d55b00c461a8a50c5d96326e3953d2ea1d44a87138251c6288b90f18a26e9d89ba6633c4dd0728e2e6a18755942fce326a1f45a96f2a681883861830d5758c9da6a5ac4a8a51925d4574b598a2d4a996f47c234116228551451b430c9d09d4dc66d6b04529c2e4e5059a1e41c750e30e32ec9ba3e21e1d42aa861692e45b89f122324678f30aa395174f458c7d16a3144d064a161357048ba5a3bc5396b35a489c9336624a998d1cd43c9b835a8ead99918a1071b6e08bf31e38c61a8a28ab39d92ba071515851452e4a182ec6d8b1986e08c508a664704e31721c653873a86764b395d5944dc2553b6a4276489a719259cbf9990e352ca39372865acaea3e86873421e9a94b11e59dc12d61f4ae9571e640ca390728a23ed49863bc48d1707150c434a70a74dc2a8e514a4ccd9)))
(k 9 29 0x20e50c2b657cb28a919b2da2ce95a0e1422ca228952864b4a75141868794a9e87d2a62b651d1b052a7a8f8c580c930c594a51c43248708f2bc798951032853d13d17ea38d91053dc40d0b5144156f14554d1710b1c611f22d6b0399c654c82986026ca199e3cd4514a9ea2e022a8a9e9321427b8578fa2088f96a10709f4ad3b26eca93513b2be5954513e59c83883a062cc4c8b72162167991f10562c16c2350533c4146197e19e5786194e0ef28c7998a4dc42ce34f42bd352de1f47b97218728a07b2ed3b29622e50d030af5b41b4ab17e2a4284db0b947c43d3713742c28e859c69e87d16a3dc8daba2ae2ec79813a958ef30c678b515e10b4acc50414f428a7991e052ae88304689d0822bcdca8a4d4bb0d93242bd1f6a4042a2aa61b2a183ea5a0fa088204f323e42c649052940f346d3b145296a985d8f345c978574f342c4d4a29de28a9e89a93d25a27c5da0e2567b85d85da0e6d9421350af19e38c7b89f5143dd9b2ae28a5f98d0844ed7f10e28c468db0c31d4b282bcbf21633c7d18a10b5149684ace711e5cc6d90756cab91f2ca1f4c90738b346c47cf30f32568185fa16166518811de2867b85d93e27640cdb10b15747cc5157414a50168598aa3144d20627627c648fa28adc83e9652eaab83ea3ed482bcc90c92fc9b87393628a7991f21641c41cef26a2867b8e3064a8a67842c8d88f154bb3647108f8c52bc5f833cf32742dca308291b28cb311b28440d070a31e66187ba162062fce309d26a5144bc67ab62ea9e84da162bc2fd1f0ee0cf40d0711b4ac40ce315f3dcbb2e525)))))))))
(br 97
(br 177
(br 129
(br 131
(k 8 25 0x2b43387717610e2781d4578fa136338ad0ad1bc494710ad62c21c9509ca4a4649693d2be5344b48ca7e45cbf07d17e2b48b97327e26c9c92b39c9d12533c4e4578655454f45294216a6283162649d4f446456a7e51c678772564e51f11f30656ca793f29a39c6796f2c251c8789caa64657d14a5149c97e18c4c94f07e53448d0f2761dc5346493912b494af13d24673896a7e0914f5191230a14944c919192628b512507d2745a90224a67892a2e05695162c6c9690f62d4a686cad6a995b2fa4b49ca3e39848c9d8cf1b24e4a691728e27a488db5143a857a325385d925123164494cf23e294538c52e459c51c5351f3222e44d83893a45c51d232764ac51ca115a968bb1b24951b)
(k 9 29 0x1450515194ad0f27e2d4b78bb14f42c6c88587319659ca78a74f442d590bf28a59435979274bb8a8a3217eb58ce15e3b9930e714c3d85c94e57cab8cb48c564a69232be408ba895a7a5a4658812b25e4969772961dcad85c9652b673a6a34e28aab83f2ee61c4e8b395739c3b90b27e57cada761ce2325faa62d69c89187d2b65c45391918a9284f48c88b2fc538bb1422cc6293b2161ce59c9d94b29a464a88c91021ec9aa56558bb95727239ccf05152b39c9a8a12768d85093f0b93144e88716a54c4954b11b4b45993b15e43c738ac99e18a828bfa722eca6a2e0cf4f45791b22e4e49a8e751c0872643997e2b4858bb2b64b4bf85657d12229496817e9e93f0d638aa62b4f32962e6264ad91733c19243ade2962e8578438ee3d8b583594b22e4e8a612321d2b14b46c2fc8d8e515e0ee5a94f08e0ee3989d0ab9323585d02449d1325acbf2d22945d95a23650a6a14f46d470488ee4083b8249ca45cb305784a84aa7a464958610b62cc6c9570fe558cf13546ca388121c568a532c2961e61ec9d21d0f14b09e93555ca592d1021f47995921c495170f62cc8c9472e4464c88c397e2e4ab9251474f4b991727e2049195927229a6c8ab29d1f))
(br 93
(br 115
(k 9 30 0x28e1fd431072bc1fc6f2961454aca6a6625250877094a2e51d4f1174b47982bd0748c26659c592862844094f0ee7182051726c45d5512b2aa9a883ade33c1332a638c591728c94b1565549a9de22e2843f95329e2ac94a7220e66450c919332feed9050de1fc6796f29e5749c94b1674ec165830ef3ccaa89b1424ad3d051caf096929254cf2468384e4a790614aa981f1721dd2b11b38c4888d9472864a4b78de0de3f83794b2b260caa8b50ea4642f92926a2449b0286b3ade41c9b28c45cf31de868389733821d41886d0c23945a87f4ac559231023bcc08490ab14c9c8e526a4145a8751c66a4550ad2742746f07115aac88c87212a4184089193a1682743b8ab1c4408cf10e5c8569352324883cc8d94321a3f9391c627413c8387320a418b91165281c51b22e4f48290d08b3cca103b95a0ec5a8531022725087513a15a3787f19e51822c3f8ee564528cf1221bc4985297228c508868a14e438d3d1744ac409330924d49c91913a16c5185f16d0e43086f0fe1cc419592dd1f)
(k 9 46 0x81266594d39993164e4bea0e19cb78ad2ae5149e99e2769294f09999e494b496f2c24f54726a11f41d292be54c5280f88346c09516a1848341cb795f10249421c910a39060fc9d0950cc338ad1e67184a8b604b3cc4895715a5594b0f341441c2721ed1f10616c952dc10e4a841a0e53c5685b8f329e2949d2962ac38c910ce8c847d2915621c10e4a94f4345690524a4648d94b0732dd171460cf47c41c772e414c5b87b21a2e49c87113a1d416e20e4a90d2d22e51f2965bc07213c1994b47c5c94546c3d84f4af0f6a79c62364085790d45c339252840418e65ccbba3e55c8b96f0ce28c559252366791950c14c5b8de05690e1dca284ea0e1742548b0ce08d8ee1bd1f2ac5199e2dc5094742c4982bcc391909d25439857a5224c53c8712d42c2bc530ce2165b84ccb72845ca0e08742d5f12956c9a86f2a652c9d8f334c095174cf2a652c9c97320a4d49491912619c5091b27630e464f31c61bc9b11f041a3e254af10242c43843a2e2ac4988b8ce244a787b28628c568b913695816c578cf3ccb3857a8e2ac4189317246ca18fe05095e12c3097f20a22e4383b10257d070ce2445c89b0de1fd230a89252be2a286a66574a795513315f45c41d6716560caba8a2767994d1330ad51d391172725094b092a729583789296e82850a8609da3299a7a22e5584e49514a4944e96728655cb9838a324ac4e4a108b2dc9e84aa0a28c1168b95a8f8a281dca54642754d2e4514a3a6a7788392d0922463985b0ea1c44e813d2d1062547b14619c4993b21a2441dd1926642ca186f0fe2bcdb))
(br 57
(br 115
(k 9 25 0x830cf2fc9e88292b12243c83a3e05e5988392b4cc5150d11b256614ba96527a244829c628a46d190672322ac7513d0db0cb51446c530db64cce93941c4f5350838aa3b89e8f30cb43d0505387d20449ac211b1b63ea32274a307f14e2e4388772320fa2289317413a9996f12647c658e307a14c5f87f0ee29c488a12946281fcbf2543cc2568f929010922a592314a4ccaea364fc2fc658e32b236ca5a7225a1e68d8a5a5627e9c9172464a50d04895947c9c92b4d42528d9392dc0ce458b70fa1fc54c2f10e8782361dd7141c799460ee5596a4b45f93913941d530bf654299831e638c38d9327629c6056912b4144b44cd2927e4d4a2a1e2521fc53a3222e38c41d1b33c54d5d16728c41c99ade2329e83e8e336caf13d25a4a45185313b5cc665432da30a488a729e36cb088d95120a4a52b13d25691859a8a2ac515171234e4e522e999511c62ccaa94f28612c4ad0512a5748f85d52b4d455d3d25a2562bd0d3262dab789e8b61025594b0a19352fc5952b20e25a9d93313b38c4b54d0a8a6ac088b8395a429445d4558447d052ae8d89c8c29612729594318129c5582aa3e4f4a28beada4352913d07741c948ab28cd9)
(br 131
(k 9 34 0x29a8f9334353b2a6204b08b90af364829450a12a69293d12525a4884593d2742fa4e4af4a4498b988329c5c50b08350c10663c3392d28a10c9e8a72bd2b15725a19e8689317253d0f0af45c36432c64899a565795b46c244c79a52b62645087728c2bd3f06788b2444189912a24a434d907e2844e9450ee38c8b93f57c15b272494cb2163788b0724fc32c8121e45c4990e1164e48791727a28c9f96e1a34ac9f9592f25ac8b9a513a50cbf11b36c2dd2311708b8a72fcdba5616e359af33e4fcc18db32a5acbc95115727e9e89ca5a53c6784e52950c5350f2166989184f486a72554a882dd9d132a2894a7e43d2b29a256a183aa1633cc194f23e2b64aca18f62a6658a1a3619e2dd3306752b21c8d9330ee2be53848ae650c8789d1262645b92315e56ca30a111b43cdb13f2be71ade46436c538d919e2dc34d172461b68791f23614e9d88d84396a6588d9922b448ca19832de29c8f93b1b69c88f90b2de4a4674c191f2a62744cabe14e8784b0761acb387731656cbc8b71b650c919460b546ce314531e59ca796f2b22a69f93d12656c9c8c922e2fc699232bd93)
(k 9 27 0x49448a1646c8c92b16e5b97710224c4e85ba561bc5dccf0af2fc4885b92b1e64384153524a5645595325a4f5570959c69f82bc7708346c2324341b93b28638d5f19e21cf32b6458a89712b250c9493b27a2ac8693f0771ca57ade26a4f48c8b515a204488ab27e1425b89332c22c5b88742c2ee79a7223246c558b32562dc9f94e216a5a3e23e54cc593928a59cb094f23633ca19732962664189497e24c5992b45c2fc4cc4fcbf21a4e45586f26a29c8da3e52cb394310b4f45988311b33c575191264ac7f09f99e46c868539e669c5b97325651814e8594f45c9e94320a464579a62ce0cb59d2d09daee8f89d98155c59c7f0cb2362b4ce96e16e25a47ca71b22d50b0cb29e2fd450b5a526987993d2662cc244cb29624c9da3214334d1705f9a72dc514a70d355c8f99f30665c9e869ace2525793322e2868691929695a1e21e5ac158c520a4345781d97e4e4929190a656c3d816f5ad2b43cab95d21a52c9c8530ee4948c95b1ad23020c45a1e25a8596e2cc5193b2b616e6587724a38cdb)))
(br 156
(k 9 42 0xbf24a83860c92a1a29449a0e55cb798f4ec38c92a8e4d4b094513b4a4ae96b12553c5b8b9a7e10d41d2b19b3bc25671abe25251cbf10d54caf0a7807d3b2ee63ce199b30657d2530e838ce03d95e4344d95f16e2fc77a0e4ac9493a045894a5657a1a514ab9ce1875fc9596b196558e50cb0cb1250ec9695328a4a41c87b25621a67a0e3bc558b728c61ca389d4f42be2529293d2ca4d49d96b29e2ad2b34c41c738cf28a49471a860950b995e33d7130e21a959531c62447796517d122a2871ab20e35f51f12b5550712b2dc9e84e9ce57c55a661464ac71a960ef4343bc9d36c27e959331fc32c2444a8b513a22c5292d0ce4a4658872bca989295b29e5449692916a284b096751ca18554774fc5f8629ce514a59e62ce564434f32662cc5392b09d594b787f12d26c4cc2752939c9d89988b2c277886a3e23e25273a960d326c2bce70fe5c53f0a5a564a4494f312b3bd450ef2962fcb08e714e34cd69652524ccab15913a4a43f94b09d3bc5599e8b83165149da0e20ece94b286644508b32741264ec9d28a7789298a56c2fc5b9730b652ca18d92b64ece32a24a46588399e2ee7993541439c39c9e8828a128a2dac8833ac220a308bf27a2643884b0af39d072745585150724a628b312b554124db27e20e8f82550732d23)
(br 165
(k 9 31 0xef1ce2ac9688791946c1ce338c9106564879454342dd171e61ec8585699e2fc204e512d1de434490bf1ce33c5189325a5149107994650c5988317e33c2852b2e42565f8ef19e1de509a60921ac3d8d30b62ac658912163ccd908b0ef4ac6c89138c1468f85b0fe45c949731ca24c6c92d196252678d31e628645c6d8f342c33c7991746c36c47c5c9de32c9487b1a65b8c393f19e116339c6045a3e959552d25e4ac9232e650ca28e328e4ecb094f21e3bc17e534910d94ac8b86caa614746c2f96a2369a895a1e17e584658e31660d4391728688fa0a16546c8b92321e4347181d1725152912328c5c45590528a4a4e50e31564d4969231b29e9ce1588783393ac19792aa314ad91f0b651c5f87712b39443d3d0cb0e4e72320e728e5f93b0724fce311b1b6d7871a16122798458db5b408b2451f33c073a4645c678991064649e83919c2445b274ef0e711b10e8f88fa5633c948f32165182ac2448103e414a284927a2e4459ce2fc678fe04908b38c558812d253c8293527a4a4919ce32c678f33643cc6d86726a4ac6788c9de69821c3f88f94625a458d94ac47d6d22e42c4b4f31a638cb70d316736c7b18448c48c9694f27a2cc559ce2469a886a4a1464ad191234a42744ad0d23269cbf87b17c22d170e714632c670772c28d8519ca236678b713d2566d8408ef19610e8f865850a3e314274ad08b254599ce3946791943c33c8fa1627645c779e61294aca3886a465a48f84703e1e651d172fe394928cf27a16e8591910d36c2d4771963bc8797e1de2369697f2d2414a2843a7623e678e52521de7989da4a42c6d8b70e71e6564298b71b63bc4087f156434770cf2b25b4a69294fc434cb1244a49e93521e1dec888fa1a4b48c94f2161744eca324a3ccb909690d2fc6d88b9de33cd30869352764948593a13a679191de4fc2e8cb0cf1dc5b8b538c4f)
(br 48
(k 9 26 0x53451a0e29a8789696e20e918ad8b551c4b5171e61075f4cf11b2462ac95a3e28e19eb3a765541ce8791f1a61b65b88f99e1a6a185315651d3517d083a1e658aa91f2daa68949b6252af8518fe2fc5545ad2d33c2848fa6a10743cd30bf55c4ccf322e23e43c41d1b26aa3b060a1a5a8d8db0d94d4948b520e7189591f1c651ca190722e246b39de10d25abc9b535256cce896a9e25a8b85352d4acbe93b10f5847789691b1b26d4a99472ce57ca797933a585072ae2ae5c5232da25aaaaea26a6149187f1e63946999d2b655477853d79544a69172da245050285292ca5d499a1a5b42a8a50ef5144ed1b0d350c2fc91051a1e3bc5f94322e2e469a322328295526a21e3bc73a7a11920ad798512620c878a73061e69e87b0e714e488cb29e45c8583f97e33d1f05ca3e7288689211918a2cc4189b172294459ce33c8591715b34c7289e9224089483aa1a14a9e9b21ce2524348ca3671aba21a236738869ce96a865849193b11f4cc39ce316e16e38d350e342c1fca39960fe6789490d4fc5349a8b71c61fcb08cf08712638c9d92309b0fe7391726a4cc3da1a5a88787736c1b629c7f4ac29a4e8ab3bc1964aa0e1470631b2838b329e59c8b8791561fd1b2524ac2040f50d0b51fd0f10d2c29f8839de338678e329a39c77a0a1323943388714e45c678f30b638c3b84e9ce5849d8cb27e365451231b641c338b8a5a1dc5085b9e621e8f8e719638c5593f13f3653d12b1050774ac8397221e2e94729a2d43d92d2524ec4d8a19b620e47d1b19612b4a4878ad8db1de9e92d2040873bd052ac2dd0b1e620e6781d88f90739c6d87f13a236678b905384eab6738cf26c29aba9352762986da5619e8584d9e624677a1a5189a95129a59460c26d3d13d41ca38509b650d290a13bc3650505194e9d8ab19e3cc4a5170a793f434948a11724f4408ab05c9177052b0871c52d34d6f)
(br 174
(k 9 28 0x6221a1da3e5790f16e2fc9f88c90d39c678aa97242c434d310d24a1229d9053bc28c85a8623223294a9a1729a848a7a1720da2950d27a0551f51907d5849a818a520da508489321c5450cb13d47c7f08f8d343c14a51a161468692523245c4190223e23e40839ca32e46992315e7282bc46ce70ec698f213b1467794d28643c3d92917e0ce6585f8a99de26cca8cb0bf4a4a18e50ec6d90b19e2dc28e868912aa4cce726a5a82051f14326a7794511f4fc0af154751061886f0862fc8b8519221463386b1231fc2844da662366790b0e73943bcd314e5582d44388b136204a18e53cc918b91253bc39d3510d36c8585aa1e1caa287f12459c4f5471ca39c5b8799de50c9f90b16a7188d917081464ac85645f9293cd0d11f4144350b2aa33a9a867a862529185395614d4ccef10f29a5c87988fa1653ca38658ef43c8ca7a17e266779b6172434aa9052165cc9d94d25233c558b726a2fcd30af2c229a244b50da1e42d4812a2314249591562949a95520a3bc2053d17273839d1f08322c578ab21633c698db2862cce501d53d14713c9a8ab2b25cc9f87b2668f9430ce236738e5216718828532b24646787787d4cca18b31ca68442cbf0b909294935057a3671a8a1e8408e329a1d4ac96128a21691917075434d9)
(k 9 28 0x32a15143485a6a2a2a38ef0a3534a293f09aa3ed890508fa0e4acb995f19e434a3a5217347c948e320e2e69594766420e51a7a23e4344904e9ce2dc7792b6fc47ce514327638c25238d1b0c9434e727a5147990b28e3bd8711b28a4ac51d071de20e9e84927e42c72a4625616a3f8f228a8685b0b929ca38ab0ce2cce71b63cc4a8e51c642c678bf1353bc39c7f15141447c79a7a1ce5a92220e48ca193b09246c2d8ab12b3bc33d0b0ef2dc3c8bf1c63952510b53c1468394706f33c2493b15657ca787f20a3cc7383b865a0e4ac77a3e1ce33c8f9591de3c88d9ca36c39ce310d2525a867a169988d8a725641d1710d13b3bc28d2b12932c26ccf04ea9a4a49194717253c5290533a8388f9ca13a28c24c3f9b647c4d8b09969e832d290811969a92d0be33c3f8c517e0fe4d96a13a4ec6583b1ce2a28d8cf25411f3bc7393a0ec274cf053a3e7283d1e436c9d8539ce0f4658922e650c2e52d24662c858db0cf32c32ca10409963bc9d9ce13a4b44910d45c2dc678e71963c84e97ea2a1e2461de8b89d1334949e98b0f34149694f2522dc45c779ce2465f873a3621a67894a0e1ec2dc83a5614d434918a116e4ecaf93d26a53c8291b2526584fcc191b41c778711ce2dca38e51e67183bd0d36caf09b0359473365084393a13a2564097324c3f87b43c16e879b616c3b8a2a2e4144b55b1e622e9d8a8a8621e4d4a393f27653c5f8cf42c42cab1071de29c33849a5621ecc8189422a24ac7743420e9493d1de51c558f32bc3bca387f21e36c859430a71368389218141c7987f1ca4b48ba4a03ea0e958672764d44ed0f1363947984ea0a36c2dd0b1e4d3))))))))
(br 157
(br 119
(k 9 27 0xa148c82891a7e33ca193d2ae3cc9589189e92929e27aa58a7ae250c2852b27453a1e21e1269e9432d253caa8ab2b6534ab8cf14e4ad1712322e41c8293d4944144f45687b43c8b96719e29d1f10f57421c8b8ee16a256a293512b4145685c50f41c7184ea3e1dc9295d0a656c790d8a7a2465ecb991f2b6918555612a65153315653d1727e5fc4f20a23eb48aeaa213321a27a6a1254ccf312555c5150f13d21a414a292324a4ccbf89d1e61dd2912322e9590717f22e0ee2ac8ba3e39cb388baa65a48290f071a4a43d2b0274a282a9a9474a427445d6f27e43c4cc8b0561ed231b69c95e13a1328785315619c1232fec98b787b47c4f07e0f69996b0ce43c24a5149489e79887aae1069e95e24629c8b91f27a38cab8ad1362ac9985622e43c0710f14e45c5c88128624643c8b86719e2e50d0a995e4f5510ab16a45887aae2b43d0b519ea584e8c22d862c8f88f22c3b96746443ca694327a1229192b13d204298a3a6a4144e5251291222943690d2e448c45d0f26610e9e88ba1a2646793a2520ee86a9613948d5b09ea465449a9772ae4a4958a72ac4351934c21adb8e71264d49e99f13a43c51caf29e49428e87a6613d4a58303ba3ebb8d30a392943c6f0774144d4a2aae08113a738a1926252bb88ca4a51c8f96f4ac464670471ceb3823c8fa6667819ca10712bc55c9312528a414af969744695551450bc5445c9693240eeab9694e41292c2ab93d495351a513a6784190d63c1261c52943c514465050ea2d4aa9391b6174512865342ac87a568384788c847a7a579ab05b33c415391722acad886a3e1ce958ab8ee11e19c4d9832ae4cca592b322b789e89ea3251cad94d0e74cc558aba5641423c9311943452d6f5d455c9ea1e29646451d2525650cd345cbb)
(br 115
(br 149
(k 8 23 0x2460e64fc17d5f16a534c3917246838b9136324c88a52ca388a885da8a2554d1356b4dd8c18c921c4349a9292725382ecc0aa2ba83888720e9e84a95a32d0f094a1e5ad050c08d6302c18e32b65981512ed0f27a6042bc9e8ce45c6ca8a51c1ad5f29e28a9f8951c62b44fd5b15f2ac9d0378a529e36cb389110e3243b8e32b651c298672ec91a3221a798578970de2b43b8a70b23149c93520a4945a8579762ae57cc396724a9e8af95b27e9687d0afac20fa879b251c55a060bb0b54342ed190fa5545698320a32c9f93943c3025c50f28e9493d1c62ad1f)
(br 171
(k 8 28 0x103464a292d0be1ac4193a14e27aa7a2e57c9f89e9b254ca18af9761168289e8cf28e3945d93927e5fc458412a62ac8295e4a4176a18ad46c5a813c8f1672bcbf90517233c9f933272534a98b32b653c9e9c626646cf30a9945464ac98129a65c829612724d49192943c65839aa629ca288f3029289525a172438529c615e9a87194720a4b481a3615e45d4d0cf184a889a8a1a5a8789c87316d46c791350712ed291962642ece592248c494949232d645c9685089128e43c8112d36c3e8a52d449457d4516946c968e329a43c2bd232526c8a383897621c6490346433ca78a12b414ac18cf0d6286a3830b024e4ad91711b1514e50315614f20c2bc8b9425d840ca7a724fcd097f122b388c99219e4e48186db1646cad0d4a8a2e49927507)
(br 182
(k 8 29 0x1072728698b1725c4408a547ca395311f32425d194fcd096128a4a46d9810af20e918e50679192c254c6d94d2d662c948a10de5bd7b24614c5195f2b612a8f97613f47cbd8af28a45d5d0b398b2ec8fa7a0528c90f2394408b92a63b94f47c7189b15a19c6788fa7a584a28968a348d4b09ea8a4fca595d2c25bc4b54f19e54c9c94d40c25a5bd0d2be47d431392b24a4d092d3cc43433c47a0e59ca984f0e628eaf84ba7e23294828a3e2d23e8cb12915f0e26452d246a188fade3428b886aba3461b629ab3a0e8185d92d52d1b16b11b46505)
(br 193
(k 9 28 0x41cc09332ce96845a1a21ab79171665cc22ccb2b611e71886a9e29aae871a962ea192b896947c45d0314723e45c838a297656c23d034942b2324a39331c621a83883a3656d2d5441c61c487a5a13a8f95b1ca2aca2a7207d146b08aaa3654443d2d05d0e528cb912d5345453915609b45c9993925a50c87a8a0af46ce31b628a2944a86d434a70231ca4e45d8af2a28282b4a328a17c418999922ec2744785389d3465a503116514598cb43c19e5da2e4fc3991f4644b427451a320eab284111965c7289f88cb625cca5a4a21aaa84955957446487a8a23223c8195b27e2cc465335448282c8c93522746d84115651447ce34e43948c8d88aa414b91252322ec4395a4885383892e14e478a295b2749f811a3e21c598af1724152908111e41d0f295192ba45c6594d20a2d4578910a549450ce51a12ed530a520e9c8a896514a56d0d11f24a4f45d9435bc4349291f206a38ab10328643d45083aea2bc5385b29a274599431cab08244b90812ec4e8b320e23c559392b42ece3041a8e29c2bd671c667c6593f11943c8f94d46c25a0a56253d5c4595390bb14c28eb8a362b445c8dac225aa88968b0a1aa6846d251544b50312556c56d450970c229e818bb464c90754a420651ca314e53c5d8e316a2bcad8b32864cc12e5194f464729b62789287917211e3e90d2322ec1469283ea3243465a8a18a508ad0aa2d46442486d0aa2845a9891ca5448f9192544649109712ad686493d23256415d451562b42a8e528e2549d0e512528a4e8c8925694a39a12042e4408e313a2545547289516a2bc912062d89991f24a3946d96601b0ba2841147123c114791c651c568bb0b61ac08a2c87920c8f89109d2cc174e512d25425ca38b515e28c5d8ad12216c20c7911b39447cb315c196ac92527e47ca396b2c2684479ad31228ca89025285d8591ca828648bb12243c578ac96a24a7285512a2c2a282121c39)
(br 83
(k 8 23 0x3e8a1a4a2e40d50f11b364b78ab29e39443c8da3e07d46c8793d27e23681ac22c29c814d914a547136554a298525a4a4ad9432b24e4a694f27ab388d93f2b25bca79333765349e9b615651420e37a522b44893924a40ca6a0a0d94946590f28653c46d0723e9184b88d88f3644c9a119650c56896a1e0ba9191f45c1cce316112e53c3b91f2b24e4948a28518da9f9171911b65652506d5d428d2d1872b614528cad8734fc5d18a1324a85f14a8683a95921e57c9f8c912225aba91f15a49482a320762ce16c83a3612e999052521ac5ed23096a2e9e883a1e2ba6d83a8c946421a1d93f0b61b441851a320b67183e9422b243c95063264728e621e27aa68d2ace2448c8c929e818628c91c616c248910a61d44c8e50de1463690e5783c8e51224b4718db23232cb3)
(k 9 26 0x1355450f15e2ec3e90311e60471925091a0eb096711f45c5448f94346c56c8da9a072a7ab093524aa28b491b21e968a892525a8689291b3cc2b614ab7925196604868e348c48d672360e2a891f27e5357108f97653c2ed0f13a246568af23659c8299327e8c82753d1614649a8b0ace4342996f2b62cc41d0311f46c544cb0a33942cd453242ec8784b8b56447989aa7a9488391915d53c9995121e61c8fa8e11e0ee57ce327a41ca78a7a1e20e1ad031194cc464cb16656cdb059cbb41c4cd5528e3cc51cc38bb22e8795b13338c6584ea3e4fca188389fa1e8682751f4d420e9996f4944355d10f2d411e9e91f13a21eb790d16a4fd2314339432c2ed0712e1b24794328d5905310623c178cb12a2cc1d49ca9a26c5751b1710af092cb93514d15c9995b2062544fc5c5251ca3988f87356410ecb92338c38c810872ac38cb31044d505020aca4cc529071924e43b94729e56caca5a0b9b2e50d4d20656ca79230b626c25cb325aa888f887a0e5cc5a90530a574b289b236d888d89a8e3146414a888241cad28a08711e20c4a8772a68f8e505689d266574b285b6453516746c15a29a4a26a5985288112a5351710d56c5bc554a5a4ae08839b640c48c9a891a1a3528d9172a2a288da0a2c883892a06514a690f17124a2a8bb0b325c568e520a5c826c92a065345447502b1846d85187719eba88f8a525c4a8275071c6578519762ca5690546491))))))
(br 103
(br 55
(k 8 19 0x15923650c970a6a1aae92d10f6044f56f11f2ecad8a3a9e30e4f4a29770d63149f90f14e818a294759c2eca7aae1c69c88f848a0626c458e526628c6c8832724345da4a10d43ca19674a443c8d9a611b2d24a47193f2da61d4f21a534a18aaa3e684a292d21e8589c89ca062b44cd5513938c1c5511454b4bd98717243ca189ca1a26685843d394a42e440d191840ac5645c99343c5387747c21a8789aaaa5144e8c0a8e1dc3889b1725ac3e8ad46d07)
(br 46
(k 8 24 0x10d0a2a5a2458f1c610d4b4a18a990d1c68f95b1ca9a861d0f4e426a8daae3025a56712d45c266ad9711e638c9ca4a1e64e45390f40ca5822ea2a4a1e48f84a9225b4969714f426c879251468c847d072ae4fca592511740c5151914d4b443c8fa1a5bc698818b605b4648f90d3cc45caa92d1362ae5bc9a92d4cc869512964fc8791f42c2968f93338d5910d071a968d94f3025bc585350794cc8b88fa7221e2d93d08ca3696883862a0638ca583ea3e25a47d3912d6049e88a1593cc11d072329287190323e16c968c52e54710f43c4b8a318a8d95b28a58479887897464ac93f2964f492967272119114b09252369988691b116144a1a3e21e46cb68a1a0e28c710972ae514538b623246c87a0612e40cb95ac27a8b90d11747cb3)
(k 9 41 0x8f87b1462aa8d9252fe394b0a6a38cb794b15925c4d56b10759ca78838ee26a598d31e62368189aa7a1034d45684f166394ab0a22aa8695b29e6d44d8ad11e5ec308ab16650cb48b495554c728972ba55c9ea6a49443cf31a652c495032de38c47c28655a0e8d88dac20a88d843d1b0e54508f8164151651c4489b52f62aea9a0e584b78d31332c28194b4d4b69451e69c88f8879350e481a7e21a46c63d1f1664949f8d310740c6c93d1e64383e8951668c809ea1a363068693f11659c4353924a5c4ad94509a972968d31e625a81959232a383e907172514a58b314e34d2909713253c8196f1554fc9682d08a2e4b896128a14413256cb78b928a9a8d34342aa0971d4244bb085350753947993d05a1145c96128a145d72526840729ea1e29623e8d93f27a4b48790e0ad1d4a78451725bc2896127e5149686bc69a6a86929372624b89a109943c0307188f93246cb79434d4495332e258441c5128a21e968584750a286b1e85867455a4a41c5648f9762441d4f311f4fc4a85652523634c1e98712aaa88d92d2065bcae94b12e6347990b1a661c4a8e5684a888fa8e20ea18839034f420e96a1e041544af9d93521643889fac251c2550f23e2e50d0aca4a4b5450d307708e20c56a0e20e3993f07143c53d4b13d47c43c8f8b628e2061891f21e518a1853a0643c970dba8e718cb4644643cd1b1472fe878a39c642d290791962fe8f90f11b16c5388390f28a5849487b28c244559672b214cab95b29e494a288f9766c883a0620e2e42090329e9684b9c634c50c3893d21e40ca29ca9a90224a41caa8aa8ad1ca4fca394f14f25c812e652c1764090616c4cd0d1362cc8788788132ca1892a362ce69840840aaa24ac09ad1ca3168794308a3165bd6934246ca297142c4651f07b4e44ca2e07710f14e8c8e347caa92d07720643c41a0e2328b8a194b2ae5a5811ca23243d4716d11b66d611074d54d)))
(br 131
(br 129
(k 8 27 0x27a238452ac6b14243caf2be12a5d95b09215ca38d916a1231f44a91917651c3d98732a43c9e85099524a264872740af2ad231dc1ac8794712a4089e93610e48d4f15a26656cc395f26a4f44a8ad0ee4e46c8a154c21c9194f45c53cb912b22e126929191b25945595102c8a159c87a664b85189e87b156578b931412e9f857a1e53c9c8ab29c2bc6c98327e4d421d252a22b45d8a146c28a8c8508a7a32a384ba7a2469988da6a15748d39043976594ada4a3464e43d9af13948c6f30e0b557c578672ac5449c843956488af93d2d25349a99129e3165151930e2c85d85d93a4d4558c52e463c9a91b2bea984e852a3246c8b9232b448c68d61091246a792d43c8f)
(k 9 26 0x438a8a724b48c8248735a4a38b4afe5784092920a1842b94e3791b23e10e5594615e9184383b23248c2b8812361cc538ce27e54cb498b0f626c4988b23215c4091b61c10e9c82b251a723787b2d647cc38ab15360441abe1515ec9493527e464af92353c1f4584af0e62048d94f13936429d290e24650f15f1169e84e4af1565142b88123624c5689c8be27a30aae027a7e4395726626c488932160de538ee14229c2b8c90ce2b44e4a307324c248811362447901dc4a97647823d292324ac928770de46cbf89124cbd847a7e2be0fcbd90f27e458cb02a97629c9492b0f21f4a136c4fc22e8692514a2ac9191f4e44e5330c246c5fca988743c858bb2d405f23687887aae1469f94246424c830a1122268498de0ec2849b07529c28c5396d2b2244529192a63141f95127a4783795f11e3b92e08f29e4f4930a291e51c569652561f4a109712a3784e44a93d25649aa221aad93a2e429a12eaa9b746c08ad7a661e40ee4b93d29c4cc8d92324a6dc9111b42c3884b90e0c1a3636c97274302aa8912366c82bcbb9470de1cd2520a5ccaf94d2a261c55d2323e9c8ad04388113c1592749e91914abd96714248c53c9285f46c8314f36c5589102b32e0fcd19671ec2549b1722b436451caf1592049189498328461ca79454f48f09ea9e51cbf8c795e056ab8c78be2e5330971a557c2f8a508e18c46c9b1421ec488ee0974cca186347cbb11f0970ee5798f36e4cc5551b1392445548f92d5344e4a712536451d0b06da72398ad4fce3))
(k 9 43 0x9727a21c5c9812d24a49284bade5ccc78813cc558d926a564858ad27245c3cc8cb0e19c4e48b28a5ec15e9e8649b28188d91710622c45d3315a42c3389b1664e82b279a3e42cb51191bc5bca3038d1f2364d42e88f8f6494418930ce60caf2165d853c8f52c16f40c519614f49295f26a5449994b2523cc8ca8e0e540ca38bb2464b49c8ad0beab8718c39e6564a693525a464ab9232c224a819454fc4948590356c17147c3993546cbd94b2ae62cb094525a48d5503cc658a722e8f95e5843cd1929e564a292d2461c6a397b1731c657c9691b24626c8c9614fc38d8329686840c578a7a365393f2324cc5d9392e66994316f22e34c9c9034ac6d84d4d318a1ec828a109590329a694c997f63c9a8c928e57461d2314a5643a8958ba25ab9881a9e2543da7a364568b0a322de478b793a15923cf313d54c5353327214734cb597f2e66943889d4a4244b32360d30e628c6294729cb993325260cbb94b08246459a1a0cba5628c5d95d28a9e9052725648c85f2662a6478832e65bcaa90d11950c4b5472364a49702b4bb1224648f0de34c13a50a5626623cb308f40c23623c9719c1b85b0d66d855ca797730e5fc5688f32e574ac9472de4cd032864a453c949a68584b46c94e1b29595313a46c9c90d0e21ac5993315a2de47a2e12e2ee9e8a70b365cc38ad27e41451d292728f84a4a725625429cf32322d4cb079a5246ca996128a3029597f2e610d29c948db2a6274bb94734c32d190f32ec4f4970bb12e4f43993927e8f895a2e25654d032bd0f)))))
(br 167
(br 192
(br 146
(k 8 23 0x2de8b8414f31294ac45d652d647c3cca19c636c4cd231cab88b7a8e4d451d2d0532668385c49aaae19699a16aa99b2d6394a1899a16574ba92317614c50d172d236c969912568d9612961763bc838e70f314b2c28b8798a52e49685550b1b6afb2a252918e513220e46c8b894abe20e9998311442c5d0a51a90bab0a8e28e66caf8bf2ae39cc19432963cc7292b216be81b4839a66a4ba8db14a2165d87790b274264e5306b888b9071ca2fc6796719639c9117d2969c891850a1686a8a2365644e50521a60c958b795745c1164b467a2e34c8fa961ce59896883a4620e8d9c636c46ca38d342d5b0b794b3cc2bcd317e48c8f9330cf55c2bcef0ef272498ab92e4b42d4cb17236c7f0728931768b923122594ac89190b13333d7114b4d44cd05079a668f8c8a5a23e4d4b0a722165c4b0a364ad03)
(br 134
(k 8 22 0x1232fe5ba5629696887b2a21e8b8918ba73887ade21e79879aa61fc43d3315b41c23e7191746c46d0b0bca524ccdb1722664d4949de31e5acac9352526788781ed394cc4a55b0a736c4b8ada3e1c641c8ba3615338d2b2ba578969072ce50cac93530652c8b847a1e09e91867a1623620e5b92d2b654c999b64ac5c89c94511759c6d9593064a47982e44f4b45e49c92326a489ce0954cca889d14a5b49c9352aa564a28913bcbb10709d3bca289717e21c21d390b745cac820e998f34a54d12921e5641bc53a5a2fc4a4d94d44b44d5235ac5655b1332468583ba960fa45ccf09197d1b63150746c10769d291e65cc8d91725aa186d97d2465443b8f315e4b4ad853296274c790b4acd3)
(br 148
(k 8 30 0x15a879665bd2b1a62d443caf2d656c3d87397621e9988797e5b41551725a1ce65887a3651c2d89d0c8a2e2bc5d9d730e4b4b597d266414879e65cc22e4cc8286f2365089d1b22fc5688f0ee52d0b2f20a2678c889694746c50d0b26a2ae679390af45c2964a96d0a656c2546289d674c39ce21682a3e23642cdb0a107d1321d45293505b36c918d32b64ac718a2ade578508c2634515651652743b82dd1752c50c4eaae25629c8b89d39c48c958b70ee39cab96f0c252c2489593a828578bb1a6a684592b1bc45cb33bc356176a1953254a28a399b2ca2951b0955cc51ce309d14c2553319628e6d86db0e14711759c33899061295450673145a8b68ea30ec8853306bc8999af12d46c3e98b1c61b6bc9432da1b6a3917534322cdab60bc8ce5dafe2a621c50d174e4254c294d63446c34d792728286449527243c1e9332b44d46c95b0a134cc6a1610e10ea293926636c529055c507)
(k 9 33 0xbc8b91ce21ea996d1a654441d2328a36c5452b2fa5844ad0b0cda3e719572ba52caf99b2ae5acc596f28a54cb2a1e42c2ed4d10b60c40caf29621e6d81cd0f2fc4e89910f414969732f256448cc198f2d625c4e97f12d11e275332ae54ca18829c642d070bca0e176cd85da1e20ac596b10332438d0b1513942ec8590529a3243d943266564cd95520e39cb90af1c64e881b5221640d2b47c554414af94d132879792e65645452d17e60c4e9a69a82b2b7a3e5c4ae95721e584698c528642d1705ad0714556caa99b31621ebd8cb12336c99a5a5f441c918bf2b25f46591750c798e32566a4b095d216a3841d3528e40c8b97b1a6584b794533c2845787f2ca1dc7394329655c4ac81176534ac94722e7788b92d19e54451cda883ade43d1f13338ca29051de56d3905b9074b46d8cf1e6246aa8719032a6a69a911f11f51c515071b718c5997b14559c41d0314536c4b5510d328a879535e45558d10f1c636ca3a5652c41ca39431e636cb392b2a6998bc95b1b23cca594345c859712c25751b))))
(br 184
(br 156
(k 7 20 0x21a2568b94d11f09d6155911f39454c8ba0a1c634cf327e31e838a9a066e5912b61ce41c7128e47c1a640c9f94754cab92b23e8b8dc91758422ea98d316a5088b91f2be868e549440c8bada0539e645c4995716a584928599b638ca509d27eb686eca516652ccb10d4cc495074a428ec291712b4a4ac8e30ea394869b214741c958929032be8b98729614294892afa266a696111741545)
(br 148
(k 8 27 0x87852aca674739612ae1f40e679a3e1a65c879a3223e5d8859c61e68d88ca6633c1768791709934c918b33bc868ad167322614678be8a51b6614bda86544615450874fc4944d724b585d93f0a19765ecdd9855144fd0f22e17641cd30af1f4778cb15a3cc286729071de2b479a0a1de1de838a71ca364678cb4cdb70b494543c9995d14539c5147d19646c1f4d951cb2a6656cb597d2d2544a18bb10721e52891a8a2bcab8a1a36176928aba161a672891a2e0db5953f0e733c43ccb09747c256b290f0a747cab94321a42ca29e61761545295a0fa28a6ca8eb782dcf32ae0fa364a284d93d39cb99512fa38ebf87b2d655c5fa1e22ea189591714a5ac999af0f655c930ef34c43d1b1c642c8c85a87514a8686d92b32c42c116d39ce8f8cf52c514a392b1ce45cbd91f2ba2fc5f4f310760cc89050a29652ecc28b518a4143a99d1e65841898d2ba3993d1734fc51cad12b1e56d)
(br 146
(k 8 22 0x1595742ed330a12bc9f8ae8fa20e698a71654ac41c778d31e638ca190d1722848d87d294575450bb28a41c9fa060fa5a85c85516f45c85885a8a286b38db2be06d15a8b89d4f44f409e2aa7e55c8d96525638c40d4529434c4fd2b13a4f5051432d440cb7ab2b484cd592ba0baa289923e15a264ae9c90aa1c4b924672ade5f46796b2f646cac89fa0e7544fd3d2be08f5d4568ef1ce3624ea0a27a8b8adaae11e4cc45d1b27a2365d98f1c62cc5c8d31de4355d06789d4cd0b05bd3d40c738b326641c778cf2fa55c7190b16546c86b1a1e65d442c8d9c639c8c8cb1a6a1899a562fa246818818ba2944ba8a488bd9331ce5148597336e32d470798d30f31f49594328e27e5f90b2ae3944b9455bc47c45c538974fc919432ae34c8c869a163955d11908713a34c592446d8464af39c48c4148bb2a126274a5064a46a291b11742c95a0626641c9eab23bc79)
(k 9 40 0x458af1365b4698772b6818a589b2b65bc8597e21e3d96513f5cc2fcd914e9e8879b66744f56b13d4cc2fcb702be47a8a4cca597f1065ac5b8d34f4bb0d950c36d5511732c27423c45a0619cb58d917256c40d3308b554a59431962ec5a89139c4f4575653bc4cd6148cb495712e2062165f8c528e3cc738ef4ac21e13a5294516e1dc4990b1a6364438b7a0a32c9992b33a55d232ca29677899a8e3ccbeaa206f4348589738c1729596953415e45ca8a1a8d8cf036c65ade40c2064591e3144f5652d667438d5516f51c3e96d14534ca197f0e72e4db97d2c246c50d0d48c4b886a9a5a4ab8b527e8380aeb1251c910b711e5286bca539d530b7274b982fd032e45bd4d08b50ccd85dad61435bc3da961721cd070b933c4cc2454b176718ae95f17652d6d0a721e51c658b720e2546295d42d3d23655c3e92b47c1a672851c8b9ca81852b2a42c7194d2f65a46553302694d2d6b79c92d2aa8b518a5d4b09572966755909720a26615e39c8f30e5cc6591b17255c39c8b91f4fd5d2c20478ea51c5caa62ec22e565531a6529570fa544629612362cd0305dabaa18950a8a665a823d3d2da1f447d5916655cb09472d246c5a94312a3bc9d09e93a46d4b13315e46d0d09fa061f4ac8b91ce3cca39432baa68a89474ad19))))
(br 168
(br 140
(k 8 24 0x1651de36d650749f84caea47c4a4cf07539c68c950b5175074550cf5140750312d14a2fd5f1752cab480e98a27e4a47d01d1e68288d857a0632c6d8949763cc414cf21e21e0eab2a8e28a628a20a55949497f0db6d451d232ea4150710f0b54ccbe8b69ce2441454514b47c41499a0e4fc8195f6544cc4fd0d56457d3d04ea8e4a45698d122094ba88719e14a3e9591322042e8c52e416751d653365fcea97d36a644c18bc9b63cc51d232ba52c7792b2ea4f44ad3f12356441c5793d27e5e481b2a414d3)
(k 9 38 0xbb03ea0657c5d9072f22a8911ca55440cb91329a8c50872bea288191e14e2fcd331a172a3853881af2b984cd2943439c9692918a55486a722066584ad393bc6755d43c1de2ed0f25679899ab626a21a738f352c4cce310f094a8e22c6d97d2ea555072ae154659951ca514b4a860bf40caa95f11e50c868db1e638cae94b28e85836c9a8d32ba3cc998a743c4896d11e38ca18cb20e63c64887a1621641cb0a8a554bc9034fc41d590714f44f42e443d3d21a4c95d0e318d4f55f15f4ac40d4b030b4e1d46d8cb50c52d0b13d4fc2ec7192b4d44b42e55f256728a59453bc41c52d0f0613bc658e316d39c4ace528a94a4605ca5256cbe9751de5650d33c2bc4890f15a3cca590312e3949ca0a2521b6a1894a8a654324b731e4fc958b790f2fc326968bf57cba8879451a6868ba99e2664a5051e61074a50b13f52c20ea2a065751b08284e8a594a858b21cece9432f22bc9989aa0e51caa87392213a4a4cf16f29666466d0b3a662c648e70fe43d3d135256324a38fa216b680b29fa524ac999792be51cf30415351911cabe8cf1e61f49d296104b694740c665590799035e52d13d1761c68387d09aa52879332960b23cc9113540ca395925a40841c5925652c7993d15940c274e34e450cb592b28e3cc52cbb2b65d4ac87f26643c20a1a12942c39c4ba1a41c4acf32662bc55c7384ba1641ca39c61fc294ac92b0fa878578579c66589597d272818e221e55c40c17e115030fa66c38933654128550c664ca387b16e0aa8393d4d4529b91c6434948729e633c1fc79aaa252629722ce324878bb2be42cae9432965e4aa97520a4349990346d1f))
(br 200
(br 140
(k 8 25 0x4a59516d4b49e88114d274575b508225ab28b907d414655250b556434d0f2fe3ccbc96513a1f4b695931a64d2d1722063bd2b2b613a9e86252d27a50c5c87a081a9a5d93d41c54cb287d16a56c9595924a584ae95e2064ac9ea7e0a54a41e95ab489295925a4a4be8991025d4b28b51729986544a49d29440d0513d3145a54b24a11b43c1729684aa9a5d8c90bb4ac4a5610bb52c551255646f45d85dab22e469a6614a32a4f4e720623e8396129614ab293319e34cc68c92b24b8968f33625849295927e4ccb50c90b5664b48ad5741904785aa1ea984cd0327445d252ae2a69f83ccaf5f46551b13d34c9181cd930fa94881a562b22b2878ef52cb68ad1e41594f4b296d54cab8a9a9a2068d832a9fa9a958564b2a665ac5993f2865e456c24d1f5352d15907991e47d3d2862b4be87316a5355d2962e491)
(br 148
(k 8 26 0x27e43cc289326a36c9691b24634c99852a0e50c92a0e3cc678e71de6a4b08b92d256c395572564942bc2a9234fc26c6590f2568b84f51720e48cabada2d285869a8608f9e64953f05539496a3624620eb2a66b784151f23636c9e9932660f2679171ce1b68392e2d213a3992526a4cc3c99914a0f4ad0b690f4f49596123625a41d4313d6a443d3311e5342da9697d08b9b74b4879332faa68b4a4a5942bc8794a4d41544927aca8b48712e4bb10f12b0e612d2dcf35bc718cf1de5a446d4329a3e838c85a7e33c878e71de0fe8f83650f16945d3d16561c4a8595695e445d2d13d4d54b0a516943c7796d19e14a8f8878de6a4a69331c614a838879b623e9a8b6afa56d39)
(k 9 33 0x11f45d3d3325344e90721e1035351b1655bc6d881a1629a3e89a896a1e2b6ca98319e64cb2843cb940c799726545797b31e2fcbf8e509133c878f32de8d8878fa1551543ead22eede88f94a5b447d1712d52caf881aba02ed1740c22cc503139cb91b63cc47c3a95541cca834d172942e5691b22467194d4f443c47c4922e828819071a6654a59052babe8678819234f45a95520a4cc658d923641d0b5e45b42de575031a72be918f320a5b43e9695e45e491aaa20441d43099a0e718c691f2aa43c5b90519234c6790729a204a197b45c5351b54c40c45c82ade36c6796b1c652c5550b2be2069e907494266414b495727ebc94d2ba7785d90f2460622455712d5a46285c85c847b461d440c91b3234caa8c51034cc45d7b09d2aa4aa7a5ac4cd5b10f23e9a840d8336c47d0b12533d6f0bb05da4615e8f8cf1b647aba22e48c27ab78c947c6da7e08fa06b793f52c47d431233bc23e40c1ca81a4612323d931665ad3d30a166bd89ea6633a5a8c5133326aa8bda4a21e9a88b90f34c40ccf2d221ea18ef1b624a4fd0754c42c9194b24a7188791f53441c5551f2ca34cce8e35f5591252b652c5bd0f1de45c85a562561953165ec6d96b37a38ca58fa4d53f2b657433d3320e0e327e5bc99a4a52ca5123564cc85d9de20ea18b78af8cb11e99a1e27e8b9691725b4a6ac21434944b43cd6f0fa4788babe52cb59352661ce958ef12b274a684ad535f42965349d22e8f829d3358408b47d071e652c968bb2a6718b5ada56d39)))
(br 216
(br 156
(k 7 22 0x928af295172d65f4a693517f39ca58b311e352798cb4a50f12b1174953f12b36c6788785150f15a73a6619d45d590565254f41f52b40c45c929225b496843cf30e24d452ce719e45d1f2b616a514bf8af2b628a678ef12b4cc2e6579a61ce6c8db25a868a6933256624b09c624a1768f93f2be43c494d310f32c43cdb17323e818a290345c5149115b5b45145a47d1b6508ac9034b507)
(br 148
(k 9 24 0x584dc93f2961b943c8f8a59e64e8791611b443d731964b44cd1910f4f44794b12e8788786d8bb13ce70e722e11e8794b4b439c7714e21e4b4f30c9a1e46c919250625bcaf0279ce598738b34ac65a8a1932de5792b0af5944fd1f296628969611d443c9a92d2d45349693d63439c85848c9589e1ec3f8a29de42c8fa1e216658a9a5a21e8d89588b3264b4d913f28a584a190b14b4acf30c5a1e464bc8751061dc3f86d1e63bc67a6621e1fca694e1235bcaf1f433260cbc8c1aca41c62a8a2d4126278fa21e658584553643cca707390d4ac8d8cf52d7f0c996f0c9a7a8791b216a2887ac2352db91f3945a4be95a04b98a464550e51c4308990da1d41b64789f96a3e8729452ec4d4ad0f329c6c9a31a6ae8878af25a5fc45cb790b0ee29c8d86118a15ea294326634c969e621e4b4db0f3196a58498e525c32d0709720e2cce31073bc1067791f1c60c28384993623e408310e3364bb077ad25694a12639441cd3082a96958b98e73bc34c8692b16623c4b94b0bb39d0f0738da408728e73144cc8d8a525a3e85b8a53cc39c5d8739ca1fcad0d329cb9)
(br 140
(k 7 27 0xc496e7996b2d25653d11f0eaa697d10f4fcbc96119e13aa590d1de21e6d89695b24a66c65a0e19547d430bb48c47d0513f2d423e67a3613d2ec82b1a25a47cc90af21e6285653d10f4b4a187d21a4fca69a611b25a3145d94b2b681a56073a4a47c9f98d12a40d593520f2ba97918a29c9591b21a2f2cc877883afa2e5450b713a309c92960af12246d5312626c4c8ef2ce29c8696114a25ca2aba1726992314541533)
(k 9 35 0x5653d47c2be9e84b49fa065d44b52518a2464fda9196aca2e27a8285cb0a13f5bd4b0acaa65accf091a2ea1833cf328648cd31b617277882afa2068385d9c61de958a593d2fe6a4be9772d638cb2905256a289e95d15f5150b10b2464f49f8b715a64ca18e31de41ccd98d4cc19547c6552d2462b2c48a130a52cba8c528a9e9052565f50f14515b2de8b92d2ca34c6d89299e41c8796b2568d87391f35a38c6d90f1032de5753f08da4a5750514e14e859590a2286414409a624a77842d254cc2a692a0e48d9d0afa3e50c6d8d32963bc859891c6494918cf4d41fc4953514b4b50d16920e30e5ccbf88b97248c6282e9ca2cad48acad25d53d26a6147790b1c65f427e96a1a23e27ac98ef2fa6246d96b2ea42cda94330a434ceade0e2959d919d284a291b6644fc9a93337246ca196520a3bcda8a128a4ac9696d5340b743c6990f244cc8d915e116738bb16e34c8390509b594af8a748c34c99a862063d8b2a965ec41d6b0af32c6788184ca1e6d89191f42c61ce34f44cc698cf2de5153515f3244d50d15f15f22e9e97d21638cb490511f2e4868db2da3246998d28aa683650f46c5a4b995f19e42cac8e711f43ca18b51a652cf31171e643ca295f29a46c8196912311f2e53d12338c1b6a693d13329a515652f66142ed0327e43c5a8c941c1768b94d23633c798db28a16647d231c67282e4bb21ea18a58919c69aa5a1331ce879690ee3146795b27e1fcae8af1e62d4a68bb1c6434ef5e448c40c8395f4d4ae8d90a2a56a68cb1ce33c4fc87a2e5a4ac85bd3f13f48c4154b15b4cc85864881a668384fd031b64cc859351fc1e4ef09fa968b85390b5645bd6915f1a942d4549561))))
(k 9 26 0x9fa322ca434878ef0d92468b95f1035345bd47079a8e534698512aa52d331ca22e43c6d8cb23651caf94d1764cca5a1633c4cd07515bd206144ab9072f256ca59471de45c9f8e3216614728bb2de124aa8d9564434206998db0cb5bc5f9832ca56c719474ac4acef4d45bc7997b26652c6351b2fa534a396d087a569f9931ce33c25cb797f28656c4ccbb41c82841c8291719e534a59435bd0b1652964ccce97d1ce2e45287518a415190738959b23e94712e2ec6293514a868414af1b255d5d0932861bd184a10820f22a85c9ce5b438caf09277a5211b55c4a56f1b254ca699331e40c6797911742c5bce30bb41c615470d3574ba9555a44a5051062b4aa8e52ae7388189f9ce8b83e94e25c1a652aba0cb1ce48d3f2dc39cdb07d33c4a4b91551e61ce959c62068385d55f306a28a290306f33d0b02bc9746cb7a8e1955d4c191913a1d4b28db21a52c40d2b2ec42c555074d4ac883867a06634918a29ce1ce8c87f4cc4a43c8aca9677a4a27e26a958a5a2e6642955d2aa10729533087a56be8c299933a45c6997d07f494ad93343451d8f11740c45d451b93bc4a56d17d56539))))))
(br 172
(br 143
(br 134
(k 7 17 0x4584b85f9ce96a96272a18cf20e32a5450f18a21e9a8a5a162bc4e4f3097464aeaaaaa9b2534d884baca5d43cd511394d407f2d54d574519190f343c4e5070f321628d6f11929c2a67995e9f852ce324656c858cf2e23ccae90714e4d525)
(br 113
(k 7 21 0x5c4a3a5a8c854d1930a9e95d15adb96e5d9070cf50c2953d15a52c558d913d2324a84096a2cd3309192a50d39045a7250ca593d3142e222aaa30e2968c9552de5749ca9a2a62ba8c8b54fc10e579192a652cae8b515a24ca19960528ee2e49727a2b4c092328652d0b13d27242ca19ab10b4b4a5a4a1672de5d9830bb55c55d5f2fe54cae93f1b22d535)
(k 9 38 0xc1a0e9c94329a2b47996921605348f2fe5d8bf1923cc9285b40c5695512e1767388ba7e60c41d6b10342c39c3cd0332c32d4b13f1763ccb487716a52d395bc2e29c8b52a25349f99e0b524a5e4c293524614c5988315a438770d955c59cbb12e27e4e5171072de99883ad622ead83985da066794b28617e858b2a063143e8b524a20e9a97d33c4e8cb25a1fc1dc11e81a0e578af90e2ae5f881ade2042721dd0348c48d1715f2465f4b7afe1226546297d4fc11e5da162724f49f9692be4b43f88b17e5ac9195a20c1468388397e6489190b56c2ae99a860732ca8b857a724ccbe95b2862fc569e652d8b13d206538a193f2aa12e2de5da0e5f4a58cb18a2d4e72ac246b794313352cad9de20e20e48c7787d10740c538b33062ae65ade2f2b58bf2862d4a394b19e4fd0f03cc7390362cab29a61c9f95d29643ca393d1652943c8c546415f2a2126bf8832de1f43993f15a839232869a94b13542c4f5170a1a0e529470bb2165ac5f97527e51ca6867a864cc569a7246144a5a1e25a4d4928a35544f4ef0634642ba929193cc604c512318abe97216743cb98c593345c25421e52881a5a2ac9f9e633c14a81aca39c5fd2307f4ccb58b889541c40ccb099a0eaa82a9729e8aaaea102628dd90f2d42e63068783799e4f496a06196aa8bb17921cb38b70cf39c91a6a1034b48797951c10f55d3d2aa54483a862664f4838b71ce45c40d5725a5a4a194749421e5453d3bc22e96a9613f5d4b49732ce56cb294730a27e51d171de41c5d81d4b299125a1e44b93a2e2615674cc73881996322ae840d3f30a59440a4627ea184e9654f452c99820a5a41dd11d13144cc488a8aca0c4b49432462ad7d0b513a4a82caa894a43cb946553)))
(br 145
(k 9 29 0x36c2ed3927a4d423c4387526a28a584a9a725fc64a062c21446ca1e10e18a9c9352ca6982be5d475126479452e6594658d91a6c389ead609c95e38cb295f116ad8699764f45fd032ac1cc51431172674be8a21d57104e922378288be1ec6985735e43d3341c2b4b308f1fc15627243a0e0eaaf94e2ca43c144878c91ca2d4b2854d0736459a064d46588195615e628a9a1a464858e32ba5f841cd32caa1821e5ecbb2ca838839b632c11e1d44aa0e21d0313950c41cbf13925a43cd589c94e50c4988790e1394cd0319620e9eb4e27a32c7f165464aea8e1071a6ce8bb21a59443c5d8e321c85838d070c42ed190fe4f4ae93516636cb729616f41c10e838c5514495032da11eb2892a161fc5f95129624a34c4955f206314b68bf0fea38afa322cc4654316e69d5710f0bf1ca2ad0321a50c1cce30e3674b29571474653f0839814e49a95f16f4949e8afa3213a698b79565949f94b3bc4644f48c93928e2ecaa9437147782bc871768383888258456dad0438c541ce317d2e45a83248f23210e4e8b91f4494912960a28a20da9e8ad714ab8a71225844a8b535a878be90209f90e43c62947714a89ad4340a9650ba2949a9ce1de272bd92d2322e441cab0e627262d0308191e9e9670bfa7a4947f1662e60fe818d315a1cc999196ac575430818e54f46c9192ca20c5a94715a554a1ab620eab853a7e52c2065f8ef2864cc5694b43c34d0d13d24a2fc838d921e554a190d1666582bd031b24344190f2ec116478ad2aa16ccf9932fe3bc868732ba43cab93f13652ca1856a324e45a8339572865d8cb39d17)
(br 154
(k 6 26 0x18b1ce24c659032ea664c38951728395b2ae36c7190b16654477945039a1a54cb79034fca195f29a4f4ae94b)
(br 146
(k 8 27 0x15e28a56cb98791060c8a388a09133ce703899ec18a2b020ea4b85d95640c1566793a16f32c5d903324364559a614728a5d8d312626cef0d3153274518e791638c2bc8f1de4f5394cc28aa990e36c19e2744b8d94cc559573065fc5f95b42cb4a0e10b41c5f8839a62d45b9391ca2bc77abe0465472443c9650e6124c08d925a5549c96f2b640d333cc4654329643441c62c67a0614e1e6db818a8e59c365832be5a57b10314725d0b0699de5d8a293d21633c24cd350c0bf2bd0332c2ec5a496a06ad8728818cf2aa42d451734e433ccb1035bc50cbb10334ca38ef52d17)
(k 9 36 0x19caf136528a730a41c5c8d31563146584d15b1ce728954f4a383b8cb20ea297533a52c3a8bb41ca295f1c63cc538c196e2c2678678b614e9f85d9653bc33c79aae0e623c1e56514e578ad0ef15e2e83c8ee075244cb10315e55c9f8772ba22c659c936226c4b8151562ec5ca2e0ea268544caa8a2a8578b922e204c510f0f26989501d1171ac7796a2ba14e122324a2a0e8194b1c621e5d8b29de28a65871822ac25a88196618a320e74645d8cf1ca664244b9119176a28d31b63bc4f5390bb38d430ab820a861346c5190ee2f6538bc91941c2865d9730e6ad8738a721e4e50318b2cc4e472b3a52c65a2e544930c195e2ac4f4e713634c658b91662d4a5aaa052b4a5945e4e50ee274599074f4c299d28e30ea995d2ea0eea294b0ea6c850ce512a3145a94553419e8395360455c55d7342d3310316f0999962e44b9471362d472a06364698bb0cb52d172ae42c45c658972f6604bb96f2be5ac569731e655ca894d10b51c9c94e1e63e89caaa12e598bf845d67266818b517652ce71b61674cc26c9f90b1b657c2dd331672ae3cc5994e9e84647332c6c8998cb5bc59d5129a3326845c8a2aa2a398105faa69c8bb43c32659d172ea1ca3cd331675bca88b78b9196d797910351cce8b313f42c6994d30252c6d955272ad86c90b17f12e56cb7a7e33c9c8a994743cb38db4342b6a388baf25ac858cb15655422e578d93061d4c889702591e1f46494740c5e4cf0cf2ac858d314611e45c8113d22e4e8411511561d51914d14a14a8b9729989991955c9c8879b62aa51d0d41c20e51c5c90d28a5d5192a62b45a8e529a554bf95f17e6049c96f29642c5549e9712de4e53f38d2d)))))
(br 131
(br 130
(k 8 23 0x1230b250d2b34cb989190622e5d9510bb38c20c9caaa25638d5719e1262ece715f25c9f89f8af11e1f471825caf176aa8cf46c25c34c47a7239ca312b1234e43c96f27a1842484191e0fa7193f12e0af2de9593f2745d8cf0a54a4d90831232ec9f92b13239c5ccb711b25c236b08992bc2524e4e31de53448d2b2840969c8e24a87389ea5624c1f44e92307d34d7934215746c189812ca5cd5115113d48d551812565c8b28e72e6534af8af584236bc95514a584918a1a7a508aa96133d0f0959b248ca195f11e46c518a11c62ed0b03b15543caf88d99e42c5f899a2e10b28d6f32c39d190518d911e9189927e4cca68e713a544ce93515e46491)
(br 179
(k 9 24 0x12d10f4cc4b42950f26a4e89aac228e4cc8310f5bc4cc8dae225a9e8a3ada55c1ccb790b4a4aa851d6f206928d0a2e0479462451b21a5c4b6833a0655492848a1645c419576046049f885ade2fc535034ac9119654cb08ab1061228b95524a20619c3988325cab881a5622e43d8114d2a686899a6a0e74ad291de19667818d4738c4cc959035bcaf073a562deb8851a8e64c6782447309d4ac831254fc4ac972066c8494af13345cb68adaae50ca68e31b640c9a828533206252c3a1e2453912b0832563b93904193a18a8d93521a5dcaf09d0832bc310970f22844088313450c8db2617e2bc9caae12e1429c85d10242c9e9352ca46c8695f169102aa84baa22e657c4087a2c84a9291024f4969512e25548691b3640b25792218a8c85853943c2725791725a1ec558672d650c9a91b2324fcaf95519743c858cf122398a390f2724ad0334c4942a90316e2bc46c92838a5a2e838a9a4e41ed351432660e2a390b0550da699352840aa96ada16546c8baae0aa2049a92246428440a5222e1447382507133c4382aa061140852d0832bc1722a9224e8284af2de26c20c7721628c3d8db0aa2052b05912d51cb0839a3242c51d29085a52bd88d92d232868878774ac164911694e4154859395f446c958772f625a8690b4d4950950e2184518731021c645ca192e0e2949352f226a4890b294bb)
(k 9 34 0x12b11b2462bc7315b40c679172ca57cc98831352468795528e25640c1b21551b2de5cca195521ec08c228e56ca695f2ca5ec8b9430b25bc81a720c28593f081a56554479430f64648793925c21e2ee4942655327e4cc5a5170595aca38ef4acabade20c1b24b4ad8cb2ae684a89a52ca42c8c8624884cd170794946c8a52a22449491921e4b8778659463088c90f39c4ac24a73a461ce8b8b8a6633c33d0b2ec45c9984c89b2b65ac5d8ab12211717455142295230b91769289198a28e958adad2818b082dd171432aa9194718a24423d0f17450c590456c4143595232ac11529143274096948c595745c50c6324a52a729e837848ca3955694d8b524ac488d49a613ad090b31e544b8895a9a1dee0877af225634cbf12943c2be51d294f449429c9ea561f887a7e2862729184ea564fd6f14d40c1bc9f8dda1e46cab88dabe2563b90312b06346c8696f0de2fc3390f2a227a948914b49714d21e23650c9cabe5949eac2116216929391252749f93d09d6546552d0e71144885c4488aa18cca8455e42e6878bea4642cbd92509d4e52914469467d4d46424c739550f21f4af877232284398a315527a9f88f04e8931146994d04a4d48c87b14287823d3d40c11462a72254489326d89327a38c4189129a57c5c82d32eb88592b6342bc8811711b4d88bc93a2f2ca8352a25845a442c5d8b94b48d90f4acb28c513354c096ae257cb78591c45d106204e889121617628cd08d365cd897913a21c55a4608725c5d8629732ca5453313a29a1a8408950e2b78b98bb2aa48d810d32e448887af24b50d09692322e2e94d1e4256b0895ab65bcc297308748c2ace32165342eccf12251c968a6943246bca6a5f45bc4b8d3092364c4840b023765d82c92254c1cebe90e2a6b48b09a118abc86ca062be5a49d49445c45cbb17122ea38911475e418d0f31215f585812165449a94a22e48c528c546575)))
(br 119
(k 8 26 0x9992b16f4f479947181494738bb1a615e949432ce1a74f49989ea5216c2bc91a724344e54b181494a187904d8912ec4f48121a4a49188f17e14ce745c41573045cbb2e61f5330c96c46992b252544a5a322568290d286544bb24a21c302bd96b29a1dca8a52176ae85b2ee36c7186f17e22e594829a64d4be88b93d48c5189e8b2a5620a519550b61cead882b021a64d8b28e72ec4f52517e38c6d9435bc4ad731472568c9262de2868289d2563cd3f01432ecc1ac2bb95328e5e4a69652be2969495b1553cd171c622e8c95126a4fd5705ca7a1432745d9551721764f4e70bb2bd2b2ce57c9f894a8e2862d67392927e2bcaf9472ce16cae9234cc36c8f1354340e71b65ac9e8f3136d388111e434bb0e71f4b9823a561749fa3217f4ad4b052c61d652d248c4393a6045c8814aca10bf04f17652d2b27e554478a155d0f)
(br 115
(k 9 41 0x9e8919165dcc39690e62cc9f85312e55d3d1612466c8590ce20c52d4314359428691a528b8db05954b45c4b93f4ac4f5510510478e655cbd95d4a44ac8193f06e2e4a1ab65949695146c1749592224622e95a7222e2060fe958a108355cb98b75fcbb0bb16746c578972d6544be8d95542363ba6615754c9493d33c0a745d5b2e65446d9552724a4a184397e4cd6f13f17e594538bb0bcaa6ad9570bf27e2bd2b16e33ca8857a5224abe96b09ca56999733cc04f56c5da4a40c5997d2ca22e9698119e5bc999512e64a55f0bb1e64ace312b25aa6852d1b2aa5e4d096730657c6782e9e60ba9696914a11c9c94d2c2594a897327aa382c22851b28695a6a2aa17e1ccb58790de2444b93d2662ec6dc5ad812bd2b12b11c5fc5fa7225681a0a05e2ca0a12ecb70a9afea585d14d19c19d172d61855ad334ac7995716b29c5fcab94726a674b49816a44148b8cf2be5bc999471e655d6116146c52d7912b2462a699aaa03996514a19d2d09d4e48284e97f52cc089918139462a5605e26c4b96655c2e49112b29c8d93550c26c8f43c6584d84d8a1a469e8a51e614ca693520a2be414b3ab65187190f17e2e454455a6a28eb093f2e650cca85d8a512a19cb988b13a554799772f652c719472b625c9f8af4ac2c2b390f08da56a393f2f21a81751b06358525147574b789684aa5633d171512de6282293f29628ca195b312604e58352ea584d39170bb28e2e90f18a2949aa4626a9ca1a21e25a9e9472a22063cc57a66236c489f8e323650c9709714650c8b9474a432523014d4d40c879a12ae38ca998724a306a392322e4a4d8a5615e26c878f312b25a48c9503092a5b8928a613648ce315f1dc518912ec14648c4e92d2ae4ac6121a2649290504a0c42045507a13a4887d0f32cc2050f18a5c81f423b6240cab94721a5948b92357519)
(br 135
(k 8 27 0x46c9ea8651c5d88f54cc09331969688cabe1e68b94b12628432c8ba0615eb0846ca3a5a1965ad1929c13a999732cc05fa32a9a5a6d8b39032666c4ae9612a24fca595742c6c45d95722e6a49f9891ca5c462981142584a5a9a14e82865822c9d45c5395710e2cca1829d4334c5da4617e50c999614d440c698a3196246578bb1e633c9aa721b6316c48cb17233c518d3232246538a117119e599571675445d9814a42dc9f85b97e48c4a56f10342cc38b31394cc172828992a22048d8b2a7a434948b329c5ad5517610b59d1709eaca4d44e87f1765449696750c1394f4b754ca583156b25c45d1901f49d0c55348596e17c284971832fc9682dca12cc3f8a5a32132499b61532fc5b96f14250c5398312e42c9f94b21c29c4f4c50fa52c4b8a69b609a36d6728655424cb30db61c2fd1725a284858bb55c42c408b732d2b)
(k 9 32 0x25656c6da3251c4b9352fd3f21a554948a39e62dc4a44ac69a322846c96521a4d433caa9792d248c6595b16e4b433c9a92b206c19bb33ea3a3621a9988d92b26a4b481ace12d4fc94a161252569f9572329e84b5231a6394aa8a312e6eccf98316e3ccb38969231ca67cae8731425cc5190324a8595b2a65349a8db25255c99ade6044b49ea9615748c4c8a31e646c4b96711e2dcb49292b65449a933142465051764e455c6c93f23c8b2cabf9812ae5846287b0ce5bc5791b0969232fc48ab62b685853a8e24a27a579961ca9984d8cb2ce9ca0620632c8d8b492d29a5944d88193aad933272172698d912d2b65a4a72ae61c56c65a962d2409e624632c6495b1a682834c57a7a364ab852b0261caf8932469482ae579e622c4d8a39964fc948914642be579792724649197f13617e4ea1a0a7161494f31362842b6798cb4b449939246415550578952ae2647291b3cc4d97f0fe34c4e8bf0c241434d1927252c4b9232dc5d823296a062eccf0d905b99225c949711969290d266464aa8cf2cc5bc5546581656916f51caf2fe17e96839902798930bf2e48292312d4645d8a14ad1710d10b256494799173649c86ca9624c538a317636c45ca58bb26a4e4d312d2524944992b4cc38d2323228543)))))))))
(br 157
(br 87
(br 103
(br 134
(k 9 28 0x10626629c26c2644dace79975306a389713a54c674468e628e26c53cf346c25a4dc8797328e61c4f91f23621e548b1ade65a6a15117423e79ada1684948ca8e25c4594f25e47c9b9070cb604398514cb4d44b039a36196999370f32d432d871875b4ae94625228c3653523247c5451b2ac4cc32c4124a53cae91f08d0b4bb0a39762a29a8ab26e29c628f32e4104a28929e609b5151b10f5948f83e8ea0b25143ea9a23eb69371712aa5152d11b17325a29c8798707a39c7d26e53c8fa6a0625c9193244d447cab8fa0b4c395f14f39c4b95d28a25a7988fa7e464b78ae8751e68d92f38c5b42794726e29e96879a521928c81e47d4bc27d830f34e45d83ea1e6d83b91b21e4dc43c6f1c645cd353c928c3a0e1768c8c528a55c58ce711f3243cc7d25e5bc494f705d27e22c9b0f328c2ecab26a1e65bc7b8bb1561c84f88d1362ec459732de4fc628951e6464af9961962c68f8f70723144a96d2be464ab96f27e39c6f092a725a879aba13529caea1e1c66d841cab8e723e92839a1e9b829c9b92d15647d252e443cd305d13643cb983d9ee2ac538d345d59)
(k 9 27 0x969170ba4d43387b146878e632c29c831172ec998ab1ce16a35aae91718a8d94f15b3cc584e314f0a31ce34c2441f54715258ce30cb324948738c93cc38c9b14f2ed1b0db1924f4489532525653730e22e55865ab64bd250e759c46c244b929a544998db30e51c7195f26a43d0309ea0607d46ca390f146544b890325e998e308e31446d2903990e2645c89d2ce2442ec8318a22ca988d9364bc55cab0399967b8c09461b246cb99b125e2ed330cb176c3856d6928a81a4a2e22aa7191732217b554b6a36124554ab0e0aaa38c449522745c8818e317228a55ace236948b99832662444e9031725da5a839352b638cb198f2a213a7b89a93226a5a89aa520e66447b951302648398e31b29994709289132ca997b26ab9a0e28a38ca72be4b4b689293325226c9f8f71765b4b7a9e4bc698db1e62a687a720b38871322ce3989294eb79e620c5a49718b1ac6593720e20e24a35848ace3cc38d1b048a4a514c940c1f481a1e0fa29ca90b386b40c978f310e5445a8a921e2de4d8590d320c4584da9e1529b8cb0d425e54879a3640c2450f2d24a84bcf32662ae1e654a361bc3ccd312e0e646ca7a0651c55c999c614e1ecb905d0e4c5062a0641c558cb45c41cbb4645cc19279a3620e5d8b8b6e65c4d54717b26a23238d335444653d0a361c4d5291191224949a8a74fc9b8398a71532ec65937306878879832b24f4c392925e2ad5d13314f4a5390cb45d1f))
(br 101
(br 105
(k 5 21 0x11714a8695925a4d4ad8f320a20a9488b8e622e9e96710f53ca3886a3258c1cd3715621c27925)
(br 123
(k 8 30 0xf60fa58c4951b4d4528b51161071bc1bcb787d0f69a8cd8963a85d04590eac96b041a0e294b195d08357c5a9872e65ac998b210e5bc9111b4b40755541e91f4d41c85d2a6294ac8a925a51494a6e20ea389c93732471aae6d44a98707256c2e96d14a4dc9489128a4b45396f29a53ca88c928e2d4a9a560a554c559570ab31eb78c52d651c2ad2523647c99a2e11b47c9596b20e10647d172ec1ec8f883146878879e60b4aba2d51b24a6d8c184e51754c2e987342634b295b15b514518b09832ae28c3da660de5548ba4a236b782952512c1f49cabe21e256929b62ba8f846cdb98327212d7108749451a5a15b2ba5b4a690f4e454989256152469c151c20eaa8b9a5a43caeab21b6614968aaa4a5653515f0f361c4b5331521ec4cc3323e5644ad0f22e538539254dc2e66244f2d44ac969370e25843991b2baa882089b9251463e99521e2944a92d4a50d)
(k 9 24 0x4e42ec9990d2724f453d0f47cab89eac2534a989ea8a4d44f52d12d36c2ba868339c65bcb588729e4953f10d24a8d8949232ae9b85aa562d629c29d1f10e2d43796f2462ac9291b27e4dc6da3245c21c8d8632e6157604ab25227e9591926e1ec21c64d37106b1845a1e2b62ac1cd3308d1565344386324a53c9f96945ca3886a5a5442ae9299b2fe4d458d694a451d1f07343d3917327c2ac948494870d626c4687d27239855a6643c8d9460b09569990f48c55c5349f11a63c9b8871226544a463c8758c9f96d29e5ac5386323246ce31251454e48b91f252468aaaae46ca8892a6619c555951334642452d07727c21c4b2fe8690f05953cb58878e624a7197605a124b493d052a1a4d43e91a0d64484520a26e1ec19d0d08e1ac3b88baa63983792a05a2949112504520a998c92ac1cc8ba9e22e2acb496d30629c3192921e2eca783523e8d8919c60fa26aca96924a4dc8792929e0a41248b27c4348d94727248ca78291c65a4398452563069295314e0bc1e88b04543cc52a507)))
(br 100
(br 119
(k 9 30 0x4cd0733a4fcb796529a57d0d1175c49a83d2b622c8791911e2e49b87d1ee0d89ce9287d0914649b892a0e122b584b93653c51492a2e21d1b1171228f8494878122aea8e8694f36c8b8b92729185652527245c8290f26e56c9e88911724a479190ee2e44f87d55c47c91ada05324655c9e8db23241c8d8551d46283913a0e23e88b9222364e48f9235acab00aaa292545c9f91f232544528e226c8794f26e2746da560ee55c9e90518a48c8f93710751c5746295b20a51c8f9391f4438f721e2664589185618a47ca790f136958791ec2b64948d9b614a8c8af92e20c498f720e43c8b8872561ec5c91f20a4f49c94e11e6749fa8e1d4c68c507a2bab296748cad95512e43c8c8a28c296127e56c4654521e478c515f1195150d1455742c28daaa605330a294eb58209193025a44345318a56cac93f21ea783229294714d1f2a2232a68c29612e643d391192e447c23d194f44656d08f33a11e8c94541421a99aae26609e9c8bb23639c548972d628e25c7b11b55c8796d2741255bd194acf3)
(k 9 29 0x36c419160b9a1e6d89323e1714351b53c5189c94f29c3dd2313921e2ecf30db2ac46c46d0f5141bc9b27e14f4b4959690aa5ac878e51b247d2f08b23e48cb392f14e1f51918a11916f53c5487336c5593f23e6bc3d87bb061769c87ba6a1ac41a6628a23248cdb4f459c9788714e4aca293f236929031450449469b89285392255d190b39331465393540d2525a54c9f95d136314c09691b2554a69352aea7899aa21e614e81ab614e46ca7a5e29e5d8798a88a940c5d93507612437953116958b59ee29e0e295a1e1769c87990f1764ad3d11906740c8d93a0a71525bcc19532b2c39612e62ae4fd4f2461ee43cbb0db11eae861cf72ba9789192f28c48cd91b146436d370a746d0d39c3cc8ca0a095a1a7b93d18a3640834ac379ee4f4628d9174a389d09b19c498ab2e64cc54d1f14e4dc8c91b45c146266236b395118a8184d92e2a69c88da1a14e958388998a62449597614740ca88c51bc13a99a2e2364785da7a7387b1262ad07))
(br 98
(k 9 30 0x1194ac3b8b99a686869a3221ca393d2ba87839a462a44589c93d1630e74bca714c4b85ac730ae564b794734a2d4ae9332b605d43cd340c18f53c6741407e5749e93f20a7994711940d6708311638894879a3221a544ab93948c4d91e15d34c43d3d2461bcc090d12e2a48288f1169b85a93315d29a6995525222d1b10d1034bc4b91b11e53ca38931522569f9574944148c93d2462a443d1b11e55c9c92b45c11646c1d48f40c389292721bc9988707255c46c6741c4bc8d92b2b24dc919ee0e712c919172ac22e4d91b1ec8f89493d0538a62463e94d21e41c9e9172a443c8694d4e44e49e92534c1265494a0fa28a9c8ba26616d0351f14e23694892a0a3dc29d0f27a41c8b8548a710656ca893d0f31521e8790f324c38a4660c8b0d30ea43d3710f15245d2b15326646c970f314e2844586b2561743d8ab2e44945393316a4f414c48d0d12651c3887a45cc193720e25cab90f23cef0a7086a1e9c94621a25e48c4a51b55c3028da3e0e4a889ca9a2363bcaa96529a5aca89692724a43ea8a23e4953727a26e53c6f04949330e4dc4344b15613e2a52355c9791f16d0e44cd4f07546c0e4a78de83812e778b50de4dc5595b2e251473a4a1ee9191f4ac4950303a91b1e6ab8b50a948c3788f07228c8191f46448cae98116a19c5187326e4648191b34ce3)
(k 9 39 0x91a1a20d2526654cc796729e5344389355c4d89111e6c95d25e1de1de6d877a1a1dea78a7aba1b2b392f46c5cc73848a5e798779075b424a2ae778e346cf70a111e9e8b594f136878738721e682877a321e622c77a3e10624c8f93d11e2464b43993d11e47c5d45c0d91c4b59ce3bc16341c549532e626c489ce3bc8686d0ee2248291921ea291f31e2ac718b913a21c7ba561b2112244418a54348b93d2324144bd0f1362e46f1071de20e39c5309b1bc13d1914f2363cd1f1725b41cc91a2e3382990722e1de458f65d871a0628c4c87d14e2d446c9584d89b94e4ac8b8959b214a9484acb5284a393d1330aa2743e9751420d4948399ca4d4b943c9284ad6f1768c853ace1474943e88713229cb48ab26e21a6c9510bb4d413cb51554e413d5b1194ac13c9c94548c2ed290bb4f4ef11b24a05327a2244994d0ee4acef06e4b48c89b1175649a8472ec4c8a126e1bca392f25c09314d29cf30de1743892b4344ad0f1561768d8aea6e16a39853a7e4f443d4712e6d84644e92f2e46c9332722ac9495123626d0509aa7a4acad87d09b8fa878bb2365450309130225c959232724145d90338cd3)))))
(br 77
(br 105
(br 119
(k 8 24 0x8b8bb12b0fa2ac772ce4642cc5d8775bc1f41ab0221e9a89e8338faa588d8439666c82ec5c8ab0f2aa98b2de2643d91924c4ac8b94221e2ccb3a5212b45c15cb34e4284970b78a667a2e3cc87899a322da949930f31768d87b8714bc27c1b96626e564d907528413e2e8b38de3387ba6a19e0de3b8f625e6d92308b8f3514b90d90f25448c89523664cc095d27248c7987d26e21c5387b13a4984b8bb2942845d8770de10e498492a65aa1a0e32cc7987b256464a58971562e505)
(k 9 31 0x13d2d20a4fc9794e45c998234a74344155b0932e49485b0573644dca1027a6ebb832c4993f29c8b98a12d56c575371b65dc9e8470418e628cc51423b8399662865d830919176605470a71761843789321d0f14322e9c94b12f17245cb38ab122274508870de2d4574b317616629c5da5a364ad90526a4e49f91b40c27a9ba4a38c1f427e999352fe5bcac8e30f618a2ee2ed0d43ca58ada4a3b88790e10f4b4948e34dc21e3b9662669e89ba861e69796709e8ee8b8a307715b23229cc3a1e17b4dd2f0f346c5984dc5d18a0acae9391761bd1708138c9a8b610e4944cd3d364cf03c93f45c45d2f2aa5bca89292664344ccf314b38c6c8b325c02289e6594f0e221c4b4b913a2d4598a197640d0f10f5fc929672324fc9c8db1c64dd2305c93920a53c58cc527a4dc979770c545c4e85190e1c46d8399328788796621e5d8a89292d4929471e625d2b05d9454bc3b8973164e46298119659cb496108712e2e45089314a13a3b89507520487a2e25e4f8658b5544a6853cb9a1a32cb38774a432d050954d44a4275170b922e868ab1324946050510518f5bd3f10f31445c5cd0d4e42ac3792e12e9783090d2d421a3993e16a2d28b93912e4bc9497328e2b64bd2506f14c19d052ed2b07725214e8792d28e1724b89fa2e52c4f9054cc2c29593520a4e4948b52ce27d231590bb43cc596125245c494969291b250c4888753c364a3132678b48a799e21e2798718a16aa685ca5221ab1843d2d51453c97094a1a4d4a2aba0f3574d08c525a04c4889725692894a9658491a6e246176868b538cf7))
(br 103
(br 83
(k 8 27 0x3693d2b2879252a49785b10f12d21e54a1624a5688593e24a488308ea15b12d42ca34fc5ed6f14715b43c495072ce2b44f85b26e4bce713f4e439c3150b25c418488738ea4bc859672721dc4f9c60e743c7192a2ac6d8ef0c912e2045189f09e54453c8b11b51cb6839d0f2a21d55912221e658db3cc46c2398b18a17129e8da4a4e4948db2ce4fce50952b25144b8a326a3bc5589108da0e3bc878f3104d912d10b394928c504732c9f91921a11b32d4313320c42cab2728b8b9)
(br 193
(k 8 29 0x9ba4a5aca3a364fca595d2c211b584ac90d0a1a365da8a26e2585ad1b5c41ee8bab623664846d2541c4b55109ba1aa6852d0713e254a293f12e22c4c95d2d650d391692725644894b27e59cad9074d445d4f05da2e9e82ed1b2de25c2d94b46414645d071325744b8494cb13e12c628990fa1ec519ee41845c10496a1a464a699646c2d8974cc3dcab1431713dca883b1464e49984f20e4fc4f8ab4bc39411b4d5252966c872a2e0a6364ad9672de1f86c9921b25d8839464f44dc4b50722e27c4944f9526583dcd925c364990cb22eae89b94b2de2ec4f8c92662d86c93353c5653f12d1b256c5189929e4cc9f97121a97a160a795b28656445a2e5d88718a2649c9352f64dcb18a32665986584dd0b4948394f38c2ec46cd922e38cef026e8393328c8c89132cdb)
(k 9 29 0xe62a61ed2d07b16609e1515150d0aa464238e3166314478ee23222e7792e9980551849a88b13c378c51dcb904f1331dc7d12d1333949492f2322d83e8bb1c650c16d1b21aae871ad628c7382781bcbb232176aca8a1d42a93511928c3cc7d2d651ccb04645d1e6228552864dc4d5072d61665188b9ca1d4628e732425220eb09512b225d332ba56ca193727a6c854899872a3645c4f2d638c798b90f24c87b8971e645c4f84b8eea785193536c22443c838ab26e5749a9251e63a89d1c626aa288ba362b41ce8b91b25423c2db522cc45c350114bc2247d0c23dc97837a0e0ec24ab225c3996527e5344a865885a4a50d2d29e2cc4940dcbb45c4dd352722ac2a4e314324a8d841d2518f46c858c91b64dc9a8c22a62868daa220827c4086f2ec3e89793328c3d8ad15225411e5d8a932d191250610de2a9720824c823896a0e50cb294d27a224a789526a0444b50f2ba62446c2394345ca88b33949108d9e638cad8ba94b342614a699530ea885da0e232a38c91b656446d550f332c2ecad95128e4fca18658b91067b8b58e741c2d8e309b9ee79846ca91124fc488fa9682ed174f4645390b795b1ee41ca1a2e36d2f1461461d4459320bb4b4838cb2a250c2753d29a28c4ca1605d8f328a4dd6b4b4859b223628cc513957443442cf7056a9e8d93f09e9485c51b3956d)))
(br 101
(k 9 27 0x8b0419230962348587b1261843ba0e408f30de5bc398a32a64dc17113ca90a94343b89522eac93d18a22c4896f2722b4a190d2ba5d4828948c5a0e6c85493742c4cd1729c42ca192d2321cca31172ed0f10f1464ac489b62ac1e62ec518869371dc85a1e2ac929832da47820eaaa1e5cca792523250cb69372ce60c5595d09f94e8b96f2962ed1b06f24652c5d9c630227c5a8a709f2ecae92b15638c3d96f11e3cc870968ae574998a28398fa9293915638c67427a5226e38ca28ab1462ec99a0a2c214f4945a836a563e81f5914b4244ab10e5bca70db26e178878be13f2de85ace1165080a6378fa2845588b28a8d8a292b1254e4c514f2de8b89b91724a51487a8604f1dc5d835082096488810e609e29ab08a707d1225549696f254299520de3893903ea1e2949689114e14ca29292a24e4611613643649f90e21e468438879b65183b89110f29ca583bb0e234388be10250a1a0e2176928a326e252b68ab1252444a41129e1767191e7b82c29ea1e20e8d96f26e5ac0ac244a92722de9692926e2da2a28d9230c24dcb50b528438a1a16f272b691e09520a4dc5288f2a4b7a3213f3249b88f20a9289f89fa1a464b593920e4158309f98a52c8d8549ee8b810ca927a51c8b8549ee4a45595310e4dc92a5621a4a429d0f27c091a56b595d2da5bd0d08b46cbf85f08b2de27c812a61225a8e325222e1184891b2aa285253065d88b90f2322448281a97654c7193753ce7)
(k 9 38 0x4585d90d2c65ac948972de574b6849a36116998b320a48c3784616339c8188720a5bd2b27e4dc8581ccbb43c40c8d92313e2cc9f90f2164dc4f0ef1b639cb69e6176518f72321f44c91715629c174718978a7a5660c9f8e311e39c28c39ca927e9194d2524ccdb02e94e8d881886a5e79892a0a12540ca791b1e638ca893346485881a2e22e598959232364343cd3d26e41c7b93321623c518499b687823c9712642c919331c65598a04113e23cbb2164943e89915629c8b9192444cc2da3788b2ec9a88b9421de9294b1171428d92d24611723c9308689e418a388e1de0ef1221cc9a84b0c62cc929232ed332da52cb38e51dc9f94326e3145b50712360c2ec9f05d9471267798326e12616d1713e13e4587d11b1bc2308c85d2ed2b06c9de43843c4112d28a9e90d27220c2995325e58d2b1de4d415287a3228633897b065742568b9192de51d2516f29e919762f658c87a0e0750aa3945d1b24881193a2b4478489e61163e88ba363149f9ce10f25e7392520e46c2ed1713a13c99a0611b4948796d0b33cc8394626611e53c9a94518a5ac77a1e5b44f89a95212e8184ea0e1164cce51070e740d2514f4acdb03149c9ce43472883a4a2e88386f1e613c2f87328c394aeaa22b646d2f06d9469e8519b22b68b8ef15a19c9994e2662a4ab14f42cc90929ee4ac4e89122e3bc6490f1ec36c7b87d0ba4cc2f88193f2a265436d292668385591e2b29789fa9a12f39d1b2160db4350f12345c1f44389711e5b48b8f3464278518f64b49a8a51223bcb5))))
(br 82
(br 101
(br 115
(k 9 26 0x1512a51b08b4b41787126e2cc4788915a16a7193913708f38c4189150c8288d89147c4e496a0e1612ce56daf25a60c488b32729984cd0f13341d3d11f09120e1165c50f27e3148fa66152b6887aae3069e9514642cc969230b35bc9f9371c641d4f0c92c21228c90520e5a4c087315a20c229391192ccab8f31ee92ade5846295d0ee41ca19252a6434b694b29e47c2a5750c94fc2cc911393dc2a51b15a1529ba2e02ca3e46c9b92315a5444087d20a4649e9465b4b18518911922b49eaba15a4fc9c91655ca79171e64388f9351ee4b4a893d28e15c389251c621c9ba5612b1bc1bc958ee12b21a50c4487e6495d16a4945448ca3e08ca1a4595d2464cca2ac62fe5847b98b0e22d43329e040a328f8b524a17c9c95f26a55ca290d192a985844906c258878ae21e1dd6f039aa623e868611162c6838ad96a23eaf85728a1022f90e2ce2328f9462be09eb78770ce45c8787146c286378b52561dcaf8951525fca79c65d89982cc812a25ac8c9392865744cd1f10f15286946124b6957071a3e5d92b051a1a4583e91e176a784ccbb12241c6287910647c9f88b45c36c83a6e4f81593303a3dc929370725fca7)
(k 9 33 0x34c224812524fcb189f266464388ae8912b29b8492364343d9a607334c4487b2664648686b126184ab89e22e41a1e47c0e648a0e10711221ca710245c1cd6f23e574b49531065a836422a1e9c886869ac21ecbb9672ae54c9492523620c9b86f11a24c2b88723e598879191dc4fc9693721a2043e85ab0209e47cc3869a8a4ac1d96b06e4649f2365184f90d21e46c28d1f1662d43ba960872b69296b08745cae8af8a620e4a5331172663790f1a654cbb02f13934a14eae94329e47c488b521a4650f2962964384384aa1a5d88f8bb16a8d858d295a4244a791954c648b30d322e4349592320a46cc995f2962d44fa6e21a43c770731bc21a46c2451f494ae9464582050f05711643c8c87122e2ec266518a65c5072a41528b90d24a4fc8f88793e3648f09996b21a1cc27847a6e53cab90743c5a8a709f4fc959b60d3069ade58451d2929cc09392ee87886a8a2a4a59532ce07b2a4a595f2469b92509f4fc23c7725621c5d9e614611f28c1e9190314cc868a90f220e9f892a165b43d95727c7992b2461143091b0e62d4a78a708634ce30494449521128f8e323c0a91dc4695d14247d5b4343248783d51428c4983d24458c8590f2d45683d9452964a50708b364958d306f29e24c5a88b2ec2b23b8b8a4a8b822c4789ca2e4ac1e88323e548d31764a88393f2ae4b4b490b10553c47d1b0bb4a447c92ae211e434b0a2e52c56c495074e446c23c13d5f1769290506f45c9fa8a0958c2929392362d45d8ee2361a68b8699764a90e1454ac9b91f08b2d48d839a0e4e4568890612444e48d11e2364ace312b16a8687729cf7))
(br 105
(k 8 27 0x4510307d10d2168b9664f89301c4b945c4e87b21a46c9992e56c1ed37145030a3220a4a52b11b4350f10e13e43c3989742c16c8ba5e21e0766292621e46c4b8920671e48b94343cc510621c4a8970c2234488509029e8db0a13cc4353f0670fc4dc4352516a7b87b91208185d19c3e9512364648587a5a40e6508f70de21c6111a1242d97253845cb30a719c9b89708254c14e8790221c3d89d1e646c7b9b221a2d4e343cae9232364dcad90d076674c582f017976508e31122543e8a7043d5d24a498490c26283e85d9424f850a6a10d29cb50e313e5984dd1721e21c4e8a712e6c83883d98a828868b9464ef0c585c94e584a29370a14ac3145f27e1767790d04e9662d93945c718db1e62d4530e31662d4a3)
(br 92
(k 7 28 0x13e1c67988b21e518999de22e979232364d44f4530be4ac3bd4f16626a5088ca0e16cbb10621c3992d2161122569695120e7b8a30fa494c911e40c0928e225ca895d1de4cc3583890614c5084e8551664d48c8ef234bb3241c49f11e2a2448810fa738a7)
(k 9 39 0x1b60e616610cb325a1bcc923c9a93920a43460d1f2860b32ae459de19236c8326e738870ee364a90ef10e8d864ada4fc4cc266a29372cc2795323681843c8f9664352b0d91ec43c6c9472da39c3148d91640c9593f0e64ccf30599de3cc3b87d1160ec9316b41c2a50b11b38c324f711b1ce40c398308d923c8390b1261bc7b92225c18a8691920642c9791f20e23e71811e6293d2be514968ad10658c7383f1666d96f25e16c3b92910e126719431ee0f73151f216928718db3cc16627a1e1ee378738db24405ccb3464c923c8291b0c624c3793f28e15c409292164344b8f31ee47c71a660e30de16c3985711224c4598a3d8839372a25a4af92d15a21c3787d2324148590323e43c59a56364a30146a3a0e9292b29e25c9d0b3116728b50db2661021b64187b0ea1c46492e06711216a4a1b639886845a3eb190b08b097324f70932d42d48384890614c4594f2ba24a649330408ce1c4569de1ec2a4f30a947c25d0b1dc0e618c9489320a19c9187b206419192161c43b88921e2b46f02987711653cdb2464643a87121e47c8585f0591bc4887b2741063786d92e4944e87b38c059494459ce1ec858f312a1dc958b51c618487022d0f1023bc7991f1c6414e715724a43c919b240c8596623e1c46489591f1de38c869423dc3248910b2544e8b527c1248f8248a28e628a4b4b293327a598950955bcb088910d1b24644a88910e2d55312e29e409ce46c1244089511224c3b9de2663bc8f8f71121c42b93e1de21ca787112d4348f89341c0e49d12b42c275030f61ce56a2e5d843c4bcb0a364f48b88912223c7b90521a41c2367b87d2b25449f8ad27a48c928672066d87792642cc90ae2048c9291c62d4a7))))
(br 105
(k 9 32 0x159166ac8c521a5ccd084d14224c33c9710e29ea184f50328669ca98b3ade97853a6610653c6f45c1ca53a6e5444949ba360c54f4b195f20a544adad610329c999e62d694853cf326645cb192f46453ce326a20620616c4e88320a52c3e8a12ce24d1b10b4dc51a8e08326e4f50b14619ca194b2325745d8f317c9184f41cc4598a3223b99d3161244489e94255450d2d04f0e65d49695525228430a1a18a40d4f06a5381bc991425989e9222ec4689d13715426ea2a6a4150f0e318a59c43935116284aa90d0cf2aa434971ca3cc51a7e16f1bc97839839462a1e61c48853204315051034d49f82e8c525e2454f24a0fc2649728e538e31e695824c24ca71121b448a4a2044a52326e14eac89f95b1462ec498ab2462568b8911dc20a928aa1371dc26e9293f2de8688128e52cae89793f45cb292316941494a8a2564dcb08c52aa878a2aa20c221e31499a8aa685392b1171552d0911294ace3086a6e679ee0ee1225583b97626a4b85d42b8aa2464e899266674c591b2524649306111b2524b8ab13a8681f46f1e61c44a4cf23219ca58870d44d4a1029c3d43c7992b314ef)
(k 9 31 0x1749191f11623c4f9763dc9f83d8739668791b12627a8582ecb8a8a8683388f0f64e825c2ec9118a2743988f39c4f48d8ad2c24acad9635a43149f266464499811164fc858f74949485da6a0279661ec4988749495873a6e26429d3d0fa22c47a061ce5580a1174a894d39c9e94321a4649a8912ec4986f0fa2b44787b2162ac62a0e09f2ace307294e4bc14e46c610da5b4450a6154379ce2ec4cd0d0f62464f879aaa2e8ad06d2369a8c51252743e8990e50e727a928ad26a4a43e9191328f892a164ac46c3d9331424643088c8a3a0e8f9c612e55859826e3690d24a7394d25e6489157429c8b1ee5182ed3508791913e314c91192742ed3511b574979075142e2314ac9924d50d0bb53c3e8992464a4718a73bc11e25c232819064bc7b93721e47c77885a36266a3881a2e1434956b01ca4a594779e61bc9d0d60a64f423cab90d1335844bc96a8622eb38351062c29a9835141549a88725ead82a92226650c6f15a1174355513553c4351f0a7a8610e478b39121ac29e55c4891e3b86f0378f72c24190d2a61dc3591b39c1552d07729639c85a3e14339c8694f0d622c96b061924f83b91f2061ac968b692976085a3e25c4f88f12541c24aaba0608b55c7b30624425c6111f1bc7b8a19193bcbb1321f4ab08312e4b48c91b38c1911541cc9f10611e2282a9e626a878b890322e3cc7791b53c9d15621e4c8a290d2365749790325a4648b84d49d494b28ab07a184252aa3244085d2cc25e22e8c93d252264aea8a1c69689108b5d48fada24a628a733c0519c62ad692ae9284fa5253c9994d26a5148b91936223c8188b17643c2564d4ae94f1561f4c92664a4ef14e244728e715a23505)))))
(br 92
(br 167
(br 105
(br 129
(k 8 32 0x2961162c8a512629c4d87b1428b845ac6544798918a743c4c84094511448c5094b4dd3d049a5a4dca8a8e246628bd8dd9591365da5e0d4598528fa0872b6166c8a469a85151750c28a9789ba461ec3e9812a285883ac238c26a5f92f4ac2fc8b9430925a49a87b15e1f4c09611c68284ad2d27e54c798a722e42d1b12d33c22e5389717e20c8d8bb12259ca192d25641467a320a297e52d0b0cf22c8d867aca25c14320d172ec4f4a115e1171b49b0f317eb793516558462c8d8cf26a9f89fab617656cb191b14a48c4384f2cc4bc9f9c60c53cd370498834f4489351c658507107362574b492f3024d4b08e321621ce50bf4ad25)
(br 87
(k 8 22 0x1253ccb788b8bf0ee24499a362668688ba7e27e514489472b65c4a89334f49a92d1174642eccf12e4dc2665085da46434514a3a362464888b9ca0532ec3788e09e3e90507b315070e321a4f45d88dade124c089112e4dc22e5da0e1e84d8aa50ae2644ac8931325841a9190996043e9e6414464c50f35449a93711724472aba12928e8b93f1224ac9182294e1f482882a322649a9de0552ba2b67288d1cc45cbb1420d48c85da6a26a3e8ae98a4150f)
(br 150
(k 7 21 0xba7b943294295330bb52c43d8113351c6042d0a54dc488c0a9a21eaa8554c8a2e4644c9334ac256c092926e6c49e93f2c656ca193359422c1550725691887894926a888394326627a5f92b1664bc48d4b17625ce510714546525093252284e310710728e5b9372a22fc6c51725e33c92a3608741c5f8cf2c655495a6a0499762dc2e8492a25287709a2041e86d1225550d)
(br 73
(k 9 30 0x2ae528a1a4a3cc8790d27a5344bd3509a1142fc7787d0ce1161cc3e9422a825c5d2044f450c5d3944481644bad21cc2287d3322848d0308e24381c4728c24f49aaa20670fa4cd5728e216509071434644cd0f14510e7988321a544f705907150ca8825c674e51764647106a17677ae60ee21cf307124a509810714349d07d0bf1ec1b9431571fc3dc2fc7d1844e8338de394418621ca538c590518b0735cc948a11547189717341c418e507d2248680ee4d49293762d5705e51c83899ae6116728e312e4e96e0fa20c3950726a4dc41d331c63bc51c7292b1e620c670971ec495750a2135250fa564a69752b64f4a893323651c719372463bc2284b9ca0ee21cf326a284868ba8f720e38cb7274408890308fe1f4718f31422245d59439425d4333a4144584d2321e620e8d9230fa42c8794d26e28a8c89e9c63bc59535022b029293a135395551424c89484ba4a4348c87f10e3bcb287d3143141748793d1de14445862862aca20c7b8bf1c446c81544a682ea3218a1884386a2163f840912154464628551f41bcbb1450aaa56c091927a1c50512928455461061252544629331061bc829190fa5287a25e41cab883b62644a892b24646c4c892aca097235051912a28c8bc93a0bb5648c95143491)
(k 8 27 0x1251224dc4b8e51351763dd0721e21c5f92306790f25246d0b22e21c9196f2ba22ca707310d43ca59932ba5b8c39de1235149b959102184489332aa3bc2a8e53cc28a5743ccf72ca21ca5a4a6448793729a51c5150b096594a596e46c838830972ec7987b98a24aae81550b554a68a3a6a15d1324d5290da8788d91712e264ef6043028590714ad8897b3205ba4a52c3e8622949495529a4d41e80143451c9a8958f321e949750839371e667ca5b025c5232da28eb28b2a1a4bc43d5d12546c28e4fd2509743495895a160f48792f45c4bc5851731445c8d93f28648c1e92f21a38c87aaa26a21c7987713a1f4d88c53bc1f462a9a3082c2859352663cc2a94724646c438c5494b294d0e272942053a162528790716955ca1092244ac9514f42e29593f26633c2395d0bf494a58971de41d050c5123494cc90d28a54519)))))
(br 103
(k 9 27 0xa38ad414b784e9253cc779171ce4b42b292a062065ec7990613e598818970fa2524f47989792239d251032cc869591375345a52d2a2b589287b57424a818bf20e14746ce31de28e8b96f1032cc4dd5d1cea281c682a7e2bc598929031222047790d4cc0f69292925a4dc97a36265031c61fc8b88b2c63bc8390d13254448a8a51c1c63995a206aeab62364345694727e4bcc995d24a41c8b9ee10d2bc9293625238c3d01544799219347cb712e1bca38e31ce1669693a1744d87f18422e5647989e8c94149487996e5444d8ac8c94b49d52c154414e355428a2b2325030de534a88abb024dc9f8aba662062cc7f1ee15a24a8f95126e4a44d92e28a8693a13ab795542c1325844bd5140c58d0b2b252c4d885a522cc73841c9d2c225d7f04cd0b6050d1de23ec89554d44a49688f9072ae4cd031e639c7b95511f42c4cc6f0948aa41c86a360aa3bc8f91945c2ee5ac9781ba2e4d443a0652ca38a3a3623e2d8478910598eeab85c48b1711551f11f6c45ad1b1571bc40c5b17111441ca586a8588387b2bc15e3d8873cc17e8191922ec183b9ee3625652d1170871e6c18910de434e749411ea28e706a614ca9752ca2b48192d21ab6976092992818991ce5544948d9e62367190512253819c7191652c3088111e2645990b1e629cc5)
(br 95
(k 9 36 0x10d42c25e26e4bc40d0524ca390d13f45c40ca6a3679852d372864bc4dd1b13e51c9e87322e48d730f7206c9828a534f32b254424a7b9374a48192626e91822e49aca51cb49512ce1bcad94d24642d2b0dac089e8ce1714a4ba86d28648c8c92b43c095a52534934141d88f21a19c8c86f0da252a293f21e48ca883eab665cac92f26e7983b0b611c4796f1dc9e92555c6048696f25252c8b92f2462969e95139c2648b12e1434948d98129a4dcb38a19ce564a892338c40c52a5a4e83dc3dc81a4a43cac91927a25ca588b14b12542c9591b30271881a5a5349d06f1e6a88e747c274ef06d12b12e7b88b1de27c9b11b0733dc4993f12247c97879aa2126a388da1e24a40ca894d0c64bc95ab60634ace726e4b49e89711f13f414e309292b13c8d90512e4d84d92b20a1dc869233bc38c8b2bc23e1475149f95111f1ccf31de22ca692d2bc3094b27a42d55040d0b23e7195521a51c4890f1de9a8514f308f9e68d93711b38c9184da7a2065793509d41440c5b92f0ee23c4d92e0ce48c578770da51c9b88f16e26c8b91614525a55c8b88f0ee8d8de206879ca1170e679827a4a3d8728fe0578e716517039d434ac352460471ee7391b1de8c82caf20f722e9592d25e4a429a1a1174ad1f09323c9e8b09811ee46cb292f0af0f650c48a4a2464942a9260baab97512f47c24c4389b11219c739232ea16ca52a27984aca193d106ab92d43c3dc958ac8a29593dc97a4a6444355129a1171552d55449448c48d292364ad170f34bc1ee38a5a1e64aca50312364487f11714ca89ca2ba14a9e89eada27aad9573224b4c091b21e584a892b40c25e57d2523e8582a91924a4a45793d10e27c9190b20645873a6a12d0b28d92938cbb)
(k 9 29 0xaf232284cc9812b6a29592d2644b096509147c2744acf711a244408af09a47d190af1b42322cce7142644c091f1543cc4acf7544bb14e1ee21a3dc738b314e28e9291f3ccac96e25e1ee1b43ea1aaa88b9ca176a68598b499921e52cb992f2ae464b299114a4dc185330f62cc539e625c48a7a0e71451ce534b2b625d9792b25444e92315b4945687d14e14a9987b96e9685d9614d4256294e726a1ca9289d27e24a979370fe25c4591b22e1668fa0621a4944b93520625643cbb42c137514a192525e47c879e627c5395d1ca5549e87f26a2b44890312e828798738958fa0b64487723e564918a115413c6d2bcab8490c229d2521e0829ee26c9b91b2ae24c8792e5995129a1470b746c4d9432667192326e15e8b96f2962cc47d0f14e0e65a4e70714352910f15e38c2bce72a29e8538919614942d91f2362cd030f61c624a5b8f720a4350b057a561bc918a513e24c3e89591b3cc2bc6d10329c23c4c8810aa1848b0f652d190fe62847c2bd251ee4348798a4649487f13a55c9a92d040d2526a21cb5843a96664af96d14b45c5b84b324718990de1f4e71221c65387b41c2665d9051192bca189703d0e294857a4652c2bc325331dc414910bb27c2ba7994e266314828a712e73864a560f3324739661765088d9c64d4ef))))
(br 172
(br 105
(k 9 35 0x17614524a8b8a39553dc9b87d0ce48c45ce50bb43c174929574644dcc51255942ed351e63bc5e459cbb2a625a2ed4b11725c62a0e3b94304dcf321e5745589b12e554488ee86825a85896a0e28e9b8aaa1e4342744518a3b841d2d594778f32ba0ee9a8a72861f85da5e0fa1ca0e55a44588b8fa2a8a726a43477092544394a513c1cc3d0159072dc778870fe1bc4187b0ce224408712aa25c9685d155085a8a4947d0ef2442ad351542dc4893d25a5556509d22e5d84ccc18aa4d4558ef1450e35c4a68ef26a25d572343bc3185f9760fa798872941c62a8a51065d4a890d3025949aaba3142445b8bf14a274999ca12228ca70c0a1a4cc4bd5106a4f49682c94a0ba728711513144887a49826e9ea2e0d43595b04f4bb0e65a5074941ad19083897124ae9692323bcc5099917495811234d4464868a70e687848d0721a9689282ca467188691924a4b4b48ab12241c7d2bc20e5389b89b89d2164dc9111221c4583d0b39471b1174911b4b48810aa4bc149ca55c0923594a9e887b0233d1705558441c53ab611aae84685d0e22942c9692ae41c97818af22299d06a22e59853a8614e9a8878a3a4633c7d1c613729622c9f9432fc3f92d28e2cc418cf15e2ba878914644dcc508ba7a514cd97d2be4d49b95b12f03145c4b93542c2344bc8b8872443e8c51664d523296122b287289b8552452d0cf0fab487188b8625d89791755c4f56113728626c9a8af24656c71b022e24f4b296129614a2edb13024d49b8e518a8385f8b290b45c6796318141c969611242cab48cf11641c9187d13a4dc7149503)
(br 103
(k 9 37 0xa58aba8610740c929330e645a3e52d351122b452c771ce3dca3892a5e4fc0ee81aba216aa89713615d50d171de23e9b8859034b428692a1a0ee5985d89d3cca684587d1372bcb29472961dc969c912e5a51904cd2d0af3cc81a4a25caa881a2e5349f95114c9e823441c9d1222325790d10345c0c44882a1f414c3e8491752504715e4b96527a4b487a8a0f41ec8b87125e11f11e1348ba065344952d2ce22e5984951f5d42f8732ec22caf1172b49f839a6e26ca385781cc99a4a584be9732a2534a597617651ca894d5d44d84d2ce50d0711739c42c6051709a26c11e8b9674b45793726aa280a641c9f8af2749ba6a5747383d28e116558fa3bc45c1762fd3516e56c998b322c5689b2c26149785150b4dd0f08b9662ee859371de1f55510b0858a645d2d3dc116189572c2544a69813cc1163dc8786245c9794b27e4dc495572a225c4d8af06d4b43e91f4645512508f90f2ec7b89a89726c2ecab1de41c25ce70bb464578aa378aa88386a538489030a593f05319c9993e21c79892a8e26c5b8af07125c9d11f174568398af1bc24a8caba29c1e95538c0de1f44cc6d14e534979510894649b90d2bcc5)
(k 9 31 0x3cc1547982a90d2161fc8187b17624439d3d48c46471a5a08b154971174bd4523e10b22e5948f9373dc48cab13d40c224c182ec9114c6bc5d1651c408a4e8ab1f4f30ab206ab8798af2064f49790725c42c8b10b12e55d2d0bb2ae4dc738f328e3dcaa81159d464e30799763da4a1e604f45c3da8a59445d570739654f50327e2060e68b87b4dc4585d8de2ae8794d1251ee9695d2a238ce5013a9293f26e4f4969231c4274e70f68b9811c60922e8339120e71e638cbb0c43cc0c5171f439c7f2a20f44f4e529441c7b94723255440d1f14545c1e95124612e8694d1062ba1c65ba7e0faa1840c811ce728395254bc3cc928b310238d3d3140914f433a2e47c2d87b09b41c9f94d21a11a9190b1c64645b8b30e522c968a314a538c199d25e48c2a8e50738f32bc4929a494d890b09a1ce41d814cc43c2fd2f0a295e9191f2667781e639d190aa3bc9f8bb046a322745d89148cb89615149790723e31414a0fa62831464d88a295623277852a0e4fd652aa39cbb20e176579650915742447f1b122cab9c11575c4128b293a083862d88e625c0ba9991723e22c228a50fa314aba06724b0873b3a9282ea5d8f34944e8921234cc4e9473942694d05294e4648f95518a4948b9654f415d14a188c51229e886aca47c7b87d206cc81e6728622943888d0fa544a68f72ca13483ad26040a72f25b4868ba4649e9512e22aaca89d29a1bc3e8ad39c45ca50a32dc458ab1031165fa5a27a0912fd2509a6049192d20e859921ce2ec8185fa4a42c25c8592338d35)))
(br 105
(br 129
(k 8 28 0x32a9e89785f8a72d69ea4615e628bcace25c4bd1b10f1654dd5d16626a678e312d236a189aac227a43d0515d4645ac558a517655ca591b2864dc538f313748c21c67a16464b098149448c4c9252162c2878f32324dc43a56041a5ab3afe52a6e2344088328e0e68383f88e4642bd232ca0d6d88b38b229c41c3b06b22448d6108931443a7a26e5850b13713d5fc9790732a294468350b27044916760459c8c99e0bb2ce2845285918a9e90b2c6928204cf2cc5acd08cf1255c4bb96338246cc096150c14a978af2c25946794741517)
(br 87
(k 8 30 0x1171171cc3b97f2e656c6793f3cc45d050cf46c45cef1050e6c0879a1a2a8e52ca3bcb992d2b64dc678e32664149a94707326c64c4b12b3029181f56f2ac8c892a36435070999e6d284150718145c8304905511b4acaa8cf1c6b48890d63bc6282a867266664728a118a38862a3241446824a1a4b83b86d22e1329e87d43c22445c868aba4a2492f2564a4508712e24644ac7790f20a464b284726a56d690891bc494e32ec1b4388718338621cc8d18a5f4a68a6a324d41f5050594cc1b4892ca434918e557446c4ad0f1de61c29d292665bc1a899a1a25e5d91954422e3688d2ba4d4928590530d48695114e264544e50fa4884cc539231265841284d2520ba628a32244ac990c5574314a106f1f438c2ea5a1128c88686a1544cd050552443d)
(br 73
(k 9 32 0x4e8ae9c683a1ec096f27e4bc3f92518a399c910e3bca388312925c1282fd2527e116878ef5a425c43c731de5080e24e85fa4a1fd692ec1cc5d8de30245c1de1f58128e6648784b154154bb06e20c6283207b8bf24a4fc8b18a62c418ef5ccae9176c441c4a49ea2eb2822d6924a48cab99916e42c87981031224e502a8323946048b0fa99886839a465547b919266a888b8f71ca0d41dcbf0bb3bc3e8a310e5449102516e43c9b89b0de21c7b8bf232414268728b291b2a22291924a6042886f0731f455d0f1224e8a12ba31499006c4b8811744495d394468a50fa5388786712b12b20eb49333022ba8789b1c60f3574ef17eb982aa2e0a21bc838972641f4b4aca0fa4185cc552ec5759909d3945748b9191320080c45d29c2ba2744b83710628d73083264cc9172ca3945388106421e72aa22782ba8792b296518878e621c378831371fc465171192641731f47354415c4c8ef1ca20c2f94b0feab89725219c2045e4730be1fc5d04baa2388bb0a89321fc458812526c4ca84d20a9e80107d1465442e8991063945d9120fa434a11052441fca50f412b20e5b9ca1344599513a17e20e8b90f0de50c5518325e4cd51041ce5174bb90d32a4b8494bf2ec4382aa6a0aa21e3e8a312216433883132544f71175940fa4e8e52952d)
(k 9 30 0x772dce529651c488bb2a638c958a8aaa20ce082aae25b49e9b123216e9284b84a43426416ec99a52de6044d8f72461acb695309724a5d95121a3b8b789712425ca309a22445c4c9222e82a8911f44d40628da948816042357123220ab082504ca564d4ae8f7246465990620aa5e47292226a4a48590f1ee4b49e9192465bc48aa22a2695630911f4770b620e08a5b85b20a234798ab1072ec1dcbf03e8249323b86f102414a71712447355c24a22e5d8aa5442c85d89bb025455710625a4884506a2467284a51726e1f4f314620a1147b92325e1bca390f1223949907ba9625d3327460440813aa685d1dc5504a0e52644b83e90222c4ead212425d511792a29a89e09a0e22a87a08c9050925440acc51dc2d83bac6ab83ba8e13c114bb1375749a89107a4cc1a8839170bba2e3b92b2a25844e8a8a6a4a4799052ba72aca0e62eca501648d0451b4559472a2ab93514e5743e89110213c1e8a50b713a52c928a721e1cc4095d166294e506a3144b90e0fa2943dc2dd0f12e14a5e43d10e0aa7786d2fac085284a16e1a9a12c21169a89aaba2e24a4a718120e6285290f6c40aab489198a9e8990b712b2c657ca5ad221ce087f342584ab895b023029189197611a5291b28e9284c8af8992ca1441a94d1568383d2462042a95d26614e4588714a2743891727a7281cc1ca9696545c45b262643e933392694c08c0a6a5744f43115d38c6a4ef1eecc8528c5434a1))))
(br 103
(k 8 28 0x2ec71a4a4789d27e46c2ecc913251c4895121e0968ca0624a3e8929ee23645d0d29a1ee948839031c6244a69531de43ca193310345d810f328eb281b96527e23c4084b0d42324ea6e2069a88b84ea6682823c4d903122929052ba24a4f93521e102244b193f25e4a49b88f45c2864d92e16546c6b040c81234ab0731f41748796613526e414ae93346c418de13e7184e932738a708ba8622e46c4950d20a464bf83ea0e29c779371293cc718ee28e4953322c45c4948d8839768687d15640c2a88da6a1ac9484a4474f41ace313d0f31c6b3a3214725e5544f9c68288789f2de9b95e06f11e45ca38c916e176b39252aa2ac3589b9661764484e8449762ac6d1430bb25c810b31f45513229c43c8195e29a4cc928a72e220ce3085a0e21ea1a6a5952d071883a063cc3795e23c53861132204c5)
(br 95
(br 87
(k 8 28 0x8d8ef2ec22e9e83d9834949790f21a7990707d39c3cc59092a324f49784ca0a7183b9171de4d49192207159caa8891221ec9286b1562647196f21a9580453cc359571c43d92d20e245170a64dc5593524643c8295d3943cc5d96d11243c4891b26a1f4958718ee81827aa213648c3987d20638c4c9162061748683185927a21cf30d64d418c9b0913943d88b0e65382087f234318c90b64dc8c86a0a64e8311121449485d88e1643993510e22e164838de14e7189a89b40c358338fa2461bc3e95613a0d64d86492e4d471079a2e3d83d88721a40c719160f31c6228972646d)
(k 9 38 0x9103595527e4dc8da2e51cad9231252064890f2a2126948919364d4829ca4b4244494f738c83848a161264c8718de22e7388d0fa1e624645c358819067382342295139c9492f46c45c5308da2e24a8190d11eab9350e711e41cb289b2dc40c71a5a1c6378358e71252524f57921a45c839350e326a8192d2641e68ba1e0e340c86a1611e2064c87312211b4dcba8912b620c46c43a56154b7843a324bc918b9a4a05745cad9511cc48c8d87d22e8187b92f206859e61373cd0f04b10e838308de04f45c9b0f30b642c9689f2464bc399c64980e27b907062324c08912ca1ac93057ce35ac4ca5a2168189b16e4344790f22e4593a13225c1f4e71fc24cef07b2ac4f436aba08ba4a46557036a364e86b15624c4894d2c64b45289f07146517129164339ce24aaf891ade2ce5548ba8e126b9951095a5a1eca388911eb28a189a25648c448970fe61c3387b122544b196f2e623caba7a1ce2355d0b61e61432ce7396349433951256818ab92313d40caa86f2e64ac45c73a363b90504ad251e67b9512de464b996529a86935081a367182e87111e19c3d8891225bca39731c61bc919052365452f047a5a4d44387b2be4f49784d14340d0b09d1ee25a95a1e286164448670f623c86a0e2aa23c9283512b41c8293d21a0e2858ab9120e2298910924d43d87b8ce40c8b117126434ae93525e2c68d8e33bcbb0a695127a38c9592208e4b8b70f62649a90514a4343f8ef11a1f4a7))
(k 9 25 0x389de529262bc2d9762dc9b855c9589195e7788326e244f303bd3324c2489121643c9b06d3943bc55025e22899af24991715e4e8711025750511b21a9a84d87795e20c9b93e15e538174b726e42ca30f71ca1e63dc932cc1de958b721a5084382cc5545d2d0bb15e3bc2565d8aa4340871c4bb1794344794a0aa4f85794e4dc1e6959ca15e4dc9d1192dc2325389110e534a190d0aa4bca30f708cb0a555330bb5c4918a72f24349ea5a27a43c4f8812c64b4b793727e2445391b232154ae9361669a9ce1e60fe9196327e4dc5189593746c9987394e236b98b30b09ce245191474b42ec9596927a4649b95e42d251332ba5d4b58592f22848d94312d26692873a5622ca5896a5e4d48290b40c39c7791b25e1ec5790d2d2284969350fe40c20c912ba27c5292514e50c598fa057a2e414ef10623c4d90b2864b4498a7266494818b32ac0f324c879461ce46c8da4a4647d20e3dc20e7192e1ecaf10e2ca8c9252bc248e527a4348794357441c8f0a326c22479a2e0818a31c64190d1b43d88f10e534a11250e328c6110b20420e3dc8692321e518e71e64c8594e70319261bcaf19248cab040c5d15e1245b8f339ca710716e12b38c9e95e29c8b90f1022848b038c8693339c971465988d83889316e264e72fa534a587b11615e558b31fc2468685b89e45c738e31663dca58810c27783bca3294c5))))))
(br 86
(k 0 0 0x0)
(br 162
(br 82
(br 101
(br 139
(br 105
(k 8 24 0x9291b604b29532fe414ac85da7a3368382bc9197652c9690526e5943ea5603c90252ca1ad24dc9297917e2bda11530de8c84393730227a3c96920e53c5789ea564948cac21169c881ae243a7a578bf2f226eb0905079464c094b0de494b88bb2524ac2f8b32a646c21d070bf3dc5713d24a4885644f2e2584bc85d9222669c85da16868a792502f42c7b853a322522ec8da0e4dc2a6b7a561e69f88192b216878488832343cc2553d0fa434af12921a12a9e9030d646c469372fc73)
(k 9 26 0x3988f4cc204aeade11e60c739361262b8a795d56c4cd0508117c9481e50f42c4f44fb461e6a38798d609f4cd0710b27e17c8394725627c2cd4f2dc2dd1b08f2525f845851d4f23c4b5750f24fc929070d62fc2fc730735c48da061525bc434370731e62a88f2b6152a3886a462729e8cf89e1474348ca0e11a464b484795265cb395f12343c3996b5741cd051231ac1cd370a92a643cb4a360fa0730f61e8910fa1c49285391a20c3b8bf23c3c86f20e46d0308c9e64f89f112c19192d648c3b9572b601ea7a2fd030ee4789ca9e2069288d1375bc6849bb8226e53c878bf604b0847ae24a440c7310354c8692b15caf0b71032bc2bc2bd0d29e21a4d8b32861587389215e3587382b41c21e5b8e60e641d5f1b11031bc870870e721e379261220f44388907746c3887b89b0ac3588695e16c4ac55152124bf0810731244d85f8c21362a8b390d1dc2fc8696f21c39c798d62a453c670590d650c8b06b17eaf84b4bf21a83886891a0e40caf12b2cc4517504590219c2b0ba2445783ba1a0921b88708b15c9f08d8733dca393d1061ee4e4371662864f8a99ce27a9184fabe16e998570d617e8384195e1192050365cbb0b79ee0e646d071222ec2844596f2dce097905f14e40c799662363594310716e9e883afe1061e67b95e20620ea796f4dc6844a8924fc40c9f12b10b53c2f8a72064b49f8f70f22a448820ab24083b8f71e617ca193d23cd9))
(br 146
(k 8 24 0x1371371e62e2959ee27c38d2309f55ca785c5474fc4fc578a332a2a43dd5f0bf4ac6996919239d1b14f0e746d530f70b70f72bcc98d31521265da3694817650d4f31e4ac3e8959475bc57ca317e7b84891e28e0b25b9a60e65389f1523250b13f2468189185521ce30a32043984f4af33a9489594729c28e959ee24654cc792b2f21cc4b2064cca58af96315210e5da3610651c9c8bb53c2dc435232fc9f840c518d948ca594f16e1cc5483b9764fc1912b06f2065786705790e418438be52c5485b85b8be29c54abe4fc5f8a38bb14e1cc8194b27e25252c9e8570e6958c62282c8b790e12c4193329622c1cd4f1762a49f9262c64e45ba6e17651c51c5f2561cc5f8a942c55cdb0bb39c2521c6b8ac610ea58a72064dc9990b27d07)
(k 9 29 0x838bb26a21a9594b27a50ca987d20a2fc1764fc5791623ca3a4628c2ec9c92b0a7464d316b36c414b5a061431cc9186120616148c5490328629c5793925645a1e2462dc7990e0d348c9c90d27e20a3649a93f22c5494b0e32ec5185395e21e7b85d90d0f21f49b93f1462bcb78a90e29685490720a50c7b94b2de8c857af216e4388f17ec387985494b16b4fd190a727a21cc18d311e2fc7993f14636ca594727291967286948bc90346c0ce27c20caf1a61cd0728612915e50c8c9371228d9ee20e29cdb12d40c4a53f0f73cc41d352722a22049589e9a640c3248f15f50c60d3712946c1ccf71233cc1bc611392444a51943c284a195324640c21c50a0e59c598f32ec15e91857a0a38cb39530af51cb893910f4a49e869a8621e7b8bb2fd4f04dc792a6205b12b2594a39391434f45850d1235c44884352323611a8c9610822042494e17628c164b717e3089b8a625227a918de2e23e8d930226e27c9c9291767185d8b8a1e818a3b4220a9aaba21e14b3cc9a93d23641c8b1352ec9c8a309eaba438a7a0a20a378a78f327e958a739c73a0a27c41cbb30a594488c92964d49f98325a2327b92b272176414478911462a44994726e6844150743c25a8dae2564464db286232af93d0578829372dc4889f18a838b311e4fc6d8e748c26e479812e2544a995f11953c9c85bab64f4b387b28634c3e93f14e4a47b8d915e4acf3022c9b9e68c8f71665ecb393f2e246c9a93d25641d6103f1193cc9197940c34e59c959e63629b93920e4d50d4cc2568792d2de40c4d8e328e48c3b90d10e27c5f84a4d315d4f48688728e40c4892d1e4a186112b41c478818c946c43c9b9460538e6256948bf28e4ccd30f250c4791b09128cf70631614ac2dd2d23636294899a0e5483dd292ed0b)))
(br 105
(br 93
(k 8 22 0x43c14c59092379050c624c8906f0fc7281bcaf2441146b08926c46d0309b274244b311b25440c810b3083494d90af126206488d916eae85b90d28424c25ca10ef364798b722c3bc4e9072ba42c4950321e3dc1bc930af394508e20d62d260492853284065072364e412ec09252868185b89f2743dc8392213d40cbf04d8aa284037164bf2742543d1221ec459260a14a4ef07786f0ae16c498870e61ec958450a64e827435ad240c8386f1541e8912bc4cc8584492652c918a14341ac818ef25253c1ac41d2b24606b2bd256044d90d08e50c598920e620c1ac4195e27c4b8b70ae20e584810ef0fe42cb336517)
(br 95
(k 9 29 0x8183185309e18a818b313e928799220f44944945d2360ba8390521e3dc730af21a24c970af0b595e24c6b0932563c96521e3ccc083d13a3588a09e4d89f06215e0fe9e84613713a9e86a12640c6f083a522384d9662360929492b3145ac26e46d6540c4f94314c20e4e4af136a390d09b3dc40d0b45c12227c2b86f45c45c870574dc878379ee1052ba46d170a621c3716c14745c3991b20a5448390b24a3888704e49d0e646c4385724a3bc710930ae38c8b8718622e8b31e4c0838aba12a3f838a5a10b1c45785b0fe1cc0c881aa26041893525a2284107a3e84b82c8e61f4b288da8e3dc495292162a286848a5a3384353911b40c858579c626c4f88710d24c5e4a390b1c648840c448ceae822e2c8f21fc4345325c24c8d8af13627c1485b1cc21c42c5d3142bc5450318a0d49c90d1c62348289307e21c9501a8f20f22b8fa5381cc7d1ee41c8790b0fe3944883985b21e46c7b89b09e1f49690b45ca58971ec254b7)
(k 9 29 0x408971163182e23c88b0550bca12cc718399360a145d070970f21c64fa520a740c07a3191b1b60fc2a88b2cc228fe08145c1b8b312438c42cb31bc52c4f83991716c27d0313a96853a1640c978db0fa5095710b4a42b8538b345c19d2d0de1424f84911238d5f0999192cc27cf71c612e838f60c645c2085f13641c4a85521a0964b87f1c62249309289f07d19c22c552847186f13622e818930921145390e0c542c3789b03d96312e3944190728e46c9690b45d031171661244e89110629c8727e36c7193714c10e838818572cc2284f8fa38c4e8719ee13e2849b1ca3884f91941440c24c4094e7981cd170f614c858e52a60b29e89b1c646cd90409ee5185390d23625c4495f1032a68b8248de0ce438a31e621a45c8306f14e2d84e5071ec20c5393320657c79ab61251cc8b9370ae1245512b38c1247193e578539051ee0fa92820a362bc4484a94b41c29683af20ae2549721e085a2e22494853a561f4810a746c928af28415e4e8a14e420d19057a0e43c7b8a72163cd0d07b1073644352b12b46c364a312525c9491907d42c284a70af564e302e95e0d946c7d2164342f24a8921422a8999022564490f03d464458578e316c53a5a1064a4b893905910b45cb387d41c4f8632324148691b1e60fa879511ee1127187187e22e19cab8f313e42c8786e07d2848b96615e20c6f11624a1068b9232364bcbc88b9ca3cc9b8394a11ac27c8b09ba16599b215e2cc8b88b1e6ae81e441d0f1ee1fca11e655cbc8e31124348c94e3996e14b45c928aea364ac83813c5726ab790d1c60a724c9710d15e46ca58970ac25c49024a524343894b26ab289d12209f45cd920a464ef)))
(br 95
(br 139
(k 8 25 0x13a0774951b26e26c628af0924344787b93a4144b8531de08c24873a364349697612e818164f321a3149b88da0657846c5d2444b45789723c371292320913cd2501b92e96896a1a1e6ae93711b39c46cb30e74145b05d9291a33dc9b95b1de1ba9621a3152b0031ee5b84d8f61de40c3183890e2dc3d88f0b70464b84b8912061043992615c0bb2753d39c1749c91924a3bc448910f21f49790f2524dc3d86311e57840cf32a4868c51ac4ac4384b92617c57a8e0c61ee9690d1265849492b42c1767b83b8e61e42753d0933942ecef27e21a4b84ba5a4dc275030f727a4187b8ae0e64d89e9523141bd470f342c9f09e8a197656ce725a4fc8289728e4a417673a3642d07)
(k 9 30 0x12f2bc9695b27a4644f94327e4ac25e57a4609195e778918b713e4bc96a7e4f4a1a52236598378af1767b87b8969b62d80c6579b655c9e9431ee2ae59a1e26c18d0b20e1923944b89117627c495072364ac8590f0de1c5030af0e65dcc5963091574a78f739c2ec4492b15260436c8193a5842a24949f9294b44bd031c63dc7d14e11b244e51230ef2369295707bb123b8a705911e4b837039a1a9793927a2ee818ab8a70f687886976578a98a70b629e9b8531ca1847b94b1224e451c949430d64b903176b2818a3c8e327a4644185b08d1643883e91e5793720624a4886111b3942bcbb574464928610d626c3f95d12a1c6548e508d2ec2bc9108d95e5385d93e738929811ee2ec9f90f256544b09292ba29d0b3cc3e8833dc1f51b0be3bc35835a061cc2a86f0f241c4b82983e91e0f44a8fe0fab58412ba24a5d85da56224274544b893721e38c9c90b206a795d12e41c2a8e212e1e44487d0e22ba8c83e92526e43483aae40c8787e0a64885d8f60fa21a24646c8193738c7912b2745d89505d24a6d8494db23c3cc550f6244af0318f31924e49b90f0e641c07d0d12257861216538949ca498564a90e64e43790328652c4d92b13a152152579030e64f48c8e70a926c3cc7f27252c4fa9e2cc40d0b0e72ec488970bb0e24648593709125c58db92ae5842ed8110315e8d873a7e15277a4a0ee40c8593d2561cc4889717624d0f12914e7290721c14e38c8c94727a7989baba1bc3ccf711950c29c6b08f1c63d856ce33bc40d0f14f2cc83854a1626c3cc46ce31364f48584ea061fc7789114e5743d90712e498ae9ce2ed05))
(br 100
(k 9 34 0x1e61363b84348c9ee418a711e4f49293f116549170ee1844b96f2b6604a88f728624ca592f2ae10d464929764d422e5d93608f45cd902795e25ca70bb4ac9e9053bc0c219c3d9431261fc9e9251361bcbb1cc1b23ccef22e4b4509390f33dc5387312e9b82b8bb15e4b44990527e43c248970e623c6b0779764f87b9461b20e61ac4594f18326c77835a1a07ec48f31225d88692e16146caf0af10d3cc498711669584bd170de1fc4b8ef15eb78598af28c53c599252ae50c8b93309b5bca591e1461f44589b0918e25d93e2323cc8d859a2e9b8728d910d2bc1e4730d91f43bd0f0ae23c498a1232116434b329ce703eade2ec308a327412e27cbb1b2494538a142c18a29e9998939ca59390b348c1e43893e26e5795328e4ac4e4999514bc2569688ba4a26ca1a3627250853a7e42c28d3520a1662850f112818c48878538c19264e50d28626c2bc779234acac8c64bcab88d8398532bc2bd572e616c4348b28679846cef494284af85083e8b2869511364952d12d12f46ce70a79164bd3d06340c22c1de548fa1544f8970551dc2cc5d8c20fa53854a4a4b4564e74643dc5389342cdb)
(k 9 33 0x950309ee57c770611ec2bcd91461c41467b91214c2bd331333cc3f8112458731224341b9b62543893e1e620ce713612926639c92a364f4494869350ce838459ee28c3652f05e1ec1649d12913a958713bc21a45a1e25e3bc6f01f4f31251291ac9c95b2064dc5cc839191e63185b38c3d95e1fc8585193336c232579ee1ce2bd0f0af1e636c9b8548fa0ce3cd6f0a939c878a13bc1253bcaf12a4e44091921e42c6d8f71ce4b839c549e64f4a59030c64a4838799de43c4a43bca31ce6d8812160ce4b9161b6308509072524d98a20e11b27243caf14662838cc51e639d2b08a2742bd3712526a48c8c8af3bc284ab8af2f24948389b0a646459ce711e2749b87d36c15e249371464943e84513a2a50d12542cb70e7039c790c228485957494c503e8530922dc968450de464af38c8790321c21a1ec9e8672725782bc6336c8785d88d937272394468610af1dce32dc60477a5226c858478e324626c3bd372163dc9313740c21ce703e8550c224a739190e24e424d3309227c7b93d21e15e478db102629431361469b90b206798d957446c91a0a04ac7339c1bca7a4646c205030ef494968b72ec12546cbb05e25a958630bb24c2d8872462989592e38294841cbb2561e44487d0ae16c4193e1ec3890d0bb1832b24bc9691927a1ccd19292bcf31ee6c44e85b91e15e9b90b1368b810e9591720e15c3784b26e16c3595e3bc3089b2162dc948db29c48c958631261f49c94b19c9b87912217c4d8870e21fc8187b45c7282c25d9024e43e92b1464dcf313a38c38c6289b46c47862a3218a8688ba0a42c18a19ce713e28c498a11224b47289d43c0739763bc3f89f494999b6364f714e2dcb3)))))
(br 62
(br 129
(k 7 27 0x4488d29a584838c52e26593f32a54ca787345c4e86997e3067389196728e958545672e24ad1b14726a9794721e23c518732a620cb699658cd89710cb46cb49511222749f89325e34d050bf25e7183247188d256ad92f1374cd2506293921ead9513cc13ea78a7a4639c559331c63ccdb0a717124a838e311b5cccd9471e64e42750f26a57c6d90533c154564b2879ace628350bf38c38d250e34cc2fd050a728e32e6487933d19)
(br 57
(k 9 28 0x32c265071ee26c1794f12639c5584197e3cc8d89b0f65f92526e2acad91711922e4d4498514a438d071174cc415390658c67b8798cb43c46c659b21b24589290f36c38cd30478f220e3cca926e1548c84f2dc8d12b27c1ee154434f31ce4948d232414559922724648798a17e2dc538318959e66584ea5256432c91a4a2569f879a5e27e43c7baa21ee8c82750f24a46c8ba6e05b2fcb794d26e4e49a8db0d61444c8b738c4f87990f34c3cc6990d3643cc8793925e628798d34140ce658e341c770db12525a799590bf07b4a51912648c4bd510c9434494d30959e66c83b89317e7b82361ecbf3dc738f3123314ab04e5172d67b9792ba57c9292927e22e999731a63143599603897e958cb4141fc364d327e4cc20a658bf2c64fc97aaa314919191ce3dc87a0ea98a68cb2b24fc9a84514e4bc9190d1b618a8789d20a39c6c9460d356c87869919236a788690f32c3dc87a6e4e443c4d9194144cc8da2e1e67389291715655c9491926e1a68da0e20a4bc8c9c610543c4e48ba0e38c418db19c38c43cf327ccf)
(br 84
(k 9 32 0x28e48c3ba2e39c3587b25e1e68288b1b643c36c6291b3bc9a88791715639d1909b0f62344188b0760f345d2515617e8c92f08791b2fcc289d232958418d627d290ab10f36d3711b1234acd096125a4dc6d8910871253bc73a324e44dc9c9254bcac88da6a0e44f9c610e18c798c91165bc5596526e1ec8795b136868478ab18a13e71a0e1e6314275051ce4d4949171c64bc838ab25a4353311b26e3428689f25e5648391736423c4596e1071e61d81e62ea4a2549b90708a0f4438978ce0ba4f90526a0e45b9c6236358719b60929e68692d25246426d0f26e5bc4f86b15c26c648771324e87990f26a1e68685f20e3d8ab18345ccf2aa8285d1925849a96325a4fc9b95f11655c539651b251c6790d2ba4949494f1170de4b4b99250b657c2e93f28e0ec648cf29e4dcb1ace2dc5f8175071162246789293e2449589bace2fc799c61e633d8309503b46d0f086a2e2ac8d93520a4dc4dce315c45c8f15319e2529292336ccb)
(k 9 32 0x928d32d63dc4e8992ce4d4ae92f29e4ac648f30f313a6a434cab11e8b8a112b43c0e2228951128681963cca7a7210d114a6a2e6558119e117605791b64bc12b45c79a7211286b4222e6289b9070cf45c77a0a4b421e9c91719e9482ba2fd231ce3bd7f1b63147b92b32a28c6792d0c54bce305350d1ee51caa9a10e21644504a0d45fd351b619e8298918a32448a362560f3435331c648c629a912b3bcc0895ade654828a7af236caa86792946c96ae222e32caead21e9c1041d0519257d390e320e32cf71ce654bc89ca2e53c7989d03d4349f8db033a6e8d89c92b22e4353310d49467ac254415c4cc678f72523241297125e8d8831b24680c51b2522aab495911b5c5c529a5944bd3512332c34d3957438c69a0e1a64a82fc659e64bc838db1ce254698e326aa7836c7b9370ae8d93520e23c649de22e9592d079067867574419371612fc2fd230795944e4d3114128418a39c5494d91390dac092d0b74ac4f8590b08f23647b98125a4ac1a91b32422e1e92a272489354344e42e9652561c68398a1c63363cd5d2525a4518cf0c946d052a219645c494f312f0659e68b95f0f738c919370cf41c08a649de1b64c8ad9ce8687390712b4fc9693729a21a6997e0ae4ad350cb22e2a88b93731445d2904f9c658c9783b1463246988f4156f0cf0cf256798c925222eb28db0a98a310622a4621a5e4518cf2524cd3514f4148d93a278b483d20a1ec6d86793e17e0cf2de7b93f1de41c5bc649ce2dc2fcd31956744f05f891574678c941421eaead24b5b103389f19227ac220aa886992a13311b126caaba324e092305a1c6d085d2a22acc504db6212319e18891574878c9382594d08db12a4b5a516f27e324a888ba565945452d05f89e949610ad19))))
(br 42
(br 139
(k 9 32 0x8c93925215c15cc90b71b4e281527aa38c92b2364c08bb16e2fc6790725a25a8d8ef2723dc958479e64a423c631742069b8954141c4818f324c414ab08f10f15c958d916e2ec948ab1ee3bd230f318a46c949255741e61651b12e40c9483b9424682e84a8711ac36873937314248358f2236468658e72842c8de07b19248c3196b2a64fcab9964a45b9631263dc7393308193d122659e625c18a54c4695515cd30bf3bc246818d32aa58c3f8cf26611e798e71de5d894a0e0649471ee58cbb494778972665349f834c9999f246284499769485da0a4bc3bd3714718a81a3613733c40c648f71e6658699760d65f8e71de5586e19219c3887b11e33c9d08b13623c19c26cc932c19645a0e1925b89315611e7988199e34c730a117640c248c90c912e57c918bf3dc164f30f32744ad4d0ab39c2fc2e9371262dc8d8e723c08d2fd55112324a68713bc2accf0b719648c4d88f11b33c818c91262fc778d614d23cc514d256362478c54641b24791b0353247b8ab08d32c0eccf0cf2063584798a464a689d58441caa85d9074ac649592ae17e9799b1de57cae867a061b75553d02da7a998628c939c4f53701f85a9686288f4644dc4652d5359511b11b41c3dc73232274498359de23c73a0a2983584a85d2061accb0f21b44e8478bb12b34c5755b0cb58434d052fc51d8104f1a632d250f31a69981e833899a1e1bcb08932c63950313a9b83cccb2565b8c91b233c26c1acbf11e738234118870da2ac4b93913a24cb192b1b233d253dc55c7383597e17e6c9de12d2542e87112639c1189b11b33c32cab1230ba6c89d11e2343c83141c45)
(br 69
(k 8 24 0x1252fc2ed2326a57ca394f2fc659ee15c41ca38f738c3dc92a524fc6485d99e0590e69187b1763249596b19e818559b63cc494948db1e61b4ef0e720e48c7b8ef0733cc4dccf2522ac3cc8f05e523544bb46441c1ce838c940c678491564a4aa8b71e623c5090525c31439c1b51948c464f3252ae82dc7386f13e24c2b8870ee28c798cf13641d3d0cb1ce40d2b1293bc56c81a6e2068c8464cb17e4acae8930ae28c4b8658f2324678f620e4dc9c92b2450f0a128e4d49b85f90f0ab41c81a4616432d2919e4648d07106b0951444883797916424d251565d8838968bf1ad030bf12a4b82c86b5741ac7906b20628c7b9231de36c5f84b1e62ac3d89319653cae9121072ec8188390f2fc7795d23c324cd8cb28424a958959261de7992921e284c501565faaa24cbb0e64d40eca12524644b9032351b)
(k 9 26 0x20a1cc8d9852c220e8c8e71ee2322c88cab22325d4c511936c46d8326a4bc36c7b98320a1ad290cb1764e4a10cf1234153d10740c3148f0aaae24e481a561573bc6c95b25232c5b8cf0e353c9b85d8bf3dc46d2b464679c10e21e4ba9611ce4fcb885d9b61ce958ef05d48d4708f4f49c89594f26e8188c8c51de5542eab210e978a10730d8a5e9492d1222fc498ba92946c4a52312356421c8f0cf4dc272388cb19e2ec3d9568389c9812d20c45b8d908d8e2364c08770465f8cb13923c46c838f21642fc818e52aa4e42092b0b22dc46cbb20e324698cf23445023c5311a5f8a119259c6793a9290f0e311936c9485ba3639c6788198a2565d82850f2564bd3d10f10541c9491913a9188784115617c8d93907a25c2c89524432c838971b66984a45588709e59d0723204d3147911a09eaa82c8e610e1ac2c93a0ab32c6d8e72842fc4d87113a1cc818972522841646b46c11c4d86b115251230cb1ee4bc2990310e33c9e8e62065f891a0e09b41d25122179414929c612a1965092d46c32c8d89b17655440c7f0f6388314950e21dc8788d97e2c8398c5464584468970971c4491670c928418cbf0f643c9d53c6f)))
(br 72
(k 9 30 0x8b835221d0738c5597d071ab28c85f835a3232c4d494879350678f315645ca995d362684269954951b0f321e2062fc6b15c438bb1963cc554ab09986aca85596310e838359c60bab38510cb1643cc47494081a36538d308e48c4ba6e59c5593329e9a817e26a6e41c918e308e968719171568caf222e43c9e8310a226e2692b26a574838ab22438c4912507b1b619c9a97e4e4494bb13d3243c80691218c8c91e21e1075e467a361e86841b5355e457d81043af2a88b9ae210e1e89aa7226aca8490f25748c94d43427c2b86585d9b63196712329c43844956176798558ce21a2ec979a61b61334349eaf211c1bd671a6a782e82e9964f455a2e0ba2881d8db1e621c3f93510d15c3b88b8671243cc471565f88b91b21a544738f71c61966d8d911734c4b87997614595046d6d06a54c9aad634c418ab30e4e42892f22e14e338f326653ccf11b21a32c34d171de26e9e88715601532d9525641c9caaa22e53c0ba8799622e5f91e4a89904c8d60f66799d06b06a575550920de5d88f4145dc495030b24d46d9330592ec0885fa3217e4a9051b20a66985fa7233c4c93a20e3cca783b07243c548838549964185f15533c434a70773242ce2ed2527e4bcd8818ae229c3dd172a243c9597e26e9c85d86d1255749b1170443bc8b8cf1e622eb89670ba12428877a0e43c8d951104818239ca4f4555050354648d)
(br 32
(br 98
(k 8 29 0x25c5c4b48c91ca43c8791b21a6844d09234c2787292e32d9527a38824a268e29c8be9461445f49b11b54406f46481aa24e4891510d410d0f4249472b2094919032723886d254464a894e01bc89675511640a94a4acb826a4ae9032720928de22c6d2240b50d22e325810369560941f8570c645c5387f0b228c1a83d05a18820eb7afa45c4393707a43c868152c24e41b55d27a144a119553433a3885202d9120b68b819c894dc2c88692a1e67284487a3428789c9925358106d5c49e8c28a91c443d6911b22e494a12a219207a4a90327a1ec508711ca14841d711348c88b8622e81264a5952b228cb48e22243253d2061521a923054a7a544449291742d29e99d5743321e8cc8da4a4ae9512d28c8a88b2116224a109712622c5188729c3163697f2e659c2c9334e565)
(br 70
(k 8 27 0x4346852b6745389924645c068574e44945d1610cb1232ed390e749454ccf1ee51c584e314746c81b021963884a8254890951b438892b3aaa88699e32c4901a96128e33c83aaab491927a4a4095434548f71de5348190f6048393d2524e438ae221a1e61e6ab8b71de4dc838434cb4ac3d9290cb43c538399a64646d0c41814e4b08ef14e494452064f4584570351248c99206d21a0c5812722c8548cb0ba2643d87100a464b893913436c46c8b92a5080549554428425699a1a1322c9030cb545350a127a0356049b8a15545544913233cce8891391c48c84d41432443d0317641c558e320a33ce5)
(k 9 35 0x26c38a4a4f42b88d8c0825c13d070b6152419391146d1690b40a85486a9288daa24d41c6229231465742a43f0ae24c43916156188d905d1245743d1ac17105d2a52541c2ac8b06224c1e85726a238494838e725e4cc658c0ace0346c83102a5746b09253c1ea521830ae3584707a1241b4730cf3943da1e0451a632c5187b1260c48da4a22c8784a1168c826c8b15253cc09554142240ec6b1961122485729c11443c11c87aaa4644587b14624c4b8da1c48d8448d637836859432c32c731522dc3b8cf139224450930d46d07115c188c087a364248d6054128548369291c4e545c0c924c068d319e59c7114608b1149b23224a4483507a0946c8a230253c838e33825849a8671364b4699512ca21c188a994730e6a46490f2de4fc9b92f24a45c9c83133c658bf114ca84915226a1c4351350146d1b2464b881507a8681141fc9b33c458bf2324c8369251644f4ca86555515508a8b8b22464dc8188e08e38ccf05221e45caa87327a3646793207a8c8734890492c20921493917429e67aa209451ca914d1bcce899a6a2b21bc2c971059605950a92645641c5471a648c37935106164d90a9a8e091ac22e97153ca897e19e22a1a00d174338cf0524644c89b88e5388682ec6da1a534ac90f27240c799192464a42dd174cc0882e8564144a57d038a1a22871ad62249e88b94e2d2a79964a8ca84acab26e1569299507b0de29c6589511639869a5243446ce31b4494511b20da4945d132508114711b617e458cb0ee21c6c8491520e2498508de18133c6987b0ce2fc6584907a3948906b29c0a85f8a10e22a42506b2644d)))
(br 2
(br 54
(br 34
(k 7 18 0x21a2063c8510cf0e32464ccb72561126485109a3585d88e0188870d4448494944586f2fc124a88791465a4a78bf2e21bc8683534c0330d325c890ce3590d264468cf1520fc5191b192b084902221c3986b1122646994e0892a41a90d11a658bc89d1121cc43c264b710613465883a4a3bc5f8a71ce358658bf435c1)
(br 78
(k 5 9 0x5b88699e0b26d88b9423245f8a9234bc9190b21a6508a319e92899)
(k 9 30 0xa104989e25c26d1b0622328198a18a398508b09928283991a09a5480ae459460d65b82511a13c2685d0ce448508a212e2c89310622c2c8970839170bc0bd1946c5bcf72724a49e92f10d4cc3998a1928288d14c324150c51522ec26ca10d40f23dd2525260448d511764b49793d02f414325390b224a1881d9054cc5486e21e46c1a8e71bc5e42c228435325350b707314e1788d39445c1e8508a211c1a90d25426c3982b91625c8381262b9161928b9120d42390d03123422495152073284510c522e4d48284b9925a42384d12a2a41a8a610d22e40c9e94f58415215cc52724144950305a4d41a85e3c882903236378868b28a3a060c4c526a08e828bb1ca0764a8398a22de1b69c8bb2d24a4819420a118a3984f2526647790d0892a4284bb031252b4af2b180605940c9c82c8e60b25d88b92e24c338a30818f24e5250a70bb1bd290122a415c511030e62548b21c254419251790418973145d13e1442f09c92a9988682f22c017916bc92b2664aaa20f62b82e846cc50bc8908b8f71b641c5d96327a414538470bd291291123784b89f32426a8686b24a438449c11644908b0c51164d4aa94f2464142f0c55e42c2b18b71962ecbc91a11a378e506f05e4a88d8f3224252b194216432c1bd6f08928c1bc972062a45d86b21ce30890472fc5e48c99e1640bce521a284990f71ce2aa7792f0ce40c83864a2e434378a110328c3247b0caac64944911a22e224870bf264ab13522e394508679a640c3788788193927a4b44491921e45cc929c26c81a0a19e9282de83a4626a8d8c90a743c1cc8b11b21e8b89a9ee08d12a8b92520e36d0332c254698699ca4c81e4448955842545926a22c8689923206a8297e05d1ce8b88716e4cc518cf1ee232718ef06f41c48c718e60575e50f10f22e4ad1b0a13025950d0459263dc718cb1921bd9531537)))
(br 70
(k 9 34 0xc44588f1348b845c9b90d24a2fc671260e323c7319e25c4585f10e02f1141b83904a4d45d2a40946f01a1062fc5b87991e024878470ce2ec9d09290f08e1144d20623c438830de53811e2747308622c1b86f1140685484a09a3d85e4958251353504411479b8208a36c4b8bf02a29c4587b1964d4590698b24c88b845c81a4a3645352b6a4128990724d4bc8b0a1e7288181b8db2747190f20e434948cb2848c84e85baaa704379191ca0944c8a141428e45ca8ac222c998b71b22644d8a103134c20ccf0b2464510a91920945d8cb19e44823c6d90d6a4548229521444944d51ca989325e25c3995b2d24f48189ea1e45c7b97e54494823c2941405729c6733c0ce5f82208a4487191b1966c89e8b219e434448228b23bd390a70b09032fc8d85913a1a89c8cf20636c77892a3622865a0a12527e2649e9292722aa8d97e40c51a5615236c2994d1de4ac67912364f308d8b22649496113912e40d250e66988d8585a94345848b1329a82a49c9510ae6588911e0449490506a5b81e6b089e33c7b88921e6844b82536232ca891b0772a451873206649191e40630a20241c8ab04a3b8871b62dc2f88b91b21a4a4cf1061bc088892a495)
(br 46
(br 100
(k 7 35 0x1de1dcb295727e32c959730f6dc90f04b2a41f89725e7988794608a6d8bb206152494518bb2068d811e3c90d21e664a6ac26c41e8a30022eda908b1cc1520f49b851092dc90309446d690aa92e39c6d83517640c591b2394a88150525e4c08358e54b48c8a1)
(br 34
(k 8 21 0x2245d8cb08923c25c6f06a19c3985f87a5c4a698126a4ac448a95841171650726e36c538991e6e086f254554e519e11c6c84a48921e41c49844a661bc41833c8b0ce4a8418e617e4785486f12a0f56709529c0f422420d611247288f45c25648c951266c8d60490ee0928b9235843792543454446c878399962ec19686a2e2492910f5a410d32c4936438c47a0612e1cd371ca0e65486f0cf1764a4718830ee448c08cb1525a42380121a3652505da1a4a4ef08b13232c868d941d7904ad6105279903083224948418a39e63dcb78a332c584879332d22a4d085fa3640cdb08f2dc32cd910d33c224d32722647906589727a26499907037a7a32d171e494865ade0e42c28699e604bc82c8011063641c8770424a8e5067952449391611121964a89916133cbc8e52dc4f4548892eda9)
(k 9 27 0xa691653c3388305e23c20c6f2aa4342243902f35243c44a9a08b535192464a49e83185e146378f20a24a9813142724aa6a2524640112925a4f48693508b0d5790738719160dc2396721a45d631334d4a786f11e5488b88b26615c9c8110021644782a02f2a4478738398573ccaf82ca5e25c0a48f09b48c8b8f206a21a798832726784aa6a224a710f0d345c15ccb1c62f28d88da9a2f2868549514640ee4aabe2321031a69e92d232605171515345391216e27c918d306a9a8878970e34cccf4dc0bf40d370595a49a8b1a52051254948f322e548e339403989707a45d196c41350d1292f20e48b86f13e548869190a4c5176604aa92d1ca1289b83145346c8392921a0c60f2548a326e434bc86b13e0f22fc8b1763956307326e3787389ba364f49c907206604b484b25e33cbc8e529c18a34c2b92904a40c7908f4f44f9532f21cc678bb1ca8b825da90c55e5191171652507909787645c3785131429ce31b64d41bcb71765082551724646c5187b12620c9a80d1162841281aa4a6c84586b086134088a31264e44b8730b22843c8d91a6224a693511e0f25b8449ca4c8629610e52c620c7187322c538d09810b29c92d02a4d48d90d0be8d64349784341dd635844f48911e4bcbe9290a44c883046c7707a11c8183ba2e678d917611677834c7732c1dc8f10d38c40c9909922e448a69064a5792542c6628e32364346f0890945b4ba9a52364a44a4291e440c838aaa2e27cc280bcc511e37255469a6e29c969120cf4dd812d22644e50d38a5f49485949449)))
(k 9 33 0x2d20d68b8129b20a65f88f1143bca708f106188a69165441156934a0849482905a22e81810eb08e329e5f4aa90d3153925a0c91145f849ac232d2509d0525944348193920e33c4521e46c3503b98a128268223c93520a29a7281b632c2992b1061bc59c5f92b29e8d8c5254254e31811b2868c9164189050f408b8a71dc998631b60a5611e4128bb1b20f4a88e505909a2293525a1c8314670be1ac4f86319e1bc3d8db16e324659c5252094be93520a2c233c452a42545115119633cd09612ca0c4548c52fa0f62dc6986719636c9e96705a45c4cccf21a5844d20a14464a3209a1142549e8db26a59c9b92b0de1346290d22ee0925152144490cb14e25c1886f18a06e22c5389f1b64d44d1ca2ec828c90a25081142c84921a4a4c093520a5f8a913e0f49c8510e63946c9551422dc990718d31328692f25245c9e90314e4dc14ccb21e41c275190952843d87724a3241884d5e406f2721e8458d30492c23bcc089345c378cf0d30ce288991ac4cc8b80215154c250672fc164e502531416e314512a4950658a70e60841480d0724a89920a8c816445cbe9052a2584ca8b0a360d696867124950953955505a284479250621e489))))
(br 98
(k 8 26 0x34c2491b1e62e82b91b1364a4798d3156284188e51b44fc1c64f88310360c508d34cc4b88da5e2469588b8974a440d391811241a88b89a0a96c4b88a130240c9cafa10713917411217b0214416c311b45583509a12e248c94942721790324a5f41f87305d284145331ca3249b11e21c53306868970b20c4508730da5ac53d2b20e3dc1c4bf2b22529e841ccb1e60c45585945c12491a0605d45c87a7212b05d4e5b15f42a41b5b14645641750d2ae1ec24865a522685f55902a6e4269192d22841885587b19226c1897e929161171748d92920e0e411256464952bc8511b1464068868b225272831142a6840d372564a41925645311e99812c7149415cb70a90d43245b94211b55c958970f62a427916ca81c448d3d1a66551708927ad897125612b22c1b8c636272845aa20f68c84f08914453c5908b4a44a56906b206c088ba4a112508870a4284658e70920e4678f313621ca7)
(br 114
(k 7 23 0x17e388bf5f4829551924cc6d95d48c3243d05259c268a911e0bb40c6c8f316e33c2ed051a646883a5a0e233d0f041d2321e33c1b8571c45d25211e2743cc8d1031ac998d905f8d66985d8d328411a5096e11e7b84d99e8b84584789d133285170923644acc909c93a2295116411a5f94e1c633c99)
(br 130
(k 7 26 0xf22fc448cf16e4bc8b85d94259c324e322e5cc468a327e5747b90316e3bc22c718a71e65f8bb0e62aa69a4622e978aa9174ac15c228bf25e1240e6458d629c1aa1e0e22dc838a1156b38da05f8d348ca384514eaa8311c616e2389a13348d290998d68c81a84699634c818e319e3cc284bb0cb324584aa8a94ac1ac4694e0f2148369172244dc4d2328d8388a10a13249d0bf03932c8f)
(k 9 28 0x65a2e1444584b88b2fc174890a70ac4cd030e2133174b099233c2784a4a12ec2844693a05d912869032fa4a4bc96913a16449083ad21c45a517117324ab822d031e419c648a12065383687ba2e29c298111030a4a38a12f22eccb19e1a811a6d8cb0da6a4b8a1a164088b72fa04b176249032565a4b89a90222dc350869126785d90334c4e851032c5f8cf16e274819713521a91a2243716113a148468890c42246594216e40d9560434c5f86b1563dc6782fcaa8a11ee3248d3520845309b1e42352b1a932c41d7d10d08f2fc8b9031424580928bac21e48395935238c2345929d390584c097e6c48c81119e468592d217eca8290a2174508b70cf36c234cb0a10c46482a13e33c990458351746a50d2525749c8a702a2641485132a6042c9b234c8d85b0c620d0f24a4ac5d91704caca7982fc6b07a2483f2b21e6298510f219eb0844b2a0f23384499608e1ac5d8aaa464346548b08b32c09d171c4256ca8ef0734f49b8a92064e49792332433c5d83515246c9e92d0ce4a42650f04725c318510891e4db0cf092976248a30962ac124cb1a621a32c5d8ab4aca881c50d1592564cc699a119e3c9512d2ce8458cb17e144b391714e6c892a062e294823c238e214411ccf1a612b1c4a38f3434224114e4124648b204b8b2196bc90311e2481102900c4c8cf06d32423c511b20958110f0521928b8e3236548338c919e32c19c8f272044798bb0bb0f22c85112340c128a90d343c9e9b608f15c298cb0c48d1072ce4bc969291b25e42fc64892b525851b16734c2350f04692b324558d345c6786d27427a4e4919290792fc8d0e240c0cb20e40c79235250ab1364c836c4c88b2fc8f0db1ac274d30cb164274bb0d91962646790d0e218c3986b45c32c891341769291708d324324790448da4590705136426c8793215925c4c93909a6984487191e2c83c8a90c65e4438470b223ccb2dc45))))))))))
(br 192
(br 156
(k 8 33 0x356869511a61b6468928f71c63bc658e720a9983bc7b99b16a644b9a52798c1ab623c41d471ca2c2b484390d57c19e99ab22661c6c186ca1a8f87bad610747d2d0b6afa614b4a8e30e838771065ccc587313225d1f20a18a278a71361ec498c91a63cc4795b25639cb08db17e81836c799333dc678ef20ea98719612aa534af96b1b64ac4ad5315f4153706154d4a4ac86daa23144acbb02a9b62ecacb761a66c895abe17e439470bb23c36cc91ce16a79834d294144343d9552a62d44c8d30035cd08a9489277899a0e25a8184b94747d0f12b2d232c1a8752b2154a692d0d30b4ae257c73a5292865a0a55441441553176554ac92a12b54cc528e12651c435533bc34c738bb14e314e520e28e1ee6c90712e8f869a6e24a47815c47a6e5850312933d17)
(br 154
(k 7 22 0x5b8f705f9b63645b89b1925bc73aa621e21e244bb10f16e69a562567186da8e2564dc6d82aa5291877a0a09b48c5d88b41c4dc6d95d2de0d44795310738ca399628e1965752340c678cf51c728bb17e0cb38caaa0a5644e891a0e29c488c90cb1ecc386591e0f68687f0bb3dc2d6a8a561968784ace324d1f12319651cae8e713341471895a0647d25)
(k 9 27 0x1850cf56446d714cc8191f0b59c647c26441c92a363dcaf9831e6236818164e347c494e551c47d911036552d171132ab8678e717e55c489832ca47cacaba2367789ba1e092a66698bb32a21c628cf2a28688d88da6e8b82349b92d4948190d23e43ccaa5611b2c22a44e88d0b22445f98308a2250d01b625a666550d2544cc36c19e9ba5a41d1b12d61c4b47188da6e36cabab60eaae86d9de5b57912d2065c4bd8db1a63bcae9572c261472ab219e34c6c8f72c65c4b08ef23e8b89998a2ee5c4a39034ad4d1792e251c3cd591ce12b25a998bf28e6d8e31de41c65896a2e48c8195d132a981ee32ca38d353451ca108d9b63dd370d341c46d6711f25656ca98a6942719254b4be9a92ae574b09595a463c718d30cb1ee508831e67144dd7d16124c529172d626e2aa2853330ea38913225a50511b1a62665cc4cd0513360c51cf72d639cbe99541c7ba1a0b6928a720a41c4389d1321f4919de21e2b6494c52363dc3cccb5741a67791a2be3bd17086ac65742ecef0fa45d531ca1074ccc895121e3dc575172b61b2b88db11b21e45ccb0e31b6bc8aa21eb484a8c50e334c55cf31ce51cc28b51ee32c8b8e55341969992322e51c72a5a10f1c6534674c551c6c8cfb225bc7b95747c1ee58c6a51f161414bc89d2d234c47c9719d5c42d54d161544b792d51cab90d2fc1b643d3317634cb89511ce2fc8696924647c8ba562ba3dc7190713a53496895aa239c8b8ef2ae36c5d896b0a59486ada28e60c43c3e85b996494919b6196838a91ce38c38d051ee9b82ed671c65b4ad96b1b64147982a50547ca68929ee3948b93733d29)))
(br 200
(br 113
(k 8 32 0x48c1bccf33c7122c9c9034144c88f07e4fcae8471392d63395f14e19e4b85eccf18a54cb190e2466c811220d0547cb713924c48c998a71262445b045a3e7984cd0739c4143cc9ca3e7b848cc513229c5a8cf26c4cc9f97b0fa16cd31052465f83152316a2dc6c8d33bc2064fc6c98b494b195129a4cc968a116e32c54d1f4ac4144d9290bf4952f0e556c48c39d2910e654c18bf29a1bcaf92b1072469795d2a63cc7b8ef2ec6d8978628db2a4928ef26648c5c56f2ba41caa89997640c40c2ed4d4b432a9690524414d4a5952351b)
(br 141
(k 8 20 0x24a49453a7eb78731ee43ca892f2ba12f574658ef2de43c999252ca8c82a92e14d4bc2a89721e45cb793f14232d050928aa3dcbb0dbb2a4ccb287d20a25e5483ea4a5bd2b0ca8faaa82d44cd95464b28a12aa48c8b90f1525bc92a5a05fa7e4b46c9e61bcaf9330a933c64882a1e5749287b8aa25c33cbb47c27e7996d2c636c32ccf1764bd0302dd952aaa695120a494649332468382d52d0ea5548b95d20a48c9f8ae9171b24ac7b92d17159469a4a2321e8bf2a20db57481a5e20626c9292e075534aa883919116999172ec91)
(k 9 31 0x16741c32c4e8659a65542aa8b91927e22c998b71ce8392b54c45c659ee3bc32c8b89317e19681a3e1964ac5b88713e4bc498959ce3bc33cd31f42324ccb3aa64ac819550aca2e534be96112b4cc54c958c94bc4ad0314e1f8699de5cc9f8528ca93a828294731242743dd5d14e45c9592d2728f9e612b3dcdb1031031b63cc1f4ef20a2844c93a5548b882a3e31465a460f720e25c7116e324338990c906996e958ca9764f45a845c3eaa65f8a70f747c7309b31465a1e1251f4ac88cace4e49793d10347c4cb522de23e1e69e8971b2206a68658ae41459c9b11739c2dd2307336c464f716341c7792b54c465510f3314aa9611034e56d13920636c879071032d467879a3e2ec9103199615b3169e8bd9235bcb69cb33611abda2e56c5a9550faae9e627aa884da0a23ea6879afa4d40e754c8292d0aa2645396d29a56d3d4e4ab8739034cc4b85d8c927e24cbe879a4a26c5f9b21b245d2f0f32064e84b4ae9e65bcf710310339c7b9b61ee2dc4395722e47c17e9691f246798459ce3645387d18a32d0f0e724a5b46c95529a2fc9c91758414a81a0e4785b86296520a544679952de4b49e93f02653f27a82a3e494f312e09316e57c729251ce1bd172a223cbb26a1e65b5230ef2464646792f1264d44b89d0de2d4929a62a68388c8cb12625c5d8d343c5c41e6829191de24c7d12e34d3303ea1e4bc43cef1ce48c4ccbb36c4f46d8b524a09f0cb364f32568b9350aa48c7781f91924a2dc7789d2c627c5d9511ca4d495ade27224a58c969967b86d92e1b63dd330f311e4949992b1ee97811e799961c4bc89d1ca5949a92f1262d48c97318a2fc2aa3e2662665e4d31393144f8a115247c4b8931163bc7b89d11e8389c96f25e4ac5f8f70bf1964e44e8d33cc2a4ef12625d0529529)))
(br 184
(br 156
(k 8 21 0x4a51f2be33c738bb0bb26656d072fa36c7792b0f330a54c9995f0fa18a45caf95d116528bf17f2d42562c9590e2ec8779b61065da1a06299e57c9793d17671871b0a45c9992b11e8184a57d58434d1726d0311734c7108f32c2a6398822d67b8389031e671881ab61a640ca108694a40ca72ae13a2b2838b728e434a995f4cc30e83ac22fa11681a7e36c45d2b4942fc8b8838c91262dc478bf1ee3cc8bada564e508690727a5648185087147ca5052a524f51743c34c3bd2b176364678db10732c9107394a14a8190f25241c7184888226c7782850f6f505)
(br 158
(k 8 25 0x12313a32ca68d92d25444894703cd5d40c9f89d23c378991231b29985296e1e6878879a624a43c4894d28e554799b6195464cf08fa0632c799675b433c5ad1f21e48c4889d14e34d051de053925294f31b633c5b4bb1ce948738f308a48c62cdb1325a4a88a74bc34c678b71963bc5d92941c57c398a915922c9f9331b224c5b8a71a62fc7385b15d3cc778b693f48cad8489361369788f9232ec5ac83a5236ce3054c48aba63ca696b40c57423d2518b3361ccb68bf2d6918d908f5ccaf9e62a697894ad241c678919a61924e8ef12943d17)
(k 9 29 0x4f21e1ee5bc2d50f256364b994a7244655116f6f4728b7b0a23234c8b8c530e5ec839512566156d4a408da0a8f89b14e36c7292523239c6988da0e9489492e2de95847d2523233cc190745d3f032d3f1b643c8394a585030e32441614fcf31b627e7390f10f1b27789f9192d632c648699de45d0511b2a6819071c94ad232526a473892ade59c3cd1b11b38c5cd0715361c2a50f15d5e448d610c936c6c89715324658c5b8c93bc40d2b0a9a52244648c537a2850507154448d6d4fc545195944fc47d5313f38c7b90755458c9596f236868c295521a494bb10d18b414b397913a2465d8c5123091abaa994730a2c2b29871c35bce4839d5d18abe88190538c1eed49610e26e45d907554244baa1a20a244678e5232c6824c6d8a918a25c8c8750ae1c6399032942ba168c9414aa8911e424640d6527432c3e8a118a40c4789d1552504ea0a554a89616542ec8c8e71872fa798d92465442ed0d1053924344ea1e176838529ee94a661754fcc18f71b6584478e32de1832e63dcc390f18ad4a662665da9a099aba21cc79572e625c8f103274a388c8a739c464f71253bc4cd073325348695522e5a448d511c63655910d031452a52564a98993cc478f71762324a53315723e6ac8b89141472aba21a4e88f9c623e38c6daa21a64b96b0ab91f19218c5b8cf29a2855d21a1d48b89719d36c7189546c2ed2b063d293cc69969129176528971b61a6718950a531454d590bb4ac72bb617532a315190a55f4b486f1c61ee38d052b209b4651712edb8ba91f18a435230bb554465072060678d34347187117e2a46daba2be3dd170e355c8290715d46434c818adaae41c718fa2064d8948db1c641c829232d62ec369470aa2ba4887192920e3dd1f13a2a4c198b6a4958abb2a256aa88f92e17b63cab8e712e3dc2ed1f2b641c4e9190f34a5334952f)))
(br 168
(k 9 28 0x26a564cb2462c6ab865a66246b789b2b6718d31923dc38caf97d28e4ccf30cf4bc6d8379760bb4bc6998f35a40c91881aca36c5aa36236314828cb12338c998819ce51c678f716f4b53704892f20e8d8c52b239c4149ea064b8829de2fe47cb490330631491a5628e2dcae91b43c2ec5951b1e64ac828ef0f347c264cf13732423e818e34d446cb510325c2ed0f27441c6dd9511eb0897857d1b0a551d1f079a3e9f8e71de256b092d26a4cc23679a463943bd3716f41c4bc7b8ef23e33c4f8e525c654779760972949b9072ae4ac23cbb1a687a520a525641d292b219e7188388924440ce5033ce32e681ada2be36d6112f4f4b78ef12b4dc47d550a541539051cf347c17e71a564dc4ad3315934c1b29aa4614a0e35fc5fd5d12e234bf16e56c38814ca52ec2349516d3641f4cf4a438c998f32462523b8cf0cf47cba98a1e6176678d346d0d1a73a24a4978a393327e2064392f12f3cca516926e1dc8f9b52462356f27a2ca4c8978b188da5e4cc2a88f91b32ca565425eae8cb27e5d4b293313351c9195913a5a88189310e39c2a89d13226c5a92e10f1cc6d97d36a1f42396528e1e627891a0632c4b83534c1cc9489b1e61a63ccb511a4cd0d0b511f32c4988f1360ba4586d11a1f44c8971925b8819592de1e651c3996a6781f43cd332ae5cc7328e15c9f8971964f49b8c9a0e5bc7b8e715f40c28e9bab22668698a11e4ccca841d2f2ca51ca50cf4349e9760979b6398972062444790f09d2eca39592542521e8bf0b71ccb99032d6584739072de4fc9e93709992f3cc9b1de2fa9188191f15d23ccb12e11b1f4d341519)
(br 216
(br 82
(k 8 29 0x45c23c7191f22c8390f0f346c9b92f16946446d6b0879168187994e22e6998a16e3d89d1223943cc464ef3244d4879190f70e69691b20638c9e92936c13d2b61f496a522b646cc53cc4a50d26a4dc3ccef1c614e1f4db13f5bc45ce711b3dc2d62723d9193cc5393d1ee4d491a3e1c6378970db40cbf08f2366c8a997e949731ce56c2f96f2ca3649a83510611c99886a0e22e918f71b640c4350f11712941c4e90311445845cf31b28f8a10ef46c4349191b0b747c458f338cbb1291a623e4dc9188f16c298e312e40c3b8718f346c838e71de19c7b87196e22cb5045d3d24a57cb08a72fa27ab99872c64cc7b91912943c54d2d3cc43d8910f23e19cbe86f14e4e50315334c43d0716346c40c4a50f4dc40c8d8ae12943c3e9251292b22a51936c4953511926a4b48d93323e41c5d89ea064dd2305d8f32dc9191b2067181065b90338c5bd1727ccb)
(br 72
(k 8 20 0x4355913a8f8b790d48c13a8f8aa2469b89e92338c2d52b08fa1a1969592a21e3cc47d391394351710f13d47c8b9ca1791a63a9030aa12e40c6d8d31b2a98bc8d34d44d53916a33c5e49d08191e7289b89d6243944b9c696823c0ea478570b44dc7d2ceac83a9372564cc6ca1a6d45649d31a61433d7d075595250e34145d4968cf0cf5b51b1765654d1b63246997d19e2a4b69232ba33d1b25a45c838e724658cac8d321a0ea5da5e12a9e85dade1531d49ea660952ec9d0f708f0cb4cc2b8a93ccb192b236928478b54dc46c3e88f41519)
(br 62
(k 8 21 0x24621a678cca3231407cd48a721e948d903152f1de2465f9e647c3cd0d1253246c89f20e25295894864ab254c8c94d4dc13e719074d44f04fd6f13c64ad24b432420cf71c619cac96f1ce36c28a6623296896a5232a468d30e75bc8293f246364f30c918a34c6ca1e20e4f8798aca3e1e69290d21e24a6990709b27cb78ee2ba3269789f2deb483cc77129234a990f1694b44b56d4ac41c6d8d31c69a8e631248c838415295a4869192f218aac8aca5e5b43cd4d0bca0a9a88d8c936c4341c52926a4a9522c25a43cd0f2b21e69692f0cf47c21ec28698ee4b4a996953443c9692f26e434a112f5b5390879962664bca693525a36c3150739c494bf1a62744cd190cb47c34cb08a71966788f98f2d636cac90725a5e4b99c61e648c3154d46d03)
(k 9 28 0x5bca69651174f4be871a1a1a64ad530e32a6b58db08193d23e5bd752ba8c86e55d48c595610968b513f434b79e632447d230f74cc8383526e4f49c814e79a062068b92325e2f6868869a60e27197f10d22e9ba4a4bc9ba4a24a479032c24fc9993d11748c4e45da3e09d494869330e24bc9b8d31924fda92f25b4a688a02c96a9c98a13d54c5d8a71ee2d4be9611c64dc8390d266b2864d2d2664e4918bb66c2ec47d251c6266232a990d27e584388e31b27985da0e0de4f82ba9e9e62ed171250868ea5d89314e06f1c4e307525c4f9371929689790d1de40c3c96126e25cb29252d41a95a4699331375f46da4a9c83227e54c9b93d13d5944b4bc99d2c24644b57529a27a8f85a4e446a1e1362be8b9232f25349b8c521e4b4e55645848c88192d2ca5bcae9232d51b038d9521a4652d1b64a8b48b1af23248d96141439c8392326e26e6496111f2d42d50f4d49488788f92f15d2ea9e88c975564bc89e91925e5356d20a3bc4b4c9a4a16abe9613cc2dc3b8f736c09e23eae8e71767991913a2fc5a8c919e1bc778f71b64d56f0db4dc8385ccf31de41cc798713a47c4d53f1b24bc2756324a4b494a4627e23e5a52d24a95847d2b2524146288f20e4b823eb1a0e574e309288f41c8c84b5191ce3bc9590722c2ec6f14217556492a3e2b27188caf220e20e5d9b223282a6610f125252b09234fc5d86d54d4b43268c86f4bc998ca8bb2664dc64aba2322ed791428d8a688bab222e929331b64dc9490f4e455))))
(k 9 25 0x9a89313e36c678f318a5747790520eca9172360554653728e38c28451c32ca15b42bab698a12e8785b4c511c1b69fb7a16eb384a9522ec24d3326a948698c526e147634228e517636c879bd2a4ab8c4a46124718d91de534ccab21ee41d5506ca6a754de96331a5748d92b25251d0d081b520bf56cb78c6a662b2aa8a1654365350d948c56d1709319227cb48db3aa40c6c8a94dca390d2ba92832cd6a0e2549f96b2de56cc699d26a43cb6886a529c85946da4a4149a92b23224a6283141f13e94892891aba6c81aada2aeac87b8e76f436c7b8ee29a32a8c935332a98cf05bd2513c69ad21255744f8b70e339c959071ee2324ad472b226acc94d21e1589486ca4a24a36486ab65644cdbd1251fc4159d0534d41e43d12a27e4d4628d966433c648752565746553f12a415191370f7495691cc2ce3529989fb7a929592ba4d4878879b618d4951913553436c879331b24341c85d24651c43d852aa6f49a92a5489a83c95f2464dd252f2634b694d2d2232a399940c4d495879a5251c9b95d099b1a8689ab324146f48391767440d6d137565391f44fc9b89f867d3f2be4dd1b1234ccb398716528e4dd194941e88c92e2469a8398d343c1253645336e2541e91921e8280a692a6e56c9f93323239487aba0de284bb047a6a4dc719b92be3cc8b91b2ba3bd9915b1eeb490f1ee45c4a95b1e627ccb1a616e2383ea32124574b498a0f3314ef07341c12532c7d18a548508f30a946c238ef3647286c90726e4787792e16e3dc5f8dea0e394e31672ed2915728e27eae9172be6f48783f93511622e29947176254ada5227e7395923232acca1a26616e7b94710543c414a70bb41c07a9490f30e4cccb0d34dc3cc8f1250f332c494e738c43cdb4e4a5)))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x50004140000000000000000000000000, 0xa1118000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x1001050084000000000000000000000000000, 0x1000100a1118940000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x1000050004000000000000000000000000000, 0x1000110a1118940000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x50004000010000000000000000000000, 0x1010100a1118140000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, true), (104, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, true), (115, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3.result
