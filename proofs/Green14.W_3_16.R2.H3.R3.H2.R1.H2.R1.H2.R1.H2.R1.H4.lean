import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 9 partial colourings with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4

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
    ClosedState 0 238 (0x10050004040000000000000000000000000, 0xa1118100000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050005000000000000000000000000000, 0x100a1118140000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050084002010000000000000000000000, 0x100a1119140100000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000001000000000000000000000, 0x100a1119140110000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000000100000000000000000000, 0x100a1119140111000000000000000000000) ∧
    ClosedState 0 238 (0x1000050004800000000000000000000000000, 0x1000100a1118140000000000000000000000000) ∧
    ClosedState 0 238 (0x1001050004000000000000000000000000000, 0x1000100a1198940000000000000000000000000) ∧
    ClosedState 0 238 (0x10000000050004000000100000000000000000000, 0x1010100a1118140010000000000000000000000) ∧
    ClosedState 0 238 (0x10000000004020050004000000100000000000000000000, 0x101010100a1118140010000000000000000000000) :=
  ⟨(br 98
(br 108
(br 172
(k 7 20 0x1c49e93709e8e2d496113d5e435d3106b8e2288b088108f9763896511748c26c51137504e70738e29c83491f2bc1dcd708f53c329650ea1f4408e22dc5989f14a26c4c5610710951a4a78cb13e2943e8b31469b9e60e74e485a1a23e0e273aa212a4c575)
(br 82
(k 9 26 0x1b551d9d282044ca88131a644ba89193354c23d8529e322a1815e4fc41704c290926653d51113106bc879ac22563cd1b04512435c2ea622c249c54cf31022cc128cb26e5948b873a86164c28c2127236988b32a22bc2c89f0c64ec9c91719644cc31130ca544539752621dcb091b1662a26598e26e35c9f92f18627eba8991e6164c289fa868588d8b096f3cc8599133a654b49652a6614408592568780a4d88490ee264c8853a626a434898a1eb69690f31844e54f15342d1f05c56f18eba91b082544af93734a654ce98532218e2c82caca27c4dd0f24e45c3496940c2664dc6110627c4ccf32a24ec959390426640ca4dd791a44092309194125e45c41704204a08b304450c27e458813124bc538af12e21c73a6e30c590990f31649b8690c2132ec88f28645d1f08ba2647c2648b94b2468198e1e63122090911e87848c8f8b20f4558410c708a1893b092424b694102d2649c9710992544797964429c918c72f2424a086ba66b08185a508a724248af27e424208550c713262c658952c23cc24aea1aea1939322664c68934c53d)
(br 76
(k 8 33 0x4a83392b2ea54c9e895aa21565ad1f3cc2dd0b05a26e9e98526e44c9589b13e24ca79ae4ec85947296458490570e63f8858b74344ac9ea5e13e2724f48b0e21ed1710e0e21dc9702696e25c399572964ec3893d23c918478b730c26e9591f53481827e5587b29e1bca695710e26c4f9ae1245b91f29625c9191721623cbf0bf0752824dc5f9512721748b84520653c9d93d10a6b98e0f32a65ba1e06b0f62acad92b27e30c478bf40ca70a89e626ea094f3521d48b94d17e29d1b07315b23e8d88f21a03b8fe16c4590a1363983b8d20b41e95617422c958ea2368785584c4831dca708b12b46cbd9510ab26c29cc321a53c8787f2543cc53a462c64ac6b94f2a622c9b95140c0c42e89f90d2a21745127c30c9710331c2dca792314e35c40c9f2fc5b4959652721cc9e86b29a389ce0ea1c4a0820ada30cc299127a6a41348315140c26cc728e43c1c49e82253c26e6ba9a27c81)
(k 9 36 0x1020e215646c93937584b89b1322156bc91f534125310811146a49e84529e49c8f82121e44c3e8739024c4518c296146c4783d0da1248598613d1a48f92325e44cb089e9024c57521a13130c34afa13132a624b495629c618720ea205410478f32c21bc4591714644c8583a8a0ac21a48b98511e654d71614f45390d2461ae6595643c282be94d30c23c810bf2cc39c4518453447d1b0925a4ba839afa4dc3a88113e2c84ac7110244d51046c4acab1a49888f26e08240a9a434306988a722645c97afa01415e738c316629c4f8210822ecc49690e44f43d071544369410ea4987f4ac4ad3d37219430c49362684535993126044ad69282704082b0849594798290a788f584b49c16144f5790d4956be99114f27a988348ba1ae2dca307391e3a8a693607f0ca5c46106539c2acd738224c3984132231c5112e0d75342e87509240c6389512e39c590b0a9a644bc9692ca664398532121f4a087713623c988b0afa4f82dc4f4e7584105910e727c2c9b12042d64cc8f8730a224d4d27a3228b88b90e1ce4090f2460e66387d21253c71061a1e28c4988b12e2ec8489f2cc39d0d0ab1021022892f13e0a64245916640c504c714e0b24ec8998602a9e840ac2a890a29a5f42ac23c534d72547127a1946146143e8e2505650691244dc590ba0b43a87396d0ba8681a51331d39))))
(br 92
(br 79
(k 9 34 0x1f35c61cb115623e4cc53cd72f24bd510289ae1084acf30e42bce70188f325e1ec5588b6c5491855349b9131669992325e4fc9386792e2a2cc87f17631c8199d12b24e4bca390b332174c8ada16a1350d19539cc4847ca8895a66d881509a5f4868595244ac2acd724e1ae85859246b2902014cd754428c4188f0a62ecf34cc5a8cf0c2877535991360fa22ea4810229aa22bc5aa66a785a98e29c191650cf0b70af9371f43b88f2de16cf306a43c2a8730532d4311132ed4d12b40c0c4c714d39c690d71ce15e799031240fa998a7aa226c559632de2d4248b314e51c9193b24e43c5d8c719e42ca4ac211f1f42989b0b31513cd4d25e52559181018ea6b6239cb08624fc812f2724cc842c819232262ec9599918d39c812d43cc4916b35c8683dada29a538b14c43169987f15e29c5cd171ce52c918a316626cbc8534815849b9032a22ec588b514d33d21131424079aa214c1c88105e39c439131f41486f2f229c8b849212b289b176694e297521e42c6390d262484be8da2621e628c5247d58c3381cce728e42c678810d243ca7a9a14e4d85196e216638a49161333cc3cd0303a4ec4085d25e0fa9183e8ee26ca68e718d31d510d72928482986929a26cb5264137264b1a0645c0a83921a6542a8650d213226c5194b18ea68bb2c2564535470da8c829a999172161bc0f6ca9ae4fce681905229a5b86d0ce0ce062ccaca264811511442dcb104cc0548b544879033322641490228c8b86d14d0842045114d0e45782a8152c4b89e6032a92408d229c2490904a0f53d)
(br 88
(k 7 27 0x5b8770e222c39c8f0921ec2e93d1367987990240cb589988f33c3686f1332ac4b859146232538b30cf1026984d86794e3385b87d19e23273a2e1171a633c4d8970fea68492ea53c3693d43c21e6990313112e23ca195121a44c8f99e2dc174f30b1aa28c8a887a23e518738819e628c6992759421d3d15619e3884d04d22c99)
(br 132
(k 7 22 0x2c65d50f22625c5794322e4f4d31662fa3286d06988a3e867ac221e959651172aca88428970ba9651c43e85926425c6d0ab23c3f89595e29c9396122e524594a19530854f48b8af26e29ca489ba1e584d31510fa4c4b696528e1743b9272c2524439466b833c992d435c9e98e2925d921)
(br 76
(k 9 25 0x738c748c9b84299945c48c8127610222c7993f47c97869a561235c54712e11347c9593b25e338d892b2e651cd085100a25cb885a0620689b93323e164253925d445c45c8f843d714acd729611634c3399e22e635370d749c34c9591346c47cc708da5673a9a13411f33c312567247385b10e1445b8a312e1643d069b6214e6b8d899e21c478b50fe22c4b8b721a47c58c39d2b27a4ecab1462565b49d88129e14c0c53d08526c4acd30311745197d3cc4f4c728ea482050315607a6784d8a21c42687d0ba18d204a789b15f46c918ca9565ccf311334c29e798b8a2616e918cf18e2e2978b512b1740291f10236ac6afa0baa382c9715341ae07aa796b3cc3f85b8959ae8989705912e7388110317447c3cd132365ac2e90a26e4d879a460ba33ca71132066386396a2d669aca07144c7985d23e256738188d72045f48729a4f5755445248f88991f2ea34d510d245c4cd0f19e12e639473221031a53d39220644c9e892605190b68c626ca493d10a1dc38a46c24c1149b43d4d10f2161c5a527e0ee26c670852dc33d0303e8e6738859460a734c1dcd72462ac5b8815b41c48b1c5102638e29e619e268b6a1a0717153d05d5244f45e56d1561e829c5189b17426ce707319c5582d1162d4638b75d4314c4081544819172167258d15643d4919e204da88db0a654be97900a004089750a223ea8b62095aa25b4878f3634a494f39c699c5089b5263435ca30cf49c8f9171562165b8319cea6808892191634168510e20153d0e713d40c858d71466385d5990ab12ea88b51e60fa2dc6994618e2493d0f419)
(br 56
(k 6 14 0x8da6e5792643c858bb1a631c4b92107d39c5442566647d534e697d05a2264acb090b1ce1ce9e8cf6541f48708123cab1711029883787d1243cca3)
(br 52
(k 7 24 0x8b3321dc228b52da204be8b70ab11e47c8b35c44ccf0ee5248785ec8b0ee7985918e1262acb697926e49c6387739c40a9a5d43682157126e2044f49591f08544ccc8359735c5b109eae24ac8f85d18e2050b594248620314ac5b94f2865c41e923232b09593920698f32261943b9430fa42c93296256236899561130c48f07d47c24a9ac0887)
(k 9 32 0xc4d728ca390f0f69981129e07324ca704b2d42d86706333c062256464930921c8a70b619c8795e03124c698290de33c3387b13c16e33c8f2cc06f664598a30b612c338624845d04520c3f8970266558d320613cd71e62ec1030c493176598720d6008599210a651819e598722dca70465171ce4dc638cf24ea69310b353c28cb7106054539616642bc6788c95628c538b723c1ae45c3921640c698c71ce2d4a78cf1dc084292142dd8113627a439511160b435210a1e8f879a6ec08a7a8e4ac47d49534604084cf5b426e98ac2064b2810a065644dd3d079a9ae488702dc313cd990fe1069083e89b10623ce70f30425d826c8199e638739212164b87991325625c559a65442dc1a67988b25e44c81819242999472d61fc45c671061166789592e19e2e87397622e0c50f12b15125cb518e1e60b61cc3f9212a223c459131e640ccf1a62ac4b966c6813f24e8b8bb2920ca798c8a165849591621c0c844c312624dca18e70525943e81b23c22c971335441f824c311ccab08a174a79ae4081368b8798d727e11c3f91618145c3996e31c73902014b882108b0b427acc92e1562ec3f8c71ae39c1c8971bc1a83d13b13413d136d48bb12e1346b902a78a88ba1ae2e68b9712da5ac5d8e718e0d41e94705a134a785d16e26d210458a6845484c4902734175612e25441e8ca072578a706f0579e634c5390b2062ec958e724c55873a4226c8c96a28c248820c8b32484c4a7a2bc518a72f2102a49191491f4215712fa17448487022014989593025441e81e8923686b9031a622c21c4b99e3cc5905a8f31564ad8d17639c6b8830de53c0a33cc6787995634d5101911dca30e6499e645c3f8799ce2d424cd30e71743da9a1e6ac8591023e83e8da12451)))))))
(br 88
(br 121
(k 9 23 0x4f4be89e89eaa29990d2da29a8994716626c9389997d29e9588f96d30a6456912b24ea585b8ac9ce49c2669e94f23d2314727a59c9996323653cad89592627aac8a311e1b459ac220649c9994d50c47d3b12301ea361fc898a52b222ec396e2365585b96f4ac28d2711747c624b31a69b89d94d2365a427aa7a3e8789596549d374ac9d8bca265a43f95123ea684dd792562495918b6445288b8814f41f4391171641542cafa26e6c42c8da23e8681f5732649f0869ce1ce4351f07d2fa578c2a7a2de27a3891e07107122ca78b513627ce74dc4dd0f0a52dc4dc1c5272262dd534e44cc40d1b2d25343f89b93629a938478771c4434af14d5844cca30af146ac93d33c19e4c847c9e93233867a662940ce33ce71365348110e19ea189e94614d272738cf2c24f84c851986878b68812dc19c3a89e932a7824838986ac8b585d3024982284913e5784d8611263689c89c94f186146ad9815341850b1814cc4e5d51f531)
(br 115
(k 9 29 0x6732c4e443ccb13c23d1921a126196279b60931322944f58c11e278d623e3b86d93615632d4b10f0c32c24fc3592711e32c4f1368d8998db4dc32c4e48789e25c4c9272322724db1a29646ca195122ebf86d92327c2ac9b98340c22e8196b24611e6191f09946c46ccb5b432c8687519e4fc13d1b14326caf89f20613657a8e21e1c440d370b2204528ab12e2a25342993f21e294999392324f49f06723643c61a3e06836c8f19e286618ab2364dc20aae07104b10e5590f20657c6d92f1962045780e936d18970871324f84096a05d0e24ca722be528558919b632c458ea1654e47d13945c1568f89b15e40c030ab4ccad96128e24c38b46164a984f83a49c2494f0fe25c2b857a6e1d54d13f16115e5352713146ca893d24627a8788da2e35822cab2a625c5352714f4cc5a861a3651c9ba42958358318ab24ca389f16e21e658339750972048d86123c3909b8cf16a4c41f4af0da2564b93f2868d83b94a28ea793d11b5bc2364191e27c46d0d1234e44e51709b16330d0f09f10632cab07d564a7)
(k 9 30 0x53820c4087f1165bd312421568188693d24226450cab27c43d3709b46c2ad5108d87d43d190a344c29c8f14329e4f44d9372262054708b1568b99e22e4b843c4189f40caf10b26645ca588b15e46cb4899ab227a9093b0af44c51d6d0f624c419632a221ccb0cb4ac4f49b856c999792864fca389f4c442c9d9472564bc9f9632669b853aea614b496527a879211375444cc40a262da46c9192f2664fcaf9572b22cc4591914b44ca188125621cb1a2e9b93e8b98b27e18c818a32ae32c2f88b1661ac3b84594e1c4498872c25f48d90b2ac45c6792b25c23687aa6226869a621e27a5343fac651c9096f2a623c5791b11b4648995122e53c95a3e28e19e204918a512645ca988f18649c4ca1e5b84cc25d170e62d44c89311648c0225593727c439a61dc538b724e47ca786d11e54d390b7047a6642ca593b0cf13323d5b33a54d0f28643455895a3621e9789ea460ea53423d3d12e5a43692f24e48d190cf4840ce9b89b11646c559212ce50c41a060cf27d5911b11e5649e84fa06538959635441169b89b99e12b5352712623d131331861245588b2b2484a8841ac63889b8ab2561dc4988b16e644918c314e4c4479534e4db)))
(br 64
(br 90
(br 198
(k 7 27 0x4187f15627d491264eccc8cf322624c096911e31c156a493b47c208678b994722e2ec4fa3e262a996f18ea68a4a1a11b39c638cf21a17c478f3106a088f898a56b388693b544ac84f899966594a38415841b642c8191718ea693f30a49cb195933a434b29690db5041dc8196118e51cb4a925440ce3b9ce2567984f93122c55d1f07d23d370b192b2aca399611f25e49ca88a62cd1311f25639c2f88f166262659592c26c414d812a244c97)
(k 9 32 0xbaa9e46ce49b1332764e089b9332364fc309b15cca8a9a51c1488fa922c239cc08b736a664a8a566245457d35a0d8a926444a97d2561057543452485a821c9525d5031c8b9031e630287a9a5bc86b22764be98928e4bc9b829256e28b0ab203aa9e5859134a51c95a420c72c22aca9887a6ea690b2c651c8d91308213ccf2823a88da3e4ac43ccb16e3226c4e70cf0caa49cd37a564c4831d8123e39d7d0478970fe1ac3296327eba9612fa0c86c49523e31c6794721e194dc9892926942554d1323082dd7d226868879a610b2564dc998d35341ceb0afa4fcc898921adaa622c22c2141644b795b23e23e738b093b5447511f5f575075564ea9a501a05425c952421143e9c56742565988311e124e488da9e6b4be8a7b1214c3096914947c675d929a664c09b50415043029595158429ea6b22292ac89984128e89829e8f9330925645db22e2aca1910532c2b9a9a282959c12a210f584c489f282362c88420a456d0d2b232290b2a2665344ad613726c44f90f11f6444dd89106484acb0a13e0c238a4a94718e0b4229c90aa9882e83a29ab099d12e24cc8823e1888f24625cceb623287d08214f23642c9591f27e988e72e66748b923664ca839c55a56b284ab120e71850d0958a6aea34ca38971320a43e84143c7990b15621ec896533a4348bb021ce2928f88f12e104678d318e42d6913119e19e5852718e45c4c54d0e75254114f1315349590d44c47cc0853ce74accc98932248c86b0a23e48c9393321aac8818db25690b5216139c659172162ac598cf18e26219c8f0e747c23e4c88f19e51c9989512e8d8869a626640c5f53129e5353f08fb32ac92110b15136cad9030a64344784f9a6214658b295626442d1f1d477))
(br 82
(br 158
(k 8 19 0x1333cc6652b01b1ae8b8cb2465583cce71234cc5b93b5841fd0f10f19c35d1310f0ce858738d740c266b086b8fe1cc619a61515843493e0c339c8b90f25c32c898b3027cd75acf32161c48190f10f53c21e4cc9fa9256490a2e9b8308ad9162c8564f313f48c9d94313b0552ed1713127e8982dc7f52c1ec658ab40c39c1143a9164788b82a9964b8a1a1622e4cc4792325e1648190b34c58c9f8cca2e87aa612135c9d8990fe52c3992f1760d29185da1e13745d0316642cc7)
(k 9 27 0x21a48ce70b225c5b8c723613e939a95949d84589926650c4d94f186625130d742c44d91073aa2ac8c0a6269425640c2ad1f13e2ec438b326e25665aca31c979312b24ed491af43c16e47c0f0c0861362282af91f4c4b484c91b1a747c4ad690ab30c23d0352453d5116f21ce70459ae5bd130610d75050b131565751652ea5bc1d95910f42c8192323621cd31272662562dcb99b511e8f93717516b584af94f0e64dc8f899b6a9889f0b343ce29433cc50c3cd513625bcda90d07144c1ce95a3e27c35da918e2e6698e08b26448195921eca92108fa4623eb592f2ae49c5b873abe2cc318ab27644c42ca08a0a266b895a9212b24e459e61ce23c79a3628269822c63a9e81849d1b1594c4a096519644c859032464ec318d330c0c26b8f319652c8d898a3e18635c9f0d731c898a7a0634d6f09d986878338b72de21c9d92f26e292a786f11e25c638ab22642c39c8d90b5041fc9501a28269932b68206b28bb23634c610aa1644f8d88738b194f27e5d4d75244f9161160080c24d86590e2654913e0c84790d1a6e49993820322083f8e2256c08434d71ce5248f89d956c883f8753a2164491033226048f98e2824b95911f485170c30e70f3544b29174ac9d873a6e246ac88d9962ca878c715148469849d171493cc879ae1ce869132162e646ca98d32461ce9b91303b434af99124242c25d0f4cc1c5c504ad1b47cab94721644c798c73026649190d6a585))
(br 76
(k 9 33 0xe70418530823986d86712b30c511ae4bc8784729e42846c415043782c9064c4770c30d71449b1412ac3cc6791345cb70450f3034870f340c22e4cc2d87f2dc9314120643c5941fcb75244193104f0c4229951342ac8f08f0ab0de164419850fe44c8f88f12b30c8b96e0b29e94f01a4583087f0db19c4585a1912a2c68f301a4c47d0d71e66988792b08234c3b8859ae0341692e0fe4a85d1510d706b214e719e0d7644d30495240446110622c4789592e3a81ccd712e39c7115b2661fc2626b92b114a396723e5948b8b9b0a674ba89bada11b1cc7d09ba62268a0a1a0e69e889839d414c49b8c8906082ce8a0afa11e79830a1a216c296d1414f439cc303a8699ae1f59145c134958f301a30c7112a558c88b20eab494f7141aec69170b2174c70738208fe22c388cf2ac5942da3991724e5588b0cf30c3cd4f0b744d1b08ba56b788f90e156858dda1e2624b8559175345250315b51c0bc559030ce478478cf4f436cc71a60a0a4e3cc22d330c209a5054914d26c1853d08b45cab10d53cd76a41f41ac4d2d200434c1496d2d2248110b70341f4590595442acc69510b243c479860b29e81cc4596e20c4785b9366546347d3520a824824a925b46390d27a3a85b92a1749f)
(k 9 27 0x33c1ce4fcc31b633c43cb710f13c4590308b10b3cca98512864bc3f8c712e2c6878732a240c6985335c54c7526c2c86f09e9665047391f0b343430cb71494dc1bd3f13721644c9e9910bb4c4b09432064589ba2e242544590bb22e6393e14911679850c47a26614a48999e642c399ae1aeb089391f26e42c770d721cb58b3079a664d822cd70e725d2b08f0650650a48b0f621c3f8730ce1d449c770420e64d8b327c1667989e9a92fa614299490ea1ac44c8f0ee1ccd712331cb08cf206378328d70d71c41acbb13625c5249f1494ad1709f0ee26c6983891e25c58ccf30cab04f8512ec186be84f4bb45c58c5b2ac2ac6f08a2c63a8a08e61f42ecb094927a654909a54cc19c428735448784f8fe1762c855861819ce708a8faa245c8792e0e621e36c672425443e92309f44c36ccb10625c958a0a162ec19d0308530cb3098b522ac61b3206196e6d8f324240c164cf0ee23c2ace70e719ea0855a1a22e19c6783390a6140ed132921f5a90cf1cc43c39c971d51b0478e71842084919e16445c9f16e292544379415f46180d061084154154e719e19c378d70552ac148b325c2ac3f83aba8398970ce1bc87825c210ab5a49f10f164228108fa0c23a89086145c27c7f4fc9508f1ae32c9f8d318e20ca394f11743c45c798d710651ccf0b30ca4b88f39cb69d52ca36cb087729e12e678cb0ab26c858d318e5d4419475042149f06784f25e17c4789513627cb090a1fc8787312e31c658e70a65b96905b90a362878d327e39ca388330c35c21435cab16627ca4a2e16e618d310622c4b9761141762d8732d25444f81a1f493))))
(br 85
(k 9 36 0x49c8d90616c3889711e634999370ee23609e8f95b12e22c9b93d39c4fc49c07d1f14e07e4d8b1b025b41cc9f0fe24e4cc98b1624eab8c5a7a7383fa2627e848a34acb8897889a4e4cc5187711625c8f91b33c27d3b0b7a4e5aca59532e26049d91325e31c8c9310cc8621c439c612269e84fa6618ea8895a368180cf1acdb49c3994b10d47c5185b92e29c44cb998e4ec3ea7222640c5b92748c1ac73881a4e4ec8492316e46d1703f84f54d2a29f87389e52caba5656c47d671275bcb893b2461ce8b94307a0bc2f8a199e44c5449f11e28c4b9861274ac3084fa06256b89092fc4bca5863abe434a695b11655c31d1f2a619e9b86791f21a938b712e46d0b1131362269b89ba0626261889a8648c4587112e1ac4789b9b656c9591b34c0e63385f91627e2c6a886733e2ca9c82926e23c22c7124e1066383388b2fd1313f09f4cc4d87714e49c8c94928636d2b03ea264ac9706721628c6b2ae4cc0e9692ca63cbd96f26e58c9789514649cad9532da18ca1ae64ec0684597e4fc279492321dc958a747c266ba96d2d24fcb281e92e28c28d270920fc2886913d2143e9512725f4a4a1217d4bc4ac9e94927c479192a626c3587734c27222c3595334ca196d08b4241ad2718e8b8938672a224e4591739cd702dd312da26c148d729644cb78e649c26647cd70fa5b4b792322652c939512365184a8852a2358998b62368b84d8de24e4c41257d09a0948b93e14646cb515340c1d42628f90a1bc2153d11f1a417c7113e0a48b07109f13d5951f30c4ac47c959ce2dc7f07386b27c8586f0afa626b95122e44cb6a861165cc3b8b523c1bc5b46b93e23cd313110b644918c314946c8b95128647cbf095a6e49c8991b36cf3)
(br 99
(k 7 23 0x428672d65389ba620ceab9272961361c48692342c9f853d4746c1368194124e21c9194a0863f91f12e15151c939632124fc4f91f28c14e818a32166785289b44c44cbf1130e220c8b92323e46c8b07b10f294e710b2dc44d3915107e5943f9430ee23c988a709bac627a97a062de9385a92e16a7383a84d12e1642f8a742c232339ae28251887a361c4db)
(br 134
(k 8 26 0x266a0a264c49d96d16a4bc3084c5130c24bd5710b33c33d6314e27e61885a4e52c36c93a3616e91841895aa24c46b89f0fe186939ce2368f859473a8247d69147124226459632a252c9f9b50e747c43a722821b61ce98a368c8a385448330c6b94b27227c9d933146a4844d2b45c30c39d2b23e29e678a79132662568d96d05f52c524a32625b8164b727252c9996311f39d170b70cf46c9896f11e6d84c4b716a4f8c8851a36124478872865dcab94f2fc0b74dd2b22e27c6191f11e1842569f9ce16e5a8db19e27e26cbf1fcf3)
(k 9 38 0x27e12b29e4fc938872864ec3d85b09626c8b98629e4ec4d92722e5ccb184585b94b2065b4734c4f304d8c32dd1311f11685aa6216848266959511162a69892307f44c4cd2f10f42cb728624c8192736c3cc6185ba1e42c819462a62566d8d725c2d467043c6b4fc33835916424bf0b533c116528590ee42c23c9b19e45c519a616e0ea338bf03221c6d86909a4f8ad94f23e39c3d8db29c12323245ca696a39c8f07996a678529ae11e3484f90a17c3e87108f2544b8698d717e4990b1461641fc9888f17e4649792308f44c4fce724e2548b83f10b1e62542691717e39c9f03b8e64989f89b1243cd0f10f51c4b96e01655b34cc7a1e25e818a316e47c939231ce45c5f94e10b0d74ec8b87f11e1ecd327e52c93827cd340ca984e50f22e4243385f1365a91f05f93e798930b50ce35c424a725451c4b92f23ea88819160ce51c49c9894643c8c92f23e1e63990912e5b83885b8b29185188b11e1fc1f87b1360f66794712e1466990344c22c34ca329424e9f9ce2b86783e83b09216c2184793143c3392f24622c858972dc9390307339cc38679a629cdb4dc5290316e5fc4b82dc832860f53139c295270675bca594110e4ec9186b0f623e4982f2e61d439c9b2be4dc26d2f1462564c42dd2736c36d4f08317c5a82d52b1465f85b91e1b68983aa2e1466785f92b34c51d0b0959a60a74c44399e25c4ccc30e7594a391f0d32fc33d0b0cf1465b814473a6230c5f8712ca2b669af2043946698631862544783b9ceb684ac1e97511e5b4b736c2dd4f14d1a62dc524bd99e2566d9814644646194a8788991f16525647c2fa288674c44ad5122655cb71a6262644bf0b745c47d0f05ba82524958bf1235bc8991f14959428cbcaa26656d3cd1b))))))))
(br 154
(br 137
(br 107
(k 8 27 0x1a747ca389dad257c9b95125e33c9c96b022d1f5749c95106c8f69795e2c65184ca0648436c54cb59371eca691f2c29381fc93b0640c638a32a233c611271bc1ecbb0ab12a324b585295a2cc2acbb19e2e49108b2ba61cbb9671264f49d9432de2eca392f26e19ca892142c17e6784fcbf24e1b42c8b921a489912c23e815b5bc6d88318ebc8b91792fc569321b23f84dccf1663e8b9a8e1725346386742c47cbb13c47c678720ab2c29395f2a624ea387d0bb2065f85750b2ca51cc591624ca18aea5e4e466c65a7e1394bd5b2a21c1544a3903196644b288b30e54d3d0a9af290a8210b2645d99513e4eca692f1264f451d5117240d2b0bb1222e49b9a629a0cb2ca558b94f4d08afb4e2dcd493915f434c08771662bc0eea89672b6254a1afa30a24ebe95a3065cd9114758457c5596f4ac2ac978810774344c89115f2c2298b316149c585672562b4c89b12864f5410b734d33)
(br 121
(k 8 21 0x9392a30c4c9b250cc31b622c3e8b953c3646b02d4b742c4089a27e2ac3988121a5bc1c8c21b23a89f24e5850b23650ca68390ea5bca394b4dc4dca592626e489512b64f459d2102fc9f0bf2ccb512753c24cb495e3425cc5691b60c4c84c96e1329e85a89909e2043b8911842bc8b14709f49c5b8812366181c861b065a4d79371225ccd947c1326c8f613d48411e5688149c4f56316124e5d8908e62c29884f5372a2a08518bb434578254bf04a96e2ec488ee2cc2d4a09912b42cd6b05793219db309526c16a5f92e0b54dc5314730c5cc2b56113693a3615d544b594b1760e45a8ae9024f4488352e417647864527204b19392962e4ad93d2a21cc868a095ea799e26e19c5c95b2f64e4a896f2362bd2b)
(k 9 29 0xa092f16125ea3a364c92f12f27c7713725434c9132e67842c4c8b733c9b867a822d49b14126e57c34d472a618447a7a1465689789b85ca8e25428c9115a2dc27c6733c34d433529f85fcbb3645044c9692e62e45d94b49c25e57cd32cc1464c98e1661ec5da9e0b758c638a347c2dc3ab3613753cad83ea825fc639922e69c89b8478631661764f8a312a6787315626e3494f3364e43884c93d29e5c8d915a3249391f18e5f84f9160b1176698bf2361a4528951562b4cd9392a6364648b729e47c6398624c17e31c4354713f4dd0b2664e4cb10b25e46ca589326653c619271b29582662dc8da5e20ca693b2c4568c904ca169383598e30e23cae95b26657cb99391d44a8579262ec4884c56f2c234cc89870e65a4a09211731a64fcb092158c4e53314f4342ac6f16357c4e49114346c5ac4c54109527d3707711b4dc7d09b10d4e4b08ad95a9384e4932ca19cad9616a42d4379761a52644789b9223084b8770ce5046391b07d4bc4cca08c26499e6d8a882cd2f17e53cd929623c9f8cb27657c6d8d306c8a7aa2568a31562fc1f4a897203951c5684d0e62ac4085c98e5a83b8a3a4eb284899267849d770bb51ca88db56c56ca38a398e4c44795e08f5844691b13228c4d8b311624c122679862aca98db1965882645697f0c22e4c72a26446193f15e52c33d212be2fc45a7a0b0a8e679430e666c6d8cb1922ad331274ac2ac648db4dd03)))
(br 121
(br 147
(k 8 26 0x30a364bc94d12a8f8299b2558b998523c3646115f23e39c752ac738d72761ecd494b28236d9708f94d5e43c8af2cc3651b0a5af2678a68cf2e44d80b715ca5af258cb7a6e26c5c8c31b64e54f0be979364de85993e53c3e84f8fe33c0aea788b392694de8cf0fa47d3711b5d45c9894c453c8113132e11e2f29b8b953c5757314f61457d6f0c35a49cb6a13130a46c574ad47c2d4b92ca5d847cb2aa62d4d493b28252c47c6717633c5c96f6840ee8f8558fe1ec1c9671661e4b789b15a50433d1b1762059113928222c2d59110246c9b8b94ac4dcbc8af2de2ca958a512b30c408b91765745aac20b558447d1b04d2e40ee4ad1f1b252d652dea385d5531766a4bf8b1a9a1e4ae93b28e52c4d94f172204a09614cc2c64c4598830eec397515e584a9859a36204558c33424ac9983f899a9e2b49588147d49)
(k 9 29 0x26642c4cd3b21e364c094919616316e1cc6985c93225ccf21e5bc9f87f13e32c4793d1ae9b8bb29e19e53c57cbe8e714f434559370ce4e41e50f0cf46c35d2124443c5456f16ecc88587f60c172b78bb0ee22ca99332d22ac8d95e0a54346b8af15a2e49e8459ce46c8796926e2ad3f06b8e728e2b4b389e4f42b5370499ae39cab0618f21cc3909304f53c3593321609e4c94916a5c84688b2ec6bc28c8db3240827a11b0630cd90999ae28c4cccb19253c3e8b31861ce1fca396710e5a90f0ad33c134b9245631512a659ca69391c139a869493022caaf8c4b52156308beb421d44b90f2d213929eb191b2de6c93d13d4dc544c2ae6574c8aae8f8a08ab2422d4a79331634349b01b65947392651cc794d4cca98af9b2a79412d25cc8593d14625c9b85445994932230c578b953d0309352c698ab236958574a789b15e5849e867a069f8be98758c6985797659c2ed4114351c9d88fb422c6af89fa6e2be6855710b52c9584c9872822829b9571664ac5da3627e2a6738cf20619ea18a18f6362af8d311f29e50d570b94eca58ab8e746c9583a9634dc8b15329a51c9d95f26e574d894313740ca58b5a5633c26473a360ab1660d4912c223435c518c22bc234b7504d905d9ce2bc4a89f15a1f44c84099e50cc30d329e584598598fa2dc4a86111e1fc6c8b0a6e2c25d9a10ad23633c8f98687a6221a26e8f94f2ae988b70c32b41288db02584a396f27a1fc5a99e2ac4c4b908f40c0a6a368f937296584ab94127a9892611b26e26ea08ba932989430ba94f4c50d2c21e42e53d3165a50b13f13414625d1f2066b88fa5621a1cd650712ec1765d46592b47c664af2ce1ecc193d2be504b093729655c81aa21764349f8cf0e64dca0992484bf))
(br 156
(k 5 18 0xab25650c4d8753025dca795319627e87858a1a256a88b309336c47cc729634c47d3b)
(br 129
(br 153
(k 5 11 0x9f35c49cb919630c39d3d27650c62ccf25e24e5593f)
(br 149
(k 6 16 0x2d69ea62738a7a8651c97951216156b78939664ec578859a61669b8cb1370b942c3085ca7a5046c8bf09257c2e48115f2942e4e70e72ecd7)
(br 155
(k 7 18 0x18b39cd72625850b13146c61d3b17957c2654b15e18e6d84c8d9236ad82ace70db43cb113121e5a8b08988c758d4716328e5a52f29212f0fa34ca4961166b193b1ae61d5106dac69e86b8e70b11b657d3d15649c658d318e5f4b494117e2d521)
(k 9 47 0x2ba2a6574c18c253c23cb12fe4fc85a169788b15e30c6d91b306216a79772a621c29e858c75f454d2713d39ca0873b361725988593d2ec42c69d4335c2de46c858871ce54cc5a86d083a94f2a65aaba1775bca096b55d994c457581181164a392132a15309f4fca58b523617e59aba504c09472c62ba2fa2f636c31d0b57463d9b16f51d310b96b48d8beaa6604bba864841b2ae94749c1632fa1728790b4c4a5aba6b54f17d2362e4a99a55ac1322c46993f1726dca788b18660cb597f32e52d6311eca831c5ca5e52cb790f27eafaf212f654c0b82059053a7a29e8585c9622acd095a65453d8109eafe7388d97614f42d27574a08c92ee57c90b220a5a621434c4bc94b27e54c6448f43cca81a90b5f45f5812be5cc9091b28eaeb6a14f2e65f57923655cc89816a45758914f09798353d311624fc4f4b92fa0c753ccd9872ba4f56b09e98e42cbeaae35c1831b6878bb15e2d4408cf4c49393f17218323c538c92d658893b222ba858ab5bc58d5f23654d75027a8791e51d312362ea39ca597332a5f4d498b2be55c939633026446498e24e559215344bc54c5ca9e30cc8957614b48342b98af2f62d44d8bb23636c9394d2a6286739470a735ccd8c3956162be8a3b0624e598c310f28e42d4f4c421e49c9f8d310e60c5c8ab0c32b531236156188268a229ebe869192bc99109e8812f2144348712545a8c9504b48a1a4257d61031d474c46b84594a65453d5f14730c6d8af27e2fc5599618e29e73aa25941862c61726b85714623c5cd471614f43d8bb33ca6851ce750c6d85ca163065355308f29ed88a396150436a9f97529a5cc730b952c2ba9f92746d312a25a45bd2132a57d5b15b098af25d4d6ade50caf9533225f4c29612ee5a4b29515240d7322ae97f1226045bd5715d42c568bb2c234c458af15646c4f5632a632230ea795715e6d45591b2a662d4d0d766c43d474c4c294927e544909272b657d3b))))
(br 133
(br 107
(k 8 25 0x504c71022e53112e24c398a7a660ce5d50d2b6534575432764f453cb798930a2e4959432b697895aae0aaa392112b282a88ab886a9e06753d2726224ea981552731c19c7d0ab29c0a0a4e98956534c09772b61f49d93329eae898a8e18e908a7aa2b98b19415a425c53cbb09754c2b8868fe1763982a972156218156ae927264c747c5dca7a6e09947c558c72c256c5cd4714f4ec47c7f05da3e5843f8ab4ac31c9f0b933c485410c74dc31d310b9a561bc9d8cf16e9985597e18e4ac599331332768694f2fa24451d311652e433c40a821669ba4e4584c4a795358c2651f09919c2e4a9a562cc9b86396329c3ea1e25e5042e53328e4ecae93713d4c44c4bf0b9484d3)
(k 9 28 0x46c6595705599e5a46495721ec296f0cb31c47cb924eb18b332211b1968fa762a24fca595326cb08538cf11b2cca095b08352c52d2f0a72ac45865899116166a098e21e4bca6b5225c4fca586113e4f4a696e54c21e9e97d47c534a094b1669388798716ecda620ee2829793f1676a4cd9812ee54c5996127625c5b9272962450d25614e14e264a0a6249c9e92b4dc45a4e1166489715a574a895716347c598731264849993d25e52ccd92b2a616e87887a6ea78ab94f13e26c999411434bc9885ca9632455cab14f49c29a6793d28252c49b5266c4b84c51b43c43c5c98e29c9597621e23e9b92125646c99a8e23633d835844c95b50c8f88da9a9895111b4ec2c6a19813364ecab13f484999691332e68688f97630ea5867a8219ea7820d6321a53c59a4e0826a44886727e5bc9d991166584a790f55c958b719251cc30a98b0a6e2ac458b928e9899b05693d23e53c4f9474c4c30b95dc51d0d1924845045ca4e4ac6397e15b29c5595327625cc589f19e2ae598bf0cf4346592109fa628d8879612ae5a4a896530a4f4a092b4dcd30a784c92f2dd0d07f33c2d50f098a6e398bb16710f4dc659652ae544c290d46c43c19ca727e544c9053a1ab1895895a1ea989ba860e69e82645aa624844dd2731cdb))
(br 105
(k 6 21 0x16f50ca1a7a2c461a765ac3f867a8e2365d86785fa865aa6254c61d2b04096e9986909903aa565e4a193b4ccd713d5950f21a484ad951)
(br 115
(k 9 27 0x1860b18cb53ca6a3ea989e88f65454d2119e2a25c85289f2ae1ecc70b928c4d831c479a72be878b799622c579752f24fcad9531729894b05c93147c438bf1365bca586715e9790d26e0932d429ca313623e3e9412ce17222c478bb14136428d1f4c40eeb1986176b08af9961735e4619671623643d96b0fa26ca09a929655cae9616542ec6797e1630cb57c771366e4ca8ca8b92be648abac22fd0d0d3951286594870d39512a65dabe958af92b19e50ca48af2ce585330cf02ed312c4bca3e26c58c951312f26c830d1f5442c53319251c349375351b0910bb1029594328222c3e88f21a4dcd70998b9122a89812ba4dc3e9212de32c5193f12e31c176398eac2a662c4254b52de116568b994e5245c8cf0398be20c539225856311e12b1ccbf27e8d84ac8da3e23c418bf11b29ca089f9b24f48716326c4cc6795e2e626c3e96118e59c979371965042368f90d3125e56315a4844c53f15b52c9eb520710e6434244cb165604478b994664450d6917354d1f30c58c9993e2662b4d389f1462565b9691335749093f11e31e54caf996256bf86198ec584cc908459025d8a31962e43e8672de4fc4b9ae55895931065933286b1a366d85289f16e22c578bf1621868687d13352ca686852b1333645a8c31722bc5887d153434ae93f2ac56c9b2de266a38c711e5e42ec17e66cbb54c9f8a69b22b6a59490fa504186a6a8e8d86188d89e5843d94b1562fca08d728c2569988b0c2204ae9411865bca3855a1a21c54c752f226c5f8d918e23c518fe2962b45f99e0d928d370d736d27)
(k 8 34 0x29c55aa2504b594325e364039ac628c64a366dade27c5453b16526d3717626e4088313723c2cd2133c33cc32ce54c28698a7a26e6584c9ae27a9595b024cbfaa659c588a718632c6791b2964fca1a1e0554ac812769986191b14ea3810230c3e84a9668d87711b124418ab97635ccf0a315c9e96f2a64ac6589f11e8f8599331ae4acb909b96f17651c5c93d11e32d312fc14347ca696f2ee13e46c8f8b311ec38bb187364a592f43c5587f0d2324468b917e2949095319635cc70408991b66b85ba3e5e45893d14e2fc36cc7296276a189f13130c5c94753c8684ad0f1862ec4790d17e31d27))))))))
(br 90
(br 88
(br 144
(k 6 17 0x2feae9592c6654a69610fa0eea384dc910ab26e8fb0a0744dc9b11f08f5843e81109b1340e9e62ba5e45e5a53523a840c8d9b52de56ca393715eb091f33a2452b161294e0939)
(br 64
(k 7 20 0x36c7395d21a2ec9784799e11ea182c2a188f4c4832d21ceac96530a21e2ec9996326e1f4a68db53c23cf310f12e33d0b1370b1a6eb0aa245c1e65648b93129ea681d21e1ce659652a28f886898ac254cab91b2ca36c918678db0fe25c69a6e262978678db49c4c50313107423ccb0d345d1307d10b11324e7984f9b60b48b96f0899e634c6b083294b720639c3f8970830752b)
(k 9 35 0x9140c8787328651cc291f26e1f46983cd1f1372f2998e72b21614cd5d0db1ce9783ea4615704144c438575945d89f36a5644c97925e23dc10db4649d80b54f2766d4b0aeaa8820c2ac7d21e5453f30a26c3b82ad1f15146d3b13b51c10616a665f446c0c255a4eb088f89223e46c4f93211f24e56c999830c2799191764784588190f0ae27c7d0ab36c14c3581f43126cab9e619e36c27d4f0c21c8478920ea4c88994f0cf3cc414dc1dc5d8f36d4cc94313e11347c938fa22d7904214f4dc3d1a623ea881aaa60ae1687315626e248189191d44dd852c62f2ac9811a501449d331370cf44c4118d4ec9153454430873841092044b29371d4b094a23223c8d8e72166747984654d53c2bd1313b21e39879b8228ea988991913e5d4b283b58c584658d31b65f4979232c65444ccf32ca39c85ab221623d9111947c7915130224421ea691b7045283a8221e40e97d1672a21e48d8520d41ad9d1612a249c9d96f10e4bc4ed472b610ece8fa2a2ba84dd515a45349b90f1968c81f58b2cec88a6a1606b29ea689f27642c8796f33a4651f4ac24423ea88e72c6044750f22a2c69a93220eab08490fa114ea9c534a65439d7d43417409ba9a3e96913253ca3b0a50ca895d14a3223a88228e544ac94f11e5f4c28391221259d1331e44cd534e427caf97d0f25845d9233020ea488a5a3e0eaab98d0914ec42ca52a617421634c2788b15e5855d09b39c574cf13e0491762444daba5586da7254c2eb6a4dc4dcb1961564959470af099a1e49d1b1865847395311b21e5d87d0d351c1968da3e09f39c8f10f1b546c618bb26636cb98991066783e89b21644c8184183558c658d32ad4d08591b26e185b512212273961256564a3a1a17349c999611a624c39d2308f0790e659c499635850309346c5d855a5611e8f89f94f23e65834c772324ac9193b2ae53cb08670cb47c6184f28e40cac89f19e36d0f5d531)))
(br 92
(k 9 33 0xbf0bf33c8591b0bb14c428b315608f13314c5f85b1331ec358bb3cc518598cf09216d0b12b2ac310b31048c8238851942cc679190f3256a485d9ce4890b2264848c88faa20824d8ba165214ab1490cf1747d048848aa22e97e2a2ca89a07d2448c827e4f8ab2444d0543b88b08f82197642c9f1662bc2fccf0ee09f9224fa622164587393628c510b8a9a214908baa6220c4585108425c7388f0ee2fc4d85a0cf25e23c9896628c1491909221c4d88a062214690a890a0f6288772264c48790b1462bc5f91924222c2a8692b44c444ccf26410a858e731c4dc5d93b03144cba95923242c98a0615626449898a1e146859a606229242835166434b09592ba1543287d09325643c7388712e2fc4f872064248690a4aca8f87f10908992b21551104e28c6b6a1515f5210cf2b4104bb0424645f531094046c9139d652faa490b1a64348c9952c2484ae8c7165214a695103e93e4ec85843cb331a678d31461c80e4e72ac34c39d6508433c2d15a1ce1ce2688a538be88f9ce23e7985d8f35241150d3221665955909f5342cd2314f27e4dc9787d14642ca68b34ac93884a2e2a26390f20634c9090219e29c5186796619e858bb1a6074208bf0f30bb53c204e71131bb46c8f99e29d5113611e39cad0e731c1064c84a10234856a4246454427cbf0ce40c7381d08226c638a719e4649095d1761545689a4c411)
(br 76
(k 9 22 0x98a6e4acae8971564bc9389521a09a1e6458610e72043a8a317e27c5449511b1563b843c7f20c24d4d2168f8ae93628223e5f9272ba4bc8b9393225349889544c1a65fa060d60fe8789f286434db2320933cc1267395a46430c7706128c4d873a062bc898739b6061254250db25c2ac6d8ea1366984990612a4f846cdb25e40ca78c315626c8689f2863cd0b4cc58c8f90d09b36ca394d1135442f88f23220cc704d0834647990b2de46c9b94d15728e14a363cc8190b272102898478fe23e418db1994c4ad04d1751d48ca1a2ca1065684a10247c2385690609a4596f0524346b1650692b49888c8f213cb711f2321a44284189a23c98ae618636c8990b16540c1047f17926240d5b11f53c42d0d05209a2446191e3b8262a393944cb188b1b642c7990f22e094d304cd490914e4a7aca654a082908da3e5455d0a489abc826a1a4649883a29e31ca8889a8e534a4841a862068c86b23e1064093721e3083b869a364bca792728628c7388d92f40c22c9f09e20c868f32fc1848d90d17d3cca389f30a2b440939254cf)
(br 18
(k 0 0 0x0)
(br 72
(br 58
(k 9 26 0xa50cb05b2c65588715d4e4a892139c8988f90f17e79873a0621e6982095325614e869592a2484db175175134409216a42f28790346426223e559536d54d0a717e27c698db11f43c39d17196a485389397653c29253a3e6d4bc90b2b223c89aca05c4b319cb791703b24ca186b06768429d650d21ec4648f46c8989f049a3629cbf156204cf19ea4a9233d8d332604e29411ce67433c8f10b32c4cc9b2a22fc29d471a92c64ecac94924c6d4678cb47c909192620db634c0a9a9b89b8a99260cb4cc4590b2ac4092169411b4dc2ad2725ebc89ba8236c4d8bc91f4cc9c89bb825445452b053d2b0db0d34cc9591f4dd6511b57447d5b1a5256a388fa722c6b89b9312312a89a152424ea695d2e24ac49d412b24850b1794c444d190226678ce9884d88c9372cc349531562fca8a9a14e7388c9a64ac49d6510f1ce8f88f99623e24cf315d4844c5396d48682ccf311f42c699130a71ce868a49b64c42265999e19e47c8b9532a28c842d1b0b333c289412a2564899171e614e738bf2de34c3f89b13e2e8538559e647aea3286791929a47c535a9242204478b2af2232ac90d6545e48c87717e6a49593715d4c46058d14d09f5442ec8fa924c419c4cc559967385f90b1ec13e5d8e72624785989322634c5599e1568c83d8cb0ce6daea028a790f36212b236a48aca3e44cb89813326d56514934cd086791f5442929b89b23654c6989f51c7050d32a127594979b1312484ac91f42c4acb289b29e4849c9d12b2604c499d11f13967465165664505c532a434d0b52089a9a9b88fa92544ac89797e12e939211994c446c8f1516546d58d21a3764d847c9354c594ab5e4535190f311f262678d31962266d8a493623ea984d95626239c8f9992c651ca88d332a209195747d)
(br 38
(k 9 30 0x15111f034879a4e9b9472a210f4dd1f03923c47c4baa6b28b1976a48b28a219e5451304b8c321629c67867956b28393a2124175a10c26343e88219d4ddc509591f246b295166444d31089aa24e5b50db4645d45d551242ca8594ab2264655d149030c49a92664bb87658c5257327e44c144175490ee54c4113f47d65187624175a11494c45950b2e2292ae9b52321b61b6538ad136292558a492642c28b1a4845e4a49191b6a8a36434d497e2e8a719e184349a12ca36c6991720643cb8b0a5049593933a634ba824c598bb3cc348cf15950c166678ab4dc53853c5d36c4ad031a6a483495d2ea2f2a8a2617e33cb290322e6348793914427c99834a9286846c939b15e4979172ba0cb1764bd5947c879710425d49c98d7145d4bca162f253c7392722e33c349d921e4acc09752e25949c9a96d429c46ce72a627c869c526e2ac0a2da99e98826633d411a60e446d0b1065448f8f35e4879a12ea5c49595d6557d)
(k 9 29 0x5d0bb44c2fc8ca9a19cb192f2b2074a89210a22b44645d2fa4dccf09b97e799530cf39c46c5353743d791416844dd651371ce5449084793e0e7236bc99629a559a12ca17e8993947c1b68c99d1044083487d2ca29c4dcb30b332c699031b615a5588f88f176409a111f5448ca922921020bf46c6d8930fa5dd49594362b29b533234d534ac54447c53c9f21e51d371512b4d284aaea29e0756514d574a1855a26484a98812568581fce718654419ccf0e72568f9470cf23c2ccf313126e698698e72ec4dc678e743c47c858cf1765f823c4a9564084d87389529c32c93076292408b30ab464338d30d344c79839d1f2320ba98a1e12619e538831766d86791f21e5c50b073a921a44aa2e14a23e598951ce49c4d8831865f80ca39d7519e0ed3127651cca9852ca50c89b422ba90829c79b7623c528bf1ce20c4090b342a8a3610f12a2ac818db2265d8a897e23e3f90b22e46469aa63083084bd4924e739312660bf5450b0e736cc28d322e504185952724650d)))
(br 188
(k 0 0 0x0)
(br 64
(k 9 27 0xb32eca98ab32e47c4f8a6a8e36c4c5432d20cf36d131913ccb988f8db484584d31694dc58473a5643412628ccf2ea1465d8a50679064dc8995d11e67953106298c71ce2666586593724e45c31d130cf27c771d414928ca09a51569883a19e44c4ccf316e5648ba1a09319634c7503aa383b8bb21ac284c54d10f1dd1f11f28e29439c4cc5999e47c750e70ee5d829b0a10a3d85e0ea0ea8f91712e31c3f8738412eca39850440eaa484fa9a584ca98503a5bca095b0a52dcbea56c68a08a0ae647c9b97d3521f4b4823e3b95b1a54dc75534a194f0c74841d52b30a5650b06729209f6448d94f18e4dc14a9a5f486895b0a2eaa09590e415947ce49992c2484a1b4a42cca95a26e52421630ca388f2cea6a1e1a68b85844f8a0a4e25d1329e6144dcdb22e0a4a48b1a1e6786591311e24e8198e2c29185d8cf39c49d5d067b2215629e658498fa20c479372362cd4913744cab9993028f847c568771062cc248db20633d495656512a058537382b195a20c524bb28e6d49f94d2ba5d4a79592824ec5252f08fac62cd2b12b34c39cdb13713f26e53c33d7d2ca5d4abac248c9592f19647d1317514930a4acf313b584daa1a07747c39ccf31c1854bccf29a4dc3b8c742d51)
(k 9 27 0x1b61b653819636ca715a2553339c4dc46c7d3cc36d19065a663f8818f323c89899a1a21c27c738610ee2541d4a714a4651f0959e6126868db2cc2bc5691b21e2545390313e5f822e9992640cc309ba8e29424ce722663829c4793b2621844592f075295330a72dc3f95110f3cca987321a2fc23d0322669836cc723e4345b8a71b52944a96919159454d2b15a21aa88c88953cc0db4c4752a24f8a8a6e18e1455942c1371746388308a29c7390b23e23ca490d2e24e55109a1a49891e34ca88f31b616c31ca723e42c27c585994dc51d1b09889a8681949f2722fd650fe11e1cc2d82685a12cb310a13127cad0a718e46c3d91f21a5c4879912b22144189315aca85395e3a83ab1a1190e420c0371ec598830ce1ac6393e5c45f91e206568931d414d31c75232c8879a1a23e16527d3705a1f4ae88790b29cb899938a654595a12266d48689a0869063a89305d12c2287d15e2b5310c417d6d53111b54451031cb320636ca89131164993921a126418ad1e6208236329472063cc5793915a20c638ea5243b88f04fa622690e2ca20c12634d0f29ca792722e4346188da0639c8584b2a244c46cf31844e446c61254cf))))))))
(br 82
(br 186
(br 141
(k 7 26 0x9388119258d4939c2c9671662c46c93f29e31c9d9030f344caf961246226a0828e8f93f39c8999611f545190b126644cd321614e21e2ccd9095b4e8f88fa7e2be85899a460769d9410aea9e52c5f99b31a4ac9197129250419c8fa7e364cb0d944c5042fd0b40c2ec5893334c19653cbb31d3106b1e659d17)
(br 99
(k 8 32 0x25e40c3999115e57cb78bb11630c59d230e24253d15d04c9ae51d3143c0eeab94744c35cbf2a6226a589dac2013d4ecc5aba59ca728e5ac5f87110287a625e4b494b32c216364cb4fc44d65051c754c44f90f2a64fca593b49c16631653a1e28e5da6223c4ecd717e57cb69412d255c2ed2f2b2819530e2584bc85da2652cb293f24ea781e50352414135d1329e584a4aa22161325387f2d213b29d0f0d21c41dcd91132ec2ed0929e48ca494b1868f82cc6593f31652c8fa7a8b89393d324276878bb23e8c8819230cb47ce7)
(k 9 31 0x85a9e574a0832d7b4cc39d9b1864ed312ca19b39d2b1312ca50567073a566c895aa21cea48618349e6324c293b2a224627a79ade524a091e1e632caf14e1864989e89e9e68b847a264bc2de0fca38b727e21c5853b31639c2dcf32922c29383649994f584c2893a92164612b2408af22e2645389325e47cd70cb4645f82de5dac21cc488991864fc589492b2464578bf25e45c498a734c611e649c3f83d0990f62090b2b22fc2a8af10e0f339d6f10636a5d89f91a66444c738f323e49c9193b2ba5648c9491a4126578d91763a8899231863cc4911712a6585f8d714e39c45c670bb5248c9130624889e90b296464418594c89271166ba262445f87324630c630a31ce25c9394b2e258c9d8bb24630c3f8cb1c435cb309516f2ec4b85d8e623c9189b08b2cc2de6ba1632c81091176204d30858af90b364388b4a4e6b87f15e34cb89091863cc364e72b2524539192462fd610710d745c4d86ba5642c979270fe29c618732462ec5f9925585390f29e22c4995b282524a89192c620c2652b22627c698d717e17e858b31763243c8589028189d94122e49c9f81d47151c45cb0a66266c8889af253c4cc43c2ece71a624c649474aca790352435c2a28f9ce8c89189323c504619332f24bc8794f12b45cd905bd49166958f32e62fc6188f11f51c658408b2604848849a61c4b097920642c6c9232264fd65099a76588899412322c49d96529e49d5d11f15f2268b87987662c9f94716252cc390f099abe43d632822963cc59ca0ade4ccb1a5623e4988991e23e8488f90f53c35c45d1f4ec44c61a321ae818498cb256244648bb2be164559131662bd2314f1561cd2f10f1e640c4788b962698698e71861e4478992fc48c5fa169e89995129e51cb08f3292232bc965216364a092756553)))
(br 178
(br 158
(k 9 26 0xb78c582bc4595a6b9b226c598791a6082588712922fe40ca74dc29266469a6e53c84ace2ec4cc8113721e62ccc95d2ae52c565392265b4a78849a6a9a2e1ae8589b8458d345c53887a160d6738af2064fc5bca9889ad61768b94115f42c7390313943cd710b4252b01666ca6e25c69a2e26e958710d92bc35d6f10616e28ce711729c15e95976256618b221622642cab21e53ca38a720654c54d1750c5bc1b23cc3899928252487a6e2bc3a9570b139c2cca70cb24c504c345c57d6121234c8f13f26e42cbf10b1532049b885a7e2ce62d030cb53c29d43038962478b78ab13f4dcf30cb26e61c9f943159584498bf13f29c5d9ce26e26e59ac691843d232165e4bf9631921ac5d8d722655c9c9090a750cc707f0c36cc5d8a715622e39cd72565dc0b440a261ae58d0b1a9272624c89492de58c459e60ab0fe574d72725bc3888b97e26e538b70f330c35cc90c939ce48618f32163c845c459ae4fc30ce731c6503f9e62ac408b129e30c61ce717e29c1e5170f343c31dc909b8f285b160fe31c398ab2bc39c5591e26630e658ab4251f)
(br 88
(k 7 23 0x8695315e21c59886996655510928f88694e14eb086591f4dc0e67996e11e1e69ba2e23e2569ca2626e93879a3604416e2c9912f2184b084588f23e5e4e70921e89ba1e21a46c399a61874dd5b09994f39c318c32044dd03)
(k 9 29 0x27cb3216998bf2de5b429d2710b2b4578b709139c39c9ba8e70435c39c6b8bf434848af0d240cbb11323c0959ce5d92218c599132168d9910e75841c4738bf04435c9993205594e6b8bf26e48c5b91b1761246584a09139c859862262168198e0712cc4194723623c4d96114e69844c4ac86a1626443886a2e6b90910d48c5691b07f25c2b49f02230c194b720623c9f8c709f1ae9b90215e35c35cbb18e2cc65893a161ce31c4f88f1c15bd0316148c45ca596708250c8599153c32e24e28699ac222e639ae53c9191b14f40d1311724e619b22560990d753c594dc50d531a623e9983169b95d12b4cc4c8b22acf30ec88fa6e52c3cd6d2e234c5946c35c9b93344c16499873a8629e4cc578ab0fe24d3743448d411412169f89f8dba6e05331629cd72be998c38c3156738859334342de6b8d92ec3250958427e8f8812064dc658c713f057932959ae1327389f90b30c4ad6121216135c2ac9321226e579032b25c469a662822262bd3315f48c228c318e5d8e2a888683a9ce4fc4ccd315a2bc26e8b8f20ca5b85d97e21a34909091053a669ba1e0ea1cc498b324e0888d8bf26417673992256618c71095444ac9b9e613f45c2043988f15f46c6483fa1a074e70a89ce1fc4ca6e09badad68912ce644c192b236798c7065a2e22c5390918625c4c86313f35c8793315a49a3e0874dc558958d74ccad95340c47c618cb0d21246984c9e61ce49853ac2082428b497612a9215636a4fda911708f36a9987713613256859a4649ca08af4dc2acc304147c648791091c41e69b96f24c1949f94e1174dd0f0ab1242124ac7709922c3c8492861644dca739c674b192705a1248494754c1e624cc59090b254c598eaa49991532ec29cd313723e52c8787116632c3a8a70f25245d8c331d39)))
(br 194
(br 158
(k 9 28 0x11e8b85785bd172ac4fa662c5632b24eca49910ab39c5f8af2ae4ac4f8b30ab30d1f055a3e45c999e611f2de798ab9630ca5dcac9ce2fcc88e60ab47d1929e2b60cb5b4a793b13e156818bb2c6b794348c484918b166419cbda8e15639d2f21605dade3cc2ed910fe48cab16632c8589f20440c5d8b112642ca39a60d319d0f11716e48c9c85e4ab96329e544559ae998afa2616e4cd0b0d70d742d2f14f14e5f8ab9471024ec209192168f8ac9570d7544b188117ea485591f10345cad999256624919b216e2920d935c3d89b21656c2dcab565332de6646988fa2e162818b329e2fcf310304fa3e6649c97b1922bcd71562fc5387b10326c40d2b095a6629ccb2127385dc6ca6655ca39632121ae9d92b21622e7998929e87a6e26625ca1847d3335c47d0b1861027986b9460628789996e322699190d74bc3f821c4c9ce57d2317e21e5786e51f0e2266ac91725e624cc9092e25e457a9e0c34cc47cf32262fc598d323c2044bc3cd1f5ed571371ce1644cd912929c8738c313335c878d32162ec5fa0616339c0c4f330e4ec898b321232c6990b0bb2dc8192317e1920826c9032bc3f95623e12a1fc55d1711e26c9c9e64bc47d0f16b2c695879a864ec4dc65a062562ec9311f4243ccd30b713755d1305ba1e8588b97e1a6598e6a98978d70a751c2b95723e27c5188b10f2064982cd1f44c15d1e4348825e4a499616342c6b1864244bcc397b2ae47c9ba2e246246858fe0cb50ce710b1c444c819760fe184a894f21e664619232123649783f95f26e7394920421e8f8a726e2ec61a722169087390f13740ccc92f17644d19053a3e2cc878af10e5c4a487f1b2464a793922e48c5d8c3324c7)
(k 8 24 0x15d1621b2a988ba6e5643cc5d95f25e5a44dd2321230c958a75444dc365132be564c70ae8d72be4bcaba3e63aa253c9399116254c99a160ab18e4dc6589ba5654d6d16f6449986139c4e5a91210b11735451f5e42c45755134c196a88d32564dd1b1370d714f4dc738c32bea89272125e4ac93358411b39c4ecd726e14ebc873a9e03b35d33272a88658c35642c4264af15f4cc264bf1767992725e45c272999a61622a27396117e22c6b90b14e124308690950d073ada4dcac92722e4ec544d7091aa246c8ba666851904dcd94e44091b2164acd0a1e21646ca38c71192bca98ab17629e899431066846c95f22e5ac3648caba2de99a062325a49584bc0452b39c9caa24dc40cae95921256c999796344dd0f16d3cd49))
(br 210
(br 158
(k 9 30 0x27e2762ecf347c4c857a561768986716611e5f849996057a664bc5992b3648f8bb27e6b8408b31e63c88fa161861863cd0f24244c91ac20fe47cb088f27615f2ec3f84713e4649f8b335c5848f8e62563388f9312561fc9194b18627c9f93342c585131264582da659623648992b25e2cc858bf08b2ed030e711754c50c659862fc89a1207f42c588711224648b82ec8b9312325e4b58651e61fc3c9aea9847a5e2bc30d0317e2644991334c43c6b8d329c35c2ce2b25258d3cc8b19624c8c97b136bca6652c9792b2da23e5385ba1666435d8708b21c598479a61ce4cc59a0613340caf0aca66878698afa66898859030e65ec919131e652c8f9212c29d82cc818699621968f9231ce1a64fcf3133365592262a6909471795249593b2da1b2bd94b45c55c23e538d72264897e14e4cc44d0b2645e447d0b425370ab91714e4dc4c8afa6623c978a32de266b18409a63229f9ae30c818732462bc324bf0d321647c5f8b715e424cb0815843884cd172ce5bc8f96326e4bc578730d732c8494b2466c8458999921b25b8308fe2bc45cbb14b2cc2ecbf18634cf3019cbb1868f839a6252cc399925e2bc8c9212c24dc9f8990d940c9588f8736442ec4c8e232ce72ac4c48c8c395f26e8b9230cb0a9abe6b92f26e1a4bca1652c22d2110b4fc35c35c6ca2e5789191720673819c579b2878858a727e1dcb6840d3135c5f9170d944c8c94926e4c851ce721629ca493b22661842c3c8692f22bca491332d090c31c429cc49612f21843790f2124bc598af296464918bb2922f28b8c3324c7)
(k 9 32 0x1432a6624c099747c619574ecb8857ad25ac8492313224ebc853a7e1ae30c798d943c47c50c9fa16b78b6a2e10b4c52f10b21ea5845cf30ad2ec53a9225e28630c3b88b31a2ba8f8bf1ae27c2b4cb1e6989211594fce70ab1b2264b09212169585ad49162264879610a74c429d0b22e9b815618e4c8c33649388b15e9893f2265ac9b9172d25250313f1e635c1dd171ce5c50d13713229cb495927e16e589a612739c5689b2e64dca592f2464acb593b22e31c434d721e44c859031a6364ac85389398639ca593b21e186918d31022a68f92b12b45c4c445d0f4dc4355d2d646d6d048af29090951c4c426ea396246c558c72c21a4649a107935c4c881a9229230913061435190d71b50ab36a634d08ad226488d90c22a62c6c585bcab35c79822ce720449d0b1a643d310d91922bc20479232b0832c538934c4b88b328645c979132168d8899174355d13b2b2204b0a424acc09374cc574c692b33246c9f97121a5e46c96119142d95))
(k 9 28 0x1228f8d325e53c85957392684753524fcbc849d0b1a652c14342ccc9ae4bc45d330e634d1329e23c5a5032f239d4108f2c442c7392722e43c9193f3028d849d414dc5b5192e225e48c4dc44ca0885a6e6b8bb236b6815d0b2362ac4793327e6989dac22da8c88f9772c24cc8d9712ae5a4af93f2822668c897a9e35c799372127381a65ac8d861296da8812ba55c4dcf318639ca09995b49f9332c2c68b093b15f4bc9992336439c2bd3727631c8c8d71323826c93f26681aa20bb16240c6189314e50c5590b5b4c89412325846cab20c32c26644595714615e818a0a264645b857a3e478b31762c22bc818b32c691889a564bc23cd317e1570cb45cb99ae15a2bc990e62fc3f9231176649794118640c848a70b7a6658ccc9032324846592b39c27e6b9161026984596658caf92b27652d1f10e2cc24d130e740c5f840a2e1b26592108fac64888fa321b22ec4a8f3644204710f33225ecc90599e650c9d98725e9186b91334d8b2ac24624d612324bc8f91717629ca7a1e13f47c97a160711ce29ccb15a25c208991032bc9782ccb134c34c7996e14e55852cb704132d1f09594e52ca78b32c22bcbf0f31262fc6591f42c2ac42ccb2f627cd7059a0644c5890b0e22fc26422cb117e15491814a161ac498970e26986b9ce22e17e598d74ac42c87ac21ce42c879233245704cc599572c62dd5916b5848f84108b624a896235c4c90928240a6e0c8a1630c9195947c10242d1f2822accb0d25c435cd925e1844bc1e50b1642cc2ed2f22e25eb78d740c2162ca6e6645b4365032124fc22d710d710485b5212642c365030c230c65af212339c710e758445c818659ce8c808b42c8ba3e6b9920a0a166b90312339d2131d3d08b873835d17634bb0d732c8589916e2fc39cc309931c0828595b2f269a821e4da8b11e647d0d)))))
(br 178
(br 58
(br 86
(k 9 32 0x32c2c2a08bf3642ad170b22cc878a70879022acbb28e2c42665596142c29ca89b613246d6719e8d90316643cad9230d742c61d672d66a424e6790b2d2a084cd5106c50c42d830b35256d2a603cd4333d491a416667a2e19ea3834873a2e46d9f0db266604a892614f266a89172d2388a88a89162a2998a7069524c90e728661cb10cf1ce2826b9b209931a584c48532a24ac45a92a5a6e21e2c453867a2e545592ba13739cac89ba2e9c833624eb38625b400a82694d885912e1c4b498119636ca59b52b22c4b09335e41492048b8d729e59cda84591b5b4539ce5644dd0b21e1ce216a8932149264da9e6382c08b9b322463ccc90f31a453c958e21673cda90e726e29cb10cb18e265390c95e51f0545372ae25cb79531c405325651cb89ae59c5986f15e5bd332d6b082cd33256a795d22e31c22c4b88f2663644f96d49c2a2b09170b25bca99b52dae084c8c72363259110b48c4dcb113327e7051f0bb2162ae9b88f2c246c99b521a94dd3944c31c1e52311f42c9983c8c48a5a3ea49a9392504bc9993165dd3708f8f226eccaa623e388678cca6e36cb109922e9c81888f9491e46d90329e1c450c992824e563031dc11e4999912824e5130d8a6627c5894127e5c4539394ac26629c918e715e664678f2505611b12560c7264a4a3e40c3893903148ce495619e42c23cf318e0c71e4a788f35cbc9413253d)
(br 88
(k 8 22 0x919170f31562ec999632f29e8b7aa21961964ad6317623c54d4f47c27e8ba2629e1c43ea1a13e5984ccf333c4dc27251ccca2657440a2e434ad95314e544d305da9e8788788f9961bc538d30774dc4d85389b8698cb15e9e9e633c86a2eac891867a7a56444d392561f4db073953624ac94b2ae9b8ab16633cb1a7a44c14e27eac8e72c69e8ee104ce89bada1f44f54325681829ca79ce4f4bc87d2b2b086d93f16d39d1b0b1b5293881845cf32c61cc409911764f8605172f2236c889591747c5ad6109f61cae9332c673865a1e13349c958bb36c43cd31372e61669588f2862724ac9b1335846589708b47d131730cdb3e13c679bb31660d3723ea78665a92f24fcd296329e204c89332ea6c42ca7a2261e68f9271b62da8d9390878971ad2b16d34d5304e5172e653d6d2c246c29d275bd4d)
(k 9 30 0x11711f32c22e4f97622e9f8bc9b228c1764fa1623e938db0b304f966999270939568f8999b654447d2b059a3e388a30ab2ecd70b31e614949c3f94b1361bc5d96d27e0fe7991b1b65587b0ab28c818821661e4338d310e184388599ae1bc8d8a711e5bd0f079a6e24cb790d28e48c6d835d272062ec8f95646c9c9510db524c90a8a1a46c6586514623c9b9330fa27ce7113099a7a4e453d2713d2668f88da260bcb317616d3421b48b8bb2869393d2661bc539360e74cc49cf31a626e8d90352446d6f33c08b33ca892b24621d3721a51c9e849a3e25c324bb0ee1367389b8cf27c40c5d8d92ac22c2065588b0c25988f1c427c43cf31a62ea47ccf071544d887912622d0b13f23e1a6958b6a3648c9390d29cbf4f49593913e49c3891315654c498c726615e1f4cf0af53c2c86c91e1b2799430c726649c8994f43433c2bd1b133544919b60c740c2c9511163cca190d1b614e9387987d2ac4f88199e1b2899ae25614e3587d0e2364a30a75cc44c830b7a265e43e93921a4dc8791b11b21e3cccf20636c738830af1a64344b8831ce2aca70591842bca313e24c488ee1e60af1dc419ae8f835ca72365349386d8b25050b12706c946898799ce43c2ad0329e2924dc6393e15647ccf11f23c22c4fa2e09a3c8a392b21e3cd1b0ab1e621a738c727a40caf0a8a1646cd30859a618c558c724e5397e1ae4dc4f9024c961)))
(br 88
(k 0 0 0x0)
(br 66
(br 86
(k 8 27 0x9995347d632c25dd8505999e47d37137564b588f94e5055127e049a662ed2b40cd4867af243c0e51709149cae822cf30930ce489692a22568d88b97626e3c86b94e2568181c8c930c6386c53314e244819b6a485449b9431061a4a9a9e3cc618c72ee5648f89ba4e5750b1510d72a69590f11e574ac9172f26a4d908b0db04f19e5bce095727e6d4349ae28eae8bb0932dcb8a663cc618c723e45cd492744c5448f8a08f31b65ac8ba6e6a52307118618e4dce715e1b245949332116d489ba1e0e23ca721022ecb78c711e574e487f24629c1c9b10af524b49591b21e5910f30ab021a9e8594b1b139c8b8c708122c33c790e729c29cbb47c22c3c9b222e9c86715e1ce3cc3c91726e958539b629e819611b10821c4b191f11e2045c879122122618aca7236c36d0b15e5852306c8b722e27c85a6640c5794f1372c25749c86733251ca599e2567985798626657ce094b0e26a51f0d931c22d2344d3d)
(br 92
(k 8 24 0x2689724ca68532861370de9988994d26e8f95f35c23ea88af26e1368d9ce0ca15e8d8b31362acb088fa26534cf0991ce4ac89a4e1792a28991b42439c558cf1fc6382dd1334c4cc578f329646c4b895a2639c4aca491b0de23cbb0312646394712b0fe268a4a4e09a6789b45c47c3cc8fa664fc69ab22669189992b1ce51c5189b23619c41873976544918cf18e5389b9491922ac6395d2265645453319e8184dc6496329646c5193f54447cab16e40c5d85b9a626e434cf1360c935d6118e48c9395942c93264f3322564ae94f2be54ca189fa162ad732be1ac4d87b09254cb890b4cc2cc678592e257c4b95745c35c7f2961171e6999a621653889a061ae2ac2ad1f4ac45c958488a747cbb055885a666b89b15e6489983fa3e22cc38a7216564125372dc1768b8c92a658485869a6e91891847c9935cc70b1a563cca588f0ce26c358cf13314e5d8d8859102ac90939d3d)
(k 9 29 0x149256236318930f61cca88d92cc146618b22a25248105198648d3d033c53a925986f0b21884f49b14e2ccbc97613616409028d490ae1bc3387d0ca308a712e0c4312518491369e82a26e73836cb30a70b623e8d91330c698d70e41e64981953733c2103294e47c798cf0fa5bc9f85994623e5d93e22e36c9993f23644c859271a62926b84cd7910e57c8594f256a0a1a0d31e61766b87990b27e46c47a3e1c836a2633c4183f8ca26c7395608793358c5e4d34dc2f259afa26e5193f102544b78bca362365d95313739c868a221a47c798538db21a4dcab12b34c30c8305925c6b8611a433c8b90d04b966798679860fa7386f09329c0724dc89a36a69391634f43cd5308b92e36c738b199e558868e714e9f882282619672de6a4daa6651c30887a924e4499510a891b21e524c32728f8209b22169e85cd1f31c06b424858cf2ac3e8a310f46cbc93620636c738f3216a78798c71b634c8d89709f1f41f4af44c1865594f1a61646c86b07d2bd5315308f95e5589109a184859271b26b846c8792312227ca1881a2e34c5594e44c9388d8d729e244738f31366788da1614e8f8614413526ca6e0e730c8104fd6339cc897922e44c998679e652431cdb15e49c47cd74344acd492724617735d0b21219e42d130d7164c89490398fa48c9c949306184618e747c26c930d729c4181884fc7715e48c33cdb0d722c411731364f4a6af22fa6446da122e2a8840a925586b8db1b233c4182b94ea78a4855a6e4ac6c8592b629ab38b8aa20d287a361366383cccf09589a6b8c318e48c6d8e723e29c93a1a5b93224e134ae83b9272ba5f53327a54c47cbea9210b47c5308da668788f98639cc904991719e5988711e1dc2ac6f03930c28d0f02126c2cc324cf4f40e49b9ce38961)))
(br 160
(k 7 22 0x1ae85835a4e48cbc9490a49272c240889b92605330d204ab4822c4d45c4cd3d2723645e42da8d84d33c6db3242c5e5273629b96f21a5446193d026d815e53327248c9586b91b117104939b24fc378972661b46da6e6a446ccf11e5bc33d3d10b435c119d0d22469e88b86e4347119d27a434ba903256a489e95125627e54485a6e4f922085a6e5b4a88cf1634f44dc4124449cd713324e48c610fa1ce868c7322584a7)
(br 86
(k 9 30 0x15103f94f2da2e55122e6a487899a0623e6b8db0db09b46ccf163644545612042a23f8b223e34821d1f08711e368d70b2538a88790a26483ca7211f0a430ccf14e5748b9910d20883243f91f544638b919e25c1fc8b0f245cae8e20c620646c658db1ae14c812462929585108251c9c90b0e2488288390ae992389170942449994f046d4f545370f256434873a2e644ae9b20e20ab05157cb88910e2998c32da272b5879a4626ea788f13325c8d8c70d72fc818998d728e678a7822daf4cc5f9b52d65b49c8c718648c488dea8838a2e36c365a932289839db12461c4d098934e45cda82a6d89a1322b197735648da539262c6c48b0911e41b6b788b23c48c6d8ce1b229ca486d9496c4c715323e958799592be6246d90335653c9192b2260fe458d94dc14473a7258443c45b3219607933c8111766426c7113758c558390a22e46486f1163643653907929c290510872044b8590d23323884087122c364cc99e1263328f89b19e8b838a7229c454f40458530fe25c87a3e499e633c2ad0b18b30c539030ce36c9118e5853d08a0c347c710220941c89e9921228d8d8a4e2662dcd93025a579)
(k 9 30 0x920635446b88713e43c8b92324e2e48f830c5254921e8f87997240c6b8ba44c4d2462562c851146d8836d49574a683cd492ba44c29d271b648c8b8a4a66192618679466491714e39c658c31a65bca99515346c82d0b23082c8b919e29c6495d42c1e630c9190b302614cc9a913428ab24884503cd4d22654428c3d2460e68190b06308469857166498c90ce1c80f34fc9b95729643d1f1b209f4dc3b8b91a654c678492169988f14e4884cc8788f14e48a461229584512e5841ca7a1275242c83cd37364899a911e9c8a493d0cb29c6d86c84d0b646c4b8731a64e4848292c25584f4a71e40795244d174208110f6062128391a46381a43cc5f8349172ac479234f427c5d16d0ba9c89e99e364a889e8b210424c7d03399239c6785911e29c610a48ba3246d9130a242c2c8d943433c9e972488a318e0447f054c5c9371269e841030d791729e90d0821f45104d5249104227a1687b0921e49c87f1b20e44b84518e3682cd332464ac8fb4630c2ccbf0fe0dc698109725649390f1ce25c5182d27245c2e9220a48484507214471047ca78a717ea899904234c3f8b322e0943492621c4188b12e33cb711f2ba1968b85b845d1f093122998b74f414839117266a686f0fa312848999a62c227acca1660440c24c2696112228cd723648c638cf544b90221ce0b2678c211e292678308b261849cb336481))))))
(br 186
(br 92
(k 0 0 0x0)
(br 134
(k 8 30 0x14b33d5735cb328e3cc6593f0915442d6a893b2465c5c1052644b48244bf52429c591791a42cca78e21ce57844c858f32d25f885a3e5243cd1b09f4ac28ca726636c9914f0f2b082c24a9492cca396f13240855d131b66384592315e2fc6589f1b63cc1e84914e524116544e721632c698f3244b49762f25451914f12b5445993b216262584cf23e2c2bc8a793b2a251d5d266176979b12322a26d8d32c42c649c9f94b18e858bca3e5248cab214e648ea15432c4ac6b8995443656124e4bc8c9491e66857d0538f31ce33c698810caa497d0aa6d4d08d91628b995)
(br 74
(br 141
(k 8 25 0x39c7997b19658c8594b2322e69f8bf2fe49c53c9da8e8f9230bb4bc296a694727e53cce859166958bc95140c4ed710cf58416695a8210f2fc439630a724c818990f213617e578a32ce4ac818ab14d2ce1325584597e256a09ce3a82ac7514426417e5d92f15e43c539b24eca79032821648591a1e60cf19c498bf14e6c88d2124ccb310b32c5b81cc990f2618814c40ea798b72564bc988912824cc658799b2898248792c220404928248af25848b8eaa481663cc5d8cb18626531364919410c39414c52f2c24643cd132924ac2891724ebe86790b0751e47396714e15e658811514acdb)
(k 9 25 0x65ade28c45d1f2a24bc938710a0a624acbc9192ce53c8f94d39c28c61aa608154cd708f2fc2046904f91e4882041ae4094644cbb36c23c39c712bc19657840cbf23c308f202a17e30c8f24e45c8f8af33c4ac2c94d29243c939190af47c9892313e40c164c30a21844d8db19e4c81c8309260a6aa625c6d8670db424899511ce0853d204584cf2dc1232dd532f22444589917e4c461a1614135c87a1248c424a78ce23c9792722e409c91092a6da8d491a6841e632ca591925e48c938db54c19c478ea3c8a6afa5e42a66baa218642c3915e22c2ae4092b2322fc9192f23e23c8b8e610236c912cc1965b84f96630c5d86192247ca704b99e2dc5f8af0d749cbd84cb225248c8c8a2e17e8192b035a3e7992303997d1666b90b0af3cc930499ae6587992b39c44c5b87124e3cc658e72464ac489b613f39c9383993242ca706b12646879895a2e4249d8535034c49786ba1648c2566b96332c4c445c73a9a5e44c8752a213132c8d14e0ea5359147c12b2bcd70af504a88b30af16932d1729630c2cc65a1607355cbf20648d1336423e798810b1a7a5a4ad9a92ae1574bc99a265f4b08a09614aca48b0a6222e9d9ae07135c79b222664f88f98613e93811a2a88b2128f8a72c22fc8c92739c2ae11c45a266d889a460814c5032ecab))
(br 70
(k 9 31 0xaf10304c89b43cdb24e2de798798db0b139ca89091265046cac222e898d30931313643649919628c309ae1e68f91e1064584d8821461464797e0d245c9f0899171e65445d91e47c8596611e328cd8bf0859ae39c3cd4d2a2b79272b245c8493d16f24c458148911fc2fc110e71041fcb30d90d90ee38927022104bb09129c40c7990b22e5884c4bf28226c2bc6992b4cc0888fa7a1042fd0b1660b3244a70bf0ee4c49e88f022104938a72ec47cb79172c58b1271320ee3f8bb052a48298670bf22c538d32124c4650aba2632c9e89f29248c5fac216222e658bf166584918db2262ed192ac32c6d8c907628c5991f13e1945f8b22fc419314bcab96129654c42d3b0d61bca792327e49c4587f11e43c48c1561e5034c4b088b0d2538a78bf28244c3b86508228c4587132c8b84250b22e43ca594f24629d1f06124c28ce70989565d84f50329628c558bb5245985793d32429c6b9271766d98e29a5e4b092709b21e2fc998bca922e2a592709b19643c939761329797b0d940c91a62292a393b11f53c39d510d94243cd1311f42c324b328219623e7398e21e2c47387387649c32d0b18e6d91712b34d1b)
(k 9 33 0x8b8c58859ae45c4588b9a62ec4cc989e639c22cbf2465590f0739564eca392711e33c1565248b2fc2ecb308b3cc282464cf53c3cd3319219e898859a62e65ec9192f27e1b4a586f29226ca38712ce25c4787725653c658e71e62fd0f22e8d823cab09b2fc3b88b96623e2fd0b09334c39c6b8bb16665aa626655c3388724e5bc4b86f0d72aca788594e14e739b60ab23c1bc8b9761ae538a30532cc9f12b27e8997122e1acab93d2fca592713633ca385d29e2a69984789b3cc2c84c48c95e4cd1b0e748c33d0f0559464184793e0ab33cb19472a64cd031131ae85823caf34c23cdb08793346ca391f21635c9e89f1b62aca704589309329c8793f28e174bd8bf35c2c85394623c41889aa645ca494f2962bc9185e485a7a52c29d470ee35c8b927292534a88a30e22ac6c8cf22616447a0639c47d1b13d1ae1ae859b663829c4111636c8988f14d05229c8d8d319e47c36c8f2bc26c3b04128c23c6b0a7164418e64c8358559662ec244e708f9666788305d9224782ccab27cc888991731c2266b8e204414859204b081d8c484c53d4cc4b8e725e58c4c9570ab1b653ade5a41a123c19ca39ce9890b5844bc22e27a66408678ab0ab39d190818f321698a9a14e9384d90613f39cb0a561962c819d612cc2de266738db1062cc4f4f31276c49791ea784784799e34c9790b1e645c49cab56449c17323cf35bc388992ae4ac418a719e42c59a3e26645c798b311753c8789e9b62c6979692c249cac92b1a6a98209790e21569587323253c39d615444ec26c39ccb1661ce33c1594e989b114f544a3819d5d25e0762328794729ea69510a742c3888308f26665a3e34c43c738af1a69591746cb1)))))
(br 88
(k 0 0 0x0)
(br 194
(br 74
(br 166
(k 9 31 0x10b16632c7999918658d3d13744cac89f292644a3a6643c3cc544932162a22c8cf47c54cc318745cd48b9a4240899a0623e5f89e95e186be82508b96e332124af2162fc9909ba263b29591733223ec892119140c8cb6a2a239c4789595630827c519510f330c6a4af3321c45f9714f433d1924242c30ade21226e40ac21494ac878c322e0824c961156539271472661ce41a360392a29b8ab0d239c8b8a898646c458512a6488308b88722bc8489e9712de40c8d91919629c738c3212565515e42446450b20643c8b8e72f2464be92714e2bc29cbca3622cb097626e2660aa19caf14e28d2b11e4ec9c88b90f32c3ccb309f16649c2ccf32122f26453d21e6b84dce727a2cc8491714e4e4658491141e6599020579ae9593214f4ac8789f28e23c9d8b31965e4b793910222e7998622e46c7999e0f34ac544cb1862fc6796f2368585784e4f32acd390f07764433d4f0f32cc28d0b1392fc5e5370ab32c32255a560e2114348910424e4409371044f44c94f17e6b857d912a249c5f97328643c9d93719642d5347cd9)
(k 8 32 0x1174dc858a716f4cc1e56d0f31b62484c91e5c43649c895a661ac538610e755c364cb0992dc6d8ab93342c114b32342dc3cc5b91a28c568bf13e36c0fe3998629c84a1e10f7444f861b326d4bb0612a22124cc3c9c90c26c44c8ab312e29021b255ccf4f4b09ad17912f23e19648d132324ac48cc32920cf1562bca494f2c255cc190339c8580944cabe5e42ca2613e8c8399374ac4789795929e39d714cd5104dc7984c899852559b223c979231c44cda921e1e4c892b09936ca4a72be8998a327648c4f89719639d37206a88392b26c4c484902b53311f42461aa22ecc49d90c240833d51084155b5352644b8981071256b489183cafab084f5374645bda117d3641022a956ca85f4a39590fa6b91717d27a739271e690812623e738bf0ce0c25d8b1af21ce61afa40c47cd91372765c50b544878f328e8d80d70e473aa25643f8d927219c4086921491))
(br 166
(k 9 27 0x6147cab09146ca395309f4ec639670610c95e44c87394e59ca391a19e45c8f9592a6af8739471ae59ca18ab13e31c32a42266bd89b2c20c2a7857a1e2f2a482a232a6622c5787d0ee26c848a394e53c6782cc391a640c7390f28e19c914dcc888f8a71761c5390245791852706d55118e4c881072858244498d317660c5391b4ccac8c729243c9394f1373cc73921276644b918706115144c858a72ee49d3321e5ac8b8b929e9581262ba2e5648487f2ae11e559ae30ca88db29e26e5bcafa2699881ac61329c85d9e66640914e5372ce51c4dd0f1e640cab9632a2664cf099ab24e4cc85daee424a89912c653c6d94e05ca265c4878ab4cd0b06110653c5385193223c878a892261c6189b8af1766785d9ce8f842c164d72921c487a3e63889844c849723ccd7186166468db18e40c85a429e85399928e28c4d98b0fa4dc4890b10b35c819432a22cc2457917623414e8d8831ae1cea984932214e5b89716430c2904311a3896111b23e638478ab3325f4638490b20a4c896116e649b21ce2566d9132b214e9387f26e2765453d3222e519)
(br 190
(k 9 31 0x52484a5e2e44686b1765a4ae8ab2e6584a195314348c3097114f0a34245d88d0b27044dcb90c2178910ab1725385ca1a21666cbd89f21a23eac95d10e54c459712c239c7992e11f164979712641c464a7211f48cc329226e9089c8d328636c4c91b29247c7990315e39c619634ac30ca78af16e44c2ecd718e57c6990314f42c4589919e704b094918c47d1911324cb923e1447986f1a62cc1bcdb0fe1042c85986f24439c7b0910ab09a569020b22ecb093e25e23e73a1229e27ca992f42c2b4288931a623ca49431ce40c799390975c45dc6f2b24344899e0510e43786d96627c4091a0ad2044789f1922bc6795f0ad1448b04f95a33cc30d717633c6110b1e62ac1532b493204204e70b9324378458a204a4686111f30c4347b1b60fe48caf8bb13e4e4d32dc27c2c9030b933ca70ad2be3c86b8f30af14e8f8d31b61ce618798d733c9c93299aa22664dc4bca99731ce2c644d3715a40c2666ba3e2ba54d9b0b1a5ea188984cd191ce40c568a74bd711330fe24c5d8c32865c4f35444dc84a9218e26e8d90b172574879532de1724dd3322e50cb0a9e2ba9389085c81cc978d721e8f9371722689b99e488290121225686f44f9222e94f0915246d88b11711434c8d04a42c3490956447c1349917286af21021512268f9672b626ca783cd1f22e9b9ae46c2365688116e7385d93e1e69185d91b29c2a2998f32cc39cc715130c0a42089985195727246d1f54426d2718e6789b91f2468586bac22a244d0d08324649c8d9712664c90f11340cd9)
(k 9 39 0x1ce48447d3322e49c9791a264ac90f0ac943235190426444842c85d9513cc7390f2161e4dc9132de4dc1264bd516c439d214cc58d990b91fc6c8188ab276538d08c232212f4cc898ab0c2332c38d95449919f27643c739333168b82c95119243c164d362448ce29b928642c6b92f23e1ce908db0e2a791a084d48664310908e21248582c8711e64844cce726e1ac2ad0b234b91861264c87f09911a538d908d14422642c558ca34c6113ebc864842c4c90335c8b8538ab22e739470c748438845cbb3cc544d30c71ce3587f0a1a465cc359670fe1ce538999a664429d19392105c50e743c39c212e4264610f20c7234d95c45746d8d34240e748c0a5990d736435d0b0b94648f83c94e21e6d91a3cc619095653d17105ccf313315e57cd709229c8790918e1e643d0b1331175e53712b246cca7a2e229c858bb34c545592e48f8d96544bc44c2a28994710943c9b89eb4e42c90a5e32ac897215d13771457521082084409913022e6b89472e53308347c9391b33c2e445c999630b942c8997111312f4dd5111729c204a995118e8f8c4a1e172c88818ca9ce91a7a1ae959811374842f29b91b364ad05bd732462acc88490ca1766c90f26e604165592e24684d3522b5390612f2b4844c8d58415e2043282097606258c878412e53d09923ea8a9217216621e538338c23291b1ce2ec1c922272869ad1710f30a713e2cc911b626e67879a6634d512d25845d))))
(br 134
(k 3 3 0x179504c0afa6c461)
(br 158
(k 8 24 0x87a6635cbc96b21244ca08909ce1a5610408678d9585332b42b49113326423c5989212b584849232f2264a791916e4bd991611b2578bf45c6799918653ca59192465c4958711e639c878408e658c488af1165d88b90f29c2f6878f327e5449d8af47c5c41b4109b23226a46454d26656481024af2309190f31c44bc5d9b61b540c1c84923e644a716f27e28c5f8f30da22c3486114e2bc750cf22e1c43384b9e648845c798af35c3a88ba0636c739962da58c33d1314e504ac93b1761d5611033164bc6da4622e6442647519648c2ec71232364932ac62d0b09715a2cca08a30cf43c5796116125645c8991f4cc3cc9197e40c33cdb1992642645987115a2fc4ac9f246664a79a928236c51a160e60d6a88af15abc84c92b35258c8b8aca1e5e46d99929c1324984099e32c818f314e5584cd0b1b622cc49230cb40c8b83f8a719633c569ae19e42cf324537)
(k 9 26 0x1229b82ad135b45f56113320417942cad8612425b57d0aa2bc849b12d2104d08726441566c91b2fa9586657d465412e26d436c7052f1962566b9672be2daab890a7e5e4538488a7a0632d1908ca8673846c5394b116b68a0a669b873a461ae25e6791b2f21ae55a161ae40c9985e4ad46c9190b2560c28c9320812f61646194b2be53d132c24cc9f91b24639cd954426e48d51035d371262ec3894b1b639c8795b1e642c2aafa114b0af2ac8659512366d4a792b30244cb48e711b2643c8559b2764265193420e72b44f8af17652c908c319648c9393b2e653c5ad2b22e3cd6d15123c8799147c0f49bac232cb98bf24245c95885a3647c519d904c99e8c8ea132388ab0a888c94eb694f0b245ca09331865f4ac9222c21bf4acb1aa247cec87134a55c348ab044d49c932210b1d41d51f075044ad98115e4cc0ea48aa2424899615e41d46d427ea79515e48c92224c33cdb17945c579093224cc5b8722661834cd512045846d440aa22a2bc9912ec20646c8593322e95846c57a56604b087927ec88da8735e4236959796645854108ba564289590223e9d83991e15e23c67a9e2c24f8a796d5f44accb06bb2e50c5f8810824ed6f3654d))))))))))),
(br 137
(br 97
(br 135
(k 8 28 0x31c22c1aec7a76b089d2ea2b2a196655c5bd731762c44b8af16e0b140c6b87d2aa214d6aba5549993f296214938b72be5086389d2956115918e4ccc78970bb21c5bb16bd80c46553d2745442955931c31d9916ec88a597e13a2b2638d326c3149e9554e440c9cad62f24ec9a9e60c1af652c528f32746289906557cc896b0c2be840c7988e0f32c262ca896f4e48496b2949aa8e0c54f4508a505f3cc3c97d11614c5f8ba1ae0935ecc89550fe2444b87d09726c472e62965f8728622bcb58bb28e1749c99e16224cbe8a52ae2fc5b8d732c14c4e96f48c24e545352ea194278c713b2cc9f9392ba22ca58bb19623c5b8910912762ecd714221462a1a04c9666b8bf17649cc09711964cca593f2aa2bd2b09a90e5e48f93317e2dc9f957296296799a71965ad1b)
(br 143
(k 8 24 0x5cc5f8239566b95517625c1d5390991dc55cf30470ee5782591e09d08ea996e047272ac99e02fcbab226b8a99e63946795f0c4aaad60a52b26b9552722dcc71730fa54d4713f0475bc6387d3162bc479474ec0ee5cc310c733caa94742c9a82953d2fa40ccb14b2162e85f8f346c9187289da8e3ccba8650b12dc4e45b8e51e652855a460fe4291b08f2ec9a84b99614a4d4a109d16e082528a126a6389c9232b222cb58cb11e0d4a88e518e2155508712e2ec3084b26652c4c84c96e2148d9271ca6282bc7515615e7294b1166e48d8bb2a22b2528a107555432885244e3)
(br 147
(k 8 24 0x34263ca133655d5331a5f44a8c51321ca5289f93526655ca193d33661d770e557c40c4e91b19e264c697d2fca58b70e34acb58274e318aa08bb8c75fc2fc2fd5b2be4aca596118e5acd582999e50d4702ea8e8584d8bb23628c2ec66d1b1614ac4f4ab0958a23e95e0ba46c5590e13a5ed0b0af51c4f47194708e42da712b2d611c03a23abe4b84fc4d322a589e97b2c22c48d99e0ab54d390b150cf31530e351c5d8a112228ea58c52be4ac5191b2865fcb58954340da4e97b16117e4343f96630e518bb13507c11ca508189999e4f42293a5ac5d8a525427a5994b1323c85b84794619c4c84e9565845144ca1a2ec3109d0472aca10a511e28a9f89fa4a254678ba27e4953909528e848af9352d651c2e9390fe2a6b98bb39452c5590b2d614a3798e2ba4f4b797d0859562dc798a3132b9941314d70af1762be5b9a718e26d23)
(k 9 29 0x3162643b97533c418b794a4ac5d8e317f2dca09552be3145f82fd3909d25ca291b0cf17419ce32ce2e6ab8a59392dc25c9c8cf1dc2726993621428c34c5199e4a8ac95614662818a9c92b1ca19c6797e1884e869b226384d9452953f09d1622fcbb88e0870ba9f8992ce2ec598653cc28e9f9421a64ac5da1a206206679960ea12621c9a89fa7a4e82449d23d3f0f35145094a0f6b384108f1dc27a4e96e2953f26a26abd8a10f65ac9d8a32ce5bc991612d66f4658a31fc2641c43f93acb89f89d4ac52c5cca5a7e86834d3f2965ac4184721a63827a52a7e1c44fc508ee2744fd4b08228e95abe13a244a296f0e25544a8274a52aa4c8c755c51cbb15f2562844c8772aa514b305f27e5046388524a5544a96128a5f44fccb2d64e4869352ac2cc4e8a108e40cc783297631c51c7f0b3174868de08f54c50d4708228e8684c88b09e28e869ad0da214652aa0d2ac8a9865504294458ab5f40c6518ab13a294a08a6628b58a99254e47293507a254318870ea28e52cab8c20ecae89709f9466284aaaa0ba488b315b2ae8196f13f16c2647b1352acbf02449521a59c2c9465cc9989719620c318bb0ee2cccf35c5742947185d2fa9c86997e4ac54c9713f3cca085f99627e5b981176578ac9551263145b8bba8e4ac508cb18e3cc528528cb17e6b8bb42c4ed23))))
(br 132
(br 46
(k 7 21 0x14a214d318a1dc38aa28fa1644aca52dc18a5b88b11a4ec509473bc32834d614943dc2bc18cb724e1b4c52de718858d732c25e3bcc51964ecc096f1ee234579260af1ee194868872da35cc51d432d0f05094531495122093314314a306a15432891025cb72645792f246a28731455bc4a8cb2fc2943a93b10e24c858d717e5d83b99e14a2ece5)
(br 103
(k 8 25 0x578710ad4dc732362ac86ad612ca288f0ca24a2d63dcad21628c938b590a216338b5a82164b304c88a5f8228a20ea3e81d56b28a4e82fcd70fe32c778d321e1683b83895a554778aa8b20e2428214d721649c35d2f2cc2b43121ebe81643dcb30ab5d44795a274554bf0af51435cef17543c54c479cac78728af0af5148d09289b2aa598751842bc729452a65544288f2d656ca5a8e07d2de24c7524a5144e89724e39446857a8e638879470de42cbb04c8929451ee1cc468cb24c4790b2a62ec5546f5f41a89d2761f4d694715e1a651ce5026cb3264752441dc4e87d28e0d42c90f1760f2568612ea154b7)
(br 91
(k 9 35 0x878478b21560e31dc9918e164294b31360b46703994226c6d0528599326989b1de31c428fa14b2942a8ef13638c554c70a14acba8508da14a658c618e20c3e8509ae32c5d86d21c132368a510a4bcaf8bb05d8ce32c478871063b82793692808458cd30f2264a521e215b10348c72644390f1ae23c3d90b19622c598ab27a1543683087d2141f48588f25e4d822b622ec1c88792b0878c2358bb1065298a18a28a1f4a124c0d2284551321325284510a5683e88d302132938970690fa2344b87b11626c8d88f0223c8210e60d42c86d0aa2aa5688719634cbf02464c93f2148792715e25ca38a319c498349de3dc438e313631c658bb0c60d4168bf0718ef6543c97d0a151c126459ae0fe5f8428da2ecc50150e42a85909710a26c2482d04a5d4458550f22645095a08a3e88218a2824d88715e28c458b3082419750ce57c9790b32e06738d475f49e8591961425d8628f20d42148d1a627a6b8468ee0c514257c86b2a1e52b09598a1689e90f0a638c63826cc725635c8590622c368d31961dc2c85511431c6987711a104da99d31a434b684b05a284d68fa1de134458c732615424cd71934aca58509760b424c450fa1654506989b18e418cb1ae92818a868e326e2ac4787f1ae5d46988b11a4c9452fc510518b30da55c9f88b15e0a2558213021dcd714719c8589b12b38c918339ee28e9386ba1e4946389715a2949d)
(k 9 34 0x2bc1ccc72a618e918a326e4fc9386988f0c48f87510a0af38ccb10f10f34c2c95f13a514b08772a620c31ce3256214659ee15e488728c50b2274a087b10a20c4bc8f12252c5d8af25632c9391f0ee1d4a996618a4989789b15e2841146711e20c8789d9660ee4988798e27443831cf751c2545992277895a161962de6388f0621229387b2862cc3dc8b1264bc8795a18a16627a639a61f4a521a4dc4e87f11652c4295f28e49c3b89d9233dc4b83b9268788d14654c15e878ea126418910d342c42cd707ba16568a28f74ac15aaa87ba8e34c9589138c1a6598f606b88e3788586f0c41bce31de3dc1ee5184551c0de9795e28e8684a9452562748794b21a15a7192748c51c7b859a460ca1f4a32aa1ae6389289e27a578a39de4997e4c812f49d6b1a654c2387f10e23c9d8bb12c9f8938628bb644868bf3bc315a703988b0ea21c9d89620c4b96f176638718d732c31e27ebe96b2665541574bc7312a554b5933296b79ae0e2578b309798a54d410639ae5f49d14b4dc4883888f11a274bf0bb2b431ca516b38c38d3b1964986b8488d732c4e92b0c72b45789598a34caf97d17e7b89796f2c222c3f95514652c7b89baa64ecbf8d30c714a9f8e32be49c8fa1626e6440e6b593f266a0862abe3225d93b0aba5e6442292528a31e505a72ee5c49db426cc0b4229a61de31ca506ba5e2ec5693324e4fcaaafa1374bd0d0a53dc1cc3b849877b2e638f72c22b4cd86b95e1264a8598f70ec9b89b54c4ec6b91f04a9ee605531a61aeb78bf32c54c28d3b2d62ec498d317e7187b95326618a57d3f2564ec598bb25e49c8f8c89c61ae69a163781c5511c65fca99451454ac488cb1516c419c930f757c18a2b4f74dc47d4b1a650c294e510a49c5d92f48cab))))
(br 153
(k 9 25 0x60c7b9c53661d44a957195294184d726e5b91b12265c1dcd327a4ad5f1552bec789f8ba0af4fc5d57714a56ca595724c2c22c219e56aaa65c3b92b27a5d4d75ac5ac9596349c818a29c61271ee5b8a91960d65288f0ea24c5983aa6e2be6998a0b71ca5549b9ee47c4fc9b9ae26e5796f0699560de34cd70ab116494555372dc34c8f1574f426e6badeaf8588d70d32dc35ca50ea24460caf12a27453065a7e5bc9b8b724c0912cc5b9ae5d4c59b72f663c2cc8f99eb58558be8b72f64fc499ae6281d457ac2574b789312a65cb88c51f44f4b58a926e294498c531e818b589135e49cb793f12516eaf85b9a671ab21560e311e2cd5957c564cf2062bea291b21a32c564d31265d8589552fa5d4ca84e95e52c5b95f14a23c5da1e24e14b3dc6994118a1d4728bb0b749c95abe2de8196b17d16e1f4458bb1965545296b43c33c931ec14233cbb21a18c4e96b0ac8cf2ae5b8632fa5bc8688b35c274b125638c578a08c79c6628d30b72645ac930991d4ef09594b35c66c959ee08f24a678958a26582c54533662cb592b1163bc9508b1625d89b8cf43c2c50304d93a2bc5d9a60a33bc5d8971a640c879370b723c7b85b9361ec4a8ad122328778f70ca32c5ac9d142434750b593a17658865394264af9c634e2646587b8c61d4b78bb2942562e27188f17335c879272dc698bb0a51d42647b2be62a8e1d12ac0e2b090d1327b87313a2ae3dcd30ab2ec32cb123640c11e5d93d3bc8f89f90f1de2ac564779ee2d68687b89b2dec785d50d12aa385056155424d1b33c3bc264ab38d3b08b28e09133cb188b1a65cd550b7294929952ea0d757cb381dd5f31e504cf2ee4ec33cd32fe1964eca507751c4c8930ad2dcf70584cf2cd2708f17f35c938b731419e568b136a274ca94510651c4c8b71161f4628d332e9f8b79274ac19ca38cf2ed0b)
(br 146
(br 103
(k 9 31 0xe60e6818ab1361ec4995a15a6b88f0498e2264bf04395e3e83cc710822c83d8578d25640a67b9390f60b46b9030e634ca294b0775f4348ef1c49d073045274558c711e1f42b4991de088568ab2be4349c855a961e6b99031a6139132579361565f8420ad104850274bf156388720820e6389472ec3dccb031c8d93f12e49c5f9391de209792ba5d4569321641f42d0725642b49d0ad6b429646c4782d15a2ecae959195352dc1a63b8ba0ea0450de568bb1c41fd4b07134c4ed610ab0de1c849c450fa2a82290a0de2645d8850fa3285fa8208a2c85d2cc1643483cc4995e42c5583997e35cad0ee26c2b43293223c2647f0732142bc7d0ba2e610a264ad0ee15421c671ae15a5784c9a61fc3bcbf09928c2e96e23e6583886b89d18e1cc579322ba15e9a93b25e32c9c959282568d32cc51181144bc87717e134730de4fca389b15e21ca98baa82514194692c25543e88503dc938825049f8490f731c4513f24e6345128a5e4d69756549c82287d0ca5e4c88772ba5d4289ad07223c312b218107d1caca8822cc584712f2574ba9ad0931324288f0450c452d5917e51c32815a228991c5350543160e429a6a2bc438850d21f4c89452725049d1732961f44c8a5a7221ac6945174a90598f634c5d82e92e32c14ca309d2b45582982593a1bc518990ee3985f84e8fa1043b8ad0e41f4568a91e61d45d8b72fa4d96217e1142fca909a13c2a8c19361523e8588d687d2a42c8c714c2a4770c7214214b98598ea634a297d2c22ec6587d5041f44c9a63081ee58a6a2ec57817ec09794d51b27265c2c573022664ac9410770bf1f4588af274132aa97928251cac9737145645d10a26a54858b5a05ac583b8b10222ec598cb082014268990e60542eafa0de3dcba9591355745d98b342504e289c8856b4ad05f9565cc478f30bf2a45698b2a651c5d49d0d21bc5d8c58ba24eac8ca175136be8b151491)
(br 91
(k 9 30 0x18c6545555f0a938cf724e4bc6387715f3bc2a4bf0831422144e8930b231c658d31cc07eaf8c5142274d70d70c61ee658c72b42fc9b2161ae08b35c9f91f146a597318e38c42c7d0d755442d8308b4e435c2fc8b3bc35c858ad1c6358a593924642c979912aa62c3983b9c631cd307d2bc3bc9f95346c3dc778a397e59c3e95526c9919b159214bb1631469f95730642c3488f1420ce938bb15e154c69ae07735ca52aa48c9c89c9a61de638cb2e60af20cf70bf31419ce309f9ee4d89c93a2a613949c659ae38cad2ac0a25f8ad12738c8d8a30fa21646c5988b156639610971161e4cb0e31842b49b04c98e52ca089724e48caf9ee13235cd30672362e81f42c9ee2fe698e32b20ec778309ae274a50ef14738cc503e9322fc6b88f18a1cc308a30ba2ac598af0aa164368a520c1a419c612ec27431c5f82903a14ca28418fa2cc569390611442b49d1143b83e90a1745d95210618ea38699ae16435cad0ba314a10bf0451f47b8cb11e2942fcad0ad2ecb121c47c5f50b2ea56caa8ab183574918f7272176a588f855a7e658a0a8a11e504918c795a52ca2897166184418ca23e8d87b86b15a718a99411f43bc9b0e31de63c6b91f072294cb8a10a149c5998a24e51ca59452c254c8d95f17647c118655ccf3)
(br 85
(k 9 30 0x27e6587f28248c6b95f1461aeb389a93b1ae1c53f2fe7b9532061ca6986b95e14a35c4b89b4bc38d1f0e322c10a71a4e0690e257976264246428af2d61444c8d31ae284b09de06725e54cd710b3dc4584d2d640c718ef1a62647704d996294910389c64e85290319457c2a69f9ae3cc818e32fe18c3888b11e56c8589f8f720623c71a3e49c9189925e5682bcef04532c32c8713625c6989913a5881856118a3bcb30cbaf24ec378a9afa2aea08578ef3dc504699632ce5f4bc96f0ee9f87b96f35e32c698bb1ca55d2306f0a52bc939035cc5742a5592ea2ec9f8cb2aa4ec5f4f747c47c644d70a24e44c97314a40c6993a4bc1cc4ecf716b2ae5bc9f93b47c40d2f13250c3dccb282568ae92725e8598e0ce49ca291b16647ca5871a7e0c21cc5db722b6568338733a6aa89f9412ae52cf72721ee272574af8bb21621c8f8ce9185049917649cb994b27248c6284395263849d570548e646c63a3eb58548b10ea264489551767783bd2727e4bc9b13523628c478870ce2cc0ccef24611b19cf70ae9ee4d88d9552e6cc87ba7e0ca1fcc70c742d6f13925e4d4628ad2d61cd0311f32cbf)
(k 9 34 0x9385d0d657c8d88b12e3fa464d90d07615c4e4af23628e329461cc4783794a4c85f90b0e6ca831c9c95e42ca38610a2498a9b061329d86390615e438ca89b0f615c8691b2be20c1d4565391065298a08d9a6529421c67982943bd9523e4185d35a24c578798af106a395d0f35642fc41a6a40c295392a42c8e513b06f26c4b88716331c478712162fcbb0a50ba5f43287712e12631cbb1a642824c3290b2fc818c51a62844293b1763ccd71391ae47c2fcf72060f7264d30d757c2c8499062aa47c93a164ec554978931de6286b9231264eca91ca0ea508bb0993cc314852cc09d8ce14c519632166389d976176ca85dabe46c3bce31e6528bf58407535cb3085966434aa95910e7b9032a647c2fcef0bf2bc399731c646c38cbb2763cc35ca12441ee15e4e4c70772a6798bb20635c5150b16646ca517e658188f31ae2fc1c4a08650b24eca30a26049c881ab214ab089b06b932598379a616135c5d4bf0a285887052966488578f62849d07189b10613249c8f8e51cc1893f13b32cc730657c5788188b2fc9c8a0a8e17e2aa63a460b32fc7b04e9ae4bc9304fca1932639ee09b2ba63ab20a131c31c6712660caf9271c6b088195346c31c9d8af2ec294f32b40752bc3bc8309326c5997621c6590b2060f32be1cc8f94b2866597b2ba4d45cd0b27656c918973dc4ed3f0531de938ad15312325eaf9a72c22c24bcaba8e2badc93f0ef4e43bc930d325eca89c932272818548932161544d8911ca5845d95d10e6544ea8a5f88f8778f314c14cbb2ae5acaf87f23611e9d95b0f748c4ec731475143dd0b0f34bc2fc8593b25e2cc399592722ecd3554b1))))
(br 160
(br 95
(br 14
(k 8 22 0x6f3dd0b1c61fc4e9324c9912aa48849246254518bb15a558cb1521222a45d04c98e1fc568c60fe5b84a8e61562164c89b20632c3a90e18a6985b8a909b2ac2dc559ae514658770ba154264750a91cc4e8ad0b22284d8d704c9462a4830a91746589a8e62ec2c8ad0548ca1542e9222ea554eb85110e32c7514c143184628752644e8ef2ba25c25dbd09955439855a062545d8ad1964982745137a40c9b94514549c5684c9a664440d5509d1cc658971762a4cf)
(br 105
(k 5 18 0x35cae8ae8d2104c08870421745d13c3687352cae88d00a6342c8a240c1a4970991841a84c92a244578bb)
(br 1
(k 8 27 0x548cf2566546b8cb31a5c42ae4c88712633cc08210ea1329389720626a9e855a56634cab7a2ec264ad06f31464432cc895231c8187323648c7b8228550423dcb70c72061ecb59571964b8bb55433c0a31f44d8a90ce4c8730da21cc512219e4d88f2964c8c50fa1fc399230ce1742a47b0b321c1664887b24c650488d710e2bc3e9320941c8930ba19c3991a634244678378ce35c8189314c4d55504c8fa35cb706a16e2a8bb19606a5687514416e378950825d459)
(k 9 32 0x2520635c5985d1561844e8730c70612f658c9f87f1272967b8e32ba122398a240c6508d1641a8378aa2ed450ab2b42aa6b89d2064a8aa9de32c1ee1b4779552441a8a25597b25e51c57828aba0d72649592f10e31ca3a1617404251c4d90b0fe4c9551ee5b8730b225c5d83995a0264368af2862dd6327a7b92b2b6554ae85d09d1cc5105b9ee3bc91bae25c5d8870dc2ad030bb9470656049b8552aa288352464bc7795d15e1cc2c88d06e25c568bb24c55421c511562ece3081aaa4a8859969a804235c9918e2acda93d32a3bcc6a4e5c4958328e625c12e3292255435d0315a1545db7a06b9329a859a8a6444385688232c398950831842b49709d1320ee2b45119625c4a84caaa1f49117667817135c510c2329950f7254264410b88caa398d12b0472641321325b88a1dc5194704a08a3082d104678515542544c8652b22ae2e84aaea4d41ee4a8822aa2541446571408a6b90e2aac685199e2aaa38ce1565d8114818cb4d46788f2ea0944d4652b451c37833c4b0ae0d72ac3792f2ba1cc512469a89712a5546585d0fa1561c87b10e4881cc831222bc3e8cf28e16e6b9ad15a174352a43ae26eaa8adaae174a39232640dd1b0ad49c604558972540c49d09d1cc55503176164a583e8489562bc308a23a85742ac6935c8d8e302acd72464c89316e38c5786d0e608a51ca914432aaa8c728e7150b04e8ca084599c50da4acaeb5a1522e86b8951d42dc4c9de16e1324b8c71663bc578930e6eb8a595d0d246c9387315e22c4b89b0f632a2087510e24c4e98d12a1847d1232ecc5))))
(br 76
(k 8 23 0x2ac772dc978a2a566b89524e3dc1a6254771666782e26b9552dc8f0d74dc3a82cc5799e568d38d326e1d44a8a52aa1a69592351c3cc5b88b25619c419360b72baa9a7a40c54c1dccf3bc2f29b8ef27e4bcc99032ae49c568a51068d8419c61de3dc2dce327e28e3ccaaae64dc38c87041a56698b593711e5489512b27a27a478cc8ca6d42e6a2b4e5f42acd313a4dcd714513a3dc958b749c1165b9360d72ac750b71de5998a1de42c554939c619e0ce3a95a25e3bd3d0d32aa238419262a67b89fa8a29421c4f4978972e6498ad92f24e2a6a595515e4ecab12f42c2ccad35c20c56a462aa0f720c859522ae338af15aa398e126042c77156274b34d4698d70facb8ad2aa48c379470ba5cc9e8a525638c91)
(br 55
(k 9 26 0xef0e328a9789b0e328c4e85295e25ec998124e57c2ed1b0c54fc9b82eca551c314971471ae65824e638e32950b12f40c2766289d98e38c7789123649cc09ee1ae2e626cf315f35c5799672432d810f338c4192b122514f70d72ec2147b85d8a29389385daae3dcef0ef46c1449d15a40c1d4418979ae2b4294cb0752bc8198e18e3bcb32ac106314690c52545186d2361f4578c70a2274598658c5214d309587710621c4d86b10a1765085d92210e9a86395a5287512a5544e91a1361cc468628bb57468ca50f72a42ed570c74fc2ec9716627458c9fa561ee8585d8b24dc2eccb08513f4d48d95a1de28a979470c64dc598cb35c4f44e947152634d390b1452ac628c71ee18d2702a94251cac93f26e2a4514f709b15e5642e98a1166b87d0451ae4e85092e798528d7176144d32dc56cb98750a626c3ccba96e1645d4ad0ad51c49ca398e15a4884d5271de5d8afa7a08a6047b9270622cc9e95d26a2ec468750b234caf09d20ccf)
(br 103
(k 5 18 0x1841888f3cc6b8931562ec2688d0b091a0b41895d2da1a49a8ca2442ec9b08d14426c8513a1d49e8ad)
(k 9 35 0x25618e528cb31a14a34cc52ba216aa93b08710a38c3989b12e0cb35c31c852ac294779761deb59230ba16658c336509ae26c2948705d571136508a25b86d0cb1f40a50fc5f45926a5ba8e0fa4d48304387d2846baaa0a138c18d7313612e958ae9060bb294a90d71a426d4312b16e3e8b308310e368318ab25621c9e8ef1664298a3081765096e1421f4c72762ac3683090a18e818419c60fa284cb07d0dc2855507d1ae144328cb10a2984d98a49835c639661f44387326e46cb197311e3144db4638c5d52b26a2144194703a1aca50a2256aa891835c671466389728e4ac629030638c2718559960fa29855a7e176479420fa2c8ea0bb1965293f24e20ca38650ea0ab294d726e5f45d44f4d724e46cb18b71a62149f86d10651cc709b0dc289c505597657c6585d1ee0dcad94707d14a42c4fcd71ee1ee1b8771962142e80506157cb71a616ee2a8a2c61525594726e1dc438630ea1b4530bb18e9a81847196e40c178770b225c5d8d70b714cac93506aaa91a2560b2419552765782ccd710651c6588d0a214ce28af0615541f44aca52be35c1448d15634d4518a1d4450410548c52d66b89316618a7785d24e20c4687797651c918c21962986595e4a8be8554d706d314a128a1a49a86591a18a4a85ba3618a48c9a87311a28c5993612a4b85ba4e28a3e8af8952fa55c4992328e16c858b312e5fcbb0614bc579e618b2ac9e9531e65147188d0a61de3ccbb24e2bc910c518e6349d15a13b27a12cbd89b3bc2e9530fe28c9b90b2462161de5592b2367b88d0ab31c3dc930c717335d3f0ab1764785493712631caf0c72b48181d4c5176718438d726e3dc469e611b24c5787b11e57c9199618a0c734c548af294568cb11ea389a89b88f5144291b0ca5d423c6595b2169f841aaa28e9593d0cb3dc4ac529de26c294bb0a531c4d435d372ea2ac8d86d14a31cad06109b294c52dc8b)))))
(br 76
(br 181
(k 9 30 0xa383385b9c62729b9a628eb785b8e626e4887193a096a994b10617e7791f071ac652cab8b30f62544d8ea12e569271e62fa14b1a62589b8fe1bd451392b44d4730d32bc2dd2f2de17354cb79474ac28e5f8f61a61a65b8ad24e859912766b85b8d315e49c3993b1e68d84d53716e9e97311a24c4d8e317e1dd2f0fe26e5185992e3223a8831390e62551f1393bc8d9270ef1a69186ba762465688f9e65589a93728e4ec4a97523687869a060ea49c2aaab92f1a642c4ed0f0b72b57b28e04d926a29b51565443a9ad27a644b693b4e424e6b9432a64dc3e88329622c8f8630f224c9d90f13638c43cb706542c7315713638ca285297d4e49e97315a42d2331c28e4bc2fc972764acd713626a4ec4983d1524e4919de26e8d82ad4549c35c59a1628452c7d17543c5bc8587d254174854340fa698731de2844187792a2b44889b24e25c818f32c4152c18548731351e44d9470ee43c8d8690fa3283aaaa0b349c779032363d8598a92c41dc5995e09e9666444d90f194b889716251c9c8af1de4883283b966698598790fe1f44d94721e5cc08caf1a61dc1844d97e2aa54d392544dc49cb328e26c488ef0ab5542990a21a0d320c568e60c4ca9452721452cc7d15e5b43a98e678a38ef09312f34c4f4c70ca23ea59372fa13a5f8a29552564dd470931462e831ca942c52cb735c06731cd326e3e88692b0e62de0c49c9232ac750b746c28c9b87514a51c1f4b712f1cc5588b38c4bc8591b49c2cc2f8e31ae818498bf2364dcaf9231a61850f13d2164eca386ba8a1cc9b90f1c6798798c726cc5)
(br 149
(k 0 0 0x0)
(br 174
(k 9 30 0x7b8cc8ee514b711e68c22d395f45189312e40c879372ccca85b8da5d4235550ea5bc2959116f3dc2fcaf88b2aa52d0b35c4d82fc4190f1944f4b7139554a585baae4fc57cef3222167b9a606517e43c3d96f11e9a9031e62449c83c94a26cad0654342f65f9352aa2845485f9062b43e87321a3dc4d8f338c2b652c2887d0ce25e5590b1de38c7b90f2dc4890d136428718a98ea21c3587b8f62445290f0b734c2fcb31de1567989b2bc2725f8a92ce294418ad0d33bc9397323e1a67b81d4bf2bc7990f48c25c6ba760831a63dc71927054508a317e2bc9c8ad04a54c4683b87b95a09e5f9031c626c428ea13f24c450aa93638ca594317e2bc569a532a54d7d04521c20c9796e0ea1950b0771421f49c92f2e223c1945f4771844e4750a926c5b84bd0f48c1049792316e568c193b1a658d0b1c6528aa9232722886b82ac653dcc1885af62aa918918ab24e1ae9f90624635ca517734c2f669a1e10f50cc9a769a852c8593d25e6b98316e55449d3921a25e91a8a638598bf21a2b44d4718ea4ec7986f2c4079afa5987b8eea28a2a166b45559527607316e4f4558832e61223b87110f1ee5f8ca0ee2fc8d15e2c41dc750419ee77a6a1062442cc755d41dc3dcb323c3dc6bc1bc858a3276328d30d35cd351352bc3e8aaa8a638514699d1362544d487b0962ac5f8ad35a5dd9d2e25f49d86f27a9c824d5564426cb98488ee2a48517516243d0d33c2fc14647c7b95f20c4508587b9365f8e31d426e6394a25e699ad07106f126c78a109794ab181935a2a69b83890d0e61944510e13b5bccc90d6a41bd0b0ab15257c0a97e6b831953065294718978e648c7788712726c35d5f166be8294831362fcbb95f17317ebe8e30966b4ca96d2aa4bc85854c8b35c2796e07d28642cf724e47c7785cd5335c23d2f12f24c9d85196626cf3032a763dcab891863a5e698b79de49c508bf16e4dcaf8f343cc5)
(k 9 35 0x3990609d4f41844fc9b92f2ae10c5152728aa99773524dcab95f25e5489d1945143108b42c3f96e1c4d71de2843e83f94a26a4bcd312f04319e46c7b86735242c6996e57c8509e8a11a66b95e48c15b22c34d0b2dd470b9a6a34c8d97d1e659c919712da55cad94710e1f4ca8a11522bc34c4543c2cca38830af3cc5092a14b2cc5489a8952bc4286715620c918a526c7187188b27a3bc1e90324e2a413d5cd5335228ead90d26e6b82acd74bc35d0b0e348c4a847893a965985992f34c2be515731c651c670f71c64d84d95127a8798a07d1dc628ea24622cbd8a38b61522969aa1e4bc1944f54718a2e638cb1a4654c6993625e5151b15e11651cd70e3166858598ea13510b4bc379ae48c4d95607728e7b97b0e61f47189b93648ca531c33c0ee6790626c0ea9aa1e2da798e32c40872cc9ea6a1bc918a528e1f4b98e316248851c25e52c6535c9186907ba8e4d85f4650d24e85b84508435caf1471f41f46b87a16625ebe81691a48820c3e9462bc4594b25448c6b92f34d4535a2b62a65442b6a2adeb193d2ea5ec174bd95b236b9893a461221de21c8d99ea5834d5b296d4a6a177544a98ea2ea544c597f30219ea595717546c9389ab4a38c8583aada1f4b8abe23652cba97b31e48cab9712b65b50f05f47b18e24c3f8871444b91b1161c435d0f0616a45c4950d228a4bc371455441753d1ad5d40ba28b8a1562cd6f08b2742ccd306b8ba1e84f44db4a1563886711421e2e8fa1562cc4d8ea6282be5595311612c0dd0b0a26b84998a2964d4870d734c114b72460ea4d87d654bf))))
(k 9 32 0x918528b714c31ca91de1624dce31732c2b18695391dc0ae306a2a721b49b0a919432c7521657c2dc294f70ea4ec5892321e7981d487962aa82a4b720c31d970b114a3bccb89b05e1944187524c28c21ca90b731ca88790871e6878529de34c3cc1115e0e32a4778790c43cc9309d862419550e21442dc853142c49106518a28a58848d6132e54ca289da6e20ca52be5986986993b246124468510f61c4ac89b2bc478652e62a4488c53941c65888f146394498a92fc04b55c5f452d5326a8f8aa93b4dcab0ba48c3bce30d73cc0a131d371de49857a8e18a3cc4d8ad11a2fc69a1e15e1eccb0ab40c31d0b0d31de1c65594721625c2b8a52763cc3bcb32c44d42a451c6502b26e47d35082184878630aa1e4d71452141845f8af1366289b8c51de5285796246c314c715721e698a2a165b815738cf71462cc8588f26e3cc358719761ee9d85f92e26a9f9032c4508d30b143c2a4ef0cb2146289b9ae1946386389b8d70b323c43c9198e2ea8587bb169d94510f2ec818639c60bb4ecef0cb24432cb109b2e632c71842d3f31c39847a1e47c4ecef0a32bc3bcbb1371969186b9221de588d618e4ec7b88f0d742c5d9a652841a1a10aca97d0d72945647528617c4387f27e4dc49923166628b9838a3e6385295e28a778528c75843b86991a14410a2095f0a21b4418f315e2ec388c5284554428d338c35c9102489119c819590a22cc498f31c623c9f95a1de588002399622ec438ef0ca184234a90d25ac3bc910a94fc858c707535c1ecc52065f9561ae17e35c2c94527e4dd352ea4344784d4f31ee4e44b86310e084208ca0ca308588da1a432c7d13743c194589760cb5546b9590421848505131c214ef0d71e61cc7b92319630663863ab223c104ab1620c4a51631ae4fc9b9a60fa4f45f8879366296eae9160189ca244388b12a41bc7510a24ccf)))))))
(br 135
(br 98
(br 97
(k 8 24 0x14339d232e660ca688da5647c5b8b311b3cca39270d619459c8f12b24e2ec598e723e9e8479ae14a4ec5b961302524a894d34227aa384f59548c9991b2d65f5290b39e635d0b0951362cc9492b1ae49d0d13b1e61c42888534224cc796b2ea51c3e90b2fa252b09430d648c8d9961ae46c328a504d0d74ac9f91b2d69483ea76252858599432a27989493e1ae22c4f87d2861c49d92312a2cc9d28e12935ccb52c14e4c8af0fa4e49389716652c35c4f86310e1ca9493a1d48697e0be93a584318752fc5393b09d284c58bb0ba13a528b391f51d03)
(br 82
(k 9 26 0x12315d0ef0b731d4b0cb16e79863aea18e69863a4e40c79079a5240c5491b19c39c6b8a715e4e45d8d324e2a49e8ba1ee24d370f723c14e35c2b8e716e2cc258f23dc2a8948c71cc478538fe2bc9591b0959a642d0915d2a45da5e18e4a49794f16d4ac9393713d1dc5987527c2cc23cc707f1dc34c5d0f72dc46cef0c72a46583dd5d1f414e4d9ce18e1664f4818f211e3f90b1de25e31cd712f2a49313d27c24cbb5bc42c212a483bad66b45487d16b65434d714bc46d1f1874f41ee4ec81a5e3bc738b70ee22c5ccf317632d5d266236a78478c749c46c6388f5849584c90b2064ecb08bb2362a46582989b25658421d7112a1ac3e87f50d231842fabf8136948e7176a5877ada32861053a5e8d8b5b1a266ba88d92953c132948bb0aa5d45b51b21c42c9792925468448ca5a361f44b9473dc2da94a4e2362eab78a90fa1eeb695d12eca84ecd4aba9e8858a186134c778e716e16e5d89da062b854845aea10eb684ba5e4a49e85a10348c8d90b16e176a396b0d61a60960c234c949363c91b1521bc3589b90e2bc4b8bb4bc27a498f732cc71041ccb0839a520d321c4b88b0458824981531c6d41d0498a71e4d331c778319061fc3b8bb1e640c4a5372666944f87a27a4dc9516d0b46d45b5a51742b69192b0ba18e97a8627a10b4bc6123c32c638bb26626c958ea2665b45506993223c958675d42d642d6d18e8d94216f1e65b43e96b13d49c7915214e9788b12f23c9d)
(k 9 29 0x13d05327a1449b93914e5789c93a574428a915b26e4ac26cd32062752f0c21ce3e84d8978a727d6702547729c4386f27a1849b90d13e1448590311e284992960a726cf7049a06979290a24d8a12f253cb388b2363dca58a921621c1c8751761bcc701f4af27ccb0930919321ce79875094932a789513a21448cd32564d85d2660532544794b25e574428870991449f09329cb312310e4f45384d9e657cc189d1de07992356c958273061fc508cb46c574b321657ca39ee2ba1664ac398e527a284f710e4dd2f0ba5b85b84c87393627c27ce520657c4e9664ac538af1761e699a4e03e95e4a8869322745098324e40c778c71522dc29c69a5eb586992318e50c4f8ef0e225c2284c863a461a69496612a34c538fa1a648c5d1231d42564bc9b96b0a248c990e225ca590b16e4988587328448caf01266992a1d43593e49c328c70c25d89787531e60cb595f11642ca58af18e2ed1b05793e3dccb10b24651c3789714e2bc438ef2750905988190b48c24d6b2361744793247c958b70d3434265291762123988493a3bc42d2715e5f84c84ca9634ca185da661a69595f1ce2fc578959521262fc5495714e2bc9e8bb12939ca191615e3a849a0632cd7)))
(br 114
(k 9 33 0x2de52849cb0a064ec4684b96256c4d94311624c358952cc4b88b2124ccb58a7162062a688d0d72952b28e62c57cd308716e9188f93e1a69793a25634ca115e27625a4fa6e2b42fca91032c2738f716f04ea6629cb315a66c30d6b2ba24ea59090d622c9d8aca5a24c604d323e67826ccd98b28e23cb58b596e9388b2764bcad94f1a62ce8f8af2467988f8b983995a23c4695d0b72fc9a8f74dc6192b246584cb15d1ee1dc4b85711e5289b14e1ec3793b12657c8496b13e30ca69960de56c9b91f0af32c3299e16e7392b09d14b2ccd703787d3cc998a559c91839858ace69834d5d4bc254548f719e5f8799b11a34ec1934eca525e5846799916e14a798715745f89d95229a9585352b28ec38a7a4614a84a7a08729648c79851071212678bf25eae8b12b41ee35d5d3325843f92b27a59cce92316661c4f8e710e1e66784d97e2c4294c30a52764f4d30f71e64ea6a9484d426d6b0b324ccf2ce52ca787f11e16f29cb70d348c2ccf314f21c2dca5030aae59c12224cd329c60cb71813cc428b3a464fc33cb314a52c6598618733d2f0ad2aa48ca696b14a13a5ba120b14aca197910e56c359090ca5cc3b88f1522b44d9ce8d849cd725e13b0471ae19c7930c48cd309e8c252c870930fa52c310d34bc3b8978574b348ca111e46ca50a127c4686996e2365681044d94f4eca39232ce1f45789f32c16e5988f0a547c4388d2f25349694729e39c9789f13a25e8d9ee0c346c6999e2fcc7)
(br 154
(br 97
(k 8 26 0x4a8bf24624e35c799ad16e5249d0ba2061848f1292fc992461746587315e724dd9552f25845b88a0bf2de94a9613a8686b859d6b254a117912a0e2b08b09e62846585d2aa9e89e89d17e2bc5d89127e524a59812aa5748686a04b2fe0d29e90b15e34c658e729a9585fafa2ec0a740c9d48c13ab791e10d284615d449c2ecd715e5ac5b94324627a698e731c0f26987327e2cc578c717652c34c3506f39c79a362461954f4798d74a4a188f12246c2e82ce69a5239c7990324e4a83cc31274a508187513d3cc9d2464ecae98b2a24fc2751f28652c208598a728634c6b98e21c86ab20d35bc5bd2b29e2fc18d8327e51c8f88d93b4a45fd5911e1a65853d07f12a4e89fa9649c24c4b88711e52c738a72468181cc9392327494a162ce6596209b0732fd1b19635cac9671670ba8597328e2965752913b4f44a48da3e2eccf)
(br 83
(k 8 29 0x5d33c5689d99634cb3a364ac9187b254348654cb3dc34c570cf0b42bcf311f40c778589ce49c1224348d2ec4a4589421de34c9913d29e598738b123c17e4687b1321a49d0990cf2464a43189d1525f87b0bf1362547b93b23473927194196679ae1ae2c450858a365b82651b092094458ad0f63dc738f315e2a48189d11e19e9384d96e35c254bb1424381321e46526c7b86b17e2845789f31c48c31cd31034dcb087ba364ac2ccf313d32c20631c679362a47b8730ba51c658ad2fc33d272b22527386996e43424e678cb09b24c2fcf71de2b4738658ba2dc599621364e88a0699261ec599034ec18e598699969193728e39c11e579e60f2a184da5e21c2b26988f2dc31d27059aa29585b93a0c231d1b0c72eca5)
(k 9 36 0x13e48d292de67c329991ee4ec2ecef1ce5d4ac86596e0a52ccc70a53324784f52935c32d030bb49c4ed370bb1969584782952f09b5ccb388325247cc192727e57ca3881a9e27cc713a0a59432925544998e61c8f92729e1fc4789d42c4197d2be6b840c6b966678cd9de55cae966166a188d0ee20ca689529214aa79552ae1664786d0fe2748193f2be24ca389f19e6986789b2c429e2fc6792713a5f4b32aa25e4996313e51c588a583dd0b13cbd9432aa58c53ca3a064d9574dc2069191f4ec26c35c3dca52ea58c8f89d2468595f24e55cb70791a61ecab93b20629458ad60ef23e5988f26e35c5b95719e5784d84e99535c939554ac5f459ca594f14a949e64c8638990d32eca189597e32d0d09b06793620c4e8c716e1ccafaf260cab92b14a3cc2bcb58c710e69a3613e0bf11b26e6786312e3bc9d8ca65434c8f2cc0b3545792be14c4b9270c251c8588d1debe9550bc9666b832a1a2a4ac8678d32be27c7793b246ae86796217eb58bc9e639c5084c95e2941a8550ef1a6294799762546592205293d1365844ca761de9182ccf742c0e6699621765784699e0859aeae94d12a2c4ab8ad15e584bf4a40f72955d29626c918af31c52c6993d2c26744a89e97661cba9593cc252418b31a639c4a4f30cb61c5791e246bc852a8613652c9d13724432c67a063063dc739032925dc5494d2c652caa9754ac48ca58c714239c4c8a92521326b8959ee50ca38cf1968685f89b46c35c658cf2865646992b23e19e488acac21624e8af19b1de8d82bc7931c2569489d29619e8d91f24631c658af2fc2fd035ac8b)))
(br 186
(br 82
(k 8 29 0x6134c618ad16e22c5787785387f0af2ec478598e625e5b8c334c21ce70b763c4ed631963dc0ee4792f42d1b0b30338e66193a16346c69ad6061a465244d8b71162bc5687731e5acb18b09ce5cc15a438ef1265d90b0e752c24cf314b32c7ba364aca3b020f75bc61aba1964b82649d40c166b78b735c0e63285b2cc9d8738f21643795913e2bc4e88d0b322c50ca748c348a112e35c52c4f47932c2846b08723e5d885ad60b32ba29d6f326604b39492a24fc48d47216564b586b34c1363c8d396632c5d91f12e24c4796b21652ca1a0607b34c5750306993d2fe524acade9d9ab12e62ca5816630aba8584dad614e6b8439769784589d13d2644b90b12623cc3048c616045ad4b46cc7)
(k 9 29 0x2c4658af1ae33c598bf15a142142698f70c232c1847b8ef4343b8b99762fc4589b09e8634cc24c8b20609718cc312321c34c6190329cb112332e5cc9e89b2564cc819ce1867986551f0869629699e0cf274ad09b15e4c8588bf1a617e4c86f0871ce1ce4d98614e9790b14d3dc1865899b0ce2b4f30319ee6589988b15e1e4a589d14b2b429c3917621c1bcc333d1b061b1e56414e30c5793d2de5889d0e640c5699548c6788f58446c274c30af34c7b8a69e623c818579ce13e2e8cb17634846c4c8390b224c278bf1a6588b891b184379932de40c298a712e27c4785d9421365691a18643433c9d35c46c27c6194242c5686195e0bab082d650976468919660e465a124a82351b2be51c4f92f15e564348ad0cf424b70d3069424c715730cc99810c252cae8951425994712e3dc998ef1ce186478f317621c30c3dcbf0bf2751b19613323c678ef0c79962fc9789911e8d90309139c2448696617e4e895ac22760fe869590ce2fc47847c9533c4e8f3206618378799225749790e588378aca1a47cb58cb25e23c5d9ae17633cad08d8c315a53c6b88f39c434cf28e4ac858ef1ee32d0907715a0e62b45092328e2783911a27c658569760792649b1232fcc705895921a0a46b92f0de5d8bf09530c2fc913624244b4a10cf2644e812cc31962fcb58f325c26686aba31caf1d46b4186918d712e23c3829198e21c568770d757c2126795d11e31c4e8510727142e86f4bc30c919330ee574798e70721755927a598a705f932244618ad5f429c4885d34c46c639762dc65))
(br 170
(k 8 21 0x9b8a6a5a29cae96b2c61374b49e85bc8f5344b4cf4cc1d4f313740c30d5f01aa3e9d89b93320646839869ad697861823e6795a26d37176428818d311e4cc848c310ac592b2c248c2a412cf30f317f10a618b334c2c46f29632c12652c8f42c2a252cbb39c42c2fc930de678a893327e9d84d9232762be679ee0cf176b5a5e1de30c2a8752be4ec568bb0bb39c658cf424162a68d31e660c568588ad48caf8c895e29c618a69ee264978a92dd1b0612848709624c2cd830e73dc4f96b0c31425b82b50923459cd312d2ec18642a7a564284a70552bc6b8b5846c9e9031ee534a709b2cc5b90a5645d8554bc264438a111a548569471962ec068231a6564538a92fcc7)
(br 82
(br 202
(k 9 27 0x4bc4b426c9992b13213a5b85734c2cc5b9ae2a4274b15bc508af03c85ba7a2143a8872fa4e8a15842747708225a658ad1762161967b8c325e2ba4f4919a65c47784cafa1cd3324e55cb592f2da25e105511de2bc4ccf3073196cd89e986338188308ce30db10c325e32c588f74ec66d3f2961864984996f0b73dc978619a62bc588ef10e2b86b84cd6f27a4240f1062bc798ef2ce5d84a8b110b30c438b715a478698c327412a5b4cb05b8d63dc5792f08a23c308d21cc4e8992a426c1041a4f72166599112a5c44392f13a3bc7d4a453c5d96f2961dc5b92d3063bc738859ee186b68a7a764bd1b17d15f07ba462ec8f8b7a5e27d8713a46c9394e1231ce5986990b13656c5788f1ae4ec659ee2ec81829869a7a39c8187d13d1dc48c8593b0ae5446989f26c5da5e47c12350c7949d5d1094b42ba698aea169f8978aea7615d4ed2924e4b48189d2363584c8a75ac29c1263185396105a9d88214c1e49b06b94e56829c795c401691f29d3b4f4969612fa2742108b1d454ab204ec658f64d865aa227c9faba1ac5756d3562745d903236a589e81cc8fa5240c2ccb39430b22b43b90b20647d23176ae92d13e43816640d3d29624c5d8cb48c3a91b25a2761664ec3b8822dc54ab21a67b87b84ca964f5290b30e41327389f35e26c6b837a0646c7b8bb15927a3dc9689334c4f13d2465387b8af2be2a49d2d6a78ac89189ea7657c3192914342c5b8af1e44789d0d734c52c2f30cc7)
(k 8 33 0x2da1a629658caf8ef2b634c4f53b24e0c34f4cf87711a25c939ae42c9b9494a44dc9494b27640c588931521dc918f31ce2b52f57450dab0c32ec2462b2252659ee0f75fd0b13d6641848d09940c5d8c357448c1329ea5e5244bc8728e564d33562869383131c4f52f2fa524c713d2b69484d8fe166b089baae57ca39590d32dc15d31cb316e77847922246738a90b32b434cd70d34ac798bfa161ee6586987f0ae4a8c308f25234cb106ba525db0e246564a38b71862c44b8a91962eca495724e3cc9581ee2c450aba2353d4a4575371225786185398e9683dc618d710a2a58710e1864893a12f61c7b94b16218696a360d3524ae90b25632c9d8b099928e50d3d0cb52c618951734b5090b0a521eea583b8e635c569370c347c5853d14b2ec9589ea5a46d33))
(k 8 27 0x918934a4868999762a427c619030e421a6188a09330c1cafa212468618de15e206619960b31ae618a72742cc61859a7a27a6589108b2eccf01c8578e2618598ea3bc2a48f8a733c3b84508232c738bb11aac81b8c319e40ca194b2a224630d6f37a23c1c8910e6584ac89f0419862bc9d2fc1269487510e35c2164f4a5a666790317622c738599321242fa9484148c4792d2b44242bc849261523783098624430c4b16d4b426cf719624630c3090b19e2442597e8d83799e55c4e8ef13e39c69a524bc5f8aca5a0e695854a1625ca5867ade0f726c9d94330657c979672ae39c778f304b34ca5a3640c33cb30cb0e42bcac97609924c378d320633c4d85397e236658a689229a969672165644e82592e25a1bd3d30c4f4398992b209330c5709227487143266154ab92b2064bc738f314e2645d86715e938378c317e19eac8ad1e6236658a6a7a4bc9107702f56442cbf316264579a125e2ec998ad23cb1)))))))
(br 133
(br 107
(br 143
(k 8 23 0xa493a2645096353c3b92d30c9a9550508f25b84a9593142cc871962525d849443ab2558628a596632cb78bb5d421c295730a91acc70954dc2ac27c3c96611cb1821cb712225c7329e18c8485999e2543784a9762b26585b9e640cad0bb18a15a558cf09709931d7316e3cd2f256093896598830fe0961326384722c4f83908358c18e33c4a9552a6b5a062a62cd930532524bc5587b1bc4a45d0a906749c469552dc13a4d4b328e0fe5b84e876206d381f92a15c2e8ab2aa6186ecab2ecbf)
(br 147
(k 9 24 0x4b46389704f96e13a2945b9864a4b68c5132534790c514a2e8ab28a4d42ac5bcb31361eca588d13258c5692a03915a4a89725a264cf16312a2846795210d4b4bb0a125a2545d8aa14a5b49695d24a4d4468ad28233c598599862dca68ce2d6255090ab0b72921e44d4c72cc2e6ae95b29e1744689f2be51ca68cf424a59ab13516eb18a794a14a2a4630b714a5d8629633cd2f05309795f0ba4c86f122599470650ae932298ad09b1a42e95f2a4152598721352cc7b0549361ec6d0a29061ec434990b627c4795615626c4797613213e3792a0de2643c83caa66282a8ab09b2743c91a1562644794d11a32a4aa1204c9661ec628ce5b81fc4d96e1c4be8912be564a38598de18c2d88f0ea27c2650309f25c23c9518a2acc32fc0ab3146f28a2549f17e1fc3c96f1224dca289b49402a5f93234e598264c51ec3cc4b06f53c1664c86f0a61e44b89511e214cf0971742aca128e1e6274a50c51e628e4f891132998264ab4242cc3cccf2b427437909234f7)
(br 146
(k 9 28 0x1a61454dcbf0d35acd694f16758c2fca90e61a645869ab250cc89830b30259161846997e3144d90a34c6550d2b263c58d2908b584aa845a8a4dc34c731a32feb7894bae1a632a9489d2aa4244794925c16b2aa4c97e294439356ad4f05fb1ea9854c548ad116165a72f6a38599752924b4b596316e57c4183909d424b79671562b46199e28e14a698c328613cb398e1a6274ac9531ad4b0a29372ce4d4a088f15221c678ad04ea6a4dc60d6b2b259cbf52ca98c740c2dc6994f1990bf34d6b1ab0d44d50314b2fa50c5288f2de2ad530ee6443cca7ab2252c181ad4b1526789498358c34c2954b57c4357557419313d4b28e4b44d854cad31c21d030c52a423cab03530c358a799e58d3b06f0a51849d95f16625c568932b24343983990a1526788f0da0c438891142314558c32ec2ea6384d86a664174499761e62cc9d05fa965742fcc506a69857cbf09331451cd31768482fcd32dc58ccf4bc1592cc53cc31e4568a915623c1e4bf96e2ec67a660c72942944f16658429e529a60fc14a4d88b31e1cc698650a620c8f07b2863f8af93e1a653c7993313e378ac8a9266a38478651742a450c9b9669a827465166498968770772ac489430be24c5987f32c1cc50c990de6bc798931224ccc188b13e5684c89d2761969990925a58c4f85d28a65c3799e28226e244b09591065f44e9412aa9a8a593e1dc264cf2122b29694514b58c4dc3f92d14320ca90cf1746286f09f51c27cd32fcf7)
(k 9 31 0x14b29a94932296a09511415d45b8851675745489d2f6979750c72e617e7bac661ca895b2c2534a9894a86a28419a114b424a89495f44244c97b2c65fcc898d29a5d43097d15d2ec424f714561c5b98a1ee17e62a6e0b7166296628d317658d2922cbc837aa28a8afa5b4b189b1522b4514b74bc5d8ada5640c459670fe33d6b0659ee2de62a660ae9ee2fd2928a2fa2945d97b1ee534bc9514bc3dd8f15a654baabe266574bc8852ea2ba97a1a167504a894d2c633c5694b18e2ec5b96b2125e52d07f1ee2565f90315a2ec6388751c59c2baa58bf306524d0a6e26e2e89bac2306be89ba1a25440d4125e5d4bca6a10e2965f986a59611955acd89992922dede97b585b552cb9949362644bc98158cbf9ad0f76742cd090be9812f6b59b32a623cbf99d34c1eea2a9a14a818beaa22fa63d8d16b2de674a88de32aae8a597d18a5fcc695d33a214a994d2dc5753b28e4dc3725457d302674cc8274a197f29a525291761a6be85732a23cbf2062964dcf714550420d612f29a84f8b30e613c9589713a2527b97b26a4dd2f0549354a4aea1a1715145b9910a61b48492f1453dc3c9ab2a2ba85bcb39431523cc4c9372be4eca51262dca39754cd4f0b31092ac5b85593e2fc6194755422d59))))
(br 123
(br 132
(k 8 30 0x314c52a65844593329628cbf93f0852aa54c43956494b71552344a82acc52fa2344a87724ac787504bd734aca595f0b31dca50b74b41fc9f8b72b41566993e0bea184ac5ba525f8599332c657ca697d25a2943994b24a4e85fa8e2aa2fca3a6e0ad24ca397d18a2944e8ca24a32c5f92d29a54c8f1631252b4bf92d2e21a6aa8b731c27c959470c52dc3f94b28657c4184c8c52962acba9512aa2964a97e0ab2fc910639662ac0f537256244ad0959a62943b88321523095899252164b712a4b4a68ad24a9385752510a2643288d28a1d4b889f16349ccf)
(br 77
(k 9 29 0x4d44193224a4f94d0a25f8970e621431ccab1a274528a114713e214508a52dc17e1849a88727653d472ba1cc428a114a10847aaa1831324f8611064349f94d0ee28c9d97131413513eb388f2ee4ec97937494638992ac554a393f25e24c4e88514253c9487313e2947509916e2ac63a3613e0c25f966282574f3147246998398ab079a4a47894a82156628bf18e4b4a384184f4344ccb708346ccb14716e2c49b87716616e28a2545997e2843f93e29499a4e0bf494495470fa654a288b09e5c4aa85529e1cc4b84949397e48c4e8a311e264398b32c427c950a94cc508479e62149112f11e27c9f8a31261bc488f316253c5b93312e49cad054856ac62c4558730de20c9384384e1752c46389909e504418a62741bd3328a92892b1a0b1494598990e6254a2845a6a7985696e2b2554a0a5a1e61e65696d28266c2dd8d10a16ec589f4a420d0d0955c429e799552fa4d4658bf2fe50cb18558ee1665689a98e8d99e04c8ca4a43149d1524bc4fa8211aa385094a1329a85fa464352b)
(k 8 28 0x16224a28cbf12e2149989332c4dc56956156a0851a8e4bc0dc51a460a65983993a27c18418492a825b4a688528a51c9994f49c28e5f94f21a9584783799e24c5189f13a798998bf0ae23c328852822acd312b13e5092215f2fc678f3256504328970a297e5188509d2aa1949594512a5984fa46584274d31425747d0b311423cb704188dafa5043083792229e9592d28e6585591e2cc1f5430cb4dc276488a31a62aca195f1661665697f4949787f13e5285dca958c6529e1b44f89195a26ad28a7b2a01d27c4989a95a928194a351cbf2664885f8fa29e588850e6094228950913cc5b85f9a62949901454515152c9a8952fcaa82b0e604f2fccf0cf3ccb085fa562f234caa8f364c2fc9f09297e1c45087726e20c7989f2ac1526790e21453cb712e5745693b22c2cc077037264b30d6798cb14f34c32cb9a56529710b758c2cc9f2465545f98a125132568a38ee15a4793f2c627cc7)))
(br 103
(k 9 26 0x7989a95a264ad8bf33626ab183b84f8a30a93160de4ca0634cbf07220c17620c6f1564cc588632b44284c92710a1841396626a25c4296b25a4dcac9960ba95a1664c8ca5542a8850b31d4c88cb2b227c0ea379352c44b24408246c4185712e194518b3152214911f4166798a317e5b8ea18c1dcb315631c278a927e16b2c4f316e1523289a8aa2c69389a8a927c4b5711631521a4419760cb1529a97517625c948938c71764cc4b92d146928b72b44945b8a321427c46cf32c65d427d2f0855f42a86f176a28a593514b5543a8a797627eba92f18e27cac91a0a92c4bb8472ce08e598378ae22c12c7712e26e1392d1276941bc258ab27e4bcc5ab25c4429224d80bc328a32e225c5acb12b25f4378cb2c60de5d84786522c46d332445b9610ee2e822c37810e49d1b53cb1156194912c22641cc9388312e4dc7989f14624e558aa8f31765993613226c65955127244264b11354bc5d9a509b5d48f8ca8caa4e52caa88daea2ed4f2b49517112724a5fc2788b2ee5f8730911461cc458ab166296bf9064dc4289709b10e7984d95212558cbf98d2e225c5494b25a5040832446f1561a42997e5b416292b4a136ba89910a5684cd2710e18d49cb108b0c48689393e1a42c4730fa13c21d7f10a5c427c4d87b10613c5689b9662147707325c2c4a912c638348bf152164338992ea5b93a13a2ce1bcb116720c4d49f11f2ec5dcb386f10a515551356845ad5f11b63c46c5d2b24b45dc4192d1a62ac4e8bf132928ad88f906296598a7b2a166b98a7a8a1224d8bb49c2525d93528624aaa8f31964b85998e6181bca3037a3e2149b96f27e5694f11a2ec55808a4e8960de5697e1742b48713712e5cc3a8c71762b455a5e15649c6388f12e28c3e8bb0ad5542c89d2dd09)
(br 99
(k 8 25 0x9b8cb24a2828487559c929032361e451583584d48929090e426c7b09b17f27e1dca51ac5559114749c27d971230a94948d8ab13a22c4c8b35d44dd4b18615a2de8488b2961f4938c347c15a5988f0ee5048f96324e51d2f09b15632cb19272be30ca3ae614327c585471962a44f0ad2fe58c618ca152294264ca9252ce1d4a086510a6949a9712aa26cad09f15a9b828ca50fa2cc54abe14a6185694109648cac9032a652c3b88d12613c338a90a52dc4d90d186a381bcb38992b4a69831674243e8c349c1ec4f8ad13a2c60c4a50ee2c69384d95218424e5690d51d2f38c1bcaf91f25e2cc849761c60b738c9f34c264a29030fa4d44945184d8aa4f8c511618420649c329363a8929a62122c84c9262ecbf)
(br 95
(k 9 28 0x24a1554dc4190d2ee5c49496308da7e4a44f92526cb12566588b29626e6985892e14d27c25cc32744fc69a8e0818c32a62343e9292565889f12e6594714652c45a3e1865b8619291221d48f86f24651caf92526e4c8bb0ab2b41a627ca589b4dcb18c327e5d4558bb42421c5044c925244244a309d58caa8bb16e9784949d0fe1942ac3a922664439a709951427d231a15844791b49c4a48d91f09d49c558410c21e440d2b103236aa8550be21c4d8b71062ec5498a2962aa46d3f0eaa589315628c4c90328234c9291b246488690b38772c447ca313ab184395a2dc2b42dc588ce306c68ab0fe40cda8a31222cccaa4e15d18f46c2f86929625c439031262b4918ea4a57112514640c9a8d321a4a4918b715a4f82440ea4c94f5bc81a7e2746995124e694918b715a4d52b04d56328e534ca92b49ca909f16224e57c3f8971664a4699432822dd251261945188d1952a4b88fa12d2446991b2c65544f99f08b1549288724652d4501d47728e27c54846a8a1541a8a396249c5692211427c93893ac651d251252dc69ca3a6a9786e4a694b35a5f4ac9a110e2822a94913a27ca299f24e57c9128e9b826e4ca964fc1e8d309d24a4b92742412e518b31a616e8d8958a349c3a89b95640c5492f314e3)
(k 8 34 0x1e629428c22c5649d0b21a49a92928a9391b132284ad9865cca09333cc8481a48513e58cad94715610630d1f13655445a96093a7e618d61c69596e1860fe47c3b8a315665c4ba4e26c9695b28605913a9395912e6ac3b9470ea24c5295311628ccf96f2be2ace321c2dc23e53d272ce23c8d852a9624cf312e9b88d14724430c314a340c548ad0a51530c251c818a359c6288187f564294911524cccb0a28cb2e61ec9592d26648ca586186d09e1ecb892b1662a4519c627cb707196eba84acb74d43cc9b15a5542a87515624481847a6e5882cd0316f28c658ad1624a84f8a51293ccd301bd270a6284528332ea1042e89312ea78b309e22c618a312220caf92b0ad32c4a9032865d81cc2852b13652c2947d2dc5888713a4fc3b895152314aa91b0ea40c798ad12249d2f))))))
(br 132
(br 123
(k 9 36 0xaf95b2965f4a793f26e49c4b88f0ce58c51822c309452fa1164c89f07328c2b4af1c69185592217d48c9d09128a2465192723425658cae94b5145195515a56c8f94929e4fd7109513a5144794f26e1bc718912aa4a44b93f296a097e3bc2bc95a6610652c2c628c9397f15e9188f12327425867314468ad2dc1c69194a08f24e2843d85912227a4f8a32b64b49487538c56a8e1562bc3987d11e5fca382645087d15e4189d083294b796ea98a284c94b48ce716f28e284a79371224fc938a52661d44f84f9c62b49b0b8975292584a08392da4f49695d21a4942645d1232b4b193727e49cbf2a6a18718b1956264a789b29629c38cb728619c87052d4526e918970929c6a395524ca6852ca289b21a1d4a0a569782465593d1461743e9c611e5294312a22c53a762f624a51d3b13b56c41827c2848d5542cc3b8569c627c518392a650475039aaa4b4b18791261f4a994107a2284c8ca23e5557105c4311465694a1662dcb889918427d450b716f1ecada8e15d264b78a528e554c50ad2752304b4a2a464a4e30c2a198e12f4acd704ca6e2cc3696114e0c45087d3426297718e1563792927a4f94d1434bc4988d08b2dca39530c51424a44199312e53ca49812a251c3e98d27a5b52b12b16448c2deb8a5616e4188f2ea49420c6518e2524d89310e28e9b8ab0c24f4a50b755427c628a316608a5b85f0aa534399552fc17e918a298a4cc9b95f2a6534479471064a8255291666b826419ca52be64caaa464882dd2317e23c6393312e524b695529a4dd2d0ab14e3bca692d11a4f49595329e4bc948914ec28495a1a698af8b71061744cc6f2da634b994518a16e47c3a97527660d2b30e4dc4dcafa4a35c2ac9daaa16e4a50d0b72a6be8528954b428a52a8213f4aca795511e4b45f926534cb09296632c4692f2aa51ccf)
(br 119
(k 9 37 0x11f12b051a3eb698a634ae97d2aa5149690d1554947394f0629c69385188d132494a295e0ab2ec9514b5342547392d2aa534af88b17118a8fa660c54ac9294d132a1828d4b1e452c4592721c2dc9e98e24e4d88f8c518e4349f94125251c208990ca5844a94524a53ca189b59c2ec998c716e5985188716626447cc521a2aca19415d4314a3a6e24c574ba8ab1322745995727e634438af2aa534a093721a4946394f2c24b44d8934ec2565d81dcbb47d2f02aca285d10a604c69550f251c58ca33152b1665f48692d26e59cba9250b349c438c735c1bca38b715538cbf092a5e256a085fa1a51cbe85992b3024ec9b86297ea595525a4ccd30419460c50c25b9761dd5f2ee5aca999d32a494a898d2fa5e44996134e53ca50fa1e42ece312a26cbf97126e1765985190e176698b1a761465789d0a3176294c71632be5d4a693710e2cc6386f0a159c9daaa0e64bc9386510a0e6a585d0f229c5789510e5c4529ce0a32ec2e8990bb294499220a3314699431661ccbe94529a21c4189d12639c928bb2fd1b048a3631c5d91f24e34ccf)
(br 105
(k 4 5 0xb717ea68991264ed1b16f2962ed47)
(br 115
(k 9 27 0x2ed532944c9272ae4fce3092aa62a6aa93d2ea0ab47c358791532554d4ccb084d8a123c2ece312255cb097d276a68a524a3387d12629aa18de94f1aea38c895a51429a5bc5ba3e554a297d13b4943789328e50cc715318e9b88f97e2964cd4105d9c656c938a99865345f94128a4ed2d0c72a697845819c872ecab9270a528cbf92f13e29c38cbf0e32bc54c719420af2fcad0a324e9b871a760b19325f92f1c613c184519761765085f9161162955709b15b21c5da7612f2952709b30cc70c714a17e7196e9183a8bb16655c2554b2fa4b4254bf0bf694558b710a13e286a3a4a4fc515372be5342ed2f1ae8680f230d5d28e17eab93316e49c574c7132234b19a5282544b88a58c3514574e548c9e92f4a42cc5d99e05d2ec52850a461bc2465d90e24c9f88f15e2643c84895512655caf88323e2ec5784999729c26d8308738cc305389b28c4987d11e4dc47c832dc2944d95118e514479374bc47c4888311e1464d8af26e29c4a8a51262643cae612249cbf09133c0312ecb3b2250c282238952fc938852524949d859cbf1462bca989b16e4bd230872944bcc72b51b)
(k 9 42 0x2dce546c9492325a1e4be94524a5541fc8311e1ecbf0fa4cc394af1165743a89b04c97e4884c94e1325686190a14e5083148732c1cc4c91a11f49d470b729446d7509394a1c49992b29a284bb14725c2b657aa60bf19651c45a462ec3592523616e284458b30d626c538c225c6184387296e1ac928c349c9f98e0fe30c3954d28e724c385997e29a94a7a12d31c31d3d28e1ad3b01cca9a3e2ec1fd2709912e1cc9398e4cc57c270854dca296e23e9d90d19651825cad0972944589b29a16e4e8a111a15a4c8a6a661d44884b9534ac2fd4108748c252528ad12e194388751225d93b52c4dc6194718e49822c94a3e1765794927e50ca0872a4e4f449c48c6b26e50d531a75344793b09e96e9984892e29c8695617e2ec2ba1cc3795a4ec95872a96132628970ea21421cab0ab30c394910792941ec771662ae5dc9ba660cb244bb0c318a0fe5d9230bb52ca68b30872ac3e942025a8e5f8ad1662ec3f9468f828c638bb0bb53491a3e0e69984f0732fc4b96e29c2764cd1f13b4f46392b2bc9f)))))
(br 141
(br 123
(br 77
(k 8 28 0x508c528628c948a939c468b11de1ca5b9ca588ea514939512fa5e4ca8c512a39c4688b2fc2ee72ae21623785f8e529c39d4d1232643bd3b17f15e5685bd3b1ca22c429432965fc3f88f17e20ccb0e52469985294d2523144197f2c614e588bf2faa7824a1bca29512fe234ab1ce22cbf14e09e4c92729a2149994f2ee11e9d92234e4ec94899a9a554116c18aaab65e49994324e214a79292fa264a494516e9296d02fc6f2a44c8b750416615649ac60bc9b9330b16dc58da9085634a888b1ca126a7849afe162aa82cc931161385189626a658494b162c73855a760de578a795a4899e19653d2b1550994d429e5b98a38c9186f18e978a088524e31e2dc939a533cbf92f26e294b393b0af25e9185b94e4d4f3)
(k 9 44 0x264a087d09a9b32c692899296545230961dc1c48b0fa282469430b315c2e85592617cc382652328ca68559510fa2c49388b54cc58a09965f858a9e4cc2ac19d2729e1dc2e8a910a264518b329cbb88f0c629e2144d4a98a319455c7711e1f44a84b08d32c3784c8cb2b455c9d0ad1632fcab24e14132c939330ee18c5987229e0ee929330c61f45196226a2fc56b16678504b324a32c33c930a620c8f8a71564389183da4a33c4e977065132a9828c994d4478870554b32fcc9977152214931231dc5093314e7782986595a9d80ee4985d12a2c4aa82f0826dc939662ac56a5e24a5045393312a18c43885156284499ce16632c13249cbf2ac99a562461751d49929e2143197725e4ec439c61351942e9250961f4998a315a1bcf324428c1f4b331429e798e30762b4318a12dc6385994f0cb24616e52c5497153da31231ac2dd2f12b3bc4dca18a939c2ee658e714e4bce30e31ce23c20cb71263cc1d0b7156568d196224424c969712da5047992f1de39c32cab4ec52ca798b2be1bc0e8ad14e14e9d98e15a24a638e50c738c3b8f3256264850cb29e1dc8f86594e5e453cad30e1969288f1de48c978e7132b794a1ce4bc9d8c505fa4a2545089d11a196bf97906f5c47383ba664ac554c52ac23c658412942c49315a09e4c89a8c50cb294a285489e5bc558378961069289d14624c4c96e0a932ca78398ea2dccf04888f1c658c930ba4ac9193518a20c659660a523e5487d11a2c4314b72564b49a8930de26453867966798a7879a4a2dc538cf49c24c538c50de5c4528cb31caf))
(br 119
(k 9 36 0x2fc2ec4c8b358caa87329e15c0a8938f61fc418bb099166498a928a13a53835155152468552fc152a78a33cc4a8a58bf0c659c2a87511e20c3788d1ce1dc5190e1552645985510a4ece30cf34c14e5fa561662962e9352c618c738599c60f43787724e2a42cc459762764185f8bb2542ccf306f4cc2fc930e323c5185fa5624e4c84a94e588bc92b0bf49c41893a4a1627388697621c4288f1a629cab0a31c61f4459250f22544394f0ee509222fa296524a294d2a62acf33143156105984bcb31061dc24d292764954f2ec3c84513a4dc439a72460872cc4a8e713a22c478931421e65596f27612c38c830932566985593b1ce4bcbb3141845d85987910ea79220ce34c379532e24ac97af61765894a1760963e89d10e214969371622a43396e246294c705f95215f2de5d9ce1627992326e114398a79421766987910e1265389d0f304e97e5593729e4ccc508d59c2fc918e749c1764a94a09d48c498c51f4314b794617624e799661565e49996b27612c9296310e29479892a4e4c83996e152554c72bc246548aa8910ca53c194a90ab2349397e1cc2deaa99e17e4e8488b31062345488524c1ce28c399322ac678a725424e9589d2bc31cb70b33cc528528b71e6644499762aa2449587315214a146379761e45794209787b244948919525f8cf1761065b8549e62941165fa6a17693879a565882ed7110e4d42549924a132558489660a3152b18a12b64bcc72662dc698cf4349b)
(br 121
(k 9 29 0x5885d0ce294bb16e2b51f2b620c2ce8f91e1bc3e92712616e4c8b98af1ce51843a7e5042bd2b16726c23e5d95f2461e49d9412564fc4c89353c56c4c8a529e978498b74dc47c47c5d85d95e12226c8d1164ace70bb19ca68428f24b4558979262dc0872eca516e1f4968791329389d0e74dc122739462c4a70bb1524eca89530ee20c4289110e4b44c88b24a28c4794126e644498b71362ac5896617627e23cb713753c5992b52c2dc47caf12b0929628faa629447c792061629393f10a14a9d92928216e4a4a69552765ad4b0cb9ce56c558b33065844d9412be1fc0dc2895e52d7d0af24e3785d4e74d416e8f88f89b15e255271662ec5592d14d2c4870604a4a565551f10a4fc3295117640cc19610e726cbd99b2965187392729e5fc1755f3421cebe94114a4d447c3708fad69d94e29a36214a58a4e28c9d88519cc30bb16e52cd3045828c913226ac12929264b084d95a5ac1c8a5a4a599270d21323e89b94e1362584993a0a753c2e96216239c9b94b1cc2ec6f30616252cb705d24a54cc79450548de2d658aea14e9788f96e21c73853a4e1e45195e2fa29ea98b591f12c3793530ccf)
(br 115
(br 134
(k 7 18 0x9b2fc4793f30c4685894e0060dc9d8a3254638b719e17e30cbb0a13140eaa59322c64ac4bcbb21424426ab192b14e5f8cf2a42ce5d97619c4396255c4795f26e6949f87d19e2dc428c55bc2965d92f16e1f456d2b26a93868d630a72ec9595e1622444d94914e28525)
(br 145
(k 8 28 0x2fc388672762ecb130c548a10a7132578b3b3e0ec3182ec5697e4582ed6711617615e569552fce315361c33e2ecbf142a5824caf2de628b38af2dc2a6578b7294162cf8a5ace2949d861a8618d7f0e315129c770ad0e629661892ace4ec52a062a23065d8a716e2bc6293b07f50c294e50a72b49b0a5186264398b116e20c9d9330bf2bca30910ce65c5497316e2b460c4a88b14329c51976bb84c8ad0c65844d4568ea28c5b8a52769b8b398e1362825f88d26e31c3a8b113255c529672a61322847295516e31c52a8a2bc505a32a231420659cbf26a2947295526e2ec5b8c55ac505874bc183584871321f4a996b2b630d27)
(br 57
(k 9 25 0x50412a0915e4a923e28d6b2de5f855a6617e538588fa0ab2449b8b125247c9996133c4ccc505fa5e4d8579322565b8958bb0ea2c42d8a32be528458bf19e2848f8c515e4384dc5da8238ca191f19e1bc958af49c12ab393515617e2586f16e24c5292d1c62a657c578b397e18d535832524ec679620de438afa8631a939410bf28cc30bb11f12229c5185dae626c819622dc718850a13144c8a549427647cb12869a9860ee48853ae62ce71853b3e08f30c38d9f2f2174bf0c34a44ad4116b2825482fd752524ec9996f2c226aa199e33e9b89d9293142fc9494160c2c44892614160d27054906214b70912a24ec4685fa6e284629362822c4558bb15e9784989109120c996f41624cc929412ec628718494772765045d30c296176a696238c9492f292314a082e94e28cbf1732ac29c5f8c518633c5589911e578b1a8617e498728a10e530ca08948c32ce214a0b2a52c5052f24e2652b09918a5b89d92f1323149b644a68b70de4a4b1276504a19370b752c5ad032fa4d4498651462ac97973152092956488e305d30c5b89311a28cbf09316e6285896710a2843f88d13224c978a319e4d8718928a30ce5f95e1862bc7191f295a7)
(k 8 29 0x24caaad64bc2fc990ca17e728728de49c5b87d0ad16e1bcc71552a428c4c98615e2a4c50c704f2bc2fc6396e21c5546f0a095abe8579160de1d4578851424885fa4e15a5285292b29624c5f9862822a4a58751c62bc5b88b0a931c4192b4d4644958ad10a2dd3314118649c4897615f15e2ac428b717649c4d95a284504af98e142618c898a4ecb08a54944716226a2bc118c240ca28550be2865d8e30f249438c494bf2564894b1452a45188f2c42fca692614529c690b0a4a938852821523e85f9913142fc418e31ca438a2819caf2544292512627e3b83c98a1621687d26e21c4794208526a618c52dc04187628ca18492fa38cb124a4ecc318a194348719521ca438af69c1c6618af0c30c340c42a5649c6792526452c4c8af1462c49d8872945d))))
(k 9 29 0x18f14d47cb129610e6382ed275f4a092330c4693b0c703311e938a72942bd3f0d619b1235bc3088529431d270a219c3a85d9ca26c4791f2561ecaa87d16297820ca531425e52cc74dc294930b326e29cd30c72466582c4c30832569383d94e0de4683792918e29cb884ca5e918398c315c2642b95a24ea58c50e52a41bc24493a462fa978928992b44bc5895f63c2644b0e522c49cc70c347c2645d21c1229792624e5d97e04997e14e63a5e25e8f9251164cca309b176194872525289313a29e5884514b49459c7d0e519c9982c49d30c5b4791320a5976af90625e53d2b0d310e5187289b1862642be4bc872ea2645da9e2a4a88930ce638529290c30991a48733a2c51f05043189b2944c8a789b29d2f5c447c978671864a53f0b11ca1328faaa24624e588990c54bc5195e08729c4b4c724a2c447ccb26656832ce528228c59cc516234d3703e80764e90e1ac949ca9387b0ee20c57c8f27e5c447d550735ac554930772343952f1465f96e0ab54c5ac5f429d4126a0de938c52aa5f850976618488a085f9862cc322b59412ea5bc6f34230c4c97b2de52cb097e544ba9411629aaae122be8a306196360ca896f0be53c29a4956b644ba94329c2c426ab98c5afa2ecbf49c14e15c5597b5acbb98f34249c209751a42b6be9572ee584c191f2a25b4b894b29a5d41bd451ca30e9a826491554870990ae62cd087729630c438fa0ad29c5994d2ee254ba8ab1762a4519266787189a94f14f34c53d7728228c938530ee2b43198f0f60bf33c428e50a62ac930de59c5d92b0b338c9118a978378c3126638938a896725e5f893b1e18e258639c61cc6593624e24e4ca4615515a5f92f24e3942fce34dc4bc30c48d2f31ca58d329426c529432ce2a22c4cf4ed03)))))
(br 134
(k 9 31 0xbb26a0b756c2c4bb11a28c4c896a8652cb18a126a2a43c89f12a0af58c30d4713e59c2cc575632d62849d88715e5184d8a595d10a26ca19522c42a6b7ad629e27c4a8af19c494a32ec2fc6196e15e2fc4284388514e548248e33144c8b755c51c5d8c315d58d2748ce71592965fc5596b13e1862bc2fc9b2b2494538b315617e5d9350a390e2ac5d8a313654a461864e871a7263852cc32c61c65f89513e5ad3f0debaac65143e88516e49cb994732257c55d6708b1861fd4b1231665b499085166538ab08b26c55cadad67389727e28d2b050853cb12fc5392b39c4787d0b10e349c539662541ce4d88f126254c505f9c65c4ba8932564c84c8b71c65189d27e25c4f826c9f0c524a5ac538a913a27d2731c1ce939564ed2f09b256244d30a39469b85f8c511657c969711262ac4f8a38a90c75c4a289513a2842ccb114749c62849c832ac24e51c4189314e5f88b13638ca78b30b61fc1c87b15e4fa461229f892a721620c64897628a51c4394f18e2845898d18a49d3705092217e2c4638c5156919a609d244a38c52722ed3b05189f1522cc558592fe9196e7782ecef25a2ac9f92b0ef34d330929332b25149aa4e4eccf1960bb4cc6589d0b34acd7062a6618f2be2a52517e29c9f9962ea4e4b69792ba58ca895328a5bc5f8c5684122658ba13351cca93b17e29ca7a5a0de6b94305594f4b49292624a4ec62a6e19e35cd314721c2ba6b9472925b4a893910e5d4b895b122314a69535f450c9dab21a61ce95a6a2569384d52529e39c5489915e2dc4687728e54c679272529789782fa9c9562dd2711629c598590c527c468b10fa1564892d2e214e9589312f34c2dccb1334a428e9994f1324bd3b12b4d44e4c738cf7)
(br 143
(k 9 26 0xbb2b21e69a88b0ee6785592e24a598598bf29c428459ca5bc31c58cc72c6be94f256979331161bc418972ee54c5889d29424a27c9138c18e97a6e05dab6be8638c2272558a99e627c33c8b14e43854ccf13e19e438490a615c719571e64ac9e8c732c26eac8be88554c27ca512a5d4a68c552c4bc7287194a3cc7d0678de1dc4b89f05596f2fa25c4a97e9785fa6e0a933d3514219e53aaa12219652937132314294c71371f4a595551c31c558991e618e2d6978a312a564379331e64ac458ce18e5d8558a266c2eca90c71f431cb793a0faa986596214e5fa460871733ccb88919ca589390ca5541d4c508f2ae5982fd7d10a314a789719616c4593e09f23d47091294508ad828d6b2e6b794e16233c7717613d58c9388b17d4e4a582f12e1dc5bd5508b2ec4f4f312708555c438970ee4f9560f228ca98518ca21c54d470991dc9e8ab176638d899b04e8a748d6f0fa52caa89728e9598609d24a27a9a8a109d28c1a4950993145642fc4b54c31ca51532b2aa8a7a8e618a915a5ec4685f85f9351351449c83115a51c9d14e6780a24d49d14a2542e629ab21dd7d00e49d52d6f2aa4f84d4288be9862b454887274f307332c51d371764acd7)
(k 8 32 0x1394dd6f2a6564a289f17e24c3e95518b49d2f16330c5bd571595fc2cc7b0c70f6d599b1631ca2b4c583ca5eb584f89b98e62826c26c499714bc6198e5544e897a6e6acbf8b11ca2454f0a8936a588b04993731c7296b2ae132488c334c27d3309a95a28a61858a6e554b8ab60f2418b3a560a92fcad9331412445299601ba5e2ac4195b14e13cc717e5d828a9b95b15b1e429c3aa9e554c71272749989114f2fe6192b162a389b93d2969d85d9e60a51323295b26e59c25e52937272638ac9062fe3f84bcac8732de5294e12f31c9b94618e2ed6104389384f2645198e234b08950d64cc4988b14e20cad0bb0e69589baa61631524ac498a71761cc468e518a4d97e09b1ccb10b89631766542a9510ea4d4aa8b11ca2aa3997e4ac0caa28b329c19495142132568a52440e61225f9570fea28c730c21c2fcc727ce7)))))))),
(br 114
(k 9 45 0x2fc4883b0d629c9f8971768f8db2a251c9d93310207332259d1b5345a8bb0e28f9352ea63454c9aaaa236a595727a4ec5793f28e5445dd294ac338a311b23cbf8b32b2252a1853a4a27e5fc9486d28619c9396b0e22bc518811662ec6d93b266b78a5812e5a84b8e624447a3e28c5387f53440847d1b4ec9f9592a251c9e8b31dc4ac798a727650c3b8a997e4a44712b24e4d8ad12b5cc2fd230c889306125a0f4a596a16a5d95d1466745c52315a24694a3623648d8108e2bd5b08f27626a9489b0ce50d4f0c6a565fcb98b32862366789f94b56c1ccf31334849e94708e69ca795158459c4fd5b14a0ee9992d2de544a393d08e53d4508f09726c578939061fc488cd8931cc48d67147246a195908f5bc1229594e28c4acb502f11e2052d1232de8f84ac730e21746793b28623c5692346c5bc9589b1234a424cdb08b0ec9d96687840826d1b4d49d8391461b44a8ad2b2266494f32ac9c8dc9510725dcab8c524e5ac319333064d4a68b314f514958f327e4ec5ad610b34945d85f93f46c2d68d99e10f23d4717325a53847a0a2ad03)
(br 93
(k 8 31 0xa99162ad1f28a2b4878a115e10f53cef24a15a2ad052462563383588350c2449486726c464e307321e38d390812862e84a89b21e16ea28a532a2bc50cad9de24e6792912338c50c9d9236944ac87a6a25650c439190ee38c919220af49d251293cd0d086875284558872664848f8a30b7254b505f0b554caf9352562dc9da3e49c1cd6f10e36ca58911dc66d6731a56c8682e88315624486a5a1061068f9c610f4ad61041a1a8c8718ce1c69289290f50c14ca315b19e1fc41895a1e17c9d92905092d56c798b70be4ec94ace4d8878489369184d95a8d84088d8b529e4d9331562bd03)
(br 87
(k 8 32 0x8c88b232a388753c9491e2dc2d8818d619c1d85f2be55cb19551061cc276479e64949f836ca288710628c8f11616c2086b43c53d050918f353d0d2d60951b6b089346c12ea993f20a464a784bb2a48c4cc9c90d27e7985701207c174a704992ebf9472b60d49e9034ac26a54c7325a564bf97919e5bcad90d28e4a48da4e25220648c54cae95b59d1b1954ac9c8adade2368688d86a18156d2720a28a53cb79572aa20c7993f2522c68ca7a2a24ac9190506ace840d5111e48d2d16f256a397e17e4d44b8952aa4e45a8990bf3cc4795927655856d272ba4ecb195507607229c8c82b2ae58d0f24a4e4909052d64ac464ab3bc5449d93f03d1293ccb189724e8d82451b36c49cef29e1634354712948c56c494db2ae2acb5955276a9846d2725257ca391927654460d532469583993f2de49c6287999e908628794f422c958ab2b23cc6793b2de9c836925414e3)
(k 9 24 0x10f1360ea5688d9e62469c8799034944e48d9962da29d0d04da1e7792108f09a95a8da3e11b0ea22c4d95a25c9c97327aaa893a322721d426c6d15640d050390465282948f19641455824c4794a6542dd0560c508a711b14e3b8968a52464d84d87523e29c6d14724647c8d89e91943ca2826d8329455aea0a746c46c4f1de47cb98732725144994727a4b45144da1eaa833a4e48f294aa93d0ba2843908787920a53886a8e9a8c211e36c4594b0a74a42951924e54c9085385287532cd385d46c29cf31560a71968ca8a21e8185291f4e45149a88f43450c69d1f19640d0508d95a48cb993d28a1745292128623c8692723251c9c90314c0ea6048291e2844989908e2463e85d0da7787a10323e4790f10546432c319190ba8d88199d21eb988d9192ac1568290324649c879450ce50c0e85d2ce39826d1b24e4650d06b14e23c87903236236aa89b10533c869476e45d4928051262b48f8a71565152d24469d4f1965ac2195f4acb396f27e23c9d8cf2e227eb7b06aa8bfabe489611362a29589a8e359c33c4d92b25c52cae85baceb18718cf5e44ad2712b2ae1e44a81514258cbc92731422c245672be49c9f8b3aa6ada3614b46cb19814a410295a062c6778a30818e348c184246b69222ea9a96149c1852930225acc8792a24fc5acc3a5611e9095751c21a25a23d5b2ae4ac4387319e4fc92879156565272aa54490a720ee23c928a692254cac92327251c23d4f24e4a4358ef4cc55c26c58cb88872ce55cc3a5225c9ca565e455d47146252938a689d882998a3a5a1964a51b14b1364790319e87865832ca98e32441422ea561264b9290914ec4ac9916e29687a3628cb994f09e564a393947cb5)))),
(br 98
(br 107
(br 129
(k 9 29 0x61d2106dafa3ccb893927a39cab89353caa93b2960634853712129433c6d8f35ac5f54509f44c9f8b8ad66b4e29a531a58c9f93d32a29ca789b5cc7399130e5545149394b2aa535532765f49913d18d27a9f8a2a9a29a9b8a297d2e22749f8bf24252d4f17d28a3795714f14f5c4da9951e649c409812c22745c57d26e484a6aa64ecbaa3208a36c27d211635f49382654f2f256c898850d628c5fa9a226338af14713e528abad642cc70a7226306859552965f45297115339c4dd3b0a35ac36aa697528a684ca97d1ce1ac24d6b17614e659590c214e534be9750f26d861d474ec4f55746428e53432d210ee55ca58af17e1aca989d464898ab84ea7eb592714642ccf1875b56f15b15712652cdb0cf5bc27a8ca760ce2fc9e88f42c514e714a8785f97d12a52c519192424ec399611ce10279a56040867aaeb5aa61fc4192b15e15e7984c93e32c528bb1462fa6384a94e176b793747c26e11e9d91f2e2c19992722d6a28b18ee08f33d2727e2b6ab8aaa269284849397d5345793f16111927c8584fa422bd4714d2ae12d9505bc428a64f92715e22cb0ab211618c4c90f15e348a28a2ade7384c89d2aa2bc9290b21e44c5549f4ec2642045f28a61c57843cdb2742e8a68f24ac53c93a16226a38264db5f4228de12a36cf323e1b624e85aa62c24ec5e55928e2fa8589d0e25344a8af2aa11628eaa8db484232b09e60454852516b5148786589d47c27c232a390f36c57a261325199e14f27c27c6313654c578e7146265370328814649b955157534b58990a5aa62ed1f14b0e4584f302bd2123c4089d1e654c4c97d51c27490a7609d4f51311951444d2b0a71372a6ab8f31325ac9f97d13647d2511343c3cc4ed2542c930b8afa1bcad8e713e65485879ab20729b9571754ec5152b29533)
(br 137
(br 146
(k 3 2 0x1162bc504a5)
(br 95
(k 5 14 0x349565bd1f12e5644f87f10e33cbc8a30bb16c6d941)
(br 140
(k 7 16 0x5c54128a5642944caba61d3d1414ec9b855d416345c56f0db6044f4408870fe16c37927196678b793d19e6acc085cd3f5d45bd3b1062e6a29474cc4f4658cf1452665bc93302574308a2a8e3945281889ea8e459215e432c32cf319e604ba96f2667b84f94725e3cc478ab19e294af)
(br 185
(br 41
(k 8 22 0x32c5589d25e42cca8a50ae9025ac4fa7625c214990a328e4982695e0f72665591f2d61aaa388fa1621e4cb3221e6d84c84090d04c9027b9872f25acab0974bc518499961966d8a554c1ee354ab1e632c6d99e0312bc2649f1461cc5d8db0db1aa288f30f724e15ea992f27e5587b99e359a94ec8114a1574cc9328e69468539434e185d487926cc8ccada2a69e921153144308a996b47c728ca25e132c786da8e28ea690b51424c42c559572645d89f9b632c5798e15e1aa5ac58ccf266498999963dc51d0b1a125e42cba9ad28e70d1f42424cb58319531aa408168ab36ce18c18d21b42887925e28212c6f14d4ec2acf313f19c2ac4e9b338a6844994714128e156999aa0a22ac879b611e799ad2bacc8610db4245044284d31ca114713b264b69572964ac55d8317632227c24d5d36c51caf18332c196a6af219630855b0e23e19e499474242f6a69a10f225c518610de6dca993b2856f)
(k 9 29 0x4c93328e294a085d53b10f24c8f09306a31ca294714a5045f2d61324a92123e16c264518e227cb78f727e13467a760bb1c51f12e132144730cf1ac5286d0f24845fc8f8cf2764084586e1462ec559892b233c42c510996948507139436c8588b08b4ecb58728ce47c4b84999e2ae7984e8f71162049d91f2ac6f19416f1a42f1463cc679571842de4fc932ae43d2b0312bc18e22ca08a312f2829e96b2ae25c9984ba164dc932be13d2a66846547c2ee36c6530657c5da8e1569081892b2bc309ad42415618c168790a224c4f84d06f1162bc878e20ab4f50916b3cc2f19e658498ab9563dc2789793e25c294bb13b28c2145b0931140db24c4093b19e0ceb5893a5e1ee798de25c518610b632825c6f32c32d0913312606242a3e2ae42465a560930e63286105a6f4c695532a5742286913347c848cb1345781e4418d25ac518970b624c5793728a2940a92110a4a83a21213f22c5789f0de18438a565082766d9162844a8572de434678d525e31c1bc3996f19e25c4093f0814bc0bcf307236c204a514205e4a89da5627a6586b2ac33ca30a12bc19e6a8370ae504a395714b25c57855d6f23e2aea99560e2195450734dc18c4b98e12f36ca39332765d53f0a6aa65049d90b28e2bc4e53722c574a68ab14a4fc578cf06e86855899204194f304b3066592610225c3294d0c20c6458a310a284799091e441))
(k 8 24 0x3dca39711e621c27d812de212ab857abe2826d8a098142c55c49cdb4cc4cca68af2a6d58558d61264c8a58ca14755c5acae88499625cac9791b629433c8fabe19633c50b0ea98af93a12e5554104524c6909225c4f89d0da21443921099204529450c2284c70a515657caf02495627c1bc930b636c504a115e184cd8cf0c606f2baa09963328f9aa0bb47ca58a2b5629436d41216998b59092da574bc9952b233c6d94712f0931535ac528872acac8bb15f36d5708495633caf06561c1264cb56b7a7a30223e9ea1e2822de0cb2a6a08bb2be35495aae4ccd285bd5f2aa39450aba0de578b8b7a15e908b7a1e9e9b521a9d937)))))
(br 133
(k 9 30 0x2ed4f29629cbb98715318c338970be31c2b88f4a44289508f4843389d1aa2962e6998e60ce438c70929b61bca09533dc53d2b2841294cca14dc5f84f4b7a5234e90a5e25225222d730db13eafb1e0790f44794a25e4c84f4265452fa1bcaa937286214a682655d296534b189e8ca5fc5d9551ee979832be2564bc9b9432044a4a506d9264f4b3a9eb9a1e24a30827c6d9250a24093d00a0f4a988b49c14152c21e3ca5e254288c72b24949092657c4388517e27c7719e25e28449cf72420395cdab14a494ac9561aa15651ca6ae6434aa92924a5d4ac88712a14115650a962944c8cf17e514f304795353cb08a98cf3dc35587067a66b78ab252434978538f74943067baaa242494c71252eaa093714f1ee878b19414ad3b04c92e2ec1f92f2de4dc318d510e1765389e90f05152ca997f24a29c9b9260e649c9f0a70991e4c7199212558558533265fc3183f25e31d831e68f8be86d82786d94e908a52d65f53319951c33d3716331c54d4521a50414a3795f2769585289b43c43d090cf2124ecc09634a427a879250960e625d4f28e3cc2192618e8f82e837a42254bb0494f760c8f95627ccb)
(br 146
(k 5 17 0x13332cc0a1a2ecf709e196c79412862841ee86aae484228bf12f36c9391f)
(br 135
(k 9 31 0x4a49d89d82da94867a321bd3b13d39c84996498a593b57c33d671ee2fc4c887065a96c79bf0ae126a78871ce2842c2d194f2c64586f26e1ca9d8c7a5634e26424ce74cc514cf13320405d5c545196204b093b3026558909592621c678813466047393712b0f432d3b2f2b68126d394f0a5afe738a3302b88815f5292ee1964ecab89d18e2ec518871424e55f2aa0932ba5842e9395ccbc98d2c65bc24d570c1aba254bc98d2fa6589dada2565cc9d94f28a2ec5fab625222ca11972320c4c19632de4e49b8692643081049315b4ac8c93b19e26c9c88328c2da9dabe39caaad62522b6a793d2f24dc50813abb8bb4ac4588f4cc4ad3b534db0bb256a1858c0d24587f13a55c478830991c4db10e948b18de2bc738810c21964ec40a325284a849a524ac309092fa1bc4e89e9ce31c9b8f717e26443a3e13225240a4e05fc9356c9932a5ac33d4b13a60c518e51ee1dc428a115e06513233c508a70311325e49b86d12e2544d87728c4184b5ccc188515e8494310e34e29caa9374ed2f)
(k 9 27 0x36ca688f2e69388515e8c83dd332ac36c830db4fc8486313347c214a092711e2048c89b10650c73a5e2829d8a31421ee4249d90e0a50de47c54d5729e51ca6855a5639d1911618c538d50db424a193b13e6580f7464b09472825549d94d2de354a28a30e2214868a712a27d3332ccf232ca8a314e2bc6a97d28e60c8696d2aa5345089f27647c438990ca2fc979274dc50cae96d29a5f4678ab2ce4bc3b87111e2844a88714e5c4ad94b2764ac4da5226e498266b58b694a1fc1dc9f10228a2047914b24d2b2c621cac95d12b4bc51823e4acab3dca38a70f233c6d88f97e23c4d8b09ce24c6583dc6f13e29c4984da5e5ac958bf14a578938af5144aca30d286b6046d83dd7d2f2a38aeaae5d455d5915339c54c4ea3e51451a668c8a59334e422c12ca32325346d95910d13aba9471ee47d3b021494aba5f4a691f136194a08d50876d5192da196a28bf24e4fd372aa284f30499561426d92f27638a798a30ab47c9b9551ce484ef))))))
(br 77
(br 129
(k 8 24 0xa78d48ca24e27a4c95b1947189353c3f91b0e52d4e70e5176b3853d194fc36c6f14f25c264858418310d65bc5d89f24242c728ca4fcac84f9565f842c990c727c79a5e49431c19c9f24a2848d86f2b642c4b88f1ca3cc7b0ab13eb68458bb26e6649f89bb060f27183c86731c7985a88b12e3cd8714632c859132daa382fc51c3393938a6d9372de2ec26442c7931c5153d06f27a1ac898a317e7296d19465a1e13e1ce3d96d2bc10636c991ce4848588b0db0bc53c5e4db20a4849f13a46c729250e73cc1324184c9b61bc729212b25f87995e2ec27ccb29c36cb787996713228c9b8af43c7189714a4ec9f9552a62ac598cb4cc39c8d8a32e24144b89d15e2ac8593327e4ec8796f25e32d2b)
(br 185
(k 9 33 0x979372aa4343b97f28e4e4309091252648c95325253c918d521e0ce1e411ead94f0de48c4f93310b66424d4717f1944bca6a6e59d0f2a60409262b68794f286638cb07e22c858a513e1ec379066d865a561b65184195621e5986397635656c518bb11651cf310f29c26463a360c724caf0459e618e6d8848279321848587d0de4ec19431c932da258230ae196538539e627c1dc9b8a71969f84293a13b4a48b1132bd0f0459e6718ad89b9e642d1b33c1dc12e8492933c32d330db19ca088794e1965192517638c3cd1b0a31ec36cab0412bc5092b246728678579c6938299590e323cb897f21650c33850a8e18e9c85d29e09f284db0ab394284f321e14710d22c5a86d0ee4f9760f20ee4194a28c4b8478529e61aa3b85da1631c39452a9e46c8799613e2368590f1ca3cc4b8a31b6328b30f309e2ac2826588f27a49c8997110a729390db27c97844ce513eac96d10951ccf10906936c7991b16a2ac4c8b34ac31c5d8cb08127ca70cb04f282258a09b6196b79b71414949092704648c9786525620c4f84097627e6a88c92124e43487a9e19e4c84f94212e254418a325e274a71bc1a45582149f504908928ba1146a829a66424878230ab4ac478a716653c8d95e7b8bf02ac1bc9913e4fd192867b8a092b27e50d272a61ee7289399e1ee2568692a12ab687990d1744bd4d12f1ee2bc9f93728654c67a3609f4ac6795b52c4ac8d95b2465f89f85da4ea3897a7a1e638ca68bca36a283dcf30f748c4aae21ca1ca91a5213f2467b95b2564eca994536c4ac4f8a528e9087b9274143dc958bb2b21bc918db13e53c9e94719eaa89b84ca4e48d390ad94f0b348cdb2861ee7989f2362bc46ccb17627a2e8951294ac27aae8f717622c4f96712a2d494b0e13d27c8d94e07b9e632c4faba6789796351c56c8dad612627c6d9292961b48d8950a726451451142bc90543ce7)
(br 157
(k 8 30 0xf30ca8993d21629c4f8f331658451d2929e4650f11352c18d5b50f0ca9b88c8ad8a743c829554cc21e6390619e5585b50f18e5bc4b9331b659899853a1e8d81949f60c216638f312e5bc9493350427cbb04fa162ec27d372c628c2d9af33620ca79331e626e8d897156718a08bb0cf29c4f95e26e32c798af1ec51c9b90f24a53c438cb1b65b4c194114e1c65bc998a314e8d8679662ec578a1156728418b68c743d23082a1e95891891a1e4648d8438cf60c48d2912b2ba9e8aeab22466d92120a738a78a0a5615e918e718e242979431412467189190b24239ca5ae2246b78d5a6e0999c6e2892aee4dc739432da36d470b7a464853910b1c67984fd2b2b25749793743461c5d89d34e1b6b792b21a4dc578cb26653d0f03db06504b692133c2ac23cbb12e1843785599627e418f31461ec1a4cf06519e87879a6e27a354a115e4ad131232aa2acb796d21e2bca692546c2ec494cf0cf46c738db394f7)
(br 199
(k 9 32 0x578858db2b2534679ee2163d86da8628c8d8b590f23691853c6f10a43c458e321646c4192326e204438a315636cf30f74ac1e4b30f32664ac9190b21e498216718a3284670af1e654c308932ec5289b86da16414899710ab4e49f9e67b8a315919c44c67a9a5ac52d530cf5043949724224a41833cf32bc4dc8998e15e5d84dd131e64f8719470f733d6d04f89e4cca3a1e1673cc54cdb28642ca78e32965052910b28243c51d3f1162d48496b28a4a44f9531269582792b0f63545588329e4dd2310f1062ec958a524642d1b32c31c71a5e0f629e21e8c92b2160f3354f70d531ccb24620c4149f14649c978bb10e5387b97e26428e878b18f730e394a394f2de2bc948cb48ca692b0db5ac48cbb12350c478b19c6256a595315d31a176a79752de5b44652b2964e4b595349c21c9386f15e4fc879431964a50d19e24e24e958cb2aa4e4b58b51264a4a195629a21aa78a72a6554458b3a8a50c9c88caea2fc9f857a565acf312910e2ac9e8659b6508a99432c656ca58cb56456ca5833ade4fd3718d2aa4e4718a12a64ad050539ee48d210458af15632c878e52fed492b0e52c643c79ab633ca992946ce7)
(k 9 30 0x25646da127a2369382d21e5c4a696f08d90d6844f9392e2534e314138c798bb464a29370e346c8784ca9a1c656d5516a4e4a197111b5ac4e56f5f446c51040a36a98878979e638c6796f29e54c9e9262362827b93d10e2ec4f90f10f22ca50f3232a389b8939ee37829a9388f28a5ac87893464b68a725621c9b9832a66d88794f26e50c719270bca1e6d91b21a94849cf313738cad9792d6044a785116a29c9c955296ac836cf724e90843c959752a652c5395527234a0a2da5045a85da364a4a108588c937226a093920a424868459aa089925504f3204f70d529c29cc70e553c4cd292421ee418a9a360de5d8898c727c46c5d9ce23619e7995e1b644d0f10b12923629486a1e3cc579094ac14f4dcf72164ac728af1ce1e69487ba4238c848c71eccb15b1e6274c186521a1ec428d52821e61dc868972424dc3d99e5bc8594306a88593e1b6798af2843b90d23243c8994d05133cf723628c24cb308799e538858db10228cc7072a8e2bc679c624e38cab0378932bc6daa626452879842c464f351cf729a1e68987990b27c42c8314f2ec44ce51414245350d04f43c43c29d4d4ac43cbba3623631d5332c1873cc59d0f0a3514a995d5c4b096d29a266a18871c6644c18b8a961b69591b26e49d2906f2fc33c2821d9ee3b6ad94b2860769588d94a24ca786f1276342ee7ba1a24e6d893a8e4e49097112141456c7992b20a878a58e32de56ca994315d49c4091b26e4352939d81)))))
(br 87
(br 80
(k 7 22 0x48c89927242226ae9ee266a396b03396b4151f11f4fc38d370ab46c3dd0f0f34bc43c27d0539c638414e31763dc8d90f53c0de46ce718e4381c62e93e4bc43871afa23c9b8671960a2b587b0cb1bc8d90f4241a42e8659e69287184f9ce12a798c740c2d68486d1aa13e7989186d2ac3d8909ce4fc51d250727787987386f21ca7)
(br 56
(k 9 30 0x2562663c81e6718e510f25c2b87326e4987397611626e4840951320a4bc9e93b38c2d822ce317624c730314a44347b07315c3793e2e840c38ccf0e746c0e64b8ce4dc3785703199e6392632c450b306b24c9d02989a11483015c2f84f1049188a1ac5f86704dc9318e32c450de0f4738831ee2fc7f1761dc3d89713e09a4e9561e608a2685d27a274a387b29e1dc1b8e723c2ac9286313e36839c3f92653c479091ee1dc5f92a0e31ce558f30a692a378ae9ee51c5649f27a13e1287ba4a0debe8928f21964ec5599e28e2790a0cf0627192f0e639c8d8790b62cc3d8410ce48c5f83d1060de558851f40cf29aab92f11e718869e61268d90f05d2367b82e9ce08a5581164f8ba3e82e8de414870269231ce10e71956424a385d21e0dc2ac4593711b21a7392524c19c849472fc6386f04548c8691b0d60947290f17617c8b04e0644285324a2465048790929e4ac4d0ba51cf70f732c2fc65a0610539c558f615609a459370ce09c2e87b1ca51c4f08b11e3e87784b23643c7190327a53c929050fe1dc478c70f62fc3e83727427a4587d0f344c48c38d1329e4f443b2a1768787992602a638899965f47390301ea7a12c9386706a8283f8ee0ee32c738de4f844c9311647c38d5708b32c3d9271ee2ac73889a061168d90f33c690cb12b0a6a0a5554f2c223e7b94525e798439761de21c7ba2611322ce3037a263cc27889a66ae85d83189a3cc259610ee126b9889a7667ca7871a6e2145992f18e32c1bccf252a08214150cf1343da421de1167190f0ce3cd1b077a8243c9b94729e4ecc89ad34a4accaa1a17638c9b88993e49c9f8932d61eeb69452fa23e3392f06733c5984198e1668791b424d507b9062ec3dc7b16b0ae4984bd0927c3784f9961264b85da4e31c32c59a1e126338870cb1c69b88790524221ce70250fa5b4b5892a765148987baba0d422899a1e46c439e60ab1bc95855a8a18e9296d40ca5)
(br 32
(k 9 27 0x55a822cca793326e1fc818a082e9ca6784282d8ba18c9b9131c632c2f8134b339c5f86b0f60ab1147d0cf1e48b04cc6f33d0f05d0bc0a632c952ec4cc4388690f10e1e4cf166174178bb2121c812a3799e1a4ac81e4cf2b2be92309231ca7082a5210e878450ae48c9591317638d470ab14e8793f29e4849e92722640ca392f26e4ac5f8e7092134638bb0f60e46f19c19e3787f20653c2e8e708a1e40da558ee2880798524dc2d8ba504872364cca72d60d2659230f32acae84388a424719aa16621e6a8538d509514c2d86f0792cc0f44d0a21664a48f9251de429e61aa36846ca731c0b6878be1663bd130ef0d543c6b0799de5581146738c47ca993d2561160ecef2ec930558458b67986b26e21c3383e8f353c39d4108b4946044927a12c31c9317608b05e3b8670179165049283d1f40e833ade1ec19c5f0fe4dc5f8928d63494a1ca156294c09c63dc73881a1e0f62589596619e498114ab126368438b335497)
(k 9 30 0x564818368de1de31c9d08538c3cc8706f0fe3b8bf1661ee4cc9509323c1c647c7ba6646cab06f03420c4a86a86f073a66498a6228206428de23c290728719262743795651c8284145327c8182990a9283ccbb0be3bc5f8b31961243d8f701a06c3393705223c23ce710e0de6a8ba04a3dc879130ba13c4dc6f06924c53c8703511e4e8299ce2fc214b312a10f1bc2294f354370498cb254398871561141bc771c61ac4f99e1e611e3cc678730ae4dc639130d6498e324a21c658f21561761aa7193e114338c707b24c5f46a91e0520cc9b85b2261bc3d8930d62e877a3639427d0f0e332c38ccf17e2d6598b58cb1264a8498f2848928e70b307d106478959c62eca505d3dc424770f34ac259270ee14c2d8930772762e94a1c639c8c92721e46d6b1a340c2791337a4dcaa9162fe2684590a077294d506394a378348570a217415d1304b31c0cc799ee2ec3dcd512616c9f07d1ee0bb1a4a50de0e64984ccf31e49d0f31760de2763e93e43c818499ce3548491b4bc25e414b32261163e8f72061a41f4cb2366787289f0a22ec6584fa1e1e43b87d0fe1bc818f710623c4e8d60f25f87384f0e74cc48c6b13d3bc8185d8a526e0de4e89f19e7b81f5232fc33c5284f17e4dc269165586201ac4502299e338f24642363c90a09a2e9261fc2148b0ee2ec658bf1ee1f4a7))))
(br 132
(br 57
(k 9 27 0xdb31c9b86d9665ac3d88504584b11e528a732c558bf0b306f4ecab8cb13b36c5f87733c9182526790b2b61b66399729e50c4a53712b47c33c5f12a21647830620996538ef246878ab24c2fce312f276196948a70428db4f4b324cb34ec928a71294cc9086da5e50c9b92723e1ed730b393332c9087b2d631c9b9432aab0877a9e50412e6d91f25e3bd2b17e17e47c9496b10a24c678c72ac19656c94877166294a7a1e3bc5f9411568d83dd3917e5f49b95520a504e30cf13d47c5299718e4bc9b9271ee2ac71a1633853843a1e50842855a3e1c66396b0ab32c5aca114e0c736c870db19647c5f90f2ae2586d89a48c5a90607b24c31cab8695ac3588b14e58428cbf13b3dc2d8a10bf36c5592f0e312636d2b14f25628d0f13b2d61345089348c2844dc518a725e2ad1f12636d0b03299e514558ef25625e5f89d9b64a53d11f156938518e328229c33d3b0de4ac918a11563dc8505197e33c558ee0ef1b44291f19e3545c49d17e0446387d15f25e42c828e22952127c47c978478832e652c3187718e5545a8e34ec8d85295611623c3d9b611f27d270b509a8789d87b9b64389793b23636cd503dc7727c6a8612a646cb98ab14629493a461132869d8db42c2fd6b12f21e498539965d84a46d8e314b47c25d1306f59ccf1762fca08a10a74bc9b89b8f609347c8794127c4bd5324e1b64dc49a462ace5)
(br 67
(k 8 22 0x5590f284498134a131c518bb13d1a4a79ee2568787712618e7787b95618e9f872a6e4bc31c7b9462c25551b4ec49c6a8bb2365381c63892b20a48c9789524c7b9661ee38c5d92f2462cc558a742c1668783da261b6a792f24e3dc46c7721667833ce30e249c7792b2462ac598a113d2ec8509f156be8bf0b314703392b52c8b18e18e4191b1462ec31c2e8bb27c3f9c6216878ab0bf1bc1bcf70e314f31c5f9130de42c538a321e24d230ab2851f12b0a62fcaf9411b642c198670e31dca5)
(br 82
(k 8 20 0xc71deea92714651c054c718d4f49588a0961487717e13a1a44997627c1284f87f1745f42d0598ee1f42591b2262644ec599de055996ea92e1964acdb0ef1fc0d218c6723c47cbf0bb21e2d8c22161841853928e3bd3708593b0832647114632c3dc8b12623c4b8c701527c9b9c60933bc346558931dcb787b91e4dc4ed0f25e23e2fc24cbb24e55c9f0ef1764591b0ef44c2ed0b0ab17627c8598e18e13c458790fe27cdb0f701945d22c4997619c27cdb0664dc0fe6d8e3156638d21c60fa4784793e49c8f93716c1c49b87d0a609e3b8f70f720c71885a3e18e43d830c75042ad2b32c31)
(br 47
(k 8 19 0x15642c3186f10a32c7285d0cf43c174328ab31a4f84f9b6514ae862134309212ed0b32c4184f9b6106b386d9321fc32d571564dc23c9b9471b642c47c7291333ce30db48c2ec3b8ab14e8d827cbb19e938db23c4e95321a4dca79731aa4bc678cb216284f704149f14e1e485a7655c5d8cb142638214bb0ba36ca797313229c6a89321633cab8638cf1ee658879ca3784f97e3481c6458cb1aa1265391b1061c62646598e28438cab1b61c6b98d20fa5f86d87d1666549b8a30de4bc558a719648c509ca0951044c8512147b)
(k 9 28 0xef0379de36ca082d2643686503f2fc1c4f710f1dc1c823c4532c0c55d0f64841c6a39411460bf47c6593b4acb098d2ba08a878559160e4156c085a394410990451bc558c799636c4a53b31a062ae8aa85a0821c87733c26455c2d276394c69256b40ee13c310724f94509a2140e27187f12e1343192f24e104919130b603b9c65193246c33d0f0a33bc1bd730cf1ac22d5711b29c4acdb0db32c33c65a8a10a36c9589f1ec5552117436c4147290f12a1c8c210b47c3dc67cab48ca193f0cb4dc3dd330bb4944ed2f0fe5ac4c84cd0f33c3dd270cb46c5848d95714e53c6790f266778638f721e48c4146397620d1307797914255cc08d5216898f751c7287794728a52caf96729e48cb990b1063544a8cb2ae17653849a1e49c8d8994ac1ee5d8d528e43c51c7b93e42c9b827cbb29c499570d52366589922c19f48d1f28251c978cf23643c8597e12b2ac5d97529e8f85b48cc09430ce3bc10a4fa8e1569d96b27e11f4a417755cf748c339412a64fca391649c8d895a162ee55c9983922646c9393b33c33c2c62593e2ecc703fa0a13e7785d0f222c958e529609f414cf236498858cf11646c918bb1563dccb0c716a1743c91b24e3dca10cf1766a9c605348c27ce30ce1949f838cc744c4ed3d11333c4f52f13d32c48d4f252196858318a10ae13c3d86f1161fc9989f30255c7794b29e32c948a712f42c930bb46c72872863a7a27a3942f19e3544c84104711e5f4650cb59c4f4ef1ee8782654709f43c27ccb12a354b991b0f729d2b09f156938bf36c69)))))
(br 137
(br 57
(k 9 30 0x6527c6d9452de49c9fa7a42c2148f0816042669e9264bc5cca308b10e8f84f93240cb593712e0db23c4b9961963e88185585314a7b90b1262d62ba9c841a762ea8184c93e25c658a14f424c779766388f90b2d4564918cb2d64ec728db0b640c4b96608543c8186b11e42c27cdb12621624e9989c98e21c9d8f74f42ee9eaaa0f71bce50ab102308299031ca3e8298329b65a819d3332c4ed4133c1ca8185aa7613c428cb11626e43cb8a661b64194113b2ecab85d8cb14a7ba322363dc3dc999de40d2b0ab21647c5d9e616a40cbf0a31ee2b236c7b97e60433c4d103214a595f2465049d90b14213b5ccbb1261ee658ef1e69285d8f723e294b593f2064dc4c82d4811b61142992309f1f430892a72294c70db49c2ecd512e1e665825d0310327e46d1f11e2d69c8cb1e6678528851965185d86385d9162d49b87d27c4b85b13335422ccb08b10428c8708b2955903704ba7e24a8f9370be6792b1de22c919262be36c7988725e574a08cf2fce3)
(k 9 28 0xde106558a39b61ec7288b40c19e6da76276858ef0b594740c0c2419b606b33c638ab25c7b91b0bf58c2ac2048347c16c7b12516a46cb58830fe48caf95d2ae4ec2fc9739440c8b09928ce30a30992365f88b1252ba5597928265c598db3cc29aa3a3206f2ac51959246394ca9210e510438cf30f622c5990a0a326455cdb1472fc4286d96622d0f0ab08f1ee19e4b94d1e61e4b19c655c9b91b0de1fc4a90f18e2cc459961ee3bc5fa560c732c11e9da1e1ec558f30cb38c418ef1761de3f83390f40c9586392e1762ac90a4e0b62428197e0fe12a40cbf3123467794158c4e4bd9530c732d452941e66586598e3bc959aa2967189d1028f9450815744195709da4a33c9911b17e348b31761bc87855cf31762cc879161de6d8429aa4f41c620c9f8854ed4115d464464b50ef4ac3dc71af2294871372d6a3a064fc9b90b2ba7184d1e65fc9393d2662ec134871aa8f8ef1031032ed3b0e31ca5cc478ab14a65859cae9552ae87843a7a58c979271c642c908bf36c40c9387f2163cc3184dc7d47c0c4a30812c643c9b99628e5f8f727a484cf06d94a32c5a8b601c47d38c2d93d33c4582e9962d632cab176354850ab12538c3584ea162ec264db0a38fa6589295d5ac1f46f09f996a08a68cf2167b85ac7d27e1bc8c90324a9d853481484204b531c504ae95724a2ec5f8a24f86391f21e2d4459372e621e2d4998b336cab89997625c2698121610614a928a311610e6d8970be296728ab2e62d4e30ef4ac31d0312532c1bc458c706949419cf30311744b8392424f92618e28236c8b0de494a1))
(br 170
(k 0 0 0x0)
(br 192
(br 82
(br 48
(k 7 23 0x13941439d0d1de21aa0828cdb276494ba89d24e21c77a8e1968184390f19663843cdb1ce8d87baa621e3dc55863a7647d0b08738c2745985593b0fe4e4718ca434358d50ba28c11c1dcab2542748708736c3bd0f0b61166590b09d31c43d032ec1ce3384e9764dc9c90f2162168197e30653c8f21a65865a4a1f439d2b08f38c9391b1de0d63f89d1562643dc8707ba3e5183dccb10e3bcdb0a79ee47cb30b340c3dd0b0ab86b54c879472fcf3)
(k 9 31 0x6506543c8b13328c1a49d9ee31c1a4298ee0db0f5250921a943c778bb23e27639cf726e16c598c712e36c8117e0939030c46503391e5f85f94607a63817996124358de1025c4459391391949d10e0b690321a5f49c8ca414312c2514bc8872e26544e85a216574450659062fc958db28231c3f84a11f21631cab28e4644994f21e25c114bf3224e4128b310e1ac5182d0ca4c91b23e53cab86b0814ed5d2a651cc4929322584959712722e25058d0d6a1eca9a520613342cae8ef2ae5c43491b272929c910e46411f4eca393718e42c4bad653cbc892a824cc4e9a934a4e5050695147d04f9021468786b17e21e2da818fa0922fcf310e0d6658be96d2d64941954113221c4ea0a1149c85f84a1025d85211e1167b86d8fe21a43ce708b24c5bc6907732c47c7b8db0b628c928bf2ec0fe458328fa2fc9f17453c9296128e5d416a4225416628d1b21a1632cc3f98d53c236d49022c637881aea1e6718310e710c3487391b20621c9490b0de5583397629e3bc9b90b5042ed2515d236504a393b21a42c6d85f12e32c9c8a3a1e156378bb3dc1ee2cd1b0b31e65594511b3bc0f537092b12718a5a52196a39390f74342cd03189196878798d60ae18c299431c64a47789328e16c9289c9564390b0ef36c32c9d9461964b91611b2e2514948bb0d632c6da1e1ec2487f24a4e41dc65a8e1264b846c931a4c70929e62de958bb21e36c9090b129282ae89710b40c21ec490b24236c818bb0ca25d4f2fc41))
(k 6 15 0xa9a8255c8118d2a68f840a362a6e08738814a411e40abe18e5092509f51c4a50f0f3142858ae98d14270492921216354828f30e543cdb1471c6464558c71b651873853a3e28436d292be5046794721a42c6f))
(br 67
(k 8 29 0x2147982ed1b04caba17e8db4e1162646129e4e429ec7830a46c68d3b562fa2564ca1a2364acb512b0834653f2ec4a94113e36c9e9432b63cc4188f0e21445aab21764ac6f39c4bc7792b1e651c5fa1e1293cca70ab21a50873a422ae564a98ab14f14231c67b1e2cc909234145190b0f314f42ca9894aba29a9c8354f35643cc5d9572724aca38d538c5d4e515d1ca53c4ca362a6ea96d1421ca4ac9c9592d454c458ab14f42c6f0f34151f10b0e3272799612863dc6d8a2a36928a549c4993b)
(br 79
(k 8 18 0xc713ccb0ee1bc978f717e1fc33840c8f18e2ec651373545cc4cd052064dca308b24e1fc3790323e1765f8f713d2668289224642c8689e91639d2326e4650f24e47c1a52f18d3dc4146f1a931c9490227647c8792911f0db43c638bf2521888fa062669190d1331b69c839cbf19613a6d90d53c2ecf706a3889d827a3e3bc7b8e319606a3b8a321a928018e327615c3b85b11e2528f8778ce3dc1f46586911649c7ba16354276ae939282584a2a6e1e812836d0f17e0fe9294121624c3b83b8de0fa65836c8f1c4311745b521)
(br 52
(k 8 28 0x951849511e0c21b88ca764a423c73a1a276919960e732c718650be20895a360960dc9913a0ab3dc8308b24c0373ccf70be1bc9ca5e0ce1161bc2d9ce46c978831265d8739252366d865a1613968d270bb24a4ac3e8530771ce558990be38d6f13940c0c22da2290b0fa478bb08f24c4e89943c15623c5d9ee17cb588312640c6b16b1e6163174bb0ce36c4188f3bc68c7b87386e2ec8689d0d627a4790321e53c7f061047c830d618439bae5047389181dcf31ceab8830a61cca09561b87b12a1b6b78bb2fc39c5d8658a79b61840b86b06e1fc2792f23e194718ef23c1de4784528e43c5db1a4081f44c92324e738249de2366d92506e1741a82508a42c8190f11f1de1ac6f13a12a5d811e1b8670fe1cdd70f62ac359411ce46c5d97e3884990b0a790523c65a1e5ac3d87f1c62ec3585da822acc7)
(br 99
(k 6 13 0x21632c8186d93a38c5589308646ca08bb0bb14f0fa2ec328a343c21a4ca721885d85d8625d49f90d0f23bc7191b13a92897)
(br 95
(k 7 22 0x24ac48f70020443dce723e5d48d8032ba06b2064948f9752ba39c9912a28c4175453cbb28220c3885d0f207416c40c8f04b21640c178621ee4a8db0f339c5ac1f54f6244e52528212a5d88194603dc314ac40d0b1763bc558189b6574a088f9ceeb90613a358970dc39c8184a97615636c7389d0c423d2512eb784b8a391e25521)
(k 9 32 0x1844792527a32ca39390db1965ad0f0ab3bc3f83b93a15686897a3e02d91f43c3791e329030db0478b30ccb789d23e36cf71de4ac2a67383e8810de4bdad2c6514929332824e4612565993b07f16c8187b9962562ac39d3b0fe40c9286f19619832cf71ac36cef054194a3aeaea8a09390f71ce68c3f8670cb5bc55cef04a36c8193b0c49fa0a11e9083cc8191e5b47787f2540db1f46584b25616cb3174184189760909ee14c8190b184156479b60924189c8ca1ce3f8e31030dc2547b97612a42c718b31dc2790509b8b321e7b85b02532c2ecdb13b42c818b683dc718ba2749b8990962046586321636da31568284f0c45146d90d24a4843291f2dac487b8d64581de39cb31563292519649832871a762ac41871932176b584c8ce1de378db13316c1dccb20651832c598ee1532cc8692f1ee46ce70b31fc48d032161966d89d1e410265890a563bc970599320ce3e90507d36c318828b640c1f4cb0921160b34347183e956116409ce166778db0ab0963f8620370627991b0b647c4982327612c8590324236c3783f8991ee5d439c1fc5d2424587907720443c5b03140cb319411f39d0f21638c7b8be0ee3bca304847b28a4bc3f8811946a90f31a27a48c8190f23636c7b98d0c48585b196494298a32ec38c3f8bb1ac32c7786591f2063bc770fe0ee5d8491264a8298958cb1dc778e325c4109d9ce38c4791b0435a32ac2f86f0fe7b887a160e72cd0304b11e498478e736c3dc739760b32742d92f20642c318db1261b87387732c20c9590f2162569d8738f72ec39c5b10b36c3dccb12b5c41bd2924a21e5b51f06721e4b9752420622ac9497924249c4b9a9272495051451de39cba8972824ac8f8bb46c46c4ea06ea838c6591e3bc4c90328c71)))))))))))))
(br 148
(br 107
(br 133
(k 8 25 0x29614b5853b1632760284587a132a092608b24cab0052cc3c8a088a13446aba2764a86a88b166254a109d8a12de6aae213e29e9da4a1aa52d0914f1aa294c08c71e62645583134e27d450932b424c2ed812dc5f8458c714e14a5d96f21e4ac4a82ed4f4f4a689ea6a8f86d93b10f1aa6acaf8ab1ee27c9d9429984944aa3e59c5f96f11f4d43f8db1e625c7b943266514cf0db0ad33ca68678f2174574a528a3544f89994f2dc574ab09521e5d84f98e099b323c8a7ac629eae991306b78999375045c4a68f727a5f4ae92542457d1f32c15d47d3528a1eec085fa9a63527)
(k 9 34 0x5049515d1e64ac439570e25e42ec6392b1ded28cf35a1343685d0f49e94d09316e2746387b99e5f41e95d0951ee1ab2a0945d85d0caa66778294f31953dd2f09a86b1a2663284c94e07a2fc450528bb5749593d29a6a85043dd5d435b505783d3cd45053d5d1769996710e2fca58a09472d633c4e96f2fa9794314e13332c57a7e6349d93d5c44cc79a4e2843545352f09f8bb3dc5f9814acaf95d2965f49b8284950ba1e86528a8482ec9588719e4f45fa3252c46849d091e65c48c88109aca93b1967383895a17619b19e52cb796327e60c3b89f14e1945d86da4eae9472d62dd1917e50ca293b25614b3dd2f3944ac798e747c0f40f4f34d439c528275331263949e96e1b64196312e2665984517314d2dc6a8ad05d9b6578972c6256598451ca2050910e0db2ed5710959c24c3952b4bc23cf713613d28a5d946266514468871aa49c5696727a4fc978aba961dc9a8a316e39ccf1730ca29eab89b27a13c508e72da1b62ed2b26a2944ad2f0bb3dc6f0870a126653cb596e5385ba3e19e36c5aca512a28c9f9631ca1ca99a7626639c24cdb2fa1aa9f846a8a1269586da9e15d1ce28ce520433c7389d9aa5e5350bb2944f4b701b1ee2665b8a50d65acaf91f17616667a960bca8a534ae8cf52c1744502ea962697d0de59c6a8f709516e6da12658a592f1b62da55ca599e3544d83d23e2949906aa765148f8b3196534a598e0ee5fa1e2665c45b95f15e36c638ef17e54ca085da7647ca19450bf4bd25))
(br 132
(br 103
(k 9 41 0x20a29e51ca58494339c6574ce97e5b4a68bca7a2f65755712612665882aa615a4295b15620a5993b47c414af065a6e7b82be52d713dcb595b2a64ecab97936a694a090d29a2ac719474cc266659ce2da2e29294b27a534aeb2a2764f52f24e36c51cef1aa032d6353ca5a1626c6a96f2b651c57885a7649c739332da3bcbb28a1b62bc8f8e70810622fcb526624a718ef1aa8d832c52c5b93f1452cd7121a2b6b686594eb989f23e196414bf0ab8c0a96b896a15b17e2baa5ae627c4db2e26652d0b0cb584a39370854f4a685f8a715e42c5d85da661e885885996c686aa7627a56a1e29e534b188b38cc399b2ee5ac3288723e1ec4fc8d46c22d472b6236a989d2821fc429671264145693d11f4ec25d3708f4cc0e61f42585f1262c65f95732d0f0db26c46c6d97349c32c8295e1367380ca40a9a46cb510f23e15c6d88f95e414658e72cc0a671853a364cc2f89328e21c6d8b728c15e6da5e196558af93b25e51c938af2ece5)
(br 101
(k 9 29 0x17e8f9572e65046d88b20a5b89f1760ad11f2dce32565155f2864ec9189f9634dc998294c71461bc3f9630a617c4fa1e26c4a8a704fa1e20c6d85750f27a36cb088fa7e504a69330be54cb70aeb1a4fc3eace29e4fc518a72ce2942d4db2823989f97f2ce47cc70851aaaf82ed3d0952fc1694109a6b42e94d14e12a22885052a8a828b524a3543d09320a495370958a743c9b93624a56a1612b47c27d372ac414be815c8f94f1732ed0f1665043ea964eca99372860ad52d1b14b38c52d2311b2464d84991b28c4142dce52fc09b29e4996a48c719b623e559ce1b64f4879372bc4ccbe88f17e5bc3385aa8653cab86da96574a689da3e57c9b8b898d26e55c9d95d13f2ae5285b97e2fa9594f0d2b661fcc497929a9e96d43c43c4f52b0fa4ec9b89b1024ccc097116d5042ad7d4142e247d6d26e1c4428af2ba27e8593b15626c2687194a6a8a511614c1f86f0b7214690322cca683905a1147385105350f23c9515d29a2083489a184414710b71f4654a69022fa64ca595d2ac2dd5f012aba57c2fc1aca558c24cbb13f39c534528790a21848296ed285c4ae8d21c49993b09a294d520c2be9990b26e2dd25053c932e27392b2864cc57961041254af95d27642c399252b4f7)
(k 9 27 0xbb2beb8a564dca28b321e14512f46c828d50e71ee5a84190e29427c498ca20a9e9760f71c621ca38832ec20cef0fa9582bcbb1ce07a5098f31a58c3ea1e10e2bc5287d2cc23d571366d83894725e414ad9372960f44794d2362545390f47c2cc8d9ca0a141416ab983d13e26cd509321486882afa5c473823ca189b2565da8a07aab8284db1ce599370f747c39ce524a9181420931a48f36c4d8872ec4b8ab13e21471a160e52565149287355c9f85b12e2ec5194309f95e8d9630db176878958598e32bcf703e9b69788d8ef2dc1569193e42d6328e4dcbe94f1ca574a695f0ab9caa583956b29a5184f96a20a5989524a1ee9192f2b646c38aae94d42c5ac4fcb70e62bc438b52de2ccaf94f2ae48c9790b2b617d5ad4b083176574a5a36b885ba1e8f893971286264ab94f27e27c069514bb48c5b82ed2315ea385a94e28a778a288a47c6642ecaea362cc28634a4647ce50439764d853a6e14e2ac8fa5e16a1f4329ee176829ce5f88284c92527e46cae93d24e7190b1ca27c5b8730ee28c5a95a1c62e2574db27e1ee8f86a96642c9b99b2fe3bca398d2564f4728e720a2b486a7609793f28a5ac51a1e4d8bb14e2e68587727627629c598a120a5fc53d3f1ce29ea388293e7b8bf01ea1e3dcaf0b38b33dd5709f28e4fcab8ab15e9b885a4e246494ab93f29a4f485a3e10629c2fd0f23e42c92a362ba46cef0e70b542cad022a762c654c9d89b2828287bb4a0d4a694327e20a48d6b2b623e5d87b93f6544150b1ce2f64fcb510527e58cdb0af2ae284a794330628c9e9672c6a28ef1451768d88593f2ae4dca28991261dc578812942d52738cc7)))
(br 77
(br 114
(k 7 21 0x10e5f93726624c2fc499ee29605aaea324f421d2b11b204266a293d2e28289f0af38c52819e8795e2cc739b61b6918b51ceae8cf27a1eca684984ccf736c678a743c1fc67ace19ea284993e2824acaf2a623639cab073a365d84cccf1ce4fca9943306294a092b1562ecf313504929c7388117654ca092b51c1ec538b514a2acc19412a639d370cf10f5e49ba0a09f24d2313d38ccb0ab18b33d25)
(k 9 29 0x13f15d52c9193319e10533cf31333bd190e71662940932da5a98e48c5cc9911628c9992b0ca6d8bf0bf3cc6786595e19e2ec458a74142653d43c1b61766586798e3bc9585297e878e351421e6d8e715d3dca106da1e0f72d4c71c63cc77865a5633c999bd4ec0af3cc388ef33d250a10c70db0953dc6909a1564299638c2fcf310e1745d85599e0cb24c6788a4ec3dd2505d9264ec67a5e1264ca161328c94f36c3d9530bb48c4b92714616a738ab26633c778b31e62e64a85d94a06da961743e8855cc39d2327e22c4e8739422549988299e3cc77a1e21e538869051ee1668793f0e342c4a88799e1667985d2669d92b07b8c729428e09231c9d96d12e42d0f2d4479b604991936c5190d2d44a8e727a9f88124a27e20cab13e24a8287b87b9ce5d88294f13e29c9290f3cc39c8b10f33ccb0bb09539c7990f13e12a4c85d20a1ee5289d2fc2666585acbfa66584b796d26e39c51d2727a1e68799e17643cbf09931c4ad4d099574af6349a81b4c70a733c2852511618e4c8af014d0533d3325618e9192709f12a4146d94b1424cc4592b10a1940d66396a2cd0f1332ec12a4143296d1322bc4e8b543c5d87ba4a48c9306587f14e27d0f18e33ca089939c4cc678389052825b49196324e27c6f11629c4c88298e575192b442c2bcbb19e3bcd514b1634945789aac2504978a10e70a08653dc8799e48c85ae209931cb50a29cec184389919c39d670f735419e2bc9392f176569c621e32ca50a52fc5145093f15e2ec494ad1aa1bc4a90b17e1ce6592720c39cef0e72ac1675149993b1ee6947382fcaf574b095b27e54d710bf494408a526a534509e617e3cca28a529a4d439ccb4ad1b))
(br 87
(br 135
(k 8 31 0x53c21ca71ca2b4598450ce05d84596e4ed9f2ae7b8538fe27c9e86732c0b7394498a73dc3892f10e1145989d1341ca2dc410fe1dc3dc31142414a289f1f41b67b95725e5acad89314e9b8b3967514b097b29a4fc499632ae1ad732ba65cad8872324bc4bd1b1452ba6d899818a9a9b8b3a3e2665693d0db12a4d49ea762d611f5ac9795b2ce7995d5b4cf06d93d2ae24c538b31767ba561664143dc82a6627c5088f29e2dce70828952ecef14514e59c9b93327a53c478ef2464ac990568db1ec6586b0f729c829872d633cc706d93263c288ab90e2343d9810ae47cae8cb17629cbf)
(k 9 30 0x32c67a3e264b78db2762cc739352fa504999450411ee5d8a684c8db2cc5116e27c47883156214ada4e2c616733c3d99d2a656cb09e655c59a664ec3dc7187d20a265230db4ac48d3714f079ada4ec9e8994147b94d47cae8504ae99527a4eca286724e59c411b64bc4c87d26e529572be2cc919674cc3dc56a6e51c33d2727647c4e89506f4f49592f14e1f41f505145174e505399e49c289ce8c826a71a3e9f85d9de0b5a0a47d2329e504ae8d525e49c52836c5295d276ab9353dc7798e19611932cf313e2ec538534cb16e1352b27e49c9181ea6a4dc638e71de86871879aae11a2646594726e1ca7b8ef1c624e4dca0a0a53448d454641ee829731de9593f21a4d41ee91886a7e0d693891ade4bc48d370ce29e5d94a14a51c9393f14e69429cf326a8f97e0a732ca293724e26647cf71ce28a2ac6d8ad21a639421e611f1e6694a08bf5c4b999624c504ab1332ec6d8b32de4349d9352b6574b092326e0229c6b889319e2ac419532b62cc9a95d2fe5849f98e18e778e528a92812a234bf13224c2fd2b3dc2686727638c11e29cbb36c2fc4c8d525659855cf329a57c5598f0db2ec498d53bc5085ccbb2dc0bf53ca696d27679a3e16d29a3784d26a5144789711a4944587d27638c918a70ce65836c929332a6504bb9192be4ec35ae249c53812cdb10671a7e32a0ba1f45589729a5bcaf86727e1ac659b65146a99e25608a2e66793b12a798958622847b88516e1b66a836c5394d12a33c719aa5da5e176214418f326a33c508b739c0cb276a79ee4fc574f312627e2549292b1353dc5d9b61b649d4125e26a7384cada284ad07d0f74940db3dd712da49ca095a4fc6792f28a39c778a531d1b))
(br 80
(k 3 3 0x18e43c568f3)
(br 82
(k 9 27 0x236a095d11e53c9292f28e7b88b0612ec4b80d6718ab0e34ac9e92f2465f89d1052ed1f12527c2ac2fc48d1f3dc1660bc9ba3e22c4e8bb2dc310e317e27d0d11b0ee10e27ce331c4dc5d8c723e7789586393e9d846c2cd4f28e4fc2d5573dc9b851ad68793302d51f38d0b06f16a62c9983d12e51c518ab1ca20c4f93b0c71165d86a9c64985f91f1aa2d82649289faf25f443d3505fa7e8d8b313e236a792747cb09451164cc2365c41ad5d10e1cc1ca46d5d47c46d350e3584a283b8992744ac3115d27c5d97e24c9988b55c9d9e610f28e4792b1de2cc4185997649c5b8bf36c46c7b89924a4dc4f93321622c5592b055cb73dc8303c98e718e51e62d48506923e16331ce30db2d44584f92e0c736c8688b12e43d571562dc7788f9661324292b1e63948111b23e46482846cbb42c42d4127621691871a6e1c6998a306731c4585f93f23e52ca39572324acb69711ca4f44594f43c3946d91f28e4985f9372e251c8f90f1712ec2b83e9ca4642ed331164f83e895853c952dc598959564dc8696d28251c5d88d0664f46103a2e25a81e93d2044149e80f4b8a1e2fa9596d23e308e30b717638c9591f3cc2ec1d10b4342fc719250b72ec9a81d1068d80be3b9262344287d08b0fa5b88f16f2fc5586234809986abeb021e41988d1024dce49b11848695d14f4f42ec8b1062ba5a84cc3504442a321020f23093d0fa2cc8293539418420c4509d8ee58c465a51a546c1bd0f67c5748f98134a358498b717c63c3306912a8587d0ab0952fc24cc72da6949987a0e52ac5b8bb20443c24d330558d631c5da1621e8fb1a16e4584087d2cc17e2cd5d0974cca088b4dc410638ab5745c4b3176176a08879aa0de828a0ada4d4713dccb)
(k 6 16 0xcf20a8f8772146a88fa6a5b4be94538c8686794b2ae878f71de0b33cc8790d236738a190f2d40d4738b521691833d0b28a51cbf8ab1aa43c9f89d1de6385a8e336c36c798a1a363bc7190b14341541)))))))
(br 78
(br 99
(br 184
(k 9 24 0x35c2bd25134358bf02a0b44d87d10f0ab35c4508d2eca09050852b4514691751942642bd2508a2ac6782d16e6b4828bb21e2b46a89b44c094228830992cc2341108535c328351360e319c418ef02f1e442846a3623e38cad11f40c11a22a262fa3281e50923640c2293604d95a128831b61e43381101a24c4690905696e228498ca82a4a10a1946b8d21b6166299190d226cd5144424424425132161eca08268a6044539aa48c928be8d729a276d693d2ea302a28a70d4264558ca1034949b0fa23e21c81843d0326c228d54146101989b01a926338c22bc19c8f8af40c0c4790f736c0c27b91f1b643cd7018a829e88508f1a40c44501aa4a908e306f27c2cc718fa2724c94a1aa1aa1888f9ae27c311c62eca50ce33c4d86b8da0621a8a0a0a2269285d89f11935c9c92121e42c44d2520a2365057d67435c8c89b4b41c6528fa23e494a78351341f46b84c9aa33c1689b20a3489287b93247c348790f633c1a90514420a9292d27235c778ab276134a286d9aa46c5290f06a5784988f9aa1847186d2164141e4828ca05a34882a8a13647c4984a1aa42c3e86533c62c1a4d54ec1848d90b19e1ec47c5120a9286b8b311e2b47189b06a6549187d0f24944d4241bc4c86506a184168878e323e528289ae1f4132ba86f6b40fa82a9a8186b8ad13e1ac294bb1064f47189b3060d4328378d22ac851c40c24d8e30f247c354718ad09a215130da2dc214af0b70548786d8fa20a3487191a29ca1)
(br 2
(k 7 20 0x20a3e90f0932bc3b86d906106558529451c633c859751aa494b30d4a8e23e939050d22cc328a51252d69c8a7a1e308598828a51aa1945996b0d224c8f8c2044bb14e10a568828bea4a908718ab0ab0bc568bb2845297d1aa1a5610da264a093d28a27a8283e8222da8f8878bb2362cc4985e20c968af13e2b5090990692146d98334a06caf8872fa24a5082d08a14a90892a7227232846a8a354d7)
(br 135
(k 7 20 0x16d44c2cd051aa8492329623eb588514e0db2be849762125094f0f746ca187ba1614e1ae2fc4d87d36c52a5a10914ea696121a26cb6a7614e56852814e5793244c6b9610ca26c52a7a5ac8f87d2161326796d40c2945791315a26c538a592727e514a191335d35)
(br 80
(k 5 17 0x1aea090531a26c1784b28a38c8f88514e2dc2dd391760ce8486d95a31a42c5d8ad14e4ec8287d23e4d525)
(br 198
(k 8 25 0x9d8d724253cb186310e1143c8e31b608a3094723e1664c89f0fa212d28b0a72528cf0a229c42c2ad4124617640d751de624b18129b620c5386d9c62dc094990991ee4f842d0951c8f8cf15a13740c9794f1de3dca391f0714257d2729294d0114830d227d4d11a106128ad06208c95a21c4daf219c41a7a0624283894a061294bb02929c15a2154119e47c8581114e0e43c8810c210a184919532421e44090e4245047194a0a5204bb312928b589b9c64fca59252f23bc858a52462b57d14729e29c858e31ee48c4d91f56505)
(k 9 36 0xe42283d8992825b49692106a569c6226378f721a46c858a3a3e58c498ef09911a50444cdb0de4191905690e0d48f87f1261e42f96b1065146a88d1ac55856966022932234bf8ab21cbf0ca28840cad28a3547791921a2ac354a2a266b84184f5052643486532a20644cb096d4e49a83505a354711a52424148994a13b36c9687713e0543d8691660d4810578e325a6d93b04533c1148114a4d8b58d694d1c4b68fa29e414928c20db2b44c86f2423543e86713e21a6b8829025385288d25a5b49e94d2ea5149a9952f2054168d50a21a4a788128226cbb0898db20a674a78d727e4bd391812948692714d47cca8ef1614949686a8e34ec8591b242205090690ab127264859ae33c4d84c94a0d447c2ea5348c90eab9830832640a8d50ca0525986d93b1de53ca58bb20642c55d2535c11e6b8d20870292955708a33c939091de46c858de35e4d8c20872ec21c8314747c20acea722120a86f25a214348af1ec1064c8d51b646485b3206724a47d470674e4858fa24a1811ac57a6a4646a94520a64486a821c6424268d515e2ec0b46927c1a48189b29c1a4ad0418439b617c3f8b70f62ad6328a10e5d844c8751c21c770e22cc538470cf1aa25a5693624a072828fa0ad26c8507d27c27c2ccbb294296ab83ba7647ca791903540c4f8ad11321647c450b312613c8535c8109924a0f72cc5688f1de26c4191935c5b8858a727c35cdb1aa13e1562f24c97529a2826a82d1b66b8ad44c38c228834144d41bcd50be1a48f90514e5d84f8db21646c7d0898bb35c8290327211e4f8a0a7a1767194f09f47c2cd1b1361f4a50c5a9))))))
(br 95
(br 83
(k 4 11 0xe51320c26d90f2063cc4d8bb15e2b44f88d)
(br 24
(k 7 26 0x81a264f8e616c598492161ac3f8770f21c41cc4596e4140d25b8c216e2f8818c613e3e85d83e88f2ae678710ae20c6f0d721e5bca79371c642cdb1411ae5586b86b88a4149904e499414128790e623c3e8bb1060e4468351ca5785ba5a0f32ac9b04fa9e5ac6d94b10540c27cf309f42c1dc7f11f2bc27c7181d11e42ca39412261bc6b87f2062d91b0832ec42cab13629e1ee4f8ef16e46c4d8ab1ae264878bb5bca5)
(k 9 33 0xe304588a558bb05a194568318959e621c1c40e4418ce5586f15a1c65b8559163b87b86d1564f4898e315a424128690fa21c22905264468968a527c114110a216e13e3dc4b8849764bca98a3a4e0ce4385f5094ac468d20ce5ad1b0f72cc1c4f312526a4acd7023c5d8e2af87b8ae20c088992da528798bb28e3dc27c8313225c939390af94b5c4b68b327a5344a85b9ca4bc8da1208b2364d45289738c5d90e35c3f0a5a462dca3a1e14a14f35d272e215a9f90f2362ec35cf342c424728991ee4b44e5254dd1f06112d3cc5d81113e0d2389de10f1c6ca8bb14a27c9c8ad0ca0b4db08990b2a60ce71a3e1ca4b497a120973cca50e34f413e529b621619852879a3e8d84c8db43c144bb0e30a53cc3cd0b0ce3b83e8873bc5b0b30b335c47cf312544c4c8899561de2866b9160451275f4a693520a0fd1f25a7184a9b667833c558d20e25293613d242a19250c244c33d3f25646c2b66ba4e20c26444ccf2ce53cbe94b1a713250cbd9392e6514a59812ce55d2525a29a4d50f13e07e4856f12746cdb26e2269789ea462824d84188b13221cab1131f427a1c4db29426a1bc1c92f2ae62c8d8bb33c5587d14a8f814a4ca3e27cf30a294a15a02a15c9690f33c7986d0612de4c9ae14a06926e9296b2de2944a94d28a6b856a5a2369f92f0a543cdb052b1a918308fa1591b6a7ae20a535c7993619e26c5588724690a1620a4bc969190bb12f26e43a4a5ac8f95309f10e5590b08733c21c38a9e10e1a4ad06d8a26740a8652d62949938d030468991ee2ec5586f0db094378e32d64e4919471ae4ac9b92f1e643c8d82536c1a8f7176674ad1660e62f89b06720c114790991c411e4c82a07195728e3cc9090f2362ec3887936cce8152b41aa6a17647c951449687d019c632de1a8259b62ec9e8530de1a44c81d294af)))
(br 103
(br 91
(k 8 21 0x57c30a3e4e447882aae4bd091de24c4a8f707d2cc4e4ab08116689842c872ec2b4539e611f25a5ec2385da9e3084995623e778850f355cd712536c2046b83c95a13c1982512a0c23e8db04424a47c3ca261fc2d84f1454b47b8a71b622c3103710a236718f71563544689317657835c8f09310e8990909e1ec1bc9509522c44c5f2ae2ac6d8898953bc25416c5f2121ae2988f1ca598af8e50ce36c3f89928224e9695738c1731cc3fa264b4428ca17646c718ab11a424494532bc51)
(br 67
(k 6 22 0x8191ea19131bca583724e2764d85721e2be35d0911336c5797613645822cbb0f64d44b8ad254468e30e314c38c451321e43e8a7)
(br 62
(k 7 23 0x4521e189792b21a4d68ab4d4a292f3125e4ac87710a6b49b02247c969712da6349c82bc450ca26c1c8690ce27c558112b26354d0e50b44641c4878e326a8988b29e42c26a57a3e15e9284b0ce27c1689b4146a48112a42420461)
(k 9 29 0x14c378849ae3bc36d030ae49c9681990a47849a0a55c12835c4782d07249c879252124b4818de568188ee1ee3191f0ad13c11e7b8d70d736ca586322c36c23c731ec21e498390931cc9382925418444c859ae55842d0927c3dc1991b1e642c8192120a50c879271de55c1291f0f622c2791a15a2147992513e394510ce2ec819350b647c7b08e25c6b86b844cdb14c44d1b1763cc818a2a1e20a8f879051176848278ce3541c89724c17c291091dc26c6d95622608c818f324e13c8f95712e1cc3b92a0568be35c850764dc558db02226c26c7f0451e40e84a8520a2268310491dc0ec3f8710be1e4278310f64342ad1f0ab1dc6907715a1c8de1130b64cc4b8792b43b8db26a7186a91a578568128e24c8414f311a38c6d94e1361052b435c9b04d15c4f11a2acaf8db20415a114af28a3544684287120a5d93512a194908498138851260dcaf1275043f8570938de5d8ab11a288929021aa4c8938af0ad4dc2ed031ee898408db0428e2124228931761dc3d95e3dc670288812a6505450af23e828288ca15e6a8a5a422b50909b22c44c4d89518423e08c6f0f736c2d87f12626c1bc9386e0b42643d8932262586113b4dc408469c652c87896a1622cf30650af13613c3f89310f4dc5d8499253dc9a88b1443b8569320f724d21051176848498ce1323083c85a0ca12c391562341e48117c4648f91b0c24bc2064ecb68de89837a1255c564f70af0e66d8a791f11a11c9310922c559ca2b236c2144b11e22c339350ca2549088129c21aa291923e4bc9284c88544c2149294513c3cc8583c87319cdb03c88590aa29021ee44c5790323e14535085045204ad0e52fa1ca9a9190ee40ca68129321e4168e204f44c9d8f335447cab90314e1e4428814841444d46515a24e55c978d55046d85707e2bc1c8490f2484398458c229c9535cb3))))
(br 62
(k 0 0 0x0)
(br 114
(k 6 30 0xb9855ae65152f2ae6b89ca8e2ae4586b90e61c1a5052d62dcbb11352c44d1928229ca793f0af266879370b747c7992310938c8d8970d73dc4f89b)
(br 93
(k 9 38 0x2dc0c4959132662bc3548506d24c5985ba1e19c418730721dc3683f28e42d7121a4a843a6a0c29d9ae1ae93823c511941aa1bc4d0d211e2886128a06135c832420443289323429655c4353324e4b4d70d747cb592323655830a4a27621c7194e15e82829c55863276584a6a1211a1bc870720ccab889a821ae538c21ae428269091a421c6d10b226939aa0a7354af0921948289d92b23246cbc9130d608f1bc5ba82212829232b224c328b3144929ee0a721c2dc134832121aa9989335c718538d210e2ad251664148110f029a262129592328a4f4998559c62cc10e3094e1c644d052426a871ad64953906113914144c249ee35c928af03f2140086a8220c28286d0ca0281168786165492b1a17d10a5b91f276494ba88d125204168313bc062539330921b435895242144458612267984993520a4cc928651c629c9390f1de1840a86b9024d81dc4988135c2d8490f638c7982503a234088af10a1a435cb307b9ae3bc928b720a1943110652820cab14a1063542126a83124c3080a9162cc354693dc1bc6b00d5090922122589b0c6504d5254918f301723c1266b8a215e3d853c978931ee6b9092fa40824ca56341ec559c614a9c8a79de17d2ac12a4a388929352b42ac9e812a4a4d44290f28410e4790927c19d0310f14321e29c928b31c646c495271053bc4f86aa5e1c50926a1252dc9386710e27d1308f1de1aa3496d28253c9aa76226266778a71eeab85b8872b44cc598d50ce2b41348f0b70f628408a121ac4947112a0de4381894e5784993b12d3dc650a708749c40a0610f26a3981949a91e284568de0a2958968af1de4ac4aabe0ca2662888b2345385ba4e212909250952ac4ec1449320c43c41a0621629e9290229e4ac878ad21cd708b294db)
(k 8 26 0x23c8584794144c459090870673dc8591f2542f8771de2942942844b2cc38c12c8729c1446d93e1b627a14d1029993536c2651f43c9089993515a2989310a264a990931e22c2558d26a494535391445159d1616042b51f1334dc2666d85a898a79532824384d499857a3e2664943311625443a260af44cdb25a5581429992744c24c8b51c2be8794e17344ca29e62e62aca992d13325a7995926a21c8792f43429e9584ad0f242494b3a6625a9b91328e4bc29a96a4e2e6568969e60514b43087f10a204a7916127494528d526e21e4c90947c4b48712f10e47cab42cd7)))))))
(br 158
(br 99
(br 82
(k 8 23 0xa797642c4c95d09908197644d4113b3bc504db19c5753f15e0bb26caf8ef17e4849f92d0991bc8f8af0ae9762bc89966b19390e727c44c9313639caf8871462cc6588543c2343797641443d1f0fe4849689f3dc2eca79231964b4578e72320de0de5d90b24e388b1a064848faf229e216a09395ac2ec308d62267188982fd1323e4f832d132ec5d5a912f27644ca3a1e21644c55a4228653c4c8ab2b654ca0838a4e5152d0694e5090bb21611f2ae40c408a32651311e26c9386b13e0de658859b61767790f0ab93b44c978db25a42c8f9ee484d7)
(br 132
(k 6 21 0x19544c38c6d8938e6b190b2d654c63cab3126845ba3e31a1a52f03116b2163495a1791b48703692636c9b0db0e3234af16b2a67388f9962c655d3b41443caa89a4b490975)
(br 67
(k 8 27 0x9f93223c1bcf72421e44d8428368825e4264ad23e48447c7109b1e45794d1a447ca0a5a1c6414415410b4214a108f90f232a78a11341a97514f35424ea082090a5e4718cf1271e49f8e723e0825792123440c44d3b24627c264e30f23bc858a7a1e4e4a293f09939c1851f04d10a5785686f4b4908878919324fc9094523e0d4811412858735c9c92713e43cac9230a636c7187911321e228010e21b45682d0678f71c60944f9329a8268c228444d7528a39ca79212320d55d)
(k 9 31 0x9b019c4521e3dc991765043103147c368ad1362290b196184214730da53c215390450b40c23991a21644d0f17647c410994649080ca20c7b91f09655c4d29a5043788a2147104d0e415aaa86f29a2342648520415e4ec6586127e55d1309942c20c5686f1cca7837a1e29e7b9210994644d51f1762f81e47b93f2ae8994f2424648f86f5d42d64da5a2265084ec39a6a132a29952aa2ec0f726c6588f19e4291f1766b41697526a1883291a1321c64d8570d62ec678852b42640503f885264a095e1b4908810c22846904d93523239c81927264071264558831148c9210725788f8e317633c9091953c3092d0935d42bc4d89f17618545142298579411360cf2650f1ee6940e22dc2f8af24247c1e8cb1353504d86d4d4a285a0e45040ca4186d2646917629e56826d355d44eca10941a821443c379391cc9792d29e7b9272421322269d93f28655c9694f0de77889a166a88589a87f47c4d54117653c5090325a21647d2706a03392f2643783ba168989f11e2bc6d92d049aba2350f1362846594f06f2ec9386b3549085da3209a9ee26aa0a26282939031414649094f0f21023685d95a4b4aa8a106aba889a8a6b857844c44d2f0bb49d4119eb194524647c87838caf0991c430af21322bcf72724fc26c791410ce43c9191f0f23dc8114115a47c578cf2721bc9f8bb5ac184265130e23682bd412850510b13e49c6782650b19687896897a76514a69792825acab95f29e51c9f92714636cd70db46410a8290b38c1669d8e33bc09f57cd70ef48d1f04526a20a13e4ec82a6a4b49b15e33c13221e9190b2aeaa94507927c9386b2142052140c4846d85d81146328638d2327e26a5790b0ee26a658972324d83299e4b44295a1c60ce6d88f8cb20628c6d9ae13236d0511933c9091a23224c6595708c9368186ba422168f94d0db49c8287318443c9391f1462ec9186da064143b8e3284a7))))
(br 95
(br 52
(k 9 28 0x4584589185da2647c67867a06a990f1cc44d0911326449c43ccf42c28a3dc7358432c44d0b2464bca790f1ae2464bcdb08c93f25e49ccf12742c49d610bb1850315e39c17640d5347c8f1090bb25412ab5a9a4d444d5d2161ec1c8cb16e2062ba8f8ef25a32c578de19647cb58e718406a6d8b70ca32c8d04519e1bc738db05a0f48187f0cf194990ef2ae40c578cb0c21c46b10b19639cab92f2861ce8f8bb1b640c899212943dc228bb0a23695622619caaa3e4f8f71092ac1c84511f464979231b62dc5149901d18447c870ef216a0872a5a39c194899452ce39c5ac9940c90840cdb2129386d8992bc0af51d091ee42c9692324249cac8b70db15e2295a2266645057921653c919210ca9a8829472165042585d13e48c4694f2e22dc909612ea4d46d01880e92203a216358961949909114cb884892b40c309390912ec40ce516b27ca538c1948495721e48c4d88716e39c658af08a24639857ac24849a91912a47ca7)
(k 9 37 0x2ea48d4511f1a72d6858514a08ef1ee2657557c4f86f0f748ca5103156b78505035b4a98a2885a06b888fa326b4ac848d0323e728245451ca53d0f10908a6b5210478ba38cac8ad156aa885877a4e35c7390321e4649094f14129e40c8783d12a664bb0f722c538cf15aca838c38c65294a988b0a210623caf1091143585f19e35c4d827c84a0a33ca79712f24883390524654c2288b2ac28284aba39c818cb2a65282507a0b42d8b30ee43c2585f13635c3188303a1ac2888b08a17461109216b0882856ce351c979232de54c679590a2d2828b2a1c63c83c9052e21145795d32a2ac2066786f2e22068591a11a39c61109295450229411741bc8490f28a2ec1844f87e5289b03713e4585056f37a27c459563880ca48a8a20a4694e1c623e42c05a71ade2167b8d71561c6898b788a0f451c6109243ca510523426dbd1051444f86b89b0925d40e8ab04a3586b99e29c9910f21211333c55a8a184968e723e27c4caaa0468e722c8487138c36d531ae5843c9750af264ad09924642c47ccb11336c156818ca23e1328999e19e2acf714e55c7390f4d450447ccf22629c44cdb0a52ec27c678a738c558ad39431))
(br 101
(br 132
(k 8 24 0x578511562cc5bccf056aa63f9b505a7b98328a27d1320a5ac19e719c535a29cda8951533dc54d552ba20a9d859aea2c685a3e11f05591f44cd71caa9a7e10b2da515892f24ed2d0f736c2dc5553b23e878625531055ac9d9751ae514b089b32a738528ab1531ce55c9dac26d4168e348405a4acb790527623c679ee59ca78e75042662265b8e73dc2dc4d05a2262e837a861569d88999e29c44ce310259ca789f2d63943996e718ba61c9d86708a20c9c89f14e2cc4891315e35c7b8aa9562aa42a3e1ee47d0b05b91e87827c678ab16e33242a3e26d050e536d4d)
(k 9 28 0x6b9765b9471b642c58c9f1ca53c96a82226958a9a0a1ae9092310b47c8193f0f7176878a784890256836d2123e44ccf31615316e584918d525657c898deb7887a8a28219e6a95e0f72a6898d52de4b4819230f74acab0f738c19944d0f1610ab1bc599ee2b45d87b90f15a504b58b73942953f29e15943d2d10f27e8c80de6b9264ac9f89699eb787b8d72d63949f8ad11333c8c90b2442cc8c8db2bc35489a0a0d733cb393f13e2b4959192d660c3553b20a8f82acf762c2ac4b48c8dea2814a53cb1a322ccf70ab55ca69051192bc5696127220a9596b11933c5daa613f44c9d8830ee0c4a79c60cf06a9664acd71b662d0f0d54fc4ec858cf53c3b835cb18972564fc4aa26514909ab216b09530a5a267189f9560ab44c958b33064ec498db2c253d571611aa2265b8db16654c54d190ab42c44c4892a414f714c2ec56867aa651447867956156308e326c47c36cb748c54c9096120a4ac33d131362944f8ab06f47c33ce30c250491a062d6504909532725549590f28a5849194d39d3303dd5328e25c529330b747c1ec57a76898bf99e0feb5899a9e4144d85fcf736c47d0313e19ea28ac9052864d4a789f28e1769d8db2062cc8c92b15a26c8fa1e232514e709321e5742bd3b0fe4fca389f28a26c6d96b1ce33d610bb48c0a23dcb094507e1dc6a93f2bc738cf38c8b12d10b4ec9c9471ca4d4c592111e5848286da5610b354909193dc9f8b0a062164f8ad0f738c2169596e2c2738878af1c69182c62dc2b8a33545d92b2761e4458e520a51c4f98b43c578f715a48c7390347ca7))
(br 103
(k 9 33 0x47c5793338cb085b2b44f8911aa5145581268995e6b855a5a12a40c6f0af41416e89a4e2123d84aa320664af2da2444086509616c5694b0fe40d1335c7711f23c49c9b13316e0ac4787b3dc35c8b14650c28a2aca38e32764251329e55c969211163dc3288111e6d87194e1ae738719de0d50931cc37a2627cc588b13655c738a325a5bc539432064ed0f08f9c6354b094515635d0b08f88f90a51485a6624c1ae73aa62d68c8aaaae232a188490b2c29d8a28ab1ae8188c9ee15e6d93510b20654c9d99520a514a088f1ce3bc7b92a21643c8ca5e20647c87021c852122ac738d516e4d42bd2747c2451938c39c879361ee40d211030d52bc8593512636ca092f1de15f2148592f26a5042ad3b1ca132579452a66b86a94511e39457959212438b71ee89842ce30ba23e8189b0ca62c5596f2ea35c6d8ef1ee654b0842c854848794508b3544cc23d032c22dca98f728a1aa57a262685152723e43c9993b2064e43955915a08a849414b4b308b0812166b9471b6464738ef31626c7b92f09b26693885a8a12d4cd0f06b9aa5781bcd544c1ca414488af1ce99899a8a3547b92f21e4d56f11310f40ca29352d611685ac222651cb789f13653c578d51ee4ec51c44d2714c77893a1639c9792d50415e35c3f9670ae53c77aa639c9792d21e1949996f057a26a28979b6322909272ea14744c9d91f3950909693b11640c8f109234998e708f47c1a47115e55842c87916354a396b1ce4bc7b9412323bc8288d15e1168f89b10e2f689935254bb)
(k 9 28 0x85844d4b24e29c9593347c42c7293f36a1fc4791f22622d0f10f216b08a993f30e1bca294123259caf92f24e55cab10f23e96895ade14e44cef35c1cc1ccab20a42c4592d3dc12c0611cc8325627d1338c918458e31ae1bc38c89a3e5789591f39c24e8586b1c655c779050e344c3551910b424739b6146156859191321dc7190510b0a33dc828992de62c71a3e4247394a13b42c15e4584aabe5bc87a2614e9585389b4b448d1f0478859135148c8e514d2be51509145028a664795e2be22d1f14a5b8528c611e43d6f043116424b594f28a51c0fcef1ca4bc7b8b0a164088496139c5848c8a321e39d3b2a64584691e424a196725e2269a96f28a116578b194325e93884a564b44251f0a2a268c8aba6611673877ad65587391f0b728a849192765388798f26a57c4ec99a16087a7685aba26610ea9a822169592708751cb5854d3347c504b190b4bc4ec47c99a1604d42d2d1832dc5794e11e2be5793b2de4ac9796b23e4b4ab10f24e51cb591f2668c9aa6b895849a264f84587baae47ce310f26644c9390b08747d050999025150307ba1e2dc959352ae4842663bc9344c25a5349342c43ce70d715719d030968de43889a0a22672821ce706f4b5270b31ca4ac9092d5ac09f19d3329444c4cc8f2324149189f21e1229684fa4e20a7785994a1ae568e710b5ac3108992a244a106b9452a61ec4f92321e999d329e4d412a9995621e1bcd514a5ac909032bc44c504d514a15e8790b57422687899a0621c1066aaba514828b09de51c718e71471de53c3550f46449c53d0f4b4584f70f71ce918328a39ae2dc7b9051c64647398b1aa4b5411532264b50b0e31ae1ae85ad64586a8d716123c718f71ca414ab8a29de2427394e31e5cc828898ef2aca294f1734bc204f708f43c5cd2b0ef5ac96882a1614744d530899ca26849ca538c5853b0a51ce49ca69754850936cbb)))))
(br 188
(br 48
(br 93
(br 107
(k 7 20 0x2e28fa5e60cba9272424641266d9ee3bc5b51311f4d447d250998c65283b88fa1643843a0628a7390d12f2be28296897a3e54ca191926636c7796b1ce558558f722647ce50f714744cb590f25e49c504931472ea8f88fa6a25a1c4db1ca2c2929571de156434e706540ccf)
(k 9 26 0x47c1a4a78e317e42c26a120d2539271de28448ce71e616e17e1ccb687b0198ba71a1253c6a8468ca24c0ce0b50917c369572326d81565f8e651c998a116e28e6d90f14f3bc4990b5ac23e4244249310539cc68e646cc70a9849a16848899c631c9184a9ce3cc8c8bf28e17ccb0952d48184a8719ce2cc858631e6166254f70d21ac5b82125f9562dc318f31c62cc6392523e4cc770bf11a658328b31ce3783ccb30d644c2fccb2824cc778468662dc338350be1dc968691ec05e658771b6458b50c740ca51330a796d1cd1f07711a658848fe1262589792a2265984a96a1aa3886aa5a0ca7385f20655ccf040ccf23e36c9514e2dc49867a123dc434e71c60b52fd2505d0b436c6d06b0da378928b513423cc70269ce16c8587399e4648d0e725a234a304d1c42823794f35424e4bc8d8f723228ce705d1dca385b1262dc8f8b53021b64a94a4382fc418712540a2156355731de3dc1d86a2844a96a29c3683489696a5f48708713416a6a8db1de28c3885d14214c9309510e56c718ef14e1343da8a16a2fc6a8a728e328538bf0d61a43d8931961741c84910e634268f72345cc8d9190bf28c16d2315f47c39c7722622c9983b12640c658630bf3bc7983b9aa528194bf226212529330da50c2d8832060ca6d88d12614a658529ce3bc47ca70cb16a8c8a11bc47c47d031460ec7994729e43c39cf70b53548686a94e116498539429a87b8a510321c5588d23e2be1aa658952d610e6d93308f15c968b30ee234cf08f28421c930bf29d0b49c9a86f28e1942b86310e4bc7781d11e1345f47b9352ae32c3b99e62c9988314240c3688d12606a2aca086303a1b44686538c53a4a4882fca512a0fe23c879964cc047174930de144cf14216a488528ca126418a08da29c9b))
(br 95
(br 113
(k 8 22 0x28a4187390e2d4528c0821ca54b48f88d2fa6546584c8ab49429503052ac65c4cab3a1dc36c7397d1960440a8295252ac0e8990fa33c468b88ca535ad0cf484910b514a48c1f84526a414318b7091234730830c410e57c929b623432d130a5414a79091035ac3b83ba462467b89fa8e2468f840c5d11a11a6581d16a18c3884515667821c84a3e414ad8db1561ec3f93f10632c2d81d2dce511c658832f6434a584694b25c41557246754294659ee06e1f87b81b87e258928e60eea081ed414b423e52a9e24a438294370d61443114e14a739e610910e0be3e82eaea15c159ca11e7996303b0a510e1a8ab244244a70f32344589a9054844c86d11f19640c55837037394738f31222648307d2d414a4b8911e62ae4688b14e2d44c82214469)
(k 9 28 0x26a54c5aa3614f47c294cb42c0bcb70914243cd2f0cb28ea197b07f5bc14aa391f48c26e85a961960b347c9f94f1fc5385f0f321c398539363389f91b36c216a398e1b62466592f18e4d44691f43c3cc20ca739446d2706d8fe296869ae11b294b094129a6545a92528a4348294b2864249388b18e36c73aae0731ae55d3f2363945290f2b64346d8c744c0479ae3f86dac620c3297b29a065265710a548c8783296a2ad0b2da55c5388f9961ae638e51ce818ef08991f27e4350f11b504d29531430cb15647c9142c32843d0b4d447d7510b1dc28d2513741421e8daae51c51cef04aa364d45a94739c1943987131a0bc658a32fe19cb08ab0fa23c2b85a8655c48297540c5052d11623c4b9572e66d93f26a1dc598ab11a4dc40c8d85720a6591f1272de738ad9364245bca190343c46c7389757c5b94739412a538712ba5048289aa4a23428e488fa2642282446f0f62dc650b5a3639c9b11b0e647c818b710e23482afa136b0896a1a7984794b25e4fc898f32ae43c8f8a2a6e08e558aba1a23e7388d35ccf055ce515752d2329a23e4dcbb94d4b451872aa623e6b94321e51c1ae4c83594f25a0c4a514f0fc5384b89126a3e89a95329a48c8d3cc0fa7994721e22c8496e23662c8694d26e8584c96a1563cc4c936079b1e3499e12506f504ab28e2d4a684d83797d244cf1472dc368559064242dd0f32c52ade2644d8c723e2aca588da1a12ceb8b70c622c5989b9e648c58c798a22a64185a83a236c4852a424fca3851a4e23e8290939cf7))
(br 99
(k 8 23 0x1131a4b89c61c682821c830140da418d62262684391a35417c65043136398878879261aa21e6da1255c598ab10f32c4951b1470b523e8795344cf70369aa53c7389911f2d43d05b8e62ac658e70f736c8d83d2063f82128f90f26e40d0526a2d4558559363e839c9b0f744c6592528e1bc81afe09938c82b1a20626ccf07309b43ca70db16e33c8189942c1f40e3514e716629c658ab4243b9031261c40e76a49b2642348704c9365a85a94226a0fa4d49b32a33c0e9452122346905a887126348a10ca0fa5b832956634228710d436c859093546713f2364948f9952be5348290915f1fc1e8ab2fe33c85a4e0fe1ec3e89b0ee21c7791f2065283dd1314142c47ccb0cb26c44d1929e2ae77897a1e23e3dca094f4d45cd4514210b19d0312523e51c8192129cd7)
(k 9 33 0x4d4ab87709280fa6a328390c61ec9112a598354968db2cc1a8a324a2542d90e0d61fcb31b629c378710f628c1c8350ba4888711a23c4a87324c12a4993516ab08338931a424c59a26414a399e0b322623d0f14e48c8d89308f0ae494b08651265ccf314a14a778126398ca23c8483996613cb694110b2829687991355c504db09328c28c9390f24a4fcb094e1e62ae8990b1fcd712712d14e47cd53dcb700ca499661f4a393520a679130f32dc4948714a7181ae298a324eb9847cd72123286bac221c35d1906a96e7786b8ee16e718910b736c3e9060ca4b44a85b26c42c2666b90f31a0f4778f324a46c4589744c35cdb24e1ae42c7988b2363bc7b966156848519c62443e89b28411933cf31c620ca394b23e2945a8db0f343c559212464148d90939c2441328d96a1c43487d2660c49693f11626a339951b6114a29750f3254879471ae415031330b0966166898e31b60ba499192821c6a38450d22325b88d9131b6848898912ac43c899030d251c4789535c0f62e9366792320a294e50528be96a48c3b92a39c1c47b0da1f4298e314222c14236c8f2461b4b18951166a8690e711e4d873806a8d90b0221bc8696a4883f28a4946a82447311628c2d4f728a35486899a1e6786a91e1c42cca50da4985a89b20c244529e629a1226787d14a3cc9702e92633c4889535c1343dca511935c6a96102944c9287d2348288591b29a38c50423ca51223cca582451b36c52d7d09b5dcae88986ba3216aaeaa616a1b672a9a7b89f86d8952444d86f1ae42ccf0cf5ac245030e30e32951f24655835c8d0771364994e15323e354ab0d742c395050f648c8784d0ba1ce52a12082a1e6789b90f42c53cf310b56c738879ee11b2a67b94a29e39454cd747c35ca711907f44c878b520a25c338f70be29472a8e22651c25ca521648c1fd1b1ce0fa7b87b8f60bc538771261b4424a138c0bc3d94116a1ac828e32321f4832dccb))))
(br 28
(br 72
(k 9 26 0x134174cb0e307d1ee564cf156728348220ba508174cf0cb2ad250da07419e928b32b4424558cf06eba829865a2648cdb044c770ad0d4cf28e42c86a6a10e36c950cf15609532cad1bc15e6585d15a2cc32d4f35c0af38c6b884a9e43c498cf08d29ccb0cb1dc4cc370da65c0e9aa1c6528106468870ee53846a12054a083707a074074a50d5214236528ab11e4848692322647c858f31de14e7b887254234438da0d529c5095921a49ca09130da0dc3541d38c29c0e60e8a66b89a95a26a38d0306b90a2ac6f09f10a2686ba4a03a0ee1ee569451b65d41d82d0be0446593511a3784d33cbb086a5a4dc9f1b65b49a953174378112fa234ce8438da2b45f4950378ba36c5688d2123d83682a0f4424a509f0e329c4787f20613e2b8af1062941b82983a24a29c7194105a23cbb07a13e368539b60542ec950f71bc6907287b1f4494ac8ba21c1246f03a0ac0a8ca92a62c2557502b2fa4785395a2168483d26a67847c5d90e42ca98e30858de0b48492f33cda97d26a4344f81132a0f40a8ca8fa14e0547186b13e2495d11aa68468579251f4a692d0da24a0a8ae86e2ec5280d4a51ca33c4687d4241e9560f62ac1569286a0b42e81d144bf)
(br 80
(k 7 26 0x1ee999371051f4a29611ca4fc4f86a8299ee2ec8fa2620a569030579e65b4a28a32168795d08d29c978b31de39c0b714c8785d8de48c8987d2bc0a65787296e46c518b31062b4e32166d8b0a4a0e69385788990a20a348bb14e0745698e24c44c6d90b06938c4990e176354738952663b811a498f714c36ca70d521ea78539252ec44ce50e52b48182dc6f254d7)
(br 24
(k 9 29 0x328e527cae94f24a2cc0ca8983d0ce2ac4f86f23c53818e23d051f41e8cf12527cca9750b73950906524c1f41965b9c62147390905e1c63288996624c53843caf0ce28c778e70373cc2d86912623c2888508527c358a733c1f43946795e0942786511e16c4186f14e24c32c57966214938ee658cf1461ec878370a215c2e85b0de194478579ee196598718d629c2bd4f24a42c499b646811f1947299e31ca784b196849351c65d806523cbb1a4494c70740728faa291a3ccba857a0a17c358658e55040af3947d2ea5155d0b749414cbb0cb20c0e8690678fa4783790319432ca304f87744c5d90f31c10a4688f53c15e1b65991a55c968690cf23c3586d90606531c9f1560ba24a5dac215633c770e518e38cb70ab0f665a1219e27ca70074db16e634798cb0ee478a724c7309297515e349351ca20a4bc9a8630d627c4901136c1284d0a21945195a28a15a5b90315e085514cb0ad2ec2b53515610f10628c3f89336a5145315a728928a231c16e728a71e61bc859030fe27c4793524a11a638931b62b42f8ca22628a19e928cb214194db0cf3dc49d0b0251143dca70654d56110f21236d4f03b903194494ad07739429cc715e26e658d26b83e82ed3323e1aeb98ca1ae7b8cb06395e2cc5d9c60fa3b831c8d12618e478b708a17442a1252819eb78ef0719ca7b87b0562de6d84b25a40c38c830cf2dede85796f47c4354707a23e33d0f10f106858fa35c0f71f4479c64f8570a3045234969030925d4a09351ae23c6b176063424156468f324e46c9688f01bae27b8b88f31fca51711ac55c8d85f1b63cccf0db1bc87854d1f4142268fa6a1e644c878bb14623453d1f2ae6b85186b83f94a47a060d717620cba81d23c20c9f0de1e83e846a124946d8b70be1ce11a8f85b27c8194125a728ca24a28838c8d26a36c5185f2b411a3e8a329cbf)
(k 8 26 0x65c770bb073a8a4957326a36c498e6176b0867835c82a1216e92ae2176418352144ccd50a2ae2214c70468a635c6a97526a658b882354535c4999525a5d49a94153c4942150938c1688282cc47a264847b90518e32c8517120cba81d0d64d4af0850851ae8497503a4d44190e0852e6928578d711e658828cb5d40eb1a1ae53c738af1264146d065892a124690303a4d42e97e1aa10e2987a0770850a442cd51b61963688d42414c6b16633c3d86b90e2fc234652541ae9286505a4d4879052b41ae27cbb12a09a3f84a8f62fe414638368e6498368cb28c24c1285310647c3f8bf146254870d653cd72824348f9272ba494215131761ec3587f17128c168af90e36c5f9750954145cc578b34242b49326a6781ee1b8ab35c4184b20a12a578db17e424ba8736346f06b91a20a3546b95e3dc5d8254828c7176b88d538a32d090cb38c2bcad07391a4386f3aa0f45f))))
(br 103
(br 40
(k 8 25 0x514428ca21c22b8a7257d24c65065514575c905d6241959d29e46496ae219651c2e99748453c2b4328e757535056a4a195610398e70fe4b46503426a5f46525aac853c3290a39c8cb6a13523e6b909226495751456545144d86a08521244c2328e174b50150f4c684789b932214578cb32a0d42ba4d51b13523c2b8731b60ee6589f2d42649b05a8db2964b4ae9955c5090458ba0ba59a8a08b194ab232488a2852d8335e4bce499915e21ca291332ab883d35415e6544959d46c169b529e584ac892aa6332be86591b42c46c4fc8f21c4d4e710b4dc2dc195755144ccba9aa29e2b52d18d43432d19504564565950b55d4a38d7153514c085755321e47ccb1453545654f0b50f32bc9b95920649d4112f46557)
(k 9 26 0x1cc1954505d3944f9951e68c9ee5048d9ca22c46c7ba4a35286856a6a42c4951f14510a46d2f07729c8d09f0f32664686f0cb2062ac4f9b64647d0979ae5142d17323e0b4639091762cc818cb1331966b8495451561bcce9952ba635610468ca4991918d28a0b54144c1b6578ad2262ac169192641147285d12c2263784707a2acac86508f2320cc6d88b1564341693535c3589f0655145f05586f05a31c5688a1942b89f05d2649b03288f047a1247c6583b94535c1dcaf1cc4c91a11a5386d8d72b42585f136ba8b506d94e08d116329660745d8970b31fc43c468a726e3cca28651662147705a1255f44695a1ce2487d02cc9346ca98f715a4dc6d91912e1fc3e86926414e3293623e1364c8ae07d1328d9192bc32c5a93e2de0d24c91e23226c469564885984991f06f23c2264c8f7212598479b63289a95a0931ce2ea6e1ae2285d9961cc15c3995e07723e328af15a2649f0451f48684949a89f194ab05b0fa1a847829956428848ad13e5d44c98e38824c479220b308e3cc2da9e2e88b2c2434638b70de15a228639321ca46829c5d2143e8578b314c16a53a3226c1490e23e352c791929e674a597325e2641e89a9ee226a086b0f755c2bc8701d214d5))
(br 93
(k 8 22 0x29a3cc3189b08d39c23273a421963592f03496a4947282e8a2848899331032d4849251ca4f84887ba12af87b91b232394999232064848f95e0328a2898f72426b839c4f82915e47c1b86d1444688b14e174928e51e624487048a8a4d45796110e0d45a9251ca5585cc3289125e31c5cd0344c27d4f2360ca4b50f0e524a7b840c650350ca2999525a57d0b1251b44384896a0e523c8d84396a4946395a2e20a4073534e512617c968af16a188910498ca2888742429c478579ee194a586d28e2449694d0915151936c06b226468f724227d7100a0f436cab0978a24844fad613c15e28a26458db25a3cc9188f21a4649992f13e17d4106911e214a389f18e47c5785d24c1ae4591b2164381c4348ca0a4ca8b711a0344384f42421c1bc932664d83496a29cd5)
(k 9 32 0x1251448c8d68f84f25e21c6d8a10db29c728ab35c284f70d73bc7386d95e147515132164b48f8a11566b82995e13cb094f15a2cc144871de29c978e524646c738f724cb724226c3e87112209fa1e6d843cdb04ba2643cd72322327994f4cc8f827d1f28e2d52110b29c43c5593624229caf0579b68d856a0610a1568d9ce0ad36c46caf1192dc0a65ba4a29e8588d9ce1261ca5b90a2121ce4d8912d41734945323e1b613c5b87d11e5a86f26a584ab0ab24a29c2bc8991a4d4088690da1f44d5211145042bc299132848489b0da0f449877022124d50e50ab354713dccb0b316a11f4948182d2ae114348d51434b4c699528ab888d9090d51c43548d15ea686d8712124381892516a1a41f88713c13c6a83123e1449a8710da214a292528432c3dc499aa2dc4f94b24640d4f058c9320c8589f1360b45084f0d25580d23bc899733dcab9272a65a9450d640c5585a99625c5988f0d520c514710b553c424938b31562bc6b87147c1262890a2358314f08326c3583102255c2288528a49442c711f4226498ad0ca26c6d84f8559ae2264d8b306716e4d44f8ad42c42c4da4621e46cdb3dc0954526413224c3286f05a1b43494d36c4f8d50a11326b83f29cc7)))))
(br 198
(br 48
(br 103
(k 9 32 0x20a09438c6b08722610d2521243c248e615c20a9b94e23c23e7190f1ce2dc798cb22623ce50e519c8d0b71dc0f27281514612e1283a1ae4c8438b72122c20e64e42b8e51048c8791748288a073394479020be14e23492909394519130ee23c9101888b054710cb26c54c4cc469571ce53c9391f2327285f10e5f42342508f014488938771049697625e113234ba94f32c22621c9090b14e4691e21644ce30e31dc4cc5f0e226c4889a08a196729562a621e21e5f5092065d41ccab23224c8d0871c41b6439c61ca4d89904d204134912cc25a478810f215735c3390f2dc0f6479ca13cb68411531e640c5d91615c5185f9220e62fce304897e3883ccb729c12f1229297e17e538810e24385d88126c4941ed7d0732044d881aea16e7196d1226586a1021e82ac599360e44791f28e0bf23c89896a6e43c44cab35c08c42d41226438a089e1ae32c878e520a464b70d721eab832cab06d8de0725597e1569988c8ba51c599221ae26c5987329c9516110336c3945bb160ec2488191e53436cab09515643c5b99624e255a10b74cc2544ece52065048792f0db534b3072a4a408fa12a2262e96f29e39c8c92d2ae5b49792716142c5f53905d1344bd0f2ba8688298e29a4888729e408950926243c8a72ae5b41752d27e5744c851072a9a29a818e749c44c4513f1ca574daa32226a08b193f5c4254a087390eb084891317c2045d46d91312a4887195631cb08bb1ce3bc858d224e0d2204e5216ca8baa4a1751761349988747d7d0c3a269c8395130872050f05d2aa47c4b4b8a9a4e4928e721643c7d113434b5)
(br 93
(k 8 22 0x20a5f92a8493b14e6d91f2061b64385f9ca24c424cb0db43c0e66d8e339c47c0ba849b62ac87865a264089391f14e12a5f96a16e2ac5f0e709516a1bc2548f2166d95523e0f45382e9021344992519623491043a164cca390f23e6049688194721e42c96ae21969d93905d5b4ae8a092f27642ca384d10239c8190f5542fc72a4a2ae129ae0b692a6ba1a041425234730a321c4781d0e217c1e8351ae15636c6731c3cc4084a9ae4d86388707119c778f320a28ea98ab0672064a86ba661de458859472063cccb21e12339c4588d2264ac4a8a9a6642c8689310f32d090bf3942fc43dd14b432c54cb313640824cc711621c5b90f1de35c408638ef57479a3e23e39c47d091de4ec6d8a0a06196638b50292042446906217e968439364cc458b738ca5)
(k 9 30 0x1412066045052d1565f881a6e4bcb995d2762844986b98e9294d0992e229e81881a720d751d752da0a535c408c7212d294d2328f89d903654294ef0ef2d47388982851331c4951f1664648190938c08f18e85a4a16a718e729c0a5212718caa16534898969362166b88b2fc4988114e9585588190938c519130a542c63871a72012ca538cbf1cc38c3b88f2dc2949b0e736c2949314282848c8590331c3f8d71715b4b08a721a878858b50a235c9d94d0c711447d0501fcd70fa929e609291a40d1f276434968770e24c8638e332a42c4d0b52164d85b96612531c5a94e39c136654738d720a639264180e30829390310542c218671b528c3521a52882a8e0fc494f329a0fe2889903a22c538828a50e340c1f87321244c414819b624a4b50b1254345d0a52343e92208596e31ca08ab32a4ecd725a4bc9092b2463bc23e5f90344c27e424b711a264799c643c1028493934240c538bf41418e35d0b26c40c8292216a73aaa05b50314a424919c614a3b9611032ac968d72fc29e4b8f31b62849d89b206a385fa1e24c40ce71027284949323e24a85a6607f23e6b9750bf39c1fcdb2c223e99835c4796e36c9194e2168686d96a11e778738e62ac2ac6b2544fc6b89994d2b62945192611a21649a1e41424a859561b69188594e52c2dd5714d39c26e9991323279842cdb40c2fc498e71564ec1ca49a561ac8c8b509329453a3e1ae42cb38a717e8686d8a724a6384fc8f85f09a8993910639424a5b91a24455824a5faa6504a50bf26e5a85a9ce11691855a761225389b13f31ce30c71e61068588b29e4cc958529ce464818ab8c743c2fc910c717e2dc4690f29c42cd70a516e42ca79190a539c6b86b90629d1f51ccb)))
(br 114
(k 8 23 0x4985853b2ac9289f3dc32d0f0bb29c3dce710e4bc2ad5311349c9190915e798bb12221c9593b29a4bc4652713735c928adaa648c44d091661ae8787b8fa6d82e91321e39cb500963e9967b89111629c9592d29a494a788725e48c46527166424e31271ce2a66b93721e8181749f1ae2dc7392f47c32c5750f126196798bb1665c45d56108f40c4dd47195554081136658d7aba9b88f38a245130b3226978a3a4a2d4929470914cd1311609e228baa8215e5395713615a9388990e4b4408b316e71849c4cd134dc978e72ae5cca094f1220a67190302323d4d09ba1e51c5d8999c64fca795724e4bc478e728284851c2453f24e4dd1307d3dca09572664b55308988a0fa2dc478b32340e49109b534ab92d11349c739412ac166a58bb1e646487858da1266124ae94d1661263b88144c4cc2454b1162ec8f47ccf)
(br 146
(k 9 25 0x1321766d836d132462ae8f96e0ad2ed0306395a5cc559612062286b9e63bc36c2644698e4bc9b9ee0899b663877156264e306ba1653858424d0b1c62ec36c452e62044bd3b23438a120ad554919371322acbe884ae64b42b51f0ee38c818d21b665453c8d13249c3b8fa2fa09e2298326c11a2dd131e60a115a5d88998e4dc4d9b61c4082468fa1b64c84690a1b653853a0657838c8598e484a58f30bb44c094db20659838c538f71666d82dcd742d4108f14e35c2087710a2163ccb70bb0824386ba061f4094b31324dc2289b17448811479b2a4e42c6aa87bb2a4e48d38a57414744cf75c49b857a461c6a08799415f42dc579b623e35d030b7424cb07ba8214132cb08af1c614e63afa5d4caa1a0bb36c5588718e244b50972ce2646d8f706252cc48c72ba1ae5d8cb0ad2bc6ba26216478c726e2cccc8272c4b068f91a282388438f72964bd7d11310a664b890325e54c19620a7e4b49381cc450de32cb58771665782986aca8578b0a2608b60cca87735d2110b29c1ae15ee288a484be8a726cab859842c6b8279c6468208d25688f06a0af2344094e0722887baae1c638842c7b92f0ce31c4788b16655c6d8ef1c622975655090bb0e326e4292204f8622dc3391a15eca939212244428fa1ee47c9389fa065a85752f10e44cbaa1a20628e2d6b89332c23bd1324e24e858b09ee15542d4b11324e40cab93f5d416a4fd034bc25a85a6e09112f60d1321655ce2a761275f50d174cf)
(k 9 24 0x1ee147504ac937136584c4a2629c35c7913321e0af44c9b93321e29cb716662c3e9e63bc73844cb712629c739c61968183e98e2564c89b8990bb31c870af2c26656112247c7785b9c655cd08bb10f4b4569534cc47c9912d21c4cd7d14b57458411ab0a6626d410af53ccf06794e53cb79032a638c5b89125650489a5e2d61ae1160822799e39d3310e1ee33c6f0cf29c2ed5d0ab1032bc4508594e638910ab1f52109b1c644c858f72829189d92125e11a858909e639c29cbb16155c4bc9912d2dccc9411534ac32c4da4619e4884cccf0cf4dcab96f04529a4ac9195308b2dca08631e6658c744c48412b35d331068992f2d622c778e720631c4c9232ac44c4587d246264958bb38d9504389331c45877109096318fe2b45121a0fc9312e658b308729c32c5d1ce23c10621c6d8d21444594d43c958ad3561966d8bb07e5c444d3b2fe4988f2840a2718bb0e623c1a4c717c14d1a436d132844b93311620c148490021dc0888f27c1165c4b710e3e86587d0ae4284387d10622c4f9560961887b91f1de43421a1a4cb2ac3b89f10e4881aca99370f26590321627c3e88988c9262cc47d0b24e2dc3788f96124e8489b90e54c5d08f2ecae8ad06f087424818db26632c7b8795f42265689f25a465951954340ba29c189954dc86815044ccb13e9b85d14e34a1e29a06b44c938791164b48c88f6542e8a70622299e0b31164889326648c7b843a1e27c42cb725610e418ab08736c9909590d28e44c4784b0de48cf720643c4f95325e49c778871321b627c29a9b87727253c7793b2a649c3f89e51c28813d2323244ca38452721dc4192738c23c2797629cc709f1f432c5d26cb5))))
(br 93
(br 107
(k 7 21 0x28249cb793919643451cef10b40cab8a3a32232538539aa21aad8e706590d10ea08b6a5a464ab8a5927232b08a0a6a554b89393dc3541a8ef0f72946586d17e26c508e70cf22d5d0a9a26908538f72ba8783387112a174ad95d11e39ce515d14e4651f1130814ec318aaa06354558e723e43c4e4a9a429985b85ad732da56c67896a8250c33d4708d21c32d6109360c2cd0f3542340d4d510e135951421dea2843d4539c52c47d4739509)
(k 9 24 0x329ad204be9950be5c43889520a102848978f32942d46a89a14a354ab0a52dc20a3549107329473873a12468ab8b1a3e0ba738ef1c655490853a0616a8c8489e619e4d8c7a1e16a4247990344c690db12b1c64884897e40c244cb18e0ee24c424b718e2fc730bf39c244710e71960fe5f8b510212a4988b2942941cd5f1225984685d0e2354b08950be2d49994323267832ce706533c9b76c354488488ee1aa5a8ef1961963dc7310547c39cbf0912563284152b0ca20a5fa1219636d330731aa424388a158421c51d093940f73546d1421c4348be4996b2a657ca387f0ca49c978ef1ce2fc5588723e4cc6a8999e6528738a520a2049b08f0d643c969032762042685f96a1a41747726612c8c86d90e2cc3885f136678de2ba6d92a908e542438c5b1661665289697e1533551f0db4cc57c8799640c798414bf14217e728a092a14a4593539c08d3945b4694249a99e242aa86796a0f70f74849797e43c498ad8ee1962cccf08f4cc33c458f711e8f8ab8b620639c868e31e6938484f70f733cd52442449a8a112a1aa468e716e5387b88f11620a6785b26629c719362760f61bc479031c62fc998e75041948b0a526c638e22ea242848f70d558c5d587123504424e510519e4cd1309b1eeaa872a6a19e26cb551d7311f082a8214e6a8cb2445a8930e22545044996344c32c468650be2543892d2065ac538ce1965087b86219e4d88d8c7206484878d5126282658db23e5286a8770be2dc938ef2061734b4db19e26d3308d0914141ce5f8b30e7244a511f35418c9309132c1942cca52040e66a99e1222549b10f5145144a8cb28411e4690e849464d53b1aa24cb5824cf710623cb509a19ecb86793628221cbf13b4bc5154712f3cc4ecab14224243d0308297e2852709697e3548b0a1a1e998659092dc3545ba56127226294b525632c5c50947c1966a91f29c23c31cbf2662ccae8a708f284b091336d0b))
(br 95
(k 9 29 0x538a513635cf30ab40cca9091b628213236d2d11a2dcc49872122d435d712c22826384d9131224accb10941432cab17147c47d5d0a512a484c497d2c25748f8cb2f6194559e619635d5542c778a38a394e52cab8c724e5846b995282434e717340d2f13628ca2865244a195f09b21d1b12746439d370ee3bc464d72724148490d1962068794713512a35c828a728e464909e60b540c87a2629640c7988990354c828ab1ae4e4a390947c25a8d96311626c9388d9962823289391e35c5595d2124350b33c25e36d410ab5bc9195d1e62463d8b528e2dc226ab9032364accb10328c58c45a160e529449cb54b4116488830ee1a40e9320a53cc678ab1222642457507d5544192b27248c2d54720a20a45a3e10649ca384894128c3984511a1f4ae8529e61e49a92b07622ce709691f1ce36d271222642e88f94a4142942e8f328e41486a164384390b20a538b6905146504659430a539c3956127243448d5d12308b32c48ce7514858baa5a849c61ce58cbe9712aa50c418990e713732c718991353ccb894324432d472724ac2ad2709126a8692111324223c9a95524e2d44b88357455c4c8f32e24343e94725a5f51909948c2942ad3522626a6794725a4d879a1e414484969712fa26432889aea414a393542c264558b722c216969ae26a2d4879833625dc969892fa5d4b88672aa4e4828e71222dd1f13719514a9690b2fa2566595d11a47c67a121092644d87329cf7)
(br 99
(k 8 24 0x1732d47b8b889a8ef28e414e311e418718834242dc3bcf71fc58c41509196af87196b212b78604ab9035145a88d4e428e4d48347c2d46f044d1f20c939aa1473dca514128a1363da1628e2264191f0fe1bc9d9272d646c8190b5fc51ccf050cb5276b98cb1665288727257c3788d21251cf72d640c1ee32c4696714247c43aba24e6a9af26e584a3a1623e3dd050f72c29a84399e21240d452328783bcab1c642c8f8cf0a096aa393928a1c646841a0a1ee584d5554264ab91b0994d4a28a119640c4d48d9b649c1791f07a19633cd507b1f44695529c1deae87b8ef5046d889a5e26c508cb20649c21d1924209326410d0b19621d1f08f90b2da48453849a8636ca290f3545089b424d7)
(k 9 27 0x99926898539e639c879ae2948d9232dc1de5b91314a6d808f49c24d0f14e21e3f9ae48c5a96e5850b05586720ccf88128e5050944c6d93728646c8592d21c388b991e3bc4aca50ca0f4424a71e61dc6b9aa7b816a899064ac58caa8a116a51c938971328f8439663bc5283d1e6718538e32449d9030fa26c10947c858b52dc7b90d2c243c3b89310946c7986b92a1ae558e727640c4bc204479ca23e264b6a8e4248783b9ae50479a2607d18f23c9089338c6d86f10e3dc8793512a48821e6b92646c1e92d0932443e8e512a3dc8689aa7639c848ca1c44d809542c798e728240c2e8f75cc9108a1e6438bea322321228990f394132489162062442d8931ce5548691f2e6538488e54cc49d390a314c11b2445d11a22c3294512d4cc518aaa424e48c93508a434e30ae9734d4b890b25a282a2995272554b582f2661e64a87d26c5ec3993b14619cb694125a4347b90b2725f5091092266a826a8589a1dc519570b636c498869e63bc7b88fa32212728999ce24e43d6119744c1043ba066b9666787190b09311e1dc1044ec8f09b39c4b8a38fa0a4a51aa7b87f0e311b25c258530ce1fcb084b9ca1e4244952321224799e2764183390f21626ca30e51e64dc3dd130f75bcb586ba1643c57d2307b88b0fe24c6787d4cc3cc52cd744c9190b51cb710f2be95842c8c91e1f4464b70fe4143950911a254418a30e321242c9314b4ac4cc6f1ae22d1f0e313319e89867a361ce799052160cf2de59c799531c61ca3fa26282968a09574644ec5289146c11a899210b546471abe0de9586b95d2722444ad0947c212a0a0a7b87992b12b47c9c8529ca33c42cd72dc4cd232065587289d9ee42c8294724628c8c9031ae4ac8f86aa1e3cca70b70cf35c1aea096f44c4890302f9ee8588194e2169d92b0f739c4ec678c39ae8789d90f11e1dc268cf0fa848b693b47c47d232cccb)))))))))),
(br 98
(br 106
(br 48
(k 8 26 0x13d31c7786f5049d95d1964cc1791f06f5acb087f28e15636d0b09d2dc7784121e6b84f4504ab44c9091f21e42c28c9394e46c4c90e1ae36c7710b24ea7835d0b1961dc4190d2364b825d0f08246c898770a65aca084ba8e4ac979231132dc7787b1561fca50a08a723e6b9e60ce13a558cb38c32cb99133024848d8878fe1ec559611c62fa44d2b13a21451c970ee28c419a616e12b3cc6b88f28c20c5b83109d36c4590d246398878ce1467784283310436c4592e46c4f42552723e46c79923116a783bca734c25ce30a30a33bc5b8d71c653c77097294c3)
(br 78
(k 8 28 0x6485b5223c3d87725e1fc1b86f1164e43065b8639ae1fc14c8b06726d13252332918cca9e348c890a08120a1fc5789335c3103146c24e47c029230fe0c93929c35c3508991f32a504188189020bcd710b15636cf3252226a28798a7116a3879ac21e622ce324629a8d89a3063bc9794f24629c4b8b090a069414b6a3e46d2b031144186c088b2564e436c3787f18e18c0543112a8980d0b753c3cc512f227aa08a75c42bc2267987718e47c4086242c8d93b28e7244b8e20154d71c634d0b226a697908529ab89751860bc1ae558e246d210d715e1bc919391262544388120c31e348b705396b23652c6930c1a8510ee15436c69a660a735d1f0631c49d89311628d0f)
(k 9 34 0xd228d3921646c0c8084956042725749c86b1061dc950f644cef2bc478e326e21c4990b0c336c6b8186539391ae2bca394110f2c20c9131c651b0248421a5795618636c971d436c4394f28e7b85793927a42c2994a0348ee5792b05e42c298a301245846c3494e22c7f0d28ba4848d9490320f71a58134c09634e9195e22c9089a27a216c08858ea21c86941226484c709082795e21c3b8ea174638a20af1061fc4b8870ba36c49b321dc458c71c423c28c484ef1ae16ca286313e618d30a62ac458a50c435c36c4a90d2465389f0f638c7b91308998e5586b92e2263f86389a1c4458d3113294438512640669393723e63c0ee53ad61a69185393e25c9792119635c35cf71c626c11638c998719de3dd130fe26c2594f0f30f343ccb14d22630c7792313957487a1a16b43cd325e25e43c3a94e062246618b5b028d84f91f11b3bd2109f1565843b89b0964bca78a735caf0d32043dc77871a2615e3391b0a342c938899ae26cb70559ae04d1bd131a646c48c9b0e222ca788716e6390a10b35c096458d712120a4f90f1993cc15c010a21c65145d0d71d421e4fa8e045a0a4349f53c0de4285315646c259056049789090e5785794a11b1c49714f2424082bc8990b1b626c6f06f25cb70af129294408b71a421a4f41fc9989f44ca291f0cb43cb695e36d390f71ae2dc1913307710e36cab16e5181564586f2bc6d8188db35c438a516e1164089750402122c3493918e528af34c55)))
(br 183
(br 107
(k 9 31 0x24e24e0c32ed1f08f36c5793f14f4ed032521b6848ab0c32124a4578908de21c7289724e27d2b0c750447c40d3b49430c9914f0ab424929ee29a5f4a59411562649493628e3dd371092062dc4992912e28c618af10947ccb05da4228e9592724a4dc4f92928257c4b8b72762944c8ab1ca2bd330992129787b9a64cc73062534b59471a61bc6d88f0ba1d46584e9861272dc851266dc4390314a3dc13ab8865895296a68849814a49d851c311b652d050b760c4252f093a0a4bc670db57c415871211264bcab1a62ba424f703112630cc18d32421ec1843d294bb13e13a3c85d8db13e42418c3985310e27cf725c25c9912512666481873196274699613061410c4ab1b628e8498e858484a51a65aca089910e57c5b92926e47c24d091fc40c4152539c24c214318690ce1d44785d10261882a1624ea784e8851bc3dc698db186528528db21643894a1210e5e48194313a5ac829332be4dca698f23e1bc9394e0991b61dc9487310a5355d2124acb58bb1ca28c4ea5e13a4a49586d0ba252828610c613aaf89593328c538af92942442885a5e11e658a69ca2645296e13a2125d89920634c7f10339d0f08f0ab274979472d628e728631ee15669857ca986128e5d8db13a1cc7b8e52c64ac97b061e434c5da121b63d88708527c14c970bb12e5283c88731c31c558db0e62044a83090a27c6193726424c5d94612621c2e88112e5349d9331a628ca38610ab2941714d1fc1cc5595e49513)
(br 93
(k 9 27 0xee55c8f97f24a13e19cef1ca1bc40c658ef31c0ce8492e05723e3bc9f10931c46c7785325c711460e63d81ecef21e40c5192321630846c971c61ccf7048cf71cc779250fe14a8686f0622d4818c7146394a70399de4a47b91b2e647c858c720653471a4e29e0ba7188d94e32c2664b8951ec1882a9267381849511b12638c6929a5b824d2f1ce494859430d617c698c70933bc8986f14627c27c7f0f71a63bc5b86f1ec719561b416ec193d23e43c388c71c653c3787327427c0191a47296e04d29e3993e28e338310370a64988d9568484f96a40c8f0ab22638c8d8cb24e3bc174b70725347390a24a10514c2f8cb22643c8d8d31ee3bc4a94a53c538b50320ba6d85a8d224c4e90223625e46ce71232365c4f70e743c9983dd4342c49473a0628c535130b88973dd2b07192e2044994a0513dc929a64d830629a262127193306e56c8f85049792b3dc1c91f252274869050ee1881b8953bc23e5b8fe1c61fca09961dea7871a36156818299a60de7383482547f154a514e5787747c8988111b23e5398328257c9d92928e50c4989b13d14e292a392743ca583da0a29e17c3b8932b650c3d9b61b64b81b527236414e30b9a06338878db28c47d251472868587190528e42c87871a9e5b89091f1831568989585b49c60d0f1974946354f3bc40c1b659c8197f1262acadb2e8d90528619c4d90f39cc3)
(br 114
(k 7 27 0xe30b543cdb26e514a99712ba4bcad96e16e4f9c527a4ac42a4621e7b8b8a9e16aa0887a9a49436cd3038d132664f8d32bc5185b92f18e504928f72ac0b52dd4d46c02d2dd0924a53c4091b21e8f826d1b39c43c2d4af40c2bca7)
(br 79
(k 8 28 0xee4ac6192f2961ec819c60f64d90f09b44c16857252186bf88f102264858931b612b2ce55d0f10d3dc978312724843dd3707324c484849de47c26ce70ef44c30c8f13740c5789190d23e4bc26d03216204899c65a8154af2942bc829131862644088f21e24c6da7a0de30cab1372066587b94e21e1968494b2160d4206428e30d61d4b51092ac48c7b8cb2129284393229c2d449d0914e3dcdb31c0e65a84283dd372d50927a5349489795e40c5fc9e98e14a3dca71861ee8680ec2a8e631c4281cc772d44e56b21632c1dc9b129226a686d43cd3)
(k 9 31 0x30c4ac4991b0399a62e861a061ac3f94e0c6658698420ba3b86d0c32143788113a2dc34c619b613a8288f82d20a40ca394616e1466da4e18634c4e87f26c42c6d84b90e40c2645390324c0d31a44f44c8f2528870a21c49387a216378539021265b85b8da274428a331c23ca193714e32c21cc75340bc639ce14a4249585d44c5842dc778a711e12e29c3d0f2215090948ba438438c349c48c21cc324e51c8592953c2744c91b2529595d07314e34c778c70eea684c8c724646ca18d31260e66587f20612e618949ce4d8664c32045ccb1a265a8878ae8f80f0733bc25d0d0de1dea19864bc9b8551ee5190b2261a4494a5212196a78e710226c718510fe08f1967392b0fe424858e325e1a47786189911e4bca31ee0869ce43cdb12e12e618312824d848d272764bcb99330c603c8f90f2065396a2ac16c30cef24e1c69c87f12e26c48cf70f732c978a78ab39c39c39c950ee438558f718c07a719031ce52852847986a3877a521de32c4d8a3434af0a728e42c3bc791b64bc9b8e71c632c3f8970aa4241ec9b14a2ac93024ccb1b626e4848f1de25ca512521c3b865a1610b14d130971c42128991f38c25c39a4e1b4428898399325a87789ea2655893a8228c2ac6595e19655c6d84c96a53c5194114e39d55052a164d98e3a89d824cc33bc7b8990b726c1bce718e4e446d0d1022363dc504ef49c2bc3bcc344c2bc32cc72944a429495a5e698978c327681825c5a8b722657c2f88f0ee7b8c318e8585b8d310b1849e8972562749385b88128623c6391338c26ca320a0c74944287f1c628c5a93332c57838d272ce52c9e8a51a6618619ce15e31d030ef4a44bca751c1867786191e2dc7b8e70d3186528528e726c39c7707ba1634c5196b2c22163b94f1ce6389794d20a53c2f9271ee1bc658c329c18c3790b12a4ac659610da2143f8e710222651a0620a5349d43c67)))))
(br 161
(br 82
(k 9 25 0x2169092e9e98eb09ae4a4399391062428287ba462468792713b14b2463dc9392f26e65c3dd0f31d1310b14c3dc7f0db4ac434858958c74844f90f24e4a491a9e15f3dd1b09913d29ca7a0616312927cc738c35c8792312644cef1e610225e48c8791b31c998a71ae73835c672ac6189c87783d88b1845390b434434cb06320c898539564841e65ac7319644c3d08b54c2667790b21e8d84593635c302778d74a48181fc6725236c7b86b07f1c4c71571161ec819c62041d4408cb20a0e62e89b1ee484618a70c21de31c19c7f24643c2e83713e38c659160a60424092118629c459061897621e21e48c9589ea2630871b6228ecc89589ba4ac0830aa621e81844c6148431c2123617518410a1209e0ec4192325622643c8b0f6254618db1033cc4352926618e8d8e31e4174298711362ec898ab11e35c13c3f8c23dc6183f8f70a66d86217f51c9e9331c64a49f16111343c798ef27e0bc9795310f53c43d032e61569593723624671899a4a4a43d0350aa22c5d871204d3)
(k 9 30 0x42c6d94713d32cab9330899367b84da1a1cab094f0db49c82863a3643c36d030259361043d91b12636ca792914740c6b93d34c4ccef0184cb20636c27c7b0de2049b2664f46b84d90a738f30d31ee46c8587399643ca293d1ae1ee72a561e640c35d132563bca788f1ee43c9d0750ba32c8992e13b4f4948f32e639c4b91b20653c87873a661ae858f71cc1ee1ee939b610e7787311e212859052060b536d131574f41366390320a738639271ce3bc95a1e10e4b8f310b1de6b932095a4e48cab27651c4c99711e4bc4ed3d2e640c4b90b0db3dc8789b28c212a092325e5f4408275093bc4992126e1041deaba0a5244ad1b0d71cc8186b92f43c2750b10f14f23628d0931c3947b90d0e648c8782090246ccb10b1ca274ab0c710243c819371a624c5592909646c93ae61ae40c728a319650418e6d92713a848ab20a34c425292469e8494d73cc7394e18e3dc4f8869464849e8e50b540c4251b20a42c799c64bc85a4662ca692b24e2169089ca0a1164ad031235f42129092324ea9840cd749458d2910b2748686390929255c8684b2523947310b21e9987b9e646c26c8790d26627c9083d10a46ce70c20930f723c2e93e28c658811b65a87287b93e5383dc7393e718116909091ee18c3990535c9184793e204868e32363cc7b10925228a4f90f2fa4948691b1e6778958e323642cab0ab9b64cc859811a632c798cb9ee40c8d8ef44cbb0d70ef29e54ca088f0a626c8297327a9395727625694851a4632c49ce3071a524f49995624e9f82089b2564ccb98cb1c64fc9496a21e7987993b4943bd2113325c49d1b0b523628e8790539c2a66b94744c32c9197d28e36c4f84846d90d13e63cb191b2763cd4f2ec558e342cc3))
(br 73
(br 107
(k 8 28 0x908a527e424778e720a47c2166995644ca58cb42c288810e241414c5529e132818818de4fc1e5091132ac4f81e4a71cc096538da2747798e13a9980a719ccfa7a2543d27240c9989b0994ac2a91308b36ca58770da2750f07529a7288191f1fc0e209b9325284d0da3c98e274970532dc1cc42c8122622c1e88f30c2dc4fcb092510f4ac1b52930c7284c8c6256778949031de6d8818ee1326384c8392ac9b8899e6518878e724244ca997d2b651c116879252261a47f12947c22c5710f1cc43ca994f2dc6382e90523e0f50915750414c4250f42c7789c94a10b22c999391ce23cab045a2643c1a447a0a4a4528898ba0f43a86728a13a8498611329e3bc8fa129781889d28205ca391f2a64e48488b0c628e1d92f0fe39c4cd7d226514024571572264f4c70c7294558e51bcbb)
(k 9 42 0x4f52310f42c46c8793310622cdb13d29e978298961b6a98104d33bc0ea6d8ee16b43d2b0638f23bc2e92e18e3bc1dc4b9165d94a1b442c9594f1b61c4a52d648c869ab43ca393326e1fc778658a712c12c410cb2560d25387122ca58639762564f4288751b64dc6393e46c1745d89f26e21e3bca51dc2ed1305285331c97077a5631c8d92313e06e4793721644c2085309b94a36ccb1544dc2165d95524634cc7116a98398da84856cef21627a898959765582a8c71562651f02643585331cbe91323e494a991b15622c4194a23e5d92b2661b4b0a0610e1567793a2262ace5027d0921640c8f9950ee46c9594a22c3386d1ca274e30bb07505d0ea394732564849991b0aa4a4a58bb13e8482e90e06731c5da9a1c62984fa3e10e2f84c91e2264b86994e1ec0e68799640cb50879a64ac3b89d1ca0649c94b19640c7191f3cc2d410e12eca85d4248d9c617c3bcbb14e43c798e52dc08f494998a64dc398690de0ea4b8250a39963c8a39e62645388739c3942365a8990bb56c719ce40c5588991b0fe32c1cce701a0d29c83713a494368810e72ec38c991561328198e4cc26443cc70ea1ec4f9330da274479b61ce43cf309921e27c369a618e4244f85d0732eca987710e4cc4794a4d81c68489524623c85877a1e5a8ab2761b66387794e21e2f8bb10932c818d31e60e4a31330790b539c518958db34c11e6d996879050b548443c6d87720629d1b11b56c254b7082aa64a51f10f14736d130349b634cbe8672744144aca316a49428cbaa3e48ca793915736c90837a26778818d313636ca387720a4845b91342c2d4778e738cc3))
(br 51
(br 205
(br 82
(k 7 25 0x1e621c3f9291ae22cd313d2bc02f18c43a1e3dc0e84395e25c4d91e0e65b8819ce47c25d370613bc5fd1b0ef19635c7389b082258978af1ce26c47c3d0fe5583ccaf24226c3f88b49c35c46cc31dc869165048294720642c5593d0730d2278d716e44c978538ea2bc3781dc030550bc3785b2424341890612a3d8459361c42ac7f0e725cbb06907222c108310fe4849b89b27c0de34cb092b11e22c7b862484438658f22543b8818d325c81)
(k 9 25 0x4245797639c4d88b1963bc698778898c79ae408a69ce4fc8788695e34c8d92930c22c9d08121c15e6b92919646c859b323e39c47c6b9611c62bcbb0bb3dc3089d1a6558176378c363ca708b0da51835cd31461d434c97264ca83cd0d0ef44c3bd1b2162063bc4c8d747c4348d9ce2162164f9ee15e0a65d8d313a14e558d706f39c35c8105d1dc2bca34bd7d035cbb26e38c3c94f2044c861136424518af1860e6204a74147195e2ec619212c257c698ef2124a48d90d11f43c30c8121629c3943c88135c43422cc339c4bc5a86f0764349f9371de38c8f9271ce4c8558af12e828618ef1364dc30cf325e34c858e328c0d24141c9861fc7793ab589390f0e327a5149b89713689857a0632c8f90b0719de5fc85a121c60c2479a609b2ecf70879865384245788714e4f8f741434c738f72641d47b8e7206728879290c3434a30ef21e4ea8e12b2ac4ad2f10632c236be9132ec42c7705aafa2749b05d8ab5f49bb8a09d5fccab5a13a4389909b25c44d3d2be0ee4f44c8870bb25cbf8ba12b4bc4f87f0812ec49d090ee7187189d2be1c67b8ef51c2ec3cd271c646c878971ce6183b86d0775f49e94721a38c38c9932a6048589d12a518e509392f0ee3bce32b62266b9211ce4348791f17f0baa395e13d44c938859e621a73879a1e15e7785784d93a6b88594e1de43c868e32c642ca79571ce4848d9861e62ec8da3e15e21a5d91b32c4f48f8e319639c4c9561e646ce55341ec3bc5783521c18c550ba2ec1883b06d20c5387f24e0ba3b89f12a2ac2ec8990205d4dc99414b7))
(br 216
(k 9 27 0x718c712e2942dc9d1761764f8a596a0be6981c6558c747c9b8ef16a53c8683bd1330c73899882a4e47c63a421ce10255a3624e48435d1f42c2745a8a715e47c9e8f343c15e28cc311f2ac870579562168988714629c3912b24239c798c722622677893a360621e45246128c44c8da6e2e61de5a8e706f4148793713231cb68a747c49c14ce70ee28c6b9371de1968791b186e288d9ca5ba9a6ba9a77997196484929792ba1dc4151f2725246994527e29aa78c72123dc5283ba6e1ceb085ac61a9a1332dd6123e684528c71ee87889879a569e82ec909ae23628cf71a631c9f87ba1e44c5cd1f1452b652c9f8a31a653d3d16b24a47c898a316a30c9b99617649d2b42d5f0298be9ee38d1327a31c9b835c5313f2dc63a1639c30c92a3624e0e5050a329c16e4fc531864e8939320f44dc718ef13f4aca787190b0ea22c4c8a716a35d2709f49444d3d08114e1365589916a57c829ee26ea48e712726e3bc738f70ea8d86222614c128990ba0a63889b2947284c87995f2161dcb710b31c31a5ba4a16e5389e8e330c77855a1a52427a4d9ce24e1568d913294494958e318d1ac89a0a394610e32e630cad95f1273dc57cab1a626e56c7b9ae31e0de47a162264349f0ef1ee528b18bb32ca48e5425410b1a8a4ac5cd5b18e4849b885a3e29e26c2dd7346c2dc6ba1e2927983cd0b44c46c8995e1e60a72964e4631763dc5584b0f6b989f14626c578e534c10b43cc494f5153d0af14a2166989b40c4acad8d729e4f4878f315e1bc9290339c0851441c893a262643696e40c144908390d24f85a87b39c7987510221c2bc4395616e7285a93d226264698a310221c5d38d2f)
(br 82
(k 9 26 0x3dc478d32421fc3588310e25c654950a627221c99043a163bc3b84a88739ca392f16e40c798c3020976558798f71d44c84390b25c1cc8f0bb1fc1e643d4f11314c43d2b1de4cc3f829a8e4f4d3184604af13921234c6384203532c558f313230c958970970945d87f1c425614c8b0ba13d35c870c728e1e6878ab2563bc5d9a62dc4f86384597627c7f08b12a05e478d220a938210bb0459769591b11e484299061391a4a089f0ba4dc3580124221c6383a18e22c6b8f32424dc478ee0e620c818e71ae20a5d82125c31c31c531de6647989f1061745d8728791f25e1bca392727240c7992b1de39c9983797628e3f94129e2dc3b83b92e20831c6f2bc2ac658bb1d455022cd3484810658ab2044188f06134c538c307a26423c5d03790b1563083fa0617c478830611cc1e812932174938530ee13c4f9162bc3108593244c1d8cb2561fc3d90315e13c418950f71a64b8e71473bc52c818d320443c739861dc7987990349c79)
(k 9 24 0x4aad657a8231c4b8950ba1a49c87b29e3784fa5238cef0be46c858559ee226878c71ae275090531563cc2ea4a0732ec9096b22c35ce70f20de51c870730770ab5852506f5049994f12e1e481049c4b206558d30f6424858970ba51c611471c62ec9490f23642c5f4c7073204938cb2d427a4e5131de39c7994f0ee38c459050ba51c3c8558c249c4782ea1225c9903f8929272bcab28e5185592710b4bc5184acf72ec204d30d714634d3b26651cb591b0993bc818559e653c4247729c174869250e30de8993d15625c698cb2b62526b88990210e73871a4227e49d0303c9ae1ae4ba160af39d1b040b1e8788696121e1ce43db31c6226ada8e6184dd970f31ae1c66187927a2e8f716344c9084a8798ba28c879291ae8583589527442cc71562ae2262ce858ba52c638e711346c878f70d70bc72a5e1465fc870e32261ae4bd2727251c4c8ca9de296798610a72544b88708712a1842f8bb1e60c6398c312935c8594625e4a4c711f5fc47ccb1ce29e10ea392f2b639c7991b23e49cf75f443c4cd1306338c1cd2112b5fcb093d0d742ca791b0c221e2d48708d9c63b82d4e32641028594e11343c3cd271ce4848d8a310f35c8598610b2d4938f30d214c3f84f12a4f85199913a43c9b91b15e6388d9caa688989d29e15e718c30831cc55835cbb266408998ef25c2ec6b99621e494e71ee05d28c9904ca2642cc7414b7))))
(br 205
(br 40
(br 132
(k 8 24 0x514b19c6574a593f1a60964157d0c328c7291b25e26c34d0f11b1a6b584fa1604738c6987f0e646c9790b2ec0ba518bb35c176258e32ac38c728d74dc2bc35cab32c2bc4f93b2be28c4a8d313a21ca39ee07b27c2e8711065cc478d7021cef0a6254a296727e4bcb9a5635c9e89b28c7287193d1ee49c209761deab85a9966d84f8319c636c5190b2e64dc65a4623e4bc9380da5790613a6b89b17689871a362366592331a12f2ecf72160ab2ec4d87b2be21c4e8c6a0a0b40145d09d084aa89596a0ba4c84e8da32cab9b60af976478ab13a4a82ed3d32a2d49386d27c28ce299520a87846c2d394b7)
(br 144
(k 7 16 0x1de36d6326e1d51318626630d051531ee53c579ae0439aeb093f2368584cd1318f42c959561ee58c4fd0b0db38c778de1c61768593e23673847d630c32bc5591b26628cbf8d340c2dc6b84fa0610e778f729e4942bce70c323c40d610bb42c40c5acaf46c1ca5aa6e24e2dc8f9371bd970b715e1bd2f)
(br 48
(k 8 29 0x15611e898b526c2793712a4ac2587f09b43c2748727e1ee36c8308746c43cef2dc2565b9320da0772dcb093d21c2dc4e93623ca32761c6ab90305d96e2accb08311311e13c4a9761364390d2061fc8285a8ea16e4c8ab1a42751f0ab34c44c5b9ca1322dce7087a6632c4d92720a4dc9794f2764942750b23e3cc3a8f705d8a3504ab1ce394818d31326b84fd4529e58cc584eaa648c21d1f2c221e8d84e8d74ac48c770872d446cd31613bc3bc93a1a20a1de4e9c610e2541d9ce2acc3)
(k 9 28 0x15e23c558f30052dc2dc810c336c7789f0c339c43d4f0d74943f8f71a615e72828c852640d2258730ee3945783a94613a7b86992a1ce43d030db0f4b50c305338c6d8d32aa4dc21a899de1de928478af1a67989f1ce10a7b88108f3943bc6990321627c7b8af0db4dc4e96108993e30ce3042a1a23c4e9365a88f90b20634c578f71ca6bb021ae1c647cc319655c7390d2365ac518479b658423661a9e2d430cef1363dc51d0f05b8db1ca8991b11b42c5186310d2ac4f8939de39c2ae61a3e3dd8125e16a9197618d274368c34141ae49c6d05647c2783b8a318c47cef0b7414878a09ee1562fa5b91e2461c6b590311e51c958ea08530ce70479866d88289e84b0aa4ad131ee4f80da5b8d72fe378e715e27c8190f26c2ec2ac778db19655c738bb1bc8791b1fc58c8d89d20a43c2742b0bb3dc810db13a16e7ba9e0a32dd250b19ae6985189d09d30c6d96a1761b643d5324e5744291f1ca5b8de1dc2148f1a628c2dc4ccab1b435cef06f04f2dcaf07a15e3a86d9ce2d48286b8730a62e84d8898af1bc299451132ac38d1f09b53c47cd70d734c8293e1e647d2504297610a54caf12728c8289ea82156778479ae0d60849d10548c69986d8854c8584fa4e46cb70ea0fe4083fa1e186a38a5ac215ea78618ee2264d93711f39c30cd711334c46c4e8d30aa6d8e508795e1566b9371de20ca31ee0fe226779030ea1b66b90f16a39444caf087a567b8858ba39c2054f05d4a4ab91f1bc1867989f1a63946ba4ac085187f10239c4f8f71561bc5a8d711e16c1e93218842c42c47d49534cab0248c5aca6a8a16e1caa291b65c32a394aa96b1eec09c61ca9d90527a4bdc9))))
(br 113
(k 8 26 0x15324e5ad132361d51328e65c44d373665ac8d87b9b66ac61abe55c1ee579392d6534a58cb2ae46cafa5615e7384f8af4ec39d290af14d44d21084a4ea490511b12744c4c9053cc39d2320642c4cc8994b10527c859031634242bc9d88b0bb414f70f746c27c8490e2a61fc9707b882aae5d9832562ae2787b0f7274184970f749c2bc8765c1ee5d9ce2fa2ec4088527249c5a86113aa48849ca2651f16b1271ce25c5287710e618579961ec9b8810ea1e67b8db1ca34c4d8a31323c812d3311354c6995d0f222655d4b1334a49c9231392468686187b132294698972923083dd532aeb1891a420c22d4908829863b89d88b0c28d85788d82e15e7987b246265270752920ba579467784c84e8c234c8190b0f24848f8e71ee21d2f)
(br 149
(k 8 21 0x14e7796e1b67b8e525e186798429a623630ca30b70ea3cc408aa1e61e66195e0a312e618c208d96a619ce1864f8408af1864d830c9d1ca4245b92122626c459531462bc739ae13a43c9985b91b25284a960fe3dca50c31b69c83b8990f647c29d1b1ce4bc52a067390322625277afabe9ce40c89a660e75ad3d0b51de8f8579e61ce3788993e2069186d92334c3bc7388725e4f44d8d724e408e510f1de0de5792f0fe2d49d09d1292d50b13d14e27a878f323639c5150b11b264b711f26640c8594a1a62126d8f31ce22c4f9ee3985b8e721613a4b91b10f34c79854cb71ce1c4f70af2943dccb0579ee34ca34342043f8b714a34c36dd109626410e6d94640c424e51ce484ab)
(k 9 27 0xa64f4848b721e44c9382bc7996eb9812c5cd8328e32c918db1a613a858a68f91327234c8493f24662c9390b4f42bce70cb43cc30d727c10335cc316e42c35c9f1ce43c4f4a70bc47c991130cfabe1ae4e8814f42088990e534b086b91349444d7d1961ce32d2351434c6186189f35c35cdb057a1e7385799694872a6e0c3153584d70d739c3dccb26e0e710493a4a15b4f46d95326e494f313d48c14e9e8f715e2dc9b97d47c1ae584a726e1fc978af40c0bb13e849414f44ca2639815e9e9ae15e618db2463cc494b719627a8f85d9ce0827b8398c20974f43dcd71a632c2f0859769493729449c35cc18a51a69e8cb1ca28c60caf13d5ac15eb996e21c34c538fe27a32c69a121966d86b896216b0857a6e1968189916139cab0bb08143cef053051a52879131324dc93a1a10e30c5290b2aa1849989926e2dc7b88f1063949792722647d1b0af15b0a53bc0c9210e20e68f89d1020e25588514623cbb0af2dc5a89905a8e565c5290e0f347c93a7a15e8785d8db42c2ad030578e72768f94721a4fc518919de2043bd610af2d44f8539b642cc30c334c514259611a64cc36d0308b1fc7390f1326b8ee1131b65a85a9964a4798811ae1a663ca50b721a54c8493325222c3dc4f0cb27c698428b730c3f9760b52dc73839cf72953f0d704b12e6da6e21e72830d0f02f2dc4c94606236c42d3f1461fc5a93a13a34c819561a612c739470f24845b9032bc9b))))
(br 132
(k 8 19 0xab15338ce35046f15e524ef11331c38ccb0c334c8d90f12f2a67b8718c71ee35d0b10b0de28c990e31ee27c6591f1329183dc7795635c878b51864383689f414176779051464ac4789d10e3dc658d352c5b4b08a09c62a67b8d7084c6871a461ee9786ba1610a5e5455f452d0514543c634952920b438ce52dc1cc23c750872743883198128c21cb51411fc1349912a5241c5050ab146368a58b532c604a48bb3942822ac4a899146c096132a4149ea4e6d8772144786f24e16c28c871ee1cc5a8db02135c0f47131a2c24344d8a316a25475051986368ba8a324e51499095414514634e320a11e6b91b2bc5d)
(br 144
(k 7 29 0xb088f40caf27e4148592f1963bc39c6113644c9b8999ee21c3dc9d1b631a176a79ae15e638999a61862ac6b9462662c258c778d330c898d705a0282ec5786129a3a89d1deb682ac57ac2928ad90b09f2066196a0c748c92891a164bc3d13727a16aa58aea46415c509388faa646c738f726e20a9192f18e4958d0da2d4b705aa264cce5)
(k 9 32 0x2151343d8d21a42c7b91b2dc06839a6614c0e8810f31ae30c4293a4bcaf8618cc9021a4ab02516a6d8214c31c45f5230250d25d41a54d1342dc6d8691022d5250b74142044a8aa1b416836848c6d2bc5d4b513d3dc63840a4a10a6b8551d41868d8d313631c6d8f70d613c51820cb744c4e8d70ea1542114f0af44c2749b09b22660caf90b0812dc878bb1e61ac828108ba34c77a6623e48c2bc6f1b440c7451371429a379ce1052bd2512b1365a82047336c1cc558ea0b526c4e87523c5b444c664db2065d4698af53416905146174368a9b8a1d44cd1f0b7494d70ab10323ca28ef06d44c8690b0e746c3cc5b08543c28c8790d236b18938e726c11e5d90227e6b8204d727435cd330c1bc6b8af1367145d8d320a1542149f09b2d4368fe188274ad98613e5a82d10f10a3a84d8a3154604618a313e2ac578f728a1c4429234ac214e327a438958a309e93628c6b94521a06234d4d04da1abe81bc2144c5f4872148282d0851564a93209f4cc428951331742acd70d208f1d4318571e616c6b8b595609e95e28c752ba6945a99528a34c6b885064c30f618636c870750c30c4ca8d73029282ad950ba4c87a1562dc2bd2325e4948d9413943cc698a3206156638f71de43c46c535132be4bc7790f1ee4f4604634d718e3bc7bb2a18e658be899a9a8f84385a524b709993a2ec6395341411e5b85a90e014a290310a38c7790d1ee34c5d09290e918c68d721e4c81c69390e434918851a60f45d8e527a43c81b8a17673828c3190f18e5b8cb2061fc73831c4b2d4698958f309e18cbb26c0ba26c871ae3a882835c9d27e30e8d90d0bb39c5350f0e748d8d0a323e134939230ba2d47387721c634d31273bc21c6b88f0f423c5d91f2462ac7530c61)))))))))
(br 97
(br 113
(br 99
(k 8 28 0x52c3a9211de48cc0891a8ec683905b68451cbb44ca48a392327e2b4a98a3a429d84fd474343bc6d905242524a697521a226d593527410651c7785b116898670961cc8695e15344c51cbb26a41451caf0b51f4ca9495e44e45bc91a8e29ca69674f4b182bc10acaae611c4b92344c8696327c27aa394942c51c9eabe2a642c9f93d4b442d43123286948849472422ec9493d2963bce70a0a7e26a5696346c51d4f1051570d616685ae22e256842c56ae22d85bd714ec7253910527ab18859236cc5c45693516a2148b08b123424899760b789e29882aae23c5acbb16b4ed871712aa2de5d94f276a982c63a8ee2b51b47c2ea8493d32a0db2d45294b116214e716f44c8f85aa1610e1e44b92d10a4848f8d2a1610eca8b7a262987d10916a418418299575bd350ad26a44d1b13951527)
(br 133
(k 5 16 0x2924e96e59c8d8ab15a3cc52a4e44c8288fa9628e3b825c9d4fc4f88b)
(k 9 28 0x48caf819d58c6914e50ca6a3616a1d4bb14a3544b94516f4acdb29615a4788488b51c9093d12b0d795ec08a38b72b4ab85787548c5585a8752ec61c9729606f2bc158ab0f66dc4595715a23cbc8bb336afa261134ad3f05789e91659d130bb25c4d8c69564a4a596314eb988998312e5249694f2be53444cb74e405d4d4528d513a899e604d4243685b2c61e41c92927a2943a9350b70a68288507920a4888985b4fc27a8487a24e8d88d90e12e2785d9161052ed8714f0971a4b788725a51c9c95d02993f415872425cc55c9fa2620a25d5315727e2d89f9712aa54c9c85b28e9d89490522c0eeb79760751a44b9134cc1764b89fafa2dc5a92d14a20a9489e9aa138b888509e22c13c2710eb183b92946c1a45da4e4d4af05f50526a5749c8a503944c1e89127a21caf13a52c409568f8275271e6a39672aa57c9d8a513e2dd13065d9512689aae13a8696313b4fca984d52724657ca99090de22c53b5618d2bc870af246434939b624e21d4b0a51274348f8e604e833b4e8995e52c2587224e32e898ee15e51cca9432924b49f86da4e47c274f311352c399635e42d42751318436d2909d0755bcb195b28a1bc2bd3f32610a3cc4192954c1dd390b7184a5a0a1214cc51c1bc8fa4e57c99a260511bcdb1132429d84158d55c5f5431532be53cb38a728e19ca18db26649d630db4b4a488289d52c52cbe815a5a86884a525d9de23e2de19caf94f28655c45a0a1e49f88f83495e8d82bd1b36c438578a6a369589191b1054cda101da3e4b8ba92126a938415094a451c9d87711b4fcca9352ce534a9857a4627eb887911b61c1e83a91e15ed094f1de2f28f857a5628e2b52904d09c26d5b2d40ea9386da463cc6351b1274a4a288527e8685a8ef27e47cc38bc98d4841763088f2949a8ab18d414a288752c09c8a28f92928a8493f1e64d4498794f4e7)))
(br 93
(br 119
(k 8 28 0x21a14149c4986390d44c75392684204ab07216c12b1ac6a7657c459353425ac56d5307536c1c8af113494b18b0af234c21a23c752925f4a982528a292308e70e6998f329e4b4771611611cc639a1156268c69090bc4341795f26a5e44794518e8783083792553d291631331dd05090a664e81a6a389dade49cc3a2628ea59491e65145250525a4a428aa3a1e35c7394f26c41445848a128f84e89aa1e20a5d49d8baa6a424968e747c43d4d09489f43d4511f2ac274a98af9575351312929a4ec3194325a47c4a47151c5bc849570ce50c6d8ab2c2514c1ac608293a2d49c9555f4b093b2864247394f4852b)
(br 115
(k 7 20 0x35d4f13612a8688694543cbc849a5250c40c670828de1ae87ade2c629e9194e136638ab1292b643d1b0bc8a65194b5ac5aa362047715d5cc8782ad094149c82887722c9186451b31c52c95a5221220a4587b21e9e89195a53d1f0bf94e0a2a56399062acaf)
(br 107
(k 8 20 0x5bc8f08291e11e2e847a8e28e27a2618e1f8c883619115f34d131b6414848be09d2be51c6f11c2e68185d2125f4274472562b51f047a8a4148f8a50c613a9d95f4e434c58c8fae6a786d88f2761b663a5a2664d48990528250cb088197b56c4d94521251d250209391bc198b78be23c4a9561cc534378631452de4083093d4ec23d050ea61c4144156f42423c3f1214b40a6478be14b13c9e97f2be26c4285f24a44c5bd052745bc49c8f31c4844a93d0ba1cd1f1912ad0b09323e4146993d11620a4788f95a26ca18674a41264ec9d0e61c4a68a185129a295992664e9a11b62945b89b29e4d44f52709e93a6045293920ab0ade28613a93a1605693a22ca2a262f62989b23c26c4f513424134a6a5a29e4ec9698e2ea2c24e4b7a5655c9d885a5a136458d35ac5bc4a90b26620c4294b1022b42e8732724245b8a50c744c45a3e0c222c8489514a34c254814a50f)
(k 9 31 0x27a2bd6f2924ec9694f0a3059ca698e9694e014c9d5bca753c47c6393e14747ca29532ce48c5847558c2c253b0602994e4ea0a14e242478972bc23e53b361732743d8ad2aa29a9e87736266c4b89f44c28e6391f12e1ecc387713eab93b05389f47c6395727642c5688f2ac47c8b40c9485352725a2b45f5712ae554a094b24660c9d95f2524cd1b0a7a164cc3582fa0ec772bc4e87b12d29c948a347c15e8f9531029e84151f0be56c4b54f55c5685712e434b09473cc15b12153d0315e08153caf8ab0e61dc2f89f09e1ac4b93b14c9490921a46ca7099a4e898ad1163386390611f2de819052f64e4af86709d11f46ca395e20c398b7a462c24f95328a4248686da2624e434b7a164a52b15b29e4d819c4e9e619746c47c99a2648c8589f28a5844d833a9e4f59b28e1e696895ade434639292dc56c14d23c3798e16c9194b30611d4715a26c1f85f1064cc9492b23649856d2750c69811eb78d30821ec95a262564f8af11657cb396f24632ea395529655c9d8d88ae28e2f84093e22d1314441812eaba262b45b88b24c5152d09382ba5a4788b12e2bcaf86f2d655c23cb72762dec58c6ac228e6989e8be52d4f09393d23d0b0a2a5a27a69834d6f0eca70b71b655c7312b0db53c9a8a70a686853a3612336c848b72be46ca583593528a2949390910a22c2090b2965ac53a8e638a786da56948a786991e4d89589ca262d44b87321a2dc9484321246ca312d27a144899473cc5cc4d53d2fe48c959452661e65149186f29c51d2715a46c5190b18ea184aca3a0628e8594b16e4245791b47d0f))))
(br 133
(br 101
(k 6 26 0xb0ac251429831a5a2444b4d513d4fc5854729cb784b82f23c868b52362945988315628e12e539872de2cc8d9261464d89490e5cca78ad11f2dc4f8d7)
(k 9 32 0x40d2b0e617c23e37946554af8398299471d43393b23658447d2727e6389392b0fc4589b09b2d405309d25a5194e47d030a72944585390e5bc28cad13618e598bfa9e18e5a9291aa0fc8da1e12e0e61ad0f14e5b847c8798e206959612e653c3389b15a2dc9314f16e29c558671224f49f11b13a419430a1b02898878439473165142d54f2fa25a4f8538ce29e9f88b23614eb0a0621e4d8a78ee20c43c51cc724e19cb092928226c2755b2b45c54315618e5b91323c1464b5272924ccae8af8a62563395b22650cb9829a9e52c47c93ac624e3b89390f46c4d8b315a08f25a4e90f2dc14e8792d13aa3840c9d2b64b4959132862446aa7e24e5584e9162948689f3cc1931e6b388b18128cb791b11e31c5ccb716a36c2548196b2362d45b8db2dea7a1e2562dcad926484a591312e1dcd309d98e0ce31d4b28a4b4928db24214a89863ab659c5ac5ba5629647863a862debd82dc598d507323c31cab27429c9909d04a568a512b2540fc4787a21e13a4784ea3e30a4e0c75ccbe92d1cc4a9212929389b10e17ca588f22629a52d1f07369c1ccb712b50c2dc612762948502dd272063788f14e2acc892515a998599430828e636c4380e8870d26a93a23c928950ee2944289b25c4d4948db2962948f83614e126638b723ea38484af88f2748b09ea1e2ce3992134c4f45d14524e4cc3b84996e0f434c6109d21c0745b92a13ab195d09b15a24cc38773562cc8f89752c14c6d90f2c659c9995527640c499432ba538569165e41a6b991f1162b49a97b31e4ec999792aa5753d08f2762546a8b70d316ea691f0ee1849e9792ba5552107929427466d270ae5844c85d1aa4cca18b5a1e1664b8c68ea31e9088f2f21aa9e88b14a42a9e10e5cca18ad14a34c2b4791364ac4593329e25c3b93e0532746d87515a5bc13cb308b2ac4285d13e2944b877244d7))
(br 83
(br 158
(k 8 34 0x9f1329189198e4ec6b9431562de958d525225c9f8cb1a61050751ec1ec9528a354639392742d82753b21419c910c60ce2085d12660c751bd4d49f92d08124c4789910a14d4acd528a05e6381b0d716c9c86f28c14695b160f22149389725257c3392d2f615859d352065749c93f26660cd992929e69857cd312e0bca513b1032752313b1234acaf12b12934c5189612314d40d2b28a31c6b103286a38579432725844a46a8ce62c4b89f20612c488d3146798408af9aa4ec529471293cc9694524623ccb43c2be34c9685b0d651c918f343c3d96e11e49cdb06590247c819ce13948ca289f12e18c5b93f25239c488d51563b84ad2912e2bc638cb31e514a39051ce1ce8fa12033a4ea394d26628e9d893a462dcaa8819ce18e4f86395657c9f831d0347c40d8b28635521)
(k 9 36 0x435273bc1e6a78772d64ecae95e55c9c8ab19614c6b92b04ea8e4ec92a1225a9f8971a65cc21c5cd6b1291469d8b39054ac65812ec1a5629a2b8a524e584d743c48cb392740c3cc87a360b0887ac61b4bc94d4a4b5903129184129464ac829ce25235c8490d1b6414414ef29e46cc716f25a264b195734220c9f9552be43d2b2e64945292328e4ec4acd512225c49aea424948d70f31ae10a3545b98b1e61aabe89fa5227c5311e2065592321224d050c1a3658c3d973206276828822523b8555053bc46ccb1030949de5345349384ea9287a56256aa9470ba4e4b39231e6075252a6a3620a6588f28c40cc71ce8f831c93a0618e9195f27632c698b709da066b94327e0ee778ab1aa2e68282eab0a8e3cc6d95f20a354529231a6958519ce0754ad1b48424210f274bea0a55ca197f12e0ac2593f16e34c43d291e6a796b0d62ac50ca302750518d43c4fa9a4fc20547392684948d32ce5052b077a0a9280d5414818ab5352b47c1cc28d031dc4844152712943c8fa120773bc21eb39a64fc55a1a10343ccb0535832ce51d2b2b650479820a762acd713f25624e8490d11e6d853cf334a64cae96f2fe4ec9192932e584179571964fc584d346c4a42bc8788319650c95a3647c8290328a53c5588f39d33))
(br 78
(br 153
(k 8 25 0x3792315644ca3a4e25cab8b72124fc6a82bcf31564ec9191317c418931024344d82dc6b21a494178a328626c919b634c24e5789b25a0dc2d49716647ca18519e628e56840c8f28a3393d11e6d90529651c3396b2264e4938b514d63c5189329226c428ad23e5b836cb710220ca196734a26c5a9a6878969272925fcb792120655c55cb317d47c11e0e991504a98ad28e15a27a87a760ad40d4f1454a42b4ab14514d43d091132a6928939363ccd71572a612e6da361b64145b843c672761d4798a99472449b1a616e4eca4b0647c43c938b527252c9f9433566744d9493165149492d2a651d2b10f25684851c57b026aca593b11e59c8fa2616e51c8492529e4ec6d9ae1361ec578b72cc60460d2b1e653c58d230d743d610b755cef)
(k 9 30 0x3bca2895a46091a8a63436c91966246cca9e16e6b852cd728c35d090254612d66b86b96e28a848830a33bc3bc6b15e15e4286d9a66652b43c928598b718e8d88d90f2b411e918b7a4e24eca8ab34a414bf88325657c6993928a25cab9431aa4fc5b90903798e6d43186d86ba0621c5ba4e34c7985792e18e2393b13b28aa3893a468992909596e2cc204950f22564393912726ca78afa860ad35d1314331c3592328e22669863a5a18e1ae56a760ae34c6386b28e1aed090a13926a6b87337249c968932261aca3923019102699461aa79829a959ae23c3597112621c5bd272761264ec4729e16e3552911331c9694728a48c67055d5f10642496b0662c4d86d0ae51c24c4a9b631c9706da262cc48c8512e4e4af0585052da59c3c88704a51c9c95a2262cc9d9471d44a8f32e215c5182ba9a62c4289713f2565794540d0f4f42bc35d2727e4d449d571265bd2b049cef534b8aa616e1e6578930c2cb9494143ccad12753c0c62cc41963354d887d16e2b44996f11e53d7328e15e9d88125a0afa566a9490ef5bc2de6ba7651c2cc9da9e13d5bcad16f44d0f040a5644c9297d28e3bd4b09321e51c9a8812264589e92e10f2266b85331c1ec53d2b10216cab89311652c52c298a6a563cc15c96a9e1b45cd5306f2b428c8718e6b89aa8e1264789592e16b5bca5a1e0de55a0610f2f2534a49ae84829e4b49095e7984712652c898a316e24a56a3621e13b355b52069c8379352e61ec8d89725257c9d88316e2068796a28e20643881a1e4e48491348d1f))
(k 9 33 0x256534438c71165ec658ad14a20c52cb516651c4d92311e53c4f94324a0a352c6b863a0621eb98a59aa1ce3b89490927e4b4aa9752fa27c6a8e74ad1f05aa1e40c638d5286bc89588328e54c9294343427c40cc74840ad47c338730f2584459ce1366592b16e20c5994f46c0a3584a4935236514358832e6204ab8e710e53d0f11b2d4a389b11e2cc5689f0ee6d82d49c8d50e68f8c728e36c86ab61aa2568d92208135c6588f23689843d2b2c222c2b9432764844790d27255c4d8c72265e44894f3bc43c958d716e48c779a610f09a20c339392e6a595725a26cad92b29e4849d8a528644c4f85b9a605d43c4186713e55c6394f09aa6863a0636c22cb311f2b448a7a18e47c1ce47d2946c9d89f20626a21e6393f0a6514b084d0de27c9294f35c5288d89f1dca184f93b196898d325c16e2d4908831224ec4084d3bc3a858451a1e7384ace746cab839cdb0ee2cc8992e0e7296a98d547c46c8f11f1165689b0e727e9e85b8ef34c3bc3a93e14647ca9a0615d5349c9410a34249692127654ca387710f40c45869a4a2524e49710324440ce72ae1ce8f94f1362b4598a535d33))))))
(br 101
(br 148
(br 132
(k 8 30 0x871464f482853c9523e16e39976574e70bb31c48cae97b2a655cb38b310e1f4a193f18ea28ab11f29438c87a360638a32ae8792629cdb091976bf85695e23e95829653caf96b2ec57a1e4aca98a310e36c4f8ab35c6345d8c715e4ccb189f49429c9189328635c8d9252a621c5594b34c2ec43cc716e35c9194116a534a997d0bb53c438ab13d47c92863a0a20a9b8a342c5fc5d9a658c4dade29c294b333650c3f89308520c50d5f08521c3e88b0a531c29e5b81eac25a85f4b518e6d82559520a2885d85ba560a61885b9573568788b16a2e84b8c716a3a84ad532bc2ec9e8af16a9d831d0f1632ec9993710e738caa4a0b543c578bb28c2bc639560aa2aca196d1ce2da5a92509728cad06dada494af95d11642c6997d15a07a578bb35cf7)
(br 48
(k 8 29 0xd70bb31c3c8952661f4418b742c9f9ee4f4a393312e36c4a8850fe2ec53c8f0a5234419ab0b50b53dc3f87b2664149e88d1764da1e12620c4287f12e2dcb30539264585d9e627614a2769e93f42c419432565aca99471e62d4a589b12a698b18879a69187b8c716a438859c6031cf72ec4b8b70a638c4794a48c6993f1b621d1b0db0a51767b8e32164fc4a8f343414a16ab192343c7194d236176928830a53cd1f0850f72dc5994b0c736c8288b2464348d8b509e94aa38830fa21c958f31c6534d510d21e53c7188327a5148283dc9b21a5d93307255c428498f625c9f84f0b222c4a91f11a21c538b339c1067b93f23e1f46d8e31ce46c799561ae2eca3)
(k 9 25 0x5da1e1e63dc3dc851c631caf10f26c1aa57a1a13d2bd6f0ab39c2ed0b08527a6986a8ab28c3dc4984f14a2ba6d8812d414e858db20a494d714f08b43c2b845a461168691b216116498498f735c54c3d0d521c11a27cbb07a50d252ce15e6d89288b28c22c2948507a2042353309628c6b0f71362bc428ea07b3dc4394712e3cc408e71c64ac068690e635c6d857946538858f724a48c3dd5306a1ac8f85794652c438812d42ae7995d26646c3e8ab08d0731d51b4dd5d2fa5349284b214b78cd9765781a87a16e2ac6b11b42c0ea579b61c61564acb30bb16c16d7907a21e9b8db216b38919460f729cd313721e5a831d0511ea58e707f16a174458e313e1d42d43509634ca98a30b89ee2d4bb1232ac9b10f16e2ec79837a1650452d2510b36c1027b8a329cd70c44ab021b62469e94b03536d0f28e414a18832a6216568e324a638638f724a4cc3f8972cc798879252bc2d41d4af18e3cd0d06d94a15f54c929ee0d44d9231c68d8654e327c18e5a90d39c54cb78f316614c7183e90f1ac9283514e0d24d8a99261fc6b96e14e16e42d3d1c648c4b8b335621c8692516a52c4d8af2a650c8d9a61b63567193310b43c798e707f35c31d531a62164b9431264f44b0f721638c4286f16a1f436c9b28c79)))
(br 158
(k 9 26 0x3dd0b0f716e42ca9a661aa64c5da822de47c2a67ba825582ed1317b1666dca98db3dc44d0b26a59c36d47272b0945033a66504e3071a3e53d6b0cc95714f3dc15e6aa1e52cc196d47c5190b28a4e50509da1e38c2cd4f15e96836c2ed0b2829996f1c63dc4cd53276514b593528e95842d0f1e62ac438d31c691854d334fc2ae42c5da265149093927e43c8f92d31c2a68f96127e2266b8c728a13e3cd0f28e50451d230f736c47d4f0811763f88f1462bc58d2d0499ae5985749993f2c627c9195e6a9160ae90223d0f18e48438c878c710e8f9ce2162ec2ecc711e2bc23e5787314626cb395d2a62949f94138c294611568185d9472460fc9d94a24c398a2a0a1b4c71562dc438911ca28c578579b63ccab857d2127653c5791f3dc31d3f02766989f98b42c42c6b31c42cf712e4cc728bb0e6528b713e21648c9d8a326a9589ca9a25a478910a508f4ecaf0af0ba1ac7b82d07615c398791263944f88f1762dcf343c48ce30b18b343ce729c2be638bb2de2ccab8af05d8c714e584a289314a828f72dc6d85b85bade23e498e516f23e638498e520a289430e3216968d31b61951a6aa96318e2b42b4a51ca908958b71c635cbb1791ae5153354c57cab8ad18e29cb792d2cea0842d1f1c6a6814e5588990b6dc47d2b12a414439ee9d8294568af1662ac53a3e42cb094528234c6d93f27c31cb78b32a62dcab88fa662bca1871a7e5046994525a36c484f753c2045996f15a1fc6b9c53665348f8af08f2dc6d89f98e2769694543c0e620463c528a69265d86b95623c24cb698e0e31ed6b47c8788fa7e08c5396128a50cab94139d09)
(br 58
(br 198
(k 9 25 0x5a9ee1ae4ad0f0c09093dc479562568f838d1f2461c68d92b21e51ce71133cc0d47285310625c85863aa623c54ce30c72aca50e346c899ee2367390509d94a5388d0b7a2623cab20635c3dc6da4a1ce31d6b1e60a33dd0b10b13931d2307194a35d4758409e09e8498e1469293306725c499410e72d4ad0b50e31ee6d8c71561413dc409ca4d8878829ce25439d1b0353dc20c39a3e1051ee1748190252c4a9390c2a987b0c71fc5181ee4094a44cd711a23cbb0a398e21246cf707ba2646c4a94d20a40c9f96b246558f321e1e45d8538ce5781bc7298e4acbf9251ce35c394a723e0ce1a842a160f43c93912e4f89109721e28ca98ad27e5048288715e2de4b49f8bb31c31d0310f176a38a391b4944dcf31ae0e33948795327e5fc519251ae3cc35d3344c2d443c9294a53c4a88d1e611a4f8639ae1665189142c48c39d332ac16f54cab13e6a49c94d0af48c5d871a5651c59d4f14e1225aa3e08f2164b453d1b27ea997528e49429cbb0e511a4cca793f25651ce71574142ac73a3e20a9c90f3dd990b518e3dc5d87b896a1e14a14a17a3e1b68189102f46c2d50b0e72ed4f2260e72ec998a326c2d4294f710939c8f0811367985d88498e4f863887a4644c4f8f723e46c4695e18e42c504799472724fcf72124b44cc7b8f329648c8587f44c2266d9231e62bc5da1e2a68f8821ee226b090526e534798b0a6636cb592d20627c738a724647cab0e71b6366a688127227c47cbb2a63cc4ec6d8f30f33dd132065ac36c99a8e1ce394ab0b54b42bc2bc9c98e52c5d8ab2369184fa1671b6a0af38c2bcbb0bb46c2bd330f742c2bd370f75fc28e3dd6f0e76542bccaa6e2981fc6d9232d65d4308a72c24ed952c655ca593928e9588d8929473dd3f0ab14139c9b8960f32946da1e27d0d)
(k 9 29 0x29a3e48c47cc71462d443cdb2120a67381ce998a68d899a4a18e28d0b1332ac35c5787398e2d4ad0ad2e653c4789f0a546cbb0ab16a2ec9b0d713f42c8fa2610527c25ca38b515e8f893236236738a3113122438638b536c46d2d0db40c2bcab1133cc31d0b0a326e538279aa7189f9564e42995f26636c598a73dcbc82f2b61ee82889a1623c4f92309313b3dc478a743c2ac929e60810a6529760d7495030209561ee6d88d21248c9f90b0f72ec81a3624646c63887133294534bb28e3cc829ce276494a983550f4cc8488f89339cb0896a6e23e9189291f40c2cc54d1f3cc0de4ed5327e4dcbc94d24631c8fa361ee8585288105324c4789f2ed4f0a523639c858d52a618e5d8739021b44f8728912ac43d3314635c36c879330da27caf26c58c6382946f0da4fc468632bc3dcdb20a4cc36c7b0898e51b67b9560852bcca94b21a25c3c93e21a47d2d09d9ee8d84e51f23673873846d3b3dc4f9471564145194e14125a579e623e39ca78a32121ec969762a651d0309f42ce36d495879863a1e11e18e73a4621e9684151f49431c8712343429d1b0ab1ae4ac4251f28c39c9b11f11f2ec3e8b5136898879131e62bc6392336c44c9d91b17629c598791e606b8de558a615617829a124144791f0ab24a5684991a43c43c8f9ce0610af2d45997f266102878822365041d14e4349282f20a4244783523e5282bd5d109494479b628e2b4538b310e6a48f93b1022948d9414b4102898c71b627696839cb515a4cc57a3641439d0926c1e654caf13b43c3551f15a5c423e3946baa639cb090f20a5d53328e44d2b3dc51c5d85aa3e8189b85a8c73dc8292b11f1b61e48495e0fe3d8579e651c47d230b539c81847caf1ce4ad1b0379ee4ac558519ce538178c715e29c8f11323e51c9191b12e1ee1b66395e438848a50caa1263933156234a095a26631c9690d2064d4a394114e39c9f0a3a3e39c5397311e28cbb38da1))
(br 48
(br 208
(k 8 27 0x8f17339c37826c5b8bb16613c2d5715bc438831e64141f84d8be5fc3f9532be7b84d9ae1ee1374ec9b216226829450973547988b0fe20a538799232cd0f1662dcf71564e4bf8d50fa2346987b9ce36c2ec9b106216799030a616e424828b32168782ed0948c16e5d9ae1760765b8db11a47826cf70e242c58cbb1662ac31c598ab2464dc31d0b2663cc4b88f1bc082899ae49831c2fa4a5bc8187b8ab2460bc5b88d0fa28c43a363544794e13635c5b8929e640c5fc530d72ec8791b24639c178a707d4247f5848f85b8db2462cc9d8ab9564348d85d9ce504a383990f15644c54d1f3dd2b01f85da261a44d90b2dc2dc9311629c13c63a761ce798a30f711e4dc799b605b94a7290b1a63cc488a31ce22c2e90e16e6a81fcd32ace3)
(k 9 29 0x999371373cc818e70999ce8d84ed1b2164ac6b9131e68785b90b0c72ec8f072a6e20c738f31767186b8e32ac2dc639391064cc518510d32066b94d2364245d8718499764cca38ab1ae738f30a30e3176528f31b621c55a0a27e51c5d8912563cc8fa26137216638799ce35c99936be81ca5b88996a9988d9761ce8f85b89b11640c528db23c43c828d722640c6d85110e6385b844ca516e728672664e44189c9ce14a8488d922272244a708d98e47c2e89111628c7390e20a7990338c29c7191f2adb50399ce4dc2eca71c621c4793f15642d0d1232161aa8d885a3e14a5d94d1e624273891a9616e485050638591ca5b8db1ce20a998831e61e6528911ae21621e7b96611a1227ba3621e3cc5b97647c42446cf709543ca388fa062428594b20aa78a61ae3949991f2ac2dc36c43d473dc558d312235c5181b50b2365d8319e611b3dc8792339c43c8b26c1b44b8fa1fc9083916a40c8985b9ee7288b21639c5f4898db2c63d94d1261742ec830bb1445185b94d1461fc8991f2341364990919c6a87b94e1aa39c7289714a4887b8e73cc2949198d2a64842b89b1b640c8990b1aa20c7989111628c7390e113394ab38d79))
(br 81
(k 5 10 0x2acad1c621c538e71761564995638c8190f23e48c858b32e62ed13)
(br 188
(k 9 22 0x21e35c7382bd1b266568f30a6a9e96856a4615e9286ba0605a9eea7a161f44140bc828bb1ee3954f4248987986aa1e27c234b715639c484a79ae11a2dd470f725c1561fc5b9ee2d49292320639d530898693dce50f70db2bc9689f15625cad073a36354559262365d820d6110a48c43827aa612c4154f1ca2b4a38af02d55c5398e2987b8849372dc4882b95a1132dc730b748c818f30f739c3dd1b08d1743dc16a498aa6a8999371ae43c8195e0de2bcab0c712c46c99aa61ca4cc488af1e643c6b8ad13e2ec7f26c25c578bb16e8d93f21e7b89f10f1ee96887a463cc53d0b0db28e42c5d8b729c4847b94a25a81848448c8795e2ed4f2826382992118e414719ce24242c0f8908e50bc1bd5311a504d70ab1762bca9903090a6671a2627e2dc738e51222e644c828a53dc0fe2ec5314e6b88f494390999ca4d443856a0a22c3e8459ae2162a6829031671ee2a68289a23c134a715322c27c5b8d731c26a90976a786b8af15692831d4f1aa1aea6b0216e5a8539211c652846c532544150914d44d1f)
(k 9 22 0x25cf728227ca68639c651c9990b07929a23434c852dc494a70851ee5d88991f1ae5d4499090fa43c2086b1ee2dc511331c60e7234bb1ee9d829c8524a22c6989f3cc22628e0fa8993e56c84933282aa9250d63dc4944b08524aa983dd553cc9d8a72bc1c64ec91909154858a707a244a68510ba6d81a50914d36c28251cf721c428a68db2bc5fc23c872441747b90311e29ca394d1bc0c6a98e321a3d83489112c10e569391224cc478bb14d43c8f88f88f1ec2e9ab44c39c54c3c91b09643c6915317454d4d5c443c7ba765a85b9472765ac848a72821a43c9c623caf1ae2121ae928a731c4ac6b9ce08f12c970b73dc26d5303c95e66c568c736c31c478e309e5044390914e25c2e926828799372164cc5389f08535c738910e347c1557515a55839c6f10f0f31bc5bd053dc66438c6f16e8f8ae84fa660de8f8429c6604928590f21b8cc9611f41ae4687d24c39c3c8e31b64b41087d1660fa49916206414a70e723e488898468320a856a121225a82a8af1ae43c81913212604488a696a1f46908d90f2264148d000825234532ea09112544c8190f0d60948291a0841c9750c49088f94e08d44d610b71e4848b56d4e5)))))))
(br 99
(br 148
(br 132
(k 7 24 0xbf91b25e4fd7329e878db5744388313e14aa38418514552ec4fafa6042754d09b5b404a7bac2163514e310b21e4ec264db1c65048d89727e55cb504993b294a085997638cb095723e5b4a68e74f41c62ec9e90f3dcad1ae2a651c2ed3b1ce3bcc88db23650d2502a8e3176a28af28e35ca18ad28c56cab9372163bc53c5d92347ca08ada5e2169f8971234ed050db1c628c6b90f0d742d27)
(k 9 32 0x21e6d89f1ce12336c8691b3dc8f864d0531a2ec4992738ca18a388d9762da8789f26c43cd31ae0a710a3dd4516f49c9fa160a51aa50c938e723e2cc7189390e1d44e8811a65a96b10b49457845a3614338c8f9372de3bc7388755c06919c459471ce34c4e8b711e47c408092d49314b0ef24cd708b28c2ec9296f41416129e529ee27c938d706d36c49c8f923236298579c611a5194e14a0f44288796a1ae538bb10538c868a315e49422c929de2de698718d747c24682aae1c673887a360b349451d4529e09e8788dada16e698a796a286514a711b26eab8a7a3e1ae2fe8d8a638c42d0d1631ae46c8795e7b87b91b09b43c828a71ac316042d44bd5d2d65fc6b94e2d4a594f24623d0f2a651c7188315a0d75154309f853a1e1fc8f88f13e38c4387d2968590d0f421e59a3615a5b94d14627a43ca386d23613e3988310b2b43a8d726c19c8d869a1e5788d8d32ae47ca18e30e635cef0af0fa7383e90f13e9382789913a51c275270a61c45185b9061641e8a711e1d4568d723624cdb0b712627c6b9431662b49709b06d8ee5a92520a216568b31a654c42cd727a28c34ca70db49c1326ba3e55c5788f9de24e73ade3c85d81663bda12be5285916e14342d6f0a51cc2ed053dc9f8d51321f4438779061366d9371a629e1b4498859322144687ba8a4143a88b02cd4542ca585727e56ca794715b4ec166a2a3629e6d86d8a623c29e7b96e5aca50db0db16d3dc8287526c53a9209b3dcef0b3274294bb43c2be4ecbb1b6ab813a6da1e9382ac8594a48c298a31068f839813d2961fc4794aca8b1b4a26aa986d2be5250b3dc3dcd520a1ee2646a9972b654d4528e14e4f543068ca720a28c9d89b3dcdb27e1614dccba4a26ede853a4e55c1cd1f10f53c779ae10d3dc24cbb20a4f40691f07243c2795739c09e2ec9b14a126a390b38c61))
(br 158
(k 9 34 0x21e166123276b992d13685979294f715627429cbb0a7484294e30e321e4e4598de0995e50509b53c43d1f2ae49c2642ec51c9795723e27c2994e1328587310e2b43583395623c6d8e329442c9b13a81824e47ca70db2647293f1365288b13a14e71ad60a717342c4b96f27253a5e4fc0bd2d0fe36c3886b136528b729a2ac438e509a15429d211061b4ab89d1c66981263c853a0a4844bc8f9270a70c4a51b68594f10e4e44f95709324e47ca989d40c13b4bcb793926a55c9f94f20a47ca73dc36c8313628c0ce8584591e5d843d4f13247cad10b2424e4a196b24e5589d94527254ca593f30e27ca396b29e55c9690334cd705da1e47c909ce1ee0b61bca712338c43c818e336c29d2110f22caf08594f2b614f5bd472964ec2cce725a50c4bce348c7b8e51aa35c82a8221e07b89e4c94747c6d9410ab40c5bce3023018a063dd412ec5b83dca088f96e5e422c8f0be5bc1327b92135c63176b98069ca1aa2ac5b90309947c6d86b16f1bc49c9d2761e4908e52bc5045b8ab39e34c7b9430ce355571c70d71324985d9b63949a91f2d635447d390f248450527286166b784ca8e43d4d44c1b6878af05d94a538ab1665b4c192713a4148f9412ae39c7289384595327651c5292d2168f834a8656ce310f14724e859ae13e5bc968971064e44d87f1ae394a994d1562bcab8e334c4bca194f28e2dc73a8a25e1aea98a50ab24e275730bb36c2dd4714761c28e49a1609d36caf0af43c24d411414ec51c5bd532767b8a294734c4ed4344d09)
(br 78
(k 9 30 0x3e8f744ca793710e5249685da3616425e7b91b42448c21d1325e7785348492f38ce52dc42427a3e28e9d8718a0a36234a990928644caf82eca99132dd4711652c2461f49f94930e1bc4395f26e5b90956c9d8460bb0e31de20a9190d13f46c969361dea48590e357cb715a29243884a3e22daf0bb1c657c9d85910e12c8f8b30ea2b50b04d88da265b85b9de20c5984248996e9788497617638c530a59c64b4bf9ab2f65ac9f953286a7848c8995f26e4b4b715a4355b2761095b51f0ad42c45b060e423e718d50962b42f93b10622ca78b355c13520a2cc7789b48c8d96d123504859ee2ecab0bb2124bc2dc8727616a858ad1160e50f0f734c26c519410962343792525a1d44193b1aa1132ac8494729e164718b525a354f715a2828d90f16634caf08721a4142ed1328643c6a90b49c4bc47c59c929ee8994304395647c5cd2f11657c4b87f11e8585591a24a35485ad626c6990f28e53cd70ab10b35ca78e329c29d0313b0ad09340c7b8371254248792d35c3dc8708b26c35c4d95615a1763895728e50c928871365ad130a790e424e31050aa49421d1b1ee43c5d9132dc38c4b88b0e25aca092509643481913216212878831f412d654872be4ec8494d0b238c9c87f14d3945d88b1061d44996a1ae6a8348d50a653809e829452b61fc4d92f24eb796b14623c8684fce516a8492514e4b44e4ab1aa1ee6b91b16f0fa8190f2bcdb)
(br 188
(br 48
(k 9 24 0xbb36c8f8f72360e6264264d70ea2145a8a38bb294415570f753c8d8728fa1133dc878d721c23ce70bb21639d1f0b50d729c5d8e740c5312319742c8d8db20653c35c85a3e091ac27b94f2ecab0a21d46d8a28f72fa498a312e23c4c8835cc42c5d96d42455c730930a23683dc8f9ae6a8428fa0672ec6d9131065a8b68b343c2946a95f20a1b643843a160ce4c87d146a388f85d9de5b8558d734c1de528bb29c770739763bc132392b8a82176878b8aba09eba9210a535235c6db064942ed091730a2395130e541448d6d3dc3bd8d0bb40c36cd30931ca49c819251a6558828ea4d8848848a52ec8994112f50c4283d09611e26c828510d21cc7511611b2ecb31092362d4a683d11640c9790b1ce44c388fa1092361bce513640ca490b11639c289430ae438504bb28c0fa5d49f87f2164d8770c61bc4788490e22c1c8751662d4b18ce0b746c6d9262264c8a08a3a125c4728d30c6214af82d09e0e4378751162d44c84690e4182954729ce3)
(k 9 20 0x6b86d95a7b8568b50da2145b97615e35d031272ac47c9313542c35cd5103236699130bb1031cc5385395e21c1a5091ce14e698e506917f0fa0f8abaa61cc55ca991f1660b44c8d721c2d5090692ec729ee0fe42c5d9092b45306b16629e47c858fe212b08ab1261325a85a9760e9b640c932d4bb1dc47d4f0bb48c2ac6da361b6848d505d94a35c8494e15635d6d03fa3e35c2f0a743c2ec9184725e53cef027976414a19031b62bce70a50a736c35c991aa24c5186da2635e43835ca72ac21c6bada8585cc3b83142ca785297639c6aa8216636c73846976424ad1d42ec14e578e73dc858528b713e1bc41841a3e2ec8987b8fa53429c970971ae49ae623636c10a578d314a7b94b176a78c88878fa23e4383e8e62bca783786a95e39c529ee0a5214728db29c7708590a0e81b60c52535c3494115e294ad0e41ca5b9471414148190b1ce2261a4a0ae224c1e89f0932948509e42c2d89794e20c44d0310b5c42d51f0af28c29c84a0a0b61ac8703152c2bd1b1d4424b303916a20a848e52b4458918898de20c3688525e0e6a08a716a39c458b72ece31470990353dc0aa3e8992a60c44f0188fa414e50ea268bb002132718daada1761b685842a064940c51b09343cb68268f726408ce49411c63e83aaea5a83490524a3945d85a8a20688794734c3dc8189a2ec6a88f23639c5b8a510a5a96b20a4947196d4843dc8b05aa9a46cae8ef1ee5249286d28a56c728e7156294b68e34249b))
(br 77
(k 9 30 0x3ea16214568a51d4214b510b50c1d5a121e2ec008792724841185d86b8ea07d08c9c9032d613ea08a320a718504e344c1352160c1de204a78fa414558db13c46c2ac754b42d43710b09913c3a8d714c04d36c09a13c9f8ef27254c5196b38c6b92f08d2ec19c7f60d8d14a14a2ac978d72463bd410d750c38c6d4246a842c7506738c8784f02989e5b83707526438ce50da498a091310935c77a4a06542313e1c6278bb2d4519a511a05a8d210e468d71ce3bc9685aa26144558751342350f10a2655513722639c879ca2958d2d62061c691a82087505255bc44c032a09712d4a693b20a24e1de4394529a1b4b693b12e848348f216a9c893a9e5ac2d40d0e71c68683a93243c90896871b0643c8290d08c5052551c2d44c91b166698428b524a394828db17643c899160855044b4990852d4c181591a1b42aac0b32296b790f11b53c2aa3aaba6840090907388d504298b72464ec294772ec234368e610a1a9210f24e42d4230a483e2fa4948d13c698ae82787d1322ec5a8796341b685afe2fed08bfae211e3b84f9a624a6b86993b43c4256d654354a308d24a29482935342504e510522cf708309e39439446cc692f1ca4fc7d2de52487887a165b820ce31ca738342ca94d20a5bada35c264a38ea1391135bc7292724ad084b31a16f394e310b35ca5071a8208c278e71ee35c510f72722163a8db146395430e30a096d3064141f939684718e510b2cc670da40c39427e4ca2639c828ea1c61ca51c3e90310e4847396a43c4b04c96a1c43685120636a3a90636c6b92608d6348983389305a52875091a8e23c9390f41444d4306314a39cf70b713c10a738a231a859760b5067294728d7684d309197b0e659c9290d22652c358db5041184f03e92546c8308d4e44e4d31ca4849385f27e634819432ac61)
(br 198
(br 38
(k 8 20 0x1aafea3829aa64ecf729a4144682987136c81a260bc3dc5cc532cc15e2994e3bc2ec26e849ee43c8d927206a7842c59863d7d44c584d311a7b90e17624c7784121609336ca70ce34c53c8188b2164c8859662165591335c206a78d71563bc7387ba464ec2ad0b47c35c3f87ba261b62d66b91b20639cbb0f74b40e4aa94925a4950b10b1aea385991f2bcad014472a2639d5d25a204aa90513253c2d44695708d0f249c428fa2ae4c8469ca4141f4d891657822caf10555d8703e96e49844cb734c20cb715a0f45792d0f26ad5524e07544cb51132467284788d07d1c4db0b734c1266d9322aa5f45b92d2a636c5d94d15548448d751a6ca8ab8ad13219c348af27224d0542436c8482d45b939276435570ea03456a2639c55c995ac2bc4f8810fa49c7287329ce3)
(br 58
(k 9 26 0x23e8485325a49c9b94125e1f48d8b50ab584a790f13227c34e8d9ce1de23e5da4620a39c978730fa1bca088d10628c8989f1562bcb088740c4bccb8791461769194e25e03894a5d8a724ca488313e21c578d709326451a8e048d5b294a397624c468830f228c848992961668d8ab15e2828988f9134ed730389762943e91b10e4dc5783792f226264d736c0ef22652976868265970c20c4bd8730f228c5ccdb19927c51c9f941584504ad0a74345aa162044c8d70765fc5fd0b0d652c5d88593e0fa8d897a1ab9829a8e4ec14ce70578bf95335d7316a6d82829195310a4948f8a0a1659c3eae61568994b2766d414d0d654102558db3944389d94a226104338b514e1764f8899ae2cc8694f09f43c10a55a360e52fe2cc6711e214a50d728e858a79ceb085991a1132bc3e92f0d6204a5857a362cc6b8379762122eca50bb1665a85293b29c16c8d9322e65845a88794a2ed0b0a31cea384853b53c16c4c8b51466d8ee23636c858ab03e0ee3383511a28cad3dc1ce30652a3624c8589f20a11a27ca69051a43993905295e8f84fa4228e27d0d11f17656c20a4793b0a769d2321a26436d270db46c69d412d60e651a1224636c479390f2434a38850c220423ca50a0ade56851a5a24c4f90e0ad5045a88f0a221c418479b624c51a261b62644f8b514e2cc44cbb0963bc2651b1230fa7388d91324c19cb792740c1764fa3e28e27d0d55ce3)
(k 8 22 0xef2ec6b94f14e2641ae43d0b2ea3949c91b0931ae5d94f0898ce7789915b39c8194a47c214206339392365846b94a0a535ca3a162dc2ec539b60824688f9cebe82dca51f435c458831b644c5b8a32121cc5d451c8f87116e264930a2534698ee23411e5285e12619c6bb8e0742424145191307e36c931562dc3990929a1445305d94125e23cb08e728e528d711a28c698819b62c289ade1562c220c8f97634c850b521c394538fada8094b7166528e724242c0a97d126828a70a536c0e92706a2d40d5390252645548707a4340ce2ed6f0a2428288fa11b2944248d92f29a504b714e2d433913394e3)))
(br 208
(k 9 27 0xaf9050e68589324639c558e51ee2162dc3bc3f90f09a1b45b92614a469030e648c738d513b28e42d130f717648c4192706f35c4ecef11a39c819561ae0eac211a29442c6d9252761bc738ab5cc7b9232362642f0299ee42c7d0d71ee39c4995747c35c7150b14e2640e8f723e8485a8d71ca2ec5389906721e0ce4150b0b34bcd79570de0ce738db0b31c442cd512e23c5b833835d1f176498db0e22dc24c9905a1ac729562363bccb8d529ca507f17614a7b9231a629c8508496e368338fa3b81ae5287d21a4e48188f584a18d528e4bc8f8832460b43dc5190f10623c65cd51b6899270559ee2d4a38fe2265b852a122644690e1632dc2dcaf8e72aac7852a6e0f45984b12642c4587110a28c18c5a906276a18398e51162cc538b519c0fa5b85514a20c4288b1ce50c87067264e3035c9321a1bc1de5597628c978ee27c1aea3ac217656881a460ee4389d91b15e21ce7092a2646c849b615620c26e5789f2ee57c7394725e434878a623ca182994e2d45849b9b61612ad4b09d88744c878a735c29c2097628215d4e48492d1ae36cab08129c44c8312326e23c8791f28e1fc9313952c5a885084ac65d8e71dc246559661731846d8a71ca2145da3624c3ba764bc9c92d0fa494a38215411c42d8e728627c4383b96622684953057a264c84c9b623c3982f2944e489855a1209e6d8529762341a839146569ee0cc9b1272188a70f252c9913e2261f4db28624c3085d91b11b49c3e92d20a47c4f88d94e5285290e13e51c4ed6324e2ae6d8a70a34b427c4ca7246d0938c75)
(k 9 28 0x166498d719c4288d9562be8594720636c968d51322088f05d96646cbb27243c468971aa264ef28e23c6d8390b342c418cba0628c4248792f35c7707b88da7636c8190b1058305d94a2062ed4f33242c6a89f10628c558859ae8f88584f1f40ee2142b07e4bca187d0bb28c4789f1aa938bb2364249782f0be7b83dca542c8f88d0a52644192d0f71763485594f25e1ac4188d25a81850d4f36c104730991f49383b9461b64789f1aa5385d8ab11e3dc598d710910b0db3dc9f90f35d610d721239881a3e0b340c390d74b436c6b84797647c5989f28214a918d553c36c918b3123294e70f71323e8a615647c979230fa27c5044dd53135282b097728e27cf716142cd785a941212c18db0db2821c83ba06898518af835c89999505611132d4f72060e485849a8e1563f87ba9e1ee6d90e2463bc739132362ac53c529470b618c39891941236b08428d6236899ee1ce5995e21246c2de5794a2045a89313214a2bc3594b24e65c8f96f1ca4e44388511a28c1c94744c5550b25a08f2bc236279466d85793e11e25c4f8309ca4b41bcdb1461b45a8852ec4bc5787d1462344c94725a4849389f29ce3))))))))
(br 93
(br 109
(br 107
(k 9 27 0x14f0a54cc5793b484a595f0e64bca29292561ee5fc2b9ab0ee4f4128732e6252288a7a56081252288b349c23d0302789516e4ac90a9e49c9d0909ee49cd59634bc282254aa92b14aa78811774944954711629e3f90324c4952d42c144e71253bc256a79330831261546c4499162889495e29e2545b9350ec4a55d1293dc0aaa6a5a09367c2690320a4792f43c558938b08ef50c5859b07520a4d4a0926135584ab05120a4d4b988f126be89ea5e13d50553039ab666d250b9a7227a45a8e15f49d0b44c2b49d11e9996327256c578f727a13a8988592a0ea1854725e2ea4b53b14725e4ac939791de39c898f74844845553328aae89c86f24e728978e518c5144aa8210f185290b990f2be56c9e8e72063789515e39489a6a102528c79031454a5050e714a53889956b784795328e53cb194b26650c7b92b2c25ac578af8951844bcab16b4b42ad2702557315e4b4168736544693a16e4b44987113490831a4a29a12a4e84a08f17353d0b15e2c2779b52862aa8989d29239c256aaa1e2c293853849a9e928959562e6978a590f25611e9796b1833dd751d442c518ef21e684da93d0815b4a197932a2ac5b8c48f71ce644952c21d49399d15e574c08aea4a9484a50b1474843bd1324a66c52c9e93929a2bd0f0ab2c22cc519b149c49c9e86139c23cc7a8628aa4a0a27a4bcb9897a8e524998ab39509)
(br 87
(k 8 20 0xfe08d4cc23c8984766c530e308f0ed2f1132ac5bc9710f2dc0ec3d9ee0a704d46c0ed335bc2894f21a05149c7b8a71e62b475252076878de21a46c134f72824852d0f70ab1214bc44d275bc53d472521eecd8a71c620a394b704d4b45151b09d0ea4a452a1e25ab5a120e31bc3989712a1fc3d92b20a43c5383aa1a1c65592939c1d4a75bc9a94512a1fc7982907723c3687313e2ac388b70a70ec289de10520646c529c623c898ef21a4a48b12324e3bd25)
(br 82
(k 8 23 0x3dc5387721e0f6b791b3dc8d24eb78494973bcd88a78b54b420c85a1e2b820c9712a2441dc610ec1169493e0ee2d47327a40c2cc4b8b514e0e4828ef2045581d8a713e22c9e90528624e4b87b8b640c899c613e1dc27c7324a0ec4189092e22c408ab39c2865396127a1dc5583b3cc4343985720a4bc3a8969de4a425c538e513e2d435ade39c7f00ba5a8ee7b9031e644c458ef06925c414e70fe2ac9305d46112643c959ce0ea2a64b46125651cef08d8c2a7855c3f8999ce3094325a4f5a515d20481873a6a42c25c4ad3b10638c9e8e726a55c968813dc2449e93e0ef12639c614943dce51c412943c818e32864f8598849c629c95895a3643c459ce3cc42c4fa5a2364991314c0ee2a85bc7f0ee3087b1291de4b92512d20c21e20d2b14c234918590c627c2e90d2164a439477106538949020c25a9132dc22cad)
(k 9 27 0x11e099a1ecd8ef2a64f4b721616e9793b0ef55c4588789f0ae49849a4a1060e75bd2325644d4524e29a9793b2345588b05524c23c1992a0ba388590420fe27c7195b16644c738379de0c4810ab2521de1854511e1e80ece719b3dc938774940ba4a92513a968478468aa22c498ab13e1ecba8210b20f43888114449451447a1e39c77aaa0e349ce505b90b21e17c4983d0fe27c7385d0824096a03f8f6b785587f0de2887ba5a11c2f89791e24c750ee9da9e4792525a29ea184125638c0f63b89d92b3dc8d9de0f60f67794e1951ec12d052760642a92e20a494719132361dc5309487b184e70950ea4b42aa4e27a20a0b48f06f14e109021eeaa83188f2be22c9d85528a1de515290552043d0398aa16c3f822c478aa4943d9021340c93e39429c718718ea2742752f1260f64193b22643c7796a1ee4a4ab09995616cc19b136a4843795524a634318b5095274144251ce42c49c898e51569e84aa5213a96825d2909a2be308ba5b83dcca83f9ce46c298ab1de4a4751251745d4952fa234728e234a1216a504ad027d330d5a1ea399b31aa79211662de899431264bc23cf30898ea2d4699791e640c970e65f4a9895a3638c1d41eca488325a4d487a4e0ea4d48294512a2362eaae13a4354707723c2344d17906f25a3a93e2ea554909791a64d4478952364b8468e329c5a9de20a5681ec8f42c12f27c3fa1e38c9689712654c39a7a07138cab0752162da4f456d55372674c1a1229c0ea7196a08f2123a83d96a4e871af207712e5a88f14e2829aa3608d13e2aa8a0ea798849560ea1ec950e3282484938ad414f707505113e71871a3654c51838c7526a22c8d0e329c1840f0a18b51843f8820f60c21d4e329e27c458a73421cc388ee21a9585a8550c69c65149f13417c399260e2558ad39c91))))
(br 107
(k 9 31 0x3dc27650ca9a161ee948ef25e4085d07b1846054525a2164989127227a24e8589794e4944588f1412bca492d12514e8f8b99a61632969791f1a609c9699142447d3b11f55c29c84943252584ef12f1734845695710924e484aba562168f8a312b56ca1af61b5276979572b628c21258d2f2764849aa5625e4d553042c774bd9b12121255cd30478ce26ab788b44c11e8990b27655cbc8ba92f4d4908a225e4949da3e0de969ee12b4bc9a9872fe4ecab92525a25e8980b82f1deb7842c7317c0ee2b4f721247897af626a9088b1352ae8f926242494a691f2be9c89e91f12f4249297b14e34cb092912c2568f9295acab13d0934a50f11310b2ae55a662f64a547095153302214b09332925d4be945204bc9471264b477a9e0511dcbd83b2a62ac3190f29e4cc4aae60c4368b99a64d4afa524e4ad8879092be5345585f2a659c93a56266554729752ba56c1895f2724254928e28e9089995e55c21e4e92947c928958bda1e49cc896312953c5795724247cad86327254d2f0d325e1b823e5cc2c8e62a64184088319ca4a1656c31890a663784e8a6a8a5181bd3328221ecd8b09264d49794705591e4bd0b0ab47c4bc1451f2b651d5344c5ecb199b23e2545195b26618ca710f29a9689994711e56c878b184129cae9411335e425487a5226a4d884a5e26692887a9e7796e09512943caa8ab23e55d3327a4ec5285590941429c94a8626692847d094845153916f4bce70a99ce174518af21e5148991f21623d03)
(k 8 26 0x2548f08226c2b82444d93e1dc5d0d628a23d130c613e578a394f15e294b743ca9852a1a49411e43c86ae654cc096f2be4b49d9470951dc5991342c2ce87a3614a26cf303b8a525a4f44bc318e629c7996e2164b8912a626c868c211e26d0311338c38d4b2421292be4f92529e22c9a894a1a4844250b09129c4bc27c6918c42c7b0e30e44ecaf93d44c27c4592616e5a84a8c21367984d84f91605e538b5072184898949c625227c4d8710826344ba1a2be7994a7b85a8f72865bc2f9292164f4a794712e4cc458a71222544d93a10b27627c8988f26a524af9ee4b4b38b7aae1dc2f87f1e640c8d8af26624ca19560c08f74252921e26c9c8af1223cc9088b2260ba2047995326a2685583da9e21e5392b11e1dc4d8c20c223c3b830a424982896a274ef)))
(br 115
(k 1 0 0xa7)
(br 86
(k 5 14 0x1574951f49d051bc4990f274ae94113d10a0942aa12234aa8a513339496899)
(br 129
(k 5 19 0x1fc9f26e3cc9d88f2d64acb0a1e51c8989b15e54c8d89d1b62ac498e3)
(br 105
(br 91
(k 9 27 0x27c868832b62269594f2120a544c4c8ab2a64cca788327e394958396342752124a5246d897871a261fca492b27e274184ab42c0c29787289a5e4b09530ee36c85a361631494ad2f28e948484e324c9684249594f42c29c4398129294852ac24cc295750ee14a4293912628c4e89995e27289a1e053a1e528295291aa5849a94d28e4fcb5a5655451d2d15652ca99412262267192313a4cc579214f4294859e627a2562acc083eae62565a93544c4f4a71811342ad8d13d4bc94894a9e0c29695312927a21e1cd732fe57c4f5130735e41cc610612ac1788f12953c96a1222653c55a4a29e2269ea42b987321214c288992aa1551cc4d28e23c554528c214a9e89f1474b42b84cab61f4355131815c455a1627e56c4f894a562ac979c621629cf309494b42489a1a2f2a489d3dc2669e983212504b395315652ca39252424bc27459c2dea790e5554917d484b9892a5e25e538a78ce2e6ce84a9674dc96895a1e17b4bca7a7a858b995744cd7)
(k 9 26 0xa710b43c9587b0f71aa4bca485d29a8794e25e4d94307721648d0d2a694852aea04b43c488610d62644d12925426d4b03549b3dc9292f2b642c3dc8694d0671aa43975392958354f72864ccad94f21a9181dd0f5744a8811291cc3dc8f272499210ad8d543c4f92524242426c3b92b14e8687ba462643dc8109f2969781dcf75749c84d8e66d85289f246718949331b626d1b07707ba1e4d8a51c61c62951b2421328488110d1c64f884a567783090b02589a71a2609b21617c2b85911e4344992b2527b9461321b69495e0db21c578730871aa1cc9c8e309646c579360c223c9090b0d221c931024e84f84d2360528e6878a323652ca1a5225c8688d8413bc48caf1292125140e65396f294308858d65ac91885a5a2bc909534f42bcc0a1617414e94a9e22c9c93314613e9187709a5e43ea1e2044b9aa14e2b82b8f61de4e4db1360a735443c7b2740a5635712c65549c933146484948992561dc9b89713a4f485848936424e3077a5e5587784ea7a8984bca7a5614f2950f05cca54ac9693521e27c5184884d36c298774344ac87a462f2a4852a4a14a7182d52f1164f4a092d0ce60c928ab2464d8214a710e0e4a492d09a25caa89516a1f4810878c21dc4b85724a27c9c8ab2649085bc6713e2349e99b07643c928878a250ca992125a55cd708594a2e69e98316a49410e9590f08142c928d712b2ad290db5e44f49f10f13e4bd2308d10a13ebe89a5244f4bca5a848294612f242c9ea261352ac9d3dcb3))
(br 114
(k 4 6 0x4cd2b36c4793725a13a8f893)
(br 107
(k 8 36 0x36d4f2fe1dc4286129252c539091614942f87925a23c4a83c82894b36ca089525a99a160a7a0ac094925a52ca092556c9e95f28e0e69784aa3e4e44995709489992925a5254d24e6d93510512a4b4b89612b64d45254f42c4cd390b31842cd2f09529c4cd1f0af90a3c89992f2164a49a828a0a4d8399268786d94b21c43c94a7e21e4f4979412a64849295e02792f42c7315e5589a80e6cd8db13693a0a4e4579e64e82e647d0916627aab9673024acad85cc55d410856048f8791cc3b89313925533036d094f4498ab1ec7993a57447d2509393aa383992f42c20a2626443c4f48f84fd3d26aa58b9ad62e64c89991f1aa1fc770999472752b07f2bc2655b44c4cd251360a64949792736c4ac35484a6617529087a565ac9291f26e538899253cca3)
(k 9 37 0x1ee3d8958a307d3dc3385e419c9d2564f51338c1cd0f13308f36c3b85a9c6106a094f02f1f44d95e2169496e15e0af25626c36c8323e23c4084b2161ed1338c750578d0a72719322522bc15e6d8e33dc9712910f2566d94a18115ea090b0ea43c9d84d84a4a7a4e3dcb710f2bc2bce336c43c5a94a2ba8f89921c26c9180083a96a7193e21e2bc7b921246256859872f25ac3388513e20c27c9714650429689899a4655c3092912e42ce329212e53d1f41421e7b91615e1c64cc2685f0d21ccb095727e1044d92b15e12d1329e27c53d0f04ac4193944c9d13606713e23c4086f23e8984b256226518ea16e3088990e5a88791f0c29489714a22cef0db13e1fc9a84b0de5e4a58850c21ec4787ba1e1cc4189723e2944388b2164882c6719222142587b1365796b1023a9370f73bc3984d2fe1de9c8670af20c2bd0f11e1b609e1ec2b9c6204a309148c4392b0338625b87b91604890f1de2dc9596a7b92e1841632567b96a858394341843f8938938af1364cc164f70424a49d4acaa857a1e106858b888703126c4581921e28c3320ea9095e2ddb51996840fa5b8c210e9390b14a0c238c5295712e22ca98db5e410a47c958429ee43c4b9330761644188b14a1ecaf24436d292d51b13d0a787f4e4aa93612f5549c84cd0f274af21621c42d1f1062944f9660c21de1d40f4f72d49485ba3e53c3dd33077252418910779366d89c93e0999ee89a1e1364c87796610e9e88b1292944b92608d95e2462bc910d621cb507b8b72d56312e5fc4689511628c2dd2713e51c05751b3427b9272163a8a31161ec408b72d424424d0b21c5552309d5e43424894a4a405648a8e2565984b9060ea4f9b64e434221cb515e0872c65e4bf85911620c408b714a5a95b2560ea578b346ca383a946584949de16e87885a7a47c3dd0529c2745187f1c62669c83091f2468290d21629c44c999b6558f3)))))))))))),
(br 129
(br 99
(br 133
(k 8 26 0x1470a552ca695d08f86855f55ca598645c2d8a917e9394a2fe4997129a1a722e52a8e29634d534f42ea0cb29493a2e21453a7a308a392736c2ea54cad94b2ae4eca51862846d947504654c908f98661cbc9512b213aa19772a651c9d94b1275045f8db4d457c698b310e2155f2ba284b495b30e614b894d45ca38a927630c6f15f0a530cbf8bf59c51c8b96d27657d6120a07f23e24cc39632f25745d8bf0b32053d196564d514725a112539171f45e457cb89812ee584a396329a565170fa24c9398a27a4d4a98d514259caf94731636c62977282aa8528b18af94229cbb8cbb021c4c887d0ca2e8470a52041049b13d1ccb084d8472741ccc895a2a44b4618a715a2be4e89a97247cc90735644f4bf08ba7a2862b94b2be2b457d271364f89389f09f4ecc51432824d4b088f25a554a59772a66d88b93d32d25)
(br 143
(k 7 20 0x26a53c9c9430c551c20c8726e2fc21d5f0899864b4b68b695d56454d3715f53ca190552c52c8912d12629e4e95110e354274a883f20a5549a8c22c6ae8472864e4338a91125d818ca193756ca70548a727c928ad1761143095332c5c49352c40889125564d79993065f49c95f14b5344f49c9aa286a38528871261ec6a9761262963da6e15e13e204891766589b9391122bca694732627c6bccc98b20c225433242ec5653729d17)
(br 98
(k 8 25 0xb69670a10af604c487f31655c509592955d14760c4ec6dada0b95757917e1854ed691172a2b0851d5d3545446a8bf5553704fa32ba829ec39752ae8c9672ba52cc096d5340cb575374e42ec6d9732ea93882a9e2bc3b88328626c5197117e2ecd08a71722155d2b227624c8114714e57cac9b6554ba94d15f49d5b13941c0e2936a98a30d622e5d95705752c2849f1171eca524e58c26e4086b1765a4498313ae21429cb934252caf8a34ec1554d0bb0f632c498a914614e5c8850a5aba3c94d51c0a5284698a71522042a8b910a20d17184154548892a6574429790ce51cdb4f427c1ec13e24d3b2262fcca96f5a48c917294bc89ea962be654b79174dc12636c4f51753c238732725e44f8855744dd810a51f454d6109d94a58cb894b17e829550a5152ac88295f5dd25)
(k 9 31 0x2a45994a26c6d82926a15e2a81d44b4ad36cb689309d82c94720419c8f0fe1d49aa7a6340897903c89d36cc58cb2b645c5787f0de27a69912528a306f01bc931a632d3d24e62c4b8db1365287f1462089e88126a5494e0d2294599aa2da079117224a510a1b626c9d0d34d434d0529c295530fe57c5189c9662fc439551aa1546104989f2244dc9d2aa15cab8831f4388499b61fc3988b8ce554a68af13a9e83c93e1b68286590a2a4518b315a0b42a8870fa44c8394b13622e6a9420a54ec1fc3e96d0f26d9590a389d87e5dcb096d29c289592f24e97120a53430a3c97529a5b4ca94b46427c6d8cb1bc55d5308957c43853c2254729cbc9412ee52c5f8b32a64989ba2655453cd520e1c55101ec478850d628ca5166204b0a7626ccd8cb0a736ca58bf2a62f25485490e0f21683c95a92845c5f8a34f44988b93e1f4439721460af5fcb1861102504b989f286534938970fe6d8832ea64812e4785b2e66bc11e1bc9d13e204c593553ca989b0ad36c51d4b1271ac2047f15f67c2ae28ea78a30f24e8c894f1b65a5275bc53cd098b11e8b84786f24c27cafa0e1425bd134f4c314f05291226c498bf0c306f0ea2145fa8246430d732723549d4f413b4f4af94aa885289d5644f4b90ab97e047274c344c13b53cb1a7a286898ce17e19ca88cb1aa2145c89d9271265a4aaa9e55d5d0c315150c2195941c4f457d4f22623cac8b91862844d88320e1fc4985297e8b84f51708b8ad2e69e95153c6a8c326a55483a5a28e24e5ccc193b13b11e4ba7a1fc5488329c1bc2959b30232c14aaf87f12645c4b5a14f4478cdab220c294bf494bb))))
(br 78
(br 92
(br 82
(k 8 19 0xc312b4cc9f0ca2149683f17313c9f06529c27d4712557c29c3f08a6441fcc30c40ca1c49f03893e9987f1354143486611627c5650515244842c9994727c538853225b44488f98610830c9993e2243b85903493e4584514e23c6b08f11257c6109f11243813c871762cc6187121624c30e92a0a31499885859a0a8f8388fe10b4144392b2ee47c7393307b29c6193e13e2b282abe0aa5bd5153c53c1941949f13c8986109f1ad171750694f44d51f10e0b23086709f30ca888907728c698929764acbf)
(k 9 31 0x4b12606933a24c5d8ca53c8ca861ad594941a5ad25613e9d867b2a23e22849a6624a73853d3b20e23e4994730c2561ac930d442c92933154186be8cf05414f19e47c438890ee8297911e276299ad32a5cd5902a1269592714e4cd750679371868285a022a4a6784fa3e2843088b0a58f64ecb794721661830c4521c494e70391ce2c889a6619e4ec7988715e41c7388b1762969994714244c3092606a4888fa6e34e0849bafa2b4ba830c9d97d29e1acada4a29c698adabe5cca591320e4dc585470f34cc53cbb10739c694d419e24a82ab228c5cc399e64ac9b86790539ca386114210553c87322224850a38f624a1149331426aac9851751952d05f8f324c859432561f49d88b26e53c5382d2be08a08a6190e26a6347b09f1c4ba8c55442b2caada12610519c8b1252161f43588326e5bc578f647c5183b933186798828cf2fa428ba828634ab229e99a4a30d7104f1062fd1713b11f53c8704729c24a0424286710e1fc518a75649599116456442a5a0f621c2b4cf14ea882c9610771844488505a544c504f5b41ec5397d25a564488692665c48c9172da368b08ba8ab94758436849afa3d96f2660d26189116128c2442aa5a24ab889b94f15a21cb0aa22ea494c522e5b49f32414b2ae92995053186b189b8e729c4954f0f324c998654694ec3cc91055186a8a6a14b2be51c8596d0e43299e5c48b808456a6a16124cc294726e24a739270cf2ec51d175e49d809a9ab2aa88929475c4b688a0f3126bc85453530cb697122ed681ed473153d))
(br 106
(k 9 29 0x1ed5f2e623c4a89325a5d84986b1e623c6da6627c324a304cc6925a20cbb33c2bc7909d89f4f4c50290b2184678712322a8628649056149a95721622c408a31f41925794205a59847ca30b21463c87126a44cac94f16114c6a4aca3232abe92d1534f44644f83e8b24e49a94a0e23485293926a584be92d142648bb20e618618a11c32ec968508a561c649350fa4dca889a8e2488c2836c5da9a54c91216272ac951069584458c926e4b41f42914d2b28c89ea6a5f8164bb2164dc3e85da8e3141a481166284244c902c8f25d4a5147232968a945c2fa52867a7a2544895b2e25443882900a0b4ac8bf382324578a12721f454a820bb0bb33c910ea1144388b171184c08c913327c409752a228c548c50310fab085f8c91763148297d1021483e9660a305aa088132a0a4599610fa618a094205a8c89ba2ece81bcaf1522ec9694b2c25449593b362114544a50a55d41f535059176294244cf50557176654b795125a5d4409352a623c679410bf44c1653d0bf1c4b089594232a598488813026149c97d25a4d4a513d14f0bd3b0bf42c53c9b0a5464c312b2a6504629812e2614bb93b296544b088b2fe50c186c796f0917149a961232604284510fa272828379b6a78cf14c1e42945914d3246d9350e25042949aa7649c53513232584ba8a11511635348c8a11664e4ba96126a504388aa2a42d027d412446288129e1865d8792a6284d884515227a47ca541d9109105313620e57d4f2fa4148c88391906c244be9610d2d788fae625cbb0fa22e504bf1756f42fc53cbb04744c57853cbb4cc57cb39532c28b85d94b1b62fccd89762c30c9989312e66ca58a314f2fc53ccf226caa7a28230c5449ea6a44c3eb220bf4f49988303e1c43b8cf0961ec5793e19e266618e611727d371420fa4d4b315931579)
(br 183
(k 9 35 0x36c1eca520a448a128664407b294895043a8de2142f8a091e1b45493312a0c25188b8db24cbb0fa0a52a49b0db29c414ad01bd3b22e39c6d8912ec4a8791421543e8429362a48f87f15a28c810528de47c8b8a72cc184471e608920a20a4094f2ec3f8f316d28c4984a952122598578891541a4a718a678a78cf0a75ec1488f0fa1542ec9318a2bc5082a95a0945486b0e71e479a4a1e623c3587b1422b44892b0fa26c53869126398239470c228ed18cd8335e4498db11e47c2954f0a314333ce70e745c47ca721c4f4858bb0598bb1c4738a31e626ca518a2a450c8599e26e27aa790736cbf08586f18a5f8a91462b43c89aa3e1ec409472661529d8cf14e45c5793e0579462266d83292655d3307953c829172565b44144998a1b64885653329433d510ad21c2a4610f30f68f89292b2fc2668c92b26e51c2fd255041524d8a39b628ca711717e33c4491f42c2b46d8af1522fc4dca323e504438cf14e2448b93e648a085e495654a39ad13d13d47c8982d13d4941aa6a1e62be5f94a14a2551709553416626c4386b22641c4f88f0fa25436cbf5e4cb85391320e27c472563a84955b25636ca6a0a1ab494a690727a2be5d97d2ea2fa5689e8238ad2546d97d08a6456d1812da564a69a92443cc4f4a31362a8928b309b5f4850f3022164a501994a6290206f0af8ea9299124424d610d22b4a38851b6614388c520a288538750b0ada169052fa24c488a51b60e20b4be9256444f45989f25a41448a9a05a27a5287d2b24ccc88b23c8838188538de26aa787910a9e87b2560de8f899afa27a47c9310211e1b656ca689114652c8997b1d56d055314858958739354f4428c5226a384a85b14e24aa7881136214518931ce5d8568a323e41ca38be26a51c7d09ea3e4cc8996d256599420c55ecc893313614ea78732161465f8db13e0d25b4ad324c3)
(br 155
(k 7 19 0x177294928952c260c9d84e4b0a2e494c50750a3294caab213956d0505298a6985293d25a2455103398a23c3d8db1462446994e17e3cd7d0c92b42a22a464b0a4b4be8af1a6a385fa8214622e628f328e1e64b4a92fa2b44a9414cc2965f9612a251ca78a74d41393cc958e72fcb3)
(br 169
(k 9 28 0x9a8bf24a09149457951414a388b26610553c9390b0bb36c51a760892ec24cc539c578bf20e5dca197b0f23142ec59272176498851365289545c2ec62a9a18a1411ec8290736c5104e4bf45c6d8224a5314a69521124149d897266254bf84515208f244278891251ec1a49510a25c229765b42445508b3145199e0bb0e2154298a333c5294b0e620c4b89b10a29e24c6d8472fc7509e8c524a6d8a928427a604a514214a45c93852aae50c7389506910a294db0be26c28493119244bb146408224bb0e60c23d84499e1524591f20e45c4087f1ce1e4508931461f48712517e4cc5089b1162048b82990e7989e89a92527652c4b829146679750245352ea6798d2da4b5810a11d48b89288a568214a925a5043d95119e05322e53d2509b41cb69130e75444651f2bc26d0b11f2fc47c5b47520a569920c54f44792520e21c509a6092a3e5684888f95f2b59b1e62be4b4a311f25a16813c471ce0a43f81f11652ccf0c095a1284b41d56d12649cc38715d4ca8e72961fc6489298724e51891272288518a121447d051731ce3251709b11eac83f8fa27a154c51a62da6044995925c244a788518a1f4828691e43144653d0be1768f8f31461ac9c97912223ca512d27a314a789b1b627a528cf2fcc3)
(k 9 25 0x5c4ac96d32210a509412562725449a96d2862cc5394132a56c30d2b5ec5649c8cf2da50c5391f3242be5341b2b247c050cf5d42951912b414bc857c618cf4e48c92b3225d4a090b2f29285993934c3023496d2b229438891059a562b42b56d24a5648391930c47c4195e5e4458599a62a49f04d53914b494bda3e54427d412ce2860d8a8976146ad97e28232abf9791414945fd3912523ea189b1392822969995141c0ce5f83495a26c599070c9154650c8a865648293960451c92a3228e95832a9598639c4e51714d56cc097515b5041a5070c320a29cc0ab24a8348439764289c943282b688e0ad2441545697520a5c48b99d2f233c4d5391414944954b23261856981324548a08ada6a4e4bf1415b411f2fc6198123226c858a749429c9510aac84cc6f0e24e48c8932c65b43d97916629c8f8bf2bc4ac2fc958852da8f9050c91555112534c730ac99e2b25d90b30a414929b91424f418633c950952bc13e4aa9e186b986194e176698549922ea13d30c6494f2f2af8452e6568428ca28612a9e97e20e27c2ecc321613e9e8bf14e53d3509552c2ec5689322e29c9e87995227acd89e97e4e4a5849d5f5f5254d4a59712fa1844597932a5648b94d27250ca38af13b29c5da0a10a49482a3234833c752cc4f48593328e464928cf081324c50c55444d44984521634c4f85799e2fcbe9950422fa17ec084532a544494a31950e40888919524a51c4394215a8596d3242843b8c217e3886790219e53c19e409861c45f9662a882899a322b6959730c957c8994b2865e4655511134d438899946286b68539a62fc31492a162164ac7389f22e23c3889598a194b68952a44cc6987b152464b31f561))))))
(br 105
(k 8 30 0x1724d45392b14f51ca10a718a155990bb54c3c9590a725448813c22d530ce4aca198a24427651c829725d9390b9224658a194e5285385c94a8b85285c94e438348812e4a38670fa1ac3a94a3149c8cb22e254858792c21f885afe08f2ec4897f14e4d85280f4bb25662c619722444a89711e28e204828752ba554b89772b2534a09352962550b1355842949b1963f8a3895a1629d7d0a71cc2768b8cb4dc2ec8594b2725043a8912a24d49d8792cc176172bf92b21615c9d9390e2164618912941eca11125843988111e2544b8a724c0c52ba8b88753c4b9572a256c839050ea1f4ac88f26a408ada765e42ed0b294928932c21cc598de22e2ecbf0c30b957c5f9e607b2fe1fc4794a578116224a895524a255370fe1c436873314858c30d22fc3c97d1222bc9f)
(br 93
(br 106
(k 9 30 0x2e8951263023788f2824eca685b0a620c912b20de3484f4b49995d2e61ec1348111713d23c5c8ce0c41a43884d15f33c4a86d10a2e43d89320a574b99160ca47c0ee2cd3d1bc21648af20ce3d8438e20ca4a8db1261029d84297204f0ce8b8931b61169d9060832e44a95d0621c42501f0e42ba0fd4724e47c998af8ce36c9d8661062d8a088ba7a2544587f037a2e1888f84a2c6418338724ec99b360c61bcb89475cca50548b9272529990a520cb791f081254478459266284592b2765fc8f8b30db4cc51c8588b09e60cb985127633d4f13b3142388f544126489412fc27642c9c94a33c6d86d0a522c4a92e1d4214488b199b11619c628b78d65cc9d9521d44a8bf26c0c612e3b8a7a762544d82d22e244a50524e42d82dade24c1222e4a566c678510a51bc2388f30c4b4bb95910644c30cb904a9865cc54a3e2fca30295172441724892633c628428913065cc3684899e3144792b2a4244951b61d4af)
(k 9 30 0x16d2244654f17e4945451316d49cc086186f2844d81a4cf12a29c4095211249883ab20a130c294ad18c6f1861741995922c4190233c284e706108722c850529163a8af88311e2b83f9262fc30c5293614a4b86d94715a4d52d0855e433c9514612210a459570ae06aba83912a4b4b68a52a424422cbd89d8db19e24c7388520a26c8c862254815441eca883a88f11215c3b87110630c7387b19e4585492a11c5f84592e06f204739361062244d8e71b633c238bf0c4490ba90207a2a4ac8912244b8bf0ea5e4428a325a1125e4b68a31266788707f2a21d4388cf10a28c498bf1525e49c84712e4b4ad136254738caa980da3a96d6d4c69790ad18636c23c4a90528412875072126448e71a4ac9515841052844a8850a72a4ca89302091629cb7ab247c32c99871142528a98cb10aa88508c323c813142b439c2d818c4f05d17c3f92e528a90c305f4eca112d20c488308c321c28430c2f95128e5cc7394a2a439c7f166b1830c6323e25a4394e23e0c23f8c30a508a1349d95121c930c30ce82839d3d26628eac95d2c2314aa92524e244408b198650c9da2e06709e0cca51221c44287b20a4ec0ce5292e0622f89322c2b41990518a25c8f15f0a91168b8a7a761265689114612d294aa9351264389711e448858e70a545cbf0810812c666c9313b1142a45690e0a6a888298622c4b99e5c81142987115a144a085717e224368a91164989514229c3787514a36caf))
(br 87
(k 9 27 0x12639c54c53ccf20e26e458a9a2e2ce798799364ac73049992a389d95f0ea214298db22e1eca50a51332b266c2a51712e6792b1e66584dce72765089116622e5f8508bf09339c8f17f1222a44999515c9288512a2b4629271664ec4793d4dc06f0f2658c524e4ed37166528971e620c14a3244187329a629ce33ca713d28e284488e71b61d42487b0a64ec4f57f26a5045993e22e2ba324528912c653ccb12e5343a8cf065a2e4e4a894712e534a793319e628830a53161ac4a8ad10625cbe8b319e4999b0735bc5f8f32568f84ecc90890534dc488830fa1228b8f612c478aa8bda3e79822c479269983d8458a313b1ec6799223c6b07b19e7382984ed3328c8f8f30b08fa1b43f8cf27a1747b22e4f845a0e1e628c8395f27a47c545334ac12626a5397b26e31479a7a1f4738bf1425f4214c92560f68fa4a5c856d330bc92a1ac4b8b931666cae98314627ccf04898317224cae99ebd8c194f1163e88c9e619e9d820ccb27629447a2e0d63a858c6f13c0f260c6483893e14a54996172ad87314630613ccf0ea4ec4ec9331413d2549d8712b25e4298452321343a99ea086284f26c29e2949e98a9581165086b13e3c951092134288312f2604368550d22cc3e8910c51164d450972142244c90ea33ca08f636cd5)
(br 84
(br 150
(k 6 14 0x2451f13e4ecb911f29c5f85c99e14e47c9a8cf12aa38c58a5192858a39372da6843994d192959410a3a664649b8a5a3e4ac8b90b3542e4b68d512554c8f06a86114a6488f27a224cb034a6a4f4ad)
(k 9 27 0x9e94e33c0de33d3b2b23cd252be2b28f85c8cf5e43e85ca9e27aa68ac8569728589b94d2fa4e4528252be0e4d086126a1968f99226e5f85c86790b2fd530811723245288522ea38858cf5045048f9531e636c4d90b3542245543e97500a4e4ca86f0999aa208caa6e4941f45d256294b698a18a9e8ad13d2cc7908b8b31362fc37ac20c533ca685d26a2fc5983097221c6486294a12695aea47c0833141bc9309347d751220e4958db3542948f96f24a23c5f89142c4d4999a15f419e6a9bd5043e86288928253d3703f0cf25c9985c95a36c2b92b13642cb98cb047c930b65c8c910642c958a50de36c6590214a44833cb923c3e88597e1021968b8498de4ec4d8bf1464943e89d9b64f45bca50932769b8518cf2e4c561c3246794d26a244be87316630e9b89b2f242c9e8ad0d21e65c91f1124ac494318f326e36c9591f22e6594e3384ad3312b42c598cb10b45cbc8bf12256c22e4095329a8f85c9260232cc629071ce2fccf05f8c5564b086114b224651272b24e4be9613465e4caada0b912228d831061bc73893166172214488ca1a45f92b2da9e85c90b2aa494c694f286ac9732aa5e4a394d2162aeca8aca4a172958a9a2e628ad12a102224a50205b90f2174ad95524e55ca68412c2628cf0811353d1572f2324691531590d651c9a99e8f8684615f456c9eadaba86790b50420c8f8e72ea0bc9d8b90411726788f0b919233c9f0cf21ca701bc9d9712be2e95328e4f4e2840a9a26e5298a4d44f5951375e46357d15a0e65f84096615f33c448b312527c52972192a08628b92166aac604533c5284493e44c3c85d1b61bc4dc4f9962546a8679921125f88f1250b955cc29472ea2b21694d2724f48f8bf0b923c958648bf4dc6a88f8b927c60c328411122e4ac95702a528aa9170815347d14d26e5656d0b90c64ac8f93729cc561c8b))
(k 9 27 0xbf82b4c30499e651ca583f94b30c43843a5a19cb90ad1d452c731474ad1f28207b1472b26492b12a1d4a6a3e5388986194eb08798619052ea4949e87926a105224619472fa2148b2568f94d2824ec4a87527c0b94f48c97f10650c499370b622ca720e57c8f0c91861fc4587512a534958a593e5f847d6d32c30c6492510a11e4886132a5644599e07f27aa395f17e4ac4cc9c93d2f62a23e87f2568f857c679864f49d8db13659c3d9432569686715d13e36c9a94710e4ec3a93d25a57d370cf32c33d411166a8798a719e598db1924ac8293b19e1fc4f93928e23eac83c94a618a3ac210a3e85645294730c938750a11ec4f92a5e4294670958a530c6491611e9285092b1c45f84595323e5349d8612561ec168571b644824cc19052b22fc9d92b2243c87b079494b09990e63544a8851429b8ac857c3a87120a528c90e65842942be5293b082458850f29baba1eca68cf1941048f94e28e54c1fc22c3e8a18550fa4483f27c1fd5308aae8459860e42082a8e21743d81c8da186308105815642952514e0aa5083195121430c672e4c5)))))))
(br 133
(br 143
(br 99
(k 9 37 0x2c64a5632a61d43b8710d21f44b89313e5b43286b10e15a6484f97e2848b31613e19d6f05295a3c8348a12ec5489d99633aa88d3aea55c2ac2145a43c9472e6ae82b08b2e46292615627c158c61432ac4f0932a419cbb0ab25c22433866126ab818d635e42ac7329c4bc9d89aaba5bccc87708954c398b913aac854c22d630faaea4e2860ca9a93d44c22c174a50fa52c3997513a1dc5f8ad2cc15655d5d37a5c4aa9593221564e9790ad284548bb0c9174564b318d32c628aca0e31696850cab8a3ac644cbc94a4d4cc9714f40cc57d3d09d32469d9f1665c8558410ab1543e8e69284287f0f265c599552e652c548968ba1cc29d7917641c3b89d17e21cd508b15a0bf296ae97d25e3165d92d13d4a45cc9eaa62b254c96ade5282e95213e538538e625e2940e4a114e13c2046b10e1162047b0429125684493a25aac8a913d1cc4f95602e94a4b54b2b2598558568ca60cb68568ce6445485694e2cc29c5d3244ecb19aa30e50c499968b84f49292950c978628a9684d984f4aa9022a4628872e2c18b78c954c57d5118b53450cccab249cbe8c395d3162b4be92f16349cad9732a62ed4709d0ba49c659aa848294531a71043984f9432b4bc82b5431c42b43f1431f42ecc08972ba4ecaa95b2de52c9389eb06286b68aaa121c45689ab6e274d388b28412d2865683f57c4981d19208e208ba9aa05f116508ba13d2047355c2b44e88b0d61fc3887d0ac58c174a12264ecb69270d60bc569910e22743e83893e5c82ec598ad55c559471912942b93b1163b858d3d29a29a9a89e9565bc5352741cc3)
(br 93
(br 106
(k 7 18 0xb192629c8b952654cc84ac4895249c21ca742419cab0ea0ea5e4a6853a9e4ec9a9172524f4ca92a15d19c9694b2525f4ac893295090ce5bca58bf0ee54c5987116e24cae86f5440fcab92d14d4245ccab052126828a794e5c89685c956294a789330c424294c314e19c970a70a78c60ee9d9292948b9090ea18857d750594f4538973025c4a59291435f430d2d14f4d42de4254f5346742905945c9d)
(k 9 27 0xb34d4a69592f624a5bc5f94745c5b48909154457d0927a26a52d4f08510629e4e8cb17e1025985292e4ac654b186112e488a78e613a4a84ea5a554a886bc6f14f294829352e62fc4b95a08b13a2dca510e32c7292d0e6654aa85495924e67a4a19e20433c9d4242e64092611657c4e94214321d7954c14a2745f92b2aa534204a154cc51250892bea992d0fe25cbc95d24e314848a72de5cc204c30a528430c931732125bc49952c580a55b4a6a9e2d28b8b725a4d42dd3d15120ac8ac62cc45d931c522ea58cdaae04922e5289510e1b47295316625c568cf5e450cab9af2e2534958cf25a29c4a9a518a548348ab8a929493105095395090b729eb785088b21229c1c5170771242e69e93b08e4149694b2b4c34a4aca9e2844888112617154d3d0a5224828c513d184a6955052ada94837b3224a24a5294d0c24285289d15558d170ad0a522e14a56ac62cc214a12aa25c489995e44a49e9ca14f3943d8b312e2e89aaa212e5cd2d08514222c4989d27a2ae568d3a0a1262749590e09a10c5d30c2748b92d2a29785685d14330c3d94e0de204979272fe53ca396f424b90a50712e43689d031a8655cb18ab93b24e16eb1a7a4ac13ac88ee2382850925458c8109aaae13d11d2525a57cb789ea4e0ce9d8a9a9613d54cbe9594244eda314b4bc95af6117172c8845ae62ba5f8ad44c20c5dc849630914d4a5af607e8994306d17245c38b22de828618b2214a9a95927a214c31532a431ea59170952965bd4314b2dc4bc8ba9a0c352d3d12541c44ca9aae0634f5270c514e2969290922e4bc83af627a13ccf94d2de5ed2b1cc0ca9795127a1dcaa88b9530c61b4aa93d13a18897b3a0f66748b2be1024b894a5633e25cb795925ebd82dc4ba12968cf94e296575271292969d85384f12e5bc56a6a2ba4d557224ab))
(k 9 27 0x27658cbf98513d574a18aeb4e1522e4caad25442750524a27a96854a9a55416672ada13aac8928bf5f454cc913d51c224548a50b21042ac7133212694854afa0a53148309f4aca5a9e204449091920fc494ab109174429720ac955424959526a8324a92844957908305d324a706714f354678a757415653cc92b420e5292521214a568cf2a6728174a91ca5985c9e631627c3b8531b70e6664b78b325652c9e93a3162e83b9072b23257d1aa2ac4f4f314229cc30932fa3549497e4b8a58b305d1fc2b86514e1d4248950932965485314a2147986a95619c2acc917d274b18ad09d2fc91055a12564a794d2fa51c9a96d32c4f45ccb68aaa12544aea963cc6585c8b629e9784eb320b953c96ade13a3389aafa4ec274539aa4acb1af604ea4a2e6c2afa2ac949910ce1cc14d5a5294f4b68a3af2252ae82fc5984ea6a30c4ba52a78848949252be2e49d52c4f42e57d2142b633cc8afa19c4b8ab2f25b4ae9222e65a4a78c5166644af94d2da424a5aa614e9d84e8f30fec589d94f21229e33ade0c353c3e9852964ec928c52be4a4b693d3945cc9d859a7a51c274f33544f4425474ad27)))
(br 131
(br 101
(k 6 22 0x7b9170629533dcab2c62dc55c790ab5cc8b92d2a42ac55ccf39425cbb1a629e4b4558974a42aca512927d3311757cad83dc5da82282afa562ba4ac9e9252a65048b8d313e2b5471350fe638c3)
(br 150
(k 8 19 0x16316e266619292da52c5fada5544b97311e2ac2e6b6a821426185551737aac8a096316e5352b2ec50cad95527a2a4a68a115a51c5c9ee11762c959331634bcd30a50e5504b394d14130ca88a1aae2869493d31c58cab94b266458aa8bab3a5fcab88b1a6535351631915bcad88b0a5b4e62c3c8b9156638831a64ac5bd330c74f4aaa4a17b51c9a8732b65344b9431175542ed3d08e644a58f718e6a84ccd526a2b2ad92929a4f4a197924a28495b322ce2de57c4cccf0fea18afa564bc26cf728e25e698bf08b61c9285556f52c2e653467a5e4cc6a93d45d77)
(br 171
(k 9 22 0x1131921f4298c74149486107e144b894d24c4389112515f32436cc514a548498ad0d258c309271223947b0a910510e24a4592649cbf9531ee31cb795f1925c81264949f2e48304995231cd504e95f2ee58d4328e60431d6f15a53c275272662544888730c1fc18647856a9e4ac6383088b1fc1163f94f1ca2094256449452952116b689115f2de53cb908f3544ad332ec50c2a69e91629e4954129a13aa392b09d4cc4885c9ca3546285f46393e5485293312636ca781748f30c53c7f0b9224bb2141fc498bb11323cd311324e53418eaf8d310a14237a8211e9a85f55f52c4f52b16f4cc50c438999ee2549a9291721ee6293e133282b79265b4ab09328e18e898b90ab3dc1bd332c620c3987f03991e20cbb09e0a54cd4f15f1766a8b78bb30c2ac2acbb0e63544389326a30ca39330ab2247b8be2a64aca793334c2be5d81fd5331c998a59a613c2ed4f5fc2ac498c314f4cc4893e3b8378559021e44a84cc812742585d95a1744cd3509d32448820c8536c10ce50429924f89987710e27c2e87930ccf)
(k 9 23 0x13e282af97b0aaabeb18af9a613e5eca9a564a42f2584ae95b49461a4e26abb8395411862bebb8a6a4e25ca9889a96b782deb1a8263d1716f0fe1562089714a1742a88b2ba34c7ba66286282a998514a574b08d517251c5bc54d272962b494a6a2aa2ec568b913a4a4c1a66a78698bb1ee22caf8c716127c528a08ce2b43dcab1aa2445a4b91334a4296a094f2b693afe2da0a927c478ad16e2aca9959504bf9331411412fe9996d44c50c4fa2e2da4d4aeac2226ad9532245c8d512e5842e87b0e673c8b96f2aa2daa19470bf2454b13534c27c3dcbf4ac2fd7709d1ee10a52ca517218e548ad1221ee4b85c9a64ac5b84e9764d4a38319554cd2f0c91863544cc6f2a625e698b796e1a68b84b93ea78554b7a66184bc86f11633a53d4113325c22c4b86f4ac654aaad22beb08a08a7a6634cb09694d4282478a0abe8982948b27c116a09132d2584f70d328222c529612a64d45051331c29ea09532fa938698b1a5e60c7b86454149c54c97a9e192488a794150d5d28573))))
(br 137
(br 101
(k 8 23 0x13e628b319230c5697d25c4987910a16c2a49a94110e30c4989112e3f855a2e1a6b189d9512aa2cca08b493518a61c499ab27a58ca516f50cd798e0e50d61fd5f1cc51c698732c65bc8b95f0fe4ac48b1e18e2a457c7f2c614a488429ca122b7afe2120e645cc72fea981fc49a662dc529352564ecd50438ce45c728d32a223c3f9092821a65b9760bb54cb78530fa15224c5d98e2444a873039a822be9d956152648ad0ab424958d50af956998529661fcf717d0c915ab08aeaa650c2a5630f73543d8871860a945c4a976276b787f16e27ccf)
(br 157
(k 8 27 0x14b0ad55c4583f28225c568b91425d8999563155f0ab6ac4985d9661567285c89e0afaae1ecc796f584799672ba314558b33165049f08f18a2ccd317509723cc706704e966af8d318e31ea098604f55731ab09511a62acb68bdb2a574a084baa6af8c71bc13a32a9594d3423729e95d55c6145d15f5d45bd510abb1e69852a825ecd1ad229634c338b92665bd871332beb9813aa58b92a6478a59755bca083f0f66bc728d328661d170bd93a678b7855abe19ea0892ac22d24787d13e1765c8ab98e18ac38419e62d257cd30bb24c505730bb35454cc91574ccf7)
(k 9 26 0x197133306b08e526a32e4896d2a64ac27cd313531c1cc9a92b1fc6a4aa92b5044aca694135265cb68ca92b3141dcd549c52c2ba44a8e568a19331263545596d197504959ee73cb6a9633e999632b66dc3387317625caf9870933dc51cb0a4e544ac8a594712ea988b97e14b45c9388b89324e4794d2ea28e5f8509333dc54d5f5044cc6754129ab38a695924eb78af84fb263cd2b08f13a24c559772de2fca68d34d57357cbe89d0a22be558db16e504a684b8479b65485db2e15f2a5730c727c57cc3063af23e89e9aa266b785582a4bb28e3dc55abe27c36cc713d35414d7d1335bc6f14363c0a957c618b728e6253d15f19cad14318e3145b8a90ce5bc3f85d9ca448b79471522945c8b718e54c5fcb7a9663c5054318f20c0dea6a7a27a928b792e16ec38c396f21c23cab1413cc9307d152494499870b6544b79534ac23c568c51922e4548f31160de5585fd7b0e65b86192e2cc1669e8b92a25349986a8de2f6618f328e2241bcab05f5055f08f2661bc324970fc25cb78e513c266504c194357c5988f3dc5fca598e18b31c5b8c31fc4f4e994731e494d38f72a6958ac86d95a3142acc71260a6548438ba18e528f30ab534394b30f329a5b93e4284583991e2fa2b49f14d24cae8a988f1262545292b28e52cbb14112e2785d92b28e1f4998f31262f82f89f2cc2ec7f08913a27cd312b35453423cac8ad2ec698d5282618b889d14b5049292b26621c5596e17132a49c55afe52cc70c309d13e9984ea96b78eeab8cf)))
(br 146
(br 101
(k 8 21 0x55d530bb3946398a2ac4887f15a063abe5c53b19e4242eaaf96950c9593319153d3d0bb164be82a654a9e51c9d8a397631c276afa7a1fc5697d26ab0840847a664b458caf98e54c174e532a27a8485bd331cc4cd7d156c684f5472b22865593510954c244e50c72ed79584c18cf15f4cca08732aa51cbe8529762b624c4798e050abe63a862869587f1662868484ccc5286a7857cc72b44ac479227b85856f1af2be5da2e29e15621d5f13e0792943e89f314d3)
(br 150
(k 8 20 0x32651c97830c698b32e55f18b56c17634d3d30e33c9589b17ea98b48bf22e4bc55ac6604275591a72be2fe9da6614754d5515552c2fc1cc9f2aa6442e4599ee50c5e47f050cada569d98922e5556909d54c4cca38f76d45558d5bc33cbb0ad5bc69a7612e3287317e26c9595b28e1fc51c8b0bb2de3256315952c51d810916647ba82082b4947163504a10921442c884ae25d41d47113b1363c83aa5e1525f94b0bf5544f45495a15a0a226b0213a2a55909d0a13523a9850b22fc4f8baa7a64827d692be30c8b8ba99252caa9592e4c7)
(br 157
(k 9 29 0x2be574c794a34c2ccba9932ba49c14a2e48f324324cf2c61d4568e51473dc116528a1192628999360f31573dc3b885294b18b315a828538d32be438a582955957cbb08f16663ac211e5a54109b2be614728c708333cb38911724ac25d430f634c798b327c18f69c9995f23c4892b2b658c678a788114b0ee4145691e1bc564cf2b64ac3155f342ab85a55b64c51cf328250cc3026a4f9055fc7bac213e3d89b25668c59ccf2b645ca188f2ac25c639712fe58c488ab2b22a44d8bb22e0d267847af6266a78bd9ca07d294d354c2e9a65c89d294d58910c221410a4798e13e7b8628f650ca98ad15f2d2558a90f73cc4d825cf349c25cb30529a649c548ad1362b2558f361c28eaf8c31ca5d49a9762b20bb17d6933c2ea9e96719e56ca79715042ac275611722be639ab12264823cc72b22a47987913627cbd98713d34d7f266c58174c72f62ec172a593e15a2a4599a51e62ecc98a7a964b8aba6658c31c4f9ee5c455d7722e18b5fcc7b0e2eaa08a7aa62ac930c715f55c999631a652d2f14124e0f213abaaae634a7863a960a56ccbb10551c32238b420fa25c3c85d2d261cd086928eb883d86906260c3396929e2a55d09d08e53ca58e52e227c910e55ec5fc5d45d4bb53cadab24cc50cb095915a23c2a4569263cc679ee0c52044892b15a6344b9851475dca19712e42743797b29e6bcd29691ca24ec38a7a9658c998f74d56f)
(k 9 33 0x14c4198b1222cc6197924e5755f20a34c958b92b652c5b8438af90224c6394316e4d4aa9050613cd47143256b497d0c75c414365cc716634c958b750434c6289a2c25a43a9432963dc998c72fa2c22faa091e57c11eaf9430aa18ea09b65c49d14113a5dcae9612fa8b82c6a09332c256d272ac4d412627c649592de30c598b717262caa8a9956999672b60731a6afa5632a9aac209f2fe25cb79552ba30c3a95318a49a862c2208aca5e2864bc24ca5a6a5554f0c292b5a4b886126649cae9552f257dc90931663dc5da8215212e20a5d93315952caf8b195950458527274528752b40ca9a95f25e212568c5282638424424db57c959272ea5a4d49c53321692accaa6a51ca0830aaf9425845597558c212bf8618b357ca090e53d3d1911412b48492b2f23149eb4233c14321225e5c8910a22ad7d18e294b79532c2ac8613524e8cf15659cc59433326e4a9845199352284ad14a2c2d68a1b3a7253312f414ca81caba30a15a4e89a0c2aa85e4ad1d452ca398a26620856b42156584a9a5613ab48cc92f53c13a6858b16336caf8833aa54c528c535a674caa822a60ba35a52875122424ae9530976555f3321636554129e9e90a2f24f458c99b2e1ee58d8f0615bc65ccf19724e2cc559952de1ccbb95952c6848297115656467935282bf8af9332f254cbe97126a5bc97b2215a0e65489a0ba08f285911923dc750751523dc6993e34e4f55b1612d295823d8b2b6126dc88b18658c9784d2561bc58c9f19e25e7b8509a66289796f53c2b43584f8de17c4796f19e19e2797115f4bca78999ee1e422c6390e29e9584389eabea38a98a9a8e52d0514734c9d1dd57))))
(br 158
(br 101
(k 8 26 0x1411ee9d8224282639291bcd494a5e416355c6f63c798584f73242ac3f13b3542a4648d09aa998999b64ac58c79a8e15247abe18f58c6388f1fc4ec5393327c63d171db163324af94710e24cc38852a236cae8db92e2ccab9ee395430cbaa655cd49a731661c6a9514ec1766a4d514a4ec72a66286a08508ad7248b89f53c14f55c25d3b2a4968a995a3142b56d22e678314b0a76134b692d0912c2ae8891612cc3f8949612ec12e31e638914eca987f2c64aca39351764cca10a52dc399a627653cb19860c959cad895025d5f28229a32952ab87b98e39463cafa522be958a1a9e0ce8b8ae9a62ed09)
(br 150
(k 8 21 0xa18a1864986424a9abe55d752f662caa9674ccad884a8e54457d710bb061aae2eca896728ebb9711a6638bf95f52c5d5410a50c71762dca88c96545c9892e2504958e51a6b68ca8998baa821bd5f15730c8ba762e234cc997b2aa4aca59090a2244998b328e2ae554b916e4f864d4b1a651cbf1571531db62c558c9266af8d51b767c57db52ce2fca5ac62aa2a6b69772e256caf93b1ca324cf1770a530c849631573546555331a624275871575a46d8b72b6614b88d314152d2909d8ad17227cc917e5b42e4a718e4a45058f0a52ec5049316d62c2ed790c90c950d090bb8bb2124a55f19e6d92b10951cf7)
(br 157
(k 9 27 0x18f18e2d2b0aae18a94820d6109f2ac31a4e244314bb09f6bc5c8b30670c72ac5c987286618a895d54c5cd7714b0a52ecd315a2143a9951222cc55aba2e6938648394ca8b3192a08a7294698851bc294870229561f8f30a70528c66386f27c62cb90539a650c798b923c316638510ce6d4bd86f0b94a4c32c2af8478bb0b3064b1e478c7574bf9b335432a618278f75753515d18b27c7b95315729c9305755f65c4e9d137a2bea186a9724acad86f2fe14ec59731226bd47177037992af89f3664d4c5a660ae04f294ba9861ec3194318a2867b83f1291523dca69754d43553318321c294cb96651c096548f73242a54105297626d53052aae54c648de0b918a23ca52f64cc6198b34e52c6a92618619ca387b30a534ba97f1660a2c59a62ba6dc5493327d4f09d29e1aa53cb386f3165fd7b2a62ac5c8e51664cc4f8c71a61ecc394345c3522a481075324628ca9721caa58214c958430c2a4b93545a4245574d4cf)
(k 9 29 0x354cc8a73165b484993047a5229ea99473dcbd869a2e21251cc725611e9985854b27c1a6a592b26651d6306da6651cc38a695d3924a4c4a9e28ec78bbada1168b8a398e4ac4f8cf95b1b713e3245c94718a62cbc9b153c51d5f2665052711713e23cd318f0a553cbf93319255423cd52da394638db0c74d4a6893a8e54d4b0c7a8e2be51cc797f29ea194d0f619c798b714734c2f9332ba2acb092b1412ba584a38f349d632845dc5fd7916e282378afaa263c57d0916354c2055d312172b48afa960b95e4aea4e2ee56cc58598bb19e4cca595d50c58d4124e3cc7f0c31564f82feaf9a94cc6550916e63cb4884a86574aa96358467c4cd7724e2dcc79694ac3554d08714e31c6a95d2fe144a095315f49c79a8e29618e18663c6d8f3176848872f236cbf89522c17a8662494abe152645411b754c505671410ea728a0a9a4d4424afa8e0c71ca294bc8bb2ba0e6b683b2c2af8671521e6949352ce534a715f252116bf8c7054906254528ad0ea4f8b30c71fc79a4e30e57ca19aa0c90e536d430c22862984191659ca68f318330c57cca9411aa938d32a6b18ca8d32c65544f8e53263dc2cca917654d2b15f179654c399130a69c798b72965545849f15f424a698b109505332842ba2f2a5a5234c4e8d9ad22f2a08cf29a32299a9e2fe2a4b198f054ad25b54f30a2be63d9914b3cc57ca08c326a36cbb89aa9e535731850569b62cc6715253d331090a94cc4397762c336cc98b252678599271861bc7998b0c323cd5081296a9857cc328242547054a1222ca98a98c91b6998d54ac7709f2fe10ea786249aa9e64c5c8a7ae642450d8f31658cb0a522522893306ab32a68bfaa62fea38bb9e61734a56d0f72ac51d2b24d57))))
(k 9 35 0x7b86995f192604549532fa05b5532ec6295f16d50cc695b166b79a90cb554be8de6743dc9f0f729c5b87f116a094704587f0deb689b31627ca38d50975bc4295115a2cc5b8bb1571a6aa8ab9ab0e6354a992f36c2ed5f05d2ae5480912ec971165ed3b1a64bcd795f2aa2dd750379413dc698b709735e57c489550fe5d89d95f2f6a38a3929354cb53c2ecaaa5e604798db2d22cca895b19232c4b879aa62c6c58d0abe28616d2be5da5e948b719334c2aa7b93e22d4128e2e4b09772aeb98b68aa93e13b30658c398852a2c2855c9498a6cc3f89b166b68db53c18aa7916172a385c9571b6324429432de2ad5f16e2be50ca91052da2dd2f1f42762ec5b99d316a097d49c1632ed730fa27c58d8130e1967b88518125cbb86aa8e1963f8a0a4e24e2acb9abe2e64584a46f55c51d3b53429a0bb55d432847295109d2aea38a39a628e1431bcbb2c62ae6994124e214a6a760a7a863792610a4ec25cd327c61c7f14732cc305d44f9ee5ec429a91ca2b4598b7186664ce98b5043f88b172354bb80fed3991196ca89f34a51d572c6097346504658db13eaf94e9684b4699671924a54129e1fc4597730257c5492728e5f84a54f053ccb286675412ce69cbb98b16d4a45c9610a151cbe824d73354f70a3adeab8aa95334660cb185da8230c598b71562f8584a38a7186684949ab2c61cd4328253d5f04eade57cbe8a0996a88c08ab16e5043f9631ee4587b92927c1765b4a096350c27c6a8ab2b67ba5a29e51cd30a3a5a5f8325411b62a4ba8bf13e2dc6a8b910a614a394f12e978b0a4e8481756055f34ab08ab24e64c5b82eaa98bea9a65d5f34232d57126053ca12045c8f32e262d812fa18aab8ab36a6855506454d28e685571ee49d730a3abe3cc939535bc54d9d12750453d290aba1296855d9f32a53cba8b712664cce89f54533))))))
(br 131
(br 137
(k 9 27 0x15f18e36c9c93523ca385f0c515630c518d317263c3148b88b31e4789f98e11e3b84fd330de22cb72ee28e31cdb147282afae616e36c7f051c9396f23c3f84e8ab2dc529421429983fafe5d8998ad122324618a309325c4e92715631c9f0bb18e2b6b797e153504ae9270aa9566292b1412fc5c94326629a1d4c195f0f63145f88751c6997b0932ec929ee4f4678394a98d55cc4f47b845917504c1839ace18a9f86b0b64cc27eb996e558558732e63d8ae94627c56c2ad2533cbd8bb05d9334acad91711613a518b70bb33d470bb1265bc5bcab16e56c638a38bb3dc63d271175ec5052b12b2ce6ac2ad092b658cbd8b722e1eea396f54d811330b751cd32bc4fc314a5a825543789f1765dc27ca6a8e4d451d3309f30cafaa215618327ea9a7a296a08848c754416f2ac959732a2a9aee1564f87bab22dead8a998351c5b42acf72b4224488ae9ee5f84985490e1567b92718e56cb902145f93a354448e54f45c94b2ba1fc2acc557c56c464a6a7a2b49395f0ab1ac3b89130c3dc638bf2b251cd328251cb68a54f46383f13d36cac97d2723dcad9511395bc958479414942857f05e1422786d96f1fc63c6192628e5f97613d2ac4f9412c660c5d892a565ecad8d32bc2ec618a51a62e4ca9831565bd3355c1ee33cab2ae4ac3787f15e31c4982ad410ab4245055710e25cbd94b06795624c55d413569e855a7e109282628ad54428428ccf4955311627c33c9f95f12259cac8ad2828b86796e2c23062bcbf97b2c627c5199e12c33ce526a25c698f70fe998a089f98e4ac488b715a4d4db2826a93d22e2dc3092b27215c328891264fc92867a66584af867a963944b8a3097294568d351c2a433cd509724c568a115e31c4397630ccb)
(br 109
(br 149
(k 7 27 0x2aa494ab93d2de57c3e939286604b686f30e414508a530650cf718a58c2ed4b0fe156c089f2be62c4fcafaa22dea38ad0ab2fc5bc5dcd54f44f4b70f732c2ace75042fa848bf1ee4fcb88d50e62ac3796d2c6654c3ac2316a681527b94b28e848ad17e4943dd6316e4bd5305488492e1a56d16e39cc694d2fa6143a8d514a1aa5d8791422827b8ad4a42745d9862be50527)
(k 9 35 0x16d16d116b690509a21c5b95f2ea30c518a10fead8aab2a2824294729a6285cccb58c314e710925227273a7a1969283f84987f25c56c8b53c51c0fd5b5653f16f60448864828410aca8b9b164d4ce8872b254aa653d3f04f5ec4255d0ab22c51ca794a2b44f86f24a28eb19ee2e63dcbb12913f53cd38e529a28c4fd592da5dcc08bb4b45cc126b98890bf4242ec499522dc6487287d1414245685d96e18e379420a5212499792b269cc513f54d5b2322b692a5e13a1632aa6549e862a4a2be3fb264e4a78529862a6b684fb6e27a4b9a52b29f8b9976ab829e9a8f715f56c5d9424f42f89f17e4bc9fa4e25a2ae498ad99649c3799e1252aaa395b0a9a4abb8ab2de654b69870a327e848bdaba28ea894f15114151d7313d4b412d424b186e26c418533465746a9532a239c8c95529e978a392f1f42a622d7330255c9e98e2a251c528b72ae658c1953196678aba4ea584389112e1d4828ab05f8a54a45044093f0ba4e49489495214aad92f15353cc516f2ae5f4aa95926a574a58c9604488aba8e1935cc4396311625c949ee498638bf2f62444d927146618498f72b409a8c252c4b9511ca1ca62ae62945f926126458ad0a330cbb0f70ab986294b18c08fe2be209761865192713d2ac23c7b93d2528485293e14a9f92f0bb9ee25262842529186b18949772ae58c4fa8e1ee6a8ab5cc31c6f09d2e627a3786913d214424ab0c50d41748b26a5487b84597656823c559764881ee8493d2a42a8c70726643d89115a2946199210a186948fa50809d134a12ec152a0a7a14a2ed290a927a6a96d2a20c312617d6f1464fc4186f0fa22c3f8e513627c528a92442825497e17e2a4ab1291e429431c6a9ee64a5a087252584bb2ba54c558a513631413a5d8a30ae6186191e27c28d3f055a523e8948de13a2ac4d89f2a623c3787d2ba30cbf39c52c4b4bb24e20c4b4bf13627c518ad33d43))
(br 105
(k 9 32 0x949762ed335849495b2841452b0a163c1d8508fa54cac8949721ac4596e212a88508ea1bc16e508f615e638bf12f2666288b92b0ee22cb19512a661ca789594b4fca38a78a78fe26c5189731e50c9586f18ac08a898e2722eca796328e274af17e4989ca7a2964389292b266284ad8bb55c4cc5b89a9250ea26a5097651c5f8c74b4296b99090666e4a88813265743d88b0fe54c79082972488a1829ea18a79722868494226c3585d9561f48f14358cac8b708f24c53d1709cae69f850a561bc28cbf1291352e52d0a39832aa0fcac96118a55c4993f53c3c8910de5f4a985d9164ac4d9171462ad3330c2ac2dd290a10be4cc5798a244cb16d2666045d90924a27e959ee11713c959472ae28ebf86f1392969f85c91718a9786197e286478b715f1225588b92b5b40b953cbb2da52c52d1717e2525b92b122968a3929176314ab8c33325f43d8b72c22ac48824cb922c4d9390f22049d0f712d2964991731c2ba5082adb912e53c1910252c4d8ab94f4cc4e8b754c266c5862d2d2e445d7d038a86cc89fac22861f89131e1e4a9881564147266a798f2ae28ca8aa64fc9594b1ee24425cab1766585d92b11e56ca986312228445cc72bca5)
(br 101
(k 9 31 0x109156a99171162b45b9611094ac6aa7a2123155115355c424bb0a333cc0a964b4a78b1ab22bc2ac4595316e2bcae8bb4e445c5f445d59326354ab94d2c62dc3fa3e2e2a785baa263c4f55f15e9f8638c0a2e2bcc79532ba55cb1ab63dc60d2913f0de2bc3f92d33a27c176959ce62c4ad5b18e55cac94f22e33d4105d8e74a4a58f70de27c969592f2574a79175cc9a8a884988358c728a594625c7b8af29e4a5470c530c1525cc4496e10633caf176244c58654731ce28cc915a6a44f8348cf1ce52c56a8e152328428104d50678829486d10a314a90af15a5d45d8692242dc550af1f44a4971461464f8911531ce64b020679524a4690433143e8951ee3942a85492228c494ad2045ccb08a32fa529171562ba19ea98a306b1e43f88b2e618a0e6b09022a6488a98af3545c4574b399e26cb994d27e7b8578a98a3315470ab1ee528c1aa20de2ac4095a13f23e1acd997b29627cd395628c3f9471164b89a97318a4b47395728e164e50a52ed590e719e6188f82ad1f18aa98a98ae284a787f0c511723e5496e18a7289f055089204cf1460ab254729ce15e2a6584629731ce5486796e5442ac910933542bc9732460c7397619e618a98428e524a30d7d17656839ca98895352942533)
(br 167
(k 8 25 0x19e30caa8b72c2644655832ecc38b8a3212e978e2a526aca58a398334623ca58948c32dc9793f0c35ec3789f192b9816313cc32ecc18279765dc939862ee638d50fe4fcc788728451d1709b3243149f1522666792f2be52d430a599e534b8861ae6ad8458bd86798f2525d8a950c64861ab652c9faae25e30c3b96f28e63c9f89f22e31caf857cbb1223943789728e24cad8af1525ec5b91652d1f02e4af11613c508999862dc5283f10e16e50c3a95f14a21cd198f0ee24c254cf2745c54b0a54bc5cca598b47c8b97627c4793f0a526ce7073a6631d53)
(br 139
(k 8 24 0x9f18e2fc6295f28e04f47cae96935e23cc797b28e2fcaf8e722c2b22785b857ab215a3a89694a2e451ca12ba0fe20d631021166182452d18651c8c9432c2498488558bca96ac9633365fcd7850aaa2969c93d47c2bccab06ac95d2ce2bab7955272534b082084f33c2acaf0a5159274b08d61722e83f14109e61862a5273a662f6b688fb1e31cbb0ad91f2753f016c6a8ada529698727e27c7284995e564d586f4ccb68ab26c09f916998bf27553039a665ecc18912b619c9c95534a574b787b2a651d73)
(br 174
(k 7 22 0x2a2979832ce22cc08c1ac651cbb0af33c4f9ab099a3e5bc2ed572e660cb68c1a4e1fc4489f25ea1822c61a662fc4f85499e266ab85c95e0a69788f39c39c619412ae6ac4fa5215e22c4896f11e33c9786792f19c2bd572ec68c5798311e5bc978cf36e199910f21acd5a6627c9311f31c2ec499361464cc4baa619ea58f7)
(br 97
(k 9 25 0x12d1ce314499531161e4cf0de11628c16c95091172419530d61e44993a11e508adae611e4b8ab94d17d54c9c8ac9352aa54c4e4a316e174399162a64b98347c1566793615b136a994149c2445188b12e6eccd9552c651c5dd7b14226c9f1832de24c13abdab258c4d95b4fc18e188a30ad9462fd390851d44fd270c75bc60c6708b18e2e85199e3222849f93609d18a458911722849f1272be3982748b1425bc938a32664b8508a98a99165c4949352ee67cb79552a2266aba3e57c3384e8a12ae2449aa7e0ce6384ea5a19b47c972ac4b4ab99b1475cc5f89727abd84fca312e2c64d89339cdb98f2c22745190259c2788f2fa5ec238bba8e4d45ed590479422e8cf09d35447ca505f20a1b4b398f10a21c278cf0e623c2154d18f564322cda6a24c23e23a8e21223e3189319e2045d2e409eb78570ab23c4d4e712648894840a3e23c9398e13522c48a725da862ae39c2ec8f89ca52af89e91f22c2943f11f25c2050915754c9694724a2c632473a8216ec384b84e9469f8534bb27e25c929412a62785d82fa8ebd82745da3e39c568a51364a4a094712e9984b8de16d1465d49e8ad14a8f8bb27e5ccb788fa0a505270a392e302738999761bcbb92624e156458a3093a3e424970ee13a968a127c5dc54c9724e5f82754d2aa4e4275532822ee9984e93e2be378ab2452b)
(k 9 29 0x1731cc15e2fc14257992a985b3dc2bc5b94627d4128608fa5e849812eea597b02e5295b4a894312e3dd3f0bb96f1535549e99f31659cb6a8250c4f91f27ec3847c9755c2aa366abaa627d3317728627c4cc4fa824fc8b1414b455c2dd1f27e13a96abe2ae504c598f15f4f49f92d1ee9289289992647ce7094a125b4488b928628e6a850c6a9734252f1612943548b2725342de849812962fc3f96928e28e9e95117d4a45449492533a6049e9470fe308a39162c656c4392929a544545473dd412ae13d504a89472f655ce71a32c24a451c5327a534aa9ce0ee96ac625c5595729656cb997f12f47c478af15912225c508af3326bd7b19b32a25c559b726a5ec274e74943543544eab22b45089732e5fc24cb911e2ac8f9160e72dc4988f0bd9ce679432fe19eab94b2e6c184d4cf13927a929832e25644b4a59160ee22d2911f5342accdafe0ee2849e8b71cea0852c478c2b385695e15e39d7316724a50cb9a5e2e622c55c773965ec9294b0814f45ec55d8b584535dc33c5795129a4f4a08972e6554b08679aa6045ed4709e22c508b99412dc33d6717315624d830810811564e824d472e4458a114d1d45b8aaa8209d33c5497159ce706aa9a94a1223e51c739252aa52c4b85ba1295a665d86782bc64a8250c4d8bea66494ab93d4ac4f899a3e938c7)))))))))
(br 137
(br 143
(br 139
(k 9 31 0xab33ca99632e62e4224b7116354a395e1942254b1a90810de9e9851725cc22c6716e628c28cf2b42a4bf0ee1394fcf310e03898a2bd8b19e16cbd90614a31461062819887194578d514a0e43587989e30aa18b695a12a494528a92fc2b4912ac2be57b3633cbd8b92742bc5b8d52da5a4ae9552a62a45f899a7e51d5b17d1166444385d13e324528d52a632cc396f17e2bcb308b0bf2bc628ea1663f8564ad2e657c799532b65bc2998616d2aa5ec5cab25d49294d18b4f4bb94714b54c2dc733066646595b022d532dcc594310a19c5c9832b615ebe845b323cc65a7e2b6b784893d08b2a42dcaf196998274911422a45c96f1fc9316f0ab32ca1845a7e9d8a18c313732c398cf0fe19ce51390b71663cc2ccc322c4dd6f0e532c56ccf0c31fc7b07314b5c4449772be76cd78af8f6172c98a5b4e2faa696d0bea9acc89ead20a52e57b13d29a2964ccab5bc2fa9989e972495551962be5f4ac9632fe5346cd6f54c2be5d4579554f4a696e09113a9e9aa1721cab7a762ba5a4cc9552fa2bc65a8e1592ac5b95d2ee51c338678ab16d2257d16f5a4224e54e4bb0af18a5cc2d8ac8508732ac5781195210256849992b68750ab27450c8302330c59808d3d1fc204214236644ec9e976055a7eb694358c1845746598a1cc618850822a45c8b30cb60c3f95b1761c89d825a96112c39471061566187f0cb2865d8558ad58cb989e052a969e89e9122142957d10e13d2a49f029956b989e8892e42cc55992176568429aa328499532b6324558d52fcc7)
(br 132
(k 8 27 0x15f58c22d3f2861467b8be93a5bca68a69861569389fab627ebd8614cf2aaa58bb24a0a15f45fcab98313e50c498c936a6443a8ad2f2296928e518a4e8d51a32f64fca5ae6089274518bb2a22846a96e2ee9ba6604e8932aca116e33d3d0aa97633c728d529656cb90b6aee2e4535832be50c9295d5c46381964984e8a120452ccf0c54dc2ec429a524a314ae96e2a53d16f19566c3e8c327e2a45685a24a66d430a1324b883365bd3d5fc498772ea4dcc083a95a5c492aaa0ad555690624a1a7a5a4bcb2a5d55113d2c655cb79c532e52c9b989302342b6865286324449712d22e97258c518f72ae31c4b8c91521942ec458cf1d44e9972a25c47295d2b61ca224b8a96604b4a9a49c4949fab22e65d472afa1566aaa62f229a574a59694f4ce95513d2b2534aaa7e176638b195515e31d3714b3542ed430ad56d47)
(br 146
(k 8 31 0x13b038a8601a471302be8a550c1488108a1d455c619b12ea49c5b95314a674ca8b2316d496f275591850ca3b813ebe94b27631ca9ab217465a8e30a51c6109d8eac68296be8c3196725593322dcc68acade99869c5f45ca865ec9985faa61d450d8b2deac8a12d2bc93f0bf05d8c91525fad232cc497f27662c5a4ad056abec08bc9811222f6cb8a18f62d2309835f41eebc9811965fcc58811424ec56aba27ed482a54361427d471852f254d5906114a1d47b8af09a615a113b15632cc74d41c4c507b8f67143dd6f176af87338673c6597533e6ac5b97f1db50cc9953574ca84f8f72442e45baf660c9393327e1ca61d4b15d122654b88c933624cc894b38a61cc7ac62be3255714b31c08b57c578b71e65c4c1af2a39994f41e64ec9d2c67249f95716e324c88a1296316a38cea6a296da95d17d6845c49d98e3149ea721721847b8bb29651cab93915a1e4428a131a174be88118e04b956569531d555)
(k 9 30 0x5454b1eebf93b2f6276c38b9aea276c99431531534ec4f8cb57c2863d9895f454d5713b53431655a4e2aa4f49a9e624e5449e88129a1265194b2da314b70c717d51d390abaa657c548af2da36a4f4c515355431585050ca52be9d9961565986297e276a39770b9276798a58af95e5ba6e18a08528d3b33a50c9c9b51734d4aa947028ca508260cab9470f631cc8885315850e218a3c8a999716d4eca909b853457b0a9d9125549a95332c598639472ae3b827ca33262bcab98d2aa1fc379712722cca689710e2a43889328e5f85f89314632cf3044a6a214910f30c75cca10af0cb5ec4dd4b2b64e4a696e3e8328af0ee2fc6bcc1972146488753546786a55f15a0b73362b4ab27e22cab8c288b2e26049f99b56cce99718513f2ea674aeaee13a9c8616a4565795f49e85d848ab6574549855545cc2ad5f3541aa5d84b0c6dd8afaf609757c6789d60c19e558d527c2ac27a6ab0665856cab5bc2dca6a960c9172be8bb62c5744f45742e464b164895b0a3354628b78ceb98baabe2de574ad8bb16627829b262be658bd8de71419d8319e9d8298aa96e57d374cc176408a30fe25c9aa7a5ccde8912b2296534999bd2ae498cf2e431c790a33242947d0529022989e98a254294488a597220c5d9aa08128c48850cb92eca113f0a12ecb713d1aa33d3913b2665f4aa95b2be5985d88b08b08e629392b2558664d518e2ec2e8e52f2245850c727e01890628c3c8a516e1ac59b2208e5ca7a51c0e852d731aa6c4ad8cf4e41c5591914ccbe93a07d1ca298911725f44ecc719e1dc3c87f1162849f0ab0a32e42dc5284b97227cb78f31561261fca3274bf0c90f21461fc9f09a1d461cd398e54cad0d526627aa98e532cc3))))
(br 123
(br 132
(k 8 25 0x14d0d5214c497f302684ac95d1375f432d4d12b354a895606f57ca6aea2e6b88b7a86a9933029aafb1a64cd392b26e54499ae62cccb8bf0378932ad3d5042745593e1aa30a554928b32564cca696f2acadaae0cdabe494a894129a24ced8b33966acab1764ac87027e65abe5fd7332e2b4c28afac24942ad3308950c4dd2b60c0932ae605532825592b5dc354a69430f6574bc93d24a314af95b08f2bc4f9571a6a38b48114628d52acbe8871662bc314c91222b49299615e2d82b4af1ec27a55a4e1965d8c7ab65dc2e54733c2b4b089d17656c939472865dcb995714721d9d)
(br 146
(k 7 30 0x33d352864fc7992b2ee55c2945d96f2949995b12eaf8b095b4d45188f0bb24c7984e99e14ac682b56f6842ad8731e156578790ab2449fa761766986796627c564bf13b31457cad88f0de13cc18912ae314ac84895e6045f8acac22ae9592709d4fc999992325f4aa9722de3cc28c5799e32c628bf0af24c2751913b23c2e55509f14a508418811a632d5751c0a92953b13b27c50852afa6549f95531c3cc678cb13d4ed41)
(k 9 26 0x5796f10a5543aaa64d4a897717226eab94d13e5ec6994318f2862a2c498d143326d095929a24c60c852ae14a3153917365c314750753cc34d354ec24c2e4afa76a38b98af17e2cca194d28e3cd5b0791726a84ed611962e49b8a9ae6508578a11ec142a99471e69382724d45089aabe20455c8f2ac43aa627c4dc43a8e2aead8a9af61de156628751462b4a3828cb9142584b48bb0ef23ca515e15e2b49f26a1de28c4798e2e62e4934ec0af35469abe5f4518ad0e65846394d11e67cbf8b315224ccb0afaa651ca6a4e12613e4b8ab0ea28c599e6458cf13b02a97e050946a9ae618a9d9192ac698b309d8d52acbd9992aa2ec498558ac9765ec55c9ca7623c23d7710e4fc9387f54c4ecd30af2cc8b13b1372a64fc66cbf2acba8bb0a6639735cd532be5e42793f32e3e9750ba2042f8c70bb21c4997d0fe65814cab04f5374eca31264ac5f8b32fa4f82cc9b8d53244e89f17e254f30931a119213b23d8f15357c959562ec27a9d92b2fa1ec5f055992798b30fe3bc2ba2a2959262ecad97e1262ac3bcbb3665f4648b32fe1fc5f98e308438a91763145cc4398135457c8c94a27d470c51aa6782a4bb06049393b54d5f17656c958932ac554cf1a65f47785298e1fc4f84997e0e62d26749d8f31525589f0a933ca38428a527432cc72bc11e4f4ab95650c3f8ef19e65cd48ab94d0fa22d190ab27454d2b12b49cbb89d98e196a389f0a534c5f98a1760ca2aeceaa665ca384885795220c3248b3cc3f97710227a4388f13e3bc4dcc09272ba5f89e83895e678a398e6a8de09eaa658d8f26e5542fd7f33a1849f9830fa50cada6aa084ac9309f4ecad8b09564d4a091916115927627ea0956af8958b9276d584ecc567419249aae276378584ab13b09e3153f32c24c558b90c266cbb99d5f414255a6e0ab57c675830c266cbb8b92b64eccf0b90de1dca39a62cd33)))
(br 103
(k 9 29 0x9995128652c2ac7710a24c276b7a4a1bc24457b1e5e4849530db023d255bc275390bb5853b34e6642e461b1e2668486dafa56c2ed630999b693892aa613e424d551c4cc618ad93b2c61b699a8ece828c245253069d855a1236c99a7e0beb024e8970ae5ecaf8d51564248c89f95b4ec59d2717e24e9ea822de0ab4ccac95328ec087f2a24fc3094b4dc13724e6ac4aade4f4a095e51c56d632f616e9997f32650c478c3099afa5043a8579aa1564a85bb2215ab48558af286498a9aaa2fcbb147356a589ea7e1763fa2e0af16108923254a7e394224ad2ac324b096d2bcc48559221944095d2966845482d0ba314575795649d9354dc33a4b83fa6e478a08c21562123faa615d2a4408613542049997613f4ecd595331e65c9a9a12f25182b472a7e45c9d8584b893b63d25282254618d50de2765d93312e9e8ac8ad16e6044f4a31221ca5d83795e26e8b840986a38518910f2214424891352544b94d32a192628bb544cb)
(br 98
(br 95
(k 6 19 0x1088915e33a3c93724c6e53d1bc648db0ce2dc2d89f2e215e8b849a8e16424c79186354310b7926388a092510e2dcaf95918645ca509a18423ca9)
(br 101
(k 8 29 0x8b0a993d52ca90de5bc338931121c43c94a1169f8929b6604aa94d08b5642a47d31c1f4850b7a4a1f4b988929a4b8731251fc728494a919219ca30c709f139295171462543f92512e23c3995e15e4fc448a13024dca69950af91667c4b95326e19c9f8a315e2962a5792943ea82087354639760af55c9f8508bb354b705b1a627ca194129a5544a9691b658caf95730649431c69881284ab0ab12a214438930ba2ae6d87f14127c5d85d96e1e50906aa7a3068493929a9589f98609f22c9b8930c225c728d313b28c2bcbb0d512c3988b9560a327a6a84b0972ad5f045abe2eca3861096194398931025b86a98630e51c4ec8b0fe6645b9b699823cc70fe24c728c31462ec5b8af2de266a68950a50a23c84dc5586231cb79590a22a61690922551)
(br 157
(k 8 17 0x1730c713eae8a8a8254ca32a229a4298115d51c2bd5f2242b6ae9aa2e65759d16d16950c5313930c50cb7a322de2de9fa56256505250c72de2bcab95f17f5b5370c72de30cca8d526e2e4ce9250a6508478324852bc6d89714622c6189f1692eab489728221525296624c29372da2eaaeaae14a5bcc395b15e28d5f0929722eaae93713745d47049ade45ca09de0b92942945b0de1de409a69e82ee9eaae45cac88bae62de6d857abe28c5653f15151c4e56715f49533)
(k 9 25 0x56d471b62ac36c8b0a91cc728c32561ec5b89f831a8e5185183f2b623c52cc731e36c3d92b54c11ea39761de45c4dcc71bc12656cb78d523231ca9842a7a5585592a1e4a38a38a98a39b6498dca7a13d2ac9c85d31625ca3a660b4a908490a324b915b27a109215532be3a8638a095621ca509d1563d85d8a5156618564a389718e3242c8e52a2224db1862945c93e13f214998bb0fe27c448b914a5b8d355c53451c51d7331e57409ea3ade31ca19390535049baaa28e13e424999722dc5053707f157424db1575742e5714f45046194726e5a49c95d302a98672e55716e22c6a8632c64cd3d1411fcb38a0ad22e6b789fae21125049eaaa57451ca0b02bc89987f0c30ba1fc8b1a62ec5ba2e3324aca09553029286d89f2824fcc79370c745c5ccb70fe0656d1532de2828491718e22e49c5b4812ae4ac3fa7a22e5bc518b72a657c3f8823555b0b398e28e22e51cc75cc45d332565285052b28ece9420d55045355b2a222456d8b1725bc225590fe0624e4ad93d18e1268493751cce84fcab2822de4992b32e6749b939045926c296d0a095631cd296f2725c53d1a6c18a3a322be4cd5d07516f4ac559571425e44ac22d4760c8c855aba256d589c96e5ec6993e12631d2508b05b956575572721fccb98f10956c544bb16946455c6f13d49455d2b33a49c23c5d93951c51c9b9462de28e4f493146674ad9271ec51c51cb7605530a98b9ab64dca386b181504c79837442dc9e97627c2ec7b0b71aa3f83fa320931769e9593024ddb711967469cd345caf))))
(br 93
(br 163
(k 8 20 0x4e84e90e45c4793b04eb0a23caf24d6121cae85122e504849521d4604618a58a914a4991767c34e3a8ab95221c8baa615e1aa4249d1341c49e95a22e274c72a2152408c08478ef2de4245792b06927456b4e24436d391ca0ba5294218e3bc3f95715e2fc519590d26144ec508af1b64e84894109a185392a22045b8ad0c42745087b0ca204ae84b8ea11e4986f27613b274a50be94a8b94113b31c2fd5315721c890c31422de5288937a14a5ccc08c72ae2b447885146554a69de24a1f87f0472fc45caf2e46145484ecd5204b78b7a2e1462a48f0b72b45bd2515131ccb)
(k 9 34 0x15127a16d4ecbc9552b627a6a4778b70ef0a157ca52b26b4ce98129a5f4ad94b57c4e87311e1d45b8c3156354b494d2e65c4ce9a92aa5f4acb2aa0854c8c8854f4d59712aa1ccbc8a9a82564a697d57557028452b2a52c488adaae1753b2aa564cc8e52a61fd6f05b55727a504c198656d2b2122de2f60a557d530ba27a638619721de5589eade16e399712faab95533a604aca4a0931695bca59594ed1715728252cbe8a516e54cac9174e413b4f56f33e664bc9411a658cc09514d430c141354b78a09b65753d55c8499d2a6564c091749c54c4585295112a4992b152354b79272b66049a97e0a50d52ad3d1de19c56d3b11e11e4946a8f62e42e96f2fa1162e44a8570e6354b192624e5b817e63cae99f0ce6146aaae3bc5ba7a144be9712debc9552b2276294af8b724e504b1a2e2822b693a7213b2deafa561de54d510a0a4e8485049297b57c6d94d33a604499512de4ed352bc24a1a68b96f01d1aa34d3b15724c9aa7a4246399624a55c778a0a762ae6a9352f22be93909196b382c26d9592deab8b90ae30c378ac813a558a936c4ec5f25660c598be9421fc6189db221b6578a68baab84a8acaae494aa96e1915345c8c30ba56cbd8a52aa4f49d9995cca0abe16f2acbe9a7186b386d8c30af2dd3513d286cd85093b1571bd1229d92736c2146d8ae1424ec3f1571cc1b650afa2bc28457caf14b564ce857b365b89ab162765c9413bc3bc5286f1590fc2b8b724c504be8b096e8b8b98b184f48f36c6192b55c8b9aa2762e64eca08d3256ab93516e2c23545c94b142256dc99b2b62c29d97b57c4ecb9b3a59d770b715f60c3985712612c3f95132d33))
(br 153
(k 9 30 0x5b8a39462828bae61fc5dd572de2a22e53b0c90a3972544a59390ce17c5693728c910ad36c598aa94111718314723c929924283f15b4e44f49daae28e519351475e42b46a8ea10ace9512ba06745c730fe3065b845966578b08a31de674329392964dca19571b62ac1f8731664b8144c92ba61cb78670de23c45c7307e2ac4b87f1665441bcad32c27c5bd3b1b62cce51832ba2149c98112e0fc8b9411de55cc318128264c6a85710251c4f94b12e0a09424dc7311251c618911442b4750ee16c418619460c35f43a89732a498848a230c4a87733652c518a39262ae284812dc1cc690ea2449f8832de25d4d15f15a5c49b8d50ea2844b91632a5346a9520b8986b9b3a0d626a398a911627c2d96f26e52c4b8830ea16e5185a0e617c5786f24a50ca893d0a14d44fd413162be9b8399aa25c9c96f13e24cab05095a2dc1592149e97555cab0ab1dc27c4d45124c2a5470ab9564b84dcdb1263a851ca128c55c4489f1461563b94a1572e65044fd3536c615471064ac5b8e89465785586db06929920d55cc1ac9311627c27cc307f52d170ad93f14a4dcac96e2bcd306dabe03f8aa494b7212509ab33a27cb79590a51e4488af1a624c2bcef1461429a99b22e5988b93514a5c84f8518a095e08e184519562e45ec6f3244d455d3d16f28cc30b78b93249e96122423d1714d4e427c9c98738a12ec189115e0a66a94136c15aab93922e28cb30b311930cd34ec9d)
(k 8 26 0x56cb78c745ca58973065dc3d89f96e14d24c9c94615e9b96311757c6984a88b9aa2e49c8e528445da125649d7324a2e64dcad94b50429ab99b614126eb99254d41869f9de2822722a4b7a2e1b692844a12a38534db17517eaf8ba9866147285ba4a2e42bebca6e4e4b084946b0fe6ac728d529a2e44589314152cb687298642553092b2a21293ade28249c578a51275d4f303f916424ba9691a69595b0a50ea354c28b9296142618d30a24e47994d51d5712b025c9f10a5bd572969296d175504489b10a5aaec38929472bc3253709f2f68b89294628e6988b96f2253b)))))))
(br 139
(br 121
(k 8 25 0x9f82e56d12663cb0a9650cae9472c649cb795b09385ca8e54c56d2d4f4af13914a214ae95930258cb795b4dcaa8a90b193a5dc9389115e5d46a8a9a7a52c9797d272534aeaee58cac9912ce584aa8a932428e9694b464a18b94cc2b64e85395e9289e8459565549b89f1120e65c8b314e172578bf39c324488ad14a24c5c84fcab172494c59521124f84997e2049b8d50bf0d54e4c09932de20c15a27a662e49d0c913a3a8648a929c5d4458c91ac3241acb727e3f8b313327a6187b47c23e54ca914e2669b92515934c3094b1aa6580f26993f2945683087328458d331aa39c5bcaf0af32c2de57ab62662bcbb9521aa2dc568b92ba2951f0b749d29)
(br 105
(k 8 26 0x139052a7627a5093f0da2543f89d31429427aa1a72574a71662fc4ec338ef0fe2fcbb13f4ecaf8ef0fe2cc2ec9e9422e891102274b195d2f2bf89c8bb1a414a3bd3b1c44f4770b696929a554b19592a65da5a27655854d3d27e29c5c8530e65792f13d03794a29ea389b31c1e53f13d5e43685295e27e4989512214a51ca58934dc59853d3d2ec3999613b04f314618b317e2bc488712943145cd3d4e427a6287f25a2cd4b2c65f4398ab27c52c4f4969765b82954b1430b9a9ea58bf27e286bb8bb4f427d870bf1a4ce852b022e6778615375f416161462cef64c4d8b732a5745d9875b414b5f57358c16e2743f8bb4f4771531372952d0b728612a659ca15657a5215f1de564a527e4bcce95505327c5b85b95e1166189b9362ba52d190ee2ba4e4a59962ec2852d1774f459c565614ed33)
(br 101
(k 9 32 0x1832ec1aa31c22d5f1ca529610c723c4a89b12639c21c9f50c2be62a7e11f2c29d93d56c47cc90c395f47cad16e30c5983946f1264fcc389f23e35461ade0d52ec5699e17623caf021a3e76c3597b2de27ac98c31662444fccf2ac61c9c97b29e56cb78c314354c5b9595cc47c23c4f86296f25a9d8ad15e2cc3598e33c2995f4dc2324dcc719e5ec47c57d3713e354378e715633c9d8b350c618af29c0c5106ac89d8548de20cad926638d53563245b8cf2f62445d86395e54c61a8e2fa11652a520d51862ad7b36e2b2638c91cc4b49493960cae9ab32a59caf81425d8a567c67aa63123389f0a55bc2a68491e116598c32e62da4252d2769e89eaaa1ca4254315308147c852fa17633d61153116928a396128647d8713d2825cc9d94f23e50c4fa320812ecd50cf043a3e5d8c30f23944f86711e488ab0932861cc6a84999e27c9494f0da2dd3702942094f2b249a3e51c4d8830be4b44f88f03288f61c22c9f2b253c5d98a1cc47cad18f4a46a98e18e2ac678d78aa947276c1818863942b69253142a5291ca2b431c730c750433c9116e30d3f52c23c33c2b4528c913e47d59106578611662dc9e8529020a9204c5186152214c8884ae64e45055d2ac4fc5788f9569d8b093724c1745394d27a1a45b8b314a328548af244584ac88f2fa5544f50915e5d8394618bb565430af2ea33c568569ca25465c2a47385695617426a6e5755911f16e5d89b89ba12c087293d17640842a3230c214c91cc2ec8f8579414dca39433421cc8c9aa4a533)
(br 155
(k 4 7 0x931728f93d1fc4f8cf16f39c968af)
(br 97
(k 9 29 0x11e29a27d2704193e64c5583f31cc3a7a58c298cf13d049942354408b92b24783f14f19c5bccf08f49c3bca39161726296316356cbb14f47c23eb79ca04d51c4091923e56cc384ea4e154274c715358c0ae4e8f21592741dd631264889b13d093296564ef19c2744785d0f2678294a395b14e58d1f0ba728f61de5f4b694f4a4c1845ae25dca995f2b68f8d0b6e6744649e9ce13d47d870f21024f4ada4e045a7a23e9488152cd089b3362ac53ae609e94a93a761ca29c6791f17411f58cbb27219c3c9531caac88f93d3243bc49c9d94a17c4f95333e31e678731922fc52c930cf5e4c09592fa58d7b16114208313cbb51c2e69e892863d6d2ea51c84a7a10a9d84e9aa306be9533328f8528931769495b13b23c53d2711f11f2aca731d4313d15a1664e89518727c22c9114e3142ed470bb39458cc389d11e54cd594724cb084ea3230ece8a792930e5858119e3a6ad8bf13649c7f0b684583fadaa589c9923068c97b14e26d4325a28422cbe9614941165caf256c62c2e54b0d656410ea193a54c3f95b2be5049698e14322c428cf2b6354539225bca3831d3b23d3f16e27613d2ec489de59c9f85da860a73947f16727ad589ea720e72ecba94d0ba4e44db0227c2ce9ea5a1de4ec96b3a073aee49d3d2a6574b19472b211e8c98113e6744daf209d4f55b035abe0ce7796f27e29c2dae611e0beb025d99d19227c9fa8650857d3d1921de8c9912524fc4f87e25a5b8a58e516e2b24b4ba94d32654c9d47c5bc2e47384125256cae94d0ad2ec24d3d0ba2fa50a860f21f83399229639c8f11f35419c56d934b449c29d1f2dc7311f11f1ce4b53d55533)
(k 9 27 0x30615e2753d1364bc29d190ad94ecc94109d09d2e4650d513aba85c9221923a89789c96e2949509e9725844d88f9aaaa84f8d5102bf8b08b91aaa186784893a1acab15f16150c67a32be86b15a574a69391421729e873ade25ea98204cf0de2b4ab2fe23c59cb70e752c6a86a85ba8252cc08a5ab2614a6a5a2ea50cb1ab61deaa8628ac86f18ac28c29261d42e8c294a17d56519065093204d795f3365fd971592c65b857597093555530cf14e5c45495f04624c488651722dc4e95a1565653918535457cae98b2aa2dd3d47d25166274cd94b1065ecd196334e2b22ded986791920a5355347c54d430e734250d8314218556ca09832a66288f96f63c41473ac22ce998c7843aa6584394b08951526784718f2fe1ecc88e7166b794f4f42042bccf1742ac4f56125e13a5982752f24c47c2cd3d2c2574b914b232b1849d5b50c2b28f8af0ad0f65c4b095d4f447d6329650c2b28fa5e56c93aa65288f88f95665c4d9832865842953d24e27a37849a9e23cc709e94a14a8f92d15e6aa765d86793318e5bc5bc8fac628447c99a96424af8b708f4b44649e91f2be578a592654c5fa8e24e9493f))))))
(br 130
(br 123
(k 9 28 0x544a087b1de22c5d95b1271612b21565856f126504638558c72b525252354649874ec4ecd314342449d3f15b55c2bd4f12f54caa8cb09294f2829d85798a57c3148b1aa126538ad28e15e518730fe2a614f1ec2b9965cc63aa6578a98c218e538579aa18ead85053b27454c9115318122cc397f24e29451851a76244ad07b29e5044d86387d284bc8d513a2456316349458ca9831a76628568a327ea19b60db32cb30c518e5e45393e4bc196a789d14627c4d9250cb56c5990912a678bf17216761ca99552c6544bc8ab10a2c2ae89dae64fc4a87f13615a658b30931924e8acaae14e488bf28233cf34dc0a72944989115e284352ae9122741f4a9956494224c90932b44bc774ec5f84ed5d2524bc6a8574b94dc4ec9d0a75342b54324a24a5f9e612532c5755b2cc20ca18c953c2e453957336554b495115e2ccb892931e57c6a9352ee31c9785cab62eca7af224a17eae93e4fc84a3e142554a388b06d9469d8a72ae50c4986297234c4ecf31615f458d710b7a82978b304098aa98ab9414a42bc24a4092915e529630ad2cc4989d1222525c92f53c2bca09aa2de4a4a791f28e5f85cc498b32ce50c6589728e4a41bc5585d10a28c69aa62fc605252d2a09610a52e46a9760971370a658c399b62cc5c8bf53cc919333a29c6f286275411462b4599610fe3bcb38c915353c5c9370db15ea395717e47c9f89f0bb4bc69a120d5504c286a94e19220848a32122c68a08e21e454c891411a4315611415b43cc4f8ab2e4a397d5352b)
(br 101
(k 4 13 0x1025d8d31aa2bc678ad19256c34d2918a36c6394f)
(br 119
(k 9 31 0xd312b1865d8ce55c5395926a5fcae88b29e2dcc39261e448897aaa1a69f87f1660499855852b2d225eb6895a9e16d4ac5d93f4eca09352ba9497909f14a5dca587729e4ec478d519220cb1a8e24a1b628e9d855ab652c3b97626c36d4f2322b61b65da5618664853d292cc56d2f49c2561b6a39411634ecbb1562cca793f12e4284e42da948a5a82212a387f2844e44512f2deb18534ac3147d1160fe4285d8849b6564a7166256699792ba4649392528c4645389318653cbc96f1662824a4a78b314e24e6193f50c53c972aa252979ce282176a38a72ba53c6497916634cb195e1434ed510578931a65c96d2b24d49d92527258c5594b2822dc9f951166256619e60ad9612ac928f34aca8a6e1b6119274f333c2740a12b4bb27e5548c84ea561a756c4295f176519864bca397b0c3494122618b90f251cad88529a4fc45a760a33ccb315f05695929a56cc350c8c85da564bca89472762256314324a4b85692b2524ec5d97b11225d4b0672f665c598224bb5bcc394b0fe25cab89f0e61dc8c97d1aa3cd5d13b12b29c928c5176578a38ac9352aa4944b8b31465b4aea86354299192a22bd791431694a4a694725e8485ca6e8f830d2724a58c9f97725e59cbc941252584a395b2aa1cc9c89da9e4dcc7)
(k 8 34 0x14612e424af92714e494378a52b24ec338a31024d49d1128f89b26e4bca382749c8d52722dd872bcb39552ae5743fa8e24a979952f254c55893a6e58ca593f2b630c2e41aa24cb951ca695514d2aca99430ab2dc2b53f17b56c5bd2b06494eab8bc8fe13b18b2b49d142156298411574ac3b9868f8a98932aa534b39370c358c9c9430fe56ca596607f15529a51c94849aba51a3e50c4b89b2564e4bf147504146538ab97214e578731362ac9c893a5254cb195b27e52c5f91212615e5395b2865e46193f28252d513cc0af3252717e6d85b9292ea5b4b0955272574a088f13e29c528891025e49b92f136544559473144ec30d2931e54c30d6f1595fc4d8890fe464b095508fa56194b089b1022254330629c30d5117e2bcb3957272276a394125e5e48482052536cbb04fcbda3e574a092517b4bc49c9b1b624aa59e6146558939ca2eccf18e12f2e4d3))))
(br 140
(br 123
(k 9 33 0x19eac8a72864f4a39b65684995e5044dcc91372a64787502bcdb1962a553122505750db10a4953f03a95f0812ccab86f4dca509696132a5745396d4dcb99772c6504b88af26c0e6af98e29e286658f60db2b487060d3736c9f29a25a4cc4b89115e33cb79ab31e55c4cd534bc5f825c4399628c3188311616c53cc71361d4564ba93d27e28c4399e2143e87b14e2fca689f25e2bcc51572745c8bd87718a10e658bf34c504b196f2ce5e4638a72ae2fcc589bab22a626ec198f2de5fcc59961b667867966282978aca4a2ba4bcb793f0ee4b56d29a5582b24fc579562744f87529e998bb9161eca6a3e18e1b6a99760af0c553cb38a317e47c9baa655cb49611414bc36d4d0ab22c2eea991f4cc4bc9f30a4944cd2d0a551d2b1371534cc9f93d28e64c3388f25e50d2700de52aa62751f2ae26c9584bb0a126a385292b2de24ca395e19223e99a5e0c92147d0bb8af30299a5a15e6582ad591a1294b69692c2548ae85794a59865a4a1161969292733c1529b899aa65b43e8a313a5dc979275e418d574852c254c67a9a1562a6648855042e4d312b2fcf3)
(br 121
(k 9 30 0x286678a683a95313b5d4a199e52cb9867aae60c1d492a7a156ca8b749c4955d0bf5e419e9da6e13a3f89e8ee19e968cb1472962749311218724a938932142ea5e53d29429d510a99466184b4b72fa09d4eca51222ac2dce709d2bc25ca58b0a762bc9693d2824984b49e9aa494328ad0fa24474c6d97b5f45d4c097d2ae2bc5587d1225389693d122d685bc936545d4275813061f4968910cade892b222762dce704708f2bca509bb1a2e852893224c90a90b7274738ad14a29c7f13b25a24a4e89d99239c328b711255ccf1751444995125a574a193d32a1044899252c9b88513e0626a87d14a18439c4e92e1c4274791023a813a9da4a2b45b8a50e629c55852aae1466a87f0ee4b41e54319f25cc313719e1849e88927665a662762bc295470b93bca092f09d1d4398bf34c14e24c5cb0228e29ce71aa55cc29732d232c9794b25a4ec36d4d2a25b52b04e8b910a1f4b693d2ba5388b32a224488ad1564dcd29530856144dc6a9531962bca50ac98515a4295f2862743553d1594b4b88a894313aba82bd514ec4eccf0a19923a8ae9592f233d2f256998274a30fe694ab98131613a4b8ab09d244ae8ad19213a5c8cb30d1f)
(k 9 27 0x528378ac9531595f5330a510e29ca92d214ab685caba4b4a69472ec5f828d330fe61c3d94d28e4f41ed4330c54c5197d22c294c918b0c3664a99871335746487915227c3e88b31458c9994d4ac4ac72a7e14d314558628ab0e24fc448b328e24c618a3294648a732c33a50d334dc4949584085d98a12247cb90ab15e5186f0fe176678678ea23d330bf51c4cc6791f14323ed396d11f644bc8a3a7a6184f44b89b2de2bcbb0e633c9b88f13a14a278b353c2e8244c314a3c82ac3f91f4cc9e95d13b1eca68cf0fa53c4789b09e95628caf17e4485993e1765049b93f2b22cca689b13351cb70c318a4dcb78891466485d84fa6629e5b89717e2cc6184cd5f1fc9b8548f2244578c92da5342ed3d1466da4e28252c18e9297d2ce504a7a8e24eb78ab94730c93963296534d897d2ec548af2de35449d2530e15e518a396e28e698b096f24a34c54b2a2a29785da82959372f212f35452d8b332176be8c313b49c5655d26e58427693a8e26ea08968af2ba4dcb09361264ecdb0c312f2ecbe8a31b62bcae93716e24c969712be928be9a624e95a6624e2de1729395728e36ca79374eccc8d34f4ef)))
(br 105
(k 5 17 0x2ae3dc6386f2b22563b9530f251c1e4c317e2cc3dc54c932e42e4910b91de27d2d08f32c578b7)
(br 123
(k 9 34 0x15930a9b8d518a56c9686a9514cca094d27a64c478a32fe2cc584812b24fcab0ad1aa4f4cf0a31d45849d09316625c578ad25463827a6491f4ccb794f27e5b42e9a12ba62aa623e9384acd54a42049b094a569781d4ca92f35a58cab25a5d4be9771aa15315e558979463bc3f8a75044f4b92e253c9f8bf136c7832a628ad2de5f4baaa64b4539511665c454d412523542585d13653c498bf1ec24c5d4c992f2acd796117e59c2e94f2ec354368c527a25e47cab27e4a487032d37565250cb25260cbc9612da5749e9852aa1d4a695b0f64949f95918a2fc4d92726e4cd43059a564f81792a43b8c52ac5695929e684a19294cc33d2512a1612e653ca18814ccd525e1922e86324e63c3a87b10e27d5f0af25aa38504578a7054ccb13a0fd411de69c4f8a32ac5046590e15e3a9470a129e2bcbb1412cc5c4a8a5e4a52b12b494324969472b22f256d53302152a78a999e2c2a182149d27a77854a4a4a5331252be4f46a8c519e54d2714331cdb)
(k 9 30 0x30cb7a868f8156ac99d09350c9f94f47c5f551159554ba8812c223c578c31721869ea661d4214729b619e53d2505098f47c548b91b6574bea5223e6489e8b0a4a5d4498a719e14349cb915e23c648a92aa4dd4716d09d50cae95928e33ca789133a324bea820bea4a5ccb793f28e55c3a92d2825353312a26c479292da59ca79374bc1612de4f4b8a4a51caf94d12f2e494a6613d152a192a24a6292d0530a68c312a4e8afab250c6293d06193a4f56f4cca392947c2b68fa7e23e9b86185bc54a5257c24d3d29e55c4f927296b68caa82324429471714944957d25a9584ad6f195142b097d172ba85c84f98a33c5085c9ce324970b712923e5fc479671665d9252b651caf093a522ac41ada2cc6188b27e584ac94729e575731922440a14a4a3a5656c329810ea5649d1024cca697d15727a565250c324a7385585098aba8b7a5a12b494af1292b6479b6055a82654b892d2ae47cbe8b94ac598cf11e535550af95a639de12627a30cbb05d87512a8f91221c2ed25133194479290a933c50c9d0ab2dc4f44f5332b25f4b30b6a3e64823e549512ec948cf13a51c7713d5cc57851a6e1862ed6113613a6d836d4f4bd53)))))))))),
(br 119
(br 143
(br 97
(k 8 29 0x9d0ea5440b790258cab4ecab9551469e8acb3213aa68aca7e1174ec8b9762dc5a95929a55c2dd4b2e25542bcaba264fc3f8c75bc518a62debc831cad0de2dc648c51262085aa8e2849681ccbb18a2ba509714a427628d3d32a5b44894d25231c3155520a2d4b90a395abe83249d2a22e44ed3d29a998899471265f4969630bb4cc9f96d14e14c3c85c9220914ec998a728e5789d98e29622d5707b0b544c810b91562bc9f1714a411e5d8932c620c638ab1cc2e4b70ab28c7716d27a244b89332c628ca589daa25d42e50514b51c5a8a3aaa49c96a562761bc2e94b2ae31e4e94716a61c51d5527e2ce998408fe16649851d572bc1769e96e24e2ac95afa16e316a3a5a2aa31d05047af21ec3b975147764c284f8e24141c4952da13a1d4408452b45e55518aac8a58af4a4e3)
(k 9 34 0x4f82ba528a70de9d9292a22264f8b7ab224c5b89ea665d8579c61c64389e92951c51c4a53d4ac2bd3715d5a44147185da8eaa8578c099d252614a896d20a448a51554acb48a71f42b61ccb68a31064b4a693d25e5d8d3852a364dc9f829c5a9372e21ed3b50cab13b176898579c65540bb58c9f96e4ed4731c2265b92b2de62c9693729656ca193329a57c9791727629c4f8948c746c7908d93710a2d45594a27caa8a115a2dcb30ab2949496911e6642e8a70fe184a88aeae22844e8a8a665d8870a94ac5d52f0a551c2e25d98e2dc20a3289f674bc84ad052a24dc9e8a110245d6d2fa2145a89e92b23638c4088d2faaa8ad25a534b91220b92762aaa698b2fa274238652be8989d98e4bca394b0c50b34ccb7018b2224abda361132bc9e93e2d64ec9f9272964cca38ee20a9585d0772562becb94b0de0a756d7327a1fc5554725e2dc418528cc9723144188995e2dcab091104554a892f5f44ac8993310a3482a2aa9724085589d8d26382e55d2aa8d9766485989126e16e5341463996a554648c524a8d89ba4e236348cb8ee2665c93f25a51c24a8d94d4ec2cd290a331c5dc9d9371922cc9292924e4fcac92d13e20caa9564f452ca896b29a57cb49972ba51c9d8998ad2e4559992aa4f48da2632e44c9b93f28e4f43b883116438348891666cc5694724e2e45ad9d16331c59c9ba7612ec389da360d24152907b12252cb59462b21a4ab38ccf))
(br 157
(br 146
(k 7 22 0xab49c49cb19755bc19e59d6f56449d8d06951c698bb2d230c8995f11e9e89394b38c50850a8e34cb3ac20a5ac2d9a661762de8998e0712744486da0a2859d0559c650d2b1471695bc5853318eb8895a6e1c64ac36c23cbb584315132e21a699852ade28e678718d34dc26e7188f2bc2ecad0ad31cf70c31ee4cd2d0678bb10636d6115e31c698a51220d299a360d34dd2f)
(k 9 30 0x50d6f13e15d504f727e2ea2e6a1aa21775052b14357c678b88ae91b1c66b4c1b224accda9e2de54460d952c6b48a7a662e6a382a25a5753a25c5912822355b12b1511ee33c99a82e085bd9535a2acce9132b613c65c7187526644c5597127e56d730caad22d2b98852b6a8869312b08236afa9e6bcb492f12a2d410662a56674a0b522e62c2282336af8b091ea8aea6543499d6345745754332ae2851cc552c1471ee95aea2822c651d6150c3498d12a56c9795126631d051712ba2e2574ada8618ace95f2364cc9f94b69428644cc588d151505752d2704349a1143654a59c51274155913a1512d450c6494b31a5c49d20aa69290ada825bcb49332525644ad954b451cce89d122254649052569b829d7312f2867b96317356c46d3311b57c324b19612de49c438d3106638979272e65586395a25e49c578ab1b64f89398617646ce30bb2b260ca795b2d2644a195726657420cd08a7ab2628a8abe585130b3aba978a913a684bb8812d6604b78952c236c93976544ad9331865c4bf8854a432a2144a8893126bc568b4a52644509711522d43dcc933631a69894abeb08b7989544b987d4ac584a799e29a4cc82983252a587195d0c534d370a795b2ae59c59ad24a4698c319e45cb19372ea252b88e31124cca59a14b58515b16f50c14e2b4a39572c631c8b8f7392a185596652831d5b59c04b9765295631c64b2a24e324998af15a59db30c338c9b8294bb25416150db716659ca693a14a31c548af13a5c85999e0db49c99957256534678a186d96649cb184aa5633c34967266b7849c6dad2948a68b35d444cc726ec28949a60ab1c65843886215e0d89f0949122996f08916c294c712e0f24283cb7228e1a8b08ab2b64e8719292ce52c9b9612b6548e283a90a4dcba9690ba684a08a914a104189920b910aaeb9214a224953153d))
(br 150
(k 8 25 0x10750cbb1722dc678b494acd99529a52c50d712da5fd290b6956488ad2b24f42665ca8e5542e56318b4fc0ab29e5dca689b2ec5c852d4733c3253f15e1cd075bc0c914a20ca08d32ed3325219e9e9732ea2fcb696329e8b8a3a4a2664f42d4999bb36255cc48ad14a50c94a96325370c2a86322a09592da28651d3d27e30a6d82d4ac94d12a83aea2de55845c8f172aa925296618cd8bb2b24f49489524a52c116618a31252ecb194d2ce53c5553d1292542ed430cf1bcc3867a962e5470579869f8aca6e20e698bf38c51cb195f2b66749b8b90b95552b038c6995550d072524bcc7)
(br 171
(k 9 26 0x2862d46295127a4a4314a92824dc5b82acc344c2fa4e8b54ac9786288f156156548cf36c16a618cf4fc2826288d0aa17c568a51727b89492b46c2045c8a913d30c469250fa294b305c98a4b86294713e1f45291212f252698b69862d4415411562cc45c9299320a614b6ac61b65486988331c51d4d06d97f504409612565f4a69175544a4ad2844aca18db24a44c8d8ab1c63146546794d17254861a8e1f430c6909d295710be99e2249e85aa4a254b697520a4bcae8a52b22745f8bc9a64884087b95623c628274c52844948288b2fa1d455955342348b90db25c45ca394e4dc8d85599e2445f8b318e648898678a50b32e53318e38c2a2aa97124a20c9492f0c28d8a3aba18e46cc90850e645cbd8bf1b64f4719860cf3dd3f09d26638c9e8f719255448882a8e958929292824f436d5d16b4dca6895a5e2528d867a666985049793346c55937166314275131a620aa193d25225217e6da561926392e0a3959494829920d25a8950673144486394a2cc27cb910524a2d46d91314a4887195a28e959524987b82cd331ee51c6db025f49596105598adb9510bf4a42a53d0ab16e36ce312b29a2acc3094a366385c93d20a2dc948bf0e30fa25caaa561cca895b16653c5ac4cd5b45ca088ba3627a558c75bc4cc30d472b666c36d7f0c338cc29052569389e9172b6534a79252522269391b5741564b84ba7a2e4d30b5a523245991b4dcaf0f70ab186b798115b17227533093244ae94b055a2654894a3625c41ccf0f70b54ac41cab2262568d9a61a63dcc706b2961ec8d87512212e4f9370974ac4ad0511a08512c479271022dcab0ab34c2444193f26e27c5b89d156679c6256978b18752b653ca093d1274142894d25229a7183999e13a7b871aaa23c23cab0a51c44085a9422664886495e2668987198617e2d4d336c77)
(br 87
(k 9 31 0xc50bb226648c316c4289988f1474ad5f095abe39857cc520a5c84e92b17238c970bb2669485ed472fc16ea083a9b68d95510a5c4c29790fa5a4b69050f644cd38892a2b592511e584ae95922e534af91b2ac1ee6291b4dc2ac49c949414ac6d91b17e51844ca91c663814a48976176628c318e12e369871722d4d3071a9e0a12deb098d24a23c839692f25ec4ad552cea395d0e356c4b895956256af8559a62b63dcc295d24e5852915f28e9b86d95f46c34c9b94745c44ca0ab25342bea395b25653cbe8509c627444d4d17d29a948b09722b246d2517529a56c8b90716a2e4ac92522416e71a6e08d1245a8b934d336049f851d072822244d8a912e544a78649765dcb595f27a3dc9f8ab26e15617629cc31474f4b489eaa220a64862a6e2b67b89b08528c30cdb1370d44a4508b218aaa82acc91f52b0c92e43dcb32ba15b30ca79832ee2344993d26e4fce30f72de69caf97f29a2e49b87b14653cb387d16645c7197e16e5445b5292b653456cbba0e5748b8a0a6e20e7192546c4cca38ab15b38d270b731c41c57c8ba3622e998e334c16e6d8c185d9c629ea6a8e65425c7313357cb5823d4d4f451c9ea2e1b630d410a931c29a498b72e450469cdb46c30c5d87b49c57cab11b2de654398a3abe2752b44d73)
(k 9 28 0x25e51d2b2fca793314316151cc90519563e87314e0c522451c558912e44a8791472fc408a396a6989b15b2364785d98e17151d130c52368b8244bb15628c5aaaa29e4bc948bb1ee598aa8bb1564a49e89798a46cbc82e5134cc4ad050bf1ee8b8569665b88391b28e718585470a1a56948610ba2ee399412ba176b79050aeaf656d1709d31c718b330c1f4398389762522eca511e554468539222742ec3495228e1768389714e6489b05398a3245a98611b53cb31431522d49f93314e34c4887d1662ac7189b3dc2741c4892fcdb082a8e17649c30d411614ac8d9376341471d44296b30ce31475a4839752da25cc48b31d46394329e46ca390530aa686396e20ace82e54724e46c9b87198e36d7904b9a68b82565b96a1765298524a4148b91205bac21d464a8e4949d0a5986614958a532a13ab795f2f24148b8a91662d4a78f711a4dc8d92a18330cb095f30a13a2e51724a28e5296931427ead8db1ee46cb590526e5844e95f24a5e48b95632244c7b96131a57ca79370db22ead97924aae8a3845c82a82ad93329a9785d94b1a64cc6554130a574a694f0bb5fc2ecc715d634534a098d41c2b53717d51d291170e360c828db29e5bc3152b26e624af98513a5847148296720e634b095f26e694ca94b30a94882aee252bc8949415a42945dafa1c62de574bb8a315a584afa86ba8af9294cc92846d3320a6e4505950b34dca784157738c38cdb1330614ac929373dc469792965f5550850d34cc50cc30c345c52cc920a2d4448c2a4e2be5056d5345042348b895a0a52d551a649cb48a524a24e5548b8b9266b08da98d5f41868998e1c61c6aea6e20a2dc9293a1075749398d25631ca18954a42c244c4a98710a50cba8b54cc4e92953547604a1))))))
(br 123
(br 143
(br 113
(k 8 29 0x4b17116b2e6b192d26e554ab97d116558489261742c662c4b92713a4a49688715e5593b09d1649e85598a5fc0de4b4ab2ed530bb1564089e855aa218f2ad553069585d91a2cc4f52b0f62ecb397155454d7d3865ccd795d13d5b4ab95124e106a78a68ce10ec7929166414c1858c8324e1cc33a7e5b89595312b4ec5f4932d22cc5b9555dc18a6c42289d25253459893102558ea2ae2ec5b9511722d49593f2da5c49e9692aa4b4be92929a2cc9f13b0ab1a4ad0b193d176b592d2865f89e96b17e22c9b851a7650cc7)
(br 137
(k 8 29 0x1c53153d12260c659672d65fc31cc912627a544bfa8658c5a46398312257d4f2ae6640c94eccb0ea2e44a8b51aa5e4ab9834dcb697d2aa2f255420c294c915a2e423c638cb2ec32c7b4f4295970659564a852a9e0ab4dc7f137354a195b2e2a98ab97e1765544a8b52fa27ab4a9a14d4f4aa9531aa5f4acaee0a532cb497d37665c4195934e2fcc99832865ecad94f2e25dc2ad4d1765982e53b13d31d2513d156938a99552b22745c88d1aa2942b8751065dca689d98e27d3f0c7085176604598a91265f4b4971306564ab95d15a22c9394d055a7a6596b18ea98d524a5b85b86aad60f6af89f4cc15554c3988d16d23cbba7a2ea624c0993306614b18bb1522d4b88c531c6154d0c527431c9f09f50c2dcb917e56c2ac5f94d15250c5c8c51925c4b18b562c5a5592fa2d6196af9530c75cc649632e25f4ac94a1562e53313d2a61d45a89d18e58cbb97117661c5297d2b6564b30c735432c5d8c94ed17)
(k 9 30 0x1562c625cc98a893d29eaf88f13a2b64f4b916367469c828915646bcb78c75cc59c828538915cc959a913a6a829d73112a6858d591562449e9734940c54f4b399729eaf9732b2534b48d52565c5530b895694a765d8b325a5f49f9370b9b365c4c68c914650d590816d45c8bdb1653c5a551031d854ec5598b24a5c5053322cc50d292a65d9792da15ea692d2fa4dd2f0d555499862858cbd9a1312544ae96d2ae5d4468a52e6a994d4f4be95f2524fc638d52dc57ca693d05542bd3d2a2564c5a6621c5556f2ba55943093354b685684992258d7954c5c48f18e20a5d84f5434a42945485694658c5a8af2a631a14eb194d31c58c638b490e2bc4f55311e534bb050d5f192a9922146704ca94d31a6a882a569d8b49a92f25b4be8912aa4b49f82d25d92d15e2cca518a55429a7a112998969552b26146396f2525744396916655a2e25a0548d64188133224c538b51161cc324970af4ac45cad20a999292ba27ab788f18e2ecb732c2ba31c5597649cbc92522e2cc32650c498b32ed3d2da4a469d59105534ab9872fa4b4aa88315e2dc9f9373064cc9f0a52562745c98f2fa5cc9b9772b2534ad8c92c62acbf)))
(br 101
(br 149
(k 9 32 0x16f29e16eb78732266ccc9a8258ccf88114a2ccb495129ea9825c318a32b65a5832e62ac839b629e94894ace4945c494ac22a6ab860c94a9e4986d8ca95512a29494864d55354b3a829f82dc25c3f8d510e284db10aa09731a656c518bb15a324529692c22acab9674142252d0a784154f2c66d8d321cdf9572ce4fcd3a8627e045224af14a1eca896f25253d371530c3aa66d9a732a5f454cab05b4b892e2bd532d618a3b9615bc2a667cd792525a554498ad2c6184539569b9570629aa4dc718b710269d3f0b72de53c53cdb1aa2fac2a522a6b38de2a62c615e228ad2ae6b4ab1764a42bcb312650cb385f27e9e8558870a50a5284b39292825795104b2d2ce8b792950c294ba85290e6748115315e6bd2d025ca12942385914e0de2a6a790e54450da10831f4ce89e15653c9313d15e28c5d8830af5d41bcab102414c91851435d4d516114f354ce8be1c654c948d514a28c6288315658cdb12d4fd3b07d15612eaa97e20a2a2a98a993b252a78b72664fc9289fafa2a69685bd6d12a4fc248c925a5d4628651531ccd499d14f5554117d1225f89f9572a2554584949532a229d3b166558a08bf4f50b)
(k 9 30 0x5f4859591a61f4478b1a2638c2cd252ac2c94f0b193711e584ab20aa992913f4ec3c9170a524a13494ae20912ac8715518e1fca79021222549497f20a294a10e2aaa22eb08b51c65f4639512525b829a998972ae5ccc796f0c657c89aa6091554ab10e4dc33a0e10208111325d3709141cb79712d44dd2509119c2a55b22e1568593d0914ecb092920a678b390b137294929791c64b42953d1592c6a9829d3d45c2953b04a92544c54d3320e38c9b8870731028584b92627e28c4a87f2ac548cf634b8812e4dc6796a2144084904a544895545e44d05e57d07195659d5921645c2cec6a7624aa78e2a7a448448e21341a85488e2285292d2fa4cc838b722e55c9f9530d2948204268871569b96f2162dc8b8e3414ad13b0b74ccc51530ab41ca69612b623cb389babe2d6338afa9e33c859172760a9565131413525a44795d25ad085a90216a2c8af84a134948c53542a6af889a822a6c0863ae65acb197d24a5842ce898a112631cb190535e1429288718a9d867b3a27633c92ae20a6968a784aa769489d9aa27a7195b15f41cbb0899631aa584ca98320a504a504497e414c29732da58ca7895302674bb122564a692d0a54fc53c8995b14e5bd3b11e1fc5e4d0ae217692848a665547189da6ea184285484092257c56ca9ac662cb5a0e4cc4f4a524a4ec6294336c10433c142a093344c9b9852b256cb48baac236c5050b276414414a514f26ea186a97628654c418b33062ec579732aa5045b8db21645d5d31441c2a53710a194498b317e2ec3489a226408309222b415311e45c289423989310e17c268691222b45a42ec690bb184c894a0932143c87f0ba50c6548f04a56c1a86915aaa8528c5114294b08ca052a68b08aa9421148109b8ab284414f46342a42a537314a68a50aa84b98a535610829e834976164488721762445fc584613226344883286258c1e8bb2e252833d372b414881544c9))
(br 150
(k 9 31 0x12650cbf27617e9b8af0e327a2a4c70a517e21c9189315e2aca997627aa09592b616f13e9e8af0194a942cc092325e639595d45d45c8a932a6785d4a553c4dc851371a62ecba94110e53c428a52b25a84f54336c2ec50ca52aa2ac418af1662766793f1a617299899a6e38c42cbf49424c27d430c25048b9532662cc5f92312536cc69291a6b88a989ea6648ca38bf2dc4dc5f8753522046988331a644678c716e5c45d8aa9726a8294bb2b6684d494f0754cc548ca90a604b895933a5b4228a39b648c2a8d5324a684f8c70e659ca088f36c50c9f10638c4a89b1125d89192615548d591462be9486daae5d8d533e22c4b8a318e274b49411264a4ac95729c1b6b4a9e179354d30acab65286395a06aa8e9195e2e42ec6a8c9123294bf071a8e4a53d0db09d50c44a9a0b5554a38a12fe2b45c8c94fc27e55456ab65349e9561569b8718af17299871851d5948c638b92d25b49293d1b65b86d99e838a089d9aa29e5bc649a554c3f93326e0ea6993f0d31aaad89f16d72410e6aa8e1433245bb421aa34d571721531532bc5689f12aba9690c955cad88527e9e8ad8ab2865f8a98af26e53c4f8daa4627aa397113d2e45acb717e0e430aaa3026b4a08bb2252b)
(br 157
(k 9 26 0x354674c544caf92f1b629c1bc6da564f891152564ae8a32262944792f2bec28698b94dc56c2de9b95f2e624c538832b64bd5d0c523cab0a50ee23c558675132a4538db5c4574559920e317628cad959226c29472e2578ad1471765c46a8b88a10ee628a39a636c538829c60e33156305717636c9f95f15e1dd9514320c574c931c5a84f8db15714259cd08d30d5176172698a150c34cc534a2decd857b0e1762bc518d35cc53c7183154f1566a8b7ac6a0a56246ae84fab216a0d25d9a72a65bc578ad1260af3545d9c613e5183b9568986a98d2a2294674c515e61cb18c908e56c3b8898d614f50cab8a320c1dcab14e63863838d6f31e33aa0856ace6a476cdaac21925057344c6d91e17634c545411533152f050ace3155f5d40c923c9f84aad2224a0a26a689b95f3222444e8ad0ea1765a92915d2beb08b4a9a36ccf0569732be6385194e244938971526cc15b2944f98e5c8ab10a09f09f29457cc52c234c42a2659c5cca706926c2f8898c714a2b6479292d6a797619228c2ec8f2bc4ccdb0d31922b45795712229cd796710a9b86996f18e36cadac619210e27cc5153146528af1a64dc2fa5611e18a142b4976534568a92541b663cb996928e1743a8450f26284f9a624c638ad29e7184e84eabe4dca086933d3d05c9a636c718ab2c64bc27c2d8ab14255d6f1132bc488ad1712e6634294e297651c418af09f57c56cdb12f226558e331c44c6295738253cd799d30e164b185c91e226b399e1a614a33cc51722ac56a6e2e634c5d84f94f5a45856f33a50c979714ad25)
(br 171
(br 183
(k 7 24 0x44c5f8af2be5ecac9294dc9597733654ca69172aca78b72e24bca08b5a8e21420a5f98b0af3549e98304fa464ac5693d2aca686aaa62465b95b18e53ce309798e858324af286564af95b28223c838ab16662c6390b0e64a4a794d25e6d8cf)
(k 9 26 0x36c9f10628630a6da464dca7891a262265b863a162463b88b97e18e5685f8c72cc2e45f9222aa51c8599e14144c83869af226e5853d19e36ca988590751ca789ea4a18e42c6d86a98aa18a3a524bc494a19135c4a6aba19b216ae8af2a645c8994f25e4dc3a87310a2bab88e4a9a33c998599222b493057485049aba52a7a4bc918ae88529a33c9f93341c41ca19051aa314a792f1d41aae49530ea21537122274a899258c38d2b0d393324633c6d94f2a4a98750c518e33c6d9251a61d5070a11725fca995b2e2a186395a26650ca68ad4a42bc598ad98e314698acad633ca9a6e18a44cc91612529582a4948cf51ca78aa96b4dc3147518e15f5d4aaa8626eae8629922fa4cca19712da4e849a9a2aa192629290fa2944ea823085ad2332e1066992922e42cc595326638c6d8b69554ac4cd4d13733c4cd2510b50c731470b744ca19532ba2ac648b08c54ac2b267a6e4a436ca1937504a690ac0818a5495524a6d841cdb21629c9b8539162acc710b2b431cd50a39c65c85c92544c314284284a71cc379471aa2565c827ca122cd312b07555431cd520a2b46989524a3482747327a44c354a9116574b709798e3146d8bf9a6598918e32565f85986a9522fca68ad24424c598ab1aa2943494d17e244b514f33c4dcaf8ad1664bca9841a4642c42c2aa8997e6488587d2944887192f2164394f26633c53c309b6172184d30a7b023552b0d317e2b45c8d512b2a44fce312310636c858d31c6638e63b98a41c8b953252564a08752be244479052ba5349e8b315a15628e42d2b2ce50c4589129e2ccc925e20e67859a4a24a5c839a6e2a22c6628912ba5349e8ad166274e315d18a3251321593))
(br 87
(br 199
(k 8 25 0x5bd5b13e2e4b58d525e5645b95f29a45c9395329e4cc8918a51cd89892fe6142ed611b629c20ea9a7a18ace8b695527a29ca11530ea3e92915316eb385da5e17ea78315552a299a562de25ca38934dc5549b8a315a534a394f27a638cf24a12e9994720e26cd512327c488a30e624628e95976172468839261aa478bfa9e28e93851d2b12e5ccae8a0a0a26cb712b2fc575291415341566289f4f431525082a5651cd38a324e5349997911e494db15a16e639c617609351cd50e21e4508751472e451c5d93e28e5a84e93d18a1d4c296b324354c48bf4dc1e451c891223245c99e27aa68c38959473146496e19e998478ab19e54c5b97b09b4cc51d611c60f69592512b5acc485fa6ecf83554f2ce61cad8bf13d2aca396f0b738c928af8229569385fa6e18a1d53312745d7305314638c4d88f17e5684d93715628c4592531d13)
(k 9 28 0x1765ad2b50418c5da8e0e6638a70a9a0e2b4cf96124e718a397e1c6b38a0ab6282bb85ba0a25694855a6e2cc2ce2fa5b56f2ee49ca3a822f6b88b79836542ed051662a29b8bea522824dcc70628d514a5d54132a44c599052f260cd796725249c56aba918274b70ea2445694714748cb895b14e4a46393d57c15360c5f8c72de2aab895d2b64dd1353c12a5045ba26a68ad95d316614bc95f29e534aca5e1c641c2acc914e4dc9592f1662b448a660b718e898ab4941413251329e2b45bd472e24cc9492f45c4f44cd7f37669c5b95924628c4d92f2be574a688f18e38ca792536c20c9b9c619e5598a19e2c97d29e23c498504891c623cb711a1765288995a4a4a68b32461c61cc5498e09f2145392935427c5586f2a44a83109249d130cf1d42c8b725254c214ad18e29431d231534ad070559520c4bf0d50cf4dc959411a42745844dcda89d29a2c90a13a9184295a0b246818802352548109052aa1d46913329a49c5852b2465b4ae9911442563a88264838c63a8e2dc57ccf156415250648c296e6291705a2344e97d246414598c70c5494948a52842465b8cf18e5a89594130a5b4ae959252354999552f22cc4d88f16a534678c736c2141163e88360c9182ea562b4214ae992252508278d5252468a70e35b419224c212522349d2e581))
(k 9 27 0xb783b9b629c5b829cb74ac1bc8b93616e518538c917c2269f98b0be9186a93d42c3545584894736ce30b716a69817c8589516e54c89a9e5d85b89118e2aa418db2161f45589e976176b78ad5e413c6488996e244539232162544d8d30a735434ce31ac14e1225d8d32f225492a0e2e45187716e42c4d8ab14354c9b8ad24625295a5e176324b313d136414949431722ac4f50b14e18e8b8a1a461569785aa662cc3545b9c61b6929370db0bb51cd315a4785452912b554ba89724a34c4acaa90724a4fd471c626e8994f0b7a86858a7aba21651d5905594f2945b97524a5553d0c914a51ca187125241541147216a689e94316a244559632465049fa2e5f834cafa1624c17631d4f44c1d50726e26e5056f034abe9185d8b723c958629252564dd9d0c74fc44c85ab6216598349c62ba106548b510a25c4949196d0de54cbb12220e398ad9a620e628b313642c998859b328e9e8c18c54acdb023ca534c950ba95d504948a9ada4149b92522e42d2f27d5550c6d98d2c66b4c497d2b64ac48c31d372b64acc485d8b95f421d9d11ea3852ad249c38d332d62ba57d0b09992b554be8c726e5a4478a52be5e55314726e828aaa2e2a69489d0ae8949725bc5489d15a214ce89298a31c648beaeaa38baa8645c4a8a196f6543149ba0a0fe5f49baaab08948aeb0657cc79533122dcad97d2aa4156d043893b064f85f2fa1c6a984f8de56c31c1d4e32fa3f863abe10ece85984f98e2953702e9125f4ba8648ea408528ca90e47823dc918a8b8b693a32a948528b717682a82c0854c6390b17623c4896b22e8984fd1348c9789b2520b71363793f3164a44fd610fa9585ba6649448d371c61924bc9489126e5c89795f34c598598b71b62c69596f09f2ecbe89315a26e2b4c70b6a82b48192a08fe5f4529852ea5749392b3125bd5b0c91762b48f16d27418e2b44290b16e2ec6d97722eaa92b5844cd2924ac0956508cf)))))))
(br 113
(br 131
(br 101
(k 8 26 0x2bca08214728830a1254a896e29c2247296a4b54d14116427c6707315e6786d89f10248854a4616a618214af16e29c2549f2ba16aa082d47f52c2044a8451864b9a10c22aaa88d32ac4dc578c321c2ac6110e2bc3c8892542549309548c2dc5524a5442685493e5f46d84518633d8d039122164b48650e25744a9a125a504729515c41562246d8cf5e4a693f2826344aab215911405399e4496b4dc8f92327e12e55afa4b42244a8e550433c4d0a988a9e8c32e25685786f1262d40b4ab0a12dc618728a948ca98ce88a1e4c5040b6a13f5f48325a6149e8ab953654c68c291f534545c90c525c2155d34a948634489525a4ae87d0f2504b88488c221ca6848aa21224a899a5215225563071314408919a66a8b885ba8246c9995d2c2246949252265348f93d2c656cbb)
(br 143
(k 7 24 0x13f1aa2aa9984f95621cbd99105d986a18a696a53c4cccf13322455458d4752c5356d0b5a66a895d1594945357717749c494938cf27e628678bb9869e850d9d19e49c579331461fcb916325a2d6a198e13f5ac2ad4317651c6aa5216b22c20c9e98e21c5183f9aa5ec31ca599e08b244679270fe28c448c52ad53)
(br 150
(k 7 22 0x2b236ca79b623cbf8b72962d452ccf2ae2b4618ac95ea3861a7e286ca810a1cc5495e2dc6193d33d330aa9431424f5332ac2d46a8950e2644b48792866845e5595c415a3a8b531c60c5d8af29e5b46d88714130c2d5471412aab88ad0ad31d230d510a5c830d551b62bc67836cb194b302aa9332d46393f18d3545c8b393aa68186a199358c9193319e4dc6754734a2b529)
(k 9 34 0x12e1272244b95654c3c8ad29a2442ba458bb15649cc316e1562a45b94d1224d8548b515a1e491ae228e48cb91711aa5b52915929a5444cd5328257466cada8e1644594f0ad49ccf0a91464fcb58b78e649c4598e13313c4b9a628e53c53c9724a59c99856ccf4dc91a361362a649c9995910a3a84914151cb89293141cc9f2fa1a4af14e534a587296e48c33c5587b12658c698970ba48ca589f2d46d869a861ca3146108b236534ae856a4e25c559860893146193a35418a5785793e20ca91b51b64082463aaaa142728832fe282b185093e564928284b74dc49c8d99e2a450d292e26382dd4713e30c28e52cb714f2526d93316f13e618628d32bc1a46195628ca10a910aac9250b3a8250cbe88129653c638db49cbb15d2521844489d31a1945a94b24a2a6be8b4a9a3945696d2e5810314a123627eb58ad1765b8910bb0a11cca687d122354db0d50a131c7515b2a64ccb59470c62ecac92715a18e94863ae217cc3155126142c185f48c0ee5a4458bda8e54c22d3f24e6189f926224548b90bb234698c72361a63546284a94224e3c8a3af6246728b930e54cb70e54dcaf05d9272bca89432e25346d88310215e488a08d218a5c8579a617661850a5218a9b8ad2ad730ab18e18a578812fa2341125789f12a5b49e88d1025c44e8ea354418314ab1235c4b509354c355630b895ea389e97218e4f4a70751235549109f98ea68ad06295e16f5c5330ab50c314e496d2b29f8b918e4f4a689d18158c939860be2bca39a618e53c5653709354ca688d97b51cb388f13352c558d314f08928e30c2a89f15620ca5879554bc88530a112929712d25b450491167544a696a18a5c89e94149ccf19508358c1d54729a38a6a8ad4a557))))
(br 143
(br 103
(k 9 37 0x11e1d4388790c25645984b91631c534a92522364ccaf3022f2ae85a96e29a4953b0ab95212221d4b0338cb52c548b935623c59b0e2ae186a5953604bd9630b90815a43a8b71664949b94d46c53c25d5926e54c5b93b4cc4cc9495125a54cbd99b2762664ed872bc1525c8c519630c3a88313e2cc5786f1162dd5d05c95d2440c4b316e3084e11e938850bf15a31c6a8549551aa1dc5f8b70da29a554a8ae2214b913b3143782e9161640dc638549164f84f9062b2998458c72cc31c449ca15a938629861d40722144497725c9b84b91617c6392704a2cc5684d0ea0ead08c51524a4b50f4274a304b81c98649c9d96a4dc258a304892e2cc2f8c511e2fc5185709112c3b95213e554259331466044195d24e578b72ac30c2fcb194b1ca634aaa7e494565372ba2e25d53b1052e22aa8db6649c2e259d052fa644969271ca5549ba6613b6154d27a398971ca398852c612ca38398831bc3185f08921c3d82d48924c458490a214621c9d08927c4785ad3714651ca996d2524ecb494d09d2bd810852cc25cc30891c41cc5188715e4ec7516926e938bf08724e2cc578aa96a2fd8709d912468aa98a5c41cc1dc9710a20a578aa88f2d425cc315520a6283aada3c89b8810e6414aa89d937614618bf2e2ae8728891842049386113e1c43989393a6a84484695a5349988711627c8593b13b58c4fc2b5370ce53473047276258208c70963d8651592a6b68569472fca909d95e4cc3a8ad2ac530127164831262742787206a3588b0ca1dd792d44f9052da2344782c95a2accc92268430875052104a684b88324e22c2e87b10e23c499050ea2acc69631ca27c638605552bc5648d06f15916e684d68ab1264b4b528e2d6638451ca5d44690511b42cad224184488ad2a42745f88311231c3a8e531a5d4da84eada388a5a7612d5b5290910652a53d02c96a6a8ac8f20e2234a994d2aa52c4588f2e22ac4e9795a469)
(br 91
(k 9 27 0x971ca2a45789d14663c3389f15a14d52d2d18a1c81ca7e274568af2deb589fa4e17e32c18ac194631c9381a13e0a954c938c560d370bf196bd9770a990e27a5b496a52224555050835350b0890a587235a8e09b98aaa88325254458d4d24a8d9330b19122748595308921c9396929a5c4535292661969eb3220a3949b94218e2fc5ec448bf08595251c691292d4a990624a42c4288711e3985a9863145985ac832bc4f49d09729a2bc998830970b531c6b26e2fcbd93e1252a4168c516a5fca990510e2bc9b99617932c4e8c52a27289b840a5208aa98951292fc9983491a152b895aab8518b524e25c4e8af2ac2aaa391b0894ccb495d0c2544a58a10a132a2ad3d2ec0e6ba861ac61121f44686131c51db72a22746a89ea5227ad08398ae2a69386d13d31449d131272fc394e69134dc2ecab04fa8e4dd7b1270a1254559461525747155546c0fea9844a9a27d331ec4144985512903d51cd50f627427e4dd0531c55894a96236bb9530bf252728729554f4998850831aa2aa394c75342ac828e52b40ba728ab10a2cc4f93d0fe2bc4e8a131409f25c4e8bf394509865c852cc307f1773148709732c5d8a90672fc9f8bea522aab5821d5354427a9496f24e85832d2915a49c468bf2ac4b57114729e694c096f10a32c5d94b30a2044ea0a3826a855862a5230c7294720a5c89e9554cd2b)
(br 79
(k 9 32 0xa38aca962d6639052ba544a79370c74f433aa3a5208b2f62544293f0ea2854714752c3998a0b94dcb394f2ee2ba9496f2ae1cc438973545acaf057aaa52cc58732d25d4b695129e5bcb1a562cc28e3388715e6acc987f18e44c4b94b2de5d8b48d51422ccb68c725aa6835a6615a1162b4b51712745583f0a61ca534b693d4a4ae96f13f58c82825ab228e52cbb15727e578a591e1022eea1a662c614c4798731cc305595e28c4899b116394b390516925cc78bb18e21ccb12515e2cc4155d1762e42743918717446875322296618a3a522ba306c3a7a07b6bd510ad1872e4598ab1942a49116a20a28e628b93542a4468751ca684a38b51421769e8d21963144f551254575711812665bca89670ab58caeaea12652ca194f16630c5a8638a94f4a3a9a4ad3b02e9722fd8b20a5a4cd88715513f64d872fe23c3d92525227a5a5431714b49d98e6acbd862ac605725c8b0bf1b455c8305a83d0a61a45f8a130c5688f2b24ec5349d93a2a54b0a918a0fc568731262845a8ce15a4a82e49710622c21d4b2b219c7f0971bc30c7703c96a42825c6195a6586296608b55cb1862a965585a89118e314398489722ac4287f28d0b)
(k 9 27 0x772bcd08a11a75acc314619c9b98304551c2e8274c32cc18cc712520451c274c72a24a4378bf1462a44496a1462eca98c72e4bb94730c544b50ce1f4518b31722b4548812b22b25f94f1124b84b46ccc73625bca187f2845bcad0fa19c2548f0796841e55910228c448ea1591422a44494f26628e0ba9e95120a2e44494f2b22564f5335ac085a126e578c73140575ac2846f2bc6388132c09d31d6b0ba5f4959470de2528d98314749c508a914653c999371ec244a38b514219c428891462a45c84b1963142e8618de1ed0b0750a92fc4789d0ab3145186d26632d8f17d11b51c638a90a142c9b90e18351c2e47b1522245181ec5d9864b8cb096174c89050de19430d2b14716a2b4548b9244858ac90e52c9ba7605d2e43286d0fa16a3a87912a22430c910e618e5783d98a5743386190a186a587295a2a4658a324c5344392525249c8d02bc3c926275472a61272bc8d84a93a24c3f87718a50c5c98617e598a90910fe1cca896f2c62cc4e8a32a649c9695929a50c8594b21c24ccb0af23c2444b8f61522e49488f12e4ac4390b12b54c3a85fa4e558b89474ec172a38a91563226198f1475ac3d976204d5))))
(br 133
(k 8 28 0x9696f16e2fcbd96314d44c3f8d32521cc6591b0b50c64a52d0ca56cbf1ca44cab905156234554cf14335455cc509715218e968d5106414559262264b4b709e99e2e44e88b286a7a7e28eae8146a1a5aa585b88714e56ca695725a4a48505aa5a2145b8bf196c084f4b8a5a244559130d246c4294b1969281bd8727a55c51c3d88f25cbf9410b633c8d85c9a635455a760c72965a53d22651cbf8db16e53c3f8d527e2fd270b8a5a4a4828c524e9585bc548b915a2fc9d98e2146591b1a653d730548974fc9199507ec59b70876744795b24e1b63784f8fe14736c410db2dcc730a21482895055c9f31cc50da2445fc8309f34c5589fa5653ca1)
(br 150
(k 3 4 0x2523998e2dc42959)
(br 137
(k 9 24 0x4b8a94fc5b8a68ee1ec4f85a9965f83f2d62145089594760c34d812a62ae2bc48ccb2de34c870ea4ec2849e93f09fa9a196b887517e2ecdb09330c2a47705f97129ea090e1b634c2a53f2bc5d4ce8c532a644c294d09f4f4699414ec13b1ccaf0cb16e58ca893d31e5ccae9572a621c9d98a9b8a3955494c714d10e26e21cb73544fc26634c7f1765b8c31b65bca689f2a64ec518970912bcab14d072a8e4dcb993f11a638651562fc92830d571d428411e6198b1caa392b11210e5f8274e52ec186c195a2a45c95e186186a68751022345592a0af0b5284c31522e48512b1ca24a5b857aba16e9e8c714136c5f98a14d2ba579630d397ea382a4af2dcd549c56c728a396709f4dcb0a7628e938b3afa276568b4ae25344ecb8b1658c564a3aaa2aa46c93a8e578db1565ecb59632ee644ad94f1555e45553727a52ca8a6618a2d4dc9ab0e24f4ce8d50ab2a49d8812c664ca592750434c5a91e2aa4dc9e88317e25ca586b2ce23ca696d4fc27e9b93b2f65ac1fc394af5bc6556327a2aa998caa821142457d0a935426e60d7d2766b4ad056a7ea985693746c2b2b595327a4eca30b392ea685457d29a30c5f8d521c5f4b732ccf)
(k 9 37 0x15e5b8c712218e56a6e30cca9571961d4b889f8b59364f8c6234af10221c3d91b16a18a5085b8e624c284d30b751c4585787289f1526598e245370cb5c43a95b05fa7e618bb29691850863a7e6d8a793f54c17e394ab8d34dcab0b5aaa574bb98134251c51d8f30a3945999e046afe51d230ca2c2428952b636c618ae98a6546a8751235c4728832c62ec6789bb0a94853cb9b0623c5faea27ea6856825d3f55ca586794363d2505752351cb098510524a355370692bc2ea91ae214c4a95b3224fc5594d4ec28e9b86a93f48c518d32962ec17634d232962ac4b996246618948c528e6d827e9b84295e5d4ad94329622c61a462edab0a92de60ca398f2962ec9f14724627c69857a526dcd095b2965a5812a64ed2b09d97312a21c428ab2ec4797f18a634be8d517e29e5ba4e2aa14133d3715536cc294b29e54cac89f1864fcc79732a22ac9480d5a0a919292bc1b84b0be1ccb72b653c6a8db18620c488bb2c6659712ea4aca693b2869993d))))))
(br 131
(br 109
(k 9 24 0x7551d5531a2ac948afafa294ca894b0a17951c3158334e1cc638ab5d4504a3a9a282a584ad4727c5346f1852745852514b49c15f66d5b14753c558a7a526c45554d15b61429c7d12b2da9494f11e31d3f2ba4bc29c63955302b18a39760a74ac2f94f5bc4bd590ab44ca68504a6a528d8a392912f39441891256274a6aa6498958a7a5e54c11eb8a8e2dd4b034c5fa56948c90932ec4294716f2beaa9792ea0a324c47953156488a894a575435cc9e81dca693a554728891562fc948648a129a1f43998e2526a8618bf34c1226a94324a5543787911253c5f8a119530ca58d32d446ca98aaaa24a4275232b215b0fe43a8e0ee3e8ca9470fa1749490a3066187152910a3c85484b90a325711511861426989f17e2ac6392957cc555c4f4a79832f2564a689f30e55c9f856cbb0a19422dc5f8a90815b456d4d58c58da927a48c5298d4a44f54b0d514a649252aa27a958648910bc96aaa8a914228c5292527aa385a4bb29621cb8983047a86618b894748c4f52b2ae16a354970a19765ccab8972acca93f16332a1766a92312e55c9fa52b7a5a18e13a28e8daae44c9399e0439463543f929112628810c92a4458ad8a08972a26742fa562a44096a2fc24c830b1a5644c9f04489f4fcc70559295049e94e252a68adab225256d231294b4488b791333ccb)
(br 105
(k 9 29 0xa792e22e0728951843489b09a20461a8ec08750971164795125e538959562bc6385c97e2669e8c095714330c5b9512e6ae8539961cc25c51cab93d2865449694a28eb88b1aba2ba51cd50c31d52914318130a9596a29ea58b9830ca11d4978b512f4ac24c4d05092e554c08b5172578959122ba2564b95628e0e6578b6117126528b52aa1345fa962662bce51230ce25623c8b94a394b58c202291e5585f14e1fcb194729e24c2d4791dc57cbf9712aa45cae96329e1e449996147294d53142665449e9412a6575550af51c3544d8c218ab18ab9ca234cf03487a12f1565289b29c4382f99625e46a6651cb52e6b099d0a15e44b8932aa1144a9251ca2c29e8528c21425585091a21c5352d2dc2466597e02e8c25089697e2042948708a2d42687711a5c812a5b9422d48f0a512f2e4ac92317e26c5a8871126282dcbd9565782bc5911623c3b8b711a254dc89b09a1a4408921421565294724411e584a12a25f4948b924a29450ca093d25aaf8490af244c30a5179184a88491362ac5a8cb16e1595e46906925a20465b420942aa578ea102c084d252314d50af33cbb)
(br 103
(k 9 30 0x2aa2e4a695547c1a8419aa504a3844ade16aab856af205aaa25c93d1125545914e26c2ac5a99609eb082dea0aaa9b85596106a1645c9920cb5847925215147ca394d27a5bc9494f2c25049b89b1564ea661ac6389991f28266c9389d25e5dcaf94716130c9692918e2bca30b50cb0cb2822444d840839a3ebe88d2b46a8aa99249c5c88b0c916a2344988b12253c938b92522acaf28e9989d18ea986a87323e2b64cc6a9172be50457a6e49c6389d2524bca38b93145fc9b81accb1765dcb58c31462aaa98628753465c45d8c33165786297d0ea685335045549bac218aa78daa9a1963258d13a29e6049baf22b6af8a9aa2266192a0b1e4a42aa354949533362d4ab95e35e618bb17ea38a0a961535545f95d0d661cb494b2be62d25015ea9aaa53d3347d1b02d45487515e51c8f89111aa98659aa23e55c9d0ad0d52ed2d1614a452c9697218662a661ac63ace2f263c9e9632be56ca38628cb46c156aa85695b1ccbc91b0c51fca099310652c51a660af2aac79760e54f4c714749493851ca0a66b38578bb2be59c6b14126e59cb896b2be534a984f9471763946a8c90ee33e5a8a393a49426d270b520c554ad29a578a09471ac1674cd552e257cac96124e494ae94729a188b78e524e52cb89631761125685928e15e6488226e5c8610892058144c0ba0931954b2de49caf8830f65b4a097628e266a68bf28257c9398621ca986b11b55c8981993631c8f)
(k 9 27 0x29ead94314e55c558629434a44d92627c176b7a5a0ada5a5d9860a550d5f176aa8b714a27cca97d2262fa729752d2674c29792c25088d8b71ca55c4f9552a2a692514349c53cb9a5e13e2469495e252142aa89f4dc2866195916e4bca8a7e0ab1d458d292a2a98ba8a786295e2ae4f8c30c65345da262dcaf8a72529e89481d44989d049a525a986234328d5056986648c50c329430c9eaa63954315e56466d2725e53d1f0ad0ad15212e48a3e126a68ca8ad30a948184a935424c6704ad1f2ac3181125b440952112284b547c4d8408ab25626c932dc3d90615e25cb895f0af2aca502695129a8f9920d99568f9462a616d4fc9e8c909a15c3086b0612946a95925a8f91321c2545a8568b50ce1bc244af29e8f96123656cbf8c910e4a46aa2e16a12e4391730c4aca0849a665c4aa94b14657c6489148c4a49f8c926e4f48988fa565f82ad33146254a88c30892bc47d2b226296918d527c15a16e50aa60fe998c915e1945f89f28248c559372be7288f92331c1526494d0fe2fc448b72c609a568c318e1ca558aeaa228c3188706aa2e8f89f13f4ac48d5f14d4f4a705926614229495a362825749694f4a45058b23e564af9251175345ad791175ec898c091f1794b4b9a9629a4a48bac224614a9498e25252c63a7a5d81eac2aa95f10e0c43091f0ca124bc85912a2d40e52ad332b64484f8e232232a44aa21921aa9193322e1948d8c735a3c82ad331aa30c4395f133255751332942826a8892a247d5d1371331562a5532ba2ec4f899a3e9282e8b72a6214228d50e2614998c314a9482e8559922242243109f1922eca50c930d3d0af0af14a25cae88b07a165532362d4728bb13d2568f8c717548c05a5a4b092b4f5ad07314a2ec4b85d05a998b4a525098a65947))))
(br 155
(k 5 14 0x27a5caba629812661a4314ae95e2fc5b89eada28eb9891aae2449597d)
(br 145
(k 5 17 0x55d2718aa389fa163069d96718149cc715d34c2ed1712689851cdb2bc5392d25e4a49991b)
(br 133
(br 109
(k 8 25 0x32c9e91353c639430c532c618a14f4b694f0c72d453ca716e52c419274fc33c92ae20cb31c32ccf56c31c9b09eaae2de998ee24e24eabb0216a53c44d2767415b57c5a9b929a5088320a26c3b8b72de53c9f97151c2a4bf0638afa8e184c98bb4f43989126652c428b51662dc51d5b1aa5bc94a5a1362e2658bf0ea4149489fb3e2cca79260ababe28e5bac2504a19532e2544aa8932524b52b1574bc2c22d5472ba5f4a894d28217e9e8d52525eca991b26652c3986f1662146596f29e4ad73)
(br 149
(k 6 24 0x974a49e8912e653cd28d32de6045492d2aa14634c3997310a6045095729e4bd5f1764ec34d412c254ca38b913a22c99927)
(br 103
(k 9 30 0x65aa69e94d16e5acbf99d2f25b4ab9052fa58c54d550b7a262dcb59632c254c65a9e2e2af8ab8fe276458c714646c4ec9e98b20a5ac494ac98123657c6a8ab33aaa94d2a22aa61ca693d13a2ac5c9512968997d4cc52d290899661a4b694f49c23c518b5226b4a762b4bb9532e234c9495131e46c659170b352cb59052fa534aa87756c6dcc994b35256cb89690c55748289e96e5344288bb02226aa96b2fa564b699d2de27a93a8211312e55ccb33a29c25c9e98a534122c788d112274638b517230c27a6590226c419b331a534be9593566758b155226bf8b79ab59c152354cb16aa793b2969f8ac8beaae9788b8cb252354b7a5a16a494bf05b15d2524b42dd1b2ae59d4b08da96d184bcb394f58ca5834ada55c488b91165ad4d12d23622ca7b0625c3949698e1aaaa91314b30c28d250ad54c93854855a4a2e4aa851b0e29a5a4c712229a4e8929556545accaaea1563a8349873942ac30d87314244349929e8b195115d52ca788da4a2d2ad855aa6192b889eb663546755929a9d8548892c64b4418a9996186aa8bf05d2e493851a0a2e22aeb19551524583998e15a2144486d0bf5549e9560da20ca79aa10a4142e5553142fc568d527a3144689d0ee46c638a91962e432ce52dc4145191b18a31cc94fd1f)
(k 9 35 0x5580ab09f31ca145cac86932e614a789e97289aae4a409f585174ec45d7315a27cc72e255412e898729025fcab09f14a548b311358c4285693b29a544b50a534c1aca329e14f4f46397646c27a4fa6614131c1e425c399121ed3d10a2d4598d090e5c444ca329e2ecb191b2dea18629061711125cccea2e28c418b512e2ac8f05ed132ce4a4419731a613e99953094a7aa7a2e46cb196f2dc29427a4b956488af8fe14a57c18e4f8a929e27aab95950c9f9550c75f431c730a923c48863aa613e598ba96a0a9aaa9f8e514a5bcbe863b362ec8296e0892944895516e4fc31cb51065585581f4a914a4f94627e2ac54cb746d1f04f4bb2ae4fcd08528e639425cab0ab23e62a2e1fc8d8a3324cb0b72266a845c9f18a2dc3f8d517223c16a4b87f32c4e9860558c591316a3142ad4345c972f658c9d8bb14622e2261429e951112729711522daaa98e3542dd1b0b727a998284568c50f64cc974a450d0516f27ea084b84fa3e46c558d520c31c8f0c71335bd7309f34ccb28e4982ec2ec5189e98e25d1f081244cb0cb14a479710ad0cb4f4b78b326652ca187555432cc319226c4e8b91aa51d2d0ad0de2d4548d51a6ad95d0e625d1f27e174a094f29a1fc6997111a5541631a61fc94996214a786d1069e9422a45189d16a2365b86998a2c628cb08971a6244468ab2ec58d592fa2e447c828ab324192329aa1a647c6a8b913a2ec6391b30c4fc8f88515228c648d518622c8d94f282ad8af9994cc2554729c58c699610d3354558b913a22c15225c828c52de4f861172638559920b54fd4f052a3e564be88d1922446a85f1365844e8b915644cbb0a1a26a08a18c746c5a42a54d0da5046288d13a30c5cb0252cb99472fc978658c58438a534ea196f2ae6395519230c5c51b0a554cbe8b92c22b62fc8d91329e2d45da8e2dc9994b13a92927))))
(k 9 36 0x29e50c50d5d16654c6596d2d2504a696f2a218a2ee36ca8a662a25ca8e65c34cc714f2fa4997b2c629eb796d13b534cf16954c5f52709da9e314a3a820a6a8e1ed2704fa8ea093b2841dd4b13b055547604db50c2c299a5624e4ecc30be94728467867106354698c30bb31ca894b1265b8578a7a76b384eccf2a29f84fc6494112257cb18c31662845285990e12e5789f2862dc959b66584fccf29650cbf06aa6632c3087517e53c6382bd8b31450d3b45c18e17ea38af3142fd1717257c4e9612a6534be86a8c529a9394b2deaba262be126639432da5a4b795129a504a715f4bc2ae97a5209d98e2fc31493aae1cc408b316e57cb085799e19e698c39276ac1b69d9952be534e487f10a478951572ac5c89daa652c49c5fa7e2829989d99614a18a638910de2dc4087336a58517050a2e2fc638b719654c5bd4f24e5da264a453a7a0c5020d4127a6294d1765445f8772b24ec2a4af2be63849a5252cdb13d45c428b3089a7e6593314e4bca19275cc9691f)))))))),
(br 132
(br 137
(br 153
(br 134
(k 7 29 0x1f4c51361dc3d98f2ae13e9597345c478991562dc5996b1b651c314a91172bc27ccb0c557c2ec628cb24c9f89d06119610213e529a62a4578b50ee264f7064aaa468698c9196534598bb28c0de1dcb99472ec5195f1c65dc5b92b16632c9f89713a11759cd330c14a69a6e18d36d2f)
(br 176
(k 8 29 0x22d5f2ca2599d30613d9317613c52abe30c5b97d3b6858a30be4e48391b1661762be4e91b13e30c3a95e2d42dc2cccb3dc32c7f0ab2be698bd97d2eaa58b98d96dc2b4e309f15e2948b94d2d6324be8b336a2d47ba4e21624e51c2a93712a27cab99d35c5a9071c65f4498f723c3368ba7613e1fc698a69c62eca59472be296858ab90b32a45d370e349c57cb28ab08545cbd94535c468bb90b28e5345d59928a60c1026b89516e38c5a8ab57cb592b2362957308590745c57a76bf8b28a2842976324d719624c9d89f36c36e8b8cd94728645c30c3da7638cbb18349c28a5d93e1fc2dcf7165224184a90892ca6d85a8c311e4987b88b9769c86da367785b828c9d28e3dc8512a24c3a8ad14a13a25cc315e2d4718429b63bd3f)
(k 9 31 0x2762b4594f714a718579a642c598c90af35c35d4309f5ec498b2a2e32a9b92f0bea6e42c5d89ba2e41c1ee9b8af16a3145d87327c9d8ab9370af45c838bb1ee22e4fc69afa5588b85d907364ad0d92fa41c17cc526441c2d4f728e2166b92608f34c0fcd72be61883a3616e20e4ed453bc5ac578c32fa156658b18fa71aaa1b15949d0bb2fa35c8d93f2864bc4e877a8a6d836c156938630c2be8c0abe1520a8a291727436d3b06d6b424cd687a09a8298a18a4c87d15a1571395546a5455f45159911e46c829ad2140695559528e5accc9ad1b25d49505baaa38c7b89313e36c599752724148d17568413a5d44c8d22146188f3422548d8910fa5a82685da0a4084a86991ac68ab845cbb1b2b195f2b65289d41d932c65ac4f8970514e45486910224cc58ca89a1463e8b335c4d8a29961565285595b34c264db0a53bc2ad271454145a827d632d62a49d97d175132d887d1020fa5290538c58c5586d10aaa94319346d656743dc8b95509f17455c6f2be1867789d96a1de5d89315f27e5b845ccb36e648b593b1968d8b30a942c32461a4e17630c9d08913d49c4b9b623697856c4fd550515949e92b2965595f35d91)))
(br 145
(k 9 30 0x55ce363c549431b249c519632d62bc6584f8631a65b98e18ecf97f13f53c49cab16629e2bc9f84fcc718a34cc78a2a9e2443794738c42c8f03a9c64f89595658c2b5274dc2dc9d07198e5542653f18a364b59532ae24c9594b2862ac6598632431e16eb188709942cc71662bc658629a64ac64891087274559b62cead8858b998e97838c4a8db18aab8d316a214549452722aa4e4a9b7226ecf89792632a458979462b6d389d0c551c4e44f8a910e51c69ac61a655869a9618e3252741c32c698639c64bcbb08387131c9b93913e5944e8c91462cc5d94b1a621c34ccb4ec31c62863a8e434a98629564dc498c916630c3786995e274ad88f24e4fd170a50c527c2ecaf09f38c2dd3f14612a5482dcc50ea5cc64ada0c538c7f0c50c24c8648aa8ea2449588f1762544f8c51c6558718c90fe24cc08ae98e6c84c8bb52c2ec294418a916e154c713eb08639660c717627cb72d409115638c47afe3f85911a2ec1dc7193e2d4264a312b1121cc838e32dc63cc734cf7)
(br 149
(k 9 26 0x57c4f8972d6838af25e57c4fd4715f49c5f51714b24e51cc3314594813222e69e88b83f93ab095306d98a8d87d13f12f5cc930ab08727e57c2ec6997514a5cd1b0c92bc2da558ae2fae898a2b6a299110254ca39613bc17669a762ce29e699630b74fcb595f2764bc126cd95660435c5990714a938a5aa61926187789325e51c61a366c8af8ab15e6accb98309fa0ea2857a3654c6d94f32c5145b96319649d370aa94529e6989d2be1765f52f24e24e35cdb16a196a9849d5f25e9b84f98628c9fa162ca868628b51b213728e10ebf8af2aa6293f0c53bcb715a2442bca511b18a3bc5b98616e548c08c324c4fccb0fa16e69861a1615e34c9f276718438778d321628c9f89b15e5b83f8fa0aa4f88689d2c28b88589f2cc488868811d420c7793f13e1b25b881122558698ab5cc3144e9272d41566293f4ec2bc9f87d28e6b82dd1716654c4e8d706f2aca78750af294a39760ab1bca91262a608121c9f96e4dc5150b2c615e558d727a07d2dc7f14f15e2f8ba92665867c39a2e2acb58a309d24c5985193f35c0b4869521f42fab58a317643462aca12e2ec4e8a927a4089fa6e2945145593721a2a6d09651024f4cb324f7)
(br 101
(k 5 18 0x4f9526b96b18629453c9311724442cad1b641c6498d2c61fca586d9c62ec7b939)
(k 9 36 0x574d715d2360fe6b89f34cb189d1524fcaba6e2c62b6574d328a2d427a6996e1ae9f84baae26e5986286b96e2d4488ad1924fc598a342c58cab8b312e4986b9523bc2c65595f29a25c5b834cb742c4f855a0e61c9e97621641d3b16317d30e5d95712e4e8698971523245689d3228d834d5b4352f13f1472ba9b9c60b7147554a997546c598ab2b62ec7789f21635d8115b16a244699750fe18e2e6ad8b528a59c859532865d89f107152ab85d95e3bc42d3f30651c8295530238cdb18617641cae8c713f38d650bb52c28e704e282d14654ca285d314ce89d20a5349d95709b98a664e498d13a2d57d302584aa9651c69c8f705496e102558990b71026395235c595430812ac4c88d14f14431c350ee6d835d650855844386d1322359506b89911e54cc52c2ba8558851224d84156d154568429661652ec750b28912722b5b13366189508518641435cc555c27c5d94a15f4f4a3946143264a689d16e29a51cbb2c25a8b58b5abe4fc9788d1326049b8ce16135c7d061aca5844f89115251c3157d2a625456a2e1ae1ae9e96729e2645293716646c35cc718626c5a95e0b7274618bb18a6481b662aca19c5791b2a64dcb08579862ceab8a90fa8384f420a19cb72be3243187542ca38990ab25e8b85589918e51c6183f60c2ecaf12f65c9f9ae1f4358a516ab984143a89d1650c64fcab2a64dc5857d1371562a86192a2fa31cc514b41cd714a2b4d91531b65849789f10e2ccab99d1732ac18e5592f2a6254d914346ca69de2ca2c6628950ee3649f8c30bb3bc4789715e2a62ca5d98e0ab2ec6394a2fa18a6d99b4e430c750a91b2568288a933a5845d87527e57d470b714716e15e7798633862a161f4e317513618a2dc64956156b28bea8e21c2e88d0c52644f877864976b086b8c56a4104810c92cc1f4a50a5029a2e628b0956ce85d94719b4e4489c70fa2a4b09c618a4a8a98e32d435c5da7a27a42d373dd27)))))
(br 149
(br 123
(br 101
(k 8 22 0x45d4f2049b89496a2bc22e4ec6f43445cc908ba1a628314731462cc3485a15e288398811d4152408b78b71cc3d8a318c102528af67c28a4a4b715e4dcd90b729e2bc53c364af45c2886302b4eca48ae0b753c2ccaf15228d050bb14f0e62cc6490d2dc931ae16e2944093f33e58c128911a628c4285196a16a4985a9661468290e0814a4869370e63145782d0ea3f852c7f1072dc6b8a712a294698948c92bc5bc18a2e2ccab08113f10e106559431269487b29e7185a825c8331e67c428af2de9486114f4142bca327a1666b89f98a25255842922324db)
(br 105
(k 8 20 0x45cef4a4215451291fc4a43f89329c14336c9f22e5988bafe28a9784094553c42d3708128c1b64f84f0c25d44f47516a4c86552954c6285a8204db2ec628a3434254aa89923451ce306049f0fa1b445902176338930851fc778c520e28cab584a38d9276554398c525a67c67cbb2da2862793906a184a98a325e918ba96128a1fcc090d14f13e968931455f42cc3faca2a62cc538be09eaca94ad60671fca98992ac4a4469de1292ed071532d4a505289990294894a8a0e6ba851073264166bb8ae2fea984f94f38c5950d086aca3e853c419021ac13c7325e094308b521caa8408d92acb7)
(k 9 34 0xa98c92ca2dca194b14a524a38baa2e254aa9450b75fc4ec5f1264dc2bd0d0c94bc1c433a520ef2eca30584c95bc8288712a294a488311628cbfa162ca28c97a462462ad3f0418af60ca991711a6e49b88731a4a482a9e2463f83bc2a9373249f10b14f2ec9198d12a4149489d156294868b72cc4d8e316a09d15eb29232d24b4a98e321a5d4a496d28a55459852a7a13a2a98d1124a44a90516a1653bcc69cf1225242ac2f2da4b49e83daea51c5b85295e35c2cab096d27a0545982f4145d45294927a2a85588d27a4a8a394b27c294a794716a868c1a8a2deaa85146f09f414c197f1292bc2388314652d6709f2762bca2a460829ae378c3a9e8582da948c65d52f040a8642ca28529264145b893a5a28c5989115e18349ce3165434972ecdb10b15e2cc654b70a228a8b8a72762548292914a38cd913215e08327216caf06f2944e897b3a50cbb09d14a5396916a2d21565b92a1634bd0b0a2b3ea782acb726c26c434af24e414c19330e64b88b94922c25d3f0ab21a20c9994327c3647f0ab2640c65b8992a60b49d9431521d4bf8c915e5188590e06310b1ccab28621c5185599251cd704e87321ca494720a29ea98e59560d691837ae614a97855873264554a18c6a1a514a792f4ecdb12f2d69b8604ab1321749796b28e054cd8c094936c4b9650c6514a19332aa2dcef1831de2ec9d85a9321765587505936449cb194a15ea789d93e14a29e438ca95e58c549831568690538cc5)))
(br 119
(k 9 28 0xe252c2d9b61c41c46314b35c9797d1534cc9694512e064bb3a2186439750bb51c49c14a9393f10e6d9c620e51c979a61464cd630a7aca28cb993b0db56c4a5610db57c5d5630e3524584a48ab54c29250ce352c36d450ab2528292f31428aa59750a358cd90c30c338cb517528a14eb2905112364978a392911238c6994631e5b8870d72a4568b520425238ca2ada5f537069cd9254b290509356c5685d98a1b23f89112e1ae5480e66c92a69869a8e2ca388870954a4578b50a2a5225262a5e4dd1705d4bb25a49c43a2e4cca289314e4dc4b8af1b6594c91055540d628cc89532d6634998970de5f4bb126554578b5133296594cd8a924e25d7514e2647182eeb194520e49c499764a4db10e16c568558cfa961652d434c2b94e2525d8ab163294999b614619c4a9290950bc5bc871265b828d752bc294b9953306554458a715e24c999292b68b98a4dc56c2ec3794510256c6c87534e26c55aca648a28d94bd1b)
(br 131
(k 8 30 0x16a4394b16e1bd1b0db29c4f8af2c614e6485194b0de5ac9d96313e65917292645650729b6409672a607f52c2b98d28e32cd915f28e58c48ccb2549b832c314db1262ec6a54b594128a914a1545a9553222550d050cc55949d09535c6452f17d08dade33a2bd3f2c61768689d1ae5a56512a714a39530db51497a522ce4fc6b81266d8b52c2b284fca31a65857d4a4729550db25248c950af2ec2bc5da5e51c5846ba962526c857a2e0c332d1b56c2ac5189b13a2ecb594718f1462ec4e9864dc648658fe2eaa586b049946698b7a7e998409292a622e9b94b0a721c595630b4a526289d1461295bcc316936c30d3b18b4b432cc94f42745d87f13e13a4ec559492d22345498d0aa5d450ce5055294594c527e5f4db15e54c5a91b1b24dd27)
(k 9 29 0x17659ade5d95328626d0519616e5794f0af27c204398ba2aa6497d15b27a5cc648b34bc54d4708298a274c88ad1662eca59c618a3589387d28c16e9388115a4f4598cb19259c4f8a325e4382ec2542e96e8b9390d952cb18979665941565390e0ab45cc50d628cd30992d44dca509d10e174b78b70d64146592716a5fc518af30c20a9b8c34fc0b73146182d90e17c3786349c254af04e98a828b30c53240b549cc510224c59991264558d328a554b98cb2666d82ceb68b6b2a4a97d31a6046196110e52cc893d2ca4fc428a516a28c828db4a44148b839462a361d4529950d726446c710db4146493b1661c6439671464dd271a64bc9992913e3649e92e434918c096f15225e6c85d85d28a699952664a95515259457d0513620a598ad16a22c3fa2e16e6284f99225ea38af8bb19153c3a9764f434d490ba2b45f4854bc4bca4a0a2442ec7f25a27a998254bb2a42ec8b30225c649ae16a0fe604b71ac604b799315616e9790e20a4f46598613226658cc98b72e626c488b312e4144c89f25e6b8c918632c4392d16a6d80db205612a62549b8a915f1769e92d2fa6b8b510e5fd270618d736c5593d2fe4bc2f8a78b19494bc2de6dabe1ae4b89b15f30c9d97622c5a8c926e4e85394616e30d3f01bcd397f25a1fd2727a32c6c8a91465b8d338d0b))))
(br 134
(k 9 31 0x2d41c66189f0a7ade60c6597614738cc710e28e649ce3152308745c52d3926e32a36ca493b22e3152f25a4cc6986489785b9612ca2c26d9494ccb3853d9b4a45197625e1769493e4dc4bc44899a8a9688b828d2925a514d34e4594c712915b12a999860954cd4706da76719de2662660d69196352c0ea4aa5a4dc5352909f21c2e8cd96328c4885db1a2ba5144a57d31a5842e8954e458ca794d2962644f8b72d2514a18be9674cca48e74bc4bc9691b2525246189f7144cc978a331a534738c725a274314638aa648949230a330d4705d8a5a66176bf94625a48ca7943266b188714b29421c9f08745c39d475941233145a56525a514bb19b2ac66cb717318e52c9d8e329257ca99612de634b52ae2524bd7f29a21c60d1b13b25c25261a8e1764e84bcbb28c48c528b525a488cb09497655ca29532fe1229191b18e2dcaf88734c56c4ecc53244b4bea726da0e306176176c686112a1d42eca32c634c59d3348c4cd3f12324c134ef22e2669b9395542d52936c4395f1ce2a44b4ab12f1d4428951225145988d22e54c22eb185aa5e51463845d6327cc69a62bc50d7f27e09f2cd331532dc22e5d99603aaca5acce9530ba9d8d0a2e1349783a93a648528bb31436d4716d0cb5153913b18f2fe638308e21764a89d12251c438b318a34ca293938c325550854dcf7)
(br 131
(br 139
(k 7 24 0x5d8cb48ca3939286314b72ecc315a1765798f2fa324728618d71522bc584b395515ea28ad39c5a8a294b2725f4c799619630c9b0c32ac39d530d706b2acc509548d331334a45bd3727e1ce4a47795d4bc2049783592905d20497a6625221d5314b10e10e949a70ae29d230cb4dcd31330d709e5d93a2be34c3144ccbb28e514ce9552d22749527e4dc94a3625e5949195518350cc7)
(br 141
(k 8 21 0x2bc5554d1322ea438a3a8653caf8519de49c6384a94b38c9f9370559de2c29d8519332bc9b9432aa57c55499a7e26628d530ab31d830a989929a27495156102a498f1de49cbe95d2ca4fc9bade0fe9494d1cab28ab1322c29488712905d49d91071b06aa84798632c49c6752920c57494a763222c95316f3069f84c92951c2aa276b29c6176b78d3156a489393b1a632c9105198a24caf88118e1f45494d324db14b1634a4aa8951864fc5294928a4cd5b)
(br 145
(k 9 28 0xb28e32c66d8a915e28c2dc638628c67b8aba8e1565d84c8ab4cc31c6558f4ec2fe7b8c218a7443159528a2acb398125413432c8901a47186d5f5991326e46493b3141697528eae8448449764684a8f713328cd90e712a364568cb17616c6484fb0658c2bc7198e28c5bcc196b4dc751392ea5f4c68c72b62ac2dc649ee2de6d86da9ea9849c9508736c9b96308751c638a39465ac6cd3b08751460cab14f56c13eb3a660db5744088f2de0b44685d0251ce9c94f0ea254de9654a42ec20cc716a24c6d85793e272b289d10e31e9389d8af324ab8bf8fe13e5b84f9b20fe3086d9460fe478d33dc2c6ae96529ea584cd751ee52c55aa6b092f0bb25238c51c5db1e364294af06d9a62bc9390a4bc34d330c90978ee5d8b513214a5b86493e25e939ee25e2fe58caa9471a64e4ab9b63dcc50a503094a365752541b2ba98d06a56c2695534211221d450bb2549489d2344e45d86d0fa0b45a8618c52645683f996156648950d323463946ce8b7ab6e58adb2a2c6d39751a74ec4e9290af5846bd830c562c1c47b89490e2de6496313a394b2afe2ae4edad16f2c2d18bf8ab28c60cb0b6216f56cb197d5cc3dcb78ce2a62a6ba92a1615bc930f7165192aa99b15a3944e8a350c574a1a5e094b3e6d9552ea4ec658d915a2554f13b15621c498a71ce30c3a8ad1b22de36cbb2c2324658ad95e2e64a8ad9462b65bcb29b70de21cb192f30627c4c9ee2ea3dd3316f12a50c7ba52c78ba9434b456ca1a960a3554295631522b47286c96e16ec1861933146658ca9394a40fe71afe14f58c4797615b5752f0871864b49d0c319636cc18c708f21cc959d91)
(k 9 31 0x1466489d0e32ac59429a57cbb38c324a31613dc5ac7315f58c4f452855112408b51432749f9b62b4324af25e12d58cb70db5f416731464ac6584b588f27e2bcab92f2e6b78584c54cc161394e354c50cb29330ea23cd70b28a5976534db13e324578d72c223c97a9e0b29c650c7792f2765cc5788f34e27cbe8b79ee5d9335242ec9989913a254a187b10e54c4d96b2764bc648f71de6c8528ef10e2dc6497d14635c35d532d627a5bca195313e6d84d8d73644f4719392fa559861c62a43e837ade0ab132156b79b635cce837ace525432e654c05d8fe6d86b13614c31ac65ccb58ab2dc2dca313b4bc6c828c7508336cc331c49c99851afe32a50c9696716528d630bf93e438ad27251c6b8bfb9a2b6e084cd671b650c9f87502890a1d49caca1c436ca512d31e7b827eb0947302b1933634ccb6a36ab485292a1b62c6b3a9a5745945d8932fa2dc6382d11a0d463c4e4930fa584c095d294568d728e2c2c689c93a4b59d04a8bb59c6997d1ae53ca393351459c5945d9632de5a4bf8250a2286b08a936c1864e4db17627d7d17d5145b8ae97d2c6a389526662858d912ba5152f0584cda76ae8d329e534b79432d62bab48deb2216f50c5b9b519624eaeb322c2c6850cdb35c4ecb492a2b4a3a7a27a32a35c4f4c5585534a45a5c51522dcdea52664c69d936a2445698b3826a45199f3066045a97d33a4cca194d292324a28e51ee9b955))))
(br 119
(k 9 35 0x14911e14721c2ec5a9b62543e8a90ce176489c61c66c85d97d15e2cc2ecdb2ac1764493e15615671a722a62ac619ae05a5849787d1aed48c31c65bc3b97627c448b325e21c458970a19866b8db1ee2a4828b520436c5b4bb29a66c5297f1869481125d95d11e2344c8a550c254e312e0e32ece715e2d43b8711b23dc978b35cc414ad0b29864d84c8c331d2716e082648d30362a1976264399b62ccb996310e286a392f2a624c4d8ad1922bc828d916e34c9d8c727ea795b10524e9b9452aa14904aa7624e948b536c2d44a9ce1b6525332ec4381b699a8653d550db29e648ad02ed6549c2ed431a6554499462665b89398e56ca28a4945192978719334dd1b14314b30c4d8ad10e4bc5787198e2d44a4f71ae2dc649a91a64fc9994d18d524ad9454b42364bd6325a27c4792918f2c62644987112a55862a7239ca385da662a4524d70412cc578979922923dc9b15a0d35d4b28c521c5854516112a3dc4796a25e5b8b2aaa25e9b89da0a0ab1ac4a92915a26c578932aa4b426d0530d17)
(br 155
(k 9 28 0x6b865a3605b93f09753d1b15a2a4a9a0a4f4b78731ae6388d92a2362365b96727a23c568cb28c0a9414c739c20a8da6627a2168d89113e4ccb5835d0b2c657cb71a638cab05b89928a2444a8d338c6295e14634c32d1b2cc8716e214bf94f27e1743596326629c31caf0ea24c394a50cb67c4a91b15651432ce748c554629bb35a67c99929156254a2a720732ac69877136244568a31665247293b27258c5794324697812a99a7a30261c6598e59d7b10527c574d3306174584950d35a4a7a16266a286593356c59d4309f4ec4cd392c64fc3951b1450b390e6994a0891cc27a6b94f1366993b12e2bc5489115a4e4b1a5e1667392345c21c518a7a5e12a7396a0b99662ac629491522550b2a62bcb185ba661ac5197d10e294a193b16a0c72462bc559ca7191b49c4bc5193327a4ec559271552ba2ac5991714a3151b3242cc36462aaa54ca3891b76324b48c0ada57c578e701d4c75542e97d2a656ca38c928a4e4a190b2beb083b8c74bc132a289c98a34ccaae60d318a56ca29732c264c398a915e91a6653c18abf83daaa51c5a84fa764ccb195f29e71838c9f4144153d17d2443152709995624cb194328e4bcad8a315e514aa8d335c654cb0d7524f7)
(br 159
(k 0 0 0x0)
(br 101
(k 7 39 0x2ace730650c698f70f742ca497f16e1265d975336554b78a5366324ab8f745c3f8af28663d611c69e89e98e27aa79812da63445d692fa57442d63085a7a674b698115a324da97529a53ca498d2c62d52d2d65144a435d3314a2ec858af1ee34ca487f56c55c968c72d663cb796d28a5a4ae98129653cbe8c912630c73864b36634b195554c5187b9b610b27cb78c915e634aa95f29e674b58db2929d837a3618e91939)
(k 9 33 0xa19332de5cc5cc1746b9022745992f0d72acdb0ea27cbb1ee2944386b99253ce70ab2bc5cca198615f2fe5bce7292534ae9692da634b394f2526c86193326c186a191e1ae53a4e31c4ccc50b2a529695316518a2965a45b92725e314f72666344bcb31ca2445682dd2711a23c4c89f18e63c56863a860b749d730b72cc2dc931294bcd70ad25e2dc1b655d2718e549b114653c49933286c587b8629526484a436cbb122574639ae62ca1933126294518b330c35c33a9212f2046494318e18e7294914624c6194d16e4cc598a52ac18e5ac5685516e21452a525249992f093aca6da5a19b30d470f754d0b0c305ed6349c49d6150c4783995e57cc794912712950d6712214329273b1624e9685d95a1b6728b3a6653ca9a7618a2cc5d87ba765dca995f13662ca78af2de50ca39a65544cc4790b1a62bc9792d1431ce63899aa60bb3249d1474a45bc949860c32ec478af35266c378c516e554648f72ac4bc395430b9ac2325330c954c31529143574654870c339c18ebaa5a0ba2ec4296f266087214b709a274578b3156395650bb55416e938c7414d745c2466391b20a1fc0e72ec72a4e51c5188f36c31cd91233143141bcbb29e4a4519ee16f30cb5955236998ab052a4630ca696312652c5194912a2ac998974b46e50b08f0fe2766384798a15a31d470c753c9690b20a244729554f421c8d88d9ce3644f54f25a14a5a8b7a9212349c7f0c73dc4f50b29c4f45bcf734c0a939c568628de15a8589112d30c828e509a50cb5a7a2768d8d30f72d49c95557c18e918919ee4f83145dac65bc5489325a30c2ace715a4147296b2a634caa89f2dc49caf38c31caa94706b97f4cc7b89798e2ca9687f2d628ca38e34f44a471a162ae48cd30948c725a58c4d8831ca34c6493325ea18d72926d88b8bb18e604a68e7192514c699d2aa5aca48a32722d46d8d3276af8618f72bc34d4f0c746d5b)))))))))
(br 137
(br 130
(br 99
(k 9 26 0xd39ae0fa718839735152f2a61aa2a4a682a52f1f55718f52c2166baf63a69b86293e2ec9a94529456d5d166554a689d26e2bd3910b6f441c5790b09d4eda909d8c21ae6c97b12e2b56d0a5a0ec084f8ad9c6a78a799613e4e49289294a13e658d551c1f48594b29eb281ae41d4b1c664ce8b1a6c49b8af26a13eae8a90a56f46a9a92da9e8c087d27e2bcdb04fa5e25e6c8929572ec9c8c329656c6ba062ba27e61cd72ea55cc092512e2a4418ad13a13e5d86ba8a31ea58568bb40c15e6ba8e0af55cbf90315a2ecc39962ca514d499129a554a7897afe9c84f8d90ce2ec9e95728e5ba2e25e55c5589798a4e49d89729621cc088b1862bc315653bc1528594f27a0b714436ca90fa1ae4e87558c5146ba8e4e442c9f95a1b62ad030a511e27c6197627e4584bd6327e2745b94715a8b8294a7a8eba826cd918a5784e8629ae6a8ef49c26a1d4e309396e418719862745986197613262861a0632c6a8ab14a1c62ecdb0992b51b)
(k 9 34 0x9d30251c5520e27c6d8d7354189272721b4429651520c2b68f324a2644b84f45509d1563085b8b595e52ca3a6624e4ccdb0d71b6928998af22c2dc970931b65485b85b8930de6bada0312dc4b8931b6208558e316e35c579de264c50398db1ae1c6979aa4e4368850732a49a85789b46cab89713249d4509d1ae20c2aa999252365944190728c9386d13e3cc428971523e82993924e1372dc209276044c88b0958b18e61ec439250de2bc478319565b81bc9b8ab2dc1bc8105a1d4468952742d88b35c4b8578a313222c4b93627aa18a93641ae5b8e32c622c2dcab0fa24e4f87f2668582bc33937314a504e8af1364cc5498a25c85a2e40c1b242c9c86b12e36c54a4e4ccb31221c65c4aa90b1b22cc798b729611e4fcd70b728c35ca58be0a34fc9313f40c27a2dcf31b6554a59392b624c71a9e1ae8b87193e2ca15e244bc82b296184428934ccef1551b28d9860af2361de718b730c46ca304a1cc428410fe224a38a512e2a4ad038c6c93d14a998612362cc498ad2169b81f43d86f0c29b90b12e0ac478731264e4568c527a0b42f89b0d254885085a6e58ca78c30c21643a93b28eab9251e652c4585786293e61ca98db1862943095f29e21c9291b0af1d44cd630c552c5b84b0b20da5684b92621485a0e40c2cc5b87f11a2ac364af13e24c8597f35c15e83946658628cda7a364515b120e56c7186d8c313b2a5330db12741d5714a20e4ecaf8ce20e4b8478b742c46c14c9f32c38c2cecd9b255c5497b13e5345992721625c92a5e20e27c930db40ca1851d0320e8b88b8514d896e54d270af2165595728611e51c9307f3366c45594303f9022b8932722443094a1b159caf94d1564f49c95b12e4ecaba5e0ad91e4e91730cd70e311730238c550814949d96513618a338c315e256458718671262a48b88b15e998b33bcbb))
(br 134
(br 123
(k 9 28 0x6389b27218e9a8930ab3545784699621603e9983393a5b85588d16e718778449a63545a85598a3094314b2ec2ec63a9e17129e24c611326345a8bb13e9d838c409564944485916a20c4c8b716631c5d94610232c9f9e611a126308a31e63547794f26a38c27caf1525b45d8912d2a38558cb08928c3099219619629a6e0ab216928bb2be2bc718f326e27c4ccb31923b81acc50c72ac5489116a3cc184992be3bc598af052a7253c5d95534c4f8274892dc2941d0c709d5a45d8af1322144a94f196314530613545cc4c8af2ba0c7274b71251aa2bc53196468469922722ec6a965139314408c94ec166998ee8b95314719615d5acab1922442995f0ad956578bb9761763d8cb8992d656cc69692bea78b31253cc24c4ecf338c2ad3314f1925a4b7135176314bf8b32b651ca7aa615e2ec31d3b1dd1b22e2accf89726ea989921624c32cf315338c2d2578bb024025650cb1fc4cd950b727c2d4578d50c518d2bccb5fc3b88d13728c32c32c6a96e2945aa7e12e2d42ac7f1843244f85796e4488b96512628c5a94b2662ca5b846a7e16e8596326e1dc8d8995cc4d4314b71522d49289510a4e85b94f13e5982d24093e176b98bf96e176cf852a9e32c1753f34c53c9f8a993f32cb589f4ed2b)
(k 9 31 0xd507d07d07d05d9b6258a226cafae6264518a509d2bc224d52dc4e53b05b9763b82dce321c27c5a4c5216a3838cb524455c970af2a43088584ad0b34c27d651aa5543093928e58c3a8914dc28c4c9261651aa494ad8a5136264b72cc648b08adae625e5a52f574309c650c2ae97a8e1a62bc459b61564489f86225e4983a90a09f8c23a9962b65ccaaa361c6a789d12e13e9a8a3a962aa9d820cdb1a6928c915728e26cbb04f9a651d3718310e548b595b1b634c459432962ac38d3f17632e2753b17327ec79351964dd3910b604c709f9c66182dcc5176604859e60c310b2dc2949f27231c919a62ca7984fd0b1bc584a789288d0c24cc37a16224c39391562744cc771923cc9198f18e5d8294bb0e663c558812d2274648b310b2dc5a8a90ee21c6a8c74bc12b2ec1d42dd7d16a2742f92f42c308d534ccb8c509f26c379231321e6558a918e3f86591e216a385d88d28e578628c356c4fc9345c2660a51564498a584a993527623c1129798e25cbb27e3543489f0b530263c6391714a5b844a8e1124384b9221222245b9b61332243994d2b621cd30a79652ecb30fa1654cc2ecc530c1aa62899a2e5a49a92314657811222c3689f31a3388baca52ca797711751c5489316e5a4a98f314631c4bd1b173494bb26c1921d45293b15e13345c4997730cbb1524fc558b516e48c8d87f14629a638d51a621c770a384d98e2bc9989f2d4528db1a625c558b70db2ec6d45b83a97631c4aa9a1b63885a92f2c622ca38af2a628e309650711bc2d98a25e438c78d314b31d230870c72bcc338cef))
(br 146
(br 123
(k 9 28 0xbb1fc6b8ce2341a4991e621c4d86293e1e61563cc9c9765b89714622e9d816e528f31aebe9b2061294cb0658bb2ac19d4f6043bc25195302234af0c09270ee1657d1de1566b9bd1161066989f0ab4e4510ab1764985589b13e24c408991962ecb30b30ef2ec9387729e24c910530b732c378a511627c24639976264288439260ef2acd70cb1b25985b8d91de6dc938d71762245d0659b24081fcb713622c0e4a306c8ce2ec519963bc264d30120ce4784b8ef1b234caa8a30cb2dc5d05b956288338bb36227cd73140c6164838b32dc164d31260b2468d727445c27cc52bd452862a435c32c671062444f817cd31de2bcb3152274938fa13a2045289f1322cc6596a28e3cc18a5babe2bcbf93b1de1de5d8b30ee8d81dea5ac6554106b18838fe21c264a393953c598ab95e0412ac2d0552ec2acd7604478b493e1352ac6ba7e19553c8b90b16a2bdd105b936136b8851d4f21c234b896918a136bf9552b627d390ef28c1693b18f16b5fc7795613e6b96116617b45caf14f1962cc478bb27e4ec578baa285d8ab15e5483782994707f26c8d90615e4f84fa161dc8384faee13eb585589f24c27c4ea7613f4e47794b13927ca79471662d4750128ce16628c7526427e3bcab35c7d14b4f42c216ea79071369c8bf907246514ab91b32642c498fe28e478d71392cc214b50b72ec51cef0cb16651caf19527a21cb49711ae2bc9f294c7)
(br 133
(k 8 18 0x18725e28a4bc36d5f28e274d309f664d585d8d305598e2dc33ae652c5f565302b18c7869abe4bc8f0f32bebf8a290727a2dca98a9b0e31c971172962be4bcd32fe58d7b052c7345cd351434d0728e61c648a90ae2047995316332d4f0c329657ca304ba0e45c57c5d8b735c13a8b96134c34c9f0db2a42dcab063d6136e2b4b397d35cbf90752c1fd531810c51123023e93e13e5289d28a4bc9e8cf92e32cc709d1b613a6389f1322d4558d322e32c5291eab8c791719b60435cab12e13acf85b89910e2acd90d93cc30ca295357c176bf8c909d25c2886b96ec391e3244b999302314585451462645a88716e27c670c711ed586d8a2afa54d4f0ab9ae9786389f5cd27)
(br 108
(k 9 28 0x8d8398fe14c408a511b2ac4fc4fc598fe5ac9d8ab31c3028b81cc3f9e63e9b115229426cc72bc2943ccb723c22ea38c32a64b8b283ea4e2362082095620445c8f12725c52b061a69e8698a394aad858d1740c65431cb189d40d2f0698c516e554ca93b176638973062a4498ab16628e2fe8b9615e49f92b19249d45029e8b98e699552562cc56893186324799960af49c9e9572c652c4591b14626c598bb2b61fc5292f152214658ad12640c3992206f56c1f8ad16e9f9750675945fcbb23622c24d63053cbb2064fc2dac646c4d96b11613c7f31c9795f30616e53ccb00f98e4b88b8a919630c9391b30625c5d95e51c0ae30c5799643856cc325e1fcaf8c525660ca396515a4e84e92224630c58d5f25e186a39b107360c31d170b727423cbb34c15e639631a649c549694f5070a59451dc2e8412560fe40840aca2442448b9474f4514a38558ae24ca514b0ab22e1f44ca7e5acdf8cb27663855d8314b51c8f04ad6357c2d88b2762bcbb12b1274f52f15f28a31cbe88f6046542eca50afa8e29647a8a2966385da5e18e9d85db0611652cb59832564ec57aa628e55c9392f2d29ea0e0b294a4289113a264ad09f99931c699452c62b4a98af02e91e9c81f9564ac4fc819392745dc9eaf628a128324ad50c41c498e60fa97ab66b8698d717632a2945516514a5b82a4ab0ba1cd8d0c514abe815a52b366c4648bb2862a4c710729e6548b93f2c216ebc92609924e8d8ad22e4fc548af12e22d830578996045b052a3649c8b88b0b6174b08c92042be5298123c2dc498639923e8528b751c2ac6b82ad7929e4ac5690727624c45d272941f4af12e2a49caa616e3241ccc09762bc5e47d1a628e2acc75145148d93b1a628c438af15651c9114b24e53c5685d2ccef)
(k 9 25 0x18e54cad96119263c9d9712ca55c5489f8c095e1e615e6b8c30d734cab18b32c2bc9f06915251c8f0a94f42bca512e1ae27c19d071262ae2a8af0af60436d4f0a51b64d8b18555544bc871060a936d470ab11619c6114758c3589c93b56ccc873294518af3022d4d317d274c712732a57caa854ab6e882dd2b14a554ad8831921a6638f346c4ac338cb2f214a4988313e4bcc192722e32432a5f42e8a341c56d7f24e6ba8a05595e20447947594b999518112e51cd316a1564eca298e16531c4098353cef0b715b41c4ecd716a2bc28cef1963cd5331454c9113d594cd98e5c4aa8bdac22bc4b8b0b32156b38cb1632be2ad032fa296a980c24b8af2c634d3d2fa2ad57019d3b294b088b37a45c698af2fa23ca989d5a42ea30c4496908255b021e629e95a360529027792f15e52c4f8cb06934c478c90a55c48d9071b6236af88d9e6a386d94732a2d45b9d126a234de96118e4f4a90c09561e6a3a720af2746491b1561cc4f92224635c579472a61ae8b88ba06276698559b6296af8f325ead851d070c09ae40c69a2e22e4b88b99632440c9311727c41cdb0d760c57d2725e22e77a8a5d87d))))
(br 156
(br 123
(k 9 32 0x16514619cab1aa67cb3a564cc4e88b12226c3256b0c935c528529a660c12b314b72aa4d46988b2ae56c6ba7e2a64782e69389b116779761b20c6628d32aea78324b727c3bc9f99f13a54c4794f4ec26a959531760c95dca99352dc4799617f11e34c9f9569b84c8c510e28c658bb51c4fc5f454d554ac3e9371223544789f0cb4d44acd71352ecf30294ab1fc7989f1062644d8ef2cc09d354274d32dcc098f15210a6489f09f2ec324910d506734c9d8fa19209f15ca18b7146274d32cd230b39963545554f26e55c54c9a9552fac79a70aa96528a1749a89d4ac0dcaa86b0ba648fa24e458798a930655ca787514a4dc6a85bb22628958d716e38c2ac7f1de9983252716e5d8b30f31922cc9f12751c2a65595721c4cc4394f0a2a56649531769d826a2555318a4dcab0ea2fa438b2ae266c3b93b11a26c518f31661445da46264af0af1565cc314ef266156b289b13e2642ac324af3545943a94b2ae2344c9612aa27c6a9233cc1564eca798a6c8629552662544389b2ca2944c8d91aa2ac8b0bb13e4985d9661aa0ee27cab1de1de3994f27e69867d532ca5fc9f88f32d1701f41d4d515b4d44295e45c698e31163143f8611261aa64855a96136598670779569f85191e0d2324b713f18a0ee5794a0b622c598b21aa3029a95528aa98bb48c4f9692fe53cc7)
(br 153
(k 9 25 0x35c49afa126c08e32fe28c388910253245995618145d3719b3bc67d610fa2766caaa2ca4e8b09271521a65b8cb1c6264598ef3023653504891711eaa8d70fa51c9392f0aa274d50bb2c222e6c9351de38c4d49d1aa49dbd057afa32c819c13626e4da9811de2fa60481947296365172760bf8ef186b09b25ecae8cb206664c78dab02d0855a6a276718b097d1de4ec8b9aa534354ccaca1a63657109a95e234598c92754506c83395ebf89f1c62fe5d94a1ae5947793b0ae23c58c264b538c2accb39230c0ea12b1e15649871b1a1c69b82dcab3145943bc5284a25e7188f3642acb3025186214be92f18a25ea293a1454bcc088f15e3bc489461c61c626a4e85589d314a1afa144469bd1b213a38c659551b22646b8c35143e8752ee56c364a2ac231e9d85589f07a4ec3a95b33255ca51635c4c692a04bcab35c4d8ad19651c5c4db58c8186ba0e15c34cb316a25cdd857a6e1712bcd79c630c36d611059d0b50e31b22d4bd97f18aaa8da8e329a56c6d97724e55cb996b31ac08224ab29438c64a6a11eb088398127591)
(br 113
(k 8 24 0x1654dca594f17630c2dc5d8c329a5bb0615e798a91de16e594779b633254caea8e1d41aca50ab16e3ea4e2da498a78db36a51cb995d29640c9d9aa1b62dd0703a98e28c5d8f31de40c21c6d9772caa38d4aba1569f8cb1a69a829e93a6a4fcea9632765dcd698d2d655cae9712da5359109b92eaa89b93e16d60c5a4a39c529a2548195516acd98b2ae14a9d85487d2ac958639b6136294579760c71b64ac559556742acbb2d665cb4a6a176488b18c52aac88c185356d2dc9593b3552f18316e2ec49cef27e4dc658d30a531c3654f1375544f85aa0e5c49dac20b19b65dcb59ab4bc5b89792218e529071635346453530e5eca5957206584b298128aad86a86752716558465a6e18eaa8bf9a62ec15ebfa0e18e4f94b2a616e31d4712723c2bd5b0d94bc1765797b33a2dad78839a64fca5b762ee49ca39de15e49c7789b98e1de6992f21c55ca596d24e1a67793f64523)
(k 9 27 0x12720636c778a2ae2a392f29a3cc31cab2a62ac978ef24e0643894d0aa23c6ab524dc5282e26a52304149c528d728656d650a6d49b12e25ecce8bb15e2d4b498b0db26d2f5b44e85b52f17f5cc7784a0a548c978b50aa6045796924e28c5488f1811744ea0e54c4dcad96718654c9d94b2ae0fe8389b1a65544e92f04aa283086da5e18e6b89791e0ea938ef0d545ca988b93a1de54cf31631b69b84e93741d4710724626ea292703a5549514722e24e778af14a22e699072ae4ec6594d2aaa783552f644c50a299d3321ae45c618f315652c6d90702eada9f8a2b3a34d651452942eccb31453c9d2a66b4c8a562ba554b29274d41a69192758413a294b3a465dcb898d2ba5b4d6818ebf89b9ae49ca51616f41b4f316d3bc2bc2eafa26ec088392731412b41ca52465c49d8ab302a284dc698f31fc851612da4e8639450944dc104c75556512723c4ac950ce869aba56c2bc0fc7511741cbbac20faaaaca1545f49112a9f94f0c5ada978b289794a9a858483a4624c6494f13228a9784dada2ec478979ae40c938264c73bc2b632cc0a46b88629e61365ac97a6aa384ad55644d9))))
(br 154
(br 108
(k 8 30 0x4bc04aa5e6b93d0fe5d877a4e558810a6216479471273cc5483795e2744593f26e25c10e598578939565549793f2862a452c8b10e6b8519452ec2bc6b0751de4b90b3244bc9920611625ce304ea4e66cad95512e40c4794b2a642cbb8d30d751c4385d29e10e7191b24650cc30799663bc4688f0de16649c518530a2558991c62a4f706112f19c5682a8de53c53dbd15d24e9e88b12727a53cc30a7a5ea182ed9b5842c61b8d348c4fc2ac6b24c5482a8a22f65749f903554c70ab0ab4cc4b92b06f4dca385790e28e6194f1e648ccb0590da0810da3389d3020dcaa93f32652c5509a0da1d82a84a0531547991b1a64fcc995d29624c8d0bb06a13421c8d156a28d19322be21c4b8991762e8736b40299d3626d4be95d2ea6545583703a0ce129bd012134c08590c70b2468c0aaa3cc0a8991263021a86d1841b46046113214c511452a4b7)
(br 123
(k 8 24 0xaf9a61b46f0fa64caa89b0824f4348b3aba1aa5a8992dc1365b8398fa2d4af06993d24e2bd6515d184aa8552cc296648b2a36638970b7069324a90c91a6488649e62be2cc5789710e6dc798932662944c9b92ba266699ae12660c27c8d955286af8f30f322cbb07d18eca8bfaaa16c4990b4cc4e8aaa8e54c598bb16731c46d432d21a638ca398f216a5864a8a1775fd970b335c18e8d99d4dc59c5d8b3b2e22c599bb13214c4d8e316a938649651a69586495318e38c54d552362d695b221e62cc5d93713238c698b518e5554f6044ccb58b72f62cc9b9430ab54c438c712e2d42bd2b14b2ba69c3d93351c5d89321616a4783aa7e1924ac8b1e653ccb)
(k 9 30 0xdb0c928cc92ac458971525548393f2ba2b4979ae34c5298f4cc8181f4978af274b313e25e5a82bc9d06d87b27e4dc6986131e5b9ae2947f10321c27a35c57d07274ad94b2a634cb4831a8a20e5589390e53c9195d2361ae9f89f30c654a790737a25cb595b2c22a4b296928e638ef0b9a66514b292711630cb394b2461614ccb18d325eaf8b51331d44bd1b2a653c1b649c8dabe19c978c351c2c2a392f50c46c25e6b956498ae94b1ae25c458513025148d83aa4e63851d5f1616c4595432a631c51c9315e5a4559de15f594a186dae625e48cc7b362ca3bc4d8931ae15ed88c714446d0356c2d4559525d81d4bb24665819b274d8a7a939e615630c99020d5d34c31cd73062445d8c92ca6dca585bb0211e27c97a4e24e6189390e18e658a5a9e1374bc1fd2718630249c8f28a36c4f94b0c953c34ccb41c27c4c9071a632c32d332d24bd3f0bf9ae4fc5a8cb25e79a160ce12b1ac4c98f37a2545597917646cc306e4fc2889f2aa4dc658d30ad0624f4a38b4aba49c4f4c31691636644f99359467449d47604605550d552c2ac4bc512ecb71271861443e9551a64fc5292f1844dc931810d215a6589b12e1f4a9097976354498a914a36c6589713e47861955266274858ab0af27c3994b36228c6992324e4bc308558c32ec27cdb0672b40d4a91992944fc930a395e19648c9f1792d44e927355070af06730c6589f296798ae8559866044486106723622c4a9452662f2289760fa3a85a8c34fca586190e16a1f4a312e0bb51cd33bc186a39531462a4d3861b0211b51cb72163066d8b49272b436d2f09915a52cd88612941f49f043b06294154af152a28568752965dc858a516327c6655513d2a4658c365430cbb1551bd4fd2331ce3)))
(br 82
(k 9 27 0xcd98e14f49c41cd910a1ae5d89115e24c55aca25c7b8d31963325944b8bb2b652c938c592750d372ca5cc488c31662bcbd8bb2c656ca59435fc5955f57448d3b18f58425d5708b89bb365c4c589339249c2ad632ba26ec789bb5e1172ad7f595331612be156a595b2c69582bd2354c26e40a5e40c176918d718a1569389709f2ba55ca58a1a4e35c6d8d32c232c9d98e24452c4b89f2c649c6984598b1922ccbb0e62be6d90325e998558b09b29586492726657c6c92b13253c489ee15ea9aea081314156998b0ae6594bb0fe18e4ec318e232c154639ee22ea99030c724c2ec939570674cc4c8319162be5585d8ab25e698b09ee36231c972a606222d370bb2a655c3390326e5781888b8d715455cc7196628619032ae4cc4b926cc818cc72062664bcbb1961764b89b9ee48c5d47ba56256a985d92f266da8af99217654d4f1844ac57d3325e2bc35cc729e16431d2708f18e204a78993dc31ca78cb1864cc95a0615ea99b2ca8568c313e4ac5d9232ae4cc31cf71961321845d98a13e458d320e718189172664ac938c3071132718890c218a01e98aae93e4ac574f734c3dd4b0939c64889192640cd5)
(br 66
(k 8 25 0x244244326ca8cb15a364818a94dcb29611ee32a314549aa1036545d98b152264569612bd3318e53c42c1bc9b89d1aa26e628379e66cc2e8d313345cb59470d32dc6c8aa2aae88994bc41c8b8c728e3dc5b8a92ca32c858d948c654ab98a31cbd8ca832cc84e8c261c3326288b104c88b1af25acb08bda06206b98a6b6a744de8628c31aa4a9650d53dc548d949c05f2dc4f92b2060c42e96b28e204551b2254655530b75841b2ca94f102208a92caa5969)
(k 9 33 0x9b9632ba54ca798a3dc48caf0c34ec468ad16618634c30c6b98e3cc4b86b9b654c718274313543550708b95662818a6e4ac1aa6b862a2e4dc2ecc329e25c56ae60bb36c3a8391125785757348d991232664ac9b92f1121fc4390b11a10363c35c932ac63cc50c738c698599ee25c798558c711a25c618b336c610b98d31ee25c3f8c72563cc611462ec3686a90236aaa8af2dc63c2aa5ba666c853d071732dc4ad9912e27c7b9230c32bc108819023649515719b1d47b8638de9394b116b289712673449d1735a5c4ae8cb2064ec0652325e1631d5550629c6998b4b6a18ec68558c51845a497825e63832aa8aa31a5a537071aca52c3098b2bad8863d272962c6aa9173625c4998970cb4dc58db52544cc4cca92c649ca595d3623566c4612fe5a56109d127664619530ea1c6aa86386d8c20c2718718616c4ae9532ec31d4b0630cb31cab07540c1d43092e13718e204c508252c818ab0d41c640d0714f0e63092f26e45c558579962649509518a458b189d18e1d43f9ae0952dc4c8c726e27c4988b15625c6b8551767b8ad0204cb31631c6d8e30c2628628812742748b09d35c5b89707a1343dc8d03d1ac56952ca8d20ab2a47182249398a0f4568c713a0d32dc558c322e54c49cc70b74dc610611aa0c8585271af53cb1ad206118d2b14f2ba4b86a8c71c654ae6534354cb05532a6c8b98b98d528ebf8d90fe5c4a995f0d94ad4b07baba4dc7995f1862b46497f29e4ad3b059a4e2ac4f8ad15e5742ac4f9764dcd88a929636465a0624e2f64ac9b8db1b22bc2aae6534da8938b745c698b9a4632cdc93b0c329681857a5e1ee6a92a1b158ca794b1a629e5fd2318f2fe105871b22b5655b41ee659273162a46d90b1263644e81bce32ec12e30966196458ad0719762a848cab22e6185fd2b54c49c6d9570c21cca595d1524dcb18f319617c4487f1ae25649cf71261863dc9f10345c978d335491))))))))
(br 107
(br 139
(br 130
(k 8 27 0xe736eb78ef2ec6388b0fe60cbc85152b56c2e8871662644f8a98a704f4ad632a61c4438a7286558831272cc176938a728a3f8910bb22cbc88f2941765295e1392ec9b09e8b19769293940c40d470c74dc6a881840d5d364ba94b0c71264586ca8a4ac398639766593f0938c72ba4e4a190728a6c92b0e6274778bb30c24e126a28ad9564e4538c527a51d2b11e354274b315e4dc418c32ba4fcb719913a2aca189313230c4f8cb31612714cc08cb20e6394f0e523c6652f06394a24d530b6a5e5bd5d097a56394b1a8a24a0f6b194340c0a66386394e2b4598b74dd0b)
(br 67
(k 8 29 0x1b216d471ec7f296858832dc2dd7b0ea0aa4488594e0e64984093e4ec1685712222c4d84f44f10a4e42056731415ccb09f14a2dc2795629618a559de698ad0d340c156459922de20474c73122978948698ab0ae22c5bca7364ad87f09292f2fa69a1621695881926354b30c52562cca90932062ac658b192934c9d892a5a252a38a726e4bd3f0979564ec7288511214a19652cd311220c3e9b21965990313a1b25682ba40d3d5b492a160499a69290b58c52c8188f51436485a5a27acc8659434e43158109490223c6489328e6183793d2a4c7)
(k 9 30 0x8597650c9e92d2e6156578a288127a998d527e11a0324085d94f2864aca59390c23643e85d9561ec4f8b72942725b93d21410a4098a2529983d93a276579a61732acc913d2c69382ec5398e3245b8b30c72a41683b27e2bc9582966cb1e39c969732921d4ad9551cc409271454cc4888591e0d34a56d28625a778949e61126a8819271270a540cc716e08b294468e716e2bc4897612239863b520b7295330f31862ec42953314aa829ca51526a8b78c71222ecd49551aa4ac85b0e2da11e5d9332042da969a61765bd2916d16d2ec9284789f294b48939b2102698a792d4a4314d552d3d13d18a9b8ba1694a45b97332a3556d13957c45a564cc19c95b3a0be95e95aa619f4ad4705d28a1cc658c328e5ecc1ab61294ac34cc8ade5cc9d92f2b642d4f27e1b29386c95b25e7785a52b34254cce93b3226544e97527e42c99b721670e69599124e4088393916d53cba94752c0d9294839ad13a4a53910b0e74ad7d2ea535610f35e41aa95aaa40c1292bc3f8999a61ec7988b27e40ca3a729b89689d2064fcc192f24e52c409612fa71462a9229e4ac6059512941c819372aa5d4a6a8608e1cc4e88512f2ec478528ba27c6a85595e4dc204204d32cc49c6f16932c0de5789d13e2149ba76102364190bb0c35a45789f196314691520ab2cc5d92217613e61a8e1a649c5d96e2061cc3f8811264bc5d92918a42c6994d2e25a4729532aa4dd4f4f495)))
(br 133
(br 149
(k 8 23 0x4a84fa0a14f3026d852a6a59c9d37a28e4d4ceb32534c581ecbb13aa98b094f0be1fccc88b515050d927c2945d9ee1ee64a4e21c1274149d2d2234498990fe27cbe8a91922ed030a9206244a3a7a056a0a2645289114e939031921663f88b13e20a4b93d09f57c3dccb4dc2e65d9351929784bcb70bb2cc619530fe204af99112a4f4d3036d5f49ca9893ade34ca38f71615153309d0a2ade6d8f713e4f52d0bb12a5a45494325a27c998968c99250a932c648991662356f3dc0e6378a917c414a69354bc458979a613e9e893abe1a64395616f16364d450994944cca914f25cc09650c321c25e7b9251964cc568c336c3dc698be22c8287b8991fc515070b71524cc3e8ad19622c618b3a9e4f95f26e4f529)
(br 153
(k 6 20 0x1ee252b187d2969385d13d3dc428a51a62526c95d2de62d7f1075149d89493d4bc1ee9e8e52442fe9e9b629296862a8632a2945d9871a63946c96f0fa244b194525e4b4a1abe18ac0955)
(br 146
(k 9 22 0x2ce1b61a67b98333e12e97b2e27626d8b12f1ee28aa588330630d070c720e20ea5991292594530ab8ee51d5f12f5fc186dea0a40ca19371031453dc6d8ab8599834ec79a9627683881b1654c52d052feb08978a912256836d430c53dc9b8c916e1eea395317619263452a5e25e14a7b8bb1b668c799535a42ae43b6e15234c5b87f0d33dc5683b98632457c6993b2ec5a452a5ea58659874142cc4dccb1922ed0353c4ec5a4c396555c5489db622c27b8e517b644cc8a9a86524a392f1654b4b58c5ae25e53d0db043aae514a99072ce25a9798e18e698a9a0a2ae27d8113b5842c2a38b72a63f85d94353c2ecc089d0e62ac4d9b73dc4ec2752f5bc1cc2a4c50db2a65d8c91e634c53cc307f2dc204ab25ea584f8a198e81ac60c71746d8250a254c9b8a908b1f45586730e6042b4b293a3644f4910a2639532c2156b78b18ce53c5687d14e2dc479371661562de618db2c22b49d01925c2eca982793a30262b0e18648a0a1b66f496a8a0db60c4c8ab2064f4a99ca292276b08a3ade6f42cd4526e2344c8910fa3062aca53dd27)
(k 9 26 0x10527c414c70bb15666c6d85116e16e9b89f05d88b2ce5fd63156294b990331c48a7a1761529b9ee09d19c5499213e3247d0b70fe2b46d89720626c36cc71923dd6f1610ce6182ccc74bc2ca2789d1ee2a44a8e516e9689b8e52c25f4a294b25e14a7b8db2a620c8196317630d4f16f15668cbe8a50a616e4194512e22c23c5cc5b8c25d85d8558e66385595a27a1562dc9d1764b4be8db30c2dc7289718e2a4414ab14a5f4a298a1b6a9a0e1573225bcbe99d654b689398e2ae9d831d0518a3dc82a7622ccb87f12e62cbfa7aae8ca86546118a9bac218a4ecb7a9e2c6ad84f43069e99b3326055d13aca8c334c26e52b6a2ba16ec389d29a5f4698ad36a6c830a5a27a55c5d94d1a65f4c695329e49c96a922ce2ba9b95b32658c3dc6ca4e314b8858ca56645b58109ea4e6d89ba92b2855d3d19925a2b4be92f302364a794aa189394f1ee1cc4b8c513e24e9b89bb32332b79a90fa6d49528a11e12650c594c3184415990db2744a85d98a27c1567bad218e14a5d9b21271ee5da9e29e176176a7ae658cada8a17630c730831b63f82ed2715750ca992f25c2eccb02f92f49c6d9492ba21c528950bb20c9e95b2a627c499872dc294d315a838de853c6120a348311a629e3dca510557c4f8c552c58cc09430fa5949b853c6592f11e1fc3888b254168d92ba1f59525a3dc569bd2a529))))
(k 9 34 0x539b625c6389331431cef2a628c10463ab651c429bd0fa15e2ac6299613a5b8ad0cb2cc6185b87bb021867795718e948b8a7a2ca4ac5bcf72ec1562cc6389592650c419ee54c5b8c329413a3dc3e9e6664c58772524f4b08ab0f7186b1862aee1eead83dd8152c30c2d0f34ec654af2a650c54ccb18e55c50ca51766c8655271815bcb2852af23bc1fc5793b1f4498a716f51cad8a7a521e6bb8cb39c186938c72965dc569570c753c578618e71265acad95329653c9da7a50c6584ea6e3029c93f40c39c6553b1e69781764f5032c652d6f0a53dc9789f1353cc4f5531de51c9b92227658ca982ed3b60c648b710e0be95294854a7a5945d8a525e1762a4f70f71f424c638bb60405d98e49a76bb92d13b25e2b4528bb25a1f4c08c916eb19b628a27625c5493936cb794b27a24423d810a91fc578ad28c17d11aa28692a66d8a51921f45789151c1cc2ec4f8871929d9b2296244ca87319631c5798115628cb193f34c32658c62a7651cba92d09724c9e8cb0e61b65d8d32de618438628e74fc4e46d95316152d5f0a334c3786193e28a9793d09f3dc34caf09d4b44fc978af1ee558558f717615c27cc327a54c57a7612e18a5199295862855a7614a2ac5d9863242be5d96e116279790a198653c4789b25231cb38af5bc1562ecc32562bca312b54c4ad4b0614bc15ea98c92521f42e88f26a2946a95f12e26c519432f258c4c89f3dc3f825d431769498a1ccaf94f292584de9a928a28a9d85da960bab29250a32c69e87b93228a488558c5294176a18c60f62ac4889914a27c830fa097102494a90a928c638a532431c5195a2c6594b706314625ca984ba0a2b45da5616e2ecc336d27051a7a5e4b58a914a11e6d96f0de1fc7393926a1469589f07f2544394b2863546985199213a29456a7e1b2658af28e81a0e29225eb38c90fe68ca986f0af4ac4f8f72069996d)))
(br 147
(br 131
(br 97
(k 9 31 0x9f4b53f2725843e949286354db1394d49294506f1042e82dc9d14e278568bb5d413e25ca195336cb586759c15a5b8d1976858ab0569b627a6cc9f2721844e9450db1025d85689f5d43a8ab31c2d4858ab13e1d45382dc9d4e43389721c0db4e46f28c5bc9293d0ce2ecc508718e2764a95315646c8589f146478b7a661761c69e9b20950d631c9f94f16a54c4c939116718870f612a5591b1465ac4f95e14e22c4b93d14636431cbb15a122b79390c554c6a86714f50c4ecaf2668289e8551aa1f45286913e1566743498e4e46c8af2666485d90529e286b589693e5e46d9232a61c6b18594db2d42ed490af21c2eca30e32b46485d8a7244639253bc2165bc2752d2864f4418ad2fa27a6a851ac61acdb0ce22c8d8ab0ab2ec28a6d93e2bc999531b29584ad3d17653cb384893e5f4c096927e364ce97912323c2de9e95a15a6d8a2a6a15a266958db18e2d44f8b797613e6c899ae659c9fb360d960cc918f4e503)
(k 9 31 0xa502ad3d38c29e71a7246c928a73149d855952264a18a191615e9689c8ce0bb2dc439532769584a91a20c50c5593e2d413b1ecbb10654c918a916a27c579de1de6a82ece32443dc978bb28c5682ac488af0a53bc2a8958de4ccf7136364929920ab10e7b82893e3245389116f4b43dcd91162d4568a942c3dc20a9e94e1526a93f038976728398de54c2a4a324a22c4c89196a0c92445d93a163294b71535141c42c61547f2761025a8711124e49b94a21c5189909e4fc379c620a176399830a2264a98e316e8585952d2ec4c88b0a65e4b591b0bb50c3888726e42ca98779064fca50bb5fc5596913a28c54a5216a38c859361360ba604a91563544e89ca8a087604b712e54c25c59069302648728a929c2c29c9c6152164979462945bc2a88b24a5d98a122569b60af1b62946a8811122144b85d13604a4e9924144586da16494518d91c64a47d038ca528a584b793514622c4e88f0be26cbb2664949c92b15a1cc4c87d10e2bc64a0608b27225a1324a5432be4fc8589736c4bd4b12d46c50cd529436d450db25e558859655cc4a5530859b654c8d9392861d47d13a27a51852a0620c2bcd913b30246ca586117629c4594d0a54a4394990db4e4288a90712723e8528ba28c419c616f42c628d913e2ec8d94f2ca4f4418511aa2a5050e30691743593b0fa1b2a59810e5514a9828a0a27a5494306b46c4bca312f3246a8859051fc27d031032ac4f41f8ad2161fc42c9f156302394b298a324db26cc7))
(br 133
(k 8 29 0x7314f0f341430e79ace2d4a58a327e619450fa29416e4f4f327e5143f94b25e28c5593620664859c4e8b566cbf8512de2a446cc50e62244d8ad1ca324489b60a785b9369298a4cca98a30fa244558b31927b8c69631ca51ccb8892c21445489f27e23c4d8872fe5bc3e98e09e9ee394c50fa19c3a8911461fc478ab09e96e27a489e618e568949b2192818d88ad4153710230c8288d1565fc9a8de4fc968c914a27c458ad0be4f4548399762cc48830cf316a28ca70f70f741425cc312228c728bb0be12e9f93d0b74b4649b614f0be27c599ee8b8628a517630cd909708736d5f0f71fc59ca7a06958b78538b30a22dcb78db27e6394f0ce20c21cf30c32b45585b88f314458a30c52d431d2915216f21caf88f29e254979b2244e3)
(br 113
(k 7 31 0x5385796eb294712d60ca194b27e618510d623c7b8969de69c3a9230c33cc9d89b0af21c3dcd91ce2642646d98e28c2dc514af1de254518a29ee58c4ac7505796a254a589b1464897313b50cd50c31463dc6d8d516e5152917526a97822cef3143953746c9c93d)
(br 139
(k 8 24 0x629e62ed2526631e4089594a2d49c9230b32dc4a84394e2ce648494f31925249d92314a26d6f25a31c53d2f2521ce30c26c4e92915a5b94f0e748c2ec6192315e53ca509b2462ac2dca72762956f17f2cc4aca18664751ca494429e6648649222fe63a7a16e5b46192924a6043ea8e13d17646cc909591b3cc5bd533142f92f0a7a0ab185da9627aa482ec79a5616ea7a4a0929e6a791e24a4f5431251434ac6ca761e69992313d24a39cb30692d4949ee14b18a618a51122d4638ab35432418a5d9ee3725787bace16691862a524cca385792f3cc3144f12d1660bb364578b34946b0c52564e45487d1222bc950af11e828629aa1765a89b1472724a4919332860ce9586296a4145698677853cbb12518653cd90c314aa393328a354729391922d503)
(k 9 39 0xb78c309b2965598a53c2dec08691366f4b18ef3cc39d43077b166d8b0aa63024ac9e9221862acb309d1f40c518650cbaa9e3246c96f1465cc9a93f2761768294e244a286b1562b44d8e70a915e5b54714a2442f8970a75bc50cbb0de1ccdb0ee54c4a8ad16a2acc894b0605252c66287d2dc1b65787d1162d4d38991e6156538828f31fc14e5fd35324f713f0a19b6a38628ee6185d8c90f329ca28a53644149b1052d618a3389526a36c3dca90a951c4147d19250ce74ac978628489e647830d2b057992414af9ee598648b187d2acb59572ba5349d96d2861ce1832c67b9b62929d96d28ab287b9255bcd487bae61eeb092f0e71921b6a4925146265350af24a79873936136598ad12f53c294b53bd1b04ecef4945bcc511b286a796731c36c7b85b92b0db39c779a90b21d453945414579430c527c12e9594a1ee7284ad814e49a8ad0db4f43e8911660548b33dd3529e2b47388f1362dc2e8c73245a9534dc15e6d92f2ea5b4728b51e62dc628c317652ca394348c095a0a618599ce2b4d912a5d45792f1b631a53d3d1254dc9c92d05d94e1863065da9e18e5989e94f364a29391ca3cd230a325ea488da862364ac4b89f15e644ba85d27250c6d92d3245aa0602d4a70e64149f85196e0f3674af1869583a98a5cc81a361ee4d96710550c244a5963136c888f0a725a779612722cc9e8c73541528d8bb32a354a189b28a2ccb194727227c524e71653dc3e96716a2dc6193d4a42ed33)))))
(br 97
(br 177
(k 9 30 0x50c136949472ea4d4e727659c9c8d927a0a3a467395f40c4acb313e42c4ac9a9c627a6583ba0a28e48d571031469f8d316e4cc1cc578a316151ca492516e55ca18c71c62ecef0a1b026c4488611b264ca58b712a4ec99871a7e4e49e92b206968db2ce3069fa56554a2894b260c2ae8bb0a321636d3b09d1768284ed0d31c20d532ae53c27d292ec628d3146254a697d2ba56caa8e71de415430a7b021f44894518e2ec96a7218e6c89690b2f2524b09812ba2bca98c5102a39750859b62763795b2ae1b669863ace51c2ec9f0af5bc54d4f0bb18e828ef1390d3364cc89128e13e4e4a39b65a53f494286ab896a4a9e85389d93e4fd0309590321c4a97112b272948cb08739c59c99081174a282de94a9e34cdb04e9b6514ba92533e4b4698cb0be264a30733bc5149f10b1461b65da1a252274499751b22bc4c8a31de6389e9671ce36c778a72061ce5d97f4ed230ab94729c4f4c720621c6296920a4fcd504f97621a638e71de2dc5788738c274968cb0814f49596514e27c77851b0651434d0b123354255751c64153317f0294e32bca986130e42c2ed5f4145a853cbb14f2a6638b536c4144144f2442de0f4af3642ecd69752521f49d8e733e60c958d916a2bd6938215e0ce6e4ad89b604d799b2462444094618f21ca7873aea1167186c8ee0d95d4a70b714e4289498e2de56d5d1052bc6f09540d1b41c798b39331e624c9f81cc952f22b44d8ab24a24c959de46cad8ada9612b34c8d8ab36429e19d0d39c28a5e4aa949286314a9a6656c4e91b10e27c9289327e355050f31053bd650af1ce56c558d529621c2ccf32fe4fcafa521e64ac4589b2364fc82a160a51b28298e09f12a6c90b40d17)
(br 157
(k 8 25 0x4e8c74f44f54f15e524b993f2fe4e486a2e719052ba54c415172be28a639692ea21648d3d13d64c20a63a4a31e9f8948b3a465184e93f21c196518aaa0a2be5da36102176918c72a6514c69252722ea5291b40c2162ec628aa4cc9e9812362944348d90313a1545288f1aa2ec910fa6489485da4612e9293d1460d54f50312913a60d1b1294fc24c9f89f2be2949e923314db41c46c9e95f30625a9491709ca0e8695520a23645d0b2fe5ecb78cb24aa1856d031965bca78e34ac206a78c52664a4ad88f2364aca19a63cc53c6595727e514ad841c871675bc5954b09ea06518b5a0a36d2512350c29eada1a2de718b7a522ca21a718bb1072bc5685da528d89e9e622e27a839452aa57ca58e320a5246d88b9664a533094a0e4f481a56738918db2962462bd330db29c4d8ad0bb2d25245697b0ce55cc194b38c499751e64ac9488ba0a31cef)
(k 9 31 0x52c73895a360e72ae4b42f88f23621c4b89d126a5a2e2b6828779662b66c88d98e22eb39731252b64e44f8af1b651c4a905266818828db2568589299625648c7789198e71834d472a627e0c55bd252722ed2b18e4d416f4fd2b434434e32065d41266d94d2ca3545786725a4d49595b46c256868858e728c77a660d92724a42f857a5622c4e95f2b655c9516740c5390b23624c6393f45c2748d96725238cb58db2e642caf88da7e256b795718e58442d3541467cba8ada4a3bcb58aaa6691a0e1e654c6a896834cef25641c968e71164fc4ad5b45c39ca3a4664449975083a466c8ada6a10748d0310728e5a46295526a52d3d254324a9a4a2464f4968ad2d225c9c8f30e715e24a818970a734d170e714ea1892a7e09d4a4b79472b634d2b0d92dc52cef0b2a2e4d4a390724629d0d21c0d924a594458694f4b4a5a604a18e70e752ca293927e3bc8689d2526384fca2a4655c95891a9671822ea392b2551b024d2545c539432fe51c6593d26a38c918ab8b526a52c5d2564fd0b10722e22e8584954b206514b791b21632d2b1293bc6393d1c6828a380a24b4bb41c92a465ec495452ed25292354918cb12d5950712d4345155518d5bc31cc90de1c648894a9a8d88d92331451d351de15a5794b0a58a598e919ce1433069488711b2b4649551225249a8af16e52c77aae2364a53f091a3634cab85da4a25c4f8aba8651c9a93f42c48ca5a7a28e4f48da0624a8282eca3a0e9c92b36d4f)))
(br 157
(br 77
(br 139
(k 8 28 0x1254f485a5e8383312e53cc71064dcb99530bb46c3dc6289fa1665821cf71bc4e4ad02945698e3144391b41cc913d27418e8395616a4c87ba4631e578434bb2464f4928ad13a264439370f72ac32d1b15e27a21c8d992738828869ee998638639ee6a86496613e48ca589710e604859671224dc5485d94f23652cb385e17c3788595618e5993f15e4e46a93340c4f43095327e264658971aa224204c50f731c8d9231564dc598af13a4ccd30f712f3244996f1ce56c5a87baca2b4558af20a21cef)
(k 9 38 0x17620e17618e5aa164a5070fa5fcb888727e5bc9c92b4bc4948f29431ca910b1964088585da8a5749c94b152d08859071bc3dd6b26609f2ec6288748c4e865a6e2643644e9332b404e9188718a1ac8284b0c224c5287713a17c9f8ad1221bc4792b266558b1883996738a3063a4a39c5593332420a48cc714642c9f93340c21648c9696325292966246798264818c92524fc2b86b25e638e72de4cc598739763cc5ad052bc32c24a2a4ad92f27a5344798e27a56cb29290c2154a98971462949794d314a192d0962743152b41c818ad12218e648af1e62ccb793336c18f48c9b98e4cc4b8e72062ece31330db3dc718b318a3cc9c93f3542ac7992b2662cc6d8c91b27786389f17622c7385d9de5344e8639b61de6487190e2529286395624a20e9193315e628719394fc12d4bcef1b65987793313939cf30e71b665851a6e15e2ed2b0c92aa4ac488a91564ccb794f26e2cc7994b08732c4fa161c64ac1847389711e204459762ba6d9331e624428c5296f1026585d9de18a4f8518c535424a53c4c8a31c6638cb23432c6395e7ba1a0c716a7b87b98a1ee9b8971e63643dcbb10d2cc5189795e4f4d30918e52c621cc70de32c28d0d26e15257891129354514c914f2ec4fd6f1660e743457a5e34c818f305590e2ec8695526e2bc5a8869751aa719de20e9989f9612fe2ec968972da1bcb79251e653c9b8cb42c0ea2bd5529e196488f317629e3bca5155394f70c71ce5bc438a350d1b))
(br 82
(br 139
(k 9 32 0x779765a44992b14e56c0c26592a0973bc9192b2b64cc859b235459c42d0d085a5614c449334b4d31ca0ab41c2cc628af0e65bc9f11e9e8b3a6e1de4dc959252e22b4ad8c92ea41c6a8e527a2bd2f09f15e2ac488b341420a4f45da0e53c439432de27a978430a734c47923166638594cb4e42e218e64a7a4bc7793920e29c325451124fc478c520a6ec5586590e58c5152b12b4dc4151b0c5434e71371964ac4796f2e256c729391aa5d4578e71de5a92b2acb292325a4ccb48870e62647288512225c498d916a4946a8a196915623429c6a96a0ce6389f27e6982ed9f3242ec418639a64cc95a7a14e18e4f8be18a31c4193f16a354498991ac58c7705d9de29c728b52b63d8a78649de8d81cc5591b67caf0a7a5e48ca993316a46c6c9ce23c19f4acaf176514b096f0af4348588f31e4fc53c9310b15e16a43a4a29e6989598a29e6394326646ccb3dc25ea196f2b659c4a8ab13d39ca291b11e4dc6a9052724cd03)
(k 9 32 0x6118e1227b8ef0710de22c6d9452ca2bc4bcc912f4cc4a8839965d8b19330e2584a2a72252438c503245d9b63dc3dccb10e54c2ecb50fa838ef0cb27a5785d93e4fc568911164b45a95b25e8388310e27220e5d8cb10e0ec569b619631cd90f72bc4a553156b196f286928868c94dc7283dc18e7b95e1ee7197f0ae53c4dca79b652c31c8f15a3bc58c5d9372d43dc6f0e31b64a85790e8382ecd92725bcc527e9185bc7ba1a4bc339531b21f4998e339c2c65d8af09296528a27cbb196286bd88b16a1ee9484ba7e8682bd0748c314a19ce4f47289f9b227e77a5625636c58c7b96f6049e94b1ce13e9b92f28652448a0a12f31c648cb27a36495966018d5f29cf70b394921a14c4a93d2ecc18ab0c71766595341c18e83afe1964196f09753c9b88f0c72b412e968c515a53cb495d32412f2ed454ac16531c97a4a14c4192952c4b4b09ca10618a4ad074fc4353305a8974a4e31252cd0b0b192b17612e314408ef2ba53a1a23c2349f2921eea1897a721ee998d927a08b27238ca18ab3dc3dd2b16a3652916612527cad8b329e3bcc715e1c691885a6e394d313713d48c4f491a0e2bc69939125414998e340c29e488cb1655247396117f50c9b9030f7494214818e725e558659b21c659819cf725e40c5998e4cc14e638b342c38cd30d925a5686392f1ee94820cd94143bc628b19b65bc5381915e2c6a18cb29e0ab3dcc91a640c3bce71b20e29786da6612d58c58d4328a7185390742c2de4b4612864a89294331e315751434143bc539665d8828c71c62cc568b51a6324999653951b))
(k 9 33 0x2ad252365bc9e93329a45c2e88d14e658bb09589c8cfa5a6591b2924cc0a6658cfa564b4b2877434435073dc4344595f10a4f4a327e2569b855a4a31cc90bb4a432cb18a327ab582ac659ee4fc8b88f29e29d0516a0244cb2724acb2a1a4f4c912a4bc9990516a4a4d513220e46c8293718e2ac4790d10e2645a9291b27386cd2f2cc39d03073a56394a48a324a3544f8992ea2d44a8b31b24a49e90320a798958e71aa2ace31a606aa1a8d8d31c62645a9372564a4829253bc1ee274236b79768685db725ac5a85d96b38c5953712d2366588d98e4fc7384e8d54e4b48a91394a43bc3ea4a18e8293d2066d84f8c918a5542f9631224cc6c8cb15a53c5a8a710738c4a4998c51aa518b31e634c7396f1b628a9b93f06990e8b84a97625a9585d91726e39c639291463150d10d0ee252518d91ee3147297522e2a55d252638e52ca6bc9998b2fe5bc2b89d11e314358c915a2d44a8cb1ce15671896a565b4598f31a64fc6a8db1de9c8718f71ce31c798db1a69e85d8d340d23)))
(br 87
(br 167
(k 9 29 0x1231934bc458e72ca4150718a55c48d292f65a49f95b26e5247793916636c7b92b1e628e12936c648e70c556ca28c70db34c48c96a0e978970db3bc48d372a64ac33e648b51c610aa287998a234b189ca523bcab896ae626455d3724a192639073dc9fa1a28e8187188285bcf74a4638772dc6290d14e2a692856ae61524589913634c1a62352b28e2b44897b0ee214638a94bc1bcb30f72ec26e97a061ee2cc5d9e61a63d8264b73bc17697a460798b33dd2b13629c6c9912464fc6397526e41c779253242ec2ec5992b1e621ca98993dc568969c651c434779922d42ec25cc90a25344c8a92525e52f12948c9f864a6e4144a49b9961de699030a931cdb46c31c81851d2329c9b8db0db39c6c8f318a4a4bd8f72d255d3d0b332c4ad1b0d954cb18c513a39c25aa295532431465a921965a8659362643cc629aa176ab9ee3064952f2942692f306234b989916a1ee5b88b10e1cc154b3136354b29294345d49598328e3cc94925272314ef0b187ba72958e72ae2cc478648aa5944d8ad2e61769792d1aa192314338f3364a48ef59c494c70658bb3cc3bd7534c43460c79a4a236628c73222549f9291dead93711b41c54c41d6748c0e54accb2728284e54740c2da1925d9033ccaa8c510731c828649ee4bc9b8e74f517)
(k 9 26 0x5d86a9de1968b8732d63646a9390cb2ccb7a5624a6d8a30854dc3556311b5545745da467b88b88d9764a88d88d9ee28cb3a5e24a3dcc70b726e6989b9172be5d44d8b327e5bc9695524a39d0307ba724b4699b51925e4919351de55481a6622e117364cb13a5e49493f25e2cc818c71de8288b88d89527e534b3897a5235439a5631c6993714662832d371de5bc818bb1a6264728ab13e244739672b62cc628c725a4e4e307b8a713a164628d946c6a8558d51969186713524448c539470ba38c338a913a4cd3913925456c92a5a1964952920605ac734accb59c10e5389934c5d4558b72ec66c628870ce2a4a38d519659c9f94d2064149692927c414e7031d2548ca38aaa724d4829291ce4cca6a5e1964a46c8a71162ce5d95727e2ceb191b2ca5e44d9370d51b28286ca5e1567395b20631c91a2e8387187d097a3633818ade4cc9684ea4620e488214db594314950bb60436cef0cb1c6b38990b3a569c8255671de8b83256f12b3143bcb295b1368b9251321f44bcc701d98a7185da5a0311b62ac42a564e45287d25a2ec489967b8314e32a50d))
(br 134
(k 8 25 0x1372ca39ca592f2de32c9293920e54cb892d246308830309b6a392b2662447184acc19ee55c42d530f752cad86b0610779ee53cc946cc5830a0e25ab893324619248ce70b338c3bc9790a33e2ac1758336c659762ca2ec979392dc2244cc2dcf745caf93707e1225588708531c978cb1666989507326646c3bcd31331ee8b92318e0c2b187180aa31ac66392351c14c8311724c6488b8f70604f718cb98cb1ce3099909f5a445c4bc672ac9184a84a87f1845b9650643dc8d92526642c0c88116e6d89c9265d89c8550c4c5)
(br 131
(k 8 27 0x6ca9e9c87122e096654b70db5fc4bc1f17f2a6a383152b46c45c4485a20c214a990223451d7934c1266293626a4e4409ca39c51c34ca59332469c92b0834fc1cc829ca658418e523c8182c8309ca71824cc527c16e699aa1ca32c339252065e46a8611065585745b92325a2ac8b8d925e729291234e4b38a589f2f242d2531c25e4287710b10b2467b8c20f7584e512a0c718505094a9e59c958932c257c8280ca36216298d097924659c818811122ac428d3362929992726d83086725262848c8b85e36c4088513e1748591615f29e18e9792d12d123604b712e2367792b033ae6628e72064cc718c234c37692a7220a3144a92966455058d0525e595172f222e6590318e20a8d90b1174b453d2308dac2b888292f4a44b4e3364bb17125e13e7b85d9562be6d9370ce2544788720a35491)
(k 9 30 0x5fc97851d4b176448971373643dcbb1222cc55a16246ba9530d93bcbf97119236d250d32541285ba6a0cb1252ec418991ca25c6a8c91814d4ae9ee1354dc779b608936cd31372545e52f46c57c56ca3a4a738364738db2e29292d12f26e32c438951ca4fca7a1651d030438858d351c9787ba365fd2511b39cd48a38e54d4236929ded09331170919ee92a720599ee2c2858ef2669b92d5940c942c42d470c21cca993727e14e32d230a592e2ed1b0e724c132859b61813dc45d4b1b677a4a1474944f8832462ecba8ef4bc128952666285e4bb14711b2c636c1654b11e51ccb8891364fc919ee14e9788d9de9286384a2364a88dada059a163bd2527c53c65a72236d4885ab69484dd4711b3949c93311224494a0a08293931c738912061fc4a9331aa34cb392f1de27c62a6e2ace308d897b3a22e929472ce32cbb04b96e23622e65976264438b198a4bc3f8d53dc3149f27e1253dc9c8315174a44e4ab1171de5d8499964dc9f82ccd94bcd303596e07d34cf706f32cc18610991a64b89111632467533065a2e59c2f9470de5d85ba7e2ac3652f42c3dcba93f1562ea36c7f0de53c658ef26e4bd2311b14b34c558bb38c2ec558d926636ca38e316e5949a89510e738684f72fe62c4c93329648cba8b328e36c7193f1ce4dc97935236728196b18e31ee5d94f1664a49f8449b63bd050bb40d2b)))))))))),
(br 92
(k 9 27 0x18e839764ac3f93f2ca2448d8e528e5a5172361a49f88b276264d288f08331cd309706731c9f8c321c31c9d0c732420d1f061a7a47c3789f25e3b869a662065586995e11f1dcb316e18a31c4e855cd32563f89f11628c998bb23e858858c5a561462d25d8d32c651c9589d1534fc57d03122394d390b12b4cd3d085a8abe84985db4eaa84e8af9763324989fb62b08b48af27c1769e8cfaca25e8597d16b4cc5f4c089f51c48a0e0fe24c58cbb2861166389e93a18aaa89fac2176838a3a166050535c0a521cd312e3245589f0d320e8190b0c75944991b15e2dc999361472be6b8bb0933144d89d2a412315d2dcd34f42143910e2d2468d70d727c264933021ae1b4a912206f35cab0ab2ec31c214d32941469d9472aa5ccaf91724626c19c528d713f4acb58b721669834c8598eab8a915612631cbb0ab394488c20279a630891a561465b84daaa10e6b8279562bc728bb0bb27c0da5595228a18e9dad2628698a38ce4e9ee16e1462744fcc535c4b858cd73dc5990b09f1ee2bcbb13646cf3)
(br 82
(k 9 28 0x63819c4e42cd5d16366cc710610c40caf07a278b18f622c6597629e20ead93b0faab813cbb51c95855922045976ab92e22e3bc3bd1f4342ac9d9a62acab86b1962ce9d96b13627c4598e60c3d92b12235c4f4659a625c342b4a1a18ebe81dcab57c24c698af2fa32c6b8972be55d473dc0751265bcbe8d731cf728e40c648c315e9f818e9da7a5f43dd730cb276c78b9a8e196ab87f206435451791964782ac9d9761deaf9051ee9985cc8b9232764bca28871731965a53d28e27c4d98e4ac25c1e4c70d722c0fe9c9560e24789d8658ce6e427c9b32261c1e90e2562ad5f13d11630c9587ba8657c3dcef5a4d309710731d7910705d14c998f70de3cc658c316e0c24d8832561360f4618831de4ac658d716e3c86391618823c530fe21c20831c6722e3c88b2bc45c1a56f3240933bc5b89f0fe25c1fcc71922a8868c222cbb3141969d9030f641ca292b2f23cc6d95b27e51c5b8c30c741447caf1a68d863855863a0e25c31c4b98a338b18671261c43987615731c45cd30d618c3d8f319663cbc8d767c47899a061768f831c411561cc479332dc2ec648c71dc4bc8f8d711e46c5593f2c21fc5b94528e3cc6d84389332c530d319235c4786313e19c910bb25659831d032b42ac8d8c711e4fc3c88692661814c314c734c798db12607125d0315a2cc648c31229e840cbb27a0bb40c9d8db28e48cc70c71fc30cef0bb4cc53cf750c1566987b92e20c4f8628a624d6b11f1f439)
(br 202
(k 9 25 0xbb58442ca7a665ccaa9990823dc9e98b0b2a9e1049e9a5136a188f95e5848b9071ae3142bc790ef2a4728cb0c534c7b8b71a43dd574fc4f4628bb0ab5544f51f0828183246d9651262dcd289e55c8587b25627eb08bb54c4cc34c54d3d316348b72e65845bcbb13d23e4ccafb6e6944f483a06b1862afa0694ec978bb286868c78db2763245b95723e42c585332e62bec597d1615544f4778b71664ec5786291f13c9590b176a983c9611ee8688f96129e54c4b97d2e62ec8693b6c427c5b96125e4cd6315418ab79570c55944fd2f0fa42c698a997622e4bd0321a58cbead213d4fc699432d65f45490b25e4ecaa9692ca2aa1f4b494355c48ca79ee638ab90b0ee734cb90721a274ba9732562deaf8ab8db2469d9056043dcb194f2d2554d0961133104838c90c245ce29af1694ac919572a625e15663c4988267c2ecb7192176a786292e0823f86b91e13a598c31b710a64c790412a425e23da12344fa1613b35640cc79a138a67cab8971bc778958c227c45cc91864cc2ecd35bc2cca78c719627c3dcaf19940c648af93b45c36c5b8c935c2dc794f45cc66418557032275c95e545)
(br 162
(k 9 25 0x85973266428cb2062bc2c821019264b498105a1c43489d42c4e832b989f126324b7830ca389326657c192ec728690850c43dd3915e5a4818618728a2c086b93212825e348f7095a11812ae28e7b9035d42165b97313e36c4c907136394818551962bc790821733dcc08348c927236d470558c231d0b03093a324e504d024324410c7264264710f70821ee55831c6142ca38bb0e2154850a7a726187b9815a45a4af0852ba4e48b8c915e55c818cb1a623c458930e2104618621861a4318991e4c50b989134cc08314ab96e48c499ee40c658a398618634cc70c335c13a5d8ee15634c5d87b96e0d2498db0c530d070252642bc790b72162084c8f71261c49986125e186658db20635c63b42369de51ca793f10e2ae5b87d13216e8b89f10b5e48d8c713326c208244bb41c55c5d8a31de4cc7f09d3dc31d0309e9764cc7b8c70fa6582c25589b31c3794706d2dc4acc90b7164318639b61964584392216e0aa9e8c7274216638db39410e729523085d8db13641cbc8cb1de3dc3dcc71321f4af13d1ee274639792363bcb305d8a64ec9996f216064ab981062244818851162642157907f2464f8bc9b61f4729a64687b8c715e32c1a67b96e30c1a657d0b4cc6486193d2462a69d847abe4e4c097619231c5b87910e1762dd0b27e0bb31cf712b2cc6106497686827cdb0c72bc2084f8f64ac42cb706b8e66490d0af3bc13d2bc438ef27c8b9a60af2dcb49ee09f2a4388389764986393216e324a3049a0e40c57986628a38f746c5d)
(k 8 27 0x45cbb0ab24ca186ba1628eb18f713a18a21626c8fa8618e4ecf7316286818a7a662763dd1b09197d266a7a8e2aa2faa7ade23e3dcb7816aae4ccbe90518a45cb1956186414919171ee3146994718e2444d93a0a7afa5bd432462dcd288db1e40cb187717d51c42d3320acb86191b13a51c28e7ba66b98b789195631cb1a0e0db23e3149d1ee32c23ea38d31763dc5989d31c55ca3aca3dcc72e624c5989d2063cccd8d72d2634a7ab630e50c59d8d2ca5a4599bb62c12356c7baae51cc589f16e8387b9172ac17d1ae4ea8e998b790729e2de91a762e61b6a7a1a9cb02117276c08868ab1b6b298b09d51c818a3a36958698d74bc1565d9032c63dc64a7a276324ad95f13a3bc6984e9869f881885aba434838f3236a9961)))))⟩

theorem closed0 : ClosedState 0 238 (0x10050004040000000000000000000000000, 0xa1118100000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x100000050005000000000000000000000000000, 0x100a1118140000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x100000050084002010000000000000000000000, 0x100a1119140100000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x100000050004000001000000000000000000000, 0x100a1119140110000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x100000050004000000100000000000000000000, 0x100a1119140111000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x1000050004800000000000000000000000000, 0x1000100a1118140000000000000000000000000) := closedAll.2.2.2.2.2.1
theorem closed6 : ClosedState 0 238 (0x1001050004000000000000000000000000000, 0x1000100a1198940000000000000000000000000) := closedAll.2.2.2.2.2.2.1
theorem closed7 : ClosedState 0 238 (0x10000000050004000000100000000000000000000, 0x1010100a1118140010000000000000000000000) := closedAll.2.2.2.2.2.2.2.1
theorem closed8 : ClosedState 0 238 (0x10000000004020050004000000100000000000000000000, 0x101010100a1118140010000000000000000000000) := closedAll.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, true), (104, false), (136, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, true), (115, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, true), (115, false)]) closed6 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, true)]) closed7 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true), (146, true)]) closed8 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4.result
