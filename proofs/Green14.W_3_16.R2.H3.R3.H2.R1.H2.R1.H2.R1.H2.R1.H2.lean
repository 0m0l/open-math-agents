import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 partial colourings with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2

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
    ClosedState 0 238 (0x50004040000000000000000000000000, 0x100a1118100000000000000000000000000) ∧
    ClosedState 0 238 (0x10000000000020050004000000100000000000000000000, 0x101050100a1118140010000000000000000000000) :=
  ⟨(br 144
(br 98
(br 92
(br 46
(k 7 18 0x49a260f6599811362566990b09f31c19e859061262164f87119e6b86b8cf10b0933bc9b96e31c9187796646c35c339a626d5509791f33c9b92b23634d0308507119eaa9ce10239c378d71a629c388850af21234c9d9232e21c5172ec41c6b4aa97113645d031de102958519122568d86d12b34c534e701893e5d9590e2b696340c6784110b45c379071de1027384f952424518610a91c44489b17634d05)
(k 9 34 0x2acb72bc9f5342483d09a16c2146712e2d427c890821ae30a261dc5351b11b39c46d0519548c25d0b11b2164ec378b214639cc7021d4d1567389f2ec27c55a0612b0ee558ef18e38853c9f2cc35c5590b07a1345a85913e67845cd734c134a914d0aa1685d8da0999170ab55c54c3d8970e6899ae2a442cc72d618e778610cf2d433c671361de5991b0339de53c4d88f0e242c8d86118e4ccbb534818e706ba2e40c598a91363725841ae458531de44c3393f246aa88bb0a2463e82aa9a2265b93e15539d2b1031ae45cac8a6b0a8384ac5da9a39c8196a0b1a062dc9f2561c43389b1761b4ceada1768db2a058d1320e5595135ca38c70d727cb48b716661c8d961262ae89893723e1c45b96b16623e2a4979070ee1bc9b8971362ccb599e39c9f9230ab46c39d330d7206958999de8286b8931364ac7785928e699020d314e46cef0e64cc3090313648c858151566547389193b20639c12caf13627d2b09d9de5985351324645c1284906a2ccb7011c1509a25c38861136074811ce2bccf04f8670922dc9787f04a0f4ef2aa42c818499ce2166786f0e2674890da21645c28cd30cf11e998859562565984f92b2dc3bc611ce1696216e1c411640a062063e8499ae15d205130932ec40cc70679626990906129c40c6996a1ae5488520c09712621c479a6a38b50f626c559232162a45b822c3898544c6987b0ab16c4790708b1dc2aca70a8a26578899462166794f2066b86798e16a2c48d9233bc40c6b89b0de45c5a8970ce7387783e9ae53c6392320633c5a8e716428e47ca88870c22dc339ce4242ad1312f42c518519de48c4d8b510734c3bc7394f10629c9186d27a2dc8990b20626cb14ac5742d4e721641c6985a91e48c4d94f20631c2c8ef2ec45))
(br 88
(br 79
(k 8 28 0x459272ba4cca19b633c3b90525e5bc23c27a6da0e1bc3e93351c919272765fcb79432c67384494f2625bc408590ba1f55125681881a1620689855a2e10333ca30ab47c22ca50db3bc498b18b09de5984a4e72265b8af1472161f415d172261cc9f92f34c0fa4a50711e1168b90b14634c2ac8195e1294cc9e95d2de4ec9891922642c8191f22e2999609248c6d899a520c439c9991215624caa9161a63e80faa78620b41d55d15d6041bd9d09a2baa38a7ade4ccaa9172042e8da0ab45c838a385d0fe24c8b8b7156739392561b6aa826cd316e898b323e2764bcef20a11667822d3d15d1024a44393b1a651c9c90565c45d550af1bc498999ce2ac20455ac6658578819ce34c36c9b0e723c23cef30a55445c2d1525aa6e2521f45283d8b70ba3685588f23e4ac778559a632c1d90b1264585b8d31cc1c81c8292a4a7)
(br 149
(k 8 28 0x8d8c0a3e4bc1c5272b651c6d9132162c6838590e720649cad90b23e224518b310e3a8d31022367782667395f27e4bc5b95128e53d1b14648c6982b8491027791305b88f94639d6312e2ad070b742d551472764e4578732a24bc20aa79954dc4dcb521647c39cb09374cc4156f0af23e618a50b2c288390308fa36738579a61ce7783a89242c4156f14a53877a52ce96b156294a58972be1fc978d32761a691854d1f604ad9270c3236778b5946186b78b30838ce4eca996b14648c578591a620ccb0979ce2a2779232b649c9d9b60c323e94a9e29e4c49791f40c21c48c6d9962bc9d92723e11b1f4e712340c48cab1260c25293129c20ea88ef44c32c6da1623e4bc9390715e3bc2c8408490722bc9707f0a4548a50c21ce11b29ccb22650c698ef12e24c5482c94a2369890b22c155b42da34c40887112838899b615e5393124e24c9d865a3e15648c49947112205030812264dc999de42d3d)
(k 9 29 0x2aa2368fa1624c9b90711f02e8989068d92f5549b8419b649ce70738c323e5645b89314656d552bc2bc4192f0b645c528811b642c4993b34c4bc46c898c307529c698af554b78419461fcad9de2a6818aa8e75c42367391932c26c778a726e44c1dccf25e2cc518b70918ea6d8409261ce6591e0c30ee26d5511f3bc3bca324e2bc9b867a2626e69877a762aa4988f99614e81857ae233818844da519653c919bd0b254cb88b090634cb1b722242bc8f84089e9592de4dc22ce723c6592f13747d0311746c47cc193d22eb186d8af16e89840840caf15cd3081a3219e9ba0a236858b79373bd5d08f25e67cbb889316744d09892e24ccac93b226276b08ef5446e4b8961216988409611b528647c9783a99946c8b9690728c8b0a0e24e25e8d8960ce25e3aae28ca328d91326221c7791720a136b78d32ae47c11eb08fa124408c22324c4a913f031102b091b11f32c5844b6a41168c93322e1bc5a9a50ba20c28849312448838988ee44c8f92f1c41d46e4811a6224bda7a27a46441b8a1654d1070ea11e8991f2a636c41ce721634241d1b08f15e46d4d55422e2d48f1b612719c8b16155c6185d2660c319cb790229c204d30e710634c838a53524645b8a71363088184ed6f20a4cc19c8b23c698811f42dc698e710e2c89b90758cc5b0aa38e292710758cca93b20a5b485839d6d47cce9374a42243890522625236c3ba0e1a6a98ab8ab9a6414498db4dc2bc6d91333c44c8ba7611241d1f05b99629cb08c32621d4a191f27624c979231cc136414c32624dc6589307548c97849a3e7387791320d390db17346c6980e2b693d2f249c7541c3d8a32260671c4af2460ee9d882906106858738db24c0ce698cf1064d9190cf40c19c838a732cab)))
(br 84
(br 107
(k 9 28 0x15514a2822e8931964dd5d14a1964790314e4ac4dc05561174949160e233c9d88725642c819630baab838a4e0cb1142e98e0a544c779460ca9165a48110e28cab96118e2ac1e8890da1682048b18e2acb8b7a2262aab091711f4a442c45ccb2261745398e40c6553719c6546392b0e224c5588f02d6749488b88a578ac84f8ba33c41cdb25e4ac7795b14e47d3f02885d554b984523e33cc6822b8a8484cd812c24ac9892f2764a49f8a5694352338a32ae22c478392824dc1099533a1c4194350da42457b5a099ac65598707d31c4592b1134dc53897a120bab0b0a1022c22828b845c5d44d811616b4ac8989812944ac97a0e22e948839172268486045d2522ac5288f2b25793f12b6746742052965447c715b42824486788fa1644c8384fa2e1b63e814ab20ce2490208f0811261088a088a306708106533c5591628c4106a11257836c5d1460d4328a220e44c288c722e4c5470492554d04093e1961c48b23e4bc3b8409ce45c22c630ce28c1c48991724c3084f8339262890907d2bc4ec8990b33c31c8709b8caae64cd1323231e83899a5620e6d9562a61024589ca2e5042054704a4a45794adc86d8b082922cd089306a0f42485114622e368408c724e704818a72826a436855852b181b5c55e4a38328a7847184a508f11629ca088728e24d192122bd3d)
(br 10
(k 7 26 0x41c8b820c810c21f4e708387d105392161267785d03d9ce58c56d3b14740c378ab08324c9c9b646ccb15e2fc5393320642cca93929a116838291de11620c5386f2726d8490db1744dd8d14623c288528c28288299e08b5349588fada4642496114a4249f8af06a0440293926e6341084d0516549f07d0f40ce1747d1464e44988312a0f4248512f21ce30827c8133d55)
(k 9 29 0x9e91313b27a41c9f92f24e21cdb21622e29c658af14f39d0314f13d45c838ef1ce2fc5785d1125289493f2b651c988a50e75ac8493d11f4cc5194f0cb29c939230973bc25d130ef2bc41d0b0b540c5988f8a52fd2b0584812825a4e2a9a5a98e2e9330fe28c161042a69024589495e04236b020faca8b0aba28245c458891050819021254d1de2e9950da574578ce424088638a20a2028350b09121e8a69c54f415d2049b83d4159d2e20e4174a527e4f81164093e26e4483914d29ca0881ada4f413c7107d5c423c9509f424398ab0e726e959530a088a4ad9d13d13e12c1e98714a5b56127ec6839c1c45388b36c3b91f0cb45c578228713bc644828725846718127c19419c712941c53f4e422c22c811961ce21caf11e25c518b314e31c1bd472263bc48c949130e74f49f95b20a3bc21ca736c39c89a7227c4f4898116504a79131c46d9296e44486da8ea686d9de372b893909e9024f86d0b40841bc818e24244a8409124a4a50cb42c8305d2c2504bc8a0825a564dcac84fac25c41f44f9310a26388faa6c085849f65418e36c812a62bc438cf0221449f89353414ca690922e22cab06d0ba3887397920a1c4830e720a33c6106847d604a09610a20b4849790225c42046110624c38baa0e2505390a306d0922e87a0ba0ba4f96110e42c2053313733c5046d2a646c47c83a56282d0995106448390e722e40c8d953106196858678ee0da57838a3e56c36d4704a13e1e88727224ce2b3a13e32c6386112633c559390a246cca90933a2241e93f07220cb51812555516305d1330148fa2e8288424f87108120c5795b23e24c1c9c55543286d09f4e41e8714710fa21c248610426341c90325627c1245d19c4d)))
(br 64
(br 90
(k 9 29 0xbb4ec7390716e20e4baba36c6986f2de4a467a6638aa087710a21c9f88f644ac831d1f2264fc69863863a7623cb48d325e4fccc883a52504111071dc9f09d9562cc97941104236c89de0ab4cda91071de40c898773524a89992925e50ca895927e1d477969082148a68e720e5cd4714d11e34c5995b2362ac4a8cb0ce54cac92727e4ec418935841dc51c751567141491b082615370cb1de46d2b14d20e3bc8d9d51a640c188db1ce448a68cf13e14d33d031ce3bc8992b2a2988418b9818b2230e40d6127c5848705325e4b84b8820ba3f82913709f26ec08b213e11427c752060ea858cb67420d5b09713b2c24f84fa3e20c8185d92632c5b95617f27c8f07522423642c6987b19640d632265fc46dd926e4c4b087725441c5d885a26d4827c4b95110e8399d24e24c8992f27647c81877a625048584b9122d22ca56b686789896642c8b881a2612e2088d9de226b486125e0ef14c739172361ce4bae61ce559370e70c20c2d4a5611b47c47ccf20634c21c1d1b613e779371dc266d484fa9e5dca39972c650c9b92f41c41c41c3e8d327c5588da6e29a7789bab2b085d8e72242ec4f84b8fe34c97903153236418988752ac4c4290820ba3583386167436c890ef02340cb313750420c959411766582ac8f0c423d5b0b433c4acab0555845d8390b254c4293f25555)
(br 82
(k 9 34 0x57422d3b2464cc698ab27a1cc3f9510ceae84b9572964cc3f8735bc54c830c0aba5d93f15d0c591021694949991075840675dcb796b30612941d63654c492f2366649f9a5302d4853db526e29eb791b332584c4a622c2018a7a25c8592716f4cc9892f35c6449f1512ecb091b0c4b2a584979a60d335da55744ab1a0aba0649d312fe2ec2090732a21c8b8d32164bc4492923616439d897146249b835da5584989513026654710b11f32c918db20646c5d86128e176838d338a2862c9a94141040771ce9eaba53d952163bc8298150447c3899120a50d692b22b61b95ccbf8ef2b69d94b09eaba4cd4f19148c44d2725e32aa19991811126653708d9164bc7787108b4143bc7313e664b78c70c431c9b951116645690225377655911b20eb0b0a173644b0813b47cd75748596f2624a58113b22e4f4a89290720640682a9164f88b92a302a0841c97baad483382dc8b2062c246cbf92918e1dc672de32840c9f1545bc225372524fc9795306731c1d8d6a62112389ae05522c730a58650c29e8d084219639d410d76343b8ab02a16e2282a8221ae38a2e1125840a8552623bc73a861881a65d92a19c3888f12e61ada09eac25a56b28230c1a90c49d92908a12c938152a645861a62156a1822c31042635615b41074f5616e46e4711512c2998a88b24bd2b0c70190e24c4998612ec1c41f88f35c61823cd720e6d838ad20deb0838a823bc0ec30c6722e224188ee06745c19c6b91630c389ce56475)
(k 9 29 0x998839764bc8291724e1dca193122616e499372761fc8189399639c4d91f0e745c779761dc2ec8f262176b08830e629a086b09270525bd330c715406e3f92761c2153f0fa0cb07c9e88293d0e740cca8150fe1d4478188ba1b4bb0aa1342d8832d212c8b06b93d0ce1cc3b83e5a4779271b64bc98a6e4f8418479764bc829070b724c9d87f206a9845c22d0732c2ecc70bb3bc4bcdb045a0ea88d725c12f2dc9b46c45c9b92722622e4cd070bb35c2ecef0fa40c3a92a11245cd311333c32c39c23cef136428738fe56c8187130c42c23c9387f1a62c27793e0ea9b88baa62064588fa560c26d80cf1861dc931363aaaa25c918b746c40c8318e1b64ccbb05a414b310b0ee39c498b724647c27d0724e0545d865a06262282899231262168f8cb0cf30c1d4e725e1269588fad623e818a695511e30d0721441c57c2150b35c678899b619e9d92f09e95541d1f04511b1d4e705daa261c4f91327649c9592f08a818834cc06c40c5d9730329266b963136176c291b21441d3710748c6585d88a27d1705a414ab)))
(br 192
(k 8 26 0x1172522aa838aaa3e2b2c28aa9ce2e812c9f09493e13e44c8f95e288412b20e2a522884ba365b8288ee0ca2eca094613e2528390322631cdb53418e4a45d33c11751c44cb717499869a52226678999b69b82dd4d1764a44a86f0ae4dc1e90965409f31c19c491a60b54d0ae12634c6510314634c849b64dc1e8cf0c41bc519092fc64441cc72da2549b96a1de1635348d8c726e5b8499ce33c731950b72c2c2aba23c27cab91f13740c27cd32664ac9485790346c34cef04f8c740ce709f42c0ee4f83b2b21cc1dc8f2a62125197609b95e6789617e4384b8e721634c9492b17626cb50a313e33c6388b11e11313e4b92626cdb1d418e288bf077a9a518cf0de23c611072c28bb7e819572a628caf96f3065ac778d6a0e20ec68db266266caa6e42c4649ba3626e8489b9472964eca190b23e948c885dadaa09a515d23ec2845a5622e9c84dd85564a5)
(br 206
(k 8 28 0xe453c932326d90b23e41c698d70f62fc1884905198e4f9170e23a8778db41421c518e61b620cca8cb1ae12427cbb0e6d6861c9f1a64dc6da5223e39c8d93b15531c9489b33c2060625191b1363a8b50f621c4b8e70c247835c8383e9de2069b8cf27c28cb509f12c8d88595148c65846c819392ec4393b07b33cac95324623c389ce13628c6790b29e31c8488f2824a44f9b6b684f84f98e15ca98732361841287d0c736c67b1a04394627d056142ec3792a13e0851cc47cc71a628c2b88709f3bc7511e5780cb2bc51414109272162ec3083e893216184a311631ca988f0a325c5a86d10a254b7)
(br 71
(k 7 33 0x27c5b81bc650aa22634c6d92320646da90636344981d05512c22e31c1f84b0b71848b0e61e849294116379362d4310390fa0886b8930da25ca683d2aa4e4458bb0de388cf0f621c17613e5285740c8d9530c61bc8f82b18e2fc8b07e50425831926116848338ee13e428622262ec6d0a51cc5745f94112634ca30a611f27c7d19e19e5a89709b1765787b10e3a85d)
(br 24
(k 9 24 0x18ccf0852dc2dc771065a87322e0cf31c4d95e1468285181554d24c5302dcef24e45c8390b0b619d7316a0ce35d1f1a655c9d9030922bc7d141184126678de19e19c5f91607505a51d1b0da53c9184995e1bc534cb1ae15e8193b1b649c828bf0ee22c679ce19621415e8494614c9986391615e32c3685b1de26c858d30ee3784b0bf21694845a0a0de40c3695d20a2bc978ef26645c848d32ec2fc6584b0c624c1e86510614c5188b15c40cdb051ada554ae93706f11720e53c9398e2885da661b48488284222cb727c06745c388a330e5859517318e849472b67149b8490de1cc8994324ebc9610ae0de3287535a0c2ca8939464dcc8aba0e64a43a9092c21bc9593735a9983b84f8de26c46c732664acb088335ac28379854e40a8b2a639372b69e86535a7548d90550425235c1f9610ee48c899031ce1362bc4f87732c9b81f98e0e6778de23e3088b8aa46c51ada0b73bc578c7039aba8389ea564dc9c88d9ce2162ec5793335c18e8ba061b816d1f1131a636c3184f0be1ae4f9260cead8af0c71bc73851a0606f31c578d36141dcb706520c61d1b0a34cc40c3f1331a65841f83b27e2bc738a398e1dc12855236236418a9a066583b86114c14c3193319640c7322ca5)
(k 8 24 0x146c38d72c24a4819191b626c0ce5a86f1ae2bce284910424c730525e406f2bcc70761cc28c8f89b2ec510cf1c4a0833caf18e0eca08d70b21dc8587b12e208bb09596a6d8ea15e4f81ed9513e1646b85121632c6d9412b20e4848421b62c26546595e2b85d8e71c4308b093714136cda8d71ce5b82dd5903e98e4f892aa8104af1766844189707328cd484d8a36448f87104f95e2b9416b43282bc9505b87d46c1cccf24e5046b8cb28c15c9709205146c650cf15e63836c338a235c5d85ba6633c9b04122c22c8d84b96e2e80f8e71412bc4593e18e19e4d8d70b727d170970af27c5b90723e3bc4a8de12b654a095721624ce29a522e3bcae91f3326245854f4a42bc248731b61447104d8cb2dc4a8c2a6824c678ea1245b83aa5236c28c210ca1853d)))))))))
(br 130
(br 143
(br 121
(k 8 24 0xb10ee276c89a91965e42c45ad2935216e569311295e44f86ba6e32c2b47312923c2a42684f9622b4ab0ad0fa14c244772f223c7522c15d22d730ad2eca690b19e5c8545852f25741c8b10fa64439d3b09f9352b5a924e4c45454d1551d53308b1ae308ab9162bc979350fa39c1169b91b26a5b8cb4cc32c8f19d49c6b93b1855b42446c533534534aa8938a6b785453354c4fc57ae61849491208b276116a89591125349fada23614d3315d0b74ccb68ae8fa4c4cc98513b46ca6822d6d5449f8ca0bb15e4595327e4dc2dd1b09a912678459aeab85d8a984fae65993f236176738ad1ae48b2e17226ad08cb25226e4697e131156664b6a9a5ecb996736a46c5b53f30a684ad94325e51cca96f2d24ec94a5623623c2b4cf17615a5897311b4ac0e6588a52ac324850731745f52913e32cc3)
(br 119
(k 6 18 0xa72ec9b89baaa545331632ec56a66276849572aa51cc394b26e28c9f97220c6389d8c72661cc20963232619990ae9764d5290b91314252b)
(br 115
(k 8 27 0x2fc30c715ad2b24e45c8c96225cab0fe236478850b12dc638244ab12e564379172e45444785592b46ca7058ac64c46388d05fac645c539312ac2445316e23c339092b20624192623629d7f05c9622fc3388f0de1862fca32b2204bf8c716e1725393b11c14e8d8ba256204478a729458c84a8e16220c1f45bac64485385b86719449943424a996d24e4d4b4959262528b11091623b8cf10e25cce8832da8d90714e19c3f9464ac2c4489561129491718e085424b693529a1244b8518ba5648b86716d4a4448b12e4224bf0559226197611e1c54f12b35c1765c8c72664f82c499a5628c4991721251c538589122565b8c70ba53c4f95212922c54cbb16d46c6194f0892668484c49b9160ca998690894244f89986726e52cb78650d2424a930e26e3f8999352dc5752908c8fe55845a9e0fa61ac616245c4288b12e30c528893165bc5f9371c42ecc70b735ccb)
(k 9 25 0x8912f2865d86793541c41ac65b4af92f19625e46d0911b54c29d3b2de19225e2fd0931c2b49a9a92c69485f8fa2c655ca1a0e131535271312ba5bc949532b255c489272864ed4b10910e5dc4497b2de55c4993b45c32c94a9e13b46d47093a1253caa94d0839312865c8a52a24b8598812ec324c7153244535170489512ac6394f13e1cc948cb16e4255d35c4244a4639565445187d14e59ca193106394651c4387f08622c3e8a522e3258708b192b5841a9e24d3f42c544aa94f0a999e27d634cc19eb187d12e29c33d4f2da236858b1a521229f885a4e4c4b7899a2e52c5284798e4ecc30aa8a32626b8af29a2ecb58c32964fc8d9334aca72d656c4392b29650c4495f14b42c4992f28e2c69b94f2a646c162a38ab0ea2ec5f89325e27caf1333242aa9b92f29e58ca3a2e1925443a98e13e4cc27cb1a2e4084f97209f22c529352961126590b1762ee45ca7135216939311474ac2957935c17e2ec8b18b27c598ad26628c2b5513322bc34e27cc891659c5188515a5589388b0e6534998850a6174a394f15e28c4794e2a29782e8ad2b250c4794708619d1715131c2b45192714e27c348af18e6182bc97aaa30d1b33d03))))
(br 133
(k 8 29 0x14f40cb68cb29a2dc849270de564ae883a4654428e6988b4d434d4b18620e558cf0ab25653c4b8b328651caf96f16e40d3317e50429c699732be51c2064090935c6189716e2fcb68ab4c425681a5e29636c1ae81a9e1bcb58a71e6574a08cb0a69ae48c51903196584a988b1624c4ab1864cc930b92a62ac98a7628e424619412ae4bcc71331472a633d4f2868d8bc9532824d4be9432964ec2ec4598d2f2424a89352ba52cd718e49d290ac8d355c2686b10653c4a4db0d250c4d92719e2fc49a7e14355d17)
(br 103
(k 8 30 0x28c55caaac62ec9a8ab31e23d1b2da36d0713359c15e9993745c53c8494752c5f89a94722ead86da861562bcc301a64794341d3346423d4127e13741c6d9de143236ab9262f22bd271664bc9883bd3310658493898a8630c4d8b311e798799ae06d29c51c49d3114758c54cd72be458c32961534653308b1cc54d1728214e5789894f34c51ca7aa21729789a9272ac22d5508131c51d1b40c34cb183595e30c9f94b16635c2bd2725e0ee798b1a8624d29044a662a6818bb1332e45790914e31c49c9995626694881a2e2864d8ce96326651c339091768d8519372b223694a0e20e20e5893124e45c7989316346c6392930ce7)
(br 93
(k 8 28 0x117095a1245ca088ba66244af256a392b4ec4ed5b16628c4cc932e44252f08b172cc8114b934c4c493af27787797e2668188b98654c6585c8a994a6b84acef2066d856c8b2124c46985ca562c46d8e61ce40cab058a864ec97aa220649d231512de2ae32c57a66798205031de63855d4331a52c42947272116938f32c65449988d26a57491a522c24aca18bf2ee1ceb68c316623c848d31e656c8b92918e8d82de204b1ab2534a1a6639ccc8671b65844595124656c658c72364bc9596d13528e4cd290a191656d270db35d07)
(k 9 30 0xbd8479b6206638610af54431c6715255c2b4cb1a14ac9889125e4249f8b7023d3736c97a362fc2e48d9ce15e83848cdb3bc2bc6d8b934c1a69196f0ee5e48384589d94e2dc9789324653d1b10755c24c47937236ad815aa7a6e5349c88f2864c49d95d32c39cab0b6aba798a7834cef4ed2b16b16e9389ca2e2324dca984ace753ca196f06995e9889f22e204574cb1e649cad8ab40c24cb309fa0e4ec918c915a3cc7798658829e6587327e244bc8772d64bc9a94d2562e4bb92741c77815e57caba62958ad8b39961964592b08f26c9f97724e28d370b725649cab25e2c632d6f0ab50c9d9e645c39c2c53740c15e22caf92f2327794f12e5dcb39312561dc938ab16e544b312720e156738ef30c2cd090c592b286798c319627c8b8b1a0e2cc529a625632c8c95d2a24c49d92312645c978d312b3cc9a883a4e2cd5310739c488a515611c569192ce45cbf86b2b626ca7ac610720c9599650c698b327e25c4790925e4ed1b0ef0ef2bcdb05b91b4dc8b8db09a1d4276448a539c7789b8c22cc48822ce72c43bcc90ef20e6187391b1b6324ab1092a2152738ef194224d31071924ac41cd32e4a74cc116b183bd3748c8d87798723621429ce70e714a619332129587391b1a665825677ada5843cd2327258c999471ce46d3b0db1023ccd7015e9d9122e4468c717e778ae9ce2ac598c30999ce58a4e1230af4acb3891951296519de4bc558d313313349c35d7d15e79873a3632d8d0588a91ae2e4ae8b324e1dcbc869a5e214739de32c8da9e2ba5e43cd374d417e6587d0ea204568a90b1a36738b69612f25885895623c5b54316d3bc639350e71966d823d6d2864e49a9862c62b4850db49c32cd741d29)))))
(br 154
(br 129
(br 143
(k 8 22 0x1072aa5f4b189333632c1ccaf0af5cd5330e2cc4f833d5924e2a6cd9630c32b441ccb0cb2bc2b4c91272ae2a4f32ac2ba558ce15a23c244ab15e2fa338bb0cf49c838c92fc4cc2048b1926b84985f9e64f9630ce2bc5488d15a678b306a1923f90b0612d44ccbb0cf16acc81ca9e2662d46b922286564449625c82ac4483195a30ccf0a88b558c5197e28e898ab88923c55ccb2e641d1b0b52e64f45f8518cb30a4f4799121e627c598af156499573069b8568a91992d4bc87107d2245e4b915d19c64849a7a6385698506798e32d553220a333cbf14a18eb49592e65bc32c5c95618b4c48f0c749c196b19472d231cc309f1222e4bb19117d554c917325e22cd38cf316a784f8c919e6b8a38754dca7)
(k 9 33 0x2766b8b49412d64ecbf9732aa2bc47a8e54caf94b09d9cec58b0a6630c1a731e2e5632f65acb793350c459510b962c618aaaa634c5fcaf14152c57d3b1476242e50b53c29c6b8a790b33cbf17f48c35c23ccf08f5a433cb490248c6d86b9ce2de5f94108711255ccc88d14623c5c98e938538c719e5585c8c198e28e36d2f2763cc49c9d92f33c558a389799ea18cb1550911a6978f32fc5e433d4f60414ea18a69551474ed4f16a11e459ce1022e4a88a918353caa93b2966ba621e615733ce718e8d86ece70a39cea784396a3329e92715a2cc6582a2639572862d4979b63245c8b108739c1222e4d71474c4638c92c6564a1a7608751d1b13b1cec58b31a632c5594e1acd72b264cab9c12865eccd94b236554bc88b16a62c918b31ce6541ae31ca70d74ed3d147504698510ad4bc558f324c51d5309d9ae2cc4ecc71635bc1687f0b116a438cb1a6144a98f32bead89197e9b8a685da4e4ec488aa9272be2be15aa08b514627c578c711b6945c93151c554530814f4262c391b16649c5798629e5054b16f2ac2bc47a66678cb13319e504d709113e2cc4d8a5156698ad8c32fc9ba262864cca98b926e2045896b18657423c23c584bb15aaa84d95e19e69840afe17933cb90bcac25bd430cf1cc33c57aa62a2648a18bb31d4f05d8b9162a78cf26630e638ab2fa7042e49eb1656c51cc96a48d8678b112a61c4d8cb18e2bcb588d14a4f4a88ad8b511626d4f0bb16a4f8ab08f2aa998588488bb30a26c578bf554c313332436c23cc31f5130bb28e46c2ed3366c1b6bfa4e15219e5789f14a34c6387d35d07))
(br 131
(k 8 25 0x52c53d332be54c2ec4f8db1166b899a8e4fc8d8a384b8ab14a254d317628e63d1b13322c4f52314d10e46cef0b723c53d5717e1766b8c70d74a4af1292ae33c2ecd72964fc6d90b49c27c648c727a2164cc9b9471a6564a598527a50d572461168991b1a41f48f08227c5295e2ac308711b616c6386911b2045550b0811625697912a156204cf12250cc304798631c979792be27c5b8ab0af33c8d9471b62aa8594329c15531c09e459ae5f49fa162fa9986795e57c8da3e08953c5344f93710e56ca38631562bcb127a13327c2c448956898aca7226e4e4a718e18e5d8918bb4a41569988b18e266949ae27e4cd1f2366585880b115661916aa89f1925bca385595e2e46b951296272658a7a525f5333322a66d861a861b6338579330fe28c9ca4646ce7)
(br 133
(k 9 25 0x14f2761335cd5d316584b499927654c5394155c6584b94b196a38bb98e6b82445c9ae29c399292461ae9d9a6173196a7a620a927cab0d719eb784cc618b70d724ca09531e653d4744c4f4988f31a65dcac94f0cf4ed3f0cb0989ae29ca98b14ec559292aec081f4d71964fcbf1331571162d43e89b1865bc772f22fc9f93114e36c67a4e1e697831cb50b51272ac458bb1531b4c58639965ac9d95a16354d971632a619e6398b24e28c9f8ee14e9e8c585398e54d690c72fc14e5b8710a70d4518890aa5c96f15709135c7d09f8bb20d4f0b50cb29c6b93b2ba5445694f4a418e538b312e2ecbc96f2a653c4bc57122102244ab15d1f45c8939921744bc9f0b1a4e5b84bb16b985885f99666c5b89717631ca797328e324c309ea7e4a4b98a995727a51c5c93f49cb785aac62ae262618da0b54fcb1aaa25254c939731724f436b6e1165d89e8bf2de2e4949272e6c585184fa4e3e9e68f819e19e5b8a98dab1853b6625c638572d62a21e620d550a70b12d5311632cebc8b18da2ae25cb588318e45afa2aac88a195732225c639852d63cd810c595a614cbaee8f96124652c47d7328e4ec6993328236d1b)
(br 148
(k 2 1 0x51d63)
(br 137
(k 8 25 0x51c4a91b0b53cc2d53727e23cb995e1843e88b0d211e938c32a211e51c9316b0fc6d84996a1d4a09230b130c4a8adaa25787312211e4085113315f2dd1b1513cc679de19e5f8528af31c22c60c5d8914cc7996715657c6792726e6b8a381dc9533c348a3b2e19e798779722c44c53f13f56c34d871732964987791b13e23634aee15b51ca79b61732de4f5330fa1ecb497b30e57c699ae1b6a98619561629b86798731d3b13328e4dc254bb32c4ec2fa5596f2364889da6e66422d5304f922b582ec51d1b2de59ca98a51662b49b8ab24e5a89f0fa27a6b9e62dc33c4993f0c22c4998ab0892dc9e8498cf35d830911e64cc558b71ae3b84dc5c9e622c2b84891e2346489f16e0fe5597e0b53cc2fd3f13e4cc22d271566182ccb50bb30c5f8b727a27c5588b31c35c9987d17e5ac5a8c31620e45d99653d1f)
(k 9 36 0x6793b02ec4cca3106122498bc84f2ac22428d5f29ce71662bc5bcb73062b4224b988755c1f4578ad16e24c5398631c1222545787d14619e49aaa21cc185a9e6224ef0cf1873cd5b02ecbf04f17e449ce59cc18af16e55c63aa64ed630af99b3826d4c788b1662b49d95714e30d6350c5745549118629c5599618139d4d0738cb18e28c4196a1ce4a8b71861c457aaa60c9dac65fcad8ad10233259c618913ccab8c93926d414ab18266abac659c5a9e631cbb8cf196089091295632ce16a294a739c58d7312aa8b0a091544ae8c715629d9147c33d41136266b08b79b62a29f83cd510cf0cf3bc14624ce72d633cc193b2ae2bc59a3e12a6583b8cf36c5b86911f61c2d55b0c09b6568ae8b53cd63157505371510aa88fac661c47ae659c24428cb11763b8ae99633ca19ce2a247c978af3bcad858d5116a56c9b06ccadb2e3b96119e61812633c9118661c918b5352294658671911c42459b1635fc2ac539762a4e72fc5cc30c5f849ae62e4c1a3e7982a4db2b53103cc4d96714673af22bc1e957196604bb8952825fcad88f2862c6a69551b65854712f1b63ccd3))))))
(br 170
(br 58
(br 100
(br 68
(k 8 26 0x504a191b12f1594dccf25644c44d3d1032ae85828c654c729c1d885a2e20d1f11b20e4bc56a66042926458a70a728c5696d29a42c0106d90711f39ca708b2bcbb11b20629e8390b57422c31ca30312b42d17e3395e4cc5d93d1e6ca8ce85784594e188390ad18d4108b54c0ce6391a11a1482d19d25c17629c6726c0c43389b15c29c56d1b2b218e8982928c2e8220a765561031ca31762b48b14441c0cf2bc9344c79889a1647c31cbb0ad0b42b88d1361746f0458e62ba288690ba14e6d84f0c61343b85907218e2a86d11a18e5185685a14e1643b0ae2980e4a72442b4538459e635c0c4db0a61bc8f035c8b2b48104114e2447d0154a30ce23c4884186229c08b2a09414c1888f0a40525791f56c6848b8f367404a2997622e97814818b2a1746f0911f4b1)
(k 9 30 0x7f39cc797727a31c39d871565c429ccf14d5cc2d87722655c2c54715a5646b90321632a564810d242458c22caf23e0a65992f13d6845684792f14e3b8124a796256c3091f25e544d091a2deb69390d707695858a8623eac8999432a22bc3f9c12da56443a0627aa0836c5594e348390839622048587f2062885789b2063e85224414e58c9b89b0924888f9560fa2cd5311f4f439c5118b2de1f441aae146638af0d20925684d8cf20440d0b0c099d2ae51c85971235610c72c23b8820bf2448f8d70672ac2acb09661443b88315e2b40e6208c30fe1ac4b88b15e1ec5d8770a22446901891f0ee28c0d8871de22c618970312cda90221442a86110639c5d90211a3e81f46131c4795124c2bc56cbb1261f4a890b19e47c1c8498e729e11f2ac5182212689833b0226c9104142414626c63882584578a21dd911332060c47391f3826441c8491761844890a22e1761168b91e58c3990927a2b4dc95115344c2b5710ad64447c6d8e731c858a68da9232e62662999131a42dd925e1a51b1713828184b9022361ec7988b2564dc5985317e29c36cad11b2261dc5788d2b25182bc8f4f42bcc721636a81b5208f2c45f85d16f05346c5f93f1246386121254445ca6897236c887d102ab82b4cf21459))
(br 88
(k 8 28 0x11e20c336979470fa4f49594f2de1768ba3e2366188f94e11b3bc799b626e3988f8cf25e5585dab23165c47792f2b24dd0711358491825c8fa364bc8b93d31e41cac87791f51c44cac87d58436c7304958c5586f08933c36d372bc4ac9b9830fa56c4389122622c40947166ab877a3e5cc91a3650c61839ac22ec5589ba2e1e6ac8b622e41c5589b10751c4b86f11b5cc3d92309b36c488b354c4cc20e4ac97897ad62bda12e257c4d8a70315349b93f46c4ac98aa22624ac3389b36cbb85591b19e584ae8f3266a188d9371e62ec3e92b2a61074ccae8f32624ace295358d230cf2663cd17040ac69e85d96115336c9593753c5bd4739c1f446c83891a6e5794725e20ea9943107564d304fd592de51cb590713e8f96124636d0b)
(br 64
(k 9 32 0x156819070b66444985987786707346cbb06747c1c5531221864b85d9070fe0bc8f2541043e8ba0ab0ce4a9ce1761ce2365d9032549187f09542c2ec8490b5841864a89709535c9306251820634c339170de4a93e42c4191f2a646c388d708e1f4268310412cc2c85d1dc55c24d034dc27c8918e22640c4f96126e4fc8d89991f25e4dca986f0fe27d0715d31c7783ccbb504156498510624fccf0db18e41c44d1719e85830d031761568f8320ce24c55d412468485582493e31c4986f1463b80a499a3eac95a14624cb091b1861563f9030b2156838a58a99666049b9072c21648f9090ba11c3799505222ccf0a331c2064993625c25c770638dcaae569a10cf13c4251f1b91645d93e23e33cac94332224c8b8590e225c8f0bb39c3090a1461e641d1f26e3bc479a92e64fca08ef28ece96124640c9886b13e738c70ee4ac2ecdb1a60ef28c4b906302684ab0531a611e27941256dc8910fa23e31d0b08f20e36c858f311239c4190355c2b26789f0be31c738679562163e94f12218840c91852684ac8f321436c8f9591736849596611f544da877b42564ad08f15a44ca78970fa27c618c70412cc698db1511036853125623e1f4959732b236cb09de23e8582e8c711e2b48324cb5)
(k 9 28 0x8191314120e44c3787733cb501c86339c8394729c38a3617429d230a723446d0b0bf26c12a17e5188d46c378772ae25c539761262343387b09322c9195e09b95e399a619eac85a84a8424389b883a3651c798a391a48c5707335c28c39caf2064f48584cd2b26e539590af1ce4d8d736c1468d88983989307636ca390754ccf14e1b633d372c25688d8d323e21436c4395915a578921a62bc9f1070a304736ca722e20e5a86d8fa42c20d1f04111b36cda8bf21248c36d131461b68592614636cd70bb23e7385d31c08d40c40d130c756491867aae17eb984f9a6212738af159342534bb95b2da3cc4590917644c839b635c3123c58c5353129e4dc3f86d95628c4f95b1a60a32da56c55a3640c9ba0e2cc20e5d97e4f42fcd711b0bb22e0b44d8d726256461a66778778bb44c2ae5590342c049a5e8d94713e53ce716629a8188ba26156858a3a0e3bcaca3e18622435c1dce72ec5a89b16634c858599b641d5304d92626240c4a8c309325e8f8b32661bc24d4f22641c168a19368d88f92f12e29c428d722e44c8389b0f6558bc8893164fc69ab251c46c8195336c28c5985729e4c46b93f31e44c698db2b2236aba6e67834d071362cc918a713e62c9e93714f46c5b4e71de28e1f49e95d2a248c9fa621766b841c5f1361dc5f8c344c40c5591b2264dc598ef0fa39cdb23c91))))
(br 90
(br 46
(k 9 26 0x5c867a3e30c4dcef1b626c2dc58ae60e66590915341c33c2d1530838e64889ba8e61ce7079aa2216588cf20e39c3b0858e62a25c8cf0b139c54d07212b78a9ac22a211626cb0877126619231a632c7990923c172318a88b928e739570189622e4591661226784b8ef16e21c598cf36c2c4428ee16233d0b0a690b244a390929e2a2b699116e8f8a946c1ce27cb931c2913e1e6298cf1071fc5641d10623e3bd3121626e8b8d987a18723c8b90b0932cc3e8871333cc58483181244611a121446dc91511622564dc63b02ad828c8f2a646c593221ce33cb90738932c439c7f2fa4ac534478f312e6595b0cf2e430991282684110e7104172858d0859a628d969282564a784120e979020a996245c9782ca0e2367386b1f4d08db0a221c4f89326e31c208cf2bc13698a062a62e4738a7a3e29c0c25cac6644989030932a4262a594327e53ca099908f922a897128e2e4799133228d846d0742c1dccf1515845f5370c331c8495913450469054d4f2c69795b28e5648488fa2613679853d1f20e8585c92f1b6136a99592062ae85881abe14733d131e69985c8854dc46d41048a3654c5c95b0f62cc4386da1644c244630cb5c41b64899e2362a6398b30ee23c1291611e799092a579)
(br 166
(k 8 28 0x2b60b6a1654c24533272588bb28627c81a0e2fca092f0839332c4498f314e2c6738bf20642d2b09710246cab99e11b2c47991e10725e256738cf2723328594702a962409412b2448721e61610b2658e7126589032823089798e35239c678912b2558499720e72268d88f2d220eb79092b24e4558c7372e4873a622367785189311644cdc8621ccb48a91064cc9c8910af60498842c0c5992248daa6588410d20d25c8950b92141464fc578950e64cc8910a0d25c9911de4e4b487211eda849a0625e638379561624fca991b1851f)
(br 190
(k 9 35 0x8b33c3120c7989713e4ac218572041265cb020941486b0fe2c4538bb032c9899120455164848a8872144ac80501a674bc86d86d8c62be7381548333c39c8714745c47851ccf16421c5b9761462545883795e26e6582a9ce12a8b9e60d2ac85194711f1a50904a99e068799331062ec9596105541c678339b61266988b8ae564848679721728589b98ec091212a12a3b8b90954acc29172121a44d8bf20e4e4bcb722f21846788b8f30c60a2678410de0a71cc6907324c1a4db09711724cc71131841a4b911e4480e449912d0931102428bc95203919e1846d8b10140692207992625c108a90af36c2b24b8b20b22ecc711f2041cc2511e4486797229c36c910858d24a8409de2148195a0d242c738550c23cc8182904254c18811256104c88592265442263990b2a633c4dd591ce45c072bc9132ac144412445656109331c2c4570bf0de24cb090715a2a48f06742442c33c45c3cd5347c258e6564849610ee1ce42cc71a62c66d8498289b639c5888e08e44c11ccf1ec3cc5892b15c33c5892f2b23cc3095318e2c85891e448568449e62a273867a121224f8ab2e41442c51f15e40c658ad1729889a0ee1628982922e42498819ea0af24bc1493128e262cb9a146c44c588b71e645c610592e4858412c22144d8ac95a4ac8385ccb11961a49b8b190a10424cad1e62e49590716e8f86e48389113342c589475e42089ba622e4479092a40c25498e2be254428631e633c5c90b19d0a22dc798632625f96115a41c848c754435)
(k 8 27 0x1cc398b26d8ab0c21bc1ac3923e23c5448116e48c1355910745c4dd031a90a423d610820725c81eb422a211e588aa162548af026867952bc8d210284858953172504a89232f242d130cb0839ce588b9102424898338359468f85895e11f46cb082dd1f54ca0923172958c7054cf347c818c72a236ca092317242c8312b20e44cab87f03d5845c8c71221021bc8f20626cbb0bb1063cc4ad0b20634c918679b61ec692242a62691f11b2c4478b904248c378b7052584208550c231c35))))
(br 42
(br 103
(k 8 22 0x23455c8d8ce2ae4f8830c215e22645c892a2226a088b27e424a18ef0c26484492620e1845592a1a65c844d8112a2047790735c46d2f1573cc2cc4f4851722b50b1162ac5c8952865ac2251725e858af11e24c9b8ef1134cc4c51b0b1a662e44fd0b3cc11685a9e23683825cb12721846386910a254c347c1ae2162968b93e5c84592a2ae6484597e1845191b25e226a084994131c4cd070812c2504838c92ac12a9e8de1a6618ad40c46c5c8c90af3cc23cc328215e1c4950c9424e7)
(br 133
(k 7 18 0x8b95634c3886997215625e558f355cb913634c2249535c24d5311f2fc47d1b0af992638ab8ab41c6189784f89334c2d8a315a26c55c4996125e5b9622ae6d81124fa0e45c20d1b0e627e56899a5650c2b5310b11c4224c70448c7204970a32fc224d732c2c64ccb92a62fc27cc723617e518ab196156698db18625503)
(k 9 27 0x6b9175ccaba265045ad1b2b24dcc795315623673840996102618619a61ce6d92319511758cf317d26230c40a062265ac1f442a2e54c698ab1ce30c658db19540c1f8ac9e614f2e48ba361443682a0ef2e4559170c222e408a32262ccbc8849121e6658799a636c8d0698d72e439cf32061123ccaf1b632c2887116630c5d25e0b70930b92bd471668985110e32c32c778c946c46c499b6302799790cb54cae8839334dc5581568d8989533cd332da5743f9ce2b655cc78e716632c5585ba6e29e51cb8a0e65551157161266778cb2a632a9b8a79ce9e89993f2b619c4387712e23ca18db15e3bc69ab215728e8d8d31ce978a982a68997232d3d1561969b96325e46c34c2bcf34cc1964fa0e0fa9c89994320e2249b99226632ce715a8b851d172464e4998732561ce8d84fd2b0e22b6a38c941c39c7795b2a251cae9790ba3687795a6196216654c5191b22e589392624fca886f13f30c41814644a36998411174f4254ad3cc5f8224224af1862cc569571568b91b32c2ac4c4f31de9584f89e9e644cab8ef28eae8c729e0b945cd708314631c4789515a8185b8cb4242dc7785351728ecc88ba6e15e558cca5e1e6ac94f11b424818bf1031126395311b306738c31172366581a44495b534d7058b2a106449a10ee2fc618ad0e21b44a89cb02b682d657a2e20c58c89a6646c598ab1ce112849b51992ba18e458831134258d1de09a8185c8de30ca88899532da58afa23607d2249b9733cc598c708935ca785ca0620ca88c310e2e82c45c9ce2247996f29e35c8192f4ac9304ccf324ca382acb11965184cd1b2de54c978b34ac4a88329e2243ccbf08931c2249595725e6b89988917e818c222608d52d030d755c2b4ef0c730c324448c2962ad85889e162558798d728e6586b93315a32461a121e67392b1fc12b2dc5599627ca18c911e236638d708140c2b4c341d1f)))
(br 88
(k 0 0 0x0)
(br 22
(k 0 0 0x0)
(br 74
(br 71
(k 7 17 0x33c5b8711561464983f8912cc368350b31245f851ccf15656433c244b30972dc4f8d32048488d0e402a67af21062361c9520cf2a40e4ab1a4578ad46c8f90329e1a451d7930ca09132a647cacb2a18654d3d0e2236a686722e1a6848799962bc4597615928e33c9b93d20e4896115a234a7)
(br 70
(k 8 26 0xa6799090a320435873a3e0a4859070d24492b08d912798b30cf2ac2dc812e25a44c5a91844259111b1022c8a9b720bf2362ec5394f184848d482a0642ecab0cb42c2fa3087206720531081112249910b20d58d0611443521a92ac9882a4085914e2253d06f1091ce3cc358112b2449310a26845588b66426655867aa61ce8483991246c4248106a1263e88593d4c465444a9e565610e70ab1ce308b099e29c7785907227c29cbb332bc85591f25e2bc5f90315f1567381165051b1565d99e2569b89f54439c46c2b9092ec459171de4dc47cbf0961f41a84907d19e558591362cc71)
(k 9 26 0xa946c2f25495630ce88548926843985917647c1bd3d0a716e2bc3f8bb13e64479a465642dc2b258c85244ec90915e6749e8293221643909308fa260944996346c398679ce1ec4389f01a1241ae40c67855a164c43f8891841a42114e1cca908911b262678731de1127395924627c910690cb34c2b8a910a179085196399221043b90711226e2b855b0e2183d885097a3e3bc6f1121265d9230bb2dc79848a8e4c51b08910a32c46cb713e30c5595e1cafa1876744487b0d222c378210a224c24c2884a2a4dc8e210b28245cca8cf17d2dc2c9070ab20644cec90933219eb08d32469e80ce2a69fa7a4bcacb2a34c8491b216e282a1812d25644b89f0544c5a133227a6983d0e2584bb0fa2b444902196b98cf11234c4d90255c2cd030830845041851b16622cf30512bc2dc7d17e29c2044918128273810a599023981ce8d8a09e64485121625c308338592864f4408d72722eccf092348799171161bc5f80ec42a3612c6b8570925787d0c23881a45999e48826ccf13d2dc778e70d220e4b82515e29cc313328e33ca910719e4f8738a919e2ec388b796120e19e47c4f93944c9882911f4242dd0b14e9e9592ad4d040941644bc825619e488728d8d72e244c1441451b21448cab262282282429026e421c40865af248c448b716629c398c2be89991b51c2fa0a94f2122243687d5842445acab0525844586f01a6e41a8811c551)))
(br 83
(k 7 25 0x13d1048b9072ac3e855af21a42c84d1124882ad032be51c918ef20e53c2caa24244582ec8d1862aca38468ef0d29588317d11a20c2487b164072618ab1de33c5988b07630a360415f42106111230d4d0a08e71b6186679471068d93f1ae564459091742446d84899e39c4981c9563bc6b88b212478b715e5846388b9331034bc33d4729a544958b727e22c45d0913325e51c9e93142c0d27390b46c4f52311b22e22e5d9de1066397219636cad)
(br 188
(k 8 24 0x1de4996b1a4314f41a50b28e1dca88b325e564093234af0fa11a2ecab2161c8b712e28c4d83681c8b910c8b84f89214410c4d06f19c1ce5ca7e1562348ba362fa564a784909a42c4991b30c2ac690fa488478349722ec5b8be89f30c41c7d15e4247f04d9ce13d2bc9793723e35c3e92653c5b87f0940621c88328626c4889f22433c0ae798872062ad1f2821a46190920e3bc5c95a0b709316e33c77b2a1c90711251c4d8448a2234a78c216614614630818936244b917330c46d410911e69b8488e629e6385d93e14657824c4886b0fe584858971365c91a15e348010cf1768382ec731445d)
(br 103
(k 8 31 0xb755c40c534d71b631cab1723cc9310619c6d88f13e244288c90b259a7a0b308f2ac6190913e9e87226e40ca301d61455ca7ac25f432448a0e15655c47d7b14740cc889f17d2cd513021922a25c94f39c17217249a7a144af0b922e51c9789f2664c49c9596844244246722647c819331161bc8b8612b2144770798e225c3b87318e0a4234ab0421642894113e5343084a17239c4893613628c5783914f2e4ac9a11474245d17d1760e4108710a22164f81cc85ac635d5d03123c2dca31221263089ba1244824c890db23c5c8812b42ac2ac58d332368f86baae5044bca09612864c444a060ba27c5695e1364584c4ad2c226ca188b15e6194f2124f44d)
(k 9 29 0x112798db20641d7d0ee4f4145992c25784994625c3089b0921643f8b31566488489320e36c558478da5844d9021c447c4c4f32b235c5994f11709e881266499ae48ca7a260af35c5995940c0fa5b8899e61e6739de206638779365c8c30ab1ce2265989f1de45c2ac30a362064ac6711241c91025c999265c9630ce4fc58c9120646c4d89f18e18e4686394641c1ae4891718e4244499636c61a160d202542cc90d719630c989090e21a4818a31de2e48f9260d40a8911025685c84584fd170e623e459260a410c7f07f50424d1b2042046f0120b345c5c87222e578578ad13e4484089120e1c4638af0579261dc3090712226c859122ac510b91128485849f18e2bc7390730c25c4f81fcb326c5788b2122e82bc2e8290c21262b4c922459b8a4f44d06b86225620415e24847902368932340480515124414c028720b24bd7d05c9ce11e469172ae2cc45c93196136a78c207f28c5789b13e124468648614f43503a13d2e42500c5332e4838672364244589a08d12b39cb912e2cc17c9310611a4d8b71044f40555114445c3bc8d2121846488f03a53541045cab1e64bc8d97231c4b85f0b20e4be8b719627c488d215128e48c9888b5f44086127a0a61843cc8b2342ac912b20a4a094f08d36c848511c436c488592623cc338b915e0240a8b70de4243495a12f23e41c638611226486312e1265183495a124324b90931ec31c9f212448838e70e728c338db0a31bc184b70b92bc4589f08128222c4989112e27c5786922e1645c91a1de848ba11e54c798b715e45c738c730cbb))))))))))
(br 90
(br 194
(br 156
(k 5 11 0x2de19ca7889a6e1a46d84ecdb31c4dcd31524ac838ab)
(br 166
(k 8 25 0x4cc8592f0424096f2e2564a39570524ec29c592322bc63824cef2ce41c3b8e72e41ce5c85110725639c778b706547c109190e4ac9092c2428644811de4a82507397607615c81a3e2fc6586f0a329c6384ba161263d82d1020312ec204671e60b4419611991226c4d49611a4cf0a31ceb383bc85877a5644cd498936a8d9612dc3bc959b612f204a79190b239c309031220b44391e4488c9031ce47d27089907102b08408ae4bc8f9732fa5646a5192e21642ac912c454811e2acb18fa3bcb991f122156d483e93b1226988f9125884495e4242c59916109463991166c08899191562c24085919e42db9)
(k 9 30 0x13b224b08910a22ac8b96b2be5643e8b90c44ec858ba49c0c53738a624ea9c914716146c2bd1725e4249593346c658c33063ccb599928e1129b92b3526448ba3e17283847c9122e93832c488ab10634c6d8b920645d6318457c8f917286898225511726456d08925e859b95f4147564890820444094f1476d49d83d1c9164b78bea3e42c3087d0a3a6e488d20891e625e3cd1b08942c2ae5ca0e6a441caf20644cb69615f42a21692253c1a45d15921626813347d6322653d5126e3093b33c019626af28f869072ac8db1ce48c779072dabe9092364ac9d844b6a53ca90ef08d96d266764898ab3824ecacaa28f92309141c348a924e6a48c9796841075856d2b2052ce8898812248c87321645c5f4ab04d90b564a889a754c09b92c441c244a18b1236464a79472761f44aaa2b882c69790b5f48196b21244c529b930249c5487d29e1a48b858a765656905d9121172245ccbb12256451d03067a8e6451f2162c617689a461120d242c6d8b32e68d90324e9788989ba065c844c8f88f224428e720458d071431ce1124cd1f2c2117244b592f2469b95706749c615f409a44a762f2544244538b21a42a96104a0c74ec3787f16e2fc5785d94e2763b8d0a666542ec9104093b2b22bc3118e1689bb522368b8b1a4e26e439610a723c890912a4146779071525a4938a3a3e4194a0bc9132457d14a31c858329021543e82517d2a4b08ad27c11f46d2f2d651cb09172466242b441d514dc6556d24e2fa54559372302e2afe2fa26e46d790bb09147c57a2645c8587d04a1a4549e61562bcb187316f464244658e70ce19651d170513cc57a6e05a134418af0742056104a1f4b1023da91e6104810b1684c891909a09b184798a91565c8a88ca1723483cd47152144a192f14a16458af210a094ad1155d)))
(br 202
(br 184
(k 7 19 0x94834a565488490a45c8585c9222f2544a7a82286d08858ea56432c3ea321193bc839611e61de95839d2919657c8ca8640c8b85f5512c26796f2665896908caa241d192be2cc8b881a86644ab9a12769989d8d20c25496d2fa276b090b2824a55d)
(br 190
(k 8 24 0x544bb33a2a2979690a1a9a4bcef2b21335445459717e2064cd5914d644b48a9aba8f8aea4615d58ca6a4e1722064893e226a08ac94d162675a908132220cd49690c21064485fab23bd3f09f2660cf14a24c54b22a18a189f39c918b39a64bca58db2f25a4ae9414a40bb6a53309f24ea191319e40cbcac216323641ca9867252bc85cac25a4ae848aa22c5370bb47c778e722439cb914e2a441d3315630c252b39a624c102b696220e2ad9d08136ca08910b691f39c2a62da8f9ce3bd0731634c164db0b12443bca98db26eb58ccabe1b6ce90914d4bc62d4146c504c59692662e4a1a16112938998932de8988f96640d2b08908b9122fc95913674558953521a90e5411022565c8b196d6d4b48224d499928218a9a5742144481c89ac884ac5b48947ca595d15226c5f9374a411b2fc819272668f8451375cc9496913626e779135e454440d33584f3)
(br 182
(k 9 30 0x9496247c44c3429d8a5aa25645f94f47c23e8da6e1762c46da5223e8b88fa1627e4bc48ce741c2ec4ec8991f2c4544f30b142c9f08912f276589414641168f93740c310751766787992a07521613e3cd1f0a22943cc5703d2ec408539722163d84083a2322c62c86a189220b70e73063e95647c5b96223e8c8358ab0f62b8a89612862fc611912445296f14b54caf9231134ec2e62b8ef4bc81844976252a08b39294dc59d0b0932e432c196589ce11b544ef13b44c819020b249c5c966189694ac254679520c20f45c84092b2764dc8d9232320723e8b11e67055107d5041643507d5841724ec8993f2fe2c2798b12b2a89732326a4205370955045388a13e282c88a20bb12a2e5510fa624bb98316e45c918b0902575b50b12a42e448af22e62446394142c448b087d041ccf544638e72044ec9f83928224c9195123c28c8389b9e634c918a0a0623241c818c71366d91216233ca71612ba1bc518931512c2ac92f2465042893e08f5840889b2823082ed511ec23e089232a6564479222c220e0b14dd1b10244c8faa245c919896d463d7914142c7567429a6791326e216a095d25658458c14c41c41c3d1e6a194f21659ccc9413529593b26e2164f85c8b25e5290b99273a24fcb19c136218439da92965a54d2326d4d08152ba2b25284093e244bca3e0c723e1cc5f8e70fe20ca515e30c6784492e15c4f8ab1d469)
(k 8 24 0x61d6312f276448ab10754cd494b6d446d4115e5653326e19e3224893e2a45c89b899a3232c738b7a262669d9620ef2262869dac623673aa25cc8392f58c4f8af29e31c5f8cf24e20e619371192cc58c9d99622ed491311b40d1f1612a21a44cc6750322633c5f8691d4f314f11b4acb79091612e653c6391715133d1313324454461d3316350c37a0e15150c5916e2264789791315150ca7ace12b2e6505336a4ac85fc67897976a8973464256545b51de598232a891b58c818f31221511e6c896957434861352664c0959044b22e48b147d4d0a893b266b1831d3b2665bc3d9571a62c4d494130644d7368429a449510c8a3e534a0ac627cb48b10ae3cc958899565645c99942c29e26650d633422dc5297f41c9794b2465047993b26e94979))))
(br 218
(br 190
(k 8 28 0xef44cb894d24649c2bd071674ac59865a862668b845cef3cc11258c892465441a9b931e4ac539964250730249c8b85916650c498b91e69488393324e4bc8b8ef2565d8899172362e48399e12298895836c811862e4638cb2663bd431221649b86b094a8651c9b89b92212630eb6a568d88d91e14341d2310717633c999531334ac2c8912de2c44588f6044dc59cbb424156488b117e2545c9471029888b9793cc939ce1674fc1ad07252604679272624bd0b02457119e6a4559374c49196d2be5a4839130695848b94d2164ad03022648af2172b690710257c94aa21a4c88b9a6649c549a90b189797e41c9390b152bc9291376a440aba33a5e42886942410241c738954a444d3328e2a54d1a912f5e4b105f877a568d9130a242c544b912a25618473909204bca624e51f)
(br 166
(k 8 23 0x10741cbb24e4245396f28644c7793b18b42c67903129322664b49033728f93107512240c5ca322567389d9730b747c739075443bc32c8ba3241c5457316d206af8838479ce49cae94b4a4204589291725445494b3826c4dc8a89076451f0811630ae588af0bb2245b4ccaa24e479adec785b8a982ad7346c4f8a89022dc548612525bd8f4cc2ec498a716e2bc658ef11331c31c8910739c42485883ade2de98a361ce4ac3b9391e649ca589315e9481d5312c29996909988111b2244d8cb252185432d242c851271de598dc9526d82365bc208ea6e4739332ce23c638b75c4b48951524a45c8897142521d56d1ce5cc1ceb6a86464ae86113f0ea8f9712d24cc6903e891256b893907d316c49a92ce122988a912a2a242973143224224c715f22e4cc858933162244290208520e425615a42246917220e94889aba47d47)
(br 184
(k 7 22 0x1529992317625e7793b179232588ab21613b24453d5f30e2068588313e2dc918ab1529881d4ce85d46c910ba57c9190722e5d90b3522169883a99d33c4c5810912ba4c4ab12a2a56d14f5a441d3908c8ea1044296d58416d39c698cf10a3cc84ac232c9d9910b26052906114e4ec268a90ea33c3e967256174859692c24a46913931c4a4989c528e674b9)
(br 174
(k 9 30 0x2041e6a891733c5897925e22e998a915128e4cc589ce1ce41ccb0b12bc544b32162a28f8bc90b4a424e2066188998ea39a917e14b58c9d8bf66c3397f1de206998498d091261c51cb139c33cd30bb94710231cc3a761ce44aa219e4ec638bf25e3bd5b13327645d730cba6e33c498c723641caf08b9071de49c63a8e2762767399e09e164308ef4cc5687397653889a161b694858867a164dc8186790723c7784197f24c764ad2528f844846c890a731d430fa34c579670db48c6189f15620e9490b3721648f8d21732445890322e4cc40ccf0cf2b433d0b17e4a4349e63a8448898ea54c8f93126e5a42456d1522da94a7227615a489031ce2bc3493925247c9f2c253c8b88b18e4a4208590c250c8c93720e3bc47caf17e11634c838af23c4b8a71a1244164589ce1229c893881272604a19370af4a452c9b92239c9da8e19e244858a717e36c578d32323bc1dd1b18e4dc949261625841ce3e84634c4283e8f60e43085e50323c538479de2b4208b09260f64884ec816441f4bf0e705258507059465ad1791a4750ad2a41506b08f85d8620848112629c2a24083142c1790c4b3883224b490b23e4ed4703125e45c8c99115654c298c08c216332d0b0e72ec910911a4650750641765e4479472fe4487205446c8511b09411e1acb39122a8d68914e4084498a738a6a46a4168189765e4b386b0724482510a4e41d083912948948892a4154f303aaf25881a491262604b09ad04a2149b86e51b22e19c478a30763cc1884f0c65a446ca9042584610aa31c9c9290d42665d8b1a763cc8d97f25e464988a90754e49b9471045e4c09910f354c6e50b11231c61c299ce2f281929164a5)
(k 8 30 0x73ac6838b735e23c5789f18e2ecbf93715a49c79ac24ec53c8b8592763cd394a4ce96f2060a94a44e47509345cce8b733c2be8d9272c64ec8c9131de40c5694b2a6674b78622522942e96f1762864a48b9a92044a869122464c313913945d1f09491284833d5b4c4136465a338250c9197f25e2e4448ad35245da10911e656d7917917224c1d495a628582e9a11561de1ad61c4bca363ce09692a6684d88a9a1225ebb8ea2765688599e27653c61d2f2ee48894afe35a798489725e551)))))
(k 9 28 0x2fa2f29b9173725cc56847d4717659ca193749c97844c46d7951c918ad5840c5093326044cc39c2bd031b634d471de2acb0917564162cea7624ec88d493f28641ce09790826044286915a6445cad21471664ed611095e52905848944c21251c8191358434c7d2ce4bd071662448fa9a15351c998dc9a62bc49ca18a3a6e5bc51caf6744cd1b0b158419c453220912c54d1135a4224a93322f2569811724ed191030b15f48f91927e46c85909392176ae83113b674428b90ae962ac8ad4c45f433634c77aba12751d132d224e8392907abc8ad3b24ece09193225fda10bfa62564a68bf2c225247d073aa44c8c9c92f226220634c9193b2625d9192c415b204bb4bc2ec950a1aba4bc8488719e4a450c9da9a449371a109f4a4ac9611a42c4949232a42c47391320e42c3392f0d32acb793730e4885fc752c256817d50cbb66caeb3a16212e94a7e2522ecce8612b62244895d15a565a95b41569393b3165bcad94b2464bc338d315e1628d8cca266444ec8dac219e9b877a661622056922e0b2236b0856d731de46d7911f2bc42cbf15aae88d979133332a197d1a6d0827e46c739692ee56d4d056684c592f2f25749b94747c4d961276949e61610cb47c34a9a2a4dc8852b69f8b31974bcb79812d252c9b9b14a44891933a51c9991324e4c44a5094ac4ccb793b2da56cd493f3221222a658a3242485823cbb15a1a4a3a36262638be9722361c9611a141c2c52916d4ad71))))
(br 82
(br 194
(br 88
(k 8 24 0xaf0671c41c49c8e28b86f14e4785d0711845749108f0742dc4f8a734c0714e5371cc6e4ad013e2caba489160712bd71073922ac89eac6073ad29b902045abe3cd3714e20c3782507a1142a85d102a889bac201d5842e861352b6844c79a6e2dab092f0e70e618c41a061a65386f216448bc9a13125a49593928e5ac979592b642c8c9d50ba1c599015e6191e29c699630ad585472da42c5e52f2865440fc56ab22c2b88870e71cc56c895f429e40c598db10e2bc41cd34dc9d9712564e4ad9992165bd81)
(br 192
(k 6 20 0x13b0a72ae9b94b35a50cd089516d39c5653710335d5d2c21de4dcca98e31a8484ccca96157484a9e36a685190c72c6859ad224635691e62f25596f2b65c495939)
(br 188
(k 8 25 0x9b91f2be28c698db09986249983312ae853869a2e24cca9830c61128d88b1864888191b0944ccf301e65992230c424ad5f4c6aa221c1265f48910e1a4611476e429d711510dca8e9ba7a10357c798db0d615d4bc912d65c4a191720e44c439765a424ca914758408b90abe91217626e8f8c329e50cca8d2113332a39773129e9612d227aa88873725c4c708b89ea061cc658d3224b78f31b644c4194f20e5a4b093337221d0b09127a0b1ab2488e613357cc494330646c8496b5ec022acaa20943089eb721226590b2d2584ab)
(k 9 31 0x1920c642da11ce1a14ed1f232644d498925eae8f310e12723ed088fab20c4779a93328b86391f53c51d330d0aba4792b2249b8ab12f1e651c8187f2de53c2150b10e48c2253b11f5b44ec5f52f29e4cca188719123235cab2ec25eae9092da63aa22fa184ea8695c4b485f446ce7224d6842cd724e39c8386b10a40885a125ac51d891861fc1129196b2be624a38a390b2d623d7d184b895926eb080ca9d92322446c53d3b4cc4ec919330ef17e8d8c23cc438ab02fc890c230d510d248899ae223247d59256151225372d210e18e9dac20c7224a7a164981768f93735c738871e69c8195511511de449712327545448522e0c722484820697b421969d9272fe65457d8917f564225a90c76451f09141c544c49591923928ba32ae8a893b4dc2243188ca7642c83971584b489ba72072438ab29c4ec5445bc25e44892236409a9322ae907684b497129e4acda99905398b1b63cd5d1264cc849072d65a4cc9a94dcb093935ac682fd5d2a4685b9030c8498e9d89129e3cc99857c8598e26e2488b93711e4248101fd0b31c798d32c64cc81891137465b9062ae8545a120e20c478812be3cc112d0b164e448ada15118e3899114e4e46496d26e6242151915255857853b0e53cb394718757ce89c10b24648484246b97728e6a440a2e30e9d85923258c424a3a16c59371a16e469055b2a2da16e8b98e2322294f38a6e44898331242442b320312861942c94e23c388a926626edc8811032ed231390a92bc29d871397145446133236e58c6d8553562bcc49072fe4acd48bfa4627629d871875ac2ed991232dd950452761556d1991a410aa8a1232299853a8eb7810b1c46d98e22c578d32065bca38d738223db926e24c53842db915e23c559921048cad21191844288f12218e2c8498e22de549b15c53d))))
(br 210
(br 88
(k 8 29 0xb09530ef0ce459430de2c8db07212465871126ae80c4ef30c97824db94fc4ecb693139c39d0313d6644ecd30ef6042ecbf9471136e4699372368385850726e266899032362cc8f8591614642de1253d0e21cd795ac4ec4cd530cb4f49193f0e62327390725e49c4f52926e22c2256d3025789893b1265b423e36c8f17624c1c49b1027787399634c4384096e308cc9312f2584838a3abe4bc4c50b1474a41749329c11b3bc8caba4c5711130459de4dc81a8e1e6ad8a3a3e41c27d0b07146447cb5ada14e4392f1614a57d08993f3526646993b6e4408712c2465691372a623c9d95d1e642cc08be9de1c498919564684c38d3054d270714f48f0e6bc9293325c45756d0ba0915b48987385915a9e8ea60440838a760590b46993f13641c2e9a911a704cc8810e24655914346d17)
(br 158
(k 9 27 0x10ad08b5a526e422c94ac22c2d88cc8b5ac25b4104c90591613248c93118467040a1668498862102388349220e24a4af0af2241de1ce5ac47d07206d58af22c47c9317e5bc3426448b32a5bc8ca2e1c4489b12ec2c2225291564dca991322e32c739c534216132d0b3728485850b2125ac659371ce1048c9071ae47c819b115e2458903bcbb3365849b883a5206a3f9165bc39cc49371b649c948ef2266e432d0b424d8832d092fc1025d9c526e1a4949a145c26e4491f3724985d9292bc22c648a19123125689492608b0312043096f186d59762088c8411124a4a90bb0bb42471083aa64dc915742be244359961ae448ef11e40c30c5d9564dc579a60d724c5d8ef2be4c4a191738a2bed0855a3e0d324c8f13b2bab79374cc42c5fcd48bf61c8496b28e32d0b1a64ac8911f41cc49330316e457cab10748c61d0301895648844a6e1954dce70d32524dc63a2e1ae5b5191b94c45856929c216488d70b9a16a99470ab2ec9487996d13344c83912226428a3a621c4665270658ad16e57c838b311229c32d0b18e6b8ef0912ec57cf30c71c46188547c2ec8f95308951c56a1213344cdc95e03147ce7055abe51c1cd531125bc638af40d79)
(k 9 34 0x23e42c5790918e5fd91392164349073625655d0408ea979192362162bacd9092fe3cc8933262424430ae26e4c096911f4a4565a918d286b08ae9615f452c55ca5a529586355937214e42d6110a44cb89094fc22eac929256424b0a6e189224898c904255f1ae44cc18f310e44903072be88cae22c2b48711522268591f1226848ba8e2161528392709344c8f844d615bc6b51717d5c44a543075464ac8c8b922ba5bca9b4299815c44a3e26e8389797617326e1896f4cc23e55a1631c8d88d97f42411e938d321231c8d93326eea86b43118415929c5d8891249991b3aa5cd8d0cb1ae5b5290ae9228c98913723e0de819432161cc638a3a3646460c711224288fb2a23e0729990b15a2ec7788b0d708f87e34ca18d7216af88732a3cc890895b4424b98d74a57d13711235699a261534dca3b722be50c5687510e252574311e6b08ae8bb2ee5b5710612264a41e9712da244ac88313e224a9065916b49815e42449f88fb722bc23e30b42584b68488622361430c4499b910b13e5d9162de5399927e2bc750612c25e581047c914cc7115d4241854704a2a531)))
(br 158
(br 66
(k 7 27 0xd703a94e44cc70e61b69582116e08e518859362563b8448af10e4a44f83523250cbc89332c2dc831033cc618b303390235c818824587f18629c29c592321cc5846908145c504538860d2bc883a5215c57c490894244a4af06a5d8408c21375444486714e4fc910890b32448f2e2049112638af1ae47c9b88f91e64822e5d902062638399225c4478e216640c798bb16e1dc6d8a7042424309292c21032cc9f882204738c71162bcab)
(k 9 31 0x9f092588c90b115cc89b514e4ecd888fb122a41fc8115131c2f2588c92765d89b94f2ae4999915f186b0884a5222e0ea2552942c624b093321691840853af2a08a991908147c645170732ecb385d98e6a42a5410bb48c1649b94e58431d0b0b14a55d13322e2f25449f0a731ca0816423c5523e0b42486f2244dc912a6c386a5374ac61c6106d8ea0ea2a8593525e46587713620c8588597e18e308b335c468b592314e1ae1f93b1e6b085887330c45cef050447afe4f88990723e42cd70af644308732c6ae82248f08929c858449620ea2487332445c8f8c31de13e23c751ae1cc3089132231c5981d20409331cb08db35c8f8e721241c2297906a1162c90b0ae0c7225171e615d42c83a5224446923162324399762563882bcd71662f2588cb0761deb18f328626e648810e20e685853c378ef1ce27c8110359c2043a8af0e6b688d08a5e41a8b10b232435c910e248cbb05e4592bc4f8b31611174a45b0af4dc35ccb0e2324818911241e6949531ae5448390b2068fb661882048597905a0c5b93222c23a8390aa2343f9192ba1ae208838bf1ce2a4638af1c423d6d07529c104c92ac24420e45c8f2c22e6948450b3184b11612525384105931c558715c416120c41161254a78de1f90321623cc391f01245c9993f1e61e95d0ea14c2043f83098e20c2986301e9ae22e8f9330c65b8952ba16c8b22412e5d8e223e22cab04130c574b092608b22e2a81d0d62ec3795e2ba4aca088b1062dc5f96d13e2bc819522164884490b2066842098d12945ca08cca9e6a42bc5d84118eae8ab29c1b68590721206731d171e618e39899a6e0931041048317e23cab08947cc903593b2ecd08d8aba4fc8f9434645746b93716431c8385391e22e55903152266389295c42fc9b8bb06a54c2b88f0db27e638b72c222e2a93318616e0626391618e2c85f8e21225485d8714242a65849986b224af5e469))
(k 9 27 0x129216838bb1294cc57d430bf34c7989991335c2bcef20639c29d2f22e1335e49590b0c2a089491b1292568590322e5bc979916a458473a4e15320635d331794a489a6e1032362a5332d6604449071de584af88722e15689a322325848392f30255cb99d93522329b8a191b0b994f24c5d94324e59db511741c465a927623289824d4f1235bcab9435845488113b12f464b10892de94a6615141d0b574574a88b12f2b485453332213322ebe9732865fd5329e49c45cef2262a28193f15d3cc5450b0ab36e9d98905fd634cc8d9571e668458b02102b48898ab66c2c6a9a56162d48c8a521532fd8d47c21658c5da6663a3e54c358ef2861fc4a8d7232244890692ac3cd515e426e2241aaf22ac639c121464821133584ae9811526845e48f93b38253c8c871216588810eaac82a85bc592162ec753622fc499172e2664a19911225048c97915106a13b4a4859992f22f22c5511d42fa2cab210242d610720492441d0478b215cb88d72820e4498531542c42c8c2282644a899211f4a447c5311e5e428647ca74bc648a8ab20ea50caf92725648c308c727681881a2e15130e4586f0c259c4784917e5bc979613cc3cc899913325e4a890317e584d712b50444c778a5a0e2ba8f83aa2e23e2481d2ec5745851b2064acb98639ae8591218847c311144a85d86387547c5592b09130cb885308a388a9041d0b23e57442d4106d98e3a83aa564483cd1f24442cab0be941244c310b0949412a644c108c7574892b21648c979332216b097614e45c5d95f1e65641086f276579691193322aeb094132420ca91a56d))))
(br 88
(k 0 0 0x0)
(br 194
(br 66
(br 83
(k 8 30 0x7388d15633cbc9370911663284d18623c268ab0ca024249a108249cca821256224912d2072a69395f42346916e584638af11611426e41c4f48333c5b82c9ce28e4ac739de1562bc8586723622c7797631cb90bb256848bc8590f624c5b961085a3623c558452f23492a065af2489692a211a1a5072161268488b067aa28d9610421224ad3b0b931c24487174156488b323e156618b71060c439cbe92726e3bd2b02185d0e4939ae2fab482ccdb1ce35d3d0ef1148486180116e0c4339092ec2ed611121a42e4c70b90d733c5591611b0e4449091161144992a30833c48afa2acad)
(br 188
(k 8 20 0x12226e17629e684450f3206a387f16e5ca7a1e64489ea3e236424a390326e4652f05da8e0625b89e9a122e49846c650c25189b1662ac6d8cb126be9222124488b88d1562dc5798d18e1c4228a20891441149321256aba0393424f4af1561444f89515a2448f969212348beac211f0cf26618eb190745c458266559228c89998607246afa0f311a9988a4255904891241c849691762e4b0b5a15117241c392264249386127a2fa46c5129e14f2e46912a5a4b08896542e45595930232c8192f23e144ae91b42c564564b1a6e30cb78c709146c858690c25ac459692125845d)
(br 158
(k 8 29 0xd21510afa2e22e8494f11424d0362c51d99020d132ec1497325661c8495153439d232e428869cb91840d25db6a0f32e5370c91fc3cc49a3e19945ca793719639cb59872c615645c918cb41c22c5692b47c45c5ca124082ad0929e4a88b9221725ac8906794f2e44f85c91762c5685c912858cc81c4a6b16558af2e224cda98633c3496b62c3d85c8b214423471151244408d095a1bc658db13e30c5b85c9662aea18498c21ac58c7f23e1262049b8c915a244ae87f2acaf923216225331691690b49728b92b2bc6e4a5b0e15b664930b5b2ac88a3ac618418ea698628647d511394cc2d2679510c2464af90909347c449334ec11acaa4615e35284b120cf08ba06498a18d763c278b714329e739ab2e4958912a2176308c35c56f)
(k 9 33 0x13424c1074bcaf9234cc289590b219e9bafa30ca79d954408299b822ba8f9a902e57d5443e96b1868c8a882b45590b36248caf86b0de644658db4cc1091f186be8e2097947244478d72b21c4c499518e17445909544bd98d0c948c4515e55c1085d09a0e4b5826ab23cc439173aa5c92729e4ec5b97605d24651c3798932a3cc8f9590fa30ca787108aa882e9223f82eca8972b48690ad2a21fc859912ae41c2ac36c9316e27c7385d90b324678c3322be8c68726a44890212f4aca195913e1de9185c99eb880ad15699881abebe87d35a216849895446194f0614ecb59710d256561045126704c896104a22c9505b97659c678c096642c8f833c610b9a3620e5c8ef16e19e578838fe26c0e52b13e998b9a16212b7856cef22c0614cca38d70de4092a46424465986a899913b584544c704a17293a9a4e426e2e4584c911732c2bce725648c57cdb11733cb5863a160b72269996b2564bc8591f46c4dcf3212be85b85d92656c8c884ace49c4d85c8bb1e66b8ab99e3922266492b29e45c248ccb1a35d1f0b70679de8998e32c19e57a061032bc9f0af36c1465c92214685a9a44832420c0c4599031b6648649e627d3310b4ac6554f544cc8490a21a415630922192b587787390b2ae2444b89f25e1fc4991f156104389910de1765c8cb1e6a89020928b91a08f91242cc682ec6106146cc886b0fe2bc8591f12283897a125655d35a234b8851cac8be956998ada362c691860d3322c3e8be98626685aa21129c846a761333251912325e3ccb592728e9582e4488f330e5bc9594718e50d51175a1))))
(k 8 29 0x14d0c597610211a558e270453855a9a464ca991312372bc840a162dad09230ab5c53d16b244212a69b51a60f4388d7176b08890094b0b1a4cce29a915a6e469312114b88309222049b92346cce89bab254426660d9d226042675612963ccea96d2d25c49c89c8af2f65b4af95b2c652c598bb216754ab9b52e25a5171795acb78c30ce8724e4ab16153447840b420d2489b95f428e0b757cf35cc8922e53c3ea362ac598a9634c88d714723c8399930ea6995286684da92326e5c4b49392b25e581))
(br 71
(k 7 23 0xa70810408ee214ef20e27a5445f913196918698d25d8e7091176798b6ae210a41cdc93d0d238832d7113e3785d90711457855c8f97627cb706f16e29cd708d93f33c5b95217645c3a86d1094ccbc86bafa29c6194f15e2fc8c9260f32046a4bb232604ac97914e1d4b891a2ecb71561cc6587f14624c3b85bac22cc6a57d0cb16e3094f17e1028385b8de27a0cb204bb0e653c7115e4644a4a914e5654d)
(br 158
(k 8 27 0x2d61ce498a218434a52644a883d052154e88590ea054449990558cf2a43a8f313e2ec618b3584730cb0af19647cbc8c31765c42a48d1a41844502a5443d8a315c234558451c43cc2bc8919621c2288d13e30c2a4e70a91c4270690e206f1a4912a21c854c912c229c41d291762066b8f307c2245e48d02a545a10cb15e33c698659ce2cc618f317627c3a8c582a6641cc890ec112659071862ec33cab1e627c599b9042114b70ab122224585533721c4c495148c2ac778e719e2dc2dcd71120ab35c7792317e544388b30ea27c931173cd3705da2e26e538658f31ce918b0a9a2dc9485515e224848921ce0b340ccf23e2da8b8dca6e24e94867a0e1a430c218b328247c3392914d45cbb1a90ef584d09510bb6e41a51f31284889204153244a58e733c1ccbb246226498a8a8253c2ad170ab19c6a50915342c4252918b29c2565b91222c39c6795e081585370ab5c4244308b71261c4b09295e485)
(k 9 28 0x858cf17624c578f31662a2c89434cc2248394e24e818a98a747c4acc31535048b841c8107217635c558a316629c938c319e3cc498af1ce948a921629e2048598f1a61bc5994318633c938f31264ec20503085a0e55ac25654d14d2122c22b2be902778408cb29e1cc7996b15e1ae9d98f2ae2665490b246674b89a123e5051318b4cd4d25e4fc22eb1a862cc9d94f22640c41cd3039976558a798642c3bcb099e19e266b194f6a458d7f12b19e53d41091ac64bcd48b32e65bcb393f3025dcda8612522a59d2e225679a3606d2ee49dc908954435d610ce4ac41d294dc33c584890e21411842c89f1765a494b525c5790c320633c35ca891b29a1fc35d371e65cc44a3e2b277846d1f2a64ecb89412468581ca0e53c91089179159224a6832c7790aa8afa0d2679712d22fa388a6ac219e54a32186186176b094635c2246714e1265f8590c2266598498f61c46e49104fb728c8692b22bc750949021d44990b23e2465e44a5410738b8946a893b1ae5644a5171e62a28191310342c46d1f1d4504af1412dc2e68f9072b2b4844d512b22bc248e208f87220473971544ac9972e6704949a911211283894a6e22c89844a2e0ab42c712d2be83f8a09564243095919e6a43894f16e2284254327e10239c458b70e29594f14e4dc3e8819ae2de79840b522fa859592e2b0b3a296584a98151e65a4388491862524f8810b0a5255885ab21122ac38a3e2522282c91f2bc6906111b4a424c73a5620c489591125484488d88d883a863528b8f31a5290a9424819132321c48f8910b742cac9515356d)))))))))))
(br 88
(br 154
(br 108
(br 119
(k 8 25 0x2dc8107624c57849a3660d132b228644c8b13348c0ec06a3ca1a5383dd3349c9e82049b11b4cd2b053ac221a29855c4b8a7434aca662c29882ba4e2d69e96617646ca19592de4bcad93b2462cc9892b27a1fd1f048a265684d98515a48c8f93d2725655311f1234cc53a5215e2c291a6e2361dc8f94d10e5dc9d95924e26c949370751364a44cd2701da663784cc352be4a48b2b28693127a4782cc9783d8ae4fcb78af12654d1333255c2e686a4e4c44cd2313329c958ad26ea784786f14e19c53c2de998ea8693d19921ac285da862f28f83a9294e4ac85da62248999655740de5d9132624ec5789b07f53d0f03aa2621e2b458ccf46c99)
(k 9 30 0x99a1628c568672a6898a793228a6194312746ca399e27c33c872ae2c29e88b0cf1164cc61a3e1365388f11b1962364c94719254c828bb27644c4fca8a6626c5bd4f029caba3e4f44d95b58c8993329e23c731472a646cc313114ea28b191b11624c438732ae32c4fac210653c65a1603c986264a98bb2ea4bc9f91e8784f84cd13584a792f28646c8140c26243ccf26623c9e88596e9485585595347d230a7a1628c949270ae23c818a724624c27c4595657c5984ca269b830ca2a0695846c42c9933c2644d98629c33d1303d936a78a909b28c42c5d12624442c47c7516e48c9f25623d0d04d8bb4cc3248b14623c43cc314e4b84d95e21a2969995f29a1d48293b06f43c32c8f2862269b895a4e21e5391f10e2269182dd2b2be104858ad0a650c9188726e47c949313661dd1b0a74bc14c9f12312627c858538c221643c3091f13e48d331532444ad2f2f21c43a9662664ac858489392565649891f4348995611b0409362cc5488d0728989125e55cac9294cc9888b33c53c3a92b1561c44789f35208a569050ee29c8f9327b8b083aa564a428ca715a21e4ac3a95312222c3f92f0e24d8298e6564a2891a061869e85548308e3dc919590fe4bcad90314622c8f902179146b19852b2584a2829d1b4c44d92927a5582348194e19e2aca992926d370a7206ae88d90f49c0a730c5da1ea785d94f2be4fc678af0958e226c3f89310e4fca198627c3c84d92215e24c5d15b5e49b8418de0e4ab8a716e0ba51a1a08b46c4d92f2664c48793d26e26e8191e23610629c9589147c9c929414e7))
(br 38
(br 130
(k 9 28 0x3dc8f92b2d24e4c092f2621bca192909b43c9190b1661873dc8791b0bca3e64447c41a36ae9962ae29c166458b70f6ae99e12f21e988979ee698b5a0e0a610f61d2b0ae47c5c88f0d356c47ccf0a9a3e819070d310742d230cf4bc47ce753c1ce4ac578b747c9890311e2a69b9070cf29c33cb327248d2705c89734c2044196b12e2444d99e1969d95b21612222ca7a3e19e3089344c2ba5e432d2b47c839132ec262252879132366995d24e47c9b88f26434c5cd0f17944c938949721668f8cf2ae4bc574489764dc739de1731222ec67ac644c4d8d30c2a76838ef1812e447caaa9e062d48c38ab4e432d0b08d8cf44d0f11f48c47cbaa4e4ac94a661472bc46c94973206252206859514c4ae88b26656c48cef12f0e62047789111625d1334ca193911e157584f707d2520fa8d93126622c859392866786993924642cad9431264ac9895620659853a7629c5997928646d0f2ba164a988da8e262418872be21e5785ba262ac4788793e40c459331792668393904b48ccb09126241ce710710b4c4b386f11e574bb51458c6592b10b4c4898a88e741c39d4f0e720e9488f96e11e24c819071062644d89709b32c4887343c252879131762169589951432c949310c291899873a3e33c83a4e0992bc4889713624ca1894a762acd310f17336656d233bcc3)
(br 90
(br 85
(k 7 20 0x1ce10e6590722613e0ee1883912e24c4595e0ce9383a89e1968f81f49f1226784887b19e22c8f8a219641839d5520e4a49391323c47c6725250c999072ae7390b19e40c4988712e1ce478492a444c8f9074e423c4193210626c47ca71ce23c838292c23087b8cf05e16cb190b1a64ac308db12639cbb)
(br 129
(k 5 13 0xa39369890726642c699132460ba398cb14723e4dc858cf43c41cbb08f23e4f92b)
(br 173
(k 8 20 0x16126e6592f11e36c678ef24e11e8986597611e7b8930b72162ecab87b99633c6192920e34d1b11b19621c6796128e4e45d93715224c46c8f12948c6d93b39c63c30d3b08953c43895a620d3aa21cd7d58c5f43bd232beb0927127564645c51911d4ea8674ec8f8af0e71de22c790675fc548930871762b8a993b32c4ac990e623cafaea2c667898913236555470ef24e6c4b0835b229c84ca5220e4ac7b8ef3124bc8d8990b0892624ac91311e2657f1b147c949556550d)
(k 9 23 0xea244778cf46c47d0b1a61127b89591f29e6a4bca0e1969c895a4e1de898738579ee4e49391312e30c36d0b19e0761bc2b8ef15219ca187319625c8323e2488591f2261a64193e19e46c8f09111e24c3a89b1ce32cbb0a726e434a794325648cac9330ef44c9c86db625a439cab94f30aa89070890f22644394f1ee564b49370fa29c5790747c47d0b0570e669a5e0672644d84da6e244244e70e750c30d1f0d326e46c8390b2f218ca18e723e448a91310f2658bc8739860a64d937126236698bb13b32c43c4f8af29e30c9187724e29c5752928e33c30d1f4c45705da6220c4c4770f21f4ca98524e2249c9693625452f10f2a626ca89430cb42cb089326626e918919deac843c8d98621c4d89396e16e918a715e1762d83b9961969b91e2565848f98115e4dc658b9b1e6140f644847c672446589f0b24a4225392862463c8a90c226498a1ab184c89b1522448d8bb2ca23c8f84888f32c8589344c46ce71de3dd0d05d26cb288d91e50c28e8da3e56443d2311b4ec47c538d328e54c9d8869ee26d0b02999e898538b713e584a192327623c4da6e21e42c698791b644c4885d2762649312921a14c438ef26e47caf07729e2dc578c1a1e5a4479961ee43c69887a622568d89919e47cb48ae0cf4349488f2761de27ca19234dd0708d88f2523186f13219c3a8cf0b211f53c8d8cf0ea4edb106f21e164678671ce47c3a91224647c9988313146c8990b126cb8e08c0b2a544bc93130a5a56313b2168387a0e726c698bb13e24cb491f1522442dc991de32c244a711b06747c9c8ef1ce2ec4794733c110ed87))))
(br 58
(br 129
(k 8 20 0x5fc4f5070c358ca78c90c358444d4716613e6d92f05588130c8f86194e23e8d89f49c244658db286a9823e55af24c45994711f23cb796108128e16648a262e651c98a362624f54b19267851d2f24e21c9190b16647d3712320e51c5d93308f4f49396939c918af1064786f14e5e46d8bb21633c584a98e61ce9789928647c2653743c49c8f93113130c4bd1b4ac41c51d0f19e48cd31270cf44c858811ce06744c9589941c11ebc9232628f847a9e0fa6c4859591025a4c091f1660ec698cb4dda9)
(br 173
(k 8 22 0xd3216538539ee4bc6d8488cb30c22ce717623e32c738bb2564cc979562042446582794e4383bd3b1ec33c710a70ef47c7b8e72b429c3dccb0fa2ec6f05391f22c8305d10723632ca710e276c187b9a61ec19d2b26c47c9911b1ee1072ace70f21cc3bcb312336ca195908932c8f0ab11e15641c3188947c2646192229c5986da162166788110b4dc5bc4d92b26e2cc859072ae3bd1b06f32c4ecd311b1161168381d8ce204558cb21647c5988f4a4770479862466592f09b33cab81f4f727e13cab086986738658ef08326ca709b2ec60c510f710d3bd5907b9962ac4c94f4ac58cd30ab1ee6d95e2661861566d87325e41cb484d99e136288319a65791f0cf2441a63e89b09241c26cef15a20c44881122276478ee50d13)
(br 151
(k 6 14 0x10d47c7394e14e8390f22623e85829cdb1145d853899aae3788f9321ce1dca88ef1f42ac3793622619e4c94f1ee6c433ca7176342999070e763ca891f2bc3428994f21a6c4d3)
(k 9 26 0x11f29cb318622ca790711f4fca585685749c4ecaf11b13630cc926634c2768d90b186918bb13e20c9c83991f10e27c9190b29e9589993f21634ca78f72465649c843a4e47c1dc45887244244bb0bb1de22c32c571a607c9f0cf1cd0d06593e2b4810870cf26c9191f54c58c958c328614e7391f1de41c595394a42bc30c4d8ae2b4418910b60ce3b81f07620460d1f44c204434db0e72449492715a4e4678b30cf2ec1bc7723c55c6799515e4ccbc83b8970de2644d8db0569ce5394b26e1b659839d2b0ce47caf10e2de5d873a860e261a365649e81f4af24e4ed13048a3e4dca988f906434949132662cc95a1615e3dd230e710e26c5788f91e48c4f9961ee4a4918af2366985acf715e2d26a4ac92733c55cdb16b39c698aaa728395608f2366185315a1f44c8770bb12b36caf09714e11e579064dc14c4ed1b15e15c568b606d9de8687707646c7b04c8ef0f44f86187b12229c3b91e36c9b9160db13223d0d2524dc4085791648c8f93112946cf70f71de5989f8af27636c4885399e2cc3d9362362767b90734c1c4434c30f719e698249762044d88f96636d0b0c307b23c698912162045991f0e21225da1e2c65644394f26e1ec778bb20e116ab822d1f42c36d0f11f21a5987387113621c4c93710260ca98b319e7b86da461b623caf05f15e6984e15e26c289430762b45991b10224433cf706716c3bc9707b41c47d0b0af11e09c4894336c2bc6f0af0a62447744c29c43c770f641c2446709f2eca788311b26c4387391e11e6185388727a50cac94f26e36c4f8d322c36caf2261022628d91311e54cac9ee6584c89391632c478870cb2444b88395e48c33c32d071ee20c3788b44c36cb30f71b65d86792723644c4389727e61847cc314e5bca99432664f4839ce19e41cd32ad87))))
(br 34
(br 83
(k 8 28 0x4119c6783513919647cab07e1741b4930570de5b81da8e5e42dcb915e0622ac2bd692649880844c8ce0c5511610730c45c8990a41c85591e3e83690e0de0de4d88b10f12c5983ea5639c198f708e24c43c872c60ce399392a40cc4c93d0d61bc478b228a4b84c8c210304146c7d0a9264008558e64341a84586214c434188ba03121e3e9230b621c598ab03a4c40093d23c23c6120c36c308339366481f88690f4e415c092064bc2982c96121e4bc8191b20c6488791f05922c818c933c26cb705321c4c86d92323643c819c11324c48f1331a64c441d2b2c628e58c9995b36c36d0b02743c979030570764c8c913320656c2994f08b58c4797f1613249c98533da91e407319e2081888b2ac3dc3903721c938188ae2646d01a0da41d692722368784597223cad)
(br 105
(k 7 19 0x1cc872f22e48d92622c4b91319e41c132a289720e0e6ad8b31962043bc9b2263b84990f236614988771969d88d89b14c21d2f0cf2ac2045909b40c10e43c9784f2e419c9b0de24c298ab1864cc258399061324b837996578bb)
(k 9 27 0x8d8b313929e5ac5cabe1ac2d88121632c368ad1a724c24c9c9561861cc48c23d1b0afa8e818879de32c67873216d4833c5713223d331a958c3523397210632c8114710243c1cc409861087b8a610311e4082b9321c48786712e5686d9031ce2c6af8212669785fc8312e3dc739561de4cc22d0d1322ad3910d0fa46c8392f38a2ac8186793b47c24d3729e6489e1642044d8930320c415ea78731261c8290a22acbb03991e1de1926d89e08f13c9b20615212627a1e10613ccb05b89e2d82989616e5d826c2795e2e46d0b708f26c548c211e2bc8390b21e40ccf0af1964c45589327a30cb18db1de40c9b91616453c858bb0c233c648c31561b4498ce21e236418611764f481907156206126879862a426ccf0b2438118b30af272458c321643c9714711b23cb18b904642c1d84b1ee0145586da72164990990299de36c818cb22c3988d90312627867a660da338310812dc478592b41c43c90727610e4b8b90c92ac368591020e25d8479962b43960c4ec4990f266419290be106339ce2e439cad099956af8a92262cc1ceb9a063065b84593332c2764c51f2265bc8190f10e25ca2b4e1ce186879362064c92f057a463dc9c9a7266594a18e718b2ecb985da3e4bcef08693b69c818c353c4bc2664d95e2647791b0af32c5d8b30e72ac5b84c92e6d86588716e85a5612924c658e715e2dc4c4a923e13922ccf0b721632c578bb21c2bc990e730c39c6189741c2a2a793172441c9c94325615a4b86796648c438930cf47c6595619e3dc30d072365ac4c9392524c4aea8a21a216a8a5e2c633c5d8b319624d030999072060e25597619e3bc8694f25e6484595a2649888fa8e1ee4c55d23c2cc604605a92c225c869c1342a295f19e2ba4c815e9492621a4c90310333c65849976c3846c408b716623d872b42652f43d57)))
(br 76
(k 0 0 0x0)
(br 26
(br 62
(br 170
(k 8 20 0x2624348708b46c6d88d93624446c930ec839591721168981dc9113eaf847d1307a53c8f07b9365a4a88d30ee0a46d87120e2629590f28e9d8869594cc19eb989325621c7395f2b24ec2e50b15127283ab620e46c4c49c94f20e678b913339c39c89a3e266918338cb12636cb4a162564c4a395d1a636ce090b1724ec4d93343db30f709b34c6d98f1ce9784f91f1a64bc578c313339c679072b215e4cc7b89327647d132ac5391b2be3bce494f3dc3dd130a74c4618c38ab42c4cc5851b33c53cc0a8e156918c090f1ee4cc38a3e1c14cc1dca790747ce48e75e426689ab62663dca3855a162e68f83ba7211ea790f57456c34d2b3325c88795d4bdd5)
(k 9 23 0x29c6790f12219e4f8e70c64d8713253b0833dcae88b097a5651cb487719c4ac3d12f27c3dc91095a3660c869592465a489ac643c24421d6115d4c42bd372b22b23b96918341d871071ce4dd031b52ba14c6499e1d881abe08358ca390f13e2e4659694a49c833ca92a219c064b92760f40e49f10660445851086a1e51c64922122574658632c20a4438af0a21224f8a90e2af829d0f2a224c4591f11b51c95a6e2f22e5692724a457081a3e3bc738cb0cf36c4349b0c948c94864a361926550708999247cd491b08f9928385fc9f4a430c5313b2459b11b10325e6d8cb1224ec4da1e1de9c91e11e4e49192b2a22066d8ae99646c4acaf1792ba9984ecf720e4cc6589334c48c679921926188d8cb2722449388b18640c26ccf23e2ba738958e206739c7b8a6b195636244c23ca59432b22e41ea1e324322ae8ef26265453236704d090711f20ea88a7855a2646c9b8aeb522a21d9733422169890766c5442455d51c2e4389c13326a52b0ae9564a5390e70e743c838f72722e4598579a624656498aae4ec41c564f71a62e4498e76cc85834c8395e056ab90b12639cab10b11b51c9195d26654503585cd10d1731312f2578cb2765a5130ab42c94833d630e28d82908f1dc122daa0e2f23324881db12704ac96943c4c448a560cf5e455d0d1ce5c8878a58b1a369890d29e4cc33d0b077252558b90bca3649caca0e2c62445315d48c4c52b6a49c827cf729e30c8193320e20c678e72be2fe9184f97223c36a89a8e12358d1b018861206369690a72065481e8f20f24f8c18e723c858b943c4353958545))
(br 72
(k 8 23 0x1dc4347b08199e34c7b8678ee42c498ef196574ef24e2ecb18b319e42c81907266514ac9394ec0a62b9ce13e1ce41956458658b321c57c22ccf2762c84910309334c7389991e5c85451b11e57c338330cb27c46ccf0458ba6d83386d12c2761b45991621c3b8ae2b25c8658b924c36c5e4cb0ce33c4188f2aca70cf131206479b101e91e1ed7903ba360d88d89611f46d8111f1961750d0868da47c2588b2ac2ac338830ee164869b111e2b84390d24cc3)
(k 9 32 0x5d0459063249b0391361989b0b632c8181487214c6d82987e1844ec8b19e4784d91b06e30caa82905e2e826cc312c7908f08f21c6788b19c26c4585b2ec0ad29c8f1a626c5d83391614c1f04591e318868a20ba06b29c21c6723c2cd0d03f184288bb11618c5692623e10e33c4991ebc84594f0ad18641c4386117626c8f0cf20c5786d88f13653845abe37818629c8f2360a416611e3b90e06c1ecdb0a713667ac22c2644aa92f56453d0d07b15d10320c0d90d0521ec874c44c4391e45d84d8c6184c089210f1e4298c925614e21c3b2a42ecb90c315c176618cf15236c7b9391963244d9561160763d85d18660426c3c99e07622d290c657c19c378cb1363dcab11b2b44acb90ab15c2cad60ab23c598579362a4276298e70b320c5b87709b33c32493959206125571e4136418388ab23c498a922c24c579a60af2ad2b0c30b62c88691b1924aca702d91e5689c8492ba21a47a526053304388b20633c5744b24607c498390bac3829c9991e1f86784794e1369493310d4ed450cf4bc32c5127c42d372a251c4191f3224ac5fd3146c8395908349c5e50f27248c0ab26c8795a48c499860ce21c1c93e1060c342c29c2625395121ca38cf1de47d1b2b489897a1e2ec3dc9f0424e55d13709d9268dad624624d5309b236156499392b29994f08f85f1de1bc1f8870424c4ad22c2621da8a09212c1f8830ee2c82489882cace50c879790ab47cad0f624d2907b16124c9c95103e22c9889f434308618559160e42782f04f21e2bc1093903e43433c6126c249371c44cc6595214e0e24597205b22c5e4088590e4868b90a61bc2487115c6d)))
(k 9 25 0x23c0b93bc738d31669d8fa1365b84daf21a61cc478af1964386589b12c166a7a521641bc0de4d95e2241483d1263384d86d2b41f55f0979921365699e1925580d87b06d16124e4a41d8110420a42c865902ae83d8e62e44783985715d4bc79089abe5b8fa4f8388812ec42c8f8e721e4b84ec558db44c9389da0e40c32d1f172126574ef10739c2aca78b327234c9899e23e2b4598cb11e2aca39394a423c4d8b31963bc578cf0972ec25c810ad2ac2c87d46c40c9191328e12e24e4f9022e43183399e1728586d9074a447c61cef19e1f51b10b1665b824d8719e27c790b709b33c7385b9dead8738cf19634d53272b59161162ec6990719e39c8184095d2ac3c85907d32424d0f1849dac227c478b307e25ce48236b0a7627656aa20642bc23c4f8ad18c6484739225c1f822206bc834c811bc58539081902be8658811ce1363e8c917623cab0bb047956658db0533bcbc8e223e46c2061893944c4ec739031bc55c1921e678a889d8cf1262995b25e40c2b4ab0e239cb91590fa2a24f8648624e55f14311e32c358af0e22ac5683d8c0902272478250725e4318de0a44905993b2061ad612a62761d8b08fa07e43c932720cf5848f1e418c39867902116558592563089590721e5e5294cc2ac28e838ab2aa4a48f2862560fa4a49313673845a262365b90b07d16e6d8d311314f43cef09b15a6781650f17614c2d9631164ac368c91565787389b25cc3)))))))
(br 192
(br 129
(k 7 23 0xb995f27654cbf85844991e2be8da8e08ac58a39a621e34d7744c5988393150c2e58510e55c9b8a71514ac2628d95f11e5943f89f2de2ec6798717930c5a93329e739692b22c634c658b333631e9988f48c1021cc998bb4ad0b0a7054ae615a5597d11e6789f1bb32c2ad9116332454d070c343c898a9a9e0cf5e4a798551c57c999576a41dc558512b22ec53c2f11241ca18ad2e429caea6e26246c5c9694ad1f)
(br 63
(k 9 31 0x13714f4cca284cc53d5728a5fd0b1ce12ea5969132132828658e72c69b8a303f2bcb2a5623cb795f28e2ec6188599e3bc4c442ccb2525b89715a0c298864a8a196598999261b6cb8539ce16a4089498616336c44861196369a10659eec187390e2665d8658810cb1244c9552a662c4b88742c1f4b19871864cc2188714eb782bcd32e52b0859a632d3716110e52cb48932f230c7388f14f15e32c9ba1a4e45e5452aa2c6a18bb594a38ab92b16627c6d86711e1b6988e729650cb19de26e67a1e13217953d2910b256868e730628caa94b2868395902488132c41cb721a4e4a884a50f4aca186992620e9b8578e62e447819ca89a67784a4cb2cc4a4c30b5266558778aba526d841ccb2ec4344c4a8a52252a29ce1a639cf748c20e698a58d30ad1267b88f32c24c910b612634cef0c5996558659761de6d8c31870db51c3b8671ee266498ef0c5a66958611865a50f0f728e2645692b18636c77832cf74dd310d328e21a3d94f2a64dccf44c32c39cad2ae25c7b8890d610f39cbb12b1865e4ae9534c41dcb305996ea785b8ef44c414ab14f17685889877a565784cccb41d1f)
(br 85
(k 8 24 0x2163b90d16a29ca589ba2620c5d88f13634c9c93312923626657889af247c33cb51225645548692934d0710750c2163b96620e44d2b10748c4cc5391f29658cab94326244c4095f14627c9b8db11a23ccb08fa3626c698b322621c4794b1922bca193926648c5d8cb2562d84ec488d344c2c6324cf13221d1b0d329c36cad1132ec5985ac6715a2652b0af234b48811520f42583f0ce2447d11e4e45392915a57c859962d64ec56a3e5642ec57a467b86788391b2965bca18bb2262cc64a76514ac9231364ac2bc870cf29cb18a29a64c44b9860f72d44589715e2566d9130da2646992608f1ee868b92f252c659312ba29c4ac58d5d14e5bc8389b17605f22cad0838aa6183395e1ee47a362be2c68fa66256a281f507564e7)
(br 195
(br 41
(k 8 21 0x1a632c5d8cf1665fc2b9ee30c5b87b87b84c9a632d2b26615c5c83399e30c77086a5283894abe20e918839232bc3dc9196f28633cbc93339c2cc48ce723c34c438cf2f2554598c328652c2bcdb1ce4acef011d4f3dca189714630c5793711e36c7792614333c5d899136256998539ee4dc5990b18634c584bb9b61ee65895a0e8d8af9771ee4dc6787ba762666d8c310708a58c4093734c1bc67a162be4ec8399619e8da261162b2a188f2764e455d072665bc9192b05394612b204bb122124479232667389493b21653c930ef2cc4344490732c3bd370cb2bc46c988ae0b322c4dccb3dc3bc858bb44d1f)
(br 19
(k 8 28 0x21a9192b2621dcb4979166574a68d31332562b45c88f186aba8a58ca998512b58429d4f131434b79790a6a567b88f1662665da1e1053dd55095a1aa883dc9495e8388799e266a5877a8e1322ca49a6e50c34c34c931b633c86907246858b086996324cda89ba62644bca3611e2e46789316b4c42bd232163dc9b891236205131311071161dc5a9021eea384f8f74dc6186f10d29c2dc8588118619d1b0f721c4cc8f0f72bccb1291862d4aa96512958c48c8da1a1dea89470b74cc43450d3133c11e6da9e23657ccb11b14f4a4959551928384ad1b414e710d0af2c64e58356430c6792b12e19c5692309327c4aca718542c42d0712b2bc9b86796653c46cf712b26442c4dd1b32d1f)
(k 9 28 0x8314a5d89913e21a6996f0d329ca38cf1462864aca58a33bc21a7b8ef20e6d894a160891862488307c8286185b1f42bd1303e8891ce419260bb12e4184ba1662cb789326630c2a87d08111c2f8af1ee26453a3e0738f707ca991314621cb491f204cb07512b2a6196b090259832c4484988a4089114e2648f8350aa568998c32ca4ec4c90b22636c7b8a71a624c204b30e717c204cb099ac2868338995e41244499e41d1b0a79961a6538ef06f2cc2f8934dc2c2498989614dc4f84495e53c0872242295e8689da0e1468f8878f72263bc8399e10620e458932f221ca78bb0b22942485b849224e70e72764c4238551325684389126e6244ed1b2d253c1790715a658b09661690fa658ef1a654c678438c316c1f53122653c53cb31261841123a9060b641c5b893196228898339de39cb492921641c6796a408761b62c2276869ce20e9b8f70db33c5d8879a62fe8d8738699ee51c8f8cf4c41868fab216e132578cf12241d130f723e5989994b23643c9b8f716e33c698892b244c39c228b61064988f966408ae123224459070739169991f0e733c39cf710d52c2246d8b62cc2246d92622653ccb10f4c45851b0598231bc538db1321ec498892b48f0c194d20a50d3312320aa8877a6219661857d133dc34c95aca21eab8899b610e12b43c529a650c6d8f742c60d790539ee3bc919510a242c9b8778ee41d0d0959ee32c8794710b2253b1372762ec47889102244cf10f14348ce70c913343c2265ba8e4ac4c9311615cc4c4a39ce2868587394333c9da3614f1570bb4152b1862cd3111b1dc5fccf0e752c998db09342c4c5431120bb43d0717951c9c93b4a545)))
(k 9 27 0x32cf715d15115f30c4ad2919e26c5d8db12b22c5548f39c5553346c47cab9372568588693e1573dcd312b2bc2668699130652c699291ee36c4f9391867789984ad1b21623d1f41413e98a4626e4c46597b2de266ab8b320a2aeb594b2d24e44cd511322d44dd0b1373dc42d850f734c4ccdb11f4ac5fc77a469d8bf95527250ca595d2f22e4b093356447c4cd1b10e52cb788da163dc778b59b6264bb8d318f48c619432f28389d86497f33c6589323e2fe7b8af8ef4acb48839774e51312b10e2567b97d2be1ee8295d1735e41a6b08b49533164349d8874ac34c6f2ba2ecbc823d3336c3dd991335d44ca1e2be12b43ccb4c421623c65a1e6185cd131a60b94cc479610da53cb497d2be224af10e52c5289588f4ec989573bc36c7b8b0a563bd3715d1324cc5d50d21620a65857a0e4e441ca7aa29184349b89729e30c548992bc9c8891226788793110e5e4af8cf20a21aa89ce13751c32c41c2ecb718636c449532bc67af25ccaf9431662d6869311de09b16e998cf12e13659c98986164ab82dc67ac2208a99671b63bcab88f09225c438b90b24c4af161186434989ce133146434698a92623e8971dc44c2c91a0828ee262318fa21c9d89312e23c46899a865d421c3d1332cc2c8ef29c4cc658f72ca488b39051ee55cb9932067204a50872250f13313343c5ad314ac21a9997913739ca895714757424d431861469590b12b3dc449928d859cd343c53ce719636c3e97913222ca895310f2ed3111b2467b8578cb2ba30c459670ee39ca88bb23682832c95a9e8585999e03ea622050f27c449330e713346d0727611b41c4095711252c9d92b51ca19394a545)))))
(br 24
(br 92
(k 8 22 0x33c1ecab05d24c3381c9460bb39caf0e75642bc73a9e19e5b88f91614e22c3087b11e1025d89313628c545330ccaf257a0622c49ad64cc3086f2ae39c9d8999762342049b07d53c50ccf07d29cef09f1ce2b2998510b22dc8295a0051922a84589b33c28ce71514bc32533082514468ad05526611c3e9432b2144868a61bc5391205d29c4901745589b1464ac6d1de0de4f89997619e23c8b13b4344986a488858a8a2640c9d8cf1de2665d90d12b48c41497a1e0aa448452b214f2561a90717933c3b922698a88d30ba4c8205a911e49c9d96534a744bc8af23e4342c94512b64529)
(br 176
(br 129
(k 6 16 0x2362f248c5d91e1f4a789f0b632c46c9f21e3d85d9564fc398d4b1634cbb82144c44cad073a9a34d2b0cb2562ad6306b42c5e48990f25658c2ad274dc2c68d8cf12b4cd43)
(k 9 30 0x27d1310716b0bb66d1b20a26e69a76226bb9590cf25230d6311b5e41f462c8f49c44c930930934eca197942c20e4f91b32c57c2d49c97325630c8308123c224bb434226998cf43c659370353dcbfa3615c4cc8d24617346c9ba5606a85882ac659407b8fa9d8a929a33c3b24e03186d26c5194d15233c3b1052c64596546c65842106398490cf2040881a8820a96a432c32cb715e53c3b87b92b39caf8cf10d49c26d370cf44c7d1132341a8110791520d6468ae124236998cf226478d48e72be9188a083b524dcaf839893414b28fa2ae23887a8649c959850921289188f1024f8664bc8fa1aca188f2241042e94314757c9d94a21e0af23c28c408510c255d4721649d072c60d322d2b0398814ac931de20e3bc5388f1ee2988293e093a0e1a92b07d1147903510422c4994a1262bc8910f2560fa24c3528e104ba9271de0ae4489f102594204451b43d1330f748cb995f19e9ca8a27663cb999b2464e4569052ae39c39d4311324c6590b0cb1ce42cb9a7a6bc58d372560c7a468391b0af4ac4985b22634c51cef0cf1ce3bd631ee42c1de94afa4e50d56c3bc83843cdb1865789f28a2044993d2b22569b92713723c8284348142c31649a361de1de478bb2364dc85a461b602f2bc434751ec4092b26e34c3bd0544c15e698ae97336c569050272ec5acef0af30c09d0b2362056711308134c7ba8606321ac183eabe55c2493d08694e4f54308111c4345111b4dc22cae8a718644d0513d24647859d2b2864f54d32c1121d45487d11a5789f1de4f49b88111e42c8d8ad2866789584ad3328e3a895a522c67b95f0ae0db43d4f20a29e8389491e29e9193d2b227a4ad2739d8707b9551630b69ba7613e959230cf49c4ec419761a69f89984f9232567b8838b513e698bb03a5785d8d32166183a8a311a17c41c1f49b2bc56899a7227ccb08f0fa49829d1b1764ac9382aa0e5644f93d39cab))
(br 168
(k 9 29 0x15d14f43420eb996320651c858931993bc7b92f29e0c32c63b9332ce2dc538cb07727e46ca393716e858f720e21aa7a3e266c7823e65d1b136b19cebc9230595646153b10711b5cc7390d17320e27d375145552b0bc9371ce3bca99572565d51f4f4d088107308b08b1ce828959132b6998998de2aa4c8a711f2d4154572768d94f2b222647d850c3a6e9181f4c2a3e59c9992320e4acacaa626e9e85a87ba3653c3586f36a41c6988d0fa3bc6795308b4f44d90313e2b481039d2b0f4488bb0f20950d1552464cc8d92f20629ca785cc8f84f154738ad5e422d3d2b24346491e0ef44d4513323e11b0c62c91f5e49e9992b22f2a288287a4344353b11f2043c94a10b19e9e9551a66f4978ef20a32a839ad0cb5e4da86592f10240c8392b0ae23cb2a3610346c33d2f23e32c95a2612b435751b5332554aca463a9122360b5266c286993721a2b65b8e71b6aa88f8e731e15d2f137246a795308124c8184eca7a6e59cbaa7a4cd1b15a30a8694d28e4e43bd2b2ca5d434dad37a264b58a3b9a764435b516329c2b68daba26e9e8b19374bc4354f11f40c3b224a28ab104948a78959ee1968f88f0f727c47cc308a2525b885a4627e1ee899a611e648839b610d4a444d1f33c534cd96f14e55c8698f21624c5b9671132ac41c9595b47d1b1332464acc78479921ee48c95a762769491b3bc2369d9ce17f44ccda0611f66cc397f1361ee6590313e4f453865a0e63c738ad5e42249197915a4cc48d5356591)
(br 200
(k 8 23 0x838ab024eaf956bc90b2e6bf8bfa0a0fa23d2310343c1de938408e72ea3dc7795b1961f51f246a98ac847ade43ca5893aa64141b64795344c1eeaca862a68585916f48cbb14f24e122558ad5f421e8f8e607529c878c3164c289b00d664228b52f2ac9751324cc8987d434435a908fa165e42a89915a414ab94b21e44caeaaa23e22633c5b19236c16f575133bc7383aa0e43c2ded69852aa1f55915b23e5cc8997d30a8689191f20e4344507d2a6a6a7233242d4d26642c1d9771025ac4d87d27e5ccaba1e47ca19bd20a4349d9394a447c678c31b634ca18e71de434b297527a2048590f20653c41083b622a652d6537a23eae94314326c5e55b21a2a652c5489b5d4665553522b51b0ad95529e39d3924650c7791f21e434648812ca46c8193d2ea42d2b)
(br 32
(k 4 6 0x11321a21aa28753325944cd53)
(br 156
(k 5 13 0x6148929e47cac85358743c228c920e47945352434948ab)
(br 216
(k 9 30 0xac9032ee44ca1a3e819122d4619772f661c225652d62b42255b13d04458d4d15d764a991328646d9935a6840bb32c998e71de3dd1f2964141650f23644cd0b2a35243db51a932422545091b9a2ad7530a5f446c9985bd13324ba94329629c595450a727c9e89e95639c3e8cb15a11323655844a3e57c5694b21640c47c8592f1eea1897a9e19e56c558db14b4bc69867a0630a65d0b048a36a28e626e13e89a7a23677ac62baac83b81dd6314e324a7a3e0ea30c5a8a50aa1742c89914e5788909b1f52711f19256452cc309b39c9e92919e36c41d0328a32c8f16323656c4f94504d93e56ca991b0ee30c5b8c944c77844a1a1452ac93a0e2a652ca2a521560ae489762b2a184f51328a24e3b91e21a23c81a9e2862164cc2ad2711e8f95a29e23c5a8c30b5244868ab0fa1c82ac9f34d7f0a7a7a30e99847a5242c2a8739ee0e6b18cb16546c0c328ca78fa24c4c8f71a62ca6d8b5b0a0fa34c278c906a4d8a18c31b64dc898c216415c9111242c41c9ba0629e65a8a0c35bc8593721a46d1f43d790b2a7a43ca78c9156514a697512729642dcd30a9d92b)
(k 9 26 0xad23c8790721651489081ac62aa41c8f8ea59cb2847abe2aa5d4c1a865649e8938c18ea4f4435590cb2a41f55f54c19744c57c56a3e26d1b1275bc549a72b2ae8a382dc234af2968d88191e4f5131ce24eac8612c667839d1b2aa2ec30d0f20e0ea868e609b33c83a8a23e0e667a163bd131dc2998520ecc8a911a116448612ba4f42bc6d2162b4be9452640e765d1b2965146982a51343c859a911f6142b6a2a0e2b477a0abc81cc891e40ee22643d4514543454d1f0a958cac85327a23656af2228c388f11a3bc5695d20642c2a825e47ae623e216cca1a11e81865d0d067ae632c81a265d451d2710352d1b197136a186592741c224ad1530cf23c56ab2bc84888911ac2847a7a08a154548a60daa285a8f22481d4892042ea17340c6989b2fa2e6aa96721e8d8aab0a206a58ef12f43450c93a0e2deac8ad5e4d493b27aec83dc15a50cc18a747c578d303e8ee7b889936b19592062ce9e94b15349c244a1a8a2aa5145150b41c1f45650728a26c3b84927a54af25592b))))))))
(br 178
(br 90
(k 8 33 0x7d1911a12c22c287a26999632ce5bc9f9892ee724deaaa8d8571022c2d89572960ab2365849f89b2ce89aa22f247c7f03bdbb5453b05e51f14c618a729632c9d8e705e26c8f10f4e4b495912723ea78778cba364385591313634c7312723653c4393b1b61fc398e723e4e421d0f4ac23ea79272c6948a891b2522c2c395948c47c2ac9d89b46c54d0f246564b4929256a1857877a3e644b49612862c29d88711b58c958cb16339c9494f2465655b12324e43cdd96927251ca993314726650d8f18f4ac8d8679331762449c88f1b627c409bb28654513093ac29d8554af2ae0fa9d9431ce51c9988d95b29650c73af247da541c5e493923089a1e46ca1ac231695861d1329654cc59632d253d5518751cac8d8a3e56d3711f19e4ccb19473123168d846d4729e564a194b0e639c54d0f2661640b2d890728e684d48ab2c22a452afabc92326e4ad03)
(br 82
(k 9 26 0x4a40baa191f1ee30d291e4434a90810e430d696c4bc95d1291840ba498c310732c9108f40c22c61c2991f2b62b49c8bb1863bc2052728a949031142ba2484a11e47c7107908f1c4091031914a5511072f247c2d830a1e1fc7b8b0aae29e564cb11f40c738ea21a1d43bd1f2461cc9b9450c240c49a2621e1d4c395716e32c8f9291615446a5a71ce40d1b34228a2f247c32d071ee3bc30853aae1b6578ce1de998224a71231c43089f1661dc250db2a453c999ce1962367393950c4cc6454f40c32c699291ce58c3995b29e11e2454508f40c45873a8620640986af84e48791e514819632a620644cb0a6e166958b092759c43d430e718654d1f0c3a1e948c499b1868d848c938834ccc48a894e1d4a98a8b0e0a68f92b1914a415254533684514959612b6244c316326e324089892d6724acb0a362a7a1a9d88787391f19640c478d891208a9583ca1a0eea8a9e21eae8ae84a32254c910d8a0e43c23c458ef25629d8721a3a8a3af216629e73a4e2f25741ea3615e2ae5d8e22763bc7389318487)
(br 34
(br 176
(k 8 24 0x11b03a9ce1667788d99e29ec38bf9ee28ab58aba8e649290cb26653c1f4db3423bca2a561514ac9491b2f641cb795700a0741ce959831962dc9381d15e9983a8a21ce1483a832124bb15126656841d334e494ade0c2998cf2f67049d93d2fa6a4a39432364fc9c9453421bcd295743c34ea793f2ae43c8d8ab14f33c9cb3212713c249a108b6649f8ad04f43ca392934abc83081847513cab826c750e2cc8938da19e3e88daa24a425c4a49b16624c790aba469c8ad17344c21c818e728624c19257a763bc9494f4acc303ca1e1924ad1b19e1b69389ba064f44ac750530fa4784390f11b3249b88f2f2838ab0478ea0ea4d9450ee21c648a90da2dc4189203a4a499a723bc08e3a8791845c89c91b2b4a7)
(k 9 30 0x264aca3e4dca289ead63885bd8344c698a729e1f45a4833b24ccbe9892361633dc9e8bb2964fca795910f2d283887a8a2367788d90323e9b81c5b10196650d0070630e51311b34d7907148c514839433b252ca7933382144309232362f23a9892b22043c99224e47cae9332ce50c5693d28a20489a8e3429588395723e6c49baa218b5a49b87d13244c8d94526654495a762fa29ca88b4a7a124590c3aa22ec3dc4ad1334250cab86ed5110e6c424a0e2569196b3323885daf22d293857d1319e62426477a3e56cb796924e12481ac6086af24ac9d8a76c41c56f43c362a7a6e2760e2a899219241c0f52b2ac0fad8b5203d44c818a72ae26e9194f06749c49da917d144c48191831864cc9181931255ce494f3525e4538b22d2878d891e124ad15117f29e29cc19a926e8f97921eacb0a256684a293f1ee40c879272367645393308f895a26a89c53922a2cc9472464dcb594f31249c6490f0c26a585152574410cc91f24643443c14b5220e568bcad22a4a8b62332958a1a3620ea293b0829488d90d2b223e819232263426996b29e2461f46796b0925e4b4927614949720f71de4ac6d9571ce40c83b365fc9d8cd89eaf21767b8ef2964eca78b919e39d2724622641ca788d91347c15e89acea8846d3b29e694cc8a90ba1e49587d4a420e47d5134a3250d1291572f24ccb79892ba1e54f29650c898a9847a4eb48948e630e8688999e2526953b11f40c8da1e15d62c869891291e5a9107157306a99a71162e43e8ef3520f28686d85c976558cc95a172698479791724345494eacb220c1ae636cb594b2465a4e489393b6c47b8ef09243c711a16a539))
(k 9 24 0x532b62b4a79610e623c434a795e4f449c8f8c31dc55c879b628e6595111f2461fca595713b5acae93327a7383bd0f35251c9c8ad2aae488f9273dc43c43d1f50c49c4cc7f1ee4ecad8ef272958bc83f94b2f2a7867a1e9b89994b05d95f48c47cc32d6d996921e23e3f97908f49c2ec3f1331dc39cdb26e0fe53c5d9394a42bc659a626e4cc9c9292a295a0e17650c869072664acaa8b31963dcb086789d873ac65549596113b41db31b33dc4ec9b14c698a8b928d83f829a3e2767b95b04f996698b0a7211b54cb48d9a6e19c5450d1a620c8f93906d87a1643b91e57a261551074ed0d27a362bc96927218348d6129613949d5313b34c29e8690f4ac2c2939692a29b8b095123e5bcb98cf26648cb493920e7388697f0ef09b53d0f26e0a36452b0772cc1ee9da3e276699394a45acab90f24e48c2c8a8b126949c9691b15e46c53d58c28e8f95526e5846995720e4ecb7a362a62a2869230814ac9c830caf2f21856116b4dc47d1b44d870f71b620eab8cb0db29c2768f9ce236b1829ce75e436c73aba1ce32c39c7730c44cb19a614e47d230948c226ea89230a747c4cc53a0e26665839c670fa52c699862441ce30af2276a183b93314447d1343441d590e72264a49192b1b63dc4d8cb1514cc564492ba1326995e5582fe838db23e93843c9f8e729e47d3d1221f523062d592be9e9533424ed6f1612b45bcbcad223e3988399250ca38b09274ac5851b1592f246d631075442bc5e59b29e704a996f2a252ca196944c2be9e94f15f4acb99132d2165a915929e35ea895d4dd03))))
(br 90
(k 7 30 0x1732f2c58390a211435aba6f4d78b0b524bc918c7a0e3bce0899a5642c1059117912448c95947216cc8bcb122c65e57504d84d8ea25d6111627c4981109f204184213920c2d8832c7d1441c8478922c2c88b0b122be9c93721686822d7526e55c95a3e0c2948149325f44dc9c8b22ea1049107511b276434e484b24e42cb08a595623667855926ba84509b14e5f44885118429c29c5d2a41847d26e0b2322664338911d43e89b5e531)
(br 216
(k 8 29 0x10d1ee58c408ef1962354510d4ac3a895aa62b561161574184678f717939d371454a42a49317916454caeb220ada063e85913224c56a26152578ba8bca7a8f873887a52152658d31262c25783796140c33c65a16102c883e8aa2f22ca9e11340c5e51f1034ac2a5a915e32c08a0a0b2be865830a06a5820e878f729e4a4ad93d14f4acb1ac248ce68aeb6a6b48699b29661cba9911322b48fa760755d43e9072fe44c5693b129515890ccac2132c895b23e2ad39022d5d27a44c7b8931961f453867a8a03557d4f132bc8514ab2ea69cca94f132c492b27641491)
(br 148
(k 5 24 0x3a96f04216cbc8af19624c4686d092b097d1727041854507a164958bb15a64420eb0a727245e599)
(br 84
(k 8 20 0x2ac6d01f8ab1f44532c2661856107623c7d0ce4e4c891f2fa2286d16153c9889f33c0ce32c518821b41f461206bc8cb37a24c9d9890da28e9897d1149c9b60bc99633c5b94f1b4988290de2481c84104212432da1052828236bc9030d40d4f71961bc2492211f2563e96128e4cc678a31614dc81846d6141c1f53905748c29ca7a1a13332c4939c2c21ceca88a41c44d332fa47c869553125d481022af2184990a206733c9d86d0826440fc9108a38a4c9bd0a24e45d)
(br 152
(k 9 31 0x458af199196488c493d0295e46d473b22122e4873a1a308350b662c3d8112062deb091b5d4578af9962f223e40ca793d245990ef1b64c833248a262c28d8af07d47ccf0a71647515d0342c2264678ea5e41057527a1643d0cf2baa284885100440c574af2760ac8591f17611e738cb0af0cb2463bc8687329c5994f10216441ac61131ce818ef2ae32c8f8af2366181a8a22497d1260d357c256afa360913dc7384fa3e2ecb0853a7a25c4983d0a6184459560ea868731722dc408511323684ac4ad971f4b9881075584658bc9323225e54f191724d68478591325141c83d022144498b95d419cb788f07a4dc288b928a24830afa828538858aaaba3a93b0a20ab0a223c9b9c10d4c49992762e42484787a3dc9e88124420ab793211e09ebc95d06d244b08511020342181a87a0c95a16118457c308922449589b0bab0e9d8adb1221a21a61932052bc8590910cf26c4ec8f08f1dc5c8af17527c1846d0b214426c3b0d44ad7d1262e8e293d2ba22823cab0fa16433d0f14f0645749f15e1b44b824b322b455)
(k 8 25 0x9e891033a8e5bd2720e2b579027c7bababcaee24c5c93b035575271ee41cb58b921a72415a81aea29eaa933091654a59770f727e324ab8e70a7a3eaa90713f43d390f748c2cc8f8c329e5f52b12746d911022aa56dc126e11f5e45f461179434da8869de704d493d08faf23dc7387d0ee3bc3991b20a488810824ad6310d5140ea33937322554af8aa8ba0ec5bd1310b27ca284090d53c2b44503ea4e0ef57c5588999e0fa5798627c1917941428a44c7d4e443432d791b422c3e895a7228842ca70fa43c8d2ba21e514aa9072fa23c56a6620639c9d93329e5752310521e434bc90327a42c9b91b24c0ce2048f2560f42883b916114368831722de468af9372f223c8295528e48c878fa2be1ce959232ea5e44f5032fa115330cf16e1ed130ef20a498256ca989226684c38b71262767b8959ce48c7d2ea2354518561)))))))))))
(br 130
(br 140
(br 180
(k 6 18 0x12b1a6bc8d3166ce8b6a3e4ed2911f176a8883a961a67783dd451662b42a88d2e42ec8f0b89514a52f2ba0768b867a2628e2ed27047a8a8194d)
(br 206
(k 9 30 0x1de3c9030c244c7ba6246cd29a911b18603ca8ea2ad658d6116b5c4a1844cb095f23e4bcde8c2bc8276b5a8ab783c857d313124a54523e5bcbc8458e2be85bd616545bcb59a12ce3dc9b96311668c19e3ab365e438893112c685e5472524c84ac9190722646cb989ba06654b6979312a293b2ae47cc6a9e45c4acb188911a1d4a19b934254c515792be4ecb39c12ae2b4ca9bd31a2ed3310319e123184f718a4ec8f9172a6ba8ba81c440ce72263dd315b4ca9171324cca791b3825f5c913164448c998a2a5257c9d95325e47cc69716c4c281d46493f3dca183dd293625cc4f9531a6b08a38d4a8a9190322e266898bb25e47cc8aba0fa1e4bc96f36215e9984699616428e498c319e41c5b49f2865f4d8895a8a94889a7647c4cd03176324569910c4266d889b93b31a5d4af92f16e2cc89a623bc948f713313eae8c92a40e75cd452ea2e2618ad1456643a87d091a6230d6d17528a4dccc9892262cc6191b24c40d1f2762661f5913a21574c5c131a65439db130a57491)
(br 38
(k 8 26 0x2ba13e2a67b93b5445f5310f72ec29d031071c43e899122206619170b19862ec2ec731334c44f91711b4ac8197524e4ece713b614898ef08311b2767392322e41c569131863bc5d8a89221866491e2626789496323645c77913276252ae98534c54c4bd6314e32c8d92b12b4a49d92324e44c8b893a0e33cab11b09b29e27c988738ea9989127e20e6992f1535d495863498a525d438ac21f4c287ba4620e5d8b198620e678479de45c33c65a2626281ae20fad4ac655ce09a127e5849893724e244a987b9294ac9d92319945c5451312b40c4a4ef11e33c40c7b9071de33ce49b92d6184d08d323645c1ad5136a575471171313420b23696151c2bcab12e136398ccb52bc84c4a89225da8a1ce0c2a287128e0c2c6855032724d49953220c4d89613324a44484f8fa45c4a55d23e614b9)
(br 92
(k 7 27 0x489a16645994336a714679a932a5d4be94f1326c4b793b22628c5d8b32b611448b32644a18c3b6253c2ece72761471f4a78bb1228f83e932a69290c41a116662494a8a6c44c8bb19e47d6d2fa5d4152660a31762446791309334c6651f2ae40c3132226420aba171245310cc97130a189313140531eed88c88fa44cad85d91a51c29d6153400825252104e49c1312684890e203dd4d34c9327607133d0325247c51cb184895673899176308ad)
(br 162
(k 8 21 0x2f24c5332864ed634cd23584d091b24e45c6193b226958c90e740c27cbb1de24e6781f4e719ea38738cf28e244958ef4dc2363dc678ef28e5447d4a439c4cd2b0b248c898a3166256698c92063bc678cb05a51c5d86111407d5fdd51ce32c9d9292a2234188659312061967b83112934c8b8ef342a384f8d31864ec899031de51c9497d4ac6e4bb15c4ec8d8cb19e13e224388ab15e2342c8b340c5fc3dd1b39c4ccc317647869869aae1a64cc91a0e50c9391715140c9b93b0f72361cc4f92b28665829c95a363522b8cf1b14a42dd7f08d2eca189f39c244419430ce40c8389f07d1bc208cf1922ecab0d33bc6d)
(k 9 26 0x23c4c99927620e1034fc9589911a1b4ab1264ec9788f88fa564ece709334c544ef04fa567b8b711351c44c7794f206918979530beaa6324678d35e4c68ef20657ca39cd35a5d42b94f2769989d87b9a62ac619431ce32c2da22a0e266bc8b3036afa4bcbc9532965b49f94727649cb0ac62864eca59a92f28f877a569484ed6b25e57ca398717d4cda10c4266b882ec8f185311ee948bb18632c39c99a3e5c4ba9990998e68394d16d29a9581cd2b5844cd2707b8ef2ba32d292ea9188fa0619e39c9112f6144ad1722626249ca785da3e31691861a7645c28e67a0623e7388191732c32cf723c48c619330e757419045cd34fc48c33d3114d49c8b893256819071514ec4c5290989264ece71312524acbaa66558738cf1ee2cc9193327632c528911120f4368712a5b90a59962ac4995d26210e7b8730cb58c8b8a8a4624424c4c44793b51c488ad0e658d030e72dc2dcb3073ac2958c90b3266778cf4dc5f428c5593f2e2584578c925650c598bb2662c68392317b4eca78558e729a4ec959231866585d8ab49c4dc959431562ec918cb16653c8fa0644c4ecd313725e584645271ee39ccf0a318629cbb89999623c584ae8991562cc6187d5b49f92b14734c9393b2d633d290c4314558a314a704698629031ce24ca70da6844ac649611122ec918a50da54c9d8ad0e2d8899067a5e2f24dcae8499eea391320648c698a3a7e32466cbb14d4ed5113f13b39c9392b30c3dc4a59b4cc1269f8cb16329a9b92325e2ba948f71a62d6838c3ade29446822d4d49c2341922630d990cf1ce41c1d4ab1765bc999670593dc698b32445c4a96e51b))))))
(br 148
(br 182
(k 8 25 0x15e27e48c4fd6b2ba2d6a389fa8615ea28cb3cc978a720e2ac3cce70ad93f2768f8ab25639cb894525eb18ab32ca18a516e4bc3b90728e5c4b094513629c778cf3dc25ea896628633c4f8b71de23c178871ce5d84393b2d656c5587387d16b3cc52b22574c09710b66a43cd2b2c25145998611f2766194528e03389728629d4741c6793f53c61c5b1473cc978c78418c341d6b14f0c339c8f92f4ac544a3aba28a59a360c31972565cc67ad68f8e725e50ca28f74c431e958629de3dca286b2861e62d89da624bcb18b3196574d307b8bb1126ecc68e7382ab9311364bcb88d328a1710a351cc685523e704449910ea2b51b41d791370b5a8a9586ca7e1ee4984accb4ec41c6b2f250c3dcb318627e8f841d5126e568958f74c42627b9071e69788394f26e584a29711376049889f33c30c9895d2ed0b0af2d2574568312ae48c3dd3113736447cbb23656c4c4e725e51441d3b0a751d27)
(br 190
(k 8 30 0x1fcc6821644da8ab2d255c50d5b1996a41a8593821545286110710750d61083a6656cabb3a1dea592f13f51c2c28394b2d29c8ad840ac2c088f88f8fe56c4e59911e61c5592f16670477aa223eae8bcae22c250c538550b2294ad9810c22649797114347c2253929651c585694ac1ce2c63f847a0eb08f329622449c532b64bc0e6959435c445852d2b28e8d895ad221eae88daa220e8591f382264998591e43dc584f32665e4b186d0af33c778e723e216c09c12a22653701347925624c859c116656c20820902d48b911250c0157906a352369712a2a2858ca89ee4dcb089f29c439612a223c7994329617128a498a74cc5589f14665841a5e08a5783c98a2a25c4ad30e126618cf1de1e630ce71520612041a94a2e630c408ad1ee15a738da10f10222ccb1ce3142a8520f239c3b90b14e185272f210f2dc6987725e1045c8a710f3dc2c8a92865449919947d31)
(k 9 31 0x9584983e92b2dd4f23e14f63d4311f2867995d594e28a79535ac5282d9de0d96442bd3320e2ec658f748c8585794f23e4fc8592331a62452a4e52c2464fc7988f166604bca9e42cb1ac229e6a52f0aba1629c558a32c62165989f8f748ca190717947c578e715716529e28c4797714e2bd0f32c53d2b0e7705370cea5623ea19c531e34cc68a51966048592f296585690f31de55c699d11764bc3bd6124ea38578d311e28ca586990f3bc598bb2c6166998b09862d69387790f574a18ab1ce46c85832d2314a3cc5d84f15a63ca3a3e17634c73b0e4bd3b18131a4dc6c54f4e429e47c3cc77a764dcb8acaa8931196738c31a616eb188d8f6364ab8bc90e1a62ae87aa624c5586593e4e446cbb0930ab46cf727e4bc10ec09652ba53d230a79eea5841d0f14e678b99662b69d8bc98119359ca99992d634cab85311633c9f92f1867983b8bb2462ccb38a79574c47394b27e4bc9d9de2f2a188393149c32cb38810f74cc6193f09249c5e5072862e49d95719e3650b063c598592661850f1a942c4b86d1343dc34c9181cd0f2a685b3a2bc5d8a79e6246778c328e1867387ba3621683b025945943c8e76c439cab97229e04b70452a1eca887ad295832c2dd7941c2d85ba1623c979271761b4678f710224c5295d0b2a462ecef32a6248914f54545)))
(br 152
(k 9 39 0xb90d314e39c5d8f710b20639cb907527c34d5f27687852aa622c7782a8738934ccd98af33a294a39576043bd6b2daa99c934a122ba8658de2a6b98b9b322fa4c853db362c4cca70f340c29c778e717628d871031ceb795147c1a6858f76a432e26642d4f2e4818751966a5790a895514e8f95a0f732c598f312e4e4a588b1324fc818d315e39c9b10b10b29c27654c45a9e7bac221629e29c878b713b34c379722045d9534bc15a5cc6656b2162bc2b4a72068f89b2c253d370998a8a9e798bb14e3bc6594328a26cb091e0f313f5ac9d8bb2f62566585d95e27c6790314e1bc8589947c47d2f136584ab04792b17629c85a3e1165586f0ce34cab90315e50c9c96116e51442d0f1de61853c2bd3340cab96d11629c778c30a72ac534c88a726652cde93f29e28ebd89f2ea2a51f1ee11e9ca4e0b39965454f17254c5588b1764dc778c30f349c2bcf71514ec1ee3bc8592729c5d9371e632d6d1511868f8698f32a251ca992f14f3bc9b8f7156aa85b8cb1de1728f87795e54c9b9275ac47c618f32061eeb88bb24e34c23c9d9de99a4608fb2e3b84cae61723ccaf3520814cd2b16b1cc5996115a42c2bccb15615a678535331328185789d8ee40c658ab2c26987792308f4e4bd8cb21643c6992b30d13)
(br 143
(k 0 0 0x0)
(br 162
(br 137
(k 8 26 0x41c8792309f22e998c311e6588312227d0317646c9c86122e30c4d93f26e10316e3d88143c478558a336423c3912267828c5799649c8b13224c29e2bc4dd172726595b29428c5d88312230c498991162e4ab93b22e8585792e19c4193322e578419722ca4b8ab1221564f88b0b213eab857a722cca184b0b732c19eb49022869189ca7607d1369989912227c4096129e15e61a1e10225ca534c41c698579462ec5590b0b212c5288116616132c5189b09b33cb70cf23c498d4a0616e4585793224455c9d92e468878af12e2726790b12207d4bc265272461141c84d14a2444b9b222c5845852755c558bb08f236618a7a564ec659e62e64ad3311e578bb12255c3c93f33a624b695b2d220422d612864e4698b31862d29d85da5e2665e4b6aa229e28e57a4633cef)
(br 131
(k 8 23 0x10e42c8125628c558a894e29e4cc9caaa65843ccb3dc32c6b1763bc47857a5e33c7394304fd2b5ac0e2b8a66266919431614ed1b11b14614e4cccb1222bc5d92f29e15e388cf36459c3593329448c8d8f726458c4fd2b2661ac47891865a7623c95aaa5bc858ef19e2ecb490f08f4e4c3029cbd9ce15e698f710e266679430ce8d8ab29642cab89f5e40764bd692164cc51d7114327c11abc94a2243793f15548c9b9890ab3621c53913926e704b497910b27c5c5231022ec52b020ee39c9145c3bc30caf13933d27)
(k 9 35 0xd901f54f3dca697f27e55c39d6524627c1b446d5f15f42d371761ce53caf8cb24634caf584818578a733c4c89195729cbe8b32ce5350b2be51ca98b5a7e2c257832d2b40c7988d9ce2ec40c9919e8789190b29aae824d0b2b648cc3085b822e4d8a2e0799ee0798fa48d6b2be1eea7a362ec69895a16b0899186574aa81f4f745c5846d12b40c67ada16648caa90b14f57d8915715e57c8f10f4bc15e28e7b8e71e61e639c579161264ca361ce8183e93e23639d170f72cd790aa99d2c2595690d62cc479031e639c4495d0af46c1ccc331248d3b0b4a7648c648919e61963ccaf8992bacc89daaa30c558bb11e56c678aea364bcbca8603ccb753c9f8ab46c6793b15e40c4c8339ce2444f9875445e4878b30fe27cb795f27e40c8b839d7333c9188790b33a39c91a9e2f2a18bb18634c97a661e63dc3cc6ca562f2738a3a0645ca18bb21e9382bd2311e2cca5891a862469d8f30ee3828b8cf1172ec939571ce30cbc88ba664bcef029d0b01f5c145cf71e628c818af07f56c1c415d6143c2e4799321a63cc5188b13e5587392f3641b2538ef48c2d6878ef22e61853a4e1168da56574a89892665e5a106752b4cc22e5aca79d129a5f52b2d213b4ad6117d50c379ee51c678959de124246778bb1ce30ca791e26e97848cb28eba1e5a52b0f74bc518cf28e1bc52b4228e93a721330359ce45caa8cb46cb783985914a5bc4f8f311714f46c7127e7b85550f34c46d030f748c53c6593318640c32d1742c5ac8b8bb1862aa919432ce3244f87bada5587b8d3a3643c818a32cc77a560f721e114389a622e266919de5946789591739c22ea390b5b48197223c4ad3914f5e571)))
(k 7 23 0x3cc2565baaa53c4c96141c5795b25e2664ad0f09211332d174dc538b31b149c5d8c311734c19626c6790714e398b33dc0bb45c7339c7788b883a56a185447714a28c9184387789b266898a52bc44cb714e50c598998af24c6c8f726e53c44ccf19639c54c33d1326e9791e2261bc678c924e4dc34c9312327633c5d8a71ee32493a0e50c24ce71133ccab))))))
(br 98
(br 134
(br 148
(k 9 33 0xaf0da1de4bc858e7574549430ba25641c85a7e19651873a966e44fc9305a1de272738b319658c698cf13f4bcbc89194341c85afa05d20ea8b5a1515b4196699475759d14f27e29e9894b14e4ac2e9ad43c262738cb20e764da9192165cc5c9c92ae26ae267453c449cd6049f8292f26c452853c7533a24cbe98903c94f4c5a910f52c2c94705fc98a1e3c8f30ea1657111226252c1d4674dcb6843c791e69784fa162da2e2a7a2e2a49c89790f0af4cc858d319652db15742da9c8ba70455cb6b226b5c50ab84f1315b4e720e2cca190b49c2a27383b8c88755b49188311e4dc449e62cc7796f16352c879272168f8c08a199b126a897124e6453b2c2352604574a526652c8782b6a3981584ae9b119650c9790b20e28e879370a94fd7d1917141e85905aafa4f8aeaf22640f59d045d6320e4c4795c48f8c89814eda5053d4b133216aeac241c8b879a5e76454da50798af53c73b621cea184fd0f20e658b0b727446c5c114f6244fd9116349c6c5c923e1ceb68beb024dc1774cc85ac249c148413722ac9783ab0247c838e707a164ec93730e27ce48b9232704c897f37a4ad3b3325e59513b1b630c598cf2663bc518d308b22e33229ea8a7e30c4ad4b2f2172ae8be8a7926999e60db10e959b12f24cd070ad8af07a21c49a766c46c47906f5dc9587f35645c4c9991914fca5a1e26e4eca78f307f544298ab10f5c44ece732227641899a2e1993cd3f12b50c2bc24cdb09334ca18cb15639c48d3f1515c49f07b0d345d4b58c36c9d8c349d65)
(br 162
(br 46
(k 8 20 0x1264186719653c4ece71331442763c94e27614e73932196af84199e30239d170409521135948390b37236c95912042528a70e7264b893e14f1362bc36ac6204d4820c994ac54493302294c30af1966a4ac89f2f24645284b8f2124c088916455c9997327e57c9d893ac25c4c09512624dc4ec5cc978b99eeb88b32164dd2b1892b26e5191dc05e8b9790822e44088912b2aeb0865b420795846797929c4bcb09ce3625c4bc9862561964fd7534a98844844a2ec08d88292e2184210791643724c84d4650f50cb08b8a761ee958e7052132cc89992b7446d53f1734bc39c878b0a760a4cc9131664bc1c5176e45ac91b422566188b91327e5cc4bd715e45445e59919626c3ba6e2c25e58102128e4ac7b92f2b660485895a669886e5512e21243c8cb16473422d37564f3026ae214ed08310b2224266b98389ce52cb895b6c4b080e255c95b7228eb994b3023629b8b3614adb9a56539)
(k 9 27 0x548d4a2e0c48c82caf243cb881c53318145cbc94f1171dcb894a22e7385a5740b2529861bc6e454d7907e57cab95d2760a4d49173320e40c8a90622f22484a03d1c4408c229c4c8108e72e2664c08cb2b22dc398af1343c82e4611061ccb08b72b22bd471e63bc409610cf1de41c2b16643c43c8f1a665c710816a41024599614439c5914e28e34c6d9a90be204c092e09d94eb0867ad61c451caf0e753cae899052246ac8b8a2e3c8b093e14e2a4ae8cb2be5642251713744c5451b27e43cab88baf226ea38bf8a32ae45c95a4e0e72a46106132a2a499843a1e44c8b92715e4dcaca76368d89791172242088b14e184b894a10f4acb991b2f22a455d2711b4fcaf84ad475841a68ba6e0b2ac8eeb284585914e26c3f9a9062604558a311e27c1e86d0d413722ca393b2ba5645390f0de30c1375e46d45c45c878411b651cbc8ef5c44c8a55942563886a4c49791904a4981c49bb720c4d49812561046c4892629c89d8e715243c4f8a716e6640c8970924c44989988b021544798c326245c8114a4e45782506a14415))
(br 178
(k 0 0 0x0)
(br 202
(k 1 0 0x11f)
(br 152
(k 9 29 0x1163dca39ce1ee43c9911609e3c9cec18978ee09eac88cb5614339ca795929c48c43ccb2a41e6ac8ba1891e4459470794cc4f90b2f25647792625e49d390c306729c30d730cb4cc390cb1ee3d8659a62462a6b993928e28ebc8cb1794fc19c752b2578a98cb5443dca79a117125e3dcb79a1152c69a926666485a562fa07566ca7aa62bab787ba5e57c858671271515bc9ca8e2a224e738a20da168a98cb1ce2a24c82917432cb784caa20c8a3891aa2cc8578e7124bcb720a786113424d390511d4d0abaea961091aa224ea397312717d4fcaf8dca5652caebaa1b4229615b42da2292b3526642e2b990f26e56ca796d0a72e224c288e71563cd2f173644cc839d712da918152f20ce30895baa2a4624816345749792329e144309431d4ac87b91b1528caae0ce6d4dc88daa25c4acb5a2da266a3b4a0f26649c8dc90b574d69512c21e6be83cae2266d282515250cac8930c614e42c3a90e5283f854c7546cb09a52665c44f93915e1b48989326e3bc87b0213644c918a8a562be148a5b9a25ea787b8ef2b642c6793721e5c4979135741e4a889325e4fc5494b464169a52662bab09594ec14339d232a2624338d31a146c5b91927e33c7b92725e1e632d5904d754859ad02eb4219e56d812661e43ccc08d313e33caeae242c9f84f8a7266264368713dc0b6919de342575d505d4bc549594ec3021e62491b1d49983b0792a44383a8e26b4af17139a5648586d102498544ac9331ee12324e43cadb0e2b66596b51c306738ab1a62cc79a5e6044d0a392f2b22d44d05d2642d0c69811346596f132ea8ad8b51564bc4c85d24c32d0b5f575)
(k 9 33 0x4ecac92f27e6e4a7869a4646c41c41d632665646d55d352624cc8959ee2c6565a1152a381e547714b092722e754878a89a155c9b94f2fe544678579866d4899072561967381156d2ba9d93f2968f8dc8a5b42a388fa1e22e5b4c4abe1171c4a794b2be2dd7102653b3426044ec754ac898d0afe33cae9476341680c32568f8e257551322714d89811ee5acaf90f2e2be88b95123e4acaf97d0ee2e2a3a6622e30ca88b528e624c09912b2574be8a7a66a984cd53186b08558579862cc57c7723e14336c168454ec7155925644d2712b07f174b68b6a2e57ca595b1532be52c8f917684a3baa1a60772dab890729e23c519470cf264711121a62bc3cce73b20f739d7d6c43dd1f1b1624575a908fb3aaca5e2e25cc2c9872da6241157d2be56444c798db14e978618cb47cd49910891d42ae8b93b2e60e2d097d15357c5c5472a2dc82c822e3888a2b88b3526449982c89608a9382c8e65444482283a3623a83515d6d4248f22ba152d0baa2665c4150ae8d3224538b31260342282c8f21884491f6043ccc094b2b2b094a9c8a892b5d4409a5))))))
(br 140
(br 135
(k 9 37 0x32c4cce728655c2b92f15e0e66990313d47c286a694746c5c52b0aea9a5f43698d34a2525f5b1206614ba9432aeb08b886da7a584a192b25e614bab1629a4cd1317531a9d8bcb421884787949c07ccc91730a30cbc93b2ba624b088932a3725347d17d054ea9c114aa29c918d014a9a5142889b0d633cae8830e72641e4450c4438a389992b5c4a283d10e15c7b8fa16aea8a511b11e20c5182d0e62945a95d10e4483ca7a2363695206a47928e21c36afa1f48b93b514da98505a644228a7ae2714c687501e4cb0e7266a796728e52d292ae40c8994324e4bc8f9915741e5751342e225e514109431c55c57d382724de991342624b087505a634ba94727610e32c619750ea1dc8f2f2268a527a534dca621a513b25e5f42a92915d28ad491e55c08a498ae188970fe21c664c69851295f4b19792ea2680f2aea52634978b534a6b4ba93b29a9885904b8ae36847a2e0f29e84c44d7042a5b914a1b600aa681f27a294439471d414a5f5292ba4cc368d312946c5753109ac8851c750b41909b0a714d1f43c91e09b34a0e54d46c29c2d14d5f44383e84da8a21c1689a0fa368a5061843a36738571ee44c1ccd32ae11e81898a3e28ad09320a523c69a7a3082e89f9615f56907d5a4598934a4ae9b534a45c30979132224529ad0ea5c49d93f2ae50cc69853a2704a3963342644076ae96330a1cc2943d31a50d612ea3dc5a51f2264bd9d1290f247cab9313124ec4ec6597d2f2308989ee2fa40c9d9b62bae4829e3a9315359915d23c5759d0a3a9a4ec53c313623dc9793322ec686643161433c8b9532764acab86dac24a439952276b48a6b8207d53443957276a285b8479b632cb4a7a9b8265031ee0fa264d30b35a44b83b9461b4b9)
(k 9 28 0x1b61b60e66592339cab8b31462bc4ec57a061ee9386b0c186f47c4389329619c938af30c3dc7b0b744c15b46d2727658cb494b2ae48c998564790fa30aa686d514948be8b589baf24cca7a3656453c515072962b8a6a2619e39d831453dc21c47b0a30aabaa228620603e73847aa211e9bb6a614535452ae47ce29a90b25648b9135746d45f559226534b193b5c40c247a7a06727629e679431968192f1233dc8f86da262fa9982687210649c948bea3e3dc898ae28a9ea6224e4ec7b833a266145152322e5a44390723e674a192f0ea6341d53d2c6544d18a8ad6d0a8e20e45c948cf10725e53c89a361ccd31cc590f4008890762d4cd81eac632c738bf91e6346d4550515849497d0b197536adc8b509a3a8ca8730fa4a49999b2c65d46d1295c41442a95619645c23e818db23c398a324e2bcb88b725210323ce707d0e6112d8a8a1b67b8b30750a31ce3eac61ee44cd304488322e3a87d2ea514be8da20648c9d84794e0e4979171ee55c8f8af0db33c598d32fa32cab0c40ea15db92525288184c95623dc901529a5749e9292fa21c1699d06a0522683d8a2294b18368e60db2063dc8991f174992a42ac2ac750ae45c3696314e3621c97d0312c61b45d0a68fa5a8418b22941911304d41c7b894a5e4f49391f19629436971072b493e28e33c7b84d9ce1121ce3e93d0c2564a995f24e47c8b87b1462ac1ccac99e1550310313415e818e71562dc7b8a31dc58cb30891b4b907b99623e818be8619570ae5449f96913ea695f14f48c9d88da4e236a388da3e61ce70f725e40c4bd1b684b885ac7b8af25e1b48f8a739cab11f1ee5a83b93b20646ca39a623e57cd49712ee1d44f91324e99917046d7d39c919712d29485451b09908a1549494d0a91745288d91f1e57d17558425220c4f86d5f5454c41ce48c3e91f40c34cf71161ec5191322e2dc5986d2e52b))
(br 148
(br 135
(k 9 28 0x4c45a91f13126e41d4f24e2fea28ef13745c21661a7a03c8b525e1fcf32a630c9993639c5190b2d4408ae8fa2945c4c307945c3a8379124e49989893d22e9b8a313e6740a42087d22e6742c979112a2996123266738c341c1466584ba0e8d8618498872dcef08db2a61d1f11b11f26e2e47784114a2a44b86f27a4996624e6789e25e2d45851b4ec27c738c320e3bcaf09ea462ce73839d0727a26cc30cf2cc39d4f26e42c26c1e473092294478af0b26594e0f307723c4c92f0cf5c4a28a5574c899d01e47d4c54d09926ebe84dcdb2d4574890b09b626e79aca29e738a713742c36c5986da3647cb08af14e77891a0e1268b83bd4f10e20e4c94530c1866d94b21657452d1725e372989454f55705b2c624c5191714e42c9e86db0e47c0ae739860e62246187f0b220c30c988fa28c4f87532c32cb308917d674b293d22e2484395e092778be95b13645ca287d20e3bc8117210e6ecc78b3296264978ab8e74c51b05b85d13e738db2ae4bc5c9071310fa7793d5352b14726e2564f53b12628a7793114a0b60ee49853ac21644489b16614a438f209322e539962ae8384484f8de13e5a8a712610e31849a6228caf0932762cc778af2e421c2bd1707f29c41844926126618da1961864985d204d3)
(k 9 31 0x5cd1f2dc1869585b8b547c57847cf357447c8f06b0f42e97915f4cc4ad43025a56538b1a467386192e1861e6958b218647c3d8990ba294538ea0b72bca3073a566d82625b9e6a785b9662d61161ec53c530935145192b26626497899a6252c574e73cc538db14f25c22cb328677810e49a5625ea78b313650c618b534c5845b51f51c34c3388b0ee50c55c9312b52c9992712339c479632361024d8ab16e2cc22c4995e204a692f0b9514ef14526c5b8c330e2ae7386b17346c9993f12b52c53c3bd7323c3bc618e747c46cb30af58c322578e749c24c19ce750cf316d28e28e4ad3d1566444f94323e49cb18b357d170f31a65b5370798b9a628f851a76584539470f339c45d4315e26cb893926e34c9e88333c4ac27a5789eade356a591b28e60448d1f2be8b895a6236c46cb194e15e5c4d311f1cc9b9331461fccb0caafa28e4dcb195e28c25630cb595e9182489b95e39c398ab1521564084b0fe6586c59d32a5a4a89610ea6444d057a5648cb70a2a664f8698a327e19cab83f09a27cef095ada1475b51b17d0cea282c84b0de51ce725e27c770752722464f94353c2466588b27e1cc4b98732a50c3393d1ce9d828ca713248c5789711e12c2bc9f1232dc55a3e23634c9c99e23627e739b627236ca191b49d0703b855a3e458399462cc33cc322e1d4838a788332c8d85155734c2ae6789ba7e16e9392f08b27c9984f9a62a45189b15632cf30d32aeb8834d2b25c47c27c9e99e4bc4b97128a41c6192b4ed0b))
(br 152
(br 38
(k 9 31 0x7b87b95e5d43dc750f339c7784d99e2e42e442c4b9472a2a987ba268f81d5031e63b82ba858ea0b4ea9b53725e49c8aba2651c5c94549c1270ea59cb88ab1a632c59a06206ae9371de3dd2358407747c858f75549997920630e342b59e60419b62047b90b5547981da460ef6847d0978fa4d8512863a854ccc83e8eaaa8c4b8a604bc95d0aab123382d6339811022a5550b45543d2b640d4f0a718953c619531523123398119e4ccbc90b5151b1a10c3059a5e53c7ba364cc8585cae2aa8baa4e52c3dc85a461722aca2a069584c92f0724e4819791371023a8d308d8ba4d84d84db123bc408c3514554b58732062e4b08c32660e8265551e621c9995d48c23c5c94513628eb095f10230c9185e1365145cae2085ad651d552e22cc8f84f0da5d43884905a6844b8810932e2c39332ba208ae9450735c47b893a8e47d4f05d28a2d4439c513246d2b43c4fc879b926e21ea780e46993744d391233ccac8b911453c39c8d891a9e798578822e42e52b15628e8f88f99e1dcb09732ee58cb385146c1194f24e5bca18410960e46989993615e5448f94f4ac46d0311351c40d2354c53c419792de3dd710af099906a991f226af860cf356451c671270a708336c5994f31e14e36c59ae633c578d32065bd1b28e0f28988f8de106368814bc23e818870f633c3b8a72c24ac938390a2604204a927c47c20ccf13624c46ccb1a623e4b84d9ee1c50b1331329c834c4c93621c8f8cf15e2a41374bc4f24e3b85cb061861c83c92f4ac32c578e757c1bc3c8da05e14f46c9928e2e4478cb29c4ac49c3ba8e4bc710730492044143d7d)
(br 162
(k 8 22 0x918e730214f054dc90b29a878658dc87d2168184794a5549c9361ee1968789990339c5c8ab1de49d2b053a0633c779552722986e4e70c09ce4d8534e711630c3e94f27e9582aaa99232ae2e9b912e19c8582a0c2574a19570fa36893a0615339ca78cb15250c3e8410f51b10f16e30cab92f24e25ccb8cf1de4ac9ea2603c95126654c3e90b19e2a4958999ce2ea3640c3e8c24bc0a97d1021e42883906a1c4169550958a6a661e5a929e40c32d711743794743c1753903eb52938b78a91b47705110f25e40ca394d2165c49c8a510f1c48988d94d2265c4ef1531e4bc8ba1531741a64ca4644c858871561f43d07214a1a8152c0aba4aca387d1b49303cd2321e1dc4f8c49524cc46d811741e4a504f9164cc9ea26372be8b8af20faae8266aeb724ac8987d1b4af)
(br 192
(k 9 33 0x10304f8cf40c5350f14d23c3cd5347c53ccb8ad8e70b61244b94312632c124530ada1e548738cf1a636c6585a152288af12b40c2a4f316b26e5588196310e4ac4594310228c7506a097126408aaa682994a1ce256998ef0ef53c528af08f2aa3a8f71555bca1aa62662a4a796f1263bc87a768d89b873a1e36c67867a762bc5288dad61b42bcab0fe40ca993629a34a30840afa53c63d5516a5e4ae8af2d65d4ab89989995f6ccb590f4ec46d03584136b7aaa8d9432a60143683d2a49b8a7972e285482a57c42dd51bd4ec155204cca36d2846d5558419e43ca796b1843f8af63447c1108b11e2644f83d1e61fc5f1632665ac750a96d46657920601dd7314e8d93729e2e4b08c21bc5b89f574534b79a515e0143783d1064ecd088a1021d4a69610b75544d89f1a51156d1263e8294102ba8ea0f46793b0ab5549ba3653c7789f5444dd3910b5c42165c8f72725e461d372665bc4d96151c11e658b932e25c5aca995e11ea38579de2a63689910f24c32d7d2061868f83d9034dd13)
(br 186
(k 0 0 0x0)
(br 220
(k 9 24 0x15e95a3627c89891a6e3bc938c39ee093a4681a8e31aa7867a162465bd3b0e76a4b88a693b14d53c9b95f2365850f14f11340c1e69ba7629e8588d99623665ce71236a40f291ae21a653c9d90330687aba17d4ac54447a9e2e4b788593e24687895b922569d9a928e4dd1f14d0b508f26e3c89923e89a7239d031964dcb68f3256534698cf1de3dcab82e55d2fa5bc958ef1ce3dd1f2665e440d7108f26e4ac7927209f574b1897a9a156998d315d27a534b8aae2fa958cc9725e49ba261b617240c47d3710ea689ea5629a8585ca462ae2e4a691325642d7143c173634bc8e707743cb597d534a984b9262ba8f96d13619b5753314d25eb787ba566f51b7142ba19685a9a2c2ab84920648cc18b9a3e24647cc49134f44f48f9265bc3cd331135e455c9d91323e9b81e52323e5e44f51351c44c3cc795c455c9e8b08fe26c97a1e0ee55c799237244f82de8796126e29a8584f4f354c30c61d0351c43cb51d430c2987a5f4b8b32d289e9472ae5ec9d887a5647c9b95315654414c478f719657455cb995f07a48d6f16b4ec47c8b2a614e9b85112f26c2bd4f0978ba2d4879268d83c82e87543d330a993b25e2c29b9a912f4ace28b7a9e1b62ac478810c247d4d16e0ba3cc930ab1ac1662e87520d1b0fe5c59b04d92b216878cf1ee2169791f2a23e897a7205d2e499857ade25e8d87b9561366584ca6e0ef55d1f44d55)
(k 8 23 0x10f3324ac7b8cca3e46c26c5394f2162499118972442d71554264932665e4229ad189332024b32c48ea246b88451995f41252b1472642d4935b44dc938771ee4cca7a7221640cad8f716a206b69ad092114bc91b5841d4a5019cf720643c9b97926647c858ea264288452fa24d5d0670a224d3d0b88664995f42a9335541e93b08a294bc8750aba1eae8aaac2157574aaa722bc6850319946c46d6d15728e53c8791b6246653d5bc2a623c62537174998ab072114bc822aba5841757117d1848183e84542c43c3e91302242c5b42918d1842642d0994acbc9a92e20e4aeb6a0d41e85135a294a9))))))
(br 141
(k 0 0 0x0)
(br 158
(br 178
(k 9 29 0x23e48c7307322647c0c84dd1f5a447c791134e4a38b0a1e35221eb09912725e46451328e5c4571d42c8b4852a260e4308db16e39ca38ef03aa721649d89caa623e3094741c5844e55343c548510b42aca99391321644e489153654b884e4754cd2b09c8790c6d8969342184b8979082a283082253921e4ad370926445ba2e0e615e39c4386794622439c9721e51c528191d4498e23521842c83c8610b20c4a98ea24c8101a1371b6061585232c64ec0c9471023a95d23e5642ad6927226e0c42483d2d26445928a0a8b08448591cc1d08392322636c81956184a38819060c445cf30b207148c730388e687853854a6e24849d372f244c9c881979584cc9470ab45c2ac9b8820e6878ea08ba7258ca98d32c2d89a13224ac99853224266ac8659996c4188d887321e41cc3a728f839c9314e3c88189ba2e51c9191321e0c42095d2046d1592f20ead89a12e262ca28d8a46184b082bdb14dc2ac59826c6726e87838a7227c548991122dc19ccf49c22e4dc9394329e2aea995915947c4dd692263a8a91020ea51c918525142f91624c5849b8890923c81d23c3cc698612c24cc918e72764acb891f0d32f25756914e5c8d885ba265e43988f0da6247995322e684ac8b09175c40621848f0b7264698930da256548ab15958c9ba460ab5a445881ac64aca99a147c2461a636c30d0711739cab11f1cc998e2246b0847a1e34c8794b24e58c10b625ac3695b20e754e29d92660e4538310925a4c48414dc07a398491653906f11e124a50cf1372562cc938c311e3881d16107330c5b9331270750f1590a42b24e48f3421d495a2e16479091b5240c8f8d330e4ec9b9532ba4cc5344ed611d41095931245c8115903891eb896120e43c584812565a45a51f2d653cbc93751c45)
(br 155
(k 7 27 0x514a8885b323ccaa8812ba47c959472465ac534a8a6612322d6115d2d62bd272ba57ca992f14a45c49c8b34a2265a4d32c65142a652a46272368d29792723a85b4a2a72958b5ac2d880b5852f21028b9a50da1d4ab91f2aa998b08b0a1645cccb2a20e4cdc112f23e54c95aa2dc8a88bc885ac2ca81da661444991728a0a883883a466249c8b0a1e5e46791f1ce2f28b82c97253959)
(k 9 28 0x13354cc387380ec79a060f28791e34c5785112691823d0f09944ce289325642d2f0e720e4e4ab95321e1a84ad5365465443c8188b23d1f0751524e49d8da13b5bd27036a0e12340d1f1e62266d89187549c4ad8516119c48d0b12639c5495616b2a61cc919272c243c48ca8891ac2b790b1516c40ec59286564750492d250c2c9950c2565c50544e4c88b894a28ebc83d1326844f8750752acc4844b2a1b4aca2e0899035440c9690c229c918996e4b906132a30a1a6b49321a64ac8b10348c578510aa5c8190da28e3a8d89522d2248790b7820d2312b43d7130ae29d52ae624d2b320cb1531992c6559332d655ca796d2d2e286d85a754713529c8b8ba229a54dc116d30a5e4918549395c45c95f2bac889185791e5288390b21eb08d08879272bab0b2a039a5e4ccb0abea8b722285440cea88a530e898e72ba58444d3b041d6140c698ef12644d23095ac29385850742c48ca8aa6226978a89231a64bc99a9e2460ce3f8a923e44ca78b93124bd0f6e48b9592042045446d0a56a4aa97122e23c0280d27209332a224338a928e0b4289790c22649787124e45db90f432c351565645ca8a0750a6a1e478679564ac4ac2050f6549c9555848994f13245c8f92f097a260ea9191f54c44c47d0715548d51032c448ea9188110f534204412561568f891a764bc073264a7912a99175bc42c9390f22640c9794f14e6148b9390c27142094a2a608f1d52329a5b415e28d990f214436b2224c4c92f5c415e0da87ac216d40c7989921e49d232ae24658c679571cc978b0a7245c2051323e53da91990a40ec5906da5e1bc499472da124cc96f08f14a51d275e45e4ca8aaaa229c4c9232e25c82244094a14a168b913225e39d5151431)))
(k 8 21 0xd31e636c8988ba0e4fcab95515333c2bd231ee25653d5b12354455c8ba5e136938e71330a913e50c8911336c36da91861c46788b9ce18639c878ac92710e27c9da4628d071070c353c770b7a265a45195b1173cccb05d01c85d6c48905d1b63bd8106a1ce5288b89a0924d97107141d4523c0a39a6544ad8f72ae5f4e6b0261c838c0a9e4495d24e48c411230518739868391eb08b0a8a1fca795b43c68dab11e21e9785b1333dc6795d1663cc5186792b0af4cc478a99268984acaf11e564538c32be4fc438e732c4ac998a31323cc6790711e574771cc45c49c8f27626e3cc77a261513cc8b03b30c9590747c4ac5988b12e4bc32cf713733c4c8378ee49c4f8438f747c32ce710622e7987991f24c10e65ac236cab)))))))
(br 90
(br 140
(br 186
(k 8 24 0x83a562ecd28c328641c938af2c68d91f11e32c8790311f2ae262a793f21a32ca19ee2364bc8192727e50caf95d10e679792d245c5dd5303a95619e40d1b18f3bc6992f08912f544db11f4ac2ad5b0cb23e7b8bc97175427c9791e1b50d446c552c64ac4c84107a2ac3992605d2de54449a361cc174610292a4448352dc98a9a1ee0870b63aa761e56114b0939633bc8190721e47d3b062694e29952a650cdc95f22e5e497a6614e1331d41699e34c4ccdb2a203a98636c49a1a53c699a52a64cc9f9793bc47c478d32667b80b47b8cb2c22a47789a43836c4d196244b095653559)
(br 134
(k 8 30 0x36c32ad495928658cbf9474a443d5b286b899115947c548915747653b31213b0b585033aba61579382684d6841cd68832a647c753225e49f92b28624cd083530a5655107b8a39de41c949c51d56d15955c5289793730a3bca38a92ae48c4ec269a126e565510a51849582e22c69d9a11d4068b886ab682d12657cc884d286da86b495b6a55c4993326427633b1a7159d04fb52ea80c21344f92b2369d95f2a6614a19bd2ba2dcce893332ca8b6895a1e53c6793b13b49c8391b1e4919472ae295610cf18d4ec7d04784ed6323e3dc579a15442b2ae92b13e684bc84d392ca8ea0f4b08350610f7564e489f1263e83a9590b46b43094a1b1185d50a3882cc8a908a0a83bc751712369d8cb0673dca183a85a2a443c911260f21aa620ae84d6d4949332bc658659222629d84490e2a44983d2c21143e9952aedc85c47919647cca87d1220c5a5)
(br 182
(k 8 31 0xcf4ec6652b1514dca38a6ac21372e24ecb088734a51c8b9230ec4f8fa11f5447314d5e4b48dcaba332c29310a9a7634a9f94f3aa51d9d049976262cc84c58722e53d472d21765c498aa228e9b87baba3320a8164bc8bb4c59d23c3dc2a87d20e27c3dc9890734c6d8cf1762a44c95629ae28744d89a522e5e54d0c45445446134adc9990d4548a883a0f29b8110526841c84113225e3325442651f34a5e51b24e28e31a8da6220eb18544914dc23c9f174b48a8aba11e0831e4b49170220a42088f2959d05d11e2ecad91f1cc0c5611120731962c86591f20641c3b0ce5c4d096111b23e184478521a14c4618cf0732ecb88a8ac2209171d41844c47b91f17648c498a904a2648b8820741c9562760622b85448936233c8f03211e2e8208c20c28185d8e62565589323e11e4f9690f22ab6a1371966d9570ab2ce7b85d9471866951f1715e40eadca6228e4785d99e2e28ba5220667559)
(k 9 25 0x4f8daa8e7b8a8a2630c5d8911670b196711e948f75cca791333a51ca1a1e28e6784fa4e0bb32d1f22e13147c579de10e29c9ba0615326e878479ee1b14dcd308f54432c4895651c4dcef56425e9893731244c48db90611141892924eab8778acb2a1f4089993126e4e296161451cb39a50b712f51d6f08f5840d4ab12f2a23e9791260fa7b86588f4a432c23d3b2ce40c890d319e40c164f771444ccf2ed272c68190f0ab36c4f9792a23bc5b89325e25e51cacae63dc9499911b32c3dc7787ba86958622c64ac878f725251c15c790e6276da86191e11e658979472a21f44faf213b0c5030994c4b495e3724a4c598d2b25a4ad99155c46c778bb32a4a49789f2761de13b2ac1d9291bc2b8b18ba1888d96e1de9584c579754a39592d28f81e440ccf49c5595115e4bc779631ee36c699991960fa958578e6c28958b09264ec51d5130a1a6ac90323e256559a914f4a4ab8ab8cb28647c81b3212743c9495971459ca38a39036bc4f89935262c4891f2522ada54dd4d))))
(br 134
(br 148
(k 9 28 0x2a23a97d39c678d33aa08f39c6193f21649c69af269452841d510fa5c49f9ad14a578cb23eda87555d6a4ab8225b1654c88544c4b6a694b8a7607517d0f339c4d14a3528f9ad3126548597917975429ccb6d46c5a517d644ab92709c9d56d4d295b4ec59076442c890fa5755134a5e5b53aa0f4559c528e55c9992f352655b93822fa49c1e58d1120f43e81b621e998f252c43c7ba562683ca4e2dc448a51021f418c0a8c22a41f5070a78f21146597720e49c528815f4136b88772b659c27eb19ce23cbb887b0e2dc53ccf06141c07a659521e641cab0f721e938620f25749db7209aa1b2ab084ec658574a789a28c5d9ce33c6997924e171574308a9332878a51232d6ea9a56d46d50b2e655cb08454c40e76e47525e1849398919957cca9572f26a4d285858d352664d2844aa245c8592f5cc54537018aa2d681d0d48f21a8544755c40d4a8afa02a1e83c88a2e2e28a8a7247c695915b421e5cd3b29eb083aa6e6655d07a112e69c90fe014d68b087f6344ed510e71a65445914b2ac63591151704d494315d1511b63e9432fa9889b94b1b5225c51375e443ca1b4a1129c820e1f42253915d2ec188ea272d68d322e2a44997d6d41f48115d1840e96f2ae0f41a8455b40db6d4755c581)
(br 202
(k 0 0 0x0)
(br 24
(k 0 0 0x0)
(br 34
(k 6 18 0x4d03a1641491f0c32621345d91e1045f46110b22e659791615445f55927606a42c9591f21e45c798292b2544a509b14414c810ea05420581)
(br 10
(k 7 16 0x5d42c9571962bc9d93914e5b4128350a21f4d69612b23025c4a896b11f644a386d8f718629e264e70e723c5d88792b32c16ccf4c42bc5388328614e7384d99623d7518128e5456113325e33d7909196d6253713b42c33232c4956475)
(k 9 30 0x53d2b27658c25e679510774ed1306db4293897a3e23eac8998bb45c2a2958bea3e1e4a51a151c11f544c0adad68979332562aa5651f24e6c4b883a9b15b46059d08b8eac6867b5a09799e269715f4a3b8a19e4acce98d24e60c999476a44ad610133295d91648f92256ca38a319e54c5482509249c294a891324e47c378630ee71439c253aa6e44985b2240a52e22c9592459102221eb08a89320d62884d15312b5c4644f312f4dca38ab13214ad48410aaa66584a88e71612a2a3873a3e09ace8a8ab21fc895f43eb0a1074acd48ef22e19e8f92721c1235758f0ba8ea9d8d307b9236e4e707532c2092b08f1961875d4e70192bc53c7d2a652c529392e6b8814db96945d4125271ce28ca989927218451c9795924628ca990b2e62bc9cae22a4128351711f4ea9a526c57c6e52b24e48ca59371715ccea9912f25d4ac84783a0ea4d8cc8fa5841eada12323642c9b8baa76754a98611d41d59d1b94e4a896134ac48488a9923151584a392f17549c122babaa1de679130915b45ccb09ee3a9b90fa42cd2b420ea4ac6587716e624898f717543c9b9a560523545472725c49f92f24e4ac36aa894b36c55857a262ec998d319e1ce7b90b08f2ea4fc5793322642ccb152246ac851c7514e4ac1d4bb1a60ea57865a66196bc9d519e8785e47523643d3710b33ab984ed2321e2bc489793224dc54b020f22444db4ac683a8ae877296644c488793f236644a5b1a4dce714b5e4d48a3a9e25e48d7509f9391d4af0f721e4dc57b0221e679730af5649990b34ae289c92b147266879132163bc6983394e27c0fe43c1349b32c4b89f1de4bc9388f29e1ec911b9087134af0e72ac2bccf0938f220c8d87398644c991a520412afa1064cca39c50e654c67927127564918659ce34c8987d372ab8289730f22ea2ac8994f25e3bcc086716e156b989a264578a504a0a2dc8288ab6942ac830cb23c2453b03a0f44087d24d31))))))
(br 148
(br 210
(k 8 21 0x50c8d9071369f94b266322c08adac22ec20e8fa8620e4dd23594302b29b125edc8d6a8e20e5b4a58592f247cccafa2fa988b685d99127e51d072f24bd8d13745c54c8b8a3adab484fc23d6141c8797d2965a5710b6b024cc9f94b3520c444a165ecc7a66664a39690622aeb68c0a8621e449952d64fc9396525e6c41f41ce8d90b21e1dd1f13f286b0b222b647d1708fada1b698a6ea68cc81dd312166585925e0754c5791126c44f8f329651cd798b2b62c69b96522e5c55d)
(br 176
(k 7 21 0x59c2bd2713124659439c4c4cb53cc38932964dc41cb1aae2ec41ca995712669a9a53c39c8706a2ec3596f2ae24ca993326e4e4ada563162ec6992b4ed0f1272ac1dca3ada2667994315e57c539792b6da93f2566e4b98892a653db543cb286b24e33c838bb1634cc4c53b073a5633d430a792b2da5349da6241dd50e723c3dc83a8e3cd1b)
(br 182
(k 8 25 0x8b88fa7e4ec438bb2fab292f28e4e49395d2d248c9b90b2a26d446c276838e75949c92716545c61d4716550c11e545071fcae8beb2a22e9b92f03d3028591217d595791172f24e4aeae211e1068d9432f22165d8b2a9a5a4ae93928e3cc6792f095a367b92714d28e50c9b96925e8b82461fc9daca574ca987544d49372d251c9c83cd651376d5173aa4bd1f1644dd311650a930229c60432d9114e5fd510ee4bcd4a3e4c44c49b26e2a216e4c81d06a0441499930223e5484194a0b2919373525a52b28e0fa9c87392f1e65e49b96927251c9188f09b943164a397925e5a50713949c39c32d071ee8f8ea27e50c50d9132a4bca390b26e5a5170545457d2e6a689f8ee6bc3e9a913632cbc8a890b4c45356711f49c5455d13f54c15142d1f1cea788d9953229d88d95d57c8b96924651c9c847d172ae4c5810c8923594645672a6744b594f32a7041496912307d4ec1cd0b11e46d511565e4a392f41db9)
(k 9 29 0x9f8d899727e29cb8af2644a9a1e6541ceb191b2e25a4a893928e83841d6528e4e5331e6236918b193142c49d4313945c32ca696509f26210b1b69b97143c47af221e8d8a59762967394710f3cc4dc93a464e48b94353c169286b28ab644c09510ee41c43d1b2966a4ae887a6e29a9793928e09e29d312468f841d651ce3ccb48db24651c9ca7609f873a3634c79aca1128b8b1a1e6f455c87b022b63dd510db2ac165711632e653533262c893724630285887a760a49ca5608798727e54ca3a622baa59c12a26c41898121645caf9392d2224b9b6a0b1a9a5bc698f32ae959332a25a43590b1964e44797917941c13f4ac9890b1e6a69812d25c56724ec886c4839392d2545b54dcca89790b3126c41488920e4e4a896932a4ad3b6345453106a33cc3b1e1ac938ae9712b65449394f39c6a51f2e66c49c9072d20c4c088faca112a180508d8f26f45792723e574d88312ca664c096904427c2685212640937131294225951a923e6557908f8970b639c4f90223e4488f1711e651c978a7a568d856d951ee49cb499b2ca4bca510f4dc27c9cb622ca1285115b20e4ac989872e24e4b492f50c204611655e459181165112654a685d2e24e59110f4dc126879ee48c478f328612b26c558f327249c9b9ce10f3cc958f715648d1f2657d))))
(br 152
(br 186
(k 8 25 0x1865844da1e1222944c8a78ea4ecb08a917121c3b92f1dc612f242c3505206a208510bb20418c53c2b1d407514d3b58448c739632c25443a9430bc082d087ace83b92f12622c5497d1331e4698551324d8beb8a14f244b197d1745e4adb1215748c53c3b97f4ec9389d99e7148f84db4214f174aeae617342c8f891ae233d7d10b376a88a789323e1e447a5e093244478870cb26ca906d93b20c3b87511e4c84389dac6b086588f07526cbb1351b04ca46c0833c4bd4723e46c8f40c28eb096b4ac26c244738cf06a308b59231d41d50302ed6f46c548931dc11e3a902246b09562165f54d)
(br 170
(k 8 18 0x559ee36ca39570db2bc5388f99634c3dd370f743c43c1dd1f65c26c678899964784d9de19d4ecaf87310e2acb8959136266a68a89b612e678a75842dc97891a1ea78a987b95629c8f94f21e958e707791e29c244f70831266d95321626c1dc85891953256be94d15665823c438478ee22c28922584e705db66858e7156122978ef0cb24c9b8a7a9a29e5b8995f42ed6b47c12611e2dccb1de1227389a55c1e94d2a425ea682e9064082e85c45d18c9795f14623c2b8cf10e2ac408fa2a253c9f8af1632462686da56246dc8511361b648ccb16b4dc47d4d05388f12e3184b8aa1964dade42c75075156d0ac2104c498724624cb5843b2e1b6a787b8d31ce4d8a905d5c45ed3719b53424d0b4ed1b)
(k 9 22 0x8191b1960bb14a1e44c87d46c479031dc9193711f27ca38a690325e878298412665345493f19e4dc878beb0227d61081a5e51c33a8d94730252c99a1e5349b0ef2464ccb3a4e216584a995b24650c27c5850f2361225d8db2a6a6899923352634c097d21ece887986186a38a3847afa6348598961c0fa584c4b029ba260ba21e1a95923c0e9710220f42890b0a61cc559220b23a8b6943724244a917d664c087d2c2bc852d1327e3dc57c978e71972c25d93f46c39d2716111ea383ba162f246d3707554b30e2bc244e72a2b684d98327691b1a296d488591b53c60457db92f248ca38aeaa68f89ba720ef1633dc85a36176b089f27251d7108114b46c85a562c61ce27e3bd2f14f32c5791f0915442652346c32d1326e0aea38819475845849f2721963467391f20642d2b10323e53c738872057d07507544c54ccb0cb42c33d0312b2168f82652b1764e4e72ac2464ed1b29e2ec2dd0b30233c8191f16f51c5f49191f25e42c810994ac9c93743c66c8f96f0fa23e3988f1a61b68194711b5849d832c7707725e8d92b1368786d95f42c39c44d5f2164e4ab11b15e54c958bb19634c6d8f72162445587313220493535b5)))
(k 7 15 0x2d6978e729e4cc498cb22e4cca399d45c4cd132b613f3cd1f0a996323ec091348c11289aa2246b0a6e10f4dc8992323e95883b2249c33c1de99a262eca18e72a216f1dd1f25e226918244bb19e2dc9b8a62464eca688724e134978bb23e839e61ec5d90711629c9196126e0de678879ce1ce33c5b0e732c8923c32c6788f14e24c105171e64bc33d1f11739cab)))))
(br 82
(br 148
(br 178
(k 9 26 0x9c88baf2c09962a47992b2862f23bd1f29611e4e53d0f31dc4988d8b620e208c09b613927a6648d9631262a5b143c26e5e58125647c9d94b1b64fc9390f27ae084dd0724e6c49c8f321eb088396d0d623c9b8879b62c66181dcb1b629e8619de50c23c32d0721e58c6193f3641dec0a3e408364ef1a622e659230a94eca1887a3e24650c878932764ac8f8a18736c4891812866c4538532764ac5d64443c9d89e86b2668b883ac623e95879a8608a2e96d10f5849b88b96649c43cdb0d8a1e8d8f216e5ac41d232662366d8c326e574c387f54459c5851b13b10722c9995d204584878ba14e46cb316d0614ad1709b23c1022ca8a5e4f700ce7795e50ca586f0af47c2d91226c538b31020811de664439120647b9762de12e2bca72866d8698a713628ca18bb0f34ec4513b30c14e698bb1e645c618920521e46113318629c8b9960878f32249992b164a593f2862a4cc8613825855b08927623c309268684dc4389b0832cc519de1de56cc306f14e41c61a860672bc2251734c0f621c4fa0e09f41d1715b43ca188f32c26c598d314e32cf70f70d93bc8385b1762bc698fe1de41cd893927a4fc2d8f724620e3bd3b07f2bc16d4321e6d8ea32a0a734c5915a20e6d8b327e50c20e50c9f8b246c8b8ea0f2618164ceb6226c164453dc434411a95741fc4fc8718432d3d1070cb06b67c918439665441749b1861166d8f221eae8a905f184730db23c4348b9e610e2ccef0595e571)
(br 202
(k 9 28 0x42c9e8db0fe514ae85325e49c9b885a661de4582ca3e2562b8a290f1de5fc1aa322da8b8bc9430fc3d82a8ee2362d8af08234c2b89322c5459918128a8b84581a2a2008a911928a0b49e95d22e3c8c883a1965fc478de07a4f48b8921962bc838b3a2e5e4478959ee24c8f8ef29c890290db1646104943458421ebea36112a296927a2c2ae9430cb34c2cc6598145c2ccf708b15141c8b95a21e6d82ca1a4081e8ae897b3a4f4a28d9055232be9c11163c96d10d2c62568d96d3824bc9e90206a32d1714f47c0aab083524cc89796a412b435612d2544a281aa7a15e32c9da3213e0eae231a34cb4885a362c2838658f32d64bca595323e49d0f17121e6e51718d3dc9d822ec0b3a4f4225072d25448ca8a352464338d91122bc1ac5997623c4dc45d3d3cc8591f5748d1432c221e9e8ef04ba2e50c779021968385991e464bc98618b3628b8599de60446c5714f2ae9988f9061372bd2708dada6c88b98116f6c4b489f2a6584a8b1e1ee9d8578f319c22c4d84597628c6191741c4f4b193b0ae0b2838b4af221e3586587620cd31512d21b28b98126641c86a8611e1dc9d865a0e14c23cc316f3bc878af36c75)
(k 9 27 0x5fd6d4646594b2fa47c0e67b8ef2c624c8b1333cc3cc8cab6232a187ba6e1362cd8d0ef5a43cc4912f26e47d0b06743c1e487986286838a58878ae21e248b0a760ee8f8732865a48391a2ba464b688b1864789b9472868b8878188ce1968387912621e1243c96947c22c8d1b245d3d16d27a43c1b64794e47c2c89993b332ae9121161de618db0a70ce578f715d4cc23d1749c52c9d9511b64c4112a782245929c998b315224c14e30a622f21e9a9036d311de1d9b11522cc458f30de0a4791862be8ba3649c15e32d3113159d0f1171dea1883a1602ecef10642c7b90f12ec08a78f22c8b3041b026c8c32721528386127626c490b89792622b8d907650c6d8f32169e8448449e641c8f023c5907a1e41de578cb22e2668783c8b62a29d8a915d9d0538c25b4089c506a6645783d1524edb90a917449a3215e29c4794326626c5190b0c236445c8788d20e65865a32362464bc9512625c47993d1b24ac308a90ba234b71072ec19cdb11714e61843d072862cc468d92560a49885d14e114110db1e642c9790f14e574999714ec498e6a28d48778778cb2464dc8b0de4bc839272da19c27e3b8af196538f22e28b91f16d60461a1a1960cb30c20e6590f4cd6f05b4ec30c4788919c32d4309747c41c8f822a1a1044b8b71de5a48591606122c3b80d2da23411665a8a0742ab6a34a548d4a2e0cb26621e989871861ee3ba8a4343a98d08b4dc30cef020eb3943514cb45c45d1f0595758106107a7142a821c4bb3a30c4d95d114da8110ea634ec81d0412bab09b1117644b69b22b481)))
(br 140
(br 57
(k 9 26 0xf71146d854a661840067ba5627c6484cc612ec26cb48ac9ee29ccc84a0f256811ce70c624c1f8112441963c9120ad11e224489953dc75019d2b0e22ec28cc913e08e4888d071094449ce12220c648bb15a2240686f07e654468450e21d44f9eea88459172668989b8db1960a75650f23e8181648f9592865bc7b92f0b42e69da665b41f96111a0a2a1e3c88a45c164ac90d26e6948b8912c24cc7541c30c9984788a2ec4985b90713e24c630cb3dc1843f04a21c29c8913b2344ac4fa2e1c81682b0af1963189307e29e438879762da8f8a98793dc47d170cb11423c518ea26622c8b8a70bb12c890f426248cf70af4bc9d9a64d91f26e29c58ccb15a27c47c911a644c5b8a993341c2ec575233dc2dc7b8c62c651498ad61221ce46cb08b35d5710b8933244b08f76145bc989131ee41c54d45246af8309263422ecb887145c0c29891716e20c4691f322685a90896645148b9522a64c440c98a7645cc2a5626245c4c54513b47c7ba1edc843c8f0658b234c7b8e70de0843a9227540f43913b2a24ac988f75144988b91a0c222c3f332256b48a903a11415)
(br 134
(k 8 25 0x514a38db20e5ac978c32b248c95895b2a4cc4dc6253157c2f2a28293325b4b08af1260d5b913345c2b2624a791732a164c8971674699b52629d95b14347c21c9d95f332685510d88f245c4d9612245441d0998b24ecd69892e25645497d094d89712f20e4228716741d86328a4ac879776753324e5b40e230ac2196438a89860a75651704cc8bb3a3891e0f2cc8a91331046749192725e5855d0ab93325e3bc8795d674a29220f2685d503ac2830c71151244a7844a2e2da9897123e5f45d13723e3a815)
(k 9 28 0x5b53b2562ec648ceae2a88f713f48ca595b12f4cc575a52d20c95d48795b584a384386354c29c2519d2a436c87947276ac85645655d5458515f14e11651d312ce56c0a87115f4cc565951674ec4ecb30dea289d9861335651715f2a29e846c2d92f20e3dc599372448f8290b309130c7b95a0c22448992f3243248911a1ce3882a55943c564bea8e016a6644c3396f0de30c590e223585133133164bc848aa22a264831a9e266468f7514438aca2e12e28c6d91b10e2ae379330fe20c5688b11451c2a5330de2ea9d8f713f27a51d7132a2dec29531330c62249314527a246a889323e6185b90e27e51c9d8bab222e2cc838b4247c7ba2edc82ea48865aa23a93d28a0e42d82905993728a43c8d8c90b651c33b3a3dc5b8b22bc0c2afade24c4f5171312a40e88d1471542282a0c23dc3a88b1126644c49125e45c8f85575413d244378750ce2c87f08b2bc1492703a66419c5d2d210646850c291844f46195945c2289329c8f1032ae52c4392f26e5842453b1526643c969175236244479ce3dd432f2192b397313b5b489841674ccae227c46d61087614655370e75155108daa2958b091775419654cf74c42da6495d47cad822c2a93f23c819574f40eaa887390e18c488b720e2eadc8ef34a122479691334dc23d5922e56c9e95a0cb1233bc818e70ea4bc6d8338ad16e32ca728620e61b3a14e53c548c315e47db958c4cc4bd4f2620ea308c33065d85383cb06104b593b36a694b087113b4cc4ecc313b17d54461145236d08988ea0a94ec23cb3aa25e4c497d2a64c411e9d90716b4dd8337a10ecc8a2aba2629e91f043a624dcb093b152575a516d2de3ab7245c0ea9895929e5a48b93d2bab881551c3b)))
(br 158
(k 9 25 0x48d650621dc43ca3891abe21d61143123584c8a5616410756565372a98a289f07a14c316a29ce164c39534ec0c44f8c32d24ad031454bc29ea2a621b95155109f25e30c6d8cb1de598b09332a24c4978ef44c6e41887f2068f8a295124e11727ca3af215140c45cf32723bd1f2c2206b382bd1728e4bc9d9c114e53c6da1e1e645c545032cd3710f20e3bc1bc9392318611348cf31615642cd1f13740c584209963228b9025e4989b2073ac266443c97aa644c40d1f29e08a164d93125a49b9022bc9c97914e2484dcb88d09371375a423843ae2b399145ca78af2068b95e40c6da661362d90f15a53c618830b729c3cc93062918918519ce32c9989595f26625c4f96945d4308388316e919171b12c29b88b99626e5682a1463cc818ad196234d9091a2e43c3794f26636d13079a66bc839c39d2b5153108b9a62dc5d8ad2a636cb3091a0e0aa52ca88b320e3f8a72068f82bc3109b34c5186115a36c5991f16e1c4988a74bc7308f8d640c3d85b27624c4f848a6620e6d8e716616f16e9189d8e74ccc491f24e5a498aea11f5d4778de033a1e818731e62665b99621e27689828cc310e3cc5485b48d610c30c33bc4ccf30b61e6a78db20632c3cd1f0c32c22a50f2bc1863387b19620e6d91f29c08ab88f33525a41c44495e15ed081968b95e9c88baf2246b082c85224636d3f1234c42bc33a5e22e30c488810de1844d93f1962cc4ccdb44c40c30c48a1e3cc1bc48a2e0b29985b8c31b68386da5e1aa8a2662e22bc8998d48c0c52f1961ce8f889ac24e479aa222e0b24e5451b22a41d4611452446d89391f41c8b065a0628e6d88f9e649c7796111743c45dc14dc8f043a8a03a9963cc9f4cc6e48b095b728b8989230ee538afa3e0872dc79aa61026189b9260e64b84f8a736d0b)
(br 152
(k 9 24 0xbb28e47c26c8f17130640c93923122998b6899ac2b9849d6d0c2244a387329c1ceb683a94e1e4ad10b22643cd1897af23cd3710326643d5911f22643c8583ca361e623cbcac2186c68753642169f94321e47c91899ab649cbe9590f72fa11f42d594dc39caf89d91e6c87ba5e26ea588d85fd336e4858899b21ce818d31224bc7787393649d530531b92b447c770ce1b24d9271de52cc35746e4b897919d136779371333dc1ce4eca3b3a3b8bcada24456c5c5330a6b98b0b0249c3dd0b0771365392f4344bc1267b83dd0b29c5785396e2e2b583dca736c7788d9b23185baf239c8180b23d94e23c1643b8de5841e49b04f9961482c9022ae5c47112f5e4870630635cc6c93719639c81a6615736c738ef49c54457c54a3623639d3312351c93891a061268588da1e50c979e61571e6a3863206364ae9532464bd131031de55c6c91b1ce24c9190b1433ccc351456cbf94f4ec9798d2b60b67996b0f354424c999768d87388d94e2b5032f227629d1f13b2462360ea538b625ea888f0f75f43cd1f2be2064ec799660bcbc94705429e29e488832be8d90f1031dc5697923e574a39b227647cc310f0d91034eca893346c9f82da8e15a4395f0ef1dc3dd2f13b13f46d1f12f5156f081a5e61caf8f310251c9d9334ac3bcaf88f9ce4acad89d9ee5e49f94722c1843792f021eaf9968d94e22c8187ba761968f96f1868588789190f276ceab2091a9e24c7b8771b224699a1e1334ec4ccada9e2dca594516716e5155127e2764ccf712342d1b2b25e5610751ce1162a4f349d75)
(br 64
(k 5 15 0x4cc8311e16497822a5618c438d4a9e2764d8149661576a4771a145c164911b115238889)
(br 156
(k 8 24 0x4cc36c739131b2595270e747c59823d1f1b61d4af95332c4ecd304483d0aa5c43f8e76142096128a4ccf308691695822c8f25647d2309d8b34cc8f92710e1143a95f43c44c959610ea48c9790721e9b841c895145989b0af0f75cc8f2d22344b83515a1543a889aa62ca6cb62065b3a7b9d10aa5ccb69a915a21a4cdb11a147c47d0709734c23d471c444c6588697125e57cf72461962ed1f5741dc226d0aba47c4108928a674b99a929e50c1a969092154958b308226c468756040715c4a5a1a244c08892862349394f2b2364b489d95911354c20abac8826641c6999639cc69992da5a4dab62364209474dd1708390d34c8f8e709b91f4cca183ca565842348f2466589593b36c2094e083b629995127e48c458b308f2462c95d10744c5b8a792b1664fc6ca1e1b139d2708b0e24fd1f11f15423c7503fa560e2939b50e62769183d0aa0c5610591e4c3)
(k 9 28 0x45ccb164a995928e4bc164e72a24fc5951307749d7921e48c2097325618caf822e9980d2b2d492f1795942e81a9262a291ae215932c35265a8e46c32d1312e3bc164999b642c585511a62c2598111360e4498f20522e214c958b224c1c95e0ca971184a886a0443988f2ca684c38391865641485930245d3b1611360fcb283138a2cc478cb2b27041085d3021042c89209459426e8b879a4649c595336c45b9c134210436c491232164cc95b020de45d790a9aa25e55703dcf324e2e84927617605a3cc5494f1745b83107e1bc215848906184d9764fc579b11662e2998d312b2662bc8393f24e53c9b9eeb2897b320de4cc350b095e248b08937542464ac613321e59d0af084084a917116445c97ab22560a6798ef2260ba378355447102a021584a1897126664585711b92cc698cb2b2594149170798831e49593714649cca90b1866843dc778e71a62bc4b88310e0048b95112b705651076645b4e086132a4bcccb8a0c22c830d5167425e309275e4164212b20e7324491c445c859331364dc979c1126d481506260445)))))))
(br 162
(br 70
(br 140
(k 8 22 0x6849e84592703148c0c52919933c9fb5221eab887a620e74a52b1692f27b91e4fc4390722e58c458f72562fa9b92920646c2e43151c184bb020d331ee4f4e092b714989892521b4388bb0c2dc9510790a736c36d2b13121e658539ee0ce778b312e2563b83cac62ec59014af23124a43c93f6a4184591994acab90328eea823d5113332d3b2c21b646c0fd470ee19e8989d96655c39cbb15753c54cf72b22769187396e0c63dc9308d8c24ac7b9232b22e43b830b3a7782e87311e1dc7b8b90c224c310e745cc9)
(br 158
(k 8 26 0x5c50f1ce2dc5d8978b234c362b3a2e0d49c8ab1264ecbd8878e63724e4e09471269485385906a5ec5ca5617229c9c97950c50c57a267540628b91332c58469a460e645c6588bace4a4d91b91b634cab93b0de0c46c8cf1de14e6589ca6e2ba9489490f2661646c9515e45c4659292ae5849d95159c22c2b93f49c6b0a316e14c8b879a0632cb30a71b945c4c86f0c21b62c82c8720ce89853aae2e232d3f2a24788584e4993128988b25253c939612a248d31)
(k 9 28 0x8b92f089b52958490ce364479231ee25622cd49590d345c919472b61a6d08cf2c221e738e20a711e28c24a6e2c8598388e622647895a5e1bd4f1372269380cf55c818d92e22bc97841136798cb05939d1b18151c42da910b49c9c84d95709b96e33c7724e1e6264f70721069996144c27eb587f2de52c5f53329e6a49390321648cb0a561b639c678cb1a62b66a455c992d648c858e711b5f4999e625ea39a10e726cb08164f722658497a562ba4bd396741e69992b0c22cc2b6999ee42c2bd0315b39c26c9599662451c4cd715843dc2f15d5e44cc6f0739ee104b59230e715e1798904f1a6a3a9e21610b32c7b89946c8188f29c0f70bc772062a4338e733d0f4c416632d0b2c255c9c869a4656ca88d927640c8988d99e49c43c3122ea18498ab0a21249392309b23ca19612ec14e2a51b10614e4dcaf05a25c6783c9a61e6b08a316626634c9b0a7124d494727223647847a2e1ce408249724ecef0879870e2c291314745d0705916687a6223c590a659c4c55d0eece85f5a91744c46f07d24c3cc738f712c102988ab0fa2a4188b3104164830b31a6858308f31314ad1b10f5a439d5104ad1b34ac0865a16b887991750c352879572a262491865a36b1828c9186999652d3119e5448ba8e2566a50705914623cbb10f11b2bc9391715642c41d630a3a36738839762627982c95b12c39d43126bc8699232362a29890b13124c6052b2864ecb917d3029ca521e633c23c879371ce48c7114e49cc9)))
(br 62
(br 134
(k 9 31 0x22c2785b0ce0a41c84dada10b1cc20c8f1b115e56423d5121e19cab8e7272c28418de188109966240c8579992760a41c87110224c798e700a464584210b2324989c9312d282c9b20e620c238590ce4c8b68fe19e32e32e33c47ac2704178a7352dc91b1853bc5844d1b945c4ed891615644c8c48521926c9510a71648c85adb94c47908325651c208810e24c48c8051710845c55931211ce4818aa26641e6189892f232c73ada1b22c8a886320e56c858cf33232c1d9a62264ac69a725181e5711e6264e487121e062108b92f21710ee9988799e29c7395b6c4615a11ee1723dcab9d10821c4e4821382684d30b20998f2dc9921475c47b9a1664276b0a720628c9311a1544685597343cc772464bc6590727e4dc9391723629c1e52b0af7445cc3134236c6655d51c8c9c11396c43cc2623c9791e62ce50da52a6b89c90326848c9394cc6c55b1311995e4f71472f2ac89c9715b44ac1e4cb2ae3249f9a119e858b89332464dc9384d8b8a8e989c112f4ac52d39127564c4881365c505b84ac715c4d917139c108290b2724d0883abe43c0a84117220ed486c8e71e69789789d90f3524bcd094b2b61051b2a621e9583cabe18842d2b6e44ad270d90622e447a2e2c2365892b24dc1ce56464b628c8adb32332bcb2a020a665850f2722f29b8592562566c89ca622564dc98a16564584ac8591724c473a461e6a881e992c0836260cb98c3ada34c2c95146c5ca7653c43cd08d92765fc55a4e2e2d4893a2e22e9b89bab22c24fc4fd270b22e42e5512b21b2e08d319943d230a714720eb09c92b62e4e09b13024dc6993314f5447b90f4ad65)
(k 9 29 0x9184cd2b0ab41c698879ce20e2c891adab2889aba53c21eceb8a2766789b8cf095acacea2e0a723cef16d4bc4ad4d08da1e164c7a0e6c4d195f30e10f28ed4a9e52c7bb021662e887b2a256a6887aba382b488dae215b28e21eb39872da164b4a0e24ca5af220e5e487ac6041d9d7052b54443d3905b54f18623ca59de7989593b1b21fc4792f16632c678f31dea189c94f1234ac51d692be52c6750f0cb1bc9fa2e94841cc329a3cc0ba79a261a66783cd813428b8479de1134cc5395d29e45c95838b429787b956c2830c79a7219e388c29de50c598b0aae3646d8e727e45c8d881172704bca4e40c36c674f742c2263c84d3920949490b3521866c86caf25444ad810a39335c4a916b4e48794f02cc998d92b65c4f326e32d1b0c49e6939390b9a4e34c658f70cb5743dd232664bd131471813cc8197108333c5ca1630e6052b0f311b52cef0cb11b4ac7b8370ee4bc5496f26e49ca793928e738548790826949181d84a4e71a62b8b728e33c51ae225ece8918109361790b07729e398b892f4e440846c57952c08b90e73024bcce90b4ad0f71426eb58ccaba30c998a71de2722e22e5c543c8d88d9b2236d488798153c818bc8a74bc21e58cb894f46d6110f1b2216dca5626e22c6d9471371e49490315223c558b92de738b686cb3293a9a9885b8d31b630c1b64989d9de55d0f1561cc4ed2305b33264843d3b13b3bccf0771b693864a2e41c2624793b32a2cc699592662e49b8998e62ac33cc90db48c48d6314745c95a0612606d2b248c3f9262583f90657c9488722e2ac338cf1b6164649ee2661e4ca95d30a584a39a12b222c28c2dd3314e41828d2919c5accf09da8e478958b204d51d690a919e64833d1b11e7b8819991ee33cb904b11e564ab39d19))
(br 54
(k 9 25 0x3885490b072064439992a230c39c610710831cc5d07115c14d812529884d9331bc8b8118738e20b40297921e19c088731164c85484704619c6587f15632418877116538388920ee1242b84709b12632c458ef22e44c839372320c49e995272584351923c8388738089961ce239034c49d8c922e408578b719e2ac298ef05b9324d86f2562ec25d331922b2418a706a22cb902dc8b1524191710e10653853ace14e4b84088b2e40ce539321e65e48796126221e239190e64e4658ef0fe2ec648351dc3bc4990f0e710e22c6720604d204c30a75e4116338f31de28cb99a62166783c8810fe278739764d8d617622e46c879864cc30cef1ee1866d83909334c3bd570f333c204988d32e419ca90de10651828c6f40c19e8191612e21e2e4e719e4c86d8790922645c94e2661ee4d8c31161241a9390d629c55996a184d85782597612e678739923bc21c4f1a60e47109b20425c5b04da8e36c990b90792bcb7098916132a8aae0b7264558bb1b634cbf8351164985e49fa2e126459960e21ce32cab21e3bc188db19e324418811841024d8de276594246a893322642c838cb19e3bc4c8a893919e25c9b1c41c84d9a60d4c30cf1de32c264619ce1866989306a51815c792326c4a88188931dc308a30e64e4248210221fc1e88b19220c1a94e2a22bcac9064e42d8350c324c6583ca2e1d8418221bc0c8390c919e30838902054188570922e45389917419e4593106124c739176050d)
(br 100
(k 7 21 0x20c23c23caf25c4d8a330a45a721ac1e9511c41a8590316a445d791723368c822c28c8f16655c711b23081056116c53849c2c9334346194322e21a33c8b96d1b25f4859a9186389a109b1b2c28312a23c8585391b254903)
(br 46
(br 93
(k 6 22 0x2a230c8b85914612e41c999631a64ac418cf22c3087f0831cc55d650772e4bc9590ef29ea888109723c1bc210b211e658564a392e578544ccae643ca58cb0f426d230833650d095a36518e23522e529)
(k 9 27 0x936e4598b5a1a464108a903e3641780d88687303e24c1188f0ae564279060fc06e4cc2b8972de595a936234ca89592d27989d88f19e464619a9216c282f0772323389a12425c47847936232a3847a1e084178521bc55c20c3b92e18c8c8b31641064d8c307a0dc20c7311b0d4338a90b207a19c4d82f0b21bc8f53c1cc1e6399a613618618c498e65784f15212c2bc571461063083b8a315248c739962cc0bc3ccc320e14730d3923c1e653c8f14612e598cb16444c39859a36678868612e42e46783f1bc20c4d84b2be33c5188f4641ce32c27a6655c5786f1e634c26ccf216878e21260e243ca391e13923c59ae21042a5793820f2594b69c12f22a48c936704dc9392bec29a50626641a9270c2594148412d226eb69a92f22a4f30922e4c092945c19e6196b0832c21dd6316151c57d4f16129e1dc308b929a694be9693321c4f31a52da5f4cc9813424ccc29696a4548658779161367386719e3523b8b798619e81879a1e0f36a41e81f0ce3dc7795734a684a896131257ca682f19e1dcb68c29884ad293628b9021b621e4782dafe58c0dd470af4ac1183b9360ce4986108f49c14c7f0590d45648b0014cf1cc6189307e46c2bc8f0ae07e2c8630924194e1861ce3985708240c5c8af06702da9e798a79b61862988310743c8191e4a420cd303891e2e430d1324c20c679461b64ac278239a620c21eb8a7627661846d7916d41c8b90f2a27390326c1ce41cc32260af44cdb1734ac20ca320609a858399a61465cb0a1361a63b8339160f43c87f1b207619c87873aae34cd889311e4196e14746cc284fd2343453cf72ce106a193724e45c216869712522166993907f45c3ca560d34ad031310fe25c618a90f223c8387ba1a33d0f29c20e33caf9061fc4782b88f15146c898f719e19eab83f9a610681847972a38d0a7627623db11a903d39c7b8db07901462d692761650f46499))
(br 178
(k 8 29 0x34286a4e14739c939a11de958b9b32102c48a9089a4e9c97d13d5a45855f12740c5a5370715645e49989eaa6624b493907329c4ed370592041e453ab28784dd0d24e28e9593f2b257cb48a90f31ac9d89b1562a44583789e704ab9a10ef4ac5d8e20de698991723622c8c38c2342a383796e4fd3d1b11372869cb3a10f5a48145c5c408b23d71176266b08e20ded083931234c538291321042645913701c53d20e8b90f1de47a721ee40cb308f16655837972332266b09022e21764599931234c9f95913286a461662764cd7124e4dcbc887a5628e2c8389a62e2cc9a112b2051b0816045842ac498970ee2e4478b313230c538b720ece9893026641c5710f2205510d48810d6264479231664edb128624c2083cae21325c8a93023bd29)
(br 190
(k 9 30 0x11b2dc918c31965bc3593920639d2b0b720439d4319e3bd0b19611c5993935230cab8710f734c818e719e3bc35885a86b18b926e49c4786d92b19e32c7b9371de4e54704188f4c44cc9307230c40877896604a78d919655d13029c258f249c2b8210610ae32c818290420e42f06f20428a620444e4178810e63883c8d319657c679813062bc399860ee26cef0710c220899a260931e415c9908132ca98714ac1c4b943c0ce94a0e10639c87843a561321de13220e479ced49532be56432c4590e266818a399e3c8818a208f51c71147206d08738710841c55115155d1912b10b2524ac1324194f09326c59a3619660d0f3120e446c999a613243cc34c49c84ad3144cf311928e4bc59989052104e883794733248cad989286d09c12b2544308b92162058507104f1311c4c18a707234c28a9e32c55cf70e65457908115620c4e48f12318459829172704bc8192ec25c5a43c91e0ee538388992262ecc080d16f0a21bc399592bc570f3064264611132e439c478b62cc858539b214e8188d90f20642c898bb1e618c129071064accb13120459)
(br 184
(k 9 28 0x1ee126999571c4b7838af20e45b83648593b43459342564bc8e27b89914e23c679670ee46ca394f17925629cc09234cc089a90a71650d12f2f28389792915e40cc09720e2209390d4895a8e1de34c73a524983ca262669c873aa614e978cf067077264959333dc0671cc7919e8584cc698ef1962ac5c8af116498e761c21e658e726640d430e3891932339b209b22c3c86f14b30c998a2186c083c939312144538b207919c2c8571961bc6198b26660448caf5bd312d2e280e242c87854d1b31644cd097f11e5bc9786f08f51c7917f1364ac39841aa62ac5ca46989b122e41dc575413910f0774a4791721841bd2f1991444e430a466042c81ee4c9264ccd090b2463ccc08cf1b28da6245c839692b2e2b9a1232522ac598cb22645c4c4d92165a43cc4d87133c83b8a54845c59883714798d317624cb98a919625632c578bb29687865a265e41ce09e79b8a1dc9984da562a4898b31b233c698959961bc7111721e9d865a1615e4ec918d31ce29c658698cb41cab023d2316629ca3b8a4cc59d3119e28e43d2f0cb42c2ad1308f2ec208478b281827639c679731c40d15e064189729e85ad2b10d42ca79992aeb084983781c52b24cbca1a27a5c8069562665481c46f13cac88baae25e4786993229c164958992dd85)
(k 9 26 0x15e66d8715ec1889ac6106c29892464fc087584204ac89e2bc478976550d04b12633c338390de8c8654711275855709ea2e4bc9190d664232d89a629c06710631ed7ab20d6b182b9669e90d159584791950723cc43c9716427ab493225e10f5acd89612b2364868e21457915f0bb2061e5195440f2878411724bc5d8f30145a4879192e6674cc9a92164fca78b321a1ce3bc8c8b30ee36c5b94f14e1e420487584979234ac1336542119e1dc4b88f352c088c88cb3a5fc53d993520db11959c4981db162e5b1083204e88b3216ae8c0a56382a8830af22f254a5209925e4649997329e4dc9581c5a10f2358ac902d48bc92f59c2886857929e4dccf0b4979184051e62f29485951c5e4549a121e34c658f712e1cc958458ef12e0c25b8f728e2a58115e33e3c84a57958c2564ca46102bb833a5e302a9824eb5923574c0b3214415248da925e66471047af20e4278d325632c578970de1cccc80a2ba264594c454c938e73522626a50f26e5a45396b047abaa394f0712d24dcb98a74bc5a5592561a133232d3d6c4565073122d22c92902560539)))))))))
(br 58
(br 186
(br 140
(k 9 25 0x2f21032ccc7957584a8ab25a49e897b6a21e8f9990b322e9185d9231c448c778e715e2a2b090e2662a29d90f3324f4979171222ccc91272a256440c8b8832be3bcabae243ca5aba1920baac89913b36d4d2e258c879c14f41cda119e52c3253b2ae4fc7b93306b0db31e5e45c5591596848f0772cc4cd7f13b50c23d1f0e758c2d2d213b23c23db922e55c9f9693825ad4d14b28608f39d231a64ec7b9696441335659b1a648cbb86f13215cb7873ada144bfaa205991e25c73a66b08648f72466842cd0f49d530312a295839c9d91f2b45c4b08cb2fe4f89d9032ec4ed0f29a98807739c4b5acb086725e4c4ae8a72de286ac9231b62646986d8cb1a64ac9894b0af48cf704f54d25e73b321a68b8064ad0ee32c598d306f27c7380c4a71966d89ead21163088fac624695a0620615e7b8c312264956097ae256c8fa9e362bc853c83aa24fc5ad2f16b5bca198711f5e4939636d46c495b52624286d8b3227621ec78cf15a5fcc681699256c698a6a5648cb79712dac8850d3b68453cbc94358443c7396d27eae8b586f3dc1cc4ec778de176918b88ba246b08919ee29e30c9fb325353118b26261c6192b2ce5e45bd4f16612733d431433dc39d990a8a622bc879966d848c3b091a62b0828b6250c3b9531515ac8f92f4cd1b15105d8cba3629eb8aa22a2988a882a58cada763dc56ca18b31a647c67a5e0bb565270c345c5c4c900767790f19e46c564db6c43bd713225853b27e264311514ac1ee989171922e258c8b8c9674e70544bb39c4ad1f15129c938d322e9182a28d92f24e41d3b2c23dc188c92ba48ca991f13b6c4a191715e998af9892baea86ed3b6e50d)
(k 9 30 0x2da4ec316a195620ecd84921e246cc96912b21e5e4b293b5845aca1a4e0de3380d69184723e3cc739563bcbb90f15c2acc910710f20e62c798991562bd232665e4a6893a5e2f28f91e2e254c3c9b13422a6189a709247ccc9271535e517023caea465dd613a2714ca89929a624bc92f2565acb1891a3e45c23c34d171ce3bc6592b20eb8ade1862ac2c8512a643ca696b26658cb490b1665e4a192736c43c48d3b22e5a48fa8e2dac19ce918cb0eeb099131655c2c2c59571de2cd3b13b47c48861b32206c494d2d20ce85843d9b54c54c9f87f2c649c4f84bade2cc2c8ef4ac62cb7ad616143c5451f08b40c85a864bc8b9029e84ed3d099a76b085c53d54c5c4b090f2a2bb96f1b25e44f51f2daaa8324c785d1b65c4a393b0e2a9847c20e919335bcc78c94f49791e20441d5124e4acb496153cc091b2b229e12226c3b8ad0178ad23c3b8af19e3dd5d43c30c5329a24e32d0b10f1ce5389191621e4c887a5e36448cab00a50f3a2714939024bca6a565ac2c24ac439892e24ec65a8e364a895d0a38e71764d9570ef54426cb1a9e1ce9585d90f24e3bd4348c4ccf7057a7643cf30a38525447bab242c564cf0f728661c9d8d91de3cc5d85da4642d2f4344f4b08cf2a2604a68d92d63cc398ab10f10f3bcdb21632d791031031ce4bc85887986b7a3e0c357ca1833d5d11f30ca79025e4b88a19030ee66cb89b656c32c8191f42c57c1654d29c4cca190b03b71ce297924e26846853b364ec7794f10626d6b10f2d619c7b837a16684d90f71de26687887b0e57c619272d653cc4a462863dca7891a664fc8f8d0aa22e663d4d0cb1b62f82bda15545c49195a19e858478cf15e3bc7b9b24ad6f08f9891341dc2a2cbad648c5689b2f25389f8c2364a794d1021452f46d31))
(br 140
(k 0 0 0x0)
(br 141
(k 9 30 0x3368f8598734bcad877a9e4cc879370a71de26c598c3156918579ee14e53c9f8cf26e2cc8f8c330e2ac8992f21e3dd6f02e99e858879961bb29625c518771ce2ec479de47c95a520674c4266989534ec9793f26e44da50c3116338518fa48c4d8b99221deab9991334ac3dd2f21ed09891634a49f9370ef22617c3b92b1061ce4d90f11241cd28f712e34d6b1372964ac699572ee5b48391327e5449392f276b783e9652c2574b6a9e6c4810ef29e42c7391f30659c698f7226224839272964dcd293f27640d4d21a047d2921e186408cf1ceb5903312674ae9512be4dcb89555959512920e8b862d2923e1c49193712311e4dc8f87122699b1e54c798832bea784ad574cc3c8a7aa248c338c32162b40faa794b5942a29992f2d63bcbb93f26e41ce70e761c938959295b439db10a8a6644c9789b98f0e25b54f29a5bc4498720e9d90d09183c9514ec878a79714bc55d6f0ef39c2ac299962e285aaa224a690d5740ee32c89a623bc958af30e53c61907106224510c096f2161dc24aaa2aaa68989562668992f0fa2248396b30e6c5a502cc83a524acb18cf13b49c4a55d12934c9f9510e244c9b955595952066d819e6c8a692739c998712aab287399661cae91f2066854309498f2e65dc6c8cf13341c8f95559414f4a5652e612ccab8a06653f4a5652ba654b79b16d4d296322652c4a52726e4bcd09515e4a38c9)
(br 202
(k 8 25 0x27618f5854d22e58cc09690838de52c9587b8971de408659662645187b12b0fe11c378ef16b12ca990f63c2bc839860de19621e9d8f72da2bd6b34c4ecf34a421e8699d57440d7108129a5c555023d0f2e207d4ccf720e49d0d2e65349e93f2d23b8a309b30c4796b1630ce578a78fe0fa9987390610665833a4e87a52574aaaca14481852d0d19640c9ea866d8b8a5e1534f455a1625236c9daa21652ae6d94d0fa6845c51723e0ab20653d3d1ee43c8b91f2f2b58a6a4e2a29b9812d28988789e8d3554ab855487a7a22ea99071ee40883a4e08143d6115304d55443d2712cb8847c314bc21e3bd3d1e63dc6990b25e9b849d0f36cb499d1b2604a8ab232229a1853d47c6d8f721662555226754c69c92ba664a893716f4ac27a9590f2864dcc69a52a219c3e95d29e565613620db4acb68ef2b253d7103ca9a1f4a18e71ee53c8f9912ba4dcd895349cc08d92d240cc9)
(br 178
(br 134
(k 8 22 0x1dc1dd3b07747c32c73a46082e483baba0ef0c2918971860af3bd331eebf89b891a66a98af48c5591f1ce32ce099121e29ea59612d6c78b593b5b43cd990a5ad621c73829dc148c9baa20af13e2ad233922c6c787998f2fe5ad5126e5e45ad994fc4ec4c8a71862768786f0599e634c619330613bd236cc0b6778e72ba52cb398f13b0f321e3b94b53c4196d15b41c1eeb196d20ea99790f71963bc8385b15e5bc7397f4dcdb17324629caf9371a645cab9333926645cc9195f3222253b50c29c5d8539ce41c296879b663c43d332863bca303fac632c478af1a65dc598ef296116798b58a22c69f8b593f19634c33ada256a184b9762ba438998a72ba3bc5db1e2c6bc89994b30c4b15d2864dcbc9332d62cc558f70670fa27c9b94336d27)
(br 148
(k 8 21 0x29e2f21e6698af27e8b93d53cb685da0e14629ccb5ac43ce70d31bc4ac8390e5c4266739562b69d83798630c69a9e6ecb688b99650c4f4a193b0bb54499a0e2664fc8bb4a3dc22ea793b3cc19683a6e21e5186996607f2b64f51f136224358c0b16544b8ac61462767b95618641c658ef0b228c559b291863caf1ce1dc4093b07f3ccbc8bb15622e50c30d07156b59371ee47d270c326653c48d6327e3bc938f715634c1962cc2cc9b10728c4c9c126663c6456348cc0a1e2d209730d0f5ac28637af224626e998c329a34cbc96b585b308799630cbc8b324e50c266918c32ba7387389da1e778879a62d6798960fa23c658a787f15e60432d8b24e19c9c859a766744ed331874dc5849390727a53c5d8b3196ada1e50cdb)
(k 9 23 0x23e4ec8f08256ca997111f5545654312358c45c6746751f2d636d594dc41c48d174ac1ab41c9ba46b084c832c6d8cf1c4a695605ac08491335845748baa61a6618388770fa6642987935224456837a2e47c8f0765510b45912b0c348cae91f122da851d3322e6d48f89bad644a261a62acd888983796f28e8b9591b63b84b2a25c420e9197f58447c899461463989b99eb681de9992b22651c9f8b3116b084ad6155ca18b09b229c738992ba47c8ba4e19e25c7381249193b5842994f22e5743091f12240857af24e447cb682de918ef1b641d59296d8879b2218440c51d27584664b69275e40a42b2b09861bca191f16119c4c8610af5e50f10f4fc8f0e721e5b423d2714e58ca7887b32264aeab623e61d69055d27246b087b2a634c9d8a99a147d130af10723c5d8838579e64589714e2cc102324b7a0e584cf08139c48cdb08f30e50c9f893ac25e4670d8a06b1889857ab24ecb497934cab16f20e5ec779332261bc339611224fc8f2ee34c29e47ada20e5596348cb486d8ef12341c3b8b321e59d395c439c44d071553bc8797116629c99855a2e20e44d691711645b493a3e958ae939266584939071275e440c798d313251c564db43c959134dd3d)))
(k 9 27 0x1232f220edcaa6744e095b3422e2ac83fac227643d872622467b8d313155c5648bac609747d0b10b2e25845788fa6212c738db11f4ecab08faba43cab8f71de1b63bc8596b30c838aea8e23ea194f22e2a6bc8a388f956998d344c2de6647b8d31074fc17d1f27658ca795344ca19591b245d4d2d226233c8b90728629c54d0f2463bc7b898a3e2d2a68a793139c6c90b4bc11f43c2b49da2614e658ef4c41595ac8593f4c58915d48ca788920e19e364658ef21e53cc3ac239cb497922e9b8658919ce1a6678f32b62ec599432d63647b879a3e53c878ef0698f712e41c3e8cf266324265812c2558a6a3e1751312325e39c178cb1b260487891a3e2da1f48715353447cc923c5ac9192f23e19639d6f2b253d3115924610f4c56b0e732448d5d1134bd371130992bc2bd0f1964eca18a72b26da721311ee22c3396d2862a6779231a68987b8ef2b29b8d2a0e2d62e63e8c311241d1f16139cb489ea9e10f1f52f22e364810b79372668389ba621b64cc33c9796f4c44bc9ba722667b86992f48c48d070293bc32c32d6f26e4ccbc94723d1303e8cda6651c2b47793d25e9893744c73b16332a186593b29eb8aa226610b22e9195615664891ada0fa2e864a9e2469b89e8ab36c1b6899431de43c9191f22e14947011c670a444d9b2a650ccc91f32245c8113b5c42ac878c31de364578e725e2648f95314e98a561134bc99865ab25844bd2b06f264584db16b644a88a880fa3bb22624678790de5cc6848920e8f88f8994bca784bc7d4cc1f561197312685810b5b22585430c35646da760fa2241ce3e8188de19eae8872a6089574c9089604225596846582e8991646847145d0d))))))
(br 46
(k 8 29 0x185b921e2e2c082e50f1fc4ad372860ae03fa62a6885ae218c6793b12622497a668982792b0f71e639d4f47c32e4acb996b2be684612a24bc9d95956c57c5d83d25619c616045789713e4e4cc819092224368710f25a42e55107d4bcac840ad6c3851c5c54f31e32cb595743c7394326e5448f8c0a1622489a4615146ca988d9332d60ce4087f1843cc7911b29e4788993e4e4448a3951236564738cf27656ca790b4dc8b13341c47cc309f26647d1708f2c218979)
(k 9 32 0x67a3e1b93028d8e731e36ccc88dade23e4dc24cbd85105c9264586713632c5d56f0b8b72a784d9b28d91a0b59268d9991c42054713e2b53114f65434c46c08e9897b4cca89de33c4cd0b09ba7a2b4448392de5b46796947c4ccf72a6266a7a265641768d92b0b8a6689a5e0cb1374f51311e1e64dd1b1ce47cac88948c54c99a7214d0ae468d319e3bc559990ae91f13648ccc9613cc958ef1ce988a7824d5d2562bea79513cc2c8cb1b626e91846b128d855d6b51c2acc911f07791f4ad4d2721e6a8877a8e226b88959ce4bc9195919299844d312c25a46c98127cca8fa1164ac1392ad3324650ca996f44c8f8918fa46d071725ecb08af13e25c248793223641fc9b94753c6da6231eba8311121b54c4cca725a454c4dc61d1b11254c899695345c93b2ba4f48d0b96845bca9ab205c88f22646d312b663d4d13151ca995d2b25a4449a10a442cdc92b2a64f4b09a119e0a895b2a01854d46c368712be51c89a62654a99595c44c4ad93b07d5c48d8d92d6918cc9392765d4c29d13125a4ac9c13424f4caa5e2c216a1e08d44c3687129a5642b55313343c42d6112f4dd7908faa623c9d9472b227ab795b1135c447dc50811b45695111f2ac3e90b24646c44d8130c0ab0f71561129bb023e84905a2b43c84782ad2b24633c9e9892b2c893754c97a721b4308711727041562e4612b2665711335e4148b999125632c9d94b0e229eae95731a1244491f26eca816959684644812368b89787b93348caf88591309324699885ade1c49596b0b7a6639ccf0999b277814d1b1ce51c4595e26632c5692328e42d1f25e0611263654d28e2b491a1e23e3dc36c8b31e2e2b98cc99e4bc1ec9192f364778af1cea7887ab2988459122466190732a5e57d)))))))))
(br 152
(br 108
(br 98
(br 40
(k 9 41 0x156428cb0c223643ca191328e40c1687f08a0da5489f08530c9b03996e358550ae88a30c7908519411b43c991f41ae1e50b04d96e87877a263368d8428ca1f4f30c307d26ca187320627cbf07a07709a8d94721e4349482515706e1cc4d90a2ae6393242c1a96e13c1e8550ca50c368a914d1f451c9f0ab40c46c8709f32c30c1391b06a0f42a8652fc83046c658d70924343f84526c611861ec2141a8f31525585593e21e9e8638d616e5f83d05a1543282a0fa17f2dc4f93219410a5048d98d26c6187d2561e4a396d2ea434168a904e308bf07ad6840c990a61ac3d8cb06a0f4268651521b447c2dd0f0fe21c40cd7216156798848651dc2a8ef5f43e83d8f209b2dc739864f427cbf12c47d5907217e2ac549b52a2514aa9751962144f843c6118e40c31d4f0d61525f84c8f23bd7d1861f5230ab1e63884249b2365d816e7996b2b21cc3787f17e40c4f9361e4638bb1963bc4182d08a5984f95e15612cab84f2820e4378ea1e65f436809e3c8852dc379362cc6589f15e2ec1dcab06a2fc1153d0ca1322cc264ab2121e43e8af17e388638ea30c9308784987785f25e0287f2565c4f321242c4a49f1ee2166b81d97e5141e9132064c87119616e30c738750f21c50d0b718632c5f85a1945d8b315e2e87783b8ef46c1750b21a35caa87107a40c264a91662ec2a4ab07d31c2a81dc3cc991868d90d22627e4d863a16428638ea2821d4848c30fa328af0899ae3bc8689f0991746190b0e6154328752fc2ad3d08532ca3)
(br 48
(k 9 31 0xab0d722c39af63dcab11e5b84198e0cea38a3a8628612c5b26421455ade0ced6855843c85a9a40c798d734214651c899035f4075ad2641ccc311c26420cab0732de5b8419464acd6a4614e28c5f4ab1bc4aca79760ab1343b8a729a168268c31c41a82287a0ce2a8478a3194132584479030e639c48c9b25655891a8651c2acc30ca53c750a707610422c4d8ea3685bcab0672dcb30ab13635c388350f6236228ef1460f43281149e8ef07a4c86d0ca4ac54ce72360e43d90d714598cb35a54839c799320be1ae379132aca288f0ab0e4a68379961ae2aca31de11e5d835d0b21c39d1b0c30c326455a462cc950f72460ea2548592b44c9794714e2dc518b30993bca691b0b78ea3d8bb10b43c2647782d06a0f4378550ca23c6b0c71568183a90e06712cc30ab10e3bc878bb29a29c339470f62dc390a91562468d91f0d62dce72fc0ec899031860d42a83d1e61cc8686511e32cd6875166254258a38b72fc21c391e42dc3a8fa1ce51c9b88f17e48c9784b16e13277877a2642c7b8859ae1522140992dd1b19c9b85ba9e1bcb09433cc2a45b8e714e438cb0b714e5d8438da18635c710b71f42dcb30ea1ec5d113256054a26a994125635885a5e53c44d3b10e11e778c314e39c8188990b18653d1f0f70dc44d4307ba2640d2306511e4ed4712f06e29c2a51f29e48cc715f0b73cc7790b2464eca1a362ea1eea3a1203742c9184da264bc68d1f2120ce9d97626e53c43884ac22da8d84c8d64cc5388d9862ec3fa1e21e3424eca491b2eab98872ee5ac9b95f11b58491873a822f249d4710f226b884bcaeaea5248f91b27e634dcb520fe2264c8872365c4918bb2bebe8738ab1862125d85d90e23d9717523ea78558f70fe54d2b1b124649c30d0f23e9e850c899ae2dc538c31ce3bd455bca5)
(br 62
(k 8 31 0x479553bc9393712e20c379731364e4959ad2164a479873264088a716e1e454843c738e22a4859292aa23c639b511b16e28c8f90b1ee09346cc32654d0451521244a8cb09939c6188f2c2194948790241148708584115230c9388f534b08650541e6a68b71861d4390548f72524c8e706330c2a4f32aa1d41caba152132859612124f8b8a8a0b746c06220cb71cc5485b8f214e2a48f0e21522b8651741862086185d39c598150c63cc6388710627c85)
(br 84
(k 8 29 0x7142ace70ee51c8788f031294ab11b39c8692321643c778b317e282638ca116048388f607a9487392a0ab26655cd729e3bc8d88d9ce43c0dcaf09332c4d8d292a504f30532ac878b31de1ac3f8970b31ec5c56d08b044a08c71940c42907a634a682a08b294a082f0ee25c3f82914108a2087b29a1681908b21c5387b92b35a5341264fc9d87f10e49c8f90f11e6b8ba4f431d0307a3bc5383887790335c859461567389b0ab3cc5293209c94a3289514e24812aaa156106246559322cc6589b28229c4d0819261bc168a705221c6d06d0ce2fc598a314a5342480109a0444788714e1c89f)
(br 46
(k 7 30 0x126398a70521461ccad98612c44cef1ee1167981e9ae1bc3f81907f1245283f8ae2083b84b14a3c84591e06e186b78a313c23c9f07990d1dc6b8430ae23c7b85b0d61144584f14527c818bf14e4193209e0632dc818a72645d8af24e27c518970f61fc1104500424c650af116598870a509a24ca687706b94d28c61882194658011762cc578491d428c458c3214194228530e40ca458421b42fc71)
(br 24
(k 8 38 0x2fca18a325e4c820cc729e818c321e3bc294e709a106538b31762bc50c518ab26c50cf30bf09429d6f1960c64594d2fa46c398e728e31c618470a617c9907515646c818e7186178431060540e83d04a1ac658bb1662bc538350ab134670558bf2164dca094f0994a4879ae21e5391b0c732c294539de0ce5994d1860f2798bb15e0e214a3c8ef21e35c264c708b2fc578bb39c0ea574539320842364ac8994a53c919331960842bafe1c48681d02a53412b5a14e32c618b30d65549c88317e2bc258bb1565b45194102abe9260d7264114672263dc778cb16622caa8499e62fc0e8352dc29c5291e14e35c818e72660ec7987227c1863cc859032f22940a86f03a0949902dc991e4539060b43889f1962cc558391762bc490178ce5bc248751942a86d)
(k 9 33 0x4d9e63dc818e70772dc359564aca793d075534074790f33bc35d430e71165f999714a384d256034a78bf0f60949c94127a544c088a0b73ccc30d7254990931865983395e2ec2142fd0303b3bc858f30ee4f44d86f28e30cbe8b728c2bc550ca1b4132216574ab29ae28c321e23c46caf35a2722665ac819563cc578cb16617e2bcc30aa22c750bf1ae3bc7b87213212a618831661342a96d2c21ec32afa186186578d72ba3c86b847c798cb11e458ea43c618ef27a42818e4595615e6197611e1265786390aa78114952b221ab590f27a1bc5f94f2061ec4349923e7383dc0a6544ba94344c858bf35c2157d23648cab1de848e205f075254ab0d60a8229c509b214518b3196132618ab35a1861c93907a2ec3694e1ce12a79830c951ce558619462643c90e27c684a28148cb5b42dab59452649c8d0ac253c9984511315f13232c9d943186878328993cc8f8bb272ae8250aa2ba9e850c338051262647908b1c5264a995f2362ac1d8f328e254a796111421e2294f2ea5448d8ab28ab78151764e412afa504a504502ac378e70d63cc27aaa53499099124108cb0e626c5d94111e30c4588713e0e4ac8ea1b42d04504c84994d0965593718e6d4868e208429883714154a78b3106554b0afa26c478490120d41684d14e6b43c8150da0e2424578a70e432822c4a8bf94e3c8b308a504a516e27c11)))))))
(br 154
(br 97
(k 8 29 0x23e46d030e251c2450f2262ac858819961567984197e46cad8bb10e23659a060ee478cb1e653ca389712344c738af1031768785f88f23643c730af1242c8ea09f5d4578f322642c5b9552ba2cca98f221e3cd7d0a317e29c252c21e69482ac4587340c798af07992b0ab1d51b39c3cd3f28e216a78208a397e65821d1b14e39c9e88f0c22165f9031765650f13e04b33c379531ce48c2ac8594325623e8d8ba9ce44c4fd0f0e4185452449506d0ea20cc70b707339c4a50b2062444f88f28624cac891aa6216a2857a261ce2bcab019d0f0e6818bb13e6394a05184a9763a95939c1c8af14e2cc22c5d16e32c85833c5792a898c713227d0d)
(br 83
(k 7 21 0x2449d83997640c39d2b15a1ceafa3627c598cb0919225588f0739222550d11b1224ca5e39c5694323e20caf9231964eca795d2b24fc4f9ee0ad1de4fc6588d46d2909192b3dd2708d89f1321147915251c5d95508f9471063dc31234c70ab02e9226f459a3651c8699e35d032761cc4b87f15e57c128871ae2cc208a192b1ae4ec8d94a0824a8a9122236778579ce095114cf08196b2aa574a79363bc578d7256174489232641ce8d8a52ed0f)
(br 69
(k 8 28 0x5cca593f26e684aa9592ea51c5597942c19e2fd6b1032651f11e504918cb18e176738919de2d63cc4d8a09ce3bc8597e2dc4c9771794fc3cd7f23e31c1bb4e1e631cad2c226e9182ccf35ec1de3991f2ec3bd0d1750ab2ecc19290a9ad6798a8a0661c8589b2c2de879a762d647c85aaa32c56c798ad3dc1ce2ec5bad656cbb98720628ca5929306264658f71de95a3612935c3d96112e2dc5794518e2069f855aae3dca095f29648c40c94a6e23c739431de32d5d0ef0f315c2b63dc732462fd5f27e1e61d89bad651c2650d0a523c3dc9f9471262943898e0e61ae584ad8aeaaa2b4f714146c4fd630d75ac958bb2ac35c5dc9f96115a294f721a1cc5da160ab35c2ec529e62dc658ef15d31d1f15d2ea31d3b0d740d13)
(br 76
(k 9 29 0x47c6b87b12e26c2b50b0ad24c2ad2912943c8d83894643442d4f0ba3bc3c8778ab10e53caf02b4ab40c51a4615a9580f6638ad1366b8a315e33c2e885a9e15a9d92b25246c46cef24611b5450d19928e53c9194d2166050f1d435cc715e4bc9190f5fc4894f0bfb32244bc95a524a695711350c2bd3b1930948f90d2565f42fa56a367b85585329e50c7793b24646c8189121e4ac3588313615635cad2942ac1d4958e648c3c86795e4a42b51b0ad23c35ca5106798c0844cab15d2b43883131c9f94f25648c798ef1132bc8daaa12215a0bf47ca09561ee8d94f2561ee578d28f757c4ad230d725677833c9b15e8782fc638ad29e208710da2441c50d24c750ef3cd7508f883216188f32561bc2e923252084c090d1462bc9f11302b51321e31c715749191b2fa514128150c255cc092b2820142acbf0ba0a2468528ad0f44894d2ea554a907714610613cabb5226c5f4528f20ef294210a21363688f13e11f144bc8d719e4a40a84d05a104ad0278a30c48d91a16b1148da560613cc558835d4aa96e1e62826b839a1e48c2ac1c4af3dc46d03081952a78c08da19e3c8a50678920449e8a907a554bc9a508a5f45d4792461b44795a27c5e49594117e53c6789f3bc95)
(k 8 36 0x294b71e44b8c72062ec578499660841d495072604bc94153c6bc6797635ca990329e4dca38bf0bb55c9e8d0aaa5142fc44c8d92a4693f0755741631d5ad236bc855c5d92a79877a4617e3682549185d1065d9ce08d2aa5598e36257527014c8d0424a84109a49c52afaa084d8a52dc42c7923e43c610951c426c510678b30d59ee49c4b85f9ae4f49792319e3cc2cc4a93d184ab28a1342e88d10b20639ca513e123254bb50487922095122a790314f1cc3a96111e1c46391315617e8d95a046a825f97914a44c1e8490bf32c168c716e0d4578310ba12a8781115a574268510e25481e49502acb35040f4a91844b8c715e32c1895d02128c5b84d0ba136368750050b25748d15a0ad2a4468a2216389a51142a50d)))))
(br 186
(br 82
(k 9 33 0x1060f24c96f2b21ec26441b560ce49849a8a2ec5786524c91833afa0f21681d07966c26c35113236b082917f50c0f23bade186a0831c99096248d58b35144117f1861c8730859ae40c7385b052558264792549e84194606a46820d1b11a104518cb1ae2ec598750d65645d0638635fc208f33824f4174990c71ac4b87f0e613646895079514518ab0441748f02ac8b0a63bc3cc5ba3616e0888f1ce328479320e42498d19640c638952a409911634e3a9471e65157f2165ec0e85d04998e1a83b2b23c87b0bf8f21944b099254398ab146108638aa11b0bb4bc398b324621246c8b18620c5750b0c46c4469e60a346c3596f084212b88771d4a289712a2c86594725e2ec226558bb35c2b4e713230c42c538c343c0bc599de4886b8569ce3bc9e88da1e43843c77a364fcbe96b25e5e439cab216286af8959ae2464bcf323e0a743c53d1b0fe4aca29131ae21221e019de29e246a29e62ac44c9192610e43d3f10b28a48c194c71ceaf833a3e00331c42cd71e64ad2f68c06e46c4385d29e4acb30772dc818e718e548a2a8e0d744c618f321251c8d90323e478898e714f1e6779091ee46c8588791b4bc31c5d95616631ca90a923666d1f2569d85ad1b11b4fc5752323e1569d8990bb29c818c31ce2262ecc70bb4242be8d96b43c35c8f1ac4ac43d0327e16b16e8792f2be1ac4a891256584558859ee919130ab4cc1d45394f0fe51c5da1218e7786591e03ca466398621e7382445d9ce2cc39c5b90e23c898f725632c9f90b2068d89da3eb78c211e2443c89b1e65845488728a4ac9f)
(br 74
(br 72
(k 6 11 0x559ee6587928ce72ac658ea1566b8ef11b3cc2c85590d27c51c1bc7525e0de2ac2cad629cac837a1e67821c6151455ca38ab28256579)
(k 9 30 0x7905221a2364ac6b85926611a33c739230671248f85783b1ee8d824a9e3a81b97ed682cc61b5a478d0b8a266b7829a8a1562661cafa11a01a1a859186154209163880914e05427621a379471040294312605491855ade4f45388f28a0344686d264125410ad2a440c12ce72463dc878ef0fe2a4438a710f23c678590cf10f2ec5ac678e72aca78f70d70f733c438c3146598499960722ac8f1d411a47a8e07ba462367391a2cc6190f2c223c33c598a71ae19c4181c95649afa13f0c317e8d9c534251cb78ea2a44681c94e11aa28de01d1865588f0492a429c7326439c8d8991ee2fc5acab1494bc30d6f0ef48c20d7d28a868c20de2ac7b8e700a27c5785327e618619961de5d895a9e27c568af096664750ab0541544994711e014369990ca458c381229c1840d07f5f4879450b32820c2519470de156798af13e2b467d0f0cb29c390899ae13328c24cab14e2bc478ad39c2cc011960c26183382a27d0904692f14648ca28c22c8be9520c23c89903ab88558a2a1643c1260931843c8e6264539ce53c184f72166cc59903186206658388410aa29e1c94114e1644c8a909267836a498c2798184498551cc238cb28d1b037a3e29e32cb38ef1ee164148af0f243c548a7059104458831860924ca36be94753433c8192f11eac80c25f82fd4148ca78919321e457947234b084ca8a23c2fc650ab5c46781d1230d43d89315a14e2085907228e8490d2b227c1107111b24c29e16f24c999761662ac8b07130c5ac9190f06e2ec4997e176a38c21241465f94129e27c568af0524c8298da1e475039514ac8da896037a1a62dad392514c096134251c918550ca0e4258350da29c2c80d2822085181c8f21ec4588309921cb094513ebe82cc6715612c358830da25c578a713e514be8ad0f61864c82a4f421))
(k 9 33 0x678f346c89861a8e1465d8d70931ce33c858a90ee2e9030b22dc42c3dc6b8cf1de38a89a820a942d4f12e282148106309165d8490ab1c451c675412463dc739032de998518b224633c7b85929c8d0bb2261c82825992621c1c85d106424918c32ce1bc234459ce32c19e39d410610d67b8cb2f24bc438e723e5ac912065f873a661e6618859ae0e2849562561dc11615c899225f87316635ca3071124244970bf1de19e0e27b8d712e3cc739561cca784d2643bc6781bd1b2642e828c991164985fa1e1443995e186ac832d2327c24446c4995f29e5f8cb1862bc8f89f212174878b32b24782692f51c2c8ea2262cc1d47982d21640ce08cf06a116468771968d8a716e5f4a28f206326c26cab0e6014088cb1061dc46ccf0ca0d4cc89309227c5787915420644ca08388cf28255c478499561dc4f90b1d444c3aa8e1520897d0cb0c62a91a1b423c792b208420ac214129e39ca0a4651c47d090ee23c6781892653cac8ea17e378a796e0bb0a46b8831262aa918aa19e2c89708b29e26ca09452bc48c9f1412a48d07529e2a4390ab29c108c300a4312fca789b11e27c26c4789224c029321321dc3289a0bf09b1565644991a12c310a22dc538110424f4be8a90c23686588b14e30c79042cd72063a94702a1ec2ac8310339c5551b1ad33c2697d1860842887916e1645d8390da5142a8820c32bc2a86143c08b2ac4f84fa9e26c1bc651524683a85a2dc5c54507214c53821082504308c30d4c7055848caf0d72ac9590b2644f94f0f74cc438739761566587b9660e748cc30d733c26c6186f10632c598611768785909f1e4751235642a8a92fa86812636831e37956276b588da5e43c2bd2306f116638e2126a08388920e2a3855ab224651c329590723c8518e623633c26c91afe0e44b98b09924c2ad6106a28ca388228e44c4991e18e2c855851a36504511d4be8a914e244ad)))
(br 162
(br 137
(k 9 27 0xb593d11e26c578c724c991525747781aea38bf24c7799e24424c9e85f9de1f44593728c244b30912ec2443dcd724e55ce992b176294ab0aa96e5f4b695d1222549e8a099e12252abe14a2441693317e2accb0504b75cc5ac8512215e4a8468ca132d498f3422ec5052b166282b08adaba4f458c599432a24f55f14a7982ec2a4b751c2dc992de55c4d8a39ee28e5284795e17e638b314132c33c7d0f72ac1f4a0abe28255c3287d17333cd494b1414ac5ad5f14a6849e9433cc3dd5d5c451cc305d28e5ec3993740c992725544a89f92632ca385f9224694116e22c67d4b2b624ebd8cb35c35cb794727a2446592768c674a195728e52d791472ec2647d0d713d67ce98bb16650cf317f4ac0d76e53f0429324ac489ee6d4675c10f31741904296e2695113618e51cbf96f13632c9e87d5ac0795744296e294ef2060f32dc35caf072174548b31411714fcb59270735bc9e95f0950f41145d744d98bb1221221699e24e40cc354c2cc7b8b89632ba1227b94712b2aa4c97e2ec3ccaf9961222fcc30e293f1150d0f70ab32c3f94a13230d6f13719e398a38a09ae63a160bf2644287d13d3cc5285d0bf46ca392b0d742c23cb717b2be5d83997b0fa6384aa1a05f9ae4ca7228e81a5e1413bc3bc8b05592b2aa7b97e2bc548912a21de2ba4f4a09372dca89e628e858bb18632d23)
(k 9 37 0x18e60c619ab55ca598714b6a4dd9a12865fca999b2ee554a88534e760c5e4a98c330e5fca895559c0e673a562b69f8adabe0871ce63cd086f2ce2945b85d9de2bc4caf29784d85da9e33cc7091306918978ef2d655c2645d346256a793f4a42f2554ef17113667af68d8738a52069b8a893e4e44dca7a8e2364ad2705d9de1deb392b2de4fc4b93727227ca394b24e9982e84c971236544bc94f13e2a4488bb05a73a1a24e5aca3a7a28e65858c4ccaf16617e5049119608d132958b30f25b8af8528cb244958ce0b32454f0af12226c6f01cafaaa8598b71651b24e2569c94713e7b84c9ae0a785999e4589b25e4acaf8bca6e68433c8d2ce6acad9832662667380c24992a2bd410cf2442bc9994615e5587393217b4ac7b84ca9e0a7b3e60c7b88b5c49b1a9104aa82112b164195370a923c23ca50a52ccb70b986f53cbb15f11e53c679868d94327a7982eca592f17e684b389915640c6386f35c918534979552ee62d2b18e52c35c5f95357437859a465e453d333dc5186b8c7196a386b9230995ac3b87d282584999471463cd5f09592f3dc639792069f8a393314632d370bf30c26c254b31522444f8bb0d766c918a30fa16e2949b8a31362645d9e61569587ba6625651d3f18640c63a4e16e504e289708b17e548990379e658c5592a27c2ac9106f30c63893976554cf06bb8a28c2fd2b2462a42c8bb13e144168914345045b82e8b711a2accf27e58ca18cb1061ee5f8679862865d8598f714a5b44c83e936938c746d0b))
(br 134
(k 0 0 0x0)
(br 170
(br 84
(k 7 24 0x8228c991ae32c598010220f44188b15cb08490712ac438a701223c46832d0b1ee3bc6793728e3cc5ad0f1845f49101bc9924651c658c224c3d82a0a32fc4593315e1c446c991963e8b5a2626653c598930fa0da208a711619c568af09223e7387117d0fa42c4693244c73)
(br 99
(k 8 21 0x9b83a91f42c978ef2fa0932463a8ad504b5ab629c1d55129e2cc618498612ec3dd1f0f742d1b08590a6585d8468bf46c5991f15632c8592f1ee052a082110a104388aa0e746c15626c8d0f28488508229c619410c21a8859ae09f03eac6468550752b52328e56427c9329a0991d4a7a361322344d88f13e5f4a38352b229c2d0990fa2cc5108f30d030ad1321844d8568a25040de6b8469ee51c51d6f246b9838a7a1560d42a9260ada824bc398ea4e4659231ee0d48497d0fa51c7797e20661a262120aa3e88993232c5d8a716628e2dcac88514e5683aada30d0f)
(br 58
(k 9 23 0x858cb1de35c5d96127c578858a083792212ab0a2651cac88b13e53c5799e17644d090bb39c5bc9b8b343c244851030bf26e8990b05a3cc9910308f54cc310b4ac33c6191f226132779a32124cc8592b0ee3cc4380e62093221c6182f92f1c415c590a23dcaf19604da46738c31220e648ca31965d8458ef0b23cc2fccf1ee21c3c85a14647824ccf1ee0b4479668d858d1324626eb58678e740c33c738f711a30d6f1234cc1bd0910b246cb83dc79a265ac9b1031ce48c7ba3624612c5108726e32c912364bcbf19e2347988509b2546b835d715ac254771ce30830c673362365fa561371c47b90327e39c42ac223627e2a6898cb56ca893b2c24cc8192321608f2548d92317e574cc9ee1324283884d8c246926206ac9560932ac6789715e43c378190421362b8ab91b332236859a123e7149b84ca5e388188f211b39c79a460a98824c90f14646c7328e2820bc8f0b2144ac95a1560de2ac7986ba3e13289883176578590a2156308cb28e1ce478479472164fc3c8510de25cc30591035ac4b89b17653ca383911e0c43c8710c31f43797e0c348cb308d21439c5acab11e2a6798510b25684dc51d1f1662ec310722144a8212565849f07156449)
(br 22
(k 4 11 0xab1362fca78c21b4c8999282084ac871)
(br 40
(k 7 22 0x32227c5597d19666420c12c3792302a26c4f9562fa4d841a3643c8f9572564c859196564b71862cc2ac619470de264ac8352443e85b8cb25e2364d96f26e2fa6b87d2b240c16e8f9862125c50f0ab2cd4d2142dcaf09f2fc28248c6b94725e53c879592364295a0a31765f44f91a2aca09090441564248502a5345f8af1861bc3e83e9322cc49)
(k 9 34 0x2dc798f721635c44cef20625c8511618c498b31462bc5d8bf1990f42dc150b72ac2a86d01d8d71de44c858052dc9183cc5da361761265590f11b17e3dc678760543cd811061fc15c8b5f4094672541864c94717e1de2559b0ce2485582214f2fa3dc458bf0ce1564192a1ec5b8421a96d428c5584330222c33afa3983d05fafa2a81865992a3c86189a308a3887164ac8428214c317e1ec4b9531462644f81b43909a55835936be81118d07451c590f20f49103b82592a8d8f721663cb7857a6e0962486f0b3244254590aa2e2309472b23e848846c0e407249a3652c87829302be9a131e19c458539ee2fa8f8c24f48480128e664950925640889b16e479610739462465590f2ae4f49586f2663cc2ec531ee53c9516e10611b22cb71223e8558921b411e848b71162c95d14e0be16426cef11601446d6103b0943189110624c2aca32146113e0c23c841849264cc8b58f310a23ca386f21e0942a8b712e28c5d8799161e43b85913e6595915e46810a558cf09a3dc3c92222c849590e61242a95a01858d29c998f70aa22c14909272504b6949372604c884b1091043c89b13e0f2cc94715e564618b72c2a686a1ce0b23e9091462acb993d2560f333c1566790f15e5d8f70922361368490329e1dc8f87d1064dc479ce2124ac879370a66b84d8c21592accb2341bc2104294d4cc4587d2442acc303d1864c85350929e43c39cbb0e63bc28ccf28e23c6589b16b0843e959166156458579865f84589580a48d34266403d7d10e424af16632c3ccc304249346c148c32725d8be9a12e2184210b32fa30d590af51c15326e579ce2492a1282151b1962fcac87b1162ac3995a1547105f88f28c28c8b0de1ee398770722cc5789f0ae2ac369d5272124209990421c431))))))
(k 9 31 0x5cc10e32eaf8ee60d6f04a1ce1d9430e721e0d6798d70c31762c2798b7ae6006418620f3524490b8af2488ca6c40315bd49286714cc85202514e3089f2de114184c30ce1e45792a23e42c978392c20942488521e255590879492e2489232122123c96108a27c2489504a214ad16f0f244c8490f179184a5a7a424af8970d1afa4583d052156188390922dc798ad1060c2a48c31944f81857d14e4a93b31a2fa4285d2b22fa2667991b16629c9d98d15e3c87517d164210a99475f45850b1164ac8990315e548a4873986129585331222ac186beb1a6443a93b10414943d7d15a0f446c4933a44c849913025e4ab84a8c21d49590b264216658e72e235c778f32660ad4dd0309149c6188491e0671224789da6e3bc9192f44c234490312645f44108992239c3b9560ca1cc4688f15649c429360c31e4684d693263824c9d8c1a96858672ae52477a520912263bc798d7372a997f24e50ca4856457d7d0c420a6e08a194ab08415c4b88310e4244788d1332445784287726414d3b0852764da1e0e64a56109491322ca910f10b3dc8994313b22caf8a58ee30e978b994b47c1327b8e71de32c8f933186a989da9209943ca59491ce848c2103156188bc8c250c54843d296a4ac9610426442ac914f55d089a7624cbe95921650ca396f25e43c93839c750c2174990c715d44c42c8996f1523dd1f25e2bd7910b4a49583c8c38c215a4c96146c4a41853b21640c4889da265e426d5314b51c19cc730d6d)))))))
(br 92
(br 98
(br 30
(k 9 31 0x3b8848e2698f71ce29ca89322e9610fa0a4248b695527c8c93d0d75d413b1dc24c510fe2e82d0fa2a4109192ea4f4cf03b8c71762cc9314627c5496a0e4a4819c3e85188f1741dca7063926c7851a8e1bc31d230a320c28c9f16a3dc9915e2cc5d92b34cb996129e47c918f715e4f41481d0a61bc4f8391522cc5d9e61063cc549ce05a9292324342287d1ae3b9321e6279452161ac318af1522cc9e88305d27ccf0518cf24c5d8b315e29c378a923215cba9452aa0545a89f22c312b21342a85185390d28a1ac9e92b22642c464a351c63863a461e67386f0722ec598a91840b8a7ac681c47b8624ec9393d5b49b9810920fa288550c21e691959714ba9452aa584ab05d0ab1f46d03e86987d2be5c50905d2122ac9b8b312eb58391521c44ad23554d89ad34a5e41a64c8bb051cd329220c9391f12e2ac739322ec598f31ee27d2b09948c21e698c71563cc4acf720639c6789f5cd6d2c256416b2641dc612062a46784cb0e29cbc9292c21bc2a89f5b4aa91616b4acbc9b12b26949b92725248d331b90a21c4e487d18e0fa678b31166c4d6a9e4650516d1ce3cc9994f16a21c4f97528a17465)
(br 90
(k 8 33 0x3b8a323e13e579de4644d91320629c418bb21617639cf718e10f2cc81840a2612e859532b20fa19c9791b226aa858c8db1ab088b0d351c43d712326783e9560cf0bc28c4b04fb722d92b05d2ec6386f09f19c558d312339c3103a0b42c65588a2564589592e21a24d510022a23d902424149191365c45502cc5d33c4182d1ce548350971324287790b10e0ce678c712e29c578e705a2cc3d84daea27c39c7d1522ac0a90d2ba004228110aa2ec4d0770fa028958429363bc578e714e10626c5597d27c4b87b08a2ec169591522480b319c7b90b206188631a62ec3788709f2ac47ce710a25c810958622887b39213e2650909229c2649b23210802e93e4090b2da6792b17639c698429561bc2114e26c4b88739210a3d82914666484951152067204288fa1246504195626c204c7166194778a70a71f41f4a91462ec61)
(br 16
(k 9 28 0x498c71062cc1f4ab0a72bc31c550851945d82d0ba26c9930243c598ef15e1542d8d70ca174168832dc6c4264ef27a40c6b89b1762cc639461881321889b2dad88d70de194558bb14e7382147988b0d72acaa86251c5b8a71366783293e25c3d88709987116e214310bb0d6093236ae82688517323e499036c41e64988a2064d86216e0ca4f8f61563891617427c534931f42ac870650ab0f64584596e4b83e83210a1142386f0f620c7388713e0349e8229360626382905a0743e8972648105dc39c832bc678f71a635c5986231c4d84f0f621c5d8670e22881bc6b90a23e4c88f8b61028784da9e2ec81826c5590a738ef0e20672645b98e0b72142e8530ca1c4558bb5bc13cbe90506a0b4738ab0c61144586529c2882e8fa292132818b317634c779463080bb14d8114305589f20a0083b136c095f22c66cb703d92e2156f08b1bc3387d2041c84294e0852dc5d08548c29c2dca3064604510e2e482dc638ef214e48b30720b42a84515e1f44f86517625c49095a3e4ec1064293b14e0e45186225c24caf087126598498aa0c2638be85a0c62e83088533c1756103a0921845327a19e3283e8a20931ae4c84d20a0e45787d12b48ca38ae97d53cb09ad05a174328e22ec0e44c93e84959)
(br 83
(k 8 23 0x661ccd31dc638879de072598418852061346384926c3bc8194612616e779031669583986f39c0e6959562164f8518ca10a23cd709320ccf10f2dc3790505b8ee8585b9ee2067384295620634d4709318c2762e9460c66b84998e1264fb1a09333caf0ab1b44582d02650f33c8592b0d321c3bcd70852cc918ab0cf0e41563b9ce087214651161563684d88796628ca38d721622cb711f1ae40c858ab0ef2cc20c264671de35c8284533c6388b634610a32a42acbb)
(br 34
(br 48
(k 7 23 0x2ac3b42cbe8ef21e34c4792326434d4f18e1de42c919462cca18959521ee8c83b92326c19eae8f3156818858ab1e63dc91a7a13628c22d3b152464ab8ab98e1365984095610f0993cc7721648cb72f2d285ac8488f29e2a4999132aec68d319e1325591913640ca4a0a09b2045488710331c379ce19439c6d)
(k 9 28 0x4ad8d20c664c0a8e5440284907d0d30b720ca38339464c95d1661324784c87119e40c8b1360de24caf0c433c20cab2a40812e2ae89b10e1c48592b2b2e290d055811d1b24c37862584a790510e2045489b2e242d4d27a0e296e134408623dc4d8cf092544990710b32042bcab27a26c3b867932014a89167981c49311e1542685b0de2cc5194916e60419e4bc859472464147b93239c28cc71061232648f0f314615c739050921342a88f2dc598518de2565786226c2649714f0934cca943c0e228c5998109a4ac2d89b0f60e48195225c651711b410224c3eb1a16e5187b08e1941c8870de2cc0c95115125c578a90698af1465858d10e5644b9511c48486d0930812dc3cca31ce5843d86510e33c4b8a88e21bc578b32061b454ada0145d1731028f86239c8192f2325e4b09592920c766571091ae212885baa1020c818913424378392a2124212958812a41262bc8ca9a23e339432de52c8493f2c239cb69592065250500a1ce328798a325648c8590316619e548c7103292698548de1262a8498ca2bd0f0dabe820a4095616c10311f11c771062ba4b818a7a544992c2464544530a31a62a4f30b6498248f61511c4870d312e16d4f0ab1bc24c79903232678818ab39c204b70aa19e328af0710cf23e15c3785f24c3282905316ca48af0b88e2204149492b25448489a1262a81896e4648b0da6b84082764d90251cac87120c438af0830e2498154248fa4649e8871362049585e08c8fa41831c311de5188727a5f44089b694424559ae1022684185185e5848c92b13635dd5018b1a2bc51a0a09918e4bcb095928e44ca88872048485b09a1ec2a8b315e26c670b71943684d8812a451))
(br 132
(k 8 32 0x26c2dc8524cd311e53c3121a07424d75093134248174771264d88b2ba09347ca4afa4c8aa8aa31c4b8af1660b333c390cf0ef2dc3f8871062bc5989711631c7b9ad2ba3e84783dc61264ab0020ba328b885d1b428c2d089afa0c62e88d90b18e3b83915e2cc558828fa099174830ca0b4b08e22925d84d87d27c1c4a914f12327c2164993228c2da4c91335c1463eac22ec1ae55c9188713e1ae8f87b2649d85b95e20c598f7176958ab0990b41a81fc991662ec4f89a13230869936126328be8da2893d)
(br 2
(k 8 30 0x4994f18e3dc6996115623c7142dc27cd31de518531446386212453c8f26642c898b3146498c71a623d5519e0a54d1815143d8870ce1b121e3e849a9e33c238572141245d081aaaa883e810a9996e21ca31844b88b0518b712e2ac8f8ee18c73834c6135c0c49f18e0831cc518f301a65c6984198e25c4394f12322c7788f60c22627e798f70f353cb70ef34c438289ae22c4ba560d3184d2a7a03a3d9320e60a628c4c95d1de1ce498290ce23c7d09f0c4be83912e4f4458220f60085586a0c216821447c1dc8b2ad7d09e31c4987d07243c3983e95e2ec1f45592b116184b30930542645d08b0b44f897134184a917d0ba23c4b88b10a0c46d)
(br 84
(k 6 17 0x4d0de4995510e2aca695d07210f0c42e9811f420c151330b44583899e2694d2ba48c8991b21e29a7b8a69de20673889b5a4142261ec4b99e26c8d86725635c5d18e19481)
(br 64
(k 9 29 0x918610930b74cc4f881a162669188711f1bc40c512be4bd7d14f19c40da10510830fe35c4789f12e134698ba2140bd6f08daa249842aba19e2889f0b716c859a120635c26cd311e2e8712ba2ac4587788b16e16cb78511ae27c4d18e1881d08b0d75bc2d02e8ee1a62891310e0bc168ab0a6574388ce4c94304b9811a6dc83991354430830b121947d05bc53c9b11e309912c21bce48b35544f8970ce24ccc9430fa077095a9ec08a78ce0c2d0aaa31c4ccbb292188b5b620498ba4c8b312e26d6d0ca829292b20baaa2a7839216154b095d0de22cac9056b49e8a78d889e92f0fe2264f48f2165bcab18153c22c9f0531263b84789307419c6f0cf1ee4d8aa564288308ba0611261c4aca661c85589f0a47149711320a17487b320930c4778d70850c26992723e22c5593212b2ac51c9310e23c4c8ef1a644c43c30b6a31c4b8fa10a26c2e6d897619c4b8321262e68daa20d343c14c7ba364bc8994b01325588f6049e94f1ae188d30fe2ec4b9612b29989b08db029d8c88c7b0243d8704d89f1a635cac8930322ec2a8394cd490610762ac3886712642aaa1954d)
(br 167
(k 8 26 0x1362e87b20a4ac1bd0f09e18c991ce0ba4f84289f35c9181f50331c216959572461ec5cca49571168d96e2ec4ac4387b2bc15524c9590b35a5747d1ee34c4788b2fa0b4b30cf1322dc7381cc5d3cc1842d1ae1326383e9662ec1f4af2862481747d266184392b21a633cab90b23e39c798ef1660fa4f8c70512bc168391765641443e8af18e1545b8cf1ce0721dc3389b0227983524c45a9a18e2fa678f72ae47c778e721627c958639ae1572644296f0f623c4d96e2ec1f4b30512bc1c83e98d11b0af1446b87705119c9d86f13e42c4d8bb0c445926565c509f1942146d12e1a60cf1f4af18e2566b82d9ce1a64b86f2161ec5d9710c222c71)
(k 9 37 0x31144144ab0ce23c24c8305212431a2893e564a38fa11b14561216074aaa9a25c4d93d256054be82d02a6bc8a68992325249c8d90b23e4642485344d8ce46c9f867aa21fcbe8632321ae6984d0f625c1dc850513bc6388b5acd8893849cf32061893b092604698535372d68d8ef1bb47c36aa8a3209a0a23eabac689b46ca390b20634c478ab14649c9184b05e14c6b8c722647c47c44c9b26e35d7311b05d5c51905d50c34cef15d22c2fa2dc9b14934c5587b2ae268c22aa18e174610b41563cc8596e0c26b8ef07d0ee698974ac3bc6b8779a625c49d7918e27c458289ee4fc8ca0a03e87f1746789718eb582d1de13c458220c25e53d2640083502880288ee724dc873a325c4c0959116ae86710651c7d0220058d0ab185c52c242d4d2aa25c4d92b27a5d40a90505a2a84583f85b15725c458b315e132558bb0f614624c3188715e2cc3d8ab5e4ae9590311bcb88b58c23b84906a1543e81747718e132518af1661544288b0922996127a0e47106113e5d4a292f1ee51c9e92925642c0a97d05a1c465040c3b9321895721a47cae91b0520040931dc510d3264ba91b5545556105f57126482a3214733647d7d17650c94923544ac8c0b924f42641bc1ae3dcab86239c798bb2e22cc5d0aa034a195d2c20771262dc3128e5c4859130520447d2a20058127a0d54d016c518a225c7d0491a63dc2687f1551eea889712306482932092598a62a22fa3063cc958e71564f46b9130dea697517342c828bb0c43d9596c4092aa8970b41511c57d22c09b92633c6c48f0225243d89f0a2a6b1a5644b9052e21c8464b7226414389470ab34c859230ab4ec3d8cf0cf40c20c4784d2164ec9186f0f62ac7308f2cc33c5b94326c1aecd8f72462dca69162ec2ace71840c23e8391953302dc3e8971369988b2146d)))))))))))
(br 130
(br 148
(k 9 42 0x578ba2fc9924c418b58ef28c638c08ae1ac3d3621ec3cc211812ac998799ce214598b70e75c44f88b0ab0babe8a917d1166784984790a4ed4f10f0a75b549031d815142e971134424b68ca1095b58d1092ec2a839c9904c8d3604998e70f63b97d1365c45c48519e132a483907721e22ca7087842216b887f2da1f4c69091a60e44f10f31c174bb10f1093bc858e728c5b4a905b4930e44388b194610f310a26c559712122ec3287d02cd3324c7b93731a5b45589f1162ae8f8bb0c4185271452a4a187b8d710654c5d89f26e2a4c691f42d790264a734c2fcf30fa1ec4f98d11f42c4b8b317633c590e7584168ad14514552419e2b4a592b3cca993310f3dc3f8ab1760f75152314542d8110f06435ca4b62302848ab8cf24e3dc859d534a6c4afac221e4fd3b13339c4ccc6952408308539a62ac678bb1ce28a8581915a2a5350264851ce33cda8bb1262bc8c8a9216a29093826e4d69bd392154d8991312584c691a1a642c14cbc93f0994244181fc63b02ab9191165f4b089f0ca498bb0932cc4d8b687d2bc1ae8793f18e3bd3b09b33c5ad7115a2a4468698a29e64dc939232166b45691f276634b0a9e07b95e1848587f176a299115a2049d98d4cc1262b446a1e9a84d90939c51)
(k 9 36 0x9d8aa164738673220e42e85ad0f0be9028f91315a1895931237238aaa004229b10cf58497853d592124cc9589b132145270beaaa0c84c8925c40af44c24c5588313e998bf2c226ccf0a6a269789984a1ee4c88191324e8588590f53c0c44287d14f534548ad0b32162dcab8ab2c620c4f8ad42428c578ad15220c4f899144088bf04a5b51f19913547c8b06f23ca39352d61747382518e2cc2349307a20c3114672429a46b326044244917e0442c8ad12e5844d88713e22cbb5e45d4568d325e26cb89130ef4ac739222160721260ce4251f2163dd7913e20c2b4992864ec5e4d30ad4ac458910c4264488425384ec912e28c81c427d09132a38e4a766c45d5590850e2564b882d3025d4898a91452344589926abc84c922d085cc5f94f47c5d4a70ab33c5d8a78aa2264d8d31330959264cc5da3e1325f92723221eb683bd335c4b084993617926440cb9ad64cc312a797d0aa5c4b09ae8589989b33c34c8f92b24e2fc459191de2ec558819ce53b1a1190b59468f9262c634d0b17e2ec7388719e2d65588f8671de46473869ad65385391323e2fc6988b136bcb4216d47c959472762f28585597620449c9b3dc47c2e90f21631a5f91318e1ee5393f2a4049a1e23d734bc898a31764cc2262ac7b90b5cccf10b2262146397b0ca53c2ada117e3dd1f0a7a1693889b6a266a48c6a7626673a123084249d8d33dc778911734cc3dcbb1333cd23))
(br 90
(br 18
(k 7 24 0xef34c1dc418870fe5246112b46da515e27cf70b24d43bd1f12339c47d0304bcd35cc8f90318e8593229c3e8bb08193229c1dc318a734c1031dc1e82f2645383e89914c20d4f2320b40831dc99114610451640c4af1160a24f8bb12e6784c95a0c254865)
(br 38
(k 7 24 0x4ec6386999e276778e714e126598970ef24cd31ce40c8791f1164d48589714e2cd2b07a21e2c86385a11324c4d88723248c2bc591b54a48f867a0625c538e7216a384c93527c2ccbb15a1945482ed1b21631a67831a8186747d7d21a46415a67a2643c33c5d8650ee22c289193bc2fa678778ba3dc879a6069aea174819712b24ccce98d24e6d447d4f33c55867a161de4d8ac9ee09b2ec819ce1032169a8ab2b57924418445)
(br 8
(k 8 28 0x67ae60fc2b87f0e6174308a647c6e51914e26c518898cf2641025d9561de958538f613b33c3fa160f723ea895a08133ca914f21e464858a32563e8308cf0f628cbf077a26264538b308a1848584195631d8d11f15a27c538a30810814acbb21e26ce702887d18e20c3daa229c568ab19e5783dc992561fca48ef08124c16d0b14e0b25f90f34c1662e84540c14c1848597105a5f867ae631c6987b02f40c2ece709926c2fa7b8e74a40c22c88b1141f4ab1522b579)
(k 9 32 0x9311f42c47c511461fc5385687f1ee50c4789b14e2bc6c52b2465588598e0aba664093509f42c549232565982141748599e23c6952b1464083da6a2fc43c8d92326650c5f8a314e26ca69ce2b4bb043cbf2a26d41085b10a2bc9f92f2645242653b0fe4bcab9511667b86515629c5d9a60990a8926a69ee1ee8589b1461366381aa0629c2565349914e47c5588a29a7788d8959027382166990323e216679063bc5985f93639c26c599760ee4787394e2e80ee4ec9b95f2fa4bc9925648c7785934c6391323e17e23c9984540c5d88d8cb8ee3dc949192cc7387394619e53a1e16d3dcda9a12925f5a5264979751023bc959272464348f90318e44c518e717629d4708d88a42c8991917e524da82ac519025b45fa525441697114e26c650cf2a434c5190d2ba4ac288b31563e834cd0932584a88a71562ec29ce71529a8c21a642c8f8b318e3dc538818551a614c8991b2ba0bc1a8a70fa4cc43d7310a5845488f29e2accf0f720631c738ef21e42c1a85d08121e5349994714634c778e724642c1a9262fc4d8a72ed5504ecab91b21a6e44291f2daa89ee1262ec4d97e574a48a721e1362ace705d40c33cef0bf14e2ec5994d09342c33cab14d3dd550bb14f33d35244214858a6a6631c8f9432e251c8d8d2a1239c13640c4285926617e42c9790334c518a70fa3bc1144396687824e6793740cab8f71ce1ee33cda9030ca4d4428ef1ce49818c9129c34ca30532cc4d47d58c58c289560ee5247792f29e49c43867a0642c24d1f1461943e8a71cea38c20611222e97605d2363bc5f92220c4f9522b579))))
(br 154
(k 9 32 0x4097615e11a2acd70fa31c8b0c21ae538539a60939ae8596e29e06a4ecbb3bc08d1749494e3cc5185395a072548210a21c43e848ca740c408538fe4f4e71320612f24c8ad03e8ab10640c738b70bac08a904a55d29a31c419492fa5e49927e26c458c22b44694e216a8851051164264711022281ccae9450bac08392aa0af1545139227c0c99909942c698fa29e469b57141a8711020c70c23e84215d1f551057932568a910b2442b4bb09f0212653d1550ab22642c4b8bf18e40c6989f1f45d81f4d0830a522a9021c4084991520ab18e34c7d0d440c8595a15a23469af206135c9122c0fa4c8174991844f8a9122538434f307d46c5590339c9301844daba1dc698ef0ba42cbc9430fa0845f93253c93829ea888993e08485927044551522440510455d0d43780af264cc8715e4451522b4409551226d41f43513415e31c779032653d01f58309e2051f13651ca794b2864ec5543cc6146c35c7b09b244778d322c20c4891b11a51c568d716634c9e8ef29c13e0d47d04242c3087112217649d4f15a4f4390f321644d0d0f31de1768f97f21a2a45695d1ae49c739474a40ee228492c22fc4d8ad11a29c5d8970fe064388390551849e8a93325541a85f9228799e04a421184992a21fc53999022d1f24c858d316626caf8a312e1b41847f08d0e4a481746129c268995545d8188994f406a2caf22a425)
(br 162
(br 34
(k 9 23 0x3425245c57d17d40c52481aba342524818ab0f442d1b27e308af0a7234292d091629ae487d0af16b2fc4b8c71332866788d16615e54854956256458d70cf3bc5b50b0f71665ac69863a162166b8859563bca705794e13360426c5d2da6751b39d290d8afa124548b32c2624ce90d2166648183d53c2fd33214a72da674a79ce33c214b312b14429d4715734cd31ce43c9392f0de17e5587b98e2cc7782fd1b33c310ab35c53c45881266798558f314629c459712c6724c48fa1265484c8f714f3cd0b0a388143c8c96b10e4cc94a1e4bcb58c728e3bc6b8cf2da624598b1a0622c611031c45ad0b68420624c5c513102ae93328e5ac40c99a1610b2664991361cab9194f41262ac9184b604a78873921c48188d1521eecc846c81a1e678aea261248695ee282dc2dc534cf16b4a45792f3cd1b00c4af31e58d732968997d11328e818264f712e2a450c89936252a78e714640c134948610de4f48194710e53a1e0991750b0798319324d8a30ee22c5f8a9362604008050428d29e62a4418c2292d884c82217ec09530728d9990ca1f44691b3cc578259ae31c51c6714e2fc5cd3d29228e978798bf4a446cd31de25226ca994728629ca78d739c4bd0311316e31c5f93f42c33ce292f3326041749912913226cdca9a2664a43b8c21a63cd0b0b32150f0c419c266d9a522643088704d1c4418a249af20f31de684818f70a742cbc88b5b4ceaa20e716e524598639027b8a320629c59)
(br 87
(k 5 18 0x25653c4d8679662aa179613021ee6057102f08403c7d1514dca68bc8e214e9e86214e2c8bb14d27a24887)
(br 18
(k 7 24 0x291a164458711323b8471de31c6b8a70da2cc3284902cc5d24c16e4c8ef21640c9b18e2ec2062e88c92657c5d94e308308a70864fc338292a2124698e71712647d0ab96e2c82e869a5210824c24cb70c4858bb0fe51814e7b8c2008971550ba5c48d09322c28c712140c44cc458119260657100240c3684d07a1c4a90389035c4248b700255c4c929232544c48114f40e2998e714613424c91a0655c0a85d2a208451)
(k 9 39 0x4988794626ca789713e5ac5988daae19c6988b28e48d81216464b698933a5c5293321245344ccb89190ae5b4ba99d216188720bada82e69987d33a5e4b89194a45b3425244a44990b5f439c99aa204222c4d05d2a436810a0617d134ab94d0c23893d039c730ae6244b8726e4c081134cc3e952189991ee42c3f9b95c45d9512920a4408858b240c388252799231de464898499ee15c4d8621260a8e2852524408710fe2eca89161248d05588d86792743c8589b234312320f41088729c1ee116b99e619c1c4cf02a084d094904d39c24c5d0e720643ca70fa4885f5490599e643d2929a44c919471994f42dc679ce40c2acbb0721ce9987b8979561d8a30358720720fe1ec338331763083b1742dc01061194048268392046388b05d97d10631c8c94f1844590312235cda83921a44c2106a119184a482f0a65846f0a69322cc184d712b43c1bcef09931c4589491b204245510ab14643c63a261562cd570cf40c3107381c9569988b1c44cc9491a0de22c0c92f2529e926097264b189b1a657c4593f0ee1fc5d8871462ac638cf42c0cf26c1c88d24ca786f1462dc5992700f2ac4f5192461a6948ef0cf39c35c34c63926858bb5bc2364cca1a1e2367b8bb19b5348191910319ea390d09948c534ab1032864a4678bb16e2ac7b90d19b46ce71792320b29491a2fa46c8188b0ba108b89234f419e3dcb3156264919471a640c7388b24c48c498b742ca70b88c26d44584d22634c5595d2065844a433c69859aae8d92728e2ac132a79e640c4cc4ca265857910329a6850b1731c4245492aa18e109511f485))))
(br 170
(br 26
(k 6 18 0x1060a60c2a8afa9590a0c4b085114d2fc174af13e22c4d8958ab16e26cbe90914455072684c48530de29c8d0738c233c4d9222a4214ad0a71342342d)
(br 83
(k 7 18 0x5749993718e3bc8f848ca6ab65751b0b732e51cac98f27ac390940c6146c8592312323e999590fa21cae90943c26c2111b58447d4f15a21634c7393f23631e99873a9e4252b0a6a1e35c9d8ab176084638cf0ab19c3e8ef216564570d0a460c28794d33642424d0b2b2be88b)
(br 66
(k 8 30 0x7988318e2cc6b8ad1ee28c244489992a235ca391f6348992b2643f8bb0930cf12e16c438590fe4c9021332650b134008488421e620c638d715a3dc150e216f4cc42c44ccf2647b83184d8198622661095d03253c1545b8f717647d512044189d9660e2b08c70de498518fa3082fa4ada12ba53c245914cc33c7d3926643904ad7d47c898f71760e43e8ce19e20647d132164589183dc95a4652473afa23e8591b27684833c2650b236a78be893424b0833c9926c1480106f084185a114f126174810991f447c899162b58908591b24699ae20cf26c998d71661a6498973120643f8918bea2642c8d92b3421c8912341f55918d1235742496f109624a79711220624c9594f468427a604599c90fa498d091b5bc56a66624c894f116574cc9092b2e28d28b092b236724e09b914f23e46c5595b6041c9493223dd8d3325654d)
(k 9 32 0x15d1914ec8f97344ca39c52da5d41c88588d2aecc8205576246985ba5639c8d9232e2848145912b25c4aea662261094930221e19e39d095f4212be849042534148af1462c85d03cc771660cc378591064eca309326c23e8592f2ac44c5988f25e47ccf27a2c2ae82568492648d4f38a30806157433c5d28e57c7989f1ce40830b1e16c129594cc16630ac60ab184390811bcccb420c20614cc419262fca78a699e3dc5789713e6f4249992ba7141469997131219ca78f719e2e8fa116256848da24607d2348180948d4244d8a30de288468d72da9d83d08d4bc1f41904f8fa0a91b09d9032465d4be92f0de42c5162428d490a3684268390b20ce22640c6791f1de39c9795f5f41854f2920228d8398ba5bc2dc1c9232c231c33c5d29e3e8be8de116c4839d2331a6d48d94919e42c1753b27a30626a1240824c91a2639c5d92b2d661c3091f0ba13f23473a0608d46d4f055a4684899913212a382794f4bc1f4d097d2122dc8f8a342c315444242693d06f0a622c3e91b04a678be9ce1242cc611c41b4ad))))
(k 0 0 0x0)))))))
(br 84
(br 38
(br 158
(k 7 27 0x32c52c638f7276584b890342c8f8af19e32c204db06f5649d9033125850f1596f440c6d93b15aab8948ca1ee47c8b0a74ac1031ee4ca6a624b087f2e2184378392ae19467a2619e35cc887babaa0865a722288790b4cc68519055916aa98d0516d4ba909)
(br 154
(k 8 28 0x61049aba00a18e5684f2641c854d2923e49d4f10b15a3f8189a929c29c5591f40c11b21647da915a145792ae29c42d4f0821e4cf0392364087b981206a08a792327647cab84d9662dc33d6125230854d2928295832d5d0da1e44087d0724ac7ba262284513225c458871664ac3ba1657c7393b39208a8f82d04533c7b89f0a24a4250bcaba39c288cf252136568a739227ca392b2c21f4b502d5642645b8cf19639c4f8d71e6144958f707272436871102ba806333c2e9263dc2d57511e35c868cb1e627c26cab0dabc87d072264409452442bc264b50f42ea5a93b15e32c4f8f31ae43c7b91f2d653ce49596f458457b6a16a6f555)
(br 190
(k 9 30 0xab2d4554cf302434ba91924e48c778d70d61fc79867a060a26584ac6596a33d0b03096a11ec688715a1965b8c729c2065a85a132bc83084a1b4388391022bc2282ac4389914e2047388a1e60e74a4a9ae61fc6d9811965b8ef24e0a20a28d9532bc42d470af28e81854c8196627c9c94706a2ac8582e9392bccf0658ab6a4678af1228c833c40d47114918ef06539c40cd70db42c1a8812aa4e44f8cb31d451552ea2643f89714e0cf554d09752564a45d15e2dc9c83298e39c6b8ef1e61b4388391021151f03c91b15642c2dccb2f2674c08859224e5b52825cc2ad7504a2bc36839102114f70478f333c559231091e649c45849a360d724d0b07248c126e28972cc20499956b986d8ab4ac3cd4108d99e5383c8389e635cc089f2bc36c5592328229c3091b15e36836c22926604938770c248c408ab15e638559ee0e22363089311e21e3792318e2d48488b23e29c2049f9091164f99601f1e625e8d91f0a21c493096184af9532465049389f1564ac6b8f726422c4c92b1b67784087910f16654c9791f19435c9326e46c4ccab1962bc51d2b18e2d44ac91838a3e46c878771064bc991711261c88c8db24649c8f8cb2c242c3191b25622cac89f29d0309915b08f464db14e2bc658878613dc2bc7121a2b65e4999271ee43cf304c9e694854d0333c464798af14e438959192ac4651f08f1832bed48b514e21c4c85d0ab1ee798cf2f22968f8aa8ce14e878aab7a0c2c484c85d0f20296f2528d86788d90f2043901b9e61366b90324647c26d0f03717cc486d0ca1325384d9031035c48f86d1962ac2f10d24647c7118912c13ca08dda563bc6b8a731eaa886a724dc4139cc5)
(k 9 42 0xbc8b98d7065af240d0b18e2bc2824bc85885ae6bc9190ee094cf0228c75e440a8e051d195e4a79232564e49388a08ab78872ba0e44f89129caa975065a1633c4c87d072204869130a224491b12e29b505aa282a613295aaa4bc739b524e132918999133cc8c85392f1333cca78770814ac938a3a3225639c77a82a281849914529e678baa1221c9585108242c6708193b5d4c494119455491a6e1ee3429598919e19685a36044d715bc799531534ad552725e4c69197144e435cbc9613025054543423c409a1226196279710e6102868458021163293e2e8ab04d8d725e8996f0cf43c8c88c9ce28242c40a4e0835051b574c504c86255333c7b8ef1221145d1ce27c658ad16e31c558ccaba6746849c95d24651c568cb13e2dc638ab604bc93747c091a1a4bc658671743e840d5547c8c8db1560440e2ccaba6297933a43c53831122ac818a33c8b1c4338a70a2246308630ae1f44889f16e554350a389f1b642cb18b3082126488a384dd0f08251c6598a1449c8732a6244244478670ae0c223d0f0922658d0c54ad551743297918e67420c87aba2ac8696a19626421e12626ce709342d711e4e0818b0251c7983eb6200424c67b1264409673af20af24d2b11b216088338da28a42c918f72ac0c432c9317424c658c20e753c659476741e46510e2284187990b5146b8b728e195410830c2314638ab27632c5b8770ca2881f44c8830ee2dc65a8a1282e88315623cbc89333a1b42646116e1dc3282a06da8a55ca09710145599133a4ac328b70ee2bc9da320fa8f819c792d44f9bd36ae29611020f45682d21a63529))))
(br 192
(br 98
(br 74
(k 6 20 0x14e2fc67a363bc5ad1f2e263436d4d0ab0ee289551ae30e3dc8da1e21e378378a7a3629c6d933232819090a52825d4a28cf4341151304c91323e55444d3928e4a479a9a20c1e8871f436893)
(br 64
(k 7 20 0xf3099a3629a7b9961ee4aca2a8221e6788791b19e3b887a062361ee89a76236a983dd2b51c2668786d4dc2b69d9de2de43ce7133414264458599e627c528ab0c73dc778aa9ce4ac27ccb05991b33c6512b2bab68aa9ae8f877a9a43c8195734242ca3845ad68f88793b5843d94108f28226d131635b4087a9a8f89b714aa97d5744adbd1892958d067b521636347b8ba86929)
(br 48
(k 7 23 0x5f39caa90b27633c4793251c3e855cf316c54d0513b2165553718e1e6779090b19752c2634a095d10e8c90935c35c798c728e40ca69550ba1e6478a71661f51f0778d7266228f728e42408a8d8f62064ec8fa3221cb094506a0b43b8650de418739031b642ca38da14a8684d8d70da36c818cf0fa8788187b1de43c16cbf1ee33c3ea2611f2ac8d8f7116294cb)
(br 20
(k 7 27 0x44c73837a3e132b588b23636c7d2fa2946341e97d14a136aa9452565d48da0608a6585595e0fa0f344ca78de4649589f0995ac4597d14a35c1a8e623e2cc9d82e87d22c12c5386f1cc2982645b26c4da1e4cc298431662fc799092724ac778f723e0fa458d714a23e4bafe15635c6d8c71e63bca311923647c5590d39c578d49962083f8650c632c228ab0b4368368a213226c87)
(k 9 33 0xfa5045388b2965548598d2ea8297d05a2cca689b0a20fa0fa739061ac498146528ca3986200420c28a0633c40c4ec990221472648d9bd5acea88f8e727240d6d0994144b88b06713228c679371e635cab00220652851afa1fc3d8871532ba4998d11410ccb15e2d423c8f84f9160741e8b31ae136288cb15e0fa32c5788b2320b4b08970fe378570f621c28c932fa0de528010650fa2fc9b8cb1ce47c8d94d4a41cc0521a2e83e8731ae0fa2123391b07b4ac9486791b0fa45840ccf14e2cc4b8cb1ee2bca7a1e07333c578b31961ec798a324c5d21a31c3ccab0992d44a41d04a0f616d1748f9030f62ac639320fa6d9d527210f5b5052ba38a5296131a0151cc3dafa2283385a1160283e8e70b654c3d91b11640c264739b619e54c930731e644c5585b2066b8af1961782064ca261321f52923e2269c91b21a0fa55836c7d4ac1163eaa60ca6bafe1320b4264829161466d8c71565546790f31a4343d03e86f28e6792b07d36c114ab2fa0b4528d708f87b1163e8ab1ee39cbe8d714a17c9707d1fc3581956b40c2accb09924c5789607f26c5110426c5fc31c328de1ac5111f39c11442c6da12558554849451442d0848e62e91b02f0a320ca985d21613e398778f6298228ab0ce39c3792e126538558fa23c074871b41465293311e32c7987b05a51ca685d09633c4390914e1a83e826c264d71048688f174638af06f2cc1a833c990b428c970990822d4998c70fe25c5384b0021bce719616b1f4ab0678ba1bc658c721a4e47b17d1444186d06d21c07320c5788729a51c7b8b51442647d27c35c46c1cc5110e1bc2b8a314e4340089f174598cb18e3bc368558cf14c5a8948ab1de849263b84b89b01f08a163104538c71de36c31d5311923e7b93211f58cc399e0ba0151b1f40623e96a0f41a84d85a2942946503132c2acaf00214409b1446f1b449)))))
(k 9 27 0x4a879a6a114e28650b79ceb18d7099a36a2832a16226848998f340c12a8da1e1ce504a701aa6a51ca59570fa54c3296d36a29e54c9547c515a511f2825a8515754645141f44c8f30f50513309aa36739032125149190d08da3e8786b9de2e64ad4708fae65c43f98e14e51c9b0a71ae514778f321a46cbf10f0993cc6b92b0d7504998a70c70ca6d85991628284a162ea5144ad472da36c89852a3628e87a3223617e4a86520a21e6388d93621e5a90d1451ae8c8a3a12678aa84692a18e8790914a4144d8a09532aa29c99a564347144ac3d2e28c84aca51e6264228830fa29d1b11b1e643c898db21a23e9593b2169a9eed084145a90f58c414b0a1242c47ca51a54346d55d14d2c25b49d9712a62ac5a94112229c4cca337a2d64154b19eb782050516a6f467aae0b520ab1a060412644698e16a11a639a52aa23c8484792aa3b1a0db27657c5192b26477822cf313636d472deb694b4144a865a66266b094f1b52c221236cbc8cb2d64ed6d2d41020f50f53407d534cb12635cb594f2f24ecb09b542c294b6a1a2c28d83ea82132ae88f813256aba8d90516a2ba4f8d728e43416a1f55d06a35a4a85aa9a294468ab9321328da1e35638a2b50f14f54c5190521a3d87394f3466f4da97d4ad35020d1b0599333cc6d891a5632d0f11b42c43cd70cb07a2bc3688d1368c9261f440a8a1325c42cc6d90b2362e277a8a53410e22a6a0db20a4c85d12a0d43287a12a5a88288d6341b4ad29c1de4c95b43d1b21247cb190505a21e2e8a5a9e194a394326e0b313653d454cc194d70cba8a33ea790923251ca191a63446c812762ac2ccb513e07a414b09412e251487a1621e414ad33d29))
(br 206
(k 9 32 0x20ab790b18e4ecc493f2fa53c31d4126e54c1456121e69461236434ae83b8cb0311ce40d331221790e6498bf0ee19e7388d99643495809568453a06be95d2c21f414725432b4243c9791a2baaf846c8992642d730953423b8a396f39c10b4fd792f632c869132be585896a41663292216e2e64fc450a249c8c8870ab40c6386a11a2450510511920abc87a3082295e2f2da93951410b5c44094f28240c959755f4b503293b2fa6941688d29e6a46147c2ba35a16b092f2d61ee9d89dae253c244932fa256a3879b9262c2166b98e1092e24649791b6844886baba5f4e493f29eb788cb6aba9c508d9ee264af93721244c85b4a43c5d5051a5434c48738c725e51c5b8bf1de49cab92b21ea28a38b8b4a5cc9392b21e4145d5415b432c878b62162fc63a062ea2ba2fc959092165f5a147c6127252844c8588f14e31c0450f2a64dc8f8c26d4b69892b24641712946104a4e4ac8a719e11456a0a16a868f70fac683dc9992b28651c2557d694b594114e53cde8cf02a2648588288294114f114558c724c08a4999608abc83995e5744c91f27627c4ec99909322624be8ae846c9db4a50cf72dab896b29e504a294a0a28c2be84521a5744f84ae2865895843d450c48582506a27c4a80a3e8196a292a27c0c47b8fa2488483914e5048d86590b126a2852ae2434514650f4212b6b5a15d2fa5293b0b42ba195a51ce6b4858952fada88107baba2549b84921a5b485881584082228da2fa4245987f0fa2546b8e737a5ac538cf23242c8d08f94a424539332164640950d28253c3eb1a1792faa79190d60c43997b13e0d41687f2164144698d1442644095a948266a98f726e6249f94f3525c4ae90923451d611a143c684c705a26e0f3635052560b42538a0cf44c2350b5141e8218da0d42ac7391f5f42888116a46d55)
(br 72
(k 7 22 0x7b94a116559470eaaf2858598f61b65a90235c318ef1e636c4f88d04419e308b61744c93b1d529c1506516a20c4c88111a1b40e87124c998678651269e83083139c282528b52ba22c21630a3e51caa89f26a1fc24ca71022349993d32c1562d44c8ba94a25c151164cc9f8f7232234d288121a4f58d1a1156828ad)
(br 24
(br 98
(br 60
(k 9 27 0x399b61ce36c9b11b14e5b4b598740c174259130d614c2b91b21a1c4678c60db1ae424990ee074c708f14e33cb50fa6d8ef07e12c6b8b52163cc3184f0be15c3b85103a4184187a0d423c650e718e52853a3e0a526c1e929072174a386f23e194358770e633cbf07999e5983788f32c11e6b91f08f23e6788308f206598ef0cf2fc2cd2b06a1f45391614a57884833c3b0cf23cbf8c71e61a82e81a044208050cf1942bc37aa65741c88310315e4a45fcf30d499e8d8830ae19e258a6aa62e255d611532c2c6847a7231a9b844c8d90b1ae39d4d2a6584c717f23e4249c9535b4450328ce3cc4189b2a635c6382ea66408678c704523c358bf9362269c82281a14e41833c4554c114f32564c833c5d06729c458ef1ae42c379091062044c8ee132aa81ae4dccf25615c5983b8ce1327381f06a3bc3289995e2e88310f2d4ae83a04b1746795518e1e81191949184b5c41e92f256424b68812522cc858517140e8352ea584aa9454f42bc8189b16639c858db0b322c1ccf329493)
(br 73
(k 8 32 0x10223e204738ab2fa09c1f8470ae459050ef0e2528c721243c0b6204710dc0284586b8de1020d92b03a0ba298350458ca5585287a1781c45d12c0a887844d090d743c7128e4141e838933146798204d74ac2045b1141944f0458ca4f8529060ba194b51a92c255419e35d9b23e42c5a815106175090654f42946f36a1469589b20619e206bfa9e0ca3b83887a23614a9491f22c1bc35d0904608aa089b09e0542e8c6464670d708d95639ca390f1de16c5285f11e4dc7100a1560a84098e08ea79190d718e294339361bc128278ee19e5a8378770742aa3888f0f431c832641bc390e648c8c90b0b647c778a32364c8b319627cd682521a2ac2b84720a14c378c706e2bc8497d1060d4228651441cca7)
(br 48
(k 7 24 0x878d723644c918ef1b6132116678ef21e2fc294678ab1ae4789b1b679816c991029584c8bf1361dc8308f0b32046b8632d628c4d86b94a2fc33c7d11b31c418419562d4b692b08329d03204478bf07a6345a87d29a414aa86f0ba08f22ccf09b51c638d720617e919711b61ee4f48f87711e51c998cf07a1bc2884b0ca8c847a1e106539ce0711564788b1ae1ae959190ee29ccb)
(k 9 30 0xab2044f8848599ee36ca52062d42045a99e13b2049b04f8b5204528250ce7384f48f13e26ccb07787120c3463285f204aa82d8d728e17c5183d2722e92b0408cf23e3287307a4f84f82f0be14a2045185d0968f82d1361cc6708114a658250cf06527c778f71ac3b8bf22c42439032cf707119c8f09e424294a30a340c23c208e61023b825071174204518cb0ba4f8558cf1361362068f8ca4645f87704a14a658389461ce2e85293e5548b0652d453c391bc5383b89b27248c979271564ac8f8bf0ef28c23d0f1060ee7b85198e14a3cc479ae0d62fc2fcab13628c5a8ab9b62ae418c740c24eb992b1ae4f42ad0d24643c8c81486f26c1747716f2fc5a89f05d0741c42539c4ec478a313e1e8a726448caf0ab0c71ee5c49f0ee2bc538bf1de08f32c578bf3cc2049483d0ce54c4191923e46c558452e2738a3893b1a29a8793928a1b6b883d10312c46cf70c71dc114a31994142ad1f1553bc798aa91f0ba5f9328791b25255c598ef14623c6582f06b27cb788daf251c578a09ee44c2ad1f0db29c29c8b14124e43c810ab40c27c7391b1565a8558db4256d0559ce43c43d4d1461e65987397e3bc23ccb0ee2bcda94513e5555d04909f1ce36c578cb0cb1148f0e420658c578771961067384dc992ae2cc6591b43c46cf31466c4d29610abb1a46c578baa696d09193eb88050ab4146643d6b426c554a69320e4318810ee514ab88d9ce0672825acf32cc42c8d9160a7264db1134e41e822a0a2bc1cc5146507244c6d8af07a4f8b58451025599e3e826c27c9923e20c8108a32c5a82295646c638bf1664245782505a0d40297107a28c51))))
(br 170
(k 6 20 0x1053cc8d92b166166408ba16e16842c0504131c8d2ba35da118442c5106596a4fcbe83524c8493d21626c288710fa22c0a88d14e30b1a0fa1c8ad)
(br 28
(k 8 28 0x11a13b23cf32121dccf08d3dc2b811ae296d2fa828c228a5381845f94f1ee13c452b229c2491a3e87736a6850f25615e129751024f4498a50932ea07d1de0fa738932354510218e5286d8a71de2dc3dcba98e2ac8f08d045294bf19415e3e9752b25349a9791562fc9593d0f321e4cca50f45e4156468cf17e4acbea0a5d49e8811262944b029c8d14a1e48481e5451ee564c893d4cc6535c9c8ad0cf14a29c9d91f2123dc658ab15e2fc5693527c2958d)
(br 154
(k 7 24 0x792d5a91a3294b793b1144586b05a504679bd2b229ca69754f4248510a51744f4578ae95a38818e5688a44c8691b092014538b5052175791a916a0a9290228f32061043b89b28ee293b2824ac4f9912b25347d00d6d414abe9790e21744f90d0921443e929094126309571ae32c579b520636c0281104a15c5589f27a29431c8d2de4ec2886a0c28285a93d0fa1329489317927a658948796445e4af15a5643d)
(br 86
(k 0 0 0x0)
(br 156
(k 1 0 0xa7)
(br 30
(k 7 29 0xde47c778e720a126638f315e264658bf09320c3dc8f9052da3c84993e52851049a522e8498c71e628c4f8bf2e247c8182949332c5aa161c48682e86118e264a796d0a2a287d03e9a55146b99e0528998ab4ec41929184578bf0e26648689f19ed087d6b42d54d1915640459ae328f3052528308e208a3e8515e4264102528b31046785d05227c2883508a1f4868716341742d4b68fa3581f43283513ea293d0878fa2bc6589313e174168b3414a7)
(br 18
(k 7 24 0x5f8828f31c42486b19e1f419e3e8638c2294028529aea284c93e0fa4182e94e144414035a36d09293626d429805184828af0ee25242c7d2f2a28490a220a1a8f72342649496a1a1266744d29c536a36c638831ae44c46c615c4685a90935e54514542c7b93b23e40c8d16a1c465)
(br 148
(k 8 27 0x16d16a132738d711b17118732cb6ae25285ab1ad280e93253cf705d4645b50d02e8ca538d2a3e1f414a498450938bab68a31320745c47d414356b8a166b4a08bca7a06d8d71e628c5b8cb17e5289914e27da515e1240a9ad0faae86387d5341262e8651063cc6b8d60f24144d9471ae4f45799e11b1162ac4f8610ca3e82e87d15636cb789f03a6d473867a0ab891905d0d41947707942c114cb29a16646ca551414a3290528a16831c9323e35c7990b15e2ac4f8a305a22c678b335a20ca690514457435c10f2dc6518e2fc918ef19612673891a0a21e57865b6a1ae52a8a644d69bd31a15e9e93b5c42ba32c5990b13253c358a719eb894127a7b8aeac25348d0cf03a434a093d2da2ac6b88d2fa29481)
(k 9 31 0xb7ae2d0822afa16e414ba95d234ab89919e26c3b8e706ad08229a91c4148028fa2040e851053b424cc5bce720614465514684739ee2f21f4a6b5a342414258811ee175b5087845684b51331ae2563cc179272265746b9ee4345d56d21e0e701505073a66a2863a0652814b44c8d94aba90537a33c538454ec0ee29c196469261968583c86a124388106328a72da6d4d08db09627c1aae2818328a207455c2d10226452a8a18e7b8478f734258541032c8d13e1ac8ca8a2ac248511ee5795929a9e85d44f41841850b27e46d7129e0cf39c65af266545073973206a289f4cc9d91a266528528f22bc0e83086a12429471035c8488b5d420883092074578452943c87d14e7b89e873a0a0744f85a0a55c4991712d44082204ed5d16a4f5a10ba33cbeaea5343e8a708a56482a3e0615d42ea5a83a1028282e9e620c6b8daaf20442481745590d0f6ba8530de20c4588113233c7114e16e2287d13e2347bb1a0be90f38a5b44593d185a11020bac6832a3e31a959092f21f4798d713e2341dc32c9323e57c818858226499471144096d35a1758d23e4ac829b515d5c53b13d6a4342236b89ee6345750b20a56499ade2265c48d8835e44ecf30f70745f4959052e235c4f435c93236bc959106d187b93e5289993d13231c5794d5140c72366d5711842e94d31a4ec2dcb51452644f94e0b88ae899ae27b8a70c726c0e85d37a4f46116ad08831026a44f816ae28c2bcaea05a88a3085d03a1c43e824c6119424d051054244ac8289913e2353b18d11a1744fa3e20aba8af2063580caa293713649933096414778b99ae42c79833a7639c579030b547cba89f33da5))))))))))
(br 87
(k 5 21 0x730fa4dc868c716e2ac1481106f0e4478d710627c0084906a2b4bc8a512a26a574da9552120a46d)
(br 198
(k 7 25 0x42c2055543c958d70ce20826541434f319e282b69792c25c5871741f50917d414638ab0726295d2ea5340883d06a2944a842c5291f12713c2896d2ae2aeb084c99e29c9521e1164253708f0e414e50495434638810411743147d0208ba828c212a94852c5748592b12640c991135044a8959415b41cc5d16d1f4cc8bea121027b9390b69025c44a9092062098a4dcb094d252228ad)
(k 9 42 0x8b06511421640c5b4b89196c48785107251c918f72826f48fafa4a84ca1230887b3227c2dc308da6445c5a121a1e65155d01ba8a1e802b5ae28290610d4da8c38655345e5750228cf3422dc4c937254e691f36a0a41a8f7212434ba95d35a1b5a9065017ae20caa28671844f88b352535050610b4314810390ab31416855a0a664ae91321246ce483d29aaa81ca6a023c4518487afa22c8d929392424cc90d0320a42495d12627c1e97536a4d4b52721b11b49d8cf05a124ab9ad07a4141a8652664ac539c13926a4c8989212664de9c52e24e4ba8952da554ad02267baea42cbe96d20648c8f90d21e16d5148f93b17d264c5212052408c22ea0d55d1091e65148d8670a647cae8110e45a90500d4c5212414ba8930523093b2da6648591f6d425529039c9d85b5d46121a40c8f8bc85c5c521220c4f82931485aba5b45e4b886320a664ba9c52360454513324c23c491714a4652725280cad099915646cc49132549d90323e3dc869612ba2523dc9984d87e2dc4a85315d26406139d715f49d8cb17118a4991f1065281cc650e48484ab7a0ca3cdad0a39295c43503289525224cd698a5749d90923eda88f8529eeba80c2daa8a5d4419ad23e29c678390b418462a0a2565a83b90212412aa287a2ba9c8254b31444e53704ca06aa9351352b4a688208211612626c9da1a11616c7312e42c35c554cf2041bc610670c224c8f11b29c5987b314368aa9962525b94d2ea2529a88d9292d4116628935e42049f0ca26a1a8ba1e643c4a88116a044da92b2721bc5584513212f26429c43cdb19e4ac28a67ae22e90b08a3124e4ab2c25e44143907a21e08820aba6b4c510627c7d))))))))
(br 76
(br 98
(br 115
(k 9 29 0x4ac5f416ca70ce3bc8b14a1ec5392f2525f8aaa4610e40a361bc25e9591b36c4ac15cf70e654c9b86f10e2fc459274649e88f09392b17e50c3c92f2ae868f723e4dc3193351c16a8d92e2de0c252d0d5c40731165551b1de6188d9b649849826d5546cc7061a56828434ae9b64f49991f4e40f21cc9b0fe53c938b5306204ab84f2664f423c1851b21a1272d49ea526184d98e27a4ba1e1de0bf55445a3651ccf08d8adac651ca709b2d426c5298e16a5f85283994e9593710f28e33897a0a818a190314e1cc679291de47c5f9ae19e2d43d8970ce4148f90d1162045f93e17e2768d92327a43ca092910a33cf30419b61061dca9820cf710d49c8d93336c53cef10f48d2b0db23c0ce6191f22c3dca711b2aa10c5390505e4e49187f2fc1b69191b14e4148787b887a3622ca78bf2a6959364dc23643cc324c48cbf86727c22c7788da5653c3dcbf24e2568f90508b21e3f9e621e3bc9391f13e4ac948f34f44641e50f12b56ca583b06b10c1cc9b0c261ca893f10a24c8f88b35cb707306b0fe959372863224184194a2dc1cc2995b0d64dcb985f11e1fc47c8b2867984287326c2d445a4e26e23e958a53dc49c8f85f11e0eeae89b2d6256a193718633c6712b55c5f819cf715b0c25444793b46c6792924e868aa88da564fc4d9b60c2b88d727a14e0fe4fd2b0492fca18b597954420d331812949b93b23e35c61a321064ad030311024f8868f34e4ab)
(br 129
(k 9 25 0x10f31c16d1b0c221433c7308798eb892718619ca886791619e31ca3157186a38ab8cf06daae6391e23e48c6392708c29467863a365149b8670cf30c6dac612646caa87734c1066388f0ce28cc187526c31c5448f1164dc699131ec2fc9192710234c51c8f11636cab9e618e43c5191f12644c798cf2764cca696b35c23c33c9387b1b6638732d630c0e631c31106414be94f2a21ec4796f4bc6f55510b19e30d1f0678ea30c698189b68d86383c88551cb587323e24e859ae18e18e8788c8d7184464cf23627a85a760bf1261f45198e1241d4850111fc31c8f0e647c9b89507530c69a4609319e1ec9d84da3228cc726629eb585d29a34c28e8ca8a49c33d1b1860ea1146193748c4dd051372aa6d882538878d730e20c8288b27e4eca39271023cc5a92f0932fd2b04192318e12c408620843d8f31b61343f88b13718e5a85f94617e2881cca730c9f0bf24e1dc44ccf26616319c2785294e10493849cc710c5a9331868f85fa6e12324e6393326e4d85f9162a64ed3f0cf14e6d88f8bf18633d1b12f5c431c1242693e8c8279e609624cb893b25e14e3ba5634cab)
(br 143
(k 8 27 0x5fa4e28c3f99b276559166b94714d4e44f98b2fa2a65286ba6e16e1566b8934a420cb50a315d0ea5acab07155c24d3910a20c4f87d16e2d4c70a30e620c13ccf13e16caba1e2166193311e2b64ec519de1863bc6b93709331c9994e116a791910f0a35cc43d0b23253c528ab1068d88790b23695841833a561dc5f8d730e27c4f55f2767b8574ab0ab2dca395526643c858a31264a52311b1462ac3188711e49c9984d10a1cc4088b082a5242ca983ba362da47891a665b89591b3bc55ca988717e42cd70a311e55c28d1b33c4a48593e0232ae3b893a0a13c6b9334dcf3)
(br 157
(k 8 29 0x1468794f11b5549e86d94e27c9c8d7043c538a336c7729e22d2b11b5aca38ef1874cc27a5585d1de4dd131e60a743c8591314a6984293d10e23c6d8a525629c7798625e36c99855c771a62d43e949186878879e62c68d8c0a9e3029583baa22d6828229094f5290479a630c6d89f2268c8778f348c1291de4f4a990512a3c90934c5a92b27a4a4a39050a622c338826d8830b523c3bd130cf1441dc5384b20a15c9e87d31c46c6988718615c2888f25644c9b1ae10f2361cc949491e40c55126e084438972946e48d8971c418e23c9ea265584f4ef2fe918878db28c1466d9231de4ad390ef3cc1a63c81e4d329d0b04ac2e8cf0c4a88854a40c51b1e644c8c831c315d428885956535810cf0c33bc8992b20a42c6b93d1363cc8124c21e699052464e428c4d94a14e858538d33dcaa87b8cf0f723cb50a72264f853a5623644caa9561b651cc312918e44c2d51b10f4f4ef0933cc5b)
(br 73
(k 9 31 0x10f2ae4bc698213cc829432a29492b12942433ca70f328ca983b87336c28a948a214e2d48f18e21e3bc8104788117e434c794343cc312b2ac5ac5597f07719e6d855d293cc4a509079aae20d412a617e4a4a30cf1b621e798534cc3ccaa963252a8a362962aa95a7a14a21e8d8e227e1dea985589735c5293721e3cd13063a522dc3bd51226062a38ab03135c4a5050772aa2fc8794942443c6d9472266788787310a4ac828d71562aea09e62a64ad3960419e2dc6ba1e1fc558c71860cf134b688328250c958c317e2945a87346c6988788a424a990526c1dc89a3216e9190b06b86d8c70964342795620c5b4a32b64aca086ba8e42d1312f2264d83891e2d42fcd312f29ca79330c746c61844c4d8772ae53c9491928e28c539b667833cd312a53c638859ae5dc828948cf1ae31cc7a9a18e33c2121a23c2d4bf0a225c8986794651c408c307904d26c8990527a35c479b633238885834c478c620c15c770c41094a16a25e6d897a569ca1e3824f42f8cf18e46c5f95315628c6196e17e16c9b9571a64e46d86f29e4bc28cab0b733c28cd720a42c204791161ae18ca505b23cf305748d73)
(k 9 32 0x2563cc1e63386d92b2668d89f12e2366784dc6b8ce3cca38a743c6387997e3b83cc36d0f2dc6395317e3e84dc4f92b2d61ec538c7306399335bc4a50514b23649c8793717e8488da3216e31c3ea2625636c7b8a5226698538679e661879a861b609b8c25f8db24e1b67b87994f33c20cc72868d8d313e4e429e29d1b084a385b91b46c5b8b533c535771ee256af9470b714e9787f10e07d2dc8112e1b64f88f0948cf19c4f88f28e4185398e2ea19ca509b50c34c210a39b633ca30d32fc33cc3026e9496e3b8c32862fc699e68784a5a52ea534aa88f18e084a094726e54c799ae1e63dcb789f1ae51c0db425a50832fc1f84d2d619ea295f29e29cb185b2668783ca5230ca182128286834d2941408a9203b8db4a4af94735629c4b8b511e1850f25e1b64bc5b8c388f1160f46d85325e34cf317e8d87990949c63815b46c611dca382120a2369494621e6182ba798a34a46195f2822529785fa362e22697d0b60eea79b52ea50d0d0428a72866e50f4f4899de16e9190b))))))
(br 123
(br 130
(k 7 20 0x4cc5f88124e4fca6a3e5048787996f2dc2fc9395353c3cd4b11f29c2bd3b28607f0e607d290ab2bc4884928a9b94d2568c88c94a5045b848a4e11e30894902286539b609b36d2317524656ca191f1ae0ab504baa56292569370c22465f94d42448c5f8a72f243cc70b71535b45394d26621e2b53b093214468db24e858948478492fcd3)
(br 186
(k 8 22 0x812d42c9231e61b44690b12b2acb523e0bf2d5130bf42c458f314917e69855a8a14a6b8c20ab294a70b527c31639c5a82d0ba1ccb784aa36294610b2434b71572f248c8f9c50931748589a1a10e222cda8b721626c169232a229c6b8c21b44698e0ee0ee47c269ab29a53c9596a27ce088d4ec47c4d84694d18e294679235458d04092a25cd69791222943988f0926ac9387713b1643695a03892a294398cf044af016a762de8f94315e204a285112639c5b86d11a534eaa7a2360a736c5698e23c6b813d1b2bc23649a661369585684da3631d13141091a3653c4f8cf26cbf11b47c2bc16c933cc0e68d8910bf44c4ec4192f24e678af0e74ac574d709336c52ca89e612617e89b161b699897841a768695633218e8991b14333c9392b24615a6d8bf42c75)
(br 154
(k 8 28 0x3788346c878579e60ab9b6d38f31562dc9311b50c4dd5b26e33c2bc6f2ae0de5689121e084538b516e8d94728649cbf02fcf32bd2316321e0dec3a7629a9e8798b711656c93a9e13b69cd313b4ac43c938c715a15a959ae087b0e6243a8db1e65dd493022bcda93b29a4f5c11574fc5750b0a294d03c14d5107b4f43cc6b93d1569d85753d504d58a0a562446986144c5741565f86f1de53414cd71262788715d27c1dd2f17d2dc2fcb515d55c4893b14e4f48792325653d1f)
(k 9 34 0x16d36c3a8ab1a6136858bfa46246c084da261b69584dafa5e48c863826c4a55d184a698d09b1562444f9291d436c5916d4ac33c8f12914d2ba478ab216424d30c08852fa2aca48c26344daf21364ac919ce15d6849b92b0825696a10931d3d04995a214d710b0752b4a7053aba1cebe96d31a524a688f15a16a9496ed281049b28ea88c6856a522885f446d490e63cc6b92b2122049d9b55f49b90d2be5b41486d0b2104b797914d524289092864ec778d74a42d425694a78558db28e27c418f319e7388d0ea4f4538ad2543e8308948c08971e62ae5745696a2ac9314e1567394d093425a51095246e55129e504bf09b13b5749197915d5f426d5111b23c8490b30234c899191340ea1888982b51b16f36c9b0db2ac4f8592d436c35cab4f44dc6d8e221e1e42c8ad1442fcf304293644c3a93d11e1cc7992a1f4af0a512b2dc1f44a82e89489b1414ac8687311e1157314f4f4b70456849c87999e2ae5289110b1e66b843cbf2166992621a23255cab27235c4794e36c36c48c858850db2ac5cca524ca38b72720ab3628c97127218cb38cf29a1f42dd4730242c4da26639b51571e64ac6d8ab25e48c55cb70c744c99aa211b20c46cb69b521a6852b26633c26cc72864dc938464b751c36d230bf29c9e891272136879ce026cbf14f24cb718e2fa5589146caf90d25e0954905ba5242c6787727a2fca493e2361793cd510fe4dca78a70d6091a5204295a364d84d8de0952345397b2564cc49a7a1362fc479161366384994a29e21eb99b626626e899ae05936c6388f2f248c4f8d706244c9ea3212a2522083d0fa1c46793713e5449c95609488a22c8cb8a5f41f48f04212b2266646b862604379366d424939246232a88711532529e8a712b36c094151343125c44d434af51410644ca786f58d1f))))
(br 103
(br 90
(k 8 26 0x41a1e898c305323c558ba8c744d5b1565bc999b622cc69512922bc43ca398d2b6204cb97d34c40d5702dd7332e4e51315e34c5598d2de54447a5e2e684857a4e10643c479330ce5449da3e232a788991f42c23e5b50b14624c9992734a51c6d9194a414d23d5546c4244251f39c1849491f216174268911ce50c3a9194dc4dc619031062a28590f0a228647c9b8212aa14448859134164418910f242c288db04a464879370926958d11f11b36c498ab102be84987f26e47c81a262169495a2322328988b2de1228d94324e28cef10b076236898899de50c47830d1b39c1844d51b40cbf)
(br 154
(k 9 28 0x5ac47cc316e29c6055d147504af94f06b83e98e8189b14e316b783a9262dd7311f4dc31c250ab20653c4d8a71b631caf09152c1d543081a3e798d305f85fae62e69ba3e134a18d328252cb7a160c34fc9b91f14e53c63a762aaa4831ca98ad03ab9aae1ae07d5050329a52c6d9571e65f4a4a4e22640d4515112a2fca09a524e2dc5394f28a5f4ab94943477946574d1987342504be84d0a62bc1d4f32f2054249631021cc6388f0c726c694ab9560db1d4605030e226c5786db423cc488972b4868a48b99e631c1dc3103cca31d44b97e1342516e8d834246ca727a5745f8911024dc2fca30c31745bca18a30ee2fc9f21a3a8a693d28e52ca196f12625c3f94902a1cc818d30a718446c9121abc83096e5150f057a1e47c15a3997b13e22d8121a4f4a79511de42d291810835cc40cbf18642c4fd3b0d70ab40d272921b626ca793b2bc31d470d721686856aae34c948939de1412ba6da361375441ccaf28e2dcb586125255c698a4a4e2b6a094f10342c2bd0d15d30c545bd09328c42c2fd2969447d3d3cc13c618c70f2134ab86195e34c2f263a7a09d98e1894e2ae6ec418ad5ac0c4bf1792dc1029487117455c5f97b1841850d43c45)
(k 9 29 0x8b1d4ab0c730c35caf14e2dc779091ce18e8594f1e617436ca38a986ba264a88198e53c848e71de13e5f81d4ab23c3cd3709ba3e31d0b103063a0618e859473423a94f07527d8d0c729e538a896e1362264a8f326e31c2ac832161f44245d14e226be8a9a9e42aaa00c4a798e22c3887317329e36caf1d41697d5544781365255531e3a92a5e4408539220ee1224dcbd84f09644c9b11e254a19560ee2549304a68416aaa5fc798872160ea2b8492c663c244ab2f25f4bf05d2b65ba3615e24c17e31c8f97927220c998ea40ca705398e4cc85b421269e97d0bf10b31cc317551c1d4db07527c46c810612dc2dc6186b12a2de47d1b15e1dc3e90a8784a94718e2fca18ef29239cab8a709509b30c5fa1e42ca78b72fa8688783092a35ca385d0a726c4785591b2fcbe83aa1a2dd270750998ea36c5b83093b6351b25e4f42aa8d9912261f42c84905a27cc688116e6b4a6aba1131d4a98ef14e4dc26cc7a362dcd085d1b36345fa1210a4bd4710342c13d2ac2e9572163a9490c246d2714718ebc97d21ad292908a2b62fc51c15e8191a5f4a685d17e898579ce29c0bf3cda716e2bcaa89146c1b631c3b8d715640c214b8a26d3881a7a14c4d11308e46c818a749c2bc8993e1e65546b94727aa882a289ae6604a49570af3cca393d252bd8a88af14ea78a3828ecc96724e1c430b8abc97525e0b4a8a1a17e85a8a28644c9d84a49546c478bf11631c9789e87536c9391f2a22ac44cd70c3244778a3a0612a4fa3208d8ce50c31c24c5b1e62c66d94711ca983987926c4bd510db2a626c9da1625c31c4ecdb11f20415c8f03251ca9b1e0922ac9512711e54c7f0af5e447c898bf4dc09a4b87b1021fc4a8471c47501a0741b63a8c31641e84b8412727143f95331a4f48f84b98e0841e84d0940ccaf2ba8ea6043c84122610f12f46ca98952323ab426340e83d69428891252114ad)))
(br 133
(k 9 26 0x949351291553cc5549b96f2a243d352ea46d1f10513c1dcc32825b84f8ea13f0b74a51f12926c2d93312925c1685baa6126528b793e1563a8c32365684982796715c4fcab1555dc5ba3e35ca38971291241dc67082a523f849a6e52cf307e434bf0d723648c958c32a24cc55a8a15612b5551f2140ee47cab2861cc4f8ad31c2dc25e47ca893728e4994f13e13c4888d10625c939335cc244ad29c35c25e6396f09e54c40873116498ab2261ae14e6387312e1f4b790947c9593f14646d3b01f41dce096e1cc9e8c35cc2fd5314a1bc5592327e498a313e1fcd3035ae64acb50b515647c2688329e26c9e8ad0ad1a620c4d88b156214268b546c9594724e1cc5dc538aa94146c91853a9e24ea28c5a7a1264387321e51cc311b54c4084f9ae0960bf28c55a462043c8b514a1dc2a6aa93623e2fcad0b195a93853ae217e308b7a8e0ce2fc4bc8f93726a2fcbc86f14653a1e13629d4301888791f0de1dc9b8821f4a690528a538ab16a10c48c7b07b12c3894124c1d416a3a97e5e4a29272868d8569ae63a0604990f2eab993f2b45188da4e28e35c5289325243c898a195a6387f0c72d421e818399ae57d8121a2dcdb)
(br 83
(br 48
(k 8 26 0x558339364f50f0ee0b1a8aa3a3211c8f94d02c92723e414411d4c727e18e3989191f2329b88792a8192b2524341b69f92b30e5444ed6313d50c2549aa1a7789d8db25684831d032fc20c53d551294acb890f1368d84ad0f11f46cb713d25228c4d8bf08512330c8697546c2153b14529428c7f11b36c36d0511b2ac43c55a067385188d88f10a4a48290923e49cc317543428c5b9b60e6818819564dd330514baa328191f2664ac559ae23618616e8294326e235290828a54a4bf2464f4478d715640cd3)
(k 9 28 0x978bf82290530c3e92726c9f9050ee47c5587326e14c959332323a86397e23e30c0c4ab17e5149593b25e4cd510c326e21c3788546c31c246a394d2b68295511e4bc9f9352366da062dc055986998ee48c15e26c428210fe25c9793f256bf90d23e43d4709113e0883bb8205912251c4d82d21a5d55108a0e63e9462b648c5152b27636c5587523e27c5fa520750c48c8b728a1148290f15647c51d29234e7051d512ae574b89412765ac3991f2561ce87a062acd701dc2684929a186134114bf514312765d4aa82504220ac6a1e544398ab13740cd30414c34ac9392f1b648ca897507546c24cbf04a2924288291e21e63843d350bf48c698252124bc5b91908a4144789198e4ad47036d1b0c4848d325e4d4618bf55416e1893311930d1f3bc0c70e618e8f8622bca393f1ce35c2c88f1d442822a8a1031d430cd30452fc0c4ef0c339c31c250c72141d4ad0420cca06639455542de47c498af35666cad98b05e1dc310b24cc958ef1ceba8b743c1563a94d04a31c148851de8c86da129e83b8ad1560ea46c7384b20a1dc23c6d8af1062c9290db35c0bcef07334c1642d9221222e82390a0ee1e4638ab15e1de5f8db0a42143c88a1894a25453447cab07529a1144d9030e6414e715d2669b861b4a13631cef10335c43cd30ab36c17524e8191931c849331a536c568b717e4ac40d1f1ae254a68d31cea380d681a3e1225588fa1e1cc36d2b1a635c47d274d42fc63a8a15611f1ae1d49aa0636c47d271034642c93931c5b90911f232778d31ce5353d12f10a20c8c8c30772fc3a9050e651c1cd232a21b620c919ce31c93861d0529a39c8c9513bc568d721263c58cab08da6a8f9374a441))
(br 73
(k 9 34 0x1a62bcaa84510229a44d510b751446ce714d2ac544db0c340c4653713b2a65685fd1b3cc1dd0f06b8e61ce6188784b23c39cab0e754c51c3ba1a3a89d90f0ef4dc738a32e62ad230d721e12c4888327654c3a9030b730c4d830c8111e4647389b083744828a31ae7785aa1a1ae6d83a8f32ac1ce6194a11e388c216e25c4d4828bd91e58c5185ba36294a585ba56878d71354344d53b1572562bd232a612a618698d718654c730a5464ab95b2de61c99a1e21a5b97129a544a994323221ea386194d4ac458d725e0af12c3b9531466989b8bf27620c5ba4609a8765fa361e634c5291e26a4a9de26e2b69588f25e35c1e90d08a1d45b4ef20446c7990f1021dc309b626a16e8d95621e20a6189511e50c9b8d71b60828a2bf95e57408d83ebf95e2288d97e2aca98878ea434e71052b434c878ad15643442971282574a691b12a848174da9ce2bc69807a479a630c9a8959b626aa78af12b28d0f10650c2589710f10f2544590921a5f87515a5aa5204515d4d46d9431ae4ac30a525d4aa87515a5344091303091e4a4899355bcc592f16e2fc4ccab2a615684a7a2661cca782b44b85695e20cd714a2aa5184f1220af1165597e4cc47a2648c4f4ef2321e68781565f8d72f62b4bc87321e4ec9a88512ab595d29a53c9e953232424a5a5229e54d2b07516b3824ac998752ea7994f252294bf93b46c24441894a1e61835d3727a534a987315e51c4088f15730c87a0608d9863a90f2d412a2dc569862949794724621e47861a524dc8c8be8b52ea114428a51464cca68bf272558f30ab18682895a7a1e66b9ce8f85f89b2762363bc9d9861ce3b8878e250c898aba062ae55821d571de48ca393f2964ecc190d0e21f4119192e65b4a194129e26c3bcc32e243c3d90613b15e4d95725e39ca98a315623cdb0e74e420c2ac7727a28ca794526a60ca088f0f63bc4289b35cc7)
(k 7 19 0xe24787313e0ec378971462049b840d8d27251c9f89f05b30c1d98e186b68b70b716a2b41d86717e7390f0ef4a430c5592f2b61bc5b8bf44c40cd713717e13e39cab09a316578ad1534f42da3b87324e27c3c8af0234d42788b27a53caea5217eba9e61532a27985a9ce4fc77879a52186878d729e4252b)))))))
(br 60
(br 98
(br 82
(k 9 30 0x1ae47c878711a617c5f9090ce14924cef09d9261bc949860312fc6992726622cb308b3dc1ae1c4932bc6d8ef1ce40c6b919116498188221261081895e1d41d8bf0d626cae98e1065b87b0fe2544b82fc950715bc30d050fe266799291161d44d81daa234cab90f26e53cb68638ca4f4a290b1c44246f17d41435c8b0bf1d41c4f30951163985c5091162b8258f60e2514c324c27a4243b8cd98642c6b9262764b9272be1ec3f82492a33b720ef4247b8db19639c798d728a438638ef1e61ac2d8db1a646c8185f24e18e458bf1863dc3bc9b9ce1ec4a87f12e21d430378d726c4b8650f61dcdc86bade14925c2b87720c598c70b79861544583908a0f6778b318eb58a490e09713619422887276b788353c414b70c319c810351164cc328750be0a44d8490933cc26c8116e2fc41033831c8d92f43c4ed1f2720ca738ef063a164ac868cb1b66b88324c24c9e90526e434d30932fc3106b8621d8104cb08a19c419490220848c8ae1ae32c9e9160ba938490832dc3d87f12e2544394e0de0a719c5f8e6414a38310ca1eca984b07350c29c3b1371fc4ad0d08731c29c4594317e6b839c6b8b70ca459e60c7062a186720428e3cd031ae4bc9d873a9216c19d0f0bf17429c638ee2dc2048990f18e0eca19192366593630959)
(br 130
(k 0 0 0x0)
(br 90
(k 9 32 0xe717e42c19c4187d1265b93657c9d849c9b30c2b86196606d8ce4985b8ba5386f0671ec2763d8511861746103f2524785384990667818e3083b11e4d8af12b24c8705b9064586781d8a20963d8852540ae8d87395e434090a70638621446193b15e4d8cf0de136438076258a70c4aa93719e0ce144c724c2084206724c5b8a391e144088410ca21c0e8850621744590239c9590b26e50c9991310a0821ab24c3e8630be51c5132c175492461fc8193b1ee1bc598d317e08a46cc326c938338c733c33c24cb70e615c378d324e1dc659571865782e83b9ce33c6392729c31c228c20b3136288d32921cc328a7106438738ef18e19c26c8726e478096498a219c1444918620cba87329223c95032c931664a867062074166498b71148188503717433c871a631c19e3398623c8143c33d3905f86219e0b333c410cf36c5f8830761742988791e4980c48b1b611e5998608f08f31c930ae3dd5308f04129c73a4e5642fc4d8a225665836c599363d831c9b21c10e6d8b318431c194cf20475)
(k 9 34 0xc30ef01846196e4da1e408570951bc30c670c31cc1cd031a61de2dcdb0a48530e251d0f27e19c698ef24e1dc2b9031fc0b32dc67a665643393b0ee7b85ba120fe33c7510935c6386184296e1dc970619367383582dc6390a10a4b83d0974ac799661dc228610e40ee31c1bc639361fc2cc830ce5241082092ea68fa0730ca24cb718649c8f92f23214c30c970de3bc849031a635c26ce717453c618570e65242e84b89b2046b8e721c3bc46cf307526c3090312a51c418db1ce1663e814ab235c3882088a4586181494cc359363dc8507233c698570de1ec0c4933cc1e8498951d4215090f34e4254830f351c6b8659b61b633c009092722285b92e136738308221c48f0c310347ca483911633c8483f12e1dc7397e0398a219c930de12a6187b0d61fc22c750220932aea786b01a1fc18a9a1cc511ae1263695d0ce4f49384b0520f46794909a1ec4585d15c1ac4a8920a24384d98e07516e1f4698872148491e25c16e1e6499270520a224cc31ae4f44ac750931bc24ccf0e725c850f61c82cc930520e630c9508522c4d84a99e12463882079a665b43a96b6e4248389864246582b96e4f44788a5781267390b214af8d70c62523e8872760ba266be89b1ce25e8189da16206a399e1de23c4387d28a18c3687730c4343d2b208210a4789704226c3b86d18e12a2b8638f64dc0d8f70c61f46714905d08799e498678de184a39192560ba1dcc310332c43cef1ee09e1d4e707503b24c8308f99e6b87b07521c85534184db047b724343d893114a7))))
(br 148
(br 90
(k 9 24 0x2fc2891f2160d5a168782888496136c2366d93314abe96d0a52e24655d3dc5fc95a3e658d598623e6783dca50c69266da7608b17e658c315e1b61949324e14a8f88f1d42166d859cdb19e2fcf718650c9193e2565f8419962bc9d8959b61b63a8b6b721874aca191953432d5d3dc9393712b47c42cc30db31c42ccf10b042c933dcb688b2be4fc8c9235cc2cd5721249c57859a3e30c9f6944ec13e7b90917d50c658b897e1969fb4a0428ba295a519e8c8bea6e48c6ad0f13b2bc43d1b34c0a79b654c6392326c15c956d45f88f11621e6191f0254479712fa8795110e434aeb6a658cf13e2fa27c8139c171424f70d34cc8c88515753443436d0f1a64acb68bea1227654c8c90d48c67b6a136938da94e21e6191f51c56811b43cb9aba15d42c6d91b5fd99029862d4818ab6084d086112a6249588792b584a390d37a0950a26586124e196418cf03123e49858d2b24633c9391f2a2434e70458b2254af11f0931449f28e065b7226c512b57d4d427c99895a9a4dc46cb31a630c46d3528e29a87895a3e2b549)
(br 132
(k 6 27 0x6c417e7b863a762bc17d4acf726e6587f0f747da529424c41a36362878d713eae9913125c44795723e204428cb28e43c6384d1ae43475093544108ad1ce1041d56d0fa2542894d)
(br 82
(k 9 29 0x2095e1b643d1b13e20c4394e15e45853a1a47c7986ba1606706746ca70db5ac43d1921a1de458f30d747c1ae18853893574a896b0d63cc45a165985f4208c711a49c8c91f0b2e689b31a82828a35d5d10626c4a81120a6c43287329c4596e2b432cad9372a251cab8af29250c27c4a9a615ec39270d33bcbf0bf0d329c938c723e20a778828d63ccc315109590f3dc41a5e54c458c324cc481b6beb528c86da4e1a69186993e21e6b848d0f3bc22cf30312e248d0510e0b31863ccc48f70b2b9a162e21ea8a362b099131aa7831c5f85913e1cc828970b64ec4388d8760312fd0b1b65386b8d650c4ac8b05930c26c110c33cc2905b49326e49c8c991312544b0b9a6349e97d19d10f15e1882ba1a4655d05247c35c938b703131c7b94542c0c4d88294145c5430a290b32c8f8d71de3ccbf1371e647c3390f2d630c829cd01a58c858d6da8858798d718e3bc5f8c3574c497119d4648290d1d40c4196b98d328e538adb421455f4c32ae236b093d04e47c2c2ad8ea332a886b02b8f30d61d46391f6a45332262414e8791f21a49cd881152411634c57afa30c59842c311ee2cc570d6624590c30f44a8ad4d424e619331a6514638999ee18645856a861662b59d2924087b86f14929cdc8414f32468f849a1a42c7f02cd3335c55c3728591b31657c4394b32c939230a746429cdb5144cc8510f52418ea49de18e3a86b90b22c31d3b0572922549191b1de2151f06d8859ae3bc6992729c328772c60eca19334143bd47053a1e31c4acef0ef51c1d94330c1fc6b8b73cc31c7b90d1a621c10b514cb29c8f97e18929c5f92b13b3cc55cf70a72dc5f51f4d461)
(k 9 28 0xb707f2bc29e229263523e9a52a207d544cc9a533a15ea281125c1659110527c9e882ac207d1ae32caf20a1fc308679052ccde9ad36a154ce93d13eb8832c248f753c8d8d30b21fc515330d413e2cd4f2fcc684f8bf1d41d4d699d2fa499b52c21dc7389f0a296627ccb3225c49e82890a4ecc6a9e19640819e23c611de49ca38831e622c1089f5f4288452326d473a6625c236998c4a9e4d48c86719647caf0498298850ce1ed1b0b30b343ccf1492dc2dd192daa284597e10ada91f21a0ae8587531a20846cf7232d292a11646c5998e2a211f20aa79330352157d0ea524e297127a5b42095a0ea15a458d31061fc9989311e6948d8b312e2dc2085990a28a2281ae468b71046591f1b6044af04221e2144990208a30815e299e612c8f8672162dc4f8fa15a56c408aa0932151921a1955d0b70ca25c3982105a114578ef10e34c0b22144d82105a5b88704a9330bccf0b72fc24c6543cd285785791a3383d0cf2166b88313e31c39c750b88c75150504536c5694e10b2b44b9a50ce1f4498bf10b1842faa288533a134329ad34a25c1696e07a53859a32232578d2b6a41429c4a8820c4c3))))
(br 168
(br 123
(k 8 19 0x56d1b16751d5514a2aa958aaa9e30e42ca6a8a2562368594e564574525554bc276aaa1222654cb98ad1e64ecac94f47c54c54cb548c574598a71ce1145b8a52a65644894f4f41845390b09f2660ea8494937261ca78a7a8e2e6858cf12323e32c8990b10218ed0a76aa82ccf310e44ca523446c295451b94acd695943419647c738f313eae8aea2651c9598916115e9d853a1a256a79572929a9834cca699921a0f43a96d32263427c9527a134ae94f35a56456a3228a36ca188faa64fc9a9552762fa918a1ada246b0884b122464d8999e6246979991a642d05)
(br 103
(k 8 26 0x15a5b95514e50c998b32a6534b189a9de8d8d70b551c554899571de3cd3711307d26c7383e8ee61d2f2349f8d726e63c5b9532b251cc49ad08a5347397d2140e43aa9e0ea2e6898ef42440c9b94f2be5cc4d51316e27c6ba162668282cca992625c39c8194e27c4290510510a3b87398e21654c9b8f312e568ab87988d94e20ca3957554ac93520a35d4f47c47c44cad1ce23e85a7a1e635c4d94d04212c1e85918619ca388311b29c29d0b20a3088da1a0a7186244999371de4792f23e31c3e9531752d48683aa364f51911308d8ca13e899224bc8584521a4f5450b315e2145b88328e4e45689f11b2d49e94530e11b2bc8f9372ea16ea285fa068989aa1a46495)
(k 9 30 0x22620a35d3b0e748c8187794d4ac79840d4d08f15a8288d16a2fc53cd713d1ae5b8e712326a1268290311e6588993357c3bd2b1131ce8d88d91318e9d85294f0ca2044293313e39c6b8cb1862dc56857aa6414f347c5f50d07395a514c689f2725545f8c71360c747d4711b424598619de236978a796b18e57cae8b526a4bc5b9551de424db1a651caa95d2765ac5793310634c738c317e21c108950e71043287315a8190923657c77a4610519c8f98d1165d4a693f10e4d4849331ce2dc618831a623c5a93d0e646caa8c228e4dcb18871222ccae96b10347c9995516e424979ae0b317e5fcb794f2aa34c9f98325e8d90311951c9ea562668694e11f31c47cb73321d447c8d2ba16e46c9193b2be20cc487508d27d551863625685b96a26e51c9988d9e653c31c8d8ad31a5b4a795547c46c8fabe2aa60c51d5f48c32c6391f2068288fa7a13e9d829cc735db90c706ba3e54cad226184498639b608b47c8d8452465b835c81aea2c6c1824d1f13e53c4193f1a6585051e64cc2fd1311b5145b94a0b347c5f85fa3630c9e8810e6488ad8db1a65a86224660c798d727646d0d05fa064cc6193516a17e9fa5623e24629e5f883256818d321236c5ba5e18653c4596f2c220c7992b2a64348d8b336a4cc3e8931a625c414b70ad1ae40cdb0d72a6489451350b)))
(br 158
(k 9 35 0x8533c638e70c728a22c8c9751961fc32d1f2bc13613e3783dc9f22c4b8531d4ad0c204d88b1264695d21235c7b8ef1660e4a29190311143098e5382048d08a4d43f82092611a6397514e5b861cd294e18e246dc8f32764655d2263728f82bad62b4088491a14d4389332b25d41cc29e20a06638af17e4e46b8b6a3e49c778e72be164958d315a18e4294e54c418939160e6899331e61888f8d2a666249a885a9e5d4810c71a142c699c536a6248787f1ce8494a032d0320453a161032949d9092864648998e0a23f8e710b47c29c9713b24c18e3a99e14aa994d30c1b95150b3122fc7b9592e233ca69752aa157574aa9894d45380d24418e568a99031032aea28e70c331c585091452fc6857503110f4ec958ef2ae47c6990923221c488e72be5394a14a5b94d10a3282160aa9a9472464644b83907530cc72da5c4465532b4a28451262dca6baa13e16e5386789f2ea598af08f8ea4245385b1225688489f16e29c309260ad1d42a88b0c22dca98454648f0cf047879a464bc2894f7144096151493861a161665f91923e186aa84cc618c2186228e7081514248af23222cb704d5b16e49f0c4902848ad08121224ca50d294a5b48f8cf15a23cac94d21232814a47c616e4679272324242094e5d495047953047cc32569a9552048c8baa121044b86c4c729c7512215a05393625cad09123c148ea18e328899ee2ba42ade24c2a8b708a5144d)
(br 58
(br 198
(k 9 33 0x15d0b8a668d8bf10247ca390b24e4dc104679b904154c29c612163dc678db28eb89b10ce24c2285751b10414b4a1246d47319b204694a994f08252ca39615bc9b863a725a899814e8daba23c428812fe6e4f715d33c0c547232d084cd1b5244bc8491f17ed6840b1203142c79ab22340766792b17e48c8f9470c710b33c7796125616a898cb08b16a6d867aa612636c4d8f719642c9195b46c33d090c41b65a88d0762fd890db05a966679022ae2d4610ad0cf204309861b616a6788d21c4cc2348b0ce564618813cd550c712b16a4d831cb517e4f8cc9062aa998554ad15c4244905a95a408598739362045688346c510678b512e5244f9890ae204478d705347c3bcc32b24ad552e239cb691934a2941965a8f3104104bf362488598410ce32c22c4d88f0db27c7396a13e10885986136638aaab210a26c618c71842cc5112b2041965a92216a5fa9a10b22643c2448f136584b31552bc076598cb15e24428a364641663097e2b4229b11ce4a825e5692b24e4f91907f47c42c639361045f84d95e1028d8478ef1ae36c658e70e621ca712e0cf31c4788729a204a482124c11933cbf89724e8d922062236858871221043987f2e2528258cf25415e23c3119642c0c4b317e254208531224681886d8ef0a25a8ac91a21c2d47314a25446c910822059d0310e729c478798fe1488f94928e42c2b8811e617c6d85910e1ce4685a99e20c36c8f08f0cb46c951857502bc3125614c4d91a0a4234b302239c0c45390a0b3234410a68b323c2892b0a626c20aea14eb68b6842216618188d8ada26c7b933294196538cf184294679551ce214148450c225ca689320448a0a01894e17c8988313623c408a510a39c308bf0a99ee6584f8cf0a426c294932922096a14e4cc950953cd0d)
(k 9 27 0x8f11b16a5388798e47c47cf311b18e61850d1b08431c538bf1361fc1ed4729414a538e62aa2ba498f32141b11ce2d4a75fcad0b325446c23495a3e4888d9032122d4a39611362b48caa615a31c4f9272362d44d96120416a9384089b44c79895266212a989110323c22c2b55347c23cbf05ad6f2cc578db1363cc4b88b0bf47c568ad84d95a61825d4b42455c555a54cd1b047d3b43c4f8ad28e2551933c46c22c1265aa36ae90f14e16a2366daaa11b2d59d19147c6645a90a2aa29c8d1912444a8554b52ce49cbb95f28e2c28995314a99853b122aaac89386baa639c67ada14e8291904992710e33c308955b439881424f719d4ecbf51c8d8832a644c7788f8baa9e598c3294554ba9e61ee84829cf736c4ec7b8d72a623c30d5521a50c8294d4cc4d44389329a414998c739c276322dc95f10e414c494a8585999e14e04d99e5390b23e23cc71032545f8f311b39c8d046aba4b84a84a92628814e26cae98e2cc8d11633c868c312a4f83dc555331160c46196633c738c720436c4d4ae94a0ce1cc930f71448686d91e12a0c48685d33caf0ae91f5d446cc310b14e3dca397e6944089aa6e54c5750d08d966a6830c3141406a53aaa11f0d5b912a48846ca72124cc8f85316639c5285708d1cc418aa91e082618aa8b21448c846a562048690a13e14c5c4c30d6194d098920a4644d89a1de0a1a9ad590933a12f5fd5d38254c919ee44c23265a3e27c2867b91f17e9386daea1b647c1d86f2725d44f93b2cc24ea38e709654c598bf196818879750853bc7388f13e4dc93895a3e99844c8d926aa836ccb23e49d0b09328e39c938268fe19c6398627e44c979531164cc8694710f27c419271de23c4dc2cd1b2060c247a3215e7b8a7a3e23e8588197e39ccf2d5b5))
(k 9 28 0x8520a1de47cae8db29c46cf7166d094512322ca50a739c4144eca54cc3dcf30a71666782a8b75540a6538b323c41822c28975236514b70b333c204599b61ee4d92a19e3dc4594f23e29a295752aa1362a8528ca5f86788788f2aa20c8294e61843c739032b647ca718620ca384d4d41fc2dc3f8b32860c4a513b26c424f709533c4ec6b92719e14a8f88788712a32cb08db16e48c33d1b6840c4c31034ac4194e1350b1844b8619222bc4f8408438cf057091144478812328285525e51cb89495f40485d5054243f95a05b92a35c7b90d07a11b3423dc3894a084288871021f4a695519e2dcc70a512c6841f4f31ae4cc95863aa61e67b8464f75144ad230f34d4b31030cf2cc53cf31ee29cbf04ecc70872fca52d61f4a68539b6316a79331a11ae3427996e2366184d42c2cc14c8120c6112e2444f8af24c1ee342539053561948f9031864ec188c705388c9ee6386596e1fc8184b0b23cc31c8b0f330c3cd332942dccf12b1a14cc188db2061e6328cf04785d18eaa8832144cca19ee5143dd352cc268c225c8589f15e245b504388d9261cca984649f0e7244878832a62bc3985333c3f8ba1046395d21a0ba4dc3bc6d8c310e0a55d50b1ce33c7b8ce0a5684450c718633c8692b2660c62e90603a3dc6790214e478528b22fa10b19e2296d14e6d4ba8baa1ec692a18d1024a85d14a0b4438574f72ea5349b03f05a4792b12c0ce20ccf18e1265b89b05d0b55518436c1b6638499ee55c9d87b95e22c8f89a2542c8ad1222e24349f0af13e244cf12b694184e708a2886391b0e623c879b10a757442c9b14a9a81362451b226524ae8410678a743c8c9130a747c2c84508720c611eec684785a4342368794a42c10b43ca519e1149c8ad13e63935724b5))))))
(br 72
(br 158
(k 8 27 0x3dd23046a4622c67a061d49d8ad1865d4559571966d4a0830d472464bc9d88f1ee33c6857528289820646a8a9580ce52a06504c591327e3dd2703bca5156234998f76e49793b2b233cb8975062226a0a32081ade22ca547c6c48797914ea682ad4d27647c409410879132bab794114e0a83aa1640cd09b915a695d516f0ab30c2ad3313448c89ad64ec299131e64fca59572be49c979411b61b6308d31ae3dcab0c314e378859232263994f0db18687819e6195640840d1322d350ab1794d49c9512e2664b585390b5140b25291626aa78a28a20f721e5ac7988b0a242d4d754428a2a660f75d5412544ac6b92f1333dca787ba3e3bc30d0f1135142ad415544645286790226c42cb31032325589730e0d740d511b63bca28aa8bf2de61ca294727e25c778a399e898d31ee28a47cb894d4cc97899a562aaa08818f748d53)
(br 168
(br 130
(k 7 20 0x292d89cd0ac8a739c7b89313650c9197635c0ad4ccf736c5f853ccf26614e8fa062a67987382fd1f09a4589b1a64ec514a7246246b78559b63bc2fd4f5ac20650c9194e2b52f0f72661de8f9532d615340ccf1b63e8bf2ec8f16b1fc4f8a7099956144e727623277a3e19c6994308748c40c2aa8f99e144698ef1f42b49329e246a28739b66182ad1f1ae54c9d89b1ee4cd0b0b313f30c47cef26e2ed13)
(br 154
(k 8 23 0x6b8b340c33c8f14e3388717630c5384d12e35cab08194a5685f96a53d1f28a1032de5d4a78b512e8fa561ae698db09b39c29c53d2326e868ef09d94f4ac39ca723e5e4f70cf0798735748188f28a51c8697e36c4ecba9ae1b64a8b50d734c27c30ccf2ec35c4d10319eb5881a5e2c67785593b3dd130f31ae6f46796329634c6d93b0ea1f4d697528a4dc5a8ef1eea484586796a2be67ac611a5d92319623ca716623e5584ed972ae57c9f9861342ec5f9551261445a95a16a8984d8bb23edd85f9a60ad14e5d8cb1866d847ca718634c268db42c3bc8fb9a2be2c68f9672fe1f4ab93f15d55447d0b22634c6dae60fa33c9784d02a2b44d83508339c2fcef3cc2d497855a3e1f4798c34ac16a3783b3dd1b)
(br 186
(k 8 25 0xf716b57c9da66574618a724686853ade624ac92f11323c5bd4d0ab33c4cc85a3e3621568fafa17628c558a739c29c0ea7b9563bc2e891a1a5f456a3221a44cb58671a62b4918db2160c2be87792632c435470539562fc77a562262e8e72d40f742c9796b27655c739a12ad55048d8b2323a91a1264ccbe8919ce4bc8590d196a286b945232564a38ef1a123c3b8ac9ce48c2fc51cd713e23c8c8478959567b92f1de30273afa624a508f93b1e626c569ce4fc978aeaaa53c8982fd5542c698db0af8ee7b85f8459e6062c685da664fc39d5523466caa8f33bc3dcc694517328a7995f1ce254978a7095302aa93f33c2faaf979266bf89783dd4d47ca7a568d84595535a5f47b9872665cc959772f251d49)
(k 9 29 0x23c46c9b17e32c26c7b8e730e156b592f28e1369d88711b33c2cc8d05aade36c3e8c328e3b88d97e1564bc85ad622c168cb34636cb98c311f4ec2fd233763dc0b53346ca38818db2e642c9d94744c40c6d8d71ee57c46d0b28e25e8988fa46408eaaa88f82cd2f28e6255526632e2154d35a56465d232e69b8778770ea2049d8ab29413b6ccaf96b10663c1757d06a26c7986790a8d885ade27c46ca535a51cac88fa46a78678e71231ce4bc5faba568a78338d31dc4ed0b15613e4d8ca0cb1ce7ba1a1ce57c23eb596f30eaa8aaa1615547c77a6651c4eda12461ee39d0d0b52364cca98bea9a40ca392314a4348529e6b52b11316f3bc4ccf721a8c84093b1de39c478559331864ec23c7d10b63c0debea6e36c4dd470ab4ac186308e748c51c89b321560544081a06a5aaaa0c2d88a3af21362045f90b54c869592326b45292a12f27e53c26c53867a667b8499231ce21cef46c6185393f1861f48d8ef4ac4cc498a3ad64bc77a262be5cc3dc5d1233bca7a1a14729c998f730e1f44ad4f081a8e61855a4619e77a3205399e27c3792314f3cc4390d19430ca4983256434d084394e52867a2614e5583792311a19e4987b0ba39c512fd45))))
(br 58
(br 198
(br 210
(k 7 20 0x39d1f10b3dca38bf534c492327e68452d592925c454c44d4d312684ac8a992b34e51c85a3e156918b794eaa8c394a464346a6a0a30e2ac99b622b25c57902ad0347c204cf0ab42c1f5195745546d9330bf312898a38f31b639d031133dc5cd2323241537)
(br 186
(k 9 23 0x1192562fc4351323e1ee47cab1593cc464e7099956828a0845a0a4088691f6644344356f49c1566591f42c39cab0c452cdb27e30e978f316630c9389d9412d63bcd09ab33c4bcbf2da1cebc8554f724e2fc53d8f42c2d6a68f32164fca79c52da2945f98947c6847bb3a11f5355b0e71334ed2346c4fc29e4fccf16648cb38cb14b2946d8f346c53d5b28e236a68c309daaa59c8291924e624b591f24662c1254d2ac5ad0d5cc09321a5fa364ac9f92f27662ca68a692f2d64ec479231ce49d4f2b251c282998f322630c6b8bf316534ac94724e3b85f8559ee32c2cd2311b44c6ba324143bd1f12f0cb39c6d93b24e11a918b5a2651c9992b0c21ee86adeab8a082d51b3dca790521610b504cb0ef5e446d270e70e746d5b08daaa52c5558711630cb587bab62f2a79231ae28293ae614d46cb692339a53d1f06718446c6d8cf20a4fc9d9410bf3dc8f1130778f733c898c31b615679a36282bf873a4e2e29587ba462f23cc919a147c62c6120aab94721aea84ec2d4771ce294538a7a3e14a5f9712aa26630c6792656d1b28e56549)
(k 8 23 0x2a6598399464dc2ec9f11f09319e10b1de6791f5acc48f746c95830c9311632cc48d744c39c8f9230ef44c7baa614f17e59a6e1ee2668993eaa8cf4dce731e51cacaaa1744786711632c6b8ef1ee27c3dc8d9665386188999e39c9586721614133c9d8b5a9a42c8f98946c39c678a70cf3bc4388590251c62d1307d23c1051913e11333d376d432c8991b3dcb50778d713623673830d1b2664eca704099e35cb30c348c43873a5627c82aaa715a10770e718659c7b91f26e1a133c8f8ee21c5392b29a8d8bf31ea482e646c53204da882a4e3422a61fc9f96f13e35c89aaa42d2b155236cc889847a3ec580ced0857554a497e2aaac84bd5538a49cae8cb48c40c998f7464ab01de99a36aa8d723249c5551320a14e1ce8d8f72ec3dc9509da36524818711462ac4d90b24e254cf36c0b3186828731b620491ada2568d9a12924cca78952941eeb88bf17139d0d)))
(br 208
(k 8 22 0x3dc3dd410f74cc429492ae246739270a347c6190303f9ae3bc3dce70e657c28c95a3e45844c8b2064788fa0a08f3dca715323e23c3299e1ee878868899ee4ac61886a661ee8f8ab163414504a70d740d6f11f20621aa388fa2630c1dccf19c2fc2d54b28622cbc99e50450c58d412ce738cb0a09ce998b9a463cc50424d633463cc5053b1734cc4d96713b286b891f3dc2e691ab6246d4aea0dea988529225e50426c28cbf39c5ac5996729c6582fccf3bc39d23077a666d87382cc9b33c5f8498e21661d8a71b67b87b92321d55133043aa628c6d94b55461a5617e33c458b516620652821ce72ac2fccb1b60bf33cf30e726c26c3b8db21e23e5d9860c347d2b0cf14a0d4388c395525e2acada826d4f74d51b)
(br 218
(k 9 23 0x2363dc6d9331662be87855a56266868378bf54c2ccd70539ee8c85aa8e14f42c559862a642cbb10b3cc4342ea4fca78a54353325e29c8586508795524cc193f14f42c658a30cf26c43cc313314e58cb6a328d88c9ae0b544c619021ae3dc5d91e32e2d5370bb1ae5587790f4ad3b62c3b9671963cc4788725644c408ab13f1b429e82a4e24e4f9471b62aa999370b335c1716dd0b1b651c6713f43d03097a1a1f4a98458f746c9b849886a1e1268d8c32d4176b78c31e62ac7b88ca4e53ccf03b9532768d9194cc16ab7a061535bc9388126e555a50f70bb18649c4089f1566794f21a51d3506197e829ce12e15553ca71464dc4649f0d72ac2d48294a10f1ce5fcaa93f2163dc2cc771e62ac52a3641440aea29ea3861a6a1862ec30d6f0bb2ac9f85296a29e3e879a8e14e5191e1375b458c57c7d554a597916a2965293910b1562cc528a736253c9c94b1b169462d4d16aae8a782ea9aba84d47b90365c8f0a7aba46c5a94d2725545357524c22cbaa8e2be3cc7394f1ae51c9c94b16a9797e14d46c156baad621c799350e72dac085590226ab78a593e294a39394ad1f)
(k 8 24 0x16f0f32828d97117535c46c999b623658c5397156cac826cab40c2de2cc538cb11f3bc47ca094b2268caea1ce6d847c79aea528d72b240c0f346d7523cbb11f22612e67aa602fce71362cc3b8cb2b68d88f0cf36cac8d75d4a992a0598a30b329c24cc31e63bc6594f1b68d96327e62cacaea8788ca8e17319e63c6d88f90f32ca3aea35c8195342c39c2ed2f2168686b8e717e254539b919e624a3a6e06a4288593f09b2169b88f8798ae818db1de2c626c778a719636ca193713e1763b9ce47cbf0ee57c8d8bb16654c4b92f0b98f346c4d89f2964fc9b9ce1c46d85d9de1ce17e8f8712066785a0cf46c0fe8f93f6645394b23c1dc898ad9ce2944f8cb0a747c2ec8f0f34fc2ecab12447c5f9ae216868baa8e04da365d87f1de36c36d0b1ae26e898af99e2b6a49471494352708fa16a784fc4989fa3e8d8659030f347d3708f51ca790d43d35))))
(br 48
(br 198
(k 8 23 0x1368d89b087254bb0955d454cd707a13433d0b0fe236174a70e732c2148d0678a2598428ce07b30c7d11323629c1d90b20a4985388291e35c89841097a369590b2ba528a9847a0ad287389306ba568586f1b640c8988f0854649189b19e558528ab28e35d37030ca50a529ca789b0d40e8811663bc1e84d0fa1442ea1a23611e7388d94f3bc338d310223e6788d93636a5d51906344c0ba67a161b654c61913163236408cb1cea6852956156126be89b144b511f2a62d4072678a72d6294950394640e84a8fa19e2e85385d41447d470f34342d4558504952940e87d20a1750b0b3234bf)
(k 9 24 0x1bc0e7144868538ba524bf10f53c5ecae8f729e8f817e2e88f29c1511f2cc29c4d0a71dd3510a4648690b0c644c8c8d71863bc598f30a736c7b8cb17436cab05d11915653c851260f42cc7d0e42147b88daf655c869490db53c214b30a71766592a10d30c2889305a3ba8a10b1ee126679475146d89510321c40cd70a30b43dce70a36d48f9a521a6b4650518db22642c678b30428a2498cb5149a91a19630c9b90311b42c32c7797617ea987b92735c2ac7ba262a640c859e617e2ad6b103266da853d335c44cc93b4a1ad312ba90b57c23c9ba8e1ae2fc7395f292574be8a4a6649c36c3b94729e5f45f95f24e7ba1a2da5d48c94f1ee8f824edca1639c8f88fa9e1ce7ba6a5282e8a493533c8990b02e90a39c3b93524c6d85f8b323433c9508d8ba538cb26c30c47824c7711e2eca50a226c694deae221e46d4d08d94e2ecba95326a1ec4785d1865355f0a7232678738c325411e3289b2acb519e42ac60d4829762544390b09b35c214cb0fa24e5a82e94e47c28c390d729424c6789510e36c5a8a53dc1dc8b03914a30c5243b95723e679660ee196538f310f35c6985391e2822d4299ee11aaa82e88f33c34a23c5394a3285da0ab989d8ef0a51267b8d72aa39c8f86191e10a798cba8a414174cf11a21c670b9832d1b3dc6b85391f42c2d51314c5cc2ccf717335c6509b1bc4387f08d0814145a83933cab14b23620a46ca59ee0fe9388f916216af869a8e1767389a8fa1535f48d885aaa51482a6610e4150f10f0e747cc3031a36414ef4ac2366045d8771569a85051b28e186218ef14e528529ee0baaa83b99e1ce3dc33a0a1264143b9a610b2945d8cf23e39c95040c87294b50c320a1948b2fda1))
(br 8
(k 7 23 0x8694505d9865284d0e430c8f8bf136858529ee5d426a3e82d2325381a92626a36af2084459550ca2d4828a093710b0a6528e718c4595f0a525e44cf30a547c6582689b0d48c9a529abc8bc8fa176aa8af96a1031ce5f4d095f23e2697529a4ecaa99725641452b6a14a5f8a31740a65291a06d0bf14a34c999861348c89b1161945aaf255881)
(k 9 39 0x61aea15aaf8f30ad574cc8510cf28c06f30c590da5f8710921f432c499192fe5642ec8f833cad1ce1f44b8a718634e1c89b0f68d80e6ae96aa9a6a16a2ec2ea1a0e72d48f84921a23cac9c50fa25c538ae87226ca4a6e0a27989a05386a32c4d6d442839d751942362eae2050d7519e268bb1061bc6187d1e65c46b8bf14417d2161fc3994e0b48691303a0bc2889f19e2fc390e21f44d88b2e22d43537a206da933232194ab036aea4a99d09a91f524189c517e2548997d2ba5c4ce919266d296d11b25e05d90b21d4f1265cc46ccf14f1944d94e19e898176be8728c831aa613e0ba619190c320cab87b10e1bc4a8a214e2ec679972920b4858498ee51819410a678ba3bc51a36126868adaae0ba6d83ba260ba8784f85a4644a9352cc1744382ea3226c168f32666581c8818e708c872b989b2160b4a4afa558bf5140b317419e25d5546c1a87f2465fc939750ce1ec658e753c8982ea5612e618398a71243b8499365a89191f0ee4f867aba05d14c81024c4093733cac92f24614c108e702aaa9710fe25c6b8a71165682765a9591b648c1a85390e0555524e19eba95d0ee2b48f04f96a33c144c329240c4587114e55829cab0ba18c8993b19e29e47c47ce71de619892b22563e87226829c518b315a39d1b17647ca39592da5749b8ab4640cb5d57d434d289563434c678e710e24c6d88c9564d41bc3e8ee2fc2557517552433a9a06790f1662ec9f96b46cae8c329e29286a6a34ca5886b4a06a8189a87d12a6750b027c354d51328e46499b5a11e5d458d3736a124c097108510222cab0ef555050bb0ab214598bf23451c21c79a3e51440c591de4bc5d8d313346caf91311f22646d0b10b3dc05946ca72264cca3aea14e23647d494d428a998778d72ec5398d2e251c7b887504a5))))))
(br 98
(br 90
(k 9 31 0x18719c419372a24cc3f91308340ccf054d2b534818ef19e0fccb8930418921140e8ee0778325b97610442826e3b92b6c4c08f728e4dcb6a9a2a6d0929714c49492b20a846c298c2d4811f184bb28e4dc8793325249cd49912b2a6981292a783dc7788f2da33c8d90324e8798910ab08249ce3028686daea0c09965b88199e5842d8e71262146d4510cf18d256a694310a248605b52364fc49b52504ac94906169453cb0aea16e36c738870aa57c658932523b8604b7554054415f40b721ec688f1de34c20903534738cf10f0878831964fc9b9831cec696d2468d9592e6584492ea10ad4929664226534948cf1de47d7d236292aaaa24a82d15b23e44c859030bb3bc5d08f8ce23c818cb28230c9492322642c5d92b1d433c8b0b707b8e70fa36c9b88f9de8d9436644593f0ce044c09510a612a61d1321a0962550f12b49c12a8799e25647c678c724e24c73a8e12621c598cf28e2dd2f0db19e43c639270be23c658c30ee3a8948191fc970e719636c2f86f11b25c3f81849795b2868d8832ec91865a2634c3dd0b206143106b998e25e2567390b17347c9b8d32064984999e1ee4fc9193758419c5d8960bb0be7386f0fa2cc7b84921632c9387f16121c869232060ce458831d42b27b8651ce40c2ec7723cab0cf0c3a5229e2b98f12b4bc3f9432ea40d0f1ce3bcbf8678c72563bc7b88b13740d1f11f06742d2717d1ce40cbfa46129216c0a1a1cea882dc7bae6254cb87f26e5f4558b9a0621e8f92744c9f)
(br 82
(k 9 24 0xca97a823791320616c878ef23e20cbb08a1862923cc8184739c7b90522647c7f13e12a21c3790f1e620c4f8711cc4b866c610225741f94327a26ca08a8a060c20a4cb08245854c11c0fc6519c611537545453d07f0ce938184671dc15591286a7826d6f1165d4a893d3229985586520a0099913311f0f623d6f0ce25c2ec4b8a4a66176308c732c30c9e9334ec12a2bae4a926642ed450e228eb68412c24ac9e9ce09992a584a293d2ba1044d86f00f1ad6f0e220c1854311e3324f49766c490738d723ecd8490e726c12c8f996104372619334ac32c22c6119c20a73a824f46e48fa0603952477151065136308770e21046f073a36a18574da9c554cea8452821dc9382a0046e5990ec22ca0825a165744cc0c23395328640c8b09230c47a3623616c7389b2060f80ceb78c23b86f0baa3e1dc47c478c26a4c69612828287993b2064145bd1f43c574a2a52c085b82d8309292764d97622633937033976598ab03b20c228c70e22824781f8b735223e1069d90313e339431a60ea50c2d8d303e114d499610d39c8191b24e23ed88179031de1d47386e0a6a982b1a61091618959)
(k 9 24 0x2d88f8e65583dad65642887133c5d92722623c2ac971de43c4f9590a240c2ec5b14c3385d8aa0e64ac7b88f1ae22806828aa21f4228c309f1cc4d8d70ab18435ccf2b29980a22993e3dc6b8db10625cac8750cea78698670920a48f8751fc32c4b89d9de34c938cf1e60ce8188d9862ecb30a7855996308de22632c29a42ccb2ae2268f95623e91865855a26868458ba21661861a9e23e4ac2e8d346d3327e54ca392f29e254298632761842e89b1ae818899de1864cd0f01eea088d98654cab2de13691959206be861a9e47c46d330de43c9e9ce06139c618d709b22c638be8bb46c8f8ef06143c87061a3e4348d99e11626c9191319643c778e729e0ee2ac9f0679366189f8e734246ca190f07e22cc48c21862f86b065d992ac3395939254440db10ab1840525591321e48c5313d13ca791e3a87b8564ab3cc378a096b13616cac92a40c658c706f43c69845a563bc4b8bb10f1de10e49c85893b3255c7792328244c4b9861de998f70678f74ccd327cb321421435cab06b9569987708b33c5449708590f66422cabaa231c3b9332cc21e61936023cbb214a39410853bcc31161ae22cab13311643c8191333c3bb020a60690508a1f49301ad0f32c8f95710d39c30c930bb0340ec972b219c0ce564f315926c9389f88b13e85847a3e1768d827c4d91b30d0f11b21647c6795926643c4988e11644c9996f2b224c868cf2d639cab08b13e3bc9721410a5995715623c2149ea2625ca895929210a868919ce26c6f05a10f58ca891b04220c3388a0f724ea68fa414b7)))
(br 90
(br 148
(k 9 24 0x4dcf70ea27c679430ca2baab865ada2aecf92704dcd32cc20d1f2861a64f9664999e2ac9b92314a4ec8f9ee1f43dcb714330c3dcc70498652ccdb0f719e1ee4f96d1864785d87b83096e87996b9828c8fa1e23c5d9ce29258443d6d51c58c8d93736c998d32c22dc3f867ab625425ccb1462950f24e16627e9da1621e4786da8e09f3dc6989516e23c6d94724e56cbb0be92a2ac4f99725e49c8d9ce2161ee5d8e718651d1f1dc13e54c9793f2de19627d7d3dcab857d0f52436d6d1861b642c9195328e1267b9092dc61d1f02292a5b43e9ce9589d8aea9e684c49913321ec698ae94a6944ed6d2fa50c14aae99610b53d1f1230e721a7b89fa1e958bfb5214a12b39c69824c950f634c3e96d0ba658a543c938cf286b0847c12a5ba1e68ca386b10a6586513e30c698cf535b515a09355c2dc9f9961eea889fac257ca387ba7616c5751f10b31c9386650b33c52ca79ce19630c6787baae5cc32ce71874ac4acd346c5cc5f461a562b46594f2a2a48c390b08f39c6592b38a8686991f24e57ca48ab0bb27c8d8cf5ad35)
(br 48
(k 9 27 0x8f1461dc868ef1372cc9989db0e7b824cf726e2d88525e48c618cb25629a4d49b9a615d3dd1f1b60ee7387b90e2925548993726a51816d7551c26a67a1609546d4f1131de28e7ba1a166194a51b92c2534be94f0db32c73b6aa887396340c4cc584cf1768789a92315628c818e703dd1321e498aa94639c3a85d9de3b81085b946088329571ce40c9aa8619e2b62acb3226d48678e751c24ccb0518b3584658521611067b92f24e51c778fa17643ca38831ee8f851a160b35f46592f0650ee8990b23e0f4e28452540e70857d2aa19e24c43cd31ce42d3517d23e39c4790f1942ec2d0fa21e2e80bcab1d45f49aa8e0ba4288782990f33c6d8cb16651ae621e2ec2cc65295a10898e70b747c3792a1ec2dc8304a8ee7793712b21c228958fe23e40c3f8db42c6385d99623e21e5b84aa264dc858c70673bc3d81e99607a3588506221e4cc8588a1334ac4b03a16e3bc8f90b2ba40c3d8c720c5341124c26e49ccf1760f4638ef03a1156103b9062e8b98c703a174228ab10605d24c771de5985d8c314733c2ecb308720c5f4ab08a47839c8d90b11e2366788d8fa11e1e8c09de36ae292a07433c5d08aa7833ca31de1463b8c70220ee558cb2ea1fc28cbb07d0bc4183b8b253c3bd2b2163a84388f2958d)
(br 58
(br 198
(k 9 28 0x27c61903055d0327d4f1ce36c3581494a1ee33c2310632c25c33c771f41ddc515710646da51552ac5183429d89f5548786da9a434b59472da10a2792734a5642ad2358413c28d9742c1dc1f4db19639c206aa8c71ee0db1f4ad8c71dc105c51ce32c5508f30c216ba94a0ee1f4630479ee32c7383e99e2ecab5cc1ac15691a1232c27d131b640c8d84787f1ee23815a1619647c6395922c28c632b4664cf1b65454d38a51c639533021f42eaaba9223c53d8315a04446da121a48cdc959067aae4ccbd89f11e6bc7799921a39c9f93729e5aca99892b21f56111f19644c9b8ef2c207d424cf3325456d0ad5740a256847cf75cc9b8771de53c8582091f029ac21dc7d07d42c47d4f13c6e4818e71963dc33d4f0a6a3632c3f94f36c5cd7f31e2669194718e276b08a888db32d0aaeaa92610637219c2c88f53cb68cb0ee27636c858f7176106678ab13329e6589e053372c18ab0a5b50cf1ee1ee0fa25c458499812cccf0f732d551462945849f0c748c27e659ce123584ef0cf53c39c85a4e435410e72a636cba8519de08b2ac4286d9661265d85915a27c529ee4352b)
(k 9 28 0xc1897a1e504b99a90f719e19c7b96625c998c321a28ca382f1b64992324e2763dd1f0639664784188f23e778359ce23e3dccb0778f712646c651ce32c47c2916c1ee3b8cf1b639c6589230243c875d421e2c2cc8ee14c2494726608f44c5990f04125cf718148c1066787710e23c4f8cb08f39cad55431c56813d3b11342cf70ca276ab8baa5630c23e8d9ce19eb58baa8e5649182797528c46cae90b26e584a3a9a16123c599de05daea8d8a7aaa42c95a5e05592b3dc4faaa434918a32b22267788d9cece813cad216a98bf89b92b5540eeaa9de5356d0ab8ef46ca38cb0f731c6250d2a6564a693724639cdb54415ab181892611e8d8e726622d03123095956a88d09ce36c8792712733c53d0b03240c7f06796607f27cc30652ec1dcdb10313c47c4794a11e5585350328c51c4f91f16c166a790a23e7388fa5628e36c0ac872162ac3bc971ee0fa638a795d23e4cd3711f39c9314f25686836c3dd331f45982797633c8583e8b327e81827b42aa89390f23e48c5292b1262167b8819b630c868c720c3dc898ab1ce47c63996da88790926e584c4855b0629aad92719e2b22eac09991b15848485d90f24650d6d11b36c46c849ee09eaa808a87862126214248a313eb180ce87862238b9b72524aaaba25e4ecef0ad8aea46604b69592de51c97b323bc54d1f55c47c3b8fed089391f42c2e6919592ba5353303b8925cc338af95525684937725a5))
(k 7 22 0xfe7b93f13e4dc9785932e3bc9a95f14d26e4348d92b4ec42d73216b999b28e4249791b3220c4ab94921a664ce96d2fa6789a9ce0f44ecaf94d2564fc518db29246c24d2f2463bc42d1f02f39d7512b17f19e31c4a863ac2898b09462fa778779ce63c12cbf99631e479375542ba7b8359ce19e47c22889a6a2a64ac4f9cebe8ba9461ce9d87304536cad0bf83e47d4f))))
(br 82
(br 123
(k 8 27 0xb7084a3e21c85ade43c3895f32c4f87b2463cc4197603b1092dccb1cc47c27c3b2cc1cc32c3b2b447c8995711e504c700ecbb47c3700b2848e61856f1145746986b22c47c7f0db23e4f48794123621e46c918f31161d4558e64ace718b0cb23e1048d9131660ecc5ade0aa1648b2141ae45a7611a0c420884865976214a2a7a0e21065d8b60cb2ec4b08b1fc694ba87211a116428d62564dc3788f19673822c1ba7a0e2429051d41042aeba8e74f54117513d1bc49047c8b4f422c4b0d61fc1cb561ce4f5270b30cb114770b31410ee23c6992a4145b88d02ba3e3286f184670851ce99811a9d9532be4349e95712e8492926a1142ec8b1092be31c8509b51469465966226be859a661fc46c8792339c1969d95321a5f4d389eabe414429295054313329e0de8590f07243559)
(k 9 24 0x27640c5bd0f0db49c978ab12e16f214b718e2ae16610a569164cc4791b12e20a7383f9562ae638ef1968f86b88b00432c34c45895a066b8b7252a0827c7f0d646c4585d54131d430429ae16c6d8cb26a15a558622b212e1fc3391f18e8583b0cb50c32c3123634c778e730c19614647c9e98e0fc6b27621432c568ab2824348294726e4bc9388f0763a9572923bc738d342428e286919ce47c5d53311b23e1d8af9472763cc7710921442427ce72c28290d0d2a9255c6b91f4a413661a8a28623673a6a1064a4638b311f3bc6b8d31bc07661a0639c778c318e4a48297d2ba848849061bc5990b1a63cc818d719c4bc8d92313360c8688528a21c2269a94556c50d0b1434ec94a8218e35c7790f21231a73881a3e23e9980e90a28ae282469dac2514af88525247db553c3bc2b4e713e0c2514851431ce4d91610943c4ed6123e54ca28b791f21e8188595d4a4ab8ba9031754ec4592321247d134f447c87887a864a46946726a414ab88f9e644ca394106f40c2dcd309493328285903226414d711b22631c20c671664a48b32c35c40d2309f20a22d1f1e639c7783aa1e214a490d564bb))
(br 86
(br 210
(k 8 37 0x61aea62c8f8c70c4af9536c44d48186788a50c97b322baac8b0baa004b69890c347c5d93d1b635c30d030c343c979532ae26acc873a8e14c33c450fe2c2ea8849ee564750c342da110b0341e84d475064212d08921bc42581135254ce8c0a92292e48849892b26044248b55442485049a1248d8d0ba9091ae6b4a194725642cc595331a215a14ccbe839d6d27e524938db17548ce49572b24d5050a308fb426187f01a14c3786d1a122cc495939252465)
(br 50
(k 8 22 0xd71ce33d090a317619e619530c4216b683253c11630cac90f16e35da120614c3f83d0da114bea661094a46f10a13f44c47c44d09414d7186bd8bfaba15d27c9ba062bac8885a52266238214d72769788fa9e20a9186ba560628d848cd399129e21cbf8d72565f57539c42c91913236674d695d11654cf754413e146aeb42664a095309a644c495933a53c228852fae282aec092329243d09282564268f729e4cc3a91b18657412325647c849895d551064ea856d29715c90a0a262765d92303743c6650b1095448f96f0a61bc3f9894f442495)
(br 130
(k 8 23 0x25219e14649cd71ce19e87a1210933c738a1a5255c9592721e27cce9554cc6c45bd090451b63b95310f35c2592715140c188c709b1bc226848aa8e66789a02b86d09a19639ca4a661bc93a5219647c9585a1494246712b21ccc826b1abe8a8aea126aa82693e7b809a49a12144ac8670da5d849a12c9a6655c959c537a5b4639592aaa995f29e10e93822b1a12618849b420fe5181896e27c8b09f909134168bb1160e44786d0ce31c73831129115410d72263cc24e8f93e43c2ece71b6113424cf04926e54ca8873a129989195330e33cb09272b2544f708593e36cd88c6916a786e56d0ab5d4189c533a5641908b4d41ce3cd6d2d6674424ab1b64cd290c70e724c6799d1ee53c9988a3a839c53d091ce47c6592611eb78658e720623aa219ca1899a925540e5590cf1441ec498a3176458acb8a1614a52b0410870e46f1096657d2ae22662d410cf1d485)
(k 9 31 0x23c3139c49d0b27a2828598659c4395712339c6b818a764fc979471814ccc4a06062899c90a61bc246738d704b3dc46c5318e246b78278de1af4cc1918353c48d8925e51c31d592aea8830c85a82226d0818a3628ec08b98a61bd9900c4676c50f1d4be83d055842d4129e46ccf1762542ed331ee18ec091f1d4490c311f03233ccc849a764bca08999ee22cc48618f742c188ea074214a882884f8ea2fea89161dc3783789233c27e3a8010623dc89ade23e40c858c719e6189a0f44cc1d85a024a265041eea8a460c55d3129e81c43786b0a217c208a0b4214cc48ea1dc678190721766181d07a3384dc752be1fc125410620ea7b8a99164f4116498c313e57d1f28e4bc2ed2b03b0b419e8d9131ce4dc7b8772563386391f1ee54c61a460f719e3a86731230cd091f1268582a06f2ae7443b8cf1d49d92f43c0623a9373925bc24843a360e4678a08de3928590f11f53c504c307a065c5075254acaaa0349484510b1130e746c35d0b0de23c2068593e49c6384797608a39c7f09f1133424f4452161ec9392b3dc8b07a2160c8a892a216248cf16f11f19e818518ee22c44c4792b19ca189319619e9484396e2a233c8f8cb39c39c42cc723643c398b72ec0fe4d88f0e656442c9f12423eac84513f50cf330c39c1d52313d44ca3895a165244f4cb0fe0624984527ea0a6a18912327644cc48836348d823cbb07f32c6b831ca39ee43c97a265048d84f8f722667aea0f739d4308989b10e27c3f92f2562d86d0e72ac419231662546584cc3914c9312319661847c9f2e626c5d8871ee22c498a0a7630c5d46d28633d0b09e8da6e4c094926e2545558d236e48ea0f4624850dca16704af823d7d1265ac8d8e72467045190a1ee9d89527a0546782d031d132862c2958ea2768d92303a8f719ed69a142c39d6f0ab624aaaea0f55125211509))))
(br 38
(k 0 0 0x0)
(br 70
(br 93
(k 8 27 0x42a122ad7d0b64ac5450b6e40a829136215090952ae598c20934247706350928ea49816b413616ea792b2a65843b9b52554d2b21090a4544555741552de4a91b0295845bd5d1265643ba66d088482d29a574c689b1c442c2ad091042120a551342828634856944cc6505351410aaa9160855544ab8a0851666254512a47c498ab13658484a522060aa4a4554b331e1c41850b06158c2143134a6c432887a8a99867073aaa6843b91f10a84845a0a664acb5209f146194a1aa222c4d9a92c21846f1551560aa92b154610520c20a867a06714950ee2aa828410ca1c54108f9233120aa39cc48c20aaccaaa49c8785eca388f37a3dca789f18e39c338290e2aaa120aa3785905a16f2a2684c49913324bc6392316f1bc0ec8b13343cac867554150856949486513309b22d454f442ca991325646c5188312a41535)
(k 9 25 0x9315507d184738a4a0a33c9b0f30e43381f49318e1dc678136498cf0ee62447aaa3e8aaa88710f719c32cd70151ac1f481877196a08828290961c449a120c2229562121361f4d290b23e4141c96e3281e6518cf24c778f72161dc3788f13653c95024d550b74cd5135227a8482b93631c32cd709528c2592e041a8a26d0f26a21e2a8d49ae25447c8295646c84a520533dc28ccf16443c5189e95612c458c71ae4ac7f05541c9263e82dc655142c8850fe1264a824c7d11e214a30971461fc3788b32c26ccf27c46c43c5bc254798a31855102a5655502269494814ca787f1541c92b2829a8a78818fea289b1291dc1bc33c612860b2949590e24288592910a26ce29a11563dc8488a0fa2aa19e3e8aaa9e0546108a26c3b959252c684ed5526a2142288b08b4a44186124c0a2459332b250c4cc931132667b8858955041044282892a84849aea9e82527b9c5372674b09892ea25ca088b51443da1216664da95110b19e8191b27647c848ca1ee47c196a28311de43c2499931a21ea49614a454509414b3))
(br 158
(k 7 21 0x1552822ae4ccba9b1584185a52d65444cd5308a4d443c998e724e21cba81968594621e5d8e758439d531632ccc315316e30d4f2c2ea93b13e2146996f1b650c9f8e71534cc665a511f42c214d0a1e4bc959274242ec6d8b7554659ee332a99753425b50947c4cda51334fc44d6b26a216619030c333c54ce71134bc186eaa4e2824d523151114ab10f4a443d45)
(k 9 30 0x19e5d4878cb12e4ac6b8f713e07340c40d4f0b63bc4b8f71960be26c9f061206498ea1751d5a50610dc0de146998c23dcd289f12e5b94503909310358c99aaa599c528a0b67b82aa3e1e66580d10669432db50b71bc042ba8ca1332dd510e636c738c20724b83793ebe85b8184a496639c5189f21613665afa5b41ea521461b6418a333c6b8cb246136738aa96e34c7b889933684c496d21a5140a20aa9988daeac692928a3dc2d80d0e7342328d35f428c8186ba162cca6aa20ea4cc266c6a36d68ad95721e434ba8cb1ce40caa91f31ae282a8a6aea2ddb514d0ea166aab4a3085b92e3624f97615727627ec694918d5d4610f739c1bccb206434cc88f8850f732c7383096e684a281266b8831552cc398939763088185223e635b11235bc054490d750cacafa1ce3dd294ccab07b81ee4b8ea28cb321e39d550cb4a4184b735a3e85d95b1133dc9390b0b712933c5d92753d350b72a21ee0672147b8cb206124b30b35b43dcb7332624b08530fa5442dc595145f51f31a2289386784ba16879031ce20c77821a3e1461468f8ee13e398698432a239cc087399e3f84f8920fea78214cf12627c9b0cf20639c438f32ac29e8d87393644c26cf311b40c544ef0cf2ac43c779a65d849c5bac644c8d8972ccc30c32a214624656c48ce72ec544cb26e4bc93851a3e1968582ccdb35c2cc77883096184a98730e242c6b89b1961966d9ee3a83a91f1ce46c9184b8cb2567b99d03aac2714618d332e26c7392b2360fc6d923554ab0931966d48f9272925b88525211509))))))))))))))
(br 160
(br 64
(br 134
(br 149
(k 8 25 0x35c2144dc4f9ae58442d3f5945a86449f3cc27d810c557c6185b835c85a6e9f9430415fca591711717c45c4593e216c889fac2424b18a332c32428cf322435c449760bb214db13f14545d3b0f346c6996a6849a9451121b427cb704493e628438c218a2dd6f06286d2aa22ccb16e2243f13216e2f85b8c526e604aa88910e4d4a91920cb314c89352aa24c649ae1266d85a8c51b612a5b89f1ae324448a51fc27cb318154c07cbb3dc1ee1666b8911322a434cb7276b28c32a627e79a9e1ae17d3dca395528a0b524d2921627d7326a2aa42a5e0f328a594528d74fca78628ab106324528c31764591716e1763144484b1b651c4193e1ae978648bb1dc4b85492f46c25e558f313e13e46ca89811165dc9d97632c2d47995128a2953f05295627c9b88726a6045a8892863cc8d9552a41dc4da9e3245b9ee1ee5455311b57ce7)
(br 141
(k 8 25 0xe70f33bc4ccb71921e6448739961de69869a6a28c0a54cca888f3bc798c91462ac5b92f0f31262dd5b12f53c4bd470e748c5dc58d5112e9a86d8f32cc4ec6489b3062dc3bd2f44c45ccb2ec24c698629e655c9d8cb1ce9b84b92f0b74dd0b24c598ab1ce4dc1c89b302112798950b513358422865136254c08c242c268798755442663aa921a41d45d8b521455d4704cb4244cc8a6a51428c5b99217626a73aca0675949a9520b56c4308a912e544b29491566299e16a25e314b29172a222c1dd330c254cb30612ec1a45d912156c882ad3344c20c5d94732c33c5d8379964d813d3739c2aab297d1522d458d9532219689a6a16a5941dcab1765f497a921352d4a296528e2944a8c931a53c3bca91ceb086788328a594a88ab13625e628db1532c6658629de2640ee77891136528739929d88992f2dcf7)
(br 154
(k 5 17 0x2163dc5d9965bca38a199e564c095f0cb3cc2c2a394326e77854a5e53cb489baae524594e7)
(br 145
(k 7 22 0x14f16e2149b13e5fcab8ab1365d93e2a41fd3f1862d45b95539c2947132c478b30c54dc3cd2f16f25e22ca885313e2cc9f93711e5188ba2616a2cc519de2c63cc598bb196424aba6613e2ecdb16134c1923147994526e4fc998ef26c39cb713b34cab91322432d0b)
(k 9 29 0x8984a53b55c4a4f728a2dcb08cb35d3b1aeab8991921ae498db1862ec5184c89518a948aa8c92dc3dc648bb0fe28c890ab5142267b90b1462d45d8c351c314698b51132dc599454bc32c9b0db50c55d6f4cc6a44a59518a2444f909044a5e698c928e544388c32aa514a9a9e02c66b9565544f9ee2165b88998a15264a6630ca7a7e35242c518b71922ec61824cb536c4fd9709326c6998110b4a42dd570caa5259894a9e678a284989509126c35c710610ec35c598b51dcb3a6627c5956113b50c3384fa524289793315b0658b34a4f712f35ca78b765433d552a2514f31571363cc4487d15233c4bcb29512ae25c9313365c1554bc932da584b395f28654ca5b2a1929f899961152554648c31332ecb6a7653c5a49988710a30d293bc42c2ac598c516e0cf2dcb18b316a314cb87713655c2249f19224513157555331634ec44c69a5e25235d4f0f73bc094afaab8b1a661d49d9592d25b4ae95528a1c5953cd370208c510a5a52f39ca484486998a08b32cd7122324a386b99e0cf53cb297626e42897889aaeaa855c5aa522ae979ce19e0ba55d0b2ca9d84ed2f10b595450f314f39c6b9131965b4389452760f34bd0b2a6324a3a961662ec53d3b30234cab8ab9de29ea28d4aca44c659ee16f4bc9493f29631452a9231a1aea5b220893523dc7989119250d9518d0b7aaa57cb3b022aa196caaba3a8b18315812ba6753b2ee4a59105db1a6c4548ba136674a4afa3523284d90b15224450cd31ee64c6593b5942dd570911551435243898f1d4618a914a2aa1eeb1aca4a4a38890f728e628699490c532c22cb31631cca39ae12a0ee4f96e1ee64ae60cb26c799932fe60432da9192555454cd17)))))
(br 137
(br 130
(k 8 24 0x12b27e858bb2c628c9f9ae62ca29031a69789791e56c4491b10311b594cf1814d409b33c48aca55c308c549c35c5cccf5443528597324e57c45c7111e4bc449031a655c65a661126746293e19e24ca29de25e1ae8589d98e54cc08cb0cb1b69b897a0646c46c8199e1225a4308a516693ada23645c18ae091714a5b44d8aa98e2094f1966c8dc8c50678529ae449b22acce93306b912b29810f324e53d5708918ad4815a678822689b88d1e6428b2852112778db1a611a514b688b2a24d4b48612366586b8448cb364998ef14634c67852976052568ee0c5104c72dc35c8595f037a36214cf2a63cc698cb17555c4995b2764d4a88428d327624caf9571b632d331dec8850d2727e32ca6852a6e27c778c72762ac598939572ca85877ab61f561)
(br 132
(k 9 29 0x31a50c77ac22c24989913e33c9d94f2ae1a69191724e4bc51cc714746c19446aa2ba94d02557335cab8ab98e19e5984a91e32c3dcab9174cc2c26ca4e0c958463baa14a9ba7a6041769e8b09ee33cce9692bad489e92b13e2b4a899d19233cc090a14a224328c90f76a4a68cf1ae14449afa0f716124c6790b196ba9a929a2141c96a1f43162ae1a633d8b5d53d09e8e2658ae9b2214a99a9236604be8b571431c7787d29e16630cd924634c65ada1672762c25d9ee324d78991121526791b286256c58b08f751c5853d055952264429ae1965f45aa2e2562d56d1170c93dcc71431b242c6d8a915633c6484c9ae46cb688949d6504996e07542c4dcf711a54c9192a12a4486b94616e5d8585733bc2ed3b23614d3bcdb05997324c4499e2466388b9860b099e3bc5591a3dc3a8cb16630c2092318e46cd92ca16e31c2e85b90a53c4492313e4c8a899222e1562149b9174cc2ec9518e2868d9232fa568a911b0ef1ee51cb398f22e4dd330b19de95849a461ee1c8b090a1b62eccb2d555)
(k 9 29 0x1876c467ac21615942a4ef3646985b8b33dc2ac7512b25449cc528e0ce10aa18c7a2e3dc62aae1573dc931732c22a495aaa0999651bc3088b18657469955256b091740c1333dd6132c2ae5fcbd98f4cc2ccef2d29d86b821481845976534b18d91ee62d27186b089915745c498cb1a6555991273165548ba4653c45d2f2a214715633d030d92646448521652c365231031dc48d610c55cc19c6c8972c22ed570ef2fe42cb494f19e63ca595d2c29d8cb12f0e2584930ef3dc40c7b92312f19d1718614f0c649d231964598e14b2fe9596b38a214a196d29a584638cf29e5549d9032ae5755315724e4cca88aeb361aed48979231b240c67849a6645c594895545a49f0c716e518859652665a4ad1335840d949c819332aab295224e40c9995111a254c68ad6c4634e08ccaca528b2ada1a63cc678951666f4d599930e54cc696d24655433d1734e53c34d4d27631c4ad511514bc5956109355c31527206caa6e13325e4fcd70ad3bc114f70fa244618388720fa7984d8c2234448308c9154554b2aa21334f49501bccf0f72ac9194712622c9b93f051923254ef13323463ac2244298c90bb0cf35c4b86f2164dc648f72242c2448f312e26c4589311a234a333623c9b9990c657c378b3156075550a21b42e8150411142696e1124c8679866c8bb9472664fc9b9690f75449790b2d44fc2365b87b99ebb89f18654c639232163cd911a6095ac27b9692a2664a597d31650ca994f28e27c9b91b246246638c332c4ac4aca395f26e34d1b0d948d8109913e0a3aaa8d94b33c585273224ac9983389f14a264bb95118e54cd711632c6983b9471ae9f8618cf53c2ad3740d35)))
(br 119
(k 9 28 0x2ca256a186b29a5146283590634c2cca288911e534468c52564ccbb14f1363e85245498a514468970d628c31469a562b4479e68d8c326e9493d09391e09316e45a5233c7b93b0a293e1acd320a0b64892309b46c4c88709488a21ca188f13e529370f314908510499a5226c4689116d5d49b8d72aa6a4a2869a0a2921489389310a25c459452369d9662362365d9052b4252599552766a41493d2a44dc264d358c5544d9922ae10a9392b28a39ca493b1494ccaa9752a658cc309b96650ca78a91ae4ac7988b2c662c698ad2fa2ea6655328a46c7145c5a84b8739291fc9d99d2da5846c8a488ba562cc478b52c229a829652ec45c8b0d71927b88ba9e2be5193f0a907393d07552561072a496333226c9e885594948a52ec3e85d9ae12a214b31335f4a78c693338a214ab92954c2cd050770f74ed2b0a514639ce28cf1ae53ca488d1666ca4e1262928b9a62da126829692fa9785989e96354d5505d92927a2645490512653cad8f72aa9d98e0d345c8292f2529b82cd6f22e2862a65b8c39ab33a234a1a92276af8db1ce9986caee29234d5712b4fc2cd4f0b715736c738c92a633d510d95b439c6ca4e56c5d52f0ad0d35545b89b1522944bcb34dc4ac39cbb35294a3684816158ce71665549b8a18b33644aa36724a3858d492867b9692a22aa3dc44b024bcc888d87d4ac4dc56d4325e51ca89495dc6988da8a30c6b95929e4f535)
(br 149
(k 9 27 0x4a53b06b2ecbe8b70be252498b30fe156a48599b227e658ba9ae4dc8285b92953c4a5534244252f18a4d4a29ee39d472ccf32a21d43ccd913262c628c915a17d4a52f0b71634a4e70d61362dc35862a6e16e4b8c915a53d3f28628c51c9f9960b74fca1a4e1664bcbb032c5f2ec9387392729e4bcb757c21cc31551ee3cca2a6a34c84a3636611a9386910e6a4ba9511b64ccc0963176424514cb1a630c49c5149baca20ab68c51962beaa9510934a4424425374ccd70cb1c453c9b9274d436435cd31e69786bb2220a9d85b846a8a5844a84ca1220a50ca509313f3646b95614a698a196a3249d84f97626e4fcc50d90d9515351052c249c9dae612a4d45a93b2aa152848a5176176a18d718a658aa9432fe56c9a94d2fa6a4b9a5e7b819c618d31525b484aca4eca195326a24ca392925e9ea1604d1b21764488d0e2a29910f7524a985b8d953caf93714f1768d82b5650c339c6c8cb2de57c57c999ae1ae58d4d0772d46454925e16546c9992f12ac684cce71ae5bca595329a58cc52d208222439d1b5b52904f1561aeaf97d2ca1553dc6b8fe2ca4f8caa522669b84f98646d0916f16f13e39cab153524cc9292d24bc27c949335949d8b2a6e5553d45c2cc938ad1324f449d3319628c9f8ab1861ce5d8b52464bd03)
(br 158
(k 9 33 0x17f2e631a8199b10358c4dac256442435d5762c4a5c518e06749d4b15951c35d4f126858d91ce2523dca396d2ea57c678d32066446293350c35c4a4f76543dd6f0d756c0b31063144c9293164ccd742c7395b1b65bca79034ec4ec859332ce19ca796f1ee3645992920697835c81b325b4c695b25e544b18e72669b85fcf710b4dccb07ba4e47885aa612742c358d927650c6989f1ee20626e7b94328eb29951ce24e478c948c42c738d316e5dca38c51ee4cc40c73ac6aa89ba921612528588d08a34c979511ee5bca98e732a7989984795318e4dc62d6f4ecb694b2520bb35c4788a252938939ee53c2959900c4a51222b45484d18e3642948b26e49d955646ac738aeb0e176308aea8e3dc645590d9664574f30f316ea6854aaa6283cc8b1ae24ec39591b232852dc114d53c645272b22b2644a52143429d9232b253c5288f1b25b4938999ee4a43dc6998a4dc950d715739c979b118e574d087b94a4a4255270d76a430d992da52c85a12524b481aea59694a44796f34256435ccf276316424569914cc4a4e72062527b86999920691821cc751c5fd37133555650d713b11633cab0b324e3384cd0330c15693b3217650ce705d9ae84884a163dc35cd317353c24e5d826cbb19e81844a163dca598e1763cc7b94348c1ae998c732c59c3629d94912ebf9571e631c7b9032965b4b994329ea9aea8b82ed551925fc798c32ce2dc2066b8b349c678d31ee5dd35)
(k 9 30 0xb681c4449e6828aa98e28e6d9a915a28c515330f315a978314f32ae50ca29532665649d99e49c24e5b422465a522b24cd171165689718a236a39450d497d28ace8ab25e4ec4b8cb12a5545a87122e79a161e61b4ca96515232a569551ce14a628b5266b080fa738f327655c338d92c219e458c70d92cc3f9294146593f24eb185b91748c45c799511961b632cab9512764cd290c74bc49d2328e58caa8799ce4f8678ad2445b4b19a61633cca7945112236a38951322944895913e12293882ac22d4919ee324584554569b135a6a4a19652fa5dcc59811a642d1b1b749d3514d2ba5b4d498114624c659570ad19650c59969382166939a91b628c584f34a4b19950a54fca888ba8a252978594a89430e6858f32ae24c978e24d4739332aa6b816e51c33cad0f7244245a9414be8b546c5bd2725234c4a4d731a5a5490cf4ec7388f10b32c4b8a911a2dc0e63a89a154309510ad2155511b58c42c9f0cf51c57c671b231a414d709332a22e8592a11b42cd311b4bc26665a461669382cd553dc584b697d16d255290e71ae2a4c910b2950913506ba4e32c8da1615aa38aaa4634c2a4e72662d503))))))
(br 72
(br 134
(br 123
(k 9 35 0x2e62be659970bf0ab1d4529631522ec4396f24d650d217e3b8b192a54c538b28fe0fe4282fc174b30be29c4387f0d21dd651522545d9531ac6d94f13f4ec17e558db55436cb517f27c13221c974d46a45f865976a3a562162964fcb79963cca78b29b64ed950753429785cc4ed2f2ec5f9351524481b55512a2d49f8cb0cb4cca28684bb224554572be3264cc6593f276b289945c2d69984fa8a54c4cd7f14e674ca93516a2eca792f17e2257902ac5aa668992f28a2fc9a99555c2c605f95636c97ae6208970b61ac43854992634214891952d467d3508951c2ac4bcbb1c52b2f2738aba920e710e4fcbe87d2e22643a88516a959492ae45ca592f17931a99a320328da0e4bf0e72ec318418bb1dc778b295513257c704a74ec2565290a15628a53a5e25e998648a50725484289baae2be14f24cf322e4cd65042a9e44ca2aaa32cb314f14a1569daa617e2ac659471b60ab5e42ad515149993b1366b45497d0d42ac3789b1552fc548b32541e6b18bb1565dc2ec9b1662b6a2a6a1494d4a796d08f26a1948c956294b50126bc89a55c294892560e40e9a12d41e86d0fa06d554c7919322264750756045e4479960658ea1cc4789713629c418871326e41e81d06a2ac6d955634bcada0ea14a389913025dc1d53b2aa5e46daca0ee3bd33017ebc86a18c611124ed4513325626c9d88916a2ec5992a09558d356551b)
(k 8 27 0x388cb4fc5988b14e36cd59871a614a8c9234cc34cb51135446191b0a90c35e4e70538538a330c24d232362361fcb30a29268ca6653cef05a94e448b98294b9877186698f34cca393523246c45c1bd1b39c4787993b29239c9f1b654465d3b14558c6b91317322c4a8652ca26cb38b28a2236b79434cca7849a3225e218e70b2aae5bca7aa223222d47099a2e9c83b8e72b259ca194729e9a9de06f39c2088b0fe14f21cdb16620c10d2f26644c478d348cbb0a30e708b48c659651922945597630c4b8ef29219c3bd3f12f44c9b91922e35c699952fc0f65f8b309993f08250c4ba2e6588b8ce14a5189597652c14e699160934fd511371ad2fc9da360bf34d4f0bf0cb4dc5aa8e226ab89d97314610a598774bc2569994711614f294bb17e1a6658bf9334dc4b852aa613732ccf8a914e1fc4d92b17e264a788b0bb24d9517352c5fc97aae6b89786ba5646d350cb0cb105230bb36d0b))
(br 141
(k 9 29 0x286998f706b19b2869d96d54493899af22a6b1849d434ac33c4cd5716d4ec959492cc53c294bf11e4ec9f89997651c9389918634c818478bb0fa7383393b1ce1dc478c30d229a4a99e2fa2ec4d51448c598c92fa6649585a9261b665899a2611e7386db165458d039c959b62acf711e54c5d4a289b17634cc58b311e998c315129e91873a7e126678b1a5e28a2952703bc2d544a29334ec0fa48cf726633c7392730219e9db1a2a256d0365432c9b15a2cc5186915632c60457d552fc818d34dc4793f0bf1131b224ccf51c36d330bf1ee32cbb04497e34d2b0cf1ee40d490b313736c7b8c31a655c6592b10ebb86c8b304393f19219c732ae678bb03b3dc2b8490d9254479de1de1267b8ab12a30c798d325e4b8365371eea285d89517e1666787511e48c9f9471322ac65857c5589b3dc4ca6e34c818c329c1b27787b9964ac8194a0bf1cc28a398b51462b5371862f25286d9562c6bb8654af8871765d4a9ac650cc097f2ee51d2b0ae17e3588f39c5e47b9a12fa52ca995717651ca295d2565d489a4e0a999e56c93a2640c4a949645350bf0ad12617e5389b1522065583b97614e6c84650318415a9b94726a6455716552429256a6626a458899866786ca560e622c538a513b2565d89913714a6c81cca31f46d85d89219e4acab0cf1564ecc891e1124ec6c9524cc1b295986738598e70b30da13c4189724e29c428bb2ac5289910e0b34dccf1b614e2a49a8bf57c5548f1374cc16667a5e5dc2c6b983b11249c9786f28e2944789928655c8ca9e4ecf709999e698364634a515a554bf24e4ec24d2f27e4cc4786f19e34ca3a2e828828166799265f95710a2b4214cf16d40ca1882a4e34c8b8b527632d0b)
(br 85
(k 9 29 0x9b84f46bac63899d3b26a50b28a17324c9a93b31a8289e9b252d2b0de23c2fd5f0714fcab84fd2b4cc4f85f8389ee25e6b94349c49c9e98b14e23cbe9772ce50caf9576441e69baf236c1273dd3d0852ea7987d316554a184589f25e4ecd72fa4dc5b54519626627c3f9033324dc1669ea5e5f4918931363dca29a61ee5556327e8b859827a428d942c7b90324e514bea2e4d4414bf1b66781d4b295924e714328a516a5b48294519e8ba7209788ba668293d2ca2166988b62c919270b3139554f70cf17e3dc9ea6e19e4a89e9391ee27aa99912145a89787ba6e34cc089fa6649d3507125648c939a925e5d8328a536420a1c9395142725986c97e28c939330932ec6185d9b616a414cf123266c88d313f32c4bc3dd914d432c9792718d4dc55c9393735c4aa7a15524cab8cf0cf62ca2b5220a2b49e8598a545c2ecd712a4286792740c41099a7a1b25f94b2ce4fc5a89b9ee1034f5270f732c61852a2e26aa9af232210a2685d8e216ae09270f7674b689f0d256c214cf19142c309792063657d44c554595392667382564cc599962eab99ee1ee55c133184369b65e4cb2baa2849a0a15926e7ba7a30c5f89ea061ee7385f9762ae2d4958b798b2da2b5794bc15133d134ec1869e8cf49c4dc5f457cd71ce5145c50308b575330f71ce9395b2562d482a2e24e2ae7ba460db1161bc9e8950c23243517507433d370352d43e824c829ee44c678698cf40c23ce71d440d7d635191051050b363c429590ca27a6495b3425e44bc498cb27ec5a2e27ab29430bb39c2daba9e622e9b8db16a22e819552fa4d549)
(br 155
(k 8 27 0xd72944f8ca1ec5189328e324aa842d270827985953d4cc415491de2c6738899b634c44c415031a69789e87d266664538ef1ce544c094922e5f52b1131b23dd3910313d195231176543dc40d331ce36c6989517e17e44882b1a4ac414ad0ad17ea387ba7a8c86c89ca2e42c2ccf70db23ccb06b8990ce22c9795a22e4b90314e27c7791928a48c7b8a51a627626638957232266818829b22caa496639c1b65699611919e8990522e1ce8187b94a5f8e61175549f8310ce34c8192728e524bc8f711e29cca96a0f735c4b96f28a1249f8db19655c698b514e1ee858ef1ce524938cf4d45542cd272664bcab93f2a234c649230d90ca2149d88920a2646d85f93e27652a261922b5171352d43648b82cd2b24e829511034bc3dd2310b2b45a8d35b419e938d31ce24d792921ae2fc24c54533324a493b10a19e5a8898e72b4a3a321262ca8194d1034cc248650b349c33cad10a3829d9490cf55c3dd194f457)
(k 9 27 0x6592b0cf3dca78a91b655c738f322e26693817677917464938f30fa44844a162fc4ada105d33ab285f9b20ef5ccab8cb1b645c73a462da48c8ba722a62fc5995f186364798738a52ba58c4cd051195151716f55c1ce8c98b226918abaaa26685844d1933c2a248c858d95154f11325648d3f0f722eb2845905524226a8a8613e2668c93d29e50d3b12311a1dc59d1715520a256c6aa628c50d332a24fc67a722d47309593302ccc94cc22cbb2ae19c2ecb7a4e2fd1906542c44d63246a289190565469891aaa2d4a494340c3dc858a327e34c6794726640ca892710b15220a59a2648cbca5e35cad8db1ce2fca18b51334ec338d30ca9ce9193d0775d47b8cb4642de938d32764154f1194bcb29551e61162767b8e708b28a4fd030bb14eb28a9a0a2dea7899aaa4bc3dcf32868b89993d1ee2a42f8ad1962d4aa96525e0894ccb2a0a898b293332239ca89432de29c3bc6596f2a24cd234e449c97832d7527e2d452a2e40cb29552faa488195b2aa54c829330ef22ca893f2866c91e21624653c9fa2651cb295720629c679a92f24bc23c528f7514515271ce52535)))))
(br 32
(br 108
(br 137
(k 9 26 0x15518e1846187d2362dcbe9451d48d8c737a6b4a896931a114a290a594654de95118e4dcb2a6a1441685d322e0905091aaa163644ab08b18e428aaaa62ca5555d0c710a4bdd90c32ba85848d912fa16c2699d266ba88492a12a9a8215654dc33c7b92f27e2bc4a9513325d4be9955141d51b0f718e46ca28f35b410a2fc639352ac2d94f1365b49b91b20630d052641846b96d1756448194a0ad1d4c905bb825b416e7989318e264819474146483494a18e3089515a4d4a904c8ad10a6382bca532255831ca98cf0e6555c12a42a85292a0b41a535165322634450368ad665d90d7324254b326e9e856854cd71cc5b51b1962a65d8c508d93242c3b82107a1b43e8693325b8a90c517449c99923272c884dd993422ec818cf414414c8ba215518a4c9050b44dc33d1b0ba6b45b98d2fa35cb296d0fa2ecba992175322324734f427a9b9392941ae4dc3194a48c649910a233c3687d16d1742b4850aa42c8495523619e4e4528ea1ae9a98e14a35d4522414a638548b71552fc5682a4f742c528959962362be449de1ee798184952cd35034a4e51c2e8892764acd7127166554378850ab48c9daa6081a6aaa9431ae184b699d4dc254c306b92a2fc679271de51c6391b0aa2245b8452fa174b283a992848b3852912a287d0d70ab1525942e85514a3787d10a2b41f48906f0cf4cc228ae1ee48c9b89717632ca389da66458c31de31d3910b4156102acb38de5f4c588b276b285298e46cec854a0a1443a87d12a2ca674a793320a5d4cca8a2146186121231465)
(k 9 33 0x13724e5b56f12e2fcaf8af16e30cbf8cf1ee3cc1d51b0b30b096e2cc638cb14e2bc5fa36604b18a541446c3aa5e53c585090ad1271364d4f314a32c5391227a3dcce90550c3cc28a4d51b26c6785289229c3cd0b10532c46d2f0895b48193d145195470f364439c830f32ec424a19ae0b394328e8189d9ae32c40d331c13cca6899aa64dd3d0ea1ae8291b28a8b89988b9e69c8ce88baca4f44dc9518626e67879a4626e7b95d29a22eca88b9ce6442654f0994148d9454a45943a93525220cc688d9e635c4dca51ee49cbaa920554249ad27a59d6324e9aa6e42ca48a5322674599432da4ecca9750ca5143e90927245c6b9921e666505314a785b9ee25456909072236a185d0f351cb38b3105212a48a514618a5d85f9862522fccb0cc99d28a4c8ad12a294a6969292938c92724f44dcd70a914e2fc2fc5d87d29a2542a5911126b8498f63221c85d1ee32c27a549911e6534ec8498f726462d1b085524448ad1765b87b8f32cc39cc319226624ecf8cea8a2246191b1ee52a2e2da25eb18ad1462ec538b329e3dc1c8c905a515550a325e1e6a48cb4d43dc9387f28a2cc658bb1ae30c4a47392a2b4828a55844e42650927a9189a95f2ce4bc9f92715a324798cb40c2dc4c8a52061455845592f35c35d170848d2568a31552cc4244c9032fc4ec675292a4264818288653dd910a913f1462b4c08f714a9b9123241ae398939569a85f92930d0b4ac48c6443ccbb13628ca489914a4cc91a524dca28c726a554129314b099122e5142dd554ac639352862127384a9761a42ecc89e633c5485b9432b44d4a5143212294a4966136224c946cef))
(br 100
(br 82
(k 8 24 0x46c4353314e31c579de52428a8b95f04a5b4e70738c2a38185190e49b85daca2ac32a48cbb2ca0b4448e73bc9793f14625c5785724e2ac24a665a475051a666b835cab11331d3d06b871062524c88754cca792331a2243bcc72ca51d7508ba8a9c83bc44a661fc93a6a16322e234449ae2be2ac8b08b0fe538bb17e4fc8d8c342c51c9193b2a62cc329652662ac9b98d40c46445cb292618c2253b13b39c57818c4482d184559693322bc3f8e2126128999190f60642a87222ec685490625c4685d8459ae31c738bf0fe1ac0c8971061bc539691d42244ac99926ba89b91311731c739194f4464490b31765945d1a12ca9c8a78af21a236ab8e74d4f7)
(k 9 34 0xea11a638e70da5b41d5615d48183933a52431c6909e8af226638e7206cc96d3925a4309a12660e4959615d4348e22062681de8490b1ee704ce9495d51b26e0b7a7a45c9d9c12da524ce97d2c2ba9c920646c309120949c89184cc1d4af44c2cd174dcd090b0af5cc4f44dd134d414e2bc754ec0e68b9ce2261128b93f30215a9c845c75424c7292302818778692e64ec818e72924aca19a11091847ba36aa84f43586d03128c818390d22062491a1842a86a1a127a3a86529255822424949634959a12361849a8ab32a3e8559552a455c5788a0462d23893909223633c7989e9ae236538bf10631c3f89991b25635c4586b17e4e4938a704a3cc9b0f328c738b182bd9944d350c710b4dd032a4a495510b2fe35c518cf27a5a47510b19e44c3e9331762de9e912b283bc2ccf72342cd8d11b584618e72ce4f46b8ab46407508b2bc5f88b96e0ba7b8db07528c2685185a18d2c226826c7516ec09990620b45192314c9aaaa13637828cbb1842be18ec68bf0d251c39d5d1ee3a9c107a5842699d35a5f4308b70948913b42c30205b92e1811549b14c22ca30d72fc053604458aa1b437554b686f3324499d0d21942ec6172426a578831b630c7d1662ac2361a49588b2a45f87f1ce30c22cb70750fe0840a85d28c4cd232aa4d4a486395e13628cbb12eb283508a8682c2819731ce1529d822ade5b4ce87393b156958c20e47b90b29e4dc869693325549c82c2184d48e70fe48c650ba40c9396d14e5493559545))
(br 84
(br 121
(k 8 25 0x26e3142fd4f28a0e259a3632c7049ba2e574a58aaa662566b8a795f0fe52c9f9176446356114f55c4ad3511b1a94156310b4ec39c5b87f15e45d27085a6a8188ba862069188280b6a7a36634a59232865759127e5d44ad4526651c9b9630e25845a9a92aa7789f88d2ae56ca394319653c4dc773223dcb48a32a626ece93b16d49cb08cf4e433c5a9453422344489506a2ca8295712f26e0b44bcab31433c650f726a658b28ee2ca30867a162a69da26117314126628499ee1ce4c93b4ac2dc7ba3618a97832c696541a412c5d28e0b4af0991364ec9987d10632c49995184654350b718a5f41696a554236be92a4d428c5b91218a6049787792f684449350b514455d0b2722769998d33c2bc314ef0ce28c5f8b748c163664c516e5b439c8b8cf25e3dc5f8ef16ee298d039654a7877ac225ca382e9120945841686a575290b70c51749a8612cd0d)
(br 107
(k 9 27 0x2cabea568693d29e5d446853ccb0e21f5191321eea1831a574f713286a7651c3f8a716e33c4494502ac930e62bd3328e4fc1bccb09b2964fcc513f29c15c8909331d170af16629c778cf49c08b32d171de4bce71461264cc6292b2ca4ec49ce726e19ea29b612e3dc2c64dd294240934a53d2ba605430c71ee57ca5a7612631a5a4b894f4a52f2ea26658d2b052a7616e4195326e9384cd0d19655c939752c2a2a16049a16958b35542bc8b88ca4e818938f718e9a85582ad3324c2ac5f83595e15e499473dc2343f87d15a594cf13d1960fe529392321962ccf71944e4684615140ca2bc1e86705a654aa8d21f41a92f14633c288990ba14a5989517e8681a44a93b15e998f711a33c3e87201ada915a2fc2e8ca6444c87d594ca95526a2680c42d0a20e42e87d09a2b49a9122164bcc71191de49caf90b25e2246591715e2724349e90b1b61a44c86512e2764dc8b2941a43f99e2fc3e81943e85f24eb99191162325793d17e254168a52acc50cf40d13)
(k 9 29 0x3889b0e736c45c5f99648c26c314bf89332c9785f14e2645b832c732fc36d430579b6358234db48cf708d18a2aa5b8933bc3dc5b8659268987794615e5984fccb17e5ccaf93b42c39c0e728d1b50c25241463a866d849a2619e858b70659b621633c94a364ac5f9171ac5844d53d0d415e679665681c44a8930ca10b36c67a0a5687d2328187388d89324e5b8770e74ec5788c97e2529e89ea062ac46cc709332c89877a1a24e858e72646587d0d2554198350614d44d8af0322cc128710a25342284d14a11232d8d11324e294849190cb59ca39434f42642298e19450d051132362162cc1956343446cc72aa236829690af49c9eaca0b74ac58ccb10b0bc2689588a196b894d1954f48d8ef28e17ea18b3272949ee418918499064a4ce92711336c3dd190ee2b6578cb11939c4a53711b20a0d5551293142ca8d92319e868898cb2464653d09c92339c8d93d19e16e7789ca268b89d855a7a44c9b8db42c1ce9b8cf23281860ca1a3649c9e88d98a44c678a710d28c44cef12745c3dc94a4611b33d0311b13d36c5fa1611b06d4649b0f732c2251314e28c5b8cf21645c778b295548c4648286b40c1327b8c51b62bc8c8cf1461f4418e263a8e27e23250cf70ad4a4448628a615636836a4e1324ec7d0cb424554b70d61ce2364ec499553dcdb0cb29c39caf0db18a77865a4615eb385b94616e1ee6d966236196294f715e1ac448bf1292dc598a3246868778db4f421a5b93d26e514938a316636c57a2607d17e9f93d24e4ecaa94316622c97917146859034ac67)))
(br 89
(k 0 0 0x0)
(br 50
(k 0 0 0x0)
(br 76
(br 99
(k 8 22 0x979b62327b8a399e2ac4dd291133bc6188da164ec8b850d472ea5548593508e91851d0b27644c7792725221a91891a7215546ce70ef04729cc31231ce558ea1b622639c498b748c6192711333c5187794e28662c6d91320a8d95520c085aaa3aa7a4640f43e92351c51d1317e8182bc62a8e0f4aa91705f9de0c548cf709342c26a23a063a9190a55141ee1d4ab20c19d051c442c0e29e92927e2fc8491b48c77885a0a2068b88d95e39c33d132b41ee89a526a4a2855a264d4939971165bc3fa1609309345ca526a424419121133dd1929e226464bf09d96542c5f91926c44caf15a52446485a060854bca30c53bcd7)
(br 85
(k 9 31 0xb708333d0b113352352848cf22e46c7390326a236c882fc130fa46c9a95115e2150d10350c14c4292b1069e86b8c24f4349271161ec3792319e14c8db52256419430af26c50d9117e256739030fc0b739c5f8af0be9591720633d190e715e6184358d26a35c9e929524950830a23f835c9319e17c6190d276234579030849ae16c308e71862725f90326a4a867a7a1168c8ce8fa20c4d8e21ac27216e9590a30c7390317e5385387f2920e622c931ce1acad01261f84f2b61bcc515a2fcb395f2de52469849a521acd710629c3f8b18af07312e57cad86f1a6434999ae4ec5a88318a7b8998f70e2314e703e9093dd27073a563dd1b06717e2345b0d348c22c5184f0be604b295f21a1fc9a9271ee2d45fa1640c42cc318c2f9272260bc1f88d0fa4f45396e18a3f8a50de464b78752923dc2524ac7f14649c5390b2fc5a93b12e30c4f50325e1e6578859032924649b8899ee6784ad1b1e62565293727a49c8183aa6629c7b8a339c2fc7389b27a414938a72063cc19e8696e30c8309fa261268591710b2144bcf702ba265789a90b6043dc8b87baca678678979ee8c899842a169d87b8f35242dc9d8af34c1268b9ce6b8ee25225e12f15e7b95f4aca4a1a4142e25793d18a8c9550c51ee8d88c8671262bd132860fa1ac3b89b2364a48c99e0b74aca703f96e29c6b93d1e644ca190623246c8993b48c8183383f8830fa55c8493727a2bcb38a72727b90339c07333d132b4db)
(br 57
(k 9 24 0x25c4b9de1dc36ca32561fc419232325a87d18609333d170ef4a48589b031e6998a48c619de4649b94e1864ad0305a98618a5549c90920a1ac2d8450ee4ecb589b2064dca71e67388992f10b4a427894a2e212a48e71a61dc8c90d146214d70750ba2b4464c524634c9e9292262166b89b22ca288695328a35c3b8db1a61234ac7993d29a45c978d328a94877a3222e828538389ae8187992929e40c6987d15554c3b88d0ce8d89b853a36464cf01eccf1464fc359ae28a819532364ac798d30ba48cab8ef44caf06b9b61d46792920a2267986da462563cc9e9052464656f0ef45c73867a3650c3388321634cf70ef0c546c2664d51b3cc3bc6ba2e22e236b1a521462352318619e698cd9060c53bc5b07729c2143b8499ae4ac9a879a0a2565a83d11a1fcb792f186858458933dc2665792f246464948429ee43419cc507a27a44c6b86bb36ab8610af23419c5aa926d87990d1ee35c5388339c1b68992911328c618a70d724c73825a3634c7b9230b60cf1dd0b0b1a524147b8aba1639c2150d3cc594831554d47d0948fa29c8b93311335c7b86915e5249a8958b61e65a83ba1a4f46303d2b4b7)
(br 43
(k 9 31 0x1ae2dcf742c5196d1de33c8b84996a4ec568a71132bc3cd390f71c424c999774d41e68690b48c18a214528b62b4ba8d72aa29c6793331e7389493314e42c9a91319e618ca93f2ae574919170e24cc578aba6a5d4aa8ad54c2568b98f5249389d8579e64ac2bd234f428c618e72921c4ba95519e8494d0a310b294d302bcf7434434d72761ee5292715745c44ccf0869e6738a713b34ca68712aaa2835c7ba56828698ef16e33c738b50e225661a3240c1ce628a30ee4cc524bf0d61cec58799a640c4cc849193bc16c73a5225653824c81b764d555093a563dc948959dea684d4949e6678298bf42c56a3616a04b34c4d84325e3dc9d8a522e1a65f86999e39c938ee40c3d8698818ee5785794e2de518578ce1ce16e799031ee29c678b98e728c3cc7b25427e16e7992a14a7b9032321ac699ae1131fcad0d325c34c8994f13628c3793b1ce1d42dcd724e5242dc77a6617c1de5b92e2b48186b95e1267b8cf22d37)
(k 9 26 0x1171652243087532a252738db22eb1a6615ab781db1e1dead8c7a8e2aa23873aa29586d83b50c1262fc2dce70ce30d2914e8c8be8e28d88b88c9de3f88491933c36c4cc679171ce19c19d4346d3705b0932528d87f286798829ae2522363cc6b0b61845186da8635ca283588a0ee5a8a19161fc2d061a8e8184283cd552128d99142c34c1f4b79b642ca18f316a7b8738bf0930ea4a4ef21633ca193b3223ccc50770924ac5f87510630c2bcf303b34c818f744caf0fa1743f95505a514b284512a08526c4b8cf2463a83baa2294308798954a433ca30af22c25cc507795e20c5287711628c6297e31e1f43586b87f1063dc8514a5b82284d91650c8c85110625c7105baae0de9da160e716a574aa9490b40b4cf26a2bcc31261de42c4593f29e45c53c4191924627e8985b2de46c4b86da5e23635c899de5b88b9860519e644c5a92630c858672fc2d5490930bf3ccaf0bf11b2dc9c8971b62bc5188328a1c46b95539c3cc339350fe2668988307742c6b8e725e4a44bc5f9461c44d87995e464cf0ed0d084b2a42d3d)))))
(br 103
(k 8 32 0x2bc931ce18c268532061dc859090ec22caf1d41bc7110d2ec429450752542bc7b03b1a450c8d09b25e2ec9e9352dc44c5a90621293886a520ea538d71372b45ac4145a9e640c2fd1312735c418ad27a085594829452924f484a5246434d1715c5442b82ba264a4a286da1a2549a8720d650c0281f1ae0f4258830ce214168c516a43415ca7184113136be8a32761ee3a9454344694d2ca4149a8e710d4a4799274e428a5d8d70bb23446cad1ee4dc6288d92934c46c5a9393cc20c3ba161554dc538ad09b42d6b0f32168281c50d10d4dcdb20612e16e2bc931375943086d9362a65a8a2a2e12e3b8978c621a1a48d93b25481a2608695e5942da362d45452f14e0e43b90529239c8190b4d42a68b9294f42d4a28d70bb415191cc1468991b0b724c8b85d87523420d0d0a31f429c67252464a285b98a6384a88d20631c5f84b95a1fc538469361ecbe86396e36c49)
(br 91
(k 8 27 0x1133145394926a49c9191720a2344a95533a29a24e1d94d1de49c45d094ac19d4729e1cc2fc391e66288314e234aaa3627212a94ace0c612a949ae2121cd3d08316a28caf9354340eca50550a72546588521a0844b86594a2d4358631245689583597635ca3929084a3651446d2922e07a8c8090de62859c733dc1cc210731a41849507329c1ccad0cb0952bc4911b18a2e88d8ef1ee5285a85798a20cb386b22e44c568cb1a611c6b8f31de2942f14d0929eac61293141362ce5da3222e898ef106b187d15a434af98e0459e615e8298a1e6469190f34a4529090c519618a7388d9e623289857aaa18aa38ce256594a3a7a19644c3985d11a294d70f32265685a90512a1e6628a545c3cc490a534c11c8b94e0ad4a4c74dc116498cb1464d453c948cb1cc1cd3d28e10a15cf717e1b63dd2f13d48c1f52706d45c1cc29d371dc19caaa360621e6a8a1a16a234490ad31d0b)
(k 9 31 0x20c26c5f8ea314339290752bca79050730a3254254af1191a4829762b44ac568ae176818779ae0c62541f418c5128c8283b0b56541965a8f7136116578ea0d20ce14c6596a2b4091515fc11c1bc750c41cc5197626e9e8770c2798434bb0a33cc5d0af1ae4685a8bf15e639261463148516a4d4b294926e1fc578a32be4a45953b0b617e859232562a2184a49ae165292169168685f9360852924ec3b15e4dca38d734c568a70d71de248a283b17e65865a0608c8768d97f15a51c938a32064dc998491ee32c6b93927a29ce70cb08697e20c9c8d315a29c348761bc4581d95e44c818739de21a6b92a12935c434f713640c28d0b10629c32cb50a734c2369b9de10a2bc4a8e20a335c7795a1962fc5a8c62b84a53729626e0425d51746445c89a5e14c9a92709348c51ce711328c0de899de26e8d877abe17626e6ba060bb35c948ef1465686311924639c9d8ad01ea3248cbb1034dc5185dabe2be6588692f1ee40c5392726a51c2b53746c32a46cf74a56313b0949761fc89a5e1242985d90a1ac9392323628c4f4ad1961469a9472068581de5d8ad2ea5943592344c2bccb17e1fc4bc9b18d28caf92720646c57d352323898e528538818d71ce2bc7793b0d64144f44a463a8a8c9130a70ce28c57a3628635c5793920a4594a55435ca191a0f61ac3b0318832be4eca513b2d47989743407f22c2d8d31465298a0c72350910d0c7234510c515a2ec6f16f13642c458b515a3982565aa124d4818f323244c8285d11a2aa3dcaf14a0e66b88c89da366390b0f718e21257a5211931c8d94e2564a41cd0b2b4930b51ae39c8592909631c338a71f4db)))))))))
(br 48
(br 108
(br 148
(k 6 27 0x5b88511e2fc638c319e6c43e8e729a2ecb48d70a6a3642c9524e3cc4252312b524a3905149574be8c6a7a2fa4f48d165264e2945)
(br 176
(k 8 28 0x48c48c0f72ad351554242ad630e61565d95f1464cc2dc79a7e85a5630c48ca718e26e81884a862125d53d061a127388599e23ca485d9de57cf34fcab95650c3e89328e42ca985ba4663ca787b97e2ae3990315f3bc658648a516e638bba761271274d4ab4ac57c9ea6e14a4cc9d96529e14a2acf70ab49c9b92311231d0904795618caf8af992235451861560fa93824c8f324a994518e4dc9d99e26e1f4798cb19e30c9d8c717682a2627616e9594d17558cab8cf3625b44d5271963cc4d51315256c37a89a8e226bc8294ef24640cb315553c44c469952b651caa92319e4ad8d18d2ca9b87d2162163cc368771862fc4188921250c3e8e72ea8287792b1e66289b90b079a269a8c50a5325451132ea26c658751665bcb69452924cc918ef14a4eca789aa562146287d3dd1b)
(k 9 31 0x248730aa5b8a71464d45d82fc738a95543492a0110142a87d7445282d1d1132254548e73140a74151b2aa594c088512a2642a452a6e5f44dd236740422565b965414678870da2544788d19414ab695d24644c16ece9522eca6802aea53c5b55532a5f4c089518aa28a390322e35cc706796d46c4385d59d194a69452463ccef12b08f45caa9032ca22e22645ca3a5e49cc729a22e2a689a1224e9ba7a11b2be4ec7796729e4ac93b7a5d48b94d2ba6b4d89a131a594a28a72da194ce9920f342c3cd1b2aa2369a83dd0517e28a9aac624eb481d51b55c26a51d3718a3dca78b32b635c798bb4bca589ea6650cba8156254549374bc5193514549cd729624e8d8a795f11e2fc31c991568186391626e998799861334f43f8c332c49c51c4693746c1f442895514594baa9645c46d3333c5549b93d266514b89ee89828ae280a20a5148d8b31e620c3687d0f45c5bd0a5594ba87512a324651733163729b95b29e554bb8a74fc31c8d9672b6226a196f22e2369b96d29e2362ed273bc5157d5e416e2869a8b317e33c5592f27651c9f8c30ef39ca794d2da8d8cb1174144acd712a212478bc98e25609b4ac4c8b346cf710540caf9ad166724d8967286314ea9cd2ee4ecb6b024fc9999d11b424e08b7a5e2365b47b8a71664fc99af220ab295d1ae324b498d4dc22cab8f71e631c5b9471925e49b97729e4253d095a364d4bc94d2ba4f4a987d11a255271355f549)))
(br 100
(br 84
(k 8 34 0x37a8d92727a1fc3992315642c958b30ab20c358398ee0dc2664f49324e4d849916b291717d4646532a1ce1fc4585b30255c5fa6a21c4d41ce3cc3b90923c7b93d1b43501514e45ce49cd28a704b68ef23226abc93d5d41090e76749396d3824ac9e838a1622c26c2936229c65594439812326541aa761744cc6753b23428a9d9950ee11b1ed790e218ca691916e1342e88711a3e88584ac8d91702ac655d5193dc5189b0f73bc9309321c5f87b9ce2342d94a08a18e528bf13539c0d4f317921c3f8cf2ca21a21c4d11a07469071216c684cc194a717e8c94d2ea50cb2835a262f28598d25681955)
(k 9 31 0x18e8690b1ee4bc9391322e2caba824cbb1ee39d1932a1ce3cca311711442cd709a08929a1c4ba90b22e1d46508a5f822a6a08ca8a3cc8b8d72926349991a818235031a43b85248195732a39c9d9271ee45c8c8652ec5506a30c5587b92f0de1d43f9171ce21c9586d9de2fc388a32261de4ec8b92f24e44c464f70ae524c69651495e445c4ad1b24644c7ba1a2363bc458932261123b83b90e49cdb2ec5248f0a708921a45c739de14e4d8a326e3dd3309311e5587b87788f44ca491911939cc698b2ce4d53d0bf1432ec558a313630d0b0a726e0d6638bf40c23231d732ba1266d92b28e1fc5f9491de39c819ae528939232664ac3b86525e2ac4790b0ab36c798350a53dc4cc44cb29ee4bcd71864288588d2ca5144cc3b9de3dc5384506a2acb713b0a2832a768c87f24c799030aa4d440d172160db3dc5f8d707b0ee21c338d714e2ae594918db3dc45c6da1623c931331453dc3f875292574850bb6344649b82938250c978d72da6549590b2265949daa22ae24c55c49a262169d85b1b64d4a49194f42fc85a065281d09a598b089392f0931ce51c6188546c959372461364cd1315617639c639b617e21a558c73dc2fc9592f26e49c618a723645c48c8d91731cb319527ae2839c93156123594f725e45c53b5205f9ee4988542ca51ae5b50908910344c778e726e23cab8a72925943bc44a7a1de848ada1a3dca2835156aa829c8d27639c2a9951494d43b86d1860d4868ab2ca2147d046c6d8ca498d713340c3487713b39c2ecf31ee0f74cc750b34bc2a8229656541a5551372262265190d1ce1dcb2a6a0d411a819132662cc7b8b72ca9390b08945c24d0910a2accf))
(br 84
(br 121
(k 7 25 0x11708959446d0525e1c4678414778991b651c5593325e20d1b22eab8959ee20a5f927067a0a89832a861134d4b512b1334dccb18a2365547b8c529e50c779ce1669d88da4617e1c88f1321746b94f1161fca392339c9592926642c658678479964982fd575943145a91218a9d84996612a4d42e9231124cc658521562cc7117d1950d05fa6e4cd03)
(k 9 27 0x8c93746c4150b26a4bcba885a2649c32d1713222677850cf72367386d9133142fc0fe46ccb2dc50c930e74bc24cab0bf3140e6739de1ac29d3b0cb2cc39c4d873865a165295f13244c5987b8e72aa224b709b0b739cdb0449ee8b86b0869ee5387b873996458ef0f74ec2dca30a19ce938ce0ab1fc3e8352ca434358870ab3142ac9b09a1562d8b314621652846a7618a778770a52b1130c736ccf0cf132294738ab16a2fc8993306742d030898ab24c848c51131b68590d17e12b21a46cf720a6588692931c42c65a4649c4fc6da762864ac91927161314a793d28e12a8490539c29d030db0db16e23ccb12a7b92927a4cc4589316e16718ab18db68c539bd14673846c5151453c3711b1ac58cef0ef17d5d48294f55c3dc9e8ab31a59c9592916a1ac998a316e23c598ef14e938caa261de18a73a7614731d034642cc6588f0fa51c4392718e1ee5f8a70b64ec8191a0252dc0d65b8a21dc8190d1ce314268b505a4490611909a88a739062241f87714a28e1dc2565599644c2650b0fa21c670cb1ce268ef0ba1962d81fc2f84b28e4d4829ee1747788f24c81832c739069985f99e0ceaa8e2137266514a3a321346790b21a216515290529662dc6387159484844cb30ab2dc952aa25229c678bf2aa2542d93f2662dd1710b1a445c8998a12a9a84bc77ae64ed2b055862a667b88311222caf94f1662dc2dc55a2e22e538a290d2129489481f88916e5fd3342c4a5471290ab1268b98e16e3f996126594659460714ec4ecc714644d2711916e28c869091193bc659ce16631c8c94740cd7))
(br 89
(k 0 0 0x0)
(br 70
(k 7 29 0x14e1fc398c70ef24c7992723245c85ae62aaa48f70c616e4d85b94e55c178670fe36c28e3398e20c12627652b8a654c6867aaa2dc478a72ec06531c959554f4798cf06780a8ca0606ba7a5286d10636c958f32865543e9961962fc2ec4f0a52dc3f8a70da16e29c95aaa0daa48798db0e65249ba06828318a197629c57d35103514e283992a1b4aa8cf1063cc2882d1a428c992244a47503492a55885)
(br 76
(k 9 26 0x14621a5f8c508911b3dc5b89b9ce40c9e9270c30ce7785fa460ef4d4b509b16e24c479330b733c698bf14640c61a26a3882a5214f46cb526a30c918c516e8988f08939c21a29c8933aa19272125b41ce868895543bd0527619e818bc98b4f421a31d2f28640d710aa9de2ac5550d28e4bc82903524165434435790eab19491de4144791b28a949060831ce254ab26636c44c1d4773147785f92653c2ac9b0bf2160f462852956618e22920b714548c51906294e70e74ec9e9331a628e77862aea28e2589da2645c2861265a90612c9b9331a623c51c53ce72dc51cbf14a10624d5714344cf70699473147506db8a67832a8d8c32261ac6d8c70559ce6294927634c31cef58c5291719eb885154740d1907308b45c2c62fce71293bc9a95546c4cca3a4e1169e80493bd4946c8b87542436d230629de292618bf0ae2529d9672aa2acd30c51c42fc9f9472661ce918714343bd1306283f16e414a3816a928c93d21245c9484bc77945314b896d46c3892309b292a1841ace2124a45296721a48c5aaca44c3142d4db4ec434933dc1a65b8f742c30c29ce740d2b0bca1a5549a9265a87510a1b44582e98631424d3b1491dc8193d11b414314710931ee34c5a88511655877a4e12651c458710ba4f4a290329e49c82824d0d20a519ce19e21a7788f36c2d42d52948c43424cab45c1ac9589b84fd0b1ad1b1de3dc1ad1305fa169e8e710523c9189492729e3dc9584722659c2287328a5551718a5b9e614e119314ab1b61cc424f72562f24ec4a88944c29c4492618a388849332565e49b95521a4146789326a4a5490c528c3dc858c709a5f842929276524f309594e7786d9ce1294f48492b03f9269b88f0d3252a4851a32116778998ab98a3988c9ce5b8448bf40cd7)
(k 9 26 0x658db0ef26cb50761cc39c5a96e1763b9452ca1b61686d05b85d144be96505a2fca48cb28c639050851448496e1942d87f144db2ec2d8d31ae44c799464f43982d28a136868638f32fc28c952ae4ec378cf17d2d4c50518d61cc2d5430db1f41dccf07b8cf144429452ca8682897e5243bc434950ee0f46584b15c2dc8308535c368c720a498128b710a464659290ae3481ce4645d0a2194b705a2ec399161362ec8f00fa5b87616e2b88708333c691761242d4678e631c6b88f0ca414a7085a364bc44d7522e3bc7b86597e15c4dcc50cb52473903067286314358950e21ce3985a8f621c3b88b07396e1e84294616c19c930359265f9030c527e65a5607a1dc5cc6d95f023a7649c89a361cc44d35292232a38239514ac2be3bc3d4a446d050c6a1894b5254c2154506906f46c3bcc70ca2fc658870db40c738638e21a618e5f8b6358858778e6194659032522529388d9ce4bc49a66292256a992963431c00c7785f90e8d88ba4634c3bcdb0bf42c32d130f7514c51171261bc918c50b64ac45ce708726c39cbf1a61de4ed130db42c17e629ee0db21d3504cd1b1ceb2a922ae5949194727652529434bb07ba764cc5b93524e42c94827976196248a30fe1dc428479ce256818108e7434514459262061dc4997e10d42c939192a22167b81ad3b44c5f8a309ea4e818899de4d4c735ca5)))))))
(br 164
(k 0 0 0x0)
(br 56
(br 100
(k 9 27 0x752121564291b08f1ce9a9191554344acf30ca1122cd4508b15ab287d1350773bca295227626e1cc4b9de1bc3f8751460ee45cab1ce5288691730c5149b8ab40c42493859a2e30c638a992f24e2768d88da562ca4488ba72112a2844d1b2565cd353bc28652835a2e738448a2951112778db0e72fc2ccc70ef22c4f4c346406339c4387f29e23d5b26614a7789708b4d42499d212514225652d22cc224db4342367394622e49c9793340c559761174349592323649c44849a6a22e5f8a30d718e818bb1862066d88527a8588987514631c9e84513523418e499de55c4d5271e60ee8585453513b3bca1a360c744c8b92727642c31d3d22424e9e8891943bc799ce0de818aab3a10b49c818731de5bc35859a3623c0c555212b288b9272124bc9d8e71e642cca8490ca46ca78aa9334f48190a15a234b783727a17647a320819464dc8b86d15e0044b89b1761247991a42cb48ab2ca2149c8ef51422645c45c752bc3290b146464a2a1a27a22611e8d8f32161dc818ca1fc4583510e4bcc691922e554a908daca4ec979a131a1d4a890b21245caa85521a2148c8fa67824c8522e479692de4bca792b26e1169a9272361242a847a1a1168c84788525c215090931bc2154508a5796515615e2ca9590d0498de2cd1312355c24d1b19d46424c19cb315625c0d86f45c18e8992b0fe2ba5592f13b49cb69392364348c9171335e41294526a2282ac23caf2ae5453d1095946b91b06f464852941265d8f328a1763b9ce33a3e8de8498b313d23c9a8af18e46d6522e1f41a83e8d608a1082d0ba0bf22e20c73a7a5281f45f973342674b693b1143b88b232434ba90922e4b8870b363414a36d3d1260dcb286f0a61f4858c72321ce8d90d116ca9552a4f7)
(br 84
(k 9 31 0x13d24c7b9712560f44d1472565293b2721ae3f88f0fa1eca288311640c4ad1b13d27e4dcaf88b2064353524636ccb1de1ae1065295e26643547041a4635c9391b31c32c9e8af1ce5144391b2065faca0934d424d3d2b412608a4cc77a5642c248c707a2b426a7a1f44788c9ae43595059d6518e23ca386d0422b53d28a4d575093065a6649c256344ac2c24246391922e2285284a12445a7a4e41885107a5146b8938fa14a2e82fd352322687b8a5264569751ac042ba9452ca40c0850b26a22c5691227a26a2ad272ae1dc7393b26622c2b51b22e1a444d391de5d435d0931a4344491933c2368992b24e39c9189c9ee3bc3287ba2e33ad088921a634f3085a7a22e7b88f13d51c8683d0da174bc88b0fa094798134f74d43cccf27235c3286a13d2ba33c4d55442c42c2bc8b9133dd2b0ca08a6794711e07a4499d04a35c9c8f321a4a8858891ce23c578a2926216568c716663404a15a3591711e2cc77aca4d4bc91909619ccf4140fe45ccb1121f4aa9470ba1bc3bc931164bc9388714611b294c70c7236236779b621a1b6898ef09a45c9907b95e1569597e22e46c4accb0ab4f4779ce2726789585592b45c4250b132256298898ab12e97895ad22fc4ac770979562242d8bf28e264a30a50ab44cf71331122543f9970fa52c5f889a2e2647b99e21c32cb4aae156738868c70d221c678771ce45c579373bc44d2735c0835d44ddb12b25a428b3a44ca39c12726a4bc94d0ef25639c00d1b0a35bc288ca18e106738ef24c1755519e265050348479964987d132194398a58579de89857a5e1143d8b7804d35c6959416a1a5585796622e5f82ad6b3dc3dd0b1594142cd2711333c19e998b991645c4794d3465f4919473321ac518451562fc3e9552ba8d809a679262cc5184512a2fc57865144414db3ccc5)
(br 89
(k 0 0 0x0)
(br 76
(k 9 25 0x22e638db0b648c932364ac7388331439c639860569268586391b0ba6284d0ae1cc4182e986224970bf3cc4d439825135254cf0e714333c6d11b0e669835c7318e39c9b0bf07335c8b0cf0d71cc6186798e8180ce30cef28a4ec932322566b8830933cc938529b61de9982d0c71cc3cd0b11b40c24ce728c34c6d88910d30c8c93d2064781fc930e634cf710326a2060d71d4a298e33d0b0c7544698db27239c7b88586795a20d1b0bf2062b5230bf0a50b5190499032fd2b02d0db33d330a5089a6a464cf5f40d21dc7543427a555990d20f4ea884b3a5148c90d25412c8b8e714a6189790b0b622c4ac3f2663cc6985f0de4f46187f11e12e6787ba3627263895a4e1ee46ca18cf2de56c6388b2aa35c9990524e4f49b9ce19e3cc6986f18e14c22cd745c44c858e72fc24d23314ab0d71b64bc4a86f33d1317e34c514e71353bc5e5272ea272aa98d0cf4f427222a2e03d44c958ef1ce45c9e92733a4489ea4611b44c4986324e31c2e8ef24623c750d70d733d0309546422e6b83a9ce3bcbe85d1b648d090111de44c79a0a0d70ba958558ea23cb78bf10926a93879a5e1de5151710d12c63853cf316d17e1cc269362ac12a364641e6674a291e2cab3a460ea1566baea1ae3ccdb15122e4643aa0a7b844d3925616c398a318634c8189511246456867294af)
(k 9 27 0xbf13339c2fcf721a4f48c9331334349189d8c61170dcf714321a378429a623665849a2621a859031512722fd45294bb0a523c21a28cbb0922549b83797e2b48487335c3680fe1ec9c90d10e0a4bb14606e3392639cb39530f648c46ccb0fe49c398a33148c81887387f424ad2943688331c424970778518d635cad0ca12a3994521a20c6988f18a678428a514635c368730770a42487f10925c4785290e14a6382d8f63dcdb03995a3144b8569ce458458bb05a5143288717e45c8688f12e124629e60d721a21445cc71de42c478572946788b1ce36c9b0859964ec2ec1065d98e499031e61b44b8379b64682551709509514ca51173bc1746d0533cc3144f4bb19649c870cb18e3cc248f71bc2949b8c70e623c438ad0923cc778d312e28c7707519e2b4236498953cc8b04b8951bc5288b36c254638418d723259c478c711c3a91a2ca62c738bf27a5d46593713628c6b95520a23c4988d19e15a638778cb18e628678da22c35c7390d2aa4dc95424af)))))
(br 84
(br 140
(k 7 22 0xba87b91610639c22c8916e1ac20c7f58c1bd470f718e2dc5f8af2ae4c826e534db0ba32ce706a2345188b0d64f839d2b28e8b81ce6d98aa289d88344c3dc4f9573bc256628af10d2dc22c9f0c545c1068d917514898579de2cc9307ba263bccf0cf40d131ce3dcba8991662dc5588310e33cca93d06a22c228328d20cb45c7b93d134818ef11a6b89488b2660d44a57d2ba4f42698d1ae2ccad)
(br 176
(k 8 27 0x11c358f72ae31c738b51e69a8d710e094678d26b4be94d28a4e44cc22d3d0694d4134b50348d68d889aaa27a6b8b35944ac85a5226a4acb2a1a17426a4591a17ec68434b52f216546c6387f246435350ad4a4ba85d11a35c9e9452164484d49588315a99837a52276938f309e8d29181e912054778e7022d2b2c694a1a1160f8898920d28d8939351ce3bcbeaea1944d54506526a5a8a2b3a4a89493f24621a49d3328a53caa89fa6e1ee958e72361ce5a86515e62825636c8d8ef4a435d3d2e2574ba99d654aa8252fa59419c7b89a18e35cc50db2ca2dc498da0f73142685716a31c1491b2ba3bc9c9471ce228448c533c1b4348af21a32c6b8ef29a39c8993e0e62e89491a163166574449ee3bc679370ba5349e88d1ce32a1219e42c44d3d16a48d03)
(k 9 28 0x1bc6b0ca1391956706e2aa1ad2b04197ea182e8358ca458358b2a864e4ba9552063bc8996a1ee4dc5952b06b3bc67a1212626e46c939457242d49b88b1366785d11a7346ca6a16a86826633cceb929b9911372ce9490d2541242dc659750fe33c8590318e3293e12a0a996e28c653229c9431ee4245f90321a5d4aa8ad26a6b84a4954f400f93e639912aa4145d1b646c2b99d19e16d0f4b527a1cc3298a44814f63493255292e2858b290b1949781ea8a1b2678e71652b45184a499aca514f31173bc4a4af13d49c21a174a687a21a4d8652e2654578bf15a50d1b1175d44cd550c525249cb50a2a525985550d0d90f333c7b8cb27a9b94f2ea27c6ba6a11b4dc779b621622e9e86540c2aa3dc4f8db0f342cc6a6e314a5879a6615a46c46a4e22eb38315374bc0946511b2664bd431374a4598834141de8284f8c510d3bc3d0952cc31d0b2062c66589a84a86d0f4c790333c6d81a43d35c5f80f58b26e27d3d11710d4bc4f846d814d42688d96a27a62aaa13746c938c71de07a6b8db093a6ae2882a5e32c43427d451ae99afe11b4d44f92721635c4688b177434629172664dc55d430ca4f5470c516a49cba8ab12a4bc468229474f58d037a0a4cd7144d79)))
(br 89
(k 0 0 0x0)
(br 108
(k 8 32 0x990355545e49392f2661247389b2dc3186d1ee2fc419320cb45c9f4145d8c30892b430c56a8620a21640c4493213e568c32766385b879a6e35c4f94317eb688990b044a6e50c5d8af46cc5031d652ba21446a4ec88651912aa49ca18cb18639c4f91b4242645184ca6a65c7991729e4ec4d4af15a4dc9389f28a7781e644a664bc938c32da9c844d272664bc619034f415344c44c93a6a22e628755e4ab01327993527a19c5d862a1242cb70318e66b8779164489991b45c8185b9960ef224bf09b3dc7381d4629de1141124c8ee18c3695e18a3484dc890ea5689b9092062ec9a93e0da6185b8ca2ad2b04498e18a9e89f13911a9b99d2362b41d5350a319467545156918a790b14650c5588d15a4f529)
(br 156
(k 8 24 0x2462a25cc578cb2ce4ec61aaa4d4779454cc3a8bf2a631d130a28aaa6e5ccb390d28699a2e49c4149b8652da254869270994d4a29ee20a44d61028a50ca696f4cc932aa5b4938c721244aca1265588b8bb15a30c799510c70b3ac245c9799d4dc8689baa2114604c891758c5153b44c438ab33c28a2d48917635c568f712a234a784ca0a64486a521330ad15d16a2b4b2a261e6678db5541e68bb3a266a39270b54a4a2839a6a0e6265050ad12a5d8652242d44ca1a2ac69)
(br 12
(k 7 21 0x3146391b10626a20c4f87f20635d131292fc3150d31a254014498f310616e858490ce0944a47f21a2fcc6a564f44a48d16a1ee49c6390525e4d4a59330d734c30cef10b36c518e706746c434b511b2bc4f50310d2ca5c4ab85aa162344290527a315131562dc2495517e8696d29e4142a2415991fc434b526626e9388db9222ea1882a264d42acaf0574f446d033cd79)
(br 68
(br 132
(k 8 23 0xf70d724c6396e5357310e6b92b2524f49194d22eb2865a1613428c5b1161a43b85b92324e4f4a68cf11a6d86b85b9964a83d0b51d432c9b86796a1741696520a738236629262369484699e634858f72aa16e6d81cc459260b4d70c531c99031d131294f45a95b0b6674868872864dc738bf265570e71b64ad3b13d127176628c71961963bc2185519e35c3f8ca16e9b8f71ce0d34dc3a9472ea314951162764693e0d74a45d89496a24c2ec8b10627c46c950ea31c31c3998a22631ccf13739c4a53d0b713221c27c930ef4a49392319e36c32cc70d739c5351b15caf)
(br 168
(k 9 26 0x3bd2b03aa1a32d2317e09467855123254464659752863cc5d923276554f71234d45547b8e719e5a8268990b4146918cb31c48d3d11a11a8188c95a2862ea9193b0fa5549a8f316a5152f0594b54a49d83595a2343dd552064cc55d2f2462569e8a312f2ec2769594754c4ad7502b92aa286ba8626e6782d10d31d0b14512a2ca8690311a4f465097a524dc81a0a2665cd0526a4f49d9630af55c818d34dc51c699231e6518999960e6be94312354c7781cc6595e7b83997e0ae4d50d04fa3254c958db2664ec9797d28a14cc504d0b40fa514c52ca434c70c521a5d8b290509a40c9e88d1163287b93515a5343a86518a654ba96525e2bc678c72d5130818e72765142fcf32ca53c4299e22639cb993b29e214f72161cec896d2526747782a87506b1068297533a215190518994a4318830ce26c429912f244c8c8950a6554c50cf50c1542d08b2ec1f46513507d4645698e16d36c9b9132a650c4a88529e3bc5d579276674b5067aaa174555572326749d8c50b51d4a29654351b)
(k 9 28 0x4d8c73146b8bf05a1d44f88d91905a5785a8996543145797616a256869462563bc868a320642c89aca5d461d5515a2aa15ca692a2342d4435334d42dc314730732d442d3522e12a31c5b14c50c4a8a3a6a12a6b94d13542c4653705d5b4ce895849a26aa81269a92a8689493e458578850ce0594a30f47d1cc1689f17615e3a88d8af45c2bc5710b2d426e8c8d70fa4a58d06f17d2d43aa1a23628c5d8ef22640c8590d31c2ec8b1052b450c5aa6a13758445d291b69e83bc852362d4315192ea2523dd053b216a869cd1055b49a93d15a4c85a828c3b1b60fa6786f2163dc4d92729e8d85a98e48c18a3dd3723628c45a322a612c3b8db13e42c6782d2ee654518b520a57493a5222e9e9450a32523150d06b8f33145f8e727a55c818d31ee2ec418690f622c578e60fa2144a4af16a434aa8a318d33c4149f1550942d4c7095a361f48282d3140b4bf0cf20a56882a061652153d2642524d8578c727c868679462b42b48b0c7116398ea18a18e4f8cacc8798b2a361de16e4d89f132236b188ca6e1ee6398a40c2dd0b1174341d42a91932a2dca288b2fc5b419e3a97d434b50215652648694548c0b5752aa16a9a82f29a9262646395ac081f428a8c8e619485923664c093d18e11324ebc8671769a9292343108293725627c854a4a19133924f48586baaa2aa4690326442cad1961ee5f827c9933c4145512931c2aa4697620a9a84f8c71d43285787d0f619c1e81695a1d4b50e71328684c832a949196048990b3923588988b8d65a89486e0eaea82652935c7253d155214a186b8ca0b76049aa1a0535143a9752aa2d59d2542d42324c95e10a4f8670ea31c418cb09f2b4328bb1bc49)))
(k 9 33 0x59d3504a134ba9552c65342e8b518a2528298d10b16a0944927a1de4f48d13d181113124951ce59442c851652d42685b8af22624e998ef4142ae2491b4a41554f4828928b87b8ad15109a1b45687d414948cf27a1553bc45d3d2860fa618269064285696a18831d172aa1cc4dd1b25e634ba9130b790a9e9453925445a98abc93f4bcf7314b383ba6e2349e9332461cea79430c549c8b9130ab55c1e84b0639263dca390511639cd70b734c18aa79861ee7786b8ab1fc50c3155727c39c8d8d32fc10a62a761de3144189f18e5f45f94628e11436cd733c4cd0310512a0fa20a6b91b3dc3393d09f33caf082a525684a8145604db236948bf246094898d32865d4f72062b451485125191450114d4148c30ba1a43b98d13e2149481163dc3992b0ae5b90a124639b10c4518b52760b2a6e0f4419232ba5159905a1a44f8b508a654009c13624ac9d8950526285cdb14650d15312b2bc4192324e33c4f93b1562d4738ca92a4f509)))))))))))))
(br 168
(br 40
(br 140
(br 92
(k 6 19 0x3dca79232660949d8e709a174579951320f4948174e707a1ce8190705d33c33cb31462566983e9ae1a646c818a308aa38bb0ca6284c8c51b4534710932342a8ad)
(br 76
(k 8 30 0xaf0ee31ca394f2862fc2365793648cae9ee1b6838ef14544c214449a64f49d903035cef2dc5f47791b2265e40a95d2bc514bf0ee0f48198d1711749e92630c266b18c317e604b693b47c1af126428a69ce47c958c313344c9d98128ac28bf2da6e40a9296d4d6827cf703dd815140854d2da36cc68c328627d2b0951fc168108e610ab885918e35c1ee47c9e90a164358bf61423ec283d2259505792630a8f8bf2ba23e6188f98e51824db92fa1fc4690d5d414640ce71de44c6d84998e2526b81ccb73dc20cc34141ce5152b09e41c4ac9f04f31c47c932264ec8184189323e17358c9d9034ac619072ac24c8f9031ee6b85586bb0a30cd698d2ea4149eaae1863d86b8f734c09e6392925e53c5b8f728e1ec69863aae39c3c97e628654450bf1741f49f0da2345784f92a6789106b8269ee40d0511247c1cd7515633c6382d2ba4f4ad)
(k 9 29 0x15c575f47397519e21c329851ae12a5d86117d26c0caba8ea174214116498cf10e2ba0a0be92a2b8bb29a4149f08b1ae21c4f97e0b41648d12910aae84cc45a0a5343298528a3990d07303aa66214ab29e09793e1dc6594f0cb36cf727640c8d88717e11b22ccf20a266ae9662240dc308cb1364345983d916116559761762fc5991f19e15633c73b2a5743289994f5d4ad08d8a341439c9b0ba146a28cb06525446c750ce2465f86d9661663f89f14512a48c5995627651c658bf1661ce4985d28a8698648845041d5d28a30c449221124d9850ae20a3090d1560724a85343091b0de51c8384d0ae22491214514af16e28a2c9291f426e6585b2561d49d91b2062bc698f713339c51ccf10e2ae5f8578399ce46c8692616e6d89992a62853c6d8cb0ee54c2992923647c308d727648c4198a2ec5688b31c20a4595d30a15c4d94511a4342980d18e214710cf1ce1365685784acaf0832dc9b2ba2b47301d9666183e8ad27c1342b4912521544988518a2b85ba1a15e18a46c570c24345992a03dc4d2b505122168a286d98a638f215e1d44292320619426cbb23e15d47ca31451761deb38b71ce0fa164852861128f8f70af0ea6ba6617629e2dc778e719e2fd370e64f83dc650ea0628281d07f1cc819660899ee0de6788524c33c9b09347c15c9f14f5b49e95d2b44cc2ae7b93b35c1434cc7533c5d8af23e114ab0911766184498531cc9)))
(br 148
(br 134
(k 8 24 0x165083a6636c52cf31ce0ea5a9121124583a97e0cabe86d191075224790b52cc31c7d17210a308b095611409abe88f842822c5953ccc9c12dc16e209565b46b84f97e0f56509589a1dc8390b2e239c9d9992da5a8b92642ec5c933224498250891d43087d1461464caca0bb16b2dc3687510262ada11f314bf06a112328b6ab62cc2a88b1742d4c88892544eca78a396329e5f4b53a216a53c793621344cc3107966409192a4496153ce08a31562dec88cb17d4cc6b9770c2e683c8895ac1e5b50536f45c965055aca4ca6a02ca1233c558f721618ab194f214d91531261644087d2da2e4208610db12647c4f8f72245f45b8bf1724c895b3a0b2b883d1ae172082429563224a84c923114104d90ba5858d)
(br 176
(k 8 26 0x1734acaf842c8b4ad4f2be5dc7988d8424e4a39630c2be92304f93f2f65cc518ab4cca69674dc1aea797b31e59ca694b2e65ac9f94361c42c7d11a30c2bcb50b2840b1659ca193b19653c4189b10a184448d73dc4a8ef29a46c46a1257415f4246b84511b5f49b8ab1721f45a9234ac7998a14f17e5bcb393b0f28586da6e574af92315e2d477a6a15f46c919ce28626e56a0a176021314b7109594a78450de1846782dc9d98a534a193e2fc254ab11618a5c8c30c51e42542552b0fa26c6794708b1e45589f07d2e41f58d0db15627cc898d2ba33d3911b16548c55ace5a891a6a29e58c3c93b42c1d48d08d41507)
(br 200
(k 8 24 0x236b28b90fe4e4a692330e35c3cc424b794d27e24646d432e659c4254b1b27b95f13335c212b29de2169da5623642d5b0b58b542d350afa36738999093148282fa8d8c52767996724657cc3829e5b9e6234578c3a76828c70b513e7b8d7a960829e6a7a6a4e417e2cd0518a2acd709fa1652ca988518a1d4b293b30e48c82b2a0c3414ef0d99867385187ba5632c858bb11a35c4a83bd2b5f4629394251f1630958a347c1fd63594af8b2a664ec4ad35085ad62ca998e71b66b8a79653145f455822a7e50c6d93b11a2550911f58d7d36e5bca98b1ab659c16a0d42aa56b694f2fe2fa50cb3a660f43a8be9ae23e9a8d92ca4ed950b715e2e4b1875176234be93529e31499a4609916ad88bf6344d53909b1ce2bc638d3196132458bf19e314618d91462ec9c88d41507)
(br 154
(k 0 0 0x0)
(br 90
(k 8 28 0x46db54ac9b93b19e23633c9c937276b28791021029b9673466f49d8c72e226cb59721d44a879112634e881eb321436d41d48929ac08b291f1962dd9513729e31c4f91f48d0b0f31725784dc892366d88f826eb9a1630cca826ec592691aca056658af1b64e497b8223e4dcc516513e2545689b2b653c578db18a4ac46c3139c1732645d8ad10e30240972184cc87519526e1d48905912b655c10db13e1dc9b03f8b265465afa28eb3823e4093e2dc4c8ab27e2469588f9ee1dc276449b62bc698c361c4a82c8f28384491b11f29e2ca91845a361125f87941c48c9d91b39c798be98b25e66c91a161725984a987156534978f3216b3b7203112f6e4a193928e8f8d318a36c2365f93721232a69a562369193b18139ccc82645904251c9c8ad25e56c558870ea6644d8950c2224da83a8339325789d8a38b948c578ab18646ce741c29)
(k 9 38 0x53cbe8448b227e29e32cbf98b15620d8f1ae2b4a98568ab46c53d1f10718f24684a861123a93908391b21d3b17d3cd650b8a464acbeb2a30ee08cf8618959128d82d2d620e2298717b246caa8a11b53cb31092fe4e46b8932ba2cc5598d0ea2b46d8f327647d3702149927e4dc3aaca4ec2b44ca3e60447d0942c5f48286515a1452864c8b905693e24c4ca9e1729187713628c638fa19c6b87f17633cbe86f10259c9b91f14f2b4738590cf414455945146116b3641a8790ad1724aca694f22453c75042c992b43e94d17253d950991126e45c4654242a848c7d10917346c990de20e147425b91090aa0f5811071bca69d12244bdc105da0e6b88d90936c4243aa6e3828283ebb239cc51b93025fc8d8b71364dc4c8b915aae84ec6d89315a58dc11661543287510b0b24094f29a4e4a39450c2364c35b427c8d17d2367049d8e723e6342242368f8990919328392b25e0eaa7b2a4dc41d455b4132a2bb20796e447c89534236839572ce2647397131a4dc91a6626e5350908b2761dc618e7166328b69392ac95))))))
(br 141
(br 132
(k 0 0 0x0)
(br 174
(k 7 27 0x1ee0912648289113cb3ac62c6b99cd47c2fd0b04f166b08559b61051968fa062aa8398313726647c102559ee244838559961222ed030bb51d1306397e39c858831b63dc5d9330bf2b4b39b530663c65c81a26979650639072b6265551e621c5b96713b2443d8e719266d910dda3e63cb2818ae66049d9de9a8850ca28e56cc69712164bcd318a50ca796d)
(br 97
(k 4 9 0x13b0b24c8af1661e46492b10524545)
(br 182
(k 5 14 0x18f434ce89dad6b29712fa4bca68beaf22bc48cab25625545)
(br 166
(k 6 19 0x998b0818a560b22b699895ad66d58b2ce3025857315f16b51d07296c096e8f8cb28e34c818e71de56c83af22e69d8b1a16091614d9099a564c86c92b4dd350ab1e656c95895644a18c5)
(br 170
(k 8 30 0x2bc2451f206365350c722c3d8cb048a3e7b88f97655d132e25948584c8ef4bc15e9a8cea8e5948593f1e63bc9791f1ce55c9ba6621a9194310713533c5a867a3e2166592f15731c434ef16621c9b9712869d84cd351bb2d4afa563dc7314659c128c711216a7388f97e164164b088910e2bc5f8252f20ec950f72345e4999e60ab47cd911f19e9b8e8aee08312a33c3e91337660c599564584a8f74341ce998cb2e622cc49993065dd5b0979ce13db30ab19e1574bcef2641325585aa6e5ac9d90d1166d867a160fa4dd030e89b54154515f41c51523286b189b92325e15eab8b91764accc99d372a78c5)
(k 9 36 0x15b2c69aa6628a32a9a91f1775cc428912648699120eb18cd97652c47c9b8f32d4c785cd35324abaf21353cd3f2863229585a90d6f436a4fc7b9bd3229a94b32a2d48f90b2c6b597118a0ad296da9432566f45a8c551c3322d5732c64dd65036c9916a2bc658d320639c3dd334d4a59471de4fcad87996320a3bc9b90d2a62ec5e5471ad2d45693f44c4d5073125c44d565256af85147b8a2af2b999520a21a739432165dc8f94736a206514778cb0a656cbb86517e2b42ccb520e4acdaabe5c5750b39371992d4bb9ab28a4146989b31e40d3516339cab95b2969782668389316655cca8f74d4a38898ef20e39c8688510e2349fabe28a8593718a50ca5ac204d0f304d1b6b189b15e122558188ab2265696a0b2128568aa16347d7f20a2c6c0895077ac65cc7999111f41473a661ce4bc57c73ce72068f8db21652c799061ee64857c89a666c844cab5944dc1155f5145150716311f4cca59451ee4dd2b4d421a63cc08cb20e5844a8b558cab92b2ca57d472e250d8510726e614a1839d0d26e9aa4621a6e42e448aca234bc97132a6144a92b25ea7827eaf88f9ce26c1ce99ae69a94b20a21a658a2a8e2fe5ccb1a0e3149b97128653d3b31a0ad1221227b82c648a3e23ec589b1796acc79572ca5a85d8b7644b088f9632cc1668f90b1a636c5b8c719e1c4a398f1b28682105f92222cb9889b0631c3d8d32aeb588f9962f28388f8f74ac20ebca8a23e644c91616053505d8ab19623e7990b1b6b199b12b69cc09912c233c4d99711f5dc9f87b87b96e4acaba2651c26a35a0e4dd3329e314a1afa18a2459d)))))))
(br 143
(br 154
(k 9 23 0x678b910354c4394710331c869592762d424cef0c742c83855a46206a78899ee39c41c31c9f156658658569923dc6c9661163cca38ad16a19e4c90d24653c6588198e2f27785a95339c3ccf715541c2064c8c935c53c7b86b1021e65d8c712a21667837a06316778d70ab32c35c7d0f30f31967b90b20635c8b19289845856889264d9664176518b509f2cc9e8ad1910ad5e4338871ce15a5a891a0e5581350d16428c890e71de3cc6b87f16627c39c671465c8558569728182fcab1de40c6785915a4a83ccb530a3244f8bb15a2545c90213d0ab32c678e71deae8f711225436a6e05d9e61849e9722554f051aa682867932488b999717e3bc21c4356b3cc578579ae13281858d0d1ee2d44c8af16e32d33055b0a4dcad0c741454caca0e0b1ad68190b4f41e633d0b09f116818caa7a176c285ca0e206638af1ee41465a9eab83cc21d3b4342656315a2cc5199515e54c7790b19140c58d3d4ac0f31547d05599653c5c826966488670f21c414cad04a1ce828a790e0fa678858891960af24c42c9f15679867a0e4ac7385985c9568696a15619c128552ba594639920a315e2a8910b21d48d018972308999b225439)
(k 9 37 0x168c31162ac1cc650b9204224ad2f2234156bc89f32a48c209226642f23a9091722b58913212327624c3c93231a408af1661d45d88a0e2da819cab134204d91911122beab90a10918a23463cb1a66a68ad09911624c9193713e0c4bc8890aa0744689107aca82d09a5d58514d3242a630c31533614379792d653c8496f0811d40a84d05a2e55915f1563bc7bb221c457d13216744088790c220644c858ad0b24c8a99ce122a5b2a082458488c361453599112132bc84ccab31422699a6e2f21c44582126e3285b96b2342042047389f11222d2326e3a8102959371795b5b907b902b585902a644c49570ca614aca1253c9506ba6e26e8596b2de41c84891a76aaa7a174d697d18e2d4b283326b93232c778890c73241d4ad1ce5b41124c8ad1ce6d5651090d4664f305a382224738bb1e65a8af8ab28e534a794b2765b46d4752668385a885244264be86799155c3e8790b72349e9090b27440882d2da2d44505a8854dccc9071544cc84a56212132226be8b30ea32c618b51765592a27656428c4a95f2d4558a39321c42284ec75312daa1a0c95944485aa6e112868449b221a8493d11a16e4a8ca9c905))
(br 145
(k 9 32 0x12a7388d0bb36d452ae2e45589915a20e36ca31662c665862a96196898caa6e13297886a7e20e828638c342c4346192f17e69839cb392f1662542b93f4f44c8c71a6578738d324c594828c91263e87395529e16e5597d2c22e4af93f1074dc5989128e55c868d34cc2fc5b96b0ce52c1b68691328c578ad0a318683849aba1b24588393215a738c73bc4cc4cd4f25e55c658af133364ae9e61072d64594317261cb98b6961192a28c516605e66c5c8ab25624d8f2ce4cc2ac6c99517259d0b133604b287d2ae39cf72121373bc798c29ee1b2469610a3276584658d34ccb68559760a990a3bc739b2664ab8bb2da638a9ad61ee8482aaae9b216e2bcf727644cb59091865845da0a05da26aaa7a1ee4aa7217627a20e5d9864cc1ccaf0812acab8b325e1072ce9e92f2c239d4f08b2e42ac5f88713d364568af2642e50b0fa51c63a0622641cb5044cf722cc29031ce42c83836c5f95729e3cc6590322c5c8bb25639c3dcef0bb1563dd0707318e2ac5d96aaa8b290b071364c394f2065145c90518e4c8ab94f4cc20c2ed0716e54c558931a64dcaf8ef13228c9f8489b24cd0d08b08b4dc272899ee18e5a93321a32cb31652d64e4ad95f31e4fc7997320a55ca78b19963bc5c93310b4344352b1574bc2bc85a0e216818fa266266868f720e2e4c887d0cb26e8593d59d35)
(br 98
(k 6 22 0x6d8979320d926445196534b986f29653c1269d8caa5e1bc6d9092be9989e9866b42e9652fa51d130c2a8e0a326565434578611654cc5cd714ac4f55f13354c8189525e042a5e4ac15554265892fa535452b24143e8b5)
(br 137
(k 9 30 0xdb13d33c17e2dc991922b45994f364ce8829371661bd030912ec4ec3f82ad075844d4b0a7e2c2b384695e0813dc648ad306af859a9e1267785b87d4bc4d55f60c3d98710a58caa97121626a6c89f95f4ec3dcd30ba1eea696551452c8394d1b69c8af94f1de2064099b27e42c584932ee2069783987228a488d3286be82ed6115aa384f54d27659ca78ef112594be92f2c257ca38ca15e1cc5997715634ca78cf2aa6749ea6e2aa5acb2838afa2aa9b94328e3bcb0aae1222ac5b8f726e1129c89d9372ca5984a8f255c6c8c309a99e4ca1a21615e6d96527640cab94d13232c978d31de30c569853221269ca0a9985553513b0a3b0640c5d8a30ef2763d86b9224bc3245da0e9a8a3a1a12f4ed0b13534caba660aa4bc8387f1125acae8bf1e655cb2a9a27a7b8978ca21a195372e40ee1ee499391352767796713541c97a662ca5b95717e57c1e65c95e15e6584d5332ae5cd4d0bb54c9b96a17728e5c4ba97d25e2bd330b0a66234c08bb2de5d54d04ca662bc5a9793224e4ab20a54c534b92ca36464a1215f4cc1734ccaa94b51cb79531867789e95541c5a94f0d94e44e53f15316a5f89a8fa67435d671661ae86851d334dc15f4f5330fa5fc5a9472ca4ec6c9672de4d44d49da0e30ca789ea7e8589ea5e08d15e2e46ca7a554b59850ba6b4b897d2ca324868b526651d0904290d28ab595514f15e9a85bd553642e645a7617d21a9aa8e52c3cc4ca6e2fa594648a3aaa8489d94f27e55cb98651724242c96a7ba560bb40cce8d71b64ecab8ad172534848b6a162d4c7)
(k 8 32 0x2e56516516e264d3306434f71ae234f30932e4434db53c5ad7314652c216a797628a434d94d426eb290a28a7397119d54c10d30aaa885afa6545c81c4f72aca98aa9b252c5f9734d4b88e758c1eea7a7657c58d4d0a7acab689a94f0f74ed391392d64cd3f0ab2d697835d3313b4d4738db192534568b5272838b68b995f4cd3d05f54f1a65bcb394726e1f4a69ae5cc5d95f26632c4196d27e8185590d27254ca78e730c42caf84dd0b1564a8bb30a6b4b897d28e2d4b28d9424578ef))))))))
(br 48
(br 140
(br 130
(k 8 23 0x9323e44c3e88f97e122678650b732c3dcc70a2937206a395b26650ca72761ae29ca293b26632c479790fe2341228fb1a1f46795612247c752e22762244294a4ed33091a8a5385711e2ac2ac390a2b1e0c875047a76a68450a294e43816452a66bc8c72ec0ea5d8a52e22dcb08c730c33c524db0db3bc8384da9e12689853a062266b855a760f71764bca731c20c538ab16e40c338bf28661855933186214638b71f4c90f71a63bc7385b9b62d6574b197d13236aa394a31a468c6a661ce3a8c32e21f529028c558c36e4911120c42fc992861ce978679361f44686198e18e4285f86799235c699ee23e9d8cb1c458c4dc4c9ae4bc55881a2634c538c28a74ec2652316b2ec618558a74cc58c752e21b43e98a0538ce26cd19a130a19447d872d662d4711e20644c114c535c35c8b08350c2347d0b724c2dd3308f1d431a6d8d320644ca29630ca1cc6587d2e21641689a30c79)
(br 186
(k 9 30 0x4bc9d9332c22cc3259b186254751564fc6b8c721a5f41a91f12f03b28632ca68b30ce24d3b1ae4fc4bcf70169760e44685d32a4fc86a3e0cd8763a8e709335ca199530a9997d244a288916e2462666495f29253cbf8b6a5e3162cca1a7627663839d2f17f4ec89089a5e2669d9ae17e4c86b86ba768f94a1e45c81ae2de28c658ab1cecd8ea2768692204ecbb266488d320619e898489ee3a89d9ae31d713420c933c6b8e70f619c558cb11e31c8d1530e4be8b711211b13344d9d2ee604dc97f2a614331c3bcb34ec53c9d9ae25eaf84ecbb29e8f94a1ee5fc54d332f253ca6a8a2e43c8ca13312f1ee2263b8bf1ce35cc911e528831722545504886591e3a83aa3e11e9193f03a2768683d32a174a48792c25f46b8489321342a8c71122e58d09104ed33244178871962fc5b8c71ee5357114f224898a793b17111248a5e276534ca8c72c2c689513b2644cc4c9062769f8792d44bc2651f2464ccc509db7225e4ec8f956276af853ca71325249797918a27644cd75bc4ed330c596f4bc654a52bebf9a10f751444c8f8bb1714ccbb86e4996dca2aa6132a68b8b1a1345ca7a1761530b35348692636c54d9d296604b89433dc4bd4909348c18a8da9e2a6ca90318617628c618cb2fa2365390d20635d1f13f57c514a996b0ea5fc6e54d1de47c6b95f25e7382ece714e44c81a764cd2b)
(br 162
(k 9 26 0x21c9da0631e53c6297f14721cb19952f21ee57c5b8a398a4eccaa6e3393d0cb14e99824c5f9ee236a69530539ce6193b0c348c3151314614e6b839d47246818b19534cc276529de9586d89b11e28ca187d1262525f947264264e716e41c8688f0c32fcbc8870da2243287d29c6787393b1962148d1de35c830818c34ac2d93319e5586789b92b2fc710959ee40c678ef0f735cb30a794706757c9d9130fe528bf13336c4789b1de28cbc88519e534bb19516f16b3bc9f89eada21ca788f2be5285daf22461ee5d8b32bebe846c7795f11e5da8e2c610a618ba14e4c87b8a72fc2fc5186f1232ac5982aca730c29d3b2542cc5d89917ea683299e48851c5d90a35cd099504a0d47788b17e31c598890fa4a45b8cf1131146297224628e3dc778b326e59caf8e719b33c5f4650f72945d9434ccb68998ab4ac1ee9985ba8e55cb68de09b51c51cbb53c4cc5daf227651c7d04797631cc317d186a684fc99a3633c7792b0ee19eb38d727a2467b9490e757c5c87d29cc9)
(br 98
(k 9 30 0x15d286039a5e31d635c45758107553c256b193b1ee91853d432768d840d632fc58c2157d21a4c93f18e12c5b9ce33c6984fdb540cc08b529ec68574995dc29aa1a0e2bab787d0a305d2dc9d9120146146395d2fa6545582fcc7050c850d64190d099224a38cb14a7b8ab92b17e458a31a60f283ac612b58ca78bf0835f5031815dc210a7a8e1074ed0d14f5bc5a8b33021f429d7d32a2ac5b8bf1470e746c63cb717e2cc458a30e730c5bccb12331c524d32761ce2567b8d32aea683ca0e0f281ac6132bb85e13230c678bf14a654ae84bc8517eb193b1968984bca3a3632c51c45a1a604bb8bf0ca44c449530870de40cae89918630a4591317e5285398e03b22632c818896d4c28832545a8be9662265193b09911320c9f84ca6e65444cc28bf4ad4d0fa2c85187a20658cab91316e0ea6589b9ce25e838294cb47c2c6bea56266a793b0fa6b858d3732a4ec6988323e33c5acf708741c6d55d17d4fc41d5715744c2ad710294aba36b193b19e34c5190722697855c9da5e47cd719c2dcc288914a9e83787390e4ec9e9492ec26c42971067a26256819230ee20e8d8f71031565c4e707a4c86d0fa2ecb9)
(br 58
(k 8 27 0x9e97633a7b883136079574a725e4ec2ac8387b10e0a4a38830ee2fc4785910730c2866593b11e3728f8290b25a4bc9a126e1a6cd91354caf93b1532fc2456f09124c4fd1b1374ac324a716d10a978958f2ca81689bb2a50d81295b5058cb51e5610916341de3dc414346747798d20e23c73a520572148f8c33725e54d16d11f2d439886a6639c9e8a725235c478592643e88d05b4618bb47cc5859286da88f2e25849502365a8994ec4ed2f1ee40cc093311f4dcae8711ceda88d1ae324cf)
(br 194
(k 8 30 0x4cc8694e2cc558550ca2ec4693725e4f4d691f19235c19c6749b94e28e8f8819ae5287385aa66448998b511a295954ecbe85391f5e457c7f0851574bcf70912924a852852912c0847c9eb2aae88fa561710be8934ccc39a118625ea38b52e25cc4bd436741335f59d296324caa46528b891f3bc296c0a765346543e85d0c460d030aa134a4816a7a06b92f295951ce2fcb78d320624c0e83109a0943e84c88a50c5c94927a194a394d5744a8528ab0264c751c9982565b932324ab11630ca1afa23e2a655a1a23e9d81097d5842664ec3b25e4dcef09babe5fc7792f2765c855cb92fa30c649612baa6857d3326e5e4618d094a9e85388d15f4cc8688b1862545a8ca42ac60ae9269b8aea464bc5fc658ef27a9993b18689817448ca561cd0953187534c18ab05991f30c448b929a35d3b2ba4f4caada28e1745b5710aa194468c91ae5f4cf)
(k 9 39 0x23c870d4978dc9126844dc29ea193721ca593f26615f53cc723654c77961674630a7a469e891aee2c66b865a261232456d654133244a594327ab1848ada44cab077ada9d82247797702a24cb693b256ca8354a4a500a0cb1ae2525d8c920639c0a94a1e81568f8739ee5c447d0327a2349d8cf6544987100a20ca393207411f1647b8932522e23886b91f4eca506b95d11a23c99054418cf1764f44531a53447c2297210729453c5f4b896b1ee41cb3aba58441889035324af81d08a23e3396f11f50c958529714a595226256b68b92766341eb0203dd1f5b4c088f196ca86214e12f5b4cf3024a49987f20e0795b4899ee14336ccb14a2e94902e8b312b47d6d0943684c89a1f40b2be8570352446388319234c839032ee23e6b91331a4ec7795d27a09116a22c2c867186528791062eca795f2464ec448a72562641064c9232564ec1c8c9054a392905292223c338489ae176af8711ee31c448792464a41e5471063255d31a1ee47d4d04117446b6a17d654af92931a53455ac229a6d4b90fa42802d2568f9922d43c88fa764bc1e52919e20d9531a5349e9571721f455047cbcafa214e72ee34c12253494b72154c09ee176245071de2c68184896a2664ad130391329d853d2b2264ec712c21e4534bc87d2ee44cb88ae2e29e84ac224b99573dc949716e4388cf0a52ecb08390f2b685d91e076a394925428e32cdc94a2529581091233c5c867a9a20c6507f35a57c6791f2526845b4bb1066350d)))))))
(br 148
(br 92
(k 8 24 0x8399d246229491121f56d0858f71de41c8f87f0b74ac33cbb21225641cab2144ac3d0ef5842656d17114e3ea562e299840a3e0b20a96110607a4590908a1266782d11226c65084879a16328891326baca18f5944ed0d065524215090854dcc69610852241685d29a738102ce94d2fa2dc799630722648507a35d9508692b102514b68d71234349997d2d62dc851ee1f4a291f2da79aca534b0995086ae28382d112da8ce86a15434c19e8394f1365d88db2a102868c70b21565987b8591669185f4c69332c2da99526e7984ad6d10e2ec408a719e31c42a165a834c991ce29d35)
(br 68
(k 9 30 0x2fcb383596a95835a6e17ea187d11e16a2945b8f747c25626e57c4794b2dca52921fc7399632a4a85cd2b6d4514d68d34d416a2fd2b11e17e4aac227e3dccd87d11e3bcc696327647c7391b48c2d44d51b28aa385f48110a674c696d08f8b224ca52ba5942ea1a33c3d47c798e703a17c9796a6d45358d03d0b4ae94f1de2fc3788b10a5145387b841d9547c278db12643424cbf2ba1fc164d328e1bc52d2f26607332d8d1e63bca50b696a1088f0a51024d9761352c26d47996a16a838838e70955b499099674254ef13616a2650d0ca9ee41c2a8cb2d64cc458a30fe214778e728a2fd430810b45385d20c10b29c3793311624c4794a2cac689b04221a519ae0ba20e5a90b00a084518da965264a293507ba1aa38d731c0a66d56118e35cec9a109a744d69b939a7044286551f19541c9d94326e574868c7674a382129a5b5090a516d23e5b9c136a10a6585fac2424524832661f435ca728623e29c378bf126424bb08fa462ecef41451406f514998b24ec9b87d2125744d89313239c12b3a5349a9b511b5848d)
(k 9 30 0x10d2d40f324ca528a5f93b23e4bc24d490b336c2ccef20e1ee458539ce1ee678528a72dc524538fa1096549a92a0f6478958b50574ec236a4ac623c8690528a428c710526a4349794533aa38528a723433a2faa4a362d43a853a0e28a9190920a42d71010ea4a364d49d94f0fa1fd2b1492cc8290919e42c5a8c711e43429d4716432c638e0a1a5245f8b719e3bc739070b7414da88f2121f45248d28a6b8b285d1352ca39c7792f33a8d90b21212aca9450821ce2c90520c5b42fc5900ecbf28d0d03a1346754507326c1d4ab030c2c9e65f89b1a641c63cef10e36ca511e10a0ae2c8e723605942cf302224c2688f2dc21a425c135c6544ec592541062fc5929e07453a0a14630c35ca728a2dcca88594a214c714551c29d35083aca2dc959050afac606b2fcf31de2545950716d4aca5a3e256a28829ae20e9ba9220e1ee9589da161ce7989b11e2928689db9a2563cdb512b51c47d952d4991761764ac41d63255893dcd89bd2665ac6d8ef20e734b485954f5f4d098d10a5750d29a2c2da895a164241652ed072164bc778f35b424623d0725e31c778e719e4dc848849263cc4c883a3eca84d44ca1a29a8390925e634b6a8e3421cedc9b1312654779b55142dd051630f64fc9793713222c3a88710b3cc868b30851fc1661566597d584a28b73dc50c7b93621a4786598e28a5243fa8e52841cb083d2947390b00f5652942ac8b1863bc73884ada9585d9062da498ecb6a1f42942552b26666c3ea8a2924c8bfaba145294a49e6176c694767432c8f9331ee20e5d83dccb22c264930731f42550935c41ca491f0fa534ae88da6a4144989b1566d4b090923481)))
(br 134
(br 164
(k 7 27 0xb5b5a51cb09894d4d19a139a5d4b899d31a5f4428c52ba53cb28ba9452e6998cb2862668496d2a61ce3dc3dc5999e29ca3829aaa1664a89ba6a26a2ccab14731ca28a38f718133c5d8cb41d3b019d072eaaa8f71ae1cecd8b3abe2cc59caa9e6236a796d2a61e6be83cd351de194932d21e62cd3707b9551ad3cc83ac65f89d99620e35c598c30e75547797d17ea58a38555074ed4347c4ecaa89bb1257ca18d32fa4cd3f)
(k 9 27 0x2e62e20faafa660faa796f17e2764997907d61ca188da7e5a42e44fd734acab82fc5393b4ac9f94f2f2738af85cb42aa853d1b14f4ac6297f2c66d4725474dc53c2e65556b4ed890850c339c4c8a326e51c53d1b22642c598ab0db57c5f8930bb32c39c8dad64fc798629de0cb29c79a66918a79812f253c6d8591362248b08f9de39cc324439c5e4448cf47ca70351f439c12239d6b146458871ae53c53a560ea1c86183bc751ae3897d06a29c5cd7911233d330c70942a8450e729e55c338d31ae44cc193b19e24c9592a15612a23ca50f622c254b308b4ac4d8911332248109305403b90242d5529e26cbc8890b621c368e72d629d8108a2441c9720fa36c3685907a0840a8250de2242a8c3156156584448c32044d03aad606714a388a330c70557075764a78a70538a530c591125e44a8b92645e4528892c21b61283906a1742284d0da39c5582ae3a93238881024c559575553300a6b47382529e5e43886d08a29c4c97216b204538391f4310c31631e62769184caaa25447c95a266248916304d22441081132e682ec3d8c72244a8ab12360c6992b5cc2663ddc12444ec91907256b083dd2b11e48c7989111f28c53d0726e73847db10cf1de41c598a74cc738189866244889546c60cd88f32ea34c3d8a717651cc79cd29e39c1ddad018912244a508a6241caf22aa33c698c709339c9d845112244b90db1a63cc2e53b2ae2ec958e713629c58495054b54d41d44c88f19e1f44084d2760ea5a87703147c658291351644a8850b092b2a644cc294a5c44185f8b26283a9661ee23c418e70fa2244c8c71c479))
(br 132
(k 8 28 0x3dc4c8ef54c5388f2362fc638d31b616641c1dc52cef46d2f032a365c846cbb33c4ecb29ce10754c599ae5c4176be8a9aca59ca78ef0fa2fa979732c661d3311f0e74ed4718530e60cb89472e64ac6b57550c28e43a7e2362e235c698f7256a3aaa17d06546c638a72ae6ed1f29e2fc7b8c32c226c5593f19e34c6d8d70f23150508da8e9b8448bb2f25342249b85585d91229c9b94a2ea3c8ca90a15662824cf713230c5f8d71ce29c204ab1cc205b511e8f83a8a51b6654af94d1ce638a69532be50c9792b4ccb08114c52e4aaa7a38214a4dc31d532242097915623e114b904094a2556142c2d618e8f87ba6620c378db1ceca85db6a1d425639d950ea5e49993758c23e9daaa25620cda98f12639c9ba5e534268e214a14a9d9832be3bc97897aea624a684bc851465cc8f87b92f0bf47cb994a1aeaaa261727385d89a64923)
(br 182
(k 8 21 0x1d11c44488129a4accd91614a4c8931e624423c9d92a062a78a70cb42c47c1548cabb2a13b654246b5b72216276dca3e5e45bd4f11323ea59690c711f44d4d1234bc584a70a512327632db941d752920e229e229490aa4bcb78892162444a94d614204b91131616e4838c911f19548dd112a534bc92b1729b88993d0cb41cbe8c50ee1136d52b30a604bc89193b25661ca6a6e6742fa48db933a9794913b2545ca8a27a204a48b315605fb065c44795318e44c0c52f4f44dd1b294648cf172818b5)
(br 154
(br 137
(k 9 30 0x5aaca59c3e8d711a5ac3d8aa94d1ae2662ec6ba76176648778f729a5b9032242062764cb0a0c3614a316e2c8a984498e4dd1f0cf1ee2ecbe91b34c19e998c31de35c838e0b4253c9796b3125744cc4c8d336241c819a329e35c46895186c2844b724888189314f1362fc4c8771a64ac8f86483924419e2ac8f9020d4bb02a92640c895546046d13b1142c97206f2ec558c31331ae528998c347c1aebe9660c3294e69452d6574828952ea0d4911b92e4710ab0b709351d552062cc9b93f18e26e16a9d9ee1ee4ed2313b42c206678bb34c4cc499ae59d610ab1122dc5c9b51921223bc998d721641c42c8f96e34c7baaa09b1925c8912cc4d035c9147c8390308b4dcb798513753c41cc309bae6584b711f2766385547793720e2fc6383923e1c4551925ca7a2fc859332ee1343f88b0ce4f4528559ae488c31763bcb385da0e16a1884cc9111a46c8916e26640c6b937216c182244f31c1122ec9129e2dcf70459222ac6184d0bf26424c9b18e13d136dc96638840c930b547c5987d1462ac5b9720c32fc838cf1ee22424d4f055a3e478b710719e5184489a2664d99217e36c678990932cc618b51723b840c7792635c558f611f3243909934d79)
(k 9 31 0x24c2f95535c558b514f3dcbf84096b4bc53840cc2a9ea386b1652fcb98c34ac9f97727631d0b36a33c73885885a5e4fc5546989116e324ba93b53c799771ae9e87ba0a3bc2aa3dd3b14a5bc5b8bf0fe11e5d8b928a42cbf9472ce35c3ba0e5e4a48a78204478b919e5d8c70bb41c779af1ee4fd3b28e09135caa86394e4f4978a997630c55a0621627683a4629e2a65250315530c7b9371deab82654f3cc132a78b71464cd2b0819652ac538d710b186234648831162ecc710b2dc31cb30bb2d42ed4f0ab16e2646b97230a18ec39772ae204829672a62dd2303997e9b86393d28c77877a76276738799ee14a998859534ad6347c16a5ace72e63bc858db1a630c5995718e40c4d9610558b518e3bc5daaa40cd19b141ca287797e59c3255b15523e52cb3a8e292798bea565e433659c7baf2525370731025844d8ab18e1ce5c8cf1e663c3bc5a8679322e4638489e623e29cb32c21774dc9b13736c4bd470538c71162e51f2c21c46497660d792ca2ae0bb28c558b312b2dc7b8f347cb0a6623e1762cc6d89b2c2998f328a9d83ccaf9813166b45e52f47c5e4c4a9223ebf8c713636c47cef2c25156b17342c51c6394b1765acc189b2c236c739572568187384092a20c3e8b719e2cc858f31554ccbc8c71b626cb0986b188f8859562f27b9831b61ee9d88f39a172b087bb9241c23e60d5511f5e5031372cc47d8b11f59c47cc78bcae6ad831c48a3e66cc198f4bc779655751b))
(br 90
(k 0 0 0x0)
(br 62
(k 4 7 0x2dc468ab10211ab08ef0b759459549)
(br 164
(k 4 9 0x95b0e53cae92b4ec9989baca554a38b9)
(br 206
(k 0 0 0x0)
(br 178
(k 1 0 0xef)
(br 194
(k 8 24 0x7f64ca797f2de9d92f1ae24cab8ef3825e44489d89da9e31457d3344c41ccaa3e0c93422046991a216192685131022be5d85da465285d9ce0e2558b90771af47c4c899972514858a72f24dc685571ce14a6288a1884cca79ee3bc6b9c1031224bc8b92de4dc73ae624647cec8891866d43248d6243dc5b8db0f7324c78e7534256a294b24620c5d8999925547385523e2244889a9e822454d131062453d0a52141e54d10b4ac6185d089a7a4094732c1322e6528499866242685297614a4889189590a5c889a9a14e2ecdb4f4a38c940c8d981)
(k 9 28 0x7531c5c8739762aa04f29d6f41c998b18539555bc958833144ec42a8626e4cc930e72dc798999de0ce7b8b9a169194d2f21552c6838639562dc978f71ce5dc778f30f335c126b1a1632aa68528aaa0e314b78934ed1f09a0449615746d57b2d24ac69d7117150cbc8bcabeaa96f2a62e45289994f15f55c55d1f14d31c8189b95d54c31c9f8ef23e91b2a18e4cc4fc699231b62dcab94d2664ca5e15626a262160ee998b7a0e4bcab8e72063424c89d94e132bc8bca3e0f32665294f1265bc6489914e554890771ae9584ca9a2e43368f97716f2c23cc6495533642d230bb26630cbb9710fe5a4958ef11f23c32d232be2c23394f16f41c5c903067206534c707529e97a26dc84d5d4226047a8683a7651c628b329e3cc31ccb48c48c6b90742c53d571ce9f8ce839612ee5fcab95f13d4ec498f319259c598d719e51ca190b40c29ea1a36266c094d2fa1964f46054728659c83899a262aa4893b2d25346ba6e226226a7840d2341ca689ea665a4be96721655c44d1b4bc18e3dca391b44c5c89130263c6593f1ce1054bc658c51662e46b8912669baf22765bcbf873a5e4dcb98daad2081ade9193b07393297aea4cd2b51451c33d2f27e39c658bb10b48c8388f82950316614a39c798ef16e3254f48c6b84dd2316e29e5745ca3e14a6595744c5ad4d04dd0313739d232ae246132b7a3e2e44bd7908f9b5264c3961256a9839d45172b88a9a9a2de5149ba9eb1a7a039a3e29c51a7a24418899216226514148a71ce584ab1555e48d8cf28e618a6923604bf)))))))))))))
(br 56
(br 140
(br 123
(k 8 21 0x2ea48c5cc9b8baa66534a38dca8a578ae84c95ec28b99451344995315d5cc998b32bc32845b061ec48c9108f50c36d3f1a682828a9991a34c4a8bb29a2b4ca87514a42863ca795e11443a560db35c99a5e52a663a8598622ec3d93d28651c4394f19e134428d0a8a29e9b899a0a48d5704c95e5acce99512232a4294f12a3e8245331162544c8ae97e21c2fc99a36192a1897a561bca78b19768f85689b11e50c4897717e3245c86d916564a78bb2467382948688f2fe5c4a398528a234558b30f29988b256534cb)
(k 9 32 0x7f35c9d88995e63c6d8cb12a2cc6196332a4145ad1b2b21ce979231a61a615e9b8a39862ccab9050b34bc868318e71325c9de2061265992b21a1868d8ab10531c30ccb07f41c1266192a28e2b42648919235c264358498ea559ce2ea6559d17219d07f21ab19862cc39cab1b9112638cb1031266b856aea1128394a18e126998cb1ce2e53b47c0ee47c932565849b8648d723c1d50d11f51c5c94553c3bc264af030c55a06829952761564bca39232564ec6494f39c77a3e174324b90754f42e54513407a448a518648c438c91462ac6d84f5d448d451661641bc3d2440ec550da1861d4850429222943929a1141aea291a1229583995a0c3266ba861a8a25ec195f0bf15c4ec7318e10a53d59156534530a31363242c85505255c5f8b30ce2b4578890c40911d4578ad06aba89a37230c950738cb16624c7528a1342a8c712e214228af15a192449160911944488d086ae257c2153b0c922d3310e133294ab0c35341e8a288a14a2a8956145141ae7392320e22c41cd34cc8f88729e5d45682d2e4bb0ab91a1571ae5788f2864bc59a0a114638ab1861f43c86493705f86211c3999511a5589729e1ae40cb31b91f4c292215e30c990990518628295a2e466c324ab17e2bc4c90726e4f461a8a08a4a823e3a830db10ce2b4b09591121cc558c72de43406a76112298448aaba8451595145c98525e5d85c8890a31942a8950ea2fc978ad51ccf))
(br 141
(k 9 35 0x4bc2bd370e74cc1862e43dd3328e39d5b25e684c597d2ee40c5c90511630c0e49524440d652ea0891ee32d7966425e5f4b29752ce2c67b922b58d9b228f8278f61332b65ccbb87b99228c479372d6678579de2e43bc8b08b2cc24ccb0ef2ec2b44d95b1b259cc304f31c0f62457918e0e4264ef18632c5d97e8987785ca6640c9b98f2762f2b996b2b6c1830c6787995f15a998670fa2fcb9ac6ab8578b59671862e45d877a6659513515350cf0f72bc69a9e1554cc6d90319659c5f99918e226778e727e314d786524634c4fd4f58430c2645ac8f87d2ea2553b11f3dcb282ad3b20664852d032163dc6598b2ce2fc99a8e28ea2a6a1b230d232e2634b1882a6e53c62a0e1e60bf47c5c94b2661e6b98e71de2ecab95b36a4ec5cd6313b206b08ab9b241c9ba6a214b89655341b29bada29e41d4333a31a31ebc97d28e1225d85cb221944d87d08f9e634c858f72ae31c4198d5cc5bd0711328a34d3f13539ca184d46398d06a2cc62af29b96d0d3176a787793b5c44ed4b13309941c73a462b623eaf869a4652c264c730c2f231c658c31025845f49d92a41cc2a6a12259812a3a9074d4898d328c4486c84a2e42a96d10a53d554341ce23e24cc32063cc4482bd3312e4344d8a316632c5c8f322c4c96f28e41c59d1316b3dd3518a5b49b93f25e53d2b09b95521619947d032c21ecc198f02793f3165ccc1aaa6cd3b1831e6c881f4cf1863cc47cbb2662aa224ad9ee51d1311309b40c858f74bc2b458d7331e4ecef059a26b2a6a674428651a6314a194f2daae909)
(br 143
(br 154
(k 9 27 0x29e0bb254c331d6756c2ad0b1035dc838264ab3dc264ef0ad2044380c55d1e625c478d91024693b26632c7385585f9462bc6c88f30c3bc554c315a4cc9c92a07344c44c8d1060965188703958c9d88118e42c658e735c2c66197606236430c9556430c5696615631c478c33241862059918e2b54f13c27a4c87f126332a7822916094448498fa0d4b91330c742c6593b1ee18ea79372942fc28d0710e1dc0b42b83e95633c9e84597e3a883a0617e8297d0c325c2ac5994a17e2cd3710720644c4ecef0ef20e828458999461a8e71ee478368559164343f8ef1ce594208d930a4f44487711e14c4b887163176618e618506252a9e03129417e3a9464c86c4a785921a5e4459b25f43685986a1f49b84125430ca795a20e0e459972488565031ee42c63861a0e5bc4156b15935c5c83e9952ce56c859552fa31699b22186dc9371592c68684c8a51722b4ba859b2230c638cb53c2e6188b5ac6554a797726e5d53d0619163cc40cab1852ec659750c3176664e08cb1221d4598b927aca8a7a1620642d6b0b90992ac57b222ee53c448cb1768689aab86b8f7186322818ef20e4cd2b)
(k 9 37 0x33ca690717e5ec7b97648cab29e1564585592e1022c8670de1563a83a91a23c950cb17640c7382d1de33cc50ef2bc19cb30b331c1d48326e18a114b903a98633c195632442c65f855aa631c479371461065c93218e224599921ee31c4a84a873926214338c703150c810e766421430d13206575a11920812a64286f09548c4c85518ec28638651263250b12336419921595216ac848c89b2a9b8b92b42b4a78898caaae6290b36a79873830c7325e5e485abe1912ec7b9232162fc818af2ac6485593b31c4242ac811bc6e46390e06247899a6e0bf1968494b14b41c1fcc313b26e4ace70c348c41d6d12221285b2a0c354cf308f53c2bc6187b8839ce5588f0ab31c992942f6ae8c32ee2e4a78818cf216488392ae2bad092b26618e84891ad60914dd3b55415e20e4892b0ca204c595310a2ec55ca79332122bc3f86f12e30cd083910e24c2a885192194ad2b23a84517226a7a1f4b281d49929a174ce82da9d97d44caf9232563cc30d0713b33c132ce84c98a245b50ab21456491b822e6998aea6eb289509db7286832b22234226559471ee3bc7397f18632c648bb1661925689129e2bc3ccac9470f35746188f18e39c32d0917f18632c5da0e099212684bf8b326e4cc7725e7b94a2662b4648891222689991a276678229b214a2a8a792a19e1ae4ec6788b186558849ce26e778f318e18ea782444494a33d0d1094ac8561448c4bc951e6314e884d2d657c169b90ea0c76147996f26e6e4a54f45ec2d63aaba63c619332be11a8494f21a04f6e49599d30a0b45590715a48c6488d4ec48cb7aca2ee9baaa9c905))
(br 145
(k 9 29 0xc71865cc958ab1a623c9b9652ae4ec6592f41c1862e53d15a4ac9b93f1662fc4c8c553c28a23ce71965744c95e1ce49851a8e20e39c618b9336324ef13b27e2ec579b60ef434f30d320e858798fa1a615683a0a064a2636c578b58c5264858b34f413b2c6aea7ac787d2ce674b29571ce7b8364e71663bc7987d10b43430d471b63dcaba664243cc7b88f12a112628a50779b22267b88f2643dcaa91a18a2243dc991b232d871ce15613b314991b63dce088991a55cb68e731c30c6c96f2ae2ccb38f325e39c5188f1965d855a562a64156b0448f7294568579761469d8c315626434c9311a39d090bb1ee24c4dd551b63cc658e733a5849da660bb41c6c973107133295854f53905c92f0b09768393f0c54dc26a7a51c27aa29b214a2cca393718a6389b94f2664aca39071724c8638c32ee55c9994742c3ea060c73dc799670991e67794f16636c3250b1721b28184c91e29e44cbb14f39c42ccb10b43441c7ba6621617655499a0e3bcc31550f744c6593725643442d031f535)
(k 9 27 0xf70c910b3cc4c8d31b614a65a9e1761166b95e4e41fc9baa615e9f95f0ab39c6185590b26a57c57a0e1ee9e94d0ab4bc4d45c97e0cb4dc5d8d327e4cc61a0608b10b264514c30c32bcd09ad0ea5f50d17eb688689ca7e2bc3dcd72065349ea761736148392f33a0feba9ad1376546c9472ca30c6b8bf4247786c84f4638ad2da314d90d94e42fcab9074144f4aba7634c5744f4c528e4d5032645d8850bb0771b26386395e664d697d20618c1bd670fa17231d350af28a2ed6d1572769ca9e15757c6c97d26e8486cb3a1351566b90920a4f44f4d32721ae1bcc918621a6d84c8b93bc978a2a0611a51c6513d20a5683d85d94d276276a399e13464d0b0cf4fc244558ad1dc2cd772d628e15e779862d623cdb03b99e41c6b8f72166987b94720a42c850c2a8e4fc6296726e4150309da7a40d2f0ec2ac3d89132c2c95e2542688b102244618850cf3243592f1de36c4d50b10b32c28c5c8fe136598515070c95850313721a414658c9364628fa10d1b2c286da7a2ec6196155c33c33c7b15a3145589114a1945c94517628cab848832a7e272ab8b30ee0fecb8ad2c24dc849ae29e4d53d1354bc51ca28db40c27e6b9961b68289fa1630c35c51d8712e56c51d730911dc7b856a7e1944254d2ae4f425d0525e779260c2a0ab292f172534a289ea06434ab8cb50d3309986b8ae5789eabe69c26a498f33bc2665ca8e4dc4cc1fcf74349f84d4b320632caf8db266a782ac81a6a534be8a518a51ca295f1761569e8651725f8af93f0fe2fcc309cad64d4264d94bc2bc7b8d70db4bc698c310227a7789ea6e1a63bc4c97230a868bf21651d094ad13)))))
(br 72
(br 140
(br 130
(k 7 15 0x5654f2061b69196b13f54c46cab1a623e9d91309194e5d82c68d97e34c819131662ed5d0539ce48c8993b17653d2f06495347c599712c644ca294317628a919861ce634ab1575c47796730a54d592fe44c39d1b12f27650caca9e1664ec838e751451436c9951c23e50ce71362cc1ccef0ab27c6994558d33)
(br 162
(k 7 21 0x1591074ecafa6653c29eb1a462669b8a793b266958ac8fa5e43dcbc8c321c9189a44c818bf20e4ec2e49b8cb17e0a8c905a234dc88b186194ab0854ec1e8f7292539571961fc468930821e45d84d1b52ea32a7a0f25e46e47d51c0625c8a397d29c3e8bf11a4c80b25d94a4dc958b3226084778f71ce2ac428ca8f71de6d4a78da1e43e92a2562565d8ab11b4dc5f89953405d3245ca6646c5d94f28e28e6183932a264cf)
(br 92
(k 6 29 0x3e87333cae86f02a264a687b10626c838bf14634c5d8d70ee40c5597d192234328e727a6541ce2ac64b0a1949e87d02a0d4ba89f1344586d)
(br 186
(k 8 19 0x918cb17141c898db0ab4ec2acc911335c20e3aa6627a2ec24cf70ee0f75bd1f292528534ab39c77830c9da3e1ee41cb50bb1ae2b27b8cb20e99823d2f29a574bb8e7186b883993b6dc24c5d8c948c33d1354c5c48995329a32a2cc97859a9e47c55d9b0c339cb5a7617f4bcb592327e30c1c89932ab6a362e25ccb685c53b46d8d16b17154ca78ef2265bcc389db2a4cd2b07511f23648cef27e35c958a19ce2ccbc835d075644ccf74345290d37236c9589da6657db1226054da9812b25344bcacaf248c5a99525411f46ca515939ca997731a4ac6b9130bb1bc194c918633c4c84d21a5357d)
(k 9 33 0x1760a99ee4cc0e4572926d8bf17620e4791f0ee5a97d0b530c174e713217e29a7b8bb09f47c110da1863282fe2e88917e2ec1e87714626432b0a8688d19214e5c42b95d32a2646188f4f4194cb2e230c9992f0f605a2d45911eac8990776b48985c55d6d430c5a8ef10e4dc698d716624c208794ec164a311a0f41a8151336e40ca5a91f2b22642d4595b435c9989b91b0ad3bc7385391e0d4b68992762c9991eeca8d6a921952a63dc0b23197617643937292168210654340ca18c65822434410b199529c6188f292434da8720d44cafa08690e538c3276107434b51324284dca71664bc779b51862fcab88d1531ae8f9130fe32c498f706a32a4295933210432a7a16d23e234a995910a5f4bcb0a224dc84297d3dc5d29411a429951320b41a86d061a0635c2d8e712628c658b5294ab0bea4654cda8c328e2de9d88b0fa44cac83535a5b4a683e96a2241e87921a604dc865254027c55a6626c9594926e18664853932be90a4ec5fb0a0d49e82d13425646cf714d4dc7793b1072ec97849a6619647d5d054cf76d4618d311e35c648e704136c2955d33257c1054d3720d44ecbb0fa134c089b8d74cd9513340c3dd130a785a9185a827c7789314d3dcb51ce2661a9036d46b87ba264289b873112264478bf18627665a7a11b6e41a8392664a82ed0316a4eca6ab23a8226a696a6e46b8ef1ee53cca9812661868f9491ce40c53c0dca3661c5b10e534898774eca58f72ae186a48a698523e2cd372d4acada0ea9e8c911a5f4cf)))))
(br 134
(k 9 30 0x15713344d35644a296f11e4fcd883fa6e76422c8928e256a7899a0e126738599de19141c7b94e13b4ac738b221651ca98ab28a3ccbf039d2b2144f9721462e46f0750bf2ac990f70e73827643dd9117252c32cbb1574cc4290727e9596a26a5145f93f30cae94902e8a52da9c8dca7e22430c7729e5f4998d70a55645f8659852b2559371732cc5ad2b07544c4ecf70c31665d45a9333cc8582ec59ae621621c5993330c1dc5d9ae0b25f92b0f758c7045ac998935fc8918111e704950998cb1ce21c778bb644d886a1633cd4905a9e64cc838d713232dab0618bf1d4c09590a7224a30f353d350b1a665cc838e734e50c9d93f2be52c9b95d54c1121f43685d4d44c9728f81e642c1d4d71761723dd4f0bf30cbb8a99968f899afe10e42d5529634c6d847cbb18626ca78bf1a652c438db2925dcef15f39c9b9074d4b689aa8a28eb88b5b5a30aacaf220e14e518b91e6166778a38d939c6acbf0f353c4c84488f8892e46590b2d451499aa61b214639c43a6a26a258b530caea461631566cc5395b4d429d770e71e636c8396d30c2fd0b059ae6a28b1a4623ea18838b59ce2cd3b0af94e51d370f727e1ee8f8f3052966779434cc2ac6984c9e65c829d352761e67790717e17e4c84d4539432564ed6339c1761d4a493b4d4a513b5b44ccc30f31ce614528db51c9190b36a5a85ccbb2162d44c8bf1864fc9595523e5f491a9e2762ac9b8ef0ef4cc5f97d5751b)
(br 154
(br 141
(k 8 32 0x5e4a71662645a83785f9160ee5a8cb11e2cc4bac624c0f82d11a2aca38c911e2e4a496b2660ec338b329c4147d1328f8aaa161ce23c39d330bb574b59812ce5244b9e634c2acdb0398ab08252440ac62c6b58c91164ccbf9470bc88965467877554f717920a4d859c6ed371725544aac665c4d8b1a9225eae8ab97e604b59de26614a9b8410fa17eca89b82a26ec28891722544c8ab20aa28bf8c930a4dcad9671765bc5f95d1722e6bca0e0731d4798b31567044c859302734da83514a166a4a560ab39ca288fb825dc47d0b16623c9f88f90524652cafa766188f87d1265cc5d96f1a62cccd93f06739c33cf71de2e47990364433c2fc7792e17e838671b259c5ad4726e1915acf70f311f3dc558cf26630c6d8d30f732c818b9a0ebc84b86f1a641c819331125c88f8b9166254448b509a3dc3dccb1860ab2d5651f513)
(k 9 35 0x5e435d3711233c47d91045a3e5c92f28e0ab58c5d95717f4fc4dd2f28e26eaa8810cf2e4565910d726447cc342ca586ba6619614a6ba5624669856c9ba062044d86b8bf4f4a392f179264208891724cc959e62a64dc9784d28e33c5cb0a36c4f4f71ce0644b92a6ac90b2568f92f2ce4f4a395526e48d07159322554739852565a88595501568fab2c5a0e104448818de21667855b0a27ea9a7626e5d8ad1164ac7995f2663249d89912e28e8387f47c6988f902224618db19639c7b8d90ea2944a98527a32241d2353c47c2feac90728e4ed0325e30e799530f34dc5a8e70bf3dc6b91e2062e42066b88f1ee39d7726e2d49da920ad08b132799232661325259b05d8b315699b0a1ce564cc9865f4a38a4ac68f93707997d1125dd1f42c4dc6baaa4bc1e642c83ade30d4f41447c23ec8aa6554a48d72fa58c978bf26e2d49e9792562e4a79de107295451731790312ac168f72fa1743dc9e8c315c82a3e59c4d8ef15a20457cbeaaa51c8394f25619e2fc47cf7079a3e6b89b1791dc1f499b0213f5cc5694b594b388f99617eaf8b3a5617947cef29e19683899a06c88c3847cb51763645f8a52ac295050ae51ca7b0a19e076408b20f333c2c86b1364acad8b30a61e65d8a32062666b86491634c3b93d2e413e8f8b92ce42c6d8cb16651c5a9071de53c6185919e338678a51b627c7b93322403697e3245aaf23dc2087712a8f8b315a2045748920e53c5ca6e1562e4598f71165ac4c8bf29e4dc8288951427c4f4f729e514838a29de1de5ca4617929e7b9471463bc6c86c98627e6794b20e36c6b8d32060fa4ecc285ca8a3653323c1f423cb52662e49f8db0cf40c2e4d34bd13))
(br 164
(k 5 22 0x236c49553025b4bb8d71a632c5693b2a641d371de61cbc95d2064ac34281a7a2e45a947)
(k 9 33 0xcf704c38a51048994f1ce6c448c4f91314a2c844c8911a4dcc28b32165542089db2a9e82fc8957446c415133242cd7905926426412a5fa6e8f85f89b94e57c7796f08b41c8f8994ac23e9b89ba262b29992b126204679552b42764acb28110fe364998cb1e639c5989328e33c77a8a1d420986246c888986da4659cab891986226bc8d313d4fca394311f17e8584ca6e21641d2b12323e9984ca5e3828d87d54c1922cc4ab2213295965196214618a72b20a747c658d319e3dd0b1592d69f86589948c20ec892b226564bea6628aec8caa6e20e42d2f0654bc9376e49786f14e2645298528a2153d02d90b2e248d3d2262fc4c965105c1014b4ecb9b22ba8ea2aaaf889a5e15d44d2311358c44d372b2614a29052fa5944d0fa46c7395608542c19445a262fc2ad5519e2ea8f84c92323e33c215131262fcac88b2ea0a822c9991a6489d83a24647c898530b21c83d09a0b4b92265b4b193b2665bc19431192204da8d910a6153d059a7a5bcbc8bf1641c89991211347c5f90b32a5f46f12b4dc9788f94e174204411792e430c3a93239c3e9652365754d16a1ee1561a61a6ae8bb16a32299a4623e97a0e5f4799b52d653c0b548c5909333a295330ab26648d9119253c5956b0f719e4cd5509b99e8289ba8e26e4fc698bb11e9785a88f0ba29423cad0ca4145d96b22513089956082c88890bb2d42ad7d0899569994f4ac44c8392f19e2267b93354d390da82c8c88bc8592de4bcb694f47c9d94a5146d8cf08214a4c86cca544d8516b4acd08bc92a2040b2a99371b65c4b58d71265645386c8f233c47d2f2764cc558b910751447c5fa56ca89b8bf14535d0b02c8cf1862ad9507a195215455542645b48153429442c28a5285291e918d729a2e49992f19e2c865226dc82551f0b948c498892f20b4898bb1022fc328da13447c2ec8922631255489af23aa7a2263e89ba3659503)))))
(br 148
(br 134
(k 9 26 0x5f4b50b5224ce8738b52de628b698d12e0b527c271de24cb289933a3a85d93602aafa5a8b798a5b85a966276176276958aba3e58c50db314c106b29ee06559462883a562dc478891fc29e8f8cb3cca50be895a0e44ab6322224738ef0c52dc4d84d9e62ca428b29321083149914a1167b87d18d2d4585090b73ccab03f9b92254709f8f316f4acc531a256658b30a54cc194932121f4d70b292b342134738b7634ae88313e51c7996d0aa1a66285585513215624c999071a60b41c96a266595092dabe95b1ae5bc3e9720851641c8930f22243a9c11330722a9090fa294950618b519634c5b92a22cde8b78671a64ec41ca32c632c590950e753c9309514a44827c9b95b2464ac6996a58cb917d0b24c8498cf4cc10b1654f382b58ab0a52662e44d8cb1562cc4989535c1332ec3c87f3b2134448b22e5650164b5524e0961189294b485ab22224d09331263125a4a78a31324a8ea0c30f30b3072644cf2d418b5a264778ab03f35c254cb1121ae5b8b91f42b658c9b9814ecec97713334ca78890951662ec1c8d324c66cb96d53509b92b23e21641d4f2d477814986312d88c49072563bc7d11f1ee6585ccb52be33d9114f264b28d0ad21966b84ad4f2ddad4d43296b33a634848450ba2e43d)
(br 131
(k 8 26 0x14630e5ac848c75bc9190b29a53c9796716f4149a9451636d44d4a2b16256246b394916e2ac30c5b92336a8f88d03d2e47d04ad495949a94f25e4dc999092fa534a298b6c43bd1b3726bc829912d261cae94f2c62ed6d07d4ec9192f26e2e4d893331419c59d6307d2ce9589198a4144d4bb5844789189929a28c568b52d6574849331094bca493551c5146547d14748c5fd6f16f424998caaba1954acc58b912b4ec9183395a5249995d29eb293704fd654acdb95f3026d43a8ad23e5f497937276574a7a16ce85b85b99628c5d8db1a64cc4cd0913b39c1f5472926b85cce71652563dd1f11a246ca9bb19121c2d44acb1a3eb4839d6303f59447c950c72941896133a2c66bafa15a11663c750aa2685956312b47c8490a1635944acd7534215450958cf1ae29a468c52ecd926e29e4cc8fa0a36a47d4713352543)
(k 9 33 0x11b25665c9d9572ee5b45b9b327e31c5594911b52cc38294ef10e5244f8cb18657d1f2d213346ce7084a3eb1aca2124a829e7784fd2b4256514f2564cc6191f21227d95195212c682ec84a36738c894358d7d28e1ce47cd702b54f5f4b19e62da172958ef1e6315230e74dc16d5244788728625c598bb2961468d93b18e27c22ccb19e1e6779651ce24684a3e1ce9b93311a828778f726e4ccb0a9a11b524a38d70a553c5d88d13630c569951726d48486bb3a4cc698db0d75855d11f2da54cb58b329253ca68831b627c698b69e623e979872d257c53d7327651c999b50a79431725a4739ee6d4619632a63ccb693b2be51ca6ac228e9b8645953145bc8f93316d4dca38c51a653c79a46574b514f29246d350cf0a7a7e58ca196a35ca588d0cb294a6832865849a664fcb396d2e657c9d86ba3e30c5baca958c70b98a18ab18695863a46b29872be4cca58ea2d29786784ad6516e23467a9e4ec8f9091e69b8c88cd94331a3dca68b22a8b291f5743cc9d8a7aee46c47c24d3318659c61d6316a5cd2b27e31c24d374d42be528b2a6e4bc6395d2da1f48f9b22ca0b55f4f723e2ac674cf2ee4ecad92f18e2caae9c11e658ca690a09a8cf146dc9c12961dc2087515a8f89d9ee224978d714f0f42dd6114a56c9b8959b250cce92a0b6a129b8b0a9e1f49a9431c12ac4fd9111a2da5d96326682a16099afa28c5915718e5dcb38a183d53c698ab25e1bcb199b28e8d8ce9326d4705692be216918e720a30d45)))
(br 134
(br 174
(k 5 16 0x1475d4c88b326652d1f14a3a8f708a1ce57d651722ca3d8b6a6e60c6997d)
(br 198
(k 5 12 0x3dca79ce8f8f315557c6995b11f3bc4ccd714726c5988fa6e23e4cd53)
(br 164
(k 7 24 0x2760b9594b497d2ae5d51f1632964ed350f3276a785cac6b69892b64ccbe89daee1ecab9832a60bb4d58f0c336c1f49f1a635d07061d554ed43073aca5ccab97d31446c46d3b51c4ed4508d96b16a4d46ba76af863d1f2be3dca2a7e2364cd37)
(k 9 33 0xb727e2ac678cb26e1642285d0cf29e5d84597213766c1042289534254c934cc598114a513e1124d8310721b42e8a309589b92b4ec082c0ac60e4b536a116b28d70b353c295b102a8a31965a969322594bb08a3a8d909a0b51ceb09d936a644dc8d90de054438ab08a0e4950b70823643a9322e44ec2dd4f0c0aae34c53c69a565a88f9962b68d8c28cf3629996501c96a4ac6b93316e16a2286b0de5946987710e23c518992e42644d1b22ca6a091a3e19e2e43b89b09a7998320e1e6bf8d305958d352da51d590ef29e4dcac8b319e2e499a863225849191b2fe41c24d2b0822dca395b2d40c9451561b4228b94d435a1d58119e46c8f959362624b49a15ac2e48fb6a2641c80ea23ca38d76b4da98516e2e5350c42685d2da3642e5651f447c47c73a5624c41d8307f1ec698035615144d43909a2164285d9b20b2594c50e71de4c857d1b18a2147391f33cc3033dad0ee39c518891760b76041d4bb13b044598ab8b9a366787388726e2cc9992320e26e2cd9727c246b0ac60e4b518120e0222d94f0ee5dc2c8b09ce34c1c98615b23e448622c665c518449ce53c3b84cdb324cd895b1960e58517f2d223e4ec751ce33cbb847d3b2ec2ccd716158cac86045b126c28392ac268d9013d1f236679691b22ac3e867986322c29772c635c26932515350b311e53c2c88a0221d56533a5b4126c086d1562ec739720112643a8651743d01562a8a78831121dc4787508928c1fc9360455c4ec61a56126919892d653c1d4448cf1fc5312b1777043d2b65aa6a26436833c32c13d1f2563bcb51bd5acda9770ab48c478994d44d94f1661880ab0445b9692c26247d0529a82a09da6a26ab1a6639ca396b26e21c5994f46c2d43906b8ef23e2ccb91340545d0935946c8224698cb1ae4acb487713628d350c62645d8871563645983d0ea0e49510aaa909))))
(br 132
(k 8 31 0x256caa3e4bcb482d0898cb2768f92b2c61543298516e4488d1132964ac9994a2269b989046d1f2be7783ea76236b18db1a627c4cc8d93b2c6838979ae2662faa99632ca7b89791b50c2fa778cb1a636cb28d72be4ec8391e2766393f1854f44acc68952a69ba923244ec978998a9a768f852a6e266ca8d313e35c648db1654ac4adb519525e4cc67a262924ecf70fa2c82765d85a8e716e27ca796d31eb293f27a0ca958855249b89b0ab2cc6b8d32266d424d951925c8b290719235c7b89da56b083651b23e4dc649952c255cc498f256aa85951b1de61cbe8c70fe35c7b8c311b4bd4704ecab684dc9ad2ea574aa96d132d796511b31c264b729e8f8b31ee36ca398319e35c3d9571a62350508d31a5b4af9530b258422943342614224b094a85812a58c5590a0a4c68931122e464b0a5d4659611b2a68ca85d94aac923)
(br 154
(br 137
(k 9 26 0x7742c3dccb2e60393dcb519222430d1f11f08a5c83e8ea27cf718e35c268c900f26431cc30c31922b82b91a23e518a790b6145c86484c96a4489590b51d6f00448fa7646c30d5b11f3cc698fa6787ba7a1863f8aa94f1965d8a78c33642dc8f8f711f5944cc7713232432d3b19935c978ef08f96a2b4648bb1ae664cf0999963d8648cb19e4ecf30d31969585d89912a3dc5588b19e06e598a7ade6c8798d30cb41c778c930c3b0c70d93bc1b28d93d3dc678378a784f96a278b747c1b227932306b38279ae04f29e8f8fa1963647b09916a16c2ed4f0f6978ae87b15a2cc5d96b0722d46593b1dc32cd316b09f1b27b8d725e3bd2b0d9196618ce0ab31cb088f9861f4c18598b93822ecc88c3147584cf1ae19e1ec6c8cb176998619a64ad0309d96a16a7b8d926616a3bd8311f32413c8b0cf192478279832ec16cc30f725e09e5cd1f172a68278c340c2d413cb70ea2ac61827ac23e8b19961ee33d3711f1ee8588d8b73063643dccb3cc2de4bd8317259833d330cf3bc5987796e32c6190325e3d84bc45b06664d70ef2de1925b97f1762cc6187ba9e4dc979034ac93)
(k 9 27 0x27d332ba5550b11e4fcc888b0fa26e5c9052762650b0ea1326c93f12b4bcca97f11ea782dd234f42dcbb1051bc53c8598e30c4ccaa90341c679490ab0c3196116a789e2ba828a79325ac5ac979633365fc8294709335d570a995940d5b0172b5b22ab95526e2ac6584f1865750b0a7aae565330d70c342d850d6ac641ca79375242c65c8a316e2b48289704530aac87514a2b2558c31634cc30c8f26e79858d571ae0e4a795d0ab6bc599ee1762dc838971ee32c618ab4ac2e4958f711e5547993716631c5da768f87989d9074ac2245cac620e91895a6e1eee0847c89564555612925a8555232be3cc5596326e41448cd919e3dc4ad990f673847d3329e778b084587b96a4ac4d8a503f25426c9958c554d9083256c29490518f32e60ec65a3e4fc4b8b311e26cb0a6634c4bc30a97a3e254b094930231c6993735677847d55266bb8c2a162ba818778294ef5ad4506c9ce25c4d96111e5149f8cf30c47d910bb2aa42c20a338ad15656cbf8c933c8f96f41d1b))
(br 90
(k 0 0 0x0)
(br 164
(k 3 5 0x47cc488fb726b4a3965)
(br 166
(k 6 22 0x12620e63907126619591122dc5c85b56b332898c947c41d852c20b71925857316152c6c9532b299889a6e26e0c48f96b2b21d50b4f49787d302594ae91b)
(k 9 31 0x5cc58caea7623ec384591f2a666d6b15356457c47d3b2a65647ba169e8619a61aea98ef19e57d1f20e59cb794f0f634c8598f3065dcc488f91aa582269d86851f42ccca7a1bcb796130654cd697d50c54c859552be4ed3f085a3e9b96528e12e2ec9d8c72fa5647b8e74bc03656f30d0719215541c8b256634cd94b27e34d3d022c69a0e57c5292f16f58cc699b4f49f8b35ac29e9b92f1a67986c8a1907336459de2be5748f9ee08f8ce9e8b91ee5941d8d942c1954f45145c9764596f12a14a6182aacaa7a2545c98a55c698f7216c285150723eac8314b71723bc6388918634c7392691830c41ccda461ae66d3b11358422645a6e1aeac85d8c31923cc972d632a18689a562c6b3873d231ee4dd451232263aa7a172978a28c29865f4ce9612ba48c6ca16604b288a26e0e72b4448a326e4bc2ac9b8da41c5b8c512a214a2830c8988f8d3a0e9188233697937051882448871751b415531c751359504a82a0b41e8f72ea2ea8598d30a1343a8b2042a560a88731e39cae83d09a5c84b83cc66d636547053725689967216228314b915a2546548504142cec83a9120b7224a292f31a528449b2c4847dbb1e634ca995725663c7388750c31e25689b76226b195f11f2269788708542c21545172d0a7a4c841c568d705da462cc6b8cf172a786549947c24c48cbb19e44ca29611e62cc9f88730c23e076b6aa644c2652f16f57c559611d42c2918b31ae33cb7a7614f315370264c548c3cd1f26e35cec8b911448c8f91a1261ce338d722c27eb591f4ac54ca294f0c748c9da1623e54c2cd1350c2beca93712330c47d4f09a42d594f5030ab0671bd1b06cb822245994f1f42144bc8191f0979b931e2cc3d94f62d3b2c239c9b95f2a641c30a739b91e63bc49a46107514c2ab211f30a5dd8b2e666cac9532be5855716b50c55c9795312650cb98f334c41ca9a569e9ad2fa10a8d87d2ca67533))))))))))))
(br 176
(br 48
(br 148
(br 130
(k 7 24 0x4acdb10220c679651e639c084739361d46c8b398e32c3c84ad4f24e5b8a192614e2948f0a48ef2945d852a3241cd705394a5f811e40916214b186ba56464bc86d0ea558538d720e43c2e93511223ca790b1f41f4478d720e1bca19790bb39c658d928c28c528791b232c9d8752b62ac3e9790cf4dc479431ce8483c8ef0d959cc315714e53c638d30b71e4a48751e624ca183aa6e4ac778ab2122048d)
(br 132
(k 9 27 0x4acf711213f32c5294b08594a7b97e2345c85f96623c2cc839231b22349992b14e5d85983e9ee2ba5296e14aa78b1a4e2762ac6195729a4fcc713f0c75944993b2968d8654a54dc3dd470bb09b14655cb294d30c598a916e1662fc4788d2da254a688746c254831727784999e0f74ac3dd9529e224938c719e14a77853d3b2ec2dca788f1863bc9395d13b2eca68cf04242812a228ef0eaca95f29e33ca39066d84a84aa7a12a868b913d194595a529e12a539370f67389521a548c30691d43d84d0ba1b4518550658772548118e17114a658932dc2fc650a939c678654952ec5345f8c719e1d48d08f1ee4345f8b70ca234678ef1ce6c8be8294d923cb396d29e39ca69796d45c43a88d042434850930ce2a43c95732a6b4ce98d29a4fc42aca27652c9e9ad0d798e2fc5bb4a5e4b39b50bf1944689519e39c2a8212243e8b943c31a2fcc092a3643e8b906539c2550d19e51c5b8890aa1743648d2fa574d7)
(br 154
(k 9 34 0x13341c4ccf727a4dc6187ba5650c3dd3b11a21a548b910748c6a4a79a6246ae93f0af9732869da361ce48c21a739231ae9596910d50c9e937172b187b93314a2dc618d726e234959b20a78cf16e23cb48ab1ae2a57d3dcb783d0ea61c6195d27e4ecb993d26e3bc4352324c33c958a79ce594d89a51ae2e4ae8d92e65a49e93724e4ecf309326e0bb2564dc6195b34abe94d2ba41c9387d27ad483f8ea0fe1e9231575cc5cc9b83d4ec50c9b9075bc49cae97e1064ed3f42c2242ec6994718e2ecb594d0b65bc3e953146c091b13644a92134468b919e5741a6434950891a4c385a8b34dcea8a791a29c67ca51ad2e455d832ba29e778408fe1026a5b127a498172c3b52028d48f230e29e6baca0bb25426ca71ae1fc9e88d1e628ce70d714f256739652a46941ece72ae9380d25a8a7434598c71729d835d5d5a41ac4ac4988f2d45d8ef10749c28d3b0e729c1a6999ae29e42cc707712629cbf1331e4b487a1b62944696529239c7505b89329429cc70a93cc5f8bb3642044ac7792649c2686921629c294d930d0f)
(br 178
(k 8 20 0x13b2366d91b2662cca99432169388dae20a51865d8db1262dcef0afa864cd571521572046c96f1863dcb98bf16f1de8da5624e7384ad431ee49cbf87d11b24e9d8b31523bc9ea4620e42c91a7e0d74ac9e9233cc46c9f8cf1ce35c998c352c41c6b83641f8a70d65cc518ab10a85a6649c5aa6e059952998bf1065e42da7b94f2ce5a87b8a923c31a3c8a91f42d4498a795241ca70b316e6c4408a321424641d4f27614a9f87d36414a5b81494e0f259c9192b2e61acc596a52c9d8b694f46c890b52922fc5d8e749c1fc24c8130c1664cc518d317663c5f94a5e4619de24634a61a7a87819c53d6f1261a4478a908b31c5f8a727e30c3dcef16731e2fc6d94b1ee30d0f0893cc2cc95869a1e2fc658f31e44cd712950d)
(br 134
(k 9 27 0x4fc52cbb8892b65cc0ab1a461a7ebe9072a6b18e71b20f35f49196f0f324ca58ef21e548a50d630c5596b2a628c539074ac20e33c8595d2de30d633125ac2fc659e69f852b3a0d76342fa58d574cd8109f9ce3cc83ae62566c85ccabac62faa783d1cebbb2a27e0e71e408412679a9e4a86d0932a444b2a295431a90d76343d95d21e2d5270cb20e286ab95d1de49c33c859b231aa790f24627e3dc9394f1b2a985488914424c659811146d9835b42c632c8392704555cb510e6743bca71162ec4086d0fa0bb2949518608a738d951c32c1dc5296a21643ca1b3a49c49ce70a5224d6810b020f4548d91944cc2ec8b1742c643d8d1066747382112a12b4fcaf8952b620c3368395b256a39b1302be9432e2364850952963647387d2866042cc1f4b51861ee738d9286408ea0a51de6d8c319e2ac4ccf31ce0b430e9388b2d666cc08935f47b8d95242ba33ca58931e636c7797f1ae4ac8588b1b222452b2a6b4035654ce8951e62ac58cbb294678d904230c33c958bb1ce074448ef116134698ab2162a4810a21f4d68b18a719e42c24d7323234c1563416a2956311e42cd68d305a2ac618a31761b43eae231a4fc5d04a82d14eca8a50ba7b8650bb1864fc559072ba31c3dcb510f29c858d908f39c30c692323a8958892153b)
(k 9 27 0x5f44ec8f11608f2ac5b8bb1de266879ae1e62e26baf22fc57c5f5bb2cc2cc4788130c5b47b853a1635cd88f32f24cd430c3a1616eab861a1e5241ee61d0f36448c9fad61aebc8859529e88590f52c61c36c2668c90f3dc46c2dd3341c41c8f62c4643eaf2316918879661bb43c95a6e26e5b5ad1072da4fc9b95f3164ad7711950c316839434ec31a50c9593b58c4ed3711e55d4b1790db0b343c5c57932c43d2314f59c4653b11b27656ca98ab29a5b4478c30c353d07107232a1b6a1631572da838838ce20cbbb4a53c6b53b33c5b4478aeac62fca79232867989986b17926e48c7d3aa23ca19ce5a8b19371e618d41c524f71de1ee6b8d926e4f42d50f0a53cc4f49da161ae4cc8d1072e5a51ce938a18cb12b43c33c879b61968385b86f246738478a32043dc838b32d2b68ab96d11220e3388f28639d3710f11e5b4f310749c23c8388d9562248ca7615b1f43c8ea0932345749f90b0cb4dc31cd71e447845b0221e77821e3ca322ec8599f3064ad7707949c6dc1aea79de9d8779b20ce2a45da0e1665bc8112b31a4ec2fcd723244895a860f44fc8788c82908a0d4d7049a76598859b2236464a7b0612b62c9393720ea1ada10f42cb58bb1b623c43cd71b23ccbc89ba0e09343cc314320454a7a528a18bf12b2ce55ca196b31e2fa858d953c59d6f10b21e59c58d572365dc47a7e21679842c9fa1e6b850c5cd2b4fc3a9811b235c7398f1022ec799832b6b48b994354c4cd230d7266938939de29e3cc368891ce2fa39cf715742c9392320e9b848c7991e12641c47b162045d90b1121ee41c939ae2fa6c86d96617e33ca79271de41d4313760d6d0db1ce2acb58f324e4dcb5306b198124623ca18c319e4cc6b90b2ae0cb4ac6190b53c6c8ef52c48c738479260f2858891ee22c6b9790d95ad3d10f1a629c95877a4650cb38d71ee39c4488ca3627a58cb38d741c5b56b16d42cd894b2666053b25595))))))
(br 140
(k 9 27 0xc351c2dc0fc43c618b32561e94a1964ec873142947f0a394a49857cb7163314f707114707a2a44394a2285393320c1ce5b97214e294228adad618a6195d2669189d862a1e24c5c8b702d21c4acf70c557c338529aeca84391b09336c7b8b708751c388e71865d854837a7655843af21a122c28e56c73842539792ba2ac61a0a23468442829c11699837a362c6a39de2ac43b421ae8193718e9d814ea3b42828f72f22f2ab8434bd90324e2fcb78b910a1f5a129e48caf87f0ce246498f739c9f99203d27628e4390529e2e8ba8a2152bc8bb1562342765bc5f8b729e48c8d0ba10aaf93f1ee2acc9186254050c911b43cb39271ae5746194f2ae5bcc389da7e2769b9791ee26640c325271ce4ec868f7186a389533c0870d34ed0f56c7793f062846ccf1de2a4479376353b18d40c5ba8e10321e62a5606f314f70c519e3dd711791121e836ca710e22c5f8c31362548285a8c506a428ea16e32c3887511a5d8678a70fa30c5b92b1662f2468ab1523dc3a99226e3dc9593b0b911222c478950ea10e548cf1566284a8a39522ac518b71262342a4c9176a283289530ce75340ba10a538b31ae28ca798a14749c4996d694a79331e4b505a112d083d11a04252833d1b1d44cd7128a0b7a8a534b6ad60a55153311a266c685a94653d3b17129a434b6aa614a43c95899aa62dcbe98f5d412758c43a7633c5a8d2a9a5d8a697d2ba33c478d71765b4a78a72ea514f715614d3147b93b12651cd08a99715f4174b505a5c821e46d4535a5f4de85531ad08f727e4dca795d0ea534ba9920d1a8e3dd2729e4ec9fabe0a714539d1b0c53dc4acc90b93bc6790741549)
(br 154
(br 141
(k 9 32 0x53b064dc6794d2a62dc5f8810fa2ccaa8ab152254c39ee4cc33cd30e74ac50d5b18725643c9da9221e524ad96f55c30cdaa4e2762d42ae7389d99e1a53325649cad96f41c4ac61ce71a61ce798adae62666d8c316321e49ca299e1c426a1a2761373dd8325656d13089a663dc558c328a56c5985f9572ce276838d4ab61d469899a561ee5151311328a5cb423b84ad5b40c4ec60c99a1a10312ac1a2634cab899a561026185ba6e2764acc298128ab5a8e1ce40c554dc9b12ea1346487533c60c690cf5dc33c58d4729c41cc38ada6e50c87a8a28ec08c30e7286998b18c92667b8d35e42aeb9853a0685843ca92564fc5c8892be3cc5d83d8a72bea3879a165242dec397728e4fc8395f1e69984992b1f44cc5a8ea0d22248190b19e938d318755c14e959ce15541c5a8931e616a7791330616a7b90b1a650c9b9034ec34c5395726650c858930cf21629c49a76604a2986b28b18aaa6648ca9895aee51c9f8c38b343c39d3713713357ca393f11e5548b15f0bf58ca393f26ea18b1887a1a5e4998bb0a73bcca9771bc14e31c348f31ee77853a6e9d89992b2922be2cd8728e4fc5154321640c7990f26e2782cc51a662a43dccf09543c5593717e3cc9f90318e8989d89595f20a4dc8190f19e53aae0bb39c5987916e31cb190b2063243d9570e74acc312b26e3dc898ef49cd9)
(k 9 26 0x9b2a4af820ca91ec60cb296616e528678b34ec60c9d9b61dc2cd0318311e61881946183364ab06ba1e1161526d54f2de14e829ee1ce8185397e192838db0a72ac7787ba260932cc7785b926c195f44c859570ea29c2ecdb29240c7985350f514838ab14539d330b2a1e42c868fa14f0e64a86ca1a42cc34ac51458c60d3b0d740caf8a3156524798e74ccab844d6553c5386720a5c89595f2d24dc53d571e6414839032921494cc42ca712b30c8195d43cbc9a609587b24c28ccf15636c6986992b2ec79867a0641ca48e74ccab8a72d41b6958e726e59ca1853a0a57c478b510f53c43d3313d1b277855ce743427a879a628a8389e8d91de36c798ab0d930c4345d50721e5d8434ef206498879a62069b90508f1de12a879ee9d82dc1f55d3dc6196327a11e698db20e42d1348c13636c5586cade1369e93709342c82887a061eeab91348ca39071ae5e53f0a50cf364638b70fa1b231c31ca706923c16d0d1ce294a91332ac2a42fcd92767b84a8b70b71ce5490218e0212548130c0845297608b2942b8f30d62dc4093319e5e44786d0fa1544cc3492a4489b9071de4ac9e85517628c558771ce5c85e50721e1868693710f33c4ad132d48b10e28c6d9371062fc3e88f0a529cb590316a4342d4ab0a53dc414e713321a4a97905ba6629c558e72ae5a4d908f0a7254c30f419e3649521644c9988b0c71ce5491a24642c42d0326e3cc899074fc2ec5383383394a9d8baaae079364aba66152408294d90aa1a48d13b144364bf0fa14622c4688940c29c434d927a22c7b87d52423c869ce0aa19e3e972116619920b302923c43c951ae42d6f04a1923382d91a1562ec691031c440cbf1ce14a2d50d0c91f4bc81e53306730c638bf2ae4fcd91d527))
(br 130
(k 8 22 0x5b996528b90a757d370c91072e5231474ecb18738cf20c41cd713b03d29cbb0d927650cae95f17660d490b920e294919493428782be44a6eaa89194723449c3cc6b9b233c48cc9176898bc9865c5451131862dc878e71265549b8f73bc43c146a18cdb1639c8b2aa59c3e86b992a290328e32c9d8e71b611246cbb08a1ae3bc738db08e1943c90a2ca9b94e17e4fcaa9132a642cab1a12342fcc30ea28a49c838e70a53dc1ae4697e2ac618b58a72da61461ab6594d931a9584d87794a62824e44877276214638813025c42248b5144ec3bc1ad2b14f44d650d21c43e97230c49c958d90ea5595531a3154d)
(br 132
(k 9 26 0x3794a2cd3b2ae3645bcb71522fc2ecc318a0874ec9f8bf186398a7044a7663893a661ee5583b93b2661aea18a918e2fd0b0a98408c64ed0f14e5ac5596f0de4fc5f94718e6249307ba5643c9d9072de29c5f98918e6581469da862ac5f8d739c2764ccef17e2ac739551ae2dc498cb1b654c6991e2be226a98a718a43c6c865a7639ca3a6e10b126365a527632c5489526e5b4a998f1ce12a39c6587318e4dc498c92aa2e4a9b2a5a54d4f48d89d85d8a39b235d272e24cc54d2b19e3dcb684cdb315336c5b886927256a388dab6256be8cf1eeba828e538bf1861f4428f235c5b8c299e0f27b8ab2e262830a5d8831ae5d4958951ee10e6293717e9391b19e4486297218533ca99831eeb584ac779432de18a9db4a2766c8f726eaf8205274f433a5b4bf9851ae5dca38b730e17654ca38bf18643d7313333d272fa60cd497112b57c24ea9b1e0833bc49d072be2acb6855a564fc4ec893062eac7a361470b34eca509a1f45c93f2be1158d0a3a36256b79673065ec7b95313b0c351d271274f4be89393b52c6b90eb285cd650ca4f44aa9aa4923)
(br 170
(k 8 28 0x10f42c6b8b32ae39c7b8d9254468818c348c5bc43ca9a563062ad2320655c24d3b4cc0ab13628cb5a2641c878811ce998c30a2b28102558e71862ec38a663a843c950de4fcab90317e28c398b913b4cc4785b95635cc50918afa5639d33192548595334dc27e85863a1e5382550f0e62e46b91310f14e5d5232d6bb8a68c35e432439c85216224878d710321e4cd3b0ab2e4618a906a314ababa9e9811672cc4a91a21e5c95705cb2a5396927e246ba85cae211ac48648155746a4d090721612836952266c3891a8e2465ad0d1121566285d0950d4435790428b72045d9470ce1c46487930c16a8a0a7364648891f43654f0919b24ec649473428d8b5)
(br 62
(k 6 24 0xd492a084498f73120941a8db0f251c448c908d8ab33c738cb1463dc6188712621465514b885516a144c69852ba6b43a85d)
(br 167
(k 6 22 0x50c7395b28e24d2319ea2829d232be614365952ae9998935a5f4de969524959bd2d261421d9529650c998510c6246739ad2fa1d527133336c685f96a126a9891a7e2ca52d3b0d95e451d5d)
(br 158
(k 9 28 0x838a6a1e57c778b310b44c9b8d91ee39c6b8958b1a6e2dc858c32ea294afa56684b8a1e21ea28f31433bc32ca194541c32495aae1ee478d929240c73a660d74ccb58e718640c6c8ef29c29c2ccc59572868990b18e39c9ba76152266858838ce31e5d56f14b2c6b5814a53aca1ae5b85388b3bc478e761c42c81a7e2767b87b97e14d2ea87965206a185d90b2ae89a4e15749ca697128a30c9f8d32c6bc82945bd2729629cb493720642d3b17224ea2aba12b2f2858d317e39c30eb2a1e21ec5853aba59c574d711323c3bd3b08132c5ad071073dc9ba8e1de61cbb8f728e59c858bb9ae39cb995f1522fcb593713322ca188f0de40c9f9792baa98779072c62cc958bb20628612a5f8ef15220c7998a2ba9f8b2a1610731c858858e60bf6e42690e49c5c93715612a31455a062062ac8593f5ac1268790311e234938859923a8878bb2ce4acb98c957c166879031ce25443cef08f22c699652fe57d3b29c20eb18315831b62763d84694e16e398d92a62e50f0b196662c930a740c49cbb13b34d330598b71162fc9f92a28c328a72ca12a2cc8f18e17e558558e219c6484ec9b10a32cb189316636c23c8b1634fc858ab29419685a2627640cd330d23)
(k 9 30 0xa28a51ce6543a94351cb39751de654558f32b648c898d32164ad3b0c51c45a9861e4448a90a28ee524b99de9d8a28a951c2a89191628ab3893a2614e9f887996246798899ae0b3514f70a724ead867a1650c6992b2ae998324438ab2263cc738f7514c78bf21e58c31d1b28655c6992b2162d49fa9628ab4893afa14712343c4ccf30c344c4ccc95143a88916a63495abe061a464fc67895852a7ea3a8a19e549892fa2ee41c738bf19e3dc85abe2be364959332162243a97d50c6b84cd2358c4cc95a262461475bd6530a28e738539125f43a8a949c49cb5183635870a7127594738c312a5c479af20538ced28bf30223651c1f99b1b661cb48ab0f31474acb19162cca1845a4e1e68585390b2969197912744c46c9d8ca8c957c8794927e4ac91a660ba114314bc9232957151428e3654526617433d0b35a14ab29710bb21664879af210ac28428e234cc316a1d4be98d5ac0f36541332951b2b66ac294f710a014698cf684295134ecd48a5a1614a6249fa46364bc97d16a276c69752e21d55d1472fa2364ccc6a4e5ad53))))))))))
(br 83
(k 0 0 0x0)
(br 64
(br 148
(br 132
(k 9 25 0x858b307f16e7b832972b2850da50b60ea428b711e5d85109f24c3e8a901d45b0d29d89331c0f49511a2b40a53dc9f0750a52244789313b254bb1521765c830ca52b436d1b0ef08516620c5d88f21a7b9072dc48c9e93715a6389d90d2ce1fc3bc7b91b18659c9f89755c838c715a2e45483dcb32949b95b43d9506715a1ee868b326e53c2954311e43c2887f12b13d43ca689f29e4dc655071126749196d18642c950690ca2b43f8452a40c34349e937116134ad98b286224548c7246ca9261768d87d32cd49661543a97729e4fc9b92720e2246395f2162e424c4fc4f97d2be50c9b9965594714d2dc4689995a6b86993b2666788d8db21e32c6192316e2148698d07b8932548692326e46c9990719e224ae97d1522e59511a738db52ca98caa1a634ad93b13b19620e86a7e30c4787b9760b3a7e4ccdb18634c6953b2b68785da4e31c434cf2da08941c458ab18652c498bb39c2dcad09321a21cb393b51c2cc3dd671ce4ec67a6e2462da83a8620e32d4d08f12b50c658cf2ce254a69b131a2b4498b346cb507b86ba6e5949f8c724e56d7d19e2ae858ef14750c6d91b1ce4ecae88d41439c5188794a53ca392726e35c598599ee29a2ccef0d892a5948519e21e63819d651665b87391a1343e8bea0a084d9)
(br 97
(k 8 23 0x91a7a2d43e8671e618ab189fa1a59c9d8a3079ac659a1e2c65d8a394f33c19ca516314f27687a4e30249c3c93d22c53c959a631c2cc2945998a33c458ad3bc10a28d0d1e623c3c88b0ce2dcb28a527a32c639b215a3bc918f350c34ab694f46c26c1de4f92b3149f93516a3524185d87a176a38a4a1e1272ec8f06296a678348c51f41762483d0ae28c5292727e6a485875254314778b71a52d47901d96f29439cbb0a519c3e8cf364276ca89f96a34c859355a507)
(br 158
(k 5 13 0x1ce4ec4ed0b07a5246598d15a1445989310750c6c965)
(br 153
(k 9 29 0x9f8d728e2a44f88916e314518bb32a4341549f1b230e468b908d35c5315219458cc50c52141ee868de1ee2fa6d8bb2d42768688a0ad53c378b509628c9f8599aeb28caaba0a62a43989710a28c5684516a2eca59532764fc7b94a87865855ac635cc394b1de2765f4ab8cb53c6c9e607798a5b8959ae15c2e43d1b22ec7994711ea68a490f2c621e7b8b529a2b4cf13f16a1e4a68a3b0214936c658f308d2dca3a9e3bd3717d50c364b188b0ef16a6d8ab0a93dc5d9432ae3cd2706da1a3cc69a46087a9a4fc535375dc0a6b288b2ce0a622cbe9ae3dc5bca512a75458c698f74d43648d53c4dc58d5327e634a5b4a35e378daaba0f71dc258a334a4fcb1a1a2be9d87b8bb1b62354303b98a6784289aac63dc9da4e8587b865ac673859c918c52ee57c2dc7992311e87a9e51c594e72ba8d83364f9720f422ca194a1bc39cb70b91f4294ab16f49c33c428c54ec10a628ea06f294cb0858cb2947b8cf0fa6c81891a1764a85d90b1ee4ec6586d11a2dc294679a52363dcd91561f4190528a62dc5fccb08a1f45588d1242ac5102356f2dc791231a62c6b78f72ce1963e94315649cb50cf1b221e658a52a507)
(k 9 25 0x83836d0716687883a1635c9d8839ee46c5d9a958c2e5071ee124b48a906d1949f91b1b226e26e87810a7e46ca48733141e89f8f75942cc951571d4c68fa0a358ca694737a4d4c396531a5248db06172698cd8c50ce5ec82859a361a6919de23642c91a8606f1a633c9395d2964fcb189d9665a45489da16a783e9b232c498851462acd2a1a23610b2dc9a8f7276879231e639c6d84aa1a9589d858d3b4142950d1b22167989319613b42c6c8931662765d90d28e1767398313b2462e4939ee20e2ec27d2341442cf30db21ac68ad57428ca193b2c68d846d5d1ae364628ef1e63dcb28ad15d435491632163bd2b04f83bd1b52d6527e5741153511b2a473842a1a01098a8d8e719e4349bb2a0b29265c9432468282ab1a0a95949a87a1e663479039ca9314d90a90f720e50c63aa652882ad214a216d491a0ce39c2948549c2ec294d710e3dc638510fa39c6589313e3a82150b12746cad53c8b16512b1ee0c527c7b84f8a34dcdb2b61ee4dd670b73cc4ac970d323c604bb43c27d3b052d0f2ce27c458f315657d2b29253ce715714f13ea5895a7e5b4a49470b30bb13e7b8ab4ec56d5d0659ce9187394612b3dc9714f1664789f96e8687b91b50c1872ccb38f30fe534b594b28e4fc5d91b1ce5250f33c63820d0f11e938ab96310d224738c717650c4787393b27c32c5b4e728c4acab0cb1fc46c879233141768799e14632c2dca51566988783d2c64353f0a921e9384a8f229e56cb192b1230f2a393727e31486b528380a7a56ca9ee32a83a1a5349a8f315a6d49b93b5a4b5)))))
(br 154
(br 108
(k 8 27 0x44c1ce3c9862363795912b19c3f81fcc348c146528519ce46c7b8ef035842678931148285d0da34a3a95508189d98343c9596628c658d727e39c7b8869132ac828958ef21a8d86d65446cb32264ecad90b3164348da4e3dc9b8939ce12a558d7061a6665873a5648db109524e23c678970e709546cc30e748c1884a8861bc3397613435c8688f10e33c4989714619c89025452a66114339230d65d91a1866386b89b82cc7f43c898618c623c6b8b795621c8294a5548684d2dc14730ca793f13362cd7891a86529552ae0549b86d09aae83dca51de4cc9f95913e24ca18ab19e39c6383897608208859a3630c8188f09a554869160b707122c550d61dc4785b94616e828c712e1bcae8151662ac6184532410c29a11320cf31042953b27a40c4d8f715621c2688999e39c0856711435c8911e19ea1846c5189313e23c0a93f2869987a31c134c92aa434a9)
(k 9 24 0x1de46c898b31334ac604c30f25ac868899992ae1ee2ed2316551c5ac8788791b2c69995b4ac2cc2ccc71e42d45295d0f24cc27a4e21e6484cc9396a6781253325444c95ad23a8569567b8959ae3243e8ea2dc548c719e15227aca2e42a88d2ba2550b0c08d61ce548b30344ec55842c45a561de4ed1b13348c43cb191b1922ad0312a5a4752ba414176684b48ea42c638d70fa2dc6488d1722a5070939071d4cf09196a50c8190b2be2e5370b28529863a8b543433c24c9d95b2d427ccb11b4cc3c96914a42c6489508195a2a44ccf70d232cae8551351308c19e1634ac8992320e9986714a1865d861a7e332378658e724624cf70bb1961964fc9390344c618c71ce41c648cf22c32e248fa3ab6a15a30c4590d0fa2cc4b8f6156594524f70cb2941d55307524c86885a3628c594cf11b25624c678528b54cc85b4216ab48b711a2e4d311b1436c43784995520621ca494720e5a899ace1a10c4998d62fe1248795528eb28d70e74342d4da9334ac4a82b4bb19634c4b8c713623422cb70f7029a565ac91a16528499720b74cc85aba1ee2ec950bb2d58107bb022762b49994546c9b90d12a22ca790533c524568b296a26c85957206125270b516e05196e31db516ac081118126c7b82107a25c828c93623e857cb729a16c4389b14627c738711ae234b285ba1640c5948399e1442e86d09a5491209da265cd330cb48c21665a5652422cbb10f39c42d030f705404543c898ab13e40d3326e51c2a53f2ae34c930d70791762353315441c498e75a458c89b3220631c7794910b24c2a88599632443ce703141c699861a620e2265b8f235cbb9590ce4fc30d2705b9269181505da4622695b32524448379ee1249510f1274cc858458f65247b9632ee56430c99a761722a89992a34c3b8e733d3d))
(br 130
(k 6 21 0x1f5231ae43c0fa45a565644792726e5949d959156a28de2465983d3640bb514a546c088c09722365941f5452b26642163654519e1548b224042a295d534649550ea634628ad)
(br 132
(k 9 30 0xeeaf89514a21c9f9072d669408769cc1aca878c589f4ec2942698b2fee88f712614ab2a1e4dc619671de27cb594326657c9fb2a0c954cd91431aea3a56534478e731256436431c43cac98b2ec6b18b30657c6ca8e18e2385d91e44c3bc06d3b2cc63c5c8a95342dc6da16166ab89983ba16364d70a58f715b43c73a7657c549332ae27685aea2ca4ec6c8b333d2704ed0f1ee95947216534b78e7152624acaaa9e98516a46c2942d8595071d4428cb19e35c5944a89394a2c69996d2ae7384ac3d96d49c4ed1b07633c6b8b943c9f94d1071b625c5588321e2cc2b62244f8b32ea044c69de32c73849c39ca1912b28112fa83976112ac87d0c6a4e8693f2d41de33ca69432be1652ed0d15617683a4e4fc7f052b1613e478cb0fa2546bb0a1de4ac438ab04ba369d8c71ce35c930b9a4e1ecab9831ce604b489512708f594e895919e2dd752be674c295d2fa5345c9ee03594a51c7398b1ae52c9594d49c594f74f40852ed652562686792b4dc16546d070a53bc9b8b2a56236ba8ab11e214a68950fa2cc678cb1ae3dc869b2a4923)
(br 62
(k 5 21 0x19eb28cb1a635cb196d2ba564c295520e3cc878930a944cd686b8c91743652b1ee63428c89)
(br 170
(k 7 23 0x9daba58c4693f2b22e4c08a92d255cc38959071e650d6330661ca686caee2569d8493025a4ab91365461d0b0c5574679860bb2345c90f1232545482d112a283068790713f44d950ba5f460c7515d55c42d2b061a26a687b9526053309546ca78b5)
(br 90
(k 3 2 0x315435a527)
(br 167
(k 5 17 0x1472562dd7f31242c57c77514a19690a1897594ca8a549c1e8a299214ac68752a62be9d959)
(br 34
(k 8 23 0x13d0ad9862fa998a49995949b94d20618a4cc6c8cf1523250710d3dc798999631e622ca684293b29a3cc7bb1e4fcb68e72ae66422d0326e54d9513329a89a4e3146c84aa663cc559031ae2e45493b2269e85c8850ea2b5650ad22c4f4a5061a7a5ac7792754c4f5471275152b06c8754f4558b18f719651c6bce727e55d3318e2ec459371450fe57c2888730e1d4cc8f71928382ed3d1e689a4606d8559ae998939e621c21c6298640c21e9392b4ec15630d652d6a686656533d3d0629863a8d942c4ccd889532a4ac6487546c3521ee4cd9544c4fc85a0e33c515a10a3a0e62891a060c548c9399930e4dc4398915a42c5294743c14a91aa643421e9e89a46cbe87529aae985)
(k 9 29 0x6b923083a465fcc5054a76678939662562062b4d714a1ae4993b29239c41d8b0a91263cccb0cf2cc778658750f71ad1312b11318a839b2216b4ad616949cb9877a4644cafa862260ea8391e16f35c1ae9d90f49c1e5231232268389d9132a441d491ce27e8183caae50c2265152b2761ee9395927e48c55cbb895afe838e71233bc55ccf22c3dc30eca8f31ec6b9af17640c068d31250b5152b116634799032ea72cdb893b463bc4dd072c624c35d131ce3066bc629632ee2f68796f4ec40c40cb319642d23087b625d54916354c2a443c0a50b4ad3f09d94a5148996b1163dca993f5742a450ca519e56462885a0eab83dc312165349f9572925645352b19e50c5b9a60f63cc478cb1b627c528d32a648c8385ba16206898529562ec4914c1168383782996e2ec95a1e352ae8ab2ae44c649b2998535130d9276534bb8db2d654caf99b28ea186c8ad4ac6484b8c715a19c739760bb2950712b10f49ca68c720e85843d0b28621e8995918e2665d94d19ec58878ac90f19e40ca6a4eb388784ed3344c6491e09549c32a9582544ba4e2ed4d2a65749994743c41cab3142cc528528f20046543102946b1d4a30a324c5b8c905db62568838bb1de324a284d98a288314794ec6c8189569186e4751272946c8cf18ab49860ca15222533186214ac855048d33099a4646c4b11b1dcb487999ea2947021564a998a2921862769990b2c654caf861ab2629470529384a87a0aa648ba8c56344ec9997d2465d4898c909a21433d950aa54cc6aba14a0a4648951d50d))))))))))
(br 132
(k 8 25 0xbd88981fcad8e6878bb27e26e778b29721ee5596b4ac5f8c317b33c34c8f28e31c739590c72762cc2ec8f1864ac8990b0ab2165c856d3b2b251c958b910ae88d91591b651c9510b4dc152b294b26e5a4c69632f63644690f112a6a4e9e9230db0ee35c2acf736c3d87515a35c5fa5613b4acc91962469b86d9de234214c309b96511a1d4aa8bf16630c47a1e498e70594ab3dd1305291323c48d0551c20e9193731c2b4468731a62aca795518667811e398c7594ae96d2aa2b4628952ec2be939831566c4998792b29e842849cc515631cd69131ce52a1a9c91b)
(br 97
(k 7 31 0x2943148592343c8388715e3cc93903226a2843c796541e48f4f449ccf12b4d45197918e2ac8d90d0832ec13339cbe9391362cc236899e65642ad3d09b48c858cb12b40c5149ea0e4a9651920b42e9b208b4d49390b17e634b69650bb324ae95919e41c778c727a3a815e9a843cab92a4ac798ea40c6390727a1e4d9192574169452ca175550c51351ce2fc6797d2b251c478c70de0b42e90736464a9a18a3e9050cf2b426919)
(br 153
(k 9 25 0x2bc738cb14a3cc568898ca0a295e2b46da2615e5586491658d3b0f329eac95f0af20ea98c50e71762ad2311350c1922ec55a0e0a64dc3988f43c0ca938ab152858678c5a7640c9fa2622640d574f40ca449a622642c39d231a6246799551925c8d283aaca324aaa9a24e39c6d93929e5142ac64a1621e2e8b28fa40c798a528e9591b08595615641cb18f329e3dc9e9430ab555831076bc57c7ba56216ab885aa648c7384ad133bc2245152311e33c6c8ad24e8785150f24642c9f9470cf28e6d9771e632c225071ce19e50c4ace758c62c325070fa39c59a760d94ac839431d43dc67aae8d833c5692b114798d72ea1fc449729a81920ea24caf3645984baae4ac918cb4d41ae4ac9517649cc6907246324ab1a6246799650ca0ab1ee3cc9fa6a46c918ef1961e4c68d3294ae8b898a13624c0a6899ae23608f2a46533c26cf71e61de91829a5630641ccb0c51b24a83c92b34d450890791a626c8594a6d8c18bb0d232c918f309236c5292b254ab8316542557d0bb15641cb89472465f5a52ba614c696518a228c29452143ea1a1452243a98d0a52a519)
(k 9 27 0x63ca92bc658933061d4ab9390d94142a88531a047a2615e3e90f0cf42c33cb92361722b4ab95907d4d483a0a51c40d4349c49ca52aa39c51c93276a786b8cf3bc53c1b2a7a6a1269ca460638de112828b953d4d0f71352a44dcdb31a9584d5132ec12a34c9f95931a24c42955276294ae8a3272176918de2ad0d0a7a722ac5c9032b25e48d94d07d41cc50892ea614528bb246192a29a12568c93d1392265c8cf27e51c4488d1362b4518bb156798cb1a640c6b88d9133bc4d54d0bb19e93849881a461ee2e50b19e5348d979324156899034f427a7b88da1627a9c9b61b626a8d8d70892ec8588d12344c6c92b41c738628452fa12a7395d2b21d42244a87d4d4bc89a9b61ce6783654515e4ac658e71b68d8ab10a868568bb17223464a321b242c659030cf1b231483a0a06306291956434246869ce1de1373247b2da53c9f8c187b4141ed0719b17625c6546c1e6226939053dd3911b09caaa48c4d4a3965514f72c649c594b91053143cccb155234434bb13540c1ee9aa9a0e622679a7a2468386b8f742d2b10d20e44c559b6246698448a90ad135195ac8b)))))))
(br 184
(br 148
(k 0 0 0x0)
(br 132
(k 8 35 0x5741ae286b7a2656c678db5942ad0715d6445cd4d29e126b6947095956be8e70c543c4bc6d96531c674b692b2fa53cc285515a2344ab1a18e7789795d20a4ac569231342de7b99f2fe53c6b8ef31a5f4998996142ca879051966d8c922e958e718e0214c55944c89515a56cc6b0a414498e748c3152f0bea5e6795d28e53553031c991863bc6986995e22e658b33142945792a28ca38cf1ce1f464885434434979ad2de31cae92332239c6594d166214468ad12a414751851ce534be92f22e644b688f21a5da7242c309791b22e48d955)
(br 72
(br 140
(k 8 34 0x2f201358519e43c4aa6636c2ad055f4ba82d16a1d55927a2f2cc82693d2ea414650f71ce4f49984d28e67447b6a6045ac6d9172b244c738b52fa30a0ca9e94f2262d57921e2eca399613d116ac98d36a44c1357d176818ac86103a8bb20632c428971ae34c498a74cd3d13d5b4a3a760cb1b634d6f2a63dcab8e72fa9183280ecdb316324c89855d42eca5126564e698d4f4e88169ae174d694333a999810bf134234853aa5b43e8b534a414bea9230a12a056d2f2c6a48a4aae48c518b7a9e65425ccb5d4b98e71d44298528ec694336a5750d14d27a2d49184d04fc5a9751a6c6a66ac8f70ca5c81b62e58d4ecb186b2665fcb987d2ce6744ed0d2fa35eae85da2657c56d5338a29ea396d0a68c2c284ed85214634a49ee0754bcaea0a2eaa18daaf26545292346c51c2362ac4f9ee2549196b13230c538daa8e6943e8ea614b78a39721349999514a4352b)
(br 134
(k 9 35 0x1c430c9b17224c738691161dc5f81322e9ee0528721445d4cc538e75e41e84989f1f40bca662cc538bf184a50d45e4b9a161866c82fca521e3652b1490b44ac6c8ca296184c0b2aa2814e4cc4cc651cebc9430934eca4842a562ac1aa8a26830c6514a2e52335a0c22765d8931ee246524b31332ac5f8308998669582929992621c558771924ac45c6a5330420295b11ee9d94b2be8da921446114f14743cafaf21f4918ca22ead8998e0923195810c92922ac9d8770a22940513342c28a5e51b21e4ac108693626c8b911b11b58caf98b29e0bb43c9d88ba920b31728b9531b242d4313357ca78c39176c44ada910f5e453d7351434d2321448c2e547665652fa051594c887125e084d08692fa1e636cbe9a925648c9786f13e164d08ba735751450a4a664bc612fa4acad97524642c6c92a2ca2e646ca5a6657ca38f763428a524d94e40a7286c384d89f52c45d1766d1b32ed887d31a998850d92544cca51566444cc55ae6236ce855ada09b20e56ca3a7635cbb96d0fa55cb994f14a7389917e57c9ca92296d488baf21c48592b246714da9951d4026afa8d8a3a76694b19c51726d4e0b1a614b697932a48c8596a0c31560e4d48851331321c56517e1349c92f3820d44bc7b846d732ae54cbb22ebc887a461ee2eca787b8fe0c28589717e7341a8991041262e972a28e6aea254c697d0ea898a28898899ae45c45d434cc2feb2a465b4ad9752fa2d43aaba0ab1763dc5a94310e2ccb796d17e3a9c529e44cad90b014699ae641c3483a9963245f8ba0d4738ab05a2d5791472da5dcd92464ac5c9952fa595551671455249197512a2d4be99514a50c43c752ba4e559)
(br 156
(k 9 31 0x292149133295b120e35c6ca7a1ce294978b251c45c9189b2c644c6baca03cc6da566d4659671ae39c5490722648d656c44d1491f41263647109aae8a9863d1711714e1c8a28c91863ccaf8a32266ca5622636c591056344a8a51171454ccce9af2be53d0713307b9331c58548c515cd132246ae96d0998e24fc678a71ae5cc30aa48999231c454c1c52312635cb1aca0e26cb620b31c5cd08ba924c89529a9e8515172262b4c685909a30a82a5e15d3657d1cc6840652ec548bf09a29d4557430c7d13220845c52913594518ea0d9414519a127a264528aca46255911072b65a8268648f722e2943e8a294e4145a96d0b533d6518d116a489ea5e0f71c4b68ea27a3bc41c82a8a6c899889a8abe8ac91329e5b4cc97d6448f0cb0650f7194c388b1b2a293f2b29e84c95a35c088a2b9a5743e89e8720e22686c86a28a4a8a48ea41d1707d6445a86c5634146d87b8f356cbe822e7b86c8f74cc7115d6444c85d9861f5130f72264ecab8751175949f8b533c24c7b94339cab)
(br 90
(k 0 0 0x0)
(br 158
(br 145
(k 8 26 0x2ca428194a70592767b8164439632cc5d9b226c548bf5141a639a161dec886cace08316429c731323cc6d8ad176645032aa0a294e1aca52aa3243f93b29c8193f1361ac20e40ca75bc3f8991922a451aca69ccc95308baca5d8bf23c0ef10e29c7b8676547317e28a478852a6144859913324a82945485f91aa290324c3643dc7307f28a4988f21625445d3b2aa08840c8f1d43dc2944984d0651fc819072aa265451041c4478a732c4cc5bcf713323c9f83897e2d6b186590e1b24f865a264bcab0ef26662c838592ce4ec13266c498538b2699330c65cc478ef087324850b327c50cb397e0b4b9)
(k 9 24 0x2ca41c9f9631b6172b5854abe19ea787b9de276b786993b3bc5295f2ca30c5bc9314e32441da706535c194658f214a47a8a1652ad911794fc50c3dc712062b4bc8de1ae2ec52cf719e12c858bb8de534b589354c594598f71de2b467869a762a45d94d13230c6489daa611681aaa1b240c4ec658ad186534b7aaaac8699550ab40c3dd4911657cb908b2b235c9fae68b8a28f706790a5c8d714532c5181b9531032942998f11734c498b90f7184b304da2e2ccc58d714e254b98a52925d8db2c68788b8d3043d0334ca71b656c6b8ef0ad41c40dab11757c3ccbc9b211a40c9da2610f4ecf7027d0f206a29871b622e89b1e0b34cc6c87ba7654c81ae608d4ec8990342c4fc4fc40d552762ecba8a29a68b8ad9ee55822e5f9a62b41bd633163dd4f0a28d32ea1ee3097b43c778bf27e41c568ab2be5aca7a920855147b85d94e14e598390b25344ed550b993b01a1048d42c3080c2aa82129e58c156542897505a5c8a2849a1e364a39132ea2a4478ad0ad2946d9329784993304caca2ca9d8a711a61c30ca994a57c9794d1332e43aa1e172a388b13344c43c658a4832926b3965372324598d730e21e3094aa287529a64424cab165664ad8538c919628a49913276b7852c932e4324c798b29243c5c96d57c184514b951c2967bae68b8af885a8ab588b8428ef04f8ef6548d1325bc838bf05a4fc61a8a36481830d1352c1d50f07336c265475552b))
(k 8 23 0x8ba2ec5a36246cb852b525bc698db1ee51c8595741c6497327e35c598bf0615b414eab86b8f32462acd904fa2e26c1a4672062156506b8f71ced08d313e36c599995542aad089a1ce365950bf29239c779860c21fc9f8b307b8c20c2c5a1e59c85a6695839c35cf74ac379331de2aa91a5e0a497f5952b0f745ca18cf28e23c9797d38a624ca885a46152aaa9e06d9260e4738c35941ee8b89f11e5348d9652be59c9794f107174378a5365b513301aaaa6c94f13e294598bb071134da9650b22e513))))))
(br 140
(k 7 25 0x114329662ac294c7172308ad0322ea549594f45c9763dc4edbd13d5746597333a5e4abaa608534c52b2a5f42a56d0a92548684a8a51e42946194f6646354713d332679a50791528282653d5a429e5d8f7132a684145d93b4bc4a98546c1d52b)
(br 156
(k 9 33 0x165615593162eca38d727630a6c94d2ba6e4b18ad2ae5fcbe8a584591e2cea28d32ba55c2ed3b44c3063bccb97f29a574aba2ecd95f18522e35ca19075cc5cd9d17d64439c878ad32e35c9d97f2be66cc89632ae674beaa62dead8a2a9e22e21e998ab2da41cab9632964ec698db2b60d95146993b2ae898d70fa5f4cea5e29e638b69656343650d1bb27a3a86153d06516f4f4152e2a2e2ba839574cc4cdbd0aea5ea989eb426344bd7d3321ee22e9eb22266ce89d86519e54d0d04b899226998b327a17d3648515227a8794d0fab3832c69a2eda88998b28e634da8d72c657cce97328ab2855889a7ab68b58328869a6999992ca30d5b02590745c5153d2e65645196f50c226ae90f2fc28a8996913b33c73907176364a985736a0f68ba9e13d574a7889a2e6398a1961523645bc54d5b4bd1336a1a645d0f12f3dc2ad4328a82899852d33146a2857a1e4bcb698d3226743a8618f34f43cca50a534c1b2399ce21ead8528899330cb17e8b8d31663987518a7b89e96536c5148ba0e1171cc798db186295050992662965bc35ccb0a557c598c91430d65fa2e34c1a68ba0e1326d88b9864fcab0899173157d0b28b29b2415853226343a95b145744cc8a2ada41c7d0d319622e558b30a530a21c7392f36a57c6d95e14a3a86c9861344287d02d099175451928686488b8d92ae5349d907514438ab33a5b4be84d31a1d48696518a2b44a94f1b630cbb4ac514286a28a28a28733165bc558ad1522353d1ce7b8cb1de59c3a89eab28b87d0af30c28a3bd174cc22e2acb58a31869e8db31c39ca19761de2ed630398ab18631c65a2e17d45d433645148ba0a2c6ad82ad174ec1866c84a88f2bc6485191a18a548ad0d92ec4ccab13327636cf741c24c3e8799de26cc396b15a1943367b96628c1324d93b1b22cc5198e55c1ee6295615e1466ca0e22eb385f9a636c36445996132364c31172ec3650544d23)
(br 162
(br 130
(k 7 23 0x26616343c7996f14f51c3fa5e3b6b28b5a8618e858a78ce1b22bd171a629465af222c61a264ac4bcf727e1529181164cc7385918e468b3364648b905ca2622cba93f0b9266958c211b24645ca18b3234f70613bc61aaa08986124caa9592ca1fca390b10e25c4589b5e44d)
(br 74
(k 7 26 0xb31864cc4287b8b22ecaa8cf11e11ea390d2568b95521a3dca1873a5e1bc4347709b2fc518a911e33c4f5131660ce658958cf3bc33d0b36415e8b86c9665cc9d86c9de39cbc95721615e39c77a5e22e6184c97e33c5d8a93cc364958e711333c438511326b86e4498e65e4549471b9166478650d22fc4cc4298619e858bb43c3623c96925e0e4208531320f23098a25642cba96d2aa43c799833626e4da94746cbe94d)
(br 66
(k 8 23 0x9e2d2698cf2e6116324679071ce2d25591a1723250b10b5942cc2e4bb0b93dc678de28c6646994a32c1de5990321634c658f345c4187f1cec18a315609333c7388795e1065587f146324858972e45da6622e39c8194715e4fc519730af22c4fd0b0af3bc65a561e64ac06124d7938261445032564185232d229428a1a19e45cd90a52665e51b12f10b594839c90fe51c438192d228c4b9991f4324c3026825c6521e20c5d94715e9e97906925625cbc94715e1f42693b382898e713d14467aca534c5)
(br 62
(k 4 9 0x1726c9332bc24cab1665a43652b0fe1b23c8c9)
(br 82
(k 8 29 0x9183ca663dc338498ef1ce34c658a31731a63bc918cb4cc5587b13323c2cc9b09920c3104a18a6185983228eb485785f967126598591061888b98a1ee4b86290e2bc2cc7f0c514c378990d63c82bd3323c25621e4ad33314a90f31ee34c739561860c445c9941c43ca198e2662667386b0fe30cc903c9960e748d332f65ad4f4f40628b8ef2c651c16b2be9ea2e7b88b9524fc43c869471e640c898d70ef64d330b9a4635c9f94732eae81948788f4f46393f30c27a918f31ae4ad4f12b0f726454a0e25627a999b12ca64c819921731e5576e4ea84f4930bf2642acc719634c314c30723485f5175e445c35c8b8579ce999572561661e44d8c724641cf713d18e51c6b8d312e2bc3153326439c818fe7552f13315e30d1b12b26630cbb)
(k 9 28 0x17248c5193f1de59c6b1325e4b38bf1665cc618a33cc3dc958b318689883ac609312c91a1633c24c30d231a63dc5c97915e126479671661e48308b9ce3bc8388f21633ca903b9321ee31caf1962a47389799e87841854a1e45d59055972164618c70b923c3912327622eb392f19ea382acd914642c8797615262839cb90b933c0e83d05a5945d8d91462a45596d1862646f055a56226679791b24bcac92307b93251c8788711e5948b94f12e638b59861564d8314c328c2564cc9924616c498da34c65851c5e4931143795907230caf1762cd0d0a90498621ac0f29991e19e24c3592e3647383097628c8d2ca1a4558c33240e721e49907256172a3923264778971a630c518cb1661bc5d8391928d810b24c738ab3dcb918e33c24cbb0e722e648af0cf18e5485caf21eeb38649731de33cb39332da5946c9661653d0959671b22ecc394f08e5e53d51c2665c8720cf0af24c5d8ab25651c9196d0b29e8a94bc2346f114114c32fa5342e91b09408a41c598592b220c8990321643c45cf308d33c33d8328e1262ac3487b32417c390de9e9572da5342e91b1861a85585ca562ec478a30c922e2e53313d0cb4cc5d93b22c4f48b8ef1ce1bc7b93348c6b858c3253312e3cc958bb1ee32c4acd905a9e9660cf2a4c523630c65))))))
(k 9 28 0x53c7ba1e9998a16636c89992744152309633726c5b51860a54cc649b51e445851d750da134990992b41ee39c6d8d30a65a4818ab4bc8d02ac5d96923c44c8b98e2b5751963a8549b20d94bc1329991e2ac9511721407b2665b411192e882d0750c22a4568c90f26bc638bb2944286289534d9513b10a126184ac8c915a2340c8a94ccb91030c517536221e659a72de34cafa2e2e6b194f0b925e58caf91719220c5698315f2acb9a269996914f31d8508198a54c45cc713315a1e4a990a2664a85499685845c5487b4ccca897aba25e3a83998e5645c84cad225ea7aaa0b945cbf96729e41cb78f31ce36caf8d32c643cda90b15d54d650c6ada1e634c5792f21e3bd131b621eb18998f72d236cb190f5bc29458c6d97b2de2b4b48f31de4ec7321661889ad651c818b5a7e95831ca68d311a2643a86511e8b9792c622ea78cb1550ea81863a1610b2646c9b31b658c649592ac10aa7972314b288b15330d990991722acb587782cc8f5bc34cab1b22fc658e745c1362bd1717e39c8b0c50991522fcb953c314558b927639c65a0e0751923656f30c1664acc38850c9594f71b61328183c98659c314e70e752c41d3319609597e558649de39c659b2a98b284c9723642a640cc51267385c9ee1d455ac60f3214594c90ea28c5689514a36c31447a062565596d2c6192898c32ec2ac6594708541d0b05b55d13b1d457932132a785589321e53cb99592768b8e70ab2aa2cc49a0613236d6708b42c6184ecc91462b4b39630b922c619761172a4cb31d234f48d905)))))))
(br 72
(br 192
(br 140
(k 7 23 0x4783a956baa6619d7921a11248cf70d34ec2549db1a0a52257d0afa6e5f5471471ab5f50511728e52c659032865bcab95b0ce176214698db32a0b4548bf12a35d3320e40c919470ee28c3093719222c8d88b8db3dc5494a08b9765291b10a21d792244cc4d08d8c22943520aa288d97d2ba2fac685747522640cdc9952362357912a112da96d0c219ccf04cc5d92b0ba2b5c917246c890894dc598c92c6694a998911a41549)
(br 156
(k 9 25 0x3eaaa2aa4cc9190f1a64ec34d6328e5a81507baca33ca997d28e4d4b594f41420a2cab22b20b2264132899592c65a8c915641565322c299d1554340b25a9a910a1f4558c90d424c65554958bf20e53c6d9051763dc919cd2c6264328b32b25b419eb291309726e8f88fb1a43c48c399a62daa38bb0ab2ca554a782651329e9b85f14a2ece69ee09a92636ca995b2d673452917176daa1a2085a91e6c475086899a6a67475684a28594bb2fa28ca38cf1524d4a795510a17e47ca712a1656c5450bb434594ad0b191324641d3723e0ce67854cd32ec2ed0d2d4554be9ee266e682a6c2b620ea5a91f117266868a31520cf45cbf15a28a4d4b294a2462ca8f99211747c87099a2e47d6b15b0fa5948fa56d0829d1721a33c648698cf21a51cbb23e0ea7bb1a4480bb5152b224c697d1862ac5a96321a53cb694d08907b8a991f58c1bd5f2ee125a12da43c6d8ea624a2830ccf9831ae4acbea3e9aaaa4dc82a921334dcc89492f655c3f89717623e8797d11f5bc2ad530458a94dcbd9571566448f96f12e43d170ab48c44c4142948f2cc538cb15617e4c9ee13208289ac61133bc658f32460cf27c4a8e711a2944c8cb20e26c799ee2b422cbb08b30c4dd1f15639858d172fa5148285291622e7b8c8a2630c45c559ce1ee2950f23e3287b97d2aa14530c7d434d9)
(br 130
(k 7 32 0x28a5f48788f0aba6a33caf8f714e674d695b0fa5b48b94f2fa8d8b1ade4ad1b1ae236b39832b22367b88b12b5ccbe95b2ee14e4ad5f2da2564cd17099a56b588dabad088f88f97e5f4ac96f06f3dc3e91754c29e9a88f93b46d3706112b514ef0bb11f6854713534d492ca08f83a8c24dcbe88128a2ac468d71329a84110a1f4d920e574c29d93822e4b6917534da90b32244cc6923)
(br 154
(br 164
(k 8 28 0x1ad185a109f186958c21a4ba97d26e19c378cf13e2acb587747c0684348f90720495192236468bf11f1f45685551f28a46c5687d20e2681a8679362b48193730a06ab997717e35c83af206aac8990d90d9256163364ef1333dc679470a3ac69ba3640c30c2fd1b1634cc2fc8b1a13dc81a3e1ee684b5b9226e26e87aee1a540c99ab223643d0705faa6434d71d422c538725752f2554c297d46c0b52b01a1f4a28611722b489099ac60d93bc598bf1864ad1b1565f4365371ae0c26c44593740c17e8da8e28e2ed0716335a868309321126994a0f747c4790d11633c779071a652c9b945172a786586592b17623ea78d0a76878ab1b626e81887a8e20667907099a064dce49471025f48b1a652cb5)
(k 9 32 0x17517905322cab21e6a429d8b0fe2ac8396f5e4738612e42e59112e28c2b86747c2f24591e1162e557296123276b795f2d651ca58a78e658cd490b36a23e55d433dc6988988fa0615347d070ab3dc858b1a4634d330d9204043d630ea1cc4d1ce36454c8f5e42085cb5225c519852ae0672d44f8b188644a3e41c2acf714a34d9903a88199e23d1f12e34c6d83e9563dc40d0716739d1b2fa0c2a28b18b9089a3e5a864cbfa26aa8e72962261ce52a865649188111f3229d8899ae246a79072fa514ef0aea061b20b322646d5d47c58ccf2963bc6d8b511b3dc6990b5e4838c591b1ee2cc838db43c2084597230a91881a9e9b85941dc57cf316a8f8d311336c21e3a8f332c8383a9ce16a26caf8f71a629c549122263cc838a735c9b8269b22a6ac90b5e447d2311f4ec58ca528615641c658e71eea587251f1b2ab899972236a284143414a1e87393302fc8b18653c338ea0a2568f703a1a446c2fcab1ae19c678a51841245947c0512251f21a1647b9961331861e9b2bc84cc6c90f02aca87d0a29188f84221ad48acb222042092a1731632965743654528e19e2acf71372b51b11b30c364739e61b28585da9e14e39c7999619644d070e728e43d032b215d46c9b96f2d61e633c61a1e40c44d33085903554a994726639cd299528659c50ca39935d47b873ad6b187b95d29ebb853c752ea3dd4d0858cb4dcb793313754ca785f9723dc86ab226630c3cc8b2b462ca98878ab58c43d0d14f19cb785f9ee15558ca3a3623642cad3645fc575550cf43d0747c10b40d1b34d790821a92b))
(k 8 31 0x45c45d371462e44cd7f10e1964ccf306a55cca8e72e621ea988ba92254a195f10b56545246045a8a594ad94330a2ac839572e648d3321653cb68872b23dcbb16a2ea8f87508923653c8f8b52ea2b230c738f31b6574648ea614da869b1a44cb29232169d82fe9d8852b6684ce98d2bed68b594a50c9b9772b2575630185a10d923e6194629c34d1b1562cc8789b2e69d96f2b2d08db1d4a2a925f43dd771452baaf847c7b8d915d0d4738db28a5f5490b4a79c537242c4cc3aaf2654919132caaa92b)))))
(br 140
(k 9 36 0x36a8d9530d89431d45387d10ab194f07549c4a8b50ba286379595346490332a294c2a3e5f4e480ea6554d153294bea3e2245daf221e3dc8f11f11f11b40d3f30a44ccf058c5aaba6c4c38f738a43cc69bd5e5330b597d20a5dc89959534e489331e5cc6595729e6346353327ead8296a6a3e414c295d14a2ed6d24602246b8d329eda97616b2a6225b533cac8db11b24c53864b9215695a9a4cc52a7608fa7e56c5d8cf1eed290f3365fcab94f31a48c12505296b7818f724be91e1271b6a69892a62b4bea36174b18c92254905d90322634d0516a48c2897205bd7f2fa1e44595b0ea2ec7b94f0fa5e4a5949635590c6a762ac64aea714cc95332a6d44d0de89211f1d46b92301ad1f1325e46195d29255c750ca50c1d50727644cab09d956c489da4e11f2ec658d731a0e4c58ad21e2926491e0eacc835cab13234c898c91b6a6aea0ab13e324ca8c32145388b09a26416b0a0ef48c7b8c307b91732c448a702cb2a56899186998b19332ec2c635cab21e41c7788f19226454cbf16311e1042c87914e61a3e246cc94a1ee264b94f45650d)
(br 156
(k 8 24 0xb18bb019c79a3e1de3c91320ab78bb12334c4591e11e5345296d2aa27654c7d1327b8898898bb1a641d1723e67816d6f3165f44cc8b12b20a48c538f323e7b93f364294614a78752baa9a7a08b47caf9530ce4fc938b7953266798db1ce3dc919592da26626d550f70d90ea8b9271e639c5297d23e9589585fa3e9a81d49397d4ad4908511f1a64fc7b9051d47396d292665070619771c4aa84129258c9f80d1631d4e29b539a10a4c8c2a5649d3d2ac16ac68a9b4221cb527e55ca595f14629cc687138a3dc6c94913b0ef25613e4d90f0ce365a120e2666d873a6a3dc4d48b95d2fd5535a3a89aab20f70e42eb0a0a23281d495aaa2d4be92a17e254389c514e3dcc69592950d)
(br 164
(k 9 29 0x2de1732acb596f4cc4ed2b2ae266ac8b2a1e53d170c2a5636c7794f196af8ba8d71ee8f96317553430c52c95a2e1022545c8350344ac53d172643788b31a5cc45d5f54c49c53c9d8db52c87a0e11e24e3388b1272ac2aca9a76156b1845d652a622cb91275344ed2b1a681821e324afa3e8d93d2ae52c57cb394d54c4f4b312714b46cab95f2d6778b7a8623e4f483af215347d7712712746d0311b0ab47d8b10f0bb46c539bd1a63dc49d772d6958878ab35c21ea9ab2047cf32065a8ab12a6f4a18c346c49d0718b56449d3d2ee11f1ee9d8bb1a6878d723c61c999732fe66c3dc799733365fd531de4ac6994b53c20e43c959851ae5649d9ad05d5943902a264458b2893a3e5646b89a6848193d10f1a6d29729a88d8b51bd47c5bd592aeaa823d1f1023dc1a8ab34246d7d15d07d1ab1d55d1365ecb78f74ecceb4220e2e88bb1611b1d4559832babc864a7e5f4d49772e6194939ad2b2176266938479966b9666c8990d92ac30e8394e2663b85acbb1342ecdb4ec1566ca7e57c45c83943266a9841d335dc2866cab20d32ec7f0879734cc930b31560a76c44d8f3392694659534ec4c9ee0d70ca3dd070fa2a6658b347c2645d85d2e45cc41cc3053ac634cbb0a736c2ad3f1266a42be5397926624ca98559ae0446c8cb1661bc3e84987b9174cd731d469555099ae657c4387f1de47c3b8a72e4390650c90ea838ab0bb5cc41cd32956513b2ee41cd69272b24a854c9d9b93166a4ac91f20eaa97713350cb98a524e5a8c681d5631b122e1076c48ba1e0b365d1f4ec45d7904d1173dc338a303ba2e29c6523e9386c9322e56506a55454cb53a25f44aaea1a6083a1e52c4cb62b2879a665ecab9552fa1b121e21c6189a5e575179684d48acb7a5cd35051ab22e46b95f2a62ec6997713f22e9397e868a793b1762b42363a89968505)
(br 149
(k 0 0 0x0)
(br 130
(k 3 3 0x1ee5bcaa995)
(br 154
(k 8 20 0x2e60e2918e72962b639c1a683883a7e558f75bc47d4f045a3ea1830c713bc56cc385d16421e3a91253c6195b1762ad1f2e661ca583dd1f22c47d331a611e32c1c4ab48d53065a3e23e1348f0a52ac6984782a1f503019e479128f96a02d1645d8a98ea0cb1d4ab0620543e83eb422d47790221e10f296d8a4e0d4bd93f2ae2d4dea1a103594b90b526635caa9431964f4a7846c44d3f15a65c798d721e67a0619e1268d88717e41c7514e0f729e99a16654ac844d3f17754c29c8f2fe2ec2ed071ee16b54c33a1e07219c2acac8f32ee5bc4d1763bc9e97234a868cf8bf1ee156b98cb2068d85d8ef1872de2e4f333656c3dcab21aba85d8a53322fca78b920643c33c79a7e6ba3e2a60e6a788daee30e558751de35c8694b206738bf89f8f719e3bc5f8799ce5fcc3a3e20633d071131ce6b94b0b943c39cd894b435275e45d495)
(k 9 35 0x27e8b99656c679570f65d45d8f71b630e9d8d313252c8988189f90729650c4b98644c338d31b6186798678de2aa538919ee2644cd6f11e328672b60ca9188d22649c818599021c44cc34d4336256cabaca5345cc999275d4c289198b5545bc9392a0ca59469b1224e1ae33d3f22630c338d32462644090a24636e62d6530a6e59915526640c4c8ad186634798c924e34d4b45c35c818aea0e9d8412ac2f26789194b2be3bcb78ac8f324e4ec3b91f19e8b8558558b31a615629ab23bc8514eb285186727c554c915526429a8f91a16f47c93b121ee33ca5a0e11ac28c5aea5c844cac857cab47d8b12a52c41c7ba46156c4855a7617247da715d2050b047c939c136e68cbd91711f1e47b9855bc565332ea4fc4c91e5350f36a23e05122c999562ca5c8c308b58c3794f18f1ee4fd5f05ca3e8382ac8b2e68598711f11f1564298b2ee42c6c8955542e50f1b634c43c9981d45990f5544d8a917240c4a8d945c5556330a194e68a501a66434db12ba10a3648f8bf20615665a461ee9d9570a51eeb9ab22463dc2b2818ef1593cc5d90f2965d43ca3e23e9d85d9a64786789311f1d48590f1a636c56932a9a7a5f45a91b))))))))
(br 148
(br 134
(k 9 25 0x18714a5acb5256dd8d70fa5dd5727664427652a962fa998f705a6d42e55d35a1726b54f03b8930feae85335a4acc894310f5b4750ba30e4ccb19570f76a4a183ccb591f286a4afa14f43c9594330c3a829e87a9229eb79a92fe29e4cd5713326c8592314f276839912be4aca1b5a1ee32c998b71ae3bc6187b9161ee699232164ad4b1522c6daa6a14a5f4ae90b26641ca78698ea50c95852d7d5a4d498a2da29457462b52352209bd15361c1b65aa762a47b833c7986d314778e715d19cd685d2163dcb9256254e0991286695c500422298a0543682c8aa1d4674a51b53dc2258d5745f52b14b734c89430d74d44a9c16545a5090bb93b1ce9596329e1de1164dca19ee0a46994f16329e1fc339916a40885d8d716419c1485961ca50753524484d8db12e1448b84d9a624c658e719e1265b8b3156112208c313b21427d430a5352c882e952628528598c315654cad9434cc9da121ae39cc68518e74ac39d350d353c1e8590c51ce418d4ada2565b89f2e565)
(br 132
(k 6 23 0x59439d371b219630cb3a3e48c39d5720a3bd6d16951c5a50f17251c658c71862dc5998d1321545687512ab6a3628e20885147574594a6b5265451d3b13b2949994b)
(br 164
(k 9 25 0x6743ca51de6285da0e2cd1b0bab68be90f2e4469ad087ada2d66b8db11a6b4b192a6447b88507d1e618646ca7a5657c3dc59afa958528b354c5f4f32b68b88d92b2e6c185cd4f2a63dc3eace2362ec4591713e4ad070a50a994a3bd1715624c3e8f71721e8b591b4ec46c1652b50d4510f2be8f877a3655d2b45d4514f7545143152b34c3bc3d14529e6b8952864ec3a96337a6b48fa96236296a98551ee20e50c3e973306b39470499a66b8a791621ebb852a7655c3a9bd35a58d3311b2c62acb794318e33c22cd323e45d4d08da561dc6d9912966c44493b16d30d8d15a25628a8386b9532364ec478b32960d329e35c9587d2feb78ad4cc61d1f07d1324ccf743c5cc839161ae53cd28c71762ac679472763ccb588b18666c4ad5f14a60ca5ac623ea1a6a1ae1322e50f57434cb18f714635ca69771b66749d96d1566344595d22e9b8ae85ba9e52c4ac5999d2fa51ca99ee4ec47c9f09916e43c43d4f35c3dcc712b2ec53ccf10f34c1ee61cbb95343c638d719e22d3716d26e28c568b31761f46788b36c43c3dc8da3e7388f8678ab46c6c8bb2562769aa0e1562cc5756718a6749d97d4cc12687859976176b384c9ae21e468878de3cc45a8a1572961f50f16636c9999d0f75145d88b3bd0509d9532564ccb58c798a56cb38a993b2965ad1f13b41ce697d0a6b5a2566d91f11f41cd48f35b45b58d43c3dc83a2e574b5)
(br 155
(k 7 23 0x22e2e655c16e5a8a310f2e4d312b3322a4a98ad22c5aca50aa6d41d46d86294a3cd5d36c9595328e55c598d91ce48c8f8f328659d635b445d9510f2168288ba661832d6b28b2ade51c738b59e648c5b5073462ce8b8a396f61cbb9336a43cc69ad208f8b3ad6b68ef1ce3cccb9733461555729a48c5b51720a4eccab823dca5935)
(br 200
(k 8 25 0x16a10f29e5aa660a7a0e66435d0f55ca595314f57cbda6a29e47cd908f8cb4ad430f73bc4cc6590b23e52cc513518a176a194b14f4acc68f346cb6a9a26646caf98f2ce214738cf17245ca595b14f50ccb87f2e54f45c9a94d14f43c55cdb2be30c58caf89621e7385ad3365421e7bafe28c11658d4f31e56cb796b2ae50d530d32862ac4b96726a36d1b11b1767788ba469588b90b5b411e878859ae4cca58c52ce50c8da7614b1531ae8bac62c69d99912b46cb588bb0e10f55d350558c32d6959992dad4a3e13543c56d3b23e2a69589aafa2deb396d0a316a654b59531ae4cd4314f57c50c3f8773525bc6b9872fe8b8a7a9a83aca2661671562dc7796b1aeb2a561674cc6c8c52e64acad97d14a2a50716547d050a98bd8f753d3b2ce2765a8ab96b56c53d4b13553462cc99b536655ccaa2e30e2c68b8c532a41c4d8ad50d69)
(k 9 29 0x828f714a22434cc52662fe858ad32a2766b9652fa5bc2ec3145d8c346cda8b392318e8b9332162666b85c8659125ac618bb43c42cf751428a8794722ed28a2853cd32e654cc1a36a684ed0f147152658c32de45c6c94d58c39c9da861ce4ed690b923608ba9e5c96b50c4d879b2e36c56843d1b41c5953b10f48c2cd331172467b8b6b6a4146185b51b1b628c6194736a41469887aca3dc6b882a665dda910f5a4a59de22e23666c8b8568d7276a1856d1b1ee4cda916a2aeb18aba9a8390f296e0820e5c987116a39832ae54d0513b2d45b41505a2343a8890c5294da8ad5742e59512a694e09651ad50c53d7d08b98aa68a19ee52d1f0be82cc9f3328b97310748c778459ce266828b9a36a291f2be63428e6291b0a35945f435c779260a7aceaba2e30cb4849ae620e658b99b23061568d9ce1e635c6c90b23645a8a30e50cb296a087ad66b9072d239c8f8ab18a2ec56a0ab68a195b2fe5f4c196733241453d1b28e57c8f98d5dc5bc8596958c41c1b635d8743c5150510f34c43cef23e9d86bd4f2fe51ce08ab2e62648395323650c6b877a6614a448a915a112ca91f276634f729695935))))))
(br 145
(k 7 26 0x13523e3bc3a90739a2b4be99130c9998515645ca788516a4242ed5b59416f725353cc3656305a90b4d4208756842a6664ca88d172424e49a1564c2aba44c5653720a0c9a6a52cb1844b425d4a18ef21aac88520a2b26c84132255d5528e4acda9a933a5b43098d)
(br 137
(k 6 28 0x2a65946293b2b6264b699d2be51c515052061d46755516a424c8a5647cb197516b26aa582b535574ab94d31a2248d933)
(br 98
(k 6 22 0x8791f16a6b8f723e40ca18f345c514ef09516a3a95b10d4cc514d696331a5654f30aa490b2ca5a4959a920e51caa94d)
(br 154
(k 8 25 0x10b58c77844a0618ea4ac619cc28b9ad64142ea79a1a2ca838a49322069586c9732b260ca19ab3326b86b9ee15955c95a9e4ed1f0554ba94f524d490d044aeabea3e21a21aaa90b3923a95f0772ac5c90d3425ccb395f2aa3bc2ac86ac68f95361c41d6515520a564be8cf1de57cb29ee1ed3315721a699b50d9514a595d0a50aa4acab8c347cbe89932a574a2b4225630cae8a93524dc4c9b22bab485c9c910c08cb4b06392186b18f62de23e5c9533525f4ca95d28a188c294f186704e4b320cb47c858858de51ca29690fa33cae8d918633861c9996330a294ab9a947cbaaca172da89585d912196a487b4340f76854934d0f10f1650bb112279851565ecab85aad22ca3b9730f729ee48b4a566ad1f16934c0057529623e86b2230e2ac4c87712a5bcb38b32e672424c8697f2e626cb7858ce73bc4784492e2deb38b328e1122dcf70e732c51d4320e998434959b22b43649330c51cd316b5151b)
(k 9 28 0x2fe829b2d48aa972a291f3221d44491b26656409502f295092ba1dec68aaba20650c2be8ad2aed28aaa76998a78554839b10c36a4ab9435350928e744528ad47cb681175353315f29a8d9d120e2b5554dc11b21a8794b2e650c5c8c915a5f432aead681b29d8995d43650d11f31caf95310a28e23e9daaa12ae8859a2e18d11284a6e324568ea0754ccba93b0ca58ca78a685348921a9994b2ba2b479884afa5b4308652068f96a0b71b319e998879de12a83a9a1743284a90a36c168a56144dc4d15b1122ecba95d2ae51c424cf29e41c618f71e62aa6142a6c1a6655ca38c29550ee9b8f347c269035643644dcaeaaac483928b8db1861143291b15621459afa6952b06c8ca2143f9b12fe0f43a943424a51722b4469ad33a254b69772ba5645a820e46d330998ea574ce91b1922e426a3e3650d05c89516a868aa8ea1346c95d33acb86513334c5b4ef11a2b495a76256c2b4215634c7b86b97653c6583587f294268db0613bc598ad41415d4144ac21e9da3630899aa6d088d2be4dcba9892b234c4a8895154900b2528b95a42084d186958cf28e264568b50ea224b699123647c999550b956565)))))))))))))),
(br 156
(br 153
(k 8 34 0x1452de1a613a1844b2c6364659db1921fd471661a68b9835145bd2b0ab1d452dad2864f4ad95729eb08a7a5e29662861a0a17317345c6ba7a3bc7b91f2b638ce694f2ae1f4d286aa7651d5d0a514714b34e2ac878cb594274b71922e66d9b310f5dc6c99b2d62ca9d93d5845958f18f50c4c8cd91760c2cc911074145cd6329e55dbd0559763dc8f8c51224bc4eb1a0b33657d0959b35f4a792f2b61d44bcc78c55cccd98d27643c4e88797f2ba2cccd9572b663cb7acace882b020b9b0616e6992b2c653ccca8a0c258c5988d16e2bc7194a14a364910ea1ee6a95714f47c60ca294f16e274ab96311ac08deb5a14ace845c9598abe829eb9a8a6352f0bea2e47c778629ee2dc5990f0ea28c6caba8688687798a4bcbb94f2de56c838d72ae1f44354b2ba6b4ea87531a594729052faa68316ae8e319243ca194b11e528992c2434d28b9a7634a3158d13a53591)
(br 145
(k 9 30 0x5f4c71452ac5796115a2cc132628629a6684658ad20e7289d31a4142bac89451a6314d90992dc514c92ca1321325bc7196134c2ba6983dc28cd3574438db2647196d15e1328f98e15413c2e624c8f9a11e62dd5d31a38c5498a3486389311e6588fb7a3244ea7a28a5d83e9912442ec8f95b28e27a47ce30873646282589d18ab38adb6e04b4159111f32c599860b298e718d302ad5331c459633560d9594af11a2ca698a30a50b994a5bca1b6a234e50af41443d610a530c294b35745748292218666cbb39a5f59d04ea7a51c23cb994a69c5b9432d6638b30c74ec4f51f15e55c2bd2b14554c294ad0b31dc468da9922964ec6496313a5acab8530c72ac3d9430ee729ee0ab5b5670af1a683821cc511e47cb69961966186585d98a798b786f0992bcb997d0579a6ce99118615e6593f23e274799b213a47c5b4c53bc32441cc728a26c7d0698c66445d9670f366c659220d931c9f9651222750545c1a62e651ca29ee18671ada56cd098d09a36581)
(k 9 28 0x1ee18aa787d20a30c6b94b27e5b419d65086ad6ad8a5887acaa687b93f4f4838c1886ade2da3656515738ace8b699d53c2ca6ba0a644a68a98bb16f52d3d45c53c2dd7d0bb594a693d38c6746118a21cbf88d15b53c6a96b16661c4b9470d24c91731a4acb385513a14f1921aeb7863aa68b8db1c61b24c8a793a3542e63555d31439482ab628a87a7a1b26757d0e3059ab6664a789f1925acc69472ce3545591713a638fa5342641c67294528e2a44a893147314c597d1475346a9975ccc684c9472d656d8306c98e8791706d8f31de28c568ab31635c6c97d5cc879472745986d9030fa4fc518d721e648a799d2ce55c9d9971de3cc6b8d33162acc69832fa51cbb5b461c15e7193245c514d914625c56d6f1a61b23e90f43427aa78b9a2e48a5e276276a796b16e0e4d28c327e322a194b2ae274be99914f01f53b57431d4f5cc5acc314f65c5684cafa4f56d0354ab986d593f2c60ea4c8d5a1a4f47292f0b716d1caa78d712e5a4f32baa68534ab29e14f1caa69e61dc9e8c30fa053186b68d9694569162fa35c4f90d1ee294778a91c62b4598bb11648845831d4f5b4c99a135a2b4e29a527e5bcc5969286de83555d1735f47288f03a1dc3499913a196489a530253418e5f4e0a9662c22c4b8b715e1261045f4a531d7309d1dc31c659cab68a7862ae68684f4e521ab481d4a513a568ef45c50c2942956d30259d4b19256c9daca0c76d46a85acc70c31326a88f0d53cc658ef03f38cbb8a928635618e72a9e29e18e81a1eb68a78e34342bc9113d09916e294354c321e1aa7990d1de38d6d15b2d6ab86a92216931d6518438cbe88b9aaae83b8e307724c3f8cb2ba53c6c8a91ca5a47d51d1f)))
(br 158
(br 153
(k 9 29 0x15f1ae53c5990704f2ac730fe25c598c545c32caf073414a685b9720cb1bca30d093a97812e658b71cc978d91aa1ae5c9260ad3dc9b10b2be4585b93210b35cc312f20e528858d72ec18a5290507263c8390f25e8185dc3254d0c945c43ca516e2f69790b2c66b89b15521e3650718763c13c5298f40d8315519630c6a8ab23e4bd6b052ae6554665052be2ac8585557304f35d2f36c1265ad1713a2dcb99053065bca791f14540c8787b9074ec40c83976206a692f0b70d543cdb0a52e47b082b322bc6d8cc8db2ee979c620e2ac6b89d1720d745d7321e16eaf8a59861aeb788794d36c4fcf720638d2b11717623c4b89d27e38ca78b19ee41c27d0f0ab16eaa82f8d711e38c4e8b720e3654b12f2765950b12f36c5954d34c4bc5489f0ad394578559b22942acbb13a0e63b85291e17223c9709d324354f708f34c35c43d5d0bb4bcdb079107574e308b89332c5986b9922ec618d30931ae6a92f10f36c5554d0db38cc6af217230c2a8d91c61aa7b835c4e9aa24cab15a10ab28429661265d83792a1b22ec7194a07f32c38c9f166274499ca14a2ec5585298669841ce341443c5d90b1c653c979b6d882745d83f0be3647b82fa7e0934ed0f2161bc3f9ae1924798f0d534c274b792f36c414e318491)
(br 145
(k 9 29 0x2c63242bcd31173643248b05da2e2b4b190f1b253c9d0c71bc0c50b1c61927985796f36c7b8c32b6878930b795d2b687a0e42c4f86191e13257864cf713e54cd3ac6146b5883a9e2bab98c7a5e3321727b8de0b934c958af1b29f831cc536c186b793a3cc53c698b798e5cc7b9c62f631cba8839a658c7b8f32ec50d1f013cc73dc30cd313a38c5d8f31224ad4b07b9a61a65c87b98e69cb991f0b72bc34d3f0c53cc648ad0d341c31c479868bb3618e30c4fce308b41c598a796e1a6b58314d31e68b8215171b25599610f1bc1bd072162ac458e32a414a8b8f71660c720e528529a64bc8588ba9e116718f31b614462aba28c1c62cca514514a5c9321322ec5989f1463142cc791223a831cf713238c658f30e35b46985693e2e4594a91172454b0499a741c6592f1e62ac8f8c99ee2756302d0b929436ca943c32c718c50f72ac698db1920a35bc9909922e3a95e1b12648b8a51460de6588b9a61ee6c85197218e648914fc41c628f719252c31d1f0e332c2cd2f0b353c54ad622e22e458bb172244648f3414e50278629a64c8b315a2bc364294579ee1b25989d23e2b5170c70a33141ac559a62b4b713f1a68592f15d16531c4f93b16e18a34d1741c41d4f0c51b214a728ad1262444e88b15b2da5bc6980d07213c578b731ce308b93f29e639921c67989796f27650c839b61b61164f8f31921845b96318341c598d91a63565590b1466582ccc728a1325b89115e18e429930db5bcb089d192878718db0db31c648429451b2245172a463)
(br 143
(k 9 26 0xab1724996d2645689d05289e639ae23c172a99772aa57c629ee21e3786ba5e0ad2650b0f727c294af0c72ec1c8a69220f664863cf753c14a2bc3d9322cc4e8a91223245c9aa11e54c3f9792c65ac578530c25a44f8d721652c638ab32c3dc4c96e28e5bc22c67126354518ab0ee1847b89915d1aa60cb594b2dc264c738c2dea793f0ad0932ec5c8af1662ac6aaba2dc1c9e627613a6c8af17629ecd8648f34fc2a66b86bade5946a86329e69d4b0c392eb48294af16d31ccd9c61aa574518f342c4fc38d4b2dc18e498b913a4fcaf8b715e43c798511aaa384985995e1268787b32c1764884294b4fc8185794f362279690f6a698618e17531cab0d71fc35cc50ba2bc4b85293e1563784891e1765a431d4b11e2ad030394a5104b90c72742ed990730579ae5c93214a31c21ccb1ee6a85a4a5a061966a89d51c2da638cb1aa6487b8c915332c6a8c73062bcb70a59ae2965d8ee1ae2965d88198e618a58394d715d2d2c389915d1045c98e858498a5316354b594716e60cb996d3cc549161d4cd86f0ee1ac568a50e62da6c8e512230c31c9d11e1ae578b70fe25c2ac498c72da22cc99ee196798488a9326bd8b98cb60c31d0b4fd17)
(k 8 28 0xb334c35c9914a57cd319251c2cc6f0d322e4d8afac60d33654f4bc1ae51c54a5eb989d8d924c4bc2dcd928c1ae51c4789713e31c9d8b7192535172ec4acaf93a594063a2e5d955156176628e51aa22e2e45993e53434d630bb2bc4ea5e35d030488d312e74c4f86b2f641c34c9b2569786f0916e44e895a065953f13f2c654c599162de2ecb187f1566585196b0de2bc5945d93f2b654d0729a2dcc309f0d33265cc65a2e5fc83a962065bc838af13e2942dcd50b34bca68978b729a22cd3196324a397929e8785acd70c513a52c5b8cb2ca8b9e613a29a2ec488af13a35c878a54bc459b60a38db514db94f20e4fc9911616b4bd172ca32ca58c342c5298e24c288d510e5dc5197b27e184558772be2dc8393b36e64c5496f1a612b2e434c34cb931caf8ab0232b414a594a7b3624ca696e4c8cb12e52c619c609f52cb586f16f2bcc996321e4fcf7))))
(k 9 32 0xb69a14ac4fcd917643c2bc5d90b18e40d170d96d43655d2365e42da8b8e313e5cca389d0d507d51c4ea9e9786ba8630641c146b9851d991862ed0f20e2ac32d170db0ee818b996513e46c728cb76c41d0b1073641c6cca5ebc88192228e45d2b4cc1542642998a22c3251b18618a4d84da1e28e9184bc5d1eeb68978f714b4ccb48999b248da113321e4e85cc2ece32c624ce0a661deb69575940d34cc9b45c5a44cd7319748cc08f7236594a596f21ea78598c91b2aa87793325ea181b2b48d33dc559870f754c324af2da60c6585ad4f42c9984fae64ec3655516548c32d0f0b724654ca398613a53d2f13336d2b13309d4ac5c8910c21ee1765b82453319646cc918e48c31d0b0999de4ac85a5e27c274db2ba2a8459c60bb3dc2ac364b734c3e8cb0ba1844f8e314c31c411321764a89994a468b9a665d9551462cc5dd5b1aa32c5c89b2da34c338872ae59c8f8c51652dc24ce310f5ac85810a999475946049d16328e7199114f5f43c96911f52c215452da778314d31332ecb38f329e5b4a2a2e1b64cc4cc778d31c6628b9a1e1a6aa8ae8fa2652f077a6647c978db10f26d4305dd3309d2dd0f14f42c79887a7632ca394b13228c978e34ac47c574e3116554b296b18652c8790b1a645ca198ea6836c3c90b0bb364364c910b32c718429ee1923088785530c36c348cb21619c7b89f16e43c2e92a1b22344a8bb1861ee32c3bcd90622dc268ba28e8d96568422e30c611a652887871a8e63a8a266364cc9572eaae8d51551d4c6ac2868ad)))⟩

theorem closed0 : ClosedState 0 238 (0x50004040000000000000000000000000, 0x100a1118100000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x10000000000020050004000000100000000000000000000, 0x101050100a1118140010000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, true), (104, false), (136, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true), (146, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2.result
