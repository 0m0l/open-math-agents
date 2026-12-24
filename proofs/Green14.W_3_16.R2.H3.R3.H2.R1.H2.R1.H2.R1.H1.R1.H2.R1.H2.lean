import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 partial colourings with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2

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
    ClosedState 0 238 (0x10220c000000000000000000000000000, 0x60e1010000000000000000000000000000) ∧
    ClosedState 0 238 (0x40020c000000000000000000000000000, 0x20e3010000000000000000000000000000) :=
  ⟨(br 104
(br 143
(br 85
(k 9 22 0x4aa32b38b3946152669272d46c90228c348532525d87f19219a9694309e28c9996323c29d7b0ce3249688e177324948cd48416a4643f91e4b4548970da5885396722251d1b13a1594a44a53530410e609351022644e8a50fa2a4648589461924a85899a1c48b0a199a28629cb52f65444c8c119251d030a727e2ec2b55113a3044591a176252274968bb21c2b494a42121324a308b07f2664e96208749c4444f2321d44648d96210eb796a2ce49cac9912ea60c475632669f8a08c940c5945cd35206112a88a31ea2548c91a2221165895929240c9f8391270ec49c8129a4a42989f91a25ccd17c43a7e1bc59d350a913c2345498227e4e87f036ace909bf25a2c656cbd8a4a6a122a091d102274968a4a8aa889a9694cc54456d4746c4cca28488ce10cb391b26e1cc4389d0dabe87393f11e2ce3386f08d1524393714e0984887f0ae2a4308a72220fe4383b1762c44a8810da274270c592129258c99aa2474cb97b40c4844cc9ca6a40c228692364b411545091254378bd9031cc244874641641fca913a6697e15226e3769a88725ab195b26608717d6712e46ca1a5e0de2527a9591590de27543122204a885d0672942c4aca421295745d555162444a683123a14c2e8ea0365546dd392224b49085d07f294488e228a665191af0ce2644788b13a25cac9411270b53507391e1223f86114a27423c8d2fc49c25c478e25a89a8c11322745a88129cb3)
(br 95
(k 8 30 0x14d31215128e5654d0ae2049d91d4dc5c440a8a14a9697b07f5044fd2909faf6588a890e28a4a46b0378a54a45154125a08e5454d1028d9111512ca236bd8a52521e48892d102648244a514e504a68e61522a24c8b1274266528a3151234968468f2152648ac8ba5241d4c122227e515391b70ea948318a312e29c3f879122274994d42a4a2895162474ac9110e6244338a71022229a9768e92d14e1dc2586f0fe5943485d29a0f24a85a8ea604248610da5449c858a424d4428c102594e274349320ae23c4b96b13a46ca90a92a21524789d3242c45489d2ec0aa4682a959324a304e91a28a4c88d8f21fc4085d10a2d4b30992364744dd3524519)
(k 9 29 0x58c0ec9a9191c539c39cc913f21c61d2714a1cec189123cd784593f5cc5cc324870cc68c2c5372f60cc7395b4a42652b0a519239c6f09499239c49cb11ac24c588b51324a4c38811ce5ec5288715216223a260d614a569290e64448e8ee0ba8c96a4849685aa8a5344852910a2443489c9320fea381f8960f246851cb10d21ac9092915a264a92222060f2589265444453512128a2644a95122249c3c9730a92420fe39a6e6082d4b12042c4a529c0b4be849a6a5442c4c914a1dc538588450ea368589323349983f982162469431524e8a68c116a4449494146c2d858851ca9242234a691d10a264ac91112d4a4a708c9212c4ad14a44ca89350ad3245446491b26650c4591e1dc2b4cd13a4b82444d422c2d1292a4572ce564174811290be4dca31371e499076057234a71211023081d48d23a5044888119a5648f0fe1824d4489210f23347a89c94511e5487515120442926024d290ea468ae0ec2486211611a1e4668ae0f2478949ea24ebd91b22224c3d4474551395aca91652f61d8939020f22a5192c42a44bd192d4091474a292923629c4984511a2c44c91e0cc60c810de4ac2d5572940da24e888b50c43789329a5449b88114a26496935274b3061c4dd6723c0aa2583f0d221c770c949c4a47f0c91ac1dd570b10eca90e620425e0dd3728c488272a296218c4896a26e2c43b95a0a92c4358792422141f8a32ae244979661924e813a3ba5e4cc5894f2d649c0793f08e5ecc783f10e2f89389f8ca2442f9513165d48e83b0e61245a8811bc0b124c5a8c94dc4388d08e33821c2d992464a183715a2743f8630a91bcab8912f62cd6f12131255417cb12861cc2c5292f6232498b36bc1745886b13a0ecac84922212640850545324c5858ade1269c92106f2a293ae60870761ecb131213ca89352f611c3787f15a2cc4886629cbb)))
(br 137
(k 9 29 0x11a3b8b10ea3345a85890219210e2c93a14c2a44d4a32fc1ac7f0c90d659ce70e720c48828c4e95f2c49704e4bf1222c45926413a12e1797e528549161161cc3585f16214c3a8951062945a9261460c92a41acb10bf2d41acbb242bc82ec58af21d46688914a9385d9351162a449b5e9485d897a3a4d8c11e4499271ce11c4d835ac2222608692722244b9290ae0d6548a329e54c16c2fabaa961bc738970ea1cc948ee04e8ea5a85d12626c349062644a44d89d3345284e8cd0f22a4a99624f85185d962162938588fe57c468648662a24d8910c92a42487511639c4c83c89d28a2645185708e13a948359524f81fd110ae2a4a89530a624c9b88d0be668a292920c2a45449f07f24c1249b06622c3a89919a3b85a83b9465280ea4f8270a654c2f9371525a89b25c608fa08127ca88cd0ba16a488c10ea12727d5315209f0ea5a8cd1b2534428c10fe2a44d93a0bb27c8d12e162528991164dc298c950c081126a28991924849f8d615ccb94f07614c2f9270cd1dc4d9531764dcad0311290f52c44bc931b24e92125a062348bda3a0ec24c990935941383909d444305390b10fa0c4388791061fc4894d0d21542747512423447057174265751294d424eb28752ae4b4a29391971245d84985d2c41d8550a28aeba847252215370738625288c8a52d44d41fc4449705539c4893a4bcac8391271744982719715c15d3f14a2ce3382b9452b64fc4b893a5e464348992724848e92d1dc265650b111c9f0f50a2a523d48c95127c3344703499a888238c208e3691d0614d433479135232488429271261d4529352c65448e92f116184368791227384989aa522c47a8b494a26436a5a08e5bcd926e1ea2de6c8cd2522c45d135252364504a2a3249c2953f11911c54c792d4812cc56c1256724e05b49cb109325c29a59a6e53c4dc4712d2b44a8a096a3251b)
(br 136
(k 9 29 0x364a71822756715d1b22cd6107f4b45cccd19726c648bb49c234bf2fa4a4b18c592956c4d53d05709f136538c1266564b19732b624e2ac830b15b4468c909b2ec4794e6a49a9671065ac4b53332e24c649632b62ecbeabe0ae4cc5294d2ee304ab99a1dc9e89697e13349c9695526a5b4be96f2e2a5a9e1764d4b38551163046ac833325fc948a78bb26cc1af6058adeb69a90aeadeac84fab6654348998fa5944cd1d29a1763b83bafe26c564a08b555c45860a521294cd2d2e62cd191270ab2cc274949592ae52d551924f4b795b17ea382cd2727a4b4b985717624ca396f16f4649481da9e2aeada7609b2fe194ab85511ab096f2521362ec4996f1165dcab93b35e59d4f2b69f851c51cb10ce1dc15d2715f1fcb329e0fe49ca70a73042c51903594e23c53cb52b64a8c914709e12e598a70c159c338234c14e4504cd1671369f84d96a2da3b97e8d8478972b615d5bcbf10a594528a3133474b09532aa2cc4cd3911a5cca393f40c2ea5f84089b12d2745f48d86924e474caa321fc46c8518b3d4b288ca6a1824684f99a3586c94a1754d47aaa605aa4e2348127222c8d85899a2a62c92d0fe4644d8c111c9489694d1125249c84fa5254c379470fe1464b88d13214c2d45f236304528fa159274389492fa1e4102275273346088d09b4a48c84ea6a13e9684f97b58428ebd8570b4294428970da4643c9291ea3045748d11c4a4ae8c11ce214490b1282295392ca14a0a6939192d4b312d3252b)
(br 140
(k 9 33 0x2d4998598851921dd2d0ab63cbe8a59330c15f49da6a26e9c850d35316ae89b91e17ea288b0e75ecb9817e738ab102274429411621ce9d8d91372d42749a8bf55c6485d55f2ec4d52f4cc5994d59c4f46488d33262c9b885272534a88b112d2d4ca9652960eea294153c08d39d3525a2f664a422e2574a284296a4d4bd88b4a423a9b86c8a913a305451620a35ac58aba1592763044e8ab2baa2b1e16728cc929e4bc575291292ba9689da4293829c5989925e484ac9ce1344a44e8a927c4a46905d2c42c4810e73244d464a5a28c234d913714d1295644f851992a292d2142b2409352e2594af92f09a1749487526e5aa56192205450d21f4da9a532a624c09492e25943c9691b22449c9592ba9593d2be13228a588be8ca25428cc94dc28aa6a421662c464959242558a6a5a1922c53304dca3324b59332424b4ac8870a925a4c90a14357c2a4bf4744749b98223a4ec2053725621cb540c1454ec4ec932825892f1821dc504b3141214504750de2824c82fd67324515290c949d1b)
(br 142
(br 149
(k 7 24 0xa750c458b11364fcc08a9242364968990f21fc4c92d1163648117e25c469a51523d4b29351ac1ccc10b216a3645388b12e12c3788d15215a9a8990a927a5f89fa522b260a8a2923644d92954c2044d8fa2ce16a3346b0811fc4c85894e2a45f92928c2fc238c11469b893a3609f0911745283896a3341fcad0bf1a4589021ea9489491a2a4b3)
(k 9 30 0x46d7912e9d9652b24f44f4d90e2524c399710652cc595757c3f8870ee26c2ac5149aa920f24085244f4f50ee539972662c22924f45494eb98478d92ecaa8c1155316584409490e22a4ab15f0813647313d46d670a890214e8d86f26623d3b0811972ac9b49c0fea4a5a1464cce7073a66b7824d3d2929f85a8c125a1cc4d93f156818234ab2f246c938a94bc39c1e473a662664c8b3a822669092d0a54fc40d3d1514bc4cd3503886b59d591a313f40d490971ce23cb30bea5e2667395f0dec589d8a71ce4d4abae65f899a520939672ac60c8f2cc398950750b34bcb508126cb785a84a91e9984184195626c4c8a521c584a29210fe224468a91324a4608d62424b84d5671365bc2055f14a2343a92929c4d4738479661fc908c114e1cc39c9392127e9995a2ce39c364b31a45143655326a584b79550de57c2ad7d25e4a4bb08122c0ba909622a2968505271271fc4d86b11a2c4af8972de13e9999a1b224eb393f252ab859812cc799a504af97d1ce3f822c72d5149cd596308f61ca097d2ae39c430a54fc49c5296a24e2b8a9ade14a538be9821b25d8c18a71165046cab25ac1953552459c2a2479ce1ce4d88b0a09624b847b0e54c3595714e818938aface39c9092f26a9da860a53642e8b51521664994d2821b2b5899ab25244bd4315f11b2cc4f3a6166de89081249b376998bb2869f85f47054318255d333162cc4cd1b133684ac9730b36cd6708da924fca09751464f4a69592ae52ca1b120812cc5589b4d44fc5d9672a66249d8a326a398599160b352cab9290cab282969a8574bc8d8731dc2645486f2b214e9a8d919a27a334589661625184a8ee1561fce706c9662c4a50a713628cb507716a99859a7e12d2c49f8b30ee26cbb49d37))
(k 9 23 0x1360b992e468a392d27e5892b1512645288f1771dc54426458a729b82c52b2e69385296a2562349d8770ae25c3598b11cb305d11ea783d4a916a2a249ca515a304c194e16d4f4ba885276524a28691621c44089959c274c913d24e544608ad102214648b51e42ac5892a1712aa57ca6951256a39731395243d5370b625aa089490a1669d8968a394a1d49d8570ce4ac471371dc2a27a8548b25389693b2a26489696d3125cc3b95109726451ca71ac0b69b92929e2143b91e27a525672fc2fcac881a864b42c56708f2369d8a191b4fc2ac528930fa1ac3b89f0ca50d2f08d91a23654a562ce514519512aa9b83b8871625b435829092544ba879152234ad1592369792d0ee4fc9d9371621c4a505d54c4fc8d91a27c248664b115c9596628a2a4a18691b2624c10aa962214ae8cd1b21d49da4e0e7514d09b92e6624c0860a4e56449cd912f11a56847a761829e85f90e1664992d4d44d44dd2f14e564bb09f96d3d4738558be93e524c10a2a56292aa9160b13d51b04b9373d49308b17f46c9f945155534498ab29418251d434b449d354a426c9581cd670d62928d87391e4b451d2926e10a4497e24c514bb18928a1672954d2761d4acaa226e5688189b91e5584d8a91f417eb3a6a1ce9384d8bb25a4d4738852764ad4332521))))))
(br 129
(br 136
(k 8 25 0xbf2a61aeaf9574b4649992fa5bca49352a24644084b840858aa66b9510ee39c2048304dab63584d94a5f88c98211e6185f94e9989a96613656d3f11911939d8b2e627a2c230d6f27e524a895314a3b56712d51c4d42ae4657d2742cd471472aeb792d0b34fc528ab9921cea78358b229c2d4a0ace08c93a4088908d2649a8c930a10e529655441864d561136234538a51926c85d57d26a608b79429585f92d27e9c84fc4f55f1ceb793515e4b46c8c318229cc59731664ac296524a69871da22c9e8af16624c4c93b57c46899aa639c2fd6d2ca55455d352a2b0a3a0812fc8a93516a3643f8231365fcb98c919a21c4b947166558b6855cbf4d531)
(br 138
(k 9 30 0x505331331514ed4510e132328750a712f564465332644388f27a4b49889b131314bf2d64e84bcb39192fc5388f31e1a4459512d6b083d84ca5e9a85bc4797e2b44d4b515e624504b10d25ac3da3e13a1469a96124c162a2aca25e1125691f11f2c4ab09d18a1e4348811ce05fa564eca893a2b49093d4641543c89d2c25896b2d22245089323411e26cb59572c253cb135c4d49782a88516a2c5450a8a564ed5f1672ae99862a3e2ce514438b51162b47316724c5142fd3b35c26cb99568e8584992762849788d364314ab9671322acc58bf87398a57cada661326c97354c2045145a88d2724bc9aac2284518ac93a35c5795351c4f851c275350812341f47323253c13a598bf0e61dcc514f2ae988a14ac57ca385192127a5949ca56256bf92f162474a78774ec4ed5313b5042fcaf91928251c2b5354cc5582cc4ed4f32e1cd5b0a65043f86b0ee68cc58971561bc8e898afe4781fc99316224aa98909d5bc5091d1625b454425c8d2acab8550813144d5191630dc204471a723c3ba3e618978b12a62bc4689b0af475430ad16223c2a88312a18ca286b90e1123886f09b24c3a8a10b3274618598c3234a98a30d71265a8bf0a188f2a62fcb390e04d2054711a55827c8918651cacaa223a24c518a113a54cc53344bcc195b1451454d4314c4afa8f8a10732c451410e5fa5e5584651f4849684d55b54c4c48f8c50830de194af0f62ce498a115651d33073a8a254c08792a2524aa93b0f6063514a311624c4b85fafa314a38a11ac1322e86712e5143c89511a18c3985593a314a98b150c06e5587912e62cbb97f2e621c3b8e72ae56c518bf1164d855c9793a30c5cd470af61caf8514af39c5145192e28a5885793628aa18a2b162852b04e97e4849695714647c9d8b135cc9)
(br 140
(br 100
(k 7 21 0x32a26e4acab97e4ccab94f0774dce718a50c8fa8a1f4d69973025244ed59182266969210730ad30c4185493610aa092d1260c639ca30fa2bc39d3b2de0faab8b99ae50c26e31a3e5ac4ec40a42a689b95609d1862a4b68e728c4dc6196d55cc18a7a6657c13a51a3e23e274ad11f21cac87d2860bf2964ed4f15a1f4a184f10e5789b95f4842fcc10bf2ad35)
(k 9 36 0x1269b9ce6b431a9a20c0be46a6a11a3b84b0ab1bc248558ca1666b89b3044b8a315e1a44782c5372a45f4b98730de5749aa8a2242ea549020315694ec559621d45188910a23ca89455642a5710c526a5a8244548ab962304c512e5cc9692b23e28c9e8a18b12ad1d07395612caf8af276568870254468a94dc96a6a6445198b2fa60c4dd7511e25a5a9672725442a54512d11e54451975474276a29622ac4b8ad15e21c990a727c1669a89508d132628ab0990f2544bf8af15621c9eab22c49d28228a0de5443c8911452046256b23e604ae88eaea3049c92d2643988f873a3a4dc4a96509d564ab053a3a47c468e763c4ec4e98f2b252c4091f5342040d6b192d182182ac8af4ec18c2b8a71ce56c608af26e9985153b2744dd4f0cda6e8f8ab04093a2445a8af2b2a084e93658823e2ad4f264df83f0de65c6055727a664a596109b2ae2445a9410e60fc40a6e11a56cc193d296af8ab8812b25749e9612da5e4139630de1fcd797b29e5acc194131e2f85a8ab4cc13b2cc8d0a923cbc9ce4753513b13a2ce7390e0f21374d4ac9ce134c58598a68f25882cc6b50455d1d14d26aa78a091d35a604b294d59c3144dc2b8e71aca297b29e5bc6306b21c5349b92d28a4ec4b51d0de4d4730409328fa565f84989aa9611a609711522d49093d08d2ac3051d11f21ca09b22761ea9b8544b2a6ea693d2724845352d31e2822344c8612764f49c85d2424b4b28ac96a6054509d11a314c088f1bc4b56b14b2ac4dc5049d1563144a86f2ae5c44f94f4cc28a9d8f52ba5344ed8f10e52c535872ae2b6564ba92d2ca1bc4c9b34dc2ce99ad665d6105a95f4dcd58dfa9626e308959b21dc9e88d13e4ec2749eafa4e49085195b2aea289ba9e23e4384e891356564628af2724f4909ce26e608af9562ae13e4ba669a89992b2ae4f4ac9352e65f46c8c123e08f47d45474c3))
(br 142
(k 9 36 0x1ae4ba662eab382147316a3345485f8399866297b0ed15c2c49f9ae2ce584a995f5cc4bc7f1334d449a8a0d64cc498d70ae9d85f98213e0c535d4550c39c2fc7329c59812b59c4ad57544b195f0cd50d451ae4cc154484c316712a588cd0a89220995eca93141e4618cd0a95d4b50c513b544c489b2f627c9aaf218a3e82c453a6650429d9930e6b8738b150d611694c44bc95a5a1362925985726265c418a293e26ab78930cd35d3f0978a30a5335451122d4b69431ae6c90217e0bf4cc3cabe544909871164b44f9892f652cac96b2924ec3f96f5fc579310cd50c2bd6735c59c4990e17e2385f8ae1ae518c30629451525f89b39c32e9f8ee2ce30c4f89b0ae35cc38872a6c58c196609b16a6fcc19491b262c5994357c2b92e29c8f08704b8891b22cc428b52947683663b94a4cc5794125a18cc314d70caa8b391ea28b105688f2957b32e624b685388750c314931828f8908cd09f5443048fa862d42fcc309323e4fc469660b12fca908f2869a88f8fe2fe4d88f92e29cab)
(br 143
(k 9 31 0xfe23440aa20319325f85f8a72b4324af1591b2368568f25d4b284e8bf15a1e4c31669a81dc4a96d29a564bf2ca2cc589221411564e8d71621e47316b62c428a88999566686c82823ba6a59d513162c4a90ad933544a68971b262ccb91e15b0a893aa38bf2cebe8b32664fcab8d71621926689a91e26aa0a6219a1b29aa86053ca31869a8c4a5e1cc69cbb947564c593a2c46698a13a30c628cd26662ca18612c65fcb50c99511169a9752ce5645884b2fe1dca39820ca2fcc59511529c84593f15225eb79310c655462ad21525bc9a95d2b2272a394326218c62a922660caa394318222433453ade35c64a4214e25d2d1210bf17d2725285faaa548d916a2da0b14c4af314314c319a1b231467061a564848b0a958c4aca0aa228e545810a6951336648ab11269cc789914a5d45989516229a5f864a8e2d4d297f18a9f84c8979925052d0cd282ac864a86151087274c3152152b28618c616a9693f17550430d5924206c8bf1564857d294ac9432de5052f0c529d3502724397e26666ada5ec2b86f2b21fca193518a25c8f514d91322d43f8a92ba5a4bf8892ce5dc9c94519226aa688d2820de9f8cd16227e535890a919225aa289d19a204a504fd355d49c94728a4b4625410a6ab25d55156c50434e2ea6a18cd994d64c4e4a88a934e52496971063192545651415658b0ab9472baba8abab2234cfb2e2e6624a8a4215a5045385999a23c62a860de262514bf9575945a8b1286334bb95111a59c4493958c504558b11522a29c94316a69c909974cc2ac294bf28259cab89d14274c448471622cc3b53934e2d458ccd182166629970e61ec498a34bd37)
(k 8 21 0xab276136a195504d962a285891e28612c3289127a07f30c2acc13b4a28932aa9b85888b0bcabe5b57510a284469432040e2608a295a225511390a71e45f88d12e51d350950539daa295526a102559470f611e438ad92626a2e89f2a42fc9c8af1512449582fced26a5643a8b20ca3c89314e0ed23c738a722459d472aa1f41e4a109b0f2589432942fc3055929a4d4d708f11a26e16660a6a29c548d73641cc518968fe2444a8850892b44dcc32fa554322a18d9534bd859aa21165489697e1162c48d073304cd06515b2fc989730d750c568a315621c3b88909ea993b2ba194a89590f65142fc6bcad4d4548518ba136a18549352ad3707b20c4b473a561834cc3b9732761ec959d3156a684bc39d2b5149b9332ba554498d72862acacace10228a958c30af3326b94351cc9))))))
(br 144
(br 64
(br 102
(k 9 29 0x50c364a2a5613b29425e4eca55344bc9d94912257d0513b454585731533d5510a8a9a214c48552d26b51f5846c97d15a284a98a4a0a4c43a8b092a5b44ed152ba0ab4153310a2a27a8a8ae647dab1511514153712b1150a5414a2aa247c988f56644cc8291d1514c44f99923c47ca3ad629a4c51312f23a25ea488e96e574475531615443256d0a9a5ec48c4a8e13e16eafa9a47c7aa5a29a574c496d13644c16696a5e5bc23496a3e41454a520674740ca1d4ac985544414a512a6c8ad1620e2324428b1312254978d92845449b9530aa9d92906747c2b4949ea192284598550d21245b88509f1b4948b10c52704d11e58423d0512b294585452d64a4564948d726e7a91312b1926c86c9495344989d856a2a3d4948850e28f84a4b11470fe528f54b48b0a5145534a99691221948f8a930a15c27c6b2c22846148d0a156420c8914524c28aaf92d14254c5586d26652c8e96229a5bca98aa14a3a82bea290a4b4588893121543a99228a24e519532c2294338568e62449511d2924c4a89452c23253714b28a24c9b8754a45649492d3d420c4d92911e15c3b9611ea4ec2846b1262dc9886cab62b6998a2a6e8284ac97a7626c4c52d22611a8f8f52fd3f0ab1362cc488a10ea05d2a5053120425289509b3644ac471292142cc828e22523985495a1362c43a92d20a544568550c64ac469922521ae5488299215c8e86b15a1c4bf0a90e24484692908d3644894925a2b4c306b11a23a898b31614a4ae93325a23aa493b08d2fc29259896a8ea99310692a64dcd71051454744a92d1dc51c872dd1b)
(br 100
(k 9 24 0x254478c5873aa25d42b52d28c2a4830c322c3e8959421526c8898a323621cb708b16e6b8ae9c725c2144d4d9164514a98d5a7e558508a94a42b42dcbf18626c22ca314544c11cd704795235c5141897e1a44b87547c4985490516e6c8364470212a4ab17608e54c949420a92dc4b8ab1f591131156284ac83bb2225c3a88322a25414cc313b2c41948a8a12b42b44a8d7162de88d96e1ce454a6a260ca44c8a91f11f534a18672ec2b46184b96e5344a88516210a2fa562b22848a8e729a254429360b769ca28b1252968ba25e5348284ab7a4d419c45951454b68b391a256c882ed6723622d3b12616e6c8a49051ce364a112b4b42c47d0b70d6a184d95b12659c3b81a97e1ce508592522ac8d93b12b4dc3e81a1762c47b12d16e57c2dce72522fca6a2625a1dcd58428a11269d85504f1e430895913454284d90971f45585f9062262ac7b69c4544a9ae39825a5591e062518e71862ec468b11260e722c1893616e2a8a105525c1451748b2925d4545590420c21886511a19d1512d1594547516125445589224164bb9ae50c97a9223456435d4522435c7d2ce24eb68970a920c28a9392926a478978ee20a508ad92616e24e6ba2a12627e5194326225c508ad10a3b4bb8b1252454a6a262264bc7b1271862ece70b72524549788315229251a561ce35c4c51b0a35cc9493511a0d48988f2fc4aca38934ec2b49d8508ce28a9f87912f46c2152947d7b)
(br 95
(k 8 33 0x1fca492d28a16eac87b214c496d10e54441897316134478bb09b35c1e47f2942dc490310ee1363484910a4a854c9d94d2663ca6a2b2388539374642b43c8b490a46810aa496e2349a8a30e20e63f8311544d5150a71b411a528528fe4649111920a2922ea3c9ea4dca296d0914543d43f2e629a9d86d0b60491fce727e0fe1cd2d06d2ec3887a91a2dcb108c962162a68ed07f0f2529912928f84ac9991326e35cb726a16e1e89b0421c447c730921b52909722a5d4518454312b48d91208e2c25d40d45983f1ae26c471611c4b98bb26e5288d91a27e2495d10e2ea36811d1b2ac15624a922362365290a27e5681844714e1acb707722411c6b88f0ae16c3b9372264cc2944695129a8f85194e21c2c4b71540b369d6104714e4ad7b0ca4a4829870551c44283cb227389792b226224a886b23e4c42245897309a574d3aea14ec887923a4d41f8e7034a9)
(k 9 38 0x18c4749b9132361948a97d0a513e8296e224769291624d48c913364b59311ce284ad8932964ec21435d354fcbe821a662ccae8f50d7294a39051da4a43c92f31246c5895210a4682669a9450d65b8b33224143984149a86b08e5b91325e4f95d1ea1b4948ed1ce24c4692d1624556106c9612dc0826c92f1ce28c3d86b90a4b47a89708b0aa11c9487b15244c9f0e65288d9620931b22a4b726e1162e85f0ee1b44388512e328b991a1528c88f1061a87a85d88b2142ec7a8e70f63b5611624b44908547c59c8c97310e13f35cdc98f33a46435d7325a4ec3293116629c4696716251cb70f647d4d03d82986a47c9b88f2361645894a0842a8ab22a124534a10b706a1242a9462242385d0e64644b8852541b2034a38412be4cc4d96e5647690505d4d4598851ce1d4cc8a10721525289522a1ec8f86d11a4b4712562b41473d447c9515623c23c8708d4dc16d6d2b427c7311f0d25d8e725215449ca114716e49c23cb128c1731ce8a8392364cc9b8a10e6588ed0e25343e8890b347c2c49513e1ec55935146184970b3a5628a8f8e726e4a44b8ee14623c5d98b2924dc298308e650c50822c792cc2cc9f0772243894a1422948300ccb3142254418a309e1ec47820a4e06a8f94a14a4485d0e26c9860830a52ba348528ee2d27691b055544535190a5134468751910e627cb0a6a26a1a4ae9150927398626c7a89310a2a491))))
(br 89
(br 85
(k 8 23 0x18225d2916273896464388ce2a23086191625e3053915b1ea238a1abe262bf93d03f982a9873a9623e304ba88b30227213c9ea929b88f97326e4f4a9a7e14a3046191927a4d4d90712322844fca935c2349f16e10a3d41cec193523e1bc4d8ea1844a88f94a2dc3d44d93d162508b9a7e182214d91521166b828e58a0a1d4428d90a62b49e8279494741167aa5247ccd49c13e3889b17e4dc5b47f16e9684b82a55b13924c54d6d2522c48f99a1b23f89b8b72fc4149b92f30452435c911b2a3a361273043f8a113e25c8f89112a234a708e8f549c4b8d72322fcad8a70c239c9c89315947c9a8d910a2dd15)
(k 9 31 0x3d4c31052a41b4b10ba162668608ea644524b70a9214304a709308f952948a724cc10934144189717e28c7a91511d2542529592d11c4dc518312ea25c4a94512b4e45f9152c4146948ea11d24c910609372349587512226e498a716e254ed1130ac929664828499625bc538a34dca192b39c3044bd371ce49cbb0bf16e24d911390b14a43a90508e244768bf2f620cd70244c1174ad11924e1228f877106182a29860fa24c829b22b8948911360ae5b8c30ec528938c312e59cb795b2761868f8e729a1625f87aa0a4d47689383494947c6194a24e4b55f0c324e0ba5686110a2549a8f21521e4279152a230c8d0cd1bc16f4748f8ad3342b9153644dc9317629c8f0bf12a20c4592d23e2bc428790ea12e3796b15a51ccc8a7062174488464950588ba7a85491a4a42350502b8ee5784a919244418850588924d98215335c4692f1225084b81dcb72344d89510624442854876284c88613340ee0a72344295225c4d96e0925087925e2444703f92207ed796d0c61e45385d16d2dc5094a23a19a5289b06915ccd97725e20c4a8493642947691e0da20a2c4951421dc5795115a13c5288f09da324883ba3e1622dc6089126e469860f20ba8c8690c14e4768a529a4a40aeaf91f25247497ada1ea488244c114a0a4288790b4bd8608770ce59c831991bc0d8a112e1826c9268d85089d9825d4539451da4d4498b71761047a8850c115c8c89514a2b48a8669b2142618910494ac9f))
(br 79
(k 9 30 0x1ae50c4d9672dc4989f95e5acad89511a2ac5296f27652c0d91ccb74cc4888315a4ac4746c919152224a595f12749d5f26c4383b07e44c3b85b1ccac93f1cea98750732342b43290612d16e39a6a256256a2a7624c2dcb39354cc534a98ae2ce0de59ca48bb11a2bc968419ce24e9fa3a2ce2353529a5583d41b253aa64d43c95f49c2ad4b15e28a9d8570ee584cb8539ce24e9f89fade1ac49a0a15f54c4fd4556c11d4cc50961226564732e611c2d86f29624c9a83aa9a4ecd7073a4e26c89873aaa4d4498af2de56c9592d4a4c10ac9290ea2341dd3b1453d44acd925a24e61cb39da0d74a55b1290ee2b8949260e69a849cb3a86564ab3044ba5e2864784fcd70ee2926083fb0e5fcb98970d759c2a53b09b4ac4696b0d729414a4d8951122345693b25620c4babe1bc4a4a296e28a57d130608ad4fc958d62664782c54906f3d49486b96e3649d860a664ac89a4e668978a29534ac4bcc091d2be54c2d9350ee938b72e64ecc3)
(br 84
(br 156
(k 8 24 0x1ab021d1b334ba86ba6e2ac35cd914e5b8a11352ec2c50514511e578528f22956728a5ac51846d2f2668296115f54c20aa387f1121dc738a35d42946f14d15c47c8f0334d42948d94726235cb095314e0ca7386b1464ad3b13b11b4153f0e728e0de51caf10e20ac496d1a15547a8922365b8468a51e45b45587b25676882876a5e4aca3a6e23623ebe8be92b1ae56caf4a42245b99a5f8938d7a3625caf93714e26c418af1221ec478ab34a62c958e714247c8b16d2363348f9310bb11f2fc5b88291629d450829ce9b847cbf2ac3b5490893124d4329ea156508348a126c2ec9a8a99624a88987720a4dc5089b24cc1)
(br 68
(k 8 23 0xd70bf23617e29d373b435d5512613b0d65f8a52c44ec1f4b74a46247a99a05710a44c9595114239c1d96e114248a51745b48e88e94a328334492353b292214aa9290bf62cba8930f222c5785d0fa26c5094314e49d050428999ce25c3593b09747cbf04b07b3b4aa9291543c88b2ea24c2e91e23e2845795a23e10e379762aa1ea14e9baa61ae21c4b0a73129382b8ee292214e705b0ee0e4379532d2284768ab1ce292114852c29482b8591ae59c358a120a4982391f1da2842fd050d64687a8b1194c10174ab2ec294cd0ca584d9)
(br 46
(k 7 21 0x948ab0d79769b84da864ec1dd1f1460b74a42dc6513625c5589135c35d191051365684591b11d4dca69050f62acd91290932ec8f35e3b8b7226464c196d29a29a8f92914250c29a5191935c568970458ca39c9b06546c2844d95614626e3b8a493644c5151f3b4c90ba8cea8a3e9672862945088e8ca142254a3136958958771ce5dc8c8ed0f61945891f04a94b304931362ec568d911e234a7)
(k 9 29 0xbf2522eca395b1621fc57a8a26c5096113f24e478971734ec4c4b709b50c5381ecbf142958234648b7194c10b70aa6682fd131272ed530b3877514b08a14bc1925f95b1b2334498b746c0bf2545728626cb38e711f176938b72ac2ac4d94d0fe46c15e47855a36c492f1262dc8e838962244538c135c2341a447c8f324b08a50a6ace464a189b12e49c459560422ec55a6a156324ed08f9928d83c91b2265b8c49ae15528a5f54d2522945f5750214d58109490a5449a92b1167a86b83f9920c29f889976192978b5864b0a8f85f9ea192a897d116248b38a72b646c5b8bb11649ca1a0a2360d26b882a8a1ec468a29762a24fc458af20a25c539a123c514e711f1ae65c7a90538a29d47085294d904697e2842fd4d14e39c5785b95d2ecba85fa0a32e6c8234654bc2dcd707711e5286a0ee2365f8bb11e5685d89b0d62ac769820652fc1eca514728c2949724e35c568a70f50d615e6b96e2ba1a4e70ed4dc252739760ab304a11290f246c459374ec2dc5d9271064a455981414514528ab3642fc47ced23cae86b2ec989471462b4c089510618c23ca890e0ae458a506511e3487396e16e6b85fa3625c46ca108ca3e2ecaf1352ac4bc6bc9b8ab2da60c2bd194d48d83baaa4acd912f27662505325a70e713f3d44584d276116578b091e1ea4dcab1ae588ae8328c492aa68c4b4e6f4d68a6aaa312948b0a5e3d4524a6a0a1c4568c10b72c45851d1366682ac7f0bf28c668ad23a1565d86b9da20c5384d8693042ac7b12923620c3c88b1da2ac2ecc12341ce8f93f24e3348f08f9ce32e4b87b0fe15aa38b717623e2ad271471562dd4309510622c3f8770c66b8a384a89228a4a4654ac44c9591b2b61a4a18ab17e2dc2fd4708b35c5d8ae648608af0c147c8992719a1ea518939762265b86094e35cb15ec47))))
(br 74
(k 9 31 0xb120a4746ba4e2fc304498bb464a185188989e24c9989728e4ecb70bf0b1244ad045905304a715f16e958608ad4d426c2ece714624c20a5b90a1369a89708228a5392d0bb2bc324ad0c9454308988f20872ec57838859234d926a165452be09c4386f16e29c1c8610e25e4b487927228a4497e112534468b11b2348648b120a3a8829ea2441e42a88b12e4e4a285915e1844187112235c5f8b7162534a51a717e768c494d18266814a44a6e2c51d1945084d8899761825f8ad11629c2fd1f0ad28c1766c94a1466685891f083294668939462ecb58c130c17eb393f2ee12eaf8a124e22c59ca70c14ac39d4315f256618a199a1623d4d754c30c186518ee10c8f93f10a1ec498ba82fa5a4fc9d97626a164bf05d936338899421764885092729c30c47cbf2c447c8b0bf35c1749c91911a1ea5388f88d1364981ecbb324458458bf0f26b8538ea2846186f3042fccd4dc7309314612722c22ca515f2bc218938f22762bc294770fe3d44695a0f2648afa5a61864a261864b43d8872265344b8932be2349999a35c1cc3251f14a4e43d839962334bf14e478468529b226a5f88510525e8c84690608f30d270458a149c33992162538459ae07d3244b8530be2ec5f96e29a474648b73342f6589190deaa64fcc90fa2dc9b2ac2bc5581bc529365f86b8ab32429d3b058936184348a50893344dc9f8c8abe64845a762565084d926192334ab0a10d72247715f2ee624588ab29c2c42d8f52fcb70559926c85b9370774acc323e13726c05e4d93b2fc2fc7f23e978ad8d915e4cc4dca2a7611a4e4c8a9a162979710913b4bc93d4651b)
(k 9 27 0x11a2522c4156418792aa2848d2768f92b04e1ac5544710e194348792529387323e39c2ad1912750c9d91b29c47c6f07111a57c359261dc318938958d64d428c5728e4a41f5730af2bea18ab06b23c3b49489129a304ba8f52aa252a38acaa22768c9150ad4d51f30c2ac6091923a2b4498a726e14aac860a6a414d912944c46c7a8650de21c9b0958af8739054dcaa89da4e539351374a429d4304745d10e538751dc2568e85127e14e589050fe51c9aaea1126cc3c84715c0b29395624e8984d9132345783585328e49982454568a52dc4746093723215626c2b8ed26a9386090e1128988f12e23a518528ab2bc499150f62448f9ae2e62342993b11e2bc4386b0ee39caf95315313f2bd1305895654d4311325c25d1b13b0835cc49d430d65ec49d15236618579361cc25c3d8a99566b8224d70ee44c2b8c31ce2c41cd1511324c4b8939565b81ceb396e2bc8d8a1a521ce2b4831451066188f8469363e85794312e26ca5085284515154acc90ab0ca28c49d2927654c15a3ba6e14c30c6b08f98646ca991e08f23e51d2732e59c438890d64ec399372561bd4304796289895abe11a4983892e26c6b82b44b8d61fc528a328e0a2a3a4146b28e4d82992b15c294d708949c26c518b11268a8ab2dccd))))))
(br 89
(br 149
(br 78
(k 9 25 0x693d4a099514b564464952a2232a28608b21da42888875234508a095225a528528f228a948ac9293342dc44541364464575594542f1622dc9d8ed56c2b85886250c4458345439d3f076a8a6082bb2e0ae4454b08aabe3f82ba4e162a38a2861a2228a9492f0ce1dc939411da46457a362264d4a38aca2252839cbf2a25044b85722a5d4ac8609628f88d88d8f26c85b9462262de8a91b286262548a31151fc338770a923428c3fa4e1ea9480d88d97e52846a3e0ee17c8307752ccd14ebd85f85fa2a2ce3b93f24e22c608d914e2c49912717f45412d444792821a4cd069624898ac932464232be9822b6a2893b062aeb781accd2de1fc970898d273830d154bc5152911116754c529b22c25142a8d91ce1bca18714fc144a727c9b84183789f07aa225149b9024bc8d8aca2a2443e85130c9e8618ea12a898268972fc5284f8e72bc4dca314e26cb50898a75ec504b70f251c9f9310d946c8f8a294a14a2d53525a1028a8a90b52524dc9d8e700a1a4428b71162b63b8a7264c5)
(br 79
(k 6 21 0x9794b2ce564790ba4093d1dc948630b61fcbe9272a24bc4b96f0b5252a59150ab8ee4bc4b96f02e5fcb395b12757c31aa64e4cd07a902365190c192914a668af5142049f9511221023c93944c20c3f98227e738a7)
(br 64
(k 9 23 0xc528a151474bf15a2548d8c31594545088aa221867a8509b228a76935073a8a28c538a12221d47a83f90a2444a9150951426c856a6a1227684fcb70a939c488ae9b2252619152222ba7688a9622228d87694216230c465153d459c9b88aafa464c3a7623b4e19a14261a5a948850cd5a44891313f2fc5151b1591e4af866aea2b49a8acaa22b28a989058a2a8c8a99292842fc514cd232968468a52a419a52895312214738471225648a92f232574a08a1365910850c52a4508c89b24c82b86295223250d1528e22a8896f1ea4ec46ca714216e429591322364fd2901fc3144c2a4b112e28cb991927610a458c32363d44ca8a08e28a8e9412226c8428a70bf2a43f8f515930c888619b21b2488a11744545451b22651425d831575bc56d670a915f4546c96e28a4554714e0c32c4899160d88d92929a236a49451591444553b0571dc4a4a10a112a6c819d4121446c8e94a186474548b12b2234528ab9132229486225218c4b84ba3649c5295b17e0ae3b8a28fe0d99a0f22942944b99a1da488979320cd514aeaa22768a8379b28faf61321ad32e6c9131da4b8ad0d629c2a8669ea0973649503a92e7386c8de1b250866a4e2a429cc510a28cb5)
(k 9 24 0xa947c5f5572de1e461854a72334c294711319c538b7222152a58548a598225d1913f11151c1e460a9a18c768768b131427ea6a265249485b85b982544938ed4f417ebe8c14bc25c5b86118a5143887d12a2143b8831526682dcbf1bc6c8d38a2a5229a2a8ed0de6189489915236461a828d8514524b111a8d94b25a6f42925b9294e42586f0c53b49d9590c14d493a6e2524b4a09130de162888ed22a28cd395926ab086184ca521f43a93515255c4284c9ce4dc4a85f92e28c668a72d449c8a893a224b42365f8cd146564d39412e6a395129614e49cb78ed4e424e8da8a1dc4e4b7a261da4a52f0c32d4ab8e726ea989a919036a5a0ee1a49d952335372be2728f88ca4e2724884c9b225a364c327e2725046194519a465591750b14b49486f1b225252cc50bf4fcac9910e75ec57951474335471372261228c93928e2dc7a91f3b43351122a0d22351916e2fc9684ba3e2a4a283192a4fc57d271473144b5372c46c8634971753149902e9324184b95e1863b8629da1625386f46c264548f50a254c4fc2a8af4a43e8951b233476848a6e29c7396a2b8a5))))
(br 154
(k 9 33 0x2861561934b45bcc996b2ea5cd4b2c69b8a9a868e83c87f0952ac518bb6041562343e8f525a608a322c474bf13712d49c4689912e2a4578538ab304458a317e5bd452ba28aa88cb9ae2c2ad8b08922f64e811a618bf2049e8d723226454d5712f153564a09192de4f49d0c552449c40a8a12ea1a2a5a96529227cbd96b2e65547a93d1862ac8c8d70812fc54d5b2ba22a3145dade24e9b85da8614e6094b59c4bd3912f0c32ac4bc9d51c4dc409434fc2344897b152454968610ad4bc7a8772720a8a8a5483b9822445151516f4e4bf02a9521526288b15ebe855b5618a938618771021244692f0c150c4dcd92ce644c19631ac15a5955925a3645f8a511a59c978f20c50c312e29c52893514578c11843c9752b26acb50bf0f224c9d0628ba204204b52723b4a309326e5da3e14515cc496713e2745f94d2ae4fc4dd4b25a4f4a99612729d82fc73a8a2446c87912655456c9d15b5ac9691d04e4bf1468f89111f2746c9af2aa4b449a7629c5154308b2ac03d6118354c49d3f04a96a2a447cd91464b423a6e26ea593d2be27c5d91e1ce464c889f2a629cb588aa8651ca495d272294548c129623c9f855ae64ec6b9374142048a860aea2ac8293928e60c9e96e055aa6b99573060a659c3b93930c3591f1762ce478a31ae4649e95b17e88826479222154a28d726e27c4080b68f9324dc3e8d714e2ac4989f1365a89693a07947ca92a650ca593d20a9484087aa52444244359ce3145789b8549024985faca4b44b5152721222a48f02b8309021fc608752fc3695924e24cad0bf12e35c6096a2529e827a2b94118a9b88f1ea2b4d90b516e4dca585b9ce17e4b473a824542d45b98a4e8314930ee3041986f2de54c9c84725215c938bf2ec24447d5125a4e49488f9ae59c6c89d27a49c5b8930b527211cbb2942da608912fa5bca992f15a25c529152721e49488127d13)
(br 164
(br 141
(k 9 25 0x45897334a88910c22da408af937122618a692f2e62149d9292de4451905899a35d6705710a4c8204cd1ac4dc5b92629c2944c85b99a2444a92f10224c619193641fc1e459d151024fcb107f222a88408c214a57885081334bf09511d27224434947252204cd23214a2c4558911062144087f11d2525149d95f54cbf0b10baa08204ab2624bc7a88512a264d913729ca908cace534ba95b2824a459c4e5372de56c94a0a5fca98498a54bc408af853102538b28ada724a4b3a8e6289b93912651c6191916e23a5382ea7a124465110692226685393d1550fa9b9472b64bc6b8bf12f1fcb13041152728c9411861625f8cd0fe2e88c92651c1dca51652b42c5111025451f09d98f14ad696715615f2825b88129c618b3a3e1fc54d7511f3163644089916e3146195f51c35d2f49d3d1b228e6086918a2dc4bd990b12644086293f4744f49899a25e57daf22a2b6b88b393b2625b4a886312215c8c87f44459d2725228ebf862a8231e27eafae62528f82fd471694bc4f5412ba6ac47858a3e09b334ab0128f24c84089f94a6c8668f524d750b715351c9f945276454a091d12f4a459c5b92625e5cd3d16f30d050c513d3049490523e1dc4b94ebd8b089394a24e8e9292221824d86b14e1266284aa322325f8309671263646089518a25e4d927264b5)
(k 9 33 0x13714b5945a95919a1322c453aa622cb7893aee57d374745b8a5af6102bf82c4558b70b5204c798313d5ed1d176b98a89193b40c517ca8a3a5f8a8897a6e248a08938a74745d94d1263b498ace14b49c5ccb38bb28a2444c85716e5049e92917d1da2dcc115e8e93127c474a991e5acb1894ab628a0ab0d9204aa8f52ca938608ab13621440a8a23d1d2ea504c38af2c65a424e97aa25744bc2dcc79570ae23cb195f26e22d1d2ea5ad2d29a2ce7693150c2c4544d5a3a4c44752929a3b452c932825bc579632b65753b17316e28a979294fc5353928e13227e514518429562c43f8812fc9684b54550c282618bb10a4b4a3a4e15294856cc48c1156c1840a5e4ec65493ab228a499752ba5aca094d27225e4eced2a28c8a281a4bf25e5f4488d913f334c52721fc6192d081544205271dd1f11f08e8ad49cab9471366687925e07f23e2b4cd14e314b68ed2ea3d4a690213f49c9f0c52ec47c6c8bb29a3152d11d18a4b4bf1274f45ecb70774e4a506ba9651452ca2aa24e46192928251d050b714152caf9572325acad87aaa658c5787923a2969d830a7e1626088f27a23e948bb17e888b383344caa662cbfa862fc8c8e717357cab9452e22a6564b395f17363c559452a22a65b8af17e8e9632b65bc18a2fcb891d10aa29ad2826ac29d5313e5445b8af4ec4996b15309b2b2544ab18a2fcc19672e25bc9da8e14708b504a8a4e27c2658b2e22fcba91d2769880ce668ab2a227c428b5132938c34442ad3d27241515))
(br 140
(k 0 0 0x0)
(br 169
(br 137
(k 8 30 0x18312915ca910a4e48d8e709908d1dc9d12a1324889692e29416cb12be5f88b15727ca189c93125e18c2d8e711b5bc22d2930418355c9c87d0c622cd58e723a1dc8d96e17825c2f16e4d89892f59c25c5b8d71fc29639c570fe6acd783ba8a26c5691b0b657c178a51021bd2701fcc10de8d9b213a52c414584f50972c46095b4a45d482a222444bc4a52725a252188408ba20a8a8f20de0f2af99b17e0d82052d2942dd6512924e8d87a95213a0a50c48136415c8d92f4e4cd09708139c4f96a27e25cac89f286234d587f2de4e4948d92ce49c8f0432b628c459270ae1fcc512904a96e50c468a91ce5d46b8911b220a6095518a2b8a528225a4789d16a9b82447710a254468691524e42384925217c2b89b9821522c4ed1422524f96711e314bb)
(k 9 35 0x19a50ca895f11a594ba899455732ce29c5a873a8231450d2f1522ec6c94b15d3049f94d05cc65cd949c9f85739a55c7a95f262a1a3a09b2dc51ccd2ce52cc28772da4bcd70bb4ec0f28a94b11e29c5d8d90cd35c55d1d1822a49f9a311527ecb84aa8623a9d94d5842ce9897e5fc2bea8ab61ae296454668a1a3a4eca08c528a2225386097635d270ab2a449d3f17eaa87a893aae4ecad9474a4554d697512a1dca89851ae4bd39081252624584a18d24bc5cc991612224bc479b22ea538a31732ec4749798a222a58889ae0cd49c52a7225e9d95b17e5fd2d13923a9e89389f89899135a25ca897701c8feb089fa3a5349eae64b4264aa92d27aa391565cba89493f2c26fc6295123a4ecb99310ee57d7f15123a5dd6f0bf4bc272a3ace22a15616e5fada13c2dd8f1524e4a69312a20974e4a6abe0fe294910970fe4e4a697d2626dcb99ae2daa084a4bf5144e5af129282c3854afe5bc2142646b9369f825c7f5dc14cc52ce052a5e6b97330e1325b89d2f6314bf9771dc25c8f56c2dc558d729d1b12d011c572aa3b9ab1362ea3f8ab0cd2145a93b11e2ed272c64fd37))
(br 141
(k 9 23 0xafac29eb0244c15d271022f6a39712d62a28f89ca6e3159915f1a40bbabe204c88af17e5ecb4a0acca8a18128aad91f4a447c27a8891f13c5f8f51054a44a54526e2844e96227a44c6688989e66d2f11f4ec0e4575114c4a6826e4993d1822fc6b96f1375549389bb2e16e4dc898dfb36514d18bf1ae5bc938ae26eb5b324a4a6a3a2b60eebd8b2889936275370c547ca385307728e9384e8a935c18a6c89d0da4e49904999a5a89b8ad96e51cbf1470b7334ad0ad2f65aca38af27647c628532b62fc9c89da3aa886b91326214c418ad0ea264578b528497a822822944e5472be3b444cb72e24f4989050c8ae68e8b496523a3149e94d2ba4c4bb8af23e5052909eab655482ace0d628e8fa4e0932e22145089d2625491f0a2a5e4c882a520da56d4111d204284b10ab2822dc8f93d3640ae5f8b731456c8fae6bd8b993117e414a396f0d758497a76b68b584994d13a4bc8e88106218ab28ee57c478af0629265ac8f8950ba26c6713d2d420d470772fc31e5f9391626b8668389b216c478b531e2844288123e3043389b2ac22c418c111c2341dc5356728e628d73b40fc498c529491)
(k 9 29 0x4dc2820eeb39522fcc111628452a521e46c8950a5141252548673344a59708f1565a85497617523aa2aa228254494a6e24d694dccd32e1e43352913206f294bf31e2caa384c9da17e4a89493739c59c4cade2c4c50a08bf2b63522fd2916a274c5162ac8176ac9554dcc78f52a25eca38a3a8a2d652a4e8f83581b8c12b47a95f2724c494a8626ea5823a9492715a5cc498951623345047396d5151f0d7244aa9312be52c969574ec50d2f1372e62b4498f517e4c4b7a0a17e252b5a7a28649c9b93658425e364c49431361e43799a058a62ab97e294bb86ba7a2d43386ca4e24e584c11274b4b285291e4e441493a6e25a2749ba9a25e628768c529a49c989891620fc529392ee50cc7a3e1aeb78628cd0ae27c2fcd72ce17e3b8c1475130a2a824b4a889f14a2349e94323a5dc769892d6564a68a1b5625ab096532e4e4a393b2de2ac9496e091584a385596e5349698327a55c9c8c117e2bead93123e47511)))))))
(br 149
(br 84
(k 9 29 0x25e9f946204739462644086330214e948ad1ce18a5789551439cb12662523354b0e715eb084196a28aa986493a14e9b86492e1672661bc4385713552d571060f29795f040843040aa22a8af2522529c82aa82a2a3e1024a46b1754dc0ae8e9370cd4a4b0a7e14f20c52899141234a693b3121069f8b12742ea5345d29e4ecb28b112a5ecc495f26a52c205532729897e16225e629362ce13b1ac428e729254c989292fcb70358a394660473a8a254a589b14e54c2dc812c24dcd912913511f4a4538ed514999390c657ca59611165f4a99371362dcc1020c3b8a75149b94621c325412725844fcb7182275270890812b45a8d90fa29c9f1291da08339c608950e73024dcaf9332761a44c93a5f84e9621ce4d8274bf129314af0b39ce4585f8952dc3052713e096204948f528c5452f0b713b4a422cc912a39c5792f197544650ed1024d44e8b497e2bc4f8b71e418c39d3715e3b5390c523e5a85199723a274538b513e2dcd9464514514cb95b24e648b51621fc272a89572fc0fe51ac2262608ab93a1469489493e0ee32e6487f23a4a44fd451a756c1ac63095192518c119739c5f96e0a899a9c8d926a7a86492928410e56c4f88626a2b93f0432b62fd610c62b64d8b72bd130a094e1623249487b0a75f4a88af13f59c515472fc29d3724e12947c349471021bc971291dc4dc578b1474768a28a6a7261cb78ed10a26cb98a3a922049b9272943b4f50c92846bc9b9471372eac593f10e65c44c4729e11a5f85f8ee23a5bca989d0f256c468b128e3245f93312eb389c9422945796e25229447cb10c63b45089b16e5a85b9b20d922c4689716a11a7a8b10f62946288314226c5751f3351b)
(br 74
(br 141
(k 8 28 0x11f15e54c6c99716a4c42be53d4d2925149e9532626193707f29c17e538af26c26d470d628426420cd90a73b45a8b113a14e21ca109b2bc3185fa26324c509c98a6688e9111da15330ca516a3248993f49c51cc9222464a29af1ac468f514249c3f8a398a0fe8e88727e10e2d8a715e53c3b81acb10b62622853d19a608afaa62fc3344c4358b13245f85f94e29e54daf1492324e44c9ab0f23045388d23a2bc4e98a18a266c5864b022c5831472629e83591d44c9b14d22257ca393314e1e42c4550d225c1ad1311a272628cd15e2fca9ace13765cc30cd294b7)
(br 78
(k 8 20 0x9e96226a3489d83ba3e4b41ad1314204526ca18c52144d4c12c26484f4969926444f9595344f53f056a3e4543d8a715e2844f8b51e425a649da23e10a5f9372c2314a78ed25a27c6094d2964fd891866493517e184518608e75a49389ab022fa4eca692d2de3a8a291f62c16e6498a26a1dd970b744c574969da0ee978348b71e5190c927a45489061a3e54cd90a714f16239c4f8c12b2464449611025b8d916a2bc2ce358b0a3249c2c8a126254cc309aa62464bf17d26a8f85bcb74fd11)
(k 9 33 0x16e3285bc630d91e47388d19a628c5abe4cc5f5391369b9470b726aa294b39c6c8970ce2bc2f8a71351e44197b17e334a39892beb3814e62a3a28ab3a4e11d16273a861b21625a88529a1866094719a2fd1f08b16ecb89ba7e272334a509717529c7d0608d64745289116a0ca668d912e6745f8648fa146629591362bd13064ace19c8fa2a14e1945f89b2ce50c6091554c18c1ce9aa3e44d3114244423218a9691114221c54d2716a2b44b94e26e6183b8c616239cbf0c317e6489b864a5a28448961574444cd0cd29427c44535364136a989f44c2849bade0a71672fc61937286a985098a46445a7247c1322c4618830de49c4d9313046c8cd12e19c3048e88d1b21bc9f1461355d52d17d23249c9b98725a1bc628971123646484f94689818cc30b139c8b0890a7364a55140f24b4b397e264378b513e33445854cbf0d6618c38ce8a88e8c94fc7314523e44c5189f26a30c4ed1916227e23a968b72be51cc4896a6a364769192261e45096a2a6ae8619225f42fd110a115344c5f8c511d4c43144311a24e9f8a1a3e6685a96914b1e46c8c92325756f05298a33430c7316225c5a8a303ca3ab3862a7e3242d5350b51f426c910a736450a6e1623344b85a94e27c888ce0c954c39cb1073aa63986115a2d4488d90793341087b0d620c324a313e0794c4ba89f14265ca196f23e1ac419860f229c4322623a33a2a143115314568a319aba86b08ca6a234b48cd11124e8e9670e71194558714952ca68f20792d4538860794744489929464835a260ce444668691322946c9131f419ac591918a51463cb514a2ea9a8b10ee1f4518ed1b229a8894f15f4546483ea269693f58481)))
(br 95
(k 0 0 0x0)
(br 69
(br 102
(k 8 25 0xa99451b21a4428672523044e8730ae25c4682b49d1295045891d24e564a49390d90fa8a83b87613a8883585e1651ac8924e5bc8894735e1b2a092913a0f23b8d618a4444687d27244ca9a2a65c4a46c8c92722242f12d17f4754311122646c8e9454c49b09b93a3f8a29290d21644494f32e4f96e1151f49b8c532e46c4b92930c3148d9671865284f94214a2b4198c513a5cd1f13f24e21c3f95332e51c6482947747c4e89387f2a29b91122a5186189717c30c27cad2361a48889b1920ae3b92912e30483)
(k 9 44 0x73115122584813025049494723a594a68af28a1349f85b25a588399824d47686f31432894a2229438889028e0f93722a13479252628650e216c3788511211d1b0b124e9e87709494e4686293a28c294d91320b126446c949271533b43297527a0ea6141787f28e3d48da224d4c10c114c11b29c948589121c4c10fa0c49a865474408564792ea4649c95d25a60c9a87d0ee46c43a2a27a468454204398f26291123621c4488d3221943093d13727a39c248890fa4b48526c2c48a91b0ca4a4a288d23a2145703c936578949461021949c94515e4448d89b9461f4d907d18a57c9e93a23a5296e10a1ce948652363b45285b0de2644e8a31b28f85889b17c2948304d95f13262c4dc4e95708e2c45195f0fe5144283b05e14c9495329e6284d91245414d970652949896e5bc2b85f1062bc3144344c0811e43984b1da16cb126e2747a885222364529131362645193d11513a26ce728429cad08708a98a584465453061e49493f24e6448887d06b2ae57ccba2618a3f83594746c44cad1974f44488a84f5472be8d8e70fa49c1ad1132e0d68987f29ec583c89d50c46c3151313228c258870fa2c48899759cb70be284528a3842a524b42b8870ee57811ca325a1f4738a114a46c4e87947c2044e82ba524199213a44c11c469351b22bc4293d2264d8aface4dc9485f13146c888448fa1dc418a114a47c970ad03993a2344c9391acaf85898a194604a30de25c2c4891114f4cb8588f22bc314a114a1463b87391554c5644889713a294568b10be62c5096728e5bd371191461e5291871624dd1b0c12365148330c182948731322443049d0ad44c378810fa284518a512e27a2c44e8a515a464898811461f4b706b27a8a84195e1354f4d906b15c9f))
(k 8 28 0xb523a949314a53f29e14ea989a88e1644c55f0e71c43b8a2a5e16293888a9613d54c2c96f2ea52c650850ea1645aa260a71cd6712928644489159292569821f4159226a992f0f54e43588d2ca52c9682d304a1062cc11ac768399621a45787512e234428b725e28c29c791452243ea3214e488a2a2a053a221bc4692916e6092f0f244c30cad22a1f4518a515e2c49d08315a1061a47929e25ccb8a51420f23b89120420c5a8771221f45703d5131ac2046b2b44b9990ea5646088d122224949972268e8350b24c4224850b754c262408ee1365285691527444c7d07d2c262c26d294442243a9651ea4e44294d11a4a4888b5182418588972264a4a133430c14a3e9430c320c8115a1864e8af14e083474c114b13530d1907322a20c57a62284d9)))))
(br 154
(br 84
(k 9 28 0x2921ce19235d672824bc8e95316a27d331333043c8a313354453c739972a25f4a18d72ae54cb9a9612e39c6b84925e2d46294314655d3928e05398aa89751362ac60a4e4fc1ce1dc7a8d94743c93b27e24c6494f2ba545371374c423c8b001d3f1db0914fd512fc3b84914e22c4dcc516f60c2acd70ab3241ce9cb320aeab818d6f1ae99855982156938b7a5e16f2ae5f9332c62ae4dd2f2862ca9d8ba9b21764a851b06b18e264871324a50d60ee4c82a90e17e7689308108d2eca70bf11e2ec499652b4644a79652f64bd8709310e5353f083076578648bf12e544ab0358ca608615394ed670bf2ea4ec609ae1464ecba8a722c14e5d96a1760ee15c4792f28c768812861ce538c115e6285d96715623c9f93b49d4547c2fc73987145304648c50f222cab9ab26e28d0513311e25c9d89986222c5387b0824fc4d88f92f1b25443043115622c8d09da3e359313561e41ecd592a21ca586093e6549395326e4e81e44cd571ce8c9892ca5ec4f88716a6aca38a30bf4e4a988b27e4dc93a520872ea8e9051192fcb709b296584af94f0c149c7386ba7225c13f23c870c923e938e70649ceb78628872742ec6b09d25c2bc3312722c13c365412ca6b85bc22cd7324d18772722ec35c991361462ed2712e328578d73042ec938e727d4505198a35cb502bc4d8771469faa253ca59392fc4c42bd4329e25c5f9271ce5b828c23cc52de5544591d16a39c4b8b736439c4794d11662456a622746089f0bb3d439cbf54c15e2dc4f89b2ba738bb16a35c4b89317e3d5290a2a825d44e8970ee5bcd29810bb6645695d16e18a2e8328c535c514b51651753645cd1f11d174b094d11a16ea18c4a9e3d53f04996e6085da960c147c738931ec27e4992227e47cbf4dd13)
(br 79
(k 7 24 0x6c8ab2260afaa639c731564a8771ce5249694b0d650ca2a661324188e8ab5bc4453b304244a508e9b2408254c10c144c9d14b27e4ec6b9330fa2d5291331364fc9d846a8a1f4af0732265681acab8870ad14e5244c8f525a52c438539572926244c8f51162dd6f50c53c7714f0ee888a19364ec53d291ae6087d46435c8986ba322bc40a5e2262ed1512723c60c20d3312e56c9d86b23255c978b72e61dcc3)
(br 137
(k 7 20 0x4c98a2343688b27226c6084c8ca1a44b83095e1826c8730a32b44745a8c51025845f96f2a63b4bb05d8330c622c4b8d73645b8bf29415e2b4528d759c738bf23c3043148110e4e8a28a195a54c4543b873274c185ba5a22a279110a59761b4af85daea2646b9b23062fc5d9820a336426cbb0fa1c8608bf1ce49c7b0bb294c905d94a4e491)
(k 9 31 0x14325a12e59c39c3b24ca708e14e2791d16a19d67167234378738c30f62645a86b126318570e70c129c770c925c4d85388d0ca26cb74644744eaae29e55d530c128a554a99051b297a664c459c4bcabaa617e39d450a7a664f4a297b3225acad9492c6b0811a5face1cea296b14f4ed190a7a5e2ac5b93126c4585fb0e29e4bcbd88b2a64ecaba8614f5d48e94325e22c51a5a23a514a195b2ae6248c88b0aa2441268c93a1ce2dc9d98114664afa8a85a84798a304305112aa55c968a54e44742328ea8a54d4b09793622a514bf27218a539552964b49d88b182a39730d912f454609ae08d0f62dc568ab14ea78a5106264488136a795754cbe8d90d64ec978e73143248a9ae4e435cb50d747422c7385520a2946493b15a2749c92d2eaa28398c93046247395f2663b45198693856ca78a3296564a193120aa99672de2a69784ca8a9f8a9862a4e29c2dc2dc569323b9670a722c2b49327e35c2046914a16a4889d1633646495d20a9b8618ba8a30ab49cc897b2cabe852b4e22aac856aae2bc3b8a704794e628628c92de5d873a7e146324539651869b8628d94bc3146c83996530d2d17d35c13a648bb14e1ec5288a9021029685290e264468ab2fc1b218662ade9c84e89b97d292464228af27226496986132474ac8d726e4fcab05b3b44996a1861bc418d72722bc4c93310e23424e9b94e608cc86c8b506317661b462740748e9821b24786194a1866484c8813063d8479753022ec528c1594a18e70bc8d1ac60ea5e18a15730cd38399ce32a8e96511a4dd6705764c4cc630634bc2bd7b0613026093f5bc2ca5684096a24c4c89d14e358628329822745184e9924e4528a22ce5d49c94949c2e64c9154ec0c25a8e722a30464d1d2864e4978a511ac888a94313a204528d91ce4bc9995b2764e5595151f))))
(br 138
(k 0 0 0x0)
(br 159
(br 69
(k 8 29 0xad09ba621ac5249b83ba620ee498870768d9271554dd132ea58cbd94d2924e45312753c44d4313132444d4506b4ecb711e20c0ec358a991e4f82dd4511e968568d731e4745293910e5ad1f1271920fc7683305735c438b131424c938a0a36b08548c926e46c6b93651c2364dc2f95f11e514d711f44cac9051ce51c9eade18a324738b12b255c4993720a2dc8d93d4a435c584c916e24c2f8ad2ac44cb7a222622ce8d8931ce236504829ae1452a51d1465845885f13651cac88da764f49688f252444af)
(br 148
(k 6 22 0x2b62accd47c18a8f8c94ec608bb14d28a5f8a096e162152668bb49c5a53317f4143045f8af26c5a52f28639c9b92d2b24f4a585589b0ee28c578b7126182998bb18a2929d91b17f2fc9b91f47435d11)
(br 79
(k 7 26 0x8e9ae25e608af0862dc5d94b12656c4e9610830d6a99831262a4318a30d65ccd72624744d8bb06b866182419591122ed4507316c2dc471311bc54d4b0668448de5b86d23a2ec5a86b9520d751531132564810889aeb793944c444d909399a10e4186f0ea2842d8d929624ea996f23c4753b00ccd757cbf94f131204d19513761ac468e710659c4e96f02bd5f50c2d8a29061dc9897f1ce8ea660ad334978670998a90de19ccd26cab)
(k 9 32 0x624628a13225554d01dc498ca2254516a2844e8c50b3aae264589392ea3b4bf312192624ab0baaa29b8b7ad610693a822dab189b91a0fc5a85b0d2314214990ee2dc6c8559262844d8ed0bf4143352708f16e5882495ea089bace54c9782fca52825748285798a2845b84688f1ac47cb10b724c20ced4e51b1812da2d4af92716e51c46d9909323eaa8f50baa7253d051da236648b3ab628246c2728dada6045bade514b0963296a488d8b1062a8a57cba93713749d4114528e65ca78b72be654b8ace624a592f0b73d482a6211b4e4829af2ae6644692725e24ca28a29925c42ad3711f3b4b09533041265ad410d62d6a48a12f658c102a0aea5d9430829674bc5b95f2f2594479ab0d665cad96f2c24dc1ac414b746c508628aa96d4bc8d95b27224e9ba8226e5886b96715f2dc5188f24c2aea2864a9a21ccc9672ee624508649871ae60c6cd3724c5296f2368f8c893717b2be5b4829890b2a085da5e0ee2dc669372aa2b623c571aea98a289b23e544a9a3616e5889b99965c0ae4dcc49756a44395509d5448f8b72fc24d5d4c417b5049385fa5ea28829765bcb08a0aa6284544c53b513021d1f1ce51cbf835ace4c4bf15e11ead8a320a0d717e2b4b5961504b395b16ea294f2964bcaf9272ae54d3b06b95115a4c45d8c917ea08f512a2945050513757c50547151534504ed089694cb94f25e50d330a28e747c6b8669622bc2ec7728614d47cab9492c652cb583334e334af97e1769384998224ea984996e26665c595b3077514938bb1575ac6cd1f12723e76893a9224e57cc494b2865ac5f8d729259c4d8493046cd4d4dc23c4992703ba3e3647688510e264a328628a5795313615e24d333142049b8ab2ca47cb5a6216728a8fa761b20ee628c117e554988934bc2dcb293128a504a697525e6ccbb9bf2be63cb79832fe10a558c506b96e6c8988f520c35caf2261ae266b59360ee2bc9346d1d))))
(k 9 29 0x25228618a4bc66aa222c948af16115660a3a574b596315d4cc3d4a2a9e0c922d410c51923d4a2aea25ead94d27211e14ea58cd2de24cad94f0c94cd3b0a28c11265bcaaace504ae8b529a4a45dd4b2a253cba9392c65ac99a6e26e988768b691d52cae8afa8a23cbd94d2724c4bf28e26e2320c15fca1a76a288e95626630659d6f26e47440a9a1da0ed4e54d5745155711d5446489da4e31629a9ba8e2ea49d411631766b4518bf15e94a3e16125e23d27079204d5862a822c2a185bb021aea88bf12e4a4315311273d42c253a762ce334a58ad25e6c96354c28a998d914654ca58a716e3246697f2e62c6a788b28e4c49ba0a10e4388b2c4568c523e23c29c9915e2caa38479021ae4d89b91f2e2514939475d44186ba823643782dcd729494857caf4bc29e5ccad877314ba89b3062949492f1b21bc5b92625c26c5895623e35ccc9473064a4978b9aaa162a099210e2c49393328e4a41752f2ea5046c91227259c2d8c0a6e474a0933252294648a090663c9787f0ee21c4b95b1471bc5688916e8286b862ace5a89d8b50d6194298c515a1b26489116221c1a4ab0c923c2dcf51421ae3b85ba0a26e3d8b989b24c35c529061ae8f99a0fe1ec4a8331026dcd192f1360fc1fd8f11e25c51ca08270ca648a38c90b6a983257b1bc1ac4704c90618451c7b15c5ac408c911e9b80f69c962324185191364148e92911212c4194121c54c4d88f0af21c4188e9ae08720c4b26e5284b8872dc5ec4a49c96751c1fc692be4bc9b8b72ac25e558a0a8e4288289b83487b20ca50fe1ac8c93116e132a089ba3a1321b42984394a53c5d1415ac772fd1b))))))))),
(br 141
(br 134
(br 108
(br 115
(k 8 33 0x20e20e615430ab58441c8b12249c9b89916e5e821cbd5ccb19132869c9352c21dc368812c621445845a4a27ec093715f44c0c241a4207f2ac53aa628e5b8a38f62423589c8e65f814cab1324783085f8a9544c09610c61dc9b1510a94849389b0c619c87913254244439632a62544c8e211e106a186305e9061bd2105f89151c4593711e5586d1362a2484a392a2642fd530ea2dcaf0a705e97e41c8e87d242a184495e4dc898630ea1b43b89510a5344789b5c417e48893a8e58c3890f2744844e9261632fcb8a323026549093708262c668931375b4b991308d2728e88909b2dc29c498d214e4a84893228e4e85e93958c1a424d612ca1229a989021544a489516e578548b749c4e4488b1a6a8c98a0ab20c8988f24258ca98af4442bc8791324e26c468b72c6554b887d28a2aca101fc8326e5e84793a1b46685593214490817893284544b70ee444c3)
(br 118
(k 7 20 0x22228629c4d4b310724c264b753c3d82baa61fc578a710a5583e838a8a214450911a42cc8398628ab297a28a4685799626c2a2618b30ee2049d05e9069b9270ee534910ab24c6588115313920ca710a0ee9083493a14e8784996608d11c2b8bd0de14e4395b1664dc838cb0b2a389292745c4e4b73044845589394505a2ccc10c143c5b94215129c57885156548548ab24249c5393f16e4e519)
(br 97
(k 8 27 0x1012724cc3486f0e61ec418910b25f850c832b654cab0c624c71871a2e14c3e84e92a284214508e30a620c4889517a3b85b9820234dc3791712626e3b89d2222fc7191e32c1422344c98283841d3310754ca19452aa20e378b7a7e4dc91888a2e15f2fc9ba6a22e59d1d10e0ee4743a91715c14c4188f24c534a19af2464d48895f38c5dd010771825b95e10645c558cb11757c718bf24261caa91d14d22e524909192be2fd370a4a6e20cb193327e75cca8951c65fc5f9115ac1425ba0243c4dd432a65981564793719641c3b8219422348bb2e48c2cc830f621c20c4c88f1fc5544197a2fc50d830cd2721ecc196e2aa4288093f27527)
(br 101
(k 0 0 0x0)
(br 94
(k 9 29 0x21e4749c8c110e0469064d4389265ccaf1472445cc6f0a74dc3b89916145c359130e60ae47424d4730e5dc9b87d0e629c378a7aa2214239660a711641d470ee2c28b8f62a638cbf0a89661269b9350961a44687b17e2647f08b50c938d089324e204b593730213f2a243c3f87b342a38692aa5386b0ee45c8995227e2cc9387f2425445f8a735c50ca888315e38c50c9994951c20d611435dcb985f8ee2fe939630bf4dc29c3d8ce2a6a791709117138c29d1d2e645ca992614e888a1a1e26a49c9b93f1066ba460832ee234e31661bc8895e3044288b0e32a410e57b2e1fc2ba8e54c24d0730e43c8993724e28e6b96b0f62246309985351c9f8a3a4611d29d5314349450cb690e28e604b396b4dc624711470fe1cc539662ce3189b88d0861cc5d52514e214a493935c51411adea8e56c3d860b124dd350d73128b8104598915452708313350ca92ac2640ae4487d322102498870a89824ca3a0ce1128eaca13219c4085510a4688e8bf2ac494908c110410a8e8452aa12cc49390a2a487189c8ee44c878f62721545148558424c4c95e14e5b51104caa25148888722e56c429212925c4a788baca2a24dd230f608b224ab0ab51c48caf35c0e30e65384b2e663cc0aa2154b68b6a221043e87110a102a48b217e48c8985910f204388e32a4b7)
(br 84
(k 7 29 0x4cc80889ad621ca182ca46042aa8809c617e1c8668a25dc3885b1565b86912324457811aaa9332dc3e89515e14c838a727ea388f1362be3189394726618cadaa620c33456ca7a8e2dc49d372be16e1788321e1dc538512cc16e1668097e43c718830c262c5452306b21c348630f62bc389320772cc930ab45c508c5)
(k 9 28 0x2042729ca192111e1b42045992215c9a87b0b313c308890aa09b23aa385d13215c2cc50d4749c3689993f48459c9398128a9c8a897b33650c3d9892a6a785b56b4dc1ec48a6a608484c12a217e4ea460c149c275350ea4dcc483faee2c8a39ae08e22259859a4e264cd0b58a2aaaa38d727e3344293722c2a61ed470b349c3392313235c7114d2464e4244c146422c2984c8da09e4182f9431321cc4887f26623c22d112d61229b92312615cc109ba8e6b8752342cea18473061ecbb8a38de5848c88b11e334339531ae48c6304d8830c62443aa8e19c2b89d1ae23caf05357328e264b0a6a23444a2e1352464dcd727229c578ab126164b884493a51c878938bf29257ca38930b28086ba3a1ec4744698a048d27202c197124a202539335947188728e14e4986b9361325589a93321e51c718bf1ec51449d512463349287b3025c51d1452348105594e0855944051d0f2314990795c4499662725246d0a38f622c35caf10a0fa1dc8d15138c5589b1663884da421362cc24653c9b9ae57c8b9472224c8ab0a711a05d514109392be4c85995624c4cc4b08d224a387b40408b40545232494599350f2ca82b91d20450d0f09923a4dc2641ed27404879355b42e25b4b29334746d0791ae0da194a28a72244085a1322464dca69252864e44e46d474888511020b44cc651356543d0399272220dc4094e12cb687918a35c319130e21b429c2d0822c880821d232ee5a425a8a51c929950da45c2c90f2741732263ba3a43ca388d11323a18c539ae03d26c350852cc258af15623a3689fa224e455304b70b70c11ec41947122334335530ea19a4c88b0b72349194226613a9a92723223495)))))))
(br 128
(k 9 26 0x31c598bf08b0cd272598a3a6e18c398a70cbae649843b462e6a4831d372e65b44dcb358c524b9a4224e31c15d732425dd8315b16d2fca7a661365ecaf16550cab05592715e529ae0b3444b29892da484939830a535cc094315e57ced0bf090a928e8a4a8223a57ccd0851263356528635c23a594ad8a724cc11331496546b8c151c4cd830a95dc5948d149242c78a4b0209911a49a7217e2a24e44c98233440965444444a18548b9a3a4dcc497919a5743c9810f644ca89824e527145272154a48a2a822943e9422ee50ca095f2bcb70992924dc669390d2244548498af1521dca514249cc098a1da14e9c927244348872f25342a9692da888bf2824cc6687712e17e6b893a3a43caf850a425242d24e4ab0b34cc304930bf48476a8e17324cc554c28e335391522fc4e454a4249c878af1826583684c8390d24b8b715f31c438524bf87f57cad9951269b8449495c45b47730612e1dd5315f1c620ca797129a16e999832eea189ba822be484cb0c1474196ada4e14232c6294919a50ca0aca2ee24e2fd3928232c598cd444c3)
(br 116
(k 7 28 0xa10af1066397b1121c48898f27e18d4724e5e87f11e44ca18428c32cc1265e93221c14e4e4a8a8e30cd197322650d5308735c4d8545472fc3a89d09d0b698e50c51d4923247533272604b9860851cc724c9b849a324756b09d4445783048d2a219cbd0a92c65dc3aa6a17e0fe4cca748c6b8c32ac166618a92f21d44e82aca72fc888d710e5283b9730ea2744396117e4648789b0c649ccb0930a92f42f4c12ba30d17)
(br 136
(k 8 26 0x16e2855f15630c4e51710a31c830d61e4af88b19662c7388718306094e2dd331965fcca94124cb095b26a5dc9384d85e94124e2dd4f17e59a8e1661414e4c496923268cb08c362cc097322653d3f17f126918599172b631c898cb58c305550991491472653311239c6184898262453d1913555445ca3a8224e9f8999424e8a789a8cd13aa386689ca9e51d330c32dc919c627203954429c599325b4c72821665e817aa89223886191922651c550c3224368810af1e4428b719612253412215cab336624469774e4af88722e2da6189fa462dcc10bd2ce1ce619231c6504368850f22244092716e44c658ce2722664c8cb1d4509da11248c738cd2f22722844e4912c2524bbabe272bd8a3a7e2a2719890752dc38cbcaaa0d2c096d4842642f4538b351c8c86b0fe2245f8af0ed232918a396e45cd7)
(br 78
(k 5 19 0x28e45c9187711930c464911192fc2a459099524578cb0ed19c3a8c516339c5b8609ae38c5290f)
(br 113
(k 6 35 0x14714248c8712619c6a8692b65b4c48952f44787f12e246244a71362cc658aa91a28ea68590672dc2ce2dca93b4634c31395c428e9c8ea27230c6aa1e4648ea4227e4c891abe33452917)
(k 9 33 0x26e57ca1ac618e439230e71c424ccb11a4ccb58811662fc3b4ab2a42a4b70ce1d46189c9aa35cb8832d530a551c919b50d22cc474474aa88d136334bc88e94a2cc5faa60a72f452824ca49ce494ad8bf17724a529333143154f166a38624c548ca90a992639d8d0c70194e729c3788d0c223a5e86928621c255792e654818a498e72aa5495e1ce654a90421142885d0c61244398a1a42686f0ce2349b15b1dc6b8a39666a82f4a9272558628e71d415299823aa8952538af13635c3a96e0a0ab66290f16e619190628e726e2ac639472464642c8b72a4ed4842664992119a2fc16e548cd1aa31c5594e30c15e498a72da2fc599610ce45c668c316e2044dd0f0e716ea388d1ae6298d09a1d44cc991b42a44cc7688117e35c488c319a634268610ea4645ea42428a882661297a6244d8af0738af1432dc9194e548c3091186186ad9a112a2044e4bf2666289c9613b4315191ae9089922428429c3b4e7232284b49512a4a49632aa4746ba8a12326e54aca18f16d132544af0bd5ac2ad810bd57c3b8a8aa64985790e48c61961069057a8a0c510e51c51d172bc6394d0ee489270ab1658f2aa1061662f4499222a6a2845caf5c4b1ae66542a448ada0aa25846941122574c69550f2204259712f2c082645e88d34a1e4258a94e4b6aa248c244853b420e31c8b88724cb094715e24a76927246508498c52dc3142a69c98f1022143c92315215ea39da122508a3a8a2dc6696d2aa9083d91726a50c618a124651c5fa1e10611720ced09330c35887083314919962860892a257c4696e50c5fa66214439830c554c2bd470a932c9185bb1230c55a3a17d26a5c4b69550c0a722cca1a8a23a9096114720c938878aa5e8a998a5e4a88a9996142488992465384ccab26e3347696d1865e4a28b759448c5e96522e6b8af8c516e29c6b8cb464c1)))))))
(br 99
(br 128
(br 101
(k 7 36 0x4c81e45ec978aa61c9e97d54ca39671395cca91365286b0ce22c8c87f0ea1f46342a8cd12e284b3106499270a121c33481054abe1523799b06611c8394f27a49c418c61b42cc852ee0972a4a493d16620c5093a454748c10a529c21cbf0a52b429d5d)
(br 122
(k 9 27 0x348528691260d22c9221241a5792e24841e87d0b22448e83b0de0843089d29424c450455740faaaa8a1ac479521369f8528548d7244ae9450aa64436965092304428cd15a2743490e0a92ac1d453aa64dc228932e2534b695f28e4fca2921284152558909263343349d27e9485496b2ce152529020fe8c82cc438ab0c612a498770ab29418c652a46689d05510e6081524a9c63d8204aa94729a4fca927a22c888c123a2744904b89d0ee24c599528c826e8c9824d854a525b84882cc41d5f29e254479265485494e51c1065489b10a274408c4a6e484949560a9a9e498ab2ca5456d0ab21c2e655a4e0854bd1915a16614a2747d27e21c558ad11624cb289b2dced0ae9021a4a293910e14a26e5589314e26c4e4b30d65541f48711e0de2495216e568b4a3a16e2b56508113a66897a322ba2445109119a2ea9209307b2a44d94a2045392719a4646088715a3c856c558a13045b8970fa1846689d27a294388389c61a483937252524c3)
(br 136
(k 7 19 0x14714f13f14f4e44993354c53d410d227e54d732ac156a890e1c6af89c9332dc4e49e8b598953c9f869192b389c85b9424a4b588314e54d7715f2728c87198616e2545a49d10a2448c94f0b33b459cbb96b2a653c3b98618660871936232274a789b192418718b30fe5f8b3a2a2c6584a486f19a4649f9560e259c8c8b31826ba5e51c319564fcbb9a331665cbf8b9953584af853ace25e6498323221c5b843a2630d27)
(br 164
(k 9 29 0x4bcab1322dc12a2a8b2a3a20c47854966274ae97316d19aa08a724c2dc548f610e47424c9f89d2be2b45f8d74bc5b94a19260cb197f2be2383f8719426182e8c34640aa6489914e284528ab0421261bca395b17e60d2f0539264bccd0c30ec6b8509474fc4bd692e6bd826d7b2ba60cb731e4a4839732b62d6a784759557cbfa8a51ca08910a90b34bd6904b6244dccd11d4542ac97a424cc51c4cc294e30de20c6b8ad132979410a54756d13d1662da55a324289f8c794215cb48a70f69c8ad93729e4cc43859abe166192718718c924c998c3232978ad14e0b32c624c528cd132bd93310ea38d212f0c65488b11e4cc5395f29e16653c538ab24cb385f90715a23ca78a72ce2647f15f21c24cadaa214f2ac59ae61660d2299ae30d530a10b30f64bcb282f0d62a42a49b11e4988331430c30c474b710e63c2d89738c4189ba665cc5153917e35cbf95b16b53c26e5bac61c6c18498c30de5cd5305489b54d0714e46477)
(k 9 28 0x599a707eb989c94e21cb386f054a728391525258cb693d2824cc4791312e05dca126c838bf1ae59c59853a4e2a29986354c9b8b694f0b354d410a915c8c95615f24cb715320e49c9b97710a21c319291dc5c41d53926653c9b8af9c64f4a692130c49c21c37951266314b38ad29e29d531c62dd4712126626c538f647497832493087304a08ba558a124c4587b26c478bf04d0be5982e9392be46435882192328a70a10c25b8348ea31429c7190729e2dc9b9da192204ad11926e1525548c95621c514c916e49c99093093604538f21561bc2ad391f42dc64a3a1562544c92703e956548812324744387b2440c25c426c6d2ba57ca128218c8c8b74542842a41524986523a4d84996615cab2be2b4318750f61e4628b7334152558a390644c3c86b1c61bc288690ab18c5c4750a920454c7495a16e3d8718558ba43816e4d9561f4478a722a498cd05bace2feaf96912957457ce909328e2d28e87554c475890a296e8a851c610fe9384d99a6482549e98f2e22b4b730645497a3228a264978493125b44d86912f4f42652708f54c3c9193b48504d96e2ce454ae8cd12216e42ad619a5684b0a61674bce30ae1363144899b11e2b46309b1674bccd9151d21a43a9735c44bc8710625c3d849aa62fc538ee0b3254369291c641ca787d1921922dca130d650a10a90c09130c64887b132514668791529c88727a0669992913a49d5313919aa38558a12148e8b889130c59cb71024bca5)))))
(br 116
(k 9 29 0x1426086723a2149a92605ea6a6083faa219c328970e21f44a8b6a122768c95614e4a4a98d70d215c8e92712e214568da10a4c8474418771024991317e2ac4d88f09a9263f85f0fa0f4569522461524986926a28e4187112a35c558424a71fc9789b1ec51c5491d1bc2a51710e03eaa26049c95262850860a666488b8548549964249c8670d24986f11623c4392910a26c598ad1e4474a70bd20c978772be5cc3e91920e4d4349264fc8b8d711e21c5f9130fe26c598ad1ac41c324a28cb4bc3253b0ab51ca495315a0c61a40c6338c12a623c419261dc1f87b11a2f65388711146465936266548538c92122a5230c92224dca489945c9395f18a4e8649512d24248e93926a2144d4aa88d0f244c9313514e2e8511332042ad170f621c4cc990a72b4204a90ee1ac629222e622e8393b12a4cc9b92313d5b4475490a2252348538f61924083f90e0d2325890811924ccb697e07f2ac4695a13b24655a3220e324568851492748893257c938498ad4d42b46b22631515022a55936bd93b2225b4538ad28212a8489a98225e142a988d27e142538bf1821564a848a6a1568884aada2da568792121dc65aa21423244e9132644a55f24e314750af8b098220c3e8850ca63c8388f23214c3f92613d23249aca4742b86112e2645583a95a44424cc92922f4c3)
(br 100
(k 9 42 0x544a910260ca12ee474a989708e16c4298926a174274691321492a47b24e57c49d1914918c2751709d3044393613626618c9d2c613a4197722e1acafa0e135275731391824a43d86b1d491849a7613b0f626c2f85b2a43a82110a1f44e48c9272c24843a8d24744888723c5244998610760c4086b28e21cad08304726c9a8ad18623c3884ccab1074e49792911e57c619272842ad3b0d68a841c9e84e5512be5cc9da664983b08e2b4a50ab44441c57cc497b28e5448a9265e82ac419470fe4e91114a1ac5e8c135c41c319212a248caf9190d20a65485f0d74ec4789d8d612a264b29064bc4389d9862124e84dc83ae6494488b29564bc618bd24c182214a38ad5943d9367689785492f274b3856a2a22d130ab0c195629e999532e62469b9072749289394a2a49d87b0b644c358bd2fc22a1ac24d192c2b292116913f24d4909b63c2d8bd2762121ad11099226948af89d831275730762262f88995a28e9281f4933b4918c30fe5b82f42f4508fe2b4b4a721540aa3fa2a1269a83c8da2a29289ba8a0c26689e9250f68489aa52214908a88bd4445449791d2ca20c4c88b10a0f6af97e14a4e88b93613a899190a52d21f4aa93f0c23349a9452520fc9c9090b60b6908a4a2e27a3895105fa724a43f8812426543484728a1f48b83d94a5e84f52325e2542456512f2043883d93625e8b84a9654ec9309ea5e1a483913284a90498fa4e41a8a92422925684c8b61265e8a89190ea2748a93925424c4aa7a13d4244c919444424a487f25e21cd5929226444a12dce3)
(br 96
(k 9 31 0x198930c30b698651c4d8418e242420cab1332449314149ca11511192ac5909344c6588c83c9194bc3b87f58c30c752aa51c4086196d26e554388a13544d8af8d216d30c4d8ab5e4329414cc84820c9a92649529061a66164aa9470ea4c9132cc24c51cb30f626c6b1371568e82849c8912d2a889babe2aa9388112a2648e9352327385987aa325548492911e1acbf0354a11652cc464cb11e2fc0c51311741c464f51334748311d252908418d61661ce998ab20e51c7a83d1324ec8c92510e26c3d9372a21142e91d12a9c952099a2621c1790928e508cb0919964f4a0850a520f48398b26e21ca92f427a1291422597a4ec5f93710217c4e89511e548ab08e12649494a461563a89126a2461429c87926a2a4af8fe0fe4c81549341c0feaa8770f62744a8a90f21a44095f0d64d891a325381869ca6611c12659a52276a388713617cb70cb10222c2b93327618c5389906d05514e9b8830d5494408870d525e59d130a124429d0908725439c990835844e51911d41c9305395223c7b0832fc1a5350cb1614dd17031a6e9188996e0931524649086322e2dcd523a4d84890927414e9d9651362dc488cb2ccc50c1902144bf9412c2554a39090d6284548aa94e568034922499714f4af9352d251c4f49b2cc538499022b44dd3b10e26e6588509b1e45e84696e16e4e829e29c832125453d0b24ec23ce716e2f4a90b9a7214eb093226e2ac4191713a2b44e4c341c4ec888e7196948044a927632c5b995242584948e70912f4bca4a01c9569c8650aa1563886f0f626c908750921568497911e30c4e8851021e43063484b28e29ca889d17a5488716e7a9da18a29cd7)
(br 84
(br 132
(k 8 29 0x60c9b95b25e2825b8ab1ce2f43f86a98a45ca48a724a282184a6a8e1413b48d0c554d374ed7322e5fca995528e184929491471a46a86a9172a648d830ed29c31447aca17e5e8ab05f39c910512e2bc8308545391564895528232c9d9471ce2dca69254f41325d4a688d544a993d2821b46a8ab2f2c08628e32844e85588b9da354918919c62844c8cb1ce4184fcbd1aa204b88e716e59c71a260f53b4418cb2a6524276719232a615c488831361a46595b45c44ce71aa2f45395a27a48c4993747427aa38738ab0c22ba2c95324627e5f5912e2276284738b727e3883d2829c87aaaa2a6af88123a9489b8ad2aa4a4419830d62fc3b44708329c21c9d9c632c38d2323a1713b4738c546521)
(k 9 33 0xc5149244a897128e57c4392f0962fc91828e1a549245370914ec41c5b1250ae5384996e4a420e4bc9198a29cbd1712142be948bf0fa2544792326e1fc3592f13229ccb09324ab18554a4a6e1264949c97132e264bb92117e4fc938d528e4bc5b8ab2662cd294754714e684cd98f0b6314768853060c44a56b08e5dc5f8690ee21c918cb13257c979061665686253b0ed2444389b91a0c41f89b8ee27697849a92214348cb20e1252f44386911a418c094a264e32ca28e4e44d8bf39c29c9d024497a9e574c49a926a4dc65a4241c538610d553ca993727e56cba81b35211c9a8ad4847188716e2947698129aaa96315b28e39c558cb11e54c3b4b32c660c9990726e19a38c5b9472ce2545992629c335514e4242214930d221c5b8a52e24e54908f1662ac9d0a39671da274a69c12c61c5513526648105ba9e60cb688714f5444a55520e524555330d2252528ab1aa2425448114e274b18315e45256505fc934a49c93716e8e9ea10e39c9a863d5308f474719262dd130c0aba4e53d08509da720854bd672ba11a739713b424c2cd2f2ac44c6593b17e258ad09348c4385696e10616724c3787d1021ece70872dc9d0991da1060da488cd0aa53c9308126aa484dce71ec49d7f24a1269d85d2466283d8b72ca5fca084891a718558e74a41da4988713938c38cb313b1ac39cb715a3152117129c2b459862a721265392935519037aa612609c8cd24c484f50be1bc42a524198b2ce49c9ba8e0fcbb8164d557c24d3b14727424c5748324262cb394926e97841a46272718b28979532765249188f4e4870ab45c2264194713d32cb393739c352aa8872442527196e2b4a1))
(br 80
(k 9 37 0x912cc3f81e43fa7251ca492526e5e88109c926358751363547389095635d5115a15138d7b1515144281f49489b94938d212dc3687a93a24238c6199a29c44c29c91151092624a38b724a4dc48a422745691a136545151291a414f4a44d9373d43493f2ca58cc494d2ba514839411371864ec889652a24bc9191710e39c5b84914f1b53919a5244285e91738c4e8ad22aaf85296d12212f294289891c639c5b96d24c438491064a46b98a2724c85449b22a9e87f2dc2ad9913d14c4dd9709313cb19830961264889e8ee22a568870772645055324622a1dcc316720c26e9e9ce2aa54ca48831221fd6d11523c658b384bd670b258c9f96e898a509b8832924f5391565748b8c32464ec2a9472f417f4f55d2a62a6575392429485b82a639d1311e4fc9330e5dc9097f4a5890bd4944bc32ca9865aaa26c930a551c8b88f11720c21c9931432c47abe1265b43a98b2ea23c9b95f14a2b45e8913d42ea5b8710fe28eb289b18a1364c82dcc34e409e2c8752944889b89096e30c9da8226e898a0a9212230c69106718558499733064f4a9949106a88531c648caf86918a5385592311526c4c87118a44cd74243d527)
(k 9 30 0x8d314b32be4741567a8934649294911e44c18a574b34dc9324625caf86f10e1ec1a48f1022ac3d4ad2942924f43489b2cc524ad13448c5693b1b43b48caca15a5249509d94a4f4bf07d0ab2324994e27638cb696515620cc313511a1c69c85f0e34244a99d24e26c4f55510662c1364f4b33b458d19169292424a717127251ccd09e93a4ec9a9552725fc718a522e49cc306194a478598d614e4f4d7226888598b34bcc78e30de499232ca44c7a8810a54444383d97e5b49a89b20e49c8c8cd15a29c7708f15a444268848ee29c424952661da9c8bf2da49c8391319a3149aa2a137126848af87ab4e3149196d294998cd1091a43b53926a2468c88498641d210c522a4dc3187aa221e4619072262b4d50cd21459c7a87b0c64dc6198b10923c4986b0fa484928c539c1652cc4d5152da15a48839cad3b42cc7d0ad27239ccd11129c5e52914910a6b85398a8c95523a51c4e4e30e729418a8c96e16e17324c5445ba761026a99709d893315152b69b8c31472ac38cad11915a7686aaca1c6898b3961292464a99961193b48e94127e62c61889aaa4ec2b8ab17e1f4a389314a738b3848aaa29ca295b12351ca78a3a5e39c658389192b432d172a626e9f88322635c9d1394a488a124c80914547f19635cb685524a62c3e8930cb12644cc516e8486d1561c4264e30914cc35d4510929c42871a424a4bd)))))))
(br 139
(br 131
(k 9 29 0x15a60851ca92445295f2821393049e95b1da998e322a584192579b21524d44d91613622c26c65823c59304af9370c958c488e32b6549611422aa2be6c91a25cb113530c2a4d50d9152668498a90af3649a88f093324218e30c1584ad9330c91ac2bc950c91621e49a95d19a618618f62744e4670c126c2a4973142c2649450862c4a08c11392ac2389c906272325350d92343255f0a530c7197a09c95532cc12d63547688f2c2282528a101798a4d4af13625c7713926a6b832cb12041c612a999252ba1628a89d27a684ad9711aa54c2c471b122f48e8891b258cc909b5843649994235ca0a9204495e5344c98a2a430d7112a3344087107d2c56d167272a39733425ac4093f2825ecb698916b28e6c98a28e20c9ba6a3546695f0c556ca48a499210624c9b95d2da5244a9451822c46a85d1125e4a909338c2bcad05d0c93149b0af8de149364b3aa6554928a3ab668c398ad1060932f4e31392b6b98e70af26a618504c52be5f49a8ad093324364548e32ba5546f11d26c314974dc534a49412a62b441862b4a655330d923ab699628e324508d53123346195618a6ba4202c952588ada2a1352c4c10a39622f45487510256c4c94131418662aca2844e95f0c318a2a44e9b20bd98648851d6d504af89d102284a51395243146095f1422144e9922663249b16d35ce907a94112a2943b9613063a44b9374d4a4855b1258ca38ed2ca4544cc8a9211621ac438a10a65e8d50ab5ec718d92be3147f)
(br 155
(br 132
(k 8 27 0x6cabe4f4d197315f38c768ab1021562445687512a1cc4497b1b21fcad8c33044b86b28e1633249b1aa2cc5e8d70c31152cc6b8ce9da3d43b45eae62e624ca685ad3d2ccd90c311a355232be2825243b9731aa2a430cf50c3364e32dc38c324a932c30d5b126244a51522bccd96b16e186318adb5627e44849a7652456c570f61863f85ac9d97711ab095f0ea354ad8a4a1e324ae8b72feb9859876a72324478d6186525a31492ba3b4584a4a1e56c5bb262aa4eca48d948ca385e9ae07724c579360b32dc648a5152304504d91da51c4d85b9aeb185285ba8256c4e8b092a51c224971662be364a39233565cc911aa27a769211153242449b09532c324a938cc5)
(br 144
(k 8 25 0xa38c92e60bba72588524b31122f4a915623a314a38b69425f4cb0cd162314b704dabe64a6618ad18505330b328218a9987f1921ec6a85491aa38ab0b12dc6bb2615e1dca49771aa1fc458ab2f66245b8c92c24d4a28629ae9182c4b732a224458c315523424c5e9521866693509315225cc904296e4d8334c50f22b422c9b0794d44b8851526585e85096e3b830ca11622a49138c314999252c2266aa9891475e43b8a2ab6608648c52da28e549392be624ad93f13926ab98e73b45847aabe5c4b58c92f6a39731c64ec295490af2a4618ab16e2be258af97a18a3b89991d4fc5149fab62d64756d0b735c1846b82c91a1dd3509c91223ca28d7504d9)
(k 9 27 0x15a4a8c528e6a4c297f1aa2ac24cb70ab284738af97a9c8224b113326c558a396e3d4991736942655b095282c48a0a4a0bd244ed1231395cc4e54d2aa68c2dd710b3514c995b1862f499a7a2740b715aafa66574a39652b63b42cd0f17a274a90998e32a42a42e6c48ad1122848a962142bd8d718615271a722722924a8a92dc625950930a91ae56d8113917522cb11152544e8b731438cbd1151814748132418638cd491d28251c5088d34a2cc28e608bd23a588772c612257c529da9c95b056abea28c0b122144e5751412748aac211e59c718951664fc7688d27a534aa95b2c21dc454cd152575350648c0a1e51cb1a6a0a522cc50e22823f8c116335c2344988b2dc2c57f0e31864cc4997a0528bd52499a7a334388a098a32cb309321e30cbd8751962dc3151d28a3b8b186488f4d4bf95b2ac524668599223241dce317a196879521c62dc6288d091474389b3182196bd8b2a8a28ab093f2ee504314224a90fe30c234398b10fe2cc8b17a12c30ce305e8c25babe0ee30aa093d53416ea28d6abe15e2dd4915651d634e4d90c31150910eaa393b27e3644e96656c9293d0be1dc2942895b34251c498711520c2272524b32c4608811322f4c515f0549623644e93d14a598775040b1314b311e18a6c8d6155585350b335c1b23baf616223c3b87910a25c10a4997a152608af05886c94a628772cc39862a46624282629862ea5dd350c5454cb057cad52458458971182284568d72f69c9922922ee399652f62244e933272559d21960c52ccae8cb1ce5c5491565343648e8234d95849194d2ba5e4c311d0ee5b8d50b73342ccb18e935c3a85c49e9792ca3145095d5250f15a55416629a8e88e97a51c2148e9961666b8b1a6a6c95515aa08a3a8a26d6d)))
(br 146
(k 8 27 0x6b98a1969193f0e2594469630fe2722c66b9365a4568ab1862dc314a69532ca624b30c524c314a90b18cb166a39815240ed32cc12e6294c48b7166574a4a7a18b4855b0a90a532ce30a995b3126298d10a4f5410a11ae9386493a0ab274314a93a42b6528d724e2b4b289d1863245b99a15b30c56d350a1324c5862b2e48c5b93f08b0c52cd472fe2b6938ad96307748c5e85b9b32cc6153b0e22b6938cbaa62927a9ae1412ccb997f32e644b28891425ec35d3d24e4e47388f0b354c618c92463f8242628cd0f6244a516e43c509911da242648bd2a4314498584ad98a4d4c311e644282628a0a6a598711412746492138cd9)
(br 122
(k 7 21 0x1664d4b89551aa2f46694d0f25146b91d0a92242cd210659673526643baaa354484bd19a534a289d4cc1ae9e935196768849322124843889513626a588d510257c548bd122334e31b223a6c9232dc618b6a422b44188f0d938c65890a6619a4f48e8ad2a46a8b68409b2848618fe3124886597a25e474b491157c21e162659b2174918911362a4c895515a2f53552453527)
(k 9 27 0x1dc619092ba5e4479470c6186122528a915e2f4309411021749198a0b10b1474a92c26249a8670da574398970f22142a4bd186424cb13a15b31419ccb27648c4e883454272b08771335ccc496d11e48c4c8a113a2a47f0b32ac18a8a992166568ad94709b454d70d513914229430d4906b2bc314bd16f244c51823b45886f1566c93f1394cc5545dcc0ae29a88793f44415255a7623a2669c8c515a43cb70b6a5e4249d9b72824fca3b0e11118a9789ca6615a5b897a7e51cd9b16139314c995b28e5b4999112824fc379b332ebf8ada4e1560b1314a695d4e4a08b8a6a26aa486096e18a848749090ba244a909f9226246c8a12b64d4329da1334d49da2218a454548ed222b686c8a92b6534b69352762144e85d2e2284a09110c5424a55cc504889aa598848a2a9222cc90589731ce11c3b8971422cc4795223a51d6d0a948c17b59d2f14a43ca38b3274554ed24e0572c45056d22259c568c924e9d8938b6a1e524b9ab64cc444ae8589d23642c54715a5045a5554d422a748b992309619c4189714230c8a88a9552ce574979929c8e717a274305410bd282304ada121d21165093515e142648b1152534a50c3161294a08c1364c532c06648caf0d620c4a95b0e92744384314223c9387f08314a4d8508e62465686c9092725046496e1362dc5796226a15e418b11362dc6316f2b62e6418adaa651cab09d03b9422bcb691116222c489b21d45ac9c90f1fc272b5b861b32f53511124e5843a95d1622847488d28a528849da2224d8588c613a6a84192732ca99666b8628a92f613c468c1865a926c8c1b8a2b4d787b1aa2f4324508bd15a214bd969272618c08d92b661cd78a4a76352ae96e1b2525950349928a8a48a92ee2a843d115b48e85e8c32da4886c91d5042b664a8a09b3243f88d2925ac6242a57b314b69472b6849c69e921)))))
(br 94
(br 144
(br 122
(k 9 30 0x1fc9c92526e474568c312e1dc658bf15e524b492929ca9939246252658ab1512fc9b8a8a3a2aad0820d296744cd6716726656952152b689b922129284b31ae0aaa52508914440d6498e220ec488e8cb142174618d750c5142cd3318c4a4304a74d41166089a2921491aca911d4cca188ea0e0762fc9103f891524b3065a3a948aa8438f2514ad0b31566b854894b529a8a48b4a860fe9485595135c51d3518212a38999584332545750291542493528a4686b94214329232e6b929545892c40f6948a90ee18c398bf2e650cb71390b7094af628a4687b51cb685ba5e28e879520ce29c508912c444458b1226e555351290af2dd4312907124a53c9f9430a948c88a8e2b45b8952fc29c5ba7612910654996142244b31350ee1fc9c93730ce30a889315254c488bf51ca1a1206b95f584d08a191216e509914244fd83392212dc8a2b524cc5c440aa2266889992b60fe5889bb121c430539139494544790694d44bc558439c654cad96712e2b4498b72a444451ca14a4ed)
(br 131
(k 8 23 0xc9314ca97728251424d6d266244a18bf15a35d532f620c32c418a74d45cc65abe38ca71422a456d350d611c25d9b0e309724caf0c920c20d7b0e31bca184b9ae4dc32cbf043aa63d86aa6628632a244568b0a3a6a4a2b3a6049a8c9126558cd84a9262fc378d73644a4a1a9204599649863292284aa97b0f62fca193f57d471551221269c97d26a14f4a50f10a196608579b20ae4cca50b1122558ad133524c30b10bf12a6c8c3142116474ab055a3a6083f8509524d4629251165385ad335cc0d658922286878a389154ce7)
(k 9 28 0x48c6596215a548a151c3994f27e0ce618c90c31fc5984986285fa8e1a82a43538c624711822469c857d7f4cc19ca7091284152539b20488cebf8691421e4558c32125985386322432a5443543c16643c64afe768654378b70d4d70932b454419c1aca748c544931514fc99816e3dace2bc5449329e5fc9188b38c29cd70970d524c6309d926658489ce3126189628251d5b06c9561b248cbf1521ac4b8769864cc9f89306f16e718a38bf29e5cc3986bab6544998e321e3544093f29c12a6b91d21e244189a70a732ca7939312588ad049a7614e2a52315635c628e75fc25e8789ca8e156648339222e66b94f15a4fca11672debd96e62c508c536e68c3789197e3b424d4715f50c4883787b12657871a6614e738279560e61da2aca3a466b85b85094e1262dc6b0e61bd3f06b167122718c612665b5630859d472de544848692661e4718499120ce2ac7113928412c71a1e23a9f88eb120ceb68ad18215a43c719522124883148b32c3146196f26625c5586b15a318b08e32cc8d1390c5364998999522fe3146caa215a609352763461b23152f43c244e701e933554b08e3474774dc4185587b32e5c4aa9773062c2554b71c65244fd67071aaa524a998657420c9b8d716e55452541153324718c332e2a6ada9e15a35c4894954426a4189139c5dc284c343c2bc2a44595625c54cbf1962cc3644387b29c4984d5812e22cca88b7504324a10a93542445398223466c6c8a1aee29e6a95342432c5396117e7381fca72a624c2a4cb29e1ec5b9371ae126568a997e2cca551d25)))
(br 159
(br 108
(k 9 31 0x1ce538af26e1ac318b304d5371dcaf92720e21c16543093a0e4198612630d3b2264bc570bf32491829c578bf0ee294598ae5b8b8afe2a22de594aa8bbaa2494b709314c9e8af2a624a9d840a0e0d673892906102978c796b30d1d0a516739c439532460b49d8b70c62cc57854c812464f48b51c4f41ad132b610c2394727620ca992f24641c4a8910872fc579ae14329c51c265651514749c86d08a234474850e227a8894110e5b92f0991bc2fc950598aa12c57d4724c0d6428b31642dc3c9920d60d65b86492629ca38499665788e96226e4cc2984b1621648385b94e608408a88b74743185ba8251ca910722650c438d71662fc830c512a264a48a91621f45b86326e10683953286738498a5222254438590fa23a6292711a2c43c88530c6509911626e22c2d8632d63142652313735ca79492864f4b708914c48cb12a64eca38a520e14a5984c91a1664a8e711d30c4904996e5844287111a61c3149108e4a4294830b314a24c6f12a2c49a85babe20e2dd472860de20ca397e2a45242453927a0d65f94f03b98a6188328691849a7623a246498af2be978498a3a0e59c5f95f26e4e445847286538264b7324e305046726e5b8870a625444892892aaa0e2272aaa7a458458408692cc23ace0e22465b9351624e499a8610e35cc90931231165f8812922549108e94e60853a4e2bc2244594126659ca9494a19350825b44386128a2543690925244459c550b224c538a508d21435c4710210a9394105530408e389662865494920c3064194326610ca48a916e24c9b8c624a1c49b94916e2a46f0d715e2049b9250de11a4285296d55420cc10c64cc2351d28e52420ca93a4ab)
(k 9 30 0x1132446292924e524a190726e2b42c4a711d3a4738578912662b49b986292324bf041cc91122b429a722fc4689326e2cc999492ac2bcb728a0a73a4850c5122324999491622dca288d2844a54112328618a123474b114e08cbf1232bca08ed2aa246a39330559da3065386b2465ccb392f2aa2464a4c529e418a185918c4e48e8a50ee48c579261162a25f992126504ad26e1928988e96e20e489522ce51c9495d4e4a99354f4b69452be27aa7853a821ae568539730d683955094a72a188ea6e0554f4ae95b29e3d4af969132654aa96d28a4dca0aa226e4753315f44c4d4469231232a4e913923a2b4c303d11d16499883a8e3d4a78ad22635cb105b9ae28a08e59c5ba4e2c4a72824dc899951353d56116925253c89a2228612a9c8990aa1c4910933242a42ad390a12b4a785094e59ca189aac20b2a889c883624598990994a420cc92261665b9113b4c10a50bea7a53853a8e24c252a196735254c509412a408d4f4a71542dc5096657c59c5094316ea48609321614f4af88128256c2a8c11067689ea6e142264a08509861444994723a2ccc50ed26e4f41848d0af35c599412b42ac9292f0de54c4999218a54429d473a44dc9285b0a611c3b8830de2fc51456a5e8984f4929232a62649d98a26e498472fe324b88ad1523d4378ab22635c739472440de598e72be2a45b8c90ed44c264d71d212644c890ed2aca38578c32346342425e14e5b89c94219c8ea522fc379610792c4a08b3186244e3))
(br 154
(k 9 33 0xaa1ea6742a424c588e2704b48251322e2648293029c92527a94818a308ad5444e47112a1e8568da2524089c9496a41c4498c50da2349eb425b41524f4588a3a1e948f520e5cc6b8b32ce4dca19c157427aa48a218a44c44d811da1049e92216216616644c9c9624891544415360488992064b0a264d4a72a8841102302a493714e2ccb6943162ba835d4319252545022a8392244c5b8ad1c6515391130e21dca998121e4947a93d4a49783d52913943c9eaa2122ae9116450728620e418a88925244c9a50aa1843696312630c398f516e1dc5991326e4f4295291c629c50c88a2a252324cb12522a918ad28ab0818444c1e4c520ca386726ea88991922c46b8ad082292a28588da1a4b6929102584889d22264dc599430da35c8a94728a1d29ca822aa16228aa89d26240ab59caaa6650c928694e420e9c92222688829c834f42c50f1921562cc3b8a915a5145b89c94e0e2458579321062b56127a44c649373b4132ae945302948a18b734220c6492325241c9e9ae6086b86b8604d71842354108d18c29dab24e9b86b9372cc58d0f1231ce4bcb49112824a4c195b26649ca295316e29c7715114743cb09c626e648a89060e35ec164d710617b5246054121e544629432441cc5992614765438969149604b890f18a50c64891254504245112525b4749690c42ce49c9b943244a89692522dc5384aa92694748ba25e5447494348c504749520aa52a7a2c29c8af8438438c52fcc395f4bc3245ba6e2a2878579ce1cea18979d215e41a261662dc538ab06d4f454ca39272822829baf648c94836ac21321b54913750c16e8989107a1e4a19491cc2c2978d5a4e57ca48e94e4b4aaa0da2ea2950f1750a55854718150424648a6e16151c918b32a630cb48771ce43c538b709460848a4e06a2a5a50a094a2445f8792c21b43d494d9)
(br 174
(br 132
(k 9 30 0x4e4459429e94524a214548c32464ec33a522cc29c931af144a08979021123584f50f0d74bc832ce4dcaf9431d228211621450ca09524f48882046d28422c548aa2ce7483d87621e14d530ab16e5983f8cb91a214d729c31a8e324488b08b59514dc54d97302624738448c614e4c848abe5fcb889795f32435d1313d20c53d294541962a83d8da51c1a4d70d72dc5f83d94e2524c83d1232a4284224208c92dc1e88b1aa4a4a09250a12a453aa22cc324af08712e54c3b84195e51c294532861ac51c6312535c294990c328415cb313724c24cd515344c9104c8a27498a143494b896b0ee58c249811964ec9794126e28e9e88d0c6324489133042cc2649ea860fe408930b31ac3287719657c538102a18fe3d48907f44c24c4c95112a4e42644b8a521e50c59951124b70ab1664bc9d9291961dc5384496e60826e3fa1e2cc6b94707f5449d8c11060ab1fd4328443ca394f0ca0211b45cc492fe21c4990f4f49c8993140c63046296659c3588522244c2cc812be32c5b8a71ae2a81fd3d1562dcc91390f550c898c92a4ed)
(k 9 33 0x5f89294a9e98a20e258a3afe9c87324e272b497108b2ce71922104409453020e224a48c8397e4ec97893a261024ba5232c104e71071125584e4a91446185f8e32865b8878e324e3d44193720e50c9295312e2ac7694109a35c618c5284102949412142a21fcc9282264508f52262dc324579c62729b88395630c9304ecc52466249128649c4986d1c61f4658ab051cc527649d39494ca98116e4a4a2ac22cc0e29e8ab3320441484132258450881292224af94122627a57876ad2292b688d04e5852462fcbf9712bea8991112524b696928e998999921b45b92944426424464a228a824a5489d92517e32ca28852a2878992c24cc8a9412722cc338d74a47a94326e5384e46b8ab1863f93b0e212257c8d18a152878e314e39ca38599ea1ea9394326e5885290f10f29c4086f26650444c830c620e5789c956214338d719230c949113a41422bd3301fc1ca727695612420ca708314e748539430e234824ce95b427213b4e4ab3b44e547302584a88b310225474a4e0891da2cc1e86511644d391862bc4193214359ca88912c42a25991324e8885991a2664f4b707f0992dc379ae20e32cc913913929ca18c93529283189319220eb68af16635ca88b724a2c489a520ae10624aa390729cb18839564dc24cc914122c898948a728244c9b95e09320ce91452c41dcb72a4c1))
(br 164
(br 136
(k 5 16 0x6f4912663244c8a134a1b45b8a72d25049d9291d21aa84915)
(br 84
(k 8 28 0x38d672c61dca986ca861e4528a9a524395b0e353c3a50726e2a23784192e2b438c911924bc23a5396712e0a648c8720e1921393246b07b3644cce90875ac4cc6f51c0ee438ae08751c830e92460835ad3d2a61bd2f0812525297e1c63a49490715a2c4630510d92c420d2920e1c648877129204528c924c4e41b21e8c92045696e0f64e4628e32ea2b4489371aa4bc649420de2ce3a4aa8c51752aa28840ad238c3a4b124ccb0830c6244e71231472863c83c90614e49850a7a224b592f2b62945449197e286738630c532c2fc529228489295b2be53c4993b26e1b2978971962dc5689ea120d95b5331624a54112517e2c49e9070833a4848419924bc2fd3714224cab)
(k 9 27 0xaf2be61ca28732a22c44092326e15e719b22ac6b81bc8932420e6492e32c2950915a03e598618589562cc6589715a74874830c599b2af8f525e0c957d37145654ba8748ab5a41262cd8132a58cb492f2eaa393324a102718948c316628aa193345438c598b11ea4cc929221453649191d266b686c874a5263cba8e324a5a49992f5042b44dca71ea2cc9296925e8486c86ca0e4bc99aa61dc9e8488e39022ca9b983137184af8c79865ac51c53a4632c4249911d32415a8aa8a26e71884a5e3d43246c8914f421cd70a73a43a53307d2da3d44894523a454b10d916294aa23f8a185449938c3243508914e18c4b88e1264547d1455545cc4554324a4ec978af35c35d4116628635c35c1848117b504219511c624ab486ba7a5398f0c626e27a4996614112c504e32a24c87195e28229ca88990fa0c24084b2d223a504e3294d90d928243c9e88b1ae2bc5689513729c5051510f58c2c29b8d72c69198f3063d4ad92507339c9d8ee28228aa8a660856048a87d2a22644b8f5112515292dc27a2dca1a12244a08c90918b326650ca097f1fca9a2a41c718b12525086491513d24a6c99112a1b2494348a226e28e5b828e52a6e24c658ad94ea884c9161d2348254614f429449a4a8486d0a508b2654103c899364b3045aea4549790f23a32481063186294738b72ea2cc97106598c32121dc4b8690762fc4383489650c4dcc91ae2543988124614f494a39372a647421c71a824f4a50c31244dcd50b30a530c6b8c92641dce724427630c9189325e848978ee0974247f1aa20430c49065a122a85396e192489411c65088aa522c4c5)))
(k 9 27 0x10f17e4a4d599731e32421ccb15a53cc19470de2bcad8378a70d753cab12e17e618539660c543c43ca895251c428af192192658314d935c1b4a10e90d73656126639c304ad10f24428e24c558af604598d719621e8e851d1d50c3468eae6181304e71814cc59d631974bc4bca1a8a0c56042ad432e632c99a9e9c8599434544e4c086294235c4ed2f12f5445ed6109730c53c54996196284e74242766b8bf2c258cb59891da6bc8a95b2e639c9995118aa0a7a2e250494893ad2314ba8c91421f4315612662ca28e5dc649275d4948a12c618460828eb3a3a2847487921ed28e75443642a2a38c12e69c87721e25c51c891ce49c568a111a2825489ca7a4cc4988524448c3d89315663c569730ee2864a4b310a166318c30d939c9d8a90c532d0949406d15e2cd6d1224548d19629464933272888768d70c129caf8931295441326b8c12bc2cd33093196548449294741666b8892be39c4391d152488609622525f9ea2722cc1652cc6492e2fc18a439ae61c4255f0a11227384995212657a5e2724bc4e4b349c35cc395f182454939092e65dc7496711613927acb91535e5ccbf8872ce0bcaf1423d84bc6291530e4b84724e2fcbba9e12632c4287b2c235c938bf494314748d723aa094344c4942a45393b1da0cc738768c914e55862926286af91309332c314769869c93928661cb19a52f6614d91423042a4ab22a134b591d165514659611ea1b27393b4f44f56d1411b293862a6615547450d8f1432aa5288e8fa116b8825ac22767696b0a18259168ea8e2e292854a1e33a21e24cd920408950c4b30443c5388128451c294ab0a932cc90ab35d29053a3a2b4578d717e25c4285098227254849a8e1525583d947186a28a0945192475691414cc56d273a507))))))
(br 144
(br 64
(br 91
(k 8 32 0x2945390a3b87928251c1a8870a550c948f508094a50cd72324242663b95a354474c11921ea464b106b10e5486c8892ac2663b92a22c4b826ccd12a5048c8c516623a608309aa498628d72841dc648a116635c6ad0f494152214568c251c4b8a138c4dca394328a574a491939c50c34e6ba022c436897112166548cd1260ee6a86b91d3044dd091010b135ca0a5202f24c3b8c13146486a8c91b2314449c62022c4a08a71123146ba3215228e878a19ae5c45bd411129288e9ce2022c23654326625471893232424584c91492c29294115235450c628d5192a88528bf1aa17462abe14a50c851859504286131a1d4ad94721e2243e8790e42ccd703e3244982da865c4a08d5212304c0864a4a39d690948d92fc3589b04329c5986c8f238c569691ce464929090ad2a4508d5182468a49290d722511)
(br 101
(k 8 25 0x28e26e979252864cc3793b072504668d92523145cd2927650499abe0890e5472862543f85b2324bc1e4b392f4dc20e4d8de35cb112f10659c1ad070ee548608771ae1bc8f14726e1dc63d2f2a6918970872fc3649d89b0d24a4768712224244488515a48c588730862a49994a05886a9b8831524045294324a4644b8d72cd0f29a0844491112a30499941093474428a524a50c3f91917e2b42389710f48c338d729c21e1bc4a51d2025896710a3044a96923216256877152202478a51361629789717e126598499064689b97325243c59c8e97341c9992523254ce7)
(k 9 29 0x29ca792f1062248c8538998929b24dcab0ee112424ad049a0eb489b97931439d291092442ad193042cc20e8e93b1ea3645694729ca913724a166498499711ce548950a72c42b56925212520cd925e38c8c9da20e50c50d25276314b10fa1dc8e967136224b588f4dc24cad0c60ee978e343c27e39ca91095a4718792322b4d5035453a6e2546c8832d21dc449531ce49919524364a114928e14e9d8d9142808464ab11a1dc6a8e71b237824cc521e354315370c64bc488e70ee20c838e31423d8474e71531ec948490e223cae8891524bca512f1824043d8ed15a2cc5886f35c0ee598912862b436426c5ec6311e51c4dd4f2c4238428e21d423c932ac19c8391a2a42a4870a93047183d98a2247399a1262947189b03c92913616c348731ae5996241ca18d531e21c428f51ce252524489562248c90925c23c4746a94710643c568ab10e50c464f51ae2345094e184a987714a4a471a4625e28612cb487326654c4b84f2e62543644dd330e625c9b09b91e2124da4a2924883d90611e498488931351a44d8fa2f64649488526a8382022793650956314c9058a9229d1104388e94e504468570de4dd3b08714e234478d70910cc62a464bc4484d43d5512324cc2988d06a1f46294311e5892a0b11ec970870d71ec9b0872142c4ad1662ce1cc494b3045ace33833ae62ce1b8b390e1669b8808b135c1652313f266365430f51f41cca71072464783f9121621c4598c1286949560d229c6085b18a23435c538b33644b9060d720e2b438962404b385907110a94858a86156598830ea224629252125283792f0ea1fc438890e62cc771250ab29c11ca914a464224b139c1365892944413c0ed2f0b148c378852224fc3b8b338cbf)))
(br 84
(br 101
(k 7 22 0x6326e2cc2c5330878a74dc08f165372662828ea721932469baaa498a3859a6e166999530ee25c6f0a38af14e4cc5989b29e58a8615e2cd290bf96215e2b89740424c739062724dcad95112e20d191373243252503193708b48c932da12ca08471061dc979c611d02baa69c92643c8087d09359c928dca9e10ca98fe2fc5789711653c1629495526a2959324a324219b32f6a383b26e09351d330922847188341c24cad)
(br 95
(k 8 23 0x51caa86b2b629941086464b588f2ce5b4448a3a86438c38bda8e4a42aa41cb6aa680892a9e20eb59370a522422c832ac51d5f01ed67136324358b132615d012325ec9f95b26e21c37a5e1622da1dd3748c4ec4dd2313650c3294e15611a2b9660f64ec9787f0b148c53891a9e4dc21c8311e0f62b8bda8228ec78b391a13c5993f0ee7184686ca822145056d1af43c2c51d0ca2da558a511d1c6224a0a523241c6d78718d923a2949d949112b68874042464594e097a665d4af8a51ea5ec38c772e68087d11632452519173474928aaa1e3d96e26620e418b111654c2983d91d23257ca993b13314c515431062667a8a1a529c8a9b4e5ece7)
(br 102
(k 8 24 0x4e4ab3649d85d2462840f4930b139c2386b06a38c44848c4d86b4e48e8329261ce179350ba2cc9294e28e3041d87d24a50c298b325e174918630de8781643d8f5234b70e3126404610a70a72cc1e85b9124bc508690c621ca990711e25c4d8e31dd071ce644bd95108e48c448e30e729c4387b0921c42e8a10ee4949111d0e71265898a06b29cad8711221f4a99231c6272464248c12f614e7a8e70de1c4b10a725c508ad98a18c4dcab12c2ac830599262dca51012b43645093b15321c2949b12e24c488ad0d638cc9)
(k 9 31 0x43cc51ce54443d370fa18a998a8a3a244314298d6126568359ea18a948a79da18a2451907b26c24c39c7a9372326a89b1da1bc3488d2662b4771332b6494508ed23c318830aa88f24c8e821252174418a14044ec348628d6214948f52022b5430838e70964bc8c8770ba1192c4499da12a8e98a4a441c998832868088d15a5782dc76849aa65391d08e4bc43835a8626e918a19ce494ad880a0e2862349190614f41ca69512724ec9b92523256cd50769234e45b95110a4648092528663c1ec499470de39c6a92324a4753b0a728439c831ea2c823c5b8a12ce41c6a92917339c2586f24c4192528618c9188d43c14e3495a2a611c568a126cc10771ce68c29853aa60ec3187d0d221ca188f1063d44cc9b0de2345692e08b1692b4d50d512648c8710a1f4948830913b4478690f61294e4a70792348090f1367184dc4794e51c768971c6182a7862a1e0b243c650d520c5683b8550d523442849a1e25c4a48b15a5b86a95e26c3e8768d51a416260893272378589225989b9193644dc1dd010ca12c9782b966528202a39190ba1949d98220253cc08a54e48e9290fa2543d49b0932bc23cb126e0d52dcb30c22446c9562765ccaf98325e21ca392523256c488ab025c7b2bc5ba6e10e4195301e8b106512e244af126558850fe1ac51cc51c61266c95f41c292918a1a0e59c38c972e61acaf86c9374ec97855906d7827e2bd4740448899a321567684310a3143587f0ab24c928e32e621c9b9366484dc588254a71ce1bc5082d24c4dcab0328a10ba4a4ab10a1dc474e721e839821ac0ab2868089331e174509824d8559061424689712211e3b48087b14e24c9b89292254c0e448a0e1dc5b95e232a487694a162718419b22b489))))
(br 89
(k 9 31 0x2acf5304a79732764bc3d48d15e1bc07c97a6e2a23385892e2a6ca851cf50a72843f87115e3652908d4243c84d95352421e11aa394925e11a7a8852a6498af28625c568a132c51c5452f35c3b451c9312e19c6bad21823b80e2a392f276588af05a424948d90ee6283289d9822acd503c9264e4848d92865a43b8d538c1354e49d969292364ab312354718791963152503053b2343c8c50c14bcbb8588de5c4428970ab11a7a981169524578629aa35c4bccb0ee4246ca3201c922464608a99b25588f0f52345792526e1dc4b8e318a5f84d8cd18288832c2fe3393331414e6286315a19c5715e23c931562144d87f1091561bc6b8cb24a388668932844dd430d93d48885597e5284dc8c92628a9c8ad14a09312e4699a14aa184987e2d2c08e324a08d2c4f50f51243d4850f54a43b8af87928488828e588da22cd596f28256c999292864948c93915a4043b8851ae5a549088a8e84826d9535617492901272474498750650c1214771c6314508ab364b713b06a2d24ec4b9623542c4ad11d1b42c4cd0e30974048d13732c2329d982214126808339da38c949412bc21e3353b1825b9250b712e7a8525373166049f95b29e3d4429291c632c770629261bc5b9290773b5091492522c4a7aa621210a5b8af12219caf84dce3544a192513729e494ed12e134a98b1196524a10b708b10a24c7716216e878c1083284a98ab12a6c871999444c3)
(br 69
(br 136
(k 4 8 0xb12dc49a8e38c9a93919a29e508ed)
(br 169
(k 8 23 0x2b6839470a624c538a3a9e186af883a9220e2c4498fe1863b8609aa12941c538774d429c12924ca72a22448e95b03b2b661a0e08394e498632cea392327614ea4857a8662851cada0e50c8796d23a53c41d4915a48c9d97e0ca1bc4b8bf14e2b4b695129219b41c4487a0caa393b14739ca192332c32cc908390e2acd713b18a7692632cb3862a0e514569430e228632cc30de276be86191e1863f8bf13b32476853a7e27e24d47050a0e29cab05298a1d43487710a224488ed0fe1bc6094f0f62fc399ae276325514042ac4d4b12ee2243192912653c478a89352522b432c9341c4a4e70ee202238ed15529c3642487915a4e434909122468d506308d32ca50a8a0e508808a535cf50730d9182324878bf0a190e589671122bd471da18c3795f29e0bc9b)
(br 70
(k 8 25 0x4647193b0c32fc1c6618f225c4d8a71ce35428e29c5fa1241c8c9013144048c99615631e8098124625c9d8a70b22947a87917e9484d96e31e2327189b14e1ec32d7316e3067385388c93932c6187325218a258ad1822dc931476044dc76a7609d8ae6289b1862fc21ccb0e638d010c12ac4049c89b15a50832c7920e1242845f9454a4f5093252404474cb28e3d44d8509c666962142244528a712e2ac4d9352323485b89528e43d3716e50ca78950421c487a46137294c51012bc3a8bf0b70f6248588e616e60c9b04b30419ced09341c5cce710620e464628b70ee20c579861961868387b1362bc5394216e2323d4809732b639c5b822ace5f8a50832844995610f0f630cb123a28450d072da1d45788318a4644d90138cd9)
(br 180
(k 8 20 0x1430cb24c7687b1491c6618a53061622b4b689ca862aca889b27e8088090a1265b880ae620ebb92508502b962499431961263886326a544bb9471ae3553b0b38970e258848a8e2acae8a71362dc428d71aa7a8b124c5b85d0d25dc2c4ed2e238c418618932b4ad8569964d46a8d710a8c88c8949ea495090b12aa4e4928831da162a39ce11d2dc838f50ad18a6585b8fe32423839ccb18c478539ae2763d4bf0f526c29c2387711e32c6b89b16e39c8395e2e641832d071ce2dcc30e7494c1)
(k 9 28 0x1ea0932c4d915641c929191da214474cd1124e415a52a0219a488790ad42451ca1076a4632cc515512643c5894739c6318a10c2948910e17c3889717e334558b716f2c48c8478cb1fc2c4ad08f2deb38179422722b46c93516e2155b126618669412122b4508bf1963143d9ae16229cd516f12653c5693f27634e538531361da26c29cd915a39853cb7986d186289b2842aa9b90f29e15a5c55148c5246cab616e27661893404244d50c320e948ee0ab286284c32e653ca392320c404769671b24a46b95b14351c3589189e26c658919064944999202dc6121eb38a199623a73862a8e16e4ed2506120c50c9b14328e2c4bb89aa4aad8a395608c956505431aa3148787b0e66bb82c181c48c8ed1922142387f15a2bc3b8cb7041dcd528e0f618c5f875314538a19471922b4871350ee2bcaa86328e1fc6292626ca79c63062fc6695f12e2547689198a0f6648649aa063112a38a512a314af9620963984399614eb983654717e19c6b8cd14a57c658c512a25c6a8a720c5cce70294350ba996588ae25c4487392250450d830b11c45f81a8a51fc294431566189b0c112e26c3588c94e12e26cb12e614a39853a465b80d4b70fe1a438879122294668cb0cb04b12a1e4a730662853a4622417cc31922ac9308728230420c8097123a4ec3f9863541125b92625c4d8e712360c770c30cb24c57861896162449250ba424918851093547681a99226c3b9c60bf0af9b23889b14e334b11562bc2c4b71614dc3c8a38e320e5045798a4943148915f17450c929ae20c276528174a5225011892442c51916121e14a48a120cd1966c90a15e35ccb86b10630cc18c1a8e1563388717e4a45b89713609e464b112609271992232324d518595)))))
(br 136
(k 4 6 0x1223045897d09b35c46935)
(k 9 30 0x31a762bc478cb13629c59ccb8a3a462fc4790e12e618528b09621261260d4b111e5dc50da30f625c1ecbf06339c48d3f5fc9a8b715627e13c3190f1262dcc48c30d217e2c86c98a112848ad1aa17e6089723432c46855a7e5085297f1263643f8ab3246548509b34638c3a96d15a16259cbf1564fc13c690b135c30cc51aa2dc32c619672842dca7069161312524aa9b23c8378b125c2c461922122544a4945051285090690a5364b89120a12dc5690a30a6e0c30bf1961a9621e4428d50c12dc3a85695e192448569062765585694e06a628bf95b18225e718a70c55cc9b89316e1e4304618791da32435196604a2a724893926e56c3587113629c5b83110624c4487f2e62146a9811961e4628c21454e48d0af1392fc3193f13620c5587910a28a609b229a73a322121445cd0f119624769331064746b8ad0d9182474718d71aab88691dca981e4a108928e574b09891aa848474b130453c58a66162348588a38e32661e47f52451c998711c62343b8852125f8a48af0672924fd470ea30c3b87910a20c9c81083d294508ab36416115aa496238c609220b12b46598910a1e4418d51b226660939464f5026a608af24c648bf12e0761cc9b122a988309138c4e54326e162998a99aa10e3d87a87aa8e1c44488314a24c508d71aa25cab0ab5dc1646c9330b61843b88314a2fca48e318a1ec5088511925c488629350ea266a993723a2b4af0af2acc30a4aaa1066c8588ce474c491926a32c558a121e73a0e11e15e1263d4b11da20e1e43b94529441cd90b120e3d8a68c10f2244a494212f2be9b96e619471430d64d8284b729c30c30d0754c072488d925e464ab09b35c2aa4484d96215e608d71b25f81c44191930c6c83691a284428a71ae51c4d8d215316c6188d0f22846c86343929a624a503c9b24981a8a21622485d0c30845b88e9826288c8c10852dc50c1f14a3144d84d9b21fcb98a132501))))))
(br 89
(br 154
(k 9 25 0x4649b8d90b132c6f2c4f515a2ce9e9151672744884ea4a0ea0d85d12533459c771393048c819c52a7a2344886c98a2b48c8c14dc4e4af13744c28e9b8ad38c2266692e4981ccc112e6b8608a71062b419653a7261c24d412ee25cb89291ae51ced0b59623045488d1324544197e12728e2a62389ea5e6c836547282a18970d91d253823a921252aa60a720bf4bd190bf2aa58ca485f93a14e7a8e912e49d1113d2929b8a39631060269caee1ea1b2539da1228a82fd394ec4e4930e91392ee19c3a99b2a66c8992522043054112a27a8892523215aa486c9ae2945d1391412e6929291952524cd190d74bc5d55315325ea4858d19444cd2ac4f48c860a72272a28ad8d717e3149d9454a4a0897292294524b985917e1c49d87714a5048c933199314cd1114544e88a9c611a2386b9470ee0f526e459190f269d7721e4f4978588992824984716b26c2942d16927a4e83f9c64e4d90498bf292505390cd364a90731325696e232286364bb8f557ccd8bdaaa38c9e8718ee11c444731774fc56d8709732c3050f24a2323145b8f50d94f44996315a2324e86c9da2c4464e30888ce8786ca4ab386094909d9228c8488bba7a5ac9d9452be6c848a1e9b84dd5516b25ead8ad2be54c4e9152525049d91149cc3)
(br 159
(br 169
(k 6 26 0x356a386f0ae5f96f0a89166b8732ac4786329e24c578d512f3d435d431271dc9d95f2660cd24ca71da05b29cc514330c51c5393318a61caf8335dc4bd13)
(br 97
(k 8 30 0xce9c96f0c69e9332b66bcca9412d22cecd818a48aee3b8a79372ce38871afe5b413262aaa29adf88c97e272378ad13326eaf83b89324a4a44e8e3122468929374744dd8713363c2ee3ba7612622c36456c8c8951625c44753d266b588d4dc22d5f08b2fc378214991cc8889d09d0ee5084595a5b80f87a89cabe1a98f29a4742dcbb91a4f54315b2be24c232418e90ed1dcd18430c66bcaa8af8e6474b785f8b638c2fcf559c24c6f156171464889411d24a4cb8ab2f61bd874bc4f4b292910a4ec4e89124a53cbf91d15a50d27)
(k 9 29 0x24c1bd4716f2b64cc9296b2fca493927a5ec1b8d711624c4f55b1333042ba8e35453859d6b12a4ccd9a3234656d2f2ac05b51cab31e18c6b96729e4dc2b8d549c4bcc50b39372acc39972f65b45487713b15c5bcbf31e31e938c55cc16c3793738c376538812aa35c5698f0ce65c528d53665bc9794722238c62aee13b31429cab28e76829ca396930e65cc592f2924995b1c64dd5f0c5162354608bf2ee15c6b87744ca1827a5cd6735e1bc99ad661caa8b697e1425682fa4e63ccb8cb83595f2221995b14e61cd785bd192526bcaf8608de4cd3b04653b5ccc39261364f4464d52ac1828e89ea3250499ad61335acbf1392b42cab6888929272514390c119a50c4094e1455251d16536424cb58d95c438cb793305b29d770a70a75ac27b7e37e266b8a8229a234a489322211d8b1420bf11ab58a73329ea02db8a090909ba3a584b394f0771d4b289bad66c86091a0a923519058a328887a9da266568bb833453a8a0ee5251d1992fd371ea0729c9691774441822a46687257c568bf4ec4edaf09365c234a117716b4dcaf8a1222c5a02142464b29092723d4b491131e61c5fa26cd8718bf2be61c559490c14745bd9b2660bf38d7109d19a569410cd0cd09b364d78930a938ca2b6e2766299b2822750113319b24d134bc06f65c5592523a5dcb7987316d984dad618c2f93b2ce15a9999b51c404538a79320d9334a514f1e44a46689d3143341f09d18a3693d08146429c0ee5f9b2b88a38cd25219a809192e2474a796207d1165887908e38c3b8ab1329c89508c99a5689e87914a21456a1213a6a888942338b285853b40410d2f12f65c2329d8ae2325bd6b08b0d6a38c5a5228e4bd5b1730d62325389d28ea48b2855a52a78424a113925e6c8634f429c5f96205b62d2516713d1ccd988d0a722c5f83308618c4d86c8d656d37073142a191335cb7)))
(br 96
(k 7 26 0x4894e14e36494a3a26c548b11422745389295b49c22c9951c49c7312723c15c931474ccab14312631815c5f1011fc479770665cc3192f18a2bced27630c16c772be14e0f2a39112762644d86331e18a9795f1d2404a197743d4311e1e44a8812ee2346a8ed0fe474b79731962bc999632fe57c8793b0ee30c498de1366b913)
(br 106
(k 5 14 0xb14e4888a3a2a2648e8d710a54d490b742461cc31561c449ca1)
(br 169
(k 9 31 0x12e35c4e8a10ee2b4318cb09330c13a23a244a88ed2126292e36426ca88b118a1dc3a97e1bc1d4cb2e6173314a715a07f2fcd74f41d2498b39868786193225226d5f19a49c4e430c9d14756ca894d444489452824ccaa99a2a449c998939526c8ad02395225c9796752430c2156118c2ac549412524cc3997f12e274588ad2641bc9e9472842fd3b0b124c24c3799619a53856d271dc32ced0ed0ae5242995b1b211c938bf17f1dcc50ab1ae24e2bae680856c2a54f35ebd9732764246590f3122b6938a718a3b5250d91ae59c2d97724e1748086c99a2342fc9914725c49c3f897284b982e99629c628af17d57c7693b21ea186b850cbf0bf1322744889b0e65448ea4e1fc9e97f2de4cc4f4888ad97f40492848a721329483751cbb81b2a39010e62c4bf0d935d6711e558930d74ec1a4af8a929c35ccb1861dc8486b9da7a8508b118a12e4c84728650424c8d24a36432cd717e49cbba26085444949250de50c668b11b2222938a112709151c6c9ea0f24a8af14f314899730c332c5bd3b14724c405630a386f2862043c8a10c64ec6c8cb18a23afe11e30d7709343c26c458630f22443f8af0ee32cd710f424af81e4c50ae1dc3f8cb29ca5)
(k 9 27 0x2fe29e5fce92e61024d86a2a21fc97a7a14e9286f24c1bc9ea321625f837a2235ca18162378ad14a51ccd98f2fc408252a89ea42451d6d29e5cc51c7f44424aa39520a94f53b286162464350390352a44d92629cab0628418cd0c51d2589650d48892650c5fabe18a0d488932143222a393933663c2b8a523217e1566b8e329e979870674ec8795f12e49453ad202983f11e1f42e883314928ab24c8883b0de50c26cd72d22646309788314e1bc6c9263b829cb49ea5149993723a24c5684e88a9625a4429330b14bc5a424a8a175010a78f211c2e9650e61fc4a9690ee2944286a0bf1c64e93219a9c8b2a122521651dd01212628a54048c9ab26e50ca393327229c9d82fc852524cc7194f232ca95f051202628808b21fc498528813341dc9d0b4a323d49b9626c81e4d725e2c43649c98a254889094f41dc22c9d9b21e4319471562544b81f1412745887f12629c2895f0790d4a913b12f0ba29c8a9392224a4198730fe2c53d2843643b93d2d29296e13d1524a4102a39d22be808ad0a9294665251255a48c92f24c8884706f1dc4b8d72866580d49726e4f44646688523a2b44883382b4b722c578970ec1b22e93d0972dc6311923c4189e93a202122b493d315c10478761b4072fe1fc4980ce5892e10a5289d09ea6e274d914220c6f13725e3144bce343c4cc589af32e20c2b89319632aad85bb1666c25d6b2fe58d1104596e214418972322b44987f1dca781fc5588e3645889319515c24c0dc1a94a5540f9152761b4398ce1f44281fca52542c43792e28226ebf99a20225c29471a5e1bc7705910a254b713a10a508aa494c3))))))
(br 84
(br 154
(k 9 26 0x36412f464b150c919130b11ce99947244bf0364872c43d94e5f8710ee1ac4087b0ba4cc9b08c95d2fd3d13a17e7185883d97e8784889c962264928712e25a44eaaa1410871569c8993648308327226443cb13044e420cab1ea4bc46897123464ed11927218254c164ab2928389c93658c4b8e321e44c9302fd190ee18c9d9491263042ad3324a3d43e8ed1c69c96e18219a9c83353928248c9e94924a2747197e19a5b85885ba721f4f507a9b25e44e9490fa574a2a1ea89251024993d2a2274ba891292334a38970d626c318e325e48c4689e96e5685f815ce7304388910c52c42c5470b148c378588f6043922a19072ac23c588c10f21f49caa20ae167174ab18211e4994515a28aa889d0d92c461143226a98770419b229c7684192611c3e8e32343649916e57820e514e725e2543788d13649c7aa724f44c93727613b4dcd91391b2a394324a0413144c9434649199614931428e8792732ca505286d13629c9b84b2bc2c8810c532c1072c44b92710e48c9128a15e5287f08620c539411965f8578bf1dc24420ccb14e498368a51564c82c4cb07b24571139304569d20a992532d390a743c4d8ed1392ac554af09d8cd1ea494538c14e4bf1c620443d6310f48c5b4928d92923d49e8a9a86a382c54927a2a2419251da2ac8cb020718e232c830ab2c42e8aaa1e464a492513f48d71029c718b29c96e94856c4e84796241c2723b49495110e83a7655855a5e15691855899aa61074ec879372a236441a925c41ec5589c962a38a49194bc49d2306c9165b97e16e6080ca8388128e21cab072244978970d62b47187b10626c9313f2a69c95d29a252aa89caa22744eccea922929ea0e2ee4d8a988e17314c9d97e27e6c8a19074944e5190ae2a28995f0934dc2fca4a5e2dc27e9b8b748caf0a9a0e2f69b88f2ce25c9393b32cc9)
(br 164
(br 101
(k 7 22 0x8f26e0c622ca988f324464e70e72b45784786f13939c808af136588418ad272364808471021f49e87715e325070af09e92654cb68e914a1bc57a8e68c3b8bf11e918e74e48e881252504748850ba2641083b3461dc39c9185334650c3ba1e2fc5788c95a0fc9294e0970ee112588811ce498529d21ce84ace12639ca1)
(br 95
(k 9 28 0x1692dcb39472123a4329291231a45688511e9e85d0245994f42452513d15cd786530641c9b99216ea0822c874045289b03254738c458b711e4a42c48e8314b120eb584289b2125286b1d223c94a7a2f6a089792320c32421d7f2647b10708f4dc6f12f10648ca093720e99851cb39061629b96308e4cc5b9560ab48c8109fafe29d430a3a4611e7186c90215c4b8718f61c6578918de08e3489b9872ce56cb192f2824045b85b9165583d94a08b16e718b615b1bc43843ace29c8312c2b614aa18964cc5881f39c50c6253b0551622aab988f27645891a4a5045544888f132278890ae12322c6f16729410c489412025589b0ab08728e5889b14a1163d85714c1ed2f09920c2463d8b71ea16c4d88325e1d89488b25e4ece703243b16eb389b1d22ac5290129e09b4bc552e62249294d2525041ec73a761bc91a662462865b9470b626c594831ce2ce9787394714e2dd330832b45950112550471a7e30894849547086558b11d25f42aa55a721569e83250723cb384e480a0e9989714f4bc2024dad60a618a1f474a7221c57973286224a50534ec5383d8c925268d23099a7273aa61014bc4092512e60cb19090e309790f1ec9497b1324ec1944b29e56cb9a0258ca087d2dcc785b8de14c7391d15a1c61ce53c9298a4182dd2923224484a4654c0f6809d222c77)
(k 9 33 0x8087487927e2249310e4948794329c3b8632464a4a28e70588d50a29c9712c626d190e720c2dd091193644ed011169c9632aa43c8e89b1ce424a383312e18c999451ea4a4748831b21bc991291d223caf8f50de464738d9202ad83b95a32413f3249285687b24ac088914e3d4b68552dca08d90d243c4888311623c3b89b18a71871a5e1bf3248e94125209c6c96728e39c1268088324a174a70c5354c795312350c48c50ca71161eca090e0e71624046498a4d8a7a5e106718479321dc378b72bc27659c718b725e50caf1ce204ad89b2940aaa8e4d84d8be28e1388f3244885712650448cb10a29433248714725c448e72ac50424d012524642c95b27243c3488106614c5089113353c4d92f0c648c7197f09f90129c29c5b13a2044fc4e88113249863116116488e714726c464790c24749486f2c41ce22c2e87729c9286f10221c3188f1362649709c91e26e8095609c92925e58a024ecc79231325046c87724aa98a510613729e4e49295b03e4a4978b728e274ab0a110e4d8479620ae258a3aa625c358e33242868092525e1a4a98631c626c648832b4cd04ec4e99255901106192bd94f0ba0692c4748872862145708f2542ac970a11062449d89512e3a4b6a8e106358559320cd2ac7a88529418c7f13b364458e30ab3122a29c91912e498558b135415324a20ca191d2acb192910a60cbd992264528559263542e86b0fe38c6c93629c568890b139c2c55f0ee50507)))
(br 95
(k 8 26 0x51c49ca3a4626c2d95b0861dc428830ab39c6482e96b08754caf87a84ca0ea38a199224e918938d628e9d9b22b414c22d4329c1d2a384a48339c588a727448cb9873aa650cc513b13639ca50aa8e960c8c85b2762bc35887282364588532a69785886c92948cb592f1ce4ec558ad123544a085b28e5b8a38d927629c3596b1323245b857b064bd011ce5587d39c8127a06c139532761564ec468de4bc1ac991011742ac4726e26e918770d92dc1bc738b72940c4c51620432dc408531625382bcab23c20e5593653d330b744c404e3)
(k 9 32 0x8b0579064f4568b119a21ce703612c9d86b06614e1649e9290d64641642b69ca52244504d92122824ed191026289d0c5404568539da33493041c934ec8f080926528d3a9e0c529c4083c8244419ce224c5266498330be364464cd08e1f44793b1d220e3594f14a2b8998931bc26c478871065dc2395f3242aa1269d92527a182b59190b13a4554d51228384309b2325349294123a35463c832ee4f533020c8f08e15c408851228390923221cc92ca20e51c12554cc11073248c92659c99ab611e325271330a66c8ad860a52464259091b21f4489ce558c1901232354a09290863a466a0e23c7a8891b20bc5695f26c9383b0a394123a1646a92929e63c7a8e911e15c448d92be3350720c628873161ac3b8c61562b427210cc50fa2ac74ae612c649770c61ac3788f3469b84e48c9ce3243b52920215e6c84daee3544586b26e57c5388c98aa18998608608d62e64ccd51b211ca73461f431943156324b706b2be16c4d8366cd8ed212358c92726ac5896d1aa74c9e83b08e17c45a6e1bd1309307ab365042b89b27a1bcaf35e4ec738cd2a62ad2f0b992657c9b84714e50c3e89111e22c4189b1b2334629c60474dc3b82b9563541aa9c94e38c5448c96e2a26691d08f4cc425470c94a41dc559060b129ca391d1ea494a78810e24f44a8891424a4378771566c824c38db74dc4398a3a523))))
(k 9 31 0x2d25c44d9626049128a20c9f8c921e5546b9471191ae3145794541c528a71152763496128e1144c8612aa2d28c91312632c469272c4bc95b1070b105fa2ab48773826046497946545048a32768388c11e4173184b10ee32c7d0ae922d48a494a9c83247138c171465150716053d0ad048a92648a514e32c3b8c12044e48a89d15e1dc7395d28a44c9eaa21867a86482c4ca9926044189e95639c464c31b7624578f51135a44ecd7a921ec4093a35c2c4b3a2a2269c8a70f226429c226649623021e53d0b135ca398203f97e488c313224c7194a8882bc2bc9da0e19cb118216cad91310615e6b86095a1ac30c930ab1d43f8770d74441543694329251caa9792b64646187510622a629330ee25ccb0524b116c658609261dc8894e19232c990c31e411e6184e55d3146589328a529d209130c7691913627410e9e8718469969b8a9a8628a8c88ca7228e5789108f49c2f81a9361962bcd72c42c4e71370830c22c4388af28623d3d2723d4ab12f1ce43c6ba262a635c918571865e41083728624e4782c82107f0dc4d8af0c323c23c4f08ca729f88a916588478f61ae898558b139c444a494311315e50c36b2a4e44696d132aa97e26e1264644d8732a64fc3a84d9162ac489627482c4871ce1564e8931ae5381cc5527230c498cb28a18639c44c752324e439d4528e2466b8932bc5a49c951324324b68e92322443b8471062fc9b058a8a4c85792328e2649c9ea0e75449b9431264444d93923253839c8cabe4dcdb8930da35c4193a6083049c95e43ca395113635c3d8811323244e8a5314d9))))))))
(br 139
(br 138
(br 131
(k 8 31 0x1492ae8893928e5942ad5b08f1542ac7f0bca6a5d89cb2209115e9aae258ca989c91a26aac8890c5364a295526e1b25086ca3a13e4e42f51d57c4d4ad05bcc91ae9a8c51b22f48e88b13e2926a8a4a8a588718cb15a2ac6b89999a31c4449d3122aeaf95530e58ca28af8cb11e9b89aab22d68e85daf631457ca11164d8a995b5844d431cad0c91025887f1354dcb08d909d9623244d95b28e2646398a274509d213715a57cbb96d3025a44f96123a4f49a8889625642bcc5176274c310251c5e94519a354ef1530b14dc388ad1562749d9331363bc578a3a6aa0830d530c33146b8bd93e2ec5596d2ba19c54d492ce1922c4af96156c2ac9ca8e2727789b95e16254c2c43bd554e42f4c915615e2b4524b15b42a6a49594444e4d94cc2e6ddb0e2ce56c2c53331215ea38ab5042c53516b15e51ca994126a5bc6ed8751521)
(br 152
(br 116
(k 7 26 0x1733148f26a2bea496112a619ab0e65ec9a89dab62e6a99474dc559270c50ee7782dcad18a5ed3d08f59c5cc81053156418589362be2dc938930aa1564d98e1664f84d93a0da1fc24c5593a44424caf0e65cc4289110640c939ae16228eb09331325644996f2fa1dc9a89aa6e27c4b8c710a1e4cb0b1a6e13eb99032661fc4ccb189d26c618aa8ee54c445271373142745789b32cc9)
(br 100
(k 8 24 0x2a657c54c54d472765255b1632ec5ec9b959276525a91334f44e454d4729213eaf85f2de1acb3ae6126558bb26c9d99313a2645692f22240c9ea6a2f45789b8af1026285688786f26cb98a12662669389715e3142bc8f15327a5d89f0a12f4cb15305781643c5e8c74dc9984f9397142c89b98a644b392765c1169386598a618b987726a2c425826d3754c9e92718a30c5e8fe25e0ee474524c34dc9e9932dc58c9995f24e314b791d25e30c578bd0af23c830711471622fa319360e29d89b8fe3143b93d0e62e6c984991d2dc27c55906156938499454bc1ccd535c57c28ab693d2be1b45d8c755c1c5370d51dc2b4cb13d2aa2057b0554ec20c704ad18c26d1d0a114926d3309f07f58cbd13330c2844e8c33145c44f93b17526a5149ea5e4dc13eafa661422285693b4744ed0909b8ee2743f87930c3223b98a5b8b185084d95a128b593a164b68ab54ce3)
(k 9 31 0x5b457c56a8e2e2aa871ab22e66189ba8a40c4e57b2c2092ad89b9615e41e4aca764bc1164d8c515ea98354ef164565270b309d08f49ccb0792f461856c5e8b31632649dad29a826d6957c2cc4e967145334478d51763f8b496e31454c5b8a9aae3143557552418a2649b1aa1a8658730ca6ec6293532e204558d51862dc5e8c211e58432ca49362ccbd92f2ea6a5370d513a2844997515a2be5e871132292658a09372ea40ca99630feb08c3081276354b70cb3157f01b09927cef0ad32a2c623d6931218458503069354a28731934bc939ae06713a568650ad23c6a8a49ae1542b4711354dc778b219615a5589d0e24cc5b9451aa9e8b48d526e54c5d4c50b71845584d8c327a12658cb49452ca40cba88b31e3549d8c32cc8f1692a62bc6293d1762f458cc33bc2dced08f32d392c42749e8588ed26cac96d0b21c4124cd09b39c19abd9562a61ae34a4e1362cc3887712a5f4b08e31ce3c863932054c551225a4a488511619c9f12a24c58abe5846b8c71632641fd7b12e2ac3b97a0991fce3163244a08d52b62042087310a0eea485312a51c588a3ac25e8970ca4f44d88b13a7782985247326c718bd32c2c67197b0e322c066b1a7219c5893d2065cc998cb2da4ecc30cb186578334e32c235c0a6588bd32c6393d4d40f230c25c670ea7189b0e2204584d70a12542f53b18e334584b10794f4b7444314398872f657c4e86293235c2f4bb1da15a6387795e17a57c9f2da39c3146b9aa132558628ed13a2ec9b0bd13227c739452ae15a13e5d9362ac810c517a5b8598c527a9d86386b926264478599ce16e4dc598af11e2ecab1c63bc2ac59877a924ecc31491ae62820d5f1613bc5997a12631423c7f16e4a8b98771c639c618b3164a10ab0e318e1a44885d0ea2b4a10b209513e638c51c64c8af0f21aa408e21ae1ce56c9b32d09)))
(br 155
(br 132
(k 9 26 0x1772be1861dcb71ce1ce4d8b59de50877a8e3541564d8bd2be314578bb0ae364c995d54c5548d2b61a1153264a38c90d21a56057d36237a40942224ad8ad5d451c9123a0c318aa49550813bc658d92da574a289c9921b25bae2206684d593b2b6978aeb122e2284598652761dc448af1552b4628d91aa514658e215e18ac088913a2cc5588d2aa214b695d38a3a4778b715a5bcad9894f4afa8a24c5595d25e292778e7136624bd8a9a721663b8be986364514288ef3122dcb99532341ce618ad0b731d5509916e388284512fa2dd3d0812928e8408b7354658618509c656c659032e62cc5e8d53142065694718a3025b8ed0ef1325e84c9aa2722b4a98d70d2508619ce29235c810c532c284d918418a5e8b30e62845ccef13215a638d92da2ac48ca9986102bd85d9362baad8ed14939c30d55245610499616cc19d38cb715a5cc559550ef525631aa32c24ce70e714757c5ea061452dc979492a62453b14756d41)
(k 9 29 0x9b0c32845d16e2fe398509aa32eba839b1227a2b4b109d18a1624d8d896e184cc95d132448629961755248e9792aa40c5e8b7057c9128e1e44989917a0fcaf09b2ec558b7061206284369625e58117b0ee66857a8a9c80a65e94519a23cd5abe2b4578c30bb39c2ec4586a95e628ed1563025b83c9ab1c45ed3b07905d9362ee1663298a6a4669454e4c385157f2dc1366295f15e2dc892c41da292c48ad2c448cb75b45cc448b15b49b27248cc69852de302af9b32f6185524559a915aa397d05b8ee22cb58ab1532545e90315e2062baaa2da1aac0ae21755ecb6b0e2daad85b8cb4bc57c6296f2fe61cbd97d2e256cb3b124ec57c628af0552dc61d2f08b10434aba15538c6192f27257c57c8b514c94845245acb71564bcb097316256cc485b8b12464bcc4b2a778292ba9450ad58cc92b64bcbc9612829a85d4284aaabe0ce629890d53bc5547905095e44a723b45b96d30e4d44091a16b314244af0c515e5083e96e334558a9a8e6a4204245714742acb0b661225853d016539314288b76245c4a38ab2be3886b8af9732ba3f85319658830caf2ca3b4b08bd15629258aee2a65848d1894ec57d7b0b188b1495fc5788d2dd450b117f57cd89752c2132448af1962ad6d16f2765d4b1a6a56c0b20b2af8ca5e45e8a10af2243b8e31562dcad8b1975524a292f0bb09158d6117f4f5410314b32f42dc73942234af88f0598ca65c658a12c42f4950a111a558628588ca18a5e8ab2bc6ac468e31661dd35484d904ed2330c399650ee51cb58588ad2e207d30d4928e5ec3b8d94e44e85248f1566484e96e5e43bca10c51c42dc9c9ae15a2acc70b1224ad82c4c09222b411e58a460c3245552d62725b90f0b3302a38ab13a1552ccc716305996ec09ae15330c58d491ae31d1d584474c08a12da524388770c5324cb0508ad2dc6c85b9921dcad889204e9))
(k 9 33 0x3144cc31488aa62045e95b28e17a6a89b13a2dcef1216245d8cd0b731c0fe918c735c5bd5f163584648d91962de1d258c3b8cd19226c4ea660c33a5611b29a8584bf90f302554c596b11251c5e9de54c9c8bb19a3246c8b718e32c918d555c48499a822665ac558bd116274af9632a64d4919c64240cb614af9210ef51c6a9891c69ca3a1561945ba762da4ccd08b88d9266b598134e1c44cdb10d9624ab86ca6a2aea08acac215b1566ca4e15e978af8d92ae59c4d8910c91ae8e9330b72ccb0a723bc9a8892de2dcbf9970eeae9612aa664418af8f256cb39470b74bc458b69961ae578b6aa626a47848d5f09d4bc7f058a46778b308926c56448877a8e5253916d1b213ab88c926a244d498d2722bd3308d1de604ac8c710623c5549d26aaba221472ac8e9232661ac938b30639425b8890c959c48c772a620c4782a9621ae578d90b331427c2cc9d10a25c6384e95e658629de08b3bc48ccb2b619cbf8c730c2cc508b71ae2b41c49d1e4e90d70c3176604ad9113bc4d8b715731c4bd030c532c9d8b49c6275094f41233648495312338c9795709b32c77a7a2da9d897aaa4ccad92726a58c4c88128248545))))
(br 108
(br 113
(br 91
(k 8 30 0x24a2f4429121943f94a0a524a194ab90d2ec8127e19c2246b13f1c42f49f9322223c84c9260fa9088e89f90a5acb288125e10ab18ab071514848752e25043f9392cc4e49726e4bc3d84dd3f4f48994d2ea27ea08611411b43a89991a2ac3f87d17b0da27d392eca382925da7e5c49ca1a0c0a92694ba87513258c9d93e3c89ba1225c60c9b9490fe4ec3e9020c32662ac4989728e9ba4210a599420ab10227ca68872721fc4290d0a0a6e48c9d93d2e22ac9c87b284bb0a151c285810a1484388b32a44649b93d28a4e4388a91665882ec9f1370cda92979392261fca10f213e8883c92e2ac284810ab474464b11212a4849920e2266a09110721949e87b21a4245093a2c20c2a49412720ce3f859a4203c9125287f15413f504a493b2ae1fcbb28e25c8993921a508b783909e21c3d9832ca57c3695728e4ec4b91327a8483b90d274c5)
(br 98
(k 8 29 0x8b0b32453f0869664885d2f5490a540c3e8488bb4e4ab9331060a94e4a490d27a1f47b13927e20c4086722422ccb0b323c2944088f1264d46592a139294b18c213d2944a8cb0ce144478931024385485492219c459920b327e9c8e207926e5294211d2725292e4641265e94111623c8e87b12e9084fcbb234122166a0a6e4748690711a4c8a09632925d43d88723a264c48712ae4848c91342443c9d04111d07710627e208472442444f09115c1dd6108b27a3f94a26e41c950b310c4f4928ce122368528f22764b8a08a520e9984187f2ec22c3c93f0ce12e4788728423492a1a24a4f49b93543c1669f93a0910fe2749996623c4e49731e4d48788d112264418c924655c838a121a388b08a10da6243895727648c59a1209c9261744a9668c8878a1484c3)
(br 140
(k 9 30 0x22cc789d12e13327511186484b591d0ca2a49e9621b44286193b24475242524a28ad92e4243348b0911864e87f26e2921bc3a93726a3c84fa7a2144d4a92cc0de4f8a92fa5ac3f84b0721443c8850ba1b57f24627e1224e92a0b31d42584f90e4dca28c309c9624a9090fe214919760b14ccbd8732ca48c849021352c48886f0be4243987f0f222c4b87113a4744989119a4684fc9f26e22cb293320656c8492128a13e30c930f21fc2548d24a21448c6193a11e548971f40e2188ee2d61743786b0fa25c499112242465d9060bb12a5889d19a0e233e548588ea174408330de08e338850ee2244a88d27c3344987526e2547905d8932c43192f10222c4285f0ca1dc54937112cc86689d2ae40c3a97161c8e90910625ccb0204a91624f87127a2ba1522546b32c2ec9109f1764784a8bb0961d4308490e221457c9795b27a5cc1993712a5485b4fc27c2548b30c2142191210e244b39730ea1941c8710ee222448850fe22c6585b1864dc670a29164849d92f0ea334818812ce58c9f85493e1dc4287f11223c48926424137034999624e8604b69450ca1849e8911765490606b2c49713b2c620c4ec47aae48c9793727a12aa289c9636ac2059d1712c24448904b4844ccb5a7e13924a9f97724640c9093b28a2b6b084787211e548550592748eb5e11e849566482cca293a474659391522ed0d)
(k 9 30 0x2664f91a1922825ea7a334658b69412c4242b6a6e27a8488b5741863fa6e24c284c90aa27a2c88107d2f4234cd07932c444b12944bc91933242c581e4a15242c43f91e11a4c85889f25c0fe6187d27459c4bca111e204889661371865055f1627a85d89b8b3102474c892328e32c8893f26623c4fabe23a5896708d3d427d7b65c13a9992f2725849b9892f64849d8cb0a509f57cbb1661866685892614aa48991923184895f1622cc710a5058a664bc8497b10e3349191d17a22c4e89912625c8d44c4dc99890a3a558afa1a4944cca287913d43c89889ac6266ba82ca6e4fc1620c64ea921c43f88d2ea504669131321dc4b93f2b220c6b0bb4e42ec61a4a222204b8a1a1761065288d1670d6264899370ee2c48b0fe5045653f2f42c660d0f28e132999451594345053f10d4e4b30ab11a255214d427c20c2254126e5e4bb0bb1842ec811675c4328991921063884f8891ac2447d1070554949ba421063f8868c926e21c3e91627e4a89e87f26e1ac45942226254b110d17c204928c90bb4848f0a114a14a23c5921a2c4a092624a4b85093a121324b393328a4d47a91326e434a08a13340be23c18c9f22c3248109620c5c5990b1274468589321392c4a521a284195411766582ac164a54dc9e89d0a5494868992cca9))))
(br 131
(k 9 32 0x9113a3295e164a288914223c4187f10e204af88b0811624e49f09f4cc4dc418812f4b08afa1a1cc28aa084a9622441253727e2be508750815f42044a89f122318c8a1a3129d89baf644460d2110d282929610e65d84ccc924a21a5e9210e619c3c88b25c484d709b9332c4cd0b13046180b12ec931169b8832ce3a4888418a930e52c4793f4844753d1320b12ecc11ae1764f8970912bc13e478bd30c4e53b13a43499967504b795728e17c3a93b13b4fc3c9590e2244a988b09130c4a89912e1224f84795e162b493d08f4444dd6109f3a4868d75b457c4f8d73348d0af14a1ce15e648c123c4a8a088b13b13913925533095484b0852a4a126a089c916479861524e85d8ae2724c82744a93314226e328612946099617624a7388b2042bcd70650a51262ec9091e14a658458cd28e9f89092e116618a0902594be8991828e844cbb139266484c30a635cbd04dce72ec2729b850a4a1869995e63cb588119635ca389913a3050d3144dc2a423c8ea6e6486d062952738619161924f84e4af43412661a8a192434811ae192658549373b44cc730c32223046b93a3345145d89dac20669b8578be12a3a8578e226e3689d0931391648b13926e654609210e2474378811925144712e0cb5149f13326e274ab93f23a1cc3a94d1374e43885f1163e84f99a2ca56cc30c33a4484d72c519)
(br 107
(br 140
(k 8 37 0x1043c93f27a1c49d2de041204930c64756b24a1c4348632926f43c86f2764749083a49d27c2752f0934fc2c5910b14dc9c85d16526e8684f84fa8a524818e65984e8f608a3043b9162264344085d2f25bc318930ea5b48e9120ee27c8d08993a4fca28490ca4342c47126e13a398249121fc309211164e48888511a3e85893707d274cd13513e1cc9192727221c9105b9265781164889d5bc3989f0964445b8af24e2349193d2ac49c558732265949e8af23c2c4ed10609d1823c88d226126df82349365c9e9ab052c932c4318672fa5149e9132124e5830f648c3788708f1024f8cd08d40c868771062145788b1126585585591d24c24c810e648c6091305720c2bccb20613a3b9922425949f8c124e1d4469390e65e4be8af21a27223d4524610235848a7a21c558851062dc448772ec244274b7102504c5)
(br 91
(k 9 28 0x2269792728e1cc2848144c1ac9929a4849d9471ea22ca484bd132424949a88b0d65988907f234588af13f27c1429289f11a2243982051357c93272b08459d20a2a264949d9470461949c8bd1d2b0a4614227d3d024c59a4a2647488d09264d612722249eade26a44d730878a0a4a1bc36aca24abd829a461c43585993e2244f47b11627a398a093f28a9a89aae6282495270b31945142b23794b2ba48c9a88b0da68c3887d1dab0a2624a16624c9d85913e9e84954b1121bcb995d2b2b790f116748b096f1ea614a39732ce5fcb493d4249d0928a48f50b2428409161c44c8e92cc4389e9122343d8648c62ec91956468bb08656c3584f0b21b4648cd1820ec2487f10a18c39824c318c2304629322c4234ab0ab274274558631264589091312c126449414f4126b293908e2d63987f05ea7a58cc2921132af8d5ada0fe5288b26a598082bdac2224ac94927a13ac495f0da08d2056d24613c9c8af0b31cca1050afe116448458c212c9e9ea9b8c480e5610f6302495652da194c88bd2044fd1109d3348e9372e22926288898235a6245e51d4e50d)
(k 9 29 0x2253711d44c478a11325cc4589d2b60952eca513256488ada56c5591d29a5cc14226e9c8792548491d13a9e8a291628a1061cc9523a50444881113264444ab2f42f49f23408b2bc4fabe388d5a420654f45d9912c652c5089f0e6274a09132cc112578b312a5349189114217a5888f13a18c388ab3a44bc770a08bb234f51210932425993f25e2644f84995e32c2c48110623c4e8411ea284c10398b34dd490afa6e8684dc7f196434cd24a12a4f44e8872061b42f88b0d623c3989913e3044dc4dc8f0bb1669e8b4921272a285d91a27c2543a95e11a4e9620812ec4c8c120c58cab09c9591166589f24a388598589ea668494a5048a4a4f4478c158477095161524669392223a4608715f42ed0d14509f166624a2a1a484879412ce1fc5dc89a964ec27d4708315e2cd2514b5240c2b0a6e1112ad3d2f5351131021dca489d28a5b4a39372a615e32c50a7a224c903993e27e2acb32262a613eb08791d25285292532c4fd730bd264294f507933427cc90791922f43f8cb1d25053d0659664e85591e19213e8688912a24a7492327a44c298bb0c63d46589d11e6085e49ea821829c8792b648454ce91ea27c559629383282b99208921aa994d25e23c8e85d0d22344a8592e21dc930bd14423c610ea2723d94119618c4388105844849354c9ea6e60cb192310e1ec4189114144c4092520611e298478ee24e4e94a1761ec478af2844e43c932304c5)))
(br 137
(k 9 30 0x5045e8870922444493312a9ca1a1944e4a5314b490909117a39c428772cc4e561091ac2a28afa221cc24c629022c64e859a323b41269c8af10d0f62243f919092b188d15f3b44644591e1ce244752fe1372cc5e87f2a64351d0e6274c10bd0c598a5993210d314a11413340e28c95713a4f4af84e48ea3257c3d87322248cc10cd27e56cab8ea2323e83887f25ca989aaf617ab688d1425889b9092d220cab9610ee1f45e94514264841a4e14a26e6484907d2f4868739662844dcb10af5141f43899a274409522ba11246464a8a434102a28c51455e4a595721a5b44fca5899a8255c9c90d564505ab24a8e89b8c14f421a5049fa72c185e458992b089c8b30f62c48694228a27252cae90d24ebc9092c23f8bf9892d6444c690930648c979272d255c9295d26a116504ac8c14e4750733b44dc8e9112c228462aca0ee4e83bab65b8648514c907d3569c87aaa64cccc9622224e90d0b126a408258c926461c474af0f25d44e91a0e24b85296626e162648b30ea57c8e87721a5043248110a2244e97f2e2264469592a66082a5712ba4648490d182274c507b49c264ed1271022cc564a9284cb1625153910a224418512a64244243a967184ac8c507e12c379410a51da3b86d0c12cc0b22c5412321e444895192184d48c1060ace4746491e3142b926182be8478479628882c4570752944693d0b25845e82b8ee488439411225483e88511a2a43a86089c843a8a5891125415c910871522bc6b18a19854a4a0549da478b31925081dca523a2bc628a91625b88e9251592dc2854118a4d42cd111093b4304650b74642848f0a1324126b389527e1d4d899d1522dc585111425890226a584478a29392842723b8ed2a4598608ca5a44e511434bb)
(br 101
(br 118
(k 7 23 0x951121c49e939206272458770961022325893e1d44192509513e57843a8e13a868970832642c52704691e5288c89c91a4244e91110a1dc608a524e4948688912e2c89c8c913e274849110e2534a49251f4242469421624dc869450ee2bc4b8830ea1943e88513a264bf953142294b3)
(k 9 26 0x13923c2924d50f14d4743a862a7223a2784bd392a5370af3d45850901e46515e214248908ae0b230a6e5d8b09d2176484b0939116356ad9091612bd710b31cc2cc9d04984e98a4ecd8a6e176a48a4ab62723189ca6a3d497961212a0852d412664e484a7a0974942726291e50854cbb2b24e4a08a9125275271352be1024688313e5ec93a8a1760bb49d25444232909331192045bd0318d2e2a29230818bb46427d215fc514711190bf8b247a721760c115e8ca8a4688c8c393356c3e8a12ce62cbd8b0abe3384e49f03795f4649eafeb988c89d3a41bc4e8ea26a5854708f0a952490a1e1191bc5089913a0954648b1521cc24c8c9761262729991e2cc164748af4d42769aa1e9b8a293d3162cd270504a2926264b28b5a669b94b18249c5790347427c2349b8c10e68e88113948ca3857976272c295b2c249c38875222a99624344941c462a1a2841ac6313349c4e55313d474434a98e627a3057f13d5142958b13d3d46149091d0e21e44296112a2844850f2fe3053709e87723c254730a61821d4650af5847a87911618c4d45913d27c3591a175356265392a64345994528227c8ea922c20ea23c499828c88c9370ce1b45796d2a649c46875127474b108b08f3055b1350b34f486953266514ad937292424629190935049d30c54c5791d484c52223044289913e284588484b9a6e5488493a0ca11840aae26e14262a7a07224a3294713e57c4d58313d2a48189eaa62046311e4593d0a51e44288310e2ec4b8af13e264508632d20832944f8b1584849115b414a9b8b114227cab831a4a275851d727aa285885527a3984e4a926a5b4889091c4274608b128e2045493328a938284328951321b44b98a5144e871182444ab83b95e4484745791e27c2bc4783b8aa11ca909325c24c730b12741495144e8a91164dcb1164274c50b991e6045d8c510a25d61464c9))
(br 89
(br 185
(k 9 28 0x16f21a9a89a8735849e89ca6e5fc49527137474126294868ce4449c96e27a1dc4f535242504af87f2924f824d3743c49d5305896114b4e53513949cbf8c3a7627a999211354dc264939371dc1323b89ca226acb498d2665fcb293b58c54c93a3a26a7a84f49f0ee2c69b8878ca4849c96e6184449127a4243993b13b0fe589370ee49c8e8b70ba8c89a892a96444ac94128e4ecbf85889d4f4ab13a434a095d2722c22098b0aa26458a4e4242b293a3a4844e45ba660ca09513a4fa7a6442e98b59c11d49d3d272276928e62965642c29ea4e4849cb1226629aadabe0aa2c69a9092427a88e93509f3a48109a858a72a58b188f5044e852d69534af81ca2224aad888afa424908589394f40b752ca6ade102b49114ec2724fac22ba93a3221a4e4a3aa627e484bc9091194cc819533362bebf93b2b6272b18bfa8e16ea5886a1e27a9aa6e608a910d26e5042a49116d26a528559ea07f244c314215258886a2224a43d530a511d2ad270770b14d49f1371eaaf8b483989a9225595f16e21486807c9127458d5b0915f49087709d4dc93a326680e42543393b2661f4a50f21d42441b04e24c3886f2823044091e14a30ce70a95944c89297a13d2445e89ca8228e4e5210bd204565651393042724883d2ba58d614dc12a6196f26a4e43789e95249d190b29412b65c42651d28e4653727a5b88c94116e2648492727427e43ca39220ee9c824c9c9228c93309327454c329332e23884aa4e3025485e8de24e4cc990812dc464c1434c5)
(br 179
(k 9 31 0xc51414e4b2a6e0bb6153532a6ec9794506557c4d49295f5241ddab15351c4d5831355a44dc9c9353a44e5330999351dd6d1412be0ee9aab62c24d5971611331dca495b05e5a4a98c532ed485853544413a18a504a52b64ec609862ec7694509d2c499849222284738a391d2dc504bd0b71cc43c478735b42dc9f01fd3957c274c522261c849331c423d250a39825589b97d14151d354f42829e8812a430c51d2124a4f4484c123a26a5d9332a62a4f509d21e36258487a7a16e9c84e8c13a4294f549c17c5947f23a39cb19492b6182339225142449f12a23c4b88b2ac244c308158439c770914f4b88791760bb204154910f2634b888b0e230c6691d0654e4b289a8e62e2b589ca7a1023a8b1a2228a939621394f5370553b4204b70cd08f2ec5b9371f42224bc9d89524e22cab11d30c5b93727a2ec909491da5c4850bb0fe25c2e8831da2ac4ec8b2a4304549271222dcc501a4c369cde8ed10224c8494516e3045045854b2de524a293e1823b93727a5946292727519)
(k 9 25 0x2a69e91117a3a5612de24e5594d1025c45855f1525b4206b19472e23a53514b27ea081b4a088317624ec593d1895bd252a65b4af8ac98ac28b190f176584939ea14b5844d53d0ca2a4af93f09d27e2ecbf9ea276398ab2a6a48618e92c633452c979561d24095311123cc8b2e27a2ec93a6642431a9ea8a24e16319a26473a6a2dd11302644ae8a136e54c49d4531a26a5145852551cb88a6a662664d54921e86827d6116e2bea98ab32265c589451865c52109f0e72c25345a53b2921ce9f89db2a2a4434cd58c978c590d2de424b082e8850e240c848e92ca575695c44bc4e8ee29620ca087f2925345c52f1355143b8b1276618868ca98662884b1a26a9e8978e70b787758d4b35e1cc54a4a25e7686096e48493a320962ba8c96f28a534ac95b2e243ca387f26a2325d8bd0bd5849794b0a51972425e8b192216eb09391334644e8a10812323a4294911da2642dd1d2a477032afeaf82eca954c1028c88e9192dc879472be272a99820d654cad89923a6f42e90d2664e49121a39c6084911e1bc5742a87f19a43c8116e11c4b89d1522c24c89c94a14a908608a513225c5d1dc1ce8c8e92120ae528bd0e21ce4e44a97f0ca264c121e6844e5416ac9c9892c65b4770ba4349a95b2b202c2945e81f1325051d2120745d88ea423568c81dc933041dc61a1e23a2f4a096ec28a99412be4d419a8e0aca1a498690ba6745486f0fa4844089712a2dc4c8bd14a5b42644cd412b256c868711824258510f272b0890a8e2098a28e24c4a8a391d0b74e4b11472ec304ed1ce189304ab2da16e5e83f94a27e52ca390f4d42143f94214254824c1e4a526a5ac99922254b684897a1bc7385d16e304c515b2a64cd414f537)))
(k 9 32 0x1533145727a234338850c508b2a44a82b853244504990c32348683a98257884ab618a5043e92111a4985794243c408648592c6184b08891220ba548a106519c11a508509da3245e87d122294811214d49182e8a91ac1fc3b135304428244c146430c5e8e7192214a0881142249761421f47313904594a468528e60a51ccb08bb224204a90811d4204931613242a4711824344cc39939109204b9963132176a083325e3a44bcc92841f42856343c2849c8c123a2f4a096b0c6324b18a51325796e15e2725eca51023b49706296e324a98e70c622ca08971824e815e2c4909764cca095218c4cc2a5390a93242542ce4997605ca5ac68c8848579525089e8760472ec908e90fed18e713a264528a98895cc1525d88d0932c44883b2e61245089d13239c52abe43404f1625951920439c9513a264c105313324ca09731822744c8e714a18c77054926294c50a91da5943f89d133314b993b2c2504ad8b12c63580ee6495e4b808664952668a99161769a8154b11cc305030488b99160eca594a22d392ca0e42e9412665fc469030a225cc519a1c4c48a089292224a648510c94845b51d1dc324bb0774644849303587912a234c515e1cc3895f1d222ca10508913150d052a82434389612642945910f2742244a899142294ab0ab3044fc4987311611a5285daca588314af13a2443181504e0e42e9a53121942bce719a264558da2c21629e8771929a98647947)))))))
(br 118
(br 132
(k 9 31 0x44c5994d18220444c508bd31635d450af52466c6b96e2be2b8a90cb2222ec6b87b16656cc48912744e4c70cb48c44c8f145554628ab28e38c26d21044c9f2a61ec4896538c2dc5d9ae25e3b8830b730435cab15e56c6584f8992c651c304304cb2ec578649ae13a55cb70cb38c324c715b2a61266b9560c92ec4a8b75b427c198198e357c32c9309320c4b8b695628ea488717631a738b727a569360b712e28a4f85757cb98af18e56c658771565e831cb296e5987189929255c9787b10e2ec508719922dc5e98a988629214ec26c136609761321c622ca283193224d5f31c242638e22a60ea639561ae264738895b424c5d99603894507251cad2724f4ae89512215a608a119d2ec5d4ab26c285770ae4ecc90609563d86483124631c23431d6d48427a648c72aca487b11215a2ec63a722768789c922264a90cb1222acb88af29431cb305d9132a46b97a0e62349793b13a31c718ce9925b85285485289340d393560c751d211711640912344b8951529c9212da2aa49966152ce89ea7643c6b8b08c12ec4845997a112658608b79224c8b0a9217b244af9ab2f251ca49550f62653109c8bd2b638c389224f44a89912e27a5499209323c484a51324c44a86d17a4bca10469c65b98a9b856a6e2ccc89810e660c71965246524658931834ecc70ad55ca5891aba5649c8850e72ec908484c72724685592a12a5784991209c9664844a88711e55c913144dc6396e11a38c4f863a46594978245714e4b39131632dca91314f42fe9886ba7213eb089fb022fead8389962ee9b8a68c226e9089fab21711dd4b093296ca85792f4ec4c53d32519)
(br 144
(k 9 29 0x28e534c118e25451cbd15935c9d9451565243f8b70bb38c35d3f0793149c861c9b0ca2446385712735c978a39c624e9f85e8fe2ec6281dce31821266b96e648195532bc24c4f8812922bca293f1562d29a8b72da59a620d631c9795208e4488d0c506399604a598a93045e8a50af1526488914d26a4ec9f94714abd859afe18ec48a488f2842cca98e60a92ccab0b32dc2a6c484f8f65ec4d4bd0a92dc5ec9111a2cc448cb13f166629c6153304548b72fe59c204a11564fcc1a4e2b22f66489117a4ec4196f18e4d45b9ae92892863a4e8884bc9b0c524e57c5089aad24fc1e4bd0a691665933332524665791660f29c84795e0cb534c10e3292a28329391b5311122a4b127e6395929656c1896133261c4b8ab2e227c31c9b2ce19c2ecd709f214458771122b427e60c624a69352eead93138c938b3a5e52c292429ae1c656c8b12216e2acac8ad11631cbba766482b25489f38c790b31c67a8629ce16213e2b54927652c638b332c35c6595e8c85485d98a5c43a94715a35c4586293625c6585987319652859a7219644828e5e9c65b8478bd2bc35cab17506d5e45d54909b514c2826d495b4272a99222da3083996e18a5496210f2a5351390f22a42855923413b5d49f9622dc35cc51565649ca322724fc4e4e71ea6ac5e98728e0f25698e0f208f15c4995e18c398b11192ac23c970ab38c2ac7f18931c314d708f292af8c488c8652c4cb15b0ab15e32c5daa615e9994513952424c5d5331fc9b14b4d42a4b70af15b5d454d4b206524d0a5e0772ee2b48b17625c63881872292558a116d2a41ccbd0e31fc5b83ba5eb78316bdaa6a39921032bc564c50af324588810af1360ca5d8ad32c23ca107b2a42b4c709b14224c548af88d244b30649525585997a1662c4b730537)
(br 96
(k 9 36 0x166348a923c4387b0ca06932d450e21d42c8790b31cc5b8399621625e81cccb2b44f46592531c514939320e64345e85887257c4c92f3124889295626c8697312223c419ad0624fc999592641964ca4e2f4238550721143897105693623c5ba7224e4084ca6a0694e47f09912431c4c98a0da1d453527127514919571392ecb88ad1390c49a84f97a4ec4e50315b28e5ccab87958c2cc508b12c62ec568810472f43887f26a349595e44d4938b71653114514558c9a8369450a64f555176634b885915a898898515352f64d827d570b239c63a4e1622cc391451fc558bd2722662c449858af657cb788d296102a2899a2665c9e98513908526d0d17a6584c4b32ea2ea9298927a2f44e98d10a56d610be96531a4ec9fa625ec3b8f52b6102bf90f29a564aa840a4e2622c98517a234990b12722cc8787513a2acac87b11a5b8a2952b489785953d32c4c9a12e2674aa9612b2ae86291207727c4184c85dad24d8a69421324e826d312cc4c5590b3574448488b11129c898b122be13647a7a24e564ae859a724684d8a991e5786050d2725b89e9135bc2cc4493924a558658b731d1113514519626c9389fb826b44d5031574cc20c4c8c71565a45b97a16ec69394c43f8a932426426c31c930af1264886f05998a2a4570599991361fc919332625c43c8890762a4c50489661c8ee09e398928e70e65d86284f0b2658548750772ec7b0738da28a2455d1942ccab01b49b4c42383b98a164a28a95ec2beb987b2c61643887f33a224558a90d2868b196e0b72ccbd4e49aa6e04fa1a2b452ca90ad31c564bb95626a9d8494bb906bd862899893245531331cc2c6bda8a1454dcd497d2c659d894e41969babe28507)
(k 9 35 0x1a45684509a1543e96327e1944b87f1761b44a86b96607f16223c2597f2a638c9b93d083b22302a49792a45688913d57d390815146049d1355842044d90a1625b9130ab95b4d45a54910a5b4e09ad12a15f19c4e8fe6353105495324a664558892c29c97b26a1b4b68ad16e2144e94928a575591030489c62c4ad90728a558c71ae4ec5696d16e61c658e22269399202dd3124ea28af0926942a99931a32c9b89b8c25648395524a5d49a95d3244889a9671c6434578c89521dc44898a4e2cc658b74e4bd0718244b99929b8d71961c65984892a15e4487111a264528b729231c86a726286bae24f4999a924a5e4ba96132a56ca696d2b2272c08b8a6213a4a848a964eca49921c43248109131c56873827e9a90226ad89371764bcc893d33a234a6849272ae8ad09307388311e0f83131c5689cb222ae648baa765947a92215a4589c8c50f652cca88d0e25883248f1664344f8ad2bc55c9d071684a906488d29235d812c2152628430ac98e4e8af3424c4589320a59521a5bd1ce4ec5689921a31c9b97d0c91c4b094d2625246109eae212212c9f992224851391625b8c893949c081604c715a4c44484e90ab48589968c835c598a520e4fd3913d24a2244c91a2ac5789b102524534cb1631228c8b72da215111810b11c515f2c61949f99924e35cb14c43f8bb2ea49483883a6a2440fa32c9a94924a41c9f131254bd0589966281944796241c208912bc4684dcb12244c462a3204a99269436a623322ca5e9625349a9750bd41c990950fa2344488f13624e6591920e2bd110d729427a6489b962104d48a52a53904ca22204b8a1a1924e8851e43242ae1524fd3d1375b456c61324659071662f4ba8a2962a492711a49462879122434a1))))
(br 113
(br 132
(br 100
(k 8 29 0xbb979306574b689d2b23069f95b28a8c89d93e306569532aa2a65091127a09e952ab92312e4ecb484d95a1dc4f42ac9d1360e2db8990a92b42a55f09a1d5530634a9a7a2a64e9521343a96932c122549762042a4d50a96347789b2f643c9191911e4fcaf855142ab87f1222045c44e4a92ac268b89765b49f09e9965d4b190313a2649f93b1426b46a98a27a2a4b70ab15a2dcc30b727e315214c41649e8409de5841f89e96e2629d898a1e27a5d95909f53432ea999912a5fc6aa724846295d51c5282549c8a50b25149fa7a8e82b47f3024ec3e8499de26c0d540c7d1215549e83096d6746844c8c3284ab0ee0ca6284d976272624bb99927a2848c89d23a2945d8528de5bc6186532c5b4508d52dd37)
(k 9 33 0xc52942dd4118a1ec3498e1dc14a5090f524b884a8f524416e244c75cc2850310a1424e8489161f42ec5b9360692942b95b0e222c4b89322431c4888d1424c83d4b75142dcad1029b89b8c527a25c408890b73bc5688f27221d3b09b98d34a62848ae223438881136604c79732ca40c428449262b51d04698e444428f510225454a422822742a4bb4643bc9b9993121ccb28650c7504b68811ea2728c91124256cb30770a0b1a594a399731cb8939336988ab04ecad3bcbd8952f24fc9895f18a48c5b9810ee1c4262778850c21c4cb86d0e654c3c8ee244b99412b622d370b724ca1048a76c689709ca622729b96d16e2343998d2f25985991d0914e42585d13126e569232644c55705d8a14c51105985d96e444779574c56504e9de4c4ab93f246558275312b21764dcb72be5749197112a2fe444bc91209d4c5490f2222909ea2921374ec475a55bca695f16f4e4278bc8a15ec4dd531391235255527e56cab911294485830ccac2504ae8c8a926847a862b021de9d9572222dd3d13b2b64dc4e8850e255c918830852ec55921464c30988a993a4e4ab93f2be6189896e1ea4493d1311fc54898a4626c8984c4c346460ca50b751c3bd1d27c242504629192dc89923156594ab91d2725842b53113656c4882829d94913a54860549204465612e2214246a49221228e8b0a7259409d21c408ab0fe27cb29522b45b8b34c43d5132ec1222b5231712dc599860de2b4b5932272889aa18a0a09713149e8751329c9610ce26c2a4bb1029b88315a27c8e9692ae624b6921262464cb))
(br 100
(br 144
(k 9 26 0x29211630cc54dc22d3915b3bc4dc928c513e1629897f222a38ad9472dc4c462a9a1629a8ada8a1875bd2f12308e86551c9c84b0ee9b8bd38a6bc2f5253564bcb68ce0792dc2dc9714223c488b695217ad297b4ec26e42a662765ec9c94709ca4acc94526a48d8304e4b112a494524ad17a4d4548f2838ad92f1454dc99a324993929a564b49530ee2b456d890ea5ec449810fa6bc5b836854a629d83ea6e23283849aaa1625085b97a276928318931361425b98a2624ec62a6a9f826d3712e27c3bd0708f4946385b94926e428589954c43bc26cbb1342dc3a8fe10a1f4d0a32033862448b12a64444db6a13e3541e4bb0fa6d4d083392620c3b87f0ea31c4292208f2aa6055b1113bc2454935e0854cc88ada17f3bd6f0ef2b43bcb72065582ac498ad9361dcef27e25c658c70b140c390850da4e4839612ba564b597b28a51c4ec6d4ef224b798329254c2c48b27e508bd0ad2624653504d88b32c1f48f1952a6554ae8290b2534488871164995203515258841096084188830ce1d4448970fe2dc5d822c6d2a630c4d8870ea5346a95928430c9131575)
(br 156
(k 9 33 0xab0e65543e883186254b596323c9886b0c216c929550fa4dc8995322c4f53f0449624982aabe0622ea3392e2644d855a062923f8771110ee524bb07f136508c70339de5e82a94a01b55358c40c1f8fa13154ccb08b5a4b110628423c4b0fe0c43b8b5852996664c088328a9e89e8389961558d0a12c62445d865962294c68c203891e284aa9561dc2625093e1f53f09f8c226c4b9990fe1f4bc97513e21cc72a42a43885291e1bc1fca116222c8184799932c438194a923a254479261524b83f97a2640ee6593619cc51790a52d258a6a27e284ba96e15608f27c4b8ad0ea2240e95f0721c422cc32a65882249f1862a8779421425289aa7e12222c448a126c4fcc70ee09b2c4a93345c458cef12240cbd98d0ee1b44a8658aa962548548fe31c126b198618e224bd08f04f9265549b12a224818bd12230d3f0714d432c5898a14a2442b8ef1525d81dd311494449e95531a15758c88ae227a3996e0bd4fc22d4703f6bc488a99575e41b5831351cc87ac21de524488c519640cb884526a25cac84d4550fe104488313025c4c69110fa528c71322f440cad0bb26a548584552dd990839115e49d9133822b4b888e9122f42c531155292488b7ac2111262bcb1a222c18bca6a16f1f53f07d10454d2506d0c52f45493516e4c4711252c2ac8929110b14c42c50751c1c46344d18a244995d479)
(br 102
(k 8 22 0x9b40c9d24cb131a9b89309a4d8a991e9888ca662061f8a6858a76348275310ad2c4d08819360fe9982e8c213f23c915242a49713313e0fe4998611640c998b615a2748514522425c7713726226c4f9420ea2742748f1422a4a28890eeac8a286104993e1a4c1923274268750e230c8c89131c52438881162ae84f858a664949795307926c368851221fc4c89312e1c4618a10ee31d111110b15142a5032b2528b688898d28a2b4a396d0ea9889294a4dd0f)
(k 9 33 0x4949d0fa084c68878ad29a2095d2f66445ec55c9d0fa534aca7e25ebc881342b48b88a227e388b898a2324c4b12a450848ac21194cc92a22149092aae224cb9c534260c489712225856920e44c9d26e474c6858911465b10b12ba818508ce0888ca224338813226a442858a7e5c49a96132a0a94647d2da5655d23acc827e4943899127a5e55712222c8789999640c6295268443d111422b23389e9192264948e96d26e554c893f2b2cc888ac22f44912310713f464a49554cc508c526e1d4388b113f15c524d52a627e13127c9d2f61cc6587109a1d45e8672c256488ad226287898a06475810b10e21629d9673122629989f9aa5dc4fd2f12232ca99132aa41c5e5252f6564a69a105b88524a5e4ca94d464535712c2292658bd27640ca39550e2284a9899a22ae89aa1e4757502386b444b090f10a2223e9952da54c509912b22a8588c212a2a4276b092f2665d49f83296130655c9d2b62c29a860cadac28c8999372ae4d4b892f2a54909d152c08b0a261622665095b11e4646597935e554aba7a04b2de31abcaae13cb68bd0220941a82f46053f0fe549612e29e854ac60fa58a620c4949164e29712be2f5311812929e898b624ec525331121848eaa613f1792de51c9eaae32c1083b0de9889209d4c45253d11229258ad213f07d19629432962284c18bd2a44a95d2e25a4b08b8872224710af9375244eab2a283880929893a5243f8250a90e4388312e26043093d0ab8bd11e3029ea6248c9b9354fc1943b0651bc54c8b1192254513119c4cc8ca220392745d9752da2f4c091143c2f4a48a92321842687510244485111035a921c4428c54649105490a2b4bf89912a584cc8890c2574409111223158d0614746d0a4a6234e0964f93a1622c8bd13140cbd8988b9a66704aa892a1ebc89ab022be3889890f4f42749293d3066657134218479))))
(br 136
(k 9 29 0x599220488553bcc30976043a89b07957cbd8430c21c41e4b712a246459354e4b110a1864ec4c44888b4e43f861a1e234b695f2665083bc18cab1192cc9798651ca994d0fa554409892f626caf8a124a4ec9a93a26a26a9085893a1eab6890a6613a8c98712e658cb8988c32be5749ea72214458812425b49a91931c30c32c44d354e42449e97b1365a44696d1021543088531c9294a2264c455a060912ca5588c966a48f29c87d1220fa3395328e26a8383caae664c388c8632744d48117922c918b1836a324d53108f56c26c6588f1354650304f96333261c3385b15748c4ba322cd7f1391162aeb198712e89822d392623888d0a492f4d50f2c42da5893328426626aa492331a22cbf8999232a626cb58a50e26043ca722c68988d12f40c839625655f09131c22d213340e24493127a20c3e8390c216e0d51e41546116627cac8fe2543884d30a3869e95d0da508ab0a10c232c5999d12a2249916f27a5892113122c8196d02a8f29a88530e234bd)
(br 82
(k 0 0 0x0)
(br 72
(k 8 30 0x315490c524c5496b27e43ca38810925744684d1ea40c4d8ba84f8ce2a44583698613ea388133424c24ca381a2342043504228e249662d24f5610b32d25e8ad09f354354bb2c4508c72b20934e42de9c8ca96261866ad21864b84095a27c2ec9b0e21fc6a8b4956162468624b685f22c3b8951aa20c4784f88f29a2146a8a10ee9f8b31de2b44b89b1761666295214918a56cb109330cbe95946427e628ad3421e44589b23263a420672cc2c4ab24a1c44290d1421bcab93313e12c2e8810cd51cd097d15a2ec5a4bd18e2d26a8baa1e565630b2a6212cb488d10626ca384d19a0d2558811ea28e4f8850ee13e8190f0a92f46a8ad18e4c831d1911930c9d)
(br 140
(k 8 35 0x66956093049aae4583392e0e21bd030931b4998c3a426545ac8d149184cd06192640c659610cd1c46d49927ad088e903292574270b30e43340ef24d7f4e45988d27a2a89c98a5ccbc9310b6185391ea5944593d07240cb586f18a131334b6966126ad96113932c999211e432d8f09f95729a21c9086709f0d44599a2acbc8c327a4c4308c548c27cb488f23a1cc618b319622c335950aa4f446a8a1693349d0ab8f25d9622422ec9513924227cb718e095132a28610f25c48e8c50d240c2ec5b8ab29a604989452829c8711122343b8c33542749d88927e1d4b18b31aa3145591d20432c851692425242ec48432d2310255cc797d5fc819352e2ba88b0ba9352c54509f264334354bb2744b85d9392acac85d13112c4e48189710a1dcac893096b185d8772dc1025d8239231565649f0be2dc8693d4fc2541f49d31c1aa5d9661412ecc52a4242314638cb2a483)
(k 9 30 0x4f9692a42724995b28e27c9a93320612357cbd81aa6aa2881ada2ea4084d90e1bc3399613e558549aa1aa598ef04e9de2ec5e98613a2a4b707a96e4b84b8a12ea2dc338a90bd264c50a109723a4ba721f4c510623cd593527e18a40c499361cc2ec951162342ec890bb2b4b489f15612e18aa48b11232b6458ab15a14222c8d0795f43d53530c09b0b243c9181646f4dc8b0aaad29a84991a5899615a2ec5989f156224b68fe1871169b8512620e43885d98a18a9f85ba7218a2a81e4c51262b44f8732c41e5352d226a4e4998bb292839252f40661147931c1de0f24d94929a1cc30c612c46a89718e1c43f88d17a3482ec2e8815d4b897f1122cc4d86915a43c30c7528e27d5909f11661c8783d07215455422c27d754c44488d0b141c928bb26e1dccb07d14243c4992530e4384592512c2ec4798a25c314d508b4fc1aa6296608b162658c225e27e5d90313625c459330c2418c38b313e568184bd07b2242a96e1062ece496d2aa6d4c689f0933143153f15a6385e84593e2465888f1662ecab2a52106188d1493544989f0d232c5583c97abc93f31a1342dc5589f0bb30c8e8f524a18c3f8879de1a44a89b224850ad0bd8a99de989a10aaa62a398f0722a64089889f5b454d5f15350427dc107924c9a8670499364849c8892b414951c1e57114703527c598ad2929a93324213e4083c8e22ea264590a94e426424d393bd3113541d69139292242778612768e83c8a12061122651d0ce628b693f1122a57f1476541d48d2c404f95a1c4ce9891321543986d12e3bc6183096b2a4a696212c2c4c514710a534b98a12cc2c5230ee98890a6e1624490d24a4e4a9a1e564cd)))))))
(br 98
(br 173
(k 9 32 0x2825997f2ae52ce7142182588ef20eb18609d232c5e8c316e09d9d2b0a8e4941228c8cb1d42cc838b724a284bc8a933428eae8cd55411920e488a10d2126548348ca54c4794b3045e8a51865e4bb11949c1424ec3a5250912ea9998249c818a51862f5590b735c878604bb1422c4c90928a13024ecb28c7574778929d22c49a95352426424c4c95912a1942449b3049e89718e464464a911927a32c8311321c6b82c64095927a55cc123219489927266284a496e16654cab8a111e5d87493a292618bd1929884ec4c44c891232738c716e51c509822f4818c3292324d50324bb12e12e4982b94aa9941089234149294c909221c418bd12e32cc31272a611e6185329258854ccb1945fc285372dc4c45b9331062ec489821625e4d50911828c83547916e2948c8509266385b88c962524b30658552325dc9a92f1754dc9f9920ba9261c5371025285da6624441881877232598489aa14a638a98bb12c2ec890bb21c60952908528c70c310f2c6528c929612259a6e26e749793225c4b2852a925d4ac861a32282899551823541769f8b31860ee5fc97ac61522e84c93632c32d571829885d83245da6e548479660ef244c306511e504890c328426c5991a1313557f13731c60a42848a091919655c3a88321e244ac949119574618a517a2850d)
(br 134
(k 6 23 0x48a8e21d392bcc097524e4fcab9612ca5b89d13329655d190b7264204cd119624c111326e494839613124655d1230ee4645095232cac8c31ce2945e949)
(br 178
(k 9 26 0x23223a244878a48ba95d24d3708f48ca3a721b440962504668d72b20d76ac5782bc6109655c9387e1dcba93d1d211e26d0f2fa585311370af0ee988490da20c6b97a02446ba625888d112574a0a726a84e51931c1d291919302504ae90703293f4e40ce588f2254930da1743a4bd30c204bb0b119a2f4579411aa574b703a5372fa4949195320655c938bb3426c4b893f1aa43d5d2740b34642cd311121966b94123c2725893b0ee2a44f5811020b1464a99332fa51d1d0b34c433259ab2266565414dc4c46598331e5041454726c204bb09335e2bcb704dc819ce8c8d72742cc8c86b93a9282ccb13bc11e5889b41c2dc245193024949e87720e194548831365f4ac89d3a41629b8134b14c49293d14d4644d8bb0921765b8ba8ca1021885893131241c928892323682dd751d24e852d755056100694946d2621664a95e2644483d9520ba7385796e9c84a8b311e48c4493b2622045489d2ec35c98a3255c63d4120e6a88d5ccbf96f0ce1d43d9372aa14c3f84b24a4f44e8d517f24c5b86910e07b2dc9b1ae41cc73043041b4c71aa3bc6689d0bb2a4839131865245e88128457c2be5e85e9ae2dc244c124643cba9574c4ae9590a096e8c85b923226a58b98d551c1322a450a622dd490b73a41ae639412ce23c8c9032e652c1ea7a0a14e4cb0d50b3464c317313132ca386a9632fe8ca760774c4ef03d47509)
(br 158
(br 132
(k 8 31 0x9b89309e60cb395f3625bc9f8751062448795528e52cab93b0f61c4648c32840bb1dc9c8a4966186b9a6e604ab9030910925e852996302aa859a8e20c4d8528bd3242bca10a531c40c9c88913a60cd7584295910e950417aab90f27e194aa87b2822cc578c34c424ca494b2aa2ec508548a128252d8118144c254c38b32be20c8994b32c26e48865282614299872d63a53b09ba728184daae35c8f0989928c8b08b094a694a58bd1d231cc08a91895049fa3a1132ae50939192474618892dc25e4ec3b93a2ccc1)
(k 9 32 0x1e418620e528294af1922548f0929c89b11a2723292239c5e8b71490c9232246294648e72ee185370a52e223d1d08e8aa3c8c491d6a4a38b719912493832b029c962040ca523a588bd0e20cac09bd1ce9c9876841ae1ae3bcc08952bcab8931962cc389031ce9cb221912a45d8751862446449521e9885485534a4c4738bd16e66457afa0f20690d29b99244c8392f0ca21c468525712c425e64b4235c5d89b95255d3908f4942a5912441731969b8b12ae9c8e21929889b1ce3025e8b71b44645b98e0c915e1ec9788d1862949b8bd16e39cd49270aa9c9421790b15ac4d8b32aa5746859908f48ca381a5132662cc548872d654c2eab20638da498570f62cc24ca95f53927618e4dc5084dc638da49846ab212a8c8d7122162598e9136575810921222a44d8ca2ec2cc4d8af1122c4b7304122748952b21232bc23cc118652cab864896182c18a48fe0af574be8ca1922c4970c92ec4d8499311532d6749662922541894a1814dc98a0611e574e70792f45b85e98e9c8588a50aa508244e961d611230244988ea1134c4a912a5244695e31c5d9a9302064952254af634739030a92cc5e8b71420779371a458952254598b70ea224164151220aa1888d142142ae9829c9aa1033a4a488b18e354598cb1521c4308d49422dc739312740322b2ae9822bca38a58d25b48e899a62524748c317a2941d4b112222d41))
(br 153
(k 9 26 0x738e91321c4a69532464d41861e4e90194932a651d672b21223aa6e2de4c5a90b11869d84dc8994132e4d44692723ca517a2ec5ba7211e9f89b88e966232619352b239ca38a516e6684c5375f42cc6587111e25cc288d0ce2ec838b71362942dc7931c2a4989aa1711d2ae8750ce2f46a8b723a408294e927450837840898a3244c4e559083174a39660d54643b8962b232c7b0599aa31c9b059a725fca389b1222626384b25e18ea989d24c465070b31412b28c9312265d8488813a42324794d2fa11eac89c9591026059711931c939554741854e4e728e26c5d8b898e9a811249a6e2846a93b13a5b8578899aa4c4ef30452415341c18c5889b2e62f4448711269b95e2846ad3104920e232328a51624bc8187f12e20c4c8a112a61832a2611e2a4cb4e45b9920b1153122464738bb41cbf96d0ef524324cb37a6ac6091d0ce478bd16e26c2d68c88ca0e6a82f57531c31c8c87712e2847789b192988649592a65b49d8bd2d61944094710657ca49312469f9732ccb88971820ca5788d0761044a85894b4644e4ef0b323a408528751dc2bcbd08f2ec618328a53022f4b70b723223cc907927e2a4609551922484e51919248c779aa20624c40cc328e5fc388b710332c2093f12a3046a9422ea6383f97333a39c5e97911232c2bca93261aa609191552c4465410c95b466a0e0b12ccb69552e25642385d12a31c6a8a10ee2045d85ccc16f41e4a50af2a42c4cb1031962dcc91814fc9b4dd21)
(k 9 24 0x54c4093f1665049a8cd0589632aebc9491324e4418a9a1215e284488a9ac613291957354194ef0813a45cca915333421220c549aa15c319031262f44b8bb325310a924e31cab96d2ce43caa9972964e4ae99610244835d31166334939351824e8354ef16631c658bd0d51523bc598b7192908409123a43049d19a18e204274e929525059ac25cc652ba5c44a941356061424bd1426f45cd492a69c83293a1822e863857a12bd8104c1192658658489665485899a1265fc819530812cc48c8d0b315ea48cb0b125c6084e5612125c4929352aa166ac882122549414841622a49d8af4847485793b3043256321e1268487f1533bc126b996e27432cb6a063544b91223a14972c575792c21268ea4232eaa92526a5b44854106624231890b425342cc6a9091765040d85d21e32d310b31024c4bf8990c652424c351425b85ed5314a15e5889d16e184c926d370122648ca2069c94d112246c58bd2da2fe8e8608b158c1aa9c96612c305594dca98e91374d44e94127e49d8513702f4608a532c9aa42499832c6182a08cd27655c7493f13a35507))))))
(br 93
(br 158
(br 132
(k 8 24 0x255472f46b8ad282988b73062cc4e8a518643c54cab0b339c2a4cb16f4ecc295d2920bd1cc5486b0f232c4d8910cb324a086493a0b25284d9421de6b88789d2dc20cc30ef1861dea99560ab35cc74bc54c4d98516620ca495d21e4fc8f0aa92235c549810d73045993f2828e82ad1d166a58c168c8c8b71521525087f36e57c68d4909335cc596b0ef0ecdd8d093b56c3589b09d97a5988c8c339c2f4649932c2658508c144c2348c8cb1ce2f42856d186182778a99361261fcb70bd2cc284a560462c9d92f50537)
(br 96
(k 9 27 0x11e13b35489a621063c893098abe51c9dade48c6186a9ce2d23554b0d72245a57116924aac8bd0a111e4ecbd8d717a51c5b8d52322b4978ef24e44d4104e8955a56103553350444d2732e48c9faba1aa1aa8c8ef2fa8889f9af1c34c46595f1de4ec3552711348c4446048f1121945091d52cb4893ac22f4c903bcf5166988a11ae2627394b1674749193b2e22321944f8a12fa174a39962f46048e99207b5ad5922626239cc988c8aeab864ac241c97a8a1451364fcaf8913324446494d4c497957296234ac9251125741e91d2c223aa0aa61de504ac95311908e9995524e48c50945262558ad9231665144495343c46423ac09450fe479ab1ea0b2738649de232599472aa4d49f8a09ae2f45097121e58537018cef0c911e5491912330c4c4b708c5085888f16e16730635cae8b75146518693823c39a6ed58a593739c41cab16b55c2f45b8c924e8982ac234440af35c598aaa26445a924e1547395735423c6a9130ea39c598cb24aa9a1e444b09a92ca20c578d508791e658910554dc3f8ad15615a3a88d0c9152aa83490f2f42a4779310cc6a49b8b257456464a4a17a6b8489251521d4b305ea8a55c878ab49c4dce715d39)
(k 8 25 0x26609b51424a4e9de554c92f6192215312da4d43f8aba4e23428a4291122416f4449d86125e4c4c929a5a435cad1aa475190ef192ac8778d52d22b4a692509295ec998306b48c2455908615732513091a625249b98e2cc525070c92f42c4cb2a40d22a43d93a354a984c44e962a28bd112294b08671311845508513712ce19270c9274d88ad085574578311ce2cc8885514a2444687f2843547908c8c88f1522322b9710c22b43a9252c222226e192778ae26c59d1912a2b4549a91e42a436886152354ab9110a92f423cc94c44640da649224946a4a91369f84c4a92dc15ed49120572a48884a1772b248854b525c48796716e224e196157435298a8a06d2c4670b129414a888c928444c8c8a149d3908c8ab26a5546b9472964e96126e54d41)))
(br 173
(br 132
(k 8 23 0x1dc2825e94d242778c913e2be478cb0cb39c4d898a924986ba8aa2abe4853131228ab697b28e504ba90f2ba09b584ae8ba866354978571de504a68e74dc1ce978870ae35d3f0ef4ec4848d54c1261fc779754c4468893766142a6ba8d529a50537554126778b19ce8c81748c95f15232d3120c1522444dc7711a7389b0fe4443989f1de3d42a69897a262aa88ca422f2a48a52cc195464b328e444508a519224ca98d71963d44fd5560c3243545ea825f4b795d2ea534ac95528a4647a94b44c08257d3722225ea485ea621de242a48a4a625b4199220826493f0ad0914dc648ae20cc3)
(br 96
(br 144
(k 6 16 0x98a624d98326649c478b08c94942a4d515633a2664da6e1623a854a761365b8a2865b1e4c51911130c0729d941332194aa98320e4ccef16b079354a28a9075464929071de4d4ac8c31562be2a5371372dcf5)
(k 9 33 0x1de2263f87725e4fc9a9570d526c4698527641c26c5b8599ea3521dcd50bd2b4559072a40966a8ab20e4d5550a95744cc8905ad33166ca9ab27658ca995d09341c4887318623497a6e26249c508b727641c5753758444d4b04d9072a448961135262a2a1a28e4cc26d3f16e39c9d87aaae3c8274635611ea226d7999282989372f224eab95d19719713654993122282ab88d4cc3d459276614a589ba0ec088398927e5ec939752964ec505355643542c42c49330630caba8a4d49785b1454dc9f8830592ac2c4b30598aa27c58d0711260c6195710e32c939ce20e55c598c326a4dc65a1a266564738ab1aa198b70ee21c89961262624bd9630e70de2dc651655fc5ad811ea1ceab84789e3660ad0cd33504ac859a7e0ca4dcaba7660d451411aa5d4751652b2b4898a5ec689998f26a5647a92f52c2dc9d8910ee1669a85989604d866998e620c4383995644c41c478831ea618ab9071062ce59ad628a44d2713b32d9b4642249892712226cc197125e5744194713b4ccaa95332e6144c53f18f52c2f4aba262ba83992056a8a3d4a0a6244c8698534a574234939131ea30d190f5136c084dd195841948c992262b892f0635972a4a396308a4ec9a8ad2ae4bc3c9132e2614b095d1a449d4b1572664895953449cb185ea2624e5981a5695044495d034a823254b147302ac8a59869282a62393b2ae4a9330731dc498478b6234778b7a9624e448989421de44cb709520c4c43b8832fa244811692ccac8989862625045351916628448a1a24a4ccbd1532aa13a599ce2824642eacca622f4468b192216641c3f823276244691251e44a9aa26a11e998a116e54cb192725e4c47a9568880cc9f09639c9b8af89b152499532ae60d0f))
(k 9 27 0x26a4ed1127e4ccb89271ea44c8693728a16929258a6211155cd290721a4dcc19256043246511a4e8325491844454116239c9d8772924d44794127412223c9d09130c58aba2cc868cb1455a435492aca16250498b1a276c088d0a294d09d124c90ce4a8489122d25684a8ad0c92042a88921a30a325643c859426c9d4c426c4fd532c44646109b2327781fcb12cc32d551814948682dc851928985e83c9aa7a89d88d1ea9b82c519574196429372964bc3b85d14a51c5b93533a624929532d2a08324b11255045053541c4c44384ea8a24cad0589924885049d5641aaa2912548618889253241924ea625643c8989525083486d1b52845584f0ca354638ad0c92f4324812d25248c861937136354b106d2cc2945b8c907aaa6093235372c426258b7a2924dc650c92f23a8830ad16e63840a3209f204a909f152d08324b11962a49285d0da2144a8ad1421d48f17909b23241cb10ea6a83985892651cac8830924482353730c790584c9034611250bd4dc25e999aa17ada8a9b0652c524830a931c54cd72760d72c48c8a115259858911137464c34fd21)))
(br 153
(br 96
(k 9 30 0x2722dce08a12b22725e87730a3d4908e71869b88331641c4e45b84b2ce4bc618612ae13632830d210962048f2fe28a4fa725949d99325e55cbf96b2ce26c3295f13e204a2aa67785893a09b166af9aa10226eaf8d544c5045988f1ea484afad215f1aa194488cb4e4b49215342be9c881302654225411066ccc88aba265a43b98b4745585585891359c4e88113603928e11c4ea0e3d5454d45144291d1b92821044f97a55c5089119731e4489d1965950d17d1ea5647791d26a1bc908c324639c4e90d1569388989c9de4dcaf9270b26481369b8b712a2f55f2d21dc1dc5b87a89b4dc3d4b10f52f43d46f0f52cc9d9de49c1de3b8a29ea23c831bb55c2f4738c932c4dc9389b2b466c5b8ad0f649d134c432e89a222ca504ae97d2d258c2d62c5670b33bc5d48f04741c198b7514484a09692c6c2841d454d49782089b9eabf8478f544c1eccb1371021365b8b313e5bcb18af1aa4e4c19692fa4d50d0739074dd592220672cd3b0739522bc2a9110594ec3bcf516711e4f85b8ee1525983255961452dad0d51752c4810cd94b2c6a292a2ce5f53517f4842b2a28f55742ce196a58e75145b8b2aba1d4afa7215e58c514551968689c8f2bc85fd6f226474868739ea2ad5710d1ea9f85953713757c5b8910ea3bc8985b858b1e49d41222324ac9211372ae9f93b4c519)
(k 9 26 0x8989b27e27ca588911a4d53715a4e4b384dd7515a7a8378cb44c152989664d4b10e731c5582c49c952838839223bc2c4b713530c2c55d14a2f43548c85893713741c6ed310b12628c8674e44c4811192741529888904d93a58a8a64854cc90910ab0cb2728c84916e58865aca1745690d18e224a90cec88635390f65dc5b8e7186234528bd2f2594448812922b4a2ab213b22624c3b8ef20e15a658c325e55c2dd394654105486a8c928239c618b72743c8ad12a8c84d0c22244887521432e4bca99a91964c419d391626498515a3d45990d28241c3c942179464435490914d45b88527e5b5110a10cb1421dc791272be5684d9120b35d4f5075142488648c61392c48d15f4fc2d65096e41c41d3509d9622cc83a321793d49a95515a32683919192354d097d1122dc5085b8c25482c4cb119324199b30c62fa558479361363a8549aa4ec23ca116e2ccaf0c320e0af29261a6e2b45493b1ea204ef10744521))
(k 9 31 0x3d44c43bc48458a62574878d764cab8aaa2249c9fad63269289b9125043553916b0ef2cd091922962423552560c302848f524a3542ccb10ef14c3046a93613664854a4213a888ae93f5b4ab89b89ba42274b49312c255c5994532c24a6586f2823546493921e55c55a4e2d21922ad3924a1ec4392159d5361c9b9112d25744dd21156224e19a11373d4af96721220cbe8a9ada60cab89cac22bac986ba4a4fc5b9275fc13154cef13655c658832ba484c18c1abe5b45b94124a4fd490b31265b49a96b2b25244d8609aa2dcc98a513a16654a1a13a2ce524928ef2da4e49327e838515671aa2ac838bda6e9d823411aa0a1211a4247aa8a12c1de9c94954c3586a9669b96929a20c354558b49de2129b86a966534259454c454ca4971302184425312d25348e883192b68a293952c4e498a1a3022a6b286b1062ccae93113a5847a9952929289caae1825ed070d724a5b4c295d2ae58486a221452cc83a7626235c2a53929255d350b71aa5046488d15252c8e93b2a62ccc59254fd6303f9212223d4ac96d13a6b82dcd7424a989b91a304648a90a932c3d52724a43523))))
(br 88
(br 153
(br 106
(k 7 28 0x15e444c097526e264a994729a504aa93112a2b4ad8911421cc4e4b32ba1de4643e8951521fc48a420579de4d9230fe56c4490311127c2a513276254509922c62f5450b34fc192a2864aba4e80e91e0a13244e95615e5148ca0e0aface1a48188f2aa4d8751de51c2993b0be23a13e4083ca8e2a427c605112aa9c96648c39d370889022244a8ef2dc2aa8983d9de57827d1941cc1)
(br 155
(k 8 27 0xafa7239cae8a128a504238892da1861924994512a5785792e12a818cd22613d4e4b3024cc34644a91a067324a08a52da1ec4a9361262249c8cd166284b705ba7211c468598b21ec4495219240841d392822346194d28e2da919563020f22a53928ab289c97a1861d4408a127e2dc5e89d15674898858cab23cad95f09c96327e4c4a0a320c6a39532cc272504bfa32898d38c93bc24cc309d2dc20647a461652ad073042cc26cc90f2284d28cd06330c5292308157c2fe498c327a5b8bd1cc4e4304930af6946dcc906f1d4475191420a9304cd0af524264334a91e42326493a03346424c591922327489b0ea2843a4810a128ea489d65c304bd06714a51cb309b2b4cb)
(br 183
(k 8 33 0x272ae9450f252c5295b63cd094d2d6232899552924f4d28a92cc3797f20e51c4449893d3661bc3f9472464f889859a32444a48b3a0e51d350b325c4449087a94516b4ec5cc6f1ce26a818612ae4445c49d2468c859a62232a487a9862328397f3342ea8c907152474cc8e95b444caf0af0cd24c3195f20609d44d110ab0eca28669451523587f276284619922721924e8648f21b44e45484e4c14649f04a93a15c30903242334368791cc4e575048c3727c398c90bebf86497120427c9c96720e5243984f8aa4c473889abe5c4aaa8a1691e56d06f24657c2f95e13a57d470a92342324e95a6585585593d19644cc9a6a5e8304a920e324888e92721fd53167093274b7048d1906a5157504f9661fc4ed3506611caf8892ae48c5b9821732a63042f99b3343f949246b184995f2e6648909420fa24c9193d2a62344a8a10ea578a48bfa7a5149890730c4846485b93a4b84f8af2f4ef)
(k 9 32 0x10726217c1e4988baa4265c3259913a474b195d0f530553121262524b31d22da9e8838b3464163304b32aa5249084f27eb98b68484b297725e8c96b31a4f4a982aada232b88a5a3a554a38274b19366495619246497040a9665ace1922cc484aa9965747496927a5d4cd96357c9a8598919022626495d1d2778a98cb0c93bcaf15324e3bc549352f44c419a8c8474989532ac9f94729a4f4b31735558b0d61ea778af0ab48448ccb1533a43bc64b32282838a997a4d5a70ef1d2166af87f22249c8c93530c4f4a587112a5fc348e9262534aa8a9304838bd14225c49b162bc3c8ef24651c5289eabe20e4ec509752924c4b98732321ac9399207509b4c55f15e2b4cb0af98b23d6326a9c8b72262761751ac5585b0b22343d99a184334b709f2cc2a88c9961967a8648e619a2cc8986137a664188fe4f44b8378c59965787a919274338b189d27a61866a0e232334232669261fc13a8c9921924b88d1124e4ad0cc95a27c16627c83963464c08a920416673a6a2dc918919de1ea5053b1131ec27caf13515a2768c95b20e658af8ef5c427c2ad6751c1949d8ab126648ba8b3a723364ed7f28e5c58313b47456c6588f0a94ec7a8b39ce4bc83a7a15e11e658ef13a1527a907156aa982226182778af14225c839491312ac658812f545))))
(br 158
(br 96
(k 9 30 0x54d5f0ae684978490ea1646a8498fe11e46849af61669386515312735547113152918354a90732f4368f21ae4485792728e56c6b8910fe1524993b3242cc51d392ac1aa9896e11e8382465e88b0de9c89b0f22244c48f1924ecef127206a08a08b59521966494b20639c5ad3b16e68491864ac241c9d0a28de24ca990329651c2dd232b6ae8778c92be5847390328e2ba918c0af23d451d45276152878bc89c9ae11c44d4521e30ccb9615ec6046496732652c7a9732ba43c9d9035bc6fcd4a7e2dcada6e24635c4c42cd454e41aea289192239c55aba2a459c9d87527c48c599ab2065cc9392f0d75acc498330a634a095b2ae534b4b4216635cb716515a2243c84d29a0f42a9851221d4cc8a28b25045586d47440c5152335432c5487f2262bab993b325191032624fc4693b2ca2a42ccbd0932bcab88c8a932c4e56120e6044d8afa8e3bc2348c9862724c4ad8cb2064fc8e97b15d57ca0aa62323bd2309b166938b73a40a94fd6f16e4ecb394d2aa4dc6489b9d241cab8a0a9629a8787915d4653504d8aa246ae87316e2342cd3f15d60417c6d0979de558afa06139156ae93b3525e4a094d2b68c891a1e10f3249d1474d511)
(k 8 27 0x2a53115e1e4839371124645088c96e2cc2a9b11a553432c6d282192ae8479d22b4b09111ae30c3123bce28b31521926a845969464468710f6a29b129a262b088caba1615254b0ef2328889f90f24451415a325451aa8c9471423d4528e74dc4fca4a6a0a94c4738a149c574a59531374ec98859a4e48ce91310cb4646b8d526a8188c92f2623545b9275049d1452f42440bc890f26495e1bca38a5064ade4748f0be1168c9522b4cb0a921c2446711a0f21164c4ef1fc3245742a91eb08a108f1864b832c8f26c15a4593e49c14a5788c98649c988a14fc0c42c89527e5743687f12e30c938e611130c528e91525983f93735c54cbd0c90af23d4503a95e17a4f8a1166154d508b0a92ce22cc920639c5e9110654c433874911186839270912cc26cd71425582cc54a6e354529112dd39))
(k 9 36 0x156524b096519a1ecef0b726d370d64ec5e860996284c1a724d44099513a52cb695728a56c7a95527e13e1234dcad866a76504ef0ef6545fcc117a1ea6582bc6126c355830548c92e25acc98bd1ea18c919554dd530cb4d52100c24d99258ca48d50f65040c29c98207c5e8bf8611526593b4dca989bab65b50313915254c4f81aa924fc9d8cb1454d4b69661822e6548b70ef184224cb27e4ec475552b65b44d9350c16544e9d22924e46689b2a655c5b95f2da56c5253529640c748cb13a5149f9415a40ca48422cb70b21ac22c571565b4304bd26a1e43f8971222066688193219654a6e26e3a42442b94b142295390c12dc4dca92a617a558cd2da4fcb30e90ad484408a927ead89d2d24685996949c24e7a8c91d254c274c126a2424089099a2429c9632062921aa9c8c12da91a2213e51490820488982274b319228a444c58a13342ad3911135407c238d55ec16649a6e28ab68b592115e14cab95b0aa6589b848966548bdaa607f21e2b4b08e916e1569c8878cb11cb315327c318870f60de2a63f8bd1422b43d9ae1ad270b7292324908cb0d655c5e8911162bc5584599a5b42658b09f2a5230b300487aa4e598b70e235c4387b304244932461826487d1233341825599726e325530f5284ef011ccb2223344b96f2ce4089d0614dca997f2da4e455a0613f2be4d4b324e192a29210649569c83193a1929b864af655c584304815cc2ac2ad3914c3044e4b33542bc6a8f52dc4dc4dccd2b655c9f8c395f20427d0f17b2ac4e92612754ccb0d719a222a98af12613e329571562cc584c1272819369881de24d39153484304631394d4ab2be09315ccb13f29655c812da272a2824d3726a2bcab89aa96c989b9454ec5156313b60c5149f8e92744fcd515533507)))
(br 153
(br 78
(k 9 31 0x4088c82cd191665f42597f0ee48d192656324e44c9b8249de26c27ca909968430cb70c35c55d2620c309f2aca6922634bf95f24e2dc3b8ef15241c9b89b3342a4a095a1526584ca8e55427618e9aa0e1443b88f15e57c5686116e44caa8a915f24e2dc61a6213d4c48c9de2264bc5fd192049185793d4dc4c41c9966488388c93d0f6505693540d51cea09370d52cc7790709f334578cb13530c4d4392d6325190c9524aa9472e2a285b86693e16e619472aa32c649120ef2266493124e508b18c914a2bc5b8529961d4988ad3a41bc2cc2cd3d28a324a0abe0c92dc9b15632c192898cb1d239c559521992cc8999b0cd50455cc91552fe6584c4c94444c5471d2938a09451ea51c4c8c9157555350b48e92cc898cb434504448af9d21928989b1521dd370b316e284448ad26a1dcef0e9282564a2a0e13e2622ad75082254be865ad221a488cd16e2ce15256ab2196c287499208d505370598e911e19a86a82604cc8c72fa4dc0f9792d2ae8b189f2761cc869231969a8ba8ac992a581c82ac392b4468990cb3243249f2b213b325810654c432c568b326a1dd4102a57f27c7b21a2265ba8a15a60460448931324b48e91664d53d464c1)
(k 9 28 0x16e2bc4d88325e39c528c365c31cb30ae10d445351751cc2cd5311e2ac325070579921cc509de2b44f5450c918e8c8262c899226263864a3a2943d88d03339c2e90d0a12624f83caca192254b70b75042ac578ad3a4464b30ab0b22b4892a4136638869523bc8984c4c91525b8548a5224504a495a2268883a966156b299a0c95d49a885222464ae8cd32c2f45b84d992234448509960bc96d0e45b89113e2b464aea54844a0e19214930d753bc11d23cc92bc6442dc892ac32c7aa6a1922ac57c61a7e8c826d074452113118e09b1ce5986491d35e3d45e8e713e65cc709b20c579530a10ea2cc668579231365953723c1ea4f48f1d2284598530de1d412cc915a07c33996af844814d390ea5e45b8e94f4569130ee27c4d91a16605b19c9b2a609b44c3d06717c5484b1421122c89111d1dcb286110632c47a1a15e31c988b713e3d42720965b89f25e9e8ad222264b30be4343b9860f64dc30c8f1ce2445e82f1cc1668e85e91a559070c30bd4343b95b0e61066385490d32c4f8b71360ea26cb315515a4ed3d0a0a8a684ad95910244456d631222b49e8c925e558aa9ea0ea2aa7aa429a88d2454116e8e85711e23a4089c9862bc3a495103224156514b98812ccad05bad24c89ca2215abf87b25e55c12f58cb356c23a5b8ad0ae3b81042c91d2cc488af1121e44c89510231cab87b0ee5fc1990610d2ad0713d2724dc8387b07a2b4a91370e68985158311230c9f9990772b22553713d5745055b0a941c26e478f61135bd570ab2444dc810b32266387339c31c8690710d2a4578b31864f8478c31372a4409570f63a44c8c71361e4bf87332c4c44789b95a3a4578911564bcc9464c1))
(k 9 26 0x54c5089185089b2e64ec52926222a995916e4bcc90b72cc73854c91959444c312f354b48af8b71de605490e949c49d41119119445030a513724e749962324fc5994906598e748d514240ca90a112214a2ccb498639c6a9ab15a4c50f03bd493242a6ab9652062bc658c321e35c568a9942988649125c4ac87114a2cc3da8a14556caf94d1696a426a3486d12a35c5b9190a298d27eab992988b9ae22d2488a28ab9523d8bf8b9a7eae82893f1ae664349352e2554a388c992ac86ba8231a3025cc659ae5a47a93528e284aa9612e2a584c4b70d241c26c831425e46588f166565110aca224c4548d740c464a08cb186246a59373322b49388899228eb49122c211aa596915919228250aba4c41b45985926227d3f0a15c42cca90a9594818cb3a4222a584fa322849f94539c1525a53143cc10f5222262608af09893e31c56cab13135cc9292098a26ab96e40c51c5b9662622ccc329616e1a14c4579de2846397323252447a762aa304cc9852ba524db8af21e564b59132be51c4bcb759430c890ab39c3249898d2a6665312765fc879a118e5f42aaae1ec388b30ad39c74873ac2504889592966588d04996e30c598730732b4aa8af27e1862583f8d731c554568af27e14259b6e2a42dd0f0c13243242acc11ea30c578ca1362a4cb0ad0ca604a096139d3712f30221cb08e929509)))))))))
(br 129
(br 115
(br 140
(br 142
(k 8 31 0x364a69824ec3429c8912622657d1526096329a5244f55911e0ba9d8175432241b2be99730658ca694926256449afe1332cd8b0961fcab2be514518af13627a2a40d25f4ab28214e5a4598911461dc469022fa668cb89628ac789b0721bcd915a264bf1430994ecc504c8a9102a89652f25144989f146504558af4342656104ccb31326297f0da5148489f1462ac428ad2ae1fc449aa0c12b25993b31c14157ca1a665444cd571b227c4d94d1462b44cccd2c2515131450c5364c3)
(k 9 30 0x366162314b0aa22ae9a9091829b9831431435455b13e1a74dcac95f38a634d497f31e5acc1a9e053d5b13e6ca6a2bc5598d186286a897f3069f94515b1354dc2b9453069d849826ea8935222588b198248971212515310304c54dcad9352c250426ab19b2515131510c513e5acc19792ca544a28b331a6c87b1262143a85d1323049d94e1434d53d06ca9e28c56cbf1562bc3144ea7a2b6cd89fa6251456d670bf55c24d8d11229cb29510c55fc830c389f14f29255ca88c32d6565635849d8890ea1743897510a274574a094917e4c94527a20d1517127690814e6c93e928316335110a60d43d92111e27c9b885244444c32ea2c4628489529984f9aa09f1563149295b10a4f4a09372425d53319a184618bf12a3044c89bac60b34cc6b1131fc2453b171454c72ea584b789d3025b49b97f2c65349e9821b43485893325423d4522a0a73050913205449b9225a4c096d634258c78c6aa2664a299b1462153105a22abf8892121a48129a4f4bf060a666645d06d33422abfa9216f4cc5053709330c44d6129a4f5711aa22a638545334942666688d182244a696927650c9f93d30251463a6a18219a498812c65fc6a8c72a4ad09b9621829993b13e20c4d91328609aa66559830fe56c5392215a2e9090989824c88915227a162514469b21529b8991125f830c999628a86088f3065acc793f286378514b10c3455610a7860aa24998e09aa6629c4d86b11e164bb9632fe44c910f21f4468892be56d1115143424c549111626a81bd333422bc17f244b198124c988a90b22cabba6e4d41269bac226ea185493117431d3b13b302b58c087d182224d531539))
(br 108
(k 9 31 0x9c89098a90a7251c668a95d41e8908b228ea889097a1e45b4c12b24fcb1a6e47425eb192222a4f8830a89411522c450a7a56ca795f2923143b82953d1825446691e4d44cca194d2c63347512254c484a3a5eb789b95727e4bc474978ed0eaa1953083454a79492b62444f88eac6c589d8a728653d0f1371394849f95b286334a98a314e2824888313eb0819d211355048114326e1dc474b32b653c3195f11d2fc4d93f1025250909b8599615541cca70f23044498a50c4e45bd4f12e4f4b08529561e53513728c186528fe1125e82fe38956418544910aa1f43f8c50bd29cbf09a8e22cc9f0a1ace28c5f8c626c30c5f88333454c53c930471dc4389f19a18c3f94310626c314bd25e878a5827d5350c9993b25e4fc508a31063349b8bf156408b793b27e2cc5288f2fa2866289b4752511d11d2f41fd7513e4d4a38cd212a280911c443c24493314849410ca598a110f18a284429092825398d146186668630fe26c244bf494b896328a51c9d0a7a6a14e4f50f19a234a3a220fe3149a89116630c4789b09124c244ab0a3234166929422544dc879522644958715921e4e89c9354fcb68488a933416150cbd27c5d5452c616b09ca7e55d4332e43c49844a8e52c4d84899a27e61aa2093495811435c450d2128a8e8aaa2286820c598a928c589330ee2244e89912a23c4d82049c97f05e21c4a8b10552a626c9111ea883aac626a4590907f19c1fc832b611d5453304694658c9d11d494bf1421662c4c121e1394dc8688b27a54c9a89b24a2843d88d31453c1bcc527a23444877136184848a12222c4a08cd2941f45993925c13a598aca1e09d4d49b915244315632824e44c84796214c3291d142294474a90c61fc4689711226c3990d2ae514a98cd24d13)
(br 134
(k 7 38 0x5cced0ea2044b98510e15cb588f14617c5599726e60ca994b0a113e23450c53112584a09370ea244578ab29c62c930af1ac4e4770c5272619114844445496611a4d84e4a93543b4bf18e28e66853a3a594ad93f1324d44e913)
(br 76
(k 7 26 0x89a725144e94d1623144d8548c122a15284a625644554113952c30454a662624e54314d084aa28a9412721b44e88d1aa30c998cd1525688a93e63422a98a1e0c544c8a8ed5542c4a7137286a484e50911a56c668c114e4cca18c551c9f8a990f2b6504999431314253b13119a50423ca92c22aca293f0e21fc4d94922a51d1d11316247487949136af8898cd21e4fc558a728e4546194918e5ed11)
(br 132
(k 7 29 0x8a876a5e5c42fd632ca17a4497f2b254cada2a30c4f95529252c9f93b0bd51c4f511544545210518af13a23c5988d27a51c449da5549c95b50c544d50245434849f93b2f62244992f28e5949c911304454a705f94e92876850931156224cb9590f21ec43989454519432422946a89f27e2bc928a726c44c50cbf2924843a97f1374e44d9111aa24c6388898227caa88f2b651d5f1452924fc6a9550bd2b46393b13e4e4989521822fd1d)
(br 136
(k 7 21 0x244a398e2acb08812924549a966a889b1312c443c998c33344d4a713d2fc9082ccb08ab2aa26d5115e624348bf14e4d49ea4a113284b69aa27aaf8489120a8a72204a9a26274b197f2aa3b48793f24226a9293128e29cc1)
(br 78
(k 4 7 0x27a4cc9b95f31229c58947)
(br 96
(k 9 34 0x26a14124454c6395726e5bd35494315992c25ecbc99519a5b4af89aa762de1e49b96d2f23154327a62408a24457a9e126599530b327a9b98a126ab9890af5ec618872c24ec4f862a8629e9a8ab17a4fcafa7258d5904e463091332205513b426ab89132aa4f44a98a9884693318a266505132240c74cc3b9262b44695f0ca2f43d8d51125bc7688711654ca909c98e1ec5e95313d2bc9b8ad2861133b54112a224438c31569785493912255c438bd18614caf94111227c558ad11a584bf97327e4eca1a3a1311524743d9830d6244b591e57cab93b25e50c2485717a1944a8ad2a6224ac89f43c0ad3b525112204495412c62448e97e15626e6290f02049121e2545493d315310c5152a188929c23a62a8e13144c2629b9534e44a8ad13927ca38c315629cb10651332c4508578651625983b5350bc2ccc52a22542347688128e4c45e88713e27227cb11e44e44109ca9e31423c5311a418768244af9472d6624bd86926a4bc9b966504b6979162a789b8d6498a882ccb09265ac988812766293516f27cb984912a18624ced0d23b83b4458ab1029b8c508313e50c58aa251c890ed1392c4bf0564792721023b95313314cb98a7a862fc4e4650f66294e053a8e5549793718a9891d21e614448ed2a521)
(k 8 32 0x23d334e4c52a251c18c651372045589c9aa1334dcc70912f41da9c97e54cb34dc2c4af2b26285897a1366a89c98e26ead8890911dc24ca71531da204bf1311d51513902fcb14dcb88d54845902d276ae2204998538b351cb11aaa1828658a72a28850591370b151d2133411519d4715124422497a72aa8a79371632453506294e2cc8306a8aa2c4a48488d53065e4429451562fc588ed2bc4cd7503e61c4593b04898a544544c717aa38792a49f89982f4578d52a220cc19793144cd6f2c2ac94d0893b43b4b315126c5552f27692817e9b9225bc4e5610911d45194510233513090a9e2bc2c543166136ab9492be4fc6a8c727c2a41169b9752764ccc38af0ea30c2c4bf10627d2150444c5fa7a2665a4bc89b2722f4ad1390598584b123cc50fe166a195b1061dc569131365642c4cd14621c4f85897a988d543c29d1d)))))))))
(br 97
(br 119
(k 9 35 0x930910359264f55f2a62a69287f1829ba664bc29456a1207f21d110b34845250f23a0dcbb84655d1311822623248c99b244a083252f232888ab06e0962b84bce928259d712fea888897f5d44dd330875a407497b4f523093266a98a306e4bd3729e6f49895b2769c8a6848a722949d9413564444dd3525e60cb794f0ad3057713d2fea284452343c59d1d15115a4d4a992f0648fa9188914260c275791235bcb28c109224661c8f0875048799a09d90e515511614dc9c97725e53c4e457484b113308c91e5144e8afa6e11e889622f4518a10b12fc978499922b48785f55c1bc7709d2de21203f9d21d25788f2444a83fa120d625aa22ca4f4999234e42bcbd26211e5083989307356cb293128c4f4b30912641e4528ca139192a884927653432931266588ad9330ca1fcb293d19c1952f1492124e8918ca992b18aa99a27687a6e11e28c4e8992b633458aae15723d1d03b8a10e21942986d139594c911a56c8789d17a2cc9e91d11255c4c9aa2728698a0a14845685989315a294aa96928a3a48ea7a266484648ea4e4438bd31d4929e624b89730fe63cc19652b25acad850a66266569451375044e9872fe26eb193525e4f45ad310ae54cab84dc4dc474e44e8ad1334d42728cac60f2bb8631230dcbf96b30e0ce979622925dc9ca2243c48c8c90e0ad26a5c4af8672ca0fe9795526228448cb7afa2462b95312315f2b45096125e498bb8de2c6ada6e15aab84dd754cc1acbb90e0ea2925d42895a639d205354cab99b2aa5acb997f2be60cac8572ee5bca49192b684863a3a8a825e3ba2a43c4384393a56c9f)
(br 101
(k 9 32 0x3b84f899aa6454b095b25eab84c523242a286703a8a9a3a444649352be1fc4fa664b848c64a8abb84b8478b115d0f1612824849884f93323d1915761c4944450f1324c4918c11622ae6486498a4248a84ba3210e5693a26659c7696f0ee5dd0d08f02b8d94e5230751cca29492824c4bd862abe18a3652102ba461bcb1060aa23296d05785894691a324bc3346cade0ea5b4335514541bc56d3958c48c246464b12c24c49984b282424ada72334338bd0a34942c4ed2423f86093a1829a81fcad8ce28c4483f86e4cc4c8b30ee2bcad01cd2128c448851322b47685f9622849987b1822bc4e9770e20ae2be2143893522a564ab8e9242305972b64cc9887346412a1dc529212622c4a315a1ac3d8af14211c9986748c21418c9d14a30428c951947f242104139652b657c4b86728a11c8a8af1da2fc48cb10774d456818aa887f48c65182284555310e218a399191210ce3191614a12a5189d12e97862852a42304294af15a28497885266929921393650d03fa5e4c49099b0509b24c49088f1ac4695943d37)
(br 95
(br 155
(k 9 28 0x1754548c992534ab90d0c92a6928af91e0ed14aad9252a6568604c94ec4957f25e14a54447a4618a1b2424a88fe2bc97a72064a1219dbf14a3b4324ad1562a215aad9622bc370365236fc979251da2746496107f5c4a08919624c42450d07f4642b68c9250de424b094114a1d2588c918a4d49893b2a6c0ac60ad57d3f1152be08c6312527624264898a2aaa8544d9048c528c24949898a0ae2f4d91da9c86c9192c42a23aa422a224a2bc4e8ab0c52657727a15eaf8a8a122462ad1515f2b2ad89e8571743153124206b23c269621231dc9094a4889182348f4544e8a32a63b4909310ee494ad12323256d771dc388b0a421f4454950630e21f55f015c775dcaf95b3640c515ca30dc4e82b94a2b4184b11da0ee338ad9152a24248c8710ee4b8329160b29886349126255c668ad1162746ca4a0ae559922ee1ac3b8af1664f44b98729e10cc59312ae5c4aa9212a61311fc649532752f65c454544c90c91565452119a162244d927e18a2cd250d92741fc19cc54c43644ca1a165324af89518b48ca0a32998b18a49211fcc597327266c18a64aca534ac8588c954c9893b43c21232436899314ad9451da4cc4588519a2748683b9b21221921d44c95e22d150570ee122ca8b211e0dc4292f09c1094946693310a434a0899294184b115622c4e8fe18a2a20ee64838ac26c9312925041ac3a4a493b2be1646c8ae1b45e88b13a504910914342ea454449920853247f1169094606ca464890925e4ec929630ee9e891afe0375548d05188d454455352661c49289d162568978c943d6f)
(k 9 33 0x12323cb595f22a10d9b13a5fc9e88b5cc4b89aa8a18c469632762debb91908e1fc58c32eaba66ad8bfb160ae65c2186311a4cc8a9112b64843f84754c978918518ee56cc19390ab4ec978a289d25cd588b15e2a612c45897b6e48cab8f51222ad770c935609c559a71195145796f0864f49892308e65d7f2c628a56a9e14f4ecbfb0e0999975ccc58a8a3a13a2182b86e1ac8c84eab62f44588d2be5fd574fc09d254ba92510a2f4518730c65dc570d62ccb188d0fe4bc45a1e04e92e9991d19743cd384336e1bc25d2f24622c3593f30e5cc3f8ab19c3b457c4e9b28685e88f11a264af89d95a0ae5dcb105693a3590d13f62cdf8af15b6ac4fcafb0e2464c4a490d5bc4c50f12e18c3f92f21c23c12f62cdd92e4fc19c7492522218c1391e9984e8908cead82cd3319a1b8478d60d623aaf92121a54ca79160598e6999562b654c9291d25e2ac87039a6621d5712f5bc4848691123218a478d91dc5144e833a66434d183992e13aad95310e3f8909112da2626495343d67))
(br 67
(k 0 0 0x0)
(br 89
(k 9 25 0x1712d6889152925555112f4d44f58d08888d4bd4b09718e5ed2508d24a4d53b1153144950d17132e4ec56a3218e4956317743d4f0a121a2644e8c51623641323553315a8c96321eaf89085dd251623d4a4aa24c48a8ad98a25ebd863b0e5b431d190d6c58929972965bc8490f5fc8e8498d504ba32998b10662742752518e294494ed1334442a297911076aa24888ca7612eb188b091274b79560ed13a338e914a24c97858a3a424469252b44bc6386c9450fe354b7aa256c628b6232cd84895161c1fc5144e8d91da584a4abe10c3595b37e5bd4b09789ea224e88f28a2c6988afa965bd0f16f25e3547759c09c98e8c94913e2229093124a1dc2c48c9255dccda665bc27aa79215548e8c530e2b85646387722a6dcaf85b13e1bd3323a65cb5987262b98929970331563541c49d06b5dc7684e98a0ee5788d11e15697ace15d3f08c8ad182bb8b12423644993d1a72ee2c56302453d15a4cc46a3227a3a88cab2294534d91714d44e96f57c58c56a122923046c95f3b410424abb8ad1264f4998eeaa89093326a15aba8771da555151211b246474a1a2a24f50f06f4c4504a49452da4c4848770734845c51508657c2344d4768b12624249cba643d6317b24235a8a87329e494aa8474ec3648799724261484b7e9781fd775fd37)
(br 99
(k 6 19 0x19c359092424448c8c129629e4e86f23c3d87d09d2844dc528990fe4248891d23214c7691524c2f85092e4bc5e8ab)
(br 51
(k 7 32 0x21e15e60925336478572321cc3d87f11656c244b1125294294588c50f62c83595a0fc378c90ad1332bc195151b21cd77057a4666c528b10de15c9309095f56d3b0ad07e238478af14c2b52f21e9b84d49298310a4ec4c8ee234748d92622244e91122a11caf8530da4648e90f1264bc5885725c53caf93b3064bc458c612e4ecab08f17c5e89f)
(br 185
(k 8 40 0x928a356ca884ca2a4f45457f11a58c7686b2f62bc132628264d90fa294242cd89115cb687b2c25957722a264db8373145dd5b1771fc05ebb9aa4349e94627eeb8a895769c1ed7f1da58c75c05e4645726a4344c8715dc9e95e235971820c51aca10231bc0912426282baa25b4a58af82ea986286e4549888d0de4d44e5192fe0572a25c44c89d1420dc7a9d765c3b59b26a69c4686f48c07f48d3958c8f0b11155dc5795a1532441797f2c62b456cb186b10a4c48c89922a2b4918ed1825ec508ee1bc298bd09c272264608ab65c5e89d1425fcb186b15a1bc5f0ad0df946484ca9810e21ac8482706e634b093115e3045e8ab142274768b127a234af8ad48cbfade0c50b25442c5190fe66d3913a17c568bd156324bba669b95507127c8e848d4f43c2324cce99631223248785f15e5bc45a6e5dd67)
(k 9 39 0x16b2b654d9702704950f4d49193f30e4c4c99892da65c0eda73163145712363c27c8d23213e9982b8a6266ad8ad926ab887abe1fc1fc12d8f21eb383a4588e21fc909250550feb88af91a1462ba4845887515cc50e9a460bc1715f46405e15c92ab6464112358f523253cab98b2a69191626a05e0da51abe6ccdd98b3a669ca592e0b8ab62b69cabe24c3048ca66db82389c8930fe1ac955fc2be2395b58c57c24c1643fa4628cb394b2a628a42498a2a232ad90d0890b252d214e49a9250dc4d448c8b24214c7a88d2321386953300ec2991515d5365c9a9bb2c64643f86b18c2b64848c9229d81464d55b0865fd5f34e4c454c9aa2a58c929d32460dc1394b1264cc2986b12c4d42eea8946424b38cd29e5357b33632ea994b05298522a5549a86f48425ab662941065d2328ccd94b2a60fe314930c9194ad94111e1228a9b21b25bc470519354846317522a4e49710a0a51aa48a7a1233146688528238853cd398a335310b0825aa29195b0e24c8909da27e545330a343448ca886c83659724262c8495b0f25fd771773541f92224c3146f0fe1226684785741ed7765c8687310d5bcc5282528364a54f424d331da2152505dcc556c9184310d1ac988d9a662468a9423160e632e8a8a55eca994b109354354a12aa9780a54d5513165fca6941272272b29330e2bb86284a4f4315531092a2378dba5e1924d4aa88f12a2145294528245497931212768f5132578869210f23544293519a19a2c8d90d62648a91a32e5ec32e06b22acb9924d43998a2a23f8a893256c3c885018a64b2e489213642ea214c958456c8b0e25057719a2344ba320633144785727a2348c97f1269d8bb9192e21c4df9412b64f4a989321a4246c8a12624bc2952358c192768d90c64d4c11dc2322349307f48c5287708d5dc23caf0be0fc979350448ee3192515627423c3f9da1263895a16f4849287f43d37)))))))))
(br 85
(br 100
(br 113
(k 9 30 0x2eea897137e0f69886d14219ca685d525595372ce24a1f8d51621124f89d8b163c4c56b054aa20b38c6545531525c4d0959386152b594d26aa18831369084b9374cc286848950955449b83f08622c2584f1065ac5faae018a6e2c49994f12a514a583554c2a6a78fa12a9a890a622a2554989572fc2444a8993022948a96b0e2848908ce20c571751314ecb588b3bc4856f0ab99716f4d454d8f1aa53454d7714a2c5432ce6044196b242438cb9512aa5bcb59671de888a896f21269c2192532e15c45a3a0a4aaa4b92160c242a18b38ef03f8b389a27c418aa0c2aa81f5442445494358c27d6904dace338909435dc8714353c22a50c4d27652ccba6e2a64e821cd92621c454c3bc4d484e1a4a2622a69294f1de5255700130e52c4c98b1065149c95726a5dc2ea9b86e0aa9291d28c2929294a26a3bc544ae8712aeb389529e88854d372d62245297706d08c4a8908a51641c51d1510ce8888892109f50c8e8a51f4574bc2ea5ac438bf23a5244482584f126b3a762769988b0ce26e3189b9675bc59dc335a15cc59972868c81f4a1aa65bcbf963316554c796710619cb5836551474c189f1424ed3f04848b11d19d4328a2a2988458a532e604a595729e1b4ae94526e7788e83da6e19c9d9315d44c4474ef4bc54ccd0a8a8610c458ef5a42422f4aba86bf89d94358c4c41f5511c45456d01f57550c4197b1de184c19522764dc53c9bbb660ca28ad1061c4cc9572da4e50904486f50c5084728c4ec58c911b23345186712e4cd111513324dc77a6a3066649d1094fd47)
(k 9 37 0x262cb9733561f42c4ed2121a44389080c65895d2ce54537098aa64d49926e54c6aa8607c309c33028a95551ca595731e1632d28a8670c24e46090915e2a4109494bc2aa909122624e8a512f2426c8bf26c2aea9a3a26e19c6391d14a2a65fa4a0c08b21f5372622c4c586723a096ab8c715c3b53f12f2ae5649a89d062ced1422244289f0ae9295554c2fa98a2a09b4845298f28a5949a94d28655c9f92f5b44951d4cc3b49b84bd9730218ca498b454589331575cca7ade05f49c89903a21c5f46536a2744da86514c0955454b0a8e25e639250965fc9f9770c22248e8d920c25d830b6a6626654c3f95514a4dd4327e0a19362fd151621842f8a527e978c13a417e74826d7b2da624d19632965bcb098b2fe5cc9fa6217c9095514f365110438ed0d24d4c596134e66cc487b4c44497f16261ca994b2664fcab91d15231c4b89a93a4246c9115ac4dd3b02c44557913a3b4459554dc5489ba4a60c4bc33a6618eab8871332a64e4519151d29a8a89b25fcbf28e918a197f0fe52c63855d231454cd4f276099a461fc15ca327e3642f80211c37a6e25d191310a48ad4749894f51c9a86d2ba514978b993a2a26088eb4614311659c438610922b42c9452622845cc7b12a6049ba8e9089097329e1c44a8bf04668d11123292474b3a3217351d5716f62c4b89f87f26c25ca397360cef0a391512a204549570aaa5e2743e92512f4ccc71253a49f84ccc74449b2d64ec9191d23215c4384d9de25c93))
(br 94
(k 9 29 0x10d485432c655c4885bd47474998a0a7e26e9d9b227298829d2128422a3b4bb93b50cab890a6e8482ee544ed20cc11d226288823456aa692819d094bc25e3f8585151694c44d51151c365771154dc0a51fc672142c49711a16236450d2521a4449a9820aa1393647f29c0d2909112842941fd6b182848929393a4b3020c4f9310ca62c208ad5445553510a304a723a2449c8630e2918a38a3a424247a93f2624bc74952162122988a912521a4fc1795726624a2ae8e8ae0ae9b9b2106768c711d0ce26a5894e0910a720cd912f4742544911d2721f43fa6610e4dc890b23b48a93155426259c43a5e272919252da8882247f11a1a4ad07116219c9892f212444e92fc3644bc0d2a393710a2048e9591122d66c8568911b21fc630674bd210854cc4850d2ae32eb18cba4a0391c4af14aa18a1a7e048a864e44593f0a74f49995724a4dcd922a284308af5440714bc46aa25ec4492544408b4e52131222abc88127e4bc4296d2d29884e4d913e20c7a88aa7a4948693115e9a815c579772661fc5544393e0dcbaa4208eb388308312127c1b96727a242a08c4a722c452a5e58c2c93f09155c5f9527189c979262285092ca262589772a610cb7828458a5ea3848aaa27a8e81fc63162134aaa860b14c4af454445351314fc50c8514e25e9d898a4615a4bc849822462468aab226254851c9ea4674810e97947444428a923a7189e9232a231c4b8b32c6474aa8a52221f49b92f2621c4408a11222a5250e3434ef)
(br 102
(k 9 28 0x4cd4f0f52642a25889193e2342a253ae258c3891d13a1332c4b316717d190b14bc2668c92523aa18599372464449a8c111aa38888b8a32ac85c51916651c182a3a62494165211431c44092f20c234588992844456511128e4844189216b0ae4dc4d52325e51d332861829296323a28450c99a425946909ba325c49193313a2348e95528e11d2c4aaa422d21222c91d2aa2742e94e5649785f106163464992228a8063264b1222182ac8b34c49b89d24263cc19771ea4948c93612223c26d1d12624223c832a41228c96527650c9b88c98222a5695510e2a4b197e2a206308b5a52150c8a87f11a5b49a84da2243422ca924a11d29c43937464e31492d624d1d1661bd191365b4b99530a75fc9a9592c248450890a8e28ea78a39ea23ab187aaaa23253c45a2a28e0ea9093312246454a6e13b4745094f26e5544fa4a1215ac2cd3320c58c92a222aa474928a14342aa4bc4697e2427a98b2fe4644351d33a27ca38a148cd9)
(br 99
(k 9 25 0x9e85393749420c53827460a7a5746a937132284bb9de2ba17e1025393b544b18852da2b4a28692342353909f4252306094e2649c87f26e51c4ed114d4067285471de30521099a4a182909362128e84ccc109d0e92723548687d33659c8ea6626cbf9631342fc631330dd190998a74942a299a4214ec592313314154483041a468c899a3a498244e92aa15d1821d4348b1a122b4a289f4f44cd251024d49d1255a44c891a6e4e44e52123a9785089d15a544b7ad60dc0dea8aaa13a2b4630ef4dd2f17b26e524ac9365cc2124daa626e9084e9532b2524909392fc424a71491750e927449a6e15a468830a74848884886517e27cb68d52721b49b94915a9ea461472725249eaa29d91d2662de5c4a289f0aa1f4ac9210d24e41ba6a07f13a264a08b32ce56a328a8464419662545086f0469de26c599192764dc9d2a42a451d0913e48cb38bf2924f43053909daa69282a4bf55c48c929314444dd15060a6226c86911264ed)
(br 75
(k 0 0 0x0)
(br 89
(k 8 28 0xbe16434a8e9098330255449941132424cb89d3047193f0ef29c7484fa7a14e8c8908e34bc23253a22232274d50539433051d0bf25e4848e9692221fcd91472223544289310623c1b23885d03324c4c8ed0d91a42291d0c12c425e4daf62726a93b027ed393d2ee63d6b304b194326e65d191c63388e94e2d6242a39de28e468a90a522223c4580f11a464548271fd67076a66194779371522949f9831aa29c3a87f1c62749a9252328685549d8ce15d15)
(br 95
(br 83
(k 8 18 0x22c3f12563c529112762aa3385710612126a4f44d5a72aea7ad622a4ecef3060ef5940fa4191a11aa98b10fe31e138c5a7204ebfa462a64ed1d01fd9753c719732de59c9d96b04e50c9b91d4cc0da3988315a2044d88c9169f84691d15a4a845939276469350fa0ad20d710995541549519c276469094741b5570b6039464730b13bc234b58a52aa3bcb391d11950c7f13609fa3a4d8ef15a2342647f54d7709f8ef48cb69152a24c449543336286b390923a48459c77a3223a4d87f05b4ec87)
(k 9 31 0x11d23c268a513a4fc8c9bb55cc594f1c62044586310617348cdf9ab1571da99953286484b7ad626c0834e557157454889192d660c0ed55d3910a2bc4e9434ccb78b988347455d3f10218c4589b65c2864e454ce355ccb88126618c4586f23a26c47071aa6c38419de266bf8275231da4f49894123a26c7792122a38ca19535544848e8ef0fa4c4274998ef2eeaa84ca2a23a589431c65bd2f12f24a464c195a30615555c519c6474a996f15a5fd3b121272474488d90da26c459191fc4fcbb87f16b2ee304df93d24a4554309c60c52ac60588ef244e31554f4a2888a72272bb8ad2c63044bd090909c65542e9592122951d21a1221647498111e0fe8e88321a6c9191432aa8a8bb9734fc2d60e4749355449c98f14a564b1856825a3a294588832c666cc796b55c888978e33bc495771631628a8b5a121b28691965c1622bc4e4a90b25540f8aba12274e30ce2b49fa762764e4ed05bc434d955d730ce62cd584b27658c9e87f22a4bd2321c36415148d391234547694313622c65d2f14a2144e8fe24660854cb11524bd2109ca4622a364429b31da204a686e294ac94124266c4da665bc3b4274d927a61c8aaaa2421d4e30ad2463b5091394340813047513a2b52505543988d48c3387f15c15da707f50c5289c89d2865545287f1232a53333618265c4a93121248458a5e26c54ce31232b4bf83fac6488b79554ed37))
(k 8 36 0x424ed15c2794b04e2a44d91e69c9983a962272909190ce17cb18919260fc56a6e63cc196b01ba6eb393b11126e9788713e4744944753b30e53c9f96b0ce4bc23a47b2ea188893a09b24c830b3a864dd7712513b27c555350da27e5442c9a31065cc2b56b2869985fd195bc302465570814eca7aca1191b22a8910d2594308ad2a65c52309090248d371531372424d9da27623a4f98327e262b58a7a462329a891aa29e8cd9165383647a9611628e813929d4313e8e9812aa2744e4d910e3d49b0e22849a8a78122a791d26a10e988a16b43881c91a0ceac9551b22a5434843d50909b4bc09b474d94f49f93b1d22669b92351c2ae2b83a8605232a64e48c9a12ba4ed3d1022aa9a90d29c9089185f5312aa0ac4585908a2b44494f3765a4a98509d2444a70be434b39091365049a93b51c484b584b0c22344c8e92b2554849572ca2749e93f2a6a18ab841a8e284a19214bc4f49086f14226c869194dcef))))))))
(br 145
(br 119
(k 9 38 0xad1422f5330192a79312a62bd331ea4989915a334468bd27e2944786b2ca548d711626260864a4254c1d9971429b8458831521f4d521a4cc988730fe2543282a26395218b15cc92fe54c930de2344083287723c668578a91024bc9c98229c4c8bd31414a628a71ae54c9283b092234568a10e62646088121a3346a86f2240f2578730a124c478ad11a4e828e608a929c3b85712223c5688b13a324e9007b614a9b565bc9994f0a651c4990d3145853111a0ee418850d72945e8f52bc4089511e2645687f1d22246303249d18cbf0bd1352945795d17e35c668ad28c4383a4bd19a3249f02a4bd314438a894a2745195d14527c57a7a09c97a484b289f29d1102bcc927a2b4378e911a3344f97f17e4e4b5a668c8908894540dc4e4989532ca4447489917a519150a895e4c4669262b44a82442391509e579730e2164548a11320dc3f8bd1ea2b44a8891826a85793a0de4086493121e4bcbb8bd1823d41b91529e0f6b996f3164f84f9160a34dc608cd13e0dc8f01d4c92d6534a594727e304bc9bb3165ccaf0c226ea78e91022744dd3128a54c15ea488f4444dd6f139454668f515c32451c29a624384fc9b88b2c615c56aa2146438c12f2594408579923544a9112fe235191851d22043787f2e6464448c118a0ec6a88f15a2f4db9974cc22413e609474e43f88715226e4e51913a4c4a489c9d218a4991528a9e89e827d1151c9c91929e4dc3088d096514514bd22a2fe6682749f11c3042f06b35c2987f0de18cc589b92622c1d8ce04990f13eb789fa7a5748a91e27a6294f17a11ea9847a92112534568e92724f54529c3563593f14e4e49786718a4cca793127a54c1ad372fcb1)
(br 107
(br 98
(k 8 37 0x49895354a98832624941d84f0b214e5e93d0a713d1221642d95117a2326a88f24cb1061232408a10ee32c0a74c4648f63f85399a1261fc730490cb2c48c88321e55c508770e62046687f1bc2f4990af43429c24250926638649310ee2046086f18e4f44c88d2744fc4993927e9b97f0965549894f31602c6588d2bc3545306e1cc4184711e17c1d84f0b21fc4dca71425449290d1324f43b9462fc1261bc9e90d18ea894a1260e61264094e6c83543553b4649a93f1925dc879472a60ae1ec26a4ecbfb560cc249470de242b693129e588449961fc15d090769b81acd54942ba8ca7a1624685892a0f24c8cd1b20b12325787121e2543b94f2a63644e54732e2244c98212a4186497e162398c58a993d32ccb8770a63345f8832944090d0849aa4346597a31c63)
(k 9 38 0x4843c962444528732721dd5110a244b19090992f44188d0de27c65c8f17e3f95518e60c2c4e92764fc7a83a4cb2f22f41e95914a524518bf18e27c98a7a15e304648c724c4846695f5149290d04f86f1263343b88d1fc448992ae4ec9f90d24a564ae90914a31c578c114e4e87a89d18e6a82c2a494d21a2942c4ad24a192748992b2234638bd0b11325c4aa95d3726546695913a608b0a42a89393069a815e15e6589109329c9e9390a31f48eaa2272369621224c89d99a07d18c4088d2ca2bc539391d2264848855140668a2afa9f94f14e32c9893b27a5889e8fe13a57aa22349f21a151304d50ee31d190ad26a15128a11e9b96229c428790ee2049c8588632fc334649228c95515f4f4ac8a118e1aa888a39372f431c18c658951aa1622bc9307f6fc32ca728a9b8bd13b4e4ac90f2aa14ea39114842b46a96114e2844684697a474ac955292848478589461e4428ad0d22344189d1261ec2749f14e31ce94540af1469ba2a2144893f09f304464649394c419255c9f979262588c14d44c85886d3342c4bf057a6e3a46597a13e6386589f18e3045f9592124e8a394a2324548d2aa3d4869251c42544dcc10872fc7a94924a0ea4dd1909f12a8684e9321372c4711250b12fc7d0992243b8868c60e24189299217e4d48c94628414658858a3227ccd08129453ca995706e1e43190f142234b29472a20da9e9372aa2949290d32cd9))
(br 101
(k 9 28 0x1062740c25287123a848811b2484608a12c211cc505ea6e494c495527a15c88949212364294c513a23ca714721c2a433a6246451c54a621c423aa265c6c92f27218c338870a329e4bd3522223429c9c92f4f44e44796f08e4855f0792665bc6c89d2c621c9ea321211523649f2c2234258630de4e48789d2be13a4c5475fc464998afa7ac5830539098a7246490aa2272b185494714e749890a313922c4c8a92c655c4e8a126629cd92de1b227260a7a19ab693515a9b8464a7aae2629b92121e629622fe26e6289d13e8681d24f9872ae3146692129c8c90918262c8e8ad0ae1d43b88f09618c4188713a638ab8a2a3227c29d212224244dcd910a334508af15a26e4e83a55151c474c50ee0f6638c588f0fe31c872aa8a80f66285187b45440a6e43caf92f24a05894622c631066c9332ae1024f89b8ce4c44c4578e922a314aaa8e11127c2388ca6e3a42ee9b95f2a62c43394518c2c47f1374c411d47274464928132519650d22247722a1fc2545f83528a294b10d612c18a3e9352321ac8a885112264af15f4cc60a6e1d24f89b8ce1b23148a8bf1462c55715c4649293108e18c3f89cabe43992092aae2aa6c9214d4238632be2ee3f88d1313148682755121aa38a49315fc3d5390988ee97847a7a11a2429c9310da4544e95518a264509090ea214424c12da0458c6588a10ee6484789613919caf0bf17a121324af4d42bcad4dc4d42b43147f29243499222234c70afa6e66c3387734e6dcbf86f1514cc5188313e31c3144ccc732e28d2f12526ebb88aa9e18ec18a762ced)
(br 95
(k 8 24 0x41815c834cc0d8a30d64546c8ed2ae14a2f4bb98a528bd28c0ec7326658c7688f18c60822a429922945e95e0ae4889795a9b84dc6f07f1ccb10ad0570d64e45793d2a62345e9631222b5373063b43f064a6e2c4578a30ae43cab98329e1cc4b08319c2389887695215a4785313a68cab89112a294c70b12ae1ac8b10e29c0ee3b4a50e62f45895f11611e13f36476a922ae86855d514c45452522a1529e90e0488d614a3fa725bc5e8674dc2ee929920833b455c9e90e1062b8a726e6382f53727a2ae7694653d73)
(k 9 36 0xc126e244748768a78834cc489522aa2aa6a98a1825091d31c358a30c115c0cd2720dc9091527a6a4cd98d1aa9b89f28c8e91118219cb123c3157f2ee2f4a384e41ecbd11a154a131e11a8888513a27c4e4c707e13110a3d49e92526e5e91d2a42b84687698a4f44e97f2e61fc91032a6e2444e85722a1fc0ca848a913e7690d1123d499063a7214f2f50910615c4e9151227484995a0c54dc338ad08b2444f89bada4fc889621d24e44e44f9629a8a384f82d0ca284749491ea4f4a990f14a2c44893753cd99892f60ec2b89d3640555e45897a23c459890ae274b08c509f1352a4ed0c7104488589121cc54d5905517a6c909132076926628a915a9b84e45690f23a2041f9332c2ec86713a6b42696b27e5544785732e1ac418915cc889820c23148e8ad4642da58898aa2234aa8ad18a444445190ad28c41827cb118a3992509128e2b43f91d22226e529164344e8a798e6694e3242440c703d28c7b316204c527a5948a93325e1ac3f81529798e28c3a86b24c15cd923219715cdd98b0a61143487325e24c3146b0931fc3e8a11da454999922ee3384985711660852ac69b91d21e12c4782c64998e378122324b98811825fc8e90f2ca629526a85195a27c15c831dc0604c91aa4e885454b286f1166049e9331da2343c8530c93044483109e4c4869223d82aa6493121a11c9f87d11e2143c87127a3b9461924ccaf9421824c89a92618a5386092a0aa992264608ee29ca90910de324459621555bc9986703583d93521a4c4909221c46087926653cc51da2144a8990754f4325150c54bc3388d1dc3b4648a624c630768635bc998990ce4345093d16224c5185391e52849a8e1925683297a9b88313e57887)))))
(br 151
(br 55
(br 137
(k 8 26 0x38c17a6c84c4e33248e93f28c2a26c8fe43c08d28d374e412d090a958c05726ee989b85e5a4b088d212b793355c26e3f81793913a4fc668a517e5dc1b94655c999362663b82ae6497e4185e81fc8713355c5889b2fc9c8811aa58d110b1137222244bd13a3b41acc92664b8418ce17b0d6274c531671cd38ef1421f41b8870ee4982743bc571ea26cb7aae1dc9f0b113a3649984b98a748b7ae2324c789b2864fcdf96b306354a09112be4cc438264e410e648e31aa1dd6313732c5f91d10627caf17713a2de2c24989b17e72d372cc4e4545110ce4246687513a27a628b31aa0a8a72534a2a12494989552d2504a90bd3a4c7)
(k 9 32 0x12e2fcbb85f05989b13e4084c5152749e8b7a4a2de3f9330ce1cc455771776bc51d5328aa18bb84b131065a8e15eb78b30ed0cc3b561484a6af61da51c630b3274146b09b235ab286c86ca1e6a4a09714942dea8abe24254428c65a8e1dcafaa630a43ca2a7224a5dd550b116657c9312121ec58b7a7a13d16232484aa2514aa8baa822bc9cac619217a2fd5311a17e6c8b315335431c5e9261323b44b0c91ec2bc631d227a18c9c9411d22fc4f4b32c51513d1da514a88671320e91dd0f22a2f45886485e21e2ba769b89913657cc38c524a10cb193f23a274c91aa524528af06489105ea193d1b258c9f89d2c45988309b9462ccd18930c657cc196b14a0dcbba1e27c10f4dca315e27c9e94537620c8ea8e2a228e9091d28a2bcb588317e4948a9bb31e4cc9d9773062766c9a32be4fc4f8ae26e0c54dc4389f324770a3a42a081669baee15eb198313e33858d374e40b12344d90e294598c527217e648a162c2343258b31ce309e97730e5b4aa94938c9887191a4d43f89728e8888786583b9269289daaa6bc31d152d626e5f9331064fca391155c24431cc91422a433438d212c424a5f8a928a4e858aae2229e8589822d618e8ea6612e2fd430c910e5ecb69412ba58c998bd1822746293d51c294608c91c69b89993d1922c4e913d05298e488a1272204438992ca51c4d91118227c64a121662044485898a27caa8c70ee38c4d89d2423a45f8d5454ef))
(br 61
(br 101
(k 8 26 0x544c91944d89927a24a5244c93a4742756f2626284d8854542644a9412223649a9da13c3648d0be1362384d8fe2ce438649820c513664ac216125ca103699711c439330b613c4dc5705e164ab96215212e62877226294448c120425c25caf08e284c38b128e21c9f0971cc1871dc3f98309e16cc92be13661c871422344183b98a17c998ed2d615ce30999526384948987127aa79852823a48896111a28442850a2a3d4588c11c616238c870be224bd)
(k 9 37 0x719de43ca5a8e25c2051315e24c6083b0a617c2b8204988e911a4f4499523b8c50b11da0ae608cb992192929ab0c92a6909474dc2c40432be3e9522444a87f38c3b85493a2bca08c10ae0ec2985f21c0ca2bcd589118218488915112649611131de5e88d18a418329151da2c48e921222304a3ace1c62f49e811ce351c498672ce2349b87f18a304a110e20c8491d2424cca48ef2c259ca784d24a1d43088912619c9b8c512e454574a493a6493d2223a46083291a031a6e38c651424547491121e21c2383b06d2041187113a5894126c20c3b8ef292504878489491de5045ea4a484509111c626c4094a1a327a1dce33643bc57ce321e20c928a52a61dc898c133426c7313726225c3c8931622241940ee649c644c1fcb13148e93d06345432561282047154d922218a8485890921e45436484aa2664b08895145082267191d162549472621b4848890fe1889f0e33bc2c473021c5894f27a2a87909091317c438b115c17843a4a5dce309892138c3e8b14dc484f513742428e2c42a9c624cef0548ef26e9887f1263645884c8d92c23bc5893d3142c8ca08321ca78d90461248487312a4f89b92e0a89c62f89f2124744b889a8a3d4a58831423597a15226c848bd1de40838c5887d0b121d5118a66811c870ee4e86286b07744c4dcbd13e579460832f40f2136295512ca6497913e126628f50c54e46094109329a9884f94f2f4b195227226e76a124f43bc314a94744c43c94127a3149d0ef26474871a22454c7))
(br 73
(br 99
(k 7 29 0xaf9521dc4b9492961f492a9e1cc18a42192988672c62cc8e864a7214a2cd090c58c94841dce31664e4a11321323bd110ef2124753d1d21210d23d44c8c91221dc8491d0b66a8bd30430470c5b533182648b31aa31466c5b14a0d520d0916361c74a261aa304a49470c514a4ecb7a42504748994dc634a28aba62304315091d24e89289b2422a4649da1312f44b8370ca5843e87727a2144686919a17a6a89913644c9a8c50c63a47684693e27515)
(k 9 36 0x12e0ef51c8a89709892e898533244c85f06491544c8e92542438c870c959c55c4b8530be59c4393d1c66a86498a17a234548c51aa52492a6e212a090f08326e494569a314a62c8488712e59c778779ab11268cc58870c2494528530be314b39373252106b2842f4898810a617c51c9883726a4844c8a113a718870c959c3fa2221e44c770a916251c8899a0398be4c4b793d4dca28ed1372043149d13d3544255f06652c3152513143c15e2c53706643caf94127a53d150c5484139324a994d1329b91322a1d48e83b91314a878a593e57c2f4d50fa2b49f89d1622bce30c91626688787744438c87025d373147184b9aa4fc4e89f15a334198873bc38c38c64a6ea39460bd0ca17a62a262049290f0ee748ab8848235371322961985b2be2948e90f15c4b8892f44089d14211324a648bd11a2144489f21e47440963086274a90ce3b4a38b110e59cd9076a6e2c4999671422b4398870ee274a39822c48891d22607ca49152123b4988ce2627187d1322143f95328a3a46c8a115a2a44e8c90ee20487848aae3345285b0e621c7793617a0fea786c9091364945687510a43c9088104b1344f4650671e42448d4dc9f84089098a12c0f89b0ba4e44dcd91371c5670a796727e555611674f4898ed5a40fe9bade1b243c5893f0b14749288d1aa214549c604092230467226888424c1226165354888e92124546cace1947703f88119ccd08992113913d364652122847483897a9b885294314468ed18226c3a8ad1526547181f1060ce6a95e26e424988468d5504748b10b394a9e9152224e8a793e24a44c212264bd26222a748a11b29b8ca88d3541e4770ef4443555513e2749713d1422a48799510217a988e913a3549088d514b3))
(br 155
(k 0 0 0x0)
(br 67
(br 113
(k 9 31 0xd910a4d47688d1022544c85882e1dc30e2388d27a57c899524f87f0a619c0c65488522a5f87507f17e488588bd2228786c8a92aa4444492522a51c9d09e8c66a851c9e9512f44e8cb2624183f88315e5082a55116c5ac5e8831aa2843c8991cc09f11a5e95254c588cb0e62149c89122a3548e91327a2644e95a0bd474a399718727caa8ed1aa2843a850a1e52443ca912226451c830cb1b22f8af95e2240ef2c454a425689d0ee5184f8bf162528588d914a57c1d51123a20c9b058a1e0cc2d94106748443d11106454aa92517e668418991525243b89d17e13a8992522a1d48e89b15a27cc714514a1b42d87f0e63344289d12544413a13e92952224af93b16250c7904726c12ccb061c430ea15c3095d09e1644886d2ce4d43888e1fc31c5b06643c2f87717a2fc25aa62422a45e8a51060711369895f2da334a28a52b43b8a10fe51813128d8711c2d94b1062fc61caeb564d451c8e84f18411c3595d28a4d4bb94729229498a1e26a8885f22a14a27c32c508392765197a2262fc7709b59c27cc70c5949544d0921222584aea4a1463f8aa1421112fc5516227c2a4792ca0e6c381993a26ca39533bc5a45889f19cc9)
(k 8 29 0x14732caa8990c62344895a27cb09411de4f51509f1aa3bc9a93d1965e898a1e5249285fa221aa908e915e21e528cd1523041963f83f8a99364081fcbf1cc1962a8632261e5670812761cc6093f1ac2fc4316709b3bd470608e69e8889130f24d45194d1525141fcc918221e1828983f9320d67789b0f20d654a62226a087799a0e632d4927426c32513354b10bf2a61accb939081514888389920f2a38a32aa4943b85889b27c204a10b13342fc44cc92a452810cbf2f4d90c917e13e5e8cb292494548a51826383243244f9024e59709b62c9e840b7e5bc39851452a262b9550c390f15a899462bc07f59d45136146c39252aaa184311324a1065f949113152648548ee31a365950d943c3051114626c9d16707f2c6324b797e63832d3151ced))
(k 8 31 0xc3931192a39c645451d110ea17a3f85ea123a424a5e9b217a5089d0e329e56820cc926c60d130e629e1da2b8d930426244ced24228c6c8ef1c6262424909130d93b48e93d2a46a9111dc1c65e9431362047786513a2b4a50768c118c35877296494c595f2265784b1525b4a48cb9c64c49a94715ca19b31364ec38c6304aabe4549089b3bc38d4f0cb94f23a4c48893d28aa39131de2d8cb86e28ebb8a53866bc51d9b0a48aea58a590f1fc3996228e0ae7781dd8353c898e32765986a8ef28a09a97a2bc19911166a39c666c9993b14752cd798b2be1cc898ce1112624e87697a2c46a82c4bd3bc2765e9661922c4810cb3649703389b51c658d921e6bcd198b0e649438c771472cc08e71a8644c2344da2213a6099a06488e57c9e82f38c1da718e918c445a30a791138c8e9152121ac748fe24a608750a12944e86a8e326a60ccd9532de2942d8bd44cc7))))))
(br 157
(br 61
(k 9 34 0x112298a105894725cc509e274d710e3044c8ed3064cc2f49f0ef31cb380c51de2244288b182234a99ae61c5490212e9c95514c14c8f2ce51408e29a6e274294c71da26e1de298ea35e1529ba1e19c2f49f29c14c12e51c4c89d35cc51824cc6386b93e59cd506b8ef13e5887718e554879473343a626e2842d8951b20fc449a710224dbb0de10c279ae21c338470be1dcb398326629e4f8c732429c9b94614e5bc9e9631a954437677a3a264888b1a3214e23c379332a627443a2a1112f50f0d73644e4d52be2622c2909391b23a488a8e0971154dca71aa274af91953c4748891513a14a488d531c1525385322a18c3893311e444ed10f132464b18770de47426eb795311621c3785335c5087313a23a638d52be6081aedd8891422a484a6e43c3b85f24a1ccaa93923a54c7689d1aa5183bc2bc62857a8e2c476a6edd8673464cc2389714743c6395f10e648760572f4c9126164538e9125244a88d92aa2f42f535132234d70d51c44386ba8a12e4a8629021924e8af85d102478609ea22429ca119a1ae6383d51d2a42a451c8aa6e7682a21e44e9ae18cb11925182c51918e4f89b9312124844785710e2649c91123a4cc4f91514e3b82c4a743c2c429251cc513227ca29552bc928f527a3a4354bd2122748885888f46435ca399a0e9314c714511d2f4a715127a879de358494bd2725544c91d0973242f45b0de2429b89d2be064a42554af88914e54a122d6184498a31626b43c8a7464464d914713e324154a313a58c5fd110de232638710ee5549299a1212f45494214e4948f0929212a42d86f1b22044495f11a1d458826e6493d19a3648495d2be55c3e94625428dad1121dc2c5190c6554998810ea2a9631424742186713a23cc5077a3a2f4548811922c49a9372824445094a0b5992908892224644a87d23a2225e9670b623cd5053a6e59c4289d12e464668c7454e3)
(br 73
(br 113
(k 7 29 0x13114714b53c9b8c71da27c9289b95a4452109c9674c51d0912c45788f0ee21c4088512a2a42796d28229c5689f485490d224a4dc8911127231d3508e8af4c499111454122484c52224544f91d4241de28454a124dc9a8bd2a25285e9371524443188d22a6c86c93122255caa8c71524549299a13d4755f15f1aa17cb78571de1dc5395713e4dc63a32242474849190372a4929550c60ee778bd10e59c9f86718e294c9)
(br 89
(k 8 20 0x6a9aa38a6e62962266508a90d54242a4ed0b123ca289d12122a4742850931c18a8a9320d53143151d4642f4e9091242264be88f21e3a458863a3a4e45e94515a528638a0a624748c89d24a6b82f53726a4644789d3644f859d3912229c2453718e2b4315252aa24a4f94721e4c41dd1d13718335446521262274848314d5494879115f4494bd053cb11ea908c713a4f46a9411253644c8e92120ad26e4e4b10de56c4f8a723a1dc63a32b098213a4848c88f119242a29250ee1623648ca6e284474a92ca31ccd)
(k 9 34 0x14e988ed28227c4688918e1821829a86095226251c548a5314398c727229e4f89bace90854c6096b29a5fc3194111a4e45496713e909b255456c7aa923a44c53d0c127a8885653735415f115354c51166b8d90ea264b38ad28a27c63a3212125c5293723231cef0ad9150de18cd713e2b69a80b13259c27ca9121304485470b1444b18539de31caa99a01392e57ca38650de22a22a9095117a224af14a554a991135c438d906b9024e4b29092222746a8a9232ad87318e3b4c90a385ea2a554ab93f2226b8aa94e2f82a46b9463349e8a51da3040acc72223b89881dc6b8a74dc588629de0a67a8cd4849e8e90b13044f86aa22878638a78ef4646486f28e52c53d112ce5548aa6614e29e594319ae1bc9b8bd9da26e14e2aa548565749c8b1aaead86b96714b53d3f06a98a365190a73bc23d334943551930243ca08e927a4c46489d1326b95527e42408c9aa9089ca2a1c4c510a2244c9091152f4af0bd18a928464ef514314a91423d44644295524a4f44693f2b413a8c98211228c810e622a2422a4bd322174aa93927e3bc4f87329c14e1aa62a42214314314a7282234c109ba427789d24a14e9f9550c117a6c93d0d94256106a93d0de9b8ef13e3046b8ee19235d110a70691aa6289921258c889250ea554569331de1625791e06d2c41b4569111ea22cd70c62a43b9652660a927cef2aa49429cc133429c9993d22a18caf91911e274548999aa35cc71450bd4dc5195f22a324ed1ac14b51c379872bebf8cd0c924a464848d915a2a429cc119a358628cd28c2a4c70409923045e877921212244929aa2b4468a718e2a49f95527c354771192422b8778e60d60b111a3146b0de1b4428a335ca28c723c2a4a509754d1d)))
(k 9 34 0x5140c6464b12222846c8d524a2cc2c4c109d4f4469ae2a45386a97a14e39814935547119286a885727a2f44e9312c4514a714354cef1152663b8155191113bc9a8f535c9e90f06e0f2539a32c415f5fd191ea6c82ba86234334a929e19a458668c6494998608e62b48a84716f2cc3387714a4782046a8988a38a711223c578c94843251d12e778a32a618c545450a71cc474bd0ef1c41e49f8bd2ae54c47a6a4444644b8bd28655c319b25882c4d72749e9255841525398e15f23215c4a93118c0c66492e0a388e318c71022948885709e12c24263a9627aafa9e2fe31c6f031a9e494d387d0de465af0972be778238864fc509570ab98e3bc5883e8c7112112589921bc31ccd04bafea396f15e19c9f8d612e192638e623c12e648ee29c2f4a595f222599c60908c91324e4c097e17c3b8d714e8c8a195f474304d514a2f46389c9153a4aa89c9da11d2c4d18ed2223546395b4f456c9c8d515e554399652a29f855c9e8d72ce8c85fa2a2bc6388aa3a4853111d1da31c8a86aa7ad581ad6f27e25ca88ed18e2749a8772621cc631311ea3548e86315e50c4f48b51c2f48c88c9925184e9212c23b4ad8bd2a62866c9451aa4e41434843189d1aa27c518cd2c4f528e44474a1e1b229c4fced11e2bc639892323552511904594515129c8113a23c4c53d1211926a8bd2a6588538e6494639de058a625b451d211b2355670972be61c5382c5211b25f88ea1217a334a950c5bd3534628ead86a86ca3a7a898a7a1922f4c70424ef4e5110d94543249a9111ea57c588a955c2ae5d4b114e274469633021e4518c70b13343249f1aa8c855cc91461923e88f14318c538ed1573541acc715e929c643937)))
(br 79
(br 169
(k 9 35 0xa719656c6ba4a354668bd16227e6489f93d1da9894e5690e4e4c796f2ee334aa8a111e5fc578b10ee718c3b1223abd850d571bc474970cd152214b189315e2f46093928a4246c9c32aa25c9ea8e071a62564aa9c32129fada28e5cc259771824e4539570b625c399de2aa58c4b8cd1de1b264a6a0cb1c6aba661b2324848e319625cabb36099afe98871a4a17a849491dea58649d224a3044a8a115e4c41788f0c129c4d87711d35c4b8ef1d2294668d543429c4fcbd0ef51d1115731c61c61d4313a11c718af1aa334648d712e2c46393328ea780caa389b14633404d32c9287511226d7307911c668d909104729c6690e409450e635417d23a5e96f13632d872aa4946c8d52724d43f9772fe334e350c61c8f0ee147196294e185b0e6a18d725c35c6f35e12e6399b2969086c93d1d23bca890921a52c6694f0e34cc6393513a44476abe17a4849a851c5394f2c4cd8971c61965e8632de14e9a8af4c42b4e90ee162778c74544349a8438304ed29d250bd30e55cf528a1434d4b1125354bb89292e2728e88ea7a152272a191e30e3b85ea9624aa48a194f30e514d38932b629ca39de11e74890a221d24849ea2a24a66a1e0b113a3bc5e8c105754465c990a93b48a8499365d43bc3b89b1266bc6392512e8e9430c113a46aae4d4272648e91822c54f037aae9f826a9f9621aa9c94335c4fd9b13557c4749296f0861d43f89313a3047688f19a5149e94343d13)
(br 146
(k 0 0 0x0)
(br 99
(k 5 22 0x1da304a28bd14e50451d7714f524b7890ada26464a6629e988e92122749e91526a2268e853ca946457d57)
(k 9 39 0x19209aaae25d431574cc0fa4b98b11e21d510ad45432d4f4647688ca82192578a51132f44cd0d212044d79325334445150f0d9286514479612aa504b790d2124545ea3a23238c89a7e14932407d25d332268c9aa22a598a19390d5474bf9112b653cc10aba3a26c498ef1423a49a95b29e4fc4645e90944c769111094543386a95e2cd3d03b54321cbb82f22262c4b8ef2fe2cca78bd21a38c6ab0e2324cc5e88696632c608a1b0e23d2103251955c878ad2c256cc394924245438c219650fe56c528c123aa189f8ce434a78b33342c40c14f4648c62044485e9b213d65c4b119275433362de3d86b12660cad9112a22325047496d286564aa94914622c368912265bc9a885212274b294514a3246695b4fc869ae1922b650cbf8852b2265311da02b62388329e5ea622444c4a7112122a485cd434e4224cd1434cd21132064a66b49392c626457812258992988bd3bc152658490b22eaa89492ba588cd0a1ac2109554844485490a1624885d13256c5695765450c17a99a422a57f0cd2cc474a7a822c25fc578b32821c45e942234e30a194f2c212c468a32b62cca090f3bcd5050d69356154468912fe564449390bd2a49988514a35c2b4cd0a89526aa42242a08993d40989de50c4d56f2c4354f52b222454a42604a08632aa5fc469390ef4ccc105444b94b13943c5397a26c3b4cb2f25042249c89a56c3055f1335544987514135477a42136529491ae2649a8cd434544b685b4e32e653cb788314ea18f5282584ad871a1e1c69a8d7364485090d545426252cad8ed1ea5a4aa8d519a879992c62bca08d92122ae5fd155147484c4e34f465c544b68cd4cc6b95b192262778a79572925b4ae8af1ae3bc9c8d918256d351772943bd5511214e53d611d25049e9154443549c96128a66caf864a6656c9a8a94fc14919a8796f386604aa9412128a8f52be3bc6c88d14e2a4608a51aa4344553327547))))
(br 140
(k 0 0 0x0)
(br 163
(br 99
(k 6 25 0x11109b17a549990a74dc5286713917aa094524c54d092220339369b8d719656c778a73042a53513745498a422744c8e90ef1ae56cb99612121d4c909314e2648490d38c19277a3a2b49e8ed)
(k 9 35 0xb3871a3a56c2d243c48959132285610c923a2ea3249b0471965e84b0c633eaf89088514259c358371da5943193543c5648d0a7264e3058a422f48787936452a8619a2d2484b19970c67189b26a54c528c93bc2ca988912d62645288914e6b8196364b087950d211da4d4428911324e45489094e7a8e91214242c2988d91d28a89a9315542f51109c8d943d3d064832c472c5152744753f029a8635ca084b13a424468991de3b43291127e554448e92724f4c11212725046c9091d24749e99714a25c65a8a19228cd50878a314320d2127e3bc5289b1aa32c4e8e92224d466a1a17a454718a729214a658c91d22624e93d28a444af145012e26cb138ca288943c568c92a621e7a955282908af21235c27258826d31324aa9852c22240c08d66296218a5e835afe2720ca648850c266c2e8ad26c98879136614c52b65645389c97a554e30c91ae0fe5e94209622cb30d712e3482b91a1928489c90f12254884951505210310d717a192b09552f2a788d2821753509a9927494d4dc2c49d0c91624c84d4548e92ca285370a72c44d8589665345ad3913220c29d3313a3d4d905881365798a20c4281b12a234998f2164348ad026d372bcc91372a4c885d03587d0a66288b22a21c324d728c31509484a09aa4f42724c4519c65151d05989b94e1b299a42264b09312c62749a8d71d286899862a6e0de5888691a4d45484842a6bc95d332244aca6e4094e21c1629b8a79664746b8ae14e4dd411350bd4dc6b9ea26a3d4d91d21b2848991922749e98213143ca48af1ae584868d510d485110a31661e4b49590362a4c88850ba162448c111a364b294126621e8e88e9324447a90d2aa66815c15cc51626144dcc91ea136a488515a334b594d4844190d1d24447193d13a5289c8c91b24f4b094513a3544c5332b6424325354fc93))
(k 9 31 0x13d28a1dcbfba624a7196743cc589b15e31c989570de2e27185397a5849a9631da18a6ba4a2bc4d8990ed4c426c6288f0ea1645489d304314d519a2b401bcc537e928ad1424c4e33163545794635c4d9921822a4198bd1c663838d251ae13517aad98121a628af1362b44c8c11254c47696d19a1f84d4a72c4304294a71625545696d4cc29c608e916287a6e2cec78870a357c14ca58d71c651458871a6a50498856cd398a4d415d0f1c61bc6cca301b9c6648d395a55423d5f02b8c13245794114e6b8494c50a95e4478ed10a3d4578ad29457c578d715a6a86295b4cc3251508794e554488c90d9167314d70a962c9997a08b2c42c4c91826684d8a93a638c5391517a3246b98e9ba421922c48884cce94dc6384da1217a2c46a8cd1927190d3bc21e4d8ef4741ae1dcc8a4a2049a961132504438ad2621314e4b897f15a2348491d13210e6b88694a3bca70d7116588d513633488869d3710e444a795b0b63b47799213638caf10957c34e53a669f82d88693928a2c49726e57c2f53510e2648787515a1bf4dd150989628e89d0a78ad0892c4a30872bc548519371ae628989de1ae4099224a274a515721e5bcaf93f26a0574c43e95f12a224509411b29b96738c1574e52523a152648e91322a28a98e18a35c8f05195a3b8549aa2be4dcc1058946364888c13341929291d26d13))))))))))
(br 131
(br 115
(br 144
(br 153
(k 8 25 0x2a493404b38632fa55429cb10d198b12653aa612ccd8671512aa4fcbb1012bc53d471534e44dc7b0a920c54c5792e054aa62c481182464aa883272254cb0cb3345649f95515e51ca98652f412a488a8a02524a19351062ec8c93930c2a46593e04b11e1128089108f2048c8730c58b2538549066086708f2bc1822385491e4446697e15e2047d0af151444a50c111a5085791509f2c4bd0b117a2a495111202619562aa19a5489bada15ea78a9aa229e336554c127c53d3f0830bd0e1ab2ccaee11a11e609ab316c79370c113e5a45ea9e14f304808a112e29cccb462b2332c7a7e27eb78c350c5b5494a42842ec792222c4305290d20f62ec50c9f26e2a2315552a6184a9292162174bd159464d5)
(br 161
(k 9 28 0x2eca90f243c1512a4bb0a7304584b10f2355470b1142304b088f3142ec54c8699123a61cb8a824085eb2e21a5f4508b11024fcc4ade2f65048e951524204549394d451c51d7b23a304628bbb464fc9ca6e09c952a387f17b2c4b695929e26e6284dd472a6448a113e1cc478d51670a95444fa82515790c514e2fc3988f28a434c196f27e668284298a90a120c0cc6318764cbd0ea654a88072549065586910e2149f0fe4d4408330e62a2234408d611e19cb109f1d415e448e211a5085d86a13e5398213f284a318909f584224c10fe474868a73340632a57d2a21fc4681b09e19c5385448d30429c3306112c2c4750a93342a4bd2fc0c12c49f2a251c5e8a32de1d45faa61521425e8810ea474c54a4176304bd30c234519992aa27e5095321e51c5e860ad22a6b78a396228ea492a1412c5192524681b0fa22443839a1a15f6cc4b2321c4318869372f44784692e17a3089f89f2a22bc3194611a4d85e8a32fc2f43085d1360c626c4387f0a628c0d93710a5d952136a984693928e23cc695521e4743a86115254c4dcbd3141cc2049f21e4e4b105daa22a4a39415ac234c188f18a1cca50b11021465f99a2526182053f2b251c9536414e2843f8b128e54c9a96b1220e64a8398ae10629cab03593e2545591213e478ac83391e1cc7a8751229c846a6e608971360b11ccc508d25225c428ab0c5284589020811526294516223c5589f29415623c5784b1420cc5396b1532a49b982184564c51023689b95330c26e6193f28d01)
(k 9 30 0x5bc4986b2aa27d3f15e518c51aa0c529e9f8bd19a304588d5151554a497b2f2585830934044fd3928a43c28d350d528a478b98cd9465bcbb9474dc10d3149a8c10fe504668bd32e624b694f1961ecd3ae618cc98a626a2aa6697510154416280853916364409821628a853caca024e41d85389329429c9b314554d51961160b2608950538fa2eaaa8912a41f4792a22aa528d915115618ccd0632a2c585f84988912a25c8a9966ac5284359c03193e658912c4668ab26c28c65942122868d512929e59caa87524a1969b90d053244504d50c125422cbf315470910d50921944355114b5049a9450a12ac2a42f08b12c2183b51c5195e05351c4d4cb18a5e83042994e2aca38c696d1b251d550a7284314a79251b22025f8c1204544b68539b286862848a1a57829ccd28c0f2a89291626a84d8aa9824f85597a9f81797b27e2f49c9860932022848895953c6084b9865245cd4514f364a889f24a3542e663cd994e1bc3197b2ce25c4fa8e12951d8b08726c66a1ea98830539195443888d0608ab17c53aa21f53f24c478971512bc0e2b997e18a9a87f077684cb8a9af20529764999711e2bc588bf09354cd9153454b795509364c0ba5394928a59c558b10a715e2c4509823266a94f13f57d470a7080aa64993613f29cb799a08f29ca2a1e08b51c22aa395314e67c87b2621c5f8bb29668ccb17a02ecd91aa63c458af1823355120232c3f95532e5e4c98a722a2f29a99f21e196a7ae623c8310127e554a49670bb18aa88a8a1a23ca789baa62f48798616716721a564bb544544d913f57ca596d0c54642acc329e5e48a9012aa23cb090f60d6b)))
(br 134
(k 8 33 0x12912215d4e4428d52848e9652aa50ca682ec4e4bf0b6a86768a513924c6a95264c2ed7315b53c4754712927427d5311932c61aa219ab08a38bb43cb892504fa8e17e54d3f1322f4409432e21b4ae9d12ca694ca9426a4c69b117e334cc9692aa0754e5511515b430c71050a8eb88b898d2f458c548c209d29d0f09c9522043f9192da2fc428bd13a5c4a8b020a12a4a1a9294850c50ca917a9c98110243d1d09f9762bc5649fac61228e89513a2a2668bf0912f4544b8a86264544814dcd911909ca52264518ab15e2fca989f17a55461a7e684ac88c93a2daa38a5139474929435044e4aa9434d4244a38d913258c4d4cd1aa32d1115b2ca54ca796928e5456b0284234a7314a48a911e21c4b97b14661c889b22bc5e89293e5b4af89ca8658c4a89d14a334558991aa5049a8cb52c204b894f296504a990f28e26545)
(br 94
(k 7 22 0x20454a7e6c860a96634505752d2182468948e21b2b38609674e4204c507d54c5d4609432ce879610d924443d2513924aae89493f28a44c629492869a8b69432e21f46294527659c6a87115654c9f9491029982862490f18619ca49331564fc5da522049294226a03ea6a9488b15e584a596717e3549b8ad44c5d8ab1224fca49620c50a343cac9492c227d5326a2acba8af1aa2448e96712957515)
(k 9 33 0x24d29304b38d51624cc3340ee1ad33286266a28a731e66c4cd3b2c257c24c58c834a4c10515293346a8fa4e51903999a4d89eaaa28430c5449489d2c222c5f8234498a70f25b43b8ab11600a0645593d2da569751332c415539405190949511164fcb10b2888899020b389f14e2ac49929162674bc8810b2a2a324e4bb28e266aa9820a297e809592c25e49c87928e4a51513b10209f4542ed192a2998c32d622caa853cb117e57d13296658949150b14cc5388a95a51c3d94b13a234aa99a2944544f8c3276182a1999296334a39392aa48a6a059d1527c438771024ec568a51562bc479551223342528aa262925f8ce98652c9f9434d5530608b15bcb098a18a28a6099b1462942c49d35252423cad33a2043c95319652ca39552a29b8106224bf149404b8847a721463d89c90e27e5889f0812525d860d433042ecc509b98a304ac9792ce4a44189f15a2448994524d1928e08f2028c87b3525a4acace9993b14611e9b80ccb49573049b8a3276a18910bf4fc3e8998bb314464cd119504a483192928a22cbe8bb27e4ed3909f5442ce2fd33554a3a6a28614a5f8949011f44fd710bb20c56857d293045246c99a2865c5392f21b24e5670d923c204c506524c515472268e84649a891306554ab9470bb23a4049b8cd27651caaa7e2865197e2b64594f13f27c0ba5f83e9da0e45295928e9c97313526623caa94730420c932ac29e59cad93d1461ec4a95f1764ed3523a0becc9573165f49b94732c0ab3044f84dc932ec4a471464bc91305391d4fd412aa51c568b111e244ae9aa0b8a6e69c9e951474bd89f2ce504a288f13a32cae860a6a2ac58a962aaa98a12a45ac9d9692b232c9c8cd0a90ad9632a2549963466098b18a60c24d1314230d292ce4746a94b2863650f09c8a7aa65646a8bca52252a08d91674641cc5388f4ec54d0f14244cc129226d25))))
(br 97
(br 157
(br 119
(k 8 36 0x88849cab18e2c28785b2be5d8c515b54c4285899a2a2495651aa5149b89327a0d2348a12a668cb697f26e53cbd88511214c398772ba6088717e22c5583cab61421ac5d9af1572b25450f15d4f42ed370a15543047717e111272ad9372da13ad58fa2b645a4e2bc156ada7e30aa1849cc12f456cc513924c2ec2fd3949443d454a42742ae3595b4a45fa6621e4f4a89455244dc16c9106f3045695f17e264438b118a2bcb18ab1267485693338c6744cc609373a43052913933456d8d0b117e10e5595f59c30455b0610a3044e5855945153d13730a4ccd693919aa889a9395e51913909ca92718592ae091544950da49c8794118a2145e9451d24f51d)
(k 9 31 0xa51760d61998326666cc39110a10d949ca48cea323788c9c62e692835850a522d83183251938cab0a189d56c9f4549c9752ce2bc294e90a893eb093f1153b42444e962192254c109d1ac23c930bf4cc12a5697527e25c518ed0af2c44e8a55140c1176a292a28a4e8913063b49e8c9464294bd8af8c654c499434dc2c45ad011391ac5289e95a4dc45458a8a24c8b0b9a2a16149c4e8cb27ca294917924c9b88b43c27412a809791322b45187527a4548c96d2a2184c907d2c47a8a509d51418c3891613a464c106092a2742c5151164f4a897914a2aafa13a156132568614543b8a538c07d274468cb44471919286514388990af30529087a2266860893976274588ed30624c8793719a38d550cd0c127448a4a9a822a888914d411c9c89f1222843c9151390ee2a611c8a8ab26a4f8d917e32d290bb4dc304d549c2c454d27182a1894ac62b4306a996b4742444a5355244dc214a48a9982948d5116878609412729297a1112849a811e6497622c748bd13230455a4e11e38854ce92b43b464a4a3063183251117a514af93f2ce284e31251d2a486689113a2f47d0bb474454a89111323051931c0bd4dc878551121443896127e272454ba94d27a4652728c998a50ca474929411b224a718a0a5226a1154d53931a544ba9623544049d142334c5))
(br 181
(br 119
(k 9 34 0x9115e5888312a1242e9590ee4d44a5330af292569511aa275152823d45e8a50e91374642bd1d2863d45e8a526a4c8710e94fc4749988d2c22f43394123253c9f935106294388ad5144655d0e9282244850e94341dc9495515a2f4589353040c72668a9753a44396313a4fc609422e25fc438bf286434aa8a510a2848e99a13a38c3a5292f25c4b094d26e4d4a79550f254c464cd2d2314a18a13243348a8871062fc4a8bd1223045694315d2850f0bdada15a2c5832b215a4499513f0e44189f8ab15f20c9b9762aa3d850a2a0f62aa50a9e1772ecaa8ee3122b65cca4ab22c4aa91523a488498f55a41e5350578b64dc5685717e23c4186f4cc664d595f2a24d50f1331621bc5095f2b64d4949821221dca4a32292039524b6a7e254b994d10e314a787914930253c569265a4608a795e27e5355121e0ab23aa495b50c2bc43a6a1594cd8f325210ad959302594b094f21a4d53f19b574325190f62f47496d2ce55c2ecb39821764d4910b14544fd4d18d4f41bd7f0bf54caa9412c638d11008650850a2294992504a293d22a162274ad1552f421d7f1152528785e8b14744747709d3022428a8b11d42ae56c2b8aba2250cc793f2ce478330888ae11ca19a7112284c790616c2acbd07718c15a3b87e16720cc795b19cbb0484bb2844e98a060976324a115a2448a8c51321425e8a52a21063052108f2c4214bf4cd27)
(br 134
(k 7 37 0xf6544770da17c6389d284a18871566046a8652da504354a0a225d88b1272f4349630e23345f82ed21063ada32c21ca10d2335293044b836529264176558c60d928475111176514a509f9430aa4cc52a4249c4387112e1a4b189913a334c504853f2ec4fd4121e4dcb28ed132242998d92c6489490bb4d42521a4c114a21c4b8ab1261d49a9d206093a5da320bd2ad1d)
(k 9 31 0x1d29390f1321e4528772ba5144dc939332ba5a44547d1a4445672aa3142b4930773047a8af11132c314e317b1168c88a89995ea18bd84cd5d302584bdace2861dd6f2ea61ca7865a1e2da8895f0cc98119954d5908b554455790c53245b5191155844ccbf2be9b859d33192364c69752f2464b095f2fa454a196d2dea889991929e454af91135440487a52049a9e459691123243b88730668cdb8bb23259c998d914f54c7b0a192253c50c8b5344a4a98d508660c498c91762b4b38771434cc5095b29e57d4917526a286948459823645d858872a281a4a125437ae62fcdf96d0ae2c4d594d26a6048882b9961765287b15b0aecb9832664a46a88895693a420892b4a49191824a46ca8226649d3d0c09222c4a486485885d8419c6214569515b4215490b166c3a82c91215e488ab484328cdaae284950e35047482ed21444444b68a126a3a4a098310a3b5272c64f4b297f2529f8564469423242b639a5218c239552ae53c9e937292594bd846a2a22a748202378478aa2341ccbb2843185b04b06616cb990a2641f8b988b0632b4770f613355ca5047086214ab07715a11c9087d08b4047487615d26aaa95327e1f45705da22294ed49cc70235452de454559492d258cb28af2a259c484a1a7e4589919214318a5bd372ca5a44c92a3a42c46c9692c6454b29452921b2a190f0ee3a4648991769495712149c49d3d2328e8588388458e3284418ab484b184b89327e5645298927a2546a8558e28e89f8590e259c9995d1422865790f26449c9fa2224263818cd921405d1e4878ed564b288885898a4491d1270e26c88898e1b29e86c932488588588bb1064ccc8a421754912909318e29455959485350939b2314468a126a4cc3c89322274849d2126a5a4ab90f2c64fca295918e3b49e9331061dc11a909421c45789910a5684f5272420ab2ec8ea5227e888419294cc4a4888bb3b44a50f05724c2bcd9304bd)))
(br 169
(br 147
(k 9 27 0x4fc224a310d4d45e89910a2fc272869871824d4a091515a2c47786493a35480ae617a2d86306f1cc40486866a723d83bc6f2ac51b2e32428c478aa2141bd552ea1963c93506d2743a48b0908de8a88706c92a274bf1152ac6084e5212c43648698a0b21b2448c517e214bd058a6a2f423d2121a1cc3b9221422f49f88f13a594ad088a2a3244e48918a778a884d0749462b45892118a9a8d91214dc559432ca808274ef28a27c27cbd22a22a568ed0aca722850d0c908727c508ab2fa274b69151da3a5110ad1daa78588c953423c6ca021924044f85b2be2b43b8751da315350b2ab22b4609011da4d445a6e21ab605891e505110b61626c8378ef14c28c470ee22c12a4547699b4448688b31a0fcaa85b0c91a4808808eead860ca331426e5288732c4d4cb92555c32cb28ed27e5685588b12a5f4518b11221552c5151da4945690f047364bd15c5cc428630ae16c3d88b1562b62986097a4dcc70bf0bd2ad33)
(br 153
(k 7 21 0x488ad1623a42b51518243412a4352154413e1822450d544aa8b115a45474ada18b54444446a1a1b290a4a13ee184a96722a6284358366c3647196d1d25e85787707724c2ba6e15e404648ad11e514b188519a18a8a89d24a4d4bf090aa22da3793731c2fcc196705b66cef1352da15cc28c51d266c9b8792924fc5e89318e4943b9291dead95e27c668c705e17c399350ee0ec659c315a264428658f616ccd95b1de23c4f)
(k 9 29 0x4844553518228c3146098b29ac18305290b7a722950d2822c4c7901404b14a45e91513e318bd17e6c85e98a272d986ca1a5f457823ca515e1e460ade08b2c44e4a110a3643645d38d2110d3b44a4c904e93e32417a26a4230486a6a1ea1d24046c8c10528d92b24049a8c9182dca429c89d2a24a838c8ea4226a324b12ca3b4c38909822744d50109a5450f50c4d42f8860c137238d3524c0f56e462941272244588a5484768a1a6a24c3058505fa861b23147189326aac8948de5e894a3a3a48d1292721392f4b08c92a2879494f44d42c48f08f254448a14444d460a4a1dc4e44d4c3a1e10ca094511d3a4a88af24a304b19de31c15130a64a523644594312a31c12917adca862a2b8a425b44444a9214d466c0bd213140ab4849ab72aa82aa48a42434b09651da5fca88ef27a444222778771461c4578d914231490a522685fac60508de23c3b89338cb6838cb2a1a4442799b4a443890a6a4f4122304669215446c88d14207caa99b29e9285b27c4e4325212b44346495157c27a4e490851a866c8bf1322b455847982252589410379b216c5595f162324a0965132604b4aaa21a3152518e13277a3a2b22144742b9b23149a9113a53f0315d30be1dc9316d0a11225443643d8ea908bd0a52c44c8e915a4f4525010c65188095118abe89293f38c494ef058c9328d150869b276812a8095727e3bca31c62f4869254d415b173544c5484b18c127a18c92851a72242368711c64a4579920d938cd390d37e1622bc518ad1d715c28d150d9242df92602e808c11d73251d09a86299240448949484318ef0ab4749290d13a2bcb197e151484ab92523a4a4a496d10a18c5e90d07e5dc6c8c12863bc0ba1e31d37)))
(br 187
(br 135
(k 1 0 0xef)
(br 161
(k 8 33 0x1152724d4d19850ea4dca08e935a4a445a2a266608c929a274b78bb27a5796519a2844a4ef05097693850aa215b0de939972de38c7685b2023249aaaa2147a8d911926a2729494910a6544e9454344e44898f27a5e4b4967282364142868bd1c62345193d282455592be4cca69011824658d10d12a2f57105194a22c8a846a6a4a4504f50896842e2588f214a4289a929304b489c894aaabe85d97357ca682bd3322a38cad8284bb21a38cbd0d54a44a4f51295a5590e34645447195f2526484cc9cab22b2c68790a34a4a68b9aaa2c41064f8bd2941d58717e11e254c917557cd90af8c6504ac9332a2465491871272843d53915e5bc719710634dc2c460a6a26aa6838a5280a42266524528f52ae514b38a327a3bd63)
(k 9 43 0x1de18a5d8b6854521244328cb1d22f4608bd31631cdb97b0eaac8e9202634589550c9364658f52f23b4c79714e4b28a8a221372423353932a594be96d17b554db9834a4435670a8a6eae89d15f6ac48587139464272604668b149c779212da1e54d1292cab1888aae2ba1d2b39192a255c658f51b258cb89114f40ed4a4b999d0bf846ac8b995d19d434588aa17a52894ada17a7786ca9a1b2658beaae1de43494aca93880a3258d451211633bd410b991125212a658589da334101665512741735550155c304889d29383b98a4647aa6a5255b03b93519240419963176ad87b15e1568c9c60aaae6674c097119255c468909293bc9e98f1da4d4658719b24455b13560c4d541272525150628c727a234b1ab62bc6589c89913a868630488c956cef22a534b2935292b783a5bb10128c47a9e0bf1ec09919d671424181969394f57453c7192748420c6f0bf982504a79115cc9f038d35484af060a4253cb692a2ba9e8578bd24e62c748b136e5044a8a127a8a8558a7a6a38d250b489f455491151273248893a58c3241121e47a91a4d4259632725fc9e9111aa4f97d13a49ca4890a5213c5f8e928aa882bc334c92224e4ab8cb242245352c63a51918f3141bc38c830835144a45708c9c654571292242b387311e5cc771190af544a48a89aa3345f8c51562645084ca9a24e528a6888aa2315211273a42ec5296f26a56c748a15042b64fa522ca52446511119504a694514ab18378bb26a2945093a8693704e48091159c86a4e53c9296312924e56c889570dea8894ae262c4a4e30d7aa2908baa2a5241ea2f4831762ac748771c69a8358c111e8c8cc85698228424256a0221a558990f62943b88f12526a5d810688a4a4e9630ab1da8c82aa2ab98479191c675c3889914a2ad3731d33)))
(br 135
(k 6 20 0x6ca724850d13940432915143524498e30e32f44755713a35450d4505ea2a3147693d29e434c1a6a4449293734e2be9499b)
(br 175
(k 9 32 0x3bc13e9494531e59458a32574a683bd371ea9c8cb2fe1d2a489bb3a2b23bcbd1495e44fd550ef3144fca28e3252868a120221aa889b886a7237e6ca7e61cbc8ef2b2514d183653f3d4c787799260c5ec9f9554e4315690b14648094d196908628f517eb389f99d4d4ca97f27a21a2c2182868bf18a5e88681fb026c8b10ed5948089c96571c4a86ca322524e5ab1296143654d0bf4dc272bc9932a25344898318361cd1a4210d4e4a29962ca32d3d0b11392f4a8a6a9388ca9217671ab61214a4809191925649e85e98e4d43bd493561deab84f0c663c4f98314936515022ccb1b25fcc297109c93549c8ab3a24c19cef56cb298f1ea5254f074868d3f4e486959127404779710ccab26b4b896d30a5f49a89f97913e6fc7a8611dea885e53753c314d50d943443480a8a9086c864a7ed5890aaa5343a24fcc494d22a9094f202a094956c24e4fd3565424c908b893f2cab18c529e574b38b1a1a27e9a8ad9965251909313ebf8629192822f51d11527eabae60912141764f8b7a1a1929488c8c2524529b221a2f476982182a089caba17a34894a2a28a778b12022026acba95d1923049f9552da53d351ea13f1464786f2824d49b8ad14f2c45ccbd0529b22252912226e648b798727e382949ab524304d50f53bc364364bd435211292b64542b6354ca8ad12263c8aa424dcef2ca1c4768e9192404ab852959146594ab96f0c251539129524364c50bb1620bcbd29e38c9e96328543)
(br 153
(k 9 27 0x1494645644645d9aa908a1a823148a84f9492a23346288f22a9a850a4e1355246aa221432da90837982314a69a71d258c4eade5945f42ad432da59432841a4e264748d918a5e89397153c365ab3723d4be979302444db99734e49c589692de908a79792fe284b29b72c65bc888891b2928a1a921568c8c517e948a195109513e6a967196464465490cd4d43544717e278b78652a25fc3795712a63cb1847a7e32c398c52ce464b99b31dc4643053506d12a908bd14a2844c8a1a4e24e2424aa9a3a40d953c9f9351962944c93e6049c8c524e2fcb7a5226a2949c95d12212aa892729259c66859cb7906508c50d64645f5731dc464355512ce534c792558d0d0a104ea222f28096f2ae2f4aa9630f223256921126057244bb1493a413a5d8bd45429e869572ce58caa8231d21e456877126a88b39211265090662c52820c5929a594b69350f22ce5d8419d24344f9550fa3d45e893035a4e554a686f2843b8a50a123d7318b25cc700ccc718a4547a8bb28222486949484454e917e21a6088aa3233458820d1921a49c6094d17e4e84191929262cab841a2a2fc7a88e19234e2ec4f957284628bf0f64d4478930c92941384487a1824c8e916217e8c98b4a4ef)
(k 9 33 0x5449a8c533661c5697d1aa274429651de3655912a2f4c0a4e38cb695112761c154ab0ab5c4c78359ea5cc928ba97d26a274588ed24a24cb8893aa288965074ae6628b98d94644d40de948e3232648bb3bd3f15931269cbf8f53163b4b89392ba654749112caaa86ca9a0ef594658f52222525e95513f4e53d06c8bd1392ca4f48331639e718cb27c628ef31ea785ec518834fcae97f2025c4b292529a4e44fd7312920238d3502d8834fcaa8a366c27c5b57324c30e9496529a4042393523262c6a93d18a3bc4f4a312663d4f15a3b862d3f17a27e9e8a79614d4a698f30eab8768c127e5447a9730aa2747189330e25277850a7a24eb693513f464c70c0a52a48b98a12ca274558c71aa4d4748b112138c27cd910d444ae862a5261ca4a822023a46c9492824e4c58aaa525f8970634198833643796529a2ac669412e224e6086ca32274aaa1a55c47421ab29574a48c8f529a364aa8868bd29e574aa94d5cd3f05951d24e3653f4f411d49d0d13c5445649e8baa1a8e9012aa505af06c97a5f88e9413bc4e54912e4d4162478c11764049a8af0f506f28438caf0ce558c50e3292504d50f54a438c1bcaf292868518833642ac2bc6f0ad1ac3f0a1182162718d92f459c9709c929292808a49421425e9190ac8ba15c719b206308c9391932425c15c790e6528578e31d42947189e2024894d1295049a85584731e3548c8e3122294648d935e5243c8af25265c9f9764fa42a181de948558d529e15961ca78b14a4649392de30e4a8ac9de908ed07195e9a880aa226a5249d50c3b8c734e8a84684e9de2528689499a0ee62877a224e43bd9b13963d63))))))))
(br 157
(br 79
(br 119
(k 7 26 0x2a491133334b2a3251c9489527a54cba8f52c4578ab161574878948c949c334810cd2845e48e9552862849a90f24e54c539291562bd510b19225e84749113a748b1a8a24ea08398931c62528c8a5a4a2bc53a22057a2264899aa26cc4a91914e504a29aa2b624e399831d21ac2d94b14513a998648e9464a38ad97366caf82195343c18d63073444c1)
(br 154
(k 8 23 0x14a3044893a335110ab1522726688897a176928649822bc4441ed0f32c55460aa21926ba5219227460ae63a42ac66ada2455b306674b3855982076318bd0bc89d28caa967122304319732ec2c43195558428ce902a8a5266478e61462c4d709d31c0b14a480ab635cd58ad18e18c4a5331ac2b69c87325253a4e1672c4638bd19a29c202b3a72544b09472923a449a8a24a2ecb395515e2c4a88a715a254469452022a4e32862a638c274588a332c9487d0b12f432456a8629c2743491e2f2a881b4c935c444c70c90e2408369d21ae23c9109491118ccd0a99921629493d2f21564a4bc949644d086baa25645f465a02196a28809c631c488aa2023a48d4542a49c93f38ca19152526046b85b3344e46b9821624fd610e329c4e54b0c15144e49111a0773047115e22a304950a728a568948ab9922ec38d3932c2ac324bb31d19)
(k 9 31 0xb146443ca89465cca58999563a4808a7126354a18a12822449c91122a14318209323455a222224a4a38932c65f5332f44088f19a5455d1432664e8999294944a424c4285119aa2943143404a08911924551d0a0a4a4a43e9512862843888d2224748a9c6286b089484491514249c878b112756c5397d11d1424997a23c4085e90f35449c7189144449d3313a23a4e55112914e38c9999a2964ccbd88111a2752554c3982a5532a23049e8648ab2222945e8a71424a5331530d65cc39a4e129354558ea2325d88a9d225211149d1509335c7496327222292aba1a329c8a8e34744749996524a504ae915142584a28a8a523a54931c30628c668ab2a658c5055b1c654873125234494c7046aa2889330d91565f44a471961282588649835d44a8649632be584c79412229c87196356c5386c95e2b42c5450b0ace18ca58ab3042ec7187d1926a8478558c9274c71292c66b817323cc917619258b5e29c458ab08f4442d8af18e3043986a8bb24d510a327274a321c624a949112f42ec589922aca30e2594aa87528a354608c717a2b41cd01165162404638fa2846b8588bb15c15f4055b0a31ae5892554c2c4330c61562ec3785b14222c6a8c117a448b98761766c85e8d659cd58a749d3f)))
(br 61
(k 9 28 0x1530b15151d167464c18a2a722ac54ced1c650438d25080a325149486f28e284a09b72a654533454888a314a43c368911da58422c4ea4e4f4a38539471565492904e8ee585831bb6ac116498a618c4541d25895244449cc954c454e31292a2445330349626dc459472a2605750cb192578c0a4a9a85d9333544cc0ec3584b9da548ab1195cc3351122a176266488e6266a9823c529524549309c94a658a894523a2048a89138c6b854939314458999190ea2948894e0a74cce931c3645486b8a723a244559731464588e9c61524749c94f2c24444314b31c54d670c95d43153315310261c188c72222144893349422c6492949c57431cc524e3389c92908945431c710c561c508a91e4584d594521e22a3249489930e888e94d45143552526a454af1471223028e9392824cc2c5152c22ea888a29d2252b6a925e84cc938ab126648a99d21528c8555332a651d45175474274928792724747305589d324948c738c2750f127444314cd0bca323a4a5864a4e5145284aa1e0e3465111332843c8999aa31466aa222cef)
(br 85
(k 9 28 0x2a6514a884786306625c2029991914ca38bb10e266ce96713a3b4a39014fca98911d22844e48924ca9074aa68a83190128e232a48bb11924cc197b4a41012a48aab624c5391922c32426464a322743249c89124c508c124a0c91cc9f8d70b615c8c89c8b3a322746bae6938a90c66382a5190c74d431cc119a2fca3850a4a366c98bfa4e11c31b762e629cad8530a905611e318a711654c8a8d724ca38460c65cc4b8a9ab615323c430c729c4388b1ae51c3b09295224a49cbf28c1355ccc707614c5d93d095584ad94914920454c6311651c4981da520769284aa322a651a220b4a2a514b095318222caa8cd14e4a53550c2326488a92a2326a9c613f28c0bb2253f2ca4e4488ad0fa254932f651cb38a70e622ca191507638d1d02ed1116229cda88928219cbe9371c629294864a868a94b1734fc5251d1492142bd452da19224ca49521894fd25054912284538938a750cc10b69822a4e92f45448c87497a232ba93f02a551474b493d2b66488e92929c464a88852f2554a29c623a9b93513a2848888c9825742a4286949822442ec54d2912231cbeab62aa4e8b38c625288864a7a4652705db4611e7193d49438c8c8bb52cef)
(k 9 31 0x238a1a8a14649c515392824a4448a28c54fcb18a4a1e1494a51d091494a9076a6aae8a1ac21461d2adaa601b2fc2a49d1ae334b086522c21e38c5d9525246491d28a1c6668971ae2fc5394a24e65838d193542aa50c5322a6ac6a96312e2bcad92712723a51cb39352ba4fc5091124a58c318d710c20494887ac64fc5796115a324102684a715a1c4a08c94749289128c4a418d5d26a358659490a74a443d4313f386939a71614d4bb0929b215a8a8a1162444b3949064a2a9a88d152514e32f41523351d24e354b98939822946491114558c929192a67784a4bf1430f52c454d1514e38c428d914222a8c899254768a323a354732728c8bb2aa35cb08cb15a264509011822c4b6899a8a624ae862919324af863a6e22c0b12a5391024dc5d95528e35ca988c99231cc095d1225453512518e5844c8971622bc489892a222c9b9532be1f4508a72aa35ca395d3541b25494a43c284294349391822ec468af2661628c9411422329f95d05da7e6a8c72a443cd9052952a2a521824d492a2212918e1525d8d752411254886204568549aa152324950ce19257975116304468e318a1c4314354bb18e1ac7189c962252649910e65953f47431c274bb0e24e43c975116314b396315e594ae933252284a08d523a8a871838d293149b945142574494811613a452c9291a28ab38d50c931c474c1139444494a484a52569488a7e18a2226246a88896252529454245330e321e59c5d8d705a4cc928c112922a408a79925844a5370a931c4449111119474a6a23a4fc2450f1492a49a9335b4bd0e925223a549191191d2a88a10e91554a4a788f26a4cc4e857992588949514449b8544bb2a64750f3bc93))))
(br 85
(br 181
(br 144
(br 113
(k 7 20 0x122438bd12aa49922ec388154bd2a42148d05497a1c4af0af4d43251913f4042865e8339925083553f3bc355510ad1526682a45897a19ca68d50bd4744787515a1644282b4b115e35477a924048c91619223c9b87d24c22c4cd511de56459d6d4442da4595119a4fd0d)
(k 9 26 0x8c2ecef2c22f45252914e5bc175014fc5054f12964c2ec27eb396d544808868d54a451d4513f53ccf877b264184fd51152554b39792925bd53088aa221aa48e6455492ba5dcc99a32a25642f54f29a5e458915116306b69612ce5141daf62e63545f8cd10a5651908f2ce2525a5471921ecbb91509b2c428e49aa61cd350ef28e404a98a913f20c525513a64644fd672f25545cd350ef26ad384697328e868bc95153c6cd9322aad84353f3020ec21a53d3f26a31c83147444aa8bd3425e45556f0c13d4405491355144d59352c1cc26a6496d24c2a50d142252779191932ecbda6e0c71765089f9823248e8a9a022025394d13f52c444b11532f29a8809413d42e68a97a176318ac8c91522f5371111ea5545e8633365fca08bb23a94a4e04a8865d8a3ae622c1165ea2a18222c5489518c0461f42c95b1422b45db3a464649621622ecbf15b050aa2204568912b64541a4c917a18cbb04a48910ca995b2c42bb1e25245451cbd27e0bb59d5b11522c8508917b2dea9867147654ad9ab2a20c25d8a10c920c5453f2d2a484597322a254408911d42925894f31e5cc4288318243422ca10cc13f2c4bd29c324304af10222c53a0217e0fe648e60ada7ea4850916434cd1692025649b92714128ea8844906524475291512ec304d517b2fcf550c214215751ea162609a70c92bc2fc57ae60c92a4bb04798249860a221923e8888d39622a65792a0a9544a491935409c5453f284202548c122229ccd07f11a4a4308850a8942245270d22024a4c127e2ce888a49522ee9a98e2222444fd493023350d05dace564a994722a2b4648b115e1523e8a712731c9f9352f533))
(k 9 30 0x3bd191aa31c9994f03a535324508ef1ae464588af1112324aa2a18b2e638c4a9331223d4bc96731a35c809552824f4a294b2748aaa20c94554305da52514719334342225d94f2a631ca185fa6618cb296f10e5d92926e564a794b2a221a4ccac94f2965444cd7f0de21cbb9022c45794327a8c89aaaa2b4808f53044648b1111154cccd087292a094d27a5149b94b0ba11e174238892bca797b1164a4428ef0b4a66a485fa1a1921929485d354718a4945282a186492220266a325544fca12a63d4a905256d4fcbd9671164043249526e52d47094a6a444448579de22c5096d27e2a4604c11d252cbd1530e9232524a0a7e29cb297325250c362a19552ce64cd097112a52ca49612ae504b989313d4dc80a8a28eba891050cb12f445a2a0a74dc4f58331c2a4cd0c923255c9489322a52cb28cd18251c639735444fc731c60cd2a25a4b98911c69f9454351d0c915d29e106b38aaa6a1545d8a9a522ce4e8c931c60ca0952282a685d9de11131c448cd1925ed4b0379829b82b8ef4f43249a84618e3bc5495527a6ccc99770de2eca293711662c4d87318c1065cd412522c4bd0509414042ec8089d12a888891014dc428cd09aa025492914125222cad9153bc3bd3d10c1ea202544a10aa4d4c71aa2ec488cd13a2c4549110a994131c404df91559c9eb2203331c478b126e4f5a70c15944a431d1127a648890c726a54c3e8552f533028a8e97a1825fa523346b8c92e61cc998952ce405430c10544c7594444c7b125342ed6128a66ca091d03f59c404a720c59c633162c41cd530a950d3f099a522646695326e4d48e9431225146ba1a21a1334349b97b27a50c9f88b304648ad22a404588a946527))
(br 140
(k 0 0 0x0)
(br 169
(br 96
(k 9 32 0x910a115517a93a664fc5688f3021270fe999811641161bd3928e2bc46846a2227c4d8811522662fc890c193e478399424e4d599b31e5cc309792964dc929352ca55cc09451022a4428a149d0d3b429d3d1112d249c9993a26a1cca28ad17a5884e52726a64858a3a0bd4e49b9452de56c648af27a2847789d26a5454302841c8210d23241351126a2a4c710e0dc4683790a136318890a74fc14c8f23a939470a150d010404c71929397b27a51c31d252da204274ef05362c4fc630c75542c4af1454d48e88e9352f42a4648ef26a2a22494750c3364388eb060ccca8cd3022845fca71272745fa1a948514aca5263c6494b0af2c480935266748a88a920228e949550c94d47481656d2f417cad08d21a4048891e6249304fa865443895b2fa4d44d9110a14cc648811222b45f94b06613e22c8f04595e51c888a388e1a4568a70e24ccb10a191d1225e8632962fca888f13668c7f023aaa544c49591424e4f50a396223d731292aa3984792605889f4cc8f17a51c50ace1114cca39551332a4a188514231c590a88c623c548bf11a1524d8479421261b8d698e2149b8a70508935646396d2e22c5550a11529f8c92528085396d15250c2bd2928a28e8e97343521)
(br 100
(k 8 27 0xbd4844d89f8a48a1102908e9222136948aa24292818cbd5a4444cb87f266454484bd2ae9388a9213025b4a592513f49d5d0909354fccd0888932e2584c096923a494b79b52f2594769395d46693d135404c71212024a82042c49148463850a2a4741cc9306122a9a86389325d5105ea727784cc9298e51c27d35042a52779151155244cc545272541fc9a87328e444cd1ae50c4fce92742e6494a105ea424a44a83138c544931292748e8b109d24254418a925489ca865d44e5813225844c8a5474368a11125c42295d29e4dc3a8ed26a4cca583b44e9521c4888751123bd2517a1524cc850550ca27c369352ba4a42099114a2145e8751422252109b454af)
(k 9 30 0x4744e42446308645823952579331ea1cd21149204b288eaae3bcb115a16c4c8a50a90910ea458892ca1849f86d4044fca70af2145a4e90754347688093a16222cac93326a49c2c84d0b6204569014549282729393d26658830a5235c2c4812925b4244892b24341164e97f1ae20499139242528851d213a80a221424544e5331734dc4089fae222a9e89c9da122548aa93a2b46b91d12904e9361fc949390b608c1bc912e622c0de3e8d718c0fe4cc4a9ab244730692b427450891214284991734fc1fd6549ca48930ad142152a89494844fd1d4044d44fd293a4c70319224cc2589314e514a19351422664fc348a92c44093721a0332c40aca721bca150c4d0c21629b85d0a744452893048a729a96d05d13e2fc9c89314a0ba9495216240a421292a5250bf1122a4528931da29c2a5291021e83685bd432ea8a8a32d25144994b27e244b39272da13f05312649c3187d102948a51aa449524f51d143122494939ae0fa2448e89314e35c8a90a0b11423b471a7e1fc539152922c817e448571ae25c4286914e2954326a49cad0af2527497a2421272ce53c3f96d0d224e544b6979484b12021392c48d0b11c44d8638725651109ca4231c308911431fc31c8a951404ac94218e50c22258a6a26c31c3952452823440a025f85094913650c9a8b12744fc508bf12416290929292548888914942fd1d0c72aa27c3e94714e38ca18a12144449f85398e2044e88b1c6554428f523a4c84e52127e5944283913a55c8e92526a2a24d48e9255243495a434cd)))
(br 153
(k 8 25 0x22a08d50c66859484335112ca434484889823a422a9a82bcc908331638d511261929a8869822842fca5175604668549411aa24c7197a9089c91565c2bc4aa023a417a9a90d4456712510d59c9d13521a11aae969111544a0a522c45084d95e2444a8a8992605212ae176a4846b4a1829a862d5144456860b2e21a242608a88aa234ba99a159162554248bb192a183b32e214bd18b1da38c428a49352452528a28617a579114542ce8a9432740bd19a4d4a49814856906a324809524f8ab853a42324568930be2fcb38e307626cd29971674449b85ea4a26aa4895095455b71a924a564a49294fc2bc2a2208cd09f444c126a404748b128a454c09732ca3d4a494d2ea59c4a8c91832f56d)
(k 9 31 0x1ab4844fd252822ec6695219c4d8992023a42e69099227e8882c57d1924044689a95a4347491132e55c324cd5d4498449591264a49c9571d265d450e32744d4498bd45427e9097326a2fc3a5153bc3064186cd7b1de9f88b30409ca7e6097b494b39932d2514ae93d1394d4668e313224a648b112a4dc518e92020a12f42f4830ad1463342c8a72029a89f99226acc8668c95443249c92613f5449b9450b22c49a9822a24d5930273d52113923a3a49ab2e0aca4a4e4868a91464189d27a64c4c8c90c14d474937162242719dea58b9ada0af22a778852ea2c29a838c389731ae2546a9152bc1544897a12c469bf1aa5043a94d2bc5dcada922fc2bcef2c425454aa21c6324850af2842bd670569512c4f514a29c1522ee3548313e578ad0a9214408a70fe19c5086495117a1fc508c228cbb4841525051d3a4484cd0548ba8bc91d2c22b44896209a5097a15eac87190a1627a8a5484284cd2ca152167484ca962354b48f515e3bc0b16552123a28cac97e5b49aa92252a8854aae152ae8991da35c8b01765492909628caf0aa64ccca42176ba87f0ce55c485512ba1d4538ed1d25944c93519a8682c5211513249aa0215e4e88e85d8a78acb0622c329414a42ec911911295a53918f6ac668c8a3a17e20d7304b176428b98591362145697d2d2434211294046a8a748462d5d1413d42a4b48bb252334b68994d426d3711d0d42f4612ae594c111d4f543)))))
(br 79
(br 169
(br 94
(k 9 26 0x539330cb08b1828988995b1c492889a1e4fc43d470893bc32c7712521e4984ba660a924c6094e09a2c4909429483052712a4f4908a914244c8e89122a4fc21824cc129c6b98e0e21dc2387d2be1944a4d7127224779920a126a498a91132c4889d224e0ca285452ba43c9a89aa42244a3915162a18a194712e1bc2d8590ee0cc9295b24e4cc3d9b21b4438970ba4948e96109a1c44c893996948e910a4f48a8d91291dc4985715a2444a946056d3f1f4d91ae15c2be9f92651c508a299630a99855c934d44a4ef0d905b2a4258a51de49c348870fe1eca70771b249d7307d1465c443d2126a474529472e61163785b12e14631a8686824c6b87d132454318b10a14f488a5252c5cd4729224229c489411aea19250a74ccd508a94714257c222878af53d3911558cc397514f5a4428589b2524a093f0a91b2928a391311255d6d12250c2848aa8a03f8de18d4314317450d471961ec8899b13543c4989a8892526486c91a07761c9a973126284449525b52112109a57c779452264e54b17118c4595f282194b28ad16251c8785512a29c4c8ba91aa1848a7a5a4295450c93bc8991524a8e894857a6a3bccd8a14cce3)
(br 100
(k 9 32 0x90a6625ca387f11213a6590f1c644c388658c395e2752923a26a9284e93324e474ef11523a9e899aba50c2bc3f85787d444659591329c84d84995e9f8998b111323c939390fe254399431365281f5353343b45b0399621623c88f2c64fc9388a93a15e898589964946907f1272444e94926a32c6694312a518768ee24e1fc778912842748518e29e4cca183fae63a4b289999652c4d5272c62848e8c710a5c41c52509b07938ca1893142908508630e29f8af2b41024d815d212861cc248971021fc7d0ba16223c7194a1dc428991121c44e95712224e1c4a112728c9e91524a6c818c9b1622b4578a11de3546387b0a115a4993513532c4a5131432744d4ed13f2e62429c8ed0fe574a894b26a57cab96313a718a49874f44fc9393d1966bca59574cc52453d292262269a9271428785246c88510e3b44091e1f49081f0f61541b2a89360aa658a11511425e4aaa522a23f86a9211024a47915e275252a44e44fc54a522528e8e91292c44fc630d70ee13693a220b126ca88a9093404a1a4213a4a45cc3332c2864cc73126474d913f26a24caf0af3bcc1)
(k 9 36 0x23ca9226275012521d4458a115a4f44cd1109250ca38730ad334518569c6242448d715e24ead87b0762843f89b1ae1cc718aba8644ca08de2bc498658aa8dea389b0f258cab94f26a44ccd13a514388a9282202146658630e6938e3126af8a889d1425fcb38e330e44cab9af11c404152a38a311e4e4b0a4255cb293f52c9e82bd212523353312e24e8784cc4e4a599a9090f11e5046b93d5242424a4939968e84e8f53bcb10971c661cb994b21e51c268751123bc938a722235c668ad4941261269f93d2265489d3542a44cc809421fc4049990d2be51c3f86921e1f4928ad24c888951ae274448ef2861426696921427e4d4a095514a8894912628ca390f21a4749e925142564548af24406f32d212b2504334285334448086308e1c44289513a224468911de22263a2a0718cb0cd49c4a9434d432d1323a292778a112735c4453f29622a998971aa588ad2b21744090d18e4c80864d89386323ca58950e2284538a394314a254389c611ca08a1a92127485331431cc28e90926152878970cd454b127a4944690d3644cc938ad11251ca190f2264545090d1b22c4ed09b0c62221350734449b32e15c9e86311632d5f1572a4b9865a965887a911252928af14243413949d5f0fe26ca70ad51c29c899aa24e4354310d14259cad93f129354259270e699818c53a4e0ad3b439a6663849447a7e1dcc397326a59ca78d71962a2a5947162514899261574d49394343c4342c450a52494d90b127230e49c8787f28e2c52947415150c9f91116d4a412a4d9b21aea584595e1024d49f84b2724a48888e0de1262043288935c57ae658824c792724a50112932c18c52c3492616c4588d0ba2b4429521dc0e6254a58cb1161524796226c3f9430b6434a71421111ea53cad99b2c5334842244ccb1286779821b22bce9)))
(br 99
(k 7 26 0x4f42e2b18bd21a5143b4c128227a809552c2544c0894aca3d45091124e9f935242454609064844d83f17638c868e935663c6594928226a38c909712aa5447a8cb3565fca493d22a9481b366514605190549063349094522a53c6088627e5448c93d29232cb294d28a454a7b4625c604b2949232a5ab626ac982322f47494d2824194928a2ec71ab64848aae604b20c538a51762140d8971c624c73)
(br 163
(k 9 31 0x125152296779432a23b4468a121a3a4494c120227e888a58ef20460d5b10f0c14f4d51394d42051516351425c9a8a49525647793917a5a4589412da514809434cc1aa1aa2c5331ea5745058b0d55f46c8cd14a2ed433361ec498a48498a7304589153546c8d714a32cbeae657c878cd10d4fd510a593f57cbaab60c924c888bb32a25c6b8cb19a43c448d92829297b058982324498bb3bc254508929924fc4488315a35c6c8cd1962948115f5842a45d8d92963344d8ef4e49a8354a59391de49a8a1452c49f88312a444a1841943364488d715e2b4668c928c4cca28c60f209a5e89c8c65048088529617a9f87505ea966c8a18e21364d4cb05054b33624c378972c4af03d99699832571122515511510932a4d50a594314622c57962176509de17a3648d1332b62e69f99a71a4226a2224fcb19922c46c9432023a49d0a113f2ba5e886996494b085b4ae97a6c9491362048a95106099923a9c8909b24d47a812d0d55c779491214544d95150cbf89d0a1952286124bd2d228cc906ad434e48a90d2da4d44d9452a2274519ae13a1829093f222494508cb28a5444990f2ec18228cbf9526682f4a2ac624a9f9151de484d514921a2e26c8cd2a23249f8ef26a484ce9c62d25385254326a5c4a284ba4243cb109326a654a289096926a4948795721a5ed991455b44e4719453bc5144350f27438c909251622ec8885b4fc604c5b562da43563286ad85b53f28a454779352425785782da41aaa4344d9d32ee34ea78a7afe5242bce312ecd82048319a2e29a8f528a15215e608b117a38d6d086906bb95970c26a578c12ae3bc6f1a70c170ca10972e226d8b0c92fe62c5894128a564b493a2da9f9630cd17a324b48f51aa6acc5957176332c1a861262bd514cd29)
(k 9 33 0x3069f88ca723d48881624449c8a14a44a5490a4a3271a7e594bc9552a2b189f93d2f6524548a7aba5e8a4b260b14fc5ea8a44cb98ad0bb113444aa94927243c868bd4d436464a9618b4f44a5491ae554899790a8a7ab38f5102514b097321a43d1d11328a6cc568c130658c8c94126a2b69e9731767782b28797a4e49aa2a0519ae29650583096434948832f253c80ab61ec8a8633269086089e8d6284a0939222524aa94b0ae29c08e9f97619271873326202898cd2ba544779152e64d5570e31ab197292e597a9c9670d938cae852a1a27438d3f0c94045055b11d29c28ccd15a258a91361124048a8a719a38c8d1212ec455952d20bd25225a7a23a8984a4c946427e525293b4335351aa129272232be9950e62046b8a11829f89499a5a4524b0967326504ca97918d5a44a5012e652d211de1ea9a890a1e574898668d5a528a83653926aba894915195474d50d91922b49e8b0aca3169f8bd19c1829491d2ca46466a1a2324eb0617a17ac785ea42226668e320219a8c85ea3a2942947191a1da6b8949aa2b417ac78851aa6489a8ed2d26083b4c119a2ec2e8c95943544d50165423ab29194f46350c1634a460a1e514ad951316584a09392e659c4a52121a55ccb05da6a444659651ae18260c65afa2f4555290832b45449e99b17a252a2b7e306668aab2645430444d7314632cd19832721394d59b17a0c12c22ec5894f22a21450b0664c8995127a32caa9454a427ec191ead8c1b1604609aaa24e8ed1423645493d2ae4745eafa5154b03054514223cc58d72e67697d1b217d30622ca59651225d49f91544cbd14e6ac668c957419b5155b1454a43d86329a3069f9414843b46c8cb0f6274669390ed28d0d04b0f635c3189ab064a4ab8d921a3984453f35527))))
(br 147
(k 0 0 0x0)
(br 140
(k 0 0 0x0)
(br 163
(br 73
(br 94
(k 8 27 0x658908868a74a4a993d1452429b8bb15e548949c623adb94b1294fc88829d8f2aa4f49b8878c11225056d15e26ea58b09212724453f234928e30b2244ba93915ea98588fa55cb6871ae65146b86b9025044a55b27e3029289293752c7490d4d4139514719414849e92521a58cb6ace1022bc9086b0fa2843c8912ce23a5d8711ae12e2bc4891a444929aa29e5b4a98950fe5149b8d514259d330b191a32c5795518f26a2b8d72ce8a827292922192908cb08eaa64a487952057992a9ac21926b8bb17524235c3290d1b25289294e2ce3649293550443c8e8c9204475650c91224c83d879284204204d94540ce9091d24a2448d021ea993f4e47906a26423a1e95235c99854902244a096d2c421e2425d952122589aa21e7498a2522528692526a4ccae8a11415d4b09630719525891517922a88840992244ef)
(k 9 34 0x4a4b143c9f94b2664442a4948831362a64a93515323a525512aa4444894514259c9b98a1c42f87d0622b4888a129218cb386b28a3644a8a98ad2c26dcb383d96710154c811534a4102a9b0612957cb996f0c654487b1e2a64a8a9a66658948a9a6e9c86293625cb102c9025d858a7e2bd210252459962444b89b2ce4cc6c8bb15e205214541f42a6909962544d8908c655cb28a1122214889671b2574a48af27e4745696338c2a49d09099638cce95711229c578912925b49a89d10a5147491143418a3043f84a4c522c318319769089d22a5acb19ae11d22a434cb27e4c829e184388832a254a42214359570fa5944489108799b2b21f44baae0692bd211412da999372ca8686094227456830529264252909ae1525893d16d5242051106526e5749988529e5944e8ad1124f4509491624a858a2a6a8544c112256429c1a4c11765047193f484519391ae242368631962426c9492221529aa4a2525249e93f15b484ae939146434484e3137176435331212943094510a2749286a8a89462bc7495227243c5d9421524c96310626c569113bc2ea242588628cb12a2b4b691d2a417d4f057304b189754c1fc9b0a92742c4bb15313527471ace24a48458a7e14644862d370674a45091113a56cef0a93544e454854a425b4a8854ae23048894b22a57840840a6a6b844551594c9))
(k 9 32 0x2f539204459634a44e85fa7e054a726ca1a5b44c8a9863304af85e8719522644e8912345844693f52c3255104e4cda5243d0d3b4b28a889f9826a84e4bd2c454c2f50d2a2749010468a99de9495712226c58c9d102334a88afa1a17aa5a2221a3046a8ef5cc27e9295319b56cb99395241527793910d4a45893d2daa08608549922b6949812da4fd3515351454c28cb19494a4258632ce4d4658af2a2222a59731165059305ece322218c74b323bcc98851826ac4e8af2c63369fad606ba725b4bd901182544aa9452d620c2f53f163524585934a43142bcef38c3bd731512924089ca961821d29c9251963346c8e32a28685e845883304d5474057a522ec669c90bd4344a4a92a221a2bcc11ea35d1d1da4d4aea72a189c8a1822d53176504a18af2f43385893a162a89632d61b2418ed4a42fce920214264877a7a8a8608a92ba4046c93d13a444b19951da3547192a5891126a3d4a486d27e1021e4929410da658851222345681f0f633635c5684097e458af0cb38c136458e32b62845399a2965d84314b12e2bca308b57c31452853902548a083ca524e4628af1c6a184a8ad943204488a930450c830a14340b14d49293f2864e42d86d54c4481b1765ac2c49508626a4184191a1ec8686c952b9817694a865f8af292564568632fa43cbc99954caa845aba1b2ba850ae62a6a59950ce5ac474af88625241829cca95d50c6598221a4a45d8a198221a578c790652d4124a0f24a4bd94b24a554cf95b27250cbb8488ad2722bca94d457c9a8c15141466283795e0a72a53513549429d410b115218c57a8626a659c60a329c448bb2d657c218834fcbd0349c6146b98f51292fc4d99321a214888833bc23a0aeba8ad15e5e9672a23049f8890c126c5085e89e17a348a99221224a4279621c63d91512a3bcc90c117a5cc408952922b44d8c09290de1e4569522525d8949622526b82e9534fc6492535521))
(br 137
(k 8 26 0x62a4a2046395d06625c5695f26e444808c11960a8952404749352ba3043688b0fa638b11b29486489492e31caf8ad3bc2a294a8a1393150f1294544e4e30ee3bc8793528cb088915a284474658ad26a364a902ba525886c8c91944b88a902196a085498e28a43ce90c730452c4a5392c2504b68ef22a5741789528a4d4608e919257894a225e86292921e2528a9da2526a854852a723b4588810ee18e659b728a2b48a87513525431cef10e57c879360459b2305291462b44889d0bd494d7)
(br 135
(k 8 44 0xa705195f484ad851a72554aca42204448ef4dcca96d2f42f5692de63c7a9572ba1624c9652c6252a889b862a429294d1295243a858a7a2428e94515152c17a9c9513a41373152124414e5490a1460ae5e9872b2514b196d2a24f42c49945426a538f52b25b4b192544429c4c8a94042f4869ae202444ed0a726c4e82429a92921a0ae2044397a1d4a7142274c10bd2425682425288129a628a930e4f4a496313a284589511826c824aa88628892722846ba4212152c449294744dd15090a6eba8ad0bd10ca314b26c608ef13a6489e9510b14dcd5)
(br 155
(k 8 32 0x1392826244d925125364c521a23ca90d9284a48c0a962822045094927e2586ca6617ab696112a3bc3a8494bd30264838ca32965b45388112a1ccb110d0b12f4cb1aa2b43bc4a50d5440c94e4a931c22c851492749a8768c91294749a8d930423a5e8a918274818e768ad494528d5151324778e92665b4a49355d44a427e54992254539553025844c8c11892f46a9411de5b4af9351da3a55d2021620b22daba894a724fd1d0b12846394b0a54cc474c10a526c4ccad0c094f32a5ac639492b24a4ae8c12da38c596242945e879182474568f5292162719224d4564a4aa21730a32c4c50b12a44b88e9b2674a488910a26c568c14045cc6c8ad1463a85084d46597a2525496d56c2a4850794cc80854aa22b4218aa98204f57cc7324314638c123a6a8a88c115a1d46495e908ba86acc534a908ad0c558c31557266192b69490c94d4c381f95e2426a89b1815447689d0d50a12f4c70e93bd15)
(k 9 27 0x2724a46398115f694ba95d28a5a4a8855cc098f29666cd398abf98928227ab689ea021ae5755b2e621a29c6b8ad139192554e315b26c1cc6394a304294508a711a2b501053ab657cd51550331ccb116d4a45b4afaa22022aa71a969088e9de18e55477a2205e939484a2ab631ca591127a9a86298b3122248682daa270c3056d0c626c888404a89110cc608c757cac9af07361ca59631de2bd610af14c3b88f05e1644e8a10af62c6f19256c4e4a315a35c5389b0a91dacd9210c552c3251106f3bc1b22a4c515a2f4544c922262477ae6242304f526a9285e85498f4944a8c12da1390fc568b114e304d384b31665cc7a425fc31c9084e0c531c5fd212da2642f88f12a274589151bc59c5894917a8881d4cb4340f244440945182544cb18e244ab9014d49f8928973864549084b26a0bc5389515a52caf1a30576bcef0495a314cbf93f66c59cc786f56c2f4569511de2aa5785712e1bc5b1211214344a94b1de31cb3936998658ef15e31c9a8532b61822bc528e3136324638b634e58cb685f1de62c57ace22275d871460274fc768d51623242b9152ea58c458e335e32c332e657d4f))))))))))))
(br 137
(br 115
(br 134
(k 9 34 0x544aa96d2f2674c894331e2dc5f8891371511713144d89b9225553917e6c894ad22a2ae853d394d42cc272879554a44fa4e122ba86c90a35418a4488517e49c308913344a8a513714b09112923a3fa726c9692644a44e5355844a4879da13e18e634b39732ee2944c9712d632ca98bd18a2bcbe9754e476961284364668bf14a2251129a0a79265c43a86b14a1fd392be59c9b9651224d476a8221e9884e51d5142345297e504ad9432966943c8910ce3f85512e2cc1392a4598bf30293854902262b494f29a25ca088d31449c7509122431c599312843146b17335622cba9390ca4dc930c727c1e4a30548c549ca18a897e5b852855c57d272fc6394f28258ca193713128ca91845e42a53918a224a08da1392a55d09898e28a5f90a296578638a8a628e85484998e2fc2a49913e28c3389c95e584449870a92dd29093a8a4dc888931424d4d94046644287b0d955cb5975101514b08a314a0aba8a4dc9a86549cbf1225048894d15e4e84e4a318a1f44d84996e2844384d44d9221e48e9712ca544af0915a42fd5d0b74a4658c710a2346a89d19a27c5294d2824c525)
(br 154
(br 128
(k 9 31 0x16e5793e5d5190726243496d30449c5b952072ac847a7213a2bc4a9062724884a9b216e3b87d08b2941fc4e8870722c44895a08f13a20c5456f2a423d191195f449d611454e4bf054a4ea9845820c9f3043e86b4a418c4cc4f14527c4590f27213eb086f2a64a4329261524b89c931092514478630d62b43b8b713e4d8254b11cc2a49889d1165185fa2a2ea164629151624643c9112b24a4a196113e4084e4911992a43594505891eb68469375642a52909518a2b41e9750de2c47909f2be4bc4a50f24c49c9d1335042b25f91945417e5494a14b24c479b217e126252b69822548793922a5b8b6951332504029110bf244a98791262b44f85d0da4096609d28a4a4469625043e8971361ec5f89889d16f13ea28aea525484a4b121c23ca51392b423c4e98a13127d750c11cc5141b49d204514b787b2fa11e9c9615448a99609f312554ae8aea66548ad24e13e4bd3912718a4bc4e97922a4643590e09f59d5911961c2a42a54b06b4cc59aee13e5548ca9e13e4e48cade0932a46f0ea2fc2a25bcb392f5d4d28552f21894e41fc9f2de54893a8a5b4a514b24e455370a94a4514515150772a43c9392dcc7)
(k 9 30 0xb30a8a526286b0ea2664a46290f12a4e8ed22a27218a48898939454bc8ed0cb4f4a884e93e18a9489c96e262aa89c9554444a448a1e12727ca88a89220e457d152aa3144a50f334272948bf1024dcae8ad2c2544578952825544897a588272499524a42825493a639332f22c44f9432a6a08549da244bb97d2de1e4ac93729e49427cb4a52252cd8a5a7a5842a69494312553d0f14b554ae89990f2b25845649895f26e56cb199331251499a52a8869d63122164c89532624bcaaa222523142a54122293832c8f0d620c3d85d10e2fc5b9610ea1524585491a1624f8589224bc398488c51526384597a0b1514ad4e429e15e24ca29990c25ac9c9111b45b84e46d2c42c46283e0c6298afa7a27297a664a4b0937464c10bd16222c949452c61ec468a50c124c2f49707326c2c4812721dc58c408a50555c4154478ee4a43049d0c12725885b4c10ee3a8a292912e2751909126c2444d88b1332744087728a20c5797e29e9e966126244544b3a724bc4589d29649c4a5552a64dc4d95222a17a2453908a902464a593758c2f57916224c4789d0ea518165451825b845847a726684a8b10ca4549c88a92225c4187b10e234548a517a15c3f8cd43cd9))
(br 99
(br 174
(k 8 22 0x2fe9c9630fe22216e4e96d1672c662cb8aa25541422dc9f17e1fcaaa522c61ac5baee9985ad3309d30e5a4a696153d4509f2a2a98a89192ca4a537093464b4b325c4e197d29e2fc4694d24a5145549c96d0ea5848ca522945ea5e2aa4cd2709796e22ca893713a2723a92515949c4a841a322f452a7a04993d4e48c8953044d8b71395545656b04b2fc378b19023341265083f8349066086f0fa12240894aaa154a90832f4a58a53141662a44bd392ee55c9b97f15755453cbf17a9489ca4a464b389142442450a2a049a32599690a797b1644c87313320453d152ca5b8948ea4f49c84c919102348284c127a26c6d04996648812c5ba4e4f83795713e266b395109329a4f4b58aa2d6465370b32dca91112aa5b4409632966ac9e96f0de5348a9672325042b89321c132548752fd01)
(br 158
(k 5 10 0xa88a52b2809090c52da948bd12927c315250a52b431515)
(br 132
(k 5 16 0x509361e44a88113e1fcb89571312b453c9b83d0aa5c4ac95513a5b89c8914645f8a51822a254925)
(k 9 30 0xc1014483196565192ca5b4b591e0aab7a661264b8872a4464b2a8a152428911162fe23a1c4a29411221261269786b0e6214489822542dc992b2262b584d14f1d5332cc2a49b0244a2a3232cb296b0ea2dd332744cd55013a8c84f24c5b85d2a4658690e61ac4c87d12a1343a89127c23a99a962b25ac5b95a2f41514e5332e65149894d2c22b4a114a27216f0f230a49b323b9593562c64299715756c4e5830995b44e4a89590ea1acada8215ab48911dc978b730a2a29c87a89a194545ab185504284ad2ae2723585b8ea2d62dc6113931a5f4aa975152b985452f0615042b55946533060b565a4438a114a6288b1391394cd4f099937097a8a4995222c474265512b6609892ca28aac85298a266a7b2a07aa5ea29370ac8d9b0a124b4a66214aa94d2c24dca797b10ea0891274624a88c552c2b424c4fb2e3149c8a08ca4dc97a622623368cafe8082724994b2ea555332ee25c4d8bd15a294a696510a4bc9886293a92824ca90ad93a244cb8792ce4dc22d3130e6ac3a84f82e9326089cac60a9182c492624e2ce49ada28a24d57054926a5865ade312b48a5b16166294574043048d04982d8c126449d75137275010f52ea2b45e84114a508808ea2ea3c826527565510498811394c5012fa534a09550aa1d4458a0859a9e608b29311363289c97e2f42ea5494a24e4e98a29e4bcbe8bd13a49c408ad13e92aa6202264664a697f2f649caa826585404b79570fe27cc1101272508808c10c14ccb79571b4544950b70498c10fe534ab84f96e54d67544c497b2da554b7885136b884cd392c65549892752c5fa2204c4934cc3588b13a5f5190a954c568a53342325692710a254508a990e66c2644394f274264c50c56344657f0a15548e862ae23544684cd1927c0d2808aa19c20424ca8932474c68552dc264bf17a4a515))))
(k 9 39 0x54417e58a5e444a5856a120810ca97909296564a088b17e548af8bf0af5bc4da621836dc5482f49c5084c9273644045453928a08f404949521629384a49313a259410ca38236e2b89309d5646c93225e25e4995a204c10ac8ae2966092728224c910630ee27a4988b0962450f0879394a4488a8ace3643054313921e978aca2a1152340bcb10ba43c408a349c2649b17f1623789756c0f2588ed13a424579411b25288793924e2945fa4a26e26e1cc5652906524c4a57114f5bd390d9252a189ca965344dca5a8214a928ad94d2a25fc9c9712c652cb78930ca9884e4aea1e5acbe9152a25649892514a5053d3144c44a45fd4529a4e45850116244411a948591622553d2620ee60d27304179151364f8122a994656cb889512e2ba3f83f94a1669990915e24e8a8b726216e5089495258c20c948ca05b8b29c9151241ac0ba4493324a5bc7f14a5c4989450ca4f86c8b713e284988c159c0a15742824f9821f43c9434a41943989149c9997124a4542b860a6225e6c83ba6e2525484face7682c839922628122b19b231449d372a632c5b889262408194ed0a3204ad1552722243893d076124999670ca2c2154730f258ca28489824a432c9f1312b4b10224a91629489118a3046c8588409b2314b32ce2b28a86ca4a2122b89488132c1423b96e4c50f23a5e8629310608628ea5642c89d13e50c590e2504a595f24e084b79550862144c82f13a22ca92d2182a2854a124dc338b72cc3f88304193e3d43487d0ba184388791322c4894a48e89115a13d2f5151532542faa9946166b38284a0a522049293d22a244baa660ea4545889d16e579191366a8cd))))
(br 145
(br 119
(k 9 30 0x18f2f4c08f52ca544458752e2554af8a519a1526486acafa5228c4e8a119a3d45693f05722c648472c465c6734e31e5ec4a55f2c65dc9796519a5cc519191924fc428ad35c2240ce589821cc9f95113a594568a506b32445a7a1468a86bb0e14f4a49898a19a57c378a51ea4645e93f22217a4649f0ae324a78671521dc9303149328c8f032539152454a79312324995e16224e17f27d4513d57cbda523d4b9860a3229ecb9a71275dcb596303049f53c4e8ee4bcc391127e3158314510a28453d2922a63809d2bcb987f544302589824399706e15c4a4c709f22431cd509f5744f50f2ea0bd162949452ea22cb193f34e244568d515e9c9150e93142c48a88698a2748c8ad1aa2bca319ab7809f1e431ca92f5392ba5144289d30e334af94f14a21e9491907b2c4458af12f354568c50ce454e304a5651ac5084f494a8a26a8a9732322c69c8b198e2325453f24c594225293344a5110588d65ccc11151525e8b28bd31428a9e858a7e4d45152f19a15f515152862a25e8c560c334f50af89f5142a48c8a12ba5153f29e13a8887523a3145691538cb70949ea27a888e32620e32f539119139444890a531c4a4c522a2bcbf)
(br 134
(k 9 28 0x24e106a29b232c6388f14216e988364bd2bc4a85b9292644a4c509327c50c50cbd10f4d44a53131620c4a49923a2bc2dc57cc10bb6248e89f13a184658c729e4c5450d931436498a96a882dc2dd370c249c43d29364a693113eb28a192208794b5ec638a311627cc2aa24a4af94f0a61b22864949497628a878439262ea9b85315147450d910aaa5260894a621a4bd03f8b7364bf14b3144dc910d90bf43c7494d26e514992a4127106a294326a53c4faa228a55d8124a244a685f97328a9889b8d75d4244a1a1e2a2628893b40bf5dcc394f18e2bc4889d142a894516e718ac83b840a3a2a44a8af142314b6aa22144882a435238d75474bf9632aa674348c09515644a9b23b45097a0baac2b28831163b48e98315e2a43b4a911654cb08715d4a789513a3a45795505162430aa2151234a10a138d4518e08ea8a1da5e9811425b551152314c115927ca6a7e09f97635c625452dcb194f28620c8789129a27d5d1571d252c9f99d31e5cc578e31425744894a0aa9595453f0d91da4889f93a534564a50fe38c4f94f252888112a89112c654c459021b4aa88311e5bc658e318e4c44f86c952304488a1334304d5)
(br 154
(k 9 30 0x38c2fcd927261c47865c9f24c629530a94f411e589ae67427ced1734542dc9ba5213e7485494a09d2bd8f18f27e5cc6c9151ae2fc870d92524e4f506ca52264338790e6274489191021b2a188f2ea334b08ad1824dcce8c51ae3a48aaee1ae21e4dca91774645dd611da4c41dd150baaee584b996328654d390ce6584a4a90bf364629311d226e6593913f2523a4628cb13f4e57722a4585d85889d1513041fc2c4e92a4988949da364cb18a14a4e44797e2dcc18ad1ea13e9e91549c2a48aaa2514a19552e257cd09832f243ca596f15a1e4c093132c514e314a12f5dc5b8d74e44dcaf0c922a5f47193714a9e89caba262768589220b118a51474aa2464c11393d42a6588811d20832ec7322a2649e8a91c627e2fd3713a1768c9591462c24e4a88d71062048c99215335c578992aa4dced15114a62820561286554b78408732fc4c89d26e53c499711452349e9952323d43b959304d92544549f9552c654c6095127252cbb93124e4bc9498e06298e38c9baa2204315311274a41dc5ba1e52c304579873065b4b996b28657ca793710258c9f9311d2ce854d3116b3a4cea8a25236831d2924ec78719ea0c10994e52913938c30454d5124a989752aac08304718b14a55d094b029e85492f13e1fc9e8b12445dc5858115a35c4893f2ea768675292c250d150950ee18a2a63d8bf28c608584aaabe1b44c9291465885f8812a44a46b90613927e53c5b8a8a6e3295e13224c528af08d2dce3364bd)
(br 138
(k 6 21 0x2122dc89584b11321625f94f27a324568cb07327c142849ae0fe252ae9b20fe2347715e0af314e3048a126a84094f1b2544b7084a722fca78ad2ba554a28b727a6386c94527a31d272f474919)
(br 159
(k 9 32 0x9c862c6b11e1266b88515d2745f5451b250c2ecf54f4364c19195643d5611023b4508304ed4242a48caae232ba952574af97712a5b4b79812fa5844f5372e624c398548654e4554c104dc9330e5dd731b210e5fb16272306ab94324e5dc8f0991824e4489ae09627c8b09f16e2c4a112f2ee35c6c84faae84aa22aa0572a4328ad1122c4c90572aa5f88d2c213e4799d1ae152848929da3556508c864a121aca796e2944885541423ba722c424c8f0b60ee41863324a930e0fa2ecd90632fc0d65b8bf2bc285370a922ce31191822349389e96e204508a897613c7690944423c544b71220d7444aa92523a4e4a994530650c4685b95212660869102214b793e2844185895a2fc2a4a53345442ec5b9922b4066c89852ee4dc8c95d2a44f54509333412659424d2514d1a4b68a291a464e3222848ae9aa27a6b8499820c14448531c5d4548c126e2225b94f13220c20cd910222c428c73a4324588ed27a5dc5085493914a334388a10c936439a6e04c926a892f0c61a4ac9192ca28c6a84717e26e578d91da8486c8c720431c3646322c4e4c109335c9386390e2dc7498a1ae4242c284a8653cb697f2c62b462d392ee5c41ae6cb06102ce8a105d565514589d20d7424ed1091da3988493e26e36559183554286a89390e68e85f55129e654af9832b227c979714f4425250bb24a8885186c88e8d7544bb0bb3b4298499112bc5faa61394dc419253222bc508871374245898a10e1dc5686d11618a4444c9221767494510a27c60888a7a6389e9aa2e262c31c7133a3141e457caf1062ecd9151514428b138cbd)
(k 9 27 0x2725444096518a3b426e5dcb79715fc27c5da4e43c24d5724a26eb089b9574e451481171314595512229484e4878912d627d5129e52ca185b52926e5854524a4bc4dcc512935488a120aaa526092f0ed424a1899214356949252ee53c9e87726e52cba92f38c4242529b94324a44443af652c9e9b71615142dc4310963c234329115d413c9495e28a2ee9b8ee16e9389b9451624a4c109122c2dc244af10657c4694f28a43ce336416d131071324508ad21e439523b4ba8e90873654510f4f426243a9621e4886c8875dca793713d4440a315a9b93113e224588915444bcbb19d3142fc2a2718e916233a6c9312c258d570c52ec4a898a5e18c87129234a285689f1763982a5291b21dc8889f1fc1169b82a5575bd43054a6e50cd54e43148889c85893e2ec88a521527689c9d22142fcd949c50c1cced07f1769488109f35453d3d0cb13e49849a6e14c458aa95e364c11371da1514dc9497627c5d565054a52ab8449aa1926c89898a84a625443c91d2ba5ac8897524a5dc57d3d2ae11a979370654e407b2ec7f1cc0731fcbb32e59431af61da4281fcbb2441f4449b2176244c5024cc510a3043b8ca354af0569764f46c9970260cc2986308632c57a862be15f4a4768fe315270489625f9aea98888948bb2e65d44894d08d4e4b28a2a9e4942952f32a4446aa122aea589ca4e28a4e4ab8c52e62fc2f5513041f5190a92722225146091d5442a54b38c649852c22546b8910e64bc4788b182848750c61763f97717310938c5f98a2a2315270e32b4262938c5aa22b46293a0c59c664a9a24ea793d031494aa28489c9d24749e849a5e304b68ad13a2fc9388f4dc29e5089f2c2444314bb0c52744a5270c62b4d554cc7))))))
(br 91
(br 151
(br 119
(k 9 31 0x46407c9d01f3a5651324f43c8a335c4a4a90cd212628e30a296221c3988d1426a8ab88eaf8c70ee077284a10da1c4408992661f4ce85509670424ca91121e46688757cc910919235c28d870ee5048a95b1262ec4c90a13a2665095118a2c4ad87730460c212548549924555f1322be7484a9825e8638649c6dc84a55f212474f50498589521523064f976152718470c606624c8509328d5f0ee0586489e93f25262cc9963162212ababe56c6a8c71c688838cc923ad589f915266cd93909f18a19d4e4424c94a455c8aa664642cc3595218a338628a10a131c4c889274544508993d4274b10b11ea3249899a28a1928490a35660d1125cc78649552865045e8a92c22e22ec6ba125d4b18751ea192888445290849925d89923a35d5119a1769c8af8f52c42a25d8b14fc4a55b08c9ae1dcad8d51573a4588cd45457c94a661926286491138c6f07d1c6214648c10215831366493a2b48e884a2a15a7a856962314bf)
(br 154
(k 7 19 0x17a649612a2071a723ca220c7444579824dc43c9b84c97e25c4d8af18a102528e308d1262bc528e32a443c6b859902104528c51c63243d93a18ad586ba226c8a290f266324569ab2723148a89f18e4dccd31c609872fa2749b95127a584ae83049d364a082a4872645789e8da272668bd222464f5)
(k 9 33 0x1090e92eca88a91826dc9985947709eaae4545daf630ac587f1152a2d583b1152f4284c559c7199305e92655c324e30deb5a6e272a7822a3b9922ea8091d35e4e42b95b2661bc47115099404c491926649c8500521cc71651151ae55458919574a696928a50c9393370c35c4dcbb3645c42a55143c07d2ed372bc0c128217a8a9510ea9b90f232ae9332b6cd86c93d29e3a46095521eaf89b86c90f0af594548b10ce1d55d13a2b4af89b12a3182729b909252639ea16561c2f45c50f142154669191522c46089d09619c3aaba4ccaf9660c70d94e4af97a888548e321e1cc2a8b32fc0a92243b8b31d2334444c129e46458aba2becd8639ea0f6239611022741bce31364f85d8378551d244443d092865849887915e304bd29a53d8f0258de2cc1cd8306626c60c9f2ee58c11c59ab60d6b393318738c6b8930f51315944c4848e9202674998c109336432481176a28b295238c5045950924e2cc748c11ea28cbd1411ea6a8cb85784f0ae2a47189b60d5709f13d3545e8d744417a579bf1c6554399332b62ec598231bd5f0769ae4647a8bd10a364c783b15238c438530d628cd58af08c92638c999630461695048893960c27d2735663cdb9770cc12c5f70c09f146af96614c4d8730d62ec378330bdabe1cdc3356126364bdab627a6a8a09c64e4b185f5840b8ace7a8404933162256157c6a98f266cd851837966354bb95713628a5d9ab0e638ce196326656c32460c6f2f44f8930663b806c51840866598530519661cc608b118cab9ab1454cc4749b1451f43243b92a162259391121465484c47738c4397e19b0472aac1b0e314b195b26624c1989f31d3f11126e26e157126549692622146291510222a848e959c4c98e13910131dab2b628cb587b0ec445970c753c214598e91022c46288911c2f4878a62ae4d84d90128a2f4c91013342f8bf1b22bc97)))
(br 187
(br 119
(k 7 21 0x7196638cbc860a96272a88e929a176a089fb169284e49aaa2b389aa1e264af8cd050976444b59b71ea57c718e587b32622cb58cd13a35ca8aae27ac1871a822aec5a521293041f5391165946693f30643c508a92c4204494a13142522149e8448f22b4588d521a4d58350c296296879872a2949352d666d5b0b12122f48ca2a1c63a51d)
(br 134
(k 9 27 0x1552da4dcafaa235c628d54a4b89611612749f85488098ea08a0a9a2522a4810d7264ba86d0bd2c250c809572da4fcb984e5015344ccbf139504c11511393045e99535259cb097327e5045295924e9284d8aba52564c09611322528087518a38d1d0a90f222c4c8c10772746299a1335446b9712ce554c390f2b24dca08d52c2534ba8671164fc93aca2662f42722a929304274198c18e656c1dc999291ac4cd6b116ab82eca12d243d650a117a59c8793724e1764cc3dae653c318b3116549d21529a83a5810299971320663b8b317e99899ace0eea79252aa4fcc114a1f4ac860a822523044c9810794045fa720c1404cd02256d0aa504c13b44e4e31ae8884dc4dd1d2ae4cd291570da9f8aa88a5844cd110ac91a2653516123a6689491627e43d2510f0994044a4bb30222ca90d720238c998bfa1e4e847499937544204bb12943caa9012c22aa88aca12e2a41dc6720221c0f85502d22c5d8b3136305390bb11a5ac598609651dca108e97b5444ccac9111da35caa88549453d290794d4c38378e32744b88b1ecd9)
(k 9 28 0x9982a8a5a121c44dcc117e53d2912707d4a4d90bb2126a88b137252408b31295844a44dcd913e6b82993d1ae49c998848da4e4c50b193e5946c96109f60cb58d73b41b2a89c61ae8a8a8899827d331325ad572aa4f49d04fa66a787311619cb18809821529c84ba1226640493880a823046a9552322327aa6e17307f296939425347a91d0772f4608b2a32266a7909093a028885da4a1426284e90929a474e32b6b398e50c4945cc275971735846b90130e18a4645ea6e57c6b0be8c51b269c808630ccaf8bf1752862f4569194dd3307a8d91ad390459b25fc8c943296534aa92527a4e4be9691822c4b995106b3d4aba3a2be52c8e93917a464d514d11235835aca624bda6e5f4ba94330e57c84957127444a596109993a2f48ea7a1b24f4ab9014e45cc3791d30e928bf1aad98b081dc4b2746c8a914608c4dc9b21219b4dd3909f1b28e84e51d24e5348491127a4944d9b32c21424946293d2e61bc3987d212638a60966a8d72ec0662e626d3329a565993162ccc38d50b357d8309f0bd494b29330bb4dc5095f11926c3651d16328c629c69f825cc91c612a274b68a50aa35c9f139234a09191d2204588bf0e32a41f4b095918a2c46d07909aaf8588bd5744442e68896d0cca78bf3042a43b4c11511829c8bb2961c65e9ea2a21c65ead617a4e50f0e92a24653716117e56c5d82e9ae24a49cb49432ea399330494b5b0a584b997918a65ca195b296cc83129e554998c927459ce30bf16658cba94127e9c89b3642c435c9c88d364cd0d91162546395145535052cbd13e26c6b9b72825ac45a521dc4d52712a3540572f47a8bb4d46aa1e24ec585eac22beb1860935074b024d42859d13a26c458f54a48ca6e0330891fd2729eb38a7aae17a2ae549c647418c3a4d93166745089b2e659c2244d93710a2843b9c613e4e84e92a5946a9574cc7b)))
(br 146
(k 0 0 0x0)
(br 181
(br 119
(k 8 22 0x464649570e32724f471ae25948c91528a56c6495f049b125150f26a31d4f13929657cf54a4a1828ce30ea5fc5e90f22a1eca095b2ca98843d351aa504c386f2e6252af96360c424ad09315f2844b815c930ce6484990a1427185088e2e6cd83d97e1423785f8c91dc294498971641dd630c91d2568ab9d70e357c4b0d521a31c719292f42be11c5954b59c5e8c608d594b34cc60cd709704da66af9731ae61c4cd670e95146f4c919a68cc489990a27ad5849a3222a718771ea43d1d)
(k 9 29 0x2b5410c75945cd510c766cc113a594c395b11a52c6b8e90d7364648ae9522fd2710104dcbd1fca5a4e65c424e315d66ca8af61294dc5753345449c554d710a3d84dc404b18d915e19ca8945302142304d74a44b94b57457515624272aea9a21260cad9152a28786ca861824255f07f53c58919139152454879512b650c409291b225235c568a91d252c4097a152a093309b9392f48a8ed266404948a32b626c4ea4e0c12a48c94115a4044a9ea1392a5ad0f531c52c938c712a11c7493317a4e4a7860a525987a8649b21ea938cd18a35c332aa8d71264f42389515a404b30952bc8a90f2c5350325394cc8a9092321422c487a526a82aa284999591660e6b2a6e5442399b12eb398f0de2fc2b95f1411823548497a2bc3d9972b62c44d45e8b152c2f50f28698838cc91822ae9995112e8e82fd392865a4768c726a334a288526219c2624e58935a274cd9811ae608ab9294cc3a84a4af99a1293058929a56c998b9a822661429398e2ca598939ae1824a48d1d928210ab297e4d4a1a0209a22411252caca6e61cb689c9d2584aaa5259453418249969514b09892b24a4a0a021574cd5116550c2947547426c809390a3284448b317e594c510138c24e3b894a6e4d4a89a316513ab38a89350ec56cb32be38ca58dbb362caa18aaa662964cdad04086d3045e95918a664c38a913354418d430761fc3e8d71372fc4a4a89592ca4e48096620271a3a02d2f228acca3a584a894f143594c187b26a26cad9166c819d291294e4ac9650c14c43a8d73550d))
(br 119
(k 8 31 0x27e5e4a78c12b65548798917a284b294b2864757d0468749512bc66a6652c9f87497a232428578893042c4a1074a66a698928655d4502bd332c51518a62cb08ab91d4f4324e32121924243054513a28c3090f0ea4742a4b115135c5f8cd0a89c65e88c90913a35c93066a6628a498e321e2f484b1e1c62664e9aa50c628ab94326a52c4fd094f44cc6a8579d28aa624347a88ca2213a53cd687518169d33262564a88cd2ca50415e4fa2a71c1c64f8bd52cbd8a7b6e29e848a5b0e2a2284b2976306878d75fc2ba8c98322a424879512da555570b12ae9e84f9ea17a2aea0ac24d455c7a90d26a162a29bf2e252c60cbb266a189a93d444504a195147529)
(k 9 26 0x1829494506b55c4a8e918a1c66c8471634dc4dd0913314c458749662fc49cc188535c4250f0e32fa4257510f4543654303e24d732ca4f89527a2a25051129a3a4aba6613e6b98b2965842ec254ab9412022ec5093a4cc5a4599aa182324849571d2a2a622ae2ae2249d1bc0b2a8628aba823aae4444f4d54c45993e60daf0e91b29b8598b390a3644585da223540b9af0de4dd270a60c918222cb1a6e1921928e96519a1334dd311d236480b2e26eb3874ab60d64098306b1b2284498ad2665d8669661654ccd516749ca90b1145324a893d18a3644a90926e718a28c121211c304d71662349e8891b21414dcc593d4742ed2709f3a44f4c50a9266718609aa1aa8897a30631e598a313638cbf4fc35c2a4af1d24549b8c119a3145f8a289f0f62748a92a27a274719ea09f3d5431192cc27ca18e92f419a38d7d2c28883148d36422a5e9731362a4578c51d22ecaa86695a13e8085ea8619a888669eaa08498d72222f4628bf1b29485988c9292d23d5610952bc3054306d264a684f8f23a42bca909d1113044b09d2942828888c9ea6684e9c645407f1266b9666c8b9927282454889291b2439629a8112769552824f9892b22fc6b84c932544790fa6b4529410c135c27ccd0c122449d4530280965040545266b288d3641953024d4a79373125b4a2a025546b8d9304af0d72ca5e860835932584a10cd0852fc448b324e5484cd011ae748989331b262828545262878889c60259824f8bd14228c5fd270ea5546b501222282ae8a099a19ab282f48917e5486b9b262487a5206093e554449430ea43d293545c4ac9872f2544302aa9450d91664a55129a18274a66171515952c218231494a82266988a88a095124cc487f2b2594a68e9252585690d938c4dca34750d))))))
(br 151
(br 119
(br 94
(k 8 23 0x2a493831c98a22419c62b420ca31661225f96112e9c8639d20494e43189728249d3d071952628b11392ea504a8a8a0bb3a45f88918a2c44f8e34cc0ee28c598a122256d312043a4ad90a05b2ecc1054962304d50aa8f54e42a25491d5143055f16d4cc3d58533a182c389caca09f5158f0bb214aea52152272284648d707d1425d8f524c1ac5d8ee1263d8ad12912925ca30b31ae3184993d0ae304408911922945690e0a29426b9122525f8358d717625c2ec730fe59c9f42427c424c3a521125685d10910935c3b98715a2c2989512aa38ca110931e2142498913e4e471ac61621dc5554f27a5e45f8aa13118e499a90ad2842a98913117431c99112354719224d515)
(k 9 38 0x2ae2321f44f9ae4fc93895136354b10a12324a5a10895aca10e25844488d1222a4b59412622549f89b1a45684a9d2264198470973142d88710661c464c70bb1d252849a121aa0fc488992ce08314c9483f083264c72c261c704a10fa26c7185d8f62243389c8a90a617c2d987136284b104d9769384986d21c4247494a09f55cd7139212628a98d712e61cce8c727a5699266c18708955cbb94d2664fcad9393244d97615c4384992e13a6a89922a3343189f1572b46b99b1dc2c44b84549728a2749f98724e2b45daae20c8487728c0ce588c5050a526684995218a749092cc28a1bc4e95213a324a509d4244b88d15a454bf0424bb2be55c4389713222438891324b4817624d690f221c2389f4c4ba8b3a12224a91575f4b09331ae28cae8ad161294a0864a322ca748cd22a2cc8526a15213919a514c7324ae9971622526b89f2ee1922a458a4e0a79924197724e3b85fb0e0aa0aea293916228c6b92755c6bcad8f22ae24c4f8d74245945d8a32122b4438c70ee214198bf4541922c56517e2d99b63c05f20cc916216cb58bf18a56c639821091122843d93a49c518d70bf0a898e54c54493324408d709d2c43d9761626085d9314a427e529412f259446aea27e4c86493e1094a459a7227a6a8588ab97e71a2213e2325f92919a5c4a284c94a2b44f50923a4e4f5))
(br 154
(br 94
(k 7 22 0x171079544a0a721b4b694510229e588a8a62574266c79822a2488a09513b49e8a98a8a8a4f428ce32c250463a2a12e2c2578a324e61c3795f21e1269b89b98a1ae43c9b99d2660e69c97ea288127228c629431666d42c9c724a324b699d31e43d971374f426e5d83ba7271821cbb1661b4ad9332be3145488d12625c2094f3a4d90519024e4b18205752ec418529c625c368af26631c31cc10c94f5110c10e34e4f5)
(k 9 33 0x889961966488ab8e17c274570da4cc3393f35635c278771192a21b4808275274441b53915f2449997613a4182c51119635c9711127220c3691922a4fc659460bf58c338773563a49f8931ae244518c6196444d58d71064cc3b8e313a25c518de1961fc790d926428a4044889921c6b8bf2225785d838cd926e5298a2724dc2eca36e422a9895a1b22445f8ad1325b465498a222222449baba4e45794530417e464d93d43a44984098a2444189719a2fc514194719b24649893f10e244c91270624c8790cb0d917e21cc9274608282cea8a5785d8af2c414a658d92727a85145f9b20c9544cb2a69b9520af32c9393321e2b42b4d733a38ca286c97e3d4a08c5182152809da05d8de3b8578ce0de6b86c82a44d9b25f90f1064042e8ed1262b45183e9ea2bc870932222bce30304950dea28812ee1ae4e84a9c649c629832024cc76996c7815c6b92620c4b88d18a464489010b12a249c3b8ad11a294810ce9964c4a891524e35cb481b1222345784727431e6c8e61b2dc85799d3724c86c97e0de49cf509d1263d4cd18f1da6083644c8de174a78971963049c933444b30ed10121e6583790f0c14441bd272740a90e254c318831262cc5895e4e92e12e43c60aee196324675010ce21cad84b9da35c48915204304404991527a8528888a89ea5899a09ca1e454498cd15a20cc938c2c4324379391c68885b0ee66c4b8a5176454878e64f80f254501102154b694128a528610da2724893f2ba5a4668334b310e27c35a224c48c8e9182454c7))
(br 159
(k 9 29 0x54416cb135c424bd2cc5284695e12217c578e2176354670a5334648af98a26c35c59cbb18a2f42ec7714a404c71460c9060a4e3a44697a2c5450f22449c8324b11462bc5288d2ca4e849d1133a63c7a93d35e69c3baa61361dca19273540ce5888c9ae4cccd054c771aa05c359192665bc5996113acd9650ce5d82746a98310a5bc2b98f142608608ee102648bb1ae2f5770bd0bb404c727c31c2345e8316358a11d24c451b2eaf846b062ec9f2a614c6289b0be1dc2daae0b28ee4e4832ae57c4cc4f54536611cc78499aa5bc3b8890b654c5199b1ea2c45e8bb0813b49f049ace318d90772bc2f95205b19c5d8a31361dc63b0e2fc10a6384735e15b05490a5d9922247697e27caf841942152b799b0c617e132529ea19b2ecd50bf2ce5785d8bf0c658c988ed32e28c5796727a56d1109d1672bc6b8bb18e18cc38d618254c6a8af17628c2f8d717e284b109918e33657c578a1354528b11461c4930b284717e548af31426c5d8e9272314d90a988d2ec2f8a314557c2982a4bb20c20c9309f2643647686b0b65784f9ae18a5f86499d31cbd21c28c31457aa614c518932a41b4578662840ee60c1dcbf2a4812ec3183708e10e176d795704c24c3bac613a35451896142b0854b860872ec518bd37e0dc6a95b0c65bc9998312658c23abe2de2bc238a320c3546489d0a32043a92a1cc1cc4096f2c23544184186a9452ec20c811da5bca90962b820ca2aae1dcae82ba120262d79923557b2c6abbae4e4668733864f86705f9c31d249c770a9214275110e23d44a8a10c60e25e85291a1064c85298a13a6a87313327c2398e2222ec6c96f2ca1aa9e9331623145785d97a0ee4f95f1da59821c5993a0c960c1998e18c588598e61667686397a0cd2746393e17eaf8d55dc6f054926064ace63cb198b32ed79532ee4f86311a464578bb18a364588670b62fc24cc18bf57ce3)
(br 99
(k 9 28 0xe320ca91765a46694f28a4542a49b0bb354931821c6568b31151924e88a93e2d2808b5a4e22a38d9b0ab8bd166498a131466c8088e22a2f4970e30a94046292721252838d6518c2f45d90112e3a4cb0551362ca4e8cd2722848493712e27212e38d570c61512025499635c931d21264e4c10cb2345987f03992e26c9f0a91222b46095b354176648712d663c468991962cc56a2a1762a22a29c8d74a43982849313e848bf15118c24ce91824549397a0ca53c35ca789d2846689e9222cc80854b3a17a8a8e317e63c409271d2304c554c15259d011065b44d9611512444091d24a504b888d19a5146088e9014a44a4d52327a82a6a88bb4249389ca025041bce31aa465110c923a334a29693524448084ba323d46589b0c938c324ad22a2a24e85088e2ec5988c9aa3149384994a9982a44e4a88d72c28489b2da2fd290bf27a26c6686713a304424d508e6285e90213a5b511024ac297a4445948d13e26d0917e55cbb1393a42844e9893225a44096117a504c98d71292ecbe9671d2a285d8e9222938609110a95445285492e49c2389d17e126628e94cc0865e9c612728459a2a4655d)
(br 94
(br 169
(br 55
(k 8 26 0x2c4991422c66295218a4897d24a3b458ce310a56c2856d0fe2348782bcc94542a55d0e31221c6b692536436454abe28aa186c9d25843652701b2bca6e2a44dd854e48e8b5957142614b0a7a5b4ad92724a204a185f5394c47689893d0b3585150b11153246b91d13e57c32881142658549651b27486c98738c2ec8e8e31b235ca193d5143b4f55444e4b088732257cad95524e5b4ab8d5102284a1925151515751514443245485d8a8a72659712c228414c910bb192578c3a1e27c25cb30c50f621c238772c21544f8b3093234c79ae0d74f4398d51da4c5110933d509)
(k 9 30 0x76a4e584549971124f8b115e28c2858711a4f4a794318a6bcaf81946089f1424445890e4a4198b332c1dc65cb315e61c9704b8ca32c5f0659764446c8f50c611c29465146408336c394658c658a60e64a49388d12e204c1843abe0bc29aae13e212768af1766b84f8c1102444d50b11025f89c8d913e584488a11da20498821ca308743cba94f1674e4199610b6648bf162234889c64dc4241fc718d921e9c8c91d24f48884b96757c2c46b8b314213c3b95f1222b44f8bb1394447198f23426e25caf91aab88483fabe9889b85892e55c38b0e2ce2129b89709b9c6194408e915a65843d37284a91510ee25c871570d921214c9713e21c718b62a22123f9571b28a8545391154f4659091ae284988579c62a24c55f08755c4498a4989384e4a3151294d915e4dcaa8a11962e24dc9288524e9487f0ed2c4365610329392a48a8499629884a89f1ae25c318ab98a43c9387f1e426e628892c21fd0912753c5ac6c9710ba1521f4c92c225c6586494235c2a49f0932c44c4ed0c92ae14662a120971226497d12657aca1262bc4f94f0fe608314a2aca748af8c92aa474b692528a2844e5911022729890f1d25841e52767438c578bf1325b4af90f1223b458927167424f516b146264438c11422bc9c8bb0a11dc8d0afa125545f93112e252545394447b))
(k 8 23 0xb1939057c9f49c6c8a8ac624d290bf2bcaa8e336e5ec9e9914e4928472be50ccbade22238d671275844a58709f2724b8948c135c14294a1e2524e4a789f0aa2a4609d212214aa889cafa2047696110a305370d92c61666090f1394dc4e4d714161c35ca11413a46cd9513728cb0927286a283b8a2a528a89e89ba822829494509b9524449e8b30de5d4af9762524dd390a8a6e252a098a10f4a45189114a444be9612a24f8bc8bb14f3148a8b335427c6295126e4445ac888cb2a29e85d9665f4769ae31e27c4390f2e23645d92550d09))
(k 7 18 0x498572ea21e6b94515e2721b26b8af0eea898713759c57c9f1450d9594a69252625d465a4e14d2c4f5093304594589aa1ae4dd0905fa728881c48889b33416c888de35c2a8bf25c5f4c79631aa25c6c90917e1dc57a2a1ae25c508af1453649491118f3045f8f50cb674ed))))))
(br 79
(br 169
(br 147
(k 9 27 0x1628089d058996294ab8589ea31c5e8ae0a1162c19ae14b2022baca2e632ced1731da1da64aea1961da324589c32c250ca692560c949d36dc2846586497a2cd150574e4146132658ae59c7793922adf95502249b1da11c648bd0e635c4324a444518cb0cb52d9b06689a992304768b360c6592908ed583049b0ee2846a81dced2f4468508bd2b43b4a90a928c8a8b99153bc2c45e8c132e4e44718e2cd5b1012721626694d1d2324a585ea6a8784088786594b35ca18771523b52910d2753527257c569612ca56cc68852d2244a094519a50ca88a921a80880aea222528b390e1621625e97515a77857cc135426cc71014547f10f0a10fa5cc3b44c55125243c0fa2b8a31aa9c9411dc3b56705b082658b99ea31d8b14b2cc2cc7785b23c1783c86f1511dc8905e95b0a915c771ea21a5084b1461cc6dd010661bcb288f4fc1311822f2b9ab69c9452825744453f13a19280844a9632c0ee23cc13b4275151b41bc5e8a9286514878ad9d218232860a960ee6585491e135325010793d4a0880aca31c8a8d50c920276aea222584599292b65945093128a5cc8a8c91aa4fc4483f2ae2f55f15f19219265857c8f282435751353b44344106d3548a86498e1aa598ef26cbb)
(k 9 30 0x9f8ee27a1395ccb096922a52c3e992ab89747414b4f51d12e5ccb398e17aa799b1573a423a80abe44484857ca89a752c2d93d0de5cc2b8568cd25c65d3f1676dc2c4b31961dc3045443bc8f12a59c2f44715e27a5447712e2844fc8b0a931ca18d59966498f0b11928a860816c719529f94321a8088e86d15e4248a94b21a3bc9b0ef44452c849151626aaae9886582f4770aeab88d15253cbb9da2024fc0e64fcaba123349c9010a88bd1c4488cd1514d43f8ab9da4f4545392c42a2aface26a1fc7714b3bd3111a6b89e9512864d4848851ea28480a1e0ed28a4e4284b30ea212a88b104497a166589de1967192e0e325caa8b352c2946499a3542be4398217a1fd112825a4b29432a2604ce8812023a4518b114a2cc9a8c957c668772c21814f54b35c2ee5e89b1aa17a7798f4541553bd3926a53c3b47743c0a14e50f2be5fcbb08f12e638a895f14b2a2719592824e46382f4a14f44f49b0bd2341ae9ea862da8683bcc92a263d6105e9c61de9ea1e0c14f51108d1521dc9e88f1367682f55f18e7aaae9484d4ba93a2ae5e8750871fc4d8568648892f47a94129e244888af38c15e324a88890fe54996157196949820932b450911182668b3060aae3d4a69112824c49e95b11a1fcae8cb0baa9650c4c455cc14e4bd1662729a887a125d8304bd2224c44e8abad24245994f2866a855c932ea42424d4b31c3042ec608bd5446386917138c4d59d1af56ccd9434fc4fc4fc7721e7681da869315446393512e334a789d1deb3855d2935d25))
(k 9 30 0xa2a3232c265272c6544176939922023c89ea623a44884695e574aa9633364c4cb91928252c9e93a8888896124c49c5f54b35c32ca294a0cb167305451ae13a57893b322c2369190f2244ed0a59aeb787a9522c2444cd0e92f53509355c40449ced19259430557056d2726226cc944401d6f14104e9622b4319652863b53135c13a2ed312bc49c49cbb5741365d88d132504888910d7202234888752de0ccc1214232339662aa3245954511a5bd3305da8a55c498ed1d25dc999521011429893324e668b094a1822229395719b1262b8a910627a438d735426a5d8ed11a244889332f53f1311192a46697f21e56ca793338c11e4393330a2a20d2a9e6096d2324f4338d511623c4eaba5947a9612ae938cd13535c55cc295229eb89434a41c656c6b96f3244e8af1364445d85d97a222bb8d514a32ca7a12054a6a658bfa52444334b310a244b093d1814c44d50f212266ab84e9ae4b84a4bd2ea594ab9092023a4768718bd3251502aea28692e2624b7a329e864a02504b28911ea4cc5997717a2ae668671c6192b38e9474252136939692824743285e9126085495e51449ca285790e5844aa022661829890123ab389992210e718b312e35c24c4a4bd3542ae6093a17a444a50bd1967484999a86855cc92ba304a88bb30612e879b7212434ad85dace1d427acb9831764489499a69c4984645a49d1426494329a4d4a08ab9514a455cbd11a4353304a59726a424669432824ba9e11117a949412ce52860cc92ce6a8588c12225cc569bf2822869e95b12660cd70cd17a2326496129a4c49e8d71d243d1d0b115a4f49a8d51ea24c888af17a2ece306b97a17aab86b99a8a8b38b11422b4449731ea4748a84f4892f4ad90e15d4f4c088aa6a50c53cf517655cb991d5dcef))
(br 142
(k 8 22 0x26e54845aca162658568413047a96661c405570890d919a528c14fc3346595f26c2a49909ca6e454950a08ae2c42a53f22a59cc50b125c27a364a522a2b46090e27a2529889b15a5145d9590ee3a4ef0810810b3434d91514a4b688795f2969b83f8ad2641b2299370be32c9f8929ae264c51852727482cd5130e57c4a87f1021b2589611944e54513721e1466c87710a5d4aa9450c7a1a609670d9204748ad2a44944e4a93bc4a4a893f4c41cc225290ee2bd150a09511126c87738cbd09b94a5bc8a8812623a46098e0b33042fa439624fc304d712931cba9451c66aaae879de57cbd87d18a6444487325222c7185d8ee6dc18a518771522b4719b732e3041de9495e5e85492e28ab389c8c11022b44a8a335c11e5498e0852ec2ae548a51de63936152314cb0bd27e2542f4c54dcc9)
(br 146
(k 8 26 0x2ec4394f21e21a4b8b319a1b26b91113532c56a1e55c6b9712c2284364c10e62b47a86bab612ea789aaf2272b28aba624f41c5110c53bc3bc6505d9ae36457a121de2a462860a1e3d4a7a522727197a1521730fa4888f2221d46b89c94f2ae5089b42455d4b102142988ad8c53a46098e15215e7794f1571dc2749721e30e9a89f95729eba89b0bb59c1dc9a99618a2bcd70e31766399215b62c18eb298a504888ef0ef4a4b394f0c543c314e30652bc6b9aa13f13f15c9e96355c4b8d717543ced)
(k 9 29 0xa31761bc5795f0af1464441aa5d9351c62b401b6253f3525e4c696921215c555390bb26cb594d324a90ad334b385d8c910e65a6262cb12b6404c29972de63caf98718a2bc6c8f50ca15c9e94f21e444b30c526a4b82c43f9666b86c85789b97656c5149ea2a07f4dc9f82c95a444e308708738cc50ad2cc2c4970dfa6e3156713d27e6b89fa6a2126a83f9351524244f4c51c630288abe9888d29e43cbd0589671760a357cd712e176a285ea2a27e5985899a10e4c82d8b33544da6217638c198cd15a3b90f3bc2a21924d4bb09b2961bc1b53d2e64dc1a4bb1a72cedb8c52a418a1c4a11d235c888c12f42a4570a932c444b34c4a798e1372f50d0648b11664046acafa6a564b48a8a7e1826285cd371922444e8bb1462bcc79650ee5bc4d93f29a55d094c48888d1b22a4ed14a06498e26c5982f2824c59b19706bade2c4519de17a638b31d732c1f92e0c525c27a889ae26c86935166af88886b9de3789c8c90d53bc750cb9452123246688918a6b93552c2a2af86ba965d89c95f1612cd010c94544e44f4ef2be2daa289e946272a8859a961465490d0d74d47194f1368789a8ef0a92123044b89b1d2444b0915166c39510664c4a093929e65c1bda718e52cc58ee27a31c668890891aea889b2c228a35c9e9de5a431d4b0771d45d8a28c143c4c51513d212a090113143435c638ef0ea16c66854a1e5048689b22a5a4a8a72ab8598879da334ab8508549963a4628d90962cc428af05711a5d8b59025849885d9825e87486f1d4295010d597a18a8484494a2eca595707f13a9e9ae1664e45d94b3025947a8c12ae138314a531c2cc3793617a8a85083798a304d50a88459969c8a89ae4044d96d176588988a88e20ae304a910a132638272c226cc90acb4e43cb0a6a22a2cd5f4dd29))))))))
(br 135
(br 119
(br 97
(k 9 27 0xb1286948892dc9d94b2a60a11874a56b2a69b88ab061622e69bb2e10e4a4a98fe0de2b4484b70ae5d858850a2aba84490a09c8f226e909622cc4f8a52962f4e311558c3144753729660ca993b24411a90833a6e494438bb59c4c45d58731e48c5b88929a2b565052d374a44e4f50872444a53b2fe5348689daea4d42454f2ce58c92aee0248d29497329a3d47189327429e5852914f4545ad9730622a5d8e355c5444c4b12a655c4289d08518353c4487f4a52705ea524ed3d04589b97a515292c648c3f94316e5349a8ad12a0d69d894a7a2cc53d3101b52910e2b4a127a514ba87f31e5cc9d050a7690854cbb3d40bd2244387f1669484a5712749089112a2b4853041c6919150ba2949a8b72965dcc195327649c7a8851425640872c52316e28c5283d17a214a998308924c4183c9c61fc5fa524c8a892126224a9b84e95128455d3903093a5d85da4e2422d85d8b1142488a49394f44e452498a7a348498c193a4f54504cb0e66821ca113e1e44c97328614c4886512a4f43888f0d215c3f8ad1626089084498205e508712ce50c23d310652423e84e97e24456895214484498439424c4a7856ace1228e9250654a4274bf0a12144c84393e0aeab82b94a13a5d9c664827aae98133214f305394a4a88aea922523f85b97619c4f49a8c1176928525292142745892216e3044198b16628453d392d61fc5d89111ecb89e87f17658c598a526a274e312961c4a49a8e329290860a6213138d670b196e2724392145414a948b126293a2218a0aeab89317663cc189bad657cb296712521c4dc6713926412a9ba7613a5b89b8e34844949d94217a60838d214c452cbb8b71324e511171090a6e325612a227c3f8b314230a284b28830fe60850aaa5b4a285f93b4c44dd250a35fc4f4870e319c4f58315361c4f55f4a509)
(br 91
(br 145
(k 8 20 0x1821ea5884098a2a2274a298b10a6b8bd147334ae85fca2ac227cc90a893a88829c8895d275250a29269a8ae8e62428a8305452623148888509d4546495d3029e860a7211a3a50d18b28a1ae9d93927a0a915d4928e0a70ec51b760428f6b29820ee28c6288d0b668d4b0a48ee314668c107b182428a10a92349c8a88a14945f81e93b51c6b0449922846093e14f28e1269d93a604538a518228c532e2a4aba4549d2761b44296d3022843c845a4235c6093d2624e51104698228c4297722a314bd4a422c7a85d53b53c35d3d2ba2143989d050aba948285114943144a44a47d2c45749d24ac289089d4c44a488a2a2b2868948f52a4d5)
(k 9 29 0x3029493a5d48488726257c4a414694a6e68c4a58b64c1dad618c59890a8617ac794d1294d418b28da306615c4f87b2924d459aa21511d22c47a9468e8a78b3286bd894a7a06b3462f43b95b4a45d94352c5849093560c2a2b5ae60b30b15ac56d834a4a693d26a4742baee022cb10ee56cc788517a98a2ab18296589494a484889126126a89352c62b68a89aa425cc5da22296354649211425844090d27230694a4a09753c51887296242a185b1161dc4f58329a1629a8a1a3a0e9455631822be29890ae613a9285e8b592633490943182318af966628c28892964349e8531d24244d93719a1114a44693d21a4dc548cd18a534b3111484146ada922627a8324204cd15222a4e8c9a8a23413ca321a3269e85ad294dc458b08a2a7ac1ab6498888c94d4222334609454c46aac6262252b58f517a8e89b8584ac8851ea52460a6e90ae617329e9090d2923a4b295717a4449893522a9c8b18355631423346098a29c5da4a142142608a7a42474474bd0bb3d49e9350bd4dd4351c2746498314e30e9e89917663cd99572865cc3d93524a3a48e8e60a9354a29372ba60cad8c10c9056cb114e459aa14c1426a9660a6548a52b2224a49451514dc24cbb081424424734844dd3d1452922649e9374d453c3048b17e6cc9e88912e1665493919a574585370b342435c630f62ece1829cc164c14c7328a52529081059b62ae894a121925485899a1ae9a89513d514ba9431824e88e8c558d3b))
(br 145
(k 9 39 0x16210a16b4a4749392a4a72c62442c43595521a28410c6a84b07b1aa08c2d97a2842846b28610e3286aa1a10d3542b8b129e444a99322442045441dc591126a961147264a9898a1a3a4264418a121a66c40a521e42046910e2441944184122c9f0448d510e3d8410da15c4886b1162994e6081f4b10d63782c51124e1627a8830d214c428a10ee2343f89923c04635aee11128e5887b07f20c3b8c62ea3982723fa224f448a2a1293544c8632221a4448831d22849d08b3141452f41ecb122a1f4218731162441cce929c338770bd21cb189d2224984889d1525289888893927a4349a9452860b12a4a2a620732ea3c9d2152b197a22c314a5129214488a4a42274a33549488113253ca19612b23a43c90d0874c4a483da222bec38438d62522646d2ea2345187313d1fc2225890d1324786098a574489150c61bc3549308918a9089d14a58cd70bd2b413a2ba525611314e4525212c4c297318214c524f510a2b4cd03d89d91222cb10c149c49c8f0ee0465488515a222498449421cc5e99215218f4a43699d3025d4ae8c912a27a338538fe1ccbd0a73545254508628a429151ab48447829ca39550c254cbb8a92c44c4648f26685e85e90e2924f51524223d1104e4a9a2263c9a93128a2a43787b2f4bf9730626dc21848b0e5ac479210ce24c770b10c93349d1111424d454529294224ca91615332a2348a8a727c9c8d51222c4aa89d2b4629c607b0a91222754709d1ea1b44c9ab1121ec9c8c6454b11112524682c47f0d64949d8532e2a88850e307f2a44297a17a3b822c872b45dc7311120c3a4a309d1974449d83194521c5892109d2a45384e922334a506b14a3256311113a3d4868c50ee214418ad304bf)
(br 79
(k 9 36 0xa2a7613b3a44e4399923544eaa22a4495091254449884c4b14843469da521490b34a55326248444a9e54d4f21a2245687735e25cb79b32ce3d4db99b212444324ac99b25253d3927a524ab85da4263ccb93156c1763045687b2ae15d3b0ee4342ecc924a21c9088929ebb84a488a4e25c588a99774ec2c54f32e3182a4a72e6494cb89d24259c04615d5732e61c569732424944d867324930bd12949ca314f0e6355150989492ae948932425cc5194333441859d491ea2849a9a72224543b9772ae718bb91558c2769493d0a893d222a9a724d4358bab466ec3a5730bb29cb193116659c6a9c729e50c4195b32e2529392152c21a4a4bd048966234388a112a4344486a8d65cc3d8949063d4354a18f5204c112924a7187a90d26a4c54509497a8e95d1611aa4a4208e3484305630419aa4a48b131252284389110761244891d10228cb19492ba484498e321438c4986b1762441988129a2ae5891d26250c494e9276162b1853a4e484459520e90d26092512929c9d0519aa8a8548e929421c9b09b2b41021c6988a92725144ecc1a521ea4e87b0c652c10e94aa65896311a28c4299a094966524b395b0a22848e8912c628c249430762525d97a8482ed532962043f88728a4d4ad95726216c199730e20762ae718f628438c8b1312b63593b2c62869e8a19532e656c5094f26a2c4950e3162568a996326c13615d2923a54c9d9251522ec9313b15b38c9294315a296c1a4229e2a618d4349cc951c1665e89d1112ae2ec5e888b261ec2cd3b4a403f3255b2121eca58bb48412cad9822962182385710e176718c6192334568e6222418166949c62eca30d51c63344c54521ad98ab8e921ac189eac614758d1d12114638c9e9635cc182a793508756ca596754c167325390bb484849571d229c4e8d550c35456d291162747485199a19a908ad4555f)
(k 9 34 0x1274f412974cce955142444b08c15dc9a9371ae2124a4a724e68ca7aa66ec62893ab622c908b10bd162325430a71ac988454bd1214a4848a513a5187190a1ec2c4cd0661a41ec5b0c6146568f51921ea2f4529730e3214ad8a88f65f8989291c68897b0a92124c45289d15a484588cd0b63254b0c93042fc318d60a514c519361aa50c608cd1362fc830811aa9d90e2ed4703497e1dc5e90d1823548888eaa652c47ac61275cd83010a2621c6548811e4338912125e8ad1ea274152418432fc9da8e2522d82fd4722c242a399a3041c6a49921924d84d8e3252318518bd13a4c44189b2228a828c831c66a90e4dc478d7176b584a47b25c5989a8e3057212909651454742446726e14c3593d166494484cd12926c194c90a523a5d4b494d1024e45084dd2923a244bd0ae59ca38529ae2521d2a7961122354a701e537474a79621ae4e8ad28a12968cc91294d415768cb127a8a85d4c38d70b34244f5250eea795111e3544ea2226c15c2129b95d28a26e3253926ab98749ae2cc5086496259c4d91122a5d8a38d719266aa618a4a4438889c62745acb11363245da620a4965314469530ae1aa38caa9450c54c4869652a614c5993d079264428a529cb1a8e2527490902a547212539672f4568bb0ee25c6b82f4b289b176a398929a2947496b1ea55d3705eaa664815d4715328c6b92117688ab60489023544aa421b4b294d2ae5549a95327a4a4c50d54e4b10a14240f26a9160ca528848e623ca28e915111e4844a8b1292294a29372a45d48515a15a4a4c90c5274324cd13758c2528494726a354ba9631165844789d2428882b89baa23064e4d724251cbb4ec93)))))
(br 134
(br 128
(k 8 25 0x4e49114253c50cc313e32cb59ce2ec448ed29e554a914e35c5f8284792dc27c5b99a19aa28ab8cb14a284cb93a1361426186f1da15c348630ee60859859986334d90b714550c738d90b73345f90a16e30c6594713e3d8284c31ce314a98d90f231aa8a9614630d371691962fc5d87b1864dc574618cb31e1dd6b13e2d2a98790e749c49c598c519aa585b94a2d2c084ea6213755cc116b26e574a9b1a28e39c2dd6b08b54c6185b99a575394a413e938a72e61dc518bf29224cb194b18659c718d721ca6824d531b23345f8bb13730c22c9b98f10a2ec5ba8652c30c3c8a92a618645a4e15f30ca4aa22e651c5b9490c32ec6b8bf10aba8a38a38d94e4b894b0ee10ea98852521b29b9820ee14238cc34c42945099614a2a42e6509862ea2942cd39152628a5ace1866c861a9e2a64586c87724e5b92939d2105852739c658972ae29c438bf26217e5b86cace24c364d71c624e9b96329250d35)
(br 116
(k 8 26 0xb317e9c9430d9077304518530c2204498bf11a2929194e25260485093a8e5497a534a28910850792e228a608932f41e45e8aa2729484f9365d832d472742f46c8a94dc9c94312e294ac9913021c4b18a32924dc5997314714cbd1961944d8bf15948c489452c28e8364bd26456c609372d6564a692509f50c3b8a3a465ccc49772ca5742ed451372e68e9490b30890ee5e9522921dc9d0772fc102a184ea5224660849a720f626ca111d1c426c7713935c564b89772529b8388c114227cb3364b7)
(br 108
(k 9 31 0x8126a0fa2894e246a18493121269c83f8a9302928a38c60fa214b308214724c918c226e3889a8b326e18c5f9ae10a154ba8932ec5cca392330421c608410c61f43888b26e2a25993224624c910a70c148c950a994e48453cb325c23a4989510615c3488d31e60cbb9570f65acaf8bb24637848ca749c14311a5a54726a6bce309121cb389712124a28e91906112938598ee2ae495290771126089087d19b30439877292154498a8a6a0d25492929c9f12715f1cc2d6c4a86594a48c189f0e6304c484349448452d2566c66c469a3292298c996524c08226c9f4a4045544a49295946309f24a9a812cbf09b234939693365fc358d72be24a4a4b316b24e398771510735cd77474086a18730d75cc5f8ae14f24c7b1431522ec1dc9d18a26453d2718130447454afe26a4f8cd03ba526b8468e20fa50a465b827d432962a2174cc96d23a494909492ea22cc38cba8624249d3713758c4dc6f09719cb30b324c49c9b94217a91893ad61664a49b91d2422344496b2461664596e26e20cbb30ca892912952c4e89124c2cd730e6534c1875132126468a9a6a17a92839aee13a9386b8c61a4418bb89c9820c69393e0b313ea9ac609b1764f8531062cc3196126e4d4b5a861262f44e8c11532cc419632be584c79831bc29c6b8f60d75ac87050c9d2cc5e9372ce12e478bb13e224c30bb8c32dcbf0168a926c4188113a15c468650a60bc495670be25c5f84a49f26415326c9f1665387b16d25218cb71ab4dd4709f106186a8853a521dca69350bb24429d810775fc2f4d748ced0bb17a29e52c68d5107760d2914718aa98adada2b654d8b29a2a64e5271614d40c32452513e1665d8bd2e2b9853ace08b4e494a4211649d6b14726ab1859a3a1252f42249f07d2dc59991122166204a915125453c9905329e13e4d94217a12c4f8ce23c668478b730c4945393a0a15d5711952b25d4a48a7584b193550ce7)
(br 96
(k 8 25 0x93943594448b4ae658caa86317e2625da8e1dcc18abaa62cac084f8e08bca4e4dcc89710a7545472f42dd771431433155f0bd1ae63cc097317e23c314d548c2cc4994d2ee57cd49da11209f4e44789b2c2534ed17e1dcb58811732dc29d7913926e4c49305d54424ca1b1e2342dc20ca18b31ae5e9232ec166b99aa1421aa5989c9da62a4211216e9c9861763149d091aae5397b1aa5dc9ca9e2ec478af966195634aa8cd2ee5b4a131e0d713e23d23594b18a7aa629ec28b296d10e58cc2ab62b644815ca71762ccb19774dc53c598b0ab6a3828e4996e284a99361232dcbf05e9262ec4e98694861973136314cb)
(br 78
(k 3 3 0x5332c5b8e7)
(br 102
(k 2 1 0xc332c79)
(k 9 34 0x1e40f2658af9292e65eb1a6942493718a4940948929a51429e1c6658bb2ca474c68e72a65b4bf851a6e56c6aaa216938ca797f0ee26c9bb0e1ce5982f451d2550c9487711e26c5989318932ca68b59594dd211432522a69b94d1321a4b293531413ea884999648cbf9652b62cc73ac60c99432465ea9e2ca4944854738c2f471ae62cc484155513541aa45b4a17ab1827ce31ce6589b4c451ca992316e2ed45046843a425a44485726e60422cb72f4a694519666448d6314a5f95208e9312da1965b4551852ecb2aa2604a90ed1245fcb317e0aa5b8ce8d51e43107198b2525e88d1362dc9b8c5112694a28bb10c354948538c2338509631b41ce196a89590d227c448b7126908d717e2ec24a548b717e5cc9394d2ee9b854a8a26433aba16926e66453959166458bf24417a1543498d1125844d8e30e21b5591aa31448aea1224c4518c51764a45b98619d3145b8bf05507a5e82a8f22aa1432f4d294516639c94894b122fc9b9231765485e96e13725232ca91f44a828a918bba6e29c5db12528928c5574175994845744f9351ce224a190218aba898a9a5845440f48b26439c768891ae2545f9291b42f462951176488a8986262b4a9228603122cbd29cb99652e26045286b61c3b88f0a94dc2a4b3296534a28430ce5744d96117e35cb182a52132c38cc30e35d417a1232f48b0ce21ca293126e26c5f87f484499bd2c62cc6b975186a48458e3264284bb1224285b8196a889b18a2fca94a42cd370b750cb994d26a38ca9894a4a0f238c6728a47498871aea1520cb152508c51e44dd511513b44a8a294a18a2a444951354544bf51c1aa50922056d512a65489b1ae585292e638c57d431536944483d0ce2fc32c2843b8cb13629e71a4229e738d71732dc5f9161aaba8509221220e4718ed25228e24ca516e628948a74742e65e8bf3465e471a62d585e93224e618122509ce30cab8ed1ae2fc6a8991b539)))))))
(br 144
(br 128
(br 96
(k 7 23 0xa98a902b9621a4468bf136564248a9952325370b132c2c4a9a5228432cb31b2143194e70949ce4182cd2930c599da654259452ee60c30d6b2d21513d52729a33aa58598ee2144684f9921ea5089ba624a42d66199656c2864382ba4e5dc9b8ed0c322c5f8589ae1923b89b9663153b0a1122254548588ae1623587f08329c54c8705316b5149339c8f)
(br 69
(k 8 22 0xb39865155f49ca385890224c4d87714529c3d8538ac89730ce3061ad69487190e3644a44798a0de598d71472fc294a28f525235cb709316230c7198b0a150c2fcf54dc294a28691da23c50c9b98649c3249f1614a429e628ee21429cd70e31ec30cbf09b9867aaa628e514205532522dc23cc339c53c9896135656ca18b728e18a6b85b9bf18730c3d8534dc5bc31461b56524b695d1962149c8da0c34dc6bb421734ddbd029d431965cd8726e5349ca8a30e30ead9374a53b)
(br 60
(k 8 34 0x16912a4dc3783f0ba1c4518a48930de4885291a3b4255992f24e41d8490d915c54ca10b32c464853ca723c39c6c8c621c3d8478b330c2049f0b138c4284c42044882d2624e44994b2cce70b327c428939924dc5353b0a10ec5844289226e2b852906112478e31751927683148f30c5d4b12ec2e66188d10226c428649463d45d8a72b431461a520b311e29c9d8408fe4a4b11862b43b825c811ce1eccc85d2721c4568851266f4ba8c3294cb13b2a228e6588314a49c3d8b310e39c539372522ec9c86d02ab3a2049c98a5485885893623ca887708129c4e4a51665dc2547b0b31361b4538a3112284cb2526b84a8b11374bcb988d0f639c204d9073842966bd877095192498a4a525cc4544934e2b49c889584166628a1162324948ad1cc3249f1862a4b7)
(k 9 29 0x10238cc489732c3d9771b21b22cc4f96e30c205530c323c2c45297e1ea4885b8ee08f2046498a18a7384f85b9522449a854c810a711e32c9f5d41b24f8a910232ca112a2a64ed4d0c338c5b42a97526e6482947f0312ec8119230c2482a93e11a9b9b238c289892f25a451889584a28ba8c92c28a8534a92f25a4a49611021242ec6488630831e6c9454bc8a88f27638c9a95f12f26a35c9b893276524a28389362fc8a8e30a130c5848954c1363e8a528a1548a99202162464979092308a28832be5549a94f2e6b8b620860626495aa88618c90ae2dc2a42a5372b2534b08ad0a9224154c9544218d90c3152718534a90c21cc568431ce314588ca18a368518b116e39c5294d15a184628a91b2408478af952564409452c26b418a7626e0c41424088912a6344d88d13e694ae8e60e64789115a086248c68c2166719150c9514549761861522cc244c30e62a8430da2c45b8d70478812c21b4398aa6285f8b71861cc6114d3658719a0f82b21622fc48a722dc1f4c95d4164f51ce14a2e89c9122a98712a124308cd12f05d5449a86130e254248bb12e6c8498a116627cc495919656b321663342b8ad1962fc5380ccb49592725989b11a5b86689e1663b96708121c3d82948127c2869d91e1b22dce703f9666182483f9623646b8a1aea2dcbd8488ee102298c50c520c5f8ca19213e32cb10d930ce319c04a9926247a8914bca38ad14ea885f9620832fc670c90de2c4cb1510bf5153b091192768529522a2214508bb18a3346c9612865ec338a930629cb71530c516e4094f1622a6ba9ce1c661861873a7629c719b726e54cba91e162324629393122ec618771522b4b08dab5847989010ca5192408409123d5610c938c314910ce0c34bca1a6e0c52a46c8431c4244ad14d0c218a9619a5ad29))))
(br 122
(br 113
(k 8 29 0x13e05093724a4e48b1e414e989430ad32cc49490920f2928aaa72548448da1623385895124a4dc65949272ba97a23c2a6548cb2a69784d2e223cb591d2d253cac8a75449c8892865188512e0a8952a394f0ee254979373321cc3387f27223c4b8a310a5d4bf0919251264c49b9163544789714e284910932cc51c51d512ec525110919312a4a494f2da1c4458971464dc408b3126224508cb4241423c8890ad42459983222618548a3b429a83d93613730c51d2f14e4d49293936427ccd)
(br 118
(k 8 22 0x286608bf52456909126214518a10ad1452f4589522243c89a8893042cca193e40822ca91b2304598924e425c5189f142272538b312226c7316117a35c5fa4a1271ae3997612e61854cc1a6a5ac4b8a308b16654c50d6f30c50d390e75244d8a18fe186918a9a4e0c32464ed4f24c49cbb15324e5f4a48a92225852505883da6a4ed4f2925385d9ae478ac9092dc3045d83f97a2fcbb8a8986186a199709308f30d6f16f4d430c2dcd74bc23ca907b0d724c8107b0bb24c7713b51d37)
(k 9 38 0xb314732c5aca70e715f2a64743d86311624cc11e42c95d0e2224a48ba8712c226d450c12f4b124a4084d8920a92c4bb86f25e14caa8770761244b9434dc2c24097528c29c4dcbd2b429e4d43e86b2ba26cb144454ca2a1216213732c812941f4589232c2424b70a514565caa9ae17a1821122a49b8a493126a624a2ac2659692c450cd70c12dc888a3aa6182848830ee2b8248738ad13e2cc7928a2dc730b09621c4608692d25649c85497a1d43051114a424bf0979395149b99a0791ccc30bf0bf13e1d43c9392d2225471ae424609220fe24eb48952ba164a293116e29c08b2ccb116b2aa494932a4cc9890b715284892906152ac858a6e17a6b854a7214e488771866a851ca29390e22a45b94315a35c2486112227c518771065e8cd1822722a4459372ea214488a313e1dc248590f250c6b9aa30ca115313109a1d44693b24649cba8b1354929490b14dc2544f8e61472a45e8c213b3549b8d717e1ce599610862dc2e8cb09b27c354598ad19627cc89610ea26cbc98211a304aca8a30d5107926e2c4619230c25a4a4975122425990d70793549b88310a304349992725643086d2f21889d8872861cc5b9230ee39c29c9f1864489ca2218b2f45887910a1b44189b24627c619425d850cc10fe5c4bb95f14e514c49312d66842c8c30c24949b86ba922344a8ad0b324415f2c4a7a7654c4194926e2b49295229e8882a8a94d42a4a50c32fc5aca10a15642a50923c29459891aa628448cbb08127caa8508cb087304aa95923c37ea196e2a69282548f0a121cc313b13b2dd4908f4e416e1e4498a10cb2944690218248cbf2aa30d2f011c4987b304a4883584928a114aa38458971ae14a5b8a717e0c129c0aaa896f664d7895186588409421b43ba6e3341511c4b12a4d9)))
(br 146
(k 9 33 0xc506297a16e17a5399d10650cd51da2942f46090927c38c890bd1a44dc851595842a4cb08b2122dcba96160426c6599216e24c648a513e66c658ad136224248ed1761aa9b9421ad50d491b2166bb91115b0a13545e8cb33620c31a4ea39524dc4884fa221225998512e26cb38d71962fc568c119a5ec848a107713e60c8497b2ce648a5040b06b085e92629216938cbd4c49384dcd92dc2b4719aa9783552f1c61b29b96711653cb99112b23984dd471b264c2052f1ec4dc6c8c19c66184f98316e1521269ba8e5853509aaee4dc9391e2c2182314d525e18c518a197630c52452cd90d5286a396628e658608c52f4398ed11673828c5d8772ee53c5389738c39937136192498399421c6598409822ce38d1114923c6b829c872fc668544208872f4e68c914224cd50a11263a826e35c64aa25d94a1c62ec97b1a2861665d88b136334398d539c102b0849ae653c5f8648872ee7188491e0935ccd50933042ece731439c5998616629225c3d99214e284c11ae2fc9a85287917e5e861a6e10a71827cbd2a435c9b9392965e4a492f2a249893a22768545350bb18218c668c316608729a194a711e26c668c339c4ba862a426c9314f58450d5b13552c6b856c498e7204618bd15252c9a9434bc5f89797738c29e718e715959c554bf25e27249a8e1ab4bc6649335e25e30cd796638c5f8a90c529d3736553)
(br 152
(k 9 28 0x2dc32d2f0f629218a25e498c94ec3d9550b14d4b89592d69b82dcb125e50cac8a8992af83997b21c4bc690b147450c9f058ab603298a589592724256123a538134418911e45090948c17d29a5490929c2f4d72b21a4648d29752842a4850ad9594ed3709f6741769d8a12cc19c9b955604d509da6e6182eca91620b118a4d5610aa409492b230ce7039d431864d453884a46246af94f17f24c9b95b0c495aa4aa2a2826eb994e19a3089b2de2cc32c6310e4bc204e713e2b40cb654ac9024e56117e29e2f69b8b313e21d430bd32432c204e717a9385e9060b70b0996939029185f8a294e0a732c2ccbd1925887b13e314a31510cb50cb59812762ea53cd28493144283c96e42466ad201c962204a72d22445485b8930b31942987526e608bb05494e4185498a29ea885e8711432a4498c542429c424bb2b4649aaa38296629231862b45f8d50a118a649092b2a88b9a8a0ee5d99d302143544a59595249b8548630f622c298bf0ee5843896d0e71661dc9b9b73153b23c20447840ac20e75844ed3716f53c5f98b0e25882c4792f423d892fa0e713e478afac24bca38b74e4ac84e46915a2dc6295114f2c42c9aa12722c312a88c9a9e9b8ad97a59cc7851a8e136978398b725e30c6707713621426cad12a3c84793e6485fc9ab0e584979992f239c9ca8a8a821cb10873462149a88b2e65645994f2f419621421ca923aa39ab19a4989788b12e2cc659ab50c17a61d2f17ec78599aa0c62f4314a10fe6185256b3766bc5ad9731666c3d93734625ca7859ab651818d4930e11cbd10626c668a312261c8706919c4548512e29c5087b14724cd399b11e286a79812e630c9f0cc939142324a48851e454863d514bd4b14742450ca78ca93e0c2a384f9aa30c848549350fe30c478bf0ea2b4589929182844da5e4d45485e93516b2b6549591e4338b312e29c6a88b2125ecc09731dce3)
(br 155
(br 97
(k 7 22 0xa490925267424cb11822342da4a8c13649385bc8f2842952f0d60c105f9165888a95a6dcb3ad66582a645962252528ad24e52c84b0208f17e3045691624ca9a7609322ca30952dc24c54ce31422444692732e1acb78b70a11b2978a19962da654a9a76354b315a244a896d0f67197717e1623f95910a1c62b4a892a2a2948b592e2942cd091461532b27194217e2253b0b33546097a24e2dc5853b18218cbb)
(br 91
(k 8 21 0x25e1166c8a70b591a3b864a521ec6a8458bf2c42dea1b260ee50c5184f56c22c4d9820ee09528cc9136364c98c1296bb862942c48bf13612ea187705fa76e58ca98918cd38539aa6cc5cd9b2e2474aa8a18bd17eb59292b65dd7b08ea5264cb98499620ae768a18c617abb9522862babd95514252cad9931761ec6683b0a6126254a49550f62849b14312c51a8e0ed25245454a764e44bcbd0e60e6354a117f2725d4458852125cc3b95917e5dc5ea921165fc4b893a966c8b995947418c4ecb105b4bc8e95550cb3)
(k 9 31 0x8d50d7b28a6acaa9612b628c9a9712d63243b9a314938c1421eca31662b4bd0e33652f12f354d399b29e564a59730648718f61ae284a312e2cc668c51aa292b085da769798115a53cb989d97e1425386c8a73055303d8cb2a22cc6088e9b2166849454bc6a97314ea385dace2e61cc8b04b8ca15c4e4ba8cd29c718c92922a4a8829c454a89352da56c4498a51d731b22941dc6a8571ae5d85092e3341dcc916d192424a88a10e20ae544b6af20c66b97f2f4315490c90b129c9b0719662125e8cd0ae1f8bd8d526a1422e88f0ae1ae4d88b0b317a4b87319f2246f0c12a251c2b952a985686a93951c7199732656c3f8973125ec69da30a726c1f8631a723c378775ac2a4166cea12474588a532a2a635c3b9390d6a488495368c2b8d516d38c52d454bc68c1151dc6497a29c6b88154c568225092a438d4726a05d54d510632c418aa983f8ee1ac318d722c6694616723a53ca29512c4ad91515b2cc51cc90c22a4b684f2fe1dc5185ad7b2ce1dc599590d752ca89090e65e99607d2c4508b30a71664d4bd0cb1cc32ca306591a58476976292364a512f0a332cd711e334284319922a26a8b08b12fe61c548bd0e2714978b59aa2feba8d91a70de32c97947152648ba9122e6d98174a794a2f4a4975192c48b698262a7649856c508b11365187f302364a59cb15a3346088f17e51c459672a617e35c938c50fe23c4d96734638cbb2e62cd77)))
(k 8 33 0x186508b122ce18810962a4cb86b37e18c978c517e19c668d519223c5189b166c3808ea490e14e509691b2534ac88111e09654cc906e19748c671aa0c6618b31764f93527208e9622a45390e2cc5088f2e622cac93929e19a12c2f5532d2354b994f0bd29cac8588a14e40ce9798332465c8511a4face13e8482f4b595b2f61ac4585b11e5cc538c361c5702847f29ccb0c31bc17e2ed2306311a568a930e246538cd05d8a754d591362a65194f1661952f4468a31361ac508a70bd32c3a864aa21bd4e4b11662a25d8baace3349f17515a2445183c8911462cc339623341e4a908713e6494d2ba5a52f0bd161524a688d2d21229c9593b4848508a73546553551c2fc618a994727c97))))))
(br 154
(br 89
(k 9 28 0xa396124e29e2c52922a27a9d93728a29e2a258927149454488b1ad215f4a4d725e29228eb48bb2da29c52d7d2be49c5eace0d22c258a8a2924a53712f22271a621152523351118249c1222fc498d729e57471a229293754c2dca98989ce5484a4c156425292a7224e9889b1ae2fcb795d28a51c3695517a1cc4c4c129e589591614a453c94911524768889c625e5495312f24e7a93926425e27c718d727a5cc5393b29e2dcb11523d49298311a564a98989cea18978b988a9ce2fc61ac66044dd271ae4eca588aab21622768aaba2224dd310a712f455451592aa39cc11372a44ed3909322a39c8f1374a44e48a9c616222a978b714a3d4548e7182a1a021754048897135661c60840471a5e33435d1158c4dc691da26e58880aee4e451d8112f29665cb72b226e26e4f4c349c5b42056739c4f4a1a9e18154c3b94f0ce544df99b31e5dc378c113a22a9b9111ce58c295472962a45bae62ce50ca78a196e20cac88f3d426e3145489316eb98bf1ea4e4238d72de5d4a494f28652d3b0b096214f4f4c313e39ca98bd0ea204548991ae4e5290bb2c21cc5b8a8ac64a4ac8b1a9e49c368710632fc6584099a176335110912e65e853cb9aa2d08a394b6041ccd70c092630ce69a116e9b82948112e1c41c4c338c544719521ce27c5b9391862f45649d304186b38a71ae49cb08e720c4dd43494d9)
(br 94
(k 8 27 0x13705ba6e2a44f95914e2fca19233644dcc10c349c3053112f32c28c5687d2865a4be8d713e54453a2a2621925d95914ea280cb4553117628c53a6e234b48f50cb3044f84913149c3293d2a648cb11060da528a92fa614af8792b2a89552d24544c96d33a5e4c8892ae217e588a79715ac53cc128a16354453c8a9462c65aca3a8a1cc619694c430c53cd920c4c46ba7a9481b24c52953c2fd2507359c495731ea88854494a4a9c89e84fa2a2042952525212aaa8990fa28c1f5390d950c52464a62132a281e5151025683c96203fa62234349710fa59cc0b7a694ce8ad3322a6a2848cb4b7a494569993023c9892861510f52f0da1165455d08b14a1545d9b22a23d5392a4e3)
(br 79
(k 9 25 0x1ce494932864bc918a191628612626c2191e6489d8c11ac2b47314f0aa49cc302e62baae4ec2186b10e6494613213680915252418a189491e54c52939093494cd04799250c918c11066c84445654326226291891a52608a50b11cca70a19233d4ba8a18ca204a883288f26c3e8c92224a43b97615115748d6f15149cae8cd1272466c892a8e30653c53c608d919a91ac213aa18275111949c829661a4e808a596730658ca1a8a09d27ab38808ca9785bcb0a8e20c4b8c324e202978a71ce3064ed4508f4e4918d94544f46095122a364c19392b236e264af9470c6548a4a4a20c618a34a4cb22268cc18572f6196a18a2a024e4b112e23c3b8a71314a44a54f2e617527258a4628648d5324a14a404c31232b48a8ed12f0a195257c258c332c8893919a28630d150b39111a43eaa60972b46195724c4bca191529e4941c4a91866c81c44a4a955c8f03e94b4bc6704c4a952c7709488755c92898a924546c86727a919927189d9230d61dc4595127a40419b15523126608c909358c1946314630cb7)
(br 74
(k 9 29 0x5245dcac93b29e55d3d31ea88f5286574b49452ce51c9c90126e1764f430c6ca025a4a28a909d1866ad3b09d3d44f53128e2623d52306191e9c85b8ce0e648c359452623b4a38831362dc6190e39d2717b2a64c56315138c26e58c809b230c9e9ea49caa9371464045b8c515a1629896313126e58c38898a9a2b4528d93242aa38b7a09e9626c982262b4aa21b2a182a8d21b41493255128618c1dcab94b16e174b1a0239c52a8a1015145293212620c32c9d2a65a44f4e31ce50c162a2a922a2919520889b29eaba1c69ca5e25e32c6c888a4e2dc5387191124e25e9b8916f4a1898a461b44dd810f52029c8544de9921a4468e7302136609692a4791010b1962888e325e1c40da21c918bf136b185516e05fa628893a2be9784e976222488bcb32292445513244c45f56b5a4324388c316ea18a18a71ae4f44996719655c988e75642e85185b8f21a4309321326282d658d4f32251d4915a4f4a18e32f22fc28c992d248c65858cb14c56105ba029c8a48670991e4d945448ca18c31c65dc4b8b7302514b49391ce51c80823d3115930cbc94316e17ea28c50ad13b3145f8934041e4399321629c82c48f364718a1a468a8919821b27a8888e71ea20c65cc31964f44c52349c3b4939ae2c61ea7389398638ca1ace0c30d20b69d85f8ee3d4a39434045ac93963286544aca62294549770b13646094d4dc8b)
(k 8 26 0x2c53148c2fc2fd7b062174919a719a5752f0ed4e418c919473040a49924c4772ba50c7aa4659c9388312e26ca393714e928418de13d48ca187a9465b829e5faa22645d8e3123604544b127217e628a8a4e20c8088f3644bc1925544dcc54bc18d4f30224ab98cd1dc6c88b1ea2dca50b3837101123324771ec5389714650c4dc6f06323c48d2732c5bc1ec9d28a4dd3b1dcb495d1b2564c885d10653c8094513257c469230809965288714e262589390b104c49b9234bc3188b16251cc92be6588307726c4b8ed19a196539c61964793b16e498a29492d2334ac88f16e4e44bd3129e738364a897b4dc418e324e63c6597707b2a6574c788d0d23342958128a5ac4c8b10de49c5b8d927a9189eabe16e24a6587d1062fc62a8e15748cc194719a364545372c654cc2a762e220260a7234e5dc8719339d29)))))
(br 94
(br 174
(k 9 34 0x146458928a8892674c4892a725b4aa8a74a49d92713212624454462ca114e948c34dc122719375240de948ca1ae39831420c8b342564b6a52284389c53621447693b24e50c810a733258c5d8e335450c8509c992a28458da0bf1ae9c8ce4540d5244369254f42449287d2aa53cb688938ca488514e2dc9488113249d110a889f176488550da604af8b7276272979111021946a9155d45d44e5512927a82929ea2a218315372a24e424473102194719752863d4b10a71762c4978430da19cba963362644c096929228488881252152a29d21251c41cc4dcc331e60c718a713e222a38831ce6c44c95f5441c45452510c3a4b10888e7494bf902162b589297f0fa5e46b9592d655d2309baa2204b589bac69d871858ce310c9ba5e097aa6a89813225b4af88d1625c49d9235d44dd1515127a24a22c53971086a988d16e4544289915124a388929d22c5432d20ad9530e3245512d292891a7a116589111374bc9da721294944a53d2fe3a4b796926ea482cc53aa6264419672da5544f94f2224f494a4e2762224bc618d9aa259888afa20cc5851d251374bc88ac61222144f94938c4f45891a5d44a5392e6162b5894a2a12554523042a7aaf85392350c4a52719cd91534dc978ed13e6247498f1ce53ca39651064e4b789954452da12da25e8895f2d626e9d82cc7687f2be16e6b865192294658922fc53883049342444598bf1b41e8469b216e428628d216e4c89e8bf1862945189915c24aa392f20416e5095294892b2216516e144c493918a92862aa2b886b8831122fc4389f1ce2a62cd2f2440b34f4b98a754d431292a65ccc09912be59c88afa0a9494539111662649d9293542ec494a90d550cf51435244a54512512553c888949ae32cb694948d09)
(br 169
(br 113
(k 8 23 0x4a4548c94e4792921ea1e94f0c94942ce9cb4a27ab689c94f10e6049498a12227292a3a18a2a46d11129e218444a4aa232455149272444a795f2b659ca388b5a44948d09ca8e27253c9f25e4dd4313d25e2a294ac62924289c9295140a14453d18a604ad94f2864a51502a5292a261cca96329e524de9691ea234ba8f2244b109129e24c1b8711af15c5f88108e8fa588b30910e222c77043a3a55c9e89516651c7904caa2234a714316d544b494929e55d7115158c5b5811714545c5290bb05d08e604618372cc4585712a2c4a188d17e29c548554dc5444bd6d444d9)
(k 9 35 0x17312513913914e51ca48ada52a891d10a244768a8a2a10a6c851951102194531620b260a6e4989e92521c4f55f15b49c17462881142124a88d5074926328730963b8499730a62353b4dc06f1dd370dcbb95f24e11ca383b07321cbb13713724d7f0a8b463183d8a762c4a4e72460daa3a0a93b2724f4a48e705e1f4a29151aa4dd4302c65ec468ee2c53708b51c9310e1ec3183b15a47429d8b1375fca191125c28aa185da7a3d43d8931254a49f0329251aa23a6087f07662ca72b62ec738738931cc8a86322249c97ace16d142126608811093143b85b0e64ec2387f1d31ec91892a8613e50d270c139c8a94e58d4f18613d54423432884a7a2449306f5fc27a329860934dd731512b451d4f094a7a888056c2862ae64f55149451453abe25e29cf513750c4f51513749c0e6978a8a4a47457d291271c4495731253a4545490f524aa186090916227a9491d22aa293e24a244b88a72764bc5888d132284204a796d14e8489ea525143b4f522a739661254a449c4a53d071494599b215264911111162488929112144a5451ea129544488d94dc22c36537454bf03b02991a284488ad1621225d92650c25c498d921c2349ea461225f8848912cc4285d8a712e2cc4588e16210950cbb1b248c628a51162fc6310911aa28234378a12ec544af92629cc1059a523544a525246314458eba8629c0e65d8a11aa56c9494b12e0ec3190e15c5f8fe1291b22c48d31648c4ecbb17e3d8494931623883d52f49cd7))
(k 8 27 0x9b8f51062ccc48e91092ae59cb59711026286d0b3a6e768850c324432d4715129c244459692c4184d92b610a9e8a882fcb74dc448d92be1626299927a1251501dd8128e9b9391624c44dd1502dd154dc6c89f2be4bc91943322649691474247a93d1095451d18934a364365810b1454d89231921314559d02e952a2829d3121407f16e40877312c087913e28c988a12a27484c9124f52913106d15239c508a32052522234a194d962cb79224f424937544cc892ad21845688e9320d2aa26cb221b2c0849491992ba8a18991b4364410979b229c9b9024c436417cc52c6588a190a2462cea19314544c4919421514bcb58a8a4688862a5211550d451291232a2989672ee4f455ca297714615cad94f2ce29d3908b24a5acd926e36210ea8a5e0c94bd692a4e3)))
(br 89
(br 169
(k 9 32 0x1392ec3b9150b617c9b03f1cc4293b1b21c4238a312a2a46287f34661c3645d94928e16260a6e33411ce30cd25c314990d735435cf50a50629394bc2e92523a23c424d51295941b86cb7e2a258a6e0d913a3d4609114bc2f9651620dc2a54b07aa5e524a5959222a888f59c4bcb3abe15f59c9b94e1625446292f12909c4a4d72be38cb3b4e03f0a54bcb2a6e2c4c182952f59c888d761c494afa9e1c624a2c4a714a44497a8e12f14e629452221c47a9321aa4e4808d71b24947490925c0c54a4b119a8a84bd2924a5148095f0de4f49c88f02713c2a4e312525c588409ae14e888628ca454ed24c494c5880a863552702c494a4e668669452763d47722a264294e92c64249e8979da3544f47a86522a584748ad11a1c44c92947435447040a4a4bc55453a8e57c9389912a2c47484a52728e8087aa3a6087692709396d10260a523a4ae94914a4ec8aa9e07726c849452be45429d1d252264468712027189727c5f8ce848a922b4c095909b8934bcc792e5cc9d83729e514bb8a884b9229295f11a45426e6288d2be948a292f2647a89ba0224a88858d2f61c1fc949392221111fd0149c1c64b9422866ac40583304c30a2939404bf94308f22227d250ca1824e53d1251cc3642f14511e5649312527aa48889aa24a848424939af49488892a7251c2f86a9ea5143048089d2229e89eafe5d8a58218a292662d2f24e61849d012be194b697f08f50c9ea7627a30cae8a51324444d8d529224c2ba9298a254af8a91625b4a293b53c11aa79091b22a4176adb5e19440860a4a0ed56d3b332264a489793608ea394b24e545290a514f24a9489913e424468f52225384e4c529e524948d9454e7)
(k 9 28 0x74a9e264428bb17e08ea39113364045b49f09d544988cd4a4b98628a929e24458d470d29287315f26259cb99111762fc6686f2ee478929110c61dce30b71cea28a5850858a9e94901212514c79862b63b4b996f1c6584ac975094ac6a38c327a8a892a7224a39c71901162a1858cd910a1dc4a49316330d370b79472b61a48889f4542c430d1508a22a348850b13342c51113e948a895222a73861ae626ea19452124e53b08b1264ec4a450cbba6e1029d9690bf514af8cb58c2ec4893e13e478479452ce6189c9315444f4e71471ce2dd090e71d2364730c309351ce347416ed18988ccad24a49c9610f5276a8ab65142dc6699333251d370c542418a3655b28a51c3146c9474dc9913b27c4dce316d10a274ed1762fc658ca9311aeb38658c539c59c9e9862dec38d18c30de27d8b06317e3149d8c31c656c76871a8e28a7391d0bb4245a4d916931638d250bb35c27c2c465a6239ca310927659d3750d2f))
(k 9 37 0xa289185f97d28a3b9952c66045899253466969146564e30e356c59d650771363293b0a195b2f664c918f5106194628bf19a979392c6a3a621514e422d452c626cab9674f448ca18850fa4eca512e246131544a18bba465c4208978c225c669c64e52512328a4ec55d433b4334a70e315128ca1a6e24607718a5344b99938d310c9334544ed14e2969b93b3025145290217e0ee6496e24618a4bd251514dc4bca11711a4b289f26284828a28aab8791466487197e126628cd21291891afa56c539b72de25cb393723c73819aa38c525e4ed372125144192347438c4c9810da2745082893714326e7189b8bb16309f1dcb393738c9d91d244c086d28a21423ca109ea4a5144c88527627c9b93a648514c92d238c8111d24658c4e9692c4154cd1ce29d53014a9294338cb697d132a891d11e272b88a115314c4188e92653c2742fc659732c652c4791d544ac8a14f45385f9da2dc73840a7627238d37151176177544b1a7a4749d8a1a7229c5ba466042e29b8a12ba2ba9e89d15318138d2511e39c8b3643149b84bd4532c408c08b113e8e8b710a26e26e9c88313a6c82049d4944bc918850ee988a13a41646c84d828c7938c9b8551b264864a860ee4186499a39c3a4b11393145b82a8cb1322c4bd871a725fa0226e4ec2b88f17f2463d83f9235ac979571ce21c4b8a793e29e538629894f45d89b1452a253d5315156c4f43d8bb25e56c4f8e720c312a78a3ab6514808870cb4dc539311ce2464c8cd16e2c4930624988c91dca78b113e27665aa270c545450c596b53cbf98748c738a290a64c32c3d89f10e2c47385f96eb18cd28c07b126928a72daa89310cb2c4348a10da2143254514758c0aa67442947324c48b114e4f8545253642c4cd0a51593244054517629ced38d29)))))))
(br 145
(br 119
(br 113
(br 100
(k 9 28 0x15111157ca993b1990912f450845956262429292aa242134c08795441224e45e96d30288aba29455a424f4a986118a264568a50f22fc6351d31252464978a9a8e4f4a48bf2762a6bb843b2e10abf87351417e4384293e1b8c985742fd514844453951c4e59f1396ac570ab24254cb98fe055a522f69c8851292a452a8e1fc3c92605eaa25144a93b17e18c4995615c3488503e02f92612cbb98717e284ab22c3c8674dc106bb82256f27c7703d9422c44585b26e214284930c26689889ba921dc9d0bd02751121c5085b17a0ae54888a4213a428312ac21c6b044aee4a47714719c0ee488a52423344e83e962524568c518ca7a960932ac2ad374fc2ee4389d08e69c4585712619c9f91e09514b2744987f10a2ee65cab13243821d6d2b419d3f1491266ac4194b2be23ca89111322fc3389095a2b84f0ad27c4dc4714a14b2947730c51c2f49f09a16c51c691424f4d59512761cc9f9a711e1dd3302a83093a50c3e9350da292988951625654535614252499aa2112908b2a521263c89d8a12ea2b43e987302594214988a1274a91972aa4a49e873332605110951329c84f86127a1b43c91d2221cc3397a1651615254524a142a8850a422a2aa83e8f22b29c89497a4f4629434fcb713b13111ea886109d9523e88108511e4e4aea921065e8c30bd2fcb08a485eaa2568554a493b12a1fc239521a4478670f2214398631864884293112a4ed212222da2425b8b2952274c18910d20d25e84ea2217aa99421424589f8bf15a2543c9110fa186a5933294c7)
(k 9 30 0x4dc5488f2442b86310e578c532e9088114918a6a861b0e474338a71261224f830cc39812ea544869312a651ca11e4568cd0a72bca7a424cca585798a19d390921c42c92f26666866b0e17951c7a96527a5549f89fa928e8948bfa424cc9f0c525e2ac4a84fb5630c9e8bf5444854d046a422fc1d4c55d4332988d59530614e5491212a6c489f08730c4693d24411211a5f8c30af4a44fa4228ea599927e13711a51d2122ca895327aae8334a3a424e4ba9312a64f45588f12a54419cbf08d22d4505fa725fc7a93f0bf5d4578ab30e2422629ca8e2723889ea9a4a4a908728e2fcad093354b115113e5282bc6189f14e9084f926142448bf14a15e568810e65b8a48c311e5c43488111220c4a8ad262474488bf14a334850cd2744f41c4619511e4b11221524492f26e0f2338bf12a9c89b8a74cc54497a8a1529f8771312dc2c55d1022724fc3c92f362674b08672843983c90a2b43f9752f419a51cb1102252a882ad392442a45594e1165085eaba186c3897aea2dc3b858949106434a7a7e2744293218627a4949898925e534c39752a45f8c519a1865688f12a2044c91d1162745298e1372a429c9c9333165bc524bf1864bc338525ab4dc4683ca7a588850ee2dc2a4c710627413a5b88f1066aa322aa2b4c79352864a49e8aa929286a497f14e26e6a8c52a64bcaf8cd17e5945e89d4544bc6185089e9471492e24ed512f45c58711e488a89262928a94f0d517a5b8439472725585e83c9422c4a704396251cbf0c32725242dcd54842fc908a122c0af3544594d2625090a2620249429c97a29c3a88111e2fc4598e25e528aa8c7058a964f49127511))
(br 138
(k 9 35 0x28e0fa298514b73125b44111617aa18578bd22412427ca13341f466ae223c5b438aaa19a354650993122c824c893122049a88d24e1f4ce871286628578ea30c594a1845b025fca29554e45143097e18623c244d531e1fc26e122a386f0fe58869266515490b121c4a8cd08729c30c9f0a3204284b718e24e51c348d716e31c578a72b45144e46b86ba6e58835ca30e65e446875116314b718f16e4a89f129292aa86195a3124e45099a31c979261292bc6b94f15a0d6314a10af2926185796ea1820cc715e2dcab0892fd212c60d22bc0fa18c5398f2e66b83e98628a3348f1ab1a4b792924e588810cd1395cc9988d10e5bc9392f2ca30c9f0b12ac20cbf0ee1492c4558ad11e1a41492c44587514e3e96f2b21c44688315a23caf3541f57918e8c84f92916e5944e8911ae2fc5e90a2e69e8bf84495ea488110e564d718e68cbd88307d2f4c088d2de4f44c8a4b36634575711292fcb58951a9244a988f05eaba634bd96f18e25447981122aa86a8c7156284c586916e1563e98108f5bd392ea1621426a8912ea27c9d0bd0834f563048a9e618948c5962938508bd1622446398928e6652f4445241fc5098615a0e2558569222843592618e4f4baa220d72744a84e9421c4b185507650c1e9390730aa3a86b22230c8e8892dc2040aae194220c4c89115a51816250d371462accb8b296e31cbb92730c3485693a4448b0a116e2b4a7147332204a497e15a0a493a6b88b2dc790c30c34dc948c717e20c4c89d16e62824c3a911252619470752744097533229c4c8d72142c4388690fe29c4c8ab1222142dca127ce9)
(br 98
(k 9 37 0x4ec5794b24e664ba93531e204a7929142152ae8c717e6744a49b9270ee4f4ac88111a2646389d1e45b9730a70d5048962b297326a2dc244a718e9c8459392644e84a8ba94f2669d9274c45483d8b72e650835cb71cc4e435caf17ec789d8b20632bc8330452c94a9209494e2a53b1461292c4930d231c5f99a2522929c9861525282769c93125e5d4c395230c5b8af2c62626b91d31a5e809d545492bcae83491d594b882725e35c9d9354dccb94f139494c182bd370ea4d42493b4f43989d0fe488a51022544c8489421aaa389ca520934e4a90af4c42524e4508b12a65849895f2bca3a961262723593132e4bca387f1521cc408d721c194bd057a721fc4a4a92fc0f69b9491022549787311e65c3f89317e9984e9311022c41a8612dc2f5273241269b8bf0e631c5e824d3924e52c9f94914e4ec4a88b12223ca90930792f4a39270ea20ca59462764c8c90a49612449d94a204948a489327424c28d392dc4dcb0982748578b11730ee50c324530771ac4758914f6341dd83149164b787f1495e4324c312a2de525590a129c5253903a0a153d33077104469aa1421d85c4c32726746b8a71cc244810af2fc4dc14928c66871262499892de234b10e6328408af14612428c652864485089b95e60cbc94333a5bc988a723c2840f25b859354c10a4a8e868b98b714a14c328bf31c284648d52d6555290891731942345711e1849987714929c398bf1863341466b88724e29c208890e62fc91093204524c706b9626090d63c244498aa8a4a8e6a8528ee0ca0eea888918e2fd1d0af4a44e4a10578f664952252284b09370e623c2bc931614c4284911314749c82bd611122dc9993952435c4894a122224479270ee544508a51021cc998953241dcbf15130c3044898e12a304a94ed21)
(br 148
(br 88
(k 9 35 0x604992ba10e358459561544689d3042f89c8e214e908359120d23e8a511123c51c9c8af2dc2769c9860d63f8a30c08ea4e47904594e2ac4e4c316e2045b18f5c41d4c0aca28e7a822d212725c42755d164295491261125083a8b729224c4488f1426a819c9894f51ca1a8a18258429ca194951c519193342246097a1511ac4ed2114a22ca293315d2229387f0692745156516e112a484c4c113a6a8711431f45181acb72bc354930cd3d4104908f5266514749111562bca10c15c427a4494f2f4444c087d16e9c93e089089304b89550e222c4989911e1f46153927cb58bf26e5483e94f08b11e9093f05796ea28ae89a1fc23c5b1211315847490e4f42948913b15e23cc11311c423ca90a91112745297e3164c42da4e286104998a52621aca28892845849ea722c224e508c126e2dc3e99a648a897f0448d62964787d2a22841d853ad6484a284f892132124b73342245396b1325784e8e23a42dd110478d629c1192726e4fc8892129e1c44e9821325e82bd374e411e2dd2112129c9389b9462342244987d3344e8e91454e44e4bd14c21d430532acd7)
(br 68
(k 9 30 0x5745e83a822abaac8595591324342a94f20c5955131e276ca8a8ada272a289ca22609190a7182548a88b217a354850d5274336a3a4229430ccd565394f4a1899152434b895129e65451d332da2ba53ccd90d31a1dc51a4e5247a8a5139286a28852322ca3a4cc98f1aa3d4a48a51710e92f621c359392763d49e949514cc860aba1823c97a6444e474ac20e28cafe15228881151272888409111864e886a420f66685e88688c956544831261444092116e2942dccd29c9f10d1821f44e46b0b24646189c9d25f83a8a289d06d21c51c9f08f284514932bc2bc9924e0a650c49945093544609790392842783e91e142ac8e92ac484608f215e22cbf1451422acbd13d2ca5743e9214e4304cd0c30571562bc93aee17e3a4ce89324a9b888aa61e46694313e2f4a51712ba1e48886bc60b2a6a44c9592da4ec74aa2484484931114e427cbd1433345096e64817a4f93b16e608418f61e49f85e80596e4ed8315d16c9c9210c92bc192274af0e92f49c88d1ac29c8f0af2942f46304e9925589092628c27460c73264304358fe334d7)
(k 9 30 0x2b9062844f9521dc438a51464dcbf96130e1d43388b0fa30c2a4b7083264578811ae214668528bd15609f1dc194832a42dccd0a79522989f92121411e54a7a6486689f28a8c82852116e234408994444e45e9d20bf51cbf8444a51792fe614a395515153c5585297e3e8a8a4e104ac9922c211e649191eac6864a6222238823d5d3040613255124e31c3487118d1512bc991ea6b8a389f1822dcbfa661aa27660a8a0ab0fa514378af32e082418330d61e4c2b0628c438c31ea508811830c92dc9e8f51511065786497e20466531083304a91470bf0d230c528348fa292a290d194595710528939865145b8ca5c49f08f354408a11610771261a47a859194938ab142204519ae14a444c7604324a8999102304508a33341330c2604ce89914f4445597f1f41f5451425844593d32435cc107d49c182559060fa35ca514616e6684c4c918224ca291e07754420d11302334325450ce08520cc11ae638c68832aa5fc3c97106716e639863d8bf8a128e16e15cd7077304998284ab114284499192de57c3b93320c1dcbf14b264348a391a23c1dc9f0bf28c524a894a49ce927409d264418b717a889450ab2844089f09d3541fc5f846ae26cc4388116e5144589d30e5485e9ae1161fc518870f64e4178f513e2a4354850f22945fa42152544b898728623c2b92113a2944c8751ae578208c68928825ed4b26a5c452c28a4f97d5fc2b9352a635c888af27626a222b895328e3d84596ea78a28a8882aa824ea7ac230292aba10616e6ba7e36a908b28509311042f465083184579792763a4ca9534cc17a4cc938d527c5846b2222bc9d88b27e3b83b8b70d721c458a6020aba3a44ecd71024fd4f26a484438af2863a83ba721d25144e93b1525753d093aaa32ea397e60814f445812de4f44ed7b2b24fc9a95d2a22bcc14642144c93917e49c4692131e5247a8832a61a4638a1334a7)))
(br 153
(k 9 30 0x4f95906953c574992a24343593d11212727d190812dcc1354a48e90f204f8992d62047aa62224ac935304ae89892527a1943e84c98e9c84c8e921a1e4c28d6474a497a13e56839a7e2721525e9212fc23caf14a0832b4538469d22242a22549d99224a5f5392a6b891925e164b28692fac5863a6e4345951d077284358bd0be2240ee4bcb293d324464592dc5544795a2325380f2638ad2b2204bd3a4a90c912131ca502f44b12a548a51fc1064f4579924f81fd212622bc418749426182bcc933a1a4ae8e925e2946185493121a214b71424c92615e544538890e930c3f89515a1425e86493e0af3251911e49c5f8c124429429eaa86b26e649651222643251927667430d0d0b2926988f5142304cd1b70cc98325ea885b90216e6089f17e26e31c5f8ca649271ea2842a664aaa1262bc4f9060b760cad07b51c2bc91031c568b7544c199227c2a25b87b26254d4515335446499122a486084c5192926a94e232244aa97f24e2844f94714e1c55d0609730b8a925445090d2ea55460aca4f4b70fe2144c9272a623c488a90d229c469d209315e1d46688324e29c5b93b13ea894a4e85385786a9265b8bd19a126a2809e5788927629c572fc2dc2dc932041aa2f4931641f4370931824c46702b9263346083715a4e86a8b711c508548b71263043c8811423344e847016c582844696e15e5f84b17c12c328a72926fcc797f18265c8f04e85f26e304b70bd17e2dc4a8c12bc2388f18c2f4498bf3a41aa4095513a23c319371fc4bca98d513a1d85b8de11e2324849889d31611cdb8635fc1d92f07b54c2593e30a4c429d191124dc258a10c13d451c6311a0891ecbf0a71fc3786499a09329c8f17f1315bc9793e358909190c12aa7a85ea6214f62d5326e9384e8a288d2c6574a8939074a725acaa8f54f53714d5f4259ab07b15ebf84f0792f424d5307b0ec23d2730cb1)
(br 102
(k 6 18 0x15212632453aa2a29552620ec2493908c87924c4f92723c093484b74dc24cc31510ad23ca109f29e49c9f94318229c47aa607d2dc4894b2a627c5192727413e908d2588a493f2727a885)
(br 158
(k 9 31 0x514bd11623c8c8ad276429d23542553907b2bc7a893292234544544bd2a43047908912a24c5789c97a614a488d4442223d46a9492ac468a91264884894a177445712322b4c696334250c6baa25649886910a6dca284649f92ab28b2aa62627a8a8a7612a578a288a12a9384658133224e988930f2224748af1b42558513f28a714db8444b1aa2309472fea488ca6a10a4ec7488330a5c49f8a29263d4528b8a925493a122055a7e244518bf16e27ca38a72743f9591128893715235c0d65bcc913e8c927272514389435745e424ce90694e44e57714616c4f955022992579472864c411e9c9435744e4309452324c4d509b91e1fca193113e0c92bcbf15551ca915513a3a498a2207b5443f83d93a6b8619471ae08c56a960ca53827545139354a194b1462245796e2321864dd4922250c98a7628e938f51491b1122548671462b4244d52f43529c8d72621548c8b71222f44e8a71e415615e9b8d511e9c8b19925c49a95d0614fc58d190760c095e51d3919253cb68bf0b2b984a85396d574c08359ae2f43689d08f4c51114728a5753b0d750c4ed2703297a748f5304b1)
(br 88
(k 9 27 0x182a28648c10b097a525311314ec52452463262488559260bd5244d1420a318d434e4146a2a9e192aa8a50b715e284518a72aa53c408f228ac38a493757409d922a4a725351109c96113b224b99552ac4e5371022dc2a4f51393543058713966429c790a1a726b8b99461aa498a11554442225f8930fe2b4258a50c2204b995f1461e4c38a10449466ba922c235453d55286204af9991425c41a8bfa3a0ab524610d55bc6353714a17e98898a8a64a4215344453d452740ca609110f22746b8909ea2a4c295d146224568c952c2ba2c2409555249c8ab2da3a4a28c11452fd3f13728e26e23d612da165211842bd35060c4b2bc498ad5244e84894e1523044e96e0af14ed59494c4c096506495ea586ba8a15e4f8274b726e1324a88930c30c4e88f132242354af14e2a45694612652c4e9d20e9525530951321e4a58892f41d25ea4e1d20ad185212845244d4af244bc9a913e4ec8e8872862b45c49787f1e5ab1bf048992a9a8e096aa8a7091304304458931921e5310c10c28c83589330c518354a314e304b70bd262938a14e41372421945386b51c54d452bc938811ab274bf09313f1ae23c8c8aea4e156524bf10248887146093244a79861865b8a703549152479074a4e1ae9fb020d549d6d0554ab324d797d33221cbb86b2da1646196f276284bc8a716e2043088f48435c4a9272725e85cd192da6086b89f91e254a544551)
(k 8 26 0x55982224408d717e53ca18a921a2221529c9432ba6a89c981514515551391569f88d126524184428c12865e4aa82dc152a4468b08ab6042a47d23a2925fa4205fa626094527413a26855b021f45f8a9059554cd91d13e28c9104aa7252ccc98514f57451893a1a474499432924fc9910d1e450c4748b0f620ca50f52b42645489d1265785542988929e4949d8b08d62b4a1820c890d254c9f27e21c5649c95660844aba2f24291d28a2a4518930fa524bd10d27e4c49d92523a15a2853909f52449c990b744449ca513924ce9)))))))))
(br 134
(br 108
(br 118
(k 8 26 0x10e2ac8c88d0c61b43b9630bd1025488b083232544af055a6e35c578412ec35c579260ee28a6b98b15549c438a70f217aa78af1165185f98d2fe5c4a986950c2047506b8faa799510622c5497a106a18890416044846903a2864c86b1111dc5788d2322049f08d1ae654204450d254c3a93a126508b89450d261ccb8932ae2843b8458949971276a49f126554a71456041dc412c617e5d8458bb4dc20ca28bb26eb998217e11a304af12a2c25084f97646449996286234b19273024d44489a97129a4dc518a71562bcd72324882ed270774dcaf94f09d2fcc3)
(br 97
(k 7 16 0x9fac627e26648aaa284c38a88a88a88ee488c13422a6b894511d484284cb4dc2448e8b7252285430a127c156938bd0af2fc830a88b75544a48723a2ace31bc509970ce49c1d83785728c5b87b2c221c2bc5b9c624c20cab09e27cbb)
(br 101
(k 0 0 0x0)
(br 94
(k 9 32 0xd69212664fca726a2dc2f1262a46287153c05e538539562dc498670e61249987d2242aa41866106cd8348a60d23284f8ab0a1aa24191a0730d24949f26614c7b1610ca5d80ab19d4f51c5d8be08b50d530bb0bb61537069244594cd84f9355c4c697f27e5dc468692a6244298ee122b185383b9262ac419252a22bc5189f132286609330e2244c2a3a16e1265498f2ee22c5793313f2443395f24e53caa8ab28e1ec4f83290eb989b8a914e1122c8538ce21c2083bb0a08354494893112444908ca2444dc690f65844f8d60de28633935152106c09330350ee2542287d13210237aa20a9474410ab242174248af146554208891321844b0831561cc4584728e28c338c608b0fa104b79572662a4a88a324a2651d08a5b8a88b223a4dc11d510ce29c5114f156888909331ec4fc28c8d0d21ec9113309fa86584af8950f61fcb1937544908370eea989f890a8e9397e1514dc544ab9b70f653ca596e27c4882b24685792227c54d4523aa88a2aca2a29b8c50c513ea482aa529f8a89211fc2aea2833ac25643c9111514fc94853a6e28a418bf1762a65589095147448a4e16b5444fd7529215e24e5dd795143485dab24a42353717528a27e48aae9a831457a7e27c3f9a510a929ae27e1022454911a0b74fcbfa862a2c697914958451d4529e099244acaaa28a4cd710814d451c5c5514a424461027d7512aa19812965242ad7b2d628eb787728a24c538a18428551551f4b74fc3f8831552de51427cba8834fca91514cc62a4218d51cb8955444e3)
(k 9 35 0x15508149ca29631764743189393213a3f848a6a2863097e4844f8d491d09f23a1ec889195444749b95528e2448b1515cc22c8e95528a1749a89105d5444e9631264183fa4a1162225386d26451cbe8830e42ec4889f0ce3184189f0d21b43297f26e18c8d30411a608630bf22c5d95e05d544a78e92921049b92913219421c0dd2726e27c4290211220d212a40da669ae13e35c2144f9221849092a28e334948e214e1121043f9762a49b8cd0f6508484c507f18a1dcc588b2c22643389f29e12927c4651d11d4dc4e86528e608a7b02176ac94e2863e89099a10427d110e2137544ca92724a14eaa97f1d24a4a49592c2104a39430be28c3d8c52844749f8ea11d18a234a783d29c668a61822a28e86087d2924c8c086d1d4518a39553344fd611475c408729c46982908468518ea628409525f8584a113f2864648d18a07c21d811571f4115550508abb0e10c3388728e5d87324a1fc498791442a4350a11d4389112be53c4e8990752fc8e9c6322a2a7e24cd295f29664cb59572ba6acba87f1761e4a691d1a913f0cd93a4095515e2ec9aa8a534ac89f9351c48e821d3f24e66aa213a2c81469f93227e2ca4e90268cbf8b2a4e13e3d84c91a5ecacb06081274b08af10a8c89f95931417b5454515e2ec49893a96126594d487910a16c2785914e27c8e9952fe9f98228a2c2a5af201dc9d5453f10a928264518854fc388c12fe5ac559790f64d4631272923685849f1825ec468c513f1b5470a8a7e314a392717b30537040977182a593526e18a13238828c9d11a408ab1763053f07718a1f4631491ed290c114b26e9aae203e8652523586d10a13249889232624468bb1569f87b05a4942a8bd99a88827cc10935cc578753025643e8ab19a28d2135cb7)))))
(br 116
(k 7 20 0x2dc418bb5b4a12f49a99514e1a42a9751330a735ca99430d223c65a8a474a7544d70aa534b188b11e20ca1895464c10c12fc1125d9860d72dc5456d32a1543e91d1463c8544b7264544a5053063a2252ca195611e6189a9ae48851cc11b44a44e89f0bd5148505e8951125d8813423044c89d2320bb2fcab0c729e2fcb723a244a9)
(br 136
(k 8 26 0x5b84cc264cd102538a30c752c132539271065287753cc689491e5cc204204a709d5548c9711ae5f8af1aa0bf274aa98616e30c538d51ae448bd0d72325d85f863aa258c578c317635cb68bd10a1228c9da19a0cba924a4af9792329995916ea88bb24a554e31270e2464498bb17a30ccb1731594fd810508b734a3b4578692a65b42452729c28e2dd2938c659730a894216e71a9224e6b853cbd224245990a11962f43c87711e3b4ba94d15d4cccc96d3422244a9732344a58908d2fcbca4215629c5ba621474a4ae95129a51c52c45a62554a70b72544c424ea8a8e5542093f2f4618af53c318224a731a58caa9322340cd15622d4f186234c6a528c82322349f4a4a695523ccc97309332c12751d4f27e4c4ed0ab16e5cc3b9471123b49d0b726655c4a48327e54c8c9552fc464910cb17e5cca39760d74fcb19752e2544aa9792425b465973624c1)
(br 140
(k 7 22 0x50cd50d524c3497f2ba539126b89f1161048e9430932acc113a0ab11650cc121435d211293342741d4bb2fc3053f0fa6b862a3a49c9a860a8a14e9989999a11a1829490a50c1ae629292fc9096e18e11e9b89930c49c9f89fa6630c4c88e91e0a3544d70c313ab18750d720c348b294f2144f85d95618aa1ae60909aa5d8c318a24c6691d38c204a88409523543152152428c5f8a70c32ec9109f1ae314265633b40ee578bb2ae65971)
(br 72
(k 7 29 0x28e5f976548931ae29c2c86a8f26643145d94a18a2f4710c5584428691a10d21c489186305210c13342ec2ad490f25bc9998f0d26844089a152684610691d45cd8d13f182234af92726a4cd9d30217676862932274ab965)
(br 78
(k 6 17 0xc70bf51c812ec4fa626083095e176a487d18a05f95624c4488f26e9499a09326441a8a38c604cb0ab5642ec6594a1766183b93128a6b875)
(k 9 32 0x2ec154bd18e15735547147314989630614dc2a2929962c6c497f0a717650c348890ab2bc0e24488d04a0e4309290d213e184939972e66a8418a750c38d6b0892ecbd12728e5e49498911e7682dd4347450c5d4bd1aa29c7694f0e324cc506a89317a5d86914a2ac769812521c4a394f4dd21151191494659c53026240c3624ce8ed2e22049f186235750d218a2c86288d20c2a4cb0790c4234671740eeac8e24a409f1757533a0ba948611860ba4198929a224628aa04a49f12a3b58d28a1a4aa8e2b08a18558a716e7188f3540bd2a4bb4dc1120fe9488f26e1341c8a518619c628aa2484f8891c6aea420f2354752c65082249494714e2042346198a909652ae252c08548f22ac524578610e2204b29570d215e5b9aa186a28c71b432c4cc769470e332c4a5492e610e50c5b4c72be49c4a42f4ed29c528a196e23c1e5370af32c8e9521da13e718d214e28e718a311e4a4890bd196408224a91da4aa424281c61eaa231c658812641065283095e2f43487687719657c3f94f14e22c2955511d2f4348538ed18a4a45d8cb14aa3a422dcbf0a90e2204448c517e0e28e8990ea2dccd1ae262079242999252aa4d47689918f2257923a644cc82653115265844ae20a75e476ac20f24c44cb1224251d430a72426b82a4a7b5266451c0bd32c61af2494b5ae658431ea794e4743363557935d312865c432c9b9311da59466899302c4aa20bb4c46b898899354348cd0894746598a14e2ec448c512a55c6b97e16e0aaa89812621fc638154bd152284429330ee5fcc685c45ba9e49c2a94732e2249f13f16e1dc99aba554a70851422bca89970831aeb195523c20c20ced2fc2fcbb04caa26053708328ea185b4bd32a574998a717e4dd211612a249c9a981176574549372662fccb1571ae10627cb19350c62a4409372accd4a4c1)))))))
(br 144
(br 122
(br 113
(k 8 28 0x29e524c389125e2ec61d430de97a61c0438fa2b45397a514ac8832a498aea0aa87d67c9c9520dc539124fd470af176584338730fe214b714307d08d2dcb08a70febd86735428e2ec21c792f4cc8b5a5e16e9f84894e2aa419331622bca11554442f65f86a96e27c3888110e1e4b086a9222850913f1621525087112a4d49787f29e24c3c9871166c8b126a3642e88d27c8e93908d2b43788310a23c3d8890fe69c889091263b4cb18717b2dcc30cb1292dc8e8bb62413353c9f9525846252923a1625d9110bb1244287911e4242b4bf08724429ccb5b41429f84e4bd31232c6a9521c43f9611b261c4a854a624d4770b71aa8c8a927219c378cb12a284bd32e234cc95921224c3b85d9aa29c17a548752e2474a99095b45ed891390a1424c326a4644245bca116213c3196e0b12a476854a121d4bf05496e664d90a928622c588aaa721d5290a14cd3709b9163069f94708b2a4cd)
(br 118
(k 8 31 0xce6b8a70f24cc9b92f23c3f8a733257c9b8bb12a4fc518a51ae1e49491149c09f5f47f0f2988bc9620d72c5490d71dc13328e609562ec27c589ae294498a30ee318498a187d0d61dc4a93e5246b8a30c12c45504e4a3a864f8d71463885d95e1629a84789f1021565e85ea6e524589292a435c38a6b86b50c3b927252204a78a936423c3b85530c50c4dcc311e46858a3228a17622cb12721525587128e444848650a93646bc813320fa53845a622a62c4c105d9524e4a50d935c3b8c30a31065e97e0871e46c86d15e214449111061dc35d091821625d86b91e1829c8459311433049f09f4a4cb)
(k 9 29 0x2dc12a5b9ae21c939430bb0a72f4ab29e09e29c8319a12a2c4bf0588c12fc6a89b94e334a78892a42a69b86b09a1c43f8a519a2ac5d8d731e4984384882bd37254194832ec6689318c9f8234a707949c549431764f85593716e1625f94322c152329961272c4a28b085e94957cb79710ea9897b17e2f24988d27e36a84854a6e27eac84988927e5b8658bf50c8108f0bd1752fd5318b27ca48cd23230c68cbb26a29e4c49a939292c785f88f5cc3582c4bf10229c4f9354fc3545590618649c2f4a71dc15e5d42c4c1186a992f32c2bea7a8e998998a19ae26a1769393e0bb51c6319a1aa5b899b6e0bb50d7b1475bc2c4cb0a768c29c8b27e29ea28732320b794ebf9112d64749c8bb23c3bb06142354124cd87b3164eca28a31164cd6d0ba509472fa35427d111615544dca90d7106604b89614e49a97a1424785ea921522225e99619623cc30bb1565f83399a0d22043c9111966144597119919aaa83c8e21ae28c492d62aa468c308b2fc3a85e97608135caa88b15e2ec50c5d8c264cb59334d46754505d93ec483c9aa17e51ca92c5290bb175073584408590e25885f88b15e5594f0d60e23a84a89326a4fc448ab1765548c8850da2bcd706583eaea5887527c162a196b27e2ec8c8af1474dc5e49309529c998b08d61e44295511260853860a8e1025290626e3b86b9420a79026b9492722bc3a8712862245f86b8fa23411a9c9521525589f929284204a50a72ecb705496e14e588459964cccd03930cd9)))
(br 140
(k 9 29 0x13108d0a30ce946628ad0ce2dc348c70fa214c94dc16e499622ac4c49f0a49510933b48a89f90a605370850c92b4c709338c4392723c32431d4f20c4dd792a4648a310e2dcc18852f211ab783b9492b45cd9d14f63c5cd811065dca595f25e27cbfa1226e6088a9330f25d4b69592be3b4a884989f96e1dc938ed5cc628c70c7214848999822eca70ba9332a26489b9625f82bebfa2a38c548bf18a4bca893f50c38c588c90912fc3b5810a91943b48a8932b411a3b9aa126338870b998b0ee9f83708e674c386734e26ec088723c544c11771c6c786a9061261624394e1c64f95e13e18e12218e30aa21243a8b996e6490914e2fc126589760c7544cd2f231424cc135c4cc2b42b5090a366cbf0bf19c478a89c6162488a7a7e22a458589860ad2c4750e327c5e4ce98e15a544cd0a931435e718558a91c6525434e41265d97729e29c628bf15e334d7057d513149885fa86604c388f31e17e4389f15149c27d830b74fc998bba9e15253cc70bf27e5445783d95635418c3591e314d73242ea9b8584b58bf5447713311aa794336e5fc9c9829d8324544ad2f22fc768c3272938a8a5e2bc4e4bc9512be5fc5d8af4dc3b50919b26e6089b952162629830631392c4608831761dd6f1271da5bc469370ee3145d909152538a88791da15a3b48118a4dc5d8af35c998539c631ccb050c6097e1f49510a2245187716e14e4dc50d392a428aa1916272ce8608719024f89b8ea176418c0ae20ab3058b0a753c28a5d93714e1624f89c9161dc418e332c4e4c309fa6e26e7199a16e254c51431c620c9b8bf07726e5483e96e22424caf13731422c4f8a19021ec5898119a5185fd7717e559920a32ea2ec9790262cbe87732a604848790b13042e8750cb4dc5f8af1563346288535cd9)
(br 155
(br 99
(k 8 24 0xbd2be5b4718d50c49763545253909317a4c4489391c61549f8a719b23c23caa981354234b72e2ba8baa3a548244478cb18c4595a1c6618124ba93338c1dc979865b97632c30d390c349c5484bdd136e334938978fe1a4a509357c5dd4f0bd16e2ed470c317c122629272be4585849329e454bb92735c4782987729c4a4538a916e22cd508a96e5694212949c468a916e24c9a9562ea284768bf09a1425e9150ea1cc0ee2a86326a1f43f9260c6568254b726a544b092f0f21ec4889330c458d70930ee528a889324e2ecab3242542f4659731da4988d0c630c30cad17e3242f4ab0ad2a44cc6296e4bcc1)
(br 69
(br 156
(k 8 22 0x58929142302538af1aa194bd11e15a548a997718a514ac95d1261dcb598938c50c8a9970c95acc08a91c65bccb0d5ade3b4668a92be9f851ccb24e6095e2ac2b8a99261ac2be2b97d0ce658a39c619657d4311e2beb58afade6145854508f574262628ee2a6cf95927e2dc93ae614715628e548a3996d59af1452ea2a65495565c624a1058af68a8bd9472ba648628ee0a7454b715f28ecf93f5242c22fd7b0cd164648539622545085387f23a628acb1216e578508b114e51ce30c935e5484fcb708e30c5185757c234cb0c33046bc5e91514e304d49610a757c5f93f54cd9)
(k 9 31 0x5c4d929251cc3973276156ac858aa20bf2ac4b12949c524304a754c0432fcab07e2946a99762c29cc516f17e5749fabe0a91aa1aa3e96e3585393f28c5085395e085324528a31aa2b8179470a119c5b8de1562bc2dec6a764788e8c914e554569961713b449ca4aa24a49d8d90d515a8a8bc9151b23051d14912c5b98617e292a299b2f255405d531932ba198b795a2dac0865d1549cc3838d6f2f257c2f87694e0668aaf62f6518b7a7e19211c2f9430c938c4797112732c50d3b0e360453a52b58528af8932b42dcaf0ad38c8a84249116e2a6568c9302a38538a999218acd8b7212a4819c62a8e324330bf2beaa8c38c93642b42842bc6b15a6186f16e3b85ccc08773243f9452de624388c315a12951c8d30e32e9386f2aa6583b57337215abc915252196579871b2b88544618811561424989391e2fc3d8b1324bc9150b12b42594714e518a48bcaf65bc489593122de38d0916f32493a3ab08122548791421f4bd12617a358692126542b8590af31429c670a72fc518b70b11d42a45f98215a30ccb0a39222b5150a705f94e32c618c51462a4528790be1ac8d36411caaa4e0755548f0ad18a3b8a88fe304548b10d2214a198d17aa981fc5694315ccb3462ac5785697e1566c8c6831aa27185fa7e12628c6b1151591495dd5165c0eebb9cb3ae50d6f0938ee1f84784719619d5f07f1b25bc558c55542c45196e0e354d471a10d934ea89470772dc5082fca31862ac9f8a52d671425997524578a8a7657d7b32454cce97914757cd196f15f5149f98b1522be51d5508d15a5844496e1dcc485e5555ec5856d0c94545548f0c14c493a3a0c90ee30484b3a1821d4454c90ce6c88f16f32c654a99da146a89315c575))
(br 94
(br 159
(k 7 17 0x12957cd729e2fccb86caee2525b86c8c630c364c0ade1bc18ab08ee2b262c298b115a5cca79452861225f84994e08d4a4b767450c5ba922da525330ab1ae26639aaa0c62ac6c8730b129c548aa92608d2c2aa9512e650c6b0af314e3)
(k 9 26 0xfe1626084895e2ac0f8bf8230d6224558bb24c24c4b11d1225488496f29438c5d91a1521512a468caf0914d4364c10b7284b685ba4e4bcbb1962fc454949460bb2dea895a15aa78938ce25e28449cbb0c62bc658a32da64849d591c68e8ee0b138c33aac8cbaaa53c338bf15e3b8bbaa232ce596d2be999470d91522843483f2da4d44685b95a2bc3394e2ec3d9c60c924ccb16135c475870e61921744887315e17ca31512fc474a70d91c4424578555495d4ad0790c55249895137299857d7521432c2ecd73041763f8a350c5842c4e332e1cc5f8508a3a92474998922aa388c11bc5446c9860bb35c1b87111a29c5694f1824d4ab0b0aea454ac91d2aa65caf8619426a83b88e94e938ba8a4afa49c3b82499617c1dce34e42865d8ba9962fc558af17515e1ec9999710a2fc6c8ad12a1dce30c50d7284931270d71546094e2ea9ab3a0c94d49383ca6615e9495f12942449cd728ec086583d9ae2ac2f8e30328ee09e6b8e31bc2a26b97e286a38568bb29c65c9398617128c56b0eb9aa614e292424ad15232462851d5547416e5551d1926c813ca38ed29d390672440ec518230e65d84c4ad0fa3146c8a1122324238bb54c14a2842ac892761eca39760e654d7307314c2dc5297e17635851c6316e5685d8388d62945695e1561ac2b4b729c122558a995e2ecb98a724cd70a723a30448831992b786a8354a7176338a32a6325290538ab0f65d8c3a3a2ea6485095a0de4885d8c395629cb10552a65481bcb108d5446286526a2b45b86b14e1265495e718aa8948ed1ec1ece30b724c378a28d2146294b795d182524c30d914a2a5ad1493545d4a4a5e142488585492fa62cd099526a6346a9711262455117d2e2545730ba860aa22448ab36224db98d17e38c584690de2346a864ad629cbfa7622a2e2354d098b22a5bc53955192a895a1c68e8544718de12c579290fe29c5f8c915a4bd531dd7b))
(br 64
(k 9 26 0x3141823d86f0a92dc538a5156d182a47723466d711ae2928e86295111a16cb113b2a2af88ea5e1826581e4776042ad431a30772e6a89291ae2aca18a34241fc24ce311ee582ecc9284a382448f08f146244d710a1763784a98206a304568a90ea182648d51426e4ce92617c32477093152718a895615a196768c112251c468ab1aa8485f48f49c2ac585512524558718d0cb16d24d512d65fc665b712206ecb862a2a0ae718c697936665c569271dca3987024c8f14a24437877544a35cc4744d4d71c61d45d8a10333b4568a5156538588588aa1a448860952574bf0c916235c6a94719a2fc55b02a9801a8f23f94a5d83c9621465484a9562fc1e5150ce2f22eeb083e97317e514c29592de334c58a916ed485d0e25c4a3893544254559822a6474338b11ae539b23320ee35d7d3161c4a11522349aaa26342a2a4abe2bebc97118d5fc5e56b17f2ee5c5430775bc948bb8d73526648491d31a4d4b797d2e24a59d0a11ae524b789490a38d471512fe608424bca9257cd096d31a5bc948af8514bb11a2acca95f5d4bb9af2de64c24cd708d29c24d4719aa8850961146215430a1ac28e8a1ad62924c57f4ec28e84b022865f46a8a38770a13148a8559c60dea18549820f624c6094eb9860b1631635d81151334544bf54c6642eca70b094a304bf97914224cd70539767183b1751dc5d4752d616224c5499228e2c494a920b129c18daf2fa57c2ec6f28e4555303ba8a50cc597928e5252f15f474d95ec1463044793318a1c4b108f1422a43899d2fed688d08d1dc2acbf0930772eca705711a428b094f2a2cd8588ea11e1ae518e314e2fd531610932c42e8ab0d257ca19b710aa48d79aa2e6634ac9af266604ad14547454c9a959302292b09332453f)
(br 84
(k 9 29 0x1420c1284a88b6852b5e65aa62a650c53945196578b9b0a2a624d4f14f5541dcc096f14e2daa8922b5926b695d14e2864a9890652444cd5911257c5454f05d3b45f84903faf242899a722a2aa8a8a52a48b98a52522ac608cb16e25264a6a19666832857aa62a6a88718af32c3b4930af29c54d871491922a8524468bf1265da12151314524c917e4889629e122b595f3369d865a3a08d10a3b87f1262acd90718c15d4aa88e9965c4ae8d9302a3825238cbb11a29c34a1212617e8494714e10a488fe0922145507f4e4c08a11492be1bc9494712629caf0d78aa6c85782e8852ec538a311a2846a8931563644b0d91929a8b98892722843f9820c529cb689130e2ac3c8c91828e89c99abd86485b4998be5b869196244ad185149554292baaa24e453cd79da126628329b21352dca70cd09650ce34fc244769790911266294f11a30411a5d8c529c4486096218a518d919a0a72c4cb0768ee3784ec772941fcab0932b428e578bdaea3b4629931823349f9331c629c658d92fdb7)
(k 9 23 0x2b8c91dc568a31aa15a6b8ab11e11e49cb12da2a2488a70589b26089ab021770ee5fd61286474b696b14e5bc6483b9da9d8628b70fe29c518851862b428cc94542a24cc6c8ed0de4bc3f8a515e29da32e236e3996d16e5086c9092fa658588910d9424538c90912b42786c9425b4a19c651c0ee519091da38c538ab1332bc4281e4c933a49c5391215e588bf19d1925ccc1049ae6674348e31da4cca48853024542c2939425d8509510a55245f8509922c4428ed14e4d4910a51ae1942494f1861cc55915077284718c90aeb5e848399622fc6086094e6caa60c51626c85d8b135c5b8a10bb38c428ad14935429c910579762b42a95615f1e44bcb0aa264871828d61544569871561225794316261813c3196214a648852fc1da30c910d551c6b849ae22b43481899d3245ad550e36041a42acc914e6c8648d91950913b0d551caa83b91a49cc11311422949a95533a2e66c8cbb160be558a495e2e66b8bcb0218aa38bb8e3192a18558af2c41ec4994e1b25f8a3951305535ec5441892bd5118ab991d16b5b4a786ca6a2e65bc8e97d16e4d59d2fe6045bd390d95641866caaa286a48bb96b4cd3f))))))
(br 71
(k 7 25 0x12ccb1626594e178a91562e62986515a31c324bf14d272a48af14f4ec35c53c6587713ea89351524986b97628a5844cd5f1aabf829d5119643853d8704fa9e638775bc53c15ac6aa21945f876a762bca4a8614e0c6569c6989292ee4fc8a911)
(br 152
(k 9 34 0x20d430ab17a6a95329a2b4c48ab53c5188710a0f24996b09c98276981276244578cd17e4d4a718617e64835450d6105797ea989f28aa385fa5e68c9a850d4734654c5396f29227d970a757c2ad332ec3549987125e29e3543886b2f621c97982324938c369c3046a89319a4ec578a9302c384d44f89c97e5845497a2bc272578a929228cc395614f2ad3b0bd3543544ecbf1ac2a493053284b104092230c9c8bb19261c35840a861aa4198a0ed27c619872de2bc978bb1dc1422ed4729e2c4578930ee3149996e1530c51526a98d0d52aa6346298226a569712d6624978c316e3b43ba9e324c70a88a68bd1e4b107f1422b45f9794241249f1092ac3147126a0bda8e1c4a118a5b85585cd47524591792a62ac848d20f213e57a722a65444fab20792f4284b128a2146a8ab30219c5d53949c176ac850853962bc9391395143989c98a14e6398204f92618c5f8792c4c094915e31c5e9920b115f54c7f0ee0c6a78af1561c4544c71614bcb6857d4d29e629350638f2939da6b8a78ed0b114e56451ced2125bc9c86158427d7f035c8eac2a88a7a8e5545b4afb024e4b7aa61021492c54f14650cac9392122a4208ae2bc0a12048eaf24d4ac9390b25bc3585712a24e31ca98bd27c648930ed5acaa8648ed126318a92b429c2056f28e2a4aaa8a1272c4608c91525d82044f9da3b851d534cc2c42c4c915e424bf1860bb2865b4a797f204359a128a18eb7840a8e162cc8a9a662a4324c50460e461892658ce8cb29210e6545f83d98a20c6689c8c232c50c8551c2c4670c50cd2a4930ee2ea04765d472da1dca10b7aa2a78b68978b597a5b4a91da664c705ccb0a8e544c4959192534aa96f302a98a1b2a29a4e4a90c55d450c672d66acb687722c54425e6397a5eca18d51862ec558771fc51c2a5433125b43b94e1922eca98cb18e30cb68774240ea64a6a28e53c9c89f14f324848750bd704568b12dce3)
(k 9 20 0x27c1b24f97a2c4848911861860339425d9b2176354318c315a2c4bd17e3142dc428af2ac668914fc0862c45686b27c4487f0c22049d9920468d64f89127663c658ab2a417d5310e14221c8d0b72849f84f9623345f8c5102254d915a15a658a9992244284568c917e54c9f85712232ca91c70962eca997712263caf1971762bcba8bf32a2dc9f9b71da60caea9297843865c468ad27e2fc4394e27ec589123a5e8af29226a9c85718a30c649161762842346f43491d18c4721c358b72249f17e1425383892211229c1a47d292204a92f40c65e8aa9222ecad0bf16e8485e8911427682eca914262811a5e99927c6288715e474cb19933417a318488851b222c559531964f8458c213e0d4a98bf2ec27c6595307d2f4a906b2846292f32427c508ab0bd22c539aa2aa1735e43c97f1b22a69ca3a5c49483c83ca3a4a5511552a45fccd0a95343355d0a92445546295d16e7048ea922522445b8c91b22a266a9e19a5753b2c547))))))
(br 99
(br 155
(br 164
(k 8 30 0xbb1865b83ba2a204989092dc528911511c65e8d5284a387b03d8d51861a44c947324848a52741925b89d11c5848a8c625e16e5d95a22a38c8b0c93b4285290bb14a6b8ab0e92fc4781a4ad16e23c1fc9d13121435c24c6928e354568c3284ab92927eaf85e9960848f6a894e1922a24a8bf0953b419a6491e4f44e4910528bd1aa4bcbb1322dc5598b0a653c4ea121766582ecc92122ac479422a22845e8649222dc9f9c60bd13a3d94e17a32cad13927a8e8a8a52548a88568ab17e8a8cb26238c538bb0c94a49e8912a655497a6a15605d992479520965391d08f2b42665592211e618a6a7a2dd1904883b94a1a44e8a10a9a8e4bcb18cb2ae68c9c9592e2b09a10bf4c429cd515335c17e5ea2a2dc2dd1d0993b5091025949f848a664f4948a89393a4c5)
(br 154
(k 5 10 0xa949cc11ae324978530ed182a28cd1611328a89f9c6454c90f2314b18a913d4fc988c10d74ed19)
(k 9 30 0x1265e8558718ab24c619632664bc7f1096e424d570719470bd102a8942554b887b234284718718e24bc6f07f334428a88bf15629c4e5733041da608ad32c24438cc911e318b8852a724a4b18475092ea3b55729e27255c368752da5549891d38c295b927a2126a89d19a1428a9330c62fcc5131266494429612f65645d89d19a51c7191518a4a59d07121221429cab15a4546189d1922ece905d847957314b68af94e2b4318ab42429ce909323a4cc9e8e32ea674c08ab28a212468c92f418cbf10a334252468c515618cc14fc18a29c5f87b1c6a98631761825596d13a1924c5330c117a1fce910a13a8a98519a515650af92928e848544772ed294a4bb29e5b4a69552ca4f49891d31424d3315111c568949aa17c4e424d0923c2f44992929c544bf1093b44e4cd1392524ccc10259267488486f2665949e8c90934a474a7e2aca905f853853ae662d5f04e65c998bb54c6189485e9d2304b2aee11e5085395622a1d25d8de156c289c93f5ed270d517629c458e317e2b4234ed1565dc61a320771824a4bd12928a5556d0bd1948c8e91291c61cd5719a2524e8dd8de214458ab2dc5cc9994f1ae6145d894a7a2fc7181a4529526549399d2da2ca304aa876b3a5e9920dad58609252bec08aa90a3024e830476a726589c8c929e1bc4ccb70812a47192525e245570a10e229c629612a230c5b99a24e38c5fa9a182182768e3176a28aba2a14a0496042ec9c91a23ca131622aaa8ed07114a4e9471ae11a5582aca129c234bf05096eab83f996142604494b9b5655ca90712a2674b6961302b88585293041dc5b8379c62fc538a88fa1223d86307132c284a9031922455710cb304c5424176648b995231454499093604bb8c30712dc2ec1523b96e35cbb88d1564089988f252608cb4655d0aa9512be5d4a692518217662862ae6176544a915f32d091252449e864a4e35d3b)))
(br 113
(k 9 27 0x1522442aa54c91544c584891e142b68a79862725b94509c952848848fa1292a53f0a911e4089eaee2f49793b10a2929e89fb02284a285093a548a88fa2922a8812c212a284b70a15b42f4c09ab2ea274c395910a1dccb9491fc2a4928cd22a584284aaaa2a78ab8c317e2b45ba121531c41494f4911fc2086919a4242a86313d16511324252a886912a2f44e96b29a674978852ea3348a94523a2b4389610a12be8891a0d7aae4bc9da4a53c6bc669612729499d28a455351511061844889516e2345098a264152a89752725c48e8cd1422a204caa21e55729e4ccaaaa622c52cb5abe28a19c3888b266b88a7aea2929c83f88f2be53c56a122a68e9920fe2f4c30a92125b8768b7102214c69872ea5b44e94726655d1114527220cb687717e2a2c58bb1452dd2f18a0a899254a6a9888489a854aba478a2af2152704bca7227e1ecbf0cb11c4e466c7d68c4e4b8b1647427c5da921521525d94e31629ccd07d4bc24c5b98a4c519)
(br 107
(k 9 30 0x4c8ed0c14645fa7e54c5687710a1d45089d0a132c13a594aaa7e2525153555c0ab22294a324e4848911d2a48515354c429455c748752da9f8929da38832d252324f4264ed14a628bd9192a69389c865a7a304bd860aa63346ec41a62314465090cb5dc928fe0538c55846097b2f2554b8aa25b45f8ad2be15f4e53d28a15a9892751c42454d3126a2349385b0ee2125e84e97e13a4285599a2946083b4c949429c76a2228a52cb688d2ba1269f942222524afa8e0c14a4e909d13529c5283f9924642855d28e4bca69111da9e8a58928911aa18d0927a4d49391919a2fc768a53154f1a3062a4a9f91910a52ca29311d24d4bb0ab050a7a419bb2aa68c4655d1964251527a2345098f35661c66aa22643c97528e304558a51515143a5532c64ecab853a7e49c4f49fa6a13229c5688d14a274ed0ab15a2744c4a12ec1e4c50a11312b44c4a72ee55c649151565749fa120572ac498990f232c3b88f10909d2aca70e92ec4c47f131354668c51828c88a91128e3145e864aa65744795517e29450898a123a4608e2b9815120c3e956455190ab2b46587514a2f4538a12a60a1424c50c53042c28494f51c13f29c8d2125248aa2214e7484e8a7222938649191c58b)
(k 9 29 0x2146695d2ee4ecaf9922929c93f2121567483fa221d24689e854a625e89a853a7a8a84f4bd314324a50c12221cc419471161fc848bd08d29c2f4ab10a928a39392aa454628e91532f49993b11a294c295d27e9386249aa4a5845b9471290c3444494a731aa88998a74c4525751314244a452d3d23424a548a731a574569471562dc6288d33458c8895f1334c4b9aa62a6938a489895232429d3516e49c469472baa2823d3d0a918a94862a122dd3f0aa94e8a8424648d52a262c3d88d23cbc92924e4f4ae8c518b0b655cd78d51925e44287d15a4ec9795219260876986444558b72628c8a989388d122464c12921e45485f21226a8a99b03397aa389d2c6324454c318a2dce90648e917abb8c31422b44593112663c29c618a65cc24c832c64bc5b8ee2921d25e85e51113b1f4555250712327483495224aa992715114e98853a6a5583387329413a6088b0f61d23b47f2523341492ac9293a1ec9a9513248484e876a92548888ea2228a81da762f4528c61062aa5689d12258c4587314e3b820cbd14a6297ea787493e1828e8611021c4888632f44187695a4243052911e1da4687507b3145d8cd22a0fe20c8a9421822a46f0bb18a4389d04f8388a73b53132e4743a89d15a6148a93211d11d2e67485144b0ee9482aa124e41947d10e454bd02a97a57d110a92644e92618a8c8929110e22ec4087512a62c5cd392922648c89d57417349551294cb))))
(br 94
(br 159
(br 113
(k 7 17 0x554a19921525086714e2e22b44092f2dc5896126a0ee27aa88b71324dc9a854a8616e4dc6714e31658a7228a4283254316e5b59d147234a89431f4538a1a6e2344dd450b7674122aa8c207150d29053a86408538a92c411ca1abe2be5445ba7a2a250c4f8468ce2a250c9907d2c44dc950954f4418d62a24e5353642c20e2488371262dc1c4950af51cd90bf3244c8a12862c4c5)
(k 9 25 0x17f24a05e2ac3a47d24eda8710aa234628748fa0e22522a88d1224246720c49c630ab0e91ccb1036962314579290d61bc618a6a1854a920ad494749391b22645489c8ca5b9470c13d416e3988d1b23b8ab9270ab0ab47499947126538f50ee4084912903e96ea19270ee51cd50a30c315e4d4428a91223582c8de474408d50c32241bc4488d12269c119551421ccbb0af304258618c923a2b4608bb24c195330499862bd7105691a11a608a4a3a17684860a520fa6a96e08d2dc604849494741cc651620c5474931aa4a41ac5b857a123045485898a9c84985b8e61b24cc9e865474458ad09c474b8832a722ac3f0850ab30449aaa2123644b29d370bb0bb2dc2842dc6a9763b8a89811ea4cc9e8e94744e5551092b4364830ad53c5cc7104b2c421c5d8d52862aca90af10e4889b8b71d26489b8b111222c578a327a18c378931861246b28e2f8aaa221254a418684b16674495611473a49e8548e24742867686b3241ad330a75544249498a23a5889ca2221248827232aa22acba88515120432561222143475250c916f474559832224cd9d0a914e22c264a30864cce90e951c49488843a864f4459060e24449994916251c92aaa28e62cbf94324429d4f364bf1290bb04fa522dd3d22214e928931022647a98252429ca8a123b4628bf0b68ca53cb98992aa50ca495e1251cc9e8bf0d62bca492224a2ec3049294e314589aa21249c9a8710fa204a48990930932bd29109314424ed0990e6bb9450932442dcc909312c748bf4dc2bc748a8a4a4f4ab0e92124281262c48e9771829b87722227a3c8a51d24946510a244584469020ee4f9550bb24e3a42bd3510a4dcab0b70932ac938b12ee27c41a9e24a4dc4f93d1064a54905395618c4f43290e27c9293705ea18558651d20ccaa93729e2fc3b84385312553364d7))
(br 154
(k 8 22 0x1da0a594511ac0a5260894a7228a9b8b09d22442c2748ab304658a72b298832a9228a1547313769453cc099134a614d49711d22ed2916f4949caa208154c9c8539434a4489371e42a49b8913141761d29b8911daa898324a58ca19395d42ac4a5274f453c94a6624a0c91310eea29332e2a88a71514a42c539131554a915f5844c48138c4f44954f26e50d5d04092914e9b8911c65143e96113e4bcac9392868a8488929ae38cb88c11622ee9e95f15950c4bc3a54f2865848113d4541ae252a49533a4a8a8a1795142f6a29ae294348bf11630ca992912231430ce92aa9b8d489b9291d24cd552ae27c6499b25e4e44dd4f49cd9)
(br 164
(br 98
(k 8 23 0x38d252a61514dc5847945438ca909222aae86514b4f42442947914629c548490ca9c8a5ac61390631842487d364af2622967488e8d7544d09430a61945386ba9e14e5f8a8af23b4b28bca62494c18831cd0902883b8d61fca393b244448a716e6a8718a3a3a6949e95d22a5883652526e51c579311629485b84883c9b21b22a9631024a47722a1925084895e2c41dca705951d330c9163192929472724246a89994e272588a99d22629491563c1922445786514e3a5391420e6848d50aba62588b72522048b)
(k 9 27 0x15107938c398a890226ea2838c9127c6a8a388615a988a39d22721026c8e92c45186b1bd0da5d4768831ae214519872ba2eea290e17e948588e310e2c26c8d745460c3a5511c6244aea5e08326e9c88a9ae0dea288ab0e03f4dca71471ea3655d0d91e44548703f38c94858c18d45204b5911272162324888ca60c35d290654f4585471aa1424886a9372128a89885fa2a7189b89ca1238c7957c1b2a1a5e1dc0ee54cd78a722a12f365554dc588d723a1ae9e8489424c46a8b9a2253c4552924a28a748749471224e4ae8ab040a2a0ee5d8cb14e22c55a6e44435cd50890ee58525425511fc28c948438769021b2949750d754455865c1e55f14e439c63f81fd5f19c18d7b0ee62c29c6ba9ea5848853a6e999571310510c9185511124f4cb0ee27c3e8830a551c8e94f11224c8b0ab2444a563092354544a7038d312e25d44491d25e5dc9b8ed0a22b49c93d514af1512040b224c4f94f14632d3126e2044891d27a224b10509922c453aba09118cc08b106a2142492514e4a4a787d08527232881364364a192f1420caa89473a44c427d510f6474a9841a5e2a2248a89aa2a2658ab0d92c45d4e92c6a58131302a8975324e314e354790770d2a4a5742bd37262a88e91512725c45515115127d470892ac3252f4cc4744f8ab19620c32c36e3b8cb0ca2ad372ecab8a3a9e25e5f891424a9045a8a14e1391552fd2f099474d91424c43d9470d922d370ab87d0d922ca71424f4ab14553ca5807b4dcbeb461e4774cc29c2fcd908a285431473542fca3a521b24a49f14f4440aa0c2b08c92a29b87b2aa0f62894f1424a46a91113e8a8648bb0810fa2fcd909915621413ca71423989d8f51dc9881ec8151c2aca29156dc18d3d1614444dcd50d527c949ae0f2132a89152724a4db96106350cba8a193e15a988339422bc4c51138cb7))
(br 169
(br 107
(k 8 21 0x2a2989430c0a7a949751434bcac9570e228a7488507483f9624f97523a324ae8ed1b22ec5f8ab49c604f50c14dc1fd2518a24e4891103c93729cc58911372bc3048d1375540fea88a114a74ca3a7a14e1c44c8d5142244c509f1242b4bf0c13a44c49388d18a5d8609293d41fc3153711a9291a1c4ba92728e4dc7689106095a1247f142324948a51320fe4f8bf15ea18328950a61dc3789314a2843049f32c544888c92623a4508a72ad3909b976176a395725e53c3782f8632ac7687714f07f50c9793e0f60c65d95e0a72bd8b13725e2ecb99451da3a4a793124c27c499960c608d29d370ee336988aa1b224429ca131509)
(br 113
(k 8 26 0x1290514c94c4b995f26e4749eaa20d52865c55129e574ce91d15a589610b111d11c17e1fc8b08b0c64f4470f232c494772aa17e9b9452a44c4c315614a5d89887f13e1bc318a88c551cbb8a112614a5d8c3244314116cc8f20dc5d8a91b41122623c9625784c4b129d390f5155245110c92a2474b087725e4dc4a43c95f23a5c4ac9252c2444a793718a50d3161c2044a4c9222428a89432228a851d430474dca59330ee4bc538f52da61c4295729e51458aea32e286a38a2aae1fd391322faba97310a1dc871512ae184cea4a286564a3b0e60451d612aa28a26492959102538791394545454b0774cc4a4a88538911511dc62a729b88e9454bca78a38a8a6e55cc08a8962584a295929e2bc3707f444d9)
(k 9 40 0x8e9314949e8991822c474a86131162a18e9154284530722525488e94657450d152964cc156848e92aa286a29292964cc9cba62862a58b0e955c0f255494a862227aa4e10249855927272284554a94dc584c5109143304e98e9046a869295731629e9393718a14626e628ad2622149305b2a459046a860fa438a90665d821228c3f93d11230474a6e2344585d9022aca29555cc4745313712c4389f1ec0f617628c6f0e608c1d8a725214ec584587e109544b68fe316318af0c34cc1d25da4e1652da304b8b1697a6e3b824e1613145490e0bca7a8623421d3d1ea4dca708728a65cb794f5fccf86ac9f28a4e4a88bb0a6b99330f64943786318613e314a89870de1fc9288717630c930a710e14e6a95e0de21c5f0a782350cb793308d5b4ab14f24e124ab9250a617c64849a722ec372964bda34e47d21cb197b192244258bb28a5b4d79972ae2343888e97549c50d7f093a86c584687f14c1b5bf08703cd395f0ab0fccf94b0662860a150c7f1222543888d28ca78c50a31163d8af1864bc3186f0438860cc54927036a86cb86aa3a0faab83f8d2286bf8790ab62c3d85b27c50c1987317c470d90a70ba9b24c43649125e5589918a9c8604c58611d2a88a515a3983a4d91da1cc3086d1eaa287690a24a4c5110910911553311113728a6c95e28e1929ba2a2862bc50c87112214539154a41fca38ab08eb197e21207714e9b8e90852a460a522128e9111094c414d7311d2fc2ecf50bb322aa94f0a8a122664995a0c92124a4a786f2b2408409d24754514327c27d3d09e8538f29b9812ba1b4428c10b6a6e2c8f512930251cb9a8a2b44251d0611626c4c89432ea628568bb2043a484a9e2124a4c894f10a5852513d44465161454cb)))
(k 9 28 0x5441c6245111aaaf8c10ee35c93947035d5f27cbd92728aa78d72aa58cdc8d910a1c4629a3356445292662f65f8948eebf86952917f49ccb13b12752d610e34bc49ca2a869e95704b129156156938998e6444a88459512ee71a7a1826a8a1ac21dc2452f2ae9c9091391510913169c8a11825857b36e196459af346332424ab9552a2304bea861ae9d84f57b0c632cb793b5dc305730a193b34a8493d1093154f1092f6284609511dc5dc84a5e07753c5f92f2ae99a4a212304304d915f2121929c8ee284b28c118b5546b94f276a89810848ee1b460a4a2a24252910a2a28a9450378ee244528c349c35cab181031364498d51514a4558a118229ca968c4a4244c0aa25885f8b750c244324cb1620ee6c89315928671864a8a22a5b8454c949c554c11272a253916212b682aa9498218b544488ab0512dc6292728655c14e6c8bf0da5f5450bb2a44bca51420d72445b99214a2c5291c69c85da2a31a2a4b698518a55cd5979302077495511514e44ed290d751c51c29c812fc4bc0f6a896d5dc28d47316304a19733241345d8469ae5ac914257b4dc0c14ccc38d73525e4d19612de4bc146a89b212f545092fe4ecab888af65cc4254318b0c550d394948a96d2be49ca2b1e15257c3b543362684c89612da28ca794b09f147304459595143b9273025549991111124e5b45f94f29650d3d1c62c4f5)))))
(br 84
(br 159
(br 113
(k 8 22 0x2ad5155cbb1925ac8f1b25fc55c0ee489922fcacaaa0fac585455518c2fc3b8ad1c42b427c772042fc649621ea54c5699a28462c554d91764a49c835ae63161b8364475445097f51c3243b9191423d49e8b124c4f4aa9510fa53c9298b13d32484919081142a183897e2b427cb11565b8429470b662c4c8d90fa284418af17e2b4768284d92524645888117e50c3e96e5382243e89115a2fc364a715eaa88b142334554ab4dc4949b94707e2ec4088f13211c2fcb114255cc5)
(k 9 30 0x5388c9492a228c558cd50cbf8ad2de14e76823c6495e214872760c529c93093284315551ab14ec58949ea126232524b19772fe28462aae998aa89f1dc29c4384e565126544c14f44ec94a4e2322a224a43a865947a8aba662869e87724eb988e8a12dc049cab2ae6488d1321ac53a862944e8c515e334830812dcc08b10ee6c82ec770499764a45586515a50c5c5190a31ac589921262ac5dcd497d15a515711420fcaf95e1626046f0a33345384a4d5286334b70629461243286911a264768b715e0cd62ca72861c45089d1566c8948ab16e5bcc0a12316176176628a798128a6a5731562b4570fa176318628bb5dc2d9430c92840f2498891b21ac3b95e06b15a4799a14e3243f0c957c232364528630662bc558b12ec358de1922aa4d4bb2dd5104e53d2a23b4b294f252498b72865541658116518c24cab14214e668f51294243b4ad305371371822945093b13253c4785d94326653cc51622b4e928e0e2474ab2c4579472663b45d88315a1b29289d11e2944dca88873243646913d0e2ac829caf30416e7494715a23c608692a2324929021629d849549214524f50a8a6e3245b8e915126e92a12266948a69b71d2274568ed14e2ed1904395332458828cd94742dca38872ac1dcd79554cc4dc4e95a102538aa8589d229c319761822ac6694724e29c835fc4a44e88117120c4a92f08f464769651252a26493b1821064649917f364c50710d94742744797d252588850259621626099210e24e6090613a538d886cae24086c95724e29c589492ca205910b68831323a44590e28c5282b9561bc9b8b7544274ab8f52b4544438ad18211c9a9b71d265c408a30623644293d08126e31843a4e29c7a976a18418c903622c538d924e2dc748b1266a784385588329e2b92711e2243b8a518a1ac21c21cc911a1dc628e914a2c4bb03495655c7a88b0d6848a7244bf))
(br 164
(br 132
(k 7 24 0x23c71aa65fca293128663c9786f11e24c439762645189b9021372eca70513b4274b29562b45e42244dc9115a20cc59652e62ee71af60fe23d8f2fe21c4748b14628e428a72fc146a887a97e5b85c4aaaa2bb93b2e62a6b195714e1f42ecb72d6604db94d0b74c5370ed5fc3554f23a594770579764f8288931021371dcbb23a658a1)
(br 156
(k 9 27 0x1331da51c11e64a4a2be9e8a194546423c770bf2dc4c4c525e3562868c8648a9a8e438a3a7a5fc514472ea4bc1b44487f10628e9e85f2fe14a629b227a508508c91dc116314b1147544ba9253829888c8d929c0aaa28f514a5b9c613d2c412c3b8a327a648a7354364e913d26213d294604b10b14c4bf87f157464ba9c61572bcb193d5145099619215411e324570e307f324cb0c91a424d750692447a8154c9126578ed54c4485fa322dc244988a511e1bc2dc931124f4c597f2d62eea98a319672cdb8a98991125783e9da58c7703e9622a22ec5f87d19a2c4559222245dce33642fcc5b5638cc0848aee514558692f251c9e9712863b4c91622241c6588ad1da294a389316e07b544c92bc668f50554772443097928e3b45b8b12ae1fcd95ec2f69889111223c3b8ed2325387188f2842fc544cb1562845b8ad0f2748604a393d19a514b88d9079194c92623a444824c570fe51c66922126538649c627a558bf16e19a38c8c93d17e2ac6a8e9164156649422b4294ed22d37)
(k 9 33 0x32881142ab95116e6e4b189b8224b12a21445fd5f1511740f8a314a204bf13e29c38c949aa1626586caea1423b9761ea38ccd0d52a2284830b72a23554f0d93b4554518d92b258d750c253c49832ad6354588cc87738c2dd7f4dc15d3125263c4f953038d510bb4a49b89d19b6fc2ec7d2fe9889ba8626e7689b9625dc38cb71375646caae13755ca1abe0a8ae61f4308812fe3b494aae564bb8b11464398332455c4397f1061dc5788130628ca19592b48e8bd97f2c6364949c510e54c538bf2be20cd889f15a4742ec4f91d2c53d0a72ae1b29b88e95f50c9ea321572c42988716e1765f93d29e126538a11312ac569d20e321c28d571435545b97b17b05f9b23b4718b127a32cc94dc274e91370ee5783b93e2b464cab9064752f0a70a791eab8ababe4f4544bb1d214e6c92f1570a727c24a9497d23a2bc568bb27a29c7732c1dcb712f54c23233453aa22a221cac97f14e6c95d27655c464b11514a421d453022849e862a9e2be5e4a194f3525c4aca6271a9651c3a40a155c4a9310fe4dc978bf0d23b85f8c611e2ae4f8b99262aa9793115c1dca7ac60c226e4948caae4f4978851424e99226e192ab88c9224c4af0a8aa63a427ce32c455c5f85f9c6558989a52b44dc719aa26268cc789f071a4a5647a8e919b4dce293136e554aeaae26e9e8aeafe2ee68c9795e26eb18719312525fc8c93a5d80ad5dc719311623546593b30652cb99592da555a313e54d752fe4bd4509b8ae4944e8b8a9e5fcb192f33406a2b46a8a986b26271aa23d454c6118b3a4b997f26ea382ece304c93a494589b725e2ac718ad14224c5793d3242b4d528e334b70b89251ab334348bb27c8c8611063144e8ad1d22bc5f93703f962a987729d33)))
(k 8 30 0x55d7314e28c16f55d7150c3b840a4a2ae4882e64786516e9c9821571b23d4c2a729488c89c8814a499894a4a040aaea19b25e4cb145266748b98c50c55bcb1aa22ae58c74ada1812a254d391eaaa82aa608d930e6959b3525f4718a72ea5e4a18a19335c4266bb9752e65bd511222b4749531572863a5451ea1251dc628b12a6b1a9e2324a45395f4f42a250ca29c64e4ab86ca9e9784a429e1c6b98cb34224c53ca32da3b89925216cb69711823d43491930ecb8e9514d5b362a6544cd1222b4559632aaab8b88bb29ca181c6a896d2aaab9874bc628a8a7a98815ab99553522444188f544529831da4cc5593b1554a4748f527293825ecd95f11e5dc588c136e564c91d250c7a96d0c919a2ac4c8749b2314db97b49c76866d6b4a4365711295743a56315a46537)))
(br 154
(br 74
(k 9 29 0x1191922449d88333a35d150912a2244569613a4c90a9a2a308792aa2a2bc8a5296a486497e1d25385b8a8992294aa94b27e35cc50832324c8bc91929a29caab02162232649da2bc1e423d194e44e4515572964fcaa97150c4653d1ea05793a58caa8a9a961842bc7909d3144caa298852c9b96128a1e4b893f2b2c089918a3a49c9821712728c8a79d29983889baa2204309c60911964ecc91622664e4c11ae554a8aba1453249c93b33a2645289c9ea6844e464ab229a9e8ab9155249385d982292139515432c42ba294a59a528ab88c153c292b893918a2945c4c924e54c590c10b2c082c53d0b098a4bd9b15620ca493913738d51062a324f47a89933a1049c949122d481dca9a6e315630610bb2045386596229ea19191567482ec5f93d1969b99d2961625f5971375243b8b0a2a2b2a78515613a45149394b0ea674ac94f3045c5431953b47a93935c27ac096b1bd32a26eaeaa227eab9a12e23b4c19792a63a4a594326638ca4939554d9)
(k 9 28 0xab8b10d94f54322a544275191d228c5286b0fa2b49886c99a19a53c988e9524b18244f52ec22aa184cd4f554b18a327a4fcbba760aa55c9309306c90643992182578a185894e3245697312514e3d4b993127a4e8ae90e54cb18a8a72252b086c88d2b20ae8c9a92722ec999632f254474a8a08d53c9e83a54555d8714f1d22c49e8ce1bd50c64a2a65832eab93327a2bc5d93915c3386b2ee11d2f1310ba95732cd4ae611ccb8ab1313d49ca4e115182648d90219825d8a5272244be84791530c948af1dc1826c91529224c3e88d14a2b48c8e92722c45d96e15e274609312c654c569550ee182a89791733b42b54b041a862bd3f05bb063b4f517949427e6ca7a1ea1569ea4e22a9782322c5833642c4a18ab2623a43b8c11832dd2905b9b24685b88d1562b4a70cb3b4312948e96aca98a892949c1d258a2a2fa454a9a7aa78514f5332554a18389492326c97527219a8a9311220a532d3d19249430498aa21dc1291dc529752741ecd92720fa3685b14e1b23f85399a454a196e27a0d28a95a20c3647a95624a13a589dacb9ae0cb4e42c5531022349e829cb11766c8771574bca786ca7e1b25b8569865142ac50d39192604a79710a711c528991862b4ca87f11a668a1a2a24a32c668815442a22ed574c4e3))
(br 113
(k 7 28 0xd18648ee50ca79952fe26452aae62caa8a115a19ca38448710772848c87315a2944e88490228ab6865071264a78b12dc0352ecb71da1e45288f10622c4c8ab096244568b129ca729a5b4a29812e2474a88d909211c6494f24a62caa885132204508a532a51c5699a54c0cea18d52342dc0ee324358632322c4d92925da7a1922ac5689d1422348e8670499421cc55cc91435b49c8772dc50c65143244a486ca7a0933244e82f10623c558cd464c3)
(k 9 37 0x18250cb793d126354a28f52326bc1d84313a554b711611c2845b09654c4789e86ca32a18a51da182558a19191b29385b8ed2b42748d29c5189e8ed2522ea508409b21aa5885b5271bc5197616e1b25d8b11ac334538bb1da43811cc107d2dce909e8ab2a24254318c1ac7115e038a524f493a8610c464bb2ca26419c8d2de4cc7489330c2ec43838aae4ec999512e66487680b62a9823a4a719730c7702ad270f2144b78d515ca89111421ac9989310e0d92ca9e92515a1e4888931ea3a4b893329c0812a24e527304ed1462862b4508f510e6687a8d92223186086ca4e2648897f2de35450887266388a5050c7165cb7933126234439862bc3b90651c2a230425266a220fca283998304621c6311d16c2c53d08e204488990d2364428774641329493d2b24e4f50c151c304ad24a424748a10445191125391d2ca28c4a8428951469e8448ee27aaa9490fa0ee3d54515a0d652440973049a523d5612ca4e4aa885334232948b1274215250854241cca109d3a40464b12047d082154aa9251ac2243b93a16410ca70ba1b49e8c128e21408c4487d13a498630b6284d90b10e6a196e04608f5846b1325cc428911420faa38952aa2b4a18e20608731d2425291460e624c9d1ea0e64c88514e16c4a96e1825094311e54c318ad2341125883b98221484925077364a195314255c4895e1b24a4438951222844785b14e2b4a50a715e4182b8552ac76824c3044a49d1ac428951425b95304ea525788c9565541c4ed14a2a256811e3589d146245191b23b4a99552ca588588c1222124928ed14a2146c8911429e848a862329383351908310a3344e8a12ac2c4d513d5948489eb8627a178e90aa073464528ab1624e49396d0a53a49e8a14a449471058a324f4318af14a20c508948e23644896515a498a29293b583035a7a284558ad0e220d47324d7)))))))))
(br 147
(br 134
(br 115
(br 128
(k 9 40 0x4c5510a94d4584628a52f2a98d933621cc49af11e27c5b8c71dc4185d8a91562ccb0aee35e658a9a22186cc845a521969a98f16157c2948918908b54d7b17518e32c9b07f2ea5f87b4e42b6b093a1860caa99591663642787b26ea28bd8870f622c3588315b32cc789f18e2dd571450914e57f023cc3151294b695728a2ac5b89b2f6ad86198ea785d937262c58628598c51b21666195d2225f55b15b5944e52123a1169489c97e55cb6b0615209d31426d5b2cc1bca50d619c2fc7f0f602a5585458b18c2fcd92fe27c5b8bf98e20d4718305f8d914219c418c71566ccb35cc3588910e27c1bc2989f18e2ac2397b0d666c4193617cbf82ac9118e60d470bb1cc314b705d55318e48a6e18ea785f8c62a651a7e09d2cc51865a425146c8c317f1869b8598aeaea548619561320f2a88a90ca18c65859a426386191208f28d4f2aea582b6529222a43d9570ca53c438528810f6c18ab10a2224e84e4aa945136132638ab186ad85585753c830c71cc30ca79462b631c6196e26e4485589c9666c8ab97e18a5b44597f0c356c6587915231c488ad9063f862853c4305756cc5ae66fc60db30bf3362246c95617ed193710e28ca9a7e1353142b66296609254cbf0bf5fc2f86294217eab852a9615220c438ba902658658c51422725985f1cc1b25fb161529884fc8d3529b87b0832ac28cb71865d87144e891112694a99a92ea31cbf18a6e49c9212d216617cd915355c585cf0bf29450862ab62aa5587d04366c238518b332c31d4f2fea3ad61060492cc3783f08e20c4083c9764d85d8fe1964389f0c610e519450a62dc10e6284da3a1945189f3645585993716e65c5198636a32c6191e1864486193a1462ac509ab13e26c5b94753d43)
(br 108
(k 9 34 0xb0a8e6c4bc8bb24217e3389118654d430f21dc479890ea2ecbc9652bec39112320bb18a274d89a52a65a5432324446195f2ae5e54d0c31472cc444bb56c51c4e8795ac2861591e52151d73090ae6d48275114d4c08aa8b352c12118d472d227c154bb2be5acab94b1475cc888912b6464c0b1a2aa2843189f66c53c19c2f84e90652d4723218c478775fc2f45d8cd14630ca988f106a286049d4dc2fc3ca3a4e450c2ac4e49b15b62cbb35266c2ccb70b73345ccbf0b330c56d551213b4252a18ae28628694a3a17e4845b8ab05e27c6442cd7322227c508893365b57f29a18d470aa9392ca599430559765f85728ea989092927250c768914dc10c4e55b53d3f0a30bd2cc2440c6a39525f8a10a1106618508ce0ae398488d610612ac78fe4dc3145faa612226c548c556c31a5995b1423c84893a17a51d4b09f8b3352464508a929a66c9a9472ae56c8332e4dc3b94b07754c2345b9361528e8439450ea254ab87b102272a997e5d81dd5b08f27e2dca5877136c785b8752cc2a49d554284d08408ee2ac2849b2be2dc4e88f1324f85f8b7102272a998f0a918c8c84fcbf1868e89f33551)
(k 9 30 0x419422da448810bb4c451c2cc659525ac225432c2156ae9992d2a89762b21886d08315420c8b0ea2d21392a55930e1543a95f2ba2a2b088b4a45443b86d19c544b485da5253caf86d52d210a913620cc195b1161cc3a8ab29e2dc6a8b318e23c9f0a9aa256ccc98713ebc8314a69312ec349294641120f24a4a92ec8c90a08c94d544bb27e22cb087528eb28288548638bb16630cc50a14dc8ca42214ad89f2ca4882fc62a4231c4595b0a31212fd392322dc9b89f04fd21142548791362942e9252b6214295391212444f8c717a5d89f95111e4dc389992f22043388b27252d450c54c4618cb3b42525d84a5512a4adaaa0f2314cd0418a32c24a4618b30da21440a322445454728a554509320ac8cd50cb587b35252ca998924a295513024d4a38670ea5844893a1252fc2fca529a23c4f8b729656c6182fd473b46593126a1962fd391aa335110910b292950cb69552d25d4a69451434e4484911191434a4308a898a244b298105f2cc5b9373525d9522a2bc8ac8912d26a4bc96d296a39911435851d)))
(br 97
(br 108
(k 9 29 0x1292b25cc8c89510e534266264668952ac3f91e2dc51847b3214c3593723a30615a726bcbb95311e4dc30465111464cc84fa3a14c50dbf0534044a4a7b565984746286f16e334428a314259d8318320c21a7e2eeaa8488264b30ac5186f0a621c5b86d2fc4058702b10a19c5094b0c14cc5f9960912cc9d08326e142089761dcad8518bb18a60c53ca114f63c2ec6d047956338509821464e89b8d62026591d0cb29e60c9f03f92a26427c9c84fa6a1ac558a12442724cb1a13e4e88509f1511d24cc751322f555159474b3055a8632c9b8bf3b44dc659430c661c2b9510fe2fc264608a112a1424e96621c2ac4697a17a15ca31672ed6b65c54c5944cd732cc8e8cb27eaf8c389b94f304b083043893723c2b91d072558652321fc4dcc51320a1132a884fa9e5184f8990fa68c358a318c0da2848f33428cbf0c115b4fca896e10a2fcbd0a117e658428751834e4182489323142644cc912f42accd05fd4b1dc4196126a26abb8bd34a2543f89aa024e4af9192864f84f899474b35f45545844f95119a5999b0831669c8a88b3474474bf04f9328093309f0ca1ec1c93a0ee5185f9960952cc4288d1014dc8e87b112608468832ec45)
(k 8 28 0x544bb1da3045450113e55435983106b99332be584a6942106d589988f53c20d290c10bd2b29c94d23a1a49493119a484ef13a0b597654c3595f3061d4479332021820da122aca6e1d44a4611011a42ece91292144a5831063b84e48f1d2534428ef2aa27cac8b70eaa789b93a25276942195810808d24a4404491d21948e87f10a598809322fc252808ed05fa024c8e932c2745d98f12a5f4808690c0a02354b093310a274c69750ea508808ba494a6860a8a262488ed2b2315650458b70ba57c599821a4908cd2a23149c8ed4642965ccb396113353c274bcaa25945cd312b280894aaa4fc8c8478768bf2b6464910d61c4658489324a46a8bd1429c8529d217e52c4e9332245d84e4a894b10ead96131e252a994d1161fc9296d2ce53c4e5551d21d29a844af2252b28990892524f9313bd11))
(br 91
(br 181
(k 9 25 0x5cca101ccb28ee22d731468085b0c14842b8609aa2026685197e266284a928e46455494a3a1466b8c14cc4c9691164fc6394f0ea2fcaa8d72b23b4a38609831424c46394715229c55cbf26680880a522666686aa424281d8b3a6e31810a22c54a021768c85da525456550c14e53c518ee2fc318d72867489c9312a24845d832a86214d494f1393b4a3851873116584988ed0ce5f876ae63146b97a23a5cc8081948513a2f565165354284a91294646296628a0a3151304812f251c304630fa08128cbd0bb5cc389014742fca915960c13910caa9010a88c110d1d50c3e94715220228c5f0de5ec3987f23426cd707315c15b1cc9aae615c9b92929a29c9f94b06b95b5cc9faca18c770bf2e63d831b2617e1011dc475672724d852d675442b8a889b1ec4dc5f98f202274a74cc58426426ca590a51ca78ab30635c539821d462ca30408795949d04294ec48a6ab623a464368a3099304c506d0d715c7f02b91d35c7d0573349c88e8c12721fc3e97a17e548a12ccd9)
(k 9 30 0x56cc18751124fc459a33165eca781f06c92926a4fc4e54f60c9b9661aa2545193652c0ccdf8598a59b253c27d3510a27ea2b06354ab85335c35cbfb962725f955046a9e13e5985d9aa1aa5386c89fa624456506aae65185e8d90d52cc365bf04559451b0e0a729e72c638d50ccc581f57c27c6a96552c1b23285945eab66fcc194f0ab62cb31aa224299ae2662b2b297ea382daa38bd594808af93e35c6304dabe11a5f83b0a71ac2f8533165fc9b8c71165ec5d9011ae3d831a6ca86266b99572961566b86c9670632fc5e96128e35cbd98b2e6af89494726e5e4b48a32e65ecb08b3a9656480aca2e60d751d4b69c364b389f1165ec6b8bb0b63da3a09b2664d89c9462f41794710ead95709f31cbf91d1121b22f4448851aa6b853396af98b34661c47428d4752c13699b1e09f4cc6309b2ac2d8bf2ce5ed9b0ee27223217e4841b49c9826c860a022ca668c50d915c6a89f05b17e5e82294217eb9a8613527caa8bb0ae3b87b0c10ab0a717e4d9b211d59c7708e94d13a6c9654dc2326090a2a255cd4a020bb364a181cc9b55c1e4bd28eb984749b9363884284d8bf304668a512a604baa421b22989b9672be5cc5390128e50a6608086662c6a8538b609d234bf4cc59c7b13368c5d85332663c639291165ecac95527e51c31a2217626c2422ed6731631c4f99b2fe2f4ab95b0a65cd33222554a398352c35e1dc6f0652acaf9a915515619a8093f5cc8e856c7752c306b995b4cc12c318ab4dc474b28a111a29827cb294d2be4fca194760c9b9361d43a48098e0ee6a8474d94644742026caca4fcaa93912a22c3f8cd14a07a5484b17a5f860cd911d6ccc52cd77))
(br 175
(k 7 27 0x17982284ab961104c187b0de19cb388b0b352c0826c93f262594468e614e52ced16118c518594a74cc56c6b0a794e328ab8a70f65cc999120ca6597a0893045987f35429e5e8cb1aa5cc8095713a364208a5146548768ab94e3a406c89139364e587b2ce18c0aa7695235c529361420ed194bd1aa3a4c70a91226682cd1114655c6c8cb4649f2d623a5f8c5)
(br 85
(br 181
(k 9 29 0x304b39350508cb912a1b1e112998539da2a2b297a0cac082252955c5183188d1422a4d50bb1524e5310a11da29c9b083274304911311424749906d1122442c8330a12ce42a021761393bc4095b13a4c49b88b1366047688ea664d4a998228c6aae60a726ccd0b99830c129c2147326c5cd4f0c61427785397a6387792946410e0c642935102334c1146478d70b2860a8628ca691911925299860901604286b2a8e13330573214202428b62e62ec8c8991ae555572a24849c97e080a52194a794d28ab29332b25449c92114e1822746a841284194a923215cb310119a54c2645949d1532525444a5694044cc892326084a4c110e54c810a9a525088088c93a1b58d1832e66f4ac91919c31c59cada0219abf95911213aa697d2324284e8bf16646444845aa63a8768890ed404910890c73b4de95b1de28cc18b34e428e56ced1534a499a420638c79062cca898233501146c48a89290c14e4768a72ae28d550cd35c224224a717e5e854cb288d51c9a9310bf4e42b91926656cbb0c10b326653919355110286b998315118c8332654c18c731434cc519872f49b8b311e3344d823d3f30e5084fc2f97aa785988711226c538671ae254b2a3226454c3493a1662441f88f1122342188093221c1664c90655c1fcbd08d5443987b03b59c518a3aa609d19c9086d04e9985dd3f306538bb05511210c3f89d2ae65c438610d21ec489525f9362042586327224439859906234ab8c1b1e1ec4495307e1bc43820c7f102245670632ec0cc2445f15c2fc591431022cca70331732862f9372b659c5d9534fc4744d8633362244687b0b35dc50d8f2b655c1f8a703f54c2cc6f4cc27e4686329e54c4d8712aa4e48085911211a8e8990fe27448aa20ae2443d91d0b2204d388910a1bc4fc871325448f08d08a1eca104114e2ccbd304d9)
(k 9 28 0x3e97a18e334539421066089922214e59888a022e62983e8f613e518484bd4741de2ec890fa2546389d0763344c9010a628c5f8d71362cc6305482a2444c9731466a81665483a8d280880912166539571463545f8bd176b28b28ada22a682cc584a6925304448bd09f1215ece39b731e73cb095720d430a1aa26686093956c9f94f1465ccd9030490b0a6a4cb8d729e544809ab60c3057317e18c8897b66c2a252cbc94d24a4843d9392ba194448219ad53cd92625d42ccb9a220b31356508355c544594bf13c1a45442449d2723054f2ae182554bf31c0f66394a0a1304d50bf2ec3b46c8a7067166608c70a92fc5d97a1365942fc494c11b2888c78b32f45d888a0231a660bb17a565110da1a48e9290bf10c2025441762a93f10e1fc488a88865f8712a46249514e35c158598a18d7166515511465e85d88a6c84fccd15227c809310d24c84cca69b217c929451ae2cc4f8710f64c4548cd27413a8091d1ae4949888099a2a43657d1222222a85f8951229089297a4289c829c4897e2f4545112666c9810b697e949610a7132399310d9215570871363bc4c88f1122f4a11011da2eca28668bd5442f4a10bd2a5750bd2426a827c9b09490a4f93617c48859501252369122ca9b9810ae26653c4485f09618c9b8fe1811b4610889da2c899aae2024e8214532ec444810a92025f851ca126a1a45b494a2226cef14713909b4042595b44427ca10732ec56ca18b25845f8368911422984ca6a2f22648129c4fa9e08c2583309e164b08bf17621cad9732861bc3f84f8bb1324a41b5b109f114a6945286164731672044cd470bf18c4e4949514dcd9044a7260429d9b0892849995526e5cc488712f44446c95515260413e6ca7213356c1bd43404244bf1815cc5e96603f8a751cd90de2f51d3040a7404319811022cc3498229429ccd0a7a024dca1a522ceab87513e4744742b95228e6a88e97a2026b916a9919))
(k 9 29 0xbf1de17a5ec7790652c4d87b029ca32f5530bd3546294d08366c6685e8ed32c22c5f98214a4440f2a999620c608a614a444808ed152594518d918c638cb94f50c548a19de62c4e9011da284889652e6c382db862865389b1aa35c07d29cbd2ae3bc2f4d70c6c186086622263c999732ae5943a8d7146274658999124046c8ed52c04352c31a662ec2f4cb1ec30465b362ce29c16c60a8611c518b314a52c13a748a912a4742a8d92ea2645088b1826586091228e778609ae53c1252ccbb0c10650ee4e4b304135d8b039966a78599572864c83b8c13b44586ca3a0e61fc458a923a0caa194e0c644866cc397628c3c91d0fe264ef077a2210a659471ae2425385395252c2ec449d2166a79655d4bd0ef2524446c86f1122aab389d2720e6ad9ab29e5d53354c18244945242182a79312c2594888429ae5cc3b4d907f294459010da1123b4529571b25ccad95228c0c6609661424d89d0bd32c2f54320c8c85099a0194a72e65e90635c3a89d1223a48086f176354198a531c9f))))))
(br 144
(br 96
(br 153
(k 9 28 0xc59b251c9f11a2842f859ace63c1ec2cd012a4365251762027384489f1641252cd47136538a194f0fe1bc549252fc494c58a08e73d48f1474442b4495472045acac8a39ce535310539669d89282a4e72d2a785fa765b42cd110bf14e2c453cab102b389288132c32ca7a6213e56839892ace56cab29659837b162d69898f34665ca79471a31ec4a8479ce272888771da32c409eaa982b4b11922a46c8ed1120892aca70d61dc6597a0e74046497f1ea2729d931464224b70409672ac29e4d96e244538ad0b725439ca10a72f42845ac6c9ce3142b8631761b25e86c9620c654c558de152409660ed14e549ea0b12cccb08f16653caf91d2821fc558ad1964645e8ed1122c4648b730d3713913939cc79833265dc53cb6a8613ead97f14e0ca9d96b102186284d917a445291de2be2be9894324a574cc95309f29c3a9552825ac8e9392761ea978c316e56427c8c8bb39c1c4bd2222a25088e98a324949aa1860b3314418c339c2144094723a5049287b1565b89f1362fc5384d829cab244478952a2354548538e726e3f8813d439d191254ec495111961425e8549370ad32c478bf16e314ed10132440462a523bcc7)
(br 161
(k 9 33 0xac902125564364baaa61b29b97d1021792d29d97529670cd69b51966645eafe2fac588317915d5b1371765b8bf8f51b25886ca9a26ea082dcf54bc494e71532766b8ad98a3125a42ad5529a1e45acd90bf2dc20cad1452043bd4116b29c5ccc91414dc26e7393f0f265c3a95b0fe23ccc9892d63245b8a729e505591892e64dc9788374c2ad6118a35ca9aa20d71665d94118a284979532aa324539391866a86ca3a1ce2a42fe9b9391429d8bd10627c6b89b19665ca7a522b20a908f224f52ee1e4488a72fa1a46c88311a32c564e7162156618b72d66453928a52c3d55109caf29889292f3245649d9774dc615293b43b41b25987690617c3d553192564574aaa4a534ab1412fc2ad990d92842cd3b089316364a99ce09f5a4244790b14e4a695919220c44ac217a5b86b13135c2aa9294e05f08e2dc5884314e21c298a911a284139560a639c59aa65d84f88732c2f22a4ac9552ac6494110a2843165e45494115a20c40959332234539562846492f2ecef0ac97a2ea7a8e70da62c9c9aa1b28e87398a4a54708e8f53322443f96b13653c2f9370e62d6459560cc10e27cb5aa66848e91e7a87f32e2548c9590ed214468c926e37855ae62dc11c5b94e11e0e4469372d612c5b9b20e63646b050a766b94b0f51564c4b49552b615c5093b0d61cd2f04fa5e658979060d927c56895142474418cb30c08e5fc9f1522c49da8e1522ad2916b0c193e4fcb096b25e5dc8304f906a38bb1291ac51cb1122254284c326e2dce7097962474428a71b220cac8b70a12d64ec5893f1ce1741fcb72b21eab396d14e1366c95615639cc308507339c5453b15a9b87a8559ce27c8f0a732c39c65945152285292cd01)
(br 97
(k 7 21 0x7729e6c8cb1124a88c90e4943248b08b142768b714f27c558afb06196418d518e26a464aa850aa24c4ef0830bb23d2912526e12a244b12625985988f0a11cc224588ad15659d3b1b208f27d4f0fe1421dc9518e2321accb87f39c2cc3595b1b24ed371768086386ca6e4a51d)
(br 89
(k 8 30 0x27c1e4ab1ea2544691119654427c738f5204b118e504a695d28a0e72c53951c8e95524a29eac86a8ad96239c39c632d63bcbb0b12a456c1e4f54bc51d3b0f517a2849d87318e2acb70bf9769b8928790b14bc508d890a081494b714f5ac27d3b11d2729b84f9ce1564189b92a2f4d91a90d94e5190509ce1566c8bd0cd2dc4d91119635c4192f28e27d290f504b27229c319670b25549f86f1525648c8712ac1fc5d12a2145b8aa8b72d64eca111a1dc35d290539569b8478b128e2dc4dca915627ce71290f52c45549f929136214ab32e2ec73a5e13639c284b73642a44f9968084045ba723547792523256451c4d29612ace92925e56c538d919626cc5)
(k 9 28 0x1562aa29c5915b23c474d915b2846294d08732c1fc772761252a45588115a29cbb13712a1ec2b87f1792aa404404a129c354c5058a76474aa99b0ae31c5093715a358af93b27c202a29961aa1bc8f13b17e739624dc559251162042f8bd1da15c6287708732c1ec5e8d51da22c7a8ab0ee5089f09f0d9554365011da32ca694e475531cc5cc31d012fe11d830ab25e27c2044f88f18a14e43ab665cbf96715f2dc1cd370478e651c7b346102b5880880aa64bcb58951621ed830c54649b13710e26ec5a9606caa6494638bd1aa5448c937176399ae31e13e116af8b70f55ac57d8f18a4bc658e665c3654718328e738ad98332e355a30730f62f46a87f31e3149789f16e684cb98349439d1915f544a5a9e1ceadab6c58a718e2046a8c92a21fc2fd5f36e3145e8d754c22cb71010ed3d49a99b0d61dcc78b71ce2bea893e53439c4da5e25e26c538c90a6658bc84f8f554c35cbd31e314404e715b2a6404648bf0ee314738a9544a692f1965fc3329616232c5d8e751c21d974c455459d0111a474a68d917a2022d6a78651ae204a694b19613e98a8e13e1da52c6288d31c47abe11a8c85584397e4fc508d923273855855865a963249c99b5cc8894d0f61cca088f49460da30ab4bc8303544793e32c6387f17651c1623d52f2fc0e6a789f39c22c6f10113651cab0a91569baa614731e27c4795f306a99c72221fc5594f2fe59d4b16e1969d86b18c2a62ac5d8811527389b89f4ec32d2f1531961ac538b731220454b262766b85597a156b58d92225fd290a0a4a4649894f26e234ad89ba76354629a30a621c978631624a4ef)))))
(br 159
(br 128
(k 8 25 0x153325531524644797656ca395622c0bb14221aa62c49f0c92b4af8770479569d8558de1022a4334d92cc36455435d532aca79a30ee5f89d8a1a3a2c4509752dc16e5082b4a127c4396117e2cc730cd13523a6ca6e11a474af94711d36450d533141929d88518a3345fa52040966ad86ba86102cb8a1b1e102358ad931272554a115b51c54c731532444ec5bb0620c94a5e252294c18d9286252514af96e13e5d88ea6e10e7685d90617e2c47311e7a8aa8bb13b2c4245512866fcc18409422865b8b49590b094a2dc2bb1a4e45888b15251cc198a3069494f39c39c2ad8317f15623cc197621c53d5b0bf11e65c3a967306bb86b0e715c8e87aa5e1ae4f85488f3b420439cb32dc4bcc912f0b339d4b09f29cc7)
(k 9 28 0x32e2a6928832fe2624e46c8a9a4a57c64ae6222324559c737665c5b8b10c620cbf97e24a77859a7631a5d8a7153142df8734c46482eca1494284a98ea68c3253b0bd2764bc5898a28e419591863bc54c346508afae629c558b11665d9350b72a47aa6e2a64bd430bb2763bcb48f51522f4850929764e5110b753c19216658a7620ca1a322b22ac9284f8a9a4ac589798a20c6199113b2d68c89ba722faaa9b2ad81863653b25e444af86ca6a53c4655918d51c54cc556c638e760c4943642dd370d21426198329e2768c85193e20c36543062a4a9786ca8e28a7a8a99614455b14326e7789b8f514e504a79432c48902b4a7a6222435c35cd53d4625371420f2cc888992589cd10617a152509430a93d43d4bf1ae30c50c7a9de312af839ca94dc1422f4a91ea694610e705b56954c9b9453d4888a12c426c778bd324bb0e7222ac817673873abe5895931e35ca587714e30d1909295b30659c5e87929e5158b0bb5ac584f50f557ca986b8c326a564bf94f16e9b9b20c6aea59a76162081494d90a724ac78c19ae1b235d471de1ce8c8b991e1ae9d8b998e6287aa3aa885b8a71624742842ecb711233a5e94f2a2192ad85e9862dacb8a0b3617e2ddab1cd3d4af8a98bba9673a6e1764392f14f27c53c8318313e6b85d8f53bc9d84fa2251d290ab1251065044492f2be514d717e29c478559521427a85f89f39c5a4bea7624a888a99b22864e5291732768c8618ad9922c417a558c33645b5972a257c7a8e74dc2a4989371ea29c888c331ced))
(br 168
(br 60
(br 138
(k 5 12 0x2be40473823cb15842dd370b14ec324891755644ed1925235477911)
(br 186
(k 8 20 0x196284a751c9f0cb4d4a693326ea992f53c61845a6e474c48bd07b494bf9ce2a62c280b1e13728464a621763b445a76137284ef2322620b74dc5b0ad2847398b312166a989b99226e5e91d29a5882f53716e2b4978871922a6928ef23227ca906345d98f2e6a194754c9984f94e2769b84097d3b41442ea021968c9ea2e6584aaa22065a5e27c5b8bd4cc5cc585371614955315b60c284738ed17ab589894e3bc8c93e5f4d78b32d25acb98e729e6249888726e244f5147444648ada766385e94319618c488890f610e0a761c62a8651c9d9a90f60e692aa617a5b89d8589ce9b85eb1210263cb59a11528c87389f3124644184d0e62cc538ad17a2dc6498e444650b31472ecaa94f0f66243a95905d4dc508c51923bcd5)
(k 9 29 0x4d5372863bc4f80f58526a7a96d195312a98bcafa2521285ad29554a3817a7a9531b22cc5d8c34a4649254445686287a9626a87a8b115a5fcaa9471429882a5472aa324c70bfa6e4bc98898a6a1225d94d2221b292851d53284be89b84a30c0aa494a131c2f44496d3244ec639de1762625884c4c930c7391e14753c77a520b151c6c52904a5b46492550c3244dcb1355a50b12c23d44689112a564638a9464286584f54740bb1965b4449992d2d287118e528ed186244478dc98a284548490ba1b2649532b2808628979ea35d7d54cb111e30c0d161204448b492217673840a8e2beac8be8ba1eab687a9b2614d894d0294812846c8f53424dcb48891226252502526e494b68d9324196588a11b231c5d9374a43d4ef0618711da324c2a6e56cac8411615b4324890ba27cd894d3429d84f8bc8d949464a2203b4978e72ed2562ca795526e312445290f5252af838b423bc4a4830d924a6287a169554be9291de534928710b1284649aa1793d51d05e96d4a4638a10c5494314d919218e5b88f1861929b85854739c39c6ca9a3545ccef1371de9d8494c744430d1d1542044f8ad1223146185d9aa2dcaca3214a3247a8a92b26e45085d0cb1423d4ad4058d)))
(br 42
(k 9 27 0xb311a2be458c310628e35cc709226e628a50a5164408889126242227a8c31aa2949f4a43bd1d12a17e80858af24942849126224a624b395b17e4c45b8ab19653488863901334be93b1de4a4a293723a3555904f8f52c5190ef09f09b2ac6188329a508948ee4940e630c8b26627c9489532c4ecb7222648588b718a276649530c60f66584f91214339c5b8610721ac53a022be32c448a70c72847ab1214e598539061ea9485ba4a28e11a29501276534588b70ba32427d253b429c948b1192aa8d48d5312534449d5474a90a918a54c6a894a861fc7696133218abc9591664dc6b89b9921428a9112f4404598518c927c102b096e102658a70c92fc29c5b9013163345998a1929485b9ea13e5544a89babe3248e9472c43247a9372a41ae40937464404528a913e312ad93b2a61ce9ba8a16250c618c50ea2345095928e2948e95308f3354d04f9462a4aa9372a62cc2a54714e1063f91d2ac0b350c7f13e1023189510630c9d93319c324bd0a5444d9)
(br 51
(k 8 23 0x8b186b99373bc324bf97a2ce5582c4c19de4bd5b17327c5158f1aa554a789b8d50c92f5251255a426e77a5224a738618bb444284459111aa5e4768a72e62ac489ea0b1222494cd2cc51c9d91145419a64a6216e2ac5398322a4cc6284dc538cd18a48a761fc6a8bb1ce1dd190568ed464d897918a5647398908928439d750a12ec5d4ab0a1196334c94042524f9610508fe1248c87129a5983f90112ac78bd222494c583fa6e4ec99820c2c4b3584aa8a690150cc48599ea1745e855a6e4946189b98f4cc949112ecd9)
(br 33
(k 9 29 0xc48a18ad943284c911d4a4aa94f24a2f49882c5293d422d7907a9628c838880a9e494568d52762022e85b9422c429c5b93e173284c91122324bcc51470a7156a18bf0ee18c9d97a548b993b18e2a45994332c2a416cb115326e50cb08ab3d435d191b16848a883101474405590bcac2565470af883284c91613141627a9371922a52908ca76a6862a4a668a289b9190ba5549883f9ea202388d50713140548917a11e5894d2a40b2dcab21626689b8714a430ca18731062c49487516650880a2a7383d54f2b222511316534618b33628c95923a20c3a94f1121026287114a4a45084ed614dc404cd059a6e16638b1229a20c1c5012a4316808c5ac21fc0e2808b31526294723a535530398a1124548cd0fa1c44084a9121021a89f0bb294659ea14232450c9f29e314408cd0bb28a314648cb2a4b69190e75345d17a2e62acb095914359c5b8978fe5fc598ac9ce684618a19069287a8a195f15caa8af8e74dc2829293754c31692992316a38a39063148e8a98c58c9584ac91d26a4ec9b8c54041ea408a917a948668c51521dc2e8712828c8a2a9a5182944395b25ec585911e1c4ac9670fe32441a226c86385f88098e2f4628cb28229c588c90ab27c7795257ca68534a954c2a45595a6642ac54a6e152948548c535413e548a117a5b8c31011cc54c6aa7644533)
(k 9 35 0x55441a4a5fcc594125e51c9d96b286ae97d156094a28929ea2445854d1aa2b430c9baea26e778b0b3226e9491d0a3ac25346a8ad37a5d4778892c451461094a6e8a8588f524a2cc4a8c50e231c248d51024a4dead217a4442c9bd1963649d892b22534444a6ada2b48e94522a6486481e9b21048e8830c23148a8365614a4638a70b66689d8a12b614a6284d0c55543146199a26e94850ad617aa7877a2a27628e53cef2c44a4a09591ae27c5b95f19a4eca9a2213e4eccb1ce0915d46a961106624928751473b4245111ae7a85f8cb19a3146187722a39cac8c94748b1610c316e2ed4526e28622cb09750ee31c6a85898a2cc3258d4ec65d2f14519a1845992f10622cf517f39c54a320a1962a39531ae0c45d8548310a92f4c94c42b47a8bb2b20e42c8491ce3146c8a10a12b2184710cd2f23143b8cb14a164cc96923230c31c66ab22ea6493b22c324668569121928c9151b9244325d10c5124388395843d4658a19424ed894044dc7a8e72763343d48c93b1ce32cc73aa6f4ae84dc91494bc9b11b26643366c93723a51d530d95344944889217631c66a222e66a9290cd119354419292222f43894d18e234128a118533)))))
(br 69
(br 186
(k 8 26 0x28e1625594228e6587b11530c5b8c956c509392f21eccb86935611e5e4ab4dc1665092218e1625e8cb29c1374548e94d2825146398f30c7723208a9862ac5389f56c6b8ad23a51d3b0c560c28c17ea1a7630c8c9de0a5156a38b723230d250489627a8aa8a72142c42c46a9ea2b45088324a276629520b13144dd151d421c21cbf0bd14a2acc31ae2dc2825093e276504f51392c4a68648f54640c94dcab10e4658b0bf1922c44d8c5196a387a89baf2a28c73b42c43f8cb28a27c8e96123254c9b84f9da738b584089f0bf2ad530a723c9b8a39ce2a6af9830ab15a294b30488b9a6e50ca28ab0eaad8658ae1ac3f98635c26e618cb9ce6283145889f32c9b8659862ad6109f11d2ac14a3c9ce15a619191926387a9472dd010449424543bcb11863b511)
(br 195
(k 8 23 0x792f24a4bd1b4668ad22a2fc5b9690e7564619a11920c91b4b09794dc142649621da51cd098b2f21da589694c42049b8449471475e4b496226e6b87aa52192928ae0b71ce505154641aa4f8530e718c518b309f4a4a90a108732c4dd3b09b28e769832f245430cef1ce2c28c88c8ea4a46b98a0cb56ca98989da68ce398f3064a48893b57c3d44a4a91962448a8ef1ce5351d0b10a993e6586c456a869d84f94217e9b8a995d2aa22a2fca796d564c30c92760ad2e636ab2c482153b2dc1c4c50c54d40465094336255453a521865646b86f16e604949692da2acc49372e63d51d14739c4d432c21ccd51ca291911227c5b8a399223a6193758454c2fcc357d01)
(k 9 29 0x13717351cad9152c4ac858a861ae1629b98a16156c6688528a03e8a9920832ac6594e26e26e7692218ab485e4ed05e94e0a631c4198a2cd4749428453b062d630cef0e71621cec0a520e74a48e93924a7a864a3228a31656c56c6585098e1945b8ab5cd39065ab262cb69796742b481079214515930cb4a432cc90cb2b20da0ee6194221464b024642a6314b693716e51d7350c5ac54c813d42a69c98162457cc194714a624d79590ee254488249122149b8b71561123163c9ce465610e711d5cd69404be8f526e5846d26a5e4548831892b24d47a9da15caf99b2aa22a628ad9de464a08404ab1dea38b598e147324d50cb16b4dca088098694862a4a232a682c51d22a244ad87695a494628b5a8e1529886295f3425e4b598d22a4ec8e9292c2ac89d9ae0bf54cb98cb13e648ae8b3a4ac186a95b30c3d44a53b3bc2c464b12196a68588c94641627a8a526a554628c92c213e658b71435cc73a02bd99318f2d61534ed5f0ae62cd08c50adac232c5087f30cc1827d535cc404830e766c4ed1d1195047689d8a10c64d46a9411523d547058a2a98864aaa152a684dcc5495810768b74dc2e6769ce4ec2a5250a714232c449290a72a54712520c56c7688930c5cc51d3b3bc51d83054a5226e769ea0f556d190cb0cc9964ecc317e5cc7a9470ca29e7394316e1ce9b86857d10619a508f516e55a029cb5611518654dab1293d4b395f2763b511)))
(br 60
(br 195
(k 7 23 0x408b309530c4489110a12a5086193e13e53832c9f1222ccad1ae4442944f84095a648809522c2284bd0c517a2844f8a30f65b82f4cb147314598538e639c56cb7494196928d714e4749aa760cb162b09692aa1cc9d9ea1864bd190f53bc4eca185b95b2d658477aee66c6b94f19654c2c4648b30914044053b1da3bcc34dc2cc518851b24044047398a324618ef09f4452913722a2a4588519ea464d5)
(br 186
(k 8 25 0x998ed09c8c354c4e4ed26a186628a90a9ae69d8b70ed39c41a4a0ed1922ccb0aa6314bf95516ea784cd552c48a8a98b08ad26656caa9962c24f8ed0e730c328408e714e5f5351ae324204a916e8083150146435ead9de2b69883b4cc9ce53c146738cb4e43d8d71922b69896122a1929a86ba0217aaa8588a110a4ec7687b16e1fc5d88919223cc316b0bb4ecef4dc202628ad16e2f45d8ed2222f2928b0992202af85095213e418ef336a394d0b317a464d09891025643b89b952534314ef0c31d44dd150f5444649aa0dea396129a204e70e727c6b8ef0a132c1de548f61421427398a1010ea4f95a23c53c8d0a13542dcbd0cb21c2943994e29a17a7390629a2ccc319b26e9d8619372843192f1de59c9293b2943d8c51062f44089b11a624b48d515a21c910c69428888093b1223151913b324c7)
(k 9 27 0x1791cea9881296474b6831ca1196ac9892d219664865a9a3bc8c8f50e749432c5e8e72ceb08a98b6a5e13e479b213e0bd284c751c4e47aa521b2888584b727c738b096e52892b1214abc84091a26e6186511e254404c91121427785d9ea464404ad06c93e4644a8ad1ae538a690126e76830cbc94239d31063aaa3d5290810cb325690d90b71ce9b9471062349891d15a444bd21416e588c51926a8204d92fa5b42e85290113328618a92942ac8ed0c5224c48809221b26489b8c914339d290c92f4778f5232085405310b0892588c4a6a18a6a8a5a2224a2dc588c71aa46477a9a1863147688914e35c28ccb12a3bc5e8f51924453905b9372a66c8c31de2c44186593e17f57d731ea44456cbd09b902738af94d3b457d7d09f17a2042f4f51de4452916d1ce314a69392524d4de8ca19639c8894d2e649498a8e1de6aaf62a86184cc8132c11e6194336450cb70812f4202b0a8e1942c45e90e15f5852f1ea1625b4e7137186364738810e74046496d4a46a850a22368649690a991d4dd610c94d43245d1356244dc64969202be84c543564325471554a46a8ef23244515)))
(br 15
(k 8 21 0x17a444ed2023146a86298e0a1244750bd18a32c6a8ef22a4dc5b8ae28631ca716214e56c4f93b0914546597917a598730950b3454224948d91de668bd02f0911acb10b114a2dc9498a13e7694712918c35c9b8ef15c1564894e1da4648319c0c71963146a89f26c6ba8e60c478a715b2cc245151924dc39aa6598ab14e2fc284c71ea5a45e85e9620d2409790619628c8339922723253b1960ce8887791214a2c45e89f1963244d88915a1cc3687a2dd330bf18e2ac5b8c917a4443a85396218e598c3266218bb)
(k 9 28 0x5f8c714250c478b3404404b718635414e548a12662ac6a9621526285592228e778488b74dc314a3a76133294649a1156928548a516227ced0b11471a49b8c91da4ecbd0588ed0c9314b0a7665c6b90110a8c82f4244b123a5493716e554a09610bd4e42a4ab0e61964285890126e23c928b31562dc6b89115c6a84d0fe1562c4a11127a87689f1061dc464b316e5844295918e1626585f85995223c4f8c318e18e508b740450d830b12f46a85489da7251c6a88c9024943a8b71421cc3f889314e7053a4a6246a8bd2723d5110ab15526e5088f11a5e4808b11ce282449192763bc5e51145409e324b49020fe4486323226c1fc3196209b214528e717a2c450ccb27c214998ee102418648d526e2c45f9861562fc9b9190c9204738d513629c2f4c50811dc9103e8812c4c19790bd1fc659152762728c9250508da5d9661425a4f514d1472669d87f25e3d48a9de15653cb08c94441666587726e63c559773064cc4896b0b310212255942162978b98cb26630c508c523273a021624ec0509ea66966948e713b18c6a8c517a30235d37196286b9853c50c9f1ce808d517aac85f85392227c6b8d518a3981cea1a024a42989126e448142348610d62c4cc979404b485918a3b46a8850b34a4c313710117a1ec318c31a4628cd4c43b444a4a6689b1ea4dc8e8d70d61ec4388911a2c42046b96e10a658bf0ee0fe4a8730850e65e84287f19639c3b98f0e6298599866c82766c99a5a44492517a354948d760c162948ed1b28885b84f99a19a738851373646b8ed1aa8c8399470c660c4ec8f1ae0e6658318a61dc3d847986648334a113629c7a8a393e4bcef61c67)))))))
(br 119
(br 136
(k 8 21 0x1821e47495307909f0a994e55a9e2ba928489062b2cc84e9d215327c41a7228d470631462749293b0e6448c92322722a64d4c930c2c225e5e8c117e558810daa98cd95530c3248f2fa0ab544c70ae93abd93b494b595b09f9862a29d96524a2b6a68852828c82ad194e4bb13f0c92a62a23054b0f25ac28d810c15a4bf93f18735d592f25f4d18c72ae5a4ae8a32a222c41a7213f574b490aa7827459a7e5d8870b33d454d3b4a456c4a44f8b4a5e13e3529485d85da52558318f613218c7f07317e5385354c4e4adaea0e6439820bb304c309128d311551762aa2c4508bb1aa1e428cbd14f27d472a211241854d4f30c51c871555cc2d6a788b50515)
(k 9 29 0xb095105589f51c409310ab13e2843a4811661424d8a315a234529761560f61433049d9565d8a51024bc6a8a3224266748bf2ca2a24c52f2752519a5142ac6aa7222c4d8ad0ee2762f4c9106928b31465145285e9d25ac2f44ea5e5489294321c276929332d64bca28ab15124a9ca7a0e911d54cbb12f13e99899a762a2c18a88fe53c2ed311325146698626227a30c989570bd544e91aa264508c119a6295b0c91529484c5251025aca68ab252594618a1161514304998d52a6224a295d51cad90a28e1825e9310a1973302608c726e30cb293d2625d86198a2948e8a8a522a6544b2a761d29995d28a3354117526e51454d512662449f8b49512f42f4ab88b14a324a09514f4b102f4b10a797a6644589d27d2917e5644197310a4dc0bb2844c8b11574a4979d263c2e93517a504284ad13a474c327a17a1e4398b31064cc6188b13a2ca3484094256442a6225255a2a28e4c4639432761392765a4c1a8e1e49988f26e5f46388d31e5d92f13a5acad8a51322a24e46a8a5132504b09374a4a28cd3d4324c78a31aa1169483da6609889130cb08cd1314a4c91462cc324d50bb5cc2e8812140c32744c88955c6916209d5ccad8cd30a28a588c71ae2fcbd93f116152598a289d25261a760c34ec870b58a287d15a2448e9861749d881214348b313228c28c5993f2a42a4b1272544ab12f1563046a8c713915a998b98b32ec2e9ea15627c5d8772b221c398831465384e88545519))
(br 154
(br 136
(k 9 32 0xc90bb3042b65e84fcab51c20c9d182544585a13642f4a3864b529988b16729e63a4a2aa589151530ba992336162a39671aeb49414542acbd2960cb9732ed6930231cc11475553100c118c66aa6988c751c6ad7d2ce554998a3aba5446c9321ae324a89d2066ac26646b97d27e52d310aba2a30569176234528668b6859ad252c3593b51cd198318632499962544305550b13a4ae8d94a42653904d8bf196196598289224e82fc658a72e64eb7a2342749d94a2b69f864aea2f28a8ad91519629c6b8911665882449f30416e3057919217e488b092a4c84c8478af93e6491616630c5d8ab1964e99136e6f4b686d22a5d4bd88b0fa37e4c8b10cb51cc495727ead8b09921566bb3213e4ece90cb05d94a6c8911d24093903c8c309b3642944e97e0f28a88b56c5396106091e4543e877146294554bf53c23ce915d2da4cc3684aa2a304c90d9204274274a516222c4d94b17e39c27c810e653ccb0c129e29c518e905893e658771b2294294c917e14a409572640c127c730bb2ac528811166baa62aa2cc2aa59855272608814a4173304ba94b16e4c85b5532d62fcc92829884e93915353c2acb987912a608b998611e999151d217e2942a8610da21c3c8c31766485999614a6b8b731d01)
(k 9 22 0x748adab64bca396114e4a456c9f11e658910cb10630c519762e66b8c70bd1562dc619669880ad66c951ae4a45b8bd13e6493d306584770792527383c9b21d25d53b131132a0826e3c9b20f25985393a2b4458b595713d2b254c4fb029d8b10b30c318aac8b139c12aab8a71ae1329b8c5157585510e71592cd750618b33861e4c393e23c3185988e1924184ead64ec3d8bf1ce1863999618615a738c531d0105e99617a628f51ce334c0873a724ec2049c9d209d2ec568a5186638d70c1276274a70a927639c6091e15b2ec5e8b32ac4ec1b44d86099629ca78d754c418a390252c54c9d30276898a6e017660ab2ba94713a35c5294f19a314aa93154d411414f42cc5d9b711e1e44e8c119927c545550c551c5456910609156ca89812f29c8a99d218a684419372aaa08a889d1566dc4f8833022dca91815f4d94946645394f0ad9824ed532da2a6aa8ab90212531ce912a2765486397a0c13a56709f3d459c2f47a9573025544eaa6264ab175272be8ad8b3aa217a5f89c9ea32cb996d28e53caa8e912a6c8b10a94f4665452824a533))
(br 159
(br 136
(k 9 38 0x1368092525262cbd98710a6b8bb37621cb592f56c5f89d1066bcbf86b32e51c13a4f8891b22f4a095929a4a4589315842ad4b1254ec18e27c7489d1625dd7320265cbf83055335ca38d9296aa835d5b2d6a785f84198e3785f9ce15653c6b86f0f24a47495f25e21c530bf13a5b813629c9f15b21d532ee5eca596b2fe53c738b732e20da3035cc917a3049f17661c478951aa2043985f0ee14cd794b2be1bc458bf18e2749d8e710e31851cb117a262648851d23644d8bf13a4945d946276b382acd727257c359672d626c4a8e90834044793b1cec18ad8a346413e9298618235c5fc554c58da29c204bb1066c9311423545882285f0ab35ca894d2aa65c594989971ae544a69551e4588bf30610a6aa8e176ac8a99321629c8a88b597d1769c89d46425e5d98e28e27c6193927660ca9a520f218e274305190c635cbb1022f4668b71314a4978993d42ac2c42ece7584608b997f4e456c4f8e7102274748a7176948a398e2725d454d734c418c9c95113e584a5aaa1563353b1291654c4a88d912946454d5528258463a5e13eb38749413324e456d2918e5b85f8cd362214638d9282254a5404b3)
(br 140
(k 9 31 0x9b8bf048ad623c4a82dd014ec4e55b15b5645d8c51aa5982b8b750c4d88b02a4b74ec530598d51365b8bb18a3245b0d528a09b2dc9d9b23b4cbb1e09f2545b8e62761cc3f13b1342cc0a74ec8e93d29a5644c8811aa4a4b32ac6916b17318a9d84f97665c9e86aab6276298599163242a4ed12a3b86486b0b32dc5f86f2d61dc59d3b09d966518948e63552f16b1023044e9452ee5ecb08c92962ec5193b14335c50d7f13b15c5ad3714365ca787318c3b45b98e0a93646495931e18cb588f16b26c87050cb14bc2e88089f0b5a0227c8e94b34e53cb327217e4a46a8d723a1b4449391cc9b8bb2dc23c870bb3b42ccc73d456d5113e3989f40494880ab631459cbb1364e4b30d7176978470c18e65f85991e136298ed19216e5184f95222c60c5b92f1bc2ec8716718c3653708726e22c3f13b1345cc690b331d5f04e4c112a558c51321dc5d92f20c17657ca08b70ee6c8365390ee214ac8ad18a599861832fc1bc409761064f84092a1aa2acb711615c3587726e1433646a929132404588cd13a1aca30e61220ea4bca18a196e8082387518a6a89f0bb4e427c80ae60be18a4e4bb89150d1d13953c5acada6e03356c565831ac2acc19772ba53d292cc2ec8098e18e306a19da162474769292fe2ecc30588772cc9c8891aa2ac318870e60e62a4318b715630cbb1463644f87d2526747697f4ece7)
(k 9 33 0x4e429a29cc14f44d8ad0c65a4c88bf1765998b1061bca9ad629654d7317350428a2cd6b1aaa889493d3a427ab589b17e404b287357c65c51494b066185e8b72a24a8a98c331c2fc870d727c6ad2f13d1374044c89e8ab2fe6087d2da504949ce27a4e46c9ea2ca4f4a89415542ec6293d080a525544895331a3546d15a2fc27c40ae6182ba84086b3342fcb9a6e2b2c28f51852a69c83d50122c64454c568b7404c9151252d682ac64a024a8409d218a3247a9292b25d49c8d519a0f52ecc116e29c9b86b159214749521b2252a893919230cc88e9116254b10c693915a214b38d54f4488812a65945d8c526e2c4ba8e92f543080ad6296948cd2ea5349c9912a2564a08baaa6a3823c559da0bd3b4738b72b427d610c126c5953d0ed10aa38768d627251864aba1923a8a50bb22451d4113929c204b30a53140c74e44f8ed304428811665082ed5313e51c598b2a8225e6286b1123d45393d16e548cd0f51922823b440961186624a12ba39c9d013e5d8a1992304378bf54c2cd3718b39d510e773454c609da13eb28a0b6e16635d47052d413025744793727a599431b4584c51412c2418648e71066047694756c27c54d1d30c2c21aea98915442ad8106d5042dd3710a5e850d5118754ca39772f6978b0afa6c8a88c51424f4c08a9a6e4bc6457d0c92144bd313a5250156b29473646a873102274274c51533b4644c909c98a638c09d2929012b21eaa88a8a8a4a53b)))
(br 99
(br 174
(k 8 29 0xe704e4bf66c2fd7719263c39c5da5e22cbd8b38ab0ab56c458b760c57c9f0bf25e7a85b92f52c1da9991e35c6184055f2b253cc493d24a584a694b2524bc5d8d72cc2cc5d88732c53a3219639d5317a5ac3053b0a998239ca10910b74649d8c8aa62cc9b8c3202748464c916b404748b726e18c22c7308f30c5984288b28e3556515b544514a89412ca5649492f54c5842ac9913e2846a93d252738739960d73a4baa762f5150c11228088094e5348c8b997e2f476a9e1da2fc3f91e1ac5989c9ae1cea094b2ce21c2ccb70b32ec53cc31191924a5611295541766495949453c8ca5e0b3274e91692a28a8809291d24e56b1334ed11)
(br 169
(k 9 30 0x998c31968e98d13a39c32551066515444ad8e91764cc222564bc8cb1426641fa2a3a46098d2746286491131a53d291ae1e4a8a621da274cc9292b635c6487915a2eca88c55a43057509d0c905917e29e2fcc92ac2ccc30b323c2ec9f0993144c4ab8a10d25685694e0a11b4cb4542747905cc6d07a59cce8a14442a89d2ea584ad9370bf1425d5553043324dc99941564aa8c923a55c204cb33453c9ba52808087274508b393e30d152a21322495b0a14dd0129613a978545011543c91d182202948e929a4ed85053a223a46497a1512623c8cd25256c9b9ea0a117339c618d53128a8989923345ad5b25235cba8bd1ea304a7a8a0b2c29bf08a65cce9a512a0558c34c4769ad30a60afa3545e8a78a71da7a94d1336340a11b597555110a7334156888d515a284c18cd30a5d5650c28d517a8889f14f3b5471312ec53d291925449b9612b631474a7226e14e809520c928e998e91ae584152a88b9a225d8a8a821560bd324bb1169c87a8bd30a2a4408bb13b3241e4d710a634ed0c11768e89c8489da1da548aa93a35c3e91d2c214e9888131214e7498d1763685386d1ce30c459992b65049c8613342cc738ed31525)
(k 8 33 0x2fc4740c9304bf0472749b09e2f45088890655a5e998d711e29c65899b1e22a0c14056b23a2a48c9251ea598998bf0c61563f86b31e29c1f8c51cc08c8e92b23d97e29d3326263c59b6613a9b8aab4666c4c44e5011824f49bae625ebd82cd1556c2f55f0a752c1ec354be8ab1969998f25e0f63196126e2cd3b0419831ea3a56b27a06cd199332e5ec6282f0d656c3197722c222266808c7a721168c8bb2ac2aca91112944ecc91da2f429d5f07e258528a71e42741929987346456d2514b53c325110f54749c814299a6e132598e917a6283b92f3b42944d9765b8548732a2264bb8a124a1825e81f0f2274494434cc5288b0b6538659da66c55876a5e1da3182f53323a41841ab64541fcc91d22665d8998c9156474ada022665b8d727c4ec8709525e5ac88825511142598929761669d85da3a2f4c3)))
(br 140
(k 0 0 0x0)
(br 158
(k 5 15 0x4949c86ca6650c548329aa1544594b1d25acaf8b128a312a0929)
(br 74
(k 7 25 0x2229893919617e6086093e35c11145480a624cd4f0bd1942f4588ab1546a82c4c12045543c93a272ae880a86224214889d214a4c4cd98d1ae4e4609430ee32c448b10b33a5511891d2a288a9925345449c8bd47422280859a625343054310a274a29ea2721661e464a2a9b830473937286294a2a021dc3d8871ea5349c9b2a98a9)
(br 116
(k 7 20 0x2f54311e6195b2ba2a2888598ca2022a94f05d88f2cd2515f2044948a93a0b325e9294520217a264588c92ea8884ea2a2445188f1bd530bd22a2c45691d30e19c474c12f62ec51a6e0a33644f9451ec2145ea6218224a6c92926243845450881192294448a754c4389f2224e42b4c124a2748b04092f20256caa94d2724c44c8792a223c4e89f54ca2952139494b7)
(br 94
(k 8 27 0x2aa3543d4ed54d391062fc2455910a204355510f5176564418bf162559610ad85696613e244468771aa9989ca6e1ac2849b9962cea0827ca73b42cc630bb30c2cc8309f35cc14942727694f1022fc418672a24c8928609da6486085ba6e2aca90594c11129293717e8e89298a0b30912fc4288715129c6083893e16e27cd713719d251060a998219c2f93318618c518a91221c4544bf494494b306735c188552acd9039c2646293308229c7328e2046a8ab4c4324770992fc4491d2eaa98d9454324508c11b2a28324588891762d2608d72723d4aeaa660c519450c13644dca91154cc33898aa220d2926e51c5287d2b63b4629752ba554509591122a55329e3249c816754c1993729cc11662a44893318a9286497e5141628ea52044aa61e4598bf18b19d2522a182be945162584949b21ac1822c4538a32ba2fca291525ea9873a6e4a44f8a932c1662c4c11962fca29332527a8564d920d43)
(k 9 26 0x9286929e6b4628644f52b21c4668c51511ce13c5f8cd664ab0a56b4be93b08e95655473ad22a22ac590a54bc1ce409550e21b4608f229e628115592a261a4a6c8609622aa9886c93251422c204792ea544bc91d30a5651502c455a2a544284658209ce4cb322b22c273902332528acb122d234856d4725e4749b84914a5ac5454115962456469151142668ac982c28ac9431592aca29612a239ca089d3642045f84c8da1a44ea62808608738369b21f4529510a11145688b18a92a721422b208e9c8cb1512ec6295f302404d913930c2ad691375044dc991aa2c43055529a5155d0a10c150c4753717e4e46b94f2ba3d5290988cb142214458bf51c6a955122098a8e3c9412b24cc9498228e1629893214a147294bb3649d82c43049d2aaa38a39b2354c28949ea17e504ac929574a895659c29c989291b2544739994e413127cb111a32c428a517e494558d91764ec459ae33261822c3c933302cc9652ea7044e8d716d4a42755d15d554504d917315d55452a721822043c92926666466b0a29617ea3aa21e95d2be5541b52930e4c4c69751ae32c39c79073a66428739762726180ae558c3304be9750f26693b13a364266cc9854544e4a5115252408998a513a454ba823aba30cd9899272a8ab680a2225215510a3546087f4749895639ca9))))))))))))
(br 136
(br 138
(k 8 20 0x16209d54c618c70915ad4f055a9e59cad8c3424274bb14f58c488971422dd4f0d6156588990aaa9e2dcbb86b1cc244e312910937aa98e316458c84b2a12240853ce30974a4670892ec16e8498e5e8a38b718eb682ac589261cc2c4b30f22144d8ad93e1ac3a88497628c53cb196e6b805a5e8e318661cb489d083204dea9e2c6654b107d54c5996d19531c349aa16e1c61c64e4910fe0e324d6b1760aa5583b85081d53d091872821c6ab8e64f4bd18730c35c5e96214f5d4618b310a204c385096e6a8619994a42ec9d09d1360c35ac9c8e32842acb31aa2dcc71552e22f48497e0b15a4c69b334619c3c89f18658c5b8d73a531)
(br 113
(k 8 28 0x2ac9885752c51c2ac5517514b5449e89cab61cc9d93e10eb185e8ce2749107f29413e6196e157244930c926c2f4988a51562964894618611cb32724893b2b61ccc39630fe204598a311a26c448a51420dc378c313a2625b9760990bb52c9113a1fc132245391125182849291913226d7713a5b4bc8b7574284a51dc2745b83ea7211c598a52da09117aa88ee18421867262272a39875a4156489472ae26c5b8438b727c59ace0419861ec438650ea2543485e9762dc4da7228e4e8c914a63821dab36e19cbf0d511208724466cbb324284c71514ec5f8438a497e2dca58f51764ecb114b495210ba94b19cc69991062ec348710921843c89515d5a44096311a2449e9531462fc5e8a52ae26485)
(k 9 23 0x15b27e1ac9d8a316630459c359572a2212d393129e54caf95b232b18849d21665e4a894f2765f8aeaaa2c6b88a886d13e3a4ab83126a254aaafa3541822ac8ca962fc6b8c92ae2a2498498a8aa6122598692f22dc609652326cd390b32729885253916e0914e4d515357458d610f24ed3d09d17a51821c9d30cb10c113f0c318b4fc9a8b3274a996d0ab16e2f44a8a50f213abd98e2aa60aa22924282f6a596b62cb695b51c56d311af4f42449e87f32e56c3d87714228c4d89f16e30cd98b30f29c8a98b327264cb693b1cc51cc197b1636bc5454b27656c294b31250c761d5305e9426b8b08524d7224b193b13d2fcad89f2ac2ac69d251cd092ec12ead88712a294354b72760b72acbb29618c4185b9662fc608519ea156398a7b4631cd98a5a4a30d2113b0b3304a38790ea20c6b820c528b32a6ae94931a6a47a9310c1a9e4c45e9493522ecb08f55544647952c3160d51862dc9d17a2c45289760d4b07d2cc53cf514954cb6aa2162518a58c118610a5d93f0b331a9da42242638d728e2acb29ae2dc5d91924a5946154453ca3af6242b486d2ae30cc398d10a6ccae95317a4989e8dea9e9c82ac9292620cc2864942224192a79ae3044d82f54f27e494c71312ec5f8a30a398235c528bd2cc5b89298615124c928bb4ec18ea98a328e9c8448d6a621126b93b4f424ccd8891464e45f8831666347a86b16d2a2a389f0fe30c9942529)))
(br 138
(k 9 35 0x811862c64cc4884906d4e41b461aea0d64c848aaa1864f8e32841ae7493104928c3f8971121ae489620bb2751904dce9284770c30da28c9995312e21c4f9470e92dcaa87728631cad0813345f89b8b717c3689536668cc18690d63144d84f2be56c2381b4bb1bc1ec9735c4c8570b72526686b93d1361ec3593918a334c706b9263982dc9327c162668b62fc2dc5acad86f24c5f8ab13e61831c238891462fc619192ac8309492e2ec2baa638c464274e94cc2dc5185b98a4a44f8971065545d84f9633a43a53309d334718eeab8157464b71650c43f85b8f22ac1f85b27a1a4b1286244619aa1660ab25c2ac4f922a78490f230c284a30e629e4c85ad4f31c24c6b1470926282454f28e4742c8ad54c1dc639761575aca38bb1126acc997d0a2902176989392bab19532a29b8519631665b8a995b25260c2b8288a151c6b86b0492ec6159308159c225370559765b8c798aa184e42b6b0a52298bf1395d42aa2aa49a72b185fb12272b589488208d19c990c3a52a08369124d4569621375aca99632f25545d8e34f49997a1371564f45f8510c21d44d8714244485e95a19c2fc810bb4643c8568891d2618619092840bb2444ca124644e8a11865986188e93227aa184e87326e4a4a12b64ccb70990e254c2a9332822044897516e2f4c71aa42921)
(br 144
(k 9 30 0xb11aa35c4d8ad14a2cc38ccd1562fc6389f12e4a4a58ba8b591d2c5870b10d22cc4f8ab18e2fc9115b1dc1c6ad8833421c6bc89f1462949491d30c12251ca11ae2dc5f91d50c122baa6609251c4dc5096215a409a131247494aa212638c35cb70b731c1cca50b71dca185091220c2d91d13e1624743f89f252618a38d22b4790618b3284244832d626c9f8559260f2638284c338c6553317e14a6289f0a31261ec618c726627c6296e5d84f8b126616627c4893f2b66a824ce3142474c515552c2ac5893313e224bb1332fc52c9c8d216ea19520d538c4486118727e2945d94f10266ca288917e948d723a2b4488c7b423348506196235d1912916b19d4a4a793928a3083094f56c2d6c18c324a574a1ad2252a58948399863b8a88930e62144f8b10ee1e4176cd94d27e59c58b2e2fc9b9390854a4a7830a862865a54706f29e2fc9fab67181e463b321aaa894f4cc2a424c2a438c4f9763b85096261cbd8d7326a88489120fa3694726e514a18855d438c508a51622dcc53241ccad88314a0ee518a916652c618c513e848b38c50c726e314c30934cc32a9b9c72ee59cb098366c2ec999831822b43d93f10e2adb705d9265985593e2662ecd588919a4c4589614e41f4558c12f24c4468a49314e43b8c332a6a91d04b8c7156498599760c2c18498c61dc609ae1934dd4506b05f8c311a59c58b1a3244f976474a2a860a10ee6a4c11a95442c4b318a2a249849a9e12e5f9332724fd290c90ab17e5b57528a52c156a88bb8f62ccbb0ab27c24455a7219f5d57916d4a45451d14b60c5453314b0a12ac49a7e71a762f62dc16216e9c95219ce3166272498a12962721527198e17e3f863a66152528589ae224155524b0aa219cca87711a464418a12664e4cd05899a294ba91923a28c429390fe6184a8a52964644387515a1c6618b11122446b8f20ca12c44982424f5)
(br 140
(k 9 25 0x2ba56c9984c98e354b08488d7262a092653c4949e93a18e9494d30e52c608948e32663345c55d1d22d69e8d705d95264cc18ad12e4cc2726492213e3249d1315ac6189883e96266899aba0be2c69c9ae1060f29c8ad30e2ad4f24c24c4f93d17e28c9897b29a2a29c8b10932449b89999a5851d17116e504608b59d24f448864a3a4e46b9312c2182545631461766189ca6e2526a8a8898a723346195d38c7755c13a998504cd2c24c41dc64a962b46b8ae97619abd899ac6266488a5aca2669caaece8ad94b0ab96b1822aead93a9ea12024c6b5440ee948fa6488533a176b496128209f354b107d264192b3aba08e5689f8bb2cc06962cb12ca67cd0849aa24f4a7a7215159d1d09f27a8483b93d35d490c7185513062ccba99519a1269489d1822344a45d8b62144e47709cab660d6929e252a5967058daf5e44a56d29e494b2941292292b38648da9aa9ca6636e2ccd3a122c6524a5a6e1521763d85492621c4f88508727431c6f04396e558ab9391765254b26e718a88b31d2504989690da1332eca92922c4719291ae9ea761620b138ccd0b14cc2dcd513f35c6381aea59621dc9c98217e27ca5a52424f5)
(br 142
(k 9 28 0xc52a24f962a487116717a48a7228ece98f15159426ca9326122c1871b0e26eb18b39535a46693b2ea554928498bd18a354639612ea1927193b061a922725e99d31e2a44fd3b18e27eab8589362e29e9222723b8058250b14fc02ca930e31eba83f1512ea38cc799117eb18a88e61c69d97604d96113e589261dccd4c44f45b531098b165b56931e306a4898a76554b0a5250c58c27e549912f24e49ea524dc7196151455c2a4a1a5299871871a624285e8558a4976674c78b1aca9c89fa7617631c6d3062c2bc98710a2e2a29431434cc205293a40d70d2a98991922dc7309151c1222cc41985272594c51522b4558b7186324c705d8b71cc890a48c2a282149e8b327651cbb68417a5e4b69612ed630c55c459435c5693d5443587f28ea183082256150d290494bb12e2cc518932f44889b0ee534a28ad18e1612f54917e27c2ecc91514ec58557204314b88e22a658cb88a9a72674b594d2865d4a28a29029ba120891292c4558c327a4e4ba8e3544f5)
(br 88
(k 0 0 0x0)
(br 146
(k 9 34 0x1470aa62ccd15a5f4bc9470c752c619672f65743896114261c284c127a6483e9492fa4dc6195d3a4584748d20c9177574b88d72ce61ca38a31662b45088519a2ac6aa924881762cc4d93d274569471aa2455124c19a192524b3850a8ea89ab62cc395d2c2a98525330f2182a8a86122574bd1ab0cd3053b0bb5041c62ae2f5292f628ca38a38c724c558d516659c9b8948cd15aa99435442a2669423164893b0cd3044cce90a5504a914b3d4252b485e8f5545310c101573249d2ce51c66b16a4aa22ca2cad48bf27a554305691c624d290c12f451d911655c4b085da821763a53118d266a18f56642dc4397d13e2149b8ab2762f4544c12623347a94158c2a213314f2ce5ecc72f22acc499162ccc97d1514c54933e5746096333a1c6b2977276584a3992176a0aea0bb1c6b294b14666451d4114a2d2614a1866ac2949332ba0815a4ae94128ea487195d26650491031d335a4e91634f45ecba9672e259428ec5a922cea1995131304a09355444a4f54fc2445d4bb0bb1ea54c3693b29e625632a22926758b0bb684595311652a6b889ea8627a684a399d2e215d370558d25082255133aa58be95119230c3985c56527a325530c72fc66cd71634dc20c9b95751c63c31d6515c5c4a38d7186a486095152c4dd433142ca5e8a8a9228e4f89326e4ec8104e8a935651c5f86b34220cc78c132424cdb94728454c8533a1ae7a8a39711fc275431832862848919b28e54cbb0c517652c599430bb6a53b4a509)
(k 8 20 0xe226c930532dc3587f13120c20cc30b7314c90931869c864a7a2725f86487727a2fc548b72722ccc10509861f45f89d14a2149d91226e33a619311665d8264a116e28c5d8c918229e3b93d35c5c45d8d750c35c1aea996b284428c10b32a6614cb97d0ce1fca8a6e294142498b70d627cc90c952c3046ba8613724c9ca7612631a184b8ac227c548650c91dc9e87f17e28c2e8c14c456c6486b14a2a4598991462143f9021023045288d13e30a214a5a8613e6748928a14a9e9392ecbd0bd18729e498c117e2ae418609662a2a1937296a384e94719931c3c8851322a664ca18b328e28cbd0bd27cb885e9522e26193d14a2fcf5))))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x10220c000000000000000000000000000, 0x60e1010000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x40020c000000000000000000000000000, 0x20e3010000000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, true), (134, false), (128, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, false), (130, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2.result
