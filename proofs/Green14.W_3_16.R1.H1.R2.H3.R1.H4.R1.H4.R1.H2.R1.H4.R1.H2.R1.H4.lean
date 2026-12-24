import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 5 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4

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
    ClosedState 0 238 (0x2000000000000000000000000c0100104008000000000000000000000001, 0x10d5049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000040100204000000000000000000000000001, 0x10d5149000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000040100084000000000000000000000000001, 0x10d5349000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000040102004000000000000000000000000001, 0x10d53c9000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000108004000000000000000000000000001, 0x410d5049000000000000000000000000000) :=
  ⟨(br 112
(k 9 28 0x2e2bb89f2be8391d312564b084dd035fc29c4791d54c36d2f27e2ba658b0a461074dd110d31ae93854d2361432c5b92308239c7b95320ea784f8548a736c6297e17e43c935545d4a796f1ee55c7393f16b2866993311152c655230d333c2a433d4316e4cca591136c654bf14f3241f44c91218640c738950f632c6d8bf18a3255924e185351030cd2fc4e8a119659840c175690c22dc4fcdb1ee206a98999a623aa38ba89d0fe2444195d10a88aaa33c9b15914b444c4859a86584a39532d26049b89d4ac8d8368ac92206596e24c53883274368c99122442c8368db16e2cc264870e620c3d9951aa2ba0e8ae91203a4885a9931645f06d2b256c538b723655c48afac080749158409a5aa6a14e3242e8bf26a5645a873186164310a709d222ae83119e39c2c93517e2ccac8921921a6228d52065c56909d334022906348b504521d8106d1743989906d24c24c312225a421c911122e29a9420da24c488b7142224678990f654a7a1421b429cc50c33345f8b70c223614254cd312239cd6869a7e2bcb50c519a284b30910c31246285112aac86985aa6a3e81849518a214369c90fa5b4ac8b206d2d45f86518a2cc2cb321861853d1731735549192b29655ca98a9a7e1ee34d4f0874f4678a98d724c63da70932cc5b9529c8a986d02749f09d24d730be0f61a64fb4e126c789711e0c24a8b727e54827c9d29c2065499a0d72a4b303914e4ac4a9592364445790a1b6254cf0b713e24c428188850f64a98a0879a635c9d3541a61f4678db2a45993d1aa2c84297e13a0846a96a1b61525fa6e16a254510b530c0d24a97132531)
(br 142
(k 8 24 0x25439cab15e618d31ae41c5f8cb0952cd9308925c3e8a70f724c4d84cce71366285c4e72a435cc18c512e1f4438c312250c4d9b60d21246489b0e71f46199e1222543680e98a1140cc828212a43287d092be84897d10a314d50908c926c46d4323e5944a8aca6a186a487da0a49c524a909596623e6189339c256ac9355c4484a49ae13d6d49a98f2ae414ac92b23e9985589f32c2aa182ac8ba69850d810c9524b88890fa244d52841ee6487b0ba4fc998d719666827a7d94249c62935122594568a90e7524605072c24c850cfb11f34c47cc30908d24998f0fb55c3ec9f9432cc3eccb0c336c06950cfb2564fc828db1523dcaf1610af2a4990af0ad1a4cd0cb4ccb7)
(k 9 31 0xf710318118130caf25e54c8788514249c628cf0fa1a55905685209d26c4b97d0851fc5386d12a13656a622dc2e82bc26cb315a7d90f1122628d8b7266938184b3206438818a495e5583489390e3ec26cab1261423884d91227ccd057a4e9a853caf41c254368693025b42cce715e15e4c86117d334334ad23612a98986648938939864887d8698b71ee4fcbf8cf564879815942ac9d14e1143087b4c44893513131450ccf0912d457d1b14221c11e7d9033343252313d1914c4b319629e8385a89530c54c6189316632c9193327e1cc438b514243c6696e10e30c668a113a2dd591431865549f8c526a2449913115a698668d329e2e89f8c916e33c8d9232aa30d274440af274228ab242349350c9254308d309b31430cb70c51c4b282293212a608871122143e8a90ba6d8126539922843e89119a1264e8bf10e2d430cb3069186b892f0c327c658508c109321424c4193a1664387d1222d4524cd13e4d87b0be9b646cab143594698b68648d26542e87d1222d5351526b857423693a9229249cb893f2c29a849112b689bb0229e908349112424bc678d310eca834d2743c24426cc913a0a71a43891f26a4dc7b0c936c4fc9f13313a53cab13d10e879ae0a135c3289f0da61c40cb515a264698af30c484b709107b26c5f88f2a64ac54cab0af4cc32cc50b743c4cce71211cc26cb30e749c0e24d90f16a6986d9ae33c3dc488c51ae2b49f09116a6186d8ab0da2ccc94c4d50b28d235d39057864cdb1f6156698be5cc17cc31262b2be873b520be3186997b18a24c99825952a98479332ae30c970fa56d3110e2640fa66c319f6a784e8a910a21c648b32b2248619421a6142618932dc2bccb0d316e1366d95b14e264979372a648c438cf43c69c6a90f2e6444318af16e324bd99110e4fc8d89f29e48c6589e9a629e67a4e2364ac6da0e1b61fc8d9271961ac4e89c92f24c6993135d05))),
(br 136
(br 100
(br 125
(k 7 26 0x6b9331fc5cd432062641f89b0ab1363445f1065dc2cea385d20a26cba93e2ec5e95716635c52caf31c3988f91e27a50cc32fa2fa9d8578cd2922f4598d72ce51c26d2b43c7181323f96e5d45595f2ae23d5312b09513e23c3c96e1cc5891d16618e9189597618e5784eade2969889aa3e28ce7)
(br 97
(k 8 25 0x1c64a90738c3d8db1321b64f48389f23ca48d13165bc8f9031a311e40cca97928c7908d19c11a5989546c27cc70610aa234ad08d05923caf0ad2c42c45187a05531c2547310647c5791b16623ca10992ac1c6248a9a0e5bc8f91b04923e6388d95e52446cb11072ac5681fce119620c1fc9517612a358738631cc39cb10f2234264e30e12843850f0839c247b320f227c4c4a31032bc41cab16224e8dafa3685588197e36c6393d15318e36d7104aa5a8791f28205a2854911b2c4cd031a861fc4183592a2f6c589a9ce0fe9886389549caa822a3e1431fd230958d60d67196e13e2c88d0631072dc578e711a43cad91f23c49ca11230fe25427d1f2aa23c3097e2a641cad8bea568188192727a2b44ace311e46ccb06b03c95aa192f2aa17c8f89a97e23c4a8ab3441ce9586393541c968ab15e20c2549f10332c1e53d12b47c6d8d38db23c0d41accb12a2acd13849d)
(k 9 29 0x28436d1f20e2628188d96611a47870aa638c5b883a5626a5252708f39c39c5594b09b36c9194f24e50c36c9789540c48d4918550447c598d74d44b4568bd1ccc70ab0c72bc2848f0c739c47d852e218e7192b08f0e72bcdb19643c6b84e97e28c4743496618e5b8a08e206b18c8d8f21421b4850a9a6a5548d97123431c358db1412cc718cd1422825b88a0412bc598e116418e46c978af474c08e129e5e8c215a1312fcba8e70731ac4c4950a112a7088d0972c45d8db05335c35d1b09547d331465455d13e10e21e3988f0209c62dc959052de308db0fe23a1041b4ad24e2dc8292d061174c706d1244a8598e317e5181851d23e12a5188f2ac2ac3c86d63431c9685995e4ac8511d17e1e45e52f23e8d88e88e8c2ca86045796b28640c568824b4a095124e2dc4786d1566549d0db1710ec2cc71a6a26c508a315154c28d2b06d5742cc4e8852dc1e44e8af5542fc4292a0f32cc73ae625ac68638b340c0ee38c478da2744a9567086398124e4bca791f093a3aaa8732f4990358359962ec5f93a10f25e569c61c69385f98e0d42751f18146c1d48f05518e2ec590b88f22e85b4c7146184185532fa5d42b82aa36124478e20c25582da3c8751049908318e57c2da4e95a13a7191b16d1c4498ab11e264a08da3025e83f83525420ada664249952ea2c43f8bd0ba5a42752d2ca5040281906a2645586d12a49c478b3236d481323f8711b42ec558e31242c9810af1842ec791432a631c7347438c4e90a0875543a97509d36c4d89f0e638ca985bcaf1c654c791275a45186d0c74f4cc91b0af4b4b295d1561745f84e92a2aa5991d0a30e64d49e86d1562ecbd384d1)))
(br 76
(br 172
(k 8 25 0xb50618b314cad87f25e2bcd297532a2c94f4ac54c59a922a6a08bea0625e54d5527420e214e32842924e9051e638483953196604c2ac217e1e43f8af29e1ce9193920e05940d2f16e24e6991f122478274498592cc539030e21667084e9622844d84f9a65bc8f8da49c5a88a194498a70ba1d4c295d0da1063f8a1a0657c1c83f96e196554e11361663cca38b723e4e4839a608a508121622fc508b51462dcab09d8b7a564e9531c226cb094312b41c998cca5e2e213a598da4e42fcab1432dcdb0af25636c950368b54e429c492ea2fc6d87046523e5b47097125e5543893a1361b49108fa724cc9594917e36ca08710d2244938b2272c0850a3a6384889d848a5e2dc9c92738c5ac8e85d082cc84685a0babe871ac2166398878c754c54c710c72d41c61fc8f9a619c4911f25e6048386311a43c939511b41ac47c850dcbd)
(br 188
(k 9 32 0x6d9670639c22066195d69c40d5111a49c2d5350c32e2574a495352c36c9b043d2f23a4b48f93524e574a98d31b6d38c727c0fa68b8209331ca10e30b5634634d10e221e69861b8226c9384d9ce1ce6388792a59834c68b1a2864e89b18e538c69e6166254ab0a19b65b83449a86885ad39030f2254a49c10c7474bf09123a2749a8d317e26a169531a252c3c9c1292568274738af20e2dc9a8cb29e6142ce9c98e2b401d811355b5a712a2fca49c141427c4b91b24659c698b321e17e6d91f09111b384b510339c39cab06d97e0c656986286384b695f2ae554274db2f653cad91f04ea6ab796709d54c5589b2361b65f8854bc2fca78e72062c853cb095d2be59cad9532d61647da6a26c8d88515621e598e72da2fd050b310736ca79670e213e6582511a2b41e8bf23a23a308852dc30ca10ad16a4a8509991ce2863087093a604488a19b63ec2751f02dc9d36d0709d2fc2fc4396a63840c650a239c07918d2f1f42c8708da1c44d8d314e4748d8578631361cc4b8e720e40cdb1036043f85798e0ca5f86392a1ce5683d0a707a1447390a17e24871956688760ad16a284c74d4918fb2f655cb895b142524b095309d49c719832066189b16624e57ce70a713640c9c92325a28434cad1ce8786d91f2ce46c738d653c3cc4d4c31ce5248d99626629ea5aea18e5584d4389811ce4e923236544aa85929223650a0a07094e4e8db2be53cb391b0d323647c284e32cc7d10f1ce2ac4386d94e2148d8ad18e68846ce125439c688ad13a554bf0ab12a8eae611f2c241c4b95314e3ec1c87711a244c309d2cc7089b0359863cc599a61868e8689072363989a97e17e558658ab2d4344e309f2dc29c950b7284a3)
(br 156
(k 7 23 0x23e0f21b4429731465acdb0791566886d88a21c658b30bf1b65251b0bf2925e86192f4ac3450f14940d072ae59c5392f1e626ca39751ce2dcaf94f0d13844286895607343cd307d2f45f91b0b71a5530af0a34bc5b8851660b65e8838ad2442b4bf23634ce30c786890e2fc538b3384a482d0e11a43886126a28639cad06136c2b45043b2dc36c5f8871c2344d312d2441865783b2362fc3a96a0db245c11552f4c7)
(br 164
(k 8 25 0x1b657ca88bf16d15a2c4411fc8d83689d07f1a43b0c77042158d06d0e48184d83f97e30c478592444a8b316a15e1fcd11232aa5e89592716634449d670f239c55a3a0720fe2bcc686511e2f44e8592446886950431c4e8cb16b23e618bf06193a1d42e86d23a254791f63453509d0b15cc4a8390ca0f424857a361864888517a2844b8ab1663e84e97129e3cc559032d6254aa8bd07f4744d58f246186878e716a13a5f83f8e3694488b328c9d84887392720e4e8af2461225599512b20e49c6892312a5d4b3ac21568e8829c61865a8619b613a1d43298d23a5f8bd16d0db2745798e1b64d44d4c31625bca98d224e8d8c613a36c275232ca21e1621d8e609f274bf23638c27ccb1562d42ac6d96628e4ad0508f9b66388398f47423cf30c72365e88791f11e38c55869634d3)
(k 9 29 0x2748f9511b613a49d6115650cc098b1f647ca7a6a15e39c659812cc70d35274cb8e32fa744b284eaba46c73a560b14d46585d2ca46cdea5a2147d2d669cb987724e9a9473022c4b292d1355044148f0b239d950196604718974d49d1f4b38a72be26c598ab1b639d0315128423e6d95a1b60da2cc5889799628c3b8fa2b42d1672d41032753525a5f849cad91f29e32c0f325e4f88259c1692d12f1866da565d49d2ca0dab08618bf0b3186a991f07d51ca7a6a1665084f962b6830c52c6d92f4d4a19850d31b43b8b554499830c9d2b6c084ea8e25e9694f09a93e47ca19812ce5943988f2364b4cb0a5afa54c71a0613e05387632d351a62a22acb588f2468288d2744d52705b93a69cb310ab081a63a8b30ba1b4a78ab4d4508e728c2cc5917e70846d8113525636ca79c249c4292a1f650c36d1f24e17e36c5694720a3ed611432c2ca81d9ce504e08a131c5d4be94f2866f458470870a4e4bc878b692f33aa19414b4d1055a5a4bc7391f2ee164ae92716a296b8b1a1231b4a18bf16e51c9992725a47c4b842a360dc168878c231c5a85a8616f4ca97a1a241c4b471a5e17aa892b0f220e6987197e2c2428638fb20e5a8838959354bcb8941162578b09560c74d51f0c739d1d)))))
(br 156
(k 9 33 0x15e2d48385eafa27c6b8c736a1947d8a711e40c554aca49c62cc3685b96a2bc2547915f46ca391f1ae17a6385e92212ada836ada2a67986391e5084d8a20ac9427185ea3623c638790fa1945905998631cb38b73340b26395339c30c668491ce35c598c72823ec5386688d1642848512a144698b516e5582c89310e174518bd03930c5a85e89b14e2fc5a81c9e61427385eabe1949104697a248a98c734c414793022cab68c21ae1fc538b317e31c2f5534d4164564bd0d739c3c8a9b0a1425a82499a4d4a08e20c30672dc2a87f13625a369750b216ec294234c429351a40b450d3314e2bcdb09a8db18c3f98507f39c4986d9361d4468a487da6a5589a9432ae1d41889b1b6524b30da27c4c4bd1316644d45a8bd1c4698b72b413e40cb39560fe5e88d1031941c4db19a154a18b70ab1cc6987908a2cc47ca78db46c1e52b13528628c6d85d9662ac668599a62ae5e91b54cb102c98e17a31ccc882a9e1532f42292ac7861439244614690c733438c790f32cc414a98a75ac31c958b60b331c2c8c32da1f4cc90e0a796a50c618d320e5ecc75e40fa97850b32614ab9472a62ec4bd2d1ce15e51c5397d20e53c2e8a32a62ecb52a22a6878a79960aa348508f281895861a3e43c8399936c5e42ce5a95b2564cd530af122558a8a9e5d4718590d25b5353840fa38cbd04792a154398e307d2f434c750324b44293d3842f5750ab36c1cc288820fa2ac712da16a6684f83e91e0fe34c4d9562fc538752c42147096d39c19a5a85212a568a483e859979384384cd25ea98752765d43f93505334c578709c61c64bd6d1e40f2578708ee51c5389b2a650ca4a362f211e4a96d19a6046998e30203d28c49164d1)
(br 60
(k 9 34 0x508cd06930c4ac9f10a614b28312aa5446d90511a12f2749dad6174d192728eaa97d25612a989951310a75c4cd0bb256a784ea360fa554a1195195545990e74cc114a89952ca12aaa98d0c41b6aa8bf21446d1d0b895143cb393316649c7394729e2bc8d8a317e0c52d0b323428585384344ad12d15b2da1fcca9a25f48e9312c446c719051b65bc4e8b21ce13624ea991b2c46b823cdb1fc23cb511b4ac08ab69750fe7149d02893ab8868b2a0fa428959421622cd050c31a64acf30d70513449512738d490a189d29e6645a92328e4cc63c4e9cea984bd5341ce48545535f4578d740c0fb144c325e48cc295f2e2214144db20a3cc5b88d2a25549e8d716ab081fc8f19527440cb53925f42a85987f46c4a818cb56b4524e30e22347085924411429e4bd2b0cd40c8f9c239c23cbf29216f5249113d05faa634d492c42c42d4e11b414e2dccd13a1c26645790511a9592a17147c839b60b54ac114275033843b8872d62345f8229c62ae4ac9390f2cc1487090f3345f59523e05b92a22ade0bae08910e3286a48599621c2b08cc95128647cca9612925c4589b66187391f3ed590b10631075d4b093a38c1cc5523e3cd3505849123c6d84511a1353cca48bf0a736c7d93a0510fe2349d16a1142a88f2e26188f8d72ce32d1b1c634c1f44e861ada0e45982895a47430d1b11b1866686d9261534d4969ce2141f4b53442764c4a1a1e54430d070e3474598e70d12621943d88728693868a3e24e4c54f0b34cc13e4e8a324e59c5d8d32be36c598e729e1072746190f34430c718b325432d1f0952fc2aa6a2a68d9c20650ee6188f15a39c838f324646c41cdb1f653c6b94941413a284c324646c6d96713632c6b8bf1713347d94f0e1614468ad2dd79)
(br 48
(k 7 27 0x8795a3cc31ca725a1d43d8d715e2ac8195f0af186738db0c71b64d9351a6348bf09d0fa688334690a4344b50691b65ec229991565b49a9792a249c698cb17e8283f83f8fa43cbd09897a23c638110bd124739030fa3345f9351b6194590c72dc3348d0c32aa46c6d8aea661fc579650874b43e86390a2448e90330a70871)
(br 164
(k 8 27 0xa996f0bd19c2ece3175174174c70fa5844ac284d718e1946d89d17e8d8368bd0aa23c638db34c1f6919330fa46c69a0a1441ceca8db12a07b334b10b51f41f45d07d2f4d10bd21414e46c2f4f30f632c9584d8c628c34c689f617a5a85d4d140c54c5588f27cb110a1f43449518e38c7509398640c428f315619c1fcdb0cd57c6b9750cd46c4ac599961964d84e8b31b641c429a61ce14e6d850c912f66184789234cc71a432c53c7d8a71662c46592234c6b86189232acc84e8619221f45f8c71cc0c8a98c73445e86896a161244390690a471a6a338f323623c289650c615c8e87b10e17a6186995624c2f54f2820d3284fb08f2362ac5f94157c49ce71b612234865a6a1f4668110511945902a8ba23a5e99511e3344e8751224d551)
(k 9 39 0x83aaa29c8f96709daaa6d9a90c70c747c8785b9b62cc978bb4c44c4cb15553c4c559274c285923ab484b4838591ce4f49d11a5e4b8b021c41b4cd0c350430c4a95a3484d8d73ec41c6190f0e24bc6b8bf2c238c638ad352704b88852f2819513322f423452c4c42a9f608a5391d1ae55481ad22ba2b24a8b330c2e25f52b2a65ec8191d36249cb293d6a45a4b899a1b451c3352d2aa4f436b0a1c21c25447994e39c7d8348e315340c564c723634cc31641548386997510e638519565e9422d239212a4a8b12c251c2a9cd30cb392b2da5f4ca863853a5aae819069125690b14f4574752063ece093a2b26682911a2b21c8b4a82262568510e2664a88bd2f2c4823adaaa62065f8cb0bd5bc5784a9b6142274c70a16141b4cd0a117a2bcfb07f093aba638af04f9863cc599762c4c287111a26cb39032be1860fe5d92f36c6b8959960d750cfb09530a66830c958c75743683faea2343894f2be26cc2af62ba708d21592ba5088f2362b4be96105a194564cd16214828293b5ad49220979b63348393a0e4c688d1ae32c3844f91b2c21947192f12e41cc68e711a9590323a504388669422bc2c8fa4d45a8d1)))))))
(br 121
(br 134
(br 123
(k 7 20 0x27c4897a2b22cc658aca562d618d3511e4c85e942276624cc95325a5882f4891612647d12b12b5647902c52b2648d18f2ca4ac4e9552c25495254a6a50c6d92b13e2dc358cd14229c5895328e5f5390bd484272a7a622a617a6d89917e2dc3189ca562cc4e4cd46c27418c995e41963149914f19a3e85a8996246651b135234508a0962332b284c8f21734e4a905496a958468c51763345a92d5e42d46585ea3e2ed5909596eae8a0a6248513)
(k 9 26 0x61071244548d32362cc658a3091274504c50911d46684f8632d42a49c857dbb504228a72ca5883e8bd16a898b28f2579969586b16609d264bf0bf24232c610bd2d4274a90b3206124998931514acc51472842ccbb1a613e6685892b4ec13e578891562ec698be30c514186aca76256a39412ae26a5a95d2ee48455d3313b24c9714f0da206578951523345093313e3f85e9472762cc5196b2ba27c698cd36c2cc8f0a91c213a9a9472d623c2648917613a46858aaa272598bd0a353c57d212d25384e41c4bd07d2c54107d51c2283eb122d4ca8628548712f53514e2d2b887935d1f0910bd2a4478a313e274908cd08a2cc3c8628bd2d25249c89c976176388bb8e11e44d4274bf2242f4d313b26a34ca90c517c264708ea0e22cc579421222425e8a935c51ccd47c256538bf2ba17a4c97d2b2146618918d727c29d350b9a3e4b86ba3613b47d7f0e123cab8af63c771211392c4505332f25a4228b526a16a898792dca985449915938458856523554b48a913b5242654512d35c5644ad754d44d495a720934ac22a6214f48d4105797a16a504bf15624c6112b2462742f88f12a28c7d05752b0b65e4c597e6585cd410fe53c4ad47147514499390bd17e9a85493935cb489591a0bd272578fa1474accb049a56bf854a6289830e9594e9089197604b16a2449c89d0b52dc2e9354ac2744889732c4794130c2d4919415bc274114c511a4d4448951ae14c5087d0b32f44acae92e272548a08bf2ec2a42e6918e25a8508e11622d44c858a825acc347ce7))
(br 141
(k 8 21 0xb720a4cc8e87714e2f52b0b72cc2f5490558b31fc9585e90ac797aa993b0c51dcbc8599924c4bf07f05f2dc7d09596e538598bf3342cd1f3dc63c939130b347d6b0939664786492b0965044a93114712a8f91d16e5787b8829664745b8d318a498a7a4618616aa39791561f49997d0c612c4789c8b52bc499412469785e8a912311e112a38fa6144753316a2dc5392f35c17a314ae9ae1f45f87f266264af92b0af16628caa84690e5145593115555c315472722ae998a72568f8af99a17e51c8f92d12b2765f4c5aae5dc265870672c45e58f23a23e554988d72a261cc797a1143e8cd18a9785992f11e44c6696b2ba4cd5307714e698cb8bf2dcdb)
(br 85
(k 9 22 0xfe3e95217c5a8c314e19c39c8f8ee0ee4783f87711e908838772461465bc5d8c347c4b8b714e2d4bd12313551caf0c1a9e47ca4841a8a9982be5ea0e4cc7389b13a544968968be52c09aa617a2bc5d8a926223c908f717b47c2f4a70a9264bf090ab65bc3b8af16e5f4b08a79454cc4b55315323eaf862d1f2be7bb460b09ae29cbd0bd56c1f53114223c484cd08397a5d95917e0af4ccc30244bd1c22a5352428f8619324f83e95d05747d2f44f86b92a0fa4884f97613264a6a13e4d4b50ce485130970e711e9389314e5bc1f4bd1975249c80914d55b5bc4e8672624b43b8bd47c29d210b797e5849e8770ce29ca994b19225cc32cc2fc324a78a79ee5e85aa2607d2cc999191323385993a2bc2bc951072ec17abe8e72a65644d489192264a28ee0ee39c9310a2fa478a110726690839c47ade44c998a0b168f86291d0692f44c84b16217a648a112648c66a5a9782f2afa3e28aa397d12f05397a4d8b5176324668bf15a47c325452d60fea9a9e10703b39cb5a9e51d4b062a0e2fc4f87710e25c4cca719a20d611611ce5249e96b25a4c48e98b2a652d7311f48c59a062620b7ad68f89716e5dc47c2bcd71ee334978b751c135230615ec5ad031132fc2069796b23c5da8225e2828399752c505530c517e17ea388f1221f4588b313e25c5b8d326425c5d88f17e40c2ed1f29c58447d6f4ccdb)
(br 78
(br 169
(k 7 23 0x1fc44c9596e40c40cb50ee81a6a598e729e4bcaa88f26226a4497e1643849d92a28417e9596213e4d5211314142b45b95217e5d89693b20e6684a85ba6aa385a8c32e625e2fd2b0fe4cc4bd032d651ca7873a0e25830d070c22643b87b1c253c2fc4790e26c25e5f94650c8985fa561ce4ccb70c349c7b8bb32427c4a9470fe23cb594120a5cc0545ba6a6985f8a72822dc698cd1762cc9889792b3dc41d1325a4ccdb)
(br 190
(k 8 25 0x26a24e07baf29a8999b65648c83ca062b261ac27090508a1c23a86184919a588248c33244147127635c2c4548e1112324468450c22d4e73122642642540d50320a838c50ee15e6d8b48c51124f49d9ce20eaa8a193b2cc478a1a464c4324d70f71334646bac2189325210b10b32647160413341c9393b256514a90ea4642b670a6a29c0856103ca6a5c57908a2c2084588a20a2c4854a0a2d40a24d589232504b491232440c4bd3513e15e14e8198648c698979b625e64870aaa27693932ce9622dc1f84b0521343087d16a0549d9231265c4ce87720a2cc3a8ba86a2a47084511a224a1)
(k 9 27 0x3844c93d13b29c5b93125617e589b646408a4cab21526046da0a2541ae548953245044ac97a0a56829c464994ec618b51265ac36d3329e49c9793e11f16e4f85f9b63148c9d10990bf47d410db5645d88381530c6b827c992b24484ca5e152648e71852553505b8bf4d4b49590b72c4264b512a22416436947126468e20a5a0e55ca0a6a1b6589192d623eac8c091a2ec36c5f90a39c3149319a0e72b45d94732412c710c935d030a91626548f92f08a5c4468c92b29084ca5e51ca1a6a15220e4c91a26a5b98517949c1969794b2d624c5a9661322a4bd9ee2f218836cc08912869a8930a25444d5050f236832c628c328e2dc41cbf4d4918915740c6604af8794d52b05059d264c08a78a7a5a40c2864c94f4bc2fd451895ccd08518bb32a0c5414d4468556644bd6906f4a29329aa3207d16e16ea18b524e9a89390320ace8770622a4aa85491e5a4c29122540b711a4c8d231282ae208a16e13259a6a6a441cdb12b40c2683112a5c4978cd56418612c62a0e32a4f8b71b63dc264b31072a42ccbb0af34c2bc8d19916e5644b56b28e48c6988f11a12c4aa4e25a3dccd3842bc0d25491a9082249f06914e549aeb08750c48cd23e39c579c213e26a95a0a0a727d2125e13e3d84ac7d2c42849a96a25616e4f98614e5ec7089a986468590d315e1426188d1c216e428619ce17f27c9e9192b25a430996318a295905b8d23324bc5f8f727c2dd592322d4518c54d47385b90a13e2c95526432c124c324615abd895a9e33a4c9920332a4df893a46564a884f96ea089589596e3147b83f11e52c5791323e286978505352fc668b52cc2bc35cc90d22b44d8752b228c828e113e3dc6285f9592ae5385f9621ee5985796e18a3e87b9a626a2a2a0a0e28247ccd36d6f)))
(k 9 27 0x4ac9f4e43845899a39c3b8bb26a0392d50310321426cc50990bf36c5a9032825685f8d72c233435cd32ae51c2b4e723e1fc2652f0e2504a90ad54490827cb512a4cc34cdb0d3504648699321b65b82dca913e738a78629327b85b89f54427cc30c91522c42b4cd40c32458a42186518311625f8791071862845a92e18617e2b47387f41c9f1871423b873a5a9a9210ee4aca09af2be5f45e92d56c39d4f0b526c2d54315544cb584f9212dc664a90e72ec4cc2dc9936c2be3f8cd2761dc4a85e93e4bc5d8bf3dc292839a6a98e62bc5985488faba1192b2bca82614265552262768393d2724c4b592d15e3dc318931ae41c9ca761dccc98b27a4b49892352425e6da66246a789694929e3344a8e158448c2a53341420a2c46da6690841549242574708d30db2fc598ad2b22849f0b789f1328f8469274bc9997d16e41c48561282618a08a29c22843a8b127648d0302fd494ec2887525a48c514b116e5f4b092f2d448427a738b54bc4296b2ee2aa9392d1766041668996e0f74b54326634cb28a129236c81881881a5e25e6d8a91ee2665b8549a649d07073a06a7aa64782fd570d35e41cc4c84995234c114f70ee2566d883abea28af10723c39d4709d94f0ad4ad452aac78d712b49c10e9a89a8e62a42585d8ad26a4acab91d36cb594747c25421c1cd452a4448b51352445087511e13224cba8c31ae49c9e85e15258850ab26942588f8bf11255c518971222bc998d71766d9475242a42fc7312e28c34c8f2a216e6b82547330c2dcdb1452ec57a421071cc31e3c8db5142c4671335d46b83fa8e4b4a789315e818b79272a65986da4620e2fc9988ea4e694af84529653c29e83aa624e23d8f0a916e9085691a1c2918a9a0a18aa38b31aeb084f8b12062f2254c515e18a6d883817ec3897514438d310723c21d272463c9470661247381e44c9475148e98b3328f82dc8f5d4579522cc570f72f4a7)))))
(br 115
(br 131
(br 85
(k 8 22 0xb79591b65f854c912b2618d716e284629b718b2f43f8970b525a5d8164d11392f4244a397e5f45d46d8fe24c6286d9762d46703126e428a90a95ac548bf10e818a3826206a885eab61422f44d4a918c51d4918f1423153717d5644a85493203e962689260c65b8852bc1c22b46d8bd19c5097530e2145b9530b50c45d87f23e5bc548ee0672f4688bf25a4f84c8b116aa282347d07d1844d56d2be54ca295910a29c8ea4236d9516e6b42dd3508a1a2be8591422243488d20a0fa6b85896a11a5d8ba9c225eac8ba98607d344348c50b2224468b720a25868848a3e568829212149d)
(k 9 30 0x1c22dc3f8db12a3c8a92421c4a091910a524ca84ca3a4ec2ed050d20a920acc8626c42a88d2b20648db15cbf0ee1f4264c50bf2ec5b8ad0439a25a82ba422a25245a4e120a4d4344c92324a83e9520c529caba9e285370a911f2b4970568f2384a09590aa3446186761c2a217629d351e41f84cab2152828428a343c5b83c83a9a26d8588c94b454c68a9e176a091f0fe20a16e9a87d27c1a296a3a14615554cc317e2ec658b718a61c968aa12a36c2f8ce0871e4524658d12642425948189f1423c8d12b24283d07916238831085154a084caa26c434454a72a28e62b228c898672de52ca298712e064a3240c4694653c5087128a1fc3389b18a2142c4bf15235c504b74bc40cb509528a8f8338792769992d23c0714d48c8c51c26749c8851329b8b7256324b5864ace5644989f2bc30ca08caa6a4ac9e87d14e2d42c54925a1591a715e4bcc91220926d986654a48890ee27c54864828cc90b1464e1292224548b7ada06ac4864889654489a20ea1242c4a915e2844494932a092108c51f416e648e11a4344908492324f43852f25a36d835d462436cc34144149b85b9c25649690a09f34465905176244588b689b85ba5e244499051b6359472561b4c314e47c5a8a12b416ebe8be856af29a864a6e232a08a99372a44d55910a23e2ae429c23153b0e1105142464ad2fa565450b10692a4488588ea1845a8892b2388c491a0a936c4acc926629e5458111a47c3148523252454470ade15e9b899a0a28a36cb725a4c93a16a2ec549490e1554bd))
(br 151
(br 76
(k 9 29 0x6483156715247459cc92f649ca284993a3dcc7123704c68a32ce5fc1dcc744c44c498ea5145c51d2fa3dc51d4b1864ec59d3303b9462bc588ad166514bfad613728d2302c926ca8638ab152bd9270f70a34b43c89d1225b4aa83f246654beaa6688464b398eac8598ac96731c1466887f2b2488970d11e431ca90ce2e85989698e19cbd0b398e3dc6596e0c754c7b8bd1864dc6591f13a19c730b11665ac5a8c517a30d0f059936468618a99453249c8a8a822542bca91452a61f5370c917e23eb6864ab228c5b8b1186bd88c9371195b4489a218e5e8b897f23e65c9c9375540af3243fa2625c5b848a3e0ee638c50af2fc8785697ab39b613a4dc688c731a0e69c86189d5141b468aea19605e638bf15ea78a985c43b514e498d2325d45456d61d2b05487959ccb8bfa9e28e9b8a79622b23f8caa56192a89530b128c4dc6b09b8fe6189b91a26e2a4aa9b60e131cb50b318e5e88e9370d644c9594f2fc3249c9750bd5644a8a931503)
(k 9 26 0xbf1921622a4248439662545f8930e12145e8973441fcbb0792d42fc652b21030c61dd751b65f45e9860c31664e92d16a505890e12622c48292126a36c9d87d0ca5b4ac8a11262346b8bb13730d3903e97a384938952065e430d5909d12c498d72322a46d956564c33125f4b297b0c35c447d7f2a6186ad88f95244c4d8649ae192a78619051f42245098e2be40d410628fa5c450959189325670a92d44dc188c9127624b286da72162a28851226882a4d115e28c2c4ab1670f754c5a8af13a5986398a2342fcc30b368448c598c340c40d593848f2561124645a5332f20d2ac9890a797a9c89c9891c25a8638bd1c4644790e62262fcc48d72a42426b9622261ccc90bd0ee468ad9132cc4d46489d1622a43988f17e4ec2a447a4626c7ba8218a8789989c9122fc4d9192b25e4a992b36c0ba3c9710d228c308771423242bcc71122ea12e958922345a832535624a289b91e1149093930cb703d831962688324a29a2474ac96628a9589998e18e1524e8e127628d4f0598fa18c639751ee4ac731130c72cc918a314c162514d118a14c274c70c24ed411351392c4b516f09d1195f4d128a4e4c308c9a211a344488a330c9c94f16aa888ea5a0aa5e99618e18e4b43c94f14240c57a6659c4688f16213523a99992266a28bb13532c26a8293a09559cb696b2f62a45d97912636c2ed1f20632c4d8a32621b89a89d20a9b893aa60c74d49b8c913736c8789aa0632cc308732a9589a8611965ecb39032561d4468bc9863284e8c731213a515351196543242106d28c464650754e4214a90ba28a8e8ab1222f4d10892d4ad))
(br 156
(k 9 28 0x6386194f20626a1860398e2ec910c314e4ccbd1352925e4969512ca225810aa0fb2a4a8a621d44cc6194211e2ca7b9623444d56d0a90c72ac568b10b14ac59863a062826d9490c514f3dcbd14125aa3863ab231c688a12daba94918a6f4da8e111a6ac4dd2b25a33827d4128e0ba628a10f72f4850aca825f4a992b4344b45aca92464653b11307da567b93328e43d0512d153384ac9031425f48792b20a4cc256524589ee19c46a46cc8b78c712b5fc7d863ab20c2a38ab12b23431cbd0d124c8695e12d54cbe92b09148c2448f332524168db0825642f50d2da156568a120a31424aa24c84c9415141324ed650bf4ac908db1661a4a29591424146290d10a35c5d9351e431c504a393b0e22252d0f219c958a2ab2544588bea1a524688245512f45493d26a5a855883096564508b10d626c5e4bf12629c3845a85f97a918a99661034dcbf986103384988b32b2484a991e1666d889a0a2465d896a7608f3445d8c314948ca395b15e878264ab3ec5249a8db28e19c3c96d25a4651f0179621c4504bd2b260cbc93111326c4692126e2b228446aa22b25f45489b2650d0b135ca30508509c26381d26643c9d87d0aa22446822a560e622415d371564349597a15e1c2638621892f52109f1e41464c9b62b42f4498c31f65e4a28c511a2b5350db15e4345f96215a284b30f724629c8793b1b635c988bb0f22d45f89da563eca29525b82f49aad644c4d4d12f23eca7861a564cc4349aa825944385e92b23e638688391629684792606731d051c21672a43490d23e2641524359951c478c72824ed450c748ccb)
(k 9 29 0x28a1f62cc628bf2744acb50bf1121eca90bf14e314db0b314e1cc4d93e13636c7d89f2ec27c5994535c1195bcbe93aa784e89b2ce48c3d84e8db0732a4ad97e26a5196f4dc36c4c8c31374d435c9f1922265496f2bc3244b90f0f653c578a90fb5a4bd02751324e43d5315227c6b8c915948c828af16a4785e8a89324b4a29552b64dc3a93114238448c9693111abc8bb00bc896247d0db1a4384a911324e544599790f26b82f8d73ec505694342144782a92a1ccac8ad0f61c4264891413ec2853d1b62465e8448d613e1f64da3a1f69a8568a113a8287d89995e13a4789f27a2f4c907b0e624c7d95211e3dcb331c152324a08be9c2242a287511a5649d1b108f9a21f4b38c32743aa6a484a095125a1143693110a29c9f0f71334eca918a30c899651222d4ac91e11e275050d10ee5d4cc9472b259cbf91d2624b49e9230d12464752152423c8c95b23e4c4908871831212749e9332ce9d92d1ee4148e9662424c4a790f13511f4eca927a1667b92d11f4cc8e8e62f451c4c8f70d14d4a49592422ce918a591e2e627c6184f9625bc9097f2ce9d8265272cc27c4c85317a2ccbc96929215461a3e868a394f23ec589388994f28e2845d945384988598ce5245253509193aac88f97a1a28e8688aa22649ca3a6629e23d050611a2908a093d26a7b98e02a52b61c2d4d127630d451352ccba8f713326a48c95853d2b1864ccbf8a31ee1153b03849f4d56f12b2765f8beb061223448990e08a4784f8a226a26a4f8ea23215295a0a26649d4927424649d470a34ec3154113b2cc505350a75a4a486892b2922922646893e288bc8599324ac7512311ac1a1a08f41444c9f0d621c2744f97e0ce8e84188f3ec51cf731c1321a50d2b21467b8a90fb1a22a94f1925e85050d2322248e935162324a4a5a26628293893a6a52431d5917a514868f713543c8e85fa8ec5aae658ab))))
(br 130
(br 125
(k 8 26 0x4ac4acc91621ec50c93a7632c2dd3511e4e42c9491261b56f12e26ca489314e4dca28a3a364e471864976152698cd13b32c34c8f3dc2849a9ae15235c9391b11e4847b9491dc2c5530d72362b4669560a299235d3b14f24e6586595e1925d858a9254c5593e09d32d610b3a4662416517d2311b2ae8988995e23a718579a65b8a789b15e25d83099a9e5584acf727c46d77032d5d13e264b723c3255315713532d611ae244c715f26e59857d2b1394844ed5d1962c24d4958a10ee4f8932a6524c30af83b0926a4ac94f48c9d850d37099262324e329e6a4ac95b142154249692dc6b87315630ca994724e32cbd)
(br 97
(k 9 26 0x2bcbf4bc2fc4e8c74ac4c45095a26ead85792e25e26ea2895a46484ae96e14555d5f0c72562b49a94e2566d857863a5e5748f0db0db2bc5ad491462b436cbd0db23c499532b68d827d2b296658b596f17a6aca597312b2bcb309592a5fc478bd15e564a48b31b64d4b586d8bd2d6919391a69d89189796e54ca488f50c52448c568db31cb99392565b4a9891a424d4a18cb1a627d331371350c657c3f8b32d65849792304f99690937274544269612be63c9b91e2ac5e91b04e97ea985b9422ae2dcc749c2bc50cad15128ca285693a18cbb92712b15e9b89713b2fc2842bd2b2dc2c48f0498e31614845080f2921749c8bd27c5e4651462c2578a193b2725243d94b15e3187314323cb59962424ac4e9352c2524af897aa616e9c9661662729b96b36c15a908bd1434acd343c1922dc9508717c5589715a3493232c518952a613448a6a0d650cc923a286909551422f49f0bd2765f8718bd15629cbf8b72d657cb793717eba84983849f4ec97aa225e15a9a92b1dc524499a624e2c2a191e2568d89082247713e9a862ab213e13eb093a2869591b12613a6488f2bc0ce5089315e5241f5351a611e9392f0af2f44d49131c2b44987b11b28c4eca708d94e24c908a32de43c8f0a715a2d86297e12e5b84d53b1dc2fcbd36d07)
(br 83
(k 9 28 0x2dc718910f25146689d11e2ec7082dce131450cb29a617ea989195e2c22bc9308f2cc2725f9b64e45e9522dca78a10fe16e878c50ad244314579c217a4dc9913924c4f85687713e6989c9661372b49199a152274bf3dc27417e5ba6e4ad4709d0f2998509352c21a44287717e2f52704496e6b87096e54a462b41f477142314578bf2664e8a30e61524985910e1b45988f1ee38c6b94917a65832c5e9351c13dc9e8cd0ea2b4a789148c9589d1ae49c50832d5727cc712716b43c5195f06954c5689515348c2dca115e2f46b9471471ae2fc4ecb74dc4ccb59265882dc7f07b1b60f6ae97e0fea984aca98769382f93a0d2bc86d9662465786d9ae0a91ed4f0699b62dc8f09b89923a5dc3b95708f59c5e9b615c658cd24e1d4718d31362cc488a131c31c479268d813746c9931c5992111b36c5b8bd1ae11e5d89f2ac27c5782761da365e89d9c657c5d8709a627624c9513331c2546387f13e24c4795610a2f4334a914232c498aa9a64644796e10a17c9d8ab11a25c3e8ad2862ec5b9651462be2187f07f2f44989f36d07)
(br 76
(k 9 32 0x475070cb26644c32d0712228aa489517e1192a261cb7a76584b590f22657ca789324634d810bf1642a5370d29a81d91e1ee2fd1b05b93e41c27cc914920e5483597e16e2fc8ea66958594a497e23c348931c62c5530a90a92fc5b98a0853dc578d31925582866593a2fc2c95318a46c648a297d28e5ac918ad2a63146491926e46ca92ca282588ce95655447a4e0548c90af59c4d91d674cb17e2c4498950b23144d5530af1a4479512aa1b45593b2ca9785794214224c3250f1352dc1469aa5e2925796615e1a64eca08a096e8d93504aa363d83f92626a9785f8d30934bc9d87d54c2448ea4615e4bc6909b8fe398338af19634d0f0d327c2cd5909a95e34c4d90f2b21524e42c957236284a987b48c2a4bf14f27c4bd332ba1a6658a993b17e518578a0a5e838699231524ec930a31522565796e7197a0c52cc4ed0713720e5589d96e16eab86495a0893249f0c92bc2149c9651372bc5b8a0a765f85b89c95e998a39072b21a47b90f107124bd36c23c8387d1562be508ad166565072725d42b87b10e44caf8910e24645f9351662b46289197a27c41c47896338579b65744bc57a5611e658c38465671394bcaf20e4d4ac94505f574b716b16b41c27d352322b45991d256698699390ad2d691907166474a081f56b4bcf712316b41c2ad370f72fc4dd7315a2ccac95509f4cc3152b226a981041d9960765788f12f3dc499c12a6324ac9730662ae6d9490b22fc26ea49562cc32cad27411e104699652e62a42c92b15a2fccb17a3245589114293836c4784897e38c3b95211e2fce118a0e21523b87d2f42a4cb0c526c2ba439421b6504ad12f2cc356a785095e558b28705395dc32d4512a12615d5d28212a8e85946336cb746cc7)
(br 62
(k 9 29 0x36c5ac6d93b28e3dca909116e13741ca918a19670854a4e9a84d4a915e2445e94615f13e83aa61528d89d88caae34c6b8af1962444988923c4dc449350cb5ccb088da32314a9ae205b9526399a1ee2768396220e4747b89f1374d4658b1262a492726e0e4b704e95283893122314314658d210c588a117a15431c671ae54448455a92093215190839432a4448d70692ec5e85e956314598b11967b86b8c518e49c958bd46c38c9192120e4ac9a8bd2762cca188d1125242dc919962ac27441c8d85f2a4309b61b632c71153314224d712450c4f84fa0e2f45b8a128c28c838b711a2f48d8610e2b085d8bd1562c46b85496e112b089f08523c46c2c8892c251842a321424d48c8891963142f44e8cb18a24c508d2235070890c7196548e11662ac6d8d7176152628923f84aca913e20e6d8c51892f42a8448ce0e22c42a4b734ccc9510855242dd6143d5d1071390b20fe548af0a95a48797a234498b493a15213e6589d2c42bc4989f24248c8d89d2243dc508af1222244e8d728c12d792321626681eca917a244c506a4ab224a296d3025e44a8c72321c4628cd58414213e5498e7085549094126e5ac9d92b2a455c9ca6a1c26682d96235c628184a92540ae5485491244c309810a25e85493517a878578bd584b70a49520a92dc9c9212a6524488af24624cc72c247a9e24226a196ba871a4228cb09652dc6b8952922c26695318a3c8a385489a9c2152638a12dc244bd1211cc232919c62342bc9329254c53cab063a8e5549d957282574a988d0f618e2f94946c2a48f11b2c42ba5b88911a2c44e52b24250ca99192929b826aa395e1d4c085f2ae274658cd1762842d25ea5e0e21ec3396213ea492b0ab38415e5598e17a2c469aa61c62f53b11e2d63844989b282234448a112e2c49589f26e5ba0e15e31cab89136d33)
(k 9 24 0x7b46c5e8a12926393928632c908b6a5e18e9a89793b2b62ec3caa62925984e4b74ac4d4959212a65cc428b315650c2dccb0672fd27032cc751ca19a631e17a31d3533a17a9785eaba18e658b5ae655c2bd3b13b5242aca592f54c1563b93b0c650c3b0af4ad07036d3716e8d857c8c93918a36c4885146cc70c9126334524a127224434a461534e4e113911d31d2b15711b4dc7099919a5246293a25e55c8f0db15e3c89ba860bd4bccb0ab9352564e8bf49c4e47088d0f2224a19a615e0974d4c72a60d28d8790a934c31c9c9c211a2f53b08f16e4aa0e5e86d15e3346287518e27446893b122149c85495a1672dccb02759d2ba548e210e2744795f12648868cab1c28d85ea760d22449c8b71c220e8c94b1374ec244f70b75144eccd149474988478bf26e3dd570d315746d3336c2fc1fcaaa0e274ab85f0db23c70851a76152a184b8c7286568930c7335530558c74d4478e119a32cb293b4bd411848789f))))))
(br 112
(br 151
(br 104
(k 9 32 0x27c5f82595e55c50ccb0f7174c48658c30cb21c4485d31c4b4a29392aa50c9b89d47c2cc25ca899613421c5b1796d4ab99f12a17e0ec719452ae43ca993707e3b8cf89728ca38518b317932cc30752ae12c8c8422ea2a87187728a9c8658ba1324e52d0a32244b4ab09925a62c309a926e59465a3e9a84ea3623c2642c4548f716a2ec5784c9669a84c92a26c4d48909d1565191b31223c1612bc891562ce51855107474a293723649c41cf71034ec21cb323e19a264c712c24431c890f72a42acb112a51c5a8619460c42acb323608f28c551756b02297632c2e8951472d43a8bf21427a9c85782e8752643c8265352a25549d236ce84d5392a4156ce8bb1ee2c4264af2da2a49e93522410ea08cb2320baaa8578ea4284c91d26a96a460ba0925185910a48c658972365a4bd0428438bf174bcaaa46c2ed2d15e2cc368c312d2ac3a82e8ab25a2a5750a31c61243a8b32a65445591b3125e83a9892540c74b427555312b88491525d421446d2d0eaa09192646253d13d4aca285e8b38990af2a43c91966428657aa204a4498928a1342649513751c2644484d1522f4c495615638c5d84d0c2618478eab285d4892da2cc5d89f2aa31c5493d1c65151d03b8491e45f8950c22cc3aa6a648af48c9d9930d61fc18657a364cc654852c22444dca913315c5e85f92e152a988f9662ec2cca311f5142cc8f9ee26e47d3513623e28d7b11f15e2f543047a3e4f8c593b2f25b44f98912e1acbf945186878a191f2661fca98bb40c48c598a19469584e91b44c2bc2bc7725a51c3e89f22625c5e9562a616230d032c22142acbd41cdb)
(br 97
(k 8 26 0x9938cb71766548381e52b54cbd97525a1243394728a27438c5649913a5545d8a32d64f8ab12e1463d85789d2be2ac3d89723e48d1b11e2e255c5e91f15e6384e92d0da2bc3c99233223c62c9719a2444ac9d176256a992d2865ec8388d97a0ee41ca336c26e47d1b0b74acbd8d6a4e31c5e96626e27c9595318e2664ec2d5532be4dd071374f443d6116b2cc41cbd40c11c8f9270ee2dc839ad17e38c8d8bd32c6542bd0727a49ca98c711f2ac47cbf0ee5942fca31192242bcb50af56431cb707723e5146393755c2c447c9d1469681e49f15e28c599390ee38ccb0891965145b8bf1662546384a9c66480dd612f4274ac91f0ee2fc648b517a268638772ed35)
(k 9 29 0xc715e4e44889b0af2a41751b0af2cc2f4548bf1073dc5b94632c5545157131431c7b99a08559c9d1394d413a548428b390331a28c46d2311a2f4a90db2241c8668921b4584f75040fe5e8a91ee43ca98ba13a2a4950a91643dd2b0b11e45d4bd2ae47cb88cb0f2548950a2244a98610b21a4588891662ecb69510bb29e282659572a243c96ac2315350bb1b61b64d57146414144d47276554b598d11e54c335a12da6d4bc92b0b74c49191b3129c8fa02f17a4ec4d96e2d23f855a3e10a5f89f12332c554af2720c2818818bd41c1526d8c723e2bc8196613a31cc92b21031964e8b11763142dc7923e2f4ac8c917e4b457a6a0af23e8393b0c740c3185d0f248cb886388192e658659660d62bc6725a46c2dc578b328647cdb14d3304795215e5584ba6650c3989d8c638c2bc9b0a927c488578a928c152ab8af2cc324b70af4b446c969621b64e85984aa6a47cc511f152a78274db1a45085f8c54ac192838af0d618c438e32aa1e4488a9166584478b121e8180fa1e4b715e9a85793511e48ce314228a588c517e23e598548b213a9692b236658284ab13e0c2898871c61564e89103e8765482e99609b2bd5503e9525b847c774d44d4c51350762dcb30c50da2a4214af0c65f85791b1554e47b92a1522fc0a5a729e514ac8951424782dcb3a825b4b294523a244319552b22849731c99001cac8af13640cc72644885648193246491b5a0724a9471621ee55889a360c72652b20e13267c578972629a84d4c528c244bb09525609a9a92d0625b89a83593111e46c4397e3c83c99a0a311ed393b2064e448d1b2a44e454959634132628c717e2acb3061136152428970da2bca88750a92fc4892311b0e4664a112a272ac8b32f4b5)))
(br 145
(k 9 30 0x14157c479591621e45f95125a30c8789d192a9932154d68548584af28c5f8579864ec5585792657cd12e20a318638c28cbf4e53510f57411359d3921ea38648bb21e2fc3f8ab0c531c4e87d36c3dc5f97a12a86847a4e53c57c59caf1434ac1129b91e4344e50f14153c5f9271271462fc3b93d17a9d89c95226e43c9a85497e21a43c5a8ee26a2f83ba4e05e57cc71592ba49d4f0bf1525e83dce321e2566d95e23a26aac8af272272c492a15e2fcaa93921e36cc314325643d470772724d47ba32ab96e1922dc2544b4af27a57cc713715e38cbd19916a1e45b8c312a51c468b118a1929684ca1a6242826895209a9e8bd2fc2f25f8f754c1921a2a89992c29b96d27a51ca98c70c92f44192d15357c3f9b61ee575190b3ac257d3946c2650309318e14f2743f96e324438869792fc2dd430c72f49c85b85497e0f2538cd1a221c498c325626ce30c346c554a091b14663c5f93b2a24b49e88d1864e43f91e21a1ed030a317e30c5b8b11924f44e4872bccb05e8c228e25861a1a24c26e819350aa36ca39191a226ed585faf62f495a726551f)
(br 142
(k 8 22 0x9d8b709598e59d4719265857a6e5bc4ad5f0e628ca98bc9ee38c558af8a895e256619410af36c5a8b31a21922a651d6716e4c45993b1b616eb897e8d84ac4fa8e2cc538a32f649cbc93550c265030c7312664a18b331e5e4649772768f9922ac59ca90fa17eb48b38e6256508c50ab9322841097f10abc8e314146c4d4af3121322fc5458f2562845785fa8a28a4291b4ec4ac2bd3550c1269a86397a40c8d89aa56af8819512c26648994328251c6d8d15545e493ade28250c6495f2aa52cb49451425ed371552ce50c5086114e9e8a39531414dc344bd0bd29c5152b1415a45e50317936c49d8905494e9e8fe26a5ac6394b2d236ca292b1794ecc495547d07)
(br 157
(k 9 24 0x10d17a112c296e2828f869a8e13a2f4670bd13a618558f6181224b2ab246420e46c658bb504c911b04e992659a240c2dc46d0723e21a6583d97a40d6b0b72d441c312838b634ca191b1922d441c5a88d126244869035049988791b6c42dcaf96653c236ce93547c324618b332c152c486d9927b8ba11941c698a915146ca58f70c332446d4308f5bc2dd6b16a47d370be99243caa9a128e4d43e8a716a16e36c8693125a0fca185ea1e23c8d84f9962cc818936240925bc6d8f76249a8b315638c8dad62d6504554bf4dca79462bcbcaaeab9b62f45a89f1a2324469332062bc50d0f28e52c26e9688d26223c4f89b9432627b9550a9192879032325187b9562364985389890d50c718a195e52c999035ac2fc498b72665148d94b32c46c624db47c54c5955d15e254d68a716a1b6574d1119684818a12568388691920636ca98a331e324a093320eac90a19660c7b89a98629e26ac18f715221e86a861965f8939c616e4782dcc315b14e9a8f71c62bd6b0a1a4e3d82fd2b1a2968a89434dc0d229d2714257c518af2cc23486a3e11e5ac7b9262ac2867b9b616e9982dca89571466d94f1471dc515831521927b85e58134451d2d0689ee3187ba4e2ce53d5346c1866d84e9963244d4c50db1869b89b92215647cbf10a312958688852aa2fc659462d454c7b92a2a24cc8f88f2aa1b4a09592bc2ac619c617e26aa29411b647cec955342624958692a450c8f8af12a544b3a36285070538c313e2a238caf15f4dcc4a0e2b29588f1664b503264344698bf17a0f741d532661868f834d1f2a623c8c8c328e4cc838cb5149584f88f21e8184cc6193123256c5f956d292d05195e4cc5b8d32de2f4958bf0b6718a38f717e54c5b8531426951b0a72cd39)
(br 154
(k 9 24 0x12d1cc4e90d0c52dca70c31ec29cbd2b61327189c9060b74e51316625a1468794f0b718e498a78fe1ec51463b1e21eb782f51357c57caf0b736cf705496e5f93d05ba1e53c514f710f27236c7ba5630c7705b8db16644cafa861dc5ea6e04fa26a1aea28e6ac2fcc347c2dc2bd1f4cc15228c8fa724f44b93740c6a4999591522f44ba4e24e51d271991f49996e24e6194b16218621ea392b33a1ac9990312c56c504b75d416e27d6b1ec13e4e90e24e21abaa3e2064345d0e624e71844ca916e638a38a3b569c8a3a862062c42e88703c9864c9130e653c5f8a92824e4a305b94743cbb95b2961745997526647c931274f4cb07ba3e1320f67b96f44c314a32ac464819862c44a8d10b2244698c7103224348a91031742661a8ab2a238caf8a324c5f83e97a51d7507194530ccb11917a544bc8c32862bcb28550c22d4b70578d32a4112ac95f12a36cc32ce2ac266579652b25b8bf040d791e4c50b718a14c61a3217e2e83c8a1986314b509d0c7314910ab316314a18e315e5e8126ab9522bcd158431636ce195b34e55ca196f5d46594747c18e21e62ae627c618b71615946a4af11f2fc688638a31866586a4c719630c5896540c54c210db0db31c618a297e17ed388f8bf126b28b70bf2bc2fc61996bc82e8b508fb3a3e8bf0ceaf2688c550414e4e8ae9522dcb28a399630c588d20c71f5570b518a30c6d8b71622fc6586195e8c86180ab322c4891790bf314a1844a3e1742c8951531b493ab24c83b83b9a6356578bf17530c34cdb0c32444ad6f03f97a2bca31ab38c38c698c32de2f42ad8f16e2fd5307715e53cc74e41aca18bf16e2bc1b4a919615e8f8368c21546280d64c95927a31caf1521965b8ab0aa1843488912a4e8bd32507)
(k 9 24 0x14754cac8c92f68995f1134cc9e93126e2f46192711f17e31c988c30fa2f4db2ba18e2ae25a2a6ab8b115657c8f49ca787f17a2fc6d89ba7213249c989393dc4649315e5b83dc5fd1f26e214bd8bb16a2f436cbf2d29c96126630c9e95d08749cd112d1ee4cd710b74344349393121a3442585d0ce4b449a8e5dc9c8bd23e16e4398e2ee478a384f98e5f8b315e24e6199613d31c4b4f726228e9983b854a3e1b615e2f90a9b8578f72cc31c688cd27a166968630ee32c5198626e26e639311c64f4658bf15e5b94f1471312fd2715f1b655c7b8c52862ccb48a397e2866894f0db47cbd27216629e638988b32f29385ba865fc1fd730c711e498499a24cc618b99b6a98bc85f9450b757d372a253c47d2d19d4c4c49614351b08f89c9a225cb089d1924c84f8c732d031130bfa8e1a6a98bf4cc4ccc30c350c2bcb70b757cc48db15717a6244995329e1269c8cb46ca88999574f41561f41e8b50d22c44689135663cbd0c727c4c8d109732c6184faae13aaca4e28e57cb592747d07))))))
(br 109
(br 151
(br 104
(k 7 18 0x23cce851aa625a559621d423cad27220eb088e94146c2ad3510a2365e85584491e46c5e93223a2725e8990bd1328d88f24423cb890f15646ca099a2060da2a4990ee5842891d10a2ad450b896228c2c8790ea12d69c918650ea18c5595f0a29a8b8ad226c2a88909a2149d0991762bc8397512e2da209891452b48e8168f712e23ca30ad1541c51b0892f4c9)
(br 97
(k 7 23 0x7315a1944f85d98e28c5b9452b21766284c91e4496d37a244a29313521443a97109916eac896b3269c2653b2d22549093a0af2651919a19d0fe28c628b7264b291b19a3c85e85b95a3151d16f25a52c9191b1464cca39570fe26e57856a5624c26e5fa3e23ea18b299517e2dc9da0e1465e9620552b419a47a321126387915e27457c8caea2e28d8ba98a2324c85795f1fcc9)
(k 9 25 0x7b95225ac496110a1c41a4890b31f41842d0a9192cc85f8c615a4885157c3e8b4a865445857b0220c6169d105795246d9907d4c41f449166324bd0bd2365449d8cd13a2142885d0c45f5190b3a0e464b10a90d21f48c88c9624c48d8ad0dc1362fca92322c41f50710a14c8d88a0bd1f4648b215f51423c64847912aa92d27a332b09430ad0bd5048e95518a1f4bea062fa8c82ea47ae24f4968bd28a50c569192ce588b090333a2c48c88511440c5eaa623e90a660beaa257c5457b0821541b99908a5148c95519a2c5414e431c9dab21123245b94b2864dc9883e8448912bca91622ce44d330f22725b49e8912a6282ca93157c50c751071144cd192b29a8be84ec1c4a95047b9390b23087d143474288469221564ed7b0c9254a992106111f4cd350af19246c8c8bb5943255915526a5649c87d16e474755e42bc87862d412dc44c23c5493518a5c42acac89144c25c3b91b1f5411134dc41d5525609254c9b0ea63840c9b98e47c65cc5256bb8839372a69d8489351526644a88509b2f48d9712fc282568852722a54512d26ab689a8f218e2a20c8a313a2a49b87925a396ce92b2325b46742d3241224789b25a24cd387506314140c919532265f95510a1526285685687f33e1688d10a26cc90ad2aa2cc358d2122c68a306392e3e89aab21525b83493532e5449d9551665b44d4bf2b21f5890c92543251b5e451423cc717f47ca188d2a66542747d12228c51cc50c72dcac8b107728e26ca88a32f413ecf96617a54cb6a361562b4548f7296152a98a328627c5b8b115f2e224c5193a2268d85b96643d895ac99)))
(br 142
(k 7 16 0x16e09da865ba6e5790328a2fc558f728631469a6e16e29cd71372c46495106b95e314a88bf5045b55312b0b72bcf707f16e61a361ee4f83a93b47c2b4d13146189115213b2fc589a25e44ec3994327c6385149f1f41126895612e2f45187f1563344297918e648688c22ca30c1fcd15bc27c6391b17a2069e93b2ae4dc61ad618a34cac96b0fa504bd9892da60c8d95163c27c53858a8a1a6618559a25d45056f47d07)
(br 145
(k 8 26 0x1351192bd431416245398f13e5243f89b841875085234589468f835d37324a98a085049916e15a3a93d50cb887f17629c998d731c265590a085d9922dc5885baa65641a57d14131d433dc5f90f0b790d50caf8538bf4d4468d731e43c68ac22ac106435432f4122a08b10c75cd1f44c318790ea4893b141624689812642f4c32da23e44d350bd15631ca709126a99863afa154504b70dea826a4af96d31247d4718135c2b4a099a3824f4a98f75641a2398c32b2878a18a3a3e4dc6b8a728d391331413dc24417eb7a8255cd299728657c314c91463dc53a6e1372bc9e87f17e588a3857a6e282ae87f2862fc999ae5b51b)
(br 154
(k 9 26 0x10d1390a32f41548687d34429ca2941262574c516b30c514bb19213e4349d47c28d7d16f54c4b8a3830a3e2ec4b95322617a17a54c69932314548f74e415f50c7b95a9589c9310aa114618672ae2443e86b3564f98e1ee2cc8987ba72b082249c8b12ae1e46193b51c3b8a72dc27616b3dca312e5f4899530af2dd430ee4ac81a6e0b30a343430caf22651c4394512b2dc47c574e44b95d0fa2749ba1e0a2a3e54cad18e434648d101e4911a62a45ba72272a29132a62ac245471395849913a4dcbf07512d2725b8c935c6540faca86b8ea818afb561562ae5f9594ecd113a5843c85d18a2dc558a90fa2444d0a3a06a283c8c90c234a6e89b061f45b96b1a274c558a70b634c7b9470f76fd530d70be9e8be9462060e24e8990b615c5591a1323242be81b3e3f8af8a91a2156568c7176498a08c314e514468bf1463441a2afaa64dc969622b2b784ecbb1a65149b8c718a2dc568ee14328ea095914e3446193b0914dcbd0ca9326ac514b594331cc1830ade2de958c9b4e28a438c597a6a4b3895aa21a62748d1991dc5acc1956103515470b11529d8a347c21c4ec5896e2fc13a5f9a73061dcb58931a628d1f04f97e2c896ace27647c6897635c2dcaf8bb1522c4c513718a2f24e98b23e5bcac8691ae648bd43d07)
(k 8 26 0x2dc9ba1e16e7b8a2a3e5e46882f50d16e21aa189f159274344ab16523ca305b9625f823ca29372f22ad652b43dcb11261a48c8ab2ce272b78628772644398747c418b317e514be95325a55d4114114664829d1f35c4353315940c2fc53853851a6e6244e85f8c52ae2746712e3dcb104b97e648168b299223e5890d2bc5e5391370c92628f8692663888f8c91a24286486294e6b89e8af0ee2fc9c97926635cb7061ade1eeb98b30ab0772bc2f4d12665146688c98634c2bdb71062cc1a2b997e16f2fd8714335d1f0f713d50cb992e1ae2baa1aae1554dcb75042bc08d23cbc96e9b89994135cb988cabe5fd7d2a68d8a891f15a5943988f1564e43e941232119594a889d11a9b8bd15f14947c504a906923c6296d28a33415cd115f5f4235671651f423ca08d717e588a88bd2be50c58aa617e30cb296e2ca53a361924dc5e8b14b507)))))
(br 142
(br 97
(k 9 23 0x5e89a84a96e164a48791464ecc19592e2484558359a25785251b49c15a3f96624e524ac987306624ba8b73164cd1b51c2386b15a4c43192126a2ccbf06897e38ccb09386d19aa18a32e2514488792761cc558bf1964f831d4926a25cac8a317e1e43d87731e5c4a2a3e40c624638971564dc2bcb716a3145f4a134212a5889b8b22cc38ccb0a3344344a9a360eabc840cc714225c6282b53b2dc8f8af0e332c2dd1b32447c65ab23120e3624ad2b232c5593716e5e56108d1032ac4dce32862be6382fcb52dc69d5916618e40ca10a146c9688d9431a29385598a1c631c3992d2be1ac6593723e2fc938c52f4994bc21c3985193e13e718585512ac0fd3706731c27c27d274b41554903c92e4c82248184caa64f8a1a924ac2ec2e89698e28d270871463c9470731566493718c31c39afe08e25c6493718e2c4b70468d649c558b72fc0ca4c98a25eb78d32360d34dc31d4314327cab97317d4eca3863a562568d89aa06314af0c70894d4645451355bc3c93b1454ac314c947d07)
(br 94
(k 9 26 0x9a92f15e25e5497517e47c5d4c92622cc0922ac9d8a116e8391f1072bc979234dc12c498b717e484518a9292324538fb2762cc42b122c22466895a092ac84487f1525247306490725e5241cc5797329234c8f90e48d3726403196ecc85799254c698b34dc548a72464ec9391f1ae544c495950c1a22d4979591664c4ab14e4cc5b8fb0f7264ab94327c65a8644c838551a619641c7f26e20eaf8998c21f63592117f3dc50c83a3e0ceb484a9331ee3ecc91075bc2645b8c955c16e312559ee32ca909194750c20ea192b1373ec565712425b8ab2bc59cc78b392d32c911072be4ccbf16702f1325b9950555616247d3521a49394b2ea2a46484ba664c49096904ca5a5d4b493332c4ccb495a97827cb715a41c228a70fa0d4308691d4132ac9492d21f44bcb514e1967d942638308b51a260c818a1a7652c558fb16f2a689857b1e4ac9985ba462469389399616b26e4c94324e2dc998692420b550c9393d1924d4ba9335642b4658b748c564552d24c52f12f12f264bf38c2a6b58afa662c257c93951262978fb14950448cd720e2ce4bc7bade0fe958839a214e2dc9d9471062ac35913126504524d71462c459c6314941c34cb51951269587b8e20ab31c9ea662cc3152f099344af07b14954c31d8716663c664b72561534cc43b022668984d107344344ab2fd1b)
(k 8 29 0x2923f95118a2349a9531452ae5549698131215e8d94b28e2aa1ac598bf2ae31454879066a485ccb32d6a88a592f2aa5249191f28a51c3ca0632659c5797d15a2ccab95120647d412564c818e5787328a5cca992b0c741c9793225e598bb50c4d42fca912a2364bcb3256484b70a4a3665827c978bf2064ac9938c20e7188195e2fc2651b0a94bc959214ec31c31c8d8e326e3d82cd5f2dc60cb9a4615e4f89b92f2ac4bd1f11b25654c9a89313e40c6327618e9385b9ae23665a6628a15441c47cab1665147190e15a6389f0c21c63c883aae1464d849a3620e27ccb11b2a462c638e32de4dc3f91b24632c730571032ac224c706a0ae3c97d08a15428cb113e32caf3442365789195e4ac9a89b27a52c9095957c7b98f0aa52448d272de6387720624c2dc9f19a2ec518af9ae15235ca1aae15ec18cb27647cfb)))
(k 9 35 0x55a5e1a25c4a79650f6504d484d8aa2145e8a1156254c721e1325f8d71351554b533054932ba859ca491f2b4aa94118a4dc6b8820d20c29796e054ae2544b28bd1ae2dc9b9414bc2ca638d717a18e5b8c2266ca8504719970f223c5b95a1a54355c2865b8579a224c4d95514223cd094f2ca47c878bf1ae2acca8851335c58105d2ec4bc2fd6f26e2dc6b88f1032aca31470559462fc214b712a2f4ae9325cc2aab20c20591852f2424ac4f99a21e276548312ab951342b68b75bcb29410d25645e9031ae658ab9212ba5447188f0ee23c3f95527a5447b05a4ac4d8bd2dc498bb31e18e208b793e53c594a095151c2bdbd181664a485b9320c71c62644a90a5d5590abb2a93844d4f6a450ca30a35b46589b9ae3345591f3ec0cb524579524bc1a45793d0f757c3356714224c6a4284cd53c5f8a09774cc59d2f31c2bc990c098e688275810ad3343f8992551b08f18e69c9e92128e57c588242938b798e1623351f2b42b85389d51d4321a18e8189c8ce21e27247cad18a564868774ac31c484719532b4fb0fb0ee5f447995276234a093d16249d3708d0fb4e487ac226e31c9693b14e2565789393e11e8784cac218e718ac8ee5b84e853a1a5ecc79372063ec558c90952dc4f84fa4e2824794627247c29cab17a51c5689d21a49cbf081a1e11f21ab893e2f427ce327213ea188698a23c438959a24649387716e658718af14223c869473163eca195f16e324254af89931c668b146c4ac6594310351c38c7712b1a251d1f095941192bb96b2865eca99574dc4d4658a10ee2be9596e08f38c5d9552560996549696e32aa18a1abe2ac23d1f31c4dccc8508ee47c628cb2365e89696531e4d5274bcc3)))))))),
(br 99
(br 151
(br 112
(k 9 24 0x166274319750f626c316998b332c4acc3061aea18c299370e626c659872dc26687a7e17e2dca78ab1865fc43a4e19696817e8b9662acaf05b966594a391926253c5a86b3dc0a949d3528c47b1659c5553d2321a2ad9591674e49a8939735044347d0cb51c2a82bc7b4cc9b85e8af53c2cd1f0d1075264998bc9965f89c93d4ac2845b9761321d49384b29e2142cc7b17a51c5b96a16628c9c8672221364792b26e2bcc348c5c427465a6a2cc6189b0d54342242dd191521cc554b30b71544d898a1a1663a8bd11930d7505b8aa274c90670674d45d1750d1435890a92ce244ac8a0a1a4c84e85b84921e618ab26255c5a89954c9c86489d2ce2146284d96e10e658bf17a2d4548ab1194d4a7a5a2624e4ada56898275131322bc33cb309b62c2cc688a915e2656b09b23c33c9b8ab1ec2629ba9625a354bb16b1562ec8921e0ee51c358cf3562f45d87b96a136579694ac11221c224d527216426c750bc18caf0f611c51c8f53d030c3274448c92dc8789116633c4385991e344112479522fc274cb06b0ce26cbd02a50319c4e8bd16e43ca311126e1869994131252c8e851a9e9685d50325a30c99a721a229e9c9331862245b95e15e2f4339352e6274b505b2261745f8a931e0ce648a994604a5b8baae64140ce4d94b186b584e92320a3d8cb2642f456cc928a52c21c6b1364c44d4b70d12a6918b58870d6958bb3dc192548179662bc5f9350961ac5d86317a1ee5b8cf4fce3)
(br 137
(k 9 24 0x11d089624649592aa4c4b686aa321f4829392b2112518c94d44788513215a6d89a96e15a8c84ca56192354a0a1a1421aa9a9191f416e4c9350b34148e8ba992688ce2b232486a4e13261ca08b326a2fc3e891314474ac89ca6a5a84484399260c9e864932132a28d48895a45e59520a2d24d4911415542649a84bb4e325592744ccbd07d23a4acad95528a2749884ca0a15a1753509b0b6274348b72626488e96a13228c911122f4a91672b61cc56cbf946146ac855919354325690d55b4266ad95a16e2e28c93227a504a916d55428c09aae2329b8c50ad9322f45a8c32662e28c8c520a4789a96b49c61c3456f26a55cad9032565f8435350d53144785b20a59c9e95515aa795e16555cb88b597154c648a0af2186b4864ada24eaa8aba3a282a7a5a34e28e6a84aa0a2f44d5712ae26aa28a293226a9691d2aa4c430ca795b2562724f5351aa2fa465330b71ac4d56d56430c5b9922e2564cb0829321f45e9352324e4989520bd4d44c89a9aa5a8474730fa4ccc514f0d54d4988c949cc1)
(k 9 30 0x9c8a911117a54c24ce30a21d46a95f4c45b86a97618a43853c4e8d510e52ca9a2e9585eab21564d95f4c4518bb09b38c5488716e26a6588b8921642f4c50af14c5657928422e579822066884d91215291815e38d3145cc90296ac87b2b63dc5b957246a795e224b512b26440d332f6464196a789f9c61849a93d02c9923548293d3449884c93f20a3549a9221962bc5e8975cc0fa24487196564af9050d22dc4b0d1654484578f60aa9469193527e4c49e97f5ac358434992fc27e4d4e32d4196a59352be414b30b527e5d82b29f94f48d410a997a3546493f2825ec5d9112d62bd1705e9962ec5b8c913226a3da6629e4648692125a4f4988970ee21c5189b2ad271532062dc9a9272be27499899182a287b8aca2e0af505032a648c449330ea264db04c96e314489350ad1052623e9521c6b48568ab49c1a4550730d29682d9272422b41f53707e2fc9e91205bb122b6bc9320c4b48551120a3564b4a4213232ca91794b46d93607f05e4dc7d07d38c1a46b24e05e5993d15a0fc5f9820a7af24c87b0a21649693d1aa1d4888893221549a9213441524c92d2621a45b992090a4e718179ee64c558bb13f05e918a7a0659c2465995233c9b8548551329585489947c40c688a91fc2cc565173141d44c8a918a5e4b512b17e59c8f95b57c871591792465b4599322ce548c507b4cc358999672064d4628b72d48b82394b2ce5585b9b657a3a1921c645c32417ae69397f081966bd8a29a20873253517b15a448609594ac5653914617b1664d8e32644749aa6e1b61369588f09b1fc9babe28e4c4a28a12964b51f09993257cb48631925149398320a5b847cbd2e25049a8ad25a4e49b905464c3)))
(br 136
(k 9 28 0x29253c18a1f6a49354c4690c51c43ecc90a9859a567d898a964b4518e32f632c9b1311311823549e89d0952842e8d215e648a3abe818ac9391925b82f21c4649591a49c89b4c4518b743c284284fb1245a89b84e9362ca9a98609b30d231393441733ec658e32063449189d1fc590af0ac95e5b8bf0fe4fc629321331fc6183498a28c5a84913a2dc4c94f1a23251f0c50e218c3f89b21c48c26ca49373ec5d89599626e48c4f8ab23ea58931461465b8629b61326884d992136524959c616eaf836c4a8631a224c718b3132578a317e4fc3151f4cc524c314b2564cc5b92d27e3145a8c11229a83152b0c94d45a89918612b57c4d8fe12aa38a30c517e9189a8c681a3a2b213e358551a46a85d05253d4b13141430ca317e0fe248bc9171765aca795525a4fc524cb21c4dc568d55041768b9792a6628b70a12ba2549693606923a6088a2d41ec3f8e315632c9583fa7e0b6244c516e11e38c4fd2b26c969321221644c8e22ea12a579ab2ba19648d3f17e1549a93120a644cc8c22b25d4828bf1462bc9696513e1742982907210e2929589f196608d50e22d589057b321222bd7515a57496ad21962d4474992560b32649b20a5a4d106087b52c30c8e946654184bf0b32bc98825a662ecc949c26e9686046d56426eaaaf2132629a90a218a3093126a0c4488690210d69c6414af16526ab9843a7e55410e9f83595e51d8513f2f25b45d0b50af0d64fc6d4f42d4bf0c328c1464f48f88703a508af852244308c298a54d751170c45552d10315628c309a29c831461254345890450c216e4a8855a45645b8d515408a4c8d12d24f49d0a30952cc154b70b74ac1365790a1322e8428552fc45cbb324e1)
(br 156
(k 9 28 0x6a86a98a1821f61b62cc5dabe8286d9aa20a4986aab21aa414c50b509b314cb4c45182667d95e5b8891a216e38c990b717a3444885b936618305595ec4dc6294f13645d5314f4644c4465475b418a5151721c3445694728a45cb693f23e0a330cc1196355351355042f5231472629685145f4a0ace8c90d2965ac8f95919e14765cba9551195f4c50cf23eb689b0bd4c42f52111f2622bc609572aa484a5b121213125b8ea1572657b0914b495851d4154c2ca968670ad36cb387f146464504af09b97a564b70bd1f66089595334490a463121872445e92d1ee122a3a822f25546908a23ea28c12da4c4a90670913043b8fb0bd28c5982ccd52b424457ad617a65832c608ea1843e8e22fe3ec569a71c62ccb50921828c85e98a17a5b8658a316e4644f8c524c0d60d2e58c32ac5e8b528419c9591915a1c43a8491a2678309529a82a54f13230cb289a9b654c54cfb26e30e5d5410911822bd4716b2820c29994f1f6182188cb59d0544c2bd352b261c61ab65a4bf86b2321429e96522612328d5328a2ea2bca2959504af94f26226648d4715b29621c998e317e504a99134dc2bc3105da7a32d3f09927e8f89a85790e53c9b8a5a7e9582853d11e53c998e3176214bf8cb0d65a4a9a2e15e14687a0a5489b0961ec42959122314618a128e27c2d6a395628a554b294f2be504a39592d445ccb0b51229a8bb08726a5e8489171ac5f84c8bf2bc44c4649917a5189a93724632d2d05553d48c65a7e18652c4b51317e47c7190523c2ae8991f2dc670a0b120fc55947167354ac91f1234fc2a4244d14ac0b33443f2bebc84298a2ec5cd4f0d64c44ac62a0a09b48c2cd052844649197a123504a787b1422dd3509933a3145d86b0f653c9a95523e4c45e88f0fe40d173dce1)
(br 171
(br 106
(k 8 21 0x2bd5b26d2727a54c9593106793349c498cb2cc28cfb0d11922e87d9ee1364485253151418232cb315e4384397615e6d898af240c2cc9f8679462ec6d88913e13633d0313d26e1f6418db1fc49ccb07526a16ab389b2fd1d057a468c89392310d1243485d1261d431460af22824c48e9330c227cb89922b24484c4752dc4848709918a8284c8af159224bd15b12b5649ea3210e10ea083ab065c462905232b4a2612359c4645196e2b2274b309d2ec1f4a10671ee5e88e87b8b25a84c95e1ee9f82bd6b45ce1)
(k 9 30 0x30c564b3091a4e7197b2a64642d94526251c81854a26232358579b6246b8893abe18638c28c4e89717a1063f89f49c4c4db1522b28c9451ee40d350c31c640c6d9132aa514988b3159264bc92207f49c3a8732be24c30d2b0f64d4549171ee8285189912e1cc9f93128a0ae618ac8fe1ac1fd050ba0fe6d95310551c2f5133ec2a68998a064a4e2a46295e1f66d89f0bf40c154c30fa0993ec648db17e3f8a29591894851306b4fd1d0e307195e28c56cc33ec4cd830e35ec38ce11760fe6d85783fa568289396624c398af93615b3ed470ada4e51c8f12b5ac4ad5309e95e36ca39533dc49c7193e15e554b38bb2562f4a781fcfb4744dc27d4126c5984c91e13628ca99c228e504f709f36d230325214f49892d29e4dc9997b0e629e2bc6a53d0d65a4ac93716965c9893318a514939195045fc4c9372a653d2b09b2f636c7d857a5630cbfa3a13729e958c49b63ec35a0a11e25c598931461cc4f83f31e1fce144c48c829472aa4d48692126e56c419330e354c578db28a1ac98a7e5b9274d48c9590d24cc308b527a26448c7f28e182258938fa5041d49d11d41445ca489d26c48d870c10ce98849cbd2321ac9e89316e36c958b31c64cd2d0c15147d8338871824b4b89410c12644e94523c4cc91a7e22e398719472661cc599713064fc5f1312567b84789b14624c4f96f28a53c4f5592f65b45647d98a23a3986290e2829389984ca46bc89e8bd464b485484d93a28468893982828bd91d24e4c46084ca0a3aa2616e15224c8993e61c9e81991e10e9685e94612b53c5d12d2642dc43a4610e5e44d4a92fc48c9985493a61c5f8fe2464f53f384cb))
(br 97
(k 0 0 0x0)
(br 106
(k 9 24 0x9191d26253c43ab24f424e1f45d8ad2d24fd3313a348998fe24e3082bc628d28b83dca12dc4d8ac887050a3aa49330a22144915d24ec48a496a2460968b9c224e384b48af26e23c5189d0ee1d4be8b716626c9e8ad50452c5a9411064fc9e88f15948c2d53314149c4d82d58947421d4f26e0aaa4893a2e13ab491208916a2dc938e16249096928a2cc5797915a688a993d24e31226c3da46302a793f123126958aeae24dc38499af215d5648e90f51447c57893a7a5188e90e256a48ad22e2564f4a493724ea38a29b64c84d8550871669a8b70e622e5086d9321fc5d86da6264864899056c890fb565352f61f44c85655f2da4f49b0fb206b4834a428e89b91f11d48cb72a6594ae88f84d9f645d311351354c54908731411e5189b0d254c3e83d9821a259859830a465785990e2b25b848523266648b484da9256421c9d20a2646493f3ed270af10e3246091f1b64d482a3209b5644d51d0575894d49b9121123089aa322d26890507d1232f4688af166315414648294723a1365e94b27a112c49210c25a4598af1892b4688c5142cc8a59695e409f3ec60a6a2dc4349b3244645052727a4749909ea6623a6495d28298a262322649e8ac96e3445f8af11e2b2599690bf1564890d06227a508c51351a44f4488b726a8e83dc892b25e93138575)
(k 8 23 0x13d48c2b282a564b49989109193a0c4338f71122dc5e93d13629e9f95b5046949092b23e5ecb69653024fc96a8e2ea1b6414999212f460a6228a2749897d20a8b88b8ac84397a3e83ea624f4224b5113514228d14d42b28992d1122648793d1413dc4393f22e3984349a8bd2e24c42ca263a85489d1224c44c5170ea22496ad224e53c958b32fe51c4fcf714b45cbc89fa66068982b392d1ee898c58a30e65644385516e29e628a5a4e8f8898bda821368b92128ab4a3a2dc9d0c24e90a11e9e83e942244628bb17a13a5189a8aa2cc8b8870b217a274828b308a3155909d5e42b243a7e09344c9f86a3120a654a5a0b72740f9171422cc828a327e4c85a4a0aea4cc9f844ab228c9689693251c5d3842463f91f1464d42f89f11e5bca794522e5a4bd93310543d49)))))))
(br 123
(br 121
(br 139
(k 8 27 0x15752486a9e2cc449a92fa6244c8a924e5799924229e484c90d521c2349394127452c53d2723c0bd5657d26c2bd6b057a9e23e4892613553c538cb5bc4ac98aa60bd56464893a5624c9a96b38c1969389b2ae324b5a8a1352de57a721762d4284a70ea072658538d512c598ac93538c3c8a918b2fc12c9b057cab4d4a58c529e2a45389b5bc38d450d5152be8599320c521cbe8791125044d85d9aa13e718559322a42a4cb0a91365f8ba15247c659261aa57a3a1aa38cb589713a2245485797e17ac48ac96a0ba4c8a58989520ba5d88515e648be926708938bb0e32fc539390d54ac5694913e47d23)
(br 90
(k 8 30 0x1220e2a88a48ab2447188f13a1b4ae92108f7143cab251cc4a4e24c164524914d423c5590e17a2644909121a3a84790d2061c42f47d2244742922e97a548938e314e2ec264cf17c2acc50990ba2c64889d2c457417444922226a39510be1e44c8930da4844d50d10e40cd504f9aa2f4588489323145488f48c1d415ca92dc38c938b718a1b4328b111e1c6548d527640ca289d21a17c4b1130bd57417a4785e9c62746aa4e1569590d0d540c475450bd6442a4a71592f25152f26c136919212be25418c55a8e43426c9307912c8186a97917a9a8478932245b8cf18a5788f91329e4f4aa92b0d651c23d8912a1326285d17a17a1c64295217e1e4564c52cce1)
(k 9 27 0x892762dc6594919e26c579390aa0e65e8910e23142f4850e12742145e92a40c44c6494f4341c4648ea15e82871a3a17a6a8548e14c4a284d4c52924fc979030bd2cc2ed1f08f9762f854cbb4ec64486b522765cccf0ab1275242f50d26a314ab93f28a2744d45490d1364ecbb06791e4fc98a06a78578a917a958318bd22660828d4f1361826296e2e62ec4e45513e414959810d64c49087912e2344e85e9822548c97938c1c66092609b2f42ad1d1665148688714f44c9592132c04926c679351623048f85949c3494f16e2822828c97913a1d5130a926a70858ab20d2508708f20966a9450e115930493054a4ea4844d591c298aba3e8a889692f272634b30c919e2fc6593927a9f89592a1aa5e89b05b1665185e89d2462a4910bd13628c918932ae1cc6aa921528e85985993aa285492b304475030bd2bc23e5485b93a3547188191e284a28a30a918d4f14909d33e38d3f2fa24c968a328a55c9c859a5e48c8189f9362064bcaf0a920657519226bc88f8b71924aca494512e40c9f92f11308d4bcaf43424c6a8a3156514a48558e32e22b51d11f15f514918d54fc2ac9b05f11e27c9d06296670851a061823544f9032bc196898b3256524a290327e86ad64c813e6aa3a38c38d2f12e2564e92111e1525786311d2cc4ac59a8a4c428a53ca898926252c4b93b146354e117aa984e8a92464d8a784d93a4aca288f3466545992340c2a444846992554a295f136264a49530d625cca91f4340ab474c11c62cc5f88f13a096578608a924c384b709d12b38c479493244acd50af1c24d4bd0d51c69184f89515218c1dce110623ca99035ec58c256ab95e8686a91d1664d4ac8ab2be1ac439552a640c8f9454841528e9962d62dc9190d26d8707098a1c238cc90e348c5b886a3e4846a8c110d32c40c9b5e42a45fd2b26a434989490da484af91f574a7)))
(br 151
(br 112
(k 8 29 0xb693538ca99b50d14ec8294714b1ac23ca9b165ec38d3f13f26c56c650b727454c4cae64c4a791f0b1aea2149d95326253ca58994dc2d438cd113a9589709d07196e5e976176a284c98a2ea29ca093f13252ca384b11e5584acb3176678718c899912e5e9aa1c617a4f4c48790f65a8d10962c4555370bd4d42ac771552f2284bb0ac8ba5384c98a1369182ed4f0a34dc62897282514c90b533c38c5aca326e598595392a22ed2b0b54c5030599c61c640cc926a2ed17)
(k 9 30 0x11e8b9624b49e95517a0faa097112117a3049aab218222833d316641465e8b2196b585e8c21312a4af96a1622b4ce8f20fa245390ea1764ad051592824f49b91f2562b4a78a70ea0a3244569624143c93916e9d832cad94f16a62c9a8b1071996a5a4e48c9595f2064e4538db224162ac94f514276a7af20d22724d9271273044ad9913a184224b5141136bc9230f240cd50613244ec4d86493538cd108685e8b321aaca4e2dc28cc928e48c5391f26e1cc499031b64ac990184911172f5890f2114d899529e194bc82855935414648932132cc9a91172a4315370912f2a28c90608992cc5194f02f554628628b31cc2656f12e045564ab16a22e2f4d515f26a8f8ac8ab1fc40d792461329b8bc8992542d4cf0a72a4870e31171c63f87198b224968acaaa5e46286d8f217ab791f0e30f253d450a333c32851c5aab229e9099922e4c4d50909529b8548a32647d47448ca9a3209b40c07d29cbb1c6959310b7254354930bd19e1aab9a1a26a4c4b30c523c132958d61ec2d45e8aba6a23a5987b2be26c40cc519ea58818b519e4f4d110328c4ac38d1d56c1328189a97a57c258a916e254628cf1765583a8a31562dc2f95b14e58823cab0c93551711d09b45c5e89936c2dc6d98308f58cb98bb10e33c8b8c50f6096538b98d628cb795b1514dc2a59b19b32456cb14ec1364acd513a23cad9831665bc972322b626aa591749c4f4aa92127251c8c95b26e5048188f48caf))
(br 156
(k 9 30 0x13b29d351b657923055d352bd1728e18253cfb26e54c29e578d53322ccb795326e828354354489826d8a11622a254c930b12dc314304fb51d3109d9aa414609320e32bc6d93f23e51c4ed0317545cb29372a648cbd07d8db16629c1143e95638c53d0f2bc4ac9b09b4fc4c54723e48c30517057a9e4c95356438cbd136a787f19e23c5598f0ee27ca38db0af2649f92309b45cb78cb23e2cc8695326eb58479892322a49a8918c11224643f8a320643c9f8a922e719372a668829caf05da767188f1b62cc659a72b63ec9f91f19f48ce1847b325bc9b95321c2469d93750408f28cbd10f0ad12268a6a16eac84c91a10e2647f15921419e4ca460d11823e8911961fc468ab1322b4989aa132bc8658c13ec354c50d107b2644d4fb2a42647d8d219e2a49b0564ba97a40c6a9350be1d458b7a1544d9d117e344d499f2a219617c588599355449d8e313b2fc17454ba217aac8751aa488c50d2a088682d93b0fe5e4505b12c652c9589d8a943c568fb4d451c9914f28e8c89aab24c43447189948c5988c91e0d148d370d12b21351f54f484af44c29e958489a23148f8628cf40c2bc9b0b6952504b30991a2898688fa16e8788185494e5d84ed1324633c53c6897e246598b5a6e2062f4ab15926c33cbb28c2da5d90345ce10bb1c21c24d91926a51c4c859a2634545)
(br 140
(k 5 17 0x1231c236c8194914e2b49692b1821c29a8ab23e4dca78658c531659c9b94f51c82927)
(br 171
(k 9 34 0x1130d20bd44c6887658caf97b4ec64844c3995e4145fa5651c4acdb13548c44d0f0db23c9f8b32dc4f444c3b1664c48293521eb789193f1664ac38c892b2708c49352422bc1f50d2de3449d04e8e12246d936226504919031b63ed5312b226438899221f66a5371411a24fc6788724216e8293725a2457913f2823ec4396d1261ec4d887a7a52cb994720a21a6d90312253c9b8a09464c84ecaf2f215e4784913a21c4d953226568648c11c25e4568875148b80fa9593527aac8609372626489b2822d4518893122b4bca3a28e5048b87189d4ec9a9452f22646488723a6584ac658db22e5bc98a3a15caf9751365645695b20626aa998911e414a08439c651c8688e94648c4ea921034744d85521e074a58af09f44c188bc8b22241d95329e206a290528e23a95840d41624505172ca27644c6096d30253d5d21a23a9093d07093e9a88b8d228a1362fd0321aa48538990e32ec4d9b61b61925789b0c91b4709134c424628c868a15247d90311e54c7193b226384bd087a6a1769593d19227a4c97918a23c6588e9f62265e4afa7611340c9d11d30429e959132bc8684f9134c4504538fb36c2565a94f26a4c45384797a0fa2485919236d21564d5)
(k 9 30 0x7188f28e2ec4e9450914344d4931135e4648bc952256398b394f2aa5cc9d95b50444d1f0868d144cb327e4148b84351328a5e4ac90527e45c9b2920e30fc38c7f474504db11d13216744d412762ba9a847d89206574504e1226ad8c0935176314591134344c9c2284868c528e4d4c596332a724959816142a24cada53c505792ca13626479179514514691992bc1c2b3a7a1329b8a8a420a72bc47857aa257c8189d08d2ec658cf0af3142f451936182a2811d1d2d468a9221a26491a4e22659ca485e9490a444d3d29e274498a48aa2bc4d91d13226a818149c62ba5152b0a4aba9185e90348449c5da0a15e4d49d8e1122514a70478891c64ad5d136474ad8af1324f89a881a3a6dab20522266888e95a11a539170af49c45c5797615e29c6911351cae99217a18236c86ab2122a485e8da40c9193711d28c45c1f49709f28c29865a1a9385b8c219638cd105195632c7191d2062dd4f0b707d3051308922e40c498db2be3145b97130270cd894f0db5649d0a72bc28ce10db23a4357909393f48c5651f196246899711135742bc38d274ac708d10d124c8b8a3a1a36c99029c6d982284690c23448ba421461429a92122e15e3f83b8d215e868db2625ecc95d4d5))))))
(br 129
(br 96
(k 9 29 0x1d44c8590d259c6b1a229c3a8b513a11a3e8a89354c42485e88311e444538bf2a2c589c9620635646d93f22444d7905f8c6a48229321072b25457d2ee524ba9632be2cc798a717e0faa792b27e8c9560d22a8468a73244cc839ae0bf16ac4846afa264a4a3a1f61f68e93122643cab8d71925485885648d2f62fd13107474909311e64448795712235cc508f0be156ac889a5e1c4aa98b30c50939122554a492326645c8d0b559c9f89f13553c2acc50d120c41d5b0c34c45949a97e18688857cc33ec21e6191929c5c4a9028cc321c398a73243ecbb54c2f455d631574ec2a52f2f23529c83eaee0fa6a51109a95f2a2578b10721754f08d0c34445e4d72723445e858b52352899221212348b9470ce53c9f8af2f24b4aa9492ea5948892f0e22a436c51a6a6489a862aea4ec5e97113555c3ed5127298a6e0631325793d14f4641371f54f23a26abc89ba920a6474a998a2764ca662d4ae85183e91a2f2ca8558ee156229571661666289f17e2724c8a3a7a54c1569a8bf2ae4f46da5e4745aa2637a4751716d3442bd5109c8e67d89a88c9394cc1f5491735e4c49651355741623e98a4f427e9993d3ec245171494dc2ba298fb22eca8648911c437a3e83e98a908a4a3a0f2a88b535cd508d2262d42d42ac4995e21e4385a8d625e9895d0af234aba6a11a7d88e9a2222104991310bd2bc7d9520550be17a5782f8d64c4aeab22a4d49792ae23c2bd111323e868899a9248828c4cad64d4b287d31e54c878c917e5d4539572ba8c889af645ce3)
(br 93
(k 9 26 0x509c64dc6295f4444c428cab1c65ac5e923091474a9a9e23a43888892222314e10a71c214e568a30e114c2f4b50db18a3e8649360c5385370ab1c6578314ab272625594bc26e978a330c4c50d0ad2a61c64dd2f4ec4d42c4518891524649d8bd1c24d4aba6e6b8a8851a72564ab8850f65042b48d18a5ac718e1194146978bf15a36c62889292464548711ae4ec9d1391391944e89b5142c428c57b1619e5085649d4444eca90af53c444429922ce3145097a28a4ec571592ce718538bd1525f45a8e31362bc2acc30f255445cc918a8e89c89d35d070a7956156838a117a3244e8be95e13aad9230e14ec29c4d8b543433c5f96620e25e4e8ab30cf30e11122c4b12bc5510a2ac5182a93a0f24b86913525638c89159574a28fa09c9ae2a9672d28b89a85e9ae3885182447d2664645189710a6b8fe17a2bc8d0e10e12bcc50d76241c63e92b12617c9b0bd1128e8ad1350ac8fa7086b9362b4388449671c28e90d1660fa35d3b0b31ae274592d42bc2bc9f136274c911d2c64d4468c513a564fb09f544d5)
(br 87
(br 106
(k 9 26 0xa65189729e41c9b94710e35c7922624ca394f20e45c9a8244793cc44cd709121c9b859a221a2234708631261fc4886528c7b07b2260f24991e1ae23cb10c92fcc582fc569263443e8974ac2824c93538c324a08cf0612f45f883a560e1184b313e1264443f89103b4ecd113545c4ec348a112e3985f9c60f63445e89f10e2fc3a8cf0fe24c3e8b996229e4aca39176642850d01d992a085f9c62441b14f62c830d714623c59a4614f12e5d4a592f1262d48e89d93a6882c85a8f2464184bd13e7085a8e21a44ed21061146488488ad4d42d4598a328441c519372960da7989310d4acb10c9093344bf08f2341221e45331432456c8313d3851712c2d45f9132824742884115a1474f4992422345182596245c1e4d70fa17e5e8690a33240e8af84c962384a10a131426451d4f5449b09c83e9326895111a1a24784997e1642fd3505f09120c4690733c33c9f14217e6281c89c9625448e94122e1c438459151344bd117312162678d20b151cc48d1444264972ac28225e89abe1aea49372962349a85f0bf3245688987d26c4cd5913538c35d510ad474db)
(br 121
(k 7 26 0x1332fc5597eac9ab0a6256418259660ae4d96330629c9f86292615917e29d2f1664785593129e8b8d58712aa434b194f14ea389982757d22e838a316629c9fad60c54352312b29e186bea22474282869ae2fa2f49f93312b3155b0be9461c42849932426463451a1a9d89988331a5a455921059992518b51ae2f44bc9b10d23c7b09594e678ad)
(k 9 29 0x963841194ece322643c9092b5f42f5590ca1c6cc82596a30c53c6d9310619c2259552be284599512c69b836d371ec12c1953b214186604a78692629b95a28e38c931892b286836d5121a5b4bf05190d53ca89652c65dcac92b1f62cc6d8bf13343c9f95f1529a855a2e146918d704c8549622d51326e25670858a9e1c25389c936099564b30e20469224dc990ea4c4b697e1c22fce30d147438c8690a1869a8a893719b2ce1f4999731312ac9b87327a25cdb27e2cc4dce10899b653ca38e14344dc7b1394d4435232f42a49a9370db26e5e95a0688e22340a8a12643e96d15a256708b314e2729a846a761662b44b0ab1ec9199e9784d8bf3141226184794f146708709a2156b68a796212b1a27094f13a4c8708bea9eac8488e1149284b69351461e4598ad16a9889896d2b23145997e1626d868a3a1f66787d9331512641e4a494f344e30c535d110a326609b2aa1fd1113a7044cd5f2825245047d8c3132a88a90894d48ca6e2be1a58d3121322a46898d4344350f12b5ac56921324444a786933cab1f4508bd16a4ac19cc30963242acc513521eb5854b1235c53afa1420fe4e8aa9c24c82f4a78a79a20d28e8b517e558e215618a389551922fc6b8a70fc2988c9512aa1c48e8b517a5044c93d2422a2315391ec53c5e8e127a35c5f8979861568b92d23c4d49990f56c4648990a27213314655a6a554b19591929d82757d26c5685a4ab14756cc08a789629e97897a222228b85f8bd18a4845a9494d428c4d52d2d29d86194706d325634dc2326887097a26c9a963142544bc95b175324aa8d720c1fc264688b54bc999212924d4468892b60d24d4bd0ab2a48c89b38d07)))
(br 90
(br 150
(k 7 28 0x14714f23cc34dc431370dcbb8711974c42649d1372acc4a222f48e96d26a12254885112524798255354344344cad617ec581c29caca5b45b5712f24fc58d112764752f088a6e8389a95a26a384e30c321a878505131393842e254b164cc4e979132444a489c9ae1862fd310e3474a3)
(k 9 28 0xe32261c27987083d9524ad0707f1d43cc4118a0e10e461a222188515a28e2fc9d8632ba2b45988712e1c4c491313a6aac61452a46a8e347427644d631661ac8e8cf0e22b4868a11522f44a89f113162254c506b2fc9909c92b262709b12e2354428ad23a5656d09d0c46a9c21ec6b8972621ac4a8a70621c4c489f17e30c5e86aa3a1d44e4ad16244483a6a0a9a223cca79071aa2726b9671c618a249bd30e4ec2c4a9262218d15245181471fd2f0bf1cc1b8a71ae2b42ac9c8d73544b86a91d52487ac61aa188850c3292474538ab1aa27c5f8619328381fd632565dcae87312e43caf8a729e3546891d26227c6b8310d62545fa223cc5193617a2fc4e8992b21361fc838971462641898624c5484da26474890519c24d45f86b83585f0f61f49583d90e3cc6b8899f66789a8e10ea1c21b8d72cc2a4bf17d2b248c49936cc85885d0e141c3985fa6a4742cc4e9e62b4c308387091e9c8bf37a3324c88515a26a384f32761328e8d706bb324ac7d83735651c9d9aa13a91b6e3024c44f95f2922be6b89129e29c54d5915933c5f91d44426c564e155c354519232226f4ab95d27a2ca8991d2922449d9a21523324c8b131426426c7f07f30c4795d2621329593511d11d1fcad0c343c428498e60fe7d85f8ae9366a86190f14e33d110a721e9d8438c30f60fe678b312c3845683f92b30c21c7b0432cc868e314735421c399312a64345388f1c6678619315ac4ad5b1131aa7d89193135c10c618e12b629d3b55d630b31f6574909470e126c48cd72763cc4e54915a0ad2cd350ad4c425e7086b4441cc4da3a2b6524958372624d45991d15a13288986c38f21ae0d54749a8fe38c17e27a6bada3449b28a1ae5486a93209726cc50d54ec0b35e4d798b2ce2c41f4ab35433c4c8e625c5146b0ab3cc3cc9b8cf31426cd104c9564283553935c54817a9c9562a50709729ce11114c53f))
(br 81
(k 9 26 0x1921c2598999620c929c898b333c3e8fb0e13442a51d09b2b42629b97b2da3843989930c17a9787085683a97a979925244482993e26452c2a99e1668c8869521a24cc8f04d966192548bd4c43441246797a3e8688a599e3ec6d8c92c426a6a8711361943088512a29c478a921a6b84784dd134bc4e50d1e611e8389aa3216b54ccf30c264648ad17a4742b53506659c548e32fc5584dcc319e262548ab17a1570fe8989799e20c8c9232662f48394f38433c9f12f21a4c455851ce1226548fb23c4dc6b93112f44c50861afa2aabf897a8e4d86a8c92aa55c598752fa30d1d06896d4bc6d9391aa5dca495b07f4dc5681fa264c48c82f54b33c558bf38c675d414e5e84bce13448e8599532625e4c9089a5e33cc313235c33d1113153c4f84bd530bd4e46b97e25e4b8718c316687833c5faa659c444a129e35c7191d41c2762cc9b93126a718bd1224e48895a14741cf30ca13635c4d4e13542f4649113ec3ec618951a2868ab11d17e48c2a88911e51c9c9372b24d41d45e9c24642fd131ae25e26e9c8d730c878618e14341c268ada29e504ac8db10656c8c92329251c618d72761869b99217a988889f633aa217e26c6b8d11f627c3e9591c2264558b112f09b5d44bc7f04911a5f81f46d2643848f12f43491897a6e20e4ecad30c12c919661862b2978bf4449d071a9e4449980f9413848e9230bd3846198332a1f99b1221f48e93312629c67a5e26e33c4f89aa9e868a9911274136869e62f627d7709c91e26c4c91d0ae4d46485e93e4bd4714f26e8c85f8cf21ab3847871a2633d0701f05b384988911e6444389372ac4cc9b87094f4bc4bcbfa76262ad8a094f4e42cc23cd13165fc678d713ab592313929e8684c53727633d770c7a6e53c97a8e13b434bb94720e798ce2a630c4bce322236c838d743d2d)
(k 8 28 0x624a383f2464c85589799e31227648c992cc51c8312627ce114725c3846797a0ba33c3c8f617a6d88990a19e5685e97e2266291331a2149909653c958bf2ca24c3849b1b6314af9752fa624969692da1a4909924d4264599212d22ad1d0a0a262fc8b88d2da4d4508c51132f42645d4ab17e8e8a72fa1a24fc5e4a7099956554718c90f65e9c28385f9ae0a71269791316236c4f8bf0ad1c24d93f18a4b46b91d26a325310869c235c5684d96224c2f49f1661ae5f85f92217a50898aa61c22c4ab0794842765f90e33c524a28bf474f3))))))
(br 93
(br 125
(k 8 25 0x6090514f2666b8c90c126e5786aa822a26785b8af2b43051d14532c53c8b8ad0e32bcac86710e4f52314612e4c4a988b9ae4747189b9661666a89d146888988d51c63244397b2722564dcaf27c5ec144564a4a0a60c8b87310eab9230b22ac3186719e4349c86d1462f4c3061a223545b91d22e5144397b27e4845e8a947cab28a30c58c58d5345cc797f2ae4fc45ce31212a44fc9b0be2cc5149f14533c54c8ea9e1c65789a9215f44cc9a8c923a6a855b0622e4fd3d0af1aa9189d135246869e609aafe53c4153f2ae4ccf326e20a958c49374742924fd592fa2dc959aa1aa28a9f8b319627d170719e62f4519332b64dca7a4643527)
(br 139
(br 97
(k 7 22 0x6094e1944d8ad0ce174e332e1c66092b2762b49ba5e1c66d8d712f47c1e6538a11c2398568f313655d5f09b15c1ae608bd43c12a60846a223cc238c51ae3849389b2741c64dc2f1364d46291f2ae8385699e1375f4af0978e31e625e539070c60febd9822bc3696d19e3144e9561c654d0d)
(br 90
(k 7 17 0xb13cd871c24449d9232a64dc568e31560f26a857d271574742189127643d490d50f22c83c8439aa2f489044a3a2666b8792b224c7082e8e12a4355310912b5630aca4e2249d10723a35c9785e865a3a35479ad61642c49e92f10a4c4568f223a4985e989564565110a93844f48395f4e53f)
(br 83
(k 7 19 0x196488f320e354608890f621c5e89a95a5249f9571aa624b3abe15a4d89d98a26e54a3a1362349aa221c626c508951b64cc7999227e26d0f2461aa3145e864a1a578888d52742c66a8cb246444d7159246574b486313e6248888889993a648890c94342743b9421965e85e95e0ba4d43ccc92a4e1)
(k 9 32 0x2224dc719332c6574a2838c5e9e69381e4e31522c48886513a4cc3599641443c7187928a59c8f9370ab474508c93042ac798af1cc5ecb695913a2aca2a0e13a1acb391f26a31420caf4ec2bc4d9aa1821aca28b14e449c558ae91d2a4ad86924613abe93721a13a6a91135c35438cc119615e7991f20e10e8e92e19610e71879064a8ace96313544438d390e317a21c3c8b12722b8274cb1ec27c650b143457859a6e2d26a9c21c25fc6791f16221c558bf2d624c155593cc509372464ac9d858ace1c6828951b63128387086a9361889193b35c354cf0770d5154598db444244449391521424d95a4856311f17e41c6495f0e62846b8931562a53311f2565ec9f020d1f25e6588898a25e6a8951ae2668386b8e224e38cbf15a24e35c4bc8d26c6d93a13e0b25e89d0ab254838a9107194868889b617e7989b95a57864c2bd332747190d2a61b62cc649aa2669ca1e10e38c224a4a3a2cc9b91f12f35c24ec4a1e2a62ac719370520e4249994c457caf0ae8af5653306ba6a4dc558af2a424e7189d26e1cc6bb521221562bc6920a2ba5498a28a48488af631235ca992310e4ecd28afaf6314718a2a6a565390af10f49c39879abe4ccbd9926086e0e315621ccc8930979c6c495316248c4190f13a5249b8d70ab444155393041ece10970b324c7086b8ae4744386732c6744fd1110e4e49b91d27c384cf060a565784bccb25654c9b077222224868e336c1dc2c49f169274274d70ab3145988d0d72bc5249704ea0a4d9aa25e23a4853109b5545590d2da524a78cb08947c4bd392222746a86252f152708509622bcf30f33062c49987988729e4ec6795628a2acd713527457d370a126c1129a9c644424cdb41c7d))))
(br 97
(k 8 32 0x54d6d13a554be8e312e4eca29b72ee4f4b9a664e44d8d730e23e838838538b70fe18ce313635c4b51f19f1cc58c651635142f5871112752f039a3e2665ea9217abf9a30bea0e25e2f88313654c71af613b4bca9a6e076ab88f85e9212729d99e2765784a862cce89b0cabd87318a838afaa667c56488a6612a908afaae19c2b9391c695856490ae21594bcbd0da4446793948c2f4359b10a619431864a8a1592f4838792762e84eb3a20e2b9890ad4e4274b70f628c398648da4450f08f9230fe3b89b19e27448c3b12f61c4e4e30c62bc9590f4341cc4e89310e1dc8887f0d70ee978670f628c4bd6326648c17d3704393a71883a721925384ad451c64dc978892b438c1c695a1e5789c87313911954d3330e8f887a1a6d87989d11921a0ce5e86b9462424d57b4bc2752b0bd2bc888bc95a33c1823ba3e07f55c4d8630ee60c678bd4dd27)
(br 83
(k 8 24 0x3123543049b97a57ca28ab12f47c4fd0535cac8c92a64ac4bca343497a1a07e5e96e2b29c89ca6a21a3588715617a6a8518d52cc434bf0cb1aa9e851a0a0f24e49f3845686b8d51922aca789b12b27d110650e62ac244d516e27e6b8c92ae4344da6227e0f64ccd719221cdb354958651562fc4889f93e5a49692112a106c58919b615948d7b1231e45cd572fa2665483fa8a2469da3a14217a2a4508b316a4b45b9c2276488325231e448c9d13328c4d51115a1929882e9355144744398258ce304ece33049c8db1c21221825e9aa1aa224c90c9434af14515525e7190f23e15e9b91109f32c514439372ba2444756b4ac4e89d9562ae5186aa6623a4da0e192234489112ba2dc5587713e2ba1dcbf0b32c69886b0e14cc4cd4912325428c9a90d13e574a497a0bd3853d0e113e4390511f1562f44d4e34744749793148447c9da0e24248c868af26cf3)
(br 90
(k 8 19 0x1310bd29221ac4959089544224d507d2dc4e83549f16e3c97949c569070909124dc41c5cd3713f51456952112718d568442907256664908b72e21144a8a91e426c514742443549f16e2ac254b144417a98a7224217a5b935196274a282252335448d1d1451569985b92a1aa598398d541c2cd1135c32c839511e628c4e8c512627c3c8a916417a1c8b32660ee2845913a0b31366a95321e48c2e92f0b328c790938f33555d0f32724bc8507925e5b8599371c6146978b71265486a8bd4ac24c4ac9f444e1)
(k 9 26 0x27247ca29822dc57c8794f35c47c549561aac58cb0af4bc4c49393b38c4ed530d50a92bce11531ae69c2f4e115e4bc4ad4515247471a7e1960e1354b30ca254548af12f38ca293958c35c88a5a1c647c214e124213e9c8af0af2fc1c29aa2227e6a9e624e36c49c70ad69b85f8e126a4846288323a35c6d92b166ab818aa78d72bca496309f3543b95d28a4dc95a0e2622a64c527246464828939e621a38c3495355438d7f22221e3cd4915521a2accb9ae2924149893618224e6a895a6a24c6d9311aea28909672fe36c9aa6e5cd3b25a4fc959791264c48898b2d22a46d8b72462246591921a5149ba3e0b15648686906d14644885069274628a9093962c1851a6e38c09d56cf310d28aaa8d726e26e8c88ca762b68fa5e0b349c2c49c8cb47c9b93e0d54fc58d2f15e38c43ace1e619e5892a0a947c5e92f0d532c71a0a0af354519b606d1a4354c5445410f314523258c9ca764b49b88e9c628a978a2a1e26c9092b41c17a6089896226e1dc559452a621c9f04da465192109897a71898a1a2764b8958e35fc5246a95b41c2dc2f45889d2626a8a498241c291571b113128a524a998248d732a421c608791312c44b8a91075144e99613b1546b9314e44d48f90f2be58ca98851314ed5d027d234aca992f26a8885653f2a64bc2a44fa6a28aa48a997b4349d88e8d525e0ee5e90d47c4fc8f92f41cf353c28c28cd50b12ac838771272244b49f1074dc156488692545084898a0912f460952152a285e8449565146d92b0bd28432ca926e25e55c6aad28e89593b23e2cc49ce326e4b4a2a3227620a98a7215e23236cd527436c9b92116e24c3b8a112a51428d3b0d617a5586aa0e25c328518b126e548548d5274d713117a55c9c86d9aaa9826a4f9312d258cd505d4bc3b8a11e62c65e89f90a20a5486a9574ac2152d0ac8f28883c92b4e4e14cc7d))))))
(br 96
(br 87
(br 113
(k 8 21 0x4496e48c48c890720a41f53912b2d4bd0f25e42549185e96e25c5093926406b474990d222812c4ad192f54909592a12c3e8652924844c8d51643ec5391d0b22ac0d65e93212c6aa7e0913545e97123a16e12c558fb4fc1d85b932688438439a22a29087511d3549388996e0d11653527e28c348bf0542266891d132564930991aa24c9c88d2a20c4558690952dc5c4a48b28885b82347d4d4b28932a421c618991354e48888d0e60794ec4a8bf10e2ae8c92748c30c930930d6246a5ad6246444389f62a4b31fc998912423445651925a594a596d09997a1a4a596d30ca489990f4d45fc688449329c8479aa26a988918962468e8879311564cc9ba2228c2564cca482d55c9191d3ecdb)
(k 9 22 0x319170c326656c9691116e344c794f2467d8298ab9864bc1f49916a3ec62a262229389ca721f4298c33164ad3512612c9f8b79e61868b8ac9f61672f49d91d27e5b86194f44462c4e4ac8fb44cdb0908a3a6a9c89a8d136cad87d86b4ac4ad110d152c0e24f9e61f68b85e8d111e315190fb22e93897952be9561115649091718a2448c896a921b6b592a11313e1a2958f322e1e654899a765594906887d2ca474828990962dc889562264994922e4ed6711d4fc4aa0e1a24648294b1525acad94922e49cac8c52cc48c889b64ccaf8a713116e7d8bf1115fca7ac625ea5898ad64ec4cc39a261b64d497899abe1869191912144c9dade2225551d1231f69f895a4e15532abe965165244829111494d444d8b0c547447491935232da851a9e1f698895a4eab83251d292242938d728e23a979172622269c94f1354ec570c3256838908bd1513449991727e36c4446d9f649cab4dc24c2ac831e645c264b108328c4c53704b22e6b8b397e226478559422324e4c512329c1264ec8987d2144ac9912329c484f30b618a43c5e92123411a3a8c545c1d4939460c61c4b52cc48c5644649944c988b309921e1f49b91a13d35d172a20fa344b736cd5))
(br 107
(k 9 30 0x624b103ba42648649491711950b1186b893a234aa9351955e430d6d1663495109d4641522cd350ba3ec468589b63eade03a8fa9a8c9665a920e3cc978851662dc4488d25a1c4628be87d27a54999232554a8882155292649510c34d43c89aa3218c4d4b312a1622343c8fa2a81ccc90c930c7da6211a4649102765487922e3cd6f2a2254bcae223465131292b28b79194145253909708f32429c930db32c3242c50f20e8b8b88c93cc36d0503e9b63245395b0b132d3f13511e9389c9f625e5985f8970732760e6a489d9e6589132a21b630d790b14e41cca107f0e64f88b9132cc5e5051f6468062214c90fa1c5712fa0413248d0cb5246645920e5e48c9052754515b276594978c312f22627c3fa6a36c9c91727e4cd37028d5727e9b8971e641c939894744dc518b724e1fc4b95d19643c4cd171e64d5110cb12e47c8392f10e4fc8793516e29c918f313326e49cc3166474bd0a708c9664b88716e56c5f85393e1067d88f1231ec19d1705992e3b87da720e68985089743c3ec5985324c25c1dc4fcfb20e4f91911e2fc5b8931fc29c298772b61665a8911f65187d8b595f2922d6a59674cc4656315d44c4ec9d2ae1124b92f20e43c2751736cd5)
(br 97
(k 9 26 0x5985589d2a6256538d104c52b1dc7f2de36c9da9625629883079a5612c9d8ab1b62f83248b9134bccb0734642cca591e444544559f60a88fe45d2f2da8f88b9c626a8386d832cdb2f64dd230c644c7d8f309541c41ca991355c234689352a6b685e46da5e2741ed1f4642265e9110772968f9565182f87f27222428cdb20e47c319371a21dc8e8671c61ccb706d8aa2d455859847aa607255a3225ea286d88e28a2cc6d9390ee5b82243bb3e11e6489923a0be2d9490b35b49c96b2344bc2ad352be2dca292b19c464e326e0b711954c9ba3e16e888b7af62acab8cb28a11e718cfa5627683847d1913a2ac718b73cc318a492f45c57c8d0892be54c8393715619cab82f19638c571cc5ba2625ea29772c620c539490ad8d67989a9c617a918b9a8e17a6593709934444d57135444324558994744e4b994733a5248893718c554ad8e326e8b82dd8b4ac3cc9c895a2e36c658e32924453116f2be2e28f8e315a2d48e8ab20a3cd6d1fd3304c8b725e2b49892a1e65584312f3444c56b0972f45089783f97a2dc4b8ce1a244c5fc344fb19256d5723c0ea478871062467d8ab2561dc798370f61acb31131560bca48f328c2464795716f34425ce30c64ac344650d12742ccf332c1e6958771a28f87da6e22e0ee7192f0e354c5187192a1a28f88fa6e23e95a229383f8d103e8d10ec3194b11a1fcaa9490c91622243489911a41450a564e84e99616e3388891e25647c6593909d41d2104789d2c44885891f60caf88c8ea3248285b9321ec4988709a8ce568478630ae5185b8c92321e9b61968b80cea491912f25c828a9a224e91f2725981192722e12cbd03f92b29c29cbd0872842849707f3242548d2da0ce2f49a9392b22643f9b617a5a82e85b2e25ec3a91716a48c25cc908e4e45e96626a2f51938d0f)
(br 137
(k 9 29 0xa923a32c2dcd107d5bc25d530b6196878bd04c89a97a2341c89796e4c41f4879520fa798c927604ce30d10fc8f9461592dc2753308616c9e9530b725cb793917a2b4db0659324f8329f621e2dc3f9aa0fe25c718bd0b63ec6a89f1a42563393d16a2742344e9462b44b9661571f44c52f2726a48e85f2563244f9450d24cc6da6e1462666d8b313e2d42f4971f63248283e8ce4787197e1393441f48e9524644c85747d2c482893ab21892a4439391a426a6893e1fca59594d49693b2a63444cd1d0d14bc2dd4f07a2141f4451894c41fc6907714c7d83f13e2d4478390178fa23ca883916cbd05912e3ecdb2ac1f69185f0ba4e49989312e1fca789c9c60e41f4db0cb14c254b71122e2464d117e27c6486915409711e4b4a29312729995617a598658d519c498e312a1465f84ca1e2a67d8a596317e2cc8f92325a15cab9330ca4dc4e97928a354939a22a63544c893a0a5fcaf84c9e6474468fb24624cab87721e2545f8fe16a1f49190f10624c3b89904ea665981c9a213e329311c64dc6a93912a1aa5fa5616226643cb317e11a5585336c9106887d0771125b4bda3e5188f05d1a24bcab88f2a40ee5196e29625c319c61a24a89f09f1a25f823c7d0d52d4b30d136c28c28c28cb354cae871a56156798931b64c8c912f23e1265f87f48c3cc908ab1b67d82acdb1262546892b13e6acaa8a32ea13e2cc6895547ca79370be8b34ec9e8d1256465571352a42d6548d141c26aa78ee1451663e97d2764f44c957352464969554bc4bc4749f3240b159d7d2d62fcba89923e58cab92f135342b986b27a5546d55930617a989374e4276ab9f62be2b2ab8ab9962dc7d8bda7241c23ea7a6a4bd054cc73)
(k 9 28 0x3e8d61944481f4ab25c3cccb10648c5f13e53c2b82f11243c3b88f2462749b96211e3c84e89f132518588790792ccb5179166274fb0cb4bc264d510f1594bc3c8d52467185e92a2562465992f26a2548b97e16f32c7192b22e4449189d2f24dc4f8fb20a1dc5f8fe3125ac979a928a4dc3c8b32325e47188ca0a688a789911e25e658479660f25a84b93e2541467192b276688a589d996b5847a461c65f8958bf02b32d170b31a21565a8abac623c344a313b13a918990a34dc4bc598bf146718ce0d138c8f94f2d61fc4fa1e438658a30b12ccc916e2222a63cd35012126189890b305336cab0328ba2c83cafa0ea4794512738c27c4d4db16a4bc589aa4140d619627c828baac8a31054d49b86a9b603a588292f4162349051592f43e8b526e594bc9516a41644d4bd3620a4c487218a0b2234598c557ca8a722924aa620931b513e5585f91720a36cd51665d427d652aa1124d57d62424d451451b63484ca6e27e25c7305f9a21c85eba20b2264e899112a514511276843ed112622924d45f8bd12a36c51ab21c657cba9571465b4468db1124d46aa660d2444ac951132254689313222247905ba8a1662dc47cab0793542ad2119636c264a35640bc3ecdb2242aca909514b0bd492ae11f0bd2712f26649d3709324e71825ca916a1ac508bd1171a236cca835a661c47d9112ac29d570f20689aa8f9461f64449092b49c4a86aa6e1f648c4cd4b17349c2dd550d15b49b9c63f8fa3243cc6594f1064ec32c9716a106b78c91320c524e8b8b52cc59ca312714f28ce30cb1e638cbf03e9aa25c65aae1c69b9230a327e12b625512462a4629b615f1fcab855a9645ca721d1d)))))
(br 90
(br 87
(k 9 27 0x1c2244689070ea09f0e11365989328e4bc5ccd116e1a21f9aa226839111111ac988444d13ec33c708d1214354a4859ab24d4989c62f2618f233ad48893622b2384a4b120712dc1275641d4e323a0e43e9124c422535187244d0b1216e688428420d4839231464dc6a9491c25e81c85e8d62268688524618c1fcd10a12dc2f48f13b0a4156359c22cc2ac5e8e30e22849190d16651891a6e013284588b70c26a835a220c645c4f8b31134dc0e4fb0bd1a27185eb02142224598715b43f09b0e4ac8b711e8993b2ee55ca490d14e0728782920e2da57c62937292999111c217a7993f51c224598488c6384888b730c988588508d1354918510b14dc144e31356843ed170d13842e6709664c43451111723c628c31e41d48689106327c3e87090a1673848f03f9220d67087d2f42f471112314594e413e1aa444d111e2545f8c31223c8892625684dcbd0630f66a89315619e24c7096607f24c93a1a2b27d87d8bd45c18c6249b09f51c51d2b272256708709462b46781ccf33ed230869234ac5983f9c21c22ac3193745c499862568389589c87093a5989f4440e34ac4b8a32f41c50d2dc99)
(br 81
(k 9 26 0x2cc4bd1312a2265494f15947438d491954342cd311f61366589c9ae30c2f45b4411aa62c6b91126a16410c0869c97a7090723a07f3548893517a4c54909b1c4688a9843a6a26c4987716e38c4d4bf0919aa2b441d39344344cb0d54346b8c31e435c3893711d21c4a912a881aa4d9332a2254619351e5210cb16e136688cf26a24c3d89a9c221c21a6aaba09b434990ea1a28e88692a1aa33c6b8f3196888438d50ea23c998a71c6254444992cc354ad0630931ec524a98a921a41c9b0772cc9993b11125c35d1f07f3cc4449d8bd1323ccfb06312e258598fb21c17e3f95355c4311f1ae558918bd1f647c8395721e49c5b89515a444c30d70bd015434689362c4264b72624cc35d3b19e12c3ccc309b32c4986346321e438689c207b47c6790718624c3b93329632c4d8e6152254438992ac3cc9183457b0b48791f2762926b8e120e4cc8991e1e647c3451126a7d8978bd1665645693921a41c2594938c6758c0438f23ec55b32255351ae2ccab89924e332868bd0790838f28985312a55c559272926893e0d53843887f2aa4f4a08bf1ae2ac2c87d0ea2c4908411115241d4a48ad0e24f8b72b22548689909930c9d152a09710bd384598712a21e49b8c3362254568990716042ad311493444d42cc9a92f1a256c98aa65253911313624c9a895292292689c617a264750994445242b4719a28e89d09b8a91c6624988c34744caf215d2a44ca1a21a5044e8872ca474688952252d)
(br 75
(k 8 25 0x24d8910d264a7a1a44ca287724217468a5e27c8b91f11f5e44bd330992b44d4d5157266a48618cb1aa2ac7193513e8388649c14258c6a8861c455cc509938445d3312a2c4429c524eac82a43188630cb70d1132888a4a1e132132574958d126a1e647854996c38710cb2dc4348915138c32d0f0892b45e5071aa1520ba5886318aa49330d11aa23a4d8689c22a483854996196524ac98a1623886896e20e2c4a492a22641cad58c264508911c2888ce0fa10e208d11122dc4a8599c24e8998709e6099514718d50d52cc3cd1f1c233299a3a17a354aca6212f5645b94b352525270710f31c2548b31aa6b84c4d51ae7d8988a10e2244a98e14453f)
(br 63
(k 9 21 0x2f223a3c8bd11217a6582e8ea0e25885e44487961cd88622743cc8b92f2640c6339890621e4689aa1aa56433a9213e545570ab0bd0ea264cb2a645c3189a8c4a2e1324e8b74bc19cac8b70f63cc5e8610f26a81e4f325652d491212925e4549570c5630991961aa8ba222a65e9311c24ad6312b2263846710a2b48891d12a1621e6708f217a4c830c988e12461756305224c1c8852222644a8e60952748e8ad8bf58c1dcab04335468a2e1aa4f81c289ac63ec79870a4e21458d1d091264e283115a5486589d35d3309f0e3384399270932dc538870cb35c21a5898620e254588870e62dca98d52f426461ccf45c30d1143c47c7d85320e2f45b8bf1ae48c26c8e8990fb49cb885ea6633c6888e92624e4e88732c24e55a6e54c49c5647086b2f486851507256398909f61aa9e89d073254888cf11d24c3ec838bf54cf305497a2566889b99e19e938fb04c9564d82ac9b32c52465a621272f44a97e1c26255710f22e48c9a9491f632d3938d3f)
(k 9 31 0x14711223c265170d62e8bf18612418c990fa21c3892313a2c430c895643cc4b0ac936174a289d1562cccb00e4993ccc8b52254688658899e6548a8a1a1960cb2a45d4c4274448a94d410d564c885d1224bcb31c63ec4d8c50ea2c46885997e35c354cb1862249899d1e42b2ab8c30872ac61d2336256c6b86aa6a254ce86197e28ebfa9225e3544f8b1a929984bd3f0c3524898bf1a22ae65af2152132bc9492b426444c439aa254838a91ae26c524d10e131426a3a99611e2543a88926a1c4868d513e21cbd0d713648c9a8e125e26424cc31aa2546789f10e58a1e0869361ec9d9412662a48e93544c4e9371261527186a9c213e798fb15630cb706a966344618f31592ac9b9a90cb1665646b8c321e27ecf8933064cc6296f1e64f5490c31aacc859b121c29c8fb4440c64fc3b8a713a65854966152a48988e24ac6285e9361365644e8d526432d070a9132544919c626288826ccb15c18c629860ae26ce109d27241c488339aa314709110b31864c833a921e85f86a9562cc4f99f186079384991631e6628b1a1e0a958c8f033952658355631322444f8e22c6196cf959156354988c325e2f4b70c09793846aa0e1aa30c5baae1c235c388c32745ac47563332274719372f2968264e10c552438539196344388b74442fc354790852a49e8951554bc2144920e1f68884a97926435c890995253f4cc73)))))
(k 8 27 0xd1246266d79591429d8db11e5e46289128e6a96726224c708b72d648cd50e659cc38570ca5e4b58b70d136c4cc9315b126146b59062ae4e85896b26652c628be0b14346b133132568b593323d1306296688828e2b44994611e5ba263149991153c1aa998b335c1aa9583fa1a13ead88f2ce5ac498e129e35d1709888ca765994f15a5ac4e94e1ae355070c4a1a23c9c9791923848291122e5ac568a720e4d8888db22e08c8c8952424d49d85712b1662dca4883434b58a315a41c5f48f30c264b89652da1f44d4899a212c49889a0a52454459a221112649c935564444a713e2724cc8508f222708b394617a264709113549f85e8d54c44e54f14b2b627c4991126a83848870a56256b5913232222a489f9361322f5590991c427ca3126222258959273545ad0733ce3))))))),
(br 129
(br 107
(br 134
(k 8 21 0x4ec2fca08f75dd3b0fa34ca88f727cb58cf31e57c2d25ea5a1125a8989692924e414cc90be2d44ccd51315044eccf51c2c47094f2364c53f14125a4c4608969623558907d2d24b435579192b289d8c13126444d8db2c24e4698f729c3128d83ea8e2fc4f98f1b632c1f459ad6166ae8a2ae22d453a3e12e4cc9d8b513e34c4d8bf2826185e8d348433c2ae4f93f4cccd989133504598a7a3e13aa884f8cf23e5385f89f2d4504a48ea0bf28cc34d42c44d46d8cd2ca5d490a926242d4450a9184584a71211aa3a8b29711e4998e11495e4484bd057a6629c504a90613344cc712421142fcc132523)
(k 9 31 0x9d1e4b519628c579712ea27247861aca13ac488ca8213a348cf1662fcb49490871662344d4bf18a5485f90a312668710a70cd17e548c316a448a118211f2760929893313a266b892151450575182624918a12c4244549a92a2484c08c32f40bd38423d2d242b093510a3a8314548b123226c4687f23e4fc5f93a1ee3892327609a514491863042e99205d2a4485791863dca88511122a27088d13b5a51d2222322229c8cd2ae304bc8db12e2cc53c4e4cf9315d46d89daae4f453c4889711e7b85ea3a162438919662746094e2fc4e51f0b12722cc62a7e15e2fc6489b29217a4648f9452a4889310a94744a8a88a333428cb150431a3e91f0c269833d7f11e47cc308f8af1226144a89d1a64fc6d93d16223d4122257451c8f986192629c22ee33c33d3b1124446696d28a5543c94923a17e4381c54f2922ca9c86788750425cb5ac629e4ecf713d2ca56d7d11955c1751d0d34444e96211e2fe9e98618351d1f2d415e2c45a8661a62fc490891d42f8a113a29c598c119a262554a291d3140ba334b126229c608b318a475490bf30c384448c53251746c52467c2c5172662343a9790e22744cc4e99218436d351334f416299a422d28e8908be0452c4e11415442c4628cf284314648b128caf07d5744484ecc924223c8e86318a24450986146384b313532a594a495127a266a389991730c2bc2fac62fc4cd3f1172668e861a7609a95e3e84fa66a782c5492fa4d4b898957430c28517324c10589821a46592127a2823853914f2f45f89d312324f705d12127a918c326a272518b312e2745088c89b30625ca58592863dc9aa92302a382c5190794e4308da0871462589eac62843885913a4485993b2962fca28b59ee2457902e8f60d49f2d4d5))
(br 131
(br 106
(k 8 25 0x9a85da66544af27e15e95825caf1064bd3b5643045d02eab2558ad16a2b2a289d8508ee50d3d07924c0f2678b552c5e81a4a148420c5d92b3dc242679621862245099214f26a4cc239632bc4b9211622f45a8d30ba2eca29961590b2324af2fc30c9e92112f284958c927e50c4994f26c2fa658a11621a6b58cf0f23141969793b53cb4857986224608545592fc50ca79761761751705d98234c504f719e2fc57862a961869d850afa9a8368890e22f4b547417a698772663142c45d0792662f4c316a1624f8930bd3dce1062a3a1f4db)
(k 9 32 0x2a44744ec4f92f30c23c438d3334998f754c30e4784710e51c4649726a4745487f1364aca58832d444423c4755915a3245489da6a2655325636cbf12618634c4d92b0a936ca711d19a11e6189d9c24aca39460c30db474ac8478f652c6496b54c9599e11e1f429cd353c1ecaf19619a5d85f88f19e564568ab8468b11224789730ca88cb1b615a7b8348c2962564cd0399a630c4d8bf1b6538698db2e625c2d4e11962fca39352a45ac6697623a17c549d512e092be8339c2564474f70870c530d3b14119e2ec4d8cb1864888e95926a30cbe861a721c45694734c3145a83a17630d610bb5442b4cd195450e116130d5915918ca58ad4d43b8c5182096a09770b22544f8a911a53c29ca08b517e2a44686b32c2fd630c34ec30c259512422543c89110a2b4548cb5143849b17617e29cc91b619245ccd07715318c9e8db11a2a44a92d1425ac12d99192588384c319a4ed110e115e4986691111a2a4498db0cb3249d8af26a0cb25c6d9c212e9584cc5893d1b658c9094519a658972be4ec5aa960b153c4392b23257c908a311e29ca28b519a4187089915d2be958a911e69afa4e8618a7a5e4b457c9b12d3349085654746423d490cd266a98a387054726a29c9992f2d6ac949296958af9471333351f0c119a0ea5789b0a323430cc90bd1845a89a0cd2c4544991ee24c6d8a95145153f18b2d25f43089a952514958ac9864b45a89aa8218b5a53d11f296c485151f524244284a95e41b45497926454c9593d4fd1d057a8e134a986199a3dc54cd30af52c34c7f0f757c6049a9b618a1b830ca892b65d2f12f23e478619474f451c9991f53c0be698af23e3153f384ab))
(br 123
(br 112
(k 8 23 0x16646c2cd3f1530b53551f07d166c58598d52fa51c91ae65e9192f2254549350b32d42cccd28ea189c8b331446447cb327a5589a8a92c20ab46c2a93123cafa9e16626cc48bd5744185aa5613a28a27cbb29c26c5a8a19062749184fa560d65589f8b61363b85a99a45c13e1b4bb07d2ad1f04d9aa1ac468970ee5043488f1124e455a8a13e2a4a734c24c5e89d1aa46c9c8912ae5146285a8ab3346109f0d313629e4796a4c82ecb30a61765399225e2cca311b0bd4e4a78d516a1cc558991465785583b9922c44ec7d18a15e4c8d317a45c2f95d0a920c4d83099a28cdb)
(k 9 34 0x214568c117d29c3c842ab24e4bc80da2a47d1625e54f055ae64ec6793231a178a593a31a6481b58d0fe53856d3b2561f4628cf23e518b314113953c649351465e53109e87f192a795b2962841329c949152488b345c5548ba4214e25ea796b15b2428b95123257c9c8a1a7647ca392326a185632bc2fc53d4b2363148c8ab166484b503e8db11b45cb12f25c45a96112b354308a393248c9b29e23c62a76464ca9732b650c8f9a733262c5089f0d21f4be89d976584678d30d632c59859ad61928b83095654cbd15b0cb2321642e87314224c4e93516211c2d8ab1921fc5391b12a2a46085393b2ecab8a353c6d8b31a654c8709b5141f416b1949918a4ec4ecb151432c5a99e48c514db1666241a6a7845c4d4bc8f8a7a8a54c4992316b36c47d8109b57c32d3f0a28c4aa28f97617628c53d612fcab04cafa5789693d2624ec4688730e5dc9787d22e29ca784897a15e6792b0a12f2be89198a166b58db46c2b2b9895afa5248d93b2465ac27c678ee1a6af9410992fcc48558db17621c65a3e19630832d1f25e2fd17117132629aa8e8588589561a4468c913a514608a08aa952262a993f27a25e4489d13d262a28a396a48d17054b12be84e8b55e454c4751b18227c5894514c2a50d02e96ab0826d452a64f44e8b53226a4389612f234ca88f20ab5d4609412fa274b085321a325591751825642c8492c2254bc8fa6695d))
(br 139
(k 9 26 0xb516a315451422cc4289114f23c3915223a6084693a28a988cd2d217334d53039136398439392426a84791d1972ac2acc30d31934d51f1452cc2aca79455841368e9aa262398ba10e53c5689b18658511069a8a1cc4e92613a9182d4cb15623a5b4af97616a304b304e96a5089a85d9369885e8ab2a44bcdb11f23a6984d51d1b61624e864a8a47d4315f286182658d317c5f4a289517a264274a10cb2a45a8db0c32cc2ecd50b51d42f9c24b81769894b2be35460ab68d8568c116a2f46295329e2865d87094b34c6a439a3a20c598a28d347c5a4ab0cb30c47d230304c32742a4e116a4757314f46ca70b6a3a5ecac8a29a609b4c55318a16a32cc326a182244ab08d10e18a4d9521762a4305592742226084c96a2f8ac8c91562d45682c92211a548d311b1a68e8c53344c4af8cd23c26a57c4b8730f21244da3a52cb492311e6a97e36236225ebe8a91924e981326284ba9391430708a1274cb17e4e4a4a662666684ba6213ab18be85f634b491d17d4848f858cbf0bf33634c6d9ab36a6645093d5cc4d8b491e5aca588314b29e4c4cb14f5f429ebea8e23e5f4bb27e2969995612e53c324bf2e62da918db19a2225a9770c552c2cca713158caf94714127a4fc5a89b166978b58bf28229c599651869ca3627a2d626a2a91b24630d3908763458843a9216aa38b1b12236b49332422425a4658259322fc4d8b147426a5054f324524db354af)
(br 103
(k 8 30 0x23a0b5244548e62ec0f2a299a10e19647c730b2324628b31424c4490bb8e6cc8d888e8e63e88e8658e650d61053d1d1cd7d32e23a5fd8715e0a72f2a792b1a63344ac34ca721c5d858a3e3240ecb695d2d65fc8f8c523257cc393b0be5985187d2822cc5d8a8a3e325310192a594e444299412bea793f1665cc918bba3e5789e9312564ba3613b19a21d1b51c2d42844889912e578c512b1dc2d453c4b24248c2e8c517a5143b99655c2d4bf0872cc06d21d4f181474319460fa5d9aa16928e444cd14e4783081469589a94e14e9da9e32c5d94119a578a3a7e162ab94512e2fd0d4ac358a710e60ccd85b31661cbd8cd23a5045982bd5923e0b43288d162174c593128a658b091f58c1d851d2b57c54451aae2ae2b8978e654c47c7b11e1625d895a762563351b0870d60ee514ab89732caf91b0ba0ba5386a96660446c4d23254c9d8bb11ebe847c5b08e4ac69ad6444c3)
(br 143
(k 9 23 0x23a9a8a30c30619aa3b8a090e10e304a32d2ac832cd553c28c9d0959aa49830d57152a29310ad1c26683f95729e5cca09575dc668a098666c43919352ac85da6a0ee2b830cab1a615da7106a98a7a460bb19a15a99aee5746a9c736c34c4c55328a2329a8559b62d6a389325a2cc38469a1a21aaa8698db274264618c13244d44f93123a2aa97b0e1894352329c0db15334ce12322b46194e24c918cd1aa4786a8438a60c26685198606a54cb50db65c4783ab0e10e558264d519c30d0d0c30c3514869233261229894e5f82fcc92ee1f45e9312d651c488d51c28d8c68a08d50910776349914162d77091274285990bb9aa6c4498db19a62c7d0932d428286ad223c9885a98d2d225e618c92624b86da361632dab488d96a21c3d95912620c5a4cd29e0fe6985659f29270ca89753546d93151c2fc2651d0499224b94f30e51c671411aa2545e89916a464a789323a20c919351b62cca30ad89aa8e619432629084b8d51862ad330c92362aa659311b65ccb591d29caf)
(k 9 22 0x30e1661fc9584c8ae2e6a093b65cd5861d69161484e19550be5044e88f1352d48d89b51c17a4b9772d2324988cd2766aca3a862ee51d23018497504ca865a8e6d8959262825d8b69590ee19c9191d1564ecc5a666592311e11aa39692860fea5846b164349d91b07d4ac26c671735fc5a93d2be24c238a353c53c5684cc2f9c23148eac2133274bb10d26c5a8a30c92cc23cc310d29e9584d96129e4ac4388e14b32c7323623630c30d615cc4994e2b215e4b91d28a334a09532ae0556d54f17f15e5a82d49726c15cc18b0a3a2aea78bb0468ee66ae614f19ab98af1965fd3d0a795e47455cc319c2a46489928229ea893521c2aea7a562761568e8cd1352ec6d92b06296a498c361c26c2da9189346c5d8db10d32c4757315651456446d4f4ec4d53d0c52765dc35a5653830cc91622445d8c109a95929caf2821523086199a4e5311590b0b2e122b998725c958aca9e2765d830aae0af1965849593223c870af34c48c308ab9324d83b8ac96d4cccd1351324cd4513b5742f230e55d1b0931cc5e8b11aa8e8869612bcb54fcbf)))))))
(br 123
(br 139
(br 112
(k 8 30 0x23c6d8bb0cd2dc579990e309eb125d8db34a1225997a19a328a39351125d4bf1892624f45ea3655c2e88316a2fc3186512a2cc4f8872a44985b15e4f4288912b26056102499a5749e9351425ccc089116a564cc93a13a698668584a92f4698d233a4d42fd611a63c85f86d96e23c719322ae1328fa8a15e47c8d98a1521dc4298117a2ae4e8970452ec4784ca8a2a65142ccb747c2743b8952b652c959750be1fc2a4831262565b9451322565faf6236214af324314578bd17627cd50669c619c1b89910a1525f83b95e2343988d8e32866d86d8b318417e5798a15e9e85e96e0fe6a87192f2c254c8d8bf11f53cbb0cd5143342f47f34d39)
(br 102
(k 8 34 0x13123a04d88a589534c424d2b31250cc11556743687d24e48c4aa92182bd93d06d1625154101b9520d21f47f27a1b44aaea2ea4749111d1c424e2a51d2b42358114f11b2a64c4a2aca2549ea7218936c59079196288ab8434b10da2553923a3a82e94208d0faa096d30225eb889d1490c46d90d0b22543694527a4e4890a9044ae6a0afa28a0d26249c8aba7e514b10b10f2bd85910d2e21647191210d2a65c4a497f24e25c448912ea588da0d24eab207f15a5482e88d5243a8c204911f17437131022b12b68a11c4d48ab8b72e21b444879564262b898208a9e8624711421749e8c20fe2a4d893d2562ac93a922fa5645245586ea280b5492b4c912f1625649e8af1231c4b5)
(k 9 35 0x1963b8ab136314284b115250c498b707f1921c42d8c088a18c4a86d234abae68694f2ca26cd48b727a5789f12a54ccc95d02bcd555c4f89717634c48a921621e559139192aa8b1afa0d2a0855d5f069244bea6a182324338648673544a860a7234c228b218a0334344793534e57955142192be89b2a638ca90750acaae5889209208a355390b26c44d4a90523246d4c411e1b95925e50c9589b0fa1dcbd0912aa2aca998506634c52c7f0ce19259854ac65ac5b8589361245e92329c2fcaf8b7264284354c91365743c8a90d52c4b188f2aa38ca9a422ae1964c5393322ae6498905b96d2bca902695eb186aa4234c4b8c226a26d7b09a9964389a8af8b72fa4da8a17a5a828aa498253ca09472d6192be89f2ca34c4e8469761a65a8698e335416a598d52d651c648bb2fa629350a90bb564b59490bb48c4f8d328e5e84d8852dc0ee2f82d8ab1661dc4b94f1064783f25627ea59960e22365989d26a18a6a8719761aa5089f0bd07f2cc5d88f14b32cab2440fc3f94f1524c49a81dccb1c62ca9792121c95b1e14b282594aa8a5ac261cb787516a2845b82454b2a4cb0a746c2ccbd0d52ecaf49c52c2f55b18f53c1fca78b74ac4f93f15916e5f854aae5bc2f4b58bdab2a988d8f22b2a285499306927ed499618236c4d4bd13e2fce31212364c4ac95e16e29c5d8831222fc2f45b89f156358af1b6156659450af2648903eabe0fa1d5731595544898947c2fa38c5695f4d4d50daaaa5f4af94b0854f438dc913510e264be97325610ea795723652c9e892354a10559271969a92b2e6564c694b0b56a4c79bf13f24c34ca111f36c49d2113538c4fd5516b54c6a5451310af36d1b5251d)))
(br 90
(k 9 24 0x28426a3852b0d62aca987f0f618c9913538c4789d13f2240991b4af06d1f41b4592921126b94519a5e448a1a15d2c48e85d2f24d52111f5041f89fa925545d0f60921c53505e2b4c4899065a7e978558cb2c44acbf0c6256678708b7276284678cb0f63344989f87d2461c4b1141584be91b23c2c52109938c5050d2a438ca992d1525244ad271ae484ac8754642a6489352764740763f91d3043093f14210a9082ac658bf24444c2f06316e2fc9b1274ec23cd72240fa12c9b09a8c68985d13f07d1a6319ae24c5842e88521a0e4a48971425f4910908e25886bae254838c2e93f25eb18750ae46c58c6334a2846a9c20fa2a44b89514202e8fa3056312a284524910ae0c856491091524a98190da1d4031410c6564179c223a2fccc895146304710710c62451903b0c6006498822c8245492bc18c4fd5915e46cc091d2a61ec9904d90a1ec3a98118752438870ab22649082d21a13635c410e12bc4351f2a62288e8a93025642c89929e1ac4898b11d15e124ae9130c63547107d28425e9093624ea1857a1a0ce9d8ac857a3a228c79c29597a0e34741fc1fc791a66a9611566244d4490d73045b9191951563a82c89d8f270823cd71225e81f8bd1c238ca914943461c8ca56232334ad09110e4c86a93611d122548ad13a5e4289191c25646086696e1263047909b2646b05f8f217e1c25e95214247c919195e45e5451821c24c94904796d2565152726c1366a8e135d5d27c2a28e84c95e33c52457a362265586790e19b4d421d1d32c21c9aae209123a33c9910ea0833c992a45d823c993141264c84f9824d84b8752822a4248af2264647d11d35c2b28c91d15e46c30857932232264c09212ba5c4b589323c5749a89b1aebe8608920fa5090d2f40ba5591b3342a44acbf23654c3351f14235c464bd384b3)
(br 83
(br 188
(k 8 20 0x698cb0ab35c4c8a30ab4744784d4a938c475570a4a4ea288eab21ae9884d4a92bc6a82649f152488d1a361524d8648d512f2bc4f9531362dc54d1b43454ca19612425c49693909d4d48682bd2f38c2bd3123a192464d72cc32447c9d9451222ec558b34d4b08af2ae2146a9c21c21e428c57952286628ad1aa18a17646922276828a191f21c3149917318a8d8354c91c26b8488ab07e07c238870923244b8a5aae1fc9090532c32c9b1a61c25b8708d341c244568a9474db)
(br 195
(k 9 27 0xa492b31ea495533e53caca3a4e4565311265745ed351a94ec5ec9112727426d0d09398226acf8bb1c6598c912b0989c6256868960fc4988f13a4d4af0c92c66d8b708ea9231a9d9631362cca19532a2564979390bb16ea783fa6a4389392b05f97a71943176256bd8bd93a47c34cab1233549d9c226a47c9385993a2ac53d0d18d46cd70369aa0cb3545e86a93e29e7186e0439aa1b88e302a98cb93b4342565797e19697898a362764bc59aaa1921b65794912f4c48d8d721a2625b860a3a3c82cd2317e2464f95325e2dcbb55c4d434c71a3a23cbe95117e0c434c3f1c22565b88f96613e3688f89618c498d708523e24c648d736c2cccb0d30872ec648cb0d3384aa85596638c4d46d9391fc5f54f17e3b8a8a6213a36c9b09b4354509397a15e8e8791422c44793513a126648548db0c65ac0f96f27612e5788f32c2f43f2be27c3551f13515e5984d89f34c1364f88f2dc4ecbf1732461841e5270c623caa91d35d21)
(k 9 29 0x28c56470a9e34ca289713a21c324b995d2a44acb32862568d82cd2b27c23ea78d528646c4f89b2b2514c49394c448c6a89f25e47c478ab93a46ca286d4ec47457d355242567088f0fe4c48d91f36c123604319ad4acbb95f20e414a491b23e4ed9513b24629e2f51f14527c988a78c646453d3523a2249c92f35c35cbe9611c65145f95320e4acac8a911e4c5210574c954cb288fa6a23e95854aee35423cbd2b210e4f8a1a4657c27c9b12313ed191d1453844d4bda5e23a21c708d70c957c5589aa5e27c2acb70e123c918fe9388e871a5624c978718bf2be18d352bc21c910d70ab4bc4ad1b2a62cc6d89f1366545ba1a4f9452b24e45f47f08e5249691927a1c23045489d922af95511f23ab182cd5f17c5cd572961c252cafa860be2f54f0db1aa2acd70a7a564d8958af9aa5784d95f17635c5794b1cc4ece311f15f1561fcdb2568d88d91e13b46c36c90a3e2be3542cd2149c49c8f27234c34d2b11f2ad050b32561c28f8599ae574bd89a8be292478438d727c5cc6ba4e2e64ac93a4291829e8f9ae8685e88e8d328a55d2b23e2e6a493d07350c8d94b54d6b)))
(br 76
(br 181
(k 8 22 0x5584f88e96e8f8519c623c41c9597f0ab47c2f9963242a44d99e1566a9362a43f8d519232c2dd1f3164fc44ccf32a58cbb9594341fc6490d13f32c5189511e33c73051cab0b6658cf19b4ad4f06a89f474a18cb11e2549d9a613b34c718911962728688f19e2b54502596623c44ccb13e53c3993b14138c498d519234c9d0c911e3141dc274b7146598d53842dc548930da28ca285f15a244588b31a6354658bd19e304db0ad2560b25e8a116623c63cd519e17a33d1b18b2562768d9b613a4f85e8db51caf)
(k 9 25 0x9786a8c693864a365dc49d590b344c525431434ec44d1f0c95142fc2fcb310e70c678d354c3248f859a6ab888d89d1a61f46a99738456c1dd9731418c28cb32542cc49c48d59192a48d312a56c4e9710b344c7089f28a4785491e6595b17e4ec8e854a3e21c7089f1aa3246784d85b3143842d85e92226cb304eaf66981a6bfa3e4ec6596525ea287187f254274adaae9f84d98d1a615656c44d1f1262fca39461a63484d8cb0bd31e898c913a47c5645ea6a4f47f08f10e26c6989d31a2d893a7e2921c6598438cf1a69aa8a0e32365148717a9d8a28de94624c6993b0d26046492a15328c6593b113514a4889ab2274b18c931a398a089b11b2f49f8d51c61366588fa8a4d4a48c917e33d5709f09f2744a8a110a25c5485f9a623ce15744fc595352965cc6486495e5c45cd39139584a198b2ee5b4a488d93551426d2b0a913628c488af17e63ca398b2ee5b464a5a26a4fcc289b276b192f43423e5f8a395e21ab989b1c612b46d8d11b55c4ac4da0a5ec47d4911317e38c47949192274c691f574a289a9c22e69f8a291b1465243d88f0ee938434a397e2843e85491e38c6292f2ac1dc9588693649ca299e12251c9d88715e62cc095928a6589593b34c564718cf05262c565731525f45ba3a152474a18950e32bc509452b54f0d320e57434d2b1c62a43145496618a9d8ad09d2c423cbd1aa3045249119633c4d9b615218a4f8a315626a3048e95738c6a85199e23a65862a9213e568558c124415232c912fc2ac3b8a32bc1dd1b0c1196574178b707744c384bf20a2b4648709c61c643855a3a33c47428d2746c4747195e5982cc60a7e2b4658a315e24c5b93623e15132caf9712ca46c678c516d3241f553135244325731aa0b2aca261929795d1368685784e96e38c3e8d51822b4658659223146789b36d79))
(br 86
(k 0 0 0x0)
(br 62
(br 174
(k 8 23 0xe30b357c70889a1a2be6d8a31270e31a649d351ae48c558d521a2866d82ad2324e5e53f12324ea491b15717f26aac88d2425252b0609624d44ea8a1c21aa9aa623f84fcb35bc5597a4144d85916616e49d1924638c2ecdb0bd1c48685e9625144649192617a50891a920b1625590a13549f0d312b2dc658b29522ec9693129226c6ba9e11a354c495f2260e4498b725a554a797915f282a4854a464ac82835c5b9622a4428f21ae50491a321aa98a3e19652442824e5493616e8997a17a3685e91b246464e10524a397a5489d0ea1c482ac21c22d854905484385792b21623c85d9aa5148f08f29246c968a12a24c4a997926a354354790b15644d4b0a32514cf)
(k 9 28 0x3f8ab97a334b9aae4d4a3854a0a10ea985916523c4989d0931e4414631054642ec951a416e3f8a94fc2ec628d517a5184a8b621a23c628cd15e21abc87113a17a55c469520c14d4828a931a74466a720bd685190844741a45ea8e24c4a90d1aa3686990519a274c691224451c54d392764749888713a4bc9a8c51ae4fc668d50be5e4e10d09c24d42f49110e1c43c8a391217ab285e98a3344e979135182468435390ba6a85e9195cc146a3a924fc9891d0914145116d147524829271394ac4a8ba97a2ca5b9910956042f5552f6464968479c22ca9f8be955474b118f07f09154c32c7715e20a9a8cf11e434bd26220a9f8baa9217a4648e999292c697910e275590698369232ec5b95716328c8f85596611e28c7191b276978cf0852bcbd0912541c24884d9122bc1788d12a4c4db13911417454d392c44fc87058cbb25e5e8449a64e49a8cf0bd28c628af0ab7441c84908a21cd50ab1aa2c49f08d1aabc85899a1aa36c8c93a2c62eca79592761d4468cb26234c4f8cf16e2c434895292334228589665e50d02f471a7e33c4f96f26a2749693b23ebd88507f25a4ec66aa64e44389d836aa61cc8c9396344d4a993f10644c91aae0bd25a558a991e11e5994629e36d1b1271b64fcb185ea0e2628d851a7623691a921622925e8b70da11a5989d43418c4f8571661ec469225483525ec8d8a311354cbd0d227e9c8970cb25ac48b0a3a23a24535105146bc86d9a927266491b1a106ab9520d24a8aa8cd0ea234bc9952ca8686b92716254d192a235426a164bd564715042cc6d8c51a663c5653f12e3346088ca564eca48aca1aa2921))
(k 8 23 0x524578b18e2274ae9452f21134d46d9494644494610a578771531b6598598ea0142141908d0b41465e8db33a24c578822ba2a86293a2f6a4824a6a1c436d4532436c315354e42c25e84493a2446793918a9f89a87134c384649aa149224cd0154896543549128a34c2249d18a33498a1a2d617e5985f851a3ea985e4b8aa68982fd3565caa85e8c62c6328a98a323c09270aba0ab2446693b2f29f82ea92165244468a34342cc649c6324cd20a0921fce10e16749d92f0e344c23c211235e423c350cd5bc32866a1a192388a307f35c8e8d8859aea48af617a0712f447887166c988e9b624c244e319a2dd610e1274324468e10989b60713253f17a4d48eb122b62f4969352e25f4ce94f2cad486d5750e233acd8ba153125490e3262658678bd4345542450d4e426a48cbd13ab091955ca9)))))))
(br 105
(br 139
(br 84
(k 8 25 0x28a3343ecfb0d65b93517a2544c8a2a3a8f8b9ad623e2b8cba564343d8a28b516e474ab14519c384bb16126ca581c4b111a1624e8991425245e86ba42093176a28b74741126693648c5bc5d91f2ac4753527c2ec2749f29c27ca490e0ee5151b14914e19c3e88736c0bb47d4510e5244751b2e65842150d08730447cd717a0924d89d2fc5543887093a584468851334e45689993217e5e89993146c32c6690d5244e535087284266524ab18f5a51d17d484af)
(br 156
(k 8 22 0x14f254ac8732c611f30d4510d30421a588e11424f42c91135c4346b8e21532d4ab1453542549aa4221a2b24a862d59485312543e86b1562ec6585920e1624d8831261d424c610b52241d485132262608908d728446c46ce12dcbd0ab10e28a2d4950e2434889213342249e87919a26c5cc5e8a2a3e588869424444ad5313229e838284c329c1cce1070a9e8d830a1cb0e29cbf0838d75ecb0a7e1c2176539aa06e4385082a9622649a8509c24fc5f8732c6584214d510e2c29095e3b86684d9c24d44c85510a262628bd182354db)
(k 9 26 0x1411553849591d1232f4939112c21551d54b1a73262c83a8b74d455495afa2da15e5e8c324e5153d0a5a6a554a993d0bf4748d86b8cb2869184f49916a6189a8894ac1a45889549d8908913a58ca29b609f2c4cd2622c2499568f94b24e50c9e9625142628f94529e4f493a82124be85791f5945048509d162658c79aa0ba93a504989c23550d18123e2346a93e2aa13a1a46da62888b18aa9632244d89f2f427c27d2712a4383547919a2b44289f17a8e8a08b2b489a8bd23e54c6a9454842757513e5899113352c5e91f0ae50c5591d1531cc439232560f266839a422626a8255691aa32cb79531564445ea7a434266b89211564348927e4d4a108f98228a2224393513558cb781c9452545e898a42384658e6165515612e623ec78af16f185334444c488538454c9910e5845a44aa4e33e6183b93615e254b5242132385452742c4215451f6314988bf2c22f48e9b623a27e6288ea3e584a298b03723e254c314f2ec474888bb29c36c58a621424d85894f121474cd2ac4fc1e53117b262708c30792bcc696916a504b08bd28a0e12f4850cd1c50d5642c4368610ab30c434790b122421d1b1112d45e817cc135c1cd210b12bc9a8609214740fa184ab1d52d46d86a8bd2b28683c8550c221465ad23a88e8b15140ea8e93528a58c6a92315e352999272644d4918c1a4e4fc6b8b1aea4c44d4958ab2eac78558a713e2b5690fb126a287d8af11d35d3d058ab2908258bf1ae1ae888932466088e9b6c98909110c21143687d15e5645a90d2821ae4344b94520e36c444af09f2b4b108d254cd16921a13e8891d16a3549084f97a21a24ea98d641c6b8b488695e4cd1b08d93241c609532d24849528549)))
(br 131
(k 9 28 0x1810bea29590f221caa86305d12b0cf1e51f2aaa99410d75ac26a4ad1f2dc2c47093a1c24748505b9565782e85896e96a6a4848288523a49c8c94329e57c959530b726a47456d5314629c3d95d2564845da3e21c16eb7a5a28a678908cb5ac4cc5bcab2bca90e119611a504b72ca484af8990ab4748295919e54d6109612a13a2a5610cb0be1f44d9211aea295114215c9322228a2a45a8151624fc9081ca8e24c259112a2335490a38c0a6a28e5894123a1ccaf2a615eb297b2ba142af84e8fe12aa28cf222be89f899a42292a08c31425f4b29592224782486911f11e448708d72962fca90d74841f4b51bb4742245a8ea16a1f4b11590aa6046b9392ee1643491d2c616a708bf19e1142d86130c24e4d91d19e2426b8ae0fa2c4710c330426c99047aa633c7094f16e1fc4c8b50c64ac9a87d1ae474589425e88f854c7916250c5d89b18a304a28fe0ca6785e51f2d621cb18a312a594991792fc4785f19a6d8618e127a4d43b88ea4253ca292719e162508a70752bc3c8870be544d5)
(br 143
(k 9 27 0x1790bba7ea796f14613e6a89714e2e6c08c48d52ec29d550ab0eecb84d4bb12ea29a761ca985683b9aa938a989a554cb850aee26ac581766aab21aa9097a1274d56f1390954d4ab0d551c2542545d132478c1a361824e8354a11122f458a1a13527c176ac92d28a4e91b2aa13a9088f12d43498941145474b196e21a46c998b70f249c2fd2112c2fc63cbd2368898609f2dc2853509d4444189a9aa1dc5f8bd11e2722b238a1a17a4ad1b10d29c48d4911d3526549693527e5b4a89492b22ac6a8fb2626d83b8951d536d7911116e5a5630588a73552110d2de36c9a91d2a42a46d92151c36c51c558972b650ca49412548684d1525b4938bb11e5e4b1b165782c47653f23a2992b12b07c518b52a4b72b22ec50813f514b72a4618a11dc49c6d0db5241f461828a9f96e4c4a49532a49706d9522243f86d15e25c5f8932b2c58bc8549b66143a8b50a924ca4a3616a2c85489d48c624225412468689c9051053ed2105b1b6615110a905493aa094f17e2d4908c3222a388e8c496e49cac8b528e4a99a12727c9530a46cb711a23c265110ae1324444497527463c9d8ce2222c84b0ba13e4992305f8ee334418690b712c3388d0f624c4f9522b2c38959111aa5785b895127514559874d427ea089a93230c6692e1594ac465352d2a384d4a296e35457ac60b13549587315646ca097a1524ac4e9752c65389a83f96e0fe61854a662665389aa8a2b24b56943415f2dd97123614539430774ac50d870cd5cc2dd190a71521ccbf14151c5e9b6708aa91b0cd0b128ea2888aea126368bf8ee2fc504a3a369f90513529c61867d3f12a5e86ec919622825f854a7627e9a85b99a8682c5454842f45598162cd7)
(br 147
(k 8 30 0xcd09d2bc2bd1b2dcaa85d28a4fc2c4cf13610a275430af5242ac9a9ae2369185b935214b09232ca57cb798f30a4d488ab2314509312aa10aa7895888ab24ec2554314226aa79412aa624990fb1332426593b14226c989432aabc82c4e110e1645192113648c1caba0ae9f89f9ae266514988a12aa53c7d9411aeb485152133248c968e12822b2b795d4644d4264af524514908439824145887924628cd506a8b11823345aa5652c29ca118a5e42d87b17614ea189b2aa4fd530a70b6276a299e4f89085a9c22245391e24213551ca7a664ecae9432aa5042e8a316a16a9f835c669211354ccc193e21d4513524291835c9f2465845146ba6a384a714528ea485154113e3848f050a7e8d84d4a727ea98a0891a92484be92d1424145793533ca906b15925435d2130a3eca18232479c2ae85b91b05e0dcaca5654c23c3e99e2a62c4d50d74d42d42a48f1061dc4b85b4fcbd)
(k 9 29 0x12b1392565a90d2f25ec96935262484196549352222b6a48b0ab24ac5dc9909dafe57caca8e1a951c669369982d52b28eb98aa8a7a1a9182c42c44b51d1868da5661c51d3b28227c24c732b21266a95d22228e9a85711b23c3543b95e2d45d931146284179872ba4d4a987313616cb188f53cbd24228a6d851d45262334bf0a727686846c478b529d230872f258ca29771f6a189d91b28a2fc9888f2824b8828b13125e49c9592824445e9191322844785495e48cae93524219a6d96e1f64845b8a78fb14f46c5b857a1a5752b0fb61c4786aa4628aa1826c9916a5f88d87d8cd4ac5792e9f99e24229e4d4ab2925acb996314f5ec2f490a9613e4d58f14762c484630a915c0fa3b8ca16a398a3a7613b48d0d14f50c53d4503faba28c4390d18f28e6dc438ee29d1b0bd30c27c9d94722257cc7ade28251c5891120a4749a9452f61cc4d49d08f68c53d432427d89d9952b650cba96125a4c43f97b21a21a2f4a195f23a46c4e8e14cc2a41265488d4cc508c15e48893d20a2769a92103b8bd23a23422981222998790a91f44cd4920a4f85e9212d65fcae95b0d267cbdb120e12d49090d4e417aa389da6a444fb4fcd7)))))
(br 102
(br 139
(br 87
(k 8 25 0x388b1054962b48998b3156c58615112b227dd10895945bc8d93d0f2224aab3e2964f4a79432aa5245c4a9634525570dab1a4ccb48b72622842a4731121dcc908d9112ea2c44448f0b40b53918a32ca18b750488a9e51ca1864a7a554325410a2222c487d18a2224a8c12ae1523248911b1d4acafa139097136548792c48d87713e2542ca588da152ab8590a9224162b7ab21524457d1945a88885bc62877142478930b255c998b513e254bea72708254229c2282648325752621143488d2a4c291b1124e85649cade325211ad1ad5a40841aa6229e5b498b92182d4860a922464ad950c91141c5590b688a9c89c8351d45a8e14345642ad6f1128e88d91109d2a4ad)
(br 93
(k 8 21 0x2868f97d4c48f92728641c2753d4442223c8fe136868ad0e323e6089e92620e6d92e24e4385884ba8a46c868e109732491a7e2ca15b6144a8ad47c4fc9b13f41c41c631965b85890715646ca09114e42844e93f15648c8691b0c6164a486d15aa788388911a1648688f2e22b2a08e11073249ca5e18206e24cb32ca4743d88916a2441149521a2b45597e0e12922ac5094f24e2355f2ca1593051d2fa2be8890d24613a5c54109d24e4849985d5a49f)
(k 9 25 0xa91621526d8559891495048d04b6a42fd470b11b64d8a4ada189224b70b749c5d4b29450aa46c1897114224cce8910f26041a9c223a2667094527a57c909815f430c2ea1e43730a1b459895384b183a8b112a2a91d141162228b18b11c40a92758923423cfb5a45a424d4913a2d4ad0aa478bf13e2be9f9810e22445ec792e2164498e308f50cda8b71c2274be93d4442242e247962284718bf23a3125a89398223a24e58956136a2895858a7e86ab21261dc558bf1c22ae4d9270b62dc27e988e130a4ac4c56d24e2e22e94944456c49a5e1662a45688906e4ad1f13f0ee509924b85b84b86099638c468892a43a9392b24445886318613f2ac568c317e27c55cb71dc444d709b1524a88384ba5665c718871f647c6b9b612e36c6588f96e27c889393843524b8b52c648c559812be1968f93908e8549c25651f2dc434b18c12fc8d88e94223e6b8609552be9f85f8b71ae6481a5590b732458d390b2888888cb29630c5f8a10c612e3b85916a11a4f8952862a48f16922248ccb921282a4a663985fd7518263ca595f0772fc52c9092650447830cadaae978af98925e5ed6f1553028f8548b716a614448618b52c446ac612b54c8385597e2a43254916f50454ca498262ca18d71262e2505450b89628684d9c62c62257d0b728a4e4a089f11e2ac4e91a998ab8a28afaa6999892e638d1d02ea6626c958b197e38c26c9309f1ec9197330e52c479c20794ac988e3594384999420b130c4f84b8a10ee4444796653c2ccd71112dd270a2992564c49392de15b624cb9a52ee51cc38d72da50c49a3e1ae888afaf62866d8a1ad62f635c58cdb5cc918a4a960d623e6b83b93652d0d05892e54c649113ec35c869422aa2c65989f17e3ece34fc7f)))
(br 125
(k 9 27 0x2bc8e81e4b747c4793909556446d530a996638c5d8a992a1cc9199216638c6d2821272cd490c91642a48d8b31462bcac82dd1f23c03c9713b53c499412923b82923ca56888478c61412bc559b65c42c4718db4fc2f635a93a56a390d025cb113624c91a1a47c488ad11a1924c4524b10b65044fd2323a4ec9683b95e2468f9520ee2bc5710d2dc4fcbb2629f8830f624c828b72b25f4b091d2a64f48994508e23e3b93b08652cb785b11e59823c4b8b115e9f9b6276324565052a22bcb091d484cf0504e28ee86961342152c4827686952b2969054a829c899a5a0ee4fd1b10d1b415258cbb94f2da54462aea514b088db064f5491610974fc9d8b749c244319392a246d7d0a39514345b95719e1468d8af24e23446c324998914345a88728a51c55a7e16eb093d0ec27664a42077324750a911a2c9051412922fa9893d312544a19392262e29f886a5a4845f52331613ab087516f21ab2847a0a51451c829232acdb1410e625c5a8af25453d1d15f444d7)
(br 97
(k 7 23 0xaf0af49c49ca595638d111122fca28438ba23e5991b1334e44ea5613e49d7b01fcb311e50482a4e4e48388d162678a0a5e14223e4a99215e258578a993a5b85f4950b32b45084a9073049c84e93e0e62e8b109533d210a30c14843f8a495e33ca0a8e039192578bf0b12dc4885b9c22743245d8b513618c508cf25425cb306927d0d0868c10b12cc2ea5e5243049f2222dd71)
(br 144
(k 7 22 0x4c45d0d22543aa66224ca8bcb620baa293d03920aa48828fa2342ae99ac227a4e8b891d20e47c9793b28e50caf93d2aa5e4c119d0a2c3883a726241332c43889c8ea2989d0fa654bc85088f1c62fd0530e6255911f15a41c5794727e36c6b90d32428551)
(br 90
(k 7 23 0xa997638c559613120e63a89121a5045693e2ccbc8a988fa727085da360f21fc8da3a0c2384a309f25c0cb174a98b7236284499071c66459d11f12632d391712b41c25c53f2fa28c97af2126b0896b12126598b1a1a5483c8a1139434a089715a5784ac7915e184388a9142434a492a13e3844a90719e51c868b21961d489)
(k 9 30 0x98b521a4bc8e12a4468a4a7224eb08c11764442565b92a4bc142679c625e4744fcc928a28c2a5270db124bd850ca954c1c456846ac211e8286493620c3b8c50af2548887533c36c36cb722427e5145187512a5b9c20d2488a88cf48c9897b07228c2595318a2a65b838a7632cce8b125a11a8f882aea11a2e84fcb7384a922256467ca98bb23628d391f4c2a822e24145245148904d8c25f4599490ca224a789d2c237a55c4e864a362bc8d09d2c411e274b88c2069185895d4a90579b6b488da221529ca821643689fb1e614d703b9922ae578892d25ec51844a921d4828932225f86b8af2b25242bc8918a274488b11474e4b08c08a199e5c4b495915638c64a9e1625d81c4b0939122a0af21c24f8709392dc166588ea1594e48d85918235cb49492f22546488a1925f8974342a5070a4962444708a0a3e21a9c8e32562f24ac7189b2726a50511f564192475710ee27e70897b1e1643246d171224a7854a3e5a44fc4fcc943421a548a12c24bc51af616e5dc6daa62a6a486da0a1261ec558752b48888e88fa22958c212f32c5a4d728654ca78ba9ad2a6a486b9624e42fd05256444aca8e27e1524e50525a6b4c28a9afa83816e5bca92465aca19112b29f85faae62cbe82bd7f15632cc595b28605d3851f43423a8f87763c2a4868b21ae1435e53f57c32c434d74bc5244c50d2545f4919112b63251b12317e7188692f2724446488696e5d835cac9494fc888c918c2dc47cd711f43455d2f196196a587b11f4fc4e4aca462be48c9b14950c719b61ae2c49f88d1235249e91d2b24454f10d15236c2f636d1f15f384b72722eea483c9364bc71aa62d6564be8e141c47c4a8559b654cb888f95257ca791b21a38d2b14c2544c49d28a38ca486095f282a99552c623c5d8d749d33))))))
(br 96
(br 107
(k 9 27 0x4ea0a2344a83b2720766487d8e61211924ea660ee339650cb24e8b82152718c4d44ccc93165443a9892fa584b295720a6d94906484b9175bcbc96536ab885cd454d42a56116a1d4829492729f8a48b714b6a51d0a92cc888bd15e0e64f4152588fe3241fd4b0f61924f4a712360c8f89fa26414468bf09736c1cc2a4b120a36c8f8bf16a2544d96e09536c8c89d2764144b8be12e1ccb695120a5e44389d19217c5b98608e22e2e93913a0ba9d8b523248cb31174bc20cbe84197a5e48c88b8a92dc648bf0f62cc899050b736caf46c46c7d89f11f2626d94625e4c4a8836c370af18c9f9134d44c51b3522c429e9886b1b62fc4a8c30fa664a2846a6a52c489552a25e5650bd14448c9a9752425454909506d97a2925889d224a289da964ccbcae21652c42c4a91221442c9460fb65cb993914b524628f213516e0febea6625e8d8b69462667d88ba7e0f2524b28b72264849792d26a5544b8a314e57992868524b124e2349a8871121171fc8f93b2ae25c9f18622e6489d0a498649c6489313653c51cfb1425183f97e0a11632451712614caf09f5e41ec7d96a29c26c619272e2414978c923a45c5a88bafa1629c93512627427a1b91b13a5396623e2bc28a5996a46ca394f0ee8c85e53b14b5248c91d1f69983a9624849d923322ca890ac2234b88a11435f4465d12966f42c4912ca5749a95125e4148985890527a54499a7204b1a5312f413364cb111a2148f8530be25e518750771365f94b10e1f64f87da761468d87d92e1924e84e93b2cc27d5136cd5)
(br 131
(k 9 26 0x56d5f2ec1c61c66197616e9f8992541864b87f4cc54ca30b2a3e21464a4e18629c24cbb27e2c84d55923a244b593b2bc5ccd50af52c658618872ac4fc254a29863552b15518a5f8618730c944c4d8b52f2224348992740e321c7f14e2dc4751f07e2fc2ac4c95e0b12bd33055a8a2dcc4a2e5485591d0bb0c3514bb14529c628ca23e8e8a14d49f861a2e1222848e887264518be95e1322bc4896205d47c1d4a10bb29c4197918a6a86189da660c32ec4189727e4ed4513652c898a31cc26c2852754c44cbf061a6a464b596a12249828cc30a349c5a8a71561644a86b17e5545893a0a354c49c9d1962bc5da220a14ec8f91125a276898af2dc9f05d9562dc31e7193518b2dca18b125645caf07d1c61c68983f132174d509b32c2bc38c8312e1066a9861aa2bc719220fa2bc619550ee4ed1f11711f2dc5713b07550c658a32221a4aa8b727c10618cc31c61f42dc7f54cbd08b9790992b2554970a627c8292d4fcb588b9762ba9d83ea9628cdb)
(br 139
(k 9 27 0x9f8bb1765d94e584aa8fb49cb295b46c2cc4d95b2ee2a44493327ca1849c9732c2365da9e1763288d85f0fe5b82f89f14f32c53865a5e1f425c5b0fe2cc9d02f96260c9793517a868909312ca53c4c54935427cbe86496e25c978cb1cc16609b5bc488ab29c9a8931762dc2554f12746c7f15913224c9a89516e48d3f19b4bce3026c974fc38d5709b1f49791b1766d8aca3e0868ab07346cc91b627c9b1aa59457d590b23149a8a91765f8938e316e55c4699517e24c7d85ecc95c4156235275f412e5c4d089f524d50874d457d1f514524c98db1492fca2931019a9250c8f8a2aaa438098971351cd5917115250843848a4e7188f96e15636c5984497a2545887905d2645486d8b112a21c9383fb122644b91b2dc36c1fc75524658fa12f38c6d9331595f427ccb0e34fcaf86a94214e498ac89f2dc54cbf26d1d0bf16346c5b93f13e434a28349aa9c89387d94b1fc8f95f0ae25e328d507d94e5d8ab145196524a5a1a2225248689d1922f450a360ee2dc4d8ab17c2444e8cb15a2ac648a113247c4d8952cc16e3f90e16c5fc5fd5729263cb78b726a2ae2cd5f0c62be26aac9a952c1fcaab122928d8718770ca3544e8b5156484438bd2964bc658b7142938254555111fc5552f0bc4ac658e31422cc438b707717c9907717a4bcbb1352668f92e24e25c5245d0e62ecd497712a1611cc284ab1662755915544413aaca621f647d3927cc30a905f9492aeaf88314e9893513532c1d54f2aa47c1922b96607d4d55914f26c5f4c513115f29e3ec4ca362f8a7ade26a61853cbb16632d270ab23a5094307717e2849e8a4966132b58a4a622c41c8bd28e2861f4db17d29e649aa152264b08bd1924d4a191f3065d4ac92111b36cb713505baeaab99130a31a55cc18990f24bd6512228e6d9990c48b74c5a92c25bc9c8a7afa52c998b514730c50955434af)
(br 143
(k 9 31 0xb301dcb349c872262545487319610e4e8fb0bb152264268a32ac998c7828d730b6464515574d44ec3d8465531cc449274842243b89651c888c91531f6b189a82849f25e2348895b2f427cd516a16c8989728a51cab01362c17a355272222b44a8732ae58c64ade132464a38591924e83f8b594e2ac9d84f87913a1ac3f89549c27d451929585589d0f24e4b309f15317655d3508a464508650bb16c4d43b0ee2541c8732223249596314651c8730c524ad95355c9d96b0f65ec5582da66444a796f13a2d4499231f6264514cb0951c49f0c314e9584c84e94e5992232e5cc95a1a1055649d9712ca0341b84510e2cc9a911246474ab8b521a2653f0950a727c2a4991664342a9332fc29c5e861a562a48693f0c944ca4a3628a226515351a9434bd96f27e13a4389da462fc2fc54a361867d86194527653c2693f1529584ad270bf44cb30548fa558619534c4226624a90a91dc438c312a27d1d062d132363e97a5b85b8bf1122b45d899a624747d9b629e2768d89391127651caca7e20a4f8b50bd30c4e4b31475245ac9f8bb1861662594719228e6d9aa1aa16a5987d1b690827cd516636c9f85493251c5b93b34e53c5aa6a20a15c9a9331624844a89708e1aa618bf0ca236398a9196554a70b513225cc48b324229ebc8c90bb30c5389a92b4cc4859513f0762cd6343446c9f88e923276959f61b630c5491317625430d0d62caf)
(br 147
(k 9 28 0x11d0be0c92cc1114756f2dc6a8ab2be13421c970e30c62acc31fc0c6538a30ce17c3f0c316e4d821d2b53c1fc5b82e83f146619551f653c630ee5ecc792316a1043a91d2622141fc618ce25ea783f8d215c5b8210d6134e32f417a324348990ea284718fe17c3c95510e274cb09514f03ea46978b715617aaf94e14e4385f16617a6585b9f65d85fcbd28a6acce8b518629e5892d44c1fc5585f11228c2ccb115f2646a94f176488888bd0d22746497910e48459a7e17632c4188d1623ec8e8d517a4fc4c92b12b122618539662d416218c2cd4329e1332ac9189b32c24432869222284bb2aa1e45b94e3f85992e44c5193e2421c65e92b10a284b59472764144e850a6a57c5991d16e4fc3283e95644c4f9520c335414eac94910626c5647f0fa48c4683c93214e4ac8d94618664891af2444489664cc256484c32ac2ac9993b27e7d89fa9e14f2acb70572324a87d89519416e908b32a4244999961122cc3c88d0c3264518aab6224216e959f632a48ca713f53c14f255596641325ea661212cc959131a426a4caf225e3551929217a464558c30c62643c88712c2445e8b325a2acaaa2229e4cca938caf)
(k 8 24 0xbd2420f29a8a72661363185d90e10e91830d3514e4a8658395dc26c9093e26a21c1c89913e1c66192d1963984d52125c55c9d87196a4ac5d89626a3289aa8e32451c999561212762cce32a42f24c9b62564cd1b0c30ee2ae5a84c94e1269d9a906191a648a38a74cc38d4f43446c2ccb50b32ee4cd79089aae7186590e51c98a7e14f434bc9512325644348e9134d49884a93d26c2cc2650d2a455d7b0bda6aca8538b554c1325984892a134a317613b18d3313b0b3475211131362649993e15e44cdb1492ccb325c9912a2c4829110aa0d6ac8b1a3a26aa785795227c15ebc8ee12e12eab8b616a53c4747f5dc26cb70951cc26d4704a864952578b713b435330b512e554918b70aa1e44d965222324ac94925a1cc99aba15226cafa620af4ecbb4fcbf))))))
(br 90
(br 94
(br 112
(k 7 19 0x54942318c2b1817ac21ec0bc9312f27c2b81ed632ac0bd110a11f44b89310a284a92ee4446187b17429651c5b9522849192f2224f4b088a0b2ac89c9aa18f254511071ae49c1cda90ab6244b8af2444bc27cd533a444b08abaa6126c48bb23e28c478ab14e25c9396603916354c518bb4e42296206bac64895d2562dc1784108a8c84b81791e2222289f90a1d4ac8b116646449)
(k 9 29 0x62430c732248c8bb19e27c5182a52119512e04244ac610744c851216a4289491aa22e1aa3a962226a8844913184162b1a9e2c69c8b1a7612e28c9c9860ba35c6194f28e44c3a8d520e27cd28491262dc9c9360d52c4af2221ae2ec9991b0ea4ec465270ce1842a49f9365449c84d946012248898b2214578951c445c4e4b12221744f84919e254518716041129c89b1132a4a11663e8428732641c400652c5d2263884b2a4c489715e135174bf1bd1644a93d0bf12a4f444a92a09a513b24c4e42907163c0ba54c5d88910a4fc030ea18c499130e4164b30b0a4e47cd48e325e53cc38c327659438c9c85a27c968af1476d4575512568c850d39075524c489327a5744497d2c40bf4d462d5120e57ca18594e44e5490b10d45102c86b91244c8389758c9d8a4a4e4bcd516344408f2fcaf23e32c1c4578bf0ce6791707b30c8385992e22e399324889f82c248a4e4f8932661224b89c9332fc248a30e3266254868a329e44c49d3f26444c588e61c62c661a2e1322fc9b06709730c939120ae1ccb708929c2cc4c8b70da082388b12321cc44861a2e22e5588c89138c1664887149c49c5b8c3484164355191122cc7d2bc1fc8b81f24e1368888996e264188a72855915115103928cd51634ec58c4b3522468d88d9261aa3a89a8ae20e33c938a738c47c1848d9361325784c8ae1f46b96e09549c4d8750fa1fc8f8a71ae59857a422d65641fc93932484499620d5564a89212841d4259491260a42245b8d62c4519561561565b85ba362a69d94909b2645095223638c6a9a12d60e69a8bb15629c678d71632a4518b12462844f8ac8d515612c678a126a10a2a4731c418d8f04b1ec226448fa24846c994451d))
(br 89
(k 8 28 0x8ea924e4b8830d273544986790e47c4e90d14e508979362fc8b961564c494100e4d518cb88bf1262ac38c438c30d62ac7f282584c48ad4d42745f83c8fe28c8ea221361634443ca72308c50590ba3884892e12432ca923224e24e1aa1ed431191644991126a434af05fa5e4b828c3d945236574d518c2bd170cf2a42fc2bd2728a1744386b25a444978932364d83381e46310e44c9d96b19e55c3549aa4e5785d23e46c8895d1366184998a0872bc888931062ac3c88f2ba1742bc4332c990a92225d8284309351ab354889531569c86ad3947c284bb14e1aa274ae91711730c30d2f0d612f2fd1b05d35c538f20bf2ec4912b28c1e41e4d50c24ac249a928a46c558e31ae9380b23095730a54c88a7235d8912e12e2fc444d59431171649792712e2544395e28c6293226a49cab93d2ba35ca9a322a4e1)
(br 79
(k 8 24 0xd54e4888489aa0c4968672661c8c50914744e8bf16e18612657850a4e26c538909ae2dc5f8f20792843a8e213f2269c89d23a49c354888bf21a484428b71e4bb1271245246a92e28c1429c94928a4ac868d51450d52857307924235c311462462acaf11121a49886a5a09b1aea4aba2744b9621aa45c6b84d2765845688525a474889511362dc4e87124e1258927635cb69aa4bc9c9611c62dcb295309a544969712ba4d4a08490b22151910715347c428af0870d541c4ba7e1332fd1108f28c28a9a93f49c4e4c5061ab24fc478c512e44cb71112326b8628d710e28cb11111534e5173842dc3852d176244909230e225c568c519e03f16e8e8ba19e498a12a42842566186321a1ac4192d12223c391462144d893a461c69f84a92f23e5fca98b127e215170ba44428cc51560f2214b713a2fc99)
(k 9 29 0x4e4355711235642c49d0e21625657d09954422449a6a1592c4524995044d489a8a3142644d9130ce24c4789714e50830cb71561861cc5199e19e718a711e25c1c616449a562224c824d1b33c41d491362ac4795e2a6274aa88f1622648d97e1462fc588920e32bc4289b11e2fc5385f87e24c631112ec30c30d1b11b2fc4449d1222fc9e9531421c436a72588618ba4d4385451894745585f9c617e1c68d89b1563982e92e1862486711d2ec1e44ca4e8b8488e124e1f42c93b073284a291d31228c4b92d0ab2bc4e8853326b8428554992bc891c51626049a8d70fa2442657d434950a29322ac2fce10af23e618869ae222a4850892bc85583f18a24ca48631c623c838bb19e26abda320448d528aac97112e1650d2324749aa4207d8875143c92d1062ac6286325649c5189144c8b8bf0d712732c398b2a26434a99212c4be8b6ae21621247193616525a899271ae28a42b2a20e17e5b8589272565048d97133c9689b0cf23626c2dcbf2642dcab02eb3a6c49a8972c26b817e9f9171cd1f0bf09933c58aa617e21d8947425e8d9421624e44d88511d2ac2482f1c621c2dca109a3e848cbf23e264258611c6176968a726652c9d87b24e28c174b112e284498ab384a9))))
(br 139
(k 9 25 0x1522c4e10bf14e57caf10e4744f8af8a71e44c45686b2acbd86483e94f21a708912624f4568ab4fc618a289aab24848e871152314fb1611aa27c3851f48c27c27cb120e5843c94509f35430cad18a10e2c48e95215258c2a97e0f2326548d5156538588259c22ac5f9232224e8228d49c2514838fb0e2214514c33244917e57ab64cc568660742395728a1ac53c912fe1dc6189715b4744449b14e49caa8fb46c0cc9e85ea42474708578bd3544e86a93e192628a9061aae29c83a5e1aa2b64385d11e4343c93909d51456d8717a65856ccb6741369792617a05d1aa979122a47091d59446c2455920e8887091d25e6dafa0bd4e44c42455944430cb115332461c4f4973848e99d06313e3245493929e1cc918fb1961c2868af26c46c9c8b1224314850972b40babea0e5084786523618ca789b27e2bc514cb0c327c275611561922543e9392ca1a48e89f2146286183b96213a6491b18a2249a9c21922bc508e12f42541e4b14344848e95223e23e709b65b85657f0c34846d855a5e25e8e864a9e16e8d8a917e0c92fc4b83c9424446a84f93a4f45e9c216e918bf86724646c55c0f2bfab23f94f2a64bc54a4e24e5045f9072922ac31244949474988fb4fce3)
(br 125
(k 8 26 0x5e8a797733c19ea48ab2d25c4519452bab184ea6a15615e6494e24e4b95b28615e9985e96e15e8685b89717a898c305ba4e24e4795b2864cc4b97f21a4fd7b13f14e28c998b70be434618c61275845b8731c61568e8c312751486a4216e46d530be94327e9393123a2142a5452b616ea78b114238c8683c9aa24c9c9112a64f8e62a4c39912aa504a888f29e48c9693909d44c518b11352ac5149f1595241e45ba42122998a289f49c33d1b0bd35427c8e8532cc27c9395718a484315134fc4fc46cbd2bd1f)
(br 97
(k 7 23 0x20a7191b15347c41d3d22614e978b625cc395f18a47c8fa4e29c7184698a44cab10e10e5694511315e6aa6a26a1072f46d1354448d89217a28571088a3e2449aaba11f27c8985d15e708b10248a12f48d8d528a678b711108f9aa2b4968a115e4493a0432f4509610af12c2e8d519e2c44a8b74844d44e91132420e8888f13a31427d6123e33c8d8b10ba2b46a8f215e1424b8a716e27d0d)
(k 9 28 0x1c221a232708ab952324bf11f2aca185090d17a4b85f91e1a417c9b0e169c839270a91b65b84e8e314f2ac6495f1b63548e864a4e26c41c6309f32c2369d89f9c6354888c920e5f95e15e2369f8b9a3e50c2449523217347d531625241dd0d17913a1c4b09193542bc27c5b9122f2a49192c225cdb12f15216cb310d26c44c5156112746c5151f2e62369185ba6a312584438911942a4aba1a1626a89733c4bc6d9111aa27c8e945146384bd89710e4d4a99c618a4ec4a8db0e313f44c4fcdb2a4a196323252458a0e2724d4249992e21a45c4791c22b2464478a32242f4a90578ac99eab89d43449cd497d22238c9d98754c1529a89b11e33c4a8b121c2acac8892dc272899192f24bd1b0a927e58cbd8b10e31625ea0e27623693a92a78ac8cb08989238c8389c952244bd13a5092104797a41c24e549351664f92113a24cac94905914436c558d21e433cb10a90f247ca293b33a584bc9312b2274428c52dc214a10cf20e28434a22152214969212925644e8cb0a94ec6291121c2ac2449f3542ac7192121a36c4e96116e354970af95270aba0ee1969388f9522dc838a10b625c27c5b85895e15e9691b27223e9897a0b12dce10910b24743488d16e2a43c8932422a65892a12e32d0d0e123a38ca485d222354b089736d331f447c2345149d47cdb14617e4393d2ba7089517321a3e8970a918a9884e53553c4bcab15a163384bd0b191d12f5ccdb1352fcaf09d1122bd050b30bd47d1b04895e224d513518a8884689f17a50850c4b9aa1fca885117a2a45088f0f222447ce115617c9e9590e621ca289529e648484ab2be5b8564e11aa5742f87907d27c3549115a2bca485e8d5484474ab2221c22a4b70af25454cc90c909f4d4908e11122b4324a916e2ac8749c2a49092f1aa17c4f95d2222447090d1532fc9b0791222a425cdb10e2fc9988893618c2a4af41ca7)))))))))),
(br 144
(br 107
(br 125
(k 9 28 0x29425e54957474cb0cb50cae9511365243688ea8a3144a8750ab1964285a8f61e4174b133c33c449892fa4f452929162574a189313e5552303f90a2754d0b524e21a499293045182c44bc8528c16127c9f94912aaf848c552ba246afa86286ab98529e4eca283d9454bcc109332c11d2a52f2ac48ca1a362ae5345594325ea889b95f0954bc3b90d28a5744f9713141528d92311b4bc3f99e64854a7223a33c33d2f29a54c91a6a12622c6785e9760a52f4cb0a113e3c87f18e34c6283c93b18a2f42f46d2c417a9189313e28cbc8c72142c2575292724c4428948f2514639820a61fc579271461dc2bd0d10e15f49c4393a33c558a199612a6285191608b3151b18e6489c92f2a633c5ea6a828a48c90fe17a4f4a90bd1469498520a4e4a28c72be09c91d2f25c4b155423a3f8ea284a88a90ca149474c51296144dd050af1266153b05d5142ea3f8a923a4eca292f14d13e429920852bc25d050ea5e98219231d3519e058aaaa79312c64f42c53b21a5744294d0bd3145851d0ab9332c49791d4d42da9793123aba854b0a5444cc7f28a1354a47b0934144750332cdb)
(br 153
(br 121
(k 9 24 0xaf0b13541366a9421d24e89d90a1aa5285e8c92a42bd2d0a5474305290a50a158c8e93b0d549c5552925a6582bcd51262f53509328c2a49f0c946436c9d86dabe27426d0d09d0cc4d4a90db11e28c3f13519241886a062be918afa6e26214abf93e538448be9492f42b84b95224c4348f0d5144418be9360ae5181a4a135249c418711361e48c8ea2742fa869964742bd291844ec5e88f0ca1d4d30a91844192924e32c5094a0fa8e854a6a17a328478da28c1847512735413ca70cb2742a49f16234cab0bd2521469a8d52fc36c4e4698baa9a5e89d0db4d44ed030e94745d49a93b2a41a49d8751944758508e8ea1c44b8a90ca4e41d54d2c44d497a520bd48caf8cb0b136c5585e92e4ec9a84da4e12e9b89d3541ab2ad7f0ee49cc585597e15e9d93e2983e86126a4e4c09712f26a45485399234c3a49aa3a4c4528bf2364a8548bd24e51c4b4b1286574cc8592a24f49a8c10bd1567489d8e917a6a82acbd1442a44fa920be54519058a923a8608a94a4b5)
(k 9 27 0x156349270fe24ce90e95c4a885325228e41c7495728625c608479350af3042848390a47ca19d644c8185291328c2ac608d623a3151b14e12f0c254493956464b899664864814a8e8c512a3087d23e4a4ab1824d4498ba03699647c5f93f2ae3048688f2a66491b0c94a4818d34ec27610a558eb23650cc91d43242528e9264dc4a4ab33a23c389392c44a4538a3057c6317a2944783f28e12ccfa069195322624621449c4b97a5584bcab27640c3089725431d1b3540fa214528591426a82ac5308f4bc4b8c12ae25e51903286648818d625e538b31d634c9f0b113a5f44494d08e9923f95f136196534648c517a5485346493b4bc3aa9225e8c8b08e24e4214918c5276474c10658c11424d825c7d50ca984eccb57c5b5850ca94829d292ee4bc9e91915f31c305530cb2ac9ca6a192948c523e53ca38bd10a2bc4f49b0854ec48d1d304538930854e44bc8e94606624ccb094996238868b62be32cc09432725dc978a30b64753511d25e4e4319292ac475370ab2523049b91e2982747f0e615e3e81a926182a98a714a1824283e92e2e650c9a8971560f26282991e648628851921fca89432524d4529460a69e860a726a848c978cc9aa648690e226cbc9391121369494312f4642ae8e8529464a44795207d2fa6a92f4d46136c26a4f91315614a748892321ac698a916632cb5))
(br 90
(k 9 30 0x32ca90a92f4458952922a226c11433ccb2aa548a88a626e9a92f14617a918548b217a28891a928e97d0cb0d44a47912928408d8cb0a5214a926e1e4a2a3a4a432cbd33c5c5191742948f05e912524be84506a5e48c8790ba1647b1131061443c9431664ec698a327c2ac8187911e34ca19192463a82e89a85ea52274478e25243c83933a464b10d3304748659271761b4978bd13e40c4a5231233040a23c9435f45557b2ea142c48658bb1644a50d050a52ae84a49b0a149d1d1561d2a88508710a140c5d8ab13a9a844c9f2062f4b13544d410a3547126a274938d50f2284a51a62e2608613a467825ca52ac35409654e885089a9121c496b120a51122ac5c49b3921d2d49991a674430b2a1aa9aafa1aa294509d11743a8c4a3a1953545288923e4b43086d23632c5991d21a9485110328e294c49621d22c826c5597a2148e85285d23e21ca4916284574cf17146c868caa5232ca915127a0ea9aa3232a5f4294b0aaa514ce95d2a21529a854956524ba85f9d22141e4511370e90bf1e44d93e13e8686128e19e459aa1aa21a528b232a514c10b14657905d05713e9a9290e926a6a855896252bb82ba1a0ba1124647d2c42769aa5a26ab688fa8a1524a444a3a23a2f49496115e17a9693548c0e25e8cb0c20e2a88d51621d45088e912464a561cf3)
(br 83
(k 9 24 0x1922466a8791521a42a4b1166166a98479762464f8a99a62465586a9d215648ca9a3640c40c9198b10a4dc948cb11613e5e86595213a7591b0c923c558464c92c45cc6a86513e2f51f0a924649848c9f26c32c919a67988d85451b3249489b13b40c5486a85f4dc2a45198523226cb1063abe2242f91b2ae9189f36c2ec46c438c50c54dcaf9b620a8c8418fe2769a89b13532c9f8518a88458662e68d9b632c39a3e6d91b0d22949493d112544428e919626c46c8323258cab11f15e23c9309aa7646d0f24e0b128caf8e90db2aceb1a619624c4b53b40d4f09d0f327c5249518a09f1e4368c51665886a8b112c4a4a90a953c14c4e4b115227c438b31766d84746590524ea7a6a0d213e6d8850aa3143d85120a5146aac22fa2749a8db0ca55854c79464284a506a9362464d453152304e95e424c6488788748c314ab14326c3ac9f0ab4d44ec4da0615659882abe1826982ad5f32c20a9d89da865c45998907f4d48e8c714f0fea988ea0648c1aa9bb1e23e658b1abe27cdb0db11e46ca98731962a44a8af9360ea2a48509bb1e458868b12cc0963f83f3ac5dca98751b64e86a9262468e8ab0eb21c354a30a927c4dc63c284eb27c9a8af23e32448d1b10324cc113524624cd33cd87)
(k 9 29 0x1621aa509191469a8a91661823252311b2ac3249494518a252a68bd23c2a4898eb1a62cc588a318a3a49f0c4a0e2526a90319646c4d54314326a9d84d5291942c51935228648c9d90f11e46cd289b2a25256d11f0a31fc658d511eba86494d2143249f0a92462c2a49192f26289a8b6a524644d8ab514db02f4bb1aa5089c9623146482c48f2ac2749f0cb2cc2c45e8e22726984f8d528c51c4f8c920e354794141621366a8c93044b8608d21362796f0a113a2a44a89b10a5990511f16624c48c8d9365e8949560726985e8d323c49c4d96123e41c5e8479562a4cb0e915217a918d527cf3082947162286948731068d8c906334220a588c13ac31c930a19d65fc3b89525e28c32d054d418a4a53b21a514d091b2ec46ca90a50fe54c9a8934742c49b9a626a2bc4b53b26e6848f88f40c2ec9d8c517a15e478a910e0e61aa479562941cc1fd0318c2ac5d92e2a6354978ab15e4744d5032ae4eca89262064d85885089e23c830a913b20c4ec8188f25c82a8627640ccb0d52364bc9b98315313c579572c612ea1951136312658a9a3a2864dd035fc2bc5290f0ba23c3f955149354276a19354a4829466d855a4ea783363d8af99ea182ac678c541c9393754c46d5b1a640c4d46283da0a9d8828af1e431c1eca199210e5094627633c349d21920d25e87d0e2514748ab18a1d44a4508f2254324850da18a4e84997e26a5d9aa1350bb4a5531a632c7495220618a2e6578cf2a226d1b26a1523f90524e276af85597e4fc46d371d21d269a3a0926591b0aa0c23488f1e6464bd13a26c5f86d956136328a329a1e65485f93e0612f4548960960f627cdb0693cc851051e41e6949d24c4a288292a3144a42853528e49c4d8a19b6314d511b09723215c679e63143c8c713a20a5f8429552a43cc558629b64148791e1e6126169460bd414cb13e1b66a992146314214ab1362746a89f20e1c4755748b)))))
(br 117
(br 115
(br 121
(k 8 24 0xbd0649164a44e85e91932d5d08f17a5b8548bd19409e59a7a17a4dc4a8b34ac434891372be608bea664bc2523f8b72fc17c9b08fa325d89f08b26e5189995e0bd1362dc7d15f23e5f89f8af13e458bb25e559351fc5d4dc958850855643c8a114a5146592911e27447cab15e2cc47c54976252c489317f2dc4dcb7a462a609e9b8aea562fe5b89313748c4747716613e1d49d1372acc129c162598651292142cc4cc8f2941547f0cb0fe9a8a705993a0e43d88914e25d5913728c22c8697a1662c45493e2542c4514a511a1ec3a8acaaa524ae8a32a22f456539129124bf08513a234549470392fcaf87d2a2166a6959304d1)
(br 101
(k 8 20 0x1464a44a48313f2cc498bd18e28e53d131934d44ec8f0c51312a4529354cc614b38869454ec57c95a8e1a29f894858a8a4ec8f92b3264c4c5a9e2763448f0b715f5f53305489a344c753453c958a7a725e45395f27e4d89a8a55448e899899a9e29e9d93123226c95a5e10e2ec23c2946292e26ca914f26621cbd27e1365b84d91f29e23caf94e5443454513326a4a45396614a3442f52928e2dcc750c32a8e27422d270e621ca19830a34149d857c9d21a5c49da1e27647887a7e27e5993307f17e23cc713308b434bd0a1a764d41f887166474a713b14a67c99a3e2a257c31d4f4bd6b)
(br 96
(k 9 29 0x1569a9051050f2464548c50ea639851552b2be8c28acaaa08a8292b2fa624bca52175414919a53226749d989252614cc8752fa5e4a4b5213b2be4ad2918e2fab593f292b683452718a51c549192469b8ba8acaaa9885ea7a16628e29e948fa3ec53d590b32f42dc9f08d3444a8ba92321e4cd530a90af3245e89f1a26382a49307e3452b1531561523e98904d5449aa620f60faa78b32523ec9582d2b23145fc8d20a4ea9a2b25343a9a91550fa4285895314d5553132a32a5753d14d13451d3707da7249c14d332d65ec9a88f32a828d208d13e948ae8d261cbc95113a344da93729e4c4b58950b74d41f5471620d2538b99274144ac93aeaa286885b55524e57c629050d13eca8a9e2aa53cac9122d6a28688d61533ed2b1534dc1dd2311f4d44cc5255327e57c4a9660fa8ca5e2543f8c51521f4730f620c4154510528429c399460e6a788291e51c6488d03308f29ca296e0e63884d5372bc4dcdb0b715c0f4268db4a44dc4792f27a4a4b30a93264dcaea661520fa589292565b4654c908a5644684d27413e2693314d65c8c92b18a5148f94f25e23e9a8aea6e2cc4398e0b728c4f93710e20c3ecbb49c27c5e89d12a1f45488f11a514d150c48c9b93312f57c9f89f17e29d1d)
(k 9 33 0x1434150f26a5d4a38a9a465345286b24e44c9b83b9564bc7d89f15e2546497a1e48c88928c2c46496617a5f9330b11831292cc1f4bd0bd4d44d4af0bd6bccc8548ca0552c4a70651e4a308a29a3a89509497a4e45499514e4ec4a82f4a32943a985214294bf0b3514d10474bd0c22543e8a525e2bca30b22848c8ab1f61a43c89313a22427c20c4a87d344c92665147b14f31420a3e88513a1c4359312b24743c85712e284a68b107e2544f8c917e5d84cd4f1663148c92d28a6388e8299921923d8651054e43886b14a2244cca11330a62845497a14abc8599b62c41622f54d15e274868ab1b611e598c731407b44c99ad613cb993d12e4fc9586b12a16c319511b628c5acb350c22c5189d08b03e63936266534949512b25c4be9792de31459a5e252414989190f22a49f93b1924d48e89314654cb385f29a5d8638aaa5225cae9532764d4a28bb2be12331c9b29a1945590d1162542948f1291922852f09f2cc22cc50c75e42aca195218e4a4b795f24e4bc9d94d11a9c8648628f2589f62521e4bf03f89b2be544cf97a0d2154989512b23287914a2545884cd535ac629451564744789d29cb7))))
(br 121
(br 104
(k 8 18 0x17d1d42c89d05eb129a89a89cb12468bab3261422c978cb554bc89b95513ea484eb2a1e4294a90a55146044ec790ea464cc9793121242a86d1125885893929a2ec2e8752ba14a8c8529661dc4348508514a5e89d8b24d4214c15641260a4b110a294548a28db2cc2153b0852fc36d350a296217e529961625d858a9211296a5211e10a2365285197a24c96966224214cb08f1dc2354511b28a568458e62542c49a8b3185214a297608f2c4978870b648c9b8970850fa254bb274214a98b087b4d4249292fcc9)
(br 153
(k 8 20 0xc99522926984296e4d45289d03e95f2dc5394217e2dc42a5a29234cc104796e49841ca19492a45e90d0c94ac304b710724c4f95e2c29d88d90d47c4ac4e85e9a617c3b88f0a747c9193708f3249a9b616d26c649471b64dc5351f07d2c4af8830751625f857aa22dc538549a613e5245f91f0fa6085494a5583b90d10d4fc9598b2c216157d1d32c2f4b886d9924d42f4579562842bc952fd7d2bc9f88f29224c56d3b1b6284328952a417a748c914a36c8d0692e24d4be94e2562fc8d96e057a0e55a5e0a1325290b71712f4509a616e8e89488d32c61)
(k 9 34 0x136658ab1fc4e87310a1e42dc8930617a46c559533a44fc3991f0ae234498a313632c918ee5bc2acaf95e0fe47c9b96f10a44c2cc9495e11c524770e654cc908d1962ac32cb721c286a991e16654c578b117c4dc839b61374fc6593b2be23cd30b798f20aa688fa5649c9b86591f4ecaa8b7a460b9afe64aa6162414d328e25647c9b97a16f625350971662a42aa5e864a0a32cc499723e4647f11f4d55f04e93b24646c1ccad1564dc47d2b12b28c15d5307b36cc91361965b82c4b734c4d447d5520a2541fd7f0ca1cc4296f2f48b5742f4a99072ee1768f92727e56c2a8af1665e44e92b1121e4608574bd34c9f17e05b9372ec4d4bf1a616e658951264c4a90a22622e25e8d32841529a95a5643a8a98ab2525fc829313042cc6591e0d21b4b89450b7304989592322b4c088f2c422c839512aa5e9811423f84b10e50c518a91b6274b792d0bd47c5d8458e61822f8930db4ec2be9391b2dc47c8f0b308e47ccb15f2bc5bd2312320e4dcd30a98e61fc6588f9052aa5446591b1dc4d9232fd6b0a92460f66084b1232b25885f96e4b41dca115e1824a45588d2ec2dccb11624c2c41e4e92942c43496617647c428af2a25d4aa8b728a144528b136d7909f07f2ac27c559351264dcd32be2566585e8ab1628f88f94a21a578a18d315e46c9593b26e2345288b1b69483b89f11d4dc4dc1faa61d4558b723623e9597e19647b0e5392f)))
(br 109
(k 9 30 0x949662e68f89aa3248c48c7728e26eb089b16e23e9581c51b18a8785d93e10a26a5d90511e28c388b71b12ea5083d98a304a285091a5dd071473025bc9f91f08f4ec969192f24c4a4951153574698d298a0b153464a8a0ee2868395326e20d3508fa6a57cbf8a15d42143d88f0af2dc518a14154f23a2da2ac4f8a1a0a2bc9f9470f626a9b8650b134c948a198e26c285070770a99522c44684f10a1a41fc8912e1dd072761363597a18a2c483af202990e5582f98e50c9c8af13e28c46cc90a918a47847a760a64dc9d8ee11a4dad620e2865487314626c4f88d13a1e45892d2763148d96e28627c47a460bd284868b10e6584648c53265bc5193b2361a63fa3a4589f85b97314cc1286464aaafe2521784710557c2bd371054e44f85f0f626e478a6aa62a64a54f27a20a23a8d9471dc272469590ee27c8e93620a16e5988f29e50c5895a11e91829a764d41664b47d4bc4bc4b4ab15f1f46999921a4d44f95926e8f8978c50b718e4788da6e18a8e91f0c52cc4741dd1b09b23a5b8b32f42dcd30ad4d4614cc31c2f48f93b0f225cc29372a220ca287511a8d82ed05274464a52b217646cb716616e5088291e27c5549a9a62362dcb10b73141fc8f8a9a6e274598bb11e2245b9232c22bca30af4742f44dca910610c5b8971462526988e98a0a350d350b14b42d69aa3e26e4145197620a95a0e5382c4294c93025244bd555341552bd2f2e6ac88fb122b29b93d2ba2b29d8918e62ea3290d0d314e1374ed7d51448c554bd304534aa8a56142861e4ad0af4dc25d2f0a930450d3909d0d34b5071372f535089059294ca88d8ea15e649070c92a4c284789b1122a4b10a334ca28a29761464b4a985997a4ed350bd13a1f4c14a4d1)
(br 130
(br 125
(k 8 27 0x1424e42f42ee5e8b318e215330be63c13657a722eeb088b2dc56ccb0d317a29c398ad24c438ab14623ca484e4b72925442855929a13a6484e95a1dca281ec4f96eb085494a192718938a916e29a6495616e28cc50cb0933045b8a53025ea7603f16e999431fc4ed3f13b4dc2662f4a89612565b9452de50c9b94915f5351b0a1a561629d856a6615aa68a1ab21765653926a27627ca511b21c4ed3f26ea98578c70c12dcc08a50ab28457c930c12ec5694908b0fe0af50c8911e15a5484992a1dca98a197528423d493243044ecb731413e0c62dd433048d8a92925e82ec9f16e2eec792728c50c5ea7e918a9524c78a327e18cc98649565443255315f48c2bc7714938c2546087a0c92ac730c22469c8a2a4e26c2dcc512e4d427ca51492ec524648bb095136518a10aa3045b85b9351463e830885294184a4aa223a5253b2f42be4988728665824c9f95f26a548af17a304528b72cd2f)
(br 83
(k 8 21 0x314304d309f2fc2e8852c22ec568c70b35ac872a65749f8438fe13c9994f17e0f624c3f13e07e638a12f46589589f13924cb08a513ac782f52329e13cc193f2e654ca18bb13e15a698cb1660e649830523236284c70cb2755f0a997a8384984745eae66089d17e5244793b0c124e4ec4d88d1a65e4639312b40ea6096214241c9f2ac23a4588e89da625485e98213f474950a12cc8c88e8f21262f43e91928a16c508a923a41c9f07d1424c44f93f2aa514b0b0223a32cb08c113e4ad8f05e9811cc558c509f2ec3148f13a38c518b317e34d770549962844ecc12c4b7)
(br 153
(k 8 25 0xc72be648c096e2ac3899d2e63149d8979962343685492a2528682a57526aba9470b34bc9395f2a26484fae625ea184757532c32d3b0a513e32d390c91965b4790b71c42dd9d0cb2c4324c503248f2acb995f1961525b85290a48d4d1f44e4a48cb20e5f85587d19227c5791213e13a48cb734c184ae86d2ea1564b89b16625449c5b8559c657c4689306126c5988e9960fc851392fc0fa2a486b621dc5f99d1144e43d0b728656847449952388569422c43249192f27cac97a3042dc318568c920e38c4bcb32ac4e85998216e9f82d6579566385b91b2fc9b88e92f28e2c55f12f16e13ccb09d15669818e8e94f2b2234508b16041926397a50c31d491ec23ca38e34ec2fa2f4ab14257c5f93b54c12cb98e348c24c314974ac53)
(k 9 27 0x4397a214a6955162474b70b748c2e8479562bc5ed2f13e548076658c753c294bd0ea16e4f8bf95e1442c8935d4b09990b707b1569d883aa62cc2dc9f11b48c53c930ab08f4bc2ccb713e41d4d0cb0d427c6592318a13e5bae60f62ac658ba1265799229e2ac4f8b746434c32c8523224c308c52c2bc86283d84f2f41ec3f94507f53c9a8b310e6589f126152578554e41c63f89f12a17c478b30b20c4268850ee2bc6589d2325182a4b706110a5ac0b732c4b09f084a907b2bcbd11e28c5745e9621464e85e94a17a2e88da1a4482dc58aba2546289b14631c4f827ca91361a4bd15e1444685194a1d432c59246174499191c42bc638f204396e25e658b33244f93914f2ac499230ea192529790bb2c42f4710ba28ca10469961d45885fa4638c2f87711e162438259560963485193e13e2a50708916249883aa62a65982098a31c164a104297e2cc6589312757c514b714327cc90314ab18e838bf15e0a346d3b19660ca1816cb12dc2f46593b1a43145f8d315e31c648cb1dc6fc8db120f6af8589534ac2dd270930bf20e26cb70ba28a528690e32aca98c52b246a9e08391b12cab0a93144d8b30ab1eca68d318e2bc4dcc92be0c92f4b710750c12ca689ba3657c5ba4628e2fd2713f28e508a392326e50c5094d10e34d3b09a94741c5185f27634c9192628e1744794332c2dc23ccb2362b4508af0be3249b8a31361927183d8ee11e34869aa615e9185b98a16e16e9197e87828c8f0ee54c838c71362369189316652ad6458c1))))
(br 100
(k 9 27 0x14711331c3b82dd1b2fc1ed3b18229a669e87d18e1dc4193133a4d4c79472925147f0934ac4eccb24e41c978a692f17e7184cc4cc612ad3714726e4ec718cb24e438718bf61c29a999371d23048392f4fc1669993e1c625638d4d25e266aa85694a16e6285ea6a276a285853331c4cd130770fe93849cc14dc2bc4f92f0ab3149a87311a49ce90ab0af2dc4ac7f11625ea98979460fe6395146c2b68d9967d828eaea0e43c8f93727e27c558a5196174429492764ac8d88ea8a16ea18a495d3a44ec9a874a3a2265b92708d23a6585ba8610a2869ab5a29a14aa78ab27658852874a8a5349f22c5152f08f04b9962fc2cd7318eaa8aa947614294ab15f2a620ec0a6a2aaa49370bd0a531d2d08f4ec2dc9f4cc2342149314314aa3851b2a49c4bd3b1352dac2841c7f27c535451a92c22fd1b0cb14a549a213323a10a5b95357c2843dada2aa5483a46893d176af97b2949b93f0ab49c49c514b750c1d25ea6a2a6478ae85ba6a9d8a1946276154a283db364fccb04fa864ec2dd532f64fc3a84fa8a2cc5591b4bcfb4a443c4f84b4ae97e5ccc3857a862326285694a4d431c7710613e718a195f18a1dc748b715ea691630413714cbf11b38c3a47717320c4756727e11b14caf0fa2dc4989f29a998a4a5e097a86578b397e38c5d9a215a2de6bcac8a12c243c6287d2aa2acc78e92be4dc9397317eb59a3182898ca8b74ac1ec9d89312a49c5091d2ba544a993718229a07b1fc4793b50cb70e638ca493f0b72ec2bcbd02b4c750c5b8499c617c3b88f27611450d350af6145293e08550ca305498255854d8f1493045b8ad14257d2f0a69492a23055f07f2ac4989896e0beb78bd11e11ebb8a325e8d84289514331c4988d16e4ec2845514a4d4e93ed23)
(k 8 26 0x918aa94e548a52fc499d2544a3ad613c1525c43086922caf05117514a2dca390acc8308a91c429c11d472924d5890a3aaa948428af16e5449d9471461c4278fa0af1a4550748ba9162cc9dad63689a874a0e48ca48c50fa9f8b5ab211324e1f56b32c05364c5b844ace2c2309d22aa949512b29988384fc8522c998551464f8b98549d2152aa97532a61c9d9a9246152a489525a624ac8555340b728e748fe5bc5d89f15a294628a928418a549620af8fe428212760f45484293e4d464c7512a30eb78bb09e26641ca494d2aa9f9821c613eada5e26e14aa9874a9a1849e854ce92a4a88549235244bd8912f1525253b15525e2a4508b10af5243055919624653abe27628c31ce929a524868e327c25aaa94926e4f45593b4a4fb))))))
(br 87
(br 142
(br 125
(k 9 32 0x612ecc90a343439c730bd4b4bf9550b755c9893307121a6586d26a2c25a8a1099ac2ac86509e91332e45cb725a28c5094f0e65b49a8c0996182818c531c56464afa2c458c294c926a568629592620fe5692d2a24d45d8f205e92d534829122b45d8b12624f4509350f27182dd3366436c6597f25a28448d57192a4858af22ee162324a798d14626c658b314259c608db4cc32cbb33a6246952d2de1465656d17b45ca493b4a4414608bd17638c56a4e1664cce486d2465e49693b2da0c92945e89eaae2b5610c7554215490c14a4a91732f5292fa2524f99708e2ded186518a584ad8cf0ee2526585ba4e6ccdb9830c148c4a8a69661368189a9761b6538304bca66206518cb29239c678bb0db5bc1d4b343404226cc1252694565270b712cad85913e4d450905176718aa92d2ea5bc9595730621a818b3246548ba9512625b4af8cb19e1e4548b514a55c328c92f256a5e1762467393b096294678db057246bd8bfa264cc48d351c625e519274dc4cc38caa8a54bc5699927a1b43f92329216e48c978b32a458c818ab97d08b524a933c518519622ce2dccb058cbd2dc999822464a4b68f22c2554529852e25d43899b2264cc5694f2b64c5370c131414a679552fa2ac9493329215a4cd2316ebc819e44c9189b224bd1962b4629550f25e55115116e4c49b9490f6304629422522dd170cf16e146638ba916189524215612a45d48295a29455ca49554dc24c5d5512fa2ac8b842b129e8c29611b4c946c4bc524ab15a5d45097d0639522ec314649569a8555352545849313126e4bd1b04299239c9d8cf3124bcbe94d1362dd290cb1ce25222ccf064a9e55854af253439ca70fa2dc2a4bd294e9)
(br 139
(k 8 20 0x20ab0a064d4d5054a267485596e2762766a8e61132ad631811632fcbb13b55c5cc6aa5e24c5f49b15b1675846a9032b22d5331970b751c5f94f27a32c939491552a497a521352d68989ea52b7832d3b29c08a558829962be8188308331432d3302b4bf5ad6d15b26c498b989b2dc56ccf46c26c0ad2a51b1825bc5e96116e3557326a1acdb12919e192ad93118a5646d92726a44c999660899364189f14a324358b31562be658bf1556540bccf14e36c7390531c524898bf059a5e4f51b16e3549986aa6a49cf3)
(br 153
(k 9 30 0xbeb4a27c3a8951823cc828d50a92f41825494231424c511a52c4152684b697d12ee48a31aa3a4c90692fa3543a8e326c3246d8e91aa38c798f20fa34a308d518a2c46089b0a91e4719630a9324b71c92da236969372ea5f4615611614f58d0e90a54f4aa9912c2324890648b753c9b94733a2c4bcb3214f191535a52764dcbe98d03096e2a4b89372ce9696306158482a521d228e2b4a94d41d45b8db17e4ac4b5471c65f459856cc934a4a48297d2ea3e89daf218e4b56d1421136946d8a6ada414918b31425f55721a5babe5b42297b534a39a70ea28455d7936a664be8e31aa9889495f5c4152a68bf08932c8d8e3554246a3ace0fa16638d554dc51c54a6a33e5ec6285ed13196af87516659c718a1246414be8798b312aaa8a6a62152b68648a26649a86a8cb5e448d37054a76b88c218a1e6af93b29c44cb68a6af66a49b9350a26653d6041aa634c933238d510c0a525a89a8798c516e29414cc9214368bd1622d44b8c156417e559231e62cc9b83ccbd38c555290e7196a78b09514ed2714729e5349d92b0448772accb13b2fc31da909b2626d850af229c324b09a94342c2534cb21a548648db2b45646093b15627ce312b3cd03)
(br 90
(k 8 23 0x67873a921667988694a32c6289a8b71963141a8710764dc7189f08a5083c9aa0555ac5ad57156584978cb11333c958a49553cd591713421446ab2a1493549d8c525a4c4a79352ea292678952c41626a8b1aaa46c2dcf317e32c3cd6d0e725e2ac9d92d2da46d4f1662946795f4a43cc40c57cb104f5bc5b95106a6a84b1511594d4b08b733c2c52712925c2cc610a23157904987d38c7518e2ac3d87105a2aa30891b3a194799123541a84495b2063cc8d9512768682069e92d26a22c4d8711e6674896242dc388c10ea0b5951071444a4b08390c628c1a8d55244f8449622ccbd)
(k 9 26 0x548ee35636ccb12a0c5544a30cb0ab44c6d98e206146a3a0e14657c588a520c36c5e93617631c9308313b28ce70a88bd28c8296f12e254e31351752a4899512b20d43c8c131a15528ed590a2ec4b96e0c91545287118a0aa9a98d23431cb785e9c61c66d92b0b73145bce70c705e36d030a518a234a90db29a3b89592925a6582accb16e16e498e71b6648a8886a5638d051551d57f1830f657cad8e31ce3a52705ea0a24e64879a6a38c528719b614a324cb13531c3a85d4c90da294bc959252524d50e90bb196648890a53cc3885692626e6d90a1122849b0359922acac97911a3a46a8cb0e92b4b7041c71ace1f4598d5624bc9372462fc5086d2924a832c8516626c329070d63428d9052f21c463959314324449491425888282dc4744c9d9670c54dc939030e92fc3b8589c61ec48ce712326a49c2b96616e838f31b63c85f8b726a16e8389515a5e4508899d226cc1841cbb3142fd0311b2cc6589d91b3cc2ace71b654a262249692911a2a446cbd2aa4d4638509ce41428d2b0a333c1ec4b0bf2b44d8e311b1566d88989a9469b8898c90772ac5f8e70934ac4d9d209b15a1547388544c4b9471064c49590525a33cb78429461aa658db2dc2ac6793720a1c6b9a0e256306648e349d4f22c36c548e72462c4608d50fe32453ca52564dc3a4c513b4d421c4b8832fa5ccaa8f313648ca499527ab0839d7918a4ad5913b49c48c9d94f1663cc73abe0c92768d8d524e56491995256a884285e9e61426a8b10632545187b07b32c2fd0311b2cc2065f92615217aaf8c531c4dcdb1370d5314e708513726c569c60d2624ac95533e9aad624617e798a48932b27183f14931c628ac90e554af8bda9e21a65843a6e26e32c4689b1522b4db61ca7)))))
(br 137
(br 115
(k 9 24 0x2724ec4689519e0aa254429a22325985993a2844d4aa88f0d646459863129214c90ab28628e63a6614a2f48b0872ea214b50c94c45f83448519210a55ca189b31c3eca90bd5443ed751295e4345331335ac02551c9895f2a23089c8aa49caa98d21abe8344bd2aa31c5886b142718528308a92f44595610a31c718ab1362544b93a2b22524296a1426296e45c0bd1f49991726250c2ad2926e9a86890a55c5b446b0a12638cb107d254534c50a3ad6aa8a793b3241f52b0aa933534a19512ae18eba8428ca4dc534ab12a2c49d8c53ec2f69492b1c62ac4a5552d4c10d12524ac4a495a9e10f5353b04aa9a9189c8ac98526e3154f0bd38c5f8baa7a2b25c5294d4276b383c94a5c459d3327acf822ccba9a28ccc83eb125ec9b92926649c50ae62728b8a78b11a2148baaf21923441b4b14340fc5ad471824ccbdaaa22e988ab9032aa4a49e96a6aa764a45354f1f64dc555392f2544989bd0da6343ed7d1555b45b4850950fb3251716a14d4cc9baea2fa1166a9392625445a9372942d52d089352112b68cf0fb29414cc51421ac5988330a26e648349aa4c535081a762d4a3a1a28e4a52b3a445ca190d28e4ac9d8630f2274508749aa3044a84faf233c598a916e17a2cc4b9160d522c9d9924c4f3)
(br 121
(k 8 27 0x5e8d52345b9612865d43d9990a11569c8a195717a5bcb09393a51723213a4f8558d52c408f4f49c89ca868b8a6b0a2c4529516244f445854a622ae9cada22e2c5590c914c2325e96a2b24e58705aa7a958468d50c491a66c588d52b28b86093e1aac38cf4a427c6aaf2256868af8a896a9d84f8c94b43542fc5b8cb45c48c54a52156298b796a24e4f88b8b56542528ba3e4b42a46489f27461d3b0b55e471a6a11618922cc90a53122fca930e1769a89512b22e2fc5d9aa33c38c8b8d51d25e89aa5a4341d46a96a5e461)
(k 9 26 0xa531c458610c71a45986513a23c9388d1622ec5f8e31561f460827d612d65b87da7229a4ccaa9072726549d864a4619e1f6c096f2c6555430b161c554588a5336b58b09236241b4649a215234868aae9484ccca927324ac90d14a5549593d0d122c919a330e314baa8e1a2bc89d8fb0bf162558b713533c6886925631d4f08914a5a85eaf2554ac8a61dc9c94218456a6a214c68cf2462b268868b121163450d099aaaca8b8955266be856d5524e4d4c48930c240c6793b1565a89a8795844a4ca8bf2be32a918b99895645d89a9a226ac28bcafa0fa8d97130448d750ac9a228e4cc9188b07328c468614a46289495917633c3088d12a9a91b15a1622749194a29ec4a9a2523453d1430c707d1a25b8c2156398aaa6e4ac2853d0854cc9390312b16e2accb0c51351a22acb726627cb7a760d14ecbb05528e8699217a27c5a88524e4e4869bd26a2ec4d43f8c5266254498ab13a214a519e7485653527a534588692723253135427432caba525bc2f59b09b32a6a8b30972ec32c770d52fc628a7af629e6384ec9d1aa2f6948afaae176b78771661aa6789d97d13a464af9562526382dd292aab19750c51aa0c28c9972aa9c85b8bd20627c1a8d10ee2cc63a66a683b832927354558cf08d02aa726a9361925fa620cb2766485599e4cc5f8c713eb685292713624c3d8284c72dc1eda908f1664a4d29551aa5e86a9a22ea1926a87b6544a432ac49391a4c115514a604368b5196d68aba621562b4948c4992548529291aa6784487b46411a6486397ab6a7a2ea2d49c8c10ee2c4558a199e13150cd519b5ac2f8b30d52fc15451cd50da464448d116a31ccb0cb2743123d83a4693ec2f9bf35a32c604659aa0d64f86a9761763ec2f893196468248c1152588328c7274b74d517)))
(br 147
(br 130
(k 8 29 0x2dc8b87732c4e845c32c5b1162f54312e318533064dc4f83b83194e1ec345a311e62c2989b8b726c2789f22e51d230a3a465f823d232cc4dccf1ce0d52764bc65976af85b89d97695832d4317e4dc6787b21a4ac738b358c22e9195625e13a8b8ab276564a88631172cc9589f1ce4dd33054897156659290f62f48f95f3064d45f8e70ab4cd4f0bb2b2254b715a284628bb2da1a4548b126c39c4d12f4c48b8b3a4657c43494a724d44e91f14332c19626a7625e09a519562725989d8ac9564355113b26648d850609ce9b9f60a532cb0829c9893528e4587713a2ac99992152608bd16b41c9584596e27c7385396633cf3)
(k 9 27 0x8b88915a6f47d9771521173549d1a2262ad86a9ce149354bd0da53c324a394929e11e28e9896b05b9aa528e745c68aea06aa2ebe8fb29e468345231821b4598bd5442ac2957d1a22b4328a111a156798e369422e22cd5276544a48c10e21e4688892322a8a48a561424664b522eab686a92a32a294e89a92da344558cf0ea4644486aa465a85296d2ce14abe8cb26e614af98f29e0d2a48fb1ce30a2f446b52948b781ed1724622e738a75647485843cce3564519070919c6608d11734e4528999922a47497a5ac4f87383d8a7324549791d22fa468b116e38c9d14f07b51d5f14912356450caf8b54bc9885da9e1e68b85f9d20c64c45296b1923a44f8e722e17a518f34cc324ac92f29e524998d132c4c41f498ab29c9aa28e292bd98b1a15b4b396f2be5acb19d519d28e634cc8e92925b5ab14a63c8f8304e703e9f6648bf08b32c5a8659aa2a4528428d52ec4e8648fb0750fa6a94e1f64bcb58572f439c919391e671848c9b1f699ae617622e6596729e2f4738978658f67d865a7a57c345470d561c0e4549c64b83ecb791750c39d331ad2909497f29e63c6a95f39c9896120e5ac4b8c94dd5506896e0ad4bc919920ca2dcc10fb39c8395110333c41d371514c460c9d9512b64cce91612c65448f9e622e2be7993b51c48c5d88b15a51cb393720e56c9d8cb38c2b24e9893225f43cc550d24dc9d96b05299214aaaac212e5a8a8aea1929e8919552c29c825ca53a407932c5a94a38c68a8e2469883c95a6aa6a1432b640c9585593b2b6525333544a47b2f21764f89499e276458afa9e252538fb05e8e35649493731657c4587195612f2f4629f62929d85eada1f6528478b717abe85296608f5d4c90fb2ec51d2b12b3a4e705e8d139c748a72665f46b2a20c91f67395f4c50d))
(br 152
(br 90
(k 5 13 0x1969a8c11430ab3a4d505233c869810c22f23c88b9624f496949)
(br 125
(k 8 22 0x1351564f48b8ad25a5541e55910a3042154d0a2182a48305592a226c8d8ad26a2dc7503a8a52c43c8cf10a4eca193d15a2a450a7209d234e9065a6a564c70468e6a68ad0ee524b68a68fe62c52959214be8db26e11a97829a5591b2142786d6949a85f53525e0ea9b8ab2368184f8a52fa4dc5585ba6a5d82481d95a33c429520734d53b21a6482a57126e2ea2dc5998122e4ec5d88531a9c96d139554a89490cb33c55caa9352926386097d21a28c658a52eaac828d392ac1243290d0c11a44ea9a2865f486981156534a88a192313e544978ab29a11c598a35bc50c3b97610a2a99238d05)
(k 9 30 0x7d36c2ac6da5620c5f822cd538c414b788b32c1b6a193b4d45349596347c4ed3713b56c25ea697546c28673a062b21ce81aaa1ce96873a7a1ce7484d52f2aa57c39d050629469d89a9031dc46d3d25a24657c24d7d2ce58ca78e711a0c741462a5e03b1e632ca94d4235590e740c24d51105135354a107929496af21aa1525650d2de48c40ce30d524c6284998e4dd870d519239ce929c55436c7d0b14e4638bf19619653ca50648bf6953b12329c39cc514d17d304d50d511a192739992f21aa74846a7232c5b8a694a29c8690a1d22be738b9a92544b3879ada5c49b838cf35545393d25c2469c94710a32cab943085324534f35645544e5232fe434568bf19615551cf327629c9ea060a539c748c22ea2be2726d8e7256298ab2464ecce8b1a862fabd9950c955cb384e57529c5358d0c10f259cb89472f62a44e8e35544eca1ada272305990850cb156076798e714e548d5272a482dcf319612a6a93b1824b85084e996354610c70c127c4e4db13a1dd590c9545054cc4dc8d99e2de13a34827a4e88b0fa4691b29e14d46c638792061f54315523c5584697e19e1563b98a18a5b99214918a50ca79923683f95a11a4d8428e214d1a46112a15557c4d8950c93546d86496e2b46298205e55c4f56d18a5242a9a915a1e44d94211b3a5990e90391421823499715a5245f8bb042294aa8cf0b73a4d50e21e4c686d0a2684b68c54e429eaa85356f324328bf5640ee648db05d8ee6a8a497e11eac84e95640c368cf2c44f4a488d85bc2353d294cb08a50c4a8b10ca47c6289d91b286a78ad136a6952284648a51663145d99d3525d49d0ca2c4569cd0e22fc2fcab0ab93a1b8790c733cca8559822decc88b1d21d23124e8c13326a8a78fa14a354614d42ac2b4d506aafa308c71661763b88d14f196b78cf41517)))
(br 167
(br 82
(k 9 32 0x32c0b10448b25e26a559331a231c5b8694a4868950ee40c2061ed3511e28cb992923e43c5b85ba762e6ad86595629c498bf26e27640cbb12a4cc4e49492f31c2fd0d14d1434a51b35433cbd13b04697b1566792f4a4968c50ee554fb10f0cf3ed2b0fb0b09f662c3f91921ea693d26e30a958aca3e5d44cc7d93d4b45641047d554585432e655cb59632e25e4ac90d2da2ecd0a5e2863ed5527a3245587d8fe0cf2246916211234a308bb12b3246783fada0fe9e842a5a1a425cb117c3558509696e22c3089321e4ec6793d26e4ac8f952948588c911f464a88d51dc6949e9852ea5644291929c2243b90328e1ec3487f1554bc3257521e4e855865a52154d198b17655c2ad031aa2741f694a760fe878252638aa8f96f13b4dd3536c5ec5594d08f25c6a935103126538cf18e1f66285b9762065f83e8fb20c434458831b6b98b694d4ac62c86a5a2663245e88316a4ac548bf16e3a4b7a8e7381d2659752e62869e8db2ae534b78b70e66a8830d558c8795b11224c9d9610e93ec275590e71f64ecab04e4d551c2a98e0c530a51c74abe584b68cf3324f45c54346c2c2a68c6a7233c6493b1f62f49a9522c256d191ab0a19f6c095729a6cc8796b06a8d2684c28932eeb992f2c627a8d87d95694a2e14314717e5bc62a3625c838cb0421f4c9137464c38950cb12e2852f1ce234232648cb26a24cbc929086234388d219236c738b711a45cc48fb2764d4c68312f2564389292ac1c41ec0fa518e736c45899a324284311924c36cad11a1e43b89522408b2243c94d28e6243b919214554613026149a95903b8c250c658bd0c631c3880d062155752f2315390772c436c638c517e5e49491910a45c538109124e83b86589650c7d8bd04b5549784308f2dc5552918117a9a90705e8c226a4ccc695560434885072108932a505)
(br 182
(k 8 27 0x17a4ec6290d19e4142d6414e70bd3ec5587398e2b28b8cb17629239ccc8bb2065847493927a4b4acb0a20a6788696a236414c512c38c4e4819462ec748949962526782a98e5bc838b190345c19e949052b440c9d4d4414c28414ad2f4a68b12aa2aa5d8689034d42fc979c61d20965e8cf31c2c50712f07d2ac5d85521a584a48b52762f481982498b78cb34a61c8c8a32065cc968ab27a2de73862a1a5549587d8cb4144153309a8cb1144b455133554978658ad4144152b0fb1d529324d094d0c110c549512065dcd787711a43d5522e5bc5593d3122b426642b0a4b49d842ac22ea3282b52d2060fcab83d8cb10c154c10ee2725592f0ad274a6871aea0ca1d4ac8a71121f460ac223eb7a6a29a4a496846b0a8d823c5c45f1c62ac9695f1424ec1d58919e46d2f2a26150d0c119b2a42a434956252718752c211ab789aa2e33c2663a9420f6638609a20f64ccc90b7a6a10ad28a95dc5bce7414db)
(br 192
(k 9 32 0x6aa664e91f31231c5690737a43c0cb1c6ac8493126a8aa34457cb0a722c25482a9121c63a8ac96a1f6678839614dc325194d44282dd8543436cbd02ecb136c1548b15a3a47d89a99e5dc3548d1120e62ec36c6a8c264850a7a0d536c650b726a224958ea1aa2866490a08b3558d02a9aa8686497a1922f4a90cf2d5291d5038ae25e4b08ad17e6d426eb08a916e6493920e9a83097a6343554d18d434428cf1a44d436d892ee4ec688a11623a4bc94927a2d52d0c90c24dc969892322a4678fb20eba89518a26640cbf85514643c7d96f26e6c440c68ac2224549072ae4e5550c70b10fb2dcbd19e13550cc918a26a28d7513b1b622c5b8a713538c4d9392526a836d330333ec6789b1a45ed7f2d61c626a99929286ab86a93b2529b90f0d52765d896a561aa28e818fb3a4e7155312584ba99738610a949712f651c6ad432b62363546389d2e23250310333c5a91909c91b554ab95b2de63cb59ad17a1751b64edaf1f640c4699b624d285acd54a466d972329e86a9471b6634c293b2c65bcd69492c256458b46192252658b196268c32cab2725bc5e8c49aa24c9da6a1ad584aa9392ee5d44288f2e63a4c695b60d170af8fb1b665c4797b2321529a8c512c838d516e1f44e4a49425641e45889326a32c7d95928c46c999370fe2f4638d514e22c478c50fb2dc2ac9319e18a5f92b0c528c8389ba32648588bd15232ce30cb0cb136b98bd1c615251caa87916238c2aa3623c2acb712a314b889aa322726a8a32b21082c4548e31fc1544b2765648c9a22e20d2ba8bd1a22dcc68d50a91a2a68a32b505)
(k 9 27 0x29ca39616ac459170c920a24cfb071a6a5b814b5a0cb414979351dc11ea691a065a6a4e57536c1522e6258ad4145b88d5e429a5ad8923257c9d88d342a483ed354b432c8285d9b69485ec73a0a36ca492d43429a8293b35a434968db3426949488d16ec6865855d29152aa8ab1350e28291909aa7251c6d9613b26c4bc8d51d2ba8c910526ac48aa9764ec3152d0db20aa88c89191195d5031055255f2de40c8b919081aea589ab21e9c92b534bd8a498a20a25e45d4d2ae5ecadb4a21a5ecc5a6615f18aba8756449b99914d584bc897aa24ec2be55cb99672de5849da9a2552d2522d44e4818414cb5d458858946312738bb36a55c8386258b163584949575344bd514d45348d6a41aa5acc495f25a2a45da526942286510a3146f4db6347d0819f6678738e32d656c458739f65bc39c5ccd54ec67862d7345c95845d7b2ae5bcb598725694845d7319e22c6d8d11f6a183ed290fa87897a322862863ed2f21e4dc1b694a6616e5854d0ee0cca5e63c3b98320e6dc4bc9726ebaa8e25e62894a2e0a6a669488b16a73c3b9b722e5fc4e9c52ea5acb090f23e40d7b2deaa85098d29a0da5889d0d55d4614b513b314aa8428ba9aa66cc68bb18a2d49b8a38b712e2ed552ae97a1a19e1aa41c9717923473846a5231c9b8a190f38c20633c6dac24dc5d8ab6ac50cb092916e5dcc79512ae66c5f9551c64e4c190721e4dcb595b5fc5849c9893ec1f639d8928cb7a6a0a621c4b82b91a24c538751552844487d1352f4096d29a2142628214c5b4a3ecc913b0fb5cd6f0a11aa718258b79924ea0aac8a689aaea45d3d))))
(br 130
(k 8 25 0x13325eb98cb534a39a30da4e4b78b6aa255c4356730e25295862ac24dc3554310d2ae57ca885e8a19964dd6b2b2be894a6a23e4cc958e326e5858d14d21a4e8a89431895b45493513aca8308a917d634ca93513a15912ab592f584225510bb5b4998d588d2b4152af9592a22848529c12a2a4a729a6a49c9593044bc14cc90a3304a69792922c4568429522ee5282a8a5254255811d54d4d109724639cb987726606150cdb126234b78ab1672fc8fa2e1512866593324628c2b8791425dc6887513e39c2da29a4f8ab23e4dcdb304294b10a932428c6098a13e4989514d2c29789c9c632a21a3c8c90c21825589d10a38c948a92dcfb)
(br 134
(k 7 21 0x9c98d1ce16ea68a692a2c43a8738db52496a862d4c79a12fa18cad93329a1d4bc9495b42dc5a8631d23044a88d21416e2d5a56d42fa5aab230e3ecc905ab4aa883cca5192534a9079ab255ca68d12363a424cc10b52c43a4c961416eb0861ce28c6ac8ad8e2116c291b2660da468748a73a20e4249895442d54905ba66a69aa25e354c5)
(k 9 28 0x286af95b0d55843a51718255c5c4fb26634434418c5694abe86a88d1d2a884a4d51c4274770bf40c1aa29c7d8c1654469d52525e857cd552432a46c8b8d126640cad8e9294a49522de46ca894916b2be3ed291c65f56d0c915215f5acc28fb4a460b4a0f3624c29511422742a92a052a86314918cf1ce36cc2a2e2368f862a664ac24c625231b65f4314e706494a3156d08f5442dd433ec47c8d94312a30a4e9a232a3ecb68bb1964e4ac8db38c04115a8b99615a274529a21a2a89390a54ac32cc512b1dc5451f19727a9989c9c632a4ccc13554d08d1b446c324a1ac24dc224a705494a314fb1d214e3ec99a525e4324949623452d0bd0a50d11d26a8b89291d25ea7a0e28187d2f2524ac8c51625a8104ad17e59c588e72de2ec8f858d432ce51c8fa5214e3ecad96738c559370f31ce5a9590fb0fb14ecf8a315638c4f4c128e2fc748cb13356c55d370949921d4518cf14a234ad0fc51c56a2e12a294569030c6234368c537a0143e852881b4a32c6289d2b6a384e9764e4d50d508b9aa22e5b93a286274611812da5687d9262861f46d1c61aa818a69b117e39c8fa662f260850cb718a5a8999e64b814c3496e5ac4a94d176304999032de2ac5f867a6e206748a6a3e56c5f456a2e1ce9c88b867a52658d62c5371c62d4498e722e33c3d8b729a20c999610a71c633ca30e3266798c08b747c5f891ace21e50c7193d32c3cce90718cf196a186aa3e45ca6a7213a4a83093912a274a685e9c6544749f600516a6a9172663ed5b0cb22e24c4a95b117354a887dac2304b78e32663cc970d518f38c38d372c233d0315535))))))))
(br 82
(br 84
(br 137
(k 8 20 0x15745cc751d5518e7390d23a12e5ccab2061ce8c99618a29a649354c432d790fb0a3534cf14d4b42d433c2f92932c5b865a2e27a98894a1a26abc8b31764b54317913529aa1a460e7312a697931654c9b96125219667a720fb2f44d89313a1161f4cb08a3425a8852462cc5d8cf3a432c4f8a31362cc9488b16e2525a88f08b09b5cd17155192418aaa3a4c4969e609e16a678cb07f3ec33c8d13a22e2b88ea660be3d84b8cf2062749f0713142dc1092d2a6688a991d196638419291e64784585a99e5188b899a5254c8e89f32421e658bd0bd23e5b88f11d624bc88e8c913e638d29294e42727d99e348d61e61a29683f8bf19e4dc6390f2f46485ea4640c99a0e0b52aa3149b8e9474588a79924c49c8cf0bf03d4a4d111d25a3457911d5c43253315326e4cc989392aa1fc5b87b3ed1b)
(br 147
(k 8 26 0x1c8c9214cb0ca4aca99892da4dc5ad1f4144e44bc852ee27ca998919e2a679a521474158524620a9d898b2a22e9e87389a1968e89493b312614ba99558410532d392da23ab093d276be81c43282a5888ea0627a58460d754d420a4f4949961969c9550329963cc8689f20e48c5591e1968f89ba064ecca83b8c913e4e49ba6a1960f6aa96e1960f63097e3488e9d205aada50d892fa4dce290d2aa4e4c68aa97d4146299518920a3ecaa91d11eba840c8f3a44f5190478d22c23e9a1324bd)
(br 142
(k 9 25 0x7d0cc0e91719e1ec978d22eabe89f17e0fae888d81d07d0ccb592f0cb3ecc90308fb25a4d49e9965f4b09374ec1ecb10b11b6324184cb19e2fca30d220c9b8a31923b92315636c4b8e710e0bc3f87b13e5ac8b05886922d0708b13e1f4678bf0bf4ccf305d4fb53cc297d0e620c838b310e14f2a64fc98aea0bd79069434e88b12aa2fcb71b526a2c42c45d2d427a5ec9a9cd16e11b2a65345faea1347118a26ade9796a44d52d0222aebe98d0652dae48de85e8baa5ad488db9a6c4a698d5844b4451792141943891b17a224bb88534a55497937392164b55c422e53c8b2c66c4a98459e65f453d7927622e695331172ce6149d92d1c428e4ccbc9372fa4eda512e1747d0aaa5e4dcfb03d22e2ac678152ce604be93b01527ada92d2d4715054a469408b33d1b13e2dc2f56f1ce3cc9d93f252da8a69292146d57913d5845d57d1a52368696b1071572768d90d29a2fc38b0a2522ad05096a8e4fc918f317a9a82dc7d1b628c57c658a33ec9198ec485589b93509a2249f93d29a174164652c263439d4f13b4cc1eae254c2f4ba87209abc86790a0b2108c48fa434e9)
(k 9 33 0x6349c9752e20c72fa3cc64aea26a2e91b38a18a34eaf98719e4d436d4f06598e7388f08b3cc5d462946a68baa72635a91755b43429caaa07d25e22c57cbd94345c79a9a22e9a8d2001d176d4bd94325622ea7a9a0e40890a0b713634aa78f35342e86390a5c45f89d32a4d44505595323633d4d13a1ce9ab123128684e4cb1763249a92312622c67865a2e54ca186db1247c9783e9e625e9ba0a04eae28b8b8a662ec5f8853a45bc5b9392465f4a19370ab4f4a991b0a34344e5551d27d82ea97a0a5b45d4a32e21f64291b1e62fd7913720648cbc83e9e633c7da5a0ab534a799654ca18bd414275352e220c9693d0c624cb0864a524dc43846c8b2ec22d2b13e17e81825ccb17e7988d8f348c236a786b0cb57ccf06787d32c2f8bf2c220cb709783e88257c1f53353c0e8969791624e4948ca1ac46c9a923224ca853c8f614be8b696117d614a9ae629a3250508f2864cd3d08f4dc4a52b36c4dcad8ad9921924a8bf2524bc5350520668873853ce722ce915b2ce3145f8a7931414535431952724290317126a2f4e923e8b84786d96e34a6786da5a48c6289f0db28c4d4e706dac29786587116e868435894c44ac3d8772465cc8b93130a55c7389f21a28c85085162315390658774e5050c53a4fb4ec2869b9311432f44d58923631c15c65a5241c9781521a2524289a9e6067a5232cad9314ec39d3525e464baa5a554b5))))
(br 90
(k 9 33 0x2ea16730e4ed1d13d3ecbd2a64b4a189791d4d4474f305a0e24e90d11e4485e8856840632ac8919e4344793749c5d4592fa554a28350ba3541aa2dc918f318e1aa8e92b27a5d45eae25093122e08515f31626ca1514d08832663528e88989b2de25c5dafa36ab681ce689aaaa85f4a130ac482855548c2aa509515d423c498b324e22cbe96d2061fc5d86513a4746789b45c4eca30509aa62535156071344344b71662fc678750822749a8790ca2ec5589b23a798bd2c21a25148993b1e64348e8630c70eeb081797a0ac1e4bb17320628cc091f1ce0ab4747399623aab85b8a8a5ea28518cb4ec156a3a460bd2ac479e630a51d892142149d879a1a4cc91838a0645c8e8c70cb19e3cc3f10d09ac49350848956430216e50c9386330a0e22853536a28eaa9aa4348d92d1123c8a2b52206c48d122e206ba93112e588678f627c18d2f26644c2188b14648c4bcd899e25ec38bc82224eb083d07225a2e98912711620c4389f14633cb093d26a4344d842b0e6a82c92610a10a798cf1364d4c483d1265846a92e2ae3f9a21e433c7d92f0e226c538b71e650833ca12ec584a29660851aa47c96a8624c598449764cc91961312638224cf2f41aa5098925a3cc22ccb14624c388b317e10a5e9b12c28e832c8511d2f4ab09f28e24c5091b11258a5209b11e3888513a4344589a9e65f45c47393517e5148908b1649885f8f226a8b85b8bd4a449d2f09a97a9182ec3184d9350fe818ab5c48998905149c1c50d14e28a5b8659420e42ed2914326a49c5b9166a9d208518e2ac5196d1121c467961564b89232364bd19)
(br 78
(k 9 29 0x45ca78a710e25c468448b717640c1842152711a458350891c436c3b8f26583e84bab26a83b8d52dc4188d10e0d4ba96110a184519161643f8971f62ad1300fc8920a624949963559907d1f60e23caf21764f85d96608922c9392f06a40d190f320e46c5b8b306a1649584521a354818a72fc127214f325e46445d4d2fa084514978459e653cc493b24e25d5907358449cd51b62c4d105b9ce32c36c818e7232a28d52f26248298e1aa1e44b83c9760841a86525a4147d8bf4c4628518314730d216422ca325201a8c87f1b125d4d0cb18c32cf303518a44d751a219646c4697e11640c978451f63cc6891b0fe3d89793e12f32c8c8f317e558308bf62440cc714f1051e601a8b8fb23e624cb18e2fc4f862a5e28cbb0bf0bf0d527047ac21ce658f313e4643f88d29c5d449d3341c0c62fcd687d20a4cccb1593444ed892ea17e5196111946c8386590749c97845a861163d83195627c50cc70bf1e63f8db214276318c508b976418851263cc8989795649c5188ba0618ab58538aa4cc3f83c93e22e47845834a9e45cb113b22627c8d87f15608ca792b11740cbf08d0c26885394331cd53243ec2465d94e07131477266176558559550c68b87989b5f43cc738716243149f0d549c49c658f32ae47c4789b11a1fc3893322e948658e71463cc8393318a2243c96e252868818c511724e6a9451362dcc490d2525f85f8e72cce9)
(br 48
(br 152
(k 5 14 0x6248f1e616456a0a4b49a85532a2cce88970735c48e8c5)
(br 99
(k 8 25 0x9b0a74d446d4f2561125b8a7a2e112658919ce22e818948c93ec0b732c36ca115f47455ccf05941422cd50631fc1f644a6a0d5284934a47386a8508b71cc2a6508c612a2257310a26a7385d88924c691172cc26a34a06126a1a0e5b91725e6acba8ad26a2ec4d85b93563ca123a144739036640ee2b55f056a069a8870ad2cc7388ba5e1b62cc730b323c4d56f2562ecc9514192af9751ce40c9e849a6a998678d520a39c6589b0720a25b9353441424d43eccaa860a150c5f8ae2cc26d8b1355d44145928e47481a8a584c4af208f9b632c739051a48da320b71f69486aa2e41473903232084711431921aa9a84d4b739c5d4b9a4626ac580cc891928c86aa0e22eb691d08926c2aa94865316584ba90d2da4648e8795e42ae51c5baea16e8e88eac223ab688ea525e447451ce721ea78b58fb62c22d071234658944c474c5)
(k 9 31 0x24e0bf4ed330bf44c49d0d15610a8188b1b61f436cfb09b4b44e4ad0c917e65865a3209b2fc9d8ab39c2065f93b1b62ac5b91933c6246490d1565e8978cb19e8e83b98a12d116648852722548c87d1e44cc44c5b9a23145e8e20b2354558690cf03519e3b86b2ea2e90707323c3d98a29a2c84588e4a447cd107324c5d4bd0e74d436c7f13328c32c15cbd49c24e6a8cf3cc23c629350ae8981fd1708f18a6d95618cc908514d6246a8ad2c25b84791b21a4a4b097514641c5e83fa263145b894a4e1e44a89b2fc5cc2fd5320a4ccd692f31249c738c50ca1e45ba320bf4a47125c33c4787718a40c3c89b16e1fc97864a4e0c944d1912a4e43e8712cc4fc4b885196414c49130f639c9391d0ee2f40bd6251d1ce3cc8285eb1641c5f85386312ab5873b2a14e6d82f52945c13c17a238fb1cc8685f0ee4581e8ca448c505586b1b628c8187b21a2fc39c318ee448948ca2724a47102423a3ec938cf17e26c89818c730ee45855a2e448790ca08b08e1948689b0e22543b9123ccbb8bf08a39c10a8a3142b8510641b6948721ce8c85b88d05691214282a8a4b4db88529a142c488ba2628ac584bc39a8a6247d9b726c2b42f4b749c414c5a321b61295156b41c4b44a5a528a2147387712e8e85b8ae08a3c8d23542fc39c3143b17e1dc8699629c55839a0e11c45d131174649a84590d49c12e938aa98529a5c4c511a6a845c73a8a44c9798920e1ec9d8d53cc4bc7395326e4d432c6321a2acfb146649761b63ec4d8e710e29c2ec8b11e254598770bb116678428cb3443f82112f276518679561465f8511391462149690d2a2584ba91d624354c50a346579)))
(br 66
(k 9 32 0x17a0cb1a43187713e1649732a534ac9051b64642282acdb17a6549388b99e27c32cfb1e65ac22c891ce234c90f228433c5196e1d2398458b735446cbf1660678c6948e625c978bd16621c4f87717e41cc91294e4568410a226e3481b8e208b5149d92f17a5541d8e71e6474e906d8e23e8af9292ac18f4a4978ab15c5fa4e11d2846d8f34340ee8b8a78fa4e48d96b3540ee7489c9b62866a8bf5e43ec819310cf53c33ca112621c4f91717e4d88b91b29e8c87d87d0be22ca189b07733c4f91215607e6d81f1f61646585f0361146787105f1e42b97913e354b72ec17e4b89f0c936c7383e96e1d4598890370be18caf88d1362dc509f69985b8db1421dc9390321a26c2a85f09e234658791191cc8787f11e2fc4f8b31aa5385b873823a764141fcbf28c234c913b2ae28839a3207a6d88c93b32c15d270b71162248f051051324bd14e1925686486b2cc20a2c8875140572dc59354d107d1424146d8e71aa1645146247d32a4f4694caa521129c8518b222e1461ac7d26689857c896c41f41b03ec63564452dc22e39d4517a1647100e5292b2509953121363e84da661367d8508e21656d09b29c6244495f13633cd101c8794e531094abe252b682108b5c43d9310a26844b5890d2bc88b8d11f624cc90d51f651c9987b05ba52354aca2e48cc482dd4539c4bc449b64c440c3f99229c39c6497aa18658919ce46c5e9072f229c4ad051b64cc9692f464c7)
(k 9 31 0x588ad0cb14e2b4c90970e71d2a28710c62245889f2b62548cb022cc28d270cb1452c4b70c91a436ca10174658f32524b9165648c88908b2c45087db2a12ebc96b1662b41b99e26231464a5a15a08a128b11ce4b43897e4e41dc7485b8e61ec6045ba1a1d21a83dac20ec2dc6d8fa23a79833cfb1c456845a6e1b61d245af20c54eca71292728b88e95b39c9c8ad20a46cac9cd23e15a939555ac4ecc0b4612aca83ebaa1625657908d95554d1725223e1b63ea5e192228649f606220a4a92625e46c3a53125253c7391327a3023a41132c4e4aa8459d2654538c911a2b4828d2c6839c9d99647439c4f96e4146d8328db1ce11a64a2e0e9196399e607d2c5070b70c916e3a4cb0e9104838f305d5ac08e7487e2fc538db0c95844a8d21922245b8571e62c4168f61ce2dc7989511238836c8919e2c4ad07d99e39cac8bf18a4146d8388fabc8458f327229c7497929e86a8a1192c4678e717e314b08a713123664a5a1292f21f48388b9b629c9a87318a9c8a79d24b4569425d84b819e128b72d6b889c9624595902349710e27c8b32428a4baf20973a4648d208712e3a45156b0621c4739762dc4f8fa0c551547045a8a5084a4469765689497e116518370974ccd50228b745c114fb1462b41b81d94e2cc9c88b1fc8b91d14244c939232065844987520a3cc6d8ad0a25ac4f8629624583149756433c37232116448a70a706292e658452d64cc9492711733c068371f66483d864a2e5f8328fb06e354458fe19659845a5a1169c8aa1f645c6291d0b714244c5f8b323a1dc49979117414284ad19e354738178d21175644518aa28aca620e6998228ac8e62a86a8ad2f281844a5a1955151907315a5385688d9f622c5d87d324c7))))))
(br 77
(br 137
(br 91
(k 8 36 0x49cd51462ac798c11126245145591721449839d591aa284518c12f43553d25a18234455ae650cc091715a31c4589d27a32c5e8c0a9e2fc479aa6244f52325a1567385e91216a3449688b2c42f47394616279a5228a8c8948a35c42526888927a45c4f44790f29e48cc1146a686389f11e7d85a8d52625343147913a5c47d9231e6174969d21e645ccf0b31165d48694d2464b47993d2662527d83cc6090a48c218730ea4a4248550a62b48c8e91423545d97a33c6918919e4a4798bb13a4cc5a83ccbd0ea3e894a461e439cd118a514988c22361a23128b895304518cf35a2b42f4a111b25c2f4cb0bf39c45cc50791a245c34981196254748e71466a84f9161ce5887393a468514c113d2d4628b312a31c4584f48d89e55c999f6266bc8b11d228e57c628c228c5cc9e8fb1662fc970fb33d1d)
(k 9 27 0x27e8b92719e18e2a4e727a4b42986a9a23ec57435529232182a686aa7a1829c85a9524b433c5316d2b46897a22e3547da620c71a6254ba8bf1ce8b8d22be33c6111a1373ed1d0d10c145ca783ea523144646a96a2243126588b98241c344d549c474a305ea2e4682c4549960fa254690ab2fc9e88b98e1ec8e86393e0bd23c588d513e16ce70d52341d43e8f328c2b25e854a3a28cd351c474438ab13e1a45888d14c16a508d10bd23a738c20d1564cf0b31a62ec989710a916a28c1f4b11123049889c8b5a4e8b8738d550ca8aba11755c45cbd18a1d494a9a0f33048d0e714c39c5e8c21ce9e81f4d534463ccf23a9184f8749ce1fc468ab0be1ec16a4f917354688bf2e28183e89496a9684685e8a13543093d0ee25c628c716628c5482f517474354b10c64b53305e93e15c4387b1621d49c8ab17646c39ccf3ec3906a96a2c41aa718951a248c354c7304598a915a18e4f86a9762fc2d4738be3ec5f45099e1ce8788eaa222e354750e31763548d0d518e2cc818ab2da45c308a91f64649d0d12fa32c3c8acaa2284718598ea27a4a4b50a117a3085a8bb4742d458952176679e611e35445cbf4cc930bb0cf4749f95916241c518d31e61966087d0c12d439c8b0cf53c1b44291e4cc688c509699e3a8753ed1724641c608f32365c5551a24ac51d9514f4dc2ad330bb15a464b88952522d53d1890d29f82151709f2d44a89e12a1fc5a96216a968ba8d133c214c508b1f64cc628f3434bd0b11763cc5a8c71821ec5193d0a921c998fb17c62410aa3a5224e285230a13cc304ab21a1822d51d0b139c45c5a98e24e9989187f28c2eccf10d344d50bc879a5232ca69822247498918a5648e8b112e196678679ce4685a92930a2cc49945106304568bb2b227c62873962234b88fb43c5d))
(br 142
(br 116
(k 7 19 0x1523cc5b85b9820d648cda8b712e184c497a2361e6258c987239c6792716e25c2e8d31a42f52904297a2dc9316b0c7254ad16b16e3ec498cf2842b57d29e9487f20e4fcad8cb0a249c3e96b1e629c4a86789711639c691823154509f14e2465e8a319e2fc5b8c515a6a82f53316e314518bf1a65f49189f1ce33d47)
(br 84
(k 7 28 0x53c9992f18a5e84f9762d4838a308529c2665e8830fa25c3187b32c31c658ba1f629d7d09497a32d1704f2cc5f44fc7f13e13e508b33cc1fc4f865a8e1783048512d3315a4c4438a122e1945888b98a27c0f8999463164a4612de266be8b320e4dc284829f62fa5382f36c32c48cf312a314e70b505314e2497e1a61742b4db1462cc5f8cb1ce4348b0568852627d94f1b6116a68cb20e3cccf)
(br 68
(k 9 30 0xfa304caaea0fa8294504297a3040965ea1a5a85b97e19d214a68c10d2aa87386085b96a5e89718e36c9e88d29c182a492a17e142279161b632c5e9052c499812e32c4b2f43a85520e11c508818e3304434bf1272ec2f4c714607f21451cc136c5148d05d89e82ab214e31c9991727c0b7214bd2924dc8191b20e1d45d88d14620e368214b52fc18e5a9822542e89f0b722c11a999b63585199e0db2f417a5b86b0e61b64ba5e22c8282797600d214cf10e39c3f8a693e29e48c8285510e1fc678db1ce3d8ac98931c524b112f28cfb08b0491c65b8875549f92b38a6d49688b0e61d4368e70732ec498bf04a19424c5da0a5e81493e13ec2845a8a17eca85e82dcfb0b717a4145892e21cc113e1d4db0a117a6785e8bf96e28c2145d0f26046785e96a2bea28afade63a52016e4b89e524838cb19e5ac7988b0a22ec8507a1cc26836c799470c638ca882111640c851f427e25a1a2522d43988b0fe32c5d96d31c2d4931611942dc9506916a9197a2842dc5d14623461)
(k 9 26 0x22e5d92308b32c5b979053ccf2f2458bf24624c3d8b71960e43296223636c5308b13eb588b88ba5222e6797931c142a48d50614a44297a0972845e4c72aa2f4ba89f2b2584a69491a67d8308588f22144f8524bf8db0e6588770fe2144b8cb18e6a88d9f61625e88d1f43545e4b71962345e86995a2fccca661965386c4bd07231c5d8610d5214468cf17e5181ec5b87f15733c538b31ce31c5d8f21845e8bf13e584c507d19e3ec9510513e1051a42ac9f1141a53f2d61269982dc4129c588258c717a4dc3984907a2ec7d0bd0ce97a4288d1621785b98a13114e97840c7d13c9f96b35436c61c8396325646c638f332a278950b1156be8a7a6e117174a794717aaf863a46096b585383e0c71243c93e0d227c6d95117a498af92f2362ec4a8ab3ed4904f05d0f2538a288518a8b86aae222e1c9331f610a5b85ba0a1aa148bd1966259904290d18e718a118a28c174491660694ccdb1f64141249f0792c40d222872254568fe1171aa2ec539555ccce93727a51cd292b2141aa9799d2da4ac9b8fa5e84f8bd52425c698fe1aa2f4ab0a397a588a38a4a5e4f49593722e142ca8a6b4a2b4db099aaa61c8d90729e29c5d96324c36d4514f0db4cd57042aaa6148695f14e2345d8b132c45c4f9333cc4dc36c7d92f14e2cc5ba661b6a2a0a12b5cc2993d2da29caf9054fd290d512a2dc1a4850d54a4bf30434c284368521848d8fb21a1443ec7112e4b4458b30e31e613e3ccd30f32dc62824cd531c13e508c51a63a92d1e455827d2939c3541d4791623f80e2aa95925a3ec2927a12e5b43d8bb0da508930c25e822c792fcb5))))
(br 152
(k 9 30 0x3149c8fb052254a28693120ab36aa691b21a4b42b47514d3ec5259526629a7989314d5f45346792a2dc22e629ce29c628e314e2ac9b95d0ca6d90314222c5186299634c5f8750751967990d17633c314e75644e4574be8a7305450aaab2cc854995624b11452b2bc8559d21525a80d3304ac8ee33c5f8c71160c40c8e9524998ac8826042462740ee4ea2e17c5d9822142748b17e3a46386395a4f43048d0ea33c5b8d208b2c48689f18e1746d8390ee2888b88b09d36c628c732c156748e21393046d8ad19e32c4ccc709d2ec930589172ece708b9892b20fe3e98243428cc711732c738a4a5e5e4678ac93353c628ad1162c4b89422e25a9aa16e2da638c50fa2fc5249c85d1b65644788515a3685b8c218e5d85897129a56445c7732c2cc16e8b9624589195916e31cfb09329c36c798bf16e29c6a85384212c1e8b107910a14e3ed391b6274508ad24c518498ee1243ecbb24e25c29ccb12f2ae49c65a2e608568558b1266658a110a2e638c9311628e8b8bf17627c2c46d8a722e6086da4607636c4789f116798cf16d12356caab1a29e554ab9491ce7d8b692f15a9f8a32a505)
(k 9 32 0x950fa3425a8690b52dcd4871a8e57c559510aa9c60ca23c2f4b53cc155304449e6428bf04597a214b715508538c3c8bf28a73851c855842d5370c12741b41a48503e9825888a26e62ab212a9e83cc574b51a639cbd27a2fc751390748a1ab2ba85d36a254ca97ac48aa8a48c512a4dc7197a4f48d13715608b5646891e67813ebe9613125bc67aba1590e74ac5f8e32b63055d2e65843cd3351c48d9929e2bab58a795d57c30427d3313a2d52f0ccab22fcb58b715939c5392b17a144ba9893445f44dc8192b2aaaca721493324ac3d8ab30629d590d256ca796b0e74e545062c69b2a2ecb58392b6608cf17e1c4688b116e6240f2beb7a53d17050b2a554a1a7a19521c214bd13e2dc51c5b9451f4e935432a6a8e59955645397717e27c2f46a8791d25b85eb521a2b6895ad61ce3a86899e1aaaf9454344fc096659aa5f4c495f0d12142c52317e0e422cb72ee1aa978750a1234162a48da1ec5242ec428b73cc7d93e1a6b68ab0b72cc2c4a91432466785d88b9c610a2cc7d8b520e5842d57d0feac86a97e34c38c56ada0de95f45c5faaa659a927a33cbd0cf2668689197d0b1564c489baba4e432ce91060d128a658ac9c6176918fa1d2458aca9e25e4e4919f61662f4b708357ce74a413c4e8ad0ea1fc348ab1aa25e2ed5533a9187b2d6184585170bb07c34dab26626e2585d92e1165183089e21a598a70fe2ac142ac99e53ca8834cf31561769796b146b98428429122b44a8a10c21c45196e5e85e88f0b72ec7985b9a229ca787f0be29e678720fb0bb4bc958f31aa28c558551661843f97a3e8698a7a8648c798cf51c344bf0518c61563cc7709e1568b88b0f333c23cb711721aac8ac9614ac564d532c32c5689d0f322c3d8bf1562544f8b322e16e7da8a17a2ecb692f28a3ec588c515532ca38b70549a228c7d89f176a18bf0fb53c16e345594ac32d1739d05))))
(br 137
(br 57
(br 139
(k 9 31 0x16e948a12de25ca793117a1c4a9abe19254867a86194be814d4f432d6b215890cf2547994d23a2ac5b8550ea33d890f65f5310cb29aa183a92e4ccb08608af90aac857d1d6645646514d1829c8a69d22ae4eaea0b99872be25cd09235d5890e21142a9712fa724d48652b24e4948e95b42f44f43a8bf1822ec4f959286ab8cb2c24cc9c87b4641d49c8a913a4ec659852523a4919a6069a7227c5098917625c9d93d2525e9190f23a44e85e95217a564cf5741923cc5688f13aa69331964e4ac8b711f4a43a56d2fa2f4a191a0c16549891d2c457c3253d27e0fa9c8a1a9a2a6ac9310469962cc639435b432c5f9622be8e86085490a7485f8e925432c4a54334d550a19925b4798ad3322ac3f93915708d39c4f8f31561fc34a520fe678b589db365b8304a69926643283cd5f5641956b1572549d93919e5886085b9763cd1d0e72fa6388f93b2062844a9a62a655d1951414327c589761922849d18e18c5591d16b19648cd31d213e2ec304bd0c222c5884f9a25b9aa07e40c40d6b0bb6045551f0c624c24c6b0e34ec2f4fb0d317e38c9d9811ec1ec699561aa2cc0ee6097f4e47d94339c3549d8bb24624c5e8e73026784990319e166558d51a6748919551164fcc294f17617a47d5f34220c8e8e911f23aad859d7d4ec2bebe9554f4474cf2dc17e38cbd23e39cf30599ce152589610a92dc464e314216e0da548ad3244f4c70bf10e25c3b85f1924e89f95f3cc11a648931d233c568cd96e474c48c70d40d4c38439822ac688cf2f4274d532d35)
(br 125
(k 7 25 0x5511a27c3c87f1262143a450ccf2a4af8648cf46d230ae17c3b8531062ac3f9571162844f8e21d23d86791e2c440c9713a0ab18e649821d29d85dab24e4324a304799213b474cf18a554cb0870cb2ac304b312931c62827d4318a5e83fa3a29aba8a1992286a99570bd1669185499e0cf11d2a4bd0f2154a28851821564989d0cf3244d4c50a348c599d2738678a69394ecd3)
(br 104
(k 8 19 0x4689350c8385499647c608754d44a46511930e2f43f9032ae46c60b2a0aa58867ab219f3129a8b38c111a50c4a4b110309f0e47d574564c903d252ca8afa1a1469e8c70c92b4d5058581324950c905dabe3249307240c718b312a31c6986592ea29751fc6324c3d8bf0d62763b89f20631c5989d95f60ca984e8a926e38c27c5993328c47d530bf40c63ad609732c8b1570b738c459065bd6b126304af87b2e65d4b196717e1168f88fa664dcabb16276958518bf2560bf28d3b48ce70a30b12fc26aaf9760ba9b92d1591125e9510b14642f48f95a162548274bf1d42f4af84b8ea2c4b70a907e13c8698b17e354519921761dc2a8ad1ce33c5b8bf48cf3)
(br 103
(k 0 0 0x0)
(br 181
(k 9 23 0x519332dc57c6a845a3a5e8998f32723549f0a921c4cc22c999522281f4c113a2cd590a91824986a9331332fc32c7f29e5585e831c31cb714657cd51a62cc629422fc61079aba1a4a78a127222c590a946431c568c108f29e43c638c12dc4a453d1d1e643c9197a2cce90d516e27c8e8bf1662a47909997a2fc6988722427c4486391d2842cc950608fa7482acc111422c7918a08b2f42286910e24c4a94f2a42542e9231263cc478b30109823e89a99615423c850ea1165094529e3148d07d2be182508bf08d314bc8953541542288f1262543a8448d232c629450bd3548e8c226a1d26a9592324e9ce272ae9ce67cbc95324622c4e4891336a4cc84a9522668c82aa9e1161f845b1246c5686aa3a1162dc3ea521162546a9e6077354d32c42b46585b93313b32c9d07d41c32c770b754c2b4b31d246c1f4c107d47432d030bf13e23cc48c53542fcab08b0a953c598ab31c26a738c520616e6a9230c52cc438ab23a308ab9463ccc9)
(k 9 25 0x15907d4d44d4558d30a34ec469aa1ec0726a8ad1d23049f32c4787f13e38c22ca112e2b4548a317e7987983914c3cc3f0c10723147488917e31c428ad1442ac611351263a8738f31a413e0ee738e34d4458659127143497a21c01810e5d89d57c1aa5d95123241c588cb1dc274e70e723c39c8e92e38c354d311d31c1627395315634c4eca311e1ec7d53c2ac658a313e43c3049d0c213a568799762cc464748c1352604449290d25e8749a6be83e8d51a61841f8ad166224608870d557c3550f17e918a28958bb083354628a3232a9865a1a13539ca28459aa9d853c9e9cec29a70d566c22c7394323e55ccd95b21a1ce9d8632f20cc0ccd527eaf95115f07d324568d52ae39c51a3a2b62ec8e8cb33628cd398e10a39c9f09d95b67c8c9a9262564a8a462ae57c8f9e61d25996e2564fc3b85e9960fe6a8c91c623c39c9d93e23a2066090723625cbf03fa3a598af97f11e14c354610cb555290e72fa69c9b97f2522dca313531d33))))))
(br 62
(br 100
(k 8 24 0xb58f326a549292cc8e85ba2e2367194f20611228486926266838278b30ee40c919171e616c3598211658823c972ea4d45893f246474839332ac2dc2f82f9e640c688772742dd0f0e313a22c5892715610c8193e1272dc9a9d20552dc304851352a49888f12946c598d10ee7d85b89d3142745588b1e63444684f3542a45b8c121a1c64791b25221c8185528a224274459422348e8d512611e5585b8bd16618a8b8a91562368e89ab122528792e65845c3444a54f2dc971533ec3cd7311727c5898914546c3cc9514513e4d49f8e920e21455a3a1623cd1911731455413d1b354625230e311e5cd312ec5145ccbb1525d4478152a696125a24c4596ec49030952cc2dca10b75f413d591435543a8548a12f456c7d92b304206609355b42dd1913341c5551b04e976284d51352acc7)
(br 115
(k 9 24 0x14232c40ca30b23148c85a9622543a49f0690f64ea6a15631c4d4c116d32c4a8ae96a314ba93123a5489a89d1565988f02ace32325e87b1a22ccac89c8f223c32c850ea2545a8659d2514564c50a30a132cd52460e92f4518d518a464c70e430428c3f962254a18c71660b12cc519a218e4f84f9d207f57cab2561828c92618e32c5189f2a4658149d2254bd11a24c6a8792b216a196549032864e42d87f2c431ca10b534428c5a8a11962a8658552cc1dc4389c9262cc28c5523a1fc2798216211a608a116665c47a6214623a608d618228c548b507f4744f8a125c50c598a320c25c9491918e2d4751749711e4343089313e2cc2d45e9a216a4589488528c1d49d12a514bc8c512b10627c20cd112a22cd50d50d52847913546432c314b51825886084b8f24a48d13b0bd0ca2c53516a5acba9523120d2a68959aa4d4a786a92b5144d4c50d54c4e910f11e4649585724e3152308b2fe10a4f89da9e3124d4a9474b7)
(br 121
(k 8 25 0x852f43288311651cb59170ea474498b529a16a8684b88b966608a691f46c2c49d0429a251ca2a5212629a6888d17c1264f88d3542a4448a127e21ca396b1263048f9560fe4a44587b22e234176af8970b62f91d0d513c2ecbd32c2a4658d520e4789b8b52b24d44e9290fe4743a85f1822ac6a88b28e51826a548b527c2ecd108e31e6585d89e1a22f89710e22e47832c8f2c42c42a4ab51c2ba3544797923a15c2f8872ec41cd148c32c5e8a3162609c614202f47c9f97a32c1fd1d07f1565148b13a2b24644489d16a3a85e9532ec2f8429452366882d4d11521a4b117316a0feaa8834a42d49a91d2521e4a28a113a2c42f4bb27c2f42f4a923cb7)
(k 9 30 0xa953c5096b27e41ca39371c631c698ab2463a44a85104215928453c25c548751fc1097a1a631d1f08b5144e84b81ece32f44d4e928a275290be1762ea2a45d96e5b4a289d18e47a2e08516a4744a8931d25b8550b74e48386d0c71e44e8751564f95227c4187918e34c9188d2f2464235390ea06b23e5b95616b2dc8f0b72844a82f5173a4a289d0c724c838d20ab45c4a8b528a5883fa3611f45cb30c7252518152284328750aa4ec474b51d215c298fb24618c2849311d34cb71662de5197a22e469450ab4d43d8791621c85e98a16a4a4599452da15c5489d18e2c4d105b8368bb18a4784109e1644a51d2e60f42a45f11d31c2dcd10ee8b90f0fe6582c55918216e2ba196498f231c469470bb3453517a1244a8ab09f0c70f2184c88b117a32c692841ddc92364c44d5990856248b850841a6a5f4a681a4a12544786d13e22cd088d1962f45d82549f34462828c819171e41b4bb18258a7209f0fe254793228e843caa9370b648cc7156234718cb04f1969a97b17649caf91709322c196438b72c43048f0871b42ec17ca111a4f85b9a29485748524e274be97520621ca685198232c698610d2474558c50f223c8b88d12a4e4590c705093e5b88f0ee5f48690324e21465850a2e176698948a212928589069254535230ab16e8e85091a0fe13e5d8a32f41e4c53a4d5))))
(br 125
(k 8 23 0x2ad1d0bb33c4dca90574e92f5350a947c93863a464fc26e6791e2523d85b8aaa46254a28c52364b4cea8616e58826e8d99e514b50a197a40c970bb16e4e8478ab16a22d3b13512933c5894332c33c3a52919669864aae2520cb26a748d2112344628b313a3d87511a17a5b4a91352ec1c4a696226a192658b712a6f43f8b52b42dd451451964ecaba3a2522c42dcc734c4fa2e0b74a43293b2464dc5585d9d227c8da7218e474a30ab28a1529495329a2744288f1275f420d431a2196498c911f2cc4d465abe0fe8e8638a30b64f89b99e48ce7)
(br 104
(k 7 17 0x4a87911216431c7516e2865e8949660554a44e8e32342525990a3025a864855354154a692947c1557905516a3545996216a48c638a6a3e274798c92f216e1c4649aa22e3b858966ac91a2b4449470725d9430aa1fc239621aa5b83590333c354b51820ee47c9f1c613e6384e8b239c698154572cd45)
(k 9 26 0x9a97a6a97d29a25cac8bb1664745b9190ea2345aca90da1e4284358752b44e84b8ab0ab38c6385e9ce2cc5d99218a0ba638cb166bc89488e97639c698bd2c417c6a83f98e2ec6585489e47c31ce71554fc5992619679833d2910a17a7394513e112214569421e4284d512913e7983c8b71822241ce4497aac8206509aa184598bb0da08b1e47523625c4a8650af9425e83cb422ac288411743545d88f10633c368772060ee4f8589822cc4aaf20af93733c698c513e39d1d1e62c42ad352a427c738f31560544992b27e4ecd697d0725d4b09513125b4968c4a6a749192d431c648639ce0766785a9e638c2d83149f16a5585e976918588749ce1d22f4d50b116e3c89f0ab0e45491902c8712762f4878971662a4930be2ec8f96d13e45850ccf25255ca693915a305230cf1442c4458cb1662a4f30891520285487116e1e4a397129a3cc9485110422c638b319e16a738412321242c8890c24e4750a918e2dc690349aa46aba0632dc3a42ec9d324798cb20616e3c8e70ab1962ec31cd518a1c6738e91354743c8b73042aa608e918a284bd11f1765983489523a10a5e8c52a4182558fe16207e648771aa15a2f8e30972cc5584e9421fc16e179521962dc5d89e1764f91606e174548e904f15206e1f96e17cd30ab1422b49487f0772ec458950cb2f4174749aa13a3c85e8a131c515190bd2a4066558d5314274274a124669834c6b1962f47188f1533146a96e228324b703a4ab2dcbd0a131423a5e86d196314d307f35431447cb72742cc5f0c723c274f30c71e42ac5989d2ec2dca918417a608b71d215423cb10b75142e91d0772842cc791522b432cf313a0521e4d52d517)))))
(br 142
(br 95
(k 0 0 0x0)
(br 62
(br 79
(k 7 27 0x6396e2f49784a8d64dc2987714e6495712741c8187f15610a3687d92e2cc2765b9b61767985d8e216e468a30e9314588798629764c429cdb0fb31c315331054a43ed170fb22e649521e65849991729a69825d3322e2845193724e31c838a735431c2ec69927322544989aa25cc48a918a0522a4bd0b220e2f575103584b5)
(br 63
(br 167
(k 8 29 0x13338cdb1f61dc318b114621cd18ab2b65ac3ec71ac631e9593f116658d2a0e45c9b8214e3094b4a2f4cb0db14c4a88b2d6236a887710625ea28d7a624fc2f5170bd3a46950726eb98548a355c4bc8d9892d645c25cab2c6196af88b2a64acab93729c564d30b994546ca992b52438c55c719422544998e0a936c2a4ab96e27e5591713324c50851a9210a718d37241aa63c8b8e326a54c4192e2e610a659821b62f50d26e2e67d85e8ee1967486498a2545ccd30f219234c608d55241f6518cb55c4ac6596a22c1965098e2c428eb09492d6534ab8e926a4fc4592b2a628c2f4c725e4dc8387710e45ca964c0e42a4cb0ab1965e92b2925ad270db17a324439970db5545a8830b538c3c8c70ab29c498d30a945c9586d9f664503)
(k 9 27 0x16b2a2b98931b639c65d230e35e4638d30892f24b894b221e6748b9a9a24e41d550e91b61b6cb93115556c9592926e48d330a90bd3cc69a0a1c61c6ada2e21a49c819291aa46ca99172461964487d84b9125b8b99e61e62dd5b0ab4dc1dc5b8ab2cc2061956334c65cc72ee05e438ab89a99649c4cd471e63eca294913328e94863a6e34d611230b53cc6594712740c649872364a50757c5181acbd18a354828a72acaa859abebb8c708e096698498b627e6584fccb25c40c8b07189673863a6e1794ccdb0658962666da3611b10a71a2e18e36cfb0692f264c196648c716234d811524a4414648a112a2c46d2a236e604c3a6a2568188b90351429c314fb2665b4a884baaa1442cc6913324c850c0a6654d5f0f341c2523548512a24c1e8790ba12e2c8751625a8838e34dd631370b546c8b93527e41c658e32f21a62d44489518a2c4648c115253895a8e18a2a431cc922c8716b09496e196649571555cc32d990cb24cbc8e94cc4ccfb2924dc3ece715b0a12cc7da2e2be45c6aa06156838bb8cb22e57d1b1cc32ca4871a6e12ea296716e56c3cd5f0b54fc99832d2b51c2ac73af21668b8999d21c67da4ebf881832cbd1b664c818951612cd3322e3ec2f45b8851053243253512a314a906d2c428464aa217a29cd50ea11271824ce30b72ac398e72ae224b089709732c38c8726e1c632cab8e70e64dca707712c1f6518b336e58cb08cb12e6d86d8bd2d65d45ba5641c2dc4a8c52a4c11590ea2245483c9aa2c4b502596a29c1cc8922e31432c8731d2f))
(k 9 27 0x2dd1b0b641c749031e64dc2997319251c2a8a32246285391b26e4a85b8fb4ac29cc7028ca99f641cb71ac1ac3d8ae079324e304a94e2d43a9632cc2a4398c10551ac8d0c50c14d41ccc91624ec938e30bb2343146a8c71922585d9b6142598ee10a17a324629451aa6249a8892ec2ec6b0951aa5a88b93731c2146a86b39c2cc358aa1aa2365e9460c531c2acb751c22e608a33cc8704688524e1c4798575cc2995b27621c5b92b0c110a2a4234c5166284fb0a74dc304508ea24e6a85d8a797a14d070bd1525a92e0611122143d98e254718564b51524b8638ea0aa41c698e924c4685498a1265884ad892365ccbb9171ce20c41c8712e5d8658419522c44988da0634c9388d29c4ac3a4d309332c4ed530ae1266385daae2563994720e2c625a7d95346c32c2549d9822c25e8b518e7184b8e318e4ac538731b624d332dc29c2aa6a996256869452b654c5d8b3a464dc162a69c629e0bd54cdb25683a7e10e25c6084aa2e1dcf312b1c61dc798c12f25983ecbb1232dc254e318e1c65a85da0e61cbc9051aa3cc1dcdb0b31523585b8e615216e59a660bb284638e9292584549332e63cd170870c9224cb03094216e6387996632c3688524c2dc2a4c910e54c32c9317f1ac2dcdb05e19214cb30b34ac3b8651e60ae2a42e96a17a6a9370f341c9704397638c3984392a1822d86087318c1dd0d0ca1766a8448e32d43583a92e1526d87491a12e2349309331ca74bc4f)))
(br 125
(k 8 26 0x11228414e448509462b4628590bb11a3b8794bc5840e2448794bcb505d89e4a84bc5a8a30aa5e8590f25b80bc5d99225e7490a0b719628d2f5fc32c7f0bb1ce55c9393727628c9195f14e2d48b06497639c4a89312e2c43a8b71162ac5a9661922d49f14e2845894d324ac95327648c8b8ab0c624c4a97f11627c3f8ad12e17a5b9c60e6142428bb2060951fd1b1355b4658a318a638648ad10625c5a87498a2fa31d1b14e2c446c638bd24e4149d96e29225a97a521ce4f8979665487496134c2f44588518a34c519571422a42dc7f36c095314468a290a3125d9d22c4514b72525342dd0514d1d24dc9709492e9d897a0618e5a8a299616a25cbe8930b757c629230ee23416ab68c7b12414c195f25e4b4918c52a457ca7a6e8d85b8a934ccf)
(k 9 35 0x9e5ac2a427a0e40c2a4db0bb39c5991b1e60e953c6296e10334c7f0699522845991b2be4ec818e71ac2a45b9920ee6789bb0e166658839030cb33ca306b27c1921a4358952f4588ad1662ec279c60d5324418770ea5188b28a1944a84f0da2ac612be4fca48692c2564284e90d311a414329763142847913f2245686a8ad2065886493e1424285b89da4e2ac5983f9ce314af89f12734c114cb0ab4fc1ac369052ec1fcad0b72461748189329e1aaac90a6083991b16224c414b720626e798829a62366d9352a4a70698db1463548d8e31962dca7ad61963f8cf31c54c38c8189e09e658cf1ce4ec9592e19e19e15c33cad90712e548639ce53c31d550cf34c3cc9f12b2dc5d1292f428c8914e1122ccab0e71444a4b10ca20e4ac5e8851ce29c4b8ab1622ec0a8959262dcd506a97a5e4458ab0ca1dc368c116665833ca9314b50b302f32c1663f9e61963b8a79761e69e8798a713c6287994f49c738830cb36ca38b195b4fc2cc4198e1e66985d8b99662b6afaa62b6196a7a7614e4f8978524a798239ca120a24eaa8558c22344596d07109e5d86b18e0fe6989f0e71e64f4ba9453221e4c08c0a064ed3538d17))))
(br 162
(k 8 20 0x27c176589a226a6786114e1593ccb50ba1624585889d12a284b70e708b29c690cf1a22b47485d12e8185898a13e13e33d592be53cd31f60e7196ac97d18a34ca398f2764d4ad9032328b8738f315b4d41748f17d2b4b08799d20972152908b8e925639c9d1664dc2189f1543cc2188b9764a42ec9495f5742992b29e27cc10cb3142cccf3245cc32cb71562547389f1a627281812c6897d32ae69b72be9d8274d10541e4691032844a4459391745f473a2e688cb12e2ac5382e982144628592ba254348ad0b5284a79175242b45a8cf18a2742dc95096748274a70c6b98e918a5d94720625227c4b91f60c278b715545cad8948f614eaf9371614d42ec818a11c627ce717d4acc9354609762c44a86d10a12e6589596633c73858ad61843043294e1825584594215a354508c11964e94f0b345c14cfb13f0cb57c6798f34d05)
(br 182
(k 8 23 0x15432c659822a88395a0aa919920942ec598a715a4ec850c923c32c5d93b4f42a4450971d42eca30c92ac2ec6508c9965a8279a620e1924291f15a3049597527cc2847d3505532c9d8b105538c4786093f2d632c9d90a1d49586509f34c558aeb0a1929e88196a798979af50caf8aaac65449c99627c919532d64fc9593b13916a5d8651754f45f4ab17d61432c4f4e32762c67d8a9a469a9ce0e945c5bce731416a948b107f4d49597518a67848ca19762529d8c10ab34c5cca11292d6658798c119673895a9e27ea885e8b30ab2ec7d8d31515f463d230bd41c29cc123cc287398f33d05)
(br 172
(k 8 22 0x2a648c6794931e5fcaf94f13739cb78a1a5651c45d3b02d32c1d45e8854e44dd850b50b53cd7d06096a948648e72344a48f8739494ecbf871b0a53c40d4718a57c5b9aa1a623c25e65b3e07e5d82a8c92742d48b09d1d43255b19f0e32f48d09d25c57c5e8d32d66a8719f619f39d370c11ac3ccd594f1f62d44e879b0e5249185dade1f69b8a996f25d291610c93cc9492351d5504e9763143a8b716620e5884e9a234c5a861ccb1c6183674bb2be2dc699aa1920d6354aa93a27c690d533c146448648ee3cc7190716e508148b50493249c8e32f42ac5d96b12e32c4dd3b0d557c918a7b1223e32caa95b19d2d4bc857d3b2845516116e358739a260a6a2ec6315648cc397929e3ec2988d1462dc388790cb2cc2f4890a139c6791709f34c324d10bd1664ec2984296e34c8b86929e28445ccb13b274344e730505)
(k 9 29 0xe71f64a43ccd30fb2dc23cbd0d32066a85e88b33c718ae8e31d25246a93d4ac27c9b8e919257c8f8cf26a1d27d8e718f38c97a760b34d4798bb2721946985d2f22343cd2924626a7383697a176d28c113b29e22c508c923e1e669895996196739474144d45e8951844ec7389518217a3aa7a1a6305490bd0e33248510533c1173549d57c6a87123225c8f88d0aa4a92f13e1e4be9052f24a4414d30c92cc47d351433ec16641c2989f324719052143247d9ce1d210a458b10fe5e89a95f0fe27c7384520a1c45e92f1f64a4a908b95626a5d9050e334c2989ba762066a86b3042cccf654690850e33045a8b70713548186497a464d10e31ce48cc88cb1f65fcb991925669448c3cd475f49c95b15d28e8b85d47da6a584bc92b53c428b58fb2561566986593a3cc9b9074142ea4ec65a6a5e53f15d11f4d4c531a20a20a196b5947554919192564dc4d4baa7e306a98a197d39c34c9f16153c4dcb59a93124649593563c3cc5f45599227c4688f32263c6a8e92322c50327626a5ad1f15b2aa5848c8e90ab6857318f2e6644c4b321554d43ed4f16e324a389ca326d4748cea525cc51cc7afa2a64e53714726e9189b8c4a869d8b9ac2ae8be8948aac68919473121944a97d1055ac2690316a304749615e5bd09d975324be9550354bb29e2ac688796f4628fb17a48c698a316a22482a6a5e4415195445cc2ec648c5574a38d31aaa4afaa1a5238c5b96f1565ac306948e317a9b95f28e2869d8274d5634978314c7a92b093f1294d441ca496f27e51c9588525ed488b8e316e314a99352be41c979292aa58851d5d25e4fcaf96b16e47c524bd5d44a5910bb1475ac558fb2ea58495b3234c3251909a9e639ca49293a41629aaf22464bc7d97f2565ccaf9791235246a93f624214324819e6314518d316a5f46a92f5442a4958a11564ec738fb11928c628aaa5e1924e85e9a61429482ecc9355056547d)))))))))))
(br 102
(br 130
(br 156
(br 134
(k 9 38 0xb387d1365bc559632b2266b58db1e652c9794708a50c719612b613698853b3a24ec393f3022c2958c7a9e15623c4cc7b12636c4f8ee12649c34d3354c30a16e3e89f1b611495a66564c48a52a6b984d92b0b749c2a49f12b0e42c4892b2284a38539b6ae8c88bb97910a244a392f18a2943b95130a99a82302678a093b2a653c2dd7911e45860a6e2c650ca093b2ee4ac97894aa66243b8c52a2ab8cb827a7626c2ccaf12634c2dd432a26241ed5f2b2504a99372ae33c6d9813eca483e8cb27636c53c8b2a62665f8a51f6136538a89ae162248a392f5142c4659a149c4ecb731215611cbf8db1c60ee5385b96635c5f8a3a6e758524a133c3142445b8a52a4c746c162498710b64dc14e2dcb10e21d44287b114ac8a513e15226c69a5216ea785315f36c67a1e16b214314a19421443a947282244554a515254c3152f0a507724c3887f2c423ccf2b212622c6396e27c4acb98af262524ac96618928e558cf1b6304ac8a558d17)
(br 84
(k 9 30 0x2ac599d68d8ad13e304838db31a4bcb19310478fe34c5f8598ee50d330db4a4528568bf4ec1663e8bf1b623d0f16e11643c22d2b24c284a7870a662dcc70b5a463cc6092f16e24cbc87729eab80d47d15a2943b8cf24622caf07591e34c4f89b17e614449a115e33c3894f2e6304568b714a55c22c934640a63b88d05ba363e9962ca938508930ee3046392f12741c87a7e0ad26e8d93f2564a43f89f21e2345f88da4611a578b326249c27c958b318e70870a5e1c23b8c10db32c24cb729c49cbb92f26e59ca79530fa55c9f965276a0817450ca125e8d95715a2c6ae8a52ce53c524930e215a9f93b1b62461fcc12622369589596e2926594124e7d82b4e30c12ac598bf1a615a6785698e1734ec1c57729a3045594f46c262478c72dc34cc487191b53c4d871a622e6638b332c48c8d8a79569382bd3313f31c31d7317e1fc5284996e0fa4489158c0f2568b315617e2cc8d91e27c58858a8e15a27c58a46294a08c154d17)
(k 9 27 0x1b61b65394f1f649c8c88c99627c878baa6615eaa8b113128657c8c94f0db236aa87132258d1706db425844f991312464a888a2ea9f855470a2e53cad96126e053a0e2b48d9562c4315231261828c8a516e14270a5614f276458a6a2e0da558d76c43848391b22e246ac9c111b6248c88936d850910b11142363689122c5b89f252295410a11532327095728a5047d93125243d7913f20e1ec478cb1f4182c28c29961ae8d8c29d6232a993f3025042b4e1049ae64887595943c949452cc0ecc292f20e1c4e099d3025ccab85098a2948c8cb16e6387d9572fe33c949231ae5642583915f1f649849aa61641e69593e1269f8db091aca2469d91b1651452669da2e22e6588baae0772c4891e61561a45989f36cc12aca795b1ae32caf94324e4dc8390f2ae33c7984d96e2fc9487d14e1265888b157256708249732cc8d18e1563848b93313e1331dc678530e26290f1621825989d9e60c14dd3f0a1a363152b0b34a40fa7095f10e638108ab1661fc9488b21e3cc5899616693942ae85cc8d98930e24ca68718a74bcaf9664fc23c5698e14e8394708d92b54c9188d1662362e691a6653446d650b3624db1450b14cd5d08d94e65823457cc729d4f0bf0db29d790b114518f2c4a70a746c2b94f1142c4598db43c2142c44788d9c2598cb29e3e846d5d33c48c3e9e619e11a244758e12562bc5f8b39662251b16551c9f8d684b4dc18e3ad8148c3aca7a764c48b11b1d64bca294f2764c4a388927e4ac639f60af1452cca793b0999c2c794d18a31d1b0fe464698bf0479c26781149306626c9788d99e1ec4582296253451469b62232639852b4224314a109628a5d8bf16631ccb0871664f8488a2a3255899945122214558bf15a55d6345d49)))
(br 162
(br 104
(k 8 44 0x4f83988f2dd1f1c64696b11f4dc23d270c12fc1284788d04a4dca7136182498428ca16e26838c5391a1883d0da0243e8150c10846742d03212e50c839572764dc9389b14e594390cb0a41ec912ea584234710733cc27c27cb30f638c6394a2a22fc488bb1e63048956414e6087d0c2724d483912613e3c8b30e226cb890721e584528e318e43447d3724e288468971268d836c5dab22cc8b91b3843cd2f0f3122a486d95a13b26657ca992f2e24dc9f8891e42dd7d11b51c24d0d21e4ac8b991052294ba96207f1e4428970b2644b087d1b6144448925040fe568c717e25c5388513e2dc5283691211a2c87d0922c5290b70608b727c1c8a50e20a256a3e604b595728238c54d1b0f61b665870a921f415a3c8712c519)
(k 9 25 0x5ba36b986d94355c4a56512932c3b85085f99263860ab2116325370a727c98846ca74bc3053f0299b629c9f9530a7604b29572d653c384c743ca08ac95f0c7324a188f25e4c49f9f6064b9236ce09912ce5549f95f262504a991d55c6096526628665a2e142232136638488bb384850f20f64484299e2364bc678ab0c64cc6997523c14e8d9262fa2564cc9488911a8393e10a1e4674592324a46d95913a598c088f2a2464c909994f2328d8fb089142479591242448388b16633c4e8c92fc2ca8d91f1a61765dc4997525e384a72d64cc7da8623a53cf319d0924bc368770f22565988b1762fcb08f332c244b108f232a991d19646c4d86d29c5f8b10fe20e9f86da9e2cc50d3311931c3852f11f236798cf11f23241c9f07f1c28786d8ca9122c4348c90fe2ac2ed192be32c9d8244931b669a2e56a9213e2c4214e10b713e2ccc911a2369484294213e13e2acabab24a4b898224e4647711716e658609e616e182958e141c27e8c9775844cd790448a19822ad1f0c2604b88e111f324b093711f15915d2b2822565dd170c11962dc8da521928c9b6182324a1829cc141ca08609e611b304b10449b66590f15945c324bc8611161f4a0842a528c860ac23684f8a129a26e284e12c223e83965196638468e107224c648b11e611a8da92ae88d8799361fc3252f156292a8897a4e1766985296e1125888d9431122dc7115916249c309961331921940c8510620e4a486909250453962295790588c91b6bc8a13050d))
(br 198
(k 9 27 0x8d93113b5ac4654105ba829396312943cac84a4918b71412a52b12f236539660a9504214b0a526b42c94d2b2a789b94108b4649d95157447c2bcb5883aa63ccc5b5253c9397d2ea5c4b69432ba43c5d5312ae2828c9072a452a561426488faf24ed3311d15914d22c3c845a3216e5388cb922852b11d5e416eaca9e324aa951276c28648ad2365c4579653b2724c493b24e55ca18b72ba224ac8cb3ec4dc5642868c8da9990723e2c26c5230a7114aa8b8a824ec504654a72a6548a58aca66304b19614ac3248c84e85090a538c15744754d0a991d2566a5332865bcb19512b29882a699ab2274c596f2c646cb69652c2554ae951282c28ab91d12952c2b5370a953453d3130a1968c832ca95043248eaa2152489160c1724c495d25623aac8890a9504659f629a2664753126e41caa9510da46c2dd591295c48c92b164879b6316262ab8c90da21eb2898aaa2fa938718c92aa164b5b5a11e38c648c110a2448f9552562acb59ad5bca58458d23523c854912163535191312828e849d3154c505851852fa54c71995282ac8c597d2de54d5d18946d1708d89217148c8d82bcc12865b85ba9e0c12dcdb01c9b656846a4e0fe528b14a45e54d07110a8c8a0922252224b294d1c6294a0860a6eac89b8f2604505513441522b29baae23c6496305b8f32f634c5cd3b4a4d4a6643c43d613122668f829d2932c9389992b3565acb09532ca33c938b5a766248785ba3e14e6595d50c19658454d1d1294ac9b94f26653989122978478cb35256517143159152ab8cb1226a4b08aca964cc4495d2aa7d898aa205bb3a45c4595d286624a902a51d6748b8db55c625292c2214489592a211541094b12304b095b2e2604bc8792a2564d114146d0d)
(br 186
(br 140
(k 8 23 0x52c5649bae62869990712f15e8d92712f4fc27458a8215a54c4f91d0f6304838a6a5e3b84f933162ae80c5712e63488db0203156431d4d0c25443489b2821dc97863a361c6688459ae2be59caf19e45d571571a26c4978bbae21844898123ace838d591822c848d0713346c344c10d15bc2fd3711b31c544ad1514bcaba3e13e23653d571915cc63d950c95dcae8b1a3e2a6938236a08c923d6d12f41c608b8a3a604a906da3662c5ed2f2fa474ac86d91b34455d6f12b5842a42954129636c8e8ab2c21a4ae95931c47497aa26585b43e8c72821c67094f1ae33c95a5e549523d8bf2fa11e55847aa62744283e9922b4266a794e15a458b1a462da48d8946c29e97a2e2a64bca092313e574bb9175341167588d9c245d572b21a6266ce8709631b69191b29a33c6752f13347cc48d713350c45897a7e838ac83a95a68812cab32c2a434d6b29e1a6498a725615a658499a21221c849a2e41c2b4c92c549)
(k 9 30 0x3ec27e2e8c92b4324f32f22a6a08a98d223e5e51b0f3164429851121675e4d1127574b087981eca914f3845b4cf08916d2a4d99b6152e087092629ec48852868d9772620db45cad0f34fcbe8c9030a6645d23048a3648d4b52415e22e64854a662c4be9272f29895d10a22e449612dc2ac2ad31098a3e5297d2c25bcb195d0a552c2c6a49771d62dc4588746c4c5270a22de38c0f51b2c42a88501ea36448c59e61123a8d715a16447ca132c5e44fc9b9925c4c1141092ac8a09495448382f659d792a44593f3423528b9892ca29ab88648c110a2dc7194e302959273221372a4d897918e32c71a620e22943a8c1322244c48a16145cd5115519244864ac219646c5b8e10ea5444896110a2c541029142aca3a0c94cca928658ca38ab93313e58d1727e0924d8751161b6488a7a6e1e669848a621624ea922ca958710589969386489f3521d4b88914743cca4ab227e5644e96e2b24285f46d9474c4e492b23e144d09910d21f6d497122e608a197b2be34cb68b727e56495927182214890c158422e8daba18a26e44aa23450d))
(br 160
(k 7 27 0x2c5190a223410875276162228922586907221c588cf07e1dc9f89f2a5890329526a4930d49521885bac2564a8aba16124e5ecd496528e31c9992b2b224d5d384528a88a933a4cc639a22ba274544891661c41a4cb2146245d05792b46c8f9372da53c9891d2f2a685346d8932c623e38aba23e68838a4e1525b84f8714348e97928e174b08852b2224f31593124892f)
(br 192
(k 9 34 0x5742922cc7193b5743a8511262c4468558ba4c5890852dc38887a9a17136ca497d27e31c2a4b892b27e26cad21e184659292d611a8d84fa0e65432d5d4cc2624fd4f10ab288d8850b69485690e68c5ad871925e4598c73623ac6596f296b699502ea9eb2850aba2443894d22c15355ca590f5245b8330c4a3643c4d88d14a2c45bad64c49b8b2a7e1572362dd294cc1672a626d492662c44f94b2ee4dc9f8b74a59d0b7654ae94e0db5249f9715545345c4588ab09a6588f1422144893f19254d1705090aac9612a261414e23614e7087f1a6569635245b8c2ab255498856aa216eb8836ca732c5653306515f4a48509219646ca89071c411648ac209589f0c224446a6654832a922bec38548222f22c85699215a24845ab21b665961312a685b8cb0bf624a98e330a2141a69593f262a495945c2ae949792b238ca885bcaf93b22c7193723654c3acb314962462d65149544b08bf5acf3474614b09950ad5f4959290a5564525710a997731224c3d93a1c411b324850ee1ec3889328e6389b14e2cc678db0f2ae8ac9512dc3851d00d283a664dca79d90eb5dca591f362474c295d19ea48324569235246787e4ac528479262dc9f8af2a423a2ad4932c8ba3206396e98937057a3623ca994b15a292b8a9a23aa89592c24fcae9f61b623623a0d2558c90ea2959d38a6d4ca9852ca57c699550cb4c45d1622dc4c49d15513b262c48e20e24883c95f214245612a28681c559152384248513124ecae88d162594799612aa534d1)
(k 9 31 0x1b614ea4a3a53c93afa0895251911959c2c26daaa564524734b69b6b885f519262308ac8c4a92868709891f44748ca7e2922fa5849b98f2ae234609593121f4db276ca88e90d2b2b28a4855d331e66d88ca7e564c488b2c21b6c39272ca2b28693e53455ca494d61429cc116e53c3d8b319646c349613621e463a323146c4e1142594468b12aa2ae1261825393e1e6b584fac233c29cb710759427d8923e13ea48248b232c196b09662668d867a9e184304a994f2ca5845d9b617e29cc74a427c1e5290ea46424e2dd290d88928c99211b274e106a234628b11f4434b889494e684d49911b60b3524a98b727e1dc93861126324b894311ac49520aba326485da921b43f8c71665944a4a12b23846288d1622a48b0e32362dc57ceb10748cb197718232d4d0c11622a446c6592722c468a12ca4ecaa8e208546464aa2ae829a4fab2284b29a12924ec9391b063a4632c93b125551708ea1a2f2979430921a41b4892b22368f92729a4fc6392b15245cfb02345996e29c3e8b1392948850b2162a48610f224e8695111936c878329521c42e844ac21b6a68659492b424ce115723e384189891125288c92231cd1)))))))
(br 112
(br 116
(br 139
(k 7 23 0x2844898515a1f42a85d08a2342e2598ad11f2dc6d56d322302ac9a5294d686d18a2142cc951752aa54d3113d52411eaa8aa98e9c89e8c719e44c44cb731ab286385992a1365f8f318a51c31d1316e8e86282a92a524328852da564c088d0791149d09513a16e599a64a42565984e8c52dc5686790a24e4ccd30ad2fc31ca08fe16e2b52914109f1fcb507919222450933152b88568b756c26263a0611a2d41fd294f55d)
(br 129
(k 7 22 0x324c732545504a69332622349e8a094a5f49383254114547c9592f29a27c3f9333cc2eca714334cac85697521cac89eb020b4504932d46485494a27a9885aa3e234a687d92a315230a9ad68984389698e29c988770bb4f448d2711a10e6989192653ca289f55457c918919a649ca89451f64bd470bb22631d5d089a5a4c4a98f3266514938afa364bc53a7626625a5a95e15646d07)
(k 9 29 0x8e88ea7e4cca09951f64b45d9270a92d42a88523616aae85a8b725a8989b94d48c2a4a506931413e2d4538bf4fc9baaa26e47d450568298679424a9852ea2dc49a3a5444753127213a9684aa2611a5244e88d92244cc511b2943cc9789f14a564a09552d412a8daba2bcb305f4b548c2d4f315e53c8e95d28229c9d9652aa1953d0538a928e26c9e92f26634d3f0a9254578b541c2d4534aa9524bc8d94543c282ae822d1b2fa534839592724c4c89b129e5048fa8a5543e9654a447c5a89689357447d4f06151457896a1e18a9c8504b73ec504cf28e23e9785aa5222691894a0e0cf5151b0498a296e284a48c526249c579a52c22ecfb25a8e82dd451562d49b95d22641c5791b21e4a496a66107514bf09312f254998c52b248c4e830a2627c5b8a52cc2ccb291d0b75153d15328229e2cc5f9565ecabad618a5b9534741d6a993e29e2b8a514d4e453c5ba4e282ac88ea461568981844687f13e245851522549d11d25a988a09f60b2aa68e8a90fe244ac8a52466782ad412a6274918fb19e2bd3b11b2d428a3ed1d4f41cc5591f2262745291b2a25649c94b246838474b2a9294833d2916b5049d94d2b212d5d22d2b15d23e2a4a98558af049aca5aa52282d68a094930a2d52d0eb27c2bd7d0f614f2ac5d93733c54cb31470b50ca5c45492689846d4517424d551414f4ac88996515e314548910f65dcaf9475344cc4ad530c92cca192927e27d2f08f92b27a6144485b252515410ca1146295f28e2d43c9711332a45792f2dc54c8fa0e11f156358bb2260d6a09890b71549882bcab46c5d4cf05553c4f92f04fd4922d2d0af292a3a3a25e51ca688919227427cbf12a2bc548b719e878122758c512a324ac9564bca704a8c4b028e8a72aa564b682923d8790d25d4a1ad64bc9593f29a114a09334b454cc528e12a3e8aa88712a184b512b2a6988a099e25a948999414e45253d48cc7)))
(br 121
(br 139
(k 8 27 0xc088e85faba9483913e0d249868b3a2945b8429922529887912210a448a915d312ac86c468971282715551746c45489d122294448c930a5682fa8eb925046c52912960468830b225c46755951457494b521914a4d08790a5324c29713122a42151d122252c097d352565a51491926045a8af31a224aa95916e1e4615b14f4314124b5162244568e49521929886493a1524495314a5942a51d0ba3926048e94116ea29595d4469852be284529232365d9532e644c959ad0bb5741dce307a1fc4acd312a09b344bf0bb12c5484296e29228469a4e2bc344548b111a54c4789518a2448d9660f60f2578ab94a0f6509734f539)
(k 9 25 0x9d2062b49b8c910625c5f8ab16e0da0999b6558bb15ea48b313a1e4948a50b23088f8d310626c7192917e49c5b95927c14a9695244c47c021524613626a5411451e451445179192524ad2c26041853d0756242fd3917944c9530a17e1b65243c97916e2a46131a4e49f9132b227d5d1032728383142c8b71228d8950f2554ac9131121669c86da6624e4f8a48c92722244b86d16e2cd1f1491222744495509344d2d0a08952dc648b32a44b4369812665752913912a838fa0b115e314a38b7504718a114a2b48f9b6156698830ab3acae894a7e0ee8e9471594ac23cb712b38d4f14125c4a49b1550ab2545b8590f22844887b15a2744789f9c65645296614138c9f91f2be9189394928a5c4aea862564743c88909651c7189b15e48c53cb741c4ac4b91f29e2dc28259a7e8985c5130db47cac8a520e4f87594132a6945696525614a9498124646c1fd5d23a4b44895220624e4a48192b1528e85f09e95e2cd1b1230b141c8f05f11e9c84752b27ca18cf9571895ec3f8eb07f5542ad1d11d2aa9486d47c0fe598eb11e48d135ac8b1370918935251f2c61565d4aaa3a0a94b4c887241c4dd133626944758d0b338c2cc4391d16e22c4a9b134a6351b11b054a36a09135745d55111d5143c82822e8ad2a45147916e294979472da594ae8855e42b45485792d27eb085693f0c23685590a23a1e92f079515290308921e53d141564b504a85f94a5dc2d4b112e51c11e5f94711640c931c614a978598851534bc568a936c13c4796e8d82dd2741c41d43097a062dc8712d4ac2b64797127a4a44b54517940c979651a621c959432aaa7821d2325225c5f8930ee9f87f15527c27c4e4b71765145a8b317e6c4124529395d423485179164524891496542729bab211a16254c59a9a5e4aa8b50da524aca522825344289494a08e5f8bb174274a0b1228a56a3e2f20b63e8951261dc5f86b08d94a5983e91212d54d1f44cd1))
(br 91
(br 104
(k 7 26 0x8ba8a6b4328292565042e8ac9232f21748faa61b6838a08922b44ac91a9a44c54da907958448d5d31228222e4fd4526649c9795d464232a9a5a312448a984d15324ca908f0b69e82de6db2a5fc8389324e3ecaf1192821269c89caf243c4e54514147c2a53b15d6244e5170a52251b09f25a25a5a8a91125645785b166638215650ad13e1d42e98915e5843f88b2d44b84e4590ea4649191327a528930ae8ea5881c8fa0c2448529522cd29)
(br 84
(k 7 20 0x12645d651172bc1992a2bc968491d612a4b491aae36d9f1794ec31d8520e43c18eb2a3e1741164993b052b0258c46d532728f8aba5a43c12a47d754cd4d09323e12a5685d1d643c93834a2e1258d04986125e4a87da3e0d46253d2621243992906d9f65792d0ba0cd550948ca534228c72824cc3c889042174129554744b44e4a50f24cc598871126348e89d2aa1f41a89a15a46c8f895a5a5a802124d3927a4a92d2f24a412843c951155d)
(k 9 31 0x56427c3d9272465dcaa91b27a528af2ca0a74e4b10451fc4e4531e4308ad13a23e4b44ad4d464d49891455e41e43aa3a5042144e992312232d891224c28a22c8f84da2e49c6991335a22e9e806aea1f422cab2aa0ae59845d7331c1f5230594fc554a2a829c8d69513244ac8b91f0422464ec8f8d2724d497713e5ac5a9516044ec45c7913b5e420a3a1395f49391f05a064a89312c22746d93d13f4758909e98e4484293118450424d4516a6b42d53d0af6044f4a2a3a8c827c8ba726545696132219231d792ea5945e5552a22bc5a9a9312504308a89123129e89c9572365345a93d465852545d4a29452ac45ca714a47cd689b2d62bc2569db0a0f29f8730aa0a43a8d68fa1262bc8faea10a56a7228a24847d452c46155112321e504639194b4256a692d3245449c93f22e5f4a0a620c716624ed69850ae6541a8fb13a4a92d554161215192825e45a80d0af0d4a885d0e62b43a8491628e8a29172ae584498af156544be8b52821d4ba9652aa31d59252188c494122e4e45584649511663c989510694e4bc9593121ec22e4e93e22eb292622e11b45c692b4514db0514ad2141a8c70f21f43aa522ca464ac98a1651e48c96a10a10a624a892a4489182b44490a948a2a9a2ca6db020aa58836c1d26649ca691b2562aa649194b448c4e9172a2624c08350c21241d4b115a15a649792b222694945139314b308b2323eca893d16627c8b9310fa3149c94512a2c4ac86909515646c8387d18a53458989192b29791140f25a91729a2244a8b316422e54ca2aae13e4ac9991726250d0f12b3ec939070692ac1126d94f17e8da76ae846d3d0ad10a64864a5a544594451415145451d07213e3c8b10891647253121e0db2545a8a513a31c57842b1a43c5694728257579085564314d283aaea2bc57445a9a29a8e8a6a5e23a5352d46571)))
(br 86
(k 9 36 0x15347c9688fa522523447d85d44c43ca70d1654938758bf2521d4ab90f19e3eccaa362262768da8e4cc1294b4558952068d89131a5449896a2722449992d32a224a50a96941b5192ea5246886114e2d4718bf11610a498cf24e9497d1422521c8689191b436d0f2a22444a84286d122284678fb0d14ac459272329c82296606d4a45d1292945cc9da8e2524488d94d1665447d89532447c8db0a40cb8a8a0b515d1844b4d114e22529272534528950d2166c49034f42923095313e28ad889115d2a4a38a293d1421af36c4f8e312644ca3aca0d2635ad0396146c4911a22ba5883295235294a722724a45d1851a26a4a51122524c4c9129149514cd9a51f657c8fb2a3525159109ea926a57113d24e4c58902bd395f4c488910a2d48191f2ae294489c534a654308d135a28ac89712da4a51945c2c622c9d88914294875192294a395d0ee46c999270a74ac898459d66144a93d17e2a45a85093640c5788f9a633d0717529a25a528fb22e244368758a54f46886507b13d604951851245483d8a91a21d539099899b2a9e848b1255c83840d3d29c4fd6d15d4e42554d0754b46907b4c49483448caa628448854c932a4b50a50da344c2962918a488baca2846256b32a174a38611331b4528c916a28a9488909529a2d45d8a525627c8f86d464a884e4fb6b46245d54d0c2694919513442323253d28a27c688b52f20c498ae214d5d42be9eaca2242e8b52a45c4d49750a70c4a789f29a684184d116d244b0939139594252a4b1254421cc91f622448ca94b52f08f96712622c9892a5c4c48a6af2524538752ca614224145791222ec978750ca124b89f612a5a86793714e124a492d16a548a2a521161453ec5f8b3324b58b512e19e5489104f3ac4ad330531166da3608b604bc9892fa754a79233620d42a87527a5d4228c929a2924a98516a16a5485494212aa8a0e3925c4d89913124649892945d1d)
(br 131
(k 8 28 0xc720616a6799525e55ca88db12e51c2d51b2f219231c81aba25ea78638fa27c8791323e23e2c281a3225eb283e9195344653f13b13e53418d2f3445349d8ba2ba49d4518118e2a45f8c90c72bc3247d16a94831c531364cca38cf1472ca4bc2852908b474464b50eb2469995644c574559c634c4749197e19e252508952563186d8ea1b627c9991a23a29e5590e2322ea8e95e2a6474c68e491929a2349995d2b2a2a06252534439a214e2bca689b20633c5591925e48c6d94a1554ccc92141c62ac998a121e2ba698a497e18e2aa4608f38c75a7623a4f8919a213d29c3f96529a1f48c9452d62944f86b12e53c8791b1166d89d9390fa678878bf0d32d4648a90612ac588a115e94867ca718a14e314551032d4559331036d450c971364ec578cf4bc7b)
(br 141
(br 61
(k 9 27 0x26c9d15631c718919362fd7517525c4588d04e98a26c4b88b3122a54d09b5944a9790d12944ec930fb1e4124b2a525441f43a8a508a22cc909b12d2a438d170d222e9d88ca06544688ba09d31c2c8948f236c5d88b14545c348c912a1b6508ab2a242848cc71d643ca2855a762929792915d28a58d174e42cca199709b34422c8727a3ac678db0c743c4b8679f62ba1f6439c644c1ac6489b12a54c559411264c4628b32fc2108512f2522a62fca927a45c1b94a10aa48a10b114c7d95d0fa1d429a5492a44852844cbf24c8189790e17c2d4850bf5bc2fd4f0b543c214c50b51dc9d8971421172ccaf2a62c418a599412ba2547d87d91329e25c2590f27649863945324cf09798e758b387d1d64cc6890f29e25c418c715e14a3b8e336c3b14129e4cc234af162282528a692d4642cccf0894bc3e8599f60f25a85a9755e4294d12764a42cd3911d1392bc33c6916225c3698a1294749ca2e0f23147593b21e12c648cf17e1d44e88911a4e4588bb10aae8aa0b5122498d13021144388d08e9264a8b125e1246282e8ee594428a50d13125e4b29a519e2753b0cf284344af09315e3454d04aa92648679560775247d864966464578b096a26c71a063ac2144b92921e294b2859a2e1426793d097344534af26615e9791d36d8d)
(k 9 36 0x3492a03931c6792f0b22fc758aa4a87514a4b51911a1b4878b5162284534911756040ea2d430965524492a22f23c8a4a7612621c248552a2b08969190d22e8678bb17e51c8f8a12822bc9d90f1a21a26d9654e4294c09a532a1b4c89713626a4b69891225945a83a8928b85a8ae8aa9484a99229a4f48908b0932ec6292f1d638c6883597e4ec314db19208b33c114bb0c65888f966a28ab05d8ab36c24cb30d24bc54c7d0b33ecb8822cb313a26c7d8b10b23445f9891124a55d092272624529291894ed170d11221664aa7a0ba5a89d9421a25782551715d2ac508fb15e2d56514913d46498a06c684cd3925640c8c945046855891a3233c7588d2563254d184249511454e45c4a55042bd4707d15e0fa6388ca66978a085254540cfb153049504d10959565f84484494a8b853cdb30a508a28d11566b5290bf1a52a2579410953248b89118115e5089707926c2bc891516242ad752528e8514790755249496a18e23a5054508b3ac8784912204898e55a661e4615391473ec2ac7d0a12d436d19252126464d14b46042ac492f2136949510c74e43c85591a25c2d42d523284688958559426d88905092b2acc906387d2ec2f87712a344448559424e8755748503486d06a24c988490ba4e45f8b15d4ae90f16a604112a18fb1b64e49b8e317e2bd2309311236c63a5a4a443c5a8bf4ec0346515645ca9))
(k 8 26 0x11928217552539149554bd93f0af344da9c658c9b9432f65c44a8c732a314d291916a879510e31893ac3450f17714e918539f631654c918890e62ed1f2821b63ed4f16b6d454d3b4b438c8c9412ea544a7a8e23e4b836d5316618c3996113660cda8eb2c64fc4f8c71c65c4bd871a8ea28719231364fd311231452866d9531552ca2eca69752e2968cf1c6584da94740c0a555c4652d5d4b0939252544b294515255436cfb26225c9da7a14f4652707d98d2b21b4628914e4638c91890c95049c8b1a6256d751316946251913943ca586d92e4a4565450548db192989a90d12b2324d2b124659d09c97636c4b91921517)))))))
(br 121
(br 100
(k 9 23 0x10323e558af15153c275411f42ac610e32663188fa7e17e36d2b0894b423d4327a4a41760ea57a864cd0d0a18fa4a8b093307d16547d2b2dc2546792315e5549983b9769388d94a2365044b4558b72da49d330b715eab8989d60dc25503252548c49332ca2949b94f2524f50706092a2a47595144c08a25631250436a3616c3f8caa464a8fa1522b48f1c644c28242a5225a0c2a0929154514114954341f4504951d49e98514a59828a81a4e09553c3091a0f2868a1b0225223c4b50d2dc2bec08ad24e48c599031fc40c5150d24e2cd790af156284818b35444ac6d9d617b0b323485059a3e9383a8fe236ba858871063214b0a8a0ee23c3c9813124f49528616646c479572dc254a289d0791fc588751c61dd0d5742bc8694a28a10aa08a896635c47ceb44c2544344e8e31564a42e8fe5485451f25a5c4c297512d36c36d5715746c4ad1315514a8683f86d25444c9390d0fea284a93f3ac4a4229522364ad3d5ac8b07d0b31c60ee38d8d0b32dc2da7194129e2c4508fe1665f93313d17e57aaa11a504564a0abac28124953024a445045a822aa4a87734a614c0a1a141252428af1842cc54cb72be15d2dc3fa8216e869272062aea4aea0c62fc50cca94d2fa47ca095f206598ba95f2dc5b4ab10349d450b317e11481952185604215452fa2b4a689895229a5c5b114d1845149790d4a49397529517)
(br 88
(br 104
(k 7 18 0x11214a14a2e8b52a4368550ea1c916aa489d124534ba86a2828685352d14d504711290ea568ae847c4e8929492f03aa82ba8ad6240655e45fcb72aa2d454a5a34c7912d29ac0811479564a528a51c9b94921a5743b85496622e4d91b0cb1543ad2d0a554c698bb11f0d32ba36c7725a4349f08f23612c8f8a936a4b4c29751c62528695524d39)
(br 139
(k 8 23 0x32c5994b07c24c770b50d446927021474919812a42255528a534999452e22a4958ae88f30e514a58ca18aa091d12e6d86287722c2ad4708e86a5a8aaad623aa985aa4e15e46d2352438c8694a098a8a60989165534528b70e22b44510d2e64c45155d17f57c296868d265421a34aea2244c5271496249184895d5044c54d5645344689b1422cc8e96535a1b4b88ad09193e328a521a11e294a9173296c08ae9491d45aa5229211447cab9652666b45158b1c6564a9aba2ca194a914f46c1c6ae8aa292c482ac450ee5b4ba91b16627c4cca2b0a554d681d15254c26ce353454caaa5228a5284c4771a66245b9852520751dd5d43539)
(k 9 35 0x1c329a5649b854a4e57c47c6d9454c4a58a69532aa9692f2fa5c42b2a28afaa638c86a3a0ca4b88ea4628a568a492b10648c7193712e5c41dca946c535070cb06909b1e4db1122a457a062aa46c958a90ca948ae8399d61823f85b1222721c81471dc392a69c9a50db3041485050d1a49488d24e08ae088fa9241c36d1b51429aa2a061264e44f87b206368a09121962baa690d0ee0e43d9471b6174819522723898911b0a947c608af26616c4e8912b21b483889165435750b283c886952694ca929362bc933112524654b4aa848c46d3324ea48312821528f88f93e514504690da56409146d4d16e504ac93f2465153920e2568998a12221a4493909140c751312523049c91313a2a8fa093a52534a09392461d43d8392aa5d471aba236868a92cc52939574ab89f10d2a43ad1b07a0f2369130792dc4d88d20e0711e54507124c3142985125a6a47582509a108388a91746c51d08f1545e595079152148a68a2a7224c7190721aa489c94d0d457529027d2b20e38d3908f1e47510d055292ae88d95241d5510d052c484348f88f2f638cab90723a3485d06a515750752b4528568ac9291395248e9711a41a92714940c468529570ae4e47191b1d62369587f1394347911b22649c8e9652822ba948292e20d4389753122b419069069554568da14a55c558531b621c4e89b0fa24c468712a54f0a90a4a72629221592949c83aa9229e8699528a448549712da26e9485b0aa1b4a495d05d1521fc9caaa40c4a52b03a8d2b285555f28640c3f92711e1b47915534c294449220f2252529554346146155d3424fcd48aeab221ab894911247483a8a0ab14c2e94f0911dc4f8af1962dc14c8f10d13946c9b07141cc55ac8b0cb0714b48f8a3a1a282bc8b71262942e891302024a5a549a9122b28918f20e2ac8a09552561b438d592926451d1592ea5254509193e9489691d10d152724959232aa504713125644492922cb5)))
(br 142
(k 9 29 0x254bd88d1223145ec468c21e4c515a24c5f88924e25c1563491b0e6174b70b7694126748aa0931b62a4531944348518d1445e45b8650520dc6089110a144434e95d42a49f0988652c25494a9982dce90e91844f8db14aa28a28998c214a54a5254424c174ab16e36d59024aeac48448611d45aca926e3f8ad07f5d49695110a2564489511f3ac4f81fcab9522ecafaa62562d88da0651415ac49220f2224314aa9455c5590451b415c244ab16e32cb30a5144155174a92341949b89b93115e52cab03527c6048d14f4a44ad2d14f46c53d533a42ac1a44294a28453d8915231a9489f0a28680d2629525142467492a234ac85125254444a821224a47522c0c51fc5cc9f15e544499890e910aa085149588524647d6b31ae78c0a3628241c630e31ec9882e8db53c2a45985e25c658ad0ea45a92126236528b713e56442850a1a5141948931213649ce30a52ac2ad4112d2920d4428713122245245921a488508921810ca2e945112948a48ea149174a89a521a624449451b414a448a2254b50aca7e1b334d452be28a978a29494f4224309816a452c869d20595642286111a2d533074abea98af862a928d89f8d49714cc97952050956aca4e133236b88490ca4341c89127e744aca622eaa08225590c15d4510952364bca093d24e5f45ab120a549ce309390a11b5cca54a42ac7485b1225649e8852665141c84907111a608892521444a47494a2521a4458650892342dca90c536c2889893d28a534a51490d2488489495645149488a1b84482292ac48ce8892d58d0a490d2bec084518a2b4d88c11d517)
(br 160
(k 8 35 0x1172aa4fc6d9c90c24cc3688511214b2aeb289517e54903574368510a91963085485b8b31762755d0e3094690e946cce824b121d2bc8aea521521d24ab0a1740c4352da4f4184850950a92dc718bb26e2749489f5542a81f47492927a32cb68bf1248923421551032952688750a924424e94a8a0fa4fc3a8469a22522a45789b9d25e4b184559427c54b0a33c3a4711292245bc2a49998929e2252926e38c5551b53455d5305d8ca1b45d03903446527c89166174748ab5142cc688af112428549229c854a5a5d427274945069574c50a9434ac8b5)
(br 148
(k 9 31 0xd110a2dc8f8cb13a24cd11d21823c86d08316645845942142a783a89213e1968ba66126574688fa136284678ab0923091a36c304ad07514945c8903a55d1424e55515a0c105ba2e22493554568db29e428429391f436d331a40f23044590a36c451520fe2dc2dc3493e16c4b89b19e5644994f0a936c5786d1160d20e4850c20679522155d1e4b08469d21746509591a2744e4a915a58ca58ae8b716654ceb15555c2aa5b8b3286d29a108936c45caf09fa2ebd94909caca838a4b2a2da8d854a66a682281c9a21a44188f09f1642984d8c20693049d0b31e49f94f26609f2345b8651f432c8b0692246788b9b60d25581749f41c16e36cacae68f8599d216656a8a0c68aa1422eaaa1f41a86119e2ac228d11362a445cb289b19e184458d114242a1a15d3a43c8a11661545693313a225810aba9a4fc9c82913912327254c8faae272a58a68b24591b1554cc5089b8aa9652a68b8a9a964fc99a1a196758c0a7a28645d450448a111b654a2b025c44293d2aa28a2c8ad1842344e4b7136224548eb12e4cc24c7f16d28a54c3097e28aca84694d13e4bc8693f6946357b15a688142a9a7220ec0b1228a5542bcb349ca502aa1a594184b893f27243454855a5e0b22a4450eb2663481b8f213649c5b8b62665094a21a344510fa10aa48b2aba1d52d0c0879284164d10868f2b086d05d2a4214cf079144a4830a8a1240bf54ca50ae524678a9224558ad07f574b5)
(k 9 27 0x8baaa8d9531661d49b94f0a91564a8fa244c2a7222e6284505b8ab4e48b08b94f4e49f9792fa2745492b26e7488da061842a447ce94c4a88574ab9d23ac429552a21848d8819525e5711572723ac7489110a544cab120ab47d07074a562da2aec49372a23153927a2724482c9221851300e5892662453912e5244e8591526889e89593d4e44e52f2ca55457d3d24e6f4b8ab25ecd299545c2e21a44532a6c54d14d30ac484f5715d45345c4869d24a86c48b22415545d392e26545093d29a139534aa92ac6886aa217e16e9e84885913a59842b5223e65841a1a2b4d112714d4fc9890d5e422eac97912a5c4869511421a43c9310cb3a5331392464ac3d9272065c436a68412c451714c444a9a8b9611a2434a9047d4d22e5488927a3094a0692a454c912ee1ec68489069114308390a1122c492f2e224699a5a1d25943c8e32a25848991b25a2e2bc96a15325445d5d0fa56417e22eac94a6885649d9a226e459a12262ca8b947362184a791b26686844b2a21ab085950d2ba2d5791394f42ca9c91f0d25e5270a788d22c609331122b4298610fa2d4368ba17326e86ae214a98845a5a52545))))))
(br 109
(br 142
(k 9 28 0x1568c8d6a5e31c5654d12a32431ca912b182a98659c634c5c53715355c34d290c946c5ba9a624628529960744289998946c1a52f0720b42ac5b8ba25a948568a22845046d0711646248d0ea324610611928694906995915a2a264831a324a43aa662dcb288a41c20e5d8b115627c32caf15718e40cad1515ec244659262327187f0eb26c1128da8220e2b46595217b54c8387b28e18c4d91b2dc2ec2dcb11526992322c0f68385596e16e8d84a4a94b4a884aa8a1142b4a518a01092a3146914a2bc56ac210e4885b86a0ca46c5592f1162bc4d87f11a1e45284521a5c4948b7214234629421662ac8d8ad1625448693b0b1234628629424a45b8450c52a4cb1190fe2ac97992538465451922a4a48609451452b52f0f655c34d0d099a5e948358b731c4cd8114f34e2f6c58b2a521dc46894b1a136868c098a18a4cc4d919514cb0cf20624c998892ea2bc9485bb128d84bd1938d1702a4c72664ec3993755cbc8ad25a2f62765ba5e2b2a68aca8a0eaa88aa9455242dc535493124683c8a928a5045298125a292ac98a2a221a524c50ab2a44499629a564d30c10c1254a28c7324fb)
(br 148
(k 9 31 0x896c4648a10321fc694868f21890b75743c8ae8a98ea9c94d13934c1d44d2c46348b8970b111f2dd5d27a34c689820ea2242e8d311629c6890a2669b821e2a9392c49b0b08c15749e92f286d28d886589196e59c9d9531161e48da725c4839a52941a25b89b1964f4a78854b454c9e858abe1743e8350f626c1fca528446c21aa1982574c9554634cf0c9184568648a11144e4688ca27a4e581047cb712d312504269550341e5390d227623e478ba1a248d0712d1a222c2e9961b14e53d294108491923045695d2a423647a5e6591f18e29c4395545cce8212a4b8854b120cab0850d3929a248548a615256897a920ca308ae8cf0c23e84b4a5272688c4a1a272368344490d24bc344cb2361f43093d0b23a88f94941c18cc90611921f48b91b1a61e49c90a14a14a4594207d214568a996226c648a13056517106134519167022a326095319e1243d93113a324ab8a125e03d6746789f166a18891190c957c85165196a68524c90e4182a1ae21629c8648b21391fca18da13e688688392b44643f8cf236528a68850921f49c85d13a30422c690cf9620e45684d1412155d0b14646796e107182574b11422a69c86090a5c42e93d34c29a8c8ad22e4f4b88c10c2112428a126d45)
(br 100
(k 8 23 0xc12be98a7a9d96517d6244cc4928e2628b95f09d8ab1c52d13b3ac4c4c746c46d2b0ad5b42a2608ad30a8f8538c741c41d0f0998a746c2b5170ad5342ccc120e548ba849885123254beaba4b51915729a4b43053115aa285d8af2ca2ac5886d1332a4528578f610aaf84aa321527594550438c6087b256868999170fa1569890d28a2943088b14e5047f0aaaa22149e8428c124655453961206b68aa8ea2a2528aa8aa2364c57507f23ea184b95a41c968a486131a114368a892a124608853aa7148fa3212a23e46c5d51921e4790714d2b46095222e2864b4714352f)
(br 88
(k 9 29 0x8d47c86953086a3e32cb896e524515432fa38c9b8a698240c1d647865952304294af0974cc5b5450cb57c23c4b98a2b44e4ab81f2dc25a3ea1e15635c9b99e8d84e4fb4ac47c47d0d26638c81937262ac91b52468933149694369a914e5149886087f4344c57d12d6245b8a291221a4cd390d114e4cc96aa621abd8b294d3ec9f846d2d5c45152b1790895049c97b31240c4d9431f62a58d03c939434d29715644e4868a92b2294b88ad1c65ac6894543d2f09da3e2ca8da0e29a29a528c5464594a694111e26c11e2bc3f89f27634caf9972a6a4a0634444846d3929427cad14d614262a692d62411e2a8630ea314c289b55446cb70a091e55447d372a638d5918533c57468a1e29a23e6290346483a460cb38c554468cf46cd298130a112ae838d4d40c3f8a098d2bab88aa8690e24e8b297b2ac5d452a1a08f2869c95a11e504aa92f2866045fcd138261451d0d27e18a50c4d8ad28e25c3fb424c4b8a8a0a93144c4c890d1a650cbdaca6145257114d5544498211e13b58ca6a72274b717528a2943a8a4aca47cc893f2566045b87115a292a6b2a2821c652ca18cf20648d4d464124389310b70ee614718ab1a64bd3914925ea6848a320ca04538c790925543489d2e2224c108f33d590d88b790d1569c8ea5c446d411822445491962517)
(k 9 30 0x2ec5789c9522442e85c4c10a94f44cd390a222c225410951c44d89d0c12ac2e8578f60a9654b31391394bd450d11525ba9a1521a850446c5b88b0f64a8eb03eb1260a9a1441e4d118940c5088a057304988a10f21a45500fea08610b26845389b5944885d0a21c4349a51123298932c594c48ea15f5355914109d2dc2bc5b8a123c224544af142604988a71665e4458790b22a84e4719b134ac49a13045353d1231395055905532c565710a0a726256528aaa863cc1139554b293d0892dc254a90a91846247d0e22450f059141514d29952ca1b4b88a0a926a41e52f3122842486921427260869236164c50d128a4bc3ea0e0488cb11231ca291610a514d121a8d89d939139434229312f659d4112329c9f9371f60694e4ca98914143496a3e2468192b0fb0fb4e50f0b711f34491ab215916e6153908d2243c84f4692a4564570b74c45950d065a7246c32c9106a1744e4710d15d4228aa9524f430a822eeb8a2e48cb88692f61966296130a654ba95254c4f848a5a54425a9192a152c485b8f228423c8b89f34a3ac892b21a2a289ca1a214bcb5227a272918d70d15144b9a929e4c4565712a2236c4845c8912224654a82246819371414b446d0d2f23d82dea794512224d4113740cb09533025444f844ab24b51912325a29e4b43d9450d28d91941c46c45c8792b2c64dc4b94d2d653c0c2a689f28e25c349612aa4b4c4aea22e55d4111f21e9197912d22e8d9522142725488d9513426249ca7a214d2a3218a2dd0d13928421a8b8b75644b46591f20645c878478af2a28d84787f4e44b89b13e2b246ca98652dc56444a1a0b2a29a216e434989610c25449687924646cb891912a5388ca0e97850891ae245c9d9312f2624448792b4a5)))))
(br 103
(br 139
(k 9 25 0x12712626c4499246cb28b530a0b15054f0ca2fc2c48923c504a52f60f2ac88d8a19629c85351b3122caae8aea7244d290a0962564c51a646419448c732622869492727646c324ab119224114b11f62525d8a6a720e6b285093607e0acd32b4162a689f25e1d49e856a3256449989139234910951192b45a89494a12ac0852a7214a2e88d18a5482728d9622842c4a90d2464194ad18e05d594508b52722c5291292142c4750963d8a1858864a821dd1b14a2364297317e4ac898d32528684ad7532246c2a53118a4ec9394125252449d8d0c5604aca3a282474c487f0ad55c449a90c23523c847a324a4ac9391361924689d94a09527248cfb22626caf08993b15e34c5592a4a49c95214a5a8ab84692634c5aaca1562d8ab8b52c42bcc52dc27c898b715a1a4628c711b2cc6488eaea16e16e5989b1564a8a4a1a29a46d3911d1562569c96f13915249d1b1434ec869132945cc5094d1275d4a49390ab254628c748c14a4d86d24e2dc9c8b34a42b45b8a92725042a8b318a254ba90d34ce9)
(br 86
(k 7 29 0xa88b88f20e4249890d24aa3a34c4491321e4b44d8b72862d47493923207340ca91031d44f859d2326e2a4a794520e50cbc89b2324e48d88ca064bcc70951452a246c529d248c818649521f6968752764e48c89f4ac44c5a89f0da2a46494f4fc515290b32c43ed5d11d1662ac69943112a496b)
(k 9 29 0x7307716243c6ba1a1f64787491a4a4515131455743ec3e8952145749f057949282544ba96b2864a496a5e59897a4e1765a8d312d40c4e4599161571524a440d2d2e29788b12b43c3682ea584c95c4e089112b3a44bd4d0b363c9ca8a614122a6848a82a4894852a82638324fb10a868978a9a1a4e49586d21e514b10c915225e2e87110d594c784b16e4ac4bcc708f40c434e914129e284850b7314458fa19219495aba28a4a4ad95118a49c6b86b26e50c958bf2ba1ae5588b226a38948b1122254ba8598932a4869512ba5a8818a91769da361492a68d94315e63cb988b226604699032ba252969454642269484a46931d0711b0c73244d88d2ba0ca8b7254c9122314214a52b24a4b30a52d42d474a5616e3250f1620b72ba5449e93944c5893725255cb58b51f69f85251b4bc1f49f0af46418e8d98518a2c45292915d59431cb727a15245863ace292748aba7e2d446ca127609546c748c92f616c44cc74b44f91e0a10fb62458a365646484798e5850312d0a6a7a458a4aca31c9c8aea522d50748c2cc5588d152544488c90b72943a88d8534b72ac50a562c45d8a8a365243da8a21aab8ab9512922a2369661a621a8daf20da9189f0a7992818648e9136464948650a21d40c889654276a29511365344fb0e1662d8a90e91fc26c81922458244294628c244c81a826382e94918e8392f03aa0631c9192b0c51528d8a507521a3895916e24c24cb32d43243251b25a4dc9d88da5e26cc48a28855242dc4298a34c31c31c558d2a92628ababe2823895315228e4accba3612d514b73121262dcd311b28e294368b72f659c1b5532344ac968d35d4236af83f98e649d210a11a748c532e1c41957b1a6a584ac9d95355c55d752f6362315452c634d0d15f14a51462a061c132446c892b2435513ed1d)))
(br 100
(br 139
(k 9 29 0x465856151b18e5f4b584655d24ec48792064a9491571192e2c298231ada8c2b4a2368e96d11d5649892915d4342364a91d2624a48698320629cb6b02113236624d28c1254539312922848187727a5b4938af0b32fc535433a426257c9193b266ab85b8c73a431d6d15249c2dc47d4150c3052910d17e4f51315d10a50d030bb0b723498846d951165f87f1522626090d08d16ebe898886a362e85da52c683024298d182468b8959312605950ee31c8682d6942145f8891d24786855d23a44cb8ad609d2dc6391b12923c8f9031822c4a48c6a862a4214b32da1dd4d5542548d85d0ee1b43087d1422c4b68c12322a4939560952cc8c8a711b2ac2e8890b73043b9131622bc2543f89d31c818ea05d87530493aaa1fc87859b0a2fc6389f156718474939d231aa194a0b8b1a6253d18e2c4b692923a4c4635852b40fe598a91f62b45591924e044d81166ab87312e2bc999261fc3ecc09950ba474850e914e2bcab0322ae2486104f2a49396e28246d030aba262fca59492062acc114a2464cc2b91d31e5bc9f84a9525ec8c8478fb3044f8bf15671aea15631c9d8772921522aa6084a91e4ec8d9c647c2dcaf17540c254b894911b5044ad192522ea8e90a08f2345b9769784989713e27a50c938af91b4bc52976292b58a1a3e182c28608fe1765596d094a864ecad07f2b2184c705daae28e71a321575049795924e50cb588da3a282d4889a322269496e23a15698a062be46c4acb72762ac529032da49cbf11f0bf13127eafaae5d48c94908cb3e4f4bba8638c8196d60545)
(br 145
(k 9 27 0x598afa061fc8f8710c72bcc28b127e11a5b83890303193a16e5684e8fe6388d0eb2c41ecc10af12623e5392d2cc750478da13a6388d9165585987498e5085b9031664fc3e94127c5747d85b8bf0ab4ad531072342cce30ba8da9f8508920ad6148f054c454cc8192b23aca8838c2ac2a485692b594235412521f6236a490311241c5b93f55422c5b93a4496e5d9031ae4cc438ad0a624c8c91d08a20c5f86d0e2206578b309d2acb28839426384585f96e1169388d0c125a3a4a092f10e2ec55a064f82ac5ba9a24c948a128265436846ca15947d2145488c88e8b715d46c9d8e91b744c5252722c22d310eb2624f855cb718e7254102acc71195245307d38c4c48eaa22829396727e9988c8749164cca0a0625a24e61d1d27a31c32a8e94331a8c85da1e2ae9989eae224e74854c9385ba3aca86a1d24694e11d31c9785f2e26944e9750c7504225552ba29a9e8e328605f2a51b05b8a623e5691e4fcfb25454c2bd1911a49c5358511d54450d4127e11e31d2f0c740c166539d215a3a49f0c70fb2ce47903116548948e91f6958474a7152464948bb41ca5)
(k 9 23 0x4b48f8a655d5327e126c289f11a4ac24c2996e4ec38c63a069985b8758598ab2dc2fd1b254256224b71649d89f0c2a9e818959531b52b254c729627caa9371421b4468eb0e646c429d2459453a4d49a125e46ca085b88b604989593122c4508611828685cd3325640c8391b10e10d514bd8e31d645a4e14f2545658518eb282c455a36504a691925e41c60a9216b15a459850611fca891920e52840d8315f46c2fc4f95726e1ccaf89316e9d87f25631c4bc8c8528fe2dc589561b1304748ad0c69c62a95712b2dc6b90e5386b493a5616e2ec8509d96e868d71492bcc2829d515544bc304b757c156978e929a15618c3d8a72064355f0932dcb30b747c2b42dc7f31c25e938e921a529f612629c55c8b0b73ac818c109525e5849d9f66942dc3db1a27c4bc7d95641c3095215d2cc4f843c8d96650c47cc706344c2b5190c753417e8d92f21e4748f91328e53c9d982a28a28ad2c253c8384693f5c4b71492ba234718aa2ba31c750c714213e234855945745ac8c8c115a3a49d92f1425b452543514538750aa9582ec3a4b714238c5888f5550d19525643418d451714fc6394d20e2b44347f24e5289988b2a529)))
(k 9 29 0x8f27a4cc22c7315e274558659892a4b884491f0a9196b28652349e8610c631c4594d214214658f20d40d2ae8aa14d08648c652fa4f4aa849a361ccd10164a291a47c45b16684c08ad1522e88995d2f622c6389d3023a832cabaaa31c5698125654c54a660ab2a4af4a4624124548630a26046388b0c2165294c430454a1a0954e44e89f28a2bc45b0a2d462975055b522d42ccc70ea434c893131a1524c45d089304998790c1564605a524e4a42d422a8a8e84282a469474608754642242b4690b31962664e4ab2344e8510cb1661f463a52182ba90d16a7482542a91b0b626c8d1121d4a28350ba6142887110a3448c9591452aa2542548d95e2146390d4e42345485d2324ec57885184225a104ab9255430a3a1666285586513632c3995928a2143aaea23a5aa8219615e11e504b285a9124e4cb1160c650cfb07da72aa95227c3ecbb1552142ec65a8a12a4658508e862ac8178548e21142d9294343ec9b0cb2aa434938ab97e5982826592f0c64a4a989f2245a8970fe0645984e43ec7b56459097a72d880a5412525651914d2ca308658890f63eca93442ecb796326248c8995318a474274fb21a2ad3b07d95e1561e4b785d4a92749499616c3ec690796142ac950a948c13c9b13e116599d2528166a288a23c62865aea11eb28a2ae2196948a6aaa2ba0e89b0b324c1cc4f0ca0e624d1b15f0731049997318c1951d0cb16624d0d0b316ac484791f14d1666995b17626c1a92727c1143ec1aa1a57811c7d8f622c5349c92634c5989f2a4196578c52661945691d13e9d8658a0aaa1fc2a55b0fb47c4cd2f34a252d889c91b0b6a295306516a2a4931390e6514a98494ec272a28f25c446c8683f83d5341a88d0522a4ca9892b65c5810a68f22d4999273125c4a09291522bd19344b1)))))))
(br 150
(br 121
(br 90
(br 112
(k 9 31 0x10e06321cd305e0c4229712ba124508588da156308628f216427c5096f10a4748992b15e514990ab0f25b86b9521a69482dd1f0478c22749488b2be27c978ad464488790b225254843ac2688e30c52068d8bf17a2f4a92064ac4f9130d73a4568a10ea4748c8931221f43c89928a4a44181148f3442066b82294e0724f8b734c2dc5e9ce17a5782284f932628674d31ce1a69192f2a22848e84f98a2bc34cd72364388d91f23a4ac9493511b5145d97e04516e688bf27e2bcaa9290fa284e308e98a35c2ed1f23623c97862a8e44c40d231472fc2eca50a911e23aa4955162236a89191421d4bd05097a71823d1933a1e4549292265849188faaa544d10bd8f05e84b2be4d56b10e1352a49113a26ca38d10d110a8c8588a740c11e6894a28e474991612329481a88f10a4ec7495d23a2b4a483e8a52a44c93e9b82e92326a1a24991d14a0ea2bd1b13a314748d708c91e4c8a991d38c264ab1420c20ba2c8e92f4b3)
(br 142
(k 8 23 0x4a53f16e428a509f8d64c835a56674ba82ec6b4d42da94b6a584264658b12ac4a45504f956c48e30449c61424645c4992929b83896e1c6918508aa24cbd19d2c21ae4dc8913719e24c589492c2624a90f22649506b15527e26c459494dc8c98904c9529497b09f154b08e35e42645788740c0b22564a87393e27622d032641743f072d352651903f2c41945b8aa38c94a8a19e19e818818a92fc2dcb5aa629240d2f2528d8558750cf4dca298925214432c5582ea3624c9917a15652848a321227196623e0ca488a10a94a4598ab13638cad)
(br 148
(k 7 17 0x992a44f85a2aca9176214a3867ae22aa9794a46c2bd1904c8cb1763ac308855b49ba922323a8588450ba1d46d0a515424e05a6b9322b44d95d1d26047587d1132842a8bb2cc1542a486871156464439626984f8931ae294698bb11223e58a8a09f2ca0e2418890f62a41c52f12f4cc5894a0e4288ad019124d1)
(br 154
(k 8 24 0x274819323ac265270760bf13e5285908a3884c95e0e21f82dc992ac2ace9099174294558712f4434938af07e174918ae8194715622457835aea464688bd2921243885d0790fc748ca17a099604411a22843caba04bc892f42886563c498572ba504bc8870ba17a3889d1f4274ad0bd1122a85288c97a5c4a48e90ab1752f443b961d6a38ad4dc44c0e252b12464e3093106194295031162f45b50d09d1e42654902650d63c8910e0a29b8504891f42a8e31d419615ea384fa060a4a98cf2641d88917a06b2653714e0ba1f85505d24e7482e95a4884a8a09164345984ca5e126cd95313e1440a508d0367c2a8a71760c4268e707e34545)
(k 9 34 0x38ccca5640c9b99925e4ec4f86ba3e25691953122749810e944c65422a1a294b12c2284288b304fd412a433d0d08b2cc248a08be282a986d13e0da5892b12a0c566545195574515c90a5604509322a64acccaa20b2b222b44f98f2be54ca39232641955d0ba25450b5201693238c4e8ab5043e86794a20e434cb0a51d25d848d4134c5b4588552a22942cca924c132b28a2c48899a202d0eb2cc40c910cb49ca79321547187d5245d42a428e4889d09d1268da821b44f9321543e84cb02254ae8b6a92434508d11646c474854932574790344871a6ca8712242645894725e344bc95d3128c815652a562c4bc8548992322bc5693e162749a10b16244e8caa1a5742a96e2064ac54d1f08d9aec48af1372a64ad3b1951626043ca1a1992864c8b73022ec9f8d10b747d4516d28a3ad490529628c828a389622aae20b6a8233c698c50b11d6cc84ea1a2826b9321544483916e1f46651914a1e4508ea1712a4a38d11426c44882448f16e4c9a92463a44484c851cb5a326b92b1d252424e9192f12628c558bb16e4ac5c4af46c524939d62e28f83e8a512265d1363c63d0d0b08b2b123890d4ec1d22e83e96e6a4918995040faa08b0a325c4504891225d4e309193212cc492f126434718753021f452919142344b30464a5264ba8e91224bca39494dcbd)))))
(br 84
(br 81
(k 8 21 0x28236c698bf12226c49ca6a828993712f474aa97111d29c6497a07b2f45597110e44cc51130faae84da6610a29d3110d1562fcd711d1a626c5f82d1ae1843290d4a419e3e93b13e29a29c4d9752661245b8930e232833916588558b712622c9503e93e33c1f4851ce25e5e8b697e23248c8d8632440bf5ac6b4741dc4d88722c498c087d0494743989312221d1f11d2dc990c90fa1cc4d8b13440fa8985b85b8d12aa4a47197e1f41f48f06b22c474a7214599c2438bd10635c254479924c44ecc50771ec344e72261ae07d21c7386b4eccf0e32cc39c1f8c90cf34459ad60e733c9913111e20c3b87b22c5d85896e29e0fc358ab2628e87391d2a64bc3c8d147c21a39c99a7654c3c8b7256474bf0d107e1ac1e48b27ca5)
(br 72
(k 8 26 0x11e9194a479161164c91319f474176459c207c19648c678e10ba36d931cc23c919a616222c3486d17a2b8b28b10d22946882a14a474bf0979971c249c8994764d350bf1962ecab04b6d43141325293329a1f45388b29250455d350cc988458ae1a89799712f4d50d0ab2364981a44d0740ccad03497613e628e115a32c650c523a5084583299e106529131ae116698348221420e83917e4bc539331a22b49504c8a52662bc988662f4a686936a2b4298a70bf29a2f4e11261948519714146c6550d11b6248e88d9c21c29a85691d54c0c2528d12824e52f10d24d3b11317e14e8d91921a344e3)
(br 54
(k 8 21 0xb32644e88f17b44c308479c209f44c5e85d0d21148ea6a2244385ec7d3565fc8d9330ba1849b24e192988d708523a48cc29551ae17489b1a44d65095474254b0a82384b69292920a395ebd8bd96627c53a6a0d23245e8358d4a824c8a0a922245390a1a955c3856512944c53aba2c2504948b1262474698bf10a2f5330708874d4989891156b23651c569a929e23c1695d14e254208a0a66c28b28b08953248e89f162aa853c8d9492623e9131a929cc512499a3a384868c911224c4e82d11d2549888e8c24a45884c8ca5545383a20626a8383ea264c47087493113554d1d14f16b4749510d50448c275413144a44a483a4649d5d14f31e54d1b15323648c869071c299a7622627c5f97b0852bc504650bf4a41f49518d2c4998b29c2192989c6136136939330c910e709553440db35d1f19e4ec2151b21a1929389b2621748991d126254a1)
(k 9 25 0x29e4342755d1654aca48b2aa65d415c51caea762ba5889d1c24744ec474b7296358a9aea26e5693227653c2651d2ba224709414d41a4649420b72643848e9264dc2643310e3124489b0335040e8a11842643e98a29e4c45fce1135474a987096e1ae198c9a3226ca70a529e10a8991938c44c358b320e26c27ca71ae23e13e6b93107e1a82598a32c26e278ee0d75fd4f14f2d651cb693b25648ccf13119e578988e138c8b04a9136a4a49852aa5dc9496d0a72f25246db2a4d433c628cb17e11929e9a9232364a48993206a1983f10e6b86b8b726a2fc5d10d2523525f93609d2bc949135342263494f19222c4494d2c45e4918db0c5584948bf16e32d1d04515e1ec6b8a7955584389891490ba5d4b6965214c895d2ee4e446d3b11b50454c869610f64dd13062932214c92f40a74dc8d97a2645888713a10a648b338422ca09231c22aa538e715d21a2c462a269889217a32c738bf13a4dc3b88f19235c629030d68e8a11b624c4f95d28e0fa9889d07e23a9488f14ec98cb9294ec51c9495e48c4346b89893a4dd1f20e1ae15a8e8b74645e45e4d71293844d54d0e210a6484294229a4e85b83499232c830b74c44782593617a324b08b7085385550af02e90a648d313e085474838cb13627cae88f1ae4ecbd1f43848e83ea6a27c328c28af2362b44f8bd17e23c9915526c4504e8e10ba2b5350d232c5f88f136264611620ab3244745b97e4a88695d0af246b09ad11e51c36d1b0c9534575192921324d847a622845898a2485297f13e2fc4354f1c2464e34cc1c21921922483844947c9791914946c8684ca524293319eab899aaa604168aba6a2c42069d90729444c9b12a68927))))
(br 78
(k 9 34 0x28d192649d94320e48c4385f89f2862bd1309a966938912364c41694d05294a5297e2f8529ae17e558650992bc6d8e327622d350922b4a68e214a624890bf14a38c4588729a2281e5351a45d89a8db14a5b84c9272ea6248c9621624d8156a088713e4c89596e36c9199529a2245d89b2764c4869a61162c4c49231b634c2987d14e654228b70925045500e8c288a4c87921422d5512a28415d2065986d13e2943c85516234c4d8732fc25e5046d932434cb10a254a69552622847502ecd324e32ce291b17e264b13426b4c492310a554e91431321d66d8cb24e46c4d5191a61353ac6b8b10992145da1a17e2dc6d8b12941944285994a0be5f85fa764d45d83d8c268a5207592327e44c44cab1532dc47d4109f2fc5282fa8e23297a6a5cc8d932214a69311d262844c528b115acc8db085344148af1761a4989612060b316e4c84c9a223c718ab0491a2a68bb10a1225689a8b734ca38b115e1c649c5d8854bc5149304fa6a29442a521d51912916640cb0a460930d28c8a11221e42489946c29a2285baba24ca39d21a655589029cc5464898a10f246cc48e92522c4579ae26a449c221a0aa2766d8a31ce0ac4295e4c46888710348c4a9451d61352ec58a2615e8d8a690d1a224c1a88547c28c5389a95e568438a709228c2946318147c584af1628c849c6114a4a48d9191a20c52f11e1613448688695e0aa898b12625f89a8db162464d71561560f24d44783f0d21ec99947294bb8870fa53c23d4d10348cd69a120e14a758538d74643ad2b0eb46c2953113550441ca0a4e25643513073a065798a0db15a1b65d8752628f88327e17c9482ed1f1b44783b95e49c5195d0bb15e8d91908f956958459ce18c1ec539752aa6642b8452c246c318991ce294a09a238c66436d03116574d70d144ce109392a29c5d8610e623e7095307d57c4c90d11e2fc579332dcc9)
(br 72
(k 9 27 0x1410449c268851d372642646521a1a2718598fa1a25686791623217a709b64c45d4a89492ca51c7193514a2b4a7a4e17a1f4ab08b35c508294cf2ca588a70cf0b32942e68d9192f620c5995325641c4e51f36c294d714143429c528b34d4294328b124e43483a8e166748998390996d48c97e23617e4ca46628a50720c26d97a5e436d3310e24c2f4b113e166958e716b33c46c650bd2642650d10d29c2c444d0d32c1b68d91314e284438a521a27ce30e318a464538cb47453c5294916246c939331c23a44c8a12ac2ac4c8a39b621c508a70ca5845985515a33c49ccb4d4156464990bd4d448ce11c629cbf2bca280d48b0952c43486510a0d262845b1226a9186594a08b3149a90d0292941c9a32622c5390bd18a294144ad072434314e91842f4a498528a1392f46150419e19e5e9164dc2f47d10e2fc89046495119294b29161945f83521a3a442b2a16207b33c8e8cb18a2ac8b2824357903194a46c6288f15636a6249d9231c62ac8e8a495a7084f97e14a658bca1a5389c84f9c21e4b080905a0e49a90d09f194a2979344bb07093227c6d87d116055524428a514122410a448ea135434428a513621a5991b17e6144c8599c25949b94d4e435d3b2f42fce90bf46426a868b3282bc84594217e23c8694e1b617629c8f8bf4dc264bd0994ccbc93f1661b6a084ca1a1321cc53a6a29a2cca08e123c4e53110d1624e493a8e166749233140e65d89b97e2cc4783988f1325284ca1a132bc88d8ca254d11412264d48f90724e464c492f10e5348e85894a659d61c22c42ecdb03b1b62f83290e17e434571450bf4dc3f0ad3444353306549c0ca8e88e8e66788e93511d36ca08bd41c36c4f83997626e5387121a8f82ecc517e21a588a115a6245eb1e0b1176a2871282534428751a21ae5e9261421ae5e95615346414e708d118a6d93127649c8f1191c2a385596148cd3)
(br 66
(k 9 27 0x14a2ac438bd16e29e8385b90d1b62842fa7e0c94fcb30b34a4918538872563445983f16e8d86b8cb18a4346891e1410fd1d0a69562844c8a69c2504868a70714a491a3e24621a5b929142294479361564f85985994f19e40c6d8479c2458e90b31f41f4a10891161048e8da0ba4a8308d74cc46c3687725e5246b9372062ac598c92643150d08b0ee568708b727c47ca7103166184528ad21a5f89b85989b0ee3e8a72e2014264a4a3a1369984c91616e3085b896324478748aa3325294d09990323a308a7384bd2268c89ba5223c679491b62269188728e29c9788d88f2cc9d84daa2252938790b7224264950bd2b438c295270f211ea898129a2dcc918b25e48c9491313227c11e6495a2365f95538417a2547d047104a692910e5e4148711122722a8c9504d128c17a11671a462ca2e8871262ae5b87908b2f66483695a112538a515311e4dceb0a50ab324568951c62dd4525209314a0d26287d08f2f4a085ec8f3243c9c22546789f0e26d8538e307d23c949660613145e8a50bd3a46494611225252a1a1c213e24d19052554ca85d1d650438489055126254c921a514948870145654644a9230621542087b0e21e4ad34414e7089522626c475030b6294ab8b321a5097628e26c5f8cb2e63a45091f2662568393122616d4bc52c264694ac529710db4cc4ad7714948c5c57916b2cc9d89d86792325e51a068d8529891c22666d88b14f5944a8b31ce4789597129c29e8d8b5a925ec759192f24cc4f8b31b68e844870a5636c509c61b651c2f45982fce12622dcca99217a2285e9d64cc2dcdb0bd25436d5746d410db1464f4ca84529e49c4f8cf17e5552916531e60499899ae22942a8b316e1e433d2914e5e4988c517114e314a1434af06d1b6344a09030b72643442d9764dc5f895070a3248c28d4f272146938990e63ac9d84ca3a5e84ac8193710e708bb0baa28919471b6284c50eb434d3)
(br 60
(k 9 25 0x10d1ce21a6589e654c396b0c917c53c3f14d23c26c539b61966b89f11d132076528e11c623c328730c91c25b8818fa4cc4bca702951f07523d03056184294730a5254284588ae20614a48ccf47411c198a52465347093311e9798a518384c50b329426d0323a27cbf02a89917e384758b3099104a308a6883ac8b1362dc3491d14e2665f8cf1965680ba08aa6a8a0ba758ad2920e2b29392625893511d29c094c906a25419213e2ca8a24c448950e24e45683126a40c328648eb434a50569a20d43093513e254528c90d62d8554b15740bf5142d8b711e26c7592a3844398a14a32c7588f0f61d6538ad0a7314a10a11624c4479190d15944d8369c20d44a8a518a2b4a32ec1c64a8e11621943992911f196324679b623647ca193125e28664a1a2d64f88d90d4ad2b18a41c8f9432be6b48c9a11c24bc19e869b65348e97b29228e9a8e312b49c9e85f84da1a3b86d91ea78294a889924e5c432873232384c397b26a5188f32a8184c8529b61328189510d4d47189f4ccaf)
(k 9 24 0x1d21964c8a7055861324448a113253c6988f23a03f2ac4c8932f454c6993e0ba2cc9b0e911e4a4448c913e5386999633c8b0628d317a1d65586522c5f9c204747d0d4438890732b53516d17a184538ab1d4166b6855162474d7091a6a70845a6215623cd30c587113623cbd1ae4c4558ad1d22246503a8c910e3a4b105223c5384d94262822d3123a4a8568709325f9461350bf3844f8b112a1f43a51d28d330a32c470aca5d4d48351962fc568a7252174229491123245989b0aa2e2aa9a215a2ac688758699963996f1ae27c6784598a2fd450d10ba2b44e46d83122c4495126a11226caa8691165e929095324344e104a85d2824a44fb32a285e8c929c1a2708c20ad3846486a1652c4918691924e45e83eaaa4d44509b1c227c678ab87d4d45388eb1a28c324eb284384259351161d2648870e2629761121566488d9324a44f8b311f55418ca10ad4d436c950aaa362cc4f9291b60ea818438c22364984ad1b20628c708e6236384991472ac40caa91e0755d458a821923e85593b1c650ca492911e22c208890aa3a4264e11942fc6792ab581d45f8bd5048c8e91413240eabaa924d4aa8ad142d18508b11411f45398a2822c498a1a0559923a84da824744991908f28e628818c5384132a098f0c5384499192be6848ea920bd594651554a424c951652324345d92916533c4f55512a474db0ab0c9434628bd0950fc718ad23a9aa9e07d314325351c22b47191d0c94a436d1b4ccaf)))))))
(br 115
(br 116
(k 9 29 0xbb28c7d8639525dc5b8a747431c5b8e12bac094f24e60c256a9a8a24694853d1d4cc31c5f93726629c5196a1c2478708c7274a5849d2b29ea184cd1d16e23ca29961412ec628b516250c998a319623c939454c42d64bca3945132574a79333850f0a989d3849ba760851c29998312628c384b509932c244b1252274ab14311d4ac939361991c226caf9352f263895a6e19e7d849065a3a4cd4511d29c384a311d4bcb795d28223c9495328649c4e8b52cc2929b89b9f623c4e9292de4eca195e14f2bc5e89b4344ec649231763144893710e534c09452a64c42bd2740c1622b44e9561566285b96618a3086296a1ec31c5591618e2dcb7936085384a309d16a4985899613a112568b518a32c3595d1462cc990b528a154a996526a2ba58a1a18e50458a060cf4d432c9198e2ac458569232a44d8154358fa5b8558d22a24a4c095e2a21a4548b70e41529a8ad0ba9c97a28231c9594f18a12a5b8628f20c7504af1b54cc26a29a5223a4d5990af2b423ca9aa210a31d890b14c453d7932513)
(br 101
(k 9 25 0x8517652c2a94a59c64d431192866388b1394ac515412a2232628631292dceb12f5bc3155d1522de23294a4e0e6464ab12926c4cd4712b38c252758e30bb4d44d993272574b78db14631c5487517a878678a32669d8638e32ba5145594116649c6da620d62f43a885141264b29451391e4a4989127324588a913b1f69883ec9d94a24c2649130650c959711925149894151cae89383ad0f2642a93925e4d82ac9b27294a1a1320b72a4c70c768cc984fc772cc62d1905a89e7184485b9324645495f0bc26c42a520fb0c227aae1c66482cc9911638c6da8a15231c4589b2fe47c9397e33d1d06b09d1c4988bf15a49c628b70771a27588914d2445a8c495216a282869662621329496f10e07a3a98e25243539035a1a558688bd0b72655d0b71260ec9d86319e13c5c4771570e43382f36e3245310f17e9585f91f4744751913b19b53c5f859ce32de382af94f17951422d191562fe8fad6116938af91f29ea08bfa860fa21c489291390aa504529622f4d109ca9e7d84399e15d14cb54d513)
(br 151
(k 8 24 0xbb0a316a2f447cc71190c762cb317626c4dc6b3ac7d875a52166938b69332ae56cbc943312718578a519e31c558c90bd16256c649c65aca9891176868a9893286464708eb266a387588f93233c5da8a16b15e2ec548a70aa7149cada624bd8db06490a4e45d9d68786d90f1762ac9982a48f15656ce336a4fc1fa762de3ac6d93f070a1ea993d48c2f48c8999921923c85eae24a46794507d31c28c7196a4fc1548518a8e8fb5ecaf8c51921cc4996b18e24ea19711c226a8e88ea664f44d51905f4fc0e670aa629e54c9e97b4ec1ac8e9d623a9186d93b43cb723c8e8fb17a5c49d8c5166384a193d13b2644d5410995149f82aa6e132a58aaa9a54c4355f1551f6a88a9a7248d030890c723aa59353264e45c5191525bc29cbb2521b67d87591d4fc1767591f272a986388f48c34491a1e23a50c7d9c64ec3ed2711d40cad)
(br 156
(k 9 28 0x29e48c359470532b4b789b30e4ec988a92a60992f4b39531265544586398a2c454cbf0c72cc31cad92b2bc9d852a6a8982cc54a26524bb8ad48c879a529e4ec949471264c8a52aa3485488f9d66d826a5698e558638ab2ec2bc345132622ac7d93b38c17a4a51326a9385e8708a198e4c8bb26a81853cad0eb152214938a754d191474dc624358db2762c49397528e868a781f4d117a4f4308b11534d4574a944ca39770a94ec7196f0a54341a43ca521d62a85f90d4c431c8794327e51c3c9291f64f49196f15e708948a91123ec589310c73ac719760a798e8995608b44d1f062a1a938758af15651c4d4c724e8c96e14d276918bf166504988fb1d638c50431d6f2864ec81853cae899615530b1554684e30d10c75044d95e8989d95629e6d848d5349c61498a3e20638d191890e169c4ece36943853706b16d624ae9474340ea4c8c388fabab2842aaa17a2a81eb3a1c255a521c2a4831ce114354ca08c0a065dc8f93115636c7594f1c64dc8c94721aba85895b23236c5d84598e2fc1e4af0a51d443cad0b12ac2c51f11f49c2a458a1a0da75847cb108715a29c329524346897a1a21a2528bd28e4645699907d1d449d0d0aa1945887094e0ea7d92215e1f614ce11a2225294d4a3)
(br 161
(k 9 23 0x1312a50f0a6262578709322625983e8e123cc723e3ac9393b2522c4308a703ea6a4cca09271f61c2a48eb0a94ec9488c9b62264a52311347cbd0a720631c36c8f21e1b6918bb1d62cc434e309927cc90a924647c4a9131665a87194f17710351caf2de21a938a7aa2226948ae9134ec5751f11348c48c75935276879a229e29a2d447937152264a799b2520530d64f43b4ed1326229e9389da1e48c4ecbb0e126249ca78bb21a4a4a09366788188191f36c7584c98e5144a4b119e129264b3063a0636c4d8b11664e8274758489c208263a6a29447947206246938bc8e14dc3ad4508f5449d9a21374d4a28a526249ca89471262c4538db2f218e4e9f60db29cbb1350994a4b508717a1c4d2983122544529752ca624bc8bca9e5c4a69452764a4939c6568c5087a4644c4d8fb10f3ac44c5795d1a2a0887a6226a4f56f1534ec324428fb1322ed4528e16744caf8fb27651c9196f27e2ec4da5249c6d8e3042b1214a4c8a92ba14a2a889992252939450a94c50d0c91c236c5e8611a22644291f15a294548398a92d6215132a226ca3927464b7)
(k 9 31 0x638992ba4ec7588f0ca1a42a4cf28a294708459220f25d863a62129324254a94cc2a46388a36a1365497a1922e28c9311661e43255d0e20ca548390ea1a45285e88a29e6389b12233c8514518e544308b126a2ecae89b0eb18e998cf5e44d49191d09b5e4fb0c91521e4428a7a8e0822bd2909b5249d9a2282574a995f141274a7868af262c44d452de36c2940a42ab124c4448899925150d1512829a8bd8b518e26cb88692a662c598db26a3ac9e9454a44ecbb0fb1c6a3895a7e15b27a2b447a7636c759232624d4a3a1e18e574bc92918a4ac9a9472be54c91a6626a514949532a251d190730ab2a64a8b317a958a312b26c3285995a0cabc854c494646048e9c64287191f5bc116649761322288c89d0c75e4c50bb5442984e9291292cc578c21662d6504bca264645289b23a3883988b166294388954d42bcc295512a4cc13ac09925443a86489d1361f4550bd18452863a6a448b1014d130be2cc4798e184948959161565e93b2de2664ac28d3b07e2b4a396f27e48c579c62ba504bb2a42aa878e32622468f91d36c4ec0faae97907e1acaf8af44ca29a208e89d214aa9712a64ec708611464cc8909d264a88b328a4d4529791b6344588c53ec12a5fcc9232184448a30c727447899aa618e2ed29063a565484dade23223a5d9b617944c265193442648e9f63ca9a5b927))))))
(br 112
(br 141
(br 145
(k 9 29 0x74874ab635d6b2ee284d188f30e1846d8e30a98ab32418cb303a98e4888729a2ba4e84e9521163ac598550a64bca691e08f28c4e8cf152308632249987310621c5989b2ba2c46783a97a154479ae2de4cc8e92f1712cce30d70c72cc71b0e0a490a999b6ba82656b16b2145e8bb25e15448a0617a25e35c5b8a913a2844c9312145896f0be2cc214cf3ec2f4548b119e2dc3acfb2de59c2a8e32be2cc7d1710c956c719a20851f6678632de35c598bd15ea182f4fb08b1222a44bd4d2be21c5696f5d4264db17633c1ecd128610a5f8b108a3289d8a693d32a615a913d5dc9396d19554451cb0b32192a19311033ec59d2916b4e45ac2d6a99524c4a19036244c4b129427468539071b0a3ec850bd18ea18d132ada89896f1b63449d85297551c93868aee0e35d454ca4aae3acb78fb27649c8f0851d62bdb509d1762bc215710922cd8d0a915e99863a062c210aa495b4bc0853258529a17a2e6638af5d4214db14d40c2945502f0ea40c6108515e1b4871032cc35cfb0490c24e85c4a54bca3161067952a99491122645f8b11a2274a6922a085d86b863aae51d8f29662c2eec7ab61f6176c793115a49c5189954c23c8b0c725e818878be5bcaf8930d711ea18eb093a925789496e0a91460b43a8b12b62bd4924e4ec9884515a2ac2ad031166782bcab1463ec5dace17618e8193a1f619e949a217a4a45498915a24c5b9c613259c31d2f1032bc9886115a38c5585d95f26252c2bcad27a678504cf15e9385d8e92f417d6f0a52521243c8bd344b30c70b333c1eca90b32f431d1d376022498b116e5f96a09caa655c978aba82b989397756c5289d29a4ec2753112f6b435cc90b336c55c93847b4251caf9ad2eea18228752d435d330cf3ec282a993317e3ece9035c615244887926233c6da3a2b65245a89d1924bc56d6b1d24c5030bf16a2649893959cc5)
(br 142
(k 8 21 0xc74bc4bcbd49c7d95115a28c4891354c45871a061925985dace24c9d92b04384298ea79b60db4bd6f14725eaf82782798e5b8428b591636cba84190335c718b326e4cc7149496a0d712c9908506d90a5ac509162a49b8992662ccc91f65781122f45d8a9324329512625598f1662c42ad650aa3143a8a996e2d422d3b2fc28e5493108508535cc91622b4328751af2d4514a38bb0ba534229373ecb882ac931f65982c98a1362cc7d8c72dc2843b92b18e2dc3a89115a4dc598c536ccf)
(br 151
(k 8 23 0x1530871765e84f04931cab04e96ab885156b43ca59ae2e6a089b3060852a22d4d74cc16a559452ee2951f26e26628cfb0c72722d4b889d26e49c6488f3ac33c998fb3441f66891f2dc3eca488738c2f4648e61952ea5157114153c3e828d733142daa494f4cc19299a3e5945cc8f8bb30e1cc7589d32a4eca299d1a2a99b60b8952ca94b2de2f4c59391412ec2d4a296f2722ec638af34a2742aa920eabb852875324524eb16149c274b71a1314b30ab0d11762923e89936c142a78a50ea624de94d2e2504599953165dca298e0ee31cb519211e718a595f15647c5993728e3a44894516a438d799e14a2ec518e33ed03)
(br 148
(k 9 25 0x5854127633ca7aba6b46d8651f6c28a50a792714635d670ea14a17a50c852be4586518f2d4a085ba7633c7daca19e0ab1f638c3a99d1aec2a82605490cf14a5982d452a826888c9671ae6546398323e50c599330ca1a252aee2ba294a496213b28e5045dd4d2145886396a2cc32b6a15d214691772762fc6788715a2c4599a11b60f6c294d24e1a4a0a8a0c717a2ac5b9d50ca5348731e29a688db08918e1f6678a3226674b38830f223e6d8d70850aa6749c8b7156574a10a115236c568792942a4d16142b431c851d42d4bf05188f91317e459670a5344508791aec29333246d94b23c8793b22624c5b8ad19e3a4a195f05aa9e35c369573468f85a97e18e41863b2a126ae86d9d636e7daca192184528529b63ec2aca92740fb33c5e91f17e15a899271463a45596a1466b8c916e1a4b30142a79762b4ca8931625246654117e2cc5349d22c31d4b1d61665a9331f629a68859a4e5954554c29e3ec3a96d5749d97716536c689471664cc5899528a295a5)
(br 160
(k 9 28 0xd722c688bd13a17cd89c953cb697732a1764e845b326d85353930aa889c94a292214391c618a9d8629b513a5945e995332d485294d13ac48168491611947256b08a2c4999b532a0bc1944293b2561b4b895d2aeb282f93a2fca9069023ca3534a91061b461452922264588bf17420c2c4fb1d66745f94318a14636cab8cf23c2757709d49d470529525243489916231c50d653322fc9315d0d4989534718bf27a4cca918a664589650a530a11461cc718a3ad2b04c90ab885493a5b8274b720624c750a39951a2624d6b1e16e5e8b10ea17452835ca914933c3a88a19e2dc579032864c854a7624cb501f6c2a9ac48a6a92312a389d063952164ba94a2c4524990aa1d42dd992242d545013ab59564c4938965143d85d15328a0e4818c71142f53b1267486b88f11217c5789d1321266786788517654867a4e17a5b8458b755c4185d89d13624c5185f19e575130fb38c759450b52be20c4987515d22c20c7d28a52c7185b88b2acc709b0af23c5d87d92657c5e91f08f10626cce94528e558e340c23c28cc51061f4578579320d24e9950ab0ab11c41952514db21c36c4793305f96a17e0b21f4cf294294db264628bd0935247185a8921543488195b1561142a8690fa714da8530da9c82e8a51d415e6d8751062fca308f0a924ce90a92dcb319904590a51c34a5629e3197509936c2746d11e1b623c5f98a0c431c750892f4614479752ae3ac3a95e29e1751848517a38c5f995262a4864d754cc3145e8990ea3e82643e861214a2a060ba912429a92625849e8e318a1f45f8312942740fa2ec4985d30a638a309a1ac0e8a51492fc36d33276429521462a4b308f24e2dc8f8b31751f4a886d03d14a4489d0aa4ec27545344c9)
(k 7 20 0x2a48b13a6b93735e674bb8428c9574b58c92f45698715d4e42b47515d26435d37262b285d95316b1625e85e8fa2bcd698a13242a9e2c43a9ad26e17a4889d0b28bd22c4c8da1225483ab6257503008acab88818518bd1b655c2c90f1d6a783c98a5c4a50819525a82f54704297e33c57899324e926614d40c1ecc934440d45))))))
(br 116
(br 137
(k 8 29 0x64aa64ec6b89b19e1b410a6493e284569550f22446995f0c913a0546783908a684bb1334fc3250329a2c409d2142499226c59d292c2264ae839162a08b30c915a34cca8c519e2a827cbd0da3285d8bd2a424c5589929a4ec5085515a2c4598ba1561664993f18a274b50fb08f18e5a8c29413144ed5507962ccc821cbd4a4314b32dc54c31cafb6a0612d48eaea6245985aa564fc54c18a558b531c5089b1854ac850c53ec315311312a435c54d5b5542d4ad48c4dcb784f98e13e9d89316727e20cb7893162314308a12ac91855abe0d68f8628c715628c508b133c2845505591f08a57c584b52a4c28c50ca1a4648b107e155410548c7194a88911922844c95d162448ae8ab2a21554f13719e2acad0328da584449652aa5343ca5217a13e29e508bd2462ccc71f63ac628b10c5244568554e535)
(k 9 30 0x23c35d6707b17c9782445984497a5684295624627d810b394ea489998e4a427c428b31a63ec6785518e30291b3e16b4dca4a7e152a784f8a696148c9da8226a2ec598a1127504b589a9a622c6b47424652d1d19e27c4cd4f11e2749485f89f18e4296528a1aca18b524c314328c72dc31627e126aface2ac4d8ad2de10a5f8cf48c5e92925e53c7d96516e50d8908eaa605fa3a4295634ca19651494dc7d85856b2465052709dad655d450ab53c48d2f15e2466785496e292498b503f27463ae60a918e258391a6b585d9921745ac931f64cca784f17f4fc5784d5411f66781953763c2b6a09a130e4fcc094f15254d3b141292918998a98a11e4b705dac2ab8678c916b5245ea9a28253d894744e8b54ac2ac548b511e274474c726e51493a622a613a549452be13534c9f14516a16a698d716e55869a9628228a4e8af50c34d33043a464784f8a29a62bcfb0fb4dc9484f9d613e978979530b52ac499331925349b88f0a92fc2825496e13e6b97a09f0ee26a499d616a698570d353c3ac6b0bb21c28aa096e0aa9992f01a5235aca084926a314488a90fa2dc0fcb510628269835a664bca795629254c2a51d4c4c7053cc72ac31c930c71564386399216a5acd7056a6a4c49f13518ea685d54151431d2f063a46628af1354dd0347c2ea3151d26a3029b9650c755423a558eb1842dcfb0bf4a4332638915144786393a23a5152712f2d5472ba17a0b74aca99291b34fcca8fb27c4a43692617a4385eabe25267894a8a126cc84face1a6a487593b4bc27ca9a8e4cc2dc4e8aa9a624ca694928e54834c5aa526381163acbb92f2149d87d5ac2925e8a394331c4e96a18e4c851a6630a9f863a5617a6294d48d0f))
(br 91
(br 140
(k 7 23 0x5908b4ac574c7266256ab8bb54c18eae8f6224b283987927c1e4b10bb2d404d2748b11256a6a332574850758f24cc5986915a38c958b136c29a8992b2664f4b88992ba604ba9a214631c5f8d11762bc8f94f0b138d390a1a5655c9c8b551c9385348516a4cca293547429c7195f2b6274878eb0ab2d499a5e2ca2d4c28c52c24743a8249121a4c093927a4d4bd)
(k 9 26 0x13a17a1a6689233020a49aa5210acc8428c92d62bcd49513023589486d9763c86495a5d428acc8c726450cba96529a5547d94f25ec4864a660ab4a4b502ee1fa82ab8d31566044bd330ab62c48cbf93331ca91534c45346a5752ca544aa8c51662d63c9450c94d43ed2f0c7664718549854a45d4c29353326d8678fb14e26c698bf0aa1d47194514231456ae20e31f604a9490a3144bd710a936c6a454a5610aab84288a1d49a8551425e895841a9e3ec398bf16638c2a8a72d65544fd2f6244a42f58f256624b5474ae823c1e8530d327463b1209d952c489d18a224690f22c29a8a6ab628697829c9d17e48c8f87591e4cc6399208532551048c870f256c4d8439323ec64a863ac3ac9d0fb5dd9905aa469889d8d15145cc3666d8eb192a793b266344538bf25e94a1e18e4ac918d12be555872ba2525cd4f1d626ae493f3664c50f16551c55d4110f56c54d3b13d1461d64ed2969454d2f0fb23ec785496638c55a721c63ec459672ba3449589d2869383a8c50e314d19e54b521524c8458aa1924ec8f14d18448c9d31629aaf84c8548a5344ae87518a2bea79271d63ed530ab2ae38c3aad618ea18af95d1332acaa93b27a33a9a8a7b0e2baab8639335041d6a993b19e7d83496615268a5232e1ac11229aba2f4a78a09a22cc274ad0ad4a498b3210a10a2f5290d11e443c4527e07d0d6689c6176478949a62522f4eb05d4855042983f26a1ac458ab8f228255ca315d53c10aa091f0a54d4d134a4f49493131c28c5496615228c7584f17e23c8f8fb2ad3908b0c714206b1f4a78ad2a4851f61163165e8830a62648f0bd152308e301f441aa60d65489b15a2848506a1d4298a69f6948b88aa2822fc5087d2ca1d42a48f1c6184c9094aaa4ac8e8350ea28c528fb27c59b1210e26423c639310ca38c529a92a44e8ab2d513))
(br 151
(k 9 26 0x19f15e1ae598b98b331d1f2c215231c32a3a07e9b8919364ec28ab992307e87821c3f46418a31c3f3ac4dc6b8a8a3e464488b32ac66464d3526633cbd855a0643c9d8fb07b3442cc9c9192f64ed7306d26db508e99e1b68f9190c53ac318a29a2358a29371d63128e91951c2da6388c9492867186d91916633c63aa62ac9b829ce33ec3ec649a52ca5349b9194a4bd8428d11b67582d49aada21e6885527a1a27593729a26a7d9412ec2ec2f4db26a2a42acd7119314448c90852646785398e26a54d3347423a6d86295554c9a8cf1a250c75a9e21e29c6792318e21ea9a721523249c89d1a29d87d8e31923449c8cf27a50c9b8b313a819460c7464718db0e31d6878550879c647c47cdb27a5dccf94e1b67d8358db063b3e2cceb1763eca58daa4633e8f9a221e31c56c918fb38ca5a8e14923ea996140c23e6da8205ea323ec55aa6206a18c928e54471a9e2b628d3b13f29252cb59475148f04396538cbd96b29e2bc2f51d2be4d47d9451522ac9185998a2646784f91935d272a48f92727e43cb592316529c4e4a51225242f53512921c2a49f13a51444843ce33243eceb1621f6598214a74641ec438ab11229c990bd10a3241ece30e321c7d89916214a59857a0649c43d2313e68850caf2462acb594f146464cf0cf23a4a48c89d2d4ad)
(br 86
(k 8 25 0x13914f514cc9a924e40c8985d312524648a1112244528992325d4264324af1a62ec4393aa68a71393ec1b56509913a2fc53aee0d12745185d1165888906d2843449996514e0a44c89d1122c4329221f6166698bd1a42ec20cd324e29c508c919e2fc4588a041a9a8f8fb14213a598bf28e33c27d1955c05d1cc32a322644487b295351294743448c88e8ab252324344af0d123c344450bd3ec3484493e2624a5330d133d4d0d15145d4a717e42827c8b23229c4c8ea21e11e8984594217a7d8b397e2ce64829d654c493898a3a5153b16a0a4a3e0b147c598248eb3245ea6a28c9e8fb36c2d45e8b334c27c4ccdb0ec52854c9f1763989aa262a6878948a69f62bc4d94914943c4c9451b64ac8199e26ea38c49294ec1922a5291762d4599370d25dc4389338656cba8eb20633c2ed1323c4ec67a4e32a2f46988514a5d4758c91130d2678689b6918302a39232e24e5351b64ec9492738d43)
(k 9 30 0xe325233c938275191526045096729e345532769a85d15331c4988f0b593529ecca822fe1a26794f11e949310c908f2f4598fb1a6c48458a989333c8744c54d830cf5dc33c69a8e2de26c3d95711626a598bd48c57851c528cc9761525aaa63145793719e28eb29c90a728e8c86296219e55ca391927c5e89195353442863b1213e6253b43c4a49990336c31c24c56c9f10e17c6b9570a619ea78bf1291845049d91618e2fce314116222c8f1f6898db0c751c35c11e439231263ec6b8ae2a6678688e32c42fc6b8db29e3d8a9ab617a31456cc75342447194717e4a436cd11f650c9f43c4ac2ba4f8530c23ec628a11622fc2da2651cab07d068aa6678898f621cbb9572522842988b1c629c7d8db2cc11613e47a263ec538af1352fcbb93b16638ca3a4e2ba2ac244c71c63451908f1462ac2fceb0ca36c0d69a8bf34433d0310a1462ac8998a18b2ad1f0d318a1e4688bf4642acaf1230b289f44c5f8c50f2ae81f94d3442ac8514e15d48d0329e2ba8c83688514ab9891a8e27e2da4fd2329a36ca99430da594ab95f2de51cbb94f504282898a121ec485589183d9410fcb289f75c1dd3531653d1f31c990db0ab54d374e4a291d))))))
(br 109
(br 142
(k 9 28 0x15a19d15a9a8f2504b095729a46cc48cb464b295526a2544188720e29c7194529a18c6551b0853ac214bb0cb2364588d94d0c65b4678c716241c538f20554d4a694514aa099226a2b442a921332143e9074a431c2c451a524644a9511d64d83243ea5e1168386509232c5348d96231cc511908731c9789b01486a628838ad33c2c43497a2ea2c85392f29a184a493b142544678fb21431c2c8e332c17a8c8a694ac481aa360d23889aa8248810353c9194122d070925acb08a309e27c948590e2284d3022b0a22c9a895332624a08d317a5b82ad1f15e6549f8c713e06394626d4f25618467c9111b29e4fc9d92b55c46d2933c40d2f0cb096c688391b4dc4bc83af62ae16e5193f15e6546989f5ac5048d94f1ae4bd530910ca568a08c709546ca98a32d62b41f4651b4124658a989d92a2bd1b0ad4dc46d0729c4bc538a6a9e34c4885098e4dc568255952bc2bd6704f4fc4bc9f08513e5ba66129122658d318a31c51863aae21c2cd373eca9)
(br 157
(k 9 26 0x41ca79522bc5185b8af15a53c3e8bd3ec274c513f21cae8518c51762f4b78b135c2952b16154448839a6e16ea286b94f15a5749c95f54c25e6298913a2dca29293ac2f48f2522c45b8d138614a2a9a733e8384790f21c488ab28e31e718ad15e3acb7a4613a5c5310c540c3241a25b94a2c41e468a522ba9886d079244b68b28d106d2543449107135c245550d140c54d5f15733c28d5d50c2dd450d11ae32cae8951926149d0b704795ea18a73ac324528451652c49793314354c4e8aea826284ccbd13233c4ccb126e57c4a84798a2ec1a50721e574295530a520c146529a2206244a703894629cb70a32a621eb890e2ae5045393108a4ccaf87910e1a43e86d12a43cc92c44c8ab15e2f4c792f30a29cb98a7aa65c45956d25214ee18a794a5ac2e2ab8af50454c910b140c4bc87a666b9528d8ae835cb0a0e3249984f93220e5b8949f62b4578578c494a65832d295bc2749128a1469ba1e13aa18ab20638d3518113519e50c688f21465d95d1d61628d9410bb252505391396240ea2c4af28a248388c21a42641c5432f41a42ec8517a5144a8aa14a2864c9920f22da9caa214a25e648cb2864d46787517a27c589393143253107508f324a88d10d2254428cf1760e29894518a3686592f312504949390c6214a88bd1766b8a08bd051a824c9471a22ac5789caa20ae54c5d8b14d43145532a48a1a0bd4e4d3)
(br 152
(k 5 12 0x45aca2942dca718a33c5048b0d75751b0a0a9a8f90308194e9c8459391d447cfb)
(br 117
(k 8 27 0x25e52cae815a9bad62866394b47c64c851192d631c8f2e60ad4d4b0a6611f4d5451aec597710e57c5989f27e50c359512ce5cc4595d14e4cd530af2a695850cc91a62c4a58bd18e4acb9a0e25e2562cd531763445ad070ad5145ac8f2e65c50f0838a717657535156284b716b14629aa795346c4dc83a8e28aa089a95d15d31468835d1b50c47cd311f4cc5b54116e26c46ca748c50cc48550792dd0d09920e65443ca30b347ca997b03c9412be5944c93547c9e95328ea194b2660a350d2328a29e978344b314e2c4ae8d717a1e51b04bcc91665294b1a62ec5b8b1464136b688f90750c9783ca3210ad486928a10a8d8d31b529)
(k 9 30 0x12f43461c3250d3ae52d2926663cb597707e2ac23d4726e1dc958298c39465ac3b9470d28789b90d54425e8692918c4d55f09793728c94a322c221a9a8a3a52a08b995225e9e87d99e29a22c25e639291352b459cb32641e4cf10a0c24ac8c8c52dc688b109d25e648568a70b12f26ccbb9712568f90d192504bb51451418ea28cf1c628c7d92b0d24fc5150f4d440c5704898e2ed5308b27c515410c541c87129232192638949852065945195e2445355105b93d2bd41031d992662f45494a28cd295532a33ca497150c274c50a98b71525290e8d8948979454348c92b2824d923041a36a19a731e27d292e68d98712255cbd99554cae96b0b62866288f956286bb89cabe5444d814a8d87529a32d2913e5dc42a3229e9f894a9615347ca3a064dc46432d352a699855ca79325249b93f26657c9a86799641c41d7743c31cfb0a18be2da458a9abe18c2489518a59ca8977136215410c70a9952ae8b6a820bd41c598af65413e43d0727433caf8bd2a640d6110731619ea59512c24f45795327e5585194e19e2a2ab8a1aee43d1b0b398b296838a593f5845949b0bb4f4aa846c9eada27c9fa8629c8f10f4cca68fb48c59451c99a6a8684e84ca0e43452d1b10aa28b684cd7546cb79292aa59431464d5f4349f9351352322e6248a12a2a5810a8d89953caa97309952ca8aa62e69b8a788c946a18a08c748c14ea791b19626ca592362c5348fa8a0558a153ca2aa648c52d332864782f8bd0ea2bcfb0b6a361765198b18e3ec4d899a1aca851494a664dcc5951312146a994d17348c5b51b27226abc84c9532d6b78b1176878152b9a6621e7d97b14e5aca094f10d64ca38bb27250c5cd1f23252c51ca69452aa6549e96b29e5051b5dc14f284c7156514c793f21e4a5074bcd7)))))
(br 103
(br 142
(br 125
(k 7 23 0xa785da9252cad862a8e44c9d937189294525710c098e5c4cc895a8a2b4b69512964eca493759c2dd5312b15355c4f9371665a85da5e32c5e4558a08b73a4c99814d432c44c9940c226a9a52245492d51b2562ae4c8732de0e6a98492ce4d49d89d8a14bcd28c690e0e6568a996e25ebd865a5215a2465b98e15a9b8318ab8ba32c3d88b12626c398638da18e488b6962156c68898b34dc31d7b3a4a913713516e6398d1265144289916a4a4d3)
(k 9 27 0x56ca398e0c530aa48b9abe8d97b0da5bc31d1314955c2b663a7e4a45ecb393f4ec18e9193b2f651d3513f1a64ed4513b0c946d3711b2a625651862a062fc419450a334c9493f10316eb38a690717946c568c52ac28cd711b11b28a8188327e31ca992b1353a43a4c911b2fc34c9b0c710a5b9160a618e15e9a90341c939470bb4dc31ca31062dc4d8a38b74ac294a28b713635c629512565251b0e9236988fa236ab8a28bb0c55242ed3516e1264da5e0529523a4648850da8d9292ae2c2315491262dc9f881a8a1529a996a78324b398e55c5d8b713241cc724e2ae34c49a6a3148191b1961260b31f56728c2ad9312b4ec28d8d2a431c4c99920644c659915ec20ecc8b603216e24b62146a885486388194946ca99511a64d44fcc52644492210a2a84d8638cb28e3e8b12ae2cc092639d23268d8bc8e94eca88751b4154588911a6315451232362eca994511b3242654708929441c9313f4ec46ca48b1132535030ab04c9228d97b2a42acd312b10631c4d8b117e5b8c1854a066591620e13228d1b27e54c2486913622420648b624d42a4e917632428c8d90a11b54d571a62febd8254ab2dca28c20649522f45293b2e235d8516218ea293f4a54109d90318e44c40ccb5e4959530a907748c658a394624c4ed7118e44c0bd532a22dc95a36146448658d711b40c9a94904a20c6990e1568c83151b2a6ab88991b4dc1f40eca89492463151b26a2849b8c72cc21c26a4892f10721d791961225585591b35c44d370932cc4489a85ba0e4bc8d94aa286393727e4bc34d494a4b5))
(br 151
(k 7 21 0x21a26e5149494a50ca32a25142a94d2e22dc9f8871221f6818934ec54c4da8e0a32a440caf3242bd3523241c918869492a66bc2399b15652c9f8a9a4629e6593b26a56ca18a184785da8a81a0e2ca46d1949c4ec8395313648c16e9d9f62ed0f09b85997a1665294d1773251b28e0e67d8599261269d84351b2d6324a097b28c54d431194d44f82ae54d6d46d2313b41cd7)
(k 9 26 0x29423d6f34e5eccc98132a3245898929a4ac398b0a6a047ab62b55308f26428c56956256838569a620e2b4b508f27e5ba2604d4ab2a42f4bb5845994727e3ecd70649462443492b10e5245853f16235caf9471131f654d6f11349c459d20d741c4d4a9a7281841d61226578a19394c4ab8898d116e878a08818b50c7ac2a9a4e2b6bc8a0ae22bc40d310d726c504122b697a282d68548d228257822b1228281893af25ad4909917a2bcb79f615e2ba519313244c5810b5a069d8a095d2a66889895d1ae3447da9a8d85347d96d29643c2a93115b5e42655d27a1f6575410c51364d53f0a99322f47503149915e4da860aa07528d5d2623e85183f0aa4c45694a132688a199216b156428a914d4ac988e91f61f62a96e0b3a82ad85284cb122daa0a964f45054341c2648396a89903236638af829a76246558692e25745f89b13b514a78b329654c2c25a8d110761450d4f2ba2924d8690a551450d6546c9f8166a9a36639371714342a68d8b327e48c9b9f627628e7d97f29259c9b8a32462bc8ca1e16641c8d9192ca26c2ec9190f2723a44c85a996236598308aa2bc2ed191361a441ca52f42cc791231f69f82ad2327c1f6658e943446d4535c26c48d0734c1329a8450bd1921a46b09f2945884c89b2b429432c7d8ab1629a90d29653c639520da28c3d88313627c308b115a514d1063952a08688d314a2f4a08fb0fc2f4638a31a21532ed4515e8d824c4194d0ba34c658b711e26c5698553c7d86914a344550519522aca516b1eca59a929a27d850a610ec08190fa6d4a18690c720e57c24c6d10d2ac6585b17649c5189f5942945515318e3a45994120eca85ba8a1435c49b1a642813e3e9650d25e87915a21a588b29a21622a5950a9a6a26a51adaae88c8a0a0e35ca18831462864f88c96e2c22a8c4962214294ab0a1162a282ccbd32c584d121a2b4b544d29)))
(br 100
(br 145
(k 9 26 0x6897e9387d0bf2dc9f852a8617e6282fceb1a2a485592a4c41d255a560992fc68aba14659857a6616628cd706b95e4ccc595340c44c5685b2961ec11e4596e5dc8d95f262574998498a32a621d1d2060c62dceb31c1d6458b71a27182943ea8231cbd8308d144c23c8b0a0a26da8af0a543c759310eb574bb0750aa0551162ac4ca6a3084f91b49c38c491132fc0eeb698a1464ed030a72066b8a1a6211b654a18c52544d49898e22605518cb995d1ae839472621a28d95f15a3a581087aba226c093315e1325183e9766644d52714e184b72741492bc81a4e3a41f4959d61d29a875aee31c4e8a30a341c4c95618a5d92b04955c598ad1a222c718c712721431ce91353ad6d0af07d46c758939ae3189a92709d40c550429321074d54115a2d6ab8d144c16549c9e8eb2ec5f8d71462b474aa215e28c45840ca4a369385d9c6103124c7474236a8a6220e46c31441c568e34d533226344310ad0a331cae8a71ae264688b6966146ba8951072c2628e3236a18da13a29c598a314a264a98b2a4e17e8e9290b70a529ce30e323a9984ac15c3991636aa5a2629c318e31765cca391b206638578b71c62a6a58bf24e18e8d8c50ad4ac5d9d60aa40c40caf13a31cd7093a361d674a6209535c5d86ba06ae8f211341c539330b32b481883a3a28c2dc5d92a57444d3105da0e628a193d1462549da3608e9565b49494d2aa52c308b6a7613c5ea0e12c8993114e55c46c4e93114e54cc50a350c599ae10735cb888e95e584c39410be43c688ad16e38d2f043a0e54c41caf1662ac719952622dc8e8a49352f69791b1169388182ad07176534a198e23623ca311d4bc4ed0f24e276688e318944c9888b294a9)
(br 148
(k 9 27 0x528a58ea26a176a699513252c9391b1963e85d92f434448518439a23084f95a55431ce905f0898eb24c57844c5f90731cab46415a8ca7e1a29d84788749c12668a5e11b25e4cc5787d23a17455a3249cb307d0c22845694128a1964c8722261128c93e2a62ca474bd30a5c434a9e9a23885d8438bd31c508ad13a074519950c70872f40947d1762fc4f9c9087174508ad47449cd107d2bc3457127a5b83a45e9d6ae82245d1a2294a28aa429a23893e24c588ab2322dca484923a5748682497a14a2e8428ea28a9988e8a64d41684106896e2a8759273a4534d714e1884c8748c212442887a8a0922a88796638c154a30eb51c31c5e9562265685e89346c17a838ea11b49ca2a5e19d5b456875a8a8c84594114e2bc8c874a8a8e8da28a3ac53d4321a0b593e31c51a6a28a2dc5daa614c2dd0d44c8e85789d14a15a4fa4e13e6b832d0d15a28c758869d241c8d91d4ec4fc9390d0b326631ca54bc7911b08799621a518c713b50ca511b18e8e8c284394a8385eccb1ae46c2acb31c697852883a264f857844d6506b4647d2dc22631c5f8bb1965dc53832c4135c6b29e9a832c6b88713e5049e91d18e54ca194a38d4704394a29c598b713e4fca591315e1f4bd91d49c35d5d1352b4a9)
(k 9 26 0x4bc732362365793f13540c718458a714a40c4985b20e28cbb0af0732553305babe4bc4394d13220e5298e10e0c552497a364dca993f13e2ccbd84512a2066b82bd1b2dc3e82acb31264bc9f89b8bf13e464a308b282a992b3ac1d24593f2f655c3e92f16c2362bca30529565f85196e1aea98518e617e9b83108a1f44a93f53c5ec51976045966b594128e4ec9794f05d91653d2b0cb40c2cc5692f18424a8a29e718e885797a15e818e30fa2547594527e115331892325ecaf9990b753c3b8a315a3a4839412da5242dd2f31c8505e845aaa4dd272324ac544ccaca4fca4865b0a29c146759132764aca08a717e13e285070a340c658790e922d350b31d64a88da8a13b3a449d1b196236978a313529c29d192ec1122b4a71163ac999c60d48ab1253510a132b38e311646cc71b53320e27c9d98d2f61ae9783903ea0e218838bd31a5ec4f92f2263d8ad04398e2bc8989f2dc2844d0a15544cc8d92715a4182baae15620e6392623654c979572765284982ba364bc598a116e2b4a30952c42946105196e4584a8b329c4bc2fd1b31450446cc707e29c4992f14128c4597612f2364ac9f932284498c6b160eea3855a7610a5b82caf622cab8a732ca9)))
(br 84
(k 8 19 0x14620e5b9562fc5bce912b51c2d4429ae17e4bd031320fa55c2dd2f1ac5b92f162264a39333a4214d713529c1c4bf122a98290489765684f8838c5176a6841c851141985b90e2069786294209b194ad31c16a8389b13e2fc3992915a3ec999a6a386116a2645d89113622c4bcfb24e28c538770ab2fc17897ac24eccb0a49222a6638d48a740c2fc53ace10331c8983f17ea78638ab29a2844889b0e29985b87128c35c5f8b72d43ec5d4b717e95a361d22ec838fb2261613a5350bb236978748a351c3a53313b34d37)
(k 9 30 0xea54c5d8e30b33a5271261f62ecb716b7244fd571276c43ec49266062124c70bf2661364fb022465789382496e29455c74933184b69714ac31c2b58940c25e2b630a4e26c49d032e2554a321428cb08a9b3255551022493a4654c59893176136a889394642a920a9a5231c1249b2923a41c85251b3529190a3485186b8449d69b8c71c62ac3a8691769a8758a389794627cb98b312f1d239825a6e4c85995655412c711732ec2ccaf0d66289485b94731ca98429561c69784a9761a432d8114d1c51909490a26e839a607124ca11292920ee6384a49909946c871291f43a8511031c44a45b9492264d4ab90317634d5312938c5585090728e9b848c388c726446d371c62ac538750fa24c591371654a519038a0e38c1c52f13218c5f88396e09941d1911b24c4655709931216e4398e2362ac639961b5184a4a5210e4a46547126e54c998fb6048913f25e4ec938fb17638c559230f6544b89612ce54c5b8948b3b128d824c992ce4cc718ab28265850a0655426549114264949665a831430a4649c538390fa4d42d4a113e2dc529192a22a89192f24e2ec5f8d31610a546ccb0d32b446d0709791248ca98d338c144c0a6e1c61cd3b041c568e30ae16c8d94d136c480d10a2ce5791219c698bf2ac2d6428a126a254388ad14a348998690930e44ca32232264a995714a24c998c70e6292518891f64f922073524b887115a604524a9a52141124e912a24c3a43118a46446c5a922534b1))))))))
(br 156
(br 96
(br 139
(br 137
(k 8 25 0x5899b2dc2dd5317d4a43eca59730da34818aae9b5262ac927232739ad30a738b72325ccbe93135a1f4688b99322a45d2c21452a6ac9a12c26a4988694f42ba628ea16e5150d1a548c2b25894d173235550b73524a8ae8acaaac482554d28aba88f9590559ce53c5f8cb23e5d4b0a8a1564c989071996798c74d4564a290d0e71629a9222c21366385793327a26559063ab2b986385a0ea4d4911a2173554450e32522a85555963431c4892a3a2568a6b3e55c565a92f429a919330722bc9e8c4a622ba3498505796e1a43ea1a15e2dd5514d0d26285ba8a2aa438c48ba28a4cd27073a8a52c998cfaaa31d35157086aba3ea5217d4d44c8af0aa52c7d9570ba4a491973584d5)
(k 9 26 0x59591434c49621b4558e335a2142dcd51422ca8286b5055f4194c48852064a8c49652441e4588fa1aa2c8589d20b31aaa68592864f46d9451894142350d2ba7445b852045414a904d8596259915d2be14255ce0953315590ea9882f49b0e358c5f96b20a4ac8d8fb2064ec12ccb26a2ec4a46a8ab0ba1a4b397d26a2c43b8af94f3cc2ac7194210ea49331434ed4509997a2c4988a2a0a4a49a9031965986585697673838c4797a1743f8bf1f611e4d4e70bb1f4b2882a8a29c2ccf30d313e2acd50bd135264ac90e26a594438aca8a688b293521a052828e24885f8b714e50c7d8652523547188f08a58c43a46938114d50ab3ec568a712a3124f855a9a5747387d0ea564498b731c55c53c9109914f2448d30a122ba88294d3ec245610a78d22f458aaa4a42343545528e4347d0818d521e55d4f14f4148c92307d3147702a91a0913548297519640c770e62ac598ad2529a8aa87dac2594d4ac61561435552926aac83548d1521aa628fb14d1aa2fc9594f46c2dcab1834343157508695231246b1a2ca126829552c65bc6a877122cb8d5a86156aca6215f4c4ba9492866145e8993424d4ac9192c24a533091a0a63829a9895257c5e9292862626a8d12322cd3d0f31222fc3f8b349caf))
(br 121
(br 104
(k 7 17 0x15925247d295354509f354918a944c2346a8fa24e518ac8d55f45349514d1aaba84a8c4a4e2dc54a7612321c8daaa2b210e8f96d31a55c9e95328e5349191959452c27d7d27e47c9795f2aa48c29c5f9aa276ac8a5a1a17a8c9574d446c898ab96e3a847d594cc2364989a9650a7514599321327384c8a336c534b2955174594a997a10a1322ecb094729aa289517a0e8948bd1545555113521a4882768f8b32655912912b1cc5749f1d4eb)
(br 83
(k 7 18 0x2cc8689b10d4144c52327a5742cc9e9ae17a8188f9234d426c86a520ba4d486aa6252ac8b74aca99371354ccb59312765244c4bca1a2f44351f2b210d54d2913748c2f53d16623e54c9192927a559d630a17a48d0519633eb285f2064ec978e30e355415632a8a20a20e55a6a2bc5151f13520e9489591b35527)
(k 9 27 0xaf1a4548a114d2c44ad2917eb682a8e89ae1ce75a6a26a4a48fb7a29a5d5a908d2524ac8c9362daae88d92b4f41228692b2524f44f95d4142ac4a4d7514156a2aa62362568f8aeabe40c9e9532762dca39054c44ac81ab22be63c8f91949c57caa8b15545d8b30c79534cd750ab6847191353447d4506b8bd68489a6a08c9622cd4d17c4ac5189b59444c574d73544bc2f51f39c2a42553521c2be5889e13521c73ade0fe434b6a7e0961624988fb7ac480ee4da9a5949a8871762345093b1c617c434931663489a84693b24c549312bc57cb791f26a2bcb709a93f2a65e8a2a2623e81ab211320e9a90d25e1d52909aa261d603e2e956514718d30bb32c5f5310a921c4d4d70e326c578958468738ee8f93120e5847194723246ca286924c4d4234bd11354cb711356426e6a8e71963ac9987597a0fe5589b15e2dc549452329385b4a94a54f1f44144ed4521a46c8f854c31a8a26ca490d5e44ccaf08d9224ecc391f0d2d689aa7e39c23e9aa262dac4823e9aaf25848d92b27e41486a520a95e42c2828bd435a91792525143a92318a28a1ac999274d4b28fa0d547ce8886a524cc8192323246c46c9b129594828585052cad489aa4e2e64148d90d514414af5ac1666b91327e254d19494f42a647d272e661c9f8db16b48d59036afa256828952ea5148385baa620a8c86aa2639c549031452569a93f23e1462a52910528a93835c912069e95953c2cc196b68e328a17c59a2627caf8bf1271133548295f12753ca293613e9998d09f9aa44c9399f21a46c4d53316d4a48289aa8a28a599ae073ab2cc87526a414a488faca26e5e85ea3626e4a4598169b63488d8be0fea285997e29228a9a8bd1351664ac5eab236c8c93e2a644c8f9452362ac7b09324646c8292a434eb57499)))
(br 115
(k 9 28 0x6388c8bb13138c9493b13148c5988d2bc9f95310549c464730a79232451f0e35742c44152710ea282648f09f51447c6d93727a5552915d26a24ca993d29a17ea29a213228c578ae0995ccab15d26e51447d291f420d2712b26a598979354cd6d2acb31b61dc6285d0aa624a78850ea49cd493711e2a64898325e4f42654d1a28c8265292ba5ac918a707d2acbe9532665e8a29532fe55cb793f1454aca78bd33e49c9d8a90d25649892f14f4a5050b692328a232af86316e50c9483528e4c9350cb2f44cd3d262639d614d2a27586911f49c5b47d12957c49cc518e50c48ca92fa2dca395315e7d89389ba46554ae93b40c29a81863a52055a9a2f585162284518352fa1146a863a8a314314a9264145574994f4aa8bc87324e23e75a6a1470454d4b393d4ccaf1290a32f48c853d1f17f1fc5785ea669a85593317418e2ad3511e3b8ae91a2ba5885b9320aca6a999372a670cc695709e31cb99312ba818719032da23c23cab0bd1744c8c528a9d8ae88f48c02a9a8c52ea26a5b9523e88c8c28752ea314992aa598468770ea21c488879c61464f88f97e40c6589a9522b415c4d4c72cc4d438cd52f42a49a88f9196257509a8ea3544c8852bc214a3a7a6884a4990ab354468b3133314988638c547c9384c95228e818b13ed13)
(br 109
(k 9 25 0x14d5b49895929e51447d3b0d72768d857a0a23626e919191ae2cceb071834a0a8d9370afa3654c5bb4286863d2321e4d89a98f2d69585886b9aa5149591b1d654d29065a7626c4a5352ca25462848a0a5d4434b289b26a9790727e5743143153b19f3129a88d91e4f41a55d28e133136b696320e54cc2943236948878b3414d70a690526aa795327a70c9f95d4ac1ae4fd3520a20ab295d46470ca3859a3634c558b72564148c9295142caae8d513643c8294d13f2444d5333869189d94523eac882847a365852915941483953286ae89f8f224654c3c91b4ac9793535a70c47d7512226a878aea322761a44d5294344ac54d2926a47c9792326e11eac88fa32998a693b1434a4c289506918a48cab951286829751234645152f1854fc47c9fa6abc88d88da8a5244893f2ea594ac943094a9a8f88fa6a2529b89b08546462d2f5aceb26429e9a9231324a49d94d16e1e4548890bd1d62a4c29290eb5948504c9d64ec48857194594244bd26a2dc698b31d40ca1d4eb27c2649a90d2325655316d1522b45e8ba2461549b13b2a646c9b91a17a4a8a787f26a254468891066a85692f26aa29a214d1a6878c52a21324a56d2861aa9593f0e657427eb994b1aa55c959433065749b098a1ec59531314144a5470989222bd23129057a46312988d32864a45b9454156310f1293549595312b4c4a48cb53c4ec98ab229a2aa9893f2ba5151f13b08d4c4b18c71a22648694f40cfb)
(br 106
(k 9 28 0x2ec1f43f8fa43c5f83f4d42ec9f09f5cc564ae9732649383e92b4cc4a44c8bf08a27c298d10725342915918e3489d9f6899770535594ecb993d18e524bb829206434af0930a2a6a3ecb9a766b85b8af1a28d85d81550f1622644ac6328a27c99a6a176a18d32a231434d271f640c8dada0d317652c538d734a514b09532fa40d3b21a10d4ec53a5649c9115721a4d8a593516e5f45f50313646c4d49395e4dc538fb2ac43c579530af46c7d89b57c2e61aea5a2649cad8ab17e2264d89f9f61f643c9b95f2ca524818c531c44cd30c746c28a898c710e48a8e4c4262638bb2a268462899a4e24e9e96513143c43cd70c51ae49c8710d17a3444f93d27e5b86b8d151443d351315642ec559031f65143f93147d2f12b2621f63493f142594ab89f10e18a638bd0bb43c49cd316e15eac95d252515051312661367d93d0c754cbc96b27e4d44c899a4e24e43cd10d15745ac9a8c79732ae6343d89396e2ec344bf1c6ae85190f1542f4910a6a3e55cfb0bf09f16e688e30d29d82a95e17a9e8a687d4c431c7daaa898638aab7a4ac47d5d12b4c467d3505941429c8925449c7d93d2ba534498d340c5b413eb6a061fca195121e1323ed9f0c72542bd3b149206bb89da4e54c2c53f0c744c5d86387d29a67c5fa6a2be5349d96325254c6390f236998b68ab94e43c4884d9322069997a2be59d3135d23)
(k 8 25 0x434eb26255c65859a364649184f8b731c27d2b0eb0c72f5530869362ca3145f88f1524bc53d1b16e21aab9353ac5889590e16e2a45f8d34ec162a299615212232cc38b74346395e15e236488c72f412224d0d16631c4f9ae1223aca11265dc5f96314661c62943346b285ea6655c5789fa761662092b12a4d45ba460d32f4514b712331c5f8cb166ac875893a8a2dc52d3b14628a6b84aa6a464918af5e4990cb0cb49cac8a30cb4c4598599561ae478c70d717a39897a662f52728632c2295f2662dc5997929e2c432d0d12943c4ed450bd46c4d51926226216291a5618e2ac869192362cc51aee24e4345e4ac89f48ca282e89346c4ed31232a99d60bd256349312bc13e5590d1664894e14515f2dcb29593ac26d3109896e578435312c45655719610d3aca293f4ec1d6508c72ae2bc9110d35cfb))))))
(br 84
(br 130
(br 112
(k 8 34 0x59cbf2cc9b95f27ea49b131a3ad23282594a79572762ec2cd4d1334c44fd470bf49c7381325f8a52de2ec5788f2cc8da2e1144f90f11b2465b89314223648c368a326653c8789f07a1fc559b61a645c870bf26e4fc6da0e4bc54c67d1b15319f46cfb25615c3e95d1562dc978ae94612b2868da1e23649c97a6e2362bc5f8d331a55c9ba9e2ae29a95a8229e8399e2ee0fe43c4d8e31264c8af2aa2845cd6511e33c2a6478c211e4cc9ba0e132132879462a638cb799f11e28c87899b0211e28c679555dc5250715355c7d0bbae6a784d88d82cd7348c5b8b5aca4c89315e284a7859946c489997715d33c3b0b993236c5194e27c4aca78b72c667453d732ca2668795720e978979530654f4ad93713e5949a95520e53d3f04fa66988c7a8207d26458c7b1424c44798f17e53c17c554850f623ca78af21d1712f1174ac5b8a339cc7)
(br 117
(k 9 29 0x37a11967c93b5246c948ae93605b8cb1f43312667d0d1bd5549e887b1a23649c5e99d2ae5549498d18d4345d54110a43c9e94a352295850739472666386394f46c5b8639c614746ccb15d2ec19686a7618a878a994f2566349f8bb27643d2f53457c9d95505b95330a314d2a364fc5da9a21a698695796f4d888db4629a9a98d06d8d22ea4ca3226a94b0229c46c9589313e33e5b8d325e7d8ba9412be34c9f95d1966349a9432aa1969392f27a1968c84ed1b53453ad617e2f45d8a118a5743e92b0bf256529431434ec285270ab3ec53a4617a21e718b59b62b42f52715e1045d89596e0fa63823c4d94927e3a69590730adeaee24e2945798533e24c459a90be4ed4114117641c9112b0bd38c8397929c2ec958bd27e23283b02246294fb21c4cc2dd1b12f24ca092714a2565788c8b707d49c6592f39c10a52a5217e5d8d311b36c5e43ea1e598a393b2924f4aa96525e2346d886a9a43d311a4478a515614a5f88732e284798919652f42b85f91a292d085296217e9385f9ce2365985ea5e26695893a1a25e36c36d1920e342a793f26649c39d0d14f4acae8c58ab2ae6cccf8a11b62c4998a548cc511b0e72c43150d3ec2f2538b12b62945592f17a0faae9760b14648d95d21a3cc979472ca55c57a8224649d290b32322ed430568c71569188d1f69884392f43d37179153266464d08391324289f0cb18ecf89b30a26e9f9071624d427a53498b026349f9651195e49ab4a4bc958bca521a546c95935176878af9230bb214fb08da9a5e49a8bd2aa4bc9497d30a196c6a9e2f23692728257445)
(br 155
(k 6 20 0x15f49c3695315321c5949b1b158cb395d029cbd54d2305ea4e4353327e524ab8c6a82594d093d4ac1c95509948c9794d12746c49d0d16b4fca492214a63886b0251c6d87d93318e39c57862a5e33cb393f29e9890f)
(k 9 33 0x5089308f2a68b94915f29656c9f92b28e5250f2ca0a62cc9b0c20ad2ea31d171963cc51ac622e2dc8b08b98e228a49560b319643d8916e31c62a5e1662c4a7095a2e4cc9185b9562ce4795e28e2be9790f4344cc7185996e13345ccb14629245c45a46a6814e91a922927daf224c6d87730a2acb794934638cb18678c71b638d8946c629430cf25e2acb796b2c663cc298132cab81d8cb4c4434f32a622e9a88da520989968bb1a28c9f88685e9491b68d8e72a64bd3320e14d23c658f34642bc8b97e1966985791b2d634cad96f2fa15e3688531a28c1c650c99b3e4bc6989b2c656c51aea2628785e941146638a694318e8c8a6aa64a52b53c634990c24d48d88b3023ec9485332c094ab1c138c5384690d2dc2957924617632cdb0fb0b42ac388a698a348588c512445c51c8511422ec697e0af45c249290bf48c8d89314e43ca98b70f42c4628bf2362eca30bf13e45c5589311a3ec538ad16214a6d8bb2443023896534a5e850d6b17d26a528670af28215eaa9650f445c99a9a22e988451f6b1832c8d90d2525e4c4871694534852ca29c4f8bd0fb08a4d4469231762f44895e3e839cc5061252294bd0d243821c690e21f487817e4c9332bc4f8a30fa15e388a72823ec91196114948da15a69a765742f411647a0e46417aa9ace14eb28e713632c0a31562ec8397aa998514a4ecb38b71968d8651f62bc19e8d94f10e3cc4655d1ce27c9d90716e9583ed234fc0fa5e92b4cc5d495a6a24650c5998f2c63ec658d31534ccdea2e24632d310e70a532c5e9a917958c9d85995e4d4c2858cbf17639c52922352aea1a0a563ca19ab2760fc188412e659c738a115e1a4cf8de90a21ac693d2ca4fd2909b11527))))
(br 112
(br 154
(k 9 22 0x22e43c35c2cc519c61d6838ba8bf2b42b4451234ed9f0e320e35c5192b1a681863ade15aa98a9a264a42fc1265e89f10e568c71ae2ec31d410fa3ec2643e99e142264450ad0772fc951b4de8298b74cc8ba1e1a41b47d87761c3a48b81a30e38c251131f63f838d17254ad8d72060d14a5071175d4a692f51c17a839552821f694836a2e40cde89149c296899331750bca69a51f64bc958d2a462ccab0d58c71751dcaf95524e3ec3f37a8f88f9611c62dc47c99ac633c0bd2f17e2b42ad270ab2cc4cc344718bf31c4f89145c47d0f14b24e43d530830db22c578a71262cc50a5221e49c15d2915614144cc709545c871072aa266879b52525f445a9a13218ed28831f62565b9531e62b444d0f1c63ac689271a61165d88a358958bb93b1ce879792c22ac9f8d731e21e9982fce31569188b95355c35a56815162094459550fa17e799992c22dc34a520a339cc791713235d2704a96e5044387741d1314234c3395f1e6534878db0f648ca084b22e0f46b89315a29c2c8bf2f55d)
(br 170
(k 8 26 0x57c7d96e5dc878698c748c9d8a310f22e57d5324e14639889966226748f3063a2e4ec7d98d24e48d2f05198e9b8639174c4468b10c735c4ec8385d08f2dcbf0698e312f43c519761fc24644cbb2ea1743f8b08348ba1dca708b0f44a5732f444c479ae11758cbf08b5340bb5752323e594a692f4dc07e5d92f20e45c8f9290fe4dc5f9a22c22dcaf1171535747488ba5e1b651891a0616e89847a3e5345747731c21c2e94d1362c6899267192f0825348f9030a626c6b8bd0ee23447cf30d344c4888794611e578b59d21b62be5ba0e2522f5271172fc36d371ac2ec6387d05e53431c454c48505225e07f344c70471a2148818fa1e47993b123634254db252214939131334c434517025234418b106122e5d83e9ae08f0fcbd0ad9a245c5d89b09a1e44a8d727e1fcbf05ea2e43c2dcd117640c938d711e21e45c9b97e16e31d1f1aca5)
(br 158
(k 8 26 0x4529657cbe8a715624c9b94d1f626245cc714e194d0aea0a348c7b0284c75f5a531a23622e3d99e6b49581e88a24693891a2626629c229ae234a68469a62ca5f92a39c48c21c5f4b345c5f5ad2de11446d4d0da9532be55ca794329ab393f2624ad890bd49c48dbd1890f2c68a69233128983c91a3129784789a1ce2f45d8bf1a258cde92f24e57ca993729a1f689aca5282545357528e5dc688a6b1a1b52361431c8d8bf41c0b42dc4515624cb1937166234c2aba1176943695330a41ca78e71f6624508a71a257529)
(br 182
(k 8 28 0x818fb214538a11ce594af93125e1792d653ca08e70a359ca48613026157540c46d651b54ac4fd2911b1154d0ca14d5057f14e284c7068a9a56829aa088b46c28242a464cc5397a18e53c7d9471324c4998d115a4bc116a79332f50f0a486898e4288da9e292998bb2563a4989292bc46c5bc8d9ab1b624c6990a184c584c91a27e9493347c4bd2336a27c49b623cc2fe6ac51a9a718329b62feba8450c760448cad0c72bc4bcab27618e6b810ad898113b0b54d33c2ea328ba94a62cd898514e5e843d6535aa48a793328e94979332585a501f4ba9a2529622465f8ba8313022ecb312329ebe917)
(k 9 26 0x504b789916e51c718c714146c5257f2a64c427641c979372ca44ccf16e246ab8eb1a64c434d1f2662ae2ccd706043f266345752820d68997712f51c959652626392a23e1e6206a0a36a78688a09471a2624798ad1ce19e4fd2f0c72464fc568e723e89aea2ec9584517a1a8c6a5226e38c4196e57a4612a6799d3445e52f0c726c46c8f1a62364bcd71674ac264b382596e8f9311231c63cc739970c751c988fa256256b58f325e4c431d1f6945686791629e46c3f97a10610663a5216e23e33c9934a22c2dd1331223e6885b95a236a39315942366889116f47c948ab0a64dc20d131ae2823e9312ec5253321446ca985e58148cc59772624bc46d292924fd5f1b308f87ed29d50655e43448513b59431d130fa0ab47c6b16510a0fd4116b0c747c4dd415d46743c98711f1fc44d072461852911351c62c89a9e34a979310adaa663c9d96716e2ec5e833ca322c59ceb12f4ac2645d95f26eb288193b2d6d8857cc48b340c958bd35265c8f95b33a6c5410831a248a362569994a0d2a52459491732a64ad3b0a548c19eb592a4c4978a493f29e2dc4bcc70c21f4989235e499a1e16529e879b528658c989271290ee5052b1564cc2be23cbd5d456cd1066565504a194926648cc593130a55c5394f1ce63855cb9a464c4939651414ac3c91b1d23cc3ccbb1654ec595ad12b1a29486895a16e5f85d91a0b71f4bd44c46c5e8a71f650cb18c72666d83ec21d2b2865245f85bac6236a3aca1dd1701f51b2f48b94334a6d48789329217a9dac224661457d4d08f24c948cf15a34448cbf1b62350706905b923504a793324c3447b0870bc9b88990f114b08918ee51c45d491ae0725f86392355c15646c6d923214a487b126114f3068a2646c8b8d32c21146b8774ec17e33c692b4468688bf1651b624c698d258845cc71461dc8d88ba8e55c558f32764dc3cd851ae234a10afa3645cb32555d)))))
(br 121
(br 154
(k 8 18 0x113624b5b12264a0aea0923688fa664648b9564ec44c44c2fd7525e24c598bb19655ca515e7187190706d1c68c957286a382eacfa321b49d9132461cc8bac211f694538990fa45c89a5223e45cd891303f23275b7a23e504368412664bc3489115e4a4504aa94b12289a1a2950d1d640c958d29060f444d4b12941cbe85fabe4bc265190a326655841a2e0da2445297549c49ce31ac44c91b52464a08d49322fa9392b22e21cb19564ec5552908a1ae0a32ac7d1ce344678bf1961a46293b5b43ac8ca6625248d570bd38d5d)
(br 186
(k 8 32 0x53454ca68b717e32c4492f1267583531226ea79272a60ac8986114ed48a7b0245c0af3ac7d22e284c08db3144dc2d14f4bc499632f43ac410a714d3ad3107d0213157d17d262aa818cbd28c35c36d4f5b40e4328850c24884ad4d05ea9a459630c229a898cf14f4c453b860ca3ac71891254052a6b1a1d6688194bd1c62dc958d10c254c839191532148b9274cc35ca791f12238c1d6524b69872a638d4d2f42f4b711345c538d104749c5f89896621c5d04583911b1a46d86107d624bc98514f4fd4d0a9a9a32d1706926249ce312b22e38cbe95324e588bf032a9a6894a14717a47c89a9a62453c9996325e33c518932141a55d0c229c68889a2e4c50d16d0ca664b28a6ade5e4b09532ba21c599372fa2dc4a83e95d0cadea8209b8873ac898db1265e4a79d505a2545245f4bd6a55d2c670c9985d1666345798112229499)
(br 170
(k 8 19 0xb13ac2c435c250a527e75b4a5f4a68fe2caa99732da38cab90d6343452915724e14a91886a5229c315172261b89489217e2a64354d0d1254308a72525188b973292434538634a51121c4519a1052624a79810f40e2b2b7a5e8ab8eb0bd1d6a788d25222e3582fd1718a3f845c8694a6041494d3440d22e94e428458b2a2e9885b92316236c4a57d236236a495312745d330dea1a45c9f9852a655c588955040d72156d12a24c6d9a11625f498aba23619f46c691c643417a918b3196284718fa6246888d16d4a44ec951264c46d)
(k 9 33 0x114194ab8d7057d4f2948b07d34d4d0b122624838d5745c719162cc6b8d326e4ecb791b14654c6783910a19e309790fa48844ca9aca6880ca5891b14ab28bf3ac1dc6b8d108653822c6b8d22c45d2660a991e1f5a92640eb0eb1255d0c260453517594538452ae0b41d626e2465aceb15d44cb19836a449ca314a61d653223294f266244bd0a79172ae54cd2834aba29c4c8d09465e80536a4cc6d82d0824c44c449ca983eade4ec2caa493b46d5d06509444d3718d60416846d4d34a33c450248996a4c082d2f426e9887a2622e9621626949106922e528a13146d407f44da93062369d92730eb297712250ca7979312a0829ec494a26eaea525840945945e907206329892823520fa2f4124995742282d14d10448d0720636c52858b022baa085d142628162678b715e34475b4a174938992824a827cc52449485e92945c48c8bb6abe8a689887185a46c468850c51734a59134e3a5a50e36b4ea8a68921742141a5d114e69cbd3321c64a4528773a2244759271462fc594b1194162a688527e4a4c09ad332da846b122cab785188d252244a39331620f471a826f4c69610c6b8a36c99142162beada16d18913b344d0919294628c696207248862a665754d15d2064fc478e326e5849497d2a6a081056d129294c09a11a63148c8b159423527129014574489272a6174de9292ca0f42d0411962c4990a52f453b0a0a50a55356d1224cc5354b14d2f44a4b709134c9b9613020b45381a2758d72624ec418948bd26e684bca9e2be998b5a2e264b098d16d50ca50ca525a517913b17aa098a1293426d4489170ba614468a7282194255f43149508d96b02a2dcde85d0949496218a1e8988695750d00fabe95f03ab2850449066d48db126066cb83ea7617aa183eb1217ad28588bd38c468b35745944dcb5801a8e588db2c26141698a2849485055d2626b4beada30a2e8b688a2446d))))
(br 115
(k 9 28 0x2649113d252b686d24e23eae8898b130643c8b92f2f22b49487115ede82f4991620fd811172ba9d827624689b7a2cd5d0820fc2e88d1225e45d56d29e614578a090d0faaa8ad3024f4092434d295d2f4569473424ecc088b1a26d4c284651313654c5990d0c716e2bc7193b0ca36ca78b30a451c931655749903f55423448d4715a4ec69534574574d496d22ea09b530a234488ad31238c9e90d49c2ac26d472a636c5b8c0aca1f4978ad2aa2f434a52428214a69320a45683d00a504be98d2ba2f46047d2aa1a45888a189434ab9330558fa948c71c616d0d4731290fc2c40fa3291a15c498538961c45986144c638eb1f620c5987911a29c6890e0fa2e889b0214e1c61947d2321042900d4413ac3f11923e43c6390d072489461d624e65a5e1d65746904d2ea6a4464eb24e0fc1498533e5b85b55d24e7482f44888d24e3295e0912f44695a18e2dc2ac9f996344454d40912649384b0ba434aa9d624ea3843ceb21a979810cb29a4bcaaa7608a2ba5b448953162a6848aca6f4c095544c578ae92726e554c08910ba7484f89121a54d3531455445c9995d2be2b4a998916e32d4d1c62fc6390d4c4256c49a118a2ac7593f2be50ca78a6a1e4cc9b92f1b546422663a3e18e38d17117232be871a4e29a24eb29891d69e86d94d27610e558cb4d417e7595b0fe3ec1e96315e49c38d1710f3126d48f0e340c53ca69562329b89b9271174ed1f030a826387e13d2668992f24e5f4a0a8e2aa30aa695f2862f4a39172fa3149393534a8688b9a72a624429a8b92734e4cca1b42196458611a526654c691f629ac6897b124fc53c6396e21a4cca34c4a5)
(br 109
(k 9 26 0x655b45e8e338d4f342344638b713e4a483989694af88526e528d30a50af43c2bcb08c745c8f834a1294a1682f4a505e95e20d4f2fa34c2e8b111a48846d652fac08be98a20691aaa15f2868d8fb5d451c29423e1e8719762f5a54ec5695318e18ebaa6a22e53445d294f45340c553c7192b15e6254d0b719456832a7ad29bd1895d44cd790c21754f469067a7a7d8a74c41a49784c92930a578a320e4d8b39430d218e9aa320bd2fa2c56d0856245f4a513d14e3ec9bace4fc6243591b4a44a44f49957ca08b79372528f84dd231622650314d34a51c9192f2ea246af86127a8385551b20647ca094750c25ea694121e5ac45933162246b2a3220e18ea78652de43c5d4251894a4b0853a321326946b18915665812a8e9a853d4d4c4d704681964c92251cd70d29a8879f646c2c49b8489325384d4af21c35c4ca522528b8d10d74f44d5410d726c988da047d351a4be93723623cc49852aa2144a96535c9586ba5253413658a6245d5d063832962b6820a6a4fc314610d14bce088fafe11b5b48d0c72f448cb6a1e54c2ce4c8638be18a5e8428665f4508a6a1e5542f48b11a2ec5389a9a22549113526e4cc91a56122314c086d12a34c5b89a962122569733428c868a7a02d2ad5d0450c71569a88797a5048382f56547cbf8228951842cc4890f2369793d1a453405ab6a6a6f4ae9550692152911b02d47c2649a89331c9493b10f2145b8bb107133224bd0c51a247d8d2943142c5334c4eb)
(br 103
(k 9 31 0x256a68a6aca3eca09350264b728e0822e84297a31c588692a6899572767441f4d70b28b11f44d8af0d261456b7a0b442b0a28ed293f2962ec458fb28646c44d3d2ee60443495a9e07a9a86b90f32c0f442a761ae0f55710f0fca54a453434a0fd2926e50ca99032ca52b1a0bd4f4a69222368c8b990329254c9d91926e1f4589412fa4d5270d72864ec8789b23610f4d5131293ec4a4691a26146d057a3652c598fb2562c4a0895a6a41c50aea0da11e2fc5989b2c614a215130d22542ad272644d4b28bd18e4dc7d13b11e4585952722658c94a7a1664ec9489ea4e6886b99f5d413f5351324e22c9da8e276568578c725e23c4d95714a4ecc68b13ec16d264d72c654c938c71f68da461322462828995329e4348c86b17a0fe2cc518c72268d88b1a6a6891a6a49c7d98a23635c9a893a3243c63824c990bb2f4508c6a763447da261074d4348b68b144c4d4bd4a444d4f04dcbd23643c638ad1424a52329a32c6a49308a55cbb94f26d5d052a3643c918ababa9885cc3bb3e32c26cc705b8b20d6214148c531c1fce90f60a531ca99220d651c8f13532c16eb29352b44a424642929352cf82d1222829a89506b2945887a898a6848a265249e8a6929694b2b1a13531cc69655740a55d4a497d1fc6284507f4d41796349c254428930ba2345986908a17a9e8388c70b431cc5044c994d4508c50d22c45e9223689a90d2ba2146299f4ec2e68688f136ab8a692b1a6244a9a1e2fa2da244879a72ae54c55c8f0b731c69a9a162ae93f4c517)
(k 8 26 0x13510a17e3f8a9a82302948ab962899550cb594a98b111a27c3d88b1c62ec4198d0e33451307e4ec1fd1b07f2fc5994a0cb1a69d857a6a87889889a6a282ba95d4cc08559431d5f294c48d34c43445789898e34c5092a0450c72645698d162898a111a4eccf95d17634c2bd0f21c4cc5f93b27a21c505752ca938958bf0a51222069a90d2664a4710ab276398a713d1140e66585297648d4d0a70ab4ed630b1a4e194578a71f42b45b91b21c2bc9318e0712944cd550876342293d15a5742ac9490a246a68488662841fc650da31c879c621a698294698bf49c49c6515a27c3888731224c24eaa97513e24c868c52824294d34a4d88684294d21a5d4a531210aae842b021b452c8c8cb24621d350a98bf21a4c941302574c4aae16eaa858d331572dc918508a531c214a39351fc4cd8d0da196ae835aaa348434bf1962ac4788724411e6590d3144d46a46910a244ad0ab18e34eb69811622b4e944cbd)))))))
(br 72
(br 117
(br 130
(k 8 26 0x15b4dca99430bd6251b1c20ee9a8e71374bc5588da4e2368391912b2c451cd30a50c54654d15327e39cab85ea7628e9393508da9e1f4a695526a86893ab2a08af89598a2fd0f06925631ca111b24e39c9788f2322fcad11926e24c9d90f2be49ca71272ec435312462362bc5587997e50c22d232762469f93512329c1f4e710d5045d82fcb30b33151907197a6982648730a534708e714e2ec6293543c2328d8af2b226c9f9431764d4a085e94a2b4db0ad2364dcaf9470a53846d90d1ce6384ec9926e18e9f89a96654ca789517697ad617e2924c9a517d2b218ca790759c2a69b941292309430c74644992f1361b62d88ca56141465350ab34c4dc958ab17e8689590d49c2f49f05b15e1c49391911e3147d0a4a1a39c6389f29c2c448ca553418e8c8c515f46c6d8d324e4c4ac966998738958ab13e63857a3634cfb)
(k 9 30 0x2aa31d1b15a29a6284c90713e2bc2a9472662b53508f2c44d85e9a6236598638b295a23e62a320bd22d0f0b31a650c959a52ca48c4f85ea1e26c8c89915a4d4d10d12ec2cc8d94e26e48d3d0519a22b44c8a52c238c368752ea22c4a85d8af31444c9393b2462b4bd0d129c3449d9a617a5588991f2cc38c8f97e0b154c568254ab2fc2b4d30732f4689bd0aa9a816623ca52645042bd1941c26435a6a3a4c70aba26a38748b2a5e9e86283087d2f45348b2ca4ec7d8a69a2282598bf46ce10c526a05747ca18af1364dc539461ec4793118e8683451b16636cd298511a17e8c8c50bd2949d9591755049885349b94146d330bf48c4650724e18a0b432a3e07727a1848394f534a993125e9f85794109f344659334ac4641845240fd1f2f4ab0ca3442aa6a1c21a29a94e1962fc5d87d0afb3e5cca3899a36396a088b08b2944cd852f447d5914223e504d10a6a3658858a6226e53a1a0baa6a8697315e2143288694a2829b8b124e4649192f11b51c479891c259455887264f3295752bc7089b14e5bc5193728e4cc4352710d2c4434652ca26a28c57965534aa9310a748c4348f16d464508468990f35349993128e49c919192ca21a9a9553140fe4c93515e464434bd36c1475049997a5583e862a8236c5397617a8784ec1ac5fa3e4ad0d2ca464cb08f9190d651c998e128655455a8248c628a126214a9a98e1272cc2aca7a3e5552f08b1332f4294cb1761545389910a3444790f2b4e7))
(br 105
(k 9 26 0x14d149414e093b2a628447c31d4926e54cd50db6b48b933354254b10521e4354568d22920e8cf1424f48197948c2928b8a127e32c8193d51c15a8b8a723e6b46298d04a8d2559790522843111721e16282b3214e28445cab1642fa6a8b13124ec2a93d1494148791a11729240cdb43420a86ab29882b45e84f94526251c9180a90e63cd50854fd171a24dc5051905f38c48d070bd23c2f50d07451735441c8f08bb1a86891baa17a2869185ea2e246ea8cf18d2cc2f5735d42b54511751c5ad3f1754d5050f347d270d503f28aa38bf23e3a465851d1748c28a8ba562469f88bab223448d410d50bb33c5f85e9660d52c45590e2060aa5e93e0ad3551f1b128a28c559334ec5d42a8ca1562ec5985699e91a6a04f97a33c5d85e8aa2cc3986b4d4918b20a145c354bb1f62c4998c51666d4989735542f4284ac89191240c519aa2642ca7a22e868d144c24617e828db19e21438a621646389926a3445e9261e61265e8952764c48f879a462845190d0f331a2849a8a32664c49d94514e264ab1762cc878c72266b81e82565f8db2c445cb35141f49914921e44c9d8931aa4cd4d1490744285598e12a8f96d06a905524a697928247c818db18e56565059a9231d3d06d962aa8558bf09927c5911f09345ca1056a8a16b524d52aa6b4428f3142504bb0b104595a3a47da8a1d43e85692a504999750ae0aa4f9071e617e194990d515a538a49462ac2aca9857146264999661aa5086a98e9a89d856a6a1545d88f1b53125cca39e648c838a312a17e42851aaa6888f86aa2e0d547c95a9a48c344ad23214628e838d51752b5352f4e1)
(br 99
(br 112
(k 9 32 0x2f4479171d20b26a8990fa2eaa684c94a6d4504c487509a2ecd10d51942846d1415149a85e9a52b2919a32be54c54d410da2464289197626a9586891f5ad9f1d225647cd5083a56da83a9372b635c83a5e206344ba8bf0b347c74aaa2844ac559191411762858923e1ce68a2611326e50d9f25e2846892b594264898a136a41c8ca7a26e47c59a8a0f61ce6885f932514da8bd26e878978bc96b2863445992b624a705149eb3e344a58bb09a0ec508952cc478d52c68b933059a461a44f8bf14e354509650bf43c6151f12f41c5e891a66116264e70d51760b2a68991a2a08459d21b43a44ca2e0a51762fd4115629d455cc3f133099464689412863a4978579c625eb2850aea2fc4d4418a136c9e81788745c2ad4551c4dc4d5072262f45096b1191565d4429452be36d332aa1331668ca5e25e8f88991f22c4d4a71333a49e8598bd45c6b1851ad091a9a6a8bd14217ad097d33a47d7537a14d4bc3a91f2fa6885e8da2eada9450a559414a5986d9763144bd1f1462bc348bd0eaa083d81d90e5cc748852c68ba3609948c6d89f1c62ec5989a94a18aab8e720e1354cc598a528458cbea322662665092a1ce4cc7d06d95e2fc4d50f2ae39c294e30faa78508b314a1f45da5e13748c6a89f0c54644994e29a614ac9552ca1b49a89a98aa0839c5793d2648d8d545d05)
(br 107
(k 7 20 0x9a89b8e6b098a6d8af8c617a8393d48c0fc470fb0c50fd0f14126c3ed470d6246595310598c548c539414143150d1970a336c4d9032a68d8414a517e14c3e88b1361745d8a116615e22c8f8bb13e5e8e214141c9e90f29e5149894750c89859d0526247caf95618a18a309991762144590527a0529b69a9032362149ea9e0c4369490a514f4146296529a214c397a17a3e88294e1b64f8cf90528e44c9991b27a0c43694951519)
(k 9 24 0xa39aa5051b21a428fb26e4cc73845ca190a9588b93d6942550f1474d48389e8cf10a8c86d88c90a45c558c51f638d0509bafa5b4bc8cb1c636caa8fb15f4f4ac84da1a20a564711b411726d6d14a57c8c897a5659c7387da1a38c4f54311756432c6da6a51c83aea29e2b49590f13532c4a88511723c565070a098a8d88d871a5eb9836d3522436c659070b212a828e72e646d190e70612ccd1034a2e15c7389920e27cb9a861170e61d8459124dc7393321e25eb984715624c3195935545059c5688b92f28224c999b653c389735142ccd121a0fe196738d60d6b194a6243a8a32362f51f2460528d2628ac90543446c7f10d5b457d890a22b45589b0da6295e348a71762b45584b13e0951a4a50ab064314090a224c5cc45c691fc2946310d5b42543f9ad6244355907389b1762ac9195723e624a68d2148559d2156294593541f618c3147b48c1b60ecd51764fc5fa2e246288b315a10d57cab14f1f618c288ab39c17e9196551c29e6a99e1aa499435253105d8679f629a4d88b0c607e5e93148c2b48c83f18a1ac8d90e1353554703f85799e51d352ac26c31887554868314bb27a2b4679352862cc4d47112618c7486a9960ea284a993d1162542c8bd2ac1265e8cb1c68ca2e19e54c989430d646c2645f8ad51c3889b232564b9a8a18a32c0e50d13628c47c6b1d2232568ac8264c55cc348e95149884d91735451d431435543368c91754c1dc7d8a32a650d23117085465890ba94a17a8c8d113e2841c8559170a23f8c507f5640d46d1d208b2ac678af20650c4182912628cd50c612628c751595153539d13)))
(br 93
(br 162
(k 9 30 0xe70c52947188339c5f86b2362ac2e91610a6d88f13533c2c47d2920a53cc9512f26a6b8a79420b149c8c936282899311352b432c798850f638c2c462845ab24383b8c21e65f9410cb49c2b815ca533c3e83ba261624d85f89b18a2342c94d0da4353113e2b247a2e10d232738589e635c5304699e314868e912a524fb0208db0db2b436c348721ce5f83998a10a8d86109aaf22894a4c46b88f136538a09a209536c9a87d8c540c294468e719e35cb39596643ed0f0951b4a4818ca52824f88d95614c3e8a496212a569310798c546c8b13626a5047da260a725638ca188b2942791f05b2fc8988d96233c4796313e11f1f629d3510a58c5515626a47cc28fb11e56858a9224e4d82c847c3b05234a628b856527344d508522e22e9388388f15a11c8b26222e6a8ac8d523422c9b0d51f42864da921aa6b89d8e72324d5410d73ec4d50d4142b46293b23e069342568a118a27c6aa2e0121c92f0933ec0a5590f329ca68a50818a1a2e6a8ada3215cac8c511f22e798588ca35d350c5045a2e1a4319aa36c5586aa561b4a485f83c94e1943591927c0e45320a28459822d171aa3d88f1642fc6289f26a2cc049590da26c2988f1e64141b4b150427c1c89b08f36c498530f62cc8c91b15a6883cd1f13529c878b33a4e1)
(br 54
(k 9 35 0x1564dc47c4d4c513548cb28d10c66a8155350c23ecb18a21aaac8154d515626aa79371c65889b2bd352362fc4f9610ca20c598a12a64dc7188f1352365e9a92b23a456807eaa91b35456a462ac8f86a9e633d2709193b14e38d271e62ac9589319e36c8d94611f354678932b238c9b93b55c13e5891718a36c5e8a12a62cc358a33842ad1909b41c08b1f670834a2e1ec4a8cb1661c4519074d46888f13646c719372b64650f0d527646c5392f13536c599ae1550cf40c578cb27647c2f43e88b1428b90f4d44283598a07e3cc6291b15a54d6502d9891364dcd51c25e4b98951422b47da460fb4d5591a289850d1b226564738aa8aa1ac938d719f4d450a1a0d21ec3e97915624c589231f62853108b97a10a688fb14e194b2a7a26e156538e316636c4984f8934c49a8e102a3ec45c5e8db2d62cd6308518c22cb113b14c4c458a1a13722c7b0c556449c434a73cc24e459ae1622f46287b1264d4798fa256434a315911738486a8226e8382bd2713e45d1909d9c222e988d743d05)
(br 66
(k 8 23 0x11713e22e708b312636d550f32541c2aa8db3448b8e11ae255991363a434931594da8651560c68b8aa6891e1dcbd07d1443849316420ca692a2240e48b8d126c7483d8d236c559aa159534558933ec384ad1422aa26c4989f0aa194358b31563a42f4692622845d08b8e135a2ac371ae2f42f4678f320e2ac6a8db18434919117584a50371272f4b58348bd1847991915a2846d85305ea4e68a7a0870d11b55345713e14255820d173545908da2e504690691cc13ea68ca46838468a5e294385031ae1c2348b315525434470ab22ac7991929c117294504392bc6b92f1362828993124e28236c5e8d122e44c98ab234236cac8ac97a4c4c51d286848cd51ae36ca08fb2b224c4348d10d1ae52850a9226c56845d272f445d190ad38505)
(br 42
(br 198
(k 7 18 0x4f4459510e2179355851911f48c88b83e97a628a6893262a49b514e24e688a48ea97ac48384592a26244d9192ee57c588890d21f5410bd34a614950a3053d172f48f1a22069b93123e32c899071d26d473aaa08b1c65e9590e3254798a314e41c8c8db1ae38498a0a155564589415b439c2950507b3ccbc82f0a51444d8258392f4314a09b622e498498a51c50d)
(br 210
(k 8 33 0x1350c22f4b08592a25642f88730a4147d89b0fb27c3188b94a6a8b307736c4a8a791720a29a5e8db23c4d43e86a97a13e6298b14a14a828b30e225441487a6e4581a4d51422b42354929c2922347d0d529ca30bd0c2b689b8294f428c5390f11636d7904b2465f43188d23236cb689526e26a879a21234dd5511720a22e658a715a2c45b4d51231f4518fb2f210e689c60ad45cad9052fa5845096d18a1aae093d2aa6145999d1ae4641648f0d50b638c6d88d0c6184388a12f445c9510512a3853708f1b62981c8d51f421cc29190a63cc5193727a2ccb695511a2544794e26a68b620798a713e9a85311718c564db15922c3087d2da6a82c98a4f44a8d11943ec45943262414bc9631b626c4391324c0e42f5d12f222c7d8951a22950d)
(k 9 36 0x25e47c5f4d50e938436c679ae41cac8ad26248c45d0506aa6a958719371aa4d41950313547c2f48291743483891a264c55710546445c13d0519e3cc6a84145ea82868d104f624899192623851b1591c218545d0510d63c434d523215e35d3512f4dc3897943c354688954f4af9af37a7147099136a54cb09732fa2348c93723638cce8b36c4a098514955445ca508b26a40c97869164384a118a1356c50509d8d711e3cc89a822850d0a522e194348e911e1442989f1621f4918a11f62b4951071b657c2b88b18a35449c3554141445d351174349b97a22e4d4294d515a53844cb6b62434d102f4d525e8b8651e6164da89520a6147d8d89a29e8434a516221a6a835d550d5504bd232232555170bd22e23d2308694a2c46aaf224e25e709a221a328a7a92232538aa9f61c2069354bd4f44346792a21a29e7091714e3ec328a09aa628c0843a762be7d93129a29c6ba0a12b49c9d8d7117384bc8b31e62b69199d2aa256a6886aa61468285699b1f648ca89532aa8987120e2f2749194d59f09db0a554b08e314e53c57d170a69aa82891a0e20a8c83ece122e8986da7a2aa624d1117434504868690a64649e95522e498a7857a2e5545bd231174ec3ed53142344839052329aaae29e12b3547da6a25e8b88b92a4642922553b2324358515531445d3d06aa2e9193111b1aa82870a26189384d143dd5)))
(k 9 30 0x5e84d43f04b2b4d50d60ad3550530a3140d24795b1f6594bc96d0ca53c898d15845349b11316b1f670a6e15a414e30d555435421e1f8d148c950538726b8258d71c29e89aa1a1f62466a87b1425e4a78954c40c211a348c52e64c4d51351646591930a4f45e83495638c4c50d0a71463590709f21e4bcd185f2f253c6b8bf0ab6247b0a34143ccbc8e22b4a510514a254629312aa4d44c4d511950c1e6528e218c838a311f14c354d71a26d81f445aaa4f44dca68e11960fcd515a1168284483915a53c5081d09a2945b06a2ca8c8c50d51264642548b06a414530ad12a3c8a79d209a31482852116505790a511a414a712f22e3a4568713ec45c6a83ca0a1aab69511b63cc504711d23150d08f0a790d2e64153b14e1745585f3543148b20e0e25086a9f617a658e916416415e6a8fa1aa2e84d15a464389a211925418ca50e2314468828b2384b68d115a4f46544c9795f0e749c5593d11b5546b8a6ae626c8c85e99938422c3f0a61a453870a922c42945050d17a6a88b870aaa4684f8fa0e11561a48391f11a5e43892b34a534a52321f458b121aa328438db17a6886a95a06a8c60e48687d5f4294470a307ea088da9a1ac5687123226c952621a212a529590d2614388ab1623cc6792b29236c6b8a115a3845e87d26226c38465232b282ce8b97a2b286850aee6046d9571854ec988cc9c2535050958d)))))
(br 162
(k 0 0 0x0)
(br 87
(br 198
(k 8 23 0x8b9963442b8a329227c918fb1262cc50449cd52fc5e48191f13648c26cd11666d897a6e1aa7089d9c64c43548b86b2e62c4da96f2623a4e712341c45c65a268d95b2be40c9d9652aa6b4c29672b229273868ade2328b8428d72ac2f4a49c61942accb1750ca554db05ea4633c46d2b09b45c8f8db14932c384d111f56448d133554d0998fb2468d9772da50caf897a4e4c433d590bd41c538bf18524e689192261aa46cc295f2aa6b433d4f1612fc429130d52ac615590ca4c4a6a2e1aa65a7a1170da958fb055a2e3cc298a71325dcb393b46c24cb309399e9b88b9ce19448c8f0e138c6b8a08b3a361568b93136d0503452739c998b30bf45caf91f0bf46c53c828a7a866d8829624c42f4d70db32c4c48283b9b65dca19e61ae49d2f1031333cc658c79aa072d89790f329c7d8b13150d)
(br 135
(k 8 24 0x1b62ca5f8fb2562cc9895929a4d4868cb06d8cb29e5e46129a6a84398a27c2f4e70bf17a7185f835d351b465a260da064d108d8da0aa719c21351b48b8d127a6782f4aa90d26ade86507f0e344ca79172be6a89a9c21661c5612f221aa688681da6a6584156526a6286a9b639cb691711e5e86a99650c4d8fb16638c9888999e0cf3555f0e33840aa6a8e11c6434d1232315a510510d354b08e30bd384614d12321c49e8da1e88b84bcd708d4ecdb12a314438e113e226718b30b31c66d43292b13e584a68e11aa8288b9ce22e6783855529e594d12144bd37)
(br 153
(k 9 25 0x7190722624c4c86515635c354a397e4dc8c91b0bd1b68687192f534694cb0d70d55346591b3cc3845fa7a29648c6896d11e534598e31474348c941236bb8a68a6a6e38ce70bd2aa5349a8950fa5044c9990bf2cd0506d8e7344e325e3cc959171a1434b091b10350446ce129a34a55482b0a5e86d9ae37a9a8e90d287d2f4538a510646c8690535436c9a8d532c23c2f4d5236614ad09a9aa508aa0bd154828a71061e42f86514a1dc36ccb26a0fa3182893e07a4a9621e62f44a89f0ca384b091b11b554a09353140d5504db12a09936cbd13b684a192723228e6286dab21e636d230bf4f44c5370f31b6718b305eaaa2be9b9ce20e2b44c8e936a4648d92b22e314e10db21a5247094d2322cd0521452446cdb0bd26a868868e24642f50510d246628e70d71664f83cd0d20a3189a90d2544d46d8e31ae2fc0dd1714e1aa6586a9351564dc71882a1a938fb0c436c7192b23651c7397d29a44c9a919132688be91315f5353d1671ae20a5f8828f3434688e70e744c3452b09b1e650c9793d45c39cfb0d50bd46c8b91936c5648b9350db354cb13d7513517a05e26a8995509b2f43cccb3542fc7104aaaa47891a6e31e32c95a362463cce30e32cc1365e89aa1a6d8265273443cd3d0c527a7085e8b308f45c868c50c61e4aa89f2fa39c718db4146d)
(br 171
(k 8 28 0x1ce1165f8bd2820e28b84a8e323c434d70e336c534cb0d533c6246253534445c6d8bd13535c7397914e17a7189b97e226598fb19e0db5549a8d53444f11708ba0a435bd2da2629e8a8a9a57c414a6a9223e0aa868d729a3ec829072462cd35117246708b69bd4642465e92b23234459931196718a8891aca6848695f20e38453519155226c483851710d4ed350a69aa1c29a834a1a3ed1f6943d1b62fc679b51f6315a514f564354d112a22e12aa6b0a34e9186a8ae0e7434a311f7142466a8ca2bed089192f22ea08988cf59444c919c623e709190d518a57c5f8cf4dc33d0509197ab08c88db12a1a4c48e91c241471aaa22e9e90a22e32c9586288b996868b31f611a29e86a3e21a9b88f9c222e679071c620a8c8d110d126898829174f46d)
(br 207
(br 66
(k 7 18 0x14a4ec6b8d2a1a14a798c52eaa68a6a2e39c9b95f1ae694bd31215f1363145b5175344bd371174c424d13354db1c6694ce8b31f64ac9888d2b24ed0511726235c5395959435c9da862262fca194118a45c7da462061aea48d12264ac7d9592be9e88b9054641aa414cf17e7088687092340c828b318a52446ca703d97e435171f611b2f4db11b07b40c5985132d55)
(k 9 27 0x8f9370bd534558e32c224682895a1a26a166798c544c1ec7992f28648cd39612062cd1707f136594bb96d2b23846b8b32626d86a96532c3842ccd14f432cfb07b1053cc14a458b3256564e70fa2826b85e9a525e27c3e8d724c45d2312b22e24c59b0e18abc835d4d5ac2cca70bf0fa29c588651669a8fb0869ce3542fce113e688a08d52765348c8610bd4d45f4b320a35c538fb0ca4c4db15910353407a6aa926588391326220a8d9190b329c7d89f38c550e102f4d540c898aa564558711352b23848d0d526c44d4303269a985155d51a261cac9311c20b4a4907156b688b98a286b281e8994f420ed2aa26644d56f0ab4143556111b464cf0a6a3e07991648ca092f2aa1ba3641c8c8a09ae59451d3511f11945ca195544c3cc6a90723e2c48d92f14345d2b06d849a2ea7a0a09629e6d91343445c8f92307f46d7710d23e32c9b90716623c719235644344a83e9629894f2f439d2b20e47c8c83ba2e2541dcb33824c41461498a236bf84caf21c65385e8e15042465e9ae1f436c4dd4317e38cd10f329a3148695522e8986d8799aa434cb0db1967d88d9170d54148391933c1aaa489512f34495a7a1e845cd51672f43b895a3632c0e1534cf1ce6882c8ca17a9b88f12b38ca485e8d52ca50cdb2ee1432f46a9192ee828b392335c4d4b30bf2ce4ad3d11755424c9a8994341b66a9054c4615d441c8b8aa8e12fc4d9052363ec4148f26e11e256738fb23e1aa8b8651264dc8da261174d48c88f23e46cf304c8e12f53d12f2767183151b2cc4d48291756446c7991f2263ec22d3535c22ea78ab1ae4ac598e11423543289526a6d826d551326885888b8f331468a1a2aa3149e9961962aa6a8db26e2845693d0e25e47d9034c46d))
(k 8 28 0x29a36d4927a2b436d5514d11713cd28959c623c6d97a10548d27047a2e5283858934418545c7494a4a97a4148b88f282384569551ce12c5988c9b623ea685e8ad33c5086519617a628a536a0b197e33d170e232c598e32f23ec1654118acc8568c54dc33c5f8b31732f4359992c26d48c8a118a282d08ad0593858512a1322f4aa9a24282944d8cb12a50d4136a414be9310bd6840e4c524e2c50d0d5282344588e115a1aa498db1663ec359054d422e46cb6a4e4dc4151b1c623c33d8915a9193122624c6b9160d22f46b44a8b230822d35135504e108291620a498521ad2f45082a20a2549a87222e17a3093536c59422d054f42924ad6b20e47c4f90316645ca087919e44c2f53526424c415351f42cc38ce729c26440cd51b6bc89a9f623e45c8391911638c8d9311e62cc4793d32c554b29a220a24c508d14346d))))))
(k 9 27 0x6a92633c8390f0d522c5991b32c4352f0b127c2cc9a9a20ab4d4a493325646c32a321967189393625426a26ccf48c32d550b136c4d429e9a9370e73444d4ab1362b4498a133c4a8e310a554e111b20643c89a7a1c21a2899353cc49c4dc4799e0f49a90d14d4ec264cb14d0774d4d50592542984789f2ac3cc39d2738c49c9b03e8ab11e8989aa9a8c88693729e54449c79a364ac8f90f2329787388d9c61c6294918870c24f51314743c8c88b26a7085552f27a4d4558d50ce22c4c8e72864348f89991e33cdb2f432c8693d2ca48c79a6221a1f650c6793b1c248c508951166d8354cf23e819ae2d641c3b8931425649193521e4346d8d529238c708d715a4cc988531f6265050868b332c988e129c44c23c41cbd0d516c5985e90a2264d8a133c93833d414149884a8a0a6a6b86ba661627d89a99626a538818a755412d0d14d23e5049988294f54c4d81fa6a2368688da5e15546ca496723e3ec999372061ae86835d0d2b229cb29552a640d2f5cc3852b09b51c29e2f4539c22951903912a989b662899824cd548c5590728e3cc11c4f8aa32cb289199e21e38d490d547c2ac8d0f313251cc50a9a269e89e94946c1c459a0a11a3150d0e126c555031054c411347d3530e48c9b94913640c4c905262738828688559ce9aa321890aa1aca39194d49e9051972cc4f85335c3844cce70ab2328287196620a9197902c97a4148d94f5544343846134422c6599e2069e8a749cbf)))))))
(br 66
(br 105
(k 9 28 0x8745c8f9190bd4cc0cf27c9928215628a8b83f0bd1742f8553545147490d314264bf17628c0a11752921c568d10a11322527d84ca321329990f1462b4b744c10e2dd1712c5743489e85e99e6045093249c2a83149914e2b42094613730eae98531a5556544c2a94d33a2248f8a7206ac8e90b734499a460cf0a330e2fca79734ad131554a49f94915a40c6890d2669d85189b26616e8b91f21a5343f9e624c6d8518688ab3cc918bf1f631c658a70892dc3c94d0aca3e43cc09751562cc9922646436d4508f9e69d8950ac9b6534869411661c42a98a16631c6589316e524410d11f4748ad3ac2f4a69ae09b10e5e92720e604868d714e33c11e5e8d712a2dc4398119e5587598e2ec468b322e464209450f21541a4ad41428445d1329a9883449326e4c4939130931a21532dc355172656505d47c3552308f16e348899052ac9486a89308297e4c8ab4ec184db045c9daba28c29aca3442498509f4149b95a0bf0d12649b91f0ee36c9884b594829291e448c9d92922e21c6d8ab5b418e6144f88b2323ec6d84f9a22464c96e5254d0692ec16e6a89920e4a463917176678348791362fc354a31b627d550d506b38c39929045c452dc8f98e15c3d89f0a626c458770c72aca48879762b4a10ad0ad2ec8d0678d122e638ad40c15691871855a465b92b06947c8b847a5224645c9b1760d25685557713e0fab29850b22b43909b15517e309aa29a615192f4e1)
(br 99
(br 112
(br 103
(k 7 25 0x103246ae8b730223c9b9493548395715e1e423d0513e1051052dc6d88b5745794225640d4f089a46988899ce29a9785ba8a1325750f0b74a41422e6899365b48289f1268b82085929444c8d9032ba688514a516e28c9794f2821a4898d51a2534bb)
(k 9 31 0x1ce2944cd2f28a29c6242ad650f6828578bf27e2944793123e5142852f10e554828a70be1d4878790a72ecd50af14e688c988b1b6a085346292b2323446114d282174a7956684ac8898d12326b42bd4d26448cb714f36c3149f099099534e7061123314879a113e5646daaa0bf254688752b227c791772d646c9b9592aa4c56506b87d28e6645917a2fc9894a11e39ca10878a114eae8a54a4534c988d9a22dc3a90721e2aa40d331424a453a5e14d5e43e90f2ca4aca0955123574538958c22ec718e713e36c8c8a5414a30d245c28a67d4131223c8796b17e2565044bd5b3062fd1b2b217a948738bf21e624af9ad12a5245e92f1ac46d331a12845ad6514e14d1ac5d8a73441464bcc387d16e344a784917a1a294b12aa931159113625170354a71462e94116f2f4555751325949889198aa18958bf0e753c8b90311343c284e314341c2fcaf8db29e29c878e71dc6846cd41584504919792c21146d8933128c8264d53455d05ad1316e55cb98e36cca1965145464528c497ea3853c9f956246538ac8952fc718d9a0e584a38a2a3245d0554c184555410af9435546b2da2aacc8aab1e2da948eab6a0d6c4899926564174558a713e1f4a10951171ac7911f17a3a85185b8d6c282f49b0b72845789f05d2ac3a8a3126b98b2a362b246c5b9aa2d624cac90f14e59c8b93217a0a32f46b0f241cba9a130224c4c8c29aa564bc94f53445d2b06a07e3c8a31ae27c478612f244c3b9d52ea594c48e7164165411295343e81dc59264978bd2945cc1a4d51b41ac559332325348da921175543594d12f1dc898491766893102dce7464988a112a4bca0949236a382dd13156256a985ea8e12c988db14f28e8d88baae226aa889a6e52481840d1757c2b2898b728e739070992828c812c993444a50f57426446c6d94253c5f8558d25549895922e2ec308a71795048387394a5345cd194157f))
(br 152
(k 6 20 0x4bd7522e434b714e43c6b979414a485baaa16ea295d1471ae3ec5387522627ac4aca18f5656d03ecb71643f89b25e12f5651714e5e4a29552ca529422b46289315d1a42894d)
(br 117
(k 7 24 0x2dd1b25616e918ac8b72566d87b0b35042656d04da52a183b88220a3488f11216e738528b314750cb68932465345f88f44c20c738792aa27cac84b11e3ec9194d47c26c868a1a3e12ca493f2561dc8d99617a2dcac93311227c89a0e2a64aca09890db20a5ea5e28626cd1059099345190691b62ac950bd2b40b721a232598bd10e284992462bce70d623c8391b0994bc36c790e2628e9)
(k 9 28 0x13619e2dc8f88b9ce2b4839a20e4348b68f236c2250d0b6b0a5085b8a11c6978a3aca2be8285b98505996e8d91f282534738ab21a1dc4cd4725e0c6b690516445c3543ed17142148508a314a4dc8188320e679610ee266a384346da365649588685241c8b8afb163a48fa5e0439aa9494150c2f4688a11d225e6a8950db1dd551032864cc7d92b12b43ce715a22e3ec5d4a1414af0595470ad92b39c5da821ce6d8bd29450d530d646c568a31654f4349493124bc4a95d20a8c92312912914a252284a28792dcd50515944fc871263a424c2dd4133a6046591f2065149e8a105ba46b29320d51045b8a51d44a4710d51a46249515a16e28c48c8699e5e8b696b2960d43ec5ba4628c9f0ac96d33a47c5693d57486a861892dc6a86786aa86554a68ab48ca2aa61aa2563f85b99e504558a0a8a1a40fe514b70d25545590d2944d95e63c8f97320655cbf9931c622c478b59562fc5d8cb5b4604b28b311e24ca692a14a514c08ab2ba624b68e20b72946b15a2863125645292332e21cb70fe16e7197a14274a2e14a5345ea322ba4a42642ba9181f3449e8691aa4a4294a12dc284c494526657414c19d2b2ac5f8cb2cab682dc2ac89294438bf11e45c5087e14a50c678870c624c6b0a1a525149b8a126629a5ba8e0752dc918931c4294ad12310d22ea19892a61ac388ad10d2dc8f90309b4ac4f5331565e83e81843e9324cca50da574478691462f4448ad4642ac2bcbd3a4e744c19e54c8c8a9a820c43698517a17a1aa1365e94d2822fc5991917622c7daba105230cf17a50c6a8ba15945c598f20cf3522f55d1d45795509943438a2605ea268b9d203f0fa1d43487924616eae8ae9662fc57857a8e2f438a262ba7486b39c3a5a125e36cc50a19320fe2868d9aa1f6828a6905464354790bd17e6287111614a50814a8ca0a3ec8194326643d4f10f51443d0d07d0fe53c8694547c315131813a4d7))))
(br 93
(br 104
(k 7 31 0x46c48d0f29a7091328241caf8b314e36c4986da062bc1f46d02e9c2ab8708d55645042bc878b226c308aa1c24bceb0f30ba0ba6d8a607e0ba4bc594a42bc758520fa564710e14641c42a92a11e2bc892f43c80b2579291d60aa4f4b289212a898610593843842c8a246446d4d2f4358322ca568410eb1c244d45)
(k 9 28 0x711ce13653ca512950c308ab1134a55520a614318ab0b7514939490a71b42bc55527159414a494526c4155d15d35c890458d21f4a2aca19633cfb2322ca5688d046a0a40c3b8529030574a44144933c50c469b6252918f30db20a20a6795d1ae59436d2955c4a5131032b2414ab0db28a5b8918da508464a51560b2a289b1f62b4a495d0a21a42bd291ae4154d0a507d53c468bd28c1b42dcbd0ee1e4438ae93e1ae5989faf21b6b291915a4bc388949f61667494d3ac1d65292b1662ac678db352564295851555b41125e8b620a8b83088a1561124d9851b45556529a1d236ca30db33240c388e719e15c86a8a1967d88d50433c6d8411e64c48b85e95e44c4389b3a224e3491929a5043892a20635c16e52893a1a18caf8830d2574a486d12735c8286b95f2564f4a698b2924348d98114a3ec5b9451464d91228a036518f224e18c6112720a35c950b743c254870a72bc9888d35413b25e5ace93cc5992b1f639c918790425048691716e36ca688d314174b09190832ca504c51174bc8991f03f36c2f8bf19e18a3b84da060eb5743ec6d2ac2f41150f1f6504c286d1161dc559450b23ac8f03096526cd69b52aa6147594504196e33d2b1aa36c3145953448cae94623e0ab1f55d2aa1946d985144104d695e1464982f422c539b6d79192263ecb092f0ee2fc9195a03a28c2c84694e3c812c5b8d25143b8bf19e2347d8a32623544993e1aaac845c7713638c899590e329c3e85795623651453a561b64f845cdb2dca10539b645c348790a12dc5f8d725e28c4f9411aa8284f85b90333c8c98928217c579651aa08f9b6a286302527c45d8d1453ec2843091644c5927e23654c4ed292264fc9b9233125b4b28d7232878719d621e18875b5a1b61646a93f15644c818311d64647994115a27d4d20a1f4518bd294e1))
(br 87
(br 134
(k 9 36 0xbd0652f4db1a4938cf1a235c1a46b0db1dc898052642a82a91e2523889f1062acc08349d22b2264390d51e427c27c5528417a4148788f1d228cb18711421d5591561ec2c6828d235c891470cb5648291a0960ee658f31d639c828691ae224410ac9b649c898411d2598208892fc2f42a95b0f62ac658a108233c978c7a82694469791171a46a96e1462dc8d9811e61ec748ac9aa4144f8830f235c658bf08208246aaa1c61325b8cf2821e426433c5b9630f238d5914e43c519813547581649920a3ac458e92521a4cb0e2142598d703f97a688fa0bd3545586511e29c418890d65443a985159104a18030f22fc599050e23a4469550aa498a68a39aa4a8a385b9aa98857c46a522bea6822468a9a50cb096e29aa88979ae4c44a5271b55642fd410ab1462fc32c990f335d05050a0a758448e725220c318791961a28b8f31aa1d650834a0a1d26baaa1565444a52712b39c39d570a73cc1fc8d15143c5455b12735c75b0a528c5)
(k 9 33 0x2948d86a91b22e22e658eb25e6887914215f4a4ac8d51c635c9d93707d96e8b89b2866d82dd673841dc8d0db22e4a4b305e8ee45c8d8d55241dc3443b9c92f49514931438445cd51ce5bc9b89512674846cdb24e354708791d21a46b8b317e1c24a88b8e12f462ac20249c25ea0e06b97a2851b2b23cc7384a8bd1d26a8b9a661b6b0931173095314e11c68188b8cb1c63cc2dcd51ae3151311310348c9d95f16e47c949190bd0e322c3142dcbd28e23c611231dc38c9f132564949c23ec59c5b8f21412f4db0831ae1f4a50692b441c17a9593344caf9192924ec6b9121553165bc7d88f0ee448632622348c8c512a8b8258ba8d22546b8a51c41325e8ad0e26d4528d73ac2f4b314923240c978690fa14a449961c244c3844a4cf59c978898b3a524bc6d9ce25e48c9ba062260fcd50ab9c23b8918b34cc15a91867a76a489191916e25e3f929266a383f83b8fb44c55d3b45c23e709d668a9a53d1b1f643c8384ca462cc8c8b72262ac7984ca56132818a191b2ea6d8a692a1aa3083554d0d55647915955420656495a26b286a91a123354d71291c4758ac9291542ea349121125688b895a52524e90abaca3a47d92926624eacb520d51962a8990da5246b9420a348ccf8d7166684a6881a8e41cb091307f15653d1711736c8786d8ab2c641c898519aa3cd29046a2e465570a11663a47d92f28643d2b1231f67594a0da255314f42862a257c9d88d1ce4a46d99d31a4cc9e98126426d592822ca8c84ca4e45c2a97a0d2708a492b24e45cbc88f26233cd50db2b2658ac8e222eaa8791230e136c9895928445c5e8892aa5b84cc9488f14e21cdb0e22864f52b2942f4508d72cc3544c8a553505))
(br 81
(br 112
(k 8 34 0x2362eab389487e252a38b38ee254919a243c3c8cf05ea266a820c4a96e6288d1ae6aa365e87b0be1d44389f0921cc798eb09197a4c4bc97e1dc46c164d52641e5610d14dc47827c3b88b11e5e92b38c2a65b85e97e27cc50e30612f4db0db17e9486885e96e738748c52346baba1b61265f8a6a3235c679232c24bc2fcd5524126564a090f25e5e868a464acb28689b61e4678c51aeb68628bd1b64642fcf32525380fa8991b2f46d84a93235c184bf0bf22c4789f2ac2642ce5b87319e36c9b87711e354d12941643b91309b113184478624d11dc1846b2b225454c392925e96111a27c748688f21b6628d7262aa836c8f0fe1a2738c51d22642f89f12333c6b87914a818574b71ae5085f92f13e254529191f633c6895a1aa27c2c8a51b62aca99191ae1dc369491162b505)
(k 9 37 0x17e24c4f8e7044c7d13633c459325b8ab07d2cc6d86287d3ac6a4950aa0931d61d61aa3f8771f42dd4d1644d871a320a4354938a39ce4ec75a3e33c4d89518a53cd49612da2466a871a7613e758fa19e8d81f45baba9492f07d25e49d0d2641f444d5321ac0868859a269e83eaaa0fe2521acb685d27a8991929215c5502a9d66d97a0db2464eca698a3a81654a46a96d1f4148cb14e6894d0d1604598db1d62fc558390ea5046105923413e688cf1560c41d9490da40c3b8cb17e07307339c9907638c1c9552cc3549504bcc5302759b616624c738ab16e1543e9291844118518a1d4d09550423cc1c8d514e32c5f92707998a2cc6d8eb29a1a29787d2aaac8552523c81f47388f0ee0a4258610d64bc468572f49485516619e438eb1961266d82a97e104710498cf1f63886112a32c1c8d52527485f8d5224344ad0ab16e254598658fa5082fcd507d0e729c3086b126604bd29236c3ad3b15a8286a8c535c33c818e727a21a4ad271033547d8a693e21a1ce5e9960bd44d750e7196758534595942fd5510d08339c4c8719e633c4a440cf32fc49d232565d455c5ea7a12356c9787f25223c3b89b29e40cb6a9a1ce758daa3210d39ccb34420c344892061dca19191366d8869ae0bd3ac6b89e996554a689f4145683451328236caa84c9d64ac86875a5241449ce31ae59848c5347996e2ccda96115b4ec33d291552fc39ceb15a25e6d9a229a8c8d7156414710bf1161dc5996515a3c87d9d25286a85099631531))
(k 7 35 0x2f2fc9f883156709970fa17c3c89b2921b4b58450c51e68688f1c62542d66294e1e66592920a24c4f88901d8d219439d5b13e29c16c29d3722453ce312618a2984492a1e653414c718d24f4829565e82dcdb29223c2296535a38cc48932524144f8a717ebc8868691c42fcad0e13ec27c568e114a2fcd10628d1504948e311e2543cca520a2b4388932cc41438879196314d70c51ae4a45f8cb3a4384a1))))))
(br 105
(k 9 30 0x1acd103f2c44c93b1534149e9171c62b2869290b3284094254508b13846d9aa2526b8598db20a27c4d55b31a26c7589319645c2cd490b21d6868589762fc4dd191ae26e354c51353448185093517e4a8819292345505526a56847c4a8aa21c4d8c2ae6524988891ae594828599962345f91318d3444c858855132628154b71962fcd509b2b4818fe31c07d284b711a4a43b903072899072a63cc478bf12a26d4718a19e3589d8f316652486ae627633caf8392a651c939492b449d051054c416232d053ac0aa5889517d2e65b9a21d6414658cf1aa31c930599624ec948cf16e434439052062ec6a91714d4c4db16535c29c29c2857328e4a40fc9ea320ca2696e1621a8291d50b113c5508b9a25f82c5170b15ccd506b40c4689a966414988254b71642346897670a8a0b109f18e5b89b1762cca103ea2e51d0311724e41c552621944488d05096e5843b8f317e2cc988bb29a4a8d103d90308a1a4e10ca2251912743440d230d50e63a43e89529a4d44689931448d0510d24e51d490871462849899622e254478a71e62c243caf93f1b615c478650e62244696e162828919a20fa5d8cb18d3149890321a9d86795a47c3ec0722dc9f2c43288d0e128c5d82dc7d0d21dc458a326e1944790d18e47ca69312545949b0c719e5689991f2fc5984c88f10e6586798a34433c638bf40d1310d0b140c598c712a18e2cca135d5d)
(br 99
(br 162
(k 9 33 0xa385b95d10626c2ca899031ce8b9493146889311e22e599072362a6828534ac94a4d48290711e47d2f0b34a426a414b98d12649792921e0bc3185910622c4794e20a6b8bf13e12a2fc6b92f10e4145b9aa2ec9884c93316639c13262aba534a390516e5cc6b88f2624bc878bb1aa11711e56cb394d28e3550346c35529062a6a2b28b92f47ce105286969ca98d538232c264e72523ac829492620ecad04994a28e7388f2ba3acaa86b20e4146b92913e354539311763e84a8979c27487384349918a1c665865936236c2822a521262c8658593548394a20c3ac9f0a52b415a3542280e164ae9c10ad1fc1742dc6b5642dc9b0a53142dc3553508445d0d1295cd1303083f20e54cb72ba46cb69051162b4db0b70a524c4d852a265d8829ae0c64146b94e20a988b99472524148791b18a1642650711e3542688791b15f23e8b96e2b640c59aba1263685b9767094208f9aa9496e54c83831072434ac94a1444f95d0ee40ca488f09a1b4498950ca26a538cea321c4678284d544c5f8604a9877206574d519e36c8c83125e3ac369492b42949b1ae34489)
(k 9 32 0x56467a4636cce91f1ce142b28509161ec2849f2a6708fb0950cf2854f09621c284d70264a12bc9488728c4d50323226a8982848b2ec384bf13529c208284e113620ca487714e40c40c29a0e39c2e8710e123c1b4cb1a528c11f2dce11f654d4f0a535c2cccf004745da520a708730c2509491ae1743294d2646a833c6a8e730a1aa4c86d21a5b432b4a27c8195344c284518eb21a1747d88f1aa5244185b92a5d85b8b31d629ce90d51ce3a4bf0941c221a5b92314618c4385d284a38991ae29c3289a86d0b2434b294d12a555051aa04c86d094e12922546b9132a65986b95e3e839c6a8af264594254a684a4d4e134453cc291728633c5b91314a35494834a6a5686942845549538425286534e090d2923a4414ad4c44d435c3692f22e29c268ad0a69485d0611443e8d108994aac912050a0a28c328cf2be0c4918a52da5349887d051a0a554918a71062c8750d229a4ab4a54c5352f0829424c4049530721d4348952c25b4978996f453549025434b283d9d21429a98a0ac929264368bb0fa2fca99192da27c5685646796e9a86f4b721a1b45d8bf3546b9550ca2ca6886b92a25274a2636c6a5050cf26a23c12a508ad9170ae2286da662fe7184d0c2136498678fa5b8509d20ae518509161323d82655322e28c7487d29c1b65b93e1163a4bb08993221c3d89f1b42848d903354254bf0ab9194d4d13841460fa5b9429886a96d2255d))
(br 93
(br 162
(k 9 31 0x9491b2b241ccf23e4bc35d050c212b21a529961ec32cb70a527c136458d72622cc4c55d22646497a1e21e708bf0479c26d8528e116e3a45f94e10f2c4650709163cc9787b11e26ca490d1d21f4c512f20a4a46d8a79260742c93508f90f08257c628bf604b28690b25289f23413e509131e621c538b71622485291304a1c49391918a26ca688d1e64a836c798cb34661c5f9590db43cce88690f0a48294a26c249492ba14c4a4d714f2544a4610f344c890a51b61665088c92a14a5889f0b1434384532262d843c9a9130e9254a48959364588d1c247c2d9aa09b0d524cb592f26246c838819962842996223c3845d1b62346289514e368538739aa4bc6789a9b65684d8869350d25942c8819425284b0f61747089f09a9626a85891e1423085288713e39c2d8f32264984d86323e16c498a12dc22c5095a2be538528539c25f8354a508f2dc184ad0a521c47ca70a54c4739b614249d490a11aa1f48292a1aa0e143c9a94a62a2e14e3844a4db0a527c868b13ac0a2116948a716640c229596042687d1364bcb28678d223e9390521a0949d2528b7284434e7292142628e8a6205b94a628b313e20c4d4cf11e234e11d614a6b9f60f320e2b4b109b27625858996234384b714e1364a9030ad36c2367088b22633c5b82924cd1)
(k 9 27 0xb31063a44483b9621ec294db0a52dc2684d4b31b6468518cf1b645c630a727c3287d8e129c94aaa4ac29d3d16b5948c94d0a612b1b650a0a14226844a2e11b22e7091a194348094452c45544f88d29a594628e11f42c54963420a508509f653c8b88926a744950a50a5162128c29c21f4d50c52564c4b697914e59c9e92343c868f30e1414348fb052a1e36c4f9aa1128b87991a20a434b110f5258d26a4582c47084d0a229c4d84511a6f43e8290d61742534412a288b116d4f4349292b4136248d726244c328a3117234568459aa1842842bc678578b635c4f9627d8591530d2194be9792d653c9b92920a28ca50a531420a5092a0b628d0d0748a3292224798e713eab88d0a11244d4ad29c3846296d08b22e2c27087094e5b5d514d7045e529157434ac84f6344d446ce13441f6678cb15a554464db22e70411e9d92a44c2b4d51662aa68882a922264d882a6235c5646a9054f4116528d712a868528db22e284c543c36c614a10fa434294c5159344684953ac5502490f26a22e6a90307d27c5688690313e5183b8a6588a70b11c23cc3d85b1465083e85b1462345096e09628cc50a711628cdb09d9270e120cb114933c2b50f149224469551b6688594d52555d0828db284658d70e11f4748a31f61944388911a1c2246678a1a1a4d4458bf08b36cb10259231f43d88189b24c2995511b15e8683ea2e3a44780c4b12246d83e9ae234d50fb3ac1120fa5649b3549e88f11a6884f94e1366286d8d52546d))
(br 87
(k 9 26 0x10d38a384d097d0fe196aa8b31a13144152b04ca1a4144351756433caaada0c54156510d3ac4f8868cf1f62ccd7129164254948590e13544c8290ee27c59a9a21a5f8ad14d20a9e8b287592a6886d83f9aaa486790512a12a6a886a6635c5f84c9a22ae345651190d53849396d2b2c284a917117434c50d51643554913c2b65650d232384448a105b1f4688ad0d5254344b309535c354bf0b71c21946a8b392a464254d10db35c434b310d2fd5714d21a628508b21aaa48e60d54cc828f308728c9189f10533c4148b9c2acab2868658d223c328d50ac962628411d21324d4e10a31f436cd70b1554264bf0a11aa4a86d96622456832032688828d14f418a8693723623c6b8b31d2254568db1c29886a8d124c31451d3520a2b45089510548c36d550e9104315311351aa708678fa0bf3549315534425450a7a278126b69aa1611323487d434435591c24c43853d2aa818da3cc8391310d3ec3d8389261ce518509361352c46d33c2845b8fa3ac1853308b4f4468a70d52fc3546795a5242847092a21a40cd713555420a2288b8db4d43e83991a35c4189a912162258528b214274899a061b63681648b2dc9e8528509aa8689495a6581d444c7094a678eb1ae1f4999552922fcb3095825839534b114e5542c8b721a0a690d22d850d2414a510d2cc3e85b90d254c50b108b354385550ea4f4868ad34455)
(k 9 26 0x132264e72625b8cb11f3a4b287b314498a10c51549185992a38c23cdb0199c220c3a9492ca0fc9487b24624c4a86294236ca71121b641451c828af9e612c8f8931b6868750e315451c9189309649d49153384414d2a6a5882cc3cc70a8a4d4828551d2628a10a24a4448c20963689f05993539cbf0e32b41d49a8f31c2254d10db35c36c36c3d8da24c434d51313cc9483546d5642cc6d9ce1047489a9c222440c434c5294162798db0ca4a436cd51c635c32c7094e39c4989a8591ae4a446ce129436c8906d2642c48f22c3842d8a11665b84593e11621a132368ab86d40c1c8459b65885913e14a3849a9052625984c8e618a3093d0992dccf0c510d294bf0a390d2362345546d2c4599a20a688d0ea1f4b2aa66292b27a33c5f94913d34423e2cc6788f0ea628a114e5945f8d140c86847c879aa194a490321a1cc688cf14229c7587d16631535126414950a6ada4a44a8a50da33c5f95a08b1b69a8829351b4315030d52921f44988926a2c8a78b10e66786792a27c554598cf1aa1346594924e26c3090334436c6892919e56850a7a26a39c2ccb11a229438c952dc32c4a8c51a2868568c52b25f8aa1420931f456c3f8ca589030b123449ccb0479c23a90d10d1a24d867ada26a6d8a70e155433cd70cf4c413621c3b8312c43e88d0e12cc414cb08b2361f4cf16e20a86845a264d4c504ad131ae40cb12241a227c7391f19640c1b46599e0623a8192c4628871ae26411e40c3f83b0c61b4b112333c3b881996206628d7594208588aa36c4694935431435ce12fc16c2649b919236234bf29247c4f90d2062cc9885b94216e288498bf2921dc8f9a216e828708aa36c2fcd70399c25389b2544a4ad574a3)))))))))
(br 162
(br 96
(br 147
(k 9 26 0x13e0439327984f9aa574828558f30fa8392f5644bcb10690f326459879a26bc9310f30e75d4979070c6264264d12623ad490874a44a4e904f94e0e730a3cd592ba8b94f0e73ec5a8314798e32cc21ca106d2ac9903688b996ac9621622b212e798e939c718d31222ec7d97344c27d470990655644f8ad28e2ec5a9a21ce2c4950d112a2cc4f868aca4d847c688fb2ba4a48295328e4bc348ab1c639c89ab2114d50e41aa09e2643e9192ac5d8bf1dc254559ce3a49485648f8e923244cd315945c7d8558d21a64c8568b539c14e6a97e0f309b4cd592524649f8fb4149f0e713b27c4d8cb2c413e798e75e445c32cab1c617c2ad1917e44c4642ad1316209e2b8e317e7382b8ab47c5f51b2cc5d0474d30a72ac4793e20c45cfb23611a798e30a71f423ccb0f317e1f46597916a4c9290e72c421c9fa3e15a27c6a8d20478ee8b84f9aa2fc589361513cc7189b2fa23c2ad5f25e5ac5f84e8b59560fa438b517e3a4e710527cb311d0b539c4ed7d12f54c9a94720e46ceb0598cb1a6798439172ec5f8e716a2b4a385d93e68896689668f93d26215c3d97d0fa2ca8e89f22607d3cc829ce3a42ecb125e12f1ce42a5210e6a89f9362522cca10d11d62648f9054d44744f8d211f3444aa7610e4a42e8d518a1fc4489d2622c48e98526a254348b345cb704fa0a0b12cc29c9f10a7984fa8e6b84ecb2a0a50c508e909b2c48f9312928685d8539170fe264998979c64a88f2262b45587393e3ac1f43ace710e45c5596e2fc414cb0e311e2b4509490da27c4d4bb17e32c5f0f335c474475351e64644383ea2e25223a50919154285051172b435c8b92a44c2c42b8e325645ce70d70c40fe3e887214b3027d175242cd5d1ce3cc749790b347c2994f2661144cceb26208a898d51a43ac664a48ab4744f9132ba1ecfb11f1ae2cc8989f434c9)
(br 93
(k 9 32 0x12f2a67183b93d0954bc9b8b32e6434b59e62b68385251710729d3f13518a2dc4fce92be644a892923e9d857d2f21a8d8738f3149234ac93f25234c8c843a0a26a6a90d1192dc14e45c9a93f2a697ad622e4f88a2a20e345ce72324dcb98b10e31064649494e0fa5b85ba0a0ee4d93f0e72cc8693d4ac13e2c459a924644997121a3a4a7929192114bf4740b10dd490e71f46490509f4a53104693d232a783e8ee27c8295925227a4d8a614e4157901dc5b9ce468ab13e4f48d9710c92b26a84da5212a8290f27e434fb0b75746884fa523cca793d26e4ec269610ee6a9a90d15e4289310ba474868a11564fc7489a992252958690d12cc8c8869621922c44794321a59c4a98f13e47c55cb71562526a8468cb34427ca10fb5849da2e8984f93111f4a4a196b20a23a9789b0b313e8c84fa0e2ac4ac8e96e1ce2ccb114d43c3ed13053a6aa7853a1a344eb06907712e22e278b70e36542858703e21c8286b0912b458cb30b308a1f819c7d10eb5a3a5e44bceb0c95741f50f14f14c3245f0eb23c4f8869a26d89a86da3a4345997120a3ecd7)
(br 165
(br 57
(k 8 25 0x25219639c284871591929a8d52362c44d8229b62fc41c6a9a61b68ca3a11d26c8ca0a3cc8b92e9a8b315a8e89b112256d48c711d22e6d8739d21625644489929a5749a8fa2b28288d9925e421ca1a5219636d0711ebe89a8be1662524d4db20a29c36c86a3634c32c9a9e63ecd713519231c8c8db38c3ec539172e24a45fa762562fe999570fa23ca795f2861334652910d2346593b2624bc47494a3e14e9e8a491f2b24a4e70c93eceb0869d66889999b19623c53c23ccb45c6a9530e32fc435730e74ec4a49d93157c5651f09334513)
(br 39
(k 9 22 0x949352324144dca712926c29d2f11317e27c9790514e9593b1791364bc948e720a4683b88f9b634cb093b2ce32c5fa3a22e9e85386a9424ec6b88f0a644c36cb30a739c5f8ad13b27c44cab0d71ce23a3e897a6e22e6385f2760fa6d8899c643b0e09326a2cc71a92464ac8a9af24ec8994729a36c8288d2443cc1c6799291968e8759921e66b8e709484b11e3e89b36c087474a716226cc89052f25848c8d71dc45d3d13d44d4f36c9a92f14e2fc4989511d34c8693b25621a7988f9052a64ec978bca1e4348e9d61364d5130db39c34c4d8cb16236ca9a2e1ce26c9a8db21a324799561e622630a468d34a44650525e25e4d89110a474b32641c634c2b4c71533cd1d1d218e47529166252ae894af223a759191172c49d90d1ae5a8a690509b4a47991b11a44ca38899aa0fa64a62069a3a6d8c921e3ac9d8c51ce5b436cd72862868991b0af992868738db11a32c699432768b9f60db3ac73873a26354d1)
(br 75
(k 7 20 0x1c635238c439e61e630e57d132665989aa623eca788e92a3e89120e4649995f11e43c4f8b12f2264db09921a8280fa38d1d16243cdb26c2926d8b51321a68b9792ca2fc8f89f10e43cd50db26a5648294d2f29d8999170ab1dc9d8f317e18c4f9311b6648799051aa36c9887d1263255d0b326a3cc8988da1a47c575051334bc8e86da9e1b66a89514e2d47d9ae08744cd1)
(k 9 28 0x22e01f3544a47d25e1c4988c916746434ceb1ae1d64c50531c23c0f90f1ae6d827c0f90f31c3484b17e4d88d05999236c628a70c735c4992f11a2f8638c938c24cf31290c947438cf30b344c6889f0a136c17d050db26c2846d9aa1922444da2e19239c2e28ea0a44c474d50bf45d670db43c4cc27c79a3a6b8434afa3a9783554716643464a623f8949134ec8e8d3286959131ae4c4bc8acaba24c4a8739663a4258ac8936a4719191173cc4c54911343c9d8a488e98eb38a18b323245c469921054750d1133444cc2ac9922e43c468fb12238c4d8d11ae6d8ce25239ca192f1434c4bd8649e62fc5387998a1e68b8e31052444a4d508bace3ec3488729e4bc5f88d1c68e8474c54ec474538fb35c21a558e326c5b0ab0f32cc7d8a71c61c65243490f286574c90bb98e65831d353546986391e25e258bf13e25e6d90511d13e50cb28b2a6e46c7192f11e2fc8793623a26cb390f13e54cb893520a5e50d14926a9d88988c8d317e2c44da522f846cb12325f42cd1d20a13e2cd350b159c2c4d518e1aa5f86d8d522621d0f0d511d36c829421291f479a9e07f36c2526d9624ec6a8672261662fcf31a64c8509f61e65a9ae0cb1295fca791f23659c868e32268e85f21e2fd2b0ab1ce4a4748a1a3614e79882a3e4d53104d9324146d9a21ce47c1fc4699218a878a9a2651c3d827d0f4d49d9071133cc32c64a3208d0fe5994f15a26c698a727627c798b524c31c7992f28e44c9a96727641c8289b2ac21e9489b20e4649e9a212b3cc3cd1d4342fe8c90d1e65bca796125e41c2650f10f25e41d53099344464ad0d14f4db3ac5f4898248e71a63ed491964ec4796708747c5f90f45c2b))))
(br 183
(k 9 27 0x2ac2d4e71e60ba3e8649f629c23264a2e1475c4c293d354324324eb5243cc7196636a23acf949099325590a712a12a64a0a22e23e44ce71e64155d13d12b464bc9292ba4c43cc9b13b45c8f96e1e65250d1a20be13e8e88f21e34447d170d14ec8290d11d35cdb12b0ac9aa29c9b88c9e61e6758e72624f88f0ab4bc8383ace71054747198e22623a26cd520a46447a2e1ce2328ba9e23211e898e32cc39c29cf315d26a5cc991ae32c5994f1354151f0af8e71d632c63a6a2ba178d713623c798fa0cb29c58a1a20a45c1ac3ea3a1365396e15d1aaac8c51a65b4a190d3ec2564f84f98e1d6978e32ba1f4a78898be23c45d3121a13e6b8f311d2dc538bf3243cc5b9a22564a435d1f13725e8e811a0e11d3ec758ae60cb193122e07e7184f88722e798758994ec434d136c7309f073a2650cc79492cc44c59a2e51c6484897e38c698598e732c39c8b8fb4c482834d4913e51c8290721e5e49488735447c4396e0fa244db07da3a2c45390f15f45c658e920e4648993616236c979290992d48e8d50db3ec539ae0e70e49d9a24b84d91f0ab079a6a538b1135354948911362fc45d5928e31c27c4a96e14f1f4c916622e254175493ed1d0f341c39d0f09907b39c53d350c734c988699f625427d1d09b1a68b87d95a0ee7188b8c732c324bf0d523a5aa262263cc4889b43434d0509a87da3aa49713522dc354b119655c8394d1174a4828f3071a9e43894af2564a193b1925744c9b62b636c4c93d0ee26c6597d09944c8390f11f4eca38a3a3a4c4474fb0d5a1e47ca391d4bc3ccbe96a6b8438b316e244d10c91e6648b129a39c992622fe538a1a764f43b86498e1e6a38649f64bc39d0f1711748384fd1920e82873a9e2524acb703934486847d2926e4bc4d8771534d4a39071422b48288d27a2f28693136c564b51852e239d1d3ac4f)
(br 174
(k 9 31 0x1f4a108d0b321c9709724c288953325845f425cb716a16e508d317e2ac6a93212e9890d05b1a64f8688990b32c250c6995527627d1727a1ce2b24a4b70e41e4798aa1ce5084c98a2b44d49517366427c4c85098e254689aa2b24a4890659267d8e62da0fb4a4731e62d46290d6a41cc8b89923655cd484d4734a4a38f31794345a9621f61f4e906b073a9a9597d0e76548d9430b74cc264cb27e4dc9a93d4643cc4f9431a659c9e97d28e464658c70972cc9a86d95718e4fca79672fa5aca395f1a62766588ca669486d9aa41c47c949421e626a59a262d47d9ae0a6953564cc9612e22847491b23e27c8d1964ccb994716a554bd8c72a64647d87d119654228d34a42dc1f4c71e66a83ea622529d90d1ae898db0965946490a0f31474ad290d531c9f96529243436c24d2929a51c4f4b71122ae4c95945c55d072322366b8a6a6e4d847cdb13632ca396b2c21b68d86d98e1ae868ab13b34c4a4fb16e136839591a24cc959174141267988c92b2a646c4a8c71125b8949a20b7264db05ba366484f86496e98882a6e1b6324ac94223215c6d8a147c46499ace38c0ae6d8f30f326c438cb0db2dc4788f89516e2849a9ce156838bf09529c20a958932be2c4465071294cc34899aa64c42644b11a3245093e1434646a49914e6386d8499ce6887387994f27a5ad29266345131f639857d1b1ce595471291ce23e42a7614d2569d9531d2224b093128e2764ad054340992ccf30993243b94f26e0993cd35073a6a44c951291ce5393d09f1ce7d8af89b93246c9a8a11928284a9532d42265ba0e1e633a9a9a213e31d4709f4ec2f282a1a20a4a4bb9351ce2369d93d2a627e47d2b13f2dc26c68a0e192252588a120a4f45693553cdb13ceb)
(k 9 25 0x464992cd2b26e41c8791b5ac235790b35243482d51d30e1dc989790d2324a394d3cc5247d0e727e524a708e8992cc4d8692267d86492a1f65ac3b9671c635c3e9792362d44a5312926a81cd1d0eb4fc9893b1ae5e5050eb53c2be6494d1ae4c42654715f3ec29aa397159c4dc8c8a21328288292a0ab4a44ad1d1f453d2f0d22bea486a94e63816eb8a523228c864a7a50c9796515a23acc91b199414b0808a4dae21dc9e9d918a6c4c890529a1f5310e35244a93b45c252a798526e4f4299432c2654bc88d93216e8c9053523ec4747d8ae1d69d88292a1aa414d709b1ae3ad7136c35413e948db2649793712241444d3d34416e544991ae4ec3e86da9244c8f9311a22768b94d1d286832d1738c988931221f44bcfb2cc2ccb50b32c45f874a1a53c2ccb71361366a8d523a2ac4f8872365c45896120e4f5491355648c89936c3ed0509909b36d79117254474628b74ec1dc4d4b32e24343986b3466544f93b0a613ebc88b92a08a3490f262648588991aa3249d89b29c2cc5889509329c5a8fb35c196558a71ce45c0ec3987392b1962be398fb44c9788b8899ce438e31294c4b316241c44c8c85f12650c438439e651c6493e1733cc8e8cb14e5f83ecb34142fcd511312a9d89991721a4c4348991262ac7d821d2b2ccb703e9921a4949352e2434bc8b113e2649d9b61b62e24a8b32924d824c7993256c3d86d9964ec4d87d1352d436c950cb29c36cfb35db707384696e16e8b89d15a2d42dc9f0e34ec4da26414bb92f2ca5246d8d534497))))))
(br 90
(br 112
(br 116
(k 7 21 0x4924c61504cc98529212631d2914251c31c9546c9f95926a17e9d89f16e39c11424c6d26e4cc93995093524528f32764fc3b97112a1712dc5449314aa08aca0612e1425d84c97e132628a709f35c194950a52ac40c610eb0a140cc74d51f08f893156818c711f4cc979512c223e95947166488698b31273cc948e716e5653d0b706d256a98972b652ca193311f3ac4ad3b0c2236a38959ce1267d8952e21dd0f)
(br 140
(k 8 28 0x50410a7995f1764fc949770f62443cd1714a8f8799572864a49f0851b4a391d2ba256194948ab12246c4c833a4296e4749e94726e244c714a41cec9755945988b869a3e244718452144f87b3024f4999c526e574b995713a79879a3633c55d470494a416eca91b6c4d1079584116ac8cf13e41d4902eb3e25c4ca6a1a63444f88719e56859c718a717e1fc4790f1165843598e2447985b8f20c2198cf0cca8268869a8622e3d84a51b2cc38c5b93525633c5693e1a62b49d24c1a21f84c92624e2e9620ca14e24c8b18a4dc3cc9d06d2ac8d8a09662823084597611f34d17067a6a5681262c8be1e4d10992c450441ccf59c46cc709a94709225c4d89f0c22149e8c70da525074744749a9c6818688c70ab10e818559c627caf8cf08b46c4cd0f2b245c77)
(br 148
(k 8 26 0xb1828443c9f22e1443091f2b26a88f9e62dc73b0a2ac4985e45d33245c5087b27c639aa236498971561aa3086a8920a52156306a965644d11b17645917908e90a174738611423ac8f8d76644d8ab7140d31763cc288e7614308b71266a9c521c2ae24e508491e628e458a72fa3c89fa7639cac8ab07913e4993d0d518468aba1aaa484f8a51e62ec5f8fb2622ac4b8a71a29a8ad0d5274049185650f2614be82d08a2942e8ca2cc07924c4d85122e25c569aa22c688a389215aa485902a1a2428ab0ba2846d11f01910e5245292613e508d109b174b1)
(k 9 30 0x8f89b8b59612ae4bc0d5990c2096428678d61aa26c5d05d2cc2cd1b0b9a0683a3a52c17527071b3e33e8194b26e27c508b30eeac86a83b8ba66422e2e87e52cb594761467d2b127574790d55d42fc6aa820f23cc4915a24e06291f5e46ba0655c34cf31d638d351f6698eb1ce584a08799ae23cab89b19e4bd3f17e1a626c950aba6a5b84753517e22c4d86112a214b88da1474d47192f31c2c29796628e3cd170638e31666949389114281a360eb11f4750725e694a58b311f0ad4fcb996d25e694a394b3cc47d5b0b9a9eb583553359c474839731034bd610f34dc2a697a3625e47ca166447cac9612f23ed4318129640c52947103584d398d15a33c978c71aa16e5851b0ad45cac8a126a26ab788ba4e50d2b17d1995049b91b2f2ae9320850d510a31ccc96314e2cca1a3e4ac368b25845684920e46cd112b11e9e82cd1d15a0c717427c71a06236598eb1a623a5d8819620cf1752b2de604aead611b163164aa9794749303152b264255370c24ec4f92f1a22c4f313709ba3a9d92b0c754c978d141c46d3301dd1d46c83a4e27e8f84cab250c2b44e8951220926b88f9aa5844dc8f8d72d625c99831a4e4c88e9031265654b0a117e2cc8f94f0fe1dc7d8872c257c6386aa5e38d1711f15a958568a1059354b08761222c4554d54908f0b746c6aa620ae89596eac97909925c98a6a2b2738ad13616e758acaae1ce7194911e2146650728e1c62ecac8991d64ec42a5e46d0f))))
(br 106
(br 116
(k 7 27 0x11f11f21c2864ac4da524dc54c5d94b24e47c3b8508c22641fa6a8989a8a11325688992207749c9709a93e32cbe8bb35c1ce89889a3e4ecb88d711f3cc4d97315a819994d4ce9652fa5bcca86d0ee4fcaf9271224dc9d9612b2544c09711e6a3826a639271621ec4799528226c9da2654cb88a51ae9988f84d93e9782fcf312b4a51b11b17140d3d15d27651c3f96d2be4fc3b86d12254469a1e0a54ac31cd71365248d9510c224531)
(br 148
(k 8 29 0x2dc1fc9a8ae9351f4c72761e6126899a210e38cab8f325e2ac7d91d27c6645084f8d121cac97312e4fcb894950c4d4990971561c88e8d112c5ac5751734c8797f27e51c97959664ca97731a5eca099123e3ecb893d30a524b694329634cb78974ac344b893f256474369490a191b2dd990c712c7184c91322c66445cb117455c8d91d6c43ed8109f41c44c3685f1c63449326c1262dca14c43ec1968b84588a1ec838e32265086108b1422c84d8c755c2842c9321425882648b5943ed2704b9969a846d431362629a9264ec24c2dce303249c4b8cf1e62ec5f93e1962ac798bb47c0c2b78b9a960e24b830a4e6894a14246cb390f17633c7993b15647cd7)
(k 9 29 0x11722618c2885915624c5fa6a41c4d91f15a5cc26a89a665748d8b89a520659cb28592ba47c48a5627c368b098123e21d1d095a6a6988188f50427d5102a86992740d1d28225ca185f0fa25623a8180eb7a33ed18d32869a83c8c726c40d851033cc165470aa82aa6a7051d07249ca080fcb9a3a2c86d12e51cc293e4ec474798698f351d13135073ad68184b16e16e458c72861655d09a92f294a3899aba87ab223a16f17625c81a3ab882845f82857d09f5bca0a8e2ec53a3a50c31d1f0b71325694b0a525d3504ba6a4bc9d9432a217e8f97356420634d1f6144746d1031241470c25851d23e504a58974d47d0b15742a28e9362ba8d8a3a1ebc88184d5990c64dcb68fe4eca188904fa6a998bb27a2f27992f2a21424d84ca361748792735c26647c9d95727eae88744c8782933e51c538972a240d5925e12f564a51134f44f5711361248391b22e16e289a2103159206b98b5a7e1f6938418a1174564972a28e91f11d35c67d170588d71a659c8f8818971dc8919f27c29c4b8cb2844c81e59f07213c4c8a705522c1e85d2442246312720e35c594d412c1c88f2b445d5d07f46c1351fd9f0f2284569332e646c2f98e50c5dc475171772d64f95f1ce3cc5389318e574a193616268a9217116531)))
(br 121
(k 9 33 0x1c4b89d20e36449f93b6c48d91f0120a5292fa4d4a89812ea0e4b09a225232c791350841a2948a239c8e9031b133ae8874a1a244a51196846845fa9208c8c58e24bccc8832be27432881912689270f24745d94a33c03458b164a52c60c436a325c4a490d26aba8528a20b41c844ac21512cc4ac274d126e4fc9a94a33a9389aa5e764819c506794a4597d05a1c6a48a4ac24ec2949a8f20f2868389121a62892212444c8f9d205ba1a2ac4e8650ba5845d88b23a5288a1132953d0e94a559119196a085981ac912fc0e4229590c61b4a485b93e2cc9b1c616e5584d9a60be9a62cc8c91b12e2fc5d0be818698bf1162585b8eb2264984a8d34ec24c69a3e1362148e8b321c2dc4988f9a6948698c51d69a8458439266049489f166124195031ce27e4790d33c2fc718b70c6528474be96b40c5984f87b116679130d347c9792928e6b818c36a4e2243f92b0ae2064e88e8c22ac2744796638c16ed5a1a166c085990d0958fe898a517e23c97845a0e4cc4ad1f09b45c5045e4a4a3ab289aa8660461450d2b14a4cc9aa32bf88b98114f4753d10d0b7194cf0b29164746b88ea06244598a51c642822845c4517411cb3072117114631ae23a5281f09623238c698b70fe2c8cf0c22ca9aa52659321261b44d85fceb34c22c4b05d1ce628538d349c6b8cf02e9171264eca491610d2dd5d19e07c2599608b1322585d27624c52862afa23e46ce940c1c4249712fa524c0879344b1)
(br 115
(k 9 27 0x5d3140fd2f27a1668793b0924c444d2909798ea191729214a4a49e85d2a21f44894924e4c49d94218a14a5ba3a4d426cb114e07596eab8912065f844cbc9324bc9891f21e4ed712ba3a42587d1d64ec7d92726286874aae23a509a10869321321328e98e504a592704511d164b32ea18e14a8687223a31c8f9792764cc7d93d284664ab92f27643c228ba5755904ca4e8b8244a54d42442cc998eb2d64ca9228221c4910d14a1d29a92b2c42cc63a8609924c264b72861f4589354a4cb0afa8e4ec8b9270871622b245c9d94a4d4cb262132a4855d1321e4ec9888b16649c978550961f49aa523144bd1d0ae93649c628bf21a4d4e90c526244c9389f26a2c45fa063c886821c8b8f23a4cb2864a46391d0a52dc629761422922ae2cca193b24e2fc97a525c448932568588a512710e2b4a38952ba5aca190d21e24c32d132642c47d1432ae9499e062cccb3a5443f99622c5386319e27c498510852dc4389b2eaac8492921e4d1)
(br 116
(k 0 0 0x0)
(br 88
(k 6 20 0xaca326799626cc89751596048697123a505172764c4bc84c867ab297840c8caca45d1b047a0646c9d8d1256605070658630ba2851727624c3691d0cf22d290cb206a488b86212a40c91)
(br 40
(k 6 20 0x23d592764dc438450da2cc4a89f0ee41cbc8492922b4cf091474698b32862b44d5490b335c2f8872765645b87d8cda069799e23a4bc718eb13644d5725219e2949326426497a3e302164d1)
(k 9 28 0x8988b15926c2c93b15930a3448c88ea1a1333447b08e9324594a0a52648eae24c43448ea52132a082652946c0d6639271f655c9d9314bc38a688fa1364a88e81c49a94a4649882cca54a422d1d32c4747b2261162ec5987b23252444a361324d50704c91d32c4792f35c4bc434a52dc43420ca50874bc5d86325c40c698b3254504465b13441c47d33c4344bccb1a24c49396b1a650c89828244cb72944b93324e1532dc2ba8616e9793145c4651b11b25e434a18d15e4839495d40cf32c31c9b1664c85511717c2645b89b2325251b11d292255071030aa4ec5b8bb4bc3e9311d6344930ce84348c99619e8da3a4c8d128633a9786889924e38cc196316623c4c94a4cca197724e8b84d4cf59434c5b9263ac2dc4956445d3b12f196bc86ba0612a23a9a9852ba23d0711d23645d4908e91726650c719572324341f96e0b72328b84c8ee2cabc83109a41c26493135684a50fb35c8189a8a54ec165264a55644d5491d622ac219622c42841c658a540c4f2820e41d94316613231d170c60c4c288f2363444a83891248823c871164a43acc72922fc6989a92f0e249c911365686582941dccb0da4c8474992ca6b91908b2dc568528d741c195490429329484933c2147d08926c758872ac0da678cb23218e1662366b91318e43c8c8910c75649385f11e10e32c49a5218e8b99e3ac4d9321421247b04593246c9789724e4a45f87b1760bf4a44d46510731c45cb711e46c2688533ca512933a1dc4790715a1b4248910c440c8c91d1223ec8b8bb1160fe6387b0fa2849d85998a18c98a920429652325246393241c6b8490a54a43e99e0c436956052a3641ccf122c2823a27ebb85f2a244c41d810ae4f48c83f264879a104250c8b89133c9508b5042c8ba0a133c24433d2f25234c4d8e323e3ac990b22525644785929435d1911f2526884bc912ac9f))))))))
(br 78
(br 100
(br 117
(k 7 26 0x1e6a68c547c708a11c64dc5d9532c226a4a8ab28e46c6b82ad1b26e384508bb28e6389589484aa568d96e18e2ec9aad61e635cdb0e70ad3ccb593549c142639d20b74649f0d10be0be4a8bf13f27cb58a111e30a63854cc746c505610f32b425463a6e3a51307b1b65b4959272ae2dc9e8e92529d85d8d115655c7393f1c62dc6588d98e27d2f15f0c72dc9a89f24e4ec658db41450c4a94f1ae27c5f8d117636c2dd2f1353ec4a4e90e138d0f)
(br 112
(k 8 26 0x50c22cbb28225c2485d8da15c6046907b1e43cc6106d90f2b49791f0c20d42ec7b0f25386308f23436c9908194e23c4f8fb25e38c8786d0f2234a68851327385d88f12e27cbe88d10a534c509da3e4988798e2845686b0f25bc938bb3eca08999124fc8c87318a29c0b6458733cc5088b91e4bc3ec7b09f38c2ec9598e5b88c9ae1b631c9387310622c4989711a1548c94d13e2142289a9765283cc6b86d16e8f92f1424eca49752d6584ab095b2a51c9794d282254799271ae40c5293d3a431c1a48f0da3a4188a126618c498951321fc47c4b87f2ac47c419e62565b8798c71a22545f0b71267d89794914a55c418a138c2acd71172b51b)
(br 107
(k 6 19 0xdb1e62849a8a78a71033551f0ee6288927a31c8290f12624e5f85f8d51565889a89544c47d2910346422649cd51b64143f91927c434e9)
(k 9 30 0x4d4798e30d516160ca58c52e654c418992d65d5411563a4342a097914e5851b0a49292b28ba7a46432d0506320a2644192f27c17e3c8b115627c638590793142a86594d0b22825e4d520ace8b8a3616114d1e487b3a2ac5f89f18e8685f8fe05431458834879354310b0971355750c723c5fa6a40c8f9792b24a43f87d1121440e8452be50c2c8c72e246c9908d13e40c458db18e106a18ab2145646a89aaf24c4d09412ea2148da4e1ce1ec8d8c710a8c822e9a87f1193cd9d13e31c7393326e4f4b989e865ab2428310cb4a418a6a94343c22e9aa5e12945c9a9035c445d0504cb3a5049787f11a5c418a1acc86581898a49ce90cc9964643088b9e64348794325e46c4c87b1f627c718db29a31cd106a8c528622e46ae239ccea06659330ce8b8a726e0eeb08990cb36c5845f8774fc47d290e74ac47cb092b1fc40c7b4d49e84c45fabe50d1b0851321ec4a4cb4644c4a392927c17e234caa2e4dc3d94d28636c4f88b2fa3ec7191b2064f4d109491946cc70b1414354a199d2c22144791920a5cc36d2926e1ed9914d1e61968f8d4a3631c3f92b43447ce9604a51292924648f8a111e3a4a987b0ee27c7395a2d64d48b96e06aa6a06d47c248830e64696105f46449c471565d8630f31966287985f0890b6528492fc3cc1f9472661f44987b1567186aa1e1161dc294bf23c5086a92711a55ca181554d2ec558bf2325885f85f9961f46294310e234991291a28d8939d207d354868e92ea2644289520656c3587b10650c8c8c512e18a1ac3d90311a1e4a5065962499ce0554d449cbf11a21c4c8692324f89a98e19612a4395a0cc8be256164988e633e9a86e2567487b0621e432c4ac4f8fb282234850f61e4250d515745c2fd2b1a43cc4fa1a21a9988683e93e21c8b8ce28e504c70c718447c3e86391e17c4f9732ec4d50f14121a07e8b8630e62fc9e88d13e116958e90c20e64c90f0934cc972dd13))))
(br 109
(k 9 32 0x196604b392b2ba2b45893720e18a31d1f1ce5cc828b3a8229a35a3e5847189aa0e52c67d4319f4dc2ed0f14111f1acc09372969588bac60792948192e06b47c70a76112504550689c2b994712b5741c28f93322e3550556412f4d4992e22dc0c8b10c2074c0885062d48588c50f229cb595726650c5992f1122ec5b94d12e584a38ad20a284eb01e4a50921aca39050da4c8d510a286ae8d2073932184508291761a4449051a66c42497515a6a46aa2e9e8a085985b82498a2ac639530a52148f87d12240c992ba2845884497634469ab214a2448d0cc96e34c65a0a8691b04ca0a17614a4c8a115a26a6889b9c28f93f0e143c32c86a5e1a22488d98a2064ec828bb34c6a8428658b347c588b712e0c45d8495057910f1031964bd1715a3549b062af20ab5e51f17929c5084c9622ec9e9ae23e4d497a6207b25e2ac8d9072ec41c979352861e43e8912622b4c709323e6a88b9071a6354870709766b8488e123418e9a84510e2347393d2763548b8d7264354b10b11aa45c2643c887122354ad3444bc988e13148686b9050d746c8b9590d26582b46a92f45c9b52422c23e214879c25d86996610a41d7b20a26447cb714239c2ec688b71ce4384bcb732c4bcab8e1142a38658bb1a2588528eb1329d89a8b70b732ca488fa762cc2ccd31ce2c45095626a988878a11c24d85d88915629c2ccb725e4ec4f8429a239c43879132414638cb2b40fe658bb35c2244196d1961b4a48bb28623e9a86319543c988ad136284688d335529)
(br 91
(k 9 26 0x1193845048c86a9071c21c26282b4e72648d8708d347c8b11907ce9315191c62642c4cb07f1649e9292621968988d11f2943841f2367989b065a1e46432c7f1f64c45289b23e8288f8be4bc50a561aa25269931092184cc8699c25d432d5908f18c44c698ad2a61fc9919d49c998699261e4384c51354ec978a145c1628992712a162228f31314144689923e1e45297e0228952c4939d214a4c8c51124bc5087943429c988fb1352ec504852524648395d08f1f6194e70e744c828708d545c1e489aae112528739c612a4984487911734c7d21a1310f20ac69962264938e92fc262ab8e13ac9f09723c4a85939c428799962349e9311134a423c7125e1e68d90f0f34343ccb1099414384659131628b84282652b26a47c9988b24e7397e14a0b2628fa0693849388520a584b588d27a3acd30e721a748264eb11a1ec749262522c4828e12843a49b2cc2641841fc8b8e126438479574528308b209547c890e13a421c20e949d2384d50949353542c8eb1c250870a624bc0f2308d5061384748a11a6b790d0621d62ae114a52321ecd49790c539c508228613843853115d5043ac99a5e2ba2ba70a0a094ae28b8621c208a8c859083a264cb320e33848b92a0f212c50a1a4287088f9aa24c165311d629471895142434385052ecc7)
(br 37
(k 9 29 0x9a869a0a4344144f8869969391903549114c434a50cb1cc294b310634c75a3e14a14a718bf55c4149b0ab09927c458bb1d2434a18b311221cd71350564bb5049e94723e93a0611b0a52c430a0a2b44f93b07d2ec4888297e1ae4d9030a53447492617e0a517e4bc63905354a18b3176cc89b15a1969494d35224eac91923e232ab8931054ec40c9d9a946d1706899609711f2ed5925e52c478612064f49594a10d674248b149c4357507b14e4289392921e7486aa9222e4d86895a14932d0506914e49c7588b20627c948659628c9ce17d1d22c44d51f3548d95f28e40d310e7074a4e6a91f04594a5045598a23423c991352b42349b08b2c482881a3623614a65a1a1627186a83ba2e4645894123e5f89a8e94c417e4c8ab3ac40c464cb35c9488c8c511e17e4892912e4c44d8339ae2fa5884897618a458529c63a4b305f0712945f87316217e9d9410921cebe85994b12e1cc738eb1ec2cce313b34c2c47d0b324426c8c8a728e584528e31a64ed270bf3542c4ad0b121c5644d9352fa45caf87b2325d8738bf1624ec568bb0f2499a27981a29a847afa22c56836926554b389f1a65988510325e558978e71a253824cd341c4bcd70f320e718e91173548291b0831ae29c29c9f2d6156628e722e38c978b331c4a473a7622e3150f1191532764c50309da3e8ba863ccab8c51ae3ec9b8e72824c49d99957c4dc850e72cc6389493e2d64788ca4e112528244895643548b8f21aa8281a424927252df96b2b24ed2f1191aa25eac93758422c31d291a2878878c72067483449320618c54cf314a43c3452f13b45d1b2ece1)
(br 73
(k 9 32 0x9d8bf0b143ca4a6a2ae8f865a3257c8691b15a17e598568991aa9786a86b962a18950d723e46d030529960ee5d8c720646c7194925e68897a2e1aa44c879190cb29a589360bb2629a92f1f61fca188f21a1a4818e318e5245991715a3ac6b93e1362525f82cc55ab21e4a394120a21c9488f9d62846a84c95a0771ccb111f5544a49b32c45c6a9760992cc558a117635447d792522b52f15725ea49ce11350c4d89515a2c49d8a52062cc869d223e2646b91922e40c688e934d351c6719192cc8d8b125214abe88ca7a154295432822b43449b26621c4647d1564c4294eb1164ec2fcd31192ec45c4c8b312a14c458d227a74859a0a136344748ab1842c4d709aa321762fd7f2ee504464459621e44d406e3b94a7186126217e184184b34a44a53b0ad276252bea7a08a264e9095962829960b12362ecd112a3a4819311ae26c699aa09b3444f8d50592946b8912064345591a79831c4d41a9768c8d51421761768c8f21290a5490a13ec31c6a8d20f24c8e308c9e62642a868a521a4b089b15a5989d85da3e294e90bb35c2ec5691743ce1)
(br 86
(k 0 0 0x0)
(br 82
(k 9 30 0x65a82939132765343490f2621e48b1561449886320a1343490f2769a91f0622ec4f88287190f23e44c8ba6aac85d85d93e94847c8792910a50c8b863264ac8e331c32cb30b322e5884f8189170c2638971624c4828772060ab44c32c94a2e27d991353145986aaf2b8840cbb13531c4d57933221449d073842c42ece10e145c5f87091722622c5d95617e4f8938b22cc4502525f9964bc7d88b0f629c719aa0d547cc734445ccc891276d486388912227d0d0638895c49393b1a2314599033524344a4e146c3146888d9032ac2accb13545c38a32302176709993a42642c8d13320a71ec34a32234264710bb1a24f8ac90a13e758892524ec7489891735440c6308921c4648f1291764d897162206206959290c64ec1768c9171aa44c94a6a2f68f97e1191a253c9f92f2624ed572f244c93999133434e307735c40c3a4c52ac12f5653525631458845b324f4939770d138c6a89b11f5e49d868a0e18a2c494afa3a450c5d8b118a43498a2622e49c8f93120a3549a90d1222248d0b126a206bba32659e610a3324c84ad1736a31c54c9938a49c5ac49c990e24cc265171c2ce8311271542649709951c2448f10a3029e88b88690a18a4b84c87e5cca3b325d482ab21a251c27d1f3542765f855a5e27cd4869166434b88acaae2eca68b150422e658d10c7354308c543c33a13d2cc62b0205f3ccbf564d09b128225c4d4bb0d2414708b10cb1e413e3c88a196a184c98e157264708c21c2cca3221a49cbc9413a4e7)
(k 8 24 0x718708c7149384bb1c61cc4c87b224524690ab4a4a397910335cd51172fc598b5a0a11725231c879aa6588ba62196758588d50c7384384d10c51ae384a3a0628e94a0e1d68688f85f91f2648b87b1a217e5885588932c2ac490e35349894312e2ec599a90bb17e94a261c227c819571a22cca19171ce2c489a3219606a4144696621c708709761a2384891aa1a23852912939c23e32d193824345f8d72060849f9791ce2ec4a98a33a1a5590d10d32264c9294ec156438e138cf3))))))))
(br 72
(br 105
(k 9 39 0x13529cf30ae21ca694320e23c879130f64c44b98a174a38e119e414498790d510313e50c9886a9261953520a3ccb11056a429cdb0ac8a74d48993d262414a085893e3ecbb0819e66582fa36c8295910acc8e32647993129a8b827ce13443441f49f31c354a093123a0c45d8c50d24d81f4658f319e4c9561aa1aa40c658f320a9a9120db5645e4ab1072ec8b9312845988391f2863cc6d881833cdb09940d3516650ca6af226a959a912741487867a2645c6888927a4c4ad0ad2543cc4151d4340f31e49d86d8b150c448cf2b4b0833cad24c2b4cb11e564508d118a0d6564568b310e704474cb0da26e9f98d11d5cc32d3d21e35c3ccc52643848e95914224c6885913232c851352fa5549f94f18e40c2988b2e65e47993720e1f46d85399f12e40c838bca6a20e8f84ba2e1628285d95a8e8639f626a9988ea7a2862fa34a621e619e8393b2ea4c4a197d49cd55241762fce10e1344598c70328730e2a18bf1c62aca094d45c45c6d9471562fca68f31c631d0508f32c162458bf0fa2ccbe8cb1c62142ca3a1564f8194993144d4d706944d1911f1132ac2fc9f2d626a678af926534be9471662922ecb59471472565f84f98a21419e4592632c5084587319e6385389f05531c7d82a13533cb34743cd3121e434e9)
(br 93
(k 9 28 0x7983cc174a69163ec3ecd50e1504a50fb2ac1ed0512e9a88f0a626c3e8a68d51c223c798972c40343c8da1961126a8c511e538a08ce94a45ca68b20194ad29a44c878f20f258a6a1c41e4d50cb23a23c4f8ab3ec3086a8fa0db2363ca1a2b24c5570e10b22b2a689b13e1c4c50695057905d11e414678712841b641cbc91323a5289b0a53843e8c5236184a7862a2e6a45686921429c234ad0e24341d049c7093eac8930e232ca690d0f621e6791322e36c0554d55912636c3290d11a45c829e61c2599a92362b4d10a71e61f43548b1a24a831c22cdb12a5e432ca70694c417527136568475271c205d1a43c8b14d42c49b11a6a814495054554d5271624f4869430ad4c44d8551365689f21e434a18cf5ac3190503d8a7116569c20e44b08f15a11a5390d04b87226c956741a42247b18424e4d4989051ae588fa24e4d45902a8651165692608f2c4b58190521622999d0721b6538610fa5846b8951c21a86aab211e18e234ad2840d26a84b11a584708932ae7d821ca71662844f85931429c2e90d0592845689324e4c48503924e26cd15244d408b50cdb17e2ac8981c9e62866795a22e6287091e0ad39ccb00354d22c53ab20a522c898d724e38c478f3127254b106da0a8d8828fa10aa08658a70c25244a87b1164d41a87d0a623c294e11642b259c4789f0da665170fa0c2a08e213e1ecd14642944c44d893354288294d50a244c3eccf0f631c5981ecf31a5351352842986115a0f34d4ab12f13e15a4ac50a3a29c878c73840d54756b1e65882a84fa7e2cc6595313731ca185cd6b25e9590f11f4c45890339c254818a787b4d47d0a5434e9)
(br 99
(k 9 31 0x23a51c4c8628a73545690d0a541450d2f1ae2322326d9c24c47486a9b6314388632e627c990d551c1cccf07339c4d4310993449e89521a0c28b8629471561fc590a522445c9b0829326b84ca364c420e5288f19e2f2524d51492b4878a4a626a42b51323618a868d223a2b24486915a5e46293121426a738a9a0e44c689472ae33c82868a368c8689351371cc8b8d510e534a18b31ce708628399c226c6794327a434e9604a08528719312b45252f10744c45cd511332c5645991925e9589a9492d638c8990d50c2ac569f60709aa2e9d223e1368992f0db4ac828599c21c2718aca2e18ad48a186d9968c83e9d211726c598c53ec4f12b2a660c8984d9ce2fc538b32be1967d8989d21f6b99051070a14bce10e150c39c6d9c639ade29e27c978cf17e26a5597916143c538b095a226838b99b6132a48d70d54c44bd1f1491ae47c38a0a2662b2658db26251d5f0a515f4751b09794a25e4ca8623a46c2b4991592951710529a50c8b8bf16646c6889f0d133c89a320ab0a52cc62a36284ac88d9aa5e44ace90d54d423c539b670a9623a4d45288d933464b08850ad2644bc70913292b988b8be15ab3856a0e19e44859ab232c59c23a55942132709430be112528c53542ac5093529217c4f899052a32568e136c23c569c60d6384658fb1560ba509730a52b45994e1c22b4e90b335c29d310e72fd03)
(k 9 36 0x369965047085726a658331365343e8d103e14c388892820e43d8e11dc318592b24341d836c2a8e1344b311e0b33ccb08691123ec2e87b20e4f859959414194d710a1f623c3891f0cf45c469311361f46890f282384319591ae27cd512a16650839c345171b62343091b0626594a103474479270992948689526e564599050c63846b94e3a40f63b81e44c91b32c3690f10a5246b93136c4a8b10db2cc39ce10658e72a64743e9371626da3219643c478950b14ed070ae1ce4f80729a8a7294d50b33a42946587b33c1ec9b03309f19646c2c8d711e4c8e92261f42989b51c0e252942628658db38c4ec24d1713e464898b31c202c8e65291d11a264478ad12a2cc3488b8a738ca089b0e32c44748fa761322b841d1d1a235c9885f354f30f33a412a1326894a093264b109329d1b0799a2232568528c22547489b13e6797e05686930223d03276164a493132c739131c235c8287d8990e6528a69663a44a86321a27cab))))
(br 105
(k 8 28 0x19e8e92721e47c3d94322e1172841c95624c4c9670be43cc70e225212c87905224249510f26a93b02e9425d823a50a0e6d86791a252474838709b62f24a8711962244684ca261a42847d0953acb094d1165b8ac9e64348c811e0c8c72e21242a87b11f14e49c991b6434264891051f49e9332524ec8988d1965b8eb344132498d116e5f88e90f23240c8f84b0e2144b086929a50423a65a2e414b30a69123a4388791e63444d8c728e32c4a4cf08c9a24f4b883915d1a4509310f24744696e44cad03e8f347422ce91d62346b9130994ec67874a8e1b6a083cdb10e4a68791764c45f90d1661c4c5)
(br 99
(br 48
(k 9 34 0x948c28358992dca509933ca68d70520f6264892620892dcd514707e16471932229430aa1f44384c96e35c448b31fc5c50503189b176948210f623c498b887707e4a4992624145f8a71e411444cd55741325b87b176174b093117e12c538930421fc1d0294892dcbca8214410e4c8da099354ae9173141b41c85114ad489784dc9990525e4c8a10c6cc94d2868684c8bc89b4748289328645c95021ca14a4a08e218a4bc3191720a1b4228d51a42846286b91351ce90b318a50c49a9214a26cad11b0950ab1648e93239cae8ad11d6640e86d29235c389054642dc16e4396d0ba15caf8532064cc6d88b156236ae9425044187723228657c4bc592945d88c97e16617d490a52244a45596510636c8191f23a43ca69130a24148c9492b42b4528d210e1a46d08914a3e8979ae64822e569924bc828cf0b70f615c5f8e7126948679121f66a8bb10529c324870f25244a8739d66885b8a0826a3e20646d1d1d216e7388f9164c49492f2ac16e5297616e8b86d8be23aa4822cc50db17ca709343c43c5253328618c4992926c324539a20b72944c85294e2fc7391d38ce1)
(br 192
(k 9 28 0x1d61aaaf8a75c4b997746c5c4cb0556c4ce90f0a7a36c28709d20b235ea1a2608a15f1150f26c32cc2a320a13846da920e161443ca116e5946955f1361c46791341c22cad4a457c528708a52848d8db0ab0a146c4385522655c3e8b314a3545d992136568e30ab9f6236cb8a9abe5543e96e1928ca3a252132224b709939c56971286a682851b064a3647c708710d2534569d63549b943136142898d75744dc3851b2be14e8f82dd2b5346a83f9ae36c5ad0708744c8788ea321c43549b2864a828453a5244c4d94d29228e56a6229e1427088ea0e16eaf97b2da11d41c7d8e747c2850f11d32c348999aa12a389310e135c1425b85d0964c44993617e5c4a504f932295190c91f656a0a07385992a29c6a932054d084c8a20c42dc6919e33eb88bc9b628454d494749898a20a2dc348a543411f294879072d646c229370f2524b295317e324678951aa29c5d8ad414868891d66886d82252912b284b296e5b4cc96111314a6a82aa860b72946b0d53442dd051432262ac6d9472c24151912b434ae88e98a25450cab9192da2947395d32411450cc923a1429987d2ba434688950a52dc62a3613e2848e8a527e4cc6a8bf14e708708c552451c57cc94c517)
(k 9 37 0xa120a1923548996129a414bc88f14e36c838ad16e4a88ea9250c525191432942948921a3442246490f1361f42e9491aa4c48e9132323a470a520d12ca8d8bf2b227c295171ce1322dc679414bc39d1f1ae2367085ba3a16e2c86891e5240fe4c97325e2ec7390322647c5b9aa0b7344950330a52dd190b717c3545285ccb71ae2cc5290346c50cb093e5b423a5ba5e6485585b85ba5e529960b39564c8d116e16450d132321324a85ba5e8382548904c9c25592f3a412f7153d23e35c44d4720a524709071aa236bc8891d2508748892b49885094a4d9a92ce39ca091d20a1ec2c8e11063247d8e30ab22c4789309b27cb082ca0e0ab57d030a13a42887092a112688508a51125384d8c92cc32450a860d14a46496e1128c8749052b4310ab0511425b8cf15a1a2498288964c4759792323a41fcc91ae25471664282474b88db1ae52440ce10b24c48cb321d2348a13140e1284448cb1d244c7385b9aa1a4998bf0a614a64839cb32652918a2b44a82dca523651c628bf07196e7087086496e5d86495a8e84a59928e3e82b529192ae94904c9ce295190c914a9882651d2368685982365293d694b796e23a6490f0e2354628d726238c708ad4bc0e954ce11361dc7d93d15a15a2851d29c44cd109480fd292dd9f0a53246146a94d1c25948191d46c1f499065a52a38b8ac20e1615190b314e584a68892323255d0a13145684d92a1926888f92b13246c99a1a15a314cc8b29c298862a928b8ae90d2e2384384a708d9d653c9e8530ee21c318d70e2294c90c92b4a491909514e688d541479)))
(br 93
(k 9 35 0x184e10ee0d24785f0e65445f8cb0db154385431f6254898d711733c2e86324e12a4d817c8b8fb2b4870ad1e41e69484ad711e67492f0fa45ca08692943a47107d0c28f21c4a527c2245296e0e105d4a41cb6246c4b86d92723222874a260a4ae87d10e1b67586d8e92ac40d790e14c43848c89316e084258292261743e95d5942a252a8208b91252a0a36d291965049796510639c3b88f12e5e41eca70fa15c438451d244c75971072308528d21c436cd72922c83084d8f24688d9660f34648b93b25e174b88950e25244683a430a921f47d9410a22343891916e8e9313143a407929c7d94a664829412a22a2448710922c86d166574a488d56414a679291290e322c9e91d2a23ac629b614a1ccab2b227c33c6d92f07223462a0e11ed88d899614a7386d95a11d33ce90a50ba3e8524cf1ae314fb0708bc94a6d8610be26c898fb0fa5b82dd05254a114308b99e2844787112732c4dce92261427d95d5641f5491592347587497e35cbc844a8225462a1a0114e10a71248188b12a1ec9d90e184ad19e25ca68292e23ac3e8b302a15c3189f1361c24988d0e2164899411125646a9a212a40c4649f1660953ec33d1b16e38c2547192e12a7485b90619e598bf08b614535191968e86109f16e468949a211b1aa1ccb70a087b0724a8610d2164479271d2559711a22cc12a598ab0e67992909f235131051ce4bc9486111636c2267992f252414b317c10e32c5f8b74743085f12e4981743489544c8908d92f474469432843450f1714c411625c3c85591e8d8224b745c1649f27e1f69786d8ee0ba314e911b40c12e458772067985b90534417c4512f234e10951f61f67486121e32c5252f0db53c27cd13ac45c6785f0e2354818db25e1dc5f91d2325047489f0fa0cb39c8788b97e4bc6a88f91922638c2b8ee1f41dc5b14327c1068d87d36c1b6a79173cc5907d3ac1176648d8b2474fb294c9)
(br 75
(br 91
(k 8 27 0x22e28421c9912444cab1420fe7185709620c4784acc51f4c90c90c422e39c9793d06b1ce3cd2b0ae3ac3d9924a87988733c1d6598c619212a4595a0eb1166493e1665f8439793541f48c8fb196234ac9793825c4478bf0c64c4948b315a3ac690eb19644875a1a1c632ca513613e1168d8ab1d622e719c20a532c4a4af8f31668b9410591f48c88b062354ae8eb18a2527086911a2245689536c12c7081f86319ec187da8224c2282d91a14a3d8d512a1e438c870ca0153248909512420c4694d2264bc5984523643441489141294990a5099226279531ce24c3d844a821949d8d512a3e8468a526c2768684ca5249c9e941192234439190e31fc6781f08712487889ac241c47d1b1124bc5689b0ca354324954acd1)
(k 9 40 0xa50a51968c8b25c4ae94918429852932648e72ac8792f0be1f4a18a1040c6115a1342b99635d2712a15411ceb21a27c748630a507d2648785f2264344a8a11ae3f8648f207d3243083193238c4993123a11d38c950cb54425456941096265270871326d84c84ca36434d707f27cb30a524e35c9489f1f622c418410c63cc2a8792862844399e1172acaa88f0eb10e6d87b19e35c36c9f0f22847398a03b2cc7387909a24c1aca50e227a6b8770ae1944789f21a414678c51564683591315a3a42cc8d0f25646592914a4344c8d218a36c7494e07587d36cab07f27c8b86319e50c3890d0aa254538a10be1a4890870898e21e4a491938c4c859a4e5644a47396514a51c9d8f33ac4489519e29c3e9a21a22845993612f3248d95912610e818f323e39ca189b1d21266b90f22e29c23c6894a28438d29384114628e111940c50a0e12a224348cf10624c3194311a1549885f0a532c438d71363843c8a121e344d50354a520e689131125242e8529c61b43cc9f0d22b43548b0c9254748c50994346b8418869a238c4589f18a29d030c91030a53ccd10ba1fc7490d0ae224368ad0d222c499960293449b0c92ccbf))
(k 7 19 0x8fa3a358ab5045293d2621131e662a1a08687311e4c4c52dc9b10f1e6599290b7414498499a2224314e90892b436cd713e16e5f8739665b88e95a294318628a51844487b0d124c32c5726e2844785b93e35c718a48c516e5583cca98e12aca18c536cc9)))))))))
(br 168
(br 96
(br 100
(k 9 24 0x23a5544c48e9aa5c4c2838d954d44749513541c52d0f0954645746aab211f17d4ccaf11f25c4d50f2361562f42ad331ae46c1dcd507f54cca85ea4e2351d1352dc478ae9754642763ac989191265b92a1560da8e9952a649ca69760e34cc4757311f4d4ab90329261c878f312f464b31f447c4ccaa8fa61c939950954c49f9190ea5349e8b313e39ca98f344c2bc4288e8e68281f423e5595e38c8789b90e15e6a89b9ae29e89a6a6a43556d075abaa691b15d464574850b725410a9988d1660892accf8b72a623435d474d40fc9512e2068d88d8ab53c1ac5951b2f444c3ad9307f1f44bd871962aca796f24e25c818bf1aa71a3a15611f54d1d1aa23d052640db5647392321e1d6718509aa2b45d4952924c4aea6a46c4c4ce898abaa68a690a32a8c8aeada0db4c5052aabc88e98d21c1fc6327e17c8793138c5f87520a4dc54cd70bd3cc578ca8b3a3a4ec9e88ea624ad1b0bd0e616c988932ba43c8f8751e6414b709aa3a634ab0d727c35c8f13723273835c958e3474d529c54c7594727617a4fd051462dc4752b14e5242ec9595e40c474cb1ce09a6d81ed1b35c2f84fd3121e44c8d91e2265253712f2aa7185251b12a2caa992b27e36c558959532064fca4aea4dc4794d0ea5747d0518bb09f40d1d354fb)
(br 152
(k 6 17 0xac83a9f61d55912a434caa3a12a6a8291592363cc8689f1562dc6a91a26a1c94d2ba4cc39ce9055a3a5a84d9354144d579)
(br 116
(k 5 15 0x3e94f2669a875899a26ac9272c26a48d8b8ada1e6a488f21e0fa8697a1ce488fb)
(br 76
(br 142
(k 9 25 0x11b16b4bc5245ad1b48c8991f14d4fcc389f16e2d62dd0d0a7aca6555f11b4cc2dcb086d2469a85cc818e634ca68b535a0fe8d8e32264fd530b721aba8498a996e48ca48918e638cfb4349d95b29e534ab90723e59cbd99711b4cc918b0a5e4f4108cca7e21a665c910d2843ca0a14b4bc39865aca5cc8f86d13e40ca995718a5f483ab214e1652f451ce322649d6b0e34ac818ce8b54ccbe97518a53d1910323663cc390526a694598b588f8d644c3f8a70fa3acb18af0b34145b91b12e25ec39560ab2ccb513512f2ccce89738c47c5ea9e26a2564ec664c48454d45a89b5ac5bda31bd29c2d54f14946c4b8bea6616366459a0a869e612b12b206979c61745b96729a29a8997d29216a3a90518a20a758499961664389f2ae738cf86b8c61a64b8fb20a51c2fc524af14f35c509951e42f4869031031e47d9c6206998ca9052e69f812d1b28e4156b0a4a7e4cc838fb29e4f4978c52c62fc51d350f34ac2f51f2062c640cab1270963ec9f0fb0c523e41c4b2066989792b206315a50c51e638c8766426c4d50d2ce47c1152707197a28c7d8fe17eb188f9a65345087224e2464ac6327a24e9d8558e34fc2548194227eca8414f32f45343e9a60fe7db120fe49c49c3939cd5)
(k 8 31 0xdb14f4d45590323647c5951912a2cc4f95d0410d52464888f9035652709109e922624db20629e8f96528e09136c22903464b889513527cbc95d35c46435d892b2a686d94f09149ca391921e46c4d85d1f411a3ea1a05b2c6919350bd49d3d08a3444a9a50da53cd50fa27c9597537a51cb28dea3e43cae9a90d54348ca922ba4144bd1913520a919271427585587d1053ac9e90d2dc4d4465370ab47c3994f13735c26e9aa4620a26e0a51f196284eb13535428eac95e2464dca3a92156354578eb292b684f51938c1d636c912ba8d8538a11962dc5585e9d6156598d115d38c4d8af2da46c428fa2762926aa1a7982bc5a8cb25eac8732e21e6b29892ae156a794729224e8f94d0323549d89ea1e73826e8f9732fa24c7391b3cc8c8c4a8e5c42ac68a4610ab6839cbd2d41355755927c4d4c513b5344650312a43513))
(br 172
(k 9 29 0x10f354082738d52d446815e39d1f25644d6b05184896a5e5c329e5744dd9f0933ac5385595e4cc5ed033cc3549191a1aaab88fa5e0f344ce30d543c3ac40c6aa3e6da6a51c26a226574892f46a8c553407d3553516e36c8f90f226215071430a713b2f53511f53c48c6511f1242288f1aa26ca690f1f68281e8cb1c65a8fb04a18c3e8d51b612e1fd530b50b45d44d1765e8cc90a1aa8186d8aa2342e9050a69072ae266798a70aa3e8a103cca996a39cab0ee5d42a90326a0446d94d18a4883e85a9c65786dafa12e4382d47510e2490516425c40caf1d64149a8a11142ca4d444887206354e30ea1c8354452ca4145b8b51b63c8224ab15e26c4382294e5f44ac44aa641c8993e16a164828758cb1a62ec8195311a244508392f4598db05e9aa3e8da105164b88e311a1d41648288a5f42a8daaea0fa9a84907d224114d50da39a3a054cf311f4bcab8652d49b9672fa654c28e710a23ca18c28b5574bd0ba23a6d97518a0d323c558cb0e655c6d822a3a8294d0b53ad19)
(k 9 34 0x2c65a9c67343986b1ae15e4bcab23e46d1d21e5e85d20a26a688689351544d44d4bd40c46839c1495532a8e92327e344475053ec474474ca95314634c8194728626c829aa43c898710ae23c7d93e0fb48c8f95328641cb590f25646c439631d6029474439632a65ac8d8eb6f49a9b626aae8558732aa38c1e82d0ba23417a21d1d09a16c3185907a154090211b4a988fb7a48cae8d110a3e811d36cfb654879052baa682360b655a3a5e99513e48c8195330a234828db1a2575a9624890a21e411f21e38d3507d2f4109a90b892b62429c354bd40c9f95306a8fa9a8c48149aa46ca98db5ac4d45594f2a61b47511b3ac1d44ab528e87d91a26a828d4aba4484526626641420a9f8b2a064ac3e8b729cae94d144474790474b097d1e64d4328389c643c6a88ea364dc891735d48f96508f554ae855246144bd16627c3c96ae885388d8e718a13e5a96112a38c584db091234a9a3a2e26893309a9b63e84ac29c9325e3ec6d9534749b93324e614ba85d21e5f42962ce719531aec48db1a24cc329612fa57c9b90f4d49197a05e9125f4959351260128184bcfb36c2241906d08426c6b8f28e88e8db26a40c978911f62885a8a72bc27c818d71b65acbe9a510a1cc489552ea14e9a8af48c998d112328e4d4a7829206344d8a4e594d52ba465491895e426a448bd02ea3a6a44f89507d36c474134b507a16c539030921c41083910a1b44a8389261544f83ed1d13e26c758952866d95311d6a43545d22412b26a5ea3a46ca19270b62dc388b20891f48d2ba01268b122363ec7911d534bc89107591282a1a0b50d51b643c5f8651e49984497a23647d0d1a2a4886aca11275844b5251c8983929a414cc8594a7105474ce8a116a1f4a690d1f6234448d57456d))))))
(br 100
(k 0 0 0x0)
(br 72
(br 76
(br 134
(k 8 22 0x2fc6284749332c4d8b31d635c899373524ac51caf2f46589b8712d44f8a71664ac2e82fd1d2945e46a9a214a629e616a2bc5f95626a4ccbc88da922929d9b61472d68e8a52ea174d497949c276bc875ad6594a49271b65d4519372ae7388d85eacaa189a9d21ce4d4528d15344ac4742fc538ab1661c49714626c628af29e7989b96b5cc3acdb13726a9d88ea9a2764dc8997550c4749ba8e1aa39d270e73a55905596b58ca785b2ea584ab93b2862cc46ceb0e2344475591754d48788ea4e53505)
(k 9 29 0x30a33aa68a09a2232414bd11920abe8a6b4a5242f54f08ca4620a979ad1d64acbe9590b0a32a7ada185534c4a7615e0af47c959232f4d51191ae368598bf3842b45f85e96648c758af49c5a8828cf29214a2d45246ba5e4fc565272561b6a0879919246a98730cf27e8982d11b5d4bd1592920543a90515a4bc6d9c224e2a68d8cb2b22a68983db4a1c6978828b324ea48a9aea2920b5193444ec6b92722633c7097d05a2ac3291a12f2824ecb3953166236708db0e6828cf1960eaba89b905564558651b435cb397b16a53ca09590a4a3648d052a63849f891a563a4839aa9e811e3cc7094a26c3e8752bc6949e96629c5f8ab12f2b4534651a614d2f46989f156694839aa27a65817eca9aa5f4a992f16632d490d11b462a061a217a6d92b2061b4a793f3322ac658e929229c504bf16ab2815646c658652d4818a998a654315052c22b5991670fa27c3ec8523e6a9190730bf3545793f0c624c598bb8b32d432c590c559440c67979166074ad0b31742cd055243ecc5851a3659c8fa9259c9f82f07e27c678e722647c2796f24e25c819661660e27181f27e47c7994a20a6645fab212f4142fd1b48c664c510523633c73059a36ab897a9a04a414ad0b507146c2d0739c62d4cb19703b9462bd6b1472d45d4ad09586e24c9b0d31b4314e71233ec32c6304f8961a656a7e6a97a8e88991f082a5e47c5f8628ca53c67a6e19e958a7b4a17a93859a1e1e68e8ba9a523e534d10bf41c34c8e88d14e2fcad033c57384af05723e5a8cb1030689968f88b1ae1965e87d09f3ec2bcdb09f0fa6984b96a12e21e518d11b61f42906329c1b64b98a23e27e7d8db1d240cad05aa3a34c7d8db1ae49d473542cc5f8459aa0cf2ccb51ae15e5286320a19e6d89f2ad35))
(br 112
(k 9 34 0x97a6a664f320e2e8bea9a50cd888f87319e24c47cab15a174bb87b11a19e7393328e4bca68b30cfa6a4bc8f973206234a3a46748ba8e96244288391323c34c5d87da3e2546794735441ce30d52760e46d8d117a3124ec56829072234ca8db2663446a94d256bea360bf3a56d05a90a8e89b8899d23455513506a5f4b69655042fc8d91d414354564d320e48c8e91b1c636c17e4a90711e27c539d635c35ca319e1d65285f85f9aa4f4d10154d52aa9e9351ce1944f85653547c8e82e86d2f4508c494a5d86d88e8ab2f4508ad105344850ab236414ac93d2bc07a5e8a52661543285920a2825789515a1aa9aa9a17e354679d2448978d518a2f45f8b50d541d0f048c27d1f03f0d651d2b2c29a92f06519e9388d3a46d8bd1a229a1c86891f5245245e84d06a1b42a87516ac484491e5b42150518920ea08505891d24151b14d43c5ad650ad0a471b524d4d29ad332614998310da33e5a99531a5f4b28a50525cca396d20e314d51661aaa68730af23e40c8994d18a43ce90a52544d55511e38c8d8db23a414790628b20bf16a0d66894d1b62cd1f2c228c355230c520e2cc68a4e2b4354628368f281889a8e1372463c86a88329a22c368a11b615c519272ec59949226164568aa176314a68ad2924dd0f06a96a8ea6a2ea8d83cada50579)
(br 60
(k 7 30 0x3cdb52aa6c4b091b2ca534ea8cf03a6149e8ac8ce96a49c518d13546d85292e40c328aa1accc94720a1ccea9b12c25353508eab22c85292a33ad480b527c4682a9a233e6d90312a51ccc8bc84a6a9130d1534399b10ea414bea6a434b093d69439c1a8c55244d4ad0569aa0a28e8da14a2d53105115a8c8e9)
(br 116
(k 6 18 0x4f493a0e47c398bf26e23e738cb16614a868564d521a18c598951565a873a262469984599e11f354fb4d420e9aaaa27a24e9aa9218d5654d)
(br 70
(k 6 16 0x10d2f54930a5346892306d4d4625050c4ab25350711d314344650a133c564505074dc6248e88ea9a50caaaf20e890ac4a36142d88f3)
(br 140
(k 7 19 0xad2f21c4428cf2c217a5846b94f4142c99d3620a43087d093a0a6891b0529a22554d14d3140b25e88513e48c328cf1a25a820a534918cf3445d91d294214a697a23ace83454d5945d43914d31435c2f50523a194628fa29a288a691d20a074798c214a2f4b5504ac94a3145a91d1560e44a9493a210a5e88eb322ea168a08d11742bc5e9231b60741899923a2d4168951c43625a912194534510a558475)
(k 9 32 0x12e2d65597a1ce528ce8b50ca2144acab16b49c9b98b29ebf85f2661dc938cbade5f57512b38ca38ba85ea3aa085f4bd175434718a27984757d54c2824cca69e61e69a9b626a8782e89593f2d639c6d9031f628ca688518a1ccbd1765046890f4bc1e68e87348c18aa6a8617a9e8a699e29a4f48f1990ca3450711f0bd474a18d127a27a9190f21a4ed051275242d51b3621e632ca09852260baab21965a8bf474c290f38c2f4528e6254175790350cb175350cb554282344f34142b279aa605d52489afa23eab8a08e350c3445aa0e206524da91313e39cb291f23c23aa79272865e51b11d535890f30d15344d50d15614a6d9550d129a4346daea25434ca13621a28288e93520acc9612360535649a834486ab25a84fa0617e3f89794621a508d3086ab22fcab0da2542549b1ae6a86d8a09e61e68687b14a48cb586a8e255c698eb08e9aa4dca08eb4bc4753d11d12ea7886a864ec2ed4d1272bc23e29457a0a5348691e43c5051311d26ea48564d51a63ac8984b8e62ecbe90f142294478e332c8d9b111d236b097a1a623a9395a05e8bf4d4ce8e311e32c5a88527aac941159664564a6a0a6c48d96115ad488289fa7627c8f8b50bb24e2d4689aa2b44ed492c651c20612aa08c09a26a90548c40ce70db1492f52f1411b6be8528579a232cb393f15a2466a91f53453c97a1e23e14148d3d1c62d487ab227a47c6d9d62aa48d130a1a7a3ac9394923e958745270839aa528fb0e644c3e8d106d1e636c978d72f436ceb0a315c5786a96a14e36c750bd15a8286aa1e9a8126a48db28244cda82d27e5e91f19523e8184aa0e0344f93508b1744d4a307d23e798428e617d524a129a0aa5685e8cb14a55cb584b9362b42ec770872d44589594e0c62ecdb0fb27c29c4a9461162d4b197e6aa3ac49120a52ea14a5aab25544a90523653531)))))))
(br 112
(k 9 33 0x95812c9916e23638c264558d31420e49185f9c6174499b51645d8d535221d2b11b1e4bca3a5649b8e90c547c9d87b0f228c6b88fa0e4bcb08ad0722dc578931071a644c5b89333c5f92a55c5d8490d338c7984c9aa56425438d0723e44c5d9421a61328f86a9422dc4595725e28c4dcab09743cae850a0e3ac4dd130d538c0f26aa960f25d838c7939c4993e9a86a87491f0aa164a48752c2255355542642fc3c8952a650c97a562ec6b88f1aa58cac8e926e9e8264ba9852564cc938c55243c93114a17e7493727e4d4ac8e72261353cd1f2862365249aaba5542a69191e1e6718d32cc2364a847c578cf25e3544d8610ba558850ca21c254a1a6e38cbc96d16626a13e6aa3a23e0a88f0852ca8d9321662893d2aaa082f2878f249cba87523e164368a512a2b44299931223c8d9413441560fa8992f4d4939232ae3cca191b2da38cc481f9894744d4d50d523a44ca105fa36ae81540b250a922ac578bf16e8d9611aa19489a7a13d0b24d4498c22147514a1aaac8a09a243cbd)
(br 106
(k 8 30 0x5644d4e94ac7995d0fa26c36874a825544d4ac9124cc97868a36664bc84d52b5241429384c95e5e88d92335c504b68d1135264a495927c05d564a188325e5e4498b721c27cd715d1e4ca84f94a664b69491a65551f14711234c7d92b1ce4dc999992f22bc25c992865748794907f46c4da1a2a6ac90e2fc798e3246744a08a71715cc308510876248d97a0a45683f0aa256458624a39411564ccbd35c22ca52242289f15921a184368bb1ae144cc92b1e40fc4cd0d1c44d427c434a4896146919ae56435c6597a21ab188712634c6242f54926c2b4938cf23e34c4fa5608a46c1f9162c65293233a26a16e4348512e1fc4993e0f4308a7176bca3a09f3a531)
(br 121
(k 9 27 0x7510d1a2528ad2c223c8d8ab10d13d5642fd1d2244d56511d504434ac8651c623c9b8b315627c228a12f224868a9246438c2acb323623c9b845a3ac887135210418cb326e86815e8e96635cc2af213535c9f05921a2f88693621c1947188f2944d59508d82c8d7434b08ad2a65d51d10e294caada11f435770e306295623c9b94127c8daca10e0713ac4391b1aea0aba13716638d2b464067ab220a82a18758cf1a635c4393711e26cae871a7e4354912b20e23a8d86515650c47a7a4c89a96d0ba26a4593d0852ccbc8604991e42a87d0a515617e7193f0ba54cbc95914e1541f89f47443475046da52ca5543a89f4754909f166568a20a54346288689a93e8f92714123ca392f26648c8d86d2927480e258d1d2a62564d4a52246249ab32256b68624284cea3a449190ba112ba9475644d53715521a4d49193735c32a5c486893224a39350ba465492ba2c60854ad0d05944c9191f07f25c8c93d0ae19126d1b1194dc4588fa862361268991f57444c4d92328e5044f9652ba4793213d0e34744343289b2948c854d3d2ba479321427582648b12423caf050a3a434c085d5243a88a13223c529191ae2bc1c8850fe1d4b30aa13f26e524165352247d13513d2322255910d26ca49a20934ac1f53527a4cc5049b11b35c35cac93549c9792309a91249c3085293223c8d89308a284b6a3e302435493a4bd)
(k 9 30 0x9da5e524c082d0f21f4b28a4aba24683897ab253c24e46d2315a32c8c95e14a9891321a10e2c212f16346cbd0ae20c1c4579c610a61c5111b1dc9188b6241d4a322432c44d1b14a26d0d4ccb74ad1b0fb4bc15ccf04f19491865a7e10aab88daa613608a7595319ea484347b35c07e5251b6a4bd07da1a5585b87da564393214a4d57905d853c8913247d2f2f4bc84510e22cabab232a264b08612825d4ab8954641329793e12b46c7912f2d654c8f8290ea57c4383b24655c3c8294cf07948d1b1565984fca510e0fc5d0a12b446d0747446c9188f3444f4528b6ae6594ab8cb15e4aca493121aa18e91550b738c8e84ad572628694913b2c653caa8d111249c919351263ec988872a63ac5d9790f247ca08c519e9782652f21a9b88f9560e326c23e4c94943438c4b13d3442ad350a54c42945510d17c434a19571a24bca48931127585590e6584d95a10e196528a72865b4aa9371664fc32d2711e226ae852976524919310be15e5f89b25e43c9e8c53a4e7)))))))
(br 174
(br 96
(br 117
(br 121
(k 8 23 0x25254ca491b2322851310a4fa322768f8aca6e0d252cdb0771b613e8c8a148c1b694a9203a2cc41564348c52ca1b5a914905a1a4b297d16e44cd49520bf1b62dd2946c99012c6da522dc994349884d8bf16eaa834a9a26e5e88da7a1364a8498bf154a78bf09f41d3515a284429a9161232959312362c447c5ba1a1323b93d1235244dc2dd310b21d43b93527a4656504fa3213e4e93123e256918a1162ac89892a26a48cbd29c23e24c918259669487b01f93e39d350932c48d88d97a4344a96a2b21935941fc4f8ea2b2ca89b0da4c82096a5548d93d12a14e2a8599133520d4a192323e5948d1492f41d54d041434d1073a32594589491350b746d311494eca384ad1f48c1d45891944c36c8fa7e1326886891f2f61426d85b4db1a23f8468be11f2a4bf89b4ac194b1157296598e927e1665aa5208d25252d65156162498850aa5545aa1a2f47d)
(k 9 26 0x948b32aa5b4938a920e32c5089a854a468f8690a9aaa4d4baa621422a4770a3127464951354ec1f42cd1f236254bd04127c13e948b330a50c4a4a912a4fc9d9753ec46d471334f446c2c464979129564549322469e84fd5946450c55093236598951572864649f199166aa85b92716223c2f5291562764f51b19613f564b6a325386593d12b53c27d3f3eca6a0a44c2c22dcb28a12be52d2926e49cb5943236868d109492331e5844a50729a524a5932082a524d4992ca8c93d0af93247ca194d434988266829552763156d21a53498863a4628c5ba3615f46c8f9192862a98e4d49994329a4acbc8a31362dcb093f0ee2524d51913523ea788d11b15c47c959352469889491f0874648f11f5dc41d4709b2764c4a4a1a3e84c83aab22345e93d236434d136c1a25f53514e5bc478ab2a61f4ab9231330fa9493f2766a4828286ab93f29c4a43b8a32648f91314348ca78d11576a44a47d15627e54d950991351f54d46455ca1a9223e2de91a622522868ca4e738898bd2d6264b5))
(br 107
(k 9 27 0x1551e648c6912710524e1e6698d22a52910d53441429d1b0aa5e44c9293242c647c6915249c2c294a66266748bb3329a894a260c510a538db4641894d44d56124e8c97912741c48d493521772764cca5a6a6a4af84ccdb1952912924e48d1b15f1268985551f0f34a50d123252478fa17a1f44f85e8964344c96a10348cab8bd126246838872eea48c913e5344ed1f654e895322613b2f52932250ccc88fa6a414b89793544f4898799320c72964c9292063a5351612525cca4817a948124f4a5a465a852d3327a154c906a8a9a6a8f94e14f3cd1b0c90bd0aaa989f46429c14e4f9aa1dc5491b0d505a5e84a4d52d46296203a8aa17a4487910a264a741417a9a88fa66644a4903554324949f613b4a432479a6649c4a4190f6126898852368686651f2c2464a49291192642351b10a314aa9070991f68687da0a624db08291e2fc4f97f2be26a29d1f1355e44d49da9e13e8390322615f4a533099932a586d8f226a0d54a53355426a9493d236314a90798994142c4756a429ce91272466fcaf97713e24c818c50db47c355335242665e45328e524c91493ec0db4cc8f93f24e949051f63250d1a436c464750f3324469131aa23e9188f2365244ed0d06a93536c939191352a4468518ea2ae5984987931c748b54a44d48d92722648cba99132a3cc4d5192f47d5b45c42be7993b29ca693f13b23694894a1a3ec0a60a69191b286999b61f68988fa6a2d531)
(br 100
(k 4 12 0x1e629cb324639c5488f13e518850d21f46a895)
(br 137
(k 9 25 0x15712a4d44a446463975143624afab21a44a5351334fc8f97a28618e9a89b2763ec998a9a52a684d8cb0f64d49e9611591623e9321524f44a4bd3522546291a32a4d44a49a96e136638fb2764f82d49a97a17a8c83f9621d2d489aaea2ea9e8c52ac47caba6229a4c50d2beac9564ac5d95328e45cbea6a0e454d7911f48cb989aa760aca669a87928e5cc1c91f24646cbcb7a2f2aa85b535584ca9570b9a464d90d0ab13324c2ac564fb2dc31d232de57c5b4ac93727c344bb18f4d456452d7334c6543e8bb1a69d8b697e1264d51f4a44cc8b8718c72b2ab93512a989aa18e4f42ac32c930bd31c59a6a28cb783f13e2b231c55d291261c88b8aba52d484f855926ca83fa6218e1fc819291522f45989f1324f4691310b54a48f0a324e4ac71a4628655c7d93116628c6396e1534d4a793b2464cca1a3e2fc4a44a55923231414d3b1332d66548c899a863a49b99f1330b31f5032629a89a8932526888b86aa524c89a9792321329496e15624c638c51527d8718a31f6918e67384648517b4a4264b51622542dc8d11b2ea5e8949aa25250c9b91f2763547d27e27eb889e8d201d4f55507d1aa4a53117d2aa4dc8f91b27e86850d5907d4c46a9295342f47391f2e25e4b685e96a1cc8c8b692952c4fca5a62166ac93b4d4f3)
(k 9 27 0x16248d1706da2e3c90d0495e45251b14224c42955069a2e948aa84518a31c6d8952dc5a8a6845c410e4b69493226644a8b10ee0922dd1b1235e4be959354236214a193f3cce90e32a42463187b03fa0e55855a361aa11eac8718fe41499a2e16613c4cd17234354b10a394b2849f0ac9c68c8bf15928e3545f05a97a254588a90ee2525988b9424ac81832d194157d1294342b240d234c42c49e85ea6655486850a6228cb712b1290ab4ec4d5070e748c8d8aca321525b89aa561294d4a7ada51ca18d8a9251823651a526a9170d12364fc9196f14e57c8b88f4f43621f4b28b13cc1f42599622e4a4d323641c1ce259aa03a9e6698b346422e5e96e5a90e9385e94d0cb21a9494716e21c1b8918b6634ab886a56252a788692631c49cfb0d525231c7d93d2d6264a990d28e2f482a362466d84a4a1354be936534ac9932ce0b61fcb096e2625889497a22426c990db2a44c4e919f6244c4abb521b6352798b72e23a4ac9611326286d94717a2629489321a262a498d29a0dc2d8c753c3a90545c9a8e727647c69)))))
(br 84
(br 112
(br 154
(k 7 19 0x1370a12aea98f36a46929a224369431e64f8a695313e8985baee2c45dd410a1a26284568c721e4c482af235245d6510f18115a41498942cc88b92b2ae7488291728266474a4e2c20531b4448692b5290bc8a11a44a87d20a45c6b9c929a0d44c8213323a445175071a1e52c9f9575347985b9921e68b82dd2b3a49390539c2264393707490e2846ba4e0fab185912610e9188b89395638c919292d441ca70612b46494d0972fc6750f0d2224bd)
(br 130
(k 6 22 0x5248b9432822be63a92282478cf3165dca7834549624d894d24e3629d8baae21e431cbb30218e5086049db1248cbe97155d1b0a1324bc90f)
(br 90
(k 8 26 0x114b888b84d12d7522e3449f9330bd2dc6388bb320bd2dd2b11310e1c899aae36a664e704296e8387488f24c63cb316328e55c8393324e9ba82256c08a18f319941c6a4aba3617a4993b14260456a465e42822822f4264bf19e2c51b20e39c5085e8fa24811ea38ab1764286d11b2465e87b2766942f43eb5a17ab59a1584504930afa36cca921992f448d891262843e83e9c65e4214499d21e5550b290a2b531089825a360fa4dcbd12612659a822ca26848c39062114952aa2843c8b715a16824ce943c2462ad2716b1230bd5248f1a25cc0664999e57ca7a3626e24cf330255c46c689174ec1268baaa39c508790c743c56afa10a16416146cbd6b46656502f45946d890ab17e7985e8da0f3214931ce10a5086108555c072368852b42b45b8f30241b4124bd4f4594508e705a3c8b116135d29)
(k 9 27 0x3422864f42de5f54946c5054d724b293b2262ca16e87836a2e2465049da3605a4c86b91b262da846c56aca5acbe8890f243d713022822dd3d0931ce51ca494d11254cc0aead489591324e4ec798bf34a838504715b52fad49c9302114188e721e5d46a54d61448c5cc919312ca4995308a49c7398121ecc86d9751533cd79077276276a6849d4132e3446d93f1e62dd752e211b5052b2f2674c08e7226694569656245f5551172864dc5f51b1d662ca788d97d49c24d13149534c093b11243c3c8455842dc4c4c70ee21c228b10fa4fc46d4726e49ce90e928429211b3245ba2eca93b0c722e38c9ba1e2cabc8bc8f344c115990455545545591b23474823d2710728633299a262ae8b8a9a761767485ba621269588992361448d4d12324e4ac7393b1163ec989561d255c8b94323448c8bade0b745c8992b12636c919e659420ec79732fe17a5f864a622ae228bb11a6149385f8e95942fc3e9431f622c5d96f4ac25663864a62678c2a768d8594c907d2f49f8e713e31c4d8d32623ec7988d8be4ac898e91492fe554c297b1cea38649762766d8a1ace9ba82594a78f32762f4b72961852dcad26e0b75944b10f36c0d26245f9992f2b283d1923459d0f314c55889a8e2ca518c0b5a3ec9193324e17a28c1ecbf0d68a68785598e35aca8638f2282ab895a2e4c46893346c2f47dac211e29d0701e97a55c5192332a33a468d13123ec35a3fa2e08b41d130bb16e2fc648bd0bd234150451e55504104114dc94a485))))
(br 117
(br 152
(k 7 28 0x534f32269d97524629c4a8770f644c468bf0665c43189318e8d8939132dc0faa686a0c92ea4a95a32c18e3cca4aca314ba864b3e42864aaa1b624e649ce26c36c649230b10853251b2266654117f29a1651346393b19635d1b05a1923cd571460d4434a692b32a468b10c71c4be8db4a43244fcab9e62dc589431b649d3511323e748b5)
(br 62
(k 9 38 0x1074fca593325639c9b897324be8e32a6192ab8599a25846989f0952a6214a097613f1ce7994153447d4318e2d4518232a0845324b098129e2d4aa9352dc1162dca6a0e5e87988c8f33025ba2614147c8985f1c62dcb11420c93526242587b2744794d0c947c6399624e74848c2ac8fa8223c509e6274658c720e4ac5e8e95240453cd1312b4d46494951c23e799812924ac918e32ae4cd3b13b0ee2845a88511e32c749472aa524898b123e8785dd4d1ad0f349c3b9bd2565b44ecbd16e31c898d1196a0825cc95545349516a53c87a361353cc738d12da20e5e89a9073240d2d6b2a17f47c604cb21e2f4caaca1963ccb68712aa324b11953021a4588ca9b657cb689b46c2f4b54a41e69482ec688d33cc918a70be27c878b11462dc5accb0993243484dd811464a86597919427cab1c69a8259d212a38d55236468b29472361e65b9272525545aa1a18e1074a4bd1a62ec6588d90f2dc33ea3a5616e314598f328639c5e9b6266ba865a4e1c632c57d1b3242dc4a45ba1e282658e72869a8a0886a36a680e54726c38c5ba46292324558d31761b6838598bb3cca686393e0965893516e1e67387146505)
(br 52
(k 9 26 0x7393d23634c5e8cb0ca504538611752c26289914136c4ed0713b0c54645e96f2c223cc489320e46c428159352de49c9b88f5044ed493cc26ea485ba9a2cc639612fa49c998c54340e28c94d09dad6868bca1e2329a88d13549c24e8d8c71762cca3935232a08319f626a91a0a091a7a3129d8bfa8657d1b08da925051912b2329a88d863a0e948584c917a938918fb2b48682654339c4a45ea2628222d4d13313b504b795720e2928691313e29c9a89da7e2829385ecbf26a1fc4f8391b624d2906526a2548696e21a50891893a3641c9493b27e4348991679b2a14e8d9b62fc468f311b2525e8bb0f332c4a4b71892545696128627a0b5a36c487117a5f44691f16e459922523cce71296d427a918f35d42644a8c223643cfb1051e65889d88792a20e8f87711a2c441d0510511a6586d8b719443cbd0f315a7388f9f628616e79a269a8738f320a2ec8d8cb17a214a496553427a9d8e71e65f4a484aa3eaa847c8287110a23c9f8a129a798bd27643caa9472362c48998a0cb17e828c71ce29a4a85baca3ec6295543581)
(k 9 26 0x252598d31b641c918890992fc36cb709a31d3511927e55c388ad11ac284c8e719448c9497a17a6284c9195d45a9550bd4f44a5490650db50cb11d20854a51b0952665f4ba9492aa6245a8c543417e358cb16613e798949760b4588bd18a554a68458b1434918a493d3ed050879532560cc9b8c50951dc658e712b2f46888f9f69a88d23613a414598fb092584a683d4a44153d0952b4314a689a64816a49879a460e48686531e41c43547504624db0e73145851934a17a234ce9a506a124214e70e258458a5223e6497513f16b43c9988fa4e1e6898659130cc1e64ca322322668fa461965886396a3a53506589650c7989b10f2cc0ee5e87a21c24d0704b36c41c5f93e21e48cbb0bd3246284c8ca8282280ccbf3cc6594916226caa98523622441449105025a3620a878e26645094922647c919611b6264bd0891e64684684a1e6414588ca26a2f4b504c96a19422529192414e70e716631c188711b64d439cbd0bd4146489d142435750f31924648d8871ce224a495a1534d4e90b56d))))
(br 107
(k 9 25 0x1292320994ec5195747cb08b32666d94b1b6504cb17647ca688faa627d1913350c698fb26e19689a6a0fa5a894a620876049512923c41c64a4e2148682824a53b12a18a519330c54c4314650fe464db166434314c4927232be94718e2d51b05e93e52447863a82314a69560fa519131a626c2f48cafa13536d291892ec3248d41c538fb10f0879b65e9551564cc1a4bf2528d81f436a0e43c8c8ab26a4dc94887aca2365344696521e54c9b93550c1f4a31f66783ec999929885e96a16a28c28c9921e44c6493512647cb148c748458db17a41c4994928e4c41164c46d97747c4994755c4c52313544c4c49196d46c33e45a4e2a611e4599321a5bc55af61352641948d28c624988da2826a44659511f4d4868cb4cc03fa326291664c4693121a44c330a087d3144a96217e254678a31412ae28cc5157266b8820b0a2aeb28988da26641d351412f53b0bd31248c9b8e911e26ca488514f46ca1099a6a2cc50a5216208b1f41c8a12f4b5010a3227c9388ca922925344509f55424c951662325888da7628449ccb1354a446cb51352344a50d5f4f3)
(br 109
(k 1 0 0xb1)
(br 137
(k 9 26 0x29a4642f4e9504aa90d18a3e96d03e97a16e4c9965c49e83e8be2b450410a6a1d29993724e55c1c90d2f25548c8654b726e314991f40824dd355c4504930bd4f4569ce18e2ae50c5696d2f4628ab13524e55c5d9373a48391b21c25649c851571968c96d0bd196d48950bd10e5689aaf21962b45d9263148391b1a424e2f4e726c45c2fd3f2da352878625412c25e4b68b52aa2fd5715631483a4617e1ce65a621351cc39cab88b996274aa8951765b8bf18a26a32cab97a26a8c8a98d229a4d84c4b748c8d9623024c49999509885ba6a3444ca9a4dc5349339cb096d1955542be5bad626655d47093114c288c96a1624d8ab87b17a2fc5a89b2da518ab90e1a626cb69852c22d4658bd2b45e4c5973117554c28b52d65845596d48c8d9074a426c52d1713f08f5b49d8b1282918a58a1276634468a32ac86891a6e0d21f60fab693d43c1c83eb2a5845a8b14a423445ce94c45043a5352e632cb2a4e16a6151b0c712943c5881f50f32c49d7b2760fa518658be3168d9850a12542525e9230be264b52dccf0bf094ada498c511f26e50c9395518a4fd231372f42f43483492ab08a3af22465b462ae217e32d81069252a682549343438cc987d28622d1908b4c400e47f67cbd97a3e8d12762fca58cb0bd314234452622f63489311621c5aa6a17a06955c49c3a5411f4c08bd1814642f45fa36b2834aaa6141149506921c28c3484519e4fd350951962fcc29552c41624d4948cb1f4b52dcf3)
(k 8 24 0x24619e588e93cc658ad14610a2c45aa1e1193ccb6879a364340d33cc3cccf464c493d14663c94838c8541c2f5052362841193ccbd1f6344628b317e2849e96a2924a4e748c2f447d3528626a04b2765ea36214cf1ce38c79824932d88838798e710a264a31954a48b961292cf8fa0fa6489186790709928c5a91711aa08caa52c68414a34f415c558bd0a3324a189d08538c8d88210a5688392918d33c1fcb326a2647d8d307f2b48d8d21ce4d4e921c32c3cd234cc0cb19e4a49b20a284f327a4ec50d230a18e3464a317e252568e908746c48ce70b54d4868c951c0b128c7d2863a48d8ad11e27422895094a824ec8f90513ac684796a4f4b711b4c527))))))
(br 90
(br 112
(br 60
(k 8 22 0x12344c988f338a5fcb59a92e2674aa96105b92735233c4a8752629e94717d13a498391c648ccca2e41c21ece8c744d1340c44cf32b62fcd512355c3cda90d545c5adb12c217e594958492de4dc9d8bb2a649ce916113414c4c8e91dc2ca2849941c2066a92724643cd498112a73849a629a8ac90a09aa26819650622ca799730d5284268439ce55c1a8851d2bc8748f3276354688b146c1aa299790cf27c6986110a2ec274b2885043ce92362994229c4f8e331c27c5096628e6b93b4a426438d0309331c47810a520c74a48517720e6b49aa462524ac8392305a53c9993f3622749a8452c25b83da7a2528d8b109f1dd19)
(br 48
(k 9 28 0x81889a7a5945252b2ae1345e4771d52ae9a9332924c8a4aca5f49584d0d3a92c48d141c5e8be94945c4d4cc92b2463548b8bd0ea1c8798a31ae5b4b994f26e5e4ab92b5c45b8624aba920e51b0fa21458c48d032764f458c81a9211b2464293b0cf40d2b1892dc268a49ce042a364c93f16e1ce89a660d620691895a366a43e9262461575251b09a598a4913236938799490479328d967286176678d545c46c8383512a24cbd1034d54104922e745550bd0a446c838c70fa1244282ac8515a1291703f8fa5545f8d527a3ec5397a1aa6b854c9310e28c3e8bd2cd2906a8518a72f463a522364d86a8da10e5e43a8c72b68382493a12e8b99d15a1dc4c89528687831c5989515a8d8494c46645693d19e5e4a487986387519e45c26a824a46883f1662587701d50327e2fc67a82604bb8aba922aea18ad2523cd230558bb40c10a6a07514150c3320e45c7989d24c0fc678b312638c24cc712315633c7709a10312691a362142cd2912945c7b1650ea2b44e86322e10a4a96e8c85f4c72622cc9b863a521dc31cbd1034ec31c958b5a062542fd312f24a4598bd46c45c639034d45588b96e16e09912e9a8599262dc5e8be92aa085eaaa6644cd7930217a948ad0932744a4850bd5bc25226cc753d130c728e274aa99d0224ec1e8bf07f146428d72b62b44c89543ce9)
(k 9 35 0xe48c757c1249f19e4fc3686b97e2b2598c511e2554115910a2c9810999463cd3509b12a2cc1648bb0223c930490d345c8999d18a56459824a6a3b84cc6d0ea1649d94908dad62493541c2dc50c56517664e71492c26a4898e70725652719943c990a08ea881b02c48c52b23cca18249ce4d45246d0bf674125a913f2145b8599261592eea091718a23ca190f14946c24d13302cc93226a4a839ca48d508219c2c842a06cc8722f523091b02bc84d0d50c42a95505e98903a3aa520922887d01893a0644c8212864cc9d9372aa1dc8192723612924c5b92726e43caab620a42883907d15655c63a6a1248393d133164429d2092236368e94c452431c4794913d3026a8e31364c891af249c664c489724ed884d4933a48d9550919aa988569811d294824d811f45240a90a0550bd1240e8ad4a44f89510a1644c96e3322145e8248d635cc88952f2164a485f0aa1c94224e1668d92b22e0ea26a1b44b0a30da919170993cc56a0625450c799172142b4391572dc264599261342a87d0622f51902923ec49355871666a42461645b89b18923c898922cd4104b0fa3f99d3225c444c29d235641442caaa206665751754f44a49307f6c42926a4b89591d4290d55e49a8a4b0217a252564850fa22c3b86d07728c4d82cb4a33c2dc9f1754dcbc83a96621c0d4930324d44ea3203e849354bcb324641a87233260561014d291248195a254d1)))
(br 117
(k 7 25 0x1ce258933cc3b8c71a25f45b89f02256c299273cc628553621625b858b3a0aa0889f2b635c4912a2dab8894aca0822c519042a5213e32c3b8c71664c8d12aac083cc6ba523e822c4f8b70f61d4ce9231a2254b12322cc2c8711121887489f17631c9d9192461c4ab1131133cc8d9292f42645e97d1562dc4a8e70bd104b28225411f461073a5256438a7a0c22f42f4750bd1f439d2304922458856a1e9a931)
(br 107
(k 8 25 0x284838851961422c45185e9295052323e50c3c85ea765c56d094a46c0863af23a4be843c2f5292242f4e90a327d3521a6a82f5231664349a919196d486989b1664c89191b0991133548d8b34a47491f21c0312244f8c7504438952e259431d2917a3a4868b11234d5950d529219e27c869191f4ab02fc8314629c428bd0f22ed231965c48d89b24e3a44390d28226a3e8822521541d54127a132194588752f4284950e96044285904b1c42c4791350aa2090d039096554918792521d47d0b317a8c9e609b35531)
(br 77
(k 9 24 0xac86a96e2c4bc93126e04cb924c5272862b4c483c9313543e9412d650cbea4e594ab8b70fa41db10bd184c08bab32344bca461612ae0e5171272dc599591a2948930d50504b117a249311aa5943f8478f30fed88792f29397f0f32fc48c990b753c7489346c39d0f1472628682dc2dc95912a08b0a664dc282c4a4659448c27a4cb3255c999271d2ac843d2328e2ac7992b1664dd8103943448c564d51e450474aaa1aa989791811ce366266638a61a279829a562568786a89e10a2f48b13d0aa8b8b313e18e13e39cd502d2fc5981c9a6112428b11fc2dc2f4b291e2c48789f0f62cc738f31f42853103e9122c4ab15f1561fc7988b32d2944c1322f4659e62c43b8931290c4cc8610996042f4894645048b88b8afa4622e5f8920492f5290492521fc71afa1e6a39651172824a4d899627a5643b9192fa27c598f2156464b28b11324f42f55910a5b8448a1a46738354948ab2bea4a1a17a46c8391916e132799651a2434610d54c44b)
(k 9 27 0x1230751e41e46792926a3148d932282ea89ab6239212c919432365e89483897a282588aa0471242f4710a22c47d0d10f22ac3e96e07926a5d4a1b42344c4899082644de84a44b16e284ce9912b61fdb12c2524ac9aa0892ec418a31962ac678f30726a4598e723e48cb28790d14a4508950b71421d2a08992f46c5491291d4bc84ca3230820d2913e1dc819910a239c5e82f5351074a4bc89f1352c4918838639123a89aaaa59462863932c082a9654643446a8b15044a4838c48948c719e0aa5e89f0da362588948ea19e8c8949e63aa55a6a0a8508949123a42c543232132a0926286162498458d1354795b4286678f31ce2dca097d2ca1d2588720b74a46a8b31a6314ba94324647c9b848d174fc1e5271d2256a08c68e96648182dcd543c24ce70f30e432c47c878a7a866a8d113f3a41c9231623cd355640bd2dc3a9892da3cc918ac899889354d1093332588c50f3465413025e427617aa380ca82162d88491332acb72da16e938b30cf46529103051912465991664ec8b89728646c798951d21c88b84b8630f62ad290ee40c288b312a464610af9aa3c82f52918e40c5989513e604798712f241d5507497a1d4a13322ec2c8999d20847183d892ac8cc844892a0844a46282838ccac2059564cf0e95e42247517f0e35acaa8c0ac241d290d53cc4a422441975266ac9a20894a4664e932a41c678f32b21123a8d114441c79a321aa1643543a917224391810284e93543d8b315694874a825e48c8c218f0ce21c21c5b8a649c389aa45c7995b12a464794d43446987913b15627c498a13550d1f5130738b73a531)))))
(br 112
(br 135
(k 8 23 0x248790d48a7af29a91711a6153b1a231c0f2bc8ee18ab988909d9aa5346b8b118e74883885554324248891d250891971142828e704c8792fe1dcc78d34d4688a118e45c428e92e6ac9891551d2a489ab3218e284758a30d34ec5884f91707a1895708a524368db24c9a849aae5249d88d1622844acd31b10c4cc8458a626a3c93713736c7d83493e5d84f8c73440f25b8fe0bb2148387f14e2ae5b8e7324524d74a44a45194328e254999370ad4d519)
(br 71
(k 7 21 0x355230d549c9889898a4a448c9494218e7382a926123354638da103314b30c536c45c6b8ea2b20c57523618a176949070db2825b86115a224850e925448c25446a364a4355991173a4354b128e2b4838d352445c9494d0da4f43a8eb26e28c6b9490bb31c5390711749c45cc51ce648ba89516231c41d4134439c45d030a31754f52327e41c099315231922b49e91755c31cb70c551c4fc932528c86d8b720e49c5989fa462362dd1914239d05)
(k 9 27 0x2466a8524d52828b8918ee2268185e5332b46b92b07396e18eaba3218e29ca69492142ac62a6e16e98859a521032ad071571667986888c98e26a285132622cc6d9d60b74c4e90b71a293879889a7e5dc5094928e3147386aa2e1e6598599d21622ecd31ae4148384a8930e63ac8b8224a134cac8991761f66484911928c9496e1292845d8d110622c83850946264a48899ce52c53ca71666382eaa799245c6b93b2263a46a8c720e48ca3a0622e3a42dd1915a324688d50bb53c829290b334c2c49194f18e51ca08e92624a5370e935c2dd070d12ae7d85d933252654a384298a31c749311427585d9054ec4dc839031aa52474891976938598e70b755cb990311616e498499ae89abe2f88185d9264d449c991353cc49d8931e60473979117564a388ba9222e9494d20a3449b86889930245c9494d1121a42ae6296e156838818f22ae314598692c241d05083992a48a48ee1031e46486910641c930b71562ccad4644cc369571d628c6d8ab1ae534689314ec0e731cb70a334c2c5030ee18e4986b089344418ad1572cc6b85b98a8993e2462dc1425b98e38c24cb31621666886a93b22e51c998eb1c631c770e3166b78d746c16e5088508740c2dc790b73a42144b10316e6d81e4c528c4a47994d20a45c7489b1467386a87396eac8348c516646d4907b31c6d93d262284828b3126349992b228c5b8e92522523a49183124e38c4f9aa1aa2dcd30c53ecab0a498e18a818db28234c518e712622c2ae2296e1b47493d2642142145b9aa4484a95a35c10a27c55c932dc3b89395615aa48a498a0e32dce70ab18e8188d9b635c1328386d98a1d4518952523a4568b720a53848d031e4c911b14d2ccd11351b616e6a8d72c47f)))
(br 117
(k 9 27 0xc727c5d91b324aa8952624ec27d3510747cab8829423142ed2b11e192518b10c750c24d0d16619213d2624a4c9214448638d210aa98648c73524c4611290bf415350e220a5889da1a13d2525049a8613244d92618e50882b322ccb70c9082a564cc2cd9927a184448691425b93f18e5b49887710521ccb0918aa6885b886a6616e57d1b21e2826288d9a23241928d93147c2dd3509aa3e50ca993d0a34ec8d8b741c41c87b326d88f97911e26c5d8b721e46c47c8c891ada302988c4a9249cc906da6a464658a11125244933251c3253d30a568214648a09992644cc898a7176555291423ec5bc4f8c748c9d862a1e36c31d0d24e5b8599a22fa2824c9352de47c5250d0b749c55c5648520a94843cd1324cb0c90895b4c2995292232a6947226264ad39c08b0fa829623029a858ab217e17e2dc5590a24e0eea5a6a2c45fd0512621a1624d5993022b45049a9072660b4b732c4d44f8a720a2dc7d07d1271a4949ae0c66d88f8d120e464d32644d4588453022348286205ba6a5f8c24c45b44ccb12c24c5550b12ec252658d32626c4569752844a8065412f22ee505192364344a95529a4c4c50b71764fc4d4568953444784fd1f2522b4db23635c47c3f9561a2264bf324f30c908b2cc5b93f11f5d4a489918a31ce9)
(br 107
(k 8 22 0x9a9032ae27d3504f97e8188b1350a131d291f66a863a7a2e6539310b143c8c8354c71a62c47da0a1a640d43047d192ac58a360ab57c9d9962924a50d10d3a440c3a46490529a4f47712327c9a8950fa22c28c22cab29a62864894a6a5388188b32c40ca13cc2c4989030ab12a3eca185711624c9888d1969a9760bf47c3c90d2921969491321e1769194d2664c43cd1b1423a4b30c50a08b147c26447cab4d4c909aa9e6588191229ea493d0f343447d070a1a824c43f93d11231c91a3623c4d43897921a4c4589762623c88691f11f4d48388397646d290b12be264638c520e878585292ccdb)
(k 9 33 0x13d2b4252658d112a27c0acb1a368d1256584ca885324bb20a2822c43b8ab12c49073892a48948f21a25d51907f38c634d306a8993226a4749792c263ca493d30ab6975232254be90532aea871a8e17613e838b10d2264509171c69a8cc98a0cb4ac8b8a12dc24e5b9593021b43a8ac9272c4508d109888914239c628929182da8e1d21aa2d9264642c5050491a2518749294cc1e693883a461ce8b9191594145bb321593ccb594d28e2246892b1ce414869192469f82589392312a588b309524c12d0518a3f84f4919aa1948c8c520a254a68b71263c8628cb36c9b08b9aa1243c94d2822dcc70c543c2c4948a69aa224a48e709e87f16e8b90e3448390f23e2ea8c88ba0a25263898a1a16e9a8589b64ed4f04a8713a4a48db2f240c8690f0ea1e4a6923042d888c91f2f620a324569ce1f4d89332ae4c46390f29a24c6a8db1323084495903ea6aac8fb26246cab0c21c4a08f321a5e45f8950ea2b4598c505402a949a21562c83993e1232cc638bf0d532c7393226a2844c8c71e41122aa948990548704c8344d52520aa6a26cca84a4d55548d90d12a588658f36a439c39c438cb12a40c5882a8c84d86a8cb18e0a84d9ce56439cbf51c748588328f221a348879362548c8750b238c21c990f32cc1969a89b2ea2548c9551661843a8e31f42fcab0959962cca110d3a42ec4c86aa6a638639352062ec9f9330fe27c558bf45c930438af8fa6a86518132a45d350d526c1cd3105045d98e6a8a10d54ecba8e73a44a50d034a525981a4d51146289892a1354a4748b321abc88b86121a614ba8c712ad48588509aa3a82fc4f80f47d31cd509f1e44d8650ea0ea8b8ba9664342248518aac82c5293cc1d2458b30922147d85911226c8d181464314ba9410c74d42486124634c878a30c521cca8ab9e62fc992dd13)))))))
(br 186
(br 90
(br 142
(br 140
(k 6 15 0x15679883a3e2cc99870a5e23e6b8af17e1e660844cab33c1d6638b355c33c999371dc62c7994b16133c458b12ae65822cf31962fc6b9572ce0a52accf40c4fc498499e632ce3)
(br 84
(k 9 27 0x1370678ab3cc538b35e4738bf15a2dc2ad2f2aa0ad58cc71472f43ccb3a961e6504b99472aa2dd5705ea0e9e89794118e27e798b12fa554cb13f23e4ac538ad29e55cb795326eb8865d6124649cbc85857940c3851315355497a361c217e8b870a5e31d3115543453c63879a6615641d4b0c757cb3865891a96b087985599626a9f88b14681863923296b68b0aca266aa8799412f64acb88c728e28cb19612665f4b3a6e18e5682dd792c29788391f1464ccb096313f32c5b97d133554b98ad17131d810cb2f28689fa620b732c282af97a2ce8192b2da5951b16312b2a68d8ab0125f433d312e626646d4111b52c9f88da0e16616e8d95527e1c897a6e27eb284cb0239d3d664bb99e8b9130e248caf8b2a5651cbc881ad659d1b067a6297873aaa19e9a89f070a365049a94625e5682949e8c746c7096e25e9f89ea0e0cb40c4f4a0a3641c504558e25e89785293146c55d3f20e236aab1620e4bc53d1b0bd50473ade2824acf30aa8a5504168a12fa2aa5ea4e43589)
(br 76
(k 9 31 0x4ac73813e71a9649cf308740c4aca59275842ac38cf32dc2845ac6656132c59a6610e4a85b94728257c9397946c40c9a8bca36a9810a7989f9352f59907e31d3715b2de6b4af9912965c4e12be654bb98b33e644c48b388e25c438d32e23eca78ad08726a8fb3226ab687d8d72e64dc52ac20fe1a65ea7a13f2f23094210314227ab3a6a5e42955f13f47cad8b5ae24dd8118126c504bc87114a59c9595f46c939aa0d55e425cbd3128689e84f8d511f2c25e899a06cc8b116e39c9398219d664b092714f5e42954710a39c4f53f26e332a5a5e25e4f48d979091a966a84d92227ab289ab525c4608652a64dc8696155c1ce1c65288712e27c8b97923e57d2f08fa5e638bf0bd23e584cb12f2c439d811561424d4cf1270a51229a85995653cbc91f3cc31c21cbd24e5b8c493f16654c358a5a6a40cb987155c1f64d8a38da25c1f8af0fb1648f89394a6a89b851cd55dc678e72263ac7984287f1d62c8ab96e166498a143559)
(k 9 29 0x55c9789539c62cb798f2f42dc7d907554be8a59c633c6056304398e38cb197d50438cf305c4b74f51b0ab0bd46d270b71630cf55c5f99116b4fca785ea8256d350874ac4f51b13f5540e29e92b17e4d82c95549cd511b4340ee20621c284c7355350e726c4d49989724e5b8459e626a9b96e304c088b12219c1785b8871c44bd3f2060e438cf30fb57c2ac632960c663860a6e16e3047f0b755c2dc438910871160e41049149c2dd130e21fcd50ab1c63ec3552b17e28e3ecc726e4d97a07f1a65e97d0c79a6638710bd2845185e92e29414b4d4d522c0fa798d510a47c508af19e93831d992821544185e8fa25c9888b0aba9eb8893a6a11231d3f2dc38c4d53724e1c441893116758528e31260fec595319e5f42959918e34d0316424438c5f8b70ea22c418932ae40cb989a9425c4529aa28c17e9b9e617a7593e26a45c67826cd52de584918a32fa096458391351824ac51a6e19ea986089b17e2bca9a061aa498a12242fe4d8930fe21c3d8cb15e29c4f86594233cc71a6368558509e622c3a8a312726a4bc29cbd16224e5f85392217e7187995e3ac0e4c70d51c48903cd8f1164496e156354cb16b24d0d5640cb49db51310fa9a97d1a6294639662aebc8e1))))
(br 134
(k 7 26 0x1470e72c62661aab1a2e1d25997949c4989d26e0e7355311ae3cc45d7112747cb58a99d6a48bf1322cc719432bc899710b089d5b4a7a8e15e1226a9ce09a2c42930219e3046b1271a650cb798120633c89b3e24ec485e8aa1d21aaac9792924bc34c910c112c51cb11f4ab82f5131aa49854a621ce264750cf14b44cf3073a5649ceb1171ce2b29395747c3a4a492f2ae47cd74d40e25649993f1135e53513a15e4c91b136554b7)
(br 154
(br 147
(k 8 25 0x14954c9729622cd51594dc564e1342644d48a92f251c61c2b28fa8257c5654b15953c8193d3220a529e8f8495e42a68f95a152a39e62823cc73b12153524818b71626447d98916b61d8b1675f444c524d71662fc5b8ad48c47d31103196564cf8890ae2466aac2123354738959e626e39c8b0e752c258328d626e7d88311f3ac438a713132c2842496e2cce90564d544c989791524dccf02957935259d131c2354988eb2927192f0688e326e135490a9244d28c114a684c88590f319e27c5b8ab6241aac48e2103384679892c23042caf209235440c8923e2a8818f33a41a2a49790d13849d1672f248c508a49d22dcc895a838708818fb1963043ec698cb1a2a4865a666a83ec7391215e4c8bd27e2dc98956294246cfab2312156acaf609110e1f6558d134aa48488a13a4528b7089654be8b31c24c5b11492a42ac524f36a444c708d538d17)
(br 165
(k 8 26 0x55354498bd17e41caf13e39c3588ba5e1562fce127e2cc3cd3706aa2e4dcd30990d62a459959196624fb17d2329989b8b19e61dd530d70d64fc7d90726e34cc710338c4f4eb0ab1aa15ac59a90d55dc638e32c62f4739172b291845cb195e40c839234ac5bc3a51729e50c9f95f13e5fc56891aa641c15a558bf13e31ce10e73ec41ccf0af4dc39c7093a312504bc9190e9384718fb19e4dc9708918114235c992663845282912b564bc9aa89889891302304a48b130653c958cf0ea226a19574c4063b02c48cb1c25fca98bf1c63024e8a9b522b5131d256c9b874a6255c625071ae304bc97725e5c547)
(k 9 27 0x29e3d95f2822265596b262525172a62be8f8bf12f33c384f3131132ad897a6e0ad3852312335c47ccb0698cb1ae79a32047ceb11645d9f13a3ec5bc2b4a938ce128e1ac659891191963ecd70e14c46787989d39c184d52b21493ecb58bf27a584be9a928641ca787093115253c8b3122b68c8e30e31aa2fcad8c13128b94715a1ae358cb40c1c62b6918eb2b23556f2bd570d553cb595b3522dcb095728657ce123251c718584e93ec45d2f0fb15657cb2a463046588f9d62328380cc79aa63a4284d515253c8b88f9031424f86aa5e0fe48c8b8cb0e42ac818a110e304308ea144838892b439d89070a3e4dc9795f23248c658c1312ac8b18b313a5e4b79372be9881845598b2b6304598932b28b8c717a2dc384a90cb25c45ccf0cb5bc719372a61d245c7589313a304658659aa8f8658eb3cc2a45689323e91881a3289a7e0fb1c6ab9872b222e9194126e25c898b7a3241d2b0af95218e8f847d8153c6590719f5049792b0aa3ac1ec548eb4646a8af95325e2fa738b0a823cc31d1f20e4ac31d191133ed031190e7385591192262a49789f35c2cc708e71c617a7985e9ae41ca984fcab2828f86b917354354899f64b8548b315a3ec67d031035041c2818aa1ae389632b2918385171ce1aa7d832cb5a26818739d60a2a79071135f445d2b2e23cc9794951d33)))
(br 158
(k 9 31 0x2c2524d4a4e24ea78d308b9a911b48ca19032329395311b0f68999e2ca5247514129262459936246294d7091a5eb18344a508ba92332654ab89329ea097a3a4f3054a66684c485725623293893a5e3a45096e2262263d889a9e465810a3a2e4ac53c598799aea496720e24c5cd131232d68c844a0617a7486794ab685b52728655c978264a545c22e529d2226d4893a9273835c35d1b294958e722eb889385ea824645516d09f89191e8b92b20e40c2e8e736235c9b8caac62826394f15e0aa60a9209922e48b3224e1325b44ea9224c5b9bd3a440d811233128981124ac81a921741c94315e44ccca821c4310af0a09770aa5949b97d49d490ba6f4c889333231289869b0224e24e799ae57c5252f16e2c845d4119e2ac7992f3222dc49d8929453c8b92b5c4292c49a26a844cbd12b39ceb0cf12f46c3095f27e1ce5c4c09430c238c978c73328b8246679132a4afac627422eb89aa084608a10da2543a8514c42c617e33e8daa650c5b8f318f23658d7727e22e7380fd95149624d548cab8a48f314940c839913429996505dcb08f62fa6aa4617a3545fa8e0ae689551ce50c528b72d657cd89a132293891a8e5dc7196f2fa594b594f2a6a48caa6e2926a8839633a25c54b2ae2d699841d4959c55d1736a644d88a516e554a1a820caa06312694508eb2a51b266354b29772f62929399136268446d711a21ce8b8a516e4fcb1a5e1532a4b0a262ca9885f840cf31490c28d893a5e4c8c09a20c42bc9112a302244651172dc504a48f322e5949303d94a2dc9d4641562ccab8af1ce2945b85297e4c8c70622f42951b063a2e22e6a922124194510a51542f507045a924e8a10bd0bd1ae4cc698992a45f8da594185313a4e1)
(k 8 28 0x2ae4fc7d9a12fa5646587b18939cc0a261522ae9893318228e504d529e8b9792a60a517a41c3a9371aa38c48a8228222e5eb122821c65e96115e708918c11c23cd5949c196939a20d50e912ca08b32868b9ad2e2174498f310e35ca98eb2d65649b88b97aa4824e798938a938432d3f14927e758c72464c45bd57504d08cca2e8f9172b2294cc8b318e5c4aba8253c6b96327e3841c28bb3662c26d5b1ce4dc7d8eb2f248c5251f2a697897a9629224e564ab93326e47ccc84494a31c49ce70bd2bc6b9311a216b2f6548d53840ba24e2fc6594a54af217a3545f4a50a54dc659312b27484bc7b0ea32d4950503048cbd0bd45c31c871a22da35cb11493acbb94f2264c41c985504498a094a6445b879b3226251ca994b28622e5045b95348cc2b1259cb0898ae25e51b)))))
(br 147
(k 9 33 0x2facb81664fd591fc518bf13e2a44aa3a39c8188f13f5ac5250723e344898d704c91d13d2a4a18e929e54d61192d88cfa1a1b10dc53ce316e2b29f8a48c62b2738cfa262be6889193d2bc658a7a9635d3501ecfb2d60a46893d67c67d615544d59105388f9e69aaf20be8f32454916e5e48990d27a22e548e915556453d1f4c42a61228eab226abc9652aa754548d71794344c4af0aca6ab08d141445ca49590cb4143ea3216122e525350ac8fa27c4d8b326e35c918659471b51d11e1174742a8b7312029584839911a53d0b2a1a2b28b8e929240c9e93523e9882653d4648e9c62cc4e94321a5848c93727a1e6c395313e35ca4831a5e25e4784da461c623c6b89893e7d865caf1ae27d351652dca708e86aab2579ce24651c45ca39361e66b84d91e2548f8b296e27c5f8e71661b87d91723a35c598f30f6ca8355595ac41c8295320658452d0d232bc8958af29e26c7d9550c94c48ca262ca15e9a9052a6354d11951f64144bd0d27a44c3e8a4ac226aac8559ce14f5651d149464a309a88b9f648d5923e594478599c6644a193d26e6a48c89aa922b2aa88ea1a0d29888caf21ce74922bd8256a38f323e2dca7873947264c296b2c62969b88faa6ac8a91434c43249522623a9e88e8b095e2444d9533522c45596b132868b090d35c688688994645ad911d25e4264655171471ae869591a247c8ca9225e2dcb58cb0d63cc7395f226292a38d723e5e45e52315a23ecd9910d121a828e94d5330538b090753c51d6b25e4ccf32463ec4d5051314f44791909f9564d51d0cb20e44cbc931292464e310526286825965344eb)
(br 153
(br 129
(k 7 22 0xb888f84d4c9352579910ea5351d29219225462a622f49a85f1f4598c939a1c49593713a264bc91f18a54c838d15642bd4314f2a62649ea322da3329a8a3af26a47489aab223a23a73a321926585193622e6884d9f62da50c7495918a26d3144c4745ac6d8cfa3e44ca59234d44755511d4c429a8ea7a23a54ca70c93ecd7)
(k 9 31 0x1943481ad714741a8c513541462cb886906a0a48f86498b0db4dd0518a22e86865322664654b11d2524535791c698845d0d26a1624d51d1f42bc6491d46420a8e97a098a1a829190449953ad3510545c314d70c944c4c44ca3a0b12bc9511d29250c1a96d20e28e9a8a4a321a4464c51f40d44d4652f45349e8548c945c5c50d0bd1f45c51d1313ec5249934264445d6117129254c739d210566cb98db26e314a190722e54ca4ab25e458482a321592a68e8510ea59c8391f20a5349e8e91992b250cc90c95c4bc90d29229d552143fa3a2a47989132a314a192f23215f2648c9534d41ac4ca9a2c29e9070bd26c464d70e31962984c94f414554a68bd4342324cb221ae26d7109aab2644aa9312e254ce70aca5e56cb393d13e2446b9a91d24dc4790527e314a19133ec45d492f222654c9b8d747c2bc6b94e4b83ad351b6354aa94d26235c29c9aa3e1aa9592f1f62f447d0d0530535c4b09912b24651d0bc91914ca19612aa59c9e93f3368984fd5b113534a192b1b6564a98af2928b88f855a3a3cc0dd170ea2f4cb0cb23a2a68f90529e2b2b9886a9235c524474cb4f42b2a69ce4c84755929a4acb09532862a44c50d29241c8f886af21e662891a6a26a2925cc6b4647d1cd9306d873a324f44d9612a651c7989ea2e4bc429a92aa29a8683e9525c5933444c48f88f2d63a47395529254c839612b21d654d1909aa8e5844c95521a4651327a26c6b8649a926257ca696d3222a61e695ab23323cd350991a92a49b09310a7489a8afab28c836d591992a4749f60bd3cc3249f15657ca709a95273a3a1bf4d454c4d4e729a5551d4bc5541dd3118f4f4ac9792325242d656a6a918d591f0e659c9e8af1aa27a8983e9194d48694945d4b))
(br 165
(br 125
(k 5 14 0x4ac1529892b27a8e88e9d22564bc6dac22628f91d1f49591711e54ce68d126e50c89ab25e4a48c5)
(k 9 33 0x2597f0aa4d55912aa789f9672567483cc73a9e29853b12704a99912e210a54a3a26a8997928e28e54d171137343248ba0a13523ad5a461b1324bc9174340bd564648fa57d610a98e34d44d4b395728623c6b8965851912323247c86a9253447c1ce9a95f53cb29070a94d54f1c64fcb28c54bca994720a7343250d11d45c475712f226a4386d9360e34c5231555842a63ea260fa7589a8d50e2734699130a62548f90521a5c48903194e3247596511e5851913535c4648f8d721aa489aa9a3b8538751aa524899192464c53d13f15a36c819732ce50cb29051ae45c1d28ea7a5e422e8e87d5544d55311d3ac26aac8cb27e5cc978d72ca50c9ea3247c8681222b53526e354b891f6c48686b52445d1329a51d6b0ac92b1e6a790320e314a390d15248cbc91322e414b29710c3a62aa88e9c63520be9a8bd1aa1d47185389b12221c5f88f13e274e68af1d64155912c0e727e34c7985912a3a54f474898a914f4349197928e36c1dd1710d594828a7ae214e34ca18db28e44c919172f2aa83e17129d5312b58429e3adbf2ca35cb0a3207d4648f88ba1aa488ea9a08b94e5851d4f426e15a5cd4f4744d4aca3247c8688394f23e4f48b90d0d6a494d226b583614e47cb5829cab2a64dc6a8491c66a4cc8c947448845d5558461caa9ae192bc8538d74642e29e93725e1929892b1ae434b69650d51ae5b53512214e759792c2a7845d3544c5542c51923e4354929a148648bc9aa1f435cdb1355644d4f31354bc9b91f21a22e26ea78c523e3549714d26c5849aa8e226358899ce2c235d051590bd6244f8ab1673544b8c4a2e5345884299226c5489b8c927e53c5496729a2c4638854644f57328e26e4ad050a711345d6111f15273a3a2324145e95b33a47c2bd372c22b2b994325653cbf90d2922f2359471ce759321134f41d64ca326a4aa91f21a414d1))
(br 75
(k 6 31 0x5645e9a3152324a193526e41c869612926c47d32a4149e8559031965392b11d634474a490d3ec4fc9914f21cb79872f227e6b845d1d2068c8d10bd07f0b68e9352de324c68e744c518af)
(k 9 23 0x8f8b0a2e6a44dd0d1d253caa895a9226a828534990db35c39ca72c226ca7868a0a44c8ba32071a6a7587d22e53cb299f28e5544d94956422e9e9f62b24349e89b1ae4dcbc90522632495a6203f264718db1171fc989b122635c4d85cc7353c1f4a72f615f56445c9932a2b21f48bad63a45ac7194e4648690a2b2464afb6e30aac90a17364d171aa29ca786921a5549e8ac89e4c4b38a111722445d951d248847c993ad1d08ea2e3a48287d936226648bd195264474a71135e45e5192c25245e453cdb1963ecd70b9a3e1ae8c91720ab584bd1920a4d48f84ca265549891d1f64f4eb07d344a90578fb064a628e89eac22625250d113312b583e91d4640fa4fd172323ed5911d11931d952f223a1174c4c711744c8f863b1218e8c8898d618e56a6a28628e9e91f27e41c8691335c44cd158ccf8a340c4f45c5312322628e886af24141234c4a6a0a21a3ad1f2c245c3128292b26c47c8b89b2fa2f4b097955453d0711f35c4c5131892929e81ac7d20a8c8989050a14341f54d2fa5949e89926a6844d5611d254c8ca3a548a491d56429227a8c935694d109a842a327593113145c36c8ba9e22e22e8692b3ec22e44d3126a41c6b91f2c2ca82a5172329e85b8871f6554649052624f44d85f1ae51898ab216210ab88992c212b584c92a65646a919474474a191313216e8692b23228e688a1aa62ce9e93512b226a787388f23223289a2e278958959064dcaf8e70739468287595b4bc39d732fe2d64ad53117262ca88ba4625ebc895a86256414b891723e1b6579a21b61ec2a57d26e50c4dd2329a564629f639ade11d09b65d2f27e23a958afa3e23ebc85551d45c1ae9a95f2f24f4acad62626289891e12b475130c923a8c85648ca3a738d140d57))))))
(k 0 0 0x0)))))))))⟩

theorem closed0 : ClosedState 0 238 (0x2000000000000000000000000c0100104008000000000000000000000001, 0x10d5049000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000040100204000000000000000000000000001, 0x10d5149000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000040100084000000000000000000000000001, 0x10d5349000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000040102004000000000000000000000000001, 0x10d53c9000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000000108004000000000000000000000000001, 0x410d5049000000000000000000000000000) := closedAll.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, true), (139, true), (99, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, true), (116, false), (117, false), (115, false), (121, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, true), (132, false), (108, false), (138, false), (123, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4.result
