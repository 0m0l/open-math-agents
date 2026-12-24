import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 6 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000001000010044000100000000000000000000001, 0x10c5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000100000010044000100000000000000000000001, 0x10010c5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000010000000010044000100000000000000000000001, 0x1010010c5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000100000000000010044000100000000000000000000001, 0x101010010c5008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000010044000000000000000000000000001, 0x10c5008000100000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000146000000000000000000000000001, 0x1d5008000000000000000000000000000) :=
  ⟨(br 116
(br 131
(k 8 25 0x18a18a49a3e21c558930db53c3094722e29c7b97d2469e866957604335612262bc29a49cf314e45c324c717e35c2bcb98f31812e66996e24e0c49192f0fe27c898711f66d87994a4e81854d1f653c388a554418453c8f8c75e424cd713d55ca88b798a2fc2dc518ab14e4cccd09344c57a6a29e2c647d7724e48c8509e9ae2dc798fb17e29c629272f41763dd610ad9e69e86da8e25e8b88ba9a8e84f8a314e45c798d315e2fc55893a3e1b4b5022d57204538cd0da14a5098d16a54410e5089314753c7b9a70e214e4f85f9e67145293a2162ecfb0c72f54509b0e23dc509691f64cc539171925345e8852a24f52d)
(k 9 29 0xf73353d14259c275292464949b85ba3e1e6b7866a6613aa592729e4ec2ac579ae2142b4c318e18647c578fe2862fd1b14d23e274fb0b71a630cc545c31cbb1b609323e534615252522acd70d727c91847a9e2d42ec619f626c9b89a93315a2142ed2731c35d1704f9f630c5a91731423e30cbb3cc2ecd306743fa9a29a649b62cc9b86d9ae45c6992314a4e85d8929ae31452a8a0fe2d44ed4f1ae10a5352516147424d3322e7ba261a622e7d8a14b434c29cf322614e63879a5231434d4f04098a6d8698b54ac2dc3f95b2965e4a192b14e46c5f8f347c47c538bd1ee4ac91a7a14e2ccca99125e47c5e8a31ee44c9187b35c2743344ba7a22ca591b28649c4287f276314638d745c13a638b70c534c324f32fa136538a8ada45c315552864b4fb43c4ac7985ea9e1e68788f28e4fc9785d8b711e3093324a2d42dcfb0f345c898939861e629c30cb747c1dc129352862f48f98a23e2ec8799a16e24e8f85ba8618cdb1570932829e8ab94a27a5e8c313e10653cb18429864bd1f14732a61cbc92324e1844e94526a47c7ba262665084994f0da538528a70c22ae5e8239862dc25c9f14148c13d4b14f43c99a861b6214a18c316e22c4384ea763dc5ea4a2962944993309343d1735c2945088134d0b))
(br 86
(br 88
(k 8 27 0xa724e23c4395b33a4bc798631362ac8b83696e41c718a525a10e5d82dc839162947997e22e0c64492e0ee25a1dc408da1469991f18645c5b9ae19a1ae2dc8104d2ec4b8a510626c930668da25c4d85b92648c1b49f19442c188c311e16e3d8328c60a44989b274124228bf09a49c2a8650525e8798c397e11629822cb730c1267d8bb0ee6b861a2e19a35c718db18648c2787d94a26c452660b614c618e31165184b8d749428cbd1c425c544bf17d1165d893a2e26c5b9333dc14c4592308ba3e5d8a721e2ac22cb717e4bc8d9071ee2f47f)
(br 64
(k 9 35 0xf73ed0721e29c5f82d54422955043cc312d31c1fcd7534168a54a424d75038a5a069b50d7684114a8af208ebe83883225a6684991219a21505302464d28a6ada01a44d3507f07f14e26cbb18e2fca58cd146188618da4942fcb504982d8e226ca318e13435c478a71ee224638bf2326b45d8a519a4582d0a71b411cb50fe08826824c3d0da948d218e1fc8792d20e3dc8b92516a29a518ee2521dd2705baae3dc9191718e29429c619e62ae6d8618db22e53d0f0db38c36c368e310b4945387f41c96a7a25e1ae2d84f48531c494bf08608529c7b89e26a3685f99a14e9382d8cd27c28cb50f71f62966b8c31e63345d8859264584386190a17e458890da2d4630a8a8624c4cd8525a4bd294ec049a964cc928891c4d71f63cc718f709f112694c717e1462781350546408e428859165289496a1ae2fc498a688505a618fe1ee53cb70da1e630d3506381e1fc03d0f20e3cc7b8bf1c6938858498b618e7d88303d2fc36c6d02b2d47b97606d27c478499e645c5f8bb3351f)
(br 22
(k 7 22 0x4f8e226c27c9d1462ec23e4f98612c278b98c60a447cb50690a620c2584f14612426a7622c2dc9d17642c7b95519a044479431063489b11628cdb0a50b72744588a0d220852aa216e328418348a525c4d88f116194a88631545584f4158e24a4bd)
(br 94
(k 8 23 0x5348783124628c5395512e19442b2e21c618f314623c8985504218eb587723216e558838c604326cb58e215e23c4b94f1861b4690d70b71c44b8fe1161fd234f44f44f47f14e414968fb29429c214e30964ec38cc30b735c52d2316f1fd290359163dc5384f12e2bc7d87f08b1c427ce310623249c4b95654438c918976c425c870f63621a4a51470948906d15e414a68490621fc32814912096388c0a462683894b0b718629c328bf1461fc3d9c613310a389ae6041481912e13c93)
(k 9 31 0x2163cc710a310a49c8588319a31c929b60bf09e18c710b620c8592718e2dcc30e31b45a84993623c0b71ec8513625c5a8af0ee538389ee0d717e31c7115e13c538518da19a4b88f1365d83d8931945541ec8512e49c8c89b2464d45a86d0ca1044d09aa76558428631241b63886d9f638caf93524e1ae8586d14f2dc35cf724a2d42466b8c71c62fc5a86d30c4789b06d22e5382dc6d1365581085b1248703b8632dc6194305224c8c89b02220c3d86d2741ae6190f1b609d4d16e4d43b84e90e4ec4183f93e6384f15618e4b89b08512e498638f31b66686191b1b6928f708f126059214ab08f36c25c7f1365d81fc429f62244f93d2bc0ee1ec24c31274aa8850db1869e84ea520930ee4e88521e3dc9489b414530db12630cb504e9b63346d5a43193b262604bc85b2da48cd08fb20a494aa93516a1dc3683d9551566d89b15e25c5b88a07b16e2acb485327a189411ee13a229172525f8a685f8a630ca184992e4644d8ab0aa268638bf1b635c618bb036a6a414a6861a524f8820a60551864f8ab05324ca69121124e8b720a1141b4872824a42682213a21c3f88b85324c45c6b92e49436cbb0532fc36c1b0638fe27cc30c31f62864f89717e45d3b08512e30c2692511425c9b1c469049a9a35c9d8cd16a1b4da9312da4f4bca5a26628c4187f0ee1f6499572761262ec08424912044418630fe45835d172ae36ca893d27620c7108b2dc5f8f304f85b50c4d87b08e2ac4187721e23c50c2d8930c627c558830ee49d0b09f3cc5f8b730c0be90aab851a821e6b9a7a0e2948948973ec3cd6d08b544c08a0a7609a9a88a08245cf70188f30491ac470851fc3b8b71362763192d29ca5)))))
(br 146
(br 131
(k 9 23 0x968c50972f4408fb2de2fc224c716327c224e306d9424e8b18389c67b8479e60bf17a798ab0b3a8e6981b98a14e224db07f25a8585783f8c64bce30bd0e331c6d8bf3dc10a4b8c51351d4210429b622e7198555c2f43ecaf1424f91917e4088925e5346283da8a67c58cd326a26c2c5330a13ccbb12f1ee10a718f31a61ee5e97315356c29c40a662fd6b5642666285e57b51c8d8db1352ece71172ae39c9a82517e4b41ee5da8e1466d8af08367c5ecd31332f4d710b47c28e6988fac61aead816e69a2e85885ab20d358d932de1591d45cd4d4cc34c6daa61762dc8f9c62b25bc5d9814d54f16b07b36c9a8e71e65a89e85589f0fc0fc6b8832d626cf71356ac718c70e32f438cc909b39c2f4f31460e32ac9f87f1e639c638b218a39c4f8a136c2bc5e97e8985d86b8508acb3e6d8b798e2a67197355c6992f0ab2dc34c718c71ae3dcaf13d3cc42c7988b15634c6b89e96e5e85e97e10636c534e30db3cc504bd47d27)
(br 133
(k 8 24 0xbd1a61425b88113a2d43ecbb0db57c2f46390a17a3d85354328a654d093327a5049a85e96e6b844cdb36c2d95f28e4796f0f629e14227d4335c2ac6d88916216caca9625c648c30c71865e85b9f608345d1b11b12e71aae13e2ac3f88f226518ab8ab9ee31cce8d31ae514a1a5e036aaa5b85b9811dc5a875112128538bb9ae324718d328a2ac8d96f1661c431cb70b72c457c9b06d27c23cb509f1ee51a5a0c9282ab8e329e27c698ab9ae36c7b88b9572dc1293549c16e5e8f725e7987d8d30e21ec8984f98e45ca78d74ec45c53cb718616e6b86194e22438cfb13d23c5a86d9462361868b9e64b51f)
(k 9 30 0x2f42ccf30bd314a28d716a27440859aae30c69816e3595e1c45f93f1865143d9c64d43cc7ba368c88da5a1c646c5f8d71ee9d83cc2ed470f34f429cdb0bf27e6183a8639ee66496a664d4b4899a368c85d93e2d4e70b547c2dcb731ce331a1c64e8a388925c3192d0970fe51cbb12d4f48517b29e8f85b95f27a1d48c9431364b4690b71dc274bf13e2b6478a792739c5592f2be4288b1021c45f89717623cab8831ce50c8f89f13a7b8ada9616e6b8af0fb0ab38c20d272862fc47cc31161c45789f4ec3245f8c313147c3dce710217e9e9e60f6274d303b91e39cb545c1f638c8d84d9e61c6a193b14339d1724e5f451cbd26a588ad93d1ee2cc6b8c51ce2369d92f2564cc6d93523e5082f519159286554e326617a39cf331a5e41c68c8c716e274c50e22845893d073a32618969ae4c48f94604b9ee4ec3d825cab38c51caf0e72744ccfb23e2cc324629761ce51c7babe192bd89f8bb50c38c7391f30c204d72149a8b113e1761762ac50840a3e3dc7f18e28e27cb589d08a2f4710d70c739c508ab13a52caca6a38c30cc519223e578619361865a94634c128176a788917b35c5784eb0a4ec850d722c588719562d44f9b61ae13e718bb13a2c46d97e17e27a738b513e34ea386497a0e757db10438db4f4a68811562d45e93f176be88fa2e17aac8fb14356c34a7391f29649c5a89f232998409ae18a2d6a19ee1f635c4e8f716415e5d9a6478508bc98b03f554605431f630e8f912286bd8578b20c32fcb511f36c47c6d93e0bb1c65789aa3ead82ecbf0bd464f73cd13)))
(br 166
(br 121
(k 8 26 0x20e5050715e3dc5594528e26c598e30c94ac8b2b620e184a1a66282aa883899a5636cb125223e50c73a7a2b21eec6a620e34cd1d0b746c47d0f0bb2d447c5e9470722049a95919243c9f90710e39c5d9a344c12e8f8899ce2ac599310a64f4b095b1c61dcac92b0e32161dcb730c1765786997b41c8f8b33222ac41cbd097a3e6d85d96a1626185786da4e998579c621e9489389aaa24a4e7071af62c46149d2dc24c408b71b64f9f615b0e2578e718613e8f8668a3a3e8588f9c631a38cbd13143c24c8f8bd64441c7d9a61761925b9ee1565cc4d8bd2b641c5ece316e2bc474f71ce34d3d11f2d517)
(br 131
(k 9 23 0x53c24cd71a626ca58e318e0a6828429ee13a1c46987f27a6d8bd16e2ac61082a0849b2209b13c8909d27c214588e316e1363889988227c414a113a5787b8b78931a6a790e1622ac638e73342144092e23e2dc4984f8b735c24cd317a26c558698761a6958b595e26a89823ea79b63dc4294116e638a88bd0b74aca3ab216b36c2c54f18e9684390b1b634c34d4f0bd2145592738c8b0d70932ec604d30b70fe3084e91210e4d8698c917a4b8999132bc34ccd0a1a267386b8bb23c16e2789315e20c3a8719922748298e2264fa2e0ca39c3a8830b18f64e91325a2bc558e30d21047b8d32d42666445316274c969812ee5b4228cd097a665dcb696f544bd823b0e564216999ee2244cc9b16a4744b94619227c36cab11f2dc698a31362bc5e8e716723e102518b70e25884f88727447d8d16f46c1594b4b124e4bc578bd23ead8408d708242c738cd2c2998ad8974741b64088f2d428c4b8db2862dc4d8b113a2d44f8af23e39c23e4089d5b4b0aa20e32a24493f0e239cb686d92f27c39da90d723a38d9113f28646c698e32ec5058512f4cc34c4bd3323c27c4e8b11c61a4308872dc4cc9a96a1c636c1053319a6054f14f2be8fae60852744d4af0e226c3484990224e8f8e7414fb)
(k 9 30 0x186898949f656c8f8771662c4558639b61f64587d88921c3ed410a89f60fb1fc8990f39c4594606146c31c971765a87d92945cbd86da9e20a2868b87716a36c4391331a2c45597b2a24bce31431f643c9f071a3e25e7d8ab2268588792f34c1267396b2661d4589591022ac8988728e36cad95121638c6988b28253c5aa5649c08531c628872da42d1b13e25c5d882a824bc8b9270db2d4f708e9f65788f8978c343c7393335c1fc52d0f21638cbd8f72825cc8ea7a1a611357c47c73a868d9972ee236a287dab214153cac90f41425ea19ae2527b84eada11246d1714f10f1ae3ec9d23e34d3108d9ce35c69b1a286bd818e7388727e1ec59a3630c31c879b6564978d322e35ca098a25e44cc286112f3eca0aa21360fe898d722e34c770bb49c9e8a795928e44c9e91b42c8f11f0fb0859ae36c698e306b8cd24cfb0534cc4d9020642c4610811dc650920d23ec24c7b0d322c3f8878ee1f68b862af612647c9f047a3e9383592e2667b93a21e1a4e70878d3274af03ecb128d2d0771841e92b0d614c2c9411863ec47c8724e25c4587f32227c7b8110621c49d1922041aa0a0870c24e92b3220e27d83113e204a100691617c3183f0f64148b88f1061dc2f6408204c52525449e9912f616d570ee3dc188fe142938e707f1a4578970c51425441426292711e7d9410b14b445d8d0a14f42c48b0d2102315290a1184828e2124618aa21e18a21e1c93123e1dc9e96b163504470af1a411f58c471ae8b84b457a2e49cab8d71b642c2627187747c4a52b11b39c1ec1b2a25ac3103123e42c739550ee4ac6b9310c24f41a49d30c39c5ec9f9c622cc90558719f620d170db1c6828499164f445d0b06943c314d710539d4f0c510e4a438d3d23e28c598db2a249ca084ea0a18a859ee428428f721e0959ee31c8542c45cd31ae14c7388b90f23e23e7190b3eca889f2f4b7)))
(br 176
(br 121
(k 8 26 0x228352d49308f2d49309328c750bf15424c4d24e1dc49d3315545c34c8b1732842fc4492e13e08f084b52bc2fc9991755c6342eca5324674084538b31a620c5787b16a3089f04d224188a31424e82fc438a70a30d4999170d63ec5994b24c2cc770bf55c2fcab1943ec9999a0212fc8b90f30c0af1842112e0f42a933146104509512f42244d87528645c458870bf30cb78c911e104134610aa29422c5797a062668920ca3341a85793a284b7029c2120434c6508e26c2a88f0812d4578bd0930ca0429d8af1862d43ec4784907a2d45194a15e5e82f4610ca35855224294411420681c8610db0d4284bd1922dc27c8116a3681765f96b0a652c931861b46688b0b74cc50844a760ea27caf0bf3dc27c3ecaf2f471)
(k 9 30 0x21e35d4b44c598bb2d64ac6492f20aa18b512f12943cfb1422ac4ecdb0a73dc57d3328c25e49a3209343c8c87d9a6c7882a4e1f627a43ca342c20a7b8ee2668b8978fb0bf3dcbd0629173ecaf044a6a4a4afb021333dce30a792f38c6b88b94251c99897a5614e939792a236c4a4a3a1e17350cf70f72f2528a193a6143dd7510517aa2857a3228ac0887a6a17a4bc829590ca2044e93542c9e8719051290cc9891913145c13a71a8a13ac28a2aa224e9a8aaa662628e898af24dc14f42c870c555449d0522e474999f61c63dc8ba7aab96e2861f644844a7e44c55d470e34dc1866da1e28a2f4d310f28408e274fb2dc26e51c989331664bcb5b3a2eca995f1a663c4a58115644c8c96d21e36d4f08e90a44c9f90f4ec27653ce342c2865b9190e25e429d3113123a8b88f0852869b9130a728c42d330854ecf70ab90f27634c7d8f710249843c9312e518a11565aa3614221412f2eca108e90536c2ace314a4bc5e90a614a71051dc2f42f4a70845f86d9a627a4fc9593524c0d4498a527a1425e96e10a334a31430bd0ee2944794e5ac698bf12427ca78e20e3314af0e323624c6748527e34c9794b0d32bcc09730c71a68288991e08e5fa2e59c4d49599527a6b8698e326a42c4d48587b60466849976124474a311e28638c850389121c6428a314a42cbe96d2f427e859270e327eb982149d60442d8d051b1a5e89f95e8284d55728a5ccafaa27d89a87da3a36ca88e30db28c7b96a1564bca389a8e2614be8b716f24e3188f10a69c5e9174cd07))
(br 186
(k 9 26 0xa08fe29409e638bf1164783a95e17e22c9d10b1ec5a850aaa1e641c1ec478449e6578998fe116a085296a30c41c538bf1ce4fc9981a95e35c2843893d31c1c41268395e1ecb10a11020e257a5e15e4482c47da0e4ec9788728230c23caa94e136a18579e611ea78923087d8e31e620e4591b26a42c5989a98a30c4f422cbf0664ec6188731c9d07b31c9d2663dc3f83894a2044f89b0c63cc1c44086918a498ab09d28423e458da13a738bd0a113a504af2dc29e3a89f26a5045292f16e19422c5e8810649167992f09b29c628b7282294328c230c23cb508f4cc195bc15e9196d6942bc2bc50c8b1665449e9e620a978c71f64d455c2dd1947c4ad1d07538c1dc5e8e309a8f329c4594328a2f57326626636d050db1e68f84cd1f1e634c719451362ac5ea8223e156aba7a23e20a3cc55aae0ec5f9028384cc958f355c9e8d325e3ec5e879a3e8584595729e4d4798fb1868985096a938618b111611c578bd0c31b45081a94e2aa7d89a95114e24c8995514a6048916a5185b8c30c32c4368218c32949784496f2867d8458fb1a630c6292618324c738af186318a086d16e4bc810c34ec1b47d8a128c9714f0f70db53d072aa15527a38caf96926649d4f42c0c4c30e728c16eaa9f6059a8248c61849a16282b7a7a2165e9951f621658c7b8ab07549c9595b2d229c7d889246829ae08f5048399d2f242cb49811f654cad893105554f314123229d3b085aae1d49d8f31c63ecd6b0a1ae49cc596f3a247cbc94f2aa29e838750e72161925b8c3276232798bd5042f4fb16f6b4caaa228e3cd3107b907286505051075e43ec3908b2745b85b98629c464e71552f4a88c55641869e98310e1d49893b27e27a7991f32a53d131411551f66b9270a74c4aca5e1ae41c41cf727e4bc544b710729c3ccc34743ec7b90b20e57c8c94326244cca93b23a224d298546c85)
(br 90
(k 0 0 0x0)
(br 66
(br 141
(k 6 19 0x5554315553c555053823dc44871a161d59d30a33ad289d094b3a5058d276089a52b49555e429e8e8cd2aa4ed2d1954c48c95f)
(br 206
(k 8 28 0x5442166d89b28639c6b8ea324618978bb4ec5b83ec322a8a8615e7188b12d6550708b18c41d1314330c4bd3b4741f620851aa25e8a18bb3cc47441cac835a1647cbbb2a6149d9a12261145e8f32fa998664751ce6b4c89572f61846184517a49ca188398a6847998113a5f51708e96e45c859434a40f75443fa3a53c9792713a6048ca6208c8664e845a6eac8ac9862d27d8ac93635c8e9a15f4208a11021348f94f0ea2b20db5654315953c31ca11593cc8597b23ebc93b0b74c44cc7b91720e4fc4789d2f647c859195ac3087131a4bd050d712f564a78a30c6134134f320a11453c85b424c443d8d14754441462a520fb3cc6191744d55)
(k 9 29 0x246838b5a3a53c9b97325a47c3cd17053af287891873a2e619310cd4ec1e6878d72665188f826d43156619b527e614ad879a2e28699883ac620ec694f44c20e3fa829e99505585586db4e59d7917d4cc8f8bd2522862f283a1628661899a262268b82acaf23e23cf30b1a82ad8a18578e728e1d47b91f17a838ad8af3ccd0ad615e43d3b25a9e8a190b0a711f42c999132764a49b8c714f55c53d0f11339c50cc304564444c4d94f16e8ba7a1e620e62a3ab48628b74c5c50899ae58c41d0b2d620e6d86b9ee38c41d2712721e79893ae624e23cc30cd2265cca35f48f92d4f40c622a9e1d49d93132a8c822c8e8a72825dc9888fa9e30c9d92d08ea1e5048388ea523cd4310749c14a8390f2dc23ed28a72e6504c388a9e9957645bc42c21c918ab4f56327e5dc9b8e310b49c54c6454147c618839f620e79893a1e16e94879a761e6988615412fa1412dc6d8e31e63083117d30c5f5a515f6344eca72ee4c46354f32a8c883871afa25a8590f5ac47c30d5310e614a790b44c5f435c41ca74f4ca8ab9860c4654fb25a4cc3ed31475510a09ae3dca395f19a4eca79312d638ad69292f2c0863d512620d731a5bc6399926e38c7d91d2526a4a0b2a3352d2fa9788b85449fb4a634bf93132a4bccc9c51076d52d0a3aaec288ba8626679848cc325e4cc8bafa36a314415641790225075e53317951c9f92b1b11435e5b51336a4adafa1d4b5ab247c9d9d929e604c892f28282955)))
(br 216
(k 9 25 0xaf17943c8b88f0c34642328ba0e18e34c7b8bc9ce63c7f05e99330c9192d6642ae43cc31e6518be8bea2650c8ea6620ec682dd571e650c45ce725ac28459571ad2dc52a9e10755d412769e8fb33a17d14a55c9d95b50c998d69163cc4d107504529a51076348782998612e518b72fa18618a7a27a5e8be95735c4746690b18643d2d16b10f50cc69272ce47ca784511223c4e98526e2f59d0bd1b6634a788713e504229852fa0b44b8b712d295195448d88395f2521ce112619e60c344d9d1371233ed1b08965430d1911b0b710e8393b0d33cd85085b0a46ce292b1e65f4719291f6114628695045f47385da5a26e799431424ed170f31a65041e8b714a5ea8a2ae13b50d3d11f1763ecf32324b48ba62096b22464229315443ec98a8a978be88da9e36c838cd32a57c959311ee45c9991f15e28cd2871a32644c2a0a0ab9170933ed070bd46d4515e4ec6d91d0fb28c2c4458a52324ed510695043aaa89ce2ae8f86d94127634c918a12e639d3d10b20a514c311f25ca50da184598a30962bc498d32466542997911f22c47cfb14214a45cbd1b628a668b5a0a1020ea36c69504f302bd071072fc6b88f19a39c22cdb2ec0dc66946236618bd4b56d)
(k 8 23 0x11f2624dcbb5a4c32da4143ec9726a55425c450972854313a5188b0c253c5f51716d2a2554cd0fb5144d42ae39c9714f4bc554cd2c43ed45155284655311452748c8630651f68284e8d25b85b8aa9454a434c514e345cd28a30c64ec23c751172ec89ad62862dc3097a12e17658843942614a782dd692464c47b86147425c588588f6a283691218a25c4d0bb1a42da9a93a23a6686d8c71a630c644cd4144d4518f70c223c5e4cd27e51cc294f20a4a4750e32f51b1170bd0a1204b749c414879312262cc5b85309f38c8c9171171dc30c9b1132bcc28d314222e47caa93324c226669b622e1d4698a3176334b48caaaa4644e90526a614bc97e24e184bd0bb1ce176a893321647c5089d1c616e5e9353ecf3)))))))))),
(br 141
(br 123
(k 9 23 0xb34644d98a18a2585b9c62ec2ec638b713a24cdb0930942053b0db1d42c2c08492662442157532431c31c613122b45d94d39c748534b711936c738bb1926681b6ba8254649d8c9294184718f31191ce539492765f85f8e72d42869984996a89839c8f0ee36c53c9314f1fc978a71192d45092d2765246304596e29c5f8631c639c5d96d24e5882fc998b2a9e2442fd5f0fe4b4244a72da2eaa2a324bc50949276474a68b52ac17e5688519a10a6484d9262a414e6498a1262b4b10b98be43cb798708b03343d5f08b2fc2fcab0e34bc2847f2dc57c9d9451e62ac5da4617e3cce90939e618cd293328616e6385f94348c2c49d1a529c3a4a50bf18a6491e8b89485f8e745ca68a316618a5b8c71b692829c5a95617e8b92505597e24c4295b256a0839cbf3241268ba9e11e29e2a4bf14a29c649e629ebb8b31c629e63c919b62822a457451a325dd1f0f311e38c6314f47463c2fd4318a9d829cc516a24ca09550f35145d4a94bd03)
(k 9 30 0x4997e23ce714e52c7482ae5d9ce668a31160ad56cb50bf34c878879661ce4b87388bab628cc312f21e49ca188b13a584a792b16628c4b8bf1754656f0799762cc29cd32a45948b96e1565bc5e8a116a24c818a50ee22c4e8b117e34d130a33ec4bc748a323229c6990f226274c7103175464db10f0bb1464eca69372be23ca590f1625bc65d1339c6986298e2266d8b75e406992b08b53c9345cf32262d445cc309336c36c899191862dc8b8ad2ae638fb05589345c589352ae1625b8ad15228c8c8db59431cab9672d64d45684e9b62c44ba921e652527061a3215a8b8310e251445d4d0ad44c43d230972c42c5250b13ec5a9ce2261f6498e72f5291220d31d225a66a1e2ac2dcfb0fb31c598ad9861a63f8c1a3259cba8a48a116a5949d95727e50c5587f14e6d847a2618e5d88988798a2ba50d190ee45c9b8fb11917c3352b0a32ec33450a7e0c25892339d332ca948518ea4ec64861b4e274598afa2629cb193714156c36d3f19152cab894a9e2f41b624cb729e14e5d8b31416442fc912f213ab68539ce17e44c459864fcf314b1e62966199143c3a54915313b50487a6608e6344d56518a4aca7aaa2a6968738638b316e3b845a9e2ec9592f282a685183f8f62b430ce916629c8c96a18a1fd2505f9e608e3ccc30c32f49288ca9e2ea5a8b340c49c4acb711e1fc638619650472dc5892f2b431d4f0b32a430cb53ed1f024cb714a979a70a329cb593b1e632425ed3a3230c2dcdb2ca2764bd1f0db53c19cb10fb25c464798c352c2b5030db44c2c523069c971c4549610b72742448b09244c928a307b2ea5a848c712c41265ba9e13a2444d4932b445d032fce3))
(br 121
(br 135
(k 8 20 0x4ccb717a28c3a8e704d93a5f85f9860c26d89da2613a30c8b1662a251cfb0cd9863345e8bf0ce2a51f11f19a34d370b70611f6668999a62cc3285992e22e7383b93e2b42f4c09292fc2b44d8bf1ce2dca2986588b08c30a126ca391717a186418b70ee24c44c8519a11e518e70e9296464978a3226578619a615e47cb3314214948ad15b0e740c2153723e0da5f88f0ea12c3d89d9663ec474bc9992918a2a48f95b0a92cc1ecaf2760a92fc3b16e13a214d31f6bd85b8ee07b2a49f13d2f61a6a38a32525cc578fb15a47c8b0811222c4478b317a1945f8750921d24288308b2b54f29c19a22c5496e25c6491f14a44c9b84d97e4ec2a4669b61ce2dd4b0649162fc999461162142a4712ccf7)
(br 129
(k 8 24 0x538a315b48c9b95715b26e34d4112513c2f92728e15e99899a0a24a4b84887127614e6487b1562f4358a31a61066d84eca74dc53cc54642325d92f1661ec4b8bd12349c464e720a2b6498a515b34c24a7b97e478c78bf30c0494645694e48c4dd2512e28c6694112730c5793e2ed191191b4a588f28e244568e920a2c45189719a2f46993b0f74ac9289ba4630c8b1254fc176288a905129cc39231414dc22c930ce6d4d385db3225c1b4518930ea5f86da4a09f22c5b0bf1164893319b0972fcc30930810f623c489b6214668a517a4cc2fcc3184664618a32cd1f073820c9b2325fa8a1769389ea5e2c6698b1ae628aa18389222822fcaf1860f72453f0c34cc4cd370bb26630d470a709f1c4428bd19a30c325430be22c998b128e1d26287b25e49d570bb18a244618a947d17)
(k 9 30 0xd636c2bc8b1260ad49cbb12f52c4b873a8a5d4c52b225ccc8a91765ecd88648648615d55d0c55841299d3122946d8b28da5b420545175244324429331c42ed1d15a7b89b8af34c34c5d98606117aa28669222dcc88490a29769788b0bd34c47c27ccd4cc1576c55b12e22c418fb14e53c8c8d32c2578998af0ea0943698d24a29c459191a6244628b15642bc9f8bb12f314a90999a62c4648bd08e22cab92329e27c4b8c33a42c469b3211915e1253d25e1ce9485894f51c2c533143256514cd12f2a427c2dcaf3a5270aa9454fc515252ae4ac8c96109d535810bb15e23c3692b0ab136274cc85f15e1d4588b9a4e1dc5d98a16e3158103727c23c999ce16e2ec250c55144b8a7839c6115e4d92b3025cc8f95733438c4d8a51762dca90e71922dc128a5126538459227ba2e0c329c5b89317a4ec30ce715e4d44f897296518a284d8a288311e39c3712249455ce90371525685d8f6136368ab96e12458cd30972f434a9f95e8b8531450211228c93b25e4943d94e0a92f21142997512eaba3a27e618aeaa21eea58a32fc25ca395f2b64f48c9912465949b9570bb09730c0c25d97e23c628a117a27e57a2e1867d8c693d26a4bcad9171275ed1f03b9274fc27d1f54430d4b0b122e30c5f91f0c315e629ce22e2bca286492216c565512962cc9b89322c2fc4648e9552b2534a394b2a22a4930da3244788518a22e509790bf47c2993b0b613692845cab39c4947395e116599ee07e324bc8a92864d45295d1b633445cbf0af52ca896b0bb3ec3dd3b09b39c61845a8a24845946898d8823d2705ba667b99a25c598e31272ec16e939293ec9788f9ce24ea0899b32156324a711d25e46493a960b749cbd08f23e5ec459860b755c91b021264745d9811869f88c8bd2521a4498e72924fc978cd51439c4fa2624e2ecd30a289112e44d5727e27e618d323a58c9197e23e1ce5d8cd12e52c5788b17e48c8992f28d05)))
(br 116
(br 129
(k 8 26 0x27a1ee35c8ba464ac8993f0d314e9787ba4a1aec78898d32ac2b28bb4a2466488b9f62cc2462fd1730c246559b61ae8f85f848a3e45ca094f13a594a49334149d9628f97e0c4a186194e494898af16a53c9d8fb1762ac978d30519629189d9171f64e85199215648cf70bf3064ec4d90522e14e699432265246292617e50c9692f24a49c918ab36d5308b9a63ec9d8829b6878558c320a3ec578c911f2ec47cdb0db28c9a92716634c3dd4312f20a2988fa1e14e5eb1613e20a6b8631b64ec92861a2e17f30cfb1562cc5946b95134c55c530db50c9785a9651b65f8939ee9b8314ab9332868b8931f62d4a792f15e2cc5489d17e34c9a9052a243c43cdb1052ec324f70f74ad61)
(k 9 31 0x3ec10a7d89d11618c5489f16e55c5787729c57c3d96d16d49c9a93d1461dc458bb47c50c9318a54414724c63a66324116274499ae31c418639f66d8ab0af4bc26d172ec418ab12222c4a49734e5648b9432f62a24993512727c2ecfb0c626cc318a8989f97e2262bc35c8516e3ec6d8932a24bc9394934c34c5b8c727e2f42f46513f22e8f88b9ae2fd250619ae494628ab16e16e9393d25e2fc6da961f64fc618ab152294b50fb23ea785d4939f63145f8d3302544a591348c45c4dc9f91f35cba8639f64bc5f86ba9e1aea589f2468e87d8999a64f45a88b0b747d2d02c452a26498a913a4cc6292527a29c5f8d325a525451251612a22144886130e9d95322e2c4578b30ad2d4a0858a664f4a78a516e4ac6489d97e29cf714f0d3069926414938ad14a26c3f98f2dd3322647c274579160a26689709b29c2dcbf18e31431c4584d8da1164ecc50932b422c9d93a2261f84094a1621fc2d07b0fe828499f66d84ecfb4bc24c5289109334cb50fb18a1b6a690525e29c5b99223e3149d94f2b62dc2748b122544a18b11664145393e256136899ee16e36c47cb520a61c27cf726635d23049a2648c4f97a05893a6989111623c5289717e1ae9d89999a2d46289b18e48cab8c913e2f4ad8f745d0f))
(br 91
(k 9 31 0x9f9271652f69e8538fe2aea788ba6626c50d1d145534579c614ca592319a12b1262564f4c90e32fca189b18e8b8b30a622e38c4d91f29d1916665caa98332a50c2f95f13e52c5292723e26c6288fa9a9988f13315647495a467b85f8af9664581acf749425cb11f619a39cd70639c625c25cbf29657c738d711661845899a4651849d1728a25e9f8a71652c4929810932fc6651d2a252c45d2d146698184f718a38c8f9b625e2cc508a328622e4cce317e30c698bd24e0fe6b8db11d3ec45c7b8af2e69188c9ce13d1fc7b8db24645c71899b324646b93f47cc08998f723a18e8b8cd17e27e4b88f14e0c26d88b0f728c52cfb08f9b6938a191939c6baae828194428a312e2cc4d8c915a0d24a4c35342bc7d96b2743f84994e1732bd610c363c60424d4d2844ad1f0fb29e5149e92d09e5ac8298131c1fc9f18a18a9182154d19a53c588a739c45cbf08b1421f68f8e725a6d84f8428712cc5f88b2467b85f8fb2f44a422c948af1426d8239f62565394317a20a36c519ce1864f8919ee45d570698b13ec739234bd0f)
(br 146
(k 8 21 0xae85189b1522f457d332861eeac87b98a2662b4db0a33251313f34c47c7b0c544ce71a63ec1c8db13a29c7182523e2b25894949c14344d572961ec648c31b634c5e8fb48c2b52d038d591023ec23a2622e558a70813dc204d71a739c3dd4f1464b49190a15a9a83dc628d319236c5f94326a8993f47444c5ea8a1ee23c5d8739862465594f1234bc26e7b91d29e6d844cf72fc35cbd0a329c29ce30ca93a5689193324e3143d8190e21248e96229249cc093515a2a51f058a4636c8982526a47c610b123e3dc5f82fcf756456cc904a2b4718d345d03)
(k 9 27 0x6b85f9ce2262fe999ee232b7889a52504206a895d2c6458829862264654b11357c5ccaf9f62061c45894d4b43dd2b11909144d2305393d30c534e715d3dc5e87b8b313a4f9031f6116674538fb2c45348189f3150f089a0a40c40d3b1ee57c33258ce71034cc6b84f9ee51d1711328e7d83dd3b5441ee38a461ee415370c31265247da1e13b3dc9993d1761f64ecc32be21ea48852744dcb58d72f430c7d87d8bd986899171474cc45cf712736c5d5052c43dc739275e43ec645333a2624b09ad38a6f4ca8a92825e4a494b20a4fc9ea52162146214549ae1ae6b86720a4f8590d21fc4293a18c4d89703fa3e6386d95e23e738638a1a1e39c578693dc31e6b8fb1ee2bc968631ce5d8204c345c45cab17a2662ec4b15721e21e738f72821ae4594f15626c5a8879f60899528792b1f652c318bda0a2ec739431566d8878c593e25c5d8f70d2504a78b520a45d1f0cd2a22c52d087a3eb692609d35c49cc312e18e4f8e716a2ec55a6aa6845ca1a6617e938a19ee40c9f9c6569450558b544c48cbb27e16ca787ba0652c39d1f09334c2d50f14e24629cdb0b1176246a79f61561b68193f24e43c4fd131c6322534718ab18e5a881a8248c29c49aea12944c2ad2327e1ae8787f16a7d95a1a62fc738f70bd47c2f57b05f5d416a878961ee9187d8a8a1e5788f9221ce6b87390f46410a7bac60a6a682f50f23238c58a9623e43d0510f1ae8994128d2f)))))),
(br 130
(br 123
(k 8 26 0x578ab1b64596114a1ac22c850855544c9672f214549cd7046ccd1ae514439222f45284f88724e4e8931764787049110251c939325257527a5b4a29612ba29435ca2b325545da5e17b664a288a0921e646c9d9271b64fc2d9221b61023cc9112e27c8b049114998a547c9488d8af45c3324e8852dc41c8c84d8b32562fd1b13f2368f859d2b2dc2368c8f32c62149d8e326e5952911b45d810b708f23e8c95f22e42c5150729a4f4999270f32ec5753b09397e17e9da8624e5152f09b08f2748f89795e2ac465291195145755509359c3cd7933454c24d2f23e50ccf97b0fe25eab90335c610e71c619c5b84e8bd1c427cbf0bd2942f50714d45c48885176548ac93b15923e819332162eca3)
(br 167
(k 7 21 0x27e46c5ba3e49c9f94b47c2fd1b36c5ec49079a3ead82fcf31d424e8f9ce23ea388d8fe34c36c818d71ce7d879a0e45c47d3d0c68933026b8819a64bc4d8b316e1a67986994b2de4dc9494724e2dcbd0f346d0b11f1664d49b92f22e3ec9e98e11b27e8f93d11b4bca388da52b484992f20e55c34d0318e2fc798e75142f49f8698b723e22c5992f1452fc2fcdb46c45d571175ec9a834d070bd2dc3aa1623645d031073cce3)
(br 79
(k 7 19 0x2bc5f8c71ae36c6145faae23e7d94329a2ca748e708f8ea3cc6d8ad17a838819262b27183cc7527e4cd1903d0ea20452a2e0ea49c549295e43354503a9163cc24c8595a2fc514e3186071634a51275e4585291332ec4d05115e24c818db1ce3eca494310b41c41c8b8c34cc266cca4e0b31e630c7497949d1f14d2ec9d)
(br 35
(k 8 20 0x41d2712746c1868d8f32065b51f11f45c2753f0912b2499790fb19a548998a919913a9393527e134a49762f2c0a0e5249e893a6618e8b883ab22164989389d15a58431d374640d34649d2dc24e9fa760ea40cd70bb2fc4ecaf12727608249c3f9b62044988ca166046056d09915e3a8b747c24c5dc9da3e49cac97ab288f91b22e294a38b717e4d4ac9c620e35d2f0ad1f642c578b72c23a46b9452d24bca1a5213b46c9992727a20eac9470e9102554d709d2fc4bc8d9c617e9485f90752457cb715e24e9a84cd4527635cab8f30b349c6190318b2b68d849d5d2b2585434640fe6b91727e4bc5e9471e62bc839294dc2ec31d3b1c649c9987398624e9a9030c315e39ca692f35c5ba3ed384b874a4e1ae7d87da862fc9488b89b39c4bd330e931c47ca310b3cc4bc7995e1e671899a9a2b25b8979195157b)
(k 9 26 0x16630c698ab0ea24c518af30224e5d9ae4cc638599ce1994f5190b33cc49c818a626e4d8939172fc24e79a524fc21697a8a28a718578e75341ce41c564c717e35c24527071094244cd28a5847488b9522c242cbd0a94a447c94b020d8b1849a7641c5f87f10335c31c3fa4e568a289204296e4090713628c4b849122108488a91191862fc19cb718e28c3895a17a2b8750921fc5106d8e706c8c92723e3cc7d8c315e5842483f8852b439ca92ec10a4b83f95a1244d8bf1562f406ca9069186164bb04d24451c750e92325855910447c5f86395a2dc578970fe71842d0b22e40ca39291e646c5da4e156c598112723631cb1aee2fc1fcaf12726c42ccd13313446d6d0d71864984c90b2869d885a8a0d88d91f27a35c5f8af20e4883f9523080d24389127a41c612862dc248a92322bc99823c578c258cbc8d71523b8228699323ec4584922e4f48c94317e30c2bd991529383915a05911e50c4d8c22a441cbf19c2bc7b06b11e59cbc8949ae41c35c7990728a16e7385149c2fd3b1791ae0e20f51b15e6d85151b1ae7483621649c5b8ad47c1455927565)))))
(br 140
(br 146
(k 9 32 0xe328634c6d9b115e6f491856af62060db49d3d13d39cab90a24e1b4250915244f9295f4a584c86b927105613aa0c55f49e985296d693532a332618b0a7632a6651b27e13a21416c3f9ae31cf736a24e7381517e63436236c852469e8c230c40d3b0f746c2de42a7e0c27184ca9618a1d5ad09975427630b2a3429a8428322fa2749a95235a42c3a93b1924d471ac207540c8d8578f749cd69d526a6540a8e318639d9908524449c859831ce35ca78f72d61049ea92ba83dd7d02a584314991022d448873a52a28314f728aac86296128a6f4a4959252614bd05642144b55c638af11e25cf727e40ca284f93f52c2d53504510a5484fc4148c2d42d4c528a25cac88f044214b717e1ee6d8ad0550ea28aac8c32060ea6b86b97e18a51451a1629ec68db2042ae629b531a2b4548b510716a5f8db28a10835c7515225c5684a10e1ac578bb0ea1c650c5989f176ab836c411fc6388f0511b455c9d9452a446ca30422fc5a8ad13b205290a490b3dc6d87b95e1565d8d31e639cad86b1c62ae9498d20618a9d85d54f1b68d83284116a082caa8a1565f832952308564278ea31a719452fa48c9a9220d604a438850c24ec145591ce26c5d8f31a60a239cb713530c518948c32fc2644527581)
(br 162
(k 7 24 0x13b36d071ce4cc948bb1c62f42490338a45cd89af2ae02051b264c503098aab9613dc3882364a46b62cbf0b71c62ae7b89a9b62fc8188f59c53c6d8b717a39cb3093aea23c5d4f71752645e8bab8a1eed883281229e128bf0bd1c4f30b704539c654f70e25f48b9673344d4818afaae3dc9993b22e39c094bd2521ac3dcbf19a6b86286d0810d4349b11222f559)
(br 158
(k 8 22 0x4bd0b13b47c1469da0e38c8b88f9e623c71448ab210a1b64a5432762ec48c3f8b39c650c99a0e1652dd1f0db2b461838d2f45c11e308a1a2e30c71af628647c83aae1b647c4e8c31564bc1dc8f12225c7187116650c2144f0811ac569e6938478b323e50c664bf28e30c6b8a315a1e68b8cd2c623ea7893216a5836d1f15749c5e8b310710755cd719a19a8b95927612241d2326e20e9989d9461461ac558b30e72fc6d8d31fc47cc321623e71a060af9b638c47cf3246a88a7a0631c58cafa661c614a6d899a0e1e64d8bf09b1c4a18c7879a6e4a56b18d52c5d93236c3f88f17a0b64589120659c9b8a926638c6b8bf5ed2718d12f35cba933352574bbaae04890acc95d45c5f43529190b4bccd10315614ca318d564f7)
(k 9 29 0x1ee11717a59c698e31329396121622e818f716318642c919464ec5455950c42d8d0939ee38c818ad10335c9da961b616a7b8e322e4a44acb72da4ed81057aae2ecb08ad1c609118a7b8d72ae5cc698ad37a2eca8a4e2ae8f83dcb994736c71b1a3322be9398e2465186291f12638c858a32d448d171272a29d8564a327649d3341c29e3325b9813dcab89116a38c53cd30c518d2665ec850d624e819b63062f49711f5b440d3b15a1ee5f8c313b28c10a628bf11e1ac73961564f3042cdb5d41766d95a23ea58e32c230c24eba93750c5d53b0db5dc47d6d12958c4ed330e30ab36c638e73141b6ba8c731a2ac10a458a9314b69333dc1b61eec08e363cb78492924cc21c99a5626648893a866145d53b2642fc1fc49d75126308c72ae17eb186d95a11e4c88faee122b69333023585253b23e51a364cc8395313a2449b8c335cad883a861eea58bb15a45c58cd30519ae5b88389718e3dce70b755c1235dc9b9ae5b5031c63cc0915d53318f40c9f8bf03538c9bab22ee20e176979262fcad8b326e5b48f8bd1772da8186b96e55c718f31c441c7b9035844dd1b0d725e9484dca197736c598228c517e644d68910ea8d9572b22c6459171a640ccd0478b34bc8d907099594594872062f452897aa21663a85ea5213271840cdb1c411e3095f1525445289f27e2f494a9618e48836d650f37145292917a1d51f07190e52c544db10747c81ace1b55d4d88915640e72dcc523e46ccd0b28e247ca488faea3348b8e716e5f83f85b89b1561bf41c978b31fc4783931a2a411e558a64288722e20e458970db2d440cbb06125e2f46b8a513e634548b517e1fd7b0b51328d9ee0b71e64bc8d97b0b71ce295915d4ab8b52926a4ac8c8aa2292334990992449d14b25e46c838f31b656a4eae89f91f25e1614fd0729638c5d4335634cc17535d032665855d12346c2fc6b97530c2665498156535))))
(br 148
(k 8 30 0x31c598bb15658c9f99118612553cfb18e2ec5a8af2ce5ec7baca554ae93319a35c2f4b38f729a23c97955514205372ae4f45152d45c6d82391719a4dc9e9ce11b2668b8e724a314bd8bf19a36c1acf727a4dc428a32a429e8d861517514669370d3494ab9493cc2d26056350c46ca48cd17e36c628f72ce1e69e94328a938ab8f32360fb5ec699732f2594938e925aa293d2ba5ad2314f25a46cae8c328649d1f2a21432567b95b16634c4cc5e9ae3ec4ac494ab8fb1525ea8a1ae478b0a7e38c24a5e8fb29a2ec669434bc1eec0a9219a2cd370d726e3ecc70fb0d736d1f27a28a35d2d02f53d2a64fcb396e47c8d8ad0853cc918b51d229e8b8c69ee27c53cfb12d524a88c728a93a160d712b514968a916a2cc718851462b48f87b98e18e8d8a2a4a858f315e2fc7396b1b648d3b)
(br 146
(k 9 26 0x2461ee2465585e9e638caa93b13d50c46c4798613e7d857871a36698a5a3e35c9f8208a9514286ab92709951449d3d16a29646c9394539c2158d27624e2d4af14b47c25d2f17b28a9f8799d2628578799ee2ae3089727a2ec938850e25a44891f275171b64d427a8b95727e35c57cf70d32a4565272d61ee8d8c19b650c264e305fab657c4b89f24e648548259c648cbd0bb1c69a89f8488a93329386dd7553c28d8d0db114648b597a0c2aa84f47f192b485fb2a29e71a3e8185d84d8b70f32ac6b8a29a640c55d3d25a29e9390e0d353c5d91b1f620c819bd17e39c5a89e28e4b4ca94d26a49cdb0c528c1d43ccc513a35c5b9271b628c9f0bb08d90e818af16e4f4a58c71f64ec2dd5325e28c628f32468f8514af98a4d48d9271f647c51ade24e5e427d4518153c5a8cba3e18e1b693a7628ce306124e214638bcabe2fc2dd1f02898a4e893b3208a3887197a2365184e93e17a35c490d729e2dc939523024d82ecdb13e2dc51862a46b38548d70bd2dc8f08d98a4ec938ea18e35c718f3244f741c18a9794d2fa2b245c648d316e2c66b9450c29685ab5620e35c8f0fe53c16e548ad10a2443f9a11464ec3a97a29e38c3587f46c276a28bd3a45645f54512d654db16329e35d4905ba368f86b8c329229e5e8c92b2292638309b617a5b91707f1ae548a4b561c62f54503f6641d43592f4b418eab9172d40b335d6b12e61c3f88f1c68f8598c94ec31c6d89f25e3a46b976938a389da36a190e264b38813425e49e88f18525c598bd13634c13a6b9863245593b09d45c27c752b226a7988ba5e38c51a0609967c23c9f09931c408971364b41c4bb0b31323a84f9d21b631ca30919ae558f30c52dc2dc244b31e631c5197a1765653b3dd0b)
(br 150
(k 9 21 0x2ca09347c594739f626499a361d27b897a7a53428cb70f70ad2ec4bce30ea46d1715b29a49cbf9592ce35cb58b71ee48c0bf46d033a49eaf223e23e979271a626c959451c63ed5111b11b47c36c6b94d2f254aae1950ea8193d17a5354904ca3e2d4698b313e58c718c71864ec9794d2462dc99a8601213c518bf15a21c7393b0a936c2b6919471a61b68d94d2660b52a51f08115a9a84f4db49c214568c91460c22b45a9b627c738fb544bb09f0ad1a6439330922d426cc729a24647c4bcdb49c21d790db50c49c7b0c72dca28a32b27185b4a309e34cb191b28a3a45a91727631c4d9320751c47188da9a2ac6d8a69762a25b8308752a228c5d8c92925646d0d717652835c2ac992445193b2ae4ccac90a236534a38815e4514639d238a2fc6b9521562fcb53dd070d3132438db15b3dd070cd1073dcb712f1ac618ab96628c0e21464ca0e7d883af230a48d490db33e4ed4d2860a316e4ca3e2924ed1b0b714d1c44f8a338c29a83843abe9584f8b725e5b48d86da0e16a49849cc738c27d031461ae31d3b2b50b)
(k 9 29 0x7391f057aa65f45596b28a23e978750d72da2d4c087528c9b85d93a4ac17e8f9e60cd47d1b13327a7384e8d751c35caf8b5256514ac9270c6324698e71563cc9705d8a2524388e71ae5f4a284128e25e9b89127d030c5aee5748d9632664bc958d318e30cac94b246a187398a2dc40ce310358461122664c095d13a5d44c8c715e2be3a51f2924dca19472ce2a653ccf95b33231c2ed2329250c3a8ab1a65bc7d96735c47d3d11f38c56c5fa3616f5152b0e952c48d2f069045a3e38c38c6116a1d462aea2ca4c85bcc52f223ecf90336aa8874855a7ade8748ab1025d83cd9f664a294949c236a29274cc2a426693a0616a578b293e16a498b29ae13aa494f2d2b082a48b2665182ec811c614420961565070baa4e4f49998f25e30c7d9432da0c327c639832366a4aa84fada8f863a926545455911f664b488fb0258c1525bc4396d18e3b9953325a4c09431266b879937091aca49a8a29e47cca97b2d26045194325e4cd2b0db074a9e2a4d727e34c718f31565645191b40d0b)))))),
(br 48
(br 123
(k 9 30 0x4b86ba0e2bc5f8bb2be3cc2ec9b13d23c4bc7114338c18e4c96315e5b83f86da8a9389ea2e0c7264998631062ac4782dd272bc408b3a7618a508b5a921e6858859ae2ec5984c8512763cc338af16e6da4a1364ca4a2bc5f96b22e23ca992f2ca216a4943062a8a52466a3622e3883912521c2a4bd2aa24c4bc85a5651c64a0617e3cc6b8ab44c21631d2520641c5983b2be28e4d892a9a16c898931ae50c495270bd16650cb2892a0655c638d722624c7f1034cc42c9391b29e324a1893524878cd21474951097a965f4498db14b54c5d83fa8e41449d4d2ae16eaf8599e62eaa7879a6e44c8786c4ab96741c878ab96e2f41ad1354440c35d075242eaa794d46c2cc9591b1427489b92b26638c6b93b05b92e38d2f1b61167985b89933457c2acc52d4256b995f22e5da8a8e8ab88d9252aa4f4bd19a0b742c932921b69d889aba2fc578a1a0a27a87842cb722e2ec898bf17a74855913292264529270b64cc6d90509342cf323a17e2dc87aa21d242c5291d20a36c479ae2ba46c4ad0f4bd291490ae9b6594990a192f574898898db19c8588d8d7252b28a796e29e2dea4a3a16e8b90a16646d6d1471b6a282ed453cc514b99572866b42fc5baca1e6898b99752ae5996d0f34745cc475494bc4bc538994142dca7a7e266544d71332a2839262921ae2dc949172264748504a2a44e9ad17e9289288b9322dc24d752ca17e7986bada32441d052bc23a7991b28e4fc578e317e18a92857a2e42c4948716624a6b89340d19)
(br 167
(k 9 32 0xa5a8a28a798c71a60649c68288f1663145d965071a0a63a365f4684be8af2ca40cdb0bea4aba8ab9376b459ca397e33429ce942cd697d26e4ac8b9532d6574668bf1d25e43255b2de15ea396516e2952712718e7d885a8623642d3b10b24a9f85b8db4cc2045788599241c2bcab93b1522fcdb14a24c749432ca898ab8db43c25e9293b12f6b4ce9332925e4748cd21e5954d2a20674944bc83a661324952b1073cc4dcb712b4145f899a1e1d29f86d883aca152be8579f657459d0f0c91e681887a924145fa4e9a836c639f63cc45cbb20622e5392505d98e2bd130c52a246d4b0d30c536c8b9254dc828b59472ce1026d8a527646c9b8e90935148794b16e414ba8c72268388394524e544be93320625e4c8b38991e62f4ba8b329c4bc8395e2964b88d96744c4bca596e31a829c627620e818fb21e4ccd747429c40c9d88199a6297527e20e999ad1664acab89da360af36d250db4bc51d1710708198a4ecdb15e43c8b8b73cc2a4978f356c5443151d25ea5834c8716e52c9793a0db27e5149a8811265d92b21e50cab92f2363cd131512fc23c23a0a1525bc55d0727e1b68d8f322e1e65b879a1e85a3221e14e2ec528a923238c9383a5052268d9570933cc7d8d722eae849a6a26a5791d0f353455d43155494214a88f32dc45c3a493276c7893aca22e23649b7a12f1065245993724a55d5d0c745c5387f15e4749f90517e50c7490b1ae5e8a392f26655c15293a6e46446d4915749457857a261132bc5b9e61c63ccbf27629217e5787f2d6554528d722e2dc5553b43d8d09314e42c5297d1c64ac8c95717618e1268d9b62fc5587d9e62968b8b714b59442cb316550c3a53710535c43c7995e1f659c899434d42f52560529)
(br 90
(k 7 18 0x6982850729c3150736c5986290e1322098e10e8b83d8c73ec294538d60db41c9495f21e34c7d8b31568984a49925c29c5da06129264265251c60d65584118a5787d8899a64786d97e1a601095514c932fc2092509d2bc598ab18a2ea4785794218a4c9e622e5d49a91d21e104c312725245c5f8bb09b09344c9d1862a4e9)
(br 35
(br 189
(k 8 21 0x6b8fb133494575130c736c268638b611e4984793f2dc4ccaf0b750c55d0b286524638db26644c44cfb3329788f3028784cc2b93223c948b315621ca694349c264494829191f644cad9a615e6ba0625e5f8558c92ec36c1ae8791734c36d131332768e8bf18a10e5d88e9922165585fa8a24e9a8bd0930932bc9a94517a7d84c93517a2ac7d95111e515033a432e628bf1763244ec8113d18ab28adaa25bc45c6d8832865248296f0c67d85d8fb2942ad3316f22634c9f88f10a858829032f4314b296e8385f84c8fe23c8c89ea1e618b786da4a2fc2dd3f25229ca19c610e2dc538bd1072bc6190512925c3350b1292fc8985f9c6112294509172ecf3)
(k 9 28 0x4298e4bc4e8a912e23c8b8ab0961b6578559921322884c90218e0a72f51b29431c2152f26640c7d8ab0be34c5792621624c5288e97a41438cab0cd34c9d90306d2bd0708591b34c8189713615e7d9072ae8786d8368bd0fe6990e20e14e4297611b084bf043a6a126978ab0a52042d8af09940c4bd170551449489497a20e8e9ae1322362bcc71522ec6486b89917a8384c92e2fc4649491e17a928e211e17c498bf21e6189990f1c630c6d86b19a3145f8a291e1922a85f88f294f305ad271fc7d94b10624c699032925446283147f1a652c45d0347436d1918629c10a74927232998b70991d25dca48a716e9f8bf083a324788ba5220e20a8c893a2645c5b8bf23a798a98c32b62f4899332061267d96f1e634caa94d17e31a94861a2e20634c6da3a11e4fcb746d65085a522928c85ea2e10e22612e8584bd0b31c5e840a2e4c8c914523c5f8b74943ec71913474979262144188b136104d688f2ce2fc898a126e324464c727a5342dc8c91d22623c458bf36c61a1e11e3ec215172ca5148e8898aba1636c8c932294879350974a45f8c349c4bc898fb13b38d050c69a643ca28cd1664cc1c8c912624a6d83f9ae2ec618bf40c5b48788ca8a4749391327640d430e32de50c4189a92f42c264ab0c7514548af0db23c23c578d322640c8b12f18a8b89f96e17a4986993a09e34d0f17e14a214498fb2ec33443c899a69989988ea2e4945f9450e44bc42cdb26644c524d30fe2ec5f8a91562f45b8ca83821e6993d2b64dca18bd1f694917036c9d4a52720e4d424e8291340c43c93a8a31449cbb10b0ee23c4d8bb2c640c6d83d2ea41c4d52716e5145593d4cc4ec51d0f2662f4ba91347417a949867484cc8f27e29c5b8ab849a665784489310e55c458815bc20ea292f16eaf8948a716e2524b8af2268786188794e38cbf3cda7))
(br 68
(k 9 21 0x12727e19212c44c990c742d2514a0af264a71272666b84a4d743c29297a6a09aa1e0d68993259485a3224e35d0506393224c4b8a913636c528bb1863247111924a45c49c6ba52604b68c323c4748588ea1e4ec89a860c72f425c771364145d8d709924c268c351426a4c91d0bd49450cc51922ec878c31ae8194e40c9d8c326624caa94b23242c8994311e31420a18e8e9f652c929332161926286b1a623d1721e132668428a50c723ca18a915640c2152736d1b04783b8d640d1b2fc1b65388f07f1161dc990629b64d88195211e4b84ca2e21c5788788f24c24cab09795f50ca506998a5e8478bd1562bc49cd34142644b8af10e24c084810a52ec36c5110b524415170bb4745e9ae12f2f442ccd09735c24cbb11e126578938cd46c36d0f0e34cc4d4d30db31cfb03d94e45c928bd2fd0708f07d93a6d8a90c61323354310320408c6510330c5585f8cd24c334550bf15e5e85e88729423cc504b93a3349a95723a2a45389317a294770af0a72fc4a51755443c8192514545c8e93b2ae4cc2d8bd1acf3)
(k 8 19 0x4f4a88858f346443d291294149584c89a88599a879a613a5751313d13b4a4a889da1628579035ad68e8bf08b38c2dc42893a0e0d6818af1672fc36cf309d44c2fce327e4a52512f04d9a62f4a18e317e949260c949422cab14a4eca18a11265d8878d716e6189d9030b742c4f4d321e23c6185f9e646444d291c68b8b99270db07f1d249a1e4ac838ab22e29444cbd0e940c2cd0b08f30c718f308b9ae23c3f9251e638c8390b2dd331f6939491261dc9593d1ae27a898bf0c726683844d292bc2854509940c0b60d65f88191e2769485b95e4e8a11028282dc8514e1b51d09aa0e214a69491e642c6d8e922e4f4c50b70d741d1918511b4a52736d2913f34c818ab1e62bd6b06d8fe95885b1a1a615e94a2e1174a4931171e63a4bb11723631c4c8b746422c8d95f3144f445d2917e24e5b8d730c49c46cc52a2514a592947457c898628fe226838cd1b618e8d883a062269f8f313f23d3306d65))))))
(br 130
(k 9 30 0xea4f4a28fb06a0aa238ab843d3d23a3eda7232534a28a291d2aa8189794f1f6474e31034d442ccd12b12e4748c99d25256c2b47f146154458fb1c6bd87193510b53c7713d2524d40d91d6444a429d0f5cc29cbb0cd1294fc8794527d691033dc24c898d71d241c53d2b1355acda89aaf23ec3b90322e0eaac95529a515810a3907604818a7a7e514a183924e554a691d27ab288908ba7a11c2754523a23222630d291c645c4a51b0579a608e6397b13f35c8d8cd11740c79a5e13235c8791b23a83821e94b3a42c8d93520e4ac9e8bd10aa389492b20646c8b5a428a22617a4fca1a3694ad24d54f0474bd5a45a4b9a8a40c939f628a44836d3d28a294229ee2ae13aa2aca38949049c49ce906a5344fb324d41917a5248d91d0e26c4a10799861dca7850a2e49c1490307a14cc086508914640cb28a1362408451ee2bc4646195a124142638af1f62244b9812f466807a9d8892ae6d87a4e8252ca1ac5186703d5cc9315e1ae8184b9ee27a5685289e0f74a4bd0bd49c2f43507711412644c478db274cd1c4249810a32849907f14427a4087dad24a44e8c32ec176328a115a0cab489908a464668bd15e2cc2d949252274a713d0fe2080e4a722e2848e89ead22525b87da9628c81853a1e23a294c30fb5544f54d0b29028c84f4a724e18c5b92919a554a687123a7b88b97a12924ed29321244f49d0a51044494921431)
(br 80
(k 9 31 0x13720e0b515e43d3329e4dd132ae3cc4f4e90c50c89034cc85a26514a78b54bc3a44ba7e2ca8d95911b2161d489b0228a22e85945226bd95700a53cbc9852965d5691b546cc089f16a302a389ea663024f4f711330ac693509d93522621d6913e51c45d9928a2f48d8b51ee2dc670c91172dcd68db13e2d47bb6217629c798fb23627c5a9991813dcd8ade56416a8382acbb2661b4564b71ae4ec605470727b83a90e10e6989d945206978838c71ae3dc8b90b2de3889b9470fe4d49e92f1ae4ecae94527e4cc3891b2d26d82ec9f3ecc507d98e18a6b8b313d34c2ae428b517a1c862a3644c5d82290b36c310b48db0875647516e176368368b70c45a8712752501c43594f36c5b87f1e646c12a4a0d720435cdb07a214c522e594a28d317a1044f83889a2d4a909eb321fc6d863aca2141c87b10e09e871214a7a4a5948d9132ea094879452a42a49d13e2d42a4bd192294664550991041b44d1251d4a4a4e1ae29c8d91721e1fc4989f1022dc5e8f307a2d4168bd82285b8bd5ec24c4d1e63eca929e38c1a89f0fb644b2826a36524a2862ab20e21e89e885264528b50711b424ce96c43a81c42982924a0e4851162641686296b206324898e917622822882614264a517a14719c528ea26609a8194e23621e3394526644c818878762ec314311256144087a1c62ac6d8f316e0ce8391b04d43ca78da20e51440d0f27c18a408628e22f4a90538af88e9e9470e359c188a917644c8d94b1d227d1702dc4518e0641c87f13e6b42698a44c5289e8ea3a4935a41342ca4f4e341c24c57a26152938d75d42ac5d4929b62dc4391313e24c638c905a0d45e8a516a0f40c9450821b48b8753dd1d)
(br 56
(br 140
(k 8 26 0xbd49599176084be82d16e324498251020c4428a50928cd15a214892a422844aba2cc494d09171d4684294a94d44c81d44d08549569081a6a264548af1ee0c4e69b10314949d16f0af10b2f4a912e23c5d9432fa24cce9b109a1ee6c49985e889ae62dcb18c324c79aba3621052710f29e55c3cd3b17a224a18f747410e928db1264ec8e9b128623c3dcd8b1a42a5202295240c4986d13aa2822b4a4d4ba8c3132b2855c9f27657c3dc8990b1362866d93223c264b30a32f4648999a620e2ba5b9c612e23cf30d72ec5f8574799ad3dc3dd1d1134a4ab85da762743dca288f2ea4ed0b14338c8b08ea1e40c9f8bb28a618ab8334f724e574992162ec2689d10a23d2f1ad23a30cd88a1b2a366c284caea2ca9b93f10751c5695d2be23a978bb59d51)
(br 148
(k 8 24 0x7d869a2642d1317a35a9d8bf10a22c3ecb715e4ac44cf70f3594a90d8861a762f4428625944594b4f49a82f52721e15a35c4784996e4f44f50f1e654a9a2ba4ec7d82d1020c89e8a92ca2ae428bd26ade89d8a969444c17a89952a188985ea6642c4c8c31f6065250d2a4e30c55d4f24a21e6b92b4fc0ea22657a1e16e35d730f34d435d0b24e5944ccbd10f55c5353f0b793f35d431432fc10f4acae9ae4bcf70f738c43c7b8d729a21e978850a52f442cb74dc17e7bb5aa884bcfb08944c5f92726e4ac5d8e31ee152264ab8e31ee59c0ca2e6f43dd252868e87b85f92f2a42a4ae9f631d1b0af21e15e4ec12f44c9335c5f84a2662688514d2ba9f889849a1e215170bf16e5e897897aae4ec89a3613f2662264bd73534de9b534a29ac68a79e6113474a791b52c44d3528642cc2899aaa25e46d576440fb53d1b14636c9799523a5cc9a91315e4edad11d18657443c85276494718bd4f569)
(k 9 23 0x20e839ae2cc6390b2565dd3311350ca78f32ae2665b825cc521640c648cd0fb3cca78c743c35c8995f15e31d650d721e21e36d2b1e69d8bf1130b743cc309ea1e45836c9ea1e9f8648d71572064c8838994cc2bcfb0c938ca682bcdb4ec6385796e16e618bf49c38c9d9331862dc5f854aca5a51b09aa0626aab84903a89210422823a7a30c850c56ac315730512247b84295227c4e83149917e28c4d9730f31865157b15253c1b49f1125345789d10b2dc310db315070f622c438c3192054248d328e26a8591723653c4f4a90993dc21449c85b6221c649121463aa7622e13e28a54a8e28c12d3304b4ec1fc312d228e2a4b7a1655c51c8bafa1464f4938312dcd885199208966454a261463245f8f72ea4f5032f52511704295e25c2a4db18613e34c6d8c310e1fcd71466288d8c62942bd1317e22e34c214979f62bc5a4db1464cc6b86da4a24a6197620616625d6713e25e2cd3d11625e22d4b10728c13e819b612628c4f9371032649995e24e5f835a267189e82bc599261024f887146264c50c344c52a1e27a52c8d95714a2a455cbf0b717a51c8ba4a1fc6354f0a544c2cc0fd2557c5cc6baea20e9b883a1e19a35c990311262f5450f316b264979330e32dd513dd1d)))
(br 32
(k 5 16 0x51a5240c2b50f0ca41c8e8329321fc224770992d44d4af1472f45b832a3217a1a875)
(br 64
(br 129
(k 8 27 0x17e11e3ecbb1532766544c89f35c2145498a32a8d8d6baa32acc8629122d23a87d8d321e42c3a4839ae226618b48a946c0c45d4bf09f35d254d40423dc652ca224628cd0da1343d87510e2146b8a706d94e35c194bf0f634c6695218a1a8878c325e27c3f9322f638c6b49f1ae33446d9126653d6907b9461f6314a18991ae1aeba8cd41c1ec4d266176798c35451d18f09e862928a393b25eb48f712521e548bf26632474a2e18a4d48b96d0c5514959432ca51c8589aaaa07a6b99119a13e2698d2a23a487b0229e14f5450727e66c545451755a45459904d2a49a85d8f72fc5148f21e45c26693aba18a4d48b9631c65b48593f062a6a8391b135594aeb2208aa28c310e44c5f99d2ce58ca997d2ea53ca193b2564fc8794726ac096503921e519a111d6344283156519)
(br 157
(k 8 20 0x471f62b2858558c6154998c510b2a431ce309f2ec41ca51a620e2ec5f8c321e42c970899863dc5d8aa97e34cf310b1e6314718991ec21e948f728c50c519552ce24a548949f61f626a5e42c8bb1a18a8794313d574a791b15f69425e8eaea24a9f8baab21ae315810fb20e42c7baa2252b28838d722e34c718a321e4bca1a3212e6690a09f4745d9812164d45f8c094e46c8b9d21c6314a88638d624a7b852ab23cc6982392e2166b8c09761e621697a7a1ae59cb49812da545b10a33345146baaa1ee27ce90a716a548ee27e3cc4648da0e2b45650f19a3ec4ccd709aa1e9e88990b20e5d4b694d28a3ec9ea5e30274853d070d743c638bf1a618a8ca3a27a38ca78bf27e2d48d8ad45c5445490f3dc93)
(k 9 34 0x252286a8907216286ba853b5a2869f88ba36314f72662242d93f25e18a188bf12549cb6883aba2dcb294309a21649d291755541dd510c343c4951709589fa4a43ca18c360449d5123a4a5190a89594646db2220e9a8554a32f225cf314f24a7d88e842c475515d48514e2ec7d90f2aa4a49a9aeab80858118a2654512f0bb44c07a4c8ee43c44d5d1f6534a299a30225214ac08bb134c28650da694b69752ba154aa9451074d4a69d210b12945c2150f2b25148e8215172263cca18b73dc49c92a0e23a494859175ecb2aae2a244a7a1461941b642c852ac8382d0c610a4386b95a3ec52862a2e43c288bf13e0ee718f316e16e698b519a5489994d1331fd9911708990b50cf713341c1d5351175644d54713561c4a54d1290f753ca3aaa2667d88b9355142fd3d03eca8a6a8789f11e25683887907464464bf10b31c43c31d353a47189595d2aa43c979813dc2a497a2623a23a87a7a1ee4f454a2e12b42c3a94f23a46cae86b887a9e8c86ba6a2ba35ca1a7a1ee8b85754f38c21ec093d3a52955c42c7191b1a62ae9586ba2e41c7d9134fc0db1ac41c51d33132214d744c5a84c91923c4d57518a50c53866aee5b451d4507518a4ad5913f38c5dc9a9d213f44c698e34f443c9498626654425d133ec15294894a2646cb695945c28c1ae188a71f644d0f25650ca39572ea46c839451ee21ecc8628a70fc2dc7b88714e278892ca1ee5a8189692fc4f4b48ea2de17e949335444bc4cd1323241c9a93e26646c2d4f718d1d5cc93)))
(k 8 22 0x43d0b1431b45390f4d47993230c34c8ca52132464af19211924e23c618af1b4b71191f6718538d719a2dc9ea0e2fa4994d1033141b4b50ea1324d4ae81b64fa0e3ec7985fa5e818c30470da5149e99253435c9486183d43c798bf11e4986696e26a6545a8ad0fb2642fd292bc9d06b8c50fe3a4648c32da5146d27a2a83a9651072ce3147da6a5b450d5510724ea682ca4ca0e2589993f232498839191c62ec5f88f51455c998af4f42328392742c5549e87529a7b83289d93e0ca498b527a1dc2a84d0ea2fc61a1e3248906b8b75942255d0ea5e821e538af17a698839ae2fc0ca6b8db3dc938bb0818ea18c128cd1261944c87997a324269120872643510f30d1d))))))),
(br 97
(br 135
(br 121
(br 78
(k 9 29 0x1210fb06d12a898632240c82d0698e74849d94b50c315370890b75349a8d214a4584d59124448450c6c8af2f25c462912184a88915b4ae844a66129224b0a3624e584ac94345c34a738af26a574628bf2768c87d90b2cc4d53104853d54c44c589b242c9984f54328e4cd7d1530f657853a0a286bf84d499a7ab782dc7f0e733c338a72165989880d9662952911306949c6690b2a2244ae9471474c4225353ec25c4ecaf2fd7b11714e6445fa0617d46442ca88624dd1110310a4a42252114326a3893b2e269ca38c90322862fc57899294244391624441fc2547122240c58969334444c51050145b93147c5749d8833222fd312a24d48f8620626482bc91018a6e98822ac2232b4999043a4ea8a2226230814ccd146a683189ba962fcad14b19a4c89b94b3640b26684897e388189f60623146c8cf44c5c45a5352b24c53d04c8628282146686929a188991161852909b052a32478668794c41d85320a44c5189497e2bc26c8293d1462fca701e47f18c4c8a315e40c5f85f8d25685b98a2264dc888da0be15c648c512e28c5b9160d89d84da622b4a195901b49b4dd111f617e8f83092a588388a6aa220ab0912b28538b30cd20c9489b97e23cc5881840a6e23c5382da4218a5f8a31ac28ca58ad25248466afa13723e408a52323656d0cf08f4dc204c52423642dd1f31623eb78acafab98a59212864584dd3518a5641ca2615a15aae8651b25f4488a53ec2043289b9332b448a9a2de4dcb092910a23c539712a23620a4a513214489059a6a2168f93117e8293e14a232818fb1660b64c8528d22ca9888196226a7394d16ea2852933095204349710a226a488b1143242888b0ab206d44434895111146a696d0a22c490a6e2c294890a8a2322cc5f91f40cb5)
(br 71
(k 9 30 0x5894650ca690329229ca397b2be54c2158b2d62cc94a5a2426ac6ad0b07e52c578a33ec51493a322428d8b8903085464569272526448da662164a4a18fb14746442d21296658ac9455841629394512750c2bcb713d5b4484d31032cc8c85b996b986990b2be24ea993f20652c9998131615349d431615544f4cb2366c89e9293164fcaa8cb0574848d94913350d05065903514c50b126e5f8598fb2424a4cd0ac9365b4529551464b44b51915a5cc32ca71662fc668c52368882c4829295ac5f98131632c7d93f07b64c8d93347c22c9396d0ce6c4af99b17e64c1750516628e5bd5314624ebd89ba365644853f090a7a4dd4313d28e49c948bf27e64c8d8c547c3151944c08bab2525652aa2d6a69290f61367da6e6445354b07f0a331458a361b2bd88babe11652cbd94d2d63ed4714720a2cc948a526652c368532324f429440949122c4a8a146b085293e2365ec4f95920a40ca712923227a26cc51222f48f94532d31)
(br 64
(k 9 27 0x27e5b92132ca711727c584bf0ea224a5896a4e2c29885a94533c32cc50a739c69c9e96218a39cab8a344c15a2d4a5996564b79972fe5cc45ca718a49c898b15f44f42b53140c534908d22143ec898b70952d4a59b218a8885a8cd14a27a588851b28e8365610832d4b78b114639d3323e09f2d46693116e4f48f8a51621964d84497e34c2fca30bf1963f88f92e13228c588a519c47ca7065a7a4c51713f16228c9093b22652cfb4a416f50c7391919a40cae8a1a5a4a499a7a12a8f88f91610a6288f8b092e5a8358bf106564b097312e26d6b111252485550d909b25c9d887232474a392914662c485551431442d4c516b47c3148b17e89889889a32a585392925a4ec8f9f612d3ec8f851a3252c4b4bf119444b08d92dd5305f8fe23e6790b14e2143ecd918a226588b6a2227e988898c627e3382f9162628b96146c29c40c888669320bab0b4e2224885891253414e3f95a0471fc4b94a21425a5550323e5347d8b7222214a3069a0617e518b71b20c529c850ec2b48f8852223646299e222224428992c234cb68ad1223ec225bd14a9f8678970bf4448196a19e25c8f9160ae4cc4287113622419ca70a73244c85b131334628ad09b12e4589f99e6584a4b7839334999110952d4268910cb5443a89485f16142ca51293ec1fc4da6229c2d45f8a731426cd927d37)
(k 9 27 0x4f9275ac28d3313233449d0b0b75849b0d4961564388993063344385e16ecb84d98a19e62c6297e2c2ab85394740c26c629554f428c58a2618a29c5f10b0d95ac530a311642c5b9112624f51f0f61313142c471206564a38538c614e9390b0bf50c6984b8b522c40c534ec44c3d88b1322c451a962a645ca196116e16e4d90b09f3146988b94e0b65184fa7e1b2299f60d922425cb50e22fc5b85b99a14e649961661fc53853ab225c5c57d232584565051474c44c44885f8970994f4b114754452cb515a23ab088e931534565051744c42d4912fa5b4ae93e0972c45a8d913d2643488513e5b88e8ac96a27c1fcbf19625a668c52da264a5a22071544308565372c433d6b28e31245ca6a6214e5b8fb12d3765ac938fb42c4745896b3142dc5aa32196335615142324753723e2fc2c29ba264141c4ad1614f4349593224c53519423a4c84c8309123644919a25c2892108928e112529a90a54c4598c38652dc5f89b0b74f4195452c4544a499114a4845696a18a2949e87922e3349090a6044c48e88b1961ec538692d627c1968e9324eca28b52263357107918a48439044951132529314d4264578cb0ca14a9893d049464c094933a5c4628b514714a9dac22c25547d93d0bf27a5b8cd13522462d470d25142fc62a262c21c84f90a162988ae9485f828cbf08e18c428990bf224571162267382b9061464b8ae94b22625cb505714c365611292cc1664153729c5284591f14a1e44296e26e568968d926255ca494b27e4d48f88915a7d89884593547c8585918a2264c8d90b122429cfb2c23284a4c18761ce898972fe4cd1909b0a34c4189111a622e428314794641752108b24252c470b12d46c8a294914e47c8c9320c2554629121627d829cd91f6135611251b))))
(br 101
(br 141
(k 8 27 0x2324b8b3936224568910e236424cbd0fe22e3198f25652c8984b8a18a74ac6696728c458bf04bb462fc9b98726645c1d95d15a11c2585f12b28cb38631365a89090609733c55cad2264cc8b8c510621453937143414aa8d92ce26c648ce06729cb309904c4c5222484972d44a90b12218a6490112b2ccc391f15a4ccdb04a91942c5991f1b252819d1926e50c3f84298a3246c8a722e2f442c8926226c5a91e28a12e6d86292a22c428bf071294568a71923648e96e16a12a5691320a16e6692129a1d44789b08129c19c4b8ad14e3c84b89119a3885397a1361d48993332426ca511f19e26ca311914b19a9592928a4ec8997120a474990970fe1c4338cf15a26c9989111e3148939c584314a70c64045b8b322e2da5684ba3e2c2bb8538a357c50c8f1b214cfb)
(br 148
(k 9 26 0x2a2d989f0690ad1fc4b84d98a408359b215a6b84ac812648084d8b523c5dc4ac996744043082a91d5e4ce8a3aa24dc389492ce5dc9e8808d23292e24c2988915e4742685b96a14e6286d90a23a2d47f0899021ac828ad0f22a85289923ca48478ad0892945384583d2024843f98a37e9585f906415811211026045a8c511e6c835d310ec3644289718a44c4c9a90766042991d6742657113117e2644099a0f23641e8bb96e42c6294930218a298550c51fc36ccd0794c45a8ae23a3644488e9322d49d97133a4f49a8711956104b23a5e895a8a11d1c4264810854c41c4bd09729435d0104494a44ca686510a29c6117b13e4fc4090142c33c56a422fc514aa99a08133c4c87514a4745b9450f25a825cd71164784d89315a2144c8cd12e1fc28c1c8653144048f96e1ae4050b0971ae19d2b36d6b036d810a751429ce73142146916146414e8e8920929886d8b523c2d5790e70d21c44f8bf28a408988a5a32568628993344c48e96b14b24c39d2b2dc23c5b94a14a0aa4089703d16e628bd35c51c39d2308536c5149912b5dc5e91d26e12e678538d709e59cbc8b313e22c6dac63f844c990fe204a68c513e2bc5f93110a2d4d90cf45c4042b53d0a34ac9b93b1ae232478d942d57)
(k 9 30 0x1354ac88ac629c4853d306294af89eaae5744ad4b1352229d86ba0651c4ad5909a99e8983fa662228b8628fb4742945451d0c918a9a95d2da485190ad0972543188313e19c3591302399e1fca32b215a2dc7917e12625c628b72d429cc90b536c27d3509f12c25ca511618a6683f9f698825c811510b70f22064a92d1b640a9a60caf85f2ce4d44598922e9889b0db42c0ba32ab214d2548b98911642d212d444c710650f2244cd0b519e1fc5987124242c66892095204891ae16a44c66a0205a6484c8c919a4144c58929c1c429c8127c12a6797e09925c6688b1122d4a50892f54515e2d62fe9690324250c4b4891f629c584d92164145142cd4d0c5242b097f1b61ce45d330d717ac49490a740c858b0a0a2024c8a3a5a9e84853d145404b58c514d5bca4afa3525cca2a4629a226a3885a2e52c818b0ab248c8286ca62ab89996114339c4290309735c2448ba6228abf857d6144d191310a55846b9214441ce9e9332d6444858b713d50d1f0c92fc8f10b1461fc4b4d90ce0ce5a8b70c5856ac84c4a31b416a6797e2329e86786d484224db0b50a529d1d051a1647c4d91710a2dcc904da1611cb099a05b25c12ca713627cc514b1ae56426c51a163649e8a2a0a0fe6691310347c9084d84646742c668af0f66d8449f62fc8f0335115bc5bd2116f41426d330cf56417a629b10ce574b28992925349991247c5c4a6a7a1368e86b8672b233ca691112b2653512b2b24cc4fa161a92568595115e4d48f8d927a9688593313336c18cfb2dc242628c92162165292d222334988bd45c45c679472765ac5e8a516e192888db2fc136b088926a594a3851d614749685aa2e4cc27d1f2162fd4315c18a4b4b514e232668a890a5343891f0c517e29c208914d44b45127a25a6c83884c90229c488d94748288c8991163343c9050cd1c4ad0d92064b42d46112e14e6688e98a1e5111510f2444bd19537)))
(br 136
(br 155
(br 90
(k 7 16 0x1ad2707a35856364588670c70d63088f95e2042dd2b0b718a50caa97e2422643d8fe0ca26c9589918a5342f95534c09533c7b1662dc9714b25636c528bd1a65189391e1192b234c939532aa479352560d62b4bf14d36503)
(br 46
(k 8 23 0x21c4894e1846c8a50a746c6494d17a0fe5884fa3e25429caf15a14e639224890e1225f85690247426c1593e2024c848aa20f44288b0c23144a8d909b2f41ecaf02b8fe61c2f8a597e47c538af1465899e21631c4d51b1334b42d86715e29c5295513e5988c8b28e24d46d8652fa554a686293631c5992e1a62626689721652c9391e2622c49390b09f15c5345892e13e2164796624e43898aaa4ec9585895e16260c6297e10215c47949127594959570f65f4a712b3642fc4ed792621ec3194d1669a853ac68185688f20222c4384b97e162cf858a160fe3484c97a1622fc30b020e26c84acb129c3651d11d13262862946146428568b12cc17e59c572ae31ca52421212946d8d96f4d7)
(k 9 24 0x9d1365843c98d0db23cb48a3ada42c2026da5a34c534b125629a6b8568c511d1ed490d92fc11e968975444b52111d1fc4757d0cf2764ad350cd13b2925f8af13615aa992b18e59c50d4b0ad51c33c9d0d920251c66a060d31ed330d71668584e833962628c196e29a4ccb691e30625a9990b0a221c90927276474db06c153334d316d36cbb9330a740ca5843a560d6b181c8c547c2fd1d16317949c8e93614640c49c9b1a629c4791b18e45d9f0db09b33481a161022d65f8a323231c959ae18735cb686798d3348195114d06b55ca188f49c26ca8881ada3d862a622de0da9393123269ace35cdb33e2948e96b09b11e938bf18350cb78512361b64292b0db42c8b82dc9903b2bc5385122e2fc4b8c733440c58a960c72b4538c516235ccf0ad0af49c9884cae21a4528b6a9619a8b8939621b28e86997e1a5274c399eb38621ad36c4e89b11d52c6385199a0cd26ccf0bf46c49d2b0528cd2fcd30a6a6249c8b91e19a4c4a48d723a54ca705699a2365393315e3246c88516247435c692a615a8f81e5312744ac66d572869386b94ab385689990326c5392b58c1b5944cc3495320652c8c8a50d308f1ec33a2e206958699b22a246452a163165b8c19b6ac81e4a712a21c518db23e15e28c6b06694e9d8a1a4208f36d4b03ca6a5345449924255c4052d17a29c479552b40ac698cd2aa2dc338939b65f84a8db25c564538479b62fca5862a6a6ec4c55513b45d030791b247c5384d8b633c5283ca6a474aa86315e21c3f9432cc9f)))
(br 141
(k 8 31 0x2b49a91f10a3145ea6239c96873ada36c34cbf1b225652c52d4927e18a99b4a4ccbf96f30e66cc698f2d6584c18c51a62869f89f8e7574535551435246d8b70ad47d3104c59711e5b469a9a51cb089b27ebb839d1f14a674348830c64ac60c3b4d42fcb3a3220285aca19e5b4b30953228e8a58cf2aa0ca8f8d3a32584639010b336c8588f17e34c17e4d5652c2524aa87398a18a6d9711a618ac68b2a32266968bd4c45d14912a36c47d1929a2b53b05194b2fc8f8db0992dc33c9714a16e8e90b1ce26c4796a2622fd23)
(k 9 29 0x5389da3e4aca18d324205d4657911f35c2556d2f62862b5912b206129ca50a309f4cc314990bf29c36cad242146b6899ab21468584a84d295610b09260e46291f334534b10b50a716e428710ce21c5f8389621ec4f9b216e2d42c8a71624d4aa96f3224657d183131584405532a2324ac85195319a5654d2ae21caa917099aa68184c5431434cc8b927162a38b315909b4649888b39c0e750d015f440d4b1331ae6d849d3347c5850b13125a9f92123c21c50d5323e5f49f92129234e9591d2769185f503694e719ebd8872a21465aa5623c16693a325c4528a1880a9aa98a9a8e12b50d3f17b4ec2025757b2a640d170b3a32c58ac94e19e4ac598b71b625c528a72da51d311312fc4eca68a724eb78534358db16698881a324f8a8a422929182daa99712a26548599913e2454d2628f85f873a321912ce9395114b58c9da5619ea18a714327c9082d55347c14b5bcbf1062cd314d446412b5f5191b2ac851833d435bd3119116259d4d1614fc2c298a6a23240d4b24624e4aca6aa62322b4524a69352de52d2739c286aca1619e28629d6f2a660d630958a3314859593065c49a88f36c2969385f14e14c348bf2161b66693526233d1f5949d0598ad17a4b54326a14b09d26c7939c136418e73342d5470d917ab5955098a9629673a3e0f24584c48e93513ea189328c50d5310e06b2b4db1270ad1b6989672a624ea49551434b46c93f23c49c98a462ce5393b0cf2324ec8092742c12e49c264cd116214518870d66785390236464898b0e294ce95511eb0823ca716a1c45e89909b14e518db34c28cd709d484c7)))
(br 141
(k 9 24 0x2324999a42a664149093b106146808bf16e2425a89896216e29d2b09d16a348a291d2621c44798a19a514a6a5207a1846397a262262b799120a4848e9b218a3645e96f3022869d8b144c4c4408539432742e8a196a16a4884ea3e10a2686908514e5e81a4b519c2f44e8e213618e464932cc952562045986917a5149a91917e6c4238b509512e26c5e912628428b536428c8f93112a26a5f8b31024b46c92b2c416a12659a321368e98319a25253859962166968a586c88944d351010cd46495a3e4c82f8b309d24c5f89594619a538968c618e5e8a18b31464d85f84f1fc24c4d90a5699e0ceaaa4aca4a522442c53712b2c29a89895a17151d2d09aa8eab8989811a46752105ea5225a6996d0934c46284ba5615a4acb72c2808314a309e1fcc495f2da1448093115a29c25cb718e14e96a3e13152ca3853a6a11ea692d364fb045a3e14e9d8b32aa20cb388511e19ea28b742c5945f8c918a44c2cc9d0992d41ecb10934ec294890cd1622d51f0893224282248f28c2d48f96e11e2745b8b110b24cad0498b52422c4989a317e15cb792e28c5b91f4ac26a8f842a2642c9d92d1261a6418b731cdb0988bf34d231192420b3a8e33d2d1812ae9a8bfa52534a58a1a9215a58ac60ad47ca494316a48cab8cf1b252d311193144d431c830ce28c318c54ec0fe4645b8c54c48f23a286a2836448d6f50c9b0ad19750c4c48f18a51c9493b1bb29ca2aaa26a47459c58a525b428c4854333c6c829456a6a4cd1f12a12a24c328d94c424c9b0b13144642b5311365b48f44c604314b106690665cb7027a6228a4094e1322147f11f10a15a679221064a4899454844c5334ace7)
(br 91
(br 171
(k 9 26 0x49d2b28609d35c94ac62c4808b52ca2752b14a60ca3aa61ae5389599a2faac8a9a3a26e2cd3109ea5642cc092931652c4ad7719a1028e9595bc3143344f48b39c2d8692fe5cc9689716a27c9ba8a0d7194538ad0b61ec8f94b21641824cd728e1fc858ad2de22d23035afe28c2d94b23a1ec918ae27a1aea193123c242474810ad2c44dd3111f0c242c650a5a3eb988fb2e2623f8a3a0211eaa835d5358c51c56a460ce2bc166b18fe28c8f94b4acdb0931632a6528cd165514a39591434745790116a45c64ac223e0a335c4f8a50ce29c404e74a42c53d15e2de10535c6523a6c9172b21b62b88ea863244112b13a47ca19272de55449c49cad10a484aaa6e15eb089e9374740fc9ba6218121c5cd4d5142624e88ea3eaf854d2d5c40f6278930ce25c5145b0d2314bf90113127457a2e7d88594b2561654ad5f19245c4f8b54642742745891d14a314a28b536c36c5d14e2564984e9b2584a190519245cbf)
(k 9 24 0x2cce712947c4b5372b21b6565792aa0fe2145c4794c42545686d936b586da9607936c5711f2044ac26cdb296564830bf93139d451655842666d84f2a6478274db27a3645698e1062629e8d92f26982b52d09534cbf91f42c10a5685ed31274274b30560f449cb10c528c1a45689e102116238b12542747b16534c4ac8f8690d34749935c1e42b49e96214551c932be26235c57a961ae474c50af26e3f858a4e26e09d4a53113260443862a3a27cac92d2144b495a1626257cb19531534d496894a8e29654c8f1534dc554b99913344a4a5a568f9f61614f435c1a69893a26457d05364aa86ba3226e9a8534d9474256584855643652308b51c4eacaa694715a4d48288f19a564648995848e92324c3649e8bda424d4d59733164044d52b28e48d6f13512616f35d1d0939a655537202a984dcd716f2052d0b5a662fc9e95124e62c22c5b0c252c4d8c512ea288e92d1261324f462917514314c908f2c4195370d22ca4e898abe7d84587b1f66381e49d13625c3d88310a0e26c83f91e28c274c5af628a6482750114a6385895a1364acbd90218e52c51905171474991472d68c8539832b2a99ce2d64ac9f89f11d54c4b8cd11d31d1f0a59ae60c8292314a3648f95942d43))
(k 9 27 0x9a92325aa994914b4044c8d31f6584428c50bf10a9b8a989e22c23c930d324655c9f0b5ace39d331531ce8f89ba1610a3352b04998b2044c88533c4744b48f1323149b8d31f614e35c738b619e4dd6105721424d2b1940f29889b17e4641f89d9120f23149309190ab989da6a10a64848c8539c35d1f1315b45889914b0b4a48910e714e2fc4f92b3349d06793629c4790b12d3ec958a59ce5e83884e8c914c224a51a62f41c47d88529247c8591e22c34c474fb19e2645e8648e21e82d8bd1a65388988f06329c8584e13a29c404e7464224af91d2924b4279331332144d8a735cc70c713a085294a709d24c215470d713c224cd10b27c31d010fb23c264a496b2461ae448832669384e90118e3589a8d728e5248c87154c54c63a3e13a54cb104ea2e57c389511324145893323e2f48589f1fc2c46b90124e46445d3323e5253709098e13c2743c8912de29c8114652c51c8516b49c2149b12158451c7f2fa52431cbd0710833349333c2a6968c70814d4b69552962a29e88c8c72942450529207131d3139c1ec41853a6e23c2d97e21626a8f9170ba45890813a09c968cf64427551244b088fa6213a90a6a2265e8450a21462ca4388b04f88b19d0308526c4a499a1612a448830c74ec4dc98a5a0d74c46b1612da4a49920433c4dd0340409b35c81292102be93b1f6206a388b17a5884889489118e139ce1474a42053120a4846b90123c22c1fc6b889206334812922164b48f081484335610652064f89b8cf40435c5855f3ec578989ce24e3349086ba7a638ba12d2641c4b11292de988891160d74d48092d26213c8589b0ce4884e95e1549307b13a13a244c708e2da3392d12639c49c73a6219a8086b92a0d727440a06202278ab93114619ca493b266262808850511544d92d08124c2793e0aa0932247112a4c42e8632bc2444e87912a334459622f642cb692109d1e4a891f10611c1e91e6da9a56945))))))
(br 139
(br 121
(br 95
(k 8 23 0x1ec8d97b11b58c51d3f0a38aeb28cd0d352c4785e98a1629686913a236738a29962565783f89d2ac2bc588e725a9489b94b09b4449692935632c578ab16c2c66994b17a32cab8ab1ac16e6593715a4845a89d0ee2f43592d2722ac629630f64641fd1b38c2564ba3e0af1d2174388630762223585b14347c16cb71c632d3f06146c8c92d04f52d5b0274813142c62949b2d24e49f82d98b27266cb189d2f6c784b9d22b4ab9622ae8888e88152c2b4ab19623a57d1f23632503)
(br 87
(k 7 25 0x225274f4b99572964ac1583944c2a95515a274998e913d2566282ec8f1c451c998c54644e49388f27e60c44c4e8fe418478331068f84788302ac3f89523d3d15a58c95a4e52c4e86c8be56c2ed5307247c629f610613a25a5d9f65b8314950e23242b91f28e29456891132224cb12708f4cc9c91f2ae58c8e92d2aa51c158970ae0e4628cb29c16eb093d2322a651d270a529c4cd2b4a410631455a525644889528e274d3)
(br 115
(k 8 28 0x2f61314f42ad3f0ee3f8b7ae622caa8b7aa605b1f65ec45a4e554a9b0613d1fcb7aae62c65893a562cab18d4a6e2de11e93a960589371f69fa7a4644788b17c49d97095895962b289715a8d88c83593f1966294324e9982b5311313ecae95709e2f68894313a44c9589e959282a29252324b4a5ab613715f4cca197f1fc4f4c51365381fcafb164f4574aab1e232a2991112474b18fe1dcd785b10e5fc6dd5330ead84daf61373151b13d55c23d7309e52c2629ea7e49d030c91310815149b35e0ec2387709eade594fb1310d93ed1b12165c4e9762de58c54d3f26e8f8be88924249c538ad2622c529)
(br 91
(k 8 17 0x50c54c7d97622cb284da364ac34c5f12e26e27c2f92d38c3ec648429022c43482f10629c7f09f09b0b61ac4387f5949d00cd5b1f69691e1761767191b13f176ad8bfa4e4942ecad93f23658d471731a63a4a5899ab6b7841a568893a20a625cc3b9250974dc6487111b31443823d212d44f49ba9627a38c968a72ea4948e93214e0ca2ed4308f38c4e96224e14eafa566c87716a6c8e910e1ac25c991924743389519a2b4464c514e4cccb15313f0b6b1858a3a4f4b991925606b2ed3325a2623b8ada6e1763ec8f13922d1f)
(k 9 27 0x214364bb13a2449594333e5fc3b9632ae34c214bb4c4bd0ca314ab9b2176408c79320f24e8a29222422f53316315f4cc7710e1b22047192a10a9b88e8479572624cc9489d1c642d2146c1125e9572867483ec8d9b2588948811222745151b266484aa9a63f893ae617649c69a5a1a646c989191335fc9292d2ae0fe93943176888cb0a1a66176af92d11e42d1f0ac90b27a51c8d97b1764757f2b64b49c8cb0ce05d1fc8897f2aa4b49c91f3362ec2791e55c19d7324e818484938652d25e9192ca584851c61c62e86511e0543582e96a42c1c69292217ab2ab21b2a088c92a3a416aa098a0ba6686293a1224c9290929313144e8cd15b1194cc5a97340c2ac62996408718a70815f4ad16d28a23c488e918a2f47123e26e1fc214478416048e93923e4c4174a72ca2525d9611613644dcb08791dcb88a28892442149d1310774fce329467c56d3f2ba4b49c95728638c908cb19a5b48991f29622c29c719761362ac419a61b293a224f85fd4310a5045bc9ba42242af8ab9d22864d849d433164949593728a42d1915752c27d7315f1dc2f51b2ca27a4847491b2968e89b93d5542de6c91b1369488596f136474959371c64a4cb07f1d2888c5a061272be929732822fea1849d734f4b28b2a3227ac78909474a48d850d4b4dc65829c85a6e8191e0d923c4089d2c634cd78958be2145ed212222bec789f26e4a4658b99c646c81a6207742cab855cfb4f4989650855648e86ca5221664903089a166582ec7f16342c42c58936a1821ae60953ec4186ca162aa658409361966491b0c92ec50d5738c4949887110b094948d30fe585471434453f13d1c64a4ae95312950c9b891282444b99312324ac8e90347c97)))))
(br 113
(br 141
(k 8 24 0x28e23a0972c5314fc85927286254b384ba024ac3653711d31e82826e82a8a58c9d8b0a4e42c62afe095514a39572162c45b98f30e49c1984f276cf84a91626e29c9f93b5bc12e9093327649c9594326e67c5388e4844a92e67c2783309742c9389d0fe4144989b14e4b44284597a2b42d44733c5bd2308f14e43855d832520974c4aaaca51c12e5ba56404929371432f46c92d1434745385b9961434c4ad0714ec22c4b9912c667cad96716748d2714311e2d44e92b0b52dc93901155444968c25f898849a8a0fe6c91d24e11e438b10b74b45e9f617a23c4e90524a67c9d90b0b73ec439552fe49cc7)
(br 101
(k 7 30 0x2424a48144c9b94328223a9e90510e2424749b92a242a285ed3f4ec51c752021c42547913f23224a859431361c48091210a2549f05b96a5f85a92216e4c8b78d929c262d291d2ca59ca391f20227eb09bb31e504859372765bca504096a4585f9554ac8892e4b49c933)
(br 136
(k 7 20 0x31c4849b0b12ec4851311319e2645888b3144b92509718e19e90a8617625c99a3e1769d88982dd5926e1fd3328625d310b112e2744896562458c31d431553156d0ab26631d2d13317644c9289918a47c4ba321b49d0b73144e4ad0b72641fd750ad5b420c4f1222f423ca51620fe5383f9562fa5048c94316263d5d16767c25450d3924a5349094133c29c47a5a13944ca195b48d2706296708b23c3f84ea869389c95a5a49092d26e554bf)
(k 9 31 0x528ab11e6c9810d25c44394128e1c45893b0f22d451ccf0438a198e5e9a131e2044e5232b41fc9325a1dc4851f0c727c4b50b13929a2742b4cf1561dc4a89f2161431fca721417a63831c4288f2643c9591929c85e84ca72564908951922ac5889d10e6045b0a72ecc7863a5a1dc2b431c8f24c9b0c728604f9052642a8cf0e2504ac9312f4588c94e48f8d90ee24c9691610a1fcc508b2fc8c89709898a262938a728627a2f51d2c62629d840ab227e8f88708915a9694509f15a1c43b88712e2622b49d09f314214ab13623e3d84b89d1166784f8a70f65144b8ba136648b548425cb10245272d4949191233144288598e18e438639360e24c89193a09742c4eb1e1569e89895a0c726d2d1591b24841ed43232214a712133c2ec9686c8c525cb113147c8f07f15a2746c93f12e47c9593b2fd2515b0d923c1ec438a70b624d5705e58c364bf13f24210cbd9311f62f87d93e1b21b23145b11e2f63d8bf10b12e4996f1271ac102938c93ec1b293a563f87d82fd7b2b626d275cc2ae9fa3e0d91fd390648fe47c5a8d913e9982755710e474828484b524c528479b215a4c8418fb15a3f8484fb47cc70958fe42c214fb3025cc8f8b113624c7712927a49c52a5a26262c62898a7e1042a94125615a5653909f1a44c53303fb12928a523a03dac68fb2e25a2c54504b55923c4e8c914a5148e84293ebd8bf93f11e47c34892a5a4751908526258c4c53926651543123162294d908514a29c4389b1214fc484ad13a1b26481fa5a2c5272ecb7))))
(br 125
(br 116
(k 8 30 0x14a404488528991224b47b2fe2f44182b92a1a6a98ad1625b4314908a51264b8699361624084b8b2a7ea184fc9c8ae4a44b92d24247c1fc7b15e5382144889917a4ec6725a2d4908972ac18a29cab55c31429caf20640425d290ca244cb0579314a44b8812dc23e2dcaf05796d57c3c95d2ee4b53d12218ca3853a7e27c4b94b080a064844292d1264d898a524786282147f29c818ab25a2f4568b535e67cc7977147202b68cd27e8d85592926e494478b71224ac3393b2b285ada56ccb9672fe4fcce8d310621c3b8972862dc2d8851364ac28247ae61292944d8d316a53425d0b192314b98b758415e2dc3b91e3488292a0af23c490b51942025e8a70fe69c408b72864f894a5a1221fd1b080ac2414a692525a2445893140c9da4e2422bcb29570fe2ac9188519a2449681fd4729c4093b19234c8f89c92d2dcc7)
(br 101
(k 6 25 0x5795e559432ae0fc2f85b28e132a092909e19c3c9452064042d49e86523a52c2d8cd20426e579470f220c4a92957cc516e0c54fd1b0b723c2069ea3e2b44fc5856f26e85863)
(br 141
(k 8 30 0x364819252524c4908cd29c3492d0951fc43921106334a723a26c9492d18a4498f16a2c45e82147f14a4c4668ee0dc14a324a70c62c4bb08514a2ec588bd25a698428c71a61a4c789b2064b45e9231762c44f1260a74145148f19a4c53f0a517638826ea295b23a5945e96d24624c438d329a1c4a089b4146293119c2ac131364a518a1b2a394e1a431cbd25a242334a58d305e19c812461b2c784f1261dc7b16f2da52c989890d949ca18594d91024a464abe19757c629292fe50d5b09b4fce71012524849888093651c3d89f9055849704ad5f162b289593155c8086908f0aa6bccf8cd25a4989b28a5b82629397658c4e8910bd40449892a064b41fce70a719c2ec739292c4ad)
(k 9 28 0x1f849ca529c4189b05282e9b26393b13740c49caf0c734c34c6525628a55a020571fcc50a747426c711432be26c6293f0e2534b19450f252c96a5247c2bc4d8ab94e1945589f16a48c2891f5c429457a8228266848c7f15f2bcb108f28a4986b89319a5d42792d2424e40f247a02272274b103691e19c5589d2ec40d6114307f49ca703f90323ccf9672264ecb18cd2962d42d86751c40c9f0535031fca18f613f4f47f2967388f2ea484a689f14e2729694728224429c812c24ec4e98e2862720fea692b25a59c539ceab8504a6a4e5784f8c747cad07110248427ca713a51c2cab09212063f850cad50413a3f8a70e2ab8c90c73648f8c514134c294538af23ec08a19224289084897a47c9394725a85897098aca4b44b50b2ea5cca58a71622728085892d48431c411410a758d1f09ea723289ba560ca10231cad2fa2644c49d12e52c4f45692d13242c628b120259d270ad1042051d09d4ad571392fea1847a8a2722bcb49590f258cae82749955c908c928ab085785d8ada4e62c9c95f55c959732c62ba8f847a5a16ca58d326e3b811e5155723e314b097627a57847a96102698a293a13e2b54324cb713f0c792248d130f64e49688598f58c40d3b0409221a5271d151c24e40a3a0e2648408ca8d2908568d914e47d3103d8fe0ba4c91d1922bc3883f2c451c4e4b11412444c55b0c0a861b2938bd4fc10293a064b4a58589361029491f0caa4e8582a8b117a0aa448ad13650d2123c2c4c083289b4c4348c523a4a431d3d1ae5b89189912231428e4797a4f4205611232ac59ca706c93a648b7256a28558890bd27c5794110b2449e844992192538448911ec49c5d8891064aca590312e50c4dcab13634c57d0b08917cb10a19922045b8a721421481855a422f4578b528a2c4c556525))))
(br 91
(k 8 27 0x27c851b263cb992517e4ea8a5f94b03e0b4929a62522464e8bf49c2fc3b0bf124494770930fe328e909386c97e409214444cc49c8523c13e3288f2229c8478d90ce96827cd932c4b499a3e0ca23c9588514a48c15a42abe4b44a51f0a7314828c793a11e279766b95705d85f8b291f2ec4f93711ea186b0bb27a2c4a6a662641944784f3165ec4f8bf26cd709bac63a49688528649caa8c52b626c4791f16a16d4b1969f89bab21a68d8484a289914a658b11b23344e87f2c649c9591f25c578c7)
(br 115
(k 9 31 0x24d7d14a2449d92310268450c31d3f4c414aa1a022fa8192d023d015ec678898cf08f49c6287708f2c4990b515a328a5a8a14a538314a195f2c4c5246484b69270c750cb98d74043153f17e33c5393647c31c852620ce1952b0a51621c85685699a51529131136258628639362fc9f91f1164ac8e93115e49863a761362c4499761324f4ab4e4ac8c90d909914e15e488ba26ca1823c812d450c390e22b64e82bc8f12c648a195925a4e4ab87112e2ac9f847a964ec95962286568bb08191e9186489090248cac8aca822ec274ad10a4753d15f2868f81624ca8a4fd294942dab295b19e28a92862aaa2469499115a085314478a72864dc18a4d94348c318568e2252af84a94a3242444a9b218a24cb68c914e50c6c89114a25c9f83f9762866796232e90a622be264569434cc4943656d0813144188f2524489f86297e504ce8650ee2746c9892724a4b788949c33c559552ce29c33cc51621625d83f9b229450cba8c54cc648bf4ad1b0d722611b4c54314b40c9292d16d4ac908d91374cc4cd7333e2865ec969035fc31d1f1434fc5789f97b29640c458af20223cbf11318750c4c54d296286a0850c8f2b6b992b08f2bc9f846d652fc90895a5a29a92a4e0951dc3d8b69321323486d0e23345389709b21454cbb08f2bc4c4a693f2664849c9252ac4e89b8af2620febf8bf24a47d2b0c896a3298a2fa2b22fd431414dc5fd751035b44cd2d0bb494604c523e4fd1944408529c2a94d222224314951211125a89120250c46cbd192294970b61c45f91f26e12b08f26cb51222249e91f17e334648bd0e2458ad0c64cccb)
(br 129
(br 141
(k 7 18 0x629362c49b91e34c4054124e474968a093b31e324b1869a6e988ad2fc26c2fcc524e4148e92d29c404cb0629232bea284da8247496ab6111594af9052464ec8e9274fc2fd25052d252825b496a6e56d0b17617e32ccf14123a33d47)
(br 101
(k 7 22 0x9913e3c84ba8a444444690392242d4910aa18c3885ea162c229cd91332021225393d24a13e6c91d5f426e4fa4632433c4289512226c6491f2161c48108f3341224c5372225289b88b11256850442d3f244988be98a22442c9713348cb394b0c5216514cf1132626c84fa0219a4cc2b8e957c25c5f11127248c969410c657c4d88729a42c929372d4ab09b15626e5391f2fc17d2c27498a2b4678b0912244af)
(k 9 28 0x4ecab8594ab92329a4e833d7f0ee2bd3328235c5050125a5551113742ca5888a720d624abfa8a2167484289f10e1563f9bf0460ec3289710211c3b89b0b09112722aca72160ee8989b9362624ea7e17c1628897318a67889abe55415a4e8afa6e26c2f9ae0d733c9f89f514534be9692be29c9d90523a554ac93d1312b29282056112e26c899d24b435c4593f08b44cc1874a161d29d89da4a25d370a5055af69ba72156a2afe2b633c8c867ae61c45695f10e2aa3a49f0ad5f55719c15e88853a4a2647497310e5543b85791108934c928874dc2bd5b09e1364dc8e9412762641d89d24a5cca59570ee4b89894d24a2229c99e1374444f5252962948e84f25a4e47492335c102929391d22aca595712eaf83a4c514b57d1f0a512529d451ec13d5146c8c513d4dc38927494568acaae29c56d130815843145882c8e22724c8690a72442451919e3345d0b12b2b293309eab265466981282282a293320a4b4b2a9a145174aca0247c51417e4daf649cb290127a4fc999391b24653113115d4e4ac9190b2a3855d5f5b426c629261b249ca503889928e69ccc87731493961127534a092d24a1564057d12735c54c5914e4dc264565612fa4fc92852d654dc2456d0994b4274678612023ca3288812eaca6e49cbf8cf14e4149693327e55ca389314a4048f96d42c348991225b44489f99a2c53729a21c2a8630b11c427c4b15b44c2669b94129a44c318a510e5589b91325a50466abe24c1fc62a3e11944c56afa0c54dd010c523e4f4a08ab2025f4af8910c6a583489b94a8584590b35c4fd271330da2d43f89f2fa42c9b05690a2d485889126154ac913202265613a48f)))
(br 100
(k 5 16 0x4095d1212ac973025bcb68aba264ac9d91f0ab27c25cd90f241496933)
(br 86
(k 8 22 0x478810949164cc5d817c6742c2ec7112716c2ed6915622d6f17e47c4987131654c9126e10a494b79290b14449b89323e3f8444bb26e1f842d3313149c9d049a524dca583f92222c2ec8113a10a5587b2564d9ae01e5392425d89094e4ec8891f1291ec4e90b35c42caf9010f6a698e0638e217a9889110248c4c49d1621764989391617a908a589098e5b44995347c26e63a761335945d9271611b45f921132889aea1847847afaab8cb08f1d28d8684cf236668af)
(k 9 29 0x749271d2749365844f8a509f0fc5e8d90ab2bc9e85bcab49417a42a525151314e25233c408a70e92ac9292d28a339a62164fc338af1024385eab6137494a18bb23c52d571450e942c57a5617a0cf44426d3f34cb989fafe4aca285aaae19e50ca725c52c859470ce3649d8770d6204558b88f62744b84d9622941ecaf34d1317f21648c9c94b25a21d2b0be23cab8a726451c5a867a164f46c8bb1d22bc4e8cd14a55c3d8a731c4fc9c97e47c2c41431749598f2f453893a464c8698f62045f8459561b25286cae624a9685897627427d3b23e4cc244494d928629c4a89d2620d6529332141fc930294bd0d647c9da721365389e9122028989ca9a4644e8812424c42f4911562ecc701561e49494a24c184bd0a25043894727631467a7227c409321b21b24dcc793b4f46989305e42cb185b10e2549892129c2649d13b5345f84e976b08295132422fc0c29b92b2c414e9393925a3d89b91610a484bb09f8ae1f8339561620fe22d270b12ec9084597e4788998e8884490121626e52818491912428448a51321ec33861266388539022166985e92618e23c8f8cf2164f46990611e488478a754c9587704293f1a61e5432de19c9595312233c4790b26c24c9992d14e2466391f102948428ca11e4a8bf15611e49cb13a4d709290251ca190146c09114e1d4448811264b85b13f33425c8710a47c9d85593e16a2544c99e35c4ac92ab24b50b0a50ca2541d252a522054b097097224cb9730ee27c9e8a72961544587136408f92e4846c86b204a389313627c348710972545bc388da21427cbd19a35c214a70f28594b2726293317e2bccb)))))))))
(br 115
(br 129
(br 141
(k 8 27 0x10a24c5585397e224388bd3144646293b08e1dc938adaf217c4fca714544c4ad7708f0813154711914e4ac89b1618a49d2533c18a574a694938e4e4cf2824acaa99b28eaf85583f94e13a5f8ad1461c4aface18a2d4518912e2504af8534c5275371312b4bf1164fc828db0f617c428871925544b899126294a39370c544c558ce0513149b96715a23c4ad471312fc82862a6a57c315251265885f9310c54fc478852aa494c4848a3257c519361352244a85304ea6a5f89b8bf3145385f92518a4d84d9262264d5470c5141264798b119e16238a562922c4c795f27e13c6785fa0a2242fd2b28e939b22b69681fc9b2464ec4b93507649c1f95724a57c4ad470a319c278a73364b4679760930a2abe339b22b424d5b14e6c42c4c507615a3653f09b4b4fb)
(k 9 30 0x11ea982b4a9a722153117e24e67893a664ec24e4796d1322fd23256262a489ba8262c9a89593a24e9695f18a2048c859caf8db2564fc939134cc4d8c527a2ec6c89383fafa59c4d93f0e2104628a9a7a588245714dc4fc8ca821764d58106291e98a4a05196223d1326e4b452891153264a089ba9a12c9f9561462ce1674ac9cafe14c5fca709e52c2f8928aca569f8b318f24a1744d96d2725fc8f113204499555f455d3124635c21c31eb391e264b88bf93f2ac4e8a313f2bd5304790e2ac4e93f14e3149597e15a28d650ba62cbda3236ca582664eacaa88568a632e588650c55cc5453f0c54942c56d2aa2a2a689f9b22ae37e29c298b35fc578d72aa9586c8c506cb069f95b0a629c52d010764b43d8a326c5e423c5187914a275012aa11e6c8a709d5c44645124a314bf0bf0a32aca8a6a9b89388115e4dc4e89baca4d4a692b51c23258ca695109991e939875f4a08abafe5dc5653f26a4b4988d728e2fccf4442668993d0b891e49c9d923494495811394aca09492625b49f92d13d464a8935514162274ad27e51505092819cc51364e43fa222bc9925a24c988bf1461c4c5a3a25620a28c9e8af17e8c92512b4cc26d3f0bf6645148ca4e28e9881fc8c9872824b45793324a958bf2b652d8b12554c0bf4f4a39334644655f4dcaa827e3f94b4dcc59532322b44dd5b0b12fc544b306c92526a4b4b1a6e5389ba662ec5794719e8884c42b63f88915d62d1925a2be939730ce9b893ad6232a394b23cf3))
(br 137
(br 147
(k 9 26 0x17a91852a0a53467858a8e1946d8ab13a57cbc9191023653928a574999472861622acbca7a0ba4c90525228a80857a46464668c912a274414a516d5448f0ae85b29a588bf17a2cc638ab13a0e4648712564d48c92211e274558912ca48c9b929102294a890a2a22625349e8a523c1c8af15351c4c4a998e1431625ea4613948d2906536c9a8679562624086693a162928b294714a48c6d88b2be2bd192b44c45f89b0ce25ca182fc40936628631354a4648c71b62944e85f86736465c4d8ee129272c88c71b24dcb6912262959472328d8479190ab0fe54ccf98f2968089d1392bc9089baa20994dc8d8771ae2cd2b0ad23254c98a4a51c2563f9330c6264579b214b23c4f15331e31ca3ae62562b53509932e31c4b89d18a2cc52a3e2724d49294329651c8f85588729647da72fc26cb987b10e266588ab1374ac9a9190c72564188d97e15a2fc9595b2da598958ad2bccf4440862bebd93723616245826d532be464c529647866c8f2de6acab97b2564d57f09d6fc18d970ab8c9abe46cbd91913ac18632566fc46d9715a15623caf06caf2272629112a2b78589f63f8e395923623ca58fb51c16251d6f4a423c23d4b1562b49586288f1fc4f0afaf600691647ad60fc278989f64accb91b0b61dc3b15316f23d4312b08652c4791b0f62a62d83b13a2cc889192e617b23c9707f2b446c4f09d2bccf02553722c9e8b328e13ca189747cf3)
(br 141
(k 9 22 0x975bc339361464a462a8e2cecb847a321b69987708f15350ccb9b22669a85bc488ad0864d95732e06c19d1926a4589994331c4cd2b16f067314589390895b419d351670b1225430c7146298588ee1124e4428a20ce57c42a561392c4ad2320512145a93a031a8657d972324b8fe11e11e52894962274cf96d07f364628c6a564981675bcd926c5bd9727636c9a8b78ee0ae2f9570c74cc8c858844a6a55d290c50db1452b0fc57c4783f95a3144f07f065c7f5bc638948a2448bd1352b431c23cad50c2544d4a1912238a68a1b2e2b4a38cbada4449894b24c1fc4b8bd3151f0c712e5b49a9b126218e9b8c535218acd8478a22be3384ea320c519d2b09e08f2a64ad5f18e558930c747c50c4d89c91e10224c9a88e03d4653713726a988a1a3e254c785689e32ca333cb13143d1562f452cb51b22545283b1b624a2a87912226a0eca31351dc242a3a7207a4e5430b295a4a4ab8c915624c6c8c513c1269a8c533431428ccf46457c949052324d4314b52aa50c5e88f94a10c22c4f1844ac3087b11e28c28ccd0a54644e54326cbf)
(k 9 29 0x9284d8b7abe56c4999709ea58a98fe4ec6791d246544958bf023caf264988a51e61944d8cb156515390af0fe8883895a0e227a4a5572ba4949d8a8a8e518ab9532f659d430afa8a318678518af2569ca6a12928c62a3e05894310e2145696b112404a28e213123c9b156575390b795e3f84598a2a2c189d19e18a8f95f26a9b94328a51d6f14361c50d5d0808d94e56d123286a5844aae136208568949452f6a198910ae783f8a26fcd7880b3e2e2308bdb1e19e8891d07147c0c656a6a262a68811221435152515e6384d4f31560893cc6293d2561443ccbf12618a2accb202136948294cb5454b1255d41847f0559469c89aa2227a28d43094a965ac9a94328a3ccafa6e64c2a2a185bd3d2a213ccb8fe56449844a72104b982998a1465f828cbf4441e6579374ac28d2907f0e24ac5f99614657c105251374444b86287f4ac8b15118a80aae1253148894347c2f4528b31562bc5a8772e6444274a187f1562bc5a9675b4c748412e558a51e624c5f89295e2b4888a319e8c82be33c771fc4989d25235c4184f2ae17c598558a8a524d45eca307f4dc275190895bcaf13523251c2f9292be6589ca8a2a249413a92a32196668b31b62a2888888c252c4c53923c484888a393b464c70db18e23267a862be2725193703598e20c6595b2be62d432a22cc2da3e23211e579372be50c254cb23e1322bca18710ce3243c91f13c6d8b331533)))
(br 128
(k 8 25 0x58d3124629c5797d11f23c949534e4968bf1364f4959592ae2b21066389d09c9464792b12e286a588f92b4cc26c48cb75ac26d6d4845649995746454d3b02ba6e31c3ec5f88b23c4e51f1394a4a593b11248c48a4e20a2668f95f2ce36cc08a32622460c747d632f64cc958652fa54d3927a26a48c94aba20aa584a4458db33e23c9994b47c93a5a12748d5727656824eb791f296a1863ae65544dc873522fc50c9d23214349d2d09d36c1fd331315c49a8aca5688826256862a6e25c6389913a2526b84e9122c6a189cada4ad1f2762bcaca9a14b4a4315211f6658959192ee4f4b395f1124a48293b146484a68cb2ac484959331f632d45)
(br 130
(k 9 28 0x1f626e6c9732ae28c578a73cc49c7727631c5d93f2ce272aa8bf16e9088ea5614e2ac9384292a5146388f26a24c59a661f628d2902ed51262514f317a0a34cd2118e4a49a8db25624c5b94119a4fd1908caa2644c092b0ba36c498b127e4c8498988f25689089d5342f47d8a51262b44b99611e2dc9a92754c9f88724224ccb97327658cb38b31273ec6dade2661d89f97e33ec580d6a99331fc6d92b50ca589389e0b71274856b31656ca592b2ea1945f89322c23c971192ec4d49f8894a42dc4e98e29a26e999968f89996f1352741373cc8f13a3349f88512e8c8930ae26215c4b89b29c28d4b1b22ac1b255a3a24ea28b111f3ec6392214a24c9c8939b232c3657111933c53824e9b8a523c4988c94e3649a922179364489362ec274558ad17a94827649d1f1b229c3091d31260451519244b49792ba5c49c9292fc2449c91926a5248903f8ab17e5291919a26c9488f28a4744aa420ad4e42fc891815945153711e272515271495b44e5211392942953b2c51b)
(br 157
(k 7 24 0x23622c4884851f31c339590cf4b4a88528ad2369388f94655c56d3308919292836d1b2fc2fc46d1f14349ccd11f176958519335ec46d230c74fc3344599611b47cb395728a5ec3b8cb1e62ac6b8b32a24ac50d272b24fc970f312b274af464a6939)
(br 136
(br 143
(k 8 29 0x15114b2c4128c719e20c6d94b2b4a18bb14a27436663ae62cd272aa1272b43ba6a6045cc538b53144e4b98f32dc46c9309312766c9a9434ac644144a196f0f35cd271266049197154c6c4b6a322cac58cd9372aa62c8c88caca1e65688119b1942b49996a0eea584fcad50c50d7307726e1fc458c75bc17699a462a2464cb14b2a64642055526a242a18cf4ad63135266524a395b2a652cb693f3120ad5bc5294b49c12e3b98a18a678cda3229a33c9a92605a176288f327e95a622864dc4dca335c28c939510c74651d13913f19e22c3657128621d1b24235c1b6569391662dca18a549cbf)
(k 9 29 0x12513718e0c750c7f16e54c4588714a2bc91a4e30232e19ca59434dc578653144dcdb0458918fe9b95312e28c5786d97e21cb116318a2c55512d192205190b58fe31c3194b15e25c5289f98a28c4598b1b65c53111924c136639762b226e33c4591931e136bf88ca7e19e598af0832fc494db10e15e91a4e2944dd6314d4849a93a11e35cab14e11e6599e4fca58912d255c9895532a53433c9fab61dc2f8af12629c6c93925a48449c338bb0a224c6c8a728635c6795725a55551266127564bd99f0ce4b4908db2964cc568b319629c6ba6e10e2b46597e32ab39473169586791d2c63644fc9587f28e5e45d85da32a18b785399e998958cb92b09d5b47f0ab2fc428cd13f2ec1fc9092e464c516507f58c5f8be165524ba92d3325c4a98b724624c6c8b298a59c659212665748f16f55450c9382549b3145684f19629c3646308f17c9f92b2321b25f8629260fe3344acb107f2b41fd3313619a638a70b128c26c9588514e5b4519b26789589f94e26cdd8a32ed3146c0ce9b8565652a262caa91b13f2b233a564944fd4718b4cc5681dd3715619c518bb14451c49ccf6ec46c95a5a29c49c8f16603589b1fd2b14e474b194b262664c594726ea18999960d58fe939932c652c8d8678ce28c5d93315d2f69285f28ecb81169b9251b29384ba7e13ca395317629cad98b146b983155917646c968a34644ac5595e16251c4e9512b2334bf047a4e54c298b9a7e56c998a715e2fcaa8cb5bcf3))
(k 9 29 0x2860fe314518952421126394b2b659d5f07f67c1fc4796d256c786725a24c29a4c4a086712e4b4a48ee54c2794b5bca38cd1b125628298a7e15f286ad847a9659c489472ea28e668b72b42942dca694765c264cd92928e9583f9272b449d2d0658762b4cba6a28e224569463124d49347c4ac4853f51427e2623f8a328e37693ade31c5fca588f32e31c668a350c9682f8ce4d89e893a7a569372ce58c6d95f17e5a5433024d447c939572662aca0a7e12950d2b2b25b42dc49d1f4b44d4969234845946d8bf2424ccafa8a24ebd84cc9d18a2b44c93f2824a49a9492d24b4ae98113d2ba4cd454942b29393525a3348f8612da4482dd3f1432422cc5296525a5b4baa3e6588f94624e1025f8c72665a42fc7935a104d89a10e2264428998a717647c389b61b6518a28b69969085284092e5b45d8853621c49991f59c4d4b691212360490b2228249c2892d28a224cd0a38e2505710790bb3249a8ab19e102c68cd15d4a45e9231752424d4d88bd19262a628d82ea989351356f4a496328a11e998c68a359459c9716551c6049699122429c8546c2f42fccf19a51cbd9331129388d8ad12e2cc5792b31a5142fc8f94e49cdb19149447ca08bf15624c6799656450c8da460cf50c558a328a28699aa2488485332824f49a84f58f176ac9732924a4a396d28631e14cb98cb1362cca195958c67d7f11b33c2c651d1f33e544a19596041fd4511b19c28e8db0e146bd8a1aae0855d52b07f13a50c95890a3e10e339290bd33c488a9a362ed270cf1454ac8d92e10e49caf013d5d1464ac2ea365f9e68c88c846d812662ec518b53624099108cb020942095f0f22cc9e8a317a36466a5224e4cc9cb421023883287e2326386299e2321c5710a32469896f15e24e2bcab17e4851d)))))))
(br 143
(br 113
(k 9 26 0x911325c42d496a8e484bb9752462caa082155d129595310b70b758ca188b18e25448a7a23621d350c724eb68438992ea31c5aa3a23614a4f87710a2749088716b2cc2d8bb1323a84f890a365e832cb523a6782fd1b24e2ca63863a9654ca893d23a9d8488b513249c2888717a2744995e0fe27a5789693e2424b89ab3a60c8d8634972fc4f4993cc21c61c99899a6e5785728e33cab845a861b65d852d3931c27c5d85895e13e63a4223c0fe6c8c91624b8b1897069484958cb11d52c58cc72dc574ab82a92e31c9305118a232a5a622722725797e2fc48a6217a8c8b2b1219e9a898ada16ed39330bf4e4a385f89e16e288b58ad1b6638b1996306b789887f5dc31d3b08b166a18639768d82c51b29661c4a89134e2b45288b17a13c484998bd2ce2b422d2b33c52cc705698e6d8638db1fc31d3b06ca829c8af0ad2e62c46397693a2218e25a29494ac651cb694928249c4a93f11e244a59f618e58ca393d11612731d6f1261212dd3f2862c41444399e19e2784fd2124a4d42793e13e122484c71663cc4a93f1969689089f236c586391e0a530220cb718e244b688911e2cc6792e13e31c25c56a369d84b96f10e5449388f2da4ec49d1b5dd0b07994d2544cc9191e574464af0b72fc44864a421764c53509f22c58c22d372b42b54b0712ba52c3d8cf10e36c4992311e4d56d08f1226388e9320f35449994318e9d8578971924c49d9962c625c4588f196858208692ba5945d9490aa31c529912e24644894146d050d8827d3710e554c394724e578a252c0911c54b24c5d82898e2aa9289089324e8589383b11e1ec9290b18a6784dd573cc24c970934d42464389f2ba54c2969cace4c44ed351254fcc785698e15e4846382b0f69b8c994b42c99885a4eb784d4c746c4d465c579892daa39532764f45684f0af4e436d5113e12e9f8458db23621c8f15349c2ba8892508b46d4b15107f4fccb2fd13)
(br 121
(k 9 30 0x11e2bc2f86b0f632cad92b0c93ec4384d44454149cb701fd0549c6294e20a2389f92b2fc4149e8a0a429d888a724b42753323a14e2562b8ad927176af88308716c11ea192e16a464a184091949c2ed2d2ca5bc2396e17e222cdac614e9d823cbb1164ecb795b2ae898465570e223c8195f08995e15d2712e50c4acbf14151c10693844a42538888b7a4e5b8b78c19069993a22658c4092d12e7daa62c640c4f99730e1dc5cd4714e3147d82bd5326a25d130bb4448e93307f2dc9cb1612e2dd0b13f3a48c93d20a48423ccf2ba2c4989a10b14ec50c9749cc587b11932c2b55b1272325384fd6f3ec15a55d6f0a216c5bcb714e4649ea1604324e4849893e16c2887727a8982929f8fe574598b513e4648998b2760b71fccb2fc23c448771734443b0bf4e42aa9090522642ca30b2ac6474238771125ac8c8a727249c1fd530be13d1fc8f19e1ed3315b2165749e8cd2de262938cb27e3ed2d03f8cb10226a2b97e1629695f18a66c56c7b12e22c8592740d371551211b355cad9872ba898fb093a428292b1512429f88591360444d7128224e98820ccd262288939312563147d92126a25849d0528220a28841a4213ac09311462fca992b2dc4f42953f47422c93a5a24e25aae882aa28c8295274e4465474a42ec45882892939262af91131e51c272cd9272dc11d871441442aa3fa562b4b68a528e4d4449f614e0f69082387728c9b88b0e22565b85b9f69683644c96d122274668ad10e13c448e91448308c9111453b0ad1f64dc9f99711614e95ade2564b8488b116e2745296d1414dc9f94704e9214c42385d1922b5350a3314b78909033344d505031122d381d8cd22441425c7b4ec28d39062a2240cb52fc09e12e15c1dc894d44e83fa7e5f8a98762ec4592744d1b)
(br 125
(k 9 34 0x2645e84094e4491b07f14e2a24d485946202ab83fa3624c49cbb2b427c388760a34e492813e81b5224c8d9122b8829034f429c40c8d8b52961dd2719a1128991e26e13e1d96f25c27c404818915343d852a3624c9d09f0aa25c818cd23a4042069ea6e6285192d2c61ec44d392ea4fc479252ae474819055cc3a49aaa61321344b88d94640c9d91d2a242d2b0958b3254478932b654cbba9a50443967132414a393546ccf851c7f49c25621d1b14a264a392524e4e9510bb14649cc19532c6494a8859d1b4e491ade2362365682b2b654d370989271668d85d89f404a8a5204997651c56a364dc528994b449c51ae6176204a98b6236a588d8a6a4e4b82ea7a26e30658cad89314652d6f42c57d1d2dc414a58909310a59d282a6e0fe5689e94d272948479264b449ca592d2aa53436d514044042b9570ee4f49f8932269a89b9352c649c4a97327e6288084c95a324b196e0ad4dc919292263149d0c54944a52b0ad18a1fc928b726aa989e8c513a124cb848d5124e4797312624e5692b40c15d1d2bc0fe26a4e43d9122bc4f96a10a5d87123a4146c8cd09aa364e844a1624e5e88d9272944d4a309891e5b824e42da923a4494e0a54048d9052165981fd31141262264929472464e885af224a9683936a684538909122429485b9d22629c89892d46c504c0a6a13a0aa3f853a4e29449c9105d0ee27c8914126455d1329629a85a025684147f4f4c7)
(br 142
(k 6 22 0x518b312e2ec999032be4d4a989ea8626e888af18e24a272a195122228c539b618e3b881840a225f881a0a26e6792d24e4ac5b919)
(br 91
(k 7 28 0x13a20c5389f16f294ad88f2369398b302858a6a620eca192b2be48cb98bf266296b189896318e1ae9e8ad1fc2b45288713e2645188daee3a4ab94319a58c6489d4644a49315e25c12e408a712a2948d88f25a4e4a59331162bccb08d8792ec4c8cd2a267c5a8c71d2364658af12e49d01)
(br 129
(k 9 30 0xd7051135146504bf27a4b4b88894942bc51c529352924c52719a17cc09772c644c328289ae74857a3229c29c7487217e2b47f05124652ca38d711625c4c8cd3026f4aa9350ca0d24e98a24e0816c4a692512723c568b115329c5114d14e4652d0d725c5344b4db24e5789e8cd25a4c44b8a718a52c9a95b15c544749712822c45683f0b629ca989a9162be928d70813142d4db2262ee9392d14115d4c5390cb46455d4b2fc5dc4792d1414950b05f9272963152520a4649d4dc44c23c9195a2ae5f9260a9973314448ad14d1fc1953525a57ca08adaee9b89d13958c0e274ada08f54d272164ac8c8cb4044d49a9551666046690e13c2b83f09d29c21c9716332c528a30a31d4bf18351c21d770c19374d49c8854c451c98ae22d65e851d632644d4afa2614149cb1913414a682389326e8589a92b3142829389331e3146d9551414c49c90b28e44ca691e232a58b6859a4e5dc538a314125c2a8b11271969f969127414b189fa7224ea48af98a44c3154d15724e146809132c62c4b8a8e0864c4899632a65354b10a10249d0b33d1b)
(br 71
(k 7 23 0x3595a22d0b0fe28ca9933246544a18cd17e1b66293d15e25cb985f947544af9a90ee2ec439672e615e9b9b61b66294b0574cc5689b98e33c4052714627a4ba261335944a4cd20a4444b9232ae4f4a1a322b64a4b789f15e32c4b8bf2e650c919332a633577)
(k 9 35 0x17e1311fc9d87728251d190834446683ba6e08546488937106146668b50d2438588aa13a3894b0911622744091602394e24e448ad0a22bea187f4644e849a0a19a8098e18e4fcb995d2ae18e16856976112404588952522487708e17327e9a88326e2ec598871922545a83908e1543b8b12ae15a9ea7215e5f81c49f8aea8826458a6e9389ba6616608ea189ba4e8d88dabe0e227c4585698e4086685697e2c4650ad0a195a49c9198e2cc9e8bf00e24e928930f615c4383908e46c9d0bf1762c4c544c1fc2fc1ecad07211d5330e5ac2754b0aa13a628e919627e57d372721250fe25c4a8bd0aa9086598a458a693913a54cb58e92e2414b295d24a264604654a418a518b30ee274570ad18a444cf89926e2debf8ae99622cc396b4d41163f8db1622cc2d9731762fc3b84089d17e2cc5292e1b688a4e0fe28c529111061dc659354cc2741445c4b693d09e49cc089150c0fc7f2b4274470a3264888830872cc62c6c87f1dcc735c5bc4949ea2622633c274515346790111656caf92d13f50c9194b24a2144fc94943242898969466386d97618e59883126568448bb14a2542989327a4fc519d227e484929271dc55d7723224e0be11c5199e50c4988346c44c7f09bada4f4409291272864f4c70fe494a708324e4b89f832a3609f4fd1332c13c4d49694b2226789d12d4fccc8932a219ea19470cd18e2753d09f464b7ac609732c18e8da8619e808908ee69cb793d4ec27c18e3f8a714ccb8830569b65ac419230ac20d8b13d20a4490112615550ca894d2d61552905698e1f89702b93e294e90991dc16331cad322484b689f0ee20c4482d126294248d912a2c42ba5a25a8c80fd37444659ae15529a55d294ad0b))))))))
(br 147
(br 121
(br 103
(k 9 31 0x25c0baac96a51c4a89b0b3314538bb0e316c5acad15e4a48d89e8e91222b44389525246d7d1372742cc9694d2f6595a528e4cc3691e2c4208a18bd1664e4429c614c4cd3b15e0f65386917b5bc5842c4e346c568bb04591e2cc3d9af1c65ec5d8971fc2b44dcb117646c968e91664d83f8368d90a62ec9989f0ae478e310e1c6598a715e4a85989916d19aa181ad373a43c9314ad1104189b18a262178a74446c88b08913e3f89528a1c6348718b60a64293d15a2ec810ad25a9a8719790b51492360ba458b127a69cb30b634c4b8a74dc27c9d056af22d48109aa561365153712a6289b84da22352969332f611b4dda32422545391e8589589110b27c2cc9d1762545acad19a2865885e8bb5cc4acaf0af4d50513708f25c1d8470ce1ac9591b0b226e988bc89e095364bb09d2245e46918f106222b69611432641c84f2f4444e909d31426c5d93e17a42857c5eb1e52c2791b25250cd59660b523c958831d23145e96b26e1aca5ae622250cad16b08e51ca58670762b45d8b635e4a47195e89834c34ca74acaf8972a623d03)
(k 9 38 0x4149b05610ca39630912224cd3b2a65ecbf84b35e1ec4b8599562ec2224f97b27ab7819d19176af84785e166278479f61a61dc88a161668d86c9c64ac4dc5984c90a0b3414d917f1667189baa63a4464859110d62eca391e2222228c92923a54d4317f1c625610e8ca2242c4f02de88ad626d3710a166858831764f8414d92167d8408359562226c8afa3651cb094504325c27c250a50a2598e31763b8fe052a7a16a4a83b176524a693926a6749292127e314589c62425585d8671625ac3d8c529c3148ca5627a3353111941438d6f1d21c69488e9f60a611eb980431fd3f0764789f18a7d84b8f616c57c8b2565acab94b13929615cb310613d5bc4703f91e46415c9527a4ac419562424c454c470bb23c889572322fa52d2b38c08a718ab94b5f44f8b0abe5ac5f4b11910ec7716f4a461cac94b2be1144e92b2d62b54744caf0bb1a60a54f47496f19a1c65891d2bc9490b1f646c9fa5a11e0fe4ad1114d564589a737a54cd49631793345654114a38c92a2255ca29352625cc2e9392429b8aba7a0d323d2d10b29c4ac4f07f12b26e889212cc484fb0b084da223ec968cd2e648456a6e4f8594b58fe2d44449f1764f4a292d2428c89684cc9b08f2ec23c8316629c958e34449e888a425147da86161444ab96f13e8e82152b57c46438d2b1f657821623d3736415a3b85307613c948d955c2153106ca6e908af4145e46293113f38c1fcfb24a4b51b2dc07f0b12ad2b0ae21c4148593e156b982b9d2256279af29c1d92d23654caf89b91e4fd03))
(br 125
(k 9 27 0x59463d570c7262b297a4045889108f204649350a70a74fcd914d1474fc958c952423d2313f5bc2fe63aae2ca5b85b95d4b42922f50125a25cb784f1b231471895156c7a3616e6b818e25d57415210a1880a7215a5d8570ea478b118a2746c87b04e91e9285b18319c25247abe11e8d8534ab9650ae4792e36d1327614727a638b796e3863194b0a55642793f08f34c2d8078b725c1dd0108f19c494a71132964fc82847a5257c3390126a24a6985b5fc9d85eca72de74a161ab5bc7193922648c10da32b664cb188da6a2ae28689833a162369f8972b226253853aa22164890a13215a46c46d2510110a494b70b74e42dd59042a165393555c0a24044889b13a38cbc98e3a49a93d2a29193f63c44c1125398d2524d49188746c489512622c41c4d729a28292897216564d90852863a46b8b70ee2d8a09352624a43d9011d219c494a727e50d490ad15744c6b8b726a15a829290e916e5446b89b12e1ec7189d0c61d4438ab25250d010b64fd211fc46c16f5851b2142da3a07f46c9f94d24a4f4c793b2a257c51c5da264b4a095920248d030c72864e4748971012ec2b52118a176538cea4a122494670ee2524045308514e19c9194320a6c8929295245b8d4a5a24a8185ba3a4f84d49ca2636cbb88296e50411e4f50116e5cc5da4629c6289c9232a2948bd1394ec624a09b25244156d1052525056505ecbb1325dc638b723c6c937252a68264b72764a49d09d0afa269b8a718a8182b247a262be6486716a27c568990962dc6d97726a5049d8a718a4dc4ea4a226294919564b44a474a3a38caf)
(br 129
(k 9 25 0xab0b14e4408226529328097928217633d0b25a5645fc9fa6225c5b4bf0ab90b26256ac21b22c5451532c2204ac9312148e91910b0ad292654248793620b32444f9564fc5fb224b452433db15149b8205450aa265611612141023244fa1636d412722b6988565131364fca99372625044f8bf36451458a3a9282156113226e588ad17e414309312a2404a7029d53564d886287112229c6c97e1325050114766c5948991915340421d2b23a4945ad3f5cc0f66799a5399e22c4395644c2ca5395e1c42029991e1b64ac5309995e3b83b84ca562b8998a727e6c4a893921613a808ca0cf44c9f16b0b66c469ab62564d86288f09d56cb394120423d531131626bafa17e9189285fab6968ca88f27e5441324db362ca15e999b620254d2d2562ce63c61d3f42c60c594d72b64ac5faae28292821cbf18329c959562b25e8b0862ab24d4b6a7613616256959256a6a6e8882b8af0bb16a9f85153f20a1fca70af31e42ca097b2c651c40b4e1aeab9230409510f2538c51764045786527c15e9b8f624644c5783fa161aeb08c557c4cd530a89622228085398a5f8a28a717e54c2fc3f15eb589b851ca756c5a94129a2c44b8bb13744c4b50105395e1d89b89626e8286b89742c54d2317326e458238c50c542c9f0ad27a2ec929131023148cabe14e598458b1102294315112320eccd97b10e5f8328671a62fc628b32264d91e7486c85248891e3a41fca512e2ac202af98a16213857c8f1b24e8ad9012ca0d8af95a1365397e5dc6c45705fa2615aaf8a4a322b680823a562f225ca72822829899e2cac785f85f9b263cbb88f1114057f04c4cf2925dd5b2fe4dc2b8748b329c95a5a0cf2324792b08e3a4a09312ce5d857d132c25044d8e92fea3811e9b94e534c894112e5247496742d1b)
(br 133
(k 9 26 0x69831c9f16f17a698670b2136628970ad65c448b092529caba6e0d94951311313c31d3d04f94e56cb78ad0ca524ab93d11e2f44d9133a4222b38b74042144b96616e3f82ce6996e9589489e91e63c4dc2264b91e2b42d888a466386715911e538b788e18e1369b92516613c2388b15652c968670c722651c9593b2c66449684709eb78d61324f53f08f314e30d30d33a4809130fe4ac56abe0a50ba5e89d1355344287710214cb28b705116e6c85698e0a62dc2d88312b19d1112948c05d51426cd915a65434a4a24a7487491309b5f51105d41494828a8e0d24482e91140422256aca3369181e8bd22220c6c96529426e8085127a4a4b723c17a14d6f13a1a4242b68692b45289103f8a23b852a02105294b7074a0214c9b27c23c15abca4a5248091125636d2d35c4940feb789291e5fc949c61d214eb09a68d89092d06b091204a2887191174b0842ab20baa4848a26292342969624ec644b08bd2765242cd41265250719628d8d8856a5a9a84ac4a8a755c22cb307919c178830b30ced391313718eb583392b35c5b471828a6e2f29691e18e4d8c884298a13e9292b16aac82cc47ab212e5243c8bd30e44cbb95d5bd6112d46d112a259d37276624cb8b120a4a4909452ea2ce55ca292d166a489ba6a0c7444711113642b5612261669589a8793146b95927a22501111056a225253728a145224b697a17a4f44289112e29c5d88896211e56832a56258929021029a82048517a948338bb1169d8449353228d85e85eade21482925252515133a4cf)
(br 142
(k 6 29 0xbf07f46d3712350c4c8c72564d49495928a544444b72ea484b0867a9a2869c93327e719052be2bc748d313e4f4928d7)
(br 137
(k 9 28 0x8f19a9c92313a4a4528912325e4ac8812424c44948519d262b08929b6534d32022c4ce8cd0f25ec488b51161fc4b95328a1a66389b0ca204e90949d24ac4e93d18a57c92aae2cc14c68c9f98f15949426d4d26a11ea38c733c31c4f8b120c2628c84c8a65784d8834ac31d231b62023b89516654c3fa220af2242bc9d2b434c6c8892021fc578c513a54c3a8bd2ae57c5990527a514558b09450ea1fc678b310257cab8ab2a6929292fc13631d1111149418e88a961b2ce8db11116c528850cf2ec598e92ae1fc56a861112d499122254589a615c4b8710d22944286c95619e26cbb0d33a45988315a1a63d84accf19c458698ee13cab87f46c1251fc3f09bb0630e569252e652c9e92914b54ca392304cb52294b6a725783586716a22c4d89e1392bc4704ca224b82bcad136988a994733652c4e8c1a2208720cad2522e69c8ac9362ac26431d3948c8f04787144423d3908e1fc3a8872525f8569110fe5e47b1110712bc3c85892a2744d8851326289885f91e63cb393f2de3144ba3624a31e51d11147262568adb5623252d671ab2369a8c1a72306b992912554ccf38c31c2944783b962748ab12917648cad05595acd83b0418fe338478ad0bc15d4308f15a928ab8b615627820a80875266534a39252f49f0ad4fc544c503d95a2447490a2624e84b85db1e67826e9c97a204ca89129a4149889d2be13c4f8c507f132679792322029494526ab28928b314a2acd90ad2fc2ca55858a6e2646c9611512f46284794a31eb9833d735742f45693e0ab33cbf09f36ca385d8ab48c18aa88ad4644d4a696126251d25444d7)
(k 8 34 0x1191622744a99714a5244d9370ab5945d89908763c21caf07b3145753b44410e69d1125a4e4b712d50c9493528a4fc0bf31453aca0fe23c4d86796625c4a8348772d45d88c94e222b38b29622565b89d94a2465053927e718405654a4504d90ad51cb296738c3897f27254c9d88128220233d432564dc4c8851472824ac5a9372ca8887196e11e5d95f4b417e809892c250c9589918e63c4b48f27e5246c9392be33c5e881162a2833ce34d450429c9a9b12464e49f8b54446385ea520c65b8851b22ac668952be98a364844853d0bf1b651d250e311e2446392b1062ac5a93f534314d31d24144f8d7)))))))
(br 155
(br 107
(k 9 24 0xad0a297a2745889b15a929292a2296998a596e1a63085e8613a42ae4ba5612d24a22d7712e55ca0852b024287488b1a6888969115b427c558db11110b2144e8d91b62ad330e9133444d30dd9464a4274d31b62882b5331463a4c089727a2ccc72022de31c6789728ea584b97e1b227c628bf2020b65889d18ea286291614a18a2949711123c6588897a52c4fce913a2b44d4cf1615145bd3306caaa42899a7a90822d4708f34c3387f2560fe534889472522fd6b10154c5ad570cf2ac2146c99f19e2fc598ad2ae32c5591160c9f8215430d62acc71b69ca2610b5149f91d17e28c4d96310b4645b9214145ac958b32f64ec5590b0c216c1d86717e36cb195b26631d230a2629464785894a2f42fcad0be12e9f8589a61629a84d8a53645984d94e17e95823d2357c296928ad0a632c1f93b2da0945fd110a2858365230e940426a5fa2258428d2b131314444478994944fca717f42c18ad89962b844d310db1d2918a724a2b49f03c94a2c4a593d27e2b52d06ca4660c568a7262828bb823cad07f29d9b08f4444b8a327e2fe49488b6211e628b308b27c28d2d17e4051905391166c5fca30a357c3151307f2cc4c462b6227e9690112d2024f85697e15a4a834d2317e1364ad1109e8fe2fc6d89914e25d250a34b44ccada7e24644847a16588ca08584a2e23ca4a23cb6892a6224ab090513344ca38a52024ea0627244c4e4c712e3144e5011132644c4d328a07f44d3f131132818a1afe2de9594d13f494968a592d19685882a3a2dcfb)
(br 103
(k 9 33 0x29a51cbe8992be54c9a9452760e3445210bd16250d4d1c6204a388898a57c2c95d44c4c54910a3a4444cd2ee12e31455a762964d4b314e28651a3614328e6c471874871a22a6a2657cab9492a6504bb9214cc1514448c94526a2fc59a2629ca49412ae5dc9d9214ac9e8b99394a42552d14d15e46ca195a2864d56304e531534958e92f2634d295f2a24642155d1653644b888ada4f49a93b242515591192622643889b17a214969292ae16c9c91114e226568b091650ccb11b15a4d50524a13b15a8889a8a188b3344ed4d13b2c51b2a21341e4a31191c47494913550450d671815f43188dad64f49593f0e95642cd3315d25a4784b996292504ae93d29a4288da0a3023022755916246c4b94149450d2900f2b09194cc2d8d30b20942892b12e889051b2404b695d31e4d49e929276898ac8748ac93b19650c34a4a4b8659510f4a088ca0217a32d3d0d94cc4f52d0cb2024b4611012321c8588e94141d28da6a11b2667499a1d232d2b11944d4542c07e58851d430d307e31e4d8594442c57d1562cc254e90e32bc264d905932c32c4fd114d458498a52898a720a4951d04752125ac095128a11e4654b13558c2259311b4fc2de589451fc22d5909d4145689f12b17e518538a34cc14656465a324d55d11127e4b4c38e32422d4ae92924a4ad390d32a257c9a8c50624844e8591022549d8bf15a28c2388913e5749486933406e8889f1111fc598ad2a222c850ac8fe2d88d88d9a64d4448cb16a236af91913e4b8958771b20c24d8cd2b25ac3582b2a61af46cc58992e63a4a992b10a4b8a88b612e6593b0b552c32c9f16611b4e4959464a51303fa6606e9fa862b216a24a5892d514428a715a18a66816aa58cd22cac81b34e29c1884719627cb314524aa184d9460fe564958d34cc9491342cf3)
(br 95
(k 9 30 0x9f8538338973144756f2e24143153b1112c42dd4746c4652d19616c404af27a4a44d5112622cc9089d18a4f51923a18c948598974144450111b2b4bd84444653125c4e88898a2ac2747f15a8984aa5a1314653f097222a888995e22611662a7223644c6286b2729586584b8f61ac3185b0fe4fc46cad2ee27d4311b4943644b96e718a31110b51122c4254c53062751311b46444d350e94fc9e8a3a5a12ea288daba2023144a93914a1ac7493d2922bc9492d1ec4448d8d92924b47491e2025b92534c0b31645a8b11222b49f8ab0fe2744f9c6714094c512b34c0fe89a722725184ba861a6bb838d1318aae81dcae8e346c8e93929c1c646c971d22b49c8a341444c9f94b2ba58c968ad24a4e4518d34f416d293cc3cc3151114e32c44d2933410e4ed110c548c31481159514ae83c8814943655f09b2442465a8f315e324558810e29a8cd0912f424a594d92fe4ac204f32ba58ca286287146ca4840a8221c11e204d91b6b093a29448c9a9122b41315951126a57474892a462b4b108898a3a4a70aca4632c56931296514bf9832c229c798589d2a8836523414162929412fe584ab8f31963a453a7a1a7544aca5a0e211b5953120a4e4af94518332c5692b27a898928c515b204365652a2122798489d24b4528b51124e4568cb27a358544f32365b4c08690f23345e93112a29427c9d081444488cb15a504388628b09813526545997117a5043889115e2b420ab692a320a5a229891b19a5dc439411112369d8cbaba58c4449ca262b436d5f15b4ac48d3d28a2229a8655551ac18c699354b40c6748a329c2448d8c52be23d1940503)
(br 129
(k 0 0 0x0)
(br 91
(k 8 28 0x19a46c5389b1923145295916a21446c0c23f86b13627d3f2227194b1b60c54fc6c8b110a404889292424b92d11609912327c8d9c62b4c70a28cb16a3642194b42c2d47f2723348f13f13f25a1968d92b1b227eb7a8a2149c92122218e46d3329a21d8f14614e2224a49e92d23c8d9a6196af84ac589612967195328e4b49495f1a64651d08f08f17c2d88b14634c6c88523a4a48289f0fe9884b51b19622ca59731b255c6993f58c4ac65afe0fe4741fd2b099a222369585d4fc46d450aa94527a9ca422721784706b2d42d6358ad1364f895a521a692857c852fe52ca2a32266334a588b32c23265a860fe0fea293f1a646c9497f42c28cafa5a1590cd1fc659454cc9697315a26c5151b30e2164b91e7988e81463fa0219c538852b65445889d12e4f431d1d29649471aae42c9697f0b606b4b49f0c532c699f60fb4148891d29a4fc969252523648c8ad196314af)
(k 9 27 0x4948f10b0ee17a80a2614925a444b792323c5a9b65cc42c8c94b19a58c9d95a15d4cc828aca325cc968bd0ee4e492a7e24aad834d0b4f41b6898ad4a41fc294a18772924789f14e494d90d31b2898d933654c4495b0fcbb93d25248cd2888af65b45384e95a1594450b0949a65185dcdb50c4046993e2169293620a27e5288895a20a8d827d4346436c8da660fe2b49fafe0fe2b4b508891b26c214ad2ae13e8c90b44c60c919431ece313b0ad1222d43892311228a4789d10a6d8859364a49088da7e1fc8eabe14a5b4ac931119444669212ae414a691d25a29c929352bc44c3b96f15e1ac4f9232b62ac9e8bd0fe2025a9d222614129a4d4a59233651b1d22d4568448ad2265b4bd8852b65bca1aae0a746cbd0a99b29f88993e13e405291474944fce327617b4e4719572624a4a69132da2b45e93b1d28284b94310a52d0b06050b68498880a4296891889a424947195e23628c53a3a7d88283f8e346c9d8af2261c6569252224cca18a2a16464b3))))))
(br 159
(br 103
(br 129
(k 7 24 0x1652ac4453128251c9a93b2162b2ad8b29254ac6b8889262fd312ca222669492be46444981132262208bb8d72c6524a692b266154479964f46044cd3149431488ab2232b688ca16b08659591194d4b68b113a4ec8594d51424a8995b54c514959e629a828be9254e45152d04f0cb11144cab92b17e5593b1e61e6a99471268e82744789755c9c93b2262ec558aba561a6538bc9b226a4384c5655dc24c478ad12b29c9ca8e42d1b)
(k 9 36 0x6d131dc1584b0d6899670561aca39491fc3485aa8620c4393925a15c388d908f4444acd719a16c5d81c49710e12c9593a0cb1222646ca26444670a388f4449b09b214314669d228a38c44c511d21ae4b8bf25a5642596b1262148c8671964a4bd06b8bb11e50c5f87729620c4da26568498e34141dc4794925a4ec6597312620cbb9574cc52461c51c9a9754c423ca39311642d82c9061ac2de594ac9351964b9d20b2438b498a89850c974ac46c25cbb2564d47704ba566985e8b14141fc4d51b55c2229592d24a2ed770774cc16c5d95a79834c3cc8897619c49a2662cb594b1472aead8ad0d60fe658bf11338c6b92927c24a2ea444972c261c9c84b9d22b4a984a89915a2444e9332326b86babe46cc78bf44c8296b0965dcab95608d9a650c4d8ab26a898cd20a1c45d88995a3a4c713d3160e323d432fe0b527a4b89d162ac874a2227a638bd94b08f18e9093344c6ac478772fe438bf9972be52c899591a6226638cd2de5249d92d56c2822ec770fe5fc9496b0d6156699050559d2c594325a9581566292e50c4d8629d216a26c6c96b5143a4b11452f4334ad07712432c8703b9d22b88c92b05750cbb0cb2223584c93a10e2b2a291e1593a44e9772c6514a485b1364a49e96b2862526593b4cc5344449b31c44c5692b292464e31114b423cd359d0b0748d30d34642d8672b2222958e31591226592d42c9892523a4e46b94e09709510612e33afe1fc4982c90e2b4358770a69961c69c91124ab386998e898e925229caf))
(br 107
(k 8 25 0x24a8c8a9a2257c81174528b1afa4b444844a8a2224f90505f9028e82051159411e27cab94717636462a8a918b8919282604a49512b63ec959612da294479312741225392d10a658a9a72819212de2ac6381c4d91062544384795a1e492855932256488750a51024484788113225c48a7a2fc4444792609714c4e45d85fabe478479d216c3392b26634c55962135065544699622ac5f9431263654519616210219c8187f0e250c4a92b176888cb1262fcc51311322fc569650fe24c6c8ab14a4e831cad09d314a394517e4fa26272948b7)
(k 9 30 0x256ab9471362f4af840aaa5743b8578b125c25c1fc43aa22c89291e898ada862c2bb9e624c918889b611e1e6589a6226545050e32b4494ac935131594699390f32b49194312636ca492d23a9e84c51b12648c7196e1e694828e71a362525ba3212918a799d20931221b4578650f226c972de1c43189f15612e24c489232425289092a56c44d3d0b61ac464579652725bcad95f28e4f44d8ab1fc568bd19a4444399609744c65888a366c8568659b6444a703fa4644c4989d2364441ac23d1b17117a8884a9e61264f8478f31d227c5789b30e298a28ce5dc5398a272444b99250c556ca891358427c2da9891e5248293523a48ca892b2ee29c9e9b211e2748d95a2c221c8c91b12e65a061c629646c4e4d31565643395328655c9d90b44c38d291592865d871a3a1312d45289da262bc558bb0d61c69e8ad46446c4ed1319a57c85a6613544c929212b24b49193d2665cc8e92929a50c8312923256443856a0a3348e9312dc1c68d94e11b38c48c69a262bc23cb711320c38c899362261c53915749416c4189b1264b49491d16e34c6b28224a9888c94e6d8a593d2b258c8e87193944c43889a4a2269d8a70d64cc66ab622674850d2527256cb284ca6a534a08e91b657cbb890a0a33426c6c89f2ee4848296f4c444d470b534c4c467d4729c102a292126a948989c658c22633a762462465ea162c6969593ec13a859730cb8ab44c9d91b2c252492885a8e48c26d191b62dcd31262ec748a7444c7)))
(br 163
(br 91
(k 6 25 0x2b27189928a47523232534144c735cd91264f49aa8a10435ca28d24cc3a4a519a13aac84790e8586323660c94855cfb23aaf88894e216bf8cb15e4ac798bf)
(br 103
(k 9 30 0x4a4d3244650bb23c4e5012b22042c5210ce2fc5a84753914b23ca312554c4984293a252578e304c9a628c7498e0af17e214c799317a719960ce2ecb687f136568bc93b0bd4647493518a54d1b44c3144d95d1d25ecb19572b2544b39732421c6989252924651108c9312a24a42c9a518a4d45795f1b211c9d84d85b52c6ba2638e6589a9731c65ed6f1265253303893315b196a58532fe19ca98a68bd46c1d269a8a22246d6b12126671a265ecaba5617a3157714e0d931c4f9510acafa9091117e59c6593311b464a493b2be54c4597b2c655cb992b50c2b54125a18a2322fc9c89127a5851311b33446ce31134a4bb9512b23023a5210b52265bd4508b276358515131965dc5394928222c6996d2524785789d10a334b28bb1a64449ca62222969432c61c650c50cd34cc62c9088ca665e49e9392a6bd9e62c25148991115a5244d44d4c50cb4ac2f54546c44567282101464d708c90235853a724f432c34d1115a664b194b30e4e53114b15d44c5851b23c4f52d0bca36a983151b47503)
(k 9 32 0x4d82bd130d626c489192b426c859130b28884e42c95a4c8a5ab615e2d87b14625c55ce904d86b44ca191109e6991b16d0a596a2ec4951329a61c4b911125564b69391255cc569c62525785150b5ec13a28c948db44c5a889a462bc7484ea7a24a3650b29224c969a612144c6d91b25a5cc85a861a640488a622366691e1a60b996a25c929c633444cdb0d32bc5191e3a45693527617c770948bd15e4444f8e919a2522f4b52ae898574b296f44c2f87719a27d3317617a858ad1fc08f50d0b57c34c38d1b2c61a623c4f9831b24a45ea864ec358e92b616c8e9312e65bc5794e11b21424689931364335491134d455d0b1132f45152d0d94a417a9293e2368e842c9f4ecfb14516213e29c4b49995a1ec5198e1212668992d29431d771195b431d3127ab78c71465a4a08afa324b412e8996d25a5d97b22256c3a442d2514669856b0e24c25c628d35cc584494c712e2c4518e952c8f1311134cc8892d40427c2b44fa16314589014ec5bc899612624d46388515a5ec9d85da322164f8b694e16251874a0222665899a223282f49f18a57d1d0bd10b57d2b09f15a44c90858a964cc808a348c584a297e10a28c9d93110b27c9196d14a2fc80945274514888e954c14a638749a64945885897618a518ad4e40a29899f19b0bb515331134ec8e8314814443a469aa642c31e54c8f15a444518cb2769186584a0ec67c4fa5a4ac2164759b25a5f491abe26a4ea062725bca29432564b465832c9f42c48d0113a7d80a50625186532cc087f26214a4984d0d22de50c9997a14a638810932c42f4d30a32ec314d9052a725f89d04643d2242f4b113a4c4ad44c96a526b8f3)))
(k 9 27 0xfe51a6616c4188730e52c9c93b2461292044788527c57c4792e0a5162908b315a48ca5aa611e2e2af8b311621c4bafe2be2be5d9011223151908f2be5449c84b9962cc62a8a10617657c7f1962144c8c50b652c2788b13928c9184cd2927c1fcad1334646511124a4e4a586563c246428391331fc3089708e3146c93a11e10248cc50c557c4b95628a2fea198f1b25bcc715f0ee63c2949f12a14a364928b313e16c34a661564884b93a24a2b4b59772da63c25d3b2f62cccf12521488850d4531c4ec6c91618f2f64588f2fecda4a71ca19011262949d8589d212e9e88926a5b4428ad52c0bb59c9a9494cd511450ee9185b93d1615bc2f4e90822242f52916144425ccb092ade5584e98e2865bc0fe9eabe44c27c4a8a0a964292519e56a4214d26a5accf12957c9989d1262dc91a568588595315f31ca094512548c658afa724d42789720216e4ac8589198e25ca5b1e18e8e854485a26bf93b3ec36c29462946444569192fc2b69297d2e6224515230db2fca898b1315842c41fc8f2665848c9d218a464898a30b14d44995120444c9d8bf2462a69c95a1352cea294915a5849e93320262d0b14522622698a9a0912747494529a9582c45145d494cf0d928a8e8998a5a8a4748992332c4c4a98c511e4e491a22818bf9292da484a8931162216a28d90c74cc31d8f15615ab79012224ac22ccf0c748ca98bf23a28d2d)))))))))
(br 107
(br 125
(br 101
(br 99
(k 8 25 0x11a21656a6642cab92944c44c858fe226a585689653c42d0510728c9888f0432661fc9284b262244bb8572be1ec8395e1428e88294e0f68090f02ba4629d1711310b2b425cc526a1ec439231462e84b89e94e28c85a8e2ec48c26e8587506290b5154725a20c9990527c27c4b1472b4214ab14718427c6288509e34c5584b1ac284bb14729c8797a1224045d8ad18a668909292722968089c9b22ac2f84695e24269855a624b4414a7094a1687855a3a0822769c89f2962444c8710ba1a65e8ad11a41466845a2653c44c8f14b4044fd2310e2ad1720e05f48cbb29414e2b43088123a90844a1e41492899a162342ac5095728e28c9291d21e53c8598a20a44c7f0c541cdb)
(br 85
(k 6 24 0x5293544cad8af93f404a09290915442588128a16f4fcb192925c219231064b41026286294636521099a2641c9313541425eaba3a18c404b712345c5390b)
(k 9 34 0x27a9892d4bcc096329e2b49a91d18a8794113e41412f2dca58c516142ca090210211e8589aabe4c49e92d28264cb9a9e18a3296308f15a6d8b0a6625e23c9991d3025045eafa908e71334ec2bc87a7e27a9c947107494818484628990b743d611612f4a39250bb4e45692d15e40c48a2e27a2f42c28094a4149d94724a4c43f8651b24745193508f2ec5689318a8992304996e27c22e20cbb10e36c4a9050c248c9f8cd2665444c91323c2ecc529613f34c62a1e27a2f44f4a918a104a70bb40c2ec5e92e18a0795845d9252a4c0881a820b0a662e9052042f53d10f5442349512348436c5b99a3285b89f1322665493f14e23c2465ba0a4c48190f10b36c898fe10218a6689914213e5e8408a72dc44c8f13d43c8b08711643c4188f1525c49889f2822343d87712a1e41884112e284389750ba2649c84b97a24ca511725e55c5d93f20658ca68870fe25c4f8c50c544c908a111280821ca50fe1ec2a49f0ca6c8915141ac988a143c33ac26144789f25a2442f48914722ca893929653c5689727e14cab887a6622e315032c621e5187f10b48c45d2120a1028984389794e27cd905713e246629331b62a4568b72bd3710f10b2b44b8a30ad16e21cbb10f29e36c4f92d4744bc408db22625d451450924742f88727e28c4b93227a36c8311d2242a8752c21049f8e724642c41838a021443c83b0d2644404b0b024949e952504264490ea1ec4395114b2dc468bb242628878bb15c15a29d8124228c828bb262514d913115a314919a9302578173514a596e4f4989521525791e26218a459011122ec3385492e29c56827c890aa20c3091d48427d331214fc44c9887943c9197a06b2bc4485b91e24c2bca70e219c5493f21616e8785489314e20c2b97a13e16e458f21162dd4310128c4f4970b7a5e4fcbb09f97653c4c90227e2bc224a326643c6c90b12625cad29529)))
(br 91
(br 135
(k 9 22 0x669352564c44e90107711d24ca28a50d21242b89990a266215311312ae4786222e4749a9014f450c2969aa564c5810988625785484c893595290a28625e85dc3125251495a5a0ce25aa98ca049aae5c52124e28696840a3a4a419354c932fa19ab088328a49c54d831274a42784c916a682788099a584a888b18c24c4e8a198a2c4b094b0c64d8ab8a6ac66d88e90b2a64a45352d17a99890862a4e4b50753c14b4ccc199f594c997b1a658ca1896a2e4bd37204858532c618c998d3045a16a18b114d0c62d8a31212744ccdb08557c26240a2e25636c3d9530654b52f11d41c4dc4c97a0852044f08125e1843486d2c21e44e8d34a422c9495e23854823ca94044094d0932b45285705b08323cb10a192653ca595b29a2c451ae624e948534b12bc2648097a0932a64a44b4492c4b08a50c22a45ea6608f24c949910ee1ac2b47b1b628c24c589210c242c810b126e57a5e3028385e8948932024c89516228c9b8af3145d)
(k 9 29 0x2660d354d3724e4bc438650a54a46289493a1424a535145146558b989b09b4c4a89855342956117a09ea8629c589732a64e4af98723cc78508fe2564994b2de0fe4f85f0a917628423cb126e274af14517a27a9698f2de92853c5794b24d2f097a5a27a21c4185f13e23c3d93728449890a025cc6309d13d5149b8909454044b4a6a524945144b4494e4d345c55c645951162144195328624c5dc97a5a28449d6506958c34c90b0211c49d231271a64f827a908d22665e9292a2a781565d9420ba2aea796f24654869b02102b285e85491e458458a907c1e45493e25e34c9d0bb286494a59271264b44787e13e55c4f52f17c2842ed571fd4505ea662a44288311e27c458d329412617c2ec7f0f2ab98122e52c9b8d30bb4b4cd42c55c4e82ec7f50c388e719a27c2ec85053ac24dc9489b13e23c388c610a2ec4e87722c4bc55c8f24ca58408bd34c2de5d9292c42ae9b93d272504a594d2565bc8b91d1a64a4b08ab2bc12f24d451ce284919571011265793225e25e8096528e4f4485232524aca3414479652665cc4385117a4b42586308f2ac5e4b08ca544739760bb2056318f2665fc318871061f94b12f1063142ed331ac22e52c5492323c930859a6a98698ab1ce594c08cd18a58ca889917c4f423d6528e5447388b296af84993e26628491953132314af0d3050902b293324e39c578fe0d311ea98bb2c44b49c92128c2465d8909a645c9284713e22c5189599a294484af27a49c34c66b1e2464cd6527507))
(br 99
(k 9 26 0x10e234db15612927c578d949ca784492145c49d231054fc45ca3a5a17a4fcbb08129cad0a714220a15a89889a8a1a49888f2426c8899462266285599a15a5da7226a28c988871762f46da3a0f22843a93d15e2b426c57922274264a717622e44cab09fb029a89a913654244244d9204908628259562a855a6215a29cdb09947451a4a09686ca424ec6313e42c999571b6568ab0992bc2650501fcbb1569c9132164b4a79050be23c578a7214414d308928c29d1d13a528ab20a9191729a4cca385d10529c3c9292421549887510e3344e8558af0fe484ab88713e5292d12242c5d8bd4044b4a18872922bc4c91d0af4a43a8d90632f450d172023150f09f0f615660450881314b78570ba2949684fcab2ec27ca597a0908465b47f146194278a797a504630c523a6d891819d5f4f49a88b22e54ca19332de2466694b13334c52cc509f2ac6da162c20c20c69094a2fa5789d07f15e19ca289d1329189192220a508568f22765183498a07f11628c630964949693310625ca784f11e5d8415272342948136507)
(br 102
(k 8 27 0xf645c5594d23c4ca72404939330fe25cab88091e20c3b8e7047a728989c94f2422424789b25a558a3a2e40cb10518ab2c44cc589324984c89196253c449212744bc4e91712f2ac7390323a1a43c97614643c699372761ec4e933132408478991564282a44d49920a4852f20651c3c91d102b088992f20a264958831a6474a98bb0f61a496917206146878852c2a189e94d13229a4844850509ba868b8a9a1e5889eaea28651d61027a9a48533028cb122647a7213a57857c7f25a49c579392c223cbb09b0b1414ab13915e4c45389aa1e5049692117626e8ba5e5682b49d14e2ac4bcbb2a65950b0a30e72c4408bb0a32acc50e711e1ce57873a0a15c438939762429798127656cb29030b118a878a992f2769989a8c0aa64ec558a948ca389e8b145c49d491351b651ca992318a9c8938579562ed1d0428fe4bd0b0c590f20634c4188914a58a5a838838e72724b4204a529a2ad45)
(br 98
(k 8 24 0xa190327e52c21c9f12a2c5172ae36c4b8ab0548ab26440a2624c27d350a107f26523055a8aa78af09f2262843d9511132ac3684ca661a6538b11762bc91a5e1452a4428d929a2c45587f2ae2744b94140427c4944093525248d2f1271a425d4316215427d811768582aa4207b1374ec4bcab44c26e97a4657c6d92b2c240c9289d28c11d25c474d314213c1684114636c588890aa1a457a5e8784b821ca924645c9311a2664f9530c089d4943293613e24846a72544474a99232ac12e4989d1761246d9511c42ec3f9532664d42ea421ec4749097a03d95525c3c9232724cc81aa658824cab24a13c2085d0ab4d4af0b08711565d94b21e2c4570d917a136589a61564749990f28d07)
(k 9 26 0x21624aa98a52de19c07f4a4b118c40d390775845191d028d1322e5886515a4844e85693922622651a6240c1292c4a98aa2748bafa0aa8586923a5849311709d12652a0e22e48c568932a6428afa8a1334bc5f427a1612d4bcb1a2e48c24c56a7217c2084b08591e92857d134d424e2b49a89d4bd0515f21652889a0247455caf98f2c65ecbb86325a4ac9092308f414a3047a4a5789990b24a49c41851abe53c23c5252f28a4b4aba4626620caf27e11a8ba0e5584945595a0a548492a0e28a9c8531451742ad270ab24a8e901127262474a2a0a23a4c4a316328648ca39352a2274999452024848ea5273811e4e84094a1524694712a224a8a0e44ca98529b253419d251390aa588588e210a4585d14e2be2aca790b25a4e48186511e41c4e9612b42b4b1a521392ac9689d2525190e03c95a2ec3d8ca244579a114a1ec5792d0a548487a5e29c45897a2e12c51cbb16d2622454d14326c8f1370e44184a49886112e2a52f05550c9087b12247423c9924c2621dc4a4a50f6478410a64ac32885a8e15e9b8ad1c406724c4850b20621c7391e20c8eaae1534bd2317d08f25c5d8478d3262a385da46a28a384594a11e1e42b4bb11a0e491a5e2482a62ec5846726e978c0a9a24424d0123c43c9923a42844c2bd232664dc95893a5a4a454d2106715e8ba5e1123d89f23a12c459561b226258858a464bc3a8bb15e2c24c4508310f20ba9e8989626442bd230ea2468191e0d9504588611242b4ab12f29c9091d4942345484bc9087e4943d88b2ac4f855aa61765790f0711261b2528499421441c4911274cca490f24a2821d44489325aa3890a464785b49091e4cc6990321e494ca8912c45151d41cbd))))))
(br 83
(br 129
(k 9 35 0x588102b295d19a9895126a6448c8669622bc3357d0ba21c9689f4445e85d84997a7489e93219a2ec8b8991364148793b2164d4be88724e4b45789897a56850c2eccd444c08a326ac58cf204999692fa2348284509258caa85717a3a48090f27a5248586526a2644399619e95874a3e2622ec6289915e4e85e8a125a4445893b23e4d4408a189d2224045792d23e5d92b0ce32ca509d22e928410928e9222205532442942646d90f5851d1312229c89a9660c549426ca39324ec8b89510e4b45289a9d2262294bd1a608104ca1667a4a5888b9ce196b9893a0a2d2495390cf0c54652b0408db32d1d0679968786599a24a32cb31251664ea8a0b14445f4ad2ae5543148f08f21c3349920a1623dcbd28a4f42f68ba7213628c9d8db2bc1ee4f4c54d42f4b3088a2e4ec9a9531229285e94a13622c8116509a8ca8583b0920f2204570b093336d470990f618d170a927c205050632161748897a17a2226d90e266599961b628e5e9010a397a888910cb2649d93519a2b4408a31662c4e90db16628c9d09916256c748a515e23c4592b05742c5988734d37)
(br 133
(br 102
(k 8 25 0x4652f13a4a426a7b8bb544b08498c215743cb708b4042dd6510f47c47ca888925634ca393327631c4896149c31c4052d5141011e50f23e6389112e34ca50a22c624c6993e25a4dc878bb2c24a4698ca2546288096e2b44649b98513e53c958d318a2b48b91f12e0b4969322769a9510a8a5e4049489f2c2558949011244a45d444a025499614a05732cb7101544488ab3a413e9990f2b651cb085588b12ea88639262c2a1848a0218eae843ccb194174b10b153c1951f09926a53c5d87f124594e94442b41fcc718a1ac4185728a2ac3087512a274428b71d244521)
(k 9 27 0x12e0f731c411562cc4589d10a09910287aa22a4104409760826985e4c721e9382ec59a222daa19290a915665aae21e4d4598f73a458d250c71b62ad2104109d49c831264cc2cc32d370ae22c4986d899156638558b134c15c36ccb2a436cf713a488889212dc26c18e90856a222224086d91e318930c72144e84088920c31c9e9a6222274248c72cc4442e8c215a29e889221a62ac4e87f12e2b40a119d2f12615c948970c657c478bd0be47c3f89b222639320f61a64084190a47c599291111024588f93a5b8b1079122232252c096932247c9694731c58c699022ba102b09914cc2044287a2f25082150f1568089b90f4440f53508790a9083d8871332044d97625ccb2942945e89792126e4646791e21e5b8d30c70a634c2f4b749c24c4c88126a21e5ba862c249d650994b43dc284d36040949992b15f50ca48512ca464808509522249697617a202548922ae20a4bc938831361fca492d43c7b8d318a24e638bb17418454aea1471022452521e594909192022ac4992e143284684934ec638d326625c8933a2ac328350624946288d0b094a4086d0fe2c24d4949521524a8549215c41e49995d0b21242349795280824aa20872f4468a51765085492207b5842c8810562ac4f88f0d634c50834c791664b82087a25431c8d09212e368892a221c404a18fe10e4893216631c9793312f34d7532c2a25e8cb1432ec4b89911e144498b103f96e2f45d9522440ae529661224949095626e4a8284bb06d2dc9d3a545))
(br 123
(k 8 35 0x1562866d8a187911c930ab25c3a88b12f1ec32c1d04898ea98568561b614cbb0a5176318949361fc1ecaf1061225982ac6323c2eca313a31457c5d9352a41634bc9aa662ccab98110654ca189d1460db32c19d2f0c663865ada5144bcc51451ec991334941ecbd46412f50c4bd332564d4b28a136d272b611f50c97a760db15254c32c9310628d190b356caf87b1534ed1d0979572a68c93f23e5ccad88f10657c9d90e26613a20cab3a461c9a9274e411932c988854cc4f49696b26251446a5e55c4dc7b2722661ec5e9371164a51f09c98a23d5320a18a32d3b0cb3a41ec6d9761b6439274042765288b17a2744786389d84e498ad133464c789da5617a548b110628c3f8c513654d0f09492f4649289b17a2ac465212c64748293b1d256c9f)
(br 85
(k 6 26 0x1224fc9384f53c67364909450da2242f8809223345883393d31c19d2906b0be4bcaf8630ce999a616e4582dc4093313cbb03389111607cd305f32c6392624e6787b11e8b8531062cc4b8db)
(br 135
(k 9 27 0x2564a44c8830ea60cc786b27621c978c714516622e56c9786b0cd0d94bd2b1272c6605531435144ac4796553c21c95a5a126204e912b2840c5112dc444598854ec06b24c3f8852224dc4e99a578444a531cd3025a5e0b42095f11145c298a329e16c9888b3144dc9497a222738bd92b33c29e5b93b28a4bc51aae2b43d8cd4a47398f20a16e8b92f11606c3188d2dca88970da484508910a62254507f12c18c751332f43647b1372662b8999020812ba458cd12239c428972525284d56b24245cc78b31162445292f15e18c4087518a698a313312e22e3398f12222c9312f1260c67398f58c514908999022449789b94611628c298ae0ce9485b15e25ccf0c3a7a4d4948970b7334888b59464841a649a5e2524bce74ac0d418d6d25256c359bb20a05eada4049991950c2d88515e28c2986b4bc2784bc4c97910aa18a315c24d3509625c6298f11a6380c64c89086c8c62343683b0661ad1700f1ecc707b2bc1ecbd1521a6628530c389931cb30631a624c6504297b24cc18639a62bc5989622e12652a6625251851822c8124c4f5350ad4844dd1133c314e74eccb1330810b715c638970fe215432522867498f2c614c4187b2a618e3a45b926256518871ce2749b)
(k 9 33 0x2345b31c3f8851025bc4b55331e58c63d2b10e1ac3d863a761024185d9161962420f26389090e16eb186390a5285b9522444a82499a19a3284398a2bc4acb10ce10e31c990af2562dd8f34c2dc658c734a19c4bd8f02dcd31e4458e92f658cad9532de20c8887b15a215210c516c958cf12b2bc930850ae21c628c719e4a49d89b15e19c2ed2f13220c3d92515a4e818cbb13a73a2e28c6d8bb13a4ec9785b19a2c45e9ce4a46789f0f62641b623a3faa621c3d96e1769286712e176458e91261ce658af2ae2569c85725a2666392747c0cb50c418991311966042052b1620b663d6509949c265251314b44c47f1222565093b1632426385b86b2741fc408932be339a639d170f63a46da8a0c745c334bb11633c4387b12628c6d91e2725989989f9331d24f49593b2c62c4b69b22044d9652ba4442b8cd1963a44f84a49f50c4a52d27613927cc716b2869f8958cb13627d3334c1a6a1865a725bc42a420d332c3195e8b8318f6222298b320a28c6d95712e49d37))))))
(br 69
(br 139
(br 129
(k 8 30 0x10141c5fab61b4338572261e52513647c858851221524685f99a254438930f62ec11e838bb2021ece7040a0e47c9893a152a39111d22c25688f90b0cb3148889d10e1ec878674dc1024f89b27618c4384b11242c8f83299e54c3484f0f6274498d319a4b4a0891142444991611450e228a988910c55f48791e26ca0898a0221c40492a6e2d67489ba2224a4f42a4bf3643a4b5a1611e364ad09947c0964797624cbd0808bb23c8789ba22578b18870b62444f97d27219c838d9216274a28d312632ca5)
(k 9 33 0x95843d294f49292b29a4a42197151447d0110e28e2dd210438a94a443d812dad98949455bc48a9614b5153b1420ae50ca50cf4dc27c1e4c528a2444d89906633427d6f0f621c2f90f31c568a290118e4e49489f19a318ab0959269682493b1322b49291128e0ecb785726e1ec8388f2bc4e8a5aa618e13ea19192b65144784f0fe33c5f8a916e4b4a9b26126b189e8812864a44e9050bf2c6a295d10623e6589db0623c23cc70cb484bb0bb28623c5ba4e0cfb024ed450a127a3023a45ba4249cce96527647c831452a6968cd28e5bcc98838c62b450cb186b28a4dc6294b0662f45598e10120ca1a1e095a1e1dcb715a4849685720e2845285154327cc987f17617c559268582ad250af41c4e937252264388939d211a5684798e11e3394309f17427d470a11ce27683939514314488951b24e4508b59521322a4af102286569962222222046394723cbb0409765147489d0b62647393918e4dc7f0a52de554808668a54848889d2ba58ca98bb47c2045d97e05489132c314af52c4a8771420ca3f863ac62fc408ad0ad27411cbb0992ac9344c13e54824c9293e1ec1261ecc726e4a41389b51c32d6b0ce13e5490f1134440c26586b10a20c5094a5e8e90c741c2a4810be13e6682b89f2ac2949d14f09f31441a1612b24cb786b2a642c3f8878ee25443c9d14b4dc0bcab2dc12b2dc949b24848792725a1fc6689524a4ec6388912231451d111363a4bf09496e32c2a4651562149389d2ecd3))
(br 181
(br 129
(k 8 31 0xa910f232534858e91266044f53122215c5a52b11921e4793924ab08549ce1524c8a11272f414b2a4c54741fc6c9312224947386d2d24748f97628e2ec6911119a28c8789515a42c5508224411e5f94709634c3d90b0bf1d25d8bd12539c9c9110bf08f25cad0bf28c36c4754c1023f90f32c2f45d94a19e5985493e628bf2621449d92510212c488630c53dc17a17e54a0e534534f728e43cc193110f32c9599e20e9e88e9b206e12c930a942c4a89294209a93e5f93a41424a859d21272a47499a107314508cb2a22247b90b1d21044e8cd0aa6d84f84b1263d850823c3890b3065499e4747390519a25433c9311a1ec12c9d1965d88985e8ca2fd390cb29419c65966a28af)
(br 123
(k 8 24 0x6789d10215ce94ac5f87f2ba60c8091f08f20ea189599623e9d8a1a720ab1b64ed0715a93851ab614692824ccb13656c465432a68788c93e19a4ec4995f1362f46789f17e4954b08c9564dc508c714a56c5787b2be52c2b90123a47cb30ad18e2a414cbb05d2cc2f4a512927c49863a1e85831c5694523228c930932fc5442a53515e364428a30552b4479192024e44995613e4dc4b8bf51c1462b49f1742b431caf2945142fcab1322b49295f11e5e89289ba324a44ba1615e24a858bf10a28c8f9661262bc6387f32d13)
(br 135
(k 8 31 0x514a494b13a418d90a95cc4889514a24ca192b23a4c42dd051464445089715e31c224639311465685e8cf1024a46c8951462dc6309312d3a44489b142444639a639c33d3b0bd15a34d131292324c4ad9492da284548bd27650c9b92b1a644cc50cf16e4b4958d315e838a18a590634c8891327636c508a305708352caf0db23c0ca2b9261264b89495a1424ec23d6115a24c850ad20a2947489714244c44cdb14618a9d89120418c6d8ad31c24ce732c152838969311025b93718e23c3d89b1b22bc8895b17a50c9585e9a628cbf)
(br 131
(k 7 20 0x15636d4b22692ac64ec499730a134ca18b994b28234d350ab4b42ba698bb2e650cab91e26a2ed015145bd11125202226a598e25a2fca5aa21614ec2fd2b0c527ca98d34742fcb1a3e2565785f8a515a31a5b8630db23e5d8bd25a1b69d86d9535140c640a5610b27d1315e10627c808bb1b65589e91e18e15c8989f64c4ac89ae60b723c468c5132122558c734d2705449f1764054514533c6991115e47ccb)
(k 9 35 0x147157127405391271522944e8d92aa69a2617a85817a8998a364678af202a68939113a411327a57c9492542d271ce2fc578ab1b25682ad1313e554988bf29240442ce915e418b70989352523a49c9552d21fc6c94715f42d1319e2dc4dab628e4a49302ac9ba263a45ba728e83352715a42c678b74143a51910b2f4b08852e634c50a4e19c3b95317e0bc2389d1b258c498e715625c638af2cc0fe8597609a9d226a8090527a31c635292625cc8e91927293a9e0a622244c859662042ccbb16e18c498d325295827c5d8e710b4045b8b30bf34d2711136c55c95a5252434d310b747444d1954413742c948ba9295044a90120a3a442c8316e4accd8bf2325cc9ca4e39c57893063831c9f2b492a26294628830ad2fc5d8a9aa215731d7311319c44ce91532dc499b68f84a54705e8c5494b09510b341467929336404578bf49cbb859a9e4c451d1d1475cc17e9c95626c24a6293d202364af90b34c20cdb0b339c8ca9624e34c24cbf04c88317a414aa9632165451347c4b97729e57c678b71764aca5a860b98af31c574ab2c62cc6986ca4a252b090120a4acaf94f17633c93a724dd3b04791319e3a459a4a2943f89e94149c6685e98e142828b8941292a98858bd2825cc6c8892ca5454d17129ea18929562925d82850b36c42d351262fc8088594f2865244090124e9484fa6219e24c4b8bf2322ac5d9434ac3153b0b739c18a364b892b262156928cd166898bf4e418a698bb47545018c9f1474a42884514215e4c8ab956295132be2dc6d8b319e5184dc9385d8c747c1ec5d8db28ab18a514b142678950ad2be4dc4899a64c50c6312619e31ca196624a69a1624e80867a5626e888af17e4ec5593923a28c74a5a2621744ca964649e8950ee58447847a0225c4e4c72a24d4888cd12223e31ca1146202528ad16626e294af0ea15a39caf8fe15e4a4db1028988f9b24ac5d8b719e4b4cb)))))
(br 167
(br 129
(k 8 30 0x584bb11e4b49890f1366d93d296414438d319a2444a8be97a2fc2f5111114e436c4489313e36427cbd2b4102a99d223a1044886922228454cbd2642eca50c50921b43f91f1b21b65f90f1222949d0a52c22f44c8bf222338af0a52cc27c2ec8f2624b4938a197a21c4a85e8e23dc2eca10bd2948285e9d227436cbf0bf4ac24d0f0e933442cb3514256a28810bd14a8e85724a4448798f23e60ccb032a1651c2b9011b6216888bf0bd3149c86c99618a4e90510b22256c3f92d43c31436cbf20537)
(k 9 28 0x34d0f10115343c7b8ad28e2f44f8cf14c318c9a761a64989daae1a6b185fab61ee55d2b0d319c33d4310f14331655c9c96e4f474895a6e1d4928ab24e3dc464948a115e364ad9512422dc8f99e21e9d85722231cb311120a3a4b995719a2fc73863272494a38d328649c2189f19e4787482f50f4ec0f98f20257c3f852d292764e4929ce51c2cccf13e2e62dcdb0e72aeb189491e252578b0a221b62cc4d88315a58caf98f11e1fc5794713e21cc707f21e9b85b9a66584ad270c99ee5fd1915f50c478d31965d85b89caa62848891d12e33443cc51ce27ca595719e47c7b86695a15a638af06316e2748f8cf0ae5d852ab628e928a59962e62eca9a761b631c14a6daa69389d9568381e48296e17d2f45b9d251c4a90719a4f4808db29220e55d3507f24c2ec9a8c520e50836c9712a24c5285d9562b4a584093e2525e85e98a2de52c8f0a2a96624aa90535e66c5597520e4949a94d12920c8896128e4acb710711e698a18532c641d534842cc8f87f22254c54cab09e14b2dc8897a0bd20c8f0830832dcc510127c444a9ac61662dc92afe166568a9a0e24a524d31532c62c6838bf97631a4e0d23296e1dc909630ae2744788312a154b688094a2044889b06525c888888c60b32dc2b88f50c508888a52b4404db02f5452dc3485b9365b45498a0e92dcd343c214244e91b60ab2ec8f19a1d22787497a51c23c27a0e0e92f49392b30655c668b3106528528fe2a650cad0a543c43c933dd0b))
(br 146
(k 9 28 0x838ab1b62a49589d2521b614651d133dc1043499e13b3067b8bd19eca8679222cc4d8265471226986596e20e44d1907f17e3dc44ccb106226a98b316e20e2825b9a61b6948cf51436c4f8f750c54c4ec5085f9b232c51cbd0fe8986da724ac2acaf16631c4844e9a61b65b87b88f33d5f0ab1131b69d88d2562bca48d91962765e89596e33cbb05150751d2d11328e36d111530f744c6d87ba8e2dc244cf49c27436c5bd133145d8cf25228c659ce24e9b82aa6d8bd2be24473a263dc36d0715233c5b88990754c5992925a4dd1f047922654948db286444aa8f70831664457712744c2767bae2584b4849c915746544452d0912044e92958c274a39610a21d42087910231c568b717a315210ad0c72ac548638ab17c3f91f13a1b65d8a199e4a44848326e2c6968909662c65b8a19830f72cc911a6c084c854825a8e5e8ab0ab17a5082e9a61426382f976102678e916625213e50c9089d13621c679b23a49e8472dca48908a14b44b4db0468ba264638ab1b611c775150b0afa8a282938bd15a28427d1312b41c7397104c9021ec7488517a2cc568a315e9d8408aa1a42049126a47c1eec0862a162f45788f1ce9b841c8109f36c204c513228c598ad27436cb08d9444654a28911320ba678bd2c2445530810812fc5e91f4750310310318e4f8ab11344428e6d881a965056111133c3dd371472f449ce713520631c5d8bd1a6cb8819362dd31)
(br 160
(k 9 28 0x9d26e15239c1b24fa3e2944444e8d919e5d92b1322cc5e97d15e2222ba062dc3dc40caba3e6588fa720bd3dd2125a222206a18db1765dc5b91e12b3dc81a8a1964ecc70a315a444ab0bf34c2041d28f8cf1ee3644a8bd4844884ea8e4b4888a191923c4855b0d34e454d0319625a9d840a565844e4ab09d17a264ae88d1222a4418db2c240caa93b5145cc40cbb2fa0aea194b2de4ac5b95315634d2741c3dc9d92b28a49c5592d242534698b74a57b0ba222808cf25258c4f951346524a598128e514cb9552b616e8c92d1114ac594444294b71744e89f30224c81a3e16d4b48c88f50c50c335114ec0812b51f27a5149585d48416d28ea187f1765692b12240c5594d26e5842ed2709e514471ee0c516331c69a4249c49ca91434ec1fc9326a4645bd1f1ee1523dc568ab14a24e3dca28ab11c2f8cf54c47c27d2725648a0e1011025289515a2648194b09e4dc4d89f0bb33c2949d95205749cbd0cf16c2948f0f72ac2acd308f9531a6939652dc17a90ad22060fe959212024a5453a50b)
(br 149
(k 0 0 0x0)
(br 174
(k 9 28 0x40c9494311926e4dc80a52749432be2148196d18e4b456a162062c285ac611940d31024c624cf26eab894ac23a482a1e40c4f9962eeba8bb93117a42c498e92ca224c489f30a4b54b14b404a4a52414a1a9a2625d88c874a1e6983a5312524f44a4db0659ee17a9895a2fc1966da1e17e3dca344c21e404cb39c1191267b90332c678bf2ea226a192d16e42d4710313e32ca3a2212d08118e3144e87496694896a868785197e17e8288990e18aa68bb0db11331c5e90119a314828bb3dc32c5999e40c5587b8bf18e4f91128e15a73843d2922244c9ba160e2a2a760bf0bf44c528c51762dc698a29961b663896a1621ebb8a1222544ada6a53436d630ae2ac5dc8f27683820a859292924c442c633a49d85f93e43c5e94328e4042ec489011a62cc87a3208f42c5da221d22228598e3142ec7b90333c15a27d132ac4c41a6ad8362cca196e20644ca989113542c5953d2865248c92d20218e8888897a19e42c8f1432dc2be2ed0b34c44c808afa6a2dc679732a24eca492d08f34cab41c53444d1139d2711310736c9484fa020ca81883a0a10736c7f22214a4446984b2da41c9391e0714a48091151c4ed2d1272dcbb841d1157c36ccf1310db49c8292939d390499ee40c40c2065d9d26d8e709d264878cf17a314598628db28c36c9e9312dc15c74a5a15743c748cd1765dca395b1ee6585690b0ae1ec738cf0652f442cb71431432dcdb07116e628598b70c540d731574f415a6d9132fd371471a94a45ba7202396e20a5faa642d070db0ad4d4829013424643dd5731e5d43f9270ae12c2ece90ad4e44ec4ca0e20c42cb313924c6286d92d21e3dcbf09313e20e8597a24e4e54731c2261969d90b2a6638b74451f)
(k 8 26 0x16d20254c4290513a3648891d146284488a52763344a51f0cb3dc58c4795e15e28cc70cb39c3dc638db44c196205452c24749e88f2a2274a9852d2936c3093718e28c36cf722234c5098a1ce2b46388f2262bd270f719a39c4e8891b224c678a30e74dc7492915a2dc969560d9122658a115a15c7384b14a2dc888af13b4b42769ba3e2ac4a4f724e5982dca513d0dc408cd0cd2b4232568d31265148787f31c3a41fca544443c43d1f55431849cb723c2329a90131415662a2616e94a1618a204739492aa42ca693b24e5c4479372a24b4518a123e24427c6595a3a4888a511f2bd03))))))))
(br 76
(br 99
(br 133
(k 8 25 0x2447f1b21844289492e196258898a54cc294f703f9ee12ca993322e5bc4385d26c25e5292625e21d111012525049289f49cbd0870d9294499272662323b83f1191a44f49111a14a3d9661962945f0b31224949d00aa5e4442782cc8512e15c448ee18c8089e45c1290713a528c509d27c2950512f24419c429422224d81f92655849cb347c6d82948997130245c9493725a244919112accd09b85c4b32c24a52f29a4d55d30e25e8897922e5ac32c9b112334628db1028783f9270cd26c598939b2129334f71335c413a3d9411562048f8a111e0bc4da96296c084ea1e1b22ad110894b4ad)
(k 9 34 0x1a6528699430ca20c34ca10578ba4d88f12e234405272f443c870ea202294949660cb0cb0f615cca96b22e2252f11e25c46a1e196579251366c8578319b24f874850a0a5583888912611d1f12328c43ccd0998d343c4b94319a49c5191f10e4e84d8fe11732cad0d90829b2a591f119057a0a69a461965088309328251869a6615e9d8415012ac1465793a08148ce90cb1e46682ad232b4a1a0e056a1e9a88d1064e49691113613a9494510748ca192528e1fc47c94a4e6d82f43c98145c3f89713a36c1b64994326634c2e84f11e838a30a3334c50998c60632ac2acaf0f28c91f0be19c4f88f10e20c0b794aa09492e22664e8a128a97852ac22b47494d2721229291d2cc2ac4191f23aad88391a196878809190a103d4d4419562442595f0e25182bd0f0cb41d3b057a464fc4f92521e364568cb26c1dc4bcaf2a64b4388b0a1e4ec32d6b2ae5344e88d10647c4bd0708d2b4929b61661792cd0f2ee53c4688f20e51c2b93327627c6da8614a2145697a20a2b47f092a4636c338a30be21c3f87911e50c8f90f314f701d9662326d8659b2284468830cb28c10118ccb11225c4188f10e6984d413d3318c9b9571222bca583b9a627e4683b8be25e4b84296645c4183193e1069495618c599652b64eca59370be48c4889d3029a88310e494bd891a3234c4f87127a2668794725223d4513f23e43ca58a9a3219c2f8911062ccbd88f10e1c4a39ee0d932c499391ee3f81949f12e24c4498a1191222846289314a6588d2b62bcbd08f9661262cc3a8651023644b93b25e17c8b8db146658c550c14c3f81d8c636c5595a09a8ee594918631b6464889252a6534488c52ac9489990645c1784312e1fc568bd16651c8f88f49d13))
(br 85
(br 123
(k 8 23 0x8998a4bca089aa162664748999625c19a578da18a518338830a2a28998d22266c85788f24432ca10488af13a8c9272528089c862a0e404508e924a204a286d12219c96a462ae1b45790114218c928971466d891866a0e5884e5631468286689112e12c3386924610a579260da25cad09792e5983689f0961dc9989516623c4188515218a4085988f15a20c42922133464628cb21615893919404348628a936c2cc6d9360339668c926226314598a947422658c9290726628c41a6a2a4289291274048e89b92723a4949482b12e2cc4d88309c47941234cf07b08112220c31847a265149490704f11e4bc970af28c28d050812a24d51d32c5092315a49c4d85496619ca5)
(k 9 30 0x11a9a95e4448c99e16e9185492610c5189112e4a44788308990a3644b9451021945192b09706915e5488519a36c770da25450a7e2bc8e848a6655ca59292b65249294f256214494db23441851a464b45b99623a32c8b8812322148906695e4e82341b4cd1468992515226a6c92d11d28425c54a0224c25905246588578cd28a33c9b0cd16e56812e8ea2220c4488f10217c255450a32843b85188132c474930a33344d8690962dc514db06548cc509311e1b44695124e56c32d932a65ec418cf12d23a464a30c548c3344f8c54cc5686313608f4444644d99e16f18ccb1520ee4e882a4624caf0af13a33c658db2dd0706d92e18a4986588928c2bccf11345c5149390522e26c811190da4744289b11e53c8389127e24c4b8af19c404a515a24e2bcb739c4bc1dc9724a1b448862a222844286919a19a569810c624a658a52462dc96a1622223a5b9131b648c4f8cb2cc3645086d15e29a1b21ec8894d0da8b88106b2dc1dd2b12e25eb199622e9189f87e12248c93a0e266a789783f24c4e8cd08910a2026c94f2962546684513a13a3b83ba6648c4e4a331425c628cd16e478b588ca023342145198a20e91899aee2029682b89e4a49daf215e0d68392f1b22844a89113f0fcb10a31221b4998d91133344e95b27c18a22625ca288d1126c92d32c488e924a2668885199a28a9a86d0c52744450111149c23d231622dcada6e10a4e49396610a2444b8b111209f44c3b8894d44d4cd11331448c1bb022469484b91e0ee26e6c8a10ce4084488524c23cb704bca932c6c8931122746689514225ca542cd3))
(br 71
(k 9 24 0x9495e2066985106d4046c82f4af0963dd6d0e71e414458a16204338f710e4a4879250fe548919a64bc889133141a65793a19a34c3dcc52262749f04d97a488a10432066789719e274549011d24b49ca0627c898912465b4348cd25217a69881222418668810da2bc498912265681650b11224c4e8610e22a44d94a09d34c17a07941cd934c8786d13a358859260d23188590621e1d84e94a50c2752307f2bc258cd22e39cb710f1ce1624b825cb140c3d86bc5b87b1d23c86526c26c678ce1627b891ada15233c5b95a22219c930669ee4f825c3a99a488a112d2823a4809392220f69190324a244af041952284a536c2a42666d9ee0fe6785492e14a85893133364334529122523285793622648c3f925266224c083d12a294a128a1e428a0ca809251ee548669010d66043ca3213d2a5131230a943c818f726e124691175b48898a0d33149f0f722e1ac6789313e3346d03f8859a65487492309e668d910f29442c4327252c334db0cf1b45786ca2e5b81c45d0f72bc6c89b0b21b43c865244cb)
(br 78
(k 8 34 0x1e4b31411a4612821baba7b9372cc9d8a59b239c8f90722e1ee8993f14540c2188505f49c1663b952204cf05f27c10f36c818f617c488679262148295e21c1251b227cb3206678872c43587f10305b8fe1244f8590f25686d8512bccd02ae9a9451c4cd0d65042c84b20e494138612062042c44087f36c8092e16e2cca30819012864148c84926644ca79664bc9f90f1462a4a39170fe21c4089320e1352662325789f1dc9194326e4bc9292713f1662bca89410a24bc4090f364429292dc43c8590722e1fc4394710224c9134c2cc334a328641c8b9131ee1fc9490310e25c3d8d312652892834d252cc47ca30d94a4548851ce24c5292322e404409060db1460ee3d86d0ce45caf202514419121451c47b87f12e28a6d8cd10219a8186105a1265b8830f628cc5)
(br 82
(k 7 22 0x1362bc448930621dc112948fe08411c598e20b31c4a30cb4040f51110a1a64888f824a5224c839190fe1dc4d8cd1e44082b86c9021b25191f15e1b23f96e23e4fc8189b2fa3dc498bd2223346c88910a24415c7f20c34c498af10f2cc8890123e39c839131ee1a64882b94636c8185799a1024aaa616634c5e84196e508364812061b20fe69a823dc1fc819391ee2f4a10d95c443c932a24042c85e92222466a8a15e56897)
(br 148
(k 9 30 0x19e8e8c2314898449132c49a858a462a2858db32a2320d3364b10db47c4f8879ce362938419ee1b41ce628a925c2dd611120e265843c5b98134c34c670a2a164b8f71121b44d97a1462dd511945141464187f10e54a8212e124309270fe3646045ba3a1147b8892a228c36875204a192f44c4387913648c8c92d22e34c548e934218465865a8242c0fe8f81ad0b32cb70a31362042c87b3141b462b02112498972e2544cd007a3f83023f8ba3c9020ecb899a2342c8890da544588bd0ca19c6c87115e25cad01a650d1d082588c88d3216548ad12e2261d4ae9964148c83658158432c4984927249c969191ce61cca8cf2462dcae9335441c48e93320a5448c8492f428c6ca82328af2cc2a416e18a28c8992320a4d49d83d104968f711a21c30b020543887b09721634c39d452c42dcbd1123282d0ea1b457a020f2202248a089f25c44875065364338310a2184668668831fc2b4af23a1b46906107f26c358892e25a4518c506997a196578418791846788796e12659a3a20a0ba449170d66682a5131d24f49591719aa281462e99e34c5787392b29e6684489f45c2a46692526c25818d2f43c5b96205f2dc3a8f72261b2a290219618a6993f1ce3dc8282095e28d410a925e0b732d810f64ecd486732a44c4993f24e3dc518890ea2cc8f8af0a92f436a0215e21e20ca91b22cc1e8750f21946686d1a457)
(br 86
(k 6 30 0xb71129a91121e45c939130661ac3d93d1fc18879204044190498b7545950cb5b44d8bd13d0a21042d1662a2128670d236425cb10cd12654810e9b8ca2cc3387b0ee1fc49922102248af)
(br 155
(k 9 26 0x1962a425634c6b0911ecb3065ad61ecbd05f4d31748710113e42d2309f14634c4890106b42c58a8e0af33c1ecb313e8888990515234c6599a2565843d8893140fe2991d24e48c8f86b16628c7396e0c540c99a9e15e19a19a8195d14658862a464746c8f720a1ee65888a1e33c5b848a1619610e6990f14618c338290e242c1395216e216679664d84b48516e504851a4b09510a3444128430c22543648893d26617c288a304a15c4f9661663d8549621d4388518b3139314b489f0ea4f4388b11e41e42d0da0d91e44d86d0b128c62ada22428c309272f211a5e4d90e72a4368890d92151d12316e2a4178db19e17c1e49f0d61623d86d0a24044a9412a223444a8a25e14626ca78e727e50c9393333c6591713e414a38db2446511f10e1a66291320617c3186692a19c508879463dcb68751121ec4890216627c9390f2321d434c2cc872a640d0b28651c194a91464046d8cf0f607b0324646523a32c36ca924a6287f0a918c2cc590be162448cd1422bc97)
(k 9 36 0x9e91d2da25c2a4889a644c8187b1123dc9288586683f8d33150f0b749c9f8890f626c678879b64142a5190db65426c8ca063dc92834d1d27c3356d226b08a100f2548d30a94bcd094112a36c8989f10662854a7a2e83d08a224a880fcd90bd13c3394127e17c878cf0a25e44490118a12e3392e2e947494828930933142f5070773a4495230c54d4448b88976243a4a38892464d46983d6042cc612f236c8084190333c1c5392c427c9b0279a61ac1593913636c8c8e70c2314b70924b427c288339360ce17a4b8d3196418418932cc40ccf07703742c6792f28236c4f96e0932c49519d17a4942f89f25a33c1c4b11e409e5989f23425a5b85ba4e4648986599e36c3649b40426c338972324f4812a4650650bd1712c48c85898a4049706e1664d8950924e4f70970892f46d036c5d2a4698fe04b98a33c41829226b08e92821643c9052a24f41e86d1ee2244a99a1a650a8a21e5186905e4388790b236c7490f2cc3652d059830a6a36c40a8a5483a4d08cb1522043b8f70b2545454f42c49f1275048391f22e162828bca324046511a1b48887f10a1d4518cd17a488af)))))))))
(br 139
(br 48
(br 101
(k 9 29 0x58410a2344a88912229420c8f4cc4c4b68910e29187b2bc294632de11929448529066898a78ca50c85820d015147385788333c43893129067234318770f65bc5288712639c48c570ca12a6797610652c3687b11a21c428ab1d22844897a0c54cc4cc9b10a15652d131ce2448f90b19e18c9787917a21ca1a6e12a21c73848c999764d85d99e1b4294850b75bc9b8911564084bca51122a43647707e4a41b45b92626e878949060d91ec488752bc244499420a1244548bd40432e5588126c2544d87b1061dc5797b0da4b45085717a5d83d933296484a195529e51c3890b10e1e4418bb21e629a60d61426289130651c1f84397a4a434d0123e1294bcad9470be5150b0d357c2847113f18c24caf9761563d84f4c520c1a65295e0f61265e8811220bc2f8c550c2025581f92121ca191f16124c1acaf0ba1b441a3218a328498871222bccd0ab14a584b59653564dc9c973286a588353c318432f62343a94717624c1f82eca54fc9990b26c2843a49b15e8788f31c15e548a510633503)
(k 9 28 0x15e15e5ea2639c678b11521ec958c524a0ce9381ec1ad2f31c548931621072845491d25a2c4928d919a4bcaf06b2fc1ec5b25217e4cce908133c58c498494ac4bc628cd11a574949451b2584928e919e47842a165589093f1ce5049493329e48c2593925626c928fe14a222136989392c45097d09b2f43388519e1114dc8091f14a33c9995e17ab085f8cf28a584508a917a42c930bd3a50310b30654cb185b0c624c4b49586b25224c748d92bc9f9432dc504c717e1dc5588f1b2484968950bf33d110ca31428491a4a4a423c9d0ab2a42384d8ba28644c888419112764cc19847142a989d1132ac5152325247c4cd3d0824149596204d9021948512b2ace70a51425e820d4334e2664048fa7217420c8f13961ca7841a1610c20c9692127e4e44ea4a19a5ed111652024c45792519d2be4fd272c64cc968a9a3e26288a465b88991230227a4ccaaa4662c9fa024bc9291f28e2c4d58a3ade53c8e891a764ad3925a4645148107127424a4e86515631c9791f29e25e4f50b12f5bc968aaa669085890140c494a18ab28e5bc9e93f0cf4ecd793930e4ac4849e9554cc4ec4ec712fc23d035842dc408529562742048513331426cbd505072ec4b4a289d0e723cb085b9212324ec9b92918a29496a164bc63a1e156136202439212842ec890922161364494a2162e86c889262464438ab24c2ac810ab1944a85799a2a40fe2bc5d8f653c3296214a2225897e12618e5087b10a4bc859471012fc9691d19a3649289518a2a45d8e214a4845593a18e2843385d0e21dc548bf1061fc8589328e254e906d06948413a4aa661243282a4932042ba4ea8e42c274b295522250d0f1532c452c3b9b21622748097e15627450a6e2a63f8498771c44196e15e1c4c99610ea286368791b24bc928671764e443ca918e2945e8894a4d3))
(br 34
(br 105
(k 8 23 0x14f3644999615e31c9f9d2274334772aca18790fe2721c455976142928388cd2c42ec4e8b120c24c5d8812764b43a4949625f832c498812acc51651b219a9b8cb2fa31d11049887284a091117e2ec348a915e2c413c57956196428508a508732d370a94a4bd14221c770fe21e17c932721740f65587713a4284995213a358650a128a4184e99a1569691108d2bc2acbd049956334cb09893a248888ab2941dc508a91c427432cab286124389190ca9b84989d2fcb7)
(br 101
(k 8 25 0x4795e508ab20c4052310a15eb786b0ab44c284d90c62464984905b9762aca90c51b22bd0f0af1211b2204c54dc1425d8ae21c23d0305093d0852a43b91e1a4b781265491e878ab2f42ec2bca93342a4e70cf176568b08d915e21e8090b23e40c4994a1ce1245b88d05e9263c8870ea484368d919a2b4558ca11d24c5d8830f61d4558cd11e1d2578918bb2f443a5207904121c19c428e25e8d915a2ac8785f0ca1b2358a793615624c810438998f218c429424785e88f19a2b43c8da11a4184795e3a4c7)
(k 9 28 0x9f89495e2b44cca928646411a5e847d0717a5f93724a44441d1127a5c43694524a2749b09e52c9c86717a58816d455ac2f43a44c53324a1fc3691e284af0bf4ec2f47b0833640b6548b115e2fc3d99e19a1265e88717e1249b8d916256a0615e9584944091e274498631b207e668870561363d8cea0e11e6292f42c294578bf1b263820416d2d1b249d0f3022949b84f0865b844ca116e2c48c8cd1522042dd270b72b41264e51314a2744387b08e2dcbd94b08653d2f08989331d0b0bd95e2c4409212164fc919d2558898644b10692841fc295331264081552f1b43195a1744183f85691e3d8908b111e388409954943c8468a53641ec478d9126638979252021544185d27228485069102c085686394a208a094d0b123c8c90130231c5588d334294554b10ea2c247858a025f4404594a131c44d6f0bd3141a4d94442f51d10317a48c4e947232154669012ca17a49a8a0860810f65290611e5e84b08121c468a297e28a738465452429182b98e11e48c509562469681c452a42588478430f660cb18e708eb789d8a2a46474968ab2de28a958c511914a175331331568592628a152558c711a1422a4629265045f53f0ab2c431d631135bc5052b0871426ca720a139c514bd15a2bc588a28b1154514bf1916542086923a33452a0607b093364c70a52ac548c683859458a8a53c348359232ac20c41049a466689193a20e4949791f42c4e49f891aa6c08232a2a464bc9c927266a18b298f2be2bca9911302b08498cd2469582ad451521365e86918a3344e8860ab20ca50651568e849ade08724c632dcbb)))
(br 105
(k 8 27 0x12a07f2ec81202644c492324258a0e16e9c83da5e2428884a8a11e416e36488902be8508594d92949d90327244480877136b08910b72225f8c50a92f40f24da6e26e4b4b293b1265846c92f216254448a51422a44093e11a2449ba4a2d6578a785b95e1fc4489b2160952dd650ae16e1fc9794216e6c87709527c2492526e4ec9d0930d92bc27cc5102244938bf107404a385793a42c2f52531c1dc0bc4bd111ec408b724a53c9f84f13e5585f85d9b224d2906313620c3d86b12651427c8785509e16c3d89b2f43b84f8ca1052f46712a18e4883594d07724cab0c714a20c3589525253c3294521624c5ea421361ec8792f12219c2bc6b09f42d370652dc4bcbb32c13e4e8909260794a4570ca16e408274af51c33441a6619a9b85b95642c2025492932c4041e92731ce9)
(br 101
(k 7 22 0x8f25215e8ea666049596d24626666888a762663c891133514b7841a160f6514bb12318c2ac5d89f44c26694852923176478ad2423341d89124c4a43148f15aa185788c95627c4d87921648ca1a6e02e84b1131e49191e5e8950ea18c3d85e93621448c912223646685f13729423caf15a818404a504997a488cd0ea18c578a1083089484c50a54a444c99a3e18a4a48d08313327c7905d0a5234d909342c44cad13314aa18978a12ecc7)
(k 9 29 0x9093919a4fc888bf2c63a40628d628456a5e558628be23c3144e4334ab296474445332324a4568449d21073152124caf28a57c4447744c0ab4ccb1a0e494a99472d61743c87123e23d0b08f19e2b52704bc930ae12c9186524a2b43188331c9f16524642c4089e0ab31c48caf25a5142bc8f1ec2fd430c70af2224cc358cd1d22fcab19e50c569360ab1074ccb19230560fc2e8ad0e24a4af28a50d2b019d232ac318932dc20c578fe1135bc5593b1262fc9596b17b4e4528e70bf1cea1883083a26918899216ac17ea28beade2723190b29a11ea98d9126c38a98a9a268882fd132165682fd390ad44c9098e23261c85a5a24650cb74bc9b2fc969390d22b4358ab0ea19e3d95f09225e428279061dc8f84288128ab7842aa60f61625ba520925784091325a88813c89a8a1ac5f833126242569111fc4bc5f8ab31c4bca28838e25749493125650c198bf18e2dc5693ab184bc9291926253ca08e7204a39112a64e43389d2d62944d8b715f29e918514634ac39c53d2350c8e831a762864445f90693810718c6b2ac4f47f13659c8f8254b720c0fe2a54124c2caa091e19e39d2b24614d485110811ce2ac4793d2ce4bc839230714e44c48ea4266855883a5613d1308309e2dc4e92911e58819cab2ce164cf82510a1045b85d14d4842152f12f4a44bc691452249e8a511f31c8e97a33a4b49d8cf05b9569789d22647ca3923195332ec126998d90cd3a49d92f0cf2b50f09b08ca8a494811222c2508a515a1ce9b84d8ad27c2ec9290a2bc33c9c93312327a929432222224f85f15e4dc102498bb2b42ed0b0cd2948f0a91021425d8790bb2545289f12641466afa05e9525f4468e723e9289514a26c4888082c48f2ec8fa0e214579060f620c669d20b123c5f84b1ce2148597d2d60a926ca523e3642fc930ad17e474928a123e3644190208f24c928631ce1ec8596328a24a549761762664995e1452eccf54d03)))))
(br 146
(br 41
(br 129
(k 8 27 0x14b2662a5530c64ec6c8970cf20c692c211a8e92313128c4d84f4a115a2a8569ce11a17e4e95e34c474cb0bf21c5984e88e98a3a48f85527c4744d8e73162fa479392462666293d13e2cc7b90b1a6604b110b2f420842d5324425c19e5087913a314968512824784b97e21c36c9b24620e7382350727c488d313d1423dcbd06714d0b11748f13e244468d305091e5e847a464c4a90af93d17e4fcbb2625044889f17a7484f4bb1365c48e93b1ce48c13c9f1224c436ce94cc1ec2749f2cc1b6548b317a65a8a13d2625e85e90a274569bb1b247c9a8599d22225f8a30a332ca589d902131274db11139d37)
(br 131
(k 8 22 0xb11ce2dc654bb17e898a92ac5e84129e0ab2f4911060f7244cb052d132ad811b61222d2ca98125e9581563dc4393918a2344f8b7284a593315493ac229e91855c3dd4b2ac918d947431444d0b0912f46c8bb17e1e4408509b623a5198e17a15e4894709228c5d86510e234678b71523145886958c52c2a8888824cd3b08716e1e45f89f19e36c418a31624ecb085598e4e85e85087910227441a162c42446395649c4b84cd2f2ec2fc9189d50451d211231422a43f8bd1b251c5882fc812f65d8638ba39d1305e8ab13a68cbb2dc23c5e8d908d13a388c7087162559410ab2442f45ba421622e9a625a2463b8e71426da8a11d4f46c94723e4cc9189128a17a858628bd31d53)
(k 9 29 0x6c8cf28e1332f4a386d95a33c958604f70f22f4578973144ccbb46418a2751928c48d310a347c13323a4bcf712e156488c713e2ed1932c17a8ca7634c5088d2b46c84718a48c3188713e2bc2145d8478ad284ab0fe2ae638349a613a23c4f9190fe4a46388d3a416450946252589624d4a193d079142568711b25eca991924e2a66285bc8f2fc156508d226a28c3892930a6a43d8bf0f221d611a614623c4b8c531c284588c527c550ab15e2fc33ca339c21420581252548348c71ce1fc3287105d23cbd0cf14219e5d91f0693644f4c505a658558d915a2c4a391f1ce1fc5e88f0b134c4e95324e488444534f70c532c678e9139364ab0d92f4205290bd1c41dc5193d2c41569f8db54d1d16118a1462c29994b2ac5e89f94333ccc89094b54c97897aaa10223ce7099abe47cdb0ab31c31c99a521ee91a628984e865855c772864ec508cb2ec699230bb156628910d331c364bf44c4d92d1ce2cc156508911b22c48e8671d212cbd0d91569387b8e2a28444bb1b247cb709b91e1b229250867a76348caac60a1154589560d294888a9e1520c8464a90e253c9d9290939d221c6993b2746c87f50419c48ca9a8240855ac20d23525d88117a1fcb08c5162285210628a90d9284ab0e21e49487f1622085598e13a23c2884a4bb13b26a558a1a9636c209ee1566387b8fe0db484b309f48c8f8d31634b49bb0212f2ac4f88f09f53c27d370ab2c44cd3b10220ca986396625c54d2713a4881dc419763dcc78970d612e19c9b0f618c2ed2b08e0bb54c95af648c11e5d8fe08d2ec978e216e234d30a936c26cb30a927c174910b09526043dca117a4a4558509a61eea09211b66585088117a1c49d850996484a08913a4102749332461e44385b82d2842d84080a34ca18939b22ae548511223149d93a17a21c598ab08f244c75150b)))
(br 48
(k 9 30 0x26620c5f8b317636446953162156285230f74742a56128a4a4639213145993528e2fc579231b61e45d8630e221c3d8e72421d40ca548db0824743688d24e2449a8b32564ec738c52c44f485091166888918db2842acc744c226938a911a53c15e898bf3dc3dccf14531c36c5498a26c9a93a266444589212dc17e4e45095544c3b93d29e2dc444e747c2ac919a618e3a4888a923e12c2e82ea524dc5b89b2f4284226558cb1ee488db0a12dc4b8bb0d93142446291e0cb2ac888971b62ec5b9411540f648962124122588ca18a2c4812520a1244c704158432a55a420d21025589123e51c9a93718e36c2cc558aa292574b116e4b469b021762dc4d88f10616c4b8d31b61445487496231c9d0a088f1dc4888d25a11e4d8998832dc28847a524ec194bd04191e2dc999561d2204548ab11a1b22e8c61020ee3dc8f26626c2ecbd0a91fca58d91229185d82b9422342e96610213633ca912225c6d8ab32c2f45598ea2a161422142ec54c752460e2438630db2fc5143288117e4e49899e464365111ce214314af0bf5844c5410bf2448f195081262505450d21443c88d2762bc4893710a748749661d2698678bb32c214919112f44c411e858b10ea21498976314598e71a62166789126a4ea0614911d5d4be962292c6848a5a3642c8790e2554ae9990d22142ac8e9422a45bca4b023028c855a7232a2ac4b96f0321943882d10b245410489566388883d8ab244bd19518a2c5210b715223a55ac212107b114ab06b2c45e99f28e1564b8508f24b41d8d90ca2a42485d0e21a45b8822822fc5b8af17610a908548f211e5896118e4e89088108f1062064b8c52c48c94104e88f1425d95213a1ec204cf0fe3644b93b11a8589117a0e2962918db10b314318cf2664d86d99609b2f4c718112d1525884b242096508970f736ca99561764cc5594b24e54cb751507)
(br 129
(k 7 18 0x1371ee3145990b1a61a4204bb1961ec0e2628af0c528c23cbb0821945f9b60d215c9e84906542c7397a1312f5612c44787b17621c9c98b2fa152348a1302364598af082678504509310a2364698b31a4b08b12741764f4a909d0db23c919621624d8478c62be50c989192827384784799e508a094b42c44c6d8792824c4e910b20e3a4bd09d28249c509b213a2f47b0e934c2f4cb08d2cd4506514228d1d)
(k 9 30 0x1270c50b123c5985f8b34c44ccdb09095a4ac9d0db1dc4a4cb09d4f436c468a92ae1e4aa97d585130bf09d15218c889762cc518750a9314b0a3218a1b658882195196899112f4314b0a3a0e70f72f44ea329b84c42fc9e93a155131ee6048e85fa6e32c5e92947c26e9388f13a5b82bd131132b44e91931c23cd31231520b11d29a86c95a4ac909190f7196b0842aa627e9197112b4e41a49c9b64f5130a91424e44d8971b22f493a3a2dc969560a12621443185d11a156658bd0f617a3c8710d32c42acbf44c274e709d2cc3dd1d1363645ba8a08111e34879292364428631a626c41834996584888b318e4b43884d88f2f4204c50b70d24dc4b95311e50c9e9610b32744093324e508b111a176604b795328636c3f8b30f21569b8510e223c9e8558a591e5885889215ad48508bb31425d2918e2a85587b9576042f471181204589612a42c46c8b30d92743293718e162558bd0692b4468412ba2042d05592e13a6992326617a7b8bb06993a4bd9933a0ab2852d0bd5249d8284cf1ee2425e96f32c2744088e17a638204bb0ba524948b3092194638a913a2f47f08109b27a5092d282144208711ec2744385b9366ca8a858bc8b2644ae93d29228c2eade27a2dc3b11319648caa95d146d4850a225049c85b8f218a388d90671815bcb116f0942c45105091e9683a8c51412745bca12725743c85a13a2b4bf03ab02315610a131c468508e71b618e3391104a1445f8cf4744744797a1575045bd8113a34c248d9146102b093311a2c4a90ab0909562b4524b12c2c09530e24746c87f11a1e4410408239622dcbb09d36c968970412fc2c4a90a206d2c4549612823882dc9d1ec2c436481174152418e723423c3d8a116e318549331ce464858630e29d8508b12f426ccb08d31c1dc5088113633c9085499623c5f8b71ce2f4ab51507))))
(br 153
(br 48
(br 116
(k 8 30 0x1192ac274b724636c254caa164d42e9762144d87f1132bc2091f0aa2cc4c48d13711e2344490b43c2765499616e11a55a3a11a2acf704099e2e628a8c93125a5549191d2ec8f8a29ee15206e7b99611e3f9531652aa15ca8935166224af0aa49832cab2440b72746911a4ec9b8cb1222cc8e8afa1e6988993b1022925d8af4a41e4388850a92ac3f8950bb2045854f0ab5942dc8d113474255470694d442c4a8b2a26888548ba12d2dd23047a26234cb23e0af2dc6590b2465248893b43c4489133433c838ab0559292ec5093523a899111a654c44d370833dc8f82ed4542c684126a2a524e8ae8b30ce4896224213a8c93528657c5d9272461fc4791f21e638514b11221a43593710632c598a10c616249a062a25145d91d18e50caf91110f41c9391f0fe17643d2308533c5b9032164dcbd)
(br 101
(k 8 26 0xb715c16e548db19a4684695e19e4285f0d620c3b89109196e478479261662bc5d8931d415e4794a16618a5b8bd14458443cc50bb16eaf99d10a2943a8912041021aca919a36c628f71a6284528af4ec43c2f8cd09e33c2ec9b27e23c1529f854ace4845296e36c4bc6d95e15e7b8479ce0ba1c45e8af2cc44c47a729488794a4749c94b2e64c44d9430d647c2797a2443b8cd09346448cbb2be20c6288f1022bc6d98e28242c5044291d4bc585070a523aa88d3165674509490854c40ea48a024e45f48e90b1ee33c578db44c15e89a220922269ca5223a42d2112928244453d0b2be4f42fa5611e31d230f723a24283a5a23a44c85a8a39cab)
(k 9 27 0x1111212ad112ec3c8889a6174388910fe2742ac4e89336c2eca508140c4d862a1e2167b8548859563dccf0b0a22a1840c595372e25d4aa945252484858cf18a478f727a5884745289339c81a721a62ec3c88316224c3f9662425e83f8b310a11e5d84a8a120c4447708f4bc2149d095a162f43289d1291c4678e7222498859362ca176859190da274b58db152558216338cf2329388f2a6ba843d1127a4dc5e95525252c4a5432422164f52f2325149891d58436c4648792710624c4d91e2225d95e1194bca194b2be2acd305588f445392dc1dc40a3e0ab13123c85a2218c7385099e24c488a928a4a411e578ab3342ad3708f1226984493a222a182acbb1524a4318db2864e45894a156598bd44c25e888cd27a52c9c888a26224408ab0a136c23cc51062268f89b13a3dcc709d28a204488751212de2749c8932c424c57a7613a2a49c921296b0828a4e9765285d9a6173106678a527e54c4e54525648cb709b31417360c4086b2265d99531c136a286994a484349492222144897a1355d42a48f12a53c918bd1234040489a8833341284d8822225092d05b8cd294850f72e6908d28854e44649c9510822549092d0924d4409452243dc2849519a1ac4d48117a2a8bc88899a5886389d19a33c912ad07)))
(br 102
(br 86
(k 8 22 0x2c22742dcdb19e27c4448f2724b4274589234c44ace7051a1e58d6f09f1622053708131c256119511629485b894a162ed951192ac24698898a224bc9491925a256b49390f413e8589350426c5589f11e3dc9491916e1b68793949c1ac52c9313e908a9840a22224ca849a1e1ac2ed27093464c587718e8f8659610812ac3f85853f24c8f84f8935bc57d2907f39c24d0f09f31c2a4af1292be33c5594612647c658a91ce2a28890f15e97a2614619e27c979390da13c8886b0c6465610932ac2324fa5213a579530f22453b)
(k 9 27 0x9b96248c878830ae0a32ec8f0a2164838690c5162578579960db2046793620e13e6593715e5484d8f206b2049d1628891f25a4ec3b8c515210236ca324626e7383ba5e4e4a284e89b152498af196388408a32442bc6790a102748c706b1612be4ac9b92f1963a47b941204968968b124e164751134042052323211a2450b03144f3423dc8123a274850479024844887513a20c690af1962ece72ac6d4858a32cc26c4787711134c9689315236c7389395e48c274a313747c1ac9691143c20e8f92d2ae39c4dd1165413a2a44d8b123e1a47390234c968af202a7838a3211143d1d2dc13a2024696e18a40875226196558629a639c2c24093e13aa883a8791044785590a24442c838c50f2639030e911f2dc478cb1ce5d85849a90232c488b318a5183f8bb1ce47c6389317f27c599132ca33d110cf1ce27c6584798a4488089b855b0a4f43fa2640c7b962ae844814444c9d2ac9e941242474448f72044889b09f1465487b8c724c25e4451324e4dc7b9622ca9184e8c747c464b30c543c404498bb0772744f8a32ca2c48f96e08f28c9b929092194219ce09d124838e91072dc2253710a1624bc8f1514748f838a1e18a6388ca82578af8db14619e838e71d281ae6166679266d9521b44e865a761268c88524e5449c91124221e9189ba3e1d4a988f9761467389f0bb44c2ecab0b324436cc70559967b8468b71d25788995324e6449e889abe52c969552a24744e92923e2725b9212465d4a28f72c531))
(br 152
(k 8 29 0xcf23a20c3a88d1425ac5b91f11e25227a2dc810ae1d44185b93a16e578d90b31965085b8cf1ee9b86d9ce0932a4c512923d0f24613e39d5709309d43d431214e426e51a2224433c739560812dcb110f2f41b6878ab31c4446395f122156568679b64642ace90db2a42a4e715f28e5e82da861b621e28c810ad1fc2b4af08115ca28bd16b31ccb11120c4a45589d106244af9111d22f49c8c54ed130c5256222558e91624ec919a622244d5d0815844992d08f464a492b25226d6511317444d9905d404239212f653c23d3913f47451cc719628c2751f2d65145b9532ec0db2322d91d2aa53c3a90f29669ca989b196b08630ae27c274af1662c4534bd2762a6419230bd4dc7384f91951503)
(br 162
(k 8 21 0x2a4b743c2ed2f0e249cba8ab17a21ea59030b74f423c9e9620cb404819ce07f3146386d9762525e82e9621264e94310689897a4625e1c49b95f1622dc5d9271ce2cc4d94125636d3911323250c4089f13a2c4628913dc62a4e4ac918a119e1a69787f1ee3649689118e2325e89a9761e44b53d1234e42e658832aa2364195011424ac278d308224442cc70b12f51341c4bc408c729e1969e8bd0f24dca185ea3254458a3a0cf2a4204b704e91e2e64989b16e5d82ec8117a5585ea962766985c49b8ab2025486d32c204c7122152244638ab2cc5848e85597a4b480891284e9)
(k 9 32 0xab11a6786510240c2e62ad132aa1569e94929e20c95856aa61024d8e714f40c8f855a0e5d87503a4ab2ecd30b74dc2ac24c3b8832a4cb0932cc24c4f88f31c2a65d90b21e40c2841295e19c42c850621948905d92724641c7b95620d3b0bb0852ac638750f2204d909c9112de594408b75cc5cca5a4e48c31d1f2e22faa49552564f48c8808c72222dc6d88d50419c711534ecc50892424052911314136444cad1524dc105291d215a3c8890bca6a534aa8e90f2634628f7246322188890ae4dc8088f24e102548d92ca5083c8b1a825e831a3495a2143a87917a594a49511462249da320939132863a54d1545b8791765f41a55516616e29a8997a142ba82aa769082f42f50b31c738b726e3dc6d94b20615c5488f13725655a5aca82ac4f0852f41dc4d863996888e914624c2f42b05598e56863aa615627c8f0ca10a4088987f32a42c878a336c4043dc651425c4568572a623cca92d2825486987b98e598659ce10281841c8598e938578f724e40c6da764884a52f2be4fca492b1ce47c552a64dc96855a222dc909072ca3dc2dd4b6544b44888215c0f48f0320ac54848848a224a49191f26e6f4909752ca4f5270f753c245032725886281565792f3147b87f28e584678792521c44a4a928627e33c978af1965da2654c59867a1e25273895a4e21e5b855a4614236432cf74dc2ec638a947c142558c71a649c9e9231362cc8784096e4a48c9d20c72222ad1313743ca88899b21365b97a12f09f4a5132564dcb10bb40d1d036cbb10a2cc4d9631522424788398a0d65b9031a4214818bb19e0d26d8c516e5959504d99e1fc24c4d87f31c518d318a2dd3d02b5a91d21b6a590313e2ca428d2a781c4b724636c2dc8118e0d24f84f9a61fc4185b863a0e55a4e2c49d)))))
(k 9 27 0x14a808a92de5845e8e928a2223a51913b2742a4c519e2e25b8959561969786ca422068284e93747c948c709128640c468952a633c6288f0c54bc9a93b25a2c29492712f48c9084ad192064e874a7228a5e8334cb41440cd93dc2ac2a4cb2ae49c4d96b23e1fc4e8cf041a4e5b92d28640c49c3654520648496840b625d84a4a90b73145d0d3126314710bb0949ee6590325a38a9099a0712944bcab31c5d43a89513a1ec8192d242214639661b24a4bd11926e4ec9590526a52c8f89d1a62f49692724425e9386399a21c6d90317a1569091944426a4a54524e654c08678ab29223c8f93a48442897032104b685504aa4249c692a252c3f8678a92cc388bd097234484d30bd11e819d28589183b9562fc88a462464d8872a6514ba85d95624ca508598e2e84e8bf2bc13a5d89b2dc2fd390979452764ac90943274e91ce13a81848c3187f09214c488931dcba85d96e4449c85d11a13a5f9b61ce36c5790604e9025d92d2424e42e8909d213a5b92a2723282745796e36c558bb1232fc7491e1020d224ea29d2214819612221fc9c8d933c34c5e8bb25a4ac918408ee1024b93913612e278cf23e2bc3f903106194cb042a461d42096312a32c739450ce1fc4b9611a61749c8cf0bb2dc5794317a628659031a642c328bb2c23145b8e22062026d89e9ce4ec39d3910333c1c493135604c68ab89342c978911352bc6985796e2466585590b4ac2acbd10b36455d550e94b42751f2a507))))))))
(br 102
(br 125
(br 99
(k 9 30 0x26cb7484568791324142dc8112216ec085b88f85a18c528991226050f0a75c415a8fa8223e9c83d87496e1963f93913b50ca9a6223e18d4725a0a725a318b71328b86d9310a65c43489912e27a908911462045ba3a09b2dc2988346c1229e91b20a45c8710511f26247457a667384794508947c2450723691839c9922e8981ed3b09e94e4e4db28220e4e92310221c7391b1d447c4393b2cc14c418b3146524738cb282102829230d24b48e8999220d68d9132ac2343c83b08d14439c4d8a72de649590b750c21d2d1054742dc5688745c4142182fa4612c8e8b329446ca789d27e2b84b49096e4cd070a525a39ca488d1d232c1fcb713a3188389183fa2e5294910e39c6491f4f40fe5695615689976042a66468db0852749c88b9072642425b9392468f90f06b1568e8b09392424d85b90f22e4e48f9231e42ac65a261325184c94e16e598af1126282741fcad1761c4a189b25a1965290f14e2cd210f226a48ca594726e19644844a5ac09710cb0bea08919172262cca692212d29c8993209943ca319209943cb712d2265056511307f4849191741414a9092728241c5591325a9d8538ad20e226a98b32468fa1610e1e46d91723e42c25a4796e16ea681c8ca20c2dcb30b7124288538b20f23085985291221c4187f11e6586d0af90e2dc2a8310d2134a185b11e36c36883116214710ad1061b6988b3282484970790ee4d84f4b715a4e88d88d9962cc4d94d24429c7529215a578528b72b65189395615611f1149d0ba0e4be9170f632ca48af2da28ca194710a29cac8891367483c8ab31501)
(br 115
(k 9 38 0x2a257a264ccb12be9c9490af4d44588106d9629388993615949cf316722e49c488651024bd4b07989915a4d4b12669189c98a2de658be92e192a2862a82272958409761331465594b24e4dd1d1451962ad3f05b17696816222454cbb2724749b8cb3cd3d18a4cc97a421b6a389f94e09d2ed1f16e1211314bcb11965244e53724e2824e89994e266ad89996e29e8e88b12e226a39451550f25d93f25626e58c939131373cc2ed5347c44d17414274514811b62dc6585da9e196b788f12128c91865a26a189784bcab1369e9492b65049594725a25a9189797650c4b4a728a2646291d40d3d12e28caf92f2aa564a5975159534958a72ba162b690327e5244c8a915a0aca7a589351510e23f95d4e48285892326a53444a5a272b284098a4ec1629ea2e242658255212ec18a908bc962558b29352424b5810518cb48c8293556c484a8a3a31212d205510712a24e93330223c53879152a289105daa217658a8e1462ec5bd3347d0709797626a4e8ad1321ec4d8ab2fe2669f89994e2a4504c514725c4bd6f11623c52467d3347c51c0ccbb16e48cb893126650c8e9131414bc4d94614e1928f91d28248c659222c6176314519351352dc6594147ca191d28a44c5589b4851b)
(br 109
(k 8 29 0x25e4dd2f24e1622a50113624e7982649d2b449c3592b1464156112f54c2c4ab12f32c2ac9310529caf056a3e4392d12734c6294712f19447d0b08b20220aa79212c62e223e8095910a5049e94325e484968c548ca5847c9d2968584c946216b0857aa634c5596e14e41443889a4e3cca38c52169f84851311e4dc5392e15e15a8992328e314ab8cb28654d03082a6e8e8828cb202a28b093724e4084d4af099a624789789740425c93097192a38808b112e2b88090e2a64dd1f0b0a026584ca1611e2c48110112ea284098a14d4b45889d1e61a40fea79370a34c51f0f321426caf10b32c4c428d572025484c51f5fc4856109d4d42c51d0bdaae26665a5e1362c4c5081264b743c21c4842ad2729c85855a8a25e47885a4610e8789392111e4ec8793a1392148792d0772c44789d2dc54c9f93b23a32c9190347d07)
(br 105
(k 8 19 0x29ca89012824843f846c2f94a49c9984f0fe1dcbb14609b8bb21c7709b24c24c9713a1fc9d85388117624c4ea0616cb110526229c4988717617462820c9d2c4ac9012bc2425292d26e1a43b90f1525249d87b12614a4ba8a2062ec498971943cc4850f0ba51c8f0a5216598831c43c85712e27410a8792a2344c89989d31621c5396f0be4989e92d2565649894721e48493a5e08324c8109d0f224cbb08f1fc13d23ce920e4148e917132578498419014b4b11012cc25aa296113a48453a160d62163285490210224cbb0812945788791e14e2653712111b45d0132cb7)
(br 101
(k 8 21 0xc51562cc20452a2e48c2acaf0a523623d1f0f313b47d510ad06129d470ab18a2cc899332462425151708143d0b10f22e42c4b81a4af2aca195118a5148f94740425a45c810ca50c205352a23144a95f1462cc3f91f11e2bc5397621e20e43c8594125aa793911648c8b84b2be45c0dc9314e8786d18a2ec5282050f26445c8b246a284cd4f47c04b47c7f10f42c4788b14e9b81fc8111e47c8709716624c45a9607923c29d2f2c647c22c992424cc838a904f13324c5394723e20d0f46c45c8393111f46c4793925a48c53890a6614a1ac3f88323e24c479762f82465486d10a264318871fc9690714e46cb18c52ac2ac8b9372bcb7)
(k 9 30 0x11f21e324438b10a79264d49891d2fa5b85ba1612d26a879272a242c499061064082cc9d58413a87a8a25aa389c88f1ac4b43291f24e99825cb746c51507047c9d11e2c42c51b1412bcb72964587b11b11e11b2cd1f28c23e4749396e5c49c95116215e838a32262a4c505c52d0a651424d3309d2665784098a25a8596e1fca49360b31029388f25a46c51893292244898b112e5593f10f18a47d2f1121532c4558628a746c47ce908f32411a0e28b99231424c23c8722415c4995113614cab8972b21443a88704f224134ab0ba22c3586d2564d4419621e6528ad2bc1264ba8a28c51cb287f11b23c0cc41423c9690279a3e8f93313353c6293d2a220a809a728651cbd87f2de26c932b224e236aba4612608355c815f40f20ba594a7a365449ea3ea9825d2f25aa284149d1364d49e88314e64829d2f4744bc3f8b113629c1b48f0862428f891a5a12a29c6345c2745944192313a4084089e2c44846930254c102a9a3e4b50b028a9e5bc5188f25a22e18c2584108e0c48512d4bc4846495125a1844192625e8e823c8141445d3920255818423c712c43686923a584559412bc29e4997b24e25e8f95d2862429e87908e12691840a6a28a9888fa72604b28af25a51c8e9d25b813a93a6a2ae8d96f28a45c2ac5292f2368e8528e223a5b85595e47ca488f028a55902a893f14e2bc44a5a16123d3911b1045845b8918649e64ccab081123106204c927450d810e94b4584710e92aea28978af11e4484483242f90227427aae8588ba362368fa421362ac4cc8d83095640ca191e1e61c4518ad10e2047f11b18c3cc9715742c22c5796e23644879a3e58a0e5d81466287f09a21e46cb30b3294255330b342c46c9386b2ca52c9990f2b44d8858589369689389d23c3142150b2424e4af9565b88927652537))))))
(br 139
(br 69
(k 9 30 0x98a062c4748a512629c428588ab4e441d2d34cab84c4a09110ee1b4468871266292d32c41c970cf49c196698850ca5d814e888bf1d28193a47c0fe9c92d1762749389311eb78588cf14a2ad53101102948989411562ec9c92314a4a441c6346c2868d8e942c6488395a11e57a3e404568e91121843894710b54c32d3d0c64ec8e919122246968a7a364a4b89412623249383312663841d4506331c8e9531264a4578539562744791b2ae4c49396e027cb717e3184fa76a18ad11b48c548910639d255826cc728632d3909b03894d32c9196e2d8488cb28ac687f0af55c858294cb15a1925387715242c2f86b24c2e24c8ad1562445f9271762c51311b15a17c3889b1621ec4f85f99e2642b4cb15e1fd033dc2ec1ec658d32de29c9f10e4c4469291d247c8583d95623c588710d3086678838e911e444578b123e50c989272dc498c948431c5d91b15623681889a0e0f640ccf23223644c9c9372a615356d03444464549261ee2a413cbb32c1269c93109311e8d923081644ac91d1395c41c5411074f48c9211134a448c2ec9332cc51392424b432c9347ce71650a2a629689493e12d2ed070bb1fc23cb99563a44985d9ce2164f52114b11e9b8908478f72ac74a262e627c83a3e162444a39691524b4989071362dc36847a821567485ba3e1762b85d8ee5782ec8f8eeab88d91f1563dc838894ac5144f84aa3e46c9b8d62442dc2dc7f13e698314568934f4948f723626c9596f0d650c4f90b28e47c5f08f0a95143a8931122044b8bb09b4844384094a17c3dcaf1451b4888ad0b715a9b89132cf3)
(br 83
(k 9 28 0x23611b2ac12255898a526eca793b2de25c8d88732cf70e741c9387f07b2bc50c4c91f09651c4f93b192244c711b19641c1963c8c6214294892ec46c658c74844ec4886299646c5b8e92423251102d9ce5881ce999968784a5010ae25c4e9372363a4b28ab1922dc969632a61968395710a47c58a1623643c8f88f23249c5b88527641c2d90b11131ccf05584d98e858ad27246c5b8858ab58c3dcbf01ed1b58c43026ca51e473899114438c910b2c442c5b0e9484888194638c90868d89729e1ec9d99e21e478af24c931325f48e927286464a986513e1ec5485295a2327394518a2c44794711918a88824cad17e6782d93a3241e45688f202224bb12f09122207c448a932c51cad17e325370e720e2eca38c92aa3a47f065a6e57a0610a27c5d88709d2dc5792d13124c5bd2f05d24432c428b72324b457875216184a506b2ac2fc808b741c1748091215e9c89890f2324b51109126440c5589ca36444b10e92620f2498891624b44c93928694829489484d3)
(br 27
(br 101
(k 8 23 0x13304796e34c5290113ea290315e2622bc5290b4dc2b68097e2621527b8511ce25c5f88715e152a0875132225292220925d82bc9f12628a5d8c521641c738b7484224ad10315a4cc478d318a18c4284c8652dc5da360ca23c910ad09b011a164f91221c4b89311e23409e5b89f3142dc5693216ea08529412bc3143c8ca126488899d26383d9332bc6b12e34c2dc8722648c288550ad1941ac8d03590a49824ca512a46c5685511a25c428ee2662b8488af4449b82a5014a41dc4289726e4a48992316411b18e74893222348a0952628318d306b42c49937272124948c522231c578591d42446293709f1d5310af484ab)
(br 105
(k 7 30 0x5f0990f64a4549070d6162439362749d84d8e22864989701a92926caf09d20e3cca985d0894a4888a512674826caf2864bc4b91b28a958818e92264a89092f2222024c4b12162ecab0810ee889192fa2549e94324e16c4e8f62241eca90f31742ac9921e1371fc2d98f15e81898a8a1324390b0f34a48d85792e1e4444710a915e498799762569d98a2ca2028396e13e1ac5d85785d24c8387499e2525b880a2244cbf)
(br 121
(k 9 28 0x9917eab83f9ce409692721c416e4d8f24b439c8d8ab13251c4294a07f3dcad0bf2a40fe44c3dc5693641c47b5620e1ee5faf652c8da7e27a90855ca192110a1943f96e39c3b93714a2b50f14d09e8884ac8885b2ad271110a78fe214f70f2818888ad0b72ac970559ee23cc90bf18a4a413c4d9072dc324750ee57815e57c959362faa196e65c2b85f2ee256a287f0ee2be9b89f15941c93a660ca0ca559622568584e8af132194958b113e4489584b8b68f84b44445554d09b4e4be9432365144f83293ab693328213a5b91e0ac1a8a50b68b61fcaf84f14a1042a8909122bc4b95a26241c8987515e46c3086914a3245d065192224850578a18ca2424b96239c4294113a1ac1fcad08e13a25c7709d29423c5297e15e41c4b8a52d24ccc9236388a184997e2bc4389f0891741fc4714342c938c916eab84e9290522248e8352b21242c99d2e244434898ada1c457939314bb04cce72ac910ab0ab44c5790f13e0ecb986b13646c209371d217c7b)
(k 9 36 0x11e4443191935e314cf2b62a44e85d14a2225149493e1c4438971322bc4447b1d2554b39370c726c9c8b72461471769c92f27a48ca291b2162222c44391b2a618c9ea7655c9686289ea02819670429362bd5541c8f852d134ac26c19e1a56541c548b113e2ca3f85b23e2fc93957206a1811e818c517e29a9e835a76274ad9564ac8d92316e4a4a391f28625d730cf43c13655840d1326e42c5b89b9733a4ad889a56226a191b0ab2ec2ec230ab0fe4b4818bb18c5153106316e2a48c87f15e5150f23e678989112722dc8793e48d330811312a4468c918a2ec4b89f15e2dc4d8c713a5bc11e67a8a4a48592b2464e4749260ab0fe49caf8c50ee29a4cc6495e2fca2a264b40ad3b08529e8d889aae1568c8478a991b15a5fa060bf46d2b0a90fc40c2fc4d92618c648a950c2ac89a1623626cb10850498562bc8f0b65d82ec8f4bc2fc2b4bb47c141286644b9902194588e92721262ca998651d216c7926c4f8871521fc2561fd332ac4ad530860b650c95a461365d847aae15653c2f8d21261265597e29e5791f2dcf708392b2ac2ac7b28a274ad96f25250c1624c88195a222578f70ad4a425c888af1622e89ca5e20e64a26156136568c546c2044e8ab2760ac9f0948b6a26224b78f726c5792f2766385791148c46c41c9b1565f8818b10e24e456841cc523289862a4e0ab4c41593e224aa94323631c91a6618e8f89089595a214639292724ec448c90a2a568d856a5e15a8f84aa6626647c4d84328a3b87b2ece7))))
(br 48
(br 101
(k 8 26 0x927b9520493ccbb0ea1364493b08d9524a4a514d44c8883dcb75bc24cd30f721c10254a1611e81852a0e2ea2622dc3a84d2ea4847120e23ca09892225344398e1527480c66386b126529130ae1dc26c8f12121c818d31d24286d0c72441025b9290b75c4889321522544d8990c71e6479030ee2ecaf08917e9b8988a29e61942f86b0965c43a87b21615c2c8872321c426511202484448a931410e5d82eca5126638770da4cc9b8911524a4878c513223ce710308f16c7391b11a0da218872d641c2f85f98e4844841ee40a66628244a5404245111312dc41d2309e894a627b89117e17c369112427986389117e4988590734c18a348992bcab)
(br 105
(k 7 25 0x4c88d3148d92f1d21362649d29e51c2e87925a1c4548892862ec2ec5792a6784e9e624c33cbf10f24254cb394311a1ac839370fe2645787b2225b84d8bf29420e9e855a022244c85ba1615e6290e17e33c5b8ab21644c42a520af4c4b891b2aa4a43c8910af1fc4984725e50c5d87110e2dcb1)
(br 121
(k 9 27 0x5886523642cb720610a5587f05889696e1dc9b13a2da558850851942fd5712121c55426c3b9625797611e8f85d89889897e558990e26284782d8bb1745485d9561362385da423585d88123e2ad1d09896e25a478871522e2579332ae1fc7481fd4f23a514999560ee959430af44c4c89123e7b85f85d8f7382594578692dc4380d49b956515a92da5543885f9921529689112d2648591f50404f1e46490711a15c4e8bf10e3a49b11e136578991222a43f90b18c2dcb12661aca58910fe17e4ea8a43c3b85dafa2645296d1d213a5784685b936558578bf0d62648e8e944c54896a1611e8f856cbb17e21ca390b1d28d9261762344289b15e42c9b89d1322c47b14525a294a191b21e49c858a91ee3144c89123a4489092729e4acce9653024dca095b05d97e17e5585595e2449ba6215e8e82e8813142ca62a2215641c57a6647ce709b2ca1367392d10e47c4e83a49d2fc234958bf2bc858a6952162208a18b21764484784790a5287488126529)
(k 8 32 0x8515606c449362eca788f18c4c819a6610a8599e19e21889aae18a91863a762265f883a3e11e59c8c91313247ca185d0fe818558c72162dc8788717e9781652dd1b1562ec8988f33c930559570fe3142f96e23c6394304990a0944689d15f31c9b18a988431521b4488892ae1a44c828a4d9262152b1d2042a6256c9b18a136959568d8958ee10f1621a4748a919e3144490146c3f93d0ee464919574cc4cc9195e17e9d855a5e252294548c90fe2444491927655c628b125e31c8da1647c4c513026c5f87915298a3607e748af13244d033dc2328192d23e4ac5b8c0a0e4845c498a2648ca0a2209123c388889361ec25e2fc38a06628c70aea2289824cbb5344484cca517409e8d95218e174529322262ca8895e23248499a0e1272324d88da0e2bd2305d9112944e85f27a44c478c513213654a8608f444999210ba2bc4d907256136389712524ec26d1b24650c194bb2c4e7))))
(br 68
(k 5 15 0x2522bc9c9a647cb10b123c6384b1962e2568a510a27440919)
(br 76
(k 8 25 0x488b12224bd131134ec4bc9f10e2825b85b8cf42caa91f0e70c71ce4ec969730962dcab41c1fc4445899ea18638c6222504588e710e4ac8f85948c4449509582795631cf725e41d1b0cf1ce4b8388899552661ec4692326c5b8592bc1ce4442acb1232164748811220ab1fd0727e8992d2821ee8d91e17127a48c9491926d0f0cf2223021c4c51d250c8f89b1072c4aa9450cf46d0316e589552da4f4a294110a40c879711910e29684995e1563145104d96e2089b92e16e4f8a09d22863144da22252444590c511b2c51d0711ec62c913cc29a628ae31416d290c621c4986d156589191521442ac811d21e6a08469221642bc7112e20e4e90b12a2944f4b734c2dc4887107615c8789f10e23c6389e95a26631caf0411391c4c50911264dd1f0a92045043a91323a105290c5444cb)
(k 9 23 0x16e127204ad12d3a4ab23e44c85875093102152818b708f2c48587533c2ac5b91a1e42acc911331c4853d2522748f11112e2724a4969e6588c92021048c90b08d1627b883a56107274c709339cbb0b10ad24c71071152234558410b11dc3d847a0e1ac9492b08f3a42a4cf18e4dcaf1a60ee2064786d21e1e4888b123e21c838b709321e798204ab39c24c4e85591a5784998e102274bb314204569290e23245891f0ee42c46cbb0f234c6394a09d34c24cb711a314202748c50b723631c739811265a41a93a5586d0a51a6234af0e915e0d4348710ba4a43c89704d18a47952126156468c710e1d4838c51a633c5b9111ec2943dc97236234948c519e1744f4c915e2acbb16d13a3dc809111761a4ce99518d262b2971081262ae92d15e25c5495a5f82fcab2ca5b9211ce16e5285ba226443287397611a389024049c823c889732025b87f1112fc46852a0626273839ca510a3885d99e272628f20a51e44688222241c818e72166480e2799ce34c8095216e2a45d94d2221d474a5a0e22a4af03f8998b6408878da40c44cbb0bb4844b81998e18e2ac739190928393915e404208328e25686785d881a8644c989ce1a68790b1333dc4985688e11e0fe738f73cc0e27995e0da444c511b043c2db5e60c7b92b1e45146d3cc4b8cf15e42cb70409ce559624d82182dd0f15621e4b8558b6234a90c531c3b84d9760f22a86d0ab214314870790da2ecbf0a92bc0f616cbf16e1dc2f91f08121c31c6c4bb25c888499d24dc47813c812ac5785787b97e2ac4085b2165494a1d426c5584926e47c859030ee31c2d85d94a25c579012b4cb)))))))
(br 83
(br 123
(br 128
(k 8 24 0x2145689d14a49c7915a26c5f8af4a4838e913e4ec2750304e96e30808cb70ca2745d8e90ee4ec8189717e12c36a36166499370b71964784f95331c21e6588926e2744187715e2fc9d89b206548598cb2444641e4ad0ea1ecb094509354cab86314325a8388711940c6288d119262549390654ec9588c8a1abe21c9b9392625b49d8659524bc4bcc511a8d88f93a0f255ca797b0fe1443089d27a564a296e6d88f87f0da18c3b87b20e25caf95910e2bc9b9032764149390f1665888c93d0c6514b09312762342493918a1ec5b9291d249cab)
(k 9 32 0x2323141a92f16623447855a4e1567484ca161121d83115a19417e83840cdb32c878819ce47c27d0b0b317142c3f88d31c5150513a0991712ad3d2f26943a897b1a286b78568e94dc5f56d0aca5a40cbe90f23e4ac4c8ad2e25d4b195731ac08c8a921962ccb592f23e50c7496f11e27ca98c915939c5faa21ce42c9713a2a231c264ab514196a2a362364bd054649104c841cc71742acad0ab4f441d5113e39c648b324430814cab4dc2649d25e2367487b0929a81d4ab15a1952904684990a4b4ab0523144a8310761942e8a50822b47496e0e92643a88914343d0b26a4742164ca5e1fc5783b11654c3289d2562165d88310b2cc4a86598a10b2ec959922a44ecbf0cb21c1e423c9913a2ec838e91924d4b720606391b26535252236b3885a7a414274b707947446ca906b2bc274b31190a94a48f08f324db0c514a1264296f1d22744a91d23609531449a5e2cc4783b17e558c213218ac24e42b4559590f627c9989a91b25e8c92909147427d0f0832dc15a48a0a1b6b089994f16e4a45d8a53a42365b84a88d32c5d8a99264dc6d92b24e47c2dd1d0e740c294e90db27c31d3b093196828a794312618443d4513e6c46da5e0db4ccad09f15a488f24e425e39c5b89b272564792a627c5d8db24e09f1e48189794a15a6d8650ea24d19156ae84e92f0f22dc4a92b23a2349d88da0643c9c9929886d95925e5244389b26a4c44c4ab13124c36d3308f9329d85ba5620e8e92920a39c42d0f042cb7174829662bcb1))
(br 115
(k 8 28 0x8941cdb10e4fc678931365c49d84ea0a4e43292b25a11f2ec7923a4c49b88f99651454847a1e24294843d1f2644449b96223215a1e48c8c94c49c8bf0a32a617c4389d10a1e4ae93518a1464d86128a25c4cd3b232475070995c4136588974144c4569961454849c97110a2b4438612ec2865d8bf12126c5884d92128c11e99a7226414c3c89912a8f84ea320a34cccb18a88843d31092162519528d84b84ca3655888846cb117e2e86d95a2749f87f11b32c4c88511b2ac465450b12a241c3f8cb23c910cf26223c5f84720a26c9b848a322369589d1562bc46cbb1313142750f1534cc5153d09d26e97898a3a26e1564c8ad11e4ac989351922c55106b19e14c2e8a30f61843c95b092274a185713651c2c48f14746c468af17e13a5d82e91b324544c544503)
(br 109
(br 131
(k 9 30 0x464464910a61fc47c890a198e4c8ac91e222649451494bc3256112754458ca29652dc514a908f8f2628449051514645492d222314658c20c720ca894712e4bca292d2ae2ec9d88f8c90c716c9391b16557ca2a8612720d0b0532e666cc512d34c236a190b16f444a9ac613a5148da0623624e465034dd4f0c2a061d49689120220c8d93b23a4841fcb1256324ab13d2425b4a492d12a40c574872b2242a28a7a7626495aaa2e62064191f25625c47d3f2de23e8d89fabe04601ea7ac60a657c81b160354fc9b082a862866791f236938a289731414c214c725a32c2b87711e9b84d48c9052be4dd272025dc9792d27618c8e92b2422c46489b1065588c9473024ac8d90b2024dc3c9490b14b48892111258c4d89134d6b08caba4f49c863a5a4d4515270bda4e4e896a4213a95862903474106969110ae1dc938d31968584150111e32cb7a3621625a90aaa2064649695525646c4d93b12d23640c4199e2368e87f28c23c3b9032b24ac9e92d12b4448591d59446cb792b2e655ca78639062749f91d24e40ca8a3e24e54c8d92d23a324ab61c2651f0f632c4286b0b22fea495927a638b72aa1462455120a40c2452d0ab324a38309763a216c4e91111e2149686523e5688f90b12450c888852b25549e89aaa2b08488cb4745bc23c61192554ac88eaa2448638a1a3e9083088f0f640c2d8a331432c5b83125a324a91370914b43092140419418d0315631442d1f1520a423cc911a11e3f8972c579)
(k 9 33 0x9b8698970fe25a51a5216e8f82cd5726e9382dc4c93a324328b12ba88828d1f4841954519624c58c8c8ad0ee5dc2452d2b22b28898b13d5b4225210a347c4452731c96abe9b9532e62a4a4af2274c68b12ca26e6293913f61cab96f2761374fd2710b4bc4658513725a4e441a9e28e28d2b1194a44a5310a328e4dc54a0226e4fca792f12699863ad61454bc49862a2216e9b88716247820cc52664c4234c714a24c598419761266483c96e2a4224a18a9132324470b7132245271554842e6459620b323c49a5e8f8a39334742a42a53b13117cd991925a67c0ed7708549c4384b8d65144dd6315f54c264472d60f611c9315f53c4dd3307b1464b4630ee0ee1ac42933093404ab11107e5985194529e2ad2b0910d60634cc790da0eea292114624c5488934ccf46c5788f8b091b33c46c9906542c4293d20a2a2244678ab27a1fd1911b51449c9b8f624e47c5711b26218c4d9592761fc8888f28c42c26d1123e4148087f2745151d14523e5d89b9922325784dd1f32d03))
(br 129
(k 8 25 0xa525e33c9391f10622ca98a315e404988938ab10e1245786d2c4294890c5274244658931d2295450cf1263c84e86595611c5188b0fe2bc4d91f26e5686787910643c3f8e926e2bc9d91f146598458b31d241c97858a021e44495b28e47c5181e4cf11c9ba3612628c1d4ab2fc0ba2d9372762fc4389913a1fc419520a996211ccf10a162568659660e449859a36224245370c51965f8428cb2ac6504c99e50c4448f0fe19e87885a5e0e45293d10f3a444858952236a389310f1d24bca890111e4c41c911061214c510f25e42ccb10119e5f832c8719e579a61d21a65297615646cc9)
(br 131
(k 8 28 0x8b05d0631554b50b27610a244ab25e47cc709b10c0a69982195646c4491d10e47ccb13904dd0b4b4878c51524e4cf266554a30c515aa88638cb11a9085597e15342c4e8b1a361569994310e3a45f94a12d28e4f4a493b1ec3b9392aa10c7495117e47cc90a32c44784cccf14a3245f8871332ad2b0cb10a1fc32c5307f42cb715e28632c8295b0a51969d8a328e15c3251b10e4ac478b71564ccbb0ab19e418fe4c96e53c529810ae43ca392f06b33c4a832cb296e4e4a4ac2514328bf2022aa32c7924210b2224cc9594732c3b88525e2a4a992222422225a5584d16e3595329e4bc329620311ac9d12d3a432c359760359324b44186d0ca22cb711b174908911122343a8b12924bd430b707944455889242244a491e2222225584b13d42c264cf28a4e4444e9242404588a931454c3a4cf2bcd3)
(k 9 32 0x998e928a1d26389f2ae6248886b0b18ea1263d8b190a2c651c4716513428d1d1632241586292d2424dc9a93f2220d62424d90a67c5985731612c988518ea278a992b27e5749b90e1261d24c43a89e1b88889b0f64b8518890a324d1f15718e3b844895946b684c56534e2dc4c95751421c59a768d8af09912644474824c9d98a18c8c9012624844494f0768d89d14a27c2c4b30851941264b49923c28c59a8605310e2bcbf87f28624c358a33a48d97e0ca4a46299615d28e8889499610e8d8a788f2a4969211652c4264b19265b84cc94a562229d89da862224d86b09310a4c44dc9916e8d8d388913ea28244bf25e28c3186b236236438ac966252579110af2645b8933a4cf34c5542369686526a4a5370fe4842228792d4642768ca5e1d29e88910f20a4f4a29292aa3152b10f1462b64d4908e912e6ad2f1334644a53b2ca46d291322b4639691365b482951146604a29191a64bc9f96506b4b44cc9da360854ec4d12d2c53709693b2146493513b2cd43157286958749431874f44a8c90ee4ac5b51911b4bc5693f47c202a892f12b50c58d3f2ba47cac84aa3213e5853b2428899e0e947c46d65106166ab88da224bc33c6309750c4d88da665143150f15a1fd4f0b724c4649b8610b327c958e916e2aca797120a286145290c755443d3d2b2092548a1a8a0f232824c4d93b2be27c298f21d4598c515a2341e4d309221c368568fe18e2c85b9d228c4b8ab40443c264498ab1191fc4689d93e13eb589ea3e638872444a48096b12e4dc998a311a23e568592242ad510c70b23a446a4265a1616634ca18971465448883c9d247c648831565d939))))))
(br 69
(br 167
(br 123
(k 9 30 0xe9154404c526a50c4784188f2041a4b71191028589c8e20ae584408b70be4042cc715441624684c92a132529290991d24384d8e21064083892e19e2cc4996e0be6583889916e2948c91e19211a1b97e13604a58912a28588712b42dc5988f156464a90839521dc1a5450bf4042a4810bf2b42dc5fa3e1d44048505f23e1a4839290ae0c83a91e1849d042cb711f2cc658bf1761d48086e24c4d85493a22442cad0c232a0a20c8091918a17c3b94926e11e578ad13620e558931ce2ccad91317e2524dccb0db4ec3a48991f4ac2c418cab40c2dd0b0e70af32c679071b62865b85ba162063cc6d90b4dd57071162404829074e45b08596e2a24089923e17c3a4af08f3242bc890f316e58840894976104808ab11e2c4ad074a3a47c8c88f2361e420cb70b750c2c4c50ab42d571b424c2bc4dd0315641cf309b36ca3893a862b441cb71432fc4ac9b9962629c955129272544ab98708e62c5fa3e1262c44c8631562fd131fc1562cca893d24e47c8991e21c8581749a96642c5594310547c968630e21624d84d9b644cf30db41c9d85991b28e54c9d90b2025548c91f1b64980fcb32262044d9d223e4c84499615633cbf0cb39c910db19e2ac5b8c927a3068c9351434b42b46508947c44c81031a329888d855a2633ce908ca36a08569220cb24cbb8871061d88fa760c24c51d0b72d633c9c96619617e49a0a564c7)
(br 115
(k 7 23 0x48c8f44423ccf1764f483883a4211c2fc8388f164a28cb18e18e8c84791223224e8893a2628e90505892123d130cb24c51467858a2623a839191034ac918918f32dc44c971072266584d89f2ec23caf089a4e638898af0be4c48c8b719633c9317e6289c858a422ec489412ca4c481aaa18e49c445530b752c958f320a41c9692347c3cc2ac47a722fcb893b23a31c988ad282196918bb16e2728f92129a4b529)
(k 9 37 0x4dd2719e444a597d2de5848d93b10e1667489f13618c95890a8651c2cd370b351449a164144780fe8896528e42c9e89b10b1dc2748510b63442d292dcb48931222564dca393127a4a48291f1524ec4987733c4e42551f09316e88a3626e415450c399e254499534b457c239452864f4bb3cc49c4451b126514548891924a44148f9662ed1d0db28a3a49394925a44447a320c5444a59292424b48c8858e90c62ec49d2b33c8289313e5588d84f99e0ec5588f26e8086d90b2ae47d23040911192254254bb13e314498478b12ac24c9908f1e647ca913d51c0ae5990e678d7a8611c4d8e915a4dd0304792b2324052719e4b4ab9212525789188f88f20652c9b92116657a2628646ca29492e654ca391f15a13c4985f1560464791326e2cc5792e2062bc799962265b4c18710fe2345789913614a1843a89311e658b6a6e1946283b96e2e64dd4109d24467889956564c70cf10342cd30ab0c70c52ac9f11e2bc8293b2061c44389923e13a31414cab2962bc389e62363cc4c95310e52c6284c89d40c5799e1562bc4186310e5b49e8a51d22b4918939e6548678515273a44b8c71962225d91b2c2196215210e927450c4852340431c658770a6118af2dc32c4090124e25c8f88f2a62bc4f08098e33c910bb22227c5b88f93923a2dcf3136314314ab1574dc2393b24625c4391315e55447c4f2c424e9a94523625c9193b42c1523289719626c4c94b14a1765684f96215a2951b13a634a282b88f244194809561760fe58896a4247c08c6d1452645281f8772b427ca292213e2d8cb5b42da408690fe2346288f96e2ac33c991226389391f31e46cb197728648c2ec418a915a1dc559e64144dd3b12321c4150b10b25c1fccb55cdb10311e4e4548678bb4b4908910b72c440cc512e32c859a683824511126174bb92919211c4b94727231c568b71d24dcbf)))
(br 181
(br 143
(k 8 28 0x2ae3dc4996315e1dcf313e28c3cc484b739c39d2b24626e8988314113a2829b93b22259889a961ce5f891a3226e58c3dd4b32c2dd011014b436d030579113cc3b8b71ce67826e938972965b825d3733c8990342c42c42c919732dc6584f91228c42c8992e05732caf13150444ce92964b444d0112733c958bf23256d2908f2a636cab8912da48c3b8bf1ce4746790309627c6593b15e4b50708f057aae798599ee3a4569411ce4ac5f8651262ec51d0119e56c5ba721222dc518bf10548423847a3240433d0b0cf2cc9d841a0e19e2fc51a060ee2ec5b88f36c445390bf44c2ee489ee8d83f87111a49c33a569b6176628b72464b449d0107742c2dccf13b3dc598ab8f72bcc7)
(br 103
(k 8 24 0x8189f16225649cab15e58c9d88317708f49cb30af51c3dc990e926c40c8c94611923d0507b9472628d8a34e424c5796e0e746cf327a24ea18bfa421e62fcd31b6286858a5a8a1b45b95746c16658a4e21498929316414445192c62224c49492d232a493b0f336c42cc724216228c9e95b12a5cc9d8f713e31c8c95339c558444f310a5ec4f9292a64048c8ab18e2cc6d8d323c13939d1b2fc57a6e13e5244892d2222644e88f12725a2da8895b09d4ac26cd311113a859492a62c68d96213e9d85d89f4645dc4792d24254c41862a4e558224bb1642225d93b3a417646c3f20613d49c6991e4843f92b081152234712fc58c9d98e1523a438961162484b70e92bd07)
(k 9 29 0x9382b4c744c9190305b9024b4888510ea224234bb1321365289116227656a0e032a8a2ecc5162224888ad39c0c744d7f2b63dcaf86d9e60d6b192314632d370c707991336c5d93620265ade0db31c4dc5b9ee9486389388515a838a32224645b9310ea4e87389498e3cc518cb20c2a4418e915a106989562362a5070d2a285d956244a0939252484ab93123216e9b84d9b61568989ba221ee818a30899563dc8c8712ee1ac4489d28e26c918c716e738558f72024b4b99772320dc5b8bb206bf84d89196e5a4489211064449b9570e7122559432064a451ab613644ccb23c3cc31d232065992b0568c51b62cc85a26404a49031962ae15f49cdb080a22639491962dc2ace741c39ca28ab1e695823d270c527a48c8589f3cc658b320640494b1e21632c9c949063a2673a6e26e518898931662febb8c71b627c32c9b10342c23ca18b749cf71fc18a226799ce1ec8c93b1d24ac5b89b92d25631ca31661e6658db0b31b6808838959568187b92619628e839760f344c9b9011b6484ad92d08f465292bc8193e58c9892122626c5793716654c8d823c910ea3145d89193a5582e9ce13a41c8d2561ce3888392d206a18738e92429c82ece74442322a4e92065dc958712864e473a7a0811fc88855232404388791521ac44943166174ad1461d21eeab87395a4446292620a39cb189b0ee4849b8a30a346cb711b1464445b90751c1025b8e94a42ec41ce728640ccb2fc1072dc8f12d2fca493b0bf40c5892912642cd3)))
(br 160
(k 9 27 0x8f8c710b2dcdb14356446d6311f5cc31d530db24c9d92306d89f47cbb09b1fc2168f8ee2622ec8f28a2ca95841ab614313224c748bb2a68f9111364ad031372ac42c5b95514a4a45689711e2448d8470ba48cb315e2066588f97e2862069b9a623e1612ec4faa24849a96e244548b32522ca8288f8b74c4a489ba7a9392d09f40c47c8188e2ac47c9495e01b2749b91f25295885a8a15223e5b88f1228d89b91f1923a4578954e427c9ba462064a4cb3cc27431cbb1e62366788f2ae2569b85d9961266d895a52232a288891b52c1328fa721769688faaa2229085fa762524448fa461450a946d192b24c4499211232047987117e2ec5798a10225667a062329e9ce2860bf48c9315e5249d8aba5a2462fc85a061d2638818e947c42d4d0c71664650512912b464a295925a204cb0a911f55cac93b0b61b4639450a21d230a0219642c648c717e488678a5192204204649763144c8ab0992dc4b44c95220a9d82a537286858548ab1b62dc184e940417e478b319e3a442a4e1562446d46c0e28d91f4e4f7)
(br 144
(k 0 0 0x0)
(br 174
(br 143
(k 8 21 0x414938b710b1b625c7b9b642c59af62d9110b746c55ccf0cb0f716d191871194a4bb0b756c48c8997e22216d0713d09f4c49381b99e26289a0620e46c5f9221ee2fc4f8772222dc8596327225c5d95127649d6f0cb15b49ce71131ee39ca99191232fc9b84fa1641c4dccb0b340c7f13939ca8ac652c9e883a5a2dc98943166236464db0cf42c36c67a061ce41ca590b4ec39d131572063b8839e626e3f9462da4a440d37276b484e8889572ec519690ca1b68988d922126a58c525a33c4490b12d2520c29a94918a55c9891922611a4887f604598988ad1662dca19073dc1b62dcad18a8088993b3a4c7)
(k 9 26 0x1e4bb2946d9451d23cc468991923141dc41cad07744cab0e72c431c1dcb12cc698ab3dc5d8c92962c4294c713939c4052d0e74445bd271661ce29a8396e24e69844c888b6798b7863a024a44d9130c62acc69111ce2a40dccb1e68d87b8968b6818888a389197639cc72a22a4598b11e634c81abe1e64b5690ab1624885d85d98e2cc818489562dc69afe478648b1156156638b316e5184d45d95939c6594910e24c7490716e404888d30899195fca39b618e2dd4320a2068583dc55a2631c808db16656c829491d22dc858d34a491840c65a0e24e888939034644e5530ee196898d310739c44c939234c44e4a4a521ee85abe0e744ca18db11941c445010e7514a489319616e5188991120250d310cb1e6948b314934c49d0b5bc7f10113b44c3a5311232ec818819e6544414808a323c3dc89962444488898ad16240c4892d2922ec5b911232738d311332c2ec31d0b1ee2022dc40a6e28eb08a90c728c5585498a202a289141c9f10712d2ac32d311391a45b856a324143dd030ea13e4483dcad1d210265aa22062dc610e90d432c8d9222066485b8e21ce31d1111324624cd32fc1764dc244db2a6838bf1a624c5989a92d3dc54ca393b25a50d0311928e4eca304c8c513e4f493a3240424ce9514988889ce13e4b49a93126e7988193541441c808b316241498a72232948324bf1762144084086e4445b8b104489939c9b157146478839432c60643089b15249c1309b08141c808930ee6389893b25249c0c9113225958d13718e26c7904497e488ab89313a464888a9146244b346ccf))
(k 8 19 0x41cb710b4a420e40a3a16e8281fd1d32c2050311220e56844c8112923c31d2d1465248ea362ca5448e8e208f55c9d8e71a640c8988915131431ccb13e8c84f8478812365b8c72268f88d91f2ae3a49491327a2a48c94964432c2b4c72444d48e8a91261ee6381ea524b4af0a894a39c33c5d1a624c8989d05d0ea2751b10b27c8185589f126628cb44433c44d1d222236859295c4cf33d2d2a65143193d0da2368e9352aa4144983cd573065b84e9a61ce89889a5242c4a48d89114642c1288906a1b4db08f2acb1))))))
(br 76
(br 167
(br 85
(k 8 25 0xfe5b8c713e50431c9b05924424c5f15225c504af11a047102b392a20a4642c87f0420c49189711a15e3a9111224782c93a08f1d4b110308321403c288831e640c7707a2e6c28251dc9e8b71e64bc2f92320610c949130fe4e87507f24c1dc5b03f88a5488e91113e16c9c88d0b224c2f8690ea514950a920648c469112521d48f0a925cc509107f15e39c4f8972224cc6984724ebc841cf72dc6392316262c9589d18c26a7b89310734c1849b28a3cc1dc810be0ee1fcb712e07f1848f1220ee63847a522224e9d22de1fc5783092611e65847a22244638511623688187725246c204c71ee4f44b8b78624e434836922222128830824b42745106d2c4ad)
(k 9 28 0x7108f0932224e93d1121ee4b92910347cad1a618c2b44909143c4d41529690725e47c939b61b49581b45b4a48d89491b34c226479ee18c4448f92e24cb104d9624e49794119e4ac318679ee1624989739c26c9484d8e263846c799622b811e25c3c98a0ae388932520ec468912a418cc732c224a509d0ae11925a40d2f27a5848f29a0da0753908f0c42747b8b10d44a44119e1e640ce918e2b409c9b6998f30db4d51312f48c9686da4e25a878ad0798b634c9b0d34ac8e8e21121dc5109b41c1841c4f732c33c4bd0550436c24cb14443dc4b4db23a15c2751116411e6587b8b128e4648791136c3b90720631d1f2bc022948678549261fc41ccb07131c3186587499e4d8a8a7a5686592e152968d3093474529022828590f18a7b8690ee41424cd319e20eb98b109b4443cd570f348c4a43b15e39c21694a7a1d218a3dd070564bc8f08f46443c464f71e68d82044789f0ee43cf32368f86291b1ce9b8568a193d23241c7391e4e82a50f04289e7b89708110c1d87f19e2224e8d310722243c830f750441d0505b42c4dd5711121e414949194ac42c83a3609513a4cc7f1331067b8af23641c3b96f47cdb04f0a0830b067b9230862741d92d11b33cdb0634cc3f9571263a4c71290c50a64148ca6e23c30294a3e4bc6393925a20a504e704a53742d5115e2524bcd30c746c18a8791d27a0e28c8c717320aa08b9a362325451f3dc2044cd6141c1fc31d3f16124c859370f22bc8d92d4444a43b32cb7))
(br 181
(br 87
(k 8 18 0x1563cc1a638a2643c34ccb0927b8cf0932dc1ee94a3a959ee8993724e4fc6d95626e9189a92d3cc610c584dace1dd3925e2dc4793d23a5885b8771462526593747c15617b4cc8f24e9c94925a0d68c90f39c32c7388907654c698cf26a47c28a0e0e9584585131ce48c9691f1615b4c70b69564fc9c92d18e4ec938a31a611e79a822821ee4a88f1a647c67a0608d1c43f8690ea2ac318930f62a2359410f3252478699d25c45893a20e1b6568cb18e4649389b11f23433cd312e19e5581dc8f2c511)
(k 9 31 0x4a43893923a4148c847a0641c25cf71062542a46110739c20d6113623ca91ce48c8f9a13225249e9712724148c94120628ccb25a1462889f122544888739190cb0931fc968a9093144f724e12944ccf0cf27c3dc9508c9111fc9183fa060fec283b8f64bc4f84309b16c39ca90e720c498690db23c1e83b85b11e4a8408ea25c5198a1063dc2892920a40c799231261a43a9130c625c3f93a1131192744d4cf10a6286292e26c25c8f15326626c829634fc314a90838cf296629770c610c4e9051364ecb1ade46c51810a3f99633c4652727244c8d9ee19e4152925a12e498d6558890136638f72ee4b50b23e6593b24e36c878832061dc4b88f2361364984987f2ac24e6390525247c2a5032321b68591b21e1567b8559e60fe4887111e24c9d1370ab44c5749ea324a48591f12e06b1364e49792d0a236ca491f23220c3d877216a88910f21c49ba2225287894a362260944889715663824c7108e49c9b9072161243c85907736c4f9290a231c20cab11e4e99e12e2043691256843c2a43f87723243ccf2465c451497314859410ab28c4887112720c9688914a6982b86d055a222a4968a321e3cc23c5586d2a64d94508315628d3914726a9e84da8613e8592933c9183f92606b2ac478970b64dc46d0f12f4f4968859ee2229c8890ab4a4498a312926cdb12955421e2b8ab09b41c4184da522744dd550ab25ca19031266981ac4486d2da20c9f07728c2a45725625c7389347cb112910f04da1e274a0a0a4e4978694ac4792d0cb13636c91a6e67c9e86d85047f13e4bc3b9372466590b2368c860d6141c4ac7b97113e2a2ab90a1410dc4789d30655ce7065a5e1367b94713e47423a40a1e2529b87ba3613625665a0e2fe4dc8d87720e26c96a3223613a8c9ceb18478f723231ca090710b28c6d8a09968f88391d20a43c73919272216b091b0c61567b8739364b442cc710b3a44b4d349cb7))
(br 153
(br 137
(k 8 27 0x39c7b99e1e42e86b1364ec318890e21568585488f1ce224cb0f727c32ca50e749c8f91b0749352ac2c9472f62ce8589f08350caa87111247c4798e112152659b606787642c7f1290ea658b626a32c8c8568cf26a5595520a4748f94526e818102b095a8781fccb28c23e6588f9b607e6788c95a27a474949ce26a8388eade28e1ac569191364d465a220e24d4a90e70715449a883a222ac94a725784489d20e50c8788112242cd304bc7f10727d110838cf2ac9d14624c8d91f21e2ae6385d26a3dc3c8478e251cc5067a2226c4189d28e2240ab5351164436d3508928c50cb793527642c6d937112bc81acab34c4dd550ab4f434d050cf47412f22455935136578cf276948879035141ce578ab24c8d84d8833dcb1)
(br 147
(k 7 18 0x1e65b9b62bc819732323a436d432b641c3cc8310333c33c5702c50333c8f08f08f2bc628a90af2948e90511142c9d9a626e15a5795b4a443c2acc515250cb995b162224b792f19e2bc9488791e48ce712309b36cc709b93e1fc819393160ec2b88f15e31d1f)
(k 9 28 0x8f2364bc3b96e16e9b8a8a0e2744f8db1a633ca484b58b2ac19ec5a0624446d7111b0be5888c9ce16e27283a4605b91e524488e719ec589f2562048189314a6cc6da1e0fe3dc33c9325a0a09ee658e711933c2c51b17c25e5b9a61568188393e23226e5b92f1d241d0f14131641c91865ae236ca48e719e40c9b8a089d2ac4a4812a22c44f8910dd7703c90718a0931b4b88c25b86595224458854a5a196818a526c41c185192924b426c3fa82244c70798d318a9b95106b2ac2ad2b0b721e88826d0f20432d050a347c32c4090531c4f49589b40c55c578c516e73a3a2b41052dc8590712236c5287b1266587725625a2745292934c274b10638f72e257ca89410b65b88594333c4f87ba6e2241d84fc9319e5588590f252798878f720e1023c955314252568c52a433cd30ab2c49b0771262146592314a554838630d620c798db15639c97a3618e24449a3e13641c8d91f07648c8788398e36c658ab19e5187b8b718a27c204a91072740fe2395616e8d82dd0f2be7982388396e2ac4e8891b6978658f347c31c444ad106314518ab23e6787b8638b742c274f30db46c2dd0f14618e628ab59436c6789d1565886390718a2c47b1fc879112aa414ab87b1e646ca188126e2745883f25e1566791f20e156358c51123083b89b93e698960839025692322212650c204cb2365b88790739c504a311b2c44e86793e20e1d8a192d0ea274449050c6554a487b19e43c2dd071432b4738e913e63832c7f23631cab063a362ac798a314a4a49186b1ee9b85bccb19e23679a3e2f86d86d8d61648892309b19669863a0e3ccaa91f1ce57ac604f996858f72922744a5230cb27e8d8b120647c798314770c616c818ab063464db12f15e498d311f33d3b)))
(br 188
(k 9 28 0x5c4b28cf12646c9695a2342e8678c7274910ea5844489f1a628c5c4af16941425a189412dc33c2bd191272dc2bc518b72c66d8cb28a15a55855a1624e47d1354412e4891b47446cc5092062a3a2544189b32242c4894123e388ad15515a42c4d91323e5051b09d46415e3891e28a8292d156124469524a4196474679435848288f1ce6841ce628cb11e224678ad41caa8abb222da8f8a288fa4ea0843d1d26ab4828d0f27650c479911ce46c8f9454a4286b096f10628c738a1a1e6448e91f31c2526592723e8992d08ea6e2dd352824ec4788323a1dc51a3e5142dd0712a4b44b8a510a1365485b93a1524a42dd1b3143a8968a91d20ec499032ac1642ac1ba3627e8e8a312a2248fa26c08369224082046d8592e21c4c70c7274bd9031e617426e3f99612a3685591e50c968818db19620e478629ce548839a643c8f8a6905151474949711e64d432d412bc2ae9e92d1ee42c8d89d09b06a46529041a16a087ba0a4d420d1f1412ca50c4651f0f754443cd349cb702b86da52274798a8a0a23ac286598e16432d7104a5792d28646c4091218e4d48792723e4b49118431a41c6994349ca389323e15aa888d98e15665839d2720e3cc859693025b840c79956a484fd3524e0c25ba321564648194729224c658a48cf4dc6391f4741ce55a5a13747c33d072bc524a692d23e4785b8e70cf2bca30c620e33c368912c242cb78af18e28c1296d29646c0c262a6a51c8f95d28689832d0b1a61d46389d15e52a221e611126e67a4e5144dd1d0ab46c46d3525255482888855a3a4fc7b96d15e1568d8f320a4a4aba261068f8559261060833cca31ee5b8899070898ae3b90315e0b69489f0c52ac4184f93a2dc499a62361062b4ab23e40c7b94742c4dc629031ee54427455a4e5542754530a4f42b52d11e22618529047a524489692926c28d0b36cb1)
(k 9 30 0x32d35246104a490513e28cb891925218417cc74ec94853314c5ac2102d085914c9a91911a294818690827486da922169e8b790349c232628e908227c2c8a228a739712465592d32209b31c3b90528e47c91272045314710cf44444824c6d8ab10f23285971274659a12aa4e4968489354f44f48cac23dc022ac24e9551d216535204444b2b1a09bb0223d614a4094892b45848c8cb0e26984e4cf0894a436d490a34b443cd314940c8589493a41433ca191f444b11110e744c8593b2461626d92d11913512226e4e95a21474a0613b5ed4b1291624b881a3e12626e7388527647c83a7e26a1624a44290b36cc690525a464888ad27c1569794713e4e4968912864ec9193f1ce4448f99615632ca308c99e49cd307f25252aa2107584604d092d444b49392ca1272759116331408c2056309ea88b08e91ce47d3710b34c4455716113732d4512d25246c4e88f2725557104dd0f216389a92c4232b89512c29e96e25231cad92b07f32c18e8f96e13a5187515626cb1846ce924e4acb38f30cb47c9d9393dc23273863a3647c479693023dc9483faba2366589395228c9d873ada554c525a09b49c26d1b23228c5b91f1522bc1a52915d3dc9699e1373dd3d1192da2868d93d2524d4aa93b25a24e79a4615b46c639232ca53439d5726a4ec9c92f11b49c2a5372ce4b479955514222799a615e32c8d9111a6554a189f11b0ad464cf23e28d0313d2c62a69b86292331c27cdb24e0932762442488724e4b46d89d3dd2b04995a3dd430ad40c5183b94a2521454ace910a24c49d9123631cc29550ab4649e8369361eea192d09747c5196e26e2764b4cf24e69a16a091d)))))
(br 153
(br 48
(br 91
(br 167
(k 8 29 0x1667b90f24657c9b9730bb60c2886920241c6d8431ce2bc24ca9274628cb0a920c274c904e8b617343ca924e196578c92b641c4d879976478af85746c36c5989b31c15e24c9494b25632c4a8b111a548850d21b44190b0fe69832c8d18a46c5d8c90e218c4d84d0ba31c2c43893a2c2528690da13a4289226224c478c71762344c47f2425444d8212221b4429560c5093274770221346587b9570ab1762545323c25a878bb2f24dc9e8c726c23cd309b18a4d448d5119647d070a912a3148303f91e2945920427424cab087a224d8479961e68f8a198a13612841c812524652d0b111a599010b11441064689d1021e4268712a465087ac21768884aa1631c948698cf1362ec5591e1768f87ba322c283885a421e66349492330a42c5797527a4645352128a1c49d135544e9)
(k 9 29 0x1292ee658b0a3239c6493d2a22045888ca6a594274589552566742c49b11a8286590126a748b0a0e2a21b641d010b30f2588f708f2952d079a5a1366592f1ce3b85984d9b624cc591f1061fc0cf2cc879471e4b28db07947c2544d9961968288c841a7e43ca915748cf705f39c14d2cca98812464b4f73a41527b95615b26c418cb24247c5292b1564143f8a93cc11126d0f10f3cc8293d2c40ab39d111d211cbd91920232cbb08792d2a62ac3f96f2ce57c9e87728e48c9baee3ccd3065a6e5bc948ab18e5789e92b15e2cc2385d18e4a49091f17b09b33c298d312b1fc9e873a8a8786991b404295190389520932743d85f136144628f20fe5288f96210a2a846d9d27e47c8d3dc4b4c41668787b2361fc6d8c7176294558238e90dc3151912932c464a91371d259c958f723421e579a615e8f89591f0ee484a891139c2142ac931112348f8961962c5054742bce91262ac7392f19e4648f93720e0af2ac952a42a4db0ab2cc2a49494a14a5d8528a946c194408f61026286d12d2224d8b0888961194528f20ca3882ec4d8ce8f21a48d15e63832c8898e19e3dc658c520441cbb23e0c6598710a2166468d31061fc348ab15e4284d99213126c368e723e1365d8d306d4dc5287f18a4a4579622161366d8839e646c9195725e15e9b91f08f9ee5985788609b41c7b8af1b642cc70f739c41cb29a64eac62ca2941ec3b93a2a40ba5949195141c9484f1ee18c4193118e478978f339c4d882a0217606c6992b1521fc2a8690baa182943baca23c91aae1ce8f8b30e72f63dc5787b20a4645489b1666d8535430a22a45797d34a4f4919013424148e9352324a47394543d27))
(br 87
(k 8 25 0x15c34d052626d8ab08d0fea791e0ee4d86d0891ac23cb31760a932c909230da3cc3592d4a43cc631060d30f73cc8f24c32cc71131b63145d8ab2624dc9586b1067383cca529a5448092d20a2a507054a0e6787522209b2222ec8f0da31423cab09d24c1ac23d1118a3d84da521e64444c49d20cb108394a428a08f320e27a9091d2ca4d410949222534690738f727a5548189b19e898f308f41c36cc726e20e558b99660d623c8332431c464948c733c9b89508d12a4d4ab0ab17635822a6208d4c4aa93d25a4d4a090126e5484989a98e34c9488f29e599030c732ce9)
(k 9 27 0x25a17611a2a4a789524e46421447a062741fcb1122559ce1072ecc90cb2944d90b1132328c91e1026285720a41c1dd0b08f12c2264794a4ecab32c388791120b093122650ca09025149488d28e15ccb2464d85593a17c648b13dc2ed1f1291532147490b24e26c8984183b1fc4e9231922c4b3036cb30c657c1b91e5bc9f87488111a5bcaf85704f2a48593527e17cab0bb41c2cd1f079156244748c92162a49d08f2c442c9b0e73cd1b0f302cc8f32ca389512226c3cc7b962166978948812142b87b9922de8889d0cb1ee2d9b649c7390743c12a558c50f2244548632622cc2ccdb34c0932cc911065844a8bb2524bc8f823229e88922599611262ec4e91e1312224e8770d21fc7908f1242624791a08f2ac810b30ab1fcc508d8ea1146288d1c417640c8f1ee4bc23c832c468ca90ab0f72cc26c4f0b11563b84d8fe1622cc8f1ce24c2cc73976234594a90f74bc7b07108e1762acb39052424d423c832c42ec8d11110a6984692a13a3243c8b247c2749a98a26a54a0e09b12d232838af9430f68597610c2ec5b09e11c3f91d0ab2cc324f70535112ac989192a25148e9490f251cc526a2342cca9034966544909492ca4b45d91124c8f88893143ce908f07b88f2a6589364a4b08549d239c2c50709b234348479261024183b8da2142c4bb17426c26e16c9894526c469572064ec7389b8ee236ba83bb52314b11d214426ca923e1629588895729220d610bb2542a4933cc1ec2f87f122254628930bb11a4d9126787b94f07f2ac8f855a5e10a6786793a19e2ad1107b1dc90846d0b20432c8308c9967387b8cf29a4849a8830fe26c888e2196196859761562ec6788313a648244cb36c4bc4e9121764784d8830ab44c8c90123e43c2e87111e2245998a091464a090121e47c908892227489a9210c51764d4908710ba888cb149244a1848a0254c9788f1121965292341cc7)))
(br 115
(k 8 26 0xbb02a91d444b725427cc50da36257c8504218a2e81798e1ee2dc498a32d2554968bc929282a18c8a6a568888320a32b4658a99761765585b9ee15662945206a885d8c71262dc710cf1e48108214108898ab48ad31a1e4813420943893d2521d4208511a4b881468995a5bc8d9071961043c8c718a448a8a7229e27c4784094632c9b8cea5244c214c727212a3494d0bb1c48d9194841267b87f13e4886391b11e64890941262444a792b15a41c558952bc0ca4991b15628c4f88d11e0cb11324cb49352b4558c5206408559222e2449072a42de5188f97611e5794328a48c444a797d36c51489a0614636c8183f95e1e479a6e0a344c97a520ee3151b0ab244b1)
(br 123
(k 8 31 0xab84b24e4dc2f89b0cf43c2cc4da5a21e358a090f1dc33c8f0fe27c55cb199d126859070ab0ad12a1dc74a164dc3f88f18a27c83aca15a4c45595f21626c838c544c23c989430ab2dc978e9166225510415240ee8d91323a588748a6a62504ab90525e2c447855a0e5784c4ab23624c599414e42cd2323e15610246c94a1e48c8394910b4dc46c8590721446d5723e7982165590a24c5b83896647c968691455045783c99220e9c88931c2e647c589492361dc428af13e49cb340425ea7979136488548b113e3148592d2823cd3b10b2be3cc9d95320e2447494b2464dc4da06129166152558ad09326cb726e1dc8f91b2263144284d98e25e48855a760d25788932c31c4089696e47c4489f23a202578c91562c44c4204cb20a55cca8989e61028e86596e40c938a7a3e2aca905ba1ea289ba461962dd0b08f15a32c6392226e9c8464ab26e57d1b0ab4ecdb)
(br 99
(k 7 24 0x20426c8f9432d213e8991b09f28c4093126c8886923e28c3b88f33c26c7f2b443cc510621e578751261b664844cdb2ec44d390510db274569391065584d9d215944444444a4213c6489f0aa1fc2ac690da24204f956a688f444b295520a429390e247ca492d0ab2bc26c7928a1128083c996838136808932a6274938d62b49791f0e21fc3b88910623c9108897319257c9c92d33c5787f2ae52c9b94f24647c5188f156244b3)
(k 9 31 0x49c5b25215e69812a6984b4bb204a993b1528393524627c418912ac2ad57055a0e55cc910740c0b14c52736c20e79a3e46c36d0f05ed072465791f236324879032523cd370af0ee2c45d89b23620c3f8ab2b44bca30af09d27c8196623e498445071b6859130dc852a63246283d9762225995728a4ec5487495e0c628a2f84e21e53c4451320a2b8ab49cbf87714608e164598d311a32444c989622a415a4e95e55c2cce904e9b63b8578ae4e450c3d8db1a6798599569b89314f2262c4568a1a1e28c831130a34dc8f0444bb1665cc54a4e50c43c4e95a24c5195340c1431fd372762ac8589320634c5da7e22243c79893a169788190f1134dd1f0ab2861b6598a30c624c47a360444812741083113627c2048d08211c28976222588a88b1314274408b113e28c629121625490f08f0472c5030b11d2578a19110d21dc588c515e3891f41ccf0839521e44890f2522529b91f23624ccb01a66789b1661ac4f93a4d48e84a8fe4c4af9534441566591a29e6d89495219e2a52d0909a632caf10748c41cc505d99e5682751132429e5498f2ca5cc3184d0d21b45686d93a1ec3588f16312c4d8a309d12a23c4f89b49c3a46d95e22283834c5993a4f4a992928a2a48399e19621640a5a3250f04689d0d24b4358ab1b617d37176ab81fd0b1a62bc4188f2c409e878cf24c274a985f11e62c5188317624d1f05bca7939534b596521657ca0a4e2969893505793a9595527a4141dd571262a69684099651441d230a9b864fc3b98b24624d1f105474948358549969b8969312522169b8d309b1a64e83ca4e2625786595347c26c9192d41d0f3ccb7)))))
(k 9 30 0x24e7b8a51a6314444c723648c26e858bb3cc36c8f12b2428289597939c3cc4988318a8f8498aba3647ca588d98e48cae8d325a2947b9454c44c48892323e55c368e740c2dc444cb18e1564787b1032948286d0ba5f91936c9d92d24e26c4b50b0ae48c404464f727a4bc9a92731c3dc770b333c32d430cf47c2e8711231b64783493a2162cd1108c91e2d90506588c90a5586590e2744989b23e36d030a50cb5d48897e15633c3193f28e49c6d87f11f42c47ccb10b4f4829e619e42c559a60a53dc2acc7206739222bc5d42fc5b92947c3dc9385b23e4ed0b11f33c244d3096a3e5785f9ce11e55c5fa0a0cb42d4504a8921c49b82dd752744fd451a60e28186508a2ea2e9294643dc4a48caae40c79ac20b355c23ccf965102514d08e72443dd050cb2762fc3b8e727e24c9491f0ac55d0b0f73cc55d6102617e3dc67a0609462a365485b90b09b11e2cc798ab0da888639222fc4647f0bb10a5288895e0a54643b8bf0b723c799ee1362ec2fd1915e29503085ac21228c88f2a447c479114b439c5b94329a9e9920cf13a859370811fc32d2325a2168d865a322325485da3e12f42c96926165274bf0f340c1e65d99218a47c8d95728a4f49092d2522a48c91e1312a6798ab2bc33c8186d17619e4a89d15e8082bd5712a4b48091f0693cc1fd9f04a40c55cc091a2ba5d89b02488a2347104aa322ac8192d2025844d8b625a1c48587f202a28275031262dc8f92920427447992192369ee2323246291f31ce9)))))))
(br 87
(br 137
(br 113
(br 90
(k 8 22 0x9d2964e4528c70932643386909927c488a10691266c84e4930ee3083392e1329382645295626cac84a9464ec2e88328e31c479a618e2ca47847a4a318bf03fa0218491921262156488950ce26ca388f12e22c50996196568508339260ea3b9250c24c4228970d2112658bd13e18c24c9116220c2e84995a07f2ac1fc449a625c8c9011261a448932678839572a214a6589109326c5e86304797a9389399e0ea4d43689b51c26c5f92e0b248447a327981fccb0994644d9252423ccab831c9949c27cad17e2c4db)
(br 146
(k 8 22 0x9f24651cbd1b61b6558558aa9b65a45197e08a2acd308731c5aca397d08a678584a93642f51906788513e9883f0b2234368751126284f8894d423c518cb19e1c44293108a36d210db2741b24649110a315110f312f0f331488a624f4939352d24743cd2b146114184d30a9916ca85e8ab0c524e21c8b2562a49a86710734c448cf0d6ac8799b61a62a4912c4114604bd112244ad27cf32f49786b0c6162478ab1314d43ccbf08334c1c447a22262314a385512e1744f8591311c48d09f1564d4a30c52141749393f222156699332d227c91048a222466293a24e55cdb0891b663822ca9122234cb06393e2f4ad0b10b1314658db2221a48f93115a274389690972a4cf14c1b22465c53d244ca9292d236c888b12724d41856111f47499)
(k 9 28 0xf311a1dc6385ea0e6543185894a17ac389126a15a4e4930ae28c2c51114218e23c5091f3644dd0308f2ac41c31c9310a1ee2ac98911126798559462223cd1f0dd9e62ac5708f2228198a10727c5191f16b3cc52af22463ccbb079881ada4f87530e27261ca389511a9184f2562447b996058a0e3dcac8a93145295510a2b4488cb14210a6390321c40c53d3936c2ac534c526a26e6d91f49c11d4d44d91f17948c528bca06508a917a2729485e8a22722069797b10341c9f8a3404474911354644e4555292964ac5e4cf2da4649fac213915648c4a91f11e26cbd89753c8ca221794a49caae15b2f252c4d98e4ac4e4bd0c734c5349a9791b24aca5b4646494850ac2244c3a4e13d272474712524d48c8d30bd3641046114a11e3185eaaa29ec089c89b97a1847f0a5214338529231dc40c9d8d617a93aa20ab1361ac9393933caa8a31b2244ab88f2c408911c658330fe2844ba3e1232f4549ee2469582c4a94dc318a896d23417a7b9360cb55cc789d26e9785b5391396045292329618cd312f2968389489ca464d48f88d31c4ac34d1d24428e55cf74656b0bd27e49c959572521e67bb2a4c9992acd32762642ea0e25e665472ce2ce95854a6223c51cad04f47c7b92702993e20cc709f132488508991524ec3589b11136c4893a091264989621a65289795124eab89a9b213226c478831565e86786787616c6d89b1b23dc2b4c711e3184d9271a64ec8c883099274528b094d2aca88b11112f4284464db4f423a67a6a23caa8c214a11e6d8d90e232ca38ad13647c419730ab27cbb0cf0c205326e0a6c7956508712762f46c84f96213ea388f315330499622245488897a23c51ca315632cbf)))
(br 99
(br 147
(k 8 21 0x3a53125e09952d112fa26241d1913547c4c4fb17923292848911202ac8308e924a5f4acac213315a6d888932494458831663ec8b8c52023645ac4c92529a18aac9ce26251c8c91125e478294ab1323645a88b41da50e94a44441a6b5a0247c998b599e2226d8208a55844bd3107f45c2644d8531062fc8b8c50d6564988c92ac33ce915720a2ae5697f27e53c4f52929a4c4648a69d2564629f61f65f5250cf1564445288b0ab4bc91a0e9c85b4528912ce4c93129a2994b28e48ca994f0ab39c4ca2212536c4c95a12536c4d9192524c45e9533a426674a1e23e4048b03f45c22cb306da9e4a48095b0723245294b2c245c919f616539c419052325649493115a534889611d210e6991e1d22cc358e70cf36c9493122e97826c26d1133c4cc5ad0118a2fcab1b222d0766421c158cf08b51c8b8852ae564479231ce4f48391914d2ac464ad99515636c34ccf15a2748f93d49521)
(br 156
(k 8 26 0x284989010a1132234a791f0284e7234298989ee1d4d90d908a2c83d09908d41c615b4404b524a1b215a809f61d29482d44c9332524949b36c224a50a793224c6c84c996129264fb027942738bf14f41c32c1c408c7f2641a45314f22c239120c21f6568a50e42b44c92f1464cc50ad60a12347b9294942b4e906313341c7499220e32c4991f2525aa6a13c1c88729e5ac9e87f10626c458bda465080e4a121427c7111e26a74865a8e0e25e855935364214308ba0d2498a388f39c16a45d0744433c738e94c448d29314117234ac88509936c5a9421449086916608b932168a309a10442a021b6388a512f132604b894d24a47480a522022d4e908910e2d44297111e2341ad210e21749198a06dab2474a12aa314b688511a2951120a0c52142888d17e20c7d88f14a9885288f2f414292865a2e4c44688ba0e20e519110ab22e9988b9f607e234c50a320c3ec8f364d3)
(br 165
(k 8 25 0x8b9332ac0fc55a4227c5e84392314c5287496a1963644e8cf16626cb5932156314678ce246478998cf28c03128d251322de48c929313564a4b594f12551ccb604d31262b4459575ad334d4c091d27a5849b88b132244bd9191174ec4f5872a627a8795b13d4fc4fc9993518a8089b88d132414aa91d2424949e93514a2d61f95b34c0c64ec4cb0e6c86ca468384487113628c4c89115a43ce70928c24a4ac83113132c4c5190915c44d4d9125142428429191d25684da0e13520e32c9114ac885090155c3a46598a0993644909929e4ec5692558441c9496b29a47432d310a10cf4c52511927ab0b321d251c9d8c520e4d448cad1962768bb027b845c8713b27c739350a656cfb)
(br 66
(k 8 28 0x1f64753f2224a455c8e8e92b2928a5125464464c911d14a4c83ecd3244cc95a45c9784dd0733c5c4c92b613e8c8bd14a4ec34c658d628c5989311913a23269905262558629373dc1568c89f25260cb588d19e26c8308d1b3262698bd1263245288a28e2948393206145c1f87f0e260c9b96b28e2344f8cf0cf36c1acc564c1c450891222738bd8e73ed3336e2e651ca98e72d6564648931b627e9b9052464748f8fb2324a5810699174fc7db122ea314249162663a448845919184a798936e17a4c8fb1a61d21d2948ad20e5558143c0e72248892311653c8c9692766294d28e332509292622344e8ad14a1a44653d19262521)
(k 9 26 0x1191373dc4053f0db32c32d3b1012aa4c87d8ce24a94833c4cd6134c2526d9d222c465211253dc2acc5119094a32748c50ea21c4692513c26e6593f24633ca991758c2669b94f2a64ec5f98712648cc4ad618a14a658b32464944c97b0feab892ad21367384a46122e0c5184449254847386591e7d851c9d94f2f69995511655cb49211ce88ade0d30db18533166314469172da39caba5e10e234698c519e39c91a1e25e39c4887710e24c3151928c4644cccf2b40db34d1d184e924a444388c516639c51ca324247d330b32b41b6999960a64bc628770ce9f89bad609e7bade192459a51f643d3512113313345c2ad2323a4945ed6b0a554c55ca79ee60418499a6a266b4ade43c34cc098934a4053f09995645d2f27627d070771c43fa6639c5f8ad23e1ac5189f13a2cc0a536c8ba66478359b211e628cbaae1127b93b030a6a4989192523e564a692f2524dc738d926a438999f622c4d49288f20a1448889d2325644fc8ca021d2989292ae0cb55cf71462b5812d26dc3d04fd3125e4746124a23426434d2522e1421e959364d891f3324a44fc5589f1ce6647d98a0e90ee2ad3f20e6c45f87115a20c598a31966647da6a694b485589b1960f48295507388f36c3a8aa1c4bd87f11a5a4238c5146156839371663ed331331b6ab8604918c243cf712322d93)))))
(br 85
(br 125
(k 7 26 0x294af93f3645e8e918a40c8e94d24a544b489116a12545c1f892ad2244c91460c512548c529760da818b512227251a5e08e49465a4203932c7f05316732d350c918a0e49a93b4cc48429926133324809b619645c909271469b82853924240c999251462646d8a539c39c9b)
(br 139
(k 8 35 0x2223593d0c253cab91d04a4844a8270725342c8892521527b95f1112344d99620e5e92508f39c4f4f307b27434cbb0951362245489d33c23c7ba4622249c698f72c4122c596126e3648299d2225f8488851323cc5f92604a2422c9920999a69c95707b4845485524617334d3d19257c6c84cd3d40c8284da3a49c40d252b61967b8659e61b2478888a5264458889ce50810a19c3712eac92105620c06ea68f61144588f0cb1840e46925e19e928bf11224c548679921927b8889e624a6c892a4646494839d591264853d10724a8e98a27e4cc809532ae564819731524ac978f702c99156446a7257cc48a50a5474484930c941434d191e614a948ada4a2f4e903717e2226587b8f311457ca509d4642fd23059324444bd09322c5a827eaf9e648cbb13d29a6786599d3a48285284695f4449e96125248cd312349531)
(br 90
(k 8 25 0x26c9093927e4bc5188b10e4a4f73dd3527e41c3b88b12e26c919122741d4c516210e9389191d2541a6628974443dc2244c8a30fe9a99e0a3224930cb0ee34c4d9b61444c89d0d22453508936c528818db3a43dc6324e0ee4041c95913a0fc338871b669848a621126284492619641c52a220ee36cb11191a6314950db26c6b08914a1a49f9272724449789311625434c591274c4d90f714641848d6513f41c908b11263dc3652523c52c839e60610d2444c512a0ea1eca313223c528db39c1d4448911ee3ccbd)
(k 9 37 0x6934ca59012c257ca891925e48494835a6a1964e4948aa6f436d3d13541436c4e503474ab8154cf3dc34cd908f0f6738648c511e3648306d8e733d310cf24c1a527e52d071ee545591594648292910719e9a86793f654544628d359433c33d8f49c3dc93a621ee31eacabe23c4c435a2219e9d8519372de4fc97a3a20e498659b61ee23cd90c918a23c4991127e49c5ad0755c107314a11463648c8db152222479ce20e1967b922298698af9032767b94a1070fc4bcdb0851ac828570a119c948469ee25c31823a321814d44cd392324744dd112522144a8a520a25cd30a510a36ca92ae49c4e8658284a53dc2889d11a6c8978db23c224930a10d6739232642246489b11e40c528f7126444bd10710a4a4748991ee28c8b0749612224ec7708e2a44999e27c8c91d24e20c6286b11e1fc9093f25e839292ae2666d9672062be23a9789a8d341c41d3f1b2266ab8c254c9188712e61c55cf72ec3148897e11e0c2428324a699e24430873a9653c9d89741c5489d13b0f65d867a7a55c44410a2999e6593f17a029a0e6795f2424c44893f25e6049d93d14632c32d1117a274d305188341c314cb17a26c4e8e911e21445074a6a2744cc20ccf18451865ab225c988bd13d24469a061071221a4739271366795b2642224c8cb36441d2312124e52c998659b25844cc992ae39c5e9ee20e1929a9160c548c989032fc0cf5bd072be4bc41d272622f4b195727e40c889231763655309a9333dd290aba5e49c948e736d2504ac1ecf7364d899f07248c499690f741cc51462fc488989252f490849d253243dc6c9960a139d5725e1ee4c82ec8b36c4949e8d92da57c2ed27126594a89574fcf3))))
(br 78
(k 9 34 0x8d29e20cac92b2064cc2991913627c51c10a508c91d22c5330b125c51d5312162c4c51f2462627d849cbb0ae1763393f24626cc396b29e21c4b9515bcdb09991112ed48b12a2654e7074a3e4bd6d1334a4445370798e70e7565253143ec909b225e3ec9091925228c568d943c136738494e726e584a899283862879992c0818a738fb534242648bb4f46c90526e5842343ecbb49494826cfb4c43250345c494649ee2222223093d08d3cc928f722e48823cfb0db184a506da4a39c488a52cc2ae2cd530f345ca896d12544445ce726a19c23c92911112b0859ade41421cad04528c9b97e1262c4988db2522b44f87b2c2534748a1131364b504bca144459822293a66404a39291313a4db16548c4bd6d20a4f45853514a24a2d48f0c525e4cd0f0748832c5070b12fc52ca334c2cc4953d13e6048b8692024a45893224a0db494c895106474937048a9a5449aa220a4888c9122ac9170ce6149b97d2d20a4b285e47553414ce92a24f42c44915a2a42885a1528c8050e22a251c9284db02308a8838a9ab688888a1660e223491264564494c92662b49aa421d224a5cd4d159222a384522e0545a888872222b693723e24a9e8a78b554c564b31471254f4db1262424f5191112645e48caca3481d4a796526a0ec4f83108e4f405a2d4a11b44a88556445c611522b444919166144388992ce01449ac21d214c9aa0a352485291612221a6748c19625fc1fd290d34943a4569b60e95349093f2964ec7b96d4dc24cb31254bc9a8c89e60a6a98568db2d4494a34c4cf)
(br 71
(br 176
(k 7 26 0x32c9296d2347b99243c528b51192643243cca522221e9390326e5988909914a10e5a8fb34c34c7ba6624241c7b90f4044bca69212ce21c8893726222c929b64bccb2020641697d2a48796929648479a7a26c46887a0a6a45994d24a65432cd91d22b45a927089242698bb30294822e5d8f74c48788914a1b6598611322d4930f71e61769288912a0f65a8d91165f8184a50b509e448a10a222ca692515a2f455)
(br 155
(k 7 17 0x2b4979110f63ec13c6c9a64fc325072062068f89495112234c508b136c36c518cb4cc324699661a62947d8db4041167393331441c818fb0cb2351705194a48c439073dc2d46d84589b2064142b87f11a4a48b8f72ae36ce725e34cbf)
(k 9 35 0x26c155811813149895f25e5444c52721e5acca873a662621b2349f61332ecdb02254d2aa738bf2ca3ec3696a16a494d30d32646582664e5011a621c988549ee65969166132a89271b21969084497a2aa5f88b9622b4a505f8892ec4b9471162445491911147cbd2525aca588b9ee544f31662943dcb50bb09c2c42fcbd18cab879a0e1522c4c50b121c17e5aa1e0318d9174348a30ea4581c4bd26c2342708b2949788b8d91ac4c52939c166799321122c44c91724a4fc9791f17691890873a7249853ce720a52c2d52512621c4c95f2325448f96921e4bc9f87b40c2345992f13640c4c8a525252c5a90f27239cfb05da4a594b392925e4644d8932a23ec4c90f1ce6daa61e63eca382c53f2ae4f5172a252c738298469f69c846a0e11a7b85f91749c3eca505924e4589112743cc908729a2229290108751ca7838ad657c4d81ec65a0255d2324228c8f84c9ee18a598299761ee4587b84b94a8b8234cb3241a69786489b1528b9f603b8ae8b87b2c43ec43aa625e4987b8508b145c8290722225caf9190f71231b251caca2e235210d90b12f4a68a3a5e314c89511254444c8b532a9389c97e2441251b26482b87f2f4bb23e25c298d5a8e41c3248714724c3189116a24a5f8994fc155291190f616a4bc6c996528485291b23ec5190713d2cc58a967989082c89b49c4148d2326043dd910d92fc508912221d4365311211fc5a8938b69233022fd39222494ac8910bd24a44430a6219c4381f8d65885183ecc91ed2f1274cc48c599071b24843eca326651ca6911404246349312669486c933252498909250690e219c3699251c8888708b3223dc469e61ac9492f0b32d42d4930934ccc539c08d0ae8f86755c4c89b23234c4389728e61c738bf36d6f)))
(k 9 34 0x4cd17444534992424fc9e95133c449a64ecaf95328e2a49a94f14a48c33c5191122e7391f0919327b87399219245834d1120662851aae22e53c9da5e0a34e4fb1170cf2644a92f20653c458fb3a44f50f08919e19c5292f12a2cc808a91a651c9e9b62ae52c3ec8f8ac94736267c3d89b13e5a51711f485392f21fcb584389d9327b84bc9f43c45d332621ee2649a93133c34d11045116544db32c4445891f2fc59c6586c8c51ee2c45d0b12ec13e8e8d63027d8152658ba3484487218a9a8c0a46136498aa8c50b124ce7099112ca84489929e1b42c51d20221c4282e8c22ec659330e20e41c46932a6782149b17a315310998e22c45d9b60890f75c48b8a325e658d30cb1a67d8bb1261fc6c8b129412f34c99126136798cf11a2c2748c52cc24a798db0da1d4499512423645e8c514a28cbf0679e611d26c294bd2c2748a30851442c8448c20c2418b30a536434c678b3264294ad0711b20b511a30aa228c4f9350fe2b418851242658242a3a3a39cc50a51625f82e8b09322fcc88830f31c45e88e90a3145695214a3486da021392fc5e89918a34c658ad24a9182b4cf23e2ec5f8d31ce31452852a2e3ec588b59e614d4ccf707d962a884294619e6c8b5a5e14b3dd250b12d53112529))))))
(br 147
(br 113
(k 9 27 0x13309b22c4cd1926e2942689925e23214252a3a0975948ea560993cd3d08f0c233c4ca3e14a47c5696565c9a8296679e6a688c92d25e5049593529a1149e9762ca1e69997925a2dc6d9ee1613cc23cb119e4c46d91d1b234c3dc589762fc6395723e4e5250b11b253cb694126e4c49e91d24613444a420cf11e36d191a631c5f93729c2425049ca9e4d4b289907b9328c8cf14e8089185e9e63149891f119134909351b24e4508b129a2b4b527e24a2ec9697326e5044584d14a4fc0ce56a3e0c64c85d8db5fc264b50db4644444395b23d0311d2467d83149189790e7d8d927e54c3189105da464d42ec711b224448cbd0ba4fc610d317a528918388fb2f48b0970564c52ac6b3123645314e18a5a8438559a6284a889527e4d4589321326387d8308ee14c9289b26e2d421c4d14d04c0e4699561a68e86994a0ee5e84d8979f62786c876076bd8bb8bc8d6284630bd069534c706914a12323cd326456d3f06cb0a31c5e8aca6e0849a8548691425944d13626a5291d16aa996e176176215592222443185d26a4fc528a716a26463a762222f47709e4fd590c248c364b705520c1a5331235b416e6c8a60d92a5410d929c2b2b991629e49423cfb62417a6c95a1625a89914b11629c6312f2b24884392e4d428458911106529e60c63144d895133284538b515a264cf41c4bc799b12b616a969892c24d47d8ad29a4e529)
(br 99
(k 8 27 0x6c91e29441cb513216ca7833c6b0f64192917e2b24d8b328e27c43823d0713621ca39292622d441a460d6444679ce1664cc83a761fc43c2664d93d0fe4949d36c246838b33142dc5e94113221c3f8a513e51c978979ce53d010314a111217c4f87f4cc5a9410771ec648d913213a919311062fcab0cf202458358db16653836c3ba6622c9488f10e5ccb187f2b620d1f22e16e15a1065ba5208443d3332e4ec2dd5913336cab8c90e923a284439174141a49909da665293f10110145c484d30ea2246c8a723e478569ce192598225572925649f8ac936274628db23a9185b9232ac484478c517a2646994127e106b08a516e8389e91f494fb)
(br 85
(k 9 28 0x1068190a26ca792116a56c4cc9296e17c3b9232ae4bc206678770b754c33c830c619e55cac9761549586b4cc40d1d12250895b0e1ee19d790b9a66a78339031761dc41a824fc5285d97a0be2444949b20a25c63c770678d62c48907753c528870872dc2dc3392a0a62454134c1a699a460c51ec4a8f716e5a85089198a45a0e1ee0a115269891a0612c529590b5244648b141c9288b23c1253143493d1124648294113a428a9162294228d916a2662a49b96e2f49d92f0c523ce709586b25e7b8cf32e0acab85f0ee19c3d93b22234c3dcbb0b51764450345c40c5e9212624ecb191712a20c82820a464d440ca50bb1925045285e9525b86493a4a44d5010bb2c45a89112f3643d9f60d64449586708f2228197e10a39c7b9b627e2945e8a910719221c998a90fe20e828a50f72f4bb083a6669899850a0e34c4aa4211234c50933274315290c58a65cc324fb2c44885d88b9f65243d91d16e6c8628a50775ad2b1072d43142548c90523a14c5ba9e4ac949351424445d9ce18a40c4f98913a10e888911b248422cc920e2d47d9062226d82f45b8f73224a54f13334c3dc5ea5613a649730893ec3f8989b64d9e610333c5b93514a48c6c8f30d9474738db1f641499)
(br 78
(k 9 34 0x284610622a43d8d913e40445cb10b5254288444a7234184710f316640c6990123c5687f0ea0d4a10a640c80975125064284e9042464a09512221341ec0c4a10520623a8bf12519c4948f01911e798cc9d2588b28752540ce3a87208f2c4510d929c134a910a16444ab216a266162cc9511b22a42c889564e711716229c5a80a1664c8414db16233c2d80ee6d99245c7b1060f63585395a1c4598d90db2fc4784d8cf106738678699664c9222022448791720a4944c8b716d3246d9f616e314a389b2464f47385b8cf4dc648e917e1665d85d9ee4ec8f88793d36c2ed171652da3a4ac8b2a924f43a591152694baa0622e41cfb1230b540c4f5072ca3dc8f862a1e1927d917284798908cf0e9444a38d91f60b7364a497506b4cc9d9032ca45ca39a63cd4d12f26e45c748992328285a9331111b69294d1b211e698f70d341c494cf10345c444a0a320d926a2996517e32505047a824caa61a68082e679a9e11926a284d31928393b06148c3a5370799928f89f0cf2d44c8264f345c45cfb0c919e828679221e63ece70fb2cc3150117e2226dade348908a6a82948818bf2221c4184d31622cc73841cd33ec3ec539b62224c8106889a65a85a9b21f61f69e96e528674b09e6294a686b16220a9084515a4bc5850313e20a6d9231194a466c3389f25e1ac589234440c936d3311e294588b7246878b0a4a4042ec184f345c40c6da6e1b65a891ade2226c8485053ec3a46d85a91740ca884b9e6206978a70f33ec928b9a4221e234b71251a13ec8f09793d43c851211d2ba9a624a21e6d8752fd31)
(k 9 36 0x1cb36c4a89b0e24f4428d90d32dc4c92311639c34cb32ae3242067398a1a64b90510106b34ccf0cf2068f89c9ee25a10f47cb395b17615b2c4e90c53ec598bf4749a87da2e48c17a8ea420bd475371374e41c430a325042088b88b9e643c3ccb51662a46c8249321665e94a082a82248d214e264878b517e33cad1651652c2829172b64f48c8bf17a2d43a4ad25e988a78a7ad65f4ca93726a47c6d84c96621e56a9a0e915c738bb15a4c50107398a2a44d8d91322b46791909b3dc9b8db2dd290679ce929070f7097a32404e70fb45c8391f28e1233ec8b96729e584b592523247c4d93316a264738631b2294b70b354ca590a324bc96510e234548468c217a3a8a991229ca88349320e22a89094a2842b4528611429885bcbb2c42f4910c939c5a8b9830931464c50c888d0962c47d87f53c2d87b8c61ee5d89114e48499a2e03b3ec598b518a1544c8e728e2dc9996b14a244988630b620e4d9b216e254829212325b43a8b31122642cca55841ee458c527a4fc998d920c4148f85ea3241c7b07b96e53c59a960b1315293cc09516229d532d61d22c4bb0975bc8c8e714f52cf314f4b4978a7a4656cb3a2216e0b73a5532b61ce949230d687856cc51d24f48096720e47c538b09332465d8fb10e1224c8a540c4945b91929a444648e923e43c83a6e1252c48b93d246414a392f2de484648d923e55cb094b25243c5d8e920e5f87d8438969390a653c3b871252544a6995242494ac9052dc988f30773ec4a8b317e6c887a3226c91899883a468081ecb72d659c9493f16648ca9976252a389ba0616a538c534c8f)))))
(br 142
(br 113
(k 9 28 0x26429618e2f5192652f2f26041226596a1053dca588fa667984bd194c452c8296758412259a4a3144ccb0942092a68918c19ee225390cf0a12dcb11392662849f94e264588a118e244468a51764d42dc5b1268f94925661c2651913351c438998db25e53c95a6e25c5f8a74445445456b0fe4d46286292326a3dd3914e5e4928b517e4589c85ba5e7d87992f23e4d44a8d33625349c8b7162284a79231f62d52d0f70d309b3dc5b9423147d93d16a90825a67b022dc294cb0b531c5e85d5191a62149117613926a8f9161a6264308bb0d3285790969424fca70a116ab08358a32b252c5ea4a2722f6699f62da13c4989531a162518590d21c44287f13931c4fc391a62b224ca38975a42c55117a1426c85111a628968bd23e16a6286594224c9c89c98e18c5b8a5a4a2ec544a73dc47c53a2209789a54c918b79767d85d9b228e5a8ba8fb28e2eca6b021e62145bad61f6538508c616e9fa42838264cb0a72224949987716a3145dc9f25a2d6518cda8e1664449308718d2f08924a4d44d9111626d84c8508e214e5e88518a1fc4fc55a6612234cb514728c4cc488bd1624bc4d33c23e528bd09b284588b30ab14622ca9947314538a390e30a4c93b0cb2ec499ee126196a388d29e4fc2d4ab09922c25e928cf27c33c4d0c612a4384ca7614652850976142538518b13ec2647d91f0b13145397a8385a9112fd03)
(br 99
(k 8 26 0x36c1a6a98fb10f47c59883a4620eab93d23239c9292f1844653325a1a60c27d90745c36c36c998c232cf706590f1b63ec949710a2c0933032124cc9311b20c4b492d34a1e86d96f06154d1109310520e9190f2c24c49f92916f4ec73883a4a29c67896862a1e29cfb13b0f732ca9a2e2622847d9a62422dc6492536c266698e74448513d14ea988d0c6264cf97713e24c65a0e4bc6c8cf28e5ac3ed3b20a18a918f712322e998b31b622e73853d074453902d5311d247ccb1421ac628831262665982dd3333c9c86591619655923061494908e70db444294739461ee2dc28c891262acb092119e3a42d69198a8391706ca2e3145e8a51324445f90523251c949331262cc9888b9d26985b91727a2f44683f3124ec6d89914a14a948e7192414988913ed4b)
(br 85
(k 9 42 0x12f0584a93364b4ac9351222d53326e3a4979530b7314214a5895144224db1b24844cca13dc7d89301466592f2c624d192a62dcf72422846c89b24a648b10fb2ec3ed3b17e1ee348a113215c4f8970f616c3386d0451ac2856712b1e66c9962c23b8510e94841427b936136b786596a10aa993b0cb3ec3cd6325a1f65e8909ce24c1b25b8f32ec3cc911621962a4588911165f84c53329653c9583bad62c4b189325e5bca986d0fe26c928671762625b9920f7196958b51622646326e8b88b83a996544bc97f2662d4739672924ec9b9192569f85f8cb0f72dc4c8fb48c1172146288d0ea2243b95726a142584831265bc9488b97624a6d95f11614cc19531627b8671331ec2667ba5e39c45cb5024d174ac990f74ec9f8264f74dc5199e22e26c948bb162484298472fe56c358cf26e48c829a644408d32d610cb0ce2243b94224a64951162244184192678f71b62ec6994212428951061244851162d433cbc9321b64d8959ce2622d4a30998b14bc5d8e73ec5f89592f4442fd5340c16f17d4f4a12a227e588e91461ce5b8798d35844b92117e628b78f30f3584818ad9a62fc7389ca221f6325512765d845c7b0c62949f85319253c458891262147d8e913f2dd530508a33147d8e72469b899097a962dc9a9a52f25f4ab96f12f32c9b9212566788b96f2f25accc9511f62d52d0cf12b32c21d0314a24c799791d22f424cbb0b148c648bf3dd07)
(k 8 29 0x1962dc32ccf1a64bc34c7d9621526293f0cb18a27a7da2e53c29c9b0db4e434cbf0cb3649582a56b0ee56c9588713e4ec5e8b52da4d4978c52722fca99ee0f74ccb324a1e624a3a4bf1962d44c86596e2ce6c88ba5619659cf70a71f65d81c4cb47c29c5f8b209b264658d911647c548f7176358528bf22410f3cd7d1332564d8bb22e678428712562fc528fb16a494db0fb1e621e6592b25a3dc9c8bf1b251859c989ee164c891f119544748bd1b231426cb11192fc2dca32421463cc629f622e08d2c4909f6524bc9511614644cd3134c4cca89212762c49587f13e22c51a8e0a5464214a936c1b66d88d584a925e644908a30ea21c214b7089294314d30c55444c8d904199e588288612d43cca717a1b628cbf43c491331f659a520c52622a44c8b34a43ccfb1312ec9291939c25a51cac95727e2fd8129625c9c94f1664ad110fb48c83903))))
(br 157
(br 113
(k 8 25 0x2669192d25620e7b8fb2349f9211f648c9c9ab2628f841962141184bb05d8a8a42828fb36c41c8fa6a26a53817a8faa2598a08fb13541c4292d31c2f4b094118e9288396a20a47c5a97e23e678929a62f6818565072a248c998d329224aa0883a7a20e5188fa5e4ac989213144ac29699a3e51c5f8a392b2ae928a726e4bc40ca5892a0eaa92312f0cf4d52d048a06266a39a68884850509947c7d92f4a44d4828b3262244ab9512ca4f44852311f14648c8385195618c41c32cab18a358299061565da664dc958a713116620e44a5a20e59c5a8d326e36c5993117e8184949144519)
(br 99
(k 7 22 0x7d83a43a5316049093d2664946125e166738a315a3144cc43cfb24655c2848c9a62428b8e7117494850854b436c51cd34443ecc0a0e10726620ccb2467b83a4838c29a83652110747c9e897a524b4b89250db4643ecc522224c918b30f733c558e70ab1f68b88b9a6a591f28c3188717e13541ccb25e51c499312425bc584999ee34c8295f19e2cc738db25244539)
(k 9 34 0x5e91728228c9588512e14a7d87d93e264ab9250d348451ca720a1ac8f8444bf36c34cd9053a1e6788b1ee0d319e8788b98a65892a462cc73819e998f73cc9f8658b314e3145185119e1a432c998a715cc08528bf18a144998a73027989e8f725e25c5a8bf12636c568bd14698854981296264b143c14e5444b96710e36ccb1264cc968ad17a48cfb10f2661526d8bb1a62b48c9234043cc604cb20a36c36cfb1a64b49e9351762828c85a8a7232604613a43cc9191939c48c738494e424634ccb1613ec5892f1ce4e4798ad03cd87294568b125e82a424952920e2e6254488972c652caf9510a6404cb25a2649288d0c624ca99033dc484bf27e2ec8c91105192b272b08bb10e4bc9e9051332069292d13369c9f8b117a2fca98a09ee8385f93336c32d2312322eb788092522e7d854d072d65bc40ca314a2646d9ce24a3dd291a65585f88b9a61e63a4a9132284588d91192d4564cf192176468908b35345b51108c91f3cc3a464a1e2d46d8fb1ee48c2ed17222988a68a923234c918e71f6558839190d245d25129242464738a320e48c8f8ab0b2224588a90e21a441d25103152998991f69a840ccf2422d45390f1e61ec4683097e2cc3a4d31b219e3888915927c948798d23ec7398a24447cc08bb28236c7392b1ee0e29485aa422143a50511941c294fb0e9162414a593f1422d490a5e5341848792216a51829d1911941d030d345c12267932103244ad0b512241ca7a22206244598fb1b247c9493f4944942ecf31ce3ec4c8cf1a612e5988f8b31ec39d071a412e7991910540c2b5171663ed3154c444839172322a46c92923e33cab86d8d320e45c7da1e29641d251252224d49ea4219e3146d8ab23e41c43cb31f6b4a6e23e2a417e9095725653ca3a3248c6993126e2649288c9ce45c7d897a021765689f99e0bf47d115bc9d)))
(br 152
(br 113
(k 8 28 0xcb1222ca5d4a92ca8f86c51948ca69510cb245330cf2ae969892c219633c8b1462662dcad1334e42ae99a022de4049e92d26a48c678d348416e4e5050b7484fb0fb26e174ad92d25620a918f72c42967b8829f69785ed331622ec628d325633ccc8bf2d65849b93908b26623e658bb17e2f4698c52a29092f2824b54f0429e62a45094e2ca5349c91f2d447c2448b0c223c498b11192d4978fb14e2acb0a061622dc4cc8f99e5549a9030cf5044b89b97e246638a725e8881eeb0a8229c5e8ad0f748c808b51f6534a888fa7e9483cc8f9622149c9210d32452513727e4bc5a94114e4a47992513947cd9)
(br 99
(k 8 24 0x10f1b611148c43ccb52c3dd2d0db4fc3a44f19e21e2c28c9210cb444c9a6621e464b293d20a484a68b725e1844cccb2142b48296511e324468a54cccb9892da61cf72224b49f92f4e43dc749991b24b54101fc6136c4988310a20a6d48b0a52cc948bd19e4e51f0f729c9289c85f9568b8879a60b71923f8648db274528a326a52c6590f0ea5649183f89114a55c7489b917246504aa8ad16a274ab96e43ca583fa6a8092d11758417a749174a4324a709b494fb)
(br 85
(k 8 29 0xc26585289d2dc4992d29a4e4509232022c4818308c54bc48422d4f2ec3dc6296a3642ecbd1a61e62ec9b9031b63ece703092325ea097e1d22f46296b2a24d45a96129a4bc7d9011629487da7e16a14c458db0e726679a2214120a3092927e5344290127222c739111a667881a4a4ac6492125a1ec529611524a4f712d27211a0ac4e4ab96111495842a524bcf727e658adac625c318931623024e4cb92125a4941587b1926784288f0f67384196a0da2d658496a6619c3d87b9e654c7387f13a58d031031365e83cd2b0ee4846490319e45865ade1969185b82c52d53cbb04991126c999210f632cd30e70ee53d3706492f1e62c44a9762d4738cb20626cfb0371ee4ac55ccb0693a44692513a11ab08d90f74045ad291164dc40ce72fd17)
(br 71
(k 9 30 0x51c1f69e96516a9f8a098a14f3cd391ee5442ed57065a1e99879a0a28c59879a962426d85d8cb4443dd030c91525e82a50f2226983cca91ee3646994b1b65045a97e2223dc7d9034943cc6998f12e6048191117a484b692f27e55ca5a321811f657c979571ce8b8f70cb1d24f47386d97e1ec538bd1a62b6c095743c3ec32d3341426654a321763cc2a53348c4fd254a445ca58949ce4cc2667994928e40c1589325ead87b94b48c39c6b11f1ec20645ce726c48d5708fa422c4d599f326634c087ba5a40c829872a223e999112ae24c919762660b229c7399240cfb07f2fc5b3266acf315a0c25d9652521923191f2668b87d8a652c4cd0309d244978b52ae1ac539191269f8a593928e4fc739232061165f9111732dc979251f66d804d45d7b3ccd914125229c9992334d531231230cb16a544ad9534e4909331174bc6d85d8a622eb08ad1364a4fb2961b68c88b864a467383ed1736447cc50f72fc45d3f0fb494315111a6b785394b1f6364628bd1a605334cb71622061ee518ad25e3ec5b9ce1ee4bc8f87b9ce43c7d825d0f20a2b44a90125240d4d1a62025b9b615b40c314f723e45c7d92149537)
(k 9 37 0xd922e1461b6484a59512be28c9b34c26ccf12121e7b86796e47c3dd2310115140c628f709b2cc6d93319e73834d1115136c6586da3e3dcbf07117e162294750fe3144f865a2e2f443ccf07f08d26cd309b2dc32cfb09b244111030a1362878a917b45c598d91173ed610799524dc998a31d21528089b26a2a6c08cf1a639c7d95523e22c4694f2ae56c958b726a4f431883126196598fb3022fc699523a44b8a343c15c468d908d2153f17a10f554a097926a4f458ca68922fcc08bd6644f42a424a1e6284d96a0cb26a4f45f8db2a49f96f2b415d5114d1e639c7d93d1a64fc9a8799333dd4b0499523dc10f55cd29524cd5526a4f4a595133a28d2303884918a7985f8a72a46d85d9f621e3ecb726a0921b5010bb1d452ca310f414b124a948282b295229cc48c516a694a89614644bc2b49b89b18a2146487494e53d0f282364504bf2322dc206879290e22145b9332826988187b2568b89aa4221e9186d91f2ec36d250d31251765b8db1661d4568d93ec364748a6a661765b8a724628c2fd253dc21426ca912e27e5d9231b62b69084ba2252c4cd0309b22e3b8889172064f52b13341445d1f26a09f45c88a4a24a598649f60971d43248d0da2942c89510a244a706794e4bc5f890a4a3dc29464a2e13f2fcbb0488832fc538c5184484b313327ea784696e3ed533cc9d)))))
(br 82
(k 9 27 0x11140c32c81a1e2067d8afa2e31ab6888ab21c6798a8a0e26e3244dc5596f5444cd292464ac41d011292744a4bb15731c8f87b92b505190e92324cc5d91712e52c839032b238ca08a134c3ec52cc714138ca39370fb484af8db15148c958658bb256998a089baa257d03047a0225c7990343c23e48d412a44846391734c17334d3917e51cb592b1ee5fc99852ce943c3dd570f74bc4bd892a248c4bc9c9e638d295540fe818f71a60e240469a1e41c1a632c7b8e70d331c32c6985718e7d881a028b9334e42a49110150421e80aa21964e4272839a62fc6d90f2a23dc41ce72ae9087988b8f32fc1848b99610a3dcbb3122b432c990cb40429c4c97a2a68f8478f32464045d91619663823d334bc43c97a528ca7a2461972dcab166324879030b74dc4dd5f0c954c8fade54c9799d1662f4d093d26e5a4539212022dd190549964652908ca2e29c568b52fc1524045891e564a0921222152af8ad5b4282549191242466598e23e4a4888cb38c47c8c9172663645697611e3248c88c95629c948b11292fc5d8389c63655118923231ca98b31062fc6d93725629c81863a1e3ec8b8a8a5218e9c8b10bb484d34b443c339110db1c4838ab1113642ac9915a1c65b88b0992222ec6c92123e1c42acfb14e1c694881a1e658798ab1d21c48f9921f6196838ab1a6464598e70b34441850f31d3508c9031b2659531e64fc73879a5641c3652313743c4987b8f30ce1fc498471b24ac598fb15a948b10ab2526983f8750ce5041c48916224832c79a524fc999531513248390347c32c698e745c2323a88d0fe34c838bd1ce1dca70b71924e87b90308f1847997e20e2426c8ad17e15c5387da2e4f4a392923e24c23cf716622e738c0a1e6388f9330f74a4b492b0cb5444ccd30bd3cc5f9030d33ec5393938d05)
(br 172
(br 113
(k 7 26 0x52d2510748c9a8930ae25c48d3708b21c3f9411374e46d83f94e1334950320220e0a69288b19e24a4294114e90883a7e11e5f84cd2311624c678a731c33c90a5610725e4cc6d92b484f705492314c5886710a4dc959012dc1524452532e5b4a888b26a4ac538bf27e79853890916544a08b71211fd0512327e4d4a89371a631c5b9010ce4ac6d9033ec484b5)
(br 99
(k 6 15 0x48499a4a485532d6126215231394bc34c55a32444678e70e72cca384e9b63028789788290717a274488b52f64b4879194ccf709f2f22fc439372223a4cb2ac3dcdb1194144986296633c48c20d1724a6988b8c53ed4b)
(k 9 28 0x27a8186d9ee4cc878929ce2dc808b117a2fc679530c520e2543a86719218a24a2989f12e3a4bb12608a0a6468298d225414c7506e4d8339120ee5a816a1f9e6418929172fc2d47496622e0a699949232544a08490a21d2348891030a220cc921432443c85202464a892111219c6c8a929c9d05a8a726639c919172de41c9d10a2f4678cb24452c999111624fc5ec5d96d20a4642ecfb2422329992312134c45c83a7e1ee4cc818c6a9854d111424850f0a25b8291b640c8290f2320c44a8b51b2124498bd1d22a4a0911112b0858aa218a2dccb95f0b22c2b68bd0d21f66c8d32825443146d9d24645517d0d28082cca90db2fc4b8d319652c911250f32dc69896a46544829611254cca09012320fb2ed210d32442f5111232cc22e969212a24fc4b9112964cccb1b62fd6f04586d39c7d93310e34c284b722232448ccb1050a932c5f9b69b91e1963cc48c52cc18f303f2f4ab92312292892a322e64a847a8225d071235e439d0112136c1553f0b741414d2b1012d42d491ace1ee4cce905a9ce41c678974442d24cd2522232c7b848a32112748852a24150307720e20c888db1e648c8b0b98d92ca4f4958e74cc8293727e4b432d033ec4f4b28b70fe798a116a1fc369ee54c4e8b11761369585b9161b256c4695727e1228c94b2a61fc95886232678658c62728082c8bb24c9b8799ce0f70b61b82b13a4dc738cb2fc0b552cf7116444b289d19e2c45d90127a4fca98e713d2e6819062b64e4a994b282244149011ce33c4a9051d2839210969e640d230370aa52c8089720a4846c8bb2565bc428cb34c126698e910a2344e961065a727b96520a1442849ba020aa325410d325c3ccd92420d2214e71144bcb9957256176968c91392dc909650cb414fb45cab)))
(br 182
(br 52
(k 8 26 0x7385d9f640c3ece91a62f46793909d36c1cea0a221a64443ed391b64bc8c93525658c5a84ea96414b895708f40cf311f2466587d97d2ca5346d9052a622e9585312b4fc9a86d8fb484445232ac54d1723ca58fb1964045f90524240c4688713e33c498db0b791e32cce8c548cbe9352564583cd1725623c7d91f17a2fa919321654b4b89052024843ec9722252c918cca6a4ac65a1e11e1966d8e729a4e48891720641c364fb12b13945cc50db26a6989fa469b80c24c911404448a59260c24e84195a39c2785691f4b42353913931434ccf28e1f66c8308db0613ec96aa63dcc709fa0a25a8890713a0cb47cd90f72ec598cf17e2425e84692223e8187d88b31440c9091234c20aa093925a2849b92b202548489212d4e3)
(br 72
(k 7 23 0x8193a7b888a1e4bc8b8819ce4043ccd91353ec274ad0f334c8388793229a4d42b96a11e5e8978479234dc23d1713c2569b92e2323dc34d1733c3dc818d932c3a42548f2a41e626e81a2e24c6d93512d2d4419531161d22992b2462643a4fb2ac23c4589913e45c4989725652c9791120e33c818fb11a32c9aa3e12341c4648f89325a7488389e55c41d1125e39c7b98e1b62ae52c9f8b51968f92d13634c20e9690148ce3)
(br 42
(k 7 19 0x16a6783f95a2346289f0e3364738a59e61264784697a22248473901038a3e4850727e34c958672c432c6da5e19664864a321192d48191126e2343392b2ac08b4b54b3262eca493720a4649a93d27e40c38cad25e9189c84f53940cb18832a62a64dd2d18e48c8096120a464908798e934d1711f20e63c9a9370e931cbe8c91561928b92b038b122ed230bb11e569f63ec59156184738f726a36c8192b0ae38c629192461b43a8b50c732541)
(k 9 24 0x1031173244844ca0e15691897aa61566c89c9e651c39c07e5587625d110db43c5691f1071f643c5ad1710748c21d2f1234444e54731c25a458c72de25aa386da6e4fc288bf1ee19c97890a464045394111f2425a89a93920a54851c6da3e26e8893216a2a42ad2d40ce304c83a43c4e8b32963148186320a2a40d44e4f323c21ce303f2ac638459b211a5e850a0a1b21a8fe25c21c3f8571dc479531664dc7f2464d4a587721e4f4968c52a40a62a47f11645c1a87716a31840c9f8b12423b829274610992b43149506120c4fc9687da6e34c7b8e311f36c4fc88a1e22210887905272445351032229792b18921e4fc81a4627e1a683a4235e2069190f2ae5342cd1f25e18a9b89d11f38c90ae63a9962644d8db1a62226288b87e41c45c4ca4607e14c4107210e2488f8a227e4e8969171b647c918ab27e588970cb1c627447a4218e4dc4ea1e18e19c74a0a11723c829510924d423c750ce2c43cc9d3240523a49b0a2104418c92f46d157047a5a4e5171174143ec678db2823dd2116f22e8089c9215844583248f246444678d313e2b4bd0f31f64044593543c4448b92313a33c9909d09d0ed2b06da224e49785d9d241c22cbd15a32c4c8cf13e8f8698699f627e9188315a54cc70fb11f48422d2317e54c9794711136c444991053dc23488a06152318b4911504e31c42d0e906585a4449191f19e4c8a598e0da5e85ea0a1520c89307205a3a85a8b213a648ad06d22519))))
(br 192
(br 52
(k 9 26 0xab12b2dd171f660c6d93520251d9709d0c765d1f2fa2cc3dd5310148c2d42659f31a5a5031171173148f12322245d3710715623c2dd172a43647488b8fb404a98b32469488f94110748495923059932888bd1224a4e30a5a2e48c4790334c32c8392b2524e49088511e3a44d9174144d46586d9a648c958f32a68788f85bdbd60cce97930a714b59a113a272d688390f12b444bca9a29a4acd089d2824dd170916d4202959355f443c4ad011522ccb38bf29638c6d8f323e5e529111139674daae229ab4895a921294858d06122e33c949030aa8aa909392824d48885d95a2427186d95212250495a3e9685551f2061e68790722e22e9c8e941452c8b87b8e926a244f316658c3dd2b1ce2225f87ba061e68f89fa522066da4abd83ed170c540c928cf1253dc9188188191e8f8748fb43c22e7d89ca6e43cb592d22251c9198e1172ac959e6af8b18648629375045b895a3e41c4951728e7b84eaa644456d3f20226a256aba5227e63863a1e28e2b49292926a44463a5a4844b4104a95a519)
(k 9 29 0x5d19648c929110ee1d4428f30b33641b65d8588f32fca08d30d336436cfb16f26e48ce712d5443cc3f8d312a4dc879032221d4cb20a25a5e91e24247ca590724614296905107494a091131c31ca992323e4b44dcb73242524b43ccfb0b725a7b9530c641d1726e20e698db12120e8292311740c445512ac2d42842d4671d45b91111a0d42e8b115a9a8554be90541c5352526a16419ca132e26e7d883a021e695892a4620ea888f8a1162819410854a42c51138c47c69887aa639c3ed2322233c9284a4fb2ae2ec418e745c1929aa0e1662dc6986328e33c929111760c66d92b65c45c959ee16e3142150f3cc48c43cf35443dc32c9940ca59e639c8895326e34c8096720641ca496525a1b29a9291074842650512111c484db0cb22e7d880a4620ea881f97324a2064b9053a4ab139075112908b1a4a20ea583aa561328886297e13541ca0a5a24a2a44452d40c47c9698f27e4dc81aa22ce5550119d29a495291a62424fd2338c410bd11f2644a8a92f231459874a422b42acc90b523c888190a94151913a25632c509552a22cc4794720a4448f95308f43c45c9f98e18e8384792534c4d4fb1411554449294720e918829c626a1665451922e414a686793f15692867aa638c4d492a3e26e87a060c222e494889190f70fc750bd1b4448a707d95658831d0733c31c830f754c1551f06d9e640c2f4d324657c6791f2a22c45492b26aa386795a1a647c919c626a2f4598fb23e38c19ca919e31c574b491))
(br 72
(k 9 24 0x11f2a44fd1710758c888f72a2152828a89114cc34cc707b949214a892d2224d5190b311920e47cf32661e66d8465235449b855a56246494889c62027d8999194141849b92b22e7bade0db4fc999052742ac959172c64b8c989690513ab489743d2348ce32665c45f89aa5e57c2ad191b64ac73883a0a22241d1f12f20e47cb79ee05ea46839712d25d48292b22cbe8829711c69b8fb12d12325a479371a68b8aa90743c45c9a9051ee43c8c8ad2754b04797e0e723d371b634c4e8a70f72d4a39331f608e6487b94226e5989f8ab20a45c8395333c2840fcf72025544b95115a51c539961f68f85451120a494e340c39c699572562ac9b8e32663ec7b8c4892ad25e438d1f2ca3dcaba0e2668289688544446859480ade20a184b2a7a1eeb8891952322929414644cc54abe0cb5bc48d071e6274185331f69a8958fb31a6649792e20a246838639a615c5f88f0f745c738db1191175bc499e62821e67b93333236cc890122207eb48ad2747d8638cb47c41cbd9c6a582a48f2962750f1372022fc979411652f48f8cf0bd11e6984b5190bf4f5531531ee47d2511a1173dc8f93757c5c4445652744957d12f292828478d3202aa88f9251367189ba6a81b7a25e1e64bc638d92aa4054b20e24a698da8c94b423d1f12538c4b4fb0809ee6d88c8a09a6918a098d41425a8ca2225e44483855a463ec464d320212f4f50512f65caa94d4cc45c9696b2224ac9188514952c8289d43c18ea596b1ce23c54ca91f64acdb863a1e2964cd7d1054dc1849d12eaf8838f724a4fc4c86c98e39cbe85720a3ec879b12a64dc4e99323e2ea54a6a0f732cb596922239c2acdb15a24a588b314e24c444bd08f54c2ac919a622254c9d0e913a3ecc912d1665e4cf23e24a444e340da9)
(k 9 22 0xb724a2f69c91e0e292838a5a4ac9b89d18e34c2642f4714a517046af683882a462ea5a44cd992922d496a321054fc9992d2722844145709d2b44b89593355c494509792665589b892a66918829c6199464bda0e5482fe949232ae4ac448c5342634968e28782ad2d11f5d4929192920c494a6a11950424aa09ee6c4b887f2ae4fc639330cca8247c448c713a534a4a6a07e9c84ca525d4878c22526c8b58ad19613e9a9231ce2be478569b61c68f8d997b0a145cb709d24a2ec9a92b12ecb8838973244cc5d9d20b725c9aa1e20e428bdade12a2751948425448c8782aaa645cbc82aa0e5948fb3e13a9b8c709d2b45249a9410e25a5190b495a4c81f85525647c9289d2462fce311f21e4b88f8c521e3cc55d07365110499f639c878879a62426d887aca2424bd2d11740c48507065abe8f86389d27e8889991125229a4998a38c4cc2594b1ee21e6d92f2fa282b58e722213a5d8bea5626e8188292f2ac71b2e25a4f4b2a461f63a49b89d2723146384ea3e43c90a6a09d156504a946501)))))))))))
(br 77
(br 137
(br 125
(k 8 30 0x4c92915a4e4918c90db3a44f9334e427cad23a5649e9291472ec2ed250a154c2850b0ba1dc4689d049ce94a4628a127a09f3a4bb1224cc2650b06b2b48797a0e92ec3190b0ee64c3389d2462b80d6809252b2272629426d85e9730ce42cc91391a60fe1c94a6389987f27257c5d88728c2d49489d23a2ec928c91022c4e38a946c2842c4649767980a1264b6a7217a9291731c4b89f8bd3a43b8b116a3243d88f2363ccab0bd2cc17b21cad1762c4598ab0bd42c51847a8657c3d8f336427c629260d349c9893323a28c8d8ab166495030c517a2725695108f364548b10ad0c546c9295611e5981945698e48c8e8b12a252c908bd12ea78930bca4a2b48da0617a46d5f0d932431c8d9632a240c548b116a59caf9460813145e88f3cce7)
(br 139
(br 90
(k 8 26 0x479e60ca739652c24c4808910d21e6508ab26611e71879ae60ca21c5f87e0f61744908f1dc2fc92a060bb23d110e719c38c991d22b41d24388f1331a4888bf1224c4918bb08f0ee4dca59332063c83d8630be21c4994210e458948a291e5549293727248c888a126429625d452de44491937272739960bf39c9d0bf2222062ac9f266294948bb13a284719a60c627c9c8999d22b41269189d2d64dc1c90b24a4842ea0e09e32c7b90b29409e4c849262494308cb1165e834a220ce6983f84f032558558bd11e38c698561564b874a4e0ce224568a51961acbb0610f7484628559194048890b21c17a9c9111222748e921196242475452b64947b92939cc7)
(br 48
(k 9 27 0x2ac234ab2162f98e22c429292861743885297618c3d85d9261564c8a90c739c17cb10bb10a5e82ec5e93713a4a4549271564b8e73cc1962f8ee0d32f44445e976202314488bd1020cc9092725242c719392ac31c6996724e42c498ab17b41c1592921c2f5030f618a284e715209734cb10559a67485d9e63f8628b11d2324194bb18e4783b81982b9763889111a17c9f84098a214205250cb24c3384b9e63a4284498cb26e5cc9394b10a2448191e0fe4c8699521ec31832c9714a324919391321fc3d82b1e64cc499562782a4529452f61b43c88b17a24c4894711a6587f0ab39ca183f83f95617a5298e2742f45297617c244b13dc2526589ba2213a748990b123c2c5711115f44289313131c32cae8b10f6234368252522a4ab0850da2225890219612e739920bd50c4e8a120a23cbb33c1e4408e70cb28a4fc9395224c2ecc90a52742f4c505e9968180d4a511e888548c52ac3cc5d8479ee33c628d317a17a3d87993744423c4705b2ac3cd292c4bf)
(br 76
(k 7 23 0x17a40c40c3f98a0fe588812461812143f89134c2a4870b11223683f8ce2022c4749610ee3cc208712222444f8679ce3c8438f308f5ec408f722c17a698ab1960fe4289328433cad0cb1522aca50cb5a43486d15617420a725a48c9712221e44446723a07f284a5069956b08558cb0ac1b4810351c448850d272b41b45286795a4787b8ad3a42840a54e5012f4b491923a62492871122444408ad41cc7)
(br 34
(k 9 25 0x22225c48c4fc548b105e6997a42c498528852ac6484b90b2c44284f27a49cb197a5cc439652524c4629e61562f82ece32b423c7983249713f2ace327252c1b4bd05f1d425c771266586588f0c92f4459ce4cc17a39ca10809ce5684787141c18c38931252274858cb2940fe24c5694217c9289d38c24c5d8e3324328284cb14a1c44e9a614a3c98e1962ec628498f305712618c3d8751e657c6299639c13c4795650831cab0bc2947907f2a42845f0712c4f70b10f732c2ecf312641c8892713d54c3cc839ce17a62865a6e17623c40916162444d30f72ac1e45d8c931c4449d2fc0fe6387911e274818c515210a1c4458a914a40c47a0e324798b13a4152314cb0bb3242a4bd18117a20c3c88d1742fc93047a4a73911047a0e494c71112741fce911108d2f4c08ab34c2ac5f8bd1ec2a45090a09d093154a11d232c428971332a45b4b12b42b42a4b110a1e4238c918a3a45588215a2c43c8a913939ca182da4a34c7485499698863894952192558bf474cf)
(br 69
(k 8 23 0x12e294bb20e244a582d6a28a2a964f90734c2f4c70a917c31d0b0a540c3185e8a92b61ac9589d25240c929ce2961766595a02b97a204cb0bd31c5d863a0e2b481a861a631c7f1072c418c23ce708132c908872fc52c32d03324484a5865a628882f48f10a284528a90ae5345d88725242c27cd31c61763386395a9386489398e7481d4bb14a50c32c9f25621ca78910fe41cb19370bb3247385f3cc31c31c9f22258c938ad17661c4a8639920c654d030e31fc27cb10cb20e2ec819111925f894a5617a1ee548ca0c931ce91311121d4629212020f2888770fe2fc588e920e6985d96f3cd39)
(br 146
(k 7 17 0x5d9ee174c70712ec798a299d1ac3d8ab2f42a4bf10734c52c5d8c70e32ac6990b0559422eca1a7a4a4569960ea0b65892118e50c3c89115a27465064942b48718bf1a6072678fe0cb5645d95311e63432c5d0ab4f50310317640849cf31c640d1114519631c588bf0854e44e4ad0ab40ce7)
(k 9 27 0x4cc2c5070bb4445484fa064fc9384f9e61624b8799ee17c7485359124619e468b1126324ab065222594c707f04765cbe8989262341c4c7156124bd1432064446597e081594ad0392ac548e90892f42506709c2488390a18c1082d083b563a43c8ba176094314f32c42f4428c544409441c891521dcc90a120424cad2be23c5141885883a9422089c8954c4125110f317a428888f20f21685f93a18e7483c95a1f8888f31a62c4658710f32ec13d551393245f8888f22f431cad23423c409372064844b8e710341c2eca11052c4585112fa19ea985d9652742ecc70713242a4e915aa189998128a57d290f317a34c33ce926631cb98e72061422a4558bf32d1d0a459433c5d8711a65e97320625c988f728639c4f85d0c5152062ac84992228434d230f22b4cb0d31072ac810ad08133c629290ba58865865ade6488e8919034c4859192424a4e905e9963244e8c510723cbf1031ce2ac5f839cad31c69a4e17648c5f8e70ce1226582e92e17627d270bf17640885992798c88a10a1404535672866747482ba625b4244a68c749c4fcf317e266ad89faea465116c420448d212aa11a988f713150c6047994219e748838bd41452c71ae61e6948839a640c73831c93a625689995b2de38c5d8718d30f22c44e8f31ce4fc41cc70c75ed4d34218eb691904f956909234441a6628e919e40c5fa3aca8638b111107b34ccf2161a674855a0e18e498a928a107594c506395a7b85d9453cc8182aca110a0841684f1d21c4248650f22a45699605b2ec718830f633c739370718bb2845887b34c244ab11125c948c70b292239c4447f1ac1c83889128a4e48d09f156428429d209a448658770f6214a90a91242c46982b952224652f4176838f31ee40c738cb2fd5d)))))))
(br 90
(br 115
(k 8 30 0xa11427b8ad31c959071e61ec4043c91e196328404c72640e55b07549c32d2912e1074048915640c4044c4f71425485e8ad27c2b4b304398e264448a12560e44855f08743c4f9250992ac838b31e662844862a02a886393a166404958a68ca8884985f22240c878b313a27c5e9221213145091120e40c489b60f319c5288b21e1744c9621e64448d94723a41c568a98fe6c83f88f28c14a47847a3631ca88479ee0f231ccb09324418cb111b2a41e44389f1524584589c91e8383fa061623dcbd9512de4a4f30a528cbf)
(k 9 34 0x11113a54cad94d36cac85d01fcc5265112522945e84f8c62221b66289d15652c359252b64384848c9292866592542c49c4f95a1c634c508be0ac36c6589e2fc56c4390b0752f41586d26647836d3f54c49c5bc4e9b623ca595b17a54cb59d26391b0438918e31964853926224438d2514a26e38c9487736c4950b0992b42851b0cb1a67483483f93e42d110db2fcc71621b63da8e23622465abe09298a4c8632be19691891a5246c568e912254413e69a02202558918ee2743151116242d4f09f2a4314858a520250c3195113a2c4a591b0ce23c9387b15a38c9712309c9c623d3f28621c2424a46142c8d87b13e3a45682b152498d920628c4dc4fcbd196798628bf2060c527c919a61b64b89d1461e6438264cb14249c3b8bd12254c4e90111e56ca198e2b48da1e13e31c69877266534949671c642c42cbd0bf49cbb11d127284285610e327c3ccd911d29428458a361965588d94724c9582ca50a724946ca464cc32c478d95445e45e4e32443650b0bd12632d190574ab4e4a392b32a57c27d4521680811e4497a2845283299638c534c709198e4f85e88f2ac24c5d0bf13a6da4217624e6d89318e13f5352112148c36d2b11d4948189fa8e14d31d3319624631d5515d23a4cd3944507065049a8e24a6252314750c5350714a638308924dc5951b11b1d2b58ad2be28c5f84a44a461256a39210bf04e3189116149442d5f23a2165093132c27cc519d24a12613c549963d8c09660614a4909253643649d04797a58848d29176718348cb14a2645892905d97e4988d9424745185096621c38c599b231423c20d291b22747191d0d62846295f16650c613cc1fc439a71b223c8e8c513f3ccaf93116b38c9189f166558658ab40cf7))
(br 146
(br 41
(k 9 29 0x91a8e6289d12e57c4696b0f63cc4fcdb15a28c51cb10d3364648bb06d98e938284889a64c4c888536215f34d2135628e938a998f3641a65084789936488ae624e5cd331460a125d6914f0ba4fca398e22217a798811528c85cc8898e1fcdb0971b24e42b8ab2524cc5191b32ccf0cb13333d0b17a6989d12222c4b89f0ac97a6385e8b60c098eac90a16218a5e8766ac285550c72ec0fe42cbd16251c2c4444ab34c2f4a30c72ec42d550876ad9b17961419e5e9521a63388899207b2f42502e976324889e6191674bf05494b51c5e45d99e42c638a2a466c8ad93314551c6791a04389f1026295613e5d8bd0c75546489123612e6c8bf32c34c9e9b68380e4c517a13e41d4711e3cc12e409621a425cb992b2f64fc8e95518a6c80e4bd28c51c51ccf2b42f4a90870c62449f8990812a4638a317a55410267a8e17c988ad32c27e42ccf15f27cce8a318e23cbb07997a31c5593111e274408a19b25f8948a1a8a31c4c8638b61523484c98a4c4568a191e0912f4851022345d0478a39625e8d90c74fd233dc1b65fa062a6142638c925224e8d84284797a1ecc51694aca58558be1225f88b1b632e658a587b99e518b7a0e17a325190a997a2224588529663c3d848956296958db57c2969093e2722be588cb27a568588d940ce7)
(br 69
(k 7 19 0x20e628632a61465f8b311b2c4b32aa314428a115a28c658c71b6274329ce14613e6388dabe948a997623651c888d31961ce639b218e22271a1614f2ec2789f28636c519e61ce42c6d89f15a2a45d8b12f616b5e4ac93d2a639ca798f41c41d6315957c88a4617e17a49caf8b139c4f8b31e638c2f4bb0bd15a65903049c91089484bd08f17e5885e90a12254903174f7)
(br 34
(k 9 25 0x1b1561746496b24e1562746494f27e919530b12fc12e9f92718a798559669f9451962849c89d2e649c6c91b06654c638839a65d8638c60bd34c7b2060c7314589b60db2ac6ca664a4242838b11613648e971147444989c614741caf94f16618e5d94b26685815225c8132c638ad16628c2f88d17e51c588bb0c704f32c5193f0c61ec598bf12317e5597a1322e9033dc2ac5987f0f30f61c4bf0bf28c4c88519931c5685588f1622fcbd05597a659ce28a156408a2873902a18598d91a42c4ca872102514a9a16076128a29922a6d0864a3a181342cd873af232cb89732c2a38c0828d7317acd8cb1b29898f0cb13119628c81098a525e8198e22c41a4409b22866495204131cb0931444284484bd0428ba205470e20e45cd3105d28ed08e3898ae6a98a2a1628e658588629ce1c4599316a453595139262102a29b210a2044a4129731a6a388d081284739952fac78364bd4742041c885132274659191662ac348ea196162738a30c7654c90a11312c51115f0ba17a7b8cb1b254c6490715f42c51c472ed6f1432221a65492736c10298840996234738db22211e4e91d2fccf)
(k 9 27 0x46d0713a1e6588b30d338c8c87b24e18e6d86da161b642c2f4b10b334c719291fc1fc638b326252c6c8d312e3cc32c638e32469f8e909e5585f8698bf41c948b12163cc59b1e0e220e57cab0f646c365271d22142c4559e62cc548be1b638c41cbb18e32c8f0559b2244a189d11a284a38bb1710bf0fea38972f42ec6588118e2345f8ba7b8262628a13dc5d9470e32c432cc907e34c6d87b5cc36c718bd1662eca18bf40c3643f939286174a38f70c51b2588a119227a6d92903931c2acbd13d32ce702e9622d65485eae612e3588f0b13242f4c529612e738d318e081514d910a2742ec5894205d514b30a11662e65d8a91310762a4b987710a4745d0b11524fd810a92055b1310f628e6588f2862ccbf08110a39cab073a8e2745c45d9922042f5810bd4a4ae8549b23486385f99634cdb0cb1928c85583b29e584af8488cb57434cbf2328899e2cc559ee41c358891e638c948919b22223f9330bd174818a923619631c439431ce40827cc751c514db0bd222938a30cb2b42b4838bd1a45889485598a2a4519111622cc349a62e22c45cc5cc711742f5610912141742454539c584d905ea8e2cd1d1422ac284db15d0c7314475611b228c71a2218e4099e4c959))))
(br 69
(k 9 27 0x48c474cb1391d246c4390710219624632cbd13e6ac4e8a3236799032a620e7186587b97a5d8919274455d043d5d48cc19a61768581e648cb6952ae8e912e444a195127234c8e87396249c4892114a6d80e24c87388701927cbd10b1a427c8511115c4c4c51291d418c5f0bd12238c8d14643c6d89d1020bd284308791b6204a508393e5d82b966ae98e2464045d92918a2cc4e91116217a8d84e9465f8c907487b97a878a327254cb192b29646c8892716234c2c4c918e2225f8638bf48c1a641ccb17a4445283a5454845684487f1529c8b10a398e34c31cc5162718838e915a7b8748bd3cc9f07f19231c5f9b20bd15cb309f17e3cc889072be10a2fccb1021844b86594a1394046c8f72a43647b9222029380ba63a023dcaf9512322344091b2b42a4db0c717e4e82f44891e588938bf192274799112cc41c8da5611925665a1e7386389093e4447495f1522c4798db16632495a16b5834c870665ac3285729639c0a11e65e88132c8f16b25c8182f4e718c13743c948e932c9f23610e9391113a06624e25c872ec11e5d96254cf320e2744395923234c3b94311d40ca88e71c64e4939112422b4488a51d26d832c6ca1e648448a109f38cbc8812862d6919112a611c6c89d0cb22225c6c8f73141fd071920912b4db2363a454cbb31c3cc8787710e2a44e86718e3249194307e25c888bb20634cb30d91624f45e8872521fc5d94321e152698db1ee5f84a4f742d4f)
(br 95
(k 0 0 0x0)
(br 75
(k 0 0 0x0)
(br 76
(k 9 28 0x1b61274049591d41c7993d10f21c5983faa221eb8873a221ce5082d879126444b13143689121629446c3d9a332a61cb590325224c8593f13e39cbd0b30f32f4f710f28c2466287713e4444891b1622466992938c5685592923623c7b88103f9ce2f48593f1c63dc818818e25842ac912a42aca5222284244ad11d2166c88708798a46c6c8e31566988d94665843c7ba8e57c4084f8932ac8892715a2c4718db16628d330a902a56b1fc5d16d28c3c81a4bd32c4f4911011965682a581122428514e729a4fc7b9272660c4c89510da1dc428a312240842942122558214a90ee49c589b614217462a3a1ce21454966071102138a11225e4808ab1666c85885590a2f41b49111b36446ca30d911b28c4ccd32862082451b0a39a6315334742b5194442cc548770f21b45691110e23c3f8e310215216cc51424999e0932cc4e4a789ca7e49c5991b13f19c7b95651c4cd0b03398ab9862a8608f194e7123069534284db27c364888a51e41a6558db21624c6c84f2da83813cc50f71a639c8d93f214a390f2aa23ca19962227481fc7482514a3c8d90ce4a48586c8ca38ca595a02b2ac2665690b23a1844f11e34c429192aa4a4328e91b42b48892219e5181fd6b27a918d92361dc328832aa464998d21c4b08a523a2d627248c8091d51c52942064ae8412220132946101256b2ba51c328831a4308871d233c9990a11d1b49309f24421ca32f4c7)
(k 9 33 0x13111e15607e5095b1065cc9895528623ca394b2725eca798e17a7484198a1ec6492721e18a19c3c8c912257c3b94724e2a4db206156718b11662ec20e464aa9672a250ca589d1522cc589275acaf9470f643cd30ab46c63c8785097a1065d8749a63dc4c4748bd31c5f4648c71b6a184dca928656c939511a631c4e91b20e484c511b0bd3a4b10d92cc13934c7f13a13a6388597624e31d5d07f14232c648ab18e488534d323a5988d8bb24d1133c2ac5090a4e43f9472e61744c47110623c7485594f24cc712a1965687913a2a43d88d19246c3dd0f24e0c751c839a615627c2b8d319249c5487f11e6d86291124e32455abe18e518b117617b192b28db2be6ac9f90f2624dc938749073143a4c72e61527b89f0bb28c28423ca90a334c1c4d92162ec142aca0e27cbd0b2a3650c748d92e623c9f90b13e36cb11310c743c8598f3522a45d85d1b224cad15d0d314f17a6387f06e28c2c45d8951922f462a0e46d4d07946429a4791b15629a639191545bcd4a7224e4ad4715110406e6995b27e51d31040a9a574988bd15c51c6395f12a53c518bb47431c934444dc3f8bd2a242c2f8270ae28c7b8509472b441cbb0bb3a4328499566599e14727c7b8bb40c53)))))))))
(br 147
(br 103
(br 139
(k 7 20 0x5f49297a4a499a164444b5312024647b899a563a438d1b2a624a46cd31191a661c958bd14546c4194b50c5f85b9432ec2dc9987197a4442d8a717e56c1e4c72562225596b5cc11b2ec6331e236888c50560c6478990f6564a796b1062fce70ada9a4450f)
(br 83
(k 7 18 0x18e6990b256256bd89691d54c908444d34cc20c9725216242d1b28a0d359434d2d2565243c9290c687888ae609934c559b20da214ac9191525e86491b15263c5695328e4a45b8ab216254e3069a869882c48b08b2f49098b12a3642f49713a0a64b4d30952b2485110bd3a42a4c50b7214f3)
(br 69
(k 9 28 0xf326e2ccac8e916e4047189f1a641c41d2d24236c5950b50439cb104aa822f458a221d22cc9d0798b3264948c9236274264f717e2ec444e90ba514449510f24e5490c52865ec5491d11e4c46395b214508564969621222c4bd15246c50d410a958498854b2236c508969433dc41c7b9452ec2f521085a5acb89090a25a9c88395928e464888bf10765c98a9208f1ee54cc39ad05e4ac8d93923a58ccb85f3cd7312125673a4a0694a50f0929e626e5e8bf05b41c06d530db52c2a44f8fe22441d0b0b756c9486d98e2ec598799c607f3cc6da722c21e6a19531c625c5b8c717e52c5d9252b64049ca6232a2dc51c912225b498a360fe2f4f708f08f2843889925251c4084c96ea2882859a3273aba0f323c42c958f70b112d2cc909611212846281fa227988da629b88891b58c1e6a99632e667ca89472964c47495b2324050f08f2ec4dc8c9111ee5ec908c720252d430e72365f8799062222ec58879b0e254ad8b318e2fcd3137216444db0f310a08c4f86997614c2c4811b617a5486997e17a5b85485d9423f8888860ca4046313758c4184493a176638414bd54c54d1b41d6b33e8890b12e21c8085ea3617a8385e8b313429883a320b32446911127431a5e97636c17463c7f2a45f84c8b115250cf710723a42c808488db4449c8369325081eead8da2fc648db0a94652d16e17a4287188f2625cc598bb1312864b4509111062dcf32964148095b256bd83492a02d9e6624c98bf2ea494b096513e3144ea32176545071022843cd2b12d4047189492542c2f464a921426d841cbd2dd4512b2169082ed0716e6382a4ba8479662fd192c6214509112b65349c8c7106404a592139d4f)
(k 9 43 0x6c85ea8a15441d2d16228a9c8c7a425cc2f51928e5248e83f85d21653d1126261d0b18a1fc568a9272524d88e931a4cc38896b2a5445254125224a908a4a565940fe9994115a4b5110e92544cc95863ac6558bf12924aa181fcada16504558552422fc2d9432cc41cad9a607f18e859b60d28d8a9899a228e96d14125a274508db0da314ba8e9236174a4879362234b29392425449491d286a2899a6222227aa196b25241cada1e0f321e888b315634cb28db18a25c7b91b1122a42b5494644446994f17e2c4a98ab2365057314c2a4ca91d2627189588c8a67386c8a8a8a2ac31c7f2ea5cc568b2a6216e599191d28290112217a05ea8ad08851d25d4a69b142c534910d224a9096d07b25aa49732ca2a64853923a2c21d9472522528789285e8fe5b49c8954440ed5112b41407f4dcada22414c397329e4a47b92d236a188397e18a5449096146443c4b8c72ce5bc9595b1562de598bb1522849c90511153c7b9211c62fc9691b4c431ce72021760bb444738bf274468852022a439d051014b4254d90c928e50c3a88d1222cc42cb720234c638e71c64842cd112f46a53909d2223145589128a4b4548258c91221fcbd41d411841a92dc56a023dc4454105d1fc31cab13d1b41fcdb0db16b404a90c71c41fc31c79284a38444bd09e2b42d90f1523dc43cb30ab236be825a822228c85698e06b504a6a7a222748589b651c4092223651c799532162361e63f8954444dd0f0ad1e68c843c4b2a431c488e91ee42c54a9a0d310142c4b4f407e888a136c40ada0910ba1523f88d0d91e56b0f739c2f487a8e1ce6288d98e18e508ab1021d2364b70a136d45083a9e0f28d99530e544bc92517a2ac9493f1ce1228c8a947499))))
(br 95
(k 8 25 0x59c4e91118a0694f4e936c5449f12356c4f50517a1b66388191e18e16a4f8a714a4ad0113d21e5b8819661a627cbb09b9b631cca9732de54c5e91118a928309b21a6a39290d32228b860c9194f27231c2996b29658ca992936c419311664ac479172ac40c648b125251c55a3617a2ccbb9732561622f4b70bd2ac6c85b8d914e829070b615623c74a062462464a4e916e4f840c7493e5d82ad23236a489194351cf718a40c8c8a510e2f4a0a362cc4889b9473dc90858aa231c2c4bb0bb4ac23cd927a16a3144a88d14a2745d94b256594a0917404948888afa365b85ba0a12214cab0d91562cc7b11136ce7)
(br 105
(k 9 31 0x16a0b10b129cb51d22145714204f94a2849f9e6408878f626e9184089f12929ca90db21e3b85d9111164943c93328e4f4348712021e6548e90872642d4919b21329488110a234650a710a1c448c29cf32521c4348a10f67493a13259c8389f2964f48289d24a2044691e0be294414f346c718839112961b2439251762c42ec9294716227d4523638c9497a28e2649483297a4ac4e93d1c68b8294bb162224a786b1c651c1786d09e1ec6d8a70bd10e6c85f25c16a23d072ac27a514b28e929c4f84d10a8185f0d24949995214e9f9531651e42a487079162a48a4a5226e8d87989909943c8896a1d25d92113a14e2664295621e4448d8673644444f91e10f27ca11171564f4bd10325c16a7d8f638c4fc4c8b290e1b6445970f2132b58bb09923c5e8284872229182d4a908f2ac7b07912e6ca0e62817c71a3644421d0f11110f314e9087494444969b610113a38cb514e295071012b64a4999170be5598e15b43c7d89713e36cb3)
(br 99
(k 9 28 0x26e2d42f94111e4b50b2862ec4fd1b2ee132918571251323645396b04e54c8d84f31ea785d8fe1764182648f29a2f4d784737e2942b94b1065fca7a662165bcbf8f6838b309908f49498943272282282478a2a7a52cbf83d8fe28229aa29b611e63c4f41c42c6da2220e8e82f52314e5cc9291125a4a51905ba0e4446d92514e2224c94d0fe4a54f0b727e4651b38c4448590124a20c748a5a362d42990e1762662b6504a592529a5fd0742c63d6327e5bc2ed4f04ca464dc6c93350cb988314e4f828a9293938c889190a629c5654323a3a41ad1b0e325c8289f0fea382725252311d46c8c8889b624627c858db4b42ec968a5515072664c4b98b357c27c1fc90a4646c9488da7e13c43931166558889070b753c9e92d11259c418a515a4646c9012e62f45395b2862cd0f08791948c5594d0b32328890510546ce712314323ca7a7a58448aca63ca69251062b6b99410b74642f8a7a222423f89e9211ec4452d1ce46c4f90b2964147490f1568b82cd1b1472ba53d2311b59ca185951756429a5ba42242534bd1174b4a484f51724252448a3a52c6d9250ad047ab2928a4b3a8589095943c20c4b5231664cc5b8878a636c1fd0524a50c9e9d211d5842aca113e4cca092517a272919050a4ab285855a420a1b3a9095f36438c6ca5a2424e4ae9252164b4a593d21e57c4e9412dd07050a4a2ac7392322e22e9c83ca0e2964cc6b0a736c488aca0a216415010e750c29ecea424c42ca9e94b23627c998a5a0e4046292923a5cc908ac9ce1768289093a2428596e29a50d0f0b72462829694729236ce9514fb)
(br 100
(k 9 25 0x8e90b29248c102539b6244908d925a12d36d450b14dc8c89ba1e4e422c4ea222f427e8397305e50c5382dca293a3644890517c1fcdb12340c14ea192e13a958274bb3ec36c4f04096e42c81a6e16e9984887f176458274a728a21c7d88b10a25c489970fe294548bd43cf30c51a49e9190bb364a292d1122865883b8ce42c5483ecb74cc5b47f3cc3d89114a27c8f04396e56c858a911e27c3f83147f17a2a49688f2b616c85933206839562de10e7d92d15213cad8ab12225c81a3619d25a2ec4a8fb20615c3f8a71225f4a291b26642c5592b3cd1702b92e0725b96d282254528a91f624445ca705d05d2dcbd1410ea2f52311b12145c839112063187b0b742c1f69f88511e5582a4558fe6d883885a4a3ec18c8f0fe2428b83da0610a3ccdb17c364908910fe2a4528a106a11c998a71f622e4791b13c0fe539162a640c25d171420f24848187f13c1fcdb11629c8738c3ec2b8859c614c43d5f0975042dc8b26636c488a90ea40c4f8bb0fe59816e2754523a4c41b9390a622c889532ec2048188b0f62f93711e0ae40cb31f61768d89f21e36ce7)
(br 98
(k 9 29 0x2061e44386b16651c459e62243c8990ab5448e86ca221525090103f3ec8d94b111484959ce42c838798799ee2848581f05e0fc4e8838be22c5a8990ba1669187925251ce30259ee27c8b95b29e50c7d89709e4048896720e4841e648cab20e54c9f899252719470ba1e44a8fe10e14527cb28a115239cf704f9027d839cf3254888790e754c17c9d25246c719762061ee5e921202204a389722254c4e9290f62348b9d22062cc80921292444b59290f22842a45986d256152799ce3ec39c4c9071fc13c479163a4b11232228789184796653c45d2b08f2428593f1763ec1f85d89490a4f87722243c1e44e49b94115683842a2e4f4948b0a3a46c8c850a221024a85a93e2224584597a10222ce909909d3654513d28a8785a9627989891908f444b284294f4cc444651111ec3654116223a4c85d8971ee5a8b29f60832ecbd38c21e4c845a2228aa08b51562ec4f52505da7e95855a0213e7d9ce5b87d8444d90f7204f308654c4194927e43c589030fe5388793923227420e40869142594588508ab2d44b8e321e21e2844c9251c65ba2212a8585890f52442c43cb71e4474525193dc22c2e83d96a25c3a93f0812147486714526441d5f1592ac2843c8a70ec6150f40c10740c929ee264514a7216206878534e925cb58508d221ca09522ca9485b8b288b4449587f1f64a4878a939cdb)
(k 9 33 0x5f2dcf324639ca091b20a1ce4388d0e70589c6584f328e7d9330e71f61787194f2be5388e8ad4a43ed0b014d073ec928b52024449893e0b70ee1a48d9e60eca994116a0693cc9f20647811e79911262464538859324ac4288c93f2224c51b2022027396e1d421471079a8a7d8891622a48187f07f2c4918b50ea28a2c45d0858bab785884610c3ccafa2e11a2c4f706614f48c872624448f0c622e13341ca39f60667b8a51452d4224852224f8285451e6214419511b25b850cf74a43cc7b8c21e62b45b94e0e20fe9494923256c92903256224509ce10e20e7d883a4658ca18b71b220c3190b0872323ec7b9ce4451b0f313f46c478b110e4acb3aa65d842c829e6404448b11521fc818f74dc4889888e9e65aca99512420ccb7873a2e10c3188324656c8c93325216e808a721641c8895616e16a3cd3f13f2a642c478ab24a8385b9420a9284fb12127a2a51707f17421c908838fe544a58fb22420e19c8f0b61843684f2c44c8a18f321663ca389e9f64449889f88d2c44394e0570ee799230fe45849517244e32f420a0fe27c5b8b5a0a40c22d970b72941785b85b8ae4788c90539cf70b70c2948464e7404998799f60b523c468611425d8798b738c8897a28a2f9662163eca38892a6404889192564cc838a726e20cad90310e16e39c6543c4e8db)))))))
(br 142
(br 135
(k 9 28 0x2626c8b10d659c648872f6146628f70bf36ca59530993ec2c49e8db34c31465a2e1b63cc459971535e44b94b22e264cf1324453716a4c47d8931ce48c6d8bf14b3142d5210615441c4cb0712a24482e92a1324884dc4f4d35bc33c910712f45f9a50db52c5342b14658832cb518a3ec3892e08ba6e678bf1ee214918239964f4628799b239ca90bd0f7266589213a426e2968898a4f454ac2328738749b6364124f30cb2642f4710d92c4314b30f33ec3cc428a516a5ac908678c22cc5e9811966986787998a2f434cbf2c232c54d4b15c3143cd311f654ca91310d91966289897a3ec69a669485e8b518a48c99a0614e2521329e94d20e444d324228e364bf12223422e5344386134c34ce92c45085394a1624b94b1173dc0fe698570f6244528f74cc5186c820ac09e6659452a6254a58a108518a364f70da25c588a32dc2fc62a4617e26e13e999290ea628952ce16e5086994a24cdb062a0e29c34cf33ec40c6d8fb324324e720404589e28cb28851122a4cf0bf25cb58cb2ce538539ce16e7b92315353c5989195f28639c6296a1213a4989a62461114b4cf16e39c990ad99e2d45f8cb16e4dc6294312d39ca9890a7e8382a4f71d250cb3a6610a18c698b11523cc4b9671ce3dcb795329e16e2d4a78bd18a2fc499291cea5a2e0f329cfb46c4c49b9430a5a0e39d232a62465992d1234f469993059a969484dd1b16e32d171461a62d459ade2a628c3152336c16e7b8c516646c699433269983151b25c2cc4b5331b641ccf0d31263dc5193319241c28c8bade27ca709b99e4cc9888112214a4f4d31ee21c59862a4639c4849f19216650856d332d65182f46509198ad78cf1921ec4c5331425b85b9b642828ca10c52f4514a73ecc7)
(br 103
(k 9 25 0x1961594ccf314e46d3717634c3dc458c551414e8d9c6264232798ba16e4645d8c514254c931391d220a2c49f9e6948539922661c64cc9892b2c4598b717e292519670a751ca587192e2ec7385f9d24651107ba66324719b613727e799451ee92831519236444538d31c65583153314e2244c8e927a4948c8db31c4e434d251461a6968748c50e224c588d91425e429d2d1ce8d8698bd18e30e71a4212638cab11b32c51c3f8a114331cdb1430c52724b4791962ac928548c639d4f08da9e32c9e97614f46c499ee1c60ae26ea19a6484a797b2a22ecf305dade3dd2b181284a997b4e43592b122302a293d29250c7396522254490845a5a322ca9af2ce3a47ba968388385e9a61e45393127e1567b84997e22c4b86307b2c41acbb16317b4ccb70ab20c2ca73a8610a1ec2e8992fa4fc5b88b12e10c65a6e2421ee54a5211b39cc9064b022f55305085b1924fc94919262498631ce2ec418a72666386985e89125a6388b09927c34ca711b1323f858a4a10a4b8459961a65596738d17)
(br 95
(k 8 22 0x5b8b154511314658d918e39c444bb0bb4c4b50afa0e40883a3215f204439521ce9c83645d82e9625a9471d2c387b8f353c948918e741455831d1136c1e68d8810ce1c4558cb40c18a918b38c541c2049f16e50c8c85eac23246d85a8c939c988588d92ac3653709131c949114943cc39cf71261e68196f04f2dc4dc9f1a654c9f8ab12936c638364c50f350c484bb0cb58416c910bb4443cc970f32c616c43a061b6638ab1870f34853941c41c39d4309736d4711b10751c9f85b1967494e2860e210232d434f4ce8b091b4c44f432c7159c9b84b8e725a59ca5a522ac4b47b1031211ec1e6a29632964e4909ce6288d8cb31c3ccb489119625c539d21313cc628e915631c9087b3dc22cb70d3286464b095b16e18c959872525ccb195326231c32d4b51d17)
(br 79
(k 8 19 0x2668c84c905081314f717612539c718cb40c464b507b9e64949f8e74e44dc739f609b9c68293112228a92871ace13273865a96296948214e31769085a9620c6bd95f2c67d95b27e32cb993313252c4596e0b7494a69333dc34c718a71314a45947398a2dc22ccb0811628185baea27e7b8718f72acf345c26e638639ce2c4539034444a4798f7196524598bb2225146d9193a440c7b85148126e0a6558550a91ac5a89b96e628409b226e64836d37156524969051b22f4b114327e2c29292d1965d8918389f652cbf88326e3dc314db1564fc4c84c96e29c649c626e2464291714b49457d430e31b652cafa7e29610a90ac20fb60c6c890ab64947ba720d638d1131d07)
(br 63
(k 9 32 0x1b64298129a264909391c617a2cd052a622e8d82ee6d8b34cc9591b3021ec4c89314a38cad95340ca19230db51c17a829b216b32c8b94d2424145e86da0618a928d90cb46c3c8a516217a599435fc5a95f22e55949256484a99292624dcc38a52d224c9184c4a89751267ba32414a18b12369f846d0334c214bb0999965a43c89114a2c4509492864849c90524634c5d93f3a4314fb085324132718f71661f65588da461f6928a4a322366c8719962666d86d92e14a5d98e0b114e4943a4f345c499491b2b78718db19651891a2224210e15c558bb1c6156638909b24453908ba724954d1522d66588d843a8e958909532562ec7992e14928e9c8d915225c958cb4f46d8438b2a2e20c21c719495bc748fb0871ac314f30c72ac659671b6a2821cd317a32cbc8c51e62aca992b40c156638f32067b82ac5ea2e2a4528b519259caf8d912616a3146c98e236ad8b79032363652b1463dc09a9599610e22e8d8a92f64ac498fb0d329c818f7192a38818c536d7f0d329a5145155f1522ec8d8a3a2e24c81a8611714e71832c87514a98db14a272638f322222231c49a861961968192e14a5589c93d19641488869a429b89bad61627b8b695f2425aca18ab19631c9289cace48d1b53c1265d8b50d32ac57d5327220671aa2071917314ab14a174298b50e22a45886d9d218a38c991033dc10e698ab1961ee719e61a66c8285451d2314a89111963246397611724a3a4d351c32c6d8bb1ee1a65a88328661c8c90524d3f41c2ec7983653726248c92a362365589199636c24a9c9231f636ca312126e948498f32429584a4bb5442ac5e8a32a23644994711932c638db2467b846cc519228c918db40c46c59d071252ecac9212522467b9050ab0bb41d031253242d4db11b2062f49b8b519232ca74fce7)
(k 9 34 0x11731cb78b512e7188912229c5587111626474925162116798a905085ba5a8b8e92ec889190e340c6c8b30bb20621c6c92112e1c4d311717612e819960fb31d2311b4ac6d88b8972324446c9231b6a59510d31b21172dc5e8d338c31ca71d218e6b4c50439a6818698873cc60c318a914e59c5299616e3eca38e32a21f64387d91724c4185d0c719cc18718e229c364f312332c102438fb28669833a061174f48192e5da0e12331c798639f6998638bd0539962844c91b17a558b516236446d471073144cce30ab126b384b9192cc46cbb0cb1973146da0620e18e659d219631298898a062f440d190bd3cc3cce90c54ac56d2145cf713305b98e29c3ccb2902324548910f340c928b10b126438c5b8cb1522c4a12968b8ab10e3a4a89111b606729c718799a61e68b83396a1c41c4888ab1b6494b709746c4f424d212222a4cb08d8ab21c1a497122508a58e31b6b385393d3a406134d1b1522445b9032640d328474a2e2ac6d8b529614e6c833a4a1568889131d070d306736c798bb4ac23663a4615626410a6294e2dc918751123cc25ccb11b31c45d290b72363cc9892511731c495231174a429d2b2ec3648d9294dce71170c508132c298d911a5b9250972f445c931d21c68c90522216a32d370cb40c32c8515224440c5d95f29c45c5e9a61a64c8588b70ae2ec818629e65449485894e59c870d318a2dc5ccbb2ce3a4a891151c2dc40ccb2ac40c649051564a4699b61a63cc8c9032522aca78c90db32d2b05ba2e999230408e91424944c8b129e8b8b528e22e5d9231314649c8264f341c18a819b618a3c84cd174a44cca90bd2442ac7193128e48c959b220e9b85e907414f713d3f))))))
(br 152
(br 139
(br 125
(k 7 25 0x8293d2dc928e91c62f53d0b7414908508bd4042b8ab08d16a2f4610ea2742ed3f1d229c9284052146cc705da7a46cf30bb24c4a8e70e913e2d4498a91629485691b12638c5a8fe1424042e96f1521fc4a8b116a3244fa1e28e4049e8e940c2f44f91b1d224cd3)
(br 121
(k 9 26 0x21e3dc2c4658f72a43a817aa39624ac8d92e16273865a5227c5585b84526e4285b8cb4842a4930b727450c7b88d8f753cbb206558bd28e4e42792127a17a4b87712a2748889315a2844289f1763f85b8214cb43d3302dd3f0ae314cb11616e6487f17a2ec4f9c62441472f4629624e4428a10ce1dc558cb1764cc4f849a52698629652523a47b93d34a63c2563f9ce1165289b9a52c6194969452dc908549921a65589d12e1a6564908b193e5d85892238c12e3c8911a60da18a4f5032722c65d8ba12e3d8ab13a2dcbf06d1c64cc428bb192484bd29c32c27ca10e31e48d9451623241164f97a19638c970b71ee28a62abe192488659ce0ab1c6628c924225c7f0ac99625c7ba1e16e25c559d229e3a43592b26e1e4284c513a6984f54526e20c3c8589653147b8ab0a924456d110934a46587516e2346489e92e1225e89d2fc370c51ce0fe5e89b92e0fe4a92b2662749483fa9e3dc2f90f11e079314408b12dc2f4e30bd3a42341ee5292929a2ec812421c43a8570f624c509371ce2a4204908a10be254ab1223a443cbd32c43c4e82ed3d2ca2754514e2345b881a6e2ac548e709327e949210a932c294bd0ab17a234949d212e2ec54a362be176aa87934a6dcd88a52c65ec358a716e25a9e8370a93a4ba85ea1e4855b0b19622348d87b0e24885ec4787f1d243c558912c440c9d0f65845b8c519625cf72fc61)
(br 113
(k 9 32 0xb72f6919252a64cc56899a9a4e44882723c96e5a8499562425e85b9922c44cca923c17d6316f0fc3b828454875102324588f723c3197629e2dc670c722c53824a918a2a725942dd6312d29a998ad1620c74dc7b94eb78831564f85354f24a4b8558a51622f4998ad40c14f28e5ac9f2f64cccb2ce4f458848c9f2dc3b891a4a2667b8a794e0064b95367c16a33e9095d2dc2395b28248c8c9370bd61c2f5250658c767c4993d0cb3dd7b0b529e8193350c13e484cb34c13e638fe1892caa79972d631c2dcc912260ca08570f616e5389b8970fec78a194a18ad28a908f5b42dc428a91221acbd1a68d818e50d832dc3b92514e2a44886393e2f46484197616e998b10b114e818624f72ac3f8a192e1623244ba3618a2f46589cab29b88d89f34c2b2a1865a8a2f49689d464a081fd3910a82a7e17634c4593915625c1764fa0646c3fa2227e4cc908bd25a1849c8408fe444558a911129c588589a62224851b1161714b52511b32ccf)
(br 115
(k 7 27 0x2ec790ae174b389520a4e431d8750c31c5d9ee176b79961232ec850bb2b4588a70ca58ca98a294340c4949fa6e176679291454ac40c7b1112ac4a45485499625c3385fa7e2b44288f0bb33c8789114228a48c2955b34210aa0867b1e28ab395f15b554a69ee28a2d44189314a2f58d10f3242ec7bade0ba244b792912e22ccf8c90ce43c538bd18d2ecb10f74851b)
(k 9 31 0x8187f1422fc6789717a2945a9632722c48084e4d331a5d4ae92d4444e88796517a53434d6b26e5d4b39212c61a6c18c90b5294afa36202a982c53717e4fc909452a6a3846c6595920a6998e2069e96f0d329a9488195a2365b8564b389f0ce56c8290343c658c516a20a639750c94f44a48d93722254caf86713a1fc638b569490863867a36126658b517a57c529d22b446cb72729989e8a68bf32cd292d2361022954511b2dc318974ac1968793913a05728e31454a1e56cbf0ee324568b748c34c998b113a24c808c924658ca989f0e946cab05b0bf46c9e86717a2c4b187f1262b43295313a10a8897609f1521ec2f996234498451421845a8a52425bca992913a324588ad1562dc6391e0cf18e2acb71d25cc53895a661ec0c72be2a46358c419670b7314695330a148cb68126b984e973594b70a12be53c9487f2da674a684611443ca51d22445486795a6ad430b714a4585d96a15a2a45a8ab176504aa8a51061fd2b0b72c431ca712319e968498ee8d8638b709216c2e88b1222a43184e8e2286748bb12e5f82aca1a365649f96113e4cca386729a21456a0613f232156afa6646cd985357b6744b8bb2de53c31699a8e27e1028798711a414a68cf1766649c88dba24a4a29210a521ed5a860cf4cc8da5a1292364e4a395d50c2154d152244d09bb156c08284c08ae96a2fc46cbb50c9585292a234488a919e6eca692d15631811aa188525218c4196e46c5f8ad0bf24c2dcb514360446d5b1814ac4cccf08111a2949592e24424ca90ada66484af94129a2fcc093923653c4b8632ac46d6f5cc46c0eeb98a114e59ca38a520a554568c723624d330909d28c96d2de57c29a9994528e87827a7e14a5fb1e23629e4fc548bf2ad0332cf709190317e2a4f73062ec4f8ada7e33c1968d99d35648d430cb2b433c9d10319e58891a8e4dc50d292223245e96f2a634d25)))))
(br 135
(k 9 31 0xc5166244509ee48c659471b62786b0ea1b44889d1462396f0db34c3387b9471b66387b8c727c445590ae1472a4c90f32f448ca6a7a28e5ac9e95924623c4e8a31b619e628549925bc3a8bd22234c7f0db1e648caf9a512a2f4628a32dc4a5050b30933a42ba6396e2a48d9550a91b6798d90d932c36ca50b71524a88505b8a92863155d2ca196528b125a51c509233dc3a45497a29a9e85ea0a308184b72361b29487520a2a418e5b8db2946486293e48c2d8629e61fc518b117ac9833c6ca9a57c36d1117a0c26586da8e5ac56943246a58658339b68184848895f0ce15c4e8a351c32d2915a2be5151b0d92dc2566791a04b3244eab2252588a50cf2524f87517a18e3d84a51b39c4ac5e4d316e3a43289d41446cf7054842b4a605290ac9523a52d0614841dc9714f2ca4dc488c928657d5d1212742151107746cf30f31a62fca28e720a8194e16e2b44e89511e28c27cd309f29abb85b8cb2224996b14d16e14a57c919962545689d51c534a112229a5489489f2c448431d232f44b8a6a060c62526386396e2f4958b314640ce70b713e196a683f2d62745e90320c0ba5289f17a444518b11d4049a66638491e424c9d0cb294534a112e244888b113334c274a30c548c54865a0618e3a86395a6d96a0851453cc5b90515a3a47b96f13732ca711e52c34d2312339c6d86793a14e6389b9234a45985a8bf19248d1b0a585ba9a8d88ca2257c33d432b22cc699030cb22257c564b298b14e58d2d236798a587ba863cd2357461c2d4b74ac0ee32ccf26e15d4dcf324639c8d9471431473cc6996d2aa908949234141526997e52c2a45cd4b36d6b0a39e60f351cdb091a8e8194b25629a444b08e956c598a88db2c23a4959435bc5f83cc2f34c26e798670ee3f85b8f31b67b8ac99127a5bc6385ba52414908f712e56c958e729c3cd1b53c8b0b316e28e4e9030fe50c4987517a3cc34cb11921a66c92b0f346cfb)
(br 123
(k 8 36 0x4e5251d228cc5312544c389329658c495770c52ec3cc9f48cbfa0650cb78e310336463852abe53c9f9332562825b8db1552363a52114f17ea382dd5f32c3148193713e4954d08b33c57c7192326e5844b890a564fca59031522ed050a289d18e8294e28653c5a98915616e5889f28e36c6797f29a584798e91024fca88d926e495290a08a540c9083198e0c53cc559ce1c4488529520e931d3309d18e38c4a8bb0c72dc9312316e40cb51462b4584db1330750b75942a82127e1745d8e71b64dc458c2314cf028694a665b8bb2ea1d4738a0a363a47987f05b8f25f818eb78952044b95624c6781b8a71262ec5288514622ca90628c24cc5304d1611d29486d12a1d4559212d431c7105d16a488908238be1fc3489119e2d4ad32c4cc8193715633c5691b4b519)
(k 9 31 0x48c06128a819e636cbf0bdaca5744294b4646592d06ca0627c4897b2be4b48ca7e544b7818a7a2ec948444db40490881a0a17e5a8519c61467d865a661f64cd4708d94d4dc13d4052112146c184658bd1a624d052d6918e909c9f64653f14744451d2517e6380771fc5b8a311924a9ba6613a26e889a6176828829a52f2504ae981176278889162eac39e625cb78c720222253c3c89352c15d444f317e29c8ca7e2023cd29105484b399e11933c0fe8c9114cc9c8ab12146cb79872ce4045a9231f640d2b14304ba365e47f2b236ca494b116b7853aea1b263896ac62362eca58db12659d412ba0a35ac919591b652c48d3734617d394448089f0c751c31d4f27a4a4a88315192ce2c46d95d16a25ca594d272a288d93948417e1b253a3623cc38972b248c9493d242544a189f28e53cf306c99f2ea2f47989146c639372965646d9472a25b49695527a514909292029f8a592116a28c4794d0ba2045b9291b65649693d2a251ca793713e202919f616231490947494116495232862d4b393f0c197e5b46491928e18a6d8bb44450c8c947176494a30bf1465e8a7a9a0c54445a88f2ac5152b15a07f54c9189c838ace494bf0f34fc28d4129a8da0614d28c79963296574c393f2a250ca99292424f4ac96728e53c8092533c3ec3cd19414e7))))
(br 131
(k 8 30 0x27a32ca590b0d313e998a916a59cc089d12e2fc33a32ce32a650c5f8d34147383fa568b8d90a11a61a67188b98e54c738b196e4cc415430cb18e8589c94762419682af28d87985f9a65888297e554b78bd0d650c509010c64153916e3a44e4f72b25ac63869a664f48589d13e3ccbb1812164082729b955284959330e22fc5954129e5e49e88148c4cd511610b146d0f0bf15631c8d8589022843890128242c504bb0b3aa2af8bd15945d2d04397e404858e308131c5d93d26639c094bd049acab08cb4640919963eca1b0245d750ba284ca8ab3123cc588e7050a725e89d0cb124364830892da274c69192f25443653d34c246658f32ec1745d82399634c9e8c0a72b085d8e22c22f49701a96a142b088b0d934c2489d0210925d85e8ba2c24e4830bd1964b8638cb1c43654106b09339ca763c124ca8f30791c52d1813a521)
(br 121
(k 7 26 0x2360c24788b14e4accb1612fd191a648c5e89997626e43c8b92310445ce327e2329e8d0a722be415711511c623d2d0a89321749ca522cc29ce91613ec39c23d3d1ee2fca889d102388b892d2721882fd1721e4dc274c911e2dc598db1b25d446ce91c642cb10b510234c204cb07f3645d865a522749f88f0d917a32c6985e9761b24b87b8ba17a3889e9d2af88b92616a6d8739060e75bc8b85b30234c2e8b54b521)
(k 9 28 0x4c85d93d1622043c89d26e39cb712146420a71873a6e4b4af80c8d917a39c4b8b73ec38d191392ec4e44f0b742d19286204ac893099102a092d2524848b88c8be232718afa7a232b788b9434e453cbb3dc2dc738a725a4147da7e1f64e49f31c16e2367b8d90f629c55929055a36498b325a2ec4e53311b42cc70e34647392b40423c739920931211f65092d1ce638b10e73244cd6f0fe2744b8a943c11e2642850f46cd30a087914e45c9c9ee2cc548d327a25c5d97e1231ce5b9b617e404538991a643c5d8c940c2568587b89743c2dc49a3620cba8e71611ee8b85f890ac29e84acf71b69c8549a609f25a4cc4187b13225ca127e59ce3091a2e39c31c5a92142c8f0998a925a9b96b16a5d4739295e425a57ca111e5ec38d6b2a227c51d0b27e5645cd211394f45f8879b62be48499ac239c95a0216a4f4538811b62ac9f92315222e5f89721e818919210670b66388b1a640c38c974641344586908e2d44b8930ba4e48086708124236c5b8971ce5085486a1c642caf82244f27e638d320622e4b87193e2fc31ce709208e0a4509023c8184792022042f8971164684093712e2d4339212024784851724642c6c8e309c96a2649188123c548d32063d89088c92127a40c4ba1634c7392343c2fc738b512e264830308992564dcb721e40c4489313e04f45c3dc452ec548e72a212e9089b97e48c7150ccb04988b102878b708d97a16e50c85903272658a708b20447865932196998ab13a7b8c90a734c21e659b63ece9)))))))
(br 82
(br 137
(br 125
(k 8 25 0x24ca927ccb27248c518f32162c411e649b6252484a28611164e4b30d31e632c8715a0ec1731b69893927a4848f2164d41d8ee1a6938bd5149093f07e1c43189310e15c4684f9a64e4648b115a8b95308599645c810b52740cb45c9992727c498ad1d20ee2b9761968d84792f2ac34c7f1350ad0e223c15ab68c69c8b30d94ec4e89197654c49d170b315c11ea286315a4d494a1610b32c32c948851024cc85917264ab14f6645b49117a0cb0db28e478b683912e8b91d2663195727615c5da8619612e859a62864e4a321e0bb0726588b1462f49396d12234c32d0b0fe47c4e93e0ce4fc8789114247c939c7362404909312868d98e1270992366c98e23c4f87b1062cc132939830f6234488d927654d0125e57c548978a323a5e85e9e615aa188f9b611e6485a8ab24c2d49d0b32c4e7)
(br 90
(k 9 32 0x930db0c64c844a162364788da4e2164386b166638490931662e8a90db25c8184495124217c9888716625c6d8672ac23c7b058489272838971ee174bb0e31b64f8478893a423c4fa220e92ec830e328c264d902f49c9290d6479071b66383f2be45cc79730d21ec444ab20620c338d927622e4f84fa1e087364a30d92ccd30bd15638c6d8893cc4043f85998e3648389314636c9a8a939c3dc838908931294649787f24e50c9fa3613a7391707b23c4bcb311b44438c5d93b2366984792921c1ec888c614639d030a31a6958c700d51b10e124948f66d82e84911e19c598db11946c87840ac228c47c9aa220d24444e9767997e0ee0a91dc8b9511e67b87b1014bc3192912923c9c847931202244a897e11e2fc6da3e09226e47a1e2524c42093550c5988d90e10e2fc4b91721e2ec3088f4841b62ac9192f2724048b9471c63198e264c711257c478812a24dc3d92315622c518bb29e21c79871a2e0aa998e91664848787983d91e045264594a9122544ae91d1e64984baea22eaf89490e08f244e916614b53c7995f15f4fc639560614a48e92b266484af879a1eb59ee0912ac404871b643d0304fd351ac8782f97e485074642ea174f723e2644e50139c40c838e71660ad1105d91624c4b9071c61164444498e23c3d9421ee64495883a5e2a2948a109710290813cc74443dd330f72a431cbb0e347c51a1608f42c339292be54421c3385f2fc2fcbb1462cc878439b24cc31cab34ccb)
(br 69
(k 9 30 0x1ee31c24432ca12322328895f13a1966c92910750c2f44e4e711e5983f8c71c6938598c711e41c718c20d931c7191a28a38c51a1613e25c48d07216698598d320e0844e88f11238c23c612a447c859292a234c989b60f731c889271b65447990f0d25148195f10625c6c8d31ce4086d83fa0e27c4e8509122cc418d32ed5d0d315a18e738e91e620e718db0872ecab19215619623caf93b1121663b86588339c4c8e912e092569ee1ce8189f0e74044e8658f338c23471a0e166858809b62044a48d82aa3238c9389088e2344f890a3e2a4b484b9b25d8808e31ee36c630611072ec3dce31fc41c21cbb34c38c4f85e9261761dc9da4623c2245d89136c1ee50956112698919660ab444e731d4f06491f2ec6c8770fe4dc8788f16639c5196207388f32d1927227228c7f0ce1964b8719b211e46ca589328625c878562748f89491a12632c9893d0ee47c3f8e71c655c5598e0911b25689d1c640c41a6a26a08d39ccb2cc404638b313a41c4694721e27c94a4e20e4847b8f342c4a48790b0fe41c4f90336c09127c479962748d90b24e1fc738479562046d9521ce23432c9f21649c42cc722227438cab1b61b68799220e23c879a60c92ccb15ac65939122234319271326389092e4c4888859032b427cf31ee18e27c5f1271a61fc870871647486584fa0642c798f731e2646b0c71c642d1f0cb3244e8648892a415c8f92a20c3b85e8c723c2f4549ce0ce17a478ad13220e638951763a4ab0c92c517)
(br 79
(k 0 0 0x0)
(br 76
(k 8 31 0xd30f721e45d372521d44488113a2b4718ab1261261ce1fc2cc5b4e704741cb887baae4447707f2b4488738be558870792f424ce307f34c38c970ad1c61265e8439a64781dd2f1c641c408bd28cc70e7126818698a115a38c4b95123e23cdb0bd2a42ccf304992e42c47952204ae85b28a54425c2448f10a8c9292867b8a7a6a0fc388890c638c23c8197a12453d1b0d90d6224428811ee8788096121e25c3a8851c6204448ae12e3c8738859562f818c7741c2ac479a61ce41c2d82b92e4387385ea1e5184b90b1012a51f07192e12e8595a093216598bd07728c29e3090e4e45753507134c24ca10a322450c5f10b47c2cc8f1191564b8ad31ccb)
(k 9 36 0x46ce727e5eca894328e47caf90b0f216c6d88f12a43c548f707518e4ec4488120a15231c948492d65442d9110f739c4f4a79452be5445485f4bc1f88d12923c3d9392ac39c790c747c2ad0732c1ee65a060d62cc8d90323e43c388630c724cbd08917a2a4598fe1664fc479432be51c9d8db1521ec879a61567187b9621072acbb10712e34c988632221e638c38d110ba5f84b94224c2fc9d0ce4a441c2f8c929e284ab0f72142ec2845f84f0ce498838d617c2fc630bf0ba4b88723e3dcc705e9567384b9550a94c4c195f2ce284a18bb12f27e4084906b31c2a42d8d910a5bca593318e40c8592115c25c1ec4997e8f85f8c61211225f85d9024dc7187e12e7382fc930ea0868585b2be3cc7393f2064dc5588123218c3ba9e18e2ac3d8ce0f62acd303597622271881111254514bf1561dc508279264643190e0699225591f26650c7b86715224c25cc910a2f9961294644689519231c2ac245552fc24c7b2be18e83838cab4cc28665a06129242284cb42c126659011ce31c6b23c12a1dc818a915538c938889a65f85d94239cb105d8e32da18c5595f1521248191123217c2e8b111124269a0e47c25c7b063a0e5684b9e61c63b85099218e478474bb3dc1569794523a124909070f23dc4088d23e274a185d0e244458893192738889271ee474a284788f9024a48893727e5aca59e641c7384988f31c4452b1562226989d2fd0b09a0aca593f0764dc818690ee38c8c88d079a42408672661242d86b05710b25cbd1ce17c318ad08c9ee39c2b8632022fc498672ac3dc998bd23c4f4a185db1a6486390b3641c45f83523e19c7388f102124998851333dc6c8bb2a44048e9031024646c90e17631c5f91124242cd332c3246389314332c5d8a90a9286838b107198e69a72228478810ee20c568791622743f9d28b8a3))))))
(br 147
(br 105
(br 95
(k 6 22 0x41d2d46d172564dc989512422d45990f17620cad89d44443c5b1293a445c2d4e940c2046385b13a38c9694e12943c8193e1c62065a91e1472d4b71031762d54f08907b244bd)
(k 9 26 0x2222c44ed2125a1a40d6439b20a746c9489d0d25a87b02d51b27a2444e92129c7487b45c2146c92e10a45ca11291c429c9509722e4fcb29230b622c238830e216110a46c444e912e48cbb22e1c45f09e1ec2ec7d93e4084bc8738c41c5089727e38c364850d22449b8892ac42ca3941286174989192524844594b13a38c41d8b1d248c4f91e02d87b276438851e63a4a19332625d95223623c558891c64a4bd0a71d23643486b0ba4442090713a1ec23cbd1524f495a1e0a12f49907188714f46c828979565389f10f464909411625ac9889ca5621e38d1113d48c29d430a736c27c7109191e3d96611143c21d1b20a2228591712e21622ca7053a367d89793e2ac1ecdb12f12d0d636c8b12e111214a720a25e5585e9b28398e1022c25446d85da2209a5a94e1ec42c8316538ca713e25c3d8e3111204b390508723c2053d0811064c9b21563643658720a4bc8c93150420cfb0418f22863ec8111e908479d20479026c9521325391128246c6390a38c4f88b92e18c4587b1d21347d88d152208c480fc834444f85f25e38ca289d1f658863888a6638829c6cb122642c471131214214bb1452ac2045da3228a718a8830a225a84598e9684181c48f2642a4fb1162ec3097a31623c7483924222e5d92313a348b99431c647445891a224148d854a324e46d8589f61624f96613338c53827eb28d648c3893d204a78408be14ec38538d920c4bc3b06110a10a6c91e1c6348718a725a1c49193122e42c4688f2f2a282d49e902184468712c44f88b89925c204670b104a36441cb511e8d845cd929e55821d391321c45a8718f22cc5589f31c0e30fc831f62343088512e4bc8587b05e2ac4f976508989611625044c92f0a11c6b986124243c4f88f1412a4a888b254b7))
(br 99
(k 9 32 0x909231665b8ab13a29c448ad11eab8d92865949691715f10548d1b1054749d93f07b0b34e51f13336c4f9f62fc8889982ed0111647ca59434844e51d0ab444a988917e2229193b22e2468d87d9b67388f8bf2ae4449088f22e5845a8a74641324142cc4493f26248d1b27636cfb05da2e5654315929c46d370365013ec5ea421328e8bf2224646304cc7713748cfb42c2223d91943c2cc4649929625c3f8ad1125fc9d8db12346cb38998db50c4ccab22e4a4318a7216978a090b0bb15a7d85d94e0bd3ed3315b54c9f90f1334bc2849796e082216359561f648c4594127a40485a4220a29d1b09e112284db09d94e5f81748b23d0701d4b30d6ac92917a1843893b0ee2d4448ad1324fc5154b0fb0872649894f2662d45d88b20e50ca3a3e29c50c7d8a72524ccad88b0f648c8b93923c4fc8b841c8f29e5b8571432b65cc9b8b31ec1fc3ca4651c5fc7d94f2e64b539041272438538d947445d1927647d3d0a0a32296a787f46c16c18d232624a45991d2221428d89da162b42cc479320632645990e0f65389d83dae62ec0f8b545d2f0208bb12e4b4ba93b45cbc888a9e4dc2450115b2d44382454307b4649882296a4dca78ad46c4651f23a5f85653531e52c4092d25e2449191d23e4ec438b093946c94853a324c4a08bf36ce3)
(br 95
(k 8 22 0x10e04a3d840d5736c29d4f15620c3192305bd512c21c4bb1628385b88f23e2d88c86107b38c80905139444918bd1fc40c5d8ad20a3a4af88328a46483af620e0f63a44e8b729c40c9f24653cf710339c40c1a5192225988888394e908464ad20a3a42ad4f13a404888b30e31c45ec7b0e348c4789f1ce16641cf72442ac176a19472025689d0f70dc71a622744390523a8d871a5256438c2ad1b5842ec71a564842b420ce348c4042ecb29c6564b097513b5744e94712e29c9088d4445148889f2422367388f4e446c7b8ab12e29ca192d2dc0d650c969c64e4818a92424bc631d28b90f0b711e47c9d8e90bd4bc4f90f10e23643cdb09e0a7464808ce1c65d880a7208136d071ce17639c71a06444b5)
(br 100
(k 8 25 0x20a50a1679871a224848394e1662d8364a740c29d332829e9211f651ca09332161c6a793f12223cbd08f45c74838c7994e2ccdb0248db20e53a3e1124e84390a2a424445c8190738c8585710a14e45c8e91915211e98898aa246c339564844e8539b61392c230a8205d0b15d450881a7258423d2113a7994127645c428db22c749ee1c64445491f10a45c9711b1c4464e706d8859f641c2723d9c60bc3ed3f13147c2b921161274a712114274846ca727e38c5890723e13a90874a827b87d8e21ee4284b81fc5d29d170e922e888799111664bc9e9ce5d8464b31ce15245a1e069274888b326e39c9f)
(br 135
(k 4 10 0xf32425992310e479111f640444929)
(br 94
(k 9 28 0x1668d8fe184264a722251c444d927e22429c8f9767982ccf3132978264b745c2cc9590e22246d430f74ec3cd331414a411e59a4616e50c9085b27a52c9d855a6648c9b8994042cc8d92911125a504b724256c8091742c2dc2dd1f27e504488873ec16e4793e08523c2acbb25c3ec22cb715c0fe7b8fb1372322242b94e26447c9740c23c2ac7493d2025b84f0f221c4f9290ae418484fb0bb1064587b91e2cc46c570fb50c3cd3311b11e8b8404fb11b2ec404614bc40c1a8492d4544809320ea4f9ce12123c5d8508f72822dc549561569b90120624488a0e0308452ac1788b10758c4392b26e59c2e8713dca188196615648c838912b42027ba362c29f82acf715a45d410bb3ec474992622621fc8591911e2328083c88f2844bd3f07b2b4465510852024c94e14e284489171160fea7a221192cd4b23e0a13423dca291d2e64b49492f2eca083090a544988b307f4444c5192162d42148f020c792ec710990f22d4388612b23dca90bb11e0667ba360fe8f8439f61ee23d4b2dce3)
(k 8 26 0xf308b9e62dc3cd892042b83324620c4b91d10742c8091f22254c958b320608329c818b116e4448594146cb0b1615a7d92d05e6841fc830fb2768389c97910254495107272ac81fcb71f64d4a89310ea4ed6712f46c29d1d1075cc2dd2311744418445cb750429d3316a0b74bcb10fb47ce3021d172467189524246c2b445cf33ec889052165588d8539e64848f94124620c10e9793b246484af90505387612c3587b2067986341c3ed0b17c46c908c5a5648ca19452a627a4187b16e2d48f8b339c1027d8a716e39c9f05b8e920c2d49711216a4392f0a127c47c610f72542dd331660be9431fc2fa0e2caaf89fa764bc4748ca061027489f21620e9088c93d2722751f0c8942968c493911946d3129c3a413a539e646c57c8b0a70ab55d07166828255390d23dc9093312e1dc4288d9d2a088288b39c38841d5726616c7391b2b4db)))))))
(br 157
(br 95
(k 9 30 0x23247c839230ce39c39c9c97640c555110e757c25cf70cb5ec38c558db2f2a8871a8604898e889661961ecd30712746d49197b27a2749685b2023dc41d432a25846992127240c6d8bb2524987b92f25647c3188d9b60c68290f11b176838e707b95127a4b4ad21e818818810ce1e43d92109224247c2e9112365d848a1e20a949e62365bce912110f2349d10f11c4bc770f6224b588715619c5684b9e61b65d95f46c4192b20e20e404632221e6878498f353c20ce70f31ce27a8390f40c40c9791f23624c9090f10316ce90819e64ea320bb41c818e908e2c539087a3e46c40cf70c74e44d4e3135414a293d0c74b425d2908eae83cc792424748293913746c5891111b24432c9713a31c719a65382a44693732c1962ed430e32a46150146c9694b1052724c4b195326e52c9692325ebd89693f20252d190932b49085d91b39c18e838b62ac2a44686586e4e4244ab23a16c1186318e7b863a1e1432b48c91d27215c249451524dc55a062745d48ca2219640ce905b1225144392b27251c4496706e11c5153d0cb50c4e84394e4747485389f126879a68b8a302ed071967b93925e4ac808871ce40c28c4b8a710e9b8419b6102238b31261962046308389279840aa226a5843cc95a1e24c599390f740ca8a862467188d8909968b8808174a93dd2906331c32c79a2218e204348790971ec879290ce1c6808a30269c6548890cb2ec08714640967166b093112488851a0625274a320932c44a4f32722ce439111192ec8b8659c6252518ada062ccd30c71c64d48b9111ce41c40cd3274b5)
(br 99
(k 9 31 0x4ca32224b794f05e17c9088da2e22c5d93527a12ea18ab07193d17546d2f0e31ec4bcf70ae50c99a161662ed5f0d327c29e8da461114c47ba720e248cb6889272214a193d2be2868c8970ce27c458a747cae9552525648293324253c18d372de2043b94e4c41ecb310e48c8889f11652c4b86b23e87838c9790f2868d84c8ee4849e8f723e4c4a09570e22ec9c9b6132738464539394bc13c470a72ec9b87b0a125c3dd1b10b26a4fcb50e327a8f8a78be4ccaf90f0630a724c9f03197647c8b08d9265587b8bb25e4643893d21e47cdb018d812852328283848d0723a47c2a90b2525c4a093124243c698711667d82cce71c636c7b8bb20e2ac4f85f1f65188385d84f27e4bc6303b10c518318d64cc20e3190b22243c1994e07b29ce30db146504998e327c1eea192d27a1c68f9192424cc5590f45c264e716620a45ca192121e7d95a22e246484a28b326e26e71a8611a738991b66844e50726609646c4750f2625943b8750a32ed5f0af9b28288e9312420bc739330ee244448b51324fc414fb5e443d2d0a2a0a948388a716613c8fa7a1b60b543c569ee41c719331072867d88d1431f64b8458a727c4845097615a2351f10520e9c84c8e29a8a193f25a43c3a9354442f29486da3e16124c850c65bc988a317623e9193d1ce11238821a2e14e2868f94507127ce310743c59a320c9a7a4d4ab96d28ab095925a61c50851a4246c29d192225e44649ba8221e4847d91945c142448a727c9f89b89f0be838b517725e4f48c89ea822868b97520e5e4998558be14e4f89e1464bc28c8da6e7184f89f8be232838a31665d8908992de27a8790728245c9f8fb47d0b12f13d4a44497523250413d451c64fc1752d23a2328885392e27ab39810614849c82fa3652c29c5589313e828a31171f64448e8991162d47190e27a38d2311709e43c448fb0be25c7134ccb)
(br 101
(k 9 25 0x1462ec798fb0c636c49883a02124998bd05e93e204858bb16a948b30bb2361e61e6459070332ec8106d9e64b8bd0970ec4dd1710724c21e5444c911124b329c41c41d2f2be20c9192909e4ccab0971066d8f3216564919292564c53f13f47c9b92d27218c3d93325e28c29c9f38c14b2d44b9025bc4f8fb1261767188c96f26e24c42ce345c29d291661062d4ab1074bc2368f871a5e5190e0ce1564b89f0e32ec4c92323621e5a88b1f63cc948b334c28a46d0706329c41ce30871c425a8589326648c71a2e12142c24d0f1dc43c4987110651c1793d17a38cd30bb14e4f88b91a12b13e8788b24650c468d34a440422c9f2a43ec8395621e6d8b315c236a78aaa5e236a18e903ba5e9593126627a41521083a364848b09347c1428e9214fc48425e5492d2425144594346c6d93340438c25d4f3262629f835b2e5ec53d4323e4cd1708596a4dc648bd15a2ac808e30e22168b90e0859262545087b1062b81f252234648ad1028784852f08117c2ed2b23638c83846a3a236b7883a7e2368085590b45c1ec4b9171262f50f0bb47ca73dc1164088fa3628a5389121e1f65185192e22e5a8b3053a6655851a0227ce7)
(k 8 29 0x7b1f62543587110a2b5172222645e88ca5e4d4a189f2ec8594b08334c29d3f0a746c34c9726e3ec5a89938c27a698a720e5887194614625e5d8ee57c15a5585ea362d47d8b11462644e9ce0d929c4e8d316a46cf30f308139c4b90b0ee24c1d85722e27c949371f62751f11114e3ec699032cc2367394f2a65bcb09291c629c3b9371323ec8b8be0b31e616c569170f639ca712252c8189d1022a4498a30b50bd4a49f0d61dc8389743c2d42eca723e15c738711422b44089d0e32ac1f90f0be2544193511a2c4f70538554a72ae4bc50a0e38c5988d9212022cc959611c64a48c85f2b42b56912147c38c5b081106a08538e74cc20c8c9032d441c204989414644589f3a4388839465d90f1f6264db09e90711a3cc9591909d47c889371623642749111938ca7152214206464bb1564448b0e250444483a2e23213a5d9ce13a4449f0e73ec39c42ce328c29cb30b343cc9))))
(br 142
(br 67
(k 9 29 0x248b332c5e447c8397624c418b302ec96a0e2fd79252464748b313e4bcd321e4e432c8da060f728ec38bf38ca704dc79a7e1025d8e724640d792321767b8b313e4bc9590f13747c5e5292d461c4f5071ee40c41c7b8c925640c718a116619c7f0bb2fc459232ac21e8f98e07b96a6587197a132698e90cb1a65985e8fe1027390f13e1c634c2f5031e61ee2cc978cb1763a488a361762b87ba5627c34d0f1ce21e8f94e1d2648889031665f87185a9966385b8bd0a732c5d8e718e2fc748672ac3245d8cb1a64441fc2f4e941c2854710747c4b89b9ce0928782385920446c3f98e14219c9f22d4f06c8fe2344f8cb13f0fe43d3929e16e9790327e2444b8930ae43c4acbd2da2c44f89596a6994239c1fcbb07196eb38b38f72a438cc90a399639c5889f21e40c7b929176af85e8d312232d1903593d25256c5bb1638c959a52be0811225d46b16e29d192fc2ec204959e632c7393747c2727b8d32363245e90f20e7487187199646c5f92121e39cc745c0fe2d424883152698bb25a55c818ab1e614713e5d8ab94e658b31b609f34c5b97a39c4e481a3e07f2cc908910f61d4948a30ee32c4498e16e18e8fa1e16621e5b8bb0811fc8f89f2c4fb)
(br 167
(br 27
(k 9 22 0x2cc718711f639c588444b318e5e83f85390a1c4b70a725c284db13925438c830b516e25cbf07da862dc83951222174308770ea12e3887da6a2448791932c2fc254931b22c2448b10b120ca904b8b741c7d8cb12a0fe388830c72fc8c8b321e2a4d30d905b25c25cb10ee2fc338e706c96e184f709f18e4484a4c71ee4645888d1661c65f88d9e639c9a8a924c25e8c91123620c8b8c925234c838b71c625c5f9561b23dc3dd1b0bd2ac7d89f13538c909291022c424cd30c92548b52c46cb522e19c548930e254c589ee1565f8970bf26a718658e315c2fd431f617e8f832cf72365990f13e1a6408e740c20e5383dc850e214e2f4b722205e639424642848905ba0e2388b93e0e212627ca114e3cc948670ee6587191b22239c7b8cb20c45c6482488e5f88b8b10d22243883397e0e25484504494e30827cf311c5853303f8c2c483496a088538950810cb25419cb710a3dc798389b65085088e0ee589190853241fc830cb2fc5a86a1b63cc46cf73a4598448e7196204639071071fcfb0e325a4644b48118e4cc8890347cbb)
(br 37
(k 8 24 0x2240ec718c729c31cd31ce2c41fcb70971644298e10a719051d232c444971261766d8719e647c25d0f1ce508888a72fc1261dd932cc1a68d84b8bd15c830a70f21122ec8512425c7d88b1662c46d8b51122fc53a6e1ee32c5f8970ee2cc739520590719765090a14e34c970429764487d9521ee418bf2ac26e8d8db0d327a99846ca145c34c9e95b236142a396d2a283838d1720e7b82288b3a40d329c41a0ea186593e1ee4a51f0d318e2528f9f61f631c9b9ce10531c308b52ae50c6d8bb1a63ccb30b52fd3904291645c134970a719c7d8b116a10a238309520f24c84b8d31643885f90640831cb309f38c7b86990610a64831cb318431c750a119c364970d32c44483ccb52fd4b0b50b532c32c9709722c4f9330c23ec2ace70b326503)
(br 7
(k 9 24 0x2f48394323e20c4585a9b62dc17e8d9e62be818b10cb1ee6c89f1f61173cc9988311746c36d071d244446cfb2ec46c8c90717a40c878bf1f625c4983f94216c419a67d90710647c2b87108336c3ec431294cc3a86310f2fc18cf722228a46c6da06112364990bf16e918698bf414810572063ec8f90f13e1ee949661f63dc6d9920fb20636c7b8d92de409ce08c92113c5e8951427b83dccb4ac485171a620a3dc7389919625c6da6e48c3a50713310646c889923ec2627b8c92522cc5387f0851d25d85b9a641c7d83b8b70fe1243aa429783b8bb16e20c838991a625c74a7e2fcab0d30bb1846c8508830ea2245389f32c20e5d8c62c42ec7116614345cc909f0bb1c4bd07f05b2ec488750c607c7b8c919652d2f11714e5f9c614e41c8f91724638c18c9908d46c29c598fe19619673a1e20e7d8538851566d82d86334c29c4293e2dc41c13ce321e48c198e708d3ec908db0810ce1d4cb0351324e53511f444a10a72fcc7)
(k 9 26 0x2642dc5ba624b921184468e945c408b12842dc830b718e558db09939c20d1f0c70c72ac5d91212626441a6612e2c4648db254464639661e639c264c710647c818b11b632477117166878558db2522042ccc706307c2ccd30931ee3f86da0638c32c4190f25c8b17e14209920c3196e444738750ce1063b9371662422e87197e1324483a8459022ac738c724218e19c8926e0ce599965a86d8891ce40c698509c616a149330ee1c44a8bf1663cc9f2ecf341c46ce30e92ac2ad3712a4845890516625e5f8c909331c38c8b1051e66d849a660c62dcf70d31324b894a3e1ee41c20cdb2664dc59a321562864584597a47c7b8971261645f8998ee484264c70ae0bb3cc671372cd6f031902214998db0674e44999612e2ece716f1a687827c8d90a13e658991622cc7390f17e32446c6723e8194e1072ec6d94b16631c21867126112458ab10655c5947f15347c31d33081156748908e925c38c9987f3cc1fc63a361968186486996224d0f0ab18e738448719a6254558cb264fb))))
(br 177
(br 37
(k 8 26 0x5d85e8db07b32c490a74fc4191f12225c8390f12640c518519a627c11b2ed170ea5e48f8a327a5445897e07f0ec818cb1a65a82ec4922c58450d1b26443c4f91f1921dc4b8e73ec2d416432c8311a1149987f1244b82122247c2fc711d2122538850bb3ec2d4b10bb1f632d0508909732c610bb22c4c9022cc4fc0bcb38e716e5e4af94b30e3649191b20645cf70fe34c32cdb0e72cc45cc90f32ec45cbf1163ecab0cb1114d43f8538db176428490cb17429c7b0c1a6a0826993d1ac20e5d8d92dc518879660bb4cc6da3214e2725a97e1262cd4b31c16a83a0a5d8f220448893192224538f745c5984298e10a9589790732c41ca322227e7991b0c722e20d1f05ba7227e5e8639ee222538b513f604990b75e40ba8b97e11f1ee3cc8d8bf222b5a9616a2650305da3e45847cbd3ece3)
(k 9 26 0x1332ec2488b46c39cd914634c1e62497a17e9b8249960a9124990490490f25b93523e544548d32325a82ec4f8927da3e7994e2fc8188321e1dc34c712361e62fcdb0bb3dc2fce70f31d42325f9461a69983ba0a1a63086d90a20e36cfb0d92648116603f39c9a99214e20c54a6654c9194b1b261c9c9ee14e818db0a72ec4585dade3244ad172be1ee5985497e34c888fb2ac3dc45d0727a2642653528623e2d4e71f6236198559461765b88390f34c39cb30a72fcc711920a18e2dc991764d4558f30b71fc2d4d3079a668891b0b525c3dd0304716e31c2f47f1a65388f92f2fc4449f0a18b12848191f12224c6c8c710a1424c88f906224558771e632450cbf2368b84651f22c45c2dd1f2867d9c61764bc799371b614e5f85fa1e2cc6585d85397e2f469893166948a305392909e464698b70ecb50658924582dc492642622065fa364cc698995e42ed1f0698bb124fb1794fc22e4491927c32c32cbf25c4a416e5fa2e2de2ec4588923640c3d89f1ee0c66587529c0c65b8f30f61a45d45922e5a816cbb39c2d42c9461c432c879f627e60c3ccbf1a621e949330e23ec829b608b16a25e1ac8f9765392b1622543f8659121dc610cb089364992043dc8188d9324441fce722e22e698979172ec3a45397e1ce458fb2ac16a6586594e2669a883a8645c50d1b1192cc3ec8394214e8887d90734c3dc8f8598c63ec990a7126097a0e5d90a2cc7b935232444698e71fc22c4c9461764cc5985d9f622c284b52325b88d8b521e45cbf31c2f440d0713216e29cf7196324a58d30998f663899a8e18e3cca30f716a5589790736c16a638a724c2dc5392e22c47c5b8a71e64f82d4f723e5f82dc429420fe34ca713240c458970ada5e638a1a0a1423888c8ee2327b89ca3e1a65883592a32425cbf14346d1716f0a31ec8f8f31b62acfb38c23))
(br 187
(br 27
(k 9 29 0x5e45f8539a6324599ce4b47493d2724c4a993f2561028890323632cf30b52362b839d79232b885fa6e1ee6380fe8396a14e8c8e92f4236bc89aa0e52c4653727a10729d2b1b255865a5218e23241cb72062f44bc659292d4599320d31fc9b8e72fe31c648cb132458bc89914e4a51f0bc8ab0b638cd8947166538539ce4dc6393f24626e8fa0a1291292f51f1922fe5594b0f746c6593705a9ce16e659211624446da7e20e698c71030ae2ac3cce32c231c6584514648c5e9210e218e8897e20629c38d1118e4f8718d312e28ca58bf23262c8d8db2064c47494323e27c4dd294bd6b04996a0c2659230ee25c738db1921a6638b5a36142d190327a2cd0f0a89351d220c2cd196948f9432562442f4a311f0bd38d6f1a627c2ccdb1622a447c3f8d313e5d855a961028186383589318e2ccf721e21e738a310627c8f99614e31c418a313e64a6628612e658670e34dc50c9b9ce0ce63869a1e1c68f85598f1024dc6997e1962a42ad1932447c5f8c92522d4418771024f8428d34842fc8f8c7236365070cb1a674a2e27a4dc2252908943c41c811c61c68f8699b613e648e714331cfb)
(k 8 25 0x4dc5d97b0c241450d2f25225c638919ce4aca584ba322564bcf7063a5e4c841c7f2864dcd88cb3464a4a38e331e8d8889054fc1125f8e71161c4648b313e8182ec8147c4bc47c810f71467193929620e6993712b20e28c989372725a8c70f344431c5fa461ee8d85f9ce1ce2fd0310320e18c9f1031a648c738f320a2ac8d87722d6b05090324639c4f89317ab588b12959c22d311d268c5993d23e8784444c91b1061965b86594e428a189f97a36c598c71321c4648e919647c51a0a0c2878d30612a42dcb511f25e3dd390d352c47d031031ee4fa662d4838c74bc7b8539c639c5e897abe17431c9912f2242ed1f21e27c2ec2f0911dc2ac830851ce648978931561e64b8a910647c738770d343c34c9f32c5d4538912fc12f29c4189726e2d45f8d33cd2105e9ee2244f92111641c8d85f9a6748228bf0c238a2e1c634c5d86589716e2c471a5e1c68f8b31b620e648ab10731c27d030c739cfb))
(k 9 30 0x2b8f718e083694839052dd812463cc20ca90c752c1aca31b639c8188392e1c50f2324ac48c770a70ec2d45390210734cb10c724c32c890fb2cc124bb0cb38c559967b92e4a4588bb0c62345b8a31b634c6390f0659a6234b094e27aa18538b538c9585889f96e6c47b8bb18e3a43d8a321e8388b8a757c25c53af215634c831030bb39c4bcc714e3dd6707722c1b66392915228c4c8639c68f88b8e222e29c4c8b50c244840d2f14e5989e16e264588ac83b1ce5084724614e3b9331261e68f8589213ec3a4c911b1564fc89146464818f711f36c2050f0c91a64189f94322246c5188938c3cc6386c9c650c498fb1b62a52f0e70db2dc711fc41c34c639f650c2a51f16a21e21e7da521068c834ce325231ca58f72423a48c86b0ee20cd8a2e11241c948c74dc9f05d96a11a228a71171745d491166236152c4af21525b8698911767485d8910f63882ec711663247487b18e0c91c47488a5e4244a715628c930f31c6126228b712e40cbc90f29628d1f0b52f25881d4bb444bf)))))
(br 162
(br 167
(br 101
(br 67
(k 8 25 0xe21242d9612724a4698e30ae22411a3897608f0dc831423a42284b9320c65a83088091a2528c85710642c6989089212e9b8810d31011644892d26a718f21f62cc5b9b20d3204718d91562cc4786c9320f2248409222024694e1011e41e45f22e202508e311a2548b46c8c8912961842785b17e04c738330ae364828831263cc16d0310718e9185a91e26a20447a162062dc3dd1945c15c63916112558ee1f615c598ce8c2624459751022465582e96a3cc22c491411f6b08364b726a9c82b9d21ee15c57cc723c2ec9f0892fc67)
(br 47
(k 8 22 0x832649714e18c2d85393e42c6483183b96a488538ce08338c7390f1d2234a90970ee4982fc931c43dc538932cc18e4c88d126998718490ae2cc7388d14e1c43b83b98e3cc3188a18e7d84b81d9264a4348e30f22849c88d0923086c8570b51844bce323c2be27c811c631c205291e64e44997613e1012d4a71222643088d0d22a44787716624c8b04894e25c638931ce38cab0790ba244408bb1564bc8383191614e638a90a12024f84f9f60b23b88f13218e2fc710bf3a42fc124b519287827cbb42c89)
(br 27
(k 8 25 0x23c6c8c70bb0bb38c5d8932a45b83388234c838e23649083890b2362846492120c2ec5545c17e4786318e364c49331d24885488a176598549320bf20c468e918e1767d8bd09636497041932244b50158972fc2093313241c738c71b228424cbb1b61c65b8638c62cc5a8c218e23c7488d20e3cc4a8db16e25c7389122c5384b82785722c5f89f09306a4182b8e225409e2e8b522422c5b09f19c25d030932a412e2b8a114e1044a8b307640c5b85b07119c168c20919068b8c91ee31c2fc5b2662d45388b2c6718458b293e3ec5a91916636430845a3619d371e420c489562163cc9792320e39c4189f15612f3dcb508f544404972663ec2cca711a4e42acd911922c4046388b1e646487a6a2024cc6c9522ec77)
(k 9 26 0xc20c65a84998e39c39c710879525b843c8f0a45d8fb0e90e22344c88325c18c5d8b524236c4b94e15225c9f0c71763dc6d86911a1742d8950d920c718b30832f47389322c23c5a8e320227c9c85d12616a3497e0810b231c1d94e26422c9709715c31c7192614e9f8318e213f2dc830bb0a731c5a8832240ae538b605718e49a5e055224748b70420d46c894852126388491661c64a8811064f83082c84493e0ba4994e2024197e3c8152388d31d20e24c92e0b64886c8ce2cc0ce2287120c15cc721e0ae21e419260c25a84188f22c11e638c613218e5a9121161164486727c0b2458ab0761349785591e2644b89f29c7112e3cc818b306634c2088c88609e31c6726e0824583185a0ae5b84589218e1c44682f092094879120ce9f86386727c31c5b0a12041245992a11639c831e42a44089108f224498e904aa2e3c8ab09329c4f97e16e22c27c830c61162dc7497611e5981d88f1522ec930932664bc918e717a2dcc708b3cc3dc6389710b3a45f9563b81e12e1322b898aba2848c89107724c19cd311a18c3883903b98e9c82048f0e25485485b8f2718408338c71dc4d0811322ac499210e206c8908f12e2ac838b327240c698b718e7d845c771e60fc2d8630ce2dc248e31022ccbb09112e23ca70bb18e1ee4782f08211e449030a72d46c8b70b62ac3dc6384111236c4690715629c910d20b24b8c209745c738b717a206828e917e43c8c80d24238c4181b27c4b))))
(k 9 26 0x11b1f64bc2d4671022349a98e2ac8c98e4149e8870d316a5392f0d342c54850956485070538e346cf70829563dc770719a640c7108392134c41cb529655c8b8971ee87831d0727c29ce714727e50c9a9332462469e90b08738c1fd2f12125e4b89f0d329c7385e9ee2acbb11b0e24a850d1b2be27c9090f1a639c4997e17645c7387b97e588858719563ecc908f2462ac7385a91b4bc40ce321627c5d9661562d48288f31c4685d0ee2d49892f46c9590f0994648589f152192598491ce25e5f9031622ecdb06994e20683847880a065a90b19217e7b85f8ee17634c670f74cc2ec879f60ce508538892f42f4710d3264e90699024a44e8699d223c2f4710bd38c9591b13d43c2ecdb1173dc1dc4387111e598409ce15f42ca993515250c9989d27251c9f8db25a4bc959231c61c62ad170e23ec7399226e2d45553110209d2528b8b133ad0838ae21769e85aaea6242d5390988aaaf64dd172365bcaf9511312a22048da3243cc48db184749350491a65384dc87a32339052fc122479327987b8bb16a41c4cce72162f41fc1c4bb13a25ce30a1a2e46c7b8f336438c990bd1b620c8b0bd176748204bb20220e718d920a264879420792f44c9663ec11710e918839f61765951b071484ab9424a4a085da5a3644f4b310722c1dd190a143c48ce70f7102364739192ac38c5d97a6384e47912e1c64185d09231c558b28c619c478bf1662ca4a883ae61232849910f22e5884086922c2c42e8994b441c719052a24cc909190d242c968be0992f49c8bb25a5cc4b8e213d1fc9785da5a31c8290f3ec29c9d34cb7))
(br 67
(br 125
(k 7 21 0x121176838b31b617c798a396e4f58126a56c598a12822f44988f48c4fd2d0cb27c27e658d317a23c6394b28e2cc9b8b742c50503047a4246d2f11b38c11e8d8cb2164bd0113925a4bd2909f12e0ec5d8ab94e20427c9b8992ae8589d11b2a45b8799c61a62dc5f1530be558699012524f4ab8991c62ac5b9031fc64848ccb16e6385b90323d1704b8fe17a978c94ac1a6968972424a46390143c4fc808839b223c4c87f25e4f4e7)
(br 139
(k 9 23 0x56d1927a3ccb09970bf0404f725e6596123c464949c623238cbb12f40c32cd3094a7a57c9694e0d68d92362c34c658479e6484808e72be48c719614dc23c6987f08e5843c89b91a57c2ca7207f13e23c5d9030cb40491b16316ad8479ce11e2c851c9c9611262f465835a0257d8b2465fa0e15617a9e93f13e43c738f711e2d46396d0e342c9188182f8211631ec409a61963388f1210d44687109942c73a6e33a96865a022c46494217e2ec9690f19217e4f49496f2722649787f34c65a569791b0e2204878e72da57c6390321648c5849c8d320642d372e227a9085b9622167992d19d2429484c88188312665a021c6244638b723c2424e44f97a204798bf27a1a64e4ab94129624c918e332c5888f1ce40c9695b1374050755420e40c538fe57c2f8b51062fc16e8d90710625c819c60f67388d926272338c905d91b4bc46d0728e1a6a585dab614134c85a56216b78e732c2fc718e74dc14e978b70bd1fc739322be8c89f05497e4645b91e43d67)
(k 9 31 0x11b1162844489d16242c418d31d2af88c93226e4647f13761c5744eade38c464839411d29182c5234f432c9aa020c94fc638e31662c45d883916bc84c8599ee32c4484ca0e4f48f0f327a4e49a88d0fe7388184ca7e9588d84044c8cb12e27495a3639c918e95049ea5e08f16e57c979329687189fa561eebc95b27a20c588894a4176308c94844f88391926e4ac41d232c2484409292fc4f45e8bf2522c50f05da3640c5955d32a3dc3dc8d88da7e232818e32029a88dae21793cc9092d17638c3cab257c4b45faa613f5e4c292d1262f4afa162429e8bc93f39c46d0f15d4a4958ae89325a36464843d1b2162c4f71ce4a422cbd0612fc3dcbb61c4a42651b0d35bc81a5e16141c6988da6e27c4793d2064a461d2f2569c94e2ba36c249611d25444589f0fe40c4644dc9092f32c6d8b72aa2ee36d2b2467b8639a625629c6da1e26e4acf313a2563a4bb0bb2fc4b4b110b364464748b14a440ce72722be43c9785fa0639d011192362ec96899091174464f70cb4044b4d90bf43c5e8308b10552242ea424e43c89c8e925e2446c8f728248d5d41cb5)))
(br 177
(br 47
(k 8 27 0x2fc0a72048197e42cf32722cc57c2ec798832fc2ec7f14345c5490f12e42c36d0746c3cd2904922c2cc9d2660e31ecd90bf2ac14e8593f26e43c598db22e2ac508e731c41c8586d9562365993212a4e49b92b2364a44e8a929620eae9052162341fd4112e1c66385993245cb70206af8d91c63da362ac829172a220c959924c8b726a51c5994b21e574b78a928642c29d070b31c45a8599ce20c4f92d20638c41cbb0e73cc9f9f61920f65f8491022ac5087116e4cc878fb13274816a969021b27989d2062cc2ac5f9d224c2e85587b38c25cc734c40c0fc9f91941c2d92915614e6989f1e62464a48591b20abc82050711a244c387492e46d4715f3ec4bc9911610222c8d9ce1412042058716a40c9c8859075742fc9790316629c858493465e51b3dc27c3dc9489242d0f12f20e25e6991b21e9988d88b1614fc838d30db43c558e71661661165da462464e44f9070d64153331ccb)
(br 27
(k 9 23 0x1e626e65a3248cf727227e7d92b079a7e73865a0215648d030832723cc35a2e19631c8ba0e46c242839391f614e7985d9ce16e7b85e9322ce8d89b8d94142dc950bb2c44dce91031ce6d85b9661d21ce3d9923f8638ab0b732c9b88d90b29c9493d0e30ee9583ba4606331c1a8f32362ac4a49927a4ac7492616e20463890996264969332524f47383ba461968181dd1738c2f0cb2362ac53832cf74045e8839e62a469849a064a41ad1710738c3f10326638c6d98b1d25cc7990b2864a49e817a4646c7393707c4ac539071c63dc29c891fc26e8b93e9780c613a31c6992638a2e36c4f8b31563a41e4cb12129636c9591b1963b898a461962ac8ba8224645cb70ada2e1767b8b094e4bc4152927aae839d1720c12439c8389732c418b713a204b52fc4f8fb16642cc716e20c4b86597122e4a44196a3a47985a97e4b4284811621fc19624c4f16a1fc5889134c648a90bf274ab8638638e24c4a897a40d0f)
(br 17
(k 9 26 0x388538971321c48111220c3b87b99239c0811aca712631c7184192e2663b84e9d239c559291334ac41d031e616e9187e5e8d92461ac2ec739e624c4b87705e9425b8b10f334c2847116f26446c950d320c39c698c763c242699292462ac41cc72ae3cd3f0f312e1e6558b73dc34ce917f2cc3cc738bb18e20cc913d0ab9b283869a6e40c4f4e714361441d89262464748f713d132558b357c7f05b9c64848c87194e14e65865a062cc20441a4616e4e8c4a5220e7487188111734c5e94b27e48cf313715f41c41d2313a4fc749293ec41c8b8e24f88592b20e2166991b0cb50432d0516f2643dcb313938c25a839e620e414e707b90146d031051124f4a19075749985d8b718e16e0f61e4a738c2366392625c3b8a19ee39c2652b0f325429cc945c2cc8285da0e32d231371c642c9f4bc32c34c859012ae2cd611521744994b0fe2c45e8c933a1dc32c5b94b22e2c28d95d31c4b87d89312e45c588831a6388458d31222d4648973a455c9d0b340d0f0af9071fc4f85a87f24c969030db20c2784bc809232d4cb0e925c2ec4f87f11c73838c7b17a18c5592b21e40c484f31dc25cb709f0b5244799660ee4a83a4490319e62accb25a1762e9011c60ba8d82e91a0f341d391672be50c94a2e0cb34cb729cbf)
(k 8 27 0x2829f91b29640c548b11562ec63c9f0bb1a6748e70a112e234b704927e2e85b89f2962a47b8b11c440c4fcd320c14e639031260bc2dcab11b11c358832564a471a722366480f65385d0b25cd5f0e238cf309fa6e16a9092d1524e4989032664144c87ba52252958fb10348c8d99626e5988093321612212e50a2e0fe94894a7a14e96899ae640c7382851725a8382ed070b732c204972824dc958e92969084c8b71c41965393d2561c4558e913241c6991222e4f89589948c48cb34bc2d4142b0aba2c4748c909255c5489d25a18ea58574c712e5e90343c45c809171ed1b27e48438ccb12e34c234c72564148190f0631a68384156120422e9caba2062044f8453a44e8ab07f0891ac4e89218e598748e7126274558e31964181851b23245c2f5611d21154100d6718f346c3192b206308cb1c429c1dc9d12e4f4b70bb0ee20e8b93713e2ac4e8831623a45993d48cbf))))
(br 187
(br 47
(k 8 23 0x50c5998e38c4987b9e618e558b116a13938d171172fc17e798b54ac2863dc948e731c8ba0213226638d1b42c46d0f0f322e978224c71327d816e6d8c643c5a9330d938c588831ce24c79a0e1ce5482acbf40c4148090b18e29c9892d2424ac9793f0611e6274388e31f65b85a8f31c67b87997e4a4bb0b71b617e538fb266264e905585da425fc8da0e25c484fb25216e11e508971e69789f1074647488395d43c4b47110740c4b4bf0bf20e4985f8b711b31d3f0670d93cc4990345cd3042d8b46439c5b88598e24c31d8f1561dc9fa362367d85d9e613f42d6f27a1ce918538ab0ee16c7993d246979070fb1924f90306b18e4bc4c4b51f650c38cc920e1924f8639ee1c51705a8db4bc7b9072064649186710639c9988b4ac166478b518e8788b8e327e31ca390f0e34ac4655d0e3324b9864a865e4918bb2fccb)
(br 37
(k 9 24 0xfe13223c7398e1b627c50ccb18c57c7386614e4188392618e598549c623641cf310751c2ece90db1ce3cc658b32ae51c7d8e32524ac8596e1969693709346c798b324641c2a48b2423a4588659b62964b91e2465d92b63c2be5da060e331c3887916213e598db18132c32c8910625c8188b9764acf704799646c3f89d0cb36c5d84f9c631c7492b32441c8d92921648cce89323240c969731f638c29ccb31e4ac358b328e69850cbd18e1261e6308db1066dd1b15239c588639922ec3cc5b8a71c65cc7d9590e331c7396718b36c9b92b0c748c2251b32c32d0311727c1ee5b90314234ce94fc3dc202858b746c3dd23053976838858cb0a741cd30cb3cc34cfb0839a6958539921ee8185387f133216508890ee07e7d89f1ee1566488f2060a734ce30d31ee3886592927a52c4c88f50c2ac5d9528ba5e0bb32c1c66988f12e1fc408e707118e122479ee19625c449760791c47393a4dc2ed0745c3387188f20e39c969392624a48196a2c432c2ece31b6808a58d311740c6397325a36c51d074bc3cc45cbb11e25c6da4217a32c3b94e1525b8909072067497e05491e3592320e16c4f8499292f46988108f2cc7389497e2ba7b83b96227413c4b98e18e12e5e8b70c71ac408bf0fe3085e8bf40c1e65f8c71b639c7da962c23ec4f9921a631c8b0b08bd42c8c95f0ce2743f85f9ee31c4594b13e40c32c4f89934c674e745d0f)
(br 152
(k 7 23 0x23625cae94b1765bc31d2313f3ec31c9f1234bc9c853a061967488ca6e14e2d479939162246949212fc0ee8d8cb4043dc36cb51f634c739030fb3ccb588da664145ea1e10640dd1142718b521e2c44e86590f23c2fcf71562042f48b0e8ada4bc9e9332723b8358fe0e25d8719334046744683110263824cc739c65c25cd346c33ab0865a321fc9b96713a2c49791b32e4ac6708f57d17)
(br 182
(k 7 25 0xe33cc809712723dc7d8489568b87b97639c3dc672f211e458798fb27c39d4112f36c20e3ccbf26a1dc8787992e30883a361e65988b86997e638458b5a1e748698bf08f484958e31f639c6394e14e3dc5f8479b24043b9031f638c6d92d1ce11e6396a21e11642c2d93931cb78479b63cc25a639662a4738ab26415242c31d392328b8a71ce3dc39d430e340448c978fb27e39d1b10b2468388b81ca824fc8ca5618e5748090343ccb)
(br 197
(k 8 23 0x29c3dc7f1a6192719411664dc4187712e1e6414e714331c5043cc948812025a97e0a73a5210930f31fc710970b51fc3ba1e27c25cf320e5f89d2362840f8810571fc2486590617e73863ade106af93f15617e3b8cba1e1964fa2e0cb25c1c4c71ce29c8381f0d319631cb70cb43c7189d1664c8878b710f27c9b88d98e25c46ca70cb1dc8b08918e3cc7195723641c538970ee39c5b9f62722165b83fa1e1c6838b510f4045884599229c2445a84c9568b84998e1521fca08db1a65f88789713a2d46386914e364610832342ac7189f06634c8d8991f617e648a716a31c4991209732c5f90709331ca889f1dc2fc458d32048f)
(k 9 24 0x46c5b9330b731c4cc8299628246480a523cc17a4784796e16e5492b0ee40c4b9370c739c2dc858fe16e599321a64bcbb097a0e1968c85da7a20e9c89708140c2cd0126e25e4e48398e25eb78358831024794e11948c5993727c464404818bb29c8797e1ee2325f8b713a2cc20d2112e1dc484c71ce4dc41c90a7227c12480a061891250f1012424bc9c9415843dc7487f0f24c8418611021dc8f09f0ee0ee5f86b09123c658bb174b50558ee4ac43c891c641cfb0949e62fc4c88f1560c91523884fa6e63c418ab11643c4799620e3cc604cb17634c7d92b0ee858479571e64f4699211928ca2e1122343087b8fe14e5f9410bb16a418770e20fe45822c4b9c63dc3f8ab1428b88b9f623623665a1e17e38c32d174dc2ec558bf39c2ec1fcb717e45c5e8979962368785d8ba1c4798e341c20e5b8a90d325c718ab1162243b8e70fe4c8338918ee23427c7121e1c64584596e2365986597e6388236cc796f13e57cc714327a97871a7220c404b312f3ec27cc908311b34c6da1e1922cd5708f4dc2dcbf11b39c39d0302f0b723c8c91b0fe2f2bf8fb0fb43caf9030930a12dc4f0b51052dcdb1ce2c44ac5397e8385b87f15f46c859760e72645f8f723234c4b89f45c27c879071b625c25cd316e2c4408711ce45c2245989f2ec5545988f15f45cbf0aa97a2cc993cc236838b321e27c5b85090f2049489d0f723c9f8970d34dc2ecc90bb1dc3dc818932fce90c70b525e498971062a4598b716126e4649590308f4044b91709287885a0e12e738bb1191d259c9b9792fc23c8c94e17629c9f0f714243c8b32dc7))))))
(br 197
(br 37
(br 135
(k 7 23 0x5713c448bd17e52c4f8a59ee1965990723c588e71173243cc7f09f36c32cfb05a97e408b089929c324449161d241c9b8a7166698858a71222c4808f71b614e4585fa968d853961216264a598e20614e5f93a05732c8192b1160ba6d8631f631c97)
(k 9 28 0x23c23c698ab41c1e62ac5e91727a8389925c46cb70af9a6638b311938c41c57d171c64f46d92d3ec81841d5f16640ce713d484baa2e414a89472025cc8c8b31623a4b394b1b640c71a6217a9484195b20e3ccb99531c613e8194b166c78478fb20e31c8d8e92529985e8cb28646c798e9162324698ab1669187d8cb2ae25ca18f311740c558b11b618e3ccb70d91662f85b8b309929c359a620e2c4e71d29b88b8b509e52c749350fe2f43889927246c8084796e50c5d84cabe11e83857d5d19245c5b87f11e2f84f8cb29617c9ca6609f16e718db16632c2f8ab17657cc73dc9584c8f71b64b48c92124627c2251b0c71c64787bb6e39c48c3509213e388718d32a42d4b120616e5d8989d21d264809eaca2e4b4c497126a5043dcdb2d651c7383c93e1b67d855a6e0833dc4ba5248c34c4a4972068d88b8c716a2dc5491e16e749969f8658a189313a64ca9a2e2ac648c7236272998a196e102968a18fb38c41c8ba962cc38c738c92a43dc5b8972961fc8d8d94a412e1567b93332ca88b11668187b8c748c95a5e11b2c2798e31524e45d9712064f448c6320212234d052ba1c440c31923504504ab0f74a412427ad888f041464ba94b1c4958ce9191742ec4650141c33a46a361963cc9784e93d40ca589720e2e25da861c66985dabe2d446c184f718e256718a09a64dd39098aba234699432cab084687b99227c4989718e2d423c9d07134c9b85211a16c8194320e0e2418352424dc648f31561241c46491e2044e88a1015843d94e17a27c468972dd1712326a4fc9e92f1c64c49c8bd20646c9485a8ba4ac828b70e2c48488a71022ac9e9411764a4829013a4bf))
(k 9 27 0x6982e97e3248788107989f1c51710707f3cc7b84fa0a5cc3cd570b6248a105d8e2738699b21762d469a5214e17639c6c88c9927985f8c61b294883a822f652d1709d3a4998fb059a5a698f617e29c598e731c3a45f8e72ac36c598e71162ac9911716a544858931e640c20a839a639c548e92524bc558b123c25a8b86113218e718831ee1ee598bb07f1067992909946414263aae1dc978e706320a4a4798e31062a45d9411ce2ccdb11b0b54b4bf08b9a64b47392925e7d96e42d0b25d1730e0a4498ab2465043085f92211425e46c9708a4c853af21229983a4b73dc12e5b8f736417e8b99239c34cb30972062050f0890f217e418770f624c45c8191e2cc8793313e39ca914309925c999230c60ac488bf2822ae5583d0b34e4c709094e0c2409761ce45c558c72661b29192905d98e44853a1e7d82722a9121a4248991661324b8a91021e44896a10634c818f31b651cbc8b324618e7189313e152648bb22ccb))
(k 9 24 0x478a90812725d8205073642ec2a4fb0819ee59a3614e36c7395d31c31c7110718ea0896a5228236c4b8fb26441c638e726e18c4c91921e4acb50c912331c59956719232964bc959532322d49687716239c7990312620c5487145c4b4798e70f341c4b82e9261c43cd0311b12616c4b90f2562cc38b0e0f6ae87ba821060c224c7b2ecbf0bf10140c6d98721628436d212561eea092925e16a878fb132748264db1662167d9191ce3cc538a097e4bc9492d0f345cb70b320e9982685b88b96a2168d9b22cc52cae9172843489310b23246c59aea18e3885b92e1b220e48c8c96e5d8b29d220e818278a917640c749412fcd30a718e4b48d882a6227a2288398f2d42ba82a7224638cab10f20e28ebc90b40438c5a9e608f4047497b20a544468d325a42cb3a822f216e998e72ba5044f49924612e5d89ea0e8c81854116a4bca193321e4f52911b2be24687891a864585f8e725e42c878f3116958318a0a0a2825e449a0e5c4739291392ac2d4f30e21e487a421214bc8d86393e24642d3f12339c9e86391b43c46c2d50f23c43d293ec27e4b84ba525c4b39232964cc878d306146c584a70bf204508949f62c2558224a94e42864b96f28e52c4084b9a62ac8d867246244c709c91a31c25c811141c64b8c711224c990c722c2965493314239c7b89996e34cb545ccb))))))
(br 167
(br 125
(k 7 22 0x39c8f8b14148d92931a2f49f89795216296897a8610148d3d2ca18eae84b49ea4225c9f92f2564a432d1f36c46cd91012863cc959232529a873992242699031390508ad4e44b8ab31c478bdaae58450d3f0cb3a413a699e617634d2f0b71a631d1b0970ab32c71a062be73a2e1d22dc5887f16157c6d85b9a611e4e8ad2862042cc5b98e46d0f)
(br 139
(k 8 27 0xe30e92fc969191960fe46cf30e327c65cd30d343c38c8b090a864783dcf321e3b8458ab99128258c639553dc4e52b12b34cb7855b2e1a632c648ab46c55455465ce3054b29e625617e79a320e32dd23143485750e31a650c8da061247907e46c889971ee3cc2344b8c72dc2346595a1a622c850234a12dcab02296e3382b47f1a43a8658bb1c434c878f71924b4a1a562f68f8a904894e8c8698ab25411a5d8cb12a2acbf0659563b88216e0fe56cbf16a58c918a1a3648434c9f14e2f49c82dcf72ac46c5488b3244b88da061962dc699762b21a65f8b19550bf4e4319111e6bd89d19248ce320c31c244558a198e8c88d1525bc9b9ce0f332c1c4d30f32ec4b93713e47c43c8f0f32fc34cc7256272738aa95d18e39c389052f64f4958d35d434c5551b4842ed2357c40c949532aa4b4b595b1434ac9b850c4b93718e659c648ccb8a1a3620688832d4339c57)
(k 9 29 0x34c7b82dccb10f36c588bb2d423c5a9530922c4acaba2368f87baea2ea9782d495a36a08968aa9431064ac91aea2acc4a024e426632cf72140ee7b87f1a6748948bd38c568658bd3cc16a479230bf3a45042fcb532c878ad1e627d0311918e18e8790339c4644e51f4f42c25a9ad27a9082dc6323e1d2948e31ce2ac3a8659661c4508ad1e69a8738b71562f4798e30e355439d1913e155184c711a2be9a883444206ba91f26e4e4504e315748c9090f1624d505030ab24d4b30ae2d4829ee4e4748ad22248c36d011262c4819530b71b236cbb08f39c4e839ccb2522048089d15a9b85d95626e40cbd0479922ec818b71fc3cc3ccb71ce4f8829c610f58436d1b12339c9c89117a4447198e1662324786598e699162a24a423e8d8998c71b6176958bf1d254c818275731e65d4244bf1668d9ee2ae46c79a5e2369688d97a3251910323457ca193d0bd2be2292b25a63c8282f13a80879a8e3364d4ac98d11b4b4bd96f162364a896b0ae51c9789f272554468b72524153710334c3dcac8404b75549694726a34d21137079a6e2be949965bc498c70b64ac8d89720615d0f15326e43c638b132e2ac4994326a4bd110bb2420ea8884b91e15cb7879a3e43ce71111a6414558f338ca7)))
(br 177
(br 47
(k 8 22 0x4e84cccb39c36c8089d23e18c5198e1ce959871a62667184e4c73dc5fa1e0ac9495d10455c814644a4d92021968888896e17e6986cb6e2bebc88daea23654c9b89d11b3251f18e2062368c8c736c1755e4f70ab4052105d9e631c31cf71a69994e13703aa327b8d30ab40c948c23a5410e908132c1ec499c61244e8d91a60f66389f050a365b91107539c40cab04910138c4e8ab28cb50639ee27c9191f13a4dc588ad166324878bf41440c718ab0f6214b79472522d45b91f13e22c2fc38d1b2466395f2663642d438cb717e69a2e24218e4153d2365846988da1e1b69b9030d945c2dc69a561964f85191b38cfb)
(br 37
(k 8 30 0x2dc7190310218c4b89d0f33a4969212fc6c8c92560ee3dcb70ad16e5587182b2ec1acba9a60d31ec1dcab57d1716613a2cc719031a60ac8b14128606c5184512e39c48d5f1a62cc8308b36c0ee7386b08338ca894314636c69a6614112e3587b32c18e598bf20620465a1e23e1e6364428e70c64cc5089728624c3ccd30bf40c274c92f631d172964ac6d8bb13332d3f12908b1ee1dc519c62fc658b30d64f820c498bf3dc4f92d246126878b31461ee6c8a117a4e416e3dcbf45c12e65a0617e43c6389f10669863a221172fc509ce5a845cd927a1ee8c8bf09d3245687b9d216e7386489227a50897a2213a878b102c97e1849986313e2d4589022222a68d98e21e2742ac811c66988c91b1e66d94e1a621e638998f34fc2749f28e16e96887a521a69593d0ab18e4fce711b22e918e310f20a45c38cf32363a4408cb47cfb)
(br 17
(k 9 25 0x38c3b8569225f88d10a1c64b89f0e33644a88d9921769985b90643c2ac50cbf39c0c25b8f325220cd30bf16e47cc745c2f48d9660ee3657905d8ad46c1847b96e18e428d3061444648a31d2a084b91b2062fc798a121e6588b88f9ce34c4f88312328e658739171565b832d1b57c4dd4122c4a46c8639962f431cd30ee16e8b87ba6606a5093909d03f8f62744ba362ec5988b206142658a32a62ace305b8ab20c8091727228495abe206888204bf39cb512917e43c558a125a4f4a388d9c612e3a8e70bf40c4587393e19643d5f1234045ad210e923699845a0a3ccdb03d9c62fc6589310622c4f91111b23417e718cb0ee2d859a3e22e4cce711b2ac4649f8bf36c2ac658558f68188b8b734c45d0f08c8ba072174771172344983d92e2b288849a1e0db1ec4d09e17e5b8d33cc17e5d4f31a64dc818410b636c32c91041284252659b21a65882dd292d42ec69a663242fc5d82e9a63f89988c9b6638d616e1fc38c6119243cbd07909127e71824992274508b11022322ac8b90a4447504099640ca989320245c2fcab0bb4cc2acc917a31c3dcdb15b26e50d1b18ca708109f22e638db2a6102829390bb3a431c1d1294044149d0e92ac4e4e312922e91874856a3e5851b0bb1dc31c3a53f21e5a87190f40c1625693d2062d4e70b710f34c64a5622e43cab9011b64148192125a4fcc58e724657c1051f4dcfb)
(k 8 22 0xcb4bc8f87f13e13f2acaf98e1966c8c91192fc5e8204f738c69845a062361562cc5f85fabe7b8bd13e13e8187ba4234c7396a15631caf85e9c68885a855a06484998638279968d8bd1a6444630658d93dc568d313e47c45a522ba4cc32cdb111274124830b561c7385a8d357c408bd206878458ad19638cf31ee46d1911a2dc958b8a0244436d5f2661ee4f8819332d638c968e72229f947099abe8f84fc7925e1fc4b991176634588d927a5548fa52206878949a623e2fc184d315a2144645d1192cc6d88c99638cf30ab0c238c6397a5382f50f2663a49f92f14123e274b717e27d0506c9c634c87855a5639c9b85da3e1566486492a3dc256718a19762ac8d94109d25a5b8b526e17a6997e15a50c9186311624c558d311b284c745c2dc698c70ad47c8287707f39c0fe5ba024ac47c8110136c18e8fa4640c1ce3f95618e7185b84b8fe0828787745cfb))))
(br 187
(br 47
(k 8 27 0x404948bb31c7188312627c9591f1462b47489488d9ce3a4518db05ba668286315627ccb1054bc588719b20ea166afa2213347cf3088aba648bf0e717e4cc8fa0606492925e61c4b89f464f71ce2742acbb1621e60ccb70b718c3dce326e1ee5f85da422366394e16639c6d8ad1b231cc39032562fd0f0e318e414818539e614e5f90f1166988c9292362dc408bb13a48443cd30e94dc2dd1f0b727263881a222ac48ce70d323cb507b83592e2fc40ca718e39c5748d0e35bc2d89f16d2de46c948c755427c5508b2de3195f32c484d306597e27c478e219238c850a197e4b48792126622c8d93710a4e4818658d9324f311925211932d5d0fe31c31c630e324c39cd90e35bc2ad032b417e6985399258a2e22e34ca994b25a4cc8292128648c8d8638ee38c8f8979b62ec7388f88dac25b865917192798878c70bc23c45cc72362350111b2464848f9173a48185b8c94acfb)
(br 27
(k 9 30 0xa086c9963cc3a863a660b332c9b95627a8085ba221e6568b108b2ec22c879332f431c4593734c4fc464b715a4e48f8f313e444e308b26e1c4698b10b727422d211925e44f8b34143dc8d88c9ce43c99a060cb40c7b8812fc1033a4bf12943c3a4d314223c558812be1d45d88797a2321742118e15611eaf92912446c43c409eeb0881a722068882accb39cb51030673cc46cb715a174428489961ee47865a520f32fc5b8ad2727182dcf74cc47cd913f444a388f85f9e69b85591b19273839d1b19638cbd0bf34c204458750ee2fc4f95526e51c46939222404c729c19613e9c87987f4fc6993338c9689d24213a8782ecf30d64084e89f12438c851562327389592f46c24c358d311625c8d8ab2be638418739964146711b2542a4638ab21e478ab0ce5488d2da604a994327216c32d2f1025bc9185fa061965a879a5627c6c88b16217e5d8e712f11a6391b2be7b8658f325646c5592117a1ee9988b0cb25c4f8d31627489e8cb2de5749690f2362ac948b12be4cc7385b31e0fe8c8659b20d66383f97a484ad45c20c8f8b31262ac798e716e4f42ad3f1c623638cbd117196478db13734c2ac50c9f31c13d2664dca926a658b71a6104569031022026392b43cfb)
(k 9 28 0x908a90c92ac3886490a196698d910338c464478791c65e8408ce15615cc70cb57c8d86385f91e2143c8244bf06b2f49308b97e548971845882c8cb12e5d831c8f17e5b863871a2e5086986999631c6c8ab0e72844b91b0744cc19613c419562fd171620d65d83596e0d6388a31042fc17e7b89721e3a433a2e2c443cb7146958559330cb43cb30e717e31cad06c99612e5f8ee27c2dc738bb1c631c2ec9f15d36c27d030b718e878599a64582089497e2ec5e87715619671855a024840fc41a36092638b09421c648c8d91e2069c83dc4b9965d49c8bd18e0feaa8479c634c4f89d2424b45da2e2ba40d110cb1332dce72d445c5d8e30909021fcbf0cb46c588558468ba23c9a84b9966483097a2366387992134c4bc8f9b610213a798c910623e3f8649ce2dc5e8d30ea444718698911662dc5e90a1222ac6391f2522dc908491051929c40c0fc4ba2e2a6639231290774dc9f13d47c46c9e9ce15631c8d8452b41262669ea1e46c4e88b18e1848f13d26652c8292125a40cb99a60d345c6390338c2cc5b8e74acfb)))
(br 197
(br 37
(k 9 34 0x2662cc4ac798c917634c47ce31b63dc8b0b72be31c6991112e43ccb10f13e4cd030a317634c638e31ee4cc7f0659ee46d3f1034bc25e38873a22554b097e1ee4a487843cf32224fcbf23611c318b712936432d0125610a5e8c704134c46cdb13f38ca71192022fc6584bccb256484998c71d22dcf717a2a681863c97a322dcab2722064bc9b8ab0e93dd231034442fc1fc7539cb5046c7487b242584949472fcf713e48c9991f26e1ee1ee548a1a52204488999562325d92323e27c7393732c4587b9b217e4a44997a0cb4ccc714310653850c832dc4cc5b9433dc9488d0f61d45a8971b22b48f10229c8f95317a2745d87f24631c9b88b5ec1068d92f23e4dc4e88f0fe54c458ab57c286b091b1b251c9b8c70c229c81a1e176318549031b24848c9a61ce1c52b05d87b92e5d53d1b232c468a916e48cb292d30e15632d3911f272818819a625e878228b0a42a3881a6e21e0cb55c7126e9482dc8f4cc57c9b90f23e5e89ba36798206478b732c5e8818910cb3dc568b72fc50d1b1760f64f85f89f1764e8a18bb16e6c832d1931c5b48d1111962dcd3049891056104bf0d32dc2dc8515616e508bb13a3085b8b9a8634ca711f22c2744792f2d4e345c46c8f92d12915a31d1711738c38c8d1171c65488ba0617a4f89f9a616e34c8d8e913e4a4a58db26618e90ac219622e40cbb1b62cc718bd26631c770c748c1fd2b08f12e47c5387726e2046392b43cfb)
(k 9 25 0x5f8e31373cc2fc538db1b2114919791927b8799a61769989796e14e40529081a36a088c91131c484ab0cb4144a4648bb47c3cc818478ea4142a9410e22a48c9ce25e16e9986596a34c48cc710536c498ab0b516e5f85b8db156a086c8cb18e2d4e718420648ca39ee1234a50f1ce61ca0887a0a18c1fcc72561929b8799a62ac8b05b9960b7214b688d0b22045a88a2749b84b8e22c42dc7b11f17e32c5a9372be43c4b98e08a4a41fd3d1562844a82e94e4dcd30229960fe55a3208a958558e919631c4f8853242ac638659927387b90f16a39c488790e24ac5889d26e3243f834ce90e25f8950ee27ca915c658630b612e5b85b9562868c9472664dc594d32de57c8f841a1e1223249f0b716a478659ce03b24c418ab16e214478fe2a62acc709d23634c7988d9ee1dc3f90f1ec3708f13a1dcb79532722143f87b1a6444558c710346c66c8d9231a61dc50c9c97e274958b12a610a2b85f95640c274b538caf93721e1a62ac589e617e5d4e71843dc27c464c738c738f31d21965a8d326e2ac3b8649624ac8b45c32c4b8b51562522086598e414739012662dc4f5231292668d88da061a69589f9764dc2dc6583f98e4ac46a3e08f31c598d338cfb))
(k 9 22 0x18e26631ccb21e7b8b326e38c3cd1f0fe34ca393925640c559162fc184af92f21e3cce70e91264bc38d2325616251874a0647c9c887a2221e738ab2d434c87a4216a2ec6391f14125e658d30b53641d51112f38c5c431a061b6558114b531a9485d9e68d86383aa3650c8891f25622c9486da1e2744788d95628681881a7a2b471a022663dc8791f0e340d050819b66846387ba5e4043cd1f17541447d2911f48424ce70ae26eaf8559550b757c6d9791ce3cd1b1291e640d0f0cb1ce9589490f20638c9b89d0c634d3329c236819391ce2a45b9a32de4844288d9a61a65a8970f336439c8b13e0bf46c7b98e2ea34c34cf31ee17e8193f5ec18c29c4589f2de4b4e30e346c698930a1b4a4185fa461ee908ab93f1a6106948a724279887b1e13e25cc91212ac464e70b2a8651cbf96715647d0332c1e62be7b8ab13a5bcb70cb2d43b89520647c3f8e716299a2e27a16e6388da3e41431d2313d1c68090310615612e104b71c624c818b516214e648a911b20c16e7193e162388950b71dd170771c66d8a3a662c22be6397618e4f4e70c94acfb))))))))))
(br 72
(br 137
(br 90
(br 105
(k 8 24 0x14219e2ac614444a8891061a4296999665349895128e3095f1422543b8b332c2cd3b0cf0c22acbd1110c71841850117a564c888eaa24bc8709f9564cd1703091e284e308f2a42a48b05e98e2750f1252fc236309332766d819e889012b25149888b23c3b8a10531426384c9b619e338e922e43c5fa4e0f620c3b92f27e4cca286b12a2240c8a917a43c4c96224e13a888c71021fc338690ca1047184048f2fc3b8e922e2844a93b27c07f15b494cf262478838891c64949795622c9b8e912f43c225170ab2c4298cb0cb2fd03)
(br 103
(k 9 35 0x179474929752ba6a4568aea32224a28592022cc83a4e5cc5e91f2761dc3588327e0fe6589314d262222534392aca986529640c4c4e309a94d0b31ed1116241cc890146c254255272662244184995a13c8faca072a28938ad0720394d54d3dc0ac4ba3a19146cc489f1565648c98126238ca2a4a1e638ca291b2321d45989f23e2f43191e15a29a1ca1e2220e32b44194526649c25c9516243c4f89387b26e5f8279660f887a9640c5d08f07263b7e09f1ee24c9d0888f61a4ab0c219431c1ed2719c41d0f0c71741fc598ab08619c6391e15a0833cc8f18e4b85f4929112accb0479568185d5191814948f90b38da504988e4c817a24c2782d6fca28ab11b38c4f82e91e1961948789f23e25c088311b61a4568932041f07219c3b8992a41a4718b310627c3a90b0db1264e88398e1c6479422f22f2444938752a646cc88ca634589670a2a6a808bcaca28aac8a2aa2274274a111f0d618c810ad31c32c8191e15f32c1950729a2643d91f2a22a51d21c0f724cf30b32f438c204f323c20e3d8ee0ea474929421e68f84186b40c24c2e9351022241c8a92167440b5010b346423c8724a568568569668785991912642c5598e10359428681a4a4d42c8651032b42b4691015cc7391f2164c89890326e45c8f92f27e51ca1855ade4ac2ac9d137174a588398e46c40cdb07f11e4c8939e68886d808cab262a687713146c808558bca368e811a6e0ee0c81c93746408c87093236c787b8660ee8582e88c8464788c90b38c514a692f28657c1da0626e3184dc9994328a7b96628a7988da1e07f58cbf10326610d1132d8b)
(k 8 22 0x1453cc8d8db17a0f6588568f338c36c588bd4dc1fc9d0830b31ec5691e5f89295653449c4dc2fd1b1fc478ab20252ca389d1424643190b266888e91320972ac6d8fb0ea1ee404890872845f88f93b2cc19c9f1012f42cc8f0478c6738859161b618ce30ab09d3ec1fcdb0fb4043ed8928e5144489aa165648c8569c69398e0af91e5fa06739072a27395618e5149707721c23280a3607739ca910118ea38638c610131cb30e715a4088f0ab40c39c6391631e8b8f317e4dc1944cad63cc3094509929a8e95628e3b91704ba6a7383a839116554308a1494a184b8810ee22caa85f2a439d1b17e23247852d3523a22e8c98e26e46c6d5252f445c2ccab11e989ee0992327b8458fe2fc6d83fa5e0fe8384c98e71839c1fcc75e45e95111e404988549c68f85987b9261ee559912024445149f98e1194fd230c74bc4dc7b8fb4cc718438a917a4788c95945c4451f42ccb)))
(br 125
(k 7 17 0x4f89915a1948d8979371572accb2a6196478404e751439d2513a42c1561dc4e91b0ca599b219617a4ba7a0e72c656c9e9564744e8b10fe1ce45a2e11727c6d91b26a204d30bd26a0e74d4ad09923445847a4e10b32c6d8c920a4d46121e1961ce9a8ab46c5649290a2027485091b34d312b24d4bc98521e53c3a88119215c4f89d13140543018c8f1564d53323e43c91946474c7)
(br 69
(k 9 27 0x123056a2e7193b22254c38d1b16215c859270588bd0ae1623f8873dc4f8a33cc4ac658989192364148e97a738a88659924087387395a3289d07f36c2b4739170f738cab0cb34c13727ca791b21e5e8650b249c8583f95634c478db13a2c4749432f239d070ab08d1fc599470ab42c698a291b1ce2646c8ab2f442c698b323c23d1f19223e6d82f46312617a4385738c2cc2cc991567b89f14663838d1106509f38c88996286589551662223626591e12638ca30cb52c23c610611c628c7b98e26a474ab1010a945d45101222544ac93508f3dc2c95541c32c8389f12a38c6388f1663125891107b49d790818931551266d8ab20246447caa9ee1b671ad621d1b2ac4796523643c2389f146224548cb0ea5d4698711472f42c5430cb36446c439c641438ca3a3221e2c53d08f41ca2aba12613e8391b15628c5693a1ee28c818e70e749c9a873a3648c3285e8c92ac39cb309f31c2a4a5873a0638c9395a1c66987191f0ca2ac9390e1b251d1108f13e21c9d494bf)
(br 76
(k 9 32 0x6982754d2365145589323224e34d5d0699511561d4d91268e86990a11e5488d2165986d33ca395507188093311a464a28d320c3d91d33c878e70e21dc7b93713e0ae21c4f89711e1dc428ad2cc38c8d9461c64997a1872061b27b8ab12659c8892725e27c33d4f13a1b21a53d09d47cb30fe25c83a6a48c20c0846990b23e554ab93d2cc4448f1c624c8c88520a39cdb10214b2740ca438932ae48c8f90f07620c558e72cc2ad0710b2224789710b38c274718930fe6d89e90a19e43c8f9461465e89f31c408d646c5184104a1843a82b0da16c748b30e32f42c8d308f1c4298630be55c202478cf1028794704b95248c88a2e0d6838558db2222042c91f0ea24c7f0a939c1948709a9ee34c9f87f21e51c429231ce164839170da38c6d8811dc25e598e323223c8587f31c18c558590351fc3dce310246c4054313d45c25d5511b26a2051f15143c46ce713d49442c8c8ab31cad08caa22142f8773421946d88124a4d4889791562cc5450127ccb)
(br 48
(k 8 25 0xb11c63a5791b62148593d23a4bc3d8cb2be464548950cf23c718679ce196989510cf0cf444b12ac2866397a0fe32c588bd34c2ba8888d8b147431d351514ac32c8da8a5544ac8e93b4c423267a5e09d19c658851dc46c7b14d262478978c74f4b306793a1660f73ccbf26a19e8586b07f3a42fce30e334cb111232c32c2344184d11e5f85f8ca11e194b32a43242c4bf17a8384acb317a508858bd31c22267a321422145888f19611e408c917a24633d7115d18e4d4698a69968884797e1ee1ee9a8cb24698956928888bd1112fc49c739372663dc818d310a3a42f4cb0f7285310589112fd55111262638638a127441d051311962f4809074f44c4588a14742a45899215232c638c946517)
(k 9 40 0x1fa7a5e86512a27458865a862fc2f4ad09329a888a691a142a28998b28c712627a658892325689f103284174d323a5143228c95f2ca39c838a11314049198112f4148e9112f4514c911127a414a2962275b10b293d2ac4b89399e50c174bf26e17aa685098e42c474a69923a4888b113aac9550bd22232c4f4888e32b4338d306b08d2b4c713147c4c49f13159c27d4308f15610e6394224e4e84dd3123232cf30ad3a44c43ccab1a63a4b110313344449a9a206aa8a38bf29aa2aba10b23c32c32c8f17e7188d1921c6408e71422740d65e98e21638c7b9273cc48c9388ca2257c6990b1022625f88199255a4a0ad39c3d8479ee5e48f90f20e15a5189519238c41c8f88d28628c57ca121e1462ad1b04f0641ac4985620c31cad0c71fc39c5591e5e82326395638c3b89521e15c3887b0fe42c4f9b627413e2accb1ce36c328e915a548638ab0fe4449a95f2762544188113a1ec468db0ab52c879a60d32a4b109f19236c468b12863a43f8d349c32c51a064d44f94d0765142f8573dc839551d246c988650ee1c44788595a1fc28d192861ec4185e8989b26985690b1564c44b9c604f2ad1105597a798810a30f72ac989520bd1ee6591a1c68f8998cb28a6483dcc739c28c65a0608f38c699620e731d270f70a91112c4559c61968395319228c6387195a15d2c4ac93d26a464a29e61b2162939ce1533cd4309f0a339d032fc21c28cc713e4ea4a298b3))))))
(br 147
(br 103
(br 90
(k 9 23 0x23617e20c3d9031421746389f41c46ca711918e5986d85089718e4bc928831563d95938c444630a1050a4a444b311220c5e88107e11f19c5392e1661ec4490710229c870598d332222c2094f50c8f8a127c50c8393723e2f28883192a24a71859a9a2e9e61112cce702e92e9f82c42e82ea9226640a4a51c17565022d8b3cc19483a162fc598d34442ba2fd112ae38d510810ba4451f2da29e34c7b8e314340c4449bb4a2f2c881122e164448bd53429abc97531250c9b96503e45ca8889232a281ad112840a145d2508146c5cd1126e988798819562cce70e314218c5591128e50c4451b1e639c8183a9a63dd2d06b1122fc0d83b05647c2585e9ee41c638811ce4391e07f0d4209732561627182cc474641d49d0bd16423c3f0ca11e0f6439a603f23c3d8510824bca39350622f4a908336c194691ce4c88891f17e5f4a98f309e2242fd3707b23c4b90107f20d372de51cad97328623c4496529e47c4b9171ce41c9998e25a71820cbf2040fc6d8e75440e31342d0e3404c48a134a4b40886531a20636c4193a4aca8a6206240ca70a71062cc4b47b22e4dc7388f07f41c204e32acad)
(br 83
(k 8 28 0x2065f9370b6568638ab41c4b89f22e22c238409524cc71838cbf2344a8751111526490f11e0d63250b1b21d26983a8c91d22a446966152116649e61112cc9288311636c3588910e3a4468c72841c65989f11e1443285d10e2044a8a910642846c5d18e36c5486b15a2ac9903291e45c9893704d0838479c6268ce4dca9a5a25c13c9921e4ec41cd910f3cc2162243c9430420d48b93120a43c439751354504b0ab25e888da1172644c4e32222d88d89690223ce909923421c4b4831b6234798d92b418c6c8b31a64a82d8831b68f820d2526a4aca996b2ae46c809871e61e6599431254748b8859431a68891f06306b34d0711b0ba0d65683c96638c458d288727a478888b647d731170e35cc46c8f27a55d310c4a8a8790540cb1)
(k 9 32 0x23cb113a718712824647489f1a631c9584b81c63f84723c4385711a5e8710db31c2c53510a1d43ccd908f2741acab08f2a44f8548ab34c15a47885a2247c428871c611123d7d13b1ac5151b1114748788c8f219165cd89a12024b4ae8d324aa484f88f50421c3c8ab4d45ac2584207b46c4189f10e214db2cc152598888ca46c558c739c3cc4f8651192a463a8e15a409321624487192a0ad2acbf0bd284156719921c636c838f32927198b17e2348f94310e11e4192b0479063184f1b61254c4d08db1a6104a90da12538c7b0329a51069889745c2fce92c480855aa224a325410719072360fc6987f12e21c5f8db1e65892a2663dc9890f23645c828db282464648f31d21649d112262388850ab28420cbd0b1264284c70468e229e4c8ab058a2247892a3605b264e90bd21411eb590f23621c470670e42642c48f1743cc508588ba43c8c8fe28217e588e921e3dcc90ab2226d88888f25e2167491f1b6106878589c69987b8e31011747b2cc610bd1561520718ba9287528640482898a36588810a93244a8baa3224a4181e4b12a240c41895282838254e31e642d1101a9c61e69b8890e2d28858da2062a49905127452cd3107112254929420b138c258991a60ea819560f32c4e90ca47827c8f31c0ea888a917a14f19c46d115ac38d5900a14f2a49287996231c5d069276284889d218e1c4338e33241e6bd88d9ee3d83a5190ba0ba858588aa0ba548d30ca478a783d962162ae8652323c9660ca24a81937156152478bc9c609a3d8548b6206648950a91a6ba81350712a348a4a2220e3c8479ce11e34c818e31c440c588549c65e87488f09f1c49d2fc8b)))
(br 105
(k 8 28 0x12328e15d0f16236c29d0128a42d0f20a4c97328e464e911625e29c3b0b515c29c979f61332d48ca4a2249f07b25e6c84f90208f40cab10a0b129c7d9252164ac8c85393a51c349e613a2cca109b94e23cc89011b2504428ab09f264a90a909f94e1ecb39430a7405110ee4cc4c9030d22850708596621ca18710f62349f8db12d3cc17c47a06a989791106b41cbd1011624b89d85a90742c798fb28e4c46c92f28225c5ea362222d45e9c60f329c504fb45c4044e8a994e1c4a092502053d36c329232b64044bc8741c2c51b22e3645e848d1138c22c8f2fc52c8591b22e4ec4186911216a748a120a1ac7d8478751dc29cdb11123429cbf0a74f44b87110a14e6c86c8889425e823c5a97a71850956111264444e310a4c4748fb11a17c5f8a12ccc7)
(br 99
(k 8 33 0x42d0726a51c2e8711071425e91d23253c41d1b10221c4685a93a1566c91f0ee20e6485a93250c8b88287d8d6624a48792324c44395a12d2aca711b099156568a72664648f9061f623e20c45a3673853cfb12346c3f8c92cc41d0f1072fc132918599012169991714e46d2f0525013ec4f9d224641c4b943073a663d94723e1fc2ac6b27629c418871d245c8da2215a23e3ec4694e25c54d0b11148c64847d1111a29c6494214ea3885a8214e4f8a292f4cc4ccab36c2740f28092f12f444ad29a4ec3a83c91a216508478bd11f2cc5088d21c18cc90bd13c2b46b12f45c2f5590a10b321c5711723e4748c9592ee4fc3a93b25e2741b97e2042648596a216538298b517e29c4c92f36ce3)
(k 9 35 0x29c8f42c9192f1b61b623c4b889266494b32662548c85895236c349c616cf310b12f41c2088920a4648b8c253410b38c6da9e69cbd92322e8883cca721c38c8b046cb353cad9a728e48c449172167487110a1ec41c3cc83a224ec6c86911640c1f87b0aa2145d44ba2e21c828db2ac2ad410e32f4808718858552561ec428719664fca39a72f648d1124a45c548bd12e364a100767997b29c409a71125045e87b12e38cc947c2cc4593e2641668d8db0538851c65149e88d17a254359312cc5d4a113145cc89e607f2ad070f317a284839333642f4246459662ea53962236152a08db1c445d250c90a72cc8b8a10e21ec9292e0ae4c84591b3a44f9ee13242c505032021e4438b128e4c48888920e5a8589031b61e6539350db504c893120a45c808589b246c5a89912e7d83dd230ba5ac9f94723e4c43b8972b429e21c5393734e6449196528e2244f8d926645c4c8ad2d62d4f3102878918889624ac8e96f27e27c8f8fb21e15682847a321fc544891422a423c88a5e1162ac3f94706e25cad0b11428b82b9322d450d0110236c8d86539c14e718532740819624588094b2ac40d2528a5bc9d9471173dc8f9ce11e1035ac919170e27b8c922247c5995d28e8d888a861625a8888f727c14124a7b88126a5751b16a4748b9572a251c9e94323e4447b0a91625149e8ab13a6d88d8db4bc36c57d1f22e5381e4479252064391912a2a423c26a2e2742c4c908b0dc2b40da8b91e1163393b2ee474ab05591e1ec9191d4bc24645cad12e274710439166d86d96a08e53845c7b1172b4549190db2d41b90314ea1856a7e7183da1e2062a225a5891f13a6d9012221b64f853a56156b996325e116a98b5a4608b5ac6111126e2988f8e21ec2ac274db5041624192f2464045e96a1069285e52323d0701528f91129c4494514323e58882aa26d86d9924042d5472564bc2344096b2029187b166494479173a4bf))))
(br 152
(br 157
(k 9 30 0x25e40c3894d22e4ad532663645a88524631c39cb30c73ec5e88b9a61a6928638fb32c40d1105f9622742fcf73cc17e5444f87525e1845e86516a8c85724a2cc8e88c9563dc4e91f1964048899e1ce34c274db0ad3ec36c570e921436c9711714e2c4428fb19481836cc74bc29ca30d94b436c67a32544548f343c45c3a4a3a060a72c434cbf16632c639b10e22ae2b48d0ea152d28658573644443294340433c80a6a1434047995b1024d46494919631d5d15d2750f2be1f634cada5e22e739250db1e6414f705f8b517a2cc658d91ceab8c748c28c9a879966574bd8e722e54c9195f47c2d4234a71a61927d8cb29e39c828ab246a886485a99e48c5e8e715627481a329b83dcc92062c45e91d0bd5044946108d31c6980dcaba2e4bc468852de31d1116b47c2754b06148c34d33117414a889693314e8c8679461463dcf3081a2232c998f30cb3dc808d324629845ca90c74648196a18e7d9c610132e5bcbcaba2fc978e919eae9970cf11c638c22c42e838cd326eb288b9b21528f86d97553c34dc11974cc9286392322c23e202539b614e7994123a4955f0afa1e7388bb122e62da469ee26e45c878e71b23dd430b28f747c81a6a088a3e5386c9ce17e184f71c62ac29e7ba062f429e5395d33c2744596f5042fc2c4e329e8b86ccdb32a6744a90316d5547b89d40450ca7aca1922385f895282364bc8e31663240b54d36a1022c4659b51740b4bd0812b44285f8ca5483dd352fe684c496b18e32ca796f23e57c50c9a952928b78d92024fc658e329a5041ec9d0bf14c31d2534d810a707b33c3a8b120252c8193513547c2fcf72d43cc3cc33ce316f4bca78cb34c3191f0ad3dc738c963455c1795d4cf17547cc689d20643d653624cd190e30bf36c63871a2e4cc7986c9ce04d2a4658e715640c8c97133c33c658bf31e45cb695f202194f74b51b)
(br 167
(br 101
(k 9 27 0x23c404bd2de3dc4989795622e8d8559c60ba6981fcb51b216c3897e17a468aea6a16a4a8979030a72ac2acf31ce14c7d89f14338c9a9922de1e69b8e323a46c9a9252a411a5986313e135324ab12d31ca583f88b2b42cd4115104f45cbd057ca713c4188f4cc3dc638bf17a2b5250ad0ab364364c93ec04d1fcab0a61dc418bd0f21442e84b9ce34cb50c717a156538a18f72cc3b8d32a23a4389191b23083188d91a3a42f47124611e798e725a25e4f87d95615a4195216899a364bc809ee474b592314339c8b88d9f614ea3849a3e14e9b8d92a227c478d30ad3cc2ac950e71f65e88890122e4d45e91f1e667821e8d88326e23cdb24a5649a94724634c7d91717a3cc7389993e548559592464dc1d4db0bf4d4aa89f11b2f4a894340c2d44b4ad17a23636cbd8832a48f86d9ee2ac40d5138d990e924a2fc538950ba2342acc911e25e4f86797a22e71887a4622e6c85e8931f618c7390f20229c7489f12a2ac9a88d2a54507995f0a726a559171ce0ce679252b44b88c96a06306333c254ab1260ac718a695233aa890f13739cb509617c698c70da214468c21d40c653818c5d10a549921520d49f08f3ec81)
(k 9 38 0x5886d8ad1064086540c1596f0e92a42b49d0ce1d43894b11e15ca397e4bc91823c29d1b23a5bc9e92b2464bc888db2966496609d3a44187111e3083cca718c23c38923256184a192f2025bc568db39c24ca394527e1d47b975192a083f8bf0b329cd90a0a364744655127a4bc6c87496639ca685fa221b69195619239c970db0a72fc9f10a0589162fc2b9e65e86d8a71ee2363a48196620c6c8ad4cc22c739330e73dd2508d96627cfb02acf31ce8190f11a2144b92b2be1ce5e937246364a196f0f346c7da2e13a2e2748f71565a88d8ab1f62842acad0714bc8b89f17a4d44bce724a07f36c4b92f13e4045590f26a2f4a38d910a45d1131c17e8f9170bf29c6385f97a17e4185e95615620c850fb206598588bd0bd3cc3184598e2acad0a92d420a8faa2718a084b91b0b31842aca88752d46387999215a5ea322be8085e9ce206a6880a5e1568e8464a18a72962868096f16656c464f32668d97b26a39d1110a23229c5150341446c46c548db4644284e91a5ec9a85b2ce51c418c712e39ca8a3e23e46d25055a0631c9b845a868b8a585b0562149592f18e4fc50ca594117e8d856a0a2ac45d7b26e4744951f11a54446cf31067199e08b2c45388f11b33c17e589e638c4ac8c92f19e29c9d1561d219d170bf5d423cc70e20b514e749263645086786122e2ac6389312e5e8548a12145bc99947494d3))
(br 177
(br 47
(k 8 23 0x678ad22e2d44b8ca14c51491858a361d429cf314622e829252325f83dcbf324324cb13729c2fd792b46487512a20c29cb10f6214325252824cc8b8659a615a5a9021034d439c7b11a48c7995113e4643cc5f996324298a312e34cab0c911b20647ccf23225c2fc9f0f719e6d8ab146162799050cf4444155111134ce30b515a2fc588190a64fc6496f0e228c2d43727432c598b50cb27c558d33ec1c612e559960f6699051b225432ca109d14c328659e611a34cb10b31c4428c212e2ac46cdb1a6214599250cb3eca589e8c222c14c204ad0ab32cb50cf274c7)
(br 27
(k 8 28 0x46c5883cc819052fc29c8899e3dc810530ca999410834942c4b3053962308678f345cf31b61c43187f13e5348289728245c599250c22143d88b0ec146678852224ac919450f624c4f8c9364174194254b10a65f8b30e21ecd30c93ec508328db19e5a85a99610325e33c235172b43189f0ea28c8c8951421ec428a90f332446c818bc9ee5049294b2462a48099619e4b8458cf36c2842a4cb1844648b91b1ce5a8fb1a65581fce717e32cbd10314232c5a8831b62cca0865a322328e859a661e68286591624a518958cf1925388b9f640417e978cf22e8d88f92b19e3ec2b441a2e494a688b1464048eaf634c2862c4cf44423eb78cf25ea89c60770a629c6113e4e84053526647c678558ea0c69e81913e2fc3dd1902795a328519921ce428678751ee4682154336432c508e91842b42cccf192388569c60f64e8234e72f42f4558cb34cc7)
(k 9 28 0x3b85f91711733c698e924627c39ccb0cb36c8b0e34cc39c659f60a64284f8ab12620c4e8ad17e45c4598e0fb10238c5f8a64b8648a93dc28632c8c95a1dca293746c3f9431b61746594503216c3a89526e27cbf1c62cc1024a89e95638c1a99211b234d90279332b48791f22e3ec598a35bc11a5693d2023642889313e14c5198e1465082e9a615621e3ec798e32b48508111a38c5f88306a1dc32cad12a2142d9520a64e94e08132c3289d0af8fe5685689e1b67488086331c32d5114338c2ac7197a06432c6d8e34641fc33c808e71563d89f1623a44095217e6996a17a45c5f8f70971ee29c5f95234c284c71112322fc6d8752d43cc210bf4942547199e11932c5493d20a1342a87511a408650bf16a2aa3d9d21ee4e8748cf24611c798651ee254538e71a65889f90f0472fc5987b13a2c4a382397a1c63b9171a615836c7997e2d44a85f88b0ec598bd0f62e8414bd0f72a47119917a428c21170bf39c6988b99e4592f27e31c428739170e2274508bd1b638c38cc718446c558ad19231c970bf24a33c739960a91565547488522e308c71627b8738b59011ce15a8b99e19e5e93f1173a44055f18e34c1ac4e8db16634c8b8b1444a880ba7b9968c96a1ee45c324770a628c738971962f43a44b8cb31c42a1e19e19e7b859a1e14c2d8d319209e638648d319e2f43b8a921451a6612e31c558e322e22cfb05316a38c464cb0e32fc518639164f827e5688d0da1943a8f70ba278638cb25c8788b99e2cc13ca10cb3cc2fcd906516a2345696227c2324448b92e648799a61562cc850810cf46c2b46524a1e68b95314615a3f85f906214194b311927a38c3b9925489d29c4b)))
(br 187
(br 27
(k 9 26 0x3dcb343c4f8c711e29a21e74a66404266559962061d4e303a471ad645a0a17a52d890bd1165053d0878e25f846ca1a064dc8e89d18e48ca30f3236ba8ba846cbd1b62a47b8e718e388650a327499a3208b2fc324f716626e6791d0cf46c8090f1d239c9985f9622e8a689d4bc19638c8b26e51c4f92f1ce31c9f9331472de43c22cd32022c4509332f51107125c2f48513721e23c4e8c71ee5687b8e326610350ccf18e32c8d8ad17a57d25043d1b23e2fc2b926232718ab0cb40c4e9231a61567488f0d327c38c8108f2c432c534e32f42b4409ce5a82228199e3247193d2a22363244ea3227e254bf11916f2fc5889d16a7b88891a15a82885081902548408649562d43288f16646c4e8fe1e64bc599a60f7464b792f31c0fe8d92f4044dc4449b9e64bc3251b10a23c234cb13716c4ea3e1562fc8f91b2aa31cafa4a53832cbf15619c4284598e26e97854a4a514478e921e11a8d833ca93dc39c5ec2fd0324655b1e57c38cd309713e1fc4dcbf1a646cf30a90a92fc33c4995a57c2a4d31ce388678bf13e22c3a83f95623e27c5092e15287833ce31565e8c71ce46cc90e70e73cc2a4e323617e699620e24ea2e1a63244f4cb1564dc7185598e48c519250b340c45cad1171a68d88d94e18e15a558ca21e958638ad39cfb)
(k 9 26 0x7988f1252fc2fccb0e2166508fb10a31c610a91261344685f96228432c6d11b25419cab0cb39c3289d15d1c632c3291e0c22744798e458738c71e62acad0cf14639ca28e911e3cc998548ab32c8d850d1b27e13e81a6e162698679663ec23cf711b47c1dca10db31c5142e8ab0da2f24a8c70ab1c64784648f8930ee514cb12a54820946284174353241e4318d319223c5193a5381fc4099e44438c558a69021d43c88b05d2cc5348f0db31c595b532c2b45497e1966985f9d21c634c9f0699d25896a0a68fe33c8d8fb12617e588b31421065e85f98e1024e85984997a2a4711841529185f93a0da274c910f2f4184c70d928431da31a617e23c638f32362225ecbd04d2c41b0bf08f184748711922a4aa8d311c2746388f2323a47d86527c494518fb11a36c6985199227c2091b1060822fc9e962164328ba45817e738c723657c8f8f722cad23cab3dc878a10f22c47d87ba4a40c278971b62cc4f8e70e32fc2a48b15f31c57d110c71967486785d2229a8678790ee22c7d8c71b60b440951202568338cb34cb50738c24286d8639f61927b86114213e7184f4c91b62d4a90f716c4dc509a6274588639660ba1943b8d910a26e568ab39c4bc8088b14651c638aea6e38c929050e345c4188533c32425664a362751f0f30a93dc4e8db15347cbf29c4b))
(br 197
(br 37
(k 9 26 0x58a36284599251d24d44693747c8c92516a27c1c465a2e5ec47d511172869686da7e22e18455933166564459ceae9050c71ce4282351725e36c8291d25a544999f60fb0b1184458fe2d85885f8c22225085390a46436c5993e18e4ea1e11a214959331c627c969410724d42a8ab23211c388638a6494a30cf0e91e62ac3d85a99e2146113e6988b86390a22c9289d1927b82fc8b1c64ac9792306323233cb514734c4bd4127e1ce34c7da3621e998598b51622ac23c5d18418485064885464f711b0c73ec50d3327e43c6d8ab1e60c27b8d314c4448fa4aa586c85a99e32c46cad17a45c16c5e9f61f6698568c728445c7ba9a21e31c8d9412964ac6d8a132446c7da4a4b85984d27e504959331f634c6591916a1e617e658b31743cd7913d23ea683ec5d28a22cc90798ba2cc3f8c909a24c711331664285985fa5ea98478ab2f425e205372322aca31170bf23c4995a25e196266649ee266518d316a192538fb38c92843ca70a745ca0828a3217a998808bd2d42fcb124a1627d8698cf08b2f4498e918445d4d46ca9032ce315a8b85713a22c498b117a39c2ac3289d1c659865a1e1ce3b8739b61b68f8648cb12e5184f9a60c945c7385e8c24d4bd88c96a3dca884f9d20e26985a9960e27983a9465f85a94d08f2a4588c90b14445988893e24c4e85a95a0f7464ab0b54d46995108da2250c8b11f07155cf30612143dca333d03)
(k 9 26 0x738658771662ac7382e962284368950ca4584f8e73ec38c478812b445c819a622e2fcf70fb05313cc70ad2142c456a6625c5d1624cc6992b14624a59879a1e2ac748bf0b21521a85492a11e508999034440bf36d372b425c6498e1e632c9b8ad1ee2fc738fe1964294e19e0f25f93a1520f65888f0a932c428c20ba32c298750ab1ec6384a8ab1442ccbf1a61ee3ec298db4dc4e8e90e927c3a4b107199e34c5691e1962cc9b89f0ea8c96a17e25c658b324a19e444408651d25a8db13e0a650892a6a16a4a88193a1666485087b1e632c2e8c922c2fc33cb534c5543195312a39c269371022ac2b8652a42a4458ab13a2845691e13e14c8509d12a284799191ee32c478e708e1d44288d0fe2a4610cb16631c7492b3ec690db16a29a5486da464ac33ce31563cc388c9071aba2ad1707b96a3cc71a6622e2ad2510f34c2b4679331a643c36cc729c24c9a881266494918b51b636433c8f40c2fc538b11b634cb784589e0a21c4a92824cc8c946192236638548e23a4fb0739b24047b8b50d934c638fb0d94948c8464c74cc7187b8c74fc3251f07b4bc5301b97e554678e718e1c64e86991e2348c86795216a3a5030bf1c46111921e45c6492523e3ec970c70b33244090aca838c698f636c538f30bf28c7d85f85f962298889171624783cccf36423c2ccb532c4283dcb116aa683dc9f8f31622ad170bf43c82992202444658851b22ac3298e26e0b344573256494a10a321e2064787b27559))
(k 8 21 0x1ee598ab23238ccf2ca25c2acbf0e317e6582851b0549566581b8ee27c4dc7b1a60612fcb10649964b85690a1c646c659e68b86489f1967d85686131c2c4658659c636ca89471e626e518679660ba39c4ea3e0bf50440cc924a7b8738f70ca4644e88f23e3ccad11920a4448f87ba2e36caeade15a2fd0f0e73ec2a467911142274a58b311e698498bf0422ac698c219663916ac8ee1786d0f254c4785b05d2c4428750ad1262c47d91b11c318234852cc2ac598751fc2cc659a615217e5892f1d25448c94726647c478851f63dd3714215636cc70f32061c64786d84132c19d5d04128c5082e86a648468a3274a70f70f72cc5f84f0ce2c4738a704f14e5589f0c228e748fb0e915a6384448d8c71ee284cf23c2fc478999d211e818a134c23c9711b11738c8c8a690248c45cab0a939c698c732cb5))))))
(br 157
(br 167
(k 6 17 0x27e6c49690520615240d790d346c8388d1715d4888879b150caf8b8a4a2ca14eb4a3226e5bd35071ad234c7b869a7e40cc491910a4d54911f1f62045a93528646551)
(br 227
(k 8 26 0x5d56d52c7194d1115a44498d2ca4f4445c108e0f70b5b11350445a571087a6a184b111b19743d430651c45c5190d0ade5d5b50e3146a881628793324a39c7194b1f6b789faa245c8d9c12326854513507989e31c5aaf216a8c943312408598bf18e296659711463dc545a124a0f343d111111ee4951b11945c4d4a11171c431cfb25c25a8789722e2fcd31a10ca14e5f8e722e414c48a28db5c42d25894346c2fc6daa6464a91a12a234ca1867a223cc59cbf1f614533cb30bf20422c9991724a6489790f1ce2cc5f9462868da06196292544d91f646cd08a11922f485)
(k 9 27 0x2fc8faa24444d427a9aa4a292a89670bf674495450d33a5691496141695251124aaf89a8c205a388a8a8631a8c88caca2d61b68c8b58f340c5cd231d246c38ca11f61d28b850a22b882acba919266a899538a684c2855aca3a45091125a3249ab6a0bd5c47d8d09b651c5f8b52a63249a9192a421e40d43058b3a8f9750e31a6798ab0a746c5451111123e598a110f1a633c5595153432aa49193a45aca90469d21a6a68839325d4535110a7465850558b518ec394b1c65345491b68c46465a2e20e4644656726a51c7491f222928328e323e15c639f6c085388890f142309190e9324264cb043cb31620841883925a2044aaf2324a9087830a7e27d815ac32463a9615213cbf14b14b0ac5497a23243ca38db222204388d318e1543685917a2245f895192284972062325bca888114e38c8d94326a152588d32065d4d096a25a5a49e8b145c43c97871a067dada0993648509693d1f631cb49494dc16a0cab5a6e57ca98549f6152409353121c50f0a94144f4b8a2e1376049294928e4f45ea322a60f332c698b326a28c4ca6e29c9292e09ba1e799072d652c92a220f74dce70659ee4bc8888d1f634c4b9562a634d3f0599524285f8ab19e32465855a0ea889288ba7a32c54a661f627e5fa0620e28c678c716f4cc428972920c6a894b15123440cbf0b522e3cc928d34fc33c838e227e8f8f738d9d2ea624b68d329a5c429d110e228eb583508e20e92881ace45c5a8389c61645989285eaca2d4719424fc9786994722e2a4b889924a7489294d25a524f72668d8698a88973425c48b97e2d6598879ce1d2638c90e92844bc5f9961926786989ebb239c5493552c32d3f0a70e31ec4c8cb14324a8b8739520b141cdb1a623641cf30e72cc4648394343c27c839f610728e549d23dd8151423)))
(br 67
(k 9 31 0x6733c5e4549192565f96a61ca392f27a21e748711462145085f8b32ce4ad1b1373dc214d90e93241792329b96659c9592323e4c83d97a1372d42d48111a34c518a117a46ccb0f71b247cc70a69ee558bc8bc9a67185a840ccb12e59c2acb12564bc9e8d91792fc388851ac748c914216436d1f1c62f50709ea6a2f440d1b15219e739472462066c82b9a60cf6049789f14651c9e8d3112328c90d31665885a9021812929a9592ae51c9792b24639ca595f081464bf067a06b38819235c44dd1110338c74871a3e29663a4a17a1962f4a11322d42e8bf102142a3873ace2ce8c871a3e3a42f4b10b12326487486994238cb68b88e21422c91f685170cb1a638c414b3236236638e73ec6b433c24d070e332c798e934c41c81a6a21e41d6f135444184598991622fc3a8d92342cc64a3216a3ed510d31423245f8e9196538508818fe11c7d8e912e5583189921481a5e3245389f2b236c96935156204a68f324631c46d0527a45c9b882ade22e9297916f1e68f8b791917e47ce911b1035148292e23e7d88191b4459719126a26e889511021c48c8fb39c2d2c88bc8e934c34d4523223e889514fc1e6b88e92f243c739071b647c7d8c90b134c409192a54f)
(br 167
(br 37
(k 7 19 0x99194c991b19e588bf23e7484b9421f6c89511c626e46d110cf41c20c8111f19e3dccb0e920e38d53065952166a58992ac4f4514b30a92fc8f90f20e2ac828699621967d8db0b13cc20c32cb31c636c5f91f3dc2fd5340c52c2a4ab2067384c8509d22965a8cb31c1ee558cb0ee1944f8c70b32f44c859952204850db0652a4678d30a915c2cc8518e38ca7)
(br 27
(k 8 22 0x4cc838509b23dc4191114b0a5996b88bf222498fb23e29c156a596219624c7d91f6c42ad530749524082c44f6445c4a58c7232428839c61b643c39d1f25c1a6a592546c36c8d9170a1414d090726a24a264d3232a283894521e204428c95443ec6646390a17a798638ba166328810559e622cbf0f316625d251371c431c3f9c62924b51b0b317a4cade0e22d46d8e312a24a548a196241c409670b247c7d8558b120a45c5499222236c319531262d46494211a1ee598ab2662a4a893d2323ec8f8e72f503)
(k 9 27 0x498a9266254588530cf1964b88d9060cf464b30ee22e6991f09743c2d49f0e313e46c67a0e12e2ac7b98e1323c8db0791627d8678f722c2a44597e15636c8d91f0f23cca701d859a3648c8b8c622c4f8fb10236c5587909931c7485e90a3421f6b89521e6b582c4f30812a4bf5bc2de5e8549423a42a4b11060ce14c4f8589f636ca892e1622a45f8560ce1a84b8f20fe2e82b8bd1c4428c991b1526484b8a91172f53f1342ac658fb1b67384bc8d9661c67d8b11914948f9431252844d5370bf0f2748c910723e286718d94444d48c8cb1c4284599192141c64c9115442ac4c9592a54b0409563242acb10ae48c4f8db17e1c417e5591b3cc508a1ae20cf41c32c4f8a7156b883c966164508fb5142047d91f24ad08658bf21e4cd110f71562fc588b51321663c8658e2718599ce81820e5390f22e39c46c2e96a1627189f25c998998bd14c24c711e60b117a364970e24c8194cb1a62fc6d84294e41c6848105739c8f95223e7d83291f1f61665891619e13e5e88d9921c6928649ce17a888738a712a2043c8971b6174b50ab14e36c428e90e22650706710a2226489931d6f0b491a11aa28b524a1c445d432224b46653510f22250d59065102445190659ee41d5107bad6624799072364d4409252b25489a9192a264a962d25949694326a4f44b5792b246450d7136a1668895104c9a6156658830ae1dc7d89f16647c8785597ec582c88c96650c8f8fb13e5446511b0cb2ac9f9511f643d7d0f317e32c699072f21e6a1919342164508fb514284a885097a2c4214b30e21a65f9c6145264e740c0f)))
(br 177
(br 37
(k 8 18 0x40d1734c6d9331f622e6788187b1a65a85f8c939c2c4b30a70a7324678b5322544889961a632429d1b19e308812d45f9250f333c5f8ca5886d8761ec162539d223664869a2e1967d92e2147989f16a33cb3116204388679061fc8b9530cb46c991422f52f2ce4dc598a313e14c5e8a71ce19628c508831ce29c9999e2fc828d31f645cab10716a2844b88399634c6791711739c2d4db11f3ec9998e1962cc27cab07f33c34c6394219622459a8619e214770892c4214a70a32fce3)
(br 17
(k 8 29 0x16a36c6989716220e6788111a34ca89890ca7988b0cb1d4515750cb57c67853b2a0f6928a3151464204c920a1e68b97e21424a8d8b11ce29cb30b511b2c4fb0658ca1b63248113734c738c21ee20ca987f14e46c2d4cf2645085997a16a4dc9e92313e10a6c8b117a33c458e722e22e648db0db41469892a2214e7d95617a2fc3d8a199e4ac7d8f322e4b42651b11b4442d43ccbf1622e85eaf625e41d5126622e698b5946166428678cb22e36c710b513e1fc51cbd1b6284588c93dce30a70a725c464851d216a4c8659b21b2598684e9324224a306da325585a8c92fc2f4264a71e42f45f8b539cc7)
(k 9 28 0x6788d1814dc3a4599112ce3ecaf91725e39cab13e16647c548772c40caaf9192364d4a897e0b31945f96b24a1b6839111f64656f10f1191d25fa960a92cc85040ccb2aca10429562fc5499215639c6597a0ab17e3294b2d661c2fd071ce4ac33d1b22e3ec43d1f25c3cc5a8850f64444c8d912a4086786789f14e45cbf1562847d93329621e598bd34c41c18d431a62645e91923e52c464b317e2325a85f94b26645cf731c54431c2accb464464c911b25c2f47111733c25cd308b9e65f87d8a696a3248d8b340c45c819621a61c4a138c3dc50ccf0e721e46cb320e45c6485997a156194bf0a70db1844c8bd232214c70c71968f86787b95651c5891f18e5a8264b524a132a188b99217e588429427186d83293e48c8b8ab1ce7d88218e1fc5088b23234c648bf0972f43dcb796a0995ac698ab2ce284648c719e2fd4b08b5d429d0308396a4444690353422c8d8651c45342c45a87117a4c9522362ace912d1328b88f90325a7dada13e2f439cb31e61c43f8639b62a415673849a0e36ca69511e621ea28fb0db4442ad0332c31cd31620db31c36ccb25e8d9622a4c38d32a636c8f90711228c4f8952661fc3d8930a7284648329162f41946596a4ac1acab0d345ccf0ab16a3cc5890219636c2d92b2361d24583529645c818c70e22ac5197e19e28c32cab1a616a4b8b105a9965f85e98e2cc2fca71430b5464db38d8b)))
(br 187
(br 27
(br 182
(k 6 17 0xb316a5a8b314d45c5f8c9342a597906dae25487114d46c45cbc951132b784c9462962cc4ba222de0d4a710f3ec46c7d8a71662a45a8ab40c11a678f717e31ce9)
(k 9 26 0x46c32ca115648c4f91721e2fc6c8b31ce46432c738db11627c5f89909e1745187110a7b8a4aa217e0ecc893d2a239c64a860ea0ee588678cb17e2ac549b251c46c4ca221ee918ca26e26e5a8bd1923a44298e3b228aa6885236445030a73ec28c99a3e14d50c2fc65a6e1a6598a32322143ec7105d324e30e31660e24b88110729c54c8312b1fc2f4ab12b0b65f83cc970c743c8391132c2a48b0a909e5183887f13f2a4459453dc50c9aa3633c92a3639c9f8a913e5448b97b23e0cf31d2d0c719646cf717e23e3dc5b03f9ee2a44b96a24645d0f10f3ec26e549161523dca360425c538cb17e2cc549371f638ca392f0970e49193d2666983dcbf142444598e72364143cd0f0f73a4465330cb2864cc6c8f72ce8b8719f6a58558558b35142c4e32221564c86790a1c6388bc9451c64bcd31710db46d8f0a316a264548a15342345f8ab3242645e4c92045c41c9232f50308c296264b321e41c41cab125464458a19f61664a9170b329a544bc9ab34a166a589f1165a81aca19a523e678309665881c5192fc23e8c97a27e166678679e618e878739162fd5f0cf23643cd3033d1b38c6c879a1e28e738879b629c7d859a3e236388a325c2fc838a722e29a324f710724c4fd1f0ab17e41ca29ce2e24f4918831a68788f9f617e2c45a902548998559425c47d8bd143232718b8966166698e721e157514bf23e1c61c6838cb16a1c8810ab17e46d2340dc70bd13234a4fccb0fb31c538a10e7494284e934227e2e28795218e838549160ba33cb10fb25a518a886109e2fc5a874b4222c548b12e216cf716f2d28d8458852a254c6582798e888d312f13e43c5884f9ee38c4948b9111111928c8b495267855aa21c67d85a97ea5828c4c8cb33c5e87114d17a3f89192b2cc1f6a88b13242ace70b547c33d0f0712fc38d110850e32fc8140d8b))
(k 8 23 0x8c8c20c26c99e2348fb020a733c9799324a43c998fb324b516248c9793321e45c4585599247c7f0850db2d49e9912223ecc70a728c444429ce1c429c770a727c1845a8a31625e83248512643c5996d2864d4388a31162f45a9421ee28679867a2e47c3cd0f13e39c32c812a61e6698c71453ec970699e65f85a85393f1a66789f2a62ac47d171b60ca7d8b89ee0e2214e70b88ca3245f91f0ab4f5190a717e2d4812a44cc4bcf71060b52cd0f08341c33d170b52243ccbf0e327c33ca30831ce27c2d4bf10246c2d4c702b38c8b13322e648719f6a58214ab19636c69830a2e2c43b81f85d2d45189f0970b31067b9472464bc8b87117a0fe4f93243c7388c9021c65f822cbf54c196c58718c28f8718e73ed03))
(k 8 23 0xa62143d8638429666c8c08db14e648678b32c431cb52d46490723632c718db11628c4485a8c92ac589ee1422d4639ce1ee28cbd0a71dc46c4dcb524a45ca98b31021e636c518532ac46cc71f64b8468b117a8f8558f712e4dc4590f1622d4a28810ae1946393e05d3a4518cb2fc284518e2082b3a9b93d0cea1ea29891f62ac448b513d45c0ca9eab223e9289b91b19e26eac95329a0ca9e8ab24abc86046546429c3291b10a1dc738d9162324812a40e34648d99e4144f867a1e36c285070ab45c45c838b334c4cd1f0ab0b32d4bf0e31127da9617e24a3088d89e27c33cb50bf2c41062386593e4c85aaa63ec205330db0fb2a4588419322d4509531fc3245988896a3b8679071b28791f12f0ab27c698b517e28c588b338c4cc678ab39d03)))))))))
(br 137
(br 125
(k 9 31 0x1a62eca885a98a2745492723e2c49726a48c648a31661d202ea2e1ec3716a5e82f4e92144c8a11022a45886591e14c1fd0f10f2725183f95a1967988f81b9965988791f2740825d9924f83cd0f0ee40cab89311e2b4648cb36c8d85093f26a6591d29615c1fc8b2642b46b0721543887509f94225cc504f23e4182e8db2421ac4185f34c22c404b68810d218c9d95a20c6993e24a6c8658ad23c4051b0db2141212b4479235b48d93a1013144089d2ec2b46da1e1d23144c91a242284629462b221447899246116388ac9423644f50123e43c2851b1232da51cad11b28cbd0a797618c2989d32423643c939b242c478751761fc80966638748569095b24a4e4568832760fea98671b645d3f1160ad5fc29a4e324c70cb22e56c4d4ad10a2cc6d89324e42d4f01f95a5d864a5e57c8191b1622a43d85d9e623ca88a32ac13d55c971510e22244a88526e3654b2be1963f8629421168f89d0972b4204a91620ba5e88f93e23c18a2e853cc52ad2707f12651865a4611646cc90c512e6d8b68a5a9a56c8e89927a1b6202658710ba4944049911a156b8859a4224e428a31929c89290214f32d4514503b4d51b09d1273648f31c1565e8db40ce7)
(br 139
(k 9 39 0x3145693727617c8896f25e58c0712f5070ba3cc2148115a3649791f22215247c9f94524e234799925d8314ab15a2f4930589c6324af9450be4449388f9e61ac8b2960ca0fe314e325c38c9f8649ee49c4587b15a4046c8b10fe4e87b94211611114f23d390b15149d93f12a4bcaf97617c3587720e20c568a127c4949785e91e47c464f713e57d031111b25a80ce4787b1062a4c512e1244283720e22c4990315a7381529c86ca8a222818478810aa57c558c5184bb09f1743f88195a2224b88197349c4450726e10628a62a7e24e45879a5618a9d94b0c509323c799ce12640c9d9272d42ec5588f16a08e4b90729639c7b2fc2f44f848cbb22ca584948b42c4b8931562222b42f8bf12e2744512f1844bc569ce2325a98e1167483f88b17a42c7393212328e204a583f1522fc2fc970951242aa5d8ce2169fa0e4a44bc9d0ab17e5a88390a2222841fca29213142392f2164a49f09f1742044e49f09f444990ab14220c9488110324e474949627482ac74a5e0fca58bf31cd324c813146396d2aa15cbd86b1421e41f85f23e3262b29fa1612611c9908157c24d4708f19c3d84289716c2645d24644412e559a605f25c978a141c0be53cb522c1265090723222c4b9c609911e5a89092e284f30f740c18e508c61163884493f2421c4225452062042221b9424f8158279a616c7195f2062847b89f23e2644783f1164a8484888851161565085712a0fc2d86b09523c5152f0a12f4c509727c2ac4f88e1c4319ce12e3645e92912a2644449f23a174a391a12e3dc564853242d44a84098a324bb16d2322645d8859b21b2af88109206e3c86d10a1b24588c96a5686491f2fccb)
(br 146
(br 142
(k 7 23 0xb527c6b0ee17654899204698cf60451871166234978549920d3184bd0be8e2b884092947c18ac09ce1024fcb88db6441ee9189198e25c518571ce0e45e9470792d48d8c90ab0b532c1fd071e618c648710f2408b8a5e36c31431cb533c36c6488d2a431d1f2845c4314812fc1c66789727e2ac918679ee4bc5d8b30a347c315291022fc5ecf30c5324b10e318e2ad11)
(br 162
(k 8 28 0x811b234c288991962d42744ec4488f16a2526c9031964084e91a31c458db0b67143f8d90ca1644489d1d2114ca9025f49960451c411922165e8710298e20e257ca95c45c47b9662e27380e41d98e46c3d90713a39c1155907f2ac388e911b33c132638ce1ce4188b206196196558711d2264229612042d4679b63241dcb30c516627c55952508174408d332a548bd1ce27c174b50b51b2628cb156274bf0679812047399d0cf364508a397a2cc33cc90892061164097e1ee3cc50a460f625c9789f3624ec8197134c19e699321662ec3dcbd3a4b10458b513a196838be956b78b30cb2be17aa38719622cc32d832a64ec698e7564798c91592163147395f23213ac288133c196ac88f1e66d8588bd1663883145e9ee7485bcaf98a1ee938cf1c61c4e28f31665ec2042d5474642245d0c51642846293d36c2f4588c5116468679921d83c89d11634c510772761ec798891962d4324bd2fd21)
(br 172
(k 8 20 0x41c830f339c39ccb17a2cc19c3f98e24e5f85491e063a9e2a4479231a641c7485117638cab0bb2c5391764e87b95636cae87baae34c2ad0314b5f452c9aa4e156a98bf27231c74849c204c751c8f2d416ab790b2aa51c51871aae4ecb89694bc4e46c8791762fc41cb11523cc134bd28e48c2e8db0a29e82ac699423245e8cb2c231c179190a11dc2acb30ca156278e31072fc8b08b1524e45a86c9c651c33cd31b60c539c8592716a6382acf719e41c4f94732c2c46795f1d2104bd0d318e554bf0e719e1c658a0619e888484cf15652c2ad072d24e4818db15b39d2b0314ab1c67b867a0654c6d88197e3a469a760ab34c638e314655cb48cb4bc53)
(k 9 39 0x610ad2248c8c51522ac112568611529a83ca220c25a89084495a2a45112115ab889907b90319e2d44c84e2f47391b0ae508508f748c1ad2908f84e04e5f8cf16a16a628b4a0639c889620752d45d84f88b0c52ac958e725219e5890234c9c8339552729189182798a4ac699192e258473929272d8858850869a0e5a8bb4d419cdb04f91e1ac73903106365111230c2598364c51122e8c710a46c218610f218c2b95f1163cc738772063a44b9421ac8f8cf1661744194722236c5d88f0da228b785316246827c55a9a0ea4488d1b21b6508c72e2554464b30b358595033c479292d42ecab0bac0871116214468b30b11660e4d48bb0ba2144518e28e444c51230a66494605a9562524791f604458b31ce31c6492727ac286591111e59c4283908a0f232ca10db1c433cb30b311e224bb0212d4ad11b0739424445d9562c4328e32321472c4c50b12d448d290941165889f15d2d4a996127a364558c0966156648469125f8554b52725c4598452c22fc3088d08b2b48c862a223a4388559b2324511543dc51d210ab22227ca69962cc51cdb25e1214d4aa9ce2aab88839b22365351f13554c3dc3dd4f0f747c9388f25e7186589918a1324f8d311e4bc9f8b35a439c7b91f0e249ca9a7215a22454871142654534c9132124368b51b236ccf09713e2ac478644812744d4a92321c42de9fae25f859d692f63645a9350c22f44c8d325e104289d12aa4e4205954a414d3dc6c94722242d8116647c444cf33213e948659ce2369d8bd11b2fc46d710e25bca992f24e4e55d09d09d3245e88b1663144c8a94f469))))
(br 90
(br 167
(k 9 35 0x15419446c9395d4446906791f20e60c798ad276508d252cda8bb6a46c93715651d390629396a52b0958ce5889ba0248cc483dd750821d22b54d2369089094d5844e48f1b513712131c69121104588a691e4e4809892fa18e23d232c246c24aaa1562722cd2b5444842a888ac2de89b96113a2049098d11e5451925e14d4447b88caba29a9a939111082a886288f2a24d4b10f731c23c9ca02216aa86391948c53434c85aaa9087b9d243d5909cab2584a995f19913a49caf9372c22422a979162a68631551fca88ac97a6845bd7d1a62baa38a690242c2b5231514644dc95aca0f32046390717f484265392b21948c8ab09d404978491072c42cc79ac218e18e6d9d29aada10f1371963ccaba9a4e4a58b12a2c095523623cb292f132948314cb1b21b28d9031ce55cc195317a242748a116228e9c8939e61474849ba9a0f34650f13724e4ac74a021b6be849da12ca4055d1472fa97813240996196698470cb256678329622164f86297620e4186c966062942b78511ce2ec859511266d84f89220e548f30812022c4338b3152558798a12745f869a1e9a8658cf0993dc4192713e43c5e8bf0d32c418a329ce2cc6ca52a28204c502559d22240aa222412640a421dc238b12c218c2cca90812842491f0629ce43c7b8bb31c33c2850734c444264c54651d)
(br 195
(k 9 30 0x1111514fc238a12ae40c31d3715124e55c9f9610f354ca38cf4e47b90f1472228f8aea760db5b51b11132a54d551554ac36c7b8e718e4e521080a725845f4b0ada47cde99521e42c8ca5e18e2cc5656128e564248c72762c48092f242b69192a225eb399e28e43c95b0225e3486daaa2ec2c2508b30d2604d30b30b336cbf0bf0d91a5110a139c4841a473a226045553728e544b692f47c2f243cbe99932a34965146574a88b12024bc449212325b4ac98a11f0cf3144998e404a88f31622ec5484908e4acb09532b22cc46cbf1461e655a729a8c08692c2264b2a521321ce65867a722721fcc71614bca883d97e2ba478bb2521ce58873873932808575611327b90b11b26a5850f081242544aa88f1794a4f30f718e4045951b2c224eeb8692be59c5ea32a283143299e1b64b8bd1562ec7b87f12131c2384dd112fc31850abe23e3b85fa5613218a6593915644551152089285610bf34c3146390f4651d0d31264acac8a912e4d4af8bb27612e6d8a10a947c0bd0b13540c2ac4c9e61569c8a391f4442ad2f24e2c4e9)
(br 202
(k 8 29 0x7b8f724cb3890a0e23c9388ea7e0d21c93725e302be8a133c558b312118a6c8bc8499327388c97a3a43dc7398e176314408f348c33c9792913b3a4d30932fc584748b2a528084091d1625f47392912441c9b83d8494749492711d47c7390311f216584908bb4fc19eb2a366d833d2116255c8092f2c2ac88c95a1b618e74856a3e0fe838b11462366992f0ab3cc36d03097364314e71071120f2508508b34bc268598aa4a4204490812b4314411814742b4c70ad0612cd1b14d39ccf0b311b2b4bf4d42ba52c42d5519e48c42cc0921156a688d93f56c6920258429a56ccf5642fd0325e0b32b69aa323326043c8b11d240c8091f2ba584ab9551b223c5d8bf1ce57c91841594082acaa223639c479510cf4dc46cdb1072ac6388d9d20d6818a8a322a82653f24219e39d1b2c22846391f47511)
(k 9 31 0x2b21672aa39c878d256c3ccb0ab25448fa6a06146c1fd815340f35653511e48463a4e0e91a44d4812245444d5810f632c8d97e2a240d8d13711f4847b90321e52d850888d2584cc9a52a2be85f88f97632c4c8c098e33c4d4db15240c8d92751c26e3528f92344449d592a2e882846134a6c4aa83b1122fc548813025656514d0811a52909b8f3176acb7a2b2808659210720ac8ba5f5211b25443381693240849152134405651621b2404948b124232c5f83585d499314811521d2448554d46744853524e2cc628a92ea1246916116233cab89f1ce41c4792306a508ad9510cb4a54d5142fa41ce91b223ec0832a021d2534a39030e949c534e715f4eca5840a462422a95765c1a8bf089124ac9515b409b92717656481584908395143a8628b34d4c884cada0c2248e90b0a8a4d4a9252154268890a285d484548991a40d29fa220995141c8750aa565012a28c8678a10cb264558b113e19e888659b60ca5d8419522cc2ec658ee26e6986989731c4a4448a921e55d190cf12e28425ccb1665846d8559767982ac3647b90332c5d86b2043149908c8d63b8b115219e418a10cb142698738cb48d071111662a4bf0a90f34d51f474284594891322b23c8ac98e1842b22b2739032a64dc67a725449da0217aaa91f2c226ec089d13946c594810c194224e558810a13cc8c840b025f448d07059ada3dc8c8bf2aa4eca88c7202b082a850ac28d8168ad0424ea6a1d2948204508aa2b4749673a26448395b33a46cb084124ea68195392aa0c54e4c70891244e4e9049a36808ab0db5e4ac8b091e2023a52913948c4049d1591624083dce96041024c84c9231851951462ae63dca390b3a20843d94d3023cc408e909a4bc205591a151436cc08bd19e2645d87b2244e8ab0ca3425692930a41c248bf0a2464691192465cc73893a7241c9d92f37a56cb09352aa2aa8f91b4455d))))
(br 76
(k 9 26 0x2cc2720e39c4a88da22404458850ba0fe1686915251c9186799623c4e89a847a32444444b10f31629e88911941c33ce313a6289a91d2c22368c98e1962142c48d2842cc5088f1ce38c4e8cb18e27cdb0cf20428c588a10b8a6e9c8144cb4d433885051314799951660d30e714265a723cc5989c94626e9786996243c5c55130217a83879b2a16633a461624d43499e20248c599192365e4b295127e41c31c9f0c234c4e8a310a2a223c9f94d2325e8209628886396508e48c9c9191125443586118a214459030fe34c12e568c732cdb08f0713147390111a0925993513a166569520b3314569260761a631c270a219cc083599e25c9a8139522465985e8655848c8b88b124c1a8938658f320e919610b34d409ca9232229011b6275450652055d1fc34894abe49c9790b0610c54454d2ba464828d337a0d91a5230b34f41a4a10b30c721e3cc4e4e31013dc83b0222262a6a2562f48788c98ea389d05d10119e348e72a43cc6796215a2165bd112ca5542b4888612161b46290f4d433d010cf2c44e8209a64144d52315111e8c891a7a11e54ada20e1749192f08b31c59858a36123284cb216097194174571c651c47aa217a8c8858cb14243d6120227545031c7121e46cd91522362a4c51c61425e86d10a4043f86595a274589261a622c514970fe214c88a122238ca988298e4a42851b04997ab08718b151c5445d0d32a51d0d920431c448cf08543c5488b1a61fc4e90336d4f)
(k 9 28 0x3a43898a2ae2f4b328e4dc314d90e32842ecd30bb47c3a42c50725c3cd0f0e915663820ed898a888314bb063b62559b60f32ace71470f72cc25ce732c0e22845498a0a9176628d318e20e55b621d232d010ab39c3a89d1624f85e855055284588e733a41c7486d0b20642095a55418e5087397a1021d22a95a15a548568c517a59859962156156638bb1522c45991f1fc3cd0f09398a3a4d311404f19c7398a2048f8c912623e48ccb25236c2acc721e1422ac4990b0a14d4919112cc2886da0212a2849d1ab0f73a487881252548c208d8be648e325236c36c9f23e1b68785598e16641ce70c932c364408c719643c248b30e21dc8f8ca0c525c658c734d7904e4628a91c56d2c240cab91b0b1152aa838a3a11c2c8ab0ad2cc2a4692b25148789d1a65f820e509562c47491b1461564089198e1565d88397e17a1b2638e91e6204ad0bf1dc31c798692b25985e8509026583154f1621665e87b97617a8f85e98e2b48785697e49893879a725349d91911f2762852312718eca88db021a511152274bf0921fc878851e641c2389f12625c63821156514ac8e90690812fcc50d610a2a893869284232629a618e2b50b0a11dc314cb36d5d))))))
(br 142
(br 125
(k 9 27 0x18e32c5a8a39172ec45cab0c549c598db0db38c79905284d68b511a264548950e365c588772be2ae5d838ca124c4b4cb16617a829352dc2dc598d32be49c589054a445c6392318a22e4b93b5c42dd510cb20e738698e340c2ac5b88d9c634c518a916630249c5492a1a646c598c622438c6994e1a658849a5215210246d572ec1565d8a70bb31c44abe28e14e5b89716636cc785b8f35fc639052a22649499613241ca884c94e2c5490af8b5152838a71322cc6d8cb40c18a8d92322e40ce71fc1925388916238c50871a6e14516a8b92716636c558bb14662871ae212d41c8ba422762c46489916a2f496aa20839025d9ce18a4845893b16636c5ea5216a38c9098e4f84f4ad9a65249d9051921a65e87f0b732c2dc938b60bb32d7b11b176738718bb19c3265b93d16639c93aae0e334d4b0b70c54a47197b05e5184a4bd09ea2e628a125c29c69a0608d97a2c4b7206a386588ba524f8648ada4ea88314ad9a61c65d93d1275244b93b0bd4b42245da0627aa9862a8a0b76845da8e06140c428b118aa885e8a70ee28c448c629634c2ed0332c2ace70b127a38d3741d2f12f2769c98722e7189d93e15c328f32ae2a45a89725a2f4938db18e2cc7397120a18e948cb26e8f82dc4091b13e588798ab8a11453cc4991b2dc9786393e34c142a397a0b52dcb11526285088512e24c549031fc4dc950930932dc630850b10792649488d0e927a4a4b70ca27c979a62cc5e9a52065385a9123250f)
(br 139
(k 9 28 0x9f8973cc5f88c9a61fc9d85fa561e68d8c718b38c1fd670bd0f30bb3dc718d61c61e61dc4992917a4ed4f0b54bc388a90e327c3dc832be2365f98a32d1b12a5149d88316a27cc09572a62fc558959632a657c5a8832ec5494b59c16e7198e28a1d28d94b13e1967997327649cd358429eb094b2764bcb38c92b61e65f91b17a31c7ba1e1191ee53c839392366292d2ce38c4a4d911a1325eb22024cf31c42ace3314365672322d4749595c432c698f728e13e7194f0bb2ce38d1940c2fc7b8c726e18a718bd1928f83585f81c529314f304138c4f84a4e351c5d85bad218ab885f89747c1045d8b50f6ac85f8c52b24ed0f0f32242ecf70499a626e4593b3a43a4ab06b10219d030939b2b388d861324b10ab2b22549388d0a2902548b517a3243190339c2dc8d85888913d2ac34cbf0c529c24c5596a57c4f863106838c71ce1c69d90f1d23dc24e359e690825c3f8a90ee628a727658c9b8632a62d29584dcb720e32c8d88b12e798bd10740c8786593e51c29c52c5584c98a2962b8a5a5e8389713e40c879a60d32dc748990f60ec818bd1923dc4b89f1565891f0f731c2145e93b2f64ac4584299632446cc534a29e4b93d2da2366049c88b31c4f4bd9ee0c64689b93e47c4f46491f40c31d2738ca1)
(br 146
(k 8 27 0xcb18a409ee4f4a38a49c648c8d8d31b22f44fc711922361941c4b31c64fccf08139c40cbf1712c2b386586c9e633c7185997a28cb392328e8883cd110cb33c448b21e674857ca789f25e658a91a639c5e96f28e31448d372844441967b9024e49e91b0e224e6c96e1e64dc718a315257ca495727252c7b8e747c34c2365992f28a679472463a4b391f18a2dc38cbf0e34dcb111b05ab02144658c910a234738991474445e888ace644224939b235869911206204204bb1562f4ce9472ce28c718f72c41dc2dcbd17e29c288710409e625c8da7664432cb52a648cab89794628a6c8e71991b28898a07f169444c51922c85b8cb1062d4a98c914649c8d8b115333c3256f0c61e49f8bd16f146738658bd40c20c558a91622046718122236c4b88da8e32c6c8a299e2dcd3284162719031426049fa3e83820d6114246c9198e0bd58529)
(br 167
(k 9 32 0x2dcd31965a93910a184468490ae10f2dc650f725c2dc27e6299618cdb0931b620c5899e1969490310759c444509c610f544698b21a6748879ce3242dc5a8b112b3149490f1ee39c428e92f42d4264b72a4194464428d93dc918db1524ec4447ba36132878d30f71a64ec5488521e445031c65989390321e41c9f0629e64dcbf0810470ce20c79a0e2c4249761261663c8cb15216a9490709a2522d894a7e43c2649f09339c6d96f1532fc5da3e1662325a9612364f46990511943c748bb2422fcc707b8888b125e1a5072722a4739293146c9032ac2ac5981e5073cc9d92f25239c46c59a1e20e3cd390d34f4184cb0ab40c1a69c8b61a63dc819070ea71869a561a63dc6591121e40c5e8c90b68c824d072724a43ccb722238c8288399640c7390f1112f46790a23639c878b559c204888d947c34c8d9271962365e8c916274836c8d92b2e24a4509a615c2d8b30fe5488d8e917a32c4084096a318b388896a368544c522211c9588323620e698b320638c46d671074848f97653824665895a062ac428a90cf3cc69853a1e509291762dc564a89351321b2888cb0cb4f44b8d327648c444b711b43c444c72cc444548b54642f4658a716a2ac5b8bb41c4dc41c514f320439cb308148c6b440a4e1231e640a324e441c570798ca678c71370b31e626a221eecb89197620e3cc938db2464455310f166485290cbada8d89c91b0fe558214f72522845892323639c90a561422cccb8c72564a43c9c66280ca62a0e1e6538628e231c2ec9490514e40c639c64f83c8b115243c36cb72fc414a891121e48c9c8888f338c38d030e317683a3e1213148886796228464859a1e121204d308da0acb883a4619e3147bab614e948938f74ac5e850a3e166638558c52fc3dccb3a48b)
(br 188
(k 9 31 0x838748f310716e34d372ce8787f13e48c4480dd0765c2cc831c626e8f93d0b718c2cc9e98e26e46d3f05098e82846c9327631c719051424b45189f32c1a631d0f23694887863a3e738838a315232c8da060b71466293b13e2cc658891ce152678c725a47c818494641114dc9f9271612ecf30ee19e878879b21966988fa0623e5087b98e176464549032fc33c5d9032c421e308a946c5bc8d8b348432c2ad1152449c8d92928a5449d8a911240ce709909732c6c8b11ee3022c4cf0cb39c39c4dccf28c4fc239761961fcab0409422ec6593712e0fe558e71ac2045093e0d91969f8bb20c1acb086292e2a4bf23e8396a3242dc4c818a9d8b343c55859a4e47c47d5110f2fcf309ba3e6589da062067181854719b4b43a54946c1d26985484d3cc558e32065d45a962162292ac9752ce4ec314e911b36c738c91c60b65f8bb0e747c46ccb206888588851ce3dc5d8cb0bf2d462a4221e4096110a58cab9490c65446c93d54c5f92125a08b34c5fa4e2244f8f708126e3dc9689f24e28c449b627e9d8e719233c4eccb0f31454ecbb0bb17e27e658cf132165031812ca4b4b99272c655caf89aaa62a69d8ab0bf40c34c6d88528e9f8b293b5b42c54946c2c47b8cf1761745186d8939e64ec5d83916228cc50f616a0285a8da1272d41a8591d44685aada12421499112328284b738c3cd1f41ca7)
(k 9 28 0x991022842cc6051117a2221663b99e2fc36d1f19d149444b10cf48494a6e2b6c886451b1562fc51a062c24484987727e47c958db25a62cba9452461027b88fa06222558264888ca25c1d86917e36c4a8a92cc43cc72ce28d190a2810ac26285da2217e24835a7e54c5849fa6e19eb38889ce1b246c8892d1cec88a8a9205d87e1dc73869152628f70920d6c58bd2ac544a68518cf26e1dc5eac218a364b71611ec4458906b5d426e62932525810d31ce364888cf2848fa0e25624e7984644094e8790518e19e3244456117e878db1022ac8c905252538d90f34ac63a6e10f10f4dcc511652c8289716e4ac639321e66588ca4626e324a88f31962245f92b2723645e8b2016a678ae27c9f85b0fe132699731472053712618a9594e20c29cd91112ac3cccb18e508889510b543c6594b25648c63a3e040a324ec518a29966291f1924a45e8712422c45091b0b7176205050ae10a558cf18e7b87b87b8ab4153d09ba36b385391f2364145092311b43c5149c9272964ec8293d2464c88898e7385a85aa362ad0361c46c508cf1ee3cc2853d176464e3))))))
(br 162
(br 128
(k 8 21 0x16128e16a1427499e1a69c91725e1a643cfb0968d91766788346c274a398e19e7b8698ac8ba5f8e312f2824648292d1424e48d93b2525983a48792f0e22cc5d9071162588f2c413a698c70a713e328b30bb4bc41ce30cf3dc9485d8e948434cfb0e34e53505f8ce1ecab10339c968e32165495722e3ec3f89713a1c66385a97e314458ab0d30d25d8f70a113a2d44151b08f2ec538bf156164628f736420a8d9750c64ac5f98322e33c7492f1769f8628319b2284b30694a4b7)
(br 144
(k 7 21 0x45d4f38cb713e33c7b98f26e17a8c84f8c935663c639d22de6d82f4e924623d0f10b34c2163ec638cf31e2cd2536434c92ae62468287d9234e445c494e32e652c8290f2a6978858fb4ec7383a4bb166216588b70fb2d48785d9a67986285397a48c2dcb116a0ecc78479561f6ab89f18f33c17a718d3159285531530b138c4e8a219e2ecf30f319e6d85a9252fd07)
(br 160
(k 9 30 0x15638cb296716e0bb1758d11e348350b7234a9022084638650da13e2fc5b86511e31c710b20713148190526a3dc9684796e4c82061b95259831a0823ccc51ce548d21544ad4718e194479b1042044b086d1ee5a818a269652a4b38b316e31c3286d0224642c8210e409a549d216a594490fb1192a52910716e1525f9051ee33c594c918e235790b514d2f49790720a234478bf1762acbc8c954424a8c8992741a412ab08be8b7494949322c2b694f1922742c88f11a084bc9b216e3244ec990e326e6c84ca5a39c388bd0fb2ac45c59cbb2522327388b97e19e2fc8c89d2dc4c8969d25486c8c918e2646797526e192748e717e2ac8f08c96e31c3f8bf1ee364739661528286c8bf28e1647d88f11b324748bd123265031840a6534f311e152748710b298a34c738f72a231c5d16e17e3ec64a5a20e4b499026a4a16a3295d13a5342c9373641dc4190717e39d3505aa322dc698bb19242c3f9991f63649510b4a42dc6c8a941481)
(br 176
(k 8 25 0x3b90334c5d8db11940c638bf1074bc2d4b711e2760b4cc8c74942dc5d8fb1562fc9b8c71a66c8950894f4264798c9414811251922a8412722f42ec6787d96e4d427cc91ee2543148b08331c40cbf07d9524b8e233a2ba40c3b89d20a3244a8992049c8b517a7481dc7b85e9b21328189f1c4538952b236c5a96612f12542c2a5072323247113a2ac5388ca2e7185d831d571123dc2dcbb139324770e325ecb841a7e0ba4785d8c617e5a84d50721e28e8c87ba6e45c36cfb132495030bf0ee33c4c8b72cc51c678b996e2ac4698726e1f6494c91374d44a9b219245c819072f44bcaf90b2e643c4ea7a1766c50518436c6388d2e643c6295d2de16a5f89513a3628598527a46457d251b22f4aca921391074d4d325e36cb783659711e858f71921a66382f50729e71885966216c3841dc343c40d171d22722dc638894f4166678c7414a1)
(k 9 26 0x4141b69c8bd16e2a5072da236bc8574bca0eac883a5616e97853c5ba725e44e8c74f426a4ca16246738838a3aa62b285830af239c59a4a18e23d0f0678c72d4ac8e31529683648f29e4ac5d8bd1591593dca7a0e34c4949b93d2ca798a38b546c41cbaa6a12533c5b93211a54c9a97d1c44b52313716a5753912512eac92516e5a8408b722cbe94f1921760925aa6a24a38841c612b2748798e329e9e8a7a46116cc89295217d41cb6985276594a48c92469c89a85b99e16c478bd27a4b4990a495f27a858bd2462655d6c4264e7074a5a51c9e95d1328782ed791ce264e092b0653a5052c412527a564959422ecb6b422fc12b1f69c94261c5f92329a5b4b395b24a718a79e6162828589052051710f26a2dd292320c52ae4c98927a2f453c275193a42c4c3a5a20e464558839a611e878f309a39cb51191052745a88116eba8628459663882d4748f32062ad2d1ce38cb6a9a18742c9da5e0e922c2d4a70b72642ec5b0f361c41d0527e36473a6a0b13a4464f31c69485d84b8e22043f89d19220e6c8e73ed51)))))
(br 172
(br 32
(k 8 27 0x36c5716614c7384285d2ce41c1599e9b8bb17e4bc284b74448290333a54ca49011121ac419192e659c928fb25e2dc838bb17e3d82b8f311241c548bb17e2dc4908512a224588c911610a5087b14e1f641c530371b25985d9a61f6638bf0951b25b831cc54fcab0f30c518e7d8a72022c4b79532b620c5f855a221a6b3a2e0b71563245e85ea422cc6381e4b71928b9426b45d89796220eca883aa20a28c8a8a0640429e31ca11624bd110ab1662dc468c7504504cf0891621dc53a4a14e22e5b97e718958a7092166559192064042e8bf10f16e7d9672d465429c4b962164229411162545a85d0d23284289299e34c5e86518e2ece9)
(br 52
(k 8 25 0x16e4845a8b74845e44793a3149694911a2f45989094220ec883f8816643ece70f311e8184e8c51e5250a918a33c9b845a0e34c9088918e2d45d8d92829c82ac4b8e724245c4e4b71663425e8929a64146390f2842e86ca82088929211243244e84aa822882c84aa422f48512125a5e4828bea4a5bc285072924dd4d04e942748478479173a431cc514f08d2cc6388f20e45c629422424a85aa720b55e49b89522e53c469b28886283c94222c2488893a14c838639d22243a4fb25e48501)
(br 42
(k 8 25 0xb08e31a62ec2e9050a24288312119e27c95116628951b23ec3c8d30b12ec315511067989297e18a15650a2226e74833c851b22ec9288b2dc2842ecab27ea98508e924a3244f8e31062fc2e98e17645c890a118e3246c8792342844f8e712a2c4338bf17643c6786d1663ec284c723c2544f85b96659c7483610a2920a6428b32323ec8098a1744687d92a22433c508b70ba798e90b1544970c50790c63a46d86390a22c1fcb116639ca111424a4086d08a4042488d50426e7984191e33c5887d9760813ecab0491f63d89096613e5f858a561b217e3ca922a28c8a48a216e4bd0109722425ce92d44443a85091e3ec1a87b0ba3a46c941192214bd)
(br 12
(k 9 24 0x106254494718458a72042ece7214314d317a2225f8214c5144878c708b2cc20e6c88398a34c5990f17a31cfb05ea4a8b84f8a71424445e94d48410a5091740459c629622d5212024443b93d15638c8385585a9a611a5d8f729c38c41cd331442c8195316219c7b8a61ee34d4b0b5504444bf10732412a718a71622f4509012222d48589f2968b85aa1e1c66385aa461567385d85895234c738b321631c8090f3ec8f0a721e0ba36cb51762567b8650a716ab3821e538b534c368bf16257c8f08331443cb310b31c465230f72168b86286290a2a46492d17a2c4fb07d8b60fc2e8b30c720c2c46c88314270c6b12e19c1148b8be13a2985d87729c4bc631190454945392b5bc31c4f12533c5f9751b67187d8b309a2c45e9165b829c929620bb12a2889d2a4134a116a164638653a418d2ea408750da13ed29992a22549c98a524314b11d21643c8ab9613242c52105b8ce2c42c89f1b61e44590520625c5992116a508444b52420a73650722e36c7d92b34c1a65b90b29239c4b89f166878538c50b507a4943a8850ce508951d24fc3283592e39c29c9c9490f2484a090727c5d83296605b494a591e16623ce333cf3)
(k 8 20 0x13a838a741c508b31ee39cb10a1072494bd0471426c85098a20e288629021427d87d9521f6648838ba31c08e4e85109e34c534a90b514e2c2549021025085a8ca31c4446d1250bf41c8b8bb20a46480839c8d0cf34d110b12a47923c71af245c7b88f0ba2345993905391e3c8fb12d2a4274c90b14045e8114bd0d317c418db1662ac2983d0d6254469420a994e839b2125204a891919227a8b8b31f64045893917a6296e1024947d88d16a24a588f719e09a6494917a31c808a13a42544e85396e1a67487b11625c4f8db0c920ca48e71561623585b8e90723ec4589528428422d4f1061a67d92b1ee39cb507911e38cb306b02128422c79176324548928a90b64848f149152204b993d14241cd91d267838cd920e464588c912a3a44d4a9272524274a1314f3)))))
(br 182
(br 52
(k 8 33 0x15254a0e2746398d042a08548a2224ce9b1063a822b4711d25e45e5992fa23ca387da0a48c1d27d8610f26648114153441445a7a1b26649e8bd0f28589aa1e2728b8859350fb17a5682517e1f69790508b1c48b9390c70f3324958d319e2cc448bd16aa6a421f64148590f20e20e698a0af233c990a11211c48b87911e17a9e96510726464b42282a48364a3a721b4cc9b10f2224bc8a09023a43094910b264ab90f149132d085098e324ce8878e2968388e916613a548ad16a264a48d30b536cad8a09c62f2a396525a8c87486987198e4849c8bf2ba42c7b88d93945c264558e311a2a4979f613273a4633d010599920c2484a6879274558a09b218a408990b32844bc6788d11e27c7392b20e0e45f9031563cc5d9212b511)
(br 42
(k 7 27 0x1c65f8cf0c648c328db1a631c4089f0b245c418890c22ac2048b93d3144856708d50425c569d21ce2ac4b9661a607938cc710233c6d89f09f2ac3197927e5085886123c2c45089713e11655888af6192968490ab16c6990f18e23c5313d0b1184d9135069a4636c678c74b4bc951102584a6847a422927489197a102a0896881464b50bd13727c8789191e51c738b31612426385e9d220e648698c536cfb)
(br 22
(k 9 28 0x14cb52324c8b120e5ec6495108b55c5f8639d20ca1d49715a035184490c74841d84b8991922cc48463942388678bf25a5486395716640c53a220c519e508fe0b333c4b89f17e41c568c70f3324d90cf13e1b25f8ce0fe15a458b51520e4468c92f42fc2f4538bf1ec3a47da0e19e8f87719222225c6d86d11a1d44f9070ca1c65689097e4646491612e23e5f8cf1421a65e847d1931c8310b0b522c8785098e116818f71f627c264a719236cb31e415a1668899e48c8b88d9f613e638f70cf1a67486c9e619e6d85ea0e1033ccc90698db6b4598e322e5f85cca11ee16c818d90fb27c538b117a1f67182ccb53cc838298b33243a4bf0a7444096538b30812854f0c71c5c30c715a19e538639a64ec53c770d92fc8b85f8cf1eeb98598c71c43ec6393e32434c3648199e1fcf307d8d683b2e2063ec4f8ce3185e8a11f63648f91713e41c48cf306d16c53859a1e1b233888a0629e24659907099204444a70813ecd309090255831d1716a2ac8797e4781d8b38d64ec4049c87f47cbc8c516616a5048f14142c63855cbf1395044786494e18e8ba220c916c3252d16241c458b55ec4b4539d218e7d85887b9c60f25a87f18e324bd1350c95048b8b51f64f52107da2e47c3c8478c25445a8a71394b447c7b13d4d429cad2221f6809b25d88f8a084211f085912a24bc80881a4643c3652123227253c2047128248c6387b4442851707da4647831d231b6704958972642fc628791b21668095112d2ec9088b8991422ad110ec18a7991925e2042d51b0b540c2cd2318e2ca3148f97615631cfb5cc13a459920bb48c8d97a7383cc3ccd91ce3dc639762fc504cf0a10fe584db0db26431c9a8db34c365510548c258451d0109ba724b4808ab41c505232a22465886c90225a8b891a325a8508bd2de25e8b8bf1ee39c798db4853f)
(k 9 21 0x2ccd309f3149f8bd0ad97a4646c859a3e6389a8f30c736c8c8bd28e40ccf0db2fc31c819ce1e6484639072024645f8e715a45d530d34bc2b4bb14118e1b65695d17e2ec539174444fc698e70b12ec568bd17e31c0ea889b21e60f65d99255a3e3641c8751622545f8bd15a1e431c698e74449f94d10b4bc2d4ab03599e8384c83c98a6d88fa8e1b65d8ca1470e29c83887910318c5da5a0f2cc87d9472ca5bc8b90b165504c68d929ab08a397a26a82830a3214e1fc8f9192063dc418bf1662ec55a020bf4e4e714929a25ad09621b233cae95728231c5f8e715b45d1146c1b215a7d97647c265190fb29c598a10ad25e47ca3a060f285864a2e15a33c8f98e2065f84d5612822345e867a022c48ca361562ba5992d22e1ac45cae91f28434ca74442065f91b29a4bc7d87d94e2647985d8a741c16645a3e0f26786d0a91322b4538cf2163f83f8d919e3145e8c923263b5a1662f4c588912a25c798c909e36c588cf1391662c4338d912e2b4449421322f8bf18ce3))))
(br 83
(k 0 0 0x0)
(br 202
(br 42
(k 8 24 0x544509295749a8b117a4b45f9162822848d11e2542544909f1422c4ad1120a6962102a88794445683ca0212a448408d2137444b794214d44561151202be8588639422245449723e1b674a6a0d2634809290ea2b5412d458425a4f94122c9a92f1d222599020ea6949254b513e2b49a90118e38c559b20f32fe584648bd1a6a68e311f3a48c8bf26e40521141252828b08a6a568b85688f8a6a225a98537a52416aa89371a656ca4871142214638c94b433da50b14048c84ab324157910f0bd4b42ed3516234c638a11355844bc83a422468b897a022c2142909512dcfb0889212825845092e08d38cab0b12c2568cf1b223c2fc20c598a62b4a49411922342acdb22e4f82045bac2504f706990a2cc568bf1492c433c8f11d25)
(k 9 36 0x4c9251e47488918a54c264c889d09918a6345953713a23c5081cb0a2acbea22324225251ee11e7187b8e94054911108fb225a98d35241c4c919202324248320f2408711520615d42a5a12fa1b46384921e3a4ab93712a2b4c8854a5a2223254d092a22c69190e222240af2222534d91ad1ce23c548bf176704b28791024aca989aaea4bcd8b32414664928812ea644549f62ca5351709d19247c9a96f31a31cd08bf2e65e45355330a29a9d9052024649b8bd48455ca48d91a6314c8880afe3cc9794d16a36c40a5220a314718cf1ce1fc8c86b11e5943a55d20a31d6f292614908c23ec418274c90ec324b305b81e254418b3264185170338c212a4095d22ecc816a4c98a59455b622925e8628671d22082cc991c622c5d90509a1d44f89d3322885aa5a12a27448cc74040612744f9215e4c292b322194598512921048c90117a17a4c8830952d4274811244942dc6113e39c6387b18d3a43a864a2e6c45986491a2f4484b52fc324711b113a362288bd09a1d28087108256846d2b15655c4e93726a49445c4950725a2f68c9c617a464f707f4a441c3ed57404a9027d0717b494858ab206bc89505faf248c979d51ee4a4de9530b2ec85694d644828c8aca5745750136541))
(k 9 28 0x16e1c6949991562545f9a525a5d4611121c431c27a63a2e41c5f8d310a2ec4485096a18a6d9034e482895838c99166a089713a34c34d4925a2b45d92917e9a8234508ab8e73622fcc5185790ae8c2275190d309c9f66389716640c5689c99e274859051e459a4a46c63917232694d892d13e2244a99d2ca5d42e88520a282208510e26480e21847495d26a254c55043f8b515a6943c92d2ea6c48113543c6c852d4d2163ec878b509496e31c8b93b1b2c299d0948d92dcc69731cec893923231e829a10b70a13244f4c70bd3dc284cf15b54c5993721e4644f52b1575d4699731ce4157d17d48c55cba9b618e4146785d87634cba8b55e4144bc9571ce34c6ca6a2ea49447d392fd210c90649563a46114218c9f8e706133c4f86296a2de66497aea29ad2831d6f524568b792f3644dcb290725e9c89c9651162152d0db12d1b6614612924bc8b9392ec16a314648c2364b312d27239c478bb31a164a494115a45cba91925e49474b6230a142c697918e5d445917272908ad91f01942c629492ea3644e9214d42ca9a8ad16a2548b8d90615d4969492725fa2208f314c890323e2345689f16e2d4598d320a09738c17a718fe1168d88d96a4149688daba0991fd1903716a1c8be98d54c1fc2cc5717e3085d8c516c2dc4f8bf2724fc738b51ee42cab04d0e247a8212555cbd9032ca4b44a9a138a674568b52ea574829b15e41849d07f1f66c49a91b22e414a68c907f2fcb292d1a615a31a5f5253623ec9aaae5d42b44299924a34cbcaba6845a902364879521ce1c62cc3589f11634c428c531c3ecbb0a90e91741749f1662827d88da5a0e416630a9211eae85da0e5e84691113e5f88882ea9e67891888a2e504ab13a1b238c7d95f25e14cba9171411f62743ed4f4f44a8859d227a5d5210b331445cbf03c9c66787da1e12d265070e32827b8264c51662ac8b2dd01))))))))))))))),
(br 130
(br 94
(k 9 25 0xa382dd4118640c7d91328a3081852b48c22d3b2864fc9c825c5499e2bc5195311e47c528b94c41761762295316e514678c228d330cf15626c33ca926622c5791f22424c514cf08923c33cc727630cc48392fa19ea98b916c45c54d331f647ca711305da8a28c5ca5643c8f91b11e48ca493f42c184a993f22650c8c9612ba47da50eb2368f90e3ec899712b25849d88914e50c2ec5b14145c5853914969445c8fa660b716d3106b97625d630931362050f14529256457d41262474d291737a2ae0745b10f22ebd86b23e21e514b714122e8c846941262282548a31262bc4512b2ba4c58933c2e44091d292584474a312e22d0b59447c858c30c728c0a6409890b25bc9c99e2fc42d610cf1324b8ab15e0cf504a90cf08a9888fa7e21633c28d611424e4618930ba528408d223625630c45a1623c638fb2062ac5c93b6043ac204559ae5d854c8589fb02409330b60645493129c24e4745fac224e8d9392b2194b18a50d2064439191562bc549129e84689e9425984cd190a348c8f9413124ec4c96126249d51)
(br 92
(k 8 29 0xb094913643c50448cc72664543f9321ec3e93a0f69884d89924c2fc3e89913e8180e84ea821688a86120416c16c812a408410321c6b8b72861c43e93a3095e21c9d21650c69811087064148590821c4498a716628c4f83e84a0e42487f07a26827cbb23a188bc8aa07b274388f216321621c4c9852fa474ae871454a08a2115144988859026349e92208aac24098107234c598ab08126c2053315e22a289910268a2c488a952176a08638a915e3084548f8ab205790490f64e8618a31364fca491712243d0b14313a24e6b88aa1648c9919416135d452924cc6387f24e26c208910e24e42a86104f2649e94217e2ec4583914230c3e89913a1e4a5)
(br 97
(k 4 12 0x8ba66a294d15e0642d8a30f25e51f2c254c938bb)
(br 82
(k 7 27 0x1020c64cccb14e1e4348a913623e4495103123c23c7114225c2051b1261265989103d88f10e4093a49c989552324749c84f1c4d085107f34c4898d16f5444488d87b2ec4b8a894e5844fceb2fc2ae5bafa1332fc2dccb152284bea2e13a2fcbe95e0a72055308f0bb4fc659560891f413d1f03d12e3b8a30cb22c538930bf144488a111b0a25d85da261965983887d2bccf)
(k 9 40 0x9d27465a1e1fc7d0d612c063114a09170864eac627c2885047d2644785d11a19e13a879362665f8550be35c24e919165b8971a1142264a09112a25c4879190c62fcaf06388b0be35c5788711e25c8c96e544ab11107f204a711519ea9832c4f88d1172bcbc93b28e545612a65bd430cf22a5182869593a5843d88713213ca588b12e28c4f95111e5145595309d2869190f2724748c9d61421c43e87929655c478812325149c9230a72fc9991f2a6818658a12664ec284c728658432c652324e455a260ae0c713e3ec9d22616c819232341364e8d258ca691927a2464397d23a19ea984e8f65144784e9561564c8510ba18e519222a22fcbe9612a615c3b8970ca1369589893e1e4a28810a12ac5191d2da50c9c89923229c284cb24c17d274c89232665c4cb28a33c274ab11a54c9c91d232448438a71465848a94922650c6b92b0b71fca988f0ca24c4484e95e2ac8c9510ba14446899254514a19231ae25d0b0ab1492fd1b1a61ae2040b646c99840ad28f88fa4e28c538af0c64e89397e10b35ceb0a12ac1fc5b91331c224228aa246328510ba5d84b89f8af0c3996938b71d624e5f8b79512a642c4787112224c4682943c1a4fb12e29c32ca09322ec9d0a1254264ab0a25984c45b021c8112e27c46a065f89314532c389810999f642c2bcb712e51d6f14615e2f6234bf43c0b68f853ade24cd30af3ac19657a2e26c5c57d0bf20632c44956196598a0a4e28a6843088d28416c8193d13e2ac9d8a121624c4c8812442845790f0a72055309594229c8a855a622248c8bb2260c49e8390ca23621c458d314654d1f07e1444988d1362cc4886589d21e174af33ca9)))))
(br 136
(br 98
(k 8 39 0x594a4aca0b61f87b20e43c498cf2745189f0be0ce288b704d23c5d83d1152545a8aa8da11e2747111b16a6382d49950431c4e92e48446c27c514c4144468fa0c7264818bb2620824e861114554308720a72645d13b1311f5250a708a2a85388f0a72fc5b95324a6183e89222e0fe9788d2ac31c558a31942d422ea092531caa82918628c4b9310aa1b42487d13a4d812e28c6592233d1b20e2ac8fa3a16e11a6394b29e54c9992f10b2a69291f2ca2fc5588b8b721e634ba93b2925b49394b33240c8a92516654d3116522a488929030c7262aa96a2ca2ac2ac9f8c22eca59535042545506b47422a558ca23e2ac8b9832f21f4a598d2de1565f9570da4cc4c8a4a3a42c32d1512223c33cb321e8d85b986348bd)
(k 9 35 0x234389252fc5bc6912726440c9f20e43c508a308147c9d0bf1565344f91b62cbe95304e9151325789702351520e4e95617c518550af1431565094e1422ac9531c206057a2e4eadeb292523a54c50c3ca2a53c54d270af43c4f8a312b41c4c93613314618c3889b12e639ae08b93ab789f8ab4544950f2a641c0b61ac9d15e54d1f08f22c4b84e9325945793a22cc29752b2574aa92104643ca68970fe474be96332c1328a90706232cbe94f12a43c6310628c6b96e16e24c539a62c221c468a32a634d0b041c870e22fc24d3b3165f49d1a613a3185fa361fc22a1154c47596d116a193a564aa8a0a165c46b85f14121c9084ea4a0b72744509d5f48e9020bea684e956154bb0c711729c918a12a6194ca95511e0612fc810a4955274cb0af2542bc9909d28c1fc4388f22641c454812acbe8d704c95ea690b1a64749109124662c3d88f2826b44a83905a23e6584ea6653423d0b32a5f4228839a62eca9aa22664542650b2cc6185d034a8210b47c699330c649c9da9232a23e42c93a922dccc9c10aa168b7ab208187225ccc9595958508da9215c3888a292b08650bb24a55847c690c645c538ab08a4ecb0a6248431c2445d09a25c55a9a2660d28faea13abe89594355442d512d4048d312dc504538872b2408bb296b2887a924ec9393a1261c891af2292859132ea48426d4d0ca2ca8f898a2a0858bb27e4eafa31d252a203ea7e5b849c9d2bc639320bb22a9194b12e5448582dc9d5bc4f8931a644c538a31662fcb08ab1024782cc9d13231c559220c717e4e9211a613a93a360b72746d1254742a85d33c2884b828ccb2822ec9197d29a234a997b0bac68b515e1761684698e26631c250be90f63446885a9e4cca68c716a2b85791b14e4c8308ca5444cca089993247847cc714e40c8588f0ca5f5251512acbd))
(br 142
(br 94
(k 9 28 0x9985da7aa193d2b24949592f1564fcd299328e4cc93825e53927296b098f27e534878eb16547ca904f24e6389e92e23e58c839272325d85d8b6408690879612048f92527a85841c464b997648ca59171f62de858a321e409492725c457b022966789cb2210450c7d92f36243cb49a929206d112c087b16f20e1ac3493b24e53c979029e849c8163418b4f58125e48dc108127a248a78a710f33c48c998fe46c22ea78d71f64ac4f41d2de85b422c22865853d17631c31ccf62433c92b2214f20453d892465a4c89390fa4fcb902488798e348c21022725949e98e8f841c8127a6249f8cf23e1766384d8c22c2d89232924e450c6951416e5d9565087d98a18a31a2dc4d8ab0ca5489718e2bc08822d0b17625c578ab166308408269525f84b88d4fc10e548a320e29e5c89997e1b44b8b318a2bd3d0810811ac9f8bf15e24ca506d0651844699ea08a784b8bb184634cf0cb5b45d4392ae5cca58a718a5c4b48959124cc41ca3ac23ec35ca09731d629430c22ca745c998c71463ec29cb697b41c28e3fa1e29625cbf15e236678c54f521)
(k 9 38 0x2846395328a2683d0a15acd693f3226042a98d062164368110ca1e42285101794e52c4b94d17e30c489020cf13632c558638aa2a41e9420c4208511862fc89072024cab5844d8af142194a911a152598c71866446113319e9082a46388912216c3b9022cc6184599e9e80c23e92310629c6b8c32042a87715e5d81845b8c331a469693226c4128509121429e9390ca0e42894547c14d2848142c15e308a125413b0651dda124a45c9c93f3022ac8d1392923091f28a6288d85088d2047103e83197e4091b0a21ae29cb097d2ec3888d15631c8c90d0c694d1865acc096921a28d1f4944cd590a95243b8af08591f2a4cf0c5126152858cf05d9028f82aa9227ea58410390e22889e18a2bc5d92e1024a939242b885d88113e19c9e88b0f618c4385da162164982dca12344d8b312e144488bf15e14241c44890a1a5248791f0f25142851b17e2cc514bb2160c4288910ca6789c8e22e6b88d21020fa5d8659561dc578930d233c2486d13f31c1f65592a1c452435ca946c86a8208d1024eca928647cc48c70d256431c55881245150a921e1265393f13e26c3f8bc9420faab96507d42c3ec858da0da8f83ba2a5c8a28bb040ab24491f27631aa689f82ec8147c679275e41421d9261429c840a820d35149094124e28aa1a360915143888d912122d0959282144250cb21e2cc678c6a2e858ab82692614e8f8a2a761e4b910d10b26643cd08c0a3e4fc3aca68fb5c48114511242c9110b46c284ac97133c224710bf3425645d8b909446d395945c4464892ac41c6791726626c878bf1123ec24e5091719e2cc5f93b29c22ccb0bb42c29c5d9861561523892616e42cb90813028f8af0bf1862ac914f4a5))
(br 94
(br 133
(k 9 31 0x12e26b1a1e45485b88f264538494790d22a44c98a1522357d13d0d2508479a1224514390b92c22c28990f246604958312325c5651410991525c9250d21244688914e484508c214107f49d7d2de20c9f96511e644af89399e514998b2a462cab38af94147c48d430d74641dd0f3020cb4f4248a70c25fc3287d2922343c8a32c250ca78c548428454a4a16113444ae22825ca3631aa0a564ccb68b2a46684a691724e52c24d1f11f22c1c899a263ecb489189b12e46d7114111e4cc368991265b44d967464248a2a1e236c08a10a12c2464b692b4842c2b294e16f5945086d27e4ac6784911649c8786b0a25748914d04d594a312b28a674b68a514e28c509712324857d075a422a48c826ccf5043088db021524986b29a0ee5c8938a79525b8c08b909a154548fb2664bca711b23e20cbb0af811c5d59c479331fc2d8650d73ac4384396e4bc5c8cf14a1f6508528921423689391628d610975153d1472a62a48c9852560e4b48670fa4cc26943362514979711a15752520422c5c4d708b2dc5989919e28c4689092e2d551)
(br 139
(k 8 22 0x9364cb3845a3e2326791e24e6384109e89a50844b2a0e418ea686388d24c6114127ac2828444a9a23d6d093266a382bcb7a6641c9f913232644c098b0825d55908f23e19444d615741522ba5ba3e30c47d4331269cb09271365c8a095619e8d8b198f10e104504512426283151b2562048992320630d7d12f14b2424ecd0afa53c628cf0a14e48c91f11a4c4ca9432c64cca70498cf5044fc61041314d283094110220c438b5a56b0840b3244c29a9ea862c2c496904d6443129596160440ca59a527a224558452fa624cc90f2d258c629913028c89f93323e5385bc2b84d98e6795f2860e4a08408c708d184b0a660b69e8190611142dca195f27aa682294d47c23c2a46131433c410811a5310c08870b63ac538931162a4a188d2844491b1722bcd495915f08a234b6943584a09194e565)
(k 9 26 0x44c4e4bb13658d650bb0bb284d72862ca2fcc52a22dc5046454529654cb6943302838c78a10a14e48914108b2ed59143107314a893316cd28b324229e4fc8fa4a0bb504448a12425457d0bb1462ac264c72a62349095126626c61a9a49c2245c4c520e2e48d9812fa5649392143c524a088129a5c49088923e4ac9f9310bb44c878a28ca49c11b256d09424c45198e166262b298a2ca99850a4a544cf0c69532bc2a4d71024cc878bf24e2dc224309072ba49c3cada20e2bc972361125a8c715123e538226a39332a2c691f2822cca690718e2bccf02bd132ec8c849a822ce9890f10f54446ca705c8a5534838d729611c5f8b39520828c8b714e8f8a8843d49285a506908248c8f88d232524dd9712822c69885088f534a88af33d65028ab29280c4a515215e4c83f972184d28b326629c172938cf14ab085caa20f62085285d9025084655115244a7a18e29c4c8a9099152759130aa2825c8c316662a5e0cf5f4c7262204be8508c225e538464cf1522daca1d614e28cc72ec4c48c87210250c8f92714a46428d4115e5f44906391a4489c8af14e5248c93154c5949c8ae112928b32422ca2c698861292504ba85724e998448b0aca2cc284a953454cb79330d25c4908a32324946505398e41cab0a1057204a18b708b1a4819272c214e9788f96a12f204bf0a330c33c6504f2ac5785b861a3249cc74f427e236b294e5c89e9bb21e51c8f97131e534a18b50a2284599215141726386d0b62fcb88a08bf22c819130f230c5389ea6224c504a316623e5d84c86243c1f521314224458a75453b)))
(br 82
(br 178
(k 9 25 0x678ab11208128428240a3e0e29c97623e5a89d0bb4fc99847d412fc47d0f1031f646d3111f19eab8478bf30c21c1164099e2245094332c2d46792213e5c8a9534469330c64f430c8f0632fc8785f92e1765b8838fa0fa5a88911b29c2dc988a72ac29ccb05798629c9909317e23e539220e22be9e840a9a18c5a84b932282c885bac25444f4911724e81c4bf1422243388f15255c878cb10f23e23c4b96e11f2dc991131565785f88f156488a733d2f0cf0a2a82604128b52e223e758ab2a228a509761024893911f4c447ca2a7a15744d3311940c40c4e4eb29c2acfb012c812621dc4c8791126783127a4cca88a11222d45789343c131124a29762e4548cb21e2843188d08728e698c301910e53a3610633c6580ce8793315e5497e29c18c2193d2663ec5184099629cb70a92342fcb91224ea7626247c698cb0914342dca12fa2d450c570931425c85388f9a625c549020af4f425c6996e2664784b8d32fc2b840a1a11238886ac66786786794e8d8204cb17e1564b8af0ab40c5bcb512219e8691f1724ea2e07718632c49897504d399923246c538a5942142a986585b942b0823e5ba8221d450a28bb4f48991928225e46ca591347c6599e09d50495923342624cc9592a6584a2b2229e5845392b186a8832d2b13a47c448933224bc9191b2a24650f08f2450b)
(k 9 32 0x1274bccb11a144a589ab09791135448195308f5f45789317628a9d847a322a2ce9851515742ee1895612291899aea11e348408bf286674c28fb14e5d4a79175c420485aaa2ba9c8678618cf2062bd471662643491743445d8102ecb741c8793327a49c544a710f23c2dd1709717654459a162d4a1040a5e1fc5d85c495902296348bb514498af20657449d513226049d0770cf5bc5a98b2fa4e43593d0cb584a994720e34c33c7f0af24c448818eb1f65589e897a3e40cbb1431a649c4cccb2728681e52f2e448c7593927e32c8197326623c9e89312e23e5b9860cf41c8f8fb0bb2bc6585ba1e16e6184095217633d2712719e6988388d21c4bcab10713a5ca7614f0894f4cb12622632c47cb733ca388d10d30c2dcb90cf41d171531864d89e87f12f23c488952a6286a28679121962ec67ac267481a16a689590b1212365d4b59031315742e59121a49d1f09755c434af08b32c2ec549452620fe3894d1662bccf02ed6f21631a998a7a9a2164d8ab204604991722161a913410d5d302b785f97220ea98e2216be88589189b0c620c818ab2045c8995145bc938bb5544c4679612aaa393a23e2ec46c47c99a2e2369d9612fc1c4af11730c30c9902d85a584288999322e85ca162361568b85da166783884910e28c4589915218640851097a362685f8af4ec7d8ab11b40c1885d0b742c2744cac265a7a13a03f8e2274b947c1c50d1965f49995328a21a2749910d0c42dc8599e10d47c9f886a0e49cbe88b07162c438b706225c678af2a642c2e94512a5d8ab54541))
(br 76
(k 9 32 0x1455445a9492462cc1c8578b316a9e840a161946049d2e219e49c868b0a7a4885b95216a289191861512d42c2659510cb35c48cb724a25e9e8b90998c233cc7274188950ba1442266793b2a419e3893d062584558512464482dca92042bc388810f24f44a94229223e4ed2560435c6589e96a2c25c89e9420772748120617261a1602315263d2f3420cab8851136604448710ab103604b0a7a0fe868a124d4d0a92bc4988309d1944d8d30fe2343c85d12a40c618b50652e418851216a691b2565f45384eb02133216ac94207250d7113d464c8a2e171524619510d26051504e89398e41c469222dc8b9253022acc50711524795d20625c31c9f10618e9d92b23628c559270cb2cc1a4b513b2040a94905b8af2466397d2362ac59b021049d01f8a32a65151f2662048d84ea8e13c819490d65449397216a6984d98609d23c2dca912e4ac938fe24626635c8b93a9f86b84e93b32ca78c724e3eca88b7a464fc83aaa16e1490cb514ba93b2d6316c08c255432c4f1262d4c70c70fe998a311711f41d4b16627e7d85751f27c27ca908b1ac2d44f4b720e5ac59a4e1d661823cb90fe5149795516a4ac919271964cca58c316628c54a3612f45c6392e6281092310e25c2565b93a35c4f8a907f32c3693313b28c2a48d90d47c1a4b324e1962cd3f13f2bccf0639330cb49c9d2a231823c5c92727e3ac51a3e2de2d4cb0cb146b084e8b32a633c970cf5242e5030cf46c4980851f19640c4985c98633cd742d41)
(k 9 36 0x25e4ec5b88133c26cc70722ac4881098922e2ac3c86b9520563b833ca156415243a3e20433d7112e4e9030b324c14c548a31565744b85526248c418792e2204598910d62dc1c903126698308fb0e240c498811ae45c1730c225ccf2bd2f22461847c7593313f40c1c8fb59435867afa5bc5489e9d649c818fb1969d94d0c617e9788f9ae246a385b8c745c4f4ab0b28fa12c8d90315216e558a34cc45c5d88b96e678819231524d93a1ae1c44d8eb10e28c7f0a9176498c30a92764ccb90bb26626c4f94719e32c1857d2ce4346509b154134be8da2920ee48c3188310e26c4b830a9223c9d14617e2ca2d9520d25f56d09d40c6189991f2bc204931660c2a681ae4e96e1dc33caf1265b4618b328e40c710eb48449c6f547152aa85785fa9622e999032aa8691a03592711f54ca18aa98e0b42593a26c2749f10640c478a313b2ec498d32321543288d20417633c7d13613a9985d9031945184e8fe22e498329720872743f8cf2dc21c4787d0b6554518ab15e24c5991a2ca2c86784ea3e2095227a1881953d19e654868771662bc308691c424cc51142bc314eb20630d5150459408f2ec4989f20e5e49e88f96e2248790223e8b89b1962446295233c5d13313d05f0d747c438b9186268771962cc558af0468cb2a4758ab18631c578771669994908133c2a8c5504be86d0fa2663c8a0ab22ba349511122445122a29c2dc23209f47c3297607d2ec9d0a313a194939672da5849e99e1764f4690a34ac20c5c9263ec8b83f99626c40c9711f234810d730ca488d98a15259a825444489114229d0b05d8970aa21ca290242c8c89b0fe32c27e4e9171d643c979a131a55c5050b02256449ccb0fe0b4b71a6094bc9510622442885d15e2a4598c30713145388922a4a8b5)))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000001000010044000100000000000000000000001, 0x10c5008000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000100000010044000100000000000000000000001, 0x10010c5008000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000010000000010044000100000000000000000000001, 0x1010010c5008000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000100000000000010044000100000000000000000000001, 0x101010010c5008000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000000010044000000000000000000000000001, 0x10c5008000100000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x200000000000000000000000001000146000000000000000000000000001, 0x1d5008000000000000000000000000000) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, true), (132, false), (92, true), (144, false), (152, false), (160, false), (176, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, true), (132, false), (92, false)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2.result
