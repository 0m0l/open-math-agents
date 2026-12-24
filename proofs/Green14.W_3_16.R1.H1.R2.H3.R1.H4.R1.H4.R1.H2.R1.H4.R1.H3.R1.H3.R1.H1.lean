import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000003000204000000000000000000000000001, 0x1d5c48800000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001008004000000000000000000000000001, 0x805d5e48000000000000000000000000000) :=
  ⟨(br 135
(br 109
(k 9 31 0x9f852cb89452cc738584a9a7a24c989712ee594c9b4634cdd86b23255cc5983033b062cd3f59c2dd2924245ca39232be0a494d67454ce72c255c499655158b29a46c688e72a25eca58690b72cc57c94a2230ec194512a152608a69213067484947734c4a4bf082aa634d491253dc3a51714d55c535194f41363dd3d17e5253f0a489b494b3a460834f5470518609ce1ce7b87b24251448cb71664fd8b296088ae2919212926ec3dade0b728d7f0bd34c3a5170e757c39d4703a8bb2ceb7a9a11162c69b5617a4457b0b72fc2225b8f72ce39ca28d50f6c1820d835ac48c2f4a492368c68d172fe5acafa360e768c934c54f1830aea5260453cd513a24ce709123c2f6a596710e1066a98b13ad18464b30f43545ca4612921cc329212620c23cab96662d4508f34c30c5983993ec98598519aa2f46494928a314458931d234c618c21aa55ca493f28a34c599523164a439d3f2ec4c448d4f2aeb7855c9f27e3449e8a32d653428cd551c28e24aa5a8a73cc993f2d64a45c97e0872fc30c8f34634cc995f0bf51d1b47c2465d8bf14d57cab9a314d5749491116e26c494b32c254d2d02fca88a4a22097514a697a32696868b662928c8ae9a659ace2929185722e4fcaf861a8e17e444ab94725257d3d0c35aca58f713d2dd2f)
(br 104
(br 115
(k 7 26 0x6a94b2922b4be88d28e4fc3093b22e4849495f23a20c8d95d08125298827aa99294944a47b0b2a624a48e88910e254a99aa1aa09c9f89f0fea197a0a596a9293d13a2344a91b24213a3f96927e16a5688b10657511053146609191531530a9a2219c27b16306aca864fc9d94b2fa45c4ed3112527a9489e9822e2a4892a3a5980e6c587b1665395d29221c4589493e286af96b18146c50d1d47c50d6f047ca714aaa852a7a574a9)
(k 9 30 0xa32745bc4e91f1c626e94a4a2fc5c8910910a32351d09492f304750888b314229c9d0672345f8b90b62248e8915540da4e892a523885092f1822e888a3622223c9793710228c950871292d44dca10fa14e4692f0a726c6989f122364449650ea1666084dca72ec4dc952de4945d8751122344d89f0f61749096524651ca70fa5ac4a98b0519765ad4323634d531725e83a8618ce11c948e313629c698b30a34dc3b9172be296978b510e1463d94a0c34444e93722e11730c8109f17a4388f16a5683b827d110ce47c4b4288ee52c97ae22949e9571574a423ca10a52e4598c1a3a2528d8ad04a97e1cc458ad1372ccbd0474ec15c7508f1b423d170bb57cc90bf25e50c8b95224226e92917246464989292da4b45a959153594aa8c13dc47c2aea193f2764b4a991e23e9484b52519c4a896a322a44e897a3623630c9791931e55c3b93b292474a9a6e1867185d97a26e222524a79430c22d45e84197611e53ca189f62c9098d023d4315d532fa46c94a4a26e4a8969c651829ce314311e92852a6e4645544ea5a29e50cf72b4e114309b976538a91434ec4649089a1114b4c112d28e254a5aae16a338a50bb21c1355f0a71763f853a3e0ae6485195723e4ec549212968e8538a892925e50c3888b21cb30c604d29c15c5b0f24bc439862864ec15d3729e7b84b4e311f0ee5d8478fe26e6184108f57c3391d0fc154242106929765191f23a1b4448872b62cc3e8b90f22625a83d08716a4586703094e568912f4d5))
(br 144
(br 143
(k 8 31 0x5698628c255110bf46c514651251d4c2843aaa3144ec5e89329a2e447043b326a9291470a92fcc19c21467484fa8630c6a9b35dc2e8ad0ee564649250ae52c5656731e2ce7195f0e351c53cbf1122524f85f8f617e708c597617a2fc5d8532b65dca4ad61c23245e91b3463146a94527a22d430a33a4970618c510e1ac49946252418e11761dc598d52944ec27c7099351c479a61522ba184a28549c2564649290a94fcbf1661c2398d561c4945d8c313e186a196d1454fc50d2d27a2e44f52912914a1292a4d52cca70c124a182a689714222450ce117a46c28d4731e11b354a51b210622c7111b24c24c599920e228c9493e0d620ca18f6286b58295a12223248d96b23ce7)
(br 113
(k 6 20 0xa393d4445c89294e1c2d5896b1e21c30c891253648b87093d1dc32470a321b2498648d94c46285989695a4fc9893d524384d30708d5252674648d952cc11432a45546094518a414a1)
(br 161
(k 9 25 0x13e1aa9d8a71362fc828ce8e719d26c438a720a2fc4497a6144c4c51c21462b4a52b2474aa84589ea7627c5e86d2da57462b0229a5acb694527a604aa9591c22948f13d0c91aa5d9472b62e4a68890c2554ae95323a38452a5a16d30c538c916e39c609854441c2324354b914762c2ea223145352d1812f43055915125a15aa6a8a14d2e2c0a360b7a9e1751127a3155305d8ac8522e25385d53cb58b71124f464827cb726ce70a697a54a4a0b3995385252be1865d8b323a564a99850bd39cb0a9218d2516656cae8bf15a2ba648c52da5c4ac95f23a2345e892b1624a8d88308730c65495171584a99b20d52ecae95929a16b384c32922e4564c11ee2a428cc90204bb1526a8b939c3426a89f11626c528bf2dc192738b913e30ca487514a5982d98a07b306649b24f51908896e0871a47094e2245c8a90d627c4d85b93b2fc4ecc10bf524364c511b23a4f45c94d15d18a6a85b98d514bd07f16623a5b8d9284e9)
(k 9 23 0x2cc871ee4141a65e8973a42a4a32cc2e871096a626a86a91e1723551105e9725085e91224a2fcd90b925a8c85e9820a14bc5e94727a46c6a96b22215c62d2507326c49992ad97e514a98a713a354648c517a62cb78972961ccc1893384738c311111b2fca992f24a1464d8699d211b34c539a327a45ca593f30624ca98d556c5149f896a7a11aa68a6a0a4745255912f4646a8a69ce15352c4f92d25e888be8d52224fc6295514a23ce92cc24c699452fa354a596f14527e8d8c0aa626c64ce751d670bd1922fcb79491ce45ca98931461ec298c32be29c2fc9ea8e5ac9d9112ec2965996f1a65b8538e918691823d3b0d52f4c285098a414aa8c49b2514a39592d627a928685532de674a59472524c44193b3167389293b2b24f4564a993f252514aa8a55344ed6113b324b5b06146136a989f166304495851aa8887090524aa486a8bd1495149e9592526989d888a7a494989052fc0412dd4d31239c9491148d4f))))
(br 139
(k 9 37 0x8d89e9920b32a653ce730453cd311d30c324e31194b446c7b13b1c655c4394b27e46cd5096a9a4c84ecb313b474ac8c1232384e90a6966464aa8831c62e4a7873a624d96b18b0d52cca694b2b25ac4d9192ae264b714f2ae534b08c310e236ad8d513e5ac4ca520b513b3544c905099534c58a6ade2a4a285ea9252cb316e34d2f097ac25ac5b8b0a625d85992f34c2596b2c274c21d53296274478a69723246083312a4b4b70649663650529206296e29cb30b746c9797a1a62d8e10b517a4a44b85e91674cc792d3542b82ccd51c21cc5f0b8a5e354568a10962f4b08b711629c2e8e12f62246085b1a66187b00ce61a5ec987496e12a29cd3236358a9861b16304a691b33e0cc2ccd30a698654c6984b1fc2cc5f0b722c2b83990e2c252ca72d61edc305b949066c989511629cb58bd3866cc3d8976ec2ccbb0b31aa604748bd3161861185e8c3252304a994e5bc53cb709e2a4968bb0b614e54c969a6d18b094d23653d5b0c110512a25c4496d08f62c3585b142618e108f3543b84f1d221c3d88b1a62ec630c50e64d8618d538d37)
(br 94
(br 159
(k 8 27 0x16e628b72a25249894d2ca16e6a85b96a458399ce166828d909796a16e9ea961b2318354b324c39c830b92a64f9230b347c6189b92220a46c979231d25f94503a4b32224a44191615c498d51ce25227a96aa648c22cc31372444a49f0b720a3a4499231864bc3f8e6ae8298ad25e54c54c50d1d2dca48a4a463144994d2a43dc52cb728648c9d94923e20c444c313e51420ce725a6083a44f4749515149b9231aaa194f23e25a3dd7f11f4a4355110874bcbb)
(br 174
(k 8 28 0x1452a618f4dc2b5532dcadaa253cce9913023144dd4329215aa283152f4c42dc4b2cc2cc2b5532cec482ecb34ec2cc9f12614d25e599a6070a6e5c4f71221944fa5a13d4b44154f2fa59ca493b262738c309e97d2a21d2a394b2762a29baa624ca71051c24c454452891102146708492925952515a624c597e29a41896853a7a888a294348c4dc4dce947c16e29d7b25a25aa68890aa19453cb69320992042a4a1414a284c86994262a521660c4b02928e91c25291125e17e8f89e98624aa685ba8a5249896f08b152514508751361dc28d2515a24c4394d2620ee22cb72a62cc2a47498a26852849946488918830bf30d6b0b3a7a4bcad88716624c3995326e698384c529a265290748fe6244989b28e22463053946414949311923844a8a915a534489ce8d87b8b70e723e494a72464bc204b30892642252d2526142dc748b30aaa885d85d91256c4a89325e70874a2226e488c313734cd5)
(k 9 25 0x534b896f28e414a29670bb595251814f424a9b85ba7a55c6aa5a28a1fc6312630a4952307327c2ca92a9e12d29e518b72962ce918a78ee286b594d2be264494c11453549d9ce17625a53a2213d29d1b073a7a52c828f713e94892ab618b544c091b29a5c4b489913d4a45c53b13d4b42d45b8c11aa3a44c8ad29e9b8c52cc3dc5989f34c474c314e1dd4524628c5c93d25a55c384b88a72ca62c51a4a304514b29ce11d5bc969252aea3892aa60a339cc58f720a4c49e96f1724dc978e92d639848ca7262be94d1260a230a68cb399715327d4327a24abf8a2a9e4ec5fd1f1255345449eafa0e926c8fade0ee979761252fcd3171316254af9652de4c45d827d453a4be8c112651c9d92d27a5fc518d329a4182545a90239c9892f31e342a289baae314685250c112426e40afa27c39cb912526e5444f89ea5e2e4629433a4b309ea4a28e5da2218f1432dea397e24cab84b94e64cbe8a796644450d230c31cc304e7125276a982fda332624ca98539663b873ad62ce5bca91511255bc5a94534c2ccb794f15234c6346d49)))
(k 9 30 0x14318d4941c84d0bb5947389d1a4264b50e327c748350e30c28f9c228448c7718a4eca68494e154c4993127a2e4304c34644594f15a47c47d112361c2748330538871c28fa4623e2985f8ee3542a4609ce17ead88c86197e63ca394d2224748f97d25246c748531ac1868894d17631448cd51ee46c749062622625f91b25239c9b0c94f455c6192625223273aa623e9b88d8c912626cab8c315a354a69c605350c918c309f2fc50c9918a4dcb74fc24a718832c23a4ac94b13e4ec2244b1ce4b84c8c128c27a5b90513624c738a71593544f8a110e3a416e6498a1927b8d917e2760c1474d514d4a49b8609b2314b08e913d4c43a50525ea582948b12220c6c8d51fc6948f8e706d354ab94525a1585f92f12a274254b70a5364aa8471293142dca707f21c564e90b71d26a8649ee2768284ea9a14e27c831ceae85858b1ee20c628e90c529c9b9761aa21c304e70e72765b8b918b2ec3548316a1aa528bf0f717e414738c936a2449909314e6295209ba524f4b70b750c182929ce27c8c8930c546c568929762ee2ae09e9b88f1ee5b8bb8c617c3647f08f16e3b839b1e24c2869293e25a24a8c9ce24a5c823d254144dc5ba5224aa785ba36648a193723656cb397d172a68a184c99252c8e91b2aa2dd1111126e7188e9370b7314e91451191dc59c9ba5a25a92892aa22b64b4a68412aa4fc5693b39c4b4e318b25a8884452553c8d84b5374a4499aaa984948104ca5e2049f91f2625c49d91b29e2d4a9a2225ebe8564c310e3a83647193254c9330a51451459ce32a64dc8d86195a2a51d0c3414474a30c12ec264c51d2a49660a4ad2a997b1452fc54ce31161664f91f13b23e4bc9b9232224a4988d514ab782953d25e51551040a924bc469692a22946c89322248c9893d59c27a5ba5a26e2dc9689313e57cb394717e3849192f2324c48faba30cd3))))))
(br 123
(br 137
(k 9 26 0xa784ca4a5c4558a30ee3a4a6864a7e3044fcd522e11ea093d4fcb0a524cc9f12320c2e45b286266569871334649b8e90ee18e6a8c5146495570354ad1926386122a18e2786396a20c48831d3f14217cbb0ad1924f89f966166192ab98a176928a59a628d2d03553f33620c2e54d24a34d2d15261c4b96f28e53d210a329e3542794731e106b287b24a27e638d3182688688970ad27c748c131eaf84a4a11a250c608fe0299922b4b70c621cae8b518a22c51cab0fe1dc2ccc112a34cb28909d2494689b22be51cc78a513e4fcae8d11c2594548c70ee2ac9297e2ba2b4458971323644888f1521533045f3360ee3449e96522a6495528e57c3f89497e1413849e94726620caf8b928a5f4ac8870c929494a4224255894a2e1a24949192d266504909291321fccf8b928e57caaa9a16e6a85c8a12aa63c5284f9824a42b9330560ea3084f8732648b9370ab354454910912a423c2954d2b41292665b91e354609922a63546155d13c102bf8d50915c4534ad145324cd9470a945490ade1822b4bf31ce7045426d4b12e4f8b317e5b96f2be53c9b8470a61dca69431fc9192d0f264cb79151251dc4f94b1152a44dcd909f26e4b95f17f29a6985997e5682fe50c9f17e5b84726e57c9f94f14f3243b8648a62782a48a95a27ca692212513c4f97612514713c9492327caf94f1454fc54cb507a0ea1a8449222ae9e8a19922a42dcbb3044fca18c52ca45c59d5d26e4cc929d228627c4b49294f2cc50c5c97e17e9b84fa522eca30b709b4cc5d8bea4227e919150774b4af929354bd)
(br 155
(k 9 26 0x48c4fd292322fc478a322a51c929ce8c8bf18a2eca19231ce16a39cc111d414aa88e9aa2864bd4715f4c4a882f9192462fca08952868aa9216c2cc6992f2844bc5f93f4b44753b13f11d0ea559b21564944fcd522c153464b31aa25c8a92d2764bcc9074a7e534978d52942b43a415a51a4a5f93f1574743985f9a61564744b96f0d63a8911760bb48c9e86b1a650d2f060a92544a08d32fa64c5189709e2ecae92f2865984753f4cc2e2928d51714bd2d0a553c2ac9786a9ce24a504b897e2ec59a2a2ba9481dd2f15659c968e71162ec998ad172474c909f96648ca38a32ba25ca79290b34545d92d54cbd01c25849915a11e82850cbf2f498a4a4fd6704fd7139d4d14d21cb897a3849e919262564a09290e22ccab9551761c24789fa9aae8a6a920bf494ab14d57c4ecc913d0c92842a42a4ad28e2ac9f85597e73894a760fe5e8b93045144555f0fe5fc17647a4a66c9491d040a864746484b0bd1dd7114323a9f8739494ccd50528bd25a29a8e95a57c9491517622a4a45251d2ae6a86096615aa18828739aaaa8598e72866494754c0ad2f40e9a327a4b4bf850a86166359495744893b1a69798e15a22a6a8bd2a622aa18b8ab2136a395f12548c17a519152fc17c2ec8f1b25249687f5349f8574b89334945093d25a4545f8d95542f49e94730429a3a8910a3354a393d2be2fc5d8952a64fc8d187075574bf8a795a4cc9695f2a64fc4a94a1423045ea520ad0ee70a322324a48a99225a234a686caba55c3d8d527648ca38c99432ec699494bcd1)
(br 161
(br 184
(k 8 27 0x63a76af8d117e2646490514f36c919652a255ca581ce689c22dc6a94b2be414494b31b63256f0d14cca08928aaadea493f0693a424a34a5e28a24a5f8d12ae53cbf89296629c9d93f26657ca59412f465431c68afe2fc604612ae704af93f2969682f523584106928a79ce27c598bf1d2504a49572465189d92d2926155312527e2de52cb69a22deaaa5217a16e909b20b73244845aa5a1926386ca82564a68979b61313245bd2318e4cce71d21c209931ce749519)
(k 9 25 0x12d25e614c720a564ab8d512f1b6a48d917a5ace161d5d0bb5944b5493421c25f88314d52c465590bd41452cdb14b18e97a4a232166638bd324748665671b670cc5a7a17e5346a95f4cc31c5b9591b62f4418b912d354508a4a0a16f2825d4d09792da4f95f2a228c57cc90b920cac8649aa7381cce70e72b25b8c93652110518e2ec4f44854957c6c9572764cca086aa5a48c5b82da5e09198e4d86312e2ec1789d2c212c5193e0991ce4544b8a326c5b8d61362dce9070a4a2e44ece920a4c4a89331494542ca639214b428c648d9344bf51ca2847829d214b4598bfa9e2fecf96f063a32a08e927625c91aa62a255c4d94b17e20c92a525fa42b79052ca36cb094f2ae574c48d917f2ba968688bf564c295327a1b2a086aabe3249d8afa2a1d25bd230d54a55506da6225a5745f8ae94a11e70905494574a908d1aa348b794229234561119292a28e90e728a9e8688e729225a9eaa629a465331492be9789e94f4a424a689294ec344d915f2523144692f33a3042dd4d28256482850a4a24a4b4e112d2cc20a27d253642826c8b720a2ed190929c2a48629d22464ecd508f09d27a3244a9823425c8af8bf0e2a28a514514e4144d9471ec2dd55047aa61fc8294620a4f5412b24a436cd539d210b09294f45d8a72925bc4f890a5e2ccab9332ca414968d522a48cbd634414969592625545e9650b74a44c54b12d2644652f106354af9231553a53f))
(k 9 35 0xe9474a299b31a5c45d8c92de1ec4c91528e45c4d9832665549892d25226634ca994925a8c83845e9bb32e4c4d18832fa484a2929156698aaa6636cc5a4a2665b89324617e09097e26c8c95125aad9311922ec5bac262c948db2a651855aae11e23a4fce92aa4a44fc74a422529292d17f2642a674b262dc998a32cc12d2fd5b1d24fc2f89311e60c605331252dc4954b22a2668c8a5b2e27a949572a61ce8b9235ac5f53315934cc387f1365744cd452a24f4cd85fa4652c5ca4a504a986d892a965749695324245d7f060a8262cbd9212fe48c8a95d25a5449e8b8a96282a2860aa68c869831cbe8a8b1a1428ea4a31eaba6624c4952311954c8bad62e24753f0c12ec27eab95d22a4b49193b3244eca31052665845192351c5945b93b22e5c4a48998bf2765448a91728a8285294624a8e8c928254c9faaa13b4956f0b29824ec3a88d0b339d3109da8a4b49e94b28245ca993f262ad88b9191b2af8a393f2c2296166a2a3a23a484c595513a999530b723c8a899a4616e8c8569724c4e959c17f23c4cd312a655c2f834c5b95b59cab94b45c5d8afa764a48e85ba7e538c928e5bcd509093125a1ce9f8d324a5989893d64c2de8bb3e4a49193327657ca3a9a0ab192156ac8e911a1b26989094a2924b8b897a0bd525051194545f4aba7a12c9896657ca3a5e27627a9791527e52cb882429d9aa2dc9f85da2e2846c8c111a39c3a882a9a4bc4d8b328222e6da6225e9489893b1423648a9295541614fd1714648845cd522a4fca695914a41957074aaa5f4a595725e525330b751c2b45997e17e17e25e5995a09e7396f09d95a698344ad61c1a6beaba0be93699a8e1724846aaaa1675554b1332962a4518c12922f4979b62fa5da4a1214c44bcb32ae20c998bf2d66489282cd2f5c46c86d8b33241b25993f2cab586da9a29aa998113f39c7485993327aab8a48db16e15a4089314a594d34654f))))
(br 115
(br 146
(br 143
(k 9 24 0xad16f2cc9d92929a6342051d11d564888a514351caa97a5643f8972ce20c519872aa4b4a398b2524f84a4bf48c5c82099217a5649b9760a8aba5e9474f45642d64dca393b2b6ae9672fc574b315617e5d8a1a7a27a4ec3587b28ebd89e92e2864f47331c2de2f54914948c5191b30e4dca58f212318731c31d472aaae9512d252d1314316b2fc5e88897628ca49592ce29c558639492b29d864a364f42ac2ecc751c46d45047a9e65cd51430c71aab5a5a1922ccaa94752d211591652b2a494732644c46d7529a2e2166acade2de50ca4a222862ac8996f0ab31c1e94d1c22088894a17e31d2325209128c5a8a707a2aa28cb30a648c295131562b8478533022e451cc732648d8b14318e2ccc98a113e52c569921513551d0b896f1aa4a4b324610e6389ba3a4f4166c1956316898e66881fd4b23a354b591325a296a285355d50cc98554b9604304a2a8e29e45859cb32aa51c539230a628cb50a30c2c58298c9a8e15d61c9e8b9242625432ec51c308531432ec4798e23a6ccb39c311623c8987f32631c5d9231cc51c51d8146cdb)
(br 167
(k 9 25 0x1552cc5c9130a31a23a8c11b22e22a65194b32455824571414344171491745b8b8a421922e43c859102284a2883112344818a529a1945388b20a304db10514536d4320a36c9498b1051b698afe2441826d96a1211049197a2262e88295a0751cc790c397136d8d1111320f41dd05156174d90b91b6aa82085d252274c90c12ec4a489a2a0672cc971a29daa6598432ae22c3d86729211c3451517d40c5e9232260f66d8891562763b8bb28c9f14314e2ec8a97b51c0ce5b8365211824f4818648832864a4a31432ec2ed710bb0a4b30449aa3044c94e0295c4264c91764f8aa8bb10c3245d8b5112204418b9083354b7864a9629c910bd14e2e8aaa0a13e2a664a261b2554d10b9166514ab94b246415490c113e2ec2e8a51422dc6c8d117a55850c3b95b28a5bcbd2264854711328628e9997b2aa52c5c557113176649b6278305030c20ccc09151362ec4b8911053642ec790b33442cd1313214e568608d92dc2fe8192152c2cc90a7a17451c599870832ec4b9b60b948440c9d296264ba95d09736c6085d93e19cab8d11162066c9922f840cb88ce29c5684728e20c4f8a297a50cd78aea5209e5c81858736c36c6890367c172688db192988489291b63245e9661924ec528e11562ba9497628a23d6719f524908908b30d15742b87b2921844a4d91432dc274990992f4274c90bd2b450cbb5bcbf)
(br 95
(k 9 30 0x709432d2688bd12340cd799115d4c4b492d156b88a3a7661c5ac648ad17a15d50d471594ecb78bb5fc8e8bf93e286419831662e251c919111065657b1712feb28a1a42156898aa8d7a86998aa91b52451d4b04dd71344c697f2aa26e649a715660c5996f2f6474a489f10644d5b0a1a366d8d091d2922b2475715145946d9452d2614909722b22e447459a9222c5e8a2923047a8a5ec449652463fa061846882655920a2dcb59471c24746494b4dc594385376040fe9ba2a1594dd5d0830bd1fc1465e9221a26484f14a2caae821a0a4751b13728616550c9e99215ab88aea4666c2b4631162d650c7096624650d470b3604244709121222781ad3327c3051d1492ecc7064ae2564aa97f306484888b715d2f4cd91b26e286a5811a67c6b4ccd799b106a38a188f2ba184528912364dc43b262ba50c224d113a9189dab626244450d651235c4ac94526c4dc8b0d918e2b24e96623628663a3a18e484bb5bd670649a22ed29)
(k 9 30 0xa72421212e4c710e13728629cc194b0c61cc05d2b450899252538a99c21cca35fc26c6709b2446c97a25c919330438b95fcb89332421ec3398f44c40c19d131465582e45eafe418538db116324c104f51351c99923286484aa96e20a48c5098f2663240ac5093344c398aa8c92e444c9b9032d42d5590c930240d3d07320621c9194e11327a304648d12b48b13d10e136ad96f5241ec648d52964f46c97725c3446a94618e354528c284d8f264851a322e426e4ec9488d5fc528a31926895917f2742e41d4568c93455503a95a55d3d0c129cb30d10812b444d110ba2e4ab1710c7324b795d20a13c6a55514e5b89e89d92934a1744395d2361fcd1346454649130b35bc831670a33240f54336c614cb8c127a224328a331e29d2123c29c638ab16e27a48d374744dc538a323a524d792110636ca399f2464ccbb1472b652c51d7f2f623c5bc6144e8d95148c9a32524cd532765241cc574a987f2aa899052662f4a484da42166518aa89e52d430ab40c18550c94afe6d88994320c55d9330221cb294d376414e89c336a5a49092d0ee69ccc97d156454989292de52d7f61c1369893367c50c3990333e484c594e2ec454a289b16e2f41825398f1922b4518b705194917a8a9550e6304a2966465530db64cc598117d57444ca3891aba6385255350c3445fc7332622663839992514c69472e451c6895318e6bc4194313c67c44d1925c29cc2976286286a894531a554a599b29a62c2cd1d2ba2b2a4863a46226a388314b2ba594a695b2922feac91d28e22463a762ed6f59c9f))))
(br 136
(k 9 28 0xc9255532fa1748d8b90648c11a2594c1ace3583554b0c2344a30b34a4419030fe5bca395f0c10c114620c6a895344a70952ac53cbb0b3136638a193f35229c2d4d11764a4182ae8539762ccd48b916aa78b393f252aa864a2a6d8244244511ac2d4d114622c4a87f17618423cd916e53c4fcab0b54a4574c11492e4bf0ab8ad2ba54c41915182689430569a2968971462a6182a18ad32457d8d0c94cc5551b0c1929324b717f2ac36c4a8a50fe2ac8a92d2665d850c9fb3246c56c96aa6a388d93f4740b74b4af8aa91e61d4312e4a43b93323613c8a99f31c4cc554b9236192c08a8976316a78ae8ca2ce8e8b522a236a394b2525fa7a1564fca58b32925045c8bf192296bf864b0a63424d4714a28ea18988db5b42ccc888731a564a192328e6a85f94d544574bc9492ca2d4d491b2d266cc68b92a25fd751752ba9085c464aca3552909f97ea18bb3766a4cb8971166143b8d118eb78988a1a7e9186395a29c484d5091a86c98a1a3624236c9f9262365189f8c72cc2cc988db4a5550bb2de56caf9412ea25ca894b1562a259a3a16659c6396b36660460d3f15d50ca897513f46c8e8970c952ca3a7a8f8a98a984f953574c7aae1923089723e23e908638fe3545356f2b64cc4844f89b51c27aba899246244a89572de2b45a8a39824cd4f17b18264ca39872ae63c3f94657c51c908d91725f86a94f2ae2d4ba8992be2e4408671225bc56a9623e28e9092d2665584cd4d2ce5a4908bf14b286ae822c9f4b42fcc915d1663247324616a949a20a12dc5c93d26647caf94f1163262549e98212a648d50b95bc1ccb504f2fc3089736d13)
(br 106
(br 143
(k 8 25 0x2866888329c949550732e4db0832a456841a9a32420cbb0db5ac20d6f22e0a7544ac8a51522b4b39834fc2a26d8ce0baaaa538c923c28e519430ce9d84ed7522e4b8ac89694625c5c8d11321a22a4ad0a32942ec5693a09e4a8aa85dad65fcb89751a2908a896729e64c3b9b613a4782ed6b324b302ec1cad625c278836cc4887b0b368c52ca328e1474b4a7151514918a913f4a4930a914e2cccf8811722342cd4d13251c2cc9311e19cc185d92225c2ecc90872b42ccd10c15d45f05686daaa5948c94e8d86d92d1928988992329a0ea498b39760a63987b1832d6bf9431454ec276a1947226304689290b31d4ba8bd4848d98e2264848d97113151c274b327e60cab)
(k 9 26 0xbb09717c48cb929caa8b51926ec2ecad1872dc22c22cb74fc20cab0ce0be638a7ade0ea4a49191522e1944d91e14e4a446d2127e498479230a717c8d8ee11e4555b0db14e45429cad2422ac398bb3221dc5b9231fc146454d10a72d429c5f0a74fc3449b19268c5c85b0a326cc792927e3f87b1121151fc531225e96f0862465644788b0988fe1e87520a1842798e14ea78ac90518c54cc995614e2ad3313345c22e4d8bfa2a8183f84aa464748b96f14e13ccb8a6a9e67cbb4dc15a345371922aa948a712620c908255311464844dd6b2aea7898a7e0c94c5430d1474b31692e25448284182f8870ce2dcbb4fcab97514f20a478478f617648c5b8fe09b1ec54447a0a55cba83d9460f6aca6e15a2ea9b89ba9a53c91ada0ac8ad14a9f95712e53d431061fcba91b29c2ec29cc12862dc5c88f0c25444fd3118d4854514f1331fd6510517653d1513b17628aa782f88f0ba20c4b9752a256451a861fc17cbaa6e6486488720a29d5b0bb26e31a3054313c1455e4b59592a218244a7e63c20d5f15126c1fd7f12d5a45d4a88ee28c9da3a8c84e8908c107531c5a95d0458ea24cad23c5fc339460ea29e2b45489d324b70c72244cc989431121923a9b61a25589892d24450c55abe0b753c3ba8e28e2b431d1528a464c6921246554949851fd13))
(br 141
(k 9 31 0x13b4f42ba5f93d14a9e94514a4144894d59cb789710e2dc2784da3a0c6c6a860bf4f44c97f5544589f8e62869189311d2d62dc9195314357c4b98f28c48cb8a920ad13228cd297e294c08d111e4849d89db4615299864a461cc56d151675bc4989720c20cab2ee03fa6224c4795514a5689f9334744b8991225388e93355c48cb297114603a992ae93f28aa194d12115ac68184bf1525c89096e17e28c4aab617e558a1aae15a53a321824cc6d8c719224c29d3145c48c4cd6f14623a554a08ae8a92de4cd6b2b64ecbf15d2aa2f8a0afe57c116304a295d14eb38ab4fc59c631231cc2e2ae8b8a8a534aaa862aa504205492ba3465187541417e9995d0e60e6b3a7a0c71ad174dc1fc316998a4a4614c9d96528261caa95f1335bcae97e5fc26c326a495159d4312620c6d860a4254c9f89bab625d4713b0a093f191514709291a24f459d3b2fd8336614c5a8c70a8aaa2ca6498d2e22a2519bf0c74fc4a56f50c294a712e2e25586492164c29c51a8e2524c4930ab1cd1f)
(br 161
(k 9 26 0x53c27d2d0bd4fc53d7131a13e6c894a6e27e9185c89f51c1762e454a624143f947112b784f97e0db2942ed051055c43a89928a2cd1909528a5948992d18e4fc4855d12d242aa86393f4cc555290952264c99217629c598b70bb2fc9695710627c4c54f15344cb28b512151c1cd1f0c95549184f498aea244c48bb090a82b494b1324ecab85f9574b44b53715b5545a9652461414851f2e42f4a789f0bb5c4484c917e9494614b2a251ca31b655c2fd3f0814f44fd4512e26eb78a2a4240c4a49f0baa6e3289e9370fe6395f4741768c859a82246a68a0864a32b88b52aa18e25a5d4bf47cc88509232a2a58708a0a3e9e82fd1928252c52d3127a5b8a78b8a3ea38a0a66091166308599b227aba89f13a2e4548b8a8a3243a8b512e52c998639a2266aaa260bf4f49b8c91b214a5e83292e17eba91f13f52c4f4d1070a7a8184693e28d1d11d11d5145e95528e54c89a0a5682ba4aaca29c2a9ad0d96546888908ca5a3a86494f51c1d55d1462a44e87f17e4fca294b3245ca7a17619c5994513d3244f97a17628a4f4c928eac84ca8225a2baa38bd0e12ec19d3d119514650a99764852904f96f47c9e93728a2ec5e92924628e28ebaa26a68a492114e51c514db0b927c4793f13b5fc2e4752064a48317f17251c5393725a1b6448c724612a5f8d12442fc464464bf2eca78912ae51c3a89ea5227e9b89891e28a3385fa2682891870a8a534638709925043247516b52cad0a4a9640cb51231452b446875145654a092d18e12a15a3aaea2062548912d2d44b56520a165225290db14717c47890a764dca493f2ce2d48197e2264a4d15c431c9f8398b3ade2a53720a18e9e8b38b752c31cdb13f142948a5a422522048308d2524f903474c1)
(k 9 27 0x1412665142b444cc993e4dc9fa5a282a792314109f4b46893b27e2d4a48a75c4b28c6a0a16a949470a713e8e8226cf95d25a5c5132b2c7ace266bc96f2a229e9193b14e1929b864a7e66c8293d16726e26e8c97d20a544b793f5fc4dc9ea5215315a59b1a17527e9b8a320a4f4a88d913eaa82cd3f13729d1d06393e6d9472dc36c2b46891322e5248f57c13d5ec8f98e28c244b315227447cd913718e5d8254d953c2651905597a6885988f9767089e8d12d41fcb39511b253ca597513a28d230d12262a49189f09f2d49313f2ba28c998b925a364a99212621372f54f11e16a94831d374646d85695d28e2fe1525e93e4cca7a265b82524f9572764b57f26648c9f84f2922524fc9189528a8f8518689566145a86b5c4255190969312ca4a48c9492464f98e2269b93d0a92b4242898564ab5c54b08f1b681831c5e93f28e4f93727a5b863a3a27e0ea2d44993e4749494511320ac293d26e46423a3a8710d6568475193642ea6d89907524c568a90ad27436c950d9564a284ec9f15a5c46b17520c3913127a5b966106414a294f26e5d982a68bf))))))
(br 99
(br 143
(br 106
(k 8 20 0x50cbb29a1371dd472224844fc6525e4c4262cba4628a6159b18517f1dc9d9572b6df8aa83baba4889899208765c50d5514e4bc90a4a10ea28812543c9b535a1929298929a2944bda12461228898105d4848995a15d62c89943091976484c095a12a4bc90a0615a224731471952d1591974dc9d975167554af859a5a2ce568470a64a46da3a2ce5344b4bb1495d4a193b2362ae4754514d4bd1908f0fe57cb38618e616c29993096186438af8f60ea4ec9302992a474a709b91ea186195b60c4dcb30b315640cc195f19266ca187f1264652f01195d2862ad5925e14cb795748c2ec4992344cd1)
(br 96
(k 8 22 0x5ea4ab89564445393d2820752ac4393225451cb89b6112948b893d2f42ad85166ae8b49c22ae8e85e95a909412224744a853aca23a448991132f427d29056a22255850e33848c88893f3429e85c9b62222ac2388926e5ac6d8ca3984b44753d1cc888ab03e2e4d29472362869f96a15f26e48d5d04f2fc5e89295617a5691923a6481fc9f0e62cc4a4c911d4f44748b16a51c09e2f46daba3393f1792b44e8b951449464864a4636c32519131504494bd13d2ac50c918e307a4942c89503e0d49e8ca2525c9521b647451cab31429c25e2d8e127cb884695a0db1351d24623a6885397a2fc2ccc91472ad03)
(br 86
(k 8 22 0x4c89289d324494afa225d4444a5111554494889551c60c489a7a1a68d82ed4125a5548192324a2e83089ea223985d96a2228e82e8bd12e2d4819490e6a182d43a9562e4548792d612c4c89d0ab48caaa9a111324258a71c634c3994d23a2345291317a6849f12522259c57cbf167474ba94d242bc89291b2865ac3d91913a5e4ae93d2aa2845298111d17f23a5289d2aa2d5412241fc2f53d13a0d6818d11762a45989913e5547190e3255525e45c5597529a1cc918870ca192224811032540f52516a25e534bd12f16a2543a8892645345355f0d11745e9250f23244c94a1925046054d46c17ca084114a29cbb0b3a462d45d89eaaa888aa9752ae2943090328a22492943474c3)
(k 9 26 0x1410baa29925ac5a8c514a5d44dc9eafe5249f892aae2e243955141119324928711125245c4c527e55411236d255645098126412f36c9927e4f4689212821ec75061a5e192b893b2aa5fc5997624655caa892a9257c51c9907308f4bd2d1456248c8a29552929e92127e708494bb2aa5149d892aae25e4c8a2a421766893f4a42842e29297e5e85d8ab965384a282ece12764dd251655041aca525224a9e89baaa25a4dce317a0e3495475342fc978bfab2324948384479492fcab9290b522438cc329a192564d15c4a08aea321124645d8d1294464aaa420bf494bd0e317e5550312f4f427c91b0a4fd4315f07712129c4399129aae9371c25c42646997a2d45c47089b9921265e8a72a42863d8a39b62745a8a711614e5e97e167324298931861924782947b4f43252109966c30c7107b5549707519259a360bd21c324bf474264649252b26142fd970c94a4a68910ba2544bd032924fc8e8d110e4849e8bb2ac1b6aa8e112e66c52871871a4a1d4990ca13e688ab859a8664850d550b938c730aa992a08718d112234d7f16f3165d8aaa7a0c95743989329a3449eabe12e2e2af8c90532fc329830ee17e918ab0a534c324e31ec1ac5e8528ab2261ac9889d254508c316a2ae5c8a70d334448cbb51c2549285d12313e6486d2aa27a6d8b90622cc1acb50b50ab2ec7313d2baba8b392e09d3447193d1b65d4c31c45045949947511))))
(br 139
(k 8 33 0x46c7f29c3189325e0932ac304568fe598498af9862cc8f1af07f5fd8708f40c23c818b623a2d6354285332de14297a9215d17697a5a25e5b8a48c330427a978e61053555312d16c4f4c09a611d305590284b523c8285b0be34c59a9a2e25ec999532b6504aa82948f2b6a69770d551c609590ab3245dcb314e8199323cb316e584325b32f668c4b8892062ad2f149534244d50ca3142ccbb2aa1ec278a723617ca991d28e34d3b12929a1368d8d525e5ea6e0b320611e5085fd0357c5bd3b1035643589d96e16c3052d17a9b823d372f65954d13716e2f4558bb1264f4a393f1b646d3165c1423044fd494dc46d8712640cab93b11e11e4b8bf9a651ce30c114e08e5b93e15a12f2acc114a1ac6d8b709f2f455cc915764c55ca912f13c13eabade17aa384d99d1fc4b49896117c5bc8f04ba5eb2856aaa25e5d8ab8d317a27cc7b0208b18a4d89b91e5946994735513)
(br 151
(br 184
(k 9 35 0x9d8325192cc4c4ac93327e51cbf033514246b394328a3554915d55c3048d97a22a8885f93b0669684f8c91526bc5d9490bf4442fc514c940cab8d504797e4b85f84fad25e8b492d66c464c31332ac27cd309d99250ca68bd222234ad05fa928282994330ea38a394525a91a4a10315a12e23d3b292599332be34c9485b2461664984ba223145d88928e36c4f8bd5f4166649472764fcab9a915a27c3f84954323c498772dc2ae504a698615a5986aab241455cb7a924a411e6193216c5bd231492f40c6488b315a4d830c4695a6989197e0c12cc968bb28634cab9230b61825e9c2161674a69450d34b446d4951c5245f8d125226cab13b28e63c618a1a5a2a4698b318255c9496e2ae0d6344c30fe2ec4e9432464a4454bd32424a4eda108f454e18d11760a2a394340d372b4a38b32f250c9f94512a09997a8ab1e19c3887518a17a4c96929a4149495913a3841d4968559226a851ca697add82dcbb122b28969151221844e9250e2354c90b736c50d190990ab1365ac4b8532dc598472d22cab786b24c354b29a21292f4689693045bc2ccab1b62f4448a90d62744dcb703b85e5685998aab8b484991a4f85d93706b5742d89f1c22466d84701f34c4b91e15749496a2212d49464cbd2fd13)
(br 163
(k 8 31 0x2de44cb29795acc798b28a64c708c12365a4ddace2ca9f8c495a12e998d115d55c4951111526e5a45594d0a69892d18614526d0318b5ec21c9b8932364b4688c32065ec6b2420a246cb096b2de4b4358c35245749b8c34f41ac624c39793165fc3f8d127a0469296529235e889331b64d827a064854305693630459cd51924c44b84c56744426cd111363cab89ba920c550c7b0a1b265fc8899b2d68185fc9eaba524ab0ad1ac5fcb39b646c46ca4b164cc48c931112ca4c4ab86b4fc9087e1434c4b598b12e4f8b3835892a264f48d8c1126ae921292ad84dca12ce4ccd3070870a464fcc497a48498892a222229e84caca4cc4948893d1569689b8e2192384c11233163b86292544cbf)
(k 9 27 0x5051327eb393d2ee5acaf9332762cebd8ab9932ceab9651c24a49291925a63cad8ab27a89889a4634444c5da7e2ce57cae95727acd892a221769d8aca666481dcc940c90824a59c6b11e504349191a93845d87f126126558aea62336688a2a7e48424ab3a06648ab84744c0e1324819212b24c497444699660bb40cb2919262444969331a625a89859a76166ad97e11e192cd823cbb2fc8193e2462469ba9250c2ec0bb4449f1525f8a108893ecd850c9f2f416c688ea2ba9b93b0635243544784357c4dc1ad130bb23c730a491127ea188991927a64d6731e4dc9684b06660c9d8c38c61cc911a11dc2be5da662665348d8472b264c6889f936484a497b2ee57c9d9560b62fc559052fa524af86aa6e8184096b56c16e14ca19766188996f2f64fcb694d27a4845088994d2da5e4c19214b42f4d5342282a48ba8a52f646d5f11b306be8baab62ac4550526629a8183d9332fc61c4f5132765ec998c3206484a4a22568be98f099294548bb0c340c4dc4b0475ac2b4a12523842ad490e15642acbf16e444b309e96623c4d95b0b32ac2d9650bf50c595130bf36c59ccc97b57c495211432ba30d191414dc44c5f9292ca4dc9f95b31e2acbd9610ee4ec9097a28250d3309da4a819922922ba4445e93d2922ce294bf1525689ba76166688db0a917e908c534d7f)))
(br 155
(br 95
(k 7 27 0x1151412445686b286a493f2624f4438d31c28d9132525e85fd492ac384648ab1662b53b05e952294718ad2b24a4aa93b15618c890891c44544f4bd2d42d846c918d2324c12f614a478a1a5a2ec0e15741924c99510e9d8ee2e2264bd26217ac08710b62ec3243595a28648d1d25227668846d3b2ce828c1156928598bd95a23c5a95f10e30503)
(k 9 26 0xb89552aa474439ab2c25b94d2863846a92925ac088997a15a9e828982302142828d517a4b4c90ad155575490a11122444c8d513a314949231c629ca90a291b554a996b2fe4c42b5191491cc948618a157c49559034abe2cc9491324a2dcbb0a6a26176ac9554b4354968c3156a381b5132ba25c3d89918246c929153249d84b5130c93048d91524a4eca3a7a2f859c8288eafe9f93b28eb78548ad12d2dc608aa9c257c398970e12849d87b22a2beb792a0d52b4558c140c15a6a8c109646c1a53b5d4414438c914240c2593d13c0538a6bf8538d253463cde8e126cb78b5ab68285e5051321f4989291e4698619c61aa5985e8d622a5b85e88d8e1414a10d5252454a295544c292604872525dc5249892929a46d7f2be324aaa860772b41dcd53562dca69190b744c950bf9aa818af94923a1ac89929142ac82dc891360ba7199f16656ca98732f615a8c9c72061c48995f2529e8a98b3995252384a113d2f4414d51812fe43a4a13d2f4898a91922dcc11fc1051dd252be6144482a4d517118a29ce10408ee5a86a8b88f2818b90c3284354a5244236aa92a112414b712d3040ee4b4528673525bcb0aaa3051315509909198650891182204a993f4145392d123354bd88a8b721c464969232de4fd130b3af25285b85b9aa4e8618d52d444c892b42fe40d571414ec6896b2be284a48c125a29a46c692b24a470a7a11529a4a448d053545093d24a17f284b894127e63cb708727a2b44aa5a04b63ce112d44cbb05b8468a515a1d47355c4153b08d3044ed7b1152540e6ab85d2de2ed1307514a2548297b1a425a899aa2f6af9430a146c2646091b3843022eca2895285233248f))
(br 159
(k 9 28 0x153555232dc56a225bcbf9652b2534a2a2656c2fd3119246c244b29312ac82870a7a29a4c4b8a320875fc628c32ae324b591b166cd891a92132948b8abe4ec08e55d130470bea184c8fe29c9d896966242889291220be15a3f8c92ac1922ac4c95514344d8735212c538c16bc264969c60feaf83391e15b4c44c933292554af8e32264f80ce648458e327c1c89115a225132324a4628179aa29ca484b48c246b7891aba29c558c526657c9d96b2ae4a4a491966c7304f89b0a14f5431aa57ccd91116629c55a3a24661c5f8ab2be5b4d396b37665cbf8a72b652496a8e0a3a82c093117a4ec538bf1132aa36c5f8e11121564c94d574828aba8a20aa48514ad20a8c82aa4eb025e4c925215a4cc5751128e23cafa7a02f96e314bf98b27646d5726250c30d4938c0ad61c718b322236c6a99b604918a1a328e8c20d50ab46cb89671325548e957292ad91903f2cc2f88f0664cc46c9997e53459d4306497e7187196e2ce38d230b714259423d5744ca905ba7a28626618a6a96f05e4c4ab15a15cd78870b748c24cdb44c26c9f096a46478355312525949e8b50664cc489412aa36c47923444a484c49b57c25a63cb28bd2fa444529aa5389ead64ec5989d8ad2fcbb)
(k 9 30 0x12e4f4ac86b10e36cab93b1123854320612c618ab13246c0ce4444b92344ca29412921aa494568bf8d640d432be1362b53d13169c57c7b11124a2ac5fcd323a48ca70a72b65fc24d133041a69ea363f8b283597a444b71c62b20e309e2a5431bf44c59d051672f444cbb32e226c784da2a40d232920b65259b03189938c9987b31e4b8c38ab9c616f25ca195530e4549689b26630c4496e07cc78d612ead83d892a465389692129259c4593b18613253afe14e222a1abe22617cab02f11529cd327c2f4ce93b1765bc9995516a21c919492e20ad16a9897b1a25751111534c2f490a36276594e318216a70860a0a2ac2f4989b623a4c8b7ade554d79711c28a91b376286cb8968b61acc79872d64849e99b28a4ec4b53312d1822f4b7afe0a63b97b0a5242554e31560ad1dcc3993136304bd95d27a2f50505b1c65c4bd94532646c828ab56c2f43145326248c4f8e323a17a5687098269a4a2222b45155d44cbf))))))
(br 139
(br 83
(k 9 25 0x13f5fc52d5f2b655c1669b87b2ec1fd190ab2b24789b932484384e323e4a42aea5a3a609551052ae4844188d1c22ec3c8a51b64548f93d2525554f09b8a7a0a1761f87f2be3482ed052f4166a78ee2c28a8bfa3a2ea2be8ca4215a474a38b717a57d4b2522924ec8703391e51c5ba5a12a51d1f16113153c8c9b619347d5712116156c5253726660c6d91f4fcd52ce3f94f2b664cc18c0aee302a99ab2e238c4fc829aa2a6a282ac9eafe9988eaca182948355554c40c15c54928e4f4948be27a9d8a3aae0a112e8292923c23ca391d24c2669b8db57d1b0b0a0a1dc5095529224c5c88d14a474998d12be2f49494b23e38c6993e29e51c51d1b22a57c225932b21ec5b95715f4cc34c08c9f8a5244398488d62b259957059a9e9d8a387f40c4c55b17abf83f9062664dc558b916e24c6a93123c56d2115b126294a78b516e4844f5552ba27a709151490fe6995a1315c4909372762ae9ea322e21862e54747c2f4558b91a647c9f13d1371529f89f23225c49861a3e18a69915474e9)
(br 91
(k 9 29 0x15626cc18a581e44a9570ce1dc25d3d116a783c91e6489e9d25fc254179561aac882acc94fc69817aa79923a48c8fe13b4c4909291d24cc9687f2966bcc793f2aeaa9662eca391d0409d246c3ba9a304a09312ce454649191a3584a594729e10ea984b9160fe698748b3574d90da2a44a823c2852f10e2a46088b1d23648e9669d89fa5a0b34b49b07308ea9a2b4b091b326354770d91a65985d88e324474c10d368c1794725e5ea6e0e916613c585330be64c968d34dca98aa83b97b1fc8c83f0be5954d1611b24785999226e4d84b89da6e2ce6993d306594a988f46c4f55728e24c6b09896630c2ccc90c352c5d94723a166aa8a7afe22453c9b0b64f89d8948a7b029e830d475344dd8f13b5c4324d514d2ca354a294131e51c9da3a26220a8e9b22c2475190811662549e8a123a1fcad0d54b453c55864a52ab89889927e4a4648952aa4f9c626e34c50856a5e694534568ea64c5a95709b28e4b94b12d5c44b469aaa25a4e8979262ae4bcd904b8ea6289992d25e4649882b0e638c9b93d0fe364c10bf93f09e2d46a8ab2524f4a597a5484bcaba8a2969684bd574f413cbd28e5fc52c9693e5549f8ab9752525489eb0213a1dcd53244dc6487f1260cc218471823546c94f3862a617847b366bcc38c507e36c4b89f2ed13)
(k 9 28 0x3b841a262cc2f85ead62748d8e31422247088f2b44d8b51b63143145a98609627a618a7aae57c8c91309e47c0c52cd2f20a4545285d105464c284795a38c9904c89514a4848d9314bcc086308e1b218c8f1c6558559361326d9921864ec498e10f655c6988d93244cc791f5541a6a79132ae47c61a8e0c95bc8fa3a0708db23cb31262f4618832ec22a464bb2aa324a4a6e4eca59552b62b4c187b2a6a289da4251c2cd1b10338c4185c4c90c95545c9474c41dd1d08f08f4dcafa664a438c599a613620c3c9291a60fe5997a1764bca394b1a64cc9493b17a2956513355c296b589114a204a385b1a61ec4ec830b32ec4bcc314b55d1f12936cd50628162e4314498ab1aa5988f9061ac365130ad1a65285988f36c2946d93620a19c6197a0bd2cc61a3a7488f88a9411c256a8a274465052522e4ac98623e5e8a50b309d304c9094a3e8e8b38c915b46452ac22e2296648b92a620d4f13126c2343b88b142594548b52a62e4a6a262e209d305312ae25a2f446a261dc5c86891329a2244784dafa568b8a9220a32444a321193051d2ac197316409673222852f182414b0855a9e20a898324b33845e8979a64c8559131a6a384c57114747c8c9670ee4741745e8810d6568e1126294258f61a230ce311f5545548983044ea2655c8f8e61564d8618732261866091e11f2ac44cd3464584978d30558ea8989e09b11e5585e8b513c5c84b14a3847b04b11f30c575471a62b45c8d917a3249930225e53c8289b2aa294ad8be966818224ab1922944c95215a8a8e35fc2cc55cb512e3446494729e226a29652aa2e48a931152166324bd0b353434ca51c61ec2ead612a0ee618ac9662b25a8a507f34c30c931052b44c5470a548430c892aa23e8e86093a454e908c860a265ac4d93b186479550671c28f87b0a691e238b30ee166c38972ec9f)))
(br 143
(br 95
(k 9 32 0x978c22a4a594322615a4b93720620c5393f0db50545252244b58ae8c93142ac6492913e10e609850a28db4bce10c55acbb12f11a518a287095aba85152f106156ba8ad1721469497a28a5041c2a291324650ca88a32ec4c8831225d4b595d19428c548d12624844bcc1091a5ec58b90c538c9fa8e1322b4549031a24fc608a32d418d6746299266c5d9850ad384505750ae9432b634496a5e4ed471435ac71864a524fca506d96f1762e49692910e2ac9d8a912e978a2a0629c4bca31435242e4479a24fccdaca182176a48712ea5ac458d1068a6e518a2a4238c325290bb2ca8193f4f440c30ca288f2ee29cca9592529093f1b6aa89f85e9211653244793f166ae84cae2344345551551740c95744910e2a41a8911a24fcd8a7a132388184b8aba2a44784f14e6d89b8ab3045c4aa96f0bd25cad0a4a8a604515471225bce108324294a3614a2824c42545291b21c9d8675545bc52941594558b91654f425d29048aaa53813aaaa963445e8bb2d45bd990b919457490a8e176324cd9473525bcb3b161920aaaa9c68882a53f2a24ec888e30815245197520659c558889a28e851c8d90650c2cea3aba4fc514a195a10264c24a061c2458818db244888568a1aba5c4bd0d912e3146d90316a244b7986292574b88a297623c514ab2062069f8528bb16a48d6f27c27ea297112e59c2a537474e909095a59c4888118a574554c90c95a45a85991128e4c8a70ba5948e89d94a19438c9d2460ca5e8908bd07b44c4783b94619c5395628e514ad9772ca264b3a5a2422865ea361525c9291291029b8558c923629c2aca32922f4b28489724a4888b88c928e4f8c1176474d10c319269c5d8ad0b89222ed2f13e286718a710e15a5e891a3a5ac5c96540c5c45d85d9c2324514438bb132554479521c25396b2ca4448e83a5450ca2ec539652224e88e9434a450d1b36d25)
(br 79
(k 9 29 0xccafe2cc648ab877172484a116a55cac8c914a2245c85a8ee27e91ace13c10e55d4b232574689660d11dc470c11922ae97847aba4c4db08d2a56f0771925184456f25c8e84b503152a3854868aae304345130a311c2e52113f40c55cb312532440c8f0c325cab05c96f27e5588912659c35899081a8e618498e64744397a08f40c898ce13f11e494e90b94c49684b9412325749699b2f648d2f2d60b951d11276172a18c116721c338b32ec1569f92d0acb16928672ae2cc5554327653836c8f27625ca392d25e698338b928e21cc288912e2b43b8449561566c8950b32f45285c96a1b62f4d30bd2064646dad21b62cc648bd1132ac5a8b94942745a8b929c61c5386daaea188c92322650cbb0cb93224c4587f13a61c329432322b4538c917617223cc115b316a384c8ae0f24b98617a12e3b94f23223c4e8a90a098640c3988f14757c919132ec484a097217155c4b95b28e44cab11d186568618bd1825a85a9a674a8a0652626d88f29a50c55d2f08f14355c9788723a6886da7e1252ba21ca1aae2ec55cd106daae9f8b2a9a1125386894d23a5a820c5197121c558bd19253c498d330644d8530429c4bca5484242a792e94843830d252ac324b30ab55c30d4909715a55cb2972186b38648d138455c59ade07130c568e61565489194a15a5a8514c326414750cc925a818339a64fce3)
(k 9 35 0x6a95d12e2a4628369a2224698b90c22543e8691c21cc908a48db0e64942692d2423a89716a2a4c29aa4f5551251aa52836cb526e4ec670e10563d8ac8e1122204990db3a436c48a22172818929821aa558bd0d52ba31452c2249726e2e4458339565e8a9074a7a6985e8d529448c7b0619aa518990c318f34d111230ce2f43d8ab53c36c53cd550c5150351c22c2acc12222646a85597255428e688689c22aa88993171574448a524626428cbd20657cc31031aa21cb515256853c5754b1726d8c34a413d564889572363445c929099172344bb8a936c48892986aa8ab17a3048c9660810bd495a911a28c948afa220e920d230774ec4453f15f252a186d9aa21cb38af841a4613d30e6d95950c50cc115617a28e55a061025c857d434a43d0514e13a49292d2aa5744a93b17230c94861aca4446a94a2463a4a293725a59cbf9031b6c78a18d51c2304bd9665d8c58a39492d22944c9234dc52ca30f6296d388b18b25c549990d550ca28a197625a94830c5ea864f4a28671c2264c79471262ac355814fc0ab90e9f9aa888514bd1565648c8a528622c699d212325a244dd945354628bb0ee2863a5190554f48886aa526d850cad40d1d)))
(br 95
(br 155
(k 9 30 0x1051924f4bf91325230429e16f50459931454628a0a0a1b24154527a18f48ca8969262364c08ad2fe928488ad2245c459d470ca6988d8d615a7497a24a948c12b2ae8a293d2b22546091b4745a8488c923a968205712c24a4ca9a731a18a649512824c53b0568245a91ac3e87b0a3314539433b222451ce90aea82454928e93424ed7f1254a44549182d12228e2b8652765c49692559cbd23a264478c138413b2ccc92d657cc094725a30c9198b26214674aba166698ceace28eca897a822ce2cc5c52520a568338ca2e41669288b4a421d132f4364c15ec46d550b32ec4740872b4a913638c478a30771ec29d3b0ad2242a4992aa5446191925a314e10b32544585b1b21c21122583854712a224548b50f22869f8b329e8d856a624b40faa395d2623145493f1d21d256a4623648cb91230a30ba0ba5689a5749f8568f238496891a3a4897a2fe0b52044793d2a4bb12f2466048a8c509123c18d470a32ec7195623a1c297ab20b5384c15242f4538ab186324ac8712522744ccbb0a39252f45749195914aa18479120fe9795513a4a42944e9922765483b9765185b0ba97a2448e8ab3649f8c13441252f41165e95ab88488bd0e213c24a2f52f454969190bd48c3484953b2641085e97118cc08b09a22a2ca9924fc28a6492d17a1ad5f0489925281666495f10e524b693d25a6349156431a8aa8231a0ae648a516aa18338b8849468ae2338b517297864b2a125414bd06f4c929692ab224a4589b17129d7f1251594148c94927a4b4a18ad14e1a4439760aca0a34525098848ae2454a1a4a5b4c917221caf94155415530c584a348c5d9430914948a9d225e25e489592aa15c968aca4a6ac1f96111a50c5d91e2860c6929822462ec8c868992176b08acafe4b422c59a4a0bd454bf9752324b4075051234944593b09e1224c8598bb2b41453f18b3057114e21c11e4893f26c22aa09232e4454e32ad03)
(br 159
(k 9 23 0x46d191b6ae8a1a8a594b713216e5149495b4b42dc2dc9f38c07f4c4b715c50ca9056a328185a94552411959cad24248c4189f11653c718ae96e3b82dd1b067252bf8c14f45c49893d12327c8194e10609f464909772de2e49488d304558bf8ee5d8829232de2dc908d92762fe9696528a4a487099071a42a1aaa0e34642ed3d2de2649d8772522ac54a3a0b3a3252d2f098a0a4b4b71763042b8831670b6439651314a4918364c913e5dc3296d106244a49c60a1a32979411825944653b2aa4f4918e32523390323c3054712d15d51c2dd4329628e4585cb0238c54a261614c496852d31242aa84a92125e9e93312d2ba23c9d8b32ee5d84790214a5c84bd3110e818b0a861b2c285c8b7594262aeade16e4f4b512d48c2aa4f5312ca6051b13d4a48ea220ab484555312ba41436481a325145246c90317a66cd48ab2329189197f2765245b90e2aa5155b145474276ae86d8a52a46ca361494cc9e92351c444a38549b614a909a313e20aa1846d492868e84f51d2ec2c28295548c4ec8ea322fe4650359ce9)
(k 9 25 0x445114b4b72746889290e364828889c22d28c8b391e2f430c9285b877292b78d31462926c98b17a40d7f0db0d628c8198b11232843a5216e5c8ab08c9b604b91eb8a9229428c448c13441ac518ca1b64e84ba062ac5c92227652430458427cdb2748d8b504d2f44c4d109f23d7114a2ac5fcb70d14a46716111e46c7f0b3a4a5248c8aeadebb8ad85ba9662c8d96f09295d5c45ba4610eaf83b93b16e4ccb798b2da46ca2915414a08908318772f4818ab4c44848294918d494970e12424148a8d914925d192b4156af91911b50440d0516e9e825cad2f63451312117721c519651492a49683856736c3146d92e2ce4e8cd94a14552491a0a20a5c890a52316559132ec2a2b384849757c9d88f16b41419d231564a465cb38b7ab6664a18a903923c6d95905eae25654515d242a58ab15b4a419d234942ca3393b34428a33a5a28236c598d12d24b45d9151524145593b4f44953d29e5c4cd95925a5149d8cd92e2ac5495f30e50d612b6222344b097262c9496f5dc2de584771b619cb293d1322ac96a3209992e5e95928224a88890a764b44b51914b3044e826952454b2894a7a5b9133240a3454248b72da52cae97a29634c618aea46262689434944c4495211722649d10562c5753d0b914a61ca58e116e2ec648d11232aca91950912f4524e136c53c9ea8a27a2d2b3a360bd344c58b918a36d131874b547)))
(br 113
(k 4 10 0x53c3b8a123a5bc9689f9751322547f3360bca393b)
(br 155
(k 9 27 0xe908b077604c92364a48a8a31a625c5144790522a3a4438a310234c5c89d14a6c855d3f24a1b2988ab8d31d228c8d8872522546122a25d550474742e44c88d182254648a312e2f821d5335625ccd8fe356b7813cd922a2542755713f0fc4b850d531fca125e44c77364188953564f444c98aba0ee5088e8d92cc1dc5115d29c608898b371c46d9d1fc2b453c7719c9695711b05ab026949ea3a2e4288a126244c60a7e25c1d25688ea7e55d6f0829132cc9289515d0d61eca3a9664c9992328618a0fe92aa627ab38a7a2a27eb784a88e1665685992e0bc4741e5251dcc912916b1fc1454712e224a19230b35bc2ccd318297813425e2888b51d5d15d34a52c358894fc3256f04f2d44fc75167454364ad0b925c9b2f415a0ad6055314648c4151311351c54d4f1920ee978512de5e8409725542f88f16617a0c916a9985ea862cc91864a260d6aa8998be9f8b92deab84bcbd3042f4d32a415a478772aa61c4a99b05e19c8e846d5d1a650caa97f0ce2d4b388913cb78a918629ca3a7608283ba9a9f8a31a32869189f88e5acb48a6a3a4549284a4a70eeae83f8514f431e8993d26c1a348c775bc3147496b2865bcb391d0bc2464da5e27e96897a765e9550be23cbb)
(k 8 28 0x14f29692a42276a189d14163428c47090a96bf8a51213a45585e9a61d24796625229e9094125a5943b89924627823cc925411e1dc12a5e8791211cca092d2ae599922d43384f1d24088912924a1252cc4e83e9361a626cb595a2946192948426c890a316a23c4e8ee55c9f0c509b16750c9697f0ee2ad212ec12a9d84a90253426c9f0c94b434ca531e11e5da3213b13b484bf894921674a08909d21aac7890a5a14a559573265bcb311248c5daf609d2cca90a188e1322d874a462ecd49333361dc55a7e2864b58b14f0c91822a4a196634d3d08f0972ec5fcb30d61dcab8bd36c4c48a9252baa385e8c9051ca79671dcbd2ec2a4ad15d27c5c92911e1ac2382ec4789b48c4f9b61565985e84f966364339a62ce36c598c925d13)))))))))),
(br 133
(br 106
(br 149
(br 135
(k 9 32 0x9d858cada5e322a194f2aa1a6a88b08c5a863aaba1d24fd891616ac4eccf2660da918ae99d27e5bc28d9b32e6bc9b96724636cc398b0b76452915d634286979615fc29e65ad60a932c5849daba36cbf8b9182c286d9655b44ecaaab20cb5ac9fb1e276ab89b97a19d4ed892e21a43e97d2ce35c645312aaae8caa5e0c42689d8ea276628a197a62cd08db24632ab58b095353c9489dab26acc793f48425c18f58cae92e29c91943356594bd13a30424c951712626985e98e20c4bc5acbd1dc50c97a76276575610cf196ab832c9316a31c2b4bd1212e424cfb19e0933ecb70b892a4182dca78bd24c8709717235c649292b263c3b89d18e4589d94354c32d5703b97a91ade16a2f45c95736c24c5b8a71a62cad08ce906276b085298a18e2f4cb1b65da8a29e50c318bf31e33c32d451434bc638bb0cb4dc6988711616e1120cab292f50c515330636acc78a2afa1029b83a5713122e8a29b65e8a1a46928b289faaa4dc56c9faba6ccb38aeb3e5b498869ade5ac48d4513134220cbb1535fc5552516d13b5bc4c5652e248cb396b13b32c21cb6b66a19330bf0eec589d85ba8656c6586598e286cb9672fe18e998b08b0aca98865a8a1262f864d3b1dc2b52518b5ac730871432d64995519e5dcc78db2464c4ad8a72ae1269993735d2d)
(br 103
(k 9 26 0xbf92f15631c5f82b07e2924b86710e18a5196510627e8185eace0ce40d9b18f4ec19ca516313621cbf93329eab8408ae92e21c899962dc1849d95905a5d4ca8acada08ea98b0aca5fc59d9931224644d3f172206688688b948448cd726626ea4a5a0bd26ca999b35634c519570d725c529650ce40c418b762c1614b5592b65d4ab9532da62c9492f2a25aca487d07d51448cd729e25d911612a64cca894f1d24bca4a620c2524b28b3a9e4fca98a7891aba989510b5916a2857531484574b29452f42ec4b8831a22945b8a362c4ec65a3a04d93a2f4d0a4218aa494f2c20c2a896512118a708db945096988549221528e9153a428c5452326654d570830bb59c6284718e2f411cad15218e699230c52ac43a0623a4cca992f2ae16c899231566b855d490e94ec309331ae2769093f2a654425c65a2a5b432c63a3a0fa2769291d1ae21d0318a276988cabe8698ab10610e31d7f17d58c52833a461a69d85f42392e344418ab2465b82f4b71a2978a7aae2ae28a5b92f2524d84b4a94ccfb)
(br 95
(k 9 26 0x45aba628e90c54549f9510e11f44a8c91752b28e92910314ea2881a6644c44cd70a49262261846b8e12ba234489312ca51d7118a08140c4193132a51c348a7144568b90d7324528659334a4a391d2a25ed6126256cc38b531a564c78d125223a9299304b314749491515d46fcc74ed5503b8ce18e5e93128e20c4545250328c5754314317ab7831976918a394923a63c8a99130e4cc495032425149483e9965945e93112635cab0cb0a32ba3453b24e2ac8a8bd2dc08e554a315562c9993f28a0a72464fca293359c28ca517626c458ce15528c8305f27e4ec9312528a18ccb1452aa4546453b0c9aceb7aea08e4ecb70e15242aa5953b4c451c99afe116558338a704a9325184e9562b2bf949089124988b72666285c86735c22a5c4529654ecb68499ae2ded09231715ac09924c5f62c584b388b2ea514b79492e2595770a32f49f85197126c2e4488d7136384528ae9322f4448aaa92ca83854715d5aca4afe0a351cb884dafe244c59492aa4fc624b882b0c2bb84f12c2e4b750d2d)
(br 151
(k 8 30 0xa4a4619cbb12655c9d92914a5587d08e15d4c46b9450931f4c71231ae6cc5494f15c31c4b1232c631829c9321c2ae919b6126cd85d8be1455b4b095b29e5249712327653c2ecab0ab262c59460be9566385592325266cd717d17da30ab14f2ed370c517d4c4b713b22a514b697f0c556ca789da6e6985395950c2f4524a28ad28e4c5232524544555126e2e45b86297617c2f45b8b92622464989916c11c5e9492e25fc5ba4a25c2426293128c29ca4a864d86fcbb16e294c793b069aa263c3a93b35a5ecbe97a09e5a9930c914a518a2ab20db5152914317612eb78a19ae2c29b8b72b24ecbda4a3445ec1dca32a40eea2a7e29235d573ec3143a49294918e514ac92135e62c1997618a2589307729e18a2798b33e2b4ab0c50fc21c530e925c2ac4728634d030b8a06131544ce88910e2f49287d18a5646b84b8bd156a795715d4fcb688aa6e6ac5754914f262a28b88c540c3a48a9315fd7d25250ccb)
(k 9 25 0x28ccb28cc696e2d53b2864846d9ab31e4749994515514650c939631b657499aca1315c5490772fe5589d96b18a63c55862a92708658ab28e54c7088b2d628c1462f8cb2ed370cb35c17caa96f55c0a33a44395516a24cbb0b892ea191d28a5acab828c8732c32cab05db0e62ca493328a22c698ad2ae59c608ab18a4dc3f1ae8181064cc988b91365b85b9162eca28a305f36cb5aaa35c55a5218d2dc2d49d8a931e49c4f2f64cc4896314636c6b870aae266a497f3ec5e864cbb0bd0fc5b9211f64cc918be9672ba514278c50fa16e3361f8418c532c70aaa14e9b9291633ec29d235842b2b18fb2466d88a945304514b50a919609e5b85f4b73044e94f22a40d5711523a514d2891aaa52458c2f25a2468999b0b614cbf8cb2664dcc716505baca1f82ec3f3ec5e8e118e28a9483989b48d4309d04397636cab8c120c458514bb1822dc9091525c6385c8a197651c999f648c4ccaba522529b82593315a24c7d9c233a40c9994329e4dc708ad2ae12c4684a96e48ce917c48c9992926e12e3b8db5ad3f016cc713a9f85f15a14e658919c23045c86392324a4a43e89d2acc3863a6e5445a8a31a635c27e9b96b25c99)))))
(br 137
(br 144
(k 8 26 0x7f13124a9daf21564e93f29a1fd5f0b618ec392918a0c557cbd12913315d57d3b18a3a8ae94f286c8823c9d6742b5750a195a53d450b0a762f4ba9452fc2fc659ae0d757c4794f55c4c4c908714f2eca38b918a1d46b8c711e2dc698bf116aa8ca957312614bc97d2b6564a68cf31e324b192727e55498a4615f19e4fd3b1a62dc5f94f0fe276ce96319235c2dd552464186494f0b913a4a4bf17a5145a96f15232c494ab19e73850c6295267c534cf16e5acc797f0b21d4ad835c708be1526795a15a5c87097e29a6882f8bf3243246889b18a56ca98bf5643245f9613065645b98f1a659d550bf4cc2de26c8f55c27440a8a0ad2e22acd788f17e5849d2ae176bc8c54fd2d)
(k 9 29 0x15c2ed2d16e1222b4cf0b751c33c5d957454ae8aa8fe03995358419eb08cb4fc2c9b50ea6345c8c508f35d2d08f28655d2516d5144fd9d09109148d910d7125454c10bb09f976969361ae94816a9f97651c928ad1a61fc73997384bd098a764b45f16126e58c8a8cf2764fca28710bb27e609591295c4419331925558514507716e1fcbc8bcb124c44b55513a3853f2542b4514aa92520423d311ae27eb389f99214d6ec9108a95a48cb599e26e708a69bb4cc60af62dcc99832fa2b4ad95d1655346b9632d648caa9a113f246a18a1aea2ca455471474941b42eab88bb4b4aa8b28a32653b14d28a0e696a66b0822c5594716e48d3f19e39c15a969312c6264a3126a989d93314348c9f8cda2ac285686b88f2aab089b2622ec608c94a42ca25a5da7e4ecb189b93f4c40fd3313b4945152912d246ab84999213c6bb2e638ae89b93f286286a38b2a624cc9498e2dcbf14d24a286314751764fca28832b2324aa93312aa786583b94624c2797b17230453cbb09118c4589daa615a4c413ccf2dc0be3ba8e09494739c498fe638928658bb4c4bf16313b2eca38935644c4c909d95f2fe98a7e09d564548b51722b432c932d648c4a4a515705917cc913f2dc4c4bf0931466345ba8610e17c6798f03d106bd85daba52ca186309e25428c5a96e3259b4b4d1))
(br 125
(br 74
(k 7 18 0x60cd148c9b923344af92f2762bacb897a7e2ad3113b304a784b4db1a656c9b93b2ce4fd2730a4747086daa223a4dcbd081126474a994730a36ca78ad1361fc2fae228655c34447a9a4bc1464d93b12e2ac438d351c1f8d71a1322a78629c25c48e8688fe24d49)
(br 104
(k 8 24 0xcb4ccbf8bb2b6574575272ce51c2ed371292e2a186d9274fc32d8f1294bc574770b52f4c0823d2305d9025b5611c24c4a185da5e5c5490771ce67811e6393f19e194c38b917a2d46092f4a53b06da92ba83daae252196419472b659c9f9632a65b4269812862f4aba1e17a2dcbf8ad1232ec2ec6d85d8a92dd0f12932c2dc948be61c2dc87a5e26621e63a6e33c43c67a6219621e63ab625e93a5a2be2e29696533654452d2924e27eb18b1a46292c6896951262a389194955c51ca995b6242e43999211e10e3f85ba5a48c6393b50d15)
(br 109
(k 8 22 0x534878b8aaa2f4408912ea1dc2f52324e04f2f51d12f55c24d150991720bd43c8949429a4c54f2ea2869792514f49ccb11524e67c9295d0ca16a6b9472a647487a5a07517a20c53c919225c4628a398224e4fca59435fc4993647449d631aea48544a5a4a26653cb696f53455d552ea5742f46052950ca48a9a2a4fc35d27073aa2918af8eec285489687f16726c474a71325c8609ae5744e88798a9294525a43c8e83f052554c493110234c448d21221311a48e95243cc708ea5a5284992e27e252a195130653c2994d126658ab91d09743cb70a784132cc90a71dc5fc48c4ba5e246a1869a4e53c31d291294744b53f2f561)
(k 9 26 0x93961524ab9750bb4b424ea495f2fa24c5299655450d2909e25287887a5e12d43cbe8632ea53c4d8a34cc5245255f11e9185d8b09229285d85da5a458948632662929199e16a3046298534c5842ed2d15a2527385da9e34d5313725a2ec67a3a2c211e608e11021e4584bb16a6b8b7087a5a514af94f1821829489492624423d1523a2fa9989291d4dc21eae8b72fe57ca196729e5b48ea8e1a617651a4e06d57467a4612648cbe9474fc2ec698b72664a44994f12250d2f0d317611e2452713335ca989306511a264498ab1122445c95d28e91828a5da464cc204a90aa2d44cc9712651c518ab1ce286b793617652c4b95331e4eca3ac610251c22ca32a624d4f073a9e32cc98a32ae49496923475492f45c42761525c55d2aa56891b2e5ec1b48f0be92896a7e54c322928aca86878d6959246c289b84db02454b792332233cc493b28e8e89192523a455a12522a626caa97b1964fc9494d24a9882b4e723a648a392323a43c7387f2ca24a329313042623052305f4946b835d852e2e68cb25a2466793b12330a5bc6995327635c772b20fe8ea9225a548bb30e50ca68772ea2f4919472c655c55d9354c4b49ba2a2ca454611962864dc2ed2d4a4928a98afa6648ca189fa7651c33cbd1a62dc51ace22a12296a6212d2244b52328e4a4988e6a7625a628ce97a1963faba2766485e8d71921fc8e9820ab48c2a533191266b199f1335fc48d3707f47549584c7))))
(br 116
(k 9 31 0x5948e93b1312c220421c244bb1962e428c814540ee9898a1764e87389a24e1dce152448c93097926495431312dc0c24ec978931362b4d89332c26349f8391235148e902104c88c50a18c2a88b50a4a3aa98535492a29386b86ba8a2928e90f12623aa985da4e176474a31252922ac4992327e5f8a296a7097a143040a86a693a5e429ca913f5c4534afa762fe39aa3afa17ead807a1c4ad92726628c528b515643d4d28a4e9961ce55c65b1209b0ee6545593a2dc9517913a12aa48cb312128658c4af2ba843d890835346103b8ad2e2286b0a76ae84fc9192715a40a3a286628314a6a925e854d4324e5149f9332aa4754f0aea922f649d4d68420c738a2a4657caa97d0ee2e4d0aa22b46789521e28c3f88f049976c792328e234528be94e102c49810bb36a548ab32a2fa9d88b14928a5f84596e4e8b517239ca88c54c432c59d4331e35c50d4910f1025e850d0f22cab97d24e34c57d3309b4bc33c5f8b916a314a78bd1169da4a9082ec90a9251c2469bb462fc99891a8a2464d89ba7e27e6589088713b53c49a5e20cb28978d72fe53cac8831968a86b93f56c0be5d8cb2fe55cb388b2a228c3f9332aa2fc4895927e52c9ba86196294338a32a2184628555712fcd098109139c5c48114f2e4c28bea422f423c26d5f1065ac3b97f13b2fc32d2f24e196be8b8a6e48cbb1a12d60ba5a8bd172544d70a505fa7650c93890a5e23cbb12726c2047b0bb5444c8d30a52ac468b898a2f55d49503)
(br 146
(br 129
(k 9 34 0xa35f4bc95917b2b24ed27246594999772966dcb59571654bc1644784f0d34bcbb9332ae5ad7109d976136af8a50d314a5744c8c1172c69332465dcb59572961199b12f58c23c2955f50c2f58f025e479832eca19572be63c1fa6ebf8bf8a32ee63c1f963286b385d88f2b4286144c5857312594bb85b17c9d85d89b4bc50d872c62beaa97d2d611ec79231a66389184d8672ec608a312e738584b895914a3445485f2a249d3717228ca78fe2e258c5d8ac8a508c639232ac68cc59331122645c8c52c667848cbb36c05c8db53c738be2d4cf95115a23d432fe1fcab94b19e296be8a595619e9992d1a648c8317f47423c4cca18c72b46984795611e4d80e8ce1dc1442ca6e11e63c9b8ea15a9387d18a34e4b423d8b08f5f46896726e5d847851a86418be94547425c2f95715212e3f8ad14631c4388f25a5dca48bb8a2abea1aaa6589394518e1a653c6592723c23ce710629e678a1afe1368eab61325c4244bb123172568b896a10632c918d21324d8a18972f45443397b0c61fcae87d12e52c12c9d906474a28a89762d6b184899618e2f8ac8d23424d89da4e19626c8e8aa9062b45ca6613359d23048ab29b92120407e408ad0e21dc3f8d319e1443e8971360892b4bd18a18c5a8ba1a26445d88f1af1a6a891d1223149094a15a242ae9232acbf15f2e2644c396118a2ec2f9552fa1455f53715f4b44dc65b1e07e23d2309e1765f8969912d42d4549720b92ed5109b48420c6d982099514cf14d2929383f88f18e154b592317233c5f8ad4ccd7)
(br 109
(k 7 20 0x20cbb29c4e89939c3f9632c21466882e4539ce4d8a38b61765e85c94763c33852d3343c26c1d4a72ae3b85d83b8bb53d2f097a86968a8818d0f10f28c3b94553c969492864bc9399616118252c5f5491ce55d4f47429c2d45848a97a43ca913a1826285497617c2f47d0e220c53cb08c732c1e45388b10e1d44087d16a53441871262264650b616a3b891a5a2e4d7)
(br 144
(k 8 28 0x5ba1e3145e8a198e51c5582f4a914f32cb39760e66083b84799621e2ac9d17a348418fa25a4c4938832ae33c5fcbe9472aa23c3f8ab19ea48cb1ce4d85a85498e3044d8ab28ead85184090658caa8c525a26c3b85d9161a47505b9529981357913a1026583b8d20d2b58a50272dc458ab0ea2f4a89a12b443c5683e9065f8a38c129e2fc628ad0e66cca198914963c638bd25a684d706914a1b4a388d15a22c3e8710ea2fc5e95134cad15256ca78a731e4ecab8d31ce33c528391562fc5a8bd2ba5c4765592a214ac89a10bd1163084d98e27626c4bc770bb14a7395721e15a1dcd75e45249d87d314e10e72a22a4459952ae4ec544bd25a314b9)
(br 104
(k 8 26 0x6399620c2ed7f14f1dc554a1a6e16131d5b0a328e18e5696310633c32cbb62c2be20ca52fc4ecc10a308b50cbd05f91e2ec2f87f14e2866582fa7633cbe865a5e2ca988a3898afaa7a9215a32d3302b45db022a45555d2fa55cc194621eb185189b4c44ec7316304f15220d4717aa18a18e72a24545e95729e10e4597b0a364cc18735ac2a48a96321e55439b1e0c227639a6618250c32cc72dd710a594e51ce714e52c9486327643cbf11a0c2568244a32f429d8b24e2462b4cf0bf2462f84889b58c2f53307714e4184189397e2b4a505398e4ec7311510649c2783d0e6234318cf2e418e5196e14a19e3b9522766085f85b9472c61e81e8ee4dc0f55f31621ea782445b1060884e8bd0cf26c4d12359443cc12ec5743983f8c72a42046395a0e65e8949332fc28cbb0a92dc4cd3713707f28c4796f2b633c3b93626618d2732d67)
(k 9 29 0x12229c4789188f25e3b9761065193304cabe658a392e52c2ec5f4cb2ac53c564cb34c52c8b05d89e4486593a0a2244c50812e41fc6998213632d430810a32ec4d0138b38ee918138918ee34c5fa8e0ee2084cd4725c2fc488ba1a62c63b8969166449183617248c53cdda8e1a8a188ea46a88918a592e514678a723a1cc48cd3176278a398205d25c631471521524489b8a32ec1dc4495a26428c548a229c4dccb0b3ad655d430a389e608c48ab14e264659571161ccb79aeae8b38751822a45a8a494e2ec2923b91e0b223c4c99e11e174d70cb1762a48905aa9235c0f4bb13c2fcb91431ae23a919164097a2ce1126995724628c628791825b8a512309b50c2ec2f4612fc2f4a715f17eca825a5a246678a185752d2ec38873b224bc9888b2c2bf852426d232f4b19ae9198b19e1eccb98510e29cd785330e39c878bf26e5fc9d84d9163b829233c9b09b1ccb7897ac61aec2a465fc9db1e09b2ec549592762d44e89911e29c3187304e93658c4592d204258b75c417691af628e2baad93725a39c9d95627650ccb0bf0449c255c5e8a910f56c62d6108132c2fc995745c48785fb0eaf8aea6225a488a48cb2ae2b69dac60bb574cf15b2ac18ab09434bca31314cc17a9b93b0b0a6e6593334c2fc488a90e650c4d8d732e6148e8d321e6082449b1522ec2f8abae22ba60826d235bcc385eabe51450d0f1435dc23c7305f1225c48e8afa1e64ca70bb35c51c5f96f2ae4dca28ee286b184898728a6dcbd96f2aa474ab8772fa63c555634ec32a918fe15b2ba5196332c23c43d3728e6982be91936514a49af2762347390f1462fc308d34cc26c4dc34c8f2a45285b14329c1f9572761a650ccb1ce2785192333c48cb759cc7)))))
(br 152
(br 104
(k 8 25 0x2bea69872ba20ca593f2a60db555610cb4bcbe9372b61ce67497a4617636d471894844a4c49232fa654979922be29eaa92324c59c9194b292484bf3021922aa948bea9a9d894989246a18a793b31e4bca5856aa218eae8afa7e196b095316552515097853a764dd1504892f454cb0e628ebf894ac254c9994329a0eaaaae22aa4bc9d9433025b4c49712662e44892343c19436c67c9b8ad17e454c91ec67851ca59492aa54c4d8cf2442456112a4cc43c7314a2e450d231752b493824a9a2d4810738f61463b88b176184268cf29aca85348112a2d41cca52dc2445948114d18c4ed7124d2d)
(k 9 35 0x4ec32cceae225e4e9521d4628cf32a9085c59f1024a8a79ae29ed0937296286a9854a4e454919295745c9511222c2b2890aaa5b457d4513b21e51443c908c1a7648c4855324e2e42e4a3584558b8ab634c9b8a19ae1ae678b29220a727e28c558cf2a49b8b51945c575171684caa5a19619e4e87f12e2d45185495609e5b8d312a35ca8a9a09f95235c55a5a242204bc96522a544cb0ea4a45b93614329a548b512215d53cc915a7386489d196624bf0ad8bf1365152130453429a5d9652965bc5752f065a9a5752715d5d45757915f2de5d45a8ab19e96890a9e2ea8a971175314a909b09b51c498cb2e22049517e4fd491232ca62424d3f16311e126488bf50c5b88a8bf2c24fd4711554c2a4678ab2b45d4b0847926c089190f2ea908ba9552e22b48792139c43c4b55f0614843f8ab26e242678b753459c2455b0a712254c45a862dd3b1612764848aa5e2e235c24ca295d5847398212612c5b8a515a39d290b29230a94856128e58c29cd726e17e738af95a2ac266b0a762862ed151554a44dd2f32418f1434bd0f1564a443cb7584484ad0ad4545f996638122a19550751526b936286538c91434fc878a689997d2ca34d5f2a624c479711713029494329643d4f0bb0d724215f29c24cd731ca91361765287707b3144547512d2e415265992286ca8a1b060c732c5d9434a411e6596e0a660835c43cc928a244a694332d4f584db))
(k 9 25 0x51c9f8a4a9a27e8e82d5493844553b0b548c32d2908f13650ce70a6a921a68e9231dc43ca491d5542ec9491d1ae34c51b0207728c6587f57439c6b8bb30448c4092d14625a22aae93f13f4a49dac2246204558b2252534b911512d54c911233044fcb68ba1b748cb894d54454d7d0aeaa2a38b8a8a30221c2888e89126c6093b29e0bb23c3e8c149c2eca78bf15632c2ecc135c48c5fa8634251c939c209151cc515d28a2ec48d612ae5fcb8aa224e9986ba5ea497a30a19e22aada7664c9487f11625a554ab93b17c4a45653b50c18c8a85da3a22c7711d1752b61844a8a50f64788b21c28cab029976192949452ae6b86b88123a65894894a86524a284f12a4749b10f30447428eae9c223cac8cf2ae66c5f45da8a4a426d4d0e717c2ec4596114635d550e730233d6f04d8bb384c0947156324770a330523065a1e4a4c99831496ed2f0c589b2522aca94cc25e5ac9484b5748a98b2924cc12d231822de4885fa3a6998e12f2525d9550c748c9394f0fe12326ce70c917a5f85d99e09b5c43e94f2a2554529591921762f52912955c4a54d1a34bc39d4314951c32aaa98d252919462aa4b4a492729a5f44544332c1460a65d8cf1964ed2d30a5445bd6143c5542a4c0a5a999a2a797f1615745352317e294648c7196161524d730e604cd9472f2544a589fa8a14d49c2f98f0812fd7515117e8a82cae222a2a25d8cb25a9785c5151aeab84bd4750c57c9694f4cd03)))))))
(br 116
(br 112
(br 115
(k 8 26 0x176484369662fc9089091a24c2e85995a29c3e84f96a15a8196530427ca50932644dca49522842fc5599a2422a48a9251322845695514a2d48186125c1b4598b528c2a44fd15166514aa90f132284528e624611ea288a93e614368772aa594529271524e854854966458484518994642993d15a5d43588311e26ea98a92fe122484bf1213ec2955b15344c4854913f5949289719a6785184891d2cc5a8a524e48c950672ca22c5f89514627c528a91372d45f4495372de514a993f20623c5689751c28a908b524a5948e92314626cbb0a524a14e398a30ae4ccb786543cbd)
(br 107
(k 7 23 0xb32e24084093a48c1b45699e1f4be9471992a5492ea0fab29150ca28e2ecb511555c594930d316a4f8b292a1262cc2556526e114328b513e494c10931762d8568b52fc958ca154a19a127a524ba89e88d0fa6098109355c5f89294123c1a855aca12e3f85dac20bb495370ab28e24c950c10f222887890a4a5484848f29248c23d371565a97a2a627a9393728a16a8c8b309d5ac304932ca29e9985549f4ac5151513748d03)
(k 9 31 0x4f8a493611c448a990f1461469b82b94a2564995f12b26c4dd8312f11e6852312125e24c9392e28aa197a1362f89092311e4dc939550be1dca491540c05214cc10f22a4514491421045183c96a454aa82b94a17a8e96630226e5bd251262748e8c68c151428c6113d2564bc4eaca11e4dc979271161cc224a50f22445589d2b22049f05588f2f432b1e554fb09297a63cc69511262843089d2da5944895522a8983e90315241827c7d2ca15ca4943089274518590ab22c44c7b2b217411e5e93620c1f4a512e0e66084b89d1463c84f8a511620c5190e13a598599032d411ea38970aa48c438731164898a28a50cb091524e4944793729660c99824c5a92b12ea287d11a31412e598ee4cc1952711e32a908629562569d8a909913d3052552422c55451a422642e9832662945b0a28ca2324092511eb28514999555245256316b48cb29892862953f0b526e16a598a515a2425492b093a4a2d4b291924226e95946136146b29452acbd2fc1dc878a90da4cc4b8870fe25e8193f334ab8408ce244548a50ca23c3998d04095d2cc9f95f0b64cd7f0f619a558ab9161529091d18924223c918731548796317644c77087976b286b0bb2924849984794a9d8970bb28c5bc3589f08128a5d8599252948e8a28ba23ca116516128cbf1571764ec5191d12e334ba8a92b4cf09f0c140c314b30bf2a4ab8a10aea4a48c2a8b52f4274cd090976314aa9650fe25c4c89f13a244668a120655c4794a24ca712a25e53c4f44f453cab4ec4ec5497f2822553728a166b589da5e9585aca119e5145156554c5949d8b514e2fc5592628a242a991e23a574aa84985d93311eb29252b64bc228c12a426456a8a1542d45492a284246a28a2ad6614ba8a909f2d49281cab225430966a48bf92f14f51c9e96729629623cbf94d0fa2a4ba9554dc418a727616a9389793748c20c5988f4842fe4f89ba9ea995f40cd3)))
(br 94
(br 142
(k 8 25 0xbb0950ca2fc3f89594aa084b9f6176b28aba7e2ea5496d04baa63654d0b292e2c25d99321e55c6ca92077364c9844ac226e288bb34259454ae22822aea298a14a154ba8611a5534369467daea9b98536254c3c94b0aa624af8bb29e43c8c9992926943693f28a9e82555327e114a48ab06a4f46c9822e2928ba9411f6464228b2a4a104b896d29236a628deac2c08598a4a7a27a5296f3421f44685d9120925585d8c21124a84ab2a1121ccc514713d294a90a928a5c8c68a50c5584cc86511a1b43089528c31a4f43f961292a28bb32a49c549822de35ca49b29085949e93f2924cca998517224c29eb0902a2925095684448991462a4a1)
(br 166
(k 8 26 0x14a48c2ec811965d42089196a33c4fd6529e0cf16e56d2309f54d451722b6b1823281a6e6b89f95d4bc2ec6104ba8a56891a6626e48d0f2762329e8a089192aa482cc6b8bb2baa08a538213e2085d9022e4a38ad0415452709196ac08a28ab3024f49986ca6e5245c8b54942ac998b33825145b90f27e4f4919611a10ab57d1912311927d410892a6495133122a64dc44a4e6088c85a8950f21f4505450e65d8af90228c5287da5e1fc878134bb27a5843f89f1122b85997214f27ad08bb2c22aca296e1726354918b1022dc398573425249e8ab32c514ad26616e32c9eaea1672da53ca4ade094d289d8bb4942a8ad2665d4cf0d928a28a8c840a4a16a9e8a935d21)
(br 178
(k 8 24 0xb90bdabaa08d92666245d56117e0f4574fb21e2844a8b54acb892312b46448c558a55842fd6f16a1ae4f9873129588c98254cae891ae22465d8918c12da53c7da5e116a493d0a512ad88408328735c50f0ab0c22e4a388114a4f4b0942141184c551413228848d451cc4bc8f145464b08a09724cc364970c211a284ab146a88a888128257c4794b2864fc9993b1462a5130918b655c5193316f2a26c8ae8a15f4285993626442acc103495628ca8ae2172ea85596a43d25)
(k 9 34 0x4845a9335449288d035d212d45d85a90e0da6285d8824486b8b228a4c86294616e548da9820c536aa293330a465610495452246908f6845141e4a88a90ae90b1a0fb5143155d2a255840d454dc1942ac891462a41a90228635cad92b26e102998a2a5e464514c10732dc27cc509343cd912f0d948ca8a920fe132518529b22343686903fa5639855056c8f1561fc46aba9084f92e156112629761124a82acb5a5649c610b728e54c28cbb0ba208c112f24e5a85593d2426b819d3d1b24085595326653c5a88f15f44cdb99b31a2ba6b97161491848cbb0208ab0613643492e294224bb12f4ec1a50308917e2945a8d907f11c8b4ac1166c8891768c8b385a91235cad8610892ed210a50b71166c895895184af86ca8e2be5d86d20425c448cb2762a6b795d17657cc15154114325e282484fb12344c282a2a6e2269992706ca826545a92f4642353d5b44ac628a294a5b4364d724e234548a32e45083c88915259c34828b425bca594f33244c4bd911452044acc130257c2a45d99b2d4a2a7a24cb3843cb5604cc8d48a94fc2ecbfa82126a887d15b644898adade4bd2113d2a29b9711b22569188992b1b7514af92f29eae8242af951514a086d2e2685191c9059544408c104b40ca5b3a102574d09cd2e2224c595f1b2c2824248d8d1ae11495a8a2849e98106a544a09a15241729e951242674d49492a6938c093d256224d889f3125bc5c8410a2644a28ad856cd9514bf93d1522e5211452ba5086c95f082144368b9312644a28b208b57439ae221e4f54949416e9593715a33c5d9a527e57ca88d917527a9092330a46561057490b424f4549890a21b4c8945494ca86930a5443654108a2b45096118443c484448d904aa28b924eb6812e44a8229491919036a8254869119364879253157d))))
(br 115
(k 8 28 0x13356cad1942a85d0d229ca38b719a3045da465749e90f1524c4205131032d49d92714324e44d5511a4542cc19a62d590b921ea49321745b95528e2ed250cf1561f42e8a72a632c305451162ec508a916a2fd2109d11226c508a90d22ac5685d1323645a8a716e28a6592a1312cc32c19e409762cc538b51163644f8aa97e282a3a422642be9fa6e1669985fa062322ec38945142555590678cd4fc908bf0ad26523059a9a4ec6795310262c4c93343c4846ca2619a2aa5f8cb19e9289192519a32c87913594a50c11b233c5695b26e2344c86086795a598b597e27627e33c65a6e8a85baaa22a22a9b95226e66975149594304195212e40aa908bf146224b395b1423346c8912de4642cd372ca5285c5454951d)
(br 103
(k 9 28 0x4e8ab2a24c422cd91763345c8ad11a0519a648c8b0c61dc3893312252840a3214aab820c2ed232a644c9f15a2dd3f1652ae9e81b2a6ade35c5687f1a64f4518510773144b8a097628a5f8a2ae25252109f0c52949094926223c5c8bb49422c928b92425085056f32c2946c991282585594ac2296d29a181504518d721e52c9393327ac28a0b2a21e49c998bb27aa98a692217f262ae94d24aba86d2e227e3645acaca5614a5d86d1a6a28529721b2568aba4213a46892890a9aa4852895a82628a289927a2eca12cc2fc274b314232d150c524a2446b8b9176166a685f9411764c448d6529a528558671f653c9b9490fa4ec9987322649c4ad1926214a48898a4a5c4604b2a9a14a5d8d732c0fe2dc4799654cb88a30da234a48ac98a1744d08794132d210388ee8a8a115a5483588b0ab1dc4f8a10da12e9b85d8a15246252317f15456852a421525c8558732dc27cd912b16e2e49f845aae32d450d90aa14a288ad0f2184b08529221b44686c8d2152509210732dc364b906b15a365492cd1d)
(br 85
(k 9 28 0x48c32c5c8a298233454818c81254898b70ba35c9ea8208d1ae4a97d25e6544893d2b25989e98a2d42dd2522a09528a958d340c3387f0bf28c628970bf2a4165510bf24427c6c91e0c66985144b9965a895a8e28419a2e916ac8205592cc2a4478b919a575130a8a4a2068ca9a2c622a95a4613e2fe95aa6226568a08a6a926b85f8670fa3344d94d106244568459ae3ec899262264544b8cd0421cc5c87d13632c20cb310258c4794d15a2c219ca91425b932060a8a5d45c96d17e6545493d16a3154148416c6c8b916a28c998a124634c5397d1225645f84b93f1a621ca788f4f49287f29a1765f4978c517225eaf93329614232d37246196698a7a82176a687f11e176a3a0612e2a4b712b54c4ac8b08317629c5f89daba4f49288f142908ad02ca5625e278911064849f8a72a62fc4794d2cca512513317e9594b0aa13ea29570c54841429e8892be2e44acd31761526295329428aa487f2768a8a485da5618c6692a0fe196a794b24654cb78d70a52fcb3171054996305570cb504508ac9b22549d94909551432d151375344f8bb4fd1d)
(k 8 24 0x11d3044585185f24229428a4545da564f92f14f43c484978e62564bcab95557444c41a9a2822ec8f0a55653b0cd2cc274294953065c43f8cd1661b4478c516a564cb09094a2348a8b910e474a9059926152658950b92fc4f88f29a4c8a92564ec8a9962564c95128a26c988a0a4227c4589d97e13e628274cb5c4468c12a64745ca7e2660a5484a794715a43d3b09394a5982054d2aa9f8409450fc4fc870873141135054511e4c8555411025157109f0a50e2554408c111a9590f11e535590458992fe684c08c13329592110e8e84c96a2b22e48ea4a6c828a90a7669c5a8a93064fc4ec909960e66088f13a254a114513d09f1721a4a294a4cd3b3325c41729f945095a76584979231524fa82091ac29595923249465a3a1262a4870a089d23a9598b32a2a4950bf93e13e528a71522e55314123c27d8311353565))))))
(br 146
(br 112
(br 71
(br 104
(k 7 23 0x5c53b1664f44488d13d295370e658c5c5610574570d658ca786d2f41f97134c4dc1ecd32b414a5f8b629c28c39cb333c57473a5214e2ccc710619e29c5e94204b31c528cf16620ca904d97a09628e2b963106c59231425d86987398e2fc93844a5a4ec4bd3d29e276bea9214331c97a421434a4db)
(k 9 31 0x51c1585289b13c258611ce28c1aeeaaae5148a8bb06a2ac879453423ec6a4bb10f28c538369025e86286d33a224538ab4b42f4752ae0c21fc3a8a7102314ab9ae0a32ec6b8ab16134cab945286644570d30ae0d32f4ab8fb43ca50a39a626c558c517e2ecc10752b4678698a92ae44c2a8c10d315c369590fb4ec4085e9464f85e83a9022942a8c52841dc5093204f19c8785e93e2b44c85e97e554679ceae82ec638a31a62b454aba15c5a86394a2646791617617615cbe8753025d43f86d31e39cab8a52aa0ea5698d2b22a44caba59813c5e93622a13c6d11628c5d106166177114aa90f2ce6b446a461d42589ea9a1024f96f0b62aa7382b5232ac508a2afa286b293b0bf17434c608bf51c5845996f2fa4ec3b81c9a6286458549322de5a85b0d32844f8c52ae39ca289e0c648c48da113e28658cbf1231cc48c8b14339cbe8a796128c28e2b44f8a395651439116698a69232ccbd09ea8e2aa9190616628467859982314d0ab22b64b4bf848cd74bcb385d8bd50c9e85a9ce24659813cd717658cbf05db42cf93b31d4903b9362a47d8a71ce16a09e4f94a2cc31c7519e0438aea39761a625cd716f1a42ec3095729e22c5984f89e35cab15a14a4182b8d70b32fc638a4ac655c6784f9ce49c9d893afa2fa5582ed3b28e2f4ab8e72aa5446b8bea4e4f463a2606a1065d9464085d91314631c524d70da2aa628a50ea20c1dcad17458c50cbb0ae62c938a932628a3997d0bf28c50c8312d210a917628aa78bda5264c518b314959c2cd3d07d97a2ed471671ae9689494f50c13e6b84bca19ae43caba4628cb38d331cdb))
(br 96
(k 8 22 0xbe9752f408a5e96f17616a1348a9022fc5996331a36c4bd3d524a69151946754751448c2ecbd2ac58436cbd17e50c69aca2ca2acc799d29634c8789f286d6829c979762be5fa760ce2051306ba8a29d57057c9b09b2a421cd315628c13d0f06329cbd17e2ccc7157296ac8102b5b1e1769d9ab0bf65cab9592f29b8a185385493625c469450db2243e853ace5bca197a112cc887a46112ac9794a44f429cbfa4213e6384f1761565e8898a31fc2ac5989920c1592249f15a7d82ccbf18e2f9230a743ce7)
(br 81
(k 9 27 0x1b52cc5689585e9a24bc8e92733a4ecbb11533d611f62442d9630ee51caa89f15a57c878b52761661dc5852f2761f64f97610f4dc6d94e096166678fe4084f98a1f61fcbc8890d6284628832ac23425a11559c418bb4ac9dac24084093e2a23e8d095150cbc8c511624e14f2f5372cc5585e93b6741554ac8124e455650a9524bf02f5712fc538730b333ce199916a1a2be8972922ec8788b39c2f52105096643c6794f0be44c358898fa25c909491122b4418a717e36cd30a913721e26e958afa5e5e87d9b65544bd430ae99e34c2be5e97e22d3b0678fe25c4f93b17e14d330bf1f6559570bb21e73a521375acaf89943c43c54ab609c1851915b1cc9b07e2ac2447399e19e2d84d8bd4ac3764d942256ab89b947256978a192b58c2fd131bb12b2fc5d9474ec2a4468a52322f815d4dc4086a63dd521e59c738b32262fc5755b0ea3b8968992ea4bcab93b0b639c5085f03533c4acdb0ea8a82952b28e29c1dd0f0772fc4682c942226678cc9ce10214233a2a14a2581850f1476a4bd10f0bd4549123ad08aa83b8a72f234c488612c64a42a4bd43c9e96527625a43c5585f14221d2b16126e62cbd92d1669789d99e256ab8b3abe25eba8b39b610e33ce70750bd43c678bf27690b0e0529524b4bf1121d4628bb05b17c4c8449ce4f84acb314a22c468892be1844b4bf0774ec204a70771425d8538b627c2fce7344c7)
(k 9 27 0xb50b512f19e43ca10c263893a9222acf8698d636c2ac31c7731455d710b314a33cab96525a9586b1361d4c6891ac61a66b9420c4878639b620d5d069942538ab8a127c35cbf14d1a6594ab9711a408b25ed1a5627c3486b1f620c31cdb17e34ccd14525c4cc294ab12e0fc3988b36a634409230c755c7d895a6e50c14a3b9232cc0d255cb2a568a8db2a42666393708998e699494ec22618a5285331c5387b0c64cc5f8831a618aa483187e0a713e63a8614e6d8fb0d62444b8b62262fc2ccb51f620c5390f12e7381dc33c7312e4dc44a8a55c4b4cd09f16c5085d09f4a41429b95734413e52a7616a524e705d8ae9ae3986509f4ac26e5d9a25e82f5292f22244a4a125a2d41943dac2548458be97a35cc795716a34d210bb1a6a384f4b31f620ca18a717a26c398549ae4ec3d8af91d2ec176b792d34422c5d81513e2243aa92252738678bd5142fc6b8bd0e655c4f86d0fe115212045245e92f2ae2044b8cd0812ec738bf2acad))))
(br 94
(br 148
(k 8 28 0xa882d4d11761a57134a4eca585f5612be4bca794b55c878689434f450cd716b5143454d10f3061769d8bfac614559d4f10f17b1b4a29661461462cd3762c4dcbf9575ac0bb4ed7d44c58c2cd0f52c3ec2dc9d9424f81b259913204208b09a627c558591426b835d372961aea6a46ae852cb89a2515330338a735c2250f15214627ab18b34bc43cb89a617119c75171176a18a28fa2be55ca59335ec2a4b915d196688998d66d859d4b29e5c4a28b38fa5444f95f2764dcb78bf47463d6322634d451822645c8a326634425d512fe364c0853d714dc544d5ac20974cd65145146294b28a2ace7d897a760b28ce6055d4f44cc9f10f17d21e5c4599652a232ca79464f4a283d26644d5706953353cae93b0d62662ba51a6e3ec8995213d1662e4548d743c9d97e10f0e6998c71762e2519872ba5845147f1824bcab8b092f10e55ca91a26d8b398b21e5852316517e4ccb194550d2b)
(br 142
(k 8 23 0x123514508b09452054b18ea48cb0c743c9d8a318f49c9b933181063b3248d6137a6949b94d063514605752a2a39891372664eca7ae213343ca78a7a8a2e4679b69b8cf13e2fcaf93b296674a795b232244d8869342534a8991156514a514f14e48ca38cb0c73ec9d90f13e2acb78bf2dc18e4f94514933c33d331452ac408205192fc515370a314734d3b1a10971021cc5da32a789b8d32666453d4ad4b2c25c452d6b18e62cca98734248c4697f145246958638bf2b417e529561224f8284a533c1612fd6b16639c3c8a51425c8918b527a664a317515661d270814ec32cdb13d30503)
(br 190
(br 40
(k 8 23 0x2a4d72564545982a4cb14a2d451c9b24423ca70b314926c610b91475844496e03f245910cb302112aea1e25636a3a96f1664f46b895ac29084dcb534443c51c5c96e35c489b209b16e4787714e52c678b320634446468a6e11e8a8c5103594958d70ca1225c8ab27cb29232be4eca3ac22e440d2f11e27c2c863b2230a2a54921e2c2688d089f11e3457113d5345855d24228e6c81f4919472445b90f3025746c991314a3027c95a42184cc8c534a44919312204245712964554509b0b5244598638ab1523ed2b02b952878478b516e1a46d8b359c5845c4a90ea44cd705316a2a45b88d08a4f8469a221e16126c8129cc1)
(br 51
(k 9 25 0x6c83fb421a427a5682e9911ac5c41c95a1281c9b225c1743518a24ea384b96a2c2528b88f6d08478b32462943d92b1a433c2acc707d23ccb2440a4658c716a2a46c8351764ac6d95d3760fc3d90f084174a38479561844f0d92dc365810c495a2dc084c702ea06478348a948c2069ea8a0ba48d4908f28ca117117148c3a89192222a399d10fa1f61f45399908a156a493d1a45c59120619631c8789611e6d86396e042114224baae2a28a49710d425cb5021464c10a395d2921cc6d8a52ca3648f27a6881cc29c4fb42448a315a1043c8a93023442e8a51b2328164488d15d4af895aca26e1588a9651e44acb1971312c58db02b46b1aeb08a71421943e8691b42ec890bf8ea29e16450aca6648c9a54cc2563ed650874545d88924658d47075342054328ad2e23445096f166225490d11a1524b529a312a28b18b31462dcd90518d6684598c111568c2c889266284cc8bd8bb256c088aa7606a0690f0b198e5a85aa9246425e35c6b1124ec508691b458d454f481)
(k 9 25 0x2b5a13125946c94d15b13b4845d5671375ac978958ae51ca78454c11b2294c898529e59cc488d232ae89babe314484d094226e688a7aca52c59c90b0224e2cd495bc2ec6252b0895c56109f1461046c92f21e584312518c214b0a39496845d2ea58d61362146918d0a9a464b38b528a48865b0209784f2960487b624a292113e524a1095b421d46c85921e5b88a9821f613c4ac4499e32cd095f14723c23cb284b9b21b43091535c3126b92b28a4bc8c891164284bb18943c2c29594707533c2584f1422ecc4895a4226e878b296ad690208123cd08b730208f3046792b16e27d610c14dc3044108932c3046d0f226e304a10b7184691f4342508210c15253d0692ea35c32a7a4ec1fd2b08f0945d8ad13e0815d54f13b7456105fd214f4879a5322c482049098e27ca78591225a8568db52c4ad6f0bf8b0aca51d3317643c608ad09128cc19bd0812d44cd233925bd4917f21e53ca599925e51c8ca6e0652d430859122a683490f0c22055d031a7a4cc8905d8ca1cc12ae219625e5583f9462dc3049f11e2ba734a145443c4558916e2b4a494d2e41b4488610f628c8785592e2948c981314a9)))
(br 184
(br 99
(k 8 31 0x51c06a23c52447aea6b4a90391941490219e208b70350c2d08a4ac616e1cc890611642d4bb05aaca1945484b31235cda94543c4f86b9151520e64489f11e50cad0892342d4750fb2861ac0f48aa8e2049993b11e0d46b54d0892dc26d651a152423cdb08f40c23ccb8e71a64dc898a719613eb384b20636c408899ae27891a5608f48c658a716e2ca1a8632be26ea1a5e0ea2a50f3042ca4c8891e41124c98a26e18a5f83519e43ca32f622cb78d320626ecf8ab1f62ec8984d9ae1d4608cb6ec0d54d0fb206da81a9651bb48d2b28a29a102b09cb36a1369594709f5bc20473176164234771032d5a10a3aca25a8ab1225632c9b8a327657ca6903286c38919121991332ce535452ea246269b50944095a19626c5d84d36a3ec22430899196b38751473144f24417609e2045b9522ac538ad0c51d45a91212d21)
(k 9 22 0x1a505da9a969472c61f68a8652ba0d1524cd9872baba9571654ec4cd4f1492cc68479075484e49472ae58d4914736c89899a9e2dc64451aba2baa1891848d435bcd11332de268b08b0abada8a392f2265751502ec814b53b0a68bb21e4482ec89464268d71b69091e12312351d6111a4ec5b98a35e3365aaa222a02a608b71b6624a395d0ae07912269aa225c4086848f2061dcd584d2d42d636c5f8cf224568790b52046509710251c3f8570d22448a89b16e3084b8790d240c5d96111434c6d88916e51cae8bb31416a3044b9b550c51d8b1a61e4d49032ce1041e4732c2184598c51ae90a8a2662ec23d131192fc244cb1a61165b85fa5611e44d2305ba5e598a388115a484d7121314544a293b40cab0659a659c5389b0569a630851d6728c5581dcd315a7d9832861225984d8ad344244344a316655cb3869152264d08c128a4cc8f2060cb4ac2ccbf28643c6b8ad182224a38819761465483a8f22065a823ca1b46144d10d11455756f2041b463ccf96f2aeae85996f2ae2a52b17657c574fb0d150c5445dace1825a93328a2aeb08a88d32ba534a2a069183984b947244ae8ab31537))
(br 178
(k 9 32 0x1a1292608cb22634ca88610f2364628a108f244204bb13eb08478d21465295d1611cc58591048b16284d387b11e304b786c85fabe1769194b2dea48544a5644ab0bd8cb12b4cc4cd7f30644c51cd3584b18a4a1e2c2c89322962f6b085592f545890549561323ed612c6304879430c127cb70a3ac22c28c9433a2284c288cb425ec8798725a66cc4b322de4acbf87db364b4c890f14a625b113d0ab19e27c6ca5650cccb0206b4ac4ccd731249caf8d32961d4508bb25a246bd9b607dafe4549592325a44c4fac2574878b0b22b38558549ae1042c99133a5346092f1763144f9630bfac2316cd96323c9d94340c2fc624b3821d6f2048f1b640cb192b34411e6d851a561464f8d11672fc2fc99149132674629432464882acd9292b78678b725c5449194b25a34412cbf0d166c4acdb34c13e51a0623248cc39892be5bca397b1d131236c5f9032ae369b158c34449d61206cc8918b093209c23c811b66b97225a2862269e8db14721e5083f96328e9582055d256ad850d5d57c5bc2054355c35c43d2b1444b4d3059d432042fd2b1b658d230b936451c5f93d4cc33d3b6042de28e95846aae0eeaf9991434eca10a136c284a30a148c4ed5b1572e42e5a912b36450d91266465a105a8a9205b1050a5655c9105953436cb58af850aded09195245244cda115d74495840b6243cc10af8bf50c9692329a30503048cafb2644ccd9852f69996b2b661c9e8d9030a66c089eaae4b4c48a49575bc2ad3b17640c36d4d584c7)
(k 8 22 0xfaa288d1990d2448992f614518462521584544db05da0636c6bb0a1451030d451b4a2b45d90224254813e129124f44f4d715a054a399d32a1143a9823022d658cb393d2a22a4b7a428788183a88935290890aa2304b518105195f5fcb19272ced2961185464305955240b3a8a81ac251c9d9492865bc5a8ab3622045c99502a5616943d33a29491039b4a2e42056f3441762a4409953325145ca426d46d44ccd91b5244225a11ae2fea4ac236c68a5a05fcd9185610d2684a88b792f2be39c3ecdb06134ca7a8e0c44bc1f4d91e426ea8a1e29e208c4961302908569a21a4b08b31615ac209b316e4dca49233426c8e89a252c23d9913225c9f12109b28ed088b16e25c348ab16627c4784789228cc49761026b8b0949342114c118b2a55d))))))
(br 142
(k 9 26 0xb319e27caa9512d648ca2848c3653328a4ecad99e0fe2ec5995629c6b89d97e32cc71471475bc1b2a39232dc51d5517d4f4a285d8ee5c4a48409491ae5f85956f17616e5f8614eccf8ac8a28fb26e5085da921a69d89493728c52551185364cf0cf137244509512aa65a561560cd55cb78b70cf49c4cd4516128ca88b8aca61caa94928e4ed2b0b916eb39830ab58d4f0cf13e2922e23993b16e3045198e53ce74cc5f9612ae35cb395b2a253426d5f0e6142638638f629e29d3b0bb27ca59550812e4535230812a21e4319bb176555452d624652ca795b2fe2ac544b939c29433252a9e6b4c38a7a7a63cc084d1762fc6396b2aa658558bf305031230c7514a38b743c53459c21ea785aace20c438a72ae4accb1769489e8d731c9392329651c33c87a8a29ea48658c71dc21e9994728a7382ed290bb1cc3299911a314b88891ce38839cb72e4252508b314e1ec288d70ee4f865a0614932c4b887a8a1524f8949425fc204b928e1ce63903304db)
(br 148
(k 9 26 0x5c467a762ae514b29ce2945c8a129a4f4988264b72ae6bc4d91317e4c4a6ac636427d3309d9ce57d550b7156bf891a1e35c4dd2f15726658ccf93d2d635c5297f50c15a5982dd5d364608b50b616e458a71460e6364d317e15a5553b1555c4d29930ad21e4cc43cb734a64ccb27cb788721e544448cf1961425b8a717e2d42ccb92961024d81d49b10e568b88a32660f57b0d9174e713b25e33c9b89f04f8ce5185b9722fca1a2a1022346091318e2fc879332c62cc6985b996668668cb26e20c18e5ba765d9a216e1428788313e53431c451ae22c3188730a14435cab0960e42e8990bb294b89521a43442aaa7996196a18c117e25ec389918e22c2dc9f0c13ec5645bccb4dc0c265a8a16e1a643d6333e2fabf8bf26e9e87d8ae8fb14f55ca128a1f6b18beace2dea184f9321a69b8bf0bf5553b065a8a43c4bd5128622d6b14f1725749d92f0812fcca97f146264609371f616e25cd31ae13b4dcc73640b293eb796e2fc9ba462762ca4ec4f9570b332c458419a2be89d8e228a4c8b19931a65acb797143c1a654a661a232d510813642aeb594f0a1102ac8acb2a5c4be8599964ec31a6e07f59c2ec4b88328455850b165185b865d3755d2333d2b087aae67ccc9a512e23c4f8bb0fa544aa895a9e48cc295f08136e2a4a19a54cc2a53113127aae8999952b2a5852c5f5ec2ba9e94b2622e452d5708353c1f49f0ea3346389e9761326b8a595f13ea1b02296a28be95516329a515ab19e29e41895a7a2ce7d8a7aba5ec58c146a792b4cca69670b3171146a7a625150f32c296a79431674cc53ca2860a86b885d84357450c9917f2867d819aa7a1e4f4cb39cdb)
(br 82
(br 172
(k 9 28 0x4ac2ba1ac2ba959423142d8bf12e4ec6c8a8a0623c9933c9084bc670fe584c70b51ac668970a1314af867a9e2fc1588f2642657b242558938549b640c9f047ac63d8c094319a53c4bd2b2ce544908911932fd4706384ad2d296256ab96625c47932544bd87b30a27c36cd324229c5f94343c2cd5515b17e68863868a9a1fcc195f27651c5586396a2fc6789719a738bb0bf045a7640cbf8731524b46399e2566d8408590ea5d8ab93b0892ec999630ee2fca193e15249d47054a5a87855aa217f33c64d2b2c625c6c8a92ea544bd8772445855506893b16a8188799e2ba484bb13251c938970bb2aca89ce5181a267a1e21c4c89992f1425449394328a6d95f17e3149d86d90f25e50c68ac619e5d89798e19e81859ccf12e4882d48c89133c6888184f2cc28d37152674628a717e50caa87318e95819ea7a563147d897942106af89091e2fc54956658116345611521fc4f94332a1cd2b2ba39c2aca10891132844d8d92464bca68ab9662ba6293328639c6598e21e36427d6723c0d2256658d1204738a10c723cdb03f89596643c4f8db2047399127408a36ca106225c4596f16a164289991b252d451452ce5fca79552c24ccbc86ca4e232629990c718ab78b5044a1e4e8448c52ec364408cf15636c9709d2a52106ca8a36c5f94f2fe5944f9671ce52c478d1544b7)
(k 9 29 0x1a218e5085b8409b6658ca91e1f64384b4812ae19e509832a22fd5d0cf0b73453b0db1dc312344c717e73828e639a24c4a88c536432c31ce72442d430e1fc6c9a2544b714436ca788c9612762d454a8e6144895117e39c990d119e584c392f5bc08f345670c62fc288c2a7633c4c9631525c8c743cca98518a2d45d8cf26652ca798d2765f45f96f0a24c44f8d92fe544488b9684584658d23025584589f1a233c87868ab6326b083fa2648c51d3319d19e6586793b53c53d5512d12d51cdb19d1b628ca7891a5ea18438ab0b750cce8cb18a8c8688c724443c919472862ad514ac4c420c479b629c5f86d99612327652d632ac31465a56302122559321752e55140c364659b72864ec7393103a95d3646b52d1872321fcb515d4dc9e89d19a2fe53c67b0a25a20cad2be688c58b798d2ae274d12be5c8c0b424cc5fc5750f28e39c990d10ee32ca913d2764b4bc8a93025849892f13243caf9335ec53cb395705a996b18a29ce51c39cc707727c39cbb13150cdb0cf1325585a86128e34c3e899a5a1c41066596e196204890c09123649998e1b62dca909f2e455857d5d0d12745c84599e2d4938971a63a86585191239cbb16f1894b4ad06990615ab193317653d3b133276ab8638bb12d33c18ea19470ee56ca7a1e2cc19e4093e1966d86389f39c33c2dce707d55c9d972d0a421b233c268650f62ac3893d15a13e4489d0b72ec738d231251cb19450a21a4698bb15a2649104595a4ec668b52421f426cbb2861444f850cad4cc2455515218e6885d9b60ad5449940d4d))
(br 76
(k 9 32 0x2465098e2ba3643f94f0d223cab07d274574c50c7302538a79665c418e4f99a156418c0a061032ac6c9492d431c3e92216e1664088f28659ca48912fc4f4938fb16e1f6b184b32c584594cb19a2cc5b88a93e29c2dc9d10331c23d37113314469522564b50f013a48a562cc2cc3924607ec4ad62ac166b08ab96b2442d62d4915150316743c206b8b02312638b702111e50827c87981146334a15740ea1954930258c518ab0ba2dc5a9b216f27a5ad2b2963028794f1334dca288f0ba0b723c4eae24089594f15d5151333c3ec2049b96f16e5c581226196a296b0f21b247aa2226072316408d908f2cc5086903934c5751312b2dcab2d643cc109108d0d232c3e8a729e609ad1123345a9950ba28428c4da8e28eb28a390324653cd927a29e19e9ea1e1365b89e9032ca28c6685d28e2dc49cab20ca89ce16a1822c2408ae98e334a112d60c29c9d0775c45141422756133a65c399572ba608711a427d030285614aca299628a09d31c9f39ca89b618e599663886b0fa3344d94f1f622c8999e4ec5188193e18eac8d70622065a8b9196246a4831c4d99e22c2785d0fb3343f89710318e3343f99619433cb50c72e451823ccf2a470d130c61e4810711045c46b8a20fa40c5dc8f08f0695247d8d712e2ac1892cc8f29e818a30b615a6c96310332c8999e11e40d7b0b099e1dc9f0c72e49109f122624a286b12e28cbf8ab0915646c8cb172574e70e72c634c48c3f8a925e639821f62cc898cb07139cb70b91ce2cc6085bc9b99ec08b743c59c2ac54a922dc518831a644ca78639aea389185690239ca18a35442cc55cb918e2dc2dc5b1455442e4e715f1ce2e4c114f25e4b4ab9432a413a1aca894535d0336d4d)
(k 7 21 0x19e128a928a134909432b44f9510b60b66088b0c119e31d030ab206518558a927433cd70a794340c4d8b328a6d821cbb0ad31c2a49f0f250c288c112268833d212dc33c6d85116e5c8304b304f27c3047312e13e5d853c9133c3445109d26c31c790ad22455860a8e174304db09b2dc1d47d0c71763446097212248c259470ba2dc3c88b1a4e707398e40ccd)))))))
(br 151
(br 158
(k 9 32 0x598af9612d62acbe95123263c5ec5698f2d6534bfb2656ca3a7e5d427e59aae1b628665a2a50caf8b34fcdb96b35251c6885b3364a48a94515661cba95731e4dc6b98e19a05e8e61b6ab8d6344988e12f26aca689310f594af9af06b50d3f1722fe6b8c7a9eb187d9462860994fc6792916e3245686694324d631434b44b8b309f9964b4a38be28c7d93729ed18ad8fb16332668c5c9b66ad272762861875945697512e66cc6ac6664196a1b560cb58cab16124c2ea585432f236cbb8ab2f6968b08cb56c5ac94b2e2b69d8d1a9e2765ecfb13b514286b595b14331cb30c71664a45d8cb28a43cd5a6e326584948bc98e51c7daaeae840836cfb2862b45998f28a2f4a88e14fc558879a22fa938b929e55c9da661191ae0bd35ca78a733233c658d116e24cb18db132514aca2a4a55d1752b49993b1292ec4886595b1292f50f34c64c558d32c256449d7d16127ea6893a822c2465a31195945f4b29592d6585330bd15a19ea6a1e21e51ca08fb24c2f54552457456d612d65f45098b356454625571315949f9451411422652918f06598a548ca9426642f4d714159454591165574c5945356152ab85f4c10e22b44c8b54a424c5f55128a1444c95d2cac3ac638418a62d633266c4689890e226559055aae31e9f8992ba34cad9492cc28431c518ee34c5e97d0d71a6574cc8c929256851aea326d58264c54ec284711491874eda305090e2ac949822fe34ccb4dc0cb5646bd652ae5097d1b317a34c649612cc98864aa22ca574d71632543166c56326e55d4515d2c662a1e2c65ac9f95150c34c9f8b32ae4dc34d4715d50cfb4ac11eb18a118a5e4c596b2fe2c65d8144cb2ca22a4785da9e304a485da821a6a38a29574dc4ac6091abe8c49415645d4a0a9a26e5e4629452ca5d45296b2c649ce10c731653c939652d634cb193218ea184dca794322a534672b415a93870976af86591536c31c9b9414b503)
(br 125
(k 9 28 0x1b6266254b797b12716148c750aa2ccaba92224a78dd8db2d4568939a26d44c57514a27e9482f4d917212aca83c96a274688e11022946ad612529084686494a2dc528a315236c6595729251c525235d4b28bb21e14a4e91e098a9a32456999294a49656942dd2b08f2824a82898a56468c2dd6f0d72c2bd93b0a560c48d5b29e246939560bd1755248f2ca2ac9d8a115a708146a4a4633c658569a643d370505315942ad492424086497f1664dc6589bb4a196b08c115a5b52957436417a608cb1b234d6f18753c50d5f12b16eab869869a564fcd189d4ec5bcb30b71662758b07f0f22ba9486160c26cb516f14e2ac4acb70d368cd29b713e32c4acd70cb43c3b86da7e1a6c18b7966306c58aea8e4b8b28499655744ad5715d5245aaf61a9182a494f041684524d318a57ccd89099610e17a4fb061dc48c2b9662b4c59762f6292aea9629299a8a1ae16a5e85a96533c62847a1e28c56cd30cf1b6658585652044848787713662cbc8ab19e52890a8a1ae948b28bd0d1584bb17515b574a292927e5684a8aca925d46b8ab4dc6549d9772dd2d)
(br 140
(k 9 30 0xb794b16650ca49372b66d4ba9511b20a92f4a48a4b2a38521175292ab8a485ea42688d58bb13e264bc8b326e53cb299d2b652816aa19612f2365b532a5253f1825e9890d235cb89510e256ca79312f212aba87934a274ac88908f156182624bd08a344448a90b7274ce9022b4182b78bd19e5645995134a166559320ea525370c915435c5d959156674bc9c21711d4be9792a2b085954309531c5995911263c2cd7533a364be93165450c2dea1aca22436d312f22caaf8478ee2565599716363cad94f04929a584e099511256c5eafa2ca4e93703095a23c6892b3642f4659661594ad5729412b1dcc71ae2ec268791525f4348335415845b85d8ea282648448da2c29890f0a0ac26c8b0a4218e28c9097a304c557416ea693f2da5244c8b2ac206daca5e9755c4144409a22c2538b2852a425c4c9036cc750cbc89f16629c6889d0be2ca484598a7294286519921dc950992c2324d7068a9a295370a52ea3246d8b71264ccb2ab22b635ca193703aab2a49b53421246c8a52ca51cc517518a2de9083150f31c50d6519a143594d10ab2869f8639b670a5a1ae12d50cb294b2ae286a895b2b232d5d31618e688344e119e52c9d15b2ac5c8ad8b32863853f0b953c141574609612fa62c5c97a52c5595f2ea384b68cf15d55c96a6e19e2f4638a896e4dc5942ed6118a4dca30d21435646299618450dab3222ca688c11c25752b0cb1a2196958b913e57cca8cf4c515)
(br 152
(k 8 26 0xa4927034956468c508d5149f89324243c1825594f29295891ac22569d840cab28656c9fa2a08114629291a824accf0c708f534d90a68a69b246895a765845396e2842d495996152b299d5958715ca795662c6d9514ac2e8a71426244894b26e57ca394d09096e9189191e14240d2715d0cb534498b326e8794a14a1035349b26e29c6596d22a4acd107514a2dcad0b70cb2ba63c469ab13e31cbf9412864dca595f07536c6ba2a65411a60a8a15d594a508a9965b44695d33c0baa29b21b2454ad0cb1435954d17929e50cd082b94a9da5228a1dc5c8a7176484568cb29e2ca6d8b098a4ec5186396529409a9589d95129e62451a4252c9baea2ca918a289f9b2598b29520db15aae8ba8aeb3e9594f24e484c492a0930a22a4c3a564849194b26e81832d452ca33caf8a2ae2b684f8659522e44095b12a50c545371ae1965988f18e2065694b2be1666da2a20613728d75344c9)
(br 167
(k 7 30 0x5b833ccb25ce589937a196818659a64dc625a508d1666099b0412b458c818ce2faaea8a25251a56322674629755dcad85e8d734251cb58b34a49d85e9525c4d09030a23852b0b90fe35cb8926234684949326645f5451452ba32c4c9ab2ae60cb1b36316304ba9452bac8826e95965584cf16113762cb288f3443856d12b152648aba828a864945252bc86b8cf52c4acb0ab21455f4d88db152264d09912ca52ca09595244543babe49ca6943)
(br 149
(br 81
(k 7 24 0x28ebe9572465ad512ee58cad9af322484528bea9261c87859a822824e8baa862925041b2a090335651c498bd1965289f04d93b22a5255d50c9490f35e638ce91521e5dcab9872da4a56516a1a615229d2319225cac85095b276684708c92b255d370b09232b655ca3915292ae8532ac56ca4afa26e878a4aca6289b8c92e44dd8b)
(k 9 30 0x32a4ec304a886714a19e5b94305bac25b571276a2860a920bd51452a6e1823885bccb2060be18a50c6799665c584b31915fcad869a6e33a818b08ceae865afa17ab68628ba1666085595d35c2054916aa08a485ba4628a5f4b78d7122a09871715b419ea29922e4688b78cf1a64ec6590358428a584658d32fe5baa2b28514d335a56c33cca9a5161574488b519a2a4609a715d5c43255116f16b574628a51822445a8a92f45956d48c4ecb09432942fe528fa24ca29972da48c6b8b304d94a65c5997a17ab5aba63c0c6b0a06206d785b8a3aba5fd3f189276ad8baa922b650c574a1adeb285b56f2fe56ca196b14aa88b55040c714e35cd289313a2d5452da40d2319a25cc48a916e61c584b29923c93228a3045086094527618e8198a2d4575871455445e8d78d3594515211452ece109d8acb2aa288d0b71666797b2fe56ca48c497a0a9574e108d304176a2829d45584ac8b32fe56cc599d242b88305495f45c868d454dc16ea294914a5f4524cb2b22e470aa21922925e8c128656ca887126e2e45a9952b2b6a1e2865249d90f14226433c634a88d92f49d94909d3844ecd30d9a925d8698cd99e31c658c940c6accaa86a285d96a28a3845e99132a4dcbe94a2a4ad1652da32cce8a29a628a6c8a2ab22c6da8b1b4a33c5059535655cbf9612764dc284ce9912944dd930b92d4a1a522e217c388cb1421232f45a9910e223465899544cb97f2b60c5ae25e8a9332234ad8d14dc1669b9454a418abe9235b417aa299130451458551384584594ae8c5196a2ab215a9d82f54550d15))
(k 8 22 0x5bd6f2cd232a25d8a332625c549471a2a4848d45694da9751591c29694118a17a8a92915629414518a709792a232c599292fa8788119e5d450c5197a4a425b3a3045996d19e5f4689570bd4ecbc8cb454ac857d292b25e45d9472ea504a194518a528558c11462745385e9665e4548771452b4508bb0569612a25e947524364a88a12ae5e4a5149356678d12b291aba145454969592823646589497a22aba85098a648af8ad28e5b453975296314528a918b51428eb098e534598a0aae32c5154314556455d491714b503)))))))
(br 101
(br 176
(br 100
(k 9 26 0x16640c24c31b8a2290351433c5d0b71b4206a297e13a5589094e27619e40c989372824f45991d5149492e23c1b259932166264c106253d1561f4128c2204609512f42fcd114615640c959191822f4911035942445e8c15d460c5e8ab0cf132ba867a9e206af84f4bd4a45d5190bd23c53d13113344878ea1453044ac968fb2e25049097a4749495536c548aa8b29462e29089ea3a23a9b83f81227a2ac9113d44c504690fa26227e1f453cbf21e959031b625a6889ea4226e8e8911dc4b4ae9450122dc474694645949683f89d902aaa4e4a8cf89724e38a2f55d08c91e3a93108f2dcbe8ae9190e63495507b51436c478ba14513a368d91462f4ab10f0d94b49e93b2ba564491452e29084b90f4742ac35d370be23c878ae628548a289133c1e4d917627e4a8931461222ce2b97e50c12449cbd23a3389ba1e12e538db0a902133c4c93a15228c499a21a236c5f096a7e43caa985146282ae867a42254504b3121564688c79134ec6c91e1b650c9e9551b228c908b34a4a5)
(br 94
(k 8 26 0x5d84b51528a314b2a7e4a44dcd723a2269d8a304f23a4b45d95f18a455271ab15d25a4dc5b89ea18a28c54f49eacea69414dca79771f64ecab94527e50ccd8b5ae20ba2ca40a3211935c93a660814f48c91558c4b4b70a324c535210574a42de6b9b64789b9452522ec638ab4ac594af94129a4645ac2454117157c5b8932324a8a6a424a449c4dc95474c08a90a0869ad69b913142514a189316e36c5253d23a8a823cd725224c8e8ad1a22a4651fc4649388f242252af91d1a22b49594a0a92864752b05e5dc1e9292e21434b56512a24450cad2a215aaf85951d1ac4a48eb161525b8a1a321222a863a2a23cbf145115244908a12ca49c6d84916e19c8e8571150a5475290ad20449c8f047a4e4dcd70d71f64b48c97123a3a8408525375ac28ca528a1529091d16e5d8b384b8ce2ec448518ea244a284a4bb35c194c51332fc4dc408bb1222b4a94accf)
(k 9 27 0xb7b1e9fa8253cb891518a564a88ac942958ac8952da5dc9e9892e2455630831fcaf94d0419334ad290a54845684acbf2e228a3f92918a57d1d066839564d998f2a253456a0618a0fe8a89129a29490afa132204be8b32ca3144fca523c4744ac598fe27e8a8c50972942948f15a3a8cb88f35c0974ac479452ccb883989b2c65f48c9432d68798327614a9096529a2ec484bfa3a3342768792130e464c18ab0ce242a69711765045684c8fe1324a88aa3a12a3695212a1022ac484d31060d64a94a5048a8c50ea1b44c9121550c25148c9212ccba8c52ca6c84f44aa1e574a291531e59cab96f10f0eaaa8958fe242a6869a8221e56887976306c3894956474c70c71422a4484b394a264fb2dc5941748a932204ae8908962b42b4b704e2ca3b895a3a1423185529a21e256518730c60d25d91d156244569871065285056523a3685db060a6a665492b23aa48a6a8a1d45145644ad2d28a176ae94a152b885490f5343154922a1528e8528d948428c52a525984e89982ad414ac992422328e88eafa2b4a693140ccf05989517158cd39a34ac818b88cf34635ca78512aa99852a6221ec18fb12d50c4655f11912a232ac97d2ba3047509fa325054d04aa822665295f0cf3152712b1192a5211592e28a84ad0f0992c62c6878408ea2662983998e5b88788a28c08aaa96621e9083aae21426b85993d0992a4c111518232a5221e14a14a59a6652460c950ca2666391519e314a2a3a6d8252638910c64c4a514d61c6785fab62b6be896aea2b6b285305b8ea3f83fa2a40c6085b92a2eca48304755c4d1)))
(br 181
(k 9 27 0x324a696517a2fc624c72b22645f4644ab9272feafa3a0fe6b84e99e65c2448f2b62bea1893a2a24ea7863a5a0a197a9f98f2aa14f1ae23d6317e938a1a5a55c598d34a45143b98725a564878bf05f8b78a2a1e30b825fcbd33213f166bf95b28ad38bf8db27431ca315928a649270bd2fe3146b85f12e27469a7a28aaa8698a292e61c5290e09eafa4b9551a65bcbf89999f34253cbb97e55c5150f0bf14f34c87af62fe555af4a45048799b18a6bcc88511292fc9696f16667a560fe0972be534c4ace678948bd256939432ae19260495a9e2564a8a794325a6886795f24eb789089096647853d452de50cbf07f1ce23cc744c14543c5157727a9597f0be274265591412fc8a91d31659c5f42f50f28259d3f2ae17aa7887a86534aa88f2be39d490d150d3f206454ae95112d5e4b69491c15c44c8d713f5fcb28a2afa2b6a082ccbd16f5c52b12b55c2cc9699e2ae898678a0a42544be9432fe62cb895929a57d4f12b28c4ad1d17d23a9e827ec594321e344548b316e5c4898a32fe359211a699a321490d3574282ae92963cad847b5e55cbd15917e9586b86899256495ade17e5c4474a2a56a781f52b1a2528a294d23a564948a51a28781f81f8a271ca796f24e9f85684e99225ca791d2922ec4fc3f9523146babe12227a2eaae8a22562a8289ae175574d912e0e63644bade2ec5150f05996a43d4d16f166568689426789586996f1324a48118a16633c4b0bb56434d1d12a14417533cb32942653f07550c870a4abe4fc21c8f15d43cc704b90e09c9f8ae91d19a4549492714656c4fd6f2b257c3f0ae2942a48999e17a49c6797e43c6b0b301fa7e398871360fe518d12862ce8984891e3164b4a191357433cbb11349ce708f21e2fc39ca555537)
(br 161
(k 9 23 0x3089da8a4cc43cb3a6e4ac9f8d189b9925bca693f57c514628e71661029b88729a4e8958a6a424cc988d11925b8478909f66d8b39462264dc4e8909195049597710357d7f0a6a1e5549f95f26640c1022cd2117e5748193726629a98a8a382bb8479135045052b1465289594114a5243ecbd0b797a5248c91e40c534db12b12c4ac8ca664ecc58a35945b4b292b2069e8818408b35149e8db22aac95f5347d83f0ce4c4b288f0fe4cc4cc62450a5a29a909af18a3ed0f0ea44cb88529222aa9b84c4aa92d57c3aa8235c334909b62825652b22a2322329e8898254a14b5651575041856f0c4a7aa28909490ca4fc594a53ec23cc50a32326d88c90f4dc2fd152f4c70fb27e36c648d71a23043f94d0b54fcc998315a24cfb12d5fc4f4c90fb29415a7daee2caabb362ae53d130c94c45f89e831d3d27ea289eaca60436d310c1344324acb5e4b489abe1f620c5f89f8fe8a86d8c29634848a98d5044fcaca6e32257c988b325a4dd710909b62244855f17e624508ad13d2cc689572ee4dd551550fe2fc4c93d2ce5fc9f8bd4ad29)
(br 166
(k 9 27 0x13b484b29310ea31c8193f1ce1325b890a662fa2fa9b8fb2264c45f5211ce2b52717528a58d591a22422de939b626e878519212ba2ec569c31a644ca087512118559d271562265992d10f55c4c53318e1a2604568932422cc2d5932a2514a09834fc33d374a427e2422b244a525a8552920ea6888f1b22444a93755429e64c488a31a661cc297512a49caf9334f448555066a6627e8798e5c49695b1275244b5191335149d85588119e2553715925a81a3a1823f8a931a1045184d0349029e8871365a8ad13d244204550815444c85a8911b34745250f24c4a4d106516a524c28d171426e5a8d125a4fd190991842d41f493114524498d0a9e40c9f91959416a16a60afa40c2b4d109331c7513d2261cc8c8349520d43095d1662b42a8d10ea5b89693d14f44c9b887a661fc8185ba4e4649f92a0b727a5c4ae8a931640d4f11d4fc5153313f4646892d2926d97a13a5142cc8f20656c28cab17a31c8982ad3f2442a44497616a2ec9fabe16e5689f8b34642ec89a6e2424dd1d11d2424642248c97622640c6115a3644fc911515e4365311312326d8479a2678a793f2b22f4c09b32ca61cae8db28a6749695b2664644c4d9122544b393743ca5)
(k 9 32 0x119282266027abe9fb162ea5557d15a2be2f8be99e1c94cd4f3129e863a7615627e63a260c12669e9712825b49d863ace344cd031d3f19e9e95131653c8c91359429e28d7d13612c4c8bd1b699a3a644d799b2c6324c385f11e5046b9672b65544ea060ad31d2d17d57444d4513f13f4b51512d43c2ca9f97f26635c8a84fd7d53caaa5221eb78a29031456440926797f0c109254494a7e252878c51456744f5750b52b4515715f4575212665241662ac9e86d0ee36ca482790216aa2afa3651d129129515550ab2525145155529e44d3b087a7629e55b0e0474fcc3949132514cf85f14a4ecaa98e4b45256f4ac1521cc4d89517a6ccba9454746496f22a0fe8988caba4a49d95511d2526b833d3f0c92a4ba8d74cc4b44fd1d28a1ceb395d2de4ecaa8a531c244574c93440e2289290513042baac9322ea5285589f8a28988e97a5bcaa93b4ac0c528a4c8d733c4d88f2aa3062ba1e2ba4acbf9492a235c8a8afa7a55499a060548fe4551d07f22a94899b0a4b4474cf15f294b793b2b537)))))
(br 96
(br 161
(k 9 34 0x1fcb282c2ba8972563aa824fc36c3aa622564c88c94108f5bc5c5611764fcc91412744c537175246708585411ad2fcbf851d231954dd1907d91223cc6b422deb88b8a56256d297913a0d14ad6529e4fc23c4e95326e5953b08d13b32436c66ae2485310639612d657d2126e54c6d8bf2f2684b294f27ec292a08ca563a93f26eac8908b72ca4dc918d92622626d8a131448c9084846844097148cbd226264484e10be4a86ba96334614b71191f6b18baa9e2469f84a9b6226998709494ec18e2dcbcaea98857d232de5fca796327e4ec99aca27e54d29121232878a987da521ae9b89098e232879651294c435d231634ec4c5032d54d0c91b24ec9893310218e2fc98a525944ccdb29215754c87a562562568caba226a689595f1334648797a292a584b92b2664a4e10b34dc15a8995f0b73365dc9f9532929193726643c708398879269594b13136c8d0c929a16e324bd2b23865d84fa921767085e9ce1fc5385244ba4248cae9132569f8648e716e6384b8959768784b9b6252a59f62521ce4c972a2870a769086932a1fc548b314223c6893f12b3ec4c86515f1ae25c598bb2f4b58db15f4cc2553135a56424d6529a2ae3345488f17e61c7d8a7a76948b296a2caa589da1e27e54c998bb29a2e51918a029abe2845696b1a22cc538b517a908baa9e564b28992964cc9f96117e2e495a0617e17a5ba2625217a5d831c951526bc468550ca53c9f9450c9384504bb29a2e425d2917e908949635942a44b95d29689864a662525687093b51c40cb50b943ce74f459470d2b29617ca797f2be2a49f8d11662ae8982f45094b28258565226282ab96d4a4256499b617a708388bd2828c8ab92928a9b88c97e09f4ad3b27a1ae36ca299d2ba2dc575413322caa98b31294ad3112b0c94c503057cbd67cbb94b2ae5fcb796327e2fe9b85f17e4ecac93152515)
(br 176
(br 138
(k 8 22 0x20655a462069586912323a2466d95d0b67d8959268ca46ae96f2be1fcb293f1021a4a99452fe2fcac9c217e4ad3d0db069245270ab44c6884ad231425b89f965137284a0a5213e24627d492fe12327d3716e18e1324fa521374a55f1751755248f095a925184f89b91e61cd08a716e624b292b4642ce7d8a15142c6a384b1262dc1cd2b2528e8948a491ea78bea7a1ae27c9fa4e2fe1266389594936c5b99d24e28c5f4ab13d2464a4d309b9a65fc518b728a2d64ad3d24e2566db1e26e51c2dd3d28a52449895284514a0aca3f97a0934a531)
(k 9 31 0x3f95f18e4fc6690f2465bca78bf17255c5593b1a23644f89e8e12062dc6daea57c9f94f13e3652721e5bc3e9711272564dc36c598bb0a69ea3a2b6919130b71661fca796b12723cad826b5e06c5d8d71752ba53c958bb13a7093f50424c4f50332a57c9d94f26e44c3e971246365a5018d1d5d4a4b0a1f636c91a9a175204d11d44cc878cd16653c9b87d11e364a59952465bc0e8bb206614565273244ac498d92062f4508d1136324ac8bf11426e5bc5f94f15244ca5aea564af95721e114a393f29a4cd1910302cc811d5412a64fc548d11b62846ca6211e23aa78479922062f85e93e17aca8d12b2908474751272062cc47a7a274475850a32ea8c9212622564f4db12b15d4f589089192275711410c94f44651d1376749889d6d423a649492844f57905fabe5049889f24643c8caca27a23264b4a28e44c4dd192ca24e44c9da7a4c54d13710348c9d8bd31a5e41a64787f17e4ed3d0c5a4eb289f9130c65949190f4ace112b27e4cc91921063b0a649952264c45f9653646244ac9ea82614a793129a232b28a123a5b92a18e1b6818bf21e2e49d85d95623c908a4a462767d8b71372be2ac9f95d11e508baa322d66c9313141b69992313d2ca704ab96b4ac365311655bc2849ea6e19231c9ea2609d992909232be2469f8989b62767090f0e18c68e88ea9627e629f613208a8e97231a594628db31e08f3ed490bf4f45352106a13e9d93113d2545c976a2814ec98fb4f4344cd12e34c5d89b1ae49c9996f13e61452d4f0fb14f2f54d14f5c42f4a909323a48cab94b27e26c4517e36529))
(br 95
(k 0 0 0x0)
(br 166
(k 9 24 0x68a265991349c9f95f12729299893a6e2626385eb0a27a4c89b94948c6d8ea2ec949291264fc5584797a2764f851a46b286d9120ea63868a261b62f4551232cc11a4fa420d2569f61f68789b84f87d21e1fcfb2928e853c4c4d13ec8e88a18e4d8919372263845d94721e4fc2289b4642f414c5989124e5048c93122625c3e8452522744c8b91763a88c9c243cd70fb2260e6a78d31ae1726d8bb2b64dc7084fcad137464b2822a9e52c274db39c6a44651309f224128ce8892ec5754b16e364b297a07b19499a762ba08d39c5b8e61ce708899374ec2dc9704b9ce365a516f52c39cbb0e736c2527d9192e211a8997a2aa8a13d06997a9bace36c59c40cbd2266385e82b5754f48789211259d5d0e123224c5f1372264c56f19a0e14f4919136342b42255751448c939135e444c69a760a218e3387d12e5bc3ed651191b643c2f94644c4dd3b09f15a18eb7926264988cd1d415d2f5492de17a819650bd51440d312264ecbb0b32462626d97923a18e448909765143ed65147384e70519262046d93a0c73ecb7899927112a983ea621264e8b299a5b8524939f61028c9313649513d15a4a4a395f0b34fc505210930ab3ed1d13748c40c8313746420491a1e2428989f8fe26c4a4a385ea465ac25c811535944dd0335c2ac21c9f21e5185c49f3443ec43cd716655c5c87f24e10e7389f2066d89b9031f62cc9992927a17f40c8f0566943f93f31c1531f441a9e59c51d1313e364484692f24646396e2525249d8e74c4b5)
(k 9 28 0x12b0c9a7a2a4a395335e27c284a48b5322bf89f94129256d23093464ab09f59c17f1465593b4ac9194166c152bfb0e19b16c07e2398728229cbf95611a918509523165197a27a1264f895a524ec4f19b2a61ad6f0be0bd2ca4cc1d55d48c8f0ab17a54c9d94124251c4d93311e13c4cc7b15d5fc5056f0be474fb11927a2f5030c9156af8324484958eaae96326614e8e93f24643c29659ade15d4ac919331142ad9304f28252cc508118e2f44f86296627a4d9290f452cae92106d23c5747f1a27d80fe27a42474950a289e5a89594f5c43e95d18a4644d8952ca644a0a7e27e9197f15d2842e5292de17d4ac5f13d3447d88f45443c649335e423a2f53d1235049093325243ca90aca3a2ca9495d282464628d1334b704d80e61fa7e5995616caf8a709e3ecb789fa2628c3d8b59132522ceb896f2f427ce11134ec26c5f09f40c28c9d9031665649e8e12324cc8f4dc1fc3254f14543c48c8f12b13c17a59a6e11523d03091903152194a097a23c5996f0f62a69b9472964cc9f11509f2f423cc744c2f49999729e43c3f82723a13cfb13d20c4ac5ad3d29e5bc9088f0f648c27c43a6e29e2cd290b344c878fb384d708799b08794241a565bc5744f52953cc8887a4235ca394115352c9995f1ad2a6504a29971632a69f82696e7d89587da7e28cb798e1f653c8f05b0d120c9993e2562e4b789f90e2dc6b97921e27c949672829189fa066d822a27cbd8432968e86c97113ca996658c2cc5aa6657c3f8539460559154dca784b16e58ca2a324785c8a311d21cb1a4651c56c0fe8ea7a4181668ea7a4989ea1e27a9d8a289fa7a908a2864aba126bca5213754c9493d296334a384f2762e29084f92928a5c49094757427abf8be16f4854f1753444855f2668989e88ca9eb283255d15a09e8e9333ec4f49992936ce7)))))
(br 91
(br 161
(br 148
(k 8 23 0x4ed2b2c65c4c08db3ec5e8b30bea797f04dade968a293229e3f96133e2fca68bba7a1774acb2971266604479412964b5570b544c5542a9ce2ecfb0fb4ecc09572b25fca684da5a584cf85aa2629e9e85e8fe2fd2102854b2d53f01a5634f4569454c44f430eb7aaa5ac6c957090a9e899610bb594344daae22969f8a6a6230e19aab89f3626245a8471f648c9d8993022f4bf93f4ac7502ecc72d4a79651b60fe6887db3a5842d4a2a620fe5953d1314fc484bf09f27e95ace050b0e28c4ccbd27c4b49916f4ec61c830bd53c2f46d8832ec6685992d2fc2f4a68fe31229eb088f2965345689917a4b434513364a50c709f344b384fb021a45bcbd16625628c5d8a91665dd2328229e59d570fb23c4ad311552fca585856535655cb1a7e1f65552d0fb36d15)
(br 100
(k 8 23 0x63881115504a787d10f4f4688a9aa222a344510fe18a348124bd27a4a84a99a18a2a84aa664c421e1764aa563ec898d14ec504458919335944fc62a5a4c46897227a31c988b92c2545210c72465855904aa5a4845694f1a25649d84d262544b29851022757104aa5aaa85082f9312046293d22a59427466a5a14f2047d0814ec1c4690918fe5e8d11230fe16c7d98e146178b28c706b4b4628ad43c4845e8cd18e4b48797225a4c431d3d1752ca4b51922a3ec4e8879762666891e3a89e92325a16f1acc392317620c2f49709917a5993d0c73ec5c5554ac48ca7a264cc5bcae8bd464a5850a2a4c545)
(k 9 25 0xa691a4ec96aaa047902a085c890a9a4f827cb9146969190b945453d5921e3aaaa234959950d239cb88c721e2fcac96618ea28a092a2b45a86385691a5489ea7e1131262b4c721e3ec9e89fa6645443cb30b794f5052b09698e9d84faa22824ecbf03aa566c9320c7534968a292d264959b61062826d97617207111e968bf27e43c8c945264c51133444f44b94b2a24cca112d0a092d364564909426759502da82c185da8a25a5753110f02f13e504aca5653c898bf4ec5853308b15d2666388308b2a4898b31b64c827c348a928a1fd951762ca878990968d94aca9a7e344d38bf48c28e4acd927a514b190f1325645da320db2463a9551a22eca79332762fc8793f03f98e9089eab2514e715a2461313444e88f16648cd919a2464845998e2467d890aaa26220d0f11926415a9693f28e53d1308313262c87a7a18734489a761b2998bb534a504fa825941f6ae8a348c548bf0ae93e478ad1a215a184548b514650431c5fd4127ca38bf4b44ad3b09f0d128eba88107f1245c51933a15256a4213e61c4c8c50c22fca584fa8a51c569722962a45694712e9985152d0bf29ea0a7a25a2562e95d06a4645844915a4f4bb04c8ae8529320f43f9423646899d12b545652464845c8ad43c4fcbf8bf9f6082b1890a3251c9d8810d923c5d8479b64cc3ed4f14f2663f86c96643c5d4b5941316614b29674f54d12b17661c4b94b0fe48c4b53f12d1f653cce843a56a38a2ac64ec9e8ad454bd)))
(br 95
(k 0 0 0x0)
(br 171
(k 9 30 0x4cc96839c2e5194ccae9151614b463a7a232a99c313f14e9196f28a13f26653c4d966634bf88725a58caaa821ce9493b28e1474b419a4188b0d23364985456114559431d1d099235234fc26c54c8336448d6f31e28aa78298b310628c9984199a2a426c9d33c20d3b123053a469f97a1b224ca295d11628cb795319e0b09425acbb9971150fa265914fca88a31b2294ae95316a555234a414216617c6148c1cc8306113c2594f2761b25e894afe4f45182f2a663cb788e9580e62f43f8d924254443a7e4ec31c518a928424c7d1360bc22ccf2de266a7a5639cbc80fc66a7e1fc6295317a364a68e712b4649196f19e5988f2825588c89e9851264b49193b2aa514c9a56276a7b0e1a254c5c51928e5549193b266a586884f95a27cbc96118a4582f54c485332aa4ecb1947033a9649849b2e15231c6c8be1ce4d85fd6170c39c364c911c4a499a9e18e1ce68b5e1161666c89313627a2a54f18a5145a90615a2c25154f61c1295fca98b916a22c3f906958628b318e4cc1fd2b1925148a894a964b4ab08b48c454668732ba25a12a1f9450fe5744688c93225aa699112d594a095634e554a89212fa3448c8c51b257469d2d29a2baa295348c2b42c87529e2cc968ae9b22d44f97a9f84a45f13b39c6398f09f51c998ab14f4ac20c4732648ca344c59414a2d4a113d4b43e93b33a254b884849d31464d6f1722c6aa8c0aa2192a294f4aca691d1212568c85a91e878ae88b1212a4a09551454746684ed0f4b411e4cd1331c64d6f16710f484cf09d98e8a8b186388b32663cb396f54c998678fe5fc23a998b353ca3a5617a3146491515631ca308748cfb)
(k 8 21 0x5141311164fd4f294d912612153c8d0c71b69491d13229e5e839d6316654c9994b21e9e86c9291a226423cbd282c086b14b0a548d2d10f4ec54cad54cbb31ab394b2664f45c863aaa19a2ad7f1a61266896311951c4b5290fe242a789094f0d328e48c178cf14653c4b847136b3847976246688c5a7a12e5997a27e5749097d2aa54d272424c44e88f18e4f9452764ccaa96308e1262f9af32e4f418e5287b19a22c468bf97aa38a095553c279ce8985e8b508f19d4a42d4a534453d450b52ac5985e97211e6d85c96f1a64b839c5eafe518a793227466828c6889927ca998e12153caea7617a4b444cbb161474cf1271fc484599792c25146395533a36cb293113b4b4a395d43cfb))))
(br 86
(br 166
(k 9 30 0x11313f23a4ecc09492fe2d43f2524b4c729e29e818b908f2ec498d7127232479221229f84784243c948b930a0ab12626c8b2944c84484d2a2408450ca28c2246c8ea21e20844c3f98e2264d90f25a53c4b8a3126308bb8d70971fcb304792a43cc28a52ecbd08f18e2e53109332a688a914334d19364c093b2ae4cc8998524e9093f2064dc4e863932524688819021a65a8930c72e4669311524f95502049313a4eca586b12e2a4348991565a94517a1762a8a32ea1452ec2acb534c23c6b8971121849d89d10e4a89694a22613740d8521e26c4e89710e24c9393f1523f86b88927c27ccd2ae708484d719a20ca78a796626c519130a5344548952764fca489f2ae2f83f89f1123442acb591d3649892924624c4e8b51313342f8a913f2ec3350f17222640c5d95d15228a4c852b026149e9191313442e84a97a4a4c739c1024ed132f21b29484b17949cb691d12d16a2f44b4991525e48ea321294dc898aa2066b8b5a9216a28a9b8e7206525230e125239d3d0d116751439d3d276338a288d4c42ae28a968bd04a654ba8672bad08d11b239cfb08305a9c2339532425d49890315717ac29272922e4244989193644a4a91a228a22afa12d2648e93d0823642f521103184be961262344468ea07d91323a4ec4898e0e10acd31cc938cd0f2106094171571fc31c6ca6225c5d896829081344948ab12e4cc3f94f28c3353d0c098e364988e110e27cd08d11461a241897176338cd97f1a254d03294cf)
(k 9 30 0x5acd7252454638e72f41ae2548788b2f481081574149514515292f43457513a4ecae8aa01798e274a5a8a254518639663445c85fa5628a6b90f312918baa8e2e235ca3895126124ca9891663444e8991723a8cd13e52c3094f21e19c4c95d11e6c84e88a13323243c7b2526381e44f98e0b49f84911e3444089d254284e712620c2be2264f92929e604879ae2549d88f25c264949511662549d89492e20cbf09d2a451825c90a8a31cb9054d2d254cd0a327640c4e95d2a62a41ecc71a28a9920d212a2fca88c21c451947262204204b91a227c4e8911523348a8ca14512a2a6548cd1464542424a98122a43c9f98e64a7a27a5a85f92909d8aeb0a4acb1b126b45759336a4c46258115d654ba89b2665e45e494a8a40cc70bf1ce6688712252862d29106524a38a511e5d813e4b4aba5228a5f93f11357c4b5810bf4ecd690315d39c2fd891211894ad3d0c4a5a8a83aa6e6494917621d550194d711e5e8a316a17a4084086927e0ca4984b97a28c0fc49966097515490b30d628d372fc2524b92125655c969031526486b88114a3242f49713f23c488a31cc27c3a93a0a52ec3288130a1b43a859aaa5d44a8a916a28c4f90e21e23cd10bf0da43ccd0a528e3345d894a7e1762fd2327613e7d9330d117a8990f39ce1))
(br 115
(k 8 23 0x16746490a5aafb4e62c38898b26638a12a2282df93b08997e9983852d67458c294712764e84a864aba524c296d2b22ec5aa6e17e33240cb91424dca493b554226638a72b22849d9512c62d45d9552624845d08c99227cae8fe1a530a4b44b49f5fc4b4831222d4465652622ca5c5b117751c9d955176a985449f1921923aa5225a13e8c89728e58c999322422922ce4f98e36c27d032be1723f84fa6625adf8b517f4a49d87d976a6823d990bf4a44a9712a65754f15d48c0891762752d464a788c8aeaca5653d2664ec418a71212e431d2316a5550f)
(k 9 29 0x19c9198b2ee4ec818b68b5aca9597e1132fd3314255ca89630ea2eca98ae92d1761769192b27621c46496acacf8a0a4226e256594c70b897e5949598b2a621c508754b45dafe17131d2912b2c2264af9292421cc8195310e2ed3d13d53c4ac4ad151fc2cad094e18918a294ce98e48c478d12a24849b8b943c53c5d8b922a4a44f9662be3ec478ae91509f21e6885e9f621e9e835a565dcaf98e0e26288992e20c31cad9750c717c2592b29c254d90a753c29d030bb21e5c4ac9292aa284529032ea264ab8d92cc4b45285f28258c58c552a211eae93126653c31d3b0bd2064a9551154dc255712262c22e45ea4212d4dc9098a14a948d92fc2944ad031263f9922662ca28e68864aaa96896a0617e9188b11512a2f52b2421152fc9bb162c23984791554c2848793a0bf454c590f2924844589d2a61762a90329c48429a5211e3a8a999d2d42f49592111662858c490a52ea45427c59cbf1165c52d17f252aa92306115248c909652aa8789b85d2559d0cfa5a25a8786212d2fd8309b21e5249d8a112d58481abe17e0c53d31c2a25f8c3a52a785d96116115d22a22cbd2fc4ad492ae284b304998e2a4508b320617e879327085986393e08f43c226b287527c57c9b0c721c54cb50912cc9482b9a25d4bd08c93e5c8918be2328189708f364a787f5344f435ea78c92aa57cc3a0624c4e8a1054aae9482f8b93ec53c385554ac2e52d15f25a55c4992b17a16cc703f48c1fc6388f17a4ad1508316658c9488195f4644997f27cdb))))))))))
(br 115
(br 145
(br 109
(br 125
(k 8 22 0x27250c5198f29a624668b533e2921522e4d51c617cd493f0ee2d54716635e29a50c8f32e1dcc109f3249b1a21365e9b733665cd498b0e64e4b88c12a62cd2f0a331e5cca1ace11e4bcb70d530a38c9d9632a28e8a183f1922945b89f03f6244c91d2bc1529494324e5dcba8baa8e2865183faae1924a48f1435c45d53b18f21c59cb794316f51d4d08f2864084d8c110e2a453a7eaa83a8668ae94616e5292715e2a6aaa9a1a43548110611e2bc6a8a332429ab2881342a08b7b0625a2bc6a95d2925553b0d10c10fe6a83b14629c9f14d4a53109f2a60becf9552ce4ec4eca30c48a334a9d9733165b86ab2e0bebd85eaee21d1f0638b3a8e5b98f2725442dd1d2864fc9785197a073544a192f0c22749c9aa1aa988a193930525)
(br 113
(k 8 29 0x1391845491512a2741d5472522ec879550952844892131c50c8d12147414d570c723e3d8b316a324454cd05449916e29cae8bb252b88b3172474aaa4a16615e4e4b70b74a4649a20bb2dc68919272334488b91423245509295531cba92715216ea18a12425448e8c4976504488c919a43c8109c972284599711521eca088b09f2d45d90f12233464a62132a485488fa862a69c95704d22a578b508f20455c7f13949450d2923a28e4e4a987b23a5b88f9432ec1251ccb74fc2bd270a943cc10af094ace4f88f0ea5ec2bc9296e19d2bd6f094ace318a68755249385785f0fe18d4314326451c9c857aaa33e929212924743b9274ec29c1fc4da8671c5cd4723a43cb3a7e16a2ec534a92da16e4794308f12c2ec7b47cd5)
(k 9 32 0x5782ccaf46557272594a29af136294949254c41f84f09917c63c7f10651c9f85996e11e272b399f32616eab97727621c4d9552a25ed6f1191312dca689d27c344579aa24a5b4534ca91d14a495194bc4944d98f2a658c41859ade1669f8beaae2cab689ca92555851571251361848c93f1534544952913a59859b5e355bb0a09664e48c9491321fc9d9471254bc6ab4612f2ce524649772cc59d3f28e3558b060a6213e26297a9a2743f8d524acb8578275254fc8924e05ca9a694c29752a68c88c98e29c9c89d2522d4a292d023caf2f6d795d28a9286389f0b63053f129139494b312f0a74645994525231cc289d27e648d789ca6218ccb9851124fc344c935428e579271524a44f93928c5bca58a314e4e43552d27e4882bd191aa5d821d6f04364cd789d14d4945d8a320c4fc6a8abae628d5550c4a44d85e8609a22ed2543c1734643d89d2aa69cb314b494469470fe49c6a8ee10f28c1d4b717a544668b90c710e5eca186a8652cecb891172418a6a3a2a2648a1843b0a4f8548cba76d485084496e3244589f0ca2084795116e2385197562428c179762ba106608b723a8c86a93b252264878b519a464458a110e3245f0c11461cc459a22ea2ec4e85b10e538554aea86454b789d2ce4cca58732cc4ec609331dc4fcbb8bba8652ccf8a2a76232d3848aa2152948609a211e31c5d9aa1671a2544616144ec7713b15159c5254328d3901c53b4a452d99316252a88b50b72ec12c9493a1332dc9d98e0a8a7e9489d276438aea8a2722ec650ee9285494338e5bcae8bb33e52c5b8a74bd1f)))
(br 129
(k 9 36 0x4d9511392e622d252da384938a093f28a51c4f8c11d22fd190c72829884bc92ae628c5f9a328e5d854a7616631c7b13959cbb8872c63345093331e638a69d24b4928812965449d8709195144949d08c98e60854aaa0992fd4913b0fc1dc55c8f13c0ce2624793628c4597710e3f84d93b2621ec4788b1763045787730e28c9f15729c31ca2b162da0b323c5787710628c5da32be82d93127667927031c25714468bb51c26c545253555b16754c28c2cc5495516a3346488d14e21c3d8c5a4e19c2f877028c92ab6cf97e459471255ec22c9f08b64c23d5737e58c0479462b58f2821c24ca72534b198b08f3542f83548d08d51c909312bc1ec5993e35e4957b15929c9b12717e9f85189f3045ec62cbf3a468c51c5c949282484c69712622da57859a722a4a8833b2e29c9b2a69785f85729a62c4c8b31311ec4e4af0b20ec2595318227c648e61224bc27c62d2f0f63842f856966638d39b229c9f893916136668cf9822d80d567c4c92526ccb95736e5ec9984d9c2ad85f83619cd983b39e11e4392709b6bc4945f0c74bc3b9bf2c6324c593f13929c39b760c591e5798305e51cb183b1c264ccd89f27e4bdab1631aa3a4a698524e68c92897ae609b4bd8f36e59cad89f0e15244599f0771ec1ecaf27e5d8bd9bf4ed370a393e54cb189caae13c1f8bb0be26e11ab692d23a594c584da8e9784bd5729c23c334a71fc4bd8927617651cb1957276678a695e1d2bb8554a959c11eaba4a1aa624598cf24a9f8c78c919e4bc3292d2ba2d4929b328a65cbe8b92ee504408a54c42bca68bb12f254498e9316564be96523a2041d4b92925542bc5c8cd4942b474a8a1466aaa21824e49b8d52c625e9f897a629384fd5513715e4bcb312f29c8e92d0d15146784fc459671065d8932aa6a8274af0b333d5b384fb)
(br 125
(br 104
(k 8 22 0x20d5719249c668730f62b650c3649f27eb78a331e47c354c1093a8e978b887527e27c4194931a304b30ad2bc31e4788724e17c304b895e4fcac8b331247d551c23084f17a5445a9551512bc5446ab025b4998638b526617c898c92aa2768f96e52413e2444f3042bcaea5e1cc1cc1cd8f25e2d4a312f1212bc5ba4e18e18e5b99aa685bcb39270f6304df9931312dc62d1f31e4fc51949535630c916e8a87186a91e09f57447c63ace54c31d5709e5b98f27e18ea4827ca51825992f15d33c5347083aaaa524af0a915e5442dc7512233460a2a1822b4528d551539)
(br 144
(k 7 24 0x608830c72861d24d93e09b5bce31760d950caf0bb67c3a4cfa3a2869f8c786c95e4fc5286396e2f55708928c2ae8ea5e28614a5b874a3a4a470b0a28a474a696716a55ccf16f27644cb39372866146793f13e2bc518a525e64857aea26cac95136e2d4c29672ae1362ecdb98b24e4c4a9aaa5156f23a3643f897b3e2aa5196314d63c9f870857976a48475492f4325130bb3a573)
(k 9 30 0x5d8c10a615a25226473384c10f22523385699e1924585693a2525c8b50c115a5d86488e182234630c11c42b497aa215a494ae84ea922ed8505747314a17c4388b3845d8b5172544e31573645243391d11e2b49b0a49829388f9571ecb30cf136534d519a2622927085c99e15a5989f0ad2bc9491d16d2929c8988c16243052701ea7ea1897870a722b4cd12923a454c903552f524b88b322a59cae8c115a5d9520a12ec4d92709e2a414c9f2ae29c1ccae92723c4fd4315e29a55cc10d523a2cca89271b21666084c90e23cae8c90a9176568af4bc2bc5a8a91b23d97a15a0b926e51cbd4bc948614bd2864f86a9521161f8a4a3e1fc2f4af0ad286b3894992518a988915e26c28ca92dccb82a4e9176184a684f8a92642ed391671ec2b6554ae94d625a906a9362bc89023ca915ec49462ce2a4ad09f922928b88a923e1ec5ecc09d24081d2495570cebd8a30f646819cd524a63c8f89f2522bc0ad4d3666941f84888315e2b4a991e18c399390f62347f1671526a4a98ad2ba4e4a126215a608569293223248e83f0a61ec9c8a1262504264c138c23ad08b98d5454644a91593a4535a909917a28d650d495a475790d52740fe8a8a1342c283a9395042a4469c61152a4598a308d2b4c10568c159cae8b51413544795326294ada2aa27cb784f0fe4959713912927e569410a93a45bcd50c2adeaa840b3615e608d793f5cc2bcc9056a7e1322f90e0d54fcbb09b28c4ecc388726e5645e94d2f62bab899b1465dc419492526ec8f09f51c56d9750c1395c49f2c64cc38c47a7661c4ed771476fca69412e62bcab8ae8a113b59c5ecaf5bc224719820c4aa64ed9f0c22bcdf93369408e4189b0c61fd9712523ed782d89b2ce1fc5753917654d4315728e2ecdf9af13647d312dcc7)))
(br 113
(br 106
(k 7 27 0xbb09d15e15227cbb0f61365385d99f52426d8f09b475210af2d662c94a1e2860a713ea19769f8578a716c29c43ca952c21e5daa62624844c49f22cad8a8a4a1368984799f27e16c51d1315e26ca994b23a4e49296e0b51522dc2fa7e8f8ad1c249c4a8a52bc8a94513b2d42bd8f04b2a4c28772f61369083b0b71ec62d5d13944ca484fa6e292928259374fc16d1f0a595e49c8b08b13e4e89d88b324d1)
(k 9 39 0x309512ca5248a8a712227c6683845295d31ca88771021ec52414a4795e2725345faba598d90d1594344a70992d4345290b34742cc5fa7e28631c9f494594a924e1411426393b2a22fc409722b63823d99222a5ad5312a2ec534a88989a22debd8c917e4b45dc4fcc7064b162bcd109b57431c7f08f4ec5d95350c345270d116a2bc2bccd17e708948e1095554a90688bf1122bca2a8621c938992fa684a681d3462e4468d913e31c1d5315241d51509da7e8e85b4324a931d130990a198e468a513e2bc258d92922fc2fc2bcd15445451d08e98e3f85f8b5385252b490857a724945296525a574a291d0ce1ccdd86489d14a9d91f12527259d1531623ab584d8f623e0f83f19f17c575ab31c0f43092a2d418e8f9520578c723c98ade4752109b24a514b907315e2783d8d10ec3f89884683b11e17c3186716a5ec9b1526ac3451f2661ec9f04793659857a4e09b2aa27c9983f31c4e91d28249c538a91924645c4a19b247c2787f4fc49c578a926247d4b0c713633e3d96f24e2bc4f97626218e5daa613a2d4bf2dc08f1ec418a131c598b90ad16c484a719a1cc49863890a765781cc5798e5b869c4b62c50c9995726e2b4389192422845a8b916e1fc6690f15eb58948b73445bc578bf49c454a1aa61a254cc791f17e44c3f92716e4ec4aa9623e29cbd8a12722644a8b72764dc8c87f2ae4853f0870bf4845792727e4e44886716e20cbb14703b324ab8ad04b4549f88aa72096a584aa1e2bc484bb2a4c1))
(br 93
(k 9 24 0x1825149c8a111233c2f8ad54c2cc569062ca20ce90f617a5b8a988319e65cd50a34c45f8ae96d1020fc388a33122dc9694d05fb429885fa325544653f19e908a98bf26247cad8cf59c354514b3171254b2a5e25213627c598bf13a464988b9102aea4a262286708a90be2e4488a10d547c2e9710d54847484a9664645688f96e17e1aa2b53b24254c9f8b314615a13c870e91463985f93623e5b80f4d517e2dc5c8ad17c2fc8b19e4198e2862e69793127217e929270d533c87887a7e043936a19873526acd088b1b74949d8771a14c4e90b39463555b0c70349d24854312a0369883f30e56c458870e943c9389299e0f66090619e4c42f82f8eea986a96e2b89291f26e2722c65656b173173166b581597e8f8a8ace0564dc9b0c720d3f0d52d64655b0814845385491926e234438bd15a5346090f24a5449394514e3d88f96e4bd1d0bd11d354568569664549693921e2dc9295e23a3329285ea9a15aaa8a919a2862f4b51554e44e515151322b2892ab224a9887093a286a08aaa8a0e12e65ad4511d1551d4708979129b8a91555f4989150e1494c105a87b0ca708cf13e2a4d09251252f450d650cf2b451470a3a1c25f867ada24a21c494c72ca5b45a91f27e2544f8a938226e67af228a8a84aaa21029385e88107726e49d7322aa99d22421664685a9463a4155412e44fc2e48fb0a4c49293b2a659ca383f11f56c5385e95a28c31c8fa862d6b98a195e26e6787088924a49c2f853a8647c56a5e24231c484e119e5f84fd210cf31c8335549)
(br 89
(br 77
(k 8 18 0x5c89b93921e5189522a21e949450bf2d42e49b915252578879522743a5550cf1722f44fc552622926c9221b22f45f8af27c2f41c4d92b456a3a0ea5091526229a4694113916f474b903a9027085692a2d43848a93a23a204a914123a1cc549392944e41d541125554508bf2b243d5d0928aeae25690f2aa9488791d484c709293924e564a30812748788aa523645489f09f2aa0fa5e95e0ae2a85e8ad2d433c2b92f21e2a4ab89f272528988ad1b227c948572dcd1)
(k 9 27 0x28649433ce12c65dc9895115249c59cad9d22ce524af0d154c4948f8569b215e384c10a665c988569d215a468a88ee2269381dccf11e30a5e91d0af13a7085c9921c26386391a13a31d97051992244b791d15a1726389528a0ea8a8a494e15a4e84187736458c6c9d28c88c85c85158ca196f22643c4e4af2961c44688cb2e6082f51904b0b949d4922650c670e110256408f2946128c6384e8ea12228cc90ad5145744ea4e13e8a8518612f4564d90af0fa609a2ad8b65cc4fc9297e2aa2a2574514e1494648184c70145192bc8f0e1554a291f21e4fc94a723362a611eb395e26e9f90f08719e33ade15e4646489513a3989283b96a2754b0a30755544a89316a51438856a522756d0cf15e254b793f19f2f6344b788127e3a8b513a9386388c93a2f46c87124e74854ca5192548928bd28a33c6c8e90e649c548b512a1d24e97e45847c879315dc4cd8b2262fc979432c649c3645f2dc52499494a54e45258b05f20c182294c74744f90f1195f4a88608ea28429a639512ba5685287522c2fd4514e292384a296a2dc4643055d15a2d45f97a18e18e8c9b215d12f4542b47521e1345f85b9b2116498ada626388f8ae2d63999223215e2f6384611522dc08d630875ac21dab0bf234c722649d6f0ad11516e5351927417e1957b17b494a1a521451453054952c4946246491531ca49451252742c6709394dc384bd13724a52c3985f2664c4898a313e43c52afa0e1494389021514e55915d2c64e52f16713323cb70bd0ea608298c12f65152908b0c716a62c8f0512aa9b8931b22745649f21e2923a84797a146554c90bd51422c4796e2f69485ba960e61529498224a3044692f2924cc2f8b523e5f41d84d1463649b83a8d931c9491313e0f2328410e1274ad5c4d11ec26e5f9450b620c3056f33e0f6a687119e4fca488c94527c9687709f3a44dd1d1375ccb190f0ab9822dccf8cf21e3a51325e4c521))
(br 159
(k 0 0 0x0)
(br 169
(k 7 22 0x15e2dc3a5371d24586098e1c43f92f2625b467cc393330257445a32226a182588b47c44c4e48f0fe5ecc591f0ee4f8458761c72bcb724213963d2709110e5494611308e594879572e659ca492d2422d45491528c9799e1372bc41b3616ea5873)
(br 81
(br 144
(k 7 15 0x9d8d513750c354e9171184bf1434b45ec9d96e5344ec4186898b26c53a1e18e4ec878898e62f49689f23a57820ce933c5752f1432ae544ae8bf26e2d4aa96d24e988678bf19251c9894d0612dc60454a1e5c48b09b97e4bd19)
(br 104
(k 8 20 0x1526a9430b1ace204a19334c45242a54d0bf4ed2d2321890e64dc528e115a14d8149428e6aa2a29a4b4548b722c27660a5217e938a3a5e33260ca8927286312d391910e3325e867a9a22abe92f0929aa7087097d34ec7860a522768f8ac95b4dd3914d13a634be9952ca524b692918213a1cc9c9292a29284ecc7252544650732545a89b85a9c24a45e98b2928a89b8929294e48b15708fa72554a4a2a548a193b2f626c709252922752d5c42c65f8a72861cca684599e1728799f2ae4bc952fca511e1dc978a929a232c490f14e2e42b4bd26c1cd770bd26e50c8708b49c4dd3b13b19e4dc9398f1b724e5f96d13b1ec4584faae2f5131150bf2a4a88a710e8f8538bc8b92fc8f92f2dd5d)
(k 9 30 0x1324ec8f8d525e21c2fccf21e2fca72a25b43994325a21ca69192d613b59d5d0b66d40a250c7b0968f92f21e0289369b8e922667831887aba5c84dc632bc2825749da6e44c8b15b08f26c5094321e47c4dd3b1164b47494d15e44da711d2ba4b44dd2f22629229d2529a50d8b13b17b2e57d2f429d2902fd490bd455371922bcaa9895c417e19eae97a2bc4191327c26c9d8b92dc4e855c612c64b44583854707e2b5390ad94355c4598b23a2bc4f92f25a58d7b09b4542a53114322a4e5191372869d88c9430b64c44596d47c4bca193b21e2d68f8e623e12a2946a81da764a4a916e2bc0c2748962aec983d8a1936398548a68bf50c7084d96eb88ad8ada76928bd92d2da2dc5b0568f6608928aba9a8c84e9162760612fc4d8a69c251c448ad56c5b8a192517a3849dae224a8c87091927650c5b8bd0ea66ca50c14a539137232136ad87b0bf4ec4f9bf1470e14ecc10c11d24aa2a06aa765fa66b384384389b0ea152bda822329288a8a93043048d16e11e2fc6083094126d432ee2b644cbbb561365ad9b0b7182136a1b1616b4949b96d23e62c609191cc312272a18a0a265497124a43c5b8cf4ec4645b91615217e5e8c12762543d84da5e0ea4ec529792523045b48913a9b89ca3217e3048312f324679c217255443d3b27250846464ab65b531574c7)))
(k 8 28 0xbf16e47d7b28e1a252d670c66ac4848b13e1dc638b919e22a09f2a4d515a18ebc856942106aa93116f50c18eb593134e55ca18b593e49c2ba8c90f2a249c6c89d152554b956c27c5e96f21ebd8b50bdaba55cbdaba544d498d2aeb595528e21ecd8988ce262388a39162746c8d516a5c5250f62ae252879472dc3544798f2dea581aa6394711a17b31ccf9435ac8795b29616e1389f19eb395e09298e3455d2621a25b84f9aa5f85f8708b731c4a46a95e116548cf4840c2234568cf0ee5ec4c94131c59492972514a59d24d859c7b13223caa9751d251cb58a1a42c593b))))))))))
(br 142
(br 129
(k 9 33 0x14e2fc3225f89caa28693d192136638b895218e435190cd2765343d8c90ce31ce30a8aca284929721190fd41139156708294bf0b918e5e85ea1a1762fd3b0a51542fd571c2166548b512e2842e25445097a62c204c74bc4ccb381fa723f82fd330ab4bc9d890a9a24ca09b217a4349799212f2f4389211065acab95b29a3245d93b11927d4712f17e6794604f544419391c214e6c8c71c62325f89b282a28a28b51222bc6c8c914514a51cab94d0fe2d4668af272324fb2aa1226394912f18e27c579364b44f4a90cf49c28a364b318e8c824cab29c2ac63892a765f85789f24a2fc4953914231ce30c5aa25e48c8fb16a554968a928e3249c972568a682e49088910e58ca594d2b2b68b54bc928be9250b29f6534b58812b6494752aa0b32bc53cfb38c4aa4e1c63853b0938e12cd3f14d17d4bd5f0af147384c70c29721f63b93e1f6548cc94915255c4a98b2fc38cab94e14f1d4af89f17e29e38c8112a59c63947464c11251472bcab2fa1d4a289b1b65043d87f2c64342b52d24a29eab84da9622c36aa7a761722ed510a90fe49b263f95622ca894d312604ba9252ee55ca092d2f65fc6d93b376614a317f27c36d5518e7d83ec3844912e66ca687d4bd8b0af0ee4ed5b12710d2bce30b69552b6304a792d2829397e14538c544bf07e38497a7e1822a4719060cf3ed6709da9e57c2e57915238c679852da1c6aa8952b619e418931512fc25c6d8e359c3ecc70c12bd33149454d5)
(br 125
(k 9 38 0x166bd99330231cb396f2b665c5698506a96518e5bd4953c8a9511d25d4ab8a529615252c931274f42cc70a8a2a2398832c6554719412522ce14d524a314d2cc938530e618e7194b25e9b8b70679d265cab8cb29e38ca6871326384979272a25cd3b09f15e57d330ab075304654bd14a2dc29e558b749c544a6a5215e4ec3f9c61825c8529920974bd450a796714e64caf9571726094925a1929b8a50970fe6594555429ea29952de5247494d2ec2bcc48e31552dc4dd631462ec4d98e16e3a49b93e16a0d65299e908ac89b3624bca38a5322684c094131265c388549c22dc939514e40b32054936664cc497f1aa5dc4187324e4ec528b708308d31ce914d312b18d9aea106568639c63249984ccaf89f2b2b38730e21fc6256310e67c31d6d24e384a894b0aa24d392e68f8978514bd23e4097d15e33ca385d14a2929d9330e22dc3f89993e2be9b8e34945241665c52f1aa2e45093b0e6594c28a512a524184a912622cbd88308d1dc4ecc710ea789b13d1412ea2fa97a9e26c9ca4e196355550971365b44993d0b74bca48948f629caf12f0af4cd2513359c4954705b92f4cc938fe0af1360fcb3282554c187f14b38cb19472ae59d7f055ae25ec648d531629c3f8bda924f4c18872aa266579770af4ecb396328c272545251675544ed272de1c6a38c91364f84ecb8b124b4a887f2962ce9985c8b9a96b68a892f5ec2344392f2e29289da922965352747cdb0a791a25c578a099615e3f89928a52cb184e4a935428d251571aa52c638cd0f62646789f2c64d8a0a8e28e41865aa205da9e4e52f316514a587f13e5b85497b14f2dc6596319e27ca896616607f28caf951284c289f0d5276554a4ac62bc32c8326e2a2a785e9512044ed4d14d2c65cd2149c49c648cd13e31c5fc7f38d0d)
(br 113
(k 9 35 0x2824354d0c12cc4f9710b71221fcaa93d2da3246c93319a2cc5c8c129e32e58cbca4e22c1aa5c53b25a25c3f94b17e27c458b31264f48a9635d43048d0ab3851f16e554a58aaaf25b4c588727a22cac86da9e3045987f0a59b6335332c68f94525a276708af13651d6b05056327693a421464cc8692d1334fcc997f2c638458cb315e51c4d92159c51d5b0811962344d89f4dc24e4ed1f26ea4859893982354ad11f1962de608a113e1965186321a1fc669151322b44d97f31c16e16e6a8d919a3043f8e124e4a49e95947ca28ad1162cc96849d7b2e259c5794f1b2a589fab628263947242c485b8cb1b631c968bf13e4cc57a320bb5ac384c125a26c8c89e99648432d0d43c2bc9f89396631c3850f15b51c3054b0b31c221a518c71168f8b19b613f49c4f9454ec232518a709e18c9e8b318e2bca596e1b6384a8a669c8998328b5a965bcc29654fc2bc609835245ccba9652de2dc4f0d517eb889f8cb29c4cc9389b14ead89393723e3d8408e131c354182338d526e4089b1965ec3d8a313351c939590ba2949109f18336d3b14b11a3545182bd512aa1d4ca94d49ca393b43525)
(k 9 41 0x9e92524a4b82b2cd452ca4a432cb70ab9664084b92228a4a893106554ad8cf1aa3645a88cac63341569e95218b2326595b38e6ccc74fc4f4af27621e86947041a7e9397f17b18e0f624c2f4638a92da9f9192fe658b18ee21c9390d47c326494cb0b95343d9752724ecad96b15e4bc9390d53c06b302599b32b65ec278398ab1422346119e0e63f8cd2be9f87b24e2bc86a6e15627a47c1fd252724648688716624cbf996538869162b623e4bc6793d24e544999962bc8a87f28c25e58ca929a4e4a295152423e4dc47d6321e4a426e59a4e292af84fd510e62a46697b2be24d0d28a21a24e5996e23e4349d9892f62f6598cf10e4dc92b064cccb15ea585349727c304554b393f32c2cc27cb713928c5cc5989f544bd84fad61dc35a3e1fc53d27049c830c12cd1f12e51cabb0629a49cb9a9214b2dc608aca4e60cb88d532628d2508f9465388f90f10e2bc5394724c3349e93b2ceb19190c11192a2245452723345785997228c2dcd50b31c45148d1195b45145191947c2e46a95228a2ce8c8449aad384ec1dd4f204a298e2a229d290b349d3336c4348f9b731e514399712ce31c8c89d8c72329b8118528bd1cc2a4b30ab4a4a28b91aa0f65195b2962bc9d89f24e4e5330cb24cbf0659252ae29c678e915e2e453c92849a92384a8a5e56c6c94724e2fc9b8ad13ea58b326c1cc2be5497b1c22be9399319e27c578b70a512a749472a225c5c94d093a6e2bc5ba9e4ec5ccdb252999450cb43c6a893a1a4bc49c9b96717ea489b48406394659ccb32e2345b849c5b95b434578b915653c9496f2ce36d73093946514568a090d31c0bcb70a31ac60858cc732c28cd39291824f4a286b36c5ad490db051ad62350d2be2dc5cd451922d4a48a68f88f8868ad9469c94e2b64f46d96713952463087a1a545830b70a72be518c74940e11cd6b306234d197324a29d3710d12124eb995132e4f46da5e9d89b1262ccbb))))
(br 148
(br 146
(k 9 25 0x23e639f631cfb2dc2f52f0fe276c185b99655c878678bf29a23e638831568984e4b717e43cbd8cd4cc27a899361593ecb7a8622659c624af97b25e7d93151c44c50c4ed1319a454ab97b17616e5185317e6393e2f64ece328e2f4af9371131769d8899c62b487aba62c418af19a2d4a19333843ec9baa22f63ec65818c9743d4b05ed4f1364dcb9870a965449892f574999431c65983d810e89a7662cc998314e47c87aba2a26587da6e1b2a584b1761564187096638c8b09cb0228c5d9451962e88f93b07350c5992f21e1c6a582dd3b0fe1ec830658e6c5840a66102668af08f1667087188314b286898b326c26c9da8e2be26c8f8e12862cc4594b12c2e82dccb2f643c16e89936136518aca6e2f6a1851a3e0b726d4709d4ed673442fea582cd7d3eca39431372be1cca79434cc6bc4cc5d2f687a7e2722869d98f09f2dc26d472ae4fc4194b16653c5352f17e16e8f84d94332c554d108d19a71846a1e15f15f624b79592f2a38a3a86594545550d52862f4669315c44c451d5f29e624a6a1e147694c79bb1665e4be83919a9c8545555ed134341423541c4146a7a8657c7513e2a23992f4cc9f9b30ce2ec1fc5d8c117a878978a362c1cccb10617643caa97136659cae87347c196a8b3e15e5544f91f2a22f4fb09999753c9e9471c66241d5432ba26643d7b10f4fc338fb039a1ec586694327c2863a94f1c643c8a95e29e50d2f10621e4fc3598d2fe28c538e31065c47d9436cc47cbb2dc50c5d89f38e25c5799f28a57450caa8fe3ecab90e0aa8b63ec9987113a6bc8a8bd2dc2d4bb14351cab93f0b74bd3b0a79512aa66c7da965ecb393928e5c4af8a332660c4194326cdb)
(br 151
(k 8 23 0x35458ccb1511cc4486526e6545a8630ce2f6a29b69e94e23e8682d53b224c793f17b286658a198e0be32cad13d4dcbb01d4cb0db47c568c70d6a18af24c36c28a6da8619c4499526e154328b523c4ec242a994e23c638a912632c9f95614536d3910d26c17362c6d94125a655432ba2ac4d9392cc4fc9b8b31928a874d1f0c94c4679510ce26c5593926e4fc5a8d952c16a6593d1aa62cca92d1c25ec5d8a32a65b50f053cd5434b79590d655ca99a92fa4f4a895d22a5154726614729e6954529a5644c53f07536c5bc57a7a28c39899a4e2a6304bb13d594296a28db1465c49e9921a217aaf8b31b651c9baba1661826d93727e2bd391391532d4a912d17632ca593f2ba674534c91412642e8a391228e228b88aa4e50d06486da725c8e111a274608c8912172688a3ae225c6788727e29c6585485c8ea4d8a384d96e5689d94f21a21c3a97a36e57cbb3541022a4ca97629e60889484fb)
(br 156
(k 9 31 0x28a14227c568a72be564a38bf2266883a81ec1d95d114fb1c25645941ec6d2dc5f8931432cc5b4709566385545695931ccb09f0933ed3f063aaa27c31d452ec2b4490a11c23c8a989922c574a98a19762262ec9b88927a6097a1a23ec5d8515132ae50c9b8750c13ed530d11fc2ecab1364fc1fccb1121e4458aa03254531cac8bb5b4bc99d30a1e4a88b727e4dc4492d0aab88708599a2328344509f64ec4d9471162b45980d0b74b44c8ab1672f45d9712bc1d4345550aa668344a111a644a088906a114ac84499a868508638aea7643c9b9332a61c46d17627c9395113b3844599d0fe11a688650d1142598689361825e85e9961f65597128e5185d8c90c11a20a35542a88f9822bc7d933284969472e23a850d552e24345d8cd0d43284d9435141d48f97a0ea3c9b62ba5482ca6885bae216ea994110d5644ed4728a1fca88933ecb68e11362cc3ed6317a0d131c26c499462dc658a78ad1425944388f2aa27ca295919a33cd296f28e5cd3b0569a2c48689820fe2e2a39521892dd530679632de32ca11662f4548ad1825582f553385130fb2c69f82f4af15238ca893f2bea58bb16736d1506d0bb0411b4a29550eae0853704db28627c539822e414d0d116184890c17441d5b10ae93728a50cac882d08b686d5442a45d0a960414e3044989b26e44c9686093e5c8aa06d3042915d1f421a518f218e44c8d0549062346587d11e29c1494f30251436d51324182899512f47041b4a90252e45e8b22b431ce10c128647cb398528a5949690d0f2544288ad5c4264aa89327e2b48a90d6442a4aa94d28e51464807a299524dc4484513619464aba1f46b4b90921843c92d3226044590d15abc88f82d96e1ec2e9471261527093713610e24cc707b33c2e47d08719436ca70891524f89d97e1f61f4c90e3152458434fb16e26c26ca31824685490f08b2254b0c71d4226548e31721f4af1132f42a4cb344d5)
(br 138
(k 6 26 0x1822bc61d552ce16d3b16729e609930d657cb99630649469b89bb1e6cc1ed8328e52c598d39471064d8a39261671ed8b0e32762ce51aa6262434a9956898648ad26e33c9d88332c9f8db)
(br 161
(br 106
(k 8 23 0x1a244c44d4b1462a4514db06da8a718bb2da0835153328e2a69385151f13b2eca089dabe26c5351326651d212f67194b28a27438c9f17e1b65386d90624c4849b09732c49cfb2ae1454ecc71711475ed330d12b489aaa2a651cb8a62121176aa9b334254d3711f2622ec4cca2b365c4c895f26e9f851ce10a927c5f8991122b42b53f16d154484a297212627424d471b61ccd10d110e6d4c94b42dc28cb917a2fc28d132ae0fa638cb1512ec44c7195e16e1f6518db2f655c5f8c71960a65789a09f51c9b07d8a69b8548cb03d38c29e9d93f3ec9bae617a265710c733a172469514c42ecb8849ce31524c436c4c53b3ec224bb15544d871265a84f8c90e624c4182aa3e2bca38bf0b728e898649c63f8909311a50d)
(k 9 33 0x5c4aa9812b251c5493d14b25a1a20b936d4f2be242b19771714ec5f8b892138d5514b4f44ca3e0aaa6853d1f036d2147d5530e51cabaa61b652ca992d1410c91420db564bc982908a914d6641550d0c14ec1d4a0a8e10d594b996d6242dc6d8c1166ce8b296f2daa9aaa1211d4418bd13e6c8b1932938a797113e23c19b5554f09d346324468a113228c538bd11e27cd987f2ee6bc639f63a99517e9996714b26616e93a7e23e1b617686a4e4b4b393f2ae364999710af24c650af99262c9996f15e2fca68b7a8e9b82bc5949396e8689387d8ea9086257b2cca58a917a59c6886517e32d131270152a61b4752b432c3643994f05531cfb16615a4d889b4a38c9993f13336c1ec25c6399636d1f0c915a36c44d1f52c1962b51f16e38c598931b659c4d976a285795f3444f9ab2e6594a592d49c4d8719b22a4484bd0e319cb88a719a2fc4ccb31212ec305371272649889bace31c4dd5309f4fca28aa85c97666cb885d9523344b88f17152cb189947c1828f97128a59c989371453ec5c4671324b53b1470c74dca694b1674cc5f8a313647cd09271761769f95a0f659caa94717e2646398b1214eca586744c5c44d9b32be1fc998691524b41752129a5144c8ad0d159c5e856a7e6585184f8c708a1b65d8e224ea68350ce24c3f8508d214638c6d8cd2642eccb434b5))
(br 109
(k 7 19 0x29e58cbc864a829393d3ed555b5732be59c7d97b2c64b4c3aa61214f50f0bb544ab83ed4f2e647cab99614725c4fa66266266544b895f1364f5571423ec8f97f27e2ae1e46599d0d24fc408a15753108796e3ec999550fea28a394f23e4b4534b743438cb986aaaa16e8f8bda4e2ceb194f2e221e8688fa7e29aa393352c4cd3b)
(k 9 27 0xa593d19e2bca889f1264845196317a2aaa7871a6e51452cb3065aaa608cfaa651c0ea2d42dcad2caa78d115d354276a7a1a16e4f95f0d54dca38988dea1a384d095552c2b4bd0b72aa598458608273542d86b3561945a8530fe26ca308692623c4c93727a5744855514b38c1eca32ca2b4a8b1617a2d4264c71522be908c92a226e869631462beaa9961a2296718689461469d8ad13b5145e8b698e2cd5344c2426a94b0b75744f93709f2f4a785b95a26e53d3b0cb2ccb295605499626c7095f1662ad632a69f866868a6244c3453b15652c9f9812a69989f93116343c1a28f86493132c5e8b1a4e316aa89b10d2bc6788f94127d4b0cb13622cc58b706596e9395915ea784f8ad2ac2d5471530c92cd3713723e51859a662ba242242558a9304514bd21a33c59c908bd28a6586395a16e1163f85b982a985b86b0b6166608639c618e4592d33a4cc418a31966885ec8d1722649e8ad2962a4688a2aa6434c90832aa27ca2aca57d4723e53cb99a13025045589bb0a48427cc70c758c878cb0ea10e384ad0e1152aa8908c7196514c91415b46653115d1471a4878bd07d2e43a9550f2154449411922650d01396e5e4b397b2aa1264590f192a99aa8988f84faa622c579372e631cbb15116a0750fe608b511a26d210ca52c30e5a93d2ce4b4a2959192384d11132a6564908e111454c6145a96e5e864a6e18ea38708ad4fc30499059c8f8ea5144e89b2dd6505ba9e604a393715a5185a8c1132324cb02a98232c1d4d10ca1142d4b30b52f4a389915a938608bb14632cbc8ad1a24c4a888f96557c3047528e3849f9271124dd5d05aa8e504a786527e4dd0d0939a227444cad17622628d5d14b4dc2e44f8e168444cc7147264398e31474fc4dc438b932458c398960c72828990d20c22c63aa61a2634a38a327e4984b8c74ccd53ed4d)))))))
(br 151
(br 125
(k 9 32 0xa085d8a31561925589d254c9875206384c78db2b2a78468ca2a42759516a10e2d4891454b412e6584b9461fc3d8b732a1d4ba88f2942da1c43d9511d25d48d14a1fc324a9171384294891512d430475159524774843389128e3543a43769695729e52cb995f4349893612d564ae8c12fa534af8e13121d4a49312a2688a096d352624bc9715945b53927a2b44346d9432f6504968bd2921b612e4349895129256cb9a862e655a8e2ea9086845aaf657c60db712a25c5585c8be2bcbb0a32b410d3f1412fa1aa3329694d1565d8be9b669c4850d0bb324cb8d115a1769c8a1b3629ec988695e3065755f051a1a2ad3127e0bd43457c529650e23a456976b993b40c17a66d031529e82ad0315a51c51d6d2a2306ad87b296c583183196e23d6f05797d40c1d4db2761dc5ccab29656c5cd3f2de32c530c914d4e4384ad4cc14623c968e127a26c438990ca12c5595915a1465b8a55d45488112e2ec6c85d96a274345952cd2705f0c936c6a96529a1225e86490e122544649a24ec574a3059aa636c54a660912cd410b895a96821c64966bf8514b79b61b651a721392347095927629c9e8658971529983f946a48166468a94e4708bd2a64f4bf8e62a62cc2a40ccbd524388b72ec1767085d96e1c43f8971a24b45a97515290a3e17a1aa151244bd19a32d711a936c51cb9997196a189f8b738426cb324221a1aa544d4a062a25e8af13f10357c199b73766a43995b21a32c5794a51c57cb709b2ccbb0cda064fca3a7a2062a25e840afe262c68708ba2baa38b72b525)
(br 129
(k 9 34 0x4942be9095919a1d4a89652d6344478910ac8bd2ec668c118e2b4dd8d111e1a23d89fad652d250af4ec26cdb2a6a1890ada0a6976a1a7a6a42ec319b32761eca996b1b62b259a4e14d26c6395d075484a8a8e09394aa19532ae17690951296988908ee15a54c4850d29c1734850d122514c196535254429d3115a4f56305da7a49498a2a24e50539051d2d4342ad273564941f57328626ca8881132488670c2182c489d1b23446689298e16aa584351527a4c4a58ea1392ac258c72825c85d5414b48f04d956c582d54724a1cc3d99e29c1aa9294d1d24c4ad028a2a498478a8956494afa7624e4c4929b614a24a6a8a115a4c43d892915126204488cd18e7493b1825d828c9b0a68932a2284a090d26c469590d528c3d8c12ec98a422a2146534bb0bb3a4a089915658c49d3929617a0751514d2b4b304789b4f435521121514a59c2a78529311324b47095128a3040e62e4a31325387f24e354569920ea176648d51366cc5687d1522f41752d0c9434176b8a4a176284708c915e5d4a894a1d29e9312922bea0864ac622a385390569aa174608c91525b44546b0ab26452864a822e57d01ad252ecab8a91c25d4a994b2da4e4c6963192ac86a84dafe28c988c918e6dcd486b0f64ec324a70ac8ee6086ab3609b2ed631a223d2112109966c5283da9615d5c50d12d31c1568aa826ac6484349b09e5d8a7ab2a3831ca5376384b68d127a5f4bd94719253c4953b53537)
(br 109
(k 9 29 0x1394f4b88bd33e17c5b9412c63423629e8a9a1a2842cd712825445a945242a78a785399f2de544609954648a90f4c428a53d3d4cc5349b12735452cbf98b1634549692124e224cb94929e12c5193d32c43c9e9a728a54c4692714f4353b08c93d14e1c4869272a22dc35aa65d829e2645191a31c3547311e4b42a45f18b545530548a62a2399334ec6cd7f14f34a654398a9ae2634bf88a9225bcbaa3213b28c670a31514cd3905f0e63f8999532dc16a538a296632c514b72fea5a3e32616699a4a266a384352d594b9344b78530be1ac2285b2f2695190e22344c88699a1a24e848982232a98464ae9364ec9e98e1514646850d2cc2328699629c2845389311a31cbb18b176176a7a3e0b88b95346088d1d465a421761a223ca31963044c85d98e52cd3a4a0fe1825da8a0755c4a899d2f25b4c88c1262164689972822c62244e9452a22ec910bb47c1fca73541d4b295d12153cb69512ea28e968ba98d10d5942ccb91655bcac8c7464534969515e42445395f27632c4846aa1a9884c84eb4a5349f8cb4f416686a4e29a5454532543)
(k 9 25 0x1229291919e31c53c7321e21ea5855a720a2b18399921925c84e51921e5eca5aa62929392117b0218bd9634dd730a60d6db85eab62d64f4639395241cd2521e3b8b724e2e628ccba8614947d0d17b2422f8ac86b18c578af8bc9512ca4e4a291527aa98a9a92242d08bda1a538a4a7e5d89b17123e0b3244a686323e868bd26e0772447310d18f514bda1e2e615259a92494484549362d45ba1a1aac58bdb6e5bc2ca5ea8a27ed1825cbd344176309260c62eca30872326484943b27e568b9a6e13662c5ec9394518c528751272b464873366cb828d191a2514548a116e14a878ad17f17c434a097349cb30d51226ac51941192a785e95b262684a697b1525053d092a324f4908b70811a32945e8c3a7a879411aa17660d6b1211654954f0873445c4a695a63a86152434af9492a29c80bd50c292878ab5cc612a229a5b92d0b745492b8207b50d2717b2b4a78b18bb24e534574bd3465f456a7a2e667850c68a1e4b4438750bb49c4c5391126d4568ad8ad69c43493a4a4f431d1f1632869b84dc488871dc3593d23e50cc9077544a3028db71dc530988e69fa761aa0a943cad95f36653c3b85ba4a1568c92e5ec288c70a94ec21e6399a27e46563171356a58a4a7249c90a6665947))))
(br 157
(br 112
(k 9 35 0xa3853418ea9a8a2be4f8773265ad1f15e574bb15a55c9c85da5a55414731c4f8a730a559ab30633ca294312113e3b97b15a555250a9a42b18898b8aba1ec5395519258d150b71521cd6712125434e18e2ac9ea421928a85ea725f45684fa4a57c4845a99e1256d4bf44c538af28c3544792d16a4548f94d2ce5541d23d827d5f1ecbf16a6dcb38cf1222f42b89d28c508470c74546494d23e5d89e8ab1b428c3a95519259d750c7242a98af0ab26456a6e14d2ac484c727a2aaa78a719a324112a197633c4dcad14f1d29ca0620643caa8832724f474831cd491a8f95313751cbea9224a48487874aa61ac5685591e242548a115347c47d452aa28e54caea7a226b389094e5243350322c40d3f012aae9652a24e4648b527a534a30a331c8a9252de4dc4e89715a33d131425548f9a20ee47cb993915a284aa95b10654c286ac91f24a5d4d98ad27251d4912a1765e88f91624a534d796f5f49f8d111e938aa8d52424b425d251d269c4e85f15e49c8793f2a6524a28bf23e998a693d27e64cae95528e55c899211212dc2a4c9272242a1827c4aa42418ae9214b466853c9095613eaf93f40c2064f9461921d29095e24247c898733442d4cf14517a4cc4c8a116a2dc6a8cf106244a394927e4e4aa8cd494fb0c727e2dc524a9a724f44e58922a28c31d252ae2aeae8af05ba264e52d11f49c2a4fb0c729a9b8b58c750c4b4518af1650ee928a12923eca192712723c2ce5b8d52a68f85ba7e26e539a214a51cb595715a4fc1ec55a2681854963060aea6493f17e2d4558ae93e16a968650c15145d8a7851a2626ea291f2e21d4c892d35427c29cbb106234a68af18e34525484e3)
(br 147
(k 9 31 0x17e2b4a59832c65e5372f648456d6b2726bca688314d5242ec868a517a5d44c8d399668c40c4f11ea185689bac65344195615a9e8b73424f86aa922f45c88704e23c4b93d15a3463b88316e64c2f44f1163445598347c56c9b88f30627c5595e1030be5249cabebe8b199e0d51522f49e8e916e0c6658573062b4af8771065dade24a5f53f0534651128f93954c0bb50c9c8469462945e925116264634b715660c28c299a28f8519961069f83b9924f4819472c65f4579b60cb354a9a6621a2745589c91e6bc554af27a2f29b94d04f8bd2ac57ade24a5b8b1a4228e748af9961b614668c6588b26eaea3e1632ad3f065b2e2b5433ec1469b833d5b1595245bd3d0a34945ed3732c2f51f0af23e5bc9093f3eca98b7a862f61dd335cc4945449c90335440c9297515a529472fa143272d795e2dc35521081a864e4c90bf2425046309715e2048188311a2dca39a223e176a1aa62721aa3254328e4956f0a30aa9412fa54c2f03ebb9872de71ccb8558d62a6418770af13cd494712e67c32c578be58cdb1552729f88f8b7aa62a6489bf1216bc25d0d0c61b63b99f26e56c5248f0b795ebd8aaa7e2f68187b534e3)
(br 91
(br 143
(k 9 28 0x3242546a84a94a1aa448a111a29c831531410f64540f98e14d5f13f2f4bb11e2fc688478449aa60c4a9130962ac13847a8a53c5393f0a6434cb04799643c6487618e4f89c82b0a61846c875192274638528d61065d8ab14e5186585da423445e87b21a60c60d0f13e2a6518bf22c2cea295334e998559721892de5cca798e2c6a9853c830ae28c4b89d1126a98d02e2568d131c4b886a28b50a7906af8a697a18e5049e9534cc31cb8a4a146334530a52c69085caa27da9a27c6594b18229cb296b1422e4d79c32622e206c558532ea284b9a1a1d44684fb061769284354d14e9c8ac98369c3054504ea825553d07334428d1506254d4e4991330e65e85ec8317a879b64c46d99b12e20c868a95344e4d13661ec5f8ad182306514435390811ec505212a66a8b88b58f62ec8d0b998e4c8b98d54fc344b589d4542dea099622a2e69f8c70d11ed2509298e5cc654db27e284908bb22ad2845525125564555415ec1ec4e54129aa88a983994d27c909c32de2a65d8ad2c6a1813e6d8d91725149f94d15625cd088313229a9ca823ec68b5e2f6454a0939156a58aa84a8638ea205410c723c554288f62728a8a3324e3)
(k 9 27 0x65c1c6aa89f28e6d8e94353153c9e96728255450c31d0d2bca895f0db4cc38c9f2c614a908ad1213445445cd255344944f97a7d84192122c28692868a2a2f43ed2127a24ab98ab11553c5394615529e928afa42454459962665345189f1aa674869792d65549c92d14f27a32c459412a628c4f9392ba554b994d2ce4b4a1a626489c857a86514a6871a4a68ca88c92be1c69099314d1d24e4ab98558c4857315a15e9e8908af53c28cbd116d78bb1310c92fa594aca7a5c4869ab32a2345c9530cb17350c6a89f112104aa8ad17d4c420d0d1212bc6d97629eab85d94611eb58a1a724cd0f038d254cd3f06052138cbf0568a32622ce718529a23343985305f55c4b4998630be07c2185e4f98703e8f6278868d789f38c5e8929f62a41cc64a420be6387d9160be9995e2f63edc702243b1724f9a70d5324a284f98e13e3993d14d2b407eab89738c338c389e17d9707d8c91aa0d67195e1eca282f0ce13c470e323c5ccaf9561f66584e4a325a32c7193d28222a505672a224abd85350d55422cc90ab0f6998868d59c628c39a420fb3249c94d54c31c6753c4942794f0a650498933242076418518c60ac4c88b17a514658ab15a5f857453d43484989a705e224aa8ad11e5ec9e93313a5146395343d13))
(br 84
(br 196
(k 9 25 0x1314c4fb21e5aca198508321e5297312a21e6586aae229eac88aae24e52d21e5bca58af8719aa43c65aae2e2b588714f262a98649a25651310d2f413a4093210f1462e4bea6256865a7a192608869153a45043ed152262b4b5181282ae814a648d528e43caea262ec5a93d13a5f4ac8db5345e4344538cb354da8bd19233aa094d1474f440c9513d3a421e658e92f2d086a93a13a3a4fb10f09f294b517917a204be8fb305210c9346504b88bf19e53cb193f1022d4af94d14d51cd090f2faad80ad4e4c911a3045293d2e22d45c8e929a51d311aa27450d0f2fa4355508a99250c9e95d2e236c4548d143594ba86d8cb564a98e921e48428d4d08f1223449f87710e2b62fcb594625c4f46597b106a189f11627a434ab083274574659f62e424471976282748db0a1946a994a22a5045c8a12425e85297517a4342e965262324568c12043b8ab0dace97b146554538813222e4ba8c72f22f45d50d1d2242b58ad0db282604b893f36a5345e8ad10e31c4ca721c636c658971062ac5e8bb1d264438881594695310732c628243931454534454b28b936a53456a725ecc694114d2f4913551f)
(k 9 28 0x25a51d0d1b62ec2e26a8529d2ae8529f62e22ed1f1132d44b555155524d884e9322265d4caa7a11347c9e8cb1d2608968aaa3e53ca98c127a36d0f14105d9aa8fa2a27a55d651712b4354a990f4cc3548691f266484878678a517e898659822ed311492e254cab95914a34eae90f1964344c52d2064cd39090a6e22a7d9570a34e57d03d9c633c538af09f3a4258ab27a22c5d8b588f976658b517115d485570a0a3e32d150cb1062ed9311f244192659b60c944d0f12d40c2d66a91f2b450490865a7a9988788995a4f54d0578bb19290ae617e27a719a351d7b086ae621aa489f1392944a96331c5654914234431cc90bd4f40edaf0a3634a68528d527c5ec52a1eae86a85d946a98294b8aba9688795a0f64b94710d4c451cfb2ce1a24dc648518c62b4a39312de59c438519f64f44b89f2a627457a2628228e6a9312b258caba0615e10651c648bd3622fc7485d182106a690d1c65d85346113a4a89b9851aa6584a91212a9e84a8835d41aa51c4b89f15e878c944c204a384fa9a27a9693140c12a649f61125045353d2d5210a79a75746156f32a5d4b293d12e5549c89116a58cab92d28e4c4578fb36d43))
(br 70
(k 9 29 0x23e1b52aacb95b23e31c2250d28e6a8909922ea192819532923a5a11712643556f05da3e23e90983122514a38e95341468197a12240c4f8bb11f5245e94d1032b428cd111e9b8d394509d434b789728e23e9c9632ae484db14f4c443565036cc721a54c689210a617c5f9831d223c5e85194e0ed1f12e4c5730a528e13e26e64a427d851c4fa064dcb78912ca5545687da725788f840906878b289e88f98e4dc31d0f0d14c4a30f625c68cbf1f651420d6f44c5643ed430c12ec274a39792ea4c4be9572266a86aa720c732565089946878ae9a24fc2fc2bcd54344c8a28a31823242e90d0ce1c44c9a91214c49e87daae6d8489132b45249c9313a4354c894927a2ed0311f4cc514b29332265d45753914e4f4be90d26e4fc819571d24c55503da8e2bc5d8a515b1762f49989714e51889b521823a851af21465c58904cc9d564910e9184a593115918e515390344a32956531a1462ecd39452faaa8518fb13e17e5d8b99b61d42ec9128a09164c7729e1b6c68c689d29e4dc7da061f62e5310db2066884cd731a29c9aa1376842287114a634bc95a92abe2b611ea697512e51c87a92484688a117a324ba96521e21e9895b50c1aa51a0621a4586a95e1467d89895a29a8984854321e9e898a66292aa85d8538bf1724fcd50d543c998fb2262b4a9a720af44c8f8fb364484a693f21e36cb790d1aa59557121226254aa9d233447c869491b64c8a686a92150d455445ac2ec7d89f14e20c3db2623cab8ad0db2ba4c4a48a8a1a254a31d260c47d5315918e8986d8bb5ec28421cbd1822ec9b8a711e818434fb12a2fc5d94527a5ac5e93f2065ecc90bb38d15)
(k 9 35 0xaf2ec898750c95c4a7886a1e3a49e86497150432d4d4842425da0655448822664a4229c4896f21e4186494f21a554e306d0be27c418911aa554fb0e91f623c484cb1214dc484d518d38c31d132aa2fc5d040d2144d471320fb565390a717e2bc5c89f29a32c898d110f09e9466589e97640c578991c6648fb4b45cc5f93d21e344718fb0c931c50848a064945a864a8298828d0d14f494608cb10e2bc9893d38651431d6f1c66d82bd713221575c42ae3ed0d34eaa9472ea928a6a6e25ab786ccb5a5a204a3a261029e85292517654c8694d0baa28668ab97eac85694228e6085d8e314636c3a8cb1724f47da42075355630d12a621aaca7218e29a25ab294a4e4b19214c4171434898c12b21827196327a2c648a065bc658969f62429b9392aaa08a78344af12e3044793d28a5bc5f8fb44cc905697524227ca50da20c9e890a82324484acaa61c64c8528d5132554434c936c4344ba268f84844794a1aa658c90da15328c9e92128a354d1132878868869766a8cb27a58caf88319a364508a19722fd1f10f4cc5356528a5d4ab86591f3a41968693d0a528c508ea1b64c88f9f610f32d1315a14d34539087a1a4e47d9574fc434a7a06086a8690a8e14d1b68f93d32440c4855929a2653713d0a5435311450cd4349b931555511c447c4c8bb2722fc569371a240d15))))))
(br 160
(br 137
(br 129
(k 8 27 0x1372720f6a18b921a54c639472ae46454c4e95f2ae53c6390d5ac1ece308c8d6678bf071a324594f26e5cd4d33a564ab8fb10220ca995f28e1069e9212ca254869561464d9450aaa4e58cae9a71754dcaf8ae93654cb390d07b50c5ad5727219e998939553ec1fd453541475acb3a728a857d330bf55ca295d22a54c4cd4327aad8534c14c42c64f9551362a6c28a3a865cc066c7a662d6b38ab90615ead89b8fb2ca364669332b649d5f0834c457c671270cea79d231e4f54b054943354b38892b62ceda86b2ba4f49886a8a92e45649b143204644e109387e204993521aa74850d7127d2d)
(k 9 28 0x4dc454544ab2b6286968969125cc71aa626e5f98d29613e2725b89147c3389690623e9e8a994358caa931266a995b33e1dcaa8aea6e38448896a2a38cb98c930e4f4a29572c62862aec4a6226c4dd1926611620c598a90ee2864cc5cc653ec648ada3258c4645b1194c43848f9191062a44c88b38c33c4592622a47ccb13914d4b4aa936b398e17f2c65148a96d2f63547496728625a7d95554d4f0e916e3255f063a8a22a9b8e32a63547d88aa625549e94b51c22c3563f8c28a928c2648b09f3ec4d9c33622d46c9331ab2863645a91558c4097b2f43388a92220caa8c90bd52c658e349c27cbd8b30a533c2e4d50d52fc25cb50e30a924e25c890d520c6c96e14d1c26385b93e3544b8ea0b72e64195609ea869383ed5309f4dc5f8e32b2ae8af16a1c24b84fa9a17ea2840956156554d50ab2a4c10a196e2a45a8e917d174c68d528a5e8c989709738c308b5b760e6d585b1722d6458c09f61f69384e9aa12a548518fb2943525ba5a514c90d51162ac5ad571d220c2d6aea8aa382dc593522948c94532d211390c38c7684555210d558c5a9455ac28d7b17b26c50c8314d3ec31d5b1512443249c99652cb28718bf2969885e94d2bc6d4579651965455704fa425545b85e9392244d94f2a219c578cb2f652cb29d22a24e44dca8aba594ad94b12e4c8988ae96e8a8659a91312865b8710894e42fc27ca92f63289c8ee19218ce313926c454264d50554e54f13916e74a5a2d6354988fb51d0d))
(br 143
(k 9 31 0x18e1270972a43f8b8a66328c932c1965353d14d2dc9c8731aa4cc8693128a6d89cb3e0db2de1b6658c750c5255f05a9b6908b7a7a2eeb3836cd52725c93f1334dcd489ca96434709122963544cd391dc2545293318532cb393f1225c4d49390cb4348a9454641969992712750cbf15f121554b890d3524e4988179ab0ea18e419270962ecb3949262658e128aa784193310e67c4357724e22d730911494cc4f9560549aa1246a5272e62ba3f91922a4f4355670a1946122b99a95442eccd36c354a895622c12727cdb13308653cb88690bb1745111624c5346a8bb11651841af62f44c8ab1c21d46496e1aaa5aa62aa2ec6493126e49c1272dc36cd52fe2fee386b175384d382ecd52ac5fc9911652d5314b13e4dcb595524e1ec45b06a6810ebf9755aca299524ed99b71961aa2a65354f0d55dccb97b1961fca8937232b882a4a589f535330d52ee60c4193717653c7313f2e65ad3906aaee32a5d86d0fe164479b619ca485d93e31c1b26092a5d48703f2dc2f64392226631a4cd6b1d47084856b08736c6390d26e69cae983266aa832493aaaa783a85d992db89e8b724e3549993221a36d3905756b6cc6d90d29a2d44cd772aa146a7ae22722ec4c9332ea16ca98ac8d6554939956ac4e54b06da9a24eae86da4213c3a90d12e65a86718a78a331a52ce91332ba54ca5ab60a332667cdb34e4847094927e192bb8a89964dc4189c94d4cc5349c93e296938a59275fc29e9c9272ee32d5507126ebd83fab612e304534b714f2a42dcb32aaa98af86a97a2045c8910e24fc638cb2f65244fca92ec1512ec5b893614b98c6b125d4cb92714953c9e9393a4fb)
(br 134
(k 7 27 0x4e428caf29e2d64e4a79511161dcbdabe2ac678749392642869c8ce23c6aa86654a295130658cbd9730bd36a654d7a425acd48770af38c558cf51c50d570d545420c5eaa608a97a2745c8cd17e5645288132a254bda3235457d434dd031213ec1854dca512a654bf9632aa5945a8db1f63549fa9a52c29a81a62272658b7)
(br 147
(k 9 34 0x1f65b8e329251c818909362cc26caf26ea18d0b1e1c66d95f27233c9f8a1b061c6a99a91434642065d89b10651c8c93930650c5b95319e74851d432fc38c5b9390a1aba6d8a1a0657cba93f5942ec3543a4a1a06484fb19e2f42ed37232b98b99632a620636d5f27e50d4f1491194e4a99562e626e2fc71aea9994b1195ac0eaba8b1a72464b58a49771b65949ca864cc6794b32c50cbaa621f61f674853d472ba54cbfa862866595f27e52cd48a79534e4b5a5a34e40ca78bf2ee3a44c8cf2be4cc6d94b14b2f46597d16f5ac558b5a6e5253d0bb0e926ca18b72d61724188c9391d24dcb316b286998bbafe16f27aa194f32c34eb793765ca58122a785f2fe574db0db484a48a990622ca58bb2662868185ecd52bc4dd391374fce3053d6363453d432de3321acbe96326e2beaeaf629ee18bda7e52c2bc609b22869986d96e18222423cbd1b22aa748cb1b619655a421b638c9e9a92aa3844ca927da9a1c63ed15)
(k 9 31 0x5d85eab2a1aaa9b9f62aa718aa8c1324c4838caea6eab881a8e1554dc9b060a6eb58aaafa2aa0b264ada1b238c5f96a2ac1463043d9471162fcb587197681a9e17e3a52d14f5340a3982295431763a42f54d16b17663c4dac62ac67a065fc254c94f45b87d9a92ce2d4a49370fb19254c3b963554678bf15529a598c788138c4f471af629a50c5f97b2ee4dd7113751c3ec9ea5a2ac33ce94cc0c92954336c12a6489b29e2d45e8439c62ec749961c6a28555573125fc5b94929e5ad3f4844fd312722645341226098d19e2e45d8c728e28d3912a4f459c40d39059a72b59951392ec29a5d4e315ea18a6a7a9b86150313731a33cc79832ee57c9eaba45440d570e351c57c615392da4f4b78ab292ad841a9e3d840cc14c426e454a789b2ea20d032f6524305211035ac8f0995144c4db14d59419a608b1a8657c9f94720636cb896d4cc40c6cca2a6e5344d9310a54e49e9653a44846154332c5146596e8c838cbb85487097623c4d8a195e10e658e94dc45881afa1c6a28ab0cb206ab9331435352117764451d2d081a425e838d2154c6d8286384af9671d2544a29761dc6788b40c5586712220c6594953c4dd3f2da56c9c8fb2626a94b)))))
(br 137
(br 144
(k 8 19 0x27c5e93eb59711c21aa63835a0615e608358b22fc5ac6092613e718384638a9354354bd22c26d590b917e4184641d5735345f8c5ae2574575791275645346a9712ae8686aa8a266a787495928a9b84c4c14f449c49cc12e22a4998939aa4dc7493128ad595628a878534c72be18eb79370bd5c4ac84d9aa54c4f5031061365f89e9260f6c5863982a18928c71c624c1d53d09f70c4949e8c66acc984f13d0ac3546390d22ca2855a662a41566388b20c355312dc3045b93d04b8d622ca320620cc9)
(k 9 39 0x3198e1c223209126c5f9c2232b589b232ae9c32eaa18319061224584f19a286b798e57cab951494aa9151591c29e89eb162baa284655d38c5145eb062861986389f3067d863aa616e38ca18bf01b26d310a31ec50c7d8a8a729b89ea960a34c47192a2622f4a915d24c28635a661722ce43c5e9591c24d94314d57456d632a22d657436a3226240856ade0c72de1dc9b2e218c8c87b20c26c9d10f24a4c4e30ada32458b595b2ae5749ca8a2d649858cab9514c4a2b1615a4c4608d54dc28a9291552c2a46397d26e5bcb694319e7d89c88a8cf4c553064a624953d05b9f6262498c717268c515af1c6999a22ca4542de464c598e27ca697d4946254513757c4e5630c75b44dd512962a44e5530b74c4534952665581a2519a331e22c4e9a12fa3844a9592de2866c8689aa2ea5e4ac8833046f553574719c31224cc5a95522a4c52714d2be2ac4797d34259457c57c718b52de2bc4ba9a1526794b1655b43187195629a244af8ea33e33e6a86ab8654d2713915255c638c21273258d1b214aa8a6224e66cb585b9f6a1859c2a4d116a53c4495d355150a52b65ac5a95d2e2514678ab2044e45454d2f4aa89c94d1aaac8a886898d179355312ea2eabe9550d24e45457113a3a2274a69a12e2ac8274b70b75c54509b1a21a2578bf3163ed434942dc3253928608a5e96313a508b88b9aa22ac9c8d5126454e90bd16a2a4498ab1b2274a285f5252846382c8cf18e8a8e319a2fc6a8c9264544409952e29ba1a2da4dc5e95b2be58cb58b29195148695d00f3245f474a4e4f44c4b88811926089bab22ba708514fb296ab85e833c6394a5954d0cf49c5d56d0bd18e4dc4ca7a2ca748c10a52ca5453312717a31c5496d434265454e4384a89452aa57c9e95919e23474a2a24e15e8c9372be3ed431892662727194535503))
(br 129
(k 9 27 0x524464265451192bc5c4d532a376b18c116a554ba9330479a30a65ccd52b2325214dc5fc385391423045a9552ea9e883090a6e1ec519c608f4653131255cb58718e118e2e44ca3253c868a685191e3349b03aa1a6a8afa7a27c2b41769095e464649c69696d2b22323465788cabe6ecb98332a612cdf9c70af56cb69b34dc2d690ac621aa895708c8b294a6398d2ae354aca7227225a8c9732aa2f43faee0af38c5951926e9988c921336334608b917632474a62a18cf08c9c69f81f4bd0bd1a22bca7a5a544608c92aa5949895931220cb595745455c6a85ea1a50cfb04d84a96514a478a3192a689e95e4343f9af3462aa999730fb2f64b46888b2e657c6d84796326c90857aaa2722728689e15e2f8558fe6a86d85e8cd26c7d8b91c2a18a18708ad182578bd0b619c5197621a354e914311ea985fce31d29f8a18a19364f82f4af2fa304748b90e321a6a8be8fe15eaf871aa636423d9f1f64fc2ec7d93ead85594d33c2ac1b50d5ad27)
(k 9 36 0x2bca79332ba21abd8a1ad607526d21182232bf973286b29592f2554bd8cd176574c495f2a249c3557f386928772fa5141d58b01d45c955312575993161dcbe9452be60ca689f17610d2559c63cb7ac626649857a7a15e62c6b14354c1761831215557f2e4ca92d2a667c27d6f2fa2acafa4e4195736c9f94b2b62fc9b829a90a8618f4cc5ad9f09f62c5ad7b0a52fcbf96f05f4fcaea4a26e50d530d522c67cbb2b652c4dca69430a1a6e5f93927eb184c9492424d89b8a886da866bd2514d4b44896330654c5d88b2d6624b689b2b63854f21a1c20894344a8db3544e8609322842d4a50c128c6c82f9a216a3449b15a24236cb90c1334354908909c25d86d8bb2665ec3c8b72422b4448a10d52a4668d9095304318254c115a2a49914b384354a98b713618cd12bc28c2dd211b6344c90bf85f52c9ca7e24252cad8a19524fcbf49c28c578a52b64cc968989210a34b44786498225a5788d50c50c595194e42ec5a8b924236c9b0bb1824845495727e53c4589b384318a88af27a4c94b0688c1384a88a52ba1c29084f9aa18e9f8668b54341ecdb0db52d250929a2125534c72b50f38c344295992de5f46489e97a3646089d2922440675346dac6558689aa1a2a88b1a620ee27c50d7f11e2f4a794611627a519c20b70c116e5188b0f62f429a9a3a4969552fe68c92b1652c352c1ab60479462850d1a25542fae61161dcbb0a1a4a9b823c5b8d10ab28c1f85b85f36c5da4e27cb88c738cab8931270e327caf94525a2b4524d115299892ace152a985cd271769f84193f33cfb0bd9372a67d82e6519f69293f3265acab8e117e24d15)))))))))
(br 112
(br 145
(br 174
(br 106
(k 9 27 0x43c20cbb0cf31443cb71ae0f62ed4912a18e9f89f9560c56747d887a5a34c678ab27eb7892a5e1766087f05f82c8c52acd598e112968ad0a91125d8239020d319e95916292a585484795622c5f9070fe308678bf29252c5b859182136548ad102ab8308f62929382753b1ae26ca692a1a6a98549f63485549511e29521226c887f19e1c654854a0e2642a4c12c222406490ac612b2f25b93a17ea482a4c14fc2a45b9f617e2b4d10d11522569096b2725d8674d12c25bc6994920e3054d1912c21fc699552862ec6897930223c2ec484bf0bb23c3f83f95613b2fc6ba8e1365b84ec4711e678969896651313f524c724c4bcb794515a43c5f88b0f655cc08b593b13752438caaaf21ae83a422aea98aba7e27e43c5f8633443ec549214b43445489d3063ec3f8992ae678978cf242628674c58a71361eca48ce314aa8899061d456c33d372be4bcc197614e4e52d07b1132acd70ab41c2fd0f0bb0f622ca28bf2922ac53939242498366238953145ad9d15229c4198b17b28c6983e92619e6756709d5552b31c770671762b49b93f0f624cb387f22627e2ecd70ab41c0a7224c70a7146c897e0c624c9783e8fe2a45d9a60bb4bc5b9f61475245493918e35c7d85487b2ec5b91e0ea31c28a9b967082634958fb18e4bcbb0671fc8983695a0f25f9070c70ea2b4958a9af612c5d94534c0b631c3f8066bac21762545b92f3442245d85904997e518d718e1125484b0fa24a538c543cbd0bb07720e558831a20cf3152b17a19e23c258c50f61b4ab8950fe2f4fb0bb3049f84fcaf9370f65d9ae0c52ac5d8fb11628c9b0bb25e23c679072b503)
(br 151
(k 8 23 0x9284e8d71dc494609632cc7726418231c770c7494ab1a2166314a521e1255248a90f2a45bc4946d982344478a516c074cd12b56c9590f0ce5e4a1ade624a48d11522747d9420771525995a1b61ae639630c74e4878f631e2926292515262423d6f14a454bb1210a22b4648d117645452810e3b966ab8cf12135c1452533a256c48289f650ca3063a9250c688db242274a9a5a2d64b42cd752de1e4688bb18254c4ad4509563c5291922a698684ac9513129589699f50c8c96e18e12531ca11820d2284950c75145b8c9095314284d10f22950707f08d34c1dd450c20fe93859aa60ea7d88a9521b634c5d88722a484a317b2ea1cc5292128a6d48a9574dc11e69890982166d19ae0fb224608a08ea83892851ac26286b8d325629a6d5071560fe60883b060fea98bb1466397a18228ca98c705998e9b859a562b45148395333c2c26d9f60a15149597617636c6788f1326444dcc7294584a2a2a4b503)
(br 169
(k 8 25 0x1b634c3d92d11940c6155731a554a1a72454a293f1195bc34ce31f619a11e698bb1460be4655f1434fc4e46999e5688992117a35c638db43c1854e424cad43cc094535621eab8cf312504a593722a51d2b38e4b4b7a1e29caa9472ee1fccf8bd2ea58c938b323215636c464b34fc2f82fabe2be7d84e52b33c21e899432c217a52a9a1574fc969c65b836a47aea2de8a95f1152529f8a195b51438d5518a2aa484a695914657d0325660855ca18d136c43cbd2be5144983f84b18b264c7095b02698d70c50db1a64ac63946558a08931a6604ab9450ea678878a90ab57c6896f1c633cad1392ee49cd594b25217aa29412de5b8818930ea2f45b95f30455455d3933507)
(br 160
(k 8 21 0x60aae5f854a7e3142fcb32868996f13b27251c6b8bb2864fd370c517e5e8db1a92aa1564e53b32a9598113f17e2a45e85f0fe29489062a729682c8c533c2645bc718c51aeab84d1b6182ca8454c128a5e92709333c349814641466d8cf18a50c6b8bb3ec5cc9383532259cb099514633c0d45e98255455d3b0cf3ec4b54d0bf06a31c958a324ea196e1390c128c668c91565343f94514a2eca8b1e18e67a060c51f650cc184a97e554c119e6154902ac8f12a54445b1e29424e9d98a192484bf0692dc2fcbd0bf13c4ec5f0bd19eb781d4bd34c33ca90bd0bd154228770ea3147f0c113a6d4279830be5443f8c940d07)
(br 187
(k 8 24 0x9489d156519ab28e2b47da564fc6098f13f5bc6ac469c65e4af84e4a35843048f0f65d41f69f8a491e34423d8f1ae57c2f4ad0fb2dc36caf8c728c31251a1e2924a49d85591225ab09790a51565d97e27e71a4a10f11e35c9faae5ccb696729256cba96b2beca89c94515b0db43c3f89c96e24cc71456ac6b92b32a272544d3173276146508bd4a419c6b8870e65582b48788729622c2f8d30fe469ab38c4e4638b71a6b784a9252961a4b7945073126558451455242f5611456542aa518c5134bf05191e36cfb0ab40d071072de5849492149c4fc9c8a324e56519)
(k 9 32 0x83b5614662c598bb1c644cbf0bd49c63d8109315c9b84790e11e5085194343c6552d20614523cab9f624a35c4ec839152a25ac938d75cc4996d0c74ac494a313a24a718aaaea1794954d0bb12123cfb12b2aa454628a52d628c438b30b31fc4a89d29638c3da2611e2f45d87f4dc294a2a8608f18ec789b1ae21c6d92b08a11e5e9822525d49c83da4a3345d85715215a348c12f217a598a29952e2564948a518a12521145344494cf2fc2ecbc88b19a554494a113a24c24c494bd3053f0e31422cc991550c74dc8a99127e81855c2acad19a31d251924ac5d89d13929217ea198d25217e5252b06395217ec6a7649cc116f12b2fc56af618e15a5fabe0da18e3f97b33c17e6094d4842eca48cd1252fc678c51b631c4e93b43c4ac9ca0617633c33d3b2be1fc2f54d1264ac5249497e1494950f13a272524c108a98e43d432063eca30a92064945594b1c634c8789d0ab3042a4ad0932fc1d4948bf2f44dcc514d255076b48d1291762a4598db27e2543b951206129514819a14e4345211456445149922a28a2aa8a96d25260855ca52525148aaf228a41cd2975534c089d94534250cad9071c66643089913b1d4d499131a5e45f9154942dd29604b784131e4b44c8931926944e99518e4844a99128a4e42c25baae5d455d1529a11555cc10569425d44a9151644ec929215e44e50304998e1526d8d31922dc3f90f05533c92894b028389c84931a264ca96118d494bf1a428a4e8cd4642dc5d8b318252c8a8bf24231c50d2d2264949387194319241c518ab16143c484bf16e4b4349271f69d84851313213a838a32a2286a296329628aa685fabe226878599f66041f69dac211e509262be81881a3210f4e47f1ed89))))))
(br 163
(br 142
(k 8 22 0x35d550a315e9585197e0b736c51a0e12f41d030bd4642f4aa9f628d491b64845b953256102979070c751441d6f12f3ec818af18c12f18dc31b632826c6315e4ac7da6e15e41c3352b21e7185e8af25e1842fc7f2ac1126a8c71566798e5d41e4d50ab18c668c916a16e284d31030a34ad550cf11a2046a87f1a62845a93616e7d895aa20c72bcbd0a30c733cdb0af1121d4a8ade43c26e639c6256484aa8d30a92f47197e18d2a43a4c71c640ca98750c717a6a864a42268958d5455810d72de5b4505192f258c7494d28a54c494e30e359c4955512b40d3f09b0bf31c284a318248426d2d0774ec28c932062566d88b0cf20c28d190cca5e7d86b83b9f64dcbd0fb2dc59d0f06717e718718d52bcbb)
(br 138
(k 8 26 0x2ed2f33a68d0325a4ecb78af142314418af9ae24c9298b19e3163553f092a7e2f4bf16e0bb1a66389331617e9d895296141465031a256c5bace0a312655cc72065045b93f554176478af1a6344aa8cf54c4ec31cbb13b28c2d85eaa620c54ca10e925431d5b29634c4fc9b0a0b56354b092533a20c5b95513652cadaae14668a2626e44cbd92f1a621caa85b50c624a192f2de274949452da6a4aa95336c1d26797709328a6a8831821d23f8a314b2aa5786a97e2b29685b83b9aaa884a5a917e4686a8db19e19ecd841aee16eb78c797e4dc68a4a13631c438d550c26c6b8791a22ec3a5891a617c545034bd2b)
(br 146
(k 8 22 0x958db5dc6093f0bb3445dc8116a156508ae12c3b8508a325a224b193729a12c3b8992a450cc786931a146bc9511a2564b1a920d22849d84b66c0d2bb9f62561529f87533c3ecbd0d717a4ac7189595e56c5f8718af5242bc770719b64ad3b15918958cad95f2ac15e2f4db0e35249b92b1a21dd710bb8bf0ee6392b1a2544a49372deb397d5dcda8ad0be1dcd38d70ab4a45f9452263ecb78a494626c68aae332314579712ae524cf2345e45f8e31f619925a26471b12152308af1a4518c717a344b714927e55c5e87518a5443092b0bd52c698b99764b42f54512b1a6b78524a1344a1856c9595250c6696f31c345374bc2f4b79492aa534528a49160cc259392ce204549630ab17d4ac7d9131c659caa9894fc9b8535491134fc5bd2b18d624a295133c332c78a92a259c31d4d1022b8238c71c619e58d9915e6745b94b5e425e5d92b344d5)
(k 9 31 0x38caf06341c254a917611e528838a928c4dd03095352c4866c5db1e5249f90f2de2fca59d21c654c41d5928428641caf2666948795f312282a893f17e49c898fb1d25b883a7617e41ca58d12a62a2a493321e57c3053f2762922bc4690714643c485531a26247495f50c930939c611a54d7d2a22e2b7937312568c4ac207d97920eb7aae4ec978d30b72ec2969597a0c2c595b12f4dc17a5d8990c2d2868a7225e41ca897b3125dc5dcb9a5654c6fd1933e5543a53f2be56d0351411e8185697a5bc5d8d11bf4bc508cd3022bc3a4a90ab54454d490e926e4bd711794e44c8a0946564a19951891d56d16f1765d4bc9370b7af657d8131e4ccd2a425f4ba88918a1332de63cbea42bc87715f40c2f69092b55c24d0f0934fca5927149282a893b1995143a5895542dd2f16d33c206a28bca7e21e678af3262ec3b8a336a1f4c09672a65f4938a958456d393540a32bc36c7195128a4ccab9275cc9b8fb0a115e6886da76aa98117a4e529050c9d4642bc1a4b516f1dc5e9034bc484e312f5d47d91326e25e9c9511892b62a29ba8a1f625ea29131b64fca1949234674a28a2af2584a189ba325289f9454a412a1548d5541523a42bcab17a304638bb25ea4890a26242948b396e2929f85253f25249c57aaa0e9484a493b15ea184ed072f6a28a28a4a729b9aaa685594d3121521c66a8d11162f46386a90635c224bf18a2642fcaa9d257c6da8669433d450d51d22dd751570c750ca99a524e40c4797529a4a4a30d54e450d2f3521ae4e42b45e97636c548a51a21aaaa8aaa8a4a454d430db5bc24ce309d2dc33d2b3ed2d))))
(br 86
(br 142
(k 9 26 0x5149992725a24c5796f1ecb30b32dc2cd551924dcba8d29aa0d22052130a116448608d51126042ac491762441a4550ca5e84994533c3ec6b83b99e2cc648c119a28a41cd32325545aa0627e34c5b8e327258440955155514244d50752f4950bb24a54835d4512224c5b97512a1fc292929a62a45784a99a16e254e319215e6792d2aa2aa155224bb15e4e4d50958415447192d2923a8c212b54441c5b8fb4ec5151923e49c5552516159c1d52d2660ea9c8a69c62429b88f88faa22a490907256112a2890a6ea98644609661765e95520648474844a322a4939374fc0ea8183a96651496860a422ec6a86517a3245484a0da1541d4d327e2ec6083a99a126549851454943289a0a94fcba95324224a7d90f20e152678a6a5e3a48c88ca7217a9b89ca5a0bd3549286aa0625490b42102a28c2da892945292614225530d7254549030ca2d42ec811275544aca694530a12a9c8931524b5b50599762d4668cf1929f90e20611f2cc771372925f89c9031563547f0b34fc5785199221c5b84a80b9aa2eca905b9aa67859a4a17634c5f88b14924c558cf27e2dc908a12d424c908c938d79)
(br 146
(k 8 28 0xf6408f64387319a2bcb38a914a2841ec8d1364a49f8cf3446b86d18225a2aaa48609c666cc485da7e336285370a14a433c5dace5982eea49665f80f6439a22fc968d52762a4449291364fc8b0cd10f2ec6796e2521ec1ed7144c25ea48d52526245b9a62e210e3554928c2445983daa259c5486136a4fc2a4b707b28c28d292f416a679f611a34c6a8cd16a28c4fc7f17e33c2f48106aa924b52f312558678a290e28c9b8af25a2ac205292763364bc3a86116e5e87d9aa0694a46a9492a45544391216e718698b722d2b)
(br 150
(k 8 24 0xd220433ce90b26a4d28908aa5254d2926a41c8d1152292c696d6544ac3249d2dc2ed77069054624948348cd27440aaa0a193a2dc4529ae28a2854c90a521a4b517455c485432924ac1c9031d2d084e8678e931235c6489117e1754518422c890d719a34c3692919e204908ea1225e8908699813521dc4087526628c67921322a99612ae1a27182bd8d19a7d8a2a56528294753424a5390d31923445e8a519e28a448b697114a308a48ea978294890e316d4849c94b32a47c7515340c1c890a922a5751531a222c5189094e1130c25d9264bc344af04797649c4d8af38c23ea996e1132f4d717e1d2678679f61262aaca8b74fc56c47c931f633d0303097a35cab19b272958b089093a244528992522ac3a99d624d5)
(br 166
(k 8 21 0x6b85da42276a28599c66144585a9521c6d68a511f1564dc949432de2064990f34c12a6496e27e668a28a52c211a6997a0d324c4e89b93b2ec204b727e2bcd10b0a8a2a4688a533c255490ab08138c3f85796e232908228ee1765e84854535c9b9490d741c2ed030399564dc5d95f0731fc7184b0be35cd30b32264dcad8d328a2bca499e26e4a4a90af12150c9f937272126818890ee32452849a3e4a5550a2af2254948908aa17a748d0a922a48d34c3b9452325bcab87310644c7d88715535c524bb09ca92598afa062bc55cb714b2be1129493747c7b54c2f48c9210d155c5850315733c50caf16f4fc50d490af29240d751492a52f1212c22a68993b09317650d4925e16e9f82dcbd2ac1a68fa062865185da6e1765785e9f62061025a8ab35c24452881242688a29212922bccf0b727e20c1d8ab11609c3f8af38c2dc5489d254d5)
(k 9 26 0x2fa54c7d9615dc6a8d12066b4cd8b7aa24fc345b538a3242a468951166c48af8a911a35529153336908a18a9a922aeb79892c24ed7108d1aa9984849483aa721c6838e954c1548d0cd254334a516a2726490e152354ba9612de544be8b31a21aaab8599422aecd8ab8bb4a4344aba3e1c64a4ba9b53165bc519611d23eca990f2c649cc797d2cebb86ba0652c40c54a761a2524818d51522fc4aa721a22a6819436247b12112117e43c9d91f27ea18d10954e45092732a5b8a48459431532ec684bd2925d43b8a4a728f8cf14927238cbe9bf1569b8a49cf1c66a86aa662922f4e297d3127482fc4d8cf0e669a0e0cf54c3f85aa3e7d8718492762249489530454c345394648f97a2544589119230427832a1e24c2cce30b71fc1665b87f1266986989616f124fb0d34e41248d0bb1dc204cd9ae11a5f8a9a321a24e45d87733d2b0d729238c2ccb719e694ab8934fc1aa1265d97516caf83ec811a4599b72a65541ed1920e20e3b92f1a12f420da51a60924bd494842ec57d3919e13a2ec21d9b4bc2eca50cf55c4a8b50691268385d8d712a1dcd50539564fc6b8871265e8c940d45)))))
(br 64
(br 142
(k 8 24 0x1374842a4ba9123b8bd256292c688c92616f4ad5116e2769997e36c818a8aa6292a58aa8c226ea68224bf0bb13481a8a17a9685245ea4a2a48184d903292264639210c255cbc9aa33428c224b72542f21c96a24aba8a88db0675245a895152508a4a5a9782d54b0633544a9852ea3345d8a4a6e5545852d2de4ec498ea28a284a885ba765e4a98aaabe38c8192d454514448625453a4154c1179554284352ea16e5a8950e91828a8ab9251d45c4a69554b42dc5e8cd15534d511512642ec24ca91c6264d547c176a2852507584555212de2a2a992d1aa4ccb38e343c3a40ca5d9121d24b42ea2a1828c8a6a5e1d418549075264495512061821824d9b619a304e30539761764d92f2ae2644a9033553f)
(br 138
(k 8 25 0xb785095715636c4c8bd4fc968cea96a192aa98a99d22f46b84a5533045f8991465dc3d8bba4ab08a997728656c3d94b5e45657516115755454d772b65d45187b1d2b884fd7315555c6795b17a2f2a591a40c4fc5542dd5725a7189d15624a94889abe17e3d8bcade33c4ad434ec28640c4b54b584d512b2062aaa98ab19e2646a8bd4dc49436c5655317e35c9596f50c5594b13f2e21ed3b14216e68860a6e684ca8991aa3a51f0c09732065f4ba92531a4ad5924e4dd1912d0b32f48f8c92ea6345854326e40ccea5e1762aa5b93711f2aa234488d750c4bca313f15754cc4a56146c785193225e3b8a199d24c495732760a33445d9aa14681aa231213a749251253043c8495735f425e5e8ba11e2f57712a24a46895a761822dc9d9a61ec494654b71532f49d8cf0bd23c648609ae6d8499aa2be4bc3a56109b354468cf23281820cd524a324b892934545)
(br 146
(k 8 26 0x2e20a9354a28b5156a4b1a2445d94511626c518cf16aa4af22f20fe469421125246111f68428d510b39aa4dc968309a22d4a28ee11a3481a48faee4dc234d125a5986893b23e1363b8ea19e23e639ae0bb544438b50ea1a26a9a92c65e831d774a44b44b48f98e4ec3448d0c728443dab08d33c438fb0d2cd84ecd114251496b122ae3525c4c725a514a88a497a152598cd2962dcc49632de978a48c10ea294508cf0c219e2fc6096e059122d69aa3443545d11a0d12ed511512242be5d8692f46d4990bb4a4174d71791525241c94d25a7488799a9f833c97ac2184544d70d762c878528a9142554968cd31c6357d12f2862ec43d3f2244bc638ea11f2ec60a8a0f633c9993b4a4db02dcbf13411ccf21e50c55d2f1432761c87505ba529f83a97a25aa58a2929184224d692f09a3a5490bb07728c83aa20ea28ac785b2c652ca88613552b)
(br 166
(k 8 21 0x25a40cb18c91ae43c9494326625aba8608ca254254529a92aa35c3f8cf20e2349991948440c6254326e47d450fb12d47c8193b2326d82d436d852b6584648bb1ec8c8872be5e85b89d17628cd117911a344449a52324ccd49372aa04aa8a33c668a9624e930a2944ca7e13a22430a9208314557c2a48f2ec2ec13a41aaa2a4c105f1792d4529220ee3284892a1d2678489321224a5070cf28c3f8899552920f62dd4320e34cb194b08736c71a1e16a2e6608bd15616a548aaac22f28c9ae0aa4b44895717a3448c9453255305f11f35c525931a55c4b184d96e1aeba85db522c64486b92a334da8a299220e87a5e29213a5a88b0930d11ecbb04195f2ed2d07738c2ecd314b33c164b71451842a50f04e9769095117a0bb33c2f4d715225a8f95115351489874a4223e71890a1ec686b8771520bb6349b10315f31c8317933c5e5510f4d5)
(k 9 32 0x4aaf240cb59330f64dc4ccbf6951f21e57d79256242a18bca96095355851637443553f3521aa2ecde8b317ec0857d075f5490485ad5e5570e906aabe50cb793ad8831c5d9aace8cd050c936545092720647cab97d256c68ac9335d4154a9849a865bcce91f14a1d4baae20a1aa640c932aeda8524d50ee2ec818a1192334599715445e4ac8a495934a604ad99d1126352123e1d236a9f98b23eb897d2d65bc50d2710f52cba86aaa2bb832abb95750cb710319d50d9b08f98223ea993714a164688a14a41ed6114b14355d8906aab636c3259d2e22545b99b3124ac8195127e9d850c7326e2cc2dc6083547c7d8b190f19e83834ae60c7674611072345852f0b518e274d1030a56324bd04e99e1b64645f9821666984e9121825e8a1a522c26893b52c1a6b79aa0610ce4ecd516e1945a85d0f623c5285b8e9284354a4a3e25e2d4bd1430b4142959b61d28c84d85fa422cc6a98210615cc910f1aa304be9512524ec508b757c092a48479aa0b4da91916e18464ad65d8458e91765ac3d8b8a661764793b0d54fc6d86a99e14211e5da5e0832d499047a5e5986a8991ae554ba96b2ae41c95aa2325035141554ac9f8ab2062ecaf9532b616e3ed432662f5610c2224256b0a8a28aca82ae4e8b096e2d45f8fb3545eab2324908508b21aaba854c3501a47c2c8995c411f27559332614b884928668848513256286a99772be5d4a335225631a13aaaa861aaab89914323cd49752e243d490c93525845c4c69892ed2f0508aa13620c5186114543c43d2b11e292678d31226a8bf0d5264274cd17a194ba9d222614654d434a52d)))))
(br 42
(br 185
(k 9 27 0xb199aa0ae24e433cd14ac4b495a1e272494db2062e2a284487a15140c969221452ee54ca08e640c2dd395f431654cab28a24c8788d524614a4aea13aa6864d2b2de43d210b32066b9270be86a91a688c51cd514bb08f24a22c818b317e5145287711a2283a46d1aa112628451a2305150910f22dc3687f1822344997a55418e5186317a20e11a504a3182274439b625e55851860a2a5f88394d1a42cc20ccd18a43c5193917a49c8186314a3ece909c99a5b92a16f2ac4394325e36ca68b32e228a554b714619a9682c99e1d429453a1e18e6b8a28cd2fc18ea69452f40b75345923217a7492f07491ea497611e554968b89453144aa7217d524c2a4a17e2ec4b4a313a2f4d10c71123444a86aa8a274254e919a8a8c20c528c4dcbd20619c3b8d7095304184870ab24c2ac5e94e142458b51033542fc910b51942d4cf0d51422445a97612a5bc5d8615151d0608bb1462dc5f8a155447d151072ac33d1914d4bc41d370bf16ea28609151a2314509611295545b9454e42ac46867182454aa9454745bc4ad612525148a8a535253497a5a6484fcc116a2942f8ab11e1b65b8559761666889fa4a0c14fd4908b2fc49c839431169085b8559829c86088720e24d0f139354e3)
(br 196
(k 8 24 0x2aa29a4e84d2522aa544ac93909525e66a2a1229684e8ea13a1a54524a12a4b44896a2a25289f8b712a23ca192d2ea54c8189d14a2a2aa94528413a0da8a97529ad694509513abc8eaaaa464db1e4968b508a28d53284ba87d0752524e83c8ba2a6334ba9071b42d50303693a748518a293a3084e8a553418452a820da4882449d08a4e5150a114a14222a4a0a15e51d051aa233a4e9532558507914a6a810495304534978bf22a3346d4e923a23e9294518b18e5b84a9821d21a49d09d93ab084ea5a22a22a748c12864e48e91924a36ae229a2944a8750b22d4d483a8f21ae2d52d0d749c6a4c914329a349811672068c887af290828a9da1e4648182599e6048a93f25e13b29d250bb47c28c5b97e16e6688196628a4e46d85aa4a284669290914542446d23cd1)
(br 218
(k 9 29 0x4994d1ae4a81d242349750a21041a53924a1242cc908931e42d4310690b51461dcc51642d43a49d6142425a8ea0f23e8909391712420b692a56528929aa12a2746d0519664689089d0a34acc90b71460d2499291710da4e82796a12a909821211664e8bf3521643c87494e28d2d07493a49c8a8cd25e4fca684924a2ec6084a9264485b867146508564958e630a96896a824a44e892baa6944b4929760f44744e9192fa24ccd0c2112a688e92a0a161496b022eaaa8a98bb2561b54506d28a5844a8c12aa8a84788b16747cbb93b19e4945282cc9323e5b88fa5e19e50ca35c44646cca190f2aa4ac89ade69455d8125a9098e2aa4e44a89c94a142a2850a4a1dc4e92f04eae28f8538b317628c8d0a5139494d5344156518c72fa464ac8d309a0c52ed451512d45847525223c2843c8b52529685186896e8a8518a72421944792929a5144a8b530428c978ab22a2346892d354bd1410c75144754d0a735c598b191e54434d3927e1a63549f8c12ec4e4ada5a19e5186a8a6a0e4744695b0f65c47489517a5dc538d326e9d8a292f29a9089590755503)
(k 9 26 0x9318e6acc991308616cc11d2604838d527621e41c334b52dc2dccf0599261d23042d8cd0ea3448a8c51924bc9d272355030c116a24c4787b35c20628a6a8450c12cc5252719e36c535710db5bc9d22a28a6893925e4745b9760b316e4e9711923444493925e3552d0b52f424c8a84b27636c4584d19e2dc3a929112344838d5176699250db2f22f25b87504997ac785e90e2a24a9370c72cc24c5b93a17a4685d99233a7194208d08d3a44893724a5997e1511765e54523238e7498b352206c684b11e0bd3a5711714b420d130fb2dc4accd24e5d4648a29291c641c6aa7217e2dc4a8a09d227490874aa61762cc3b9391263088d1a2aa88384196636c184b71d21dc9792b0bb3552529447cab92f2324dc4ec8f1665dc4bc29867166438c912a1764dc7b14249c304bf1270c1524e30b507f304fb05e97631cd70db18e2563250319a3044793941c4fc9c8c144c35495a5a2764543b90326e0f6438488c227ec586392a4e431cd707716f28481966282525750614b4184bd0c70bb455131032de909d227e5b95622a2f46888f13755423c509661f66d868a522564e85ea9a11e4a5250771574ac688d735444ca18bb2a6474459291a21a29292b30e5ec8794d2926382f51d22a494aa84513b5c4648aa9a217a6992912a22a4e8c218e54c958ab2924a52d0ab1554a463895a6e62c688a141c4e42f94d1275049985599e4bc9692b40ca3))))
(br 31
(br 185
(br 142
(k 7 19 0xaf26e6d8e6608b72cc648fb12618a4dccf27622c36ccd14e15e5f8b50c2454a92420c64a85f99a2846485eaa2242ba8b50b5314494c10cd18a2fc9289116a4543fad65584c8c10af2cce30a308393228cab40c31451845956156928a922a3342dcb50ca5d86d8bd16e38c4a85993222c3090320ea2814e5d9522d443c24cd712a2443f97a1765785e98a152418678bb23e315030a31562ed210b7132484bf13b38cd5)
(br 138
(k 8 22 0x28c1225596626e6785f07655428c5b0ab23ca32ae23e978a9a565649495128a11e92851aaa6d8518ab2fc146978979566b862929142274ad94516a344578928d133c5f9060ae234199261532b64c9c61c627238cc71a236c499414ec28c4948d13f28a174338a1112978932565daa60b45795b1255149d9672821b52ad3717e08d2ace3059152aa827e55a3e2fc5d96715c0ac3f9260ae21c490590bd2251908f10e4a8ce847ac25e49285f9ae2deaa85ea5e24c633042ac9293b16a5bcaf8bf19e20c718bb1a28984c84c9b617e5185bcdb25ea993b50c4dc899570578e6958830ab40c688559261568f881ab611e9d895a8636e4e44dc95896264a1895a763443f94638cd509f92f4ac9d8b50b8a5635c818cd2a24ec4795628c0ee5999e1ae4188f97e09314ecc9762e235c31da1254e9)
(br 146
(k 8 21 0xaa85d8871f6b889f823cbb31c68860891554668b39061227491a2dc2345dcbb1063484697a17e14a5d8ab0d2292718638d14fc5e83496e11a3b89f99e3ed394fc5d95b15e41caa94331e28c5f8d10bb19eb384596e1522dcfb11f20c344e3354234518bf292332719892ce354c58cf43c18aca8cf13228c609190fe62c41d6b0d23ed9b1631a35c52f0d525e30a664a11160ee2cca190715c41caf13919e18d371a534428d2d0a71632ecbd07763c43c83aee2522f4598570e92ac6297e26e4b41847721c354b70b31763042acbd16e2a46912f16e2bcfb4ac33c28a95a5e38cdb)
(k 9 25 0x62d712be6d4b78a1ab227ebe9532a20ba9495b19d4ec6d8a9b125acba9610b711a2ec294a318b254de8cd1821a4748949aa252e28668d15f41aac49995d4355490d1564564a48a9b0a354c54e412a6a95b4cc18c314db16e1f6498831161dc5a91308b40c6a4b0966286484bb1075242546b9d21262bc719030fe56c7d9aa15e5246d92b28c4ac5d4aba42524bf50429c36c50539107242b78e904ca725989cad614e2f543094a724698e1661ccc10ab18e6a83b96f139304e30db272344908bd0638b2a993b2dc5bcfb1431d23146dcb719e16eb58fb0a152412d5f2ec1aa5d8664bb16e749752ae41c608559ae5a95350cb58bf1425242dc352c21fc3393b11a55c8c8aba062724c85591e1766085d9c611e7d86390341d7751417c2eca1272176b894120697952294609072866347d8639ae2cc4843049551435c5799e1aa3048309c95e6884a8d52f440c40c2d2d44e4a98d52dc1224a8d7272aa8548b7a268786790f272668e69431f62bca495516e5ac519761062ec5b86aa722942348910f2642ecd138c4644a85291a648294db1933543257519a1b64a94521e56c55a5e11e114272a994a4bc468a29a21924e8518db43c294baaaa28a254e304891e19c7d8639663446504d28a6043490f1d2524cf047a8a1c65297623e2dc9d8bd08f28c6790326e2bc245071f6176719aa192668c2a687d83a85297725e6286d264448a91761434aca30bb2d42954d1535541846714d2c22ac9d0c70ea8992911f5147183a84ed710da628bf17a484448d11521060ae3a8891c63ec3c94a28aa68878bb2d4b70c501088a6b4aa93a2a4c68bd0bd224e90ab17e3326288196a29431ca912618a2d8528a908a16c3c8932eca6862999484554ce96e27e116909c613a0da2dd2925e534d116d1222dc6749d0ea264628c21562a4a68a32f42de9590315656ca688f12b524af3552d))))
(br 207
(br 146
(k 8 26 0x28c9b95e47c5d86397a27226eb391323c31d2d1a63ec31c31d371a69d84b4af50c4b468a9a2866d86908caae43cafa3a4bc9989baa217636d3f13f14636d2904592d31c5d8fb27e5bc699aa16b2ae9fa8a17634c5f8b30d2474608db1aa2dc4c9c627211638c11abc8f6264c59521525a8bd0258f62765189c97641c5e95e1c67d85499a1ae3ec3489933c31cdb28aa482ec8f0a34a4839131f634cb78b326e5085d84c93f2cc418c10a518c2654514225e518c4aa20c728d290d34dc31c2fd3759c4dd070631461dcb79aa36d2b)
(br 138
(k 8 25 0x31c68d032d650c688cf16e2fc2853f10624c2bce30e32ce6d8d30b71d2aa85fa5a1c634ca1a7628a2f4819763369f9452a2b69532ce5d4a09372b63a4304c497668c5ad6f0bb5dc698bf1674ec2cd5515b1b66b8a9a861761c6558d317e6a8438a19764ecb747c54c5bd5b2be59c33d3b13b3442fcaa8f68982a51f06b956979672762f4bb8cf1061d25d86095e2fc6a4a291a1428e821c8d17e325551391435bc9d91d0e9554930894a45b52d0b315ea885d85490634cd50d507911a1d539182156748a18ce1dc4389ca5e2aa3f93728d2b)
(br 142
(k 7 18 0x3a4a28e30c51466086296a26e97871aa21463a4ba89909118ca28891522ec114c10a32d4ab0e32425b87190755438c35cb318a3a8932649c98a558c90952a459d7919a1125f8e317a2845a8bc8c50ea224508db2de38c2d48b41c314bb07518a5188f96e2ea16aab8db10e24cb78a11c6264968b72bcc709917a1566b8449760fe518830bb31441cb513b34c22ce313924e5f87d96e12a38c518832bcd5)
(k 9 26 0xd512b3a5491515ac47d031f6286718b71214a42fc6b8d50d538c8986696e1c69485494628281aae2ea4dca093b0af4ccb79512522fc899271f62dd070a315741c3d9b62522be6a96f27e40c60976167256ab93f2a2c484a9890a55f4268c6a922922286387a332da8a91a20b2308c6af21c6a886ba6e2f2d2850a521a22bc548bf26e5e4a48b7355390e30b7354529d236c9797633aab8952ea41c4c8a10c5176176718954e422cfb12f0873a447c9d31e2dcb30e912f47cb506293216631ce91aa2586d85d90e6089c8438a52ecbd153292c58a495116643c509ae276998638b59762cc979391922f42ec6794a8184bcbb166284d35140d141c418a316e264a51820a5194e914504a38c5b86908f2746089917943c514d71142dc7489918235c3d1392526683287490716e2bc6089919a40c55b1a5e41a92907a4bda90c11792944c86915e8c843c718991d21065b94a2ec678d71824486045994a14a188b71821a46baea08923c5d8a90bb2ccba97a52435c418a313224449cc116e0be97855a0e07b41d5515324287866aa21665785d9c60bb4bcd11071a29496a1a62ac718549ae43c38c5251f1a22bcbb1210bb31c718831a2899aa23e2ac438b519a36c6b85798250c978b70b320c614598ab0ab1dc1dda93a421e44955272838498d710e2dc5593a0a6274a89921ae2ac3c8830f6484598d31c68981ec30a728c92aa683a84acc54e4a689d0afa723145b946152328b524e5141a6349c60d723c56d3929249c2a4832ee2864495f16f53438d7512108a5f9aa24e294ce89caaa55ca69451c65256b0690f6344cd0959aa54caf89d28a5244494d40c34428c894bc21e6a8c2a564e42fc62aaa21e34d453a52d))))
(br 129
(k 7 21 0x12b28a8a95119a57c3355314a1d45a847a7e0bb0c14ac4593b19a294e92744aca6ac22a6aa8599f62565184c99e28a9784c85d9d20eebc9611822d4ab12b34457c4a93f10623c5785799e2acd509d16a23e648cd0db4bcaf85a9a618e60847956544578438af35d07)
(k 9 29 0x54a4a2a69c98d2c25f48ab022f26a8c11f641c6051911924aa595e0af6057524e0aa952664c29ab33a5bc9389d16a584a595e9488392b286a08baa5e22ab685a8d51524948390f18e61441a9a0af18ec09072c644c31e2ccaf28258c749434ac3692612b2bc534c74743ecaaa7e13a3b9450d10cf1ae31d5314d4fca28fb25e4a45090723a2ce6d86d952296a181c64ea8a2dc5f8a118252cd68d131a354c99811462a4578751190a13453909d14228c9ca5215e4e55114a958898c685fa2a5152b0db4fc7d95f5555704e95750494894a8a5e4898b3a8654c55d590bb5445153f4841f69f84ca2a1554557125254cb689d1530c94fc6a8a3106a1859d4324a7484588f28657c1d53f44c50d211212fc23a324b310628419e4ea8a2aa3a8549aa1925f8a194128c9089094a95a5a0b743c5f8e90bf2544aca90c12642565f95534caf871a7e23c3545d8a329a5e45b8e911e6385396f10623d5b0f60a3344958e31524fc2fc991a6928959561466d9270b39062565f99e286668b092b27e252548d1146096909f61a212a9092b27e3ec31ccf0b72851310f16e2ac2fd131c657d074ec46455c4a4c10c14e53f0991d4ba8a50bb1b6a188e8db5543d860aa656c5150715521e2ecd115323297835c771a644cad9431f620c498cd16e1b48c89f92a748bf16d115264c88ca8ce1ae748c294222a5ac9523a12aa09512522e2302bb96b092aa8ce9a22de1a62ad451f65ad0712d28a5443ec6711a4bc8c8e92952b0d10c114e54849889a7e5d43f95b31c24cbf0a920c3047b35421c6a83b95636d250a92ee2fcc58a70732dc275570db252324ad9552722ecb588b38e17cb30b744c1ec5dac62c6c684a87b4ec55cfb59d1f))))
(br 196
(k 9 34 0x5444ec284af23e355251253342851d2ea5b4a986112240ca088a9922746082dd1516a5348e8d308f0b32dccd13f2fc608c199d354654a105b9531d28f8b50cd4bc5183498d23a4bcaf0c735c40d5f0c7354454bf1950c591e3492f4fc59cc10af16a3346394513a50baa22a104d49790ea0fa509191151a49c88aade6d92a282454948b38a14e4ba96d0ab514928a1850a7249ca592928a5983d94122a4e4368a12ea5b443d25103514db19d28a254e914114633d2b0a12f23251d10307b5148a94d2724741b49135424ca094d0ee40c274d523a9f83a9151421844886d12a14ea28d51d2a9b0a047a8a5549d1b62444a8c92ea1748e8a09453042dd3909d1d4928a507954410e2285d2aa2fc114b718229c498db23a4946488d14a2444d11513a294928c214d6d417e2688d12aa28c922a304595c40d52ed452761d2958af35228a2c826aa21244689524e474254612ea604648754843541d448a4a146529071924649092915527416a92a9a2aa22a48a7233a35428d152545548d16124a4552f13929ab6892813636a4a2352928413497869a0e294598c917ea29a230a08d5e4b08b72e20af4e57725e2ac3da4a24ca995729a22aa083544d40c5a9210d522a8e84946a8a529a269d91a23a4668c22424e8952ea5b4234a594313628c6984519224d1516a11a169610f22dcc08cd0fa2694d28227e55ca68e920e0f4a08a321e2d4bab6a2940fe8a89121e2d4928d16341c6268958af20ea98c23544a8a088d2743d8bc8e91f641cb094d296494a0a3aaa82344d284d09520a32d4878bb1ae55430aa1ae210e2e91d2825349c97528a0f29783c882494d4826cb711e6346152923a18e7490325e508b09711a41b47d0c21424544e92211e6a86a89d484274cd16129412b454439d244ca094d2720ee26cd50b738c978578f63ec3a51f047891135250d51844bc92b52352648c68b512228c819a9294274a12a52d)
(br 113
(k 7 17 0x10f2352721cbb21e6fcc114d63c3a8a10af10f2350711928a2fc5388729430493092976558609453242a6608bf18a324508ab0ea294199254e420e488ab0c11566489314a1d4304b8a720ce5243048f21c5f92d5045ac83a3a1152d49c8579764744a8c517e6a85053915754c4e47f13b4fc3ecc91762fc6ad2514e2422d45d8a1474b7)
(br 87
(k 8 26 0xa198eaa8639430752b20652499941242274938508aa9365b94d0fb4bcba850d152de8c844a3e24208aa096f25219e4692f0d22fd070ca1361dcab083a9a9b86392f11a41c5f8978b7584345370d25bd251710752dcaa8a194649c9096729256c18c5ba0e25a6b89ca324dc5f89b92f4545dc234c74944549297618e24a6da1e47823c195150e66d8a30732ec45443a6e286628549921125b8649560d22d49306d4a42acbf3045242ad6b2aa5349c8490ca41d1d09114a1a4608a917a0c63b89d206554498950d72ac254c50c720666c8f17724a8391f0a32dcd5)
(k 9 23 0x7d1942f4a70bd2a45089d12f2d42a48b09d14e33cc510724a3a8a514524c2ac454a929230a9285594e2ea978a51a250cd507512d0062353b11241c2e80ea5e25ab69462762ac475075342f42a4b51aa9086a95923a544ba94d2dc28c5585489123c23cd70a31d45e84794e19e8e94306d8ee29d1f11d0cd1a4bf07d19e1d48e87f11623c35d272c65bcb308f0ce1d4138570ee1fc58ca30a556c2c259a56978a8853a725b823d0716e24a51a1e1b6226518afa864bc294dda8a68c23cb72421d28e976d995508a97525a5190712f51428c5152f49423c4991a2aa25a5d4a35345349297a2725348a92d0a923caa8b306615ca28bb1263380f4a525a2ec3689297a2a4b70bb0b6668928cd17a3489d11529213aa292116e55415c350ab93a2a44689b1945152f0bd4b44954d09d504a89d21522f49696d143484a2890a9a544689413543a48a9450ce1526a8cd1228e8c218e3043348d14128c515071392dc3044ad611d2ca88aa5e151504488751462dcd691525e57d75139242878a89aa103276638ab0a32cc5a8cd17a4bc43c354612dd4d14d2c229aba9511aa2dc9d919242d082ad152fc2ac2acbf0e63a4a28d5474952a69c93327e50c9d9370496149095132a2da6092913a584838b714108a4549c92955420e5194a0b317a6d89319e22c558d716e13a34867182a689c955314334454c1474156478bb514c9))))))))))
(br 142
(br 109
(br 131
(k 9 31 0x3516a4945387f28ca086b11226c41a52174aa97d0549466982052f21e1f897ade10f2f5450931a6328499ae14e8f88f85aa1e6384989b18e2781fcc71cc28c9f14518e6285a9c60ee27c24c7f2ac514a982a9566793f06796a31c24ca927e0c6a594514b38c2a4a5ace0a32ac9f94518a51d0305198e2ac538d7296514810a918a4b85aa9223e40ca49a612628c9f94518e4ec9490f0a33ec29d1f07f10e43c3b9a65e8ce2a631c504a30fb29c28c5b13627c2f4a10a95bc1fc9715352c17a2784b0761fc8f88b08724e4a85718e484d30a920c2acc516f0c51f4730c518e29c8f8731421165488316a9d86291f38c0da3e8b533cb711f1a65cc5388d1361dc509652ae40ca499a13e1ad4bc3f95528c9c94115213e4bc7327e07d28c41a5225231c979361614a50f0a952c54c8794b1122a43993f18a2f4a78baa5e9d8b088798eb786389751426c519c624221c4486b27e59caa8c513620cb705496e09327cb50b68f84491516b3141f5290c63ec4f849936252418c92acc1)
(k 9 27 0x314548948d2ae6454628bb19362c5cd2b4bc4f8930fb4e42f4af19e2729695518e5042bc4943e94255c488a91263247dafa2c23ed0f1272664e51909ea5e5ac5d89f2aa35d030a6a3235cab92b2aaa985792512a1765a9c60bd97a999712424fc2f4ab0b35246381ae3b9154bc4a96727e55493aa626627e9e9c6266878a98ab29238c9496124c1f4718aba7e8186b8b318a12a5a8450fa4549486b877054a66598e327e928a695527a524818d64d8aa90324a41827a76252b094527aab8abade4644a4b7ae608a519270af50427da70a2aaea489389f292c986285316a5144f16119c134319673164a57f05b4fc59c9f9554ec2a426c4f1f452c5849ea2a514c99192824ecbd04f8d224e3b8cd0a58d29f8bd1b12bc5d8948a32a5250519562e6a994525261c6389f0d72bc4fd1927697a562521b45a84f96b2ac6b8c70b31d42ac8d0752f4154bb1294bc224af1452529c8c509f4944cc229521665549c92f1522726392a8f8558b512a31425d450929565147f0a955426ce30a943c2d4519ae1c68f87195e2aa4f838d5554c24a5e87f2ca0ea498af0452a44191f28a4e5293ecc10d30959665e8971461523586095729e4e5530d351c29c598a14cc2cc4f19e27c29e53a761570d6959395f425ea595349ca0855ca755459caf0508bf93e1fd2b2a6504339751825349c8a720c2cc408a718e5944f94d1068c85a8959669690f1571826245d8bd15e5ac6986b14d22c29d2f166284166b989f3169285e8449824a8a2a720fa284979252729984b49ea9a4949c9672ae154c494f2564ccc747c1828f92b0872bc968a114e484e30c489e22c578a313325c52d4702f19c2f53f1060ea678e314b27c5ad0f26c284458a30f21fc52cd308125cc08af07d24a17a508579822ac2d4972429484a4c1554154890891291d46114b55c156929521362d4cd12f0f24a82d4a11521d4a699e25a9c8c506092a47ce33ecb7))
(br 129
(k 9 27 0x19a5542b4d3112718b32caa68bd0a3314324d70e316a2651913b2ec2ac8a99e15a47d450bb1a65ad2f055ac25ad2b12b16a38c668558d712e21c598bd0ad27c339a640867854a724bd5708ca3e23e9e98e07b13b2664f9024f462d2f13d47c2ecab0ab4e41ed570bb4fc57847cab13e2fa9592f2326385d97d2cc4ec8f8519561f4338a6a7e28e278a98f65fce330451c5594d10e62c3e8970fe176a988f8bb19cab851c8331c51cc794f34c554b58f65e45ad5f0c533c4ac67ace08b27c52ccf12e1ec4183daa66b855a5e15e2ec639362d64ec4b94b1a6276a797714b204c79830c654c3d8e32be26d5b04196a25e1124f97613e5e99b0bb54c604cf0cf4cc2ec5d0c61ec4ac930cf1522b53b0bb3144bcab09f2fe21ce303a96a49c7f0559268f9f66a824caf2be54c31d4f13e28e134be8ad16a0a93547928a0fa314730c66784f94f24252ca3aaa13b28a534908ab31c57d3d07b53c8106096324c95a3e19e9387d83ca8e9785e98ea99a733262c7d87d2da47c9594d2822549396115a52ca395118a18a559921a613d12cb094d2ae47c9d8af2320faa094b2a25581790e49cad853116b593f09f27e4f4a786b1061aaa08632a634c3984854757c4f51f19228cb085a94533c9c87b24e31cd713b0ab2bca093d18226c49963192182324a73324e42aca30ab1ec6985798e27a43860a420b52ad2738d07)
(br 149
(br 85
(k 9 26 0xd99252fa28a1ae2bc519514942bd5313e296a78a99f617aa089da6e2a68fa522c2242be9373a4624beb4e2ca24224a6399e2044f92734e28c5789297e47cbb1410b09452de3344d8ad19e2848f96e949275fc2ec4ecb1a4a126abb2e0ae3a4508fb15e33a69467474ac612a599215dc2bcb18cf54c2dc5dd53252bf89f18c4cc5dcb297127a52ca089b2dc258e30b72764996d2a29f84a9450b7454c91292e619e9b8a9a4249c5b94515352cad8a9ade19e318a89021463245b97e34c28a9491f2fa3f89d88365c18c9f27e8387d95ea5a524ec9e9572a6544568fb2dc2dcbb2420b72a4908ba136224570a7976b885da9210e224210b71535cc4b2b65b42ec8a9921929f8455714dc525194bc1422528aac25b4969411bb59418cb5051b026b85b9f60bf0a9495292a2408c90936643ed4524231424a318c518134d491211464a820d6135410e18cb2b02454e913313362c74a7e27e18ce312f12728c968af0af20c28ce313f24c649212ed470cd1192f4544b18e3166a48ab97e4ec25e2599f31425e4385b1494dc90a8e15a648999571ae49c9fae61255242ecc525249c5a91513328ace86287d55c8c8204c72f4649822e61fc4d84a97e2ccbe96e1462fc930c10c5234498c90da334328b51522444a989132578b98d326e1165184495227c2ecd71c624ca114928aa088ca3e0a4a8e0bc4a8ee12c314bd16e0ceb98691524bc3086295e24c568439512928f9aa29215ab69611922cc508910fa204b2a5a0c714c9f89f0811cc3185cc908611aa22c7728e2a6578ad2ec31c4b0af28c4bc7f050a5e698608a092d31cb306b28a4545d99729e354b702f13e2bc9b1411575ccb1a3e28e16e3f8a315e2ec4f91f16662822d6528a454930c52ca51c6cd5716e2244985da8a6246a97e748978af28a5bc6b8a8a8249c19ab9a7e24e8f89f15119a55c9393728a4f4bf41d6b)
(k 9 27 0x5080cc649475ccbb26e978a99f63346387f15e14c458830d70d50cec98fb312136b593f24c2c674a760b9a5e304aa9021dc5e84b1aa5f49285d09317a2845d86351c9693b23e2b4d30649763ecbf8d309625e58c6493325a3198124e0b334c7f276518b58b59762f4648c716655cbf064c3f92628d6124a2849f91f38c25e284499a655c1f8a718a3249d8c723e2bc5fa0e1872ec4dc8c9572a23352f27e5049d86328cce9931422545687f132334259b313622d472661f6498928d50572f45d89d8bd30466826cbb3a43f85e8961611dc9312f47c15c8f966698bf8b297127e354628bd0c65b4d0a5e41caba961475849d9060794bc4d92520e55c5d94e26e578978bb14664834d6b0d3584399251264fca88952965144185dac64ccbf95720e3245997e1d229c4c95724a58c5f8699264cc5186b10641c6498e19a276334811491aaa392d1262cc8f8a11927193e04c93e3ec548c515e6a82bcb50ad0993ec9f056b265d8ca1762b8748bb28c1952f0a30d313628c979521765a98e152ab8c90932cccf0b30499025e96525a4fc4f83b28e176a28cf0bd12412cc72761533045d88b16a31ca093b08e3a51f05b61c2328f8e919e28c9d850a4a51c8320e1734bc17a8a95519a3f89312f53c5541148a95515224c7326653c1799b1668f84f839a3e25839a4a49c20c35a8e22a968409531465ac97a7624a4545a99e698bf93b0931cc5184b29e0bd34c4595727694840a4a33c938892fc2c24a8b510e24c9696b15222a7488fa0e1a65e96718a224ab9aa13e33c2e659a5e51ca588326c57874869a5e484204b3155254458a5a0e6043086099213e9395707d2a42046988b10e928c516125a22c18ce91262c2a788724a55c4d89da5e6a8ab92728c136a799a1a6334549252ce584d98c131653cab84b18a58c7f0932bc2a4cf3ec4ec584af13e4849685798e2cc8f8a138cb7))
(br 125
(k 8 26 0x2044997625c9b8890c24f434c870f64ec6682046a98524a6987309324e41c9f0c543ca2827c972dc9d90f2eaa783d8ee05e6b89e90e14f2dd2f14f28e5d89d8e60d351d372aea980ec6a96e2664f97b0b759c628498ee1149b85b90e8f82dc60aa616e5d94e29e52447d3b25e56c9293731eb897a1ae29e47c4bcbb14649c9b9471ae5e99730217a17aa993e176be9561fc4cc2d4b72bc6482a65d4488c6292609811d22924f91f2ce65c568c915e5e92a28a07f25e27c810ee2ed532ce16e5e97d04096e498af18a12a27c3b96115e3143999249c559660d52ecb287918a514948ad16e324cf0b513b25c598ad09734c3987f15228c4f894a4e2ec534cf12741c9b89d937127254e90da9026545b9751525b52f0b7315210649664ec3054921e2bcbe96109d9825ec969932c247ca592622c5d8a118a3349c9251aa51ce3)
(br 113
(k 8 24 0xb727215a4f4a78c112d2ac508499925dc5b95a3344c87315e19c5f8c518d2726087b153524bd8bb47cb30b73542b655a4e2d69084dc9f51c4dd0f0d52b62acb18d3192314668a127215e9396529647d0714925a2849e8bf24e2dd6104fdab11a34c3d8a32ea4f8af16e5849c8c127a9d84188fa8a5c4a4961060a76b193910734c519192b623eb58bf25a27628d371394cc14f41c5fa764657713751c4dc8727e0d610ea3a1e20e9098e04f9564ed3f0a31344ddb30ae14e28d8f3425f41c85d11f2dc4385b0f62bd25)
(k 9 40 0x5993d23257c8f82ec224b747c9c9612fa25e9b98b17d5fcab8bea32a98a7a9254d1f2ca18c3f9452ae614b696123265cc59632be5545794906b4dc8794f5ac2a65391659c2ec559062662dcbf0a9ad62bcbd9491aa17ed097d56c4ec2ccb71165245704bc46aa6464af8671422644b94f2d659c3f8a497e408830c75f4648a996e2a64a8539163d85ad1f2a64cc2d69996e55c539260bd5245250f2322543f89dace22c578ab1265190706495318e5597d146304aa9ae52c18e5b98525e56c2e88b20e5249b8c933c1d25153b27a324ab8b729a5546b9074844dd4710e1aa2cc1dd1f18e2b418ab592519a2ac4a8c117a55c56893a7e33c525471323245b97e28a8c818d3b29c4fcd711620ca588c8b70b324c458ab0d728c749210d512628d4918e51d5320e4f8bc8b588390217a9782707226427c951420d64393b0d70fa27cbc9551425d4b08991d24e4518ab28e2ec3593b24c668464ab13e20e498b292d51c9d98e28e0f6499060ab31c4994e0c125e4f44bd191192ac8127259aa624227c50afa0d094f28a4f483aa64084f8a58d720420454d452cc1d24946a8955ac5390e978a5aee31eaf840afa1734bd2705aa5ead814c5394d0b547c5092f18e2c25f883204b9a762e623e2ec9096b29662c7b20e498b29071aa5544dd0f24a27c5fa8ea48508831262fc6399e18e4ec25a31d5329cb987f1ae47c41c2051f24c5f94b1742a24e4879412968388313e29c52cb312149c5944850729a3a48c93924e584a099d3025c4b9ac62a6a388fa764945f96e24e12c559391425f4b29452525cc5f53728e126b58ad8462c2a58bf14b1562647485b35c47d3b1aa4953334c0814fc55d1917a25ca78d54ccaa8a326e26ea485d28e4848390f17657c9b))))))
(br 151
(br 109
(br 131
(k 8 26 0x5587db5e49487a765bc4d869152608a70a61f6678b50b734416e399631616bc5a99a11e69818c9291523234d7931c4ec21e9d8ab192518fb3362a4b78b51a6ce98b1251466b84aca32e643ca798a0d22be8a8d750c304a98b51ae62c62831ac60b6a187e2764a44942c8d71225d57328a2ca878b515d15d5856f15d19224a638fa0d15149ea860f6a494225616e1512ac7327653ccdaa6256a186714b1ec14cc93260ab2322994e24269869a7224247a3e18e23c4b90f2ee2441424b9ae29627aa193611e25c5a8a72a6b982b8c707d4a49289ca9224abd9750234843ec9b08f454a309b16e2441b45187b0ae4b8c7256698a98b70ea43c958631fc336a189149c3249c87f13953ca396b29626c6b8a99a65597a2fe28a8f8cd1424eca794d19211e515210c152454cb0a4e2e6524750afac69e8b994529e5e4a493d51d03)
(br 96
(k 9 27 0x24e2e69997127e26c9095d28a4a48a86ba4a34c54d73454a38c52ba53c5a92124a4fca28a488e34d2b0d72a6af8599291ae4944798729eab963095a32a089584a4b32bc4a4a99ae53d4b0950815244648f27aa180ee6297912235c9988f28627493953524948fa0671ae4d8ab0e61fc3b88c9661144a852543232244a787328a2548f1290454ac7512b0ca2568a9210b2a56928891154a4465332ea3e86b86b0e6af8a99250fe2249392952cbd09494122a478a198a9d83b8909451a64787527235c5152b0a9a8a5d8a6953052d68a68fa296928b51391532cc9093b13ab58a297512a5244ad572722d53d090af22740a4894a45ad3347c58ca38c91154e4a092124e585031252668782dc5ea8a29a6b89496a4f4938558a31542bc8f9272725995d0b31d4274909413223e8b289b0eaba84d8959022345588f23e4ec4f8998e62be55cd712950c15e95966928348a308f47c2d8af206244494bd1ae1323a91223e2bcc893d20650c058410ea26c4495d25649c43c632541cc9f88912a2644b90316a0d255865314fb)
(br 91
(k 8 32 0x14e4645e8c52d61f4b9847132254638af2762ac3587f0a115e64c258752e647c5591e23e1424788911f2f44c89512e1768c87f34c5c427ca710c5fd4b055a3e3380bb23cd3066a186708eb189e9731cc4ec631462764f539055a3e998a7863a3252d4709f2325145589d0e628e339361534e44089d12e27a999661420be2257305f4ec4c9512722e68f85ea822e69089505f4541cc8fa3213e4d84d95e1151245759b15e1026886317a26c5cd8712a9ea5614633a34c51942878bd8949a6252518af15225293892ae224a4788fa7225229e9e9792725355312b33427d2112b2744cc51a1e2c26289c92b2acfb)
(k 9 27 0x232232a994505788913e26d15296524508a54ac2bd0f11929c49cfb0a798a2bd252060b3275430c50a51dc4d96f2866686285399a2bd1f0998c5256b591f2860ee6496314210c3994d35c27c5a94311247c668a734c16c284b32044545794d25a3ecc890329e1523151f073284938a2a4a3c8668b318c4acae9150a540c398532c651cb586316326c1dc9da4a23247cd70a71ae4f86b89b2bc29457a1e6382cd7b29e67d5332631cc69971535fcb1a3217a15e13e2eaa9a5a1665e85e94a8c95150c5ed291422e6a2894aae0ea2745494d28a454d705ccd350cc69710ee13e8c92d1ae1fcaba4a05b2c68c863a4a1fca78a1a8a2745592919a33c9c8d318c27a6341994514258c4d8bb292494698c75cc731531252f52114327a3253b14d1531662644086b324908a91764942ed4507727c638a9956056c984709f29e29e5d9a61a65cc649534ec2e2a5a728f8a989ca9e5449f95728611c55857ae25744b947139454a589f0e65849d89b2c6332a0a0615e1a2ba85357128e6992117535c47d952ca17a928b28c95844e8579562526790319a7d8528bd17634c8ca1e47829a59a7a27a4552b0be2242f4af14e4a44f49d1292844f5330a10bb16a27cbda523446292d15e9285852b4ec274a992b2724848794d28231696a920fa35ca795f12e5eca692d29218b5cd252424646293612e24e4656125217c92a861ae284878a7a4a34a2ae30853ac627a9ca561aea185e8a10c529cbb1434544f895a761522f4d331c2ae2bc548954ac998959764ec494a117a18c9492d2ac14a16c3b8a79431565eca689522a29cbd4649086ba4a28653c9295e1434f5292a255c24a8cac628427d3b28243c8f14f17b4a45393b0e648459839a5627c488af2725d46b8529921924e8ab12a14a184c9897272484c53ec4542d4fb40ca3))))
(br 105
(br 91
(k 8 20 0x95816d453ec928a1a5a2428c8a18d61a29e8669662a64aca912b08f4b44d0a7256b284793b31c8382681cd5318e4f82d9320764a8fb12b3545584fa5213e4e43991e0d29083392e1025da3e21e14b4a4a1847a4a49c54aba4542b51f17606d23e4085727a2ca8a88f9664e492a561662052d0265734ac878e612d54d5f07f152558838ab14527a51c8a94f2769598e508939212a69392d23e16ca28810fe08cad0814ec54d3918e1662c24a4fb27c4ed0f10f23e27ca98e61a25d89d94f09f15d2b14328e4ac5587318e1ac3387f1662ec4e57521cbd)
(br 82
(k 8 21 0x47c2662698e28423c519661669c8638a943c4e4cd0731465684b4b333c09648463a3e558132598ab284b89211a23544f93b15a2a451a560c715a4951f1255749496520e4cc878cd10e49c31d3b2422d973494b091927a54c50d0723e2cc21c6b2722a641d4b1394ec51c8f85193e43c25d070e67d868a6626627cad14b10754cab0870ab28d2b1531f6af97a0ab47c47d3b2ec2b4af8cd17a1365d8a2b3218c4389b89915c2f50709931c15d2b11f35454d2712133d03)
(br 64
(k 8 18 0x4d5242a49b0693a457ca111510f4ac9389128c2cd4b0d75d431c338d61aa2d44ba0e14e4c85188f16c2f49e9152525942289914e6086a9210bb454a38c729616c4da0605b2cc344fb152484448909822424d9190b32ca5d85146914b1768f92d1425744a88f8eaa482b48d08d26c7d85696a16a9396b40c4ac4d98e4f85395260a424f87925622a598c714641c4c8632ea2d4568d112c176548b30692d4585290d74f4304550b345427c5daba2ca15c93a0613eba85a8990fa41c6889714626c2692216a908598bb2b42cca889f17a24e9e8ad22a4a8f62491ea895f25a27c22ac994e2928f831942224142949032924848f89131c23d1911f254464610956a427c95a7625266829cc111e2d4569765582d54928a28a968524fb43c8a859a7a25a9491908a94252c7d9212520c6a49194ac2eca49034eccf)
(k 9 24 0x5e895a06484ae8d105d28c138bb1035241228196619e4d825859a9240d2d04385f1362e8972ba524599ae1451748388f286504bc9751a2484ae8b32921668198e06926c2b4b327c31c95953206b28369434ec494284ab0fe47c87820e55a5626c8197a4846887d8ea33447cc10ab11e29cbb0a297a5d42f51524a4847b0819764b840c8f1123a44b821c8f2a45189098212e0b6b98bb0d616a608d509291e558a295327a4944d9f65e81ad2d26407c1a9530ae3443c8751f617c27ccd47c29e598a7a0641c9e8d12c64e48789b1123d85e9730be2641f8a70f633e8191f27a4ac27cd118e9d87207241c21ca112e26c4f85b2920726696533c21c17a6a93e4a4a28552764b49c8d119e1ec1f8a70bd16c3a8cd1322cd5d13716b31cb09450f21f66a823a0e4ec4492914629c31c598bb1122d840cbb26c68896ac9521a44485197a2ec1d92b0b633435cc11d23544c85e85e94610e5485709c09c9515a14311e5e8c71323345a9332a64ac50826cbd2b423c318cf0a92d4668c1142a485fc4787911a284d09365d850ac64f82f5532922529985ea565585e88f1765e43588d15a284d10478cd182264238531aa2d4871221d44f8cf2f22b4508fb40c11e4f95b2961ac3ecd50d72ac67a4e13616c3f89704797a4846392b2ac18e509d22864aca32662064c85e95a33440cc10558ae5d83a9032542f4819f611e688ba24225c4d8548c115a5350321e28c67828c3c92911e50c7d97a54c278751322d4819510e40e4cd095206138d141c26c8192d1f610f3ecbb0c735c21d2916b41c4b4d112d47))))
(br 125
(k 9 30 0xd508f206a48a92f25b4d51449e8731662f4359452a64ac075290a91a28f85eab20d660d250319532b2514bd21e47c57ce9624524525593429085999a0a21ac9098a13a23caf02491f344b288fa4a3a45247312714547c12c398a732e26d2d35451d430d2182818a10d50a628c198b320662c3997a2b240d5f0c128a28e9298a0d540c224bd142528af27c23c518c53243146089115e23c7489288f2065a82f55114aa28ae99313f494d508f28466847992558408cd17a63ca38971a22cc5088f25a2bcad03451f13d2cc47d9111f41cae9392c2a9847a860a29764e5531662bc8784f96a2a654a522f24a45a98f2ae4d859a4a0bda4a5d9aa0bd28e55ca190f12a1fc3d93b5744f8af28c28c9c8409522d4668a197612c8f88faa62bd2b0b32864e85148f92b24a5e8348bd2ccab0d121e1529489b4cc2cc558bd81d8c52762549e8ab28e5e8b328d2717519d25a54caf9592765e45794d50c57d252ae47c17aa192d23e55c9d94d3442a4b31294ac18cab13a314649331469096e1272a624aa4a8e484524c115e3142acc90a917626d3f0c91cc242648f627a43c205212ea4b493925256c79ae28a26e598a6a9225ab68a4aba2923a9ab2ae5942e8a7ae629e8193d12135c489390a54ac2ec2b5212565b8a69592724f4a2a66173256694a5a922b45295f356484ab9652764cc2ed3f1211745b8d74941dc68a8e1762ccc90d11375243447b16e16e9092b43ccf)
(br 129
(k 9 32 0x27c6493928e62c478b32d626cb083251509b14a9bb5252464d4311528e11a4f8ea1a94e4a28a54ac4545984d0f2344478ac8c91ed1f0192b5881454ab08f27c2aca528427c5052b3345147486b3225e4b693d0f44fa3e6244848f2c24e4335413522b427a62b1e25a2ac2489f28616c4b93f2c6544a09b52c25156b0a10c54f4598af25a27ca508f9aa13eac941352334c793d276a689694551c23ea29414ac6489098228c5cc9ea4e12b1474dc4095626c3a8b32866cc43830a8a242168c933218a3d96127aae829aafa3e10e6a8c50f6624244c12924ec4f8a32c24ac4daca24215d5cc9587516a4b48712b27c9c8c10e91ecb096d0e9136a6855a7a5945706a8ab1121d45aa42634b689ba5a1a2a286b15e1ec508a71825949e8c626e5cc8f9410771a2af94708723c4dd3b04fb321744797f26c5384d9373140f68f956096c584e8ab26e5784f4a09991443d9431365945991f1732beb58972e2a789e8ab30e4ecc884390295831d39325152ec4e495828d2b2ea5946894714a53ca9a7a27a47864a8a11e11a959751922945696611ea089da9a28ea48b0a5a2be9089733c4ad4b)
(br 153
(k 6 18 0x324b194f1ae1d2548cd067952274638c95843345b2721924b8b70c734493855d1929663c93aa62c2a18b18c747c4654111f296a2929)
(k 9 33 0x9e84f2862420a32c25e98a68423cc715350c1046319e2045485f0909611dc9e8ae29a6895f145525371432dc28a2953732e53c6483d9490c69e8a30af60c1a29ba4a18ab18524635cc684b729c454a8965191514a6987153352a498f2b65cc09cb71215049ca3e1d29f89e9712de594ae8c9ab24a4c693b17a28cbdae658d152a252425521121294146949712de55cb287f15e524ac93f31265ca8a4a0fe8f8399492765ec6b8b56442bab993b2a2524c889e94aa98b58c705194aaea3217a304668b513a2644a94f2ae4ec1fc4387328c5789b23e29c8a96e2c616e748c609d89b5cc3f9531922b4a886396e124730c627c609c32f6a28b28c113227c4a9211d23545a85ea8a47c57a820e654d4b1490a35cca093f0ce18c8c94b1366784dc12cab24266cc38928d2464a0ad665c3c84d19a2bc948d1087324754a50a11ae51852941252344578519922b86095a3423a45bcaf0578ee2345689b1560ee40aae27a68446559524a08df94915ea58508af324284a333c29228ccf18c464a08d118a1a455caf192294518649824f8464c48b7a92638a119a3449486315e2b44fb3a13d31cd495b31a16cb885712a29435d152a227d1f031d5d1a22b4a5ae65c45489519228c908cd28230447d1518a464b711515e1ae928a50d1284a2b1e182454204a32f4b321e0c627cb184396e292c983315633c3b98f0a283f10e56ca3b3a156328a48bd18c524cd0be33d731371422865cca3b3a53c4856d10f4e4c794606513ea29392524dd530398a331250c5ba4a9e8b9a2a3422a6db8c708927c28ca709f6cc5245f0a333c6484dc77182564b98b73153b0e936e514a1a8217a2caae8b51922745285598a33c53cc713e0c6b19a136654cb6862a2a8c82ac5b8332a656d732328f88791511554caf0810b590e5e8a10c26cc0cf4954917a7485e99214a5788c95a47cb32ed2b))))))
(br 148
(br 109
(br 131
(k 8 27 0x12b15225ca189f29a4f45cd3f28e2244e49296d286534329156044555713a19c27c6894e5046b84f87530416e5095614e156478c10ea648cd06915614c9095128a25c8a95728219e17c9f8ce124a68d709b3046696a1462d5270a71150e32d41cc4593a29c448c294a3065096e24c33c670418a114e23d8728c204b290f082224a29b315d1a420cb51560d25498230e674299390ba29c5489d3444e4c94ec1566081a4c123c4587510e35c4189b1a22c22acb511429e54cb518e6745395d31e16c5b867a4e4947b05494a3344795330a4f4b287512b2aa3ec498fe61c648d70753041d4690a9114284ab2da16e4e46999934a185450ca18231c498d3256514668d114e284b524a8f8a18a114a2ac538b727624aa3843a7234c34c53a561a63f85345b9473ed0f05721e518b28f614e23c224d30a528c224a92d60f65a83e8b514a5b82185d1a4224c10c95044ad1554cbd)
(k 9 29 0x7d828e478d72f4578b318e2d45753b1674cd250a355c908ab82bc9b14e2cd3926653ca3a562562cc9d8a71ae51c99aa61f69389384ed652bc1f65192b27c5cc5d0ce15e3d86ba666bcb795f27e5148f83d0d2a183e8890da55c5aa8217651449c9f0bb24c5f4ab0b31b4ae8a28455944b87515728c5e53b2722c65949c94b2ae6549f9272662cca68ab0dab089b09b28a5e83495208127c6b8971361d45d8a317a1768795d2569284486508a534149552bc6a45793b12b2244797945423e3e84089d13628cc997b24258c3a98f2ae4fcb312e4cc5782751f49c9d81a86923e4185ea2a5a98213a13a408d127217a25a9c93b23e26c3448fa1e0fa9587195d1a24f94a14aa089e9a51452f44e92b0424ec891611a4294694892bc2942bc9d85d93a505870794e48f8688fe312a2869554312a19952fa3449e8c4aaa02c94a2bc891a251d4d0bd5841e53935a1b4408691743c939294578a312e0f41087d11221c3489d0da2863a868ac20fe25cfb021d2b4e55d06927228c3a83d2c22744e4bb4f450c294550ea1a8348ab06621c5d04933a43ca28f65085948113b16547ca53340ae8f8bd1474f4958fb13e4e4a902a9121b41488302a2cc558352ce1f4bc83aa764e4b08a30815945e89b1522bcc113d13f13ea194717643c624a9857b26664c29213625155507d53409a3ea3e12b2a54108f8fa6096a2762ae23ea18d20d28788790e21ea3820c718d210e4d9a54ac4acc4ac62244ac8f94a0d243c518a71063ecd695f0cc5994d0fb09638c598a327e02f3ed3b0fb47c9f0b3a3e3d88789f16658c5e9391734ac43d3f28e99a4a0af4ac5e8b311e2569f9390f657c96941454b7))
(br 149
(br 91
(k 9 25 0xa15f4bd1668aac26449990f1f64f4a09852e62942f49e8e317661459a8a0b52fd5515759428539052a8e554af0fb34a316b98b32ae0feb38c5939514514b0aa217a8a8528a12a23545695e14f624695655555311320e3022a69eb161aace8a2b4214a5990f32220eaa89e9452aa294a10ab0d2574b295321eab824d554cc5cc5595e1614e455a2ab589f8a993f4f4a795728e454a5a8629e28e53d890bb50c2f54b06943c5ad552ce2264f8fb05733c33d6309f2cc2cdad4943125ad6f21e5445555704919a2ec718b329ec787d3024fca599d2728f8872843f8a99a63044483597a274528bf0bf24a4585f94618f54cfb1550d21f65e8663342f428c9f15ece820ca52cc1069289f20e1922f8b0a722fc4484f9162bc5705713a5145a96521e22c17c9f97650433cd317e55457ae617a16c4e81b05b15c9994307622d5705724a1842047d14e2b4204a517e48445815c7f1460bc8a96f17e41ca78af2f453cfb0b35045a95609e833294aaae65ac644692ca27c878fb16a8f828cbd15347c5587d05b10e45851aae0c4d50d11120aa508b32861f43a8b2aaa5846d41f55555c1f4b9b2231e52c518b29a62ed151b547c3ecda95e161454c8b022c210e34941316282399a115e0d2839390b315d3d26649aee09f06958c549062f4518b182d8ad27c20ca924c1b4d113941c2d44f9071464084098f0a124c448ae1f60b620cd322c1b42b90714631c9d04faba4e5131411f62728f93f2ac2249e88313a578a091532455c515434853b)
(k 9 23 0x578c11452f46497f51ca985ea7218263851aaa35c5789d9c62725982f4fb28ea180bb51cac889494bd322324b69652a624aa1b021c62b46b8bd55c9f1551744ec578b31922ec6b8a328451438d3b47c0c712c5391f2ca38c418a508f9069d9571ae4cc5793e6a82fc6393e838b08a30c157438c6a91a1c6338aa8bb17a568909a62dea18a1a7a2aea28a10d30af28d0715d3ec574ab86911a19d8152cb29b32a25bcb698123e15e9e8a5139161554ad1072d45943455550c3285698f51450cb9a2a1075cc5d96f22a21eb286515e53c8f9aa15eabaa62c622ad08a30c10a15748a8da0da8985e9f62d69089d0832ec284908ae1f6454af0bf4f443c2bcb1aaaab88785197e83a7611530438d392cc9306385fa0e29c448d30412ec29cc12f428d390c12cc24cfb09f1251fc18e9fa0e508568c12aea98b289e1f6454638d71425782241f97a13c579aa08d13e0fc5694509ece8fb15e9d89c8a2a0e8f95614f29665c6888d14614727d512b2929530a35743296d13915e8a9412ca4ec5cd450fb3543548a98f28a4ecc0851a7a2cc930a293b2d45f8a31563242d4d70b53ec28caf151335070d7107284494b355ccf))
(br 144
(k 8 26 0x29a51d1330a6442d4fb2b25e4718c92dc6149695a5b4ae8a6a8a29a9f8a69471f687857d131632be514a097b47c5357f15e16e9693f2d615a514e319e30a9394753c535330ea6742825ac96957534638bf15e62c4d8bb0bda8255d131ae43c53533083674a294755416a2b460a2614d24c698e317e43c4daaa2ee7d8af24e51937163060860ad68f9331ae30e96aaa54422418e2c8ad2d54d0aaa5a5185792d51c2beaaaae604c488fb3a15a328bd0ad5145149b95725a2bc47913295430ae9f628628a5051f2dc6258115628c324d717e31c4d86497a2aace87191f18e2f56b0e318e3049f17344c54c63aae1ae34c5e8e30e3515471554cc2945a8ab2bc67a0e28a282c282bcb73ecce85a94653c514e32ba28a649a92d651c9990f1564dc615130ea5f4d292d4ec5545489b1a20da1f59d0f23043485b9475e426cbca6610751caf01894d2dd8519e2ac345451912f45153b0bd25a5ac5e507574d5)
(br 159
(k 7 27 0x99858c55a0e2cc4f8bb1365dc41c649574ec455912fa23e9394713b49441d3d11f2d696892a66718d710e33c9295d29e4f4b29a72ee5ecac8a531e49c8797a324968499c629c2ed1f09f4ec494cf0cf34447cb33ec2a67d92d14a25a719150cf49433c8f4dc16a4dc3f8a138c6b96b27224a87a960ae54c9b8fb1ae21c83a8613320e52c538a6176339432d64b4ab8bf18e2dd5f)
(br 169
(k 9 27 0x14c26e879764f48f816cbb3042ed150fb35c5283695627a4b84493b21e5ac9ca8a55c14d13c319761b4a386b13e55c6086516b35cb504ed630c116cb710f5acbda0e1022dd3308f0a61ac7f0a6a3e43c5b89c97b41c5145d814a1e7d88f93e0d52b5370d51842b42a8c135c41c5089f1aa5a883a2a69822683b162b4a310f29e49c6b93723e52c8a9392ae1fc5193329c2ec5a93b2bc1f629e44d8b0ae2e64189e9821054d0ea12d5ed431431b4625151132aa2bc71a7214616a89aae2c24b45b9554cc2eca6a8a598498b70931a613e28a8796e2ac34d3b2ae28a9c8c90ab2a453887887a265d8aea4e0970a553464a8a276a18752ae2d51f0ad21e3f85a9072bc2bcb32f434c59946554718cf22c33c16d6122663ce32de9d88716b47c4f89da1e1074ec878f61fc47d450e330ea685a91657c43cd309f30e1574ed132be5ac47cd311353487af607f44cd516313b4e4af8a72ac1822d5132866b82dc6a9064e45393d15651424cd72be5ac27ce32ec22a89889ad6a382acb72cc4b49d95d27a16a8f8e314a534aa95f1ae156538b315f2ec57a6e1a628aaaa6663832450d3b29aa296b2c255c5150f28e0bd15a29cb092e12e5a9390e655c4e8a919a3250724e10751533083a726393708fa8a598878bb44c51889863a0e6789b8b31f6224af09f0c4a76839612ae52c5d89da1e1c62f26a8ad4dc4dc8713751c53c14d3733c13e31d3b24c38c29a4e4f40ca6793d2be2b450d4f44c44ca31372cc3ec4ecaf1a616a899472fe2cc31cbb0af50c2bc6994655ca688a8e30f6b58a79131993ecd529613b0e0cd47c578508b0a6659c458b32e649c2851314d47cb711331c2bd370b72665e844d0751c3ecb29132ae454cf1fcd1)
(br 85
(k 6 25 0x19e4ec4187b0cf41cc197728257cb5841b5e1fc4f97f25a324b18d71ae448721842c81529e2849d88116e4f449850a722b422ca544c6486b9761aeb197a176bd8b315752c0da6a9f61f6a28e3)
(br 89
(k 5 16 0x14b24e554c197329e50ca29771134f47196e2bc9b85b9f63045dd1f)
(k 9 29 0x13e2bcad24a174648a71451c62ee6ccc49f649c4d91302f0fb1b59d075324515652dc5143e8578a723ec388d1364dc4e9aa2765d87191e15e8785785f2fe4dc878bb28c4e41e98726e354bf049a8e34c2599b27a47c419630cf90647c55d131254cc2bca308d0d238d3913d5153b0b5a2634c8393627611e8991610f20c8f9766386991328e2bc2592721e0d6639371f62fc3ec9b1fc4f4d704684e1fc272a38bb0f64f4b198e5444583f93e1f6a290f13b4dc938a2a662765183fa961f6578d72ae67850cd315528a64cbd83d3ec8793722628ea58a2a662264cc7d8a114d28c648690d32f44e5070b72bc5f9811fc4ccc11aeaf841c639390fb28cab8830fb494b7a760f6bd98b13635c5d92d2fe1fc5f89d96d25a584aa9571c68789da960b1a0e9d8d70fe455272d624ad49af2aa5847da7629e4389da1e59460cbf8875e435c5b8c728426c7f06091a534b085eafe28caa93e1a131d570bd24ab18cdb1608d31d7b0a39652f53d14752c355270b08cea4a5e8a59ae5944f4a510759c51d272aa28ec5ad628229e9c97f24e2b4a58d729a96a2613b3ec4ecbb2d62844d8d717b21c6a45f93b0811ec6b9812f22849695544cab9731a138cc5869a969b82dcb09f635caa8bf2d62eca693914f38c41d7913e2763ed252ae1f6a5aee14f4ec6994125a4dc9c9570a296e9e8a70d32fc6385e9ae13b2f427cfb22a17a6a86997655c418c492650496a8e2d64e4ab9455b46a5552f2af8c793b29a41cb594511334c1a4bc88b35e515b719a1fc4950f2ae67807a8389f2fe49c879c633c5f92d17a22c4d9b317630e9e8d529a1fc38d250d352c0bf63c5b8cf2c6138508cf14cc58c396757c4ed9b08d60c24c2fd3b2beb58678fe0bd3554710f1aa57c9b89317a4fa2627652d45028ca28752f657cb71a68391325a1469c87f11a2f6548a399e4f4a59371922745d8a28bd534fb3455d))))))))
(br 160
(br 140
(k 9 23 0x2298d12a2f469833d032245b895aa61827188f9b620699895a961032746105d17a6286396f55c1b66097f19e23c838c75942d45e824c9d31c6490709d35c484b70b193a16e528c224269889b1a292678c69b652cb282dd6513e17a449530c1274678478ab35c634c931293a9a09112aa29531666b4514bd19a122534a51451842a8cca8e624da8c68a29221b45985540c635710fa4fd390ea0e34dc2f5471b54e44dd7509350c55cb329617a3a52b0af982a48629762a617a95a8a06d2f42554934c17a9595719e2868989d2be52ca4aca112314b294b2a65342f53936c0892acbd14a38d271ab1392564f92727e17a3a89fabe13a6d4c2a6e0bd2955319e2cd035743142dd3324e1665749395f17a44c6d97518a6485a8839b62cc5187535c40ccf0b5a42a38ab862a0e9b85a85aa9a24eb297630a594628449a674a7a27e11f3245e93f54c4a97709f57c40d4713759c54c71a4e33c41c9e8af2dc4fc38d271ae51cdb1653025f45189133a1329b97531ad685586d8594c744cbd13255c718af047a8e63caf85daa659c6b8b319e818818ab47c41caf8819321766d8aba3e9fa72818bd2f626c6b95b15e51c498e31132b6638bf2de52c2dd3f16a47c698db112275710d31c62cc324c72ee57cac8cf2ca24c6d8b757515)
(br 137
(br 116
(k 7 20 0x27eb0a8e11e9395f26e1dc1c89d09555427caa94a17457c478b32965849c94f1212f49326618e24cc193918a5d45b9334ec354574c726e54c9caae15d5f4afaca2a6b691f11f13619c558af9271125d8be9ae34c47cc713f2ae5d48394f1a624244a7624e484afad65949c8afa660b749d6126ea685749314a678ae82ecd505329e628a9a56134b703934c5985b99e1942ec5755f24c2f4d72721752d)
(k 9 28 0x9947c838c298213d255331535b43246d1813329099d0a51845952b1430ca2acbe96d25628c8398a15631c5b92b2f45340b2608bb17eaa9950ba1823a85594a1820caa696a2aa2542a54d2dc4c97e2a46088f13221c5596d16633c9b94719a55ca6a72192938938b536a5e82945ea726283a8488b22645553947c2769c93323e20e9e8c913a16aa6aca256132484930951269985b09a16e4e45510740c938bd13b3148f86514d2d4416a455462947354093132564591aa8f8a319e2765b95d45455cb293d2be5b419240c591762a69c8639c616e9f851a56485d9165534264d513a968b88b317e574939210ea41cbf8b70d52ecb18a99ae2d69585b95320e24ca889da2a38c244a527c41c5ad2d0bb49c9999e10349c90abe14a58c5d95513e454554c112429431899093304122aa93e0ea0c252aba2e24e86389322c24ca19662ba0e826496ab22562cc4f87e228608cf4841645297a15554d5f0d20d21765e8a513a264b704417a314692b247c2dcd525a13f31c5f8cd07d2f44f86924c41ccf105910b713a1246082e84a96e194558aa33c5f8bb17a17617a5b94a09f304528608fa33c5d8ea2762aa3498a13e4c86085547f55ca198138a4fc17a3fa0613e9d8c519a2655d14312651c519074546644ec5da869684e88193e2ba5d9271ae25a9f88aa6e386999630b753407e99aaa17aa39aa1822ba6dca797f3549693d4ac891330b3a5a6a9872ea52c54d570d55745f8c4a9e564bf9631922cc6083ed2d16635ca9a7e2beaa8a6863976324ce8fb166254b19552dc5d433c33d675942a84d05d8eac696d12a57539081abea3881a6e2669e828d2d29a2d4a18b71033549f95513f326a38a1a7a9389390327e8385f89f29e33c5e93b2ce5942cab3a5a25a59a562ba0f659c4b97329656d5315d58c3f99d1ae1ae5594717e2a69f85d85ba7251ccf1474f49b95545561))
(br 176
(k 8 25 0x4ea7a36ca1a922fc699750c51ae558d515d2944ec7d9372ba35434a9a2767183b91e2565255315d4fc36c20c718892dca98cf17e1f6558aca924f44793f4b416c95aaa28e17e4cc9b85594627e718d31d223ca4a764a86297529a16e6d8e912d3ec4a93326e4f4aa9661c68a84ec5d8b31524ccb58b9aa633c314ab4ac4b84ea9a1664b5490c91826d86a8e912aa386da2a5786b8d50b7534599431d259c2ad5315323c5d53728e4fc2dc5f8519a62ec6d93f12b1fd5d0db26e8a97a1aa254719af0ba53c3f93f15e1f66b89919a2f44ed2d19d2ac5986a99e2d633caf98912a2ad4d05da8eae81555512a6484e871982574578ab1764e45e8fb36d0349cab945)
(br 138
(k 7 25 0x1c69d9b62aca79731666399aba85aa7e52c555452b613ebd883b1a152558bf16635d1f1432f4a38609762fa518a192734c4fcd513f5c44fc9da6e31234c5d8b31821fc6aaba0c950d2d05aaaa20ea199d27628ca39a916633c9ba0605499240d1f2aa27cb88719034fcb189b2b652c40d3711f354678a32ba51c9daae0acbb255cbf9553ae56d1f1a9234a19772be33c519472e254d39)
(br 143
(br 53
(k 8 25 0x5348933a1064a8a91922a64f45985333233471b521045a8b88ea2eab28bab221125256f2a652c648b7112a69b50e61129f86bb2a2ec3ec5d869af64acc38399b62443f87da7e1c6998a9a76aa836c9f25635c650dab2661cbd89fade638638b327a535753042449e8bf1ae3243a8a52642ec448951ae27cab0c68b7225452561d4a593316a49cb713a27c6399f10e2a69d836cc13ec14a699562bc4acbd0931b6352558d335c1b65b89f98e718bf0a90b2594cc992838ba87533a2ac6494514d2252d14d4dc1c6d494d19a1b4ba8c70c74b49b9454e42ac234c711e1ecc994305aaa6514bb055906498a9a6614a5150312b28a698a2a6e28a9c89592a2de34cbf0ab35ce9)
(k 9 24 0xa99562a64995719250cb296b1712dc22474a9a20e5355f0478cd2ac3552d166b68b592d1ec624628952ea9e84e94527c3149c8b9a0ed483b97112a2444489d26e5142543a9260f66a89f554a484586d17e2545495b296242304548bd27e41c9f16612618a354b707341cfb2ca0fb2dd3d17107d2ec9e95617a29a484628bf2cab885d91e5544c871a7e41d3b05d92116a515532de4dc558d335c29ad4943324970aa85da8a6092d2ea27c1124aa9a124228a50592dc514548654e45447b082524db05b93b1764e8529d25441653d13d5d435c951456743a44ea9a6341d44f94531e4acadada3245d56b0a909218e2caaa32213a3049c8bb29a6354536c2a42c8991823a5a91491f61766987f14324c2f4911922924a869a664e441ca1a562a659855ad627634cc712b21c16b2ed5340c5acd713b0bb1a6544b692b54c34cc713950c969b6cf835d030ab34c5b8fb05b93e2acb590309f5644fc930e94f4555070bb35c59aa61f62fc9e89115213ea48a29769d92e05bb5254ce31225dc6b8559a94ac4acd51a91aa5d82ac20cb72d69588f26e7482ad530bb38c53471a7635c4ad33132448a993b0ab4ac3a4bb3ec16626455bb22d45289cb5235c5d874ae26985b93d14b5146b95720e38cba874ad6c8854c5b93b484999372d659d5f0c92564e50314d16e206a296f1c63245d8a28950d21b4b89991322a53908929a41d43107644db5cc3f0d71825a951312224db18a1266a86b8ba13e478bf0d52ec5295913d2dc5252b0a998a2d44a9d20c29c8c907514d244649392ea4ace30d51d22953705d05a3040b54d121124634448c527c305b50c120631c528b31766249d04a8b2234528c90c21042e98911455c0d5435c41664e8e31763144fa920b29c937554274a583098a5444fc8909f25cce9030892ec3a4459ae20e25c9d8bb5543a539192a282acd513e4f4d493905ba427486aa922cc648db4b455))
(br 147
(k 8 25 0x1f61c66d89f2fa1b6838b3a721b66b86b9675ac5ad371653243ec2ec8909d4dc748c929454d4d2b2624af99107b3a4a18834ec6a48f1ae13e83835cbd3ec2ecbf97528e5354919e4fc5987f0772922a6559b62722725f8c90fe51ce306093e5ccb389917a35cd78ab0fe36c4dd8f1c64fc678b31928182ad912ca1d2a48d2ae813e5da561d27d9730fb23c35cd30a990e4ace30af53c4ecbf13b292af8b5a0e2cc594a799d312634cc947266294668c517650c2ece32de4e4598af36c2fc579211761f66d8b327e5b8cb96b2de21caf9331669baaa17620e558b9959274599650d319e8189b8e95746a4839c62b2a484b8af2ba2fa818cf36c15e5b8b313b36c818e929ea185f86b9d2af88194351d3d0b59aa1aa40cfb17e2cc575530d538c635891475d43ed4d13b1ec314d712b33c64850cb736c4acab1651d29c85e8e94f52d)
(k 9 29 0x8913a6392b0ea2f43ed91155314648b51b10531d4ac8db2ae0eaa489d193154634c550c9eaaa199554b50bb1b64cc4fb220e69f8a99372e256462aba2ba9d86295613e1f438c558450ca7da9a1122aa2a8c50921a429157322a298213a3145a8bb1921744104fa664ac5d8c516a1042a495aaa2aa1a945067a66a693f2dc2868192b152c481ae51a7a2dc958e3071b324a88d192724548be96a5446142b260a064fc20660a562a4764b56d42fc55cc14dc31a9592d14a2349e93b31427c65191182558a6a8a13b1d44a8a91b61745d95111a17e528529920b74f4a896a4fca291e2c88182dd5519157467a565f429223452a862c93f26e2762bc9698a3b2644968a95d44ad5113755c4ad4529a6a8c28294fb19e27cad8974ccbf94f2d64fc5553728e4ada90e308d2543d8cf1562dc578bd0c227a2e84e8e33543283e96a544628a502d54913e3ecc119e2947509ea9227ca89b518a36c3e8a50b5044149375d435c528d516aa68498db1f622c718831565d4468d317e2f41485d12a6343a84119e1245b9b51a41749e8a90c50fb1d4578a914756c5542913613a4a8ab30424d3f0db1942a54d15527a5282e87514a959122561824489708940d450c110312a1ec6b8d31b6614531165145598908a18a3e8cf0c22fc40ca511a0d25a85d4652a426663a9a31a6a8b22aa1544e86092a314ba99283883826d47106176126a989b50d0309d3ec5f96b18a33c0894dc5798929a5d92d28a3525244194d25a6149f0af3eca7a761f65b8b327e1ae34c9d93f17e4dc678b34cc314aa8a39732dc18a2aa7a0b7224a517f5f4348ca8a51525e8528ca14a5a8aaa0613a11262a5a0c54ec5e8a52fe4b5451071555aca89450fa9b83084ea8a4b4d54ace9)))))))
(br 109
(br 131
(k 8 23 0x8f8ab25613e1825a8a3132574a1a4ea998d11e2ac2aa8f9c64e4a3847d534ac4f4cf45452cafac219a2564fc9c9612ba60a92156ab811ca9a2a55c61d7d29e584b195f31c59c5e51511f554af85bac629c679470c625d4517d16e28a23d3911f2ba6389743c2f48f88fa72514aba9a2ae2cab09b116a59c625c327e5ec3056318716530423845156638b0aaa11a20c8fb4e23e53c6289ca7e51c4fca7aba614c48d10a7524e30538ce20c38c9f5144fc27ca34ad25)
(k 9 28 0x7e27cbe96129e55c5e96328e594679770950929c66396f28a1c6b089294a24a7d871a4e28e69863a86286b185588f98e27c4b98a15ea683496a274649322ae2b9212a62863ec454af12e63c3ec55a4a57c274a7055a566382ec62943494a9a4205f4954f05b33c4948f28c25a7d8d29511f65191f43c47c2052d1834e43987da4a23c27c4598e02a1a82391f54c514a9a865f4494ab12d24aeb88782d93e2bca304fa864ac9284f95e90820c8f9434ac3455345450c8f8c22424e54f12b24a6784555329e4ccaa8c4a42584a3a7a256484142a2a3e1f6a18cf1464f44ac9f94523e53c4ad654945cca797d1c6998928e304f90695ac21a554c4b4e34545705723e2844a84ba865bc458a1aa65d4b589f9432562f4a9ac2242538ab27293834c95a4a18c9987318e38c8a892a3e2724949f12b49c4948f8e32669e89caa622a2aa938fb50c50c8a93a0e3494a285d484692dc4fcafac26a4c694727218c4fcab13a5bca984fa4232427d5527a254fb0b738c638909250ee578af8af13a2ec5583f18e624b79535cc4fd150af0911122bc9f12a5cc4987d89320c3187d4ac4943ba9e069a4a554d99f65144e93d12a314a18912ce4548f09ca568782ac8f15e55423ce314d31cbd95f08d3266ed7313d2dc59ca595f2ead58a68956240ae46a8611a5945bd395ac55527093aaa3ec9994b15543c398ab1922be5d93f54c2a65ad9334e554af8ee0e32ec5153908169d2547cc1))
(br 103
(k 9 26 0x1674dc1261265d96108343c1dd5319317c43cbf26e74850856ca12ec5f9462c65ad674ac0ee9b8e626e4957909b965272354339bb32622cb5a56534bca4e0c74dc8f06912d09b902908a92965f8a12d44b891142264c487497912e56d2511e3b8b294916a6250f08796528a95ac2156b982fd2b22c1aa95906116484b70e92c2a982fd2b4e420c9b98e18ea69a60a322c9b97308331c9f98a1d231c2fd2118f59cb995312120c494c52f214734ca491e5349f8d153c4e4b094914249cba8972a65e4c395f2965350312713d2563149ca064949b87329643d070bf4cc18e928991562ce322909aa2ce8a851841ace9593f0be9aa818644d524a1dcb78ad3444844952d2dc31e534ac92b4b4a89212baa98689392844aca8a0e1033153d1212ea57ca794b206344a895320e2dcae94d5e45f4355254cc35537030a1a4830da264999754b4de95f27e41d6726e14cad8ab2a22844fd25584142a988f0ca2244957d2c231e6a854899534bc895865274355372a22ea9082d98a16e5286aa6618e4cc2ec774fc484ad3a5130ad24a2444dca2a1e2425a8c993e16e47856a7e242898529924e41345aa9216e4f4b29492c24ac9b8a6a266889093940c14ca69371561cc9987b2ae23c8985b9a24fc499033544844fc9f2066284e52b41cfb)
(br 91
(br 125
(k 8 31 0x53c8f9aa2a4418b514534cac96319251cab830b1e604608cd0d34e45155103ea5a6dca308113a5c4ac95131e324bea9e17c57a5628ab38a2a7a272274cf87b10657cbe88f12b4f52714514a5589e94553427c51457a56928699632ae5145551f38c4b46a92544c998928a791e28a878ab0ad24a7195714a0b66284e95e0ea2ac2593d0ae352c6856ac63228789f18a5e8535a93252117529a2d4939452be594969470ae5542b51f26620495845aae11e87890afa27ab090704face9c8a292d3544aca789ca3eb884097144cd1)
(br 113
(k 8 22 0x15317c4acaf09e2fc4e88f2a227c2494d5549991f0aa93354d452420a7189454d10b54fc9087b49c0768f9252ba454c3890a4e4ac348994f427a54d1f11f34ca39571a54cce19872de4fc9098e13954c9e89f1461ed1312726648454d1314624e4853d1274544956f15d53c49413d4f27e49c9e8ab18a95afa0b7a56d58a328e67c27d8f0d114250caf2e615e9e85189f126275131611125f8ce91e11e9385fa7e24255a5a127454a88d32724b49295d2ae4f54b)
(k 9 28 0x59438e29c8a98f0be53d2b2f24f4ba95754cb094d11e27a0a6a4215f22d4513e1066a963326a99652ec689150c7554b594b2ea8f82ac49a569c8b292b494a894eb28879aa5ecb1887b1e5aca194724a9595729a59c4b91533e57c9e8af28c3148f8cd1825f93f04e4612c631c558a112e5d89f31e68c9f8958e629e9e95d18759c4785150f2c2554be9752ae4e4a58b796529a55c399bb2be4fcb091527a17c47a5a59c4caa60e92425d93922a4f49285f28c31d8310f11e29c8a9262fdab13d41c99835431cbb0d631e459af1562fc4b94b6ac5081852125620c2f8a12be53d7d38627c29ab29212a2454ba8a6b525e48f85ed434f43a5550bb4e4484ab0e918a4e4afa7e41c2ad570ab21e95aa61872be5e4628a89d23544f91f22a126ab90754c2f5392aa494998f603692643c5f9c933a55c55a5a4cc92ac213e17c4b4a112e4cc3d93d2be1aa689150c92fc928628449062844e8472be4cc3d89a2a627d7d07317e21e408c72ce5e8ab28d1306312b11520c5589f30e16a96841abe5d827d2b5f420c6d1211ec5193349c23ea997b1062a651521146584484b097e45443d4f055aa6484be8bf28a584a3a7a27a96818e3da3e99823e6aa4249c9e9612fa2989e925242ae8be90f15d28c68851ac25ec28d6713e8982ba748a30ea564be8ab484b29152aa5849c890a4a4f4a71212e6151484348a12b247c9ca1e2c6aa88aa8a5f4b7851a4e096398b78419d24e55327a2c643c9683097e514b59392262285394f23e2fc9e9532aac78ab4acd3)))
(br 61
(br 113
(k 7 19 0x11f34e23ec78a312e24a538c39c327cd782a4688a32eeaa9a62ac53d5d1492fcb78638649a29b8495374b4344fb09293e3249e97d0d23048f94531224ca68b394329a9682b49f3ec47c698c517e2ec6396b2ae3549687723d210930c927c484bb27215a5f95523e8985d85f4bb4844c89118a1d463cad1422545d4c925a4e452a4e11e34e1aac79772ce15c53a4218a9395714613e2f8c693214e8a90714f4e43b8bb98e4cd03)
(k 9 29 0xc92f23149e89d2965f4a98a71d258c43d371212ac3a5452a24e4aa94d0bd494a484b53714344c46953143584b2844c772f4484a7a9a29a4b95514d4f42fc4f937137344b595528a58c57d434942a69b8d19532ceaf94e08794624cae9890e6af8571066389685195f2423b97718263c638a72d68189b9250570ee2f464a2631cbb89f23c24a31c458830e94b52117a54cb29552fa58464828c9f44cc5074a6e28a8795552417a898c52ce50ca4a725d850ca6a422d4b29392aa494af05b15f18e2aaa1a06302495371252fcb18519928a814d524bd0a1a8a23521074abe9e91514313e928569a232449555272286b581067489f50c9c88d21e1ccc72ec4c82f62954324214ac99531434dc879132ec2ec44c5fab22945789513e419aa52d1f0a497d0a4a429b8b0aa62f458ca196b2be1dd032ec1764dd43326538206524bb29a63c2b83f3360ed3714e50c579469390711f4cc7d8154ad1aa908ad3049e91325a5949282d8790ee1b5590c11741265d8bf11e4686a9461d424c5d9452a65285f9225544c9151420d228a4985d893242544518ab28a4954922627a3b92d1421762694b22a1d4b505497e13e608911424b93908133429235490a9a1aa9396b25a4f4508354fb2be4dd43137584354bf0d54549c8ac96b4944851309291e5283a8bf0fb24ca32f420415a7d93921e454aa93324c4b8a51564a88f93325a2044dd2521e1025191513744cd10969f663c2d45d89f26e29e74841ac69086712d17624cb594d1dc3a515272818a2874a9a23eaa8b1a7a28cae97d25a11e0ec9e8a34dc2a53309f40c4949ba2a23e9c8ab31cd3))
(br 85
(k 9 33 0x528af2c25196f4b4673144f84f2be898c914229c4784b51318a9f86491320c4e85faf20a322a5f8ad11e5e464a6e22aa8825d251aa24a6084f11e2b45795119290865cc75145f47484f2de59458463226634568c91425e447a7a1d21d29097915e4985cc5198e4dd4908d60c0634dc4993f2fcbeac625a20e639376ac41c9b93f54c4549e94547c27a8989b9612925152b40c44c9092d53464c2fc4f9214ac2fc3393d2c24e4488e915a284354c744c44c5f9452421f8af062a2620c8f09091e8182b43b9634ac4986aa6eb58c494d0c544d53092b422ca184648a13141cc570bf57c4194613f5acd392b28a8f97617619f4dca392d2062bc4e8c915a5f4a998f2be4e4a316323c2ec8314229ca68b9a0e47d270c725a2b47493915e524a994524e2e292a663265ac9c84f312254b28930c24f48194f0908bb14c33a2654c3542f45da3e4e48a9272262268189323c47c4c8a90ae4e4a38912660bca496b2beb984f89091e53812c4492d07d29c8f93e54ca7a5608f15c4486128c29cc734c7d8ab89523e4b42b8671320d24949f18a5843046d1aa28c304930992bc18a4fc9692151c2585d1262946088123e5cc648ee2844ad3909513e47cfb0d30da1f6578c106d19c528b50d34f42455708f4b48a83b8c1574454abaa62929c8c90c123e9587d92128c5095229a53c2bcd508f3ecb0889a9652419caba6e8185482da4a24aa491f41ce3)
(br 79
(br 113
(k 8 32 0x4949b8c52ea324a891515a50ca68c728c4acaf0d240c9994928a5bc9f8aea4214618e928c52de4fd7d029a4a2d68a892a72146b389b95e19c24a9b8530ce34cc496728ec796f27e9689294326459c628484548230fa5f45289d1254dcc7a56344770c550c254af12124c24225a0625a9996f27e1261dd1335450812d5547c1aa8f91e2ba4fc8fa0e2924cd4b09906a97e1aca689d19a34447cbb20625825a0e44c4089309129429c5d91e324454a309518a9085f8552b48d08304bb1e5189ca8647c4794b26623e8393f54c2d4908d127e324fb)
(br 165
(k 5 13 0x5697a1266895d2f64ccb59a60ce8993f20641cab8af)
(k 9 33 0x6b2ca21e478c52061029b85248f0e4528958be5d8594bb18e3392d01952b2ec9692124a4dc57c8912b07c5f9d225425a498c514a51caa8c10bb4843a52b1a2116176a99aa1764dc8a95512a0f87495557c928970bb093354bf44c40d0712b23e344c915a2642fc6296124a1b4af9752aa534a484ad0f2fa54cab9672beb2895a2a344345b71126cc5683592a31e0d7b42b5b3a5ec4e8d12ce54c1cc818398d12062745b55c2ed5f1616dd13043c9b98e89a0e0b64c85fb06518608b3a266bc8796f28a354568a524a24a1d832e5188d44c5b11647c8308f92b22a5d8670814944195720e2b4908bf1323244a94e060ac654c2fd4313f6148192d13728cbb10f58447caf9a22a6594a713223e4589b89ba423049c8afa3e344b095529224c4cb56324419070a34ac5689617630447c531aa55c9289915a41c1aca32bc2269090f4cc3152b1425e4158492925bca288f12b48451d150ce5546085fa4a59c514a9a3e0c143c970672a628d5f0c1a4a9b8479925d8324532bc0d514c4885b28a29490976494a72ae20c8393312a3b85545f95314a66c818492fa4842bcb1a6e25c3389b8972d423c810af2ca60815c6285a5185fb6624a54d5f2ec23cc912a4cc41a4e3ec14c498c7146114112499aa1aab5828c6a92644c9392a08923ed9896089254810bf5e43041694e1f6c4892afa0478492f48f8d1142484518e90aa448c13421cc6388108924ca693908aac86a84494d5144d0c709228c568bd2944cc4a99a08f9aa5e9213524ac688a529a264548a11d23346381d97e4e4571511450b4b50d5182204479762ba2945a92d143484478d11160b6668bd08f2ec8f8ea2925344e5895541b34dc9695128a23c689272a62044985a1028f893aaa5e51502da563424ad430a91dc16c5e91e0ca2283b9460bc204532d61d2528af9132eca387dac22c629cbf1ab13324ea4af240c23cd1594d3)))
(k 9 27 0xee3550f22a4fc2f95f03b91a8f8af8772b453c8f86a98e4182991f28a15d5315f19c1dc5194d4f4819761032ec5f9820bd47cb58bf1422a4ba9610ce28c9708f8bf20c1d8bd0da22c39857112254358a318e579571320a1a925d95525a47815c8f0bb2425f8cd0bb3048a8beaf23248f86713227211247d4d24225a2ea909d22f250854a7e1526093d06a84e484be9a72a619c4787728cc71211a247c4553f2745849744c2fc8789715a514a98af1aa9985794e2922a22860fc3b890946879470a363c1aa5f8a74e450d150908a70fc4f4ac4b8538ce242af97911e5345243454517a4ac23d631534845257708b2fc69c7715315aaa98f47c2fc484958c747c3391531e2b88f96f2ca11a609472d65842b9152965f44c8a325a9e84ad4f40c4f53334c2564544ad3d44d070d7a262843394528618e28681a5a2aa4b45fa2a1134b48f08f2aa469491322ae9f8578ad0bf3549088f2964e51f0c119225c9f8a941ce305a9523542d83052b2545e8698ce244aa93912b3348193f1a24cc4b89d10319a5794719244cfb))))))))))))
(br 109
(br 142
(br 131
(br 64
(br 135
(k 7 23 0x252c096118127a9d8c1176246b787f11abd87314624c16e4f57b52c8689492d25e28c5d89323e5acd328a0bb5ecab9452de52c658930c625c3f88d16126d4913b4fc34c5496328e5ac9fa4238c2c25b8d3126126908c91292844888d18228c4baa62a6296b089e9c660496a320d32dc5a93b14625c9285a9aa35cab89b03d2e42d46d13b52c4645b99632551)
(br 79
(k 7 20 0x1cc5a8972dc771721724693f25a5d89105da765489d8bb4a452c651511fc1f66a90e14a2d44b0ba8439525c8c729a25c4a87b35c18e549362c26686a8a8a2a6489d82d851a3e5b9820b91c4648cd11a304ab0c38b73627d8489562822d49d906276bd82d841af6a58b08a4a5e505231552f612eb596725648d9f1611f648d2d16116e508a489faaa90a4e2064fc3491f0c135c6389325a32519)
(br 63
(k 8 25 0x40d4136229c928a68ab4bc638c116e61c305452522e6504cb1412f4504e30b094740c6b91530a554b394127a25eb9a9617a192868c112719cb395115366cc2aca0c62f44843d18e2d43c91528a554a0a92604ab8718ab2e654cab85aa0650454d2925e2a6555214fc53c5ed032d6334c09151c6544ab93f67c4bc5b89b2ae2a46b8bd33e49c43a560cb58c2dd531361534aca33061467d852d3f38c2f4d30a90a631c564cb0a91c4718c907135ca11251f6146be9732ae514c18bea4e27a5e9192aa6042a53f40d7f0ac9425e52301f03a96e21c5cd292ac2b97730e24e2d8c09422967d85ba8a2f6918bbaae19a29c324659462dc32559544534bc9a60912ac5e94d4bd1f)
(k 9 31 0x909362a438cb71264ec2a4bb08716c26c912a62068c85ba962a6a2957284608bd11a2a42585709718c5c84b8910e65d9530b752c2986b0a2a06cd85b9271522348c97b28e66c32d4b2a6418279262064da7e2f654c2a4b99214fc4989b35c58c122a5a7e54c26cd72aeb785b92d23240ca589107135ca08971825585b92d1923545e87919607e4b99f1ae24c354a92ae3345a89111a26c93a560872ac2d49728a16a5d8e311a5ec671832763b82e5032a652cd313b0cb2424644d87d0d62dd3f0d50f619c831f6242959771a6538bd95331c5192305194e25c2ac9112b07e5d8519ae0ce1924b8912a4a288c98e19648c4a96e2a2524a78d52e61125b94525a908bc9252924689393b17a1f65b8a93042a4930959762ac5a97b24e2e46487529e1ae49cbd093a462ac6494e31c669420973ecd313609729c2ec7724654c2e4d30e607a25c5d8a72dc2f45b936232292918d31794844893b0b66385b8b530425cd713d2f04496e1b448840cbb4646585b9aa3026385a97a32428cc10ab0ce4683b94230255c604b50d51b4658559ae302508912a4146438439962ec3ec770b610e338d749c12a6095708c90e11c8908331c3b8c919a2825c8548b729c28cd31412346b85bcb514a234354b91a6a8832d511a64885b828c0f544699421222d469a4e0f8931290e621c5d853a5e2f45953b1ae10e2b866a4e3044f02d51924e564891812a460848d19514c4866aa234c21c6b92618e2d8498da19616ea294228a10ea894e324ab82b8718bb21c5b87b1a622c508930b6388154ab14e2a4910fd1f))))
(br 163
(k 9 30 0x30459cb089329a27e27c752522f4c088b0cfa7e52d4113f63c52ce317f2ae48c5d94b1844a4a9a1e4b56d1615bc5b43892d1929782ad592842a4698cd16a494a28a51426789696e0c525a554949492ead287dadea78698b92f25642d5412ca604668bb19231a5487191a314594b0a1e19eab94516e28490ac62ae2acca92916a504b08cd1a613f26cbd0d31841c4793024b4908b714a2585e81c4468bb5b4750d534c5494110e64c34c4d9162da679450d32ac2344d9c65e42a4a129a4889ca761aa2e4979451214fc9293b18309f2ac27d4927e4ecc11212dc21c969814a4524908910f66745e94f32a21ed09651a15d460d7907f28c6a4710a94ec6852d051a4ac08d09ae324a114f33d7b0fa958b794258cb389f27e48ca78e30e240c4187192a14296850a1a24cab86987d21ab686988a956488bd86d16d2f6234c127e14aa08389222da4f8cf0a12dc2ac9529a4b49b05195638d810509232dc284949a655d2116d35c1f45e8b925a9d85e8b91574a4b685cb42604469151223c8a08a5182554878bf86b9726a8aab022d44bc95242252bc8a116149440cb58fb27655495a7a5482691527a43471992c48182819414e48794d2b25bc2a491ace4bcbd891a9214aa98879c617a2d4549491e4b58608e34f45053f0bd4945947114160496a321034342e45aa42206ab86299a2441b4c91392564bc950a321a15540d2121e5d85a92b6043244ad0d5945542ec2ec714346292919a2d53b0bb1a64e48a95512e4ec1446996a33450a9209da5612a6987b136604a12dd51)
(br 75
(k 9 23 0x1f6a0848a06a78a0ad62829596512752c53d4912624e4f86285ba9e9d8ea4a4b291527a544c094b15307f4ac910d540c9d8818f224db112b0ee24c1129d93e4f4538610f2244b994614f3044ac895141274ec8c93e53c9e83fa9651432cb759c19658cc792b1221aaa4a4e24c3984fa7616aa595225614925659d8727d9f0bd5bc1c660860a8a1822f4b70b51c46685e8da4a44558114e29440ca92a20b6514610f232458ca29531c624e4f92b14e4886585492638ca4a429f8a985aa7609e9e87b17a5944fd5907d2b22f4498b613eb084fa1a524a583994f2444a45d93b20624c3d8bd514484d314627e634cf8b512224c538952925146990d15218cca8629922f47f28453c5cc69a8a4fc9e9a71452faca8910d324ea485cd9529e3f817aac9224942dc69a8aa58b6891534564b28c92f235c938b521a1c4b094d29e28ca9a522a624cac8ab29a28c5f50327c2a6a59495441a6a28a2a9628ca689127649c18c6b529544fb062475245194bc28aa582f52f54c6a9831294fc27ce327616e244b795925e524a989511a3246aaa22ec38c324733150f)
(br 185
(k 9 27 0x1562e42a4bd0932d42a4cb25212f34cd50cb1cc314e307f0e22ac771511966b8564658e22a4cd0a70870fe5590d2522e4c90672322a41dc8719e284b18a28b52c6464931c629c4bcd32ec4546a8b527635c658c51522542ac932526089790f33e484918bb16a304184a9123156284890508feb183f9c632c196878e65b85a8e6398fe24c6785b94243ca90ea1dc4bca729219690865b4a1722dc4a87709619cbd0b706a5d8508668ba19a52aa21722545d9550ea1aa44ada16d2a4c916d16a3543b8a7176488548548fe6083f86a94e2dc5590f1160fe4a88734c1fc4acd330243cb393f07f14e8185599e2dc32c6a8a716e2982eca51427198a11f18a9f8a996e33c918a9a5e5242dd6714d58d190a589095633ca916a6b87e276514a48958c533c1cc2a53b2aa9f97b2ce0feb18418c62a2ab84f33663c1cc3f9f61ae29c6797740cb78398b71ae18c539631269784194518212b1fcab1262d8a0811a5e3ecd304192929a3f8950d321c67867a7622c4984f0ab1dc6b8a754c4ec1fd3f38c4ec34d0d0b754cab93f1c6878d628c2844a48696e5b48c88d2ae544488671411222843f92a35c4984494e19e2ac508a70ba5a8cb1510e6369490d3196908284d32f45044e458d3b25e868aa88a1b4225212920b7294950bb2348a88697a2065a94618a142a899a1c62ec4bca99565f49096f0c54345b48d14e4a466992122524244b516e2f4909aa0d224a468c91aa142628cb17a2d434c930a335c28d1908d254235150b50872ac9130455)
(br 169
(k 0 0 0x0)
(br 196
(k 9 32 0x1150d32844986702d8ce488e30a12ec284b50a132c4e5b1155127284ab91f27681894b020da3885ba7e1422d45caa208d2842849313e6044a94d4342545e9aa0d32e421cab1761c4aba8224e544369150c264835c9f9421c45b9a530a3545e97548458424e4fc9da069e89da2a5e45844d0d35bc5e5631412e42952307122a6a89ea425482848a956196548752522e4cd08d1260e4279552522422dc5593628452c5ca1e1362685097622a5484a93e354c11fc488bb27e18c3d8c73163ec298cb1162dc59c9510e29c5596b13b24c5e82e56752c276d6aa213e504b08ab14eb6891a4234c52c4a5632461d447c8719e4ec6b84b24e4fcc99570a133aa8a5616e16e9f9412a21cc5299930a31cb6887126718a59234643ec254c11a65e4b389d98e1826b84a89f58431c5a94517a34cbb1451166584894e152c089ea421aa3355140c3f09cb422d6284b79552da59c38cb52ae1764687188a9e8609aa1568a88a8e21822844f92a5342ac4aa823423c86093d484254c90d5121284610acb423050d0b514f48464af22721429d92d2ae5045ea520e2142ac99a27e55caa915252534b6b02176272868cd1aa17648aa22a8608c717a324549ab0e664c6684f2fe484ab88f91927a554b69674fcc5832e9fa7616e7d8bd0c65ac71ac666cb78b1a1e0a94ec2a56324c4ecb18a933c156305031f69789796b1fc4bcd319d0d31fc2dd3b3364fc3186995620c34c4b4ac6b0718a147c639212562ac9796d2ae0feb185593e1e42f49112f5f4284cf0a116a9490f0c748ca3)
(k 9 33 0x4ec58d3f20cb697f31e5bc3f98b2d6464938c98e33ec28a8191f2522ec318b719e5bc7195666c2a25b4a092717a5249fac69584ad6334c34c81a5e08b0d6514d79772f609f2ad3b12d4bc658c71ae29c3d96740c2063596d2b2504c59833ec27e1f8c60fb0fc5953f34614c6b9552ee59cc38fe13b5ec1f97f25268cb695934e53cc19060ab60ccf06bad621cbb97b1c653d9b0cf29a5447191f17691891ade18a18a3587f11a32cd198b3063064194f55c5bcb6a5613b0fc9312f10353cd3146122448ab0c65288327e151434b50e30fc5bc8709f35c3683ab0a1aaa48930d529c2928192f4643147f0a696a6584491a16a5e88690333c5b84884a98a6380c55135a6846a95729e5f4468bd2de4a4868a73241462d45baa24658104494a9082899a0ea698a4895ad624cb38bd18a2b29c8d313955cb79422724fca2881b062829d8b725624c698c18fe2ce9187dade272ab9822ab3e13b58c4d8979f655c519832468794b)))))))
(br 106
(br 125
(k 9 28 0x9389b30429cd322a184a881964b89b1025a85c9465ec638919032ae4ecc10bda5e40c9da4e448c512a06ba5221c6388b18a11240a9e494ab95217316e4489513928c49b8614e48c4b89189e31d4912e5485496e21c2d87b0e620c498a702f28cc485c8a70ee21c65aa222c266548a734c6386098a2685c8a3081146548c71e443454817ae25289789514a64828ca517a254418930b61c4b788b0632ac548d31922e418c5594e304438c72444ac2a53b5042a46b877322504608b70e34ec93aaa2761725a8c713b2a409a9d98a2dc282548aa9229685189b12e5c4538c71022d45b94a13b40c3b90e2ac34c16d272a29493e0ee102134418970d225431a06314608c719225e558bf90e2dc29c5b16726652852897a9e35c930978c6658a697114e2a4d38b71bd32c13d8533e5149295329221d55099ac24bd2902a52732c4995716ea08ab94948c079585491c6294b88ab10e4a49f1fc13431c4989f09a2ac5e8b70d35043f0b3922c887d0a31cc0a469b12052294b91922e60a4c103887e505290a95ecb68112ba8c1a061fa4e16a134cb8930fa6246989f0e232448aa22b2504a294924e2f2aa8519555444a9021220a42a4711021024f8c91e45046994d33a494b697912627cd69511021c45c4b508a1b4a498917a2521a4c11551f02a48929aa0871115204504c907f51c2555117334c32c970b1a664b44553b2d45eb020a534c14a4496e2aa5186589112a2f55110d624545671395b42957b09c9465c8c90c496d584bd95328e5fc9291f16123e9c92f2a41945b92f2c21823b92d27d0f)
(br 134
(k 8 25 0xa88931c42aa3897647c5e8c71473041c8a70c614e5b8cb11f25e40c498c71962bc558fe1562aea59332565bc9b0b728e26c830ee8f88b14665c338392da18c8193309535c5e8a393632c5b52f0d71023f8948812561dc14997305731471961fc2dc8143c1c6a3851c892ac3a8a731427c4d92f29e03e5b8608fe184948c518e23e539a61822944ec9f15e43c3a88f8f21fc9c8e312ac48ba8b7034d61292c694d3043144887a484308a504f2aa2bc4f831a5224438979106484c4833aa25a897a1e14a554cb0951023687925c5e4a094d2526483b8448c10fa4f862a5e1764bcd71031fc268608d224c4bccb0a308a1f452cb52de27cc48cb14e8f8a398e2921e45048912631c6588126c314608a51366984496e0772440bc9b16e1945397a14b47c658c72b235c448b713e8786097932455)
(k 9 25 0x28e9388187118a3042f5274fc49c7715e2462e6a7a5e43c3049386114a25e448b917a34c225510b929d3312713e1675e48125e9d8818b3a4629c83026c8921e40862aa22bccb15712916e1822ae1f98a9f9a132254ca089dac22fe585512ea2964fc7d04f1ae5cc5e86718a55d6f1465acd712a1e4cb96d0d248c538590b60e618a5184919658c5cd23091164770c10bd0d2244c52764a4388cb1f4304631262b25485a90218a5ba5e17a1265484f2ae26c3246089215238827a5a2dc3eb160972dd6704f49c09567cc50d749c438488fa0ee4d89d96e2a49483e9264cc2826292e4f83c89109b5445b85490e1362dc7d15132425c4d8aaa6654c43a4e5789d99f15221c4b98b3122045c87d13b53c9497317a69a560912ac5787b17a2e46383908e304538304d72a4658b996e524314608518c1112548559ae14a5c8b50bb156b68c492627c5384485d8b91844989f16a1c4c4aa20e2184548f22ce12aa89920fe29cba87b1262d4c494d0e227c558cb15220c3142ed5165c910fc38c1f8a713e304519332a69384183b8a72444f81f869122609a61561822c85a8a0976a489699614a6385296e34cc48a70c11b4228bd0a724c2f4790c127c648aa1462d44a8c71972dca48528a312627ca487514e1f43cb0a194578555972da5485a9c634cc4b021122dc9f9970e20e24f8294891465d8793126042ec4f982324488418611761ec489490a6194288c90fe2e49395216a6586b97a11213e5b98e0a95ec9307713e6985b8c110e2f4224a52541960fe5b90e3243287724e34ca72051f)))
(br 101
(br 64
(k 9 28 0xfe25e92ac220c9da4e2544ec93a5614b49c5852b266664c597d5fc49d3f0a543c8f852a1a12e24c2591f0d2719450a10fe28c8b03da961c64b83590e0d22989591f20c154b31165b828d270b525c25c7f2ac2c214f1fd510ea2c21096a06a529220b7284558e60a5244610bd16a25e122a7ac252c4591f0b54349f85ea8a818165590c196650893156668c088b19a6384950f14e5241147f12531ca792b24e09da5ebd96730a484bf8a6aaa5046354f17a29e3e8328da0ca5e57525a0caa4892a56b08638ab16e8f85583288a2e83f8e224a1f627a43d4b1734ed6117b31c4cd7f28224eb387da4207f3ed0316129aa48c492f27635c93a561294f53f0c716e8f8928488d62245b87d2acb52a4554a29921ae21c49ca59412664ec979490e34fc9716125438c55a3e2ca868c728a24c87982182122074638c11ae319330651341351f1a36049f86b9750c229c458a212a6482884887368ca911f1522a2489452c225c8694a2fe28a1fcab16b47c8799b25e35a321522965e897256142a8896a4e25e8c8770bd21c285450575541d4a71c64344a89115524e2a4c10a517a4b45386112a22c668752dc9b)
(br 75
(k 8 23 0x2d6b39250b32da2dca29510e60b749533050a4a9f92f12530464a5225e4f4439753025ac9f93b18a90839839a4a26d710c540c40d191195244bc4f42a5334fc5794f13d52c5adbd06b5842a49fa4a31205892a763ec24462c712943eca898524e94899844a9e90881881afa4ecc92ac2ac9095525225e7d89494243c4cd671272a22ad4b0a2ace9d8a892512629454ae224e4ec7da922ce648ae07f25e1f4ab1260ec20d4f36625e5cd4514661c1dd6329227e90ad60c25154f1894942f47d1cc4a424a949662b8244b313c4fd930a333c53c92890a7e99816654929074650c512f5cca2a760a31fd5504326657a560ba1c43a86487621e26ca12aa4ec1ccb704894a5585598213352c9d94129a24a208b50ca9484ec7d292484cf0c11273246710f23249a1a1562bc2dca6a7e2942acc914d43c49c8730619294844a4226652c9e9452925082bd2b4ec2d65c52b292a782bcb5494e3)
(br 185
(k 8 20 0x2ac2424496a0ab4f462982294488488951163147d8ea18a3284a4a118a224cd13d1427189e97a156294719791668c88c992136254498b715e0c63f85b97a5484a48c8932fa5ad33242584272a79f65242ad2b30e1062dca68c91824cc718950ca244a8ace31638d031191423143b862912494a488aada1d44aa5e16e18a81a8a1f8458c919a3050d054a663043ed2911614e9d89ea7e27e8185b9c621c2069793b33c55c1fcab2da25297877182324488e32324345388b10e5788ca8a358c12d42d4910b62cc538a5067194308be89128c54529089484304730a52f426c558a34341d4558a510e18a3984da1a2543089108738c53942038a1e55c9f9212d48b06902d95662894912668609212a24a4a593f28a6481a4b52dc55)
(k 9 31 0xab5ac911921d45289998e19c2d8570f635c3b8b314e24c4588731e59c4348f95e23ed9855aae33c40d871194bc58c831674eccd88789511629c438ab19e6bc9797723e664a290310666cc397f2f67d8434818a930662cbd9f649c448c5a3e4fc3ed4f1331610d67d9154a43054535e1264ecc7094a6692835d3329e47c1458b1666bca290d3468c85dd3327621c939af29e584b397d21a554929c62c229ebe9452824bd2b0b592727e1f893a064bcab90d2f643c71b3616b40c1f89db06c38c18e32564185187198208940c1f4c10c21124a8a12ac2aca70c14a449871916129305150538fe22c38c8921e66860a8a18a22a6098e22a2f44a86914a1f4909453245b8aacf94b018d2b282555630509568191f30614a2843a8c938c38d0f1273ec4947d96615231c578b324238c7315143410e509631365b84da8a1665e464a321212ac968fb2c6464b89250e34ac3ed0d14f4ec2d53f0a11c66689ea1e182a288c8a131c53cab93f22a514a5873136678b71540bd49cb18b724a4aca88591454846690d284b68a94a41c693867ac627a9f95711924c6489e952206978b71663584ad7d25a61ca698b0e347c2d54b21e2c67d8752aa0e2284a8a5216a4a4c10a149406648a32296a289793f27640cc70e315e20cb70fd89))))
(br 91
(br 96
(k 9 26 0x106b98a94a434c20d2b22a504438954ec4ac1ac4f0e621c21c7f2ce3184ed4f38c21cb311a1c65d816650a569f89d97309f1fc7194121eb5820d290c62ec9f89510e2cc46a721a6a681661fc46b125cd2b24a5ec408fb55c1722ce3986d04a19ca789295221e51a762cc4d07d10e4a4298712d43d8730fe0ec890da1424f97104a0d44944503b28c8a85095217138c38d2b2545c834a1a1f64695e0508d251490a5210e2a8578c6454b297108a19c1c94d13e2344a88109a4d8358b307312b266949230c63e93d14614c2848d12b0fc2cd0f0aba569f84092a12a57814cfb21e5eca78732464484942f09e12c8a93d2ce32e879230af4ac9f93609fae64ec398af4ac9390f5ac5d97a12f1672bd2b21e27c9e8578ea4fca783a96631441a3214d5542352509538c7d8b317211aa28c508d1542cc6290d2aa348578ea2d49489c98924e5145d8a5a4a21a94892aaa2a4a112722a2ec9c8a91f6518c493e0a61f4438a688a3342cc5192a1065a8948d224e928bd1292ac114a92051f)
(br 80
(k 8 21 0xb3a7254c3d8578c74342bc4ccc71fca58a996a49c5385e95238c4b8b19762ae38d6b14f34c7452301cc7f6049993f2a26545a98518a5149699329e52cb7a5617a0d4a593f2525144b81550d34cb30d30b792e1d8c515e076638a313e2ec3a84d96a07628ca70a5246156b989f0e22ecab85a98a17ad28af1a54a44a42f5610e62bc679792c61c5651750896451f564514948892a22049089514e47c1cd3b18e0ea5e8ce9765e47d16527a2cca907b0d696a5e18e4a4a7aaa0cf0d31f50d059a1a5e8a310e21a578a703d15e5587d94b2042bd390af1cc4a4b90b53144e4c712b0aa5d89f886a664eca29391274f51f0a310d34c7d96b12b1454ec7d8af5cc2e52312f58c31d3f05514a585850ec31c5142ab0a1f46107d0ba2c6948678da2e43988d2a525)
(k 9 25 0x418e331c4f87147c6127a334b591514e43cb1976cb809263b2e2825d92a28a9789986690629c518639f658c7194d5ec9c85aac223e938348ab55c5d82d1536643d8a99a624a638b8a2a8f8a08fa0c71a561041aae22492a560d258495092a3e28c4a9661a65395219a19a5a92f11aa889b0a516114a4ac8a95221a388a31c627c5a89b0ea2ecaf0d315e2ec71a4229e4eca89210f24f4a287321a4642bc9da562de4189b33c38c7d8638692944f8a313651c4b9213142d81125390258497899a1a112c583529a21e0d64953310e54ca888b12a48c698cf1462bc539f6314124b38a315725e7d94f11a0fe4a87db161142a87518a07d544224fb29e34d2514e0d4610a70612a4790b50751243c84134a092a287db221529e8c506a90862a720ab13b534979190a93ec8924629c518d33120d69c87918a1151f1665e8308438831121148f87188925655c92902434a894a25a544751361572046d08124a668408c72345044105b22a2943115748455c33cfb034d411ad1f29e1569788d08a9f64d9390b0952538358812ccbd0fb0ea5545189f062234719212bcb9)))
(br 96
(br 90
(k 8 21 0xa5a96484a7a524ac43c97ac628e99a9218c7189796b52ca084f27a8c89792914f4cc3aa9a0fa3422e4b3881465250fb48c52ca68c4a329f85356b47c9d81ec868872bc5acab0a24ec8f8811c44fc53c9093b2bc978fb23e8184bd4b2065ad570348c621c18d6d14d27c4484512e145551570c7156818952761c6a585592e08452d0d31427a4d8fb2522e43a8e31028a849887129126a586315540c6284fad64545189791f1fcd304896b2ac5189b13e5549f85ea5217a5084f5292bc254949ae256a9897897a521fc4f85118a86840c811f626c9f8a12ca5c83f8670ee146579c63222a6a092947d27)
(br 41
(k 8 22 0x13b27e12a2cc5584a9362323a92914d34c2cc5552c5189093f64c43caa8a11361a6a293b13c1d41ccd33344849f9452ec1369993f276818fe2e43d88d16127c9f895ad635c1d4b321a1c654c5d96f1544d85795623e948690751f650a4e1a649d150af13e29a6395218e276a38ab17613c4d8b31c635cb994f21e62818a5085e2547d87d2aa18e1f4a68af1021fc750a93342e50f12b43427d3b115152948ac96109a4a454c8d1295553312b23e2bc9e892ab8694c5276624ba8d324e70cd6859a9a4cc4a95303a8c67d88f9764a434c7da8a2a62f45f50318a525190c528a2f4269294343ec47d3d25254c71961455390b909f2ac6b8fb1422bc718c71662a44cc5490221e27c5ec810892bc3f9361529488f86b2d651c4f9a607e176408aca5607e628d328c0ee3a90346434c5ec3587f1024d8a3176246448752f525)
(k 9 31 0xae49c8c95e5142bc9b1712ac232a28aa1566982a83b1a624c3d8c9022508b90c928254c409a12ca54854892a7a268b30b0a921569e9452f61568f84d89259c718319f64ec5ec97a4e8a85c81d8fe0e41089716f244598bb04d8d24384487e0d2b283995210ec285492a1ec2a55509a6285208159424e1e88faea2341a4408423a892b220c6c492102c855b4a634a98e324205e408eaac8a69251a15243d9572da26c878aa2b2368494409215d4a487f1362a48909789e43c9097650412e4d91951423e3a92a24a9f81d492b92624548d328a5844aaaa0d225e3b90312226c5c8a912f4ec5187b09e43cc507515e2a48f82c8bd4bcc19410633ec47d671024ec71a2a3e817a3e8551264ed7b2da1523ec9c8e313e8a82a94247c555270fb1d4a288a9a69489f1045598d00a6440e8351061a4388a29121b48c89117228a50846856594615252b20710a4a902a11a21c5098a144518594bd11a504c48970a20d42689592f0a947d151493142ac5d18d18a8782a84d5340b68a86b0da0d4af0128d2495291f4514c909b11221c1c96527a4a46981b22a0523f89f15240831434852284408351221543f03447c7d8b2a9e59cb087da4e4fc5852916524e9583a86d554ab8b298d0bb5849c83a9421a620438a520d323497494494c68a107e24c9c88138c1d49392a03e9462ac4f8815941084d27e8c83587d89312e3b8d732a2cc719852725848c89c92ab6834d8d1254a434d452da254551611561022681ad7b4a4508b923e2cc909413425485b44a45eb1e49d2b28a34c5b51f11f4e45ece34541723b87b0e23ec238d723238c598818a126c21c7d071a8e5189d92e146234750751411749531445)))
(k 9 30 0x13d18a1c44f5612b251ca69211515245f59116666c5b50d2f616d4acb990d2aea989ea6640c68d270b334c4ac2f50318e2e4398a924e5446b9492ae2bc9b14948c18a58cbd24629aa4886a661c457a322a62c6b992343c17d5452b2526449d9032f65c5151934b40ee2a52b1365e48687124e43c8c92d29ac386c5530ce2342466b8af29e434c3929166c98a8a062a46993b22a8f85085e97234c5484698a3244349509129440c4ba761d52e5751230c91dc9d8a713e2bd87054972324294c5252d0854a3e7d854cb915647c509631510aa8186494e31c4d92902a88fae626cb18a7172585852ea31cb28af38c49c0ea5ca9e7d8d181f8915c45c85e8a2a488f92f45431463894a3e38d3b0b91c655c9d93e11f2e4d30b3aa21c359d271a626c8c8a93325c463b12292176605530aa3ec5487117338c6492718e4a4b0a7a1850f624c8919e27c4d8a7166234ba89517a17a2ec628a7136488b994234cc4a1a0953ec718a52a210d545a50fb594434d725a604084b2a925048aa8e9c9550bd02f10317a48c558fe5249d89f21e2bd6134a634224b51831752f43e9730bd51c5785c9565c4948d8a72102598a511a5655132217a47d81046b1a27c879392ec1020ee5a976388a399e1490fc549a60c217a185472e231cc50b51032a49701ec71434408aa0d31fc1d93b19e48c5595507e47c2f50f0b235c1f4bb06d1cc544af0bd0810fa939721a66385588111a5482a98a5088793b23e49c3f8af38d25))))))
(br 145
(br 106
(br 152
(k 9 20 0x3a97332ab796115163c1a4e316f59463d254ec29d5f0fe11e49c9b09b35c9785455d28a958a487527d973161f64d8ab15738c27c518a559c172ab8a516a2ed731671f6538b09972c629c58cab4bc29431a561361d4cf95f2a2b78a887dabe2ec518d34ec7709f1571dd0f0c916a1366884095231e2d893893976348958e343c1a48789b25612a4096e0be35c35d0f18443c4a8ea0ea0f4878811ae5c8958e32ac282a18d72562acb785ba1e684c54b463c4f90f4a417659c6dd5132eaf9330ca1a2a594105d8fb5754d14d2aaa98298d14a429aaaa922ea4e497a5614a494a688f1765582dda72565bd3b14d2ce4acca9930f624a9495330655c12c7507f2ace347ca929c9133a2ac978b70e232490848a8e6ec0caa18c9156714cd8bb2aa26c8f21e09f1565483ba924849394312a4943255116a26cd71251ae5845589294d4a4c1181272294538299925543b8ab13e43d8b19d12a55422d4d3445ccb38b99671d49493b1565251f13908f244878a51392ac2e45b8b521e1092112127c67460976344e30911464e4528a911a25a9d8ab4acaf)
(br 131
(k 9 29 0x43c5151f1561734ec92a560c45dd6f0d14b4348c496a26c5ec9db3e2aa51447d7b6144ac4daae2ae5cd530b948427d270652a45045496f2f411eb989b14b1d455a0624224e5d95705f5bc3156312d2dc5e84f8fe1768f854a1e16e958959a627640cab08f2069784594e52c1724f84716711623c6090f2563896f28a48411e5498e2063f8770b5544698af9b72ac485270b529c4b48792b12b47cb76242dec49032ae555530fc1632be5d92d206305452ea5b450c6d12b5044adad05953426cbd0bb2a26b896a421a2648aa05d95249c698730fc2ed63071b1a2d4698c71545389397a26c5c92b5242f647896ace67cb19532565dc6b9490be2a2978b0a061822ac2d97711612c5a8772c657d8f0c20b3b1e06c7191e22cb785f1062945a95f2ec4b44d96e1569d89da1e28a504a992109e4b459d4b0a0a5a8185d9034bc4ed0f27d4713b14b27c548b70d250c58c7f17a1522dca1a5e20620697b6e2c6b78b38a6a06cd8a597b1a64bcb795717a29acd95f1328f827ca4a9a57c9792149c484525271d440c5499213b47c3486324226c5e92f4ac4ed0f13b11e2642d49f0e631c3a89d0ee12c938639362f45244ad612e52d15512f58ca38aa95f5142a58934228a6b8bda1e344958ab8b75452520469a762d94a3144c9a113a282bb8b695616ec58a705b34417ca913b30416e27d1f1522ac6287f25e5047314355c1722da9211f4ec979c134243c688a71f4b1897a4e17616c5f4ab35c1029690f16e315610d148430463887a76604908638fe24a52863a5a1025146096e2426488f98a34869829d3b16c5baa22924d8cf8d324e24e9095f0d36042e49b09395613b314939762044d98211f2ec23cb934447c34d49544770d70ea30a5d95f0c2242538a38fe47c9590f1a25e8cf95f11e26c928b09ae5b4b38638be2828f83b91623e3f9510a508f2acd31831363155540d5d)
(br 125
(k 9 23 0x292488d2156204c10ab0fc2684594a3446487b17228c2349f04188b0fc2f92f13a1fc3d8a317227ca894e2dd6d18e4a41f9810e2504408d132e1345c9513122dc8f0b753426c57c9c92f28c9d8c52ba22c55ca50b52ac224a730213e688aa9922ae6383191e3b83155f25e544a08c111e294688711925345c8a316e27d430672ae2dc3989b1562d4348a391e57caa8a925eb78388811610b916c9128e28ea084bcb73442d4628ee1029284f84898e2d45484f4ad2d08f17228c2a52f15129c9d83f24e59c5452b08b3144bd4316e1ae6355f1635bcbd05c86727c518aa93b23ca883b85cd4928c5599757c30455c54ac25a89f827d971aeaf9851615cc5853911e545250a31722949f9922be0fe534a31475443b94118255d6714911e5445a9b728266c529971922e52f08f3445ea060cea5667c71b12156b68baaf62e6af82a85f3144ec518ee1463f86088318a57c5b8a362c28d5108f0ee2f4d117529a4e47b06891a2a4719850774ac574c52a22f44bc811cd1f)
(br 143
(k 9 25 0x13b3623245bc16895956a08479220a923c3b8a729454c69047956d0855abe13a9485285711a2a4d10959564f83889525a1a4b69a10623a85194d2f41d47b29205194a38c55b3e1a4314911530ee638c28a612265c5c8670ee3283b8e61524f85499f0952dcd10c71721725b8c51121dd2b0a929c2a4558bb14e6b8c599f1fc62d5f5b4529810731a43a8790b719c4eda508f624224610fe0e6c58b38ee0e6af8a09ae09668868a8629c55c5a9412860a65b84a9a21c55105191e35c5d8b51a2534538399521c455922b98b79530ca6987e28a151276558b90da2d494b3e6b4a68b70611225e84894a17a5389f0bd43c1b5890450da648c4a4a13e2dc538a33445052d15413a5d8879551412ecc51512f41b4958e21a413e518f20e2648518ab2e44bca08fe286544e30bb14a2e4389a61721a45e8e313a5b8b395214125627c3b8a34ecc5873252256aa8cf8a90fe2ae259c61462ecd70c540cc118d151554648c721ec089d98d29c25e5d8950fa11a5184a95225e528a294e40c5e9a2ae8478a713e0a6aa853489152494879ae1ae608b98895dc144d10b70e635c698ea0fe1ae978d31dc2dca695f62c554554a6a8a43c8a9254ec2a43b99225a30aa68a766c554878690ee2442869d97671838d410b75146b8a71a24b4d395725e2a4a4a560791fc549511a64c8a688f2f481)
(k 9 24 0x13e05127c244751212eca49152bc12a3aa7e24e4c836a721766482f8b71765245b02585b2ec649271726dc9c8434ec27c7b0811fc3055d0a70b720c20c5b13f5b4a88bd0ab1dc19c3b9892aa17c3492d35c6985ba1e50c5244193b28c17a1dcab89d1a61798f17228c5b9430330be5445b84d13cb395525a4d8ca92d14a55416c2dc7314638c48859cc51dd3b069a763e8559ae66c9f0832862f52901a239aaa148ab17629c2d85f25a2a25184da861922f44707e2a45440a5432963182fa5e2aa4b4b72bd2b20613f59cbb94e4e45583f2a262c4b0b76342f56331e0c12f47f28e2c24f84e53f31e28c558711821724f85328e9d90315f1dc398538c12be274b089f14726c3b98f2bc2e6a3a5e0a1a7e2d89b2c62acc78c78ee1a4234af0af1a2a88234af2f42bc2acc52a297a561062bd0f1292a2312cb82ed2d2ae5445e9492ba2ae574c51975ed61185154132a8a5609b51d430a3136304a19852560f23b8bd204d70671762d42f9450af1a22055531a614cd857b1e27e9589faba1fc3b951272132878a88b095e4fc9f38d25)))))
(br 131
(br 174
(k 9 24 0x27271a765bc295192a6514535572921653452d0529768185d8a51024e86905d852a72494b72922745c94224a1425294d23235c9c98e1492649c9452f2102285596844ac03d564a10fa25a2494a2745c9453426548c8613145249d92d58424a409192926844a8c52c2264a912d25658521077304aa85b8bb2c254c268b918e4bc5154d1472ac968c49512965ccb195712a2a4a19614ec2346319e0872ec8c9510992ac9d94d16518a154a19512e418a349524784eb0216e5544493923e276514bb2a240c4b52711f20c33d192944ecb196518251c294b91c6584a996f2a225a908b2aae51481504172968aa8d257cb697314d594929a128a2828f81f4b954450438d3b0c266ca291214a9081d45293e6884ec9f2ca504a389b24e6088f8991ec54553034a4a2a6ac9732722a6aa89db0a16eb78a99a666c5552d181594176b286997254d510d317635c7b16549c5494294821c4e51f304308cf1a210e508aca42584a692908ca8e4e49d85daeea0823c5490e31c7b05b132076318479465dc5387b2beb189c88718b33c548fe0811d46793613950d5304a48747d2b0d11452525092143c136b092516351c879491f667c9596d28647d2f0b90c12ad2707b0a159423c8197633ca98ab35cbd0c513b544b09812821564a85599a34428c6288d1425649c941172594bb0a31725e8b2a1e2c25049698e161314309520ea60862a425e42c2a097918aaa8aa89f0fe948518610f233c1c41d10e28263847a421ec484bd0b920caa84388f2a46743104e9726883c8a3242232689512061ec9f0d129c184a899a18e5086387d14121c4688314d4845382a883284bb294c9)
(br 64
(k 9 22 0x13b13b63cab93e57ca984ea0614250d211511dc57ca18fe2de334608a92ea60cd39992b257c819532f68f8baa921534a50f296b08bb0d3704294731596642c295a8663c9084fa522eec288d1855f44a5551552c24ed4116554c6a49da0614a2ec9d90311a14ab2af217a13269a92a28b18a5143514aa95723e2761a6b189db3e4bcb79532ae47c35d5128aa08aa8ab3241aea2af243c35c8f97b13a55c6495521e51c669794a54d1611614ac59da91611854acd491f6244acb7a821922a5550c940ca385089f674584a285d32a674c294d344295210ba94a3365154d0a5584909a121e14ac4af212b28e43d650ea5e855c638b9674879b30ea2d4554690bb5942ed451562ca649414a4264a0a92968a29650cf51c97897b4a2863485eb0a0d2be881aea5e435d1f1928c8af8d10b7334818d714531c1425b9762565148d0995242dc1d49b2f457c4f91f1a29d84e84cac254887951165624a2a5211a2b2b28a2a526088194d46525)
(br 163
(k 7 17 0x24254d554a4c092f161594b68bd161534555412a4629530ea2d4678ab1452f45c95f40c40d391450bca8a81a321455849596d152604bd9432645344ed3959c29a46a9214a1725e8c09614a4a692f28a31295894aa29289c9210c91323159d2825b45e9a12562aaa28ab19d12a6885e4a14945652f2065252d)
(br 42
(k 8 23 0x614192c2aaa22490890941514234911752725e8668c95442f4950bd52440c66d67121554545790915254d12928a524d1141192484a48bd304254c71462d44e9ad2061c5411821b4d095925225643d21129284294d10ea5240910b5452f4504b7868a5e968555412727445356f25a1429493b14e64ae6534a516a1c430a52922192d696d0a21748c8ceb1a4a454475064a825642e87531a969a10d21923698111a25a908508c916a608a29a2c48345290da2349794917253525)
(k 9 23 0x4b4a12aa0e4cc82d9a25144a8912b240ca08a90ee1720f6a2868a52464345251656641652d28213a5494a0da4849d89511a564a08cd1a44e45952d17212a4e9792a2484c916f2be4a44a553242514468a293b07aa08a29032822a4b699e139494ab12909a1a49088d1d45152f04d11f31d4d0aa943294a08908d24bca28b608f2348c8ee29aa486782c94a5b4688a918a35d2d12d12d50423452953564948908d24bc6b848a8a5e85e84aa821145a9551a24a4388ce15f4b4534c715155428ca912d314314d712f29c43d3b08f2a22ec3899e09d504ab325731751735045a8a4a4a324818c51366085c92503491e20ca50ea2d459c8b286116af8c10a0976648a090e2de57cab13908a544a492b21e165264d70ea50d5315305d94a6294113a304348a92da50c5714d2ce17cb18a2a76484b7153292538a285ba823242285b19e58c50c630fe62c548b2a0608aa69252f45caaa508ab4e459d571674ec4ec93a824644791f13b5cc878a0a562bea882ed6731638cd29192e64ac8788f10e2dc69b362ceb782d88b24e2d4438d316e2ecac8bd23e5bc3f9512aaa18afa8a28a50ca08abb36908ac86b97a242a6a92cf85bc8cae650c40c9f24e52cb1925055ae627cbb14e97831c1d48f2e42c25045098e4c9550d214a6684188b1a60e25096a1724382655329c284950a69ae55861cd32ce4b44eccf2dc14a50447ace1165c8910ea254bb07f07f2dca28630ee54467cd310e274678911062ed2b0b512a504c10604a150d2114114248443c4888f2ec608b915625a959193244a447d4d0a5494a29210ee40cd16243f)))))
(br 96
(br 94
(k 7 17 0x25e0ea5b87709b2bc8783f0d19362bcd70ab2cc51c3a84487e1cc488c90a935c2255d1662064a91e1222845503491226c558b320447c1443991e26ca384d8b34ac11e288fa0e631864952a2925272574b69572522cc4a55f25647cd709b12523c94a8632a9f8a1a4e4847f1150e611e519250a32049492128a49c5b8b29520b991e2451f2acbb)
(br 100
(k 7 16 0x2842a89f1652544e881a4e28a2ccfb03b92a2348f946286154555294ac40d191562bd4d2ba234478d735265c71898a862764c5211554ac4c8a18fb25694857a323a88f8a12a41462bd4327218c254478730c654871a7657c2347735249c978575432b24e51915540d15)
(br 148
(k 8 20 0x11e7d8fb2de485434ec2e4d71c62cc494ab1a621e4d838c8aa7635c4549b0ba28c449520b716c9d07507550c938d712738c4d9651f62a4a10b98b3aaeaa9631564fca09335b42aea98fb2e62aaa08a324e152c4850aca2e5390b90af2ca928a12641429289da864c46b95351435c13e9d9f62cc4c892a7e1f6288e30e32055d176a19413321535554b27e2aeae90f14357c54c9f92535cb88a917b15e4acb996f2825149f8fb66c5549dace0ea57d3914326450d6d04f2d44ecd347c50c2bca916a484688549c61462d8578872c665cb096716a38cb71a649c998909f626d4d)
(k 9 31 0x10e2cd3917124423d4703543c2bc599f621e958a4ac603d2c240c9ca2a5153f14349c4c42ec558b533e1fc409553160fa268872764fc234929528f9272ce15647c4796d0771fcfb05d8ee6885d92738c23c718d110e5b892ac2097a067d9361492ba1cd1f20659c234fb09a1c6408d71125849286baf61f6388c59a62d88f8872c65ec929671f64fcab8a91362dc2dc6b89b292269272cc29238d65132584689551125e4d08512b22d41f95e2ba0912346b8a31768f9471554845d4c693f2e254d4924e15e7da861475242bce311220481a32a684e51f0a31144a8c72c62ac4c9391661067d9471222d8d704d2aa3f88f93e18e9791a23e23c3f14726267c21c4c93925e2aa455992fa4ed731a44bcaa9654ac35d1911558438cae89ca764c48c96d2c235d4508d26c49c9893b2722ae29a69a3e11a49ce32c22da95847a32254518ee13228c2d89f136454c49470bb1dc4fc3f17447cb509b29a254cc8b6a72332978abb2e5845a91940c5945bd5528a2d450d151c610e3f834a7e4642dc50c89152152718d32320a3574bb0ee4bca292b47c4bcb78c61ae3eccb9611574fc97a060aa1945588a95210e4d8350a31dc2a50312151447cd311f2068c88a8771464a91e4086b88a94d5ccac898b1a5848c88916a2321f92b2bd4113f12b574a1))))
(br 91
(br 94
(k 6 16 0x750a30e6598894e423c5793616647c94b1a29c34c55102142102539761663449c98b0f64bc44a1e30290859ac636e19cfb31c3989b0c633c878309a652c19d6f27e18e3f88a96a0eaa38a915e2ed2b)
(br 148
(k 8 22 0x63b4a34c43a3e29c31c9b0a53445d88f99a23e1729c9c61a2a688f93a1a21a44595233a53453545264312285554c42848f96a2624e4508a6952264af050aaa694a68989c6615610a6a3e51c4e9611395544093116a2a4938549a27d82851f02a9c69c90f13226ca39614b44ac2bd5745409b3027d94727c554a395e184a59272ae2841a44b4a528a9c8a38fe13e504318b337e26cc98a34ac668d30e32ec4b53f15528a344579710ea5351f12b4c5430a10570c258c6689d21e2ec95aca23e2bc689522244c8638508ea2a4529452e238c538b323e2d43f8cd1a62ec9f0fb33c19e958c49f62cc3d89b23e38c4489f1a525)
(k 9 29 0x4b40d31a4991c6136578cd0af47c9f0548e329aa08690a0932669452c213e235594e44e42bc8f94d504b9143272508ac96758c504224cd15e31427c9c8d234c4d9612424b4509255540951a5390fb51c2645ca4a58c16c1f9512c249496aaa26c268cf19c15e38c5089b2353105cc5ca828f9612424c49295928e514b1a3214122a22aa89971024c8950c62e4268a1157286a285091f4bc2868f8af5544bc67a4a9582844accf264698c543c10238846a9a624b08c525e4e4539251425d8494678969f62568f892a2a276a8892a7219e8c8228c24c8b2972484aa8aba622c2628bb1d4334d10c1a72b894326649c9f96f2a64e4598639c63142858d0ab5444cab215117254cc0a3e3024ed710c72844e50f13f5855d12505c93aa1a5a12d0fea18c2272494d115d4842346884913a1741a8992ea584494cf15d3ec5652d2422e430a8a25a284438690465ec539392be2f6e38fb12d50c2f2ac95e10ecf8a197b28e484bc89f2ce5843492d57423e43aaa58c286a0a760c756468b12ab87d850a5638cd289d2f2276b8895925584a886112b484514d1166be85d82fa3e28e579631a249c96a5e0cf2849b0aa952988a29253125f4b19394644e45742bcd13ec27d430d10ea718aaac21c6a38518af1560f4638cd19e1e40f4a91321d44ea5a58c2bcbb21e0bb47c830418af3446689d1722d8969662c622d19136a68718b904d0d25484f8fe28c698c499e3341c49d0e311c18e5098a1424a88b0a919a1c65088b20c2e4a70c22a65145a89797238c509a206338c5d8ab19a33c4acfb1a25789c89f1161d4308b915633c4e88323c31416c418ab1461cc578e34ac2050f2645345194510602e5d9250d249cb1a3206131c398cd1462749b594a5)))
(br 81
(br 146
(k 7 20 0x1510c709b1762e4812c22cc5795119e528c509d0d32e43145c8a719e0e25798e5dc20462ab218a558529615444689f2642e425e528cf1762ac539a131cb08af18a2753109794a564818a719e2ec579613442aca109b08a6848f9390bb1ec468a10ea3448797a5792b2c61aeab94721e15e678a1a762aa548a514e2cc8f8890a12d46247b13b2ec204509a211e3ecbd0d719e51c4f9332e615cc494366d29)
(k 9 28 0x2a20a6c4aa65045c85ea52958a713622a554af0b934c144878aeaa61ae4f8fe14a678ab1634644b49da4e11a47831ca5252af89d92d53457cb988d1122ce5c52b0c769c4ad9f0d11ec4a5411a74ec505190c74ccbba3e2a25345cc5458b1f6b297535270cd385351f4644d85c9a213e294598538ea144d08fb584cc895afa988968fb51c23c5951f1664b42a8d72aa51c7d9315240caa99c334e2e49d8bb2e54131ca39670fe27c204a8a2a4ecb2a562a62e29594a18367ca392762c2bc5551f2e29486293b25228416cb915e448a70a52ba3146484fa567d83291f0c22ec9388909f4ec508aa8fe69d9703f8a914c698c5171194b39471ae2ec3ecb937e4783ecaf1712ae8f863b4e23c9db5e25a25a948bb2926249c9211152bd5f0d72e2554579472ce4ec9092753413e9589694265c9387f29a988264af26c6bcd998714d5c44a9a20992569c91524e2a45d95d1022aa50ac211f504ac9a71764e4c199714a282c39472ce5c457445abe2a6a696124249d1914116662cb38fb28e22abb89b11523e4b4af24e5ea8631615d47d531f62842f5490a54842545389b28628462d754c45cd2b0495042ecca8a1206b08528c92b2484a093a23e2bc47d8b11f40c5745dd512f43257514d2eab6859475275a50772062f4c50b1a562bc534c5a3e43c5093331c23c1725e93612c2f9271ae3444c8af1512948197933a62ccb96d262be8938bb2c62f48796a01d5995cc9ca3e1dc47d491395852d0b30bd50c2ed5928217c58c8f1ae40c968a894147c5048d4552f))
(br 76
(k 9 32 0xe183888f8ee20c5784e96652855d1f28647817d4565c4e46312d4a44ac6992f2841c581054d194bd5112d14d47c5a89d1129f88f8afa5a58ca8a0614d47cab85ca86335670a1119534e3151272b08b68a899a4646988b11e53411e55cab095a824a4559a129a63855ae28f8314a550c1c47911f272272a894e1414ac5094d129325610c723e5445385390f2a2979190c733cbd12f2cc032a3e62a820e2b2852a5238ca911f274c0aba2ce272598b8a5a604a089b13f38c5b46995f2a6574ec92b27e65cc08af47c2829c98128aa1823caf16638c3b90323e34cb197b28a2d5510e317a94a2a1150a54e51920609514a5742488b18a34c9589f16a40d195445589d12b514ab93b1421362947730220c50ce32524b5470711721568c96105f1ae4788c9362862d89f161284585572064b4811190bd4e49585e93929aae88ca824b407e48a2a28aa88a6b0238d491151672a661573352284c487711538c2e2505392ce544679535b43388f9060ca4f8d712f5845a88114318aa28a094d24e454a88a2902a49630c528a6246486330265c3f9150af54431d292c62f44689b4ac5145598125223c648cf25631c8aa8e7d84d82524d95e388d318a0d2968308ee252368b90af2f4d085c86119aa888c95152450cac84399a4a4a1031c6113e5cd7d2ca56425e508b91dc6688d116464a18e329a17ab885e9295444bcab99e25e4acb30712741c4a95740ee50929544b188f3226646991913a3149f2ea142b99a109d08ac0869afa28652843d611ec4a4410a18f63081289f5341ec4f8ce15d5cd2f0a1942968819521663146b86d0ab284690a152431c11e6387516a3888914e2cc9d8a893e2c66989d98ab88508509a62bcbd14d2a21b4175292ba2a2228c52ea5f41ecbd10f294b9833c711a4510fc19e5a81ec549f629c5290f2e64bc7192923e1dc9594323216c35cbd31c2d55105b2cc2f4b920525)
(k 8 26 0xa6a9a288872765497d0ee58414a5489f38c538ab16607147cd323219aa88d70d733c224bb05b0cf294548af3442742bcb91d41561526395e2e5770b92842a4c50d115e35c5d8ac942204204a92f421e2f4a9112348624af1561f6bd8d70fe1d42a5951a65441d4a111f2242ec9f19e2ca276449721ae4d8678fb2f52906b9252f42f45597634c6689f13a22a17a9295324229a9895e152274a296f26250d9712515350d5909895eabae650cb687512a524a99590c21c4ae92128a55c9889d19a3492d20631e5083a8911664e49989f08968ca50d70912cca7050cbd464398a70a695e6b8c528a4b4509920ea32462c2e49895e494a4a9a574324811712ec14ec58bb27c314534bb6542bab8aee1a62ec2cc730fc2bc5d96f1a65589c97a8f85c85799228652867a5a1ae9284d8a92f4325453ed2f)))))))
(br 148
(br 106
(br 104
(k 8 24 0x4b0933ecca95307e2e432ca30b623ca384d98216a2565b97a1468f821c498a58fe28c4596a57857828cbd15e32c5a8832dcbd857ada12e38a1e1432bc8f8a31969382e4a31269c85c8a309b24c2d51f0aa5741c4c10e620c4b99d0b623e4493e16a16c458970a32f43189315e5d8538bb1961965783aa5643c1f45793e1363993a07f24e4e9921369684f88313649c9783d11623c12e3089796a3e89794651424e5a9120e626cb90671f641c4d88311625c7f06324c25c3f94e2861fc9393a12e51c9883110627c4e85514629cc92945c87f194399252e628c2d48903f47c2946115716e47852b120730fc5d262126368294cb25c0fe5292726222cc913a0ca25c4198208f1cc458b716a20cbb14e13321e478cb25647c5395e0da4b4448cb24e4d8538af09a2d4958a313611ea387192633e4493b06d20c3189721ca9)
(br 96
(k 8 28 0x1561c47187d9364ac4181b132534a90aa1744b8750fa4983e9761524f97f24e1325187d96e21e1526b89310e49c9590d0fa25c2e8752bc2dc290690691f438c4d95e5a84d88f1260c48a89930a5141490d2ba1542bc288fa5c83f82596e1325c8d30992bc5b04b8ab3ecbf9570965ecae96d1321562dcd317628c3e8398b61a65c89f07121c2dc1d06335c4d87f24e2a48907d04ca1a50c50d071f66b8498d722441c868ce4ec54cbb07507535ca5a5608943495a722e225e958bb1462bc9c85214517404899242125410b71ae28d0f2f41142a48f0b95342e87517a2640a6b99120a32245504f2d424c398fa1f6938a09390d28681fca69321125b82d8fa0fabd869ada2729384c97a38c4983494d1261b45e95217b705675742244f97350c27424e449462bc3287113e24c698bd0a51f)
(br 100
(k 7 22 0x938a32ae5cc1c9310e635c4188f1262742947f0b927c4589707f31c29c67c992d66141b49d2a24ac8f95e14a49ccb16114a4b43c85393a13a418870fa574658308b90a42649718c0fe5c87107f274551272a22be2bc7d0aa0e2658519f62424e92b2ac43c4b429887926438718d710420d3b0ba22c1887307f2566584192e2ba1961fc710f257c9583890649ca512129c57836838c8f1c44194d4c4a9)
(br 92
(k 8 27 0x43c308ca2ec95943266272519551321d43e81d52d13e368454a913e1b44516a1c657857a4a14e1b55d16c308388ea146b297b09a51c47c7d0510c2c293328a07e3f8a291655c5a89b0510f228671843a5621a3e8958ea47caf07510409f0ea3caba5144d84d16a49aa21392a44bd2b1472bcc892d21a47c839452f40c25188907e6742689b0622d447c5b0a51c4368aa0af23e368aaa8e0e24985b1a62f4224990420fe0ca5182c8da4cc959451845d82c896b22528698aa0932246b87f23e112308993222f41e8af43421a96985126224b50a31f54102ec7d184528a88f21486754f14d302505431432fe35d8512d55450caaaa62e615486b2221a5157905ea86574878e31aeb08a3a6615e2f45cd0d2ba20d2b48407d27caf06d23c4185b1262ecae83894a26c2a4128ca21a3a83e84d0da1462d8aa5142a4d305789b29e868832d531)
(br 62
(k 5 18 0x12e5e8c700a1d4890b25e4148690d696e28c2e859084528790448f22885516a1c490931)
(br 84
(k 9 27 0x52c3f88fa7e28eb692f26650cb284d30a18e7d85751f2ae92895a2a1c69685d9472bc45895883a762aa65841cfb146968a9a9a2f4578a743c478b730e52c4193a29cbd8933ec35cbb06d55443d5710f17621e4494a17632831cfb4b49386397a09d32c5e8fe196518659c6ae8a389c863a5acf9852ca4bc9398d2f62aa998a303f535430cb0bd29c4189f11e2964e53b28e2ecaa81f8712bd255844cc389551a617143cb713e20c970cb15e4d8196ae94610438859c9d1061965298e18e9986d09a0730fc0fca511f1b4b70cb26ca38a395e25c1322097a25a2c6638af03f2944d88a8ca2ec5eb22a0832c4f88b1321fc4ac9b1ae19644854c3f2ec7117a24c5396a0b517143ccb14631ca38bb11f0ca4948908f4b467c510c715e32c9b0a992b24a554a095716e38aba2f45386217607e5b88fb0a2d4ab83311607e7197b25e2aa878af05ba0ea3857ad658c50ccb15d4ec939330834ac5e8838e32661fc198d725620ca70aaa564d87185aa564ba422ae1047185313618e4192b1ae28c2dc6b8da1364f88f9a61360e2658a31f617c7188f24c2748b0832565384997613e25c498cb25626c2943d1462e88f8388ab14629ccb1361ec4996a1462d429d1f19531)
(k 8 36 0x8683891f28e454939630ea43ca89411ae19c2599524a3894529a27c4d93259425c558e325647c3c8c713e28ca08a71069d92d10e24cb50a183f23e54cb50a25785a8692ec25a2244983f29e694b29452aa47c92819052024c48875c59901c43f2d42ab0a0e20e2658830f41c44902a8b714625c479411165283d08a29c3aaba15d31c4359104a34c268550ba1e45d80916e3085a81c64c8e2a385514e5744b8b710636830825d0d2d5790c71632dc998a325a24ca18af05b91f224aa92d1261cc6d16a2ec4d8090f24e82245b851504c48bb08951c148a70f22c80e89914e14e3a95115e0c42685d0aa1b4698820da10e1ec3987f11616e298bb23e16450d411a628c578651842a87921e1d45a88f2f490931)))))))
(br 151
(br 146
(k 8 30 0x2cc26262c6b85b9425454b2d68795932e2c6af97132628ca782f53f14d59435ccb29e998a5a8617a5d84cd5f55c152839712869d89d94b47c4ccd30bca7e29c598d323e2c69d97127c4cc5453f51c50c50d512bc1fc5989995e594fb565332624f4b895f27e574cf91528ab996b0b358c638ab0f628c34c9f2861a65d8518fb29c2c65da9e11eab9070b994650c50cd315e4cca58cb0d69d8b88fb2be8faf61933ec584bd11550ca78a717629e9d87da0e55c2ed1f15f32c1f4d743459450c296b0ae6152c7997146508b0ae2286688659120a150cc114b54426c28c398339365b851a9e136688d716322458ca7a862c66097a2fe50cb98e20e2166c4854ac62e632d4333e27c2cc9b10f28c58d511f63f85858929653dab1732bc5cd5714527a50ca79574ec284b18bd3825c4a3850b122cc4ed431f65445154b34d2b)
(br 138
(k 8 27 0x2761654c543326624b194b5ccc69471932d4c39450a95f4c78a197a166304d314328c2f4699431361c5510bd0a326cb70a5b121c45bb561734c53b4ac13e4d829ca596324ccb9522c25e88f16e4ed571432ca32c9daf62722aca394b2a21ec478b71464ec9395e16641c52caf276276478b997a55c5b9272a2a98bf94350458c4d9712f6574ab94b57c0ea17c598af2beb99592f25c4d598f16e4e42dea19534ecae8a1a8229c9397d12b52c13659aae16a2564c8c932c49cd74342bea190d10d5b52d)
(br 162
(k 8 24 0x4914313e60a8635c4f98f27619c970a1982d88b907f29412e4db3a1363d86096d2cc3ec25d4323c1ccafa72286a98c905e8b52844f8932ae4ec559b11122e4649a523e4c4b6aa2286324a791f21ea681fd5f28623c1cd0f2764e85092d2ec5442ec5a85d8ba26c9887f1a232c2ec2e97a2f263b12224345b113a176a684f97216a1cc989822563044f96651c2ed392dc4acb98b196e1423055f23e20426cb30a588a10252a8616a53d5106093632860ae24c8b88b9a96998a784789f47c4b92b2c626cc884d97a21eb69650b91e4204a88c113e4c840a5a37a2c644a762fa57cb992d3229e84985d4c44b4b985913b2ec988c49a217a6085da4252c4b49f284d3)
(br 178
(k 9 23 0x43c991965795d10228c5e8d30fe1ae558958d719c35ca70a91644ec5793e0fa2a4bb0989022f4b902497a688ae89f2c632c57465d412724fca58beaae146689514ac5e57b09f5344e483a5a2e2998959310cd2c6152284cb2dcbd85792631c9987d9a61a2585071315450f0838a32045c976528a743c932f62569f8a317253c5789b24e9e91f13e1f432c5c9511322744d9ae14f2844991f2ec54c8f8d71423d8988f216114687a5a2622a696b1a1aeb896a05ba1e4fd3d17b50cd48a71435fcc68b0a7253c8f8b09332ae52ca787123e4c4a89ae1a25455d1611821c4cc9571a21565b87d91f31628450d3131a6a4a79572044f5871615f43c94b0fa5452b12d5c43441c4d319331c6684e9724ccae849332092d885ca9a5c42e49914332c584bd09935d0d1d42c2a195f2822a48f93129e4f49595320e0fe2864794614c2a47305492b1c4a083fa0e4c4b68211424983f9020f212e658b913a2046748f2da2a4ae88a1a249d39054ac20fe2a4a1893184b889983a6c4584410a60664085ca564c86896d2fa5c49594f08a67551143304c9)
(k 9 31 0x8f9311363ec2dca12f6ae869976544689270d150c3d8a911e2fa5e4b9a0e1764cca1a9a14d50c7d95124ea389d93e16e49ca19512bc624a6b3229a908a091f4b450cae9315c40e2ae8b0b12274bd9430cd1742dd4d0712e41fc53b1a2bc3346793209350c8793649c96a1a19a5cc50c8f2fa3eca58992e2136ae84da1e4ec658b1a5629632e1f52b1f6256a98cd14e27aa184493d2ec274509665b8959312422a6a798d2d657c839430b7564b19912fa4f43454d0d16c424c50ccb20e57c1952d0cb3ec3d89e95e166be8bd1435356112b12b32c2cc6915e2f4c897d1f40f64ac5794d0fe2f561264a915d33a5f4a693d3422e6b08479a29c84fa6619a344878578fe26c584bd10f32c5751f03fabea785094b2c62bc49a561425d8968cb29a3245d8d14e50d14d1214ac8f8cd15e4ccc8943544296868af0fb5345ed3d17654ca182857b4b42f47f26293b4a4344cafa624cc96b31a644bc899ada24c584a129e2a4838a3a864fc5d86b9434f43ecb9aa621a43d210fb27c5b52b0fb2424ccaf94b2d65e4a197356463cb996d5c48f9510af1532862a4fb12e4ccb18a313d1523041d495a1a0d31d4b71462ec538d723eb984c8a32a21d479086ae616e47c5f09649ca89022de1a28f8f6142534a091f2a283b2a16654454aae1953ecbd9632be504bc92728621e9e82389341ca791f1962ec4ac7d2a29d8b69410f63448394d4b4b5)))))
(br 79
(br 131
(k 9 32 0x12b15350c2d84f1265f4c5aca2acbf97b16e6ac2992b3067d8b194361c50d270bf942aa89f9933068783fa822aea382e43fa862eca884b8c11765b85a90e12c5ed270b4126a1b3a12649c9c94116e31c7b055d53284bf8cf1564fcbe94133a21827e5095754c4bb1e0c0a56508bb1822aca08fb2ae5b4af8e616550cc790f28e5185093f38c1a45645ba1a574304a0afa28693860ac213f59525050abeaa83e8e605ace8bd95f43c504285655445954516524c1c4e31652ad3b1510712942947f2da13a175151322acc91152c2554518499f61464b89da8e4ac4ed81041942115250ca264b694d24e5483ec5c92750c50ce313928c31cb512624e2dc399571262d84997633c1f6cda7e27650d4705b2aab58485430cd2d4d709f9f6878509565152d06497221e5b87f0c116a264688a90ca2e45289da7293887b165fc5d89d9c61c62baa99f6276958438b518e2e42d94627616a5492616e1fc878a9b165442d96d1cc28a4e4549064fc9592d35c336a1ad62f64ec958a32ad1f)
(k 9 29 0x13613638c538d331c59408a1d4b910f23e5a86399e29d2513a1948a89727634c549321525284c8b513a294b311f2ec13326c4ccd713a92892b061943998916638ca9838a2a4ec8f8a928225caf057a2a64814c3a98e269271262864ec8788927220c478e3022a4ad651fc908812ba2a239887b025c8c712e2ccfb1432a44e4648638bb1722bd431432940ea9c8fe2d498a3e23e6994607f1a61425a8e32646394114a4c49088124e2ec690369123162866b99f0e658c9990f2762ca4ecd32045956d05c8fe5089084c51f1d52707f2bc2040e4af2560ea4189722a274498d32d434c4488f8ea19459932089256174aaa3e548369431662046986711e1cc8a86510e20c388890ae134499310aa4d85a863cab96a5086522a22a478a089d1025988a912166ae8248fb47c176a1a8a15d4ac4d8af21a45454a7219b3ec5843d88903e205330fb4ac8fa4a3482a99260838c0e234d9f1c6a19460f4348ab28a1028fa5a15e1ac49c2f86b07d20c28460932182448ea1722846687113a1f48103e9f65a87d91e1725394d050906285252aa6045489d98e2bc4e87d3ec9f90f0b512c555270b28eaae80ea9d9f647852d2b21eab86985096a538d20b54ed4512b0e66145184b0be1f44947519a2e4284b529a49c5516621e112aa9452ca15e5a8624af6145984b0e64c493a3e2ca28a998af143334538b326c34c3344d8b329a504908a927e51c5d91f28aa1a5a28628e9c94d2ae4fc4c9332967181c4af07f284928c10b53342ba494751441d4890fb6742d52d1652e4a28a93442846889ca761f4a289d1022769288f9120be5d82848909663829c459a63484b88fa8652c599c630e22459a4e28a49d4d0d112b28e3f9410a69a24488b13a5788f92b21e23c5984b55c47c47840a5629c5999a0549a28f9720273452d0a126ca50a307d28628cc7a5623c7184c96a15e688719020d22a8a5aae26c50d270fb4b49f8b3454b7))
(br 169
(br 131
(k 9 28 0x1850a31ae20c389511a62aac38cf0d349c2d5471ec29431cb514ea288f942544548973025849c8b2a4e24ea185b0a2504a38f65cc4c96e1529d84b99a28a5c8c10b54ac1ec528a93242d4ab067a762f45bd430fe2ac9593f45402d942688399a62746696e14a518528259725e85c8a121c25c69a4e25649ccf0a317a648ca82f94233cd712b27251c509562865546cc4594543c958d71a663825a2a23e063b065091f2dc1d4c127e2f493825a8a2ad3b07f152ab841863a1e28e51887a5612b21e5199235c9315c15d1d4c113a4544585c952334678678ca0d35551f05492610e5196a18733c2e4c72f607f24c8f0a947ca50b5172a28518609424b89f91f28e12c12cc92ac23c878fb28257c1fc6b19211e258a29725e83a86096a3245e86528a33c558b935c4542aca50d72ba534a194625c25ccd5444fca08aa9429382842acbd18e3341d4c10963168f9a625c9d9270a15545b11420c6084788331c2dccd0b722c14c9d22a26431c698ea55c34c304a924c2dc9d85a90f0965fc8125c554a70cd1a6b58878c733c5945945d155585390c105d43cbd1560a1b36508a297a55d470930fa12cb18cd16e3125e8b090d2aa5088fa7629ca1a5617a12e5a8a935c69)
(k 9 31 0x53c57aa234c5194f2f230a868b994e21e9d943282146968d713d18e43cfb06155143da50b31a6328678aa286a28b28f61c6a39554e443d3f2f603f3ed5f05d94750cb58d312e52c558d72829386ba620832a4484b8b0249ca8a3e0938a950c678e32ba25c5593128c87a9a1922a250cb393d4e49895523c4c449c4e88f1c643449a9a2e623e285272bea19471274eca284b9f62964fc4fd6143c2ed150d321e9588783fabe4eca1851a4e9c89f8b3a86ab84f43d8ca534aa8c912b24c5e8a12a4c105493916534cc1276604ab96b0a749ca88e32564b53312702f879634478c4a8a28a4844b8d12ca38cc38af2e64b55512d584624c7262454b88419f6a188f97a26410e302a78b7a76146578c3a2a29e19a865745594b4ac156a291555c5fd3f09f982b188a9730cf55c4794525a4fd4712b4cc0568f8b514634ca88830a158c5e47934a55447c5e966614a78c71f6878598fb0b7aaa1a6878a904351455a3e21e3ed3307517696814ad8a3e17ca192d27e2a54110f066a3e528971f62ac831b155c3ed6310f21a4ca9a3022564f4ab88f3165e4a890d21e2bab095505d276a187b0a7a1e9694a1432959f0c09422ec5e8cd18255c968aa2762c6c4ace2568a852a8e11e9f8528e315e93887a9a185435334e4b7))
(br 160
(k 9 28 0x1554ac9393127620ca38b09262ec478fb27e608a5a3e17a0a55549596d17a908cd167654b294b12b58c57d331552769385782bd9529e58d7351c35d2d0bd32a594a88a318258c968931ae25c958b91212bc47976a181c41c45caaa1f5431322f4c90bd0bd2946695d2a24fca58b7276ab86b9332aa4acb5a8a28a1c618e5c91f1c45e8bb15e20c18e8f9432a585166172c884c92d26c18849aaa19e31c5e83daba15c189120c2a28a28991a4a5082334368c128e9c89d80fa57aca574b198223c678548712ec28d470991829c860939136ab8348bd1264489c94a5146513921a585150b5a563049f92725a5346b94b1431571275ed552a243455895ad64b49f85545195131a5943397b50c9f90d1c6a68aaac212d50c4b12b5c4b512b27650c86ac6256a28a79551ae7d855d0d2aa4ac9d9454cc21a19ca50d2554a2a722560d69c89ca9a167534d708f932969310b54345909d9332949092b2a2124aa87f1822049399224e35d1532c2864e4a531a1b423c67a2a2d4bf834aaa2ce21aa1ac60874ecc795f55c33ca1a4e22a17a58c5ba1a3f84e50d1764b4ab8a910e49d1f051857c25294584c71554553b2aeae8b18609852ecc78c2ad649c6797f155324658bd4842ce9c9631635848fa7e1c6a2850d6317a67496a8e15f594b196b10e51cca95123e2aea795535c0d3094a8b0a0b95454518f58cb08aea7a28a5a8d716123e5950d0c92ceaa8aaa8e16a3285451f50d2b05b89b12e31c4995f272454c2963064a3e549571852f43256550ca295d1963d8af867a2a1fc5cc8f29e2aa8f863a7e16e9586387b1651a447c7f07f2e45e88129429495a4223e16e9593b1c6545453ed07)
(br 178
(br 43
(k 9 24 0xfb12553c25cd129e28c57ae6554c597f50cc38a7ade21e2bccf96f12b53cae8cf29a4fd5715115e8f87b1071762a4658e323c23ea19255ec15e2f6519f6938939a612710f62cb795132d4b171256142928d34cc1528f9330fb32c508af2da1762a46915629a5e8a287532452c518a127235d2717f14b47cb990e608bd94b2aa4e4b3971051ae6bf89c83f0d3205330e307e5ecab96f1922f68f95e2e24b88393f2ecae85b8d31075450f0a192e5ec2d8bb15634c418e323e988a196722a5ecc396f2ba21c4d8a5a4a21e5b8a1a4e47c1fd0703f24e575393ed830aba6649cb98938aaa0e20eb3864a664345557f1732dd431a62fe47ca8a1e31227ea1a7227e5cc699762aa55cbf8e32a25bc28c9312e2049f8aaa0e4cca78c4a8a312196a8a4a1074fd434ac272a89815756b0b91390a355c8f89b4e435897102b590716b5141c4e314534c5452513153c2a2b98934fc32d4b4ac4789289294219a5c88f34a53432d391a699899838a5664852d0f5ec5b42ece330452cbda4e24e2da53d331262849f8c920e2e66b8d3051a4a2749894b19253d2b14d167284a593f2ba305393ec1c6a58a31763248a95d25a4fc3d88f01fa5628539182296998d324e54b1e1511d459cab86312e4189ca8623e938b995519c49c9d0a32ec4e56f27e24e678a88cb0c3a9e33cb996734a274a328a34d2b13d1a64fc8697b23e16aa890728a878285a50a311e4ac9d2725e4668519521528a82ac752725c94517a15e28cbc88312e528bc9160a55e4d10712aa2ec294a313a2f4b52dd3b)
(br 34
(k 9 29 0x3f84c8d65853d33e6c4a89551ae1421486706119463d1509b1852e45d8d11523881f8f65153907f25cbd8ceaba2f64083451f2864789ca9a2be8681fb2218e43c31d2b27634c8f85849b2f4188308879a625c2acd71431811c4c71396344aca895e12ec885799a27447c698f608f2f4a928431c266479424085e9a211e23e1f9769286044ed612a24cc4b8a326434d4f1331ec28cc91022566887d91e49ccf0afa7e1f621cd382ec509ae4f4c894557c4b5832a23442ed7b2aa4354319e27ec78b99512ac2d50f038aa210e698aba8695825d4328a55c68850aa25ec6989ea9e47c67ad634e21cc79c60ab17614c348c71c53b0b51725ec648bd1a20fe5185e9ae33d2741c2d4574d721e33c57cc92569885a88788a8b50ea31c209323344d87d0992744f53119d6b443ac228c1c4a5192136869990c7574324bd28a0ea2c20f4bd28624a95955024ac25a854a6217a45892a1a1ae5549c95d0fa2a4348e216a5285489b20c6485ea8a508c789589308b1c4678a309651422ccd10e5a8c920443450c999ae58c9c8c92ba938b192b16135c8f871a4e2ba1a45148124a6b43a90d4c44ad391310fe208408578fa2f457c750e2294a112721cab0b507516a3f83a97a3342f59d152294d132c0d21964089d17a4b89907b1562647d1720d6498a194222a2f49b081494a28c793122a8688f8c734c4fc2846356729650c9f8bd1256c53319247c839450ab12e9d89f97b58c2845e89b24e688a297634a634c4a72362ccabe2722ec3a90f27650c0fd6723c2045489b1960ea5a8a11551a6c793905ca861e94d0bb49ca290e574c1)
(k 9 26 0x32c9c8fb13916e2a44c8831ae3043288115525c3ec3f0a35c45c54b0b720e304b506b2e2438518a794547d5f50c49c49ac6286988a193930e5f44b9312969288faba1f628ab1a1e151262304a1aaa5342994510f29a514648d64e419d5456711e5aca1b3e2ae59c650529431f6aa860a1a33d4f0a8a6217a929a524e5fcb594527250dbd097142718b3865a1ebd88789b272698a897119221ebd90d34634cab92728640a6616e2e25a892838855c712d4cb2861962d4a18bd26c4945914e0e319a5a83898e4184ecb72d60849291e14e256678c70ca2f43103299620816a929026b9520b08af43c699430d34ad2514e20c610b524a43cbb28a16e2d49e9251d414a4c8c6a4a6243a95d0f2514368bd19a9c85aa0e17a1a64e49287112e32ccc89d17a3a8878bd2a43345499d13249c5e9911641d469aaa2765d88110d2c61849c8811062ec20ccd0b25284c52535c21a4ecb70bd4f42dca9071204295312da5552b0988da1246689d1020a8438408e24fc5d8d738a27a958204cb20e92841c549d139226d2558c4f49d10729e24a9e95f2dacc8a182cb329685e9320c71c44e8389966644c849644b510d0e21245495733a24c6985e93249c9caba32217a5aa8a508a582a469a1e52c39a4a1524189282a25c6b86989d2049c8bb28a1021321a6999523281f838ae23a8b098f2f41d55d06515e2dd0d075262939823489d8cb2a4638d328a958a727226c4983e99e1ec868750752f45188f09d41c60a5655c698cf25a52cb888f13657cb193b0b88d23895d28a6a4939320ba2f479053a5641c3f85b24e2f4968a313240895b0224e649511a22e515)))
(br 61
(k 9 31 0x51abe55ca58aa8c3ad65151f12112cd494b242a195728a26ca79c7356674c09c320ebf88f8ce1cc2bea192625c28c831396cc484839ae286b890f06115547c6546b9852ba4e54b28a23ed5851a5a26c93b0623e5c59314b14357caa8cf21e698878d7346c78ab8d128a60cd596738e63d6304b50750cc08bd32a58c9892528aa3861c8fa9e1822d9b334e264b598f38643ce305ea0e14252d0f30a5549c93d28a28ace92118124ea1854a5a1824989395e2ba8f8b0ae27d8a6847c578931ae59cbfa968795513614552c8f97f29aa789ead65b4698718d349c43cb1a1a4b449d0710751c5ec6b94b262564b696111f49c4c96333a55ca399521a16a49cc110718425ca5a8a0c29c8a7ace2be9283095f5c4224c999f13d49ce389b11f38c689572da2646155f29e604a39675fd430b199667857cc799d41c43cc08c751c538b31822bc53ccb23e2c6939f628e50c2f92715e5ac24cd72e233ca30bd21a304b8867aae1825783ec6b4e4908e325a998939434559b)
(k 9 33 0x47c9d9572dc4c92d15550c9e898afa114a92da15527a4ed0f1ae5b48aaae554cf90f2de58c9d8cf3321543094f0f249440a566b4be96b171604868b8aba1d4cb24e41c5e86553d2da9084905ba5649c12b1141fd152a4a19270715540257121a65850ccb19a34c638bb16e0e44e86d2ba0742688f32a454810b51029681c4cb28619c2d4cf18e2ec9387513a16a538d309923d3b13d4841c41144c8831f660cca92701a08f1c4cf2420e43085d0614944ecd31554b4a903ea4a074638990f443ccd0ea0ba5d8792942a42a52516649c3a830a2a5eac232a5ac27a5a8cd1a62f4334698bd0f4108d733a5f43a8bb5841d48f1a54b4106248d31611c46b90f0ba4acbf865a62665550869075849686d2642964ad55132684d2aba10f1062d4bc85327a2ec8f85d0e241c204b32a44c85a88323e14c9e8b32dc43c4f48357c66c7310f34c4eda10fb306989552869280fada50819660c478a7116418a197647c4c90f14326c5755f14334c43d6d284aa9b12625c54505d859294368ae97a2bc209272da554284a915d334495b10fb454285810a29c85a81489596a5b44ec50a8a47ccc95d4f45144507f12c0e65087f2f45748693228a3e85b8aaa861f4ae8ea2a4698868958cb2762594332a8a83390713b24cc78d710743c3a95d1452f441ccb10f2bc5153913947cfb13f17a242658d728647c9c8bb49cc1))))))))
(br 157
(br 106
(br 143
(br 134
(k 8 20 0x50c908c50c554411e3996e0eea58ba9a6156a09271761221e949060b4a505651510ab57ca487d14e52c95a2a1f43a9464bc699125285193218a4f852a423442e4c90d3061294c70b90773045587d57c294908610da264124c52be0c4a6a861469385194e182348348519a25b851996ae85196a1061c6518770a334c574a50a52d4348cb14b09f2ec8f14d16a8783b97a2f25385d992264810528519221681dc612ac608cb0bd2dc4e55f13938c28d8d024c7728c34875102238698c1176878b796a266534929212926389399218e49c5b8d11822d4c88d305a43c9f0c913e43d4b0c929c55)
(k 9 29 0xa9a564c4648d116a41c5c4c696f54454c9129e2a69793f15f5ac4c579266262ce828d51302e181855bd415c54d12b2a6694e192f2be535491151966049994d52c645a703115d0d12054908e2ba718a09062ba8385eca94fc204731a754454cc915e153275891530a920d73046b4e27840a962e2625310aea96b5aaa2e24ac535852925e4d3a420831c6624b895f24e1cc13daf554a195d1a631c908a32e6928958c2b6e5bc8333aa09492f2554b393f24e12b38caeb0e16f5059308369cb58a988e29a198a897b2f2644d38a712249c9595629a286aa9a61732ce525415c45952f1a71216355f0a9a828a8a6a6214369d0715d494bb15d14d614689311891a28a92715f28c344cf88318e564c395d112304a6aaa1f65cca0a5616f31cb995114657ca595534c50d4f13136261cb79911a2604a4971115544938e1a8208ea194b38c2ac50cbb1a728c698aa2e292898a669c868cca9832e6ae84e9652f24c4aaa9a5ec9995320e8783e8a99822e47189917a13f304ab19229c488cb12618a9985b8915ec3252109d18731d4309d1962e69994320eaf8908f211a5045e88108e27c5582487d2dc929392e2282a689317343caf9761762dcd10bb2d42ec344a697116ab99551265d40551f4bb1262f54322a32c18933132a88504b29760732445dae234e9c8bca1e0ee29c418ab1769592134d45))
(br 134
(k 9 30 0x4ac25c538c720e9796305194e5d95504722c14e338a625e2ec5383e32c7184b927069a9e278ee24228c4089311625c339872ae59cb785320e554c4895aa238c5b8e62a229c830cb12d53caaabe16e1dd4718a2ac689031f641c298954bc5d85b1021a43e883126304639430c622cc497b24e6480751dc298bb0c6518a70a32e4388539a61a66389583e2d449cab12b24d2f28e488555250d34b429ebc9634e453c9390751c41cbb0b618a648344fb4c41c45b8d34aca683250324e4ad21090a9eb7832cb18d311a50ca312e24c5d8b50a74ac2ecc10891724e4b74bc5f18f28e25c4b54312d34c4c5152421a65d8b19392e21a44a8a513219c7d8cb4bc1e44c88d22a6487dade1462f45d834d9f29c4094d0e22ac4c89728e48840d215448f060ca311e2ec55839a0e10c5b0fb0a3294832be2560ae608fb1922ec20cb519760c478ee0925383987709a20cc1963296256b790712557c9388f14e4c56705b24e998244a71f6156609a614634c7d07d122718968afa4a13c938978ee4e42d48310761454d3305363c50ce315554423cd32428188385a99d036958e32664b49327c65432d270971963185296e0fac49310c10b73452b0cb26423c8d095a86648b90cb1c628cb38ee2a2bc846825d8f49ca712757caf0fb189192c68d30d35e44c5652662bc3ed571392345645952b4bc448cb131171614aa8af16a25cac96511e4cc4a9572c2a884cd4f5ec3ecb2a9a18aaf82dd2d41d0f)
(br 146
(k 9 26 0xc55c46087d96e2aa959491075ec4ccaf24e2e690899a620b611e81893ac629c3b8478d22f42acbb1632ae57cdb96531229c38d474fc2a41ccfb28eb883a95e26640d4f19609f3ec2a53f20653c830b9aca6353912714f6352b06093e4843096328e2eca792b34c53ca38539a618e9f92b07314a4f896a422f4264b914f4c4c558440d431f6418a715f61ca68bb2ce4b457d4b16323ccf89382d869584c38d314e624ae8b2b02aa8418c22ba4cca495f2f649d4730a1829c85388f2bc2a4cb0af50c2dc3695715e2a4af93320650cd11771634fd2b17b2c64e4a19891a22caaea6228e2ed2169c5c45852b296296b1a5e1824ac7d93908d106ac94303157c3b8639392866743b88318450c9909798225eac88b30627c304bb0f229c528bd31423c7d143624908ca97227e2f54d0fb34d450418a7a72548970a928c3ec470c755441cbb0bb16a718af99611e57890a562423a8af9031c64f8818aa17b2c25e4ab8c716a9f9211462bc5ed3313315e4f883abe4c427c5e9f632c4596e22a41ccb95f1f620e4f981023584658a725622c5284785f22a4ac6117a6285384f9f629e9892134c3141cd071713ec659032669784fc609f64ac53895b2216a7186095e4846592f49d7d)
(k 9 40 0x54a5a544ab868a6220c4c89d43c6985dc8373c319470a365c28c5f0875bc498ab13931c4e45dd2727c43d6b12d5d52b0c56044b85b8518ee2ac4b88732c574cb8fa13e256574772de4b4d7a8231a2c27dace0a357465a9227e538ba93957c2a6544b789316e9595e18e32c8f1311a20d330655c989f6aa88f15e2a4bd9515342c24ac43d9129a5ed5d132564c69492825d45392d4bc2aa578cb38c43c544544c934a304699ab1522925d45ccabb3acb92727e51c57a56172c685911e5352112b02e58943cb397b2be96898ae25cc4855330a5f49c8aaaa25d43ed4d14e38ca094925e40d4f041a5a34c4b959292614a894d2c651c2927197b24222c3142694d14e5ec5792127d2725e16f4bd73053a5e9888f2bea18256938e3141534bb0e632c418931562aa5395718e2dc50c43cfb1c69684f85592b14e31c399733029698a306a78b991e51d0705850f05756143c21d6b28e5d49c96f15629c2fae60c52a239a5e30a7189318554c27c979a620e4c8aca869584ac952ba2d45c94b554a49675145144e5852aa604b088b0e25ec9397532a50c13e51a9212ab389595516a32d4114915541d5f0aaae654cb790328e60d3f17b38c5f454cb7a82184a593928a5cc418e3534a788f22420e478968c48c52caae95928e25ca594d2fa6cca895f3ec5c56f15d53c5bd7b30a514b195310f4845394320659ca48e35e449c58d430d151c322a49532e25ac579674acbe8579435cc27ca1a8a17138c838c11961f4c094b2825447daae2864795f12b2a2978544a493e4fcaf82915e23c6294128e9c8a4af213f3ec9795719625ea18a18d116e5ec5d8cb23c23d4704faae50c5b8c52f6719670689f61f634abe312544a195e988a4834d6720e55c5b95d107514a187104993e324a197515e1c5514ac6894b30223caf941615150b988797b2be63453ac29696b25e49cac9412726144bd492ce51533))))
(br 100
(br 131
(k 8 25 0x2864eab2b088d12e628ab1722046393d2a60e254995096a1e5d495b123044ac97a2a10d4b44b89d32a6884ad0d554585510c538c4b4958ab08f2be454b2851aae6297527a2a4a98e32aa545410a92721a28a8a9a822ba5c8a990d29450d65122152878aaa962829f855aa22a64e4c50c52a250431539286434e347c47ca89612ae5ec9c8bda1ea6843cc519a284a68c118e272554c08810fa284ae94d2a4a797b5f408a1a52d21e318978a317957cbd8ab2a216133d3d25650c59d5517b4fc2a44f1552728f83eca32fa2aa8684b8da4b42ed5f2962c2558389061a36257b27c296439532fa5d4b19672865842789738d27)
(k 9 27 0xb39812a6344d4979165024a2a97a3e43c47c4c9952ea528388ea23ec289eac2256968a08478e28684bd4351423521027c734bc53cbb0863ec4bd4320620cc511517347c87a620a8a5e8f89713e4fcc088329e59cb092d57c23e549c61542568a8c625623ea1a4e5549caa651cac94130e5acb184553917947c67a1a5ec23e9c91512b5044798f19e5f55d08f1dc4ad51068a1a9385050d53c4c4b9a6621a47d0f0754844344e55d2666249888f12b5056113929e4c55715330e5853d0c508aa6261cb8a8623e53c9e84950431521272544485610c543c0bca90fb4cc3ed274bc21a59c469532ee2e4b8a3e4f4a79212fa584ab98f38c4cc93827c8350c53831a422867195f21e968bd88683aa42a197d1514e450c3ab0a23eaa92d21ea694605b2840a49716757ca5823eaa94625c318c727e4185088a1421ccfb0fa0c65e8ab15e0af13e2f51523c2ec1c68f92b31ca90a943c18c2bc8d484176a1a8a608938528c55040e6435414542bc5f12713c40893a7e38c4548f29e0488a9504e31f657c2bc4885498ab79a714e8f8b592711f50c6794f1f61f6988505b14ac4ad571314cc6909688f95230440aca534a8a1e0a18d2344508791465449394a90828c4fd0f22a55ca58430a66288ab1221abd8549f6256a885492621a2749694d2a29093329e47c0d686a8649d2f09e92e3ec439570d212f25c43ac250c458552725345e9553123042291f514cb))
(br 94
(k 9 27 0x2448f27e2bd4713314624a624752a25bca78af3eca994131a4bc292a6a3e122a189e99612269c5494329e5bcb08332a65042292f1969687d96720e938a71a12ca614a496114111f28250d7319eae90318911f575070b90d28a84545931a6888f90711a50c9111f29c434699431a75752d1414cca8850c8f9469389795d22ab1857c434ab47ca1865ac6156838a18b618e538658a911c6b10d3125bcbe95325e57c9998d2a2a785192f18269cae97d2a651428d2d14945423d430d629e6585c94e2a88392d51d390730732dc6581dc4bcfb0bc54c8715e5184392623e21d430af1f6938929452a253cae92716a4b817a7e1f624e4b99e0ce2bc6786b2a61cc1e8538ea49c258911821dc23493a0e4fc628b6048a5e286869a72a255ccb96f2ce4fc938fb0bd6307725e69a5611a10d2bc4952f0ee3a93d07a314678979465342bc8f2825148f8cb4842dc286b98a123cb193d28e29c40ca1a0e4a9652924e4b390d20641cb094f19e2a42d97d15ec68838c15042ac53a2a17334c254c124440c9784094e96883a4e0d625c438a70ee958594ab11e29c41ca51523382dd072d409e5b85491e2844887731c454639532562549390d23e284688910478fa538298ee294a32ec2dc838af0fb0d3524bd96335e4352f0ee1465dcb797d3025c4a896357c5c4a911f5ac47ca78771829089e89332c1a68f8cb4cc1424c98a28aab8a78d32664fc2987718a23ea48cb2a69c83153d4b428a2292d0a29023045c907534198b298ac2821c248b913d174a30b710d28c408b51522bc9910d18c2a49318227228cd34ad0f)
(br 82
(br 178
(k 9 33 0x9585ba6239868aaa52caf8632c625a488978979523148399d2e69696f28e68c8393d29e604a5ac22baab8870cb15d41d8312d2aaa989892b58d0f010743491315732a62e6b3979306a2815e5ba5628a8391a12b0af2c64c8cd306555975043129595312d554c2a7215341cb1af625657c9312f2ba55421e958cd41d5112d29c8184ad3937669827c68a5e9984c52d2a259c7da9a0cb2dcbd93318a534e31072aa1229f93d10740ca98c6aba0d141c71af60af5550d1394cc97a4e1731f6979a72ce6fcd28af35e4c4ab95133e23ca79472be534aa8b889f20e2ec4394d2f2066aa8939a614eeb8aa91e20eaf886a8e96857a7a1469ca862ce282ae9912a60994ad0d030932a286b141204514a11a74c44bd3d09555449cd10e30a95c495899282116a187d8d331c558c51062566695f29e2e6504bb12b4f4b709c96e4f50f14127a38c558b727e52c555272de4e47d89ea8a65850d3d1465444354110f53431d5514538c514d10c511a49c9f94b2e6544a0a7283a3e19616a5589d0a32e48f9430ab23c194aeb3a1567184aca123e5ccb397b1c6c385f4a340c28c15ccb5c432c3ca1a17228c5a92711a838818be84e272938d315216e46898a5e2e2b09a215e2d44e97b1c634857c9f2f638c3ed2719611a9ca66063b125ecaf895a4e34cce9430d2228348e240c5a8bea5e13a23c2c94d2c65483892f5c41a4e326525)
(br 160
(k 8 24 0x5d906535271564fcaa96f15e3ec9995712b4bcb8883a7253c12b5849f95524250c484c293a939962566388f0b728641c5d95d172314e32621532aa5bc3496e2bc3b85793e6243388f0810ca3144c92b266548cb0a3244558c3a5e1562de719332ce5ccce9555ac4bcb90c73868389f96f4e51f0678691332bc408fb242939572de4fc81893a5e23cb894f262be82ec57d391a61745a921171272c28b39968f88f91e11e1485d972272aa92d2c2a2895828d1f25a57d390c550c245571074bc4b8679020e26582e59d27418a659075841c5890b8a8a5554d05ca3e0fa3485b1964b4b716709718e63d2b1020c4a28cd16a20c314910c718ca69322865456315129a4bd331954c4224a78b74850d)
(k 9 27 0x5b85b93124e50c7db0634c59c68a3e519331f631c578cd19e0841988d0a596e584392a21063ec558cf34c3bae208d13e6991e24e5c4650d3b2eab86792218928c999a12625f4aaa7224e65847d551225f4c396327223c9995754c5cc2c64f9f690823c7d89f2ae5144196e41c65a1e0a9204688610ea19e344a31a62aa939713422446593906595287a5a27a58c9904fa3e2e6879072a249c9284fa860be4b4878d32ed2f09e863a4a509452c22d4a892d15e3124b4698af43c204a330a5c4112468a223e4893314b0bb38cbe96f28a2be2dc4b5612fa5bc699452a24082752521ec485195e1423149127c2444acb712b28c65a4e3124b4b89430ce5e45189d28a544488969890e34e4a28169072a2274959431c6df8af16a1425b93e24aa68c69968684f8c3817b123125096e514df88f8fb0ca6cc968470ee624a794613a65a4214516a2a49292d0ea2bcb719e40c659a231e274489321894e4614d32a24fcba9072f62569394317348449d792662965c51f27aa982393d1891a69597b2be3145853907d2bc4954f2f250ca89270b9a568f8db8fb31a544d294f16143d210af2de634a891f0e6ae24b4c69075e49593e2e24e487a9614b11a4ad451794b49e9220a10be5b8a3152244bb4bd59)))
(br 160
(k 9 29 0x2bd2b17653c9f86098929a5d47193f41c678bd97224e2a8c728a25658d2f2ae24e9c88f04a98249ca88891a641c5195316e0aea5e41dcf0651f4b398a1462a93913918d2de24cba8955cd450a99710d2514b59c629a838712721824a891554274af47c3ec1b4c110655c7199a29a27cab8b91394bd3316518a2553104aa4e554a90a28519651520b457981172aa97547c41d63083ac6978c6a62182555570fb5c45cca197d2ca2bc668b92aa9ca2a11e063a3e9c9571f64bc6587d26662821a9ca3e4a93d24e12a21a628af24e34d2b11f65423d890d313aa28b0a4eae95f1a620c7d8a932a534ba93d2ce6244a9332e602d6312b24e318939222bac08968a492b5753f13906b1b42489d18e514ab9071464f4978a1ac65245752745413e979072664b48f96a0ae99d1468f8e34e48193f1c341ca49631734bc50d5311f28a54d2b0c616abe94f2c2256574b092f4f447cb1a662de27e5ad274b43f0b520634c548af14618c4188f27a1635ac419531c69394d3024fc9992e4c81685da8a38ca68af1522dd210a31822be5ec2dcc38fb182a9a7eaea0e61cb596112e27c669c627abe95129e23d550915bc49c650c724e63c518839611651c64f8c7554a78cf4ac1cc57d5532c60ca898d2a65bc7d9651c65ec9e94358c27c534fb4cc544575535c441caaa8a55c4aca29634bc5753109593e96813e4489d304318cd095112514b713233c6593326219e968a69552e42d46543428c16a54c6689d1894351f172aa93f28a264b197d2de33c1c441d634bc33e8f9f611e988a1a5a2aa4bc83aae1f6b8a2a16a182959490b52e44798d48481)
(k 9 27 0x13d4acb88a10fa16e968a713d32ce095d33a24e5150d10d59c4f55127224e5c49c945314514e3086a5aa78285392d6204ce951152574a28c1302ba893a862e65158510713f25e9595f2863154915324e998b98aea8a6144e84ad5d4344098d14543c5acb512b2d69ea3e16f5ccb394724e61cb889e98224ea495f1714bc4bd4b25a8a85794f1652665ec7196322a1a6628a72ae50c8f031ac6cb92b0b9ac6978a290d2be58c5cd39163594235a712e38ca5ad60cd23c958632042fa4f89798a13eb29151e408a4ad6517d0af256b091f0ee50c5193e234234579c61529c9716052508311a8f9f65844483f15e43c9e86b0464bc47865d2513e33451cb917624a5a8608b917687892ac223ec084f8a34c42dcd134c23ec1b4a25ebd87d89f21e1844e97b48443427d6327a13ea39672c22ec41a4e1760d12c2c196e8384f52710d2724f51f262484c1aa211e11a43d1f35e21ea59612fa20e8195511f2d431d2115549ca912510749c6390d09911e09e5796e4cc5551f272544e304e89519a478a91c620c2bd1f13251caaa8627225e8799614b2341f69294b3124bd9721eab8b890f4b41072e4b291a5142ac4c9a61824789399624ebd869a621325488f95550c4a92d2454d))))))
(br 106
(br 166
(k 8 26 0x1734c4a89072f2434ab93931a61cb094954ca08a5a5a5ec5252724a24ab185e92509f47c1d4b0a5a50423d71039324494a508e244938a79072e65e4a088935ca8a8612e28cb189129219c3b87309f34cab9391264d8971a627c558af16e31cab91e5b4a88730af57c4949b24e4e45cc559511364b4d714f2e64953108f58c3bb2605349d7d08f9071d4be97324254428d2532c2ac9090d048b261f4a894b0e62bd1f08f20e9285d87d18e2d4608af27c1564f93621a49ca8a722c2544b694b24ea3a0629632c54c90a0e878928b9a3e67ca3854a9e184b189292e40c2e28f92224a658869922be9c89c9471ae9386ba1e9982d49f17a54cb99070bd43cb78519a616a4986088f24a9889394a2c25c89394f2dc545412722c25c52d081a4e4e4d11730915c4bb89f2968f8838b9324fb)
(br 94
(k 8 25 0x125304549512a6b995727e594a28245a528e2bd1512565ca4860af6182c392711f4cc408b991f2567d8a4a960d75f47d95d5442a292a1e21e5844c88103296b1e2561144490f1f66885754525a23ecc96116d2568697d22aa083e87f50c21eb989592550c7d86b8e61725b8959a214e3f8d320e2d85d8a88d32869594b07713c3f88f21e49c494d103bae2a789594341cba893a8218a2968a9594344356d1734e5630b92b253cce9712825d48692d1525142ec6b8a924a268790c23442fa5c8d754521)
(br 175
(k 8 23 0x102928931a64fca28999962ec9c95d26258cc591529209b5c4bf84b9761494c45157335c434910d732c3f8c916ea184e53349c35d0f0ee21a4b4ab94522aa985e5392865448a92117625c4fa06064a9e3b82a57329e31c4f9ae32ea58d316e14a5381dd4f2ec53ccb0a2a66dd85d8539ae27d4302f8ea27cd10ab2bc53c0bc6bae232ca09974c51f0c915d2424fd431215144d8c6aa623ebf826d7f524698a8a9620654453c7516e6ad6314949c434cb0750ab2ed2d11f27e524a792d17612eb98cb14e34d2521e838698c6aba344b690d2a653cb98c923e126878ab91f2c29c892a9224447c9d12750435c878c9514fb)
(br 184
(k 8 24 0x1aea49412da244524499320994b50d10d2541fca72a221e4487d8ee2924b92122a0ca18e4487713e2ec928b717335ca498715e52d1f02f24a3245b8bb13624c4b97d242a787d9492c650c578734c40733ec47cd30bcc394b1762a22d97d21e2dc498971252bd2b12d1734944cd0f15d43421a289222869884c8910693251508791e9088792e5bc50c9332c4f8af28ab59032924949992d14e4844357b11523c32ca512553c49490aa21474946b88f1927d8a8a3e12e24c3999b2ec4c48f9a62f665c4accb25a544b72ac1dc4d91509d2bc449493442ba8f826d3928e25caea2a2728784d32e49432c9289d16a2bcbda0624a9988a94b2a63ecb189d1025ed5908fa4aa1892aa22664fca894b23ea488f8c532e2e6a18af0c526c5ba5a192908ea2da4b4a4839a962927d887af624c68d631495443ed032de1f6698b690353c53c2e692a56a18958d721e1d4a894548463)
(k 9 25 0x24a27d6133a644408a49ae1c4b79752da0e28695315758cd88a588aa56a889599214752c9114b2baa28cfa3e2f65b4a8a1e29247c538af07e9c844822972092628839820c64e8710c147c1824f89713a29c5b06712b47c931150974345489d2442d4545251825784349123e35c0f85b08e638a8a1e1ae2866648f890aba5f4ba9535cc494fb1255443ed271032aea58be89315e5cd9b0af43c28ea492b06d4946852131a23ecd90f14b58d0d09b034a62869635b4126b0855c81544684af23e21ab68b0932102ac8b2aba1a5150b0a4a55cac9512ca244ba96d21e58d331d59502759324a292c89322ecbc9212723245b8d14b4a784cd971974ace088a9455b44549989319258c578a719635d7b1592445b4a595711572d3114526640cfb0c124a3ed1f0cb1f6938958b1a4a574a794512a47d51064ab24ad2112b22a47d410a5ae634c8695324224a998929f649c2bc9f17f40c8f8a888f98a49ca512b58c2bc6b9492a647cb1976ca84d92b1965b85b59534e282489614b4ab)))))
(br 94
(br 107
(k 8 17 0x478ea5c83a95e1555110225c8792a5142321cc6291e4889091f28423e50a0e12e254219270e631c628478c655823c488a1314839522a252c579712561cd1505848f2a425c879421ec2d84c98e47c584af24241d2513d2a2598408c70ce1ec578b314e2acb507324a1568c88a90f29a2c2929212a429d5108f0f6a18c49251735f4a10ab2869384cc972d45ccaf8549f631824c972cccb03151921a1cca091524a25c8f2ec13c3b8af1272cca18810f61d44fd5308a8c6478199261252cca297615e13cc708f12526ca108a89511a578b31cc2c62ed252a4c1)
(br 147
(k 7 18 0x50d032869e9072ba1225c840a8e1927d83a8c54844cc55a920ea2ac26cc11942e4b0a5a0915849ea2a2863256f083a06534a092d29246459a7220e31466d4329251d530b0a8640cbb1892326f42a88196a484a18a483aa42c68bb1614b49c8b082a92e62896a2a86851c4da1a52c698ab17258c538cb2062cd25)
(br 87
(k 7 21 0x992322d4548fb1822445950f1121f64ad2513921e9e8969252cc59551122a194116a31cb69032924f4ab9331364e4a785ca1e286869755342a22dc1ac75534ca8b52562cc5d8a924a8f85dc6d2825b45492d16a176c68b91469082449c84723c08f1fc910921e45194a132308452825d49085191a29a60992061166344752be2a44c94112b5f42e4a18a315647c5aaa212b3052505b2dc115030a92ed15)
(br 57
(k 8 26 0x21a10253d7122a2a253c4b5334649f82aa06122205491512c247c5b8a1292304a08814f447c8aaba14f23e478b72ec264464cb10323c4e48fa7a2dc5d8d6133464a9ac617619662a421224549b13d14d4cca8a1e21e9295626c29821126504304cb0ae0f46491f07e294324528591dc304878ce05e3583e8674fc3145b8f252c1f4519221922dc4d9520772ac87976142314b68a088a3248686b07f2dc90890a3e6386386b0b718c2b84a83e2ac3c89307e2ecd34ac264508c52de0f4548a296e34c28a9595112628c8c8811592ac998879521923e94f32c264308a31820849283d1530ec5b9492cc3246091e0932ac8686b11e3a8878a326623c6708ca5664c9990d1822a45090f0ce1ec4aca30b323c4654f24428a87852a1a2ccc98d31463049993640c9704891e4341664c88799628c970a933c4354f13d324494c10a947cfb)
(k 9 26 0x3143a9665b8431261462a89c88e52c998c709150c2eca714316e3484989e0ee11ea18c61194ac9989911550c4484730416e8c94b1ec465ab095a3229c5baca12614e318d611e8185854325612e5190332c286198a316657ca58ab2e409150c3491e2dc909332a640c1f8c719e1468a84727243c6bc59a56698484933122d42d9a50862ec485032da57c1d8cb1651ec3b8a9a322ca294a30c529c2847556550c14e5d84ba565ba0e11f0d2484752860b41d8650ae5d43d844a1a16e318499a61226288c90d16e504969211921651d4c523c2ed4518e1763043c85d91e2324493d0d22649c8c918a24899864aba28a9594d5f45943252128425ab2850a7a3444c94726652d250bb0b29769285da3e0f40b24352b1a4182a29921825854d0c94b45853318d2669c8628c915411e5d9492824e53d12551c1242257d24a315190d1139284b09412e228a95947102326a692219214a62a420b2132518519225c81ec2d97652c958cb1f64cc598a31725b81e2065042ad191f664ca5939172574beaa2a78b29a25454308a40c549391822b28a840a0e29c658fb04b8ce0fe1d4d329654440a5608f304328ab18e1829c83f8c7184a88816944943694228e28e4ac492a21045b8a91f6a083088386325c99860a72574a68479f631c5490363c28c1d47f29a5043d88f182264a59332cc2865cc58d4b15640d471663eca889e2729684b8498b31fc4348f26640c564b6961172a1817a9205e50c95a7a51440ca1a5a0b94644f08a92ea888c8b5534535070692847d92212252c6bd4d21a3ec244b333c50c9592d29a344b88c716a908184a10c12cc6989118a20e3eca50b70ee5a85a996182328959462a44ac90895ac66389593917d624b943c9b)))))
(br 100
(br 138
(k 7 26 0x1530995cc32ccf33661c49982b9996204bf9ab15947cce8d72ca57452cce895172595511511cca398d18e8c8a30cf34e838678af4f4c98a5ac609ead65583f99e514468ac98a2e64fc398cd13a0165783c9461465cc4d14530428cbb5c42e4d14ac05f52d7124e33cbc8d728e5649e9070ea9684e5531074f44c96b1aeaf8609510af32c54a0615241c8c9272a24f4afa82282624a2851262282838d115354543)
(br 98
(k 8 28 0x50ca886935a4f4ab91f1664b43e89f2b21b4468b90a32842aca295d2745ac9515f2ec2aca914b12225c8791e0fe2349590f12225c399b111e43471096abe288869ad25a2a44e8712325bdcb086abe515411a723257d310492c29082ec28c8f1d43486b13e2341cc990a32ac3f847c7740c9096f10d1192444a88d2a65443890f25c2ba8c8712ae3ec9591f20654825d0f51428ab093ab883b94126635c4889091e2625493d0b0a5a8c8fb0a34ac264b90cb2cccf)
(k 9 26 0x2c28c93d1194c4a8813475172938c49a24842e4578bb0bb1723892b0754c4ac8c12ba09891e8c96b2ac57c2395d12ad083899e0a11d4d108caa6a8aca1762be434ab50446429c4cacabe84085793a31c598a30572e41d4450453044344648f14e254518b90f24c860a425047f0af8cf2ba9e9751026c4688aeaa22ea8692128246847d511468f97b1ae32cb18932868c9270f22bc1f5750a313411e5789f1466885193a08f972b292721e40c578fe1569f89391918255c8f861282344ce87109a694bea1a1729083b8c112a1ac5d90719e27c5c8992354d048855a8654caf534ae8a696667429a3aae631c66a3255c2bd0f206028c398b32445d91e8c8cd3425e52d0b79392ae52c65922264ae8d729e5049895147c1fc7911921e4ac9f8d109a2ec8113a2ea53468941166468b29824857116519f43c4689e8ce0b4288ab24e40ca92c24b44c8d129a25ad0a322349095114257c4e8ae94d27a658a9a0e2f24f42b98d2a2284a595f33a2754312113a7d86593349c63d2b12740c0b48c92d2ba8f85c432d79464be8678a113247c7f2be50c4e84ea9a19e46a1a14631c5d8cb1432a4878a19f617229c4caa623243c2e50d04b19d3311f19621854c99a32558135191cc9596b11923ea885389999615621a4e1194aca59331f6284a892733c6a4bc863a7229c1c52d1434c503127235650b79531a15c4594a6a962e2998679a22e44cd214648188d1f64ac2e44c8cb0f64c4a1a4eba94a14a01612a29ad294a5585594231c4687b15d29c294b90713345c4bb182274551bf2be12a50c538a114a4683f8aa40c6588faa24b545)))
(br 82
(br 178
(k 9 24 0x54946698c712e1f87b06124434c8f0b9434578cd0b93142aec494f2c6244ac81f96a6884096e08f0fc668b75c40fd0f09329c4d81ccb793f2c621e6387e544a192713612e6294521a2dccb0fb16e18e65854a1e4e42dd070672e429d030fb28629c5ca4a21e5d8c628a1965ba561a64cca18b717627ca110f14d32c9589597241c5d4ccb2215f4c5711712c29c8b8aa229a3455d091143464a390f1f647c9e94f1716444da5a1512e45196115e5c46592d4942046596e2c20c26390d11e63c2d94212223c929951a423c53ab23a84345491932c8384924a18e508c50ce2565c847862a0ea388399a0e25d85d8399522d45196e17224e6591f11f4e53311f0a34acfb2ac344928cb2823344aca917952c434fb0e64cc4f8a391e24453d2d1072ec4ad390cb2660ca7d907142126868b19a65350f12540c41c5d8cb49ccf0c723e09131d7114e1d42bd6124a49c31d0f12b2324f4c591f0ab2449385bac626c5189f9f6256a186252b31c8199614f4b44951f20633c939a624a3eca38d32864e45852714e47ccd05199643c57aa20712dc23c23e95aba6396107d25c13a878d616e3a85b94e0c45dc878c724e578aeaa2c882ac0e99616425d0d08a2c24a8488ea57432d2b01fae28f8558972c61884f5614e434d4717140c1cc48aa26288789123e0c4a396a28247c868aea720c4a897210f34c578c50f22e44ac3c9252be4b4a98632666383150f334664b528499)
(k 9 24 0x2ea2655d1195f45f5032ae1222644e95d51457ca8a7228ace9611713329684892b09147c6584919a58c2c8bb0b7112318b913e4e4af895b122c6678caafa32a685194341c427d7548413a2652d10f2ba32a2a240932274a38ca9a2504315c519166443c55a729e8ca95111f5049c8920c6464a8941674938a89a538a6749cafa1a2574b88c55e45e4959511422a29caea2ea4acb997d34a654548d10e24b52107da1e57d2d2de55c43d3f4f4558c52965048394f272464909712ea50d6104c8a0b1a18a8c92d6549c8cb29e8686293d12132c43d57069a568682dd2b674bc89ea5a4cc5cd432061325445095f13a176259210b5224bca3e0b72d4d119d242baa8a0ab9635cca58e653cbc9471662e23ed33163266518a3a421661429093d2c25e44f971152344d30a5ae6a18a194b47c284a197617617690a0623257d5149559103133107465392ba4fc8689889c9794657112d19c52c93a8e21a545451a54842064b5432f21dc9895716647d9515749465cc79790b9177344c5a3e55cb08972624f819a5999d1a6434a595d31eb095123254c9095726241d0f10310d5c434d3928e33c34d250b732c126678b7196878ca9250b751ccd3ec2c2545072e22f22828fa9e2a6598af2ed4d))
(br 160
(k 9 23 0x31cb78248654c117c558b1ade8a89391533c4345245f314286818aa2e24a8454ab3342de13e2e48398d13a2451f5954d0c10b947c6b89d12e2ec4a87b18e182598c551415723d6f544574b290d2425357d0c5014982348b915255c9f92124e33c8a96e07d4656b35d0d29212eb79390cd51c435a312d65ca888ca6620e69a9621a8189c8b99335ac81a3e2964b54f0d72c69e84789f16a314658b332e334bf91f2a22ba51d7129a35d4309ca3e2445c9f62322d4a694525a4cd3f09fac23ed270a194523e5256b2ea6545793d4ac066094912a22dc6693314727a5a939067254464d716521a9588aa8a1ae25c958cd3ec6326412a4e8b70d71432ec9598233c254cb14531c2ec6512721a59832922176548b2afa54423e328bb09a2cc3893f11223c518b72a2434b90c148419ab097d16e31ccc97113e24e5d85454d2c28c92d14d484959451951ae8696a2be23c5b8c719b2ec5591f0ab35c9888399e19e59881ae22862cd7f45481)
(br 166
(k 9 26 0x494b28a18b509d4944e48795234c48823ca94641c4950713345fd6f17311228855aa2b8827971514594929721021224793f654274548b3272244a29951723082e4658b9a4a34ca79534ccce98b23241cb795d12512a2bc96a962deb89470499ae5c46988f18e2dd4308124a19aa489714949cfb0fb0ee4f8a18fb19681881a8a10f274308950c72450d5843ec1964d9034943a8d316e47c1d5390d708ca28a3a9e07aa184489d4344349f8d32864a89994329620692a4e0b358ca58d70b61dc9293910d32c8fa32608638328609491d4be93d0a21848f0a91c452cb528a4b42e52715d54575040cc5ae6b2824ca7982a28a9a921722628f8a96542ba60847cc14c4a497b0af19e7d8ee15e4da8a47c518612f657c2694911f59428d3116e0b924c9b15e13a3a85da9e40cbaa1a2665ccb188faa69e8a293d2bea18608608ea52c5d8b70aa1764a97d49c2e5510952ca3349e9752c6524a393913655c3a9033125c4d1086a3e5250711f1765cc5cd0f28e4cc819491522bd2114328e2be6b899a962cc15e7da1e18251843cc118e334a1ae640c9f8819a20ee3346b8b321e61c544af2ec41c3bac6206334d34948d)
(k 9 20 0xb52445249698a4549c89294223eb2aca1c433475286674b696f31a1151c51925a4e421a5a91524431545584584a393949c5146389698a13a3893909d2a43145164458c24ccb2325ecaf95315350ca592d2662a62aca29f69f82ad152a622a62925544a12ae434b88af26622a8185089f50c2bc910c13ec5383a96e1f6968399960b8a324888d2a2598a584889d5c51f11f1335cc86a722662ccb28cb0b3434a2a1e478a492d27218a1d49107528466850abe24a454af08d2a45bc52d153044349c88a296a28a295143c53c1244895f1d42446519a2bc2289b18e514b509ca2a5d453c9fa5649cb192520e2c6bf895a8a5589996327a4e402a8790d2321395ccab4ac8f94f286b2850c9f25a4f427d1503cae695826d2b43c4e8c590f1731e47312b2bc27d2718b15e8fb2ab58a38be99623c584cd27243c514fb1152865b8658b896e2bcc8a5616a6981accb1152a45b9660c71a629c818a30f29287d1125d44b8cd0b22d414665a1a2729394224a16a668d3286a88998fb12b12b2e27da4a31eb289d28a24e8a8b71712bc4950310350c50cc730463)))))))))))
(br 106
(br 145
(br 129
(br 103
(k 8 29 0x54417e6293f157544a399f0b20be468af4ac2355f0218339762bc5aa5624a5194b0e620caf8c535c59c6291e1ae2aca8af21165447f04f92b2fcc385328e69862a5e49c5e4504a92a259c5f93b23cad91d2564bca395f2422943e95128a27cbc976256c58568a934c51c5308b1563f8630b3a7634ca488f24c4184e856952398a382da761525d9510bb49c4f893ae614c3f8833161cc5f1af2f212c39853106264498ab3165783e92718a4bca592b0fe56cc5ac616d2ec4e8af2a2514ab95f0a620c2593313227c3f94b08d16c9387318a6ba0e2c62c624a3895220cad88d07122c2e4bda822f412c9685a9ae574a692f28a5d88a9493442acc505b544fb)
(br 107
(k 8 26 0xfe5a8c518f1463fabe31c4c8230b917c4784f15d15a3983fa7e7d82997a2bc4fc26d5b12c2be83a9609b12ce90c50eaab91f02f932958518b629ab58a88bb08d152518a68b652c9f81b18e2bc5e8bd9d217657d1f2d60a92f52b0af26c136548b9264931371d241c62c9babe16cb5a4e24e10751caf24a30a5189095a15e6483a8571125a892ad615e2d46297613e314578bb13c13e49d073a420e4dc4c8a357cb58fb17c3ec5a8909361365e851aa2314b58fe0912b45e8b5151614628c147c7b09b17a49caf8bb0bb0fcbf054d372ce24c4dd5b63caf8c917e64c2f4e91765ac2fc4788d49426cafa0e15f3ecb909f2ce548584dd88f1027d8be17a958af8bf176a884d87515324c6489909b28c4187b2bc2e45455f34e514a48e9076534908b512a41c488bd18e06cb584b17e2bc2e4930b63f815c8f4fc63)
(br 105
(k 7 27 0x2fc9d94b2a65dc3f9a72ce11f1ed5b13e49d3724a59c199ab07e66c3198b2a652c558ada762fcb187312647c8f09f23e2f83d89315662c27c9b2aaaf8b084a93697864cbf23e18a978ab4ac4acbb9275ac4dc5ec55a8e22c5e54b12f58c5d8610e61dcd591f2a65ac54c1cd8f6ec26d5b15b5dc24d8b0ab49c26c4b0bb2fc56c478c608b2fc5592f4ad0713724e62cbb96327617ca587713757cb592b12b4bc4584f97e17e8f854a0e2e453)
(br 99
(k 8 23 0x960be39855a5e1765fac655ca395f26e16a274af8f611c23c2f2ce1762b45f07b1dc518494838c62f49b97e09f5ecab04fa6e979362c628c2fcab47c4e426c9908d304648d125a484af0bd16b2acaa9671329585d89b25613623cbd8ea498328fb4ec2ec58d1f06323c14c9f0891cc2b840936102b984d85293ea384da5e4ac498929560a317c4188f4ec11e4d8ab2bc0f69d94725e4e44691526e4ac3983f1f628c4d8bd09a224ad2a408f26e48ac20fc1ecc109f264304290e60e6ae8ae9562422beb095d1842ac3a88f14a2eca283d9224844c8e217617655860936348b0ae66281d5411331561f4910a517a3087d8c61565f8af1061361527d8ab15a4f8af89287526c810628f6198490811d29083ec9b17c6447d92110658cab96b23e2fd6707524c7f)
(k 9 33 0x8f15b13e839a7146524c99831472b6bd9252a65ac56d632ee2b6b38ad8ce13c9f8b0abe4bc1f6b199f47c47d7313718c17c931072c61d92b10612d2ac9c9272aa59cad8630be2b49295f23e27c12c23c7111a3149282f13e15caf91f09e18c1f8f620e5ed2b1734bc4dc492bc51c9f67cb098734e19c518930c6534a992f0939467d99709e2acb193f1a323cb58558554fb49d7309f12741db30319f60fc8e88d18a69cb590759c57c83060ca893e9397d2ce22c92ab634626ead95f24a124b592f11e2ac4195e097ac655a560cf922838306d193e13c3188308c20d930b648457da71266fc27d2b1464fd3b15b33e2e649d2f1074eca883b08f4fc49896093244248408ea16c5a94114667d1f1dc6ec14716d7b1164949083eabe4f86098a2f4b9890ab64fcb386295e11c2ce3187524c2bda712104a478cc96a0c67485e8af4ac294a326c24e4e8c116a2aa2b69394924a5cc2399b312474a3048507146ad92509e58c2f9bb01608c5783b34620c238a892623cbb09d62c34eaf9832ae5ac4c95b126bd8a8a960a327e46a5620e1765149f9370934e4c589157cab89f11e4d89395f15e3f8af9271454dc24d9508e23c244e91735445692b5b413226c5107e1324898a0768f8314a88bb27e47c57a5657c234c49414e4234ad04b1fc5442bc7f0b2648a593f27219c275450b2254969216dc6549b0a3099314609214741f49d94949c274544bb0fe2449f92723eb195609315649ca31122b44f8b518a58cbd0a30911cc6085f1760a5a4a41d5f1564fc9593726c5a81f88f2bc3144684b0e94ac3154927e1569b9674ec2ac7f15cbf)))))
(br 94
(br 105
(k 8 23 0x13650444c7717e58d131022826786117667caf92f14331add8a695a1025f90f57423d5103487907530454aba2045c8a295a2ec8ea6e15a4884489927243ca292517222a614a290f0614e48e98e154cf8aeb22272a898a0c250423c990d22a4488551023051f05da823049298512243c8e92741c1ec1ec3b2d62e4d18731272acb08839162ec23d432b6a98408bb32aa896129a4b49992f51ca59770bb49cc889b982182b187314756c5753909b9828e84955125e50ca69391511cc60a3e2ba474b1a821822040ee5d922176bb94b24e47456a0ea484f84f8a2136548691722442a8ad1025dc12a27c7d0a33144897e0e61f81dc9b41c33c63d6711c544a2a1e30424c398791020fc319774bc1dc83a3e09f224b72869589786299e152478bf13e0fa4a4959822868782acad674205450c547521)
(br 93
(br 37
(k 7 26 0x468a33363144d92141c7d96b18a5745193e10727d630911362783047d19c244c71370f62454318f4e426ce907d4941f51d05529c41c3a87e24e348a1a1e21e3982348f18a29c4dca92bc2924d93713e20eae921276494a887315e678679371821ec24c60a0e494a183da1e2bcd707b1225ec244c512650c5749f1a28f82885145123cde84136e5ac3ec9f24213e9b89323e50d3f)
(k 9 31 0x2dcc127c1f95324259c26ccf0793a42552b0b21842a84d88e29c3d97727644c1a24f8e619e6b87da7e322322d0a1e2a22dd1f18f079484c51652a229a8e8b7b424a462a4a1ae1dc898ab27611c8f87b24e33d3707b0ee29ccf95e09b31c2dd3f14e4544b59115b4941549313f19c2bc19d374ac2284898211a41c7b09b5740fa3ed5f3444fc26d5f16e146958ad1a254427eafa860fa5789291a27e9382daba12262ba20ea254688e9484312da12222426c2449f1f434824956292a88538f60c641c8104f92293827d4714158c9da7e13624e9fa3a1824ac3988b2dc5448e94107a1544087724e28c6114109f244c509f0f62dcc09292b22047909fac218a23d4113e43c5a9d20c5514468730d2908245492bc41c238a724a26cb68611492442a9b52a24549487b15e68b3a1021823982055d4842a5250fa2d42a92d1d21e435c610c125a5783e83991a688ae9495443a51d18a15d26c3095f18a4748781905a094968a915d1cc34912328929512b65b4e09a13223a44fc9113f50444c54aba125575610679122ba6391d3ec11259cc795f31c8e93b24a4dca390f41c27c9f937304122b389b28a29cce93f34428e3b84db2633c0ee7d8608fa838839ae4e4a288b2a23a45689795b28a59c458c71d24a8544fb25a2784898a13e344519514941364fa8625e344a71252829f85190711c27c7327612a3149393b036454198cf1022ad3715d28e3da9209b1671dc6b86118a4890f2bc286608a2a5222c57c730d21e4d089495218426cd714d3a4a88c548583))
(k 9 27 0x1d24f98e2a44ac590a948487833d472441f8550309265685490212658c9096a12219e5a9a211626cbf04f86795e4d8b61362a43b83f122154ae8f60b91f41cc8e9020ce4751507f27c2049b0511d426cad12a0d12fc544e90cf2044a87b22a3c85c8bf5041441f4cf14e0fc2e48121e14e959530e64a4991152d43144d92b0a64884d95219e136548ad12a1224c88114e1e44558109a4a42a5210ea6386285f8c60fc4a85f92519c31d1f0fe24e5c89d92b2dc97874845a1e56c4ed3724e1fc8f94e308a18bf13224c4f8a48fe19e6283197249c9082e629a265b91f0e62b4af28c14c29c44cb71a224411c9328c8389b0f61263b84d91249c259820fa9591d07e51c4f859304c58a39d249c628a312a22c30862952136234458d21364883aa4254431caf8b713649c229512425f85f89f136224489720753045f89123e578a38a32a6478b0927136569560c61264d8a724e2e624cc087315a26caf2423a4608790fe2f62aca90af50c235511322042bccf35c09f16eae84fcd713e2ac958ce13e4888a8e6608790aeac611435c932a46281224d95226e2399e0f63085ab0212245827d431561e43b8750915b42829f98a2825b84f9471aeaf85cc5696d16e4d91e604678678b72041cc8b0ab1522dc3d8c21024ad1f31c0f66385b93e518a995d16535d5108b09b2d4259490ee2b439891344fb)))
(br 104
(br 113
(k 8 20 0xbc93711a16c4fcc124e12626c26cb50a94b4b71831e424c8b0ad5246489113a05b4fc479760839762ae23c9b13a5b49f24e3b896a1e4a906498ad51caa85ca523a8908ba126b683aaca2aa9c82e49312a96937060a524c52b02da522743e87726e2ed1505ca562dc5d93715c176908c3a524c49f159294a48a384f9312dc529150b74aca48a22868785694926223c60a4a5788385c95e2d4528950712746083d81896e548608bb1d42a5830a91dd1f)
(br 93
(k 9 26 0x544a488324a44c2386312508f102a48a4a6e11c102a4a6212218ca29f614927c7d2263b867c9f50c50c488309521347b2be4ec41d2908d5245a97e17e1d87529a58c418cf0ce0c741c8f25e20e11e2b45491a4bc9f8cf0e22444b1071dc1ccfb14320e27c4792f19e1dc2d5511f6118678ae9212fc9f91544c152488a328a2f92608d2b45488b25e3ec4a8b514649c5396e2be08f204304fb09f4bc5f921256a48afb122a2a183388d0ea288a303d2dc9485f8b720c9b0638a716e408b50ee17cb68cf0aa9029384f84d19e2d44bc9316e2b49b16b16e49c3899209b564978ac93e2542895209315239a5219216c2046515a53449856a525ca5a27657c54429ca8839abe4f8af8e22b45249d2342351309f17c238ac81cd5d27c3047b312548478bf0a91c44e83d4a4574a494522a2d44e84b1f403f5253b25e20ea697b192624158476742b44a88d1f628cb747c2a29281ca724bc14e549434b44dc9ca2a1391d49b12522a5b49c8a90ca9583d8a221e49c4788b04e2a52912b12a5b89284aa1e24848a9215b4b4b594316e4a45689513162460951484af)
(k 8 28 0x4a85b8b64bc23457c9783da3e5b82d8c612c2dc8315a7d816cb930416c1ed1f15a5b4a88b91163987da921f64884893a1d42a4488ad27e4ac9b04d96e544b691524a5eca59552b654ca492b0c24dc5290723e12c3d95e0b72bc2f8298af27c2e4470c63eca885b84f1f617c259361529785c9464984d85296e22c2dca913a24422cb90a925a5a861c9b2bc1f6498a324e3284989b12c2d451a5e678638569462442dc5695e1263e851972152259920b73ecce95b09323e2dc50c7b31ca587d93649c2748b0ea08c5791e0a93ec7b0fa1cc9f89321e4bcb68550e2234898cf31c3a88118213633cb50932e44f84d95e5449388b1dc31c5489115e49ca705ba7657c57c24c5b92b1164e424d8926e9d8a1ab6454a31361820ca13a3e92626c96860972948126468b7136518f612647ca496d10625827c8d1721847124e2be28c7703b8b728c51063126484a485125249caf07733cbf)))
(br 99
(br 125
(k 9 30 0x2aa136319571762ad811ae51c5388317626ca48810ce17d3f062ac22ce2c2a4831a7e2ecae92957c18da11571c44a5311a40ee55b5e05f2623d8bb27e2ad9f0771574fcc108b0c63142f0a31491ec9d91e2920be35c6350c2aa9f93b08f1563147712c0fc4fc2f8ee2b86296d15228d4115f0ee2acb39535bc0d757c2fa921c42583ba7e0c64d8c7aae0c62b8c51535bc9589a0f654c13455a9212c2b8a71760fe3192b13c1dc9d8bb16c1844c44883ba565589b0ea19c4183f96a0ee5684d0a623c5d8988b509b2ec224a90a91cc62a92678db8ab18228cce96e2864f87482a49f2042244ec6323cb69290ea2641524792250417c77156282134c509f2dc1324d85b8a9204a085b98a67a5a1224c43a83309108d2623d9910e23155f0ab304a08afb2e12c2ad6d05314e3149f01f9468981ed811522683d94117c0f65491e18a2d82aca9141314cf97609a2ad7b0890d22ec2244794a304b70b99561dc28c9f20e2b8958c1056a56224b70b72044c47b30a0b6a089120d1f)
(br 105
(k 9 26 0x9358434a7617c3051314a2269689cb2e41c2048b0c16842045955d23e2d89d95a2ac4b49b04aaba11550c8123a4e58112920e4dc928ab34247c8a91d1840f63499723e16c5f87d08d0fe1f45f8813162944a8e625a4d8b29d222c55a62b18a32b2114b58b725a3043892f20e33c47c5309f17c2fc60a86112458b19361262ce678ee276a39374ac2f259c949393626445847123e4553b2cac282fc2f88f33663c449d5574189811365345747713b58c998d99891d226ca19373029c91525a256a391d5044b4cd85187f14e0ee4592b13627c4b49316364d6719b0fc9113b28e26c5f907282514aa91d26e30464cc512d4ac3aa4215d15a4d8b50c60c6558ae94e4ec4989ca8605e9589689309b33c9f15f26e15aae97e13e33ca391d2ba1d49cb0215a4ac9ca2a14e2b412c9f0ee4ac55a3e0914e48e95529a58c978cf1560ee548ad13617c1f84d26648496946a488e93926251ccd97b2aa41cb196b1494ac62c8b18b5941fd7704b4dccf94312b11612c2d96b17d53)
(br 93
(k 9 23 0x59c2fd3106b952a485493f29c35d3706917c2ce41ca944c35c4714915441cb38a311e1462624995244c9b0932526743e8914ac25e8396e29a9283b87b13e0d70fc4189b24c5b82d1492424ac8e92526e56c5699e122558a4a2a748838afa920c22047716e44c890a90a920c5b5070912344d8a2abe3883d80c6879ae26c3a8b713f44c1d54911649a8611e29432487a862ac5685391a2dc5b07b0d26283b8bf20e1261a88d2e61523183155d43c8993f25617e28cab13e0d25b81a4c516c11a44898abe3a428ca90932442f82d8bf27d4316f1291215150f17e1dc59c9123a18a9f8a19920d215c838c511e2aca92be3085489616e3a49b84495223ccf4ec2044484d88912a5b8a509b24454cb504d922538749ae1cc930f65045284d0e2274a684bc731145b8ab09b2d42f8a692211e1dc6917706544d530a712c12c479ae54829c8995220c9f92f2560c44799d09622c5f9920e657c0e67496b25649445b2a08aa68a6a264a424cdb86920e3153b0a914a35c34875112268499552564e4a388f11627c5b936a1a5a1432da07e5b8931d2052534a913a1ae1cc3889167450cb5504af8ad03d8932a46292b25e6744acb74c41d436e5343a92f192ae819926a0894a62474504830c91525b95f1842fc1ec3f0ee63c4ecb188316eaf81f883066524328be286cf8af8e21268983d9ae4bc29c5489d0e6294510b71d4810a90f6314408960a91cc448149221462f8b50651f41951327d1f)
(k 9 26 0x93063034a7626461ccf136499570fe5485b23e136484958912bc33d5b13127c13a26c931320ec2d91a152a985791616a26c9d97e19e628ad09b11f50449835c3aa829586b8c609abd84fa5e1294ad3111314119226495042294b08511022742a8110c69d83d92b0ea274579221364ad150a60c51cc5f8992be1d45782d8c614a18a5791509a2b4548f615290847ca91dc18c57936ad8989160a08f65f85b25e1e44a8e909a29c40864abe1263149115b276b08c095a13a95857a421262b4628aa1323b8294138834ecab84b09a1ae4992f0be548c20ad26c26caf126679460be26c24c11d0f11e126ce9632ae2943989f2a622c5191f44c28c3f17b146578628b61ec3f96e15213e1dc1943b8f62bc24c5b2e60bf24d2b28c1dc7116a29c3f825249a261dc9b0af23e2a44f85b13b5cc24d0727e2d4570a30469365784ed1324c2585189b5ec5150713b20c3f8c610620e26c958af2a68987f2dcc1057922254ae86b8488ea4d8e9075124388610b624c8f830849224648be8838ea5148e8593049681dd5d495315756b0c21c44a98515a51c529811923a4b083192214ea989ba7e11a6b89320eaf8468af9132448b1492629d84190725e57c5289b1ae276be8cf13e256578e90520c427e3b92b0fc1dc8913f08f92a3b9262562bd5312b5b4a9041a76234648609369082a4468951a413ac48fa4bc528af0533044ac8904552b0fe4191d5ec3a49b13157ca396e0ea1b54acb188994112a3e81507d5ecaf8495742649f05247444d470730fc0eaa09ae139504a5029292154e913b23e548525414b464d330751d298854a421332a4af314ab))))
(br 144
(br 84
(k 9 37 0xd75345581714e13a13a6b8b713628c5c8cf13b17633c698a31dc18ca760c3281265788d0ee5d88f0d71944f87b15f29c518239a61132bccf156176274c914d12c5b97963415ec68ab1fc176578cf1ae094648b91463082ec524af0d24e93136a695a11672aa29c6b9430b0a26c083d25694857d816f457c6d0772d42bc45a8651cb192727e64cbe9410ca26c6b88f09624c5192f16a614948a49d225e50cb197b41cbb26e06324c3487731a4dc6b92930a8998b08b5ac2ed5b0d70c25592b0a19132753b5cc2aa5b9611164ac4d89d8af38cbc8a319e1955705c8c226cbc92b276ba80ee838a726e2622592b1565d83b94627694813a839764c49b92b2526b83993e276649570a738c5285cc538ab276c196e1162ac7f0499764d89593b2ae6785d9790da23494972ae808e5797643c3f9570f633c9d8b713b34c6352b1568e827c9989a524c502918a33c54c2acc51720f2678d3102328204cf28c072328531dc2e4a709508b102329297442544c4475791943d88e98a5546117908133c690652d42acc913a0e32bc2ed311d233c698719564bc4b0931564acb70ad03496e8782f94e4cca093b2920612ec474952525782b51314e9f857936176978bc96a15e2582b45927c0e69795b16a74894972276628a491d2ac29ca30b709b262498b918a67b060bb33cc58b916a4a44e8c52b64ac648ab35d2d)
(k 9 26 0x2fc6134c949411ae20c718ab1552bc4689b25647430e38caa87f15635c9315e398a0ade514102498a71a64ecbb0932d42bc9b9551ae4c527028c93204718bb19e2d457a9209a4a43a8811b416e204d30c635c4187908128c1d4af16a1dd2d03bb425449d9790d71469488112d1544ec5d96a0fe498d0aae0f49f08d0611a62ed413144ac34c9d8c51060ee538258f65d847ae62d418c9b0a71a43f84993126e0feaf90f23a2c24ac7718a5f89daae22614e9d907256314b704993656c959ae23a4ac4694d05d97e4e8b916a43ce309d8c507738c732f61f43489b07b2aeaf8b55bc2ec628951ae26d2713b2ac02529a4a9764ac2589b0ee28c9387b1562d4af13b286949820a32de4e80d2254732742547d093234bb0bb544254c509d1dc5682349f2941025197217657ca895711e14c5b8771464586288f0b70c25d95620e3f83e8b717e2b44789d0bb2343f8a32bc17e4594d18f28657d3b49c09f2dc2587f12d2ec3b8ab0733149d2a213a458ad24e2e4e307d0b71cc4f84d11a2bc3b87f24e4a4559821564dc9591324e6b9920d31342e4bc85f93a35c8eb021a61ec4689d2563b89b15617e4f811c9d63434ca509d2546dc4a87f13c5355118a306b78b506906124c568b50fa2943d88f15626c419412562ac4784ea2619e458b52f29696e12a126458e229abe84b4be8ab29a4ea921ae29c4d09b1264f81249d1dc5e51d0b0af2634d311313a9d8a6aa22aa6297619e0c29d8ad2be534899410b796e2d44187729235c4d8cf09b12c5f93a0b7274ab1723125ccd295515aa8855aae1a66287f5141371dc6787f11a5d4538bf1723154913b4745b91349ce9))
(br 149
(br 84
(k 8 17 0x389311a650d0f23e4b433d571020a09262dc98a52518698259c624c4a8838af2dc19e519769d8538d319e4c84fc4f89b0ee2dc6d0a716e9d92f0b943c5798224a2dcc593b18a3a49691f262558504772c66c49491f15a24c454811554c4b5033d3b2ae2556723e19e264af19238c559225242d4136488ee28c978a70ab1765789d19227e4bcc11311463049c8c919e878498b9182324a18a335c35c4d8b903f2bc5aa521725b85593f102324348910989264b43b8988e24dccf25e43c170e30af3247486926463)
(br 79
(k 9 27 0x252274608e21c628c8d1313144a48997e22c7d82bd291162d41cd492ec1dc5785d8af11655d2916c4d92d0ab17644c2f8bf14a2b45a9a620423e5d85688313a388e90ab1452ecc51022642745c9ae1321ae4688b106204a30994b4254458a515a55c558c526c254629a629634cb50771ae1a65192925a50c4589b2fd9511f0a5674b70b90ea1c6648890ee4b4409491342ba6082c2608bb5748a94523a3885904487d14a26ca199116a949652c2cc83e8a528a4747486316a26c5c9655041e4448ca4b4408912922549307d0539492ed9d10750c5689d674608571d21d49c94919f24444931314674b70a32d42982ed9d17c2ec8b0772bc3045b90616a274579c61c61cc558af12c2924a49899137622c9c96115e188b70af16a7197217e1dc990c512a624b795d15616c3b85bb3a898538bf04516c369570c528c50c5f0a620c4591315e18a7183896a3285a8731222ac609f60a6286538bf0ab13c5683b9762d45b88a94669a761f61f6388d717e12c568c526251412c9d2ae176314a30af2d44b45289134ccf)
(k 8 28 0x5f0ee38c9d0a533c4ecb91512ec3244c8b924a8785295b0ea29c4d0930c4518b50930931c451aae1511dc5b8a226c5443ba921a70fcca8518c95741c5ad2929684e8a31922e45d8a716a6844c9511451f62ec518cf24c8104093a1941889b0e22ec4c94916a3489d89915633c2dca890f324518bb2bc3ec5154313a504ab99d03eaba649670c955424c4d0ab224574694a45143a49d1462d44d8e30a333c698af4c45297643cb287d082144418c50bb2ac188399460f41cca18c50e234cc48ad116248749512923c8528a33244d8184691924e85f89695717e9d92f0be26d310491893a44e8c92042fc65061064a76a894e09c9465f93211f2ac18c4d881262519ae0a30c4328699324fc4e8ea1465792a14329c5f85f8cf1462ac16d3f2a22925785592a458d723e0cf34c7712f19e4d85798a17e2ac3a8d717233c22cd318a13c6d22a488538d309d926518d71362bcc1)))
(k 9 28 0x1561cc26e2d94502a98a4792f14950cbb0a1a5a47c2d8ad18a07a6489a17655cc596726e6785f8e320c2a2648b524c25e55ccf1fc2d44bc478812ec62897a8e0b65592218a3ec9c84f24e16cd711509525e514949762b440957272264419360932ec3a4bf19e4dc3f8ab22c09147cbb15616c448531f64cc4c8b506329c3f87d93620c29ca59ae55cc10609262ec5c9271365b8558ab89296a3245d97b1d2b08a70d75541c44893e50c33c3ecd724c2682688914e24c8e92960444c5da824dc12a5da3e0e65b84d85589f25e29cfb1fc24c898bb1566089b92d16e99826455aae1572ac7f0b74cc488bb0ab2d4e308b0c10d21dc8f8b5a765d9290fe264258e311352c67a1e1760f62caa08812ec911dc0f65d8d21c6b08890ee23c519761144a82d24c4c88f8772ac2be2acbb4542823b873146254348b923e1b12d5311126984f8b916a0f43489a0a7112584b98e300d910d314d2d4d091f2b428cc5045167172314d31b424c5589b0c638c5c9821722d434b022eeab89d0d31264bc418fb27e2ac398698d2998c18ab13e3f85d81f8fe6042e5332ae634af89d1561766291d1321ecaf0bb1261fc4f84887f13e2d45c92d26e274fb13224a5591f15e1566294b35c1372ec7729a1f62ac8396a4c43c84d08b1fc2d46913a1b41b4af08f314ab87db021564953312d28ccf524a9)))))))
(br 142
(br 129
(br 103
(k 8 19 0x2e441c891612b424c7109315abd8cb06714a2c22652f34c2b4388a527eaf8998fe0a95045295f15714a7d94928abe84b98a3229385052b1490fc838fb2e66245eaa2266514388af34256ca592729a604a8a4a0912a45a87124e1f4628a894a0e2c0896b120e45d020d71125164a521a2892b3146b8550da13b25e699f6134448af95209a38854a822569f8a094a20ec08b19070a335c4595b1fc4fcc08b225693a8e1325789713e5445d9222fc5e8b504ca0e3e848af2434435410c52825445e9f61f6126b39150a33145043891607e9290d12e0713149f2a44345e4a917ac484892f24e434548244a5302629a6ac82a50d2b2584b38790a95e4629511411d521)
(br 85
(k 8 28 0x27e1c6b590d17a2a40fc278af2ec3f8909123f9323149098915222d6b2a64ec4f8e307e0e35ac9fa8e23e568af12f23e5c84f98208e25e8f8af1465f41f4c51525d8719061c64d8960d318a2587713663828e5d86313e259f61f631c0a56b0e62d65789b2b2164544c52425f426c7d9821523144510d22c3047d1151525a8ba2d63142288b1722f44a88f95a2641f97e28224e244bb04a8e2435510772d4504c70911fc32c9b0bb10e1f44d89934c2a44a98a0ee5f8449271a6264c898512a2a4154c50696244d87d0b251c511512e44ec95a425288f8c51512ec585850bb2a447d810a548447c591a11213150d12131c6099207747c719472664fc9d87189e2a60fc5192f18e5787193f26c1fcbf12f3ec93)
(k 9 36 0x15e34c2a41f4698979525d8644bb26c2c8a88a935c6383ed2f1fc2be5452f28c57caf09da9e7190e1528f83b85484849734c639670fc2ecaf0529f66bc3393b1121f4869672be1dc63a8e2765448311612f3ec7f15521a4cc95829152224388c10aa2ec4093638c47ca30bb1462a2959572be4e47d91f35c2ec8f8e30d75453f0c10752d45288915e18e4d8699c614cab89e4984d9211463ec1f4d332c5445a9211462f4d5a9e1ec8734664cbf99b2f65dc4bd632d6494322978cb2d625d5f2664fc4587f2b620e9d92b057a7671953316434b391f1ae9386092b05e1f6bf8bf97a324256a383f25e24cc712712751c7b0fb6141dcb915f26658c9f9492aa56c63b2e55c51d6b05d8a69d8ad0938a655c9f895a5e2b4545470e622c5485d8969274bcfb0fe52d070a90ee2b45c88b1640fa638ad1721dc8310754c31c57c7715a51854c555472f6999390c617a3d89307b5ac2d48b13962ca294932e484969570c152c20d071071369f8439951369592535c12eaf8c715f15ac28d31521a6cb92b47c12e8f8ad12d41c9293b25631caf0839765fccf91f2664fc5189b38c9f09f0aa93ea89a13165e449d3f1ae59cab94f26647c9296d13b2243f89b2fc04b2f4a493309a1643297908a22c1483136a604a88564912be554418d70b2a393b12a5c4176a38a2096388448ba0fa248288fb08a6842c87f10622c6b8af30264806c9111652860a42192684608bd2e431c6989b17a35c9095228e47c9592d27e4c93e5ccc5)))
(br 125
(br 134
(k 8 25 0x5650f12a5c4a095124c5a84981784f2821fc4189514f26cb70931dc2254d0a92644bcd70a20a21349f0d316e2ec752046385499e09e43cac95529a2ec309a525249c1a53907133c4d87f62462497aea2761b49995618121e1e848a4e624b6892aa221eea883b4a1263f8b0aaa12f0fec6a9213e4bca303d33c2e46d081294a68a89270bd2dc6089b2d42f4b08c112232d750cf16e26c628cb24e28c979564b941544af95712a1a4629390932a45292713658c3b94907128212925d5133c488a793924e58c5289118e1dcbb0c728c16a5e9ae0fe2f4a48348498bb584cf1465586790f16e9789d9c606097a4d93b0932a6488999ae276718a527d47093122126244a50c755c49cc909b13424d9106d50412234822926608678bb18a2d84890f2525e82245aa764dd810ab12656549071a762dc678c71760f25e9513024f818c771262dc948c91fc2444ed0f32c55)
(k 9 35 0x2445243920e5e89b1062e45693e0bb2f4812ae1fc2f4d706d5f42e8a4915136554948750fe4982e5491229d834c5da9243c4587f13e538314871ae308948d70c23d89393b11f2a64cc8797a1fd6709d9526582ecbd196176a395638c0c6548b09471841383293e292a087f09126c2e99e0890a32a474a8215240b020932ce489412c64ec87b220ad21c8f89f1762d44b96734a5b82dc2dcd313629cbd0a935cab9970fe5547198228e17a4990f0ba1fc7184face1825b9552f24a8a519215a26e4f8a98b61dc659571250b71522ed530b7276cfa3e0aa2b44893733cc486b89baa6a384f8b0aa623eaf98929e1066785547b1dc585471810b733c4f95a18a2ed070a331231ace17a524a38a326c0c559c54cb747c659471fc1522dc2ed6118a514948c1272a998928e32d0f31c524928c51362e6939a10c25049495b16e564b390f26647d510e206997a1c44d8ab96e176278ab9529795528215113ca28ab97a58c8a92718e2953b13b4b4152698b884aa8a1a65ed41296192a89330a954cb70bb1dc24c4f1711826385b9c68f89d8a88bb4bc5186997a1dc6b8c91c6318a98339a61a6978d70c74ccd58584d325ece86b8e228c2ed631922a67182e4bd2dc2dc698730ea252b18bb14638c4c88724e8f8a992d0bb51cab0c52de51c2dd4523e524a885baa62c683840a4a1a6978ab4ec9f0930c20a52445a85d9723a4639a60f26284986112216c558a518a18a3b88b16a4b8499571c42245b8c712612f244872922d43c8712ae5485b8ab14a20c6385e9a64b53333d2b))
(br 113
(k 9 27 0x23e484a89532aab583f1364f89316e5d493843a9e0c94848b196205712dd6b18218c2c8609a611cc582ac9f09f1c47d1755fc4ed2d09f31418a2789f5844ed4709112a0da5c8590c218c2dcc12bc3148b0b72764548f94b32c5049699d13b2545695512932465a420c9254a392d2a663c2dc8716347c51d7f1025649094f27e93a5618a28e5ac56863156958812f259c498a58b247d490b193b28e304458cb29e52493a7ea693909f14b276a88a71125b44887f1960fe579491363042dcd315349d070912565443185b0d21846592710221c4d8c116e13b314af49454451c9116e156528529923144d86095e1472ac990cb1563f8489470b724c5589915e4f84d8578e219c1c86317629c26c4f17e1fc4f8d30932045b96a1271766087314a1e43184496e23e488c918a18a458648b50e64f8559962a862a1e8688f8bd84ba66314928630ee49c47d9109ca1ac399f08115447d072de29d3b15a51c505491160febe83f10e13347c5695b28e0c41f8c927c87860a6e4b47b)
(br 105
(k 9 32 0x25a2f25d8a95843a8c53424a4b8927282564aa8cf12e305210fe1524f83da3e2dc8388f93b20c0fa4854f24c2e44bc47ca918e4b49caf21d41d4c119626e484a295b1965ac978a73142764096b0fe56d152a2a48628c588f855a6e0e4a895b2763b84995aa99af10f6744dc5316e32cbd16b0c14849495116e554bf13607d5245eca2a0e2dc525511515c4318a525255474a96242998b98e91222f23144f8912a42e24a4a09492c25ad3b17e22c9089f09d8ba9b865a5e1fc97175014956b9a9619ead89b05b8bf25c6389f10626d3314b0a92424b89b56422ca50a91225a89981ed0f2b617e8fa76524838299074bc254511361723a8a8a4e2f29b85489309a1cc6092f1364f9020b513627c5388318e2fc609220eada9790e26043c8bc94a1221224f98a136268cf16e31a749291550d09111f26e53cc78b94ec388c113236a9799f10e33c32ca2ab220e5b8c73120fc569474941d2978a084d47c47c6109b0ee2dcbd03b97a264390b0a1a9d8a2897ac2948a78a9a52aa89782dd0d47d5113b25a5cc5ea8e13b1825b8e92fc25e8f8c72528a80c234a5e47caa8bf31421a4dca487d0b6178811165043b84a92662c24d5525a17e74ad618a14c6ac4c8fa1341f4932ee2b454c732522a64185f891106968a9a3e17e5283e95610624cb713b29c51c5e93614e47d2f27c314ac89089a1f486886aa2176a085c8e918c31ca51150c29692933d2b)
(br 101
(k 9 27 0x9315747d3f22a308c50bb5445e925704a793717e2bd3b0ab6ac4fd7f10d49c5452110d23e5184849324e6ac2ad7f06a152258a598a25e0c655946a486294b2424381468f94f15e549272beb385490d11249c4fcc72425b8b992713b4348788693b29231c64a5e544c78810812f42ad212f622cb387b56c2a44bd492a229228cbd2421d2458132869214ecb696743c4853733c15f1dc63a0e1568f9ab06a12cbf8a32da33c6289daa221c9089b092a7e3a4a887f21a5fcaf96e41826c3888113b184b71225b44344d93b09e3829296117e53c579562e2978a785b8f64357b1610fe2fcc7a4e18e1453710d10d2dccf1410cf4dc748b0a9a554a79514841226788928c584908a8a761468f8c72da5545f84b9122b44d94f24d330282b1aee64cb70ee152634a792922a5253b14112158cb098a09e418beada2c6b580bcc528c2ac518b713b20caf0b725e58d1f0ab49c16eb58832da998749272fc38247caba761565f8a30872bca592f5441c45b90d0a928c908b98ee21ca885b9161166288333c28c398a912226428c8112f2d6498830731322053326d2b)
(k 9 28 0xc514a32417e2a94651c12eb595929e294ab89118e25a5f4734cc5445448b24c3145f8a8ae69d8a7063a6621c2fc7326c31c3890607d31c4dac60d74cc4eca491f28d270d725e21c2a89f2fe53c2394925a2a28f98b1d212e51c4f88b15e6293b14e6b4418a554c116498e922a4ec638498d72a45185298a12e9992725a1524b4978c60c6a499e0b92bc8f89315331c418a316a136608ac9291725480fc931361ccbd0b529c3049397e5b82a4530770b727e27eaf8a68384a98e0a6938bf2423469b8b1ace31447c49cbf28c08728c5b89ba0ed192525e2940594e25e34633d3754c534538c3853a72484968ad28c38829d2718c2a47305194ec484fb2e33c4849f87311633cbf11f5445450756c4341dc931220771c55125e51464d7b2be28a6292714614ea983999e29a9b853ace15ea482a5374841c4bf5cc29c5bc51d3f14e5485baa227eaf8af87e18e29cc515e12228c62a9214ea984599e21a5f92120c4fcb084353b544ac96d18a26c24d4919330e5e8af22a4dc1521aeb6b261d25b95523e3152d0a8ad65ec7498718ed985aca8ada2dc5393b1d24dd5306527c8f8ee19cb39772f65bc9f8cf3866cca799d16e26c538bf31241d27127494a286289b14697817e938b617e0976742a88127c770d24fc6796d05b1565b8931521524182d50747c47d4f1361365ad4958c0fc0f4af0af1ae3127495229c2a51f0771542a44b8b90f2224528690ea2f4bd9471226289b024c61252544448a931a1cd9d0622d44d96e17b2a42d89b18a2d46524e0eea98978b724e51849cab2ee15cb89290c62044d97e1262f45486128a54c5188333d734acbb))))))
(br 151
(br 105
(br 129
(k 8 29 0x5db064d85f27654c2589909b3043ecb50e65ac5293e5cca790702f0be29474838a4a1843eca912a24a488184e948427cc121c25c24c9b1324ec5e8630b22443a93921a25a7d9721361524b8950ce2383b09f16a4ecba87d8ae2f4368990e622a4d85d89b16c3364997213e3183b14a25c8f0b513e0be95a3e11e5448f8c109251c36921256264b598a29e4dc238532be50c27d7b2a60ec9d8632d647c8398e17a27c5d8c70965685c92511e0ec8f8ad1253ec628632425ac7f1250aa1cc3f9150ea4e43689718e2645e89390226ccb04d8570e632c910bd1222e44c8fe11e4e46309b21ca48528874ac2425298e0ad5ac3189622a1d547047a8e1829091f2562449286324e8384d90724c26c9f03b29e5d93b2ac3ec4ec2445d1f61c4b68932924789f27227286947102292a0853c8f48417683a4e4accf)
(br 134
(k 8 21 0xc711218e5588d18a196258670399525388102593924ca496b11a23c1a50f3043a8499721261cc5292b0c65d8388acaf25344a85b0a94e423ca50ea12655823c732ec134499465b82b85f1764d87f09518e14a98922276182959730f22565184094a1fc4d891196314a48bb2722a83ec9593b2a44ac9b18e1764799e12a28c5c87313624452c8a8fe2722a4c72f4244318cb0be2ec2785d8a918a2543182f11e26d210920b9484b72661fc6792e2765943eca516a1fc24c5291e1f4a4823c5b2564084992b2fa4d890afe25a9b8c509b2f41f49709147c9f)
(k 9 27 0x29d3908f2b4c7336204575252963ec47d8d11f16ebf8a4a8e1729382dd390398875849f0730c25697a14e2e6638961472f4929490812b42584fa4e18e8f8ab14c11e4f91f1564e42acc715a3a8568be15a838348495471f65e84d2622ba498a495a4e49b0bd1024e4cb0b728e53c6591f0c70c747cad2726340ed5320e49d630b50815249d82d05b094515410e2184989760ab31c3c86396e51c968bb0be5ac4386325447c5d9270f227c2d84096327221cb88a8a8e5e85d12629491139023d3731c4c4a70be544cb907574574fb24a2ed0f0538870b723c4f9761765e85da8e1762985e89326c1764998211eb58304bb1d411e26cba9a32d631d432b6838b1847ae61cc27d5f24e55841cbb43c29c5e414e549765449489e56c6282dcad0ec2ec5b8c621e5e8c70a927c43c750bb14e11e4f9829d8988a321e1d22b5431272dccb12d2ea5f49289f4cd2111f14523e0e2948ad1722d46d0fb15c6dc8797a14614c528b926429ca398a1522525b89541c2f41f65ea8abe883853a526385e936093252ae97f05747ccb1450ce31c5cca713e5f49b8871365582da9229e17a3141a5a12e20c221c4f89b2a4314c119556494aba2babea420a72949094b26e584a48bd20e21c5756b15d26c4e5c31316b44c4631f65b5750c705d16e27cbd16132c27ce917b1d25587110f1f6a8a4a08732c5687d10228c6089b0a929c544930be4c45f49f1712a28fa2a17321e7d85e9522c64d8c7292204749211494c426d1533d2b)))
(br 101
(br 103
(k 7 24 0xa94ac869070562ec52c9b0fe14b2a49d883aa2296afac64dc9295b18a5242a49885eaba52458d0d2da544730869250a943d7315a2dc6895117a7d81269dac66aca4a420a94ac908d11022f44787f28c434074d70ac9412769f94d2a4204510d1524a79070d7484a59394cc15a99a4e629272b24cccd97b2a252c41d492ea574a696d28a24a8a9412fe4e42950d0974ac156b19711465fc868fe152908ad1513ed03)
(br 91
(k 7 28 0x28668843d2b10e67c528ab11e11e9f8398bb11e25d2112a0a66885485616c4fc432ae0e63f855af615223c3f87518c50c9d2960c65781a292a7e998c20b54fd0d09311e2ac2acc52664e453d5f0fe26c5698e4ad2112e204bc84b0ea2b4b28909524a44ad310a93242bcd112110c2245310f58443d3912b5d4484948e953411e39a1a21a9989494f4b44341cd2b41c4ac96a2a1434ad1f5fc31e25cbb266938344869264ccfb)
(k 9 33 0x878a190f5bc5694f20e31c2b52110e4990306349c1844915e10d3ed7d06316c14f5c4632c24846394b15a1d46ba4a0fb24c530ad1523ec2b52715e3f82f8af2064858d2e25e4868d731660cb194b0e24dc9889757c3a96d15943c3f96b1dc50c7dab602b98e41d0f29e40c69c770ea2bc92a56286bf8c181985389317143d432963081dc931fcad8346499454fcc795b3ec818af2fe398549212fa41d330ad1ae3240c6439762e6be823a0e1432b46d1272bc10e5d8990fe274578e22e63b8a90a943c3ed0d1434cc958c712c14ee086385e47717b454a78bca0e2828f8aba5229eb295222a4e88396a52c50cfb061154930fb4cc58d2715e9d8308fb2560c65ac47ca50d12d414cc911e16a4990e1432d4570950ee57933544125286439d21d49b95b15a41c869311224e425c5ea563aea589907731c079544632962b43a8335fc17ca91511cc5793326c18e528bd3140894ac568750aa499270870fe4dd7b1a263cb695103a24e47d0312b2be6ccc19252064dc0e8ee13b2f6549032562bc572b603a4ecfb07f14410e4849590f1025d8bd0ae1dc9c93712a4342d4a90ea17a4783f0fe1266b84998e4c4578c614e0fa688bd15a1fc3a93612224a529272a211c7d897192484c503b4cca313b24a2d44b88f25209914a6287d16a4c50d0954842a8ad17a3a43185e9222fa25611e9da8212a57c910690fecf92106d4c41dc51895324a908f0734ec448910c64845685524c266628630b62d43ec9128a534949212da1fc248d715a3889091524a126d59362764cc4344894652490a4e2fe3ec93851262574258af14a26464871242a886289ca4e534a29792923a4c8886ae210e1fc911121c45f4491275449683f95147c1743144b23c2a49394a0c51843f9272ba92854a420fe3ecad40cab)))
(br 125
(k 9 27 0xa91a21f4bd89b2ae1264ac408a92d43f82b0b612643c5490d2e49292b24c9d8b529a5143f88f06889b0fe49a5255c8f89524a49c549821522e52d14a13b4aca0895a722769294d1364b493895a8e324a31451364e85a8670b525c9291f0562ba4e4a30b54b43f89d0712a428d2727c29a254931922748f8bd0fe0c6548d20ea09e959391922b43f8950c649cab0a297a14606321cbd174218aca5a33a138ac8e610e18c959730e62b849c6308750ca98a1a1a40827ca3a5a54c3312518a528c90a192b0b623c1990d21e504bd0330c6518a52dc53c9692712d5749c93f262524690b710e43c6282dd2d1443a887a9a5445252705b4a44b09f0e621c51a3e0b53445ccbe93f30654cafa8a2a48689f94525a4888f8d128c2a4435072a257c958b710e2f50f0a9524930a321a24c8f8bd15312aa28478a30e6489565d843c9c94529641c9d94f14721e9fae64dcad89f09310d5b43887f1224e4a293127654462aa610d1b4ab0b717a1dc3885a95226ca889109d4ec2e4ab3563152b10d55ca485d90f4941262dc3fa1ec199e13615a2043f89b2a42d82f454a5233c558c525c4e8c114b32448812cb743c4eca30a329c53d3909b49c5454923e998868488611825e8a992b50c43471151494628a398f16a0bc4b86317a548a8aae24aa4896886a92544abb4224a4084094110d4b4770af97b49416c9328a5457d027c93434c914d0c91d4950aea562865e8548bb434ab8c918a12651a1e17a4b52735c5584b0b617dbf1561999b28618c5295909229a59460afa28686a4e0ea498b9b2654c53c48a3e16149cac96a1594b53f11f2c262ca9aa229ea286297b1515152b12b33c50c5c55f24e2e2c686797b2865cd7f05dabe558a1a560bb5644d98a1bd2ecad17252cab85d9595446098f4943153b0e61fd03)
(br 165
(k 5 22 0x4952b33c5296b17a4ec478952525590d0a64dcad91f14e2fa6b95f24e43ca1933)
(br 153
(k 4 11 0x24e5492741c5b49b2a25045795f0be50c8f85b)
(br 169
(k 8 24 0xaf91513e59498b4a18cb69b32a24345b94d2f647c9492d05616c87887a6e2a4a70762bca494d25a2f6868958970cc18a3b92b1560ec4684b0b65182e65195f4ed1f31617321d0309721e57c930ab0af8c521a3b82e8e212a548814ec2d8af92640c5308f93b4dc5392b12b1a2a88be0ab10e4c44ed9b5ecad9b31495b4c585b12e43c4f85194e478a786535c2568f96e5d8838fe28a4a4a89492b626e909871035ec35ca31033149689d97b43c5b881abe6782ec8f2769388f8710a5152498c514e2dc2ecc72fe51c8798b1154ac3f82dcbb25631881ad656c2ec9398b0e63a4ad93112e47c5b95f0765ac5792b1a24f8b99ae41d43)
(br 185
(k 9 31 0x17d0fa41c8f8ab0be0cc3a88f91a818d721a5d8675031032ac2f812c81a4aa791531635c9890d2ec9484f23e5485b13726d7b0a929c28c530af28a12c9d8a910e41c1595609e218330a617c6b8912ec5389b3145b90f14529241c93062a763988192921a524ab97b2da29c909311369f8cb88f8e6ad9a30a2ada0a95b4d29632ace893b13b17c2aca30879456748a9251d243883b6652428c5b49321ebd85b83e8c65389906b8e603baba519760e621853ac62641d82b3665ec254873145b443cbd976578cea060fa35c3b95714e2f45785b9562a45b42f0b73145189926c2a4a493b15e1ae4683b1023442f89b14e25a561fc15226d0311e0cc578d720e29c3f8c50e656c1fc4d8b5a3e41c5fd9b1cf2d6958a709b4a4314948a9136bd8d727e02a49956062a565594d3361569b85b14e41c1da762064ec1184ac5d9072fe2544089119235c198931dc733660163f82d8762064843a9252fe53c9b0548934ac530558c5176959460c940d5f15c28cb712b3163150f10f14e35cad85d90e3198e16d05f26c25ca911e49886a0628c41d4f29a4b441d0f0a3314a48cba4a2569b895ab657c3999e04792120e5050314962c53d8f10314c21cc527e29e749764c4538d716e56d27083a0629c5787302e5240461cc5e8d118e5d8a7194198d7126014c972e24993b18a2bc41d0f09352458d2912945421c25c9b49417c6b89b5ac344c5a8a5d8334ac2065d89753c4c9830fe0818b61262790f05e15c0d89729e0ecbb23c10326e4d85321c1883f0da2a4399070fe1a45790d06643c538d727624c4b0b58ca4845e96302e0fc179b32fe32421d9d0a62d66b8ae96e12c3983321e23c4c87f18e29cc194d4fd43)
(br 193
(k 8 28 0x545431a266c9c97124263c6396327e13621d4f32eaf864b164b4cd857c8d2da30454a6e2be2c8cf06630e4dccd8b61472925d98a316b585d93743432e5d99b2765acbf82ec9b8eec593f2ac2b4470ab1ccd183b9070a9504a69452922fa64d2106618a9d98e8183bab62765183254329c56d31053a865b82064b84da6e26ec589d98a4c43990f21a21aa197629253820e909992e25746297612686892aca29c3990f26255d6308199e43c9897f14e27cd115f4fc30e0a53a55f26e34441c7d3165d90d0fe2bc988c508e66c398a7286a78a196e206519a317c8f8d7)
(br 175
(k 7 29 0x126292839b727e584438c72f6a79d24d9a324e6bc6298b05597614c408762fea19391921594dd9b0e60cc4990d0774ec2385da3e08e1dc93ad6818c599e0932862d622aa1827d2109b2d4630e92a42c8c524e10e8f8b5b1681849a8a0cc678cba1e5d8a18561cc4c87f17c5ac9d98b12631cd190d21e0ac9896315651851ab609f50c5194e20627c3b8cf1561fc3187326268c4d90d14631caf14329e5b8d7)
(k 9 32 0x5e35c4995111a27c5794618c5387116e0a89269594926e4fcbd895a0e09d4ec8f8bd31424d8b03153b3422da62d0743c41d4119d2bc25641d4115a2f468a3e2766382e2b5a76a485ea7e53d4306285329a594c58c709635c5a96d0c62b4468ee23c5787116e29c8395649c1929bb365d82bc970b72ac9b0498b2a1a454928c54accf0932a25bcab8c50678c655c8f84918a2dc1e90714e13d7b3360ee9bb462f615103f2ac930ab2a4d58a8a7617a62a5649ccd85e50750c2f49b09355c8f90f58c0712ec2ad6315168c158470ab31c2f8a715126c03f17acb8ee73c1d82b0f247c5394655d9309668c6384d0d214a4d99b31431caf09b2dc40a566cca184ed433164e44ed6f15e4fcc7a1e33c73017a518a90be524bb08e1c44d85d9260a326cb70b755cd9a562bc47895a3e49c5246894f136a189586331e68457a1e16ed185d84ad43504c98a1a1e524d192141c67b0e0bc8dbae24fa8611e63849a4249c9f87715a2e257a5a17626e5595d2e221cab14a1d46889111a28cd988115a1cc29a4a16c239410be0a54ec4945b50c137314b194d0fa1cc9693f20e5584711e8687f1432824ac9b8c51564349b12d09b2acaf0af24a3144a949136a88bd855aa24345794325a1fc398a327226e5fc4b93623c630870bb23c5597d0ee1cc578438c72fe11cab89726c3f85d95232426e5d98a908594632761514ac2864353b17a5349288f41c25cc514362c50d2d0812a42949f88128e2e450c4b1264d97610e17c499390ee578730449764aca30c70cc25608c579765593e0991522245692d2aca48a898a18a9099b0b6a1a4b862a4a2d65199e13662c298c913e66c2f8472fe4b43b93b05f58d2eccb97f09b156968beaa22fa5684741c41caf49c0412346290731624c17d7729e5d8a7a5a11c3f8a947d03))))))))))
(br 91
(br 104
(k 9 25 0x46992af92b21e0fa5e87515a0fa0a65e8c705f28c3884995211a56889a1e5d83e8b61265c84387d2561cca188b2ae27c51906116a583e8c12fc2a444cad4b420e3991e112538368bb3164fc9385b0bd2d44b8a326c2a420c6d0fa26c4b8b916a22a5188f2bc52c4c4ce93664c548a317b4ac9390f4cc0a6458a31fc1fca508f12b26c539270fe1843999d0308fa4b4568872f42d43f88f08f1d49695e17f2d4c714b12e20c9683888922629d0f15a4e45792729425cce9920ba4544993112e1265683d16a549960b51b44f8438b52a42bd2136654c6d33e5fc3d8a714a2344fae209b2bd330af28c52d4503a95e1ecc11760da2bc9706132c25c9991e09b52c27a4e1261d4a28c914e26c5d8a31821c428ca511a2d8db94b2722ec3d92d20e20eb5a3e0b552d3f1273062ec1d4cb0af44c53c9888f20c294a71472d616d3317b55c28acc89710e5c40ed8347d7307314a55432caf0f62d44f8aa90661c518fe718608830892d48f8b08a328624caf92722a17c455394ec6482e4932b459424c4d1d44788f83f9262d49f023c931b4868312662342e9520e20f68f94a10e2b416c830892943da5a1824cc9b0a321e27c25c890b912b224932e2172478af9360c25683d10f13e23c3a9825e8434b392e0fa638a932cfb)
(br 84
(k 9 27 0x12b10eb098143d3b26628c368659571564ac4f8a331c4688906d1550fb0c229c8711e2d5613020892ca4556131c930274cb14e1b45189f106b085d11a2245105aa5631d1f11f0c21126594a28632c20c50ccb0fe18e8f88f90724a9f838aca2aa4b865a6628c6107122c57d1514e39831ccb1c618e83a9a14331c5389fa3e26683a5a13a1125285d0da50c24c8f16a20e38c8709587e4184189a126a3831ca522a22c369f611f5547d92ea088f899a565c84188d0fe1ec8f88b12e2e45d88f1565780fe43c61224398cb15e1a4574ad2ca29c9692511e5e85045794d14c348bd16a0695854714e8685289f0b51a43c8890e6104ae8bd11a2e4538620d20f6298af15647c8a8c70e31fc275570af27c518a091a0ad4fc8f12b27e0d86592b50c2ec658d35341cc1cc8d0ba8689590d3ec1c45689d22c1c4b509da7e25636836a1a17c5a8a329c53c38c959065289586d2e5310478d22241b4870fe2ac288c92f217c1a94712e5345787111a2741b43f84691e2f4538730e227c5189710e2741cc8914c3ec53972174c105ec969410695742792611caca2621c4b820d5d29a5584991f34c47cbd89628c04a4688faba4b42ac568ba1c45049d2ec5282b5610825e89994e2e42bea192d2265745781b14a23c539961132ae2949384b19e29ca7aba50d3b0a728e2bc5d8bd14a25c65a1a071534aa88990e2f49d90d1c65a85688995e0d26995707e5045184797a276658a727e32632c5190d15ea19161964cc9f90f2766548685aca0aaa0fc4ed5d06951d9d18529c678a08837545c8bd4ad21)
(k 9 33 0x3ec6988b0fe44c5397a26c5185902122c3c88f184a586303e8c25788928a17a3683c8622944d8fb12b08997e4845397a224a311325638890a660aa2889f1c625615a484bd13620c4f85e9212aa99895aca2428f8af1c64b9722569f82b4bd2ec24c5e98e14e0a72f48b1a422c0745198e4e85784d113484718a89a64b422c930931fc1e8bb0d25c45e8492c231d0d043d0d1a48f89703a2b42c89317a5a824c558672661849709716c5ac47c7d89b574ab87f27205e4f85b28626644c638d3272a69650890c28a85c89b1d48688f2425e84347d17a0c42489b18e234a30e32265785ea5a12e5a89592121a16c998af13e5285d93aa0824ca691627c5793f4c426c26cc711e43c4b824c7327c44caf0fe18e3a83a96a29c26cfb06710649c5185b09a3ec4b8a70ea6145a8fa28e49c13e44a264cc8688f8fb4ac4aca708943c234a30870e66997a11f25625c3a87d1a62ac44caf234b903f14e2f53f09f0ea13617a3e8af2de9590f48451c9588938c1451f41f48791223cbd15e5d8ae89f274c10458af0da909790e24c49993f0be3ec21e57c399310e2498fb26655c5798e20c22ca30a329c5f84847d9265684e91f10629c4785b2ac274c10a70c41c45d95d14629c9fa5a1463ec5597217228ce308d0932bc2687924e38c3f91f0af2ec2d8fb14e4b455a1a6485e82a259ca692e4546395525a1546995d1412748910617c4aca711e1d46115e0c25284486217a3c81848911e0242c83509649c678af0fa544710fb2d41f521262434cb)))
(br 103
(k 9 24 0x25617213e498ab1729594d2bc2649d15a2d47109f0e45742bc34cb951c5a8a22563482654709924cc705b18e26c7d83c9261a4a505793e9089baae13631c4593b0f211269a5a32c2ec638991962b4458b51460e43f8690f208212c3c9a65e8388ba08b12615a639a62344e85c95e1fc1f6498bb57c3ec6387e15e26834cc71a4435570b94b4938cb24208741c2990d1ae17e898cb1761743e8a32f4610d308f4ed3115d1332824ecc8a4252c1f9792e63ec44c5753b15e12c2e95715a4ccc727e07d94ab09393222bab69410ba0c2c789b4ac32d371614944ec3496525a264369a106215665a1a15a32c4485d266484bf93724a57c479271a626c9712715d44c4ed0f1412ce59415d24d6135d2b0ab52c52d3312b22652c259a61a6bc8b39251745b4939212764cca984d9a64bad60e21ecbf95718e26ca78ad2569888692b12b2ec4594b1a63ec5853b1315ec52c9cae215ea985594d4fc184a697a29a908a6b0217a1c46b921136ae95725aa39520c71c443caf0712fc5189d9761044e95719612610f484ab8a30fe4e4cb16a0fc1a48f0c7224a90214b45eab22ca57c176498449960f61e94b2564c44795251429456aa215a2ec9b0711762a48794b12c2944389f49c116659592a249c468b914a51c4d89f1fc1fc3088b10e25c6589315a2e44d86d2f42e4658bb2a22344d85289b4b424c5b0a9564638bd3ecd1)
(br 85
(k 9 23 0x7f1762bca98991822fc248751a60bf2ec2ec831822641a69da2612457c2da4a6383f95a0ea6b831c8f9522b45396d0fa35c1f4af17e26d2b0af0d2564528751761f45f89b15a71827641aba4b44d9271ae5145687548424e174a917b1b44796d1ae154248bf14e2b43e8750c71fcc90b55441c61cc5f8c71ae1f87d13634c4c82bd3b16c9f13b1262344c86509f1fc3187d2a21d42d8518da494b904f0991925788d16a1763489f0fe2be324bf09934c4fc9d8b61a6639161522c25045497626c23c8f9a632c5f8549ae1129299111654455c548c217e2c86b9722b4bd0579521162349da424cc19c5498e2425f89593e1162d82e4af0ce28c5daa212511e579361fc2eca6a4e1267d8304bb1522a26b85915a2e49385c9462fc3f97a09344c57c5495e5449993b55c53d2d0338d2132578b926e32426c5b08695e28d2b12721c4ac2bd0d2fc2a4498b22564f9c61362269097918e4c4d351c2b422a6385fa5632c7110d49c1fcd308b1525d88691f27c14a389721525e82252b17220e5d8cb0fe1274ec5297e28e27cd30cb17e27ce315e21a16a5488d24e34c9905511231c9392b25ac8a8212608f2a4710fe648638bb1c66249584f9a611a3e9452f2908548bb17226c1d4c717e136af85da4e28e24cd330417a5d88f0fe17a1fca9ae621a718af24e4cca595f19613e698c95456b)
(br 79
(k 9 31 0x6482891217644c69ac217a958650c7264838969a249c3ec698fe0e22ec4389914e2b424cc938c1c696871a8a5c8268998e60e6699820e328c3f84994eab831c68a3e28c8385da6e48447d7b1a618e4187d94e2265f868a4e43444c9b1275ac3ec5f91624e54c5da5a17a9f84d90d52c26c638bf4cc28d5757caa95f14a6049f96110f5442590d16a4c49097654c14ca315214e12c9093131c0ca54ae210f2425ec54953146494989672be2be899372ec568a76dc24c6d0bf20c4c85fa6628624c2651f1432fc5d9c612616c548bd2a27d8af8bf49c10e548bb0832945f85d91207e289a618f2ec7d8d31063249388911321c2e82ed431a62243d8b513249cbf3053b0959872ec999710fe2b41c45d87d07f2e46490754c6088317a31c4aca3136578304fb2ae2d4908bf07f2f42e87b1064b49b927146256b59510b647c4d9ae09b15e25c878fb1525d8908961763d82d8660af2ec8b0bd54c268959460e296857d1327617cc38972963ec31d2d24c0b67d9061f626d330959720b51365792d3442a88911a25a64824976514e314320e0a938ca355c09655c4d92d24c518e32fc2ec7da4e1313ec3c9270f620cab88b14627e38921256544d703ecb924c7f04955d2f4cc8ad093484959531374b47193134d47)
(br 73
(k 9 25 0x21e50c28c5497a52c638bf1c6898d30a314b2f52b27e10d3ec6b87f2d626c908c703317e2d6af8d721e1167185b1f6898a8a965eca193310734c5eca88c71a619c7d8a33262a52b1071ae484b187f26626c9897b18e9fae62963ec99a5a25625611657ca594522a5f84f44c608b53261c65490f14331ca889b2f64fc99aae0bf0ec5c92b0b62b42a4484af21e106638a297a5d851d432ceab8a285ccc497620cc727e65c31d5f41c44c31c8d28c16a548be11e338898af20c2a48f0b541c5e8a311f57cbb0a60ec2d84b21c41c4692e27216a25ca90e252ca293f38c21c44cbf0c72bc50d2b0c728c8b0a198e38c550a3286538368b91162242e4a71322f42a8b554455d3304b46112ee08518991064c5432a22b426451830a1e4cc839510f21a4730a92f45a85510e6585e8d121a16c958871821c464847a8617aa89f610f4ac2d95128a2fc568b523e30457cbd0b53ec50c478bf18e47c868691b45753109ca1a9989991f4846dc99ad625623eae9321f615c4855f22cd34ec25643cbb15e1ec23ea18c731e9d843cbb15eb695704128c3689911f1f635d5f29641c22c8685e8c719f08b50c1993916a5d95221e31c630aa18e18e6b85f23431cd144c1f6a18879524b81c45490f2eca395f29a1f6469571465ad7b0af0af3455111f0af15a5486d11e1541525791a294a88549922d4a293f38c50c7d96f2ae4b48794b10f5ec2a95111a28c8f95f10f35ca716b05a972434a295d27e3248b12e3ec518fe12e998538548b52625ac4698218e4c83f28e1fc2d4a512e28c31c5388f0b652c3a85921c458a392b2e417c5295a1525d88387f0b923cbd34d53)
(k 8 20 0x22643c4b5430c734483869060a8620cbc953484a582d9c6068976718bd1061fca587191e578908c72942f4d70bd4ac15e71aae2566493f08d41c5d1cc57893abe20c5188faa60a654d8f2265d8990a19275ac3199619649d330a917a7d8549c617625c12cad1466985484e4d10d143c9887131c898938ad11a54caf1c621a2a4bb15d484a51210b638ca881d9961969385daa621a7d85d98e6485d84698e2a42b45f8c10a9484d320e152578869c617a68a8e15e29c34c2b4aea4214c518fb07623e574e30bd25c2bc632a434c579162aa47c479961c629c839130bb15e518831162e26588395f51414657a8e196528519f6688a895310657c7da7e09947c6985b17a2bc2b4689962421c4690a3304c721d3b)))))))))
(br 103
(br 142
(br 144
(k 9 27 0x2f44bca296e08a3887310716e28a2063c98e2ac2299315e6049495a49c5142292e1361a4bb04928a3654d0552064f4c905516e6583c88b0e64344f8b317a1b46987f1120e4289413a41767482ccd90d31e4368af176569271946c45685baea584c28c91d25c85e8710c249c459462a44a4958548cb2de1cc8197955c2dd4d1a664493854a1a5e8c72c22bc548b72521471c54114557cac891a9a1b2ab8b0aa6206a78cb21e49d0715912b32c9d865aae9b843496a9a4a44ad512b2d284b4a3a0e0aa868b30b34dca304528a7482bc31cad2564cc9d881aae32c5e8a303d3a4b088a9e818c2dcd3156958930b348c4aca31071843b85b98921e7d85794232c1d25b8a30d632d3b2063248b1030a88c25e44b93b1722f69b8d3192a28b7ab649cd285ca1a0c240c4b8d31461c4869515c4548d2a9a28a749594bca51071521e42a4a50ba0e22dc224a532c4f85f94612e208b30a31966b8388aa1524384498e152174ad15919651c4982b8832dca88890f635ca110718e40c318cb07f4dcaf0b715e28c698bb14a284598a69960d428cd743424e81923256206698b73645c96a1520a941c658490a52246b1612841ad4509f25c1e8748ab2062cc548c214a698b50890a440d230970a5224551232e42e4c90c70a53a41c4a111a0ba5483596a518a492f0e948c9593f51cc5)
(br 80
(br 134
(k 8 20 0xab05d3a434cb70a532c5320e20cad88d1522e46693728e324a787714a9d88902d47d0ee9d8499961a6528af1925644d8b32ec1166598a2da5444a54718155c1dd3f15727e65865a6627e5989d9a624a7485456f1566945da8a24a9ba560210671a44bd59256265070938fa5185d49caa257cc3a8e1b23147b0a332422c548b5145294cb0a52cd030bb0d315226c9324a13634c638a92dc599370bb58c6684195e12541c578b71522e86299213b1ac5b8b50930a4a50cd0d22dcb189b0c5324550b71a64bc97054a760a69993732cfb)
(k 9 28 0x5c89b1663a43b89b1962bcaf9072945d87b1262b45b8b098a1323691505b9723a85690727c64b0a12b2e494a7e172174649871961d551053c35a561324d84389b2ccd32ce4fc41cbb0f61362dccb030aa6498911923a426e54c4c96d4ac9f84da4a59c458e92661dc6b87b1bd32c32cc91264b84aca392d30e24d2928c4ad232f434c7d8358b93024b432c91a6e24c64a564fca905d13f264468d08ce20e244598b517628cac97a1a43d8cb15aa482d49307924a4593f0672ec418970d62cc264c294a81883848c2122c518658c600922c4cb120e9294b310319a9f83349927c2ec691490d322c9306c95e28c4987d122154528311763a4658b3564584d68a31b42cc41d2b4a46142bcc53245b8a98b09220d22287f1924cc3152527e08ac0952292256948cb1032928a8770932ccd29652ea514628bb16e295512ac09b8d92655f25613269b021141a64c9571365e85e8d215a29e69a0e1b4264a7af615a5d56d1072a44f48386b1764ac3150311a5189d8b0a4a43c9693927e302519b1624264a38ad1762944b5894bc4ec518990d94ac930c0a5627ab194f093146b38af0b0b0a4189b27e5b88a8548555844958917a1a4e90d318125e95895a763025d85e89d92b41cfb28a948818839a620e498a312b2dc28d670acb0a418b291a126276958d64fc206455852cc3ed6d09916e628838fb1234ac9b0c515aa48818969a62444995925e3a4b697511a6cb2230a5148a9921464a441ca928a2524d87f10715234854b120d2ab881a4a252468c914a1462b44d8872da5e8b791534a2eccb90f09b41c998d30a94bcb70b7146628568b725e4cc9b95328e28cd2869b129c822ac0a92042229632b61e4998bd0794ace9684c7))
(br 160
(k 9 29 0x10332c5a9590b52dd0d32a5bcba9150fb5144354f0ab2e46c86c90331c9683ed0d4a42cca31760a94ec7d9752c23649fa6e1f669899a960c54e48a97125a654be98529a5ecac8bb27e5d4a589ca325b49baa62ae4dd4709baa693859c6295356c8a8b70a34dc28c551362fc6b88c8d74fc148d948c49c9ba922a632d3d145276434b39332529585d85d47522a51ca8a0632c9b8ab032ca513eb38ab0da264a9a8a34c51407e9594b2ae56c559471891ac8195f29432881a2a4dc5cd532a25b4fb03e9223245508194a2ce658d336457c8c96d2ae5446986d0ea3245ca1a21a10d295031262e42ec910d748c658d91a65a8b68fb246232544a50e60d6cb84c8268a52f4d319662891947525070bb18a0b31a628c9c8bb1445483d0512e42ea548bd0929e8730513145153f2946385e8820c5294498d91722ec5999a28a2dc66863176164499751b23082cc5e829294550da19aa48264a543417aa285519a5d4388b9132ca8528a9234e9)
(br 72
(br 200
(k 8 31 0x18e4ec9f9510ea6aca591513e5948193b0ce39a5e2ec31ca307320ca48a7a4a26c5f892a5609c97a494992762ed450730b23884c8f614f13b4bc9598e8382a63649922a5983596a2bc5d8b895a1ed7d03994a3ece909906b1512cc748fb2945d89f2ac34c6d1030b32ac164a50da22c9d8bd32c5c84f82da061465f89b1763ec2642068c8ce5985e8c721c0b2528e21322d47b0651b42f48c9964984bd4924a0b3264b78698a53a52b059154bc8c5197132b99930792fc20c6c8a318a26c8b0af8ce7d831d672762aca28309f63a44f85c8bd22c3ec7518a155070991f523)
(k 9 30 0x27ea29322ec529592fe1743d9791921c4c486d125292659750ab4e41d54d14614a1161529797d4bcab8a30ea454b293b1cc4acbb54c2b54924a0b34ac73d495144ac670b32921c8398bb11626c5e93b4fc3d8ac92b0732a4cb03a4712949f06d0b21cc4f8bd0928cb2644bcad5241947113919c3d8529462589584c89b8e6548ba0fb256a292625e25e13e195252924ed452da4643d95b25664c57c8c92555c51989272818698b51522fa2b25f51932c4486308b3a42a49b0a52bc2a4bf1033ec32c6d0b527c5247b06328c5d84b4a516a569560aa116358698ee26ca78291b23ec3d8224a523217aa696d2921944c89196a256da8a29b2454ad11924c314cb98526e53c8a89b0aa5e4419391121ad590ad073264e931d7112f24a2f41840e29281cc6b4bc992f22242e84c9361a64fc6252b0c5524e90b527e5f831d251d22fc670c2859a4a18895a9240c368bb5144ac2ac9918e4b45e89b0c62eca49f6b884c8f60e2648ae1325c8568b5316314e08a50c68386293d28e4dc3691512357c8c8132699234e415a96a5e18e518e91261f657854aae1469396507d94a9d863a0e16a2648354c4ed4503b8f620c318bf13628a74a661662ae3ec4d93320e63af60ce5c80c7264a912625c838a8a8a49ca50651b415c938976b45c83ec7118c3a49b0839525d81f8c70e92eca34ac4dc4b99625615e0c6658518cb0e62e44d91524ca90da65cab05698e4bc264570792e4329250c60c62b4d69252a4514bb03598e2cca30bb20e15a7d95615665a0617d59c564b30c728c9b85da56176748699f615a0ba5ab5a12f28c928e9314514cb0b328e1527d865a5a20ea282e9d20ba32c6512e2d46352561))
(br 168
(k 8 24 0xc52249484d84da1a5289304ca1a5a8869964580992945d9561cd03264c08670f62fc9989713634c65a1a18c7706314a4f83ec5d81896a5350d13e6548a94525e2dc7920e869452a65349c92f25232c32cb714627c5784908b2d56508699629a81844a5e4e43c8bb13e9f83344990f0fa308cb28a27c264b5524126389791f616a3c8a319634c818630fa36828a495035c4a495a14521a061494fb09316a6b9321a65f8bb0a532c584b72f40c234c990ee18c4f8b50f20c428e868a248c9f8869291f634c3c86317a36855c9297a434b71760c62ec4d8af17a25d490611f61e41889f176569720ad54c9494529a15a9784ca7e5245584c981176818949461ec4a4cb0b924c8685c8a32dcb307d8b92f446871252514c90b50ab1964bc5986524a1cc948e25148194917110d4ac9190313e4bcb693d147156a4886a0e5d49910d2a65e846972206568c912f15617465979294d9)
(k 9 26 0x2e41fc4a48908931ca487b1963a4bd06917a2284b956112818569660242b46d1460bd1cc818229562e463852a8a302a388aaea2a6948818c73342243ed151b44cc3f90f2324dc5583ca9240c9706d25a0e93228a14a514992ea3342a84b8d21b4c906395614a5d84c95e112518b31965d4368751d234d0d02e4578d31921ccb71965e9490ba1963d90d0c53a42e50311528c7d0c518e15e2f4b71d2206658328a528c5d4c910f4b4295890c90a44b828c818771662252509b264658448ba24c648da0934ac659392a640ca4a2a04394a6394b1962ac228c529a5244ad2925a43c868ce22a1e4c092d1921a4ba88908a568529765485686d12b0bb2ac0844cd2b26424cb321e1322b88187328ca905d0c6cc84c9921325c86683f9532a4a50a9166324628490e61665c96e25e5dc8194527643c248730a922cd699618a2944d82105a074398cd1722b42a94516a0c44c8d708b14489012a4a30a5945b94a1592a46588316e6286d159224a694508a0cb31451c311661b43593214a14a32d651a60d4228c94a4224628aa196314b54342d4614991722b49b8b31d432d332462fc698bb2f654c434b71661968795240c6482d42113e134c5052932668751974541ccad0b62062dc8928a154248d21190fb5348a8ab8fb4e4b331e2dc518bb11924c4dccb1235bc265612ca246a289ba52156928d30ab4ec157564b996515a5598f0a5a526592324a0af05931559252234c78ac8ca34cb6a6e2523ed3b1593641ae558929a616e314b31962ed454ac1165495f17e584a797f15e32c2648927655c315450f20933ed530d71ec54ca3119365030cd112132628d920632c2dc578a52d50d5c471))))))
(br 145
(br 146
(br 94
(k 8 32 0xa88da2ec4c98e5149b8751ae2ec398af0a12e44790723431c3d11211a5484129a2d4544911592de43c6b8650e64a4a28410c724591063922b882bd51584234d1051a8e26c7d8b30524fc689b508f2ec278a3a0e52c81873034cc709635c439192e2368fb1661cc688bb146ae826547172194399524f8548d333e5bc578b50924dcaf95d0ca4a4690d107a11e508bb0d22d4b70a12ca748638688911421f66391a1525c86915151431ce918426c519451d231c309293641121d48d1422943285088a584368d91a22dc348a9232568af85b86a35c478e92a22b44c8b31b22945a875232408292a29364ccab9750fe176b78b514534c584d909b0fecf84398e40c56d630871362be7d8c518eb98478c728c56c7db162ba27e5985d9f6398af0c52326b8a8861c9934cb90ccafa2ae545714dd2f)
(k 9 25 0x13f3122be545031d265c9d85796e34c40c0b3704a12c2ac8c50d9644584628a3a32256c888f1b258ca695d2beb2857d654fc042ae859a2618b594a908a206c7895b2e069565733222bec284893b0d2585671194fc5849f9912720ea5091ec485749f88f18a4f8ab96540ce0aa20a90c52849f3424fc244695f422619a1099718a2fc5789d11eac8911524686b99116340c95a5e2264ec7d8a315b15b4bcb31652bec09512ae4ac44caf19929ab5ae24c959312468bf33613e535030a326c5986888193ea88519074bc13a6391e18b14283a563a440c991312563481a451cb092f4acbcb1255cc295f2dc57cc51850a1574978612c24c4564a934c11ca68bea96344a893708a4bc344c2a8a58498b2e0ee2b24f99b1b28c8ab8aba8e40c87a7e25e1dc4bd2d0d16244b53f18963c27cc4a762e63ecad8c72562fd031d2b8831499099274518b91b216e838a12a21464f93105f9466886891e34c172838ab11e3ecb893117e81855ca10ca27683848a9a4fc578c48ee2b6af90312b312194fb09b4c440cd112b20e2ed1931c2844ad570b9364989d2b294a04fb0a137544c79891022a2a394b284a2a564c45755f055942ab850b325c4234d10fb0d71463ed2b3640c71fc4fa565149897134c2844095f26211e4acd31a29d82624098e20e55caf29a3445b8a52a415e55c5ba5631c479712cc16e334a1166364579571a40a93ec9f18931c6884f9662ec4548f33207359cb74fd290488b8ab215b4bc4f94b34e664469912fa16650ad62d62ccae98a11e309321343188ca7e2ec57d8109b4c441dad2a234549))
(br 138
(k 8 25 0x8c9414dc5e94b2760d32652b28e2c2568ccada9c8819022e6ae8464508b52a2b993b20616695a8a465735849d9513026152b17a644bc96728223d590569925e4a0951624504bf03f17e4bd650bd1452b49b9ae1024dc479792820b95b4a99a926e5e5392344ac569032be594688a9352644bc961176256469f60fb10626c688c4b02544408b092f574c88b391a958bf1854ec2cd412f25b84091928e7486285b9612965145488c9452daa388d167176518244c91421325e8b74ac28c551d228a5687456514668a720e92444aca31a2584bd8b528aa88812ba898ac8aca561894ad611ae3a4c88a98fb2b4bc92f4b456434ca895f24ea998b28a6b43a5651765c4688291ae4649b8752ba2b44acbd52459c2ae4c93b17a2aeb98fb16e624a58c2a8a4dca39532be15634c5d8b31655c47daa226e4785b88f2a21895b4ad4fc58541165345392ba20529)
(br 150
(k 9 22 0x1450ad2263448184f9f6614ad94a2a64c8d70b72f42cd415346252b0a31f6534b98b528e2ae64889aea5e4b5aca19a264c512b12b28c574af8a915d2566298e0a44acb296e5e42da49caf8995ccab8ab92227d6128e19a2a85295a3442945085113e684c494d0ee14a3e86915a1923aa6218a2dcb09a52f256cb685529a4c4569f69c9490450c52c243cac8ad264d687d8a0a262ecaf97a282c083289d244508b0a421022a84cb1249c18a5ea924c4e913927652c648d713e5b42ecb515a515290ad85298a7da5e4ec638b7a8a57c9994b16140c31d4d28e575651614a41a52945eaca5b5811294845946399216117a5b56549c484a90a918a684da9910b5264584bd26655ca38b08c953431d290c54844ad451455b49f0b50b7294549a21454848193928e9785157552455cad92b32e0a518a7d8ad9a65b56f14716d4ac6512b2bab2865d852ca315991474a459c908c52d4314698bb51428d0309131a2d46ca4e25631d4950507)
(br 162
(k 9 29 0xc52522d6699652c240c314fb2be3369b8b0a3252426cd12620d910327c4c5892a65acad94b21e4ec19cd32b46b85693129634459a2622cb2a9a18e1b40c4c5504544564524bd364638a112b50457cc90991a64cc4895f1f623481951294bc869a622c26286991e2a26ba5e15a23ca48978be43c4189b2264ec459192742b4a58d32324a4b508325e4dc4f9591925042b96531e4ec3ed492ec09b62c4d8be5452b10e5ac9f9ab2cc5e9852f22d4629650c727226c534bb13a22c5e9f62562384991e2568c8aba961f626cab0e634c2ec9c9752d652c4e9211664ac878d31b271d130fb30a34c5d8a6a269d89593b2265f96e1b22840765caca1226286c95a2dc3ed73093136db81e95727c3ed3b0c89212c223c5b94d574568b91ae244409561f6485a50959722dc5683113e1a63c8bf0aa314368914e4594b50d323254cbc96d30a534ab93b52c13aa392f1a257ca695912f31c0fcb515b2b4508c540c344408a0a0611a908a527624250976524122b292115a14ac68611021f4595a10aa2c2328b50fb3644854d050a569489c85d96e6889c848976a08508b535c34c23c9b314bd41c2dc1162e4c2ade0b72f4c731266440a562822ed212da0bb115510d90c24844c8b593e8c85d8b71ae17630aa61b43645b93f1cc294910fe2765044ec5d96e2849d0472624bc3699929a4845bd6534c4ec464bd6942ae5994d2262565e93b52c2f45298a17aa48698454e4e9)
(br 166
(k 9 23 0x2f49885c8bd204548a9a2620e23d030e935c9f8d10d90530691845b48d2b44089110726e4652f12f2dc31c8189f2921f5311312922b45999a093484988c9116244a488f13219c6689885ba264bc6998e5c84f89b13a1466c8649a22342dd311563343446c8cd2620fa4884891e818ae9311a25c8898899f618e3e9321729f85e9aeb28ea4a411e5585985050352c9b8c71524c8a307622c41cbb1074846890f10724294855a2610723c298af13262ca59131665e8a09654ec3445787d2f25b81fd293ec20448a625a85eaeaaba624cc949411392f461d2f0992a4458ab9753a4939662ec13213e5696611e518bb1d29b89c88c947364979a615a9d868aca0692b49c86717624c9f89932623cb293b20c262af89f3264a49f9652762f4a08e911e7d8b39192dc1365e8d1276176bc83f9f64fc17a4c91e11e4f856902146548e90af2cc2b44e8b731651c94a428984e8fb2b64bd0334503504ab8932963649d9590d2204a8869ac2127504bd15b4cca389994148446890a5e1a29b8b38b398e2049b92f3162b4bc8cda421926896112151d1913328248468a521b22f4e941ca5)
(k 9 24 0x518c719a9c949322272324639491422825e92f1522fc9909935c624fb0a14c4bc8558a396106952423ca88d3131364ab8a35042a2b5949264684c49592b6524a893119a9c8c59611615045eae210725e28c558c9504ab9313165bcacaca3a847952ba895a5224ec89790c7464818b30c92b428cbf0a320caf8c8a1e634505574e47d9210a32ae989950b9a56132595191312b24e5572be5e47d84e91e5449087db5626281a5e1394ad291ab27265537056d5127e1469390f2765e43b9370d3284c48a0a32232818b2aae9c8fb2be485851390959b251c5598d2ae31c47a82594584adaa254c9786ca962f6545371652c2644a109f2ca3644686930252ca389cb22c58b2af21425449095728e13e505611a223434a522c2272324a595124240d671a24dca998b24e4bcbc868ab28ca0e5280c28c81cca311e5e86396e49d412a240c248712624ec206b09512765f43249da822c255ca897a14a98851cc72a64fc4796f2b255c5f8b31f65b86399a9c8ac898aca55c818ab0d22725b89d1521c4b08fb09d324a10b0975272978a10ea234c895117e3ec98a9216155ca0871484c5))))))
(br 148
(br 146
(k 9 27 0x1364349f8b29565dc9d93113f2b4459570ab28c0e222c8d1964192f13f0b319644cc88b0aca116a585aa8a95834a7261c4acc597918e434a3a1e0bd53cbb063a262ccfb034a2632d7103090d2847b095aba156a58bca7627a7d8639671cc1a45e95d29a2bc65a1a4e45cd710816c458d910734fc4ac5854b2cca9028e54aba6442a89b14a226d094b2f2514a129a132b891a1f652c898c74c58902f46ca5666c9d85e97661ca592f11e17683b1255c5781ed1310628c5987f34a1944e9964dcd126617f0cb59c89a66514559712de31ea78b9a8e1a25d889aba61c11a2664e4ae9932de5646bb1e869f64541b2998cb2ba9b851cfb4fc5c4b9aae1451a551c6695932a69c9991a6b4cd8d9133594dd9910d74dc3654b1333ecab96316609f3ecb18a310e2942dc569661b2458d108d2f58f18f32d2b13729697aa20654fc28a535330bd4fc4cccb3ec838a8a5e53c2f54707da1a1969f94f26e9d865aba1f60f66393f20e4ecb99062664fc5492f3443ec8b08345420cbb1330c713eb189f9762bc6899318c32ca308b55c66d6b18b2d66bcb38af2ae5fca78bf15622c97a962ce4344ed5d2c618c9885aa8a0f6658a3a9a2769e8408d13642bd5114d5941962b4d152c51c535336042d6b38ad53d1357c574a88294a10e2958639561b452d7d14b564284b70bd5841323693e1065685091209597a5089f2664eca795111e5e52f0d9a565984ec6c8cd0ba308a11ec1425e8c725e5945989596e2ac5689594a18e9d8cd050aa25c8cd89a6c45f9912344e45e8670aa5746688d0e22eca107f2b44188916e0c4208bf0c216e584b31b29588f1a40d261c669422569794d156294388b33625489593b1f651c5588f13e564999450bd31d71034ac2106a88a22ba2953105294223487850a664dca89711652f4978509724c4a68d9434d3)
(br 138
(k 9 22 0x9b89c98e32c868bb14613232d3b1062fc6b865ace4fc4bc2a4af35663cc085495a142518b707f0fa15e498d70b72b4ab17e1664182645994253c518519062fcd30a315e14b4e4d32f44bc11ab99262f44c4d33561a6b28172b09512623444b5f4318a31ae51c419362ae2a2b9a7608d1025689c86528cbb02885907a52c5693218c21c570b34dc648af106344cb4ac2ca958264519a6324b68be89f312a38519a22ce658b096e2c2a092d0b39425c4d69611962cc6889d8f64b4958a8a82a7a722d64e54b14f1471eca59412f65449d9534dc4095f44c32c8681da7620ca389f2a634d270bf89d96e136898af95a2763d8a99a2226479510c751c1b54517632d3918552c4ed3f1390b3324a893b4dcbd8b517a204fb189544af9933ecc587b0b72b2a98a795655c3187da6e276bd8a899618e5189b93610251cd313b5ac54d271534bc54d6d1891451375ecbb2d626c518d31962ac6ba261572ca8683497a5ec6385095225e4d89796e152688548e09a2b682a57359c284d71472a62a29d9371367d850a8a0d2585910d31426448d4ad07)
(br 90
(k 9 33 0xa7927276478831424c43d90d54cb8947296176938670d143c9f8a6a66504284d30fb4f405eaa689857a42062b7a9a4493b05723cb716127c28d370fb35c5f8b305d0b7a7ab0a561420d69588b13e4dc6b8b31061a62cc8f36244c578e20b714b34c6390d0fe28c6b89595233493886a6697913264266978549514ac5f895a7652c51d135ac0832dd2b55c35c7d8aba1e09e978ab94d4cc535652961664cca890d4ac26499a7e14b49c5493b1262bc43ca5256228408710d7534418a5a7a256a28a6a622426ca822261f6434898a2a5652c989025944ac8b0bd5b42ecb3049a7e44c435330712645f92b2a46932c27e3485d933262978a6a424acb8869895a962eca6a8a276ab8548afa424c4579961966884cb0a56854c2f4a9a429e9411564bc54d451131454accb1b22bc12b34c2d2fe2bc4acb75cc4f822c5da8aa8854aae1022f53b14d3442ac485131a25047f13d2a63452709f12b2a47d9572a62c2908c2ade1a6a689da4e868b79271522f4689572a25156d14512b2a2279531ae55c4f87f29a49d6516728e434938a2a76968a689910615232d0d16d2b4ab9530d74aca896528a998938d333507)
(br 82
(k 9 31 0x16e09f585132ca28c6488f1260ca6887d9b230a2045b85711628c548312643ed3d04995a388a2a8216e205310af4342ee6984349d98e2a4b896e30a575651a557c93859aa216e9989f0c70c724ccc94616e6884ad3d2bc3454d0b7276478b295131257c9393329a4dce48b315e3354105b98e3444fa8a27618e2a66998129ac28cd15e56816e19ca134c868599762a45788694616e644e4a821121888991e344bd05ba263ecb88c731257c568a992726e4f4d329696a723169e94121a3ec9924e132a5895a624dca894d29e51c2a4bd0b093296895a722a26489f0d328c54cbb0992bc16e7da7619227c8f03656132224c9d93249c989512b416e264a0ae652cd587da7654498a8a1532c2544b897a5e4bf96329e324868ab17618c6389f07d28c6885195eb282f46986326e27cfb57c53ca399528a4e45695113e99a5e2ac2594f2d62f44e96e27cb18cd2ca54c518af21a4e4468931392a4a893318959c5f9372764b44794d2beab82a53f08334490898a6627e86886a264dc43497aa255c4345e931102485411a52964cc52d2f26c0d25092f02b95259841a622b28686caae2bc99897aa2958d28a6a1a44c9b8ad28293886841a564cca095129e4e455d451614b4a68a2a9621a5746897144c2dc688409524bd3d13949c25686956152194fb594cb1871562f4998d328a17a9e86305198e34d670a92e62f5530879a69085653b2a651c5954108b5441156712118e594ab93b1b2274658bb5145ec59454a1a3485950d2341a650a6e2a628a5745756519a2a4d316332c519414f52b0c3850a769e85b850850902c4a8a34aa68aeb0a4b4584c5aca05db0e3244187f59cb0a82545131450a10d2534869872ec3f93e12632c5152b1166885d88b0e61fc6952f15e32c55890abe28ea78caa6e06358c9b0b08ce1c4568cb15e2ad7b0933444ac830a94ec25a698bd08b54cb189d1962bc9d88d2dc185333ed07)
(k 9 28 0x9902f90f2565497132ca888b1b21b22be5d8bf17a0f44186d2044349f14d234668659a22e49883ec9310d544938468b92044ac5d19a21e6985c95617a4f4bb41c2bc5853d172172aeafa1a24e4d589f3ed2f2ba5c4a088b2d659c87850a264b49d87d9a615a9085cd1353413625d5f27622c5d8992722cccb2ae17a32c5f4a10d31964989d09b51c6c865902136468979a23252b0c929a4ecabaa2226172699910c72b44ecab07f27434cbf08b32ca888989b2ec5bc5d9a283834d070b6a42569710bb2ba9785c84695a68868af21a65444eb62256ab834c2b46ba5e959136442b53d1942be9788f15f32c32d13266988b704b913156b98a698e27a9d89d8f60fb4bcd90c49512cd570b322c5348f12b4cc4b4a693b13b4ac4b9212d66982f49da5e29e5696731e4b43d93110617a8997612b2ec9d8b34e434423c4bca10d25e8349163645585b9666582ae63a4234c4f8639122e4c89b10e6204d28bb2822da4854d08154444cd10ad13a2e4712724cd0715545)))))
(br 100
(k 9 33 0x638ab17635c4785685b9762ac4ed213ec1cccb28a4fca68af3165e4b688d0aa7d8ad15d53c688990114b288d2fa43cb751456a562ca9e8d711e41c9310f0c710d4acb693d24c43cb30861cc710d12a6968a28d152c53c4848d40c2ed190931565b45696b19a4f49684ba322445ac95a8a2641088f5d43ec9593b21e24457965232334aeaa20811a2b2a4e242434638d716e2ac5d88f28c5343e9410ce6949f9591f65141668ca5a5e45153d4cc5489881dc839b52b25c45094111a53d3b434908ad2a62a25985f50d4ac344594aea568c895a7a16647843ccb24e484569532e213d4b51920e234819514cc242658bd17241c4652b206ba89ea6e196264569752824ac479f60fe5454529428c3587b0e621c4793d25a49c28d3b1734cc23d1909596648443a1e2064cd4b0cb3ec4f4a992213a2645187b16616647956196a2848499854aba2669e8a30fa5bccb12b4dc32c7b25cc50d117d2ea196ac95d3522ae989451192dc345650af2ec285ab4ac4fd7925a2b23453b12b41c32cbd12b1664c4264a32ba51496a1a1963982e6598ab12221c9b9ab29e0d65193b4aca597925a41c47aa611932d4115926232c32c468ad544a98a79074345454513257c96898a828185593715a4c49d9793321ccc395d25a464af84ed31142b99414f515)
(br 94
(k 9 29 0x41c16a8c8e90e92ec2a87f2c6166468319520ce83811c812a2176329461453a454ca30ec54428d372965cc3457b1ae41ca286710d264b685d15c3a4c50b2a1a2244c87f10e58cb099b296364ab96e958838f609b4acaf87731c2dcb90690ae4787310f1722a65d4d927e3149090d28a2d53303153f16135c8695215287887048a7e508b707b1265a8ad14618c9b852c8f1ae59849563126146ae8a0a7a2e659886a2a2452b0731ae24425ca115a4e459a8a0ee20e959632eccb0b3122284204c88264a516e59a565342325987324e2568aaa62a690853d2d1635cc398814342b653d7d24aa8886a8216122a5097b2a21ec8c92729a5c486873282296a7aca17231c28d0729e1cc4f89b21a23c9084ca921ecc5127063936548a4a725eca5a6609f4dc5d94b3362449c9734ecd32e63a4a898b34a53d2b1195245790f24e4fc5454b282434dd96329a4846c92d26613652cad93d20e18c8693f23c24c7709335c53cd12aea3824a56afa314b29412b24b4166544915c458c598ea1515c5150a34e45792121a2e24e53b12711a21c15cb315e5d89f0548af1965fd7d29e50421d9b29618c9da5615249886a8e14616c9388685b1ac23c2eca11322b49c8910fe24ca09a61a6d189386b62c34d2b05dad6b985198a1265054b08732d0740c2ec28a41cd30d949457a4212134d2d27a103564910d32425296515d0d34952b17d5b4484b50c6a4224a9b952145244699410f22e4c512512520423cbb27a2645996e20e29e9084d96e3149d84ba561524c87b196868909252566b8868959362a46993710ea38699250e91965d8972da4f4292a28792aea885295e1325a84493d2a42e43990d31426ca2aca165204869212842ccd143cfb)
(br 82
(k 9 31 0x2b634d211525cc32c4d92126253d0d1225441d53f1312ccba8d129649c4c50315b55c3eca2a5a27ebc887a7a25a54468a6e0a948441d3b24e52c4c5030b1a066883ed3f26434d972e2206a8a4a2ea57cc59c71361dc4f93f21a2bcab8a58b36fd194eca34ac585332be53cb893720e5748194d11e20690890af225606868a725446999110d2069384ad3d3a434434c68a1aa28358a313d32c4cc8f2a249cb50cb16a2dc4f47d94526e434998d32cc939512064c8968205611a24cc81a8a1d46c97929e49ca88fa0a1434399331463a4269512421f4c5107256ba82ad0316627c748a114723c4acb712d28c2dd3b0991f63984352b1f66ac5497124211e41d03276364d30af1033448d1a10a90a92056107a164ae8fa0b31a69593621e99840cbb49c2444ac991426285592b545250a3a665fcba9512fa4f4a695d24225a1a6a9a1e4342cc86a561a64f8959768cab208c9264ec698cb2065452b2ae3649088caea232a689124e276968ae94d24274895a962e64ccab8d91224e4a697525a7d84ec81a5655caf92d2662449895151449ccaa7aa08142638a897140c34c8f2b64c4b089b098952658d14944ad7b126256a9881a6629e0b1996819222ec8389f2c2464ada4e3eca289d88194b1365fc7d8d132c959531269f85d8c52324ac698a314527c8386988398a63824ca918e2dc8c8d320e62ca88e6878498cb12b26c2ed450af18c1fc4310f58c2d82ec73204248839a60994acc710f08132d331a220e818748699764f832c5795713a9590313e2ec6994628e40c8f43565)
(k 9 27 0x38881115434938b7151314434c708d3ec2d45089b1462745794b12e3349c95d43c454389520c52a4578d31f6b2899855966166a58ada765fca99030b33ec46481aa249c62cb74fc9282924892520643571157157332b989ea062ba4e59127e958752fe515731b23143c8b519a61cad92d12e58c9f95f26652c819422bea889583a8d311a52ccba6e256838818a31744ad5127e24a9991527c53d270a943d6b0495332a659865a064f427d6320e4dc6384649f27a41c8a9a624c2a481a8e2069389395d4e440d0d1422725b88190d3ec8f081902434518b927627649834d255945489295e2be938929661311a25d8d72ae24a598551720d257892b422444990f1b2544b890d19abe84ed252dc1f6928ea15d5f4b88be8c72923c82114968447892aa21f64952d16113f34292a4e0fb4354723224a5244988126e43c2cd191d2206a28fb32e69932103262b28a497d27e9289295120e5b9190b71252052109f93b14631c86a1e5a8b292534496b2a09f96a4c8af8d31f632cd096116e545250b549c8c8ada42ac814d2118e244408d12ca15aa29732964dc658b525a4657553420e8193f14d12b1c49589b146b28af11e4ca1a132599491454846b8909123a42cc9892236412b43499334434c512b16e34c9e96a132ad82a5034b42cc498af46416681a4e1324554b13d1664848ca662920b091e81a9e5fc454b326e56c4d881a964cc6b8cb23209d27ab2a5621aa285990328a6c8468a92929088a881a7a4649092b0a90d20b25ca1a5a83b8b310d23c35d2733405ba1a5f52b25a52c99a8a74902272484448992b2314748d92ea18a548913ed41)))))))
(br 100
(br 145
(br 91
(br 138
(k 8 24 0x4ec624c59852822ad972f2514a59532a231452d190a0aaacf8b891957c2cc6391f44c2b4bd15516744c8c8554fc3ec5fa8e23e9590e344a09672c65449d8a895e44c5f95f13e2562cd3f11332e2bcaf9792ce1262d8e616523a504578fb614ab0e31665443a8af226264af8bf0f62f48d11f256a98b393f28a1ec5957946454c8f92b28c2ee95a52ab823a8f9662ed2f0e305798e1a25d8a92728f92f17e10e9f8969662a2ac8aa8af3041a27193f60c54c348751668c84642998ea086393b0b328c9916b57c2cc5d97a0b93444e8c715a10e7193b17ebc87183b176948a28b918e2fc598a2a7e89859cae9a22aa959512be2ec4aca3182564719413ed43)
(br 98
(k 6 21 0x1464587b2b25c4988ab28244c4b47d28a23c4f83088b11a20cbb0b91c42ac9908b25448423c8b2742744f92f2ae2fd3f09f3644e44e9c60e628c3f9312722347d8ab17222cb3)
(k 9 27 0x99142184b915a0f23483097a07238c7d93b11a3e8c129663411a3989914217c3e9b22a6a885e8a12ec0e6718fb2262ec9d0994bc2344ec5545b2842cc870c11b24f8bd03b1664b4568790c138d1313b49c29c5149f24e0c46097615a49ca993a0ad13e4e4ba8d10f2204e329a2f45997207124c20cbb0932b41f53907f5d49391615a4ac2ed312c244c5f8e32ac17e9587b2764fc538bb1b215c638b913a668b78a69071552cd1f2be2a2508aaa42474544bd0a118e6884ea5e5d4fb15457cb88bb06c9c62ac7d919176256a591f514938aa921166438228a293a29c558993823e84ad454743049599a5942ed9902a98e688a917a1a8ce8c11661fc4ac638e651843a764ac408d21fc6892127e54c094992a211f3ec3f0fb0574accd0fb0551ed570c72564fcab1512cc0fc668ce93a9681a51f44c2621c468aca484599511162048d066919262344a992d5942ed511821fc310a99311820e5651a2504908810909f64e8b284393aca87d895a26654cd03923411627c54d2b3355124c13a908b349c28a2e6614252c2554c68115942752d24e344ca8caa421548e9511665085d895aa25e8a32545788f85787b2261149498e464304ba8af2f42cc691574bc5d5310988a31f615e898695d42559521e38d2115d07daba2bd6f23e958ba87198e468b09854fc5192b574538690f623c1a4bb095a7255895aea146b589dab218ed48c12ae4bc0a6b9a9a18e25ab3ac210f30a6391f44c2e68f9c66344e4a194d1769f84ad611b23049497a1132f5195940f6568a114e14e5194b0ae49c1fd2b09333431c7308b2e441c3f91e0e644c8102fa3e284a888b146304988b92c208c8992109e1cc9396611324d3f089a562829d8730f63ec4e9c619a60c578690b65daaa1722bc31d5534475)))
(br 113
(k 8 26 0x2a6454a297713e3893f08723e2a45c86393e3f91d16513221cc71f64ec4789f17ea1824c3b932284a91750ad4548e94d2aa2a4612629c8568a129c4a49888b23a468a9a4e14d1fc53aa209303f91d0f64c87d0ea1a42d99a4cca2a72558468a94841d4468bf106264508a28e229c0e6a192a474938ab36450c47ca93444886384a9524e8bb06318f1f655cc71b21529d8548f616b0a94ecc727e1662591347c4fca987f29c5bc4ec5387f23c54a4225618cbb0a914550d0f13b15a1323d8a71521a44ec552fc2a4ab0d90bb22a4ed3f49cc107731450c538630d11425d9270c754c554c11722a427c7f0c593b31d1f0b914e2a57513b24c11a2446898e2a44ec932521524c88314e4742a55315a1fc439272a2528ab0bb31507)
(br 107
(k 9 25 0x3b1451ec339610991821ed1325e05b07b19ca290228621c3394d0bf1323d8a2a3222a5486331c0f63641a982184258761821322546098e0ec99aa60c1115124a08574ac4c96129a49c549334a45c9660b3a72232bbad62326096644c4ac2b05b1fca6895b36ab8a8a6e43c4b52f1294c451446ab61822648195257c37e1429f92d15e534b32b615a8795f50c7302d92930483049a062bc548872f68388f0638c615d50c15a8faaa08231894a2a41c3f89f2062a64a5510ee3d84f8a8a7209f2bc3b91f0c66251525a47431d651152541cc99115087554968ea2a281a5620e13a569290ee26e5fabe12b455190a99371ed271152e24dca907b29a25a574a692928212d430b6464978a9484a30c115515a4a45504d1435544887717a3a90713a4fc1d56515207b2cc951294540968197213a1cc839151064fd1306097a2a29487b10e20c5150324e1029f8409222745c8af16c47a962561849387522a262818a91034dca288f27e2f4a598a04f98a4a43089329a18ca30951c4938d9119334578b317a31c2648a8c52a4ab01fc5798e126818bd1562a4ad1032722bcabae62424784f90351419a40c9c9271722ad5f15e2f454ac22862526094d2822ae4196526e9f85ea5e26414e0f64f9271525685695626e31ca313f4bc95050d2123a4e48195a0fe142a18af15d454a31211dc5e93f61413e29d7114714728d290b92f428c87156172318549329585193931416128c499535545e8a91562e43a92f12123c5944fa5218a4a4af41cfb)
(br 99
(br 140
(k 7 24 0x262654b89590839263089912a134539462acb085d17a20469491182b281c8da5b42062ed4d1262ac958451076144c8ad1824e890b4207112a4cca51822f45519a27250c2d95b0992cc504a395d2b227d030bd2ec55897b522e22fa2a0a35948b08b15a6c8b08b0aca8e8df8b98ad22d45)
(k 9 32 0x8a8732f2284ab0ab2bc534c290713e2fd631062543ed450af22c20641c7b5542ad7713917c47c870839564987da620f62aa2be9092922624c5d8999a22849da0e5e42b5310fb15a4ac818cd2b25045e55b55c2529b860a824fd6b14120eb289494a2aac196526e44ca393f2566045e97115a534d29795b4594ae94a6742b53103aadaba856b422da1b52919a9c8438279412de60af6181364bca3a1822ec4a84b13a3348f0c111627459a8a27217109511450982124ba9a13023344e8bb14e2443086d2bab69a92828a85b4fb0bf256575151b240c568752641a2438ad1072ec4f8a30af89653a5e46829843c5790e62cb32ee51c47d5f0a319c2b4fb0b34fc3ec959612642b50709091a34e5997e2742cca708e0662342cc7b1fc5bc8f8870e2478518668e297847c4789d4eca28692423445e85190e5d84687f1072ec2ed2d28a4543698b1062bc668990fb17c2ec9d08b29c9785d91e4f81eca326259c5f9070b917e4f8471f61425d87f15c2343a85717e2ec83a260e209494a3897e61c5c8bd1072bc6689922a5143f92f14e0af264b30b312a08c2a8a612b1c48724c13967c67d07282ae8838bf6ccbb821e52a0e54cbd97528e27ccf88b106968bb8fb5bc3f8870a12bc19a8389923c26451a261a28a8689664fca28c61465543f87d1661c41ccaf0a0a762bc5ea2a13e1181f4b321ca689da8a17e0e67d90f27e318ae9150f43ec59d3b44cc150c5e43041ccb34542cca50ada7207b56c4394a2542f8ad89612a7d82718227ca308a9f62fc8f0630c14e43d8a60c13ec2587b2c230a4c8bf40c2f23ec60a725584cc950f6978528a311ea6857c9b94d11e284a328636a9d83d96620c9491308f3ec4e9a207b3ec5187f0872cc269130c2114ad0c48ba4bc28c7b08a2942cd2b17a146b094d0fa1849489d2ec122968c11423069094115d4a4b691d2ea6845688141ca9))
(k 9 25 0x9d09526e314528af2f626e2b84993a1a25c8a19714ac2a452a52518a2889a762869583ea522a4c11134fc44d4b07b05528c3191d2ca3148b0a31263145c85c93e2b43d9320ad102ae9291b21a43e8af12215a8a899172256485131164741cd452f44fc514518b34846888b23c22a5c93b1611266094540c4ec44d1514a4740e8b30f62f44588f08b4fc305451393349095626e24c40cab11e2a4b388194a08d40c11a31454a76264559469584f8bd2e4076b09065bc52c5953b34423c56a4217a3447b0ab4a44ac9492d44d0704a822a7659c7328c5557b0fa17c4593e2cc4991f20612c2f94618a3a92d4bc4180774dca32d681931226af83049f23e2044a97b17a5bc1722f4a318a4b52f0fa22c8712f2724ec3d9292de57c4f94e2522565855343c578454629662542f51923c5849b9290f623c8a89b89d25a23cb78b3244a397e15f3054512f14a28a6291d25a4652109f0bd25e59462ac220c54d1f15525a584b796522a51462a562268789094527218a9697e14654caf893142388208ce17e4786095ea18478818ee28caa8a91212bc4f88b12f2954d09b9652762f4bd98244c5155f2322a423c94a423629c854a3e43c9591d2a23153f04e49b825a2a44d5f10623ca32de2aa948b90fa2bc5947528a6884749693913e2352b11e09558447875344345291520a34aca50672e429a27c5792f49c8c9853622345483d98a15ed399f14a8182f4819463045388f14228e5bc4797b5546892923a2bd3709d16f50c8e85d23249c469512824bc4789698a28e5853707b204464c11724a52141cbb)))))
(br 142
(br 91
(k 8 23 0x25e196509390e26c43654113955c4ad5107d1b247c4b8bb072554c10d08a99b22aa94a562aa869272761827d8868fb1561cc4588753451aa249c9f92d11631c8f96b30a20c5184fa9a5d81648108d304538732567193908115f2844b8a317e2b434a0e07d15a4e4a6966434184bd1763eccb154234cd13f0bb204a097912e2843344384b902598a308112b2843353f31c2047198225631ca8ace12e31c5d8a32f4304a88fa18e1c8608e318e1c64acce93f30a5843ca9e1f438c3948411627c5993304aa88790ce1b43f8971463046392115430466939102484a08a10aa8692a2ae2ccb915e1164ccab93f27210c538831461a42aca119627c4ac7321a1724685c8f22424344f9c625e2f4b3038ac22846589f12a4c8509b26284ad512b218caa871152156609450579f69492d0c55042ad271075ac71863a721c625d3f12b1463ec579762fa2ed2f12b32c17d5acaa929196958fb2cd15)
(br 85
(k 8 27 0x9e93d21a54c6b9750da2a26695724231d0713d2a44ac5d8fb1664852f28a1274fcad0a1092658488cd18e434318255e49511918432c7f07f4a4464d90244a91322543b97550421a65945584185210bb124458cd10731c5084c8fe18e5686589554431cd90cb2cc2544c8ad1967189595726640c504a8996484bf2942ec2fc71903282434d294a1b42946302527c255210fe5188c98214546493941146634b68518ad5444646692a12141d9518228a615291545f48389595247c32d4b2f217ac28b59472765150318e4b49b881a82182a989f9c60c67d85453f2a64dc60a7218e23e81abe1032564eca98e22f49b8c76051507f25e0a14bca30bd2bc4f8b09662fc458249c616107d084cb2762fd030a9092284bb1074fc1464a89909532d510cb03d174514611169082a23b8830fe18450903242518bf1c609528ccb09521c1cc3d97a1963e8b30d222c550cb364c5)
(k 9 31 0x6594511a2b48f9531469989385d95212e5185094a1465789915a4849985e4528554348a87332c25c7128a28a1ccc54ec458b30978c198a2cc4688b2a686a962a66b85f9c620e38c458d715ea384853b544294838a728a15c399330bb13c6594b1022cc3051f2a221a93862a8e35c71a0612e134528fb1664a47f2321824acc52fa2bcb695b20e1169b86310649c368bc9026586296615c2ecc708390281839a1e27620c9b93f47c40c90abe0409465daa627e8c8908cb11540cfb09097626e4a8c52a62b5470bb2e4234a88c51b24845495f23e1fc8788311641c40ca335c57ca993f1162e4a3a9618e7190e07e32c1468688b1fc538869664f4294a98b90bb5143f9f62bc2068f98e2fc47c838c714e5ec6094f38c304638a32be2bc5f8bb1968c8598c74541962da8a9454bce59951c62fc83a561463ec2065da0e12a3f89598e58c7187197e1ae57a8e10d18e294a913209e658ad0ad2fc20640aa211aa286094e2be578869f62e44ace34ec93060aaa454a390f24e1f6908a9a7e1f686850a6e2a6958d903d88a9f64ad030c72a4930b92c212a869075ac40c9394e2065788b23211f26eaf91951497854c950a319c5387b091146938939824845491928a5d88787d98e15a5192b152364a894b26620ca50fb0a32be5d98a087a0e584a0951161314a28af98e2425c97618e8f9752ae12aa68628c71f418ead91f1076143e9672a652d3905da065385195e4cc4588308b14e7d85495a2653b12f15a4643d9150c52ecb30879761854ec4c98a484234ad25620e6384696671860858493a76435070f65b4544c52962b48c82494b2c231431c9f9765144ecad30651c9386099a4a43d9372ceaf8bd1612564c8629162be998519c628a908b32fc9f)))
(br 138
(k 9 25 0x2822761961324f88d44c38d7711354d571574fca39372da1652ee2bcb713f54ca39823ec2aa55cb985b9f65bc57a5635c478aa8a31c64b4a098e1f69b85b8f630e31ca88871552fca59451f61425e8d744c17e5b9662766589598728a1fc4795326e27c4e9a226e9fa8615354455c9daaa286968aaa621534ad5d14351c28e3ed435b46595a09f50c2f8ad0fb31c5396b1ae2fc9f87f57c2745eccb17b2a65b95f1f6558658a18d12a25b8872ba4fc608d71561563fa4e166196bd82b8674b32962bcb726e1526b859a862f6468388b72ed2b0bb27c26e95aa60d6304568b71ae23c2494331d2f08d0a9a822a4ab97b256574ac8a08e24349693215d674a12f2554b68468fb5442f4cb0a12a22f4d10a89a21fc549793325cc968cb1561a29588d36218ed098117a568594a12ec1f64aca30a35ec2ed1324e156ab87d8fe19a4fce319660a0e055d735b4c287f26e2a2b595528a2764bcb74ac2cc68a2625e5b50d15752c434fb07d847a264b45e8931962cc5d8cd0ea60cb72e64dc3d96d59c31c7050d28a2f4a58b751c2dc3faa67d9812b258cb69512ae182b28b79655045e8a797f21a5545696d2de35d2d1661a2658bf13b2aa9584ac5b5ac4ad7729629e276438bf5cc54d4712b0bd54c7f04fa8e9b89ba7ea185e4fb1433445695725a2f49f9471ae5ac5596d17e52c9793757d39)
(br 82
(k 8 22 0x1522be3ed2f1065c46881eca932c32c2ed072fc25e6587a51413328e20c839a2548bf23c12623ca921a29c6c8cd12e2745e8550ea284459561962ac6388b1722f4509320c7234ad0a30578e26596611f26652c4592f2ac4f8b31fc5442cc7f1564c46392b07a5c4aa93d21a4b4a2828cab32ce305b0bf4cc519212261fca98e32aa51c458d115a176ca85f93e9386592f4353b26620eaf85ed2f1164fd4f0c74ac4ac51a7a30eca89daaa1960cb28cd15c413d1eca09852aa6590713e478658d118e41c49a265144bc639320d128d470a310641d5306389f142c399d1963444ed1f11e4fca293338c24c25a5197623c44d65266242658a3a7a38ca293f2fc146719071fc2965145d94126e9792d2aa1fc668bf26638c6c96614631c5992125a4cc3655f2262f45785e97e32c978cd2b543)
(br 84
(k 0 0 0x0)
(br 58
(k 8 22 0x1070c74ec568e361c1c4a393b3043f89c9662769395108107d0f621c409422e431c8f17106d304a891a1823656f0fb226af8598bb34431caf07d95a4582bc9d1532849d9710a104e9c8cd0222e48f9b14341b415cd910229c688c719a172519071163eca395f13a056578fe5b8599210c61ec869271466b8a189d85190757cc70bb5b431d2f1021324583895d21c226499ae11e29cd110754428d2712717a38cab06392618e558fe0f65e8a71460c45cb4a1728681d106544105391a20b23448d08f17423471097897102b086d13a234575512840572ad2b15d20c9905717a364408971321c4498a30d65c42ac8314e1f63d8899a21565c4bb22c2f43688d30410e5096b2a649c5c8d138cb75944bc1c50d0a12f4518509821a22f86895e35c2b43faaa0c1204ab0572cccb)
(k 9 35 0x8b1a22cc2664f8b30c744c9794b50c5c89d0459664b97b0b32fc15c608732ec4e424cc138c38c25cd717a2fc7f0d11c62fd511512ac19a638a88868a350ca6860abe4e48d05698eb88498bb1c44842ed0d49c2b427d1335c2967d8fe2cc1fcb88a12865849693b0e21f628663abe276938939762262ec93a72a984b92118e12125c5692d10e21a508c738c14cd10c713e5d88b09f12e27453ae218299890abe13a2ec638313ec274468a117633a8f81109f304a305309ca3e608bb89762ca69271f62ae999662e62568f887096364938a30f622c839472be15a7d89d1fcb72865ccc79833366cc9fade52cd296b2f64b4559410f651c8794d09596e7188fa7612b5f4c69710f65e52f1434cc12e5b947156898a687d96b14e2ac3898225d6d0731824e8468b88e26b8a194b11a1827d95d2ae4bd5f0b70b350c988a71aea887d856966256898b78b7a866b8e329a6c850d9d0b7534388a193e1ec718b9106286599761431c65b87d1764bcd10958ad304b88e31ae9ca8a2a8b885685b85b9425e89913a2563187112f3442748b27aa282dd454ec939ad282594cb)))))))
(br 91
(br 144
(k 8 27 0xfb544a69592ae5acb195328e4fc549272662ea2a4b79272be2e4a394512ab081b4309f6748730fe29d4f17e17641c948b328a51c9face14a584578692ea26c838bf0e62cc2a8d319616a94a1a141224a2a463645d45cd070b543453cb325a2ecd28ea0752de2fd61127504ab8a925a4fc5353b2a22cd950a72c22cc6587d9275d4ca8998fe2fc7494520e51c9fa7a0bb0f44fc4f9532463646382559d2ec2594f0731fc2acbf1a6a28b0ab22ea2fd930bb6043652d06a0fe2bc5bd3d21a2ec9f8ea0c62a24aa4e2a2564a992769427c224af0fe2fc6c94125a48cb51520bf166a289f15e31c9193f0b353c94869aa6694a895921a55c2a4b525a52a5626648c9d8e91725143e8d92565449e861342504c5)
(br 134
(k 8 27 0x1530813ec1f65445189b23e5aa9a092658930e62e4204a69520a9535a50b91e42a8d905d8923645b0b925e4acb093924a2fc2d9a60e9364364552cc698a325c4c88911a4fc3d89f14e4e4af87f15632c3ec2d82d9a657d2714f43c1e4b905b26c498658e627243cb30d3092a58a92842a25093928a2d4d292529a1cc5c8d91d22282cd4507d1a49387f2a64e4a08ab14e27c518932e20e64082507228a468a91324a4584b514d2245043509b254c10fb0fa2ecaf)
(br 149
(k 9 25 0x1630af1661d2a0857a9625e6993b28ab09530af53c166b085d8d61644a8a715ab88a098e282918aba5a2ae31c998d913248c598d311265c730e94fc53d1f2c2b7a463ed4526651ca984d98952c166b0b622c26985389dac234d6516124647da124e0d91a6c497e25e2fc8f9a512a1b4a2a320fb5952d0bf2a64ed810ab2b2604b28b34fc0d63f9271362fca996716112a598d317647d3d13f20e2fc5c8891761d2b083532a27e4a85f96a0fe3a89b504810ab0e91b22e44c8b35044f9292ca17e27d8115a494ab88225e55c9f85595e266a987da8a1a6918bb0558d624a28c2acab87311947d2f2cc448a79f62b44d8249764084c91f0f22244113e2ae2ccbf282a88176a2ae659c498a295147c4bd471152de91835a4e11c3987d94e3224d8a287e0bb5153f1452a234cb317704654c4da662ae0fd4f0b327626c3f9270e64f81f93306b0e63f9570872ac5a93f07327c4da960fe25e514d32ae41c5a8a70951f6518a595626cc38c71524fc5da7a3223a52d28428c1fc538811462a57308a0e628c1f90729e47cb589f58c2ad2712a26c47c578ab28249c9e97628a6384d91f2ae4bca389514e28c63a3228a49d5301acab27e53c4a89b58cc7a6623e0d63f87313e698a58398971fc1e96f2a649c25ea296b47c4bd1512a26c4f9660e64bc3f8a2a3e5045793f48cc10a11020348fe4b8c22ec5483523e17f1fc8f8d31529482c640afe16c5098e4ec2a2508c72c24bc4da7a1022a4bf0bf49ccb)
(k 8 28 0x9989d99b25a519870fb57cc590f25e51cb585331c1cca711f2ac8c94b1a61f45785b0ae7d8bb02d9a62ed7b0a29f615ab889527e4587d88b2e43f82ae43cfb57c3ecb915e694bd8568b94f46392625e23e838bb2964fc3f95627a99823ace03091625cfb3149389eaa21073ec5d85784f89618e9d88147c41d470fe23ec58c524e2a2b393f11f4cc3ecb91ac34c730879f647ca70d312741ca300d6699028f8531d2314b3a32a987d9362fc0ab4ccb596310e27a47c4cca12a24a4458bb1cc2a52f31241c3193b4fcb09271f634ccb13f11912f34d4f17e0a534c3993947c4d8a786ca3eb588f9461f6b389989e93347c7d89b17e53d4b0c114243cbd92f4946596613b07b11c4d89931cc58b923234c4387f0a6514538ab0535cc494b305cd2f41c1fd1f316166b396354c1b2598bb2c234c730ab2fd23))))
(br 145
(br 99
(k 8 20 0xeaa28a1154308699225945c8ba9121a64c8e91522da2c22a98a18a9c80fc5cb3e3a4609810332a44d97b6944e4d2a4a0991826b89b9f634c12c7f21e4ec578bf57c122154c518228ab289314e26cc096146422430862936136d08bf27e484a08a0a3235a6089c9ae1ae5d895a0624a7da8e2ca24217eb08b0a5e818838ea206d0883b020c224a329521a6b788791f2ec26c398a3152464e916119d4bd150c13ec8112524256452481a5e102749411033049f92d1255141849f95324259c4cade6c8698ab28a22a308529b265c5d8a6abe2c29088aa721164848908d136438615152a4305191755b4ad)
(k 9 31 0x9288388b0aa30441c5b2ac8f83b93b0ad4845792513629c730e91460a28f82da0e12a9092520441c4387b0552b4238af1364889591f4fc26c2783f23e3385582d8a31dc2a89123e2cc4d87327c0a34bc812d43a50f062a421569b8b09365d45a89507b224294b922a2c68189ba4a1d2599511514e44ac499224fc24c364ab1025682a43c8933a56f2fc2a49b89322a40c9909d856936484bb0da184498910914948795108d2842b47911f22c465030ad182598568ca13e6287f0e918a6c9570c12821b43087918a102748a10bb2443152b2a61fc6ca0e2d42b4b90b32654513e978a928e67c938979565bc9d84b0810ee3195f21e0f28f83f94a166458c50fa07b204bb024a608eea496124e43c978a52063384dc6093e4c8928ca23e4989d9461b24940bb1d4b33044bca12be43c8708791f0fe5997209927c27c60a5e13ca68afa064845190f26c1fc4389f0a2464a09712061375249b1829c85c97e256484548bb11628a2041fa0667cc784089e2923b8a4a1e18a258bbaa6256b7881b161025f824d6347c2852741cd3044a8a25e26454c6989b22a2ec57d45304504d914d5445491918a176515390d9494730733a416a9783a982484ba9851450ca748a2a4a12522a979510c134c4c8a916ab0892a1e2fc8109b28a081584bb18a364548fb15e27d0710312b25e6993f1b256c7d8e92e40f65d9530da2b4398d917e2d4548e92acd7))
(br 73
(k 9 26 0x20eaf94f29a5ec9586708d4bc7d86b8d626c9594b1f68188116a0c6a292927e6083047d8a1235530fb25e548868fb5443ec6094e14e5184b4c70c107c4d84f15e4cca59511f62b4ab0b92561dc5390f0594d715681aa6544978ad1468c93b09da0627cbf06514243cb693b2be294e90d723243c4a9150f640c528b51f65985a8a29822cc3052b08d09e5684f9035ec454af0489828f8a2a1e2da2a5530a928c3045595316a43cb0a320c21e4549d215a0c741d5f4ec2cc838a91ec2b444aa25d8448a533262c9487d1ae1544a8870ea2564bd1912b454a283faa215a0fe9588126c2665590f2ce25e8693b52c4cc25c54a5e27e9d854a3e22c594bb0999525186313b4ac14251aa2308909f6658a681422b84c90e6b81ccad13215a284d722a4b88f8fa43c11c4f4bc6387f0c79ae3385347b1dc25e95ad629a8c8978ad0fa51897933077525390b58ee35d0d09718e47c9c96b0fe1564ed2b2320fa328770b5a768799623e18e1f89704d1dc90887196284458d614b32a1dc5c87b2be3f897a660ea4f99321a2668793627216cbf0a10a126c6583f9ae12f54d0d14f23e3b83b07f194534439561566383f8a3a9e458b08ad18231c329410961d422a508fe4b52b0a11962441d86b0461f44d88b0ee0387d92143c484bf41cd3)
(br 85
(k 9 32 0x4f90709f3ec6a49b0fe5445c87715e1465f8629a635c3ec6990715a47c51cbf16635c659970cb4fcc081f4c12ec4fc5f91229e182ac8a32fe2cc51cbf15e47ccb981196d085d86998232ca911f17e4e46085326e1f417a7e24a8f90d2761525f8750ca03f2a42991218ccb0a93142fc770cb17e2b49b10354c32cb314d364a581fd2b15a22c9d8a914657cd30cb35c304489372ec2b469972176122658ad2761dca589b18a35c5c83e8c134c5fa0e2bd6b08928a1fc459752ca4946c8449821b2b88b30aa2342244b9331522cc7d975484569d2258869032564fc5d8d72849783ec565271369789798e16340ca9a3e2a6698658e952c5647490d1fc3ed330c111f54c4d834d2f176a383fb665d44a4ad2ae3a465a561d232d810751272ec698422b2196999034fc4cc699ae1514bcb309128e5f85fa7614d1768f8838fe2cc6b8bf2ae0c665850b020ca748bf91f495a10a90329529f9450562543981f8c618e8a895a5207ea88550d72341ac6ba321524d85a9b2182598358569ae6983042f1d42344b9511461969495322a0c66984d952284458fe0734bc6b8c729e4b49b91f2be41c438d32ec20e3b89698e32d3b07d0a622c4497eb590218e34c2ec4884924210e54c5d9422e44486312b1f64ec9741c34c9b0ee2a65384f05198e5793f1072fc2fd330a93a40fc4952f23e16c3a87d12a2d411c9110e1125f81ac9125c484a306a12221c909a6326748448b55442244918124e27a4849f8a72a28194265858d0311249ca38870d354c458a726e28e4d83fa9621a28c3f9372a6b8865a7e1dc4ecbb0c72bc41cb917e0ee998e94e41ac9588b2964eca987311f0612844592d34c7d86997623e8c8e917e568658819534bcb78b927e2fc9c8e92cca5)
(br 79
(k 8 29 0x2ed0326ca887d8bb12c3ed332962c65f82929292f564a08950ca4a49090d27269860b422b4314e90494bf40c7d87da0e5182a62a67d8e91b21cab22e4568bf2cc54c2cd0335c1765445f90325a504a5ab20c154c6b8bf1362549694115a69a5620e0d6819391822b48f9672669d8a11614acd32423148c9271721ac8686ba064fc3046306b9820a9530c112cab84da7204c9a69c916256244608c72c6929670158fb232534908670f62b4d325e4fc5c8ee1162846092d41c091434c10964ac32886a065d89080e4bb54ce913725221c3f85b18a43c5c9331293ec569272a23042443e9a65186b95e2925fa8e1760c71ec224511b22e46b1a60d65686394e1dc144bf0d92cc1e42a5213a4a5)
(k 9 31 0x1532a4838a32eca88b191a14a6288b28e9d8484970a789e43c638a314f51d3b34c13c7305498e25e51c569a654c47ca53ec25e1acd31592326589da8e4dd331071962b654cfb2662ec3f0fe0a314a868fb2424d85ac53c9e89b1125283f1071963f96d25a978a304092ea388b11f09e56ca997612d030398a534c518819362ecb312f17622c818d9152104288a318207c3f81ccbb14a544939190fe26c4cc2a53b206659021765994e08152ca98c714e32cd705da7657834c2849da1e544b786090754d4710f2a25283ed0f4845ec8c92507658c298735ac3a47dae21ac34cd729613635c63a0649c2eca9a7e11a8f84094e23e28d2b16b24e4fc318d32c2658b31370bccb2ec5c8659a65bc5484f204c8851a42073244410fb18432c34c5928428c4c8fa0a320467051ac22640bc9b0ee25231851aa64fc90a8e43c3d8a395a2562065098e0990e428cc719643c0d5213145641d4359a643c5d87d18e40c549820e6102599d22065445ac810f618450a3e05e2a43ecd34ec2645186515a41c9489b0fa2e45396116120440d3f1f6484a985d9d21f6184b30a343c31ca128e20612e1785b25a3ec5489b0fa13c3a8c717625665850a422a2484a304f19c1ed0f34ca50991362a62052b0764b4338a70e63a452cb30f632cd74bc28c0d32da9591f18a3a43dab2161205034bc3084b14a2e44a44083b1123644595f1725249390f2e22447491f166338608e917249d2127e0e94acc709909614c5691f14e28c3eaa635cc28a91fc4ec818fb2bc871271a628cbf)))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000003000204000000000000000000000000001, 0x1d5c48800000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001008004000000000000000000000000001, 0x805d5e48000000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, false), (117, true), (133, true), (107, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, false), (117, false), (123, true), (139, false), (130, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1.result
