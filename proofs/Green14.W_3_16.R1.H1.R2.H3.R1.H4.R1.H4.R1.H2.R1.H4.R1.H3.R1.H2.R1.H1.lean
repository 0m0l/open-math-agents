import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000011000804000000000000000000000000001, 0x40000040405d5448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000401000904000000000000000000000000001, 0x105d5448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000004000000000000000000000000001, 0x1fde48000000000000000000000000000) :=
  ⟨(br 98
(br 142
(br 210
(k 9 27 0x3293d19e30c6d9220843a48d1761223d8c90991745b8451b21763882cb020c290848985294264e119e3a48398e292c28a48ea324388db18627a5b86397227c1b6a49762bc0b2ac94a0e29087a29230c4f9391761d43888d1562dcc092109229431008a5d87a309032b2604be8a51b2132b8aa20a22344c83094a292a884ca721225c94605da9246921156122529370ea0468925246d9765ac36d85122242e8897a725f4a11273a4544a497214a4c8649213658d1472a228408a4dccc8b728642c5f932156ac8b8b22284bc8db4fc938bb20e13238838a426041096a0922e42648f8bb1d21e8a31592da2bd510614f4328a89b208d5244c9b524e60416430a72324a88ab08d2e45284a5e82eca10488d66393b18541c908b506114431d970ca1242e86927e0bd2842d5392dc21c488e26046749094a17b294249812a21cc8d8b52422ac5b8714f42d49e9b227a31c5e9d2122648aa14a2845650b04d124708af1d22e49f9811b22652d)
(br 38
(k 7 19 0x11b33ce92f61c4908a115c9c88d9b61743a8a88fa11b36a664649591b612447d8563490976292328284439950ea1c4488a53323a58d25a518ac9212824b4d90e11221f438503192364e31212c2524b90b9234294da98e1422e4388c31923847482f47b1924b41894a36431cb70508c297a3d8b90e22dc7492d2ec3d)
(br 16
(k 7 17 0x24246949065122128b89a6174968b707d36a4b4328a52f42447118d17a2942e9d212252452972122638a10a0951116244969035ec4b8c93645ec2e8656541225e8451b21a46d45924212e649390a51744f4e109152428c50b2a1923e8aa172244b5)
(k 9 28 0x4f42bd850a1154328b90ea2344c96305597a5c4c080c2819322289cade1540f4751424858d21e0360c42e89ba7238cd308d137146234bd0a14844aa4e1c619c324388bf1d213e489030c34f4af0d938a9684883252118511a9e95e25a4a92f0ba2646112d12233c938c32064588724c578a717e644558c30d26145092713e2e238850a1e0d65c81e9d22b26c84f8cf4842e9a612238c6c8a12163245b8aa20646c719370c32bc40c7118d3a49e96112713e6986c9725194a17a21c488af1c61742bcc91c236c2fc9795918d2b2154bd1c54f4a513d6542dc7092a055295210af524970bd28210b59c7197923e284a39b525e4845ecce8915642453d07b1745c94a3842f549272638708be897156ca833a4e36cb50ab1b2122578b30c72645450315718e9c8db02ac990d246c6d8911b21159d2564bc839212be2e49e96a13231d410a896a2f54904f5490ba2843e94f272504859592d4389070b56d46c8af30a36d7d13d0aa524e90558c72d4a18d915e40ca98db17296a7e16e25c5186707e3092f2841287f0623a46c8908fa24c2944997203893748401a27c8387b2929095619c3e8697148d08d2441b648ae20ba1682e8c91224a83d8a51444ec488d92d42dc1535449518e4f4a4a76142324ab0db18624c519225c4114d91542dc3d8510e20c4c084933222c5787d14a1b65c97111a254488ea12228c7487d01211a1885d0ce11a24851a422dc5a9c21511541e8a08fa4e4635491c5234324b73225646d8234a89b5634e118d0aa41c558c73aa4e42488d0a3254a107d3a4bd1591461464bc619222dcb79910952fc614e30e31842ac1f53b36c22c489c20bd254e9091364585710529921444f89312a3a470a422425a8b94b4bb))))
(br 158
(br 194
(k 9 34 0x1532ce55cad96f33245caf93f2163a4c88b930211e5a9c50b5504244ba94a122295ad0c91142449cada969512b20e232431c670b92dc254d914142c42ce10348da21cc10453a52b15327620e384678db2ee3a4b5836d5312633c5597d1c6ab8898d23052b0f623c8188192b42c58d4f0bd1c22dc1d4a54dc5653f0d745c6489126432612eb59171c62bc265574acc697f16b35c519751a627eb795121e0a98bd4ad6b1469c93b17623ca087b5245787f33628cd599f15f5ec9b99304231c348fb0b51b2878911d2665530995244dd752ce21e29457052aa6ab8a4a162ae9f89bad62be4dc9fab21a655cb78f62de2ed410b781d06234c718ab2642d4db26e2ec5cce1071324d48e90da43d8110f0f69ca3e0be9774e56b35a44c8f94311e26e325572a2302282b797612e2de5d94a1574ed0f17714f5055b087a16b18c0949272958176a49c269c8b91f1736442ed3b18143c2ecc91a61325c8a78e12941844889c92a294878c91721b4bd0bd1b65f49d87116e55c648a51ec2ac398bb12616e608e90f634cfb09108a25cc087b1922fa6d8d31492f428d7514ac390b16f0d935c5a99b30e3028b8c72ae53d4154d1b04514a94860860a161c42e4cf075254d685d1b60ea7085d8f61846c84a9924a521)
(br 186
(k 9 29 0x18e24436a724c949296308ab14b254ab9071d20bd265810579225c846b1a18eb182f4912961082bce11a62f56f03da922bc838e90f41464c9073822545f93140c3886d8819c2608718b91824ac698ab15e4b8146a39c212a608b94856b3320c7164908818d311a124a316e0b24c9910ba052244710110d317a2c921184264830510924a86395e384a505e8c30e12ac8b8af19e36d6b14e664908b735c20e5299216f53c53d7733614abd8d317b4ac97841a061924b85ed6b35c0e264b7a106c885e864a562dc7305ea9e12aa89790d7644324730656645ac910e22c9b20558da36c5b895234608818698b64c8a492e12ee084a8e22f42a85e8289c22644b90b0d336c619220da2558104c8db1a6a484c97a2bc304951d21c44904191a15e29c598b71264b43d8c3385210bd3823a4908d3172528818912366c85797b28e4e49693720e36c6192f2166491e0a32f4438518d30bc81897116146599790d358c2f44e49133c544db091254858b7099122388b78d370433c5e85e922174368670e25042f4b731c6645b96b2062bcc112b182172b7a4218e26460860a42708e09990e2262488b932423435c8b8c70fe41cb194711e5e92b0972445b84a8e212a4c85ba426ca2625e42c9894122e52c4a89788da7234c8b8c323e4846c8859822dc4a91e1728987105c9564e49591709619c419671132dc578e112e24c618e90e2368858420858da3a871604b5)
(br 202
(k 9 28 0x17673c953242a8e7a4234c638a307b16e6c8b9a5e0d27489fa926446085d8691925242c8c11222426041538460cc3324819631ae43c2c92f0e23a4638b592234c384c11b415e1c2c092a3a8708439822544888f1b25a85d9815042cc5d8c11862dc388e925223c5589d1813250b042d812923a8c10f630cd688f08a2dc0a2369491224e972122524748d93223041d4c08693845c8622d65646198d2fa5042825a8311466348d89d1a6365812924bc9490326409115e1787517629dcf12a2ac478153225e85d0c30911cc2164e9322963d92f22e0c71cccf1b6051122a496a13a5b8146a493a13a7488a10317611428c99296a49072de4a4e10384931324882d08a2ac3102442d1b4229921371464bd491ae0b52648388318ec98212525acc096f176164578b7226324750b1afa1147107b0b7324748d90e250460a4205a96b236a486125e41c638d31b24a4b78a72645d0af0e128c6387316e29c558650ba644bd15f15e0f6a89591466442ecc12c231c818649566045e8de93213a25e559b20db584388c121e2dc818bb13a364348912d49566c3843854b0b52e4748d917a1c23085ed312445bcd713f12243c731812644c45ea062768d823d634bc30ca59a75ac07a5788d8e6648648b909e0f52959c57c484748c91861924aaf212aac991065384978309592f42746c83997242c978e9061264488bd1c21a5610bd122485412945245e85514a1763a86d1722ee488489c20f63849d0db17a35c2446d0e22545b8529070f62ac51899182044ab89d38494a5e12a2745b8b91221b44c8949c26485a8c71d214a2d49121e30419cd7176484484bf1c22c2a58c942c97)
(br 210
(k 9 32 0x13f17d5649d2961846099122e1229c96723e5e48d812e958ca4bc24cbb272049304818c715e1cc748e123403a4e85a09fb364c8ba0093040d06d8872744506da3e46cb908d20652c958a330c28e4e99ea486652b25e489812264a4248b20349c82105a6f4c884891a04a2e8b708d41c649ad70417b564bc91f2524e8e20bb11431c5d0f404191a36c5188f0e630c2c8e912604f304995242512e544c084907a114678711921882e4991d41823849d156186168b919e2dc2e8710ea2a89594a0a531d2d1630f66c85d8294910b2264c884a2b2968309c212226431272161245030a79b24a4478e10622e5810af0fe264650d193241c0687f1ae2bc489031562e45298e14a2ec6c8aa10b2645d055091324468c71d41222a92e1323249f9290ca294968c71b21dc3a88f124bd03a4bdac25b46d8c2524188a32163842492d1611d4a883287a30cb38970aa40c6b86388d1b230cb9025305210bf85785d9b6a990b0cf2169f95908f30c8b8aca3e4854907525e2dc6c9a320ee0801228afa17410b5a6043896a1861ec1d43d12e24c5e51b156484858c717a122308db16e122519910ab0253649911717aac81a5613841d45b9822c22440d07109131c164d91822a8648d91821c4324a516e2bc4686917a248585a13a260c559912b2144348990bd1243884ecc35e4a798116e36c2645b9821b264a5a0ba3324c9a93025a8708ab1823642dcc927495)
(k 9 25 0x12a0e2488c12ae264b68b90a5484242bc9372a64bcc884fdad5849d272242c685297a176968388e91822724a9c12da5e422ab22daa084eafa1ae31c578c317a2dc2f53927e4dc564d32c2368244bb1821764bc9d5240e6368a54a49f8da16e4a8610e212a6482cc538af3256133e33c28ce912108f1b4b90bb154968cc9320d24e89089540c52c2a8b08e61925297a06213a5d84c8e6a48638c10c7176a49c211b5e49493117925442da125e64cea85517a176a49a91ad6448192d132a78d690b2a62e4678bd12a36423cc925a2924c85da52b684784f31a40c6790b1922ec1b4a493a4ec9489fa5e25e5eafa13236c4a8af0e22ec648e10aa9c892d08a52f24c4de8b0a4243c8d881a9223689929039ade3849492f1b29f8418acb1a6f5910e914740d531212c62c69f89f9bd1175ed5315f51c584e11075642452d1ad2f4bb0b78b0992399490733a42f46c93f40c1cd91073264484e117b51c610d4a06182c8aae2b24c4d09a92ae2ae4fcc7b2258ca4a7235a58caf98d2425fc5e5493426a5931bd2562c2879432626c4c899f2264e4bb833ac6a58bd97720ea089c8b196f2964fc9889fbaa644de9932ae4b5ad282a789c993176584e59412de564bb93b13941ca599914b2e655c55d3f2c28d8898ab9612345ea5619154c9c9772565fccb94f2c298887a52117274995f446c52cab9b61c2bd84897a4c44bd0325a1c29585eaa61228b881a4222685847986122274909922fa6c84983311653c558c935a4841d43691a5c86190b2de2e4609074dc23ccf107176244e9014d4923c5e9a13265f49906d0b294adacd8484c91d2564858d925213a5584e94a194608751222b22dc950b7644324990d333c4ad490d336c33c55836992188c6836b320682446d3224fcbd05c94a2a8529ad11a37a4885297a2543689913f35c948c938497)))))
(br 94
(k 9 25 0x17631c9110621cc093f11e194244b906da168785ca0e1425b8b69321321dc9f8e121e248cf0bb4a433c6396f10e368b88559530912e4368a156c6152918543c54cc712f2ecd311332416e26ecd90b0e6508489761448195b0921224c8478ca176309711296046489b8a714621c5b8ab192276859291f42841f4d3132244899721322e4308911922ec9494ae288992f17e176949830db43c4dd7524e176ac8325614fca59390c233da512b2262ecab8b7a964fcc190f25e2262456d09f28c5845d9670ca2fcb78c289931c9f90f42c256a198531a60cba93b2b259c63b4a156938958912264a49f90f03a9465dab61135bc948a522e41c8793f0952ed911632522c25d95727e43ca592734aa79b222616d364ac9614a4368604b906623c1f4c921e59c528488c21255b0492dc5f84f92a30c7095e0af2e46386517e4aca986129e3645585ca6e284c092927e1462e44794a17e4acc90bb2dc184e107d1b24ca8e11316d0c25d82111e2e4d91c21b4e9)
(br 82
(k 7 16 0x12a31c0c4d91313245086c95e2e4708518a398e2445c8c921e38a6c8b216e3249d0d92de5e49890319e30c3649790312a6488a0995c4d30a1071564958c948452c4acaf10b31c1149f16f43c4886393a296518e108598e1884e8b91c2c086c97134d6118519e2552714f07b4845a5130d9564284b70912fc518b93020b22dce12ec2e46146457526249cd909524541)
(k 9 32 0x1635bc4852912a2ecc09d51b26d4254c925e192a38c2834a8ebc8a38f62643245a4e10abac252d7b42c324368c1146a08714c94c45844896a12a484949472f2ac864b4a1c630ca390b242b8845c9d8af10e44cb39421f44e860ae24bc285213aa52ca396e5095e30431c60a16132ad96d0aa1842bcb88fa142e092108f32466c3e9762da24236d61604584309b2132a3b8a24256ce904c93a1a4590990da364710c92e2bc86189928e704749912f25b45d95f1b6ac818458413ee7b8a4eae20a4324591421c474979242d28c88b8ac2754bc86db0a5a82c83e985264648d9254276d68954c419e4c8d9182a088a2423257505bd8526e4c97917612a34885ac2484268212521b2b88550b213260864a621764e9590614899321f4329211a61ec618b321e27c308211921c25d8af28e28c949311142c9997145c8649220a8614991863048786d28236c908b728e38474871171364988c284f8610d24a8911d22e45c4d91591cc5580d8453242d4cf2523845d4598af1563045a98517212c4f8e325243c648da0710b52109d165ad14428e44c994e45e44786099329685885b02182b6885b4a16e4985188996e4c8a5ab605aa264c9c213e60cbb92f2da084ad8aca16508384b5142268910a5a166d85c8e310f42cc910b262564605414fc2ac41c718731221922089f0e336c70b3630a5a95b3021b65c86d8b92822ac7098116a5e4ac8fa5d8c29391565dc978310e2164da97916e42c1b561053b36d28c93021246c8609325c5291270d341c5b8e312228c3d85920651c97851a164fc21ca092f31c2d52133c75)))))
(br 90
(br 142
(br 186
(k 8 22 0x16eac8910e619c969510712e4639990726794d2824dc4a82e49ba8e5183c9322365e42553742c4dc28d392163ac9d84b8e249c4c9710ca4aca0a3e0a7a72ad99912a54ca090b6442ac5bac63587d9664ec6d8511863ac25c4992a2fc3acd708592aa88d30bf132818a3a420bd132818d13263ed1b11b132b785395326e41d3913717e20c5c8912f21c4838b71c20a3294d133d3d05e8939b63845ba3e53c839472bc1468d86899e2dcac9531d642c9689ea562369b8a892d26e16ece85a2b2b88b895e1a21d4bd15341c46c3890b20e59c3e91f2e24b481b220f21ae8d92d23e674528e719e2fc1c537264d9)
(br 202
(k 9 29 0x2922e5792de4dc8f9b517a5345b9611b616e90848b1a1944c872121172534396845450b0a495a2c233c558a11492e5510a14857f31c9b9211475845e57d17a6344b8b736a624c0867a9a5c4a88d88975fc2eceb12127e4dc5e890b32b78b994936c50c51a162f236c5192f3028f8ea1811fc5395e1a20e25c9b217958c959b530e5ec579812de47d9118d2c26044c8911b65454110b15f5444acd92824dc6397e048ac2a892a18e0e467989302644b8a5a1ce049986a196b20e56c4d9671ce36c47ceb1f6b7829cc742c6657d10b4dc23e3999e15629c42c36cb915631c738e63586884cade8d82dd0b0a75bc6791b1d66b88d8cca163ac5f87f10227e5c89114e598538558e65781e447cb71cc568b91ce6c8a48a8af25f5a50678cca164c89514641c908810e2166538679a2292204b90b92bc2acd925c204a492109b14635c5e8691d470887922644c08792d61864a989163143484c79412922cc348911d643c6bac212a5255b2a25d8a38c72c23ac5f8a312a2fa9092f09517f585571431992653f0b92c2838af40d3d)
(k 9 31 0x46c2fa3ac959432a6a8895a16604a386cb3a2ad7f2b231c9b854d472365f40b4d96cc704c09371a22a20eaa4af242c545211460886c95e13763457a3e292c888597f1b2a6885b3223e43c5c8d728621e9b8ac8b1af66446b91f0a1ac6878b188189e5dca39530d229c48af22c6c0989664286b18bd2b21a458cd926e31c7087912243cb59763ac15f2ec8592b09917954d4366466459a6e12e2b51f17d2926ba7e26e53c344a194915a6245c869132cc8bd46c0f26890716e16e38869132194708bd08a9c854c8d93704d4d2a20bf40c66ccf16e19c40cc70fe25c2dca729a0d943d8115312e8f8538bd23e9cafe0e22ce538e111f57c6c8992bd3d0950b72c211453a72584a698324242ce115141c6981c99e19e24849a3624261af22ac51cbd082294124a11072e43285b8d224429a3c8650aa2ac208cf1421a4ad0111c44e5911612642dc564559a2584738e10a310e6786394d60c345991714bca089b89faf2908ac97a1b35e5a518d16e3844ca5a16e578ea26e1534fd790e634c8191b19d48446d2717d4bc2fd3b0ab2a69692b20e0d25685f8d3264208678ab2e434591121322a084b5912f42a2b3b526c823642c412c21d4a89320a7584e107936419e5e91f1562947387f1b23ecd6b521323886c90b2a22ecab9020e29089f9212e45649b8d32064e49091b1722b4c496104916e1e45189b2167d9a2172344348909b22167d8811222657d4f5b5)))
(br 150
(br 186
(k 8 25 0x2f4619a633cfb1561a68b96111727ca78a3a0e44c2f46d8ab2623acc78871429598712f19c54c4f8b92bc21ca997125663c5994ea584f9472564f50b083a8e4986793d2f26384ac699130d9504619531464bc27a961b29b8930b731c5bd0b2aeb18458cf63431cd70d32a6c988592b10b22c35d5b10b6049b9831635e442c9315310b2567593727c54c95aae1ae1acc704ad0b31c6d89f2b630d6f13b25639c4ad131c224c638db1865786b89f0ea60c4990709a604bc8c334c27c6391725e44cc98d30db28ccf085a7a33c4f8d711e18e5e8eb2e23a43884d2447303ac698b31d44d87112a264528934f4a695910b28e418acae230c42c9f06ba169596118d2b611e5c863a8e41ccf15e8188b8688c720628ccf0d12acc59412b21a2a986505a2e41e4678910e2264a09591724dd8d068a8ed686889a2f2ce845d532765e4a0b0a5c4da84892a5353913b0c744c8183aa8e36c6194112a54d27)
(br 194
(k 8 18 0x8a6790b1ce1b45345dab639cab8a326e6790b14d36c750a6976a78a6a7e0d742c35cb199e5c453cdb0bb66c36c95312182738af5e449c8392b29e2e456d371568182e4b7885a42244818bd1d474927182a08b78cf25649c2f4b398315629a908cf12a17a7dac216e2ac7d9275e4738c98bb21e4dccf99117e4ad0b14144cd90bb8e73125c56f28255c518952a636d39021d6f33cd697106911712a409b222ec58b097266c638b0aa639c8594e216176a193b3262be8194136a2ee9b92b2fe45c9c8a1ab654d3d)
(k 9 34 0x90a163162f256d6333e5ec4dd8717960432ab255c5654b10b1d442c6399e29c4acd93422fec689b94b32662c959892ae24c5389b9762ac534d9302988bc89d1791d44c4d9312d482f24ea9a1d46c92f3125ccacb3202d2ec5e9d226e564c5a4e22e31d9106c956a08a580ad4b2866c93728e31c8786c89e10b274ad92235c56861b520e20886189308793a4dd591341592746317e2b2ad98315a3a46d91311e2e2cd9072865d86ca4e1f644c8399e13a5c58113763417aac8ea684a086c89d32e2643290728236c4083a49d6049084e97956406239d7933c4c4752e6a6ade1791b64084113240c749893221b4989212e45644ac6dd8911e44c6b9312c62269f90722e2b2af95b286286bbade0bb30cafa6e226a58054c32e443c5695b22e4dc7d9ce08babe5da5e2b22b2538ac976644a18cca9656c264cf40c2044ed790d250cad97760440c9f9811674ec9595b32655cb194b17a858664bb2ce42c4895f1323046c9575053d18d26e20c57841316674268c10a217a3287d3449086912a264ec9c10ce9b23447114213a1685e9223a5591ae27a5689eb522b2242704488714f47502b8a10d227c3c95b33c5f8c320e364d686b8489761765394b13e49c10e67ade2b6838a13065e85b8bd344364438710d25046189d2bc20e9eb420ea908d985a1b2ce8d692ab082f54106b11e6899d14252cd48cf34249c268e92aea38316adb1a10642d3d12a654a3a6207512a43d59226114d09073662bca194b0210ea2044a9a12169d868afe13ed48ad1ae634cc9315e42b20d9634d15fcd88acb3231a5194b1321790e4cc8d32aea385b89a35a194a3913182265a910b43c6b86895a2ee3a8365790c4d09410814c45846c90f28e3044c8392f4364ac8899764a8348bd3a433d21535b50a68e134539)))
(br 158
(br 202
(br 93
(k 8 30 0x85b0a5056f1c22dc2b8cf312614bd8ab13a42d2b14d46c5358f15f5ac8190711b4dcbe8b1a8e1614ad4911f44c62443d4705843d664d9abe30c4ad372d62febe8b197f504665490e915f1b65242089d0ea24cb91c2d486c92a9089b8e70e95bd591812dead8b09432f25642b9a131e64ca4a5e12a2c2cc9852b6624af97d1635fcbd94723e2c6a6897ab2c38ad97b4c421623c25825a42af8832de3262dd7714d46c20ca1afe16e6d8c308d91ea4848a0e1f64ad0f0b90814bc5689539c29c204712cc58caca3e2d6242afa6e28e5acaf8408e236d314fc20e3a45b8715f48f8bd0bfade9088d8e95842b45285d0e2244291072c24bcd91210e91729792b23e5bc790bd4dd51098ade23c8f8b328625656d8129256517)
(k 9 28 0xd729cbe90f17a114b98d30bd364559630d95047387d9860c347c7398e1ce8989593133c33d37332c19ce2de618d319e364838b1a6e5dd79091236ba8a09514acda8a1b120db2fe1e92b21623ecc8bd60458c9f92b44c4ad7d10f2f25f53116729c2745bd1f29a8b8479372562de988d117aa384194718650428ebc96303d604a88d92823a48b10f4dc51887afa28e698af867a82958959471a65385190f2bd211311865048791b29a5acb18a4a7618690887a6e29d610d90d9282b785c94e5f41865c94742c1ce5c95a2169b9610339722cc2ac8317e2b48b99e27a964bc31c29c67a5e4c48f86397225e544a6897a7e8d8e192b12b4fcab8ae0db1a50f0ad2422c68f9861830ce6192f1a646c95a6e23e27e9095123626ead95725656498a1623e075485992ce2aeba8ab9565cc9b89baa22c65f4a897926eac84eab6276624a6ac215a36c6c92a2568b8aba62c085b8692c2042a090b15a161484c31631868f84c8d939c46c5c93b1565053114d2423445f8d31ce45d3711f33d4b0608409b2348bd05e9b2a08a094a2ee708cf141156b1820424cad14d43c9d89117a8f84ea622829086719e23e6b9861772763494e11b35c7d89b1b673ade3988d820c85a7648452d1f1b23445c907226b18e71612362b4fb0b72422fd370b72bc7593107d99e28655d0b0b939cb781d95636c7586d90b29cd70e725e8b88d9572de2769095f22e0c142c49afa29a3f86dac21025c8a71b25649ba1e0812644bd1f1ae4dc988a30e21f6a18bf1d614e33d1b06b93242cdb08112f2dcd116f44c33c988e914650cb94ac97073841a16132678af1663a8639571635844997f30a48841a3616642d7d12f3a45184fccf35c1ae679b22361669f8eb286384ab94b2b41cea39431c22f48d897a762e6638832fa564a7163076604c297515e4fca58bd1ae17a8da6e21628e568399d226e6b94111b3642750713b29c46d434ad03))
(br 186
(k 8 23 0xcf2de2e64998657c4b86d94739d1f20e2725bd17067a8e909611215f44858911f1ce538a386d94ea98244a68bb99e61c4aa7240c4b93b1068d88f94726e29c67047d1333c4a8e9236a084189123e61458d031d655ca88a3a422426398d17e4dd0b08d8bd0995249b86798e34c988710753444aa7247c2f5511d642c4b9574bc0cc20d472426c8a98859a20753451f0db2e43ec85afa23e6188f8fb2440f22951f26e5f44d8bf1722163a932236604be9372c240c9088f97d2e5410cf07147cd91492fa242c49d2958598a70bd45ca392f1560e65b87d9c20f4618c98c713725cab9210a230d0b0b930a4847395340c25c20ca32de55c29d0326245ccf12b08b93223cbd3120ce978b79ce6041942ea421024b85eb52254d90e11721032645199e3ac33d4d4e4d7)
(br 194
(k 9 24 0x19912a85869aee1566b88597243c9b9812a2504565434ac478e70b707517635c709562044a85f58922623cbbade2bc344930ad3a48b860a820fb5bcd914a0d71ce6843687908a2945f90f18e8597218242c388af0d26d845ce74dc2e42e48f0ae1a423ce10d92dc42cd11993ec5188ba6e39ccf48409558c5b899126564d29812822c6a885b8532ae7d85e9d22ae2fea89b2958e72f64fc81aa606b94e958a99f69c858c6b2ecc995f16325c959431b62feac8bcae6a98a9b7a6d4b58af8c89171ad571570bb42d3716717664cafb4e12a43c5da761ae2a65d8db12b64c54d3b19e42d510a89766984086baaea0857cc71c236cbb8e74844ac43c2dd2b0af4ec3296b0fb23c35d6327ea985da862a2645131833ac58cd30ab12a1c4c79790d2484c08b71ce639375bc39c9ba728f8b79632166645ea165bcc88db2764b95731254454d7d16f19925ca70a721661c1e9771b639d7f0974ac39c2f4a74e44aca894932639cc499e1794e4a48e75ac2dc5590f1b639caf059aa614e9d92b26e61c5dd5b2d60f4a18bba9a8b86785289b17e2e4478ad5bc85a822a216e41841a1e2547387395e4acd29b22762169b98910b54c5792b2828183c868a9258c45cdb1ce504348d91d217223c7114924458cb796b276bc8a50db1224a84855b2d658c9b91f276254c497922edb839d392824ec5b8e16845bc678bf9ce42d512ed1b)
(br 156
(k 7 16 0xbd2eda53448383a9821ce328ad1530d139c1d4b71820ae5e94e2a6388524c121c538bea92688da92a2b4328712a22e52f07130c3485e85d9175245f4a7244534990c717225ea48d31464dc694b1a361494dc2298615a388692de6786d)
(br 218
(k 9 25 0x6648b95721639ca691f28229a5854b27644cea93117d304d484c97241c2c2cca5e5446649598d21e55ca8b5a0958e2348d721e6a415cb905da0e7394721604661847b422bc6b442d7d22e504528528e26a41c451172748a68813052109097f5f45791f25e5aca998d14a564a69613844bc4849592f3ec54c55c57156988a985635e708be88259c8f8a995e16e484ad15343c2b4e7344644b090b1c25fca39a51376849791b312484559311ae24456599254988d723e4ac9794e31c9b84394a0e65582a92e26c1e4a30959b235caf04194e3645798202291e2ac518c16dc3a84d1d206b21c411362483a8af144585a112f41c305a9043ce91e420c8134241c42d470e90eaa586190b2825286790b124204510836a4650329b20c3194d70ae4bc3f8278cf1d230cc08f242c8f947264624950d71762ac4988721e3044c50b12a47c105592441aec698125e1064b8512de0842a87494a1d45d8951222ac4094b544bd)
(k 9 25 0x1062ce6053125629a8784bd0b5642dcd912f2b2678638af2629d87494325635cb98bcac6244c694947c14e9590b29a5ec8f97a23eaf84fd2b21e47c858e72be29297aa245c24c8792b22e47c6c8c094e908a998129a2f6b090708db329b8dbabe6241a29786717a17a8d92b31a604a4afa2f65f8be95f1b6ac813d530ce30c2b8a993a2ac61d83236c98a1b3e2422e45286914e384488b197a1864a98e3ac276b095928e1ceafa1e17d584b98898e75348f874aa64dc4850729e35221ed9abe1a22dca18bd10231cd38be8acba2cc937236958c091f2fab185b85b9a2988348711b639c5b94d2553f12b17f4847592f1f643c5f4911212e45fd1f0e73649baa209e46d172ec25e3589da1636d5920e5fc31d4312f46c988198762e5630ae13158ce70953329084e95e2a25f8b184aab219c8d8af1a433c8590730669c8f92116e31250d5f23639c5c8b0a9a4dc57c9b94d2425dd7d1561b64c5530e92ce5ac878c4a8660c478b31ce54c9b91f12b2bd594fc4ac1d295b323328f8d12764c4579212a24985e8af3ac2ed1725c1a158d2f322624484d731a5fcc08b1a5629e5f8eb2862faa683a52f56458d3115e0b333c478bd18651c4bca39f62bc6b8951ce46c9884c95f54c5c94d26e9fa060e71b6114d697241cbb96b2a25249d8830ad54c17e56a36262be8a1a42236535370db2a646c4c54d2765849b8a99862945f85b9b22650f0993a447cbd055afa4dc911612428b8a991720e5ec67898a8e50cbb9634ad4b))))))
(br 143
(k 9 29 0x4997a33d511372a62ac7516e23c638bb0525e46cb0a274a59990711b24a8328d917ace9270d94840ca4dd3b05dae64dd3f09a0ab14d2118e49c4e9d20678e2c29471762742ed7920407527e4ed71332565852725e45e49d24e364a098210f1d5491422e49882841d65e8af5443486d8e2c28d9af267421611e4c8d7236384c6979176128695c46081cce919e1d4478c11346d40fadaa6e6c85e8d9124284bc8d966463c5ad712f255d310c285116e2ec348c12621292a0cf0941f67390b22e3aca09b24c47087d07d304ab1711131d4c71721753644ec9bb0a2ae9895f0d75cc34898a8230c810e90c35bc6c9472b631c5ca4210b1b63a8691861e4305590793a4708cf132485490db17927c638e91495dca98bb2747705e481274a89a530a5042694914124c518285513a44e4b70c71d427cd71b21422dc498810e21d4a08a31b25d8b399e1b530cd30752e433ca49810753644e9271c230d212b44c46d8e710b4dc2ed530e749c2b8ab8a312654c569710d34dcc6893ac62ec9093e1f636c858eb1a624ca38bb2e69d84f88b12623cbb8289462f47596309f34c4a8bb4e4d1)
(k 9 25 0x9f2de28e9386c9a63ac1553b05ea6e52ca38724fc1765ea1e17a439070d328e55d170d95e443c9b96e2de52cb193b36269435d750a363452d3f17949d1b08daf270855a260bb46c7d9411ce44c5c87f28e41c70aa216f3a4b18ad13e262a08e120e5449f903226498ac95b4e449cdb0a891e31c5593717244c9c8db10245c4a9862c236c2de5b8e120ebb92709530c365410e759c5055b2929083652727e6c4c09af29231c39d2113e544584db18669449d572266648b8652624e8345311ce2625e9ad0d25c4c29491ad40c8391b27e2629d89d8fb4dc56c98a82226172a094727e5247d8899ce908939860654c4618329271766656127e2769b91b2744ec4847354449c61838a62bc851873a364ec9f89da425bc7d95122e206ac83453152d7703aaee54452c9893e6d99e17116e32e5ea961467d8ad2ae484c288da9e2dea19470bd1a2704569a928e50cab9851c262c4cb0210f2929094b28e9f8a58a593b13e6c94718e54cab839292ba8879312de27cc094714721e2b4cba9655c5da6e29e30a6c937342264a489550427c60c7536c31ca4ab22862ae5193b2b2c6825c9f9435bc9b98b29636c619531727485e8db1ae0d950d211d2a882b4a4a3640c5188313e2ae9d8bb1b651c12aa589e56474af213159cc294131a4fca88d7176276615432f253c58d5344d0b)))))
(br 82
(br 186
(br 142
(k 9 26 0x2165f86717a5bc4b88d94e2dc2f4cf1921d41e8550c324417e718734f428a164b4325a11032cc40c2514212e4892f13d1f6a3858d8927a51c27ade19e838b789ea1638c9307da7a5385f86711a564328a11220925189a0ea2047186192224c538c91545e5270a70e62367190724e33c344a313d264535691615046131c1469e9272425845393b12e4bc67aa21371cc5e8b91664bc9d8e32f664c4b8e9ac627ac89692a28f85791f27c6644845d30209133c5a4490fe484838e649c3a89e92129c49c9f0a7204664e31a269857d0b2561c68f947206186324fb0a8a162dc7520e10b40d2d25e75834c9727a2c6838acaf62768d8b18fe27a2c64b9694bc25cceaa215325cb49d618eab9470e950464dc94dc748eb09e6f450457a9e276719712b66bc4f89728e31cc898b0af4acce9070bd1a220d1f1a65656f16707b25e599072b229e3e88d8d61744c95b256818b794d2829685e84b9d234c3d8510c231c1cc8592b2b268839b2240c1dc4f9912ae47ca319226483947604d9)
(br 150
(k 8 21 0x6b19e29d032de1471611d4b1af22625390725654cc70a59924aceb17914629c618951162f2758d108189ac68479a6718338a71071466795713238475871992ad8c58b09d631c31c317240f6538388910712e46889a17e308698c738c930490bd1d4af147099324418b713e2445f8bd1864bcad98d0e32bc758f21862a63843247342c898c3ade0e67d82ac5ba1645c539131663eceb0a9a8e44c7d94621638d4b0fb20c5789b87526238c1d4679724845f8b315e818578c20813444885d1d634a4ca5609133c4c8a734d3d10b09b916648c71934ac19d5b15332651895b120cec68ad95718eb881cc9584f96ea586718e2445509f06431cb89a631cc591729a53c7389f17254c71aba64c0c9712b655d630aeac638c648b7184156bd8b926e54c4f9932c617a6994f0ce31d4705b8bd52caf0a78f609f34c8f19e39c7190b1724ac5b83d8e726e4ac838b728e638995bcd9)
(k 9 26 0x16f12b22e2569da6216e8f95912b54447ceb0758e623e63a5e2562a2758c927c8d92715310b544b995b28c0c74c50b23649c31d6f23e56ca99852b2b184f97b0735448d82c9c6344939a62622c69d9731f63acc495324e41c8d8c72b2bc8e113118e2be95a9e03ea966c92b22e4bc61cc72be54cac8eb5c438c42d8b09f584ab95b29e31c9395f51c2765bd2b2c64bcb08e12b65c46494f2f251d211470e918634d1f2e20ea13e25c698830b71e46887d12a6c8c34c417a3a8c20ea63889a2e46c2f27185e88d364c90c90d13658508593e324309512e641c9b91f50427ceb0d918527c61a42a689894e4bc9095b20e53c5bd130fe6488594615d42cbda8e2ba7195326e18e216308fb19e17439a3620ca5864864a362ce9895d0c22444c4e311b4dc53d4720e0e6979b219e42c5ed4726e16e908832961e87191345c2ba97890a8e46c2acfb1663a4539d62c62c65dc599935ec7591b3225bc4bc7347c1d62fc898e326233c3381d91e1c66c9073244186ca2e18e7d8e909147c5b86c95e644970bd9222baa38c8a6245ca89212366984c433cc714e3ecc8b322bca894b1c654c9b91b40c30c6886c92a0c347c6988726e5c8bf0c32bc31ca720e17b504e911a16f1cc9b8c30ea3ec6791b12a5b85399207316e0e6518993264dc2e90331d0b063a3e758188a3a961746495b26e614e34ad3d)))
(br 194
(br 150
(k 9 24 0xa98648bd24c539632ae574938579c624467817957456a7a58c9ba1633c1ccfb0e353c32467a0641c42c9e92944c0fb5753d4ac59d1d16f27a28491095252938898c3a422fc838a325649c2fca720638c1a53d134c7063a062ac575131f653c8385694e56cb890f25627c8b8b717e146256639c62c2324911292bceb4f4b342c9592722e0d68389e8ce27c32435a2620418e9e9ce2f46785995a0bd0a4228831564a48594621e7d8b702919215e3c9c21729085c8fa0e2c88679425d80524886933c3e845142484538711a21244c9a61f61612bd131a615633c73b262ba8388591d15e9f8ae96f54c2feb38ab1722bc2b4fb31aa089090716e5d81556710b2ceb0a1e28254cb7a2e15a44c558e32a656c3ea56b08b323a57cb18e322e57495907316674b38154b716f32473a865044c95b53c226a18fb21661c4850f18354c50d7122e4ada5087121326b0a6e1215bc678ab1f641c9f8d31a2342ae8af176a68678e749c31c898eb1c624ea08cf10b4dc49cd316e23a558b19f616eb892b28c2a6c88af9075e45c98725256ca08994f4d9)
(br 142
(k 9 29 0x2f61375ec7195303d5e53d1c660c4f90f58c4898932213758c5eab2d281ea3e0d1534ac81d29e89241c4c8912b21326c9030f49da7e031c814f481af22e45f8e955c3645647387a9384f4909b2ad85ed3d24ed09d50a994d29e4848789f1d6d299116356417958cafb4a8d86ca4e27a46cc88c74fcad9571546949b8e35c42044988d9b238d6f0d2abe4dd2b1790fb1a20b91a61e88d8aa245790ba2f53d1572fc4f90f24e68455c9b86ca4e57cc5ab21721673028da7a908909595c44dd2b13d6458d1370d939ce48cf2166943986ca7e1222e8ac8f264428da117e3a43652b0d94ec134253aa34a264c094f0aa6849f8d91840d05b8718c213b2eccf10f49c958e92aec69915841025098d15e2cc5d85d96133c698bd0f23026c971132254584a312213758ca994d37a53c4ac5d9031b29f85e8d955c33d27564751791b2b480a47d96713e19c519362fc1285d1922645688302ad8124e1dcd9644328b909a1f44a96118d1844889e8b91c4364488951d541)
(br 174
(k 9 24 0x4fca88a1a5648440ce71c633c8b91b3222165b8bd0c29585b972264489672ae45c59d27073a4e59ce30710bb3a51f12121647ceb12b46c1566c8990c2244a8a7e0e65ecc950427ea89c2143534758fb2b642cbb95f242a788797f25617e5d9071d694849c33c18a56a09632f24a4d315f05698e32669a561a6c6831cad16658c751431242fc9f20e1a622c559061574ac1898d10627c9f96e1d23650f0b319ea78e10b19a64885f86ca4247cc90971073366492b12b23e6385fab217e878b39223a4699d615a0fa20cb717a1c41c4951222fc5c85f95f324284ad9c216e2ace910b58cbb4ec43c57cd08a9a36648b90792be748b99292b457d3f05725289850cbb45c2ec2ecc920c46d0310f15f4a4a311b34c45c9494318e3ec5e8e72064fc878c936428cc8ac617a48828d29264364679291c60a4638c91a20bb5ec87abe31a69cab8e919e24463af20bd3a5a10790e2c88c893217a69a3e27644c8ba0e0e60e69d8b5af640c8f8ab0d25dc5eccf0908e6748a99c20e150d0b054db33a4fb4ad3d)
(k 9 23 0xb9a362162c68daf254cbf8afa1e244254749870c699234c63839b4abc89121e8f81e830992b583983d216958c085c8c71a63243d29ea0809b1257909a174148951221e841c3d5045c8488e21413a52b17a5d85d8711d2ac8c68ac8d10f5911211590c234c689a50f487a2e179184e103d1720f664868ab29482f23a4bb3224845e4839722b42e8653643a4bf12125c308910c897670867a062542dea897a17e2e4d117924246c9598e236698aa0e621e63832a3e38c938e920634c8988997624e518b89514dc67a7e4f40f6739921423451f1613ec27a9497a40c27a9095a1d64f8389672b25853b1512524f4bf91f1c227da9068a3eb8817641a3eb18a88389769b89ba4e2524ecac8509212dc9e85e97249c738711c228d0f10f19447c9e9513a431c5d81e8c20688d8cf0452f4638a8a4e242bd8af93b2f6b18639c213b47ca19d60bb18e5e8cf20e27aaf8e72e258d3f07d97a4848f8e719e4f89f9922ab4a2be1a246d3d1274dc66d3b15655c4a46c9370e749c6989d99e24e81af61565ed0b14311b4ecb795b15361c50d5f10f5ec47ce72ae1574f4879710ad59d3712123e34cbd91721eb18e62364849e9c20b9484176748b9204128af17a1c44c861192a08a896f2ae0d2948b79594dc43d6324e17a698939d240c9f6354d))))
(br 210
(br 142
(k 8 27 0xa39b25446754d0e94ec4bca692b1a2a785453b3323449b8c25ec134748a89d69f87517948440cbc8e61fc229c3362544c681ccc717240ac643c758c98ba6f4579891995ec41c5b87123e3a45ca7e06c8aa31c8d9791ccd495107a1c44c8398c720464b020d92045f8b307a081122cc83d2365ac3c84531a1ec579893a42e8c91725d846d7911b3645cd51484664488990e2174c49510c94846106c96e31c5f8c917a4b80a239ac643c388af1d62be30875a7e2c6c69892361562e92f16327e2bc7da0631a0f54d3453d1690e2284bc91f0ba34447ce90ea484534a8b1a27c67a4e050d631665cd993029e8bd1c653ce19b521e47cc595302a92b31c599732062ec75a7e59cce93b24e5a4b8b22137564b88d90c254cd09a90ea6452d)
(br 150
(br 158
(k 8 23 0x5dc43c638a192ab086cac62ac9897f1995e49794f2be858a310248a8643cc88949b254cd78b30e716e6bc5e8715640e6c49f62866454f1616045c82f4fb3845845ba625d81eca193720eb084aafe2745198129e4a4bb9470b22be4096352c52c8b8fb34e54cc090f18e53c7086cab24bd6717919917a488af902124878a332226452ca985eabe51c879631ce6c848a9e604708c20b226e53cccaf258c6655f147604248451ce3844c8bd0af54d031431295e41c4c927e2b4b18a59b20e68785798e688324d918e64c2e4bb29e51c8186c9a23852117b21e11e33e7192906952c41c719462ac54d5f3641c49d27e1565c8d12ce2a6665031213843646183b88f15a1c4c90712e418d911c22442dcafaa67586c9322be15f1762c931324718c31ce5842fc4d8a715c2b4539561862dc71172122818a19672642646c9af1564c438b220e2688e10992864fc908bb2cc6dcfb31d5d)
(k 9 26 0x2e21d638c558fb0e339cc91c65fcb19311f640c938e753c4bd375e4c08839861ce53c274bb564186b095f2b2c689b94354c24e4dc5592f0b7564b8af2cb89b9c22f43ec28cbb2966793f14f15d2ecac8a1a7e1d6bd8a326e2eea584f9435c4584490bb2e220e758af3241769d9710bb44c9b8fb31c53c9ba1e2c24eca593f26e2b28794354c33aa794326ec0a5213e61c9b93f24e6046197718e43c519832c64c4b89670618d91a227d9d5644a92119ea6827650890a062f4cc9811b22527da9e7046182ed594dc49d4b15f5c424e40d5d2ce6049b92925ea19530bb1b259d311311762a68791724e578bc90f22e4bc948ab20657c5e9812e617430d592a67588197b6a43ece151c2964ea562b24fc758afa9a50ca398314d094ac2a19472a6bb89f94d6a458531137302b389593b6442b2398ac976bc8b395328e4fc5855f26e5654b1592be8188786c90654cc593f25e51c5ecbc92f1c64f841a062ce7586789f2f6af895943264709295750b))
(br 158
(br 174
(k 8 25 0x17643c5da1e39cb18418e352c311312742eca325e062838878e33ac0c55f0bf16628ccb85caf2036b98b701b52c3acd14a44a4990bb18c1b2b0ace1764b93f12f2be69c4e8eb256818afb322564a461cafa1e638a9881af67d91b05e9d64a4649671660cf5e4b39c336a69ca39214ec6f4909f639ca593f21e4c44a50b14b38c51c5c93b1c64c5030e92968b8648831d28d883931106b189953c48435e64a524bcb192b2062522ac7191b0a22444e92b09258451976106244b309d20674863932708819530990c325430d2f14612a7d8b3226262818899435fc2b28592f6dc3f8264b1a16c381ed592ac5f90731c7182650f242738a9906286a586492b2742a297931146262878b714341c708e912f39c3a5211660c320d1f0830ce28cfb10b1f69f9760832ec8792946c57c3852915a2528f8e32a624221c8b8bd3244885b90713b50c7191f4ac3ec64a362fe1765fd532ce5848d8e91864ad2f3ac73)
(k 9 25 0x30257d0b0eb1fc619630e3264a886b10641c38cbd929332124af0952c6132cc8c91a22e4930b1a164c46193f12646d030990b3564cf04093658c1ec950bf2445986790621e57c8f917236484ad16e2bc5c97612142c8f8d152c2544792115a0bb254c92962cc5c8651220361cccf08119e418a595e12a148990b7344345913640e2bc8cd8bcac6cc8e11d22e4948b1b226344dca5a4226426e9095e236c4895242244878e12ece89291212e4d88489371462dcbf17940c36591061634c98cf57c1476b49793720e2e4afaf228cb198d18116487ace1921e49f86713233c324af32627e2649787b09e638311460c28d963137244485911c2b082c66192a3846cab21863841b22ac8b15e648b914633d515843589f9f66a4268511562e43a8591612449b88f21e1b2a884c9d22a2b38a9a2e1768f8624d91d63ec878c49d22e4638bb46c1c21851b23e30c74a9a5e84a4af1c63641850f2c627ec98312b220c819a2128cc8af83d8952ec4888f2f454d791874841c2a895a2be1565d97e17e718544bf39c2be6c9632066784ac8198d14e64d5f2b21c43a8971c646c3f93f344484c307097627e5c8d927643cc98759a26dc8184ba4246cc71592c25ecc893f296385810254bb1c2484450e129c384970eb344488878d115a458c320c1c2978e91375dc2f47b11e44c618e721e14ea98a5a2e38c4ad292ce838aa10b20ea596322e47cc892b07343c2f22c8e9132244c994609130c8116340c2c639ab212f53cc70bf1925851b09118629c338b91923ac878b70f66448d9760732446caa22c6186958d11922ec3288a256344578e90ca51c31cc93849d))
(k 9 24 0x4fcbb42c979732962a2af96713b43c54cb596725e2e4a321644c9590332224d312f619c584eb1312e454d0f36452c7597321643ce309796b584990959768385fa2e3162ecbc8e721e4ed4709f10f2ec38d4f1535ecc883da2e93833d27256ac8bc88ba621c67595f15159cb997b2363451f09790b57cc590f10b28c5f8e331c44c9d8eb02ba266394b19d1f66c90f14628e47889b160fb53c3ac518b752c2853b4ac1ec09e5da26bc83ad4f57c5cc9da0e064b365c44c91710652c9390f1b2a7851a8e704c5b060eb1769598b3065e483a7e16605731c792a22dc7589921e4ac3586489225c1ad072fc1732ec458cf2846395f0b994257d0711e28c4e8a789d3442f4991b2ac8ce88b8eb15d1f0638cf27e2dd5f15f2fc878c33161c6a588322698a521436dc584949830ca2ac688e920cac8bc98e252a58b0870906a38a323e41c41c6c9611076dcb38fb23e2b52f161644644a5b162e60e2949a114662ca19b51f62868591f4ac29e5cc8994b5e4a389f19243cc592b0c950d5f48433ab38e312750c50d292f657c49d0711f0bb1b230c858e317227483903674708cf18e3453715924e46d4f08b8bd2b225cc7a5260c7d9732a659cb893b23657d1306751f1cc6890718e53c9497b28e1d53f13f48449ca895f2e658ca98a313a4dcb394b22624e718cf1f642c328909730bb44c15689a96176858fb21e2969ba5229653d1b14b1674dd990bb21633ce9584254718771a22bc6188997621e638584a3176324c0a9e194364a585123e40ce94c54d))))
(br 150
(br 166
(k 7 15 0x2ce0f26386110752c41cd9262a38d916742c51d2720626439946b995b13e2f46795726228d130c73843646885d17a0c23457912a648cc8bd1c260c2cebc9465658d0c71b2b18ce9672b2878c784a99d2d261d6722e43c9b8bca622ec1cd031c2d4921)
(br 49
(k 9 27 0x13eb48c737a6445bd5b0c74ec645710ae13e71842d5b4a427d4b131504c082a879122ac894aba13e34e6c8ca2045c8348711224ea164a49e89113640c6790722e0340c89e87a13430c858a30ca2449d10b1841c69da56216564d90711224f85c89d5dc4a4389032e258c4e98b1322452f1592ba56c859292f24f54b0d907a134718c912f1226c4908a315e9e8990c2604d48b931a5a5411071f623cb98b7ace62c718aeb025c4c6895ab2284d49790d958c564af15d0b3a7ad39a913e504c09592e25a4c58a157c4f5310aface41ccf15d4a5890d119e1025c87d97627c23ca115f2f42ec8399218e4f50b13b38c551cc5c40f22cab20b2184d1122102509a938433c6383d17a2547184e9222b23a86105d92b5653d0948e64f50f13d4844c8af93d1224a46882b1c641c4c8ba3853712902d08f1949481e55d2825a45934e2524f9b211e27ca313d4dc2888104f0591745e93134e27c9113d0f25c82c9a22644f47115d38431)
(k 9 28 0xc761d6f644cc9591022fe559cd73ca595b35e1813ed291812b22bc4f9132c6598958d3a8656d9d0ae9072b2264c7166a08286c09992de38494aba564e317f2deab8758a328251cce94b0b92de5652123c574a102b863a76106b78a3574ab98d312988988b7aba6349491313156d7135214769c5bd592e670c4f5292621744f9992b65c57914157c0e2385432e658c5e48315f22e43c718d0b3a50498b020aa6c9995a4c582de558c7574ac8b7ac67345999d142286718508b31c24bca08fb286b999915d0b34f4a1afe2524c8ac95e16f4ad8b09e973575771730e3306a19415a469d5f07113a57c4f55715e624858a328e6053107184ea62b79435c458d8d1916a45bc41d5927e5a42769eabe49cb98b4b164a45ed9919952c50c489272066489f18b4c4b8af2cd8af93113d73c122b8a9627a12241c578e66044c92913a4ac68ab21224f850a422d26050f15b0e32749490b67470a6e276564a086655d0c729cc0856a0634c42c9d90338d3d056a5e4eccf0aca7a5e5c106789910641c4e86395e2f25ca061c6aea8e28e505a916913ace87195d27c0e3216aeb4e5e49f9690aa174d49712626c84f86caf66c4b88fb52c51c5cb161c6634e10e31b252d9115949c3646381ccc73ec7386ca2e1b24f89e8899b2698c693d43c364a089f30e52cac95b316858639c2b78a393d13241cad9130c72dc49c879171f62dca595e384c89a94a413a42c73093af2bd9311c227c698cf4dd67)))
(br 158
(k 9 27 0x23cbc9221a4c685d83f98639c810ce19e229210bb2dc204b918934432457cd112230c698c20d943c5cd793024dc2e8d33a617a5d8abac217a0c4b0aa220e664b096f58c8d84dc75af634c5ba4225c1c44ac830d943c9b8b90b957c2fd2117b1a6b18909a21064ac7f15f28c4b90315f1a2664ad0e91b2838e62a89085d8bd3ac519a120e42c7394b26e254649c20b3584585b71591646057903a2e47098e09518434b220c69024893220e57c30c1548f03119e19b2ac8313241c739131f657d7b5bc1e46cac24bc18457cbb2de70815c648b91a2bd83d0c2264838c71811c21a4554a45049894b14b3ac698a321e34434c5d91f20c839c666431c948d121652c30a3612f34c42c8f84ca762be7d98e15a5bd130c72ce818859d606357cbb15f3242a84d11f19cc70fe56cb39512c226c598e943c2166447db4e43cb096f23c19e8f9c60914ac4acd90ac31c5bd5f1a628c6c88f2c238d310712be8b8b78bb9a12a2afa421d62768785da8261cb194b1468d83c83c932344708688aa94887843aee11f30ceb12e2365b85da161762a885946236698e70ab57c8190617643c2e52b15f282638e3252838568bf1c646c948b70c91c45586894630c19c990bd26c6250310734c244bb15f154d084c96625e709311847357438411e719223646495e18e184af82620d8c320eae84d8bf2ec384811661c24caf625c4ac70a060b9164348571d2364389614844c431ce1644192708d90e241830c738b718e2cd7b2bc2fc5d88f1462cc978e71212bc5b8811d2264574d921638420c4899e17e818e60a30e2ab91b172664c190f10b1ce399631921d65392f044cc9236308830e23d8d93449d)
(k 9 30 0x13698983154a591f0796742b4e920e2643288987a1763a4a58e30d621c3c95705528c758c70ea1324e827c553641d2e08624082a89d4a424e0242c8aa1d24e8308ba2de858839b24fc8d9296644a44d8772163ec9f91f2e65ec2ad3b484204418ad052284648e90b22f44858d38413e48438963274d105d9b24846385116e1b2308e11861c68392a24227641823c3886758448434d291b2418db88347c5852f27c5ac948a1a8e244bbb0e1069f85c54374c1e55b00e694a564854b12750c9fb1624e50c27d3b0654849fa9a0c9121544cf94d50c8f8a8a5ed3827c7196f34e59c9faa24845452f2528388d93b2524c89789105d8e695832a4e25e5591f09d50ccc895a367485356127e31c979071322542c8611a2484e10b09c2364719ad2862548f8e9242b9836473a865fc978e12e233ca59076442ded3867a76af862c7390b3065bcb596324e5dca6b3a4ecb39572b628e4ed430b497332249d9d47c4a52f1d257c47c83a42bd87495728621e6c83650f59c50c9f15f4bc39cbf18325259cc895b28c42c71a962b68186c92b0914ecaf94334c1cc1d4c71a240c6ca7e98aba0c30d147c388bf27441ca1286ae961674c693707b5e4cc8bd04e93e4089515d544de84a4a110240cc68d326e57c578eb146274bc8f20aa188b087126447c7593b25e27ce918d5ec2749115d1d427d2104089533a57468a9a6c8b08ba6455904a8989d213eb08aa2b41e875242032ade114644fb0523244f8e30e3264488dd8e34c4c4883b4e12b1923985a13e5c9b251c0e8710aa1d2c686cb320c21344889f1d238c5c8511321c40e8d38aa1223aac223e242c58310e95bc51da72be2640e8710aabd8b09912623222445528e134c68349d2d089f9275443a4a896146d5d16117541))))))
(br 148
(k 0 0 0x0)
(br 74
(br 186
(br 108
(k 8 25 0xd7047d3d1934bc5929623e4f89e89159c818b19474ec1cc42cc715695863a9a11e5bc6092b12f54c2acc715e204750e0a7a9b8a893725627c6d49ea622c685b5212b28c7488f1031ec48a3614d26e52d315c415e27c55ade4dcd28a30612564ed5d07352c4d8578c610eb18859661025745f8ab3ad2d2f431c31d5d2a25349e917053a2e7190709f4ac5346b9f611e073604b346c17a3c95310e46c9ba0611e89ae651c8b92f2564c4c09372820c65e94d0aa52cd389793242c08b26497a269683b91e57452d7b2062064f956648a98ab23638cb192127a242418c73442bc4c96313e13e5984894e2164c431da717e154a690313e6485187b12626c4090b1372ccd70bf46c34431d472ace7)
(k 9 27 0x30427a23c5b08f2ccbd08f45c43860af20ce6886093e1a25b8489b61a255868a3611e3eca792b1a256cc908194649c305212362acb48c627a27a819ce1134f41fcdb0e23a4958790db3444f49306d8fe3446baf20eac5831cc8a7a344939590f63a44c9c215e344610578db4f4bca361a229cb70c729a3045795328431c519ce07f31cb49411ce8e8898d11d620c4f92b11e244344af18655861a6e8f88e91b1660994f47489f25e12212257a3e5e8c926e2fd5105399220c31ca998229a3f92103c8db1d625ca70fe2fc3ad1b18611f25a21caf95329e4ec5f91b5e5370a3192b08539a20bd31cab0c72dd3d13d0a757cb49592824b49ba3a16eb789e91b17a146598c94f49688110e47c959632261923883d97a28cc70d118e2ccb192b0c626c439031b431c9913e1927388d9b610e5b83249d9712c651c5e92b31c758a98c71c25189f16e25c5ecc8a9662cb794f1a26089e8b70ee53c4d91b1a22ad4d10307b34475a3a3a82fc30c5b30e5bc738ab16e6385d13e53c4f51b03e8f25194129a18e3f8518aa498a793d29647c7d94126e4ad510c71a220c4b8e91162446b8b71850b0478899271d468a5a46c469772d65c428c29e8d92715e51c4f8608aabc8c3142a684f8c92268583aac21a225a3a971132ac853c7524e4dc6189f4843ad170c324226e2cc638ea8f85783d89c992638991468e82ca821472726385b8af5bc8187d22e4b4a08bf184276638a098230d070a68e716e3acb68e10c9574750c20ea6d8ab13e16e304d117e30c1d4af139264325ad0c91321e4b19592e25848d09baf21844ca3a504250c923a958458a32764dc53852c518c73265bc68a5a608a3a3e4e459d0704d9ce30d130b714636c4b8e746c192969562723ad1d11f24246c8e8b33821d45588d2bc3048b93228e8192b4f412e5a4c9544e3))
(br 202
(br 150
(br 113
(k 8 22 0xb693d2ce4ac9b95b1661a24f4bc94b3061d45197150c3ac438c31361ad5d08f45c4acab05113a4ac6c86d8eac88324ad16e3044188190e2ac9b8791462bc4089123a2c83250b23a30ca1057a860af50cc30a732450d712b21ac2ec9b14627a558ac93d1642bca113d36c53444c6d93b2e6244b19912e24f5796845d13d2f22ba4f4b999d30205abc95b26e5a42cd595edbd09d04e9a24dcbb14752cd08648b2226bc875a1612251864a062cc3a8a127d0f2ae56c3688323a60c578bb17e5cc60d4d13b40c5184fa0e45c2fd130c356452cdb07b2b243d3d0db0ad29645c4f992a08568c34ac73)
(k 9 26 0x9f91318351ca697305ba8e958a3a4e1b257856d3f41c44d4b0a740c27e5d87328635c9589b5ec7d83121e264cfa7a27e2ed0b10b27c4ec9f8af3642bc6c8ca2be42c5391713e4ac2fcd952c42c364749761948e89b51c1d2488398b9af62644f8d11312fcd90749764fc9d0d952c365570da55844c9e8752ec1925d90b19b2f45f9b267c2ed212ae0bf3654b0d9194b390f0da3045d0c328626c958750d942c6d8672ae52c4386195e264344b70ca2fc2dcbd1842ec30c9d16e26c5593f1634ac898db0ce55c2ecd929640850c64a5636c89a4eb7861921132184a39a9192614d0858c6490f13d2eca1af6216acaf21825b8bd17b5c42f2ac9210c251cceb7a49c56d8118301b0e685a6220e3023a57b5345c42ed5929a55cb3860a964f85586310b1cc28e8798640c42d3f30228e5184f95e55c938b697a265691073265cc64d3d0ea50c2ec9eb0627ab19275bc14d1844859b27a3243a89f0e92f4bb0ca59c5d4dc1e46c89ba760e65385d90717a29cab0399925ec391794742ece712721c2ec509130bd3652f12b1764e84f4399762648e9711470c4538b18ba27a2f55909150414e9eaae534c309e8c11423acbd20621c29cc313ac88bc82ed471ce4dca68c122643d7b18b4fc2ed432ae262ae8c58bb36457c684c593f33257cb899b132316e08a11a2ae95910330c5a4ab93f5e42ace70754dc4c54d1cc4f4276ae9692f22fc8e90350c73967262274acb222764c4a1889b3659c5093713ab7a16027ade8583a49795922650c1653d5ecbb2dcc7))
(br 142
(k 8 25 0xaf863ac66f4ab8da2ecd88648b717620470a425ec5ea7a49c8f95b27e5a446c508c312727636c5d9c628c1b4d70ca2045f8bd5444f5c91616d4b885e89e95f176584c7504a682fc5851b544c88a6840ce15853d1511ae578b09690dacc85193d6f4285210b71d4155410e11a23a44f8a1205d500b4c915e7595f26e29c6d18e2dc708814f44f4de97325e16e90ac23a41cca30af49c0da51a062fc0e34f4c489f1674ec818a32b64bc9f92723e3a46d2b46656d1731425d9712d253579)
(br 158
(br 112
(k 7 15 0x1514bc908274a351c31ca710616e29d6f0bd2c2244519d625e5686191b1f640d2b16145c4842752b2bc28e5b8a722e2bc5989115a564959c61a931c6484eade2bc5690312b3ecb092616129cd70ad16b1a15cc2bd3715a57cd3af2194da84eada564c91826145e9b10521042c96d242534c8ade1820f4639ad1a21cc2789730a5646d0815451f)
(k 9 29 0x2f46d88d89934e6088d9260f63286915617a6c8b191f4fcbb9853125b4c890f22e4ac9894115f4859b0e7a6eab89ba9a56c0c44caa223e176909c60bb694ea99170c53439d9b26e35cbc84ea62484839171f643d6f031d2f24281ace18e0c24e855a1647c188da16d2622ec1b32243c5bd596d4344188c90553643649d2623ec87b021562cc38c6396347c31d2b17327438d0325e2ce6455f0a1ade988fb21eae84849d25638c6d9791f62cc5190b0b719236c59a3e2f42f2608e34dc4dd0f01b40d4b5ec2441c50b1ce19c2ecc10ea1fc068af146156ea84094e0aa304db05521c30c9310b23e4c8558ad3242ac648a33aa6c82a88ba96b3857cc908703d2ada73aa2fc518a715e2046d95925c29c324e31261d627e5789b2b218e609931566190b0a715a18e55a061263ac630ab98e5182c89125c6d0a5b4a564585512f42f64c48db4a2648f8a35345d0c10971ce2c68186192b2b49b9172b2368810d76943249b0ad3445f8a30a71a25588f8eb24c2b2609b615a304af10b163304bb01b50b22e21ca69a22042b9410b24bc228691ce18e4c8c21e430c6d859154304b797a0c12f44792b1221c457cad072114348a337a2cc83856973324578993643065588f2c217a2ec2f48f0f644c9085e8aa5cd3b1a75645659915f132978af8c118620c988990d6484688b097b4ecaca161922f51716f34e4c4979ce23e6d87390b1772ec498791a240c4ca3614316664856a3e71aba1920b6408104c91a43243f0d124c4bc450c939c2b52b12b40c36ca315e2be2acd927473))
(k 9 23 0x1b24849d93f39242c8f87491b10224e6c8eaa6228c4f921093aa2508b70bb236bc8325d53824c4328811d2284b9a3e0735e4c1154132a88a5a623a838c6c9072b21d4a3a4e4c44996f2a248485af60aa28cac89315e3ace136a182324242bd9072ec43d3720646c738a30519865784c490af62acb09a70c255c4b8af1c63ac8d96e216344db1d231c4c4d9034a3e42d3f0b48871b2a19132a256c3654b262176878b7a3e13e9b93f49c50c6d8eb2063eca896313751c83841226584518a3b5248451d6d0f23a4859c24e85383aa6249c8192f2c20ea4ac988da8489565e92f1515841d4c9159344bb1310a59d6558c713153431cb495920695a1624e296959c62625442651f46c36a50b220ea18e23cc90793452115112f3ac909c21b6284b71611ecb68b3a626486494e2cc568710c90ad30c910bb40c2b4bf32204f8a22848d9d626c3390317e2b4739a20ea5185b92f3847485bc939c26393a47cb738c7d90b2ce62c63a422764f91b0e62f4b68e10c74bc9f85bc9d4c483835d3156c4c9820b71ce28c5f8c317ad08b198215a1c83999213ea381c4c954541049a560d64ed3110e4fc938afa5e45ca885e93e0a34c447839a5e4fc9385e93e4ac164e910b27631c9793f24e2fc6895a0ea3886393212b52cc92ac27658458d6f29611ec593f2f44c8d12b249d910c918e90844cab2a24e849c9d92b324e30908c73242652712744c06c9d27e4bce73655d))))
(br 158
(k 9 31 0x4cabac89c52b24e43a8b71b60d72649c8e32de6b48d9822ba739210bd1448e85d0990c21e4e10ad1a49b8811222be8592b21e4e422b2224c3087910b2f49091d26e45c558369c21a4538811760ea488c88bd38a6c8bf5b459cc92a20aaa682ba4ec2e94342c6d9171ae2768f94d2366483a97a0bd1ecd915e1b21823f8af1f64384dcbb2725b85d9561442b42dc249762bc2b9071a431c348730ca2bc5683d0aa1745192617a3088f85ea364b4958db16e3043a90b23a1849c9321c11563256d11f564a781ce3a8e6ae94e16605a6d48f98229c838ad1461925591d0ca488a89c218e47c31cfb18236c2b4b30c739c42d0f22e1829091d27218e5b8a99760a72ba608bd1b22dc9d94146c2f46b4d96040eac494135d9110417642cc10c21a43c8931561b63ac2ba58d2d42cc913b38c27696a2626e70825d6315e28cab9a709115e878608aa36c29cd70c25743046d8e68f820d3b17e4dc568e12be2285bd1b5ac46d390af982174b58931562fc5da422baac82e95f38a6c85690f5342b4708551228eaf20991412cca895d25610e8f8598d257c3649b15d45c1e4c1a9a6481b4c917e4b49091d39c25c4d8a698e5b84c8d916e359591461b25783493f1366d8550db07592e5591720621c638d915e15451959244408e211e11e2ec5b8ab1465ac4da3654c5786b2c62762dc8ba1e276858c49171c239d5f0e740c57d130bb1ce3645e86d1b64e4fb1212369b959075a1632429cdb18321c36d5316e3842b2a995e21e73a3e17931c38cb70c728c8590317e2f44fca995b2ecac94d47439c6d9ad16e45ca99912ba6045e9394b4d1)
(br 142
(k 7 22 0xf2bc8ea5645085d16627c6daf23683a9461c41d5b50db15e288d09ce2b405b8a124eb083d5e4ea8972da564d120431c9111f3a44b4d70688da7085dab616e5f8990216c18e94b49c8bf684b39592f4216968cf97625cc9)
(br 54
(k 5 14 0x638c130453850a722ac5688592111f59c4b99235c31cd110b584a08ea216d685195e56432551)
(k 9 25 0x5b893ace9b8c3ab236c58c9b91b2ce53d3b08fb4ac0820ab626ebc8acaf655cb78a8a0e23623ed29f644c216545a54844ec4ed8130e39cbdae657c0e96946491320655c75aa249c608c72f25ec5e54f0e9364838a88d90d10f493a425bd3f0c95042ec4dc608eb47cac8d118e56cb7a72176695170d91d224e47c388a31ae2049bb4a17a708e305545c1a579151264579211823440d0a12722446095147cdb4ecad8bf2425a45396b2be42ca0992121324d920e1a28985351f264738a68bf27627c558bb1a229c1146949c38c184a8a3670818e9ca9a2646c9911c29f85d8d945c3852b1391d23445a4a0a4e1534e4a0a561764e51b0a0a568584ad5129a29c7591b1414e4ab0a7aa21cc4c8d11c2304c88c74fcbd049d9b4ec9c871a8217a87889921364af8fb0d94fc3652b08f1ce44c8d9831b2324b09670c94845b8991c2a88daa8661ca6a42544af8ab2f26648996114162ca994f1ce2f44c84ecb0a428d93f1b68582ecbc9b627254d7318e364d091331260c1cd2115925646d5f1ce272c88c88ad19223c8d8e31824ac38a828f8eaae83a91727627c409131925e4909371130c10ad31c5d8ea226558bf26e0ea518534ab18405d32579142d0850d672262ec409372be3444c8bf2f41d52b42c39caf0e70c92763a9170c92ac309c63261f659c4ed135bc4f8282b787b1665e9a509da265d85e9d61ae4f89da5628d530fb4dc4dd070899762ee9d8bf26e18e575670bd0bd31c304870ae17a4f8611021c468a860b359ca0a9a858324b8a26204bb89f21e3ec42d375e43ac898ad9765351710b1a24ecb393711e2162b95322641c578a338c42c574c71921845d8bf22e41c7486494144ce714d2824ed273642ec2042488b0bb1e47509b0fa1249b93e15442c613024e4184af2dc18249c751921c62dc3927e26c6b8991a22fc5e49310b29c5585195e2f2758bd36d2d))))))
(br 142
(k 8 26 0x38caf0e331c3893d2dce331cab9630fe4bc8187d97a16e6d91b24e1c431c719460da1e97222c39c6892e17a4885e9a617a142638b916e0f2299711162b26899e11f2065c8bd5ac4ec8d881b261744f93729e25d0b05397a42c7187116e7585e8859463accb8e720e2dc7185e9a21a2679c20e71421844f94649c979970f23844b95919e3aca887395e34cb8932039a422ad6f14125c48503132132b895116d4bc2f5590b9344d90811373842bcd12f247d81)
(br 150
(k 9 29 0x41cbd264478eb20e45c438833243e89b92244c42c4c956192a586b93e07098e8594618e264e705ca16204db0aea165b8648bd56c40c3ad8b0a092b30aa993132662c458ab13d5749b9790fa8589ea726092714b11331d6f13d2f24c4b08c96844f451cb92bc53c9897928424c5588f14e03996e859820c1244e70c7664305210c940c2e439ca316e3e8858e772431c9b08b122578608c7684304489b638454ca12e227ce306713710b4f5031b61923843c89b22e36c4f8912764ac559c60e657821ce35bc38cb196e15e3081b4e317a17a2ca721d638c898a325e58c40d0b24c38d570a749d8d09103698e51c9b891264959311c20c4b892117a172408d70993ec31c8b13e52c3087d1426784f85984893613e5c8ab52c4985ca5635c2ac7dade0e652ce706758c5bc3c9852423ec498d715e3ac7391615e6385c4c726444c858519132f41487391651c26d6f08738c1cc930e726438c5ed470d7264b78c72dd5d027c81304a384d1ae4847392f06444c7d8ab1ae4ac3e8bd3266785bcc99790e22dc338e318e39c9794144c3c88b1321649099214b2cc6b88995e39c28cb71c6309b209f364498713222e40ca6c91e4e4bc89927a0e62e41325c84b4e44f92b33c60ca39421391b65c8c113433d810b938cd3)
(br 174
(k 9 26 0x9c9b622c4ac899562dc36cb312b56c4b93b0a73ec81828d1f09c9ce939172ae324959c623e97847d7b2563849d92f29e57c7d89f1ae2ae53a8e2561229892f42c124468e11665c46b8c913e4f450a4213132271afa1560ab38c9714922cb18fb1ae1ae9e8b728e42d6f3048d8538b72de2cc608b7932216558538bd6140e319ca30fe5c89d8a71560941fce725e57ca10b717a288bd8e151c484bcab26385e87185ba3e29e9595f15623e5e8488e71c63251b11b384c713e1462dd0b24c3697226c419471f618470897142166d385c8aa1425585c9221471ec4c8a107b1aca70a15641e45097a42c284a30b922c3e89f33c33d5109586785916626428cbd12f07465ca74e49386d1ae5c89c89c9722cca699b29623eb18d72a651c7194206c5ec9f0bd3046892133e6985385397a15335d0b1c61c44ec990bd1c654cad96b2842acd114129621c6b89da42264959921ae1c66492b2a636d7b03446495631c7db6a29c244e325657c6d9532b2264909515c42f49885355f1f65051f4e44ac2f51f25e5247da8e1424bce13ac54c5c86985e8c116e1acab2061164d91a1721e46098e3365c438d0b10e18ea38d70832acac88fa9a074909461a61f4cf04f8732e4b309f2a25042e4d739c0b34c4ad94712b3ac63897aa24ec83863a9e5e81d0b8a6253ca89ce564505850c15e44c4cf0e24885983e96f1569894d24264820863a1633c6496f0fa56c609590e253c58551264d9)
(k 9 26 0xb9344154a138c46c592e227c44c6397a272758898fb11738c7593b56c6d4d30b72da61451d3729e10e8b8e720e46cd90d10f639c3648d1e45052107193e40827ce336c0627388f9b64c839cd954444c9c8812fa2ac4c8e7236226718870d117a6d9532824849312709b28c909ae0e30c12dcafa625b4c29492a255ca7851a4254c52d3716635c51d030b939c52c9913731c28d1b1b68589b871a42344b893114b2f4a89922ee504b885c8f62f44e428cbd34c858d713e3441a28f90320e0fa98921364cf0298249462f45311635c8d3042ccc705212e144c90b218438c17a2ad1f2444b8e725620caf0b31ae23cb70e315628c2cc9124c0c72450b26c156609a2091324908d106b1ec324ab1b639c8188397a28c758b729c324710bd1d647c42c4587f0e31ce2dc4bce129c488488a31d635c8f0a72ccc10d124c3890214e14e23cbd0af2dc29cd109122c2e8688ce1667388310241c818819463c84bcb312f29c9589b1565843885910b2dc47caf11f15e26c9b89c96640ce308995e8b8932364c8344608af47c719a60a72444c99e25e25e8d8146a48b717a345392a66051f21653c5ec9ca061374e5850934841a655a5619e2f4c2851a0639c6492129c39cd70698a989e525391a20acc083d182614ab9216444e43ad1b2c641c6484ca5635c90ade2162dc42ca30fe2566393920e27297863a0616e718639ce2726789092b1a2264459921468d829ccf34c7311f20e46ca597b26e2aca08e316e20e7394f13b40caf2e53d))))))))),
(br 112
(br 98
(k 8 23 0x791413325544e5610941697d0a7156a285788d08b2ac650971469b82ac6d8452aa27c3c81a13e1f4a49762482b8731122ac8d89328a2ecbe8490fa4f5150978652252d02b84525a1442e8653ac5d89f15628c3109f24a4b4458eb28213e909790fa1564a8510d22cc539712921e82f4ab076044b08590ba5144582d09224c4844a912194538691662a89b8258a48bb24d1b0931cc539221221745b8792e24542445912a4c8422ec268952aa56c3c8972c2194759a11225acc797d2160ab25c25caf06b28c4c8910f216e264730a329c67aa64dc2dcb32667b85989312a12a5b88d8ba29c194bb28e668578a3153236264ab0450790923e896149264b3093156468b58af14633c4a93f2442dc2ac935f42cc9083910e4bc6789a156254454a351c2ac2ad3f0f6084498cd0f22fca184d15e2e85788d16649c51859932aa84994e0932f45984524222c2ac892ecc7)
(br 138
(k 8 23 0x3352b25e2b64ad4326e1268d8ab28a186738a9a162247b8aa9853ac30cd70a133c3ac95a3e1d6968db12d2fc1146689c8fa1944497666428aab82ea6e06631c8d1455cc4cc559762167385da3e2ce3289bada1612ec5189b9662ad2d157166584b98db15e4a8aa99a1f42365d8bf28e47ca1869cc73ac24cdb11b33496a725485d84094f16649c5d95b31c2544986d2fa2ec979472c2668db236614ccad217613446ccd17e4dc1b47598e30c5585485492640866a3e1524484916e264349693026b53d)
(k 9 34 0x2a4678c70a926c2e8871769e83d88a0ca6d8b71861524581515629c0ad1b65da7a1149685d97a2dc22cc70bb2ac27a4999925a99854a3e18e618568bd1263988590e29c3123292e408b383095a7b824c2cd3b16e29c4595212833ca927c0a72f56131233c638492764e44597d2f23482a46109b1564f4b48490665f44b8a60f66786b9161523685d8ba2fcbc8a715a136618b7224149764d8772563ec8d8eb04218c3485d0a92fc4385e92e3283308122c47c2a42387b12e5d88713e0cc7909223e55844986116678a70a92cc2acf72fa2dd8d0c68c70c7276624ab98523e18c6cc694f4438ca18e0a87b2f230c7b9221854e48f98127e39c8596932a2363086147b8598c724c4dd0b2c24fccd53431c2b4cd504434619852563ac5390b2c246c55b1a23e42c7ba8a36c2365485495e6b8298738998c724c538a31753dc6118d42cbd25407b8cd684b58eb1ae31c9f92a1544087d2821344892d2926949e87919e194611761a8368c69b51849905e90d19e17421a5d9125fc3d8a912a0d4224c712ea29420a4ad64690d09a4e452426cc71761323e814c251744f43109f05d0944d08f9124082ed3309920c770bb15617e468c710221c1505d0ca2bc5f8e628c2d69d96610b194a399a23e2ec6d4af11422c558bf1b63ec518b30f6604228cd0a34e49586d04d4f4b72a45c5a108d1a4234e713923e2666040ca31d753dd3d10b534434db0db2ecb883d0b59124e45994707f6243c89f05d91251c309b1272524c89891661284551431ca70a913e604de93910621c5186d12e204ba96e5e84f84f8ca33c598129762044492201b446aea094578bb16e9e9392f4a68393225f4b89450f25e44c86a2d62a82ec892852502a62b4b30613ecb092a30c758bb2924f5791492846d84917e31c4f44a91a2668689124a2ce254538f721a0345f836c5d4941e9750953349695226555)))
(br 144
(k 9 37 0x30c186186508c22e21a45505d8d23088b06a30c3897128ebc88912e2cca086d33c69a8a27c5c4a922e1f441c204a916625c518af18629c998351127385684a1a6c68224c322e284504e731a34c1292a2e24f42689f1a62bc598bf11245c3914514414542c679715e4518af21a0949e8892666d82ac6d97656c7b88726633c348af1942546391a25ad081ce5b89f10e2246987318e33c1c9410a226c5f83c8d229c59a8a2348b9270ca25cd905e4c326e584b791b15e284bb10e2a45688d14e23630d0b34a56c2693d0e73648b85d19e668618ab3326d43e90b10b51430c9f092194334cf16b46c684a90a92761243c9571466d85598e4b4c505d8498ab1b23dc651a62b5451863141691704a33c135a12e43dc4a8c726629c6982506a2dc6195534222e42c2693d1b25685504d28a5085119eba8558468bb19a2a4498a329a678bc97e282628a288592b29a4348395649c9b90f12e63c518559d6256699160a333c93aea05da8a4dc568b93640d0eb12e2ec6694e08b1cc42c9724e236668a90c524c5f90f26eab84eccf1d634cc09271767d80e6a296e3e8a28692845349e9575a428a679372ae28428d7109a5d45c85f90245cc686798a18a2dc518bb172204fb58445d550b35cc3143c93319e2dc34c5d8a94ec1543d04d1248595736c46c36da50db4f4af1372660e63354124e624d08811562e4508a28891242bd5730c4f44f51b07907221d4524e1765c8b312e2360929e8891066789b94608a9982281a31a3e83c89e99a24c598cf29c2a83c8cd30cba8a093d156578aa90729e4dc3f8cd12649c998af12e126558579462dc504418cd26626d0b1332ccd914d0c35154739ca5)
(br 160
(br 98
(k 8 24 0x16e5d83d071073514a916627c2766d9671332dc2ec8b17e27c8913334c0ae5b9b228c254af0254fcbf93909a5ac998d3126a28a28ca28a8d83d0aa1447d18d09a8b84b8d92663ac9d8931522bc5198e0a25c8638a916634c5183d0e26781291a16e4c8a2899172618174998e61fc678d90ca062c288d2922a42891b18e6682ac698aa5f42a4cf146185144cd1853acc684b8732dc1c4db0c32bc5e83d1b222ca5054887166264558212f48b85e9b633461828c952dc45c711721352d)
(br 158
(k 6 26 0x1165da3666b0a3dcda82499e166288d302a8e2224ba92619a5d4af02a2e42cc5c8d317e268668d217e0fe6685555417e33ca91640aac28d36b46194a2ea264bd0114a50b27385d11a2f4678ad364208610da754ca949)
(k 9 38 0x6c97a39d4512a36c698a297e0d4598690bd28e234450890e434c990bd30c2365299a3125c86d14509b10b2dcbb1ee28a639471861cc3f8c2b5224cba82bc894ec951d62cc5486d2f45188b03992a3423495a0d22283191a1123dc858a315234c9919a2e4224d906a3087048910d2944c8a91753349686d06a2dc1c98d0840a24486c94a3345b92d0da234c689a1ce089186318e71a131c10b3358d2ec5d4311a64fc5292a19a0f4d917207a19a6c9170342fca90a30b72ec738c71a64fd2d0da0124612ece48c705a044598931d61943f9672765e8b90530c239c2e9b214a1886d15a13b2f4a91a6a282dcd919a254968334a539c450298b71f6449a11162fc6188d0a92945186d1a61145c9b61662ec2ecd911a28c6b8d30bb30c14c6115a186d092725a1863684507f3344d1813421a9020813343f82d15e1743683095a49c2045e817a449522b4be8b71cea28190811126680d2ec468289322e40892f4651340f719a4346991b1843989305a1142e86187236c9501a06426865172318c684212a2ec310951321a85e8b313e2dc568973659502ac398d22cc6d87f1265e89711630c3d85d0ca5d44487d14612a112528ab13659c45830ca50da25a4d8459d619a63ade0c24985b8c30e446844a76176838294bb36430cd32043344345c4c285d1ae364cd224334bf0d91a49c85d9b61f45e8a2342568aa28a1bd515853826b4189713024e4938971466542c90d19a2a41362a419ca5272a28cd1462dc8915a234a486d132634cf1451452a48c85332a22c3488d05314519a654c313235c4591219a308a28812e4294db08a3885c8cd2925c45688d5545142a8a31662b4618350e23345c88d13263441)))
(br 176
(br 48
(k 9 38 0xaaa765acd08b929245c42c42c8103d51c9509b25c1cdb516b56c2082d0b71343d976142258c692625a7b8b915a28a0f4890558732544484a28a0a88d0da2644b49390d23651846d852bc68457aea055684c718511455c5698f28e4ec4981504a1b4289891724e444a7a2ea284539392161a8a92f45548b8af4546984f5a12aa45c9684d08b04a976084ab0ab2bc668d31a451d49152244c509911512a2ec2553b15e1e45084a93269cad3224e444845481684454211956b41c85111a32a5548a93d0ba6685082a12a2a86690b2ce2340a88b2762ec228a15240bb514c483925a51c95146604938992722bc229752f41fc6397212a2f4398911762bc5b88d314634bc89119a264aaa1a61825c9d8af09228cbd05a21cca9850bd2248b8f70812ac17a9d8af146614ba9170f61242887211430a96b422342f4c50c34543149d88b28e43c991944542ac49a9208a63d2d17a08a2a90d29a5140da8a90d134515891476b42a49d90d2922e4128350a22444497622a3297533c284518d315e2440e634d4f18a61cca97315641c95840a8e464950d31b49e8698c54545242bd15234092c6a1a12aba85148121e22c488cf11a3148a8491942f45d8251422bc628452e4db)
(br 94
(k 7 24 0xbb1a4449896344d0a53dc048c75144a81347bade2244189a0a644844b7a3ec2542d2ec4f43516714a328ca8220f22ec3dc858b95d49d87227a194ab85d9ee0f44c9753022d86d25a0bb23650cad9471420f54514e4ccc724e4085d8a20a997650c7592a3ecb88990d21446392d04a1b432b0a2ea0654f4298cf14ea292d04a5489e94612a1343485108a5249c93b0ca31c5d82525a1b4cab42104578c5)
(k 9 33 0x14e2ec9c87f30c0aa5da764f4ad29224c2fca90c33348b8089126568a71762448108155c229a92fa2e4c30c32ac8b816e2290254a2a2bc4dc2a48596e08a4dc9992b2045789119a20e4382ea2e19a858d089a26c524ad0c71b421c8b9260aa44a2a31a869ad115554c30890b422ae087f07a45cba8791ee6b48698503a55455932382c494217e143204868950924ecc31ee0e4176619122bc650488ab16e25466a2a2642a8266ac95530c229793422ac30d0b04a986ba9890fe434a10ab1944f53b0a12bc8d0668c72dc6904895908a61850b1a1a4268b7276434129851125141c88208a99a12c2284d0ca5c48688d2926193b30a176a283922e174348af1522888a83494906a0b42b98d2f255cb98ab2764dc26844a1a624a13325c4454a90c31942a53d35a0aac08488cd3022dc8d05d1445c8392ea0f24c99e1866289d85f88a97221c4685c8fe2dc858a72044b8329460ca3b8250a91263686986a1267588a95e284094890a125462824c4f98a114868b71022ac4b8af1a4249b6030c892ec9e8c51eea28859a131aea85096e1452a48692708a6782a443d712161529d88116ea283b87a2e4112a28921144d07917e1547b9172ae34c628cf24e25c690a114720456c730bb42caa89d98a4f4204f71461424b8a910d28e2a48584512a49b1e09d97622c4390b2ae6d89724e2e421a5098633c7b86db0a132628a31520d21945c917186064514b32161442289524dbd0679ee2dc5c9271520db1dc811a6ba8508b733443430c5f899152448ba8a712e34c5da7a33cc689331209462b0226e314288b71ee1145491b2bca5)))
(br 184
(k 9 33 0x668678ab8db22e5545986292b24c23e268971265b8e6157514928d719a534418b305a4e4228ca5483c84fa6e4685d95e14a514498db216738691372242a43d0450b222c8a89b0fa2a836cbb13e3347392a1150ee2bc9d8951748b90b0d20f434c4fca911f276514bb0a91142888b94a2bcc509314aa68a31ce234ab06288a6c833c235552fa1947d8d71a63988912a12e598af06998a558e715523e39d250a55349906508f94a2cccf12a18a9d9392922cc3d83d89a6785e28c3e8532321523b89b0db145294bf0a529c3ec891d60a533c519761664cc4993b42c4dd170891b652485895132454e709b99e554879533642ec549561b62fcaf244254514910aa8912ec36caf3422cc468392a44c8679b228aa4a3619a1b61c47b9171562643c94d342224a54342a439c991564344a90f31c13721a3893207f27655caa8af1cc668a689927620c4d8932f2998ac94d4342ed4519321a176a292252844a7221a3342a91a0731372eca5216264ab18e0e48a94930c07716e334234b317e31d1524a1149d8ab2a41a8678db112234aa8c316e244c506691a1f4678e718e46c868511b663454865292534a28891e425c690aa6841c88214a0970ba5bcd91860ba858a489a2a48aa8a2344c861aaa568bd02dccd42c978618a4a2a4985b8ad22412a668a9266534650cd5cc2dc63a8a0c730d5b14929c6d8ad9492ec1761ad370a9514d08aa93229c254891454bc4545da927381265bcad8c332a5d4b492a668a712208a548991b69d8524db1152b4ba83d0aa8f86d98d49403d97622c5689913e1e51f30c5581f4bb14e6d8970c32dc2eca909114634c7597e1ce66957294276859493dc0a507f14c892a44696d2d212e2a8a32920d44a97a0aa9328584189b0fa5288905311f29c3f88912e2345189906a194bd0a545c2fc9136481)
(br 192
(k 9 30 0x9c1491142cc6d4542681e51526e25cb71a4868a4ad2112a682d09ca2a308db06a5d4224a51521592241691b21a0544696d2924e4518c71521b4308450aa5e830834ab24a8114cf17a36c449754b4494ac8a518eaa822b1211a084d91152aa364449321530bd5d4d29791122fc6186c99a2b2c58bb0f614e2325b8d312e99854d3d66427ea9ad25b8c321e4ec5e8ab12e45c22ceb17e21e5d88b9b21752f5991a61b22acf74dc3345d461a7abe8a98a99b2aa94a6545349e8a32ea13d0bb2f5592f658c4f54727657c30c85a9a1ce9f8cc91f16654a6e176be88f9b650caaa4a0f75345e95531a868364aa8d313d5a45698d21a2fc6694a65417aab8cd2be39d252da8d8434b794314646d2511a724ea9a12f22a43689f1b6134c68cd1a630c56a9204c94d0fa4f43d31a5d4194db0da1d6468364bd39c5250d2aa9285488a334a98d31862b46125a2f223e1764486713ea696d1850a9b0a5e52d28c3f89714a6d454d591595d42b4d321a26e1fc4c98d13e24c528d71a647cbc9ee5548d92a19a5544dcbb1ee1d69e96f12e364156a49552de25c5994219a2ecaaa3626e69850afa186ac85b85594646c858b59765bc7b8971b2a98db45411f1125189b30c328eb1a646c5f8508bd2ec2ed250bd3645986194e17647ca694927a614d28350f20ca3684f51529a2f57508a29cad0a117a3642551516e558929ee2aa5498e408c5)
(k 9 36 0x2921268a95a5d439d5512a434928db2b203496b0b4a924099127210249b425f4322beb0a2e408a49a8a8a82046ba9233d0b08728a4ac7590b09a30c518971b20d4b496e11519e6387b13e0b48595310e0d410261a920e68b8a490b2ae39c9c92f35a5584d26eac94d0b70451846797d28e27c6188909a0ba3685986d1761ecde9a32fa2dcac86b13e29abc9021c52515931a45c3d89f1261026ca1a0559ce4095211530d7506916e30c524615540e7216204aaab22aac293728a45d150959455650729a1869c9d5152434950229b22b2d0b120559761b48b9022927389baae30a67873a7246c5cb425f4a2863abe8a94d05a18412aa28d221633ca398d0420d44d8a90da20461a4a28a2da348ad31ac4873aea1494aca693921a39c4d145225c1033c46ce71562bc4a9b52862dcbea2a4e5a12ea1849f88929a292928a4aaa112869892346841b49696d061292a28d25d4ac881172554db28409f29c5d8d26283903289511a628a224a3646795518a4c845c8130a69461440822c66902618d319eac9450321023c8990d96241e83112509a488a292a1c41c83998a18aaa8a9294634d098906a494564a509a5e93d06922a47c5792521a31c618e71562e42e82864086914942c1a4cf36a2e4be8b70b70c708a2e8969025d4aa8711220696457d1a142c5cb5a2fa555d5024a7242caf9692aa515851550d24fc5b93912a468409528a8db2849d886945294494878a2094c48679592fa4c8bd0724f5b1))))))),
(br 116
(br 109
(br 93
(br 133
(br 115
(k 9 30 0xa750c9f8a713ca39632be08cb597f14309f90e598a10f62e49e88917c4cc931161cc1aa5394124a59ca38b92de24cb5b1614e5185393a2fe878b70ce27e48c5949291d50ca69471455049890527c5ec9f9331422e45388b09f21e4e88e0f627e598a6092a1e4c4299032c65bcd389716e28a564b7a665ad4f12313ea39412be3b8a182993d4fd1b0630a62e47f1412e21434cc9299f09f62d052222d43188b1aa27422c58c9f0fc1214fce192320646c0569fa9ea190e246494988610c624c1f87730e19c295332cc152a189314c59c5995d0d52224743e86708c3b87f1260cc98899a0a22cc58535bcbf08e8872fc598a324227e9184f2a61fc242af95928224ab38bd22247448843a462bea396f0a523a51c17d5f24a5fa861cc879060a79723d8be8875ac3546714646c444832a62dc5ea4e0519aa514770be14120a2f45a8a323629c328a6a98873860872362f94117224c4e8a32dea18b787323619c3f9ab33e49cc99873365ec4393f28659db314f16a2044887b0fe24cca8a72ce51caf9a32f649c8d8a92fc5145c8d506654c5187329a9181522f96f50cb3810eb294a354608b913a565530d22844f511087474142295532863543297a51c2757115329c50c9324e21e594538530fe51c4a8d526210e9394641a3e1162544995f13a1548a92534e6544b87b14e2445c8a113d28649c988b34145b82285d5341f51111b2d41422925390215ca788da1e12a5a8998e616a548308ae912328bf9665e84894f0ee22493841b1611229854926232598a790e13a21cbf354d7)
(br 143
(k 9 28 0xee20a938ee484a193f246a995107d2a64e85c89511c3383b8e634a8985b9430fe254830a52425389392321e6b84e882972628294b924eca84fd5d20a48c4492125e478479050a52ba14a419052dc23c548ca21eb698710549c13a829ae1028e84ad052225cade1720d354d3132e4bc33959286928a085eca1a82a98a7081474255111674644792315353448c7f242495851031410fe464ac8e1222484a38a750c4791d24a5f851c9d1725a8678678a99ae51d0f18634c2949d28640cc387f2d24fc62cbf0ce2325385c98a16e70c6786728e29c328b2abe2fccd96918647869a4e1c25aa7a27e20c3d8d321e2d45353113a1943395f16f35c64d3d13f2bea183e88315f2866b97e0a62623b93e16f13e9fb0e10320427461a7e1069194e0fa1246097233665c3b94d10f2dc5f9231975048f0a7af65dca69412f230cc39232da4fca98d390644d470d320644d6706b97b57c4f8a70fe5e4cd8bf10e19cc39471590a528eaf95348c3465ead22f6b38a6a2630ca185ea0692821c41aa64f45c93f2865dc50cbf14361ca39674ac40c53cbf22614f534b714133c384d71232f46ecc594e50d2f5140ee4f50f10f2745f832a822445c8a096a3144bc9514630e24c595032945c4438d733c18aa0a4e0a557c4f48325e34c5f89129c28c878d71474fc4f5531534942854312557d0515d4451b08311e09d43c7b1721fc57ca70ca0951a444a3214e4889f943232438438a2912464b504396e9584c50f10e498538b728c35c4c55f49c514408a726224c8e89129457c57c9d25e4c4488770fe48c4797109d24c8787b2fcd5)
(br 135
(k 8 22 0x2fc5488712a2842628892f27e4f84396e17e41888b020ee2fca28a92ce13e509c253429e59a3a256528439aa256142a294f1aa12c8d88b15327a4397a51c4aca786a9462fcc18518b34cc2fc7d1164b8494909492461444f88714634c4b8b32b20ee4cc9f8b713e2cc4ba223854f17e0b32c2a485b0be2dc50a0a1668c91e11b17a27cb309714627d2b0a613126669c699531723842fa9e1cccb91923c4ad871a351c9788324c1aa4bc932224cc959252a44a8959124bc3e96f31e18c308d52a51b2a25e8438f61aa5b85987a12a2a8499162444c44a96a12a3b8b9059a5e4cc1745ea7a4ac4984cd251214ac1253d12a408b928428412a8d96620c4792e2661aa3852b16e4f45994d274d7)
(k 9 34 0xd527e554ac93327aa790525e0a681824549043a3649421c4e9872464bcd544495a224cca284cc9d40c4452f08325c2882741689757c911122cc4f8650ba3048106928aa084e89f14e2e443a0a20a54834911474bf027e918d24cca98a31522e43f97120625497a92a38d198624e4949993128e4bcc190529459c4b8d522257c8f0a706297e4f8c11122a4618a53845b94d0c58b307e20c32a4e5bc29841a5654cbd0a98ee11c6988344c0fa2e41dcac9025844ea4e5142f52b0e65bc4451311e50811e14cbd08f274c3a9e30e5991d17241413aa28b910e898550890812845c94a14a41858d6730e25d8f1772ce2e4bf09d49c4fd1504fc9d2042a8a12de2f44891b444cf02665a49093a0928885f2a29f8438f2144a091d1c21824888911b2d420cc50d52e41f8829522425287b2fc5994718644c508bd50c57c29c12ca923c4485396a152b78911722544e84a88f31e508448be11e106bfa0614e8285eb0e0bd44d230630be9583b97e1428e88d9312861dc9e9af08e274a99b711b61c18c9704b8c5a86eb8a935e61d030bb8230ae474a09711822e49888b10e2445482197766d43077286918730a61225989e10350cb089112a524a093114e274a998728eaf846d2333c958a195f20614c2d82991e1cc205232fe9982d8b1a465b89984f5ec35e2d9875bc08c445432de4acb19830a64cc7091d0c62cc6797ea784783394e1c24449728212e5a8a913a266a4899b5e2bebd8b79662f6226b1a4617a4ccb704092e454b18c32ca62d1b0972fd2f07f2464bc29cd511620c2855f07f40c2245087e0893544196a1aa5485a8a925e3289299e1525c840aa619e4e84e97e25e618419112dd2735c08c0cca89ae30cbe8a10e61ae30e284a98b90e6548be0ee4f83f8bf15c698a788e21c25c5f9660be2848309e27a2845349d22a4147086ba224645989f23628c2384f10e4782d8ce22c93))))
(br 115
(br 143
(br 161
(k 8 24 0x27e30c498194a51fc2d51107153c284538b713a6b8a78c31ae4085fc5129a1845c8c11424449e83f94e2f82f8950c2244348c116a28424d1114627c1fc4b08916e618d706c0a2534a528a304488d746414a1225c93d17c204d7142548528488d73552703f2e225a16a3a248711822845c89129a4746a85bcb720c5a97308331cae8868a648c5753928e09e29cc316518e484a08a116a8d82dc8328d3b0a5141484a28911272e28e8690a53543549d0aa242538a087128aa882196a24e2945a9071ae5188ea4a24c6182a8b944414e518fe4381e4a5152204294890952d4224d71212845c4a70a31520fe5098e5e8538910911f42487f266444518c105f14e4a8609862365089397208613aa897e24d05)
(br 141
(k 7 21 0x888a50a102f28c88a4e1866386714e38651c979b31fc1aaa996713a414518e6222c9838a0e2fc282414158a74fc5953b0ba57c348815cc1fca997324c414499bb13a4849893927654ca0882a7a51533034965294448a714628abc9310a094a908528e20bd204c11228c84594120c838bf14e14c43cd515f4e53b16a5b48a8a12662a629d0507317e5754915349c414b885d59c4cca9a5e2765054708724ca9)
(br 145
(k 7 20 0x2e6339a713e0fcc482b119282838c30672f42a45d0d24bc2f4a692f1ec288a2a687b1525049894a174608a1098a8a4586a8d22de4f89f8896ec2d45e85f31c4e96e1aa14e5eada13113b514b728264c5c8a32a621c549492da1ecdd8a0a0e4bc5e9023460e635c9f8a75cc438831fc53511)
(k 9 35 0x5b8ab28a19c3e8b902dcd78e61fade13ccf85a8ce0ac258b910e0e6a2838b0e31d731dc5bd5f0662fc2189f14629c2f9a701f8bdb262ac9f96f1868c86182f0b664cd98c117a1846386715628c3e85f14e5b89d20c28c47090af60bfa8a339062844f89d16e2e663843a1e28a9f9a774c156399450d261c9f9510be2445f95f14e182514af8bf14e24434851a3211c8334e16a6189f14c13c2046708e22c8285d3a62425f8a734e27c2f9521392f6d39ab33e19cd797713e41c5b99302343c2f8bf01614c35833ae65a5a30c30d569d2702f9522424ecb7829b2618248a324b4294549195041521c43f10514d0f023229a7e2f87705630cd393d10e4ec9286b2fe6384b51928c43cc98c32624b492abe27a8880bc1f8d701627c1dd7728c61851c9f18629a4e14649c0593b5ec05bd3b0fdcf18631c15afe53ccf82709e0eca391124a5acbb8b5a7e57c13d7b08b12c2321f8c31ac28c5314eb984ec2f8e65ec8782250f1dc2392712a17a3e813f0fc8b22a2246aa765ac8317151c4fcd713b28e0f84ed4d0fa17cb291512a28c93849ca33545305090617817d4128e6186a8bd29c53ca687727a8884447d0732943493e5b8b78af94a2ac3e89d12224c278711aa2a48885f4bd530fe0e62248c9a720a48438829e97a8a408309aa24c69c979410d62f55114d2a42245a8651269e85b843cb71cc4993a23a23aa288ca0a355990b71aa1ae4aa2229e1cc8c98e0f620a29a4e272276a78b4a9a70c4ed2119352469d252a2d185a8a5093284c31a70a7274a30ab1732a41d8a10d6274529512e44f4c29411aa4442dd4f06b29c828930d54642dca954d33))))
(br 131
(k 8 23 0x16304f53cbd2aa514af8ab2764fc87886a9a2825343552f156574a4891a864fc9caa210f4ecc78a1abe30a474a28c11529c8bd46c1cc9791d29e2fc9690f27e46c57d8f0a521c55ade189565a8b90d22a26a9491821e45085a97a1f43296d0a7a8e50d4525a2048e8a28c29082449f25e43c8d8909a12825290d156122968a18d221c9d0a12a22b2a299111d20648c43a4224265465182bc8a688da824744754311d4ec515652b22a29c88ea5e4b413b46c9794a87a7a2422a2aa92d4442a4609192a244515)
(br 107
(k 8 23 0x18c612ca6a891a8a12a5b849cd550c1aa5e9121aabc8488bd14f2555114310f54ca2ade14224cb914d051544534b944428c9390f4344e84cd271334bd5f11145451488a7a21c50ca3a0a2ad050c62869f8a3122274579532464cc28d190e2232b888ea2a10222c6a8912aa2544e9152a4204bf1274bc50c5490e1024745190d24a68c8287107151cab0a92468791109510e6141342a9124f48285e9422fc4e9195451b11b0bfa36a389d2822bc92844aa621aa68b99aa27e998a38e227a545111510d551c1f51153c54ca285eaa227892a2a15e8c84e97e1024548c93d2a41468c8bf48d03)
(k 9 32 0x8c846c438910f68c8a19632425e88b23a8d9051560966a86a8762fe518331063f91129c4f88c95e0538c612150c2294a8d91133e63c5789f25e2f89d83191929c6b12113f20c5311b1942f46a98f0b64144e91d10e4ecb789f1dc5149995153c4fc05f57d4351c0581d11b4cc178a1ade5242989e95e194a789f25e5483f95127650488a4e43c49c2f52f14e19c5797f2e613c9f88310e15e29ea89112465fd0f1532869e8930930ce5488c93e59893849d3d2a24444a89d0a196a918a885217230849a1a5989ea362244fd6528e388a381fc31aca2d4488a1024902ac8ab1721028289d14f2a45194e5341729e95f44451c6505f5041fcd510529e51c5313f49c3887740c46c4e8c10e249c4191d2228a846c464b2a764c4a5145354544430fe14c10e418af0a6b88731262ca5146a8a3a82918a3845a4e514355191823488d83f97150d1d12745446c9da6662c1fc5049190e10e48c5d0d211b50cb685520449ae61412045388ea863188d8a193a8889d8448c64f44e97f2d624c5148753c2a452853a7644449a5e16313aa38872e62ce998289264b4889152b218c9e94f25e27d5f13d1255448691913d58c499a328e55846473126554c5893a86494298a18b62a22289d16618c98a0a0b29312953d0ba2bc2987d09d3543c933071224458968a524421d2305593a8885c8722325389f0d511c50c9989314e1f4868ab0ba318a193b13e49cb50ab30441462d41182594b893112227c515672a427c9d8d5455032fc102a793f2224cc8a94d0c130c9387315e43cb7))))
(br 129
(br 130
(k 8 26 0xa288a90e14648c5f89d35c29c4e9634c44c4c70ee1aa27cac95f236898274d754c594519435042ca9fa7a18a888be12c298a127a554a88a30f6564a09232d6444a69b328667cd39531862bd3313f4ec2fc4089d2669283f8b910e2441fcaf1412a25f85ca663542d2579330875451315f28c44c4cd5f31c464578bf27d2718714e21c34d1b13a12c898af91b49c1dcb9048a4e48c49d133540be1c24394e478348c35cc46c57d330a0abe3f8a3956244539870a934c2458b09d2e4af04fd6718a2ac9895930eb98bb92750c49c5cad61dc5dd2326629cbf0e128a4cc57d4713d5ccb4899b02244b89250a94c451d871312665592312524e5f98e28a17a9387f1720fe6a870aa648c5f91935d1f)
(br 136
(k 7 17 0x4f52f10231a5ea865444c49509e9aeaa848d3f0bf4bcd515f27e2549193106916a2552f6240bf35c4e8ab13ea789798ebd8535335b435d1306396a44c5e87d13e2bca89c227e0bf31d3d31419cd315529e2fc275251723149892d16a5346388149c1ae5a8c50a62bc4bca718e2543ba2a1aa0954b4c510e28ca68b524e5542bea1a2a16a5089693d2043552117a48d07)
(br 112
(k 8 30 0x4bd0d27a1449098953c2d4c314a24c45a3e12f47cb3aee14eb18a988fa461143d97f2be5345f14f266d1847844a8a2d54105f1863581d853186238978ae14e3389181951f23c9e90e12f2948a82ca978ca29c8f142578439454fcaa891a4e14a35214aa7a5e5445a93930a4fc629152c25549393e09f47d1914f4ec13e5952f09f34c8d8af14624c4593f2be21c30422c6b5054302d8b532a23cae91518a638a124e554528d32be59c9fa2629a18e908a114a2d29397d2aa57c8c91b27e27c970a7282594b48a31425446293d2c649caa8a512e4ecbf9060f60aa1943d8931822d54112e28c53915133204618bd1452842d5271a32bcd7)
(k 9 25 0xa190d232514969253065e4d526613d2fd6722a2ac5e94705fa7e53847a9e534298514b28d50a55445a4a2a828d89f15549c5055914753434ea395529a9684e51924e4b50d0914550715313e18e484d52824cd130bf34c28e295072ce25c41d3d27612e99852a4e266928b88ab29c484b898a0ca254c714d10747c538839222544793b1423043093d1523146392717403fa4e4b9650c75cca722614e2a8c506b2ac4cd5f0a624c2848f0c547c29c639525e8558a723654cb094320e5f4899271862ba5c94d11ea89151133165dc929430a659c2acc711f1562d863ae218e198af925186274a18c55cc15157d0725c58d3b0a92f44546310729e25c31971276698c594349c25c6384e8a518c838511152d424c810d327c9384f9394ecbf3552f1ae23228e17a479550a794d23ea390e4b4594c527683821d1f20c2be8f97e25e99853a7e1524ec9788f94e30c5a89117228423d5f0be1dc47d072f22745f98e14a4f8494bd14e2845197913a1c4d714f49c29c5093f0c254c518b90a521c2fd4113a49c5055529a27c478d75448a83f8c50b91225493b0952f42446916a28e1fc6395617a47d3f1731029783149d2fc31c5c9860891fca515123e4f81fc3b20e939aa918a18534a3a260ab57c7721a4f449d2d15145434d4311325c4eca70a524a5fa5e35caf))))
(br 131
(br 136
(k 8 25 0x2aa4b48e8af93b2c65f41a5430452e42c834a928a84b4c55bc2e54d08a93a3153d11f2a29193a5546390f23a48448831282534b787127a53c558730fe34c9190228657c3f97b21e19d4ad3f10f4b45385aa822cac185aa422a297895a3e11f4ac878c52fe12aaa92d4ec18a958b71a61fcc197b29e5589d8ab0c6485230c5474d51150e22a20d2aa98a1842c9210f24f4408ba13e27a4ec6913d204318b915650850ca09a725e544288b912e5f4b698a535130812f44accf)
(br 142
(k 8 19 0xf496ac247c47c97927354be96f16529253c679475144ec510c5142c884a8a94544ec71050d152aa409830aa2f422ab38a10d21cc4497b04a2ad6118a608aa93913b47c93a1a27a49d5913d5046344988b27e694a285ba5a9088f96916e2c6b28608834542f56f0fe22ab984199e17a4b890869282628b994934655830ca1adea38509a715669a5614758c51d2d27227653d45147244c889da3250c1fc4898a1123885c88930417a3fa8236229ec88c72de59ca698114d3545bd4116f4351f24e28a3546296d0bd2952148c116314698fe4ec9f90f145276548488a2952678aa88119ed28aaa4e2aa8a8498c52fd1b)
(k 9 29 0x11964c47cb70c649cb38a150cd587305754d51d1314d1dc2e62fd430ee6ac938731a62750d11317a1cc9089113a1948f99e2ca18a5e867abe2fc6992114750c8f8a1a1a498a68931a65ec9591f6742f49591f63c33c5154d5e41a69593f2f61fca692721ea48b288f9aaa8843ca517a9e8354bd23e286af8bf21e56467a5a11f17aa199316534ca79270e625ab1ad614d2f4958a125a5249095123e5ac8693d2f6558a2a2a28a0ca0c2304951125e8878c61542053d2f223e4e84a8e22e427ca912221e44c9593f2c646caf840a320e2488b095215d46c9fa825282c69e97a1c44896a0a247c5151b14207ab289d1222822b89ea5ea88b0886aa231c348b915d46c30c4391b2f41a4cf25a938938a8a82534a3aaa17a1522d44e92d2aa4f5410911c46098a4541415754522a4b4b4983062919292a2aca122388a29025e4e1840b025f4a690d11f51c4350f1272f643cb49792c653c8c94925ad895508c98ab08aa915091624ae90d09a24c8c8aca1e525513553b15129a6642c2c69272565e94f2da2764656129e5b4a89892861854524e2e41e8c143431aa295112b594a7b7a1c1544cc9ad302624d08b929e4e4b68813aa304550910115458512b27649c389bb14658cb68b1a9a1a5410a0baab382f54d28aa48514a524e5bca894904b47c9d0bd2a21fc5c8a918253c979432922a22051f24ed28504a50711dc5046924e5a828e5e8a113a5b8a91a649c4897916a96848941314504a6aaa28a25e2dc770f62044ed632be1a4524ab07746c5ecb0a5a5bc34cbd90f14d4b4348a29028f8878c61562f6b097a276939aa2fa504a89812c2694c28a0aaa302c48349420eebc8c524e5b45e4cf48523)))
(br 135
(br 130
(k 9 31 0x3994212a628c11722a44f4af0af2944882b8fe0e65e8890af1a421c5f31224c4b85789326648c5199e0cc1dc9f1aa15e13a528549821026a8450a627c4cc7b11b48cbf0a55445949e8b72724c4b391d2a246ca392762c3045489f5e41144f8a923ca684783b9222044989515121c4ed311514fc4b8a92cc28c544e113f2dc9396f16624cd709f8af2dc8d96f12659c354b79a7326142a291b51c4fd6115d4ec2945ba7216e2a898ada26670857945194a986785096e24c578872a415e999a62a6938ac96115e574aa8d51264ecaf9534ac51c4998a898a993124624a6b9271314ec35d3d22c2dc998958ae8ee146a483e98e35c8e88a2362fd4711d49c114d29490a94fd252621520ba50a7a24427c8914716e5745c84493e204498c9b1e5446283e8b928c6b8519422d84495d2e62ba1aa938ee4c42dd6f040a7e54cb38c71724c46ba8a2de54d3d5340a45f8a696e29a3d94a276276b9854a7e2ce564b797b2be5adbb09f4ac9e862aa61ac5783492627a4ad8d0c51545151324e4382844506098a27c693125eca892713d1ec18e709521266b8939461823844393d2dc087524e10b70f24f91b1524087094a2e621cc28932362a4238d72566a8439472a2514ac8a51022a4bf2751f)
(br 136
(k 8 24 0x27616618a9e8b515e27c274bf12f544be96f5dc5ccb71aa1aa9285f9512de0ee99a460b71422053d1723545a9711a611ea889525e1ac99aa61772fc8308113d12527a2f4c513e2d54f17211e08d7f13d17c3588331c2cc5fb1617e9384a8f23849d0732842e8692ee12a998709022e44893d0fe1aa5786288324c2f84097e17a5982bd5127c2d64fa4e1660e26287f24e4cc974ac2e4cf077059a9ea995d2da5f4c596f2e65849f92f26224a6a8bf15124a2052b2aa1729e8a4a3633cd713309d266708952762e46a89daba1fcb695f0a68ee21ccb9952925b4b292527e53c3faa224a698a793b49c474bf15310e2dc9d88369c3324e93f2ca9884089d2761fcb798715e24c488c74f421ca899f31412aae8a9aa25a4a48d31c21fc62a562ba262af8bd19ec584a8c546d1f)
(br 142
(k 8 26 0x1230bf0bf16e998a64bc9f967051a664f4438b70ec464a796609f16e484c0a9a5ac2785710e16e4f43b1c2594b392f2c205347c4f8c767c5794754c2cc97054caf14a16e918a912d28d1f13b2cc5ac5727e59c1dd2f05796e554a38a914610259a662664bae69d9251722949f8a98771cc9e98315364c2385710e61ccb8548a512a15d3318e24e4ed4725e314318971663585a53b1aa2e46388f92554c3d85bad62f223863ada52447d6714749caa96111f4f447d970fe25c4ecbf20c2a42fcd318a8d85151f0ae5bc4b92127a4bc969272cec58a98550ca25c5996b1822ca9289eaaa434434af08948c51847ca93542aa5b92a17a4cd1b0a92e4d7)
(br 145
(k 8 27 0x274c527c4887b23628c354810fe34c508ee2262b85189893a2845c89113e2a4c70bd20c3145f1210bd5345089f22422647ac20f6152484d51021a43b8b916a2746509096e2a4314bd0fe16e41a560ee3184a90e33c47c28c9f0ae16c4387f18a4cc2dd4719e23e3484494269c5e83b8f659c0e65ba5e0ee29a8f92b145674c98a30c616e3f8a918a59c4e86520c8d94a2a29384788d99e598a684ab422849791b31228cb097d2e233caa9ae11e5f86b8a3aa6226348228508d22a49d93947c4b447c4ea8a5547b0d71164ec3289129267889a5e12f5448f95512235d2b12528c47ca79272aa28ca9a6625e51cc50b714f47c438a327646ca507b2fce1)
(k 9 26 0x14a4fd1329a49c5c8329ae15454c578bd54427c951492d414d44c95aca9285e98a0b744cd30c532e4786b9aa0d7594a8af22a25f84796f1aa598b99670868d3126594629675ccaf8638b897a34c60a8a545131252fc545190c508144c6aa5a18a166408bf525331652c249c6b8c10bd4c53d0cf1aa29a578928a52843485105b1c22cea697a2fc2597725a5249e92751c46415221cbd1122043488b0d61028f8a1113274b705286b14224d652bc2f8b9850a3e5f48f13d14918a2d44eaca4b4294810be5554f0a349c1122744095f21a5b84ea8e17cbc8930a896e2748716523c284c756451422415d6507121c9383bab22ca2f94a0cc2952f33c0d61dd2b2264849793127c4651f12a204b89392664b463aa60cc6999730e51c4782c22294a0cc9888f59444c9f0a54bc54d272aaa689385e90e59820438aca5f82ba5c4934c48c8b996e28ca9883068d515c434a5628a4644e94d30251c8d92d0d22458705fa8e63897ab22e6408968bf4cc57cbc9592722246292f10e46423c5ca660e651c908b92bcc498744c16ab889d15221cc885757929a9089098a2ee2425142996e30aa791b28e654b2861172464acaa24e4514438812445353147c2a295a4e10621cb335408a5b89594a2f29094f0c72d41025ac4984747c51aee28ab0857a9214a8c9551452ca53c4998a18a96822a3623e27c6291e08a9985297e1262fc27d1f51c5248fa4e13e2e631d2b4bc3149091f11e304c385b8ba46c998aa90224ca38a3a328989092b23e13a4848f15d27c5792719e2fc693853b)))))
(br 141
(br 107
(k 8 25 0xab12502297a9ea3a5c46a8aaa8e0c6348bf1432bc4cd230ee12f2f52711d4542da8e94133c2f4b8941146274558a1544474408e210248c4bcd508123c2f47b19e20c5148708a15228861123304388a08d2604458a31228c8a88bd47c4fca89950f625653cd513d2f4b68a1a6610e8f85ea4e2fc978cf156888b188b12221c49cb307f27a888b91435cc5185e9691225145c99e08e8f88f0bd464578bf16f2ac4ea0a438810fa20c4b9330fe23c908509122446552f14620a2e85953d0f25a8509412a428cc30a1a8a504908a32322a48688948c415251454748a8599822664844149d2bc52482a22024912558af2a25745985513d2841a87d1232d4929112f4e1)
(br 103
(k 8 35 0x57c9d0ce22447c9d30e44c9f87f0d6484e114623c2e9564643885044e93b2aca91471ec2b92710513a4385590224449c5091334c204288d32e444c2c68289d1f4146514988fabb8690ae10e698afa7e22ca513312661cbf1272cc0ee385472922fc93a5e1a649d1d1274442be2391911e49c518b32f44fc1451dc3393325e4445e81f1462a51f0fe0cc2b8b327ebbae648c4ac2f4578ee4745f8b3146614458810a2a823848712204713f514e12745c8999211c22e6978bd0d3474918a30292cc4594a10e2b8c7a4e4454f0a78509262a41f48111f1ec24d2b1467083b92221c91850a224743187f0899525e87103e952245190479528a8229722be9398e1421420fe3b9212945191122a2264448292b17e4e835a4e47497)
(br 99
(k 9 32 0xab22c3f8772421c44b87913a2e44888f0f6629671422042f4a9062a7e274708a911e17a3d9a705329d3312f18c518c313b2264985f91127a4388990618a3845487f21a4949e9612aa48c8e94922229224cbf45444c8a96710617c5f9334ac54c5496310e61c2f8770c630c518a713148c238a995620c8aaee12f29244482955316b292b2f21262fd151654645092557c1dc48ca72569385953d22a17e8e8bba9e44c49941276a189381dce12269d9230f629c1dd1d11323aa78908a91226a8a7927186958b88d54bc274be893504246a78e124e4ecc784518a4f4498870a644c5586b16320c1fd4312f29e9597aa382045fcab12644ca79c21c4384870f61414f511186141314d50a7a223f8c78e14e457d270a135264cb3a5610644c3e8c324e2e42f89112a29c5090d22a494b38d566c156708931aaa3829c228e107d2e2a09474eca914728a53c504b2aa6244aea320772acaf93314624c1dcc30e146454d472e208a9588990e28293a0a11e2841993b0ab44d2f0ab10e50c7090503324c259272fd1f)
(k 9 25 0x9091d090a8659cdd87f12e62ccb96157c9196f11e2cc276c388ea4625e4ba9e146b988f857d1f0d65cc8724625c59a0a24258caa93113a18cb092f16648ca78c344447c60cafa869f80f4a389d8e20fec783588f21c97abe2be5389993a26623e9294113a4749e95509457d4f33e2be21c5290d27a474829222cc24e4a8b911e384448388452944983da3e2a4d3092a4e4bc59a7e09d49c8988716650c7092e2be274c68d5484af1471c2298708e65145a87f1222041181792134c1fc8747c8e91108618c4b96312628c1fc9091144cc39232ac49c30c4393d14a4fc3e8ab17a18c278574ec2fe9d96127a276b99872ce51d5311f274179230fe2768e96316623c8307f14a25c21c9d9050d25787087e13a408598ee1c257c7b18714e88821c2053b29c578b312f1664e8a914a28e4ec888d2938af96727649820d7f0e6484299a334e4ac578772c624c1cd4f2ac29cb89651c25049f9970ee09364d4709d8921fca289161c294939a60a534d8f2d612561d7309ca76b38b38e60a734d2f09d14e23c49a6630e1ccab47cbf))))
(br 107
(k 8 30 0x152979aa1c44c4af21a30cae8548552043d8870d225e92840af224e23d2d0bd3045c9550952d45984092222c2049392e0ab4bc9d09d0b513f2ac4baca494aa9c213f15e97a2a17a254c488109a1849588919e5088692f156144b79190e249c2b8b915ea88a085cd2f1470cd6712f57c8f9511224843f9152aa5f4458a124c1345e8b90c235492896a5627eaa85599e888918508a627e504509672245c8a1abe4e43b84991158c9286511f5bc4fd2b09d54c3545bc9d1729388f92731c2f45593f46505)
(br 103
(k 8 23 0x17a05b1f44383e97a2bc3845f0d2244388d3172328a124e1e4338e11f45987112f0c42dc1b0811421c56908a0ee29a7093a2323849384a0b62745b8872a4114a08bd2324c4c792729a16e918fe1120f23ba664844894a2a21945789f17231c4e82530a49c1a8639c22984985293a194708a11548882f49f27654871262639630d24b4bc95114a17aa2857b1a262b489fa424444e89d90d4cc0e4b911f49d2509295225a9d87f12e2cc4993945403e8ca2d89f2a42a4930fe1565786922225c65ca12c224431cb90530ca4e8bf8534ac1223e8b913a3b87084091216e3ead213a25c5e8a10f69382f4292cc1023e8bd1220ac5989314215ca983f29505)
(br 99
(k 8 23 0xab194c188aae65a4b084fa5e9d89897a53461d4115d53c2f43f94f1522e447a661730fe4ac4898a50d110c525e4b8398978fe23ca108922a4182222f5654fd2302d91523c93049a663b899a4e0a10b525c4a85503ea5e548c52f446505029aca48c998671aacb88312f24c20a438bd1422d45b82f8772ac1989318627c41a76276a1823cbd152484709691721dc1a4b513e274aaa8210693a8e4457b1c2574a39870fe5bcc48494e115d444a10b55b44889313e1422d44e97f50c0a6a9a5a0e12dd6912d1212d43889517a354651721562f46a82fa9e2d44f9113141565b8a10b71dd0508349c1f4194e10fe21c1a94f0a6282384488a112a308b9a0a1122ac2983117a24c489aa1025c9272a51f)
(k 9 33 0x534a089fa8e54419c54c6b05b1a749c698b93261a6a193e21aa38a28e12763b89396f15e284c98e11262f45316753c29e93a228f8534a886917151c14cbd11f4b48a95e44470a5e24e4549996610d1aca787707b59d730979152325048692d2424448295e55882824d2f11f51c11cbd27e484af1023842bc870ae4448f1062ce53ca19970fe4452302acaf95159c478c52a25c4708d50d2494b489d224184a1276998b3aca2a2c38508af25a594d324e24e91a5e15612a6a899aca88888b0613b1aa25e889672be555332a648c51470aa2bc815123c628a627d2f0b29512769781f2d22848930a2be2ad2b12f48c4bd1929e9f844a4241417a9992324e3146a9872aa27c438559a60a21565e8d50ce5544f8874fc2f4b52426049d95f20aa384710527654460895044a5e70a2a2d220a2ac2ad3f0ce07eb48558ee6145a59f07729457c47054a0a698afa46a28bf8bf9a64e49f93303ba8a25ecc99d1849083106a27e888dbb4e6a86a8af17a2a4224ab266284410cdb324ec9c9471592ced5a9e070a82698ab17b53c9c833a5a50c2bd9b34e0ee919474342e2352a697f31a6548a9456dce39472ce1dc2395f54c1a68890549d1f13b03887916a8f84932e57c47ce118a51c6a9612324aca51272a4888c49210fe69ca39232ac6dc8f2c6454832dc0bd0bd5352f1ac1783b2ce11ca788116617c4787710e24a4144e9c24842dd111260ee4f8c522a60497))))))))))
(br 105
(br 103
(k 9 31 0x21e5142246d0e12bc4c846a3623c409110870e621a3f88391e0f24f89daa626c47ca312e2640e641c9194f24e52c47a3e4748b07924c22c49d0729c4f45089929e21c9390b22e1fcb30bf23e2851b07d0e61fc4b8932ac1241f50d27a0f4af29420c25e92a1e27c4951d14e6384791f15e1024c9530e610f4f4409050ee44496966524458ab0c21f46386d2448a89688ac490f1135948e939322584be9810995c4988711711c2ac88929a5041348d13622aa48a392b2924744750f2364ec3897d2629289108f04f8b61665b88f4ec8d8ab136528539260fa29c5f8b321646d0502249f23c5987d10f28c458a2a1645c51d0712e226558931363283e89da2646c1746b25a5048e88b9360fa1a89293d2641b445131454528399052cc46ca72bc5948e82ea4a22446891284a901c44095649cc3a0a47426c8ea222842ca469060ca1c43f8b29564884d8932a62342693b2a22848e92d43c27a33a8211a2046d0931226449095125a4ec5088323a6254505b10e0e64988b05b594a887f1422a23c94a0da2449908d282614a891528a11a28a725c84c51b11b4ac599670a544c24d4124207d45c488a511e514a98b620c0fc9f09928221cb88a8ab24949896325e48547044a362e44f93b117504770a7a2691834a4e13e10e4eca543c46c53c8f28a858b2a0e27607b14643c9d8972441e9152b22a4a0a9227652852a3249483a3a14a4cc6385d21e2a651c4acab414574691315c45c499332282a28a09060c28e819c3894a29c5189927a5449107323a1249986d22a4e4518a92a2504b285111331cc0838956302209275645152147c1224c8651724c49084d08a96828c9112627c4f44789f264b88ab0724842285d444c5)
(br 98
(k 9 30 0x8889f23ca390330e124898652765bc889390f23049387716a14e5191b47c9587f08193124224c4b94a28a3550b03b50429442cd55c446ca2b060a22488da2213612e6184ba9e478478d54141328d89f2425c45487925e5382f90515c5549588f2de59ca3a765f8aa92b2462264f8e61552449797214e558a78bf0ae1948706aa0621cb09550c12625ccb394517e4f4a193323e24c9692f24a21c9da8e2c221d1b09f28e4c8a39131aa4cc354999492728f8c110eb89211232d64143b98127a21caa9491262369da8222a4f48fa2223e444b09432aa514b89592925042fd4713e16c919632424b49d89b4ac47c47d1313b49c8331c2165389328a1fc638a4a762ac9792d4742e4348389262443d8c111225446ca91052b25c4a088b0b64c89b0bf27614924467d3b222538a93545549c8a523a564a093b2324f4a386510e46c4bc4593b0ca21d4319c1dc59a5644c242539132de1fd1f03ca365a8474972565581f8a7a5e19c3d84d88d50c5acab0bf5044b5130ab47c21c711a11325c86aa4214e2fc55a2231e25eb18871164e45596a63a2e1aa0a94149f0ee2265c88d0d204fa0a3b9662d42e29d91b2fc9784385f9260ce8f8b8a4252851a5a10e2fc1cc9f44414abb85fa8e8e84f91149c46c528a945c1f44392113223e4883e98226c3b84c9722343491104f2d4c743c4bc4648f92249c24d2b1174e48787708c922918af8b514645d2d0c71aa5058311711e2d823d472ac594a091a1aa5657913d23e8e86a92311e51c8a88d0be5448709b2064b45498225a908958992a630a4891f25e23ca590f44507)
(br 83
(k 8 25 0xa520a45c4487f0d23545a859a625e5472c61a42490d15642c478c310b204a884097223e5a89790716345cd51031714c440aaa236598ce1c217e23c838af18e216818b319d5924228441c1aab188721628490a2e08d2fd030b927230c8ba3e24ea996f1662364790613155493847a0e8885a8b18a151c2d88194a2e4828bf21a4c4889330d51724450b1272cc3842951b15627a4c8b90a515438495033a16828548892666a8508b627a598318d51851711b10b355510e1222545070bf08130c638d51724451f24452c4f54f14542c5158b25a2168f92522229247c8689524a5088fa2a29624c45d3b20a53cc396f24e5248f91125aa1846cb313630c45caf28e1052e54f28a2664f4bf24a47ca9ae610e42d230950a1294888a92ca1528a8d511618ec1855a3e3850747431c8f8bf0ba21c9087f0922448e89518644430ca516a14a868b31563549f)
(br 133
(k 8 27 0x43c26427a4c9420fe2d47753ca992b25e2de3584cae20e621e4495221ec988ea96172cf8828be8f96e1154acc316f15d43c930224b747c4988f0ee2d4618ce2de1dd1307f25e43d1709f2562d5490528d624c8b90e1412252714f1472be23ca782d93219c1f8d51261dc15c5b96a8f85c91b1523551712b58c2f88705a9aa2a5490930ee4f844a4e0b52e5112fc2841fcb709f444b31170d549ca994509147c5094740c45c5152b16e23c5991124e1ac97)
(br 89
(k 2 2 0x2e489949)
(br 138
(k 8 24 0x11305fa5e7096a4c44083888951c5f93225e549612626a8548b625e5c89591f44448c871135e4b1854aaa23e419271112c63844789728a49c968952b22a4a995528e8386a8b941405ba563f9470fa5a88d12a3841fcd512e2a5170650b915e6a8a9222384610b51122553917d11a8e84e495a3e40c4b9491052064f91d17e45c969820af4ac4142241c52b28e63a3e26c17233a0e1524b85490617220cbf0d510625c369710ce1065aa2223e31d1d11f27c93)
(k 9 31 0x1391792c663c3589c97e6394d2824744b89580bc3897ec785b2c61dcd394d45c2fc8b8a2ade9782452b0912bc9797923a5bca7a8628658cc79792a24ec9794d19c256c78b952c276c788f2f215e3390f22228e8289993b5348e8a68529728b84a8a320e3b8a08bf20c2e45a895146184558a92061a720e2fd0f23a3989d8a10d695881b1612d43c9e95e2562e45098615e2a4309226382a57925a62c578c316a50488943142634a88770b518650d772962949592f0bf51c9f08f13e2bc5485198245c5588696a2b227cae8b51224e41c4d531c5c4839172dc19ca543ca894121a12443ca112a30422c8798e0e69c8911aa18e618990c728c1dd170a314a5a8ab0c716a4983589f18631caf0c10a931c578b540c4e487a0ea689d843ca91272dce114615282831ca93541f4a509f40c30c4589f2fc51d070329c2294af07b14627c618bf10d41d230d50af144b508998e55af22562940fa5297e2ce1dc9592727c43d530a946c24e619aa25427ca30bf2642dcab09914a5a85b86745c5348d86114524aa395324627646887a6649c4ed4127a45c2444a88d1429c98ec79122861562665bb7651c4cd3929618e4e4959331268b84798246c2725b9861064f83997e05ba2e46c6a9252864ad390e627c2d44528e172a586d2bc17e3884b16e5ec878831bb16ca389f296ae8534af14a2fc5c83b93e818b895d17325e50cb39234e45350f14d5442dc8310f51d130b908b84f2fca51261328185b92a15660824c912845189c8732668785290f4742dc878a31564fb1e2061aa3085592228419ca509156440d7112f1cc1dc9f073444278508b9474444835e47f47c0a896a70925169089294a098d20ea686b09f20e4952f12f13e5747f12b44464c8398131a40ca68a925e6a89da4e1aa8b86a8c28f95523a90887)))))))
(br 99
(br 138
(br 112
(k 9 29 0x1dc9102f10632c4495508914c16c6d16a1f40fe91a4a2b29d82ad1f33c4d82298f2fc236d289b2269584da5a20647ca7286548d29552ca55c9d88114e1f4488cf23a1dc3491141c478671fc1183f0a632c518ab27633c5b83d09206316c8921a154618771361a41918f12f196184ae8832864ec839030a75149e841a5a5483d06d064234911124c84bc6b9522244f853a7633c348551392444ed5520a44447d1d5e44fc5fc4c89f15e48c3b96928e234888811fc5146107f47416c892764a816c2aa54af24648692b17e9d83324c22640c3e96724a5486919e1dc6592d23a24c8884921c1065a92f0f60d24f8510b64745386511e1f49c8970952ea6b44b96927a4bc3d9250fa3084a9122aa5195d06911225c4789f0b20e8ca97d0c41f4491252b227c8e9552722548d099226b884f8254b51a46d09f1125f85f88714e28c9131421c2545587b22e18c4b89b12632c7f11b2bc15469106126488498a630c4ac29912156156ac8931f448caf94622630c9f08915f41c9d8af2dc114bf9272464f4a993b2d427c9788f03216cae85192a2fc558b71126298211b2bab98c9a564ec25649d3d56447c2ad2b5a411e8babe13d4acb588f27ebe8b393b4b49189593b25e838818ab5c42ca9da1a0ce5b89d93e1ae8984ed1720a4ac938972464fca989da0e0fe898830838834ec8193e0b72263f8aa1224348f5549d)
(br 106
(k 8 33 0x4fc548bf63c4889b20649d4728617eaf8b8aa621c2dd0510628e9d9070334ac46c488990a2574a294314649cb48549024482fc838fe264a192d2568b92312f22eb08224810e22d88b9ae12622845d8f29c09a4093b24612238af213221c3893123427c5a8a72c245ca492309235c9885511ac089889110e4ec958690e2494c08c20875251108f9895c49688da6224a26d2b2de25651d131712222453b20e25644c9d90750c25c5fa4e2260969596e0fa244968af2624ac5393e13e03345c1d20647c4c5132de41c50d8917d1249692535c9d08b82dae226cac8871125492320a064228693029c85585313627cac9033022625b8451322623092312b5842ad111462622451b0b750c4ac8d97e23626ca712b41cc508f8e72a51d)
(k 9 32 0xaa9392924ed1d2a462891ae233c5384d07a0c4328490aa1b44748905e5e415228d1d13e2dc26c1f4a916e1fc369192d26c48907a1243083e8aa1264a896af233c5390214e5c844b221821825b86d1862bc538d204986b106224c11368e85f4c1684304150c10bf24c22b7633c184a7322276092dd8812ba2ac53939254204549722e239c870d22926285caf24688e8c11711529d97d12a1a42a4448b918a43846c8d0cc3145f24421cb5048d6724462845274314928e200a9022d4b0939082acb024c44fc9e8c324616ea192d2761dc4d92512741c50c83aa625e25ea19272be12e24d070992769f85c99e30c4084a94615d0849f9562862d84f53324628cb74ac4ac9d8918834fcbd89b16e54c92ae21565c46788716e26c4b8a315e8e8ae89e9590baad6a4a564749193f11e4951f08b93b2fa49491aaa32cb395325e81817eaf88312e838992fe47c5588719e4bc8e9252625c49193e10e24c4f85b08a234408c311e2fc308a315e0b6538ab35c4fc4e93310673a2212630457849851d132bc44d1f29225c9e9522264acb911f57c24c8f97e19e4d9790bf2560d26298927a4e898a4e2262563ba4623e5188e99609d49cd70af93a244a712b23e2bc4e4cb1ae16c57d4910e18c1fc732fa2363129d9261268e83489212261a2e13944ca98cb2be2fc51c2ac9147c4cc2451f55c44d7d23623e51d2308fa624f84fa768188989f22232c4ad1f1865b82444997e07f2a5130ee2ac5193b0a927419cb713627665855a2e122275270c14744449939d05)))
(br 143
(br 98
(k 8 25 0xa3a36564a292f12214e51c8894f50c518695744c95920a4449794128a4ac48a7628e50d3f0a1b16b8820c9ea76b7893895922a988ba662864e5230a9474474608e12726044751124217cbfa0e2722bab88a316e478b984ca7639819ce1171244245051aa4944192124e818478ac8d54bc9393f2824448e92b10e4ec9f0a29124bca79230bda8248573123494608e109f15d53d052222440a6a39394c42e52d44c2dc96839aca0e6a289312313c49cc10a34e45156d04e97ea48bd11d0994145e931242548ce9871825a4b91051055c55d1112d50f)
(br 78
(k 9 32 0x156c0a1a54c3d8871462fc488692922344091114229c2a94726228e4f44ed2b4146a92108d49428d4d17225644cb728a1260b950c3d14220a538a305310e5b82acb744d5d11311124211cbd91314228c38883126308c117e2d45788d43c6048681eaba6a44f97116a1fd6d087a8a5048388909553c9e9710708a641c9e889286a685587b0e11f46535a2a61ac9d8934144148d087a36578879051cec28a988d29224c3892d2624bca097f2862bc414e727c20c299aa21e5ec21a661562344c8d535c09948c608d714c978918c108c908432865649da4a11228e6a84c90543c2ac6509353c1f47093e10e4685ed051aa57a260454143c8710fa29cb92a42628291132e1124f8d5143282c293d14e2fc43d070d54ac4151b0950771062994620a43cd749c4c44154106ba0a03e708911332bc2d49f1474bca28579aa24e5fb265640a6709421c29185093125e48c419450d21945a8991aa2447f0d7494244709450fe1c248cd7262b88828d712a514999272423845c9172825480749159d03)
(br 68
(k 8 28 0x514514bd27ea288992a46c5b8c313e29cac9c223453460a1a27c558a312a3285f04f304458c30e62dc539021c22550314d49c5144aaba1521824aa722ea304618a34f42323293d6044ed210aa1c4384a1059523236548a111630cae86190611a5188e95629c48c8993e0a943c7315d40c4ed394942846083e8ca348519271c212a4f94516d18457816c27d4d1946a45323621ca98b72a4304a2a1a1ae9e88da561824fd1d0458a9204710aa485410328952f49914705e03205e5348c8ee13c5488caa665481887a4e5e85090f1526049d9412429e9791411c44896a17a1b46843685313928cb89472561566b831092a08710a927c3e8bf0d213e618308ab2643c85514e232504498a72725a84e4538b52a43f9220e75045f90d2ce4948793b49cd5)
(br 178
(k 9 27 0x13c0d44c8811cc5188c84c96a3c9111050f24685aa7a3541aa4a8a313220c610652e43045a9420872d45185d0c22846a9220ca354254731c411943c9c92b4ec8e89f11d23446c9125e2e4a085cc8ca768b94f1ce0ca24470996276518879ae07091a4b4a0ae6614a283297259c21a265486a8b50e22344f8ab40cbf19623c4189315e1c44c85d0d21ae4a8c30fa1523c83287a1325c8d50951061ac6b87d24a104388772622e44f9112d41c4a10651112d4a19221072561a57f0832646b84123a3044f89327a2e4384254c123417c3e89312a2ac468b90e227c910910e21e44c9421422d4928b723a1e5110942e44a8a11244148c86517e24c5797532a4f41e8508e14945a8d508114c3b9111720873842992230c4d0a1a7251430d2323a2548289922c414888e1102126338830671065588d8ab4ac8e86b8a39321066a46b925226468a112654850a0e05f0d523450952488488992e4611fc1c254888af23545a82da0e244a70610614144ac878829422444f92f29e11e5040888714e2057123a4b4a920e0ca0ca97a7a1051742dcbd2824ccbd95f23aa28328990e24f48388f23a2e4730208a787a5cc238710ee8292d5b423648ca921e475190ba91a5043b86525a23c4193d28a244e11254e4cf)
(k 9 31 0x14d23a29295891232504328bf262232558a319e34a08f24c2f8bf4144155d0bd33c509521c22f5390934345348e9391c243d250951564945504a9262f44c9aa484414494d529c19421cbd2421143683e92633cb908108d1020fe7084b04a2a66b9521825183f93e11320e4799e0b65392d0e11a4908710692844151108d1494149c9070e22848897207f2549105c93e24cb512114e4445a8712e2244d50d689314e654468253844951d0aa0e1514a1133414514b90a69c29c9110872221c24996a1025c45388d20a444d50bf16a24c5c95f25a574ba92722229c3888d2444d5e52b1ed030d24cc5a824c4d30c979412a62824bcca9471268d853503236e282685e12c1343d1056b42a46719509a41840b0a2be83854a1e242538c08b508420ce7073a0aa28384b54e4126b594110641c5194310539d1d0a18fe574879532724ac8da7e0715345e94509a6244091d11a29d7504150f24c5b97514e4781fca12369282e5051215148391733d3d)))))
(br 103
(k 9 30 0x43c114358651144d8a30ca3083285e16c1f47106b21c45cb90790456514f15424c99923242a393f03e8ee2682854520c2e43906522420c8292328a4ec9392f28e92a5609346c8f12f20a4cc88ace1450992dca791b06b2a52b0932a655895a4a27e4b9270ab22ea38b793e1cc519670ab21e17c91a6662810e14d652765045594703ba1eb791b1464fd2b12b16428d6724e19c4189f274c1848c8d25e2625f4c50a12de708508bd4142de2e53b27c2242649d2bc51d890a3a0a2bc4ed4513ea082056f282968a69253428889693f06518a50423c9d1729d8af1420993145497a1814ed251412ba888a09450ab51d0512309596e5353f59c3984192e27e4445791925a25c9193e18a13e329252764440f4bd25a97811e5489315e14c9f17a2dcc39730e12322f44912e1854f09895e2842849912507d1952f0614642f53b0bd314284e143c314285050c52347091924a9c88288d142274628e12456544c1054946293312538493893a224849694544c3850d113464a491d5e44cc0f57306723a1ad1b14f58c20c9718143c4fc4d96b106a28a2ace494399274f4088a368e905246a794e08348c8e84c89e92b2e48e8ca172488a712b2a419444cb712223448ca943c2642ac651cc1723293e1c29c8549122561cc54aea0934ac4890f11b5e44f8a9a3a272123185410494f4b091d0e24b4488a0a22b298a16f2e62f48993b514c088d0e62a89e91d49d07)
(br 98
(br 153
(k 7 22 0x15f4e44897e2063f87708e48c46d670a732c2448f046c9132c4b1461cc2442451726c23613148d4727e48a9e05e1c4aa92e12329d1d14722e9584b92f11e89889889a565b81dce113628ca499512227252434a0a1526089596a2fc468b918f0d25e84988f17a2e45fa221364951d43c1ac2264ac7f12b1f46729e25c448772d624a8e87324612cab11b1134ad21)
(br 178
(k 9 24 0x13917e9793144c24cbf2b2504b1a765544ed250bf09da7e89a4627e4d89894e17e3b8979131066588da9e122196979232624f8a99234b42448c870a36524555232624950311b09f4ec8c8a32a650c4995f29e226464919454bc68c3b95f2aa4ec35ac61964b44f17e5bd2b049a364c48183391e524af92327a1dc258a71472fc6585051b2de5b49ea9e28e385250bd694146564b99751364fd472724ac899228284c5630c250c9e95524a6646952b2de5c511081a624445c85c8988bd27e5cd7f1394f54314355c96849a761722448f0961112444450548c2fcaa91113b4f43f85fa0626c5c85746aa625554323228e4792d17d44c40d2304da624649693d5bc831312922224993d4bc2e63f9131263265f93b19655c969234ac4c4a49410a7444468b99725b4a193d53d1702f4bf0fe51c5592f25a1e87312628ca992313e444a2a3a2767089f254478712624441c25a9221c24e882a4613a4483495d35444c9711117448cc113b474184969521494442d54715227c990b723451c4b8b1a625e89d92d13b4ac9c8993065185bcb52ba4f49c9450e228c354a911a4140829897a2749343c46c29c4c8b5164a087d0f22e44488d1852824e97528a1c225a88870a8a4745188896e3043549111a4a8cc89525c2768d90f22e12a499032324b44acd55740c2a291d08a23a24895aba0c48792d2f507)
(k 8 21 0x7089da0650423aa18d0a725f450d6b2be24e9596f08e97e49ce197d2322acb79734ec66d0345ca988193923a9784b8488a61dc01c9312f5745052d276111554a30ab1cc4bd0341c1068b870a5e41c8f0b79812aa8883488f4141a51d06b4fd0f13b50c16d2b29e0ad1710f24c9296725e54c17abe847aba29eba84ecbd51420d570bd26c495432aa126b6a2608310544cbd21e938a992b17948d2d09697e43c5597f0a727a304558b913e2d95325626c4ad4f25ea485b925082ae648c384bd43caf85f24e4b45f94314e2983fa8243c4a8992f44b89307d29c24c7109330429c910bd2e42f4a7a460b92f46a90513424c9d0e12d51b173286474a492f14353cb39535ec2a449897132564a091d0be4b49392b13629ca308da764ac539050a754c979572e64b44e5230b7146478919363b84e5192aa5249e87b11a2769884c8e149c8d92111345c44cd508f2f450c8309da86af84789f14e1e52340d47)))
(br 153
(k 9 28 0x14727249caa8b527a17eb18d702f5e42d5110b548459488a36236928b190d16348c969592c24449392135450c45c24523226708e7171164988a68e123440ca19133545b92124a226c0826c65a063548b89628aa091b0a34ac40c9788109a32c3d92329e2847389da2e5489ea2212f48c958e72225048992549c27a9395511a18ca28c11722643383d9522fc152a691e1526a8659464ad0f069145384a38e72aa5040c63489521a1f4a68e111a8b8d52064b88b8970fe23464cd511e0bf64c468d64948786587726448ca335c9d1a733287847a924f4a093f2ae28c5584da2e39c2a47f28e0e143caf8e70c62ac3fa9e0ab1849114e21e5f854a8a1529184ad0f0d6a9853d4724e8185b8e125c9d0cb12b57c3897929243c8996d2328d9394142aa48d1b24a63d1d0a714707153c488e111b29ca19794e4a689d0cb19c40d1125a26c55c4a9ae1690971fc7388f15eb399b156899211134ac11e8985793b27a30d932c64ac6ba2e095434a1a3a28e1fc8e92b13a35c9788f0d745ca106a95211a3889897a2044887d1423048282a47351423c550af2744b8888bd20a14ca30468a15346b09e9ae2445190508e5a4609110d21f42a89d32c2a4b90a12d45545a8ee1aa2d4bf14d25a53c5345110251453d0d1111ac989551194742750511d65c4bd1326c41454a5625645c3487b1962265e91d07d3042a8bf16a444e143c93)
(k 9 24 0x2853b49c9888325a484a68ab2861fc495111273065ec9da2e28653d1b0e7256a082a9121534ace125e25625643c650a64fca98298e721e2fcb68328c68d888a4a1ce24c7092e28c46c6087f25ea188daaab2824ce12762e44d93116e50c969251ce4854503f96e2ac5494524e838a49811ce4447096a10546c4152710515e6144988713250c7096515254ca69ae06949cb50b54b42fd110b548446d450d749458c93a5e8184a9651522e4aa89f93a1128d87096a28624e8d90d0b6514909aa24646c968a493a4c89c85b2425f46a9454bc45c684d54740b635dbb2368288c9451032ce9d92d17f5949f92f2a64758f11b1614144654323a43496af208d40ca295727e58c248bf2864bd31093a0a23c9691924257cb192f28a4fc27281a861068385a905244a98338d71228d846d5520641cb28bd0912d4978614444ec8b850a0a2bc1293925e2e454a3a24e35c994f450c20a8d8d56042897124e644909592623849791127227d2529c2222225a849a2e51c9c91914349c2d50f23a39c2d53b12f27639d4512b22e1fc9f939232474739274153d14530cd0873246b7913))))))
(br 96
(br 98
(k 8 24 0xb722c4ea2e4bc2dc4b0b52442445b07f19c858274b749c2dc8f08f08b49c9f15308d2dca30aba3e59c8b94724e2450313b0cb49c8196f2665144891b44c4744f88191a2dc971410d21445c895123234938a311f0a34745589712c2348b91319c4892d20683828c4f88724a8293913a49c8389716e2a4968b50fa5145c85d43cbf10654c4994309a5548989113642c1168393e32c22447a1e2761cc8a9491964b485848a725193308e95741c970a312e4a84f883a5e8181ac9d17e32d271551ec244b308d12e8b84e88391645c598592724744184e9561164d89ca1e28c4a8972dce1)
(br 133
(k 9 29 0x8c91e17e2a48789191e828950a91cc8d8a10b74f42dc4f4d717e27c48c8f01a0e814c9f17e9288d96f15439d150a924a23a8a8fa29a9085051b2d44747091b12e0d72a4bd0e617a5b92f0a11544a8b296a4542a43e86332a5fa8a11b2cc1cd051461f41966b8a338428c6590e24e28c659452262448b87d04393ea08d72368f8468b325e43c27ccb2564149711f2d48792116a454a295332a55cb31ce234489650d73842d90311621c4491f0fa3482987d22626c4788291a5b821c6924a484a1081a0a22aa291b166524928b52fc9d046a0a5c8a288d2fa694ca97927a09f20423e469452a45c95917e26c95aca29e9285f8c611a2e84a8a22361751d1251a48a89e91d12a4542885d17e23ccb1422d428444c9f13632c3191b08f28c43cb30d71cc47d1711f2fc8a89704e97e32c348a114625c459ce30d0505992e22c3e8892ca55c4a840a1e1cc2684393a27c8b91311347c454a296a1664784b86916c519c216e25c8787d2de5a44188d06a154618b30832844a92516a28c2045088d23e1424784b952254a088b08328d1b0b51524944da4e5e8fe13646c22a5992e27c254a325e47c4584ad4543c474a10a12f45f8b90a311b23c8193325625c5f82691f27c2245f91611a27cb92268284e8bd13e5a92623a2be23cd708f2042f93f04516a494afa5e47c4888e93e16a938b7a1e012a9a9291d0aa12e8d8452344f57911d13e2d4598a125405a4689516a43c9d11d11a5f84185aa1e25c47c9d08d16c4984b92a30c514499361ae8185a9252f427cb3384464818b745417e6b91d2ae4ac8791314312649c81a3e32c4a88794230c2e4b71662f427c508b71664cc8991939c50c974146b)
(br 138
(k 9 26 0xb883fb121f42a48117f28c2046b13e0fe558b39364ec24d450b3a0e448491492c2bd88396e1ce9185589196e8f86242a53d46c8393b49c41c49aa629211a409722ae39c5189305493a13e5fa060b31fd450e74cc2542695e0f41023f97d2a6388558d217e1661221a4af59c4fc9d24626681857a3e0665c8be95622e39c2c8d70b6154488be1ae39c5787f1ac17ca30690b3134578a912a0e83f8a31242444e9794ec290af16f12a9989b0d60f4a289f11339c9d8971465b85791f11b32c4f8b92464eca985189d39c475a12b225d271121ce0be39d9325648ca2848a362ca3f86b8655f41722fa4e12a0e84489223613e8193a0492744097e22639c8c92b4ec2bcb714c2545789f1665145b8b930d0516a45d2d1961dc9d94710654c5588711e27c83845cd720e8182dc6709d45c54a4e2fc4bc971172bc35c44a364944cd4527226627a47caf95d46c2488b85b95eab9230a615e8c89f11f44c564cb1134942ad4511741c3e8fe0294f48392327647c968838a61f51d057a366144f5170d64b49d96a23e0520fe5988d96a1f51708b95e9d88d91e12e2bd5310728c35d1324ce1)
(br 143
(k 9 33 0x20eb28d70ce4cc3b87b1ce1344f4bf0ab1a4d6855b2a1b45945d0ab13e44ca6a8a17e878548e2156469270ab2f46188682f48f13e4fd651561f43495e21a5b84ece724623c1297524254c1ceb2a9a5191d0aa2844e49d91d20623a7389da3620697a4a21e276928a1316504958478951ae24450a36236518b704593e55855a3a11e46c898735150508b2d44144489f12223c2048b09f17201f22cb710528c4942f23628e47843a1e468469410e7114968a12b220ca4a4e127152a092a0e615240a8a1021c4cb0ab1f44146916a1452dc5a87d12b2ac2ac8308b2542a44591e46c1524f99670822d172364cc9188f15620a7389125a5249788327656449d2b28e1a48792516a5f93a12a4748788ea1a12aa2869145246474868af27aa0861a5e1562e44892b0aa4746184aa1a8b85154144c5a82dd4525650c5190d22e22e5784e48944c2bcc320e0e66b84490e5e89794120e6943897913a50c4389110635d1b12308f2bc52d0f09e44c474ab0459135051b3844948ea4e29635c5f8af24e0d744cb90a90a687889a4617146c9591d11e43ca311b15e61832d4b27c5751709f8e60e699899a1e44c4f845a8623c1aea0a3630d6f4147f13b21e2761cd072ba50c89823c8d4e42784695240c2352f13b1142a4810a135c21ce708f16a2a4818b945c1fc438954742844cd1d09143c8b8bf15e4ec43d1315340c2a4b90b913a4f848a3609a43d2b41493)
(k 8 24 0x234938e10cb1ce3f8b31564ec9592f0d725c35cb50b32dc0291fd050aa40828d1b14c2dc4145314d2a50f14122e24ca593f1ce40ca29252b24849694925e2d4bf45c508a913640c45cd72ca53c30d130525149d846d3d2ca878235055e445caf25e05b0ba1c5652541228297e21e414508ab25e514488d717e4484a8fa11d5148988d2061543688a22e3849796a0a6122738bf10543c2dd7114646c2347302d35c8185b8730b316e57c818a324a6b83f92243c810b722e39c4150f5645949716a17e3e8468951461ec498b516e4ec828ab38411a878aa9ae2543e89123c9d4cc5549796528a2fc7382d11a43d07)))))
(br 87
(br 103
(k 9 30 0x17312d0731662dd732722ae8e8991422f4194828b32e4a3a965d42ac9394a25647d3b059a562dc3192727ec98958ab434908b082da1a22aa49271154c48c87317a284294ab1152e42cc65a0a22a8fa6612135c9d91921ac385289d1264b82d8998b92426b93921a51c35c598a71364997505b1225289760c11d15651ca52324e46b86d4f4b689ca1a1964b85493323228c5096b2d24845c89917a4c44e95111d51c8f831a4e9284352b0e14e55f0b294a48829ca545c5f43853d21a47c4e89924a4c4a89192be28d1504eaa249cafa2209d52435c6d07a4645397107b2a42a51d1332e41426b91611a2a41f0a911c2355f0a929435cbd10e166498958cb1ae4b8a48a9117066598872450546c4f886886886a66528bd1ae4ac9084da5a4e44cd25092aca88892a4e2728d85482e92227c288392f2134369511ae30a13e5493a1a42a4a10312945ea0a15f4c48c91b21a494969612a224a4e92f4551304ba1a604a592b2324fc9893d1224ec5491f5348b94b2624fcac92b2324e44893d119166a994a51c4345287a1192951b14214a5e96d08c8ca5242451f47413a4d84e966ca8549a524e4e4a59810c24842a4e126221a5089797a1528da4a23a1cc6d1892e417292a221272a24e92522651c1884e9524c48e9391852265c8498b91712a51f1534cc5c48897a2a65283b84696644c544234a135c2cc93151294224bd1968da0a22209d1944387d5944893926251c5e91d4b50f)
(br 138
(k 9 27 0x1fc0cc39843a0a8d8a30b540c2568b8ab17e1ec50d1f24a4e8a89434bc5388d89d24c256978be8f65984e8ab11e4343691a22209945d2b2e4a497253893444be8ab1665c49785d0d2254448cb105384868a935c2fc558a90e146c468b920a40d3b13f1ae49cd69890c61561724c8ac96a8b8872ee1a45192f206a382362e5050f25f86b23e4bc9d8890bf29c2286912a32c5aa720ee51c8f93e09111244470a361566589547418c4340fe7093a6b96e54c264958d724e57c499392a651c468b944c105244a928e24c6b90d16a49c518b32a627c8991d39c45c1fca196a4ac43844c9d2dc2d4e704e8ee4ac5b85f2328f8274912fc47813eb8a5e4148993b0bf6048b84eac24ac1c92d2642744ac4f8e22682fc9d21a4684e96613e414b914717115f1c42fc9124a1649d17213e8885a8c64bc5590d35c2445ca720bf1224e8b31726349c90d09d35c610b8a5e2e47393b25654821cbf2ae25c6b8e7166262899190d72a4930b947439c525610912fc3b9191362369385ca3a539aa222544938b7276384a982d54b2aa49cb595f2a651c4b86aa2e4ed1b22639c478890c21ac8291d11a29cc3)
(br 143
(k 9 26 0x17e1ae1569c91b2f4908a106729419d2511b32c8288292210e28c299590b632c999434ac2f46591e20a4bd530b7073234999aa414a994323649c45cbf2060ca708b89466b88714a11a12a549271412dc5cd2f0cb14d2b1474ec2fd1110d10350c3092720a2e4912742064e8d516e464958a31724f86b8bf2a25248c98b2424c4939110828a94945f9aa2765e89d8cb2222f54d15351c9c92d13917a868b943c2a45e8a54740725c8a1a0a2f4358870d71aa5486a8be08f2a4471432644c44886d4641aa82aa20e61e46a85f13e19c5494a24244843c5297a7085e84897e5a83c91120a4746b88d13e4b43687113a2a48992a49870873276414ab92710e4741651709346c4782247114223491113354c30b94847b664d714a0993544797a20a238828ccae6a58478d70a445c0ecd769c294544d524a43d8b099a225185bc92ae6354a5a1a10535ca58b90d543c9d0bd113354b5082a1e4fcc5a8e0a31164fc2385b35d4314729628c4c53317c2dc2e51317a2944788ba8643c6b1052722e4338a19ae21c9396f28e5f84889f14b1469c8bf2ac44c518990d65247089127a4e4a091d28643443888ade4bccb0b91192a26a90d24228435ccb1c221a4e445d4d50503082939232444459221aa4f86d16a2f49293d0d5474c313321a21cc597310f02c4a8a528630c559211964fd2b087a220bf43c4accb1ae51c498a390f1525ea0a2222c8c314916a2e4659792449892125e0914bd0d1794e51b1fc27486886ae235451d050cb35c35cb917a27a9091105b474a7)
(k 9 31 0x8ca4e53cb78bc95346cb992d1ae2727393127e4bca58739460bd0bcbc89d10e8188b8988b639c8d887242618618bf49446d250924bc1e89913a53867122172274414b335c8786b8e617e9584149d21e2448e9962caba835c5f88712251c9d23c1a44882449d14236aaa08ba863849d2242f46594602529d530bf0a39ae1b45e88d97e82a061ae55850c878b9414468710d2484888592a65b88291d30c4ac8193923a43cb08e10622f4658a32a62dc228c31525284e83f8711724647091d0622a23697e484448a91862f49309111b444244a510f2dc45d47272534818e714135c274e109d24c5595314d2e4618bd2d53d226048aaa6a9190914343551d117284354b50d539c9e8b905b414254e1117444a89250a55e4a983d8bd0e730c8b95f17e8d852a422aa3846a9792a24c4af91124a4f48296f2b254d2701851b0a5aa28792721a4840d24c88d244bf0912565587b09b2dc2dc9388f44c7084c91b0c22849887b24a2544ac98955236524d524224e2c8a69c215143d0d13124252893a8216eb789386114a488959566589d9172e42fc65a0621e28e5f9ce1172924c4909aa5040e6504992d4a989b01654126445c692dc2b88b91a0fe7084bce10d2504468ca1c21a4950992e4d727439c186898b919c2f50f222186828e111350c43c9102f26c244a714727aaa85ca562328e81050d16a21a5291b0be2a45588297226c8789d45c25c234529551c227aa184525a8b852a3a0b25588b9720b23084b9aa0c25044719b29c8290311b12245ce70915bcbf08997a17a879530a239c354b909540c43d3d2f21523892107f0f2598534b92443689d2aa6b9269989f))))
(br 90
(br 106
(k 9 29 0x2061a43f94917a39d334c44485124e6c45c89789889120e43d47544ac8a90f264429d8113212d4947107214e1128bac214e2fc4383489735c38897aa24ac32c8909a17d45c9d16e1ae8989f07741c45c978439ae51c998b32a622e48ca71252248990739c26251c674b449c544399129d80fe8d8a25185f8a4a2e48c8392d326494c09191464ed0345425e489132aa20c4f90f25625e8391917a18c4393b14e498738510e2a689c92b0e2a081fc15629cb389f2443493b5245b8711461e4494988da41d151264ac16eb89252ca6349d1490fe0f4ac9311ae229412ea43c2752d17a555110d714e4ec4f92322e41c8188b21e20d210a09ae2825491924644c9590721e28649cbf04494643c2f83894a1a428ca9151454218389065b8559220e6908b8a622369783998617e4984e8a3a1e4f86ba0620621d170b729c21e92a2226643c1f96714351c9093f2fe21c43d1120e222938c30912228d827d4121a59c4988321e454488c30bf51d711334bc8185045112224ca788717e49c978b94e42ca5b90d45c7f47c0a65f82fea497e2944e99711750c5488706325c294a7244448b330a2ca5254f11724ea691316e4642645b8bd10e1cc5190329a55c8990622e908a38a716e8f84184197e58c9098523253c88a4a17e29a4e91912255425c3b84e96e28ccb0e72cc2f4548b325e26441887131464930910e244a1e07b26c538410424841c90f23e1f4268229490822fc5c51f10e4e8439522a24643b83924e4c839a5e22429c4547393613c8799725e2fc1c8a89122885393307725d1135c09d18d0f0a22dc8a94907708620c498a489325cbf17a13a8b91f4ad0b)
(br 112
(k 8 30 0x2a42cc970d649ca18a2a5e17c8992b27e0fe8f9150930654940e9930be5442788b2761cc22d1725a11f46d6f2aa07946c2287d1521351511b2a250c9d92f0ae11649d0b0e63597e17e4ac9195127e4549b1460fe2224ed1541c46c8990711724d6102fd0b2464ec3297f514838a343c2485049354c2165f9071ae4eca987f2c24445192727c5b844c7714251c5190f2741326b95628a40c8da9225c1c82d22e604898212aa13565149114519070592ca27d850922260d28391f27421c1cc9f2542aa1643f8970ae154a2b0a0ce4a83109a1242896e236264b194712e4bca495624e21ea4afa20e087254cc92525e25c25d49264bc84ba16124288ba2561868f89f97e2dc8b8ab5c49084a93d08a3688d9151f424410e4e89943c114bf0fe47c4a9031e4c5045949274248a50ba4e42885912741c4884f1462845489717e2f4a7)
(br 94
(k 8 28 0x6712e28c368b32c60e749c818691034cc1455051f16329d1b1521ae558a8a7a14eb084b14414ea3829c8935d210aca3e50845c9325e9582dc45a1a24c8b92f12e8783c8ab19947c5994d12a545310509ae594ac84b256164518790ce1a44b89212a2a45192721a0fe1a4938a226c558872c225c208ca2368885b95621c8196d1962fc8d849a3211c891411a4504991662545182425b912509cb312112618550c64c428a2acd291b17e28441a3e4848c9311fc8889713639829e8d83fafa49c359ae28a9795f0922368f92b27e45c4c46583f93621c518b324e1250f003ccb43c930990655144f52124a544bf22228a2242988b1062cc4d89328e2fc514652fe49c88ade12b2255306b0fe5b85184929d0b)
(br 136
(k 9 29 0x4c85d08a17e47cba8b313e4844592529a3c8a11fc388175434f41ce8a90717e5d49293d0e253499aa21264d83c84c8da28c3e8a11220c44b97e5c8f21344ac930ba4c42a87d0ce28c508975241443c8991421acc30a35c49089506532d0b05112421e5c89310b0ba45c9297b13e534498fe26c7308d986494b293d12e32c508995f44b41f44989512e1324889f2e28aac206582d1e4d71062545085c9225385f8524bf21c4f8a31662e43887327414e6585d0e25583896e0b71acaf93b1564544e8a7132a985544d0aa1cc3284909f09f2e49787f114244950da1f4b884f9560a2929210559329689d3142dc4843687d0f6594a489317d39c4a88705618a4f885a4e29c8f85b89f4540aa4a9221731cd5311513d24503081afa6b44a9152a627c8999525c9d12b18a5585b9060fe6b887895103314998b305fa7a4b8628e61ae8a89da3e22a2fca70bf57c25d270911ec55a361163145091313e41c359890c65ec4d8b720649c1250b30c69)
(k 9 33 0x28aa68a892251c42c7127a1226280e21fccb2443481505a2243c86d08a4e8a88b8a2a35c99a1a05927581044827c71274244e7564619071aebe8275911121b42287127a604bf09d2e25f48b90f29a4341c88924a6849698127a32847d0d2e445c5f8b911227561236534b791b1564b4d728e5545f96128a0b228a6b8ab2a6585710590546157d05a2aa26649c9688b2aac293d1561962fcd692b47ca388197213c4505f93a328859862162e84f8abaaa5c48d98a0831ae47d8529a4ac2e92d2a251cc683d04f2e4a28aaae24381cc514591fca901fc450722e42593a194aa8634341642dcc528e23ea4839ae218a558950ca4b4868a218a18a5590d0c44ac27c7f1b428a0f4b719626c6182d0a20968688719d1941648317e1b48917d0842562fc6b9530bec283508a1726282cae20c4448651522541968fa1a17418a9e9715f47108312e39c25c899812762a48f88729642c51a5649a8210d5349e85d2844f4041a7a3893a4c4a28510624cc9785fa3e51c4f8c32725854133210e27a4995218615223e909272fc878a09ce2648911f13a42ca097d2c230c3893d56439cab24a0a923ea287108949490ae216e09146c318225452a2494512c2484bf13a284558fe10b1220242893927a21e9099624c39d450cb0c44cca92c221c3f94714227c83a9a1cea9825d2f08347c8394f0fe13a23ea097e27d0d0c29211c45490d2666543385f93e0c425685b12284be94d20e43cb92945644e4b890b32ca7)))))
(br 84
(br 98
(k 9 29 0x4a8614c44ed1d1224b4ac85388220a1aa5e9262ac354878a710e33c4995525c4744885d23e24caca0e2625f89688902a2743e8390ba4742693e09697ab082da6243c2e9551a14744faca0ca458d523a5549e90510621c049310b2144910f62744a8bd0ba1e41c87d294c08310b58411644d86705d20e9f85ea260fa21c3684217a9885588a10e2ac4b0410c421c512aa17c474678e60872245f85e8da9c8679721334ac9d0bd23c45c8311f2ca4cc419aa23e2741468f9aa4f833c4507f1444588285127c148870b22244a89d20e084a55040fa41c5145d4744ecd509f17c514ba93127a22cbc961022604a513d43c32d5507f17e959254844ec22c518bf2568f91712e2828e84f99613e07f6a48f8210b20ce9e851294459390ba4548e92533c9690321e2447108b03897d13b3553113621ca99612928787b052a1e5e91d0cf10e85813e9897e8183c87112642c1991517e0848e87b0820b43e88745c294390978fa24c13e3e8822549d8558bf1c42f96128245c4cc8789b0f6584a085307a478399aa07104b58c16c3d0ce9894a0844fc2fc7121c5d0bf15626c518cf10f1cc2ccd513e5543888794a40c2ad17143475210d529c11f19e459472662064b88797e45c116879aa528a9a0a0e21685314e1b43e92210e3545386aa422f4678730e250423d17156294515c429427c5284792e29c3e92249c838ab23620e6a9810c219e27c51d0b11332c51d072aa1450cc28d1f4ac3083890622c16cbf12b4ed410a286513a48d7108e49c8393d22e684969192926042446143c28c5f848a2e43c8a92514e828288670c243c184732f499)
(br 95
(br 103
(k 8 27 0x2921c29992b10e46435c659875145c88f14e52d6316e60c4cc331168585ea4a4540ca658ab474a388e839a6658cd388b0c68b899aae1160e68793113d17ac49150734948595f23251c9585f46c4cc858cb116298514438e61964cd1b4ec0a6658bd49c14c11e8ba66968968bd41c14c22ca0899a763994717345c9590b24e8f8398cb05c97a87882ace0cb43d5724e1728e94714519662caf94f2ce51c5394111e8f88792b4ec42d1515620a8b88a89d09a9688e86325a83a4610f16cb3)
(k 9 31 0x2fe8291f24e1841854111a2ca694bd10516c48c4d14a23ebc89591b4f447d4711f28e43d8b2422368b87385ea0a2948797211f2344b92712226c1985f21e4952f2c214a8d89da1e22c919953122644f95920e408e724e64412c9d81cd1f19c458369061ce6b89f5042652d08b09947c650658831ae26c298990da9eac214a9289e9330ca27c45a422424689e9171ce48c9790523e818a292510346c47d3b11f51c8b99508d39c90ae20672042b86327a21c46833a0a43c610b29028a93a0ab47c515414742468f8a291e4f4a088fa8e2acb096316645ce11050b7a0a2e68d8830e71ae4744391a11a5290313b49c40d2547c5c449ce12aa4e43893d13a20646a2a1c2b091206a102828bd34216c1299124e4f45c81aac217a98861242384a709f19c3f97a5845b88708a49c224a52920cc20c530194bd20c298d610610f20cbd2c22b822cbd23c17a4947f2e43564192e0a635c1192712e46d33044a1e22c938970fc384a703f2742f45c89904597a4085c8a6266478a71452745b2aa13f16346c87844a465e8a193a49d0522a1231fc93891a3e41447ca5a862babc850d452742e482a661412e4b091b474aa9155bc25c45c832661ec4f88b9025fc1182286119cbb8b711e2361369989111e198a70a60fe19d2319d14948d2709714949c5b85324621ea2ade65821e4cc7f06a234438970c21ac21cb913f29cbd10f27432d2718c51c48c9e9194fc2989fa3e53c2d852a4e52cc99330a52248a90514518c46c474b911b6fc4e92123e64d4310529ce7032a7a16758c438a09ae4149786b93e2e54510527a47c90882ae249d751055fc5955503f9ae4bc93a4a08151482ab209f4c4b0a2a24649c5c92517a4149988924252a062cd0b))
(br 94
(br 158
(k 8 28 0x8591e21e1362964c44d91d2564cc5950f09a6b91742c9d8ca1361a84da0a11643d1f24e1961ac7094a21c2943294623635c4d94f34614621d1f27654cb79ce14a5c83f8932ac2642242e85929428498a0a172a185286a35c7096e2362ac49a0e1812044850f072144624be9c24fc9394d142264829392764bcaca4a0991444488d0ce858b91121ac5b93b0ae1ec2688d0da08439833a0a21c35c8b2044c4251610d45048288a0da208258d748412ca102a6c4a42858a149449c5190f41c2e4328b2678268e11052e4a7)
(k 9 29 0x5c84b9268e88f29e68483a36684d89a92da8f99130243c2826aae22828c9392b21535c4a29630b624c5108733c70833dc912614cbe90f0d542c514e1194508185c90d747cbaa4214a28a11e32a3e2826b8d511f44ca193922c8914508910b33c1ad1f504c088fab2276a483fa264c433d3911e26247d0f14282890812e32a8a414ce96d20e64429521724499892b24e4a49310b93542687203551f184830d523c4c86b14a10f42c7d0d71ce4d84990f0fa22c5294724e40c2dcab13625cae9120338d74bc23d0b20ea29412724741cc5291325c5192733c50830826d0b33c5c8392e239c4791f14282b1a102584838a2a921f4508e12b24c44855d0d54e46794e13633c53a5a1051063092d0ca264ba8e10d626ca688d1421f4204a50d43543588a0979c2878cf49429c6b90f0e61f47092b13320ac78871421ae2288da4a29450453473089294d290323605e739b132212553531146064184450821ae508a6aa621e14a5b9173842dcb90a10d64388b8cb24c53a3e21e29c3e92510e2dc52853a2e2d81ae32883142a28b0afe1311fc4086128647c3297f12c1a88d08f0b6a981988b12b43c8f8b70812945091249412c4486b0c26545297f2a6094ab94323e21c4589346c2dc6b8832e443c26ce728c4cc828b928a53829c978308890ca3f89b2e228c41839a1e28a43844a56408b09326aa1608b16e24d450422344084087a28a0883086a4ec2686b8d621c35c042a2a824ec408e60d71f44da4a16e5c8a708123c102929420fa0fe43c9b12e1cc4391209621e44a0a03d2242048f1720844383288211e8286b28e29c2043519c185391531722c86588f29446d1d33d65))
(br 129
(k 4 14 0x3548a89b20e4ec8b8ab14a47c9e86b1962244b8a7)
(br 101
(k 9 28 0xe64e8970d724c4f4308452642446324e07f081274d74944793b0732aa8b887a0a1ae8a88793d1464148a9ce1ce3d82647091722a6b89129c4a80a4e729420421e3993a29c4886509d2943d93910f24c1ec9c91e1268e99e1948a99e254228d520a5042b88327219e6b89d1ce06717c04ccf24241433d1d13a9988b86785f4cc41a560be33c35c4f09411c45cbe9631664b8b607312657c419ae8f8a109127247c7f1211ae928a791d1ce47c9694d22a51845ccf23620c4e92b23e9d8264d748cab0a327c4582663f88f11d3544a8a51163849799327650c43d1347c95870a4625c1fd2711f45cbe8ab2c214f096073354611c29988b27a25c47c998e141443d2712b27a9287092a05e21e9e9410fa2247394a2768a88f93e24e9193a16625c9183f28212e2782f23e096142398fe2542048305989620c8f9232261f48f12717c2749f0a51452051d08313a4ac5294312a6a84c47f10650c9e94514227c4a840932504d742c21e3f87092e1ec4592323e20a49452a2614d494859ae1c28a88991723c23d3908ba661fcab07b1168e99e11657c1a92519e4ec9e959132254828e129cb7)
(k 9 32 0x3290f24c4386d12f14e4751f20a23ea086b89f59413e4990514626d0b14d1469e87d10b2942046b0298468e143c1c4a524c44c7f0ae1664393f20e49c45c8b11f12543c9f1472724781ec932642cc21c9320a41c4f8da1021025c88727e49c4f91b2924944789935c24ca70b913e4d85d04f88f47c7d0e113223c458934b45199e0e10409c221c478910e29e882a3a564d089f2ca174cf07f1f44a94201847305f1fc459261322d8a107f1f42e99e1ae6a8a310e27cab01fc4d93b0ca4089892260424d4108a6a851a7a21e46c999412ca4ec5594d20aa287d14a738498b311e11a6b93b10627c4591f0a541c1cd5914e4b470839956264738d52744b8890289aa6aa62469331561743d83991e8f83511611a1642f8ab0e22d8b8aaa1aa4a88f9321f47083f94a07f11643c4785b47c59895132554254e12745148e94212a3586ba4e23e1aa919651161aaa989925e49cab92b2322ad251454f42722748389f25639a7626647c1cc8924e22d050d50d50c23f9271321f49e8e120e5851508f9ae17c3887d142141354829211c22943e8a1224839610b62cca308f8fe504b911908f9aa16c859ae41c939590fa22c9289520a4ec9e9611323845094e09f3545386aa2a174408b909e474458a327a284454e74b44c497013a70a1e2244b9595145991728228a4c88d1190a341ca529e42c2cd0514e13116d1511d1422e48a84c450a1e1ec5397b0862e4a5a8a49c998a311e2ad1f11f1452851333cb7))))))
(k 7 25 0x23e24447caf9110e62acc50a398a4f823ca6a0e5042949f142415391071fc30d27107122414aa9272225c89183394e445730bd14747c88862aaa49d6711f50c43453ae210724414c9f29a444a097153c2449b0c520c14e5e90e11e4b851ca739c21a8f99623e504aa90b2e659c659112764cc5e8971366a88893127a504408fe22aa191f1434141c4451325c89d0d549c488a123226c2e4a71123844689529a32cd7))))))))
(br 115
(br 133
(br 129
(br 95
(k 8 30 0x62d3331e624e19a734221c468992fe56c295272226d49f94b07f45c4c4b29116649d9712b214153c2f4b948c8a8a298b266558889272b292852932574ca9ad1595442b2ae9515c4369b74943f93f1522d4495451254f4a486c8a916a1749da2a08d4943186b2ea50c3f88f4cc444cca4e05d5649e98216a98827a2e0c621c5d945199265230a4a224ec2045d8a593e4fd592ac21c8c8c126249c9d898a46574ad0bb08122c5491735c2d44097a246174ac8a522e6cc88a829b835cb5102514b293b14148c4895d11a45449caa9464942d65684092282858cb49455945390516a2b4a512517f2b4ab15f276182594c7a0a5046b9672465acbb12126249a3624e46c5542665149d2ec244ab2962344c8bd49429e294a34dc2945d22e176918aa87109e28c5296a0409765ad252762945e88d15620c919494845446047d1322d48904e9464845694517a2651905f24cd5)
(k 9 32 0xb318b0d6234a486727a0d656848a9a25c298558479c248ca309f24c08d6708b10ead82fa865044184cc4188729d3f11509b93a4c48a94110e36449a9e10255870b0a27e9e94323220c5c966236b19821dc4d8918918a51725985d15620420d47119112548568c228e2785aac65e8538a31fc3645c4bd1225644991111b51c9f9631064cc4d847a42af852aaa1152d4aa88d14a2043f8b90ab2b429d1b2be28ccd08896a4948c8929222f4d51232622948c93309e0aea192124e4942744d859a8a05f25d431461aa4382faa60952045287b28a524a705f2765c8484e127c0fcab53c1aad092326646cdbb1e0ae4843552714613c29e6aa46246db91b2663b89994322a49c5593b20c12e23659cb595928a1ed25276a18470a61dc9997f57c2f4af8e12aa564a694928262cbe8cd28a354cf89f31e4fc998ab24649c3b8fe0a79aa5991b36e57c28d8b15f14c55866851abe2a49f04f2f417cc105f13e524a705e0a649c6c97733e1ec5e8871fc17d434dcbb13316a4498b2a24945fd7d14524e5d8a1ad65e9532221cc50c999370e663cd513721c4c84dcbb22c1fc4d9061363588d13a11e4649b8af9766c84794e0ad1fcb90e130410e2849399f31e29c8d9761aa3d95708725457c690408f6534a0887274414c10d61cc4785d94328e1fc3986b22229c5692e3644689917c1fccd2461212ec508cd22226c8a9172464c4539262cc1945688c8652f44dcb315f24c2b4b90cd2243b8448d926c9f09f2322cc4f07d1026144d86731625ca288a9525ac999430812ec2ed4724626e5991108f2e448c998bb2424984f8b31362344c8bb2742044e8931722eccd0670bd23cd553cd7))
(br 139
(k 8 28 0x2864f4cb0d52ccb889522a27ab59132c61fc43c29d1b26c35459aa6244aa83993e2aa22d370b59ae0e6528e12e2454489411153543547f13e5a84f85d23a266678a49aa55827ccb23a22c87ab20bd224539060d721e65943054a1e6a93723e46c2185b0fe2aa4589b0e1244b189f2742625a95a10f2a4204ab23a5544185494e2746b9720ab46c4597e19619646cb523a54c8f88b24c24c5588915322a538651652f4254b30558bf194499131664584e8ad29a5ac878412fa126a7845a7a56424d1d0bf32c4cd1909d1160d8998ad24e2289ea2a27e43c999572ea5945f899a36574a708da3a2b44f96f24e44ca69152e2126a09128284f85397a5a98213129c6088113235c5691d11a1365f8cf0d719622c5691b0c614a899531265584c9726685288799e524b69711ae08b33d050ba5648a89b98224c8e8cd2362fc414b92ca14a46cb291d126454998aea262363f85e92a5586b8a52d4d9)
(br 144
(br 93
(k 9 28 0x5251d1895e45598d262664b88cf2a60d4c4895142409b50811a4204d929a5454524a2d4114365250599b25a93d1452a446c5b9120e64a8328d710650c99a8e2de1f45498b266284be851d1f35cab1452e29185f5451455c44a9022928e97a0ab2d49e85588b494228aea362fd1109e943514b908110e10254911172aa845943010eaa945254115250c62cc548bf23222c53b8a48c449022d4329ad274274196be99121e2869193b514a08bea325a41145aa9a102ae85aaaa1432049e8bf4942fc5e93d5441948914d16a3e9c21454fc3e85393f0bd20c2785f43c3b88796a24c21ca90835bc2a4bf14527c4748b0a697a22457cbf53c2d4b305355314d515431666c88c8e12224e88d88b33c59ca28b1afe4449894d2fa3f86797229e62cab1951451855fd4124a624152228b497aa684aa2215320c8b0772d42fca747c2f42895d04ea32a08a29c213aa6840a2229a5f48c91d2a24f48db122324b9311452d4598a892a6594a0bc98b6251904ba3224ccba9a2fc9185715121eae97f14d2bea789fa924442a648cbba7e1dcae9632d659ca29952be534a394f5542745353f36a6ecae9552febe89195d28e938b394f3165748f9192be5f58d059a9ad08a49554cc294a78a314f236a988c8b350c3285d0fe10f2743c87f0ee3e91f14551c50cb524e102998a897a2e52504d12a1945e46117e294da88b2e25a45e8a2b1a8e85c9514c4d5)
(k 9 24 0x2f51f0a32fcb882acbd5143649713a102444708b93346a8888b929c384c10e11822ac5c4bd49455c4cc8f8c128a49d6344c334951451aa67824ca913a2249384b94a28c928951826586a9661935144b91311315f5154b28e234525550a6a7ea197504ba7e32c9513f4ec14aa98b92925c44096d156234464e112a518668b5444254aa8a9a3e464a796f09750d5d05ca8a0ee26cc6a9a98852c51aa65f45f98b097514b7a4a11e16a4e8b916633c5fa4e4f82689f9662dc3e93d1161165f8525452f44488d0459525285299e28a508550a525453c559271462345488b17227c2288917e6082948da7a33c4f99a8e88b29e51c9e96d292a996710246c7086093d2f22754517227abe89313d474aa88e8e113a668534cd4441464643b94e24cd50a49b21b4c58812fa2f26a91d0b71725486aa22598598d50a92f4cf05ad632f42f52314627c4986924a28a709550b52dcbd89d08c8e62f42a85f1c25443e89535428cb30a90a91f4a508f444474cd32d0f0b30a9172a08a097a50c5b90f08f94754ca190f196274599132d42d52709348c48cd514512a35460a620e6998498b71721a4a0aaa0b52f459822902928be8a2a8622455941145554b79331aa49d1d11d33407919aa892a494bc8a131a4f46a8b944410255d412da1a452d4d21e0d29292726612a988930815545151d364d7))
(br 94
(br 159
(k 8 26 0x9b08e936b189e9064dc246b293e50c27aa29961ac304a70c119e224474ab09b22c50d231945145512a2626a81fd0f1125a88793d54448c5aa8e136514ad18b052a8aa193b24e47c4c41953d54c47481514b788b24e574989412fa2d44489b29262d4f1452625fc9eb921435945703f97f47c3391b2ac46c918cb23eb38988e135414d2253339248ca9a6e27a2868f93729e4c4a49192e2a89762464747088ea7a52c9386128e2b4a897e11d2665d88e9372e22ac6a86d13225435a325984688292e10e4a89913e104c08b71270f22a8a28fa156a68a097254448c9b1455942ba4099129450cb8a6223649cb19472d4d9)
(br 174
(k 9 35 0x28902ad8a22acc98b7166176a997d11b514204970878a2de943296988289474dc4c48db820e654ca197b2ae51c59ade20a28243d6527c68434b3208d9194c48127ab488c91b2ea4dca294b27a1875949e94b13e2894e1434dc890d6236c482ed3721e5ecaf95729e5344f9896042a4b39432b653c4f8ad2ae4dc6a94d16e51ca29414ec21eb29952fa414a29893025244d8ad112342224bb165465910b70355654c4a90aa51cb5844a6eb889b95744c2825d85d9165f4878d5276938194269475941e90529a64428c4d8ab2865a4bd95328ed084db124f4528492e25144fa4a0492fa5d88f1494dc2a843d255344a88913b189494a7b02514898992841473549d8a113e928ab0e65f4a6889332644479372e258ca59572d252429487a3613e4dd1911915422541165514c6895226708a38391061666b8a906b2343e8b18368ca4484688927c1894153d1544f4ad1191144a9820a51e45b844a825f46a949262286b591954427c1f4a093154c2fcb311f5bc418a392e26ea18b8a7611f4c5630ad44c495570c10c123c495311029385995343cd9)
(k 9 28 0x4f93127648c8f96a1348c86b9521642b85b0d733c142538c10a74ed0f09b1846954f26e0d69394726627a304709692a244c9b92729a4c4358612825182a4c109b33cad06b2ac2a4b790620a23e9e93309b4642dc3c8cf494891252cc13135c8b10627c4c49726653c9b92707d23251851a8e50c2d440a1e6c83e892969232999410a74c459867a465fc29d3b14f49c27aaf839b1610c5193b14a48c438b793d0a313c918a2a4a25c6a90610693a3e16614d3712534a24a53cafa8a21e8d98d28e5b48294116d2ca9e93126ea181a47315f1949f2ec4c4514342988a11c2414495451822e8a30a93548e85f9634f45c8a59662caa0ad60ba9b8a9a7609624ac28bf26e99892a4e2622c69e9250a349ca8892a1e27aa98a9a661564c45da0aa38d288f93736407a4b8a71469286d0d9514508309c207d3644a98228a4d8a2b1a2b42ec145454f40f4174612fc2fa5ad454c41c2a2836931065184baa0a0545158d09a5483c899925134d517512a939021762541e46cae22d4479570812a4c08a114f3042ece10608bb50d1d1454dca09270609b2a68a69653544c4a09721c224a5a82894b5c55148d49)))
(br 89
(k 9 26 0x48c33d270cf24e4589713e28a8785a905116be82d4732e423c5a89521e2744f9461c227c4993124627a5389d0ab504c11050bf4948e8aaa822b45a8953644cc4b88f14619e5691d17e24cd515524a2e44dc4f8bf13748d11093ad25b4b895119e59c989835fc4959309d51467d6b28609d1b24086ca3a13ca6ade26e4c44953341453c8e92623a8797629e49c0bb49d4f1324dcd91364f48c8a195a1066a8938be15aab82ecd54cc126b79ae15a2ec8b05a8bb2666a8a18992b66c94923223460899a0a3269394b2764f50f047aae27a879130c2454a08a909f21e5d892a6e3557f0a31761ae998a512343cad86ba4e2329b9130b89764dc9d94507e4cd4f16b1465686dc6cae2478a5afe67aa624616a9393313e15a4b90f0c1464294b715518467813622c9d0ae2a5272a60fcab94309d32c308a70862ad7f0529521829e8ab47425cb91491164c45291523250c9989721e2e4d906795a1528791d17e6a8ad664b4953172354608b506259948c9d28214a15a8e941364364950811c21c84749544450db30709022542a89d18410e9191943c21c329711721846a8a1a1e33c31aa204d4744758b27c4753b13719693836443a92bf9311892864c45c9532aa4748888716a9e8988b51c220aa491d1aa4cd152ed3f)
(k 9 28 0x36460860a8a25c398988970e64dc8f95626c48cb91231824c4b508b2ae20c5b89b54c36465a862c653c398772825548c8892fa26c8a9830a5282445232be4ec5153116b0bf50cbf8a18c649c3ba6e2ac0568f8a516e1ccaa93b22a49c91aa65d8a988f9060b18fe5599a23e6a95507f1aa9885f99e116a79150832324d84c49b49c4748fb2628a2f2a7947316454aa91b48c22c8e95517e5148a93d3165fd3708d97ea1859450c875141225f94a2544493d1230fecf8a2aa623e54cab1422742449f16e0fa12a8e95f29a3844198210623e9191d29a57c48af62862be2096a1162dc8c85a90e4c49e89f1362950f15323e48c8797b33cbb05597e58c384a71064eca794d2ae25d3311f0c21c29e8772fe4c4a08418aba662d4529560b743c5d89f2741cca197f13e0a54cc4b4dc2949994331e8d89b91f09b2eccf24e1c21992251d0811844c9152365952332ce118225c289591061ae8a86093e23c5194d0ee2e4ba94120a14d21e48cbb24e2468e84d91e56c384d7146454cf0c129caa86092a1342e89b24e48c458953225d8250b924c10848ab260428ce101fc81122254bb21c3848a8721c24e8ab04e9c26045588b24ec29aa1762ac8f92710e27c1c8a109a4f4a096a04d354679152344c88f91b0834fc4eca31834dcab90f040a3659d3309b50c4f4c113349c354328930f6265230992d4cb13d1452362ac6507f26448d330ab2345957514649c46d152aa28a5389d262246a083f898afe59c6591d2861468f8b19168284796a5fa9244ca9))))))
(br 129
(br 108
(br 130
(k 8 21 0x172146464559510ba23252852a22284a38a497245491282122608a197a26e46456cbf14131c4994927c4dc8ca7a13a26e1f4524b327c558bd09f5442fc8b18692abeaca7e5cc3b94d28e5148c94104f8ee9b93b2662cc50c4da5e16625e5389e172284a187b12214c5385d17a24a2b8fe2e650c2993d44413e5c9512324cc5597e282245490a1454bb08cb02234a1840a4e26c465a123627eb287116b644489152e25442e4af8c344422c5da821722ed4728a24cd7)
(k 9 32 0x15926649cd09811372b650c3496d17e53c4f8b525e48cae9171455342ea82342868ae8a3971555212f21412653d11b1361763f8aca46624b68c121a5356512323649c712620c12621a4950ca164ae851122204be9892e24f4908a6aca4684a8bf2825555105fab292897a2a28a8c841d411362e44f97b2862844884bcc35949992513148c48c5c94e1164c93b22e26e51c9993124629c9293b0aa2ac8ba3228250c5c931226938504b88aa27cb305711e41ca785d9562cc4e94324220c4fa9a1064dc6185d2362645387313a2ac4799a2624688c95a044abe5d8551721644596a5284189f15a14a4bd4324645c898ac89b494136a1a622a221a5452113d21a4fc3389f15a5c44595926c4dd232ca2bead931147282a1841a2627a8b841a4a3f8a094d2760c2c29a524a43527033a4e2045589396a608a28a32422cc5388d8a18a19021654534a528bf0a527c166a29ae2b40e4484812545049882a14ac28a696527a60831a66276928a28828c84a931234bd1071375545f8b5099494978a8a7a27acc83fb1214a4085a881274ae95307f2be204b913731c9884c55b0b92ec204c70ba0a715a5da6e2644947b0b952c2fd1b0b92cc29ca550c1024a86393ab682e5752aa2caa891323648cb69312342b46189babe8a8af90e234a58cd07a1c4b913a1f4488ad11e2b64fc550ca26455855a8e24a8997d16a2a6a08a085531c51d4d1432a62ac9fb0a3228d97111b254555151431435753113148c9b0cdaba50c8b99512a5b49095529a23c4e8c71434bc2ed411411ec2e5331334c4a391b49d11))
(br 138
(br 112
(k 8 25 0x1dc489561ec4984986723c31c531aa26451852cb32bc5fc8313727c44cb50274ab3050708993a23c611130832ac838fe28a18e9693d27e4d88983e98226c4c88327a4146a9632242d4304b3126224d708916a4ec598990b517cc30c327228c49861a7a146838831662d4b189f1ae5084dc10cab2442749f12e4f44189b9ae234554950fe182578990932a45f47b136514868a129c2bd511372265449e91b26648c9799a3421664f415d374bc4bd331476dc4dc7f12f46c5fd1913321a1053f13b27c354af12629e2cc9b09f26615e59ab609d2aa58cc486b51cbe9b32d65644993331e56d5f0b320c51c8d93f35c5c4aea222360ae97a4632e4f4cc8a112626cc294f2d4bb)
(k 9 31 0x19a13a5f851a6e1f45797f1364bc9f92d27a15ea393a58c26e6395a17f31cbb0ab41c46ca712a2a245c4dd2309f4944952d23624c5253d3351111119a2a25dafa0c75b45d857aa259815a4d83f91a495111112849d965272224c30a489b99117eafa224e4b696a1252fc618cd0cd41c5d94516a1864889eada254b8816a8893b4956521a44d8906189f1662d45da6e57cd715115e51c66a321225483489f09bae2274468e20af17c1444f98e28c0fe558a30a60e83f8bf0cc44d8909913a9293b2442725489d2ba2344c848a4a448888c2147445810a913640831c8146427491aa2246494c49192ba514a89470c24b44488313a6b89d84098e5984951129214457d4713e24a524d094513e144a3902222c08a3b122225593b19913b102b8a3225ea9888a46276275512ecd50bf13e2b4598bb4c460824cc313226c598a491128a30c4d8af12615a9e919276564bf049ae25653922618624c40a622623549f0a951c4c44451b0bb30c4b87113e6b8889372545645794227a44c9891917b4e44cd5f09d5f48d88c892244266a9ab2608a39331462ac26c9317e2728d89f0bf2ec4458913945c598989194ec56c9eabe0a25544f93153c204a7873166174618a311b4453731d05))
(br 93
(br 153
(k 8 22 0x28e6a95314e2fc979250a5594ac8a1a0a24a5e85652553c354928bd35c1263f90530c14f484d512230cac9654b44853112f5b42a53b0bf07f3546b8498c631c6183f97a1a440a462be53c9e87f31e594828a728a4fc2ad2f272708828cc88117a2755f0b3354a386195e20c6395315f17c3d98f29e16697a4e2be12750cbf15e28a418a72a628a6b9210d54ec54d4f17117a9194714141c35c9f85fa0e96a3217e20cc29650a562c488b91262d46190716635c4fc9509312a50d0514331c2742fd2510635cd514f51c384384d54b511)
(br 158
(k 8 22 0x50ca9abe0fe938a0a6e6942f5850aa2aa9d85f5474645053127216a968aaa3614a2f4af12d2364e5650a093113b594a516a4b4bf0aaa4e9f89f91b2926c45f870a42a287088d94a2f52f0b32fe17a97a4a0d71fc5c8932a616c5584d98e2cc304af97e0a51fd190c715f2fc9d0bd0bf57ca30812821c2979515242845495e2724bd452628285685f93a1e4978810a193a829250a20792d4569050b22e85a92133430c24c7f1362e48d89f9062bc9888b29511)
(br 168
(k 8 23 0x15a0ba5080ee389860fe5086690d1e44f8b329419a229462221c4bf079142a2815c3f8712943094305a27c910cd0e24e8509ae0ce564a789d0a7334b2905286708268294519864492128a2444dc9f16614a5f866a22112708d70c228817e3894a5c8938830ee1fc8c90d13611459810a4213a5783c8ba1442544493e0fe5583b8ad06248ca487f1161444485d0ca434e110d1121164891124a4649094a13a26c91a46144ac85d25e0f4b2a0e4643c891a9a494269710ca2941890d11215471091071294b935414a2897113e2bc438e11361c25c48908921a4946a9450ca1e86ba822364349097d24a284c28c20e1125591a148cbd)
(k 9 27 0xd091927c5f8a341cc597f2d25749f88ca5a10670813ea0a0e20d0d12315c41d4913f50c385270309675045094327e3f84fd414c441c594bd9435042b8e1316528354a6a324dd5f10d16949caf13b0d55a45e94d2ba5149f8c12f64c49389b494282434ae8e14dc9f89114259c9897f2a649c92a3612a5c4495651435742ba9285130aaa89f92752449d2328246c18d31123384a69074444944943f9315949396308729c4e57909b2244e849d39262d08b3b1e62c26c9f2762be9b84f1272cc50c3053b2824fc9c94511163c20454ad626ec5828d2515c664a526224cbf4140fc515071ae14ea79a12624348888ca4265c19c539c225c6389daf61aa9b84b8838a30e2444508a712ea79491262784fcd749c1aa27a8616541c32a8c93b23626e4e49691b10619d070d514aa18be2729f89f9ae27e5e89ba0a27e4dd1111b25c93abe2864dcdd9730bd312564a0a0e1368885694d3522244da4e2c64e4a08b1a0a26ebe8a0a4e10466a3216346d6506babec789b91929c2d493a7e139685312463f84dd210af9a91524e42fa0e335411225c46082896521a48c8111910428ce127e0d51dd3b09514a538908e10d520549143136828a1a222824348886b137334908bd14e31d2d18d4c43552727c2544b4126c692a26cb696515a4fc8d92712d0f4249aa13735461a2226e448124955545549c91124e5286a8a69ae828838a71361943186721a4148d93f27446caa99a57a8e12d12a4dc448a12fa9092315e5343d8c30a92ac5a82249b2f43846b0ab44444426d23594594a71632ba444708ae8ae4fc989392942a54514941458d1b10549d2f))))
(k 9 31 0x16a2e42cce12322965498b1124f4d486b0b52ac41464cab3041663d98e18e508639861213555115529e6686a9ae15f1ac2bcc30ab53c63aa60be28e8c82fa462849e95151435ca38e10d7594aa87f222264578828b92fc2049514a1ae6a93b0b91ec2fd4514f0b323c8987f2be2bc2bca317e1321d8392220f6a3819926122464af8af91a2a4ab31c1fc1a450c8331c4444697e20a5486393727e4bc5088b38435c469552bc4dc83956127414929661725544c893116614414d711253450882982384ad0419c2a28578992953d03f8ab4cc2acc70920ab4cc4111228c508b924222c21cc10e21aa2c8d7136294b515327a2aa5294529a0b66a84c95a21c3d8ab1162547096328ea88b196509514a70856aaa35c4c9253349d17a27c27a30c49a0a48c96921010e36982284a3a7a2751b21a2ac40916544ae85525a2365182f07a5942c9212462ac8697a1864c8709220c12445eab251426c7096a1ae5985593e147414a28b52e42bc6b88b1562cc4e89f2862551109d95a5f85694a26e4f462d1113d46cbe965172434ac99a1554dc5c92f27a0b6a994725a25a51c55a2228e6b8a5a461469d9452429989e852aaa4345494528e27c609062724ec489192fa2866b85f88b4444d89f494a7))))
(br 137
(br 108
(k 8 26 0x2222ccb295e22c9989710e28c3d96512a145505211562425b85d2366b83d87315e4cc9d91b116514a514726c20c8d0b328e2426b88d24653c9d96520aaa8b18ce05994a4448d88d54ca38b924419e49caa8291864cccb8452cc3f88d16a2dca3ab2166878938b7167083445470a29065948a9252aa53c8109928e488558ba24e495050b320a8782450546446493a2e20a4688895528a9098e21e58ca391525a2d50d09198e0b315663a222245a95f14145ca88b70ba464469152b41722cc5b8af16a4349b09b52c254ad09b1ac26c5b8f615a4583d9231642b4a09562ba9d8418b3304618ae925276504878b52da2cc96a4215a8b85982ea822dc254ab11a6b8a090f1868289892d15a4945a90528cbd)
(br 103
(k 9 24 0xa88bd0724b4a08a093b48482882a2e30c25e4996624e1325989707a4e4418ad14230ca509d2ac28e86a3624a88a8287a624e44c4af0ce4b4a28d7040936568711262ac43ca296617c236a0a1a28a508e10a54842625c89096626cb28cb17a2ca51ca30a32429d86593a19644917354a9082965276544a384194a5791b24a5149117112720a57a2a0970a92ac5985493a8b8c32a24945191b22a5153304089d172928a9083294569153341869189f24e4cc4897f12343c4096520a58c274a796315a13a828730d6166bc89f0d522453d6528a30c5b1252762a4828549c21ab56d2728aa38568bd1742b29d95d13b51c4f927122415152220d61522cd0f1862e4489150662849312526615a828c32625149d8358ba2048892146c14c5487f16317c8c86b04ea8e3b84196619a2cd3912f2c62444f9211125083b882a722449ba361aa45cad1214cc575112ac28eb790d22e414a09212f64c4185392f20a13852524e1521b449c6158c48c2649128a5c4908812f20e44849d1c2878b588f2225048b8e12424948c97b24e2642f43f27c354889392624b4275052b40e29c9252624b42626a95a4344c49f24e8a8245471322045e89d21a43c15a97a8a444a092146c5742a91b28e4bc8789112f494505272424e48926cc7)
(br 138
(k 7 19 0xaf12e30c4ec4192d4ec9d28c6589d8d65148289b09b49c9f0a9a764dc358af266489311471563f8b38ba20a59c930bdace2cc3f8c312626ca292d48c24451cd5048a8a2750516e16670850912126bd92d4bc09f274812625744495a2fe1225ec26ce12da498890932ac3846b2769c98e09396e7092f1861c25585baa22cc578b513b16a658d70b53544b49328a4e50d)
(k 9 31 0xaaa8e2b4558b323212a88890a5a56431d3b06119a15e4e8d516331d1714d4bc2bc5691222eb2861a0a53c35452d6724424c638ce22e6581173346089d24c9514630c5c95516a2dc9b9670cb35430c8116646cd714d20a9c882a1e24243c6ba4a13a464a1a8a2f42ca8683288295219c6a956244434cb0392d42d4c30418775944fa2e156163236a38530860ec918911dcad92716512e2846b2865ec2d98506122c658b293e638659820b994620c6b07722c6391707616c3d8cb134484559424e46a8332ce16c6689f16a22c1562996e19a3587f17223451c5597108d4e4878ee272bd94331c4bc9c96732c31d170559c232ca18878ab2d43857b2be2942d45f17232832ca91726b85b82c96a334c30bca0a6092631a31c4996d25a54cad10d1960c743d4f2e618e5084f97221aa38a504f98e668910c72d40b727cb9abe6dca382b98e4cc43a4230a5cc830908ee354828a935c29e638cb0c719c489331ae2dcab054ae258c6ba2e1565693a17a32c504384929972ac4c9671862b44598e0329565e9212da4b4568a92826082acc71024e84a8559aa49870856926284cd0a91022dc668d715a284488c128c30431d2512235c174cd2722b4550bd19a5282d9392c618e9287b14a52d23048aa6484b509310250cc29a916325aaf88d1c28b8708832be3345e8d70d730c9297127213e52d430935ec48c52d392425a44695325e25c9d866a8e20cb89932dc3346b85095287870a4e868659174148947c16a186908bd2e216a9c85ea1e19c489450b525c5c82ac771124f85c8c21864985289327424d4f0bd1865744f8b715665a3e2b457905166a889b))))
(br 141
(br 134
(k 9 31 0xa896b13256c418a10539466a88d2ca5046388b05d0a714131c9b8c351c5197d2ac2a4e112f2824986a9711225e4498a12ca5786a90245c2a5230990912d4a2863a7211a6b86b14e24c4095512a2842bcc34541c25489332c22a449413342828f8a71722fc6b8cb274544594cd3024845097d0833842d5710bd30c4895513614e878af294684409454743549088124e5749c8695650655749c86d2a42f4451722ca31c92a8a0c7494a10aa19643c9d0a09525749c8c32944749f91f26e504505391ae6689c8579ae48c87aa228e2bd1533c5f48e8484bd27e4ec668ab30228457d25165545492da1434754508149c514930b91c48c8a891a45430d55364284408838af2b65545449d8cf17e2054123a5292f14515b146524be9552ca4ed411222845a95212a11f2a658c9b8a2ab628ca1a82282514cd97928e5442fd7125e43db71416845957d1512445794a8c82554128e624be8913425c4a88511b2334548b55b412aa09710aa2a229479044a8224a9b90210250851d452a2504ca8af272b68a188920e504b516d145594a92f42845551d49c8a84884594a2bc1c448a76232408a095231a2e84fd43474204630a54bc17aa88a92324ec52a4617a2fc2f4810c64d8979262ca2a4b683caa20f2b899e14a2a42a51917a1124a8c712255855a2a2a2939aa1022ac6a85d06a4dc204491221ec2054508159426af22f4a19370f65043c87d36a6844489d2a4ae83e921246474a09510fe1741f47b114578a31451545ac4d942083205150bd30c5945e9214945948a97e165274cd0d524c1164195b12549ca193f0524dc2fd8b1251f413c892d22a257844a824bca5384bb)
(br 99
(br 101
(k 7 26 0xe122a444911232668e8aa849a3a9e88a96a23a384a191f2825749fa722c62746a8692fa4444ed1f16a87893504829252aa4e428d3728623ed999f1364fc4cd2f1334441c2499554f424d7d0d51261269791118c24c99a46096bb82853317c355271a123e9d897a2a08107724c489112742551d12e2242e90e1554449e96a5d8142b183193650c2593312a28c56d2316a5d86b2722acbd)
(br 143
(k 8 30 0x2a4a393a0cc2a86919a2e45089711e2f4a088715a4085f28614c504890238892ac831411746c8828d51c4275111631fc334888549224985688d2221fc8b0bd1224449c8ad30c5fc9c8911aa445271631225149f8668d619c6794314724ca08524ab19e9c9673840d68288919e8789d9251431860ec5e89d0ce27664c8792719727a50493a861fc198b2986418708d613a5fa8e21c2a466cc308754d6b0c363c51c2554117a518458c31462584956b4cc384a095d24c0be9989e849a66b193b0ad2fc218408a128c43851a4e30d050b1a66142498c317e4ed2f0a4a4e2c69e95d444bb)
(br 95
(k 8 24 0x1462924e8834545c4d951c234cd10e1b28e8929c213a3f84c89e156474930d528ab187091749c49cb694322259cc98e12325144984f2624882e24e93728633481262484889911c21fd5d0d912651c4489d09e6088e92520a4cca297228a19cbd0912d450c518832a40b2498ab4e410e8a85593a5683348c9b24584987f28e2b4938832461445c8174814ec26d050871ec4ed1d09128c244e104888a936574828a3384a095220a4dc888d508e154ad92511624c3f871232224668ad2acbb)
(k 9 33 0xbaa994356ccb97910e4d82f0cf063cbd56cbb2ee4ecc59172aa4fd2316b5fc174ab2422a650c389151325dc579791564ed4704194334a282909361c48288714112c2e8ab364484bd2e210e8e92f0e24d91511e1366a99f20a62c48c9911a5dc5793b59c136a18f613d25e4d97d2625548c9212a659caf97f2d6b184c851d431b2246339363848a9052d6618a38be28e3546796717621c4c870a464e82a64bc989393065c44e8a1a8e3649b23aad8d62760a99762348794310f48cb184955314958c6199e176448939254740bc8326c2b48f56c2e45e8a10f6414478512324548b8c10ce2444c89d1566c89d9251722b49393122e48ca293f17c2864d8992824bc67831a0a286d899b1436143591722a19c618ab4f413a33c4791d0fe4d8331861726c8a19050ce4ec9797614726c5f5fc81092a8e9987718b008c632ec569191725543165d93a3656327649c1d8870cf48cad823d1528e2ac3859b30c1dc6b15e50d370a39761653649b1561369e8afa2a23c3656719e8885d85e848d0f2ec578b199e2d633c508af30c8b8ab56c8b15f056d0f2922392130e55c8b8c890e21eb386d1432bc5a94707127443c670af45456c4c4a1ace3f857b164d89894325e2bcc30cd2ac43c8f0ee49819eaf8d92824c49092526c225172222b64bc6093124255456d410b54453d2661dc9d86789d12a13c9f89995621c5792f27645cab95d2b622ca1a6e18756cab9172424bc9f9330ee4dd23024c5fd3956ca093117d4fc4092519748c889364ec9987759441497aceb986792328257ca386711e2242ba67a6e26e4e9211064ccb3830a8621e1430c6878a192e408a18d611c388671861ec559372ec3b84dc8291e8a84e8bb19e888a389e0a1936a393324e4e46795e24ca3))))
(br 139
(k 8 26 0xaf0a5a2ab69212766244489b13a2a4abae61268e921088936878a515a9e8b6aaa1364850702bab9952b69892ce1c48396364c4549882bca917a41ccf54c2fc498d712a2f435caf11618c608fe17e0b51cd6d2b69b833ca9242274828bd2221fc9b8a515653819e579115b42ad3d19a304708bd2344c4608d517eaf865a4e24e1aa8a88a9964184e835c9d32d4309b48c2ac60882823cab24c7088299e23a8a87b16d2bca90bd1fd3309e91515a469b2099abe2869e9b24c424d552725742bd1513d22a6088e92e27a5a85788a96a7083b8a51562d4b688f14e2b4cd0d92da3884f4d92869387089ea4e678678b526cc3)
(br 94
(br 108
(k 7 26 0x2d65044d92706217459461133674da889352282c897d1826147551914a16d60450d412a249d3d16a48c52c46541286a28b284da0a132a8ace20a5d4b59512fa2d49d94513628a91897a3e1365154114a2668cae210226cba9892a292863d531ae43c469674c428257c48c9b2862d49e828aa25d8a08c2234938c7a6220aa5a7e2e24f4a3852a82604a18afa3a27a2d56f13d43c5186ba4a23521)
(k 9 28 0x14a51ccf2a64fc4d83fa8a19e9094326605199e6588f20e56ca1933065a769e89791f2ce22c9f93b11e2949c943414a3a1e548518a547432c83050ada9198d12313d28c4dc8ea0a27aa289e8aa1468f88d1051744a892a8e26c5294e1963589e905146578538af0ca2b4cd88f92a33c529750a141420c5796359420c6113f2fc3398624a4ec5484b24e18c4595315328c918a393619cb51250ad224548b520a4744d8af2ac5d45796334a614b6853afa3544a93b09b414b29452465755113947ca396d0723844d91914a2be51c57ccf2245088faa650c2253b1b74bc4bd0f0811c20e4908955255d26215f19e355494749985289b92f57c9996d28e50d450af93763451d432324cc63505262624b6ace2ba9f8b517d0a947c8c947139232c792311911f58c9da6223e4156d15320a6b89197159c2a4308891424c53f14523e51d8913b14947ce11812828387095f47428243a860ee51c4d9532d56504d91f1371fc43aba694ad9690814149881fd1f5945951d03d4cc5952316a515250539471e44845a9125041a84520a63420a2e94731a3425a9213120d4a10a1149684c08c1262504a18aa1421a4484895740d2a29a12b4414151191c223a2a96d28210e4650510550c1542f0e14dc57527087145485252045743848723a51c1e44526e224575210790944646911d25ea28b1a621c258ca111f27e4c45aa4e52a7a033aba4482489a0d4228950ba0642424486201a9e85928a08a5f414eae84d15a1145a9852da5257105d5ac575a11aa10692829ca54147914548c20a574329123849185935a624b88d530a5143d1a10a25c4828590ca26c989411545742244b165494c293d0aa5145098907248c61544bb))
(br 144
(k 9 29 0x147266a189b1725b51d15e44443951182aa8ab31203f97626d5f3125b49d888aa2a08aaafa0795442048957498858d5f11a50c66a3e5d4053544989491862fca98c117250cbb14e5b4be8a123a26d4514722228252a7a0bb514b49a12624fca190f2c629c5193b14151c578eaaa25d49e9332e2335191411aa67820d3d19e4bc9189731a5f46a89311230cb68c12922542ec4e8c3514a09332a22bc8e975384174b50679aa274a2897a3e28ea09310811c51153d1414644f46a9316d44f4a9b42282b685282ec9d3543196721e254bc95528eae82055522429c4e91a23e51c528524d71961068f9372ec668af08ea8a5f87d13d2d452533112254e12a41432942954111d5144690f3121cc2e5111115b45b495204a891909b2d4d90d923e0b5504505452ce57cb48a295161447d712620a547cb39372a629c508bf1364455d2da126515550a92224a97613f444709ae28a91852a1e17e468af95529216f57cd9474274b79672a62546b8bf11a2d4889752aa2bc8e8a33548b08f844a8e184a48c11422d44e8632d24cc9884589b16a9e9762346b8d92a255525)
(k 8 25 0xaf54c5f8cb23a6786ba2a2a68389e90619635ca38ad21e8f8a394e20e62c57882abe47447c52906504354b505aa7a7089e9191c24bc8f9051fc295472ec515370528812ac2844a89d25e55c4c9671fc4b8c78ab32c3185290641c9895510751c4748d14e998aa8a997691891a86126408cd13632c50a2a33c504992b608aa183512a1765049887218450da113a47c9993d14721e2b45c9810cf2821165fabe244c88b6a2a0ba1b53d05c88711a2bcc899e5089d286828a0a4e2d42d4678bb02f24416a51d714544544d0912e458d3114749cd506528e17628a65902102918871330bf5145d0651342ecd511a24cae86593a17e5786584597eab86a88d35c2fc6d01f44e97620a658d733c83a1e0cf204204bf1aa2644697516f24cad01f55d10e074bb0a241c4c84d11a24ca306514547cc119a25447cb538549))))))
(br 145
(br 93
(br 134
(k 9 28 0xb913a5c4552550718d2245c8a918d094c087912228ab88b898d20420415571694b89452aaa88a2b1a28abc8a2aca19e878a2952051514910679021c8c69651225e49384adb85c48113650c939552a25344887b274282288a1102668a08c319e9094a31228aa08a712a284488611b20f4c692d19a2e8838c61040a22a58d302554939210c6141295470392545c565171244134a10a7142308484a1364514b947450426c812a2145490810cf594b894d142d08a69452a22746792d34292828907151534b5054a8213650c61142154a299124e28e908791455c450c908acaca494c892d24e6c86c8a5142a88a89412d41f4448a1104bd02f9525545b8a313e4b4c489b12d51c4a8a0a7649c1e5510aa0aa5c8a094a2825a82a94712a1c450463276204c495523a524cc979144155910679021e41e55148451c4a95904a1554d0acaa2489aa1528a89283f8508ee35c4bd150b31466794714e26c5f8ae30c448bd15117356c6b89dace17c514a98930c24b4a189d47c29d1511549c2244099e0be618658fe23e13a54a824184e94d1452f424d551aa47c5fa9205145f87d11249ca68cabc9522f4a0851a4a554678cd474e1)
(br 144
(k 8 23 0x13715529a312a086aa3220c9385c57b29a66c8c8bd3564ed4351c555532d620d550ca5141c5070ba5f48c8a694220e458890833845c88c97a27d51083ade5449f9532e2a78a88a8906988544d517e2d4879912f25c49894f19ed08a88e15b444507534638cf11230ca98bd2622e4409771c216f535452825acc29792da9689f51c968c310e254888bd27633ca09c512d474d28aaaa6614d396b26e514b6a9214a23aa18cf24e28ea98b50cf4b450d4d09531c988b78a1a8a5ecbd14d54427c5e97112a30466881464194b9364292a69552826d4a996f30a1535357b2da2249b971262544534a523a46533)
(br 131
(k 4 7 0x4dcbd2825144b4a2a8627488951)
(br 159
(k 9 27 0x14113646447cbd24e4196728e5449c8e1222544b294328e364bd13a49c5c88722238467a9a1528a8a188110e384a88b949450d5516b0ce9b8a193715ca788c8708338bf2954326e2e659cac89514e5b4aa9194cc1068c996106204bd06753cb305ac832f420d4330c2f4438652822a44e8571433846a88227c10e8889f1365c4be86a99e4eca08a913328e2cce10e151450433cd92f449cc3524cb2ce14a8f94326e384aa8c119a4b45a841116454d58d50bd1364dcad14e70422c22c812a4285110a92749385713e5b8528a70d522acc89b1125f4a386a88926eb78d902a537664a38d519a2849f0a116ed989ba4e11228a8a92a23ea184fa220a9514b78d919a284619250a9354610c111249c6a97a2f25c8cc98119e445650bc96529a2e51f2222843192728217e708d91362f44453328e33c4dcc304a83f94222d1f28653c9389b13e5b88a96663a3a0bd1666c893941142444708ad5245244e9b751c4495122a173525333524652f)
(k 9 27 0xa19064cc384334814949b899a325f4205651894c44a88aae225aa08999414e420c518d913e4bc5a94f16f50c659372f423ea693158c184a18d912238458d550449c28a8254cd5051d1729292d26e51c9c92f0a71445c8ccb120874946aab25e42d56d0bd5042f57111f061262a69521194948105ea6214292881594232a692a25e625150a10fa29c4d86927c47c455374445349684e93914e5b45492710f4b48314717c20cb311f2544b48125ea18266a698e454a08ae0e143c8889f5555304198e2b64d8a728e63c2b8cf25e35c4f8b329ea28409532fa1aa288ac91f5144f9271b25548a898aca1aa4bca38611b25948fa3a15247c475154dc1025eca923e4586a92a14523e54a860c2274aa8d92caa08384812fa49ca385507710e3294d1b2494b289513e8789d854b0a53ca393314543c50d3714538468d252fa49c384b29aa5e8ad84cca95146c91524a1aa459652fc534aa915444304a08611b22748897216726c9b8bf24e21e4e4a294150c5c4409411424dd2f127286888548a1902284619312228f89996b2b651465a9e11d5e4a69252aa21e47c5493b2d46684e9422f4619c26383849d1251e4489150fea8a920ee09896e50c731025e85f0ae5942cca31194bc2dd4f2aa27ca5)))))
(br 101
(k 8 29 0x6390f266244a30c22dc438c316a29460af224c23e51ace21aa5851a7214a3b8a5b4218e5982649d0815e46191f52413a66a2218e5e8708b1a3ec685c428d431165145b93f47c8caca09d4fcaa8a72865c45990f1264344f9ab136b782fc9d93135265c53952384b6866a325cca789b222ad83b8bd0a6a3e6394309d12c4f95b14630c8911f21e1dd170b514644413e548a321a11d1dcb72222d4c718227e5985cd3f4cc3554915545c61a2a09d0fe8a91923a4b4a0886a2e43c9c8a4a9a2945e93149c1168c822ada1aa9385e9462ce5c48b94f6242850f1454c41fd1533c0fe43d0d1664c46788313ea886a9312fa4dc5e8a5116434a28a70cd4745a95113e43d21)
(br 97
(k 8 31 0x1532b49c92d2aa33c8b98e4942b51528a0c75b5490e22e4508e124e1169f8bf0a343428621a4598e54ca398d2f649cab8a31824ccb70a1a2ea5899a421722b4bd15512a454b311f29447c2cd15146254868a519e4882e43f86714a2cc49ab61c2488ad91659ca592109128c9f8d720e2fc9b07093b19a2e53313628c5950d29c4355111507f45c8689315122c9c88694a41c598a32422f46b96a15531c2fd2725a5d45a9a50c72aac08639274542458d1155c46685b8cd22c31d3308b52c31c6787f2a23984894611931c494cd17a14126c6513f294294b31214cc4fd270c74551d1271454fc5193735cd9)
(k 9 29 0x1271522668c9251360bc2d84589b1aa12270aaa2943542a4474d51114549c86a9164349898e2f252845a961c29299e17928a5489e10d0ae5497e14d2823544684b2a41551d13a3989f0c72dc31c245332d44bc9985f09e33c4cc5f88f10643433ab652c4f8ad26249849d3312114a5493143c116ad88713e2445f8b70f64558d03b99e13c4389f27e5ac398b722a1ecd7054a664c4888a511a56c8794e2f42749391521e14c5a937262534928a723a2f4459821333545e8bf14ea894311d0b92944346097a21a389112822a299887a624dc8c85a8bd14a2552714b30217a19c8c8ad28227d6f17e4fc39a860e68a82543293222c4e8cf2662b28a911048a2a93840a322dcc736428e5ecb197e17e4e98718217e56ace0f6c793924e29e2d98e25459ca902cc2d94f31c4d863ac6b38a51196243388c95a152668d720e2fccf0a798e4eca18d70ee2fc2fd7b20e11e4493e18e2cd0f05353b2824b49cace2dca195108943c54cd91ae8f829eb289d0cf45446867a662b66c8ad84e304c72862fc838531ae2244b08719a47c969712723843384f24e43c6a9510b32a48b04b0632fc930b3966a585e91913653caa91529c3f89386c96521e5e91f1521b24a86cafa33435c9319e26e2cd150a719e2f43e89112a274d50d90289364ec9399e22a474928d50ae5b4bf26643c3d91f12617e70849a8663a9229e1aa5f86ba661366796b09f4ec5555115520c5550f0d922d211432a22946b8e129a23c56c4554b2e2544a1a8e0f60f68aa6e23a0f69ba3e23e8789b92d33c096549272963848b0bd1572fc6c8b716647416eb39061dc33d0728619e2d44791511553ca70a916a50c538b71222a28aa3e19e51c8ea4e166a588f9512aa87a7628e4b4338890bf35c28e67a1e1dc3f8a513a534479361ae52c55d652a22caa38b513a55541434a3))))
(br 101
(br 135
(k 9 28 0x20a6a92f21a5e444a7e554b296711d4949696924e5749889fa5e126a4882ade2cc90a860a52ed5115917d4753d02450d50c9e94625e4fcc11713345245391e08e98756cb78b30e64f45b85f2ec4746b16a264c709e9763049095120a4e84485ba7a4648e8e113d48453cd51634fc24e638b32424bc9693a13a16aa294a2ba4f4acaa219356451ab615d20a6393d14a25a90b4218e1064744fc8947c9895529253c298772e6286a2ad613a284348b5072174538bd132294564770a8a325ba1a11d2ec6a9712ba434485511511ccb29390b34bc14a9e91213e9888eb2623aa79635f416616624e41ae65d8bd27a4c44f854a3e29c4345d94667a761c235424c4e98e20c354a313d294354a713d59c2ecb311e524ad8cf2fa8884985299e50d170639594fc1989f9490ee5156b0c71ec5a8a313223c4e89ca7623aa68a19510bb38453889182355050a9176d08a28d509d31cb30a491d25e35c2f9312a43f951232498708b3444384888892862849886091e112464c727a2f5170bb1192cc49927146334a50a49524648891714e28ccf1111124bc3593b13b274538b32dd33)
(br 139
(k 7 18 0x9722a274116a588f22a2ac4ba7a19e418b514b47c22c869260b34548f98e11f2e24e4c72aa55c93a868fa3a8c8a59ae244b89672b64c4a48d723a59c408cd2221558b272b68e12be50c2a48c94930a57c5f969222384d511d1ae9386092755447c64c2fd1d24c4e89cae2444c717520a5bc638611ae554358771664543386b93a57c59ccf4dd33)
(br 130
(k 6 23 0xa30a32eca48bf2be9989529e544ae91911249d1f16760cb98c313e0ae9aa58c9b9332f44989d2ce5449ea8655c49cd714923aa585e9665544ed39)
(k 9 29 0x20c50c31cbf0c724262d2f0c756c9b8a893e5d8991512426784953b4fc2aa3553b31e264c69412a224a9ea9205d99e2f46a8a14ecaf89943425e43416e70a7e2fc608cf2eca09214744bd4b18606b2ba4749f27a4bc439490cf2645b8c30a322498a2a27a142264708c3474909512be20ca08cf1fc24227c63a8688825e57c0cd6f0b54dc384bf4845553b2ec618990b32f4478474d533c57c5b9ae4549ca6629212631c86831ccd474458ca5c45b84a8d51864dca2a4218e4e42ca869712821c4438b727a2f445a3a20c619212fc13a13e90937186a19632242e2a58bb2b256c9894d2ba31d4f0a959cb297926e5145384b15668cc1a3a2f2da98f32614cd49151866eca886384b2fc4e8cf27a9f86ac8ea9e6a46797f32e4f46b9392ce30d2f04f9aa1c21cc4193d274368a096a194298a49260ca2ec9514360c1c4a318623c55863a6e19aad88b4444745d9372ea4545a96513f2544186b93f50435d6f06b5142ec4f54152459caf94958c35c92a2228a489390408bca9e8e94529a0a2da896ac61695c56f0e11aca19312be13d58d2116317c2fd4924e4e4c74cc31c8692131e27a9f96911d53c4355115d57c334a09a956c49c2f5212ca564a2a9a30c5ed631222ca574c10d523a5952f1168c840858ca198e29299976093ac640aba13a1465da1a0ec1064091612a9085a5634fc38449cb195d2e252c3557b2de5a4a2893a7eac93127c2a2c49312e213a5fca89710e2b294d23222491081090902b1840a1a2ca4584f8890bb4f45d13721a67831d6324e67c99896b581c8e14e424e869632964cc8a96713230c5594519e29c27d3f474434679a711e3549394b2de5a45152103989f2ec5193a2ac9985197a19ea88488bf2ba52c6794e30c5a8a2a7a2dea782ec4893a2f4890a9176475372942325d8d506913222cc70a727c31c8f0c72ac49cb509f106474cd0734dc1cc9d21a30cb74ed1f))))
(br 97
(br 153
(k 9 29 0x15f2ec909370be24c4b8b712229a3842ed21232639430bb4f49097131cd489395a544ad94b444595410908eec68708bd0c750d1d2728f856d3f35c484a494e18c28c328672b256c5eaf62bc0b28d64f45b9731dcac95b13963d1f2a269c4846b8b762c6c449ae22548c9430c64fcbda5e11d484bf127272244ad87128e57c5b9191595ec6b91e19e19c5796617124227a4b49f90652c48a3e27a538449ae56ca88939252f42ec41890a5e29c6b94746433cb354c48455939232454444bb1724ed070c7044ab256caa9472a25246c8f623e679530bd18e5c89312116c9f831c92a5e54431d05282554a389da3a20e9f8b91ae5d97b29650c59ace2ae15e2d4488a116620c6c89b8e654c6b06b19c8c9270d92e42863592611e1d8c10b393d2f6554ad91f54c938b94ec166359552726383585c8fe1cc639634444b829c8f0e614a5794323225c9384697215e3385c9b22b64dcc70d92de9d8f60f61fc978cd10255c4fd431b224c6b8830ce0e65553b24e25c5b0aca5e64c9894926e5d4478ad22215e4185a8ce0c756d570a54e4838d72ad17054d19041ab22fc568cf12a7093f286544528a09b22dc2f4b50b724ca5a3e2cd45)
(k 9 33 0xab04198e474668390ab3043c86c8a124422c5096e1b2528678a516c284b90c71b22784896a8f849cd92cc2ccaf0af11f364bf08317eaa847c5a8af27a454c717a3645291d09e16ce392d2de2fd4708f8cf31c5f8b314a22cad03c89115e6c86798e51c670ab2a22725b92f083384ab8af0cf2fcaa8671663986794727216747431c9147c49cad2425185291f29c1533849090d08251c5b9410e20775bc6785f29457d050ada1a8e8638acacec388c91d2b22b470a7e21a31c709051022e4a991d49c48465d275251f15e19c969761510a15ec578912be5a4bb0bd3649e88c99e2325188c91e232be8b926e21aa995d29223447ce12ae1b28b82d50d4550712f29cbd93f159364b5883a760bb2bcbf8979b23d857aa265c29417a57906b98b52be8683f15a28c3f93d07f12a6394b031c7f0439769797516a9396520a10e3645196512264c952a259caf8a726c2ec5f1ae24e5f88392f08397a5787f1ae54cb38c74dc4448e8bf27a398494bd21a264828b52e417e6c90d17231caa8b51368b88e84388c97a5d93b5142bcab91718e498578da17a49c47466a7e282868910bb16b34251cbd30454cb505b72c12754cdd8b92edb70a9b362a68c8ad17e1fc49856b76d183585c95321a5d89362c10e9389ea7e1d84a85092516a5d82f92e176488509b20be5cd6313d16c4948d2b617a8c8ad926264c707316a3682242842e9766386387651d3b04b891126434bb12c16d17048a2e22e5ea962de5745e8d92424345089914a29c4b94b1ec474a492117a1ae5d8b520a294498bf14e1fcb194b28d1f0812224f45b85f20a2945a86c95e2fca88932722b4a29372cd43))
(br 77
(k 0 0 0x0)
(br 93
(br 153
(k 9 26 0x9d1262d69f96f0b92849d92116e548559494545a85b92a1a42d65b8a6a4233c4ec4f10550c3394f23a25c538bf1214bcd524a4ecab24a54425c890f61e49b87095a1cc254b512129c414a913759c4fcd50e15245647094926e5088291d2765182854512a4dc4083b2ce29c978a329428c9784b29e1ac7083ba7633c1dc9704f29c53d250a135d532f49c84a94f2a6888b88549060e6928bf16b0e62446b12e1715aca294f17c32e5ba9a1252047117b44429e3da861051062444a8e63f83992608e9026a4a79423365e88e9525c49089d0bd0cc17c9711d24c2a4bf3844442a4409422dc4e8b912628c4b0e120a1ec0cc2f96e19c5188297a50c6a9190334745f92d28a3164852f0b759d6314f2762b53931c222564810aa9c26394116a2424a89d95229a328a697a2aa445370b512131c92a7a17ab68564e145450c52a3a1668282fca52e435c5b93b14a2f41e46787b2cc8c8bf1126aa4e28a14eac850ad625e528a693a24c5184e96e24eb7856cb313d35c3588312f5242a51f11f4ec5b94f54c275470418b3514578829aa28ca792728ea18a99492e419e38a22093102bc89d17a0b71dcaa88a1c45cd4d0d6464ad8a19662a693849a5e24ea38b3aee1022f4b5a7663a1e0b712f18cb39aa4dc205552724f4a29591214fc2f50f02dd4148487947294605652762865351113b2b28c86aaa245507)
(br 131
(k 7 18 0x1811524f421e869474b49b91525e302d093f6045294d2724dc9799122a5155d11f5045ec878bda7e5a46ca3210d1b233c34b22488b294126e608c18354a52ba364aa8e615c9b8ab17e18ca191554459c5140fc514814fc5a8d92bab18868d64f85945ea1a5348e8a91562e48a88ea825185e85e9520e46a9410d254549)
(br 143
(k 9 23 0xb2a3a57c9097327a2b46b08e8d6bd870a922a4a982be3e90217a8e8b509d1222f4a484f1526a8b909f414474cd09ba422f4a506b036a982fc1f8cd1223b94e518908af97a828a90ce544239270961c45289f2865191d2922545f90e242354a48be4fc4581f56321e5343d8690d51c2504a68a14848e891051902544939470aaa485b91619a28c3b9531168693f14c0ce5f8431163842f9730d61985145c470a1a2ca4094129e2c6538c727a28d1d2a216aac85aaa65742f5210be0a610214c2f95350c2fc6b14653ca8a923985587097a21c34886a325046a91d2421023845e83d9521dc4346715d28ca506722c14a5e8671161165488e1022f4a189d2de21a4588712a574550a1a1a3885183baa6938608cd1420e65e8a322c2a87d142474ac96522a2b44a90201c2f4a903f49c20453a1a19c2f96e534b70ce1944e8b92ba594574d515909d294a924a4545447112549c5f8b98b74342c65b9730d22985ba3a9f85e8bf1c213a8693f242a482e69f95d2be5a49895b27a2f4ab29221a5c99328659d471692e60fc709a714650c5bdcb2ceb5819ca18d50a333cd3833204348558d5089384938f62b243869c5f10eb58a383611c284711271c22e8409160951843e92528a58cb38a315622cb731c83)
(k 9 26 0x1aa57a1a4194a2f52725a4c424e2cd4311227d210af53c4b44849889f294a705197f43c770a747429453abe14e2e8869532ba1dd370908cf434bf04ea4e35549059a4e574384392865c4a798e4650f27a5c4a093728a4749883ba92494908684a714a6c85f8be14949c9f11d1668a83b99e14a1b2d0a9e408bf893a925c46691528a57423287aa624ec388aaf617f4dda72be64c56ca711d53c43c5d5f41955748e9052e2564b295508114a57c8293aa1886afe17ead97d0a353c484710a5534a293751c0cf2cce11aa4145285fa8e2e69b85fa3a21e5e8af04097e4585993727a33c771215c4a49930e653d6b0a74f48154c4a94726227a6389f0f649d0f0bd53ccf86b09513c92843d0d47409e53ca2a42af8529270fc54caf0be454b70bf93e23a23a6a94120a5f84390629427d7d083292b78bd19e2dca9ac606c96620c6785fab651c6716b14c1f87329e54c5b93109c94e5248e92128ec9a7e0e23842f93f0c60e66a9271151dc5f8a897219e908ab10f31c50d4508a96629c2255b43450c1b15b5f417a4097d0b31dc558a60d554c5d13d2beb182fc6387727a93ad621a5b94f26e97967))))
(k 8 22 0x36467905222879c29293709d444a29051aa28a414cf1264c49691552413b43d5931e35ca695728244553039127204bd0a4a1e29282911282474a88e12cea584e8cf48414627a4950f0e655d532965284b94329a9f8465532726156b1560a529c5f8ad94b1394148a89d9672b6b5870a22678464e115e23ca18b927249cc10a1a9654c930a514e5a85e8d604b52c4988111e2a4939312321822d92e22a2546a88f2b6444528932762d4ab0d393a11e65d3b12e1ac1ccab10f24c888bf2866384144716a1cc415190e25b46b89525a454d945c2aa454828ab2e259c9f9b2274b7))))))))))
(br 107
(br 133
(br 129
(br 112
(k 9 25 0x8c98226654d65236154908a1041a8e504c69432664ac8f96511b5ac2f51113e2649196a544204b5aba08b2b448cb526624cae84f9661fc9b9810f24e860a2a0a92f48f9230f6204508a711224c5689918616a4894313aa288f848d492864ac8f92128a5a85f2ba544d51171aa32d5513d4f44e96516a4795128a49c8120a2d4a2865a462cd3713d4542051913d4841a54105728e9982f56709230c339510fc49ca38970ad1fc618a72322cc12c9d17c46c2ccd528a464909411ec23c4f14718c362d295523648c889491372a21ecd52321f4a09852ca1024f51553c2329b96b2aa2829190e266a184554f28a1429ba5614e102508489aa194286a396b1224e8b596a1aa61a3e1472d64453d0ce48cae96125655448d0522a23c4acd514f4cc932ec2242d2a293d204a887b2fe47c8d8c2a32534a588f15f48423e9e893a8ea981fd4548c2545a91923ea084fa2e23e514730a11452b4454c116a51c888448fa182658608ad0a22a4bb4dcd3)
(k 9 27 0xad132aa94d13e5745d8672c22224a8930d320418c5aa2a16abe88a98226e3052508896ab28a709524a508aa843a2a494525650da57c8f9172425c848c991413654511f067172264a08d94dc4a95711f24c365174140c61b41087d10e104a90d225422c3f9321521a4a115307f194810da96527a5a9121022fa3f94d0b5224725232c227a539a131a255211311211e43e8951320ca408ad1862cc2485a9121c8928a12425043291f1842643ca2211e499514453723c9e92529e2a4c289996a11e1f899aca28e20a91933376a289289e11e5158908f4844dc2baa60544dc4114720c15c8892312720d1b0c7a8a5a4539472d62d451c41a368f97605b2aeb28515652d4889051122549f04785729e5a4c4a7a142af97515f5044c57108927ca696526627a5a8a6a421760da5387d11a2cc4f8b514292982106194194932e46842d54114f2beb091113148c1cd1f13223e958a1a6649c49cab91f4942645687311122d3714f04ca4a9b9661362cc888bf46c08f57d4f0ce55c8b9271065d48f89926e2fc811250fa5c8a89251662d2a08c111a45c9391f0c22e505364bd13a16a4449188f2c251c2d49299317e30c88a6645c22c598bf1122544c8a4a229b85a9472749385c8918c32d45e8952ba635210b31849585c8be2462051f0bd24ca885253729a2922043088949c53d5504e902929051252ca5e8b5a322fa29e46d47514418b889ba8e8f84dd2513747c8708c9471fc2045ea9e12a8fa861122d4998831255fc4f14314353c9313728ac78a493320a2d2afa56083126408631121445c88f09d244599271362d4bf2ecd5))
(br 139
(k 9 26 0xfe1951f26e4846a82e96a44c595410812741fd3325ea585487232c2fa2ac598c331e1ec97a9619c4a9b21c28a868533334c984f47312113d4dc8e84592a35497a9633465955142454b7099865534ae8d520a5544cd6b23e63cbeac661c1824548109f364aa86a96a2fc23caa96e2c2418a48d92e4a98408d90d51fc9d0bd16c2cc45ad633527059a6e4cc939151aa1b2989210cb07f20ab2a7a0ba1026c92a5542fa5545d17e63c598c31b22acb513d28266a360ca4c4a48550ce1332554d17e574b19551333345951530e4149308e8b725419e6ca0a08124c489612e22dc318b3242284a49522ba7085b85e8d913a2e54d31e2ccb88e12d42dd5505ea8658cc78772a623a41840966244d506596e66a1e26617a8d8b50ee53c2f87917e3543086b1222742f4a90f6364304930832dc4f91f19a2ad470a11654545945592a2fc8f8ad172524454650559728285593214125e8286512a6c8978568ca5542dd0510546c454a130c0952cc8128e59424cc111b32c5f86523e70854ce10d92dc539152d4d3)
(br 144
(br 106
(k 8 31 0x12e12e4995f2961442d94710615c2e88f17119e5b8870932e45a84986758d184bd10f1968f865a36226558558bd26ca905f254a88309452625244e8692f25448b15d23e61493923262604be8cea9a4cc36654a925c42a4a297129a26cb4a4a554524971a43087131e2ac8993310616cca8a48b31dc22c9308e292398a6a4629aa288cb125c4878b72742f5b51492e45a88f85aa926741e48f9c25545caa212a5245c88dafabc850d8d2f28e82bea18972662548115f266498b70a948c5a84b95f5145158f08f554418599231430812745992623c4aa1e2868e91f32cbb01c855af24a8a7a1e6149185d0bd1165244095a2d41851d2fa23a23c4d1724ccba8308b549511)
(k 9 33 0x8e83985d8cb204504ab1575248792f05d47c474655144746905d8d90c6525410952246188f04a2e41a86509a5449e9815341423346c94917e2e44f98347455d5f0c6145550d9156674c098f2be2fc4f9a10a21a5a50ab16eca88e8b90a22a4caaea4945a855854cb71424f4b512f30c4f84f9a65845f82e95a0ab2d4b30a1204328534ab23a50cbe95327a4945084d3343645d95d1a633497a361865ca220ca4441282754129a6942a8790d22844532a2b42e91d19a678222224951420e6a292a48cbe93107a714d2943184608252ec2244d2ae52c939330c16841a8451514946346d14115449d751450925f4b683d03a09412c8792726648c1e943224a684109a174348a28f212e4f91b0931445c81448149429a4d86a1822284f8812225d45c8931f4114b714b1132545504512a112a591b24e4449995a6c8494bb08a9e852d452fc5f4c684f57d17d494b0b1248cca825112112b88b728228a229a12a44ac6c97d12e49c999310b7494a48368b71129e854abe156ba84cc7f0ab25c50a8e13d28e5bc97afa8d8a88891823283e8b8a8a918a896f27a88891889156b696a25628aa0854a7a1549984a98243c93981474bd01365d8b3514618ab061174128d314e254cb0811768f832ca908a2ed490bb1822ac9313d0bb54c27a40a8a2ac5392313e24cca89508a5e85e8d20bb4948e99530a5d4ae88712a1145f824c129525e867aae3c8494a91823e951032943226604b683d2ea23c3c86d2ba4f45397a23e254be9532ba55c3c87717e2f48998111e5491217a5e4308791162245505ea8a2ec8f80d06a0c41283d2a228a2f46d0aa2242f57512e1a42544f465304ad0bb0ca2a423c952a25749e9490aa1a4c093a15224a65aaa1768885d8548a72f4618a88d60eea4888a3e16446c6913d2ac6089d2d4e1))
(br 149
(br 105
(k 8 26 0x23e5145152f24a5acb09370ca1f4505650cd44444c990f25b95524e25c469490aa454248651222ec4a9b216e334bf09ba2212a5596a23a2b4c103392f10e3045ab4e0ce6194214214f474ab13e2244695228227c828c132c3344680ee51c82932b79b713761cb717e2ec2aca926649c878ae0b72648295f25e52444c299565c85b86c9024449e92710e16e358bb2cc5245091f0925bc5ac730a29163385d996196194a49662d4166b08ae0fe92832a2211627cc995610e2cc8f91114527d2f0bb54ce1)
(br 85
(k 7 24 0x19e0b747c5f97a57c8a97710249410ec98515249e85156312e574cfa9e2e457d134bc53d5311617a2b8a9a3a22648d371932a648c61a8e2c647cc9b0e15253c4aa665d8a799627c494a494f2662a44493d19e2747091d1aa254a2aae0af8ce67cc99052a64dca39332ec278b317e33cc388b13e32c63)
(br 93
(k 8 26 0x11f25e20a47cca8732dc5a843aa623a5484093a0812a43299e2a6414630810a933d5f0c31525c8919112cc2cc4bd5f0a21f4438971222e45689b0af8bea488796e22c1512b50f0b64cc8e91544426c5489e10f24c4498f28e0b42892307e4cc2b8632fc27443ca933c21c87a3e16e22cb51111224cc5a9866a88f84984385750d0f2f62beb187f10f33c898879494cc5252710f4bc0e66585b16a1986a88e0fea388f97e102598a295514943ca395148c13a59a6e08b2b45aa2230ce110f2054533e194a78c58822dcc3815b425ecb181ea6621eb38672c24742545045250f514158fe14943ca799e25e204326a98ca2ba8289788128454ccf0998e65a8b30a2a1e4a8670fe5845711d266a3882abe0ce25c54a4e1022b45988891625c9e8a94dc544b792323a5ecb49272c661c4b95f47c514514972ca4943e8b716a22c2049b0c5a8a4491d354bd)
(k 9 27 0x2fc5b9370a907f152409810f215cbd22247c3f889204708632aa4544a89f09997a2ccc116e4449199617aa981b48122c1024493322a07d2f4971422489397211117a4b9151c21112a232d37112195272462dcb5011c8149ca982a44d9024b923222b184ccbd1c22dc2b92317e49838527126282679232742fc6846092f2fa5e8b713749c5c89d2221724992316c26c99833d3350433d1d10e25ccd0889662544d92312224ca983388b26640840a0a2345085f93e12e2cc498ad17e48c5a85b2665c89385b15c4cc9d07f17a5b9b20ba2a4a189b12617a889551451869985e96e504828e124639824c1949b16e254a926e2e44e84489b12e1544a95f1225844e9961362244c89d2d46c85b8bd4142a65e9370aa2444e8bf20a2e4cf0bd125364b30b91b3364ae961126204b2a222a62745c905166aa85999a8788f90f2622e45a8cf1663893724651cca9312be5944491f0ae16c468871162d49d089316274d09332dc43ce107749c2d49117e0ad33c49936116a88c312a444d5))))
(br 102
(k 3 3 0x2fa2224e4f8cf)
(br 105
(k 6 20 0x3b8cb222474a78a111627c539562cc918a10b54445d88f1490aa4084794e1664589f0ca4544a9c24145b8a49b224c448c3)
(br 94
(br 174
(k 8 20 0x1525d5371374146a90f2ca10f2a52514b0a946d4714524c14f43d6514357ca095327a152b594b11f1ac4a89f4c457c12650d0f2ae44ca94bc18419d0549ca8911111079284988d089889ba4a3f8ab2a616c13682a823083b95329a654a093115a24c548651341fca3aca2229e8a199331e47cc5905232524b28a7a364dca98a9a7a8789b9312926f42628cade1f4508e124aa289b96f08224cb28d51064f489024abe59c31849a1e2cc9e8894bcbb166929611122342cd1323223c3049f15a2542dd471262868884149f16e8f8a592f2ac1569289358c4953111928e44c939510812dc26c4b1261028884ba3e2229887914523249c3495a5d84795343cd9)
(k 9 24 0x2e25f4250a94f525132504d0854a4e4440a98d2a225c27a2a57d01f47f5ad650720b4445510a712424aa8a4623612e61a8e2acb508d1252d43696f3026344f5372a2114569611561a81e9022622d43e9710f222cb095124e5342691123a6a86a9261232d4a88aa2fa08aa28811844749520a2ca25e49c9893330a26cd524a34a3083092a0c22a8b2ac21aa5684dda54145855118d4f41dc3096d19e1021847096329e4cd652a22b4c293d514bb08120a50ca093711625c8791f0919364a93124e156a68598ab4941e49905312e4f84d895156264b50b90fa20aa088216a494828ab11a5f84695a6c89b93d2464c426ca701f1365a85aa4e2964f84f8971ec5acc108613c26e494a924e544609231124788784496ac084dc5949f52c8889ba4e23e8d96928e33ca28d616a598478a92ac4648e94314f2869b92324e286879b20c111ea590f24c11e548b592e224269371562324f5810d92e4358ab8f212e498c14cc2969b94511f4c4a39230b549c598448610da548cf1268988f89294f4c4624a795f5145152305d28a52491a1e29e49d3700e96f102929452324dcc0a66266534939122ca1b29393324a8e89994326251c246a791f21ea2899a6e1022dccf13741426c9993724e4c4d91442d44445114f10f6251b10f4cca396312e4dd3d2ed53))
(k 8 34 0x22243c11e4c41c96113a5d8412a22445a81765a8990a1114a90d61024e8408911666a85d8512aa26c4888f0ba21ccb09d1a4e1027a5d845384a917e25c8e88b1aa2d4569561222acb928208735455a2212f21e2e4a09762a84e88721e204558f61564682cc4685d9026aa2aa481e45d80e90e244a68b924e918354a923eb586b2621ec3483848ea464682cc5d937524c093d2ca47d5305d22cae9251dca923e20c5f85114e21c4788b1424f435a922244686a9721aa488599324085092e154a086515f2468a91133c0bb45415299a46504459115248f90f1324989b92f1721444884bc5f902708930ca49d0514910f24e4ccba92522a21c2891d2222845689933cd90cb0bc90f10e59951354468891b24a86584599e48c4993e22249c919610c229c6796f10224cc30a91aa5b8204548bb1721524e8931b24554928e2dc8988f0ba414c1))))))))
(br 139
(br 103
(k 8 22 0x8a92323638446949099847a4627ccb28e6a8ad1729994f2c64749586b1322343f8bd1165b893aa61568984088788b1dc4888d0ca598998d547c244a111517a4981757d132504a697528e21e0be8983324c6591126e20c2e4549152ac9088a91323232c88a661565b855890a3613a658b32222445e8389322262743c87f22a46d4709a6a95e0ba23434881149504ba85b8fa44c8884f97a4cc568938bd1944c9b22f649cb68690fe2dcae97d2ea234475712a6246a094d2264644c99a20a32c8d9332222b44688295626c709131aa20a3f8aa142464c3)
(br 108
(k 9 29 0x17a24c4190f2222643894319732c9920a8998352ca189309323a878498c6226b185590654c2f53321a5b8c72460814642ac8d194415030931fc2d455ada2fc488af132b696f28e4cc4e83908e48c3f93108a1c4418b524243465a3613332d2714316e1c4ba8630c23348c8810ca2b4489332cc4143f88d16e4f89f8c721e4cc8d8cb2924849890d25a14b4154d10549c2746519a40c56840a222a815a29d5d2f4599270aa274488a10b33042ac9f0734c42cc55a9a2d48692d0c61c4668cb2541111149914e0b9574308558ba254574c72ea48c5f8b313e49c3c855414268828fa194488c115a284d312b2960af34c59a0a2449394313e1669892325a23c868c712a40c65a2a1025c4a69412221c45585091a25432853834cab5944a90313e284939322ea5985f4a72223f88297e282444909151274b48696a11d282468a7142684868810ab1949097210d254598ae93d1e44091d09f414b28930e62e43048d13d11d224a70732acbd0bd0ca8c827cb90d22249088121a264509330aa54c598b52dcc3)
(br 138
(k 9 28 0x508fe304444b908d4dc969a6166538b8a4617282853a4e4fc4790d0b304b266a58a1ab61ec8688f2220d312c828918f66384091149c4ac4acb28833265f4439a6359861424886092f1111fc5fa3622224ccd0c732c2dcb50c318e1fc5a8cd21a4d86388da0a52c2488e99a2d4ab0c720a3345a89122427c8e95e2e2684409520a72b427c790c3244408539524743091f25a11a5592b12d2242a4cb35448c6a8c12d624c1a92fa6198e888be8a712a5a9671112841fd4317d2a4668af40c4ac2dd330d520432d430d546c2d46693629ebe89128e2ba818524939432f66245c8b75843897116a918931424f4aa8c12741a632c4993f31211a5791f0af5a432d3322226681a7a48c6188f332254869712ca18e5f4819650b348c6585394727c2a45796e2fc24c32ca70a11fc5f86134c29c5087917e1fc5b986aa8d509d26e664b29430ee47c478a908740c2dca71aa5a8284d319640c619112e25951b16b13652c8d9ab0ee2fc608b711f30c308b30c11422cc930a735424c6a9969c8578b298e2dc3d9230931742c86d0a127c2dc4522247431cd517e30c31cb510324624cb34b4e1)
(br 143
(k 8 20 0x4fc6089f95a15a6391117e2bc5498509b8c10458fe6392a2a4bd086845a5ab29c22a69e85b88b21a2065e8e12d412a4982d4892f4cb08b1262a48e8b72e422430c4fcb7254888b90b72a4488a119a55840d651033848e83c986539a632c5f8c32ba4346388123a2342846109519448893172304668aa16a20c498c71962549d0c303f972698af17a29c3685b19615e40d3715616e2ac9d0bd1862a6538e113a4fcc741415663881a8e326538ad17a2e45f8558e610657911057996b58c99861964cc4496e1fcd5)
(k 9 26 0xcb16a70820670a0a2d45698e5945f89917228e24ccc859242578cd152534594c11fc7b3844f51b21a1428e8828c72066586193e22c304b31052e42b421d051964c8a59431062cc4584994740c9197a1962ccaf15233422226ca384b13e2249197a0ba659712aa2e4868d32d42049189b2741ec5251b35431c9e8829a65581751b12651c46d5512a27c6aade538658b51724344187f2a6594558c1152254619630a9aaa5f4a38691864bc5a8a913e254b290d2c6699231aa5b826cb50c74144c8af29a0608b5154b29c21c28289b8b528e5e8a39052344c89f0be98e6a86a8c1254206a395e16a3544589f274414b30c728e5594e24e95851cb51aa548af92725a48cae90518688832ca72062a4919263355b22609d524878a120632c2424345b9411412046188f24c384578ae4a84cb0a09932cd514d1aa31c5996a0b52bc52cd5292284618d32ac31c354b70d61542885d206126708d30d325461a5a0c72345b97a15e50c979192ca30c5fa3a19a8888e82dcb32061266392a34c3844b2361326a9111862d4358891fc63425e32c9324623c3192a4c432cd50d5095475a11662064e86a95617a5a8658c31a62d4559312dc47496a3219a5951129c0cd24c5518e40c24ce138a2bc969c130a684b29112922a44c8ab1112f53d4cc31c9086388797a274a381d0923345aa66574a68ab20a2048889f1aa30c65)))))
(br 129
(br 112
(k 9 32 0x96a8e126958a393e2642bd4111a46c9c91924e0810792d48a97624c4498647c24c8f89f434126a393f16a264b5a8a16a21c488af1822a44c88914e2744688122a9e827a61976574c297521a2bca794513a27c8a85a8d551d7d12d12d47ca288fa7e4e49b861a4ea684b45185a9762bcaa8452faa089ea3216a4f85da8a28e4a8a0a9a28a9c85aa2a29c40aca0bb47cbf8af10e27c408a722a3d8a088f87d11a2648894b19622cd527a126869a530a5d44f49091114222cb511f1ec16a9ea3216a4f89f96b5144a85946aa3ea68a091326e685531022568a84fa4e5f55f26c9130c3e9570bb24c9e86d0ae4e4478c711a2542ec970c32844c89589910213cbf91b28c23d4f08f976a98958c60c71025da6e18e3d86a85d9863f85693e23e51ca70c118621c4c89f272698698bb2bc2ec9ea4e32c59a0a0c12a24445989d1762be6191529e4993728a2d407d504931662ec4e9a115517ca296b22a534d51321864085183a112248a14cc53cbe9932a234cb592b18246c4388f19663c18c59a7e07f096af8a3a9e28a3546328224edb89d1494fc21c5eaa227e146a7a6620c4341f54f0c261c829265d81345195b15b18457c8914f4cc4e8832ec4c88d14b24c9685d97d4fc2ee3f94f2a630c47942cf8418518762cc8d8afaa265cb585b12a52cc58cb25641c5f053c7f0e62cd370bb4fc2a42347f43414e24d774e46088691e5444fccaa5a11a2d4619aa1aa8ca2a05ea6e66c7f13761c2f46714f13c1fc6d2ea20c4c9491392aa9392d18929c4994b28241c7b03094e3466243f86390e5d828aa60a12748311a1422b4539332725244c89517a4981f95213264c658a734c0f65daa218e30d0747d23)
(br 130
(k 8 25 0x12645457c57ca48a348cbf93f1365d86395e15e3685c93e2642eccb091abe5f88b1512cc3641429592632c51c6394e2cc57c508931364fc2d2af97f27ed194311e3422b9270d6624c597628e5797a050abe5d843a8e24c51c8f0be2bcbf84997e53cbc8a7a2a31828a7a13111a4448993924c22cd924e26c8d88c9762742f42f4bb48c2ec499461c469aa616626c2f9511321272ec8c87111a26c4c9aa1234dca309e59457c505272a69e84aaae2ca26e4794e2b6608b59232b65446a9412221c44686d1329f84a93e0fe2ec354a318249c508710d68f817a5d9aa448464d506b31c284bb11623c464988bd0e2a889b2ce4985c97ea893d29a54ca084d0aa17a4695f11111438851ad61641e4b9059244574c114227e2fd491415c426c9505117e8f857d2b24c48d1936419c498d934cc3)
(k 9 26 0x30424c9516617e568b906ca825a83fa4a4b4144bb22a15a4495a8a8c615cb28c312a2d45988a9520fe4f853d1524c22a488e20d0abe5d8ad54454428a3e0955444d8b316a2a449881302a68a892748417cb39511262a231a821bd28a4b4bb11a4fc4d89f13710258d151212d42ed81282a383f89316a2a4990ca93f0e24dc908c616c59951186186a6849a822345a8992962a28f8cb4ccd519b17647c27c8f93257c338bf25a454870d52a61cc3c8611665c49288d07f3646096513218e5c8329251aa32c9388927c494a109b1762545096a0662eca92f44642a94e12a2ba2464b4c292a28ea897a1762855506c8c72f45f92d27c32869a2a33411e364c30e62448a8509a657ca086910e50c2f49f0c331c5396a0790fe22c578a319a4a85ea4a1869989296a4b43093216a17669aca0c32fc4793f1762bca795f0bd27cb90568bd29a4949f98627c2f4a72341b230c952a25e4998af17e2e4b291524c30c4dd1513721c9593f1322bca794346c1865688b0c32d44a95307110e12a498b91164945984396a10e6181fcc349cbb0a30fe4f82e4930c65789283eaba5e9aa12123c5f93109b4cc34d532565445794f24a4fca195f4f5110730c714f266136a69761f88f9322342243b8ad10652c3f91b1361cc659252a427cb31212d49d)))
(br 131
(br 136
(k 8 24 0x9098616a5d8650fe24c558d52ec8f95f29a4fca394f1565d55d2921aa8e857cc75e45348e89a0d92f58d06692aa886c88b10e28c408af126234488a12a6265551334f42546a8b55941866c93e1262bce10d533c27e59caa87b13e384c74542ec30cc734c0c65592322633c1846842ad65354938b90fe18e8a9761aa4544d05592a22d511151769e85593318e54ca194927a454cd09934c2ac2ad3d0b7454a98e113227cb504397630d550b912a18e5e8cf3652b)
(br 142
(k 8 36 0x5085d9863046c895a2a5f4515210930ad30cd521a1b2a99231024648a93d2aa5a4a087310660cb59872be0fc48d272fa24cbb29e1fc9b0931425484d89f22c1b499093384454458bd12e55847c55a5627c398b91b225e5049c8934348a9532dc5046254524e384468a12ea5944c91513e55ca999e334594aa8ab16e2a4908bb1c2518b785e97655c939552bc584968a3136524ab939142554668c116e17ab28d92a626470a1e0bd31e4844c8a1a5e618b996e54ca688f9c260ca387f4fc4fd4b05b4a197651cbd2a620c9f8b912330c26cbf05697a4b86791a19e4586c8a926454caf14518e5586794611222a679c28d870915176364be8870c74bc908cd0d92425b9550c34342ecab29e43c578568fe2a4d3)
(k 9 29 0x4ac514bd5046689113e544a492115e43cd080b689976484a191f14523e484ad97b2ac2ed0f145226524969a12429985daa26a89591a1ec17cd51562d49696512159c5b9764f48a85d926244594d92a2234508c130c30c545332640cf24cbb1863346388d13225c938c12a22bc508d927a4557d0a297a43ca7b1228a12630c59d41354c797d14119e6844b88d13227c3587b266898a12a2a686791354ca58639391523045e8a12a2334a591b11b33c5b86392643c9395528e1fc49ca191912f2dc51427a8e5948f92b14533c2f50d0bd2d46089592228410216e17c8fa826a94d0fa2d45095212d23e6a91b24e2858910d544bb05098e2dc5a8cd17a4c84b45e89d0ee284c19792ec5b95729654c4c8ab24e5444694744c274448bd31213aa08ab0c22a44f87f2a655c1a42ec812ca678908c72722a4a989529655c559263046690f1420eea888d1324d8634a29672565ecaf9892ec938638d25d44ad55051d7313646c5e94b3549386d2ca4085daf216e5a95719a3045088d1325457d02b4339365e89d13227c5085d96e2345a955365231161762d4938d910e4846794609323e4a8b534c0a117a2ad1f0c3304bea8a59448c9508fa664ac48c9d2fa6843596531c4d8918fe27e4cd470ad54434caf09193a34d2f2ba2ca9e861aaa28a5a8918ab123274a308fa8a13ab291927a4e4c49a14544551308b1152bc5199e09e95d28ab597d0fea08bd087186a38630f6284408cf46ce1)))
(br 137
(br 130
(k 8 21 0x17a16e2bc5b45b95633c509b2544d92462048c84d15a24c958b72cc166ad9825e415e1025597a1b49389551c2dc2dc5587b33c9d16519e658ad854cd92cca3127342364b29472be30c5b9431562564582d8a88fe16e50cb2a8a10e4b8b30b33642dcaf11954c1f48c9565e8598cb384bb0b32545792f19e4fc558bb12f4e46a8b92ca10250891966958c4aba182a29511b28a82dcbb0fe3642f4c329a24430ca998224c4e8cb1468f84983fa2a126494d923235415621c469aa4e84e9c20930828c9272ecc70b9088aba2dc599b2304d3)
(br 136
(k 8 21 0x12a29aa882f44d12a56c569764bc0d25d8c216a4dd7526228e545551792822445c8b515e6a88b354be88d1224bc578cd2ea4c4a894d17a2d58d12f27e968468d528e5ac979674cc26231cbb2b64cc4689907727c59a4a23e4fc668bb5944ccb78a38a357c6988d2ce49cb59532ae2a29b89ba5a1aa5952f13e95856848aa21aa9386a96e15eb28e10aa6782ad2d16e17aa88cf2e220427e4aaba234be86185ba56aa8654bd5b42f45588d31c0ca4fcc3594d9)
(k 9 26 0x2ae34c2428f92b2ac5d92713e31c52c2dcbb54c24caa95711e47d4709357454c2ed474fc574b285b0921545195b2a22344b89f0a951ccf1471b32ec24c3689f204508549561524e8910932bc24c8d15b4b4348cd0b74948a8c724c878cf27e49c5689f12b2bc19e87ab627e31c9d0b718ea38a3a360ad2b62d95f2364084e96a16a28e2d4511222be4089309328eb7854b4227ea184998e08f4fc67a660b7144c897115e24cb7a1a0ee51d270959265c9766a84e9411aa2aea38a12a22244f89519a1968f8b518e4c82bcbd1ec2ec8a8bd2a212e998ab2cc05f3548a92b2a24954725a1126587310213a1243691513223cb708124a4f8ad0b72a24a88a9821763d85b89d2d42ecb33842ecd34bc1aa28e62caf9762dd2f0ce23e4585a92e23e3f8a312f24c4944998217a6798625e494a28b50c72ca574c292121a1765e8579726044bccb13222c5195707f2d4d50af976408578bd54450afa1272f4929b22a2504ba88319a28c598599862442ec951422824c8599b2093194638d30f64f9762a4ab92721e6143688919a28c608d92ea1ec514552dc2ec8f96a16a47c968b71a45344a91a0fe33c284bb49433c5d8bd2ac43c92865274aa9150dfa822b61968f85b1391568a9270814fc5e88a9665484891f2d42447b12b4c4152868b690620428d430fe27e8c92713f57c515311660715952b0ab10f24c5722a12633c559225d88794719e909aa0bb4b4ab95b24a5341fc932324e45d49693947c4ac8793f2544fc5d8832ea5c495895504255510ab0f6624618ad1265988691f2ce4acba8b52a25e80f632828ab65d8a31665d44a95525616aa894b13aa982eca91322b42646591f354cf09697651d2138523)))
(br 103
(k 8 24 0x14d5948e8ad11a4ac6a8b70b62e43594d15e24c04d4ac4c523354b311b384a9116166888550b34140934bc1cd1b0bd4cc7089286a96e1dd2311b1aa579520d52f4908a116e538284a90ca598b9916244519110aa414cb13f1c21662bc9f8e10ae594d512e21c3489291a1c286859a3654c3d8830af26c458a320a4e848c414bd2cc4ac8896532c4691d21a17a9089315a6c89589884395226c868b913a2a23985ea3628413315eb59522dce112b1b29085ccd52cc88a5e22257c24d531c249d051111c2a6824ca917a4151d04495221c9691d2721aaa2893142144938a2a42544598b597223a8286a8d21668882884d902224908a12f44148692523e5ba460b2a56828b71223545c9832be32c548731065345951122cbb091a4a534cd)
(br 91
(k 8 30 0x1fcbd19a494548b51723544948f0bb1532f45c9060d5136869262344ca664444e9630f622c908b32ba4f41cc4e89e88f1123543849d12a5d8930a1ad68f8b319a58c264b510d34cae99624a34cd90d32e226c5089513d4ccb288d1123848f8b913a434599452d695826d1111e1c4449651325ac8f8d92be5dc3d8658ad35454c8b0e134c5c88d0d92cc4e90d54417695886a665189991f2ba5444e8c119a3645192b2a6a582745e9451722b4508c111a4bc4da5660cb18d329a29c518952a227e5991d41435425465a664745388d0f654cc49310bd1aa2b45a89d1821ec4994b0e14ac4c88d47c6681dd3328c4cc869362e412a5d95544432cb30a934c444d912b262828a890d2964b48e93148523)
(br 143
(k 6 23 0x8696b0a354c624932eca88a2a562a28889527e4142ec7f1721c44684ea1a9186b29622c4ac5d93721a2d48892134c24c990499c24944a8b529665c9f8d510e2b85e8549aa6591b)
(k 9 31 0x14d01ec9b48c49818cb32964aca29832865acb28571121fd332322a423a99996152bb8499aa5e831d3357c3642466c9664388b09328c0a22669787f2624ac4795113325e534659aa2e4aa926102224c696528a544a292d2d65cc48a862b6a69652ce2ca9c95529e12699890a624949f85e9434acd510d5c52307912f3548e8a90fe464bc96521c25e9995125663c439115bc4942a691a224acd9024ead95110e918530d52a22bc4b98950cbd0f622c2a25845ca865998329a091a8a5e94d1b2304cb2f25bc2f47f26e8284ac9325a5149388f26e484bb8b529a2a48e9334f44cc88812a5ea466a86954928a604b48a1a72624b085ea4a554b79792ba4dc9e92b4143891946cbb0bd256224828d91364680aaaa89548c578bf0c22b45e9630d616c8c92b0730514612c2244bd92718e292bc9111425d824cbb1466585d9122344a829d334352308725624a3545cc96952234134c118d2d450a461ac2051112325a4dc9094d2244a88b54d5b0978ad1424ccbb12324c3695512228c4689521aa8846cbb59423617331c5e8959aa624d083d84997a8684896a918a4b3612d2a4508af12e24c9b94d5dc4bca1b065d8998508ad12a14421ca917a624908c2a86918224579769585685d92d292548772f22bc2291112a3098354c25c4d8932aa2445f8a321a2355112b594458a29250ca4ac8d8450a9354b299631863a0a7085d8ad863a464988716a5bc889652a2414d31530d914e25e4d8b52322a46a97a27aae853a7e0cb3550d08d9b24385a9121ac3f824cd94ac458a3123384699320d50814bc929370d550c508af0549aa6583d88729e545b30a4a464c4a6b1e1262c83d92a2622bca4afa1264b4929312a2b593f56c1c291a0a2b6b78770934344351b14d4cc4585352f24e1fcab8a72cc468991b24f49d)))))))))
(br 129
(br 97
(br 139
(br 86
(k 7 24 0x398930954b43d414af29c4591b2262cc4d85299a2ac408b90cd1824f847cc122222c9689b29a4f4534cd41c29c29d3d34c2549e88a14a34c46ccd2fc41caa8b911a2f42f4c115429c8882dafa5542297129a638668498b96344897d2ba4b4838c118e32857870a3e5a85a9aa2aa2cc438930d327ca389b0ce22c1566988129c4fcc111e2d50b02bc8d2965ccad8a115b122335931362b649a221244493b21635515)
(k 9 26 0xe1222c78ab2ce1e43f9410e12bca68bd14a15e699131aa22a4145588b17a2d46a8d30ab0d52251f060a0a31c579712ca51c8f8b922a254a71271a652a722e25f84dd150ab4cc9708a8bf23e2d53958c15b24cb393f0fe4dc658ab14a2bc670ab47c5a8bf16625853851c8d0f634c558930c20c24489717226cb185b27e2cc4c9571163398a33457c5393f2266c86ca164e4c514e18c5587092a22a828a3b32574598990ab1a65286297e1426388f9161aa5c89e888937524b510211529cc10ad95e9b8bf22655c838b092e2e4c518231c8a8449420da4453d06d292458810c557446c9b9a6aa84d8bf14e4c469a1629a0ee889b22aa3644c8ac93926282888a2a1b45252d0a9a3ea68839aa18a7086c9022b647cc70d914e234c158c594315311822b6c68a496a2246c8812ba1b28c8858d9534065314af12618c40959156524354b51822244da2a1b23151318e26226e8a88914d59c8c9134ec31c5584995e0ee52a3e29a5548b5c4910c711318e1dc910d632c19d0711611e9c86297e2e2314b315942c2fa489371024b48a91121634c2ccc758c2cc4898214a31446cd30a49b2b89a516628e8589cac62224f4551c22324a8b8a0a18e968448671226094e0ce17e2646a85d102488a514213b34ca705a97e8588a982aa8cd5fc2425a90b1492164c49c94117a4b4d085aa3e112a69051829b8930e6091254a7062aa630485aca0c12246292d14e42cab1211221b43f8a7204444b90c52aa6a84dc8fafe19c4988fa266988f84dab641c8298e14d29442d4129224c4fd230bf2822d559137046a391112359453531131132629b212327e52d371374e4558499110c65649d92d5242bccb12d25e4d8122628adada888cb12647d3109b34c4dd0b4549f))
(br 131
(k 9 26 0x1561a64ccbb18a4544cc8aaa22825a9270931761e427d4d10231c5aa4214a504a68691422b46a84ca662042d4bd00718a468529411565345688934c514870933044cccd15949c24c95855a5e638608ce11e2b63d8448f22b6388cf8ee0ee2783c90e1361dc2a9025e4534a509b17c4e51f11f1364ec55a6628e9788f824c9f254a4aa216a2ac2d86734c0ee4f98a5d8568bb0670339565d9aa284b288717a2aa5f8c519a308a0851a9a16a5e87b0b51dc564870c14bc5347905e93e5d89115f0ee529b29185d8ac97a304488ad2aa538248ad2466a9392ea554790da28c668c10d52d448c6c94a2844c84f91a1ac544c50c525c14ac794e5fc2d53f15e4549eafa25e2da60c244909a65d85d95e25e4984f44a92129caa92329a5ec8d0a727a4ec96afe1265f84d8bf25a4f834cbb4ac4bc6993d2562bcaa88d16d09a4f8bf1c42e44b55b14d554998bf49c14aa09372aa1a65a816a9ba4ea68aaa2a6c8a695d24e2ba6c8bd25a9f8254b08ab132968ac93f3064bcbe96d2ca2ac99aa212c3393d0b24842bcbd3151135a628c74555d3322f48d97522649c868d6a32156a294924228a998b511126618a53aaa22a4645394512e26c9388b0f621ca4888a664859b0a398a14e2ea7214729d231452665249c96333629c9f94747c47c484c53542243395a25ea682d4470a748c8f94d26625c464af24c31c498524932b45a95d0ad4f49c89b14658caa867504e1)
(br 99
(k 9 24 0x1025849583957c57c9b09f24c9084dc47abe1aa1655649947c47c5da820bb594bd15f5e42986c9360f646c338a115f26c2ecad11f5e423c9f2ae14c958d956c3026a9190c228460a2a12659a4612323c2f86aa2a2e45786b226698918ad9764ad3b0ad95511a264cb92d2f251c4fa469385e89523e5393d0aa94e624328b51aa4b49293b0e25e4b289f08d94e4ecd30569a69584da662cc4cca3a4e25e4989594715e2b44f95544c49c26c91a8e2669b9768882ac568509192ed370c791e5384f055a6e44caf8d9256ab88a95e24ebc88a9aa5944982b4d311111e48c9b22a5b4535331152cc2bed8a6e2666a9274bc26e8a93e2b213e1aa13eacabe9b97f09e5acab89356c4ac11ab194205d49cbb0994642829593e2ce6a8a72e22b51f4144541e4bd16a22a5088a8be52425e5da7a56c1fd5715b59c4a84f926276414a70a72264789795e454539425e49e949266142578508da4143285392a17d29cc10cd2643f89597a22a5a8488c222a6a8574bb44d3709314e5984f4bb11a2043092d2ea51c2845789f5544c895166354958509129384484bc5a8971265d9421492846094e17c6684693e5d44acb8a0a13e2ac8289916aa085d9aa13e22427d5b2562ac9547ce1)
(br 95
(br 130
(k 7 26 0x4944491a48c4c93115d49cb584fa3e1224b8938d21749784ca226288595b27246c9da6e264318730fe519b125658c978ab29419cbd127132554ab86710e224ad0712e4a284c8ad2729f848c5c8972b25188725e22256a2a15a1fc3149f23e294d30a31a613e919451565389792b13e14c5188f10e55caa92613d2a22eaa4848aba2225e9410e29b848a5e0652654524e1322f48f11146c28a488872aa49c2451b5ac2929197224cd9)
(k 9 27 0x8f855c51a3e0fe47d3725e0ee23a4615e2d4970992b44dd5b0ce1810d315eaf9832e26a84c9024c515048a2a137354c527e1acab8a32b63348d1371231dd41048a469981dcb28d548cab0b51232648727a14113e2241e8812ce184438650f219c48932234d909114a5386309b8873648f8a715a28cbd1370ae1ac9e97f2b65053b0919aa3652704bc7f16a24515155314b28b8a660458815c5374943144dd2f2ae22c4b93335628d2b0a726c244528d511621c4b8bd15a2045c8631362d43c93e0c55949e92b1514545698913621d3f1552664b52708d1324cc5c94125e49c5592124a2f44895d13f132cc89584ca5e9e895a366c89693d24d1128c4f86b0fe2249e9652d64fc27c13e8887f1aaa48892d43555d1265649f44449ae21155c4aeafe062448a71562343393d0c69786288a1aa3684f8a30f2224228929114dc5a91b3649086a8612222228a8711125448c93d2424c46c8b21224084f88896a5c9410a326226e5048893e1fc978b52424fc5594a0a520452d2515666827c9926e2e42acd519a8f85c45188b0da204ba8b514a575372c6514af84dc889212963b9271664ec299aa11c664870918fe49c9893d19ab384c8d508e5255b0d329c2cc9314516a8f85a8d51224ec5588d14a5742d86714e9f95a2a2364b288712e2bab186110213ec693d2f41322a2568a894a5044ed554dc21c21d2712e5c89297a2e26285c8d3282a28264a091110e245372ac564a093d2aa9f8b89150922b2888bd2aa2229396a13d2ba504aa91527e9b851972514b58ae1672e459d4515628d650224a34dc568b51266a89f88b1675151f4ad0b))
(br 143
(k 9 29 0x5789513e958913521ccb987b07095e29a668c116a364770bb2e42bc6b0892842bc62a5a176408a694a24d2f0954644bccb1670668fe314499152420ee4f9c2478b686a85da5a709452ba454ad04f90e9f8978cd55c52c5cc8915a538a699715c2d43545129a2942ae6a9810da28445abe5c4cd8bd11a14a464a70bb0ec65c8c88d2564884ac9f21c13e1dd452725b4b28cd1822ec5188d0d545452d250bb53429cd356429ca687f24c244e10709763564894733662c5cae613e3548a95a11296a4625a9384f84fa5e204b18958698be2e6578a52a65345a8a3354d483b14e4b8328b522a2b2a289724224c40a7a0916c460ca994524a09f32ebf9252c6384a09494dc15ecb8872da34c7085598a30571072ac8a9ad646c5c43b0a529c5c82e49f24c29c4dc9f0b25acc68498da2f427d5d0af0e4b1b521761761246595b3261e49f1726a8579452ae49cb391b1aa9585192b05129c508b90764c44988f12b3046a8e11a613f23cbb48c26e488d91323545e8a12462d62445198f14a354ae9232eca28b92c6b98cc8a514e9e81dc93246514248a11161aa3f8a50d527cad41414a14262c2fe9f8a52544948f3321fd5934e232c384dca2aae128cb9265ac24d4711966c1ac629960ee5392727c56429d4512a2f4a095114a0cd27da929a5ac32eaca8e48413e2886512e0951901dd0524eac92224c399124f45345754128a5c4928970d926427ce11264f45e90213e56824c8293e5c85da363550b)
(k 8 27 0x3888a8fea88cb047996629412425242a2be9492825acac9874ac898ee2a2b3856a9a0ee2ed3d14b09c16a6288e0ee998218629212ec9713d2d64488994b24c1aa3f90e20a2445684798a4843994e29a29a9ba8e4344452d031a2a25c9996719629c58456ada17a9e89ea924b4a088aa1a16a9094d38412e888528828765390d0953543844497627c499a60a88654142b5111669b96b05d9594dd3b08f09f2ccd51531534dd130a88bd4151b1111134ac9eab620a6585da5e29a1ac9da8e1aa868cd9b126249427c528bd1364bd592a64649c84948f1591b1584b98772369b89b15a4642ec5687618a5787f0574cc9786c9728285e93910b5644dca51592bc5ca7a222a382a29b85d93e8292f28e56caca4613723c4dcbb1594f49093323251c2324a9020aa249c22aa8694e057a2248c62ab65044dd3d4b527))))))
(br 105
(br 112
(k 9 30 0x2ac6097f10e23c568830ae11a8389f19a19a45d2f0a7a8e9382b95e22248c979452943050512f07f27c578790961123d8a70b548c23cc107b1342249ea2e12a27a45cb518228e535650f25e4930ab18e29d0547c29c6688f95a30848ca914a2046088f94e21cb591122e554cb0ab13e14ea38935444bcb30a729c5586119cc6827ca908d29c5b0871824a8538aa28e4c84908f13e3999f04498e47d2b08911a6a8792d225a3684487a13e5a89708f12a224a599f31a544b495e13e29c3d86b32c2ce5a8612aa4444093d112234a885f1963f83f8af14e2542288d2a213eaa98d2c612632d3907a2d4a107f15e5e4c788f93e304658892c613e4b89622e12f21c4f95e6689d88fa2e4188b8a718e20cb34542d427cc113727a4bc8f8ab175514a70c211e49829cab32c584978ab2423542594d28246c8892328a464b886122a20cb32568584f52f1aa54c5a85791e4345594522a0a514e25d2f47c28a53a1613727d8b08f95e42c4b8c114226c458ad16a4455f060912a085288f4ec525230a508a94527c8293d2468f8ad2041dc9311f20cbb)
(br 83
(k 5 15 0x13212228a9c89f15230505055a0a8891f2e4639672b650c5a92719a5684f9762bc244bf1114dc41907)
(br 106
(k 9 26 0x9c823d1f48c578bf1670be454b084cafa1249285f86d54424d211229788309914a2ac3f93e22c246638af1672245fab608947c528a932c50447c4fa5e51cc99210925f4459612d44b42e5514442d48f844cc72ac579072222e432cbf1169b8498c73029d84f96623e12a22a4389311e25c888b91022242e43c8611125f8ad16a9785f93748c1dc5041e46315211e8f94713610e408b50a62a25fa5e156256a8a4622cada0e26e2bd5315126e9d827d2320a3d9761510af2941e45a93e51c8f9764ec4c8c749c2fc4b4a4a2a27c9d97d1165551713701fcbb18c1fcad12e0fe4c89b91610e598b28c20634dd4b0811769d8258ad47c2424b9260c65549da2e23e4197e51d0b13907b2449588306d26c4a92725e122548639321525288b1392cc31d790c723c2acbb09147c2ec8b85916629495a4620e31cc08672e225d5b0ab544294bf2341886d5c42d02a294458298821763e84d08a1744a88b91225e4142b636a2245c968e2222c083694522a544ae89509a175611051762cc418730fe054208a511a2244a84d08a175a11560e42224887d1711c44491914417e489322222493e2462a455888a4a5144a92d48424429297a0a18e4c814a722a29089c95617e9d88b1064985f94742cc5)
(k 8 29 0x244598bf04895e2fcc510b14547d2b05b4e46084c871182504a288112618c4898e1564484d92b2be18ea388f24e2e4d91175550505995624c6395a20c5051f18e4c445d390c75e4a2855aa21343f9432b62b459a0a4dc939550ab2bc9690d17e24c9f08595d15a1b24f88f14731d052f2234919372a249c368cd16a514adafa1171713145acaf0c72a44888912621c6090b0d918c4795f14a558b505593e2bc3c8cd1223045a93947c418bf59447c9b89b055a0a1fc5095b2a24f4cb0c724c45cb319a2d45795527220c93a9a08d8ae8297d31654c9396117243447857a9a20a9188284897e564be89324651c3b88f57c47c939470f654c45ace53c9b97611325e28e8b88f2be5595b2ce49c46cbf29a494969551422d49ba2209798e27c31d4715a54451c40a3e8288f97623c5a95f26e8a907))))
(br 99
(br 112
(br 93
(k 9 27 0x15b4ec439430c62ac57c9f29e276bf94d3162469984b5154442ad4914f0fe21c2ac5f4f444c2244185324c919370c513b3548f08f0cc57d9b14229cbf8918a10908be2853b14e63cb983ba6e66c8295606953c630a314e19c2997f28620d7709314948d5304789b1022f8a12ee2d4278b297a0fc21c7f18a2289689d9134ac4ed1917a2241f49b8a107e50c44abe2564d88c92e4fa8e24608f1565943e8832745e9b50a94f41564ea0a3345aa8e1ec51d3350415b57ccd93e282a789db062be2b643a4618c2f53d0918f699a4e14121cb18ac93e11e2e81ac9d2042748912d27a48c4f491a0aa384f92e20a5386a49d2fe46cab1672f42ac449392b26282f8870925a88292613e2ac2e9592421643c8a7102454cd1892851f18908108cb28450bd22464c7d0ca27c275050a11022582854f45427cd504f8965484844f8cb3122cd4f5dc1744092d0ae8989ea4e18a2849b09e8d522a248b321c284438610ca314910a10665649392d22248cb521c6592728644c958411aa51c319491360cc2045e52328e5941984392e0e8890fa136575213162469984b96624e5382b9652f4628a159c1a4508af91222a4388133409e9589f26659ca794311e44c538b34ed2f)
(br 98
(k 7 18 0xafa6e578bd09e29c25c572c6174a38af92612615eaf9061262d4598fe29e58ca38bd2729189d8912ca22e24c8323c4e42ba5e19a4ec2d9631660cd2b017d4f1051fd470212bca989c85edbf4ad2f11227641897a465589581d0a2132658b19062442ad072428f89d95d15d41451d5511752452579147444a28a3888ab24b4a2a2a2764e493a0e0ca908ad9474dc23c65a5e20a8f83e91212e1b42253b2f49f)
(k 9 25 0xa29052aa0fe2aca7956554af94322623d470ab21c51d172744f4591474ac13c909260c49229eab603f9452753d0a728e4791b09e6845589325648c8305396a15517a2a446a7a90848a0a3544a97f2ea46cb495e1472b65394522448482ae20ab4f449a7214e4e4a192b29241c869132362c651d2f0f627a44aca15f24653c57d3b126aa93725620e55888a5e1269c85356511324e304a18a329e0ee5793a13420c8914e2268b8a7a5e48c48d3b51c2aca386b14f4ec3d8af2be4ac594cc5945588927c44c9e9551260c614e5549113324c66d132d64848d883286a381fd2f2aa3d89ea0e14ead8899234e44849f09f1069384ed470f66a88892f21d790b515224c2bd0d28a2f4a687312d29a5148911732c508488af4142bc7f09329c2a45381d09217d231a94bc042a08b51962a49187314e58cbf88122e6680ca9597117c51d0512227a509391a94bc2e889902272918cd0991225a89504b122498a728a5584e850a562bc3992f09d32c53ace8f84e91f22e266839530e61064494f1554dc97841a8a0912a48b9072264d9192ba15246c9b91f25e4ac659852ba9e8c2886897895a8a32c9187b2743f9792ea63d6b12b5c48c8658c6232899560af26e27c9d07d2a4a304788a22245c978fe4b4368592d429e9d8a32fe23c4f89ea5e45c4182296a2bcc10832863364bd371374acb309f11a21c284ab16611a918494e45542ad470b345c18d3909a20c5788f0ab1ec4444089b27ca712b2224644153d25a4e447c9987b1462ac53a4623e2d98f2860b69d88893e2724b45f5552e28b84e91f15e838478af0662ac918b4a3e1782bd4727a53c889a531e45ccd1555e42bcb324d15)))
(br 106
(k 9 27 0x2cd232e245c22e3d92b19623255b2623e3884693e2445c44e91b25615e8295228eb3859a762464984eca94bc47d2511710519632641a3e4ac8d92511f48c9d85f92b13e23c658ad10e97abe10624c558c60ab4bc53cb1a4627c8b9472363f846a220be45c5f95f25e2ce3f92526c4bc4ed1750c24c47d1715e1fc23eb3a464ed5b2fa09b4bc10eb88ab2a4132a491a50c27d7f10607f4cd1718148c244c494323e4985149f1265a45188315a48c469812244444457f3225852d0b0a0a4445147124a26d2b147123205191911435848c917302308298548c21143e8af96a26ca19814e51512313645cc891125e4e44389f49c4ecc996750c8992527624ca698b2924852f08718c9b826d470c62a451c95a6e4f9190972e69388311141c4ec938f62f44bc5489b4cc2449795656c51c2be4e91e32c49ca91390fc598bd2562fc4649f11526c2b831a5e1364ac9313717e5588309b24e58d0748c564b894d37e5b4a38493125043485f0a959c3d89323249cc0a3e0999028c8489522544cc9b0a22c29788fb2222a8889292b15c465270a908713e4e8ab504134bd414bb12f1a325e0334149f24a25e9d92224a558b09a124a554598ab0a62a52317a12251d170b88e24c845082a8e144b496d35a5948a93332a156a29250e230845d3924ac0891a421761265788a93e1842bd172420da2288a92b2cc558bd4445c4564712560e2a384930248448567048ae28286147cc5)
(k 9 34 0x1331470a147c2fad69589293e3641643e8fe2cc23450a6e0932a4a389513e5053911f244538bd92327a2fcc4936464568569635b413ea392527a66c5f8488d64ecb198915214e9c893147364658c628e2da4984e467314b188c94124a314d90a08c5262245474ac0fe629150f41fc4e93e62424432a3e23256a2623e09e94e1424491145cb509f11a26c91a5e2663f8c9aba12c47c672b623e32856c8323e4cc9e8b914626cd90aa1b25684991109892a6c93d13629a91850a3e59c97a8e4ac4c451c9888313e27a19888a5a8b92b2b24bc909233148684fa4a51429c51c478ce44c304339262fc16c9b0a169419d630934ac2626293e27a1469b849a5613e5f91324a6c89b8930d958c5092718a8f85189b21c49c4d87f2c65044f8872b5052f4053d4717cbe97913a534a2ada574b195728a534ac9bf3360d6a9a6e5044552b06348c49831a5e2562fd6b2ac9295b0929562b49594129a4644994547cb38198a219305493a13a628d62564b86306b29c17c9b2ac28855a4659c2b8934cc594a0abe08d5b44d855a3257cd90bc956365894149d8b51323357109f0292bd9271f4a91721a42ac2b86911c2a8d0a3213e4bc9b12f23e5f84a89713e26c5c8a90f25c44885ea6262854cab25e2fc9da6613649a0a23e4cd4d11123c15a0d6439651524646592310611951c979362d4628892f42f8bf286af85147d10224cbe96722a17c668911522e4438b514451d4f20e5d955)))
(k 9 27 0xc515e1124ac44425688a6e59452854a8a26e4096304fa3e9ca5e70826e222ad92d2ba4f881385270a546c25e4fa1a097a0a93afa04391528a979c2b58709370a71372d25b4bf9752ca5349e86d2d6254e11828f8aaac24ac5a91b106858244869372bc2e91b2fa204a28a514658caa8d916a3144193208d97627d2f03849092d57c9f25e4f48d9392561cc40a3e434419412d65e89c84a88293a1843687b5442755b13212d4bc8a8612421e4ad8e114a1a4c509f14149d1f21624e408bd1462d4999aa20a5fcb19390a90d510e1c28a93d272578c11114149995714e13e408b517a9786708720c6c83349f1464f495a1655817a2948297646ca298934e60cb29711322aca713712c3129392211b49d391aa21a958ab90691829c4185589f106154348872f49384196a859151225549c8bb05590b11f27c4558b176548a0a4e544246528ab28c28d1b1154441248715e13e264d90893042ad6b0af5544bc5eac282842c3b8cd2c647c5395724a559392362ecaaa7e4341554fc3f857c9b89b8c65d9210da2649d42c5289913647c4ba161b4519612224b4ad88b2d4222a492d286939390318811272e2204a52ecac9a30b24e48f86d132978af1591122651508711625c408911511c44d91f0a54649f07128a434e698b106524b8897a3e2bd411450e626c9795128227c3888b0fe4e457a0a4cc2bcab17a6a97e062aaa2544587323e5784f8aa89998a5785d0c248cd523614a3188f90e2842648910208125d0b115414354bf17118a5582ac708d52bca68872822853904893a2aca704f9c20e49e9392661c24088329a504c104e90b2449693923e1ac9e8c514e5a86089095242cbd0c5156224cd0a0a0a48c99921262444a192727a46c418bf36517))))
(br 105
(br 131
(br 112
(k 8 24 0xaa8a296a12a6089128e534534ad16748c528a121e2a4a783d83da1e1165693913d45c4351d123524434c323607f58c0852111a28a6185bb1e4752b08f097294ab0ad1522825a9472ca2ca8b8474af2545248f18d09a51c3c96321e908a524d1f06392147c8e8d52ba5551110e0fe07f45cb50810da614a996713263cc705b8feae8610c72245445917e22e6686692f4346a88f9822e61268f9528a8aaa1a1acd69832ee5945b95928e9999b31652c8f8a4877474474ab030a4663863a7a5744bd1512115a8884bd372721cc6382f2de63c2d91f32612626d6333621c2857b1aa48d1710d0b548c6a9512424448b29c152205151154345289597e14a454550a92ac5851114122e1dc889169791f22e23c4589b14629ca692311524c578651122448896528263832a921062bc88a4218e4e4a488924222c4886522e618525212b415e31ca922e1368e844922264ae95112f5948a911354cf)
(br 106
(k 9 28 0x26653d2128652c5696d2fa564a992b23a314af12b31c5044ad2f0d26049099e19e21e2f299a4229c4c8c52569687705798925a90959096a4263cacb42256629810e20ba4844c92f50424cb52baa388685689b4b4a59472a64ac8912f12b484628b50c51243687718e1e48797909a6051f0a0a1a4aca295316a15624aca2564cca394510f2ce1dc8f88131c910a904d12f5f4c0af25954907729250cbc867aa64582e422d4956ca387f1612444848108931ca9a4267a8e5b44b5452b25343e8ab0a26445a8a511a1c4488892c25bd790c71492a5330cf18eb285389b12a2244694d1615948e8449222d43b8a54344cca095f3221762ceada5a5145249129616e558498b74ad1f16112b504b39653152302ed0d0fe3146388d16ab0899454524c48ad21e51c4ac878b5594a292f2425548aaa211f0309024b4ad4845586798e31431c912662baa88ae8aeaaa5283c8b959426c47a2a10e454b54445042942258147cb08a72aa474c98a08612bc5047f0a523e628a692223a8a8454cf5241844095d1123148aafa2ca3141fd1514a888268cf06147c62a4211d4b4aa91114e2b49094322d17)
(br 103
(k 8 31 0xa69322343695921a5052324e52c128452a26142c8930f2364579192a64e49e95d294434cd15a25e47cc28a1292604a90504a5515210908a92957515924643c3698a2921b247c9686d0ee3152151c2c624459561294244c50c21b22564096d3124b4369475041224594248447cad45c22e5144885d48928a3649393d22ca386ca5e14122c9ea425286d15a4b43b8c718a2a8508712a22a433a2a059684ac86930259408a11a2a88b06a624a11321e4b298e144328328a9244114711654343645494a08b28a5292d48429541071242244c5474534b193d2822b46282940aeb29022ac2a91525e14a9b8ad4f42955126651c205410ab3152b1411cc2ac61cb929a2b4a08a11dc27a5746531c31c3344c8a10fa6b45dacaa485ec2e89b14633462a2a264ad87324622c488da23c53462a2614d49cae88f0c2116398bb1462bc558650813342e8a12fa1b4638ad48511)
(k 9 28 0x7f1166c94a1568a85594e24c31d910c7594a38a12853d11a106499630af18e9683faaa3344444095a3049ca2a484868a91165341064991f2542c82c6959b24cc868af2aa2a49c89529423a5291514b4444189bac6254a39330a54e4a745c242408931b24548908b94a25486a46095a6e54c5c9b223c45cab21a184968af1821b43b8c715224c21c952d6a082586c93707324c53a2215a918ab11e4e4a392f12a4342c8a92d41f42052b2eca28aa8558a28ab31c3b88f92a46caa8c51168e8a6ace5445285f13923cae9470bb04f4752105591e26463a8218e24c5391518a5fc29c9915347d1104bab666cb589111f4443b91b156314aa8bb10619c5b8908831222648f1555742f87e25e2b28e8c623a4384388ea1a5f88e8a297e25c9e91118a4dca393322a4bc23aaf98e4845d86c8c612e5589790e2222f8afa1a958638a717621c558892ce3149090d16a294a095e1b2093099364af14a444afa561b22d817c9346c5054711d29c2225395625e4549b0950da4444d8b9156628a691622a22a5c91b15e5045a8c51414345297e27a2d49192d27251cac94112a0953645a94a286a68b1b3617e3d8af1562de538c50ab4851f45cc3))))
(br 133
(br 139
(k 9 28 0x6584f9b246c488950d61565089095212c2ccad0cb24ca384f99a12e3646095311a3343596b28e1fd6509f55432c634b329421c8982f94a5544898a1265a8558772e40da629332421fcd509f13b2563b85ca3e15a1f86b30c54c40a1e1aa1fc608c320c2e43f95914a0ce8f8b519a2846093b1661aa604c99152ba4c49393325e554829961aa4650f10527c43c83095142454528ad1aa2d44991f2a670815d47077204659590ad27c508791261f81ac5f0771fc9791f30ca70d5046cd521e385492562761f8ee4bc2d83da3e22c2055913d5ac102709262ca554438b92d646ca505294e1848a86d1822d4204d532c0d65286116a4546288b172548708772cc6c84090522a24cb58c527cbf06a8a929a408668a95945c89e9421546291d115364a085695323649c9897d25e3142cd6b0ba44d050b918b414628671aa8f8988aea822ba4ad3b2364f48e88d8c519a5945c89f6146045b14e13e5f833a3e0b65488fa4229ab594a6783b8cf10615d504d911d29c43c9322616665852aca4bc909052cc959892424eca68c392b32c978c12e244c98865a821614aca390f25e2fcb88c129a484d90a50fa29c4ca0a0829532aaa0a5632c474a129ab786c90521e2cc4143d06a1fc538cb08a2643098d1821b51908a942364828ee0b6414ad0829b24ec6584524c32c9511d27a1143b9711824bca09312ea2a4668a99262c28a94d09541465913594810a50a9a825a44c9b24f45092f1821323f9992e214a549650ee1b41fc9524244d1f040a5633c21c4c86111a1646687d11224c7f07f2b44b8c11161323b86795211d2949511326697833a2a5582943d12623463455081454284a90a54844c8cd0da5c8594a514213ea096a11d47c4ed5d2425548a8cb354b7)
(br 144
(k 9 30 0x17e149355273121c2a08be98628a4744bcd54ec32d7114f1674bd4d06596e5149311d28425e9389586b2fca6899a2659c6287f1264f51105fa9263c9793b226a38b08bf23a5245a8c51c25143293e6042e4a988b1662548d9453644ac6595603091157481152544354b72561028c9691162eaa08628889564f8a0ada16e9e852a4a1792a2524d0a761025153d28204b5152f2562a6939692da7086a8cfaa61dca78d593e64c938bb2d25245155f31633e558a797261d4d47c1768f9331aa0bb49d3b2fe15a9797112527c2945b85b2ee57c9794951415a20cd522218c368ab04a27c288ae99a14a9286aa92348a485ca225984f98a0a54ec468a90fe22451455a822e45053d1273852b08fa761845ad312664f4449252fa314a09232223b88893b474444a108f94a49c3b8970ca2844691d24a6c99e5e492995342314d52fe5acb39993162e44396922228e9381dd3b46cbe9232c215b2d659d452d26846c9512ba5c51913b4bc614a298b2d2234ad96b2ce49caf89f29e9596d12b554a484ec3b8bb51446d2f1454ac2fccb08924a939c21513546c98913b3153112b23e32ca498b18a5148da7a27a16e5153b4750f)
(br 149
(br 103
(k 8 18 0x2ecab1dc898a32844c83b98a29430c6b0a52dc06694a28c8b204514bb18a418669372b44941dc9d88b0fc3389b94a14a5d84089728c8f97716e5f93715aa489727628c47d6707714547cb70771ac998a10c08ee4cc2f95626e9389da265486285f8ab1064591135415a2a53b1425246c84fa3e354bb8b71561fc35a5e16b22c4ed491b25fc1525b9561fc978a113d44441829a4e5c84ed251594549991115d1373652713d2049888aa921c22dc53d1d514132508b72fa5c48a91133e3643fa5e24a5150f087131514a79275042448e9410da1e4518a91566286ca0a0f228c528a9354b3)
(k 9 31 0x3b83ba3e3149f186294d51612648a840a3a494aa84ec5850f24c6c87f1cc4c55122228a9e8a798950436e65ad60ee9986a91f22c354aa93d13b514b58970be5043f90609943cb08a31b320c9987f3165046185f15c4c4a29412221fc9e89f2d248d670b513d28a2950f0a935420d8711f27c0fc87a9e152178970be59d532261aa6dc2487f0a92c2408b792a9796e0e147c618ca02eca912a8f85f09e5b8c0b0e1fcaf99f326152899330c65582dd452fe354cf92f2a6a382aa448829aa3649e96e6547095f0ca1aa878c549c47c16e828ab2665498118a36416e5c5452d628cbf8632a25042f91630c8894928e1fc328e12be49c6b07303e8a10a25b8bfa2a4746588927c248a30ca2ac548454ac96e444328552042224544696e3652f08b0ee9382a92e222358c506596e264358d92542dc5493b29443c4591335432ce12be5253705aa8a2446091d3024f47094115651c32c3ba6e4bc6195f13e1963f8878d616e8885b9425246290e14a36421d1d10f4ec8289908607f2848895316a358878c21942b814a284b722a6c8a94bc1fc878a932c415272922ec708d518a59824a474e127a1c2a4a6e26ea2861a7613e494a283f29e4589da0a0e11a50f0a48813845b045a225b84ed4514ab28878c310f2dc930890c21466283d22a2ec9789728e294d513d0b70b69d8a511a314a900a44888327c9e8610ee708991462dc4987f16a354cb08116a2b406327c99a6e49cc336427cba8a296e4bc4b8c314644493a3e5f88285486097e5448b3325ac4386d2be354a38b30a94bc888a89866142dd271530b74ec508992be8784dcbf524b9))
(k 9 30 0x4cc9b93b1461b46a9c21052ec8f95b14622cb38b6176938c112e1c2538478a7234439150872e428a8f91b26e3545c91523a5042053b11f4bcad88fa4e17e9182fd0529ccf0a71aa5a82d41c9c21f4a389f2464543094d2820d6828731aa4c819e6a8ee0e43095b25e19e8f8c128e134c50e128448ca38972ac5546a8c116abc98d27a53430a6e21c8a8992a62dc26e4649891528a2ec488e116a5255329c2d49f1112941c4c509741424a8789f28455811553d671152469b93d29a26e8e8515232d692a9261cbb8b71452b22dc8791d4ec4eca50a121e4951112321e2ec88a5e1023548292516e22aac8a52224655d33c17629c6a86a85ca222eccf0d525c2d49f18aa48a51491aa8790513729e5ba4e5988906a94e498b78a5065564cd8a4b0a21e4091125e0ca8289718a2fc5a9b20c2276598a122a30c529512ca36414ea493143c5b8892541272665d92f26e1fc4b8a70aa254509552a22ace118a2d42ccd510e65913))))
(br 137
(br 139
(k 8 23 0x2ca2a4d516a15a889051963142ba3e1aa314af11f2b2b78484578b91424442b9051028f94a2724385692e20a3148c84d2440f66aaaa29e0fe4cd054ac31420cc72f623e3f8ab25e5bcc68672aa4ac4d88712e6184486a8a91862acc508e26cb48b30ee0fe5b92727c30c484558472725748f9aa1125b8a151c3165b8a386295632d052fa5849b92d0c7204869550b72944146590e3586a854912152152828691724846104f8ad12e8faba1229d8cd06d1022445489f1362cc990892765286a98d43429482b0a152ac84f8611aa4dc968ab2964ecaca2226250444832952264c48634af4644ed39163434354194b94b42e4cd5942765294726228e9092d222628b2942678a084aa5a25a5b9190aea821650523e15630c388872d631c9d937262a39210ba96e5690d36419e5486795a2943546512e574a38872421544a90516a554e1)
(br 134
(k 8 25 0x27c598af29427cd533c47d392aa11248883093a5e47c9c94512f59c9ba1e21e21e6a8914cc33c12a6a89b13e48c61a5e1362098b10612a224af15625cbb12726ea8897a2a4ed151222545295124230cca94d06a28c4695b0bb2425a496857182534558a50fe8f96b0b70b7545230c216e4ecaa89f31c17652a822ca47c978a10d2454598c31022344795b13e1765285299a2769089daa220c47c96a82678958bb23e554a897349c27ca092e70843c5d9452724cd2f22a358d9)
(br 149
(k 8 29 0x28e46c9c95d28a18a235154bc22220450a8e938828d52242dc7f0af26451ca51471021dc968a124e3589b915166a88578b336428e97ab60c34bcad897ab215c5046b0c54ec1fcb732e44415e6a8b71b230c88861a422254710549cc705ba0a9984dc0fe63a5e1523086b07a1dc8292d07f2ec938834548885da667082766a98a4cc3f8d943c52c0d54553b25aac9212a22ca2ed3b19a58c4ecb7272a792113b51c5650f15a4cca59512367089713b4dc2b28a8a92bc1aa96aea2b2628508b315e528599b226e24a48d474444ec6a96523652ccf99b34e57cc792330a5d4a78772662bca3a821aa5c4b194f12f294264d9159544c79312421b2a092d106a28888c525a1725291922a938448a517227254857a961529986288a56c1c5151414c4b18691112ccae8c690243c6c945414cf)
(k 9 28 0x11f22223e7085c8ab1594446a88a95a6798511115ab88444cf1ac3426786b14a2d4a295548431c31a9099ea086785b8cb47c9da0a0994bc508ab0a10a14ec8faba18e3b89795a3345c86a95e276a084ca8a23e828a52a44ec4c8a927ca389794d2849389115a7089d8b72ce878a396511aa089d8a11dc668c10e132c5785752f1322b41f5410995142b51547c5a90514a448584cf544444444cf21e20c3088912e14aa085286aa22408af28a5d82dc4dd1f4848b0828d524257c3da3e294a88bb25425e409150fe32c4b89f15e444a89052b22ba5b966163099171272264a29522768a99e32c5598e2cabd9550cf2cc2b6908b743c5695f1416844b58d1452225d8888cf54433c136b38e105b4eca29151822d45b88b156638cb20a44a4616e4449b82accf31c4a96512d4bca295509b45447d0521e9986784fa5e2426592d116122414b8a462465988293213e21c691052762cc918bb2ac26c909371762d43ea222223d8a5186628414518a118a2d452ace244418ad12118a2d4568a544455851c678979866397108f554269410fa2dc878bb15a314508a557433c888c514a2d4b3105254d9))))
(br 112
(br 103
(k 8 20 0x123494538d50771dca929c579126392113b0ee328639061524c84dc8d92727263949176b091912133446ca51230872a4538a519a264b70d51525685251d11a264408a518e4bc538d616b1426391915a29421cbb0ee4d83e8ad93622452a0a2768b8b285ba8a49c9192520a4cc979172b60eea484190e1aa5788699a4e45dd1b1330828fab283095e6386a9454dd2b12f0a948c2253b2ca234488391452949c849d0d4cc22c610813344ed1b14945c414224a5564295510a91aa45c990d514a13ea29514dcbf)
(k 9 31 0xad8a38a483393e4dc5b91925e48d3b2ce1212922b44098f15ead8cd26e2d45baa62762050d0e618ec594e4ac50c5849c8d5376998452424dc50c9f0830fc2dd8d2fe1cc97a2e17e2bcadad612316aa395d14a464328a1a2e4849292b25e4343988f26c5e431d4546c0934ec9389b14a869671124ac29cb2a2e2bc4952325e6588b0932562344c945102114ad9772f249ca6856ca724e5149296b51c659370c72f24849b90d2dc4488f25e3584ac4ad174cc908fe14ea8a764e44691d29a2645085492a2bc254c112b33492886ab62d424c16a5ba764949588d13e4749393931c4dc5b99625682947139256b386396528a51cca91d30249482a9221a2b45a8a75442b49592d21a494611050af29ca502f28e4e51b15311229447947236358918fe29a888a99a129a5eca896926e234c699524a5b49687f4851f04e47909a2951f2ba45c47c5f07716e658a691f56c4d8d389696e1dc8f0bf23e3589d88914a4449293927c45c7f14548447cb7aa249c2253725e3d8494a2a4250ca490e25e145475790a2a7644826a220f68d89d926236918244408cd1822b579142414d0a922aa224b718d0bf1956f052a426355d12512f24aa18cd27646c4496f23e154828c215b4442dd0525e1129ba56292236a38cd1aa2944b48890e2dd65111111276909390ee276a290508948c308ad29246d510a74cc4eca694908e9692ce46c9594f47d4511f48c134572aa13e318adaca0d614e4089b26e376418914cc354610a15442dc93434bb))
(br 106
(k 9 26 0x29c40a1a4dc3b887137040a76a3a2e1c4c8858d174c424c868b926e21c3b9170e2a983ba2227c204488b8a1a4e4449310c28f88b905222ae865828af21847f13322ec682bc5c4a90c645ca714a49c5c5a116a5ac3d8cb0e690886aa222c0b94149d8a92a25749092f10e49a562462a65b966242134a290e2dc918ad2d20af56d3b2be435791215c4515672de0c29982d48713e1dcb305f8cb50c568b30a1a425348d9454bc485232de27286886a66c683084fa8eae89193b47c342268bf2669581c84d09f09f23e3c8a715a14a4596a1241e85992b15e5c8951111844890d54421a9191212f4356511123e829760a931a82863a5a494a291d0a948c478b913129c18e49aba29433e25a67c919229589912f5748e84928e4f864496853a324c4889532fe53d3b2561fcb78cb45c4c495a66222a88a3836aa21dcaa9810a96848886117248c6851723e908185112ccc5053923222495211375743c84b11d24618ea9a3e2c248d0d0a759c528888be2b64582344d0f23d8a3a2e15345d6b11f2ec23e22c8ba76434ac97e26e18a48d3b23628a999592a22bc4ed112cc31c5b89f16649c518a2a0a2bc1dd171064cc4b5114accf)
(k 9 37 0xbf131022c9b94a6c84dca508b5542d8cb29c14e528409161dd650e65c9650924b4608af14232c3095526e1543f88a8b82a8da116264b518f15c9294512b22e2d4a28ad31c29ca909589d98e9992a2224f4bb11123cb70bf59c12b2944755324a254bc8a911e31cb728a4f84fab626e1cd5104c4514c74145296e5345384face46c9b91d47c14a45c51a7a1b44789f2e24dc3e8930ba1a4468611124b4554550b55e45858505da222d54715347c27d2513d29abe89ba5e2a4554a6a461553651d11131c4a94548445c4398a153294828bf11e46c9d84bc23d054f49294516a254a716f0d24ec3b8af4ac3088898a0632dc7f0d948c1fc7b1535e429e5ba6618aad8539762b623c969452324ac909171325e49b93e31cb32921590b754d25102166a28b5a5625e2fc6345454524a1428e91b2cca3931294494918aa1372a65294d1668b81669e9252464b5532a25945f85ca5647ca4b0a24a574b392b3221e49d8710896045346507214429c44ae21a451481171364604b905d6145693122e6381a51d14524652a420910e23429088b13e28a3489b94a24219c92966292918a4a3e8e96b2566289291d0e653445862a7648c655492ba18a8b859a3618e245650a51171175953d18e4b4a490226e204ad44414e21c4988d08d24462a922924595d24e2dcb584f46d06d4bc1292727227aae95929a222929310b9154a288fb2e0ee31849ad66389e91b45c4481dd1b14722e9997e27a52840857a5e644525390e248c292ae87d0da5a49386118a8896518d4cc205531491a42a6b08aa494525710c756463531189292585454ad0533c09a1429791725a2ca9d824a9a0f41a8529521b4204651615c45c445171174294512922ca468448720aa309211726797911b5446c95512a2d50d))))))
(br 131
(br 99
(br 97
(k 9 28 0x13f25409425c8b8a2a3a4f8708633043345511d2344757911d0af16c8309923a2ca2a12aa68b18ca5042544097a19a9182e8c119c47cb50b717a2d4d50e10a14549104192b47ca0a6611a475390c14e48e88e9424ac30a2a2442848111f28c514b513b4cc23e70a9a182a0858c51a3e4c850a5e16e5c83851f2de16cbd0831c222a9d8612da1cd1113b0e6454d504e51d1aa8f95d2de1cc4d92f59c2c68f823c7311f4e495a765544d91b48c4bc05e27cb747c970551422e44a916498a088a9022344892717a484be8632b403223a45c9fa6e5cc9c95909624c96888a664651505691e2a82348c88a9c29d9390965f44987b1aa62cb196f0955ec5b08aa761e4939af2e658c9997f4bc5ccd392d272464c787b3062f45fcd513b45c978b1a6662d1f09e91d27e554454991aa9d92f24212c8babe0f64b84a93313e16c16d1f242558af8978f616c55a4622e35491a362724744f91127a2862d9365388f8534550614eca10724851f5553f24258c4dd2b0f2184b7a2216e3356522646c2dd231154cc445410a22e4534b503c942144470e21028c8ab0a095a1245a8910934742a9150b7444288710c62acd50810aa2844651f16518c8897a10206b4bcbd27e23a224d503617a47850d1d18c245150be4449b0b5081474aa8bd0bd194a291b1569e9762be2f24dd151654445e9411612be5754511d154514328a314e474e111d17ab68a2a3212b454ad07317a5fc29c612ca2ac578448a73843897911d4642b41e49b2ecd50e10a14553933c47c8e91909511e4d8af19e17a17a5d8a7142a284a83284926c3991919a5cc9b8974bc264712da2aa93860857cc120448937232604b08954542c65c94129a23c268a713e1746689515e4845d88a8aa5d45bcbd2aa8882c82ea2a554a088d2222e45d96e23a50cb08bd2225049094d09f58c1152b0ca29a3891945cd9)
(br 93
(k 9 33 0x6913a5199e888ab062409210e61e4448b91522b491897a9a102a08978bd1f425e3484a17a28c3893b22a2745592115a2a4650a319a23c4e8971422e448c5512c33c9d8f6141242a2832a46224398a91724e4931150ca3349f05528ac28205450bd594a68a20b74443e9192424e4a69450d4154888650fa334559431744884081142463497a1f444942464a083495a20416e5e91914e50c9d89f1426c85e8812a42a47306aa2834a2a15a488cd2222e51d09da2aaa82ee8a86914353c2e96512148c4b5132928895b0fa1cc488891b24a826c3092127a5e891913242224ab0f22a42e8731725744898a0d24846295527a12a8a8908e62e42e8912925a833d1114325659c8695d2b29d91f24227626d410b723a5589fa9a16eb289da262765044648115a18c43d6d10f4cc3884ea22244505271134dc18d43011a6623c2592e05343c5593e09d13e9d97e13e5384995b12e4d8679274852f0c09412321dc969114ec9f8692e64dc9096f12b58c8f85f29e554a69270fe60d5f15b46c0a7adebc84e936968b5122254c29552f650c8686126e12c9d867aca19e275490a0ace0c25b92110d46455a660a6a92b092149c514bd0cf069184891211dc4849698a2de888594c528257c90943222958a49111455051f48cd5)
(br 137
(k 8 24 0x5e94128aad8a115e4dccf09b1324e86b0c52dc8d8c3a76106708174c509dab64fd2b23620c3856f122558594cf2828885e8cf1425e44888316a515390a28d52ce1641dac646c4692f27624455d2b4cc0d619e2dc4f936b193b27226655a9a1aa17453cb71334449c8bd2b460451561091354908c52361ac468e1266878678ad8b299e6294627643c5092315a27c578a32222222d883236aa85e9171230ad194cf364156354932464b4888810c62dc27e9593921e0b6708bd10246c4baca534a291609795625c9b8672f62045b8832fe25e9593f2c2708d52d65744d8ad25a51515)
(k 9 32 0x554b28568c511555c709412de1cc8e8b28be4556b16b4f4314a30678428b88a8d52fc084bd0e11fd2b27253c9f95619e538aa8f60918a48422deb98a34aca29561563d93924e43cb187911e1349fa3e19e6c845cbd1022b4a094f2325343d9632aa43c9393b052555242354a08cf2725dc1f94548c4b93f2d645c359c299833c4cc629454aca78424f4488a70f64e4b192721e364478792aa24c9f91526c2723345e8bf2ac9389d21e5546304d97a3346c83c8498cf2466284d27e18c515891a55b4aa8950b398a6a8830ab1428a8a29b28e89e9332042f45b4d52820cf5b5973123344593b1421025486292648caf8d945c8c891a4e0cf1153151d28c1aa4549593f09916b24cc514f4ccab12145c9b867ac62664ec81047493454909492820f24a88328c20ca293948c15e4fd2b27433c2551d43c8f9c28d85bc47d2309653d6b30624c9d9732fe4e49993f4bc010973276282c993d09326c3f97b4ad6b07f2b4ab0f21344793f12b27a65ca092f27615c3d8934cc3156d0e158c5950f24e55431a2214629c275150a30972467098a55424cd529a47cac9112664fcb592f50c2ca10218a59523084519830c65592727e18a879550cf58c538932863649f0108b78c495e0e62f87f14547cb98419469594d12b4e4a78632ac3c84d11e23e9f92709558c3150f2aa12a282444a991521a5149d94f29a18cab2aa4bc6a8ad4cc445431b227cb7))))
(br 93
(k 9 25 0x1845c84094a5145e9374345055b13e47c2950f06164489886851d612ca5eaba0a524c61a5618604d892528552f49e949152508b1913266388912a2336294499892fa57c6192726e43cd5a421020d2a285e8b915aa09392b21744895110295a82bd8a32dc4f8630fe2a250850936869990d94849c890889119504509392f45155f122528b290f2421a49d8b2a664b49c96d59c27d2707123e4b4514811165e4b68a2a9a66430891142548194bd52449c2e44849b4b49d91f2825b4484ad0e21721350d0fa1525e85eaca544514a8855a1a958a2873224534a0921294544913552308c96530a545410ae5f46c8a110d17a6195f2da524938b293b2926a85e9491a49ca362822946a93d19a2b4114a11630a50ad1a46a9a12829189690628c6193d2da49d210712822a8a2a76142295651221262be185230872c65b9492ca32204a31af621a518afa363129d8ab11b2bc5144f98627693a568e88691d11b285151271b721e5a42e852a421fd2b22a22628c498c327c5ec550534a54852307116e9d85749e9025e85049e9511365b5214cd11)
(k 9 22 0x10d10d0612f4bd18624d1b14218a2a6249568e8709226a9512da43cb294b1261cc9f13a27649d2d29a12b3845b8468c546d1716b0c630c8da2a1462921aa9098643d110708bd30c488d512643c908a34cc11a6a88321e52c9e9851162364cc5e8733146d0868bd0e618c3d8ee27cc389ca4e24c8794b4bc54c22a2b45eaa6319111261e45188b26c28253ca693b1464cc3992721e969472722945086aa425444855322a898a284497a4f45b8af27611d12245c8f93b46cae98a3849688d93909b4aca288b92220408d8b24ac8b25a2351d4844ace103d2dc2944994618a4f8a12ac2e45689b17aa684991b1c28a8524af4bc584908bd0e6604a08af266272295171c22848a91b146899520ab4bc9e91925a444a689991b0e1595170a10d43d84749693d4ac830452369085791b24e4b4a69631724588b90d5d414a95852a3a45c3698615e1ccb3830caf38430c8da1a1c24091345429490852a9a4b52304094a48c30c8b23622e43d4d0b71122748e90f15a1dce11722a93d4acae895a361469684f26e1cc3b92f2262268b88b986242a39330791b49c870a1e2a4c504fa2a256619750813849094d524cd123051a2630c5790f1224f4a52921372f51d28a11d26c9e96d24e204489512768d899a2e29a2f50d1114542bc23ca327cd9)))
(br 133
(br 101
(br 139
(k 9 25 0x12214a594b09154fc9782ad1d052956204d90da19e2fd3313766c4989f8cf58436499b1a27eb784c8e114a3149109144c5849e96b30433c8325c19a52429537182106be86713333d1d1b257498a3629a27c8f11d2666a8264709051aa4cc398cf5c49d09893e66c418bf19a4cd2701dcd525c2a52722628661827eb486125c6a8c52de19cc697b4dc20c8f0b7274354915541124b8d512a5fc5e8a716e2acb50b2ac25b9371424848d8b31196142049d1262f4a50a52c22cc348b713a6285512a26e29eb791b2b25c4b509516a265550bd16626c47859a7a6449885e926236a1961414224409270aa2cc4a8a50971dc2f87d11d20c628cf17e6a85286c9664884cd053841312dc5f8a113e5c53713a668a689e926584ac8d913a314599828784f54319e44c998a09b21524cd15082a82b4893af621c4ccbf133166284488cf2aa2c2a19491c22f50f0ab1aa5a85f8bd1566085599a13b414439192f626c2054110616c398a4a662d45251510f354a79135bc12e2586330e5ec5591510e5ac5b8c34dd2b)
(br 144
(k 9 29 0xb75151f27a554c59271c227a2ec9397e28a2b8a2afa16eab82044393b2dc9d07f17a9984b9860bb23c4f8bf111274608655840b748d2730e4cc2865d92729a4b82fc9397d2a25d89529a9f91f047cbb59c830bd314ab8b31526a84bc9f9aa60cb897d13e25c9995712630c2d89996e47ca705b90627cab05391e1aa5f94609f8a92aa334b693d24a224608b52825d97e8d85145e8a296e408ab18a1766aa3a0354812dd1f282384aa91d1cc1453852b095ade5145f9029f9061ccc897d226194478712f2544519aa2cc20c939c22be2fca90b74641aa408a91064ac889712f25445189f2da21c448a148c2fd412ec1946aa3a24a6c8474a928a46c41aea154474c51861022dc5f8c517a30c3988f15647424e2293f1664191b12e528a733c274294598ee29c4983b8a88309522d4448448d2a28afa7a27a609112f423ca292a22229aa285213abd8a29113144fc6792f29e5bc918b3286c585bd4d5545182ec4f4b7166554a518ab08a28bd0bd50c938a31b2314a4a3a15d6944745496d16a624b095113a5e433d715144a98522231450d252aa8d84bd672562744994327655c514a71453044a85d8a5314554cd16349c494a338425c4184e96e49c12e5d86d2be48c9393b0be5384b8ca12ebc85e91e1541dca50bd3141763092a152294b30e15445f82e2548e6204710b31525a830825d5f12623c5f98b0b61fc3693a4948e9790612f46902ba56584539250ca2fcc58410da20cbc85b98a4747d3550f)
(br 149
(br 96
(k 5 16 0x4493d22a3144d88713a254598bd12610e4b87d16a2ac61873)
(br 103
(k 8 25 0x24e246b0902508870c69b9772ec2fc2047d27417a3e92e0ce25c6d03fa6e28a4b97710e48c532ae16724654a1e2ba0a9295372c6274a32ee5e8bf24e55ca491117768c1e5bd1bd28c4dc5122a1c24ea661361525e9aa10213d26c2f8870e21dcbb13a12cb703d20c28428c9b8772745e85197e26cab85496e14a274871063544509193721e4084f0fe2dc2948722a544b305484f94a25cbb17e28c3687d0aa1748a88723a2846a84fa22488348a504e87f146228292cc5089b1122448e9150ca6c806326ca908644c418a324a1545990224e4eca888724a28d372220971525e9aa0772a4b486517e12c4d8830b628c9d0e10fe1744d9752d26448c9512622843491123a489151b2308c49650fe454a28b72765bc2dc9d0b22448985f93e2cc6a88310e4c84d8b324e44c5192331427427c4d9130914fc918b30c654956137294c3)
(k 9 32 0x12a21e224b724644c9d8932822543289f1361025f91d0be2954524e54853c1dcb085f24e444d094943c6687f20420a879611cc2f48294123ab88632be21c5f97617e13248c999a700f4812a422895132504b089b12e44c93a0a24e5f8872dc27d5f27427c828bd3144882fca528c12f25d452d419a19c1ccbb24e154264950a2a660a25d8fa1323484b96a2f64f96e1592dc4e8bb2942182dca912c5652f2be4ec564a30c616e5f81fcb748c488254b721d370225612fc348bd09f1fc19c9b1421372a44d89114a4c85193a3144995710e1cc4a9c209f204398bf0bf2d45089130c25e3347f18a24c438910c627c518b52ac2a424c25d4311d2dc21c73282a285299a2ac10ea2a462d4938c31468f82dc4e93b17649c318c313b4dc558a327c3287336443c4b9050832a42ac7f2fa5048e85513b3342f89d8ab0fe978528cd49c4ecc310e2445a8a31762f470966006d2dc7758c9d8830c650c91a1e4ccd597f1462ac528e11365483985e936294488a31c257c339670c65d82e28791f2665fc8e8a31c2244a955c2445da6e2b228caf91523a4ec8989b0c64fc8f8c349c25c5f0b72cc2ec8717e524d5)))
(br 159
(k 9 36 0x13a0b6528528fa21c5949112e26c508832924f4cf04547cbb19a474aa8bf1320b32eca702958b1454744193e5b8598d93142ec7088317e8a8514bb09f2dc4b91e1664547f10f2e23344b8a71324751b0da0b32dc8e86311e21c4c84912246c6c92a119364448491364f43689123614a678bf14e6185285990f17e708911b24744c91509f31461895194176528951862648e8e610629c8e91518a23c3f89710e6a84f8598a5364ab070a4e2fc8f88f9566084b8d50ee1cc939151323148983b9660d5384a093124e5943851512a2946305f8c69e82044789b149274770772fc2ce9193e1c29e84da3a0d6ab86a8a526414a8792313e628ae87f49c53c8987325c508a70992b28a99e20c2764dc9188e866284cf1772fcab0812820f44f88790614a5d843c8123a2ac7d087a8a2ad310995740e62d8be226aa88793d25c9384c94113a27c408fe2324a8398da156204cd0b89328a8a12dca90b72822ac2dc5594a254438c31765a85b85b8cf12e154384d507718c9b85494e2cc4a8989451825aa1e504938c508f8ca33c5592718a4f8549452d2124308550da21c6a93d19e444628a7474445510504a533ca88730772a41949e91e2a29b85291219e2ccd511347c063295c522258c5997d25e21e9194e2d29388794525425c4f4a72d444c9898b27a28a9b91d0aa4444c42a8c22c26a8478a1544b71432462249f05b8d25044f98a5d84c470aca0ca8e93728258420498ae229c248ab13e5446a9112fcbd)
(k 9 31 0xafa5e4ecb491b12620c2dd2721e0ee5188794e282a1858d2718c44cbd9434dc43c58d6747cbb23620ca18730aa4146a89311e5d8a31274f4a88678f22acab9372fe5c429d1f16a0beace07d1dc499365dcbb2b655c23c3c96a49c9b89baf68784d98a1264ca9205389e25c0996f2361dc5a933098a924bcc192314e878ae8c65d86a8a52de47c9b99318644c9197524a2dc5aa4ec781844b89329c8f8872ae1b44c96b19e8e81e44485b23c3f8970ca294ab8a31322ac3693e0409aa2946285197f5c450a1e27a585271434dc0a32050f2d621e9794129e1769393713727c5b99e14a27c25cb744c49ce108126646c519612ae1b44b86527a49c105684be8b3a465ac62a1e47448ca1a3e20c5949f2c25e85ea8221e23e49c9d56414e409322442ecd50a313326c919271aa2744891518a0ee4c848a3a23a48c630b3a4617a8789958c28498927132244b192522a564708d523a5389995911e5346a8e128227c8e92e07714c318f667826c8f24629c8f91d2aa20c6289722a2742f9611223549311d13727cab524a905099e4bc8794118a2944f9432ae24c4c84143494123a67843ccf2641051a4338a718a5d8c127c274d504099e4744189f182708930cf21c4bc970a730c55a920b0a1e4442a4e114e454c28550d224c4388d956354618bd5244b8c119a2d5710bb464aa8b72cc1c25ac1e41ac8f24ea494112720c23c678329465d85f0cf2448a9550829c25044191d22a554539321125285ec892ca4545254527c43c8290218c8e9610ba264168410a25549894128a2f54909a17c48ae21065b952124524ab04797a514b51b2334204c104f86b0ca4547d14e25c9388f0f2554a18830cf18c9d1aa5f814e59c46d2f23a5049189f10e1cc43cd522629e9b9610a721e9386506547c31519141224bd1652d4bb1221766089d22a5546c8cd0a72a495)))))
(br 108
(k 9 34 0x2e426c52976116559112ca28a5f82e93254c4684593a3341724b85d8a2aba474b89491424948b30c4690618cc994f21e17255d231321726685d97e11a2949d9931325b830c7713f2fc5b9a32ea64c87a6e0ce93843c8b17f58c22d5754c8993312509f4dc2b9460a11061862791657c48845a3e0f4102529761769b92f12e4ccab0b90b724e5f93a9586142dc8b08b5144f88f29422c5d16f29a618a29725b422d7514228246971052a8a8e8128ca0252b68891f2261452517e9089591926254c8d96d242474a68529325f4294b92d643c43c22c832dc294cd0a529250a2e1171325289b2b428c508b71762e4668ad2224948c9312268a82950f04894a654888ab17224e829330c295810295a8208129ac28c32364cc4588f294388990c24c448a7e181204958aa5b41651d079122a485290f4844fcc79492ae52c8d8b931a2654505288a5643b83f23a1a433841916484a48610a61ec478711225d828c4ca3a2ae95aea0692744f90f1765d4888a2a82475711452422ec8e8910e2184a494200f0ab445252622fc8b85112b5042951d2da23aba971172668ac93f2fa4143f8bb19a8a88b911045264ba855292454ad2cc57412c5d88f2e22cc8e8a593ea2890a9a166ba85d2222dc4482fec281904aa09911450f4d28a0aea27e544a991b2c2b285da9a232c084184793e174959a14c45bd111114742dc4f8b923658c8e99511e5d44b91f484a51212921372955d43c0a554d650ce6548d85d0811f4308529721145f86a234264528b9112234234452b42ba464a52da66c9994d1754dc5f91b28c2ba9087d0a229a98840a92262c89952ca242a889915d1768889ba564752508b2324ac4d8670ba1944785295a1845f96d0fa28c468aa08f24258c9593323a46ca515a8b85984594626e1dc3d88b2462cc3c88d2dc144a513710454c730bb52426d510654742ed1b0a52e41748f09ba825c49f14949426d0f414bd)
(br 102
(k 9 23 0x3849287087088b9424552b15a625571175c41154ad572645642853d0c28e8ac92b4bc22e4955753498861a820fe13d07f2858518a45d570a125c5bcbb1155c4989414fc43c4f4a124ab28598a104f5651723b93128228c40a56458878b717e1ec5c8c50c5594398329560f64f9131464c42c8ad2a423a0ee494b789f25e27456ace464ad81dd3d4ad572622fc89a4217e22c485250a753c28d372261165982ec8a9025945294229e998454bb1dc4851b05b4bc46d170999661665d8ad22620c5195b1cc2948e8a726245ca68629665950f13324214a8c9152364c53f4ec2acab93f2da4f4a690f0da0c554d2117230c30c56a2e29a9283152146c45d3747d2b142264ae88aaa252cad9410aa44c458ae92f18d4c453913294a6843c959669e89eaea13a6286d15116644ca688b2e409d2fd612de5b4be8b948427d1f12b14b4ec9993127a2cd25052a4a4c4b68ad27a1668aa6e10216622cad91f2ca9f8c546d11)
(br 84
(br 143
(k 7 24 0x9f9720a543c43d2354c1cc7b09121e1ec6512b10cba925316354a716e2ac5e88f0d6246399872be4dc4fcbf25e1ed450ab11e17c408b90d62fc3d87316c12343c5e8c50f6a28d519c22d1b15a0531dc9191b09608c1dd630be67c4398717e19cbb068d230d6458b916e4dc6a91b0f62b54b08787711e2b44885b1cc9724e1764fc5b91724e8986d04097e31443ca50ce1aa488a0ab248c50852a3a17a5d8a995a17655844d532dc1422f8bf4aca3)
(k 9 31 0xce246236998ad10e4bcb18b78b38fe1ec339972c652c2ed7753c504a589113a408409c248cb38488f6052438408c20fe4582054b21e5049952452848d670d543c4dd8f105604628a54fc204ab2cc2cc244258871332ad492c622c53d232fc4cca5891aceb289ba263b8878bb61c2642e88d0f62fc5c88113e2b4a708125c2cc3d8c50b32eca088b10e4ac8d8971564d84fd330b60ee8786d2dc22c25e4949191b2665994d2ca4144f88b23a64414a5988e93225c9104fac22c25298a1661233149911a27c569655c4116958ad23a5b85994950448c9993b17f5c4199c223a4fc4689725e17c4d82c94153c408e113e23cab1dcadaae2569381fc19c8d93f30e244ab86aa1e644b313e58c46c999561152ccbf1dc89a2e17621c0812ec8990f0c64944504a2448a8408da708b908122cb29590bb1f422c9f0b92ac2ad1d0812342ecb70929c24548e89124e2dc5389b22e21c468ba508338872ae20a598c516e2942ec5f8b706d2cc5713b16e55873236354a3018cd52922ba5996b2663b88927a2cea6816cbb384a08451452fc29e3b88f1362fca52b60ee5c4c50bb44c5248e92b48c50a4213627c958309460a52fd3710e1cc26ca70bf2dc26c438bf48c43c9085a2e429cd518928428a4d8352de17e6bc99a361469b88789a284218258d620a538b91aa54c3d8518e64084fc46d0f14a1cc4c9362dc5f9370d6164a784c8b731225c358631428e89f0f63b89192531a58c978408c653c9584b8ca2dc9b8790fe17248cbf04b1ac2c8958ce12b48d1d0a73541164089b1cc1cc7712b4cc4747b14c242518a722e49c8f03d93e23d13050498a0a48cda9133424d8a109b21c268d52762dc4495a20a1cc1f4892760d4a7850a4a0ee3289ba7a0ee3383988b29ec683b90e0ae6a92713743c5285949e8d51dc9393614a10e3549b14214c3d2ecbd))
(k 9 32 0x4544543e9194149883fa2222422c44420489911274938b75a422c82a1e16c5193309f1fd2b1190e15154d04fa0aa084fa3a0771023842891d1364f92212b414b905c86927c6504e9022dcd50448b590611650a5663c2391b04744c518bf23e47499845aa626ca515a25e49c4787f2f2a49aa144444bf2264fc3895127a47c518ab13e5048e85d0811062fca514929a2943f8a317e504bc96d0ca4f44795a2245245c4e12fa48ca691d5141cc5191b25e23c558518a62e44f9134ec5149288b08b20c8e96e11f11f17e15ce114649c8112e2ac1c8b70ba26ca492324a18c38941125444448250a247461012a22274a14845142289e9371674eca29532948e8474a52b429521022a8a1954909ba228a82444093a13a7089b0f21450500b8ee294298a30f2246294978ce22a415270c62441a4708f626e5bd1b1254848e89b93e508415492b21443893d0ae20c1e44521c0e2529720e12742891d172194508c20811063b90f26649c3283100f5492224cc3c87b0e643c9d24e11c690fe0aa20c8f12726c61ca306921c5c9aa5985180ee4448b4ac4d96729e44c9188991e9f91b266316292cb94f4bc4ad0f0cb93e8f80ad6b2fe64cd51232dc2de4faa6246c3aca0a49368291f26e25c26ca11061466a89296627c47812ea29aa2849284b86a064354510790944f83d13409a6a86204ada833a7a2ca2284184f84a5282e83e861242594828a15744ad4507d144a097107d27a0c83515d164354311360f492aa21022946a91204da0a43ca79022b48f93709b25c28c8f0811e4205250d548422cb313e342204a10d54441a44094a27a1e4451241e40fa19c3b8c22cc478c32f60141886927a408890ba0ce124ad1212941e8ca30211e514a123e28c28c5118d2b42046508111d1449b8392de528309aa27a4753b0512622855112b2264c4ca96d2464dca69410834f511154bd)))))
(br 93
(br 130
(k 8 25 0x3b952205332da59936122a8826c88ab6224bd04714c2f4571531ac1dd7711b51c204e112e2dc4952711b0528fe59a6e16616628c5ba4698843854a6e2f86249b2a25dc2f9470ee384c593757414c2a49315e154518a51372f4a88971332dc93a3e1422cc112b89652f449581342142709610b34c422430931122275510b315ea684089b12e24c438bd1b2684c744c59c4dcb313747c8b0274b32461a44ba925f857d1315e6ac8e93124e4dcc091f1464446c8bf2924f84dca90b32f46a91f24e56c4f9611161528d9962662be48c978a952418c56cac9269e9392ee136598aca6e27a938af949272a989e849abe4bcb79132a61f4b592362417c89887266a2815e43a9224c3489f0f2444488a11654949c8d509d294568893852b)
(br 106
(k 7 23 0xf62bc3e89f24e54abe659a1057434c58af10d1f44ad514bc27e4aca94cc32c8b02f952638bb90618e5681dd2f48410e899722764ccbf0968ee49ca89211134ecaf93351c574a893f1334951111115e0ac99883111544b308115225cd08a307d27c4497a2ba15e4345195113e57cae93710e12c5ea761951f0659122b45c9a131a266598bd2368e8938afa262f4908b92622b444c8316611220cc710d2fc12c658a347c594a89674ad23)
(k 9 31 0x5491d1131ece12a225c4393d2464ac5e9310e2152488409b228e6682368e8832e66383496e21c4b85b93a276ac82e8fa23aa385097a055474a895a4c4196869490be1cc4391f48c196614e123227c5696127a4c46249b2040ee9992312697822ace16e4cd370892a227c2a97e1025986384ea764bc4bc91a924dc43850b162cc99a5625e4c4508978aa51c9d8b326648441a2609f3842e9222e5451450a117a08a4093717e9785144525e11ca38b70e249c438a332a48d3b1455645c45516622c1c2a2a3a122514510d4888508aca3a204b89192a24842a41962dca91124089593e22c4189194625e3d92112e146439c21523883d9131061c45188b16621c21d23244348284bd4444c4409111226c89593316627ca887b2741148e9110d22cc958aa1374741ece146c2743d8690fe13a938b724254c8688923246c8e99a2e525032c731dc938870fe18c4b8a115e1425e9511b29788b1f41dc9309ba5ea38508d20ae418a303306c59c4589797a47c4185488b17a4e49991f2dc2f46924e4c5231234849e8658a14745cc20cbd2428884bc95a4624c51897aa64f8a28868a110e244b091913e9791f09d48c27eb2a7221a28a08aa224a4fc8b093276a389f8af2664948d88b4c4134bd13b3642f5111334f42444f8bd4742909795a4741f94d27a1244384e9521c4518472cc4341e45186927e4e9390a15448f892a2212f1dc5c95b0d254c8f92726e4ac88a66222598bd091a9a144499b212f4ac4ad5f5744ccbe9472a65953d0668e22846c93d47421c888cb15e3648f93d24a11c9b89ea3a48d1b09d16621c4356501296e8e9190712a420c8110d1662bc4fa5e1965449303b96e4ac9391b48d3b114a5)))
(br 101
(k 9 31 0x99a9a5449c93125a4449e9850f61fca48631362449588b90628c274294992cc9084ea4a224166529161aa8e8599420b345c958a541414a9293d20a1b496949314222938a59661661e9391424344b93e0810ba66c9991d15923a604992d62dd3f65cc395724e5bc8f95b27a4dcb89310ce9d8a10ae25e3d89f14b2caae89309313b27a46cc51669088e84ca7ea48a292523a3541dc4093b14e49c6a8b096e12e8e9374cc4cc2307315e4951b13b574475211267085b8bf24e4349089316631827d2f24e25e39849a76564a68d521a1f4bd0b71aa25c6294927617c5792716619c2b91f3264cd2b0730811224c42293724215c4f9272948d821a329371cce10a508c9585f8af18c474c506618a5982e6a6a322668691b25615eab94b242384118910b70cc1cc6326e6aa2e23a31a5294616b2dc579810c646c528a31263144bcb30b74744acd505d1264f88d87314a2629b97a26e5bc8d9428288b8c512f2f48e90d0c52ca52853a760ba4142cca56245b862a4e2de17e8294d18a2f8868c55e457cb69274cc17c5ba3e077294629aa0592dc2fd2f385232a426231291952314599271654cc9b8911c227e13965cb495d262584b19b72dc628b30bd5bc5bd2705e2449ba5e17a12b4bd4527e49cbc93323e4347092e26e5182ca54a5e19c918911469d897aa224690a260b722c4989b13e16620c164af27445c992920ca44820c8c94a26c911051ec204a111715c45c414b71cc2dc899230932cd2105b94a1fc4d9512924943288b5948d8b28992fc2dd1d099434d9)
(br 89
(k 9 24 0x829112a2434545711175344dd3b10d20a5b52f15326c4cc92a3213e6ccc19532766289e94b32249423a3607929539096a72498495111844f4184932228e84cd05276898928998a69372bad09712766a8b994a2466285295e09325a6a93730a4ec9f82694a51462ab62ae294ae92b05b56c628af1268b9490529250ca40ab210e244a9893276314909495e422e4c94d4f451424c711224f49088d4742749e8c5236122b7853ab644d0519123619c578b710e244ac88d23a1349d86121a514a12a44949e9232964ec4ac4521a26648c9d0930f22349098a5e44451b0c20bd93a99a9a44ccd12b21a6aaf29d9212622449f89b316978af0aa232998a12921335352513b6144bcc508d24a8e8a493b46c4953d12345c6244bc95af648c4c4c524e24e4e87322618f4ccaf4144944ccc524e8898e24e2a2445592e2434be94d1510ca91899a2e27a49488b0a1ec4451d12f44c48c88888a56284a88c5aba24489a0a099274408e227e4ac9693d1361ec9790512f2a249c5e8828f69991308243455045a569d83fa365b42948e94d464d9)
(br 155
(k 4 6 0x908d541463a364748892b)
(br 137
(k 8 29 0x67021ca924c5318a08718e979312426a8298fe09918a918ad3843482b53b17c24ca507733428a31452a461b4384d50fe41824cd52ca544939471424949f8a518a488548ad1720a65b93a05b594970548b63843493f0be0563ba0a2462ba2e4cd52c25a4349310531caf0830a91dc2f8c718c31c1c2638b9122274cb8cd18a2953b2a225c579052964fc7305ba5e4649894b24e47ca88b929a4b466882a8e18e9d849a1a18a9093f13220c6b0639312324342f8a32a2484931c233457a360654bc829211ec2bc31c5e90d0a3a0a308488612641c8ac87107221c890894bcbd0f61c4398451260bc908a11224095215431c8d01e97323249c3e82f2f4414af0aa6044690d2424b89987915e5b88297211abc88298a145414ad2a220a20a5793a24a13e5083498a7084c8b29c26684c8b72422a4a309305d2f45194a4d89790d20a584b893b1474c456863a32484d9)
(k 9 34 0x314264888af28c979170308bf594c68732de1544b84d98a4f4a88d92222bc8b85f92613e4197a22e284568bf0a3444969192ce24ce129a256544a38632b6a284451b0bf12515e18c8697d25e4fc3991114a24645a364b55b1235142be4bcb68c48bf4f47088b46c93051c5f8691462955b26c368af1b24444598b1ac56c830c759c8ca3a3540a24d989045881284a93125c4bbab64ac3c91727e54c11c8708d1ac268568d2294888639b21523984f45c98e2fc5692610e5782bca917d1b0c74c44f9674142f415231c63c5299f2be19c4b9264455b34e51cbba36152a585b0be18e958af2de2dc41a6623a149262285232225189f25e10e444d509d1a44154506692329218d5b17e51486926364494af05120c22ca5232538b28709332ee51d8128a5ac5f98b2624848892f16d3128b85f1163d8cb8ab926544438d913331c458ee0285052f45791d26c88831c8295724a4d91122e4085f1112a645c8b05d25e3548b91129c8c90d0ee14a142258690ee1746697711645c888d94ad7f10d2b64b4a693110d6ccc38af0be1aca993d2325fd3b0918a956cb892b08da6627c3891d2ae21ca594d28e4f50524218e8884396e5449384ad234ec334a515e4651f)))))))))))))
(br 115
(br 129
(br 131
(br 112
(br 113
(k 8 37 0xa38cd10e5ac4095127a46c93524b52ca27440887149334b598b33c27a67b0a27a5285a87f2a42bc950af2ac3349f13b15ea188ea7e0a733457aaa57419e8ea8a272236678cd2d68a867a26316a08a3b1e14744caa8d14cc3353715554c3450d13908f14a66a2e5642bc2bd1d44455433cb51a29085a9213542bc9c94f14308316763caf0af4ecc587705b0fc4487d474ac8bc93922e998bc9565742bc8f2261af2969e84791228ebc9570be1dc2bc97075274cf8a92fe4ccb18a726e2ad2130418224caf19e29468933139454a29630a53551907f03f4749b93911d27c454cf232484c9)
(k 9 27 0x204a5a2e12ca096b04d92f29d210f611730c0ce9e95d44451cd12822aa648a5982222a893a09d45d650a722c27e2d4c34ec29c5553356c4e44ec4ea8e4cd1909f1822445e8b52721fc448932ac444484c9232a6819c23c9798627c9d44c08b51ca715e09b95e22c4d911554b18c125e5749d3169186185aa464842d4bd51444c57860a4248c8c93917a1ec4589b35c2bc618c94342bc648bd3162b4608b528a8e8a38d72768d8499aa16a1a20e66495e2a4449632aa132488c68ce0ae6085ea7615e998a389b4742f49f08d9922645e94f2be2044f93320c324608d127423c9989d136344409262364bd0d0bd5144bc5f51327a124125af112112344a093b4dc24d1b23a5445082ea1a274c589999a558578b535428e9c9692ba554a885f2324cca795f13e504479451aa24c8691135c15eaa90d0af28e9b85553329caf8bc98b2fe3049998d22e4f52f11925e3348f13f58ca285095933a9c817d3324c6b8ad945474272554752d4c345511345472b2504a494d14a484ae8ae8ea2368e89d0af59c4f9630fa15e6b8519212c64bc528ab13ec5850b0a1465388d8af19a6144e95a22a549451131154bca29172422426b88b1452669185e4ab18628d1d1472b630e9e89ea7658ca291713948c21d570d75044f58b0ee28290a365a84544e95d2ae58c54a7648c1ed2f28a8684982950d28c9c91b09d2b4c90489561e42bc93354cf))
(br 140
(br 142
(k 8 21 0xd91452e4254911a230c5785c8920d459c2fc438cd2e4cf594c08c91a25f4ac8a318636c4a9021763585154329c195790b9145152b38e613f62c2547d2ac29c6788912a2c85454535c534a08344a35444a85197e2a4578a2ab24fc668d92ea8684f8929762a42a87315e29ccc8bf12a6089d9671824949f97928624c969571a26a8688689723344d9691aa2044a89717658c6485d8a319a5646493e15e9f89fa4a1768b89f9392ca494c128a13e6c82553d1fce3)
(k 9 26 0x1515fc568bd15115ab193915953422a55c998d92ce5e4ce97d12e54456902244c90c9143534cd143149594c48c225a2f48d93331a7443498119a364d096b2fa2649cb2207d12a5348696704a6c4bb1162645e95728a644d50912ea354a905d9aa176a18928fa2fc3589915933a266e08e30ea364a1992159354a196935a2545e8d92924f8ad11e4e4c11651aa0e624a4e8bf1aa6749b848a1a2a44b87d12a648db067afe408579c619ab1943163364d106890d4dcc093d2ca2ca6095727e13b355151494cc38c50c4a9aa3044c86aa6e1c6a690d4b41652943e9462a43c8e394d544345811821a4d093d4e42ec5ea8aa38a888685da726456515153c4a96d2ea10d4ecc914f514494d92920bb565370bb26e28a929aa12a324a38d72a6524b68cd0bf35462d594cc59c34457a764dcba9a112a3346da9a2b624a648d51b65b44994712a60a4604f2ec354c119e2e4448a714d2f52d0d55f43547f10d48c4dd4512e55d470c9ab299899945544a99851b25d49e9254842ca9693d302294ba945133344568d72422ba6485d8af15a3246b9aa19e2f54d45c17e9984aad636c4551b13729e46ca8976294b685da4662451c5da1a0b3a6654515354324a38d548417e8a95a08f63455d215342e5750b398951c3547d21a17ed48995144cd3f13f15a2ecaf95128a23686a7628e2caaea862fa51d3d15d195434a689d14f48cba96507d4544788a95230463d5b1374f46bd3b1454fc71ac6316242a291b0c15d49e8549aa1aa998db27e454d70648bd2ca605152865b4a695d0aa56c568b9030a8a0f42a87115e52886aa2194514649c62ae17a8a91215a295750bf0bd28c6b9432ea5b4648bb4cc2a6b390d1723a8ad9672a62fcba9431725b4c14e541))
(br 84
(k 9 27 0x2bd3d11e28c4f9932764bc13a9e97e3359119e44c4989d30a654bc9552924b44b55908127a15a205151ae26ea3a8210d2cea093d22a5f4508cd4746448d1593441768a9572f227432982282534ba89718290abe1452ed3304dc7f11633c558d71265f457933504609321375549191d25a14aa68812fa5e4454c10cf34455d810a5484999921674844546092126e62c5054332225aad84b45933c4b8a395615a478c8a5e23a8685d9aeaf8b3a666a89094723613e8b9c611d4f4a38c917a53857c3554d2faa385da8a3044c9392ea28a5386457345451d4303543b51c5f98b2a636c9689b10e50c9caaa1aa2f48a8990a53250d173192534c092d14d2929088694662ccf11544c20d171154ec51c2bd2d2664348991756c6853d12d0ab33c9c8a6a7a28e68864a2a2646085093e3166684fa768e8234479432664f4c387f15e90899226454e31550aa9766a8b51422f44c8910d53044746484f9aa1fc9b8912fa8a867a8a408354bb23a28c5393d22e38c899152b57b0bb17d2ce8e851a2a634539331c622aaa890af21824689d1a22b2484a68d108a474be8812f2649451411410b52b4d088d172448af192664225591231c6609791236444bd150cf344d506a8baace449212f4324cd5b423a32979242614d085f88314123c6898132228e4e94a0c2aa8868ab11a26495067a3a27e5d847956554a9991132176a08a097214a4e8ad0cf4e446d132b24bc60a7a2ce50c27c67a766a86794d2aa1c45e93d14e4fc9d8a3b023345c8c1122644c5a5a27210d50460a5a25aa284eab215e19ea0a422829e8a291a27a4c9531552368b8a0ab67188e82f93b28eaa98b2b238c9796711a2048692d19a5b42ac7191d23660824cc11022ac6786116a5149eaf215532425e648f62aca29a212d504d545589)
(br 77
(br 108
(k 8 20 0x24a27aa188f0a31432ed2f143264a68bd28e24a8685fa264542fd231472466b859d2f30c50ca788f092aa22f53f56c29a929a72924348991517a4853715117e594a992524667cbf8bd46c10e2647f26e0c63389097a17a4443e95551c2f461a9a54c2b49791e26eab8979592223b847a9e0bd4949f12132aa18338bf61c2a29794318638cab98f29e8eaf60bd4bc474909764fc4dd1b16a25ea088891d2422d4bf12f14e4fd4f13e2424bc8f5b5255f52f14223a9089310d3249b94109797e20cbe87514a17e5caea14a2f890a8e54c51c5191d25ea684dcbf2644949f0bb29e4744987313e2945c95344428c9292f23c50451d1d35c504978f61264bc4dd1b2b55f)
(k 9 36 0xd51025c8530ba4f4308cd2ec478670d51dc354950d52b4368730b92bc2948b15125c09f2e4bb51c5054d087172518db0d52826b8ab0b930c2ecad8693224e4a292527a2045688f0aa1b45197a0b92ec3889517a5a8a092128a1cc3f86d16a4982ec890bf176528d514e2b49d092aa24c808c4f8b50da36c4dca711e494b918659c6b87d4442ec4bca092316c9c8251a94840c65d94628628c8e8950e211c9f96929a35d512ae17243451c1f92a46c4084a97e45c6b8991b61465e8ad15e2747f11125e2e45e92149459c1fd470bb5443995713a499920752f4888b52a2294898790ba23455863112264438db0233346187b13e17c4789328418c579950c22344489313a2e4a586b2261745f94d22e1c43d88f12f2b46b8db1861865a84bcd51724943d88f13e2d46194b22636c751322ac354bd14228c9113721a46c2e9390c62444f8bd28a2d4558ad0c94742447b10d1124088f13719223c2f9420632fc5e85d9422d44494f28c4dc444508bf4bc898bd2362ac44a4a1222d43e8bd0b5224d50bf156244539512223249907f24a0a13252f25a2aca391b0a1474868893342d24c8bf1aa324868b517a57a2a11b25a484929431474fcb699a244a08439171b62ac3e83c96a494909aa10d334488952422743d89915a36cc914623ce3))
(br 70
(br 168
(k 9 33 0xcf19e4c95d564258832ea2eaa692107624c4a85128a594aa88109d444204a50a52fc494b92863541426793e58c2fc5c8d528a264a6848a2a33cad14d36c1865288128621c30d2514d4ccd113322a266679ae08aa364bca326624c389a929a33cac84eada28e455530a3674494e3172354c904e9861c62e4c925c244a294f27a51c9b9592ce50c62d2f1114cc2451d12a19e61892a420c2578489ae186102678618ce1fc6b897a8627c5794212f1213555d28a204484a28f21422a88d93a5c8ad8cf15a4e4999370cf284618af2221126a8c19ae15eb392f48c22228492aba26ed48c315e1025c8d50e26497609094a455590952bc4f8d117e22a4c8b91111d4454c903d94227c9f93335263491a4a17e265550cf35c454908b92aa4745114d2b24799a15933caa94507e15c3b846ccf24c2f85190e53c9f87f13f22c4b88328638c324a70c93344f8aa93d29a6b4e08aca225245695d21a5d8409752ca35c8688f0e25c8ba86515a242649112fcd9)
(k 9 26 0x2ec51c525754bc5f8911aa182b286253d4449f88ea3629e5a53b15544c5545791b1aa2fc9f8c933a2448894913e8b8a3a7225e9b845d452ee5246a94d2229989f8a5a3a46d5b0ad2723245e87529a36ca38e3344bd62d1d2aa50c4788ea36594594b913a2942e4c90bd1a14955b0c12b6324aa9aa12f3055315911b30537050a3a3882f53d22a46c5c94914a1b43f8911aa5144955511b54c8112f15b6450d0b49591aa9d94528624cc19371254f51311511e2e4a98972b630454cd92ca46c6a9371925544ea2e5341769e89113d24a8a8d91154dc4548e9261b424a9f93d5744bc8ea72888534b2a36a38364649594ec6a94d27e25ca29432222729791715b4dc4e9a21b249447545112534558c599e50c4949d13e324ac8d521a4bd2157c564684689754749997d11d5549c89093d53448cacb2229a4e89c86887192a8e881226b28979390c11d4910c115e6a8919215144e42051d11d5251513915a2922fd151922ecc589cab22923e9211674745959d13d272a184ea9a35c204908d95544cca3a460bf4ccd54456d))
(br 63
(br 168
(k 9 27 0x2744a95523a4dca288f27a50c4c8499722b2558448a51324cc439451725f8678a619e68867ad62b2a382f9632665389b8cd0e610e4348d8d72fca2a2a1af4cc5391d11e3449f95928624ce30ad08109333cb913a0872fc450ad2642e4a51a2146538e336413e498c92441325044997e5943a93929a51c4f8e319e17e5191635417f444cd28e4349184b24220c4989123621a528b91a24742fcd511609949448ca11222244e85d08b19451ca50a134420cd5139434cf0a513246ca708a942274928cf0932b45286b13e2445c890906354c92bc28cac92f25c3349e9b625e204aa90d16351cbe99d0a5534578671250d4b28ad052a422bcd513d4544856d0d524a5fc9f9912ce2bc5f93d46c2946490632a60c6792f2b6918254d535c30659c9e8a124a1d51b15948c979154e462c4bd631ae5344fd0d12a484a19412ee2bea386792f48c434294554e51d09baaa31653420cd550c508bc9561563646b16535c60ce3444bb)
(k 9 29 0x13d2fcb928a54c869112265356728e0be3a89911e13d17a5d95e2744bca70bf28c4bd4b13d1b228ca113728e8d88eab61766b8a593927a27a889532364dd3f08721a4dc4dd1729a6689f89ea5e6d88e9392667189f9212b64f86785db2218b2c644c29a229782ed3d50c4742ed3d4fc4449c89145c2225d86491b2fd372aa58c2f8834f44789713e28cbb87310e44c498990cca22678d721a19e8e8c92365089b8b92f2434888b522e19e928db12e27455913604474ad9a21414dc59ca495733c59cbf0bd36ca990d1ae35459cbea360d74f46d92e2222b25d8d749435c5593a1ae4749799212a4949b95529226ec08d121a66a2a16719e8d8a0a7aa385d9472b22ac4453713e14d51ccf0cf2fc28a9e97a3446485d2ea4949785d9aa9088e8c922a4844195b22e2ec2b45fa7a51c4f8a39ae1423453f13f604172be93d4444f490945292554ad88b50433d5309fa4a8d82ed211322f406d2f0bb45ca68baa3651c899530e69b9b2af923))
(k 9 30 0x7526e54caf8649a227a5f85ca1a14e3d8d713f46c6d83a8a397254c8d93333435cd512d0d54748b9472724dc99897a4225eaf8a893353c9e84386a94f1d432899a2e4ec2893928e3242a97227e8d9760bb04f62ca5a9e36c479c607b284474ad13a265450a3a7629a15ea385f22219c47a5a52c9b8d92b24845152f0bb4cc8991b27e19a28c9914735c69cbf0af27e55449a2e29e1c69d911226484cb8bf22e264979b61172ec4753b2a638c8990d11e51ca693356c2eca28a3a225045f95b2724b486abe0e30ce25c578952aa5d89d0b53642e49905951d38cc114754ca285d8af46d3d0c310213a2b4991065148a94305d2fc2fc61895142244a50cf2226b8434c32aa2bc408ad3446d84e53d2e420c454990a1484449551ae254264ad0932e433cc59222049f94328a8e8688bf2426a85c91513a5648894313b3549b9450af4942bd2127e23c4a8db1027186b8c325c0a333d1b13738c6a8a11022544b8679ae50c495331252e46d8c32aa6485f8a11864fc9b9212aa5144a8971262748b02bc67b0a2844aa2223c9d9591121d446d152c651c6b9550cf4746890d11b50c1d52115914a4e899a7e66850c752ca5545f89d30a1c6568719a2186ac8408e33244a867a1a19e6146494327e27c71a9a132a29b226e236254c3055106528d715e528cf1ae534a39430be21c3c8a125e5a4db93f15e22ccd0bf13e25c5b1234cc284519562ca2949d0a51aea28449aa2464ec4094128a474b904f15e194a08b90b9494b684a9b235521055a3a26e8d827a464e4998c295e12a8a9252446bc4b937141624a28d51565346793909146c6c97f27e45420525434bb544710d911d29e5d86da4228a9e88918254c8d913266354bd)))))))
(br 106
(br 113
(br 134
(k 7 18 0x67a4e44c1a2939791329c919093976344bca9a29e648a197e1c2a5851ccf46c50493aae12a46d3f0bf15e5f93f2ae264a508d33c5a85a85a97e9383a8db3442fcc914753c2d5131c216a325214ec38444d410c9465151210ab3452513924e152648bb1694fcb30cf1272865a8a78715042d446c9b24428c1dcdb0a52865f9763840f4951924851d)
(br 137
(k 8 24 0x15705f1272bc592da1dc4a8672fe62cb187515a3244f88d1364945f85484cca922e49cb90472242049d0895b4234c10a332445cbf5544e42a4608b249c8ba3211251cab0304a353c679c22724644e4ab12651c41857952146bd8608609792ac529c2156a58278f616a384ad0af17e3f85791a1464d85f93e15618251caf0fe2944f89b1226d851ca91c26791eaa9471b624c908810ce2944190513e4544a89924a464414bf2ba2342322a9550c608f28ce10e2234928a0a2a608a095d2e4a28a39363247d)
(br 140
(k 8 27 0x13221d430ea33cb90b22ac478564cf2cc5fd9f0e2146908e10a51521fd7122e23a6884fa8e2fe4b85f91663c9f8549052a21d42e4a88a31e42e4991592949088f1592fc7095e0b24a845947274b182a4591661f49f9920591325049291d2bc268890932724785197e2928a85fac620451c9d0af2a45985f9926084149291d2044b51728a4e4c889c937504275210be08959d7914154467c471392a42fd271172cc2545295e0af27ce10bf23a10eb39170f61d4c114312e19c3b8831211f4a096d23a59c129450b628d4715111d25a4089d22a102829451716444cd4118220a709394fcbb)
(k 9 34 0x13f1672bcac93b0b921c4694f13e2ac2553307d2aa0bc2785f15527ca68a5192304a797545c858969552fc55c26cb52363445c8c917e2352113f2724cc55447544544ad92d3062ac9f939155535270ab15b5044f893a760e1445710bf69c4455728a4542a5170c142c9f84154f534b316708dad26347f11a26449b7e5f97b08718ca2857a6617e9b89b96a14120a3f85c90e16ca30bf2765988e8bf1cc3d83f9362ce4b86da8e13b6fcb59871261b62fca395e4145f14727c24d5713320a5344989f1362345c9652ae5a4a99371454b493a7e25a8589391e2a22fca387089b16a1ecbc9472ed2106d96a1372fc594872ce484bb0bb27c3989b0f62cd1708714d2429d9332b258ca98a6a8e1824b51102ed3b5454112d11e52c599362ee5aca38db2a64ec828bb4e452c9093b2664b45c8bf28c2ec8d09f55c26d3f06da8e54d270aaa22b28a0a2e42d4f049cbf30a5e4ca9452ce534bb21617e8e91b0861cc9b9571322b45184c8fe45c9f99231a53c2ed2128a4145993319228c85899a2e5485ac51a725a4c69652ba554a28e132a534475272ae17e2551711717ca993728e0fe8588eab22222fd0511711d27d3b11d29275c4f94506659ca58b320a4b89685f8b65148290b0f636c4f91e0f6182cc8b31522764f8c907b5448b95709f4dc5447f17e42d215fd4319e09150c828ab14314314353cb90db60c4c9152bc2bc670032664dd7b1110712ec1f93f2742a29b8f626e2869fa9a11a2ec3f8bf156534968cf23a5184cd4f3041328291e2a24151b038afe9d85189b20a22c2393f19e2aca687f105544388325712b227c9c96b29a59aae1912caa1977146484a995726e5a8ca91d0992fc2bd3b169544558cf11d2cc245910b30bf4ed830db62c5548f0a897690a4e0c153c908b517f1822fd4323a5248d85fa4e5acbb85fa5a514c78b88ab1662b5371372fe3f8609b61794eca8971136648648be122474cf42d25))))
(br 133
(br 140
(k 8 20 0x409121c4909630be4fc4b8c90ea27e6d8ab1ae09928ccf0b317e4e8999471f42cce10a91b6294544c914611250c4d87f1662a46b945204c4854450d2d204a29722a2c882e45f1921fc91a420fa286528591165344a8c92e22f45989e11235ca294d166544484a933c1062f8b313353cc7882ad65fc518cf0ad1fc4b4999ae1465e9c25d8a286b97229e598bf13a4781f45f0bb2fc1f49b2ae324ad94507f17e5149993b50c24cb31812e2278524bf2765151d0bb33c48c64a4215a33c498e12424798e0bf4cc9d9230bf4dc5488a8bf2cc4cc930d719f2fd2d0a390635c8f1574fcc1)
(k 9 31 0x3443445c91e11e518a19226ec55d9710e25c132598569a2678678ee32423c830d72864ec4f0b361c4ed270be2ac2866395523648cc79872a2146a5859c678b315a204bc91d296484a195b29270c5c9462d53b2fc2fc569430ce1d46489d2aa14c3b8910be17e6b85fa4e25c55aee14514a15ab88871565f94d26633cb598b05cace534d716648c33d532ec28c4794d25a49c3a93b2ae25c5598223a638bd0b261cbb98550ca58c915a1366b86712e224998a291620c0d769cbf2ec615270834ec5583f83397e56ca308d8ab2fc6b9822b217eb387315662c4f1765f98b0465342787d0ee4cc9d82790619cab8730f625c6d88b24e1646b88f182344558be11e514cf57c2945989908f2d4208c91a21dc20c8915a2742cc6b88b1922ecc115611e305270bb13b11211ca31a7176488b509d52c28cab0ee67c4585308923c23d272925acbf121192a284cca30672fc5d8d72d652ccf0a19761d49b0678ae19c1794d2ae1064794918262c938d75fc1b4a29212f65249989933e49c3b87311629421c7b0ce5acab88f1564146d8cf15a2fa9e1112d49385a97e48cac9050b619c4a84f0c22941a248c2d86308e4e8a50f62647095716a21c6082f09e1fca317a16a35cb91711ae5343a87b2242f8608b34fc0ceaa99251c22c8b8e10ee2f41023f8bdafa8293b24e20a4959f0f6346438c292313c244951bb534a785f966166306204918872fd111a12cea18a68c09451c2aa8afa7652418c70a220f6a1ab25d80fa119762d4a882893a19c444750a32b4a38b32ac28c286929672fc28c330795f45653b0bf2b41765189e0fe4a8608bb1d42445188f0ea43823d672b24ec278a30ee3d83e95609b2fc5587b0a655c2384da86136ba8c111e2f870855af61225da0a2f22463a96663a6e0e126c688c929e20a2c8d729622c5c4ab0d12cc608a5b0222a51855ab254893))
(br 103
(k 9 31 0x4444bc4c85997e05251aa227e2c89fa3615a6893b13b2a24786b888a0a2724789925a4bc9da4e12231c5d88316a4484683887732e46ca589d246204d71f435c56ca88fe2cc9daf21762344ca2a0bb62c4f887132146204b30a31026b84c8b91063c85189922c2045daf21662743c8870be20c3b9670995642e8ab14a7085c8e215a6382b4e10732fca887122e35c5e8b91324782045288e8fa51849ca321c5587f23622c3a8b913a6885c88f25c2e24093923a1ae45443a82294388772b2174b295203f2ccac87f15614a458530e21744b9052ca2e2a885693246c20c5f0b31f45c95e20a534bf94529e90a3217a176448710ee20c688a515e26435cb918e2ce9d9592b62ad470a916a16a2f44e4b328c28d1d1235cc51d410a310453c770b54fc9791b15613c2e88e93b11a48cb193f25e454bf12e0a956cbb0419762ac598971525c8938bb12e59cd705a8b918e1dc6888d2a2a38a3976908908689464bc4195e8688c92d21a8a8ad29a574b289d28a434bc87b4ec4ec7112d5b4a9857a0a146af859afe0f624d4711a09351d210b309c9469da4a1468880ece12be2744f92108c95e275472da54ca282bd195048889120c1ed170a34bc4bc9d9252428d84992109359cb19531225fc46d390a34bc5e8bf24a45c418fe0761ec5985f17e494a796310e4cc478a949c28c14a9d8b324e106a38761d44f96331c17a2b4a30812cc888a50ad27454c7f13b1cc4994b0932e4595171224bc5f8b612231c4343e8ee4849291914627c5e48322e49c244bf0a31524781983b96a5c8435472822a44c95e2c65149392513ec58454c72cc28cad2ad13)
(br 138
(br 134
(k 7 23 0x7b1aea09491a24d92513e4b45b5230915444088d23215e7086b9520a2a785b4b526e14128cd72a220c4f91215e34426cb52fc0fe518af0ea1c48c89718446c9785b0e220c6b9260b68e151c8da5e62446cbf1064644f9250bd48c51d7f11336cc701d0a227c468a0952648a387716a324418db17e9d83a89d992384b30a30e126c3e85197a2d4418d71b62fcbb)
(br 137
(k 8 28 0x2bace2b41d1665a4418d719224c24d632d61ecaf89c957157074a7a662e6ae8998c75144cd5b15f03aa585149c8c912656dbd2965751b09c9a355cae94f07f514a5a6e0e159c2741d4b456d5304da322720e87d1196754704e9530ee2344d8bd09b4dd7d16d64c9f05993e4bcb495d2362da96897af22347509f12f0fe6d9471475b417c97a8a12411a6d93a1b659d7912f204ae89ca6e25e464bc8ea1b696896992288b8a4a23613e4787b0b8a665599d2f62b25f8430a936c384570ab159384b314f2353b054ace0bd46547276674c595d2b257c9292d2f22cd89)
(k 9 28 0x7d0b3a8a5f88f22235c176a8a7e27ead89fa362a29c89f93e29e96856c9b54c53d330770a335c468990af2ec35cbf0548408bd26cba94b0e2304d718e1dc2f8518b6a0a53c389252ec2bd2f0a308926c469252fc1d1512f6ce8af9251f44b426cbf296494a893e0fe25e9182a49b1122b41ec8124651c608318b60e89d0bf27c9991e08f2bed19251115e41749b10e13e5f9512ac5c4445392ba234c088f2f64143b8895e4ab84111a2645eaa2136388a89795142249c8b21c23e8b89470b26883e88f2ac324a292d684246448a31c2a08545230a344525145370c11793849984691d2d6ad9413221c4309592a22641d4d1152598ae92328a5ed8913715218e46831d372242ce288c626e3d87309babe1d42be9bace564bb2b636c41857d0527e17ca092d0d11528b85fa4613292936137246d18d1156475510bb2cd490478b34dcac94726625e494bb1512fc39851d372ac6d8834ec4987083a84e9921665d8479125fc3f89328c1f45589319226c4c8af0994e42bcbd0712b4bf0bb0a91e460a7e15215e2fcca8e15041ed5f0f22f4d716727223c609332ae2826b93f2762aca796b51c18e478639362ac28cbb54c28c5789f156264ac9532fe26c9d9b60b31461d55b0a32ec3f99514f4b44ed1b2d229eac8b3926272a98db21c23c558b59662fc4cc4792636cac847a8e05159c0fc811a22fc478db2b26249b02751b224d741519)))
(br 93
(br 134
(k 7 17 0x9512f16a2b6ac93612a2255112aa899f16a17c25e4da8e298b912712f26ca316764451c4f143143564830a909b254d714324e2ac5a9b617a2a25e4e109b1d44a8c90b911a4bc4a8c21526b89396a9084a8558b92944697e12e1dc4f83aa4231cbc99f16a56c9f92f4ec13c708c727e184908bf25e2d4b3)
(br 140
(k 8 23 0x4710509511c41aa21363b88b0612ca1c45789b30a274d70d71145446b8950d42a244af21723e8bd09da862826b952292c88504d71641c44148927653c9291723a50571063a0a5145e959061294e105b13e28cc116324e4ec1f9922a45c85133e60c129911462864e54113a5e41f4712464d850d412fc50c50c9b5441f45fa9e2b22fc4a95e1411465f982ad8a294d24645c51d4129e4ec4ec6b9061ae26c3ba5a28ebc96b17e4952117917e63c4e8a4a7e2bca88c72425985185f9822865c89692a1e42fcdb14324a908594b94142cc419521460fa4f83e8ce1fc558970f614c9d8b390644850cb95142ce5994527235ce108120a45ca38954dd33)
(k 9 24 0x50c4483891d50c9116a5f849c9114c2a25f8ee17e9c8829ae09f97e88888aa25c827cbf2866082fd512b24185f9662aa50c888c7182a79210b9a0a224388c11b6484414a4b0a53d53127166a68489595149685ca5e2a22868893928a5342cd2f324544a792f182918468a1ae29d83294f17e18c55883065166a885fabe1466b85f8fe10256816cbf13a60c3d8530e211c3e9122f427c6b9229985f8a4a0a286449592761ec908c90d751c2fc5cc5f9ae4ed5f0339aea784d94f22c4387f0f62f43c921192a893924a4b4af08128e1aea08a8a22414b919f10522228eb399f35cac92118225aa18a9276bc85f93e29e2865646b9670e2a8891b7623846ca3823946aa8aab761ecb998b0a62fcd08ee11b1dcb98b219746c9194f1f469c356a888d0b25f83189f1252725f84a9ae51c9689692564c46d1739669c415531554ed5f0d71ec4fcafa8638249c548e11c126c2e551112326ac88d8e21ec1ed431044e4929231054fc3bace12a564af56c2f2525470be58c4393b3162bc5254325a45c9295f4bc26c5784713e5242a8bd16a3044444120a2742bca49c22b45496615e35ccf9cb30654c9196729e64c53c415252a612ca30f604f4e4889664b42cc82a9a0ce559474cd37)))
(k 8 34 0xb94e44689d24cc58830b32b4b9849ab654424d451215348e85ed4f2765cd5504693a2ccc904e9661265793e172a48559220ad2cc47a6e1664b864a4a2f424cb51370af4644695725e13c319270b611e558a912e5182cd37139166475190e12325ec9383f2b623d1325e6386523264c8b8b312e5ccbd97714753c2385f09e2d4a58599466dc93868a4a5149b9570bda4a638f662c2d92f27ea181ec8f106126558fe0beabe5543399731eb58972ee5242594f14652cc593f25e31c5308305695620d132242962d9ae0899265785c9566143f8651473441f8498aa20a4899f102294172899522f424cb508ca9e474398ab0fe194b398e1264648914555435ca314325c23d7329211e929b60a8b6a49c60876126cc82ae8c94649ce19450fe36c5b3164dc2b4499562d4bf))))))
(br 96
(br 113
(br 95
(k 8 24 0x45c2d41068a952154455190c61c4568b4976a08c4ae25b4859522b48c9312422ccb59752164b4b88af14e2d439832a72a1821cbb1562285a8d22729289891b272554909262ca2aa2a9152da22a55489ab24b490851a6225a498a1a1622a9c86b47d13a928928d26484c51510b1322e4989910e62249995727e1b5252425b49e94923436c6495914e5ac50d0b159292a789307124ab8892b0609550d190db2ac42c9396b2d24b48c93307e16a4656545c286938ab2324fc99ada1710c636c6488d12aa18ab62c2ca4a8b5a36555671714e48aa3a16724a858b2a862ec9988a9255c450d572261152ac4389d1321141c85525a324a0a6e4e436aa1aaa1335944dc952aa93831831a4eca89b89545d11)
(br 87
(k 9 32 0x871d4928a1a2260c510ce20c1d84b286174ac89308a28e23a92847aca0ec458830752b4ac89e04619c5692a2665d85d86da4ebd85c5af1769d814c3e8ea4891a10e5385948750451c0d6a692d27a8891d2ac2422444aa9a494568bb27e4b49c8872765046509509118b60caaa4e24c539410db494990931472662b4b69112b62225d88b234a08a6a3644c4c8a1a6e2ad8d14324a21d791470254532344c8bb1261aca093f50c8908e91a4ec485273065645394113423421c4848d50c5e44506b4dc2551313f24c55835ab21122ec6527214d1d5310871569687229a0ea24c9c93f4745351b1764951907504ca828c83a8e21329383a9372a60fc5196d2acac8a38ca2381126d8d11664845185d1422542587d15a9387114f24cb50a593308e24c3892d2b24e49fada44c5a9252768a8338990991cc459520ba50c59ca1a224fc2546525a22222888a4e56453446a8e2369b8889374542ce4e51b0754fc8a9262421223a97622a5582b44792d29a0eca994f24c4b9152421744a93324e2449b9591162ac9d8a72d4e1)
(k 9 28 0x15905d4f5272764b444593157334b5843a862ae99896a9624e2cc6393d49449c85a62192192aa97528e0953250b15220c5d4ab16a9083ea2612e2d4558932166d850c36c47575316939461b63188890218e4ecad0a32e436d4108d2ec234b30a12ac1431d45993908eba8ca2e2474508ab16638850c43a4e4ec55aca2864ed2504a92515a1f48b8bc966939922222868e8baa8e17cc28889723242868e96610e6d9631428588e8c71265a84f4a18b52ae858ab22e64ca70971472869e8911062b4ad8c717d4ec4f51717616a9c8aaa6e16628ebc94316a938aa87b44c5588e943156b28448ad102524328ab29a969c2278b58709574f44992d2622b2a1835a724ec5a54b09546c1744a97627a9284c42799223449881156494cd12511562cbc9672aa2544e90b2862845a89336d3f0870c62cc4594714625ca089e888a4e3229889295a29e42c4493331a5acb89155049c95629e638859431594b49d9391321168d91512744c524b295610b28cc78692c62243d89d07529ca68ab166909c20ea9e8b31224095522e454969390c6534668a1a2263c639250f610615c5094321c98888a66258889392622ac53c90a1620c1d51b132498888ab36c3887089522a484969432725482ad7f12a264a68c717f2a459925115505190832aa0a18eaa39630a4aaa42cb298e0a24aa9a2644c4a922a121524e10559c25689d8ad156264ac9662622b5252348f)))
(br 155
(br 108
(k 8 19 0x2325049287125e44457c9f97b31a5fc97873232a190518c8d85d29a4fc4851913b15c619495e44ccab0d72222ed3d14148c5a88d89097620aa69192622ac9d94927a2c6a088d9922aa91a4e0c92345d54113144515088ada0ae9791b08f50c5aa8e08124651d192365c4ac95734a2ae46d6d0c96148895513d1c45a9162862b22ac929112fc5654d09f2e2444d79790bd2ec988a10bf3242da9e15a2fcac8b8a0a4783244f966464688892be1ac7328e0bf2cc67c9f0872ecab8a18e64549388f35d0b)
(br 133
(k 8 25 0x9114e2b424aac9412e2ab91e31c9383584309e21d5f08f46cab13b29e2985d24614623c73021c9e91e559a31ec20a4f91611664845a7e0be53cbb0ab93d53caf91b24e4fd5b12525a2b4b695d2465d4a493114e1744445da2a224444b511146c56505111504bf053b3e31cbb89f0a753d4713d2625248a94b2ba55c8291708b50422d4708f46c70923192152339ae12520a5642acb509a15a9e85590e2748f0a656c4a8af98e16a2e9231764fd4d0a6a7617eae97526652c5a95710e62c6b87b27e4445fc7350c4442ba3a94d13a17cbf95953c564bb1191aca1817c8124631c5d95a22a6153f1a259c5fd3d0a7ab28283253f0d630a2b21c88122e48c8c8c914e4f8bfa7a2466b840a0a31c3f046a2224aac89522e5d45a92332a5046497e0735c4ac8992ce13abf8b890e10c268570754149e8bf23cb3)
(k 9 26 0x8888891922e9e9592b6242a392d14704e56c8b92d0e25754d1572a451d1b1574fc56c9da4a0f69183d9922f6978889171162acab8a92464ec205252b21c2488c915727c444908a951c2bd1b13d2fc2bc9ea5e24a2b699a7e53811ea392f29cab86718e57c5f93f50c2ae2fc4f9632da4b4a9923204ad925286534ac9111929389691111b4f49c94310551cdb84aad22244457909f17e4ec9791723635ca385f57c57ca792f19453c48caf93e4f42f851b6e49c751552bc38451d1b25e50c5992717e908a185707729aaf90525e2bc9c9230b69288c9272b248c4f94f15e12a908e12f24e496a9227a16d3f08d17e2224085192a1563e8bd05329c17d431ae30c5784f91127250c468f6998ad8a70951565794f04d2fc445791c229e46c8711b2742fc2243b93e524999462225e44ea7e20a979225d8518409562ec0d64093e5fc9792527230c614ae8812642fa4ec4a899464449052ea5e88d04a923272b6a225eca32ce44c5f95311e13e6689114957c618ab1325d4448469024ec8b8a716d15282891a82b888c92f2be2c68d898ada0ee2ec4ea224b5470afa824647105987118e2a43aae24642a4a70bb0eaa099208224624446a720ee4e89cafe6542a57509ca6654cbf97532a6856d1124bc5e53d0abae2408bc92a27a5e863b0a27eae8445714b44e4c2a3228e4e46b9631922ed1b38515)))
(br 137
(k 8 24 0x978acafa29ebda0a29a4154317e13d31cab98b5542869eabe20a5549518b4b456cb50ab3844845f449cbe9b6a09794cc4189113e5b4b8a2222c3853b13325431d2f0aaa82648499052ac2865f52122222c17cab2761c29789551c5349e899aaa4bd591270e14f463ab60abafa82a321332d4aaa5a4e84455557423ca391920a4ec56890a864bd5309325e2fc88a362e2554555431113244f5192ba9284e9191631ae9e9552ba26646897af627aac92d02b4a9122564a3a0a2353914709115f3252f5b42628c95505920a9c9595f44e4549311195ecbd048a5a2768d847a7211e498d713327ce108913a92a2a15b14f445271412ac4591913d5d45f8a0a364ec2fc5ea621ae5a8a093145449c2653d4bc22a6493d1c449c97a4a11e53ca587b28e18e9786396646c6b95f50cd9)
(br 140
(k 9 25 0x4c8ab09e9ae1ae5654f414a386baca29eba88917d24c35cbb0b356c9c8af286cc9212664949d92328e684d6892afa1dcc48828a0a86b284c9064e44151d2e45d9ae56c414b330a5d44487d15a4e4a691d0b33842e8bd1063245504f5052e44e9391925f8518ab2fe4949ca2a2544948311e6c8ab8992543984191213e6d8c3156066498af1472162f8478bf1ac3b89e92d24a998328af1252fcb30b311d2c65fa0a2668a856c9991d1b6a792515ebe82e8ad0be4ec329252862f53931c29224aac92123a48c98849a726acca9691052e451afa2bc5f94312a538559150c79021745d9474f49c99912528628eb299924233245531199504575394142e42e5272761dc5b53325a4e49e8cc89f0d61f4bf8cd2ce4b4a70ab4fc4aa3a12631655a9a13e62cbd19202a594e10ab24229c5d94d2bc751251574e4a6828ca727a31c5d9ab1262caa393f15e4e5430ba94e9988b836d0b50c939231754cc494c910b1ac26685a820e15949ca8e6b86d88f28e2825d97308f5ac3b9332c628eab92a2ae1564fc639574e5150a72865fc91882a4a2bcbe95928211ea689f8ee28631cc956d530a31b6524558b495e24c4e94124e27235ca0a7e0914fcbb0829ae3b8908a72162745589320c4145d8451b648ca48b2a16454bf15727e4945799220a4fd4d11527e7084789094e2b4c587520a2ac209b20bf49451d3928249cb9abe143414525651475047094d2551b)
(br 146
(k 9 28 0x13308d2ec91234bd8d90e61ec9794b2e22fd110d92b6ac840ad65345988e8e246c53cc90bf31c28cdb50c225150b912f29ca687b18e46c448c316622cc796b1b61c48a91e176be8479561b220c9993b25e5c4648b314323429c8d83f1432fcbb22a35c9d0c704eafa2f48895911613c578c90d92ac639662fc20c8927211d3645653d0ea5f4bc9752ba1664e82ed4366c649390bb13d3657f0bf176448a691156d9911d22236ca68bd1926b84446c9ae4ed530b297e5acbe8d72ba57c9c9312f254c35c365694151b099899a226c93d11a20a6b8bd25e4e48f49c9182d68884f949594b4849d49474b92765c4a69591922f414e829992464ec9697d1494745f9591922f4810a4b42344918438bb14313225cdb17e889052e22f427d4d192d385391617627c6b93125a26635d8b06bb0e5ac5757f09736ce786baae2be9689eb6ea18a785393e13ca59921ae938989432be49d5b54c2e45f4c293e2fcb311117e2cc2fd2715336cc703e9595f45c9110bf4745fd530d631cab1431672fc6d97709752c2f84785697eaf86da9248c9894d46d0b)
(br 158
(k 9 35 0x35d2722e4e8632165d4b28bd2b21c48a9a73324449693123a4eca384f0d729c97862d1d25e4b4909310ab2c69386cabe25ea39551b624e6ba9e2bc1a4bf0939662745f849a621ac578bb28e166bf8a3aca254aa8d723435ca692f59c2ec274b31ae2bc9691d242254518bf2a414e2cc8f56c2cc53a7250c2225d89892f664ab9752c622256897a8e11a9c897932216c28a1aaa22e4bcc28a12ae5b4aa9392925a8979315f49d8635052a4344710a08bf55c6c8bb2761b6979752729381ae1ac4f166858ab93f27651c5997550c445550e25ac50caf24e2869c885afe1aeaf83aa5e3165f8a947432a2224ca869688586d8538d742c7511a16a42da11115f414e3a8ca4ec938a9484b911115f23c6c8a9085a2298853a724ec59d5714728c17688a5e1464cc530d71ac38813c9d94e35c478db2ea55543070a2225e539555cc4fc8b94d26628caf93b28ead85493908f384b98409761525595b1b630c384af27e57c3888d2828a82166b91e5545d9471525ccb587111a1b635c13cbb276a18539432bd2154c2aa1565f9b22cc1668e9260c35549089927415a468ea11d25a3a88912670856a1651c56c59c7b1b617c5f90b276a1853c831862ccbf8ab3062249691d09d2fc85ac616a11a5f8369152cca194724e9c850ca39391b656c8f54cc70a90a70d7414bf15e1c418c5f8b497612a908c70bf3654314327e3a82b4bf27424cb50a911e8a835cb397e58ca98732ae4c45945f94e25c518ab17653423d4708f4ed0b09fa3a13aa08d91424ec685432721d4a697d08b1465d8b591e176c7882a8e10e5e8af49c49ca195b0ee4ec8e93915620c2789315e2ec859c21460d65f9270ea534a38e14bd1b)
(k 7 27 0x2fc2366ca862cc5392d12151cba8b504697653c399a73125f5051052ca548a988dada8a82baa191a36ca09051526385d54308d286639534cc2fc554444aaaca6c8ada0a18e4e53325a5d45aa4e11127c56856a362fc2fcc70c945c46cbd14f5342b64f94335cba86b943414598a39112e50b0ae97e17e8a97e5cc5e8cd29636ca993b2d655c979210761f4a08b52c6624c693922e4b54f28e17e4988595229cab)))))))
(br 86
(br 146
(br 95
(k 8 28 0x9d88127ec79c530a4e4a48998875ac55cc70811c69e8bc9562865c8a1b421226c8348823251d0bb1462cd23085ae26b85c4c0ad6cc840981081245891914bc1b24885dae2a288f09da36514364c72f4454a88d94c427e7189fabe2be859331334ec978c72622e505040a164f4388b515e454718412462e41acc913b4c4978bb1ae3653709128c458cd0c65ad5f26217a9d8af36a69c4e8669562e4418b313b38ccc882a5e624a282450522a38c4187911217a5c98e36438cc90bd48c2947118413153ce33320e353d0b16b29e938a1a7e2d697813a4caa22aa96848a6249c5c93d4dc42d231430914dc8a8cf57c4749b8c736511)
(br 150
(k 6 22 0x6884e94d5c4c08b91122042649115f23c5c8c742c7184f3062bca78cf18d19e938c6a864fc5d85594b4cd110871a128cbd04ca22c8811285ae2ba8a198924e8988aa5e31626d2318110b6253d)
(br 51
(k 9 26 0x222509311665c4aa871a3a4448988931c31c59ad618e2364cd0b294a586398608d33c971ae26e5e86394b32431d151162964cc49ce32be26c55899863abe9b8d711130c474b911b26e5e8639122762169ba2a13a232638389c626c26c7f1ae2f633cc31714545e857ccf17a8589f17529438cb9112d88678508aa1924e8c32162f4ae8a5112a685e9511924f48e9890cf49c4dd5d1335249c93b614a31111110bfa6e8597355c93913010247a6e519a728aaf8a69ae1ae8e93f66c38c578a506b13e2227189d31c2f4890af4149f8d750c15ec794f21631c23d1935e6449fa4611113ae394f2622f46793b13d5f44b97b28a2be6386396650d2f05e8d601a828cf29e1369791507a1ec204791662744b82f91621c33c831125c47197629e2ba4bca19ad57c5e93d08e1744490b13e4ec57c8888b29413a2290618e08a8993215f4445d8e3236514488a12a24ec85b222224f4509512aa8e975063a3a5f4888e319e634aa90b3442cc978d712f26d2312f524d9)
(k 9 32 0xcbace25ed1aa2136b988315123448cd70d749c1fc8f0aba6e5cd3306ca5e898a88bd9928a85453f2264555527627e4148e8bb14644c9da3212f364898889ae1ae8a91d1064ed5f14b14b23c6b9450ab2ec6386ba361ae5c8919062269d8a733c164e306799e57c6c8d7116939672ba4549e8a706ba6e8587197653c2657f17f1ae9f893ad688868848aa229a859491275f505048ad634404aa88a122a5e4488d917229a679692ba5249f8459ae31c33cbb4447f0a895d1724fcbda22529452720a149c9f95f0e3344539a147436423c4e88933c6910b088876a889128a4e5711512160d742c93ad65e8345274ec0f65c4c493f29aa889d2ba474a293b2726481d88f20a2845d89f11b3244e9151911928589126c53411e5c9a35444f89b89f5c4c894b2fa6249c93b28a5d413ea897a33ebd885a3a91b0a29e54c54c7f10e13c38ca7aee09e9991327a13ea689d8be29a47852c9f18eb5864a6e0cd2945e8b32d659d0509ea3a4dcbb07f2d6415270811712945e8a2a7a3443446b99244d5f16b0b91a26c8e311229c6489d4fc13ab58719221ec5e8bb14e324af0a501494a2e49b97627a408a71929784dd511374cc544c89c617653864a9656c2ed3f0a7aa69e86388f1761fc999370e352d0b06b9335ec718af29e2d4b917f26e5a4b595b29e4fc9988313f2bc5d8c92961ed5f44543))))
(br 137
(br 113
(k 7 17 0x26467a724c93649d410a95ac4c493a8e3225a86491a19e5ac4d95e1523253b1021a229a6794712625a4f917136708678a92da45c708931021024da0a2824dc675472aa4ec6c8d11275fc64a362722944e4c911a5c8968a38812ae93937262364ab054a7249cbf13718e2aa938335054cc9684fa621726c8a78af344294e10d113e648aa89f34265c8b90518e60cad8d127a4cc9692a0cd3843892733d11)
(k 9 30 0xb5911302aa899afa2829798904e9554cd511415a4415750b55b450c4449d1a29684eae217446831d5532424c648d10ba2644695b2a64a899a322869882e57d4e423ca50c91473225449d5144455d0b528e57451c59aa2554548d7232504a193938468c4a8444508d14cca393a09c2e88d0a32946b84e992276a29535342d51b17a12a0e14cd4308146c8c9710aa2343a85d14a5349c8bd22419a578579862ac5988c98e1024689708d12f334508c71665184c90517e548c492f2d453cbd99134426c518c31ae2cc509510ea2ac17444b364b45f89f0d65e8a7893272234c91850c318e338a91662fca2a7625e29e8293b2aa27c5a93a8a85048295d28a53470a5e2cea98558a92d6a78a68b949c8c870a5a28259d5b0b92a245430ac61051744fa6210658ccd97114a2ac998e145c4c54b14d14d5f4b3a761264ccd710513b5345a95330a45c7094f2e2464b383fab652c45d2d22abf831d4d28a6482e8ab15d14156cb398e5b48a94515224c544b916a27a708234c73253913129a2d69e9192ba1565289ca2a13aad8c728a1451eca909335c2a6b68e12bea593b51c146828e129a13d4149d26251c5289998e57496a2219b23cb194b2ba5343a8a516a5145585f0ee56cc2851c671acc58a08938d6af93b13b0d666d3d06148f49db108f1925f8989521865c8b693124c28cc286717e58ca595d22a5145c97f35d1b33c644a784a8a515d1728893117a222be8d11429e87519517ab68a086898554545098a22ad8c89315c44c42fd1b5544bd3327617d2f51913d30a3888891b2342f6a191132457c53cc9454d9))
(br 140
(k 9 26 0x30da306b1464d8d905f17659835aa61663653b13e152988af0a90d91ac8f0559763648912324c14a599751925fca993f28e544ca859956678a08d1166324498cf1524c459d3b246265450ab0cf1b24789e98e41823d0535c5447093a294891322a45784b1ae5ac20498a8a344294baa6e18e668448c723c3429b94f5442ec750c723a2449f8bf0ea59c505372a66c826cc717e2e83f8d91062bc439510ea6486c9262162ec54945061294689512ba3645e97229e1fc4f8a791e54c5785d9aea389b93aa185e8a994a2bc9b89f2ea20a668bf0b92e238466b422a64dca28d923c648a293a5391506394a17a8a8931162ec3c91d1412ac31cbf0cf0912ed450bf3242bc5197208f454455752a42aca18b317228e9b859952514458bf14a122638548e11562e4bb415390668b397a5044da2a276328792da4f428c6b2fa5344f54505e8ce3249506711e1ac5394a17519ce114d14e4f45794550c33c9313d2e435c4dd0b2f250c5053114a2626796b0894ec4e8a71761925ac499b21ae9e9270c959cbf0a718e33461844976216528a2a72a39a72f254cad9672d22bc9f98f28a5449c8548c28a8514812e42ac4d9391c4174d13221867084493a17e17e40a4e0ce2fccf05fd3b2fc549a70ba272ad9471c266c8a90b5ac50c934151b)
(br 155
(br 136
(k 9 33 0x153236184af2be2cc5a9950af2ec328528ea2741b26b92a30ab394928e34619d0b057acea1859c6b2ae9e89e89e8d68b8479a31c653c9f9434cd4d11752c30a3583f21629d7d11b6f422e35a5e1811acbf01d48c68d310a6a1617e718a70e34e4978bb1c24f52d0e137ab68a58a314e19a5a8d712d22e1d46c9572dacf8b317e4f82e8d913102d5b5bd09f25a5a4a09022be978afa7275c27c979692724b57b2ce4f42be1fb4605a13e2e93d15f68d511a30d91749901ae48b7a324509490aab693d2342964bca083a4b4c29511ae334b393d1d4524a89392964bc9e84685d2f6b68b39512f64d846b8a2a25ed9508d1d44cc9f0c918659d310994b4136af96a1325249e97b2825450b1ad150d28a74f4528a091b2464e4939432a25b5852e44545c88d33a18d455a327a172a388b9c61c2999430cd2a2b680e8bb172a08bd9432741c20ea9a28e266708a8a7222ebd85fa5e1366385d8bf136af871a86286634bf93a3587091527c3445d93f2722fc638b929e18453a6206113acc9412a26b44a8d149d050af25a0f42d93d12222c7183896a0826c95f12d27c8b8b888729e25a42d5f26248c4f92722e638d70a327a45cc315f2ec2e54304a97652c46d151714b49e8e315f364365312861c6938b695f45cbf0bd863abe8a8b911b38c538afa7a51c5b53141555)
(k 9 31 0xd08a7454156a8a722343a96d19b274528d92f25f41b229d23514a48e129a29a29448d452ec4555515b1762a4b393f0d65145594b4cc48c549410d922a504a58ce988bcabe2be9e82825d8e1112a68811924ec4e8519521b2ab97f2ea93854425ea383a57d1513e2dad088a8d62e4aa840a7a4ec6855713a6c4ad98529a4cc52a0a1412464c52f2da3244c8bd1b2192af95b27a4cc529272fca18a693b28667cbf8bf122234a998f142384409811a24c44f9a12e2414a39c6093a825e4638d13025c449d3f13f5249d85e93e152989452ce50d4d2960d21a252a0a262d09b331e29aa38811922fd0b12f32a49d2d0c34cc5fa82324cf94f34e29aae94b25a4fc2fa82b2617d505b714d66c5056310b6a429e9888d5c4505691a128450cd1071a9a2fc96afe3841c2d094b524344528384a52eca18c94e442c9f94f2be2bc9697d27ad98ad9330e12958f0e11a22749d8b394e978d085ecb8a5e18caa89f32a38c8593b3251507b48d1714115d4bc42c538c715e17a5da461862ecbf06751c2bca51451555045d14145cd284545d57c4c44a91523408d545151725148b8bb4e422a6488b29238c48d452a4272b8a861922a242d4149c17aa291528e254aaada07f27e4bc23cbf504c7852b422449c8550e22a45088d0bd4548901ac6b9122e460d552faa097f27e282978a734e234508d14f430c5d85295e57c2646b08951c57d3919222e9783ba765154d0590c71c630c991564c4538a11a25a8334a29761365e8e319203a618a0a7603a479c20810af2f48914735cbe9811321125484e4bb2842ed55149152454cd0bd147604b905d34445ca092f2762ac3b88f28e344e102e8915f4c30c5a822e45249c881284938d12e2274c74151b))
(br 152
(k 9 22 0x5445197a9189ea2e1c4194a91455c4668bf28222e17e5ea162364089185fa36544498a71524a8a094f13e55cb69391261475c589454534919515542fc718952a215228c6c8c72ae8d859a5e15146c8b94f2da4cca28c498e4088d97264846c8318e644a599714655c9c92f17e106918af2e228ac494a29a29ac493d4b434ea694f1414f4a588b97e5143253f25e51c96a861831561a4409c6192ba867a820c75d4bd11b25a85859a5e17a244bb1520c25f83254d1a24a89e955143504d949c2a49e96a2b628a998a714f2ac489a10cf544a389390214f17e9786390227c49a2a152176a69c60c745c2849f42c42cb90bf0d707f2ec6127e27c3a88b95e51cbc92f2a228d4341456c6388ba366544f5430bf2365288b8af38c6784d838cd150c48a0a17e558bc8af09f4142fcd90da5252713d5f41495b5050da4f4b90cf2fa4545c93d2d46346c93f29e2d44e5155542ce8d8bf2a63242d4b90a538c1045faaa17e6385f9a549c4b44cc9312d2d4cd09f19260c6d42d11)
(br 145
(k 0 0 0x0)
(br 158
(br 136
(k 8 23 0x1551532a5aca695f2a651cc293f11545c284b52361725385c97e01831c5e4b52e4718e11665354304da2a25a4bcb911a2547091b23c23c68ce314d2cc5f85c8a12742e5434141d44b55325e2a6829150bf31c598ab12f5f419e968a136a2ad4717f27251ce313918e2fd1b17f12d16a6892a3589995722a1025c9ae25e25e708d106d4e4694ca94a42c7188313f6148ab122a6294ca8b193331c4597d1c646cc28d71062e4d90a9a2e27eaf90b0f6454ab947142544a69411b25f5550669412fe58c539c62eccc87199e1c66c85796a57c42d7d2aa12661821c7f15538c3b8b314353c9798e0ce50cd70c71b24e45a96d2fc5f42d55517624c6c96d1c6544468cd292614528592e51d)
(k 9 29 0x274509551ae29aa19571c21a1535390e138c4cd3b0c728225e51ccf11227462d6b1862825d88bafe1c2b98a3a7618e30c52a0a1c6152beab629e408a097e35c2bc3f88d10e75c8b93f1662fc2345298ea182cca48d717e308a11a251cd949c50c62d2714e5e8a085d8e349cc2882aaa2d4d093912f544b914113350c930e129a68450ca10a9505530bd1ae52ca49392aa312be8c4b2a2d4ab8d9514156106718bb2ce35cd0855b8a274a395312650d4d42c286504448cf31c33429e6693f5ac45d7d0a533c59d8f38c50c344cda9a1a24a8652821dc5e8a951c19aa187b14633c548bb186498a6aae0e2344b69a12be2245497d272cc8a684f0ab1fc6387199e18eaf83faae5f58b0bb16a26cbf90b1262cc9f9020bb0bd18eb5a8655ca393b51445c38d4329c544d70499451b2225432fc31638caf93b28e114d3853a8aa18d2a0a2865a97214a204335510e216729c599a228a328b48c33843a25cae61a25585297e97a3a1c2654a397526629c9d8e328a684aa953272344c090b4b45444bcab08131c62d4f0c72f44e93b28e29ea98e309b4b46b955454384859ae294498cf28e1c4508679c658c5482853f68c9da3a5542f89f97e1c2478ab9451b24ed5113b17ea19530a527650c5f5a32aaa685f8dfa8626c6ba822d256c5c98b11e29c5f8a52aa45ca197313b5ac555511a254caf0524bb2166b8bc88138c38ca516b2fc1c6645af1362bcaaa822a25c82b6719c2a38a39a213b5fc5fa86938c081263587f474d19c245c554a9093544ae8be94e17c6044c8a936245c5a97e17e4794359c0d6678c317a59c638bb0e135c548344e368c184a711750c50d5517e9c81c4bc8812ce5f97d4bd1b))
(k 7 21 0x14b052a5a5443f8b528a53cc4ace4cc8285783188d4ec3849f0d62eabf84ec632fc5e4baa76a796328a28a5d94716a27c6c8e217e8d8a88af52c4e49b1052663f8578bf29a5144ed2d20a1ec279332aa27d5b4744145f97913654ca592d4fc5155713f2768b84752d28e53c8ba1625a4ec4cd170a53843354d0bba3a534870ba97e648b51472661edbb0a54fd27))))))))
(br 81
(br 136
(br 137
(k 7 25 0x20cab0be9924e8cda8e1c2a595f2a250c4e4ae96a2bca895f0faa39710ee20c469572ce50d1b0cd19231c9f11b1fc13ab395f28255c6394327a49d8b1ae13a35c55855a8e46c9397222c30c9b10510551d3710554c35cae8829432e42baa389916a254c31222cc64835d1b2fc4d84e8992b248499ae26c8af82d4ad9b22e4bf18e53c504af1c227d550a118e0b25f9270c74e4bd8aa8aa1565c8529a21ec31c9b192384e3)
(br 146
(k 8 26 0xbf08d2e45d8c92d2274b8abe17696977296136a69332b222a4fa6e524919310aca2a52c5753d2625248e965266978a705c53354ca785d84e99229c9e8c19b29b81e4bda6e4f44089ba4626e9788f2ba4686ca9a2aaa58998bb52416630d370b252caa8d711e20cae9491428a847956a884d8bf1ae29cad9312a2c48638b30992e462c54cd90f652d5f17b1a29b95b1332bc4f83195f26629ca797ea18cf06d8bb50cc78a18c9176166a7a6e26c4f589143474cf8cf38c27c23c6babe2b25acbd97e64457d651c62bc38ccf13319ea4871a5a2aaa18999312ba564a492d1165ac6d9c50ea2ec678e315650c4dd5153c5cca197d2be8e84d95128697a4e2e227c6781a2288634dcbf13749c6394d2a619e5a8ab0a11725ac4f9532ec53c7193725a654324cf33e1fca704fa6e438558a9992ab93d15b1c68e85a8c726e2e5430bf0ab906a187315631c5a87b2fa33ca5abe0c71725f8bb26c3445f8b923d0b)
(br 152
(k 7 19 0x2cc8d0669c623d271262ec538aaa161ae2ecaa93953c2ad8912733e324529890af27235caa89b53d830ab1722445285c8ab594bb9572d65f86685fa4e3450566cad8b527a714db9a731a5745990b1b235c5f8bb272a183195d28e2728286ca4e3252f0c714738c1c87116a6786687525a1f4288d10d12d4575431af29424ca194f4bc3348120a33d71)
(br 155
(k 9 24 0x10b2a2da89387153cb33642ec8128e194619731a22424d84f93a2425348f0511b29e8939c627a5783393913d554648911ae2ed1b42c8d8bb16a35c4f9592965a4a193924e5d4264e313d1c6908651565f82bd212722fc8d89189197e46c4797d2a6194acaa250ccf94e1271272ed4d2ea2e413ea688f2cc534d714d38c578bf28629d3308f13e2cc2ccc91a235c13e5297e286578aab6a19a2ecb509119253c6b93d1364a85d8c917e42ca712730d2d13d2a22ea9c8c94bc2fc63d1b0af254af94f13e27a324ba8ab4844f53303a93e4e4a789b1863842ea5a1ae25a64b0a15f554d9155192634c18aaab62bc5593918635ca89331b2615270954bc0ea6488591a11e6191b25e1769e8aa90e246c294e172344655b42826c82945097619a6caa219ab894b0bf55c51c93957292998908cd564296aa9472364e8a095956c2ec6189b5342ecada7a1762bcba8b326631c5fa721422e470870a36718d141431c598d712f30c5d8bf0910750b24686192a15e2fc990af21c1b5953241fc618bf524284810579929686691e2f6334d916a0e64bc46cc92664e42652d0cd23c2ecb50bb35d5f08d2a24f8649a20d61cc5381f1662ec438aa9b20fe5a9570bf31c5088f1a28589c8c70d112f30cc925a18e9e823caf57c3e8b507f2ec57cd70d70af68c47a9e12a68d6908f05a93657aaa0594b49f38515)
(k 8 21 0x1661d42ecd90f2204538911c26bcaf216594b395d16669cc710b28e4f85999229e5c8992ae29eb887f0992fc2e2a79591b66fc4c9551429c85f8a50f621c8587313e55c2ab2a0bf53d0509794f28e5d98e4545d8cf2962ac2fd1b1a229ea388dab615146ce34e40a12ed2f3161ccab96711e2bca793950c4cca78d91022745c89510e2944d94328e418d715f29e294d494b31e4ccba98d17e29e67a4214f14731d4327222c558a19c612a688b318d62c6ba5a17e53d0b14b0931af59d9914226663899afa38414a578b3a967182ece354431d1514f17eab852ce333c52c5f95730e8d8a195f19ea3857d572b251cbd84d8c753c7085ca869784bcd11862d48d9472ad1d14717b2964845f95128229e53a8659c59d1b1862be38d5712d4e4beaaa9e923)))))
(br 141
(br 103
(k 8 28 0xa995b1745290d28248ca593b2ee57c57d3b272bf89913a0bc5e8a8a1a5049094d0e311319c4713d12c62486a32a385e46b24428e2f53d10e294a093b21648c9094d11317a504d193b49c4550d232242af91e1050534bc25a7252cbb9232beb981c4bca725f89c8869c2a482853949451c51c4712224cb992325e504a59772be8e8b8897a9a9884749897e4f5571572965344791924a5249891362c24a2169892723a434bf0a12a41226895e1d4c90a924a5d8384c491d2a25cca595314755d3d232614548c4976282388a38fa2da908baa4628e868919474e4504899192fc4749cafe2828a8aba4a324505312ee6b85489899225e828bd24a42ca7)
(br 95
(k 8 25 0xa08fe264af94307e24a57c15e57d834dca1931131342938b89371922d49d56c4f56711d29c4c4e59c604c49b27ab3ab62be93893a0a5049b8bb42c4f4931564ec2928e90b2d64f442ca592120a2f45495127a20aa19134ec55a76454b394b10d544a48a1a3a67cb995b1361769c98b2262a2908a4a4eaf8b5864a769888a93b50452c4753d63c2ea4349ca822744487194a4945390b27a276102af98f414324d716a9b844d3924c2717f11309c8293b2924744c85da7a1929b9732ae192b38ab11324c2eca54bc2ce5c4c931614155d6b2e635cb68bb24a4e459d5f126276a198f29256c57d0b13b0c942d271251b242c71a3a2825452f1432aa132978bb27617ad08b5a4a4e4498d74f45ac55d252e2454858bcabe38c5c51922625e498a09ae4e5056bc132a889b97a2a4b689baaa2aa2724c8a92da5ac85a822aea4885a961929792714a2ec20d3b13b47523)
(k 9 28 0xaf85d9b24346733659c6b93d30c1f4e10c32d4664a90673440ae5d98b0da2642c97a1ae1368aa3a2aa1ae8c9252822e4c909b42c9893d26c5e95335e17a2994d23a2245a8b913244c4e86b2823454305d9ae42c830a09b25584950b17635c9894d119414a087736c28e9e88295f4e44f4d91920e2909251151923451d17f4342ed4d0bb5046d8ab2164c58f24624c1020eaa397a2a45287f0c73445c94916a0911a23398633418666d473642945491502f0671fcc35540ce364c32e642c19d5b2ce48c668ae26e27aa391321621cb893a156418828e135c63c9303a9392f4df8b5126a188595f36c8f051cbd0fa2e4828fe62cbb886a3a2d426e3f8e661c2f46485726eab8a39b62a69883f90530c4e53b29c3244a82f470a2a4f45285d9b214ecd8b895205d2ec8109b2a264a6e22a3850d0c95945b46195109666cc4a8e24c59c9c89117a2745298b1473644c86395257c6494d44c365271514752f070a3a21c8294d2824eca385fd0531c9893717613c2d4cd38c27657c9894927a8a91d2820c923a525514bc4c5770db5b4474d703449797f1428a93b0bd25ebe8955443255f112294295052da5353703b1063243190d0d7aa28c97f122484454b689b2e25446712135d470cd1a22946389d1ae3e84f54726e3254309114e324a19262462ea4e4869362d4b293b20a51c528951124848e94d29266c499431ae709271392ca554ad94d08e1fc4d94b16a1b6a1951075132274c6951172938a190e0ea2348a96d2323843e95512648492931121504438aab3e28eb889da0a4dccd38caf)))
(br 146
(br 130
(k 8 30 0x544910d112caa98e2ec97aa6122989210921841847d0e311e3c8711593641f49f19a13e448ac8489c68e89389eab2cc827c9d1210e468a6e0d12457d03911433d391ae09e2bc478ab2842846c8ea0a24c8558bf1862ec9b89f0bb2f430c67a722fa6b8ba1562f4b907d0ea184488cd09f49ca196b25e26c5381d98121c9895927a344a88cf2e20bb2fc9e91a1a2364b304f9762ae32e4489127a524bf04897e9787f2742cc4694209b2fc5c93211e33c3697a17a2fc334b91568e85d8cf13a29c4c8ab97e2ccd7204071244bf0fe19c248510ea1643c84898e5544d93d05d8915c43c9912aa164890b94842ec409b209a4c4478489c61d42c93d21660448447943364244cf2ea3081ac719766683a89130c5548b09f2f4464a890b344274af0890813444f57d1562e51d1512642fa1c6ae92230c4c89b1722f53929419a858671564ccb893d2725f4688c71862ecaf92733235cdb)
(br 142
(k 7 20 0x29e5f4cc8b317624463829cd14bc5789f3022fc28468a1a1324344cc91216c886690d5c45c4538d133c3f89f25e5e8cd10e534b88c319257cac8bf2722bc67886976a88a193d2fa6b853d5b28624e6d8a1b6617ecd8b4a165f4b594b14b15e9d893b1e718bc85f9514346397d316284ab)
(k 9 29 0xd922aab9432ea5ac4f9c617e558bc93322a4f44faf619238dd11271a233c5daca15ebb8718af70c5391308d286af83893222a5e8bc8c62ca0e3594d69c517a18c9ca866a4559492f6534aaa9e15b50d67052aca5c87192727a45449ccf14ea98a698327a455370a518119238c9c8a726246893a423457d0bf1561d4aa9371121650971c4c38b4a9e71a8618cc1864a2a2862fcbd0e35341c44714f22a33c5514f5f45397b0ab4cd71139176184ad8b91126346d875115324ba9793422b240833caf28638c4b88129e2ec619b517e2cc5a4ac8752722cd571561795645999d5f429cb38bb16650cbd5c413240b021c6325370bd364a493d0832e25a4938db3424f46ca9a2b22f464a428c85345ea66242136a88412e22845e8a9a2a4cc5f9492ec5384693211a2eccf1b62e2564684b8abe2ecb288ab124b4a69212620bd936b898917a534b28d154457d331332e42fccf1511722fc5990d49cc90a14f52f0d12e22ec29e1444489914a5244dd33312b88cdaca26eac8d90bf2e45550d5449d84d84d976a686bd3313655ccf8bb13727c4dcbf1b2534a4899a7623d1913b0a7166be93925a4c48692f11a2fca599e918344b308a9992fc4d85c4b317e1944d84f2aa204912a61fc919322ec554a11b62be2b21765fa765343f838cbf27c2fccf1551444c8ab294176204a5142264678ea17e538b88bb2d435aaa97213629c33d531562fc50c2fc5387f4dc5a9752422ac6dae219e6885f9724f4bd0bb17226c538b311e33c488d10e32fc345716344ec27ce31714b413b27d713424c4be9534dc508ac8fe19e918b889f5444dd8b0a717e9985f8e308327d4303b8ea5ac5e8c29722ec2cd590e31023345c97e17254d4353c4dc0d65fae22842fc8357c17e29eb8a6e55cbe8c725a38c5945fa864d9928584d86c9194dc5d9892724b4d7)))
(br 156
(br 113
(k 8 27 0x29cc917eab8db11e9d8cfa9a5b457854aaa33ec385fafe1fc4d8ada4e2aeae95929213b5754327a14a59ca193111e132579130fe26ca5a1a1712625048aa764345c8c90cf1528989b13e9688a9272864cc98a9e29e9b870849ca531c538471522ec8689b0aa172648184a523c2bc4c87712626c3a89f2664c49b96aa386794f2662cc9b8551121fca8824ca52fc5c89b28636c5da0a0aa27652ca189395e2fca394a1265a88c93e2a214aa18a12da0e41f87553c3249b0d1524708938a12a250c3a86517e9e88ca0a4551d)
(k 9 28 0x535232ec15d051325d4aa87b0bf4cc3597f29e27c4592d15e2ea8c94b0e624c8e85d89897e26c5989894e23a5e82286d17a29cc900eabaa082ed411a22448909194a13282a6e5c82f4a70932462d44d92f25a49cb923c17e9b94714223cab1a744c24e464a789f2ec1d5130bf2fa8e98e23a3245445a8db2ce30c538d71361fc5f92f2ec49d5508f24c89a1a09d9664f4c72a614a414a151c9796d083344564bd1323241ac732822a42acb50bd53c51d4b0bea9e9d8ba88caa6b3841847956d38529332cc1ac7b44c4151d09da5a1a253d2712747423d2f232868be94e11e6b84c97e2769199e1511c28995511346433d6715225e68889ab636c56ca71ae2ec5f8b311929e6494901254b0d659caf8bd1a2186bd9922ac23cd097111a0f664a8e156dd8538a8a5ed58b3ab62b630d4105e94e8283f9ae22415c6b9761765fa6e20a3286788c9312e257c4694120a12caa8c354cac8c90ce2ec5995b2929d91d073186324598d71425f4b594b1b62ec2f4bf0bf5544644927627c679490ca918898498831661dcaa89f3846d9231361668c91d0bf4144646d95b13e1dc4d8c317e648249761c23a9490510ea284b6a621523845d8c91322fcbd1311920c250849132464688a913e2fc449054dcc71711a24c4b597931e2fc599512da6245d84c96a1c42f4a91122840944c87f14e2e2468bd3023444c4a132453c9312d13657c684a156435cdb43515))
(br 161
(br 76
(k 7 23 0x29214a8e91907315e4f8bf2aa4cc3fa6e62cad88729e23a2d835a9618e1d89b38c6bc931271c62bc5a8a529624ca0a1a266af84f51d4bc49cdb07094e2052d0c71ae49c9ba261723346387191327c868c90bf2942047f1714bca58719b61725a93a2a22be969570c94dc2d5711062aeaa94713a6641fd5314f4cd0b)
(br 166
(k 7 31 0x5d14a27a9e27c6692d2966342cd7902f26c398650bb274af88f1522d44f55b10d224a88ad84d976a985d9b62be9989304f98e8586c92f4dc2ec7f0c71374ccaf14735c48415e63a3a51cdf8a52fe4c46c86712223a29e909761474850d1212a43349391e4dc0a531ca489b2bc709bf0f63645989d9768c859893a3a51c6d8a934404f25d1d26e5a8d78d110e24c7f0a7966649c60934cd13)
(k 9 26 0xd90d915b324951a238453886aca4c429d2d0caa42858595272a2284b90b94144b45f8d927c414d716a282414b295916554496a3a2ae2a2938abb16aa8439551924644f88f0b92fc1728e95e1929085ca0a4c4e3141232053a1a50452a42648671ae2d4829792ca56c1b286a3a171484af887282294338d718e4dc5f91923a62d2d11d4cc3853d24e0a11d42588e96629c548b517e324e308c97e27a31d1d21a172a3853aa620a9883a89f2be4dd2d09dafe28e9e93321a4786d8c92bc93827cbf082234989511724844745a9c2284338529a20a62e4509271366bc3f94f10e29c709927189b93127a9785c9ae24aea17555423d471474bc325331121fc5789312227c6b8868f689afe53c2950d0c65b49990508f4dc3f85a9552fc38c9312142c2a252a3223ab28d90c715e4389097a24e14e9d88c90d28e9b863a4232a5a8bd5d428e86a5e2ca24282a621c62f45fa7a13b38c649652822fc978baa1a4f42fd0b10e69c9b9310a72f52d0d119a27c8688307529c6c8a38a72f46b8c904f2425d8668af1fc434294e32f22d44990b2fc3649893d18e9785fa0ac485f8969474f49793721a2bc6babe21a898ba0a226e1a29695f155484a511924c295131ae2326486d8e315e1fc978934344643f88f26e38c35e969212bc5f95f12142c8992f1b2b886487513e2d49d8c62aa4b4ad88f2e25944985da3238c6b8af1b244c8709d8d12e2a782897e1fc21caf0ea3649993d31618c9795f0cd1ae2fc2946b2e6434448971b2276a38911921e4b910d24d1d0a52261c621d1d234232b88932ca36c5793d0ea1b28e8d119a5549892f0d949c89857a8e1c6a98d741471)))
(k 8 26 0x828508751a22a4b3a6e4c44e82ca1a6251509ba2a488db17d4cc6ca8e2625054d29226e90830c57a8e36c67a461224846c933292544499593626742c8a929c294b317e0b3936988599c26dc3f82b97e0fe384aea6e14a388a6a922a433d2d2be36c9997612611a4e8a71b2284a68cf123266a49912642ba8994d29228ebd8db27662c598bf49c53d4118d55cac9532be5e4b694b0fe234508a79414c51524e2ea6c8b2a9a2ca52898aa21752fa2ec688d90a2a890d1714b45f57905eafa5c53119d2744ed1314a564a6a6e2e4675210a726e4b45786b19e34429c174af13153c6789d041264388c31428a824d0d48426ca524e1155ad1351c4b53332453419ea78bf316c485d1565d419c8f0bb59c2cd2d2a63125393706744c4ca7a22a29c388ab13d13d55c5d923192264d09692fca59711c24842ec538c997e5c5590ab5442ed4d13d19e2d48a94b2a229c5c9664b51d))))))
(br 76
(br 136
(k 9 26 0x639c247433533142638bf454454b507536c2cd6309b30c31c830e113338c8d99e17e38c8daa214346d551ae1662e4a74f429e63a4e19a6488e857a364589392214e0a516a8ea7a48c469b212d31c598ab0c72fc3348b0bf4fc2fd4f0d74cc4f4830ce324489231b249d0b13e17e17e5986b1150e33346495e192538579ae15e15e539862aa0e31c4a50da4885f916091095104615552cc254ab1024f4538a536438c358a711635c35ccd13e2fc32891524454aa8ab07524427a6c9ae1ae618a49424e4b5071a0a554528b515630cb94dc31c42d431b230c6b85ca5e3249716520a36c414cd1562d44f87d19e13e598bf0b315f24470a2a0c72444f8d958c31c6c8c328e27c6d8e355425aa190613338cc913d6449d15f09d2fc5c89799e1b6858a8a7a20c2fc3a89393a172719050db106415331154bc8e8ab12f33c9e98e2862fca70cf07f19e49c4793717e30c4d96a6b88e85d46d42c528791165c4308af18617e5a8c71533246784dcb914a2ac2e4a70c22bcc193d38c324b887d45409f57420d7138c5588b2ce23c618812e61c49e877274cd0638ac9021568e9551c45295d12229c31c410bf30c649b2928ae89d071a66b897f26e4b44dd391361c663882a8615eaa89994324a57cb1a7a1c65549ea8e1564cca38910ce325730ab0ab2cce106d13a5a8574cf35c0e25989d0b52acb88a536513)
(br 141
(k 9 28 0x8b1c6828890d62828a8931232746793d0a9474bf28e13a6184909b2041b47512e20a5089197215e4e4a69252a248c4b9470ea18c358730f630c5c90535c33c4e4a384527a534af10219e6b8b914a50c5091d2f45042450b11333c4d92713949449d9110b3228e87189350c24e5f8af27638c9784799e9e86186b99e50c750af99e2f4a12d42c644c1ad490f252c4396a27a6192325e2acb390d2324dc4a8890fa26ca19c222a2f4aa94d23a2aca18d727a2047094712e24c8311909122a42c978932a4a387512e33c2a49b12a13742cd724a30c508b93244f420c8e8911124e47f13751c2c83a8fa30c2fd1321a27a498ab12510e28e8993b26e07f20c5f1862ad150931564542f9420ea4dc5fd3d126a185589e1395043a8a11225a48e8e124e50caf191147384164a50b547423c7507f3242249d1061925c89391726ea08a109b09d51ca196b14a5789c8bf24ce3115226978938a3a7a48c9288725e5ccc5891192474a490b0f66798e20a1ae19e648a5544cf8a914217ea289ea3a55cb190b102538604a389d11242c928a50bf2a4c70f21cc458ab0e34741cd8d14127a1d4678792d42d4d70678512160744990522a2545f87d112a088d1520ea8c86492527a2ac710b235c6d14e1924749e8b524e224a111d6442ea6387196a4646489d22613a548c3156708a390b0a7324678e322aa8863848cc72fc5c90666848cd717e5c43a8e330213ca886718e17e6784995620c488c913a1421f47194329420c6b89119e284278c929cd9)
(br 146
(k 9 27 0x1b22fc639952a626c8115e2e4678aaaca5f49f18135c415270a120c2d49109f1592fc3909db02434a505d0a135cbd02fd0b565230bd027cd915e2cc618bd0c250afe554d49732ca2749e8e35349784082ccc717a49cd918622c4b8ab1452d431ccd2b6136be8d7172434364e30c317233c710bd29c244af4745f4cd98d29a17a4ed893242be509154e42444ea3213e1562f49109d2946b85e99229c42c6b31a24650caf0b547420cdb11d14a66838d1d2243a85f8bd0cd1ac4b8db1845654d0cf0c72745f8cd23a23a4087507530c2bcc910b13a8a8e2266112638e319a434a294344c624af9332922248e8cf4bd71040985334678a12ba57c48971316274a282e87514a5746789f3649194d1ae1aea992f06c9866488292e0450ca6c93727a25c478611424cc6d8812f43247189d17a5148c8a711a5981fd1d15e284448752e22944e9392920e2a194d22636c9b8cf2a686857a2a0d71929b98b28a23ca489713333c224bd1b60be5395322a4f50b1232ba4dca294921a1946189714a20429cbd2e551)
(k 9 37 0x20ace868a0a6e29c3894f172284938cf28653449c6189b1b624ca296725a48c648385134544553709d50c384a751c312a08cf286534ac8a16c40b5434ae8bd2b229d1513a5fca794d17250c6c8cf2446244d8a711a1c44994f36a57cac9450e133ca18891b25357114712250c448bf31a29c3aa6619251c324d90eaa88a38a28cf435490388b94f4b28a10ea51c8a99d1922441226c8e115e2e4648cd29d1d0b19225445453d2922841754110d5c4918db6442325f851d1323220ccf0a996a9e8618ea1862cc5f891232498a99120d66b8678932b6648999725988f3121acac94b1262ac9f94d2ba51ca989f2aa53c2a4cf21a2829394923a1d49e85a9c22244d8a1172719510a921a2244d8d70b32f45c4398b3324434a11272d4aa882a921429e86493d1c65c8679c25782fc2d9050f65743a95138ca3883226434448e11424b45e89b1aea182bc708c2a96545150bd224ac8bf14a1c64f85b0e3246598509562e46ba6e165106b38752ee45caf98524e2443d8ab1b6226b992f12f4f4384a10db2b6a78998b313e4bca791727649d0508ca2a2ccbf06db525c4da93d15626c48875142a3868d331734bc4f93b29e2e44692767426c9eaaa232474b28bf22aa488a88aa26868b98a10e6224978b31561ec3aa6e50c0bf15ea094710627d191722323e8b32866445cd5517153c51c9b11945ca48a1143384ae84549b4dc50c7513b17e1d5272b21722943687122a448c8a1a20a8e899850a2e36c8ea7a7198e11933c8e8ab1ae2fc329052aa2caa2854a1a44c49d372464588c89121a32467854a2a55c26d450c33842a4e30e116c5594e9c90b))))
(br 71
(br 136
(k 9 31 0x13751c9c8a117225c5292710650c30c172a19371022846198e2864e97b25a44c4098e52cad8578b511a2e4c49591866891b5549983c8d10af285394f453c8aa6222a5588b09d15e6d81a29b8c311a8aae254427a4c4499330ce6384f4c75fccf94f2b622c55863a8e36d0b13322a27a5c85aa165f810e384b515630c469a2164a889129c57c31c969332a29e9312166785997d11a36c998ab1422e42a68594f26636cc71865446793d49453c9692f14726263ca092324e22c4ba164e4ad8a72a24544189e87f15f44ca899e30c454538a52a29bac609b17e122344a58d6578790a619c4a8a10fa1a24685990218e4b8db19e22c538ab38c1225f817e4d89531c4e9132d43b8b308333c538ab1165447193e0af2e48588b12e24e678679866b8678679ae51c9b88b16a204938c317e2264949f1471b62fc408c34cc57c4fa2a22a4d8579c628eb88538af1067099a0b52ac338458559364f89d186156488a194e38c0fa5c8a720c27450d332cc1fc418e312a22c6684596a2cc4894a1562cc5f8c326638c929a226e53ca694128e4f44a91522e44c979311c61ec5991b18614c2e53331cd9)
(br 141
(k 9 30 0x5c94d15f172284a490551cd912e2825a8e117a36c2469b93142c42ca906da8e8a8a70a727a41819c8aa2655882824d3d312524bc90d2864845289d2aa415471472d428e4e89217551d6507117a38444ae217ace85aa9a578638e11b255c8b9630af2d42bd8f0ce718528718e2364688af2fc6242d46d14e6785c8c322a284688bf20a2bd251411674ecae870a8a17e978a70bf97d4548595f2923445c8bf13a5745397129a9b85e8d9434a1853867abe38c5794310617e8695d29418e33ca54c42945e94d48c2fc5aa4a16a2bca689b17257c29487554174554710fe4c4978b90b942cdb0c71c62d4618751a233c538a5172544b885e9b2409221acaf15644c9d94711a36c218a91373442d4bf08997a2fd411c617e30c730e324ca684894a22c38c2d448a266781a25797a2a4a70910bf28e57a0a16a17e71a4e0a72f4830a113c38c2f45295e19e508ce15b2fc2851510650c4d94d06797a5a8a70bd3447084898624c27a8a14a2d49e9720b538451d5f24e46456ca917e20c3849329a50c528678a515e2fca196d1c22d49392538c688b931d3906d067a2e534e12a2454b89650a4b36a38a712a0bd2d491246234a082f4cf14e234369520e66d84d8db2fc29c83172122384a08610ea54c448491422e4909550e2494a695e1c24e86799a2164542bc9b0bd364618e1414d7)
(k 9 26 0x7f14a06397a48a1620c31c6d88b55426ca895e28642ca727a0d12d45795113e22c419c60cf5c49717118e26c3395116636c418bf15e4842cc9f27a4e84549ea7227c8d05e98e2749095112e29c5793d2e453438c911a427c24571246234419022b218e156544bd16659cb2afe4f4898c317e634d9026cd92f46797117e20c6d8af14e274d70c30624c3166544d91c60c72444589742c364a7554468ab05f98e4f8578ba4f45c4cf1712f424e48a7219e30cd70d714e6da0a0ab136534a183395e36ca490d51c5f93126e1631a227459b12296244af2be8a95114d28657c8b915226174388a3b122cc5f9633645c5b10db15e1aca482f4a486b25a564a18bf2765445d1c221c5297113a4889329ace8578bd13a33c548d927a564b88e129c2d5250455472be898a729250c9393d4cccf16a1d4a895f24e6accd95311320a1fcab17a22a6385597e17e9d94b0b526c2f48b9b617e33c52a621b65383f8892822d4708a51721664885994e49caf09ea8e6841fd4129a414af9511722fc598a52b29b8a6a9209351c67a4616a2a4938c729a5e50d4e52f0d729a20c5a8811a21d434547172454b1941152384cd)))
(br 136
(br 56
(br 137
(k 7 21 0xe320a36c618b30b924c408d10d15b42692d09c99e2d2a39051ae3244687f49c2bd3d10550c2bc9b0e3254236678c70c35c4b18732744589e9271225a83aaaa20a554489311553242e8b51ae6c8458af2a22c6a68a119e6144a8d920a30c5f9251ae2d4cd)
(br 146
(k 8 23 0x489512346329a21cc90c91649e8ab0592841fc811512e4205890b91366c8b50da2a24e82ecd6aa2534c49714842ec648b90bb5c43a82c9b217e4e855c9b2a653c57865484b58998f6242a68bfa7a27a9694b17114247464a5eaf8d389b15e0b94849f99119a5649789b17e5d8910a519238d711334145086c8912741c68ea7aa185a871a3a68838d5133c4845a95929a1e4669371a21725285d9c61a24688b0a7a6e54ca10bb31c16a509651a24e85d9055546643692213e64a4e13e2e42eca111619448873087664598ab0da274a58b509b19a1dca790217e6785ca420a52ec5589d18e33c5fa7a24e71827cb917e33c668149362444dcab1924c4d90750b9474648ab3450b)
(k 9 28 0x53c28459ca553453d710a790e5f890afe242828d914f45c932ea4e48a8e326633c5593f23a2bc45841abe15ea885091a0c72e4459650ca4545a9b60aa2d4bf09c93331c6d0bb30c4842fa90aaa0da9793a0bb38c950b508596a1fc7510222c4b47192a2342d4bf0af11a2c8831552da5948a85917e38c968830e64cc9d34458c62d1d09b4fc20c4f0af46c38d330bb17c2bccf0a11dc9786897e6688a89509b2d43388313a6ca7a35c2d4ba84aaaa2ea2d4468490f2244579721b48283a99a12a6c84aaca10529419e488eab88638e30fe2bc6b85597e625154c452c9789899a5d45f95108a1360ea71a5a2cacc98517f4743357d153554262334979768d85d9862bc368b91a26485a82e45787926c4888a96613e719212e21424e84f902638a18598af554d10c758c12a24250c8d31c3e88125e16c2784a8fe2449995122a1dd470a89665345c85797e648509161563245f99a09b334d718612206313e6492a2ac3a94d34a2849e84a8c92824542892d33430c9d07527a5a8244592e4554b69172be142c2a4216d1364894d286274ac92119ab884553d16a50c27d55204bb0469760ea2ec9785d2543248a90e664329591152d4254c30b213e5588109b4841d4d10b527427d051212a22424e9721762d53d36537)))
(k 9 27 0x56c6d87715e1542f89f30a2d4bb0c92864d8a1a4e2442353312f30d3705d8579369b84f2865944f88a9066386383249b2be22d3709e6882bd371ae624275431471764c42753712e2543491509d184c709b1e44dc810bb54412f2e48d12e1cc409892ca50c5a94e1ae1429b89e9e8294578cd2b61cc3289529627a618649a22f663819d732b227c9b4dc4dd4338425c13650a6e26e3246694e22a3984f49b3442e44589113e30c9d1374cc454c71fc26c6387f24c33445897122284ad8d729e13727ca786894e35cb5057ccd10e3243f8d74dc1f84f2ec4189b96685842c3e93629c61863922274508538c32ec31cb309f70c419560b52746489f19a898a18a717635c2788b13e44c44cab19213e5990b3641762d49e9721ae3f8b315629c7099e156344aa8a711a33429cbb18614e648d713109e99e8989eada13e4d84d93a11a5993311d1ae48ca70752ca48ca4aa224a6150b07509b494c92e429e4d9230c61fc9890b31c2ec6388993a708858cd1153242acb92a24cc5fcc314b2a2978708b319231d4f09ea9e334af86b1ae29c5787f08d4bcbb0508fe2d46690b345375f40ad98d2e4b495e55c5594e322226979b219a8a88a9922fe5a84f53738444ccf09730a9388a98e2a2384a196930e58c1fccf2ee49c49d7325e20cbb0d718e2ec9b89309e20c3ba160532bca885ca16594a395b28636c498d910633d5f46c11a648650d61923f90b0ee26c29e5d88b93713a2ec7f12625c9388e8d90ce06c149410d645c4e93619a5597204eae66492a0c93649108d19250cb395512e26c4a891384364d109b28e2044b88313a29e5d89321613728645c999722949f0b92442986114f344b38e10ee638318c926242c5c93d11a19c3992711719a4f4a394f5fc4989b12e3444e94215731c47427a8622c18e49d4f12a5d8639751761b48eafe5986390b33ce3))
(k 9 34 0x9e8d928e334362289171261cc669861863384e8ee272b989705ea2a54841426cab19a21c384751471ac4ea2a2e45298e0bd152435151b24c45088b126ad8aa9c60b39363fa8636c364d708bad65c4558a50db5946492525e0beaf9760db50c8302e9392465444e8ab1863f89c97625e648a194a20c2fab39471ae50c8b9771c648c9d8c910e8e8a3a320978a221c91937076176b689d1fc5a89223a35ca888ea864642863f9191564149d85f10e2d4d90ea2746688355cdb89eb0e0a9136bf8cd16a22c6b8e32ca56c4e8a523a21c9db3e23a9294e0bb57c2ad131133449e95b1c627a422e4ad83d1863346489703b2945086d18e2d44149115667c438539211224685d919274388a905d54723a554448715fc5288d33e2a45589118e4183fa2e176c784693d4bc0cea38a397a4d859c8338429c29c7f1121421fc9b13719221c9113a1363886690628e56caa96d31c4e44dc712aa624ba9652765adb309b2d49286db1e8a8cf9932d663cbb87f1766cc9304e9922e4544bd152124928a5242534b68b52868984e53d0ca44c368c716a26c44a4e066a6e4bc5da2a1228984da8e226448db13a294499af286af95e0bb0e1284548d114a3243889113a1ac6c98f1565347f1c6334438c79470ea1c4988530b2244238438be2be648ab1b62ecc70ee20c4b84f12685853853a3a45c979270c931c3396b0a944c9c8bd15e20a558648bd2043368998620a30c989220af28e2e8d90ee55c439190af29c5c89d10244c2d4971926b8408912325dcbf92128e5d867d2724221cbb8d90ca17cb193b192494ab92f2be11c638c328e4348c8579123445c86b0ee2a4488960be18e238bb16a474bb8a722e384ab95f24ccf)))))))))
(br 131
(br 93
(br 109
(br 141
(br 159
(k 8 20 0x5cd5116e5b48c95f28618650c508a6a422dd29121252a093907f10e22c2a43594110cb50c198621c3f8ab1514645491722a2d4d9b3e0a9186c198b1166cc8c95f43ccf9151aa6f45b9b73162d487b06514b29bb0d612d4703e96e2d28c8bf1523066bc6185343c5cd5f3662d53b0b713b0a14846689d93a29c5292e2a4339390a92d429c8b09643c17cc18fe718719413166ccc18d714d2a48b93923211a388c3286474910aa9521155ccb38b9b163f91915f71c61894a7a6cc1d462c5f2cea188d24c234438b909090635c8910f3242545f18215617c64ad20b720ca10d7186488671251524849489d0964f45087d16e5a861833aa24f48b1262a22a41c4b528a2829096727a5b48b854a5211c8c97e116718a88952d6244af8ab11f5044a450891282a6855a3271c8b8831fc73)
(k 9 32 0x2860d7152504a695d4a4b289490e16a9c977126b787318617d732da5a4bc96f2ce5dc61873122524c38672ba5949cabe2ba51cb3a760afa42aa94d23a464a48890e62443253b2ca2aa4ed3913c30cb98932de2423fb3e15f51d251c60bf03e25d3b08919c3f93907f3245e91d4543623f8c28734853d029c3f97eb198b1c65dccf93b1472be278930e630daf08a97e8684344a93b29229d632860fea389d2ee284c394548c252a194924a4e4a309195118623430cb71194ed471735244a4aa98357d0f087a7a57cbb9412e617eb196b63c2a45288d1225dc5184b17a64c2925fa7638c6185aac60bca929dabebf838854a82152276aeb0e2be9494709367c514670ab1525a85753b2da57d0f09da1e5b8af85455f504c78c92ca4644694933643487891272b78a193d30e5fc1f8bb8e62345e87538e4e450d2910e38ce59a714366cb794936667c51cd71fc50c5ccaea762a45b93d2420a6878a0b164a42be286a3aba614868e334e3f8afa925184353b2922a49093d2da5bc3f89dabeb58c396f21e51c3face8f857c498fe67c9d98f1225247196f13b4f517))
(br 145
(k 8 23 0x2856f5342f9431632dea38b79865dcd392d5ec518732b2504a296725e2f65ea3e3265bc6305392d5bc3985734e28c238d70be5454f08fade2748703fade28c3398737e5ec4eb0628661d170b72a250cb78a70fe948514bd90e1dc538bb8fe718a38e31451c6a787f30ecf88f8871825145a89d0c3a3e538b71425041fa7607b4bc5451f63c544495293062a4b389119f14a9d8388a92d467d1725e5f8a69431c64344ed450e363c9087f14653c4a43b27c1a4c389528a21c5c8912223042f8a911f28e9c997292252b68a3a4229eb789cace35c35c4848689f624b38911c61dcb29112f69687f1bb4bd0f)
(br 157
(k 8 29 0x14558cc893d29e2fc8f9850e616c4e9491720924689113e2a4c10474b725229d3f38ca182dc496044bc9f96a23ad088e94911a464b498513f51494aa22ce5186253f45c1466088b044aa24e89514a2f4124ab11f23429aa88493625c8aa92f5f42d25f51916e25581041a2a3545295218724a9497d302e184952968433e518a734e0ee8f84fa2a30616d3f129286339c338c4a43057d6442fc1c5511865344f8b9322254b511d17a5341f4d528630c528a70c22d5450a928a151474a691f354d08a32457b04a86734a61ca68c92c65157b17e494be92d11f6444f8bd94529e3545ba324bc4ba1a0bd1249c89d0e22a41c4250711742dd0d0b749409ebd94645c1c62798215228c8b94324ac188f8e3244a107110623a1aa9496e57c5c92d1292a49e92f2922e628c9ca321555457d09d17228cc10aaa52232869861865454543c55458ccface4348f89ca3265c4fd5f0e350d41)
(k 9 36 0x1020ee20c3045f2dc4747f28213d1aa454aaa525482a47f12e8b88e91a444a888705aa5e4b453cd79c512957c4a5451454f4754e312916a5ac71951555210af8a917230468c7f25a5952914a2f4a89196141fd391850e312e9095127a30cd184747435c86b6e222cb8ccaee12e53cc0ace2ce5f8af8ce2bea4814ea7a5238c53d412321269698b18634e5051f11d5ac29e94aca4e40fe9eac657418ca689516a1c43fa2229e08cb292d2726554705487f2ba6244b98b4846496523258c9c947222af846a9259c0a7484c32ba2440789312e524609670fe3552f151087484b397e2ca3545ccae95f514204970ce21c4989109485e4e85497e0a11fc438971865944a821ace5a9aeb78aa96931a5acdb9772ce65c3391928247497a2e16953cb18a93165cc714a4bc96f14e5b46b85a8908e2464b48a9534718c9292564468bd05ca9a444d512f254252b28ae574485551652aa6144a9191823551d17e242528595292b257c4a48ea7a5548b8e329aa28a28c92d2555511114e4644d89691694bcaf92d2453f063087204548a111f2a25386b0832225b8439c62d2534aa8f625a475cf0a914e8c95d05b89ea386bb6e0814fcbb8c12ba51cc59cf0f64f81c51f2320f6b482193e2d46714f0ce51853d472de65cb394d27eb98438a730c1ec338d716a2448887118253c6a8a34bc51c5382fa5e5bc4191f16a2944f8979465dc5bc8b9c63faf6a199f02f5451aa614af9592d24b44fcc1232172888c92aa4e4e195d2ee50447d8d0949514bcae91158c4bd4912f1722944f91928a30c8fa1a2221d4b19392444a453d6338c57ca309d2826bc24cb512247c5fa2e1860f62f9111630e317c9f12f28c4fc8317a0c64449111d35c4a4bf0bf45c2a45198212917c5f89c9ae2d4528a31c627c7f5ed4324ac390f))))
(br 134
(br 141
(k 7 21 0x192514509493224e459c43ccd17e45c5788b19e5b4548c947413b43cb78cf60c4593f53428c9c94928a5b44097a12a534c88911524ecd518f1aa5343f9170e21dc3189b2862dd41534a498d2a26141c4b514d554ae94303face22cc796b48ca296326e0c61d4d50d528248cbd1472ac5546a95d28abc8bf14d28e5dcb5a3e089504b694d16d464cf15149521)
(br 113
(k 7 20 0x5549495d24a524a294711a4e4a68a91b23224742d5292846a851923276a88bd89face514b7b3e11f27e9d8d627654426c45c950ba534409a11524894325225250850b2a4741e48d14f286534a30a112a6cab2276156a892d22e4a4b688b9361d46591933428ca18af0fe2dca894d2324749496b0d64e4ac84fc914ec91a8204a992614c49451462d467481152a18a1ac647c2c6a6a7e1929689f963192235290a092a234a88b507f4a4d524a2ad21)
(k 9 28 0x4fc25e518ba2524bc97097902324aa8a5147534a296e45c102978ce12a2f45192f47c1c4af27214224450cc488b942ac92f1592869494712a704bf9452c66c4aa8c38c8ab28f9812846050f19e2bc3648f922bd8529430a91424558928e25c454b759c1065b8c34fc354295892728c848840a325f85b95d24a644a49392326686786799a43c9f85ba3e12aac85297e46430a8f91d534564d50714dc4a5155453b0518b916a16a5f88929e2bd3b0c6ac62046a85d17e489691435946784aa3e0b18e25353b16a59d512da1fca389b0b52dc9084aadea089784b55908c922c888eaa225ca28b512d59ccf97313f30c4642dda14bc50c96a1e9d82e8bd1924749b87523e2aca395b0fe5a46794d5042dc929510fe6685ea425bd6b08b92a4bc93033d29119294acaa22546c91d19216e33ca129a1dc5352f15e09e968a93222f4294a69a117ea2833c2e6a684d9aa29d2f31e514aaa8e4dc554bf0cf5b41fd6b484354ac95115e2f49692212d61c668c3a5e53c31856c1f09e3349f04f20c13cd715925e2f835c4f0ee1cc2f88333c354bf1510b38bf5444f2425b4e791a0a313c4ec5189317a51c948cd14235d1f16753c4593717eb98a092f14228c9b0b39af51c5b4a88a3a524dccf12920cad8a2a3e3f88f833d7b04727ca30764dc1dd2f12f3542a4bf19d630c4a5e33c6a8710f228a4dd510cd59c968a8b2218f136979675041aa6783f9414a44897e0cd544af039a5e58c6194f08d29a579412a21365b44199e2a2658c099d4a4354bf4856f0b78a68a1aba4bc5ed4948440a8e554bc96516f604b6850a3e6c4c886aab6142488a1a8a25e524cf0b749450c534d55445349082087a35d291510c622c544713462b2bd8d525a2a53b43d23)))
(br 139
(k 9 35 0x4fc9b89d22a2d49494d17a6843c8cd5b4a4981091ace4493927e4f427c5f92332c22448d7b4845c86b071284a789e8ce14a569364bc6093b13d0468bd1aa9191612d272255632b65ec8a93d28a4bd671591922248a8af19e1925f92f3064f53b0b7a466584a860a7a46cc089f0f22aa909230d55b447c810fa312504b3a2a2d4e314915931aa09222aa2549e8e31925089e921294a908317eaf8918ad83aa4622d6d1422ceaf88d9964bc9309089b1928d8a50d6564b391f2f615e9192f2766189085a8e328a2543247322a2426a86a94a2425789117d3045653b2a4b2a66182182999412de4fcd789330653c9b88f89da82535231456842765051f26e28299b3a10248c99b022ce4d8124bf62c2664aa7a1aa1c47906aa6624d2f09527e664c589b26e48c579862de6684cd4115a35835533484204564c912d29a6a93928a192354a518b60c3253d0c13345ac6b38c29a71871b1624c9189b32c4ccd746419a4d8aa97e4cc26d3d09b48426cc315b624978cb27e57d1112308ca4248c488891366b54d2764e4b28c9189554c18b1ace2525f88c99a142484ac89347425d49121061244608154c1234224cd1592846c8469921aab48b506aa9a4e89b89bac6888c097730e53c9d92f2be5a53d13d050a3a48cc114a48545254192354a687f5ec9185fa364fc9c92f26eae84d86515a2949d8b3a3629e91937089464488d52f45644f58913d46c47d632524cc46c9315a23e919521a127a948909832da38cd512324c2349d8e30e2ac8ac94a266888aea82282648c491f0608aa948b514a59448949133504a28a49aaaa8464e3342142949371634ec244b916314a4fd1b0c12b44ed411a13551d20543)
(br 144
(br 141
(k 8 21 0x16e4dc5754716a365412a258ca685b9192f2284b498514a544a2a7a16d4dd2314d2a2998af9732c648d89095282a18ae95f1aa9285354128657c51cd54fc18c3e8a134a4cc1f4d516f50c9f92532443c9193f3025e4999491825a4534b49492545348799134e32c7198f2fe5dc8f96b574c286555d17a304b4925354a28c09892865e55f2dab3837a5053f57cb388d24604e912a0aa2324a1aaa16a1028fa8aaf94317a2dcbc98114358ca38c90499522f459d4d354b48a29475742055115d48c16aa696911a13c3195d1823a93313d08b51d554a42d6a8822d511894f45e5451ae30457d7d59c2247d32e58c57d372821aaa489b8955b4918246b79772da6056727a29a9f89fabe2cea293706358ca0a861924dc448d932e514b68a91514f4a19295551d)
(br 145
(k 9 28 0x2ce0fe4d8ae9512aa9b94117b2e6998bdb2619d4bcb70d56242c66aa3219e4bc99ada25e17a6a8a91c66144f9292aaa18a48af17b4bca18b94b45e421c679471fcaa8e325264d450999292bd7715504f5144f8951aa2bcc99332fc63c67b5615d2ce465472f21364cd4915d4dcc494123a15eb68b3ae6cf8a89ab3322745c8e32b2604bb97934a1114cd6d15567cb589b28a50c8ca9e29e5145154725e464515370b7284a0832ca154463ca398329a184cb9671332bc4d8a95541fca78ee3120fa8cad650c38c0f6325472bc3653717a56429a6aa52286c28c6a22204ae84a937136444871112745448894a0e65a85a9552fc294b907f28ea282bd4d14d51d3308d1166189b8ee28626c578d5266978b399ebdade13e718a31822a2a7a865dcc78771160ea13a32440a86a388916f5e43546516714353d851112d42de38c448c11465554369c3552f09f2e42e5490c91523048707111a26c608b725e6c97d07529a29aa7a5228e528bd12913e63d4514533d0f)
(k 9 28 0x11128257c2224a8b913d2ac8c88d4ccbe99d13d4a45495d0558a917299967252a6850a8a13a16a94b121562549b97a2225042dd331561fc5498216a534cb040af628aaf89b9294cca68a9196aa825a888d92a24f41374cd83504ae9890c95345055f10e2345e91d2549484aa8a194658a0956266548b918c27ebd84ea32544b38b92aa324a6a4a094a9a3044a52d0b52e4558a896929a9284aa329990f2ba474a293e0835eca192a4b4408a709529455849a524644f91116a33c5e46091a102464b90b91024b8aaafa2323252505ca4aa8a662865e87723a514ae9aa22c13ea394d16a969aa645cf28a286aa896a325f4ac851c9750461ac629e254af2ee0a92bca3ad628623e4bae60bda8627b6e5fc47dab17b1fccf86ed431475eca28873425f41fd112d668cc788b16347c50ca92e61dcacade04b27c3597328a60c8e8c30be51c57830d43306bd86309e63cc999f16f53d3708e89f182968970fe2e44488d09f204c489696a5145495943c51c1f4d52862d4a885aada5f42c65ba7a23ad285aa821aa6589494361429c4e8af1425f4ac8a9304318a685ba8654460aaa28651d454fc5581eca0a9a304ac9a714e194548aa8974a43b84aaa25f45a8949022ac9e846ada29a3245c8812521563a88d444505194cc2d25549f494e3)))
(k 9 30 0x2766a8cf1565f49c90f2de4491b266114a28b50a34541c94d08909525e6a915504454a104aa2a3484482e9825f45f94d072bc8a08c21aa1e4a68bf27447c27640a829e83088ea2a2364a91a2765bc8a91b25e1e45f8a32721849e933142c8832233a514beb423226aaf69d93712923eb389dab628687892b025b4a096f2321b212a6a8a084d9aa978a125228c58c4f9814dd23143094a766094126e4e4b7a7a0a36248c94128a1524396d18657c4ec9516750c59c910b76449b84a56748d1b057d8159c564ab1594dc4ecafa7a26e8c88a8919226a96d09b28623e8d97d2dea08a0a5e2861aa97840a8a2ac4dca306346c50c5d1452a42585495f4f450c548a30fe32ca08b3a3623e919372de4f48706ba7a102b38a2923564455371334bc28c9f0a32ad19305492f430429aa08ab3543c8a138ca883553b3165bc1826aa5e12c5285d0d61914ecab14314294843996324a694708160450cc086511a324791434dc30c9985b906a08998ab4f421c4653d28653457d471224dca0a361aa5045e8a50a6a5e4485b9890d24e91d25228240894a7a23a4f494a362ce46c979191264f45749d9824389c894a7635ca393d57c51c4cc811c62b44a53d29abd89792950c10e5a8a5159354a6b020b512a5acaf87f2669e92f322324558a71022f44888ea2a508694568716046a8f25488e8630248b5312a08531b20a65092a2e45488d1411362e4558a91424884d8861aa204730631b24389985316e60894abe24c4754327c1229d9390ea57c5592929221c28e4aa66266499255442944e4998948c914a54a761fc6251b11b57c2d299ada1b22ac8b0b3a664ec8d0a9236c8828a39a761fcad88b2362b44192206327ccb136236a19250810e6a88999265f8408e30a14746054728666a7e19a50d11)))))
(br 108
(br 113
(k 8 20 0xaa84096a2c62d5170b727c27c3395e2529285b8b52642e45b84091730d1109099a4ec508812321ec538671225045a92a252186668af13e1fc4988d2322dc48a1a4953f11e12c999570f656c8d90f1112545289b0ce2448b99222e2844586112256827ca383a96e254aa88d232908a519226457486a524ec5694610e1465b9291324ec2328b9862aa2dc929452765944c92946c468af12922c8a9820a328e245431122544e8a10932b43d84651d12a2e866aa214e2866091a1592bca29112943043887b17221c538432b616c4b93b11611e8c85c8ce6182bca50ea4549f12325245c5396a0b514b05a52946484918630a313e948ad14f44c514790a506b1d5112dcd1)
(br 97
(k 9 36 0xa189199a45d211212bc2186711915350c7314358c43c6316b4fc1cd330ee13c948a32ea5fc4a9af204be8990c651c9b92521e53427a5196516a5344ca822ea254a39232ca494c914152429c31a3a102488cd8862425781cd411dc2653f0b514a3349b8a1122544608952925148c91619d1b023c7b26e54cb184a8a524a29c8b99a13d212ae1211ed23040946284488c219c2fc8b1292bc3b94928a1169faf615ead845d4324a26c970254a350c2950f1164a43296524a5143b95b27eae8205333224fc5788b35a5253b0af45425c2848b0d64bc46c3a86696a3248a94627e284ac8974945444c8cd43c464a89212540c24aa9a095544af0af12a48822d5914612a879296444fc774340c22ae4b91719e2fd2116e252bd89088616c488672660c25184952122266825d2157451c8795e2423b91544c1ec146b190f27e64cae9473029d8ab93f2662bc8784095d605430d612e9088b1212ba8992308f46c304254af22a2e42e88b16a294918555bc29428d810a62643389109b50429c5d1846b97a05ca9a20c8d0cf43c43c8d8710a12dc888a31114948aa525ac8c8c188c8f619c518a1a2257c8b94a21e19c1ed6544c14ac4850a52494c09151463053b14d2445bc554cd06559421c752ea1125794516f4940e69da320ea3885192f19a4b83a85b94ac091547428e2fa40a3263cb594d2b248c948a391a154514a52f4d1)
(k 9 26 0x4849487325a234a085293625458cb7276242a4813655c6123e4cd7b2f45ec9085b9a253cad98911a22c9d95552c23aa595350c242aa8b718725ea689525a56c9d9651572aaa1864a32494a493a2521d427c6b8a72645b89111a2ae1cd930b7574484a58a132435cb90aca865e839a320cf5ec8c95d17e4944a8c28685552111f0814f47315f0e65253b0733441829d9214943248e9412be63d372662ce54c998cba7a524128951a23085e8c0abe09e5f8d10c6a189288ea1a56ca68648e22542dcd12da6683353d17a3451909b90250c2429b9161169f93d2a62942945ca8225412a9099212a515650b38c24fc54c254b295ea1845a8a2425a845b26322488672f49b09b09b16a908d14a51b09298928c868730e2234508c12522526891d2da1a24985ea7e8a89722e15e33d632964b4438d12662b4ab856d532d2544969592965794644450c418af48426c90b1e0832baa38ad24c1a256af60bd1a25b8ad1dc4846892a2425f85f8ce1a224aa99512224885e89519a30468a1e13d115504b697a254529650952fcc916f2c68b8608bf2de52c438a521e1824585b95e3355511b2523044a8af2221264597b0af45c4c8bd35d13)))
(br 102
(br 113
(k 9 33 0x55412a5789f0992d4284ab1922b4284b926c23a868951021b64953f26e4cc9485793e1b6d889fa9227e4684a94d4841b6b7972272c28484b932456aa229a4f48e92922a554569492ba27d3b0c314a2bc36c4d9728885a8a11922e48da2e1566084753921e1ec4093326e54c494a99632aa6544f90f23e32c60ab211a948e08fa23ad888727666c5358504790d19638a461d45351725a144889a20b543cc594f0c356c518a494d0af4854b07b13ca99292764cc15e6890d2764a51b04350f28c811290c3484970d121a1923a8b514a2648891b276234a710d16a1b49b10f0c64349f15347c4744349929a484608812a69f84689b45c25c6485309e3048d83888f28c358631861462d9b6a185644e44fb5e43c534490fe529832da29c3d88e996051294990c21f43c8891515d44948b9822a28a869117324435211728c853853ca31551f40ea4a94e264c10da0874848b07f26c29c9098622e228538ca236ba88eaca534929151422361fc1f4a327e254b50ad294324878889964f82d51733c27c5096f12a2d42d8a52665582542eaaa2644193915a13e1951d2ea5949291514a5789f88e9792c623d3b0ee22c528810f62ac8b9292ea27e4a4cb1928684b9552b43b2ca076418a70ee23c28d4309a454128658ea104204a109745cac8454ab1f41d4950811441949d0ab1843c88904389c956a98890ea14ab388a8c613c2543287527c3c95e146222528e614b4e4a48a3946458518b546c5bc5593b1164cc5bc509432bcc797f23e4dcc30a3ade4ec8b9592861e43e897092224298734fc469a27088684198260438975117324ae9490992544a48d0ca534528224968450c25244a8ad252a68918c10fe43c94ab26881ecb511a1944a8510c21c46885594ac885a85aa922946093f27a13e8b82d9925742950d11732c27aa493f2aa569c22aa29a4f4b510223438985484a9)
(br 103
(k 7 24 0x8b12915ca346c28c7512310e9d85b08d1ac4749189921a13cb58a61dc1f49f0f612946c3b93b13e1ec730c620c2d4c30a4986b284f4b514a1d464aea14a9987091d19227ca587f1528b8869751922e4568a129646c3b857a2e2a44f9361921c28d864a761374355113e4cd251291862a4b387f13e5251510f116888518a92364e45689f21e24a5785089e112b683d906102619752ca45513)
(br 83
(k 8 22 0x15ea58869364ec8d84f10d68c11a9191621ca315623a25c5287f192384c793f0a34851f1511a246d5b0a34f48a846d214cc8b88e8ee1422ae46c46c518b71828e8c911d4845692a2363b88b88b9c299850a5205092a20c4e93914a86a1e15e888254b7089175254478873845651913921e468a392e2764cca52222b2444bd8a328e55c28d5d23a4341ad3f14aad84b95627e1dd1b344c30a3149454348999c2564329521a24cc9197d0e145c8a899a5213a4486908692a2b49912946c3445294222e4a4c10b522a5488b9234441d488a7a2464f52132c4cc8f888a464f8a581d51d11a11a464c91520922e4990b5344a304ca8620cb18d12424749d8b518632d3f0a916a4589f94a043946a59572860fe9f89f1162ad1108c89e15128c9d9212aea5a4612924a4e4a491757c8e88b2fe14a8f93f46cdb)
(br 78
(k 9 29 0x2aa9093f0d1494ac93b25a1593445b511192618689965244c9170c91568c84c84fa9a344e10e12a490b02294388c12f253cd28992d26249d9851964cc2422ac9daae4dc3da2e28e329590af4b45452f0c90ee32cae93f25e2e4be95315636c56a221c2a4836cc313632c559372de56c8d9132662b46ba4a186152648db116b6a7a1114bcad93b16e50c2e52d22646c555171c227c91868aa2b290d0c105f94627c6585695636cd115e246868a8a7e0ea36d43113146708408db1724d81824081d0b26d8cb05948c899af11646c579332dc544869550aa2b48889b5b42046d8a117e2ac4f8568aa35d170db0ea32c40a422a529043cdb152b68bf15a4ec5b89726611633e519862da28c549961525285b495152574689192421469492d62c28cb902e589124558994345b428ca546c54435c8d49446c91b0a14d13f1d4304db2dc568569a211428c950a3034508a907329435cb917e23628c399861722b4528bf15241808ca316e046619331c225c3f92308a1464ab2a2762ca1c8a52ac4a4888cb25e56c9d92309f4cc508d1494286b58e118615a4a92530a32b068f8658abaa630c2966d96e2969f861942222568619361b66b84f97e0bf28c4ba36186578a38db15a558568a927a554b28b744d15)
(k 9 36 0x16e1862d4ad89d9b650c22c4faa62fc578ad22e32d5513613e70860860a364b49793713e32c128bf1724fc5786094311a5447089b1723aa420992d50d0db2ba3045c84595e28c8691b594548618811823289b93b2b64344bc9b14f2dcb789727e29a8d8ad49451c9797b2d64ed8323a20c8687f2246b88f09e3245c89914248c5684495218645844b5e23630d6d22e52c4f81fcb90ae23c3a93b10e67c5495308943c2a52914b4fc3589f9165bc4fc8884328620c4a85b073326434bd9465b8518b746c43ca136c1fc61894a365f81fc54a524b49091725e4341cd4b12948c889968f8ae844a4246c3025742865188b25a2e45f8cb484892b694851aea286b28564db1dc2d45f88f1422dc951536141fd4915a2bc1b632c5b88147c6484496a5486183fa86254a58af27632d1726e9e832d4b2ac0a9a1e5349b946284ba9490ea254968b916a16a9091715e1a24f8a922430c990b285b9a24492d29a46c3891915245c9e877292254cb15632488a6611d46c948254d14ec608ad1422aca488d11b26c5489f046d2925c549b61b6152948751a22f68e844a36236708610752bca31971c2564a489f4cc36cc91491b6888a992925e23caa8d714651c508bf1521b6868ad0a5982648e12b625299894a6e2928e8af1fc3244686193636c384b51561fc4fa2e8a83f8c309998646ca891128c2fc61a4612c264830876bc36c4f13f32c6bc8b15625ca507502844ca1e6d8bf2662bc558a313722c36d4322e1124d84d925234454a911716e2ace10811c20944f85d17e1ec5c87f14232cd8825d551962a8a9136195214a44a8a519244513)))))
(br 87
(br 113
(k 9 34 0x2aa11310e54caa90f2a49d87913a24456860a926a8990c14442e56d1472429e84b90f30c182709491361f44483d0f2184508a3122264568651728e86aa822969197b2d656c4d8ab2544b97507a1843c89d2224ec9494d1422b44c8911723a814b254e113e909232224a4389370fa1fc1f49b91a1e43083d122264568aa9524b44d95129a4596509f4945285c8731861822544b84726e5345687d1421c44489114a2644d9160f4b504f89b26615255a425bcb98c327646c33850916264488ad0fa1accf04fa7e8a867a7218643c3689b0952d450ca10d622c8a89f1591e49c8a309f1421b45a9150c667870a96083354a943451c236664c188ea2a5b89d9821269c86a84b27c2dca50751fd8914d15b60d110b75642768e85112e4e48a88e8ea2a28991130c44456ca8a3a286b593b14a4384e5592760e4cf0438888d516cbd95350c289470b51ac8d8cf5b45448d9214a42443f86310e484ab91325a454b68510724a4454d5222524ab1390fe0ba949161162ea2e53913a3023087313923a9d86a92e45519013cd553421a6a8795645b896a725b44395512a454a9046cb7286a585bace2ac998d507f2948789da1a24a474cf09d4644cc4784796a9088e92622a485111255644ec4584b19e9181d4b722a2ac9098626e48c870b50a948529384d1)
(br 97
(k 8 25 0x8689c90d14a13c309232f64a48b97a44421e5e854d4743445d230bd4cc5a939384455131230e112f1d44a91129cb58b550c2f56714726e46c565150bd5f4b592329a50488a921232555110d17a18c64a42024a52494a69194345693a12a3882de8aa1a5b8508e11565b44491715a2943991913a1e44389133c4649d063454c91255643856b0e148c50d111821c25687092a12a8e89993b15546c9b97d0e1232ca831ab253450d29222a38928339551d42289511b4744751554450c8709490d0955544394e454390868ea5e87088733c4cc6794a19e5584e8678910f6528e20e64544889517a294ac93912e0e48904a9125b9a228e2745348e8a514e464969a211b33d0d1332dc59529086a3644c3d9490d645d1504aa424692617e254558830e12244791308e09e5b8688a114a2545b8e618c2951927e25c8b)
(k 9 32 0xc252c298c617a9987324226cb995705050d4541192f53954caa94d0cf474a185e94e192498870bd0bd54d2115324a4e8bf15321ab38868cf2a655418d672862fcd10b717a11d1ac9e95621ca6a7e06797a319432aa59c9e8bf4cc3842a250c438c6b3868a7e1e42f5214a450c1e5150a133c5382eaaa4cc8789110e2fc529528d8869531254cd7b091139252b387b17a2943a94914e33d1b27e17e8c8b7344a089b0a08bd1c2294a324a5ec4e9291474fd0d2b213696860c2f5672820bd22a504a35251b2de5649f85b2d65eca5a66156548518930f24cd3d10d4bc14933d1b0b3a3694892a662f4bd88da964f52110d0a32f454a861385e88d16e1ec678c08754345292d16a14a4bc3a88d30e54cab926236a58ada8664c4f0559232f4aa93311505f2acaa9430b64ccc98a12a46897b23229517093030a36454a593d0b62ac6b99328c418d50d12744cc9e9824a86492925a55422a9c8a51562d6979232964dc8894316f4b44952121e049a52b381325e5ac1d8ab4ccd10c10ab354951215ec28c2368c8d711a2a5152f4106688cf0c62acbd89097a5549e8f6192264889511222849288922a4d8594559a226c5489992a55517033c8da9a6882a4968c122e1ac5a89524c3aa422f44f44c54c9b85ea522a25a94315b2961ac932aa29433cd505625444d2108b88d26e4cccf1cc1a2a593a09b0f64dc3e8a133c949391125548e8872a413a9092e2a68a94921a4fc9f05e8a71a227a8792f2b661c46d3309e1a244846d0d1a26799310d5ec54cab0a72a64f4bd93352ca30304a34546a92a2964f89716719e5e45092911265cbd94d25a4f4aa88d2865451309f2a48b93f4ec44c678952a22fc868a11823444a49b9670d129c6049ca1a2544f8538cf4848994625224a89956136968252a98a9a428d97b2ce524a58a74f414a688ab17a5ec5b89727a2a4b387322645d3b13d4fc8b)))
(br 96
(br 113
(k 9 33 0x17c9503a92528a2e42a48346c2097b129474b58b513a2842365b8a10c329c46d1d0fe4a84b13f1d49191b12a5648887d29c4189d25211c2f87123e234508a922d212b627e9d85b91b12e358475212ac24a408a92762922545d32c2428d88b23e43864858c39a7e4cc56c7f236709671422366a88d91e03194e46d3f11e1fc930e214e8c816c5692a484338b91421c4c311a236a188d90e2ad1708b14b1962aca38c94848f94327626625432d2109f8b63188e88d22c5592e12152cb391e26625467070a9643a9e12a0a9354448b50ea4942a49d0962844a93d17230c2a51914b50c46a4214b50c948972325acad90e19622c25ace1ac9ca1e10f384558909968984dca08950e646c4f11b23c968712661fc53d430ee2ac8c8b714b5fc324888ab1168f88788b196948649524ec9c91528c286474752da4444fd5b03aa96b2851af6564b58618a34ec234928750e64544a89d14218c8705ba3a5383a88708718cd522e22c6585b8ad22a28c9c9562422ac51a321462e4a93442524649691f246444b796e52c2324b9231261dc28c7f47453c691194e445887075146b68a90b72c60fcb78a11261dc4384f20c4e48e91729248c4589328e58ccb96d46c2dc5bd1b23222c8f1190a32a46713b2445648c89d2f65b44698614624646aae29e4ecc688f28e09eb1851a726bcab8910be4fcb78479862a433a862862a48c86307e1fc4e86b0ee286508690be1f4b793f3244650f0730a91fc3e8ab0d2244b287523a21c3b92321e284888b532cdb)
(br 138
(k 8 21 0x61a96398930ce35c5a88f2321c24f8a395613f5f42f9292765484b90e2fc32cd12be1562964b89511e35c658bf1864ecdb0979b619645ca391d15a2845f8832522329d8632b64cd3f1c436c548871062fc1532ac5e8832c630cab9b69f84ba762b45091a0554c59b6a99374fc558a717e24c30d3b2dc4cca98c30ce4bc5f8b72f62a6a5a262a6252276979b663ca78548bd27c5753715719652d1302acae96713a5549d89119235cdb52c4fa3e2fc54d3313b296a49462720a32f4568a746447ca92da17c6889f88f27235ca29331925b8519c21c28b82d4db146254508a70ab23428ca91a2398558db47428c28ca922e2aca397e0bf2969f88c9a258cb3849a262ce518688ab52444d5f0b296e51c53aa62722bea98b3aae52c4a53f0a34744693d16547c5054915f4944e4a989117e8c9b62be20d171fd1b)
(br 143
(k 9 27 0x618bd33e5ac3396f16e4fc55aba0894ec2788323209e29c3f94616c3592e1a22ba61a722521fc469591a24ec6a899222474732f611a2dc1563f9412b2a391d22245825cc314e7085bd4128e4bcac95b25a28c5f8ab2764e8558a097a35468a960b711a324708992ca3551b1564984cc9745c17a51a4627c1125595212e4645589f2ce11cbd9390e117a3f88b1062762795d1172763984998357c4647114628263d1b25248c13a32847473254a932c14c3f8879062a6398670861522dc8b15603f956469260735cc9197e32c24cc305e89910ea592d1265044e96d28c4f45b8a594630d97022d4b16e1cd5317f21e51c9c8ab15261cbd92928c658833261ac6197357c2da9f98914b4f49692f2beb584e865a963553b10f46416e4484b10e2ac498d513a1892dc8308357c1ae5ba1e2440e65b8ea10610e5197a21e618a2a3216e4653b1472344a48c9928d9b61464fd531b65dd1b0db17a269870975bc28d8513b34428c6b0a71469c91d0ce16cad96b0b72a44ed0f13e5ec46c9f89328a29c3389721e1ac39a96146919172c64cd43)
(br 148
(k 9 24 0x4fa26658399970b711b44c338c957c4fc9f0b75ec4e44949c84496a3544f9452dd0f1552dc5506a614b294508a1c45a9426d8d59632ba20c648bdb069d95b0c348c2dc8e89f2ac27d3305aa4216a8b8bd09e4e4e1031abe5049d9232661ac1e89996e12e27c559124e42dcc31d40fe48427aba2be4b8aa9c222c1d5390ca16ab68bd28c28c8d8e10d12748b8bd16517a27cab1164842dd451aa4683842369082a8b50b6409124b8731534ec2249f17e2ce9c8b1af6186ad856cc345c354bd1214cd430450d50cb14220c4485d25c1a4652824e413ea28d55743553f25a2e48e93d36c998a31565481c2919460bf57d1b15625c2f53f0b70b74853312345c2dea994f26627a9f9172b24bcada8627c5494e14336c2a45595b19617e43d1b514998a31412362be658c34fc204b50b5152458bc95d0822a4449c21b61b61b651853a3632c45aaa4fc750a32262ac8d055a42554998c91865b8658b508d18632c45a8a29c9685a96e28cae8a93442ba518d71563445395b08d30c46ccb26648c4fd6d1173845baca0a99b6548d117e56c1f4ab35493)
(k 8 26 0xc346c4b92f12623636c2e45a986296694ac91926e4b49793b2dc45ca723a25e29c6d996147274ab11b2f41969089e13b29c1428993b23a2f4a1a9631e8d9460db14e9092f22e2f48e85395622c9d846d3f32db70a5a224ec9692f172474db8cb43d3d1430c34ed9302dc9728a1acad91730c3851314e2fc9f8ab0e132c485192b215645d372745e92d0db4bc30d1d4f56f0495534f4a194b2b627c4ecbd22e32c27a5e8e116e504498db46d650a31a122246470a8e4bc4f8cb4e42e46191b24252c1e89f29e5bd2309509d32c468bd2f236c558451aa5489089d91b29c3587083851725ccb0ce43c3f84b94628a5e89e95352c45c9f1172ac28c8ba7217a688558a31969686589d2a42fc3591b0e132ca29531322328b825d210b619cad90f0ee618a395622e385391a24985e86aa42444a58919c22344fc9f49533)))))
(br 84
(br 113
(k 9 30 0x12e6a9265c8538ba1841e87115a2267093d12a0d12b4b72b215aa08aa8fa21c27ca51361a21a29494111e29c4d8870c645c9d91b36c2dc2aa5eca3a7e2269989509e55c878a710e6a89991e16e5689b1164188c8e116a4f4439412522b44694621e1552dc4a8ad29221cd5136294690cf2644cc9489ea1e146a08e122a5549f84f9b62dc419592042e48b8db21a5044c93f10e2261726d9aa20caa8971365644a8ce0a534451cd509f23c868b72ac14621e8d9c228eac9c10d1604919172924fc534db1791c4308ad27a684c889910e5053904f99e28c5b86717220c569550e12544a4811565646d8871365084591b26625c4090f11a29a688a11c22b4438951465649109522e1a28987924236c4081029e87912a3445388b2b45b8d52d42643d86124417c9689111626c8311b48c4e47706253d21a3449c92d2464ccad9131aa1f44896b2d44a877132879590b727c4a46890d2b227c8b99e0915042d52329416e998a713e2453b0a09323844f9461462b63f9332accb08bb021649c9190e214646c6594f13325cca8b719e2aa9fa825e4624be89d25a19cac8970fe48c8b84d0a3634d10a69a25042695927e274709754349485f48c93b2f25b494a7222e28253d3b21aba89b1793846b49913931226cca8951175043851f25a1c2948b9af62828c870ada141625591744ec9f90d2f654cbc96d22e5642892932a26c4889c9c2d888d92d2724a48c9792bad089d0a32b44a48d45421aa09171b6408454a313345c8695328e5346d9232844e4948e143c45ca08e113a908539171325349d88d0d12dc32c4f0e22368984789b36c43ca509b25429a908712da4546910e28245491354c9)
(br 109
(k 9 23 0x38825c8da42286308b528a4e4388d1122a3991142114a69410b92362766595503f93a6486aa422aa4589f96e2f417a6b96a2aa0d28d8992762e49e94e16a1c4810b50b929ca1153286bda522821069094a05ba5211521302194554d10892d45e89143c32ca311d25428c4a49f8731222755314564c8b92f09d296918a99291aa51452c9d50416a55464a96312949752f617c9c91725e25e4a5231671568e8a99292466a8fe0932a6274339173269f8a0916b588e89fa5251422d414ec4a44394e5344496e2743d90f32659c4588f14216e5e8d10a332c6484197e2ee504931411292fc870cb9192253b0d529d1b0d716e54c4198723a5146a8c917e2744f8933265bcbd85f11b4fc2da868f84f51b0cb52c2aa4f5412d42d59116744c2ad93157141122234c883a5193b04b8898fea097a11a05f46c7f2fc11f2328d81d505a111b0c932c5f93a0d1244a713f038a824f45a89d46ca592d25e4ec898a72dd15)
(br 101
(k 9 27 0x13aa09aa29e919172fa2249797526e4b44fa6628c2748d8d529c4cc65155204194bf156434156499492f627c5f4a72b22844fcb727a2665f921514354b51332f48e822e9e92622e344d58b544c5153b04996a538aa9124cc1122744ed3f2dc2b4c90d25b44d95914e242aa9aa14e5186aa1a10f3545189f48d290b38ab0b69984e8bf1ccbf8a3116434a5030a3a17c4e851a5253c978a5a7a1469d88e8a364c1cc9d8ab13a4bd7f22e16746c6496b14a2748309f917282a5883252d58ac87093d5048c92d21e27aa68a3236998a58a31ae91a3e1461c22245d1a21c22764b9920a31744647f312a083845f24c2f42e94210d1fc4cc972765b86a8e112a4e85cd3f2664a45593b12929ca491731e2744a49313b47d1b04caba89a2a052533514e1102504a68b526e4a4648a517a28a908a492135428a3552117a56c9d97362443c3187e21e1465e8c92822ac5f97522aae82f5451292d46889d1aa35c4991613b21e9189196a868b388b45c474508ad12226c5587d17e45c4f4d72661222945e89e1263183c8a28ba6a90d2260d722ca30a34544ecc946ccf)
(k 9 30 0x11d2fc4a56714223c3195316e2726889508747c278670954cc4b85a88a9562948f93316e4ecbd2aa8d90f13e29c2fc2d4cf32a6145b9750cf524aa91511f1a233c7f0a4a364355b0b54f446d3308d99e2ac3088d1324649789b106244ac91554c474418b748417eaa8e122a9482d48799e4545089b1c22ac4897a22a2425e8e12b2538708449a24549528c26caa88916e2548a8d12b42fc5e96713e16e2fcb51232942d89727e4cd430508b72aa29c489412ce51c418ad22e4fc2fa3616c4d89524c11f3445e92928c5689b14e156a28cf08a234b90ab2864ec9991f25e254d5054c4c90d2d65743b91728a2f4cf12e234318890770ce224ab12320c225550892dc1465b92a22a6aa361aa5c85b1266b827aa994647ccf8d712e4fca18678c620c35cb70a129c488b38f64cca688a8a724c879210b3a2aaa8a091f2545e48691d2424cc9696d2b2504aa8d716e6845392948c6a9920d53245692f12a50c4c8711a222c9d8b72661365f93a1465bc9192f2ae4a44b90f0d519216d51cd146c1fd7b05356c3546490622a9d8498b60b533c9692f2b2504339572de23c9e8d52665581eccf2662845690f12e20c2acb72865e8558b7274484485670ce28c9b11b1125f85e8d514245843d2112622cbd96b2b62249c92325e454d70a12962665589745d13))))
(br 112
(k 8 32 0x908732366182794e11e6187d38c5089127e2649d96b222294258411264bc4387f16e1ac9710f33c22c4e9ae2fc38c45c9726c35c4b9461ae38ca48991422b44b93f12a08b28a7188712235c569aa26c26cbf52c24c52ce30cf28ca493b12a2fc9f93e23638c8984fa6643c5b8a71469c83f93f1aa2fca591b11b26c5191345435c6795613b33c8a89123e17cc78750ce25c3b843c6b23624c43c3f93328c27d250761dce314b12224c3f93726647c4f0558d69f84f8754841468d8ab0ea9485b8a51265ac559492363d838d390e62ac9d9161561c69d8b71264a8178ad2961145b54713a236a693712a484a1a2619e88899a2e21c2ad2f02ca9a2443a92f242474aa96f28a29a89a4614622c9993912e4a44852515645c4391f22a4bc3594e14647446d232fcd106b87f27227ca08d51132dc538ab28a8a94d24250c4592329247cbd)
(br 91
(k 9 33 0xa50ea54c22d1f24a4b4978750fa1dc5589b2466d8cb2266b86d9862a6434185264db0f6a889e90213936ce314e5943ca361ae4a52111b3541e46d871a3629c4a5214740891fc7328c158539292a648c898d708928c6189e1ae4a86d8cb1aa12c9092e09e8c320412ea691d48425d472244349314e3544aa1e13a88853844a3e5e850c5e8a192e6d85ea3e4444787712a12e50c7193a17a539530cb4344d8948bd28c4f4930879b62543984989e619421ae2f450a661aa35c8996312a2648e88d89907d25c519b64cc88a2a2b41426d8bf27c12e1fca193727c3a93f11358c9188b16f4a454c8aa3612e28c5512f54445425ce30f22fc3d89b9462524995314b44c9185fa3623c458ab1cc36c51a1e1021cc2acd50a2454890a30a64fc4a8ab24646c2188a8fe22ca7844a1e444b7a8e2524ec3a8cb1569984f8e324632c3d91b2c60ea1fd5517c4fc1c6a692628c4490f116114624a54e41f4744513125e89f9212a651c3c89525e50c918db12938c5194e2b4d1)
(br 77
(k 7 23 0x4ba521b4228ad156174a88908ea2e48e86da22142498369aa1b6224992961dc4f8950cb1b653891091116294368891861e4434991510fc35887a2623c30d2116d2368b86da860a5932224cb25436cb90a59164f8a338c4e4539230a228ca58912f45048686d8d55445189112a236284bd0a144c1fd110db27d15)
(k 9 30 0x21c9c86730c5288f9b60e630ca28690be4fc4c9c612938c2e8db25c8885197e3540a533c5f9124fc2e8d515a0512de294892ac50ca11221962ac5194317e4e433c5d0a54843a9a210e4a8358b399e4f8a19211554a5130e32368a8568d71220e6688750ab3544aaa6125204485290ce2b49c94d04b1d4b28910ba618619292764cc6586789f09e25d832461e46a99110e4f49791317e1749909f1562644889544425c25c3b99621e7192f14a51c439431721966a845a7229e11b1cd1f1c655c979562820a29795728e1d49c94328c43c19d1f0ac43c35cd527c38c0a26b94627c4f0c31c625e4ea7a1aa474a989f28e4442549145413a4597e6daa222236d172a66844c94d24a2fc8a93921a1c65296746c52ca1a6e0d748468a3e12221a23a908ad46c930cb1aa4a45f8d74fc10ea89215ac27a4392a1293449f13f4bc33d472220d114aa88e312a264a08b91ae3545fa2645c47c3549491f1228d839a7e2864f88b11f12245ca392f27e12cd10731465548d93927a5bc97897156a9846ca313e51ca1ac61461a2a194e2c64a44c97e22a2843b8b91561966a95313e49865a2612552c559532ae50c3a96f0a347c8991738cdb0cb13f28647c4a51b1cc32c230cb17cbd85291621c89867aa61b6a381cccb44432cd711e10e53865894a3638c8994713e344a343c1465097a28a5049793727e12e948b3a26146a9889a2e27c296659ae29654d810a092946c5e9471ae4f44f9172229c86594e2ce2a689a2a0a30ab4fc89a52096a3894a7a1254554b10f27a46ca386b17e2a6b9a3e2969782e4a329cdb13d2725bc9f95b0bf46c474a70be43d4357c38c4a4d115651c8a91122e17e50d134cc5bc47ca1a9644c9c85386ba3e1cc719b64cc5e91748c7f))))))))))
(br 137
(br 139
(k 9 32 0x2ac59832d33554b18bf048a66548998b32164f832cad2a655c3f8a11562941d4db0913441acbd17226c2a44ccb327c2acc325c2d64b99e1161aaa08c115514a4e9430a94f488a4e14d42c5f89f2325aca196522233c8f92f1aa54ca293b26e1cd7f1190ad2b2678751c250d3907f0ad25c459c60ab32c2ac2fd0b09733c4cce32962241fc9d2b4b295d0ad55415a549434e42725f8c1216398938bf22c31aa08a6ac65fd1f33417427d271aa50c978cf126444d70b928a5bca994f14555c5055923e52c9b86ba2238c4593b1274f4d902f87519a33cb899b26e2fd330cf286888548a113e4e8889ae152274d51113640b93049ba664ec458d71365946a939554af32c888b311a624358e125e5a4b58751225b49b99b2ba58c4593b2a656ca78ad1365fc29456d4127a4e4ac9311261568893333c58c4f4ab182264c588b1b655c6597f2b64cd27093a7a4e4c496d1c2aa89e854a6e56c9984e4a92946198917262c988ad13d5b42b4b6a227181d54d137274355652ae0cb2b53d42c1fc6092f2221525689d27a3851f119364c7)
(br 109
(br 99
(k 8 20 0x1c628a51d3316e624bf899a4a28e9e9192ba0ea9487193d0be1ac6587724a26c21c51c529c628e49a324cc3aa722aa17d3b04893951c9d97e09b4e4aaaf607f5ec9c8bf95e9383044895226c4a47511a65c9294713d5b44e51924e2754f12726228ea98ae922614b385ba762e29986aaf632c4cd1147c2648c8cb11942c92893a661364a47513953c9d8a793a4446151f1272fc1329d94f13654ca388f21647c4cd111225b48c97138c9f1453549e89e91b6243e952264618bd17211e1dcc109a1d43589d27626c5b9270b74950f)
(br 102
(k 8 23 0x272aa9412749c89327d394a5332ea5ad7d1396144e54d024caf27c2c9414442aea3a2a286c595d02d8d12bca7aa616f4cd1909716e5f455953139464a6a762220773444d93e32c5ba62129275250af22c2728893111e32c619c62868f827cb69432243a84a57f12951c61a3e23e998bda2a9389485ba7216ea392714d47cc289caba272a982da7624a38c9d43c4cc21e44a8e15e43d392ba0e68f857aa60ea4594146c089305292625c45589315e16c3051521e464d70a193e51c4a5412322ce9885f23e4947195313622c54c4b9ae2950b)
(k 9 31 0x5c82dd472fca791f07f3445083f92727c1c63d91f2442dd0b09f27416eb895313a27c8f0b916c2244897a24c4d85b92e2cc1ccbf84f87f49c9e9960534a4b591b27238c3485f12e21c4993112226c47cbd16687814ab897b38c4e8b324a49c30d291470d538c5c8b319c38d530144a95c4a987545430cb71670751aab89a22e2274224d143c4a424d332325442dc972764544492524e4e44c89d27c2845c97b12a54cd705f8a95ec1b4c31a29e823c911125e95e13d1a254887a3e3545085497a21e4b86b0939524f85f9c654c1c4c311b17a488d70ea24c859161434a42ac9492e694c98b7097504166285434e4116339520e69284cc934f42cea1a761422f2aba4e16e1b459a7a50cc98a193e2548897317e5c57b1520e6a7899a8a152b38a788b29a4f4ab92e2ae2529393d5045ed3b17146c49c9117151c9d15f25250c9ea6211b1524e446cab8d750c236c2a4e9494d11a4c448aa602dd97224d72c61cc6597b0af9474f44b8ea53c5489393e3669d88da7253425d4511b24c2d89157413ca18a184f8a19aebd94f2a62accf84f86751d271224ec9894515215313d0f0a95c443c4949f4cc43c5b03d59c4ccb88a91cd1f0a3a728c89491927a46c2dc469192d64f47f0bf2f22a4598af262564d886749c4c57511b51455ca9a722368f8be9295ec2aa4691b24e4f451d394cd1513328e4f45c8938b92526b8731672449885b8b35c455d5342cc1)))
(br 104
(br 184
(k 8 29 0x9331d2f12a4d8e314622cd50f63265f83928630c598bd0d3a62454c109146c514a519615e294709430ea5b848ab229e5951119a224465510ae98e38c5b94317a294c688908916650c6095e3352504c52526e16ea6a1638c57919098a662628f895232499590af224494cf2ba122a8899a8a2ca548578a99822cc8f91919a32cae9514549f0224c127c2086116e1b42a8590e61524688718626c598668fa1121e8bd4a429627c5445ba6657c8d99a4bc6789295e2cc48859af626e4c4c70b31825354f14d216305430c11868f898952514514668a513e2446096d152c88a89c2568ba8a30e24448f9592526c892899a9e46ca285baae19e978a294a24aa88b32863650f)
(k 9 31 0x4115e454a8855cc112744452d252ea545470a3182c68a5abe22a13e888bd1663549e96f29e0ac6795f58c6a4508e32a427d431252863050f0ad9892448786b2225449da5e18215ea3a3618b31c28d0f11228e3a89f2be38c5e8609862c8a687195e2ca8791b2a21c4cd0931424ecb782f89f4c46a88896650c2522e89398e21ca18b347c2bd370c719e51c454a88ba3b8334931aa38c5994328a408c09520c44f4a6a9e22aba850ccd384ad15924a102879812a2444d90518a695235414694919332564c151c5989baf628d4d24a4549793d12927a454618ab304cf82b0a18fe20953166bf84a5475a43049d828d5f51d8d06715c3046d06d0f424c208b65142525b8bd1862cc718cf1964b8518e628e45491091182494d9071a9a354598cb2ea4583857919a8d86592f24a87861ca3a4a4a46a89ea8a53c9d89282ba1e97892a9a63824c718cf27c928b1a7a46c9785b10e2cd115749985b8b1933099a8e224a89255d4a199f27c32d6f14b57c9789109f55c2ae989452b2544a592911250c9d92525e296a3afe2f429ab1966152678c304aa9654427d252d664cc39430e35bcab92f2665786089146c5440948895e5d49291918e27655ca5a62216a38989aa1514c54d09318e51d4502da88b1a4984da8e535431292a422ce12b4544948b32b26c86a96d2a651c71867a8a262c497b1c25446c94343d67))
(br 99
(br 174
(k 9 28 0x71a7256c8c92724a5144e4cf0752046a97113d1c67089ca822e49d8444752748589493e1aa8a8889b227a4e45f84993e4648a8d930445427d2714a4447193909d4ec6c92219e42d4d09f0ea455370679461aa4e89112610433c9f25247c6c89d82ba4a7182ba2a53547019d3d1474a4928bca722f4209911b4a08bcb826746c8b90cf17b4a43a9251b249c4e93b26e42c38c5baae272c496d09f3041dcbd22a508928b18d515220a3e13938442cc133a1828f8d95c42a45b8d90cf3850f0a10cf4e4b30a116651c7096d1b24548f99d0413044950b244a68678498872845f96f07514a2344a4b717a5b50f10f2042dd1f2822723e89c9aa30428ca38d524451c8fa16272598aed08859152f2594ad96f0ce38cac8d51894f48f83853d1222e43997b1962ccb389f49447c928ae23eb88939255348784f94d19643d45126c5828c9128e38c38d37276122928a68fe2f22685c8a12e23847516e32c6a8c10b89026c893a164544eca3865a2aaa851d2725e4dca696347c30aa09111724ec8f8bf1c65348c8a51264f8a390b2725b4bd5d45948a8aba7a56455d1913b27a4a4a78b951c28c2708135459c391252445fd4d09d46c19c94ac6252888a3a5e12a2dc6447d11e1026583fa22216598b907513e508c347c2e450870a8e164a5272282464b794f24a2e4c88e12222364e98b1472228f85b9572844e49e8a12942845c8a51c25b44896f1d42dcc338c51c4a5390ea384859261631045083a94755c979b21c61b24989c9224ec4e8e143c99)
(br 51
(k 0 0 0x0)
(br 169
(k 8 21 0x2da8d91f25e28e98855ae24945b51116d364c58949312b22b2889151b2938569aa14127224eaa8ea1529e8130422826c89393a608568569828c826c5697524e4c46d1b20eac59192b2b188d96b24a4e44e5271c60724d93b43c272102878e3276478d50a91025691911615c274938c32326083aaea1e824d390fe274528e31392a41d5471567088c89b94721e9393912638c2f51512527427647ade24e36453d150ab4649d9821863044449d38423626d152a42ac4549b1162a4d502e84a5692215a056a689312551c136489193545545742c2b4455191365946a94f06b1722b43f89b14c2f46791e2741829c92624a718a51394446a52929a2ae4ec4e8a512622caf27c3548a8aaa364eca299125e4945041d4e14e46050f1272b29482e9472842ac204b323628c6198209d43c709592322324a53912238c859261221524e8a12941563f85693a38c2449b4441f44a94121e6445090b36499)
(k 9 26 0xe118253c4a8c317a22c5993114a1ac0725953928246494849a2a4ec458264a79522044a8a526e4cce31644a49b2ea62c5785ad332528f84648f1022bc2113933c85842c4d94f23e1528c96e136928a79821266a8b499613604f2dccb44423ccf27c3125481265ba6612e948b22f467919147454264a11362bc858c226e0d69991b25e24c598c325226c9d05788d0e656467a2a42c9991f12a2845c8c1093274454b32760ba51c499591424c4e316530c528b2a2222c9110f24a3044693b2162dc949b21413844d9972721fc22a3b89525e534b713342c1543f9c616e42d470b343c234a792503e33c3293e142234b899314a3644a89d302194679152de24487ae616e1266149b236624469722de5cccd98632e2845c89114f5ec608928ca4ecaf1d428e5485ad150eca09332625349d98503aa2a114b194d2dc4592523e354204528b72cc4c455d2942c504409a5122304b89110b7136859472745044bd3b0b753ca68a56245351919b30cad))))
(k 8 28 0xc1125364559632d6182a5854a7215a6a8a5a2a42c15a8788f33c2bca50b5a9643ca309315e6b89c88122c2969ea222aa19e3590b0b622c618a914343c2953949c17e928a32323548a85595221e2948c9664f4948cb1ae21e5b8a0a721520ba30c9c8a913228e1b22e93b24a5788b0ee4892912943c5988790215e2ccd70559b21ac5994aa984496714250cbe8d71162cc1fd1f186294ad0d516635c5b8a91968582a4ad16723c598d90244a92b46c9461ac284989392ce354591751ec3550b0d930c6b8cb33cbd0c11aa2cca884d0d6264928608cf1565e929142304af27622ca688f28642c8f8751252046b89d2221665caa61125b8bf196286498e327c998cd)))))
(br 133
(br 108
(k 9 28 0x3047195322e5b4488afb2616eab88f8f65fc4848c8bf28c16e9b93b2aa47cac9470c152ca991750452c8f11f2640ea234c12ec13e14f2ae4f94647ca586306368d2114b2cc12e90ace264689170bb4dc47c5985ba429fa8617655d4913eba8c12a65b44d8518e34dcad8b3121554488bb09323c2b95f1320b74dcb187b13224c4d8a32428e859a2e2fca498e0774dc4654317e525330a69828788ca2a071182274998d71212cc5da861829b88b17a1c63045d0d123e478c893257450d530a363c3057d0bf24c63a522ba2b22dd1f49c2cc5d89329638c534d10f623c4653317a26c678bf0b32f65189b93255c50cd721e2668a859a4e23a1c6a698e5256b09b868cbb47c4d94617e294e32b608f38d6715528c5f95f2b635d7511251ca28952c61c4b38bb5c4345290a3304938518ab4cc4985b8bb50c50c8f9b7266464a4a7e13731c990c114656caa9671764cc49943136265530e3286b291746c54c54ca48bf13a31e4c83bad6a88cd17231c2084091917e534c10811820a2204c756427c6b8cd1c62e8a89493825654714318418e4089d9460992cca890f33260d5d13738c54529082c08604b31c4266614c70c153ca115917e18253c5e8bf51ca49430c14ccb38a59662928e90f07323a8d828cb3172aa8638ac8bf2445e94919a1445c87210f50c50d5523ac484f955172949a20e31a268d5d35e1ec6b8bd23a25c51d3b23643c5d8aeb061a246d432665b8a794315552c8d9270ee2aa998478ab51c2f4bf14f22c2ec9b15d286718718b343c51cd748525)
(br 99
(br 146
(k 7 20 0x9f4a5532aa2ba939671555bc98a6e2fc274d08bf2442cca9a762ae4ecb48db24259cc592723ecd8b395a2e28e8599532ce2b46d9575242a651a36292878508e10e22646895b24e304339571a32b456d0f4f4342594bc8c11c2ae90f09b2b2938db08f946b89310a3484b79672aea38cb9292ca6148c8a48fe4f45bc87aa626ea6847aae1964f8a6abe2fc9d8bb8db51c4dd274cc2ccbc89d2924a45c93d26213e9091d14743c55c3396f2b4e3)
(k 9 31 0x9b91e27a4dc5ad27266454278ba91e1274cc7f24246421c9396327c2669b91f5144dd3b21e65849d4127668c9eb124fc5fd5328e26216eab93f2427185684f423cad5acac8db1c62ec38ca547c69d1711924c28c771c21765984f93627a2f24f4ad1b68e845cad127474519591b6524b1893137464abaf623a9984ea420b3a7662c504752625e51f11f4844fd5511f2cc4789b21e27e6053d2f613cab8b789b2622ccaba6e146938bda665b8525171830ea2b48791d33e5acc58532822425195b12149d1f1175f44c4db12755c27c7197b4dc474b19264cccb5342423a93711f5e4345310a92ea4fc9991717a26448a921342923b8b727e43cb395326645ca29855944c4a2a2a12224c9d1bb07f32cc89850753444c8b72b447c5d8ad23a5f8b392726e5344e8991c24848e93627e2ec4e94715a455190cb1274dd5735428ca9859cb738c6d91d26624d2909b0965acbb95f19e23a9d8a48508d1454549a11c2504475450e15c426ea493f51c56c8a9222ce56c4f1155a422c8f99a2feab89d93f25c4f49f8a3a6eae89f9652768c9c611e1c64b8cd2be4ed0f05ca925db2259cbe97721e32c2928f9773165196b23a18cd798f13617ead87f19e55caf8531b65048b97158c28c102ad9a117647d3d13b4fc2dd551b6948af8e32ae4a4a393f1c29089f8659a12e251c4d8cf29a57470a6e5949493b64c464879632920bb4fc8793d0bb57c5196347c93051a7a4dd2705f2c632c9086b27e28ebb8cf3664ec87a6613d17464d272ee5c42f96329251c7089117627a8c92127618c9996754d1b))
(br 102
(k 9 26 0x12612611f46cbe9464a49f86595290853c9f4cc485530a7a4253865aae2826b89b12538c56a4a54c5b8e317246cd18a9ace1d462d3f1ae0b938d412ea1028e899028d6d1c62745089b16e90a522b427d3350c47c55ab617629c4755717e4944d8d7093156658538d7196318909331dc17e4f9c646d1913b14727e56cba8a347c929161573045b91b2869b82e4aa8a92da908a129a22c6597515a988538bf1ae2324dccb0ad26cba8990cb2aca592721e15a50ce30cb55c534719160be2fc4590f46d1703f88b11d28c4751b2dc508a68b728649c9988f9465681cca70a327c3a91b3041cc50c4d96e87850cad18b27c219631565343a856a3a22c2796f0e646c9f9c61370712b4a303b93e58c8f8b74744a5272de43c43d1b32c58c4984fa6649c9f97e688c585b8a350c2dd4f2ce2366b86b0d726c224cb09b23e548a391b38c32c938a914247c2e50f1ae4c84992526253ca189714f2dcb18a19964cc27ca30b72a628cd13041729293355cdb)
(br 96
(br 143
(k 9 25 0x1a115329c4689911d2dc2dcd717e13f2a4ab0a9a365e81cc931ac1aea9b060a7484c797b28c28ca388f1565649f039a42ba8488730a353458d3f21e0e64596b34414617629a9a1aa6b86b0a346cba8bf16e6d854d7f1b625c28d4723a35c27cc59762de878b7ae22ba5bd930a70e6bd86d8a314e5bc4b87317e2dc5d91659d2509da360e646ca332c2f49386897110e24ca327e5ac6bab61262ec45a2e1a22a66b89714b4745057115a29a5d85d8db32c2ed450bb23a6a8a589f29c4989893b2f6344a9a1e10f53443c990914753f2cd4b15a4744889f0bb21e598909ae68424c6d0bb19c3269f8e62fc29c8796e1665e821c970e63582ecb31ec2fc7f16f32c54ca59463668d817cbb13264c5194b23624446c489ae53cdb13f0be10ca093b3268b836d1b146244568e126e4eca78a92eaa382429d97628cb59471265b4d189121e5748d89927a13e5e85fa7eb183a9372a651cb793b2362dc1e87315a2cc878cb34543)
(k 9 29 0xd727e45ca99470e65ac6894d08b1a232cad2962ca0aaa6a4e15b49ca1aea1a249ca994128a4fc568bb1ae8a86589894e35c9491d16628610ed098f2ae28c498d726249ca38b72528790f102274339264543f8732ba2f4172a1976176bf9272622ac3596328e5ac4594d4fc46c4ed432f651cb188b1464a4bf0cb17e14f50cd70992e4474531161aea98a31ab2ccdb1570e658c50d1d15646ca38bf1965748a9a29e8534b31962861969997622c5188baba16e9382eaa614e5691b16b35c4fc3f8990a61ac3d8732f65d4ad94b29e1669393d11628ca985eaae2ac4cccb15d2622b4489a240868a8e9b85c44d21e624508951960d2a696b1520ea2a4652fa5b4208bb1a29089b94f05da660b3275535642ed9717a5940b363d534a44582b2a9afe634b289117a4753b0652969882cc810bd24253c5d94d575a909f10435c1569094e2e49ba8e0ab4845d96e17a23cb4a7a1665684490f0fe15343cc991d23651ca713149c5c96b0ae94e5b8939966885d9312ca56c9e9330bb564a7899a4e5f835d431432ec2fd3324e22c3982753d17650cb310f28629e5c8bb28cdb49414e4b8bf14f4549b892aba13e29c3a91526e244e110e2babf84b95a236146539521461525fa3a1434746d8e609727ccb09709750cd709ea7e5983f84a97e2f65387515f54c50cbf9374fc5b8db0db14d4fc9b95317a598af8a724a5bc2288b23a276999170ab15a5f89895236c574b30b324a2fc6588b27c812ed19))
(br 84
(k 9 33 0x4f9c621c2f8a1a7e29c4d827ca32fc1464f8bf1366d8910b72f44b85ba1e10f50c5f95a2ac459270ab0b727c8e93312123c4d95d122a68534d11265983f8bf2644e853859cbf2b4b585b8be24c2b4b32321dcbb19e2ae4ec1cc5d8b34cc2cd191c64c48f88b8e343c464bd1674a44f48faba1454f48c91f36c4c443d1f2ea47494a42252292518bb071a628789d1664cc9b830887966b78ab9b6a18a68db2ba4a48f93749c4cc21e5d8b71cc2f89b17e47c45d432c628a6d8b309d49c43ce309323c2f4a35accb2665da62b88b90e61364fd9b11922c478972b653c2eca496f2b41768b92227ec4898aea286bf89bab226ec68baa76122a688c946122ae86784797a32c5dac607f16e9891752c2669b96328eab83093f4844cca19315544dcb195549c28a98a5226e172126658b226c599272524851d0b92662b45d9270b732c5992913a2248e95743c1021769faca1764e8b312150c2753715f63443d7909d16e51d3b13b5d4484484b92864dc5d8872325181852149c49cbca3a16e2f49d8b9342574ba85d9c249c890ad23a94a3e6a838ca12865746895311e27a9d97f2de57ca389d946504b882853d4a4938aa9330a35acad96704f5749396f053a662fd3f0bb2cecf88b8a3a8a71a6e11e24c7188e99645c6d8cf2a61425caae0ae97e1165e85faaa1cc5c8d14dc9398932248838cb88a0a76354498cb176a495b1715342655d1434f4a98a18bb36c6897946459c65a4227a102658d517636c688b7122384b892143c1dc4ecd511e29c1a452a8e2442ed431212dcb393f0b724c1222dc5f24e29cdb05ba1e688a18b592236c9f9212ce5f88789d92233ce308b2e2093604688ba5682b4d51c670858c9bb1e2b4cb47d1b)
(k 9 29 0x2ce1c2598ab14e355332a6504ae9512b29b85ad17554145150bf4ec45c5d21e0e132c458931562942ccad1532f42b54147c1229f99f2c65a4879155fc939290499aa9884c4d508ba864ecad62454ca49460ba4f88f8d526614c4583511a2545e9311469084a4cb1451468f8a7116254558530ee508659371aa22c6b95d2dc50c8c8bf36c5f4a193f2a62ac9b8db4f44ec36d3114328c8f9370812cc9493d28215ac48a113e5c84846a93a54c9f88d14145c5084995a2425c9471212544586a9221aa2e4659461466d89e844a425ba9a0a0a428f93f16e4f42988c94e22c4d8ae97a23e5082988f8b7136a18d517e4658908932c142c4a2e27e47ce1049a3e4889987333a574459434dc28628d371291128f99111732c708bf0bd4ecaa8b923217cad46c08936cb3a862ac9b85e9464ec50c1e95917e1b632cb793a355210a328662c678cb1564dc5e94a26e2425193e2422ca6a86d946624b90a126e32cb31971722f5311271aa5bcac9a917e2944e9671721ec910911aa2e4508d4a424c5530b78b317e4895a19654c6a94926e31a569c22d615a5986713e36c5b87322d25))))))
(br 141
(br 140
(br 107
(k 7 32 0x224652ec3c8d531e4bca487d26e146459572ce5bc9f8bd1562bc4d88f05ca42538713025c4a88e115a1b628c539220db27e51c359571222bcb387530428c7f2642428f8a73341825e89115a2bc368cd1468a826c658a72f4cf121147494c49530e228cb894d19a4fcba9b20d52045b86d15e30c9d)
(k 9 36 0x594cea821b626e639432ce2e2a685499e29c528b928a49458cbd244225b1141132d08276b180621c6792712a2f492b222825b82eb0212216e2fd5d384574c30e135424431d671c41524c93714e33c6a8bd2e64cc398c32869f8a3aa218e36c9f98217a25eb193b24a59c9995115e29d530c1634669210384a0a42a394922a2746197119e3a8cb50c9b95b13632ca69451462ac535492ba54c59d3f3926d4d098d0a55e4294489120c270871972152458c327a5446a8165151966086399a2863a84894e22a24454c8910e4f4a89432f423ca48e133d3904889324258cbc875292708a71722f4608a9163644de9510e632c669a21a22bc344bd18231c19a8faa614ac78538bf30c4d853a864fc2a4a1ace15232c9d13918632c931490d2b78525330c626c5388f2a63546689312a5595a0ce0d1524a995124a1c4a6922694c092713a4846693f364196408204bd5c4c488a89b97a514b28afaba6245944513a534b1939504524610a089d12225848926c885494168420428d391aa2747d099952c08b2848a7224c5b88134216e569911aa32cc70a50a30fa4cc4893a708288810a72b46aaa20a72f44fd432bc5345744094a684c88951522b579025eb9aba5b4b3a3e38cbc8afa8a50c1022751f4dc9f95307b33c58ca6a8e4945783d94d1262f2204b75442f46587512a51d490608ee364a48c71255443849d28c3345b98d1829984e8951361f440852481384275471722f4bc951355210448a92ca0341a9510891246685347c2c97903b94a3e89992614a3c86b14e2fcb38690a92044b8950a72f450c9393f2d621c9d95327a19c5b94d146644b286915625c5ea4a6245053905f8f625c558af0a629c5c92212147cbf8a911f17c24c9131650cb393912e2bcc136cbb))
(br 143
(br 99
(k 8 26 0xeeb28b1b2217613d1dc4e93f43c569522c60ea2e88b1c4176878a61525583b8aa28e11a2589d1b624cbf0199762b4de99f1b63f824c8769c28c6b03f8a62f82e2b282fa7e4f4a09b332269d6d26e21ce301747b2a4458ab0d651d3b0a526657ca99b30d62ac4584892609328c9d8cd0d23044c88b15a1d45585190217c5285558c4702f8e315a3448d30c0cd0d22650f12e10c3f9522ec458ab0ea1f42a8870be658504a327a36cb384b0774cc2f824c7d12a23c2f8b938c2e4c319627a4cd0f10f28e688c5a7e196174ad2dc30ca996315351c5f93d1a24dc68cc19930d62fcdb0c34fd270e32fca3899926b18cd07d1d42ec6b14267c2f89511e14c4c85f9221c68784ccbb19626487a7626e4388b0cb3444cc498874fc60899956156a99270bb30ce1)
(br 109
(k 9 32 0x6b8619825449394310f22c4a8d117a1825085309e0eea198516e234509731534f4a88a18cd484c09150fa6b8d113d43c3c94917a5186b8d622ab885c8cb9a935c5e86932666c3e88b2a617c3589551c28ce307524c2dca50d72ac538bf0ce16e09991e5183d28a2750f24e2fc558a72a42ceaa94d13a43c6b84e9861ae519512442e63f86b0a1544295b133a1465144994150cb6846a2218650d2705f0a34445308d08d28445b1229a51c950469422e82847b24e63c4397a3345583d93a08129a49c7b2a40943983b18624e5186bb360d6288930a350c274bf2ce1422f84a8732a4c10a18fe544939251252048893f19c2a42a4950a91fc2a4b91ae1f43b8a717e2ac2f55114d0a31fd27354144308d710259c8a8a093a0e66a88b08a1f42748d0773341ec790892f4294a10a329c0be3e9525b8a689d14d1462fcc12ce52488933152146718938f64897621e0a350c1fd0f3045386b9711d47186717e2accb)
(k 9 31 0x35433e28d495ac4fd0f2aa51c4b8a50ad30450925252624a089baa225c4cd3f07d114528872ec1eccf15323c2ed272f4a18aa9490a24986a88f27e2f4888c1312154389272863643597211a102a185d8e66b81fca18c12f49f94e15250cb494b132554a89472dc28e16e9f8b92526a88b38c0e128ab19521463f8a513a57c438712864445b8ab0bb1cca88c124e35c6c8932fc49c528bf0c14fcc30d507d14e5e88b12a1d46b8490a116328c549430c122ca98a51c624c88976274a6981186ae8454ad97628e5f8a10bb22c24cc12ba54c0ee398d515a5e85691e1764b8b59861d443c9d14e28e6c91159c07f1461544ea925d87510e2ac6b8c112a1c4938c32860e6498a5222554cb08795a59c4595314e3045b8731565749499a18232e6184586c9465b8bf0b72ac28cbd13b2a443ce10af9aa36450851a223a64085488218d28c5d11168c274892ce4fc4584683f96b12e5345385f26e29ab197727630d5f08d684d1846b1628a2a57f18b11cc10a99167081fca35444454315107726667c20a8243c5159914235c4eca294e25c2253f08929ab39432dc2842344094612e558469164fc238608a72a463ca89aa142a18609c229817d730932fc6b9cb3461ac68c8b11114c518c32863d9760499520963f99b16e4ecbb16335c619431566582f2b193f33a5d4aa8e113b60cc9943224a9a8e16e222534929471963846a9890772dcbb0a113a9f85ba8671a420cb13f3350f0cd2b454d4310f1cc304568b917e454a90b754443c671c62ac494a89220ba29c3587311a4a43c91122a2545087d19a2e4408cf1821c4338bf1462acd913f49c0f6569c2048946448cf14e54c5c8d91822f4a18ab51cd1)))
(br 146
(k 9 27 0x5e8d91121b43b8ad0be1672a2909531322b4a71222426088f0a1a426182f5672b64fd330bb4a429c6a93a1766781fcb98bd2ec488ad1164f42f4c323a4ec2f460aba4e4a6a6e14208950d213424f46798f1865ad490a19761dc9d94929a30ccd1212ac2e28e96515117648493aa64a42bc5b9562864e8a199a286519ae1b213f0ee624519769087115a244bf0db96757ca69652764f44c92932c594ad83fa664ec949271271365f861b1251c4fcb72a6638a385298e1422fccf08d4cc284910c359c294b728654c478d51821769f8d71322b4e10534a5242708cb0fe1c45b8a71aa2744c8b92aa2b44885b9b250ce314308138c3649b8a111a22c4b8a32ba5b8bd0e356c2dd712522865687198e1469384086c9125f89b9561372847185f91e6786699617e6086c85128e2a2c492929c31c44822cad2bce134419c1451d10214a286112998c329c4b81fd7138c558a32ec2e44e8e20fe23c9e93f1562f4a10b935c224718591024c8458cd1562f4408a12ce2fc949a227e0e65f8a18bf23c8e9821ae14a5da1e2861fccb0cb31c1462ed3d49cdb)
(br 155
(br 139
(k 7 19 0x19a2ec811714545798d0ea4442665d95557c4541cd6326c4446395f30c2824cc8150c63cbf97d0bf444254c30812742a56f19e31c9c9c61c6674a2871aaa5bc478ab2422bc5149094e31c4e8cf27a528574b19762ac57d8d1334844f4710e326c639392deb585f8e313c9e8c313a2844d976334909330bb1860fa5f8fe22a478c58c333c2ecc10bb2bc6b84d88f32ce1038a2223c6082eabe2ecd9)
(k 9 25 0x9f96f19f51cae9450fe2746a8af07b1aa5d866ace2945b8c128656c574ad8ab2da2dcb39470cf58c28d510ae94660cb18d52ec1465d9861765748913d1869f89f8d72ce30ca39822ce5149fa8611e26c51ca3149474b397124e2945d8b71826c97a1722f417a29d3f2aa534888bf054ae2608a68f61ac199762865182aca923c61a662923544c8b91022fc9d8a52822dca19c619e0d7574a1955266474810bb2944e8cd16e444cb07f2fc3e86b1427083f9964cc58d5f1162ac4d85d98632e1c27189b28c30c5189ea92978718a32bc28c6191e15638c618af17e2b45d93a2ba2beb18e32665b82ba7088f0e21944e4ad28c558c31631dc998709c62e4cf0991822745b95d2821c4d99c11726746f4ae942554afa7e2926c89f93d49cc70ad1151154455511515a708af9460fe4083fb1a58c49c384a933c444c111d36450ca4a8a12f28c559450f622d470c7182ae85792210215e56aa2286514548ab13663426d4d11e5e45355b2ba2b417f57d554544555114d2eaa4844a5e0772dc979962862b4e119e0af50c658a32b62a46792f2ba3844cd5f2a25285694344453456a8eb89a203d9c6334688c7182355550d91022e9a117563454871a8a2862c6448e351c5246a93a16e182af8a493f50c5e8a511d30c3884e9aa2be478ab2229985553332c2aaa198f27e4bc4e94535c524a399e05d47438d4536a4443a888afa61435d6d266294609c20b72c6cb9491c27049f98b0519b251c4d98b57c38d5719e35c5bd435040a71c260a8e354b68a534e32c38ccf574384659d911e22c2eca12824bc448889ae5d49d8baa8e2f46a8d154521))
(k 9 32 0xd98d913256c4e854a529f99b2fe244879491211a2a3965121444ae9392821112544092145c2ae99939186444a6b4228c2bc2fc911391af1fc4a89d0be0fe6a8af27e28aa683fa225d83f9261523384493f25c2e45089922e6184b8b934451c9495d24245c8f19608f2bc388a9176668999466d85b8b386da8e294aa8b7392579b30bf45c2bc5f4ec1963844c84cca928e28c3589b2fc4991513a1c6579515241c65489d29a5444da7e5746b85f89319623c578e318628c5c9c11ae1853913f2dc389110a9ada60860951364aa84a426c8111526438865a22b689fb2217e6094106115247854aba4e49d8a392f2ce1765f89327e30c14a9f850a8e55ce30c2a7247865a76708a6aa6554c706090e1026b97929c2b6126b39772e64fc5b89c9452ba7194111d55c9d98e1464fcab97e14253870aa61425e95105d35d890c70ae9422045694d1b23047096f56c554bf31623cc78d749c294ae871a7ea1815a8e93b312718cb18e312aa870ac61c2478718cf43c2b5490ad28c408a6a2223a27e719b213638d4706ca3a5f85494e0cb50cc109b14ea995d3446b89d17e31cb68ab1672a5292ee5aca394d27621e478a318938c5389493b29ac086b8d15742525b96528e6243888d29a5ac338a1a7e4c8508a3982d08aa95d6444a54114327e8889f9452ba9c8b389fa864eca0a66176474688cb1025749daa215e2526b8a714728c878c754c5445d9471324eca6a9217f2862fcc127231c2fcbb09e17cc593f49cdb04ea8636c14e49a6626c5b51509d38456c6599e19e26cd7060986938569c615a18638ce109fa8654cc112f63c8882b445196998548cb53450cd705495a6248895d0e15149b07f49cbb0e10bb2a6152538e321c2ed550c363c2a4710bb49c5553329a9c8aa89cae62b671854a6654c4e4e131c534a18c10c349cd945d3d)))))
(br 135
(br 113
(k 9 34 0x292b5ac622caaa22564d398929e56ca58d9112b69691115c44f44895b2e251d5311155cae97f27e4694504cccd2b64f46c9852e228a568895b49fa9a08d1aa8894529e58cad8d12aea8898a420a6a66b69af2e656c538772fe55c9094b22230ccb09ea2251c4a8992ba564b295b2a6514a88b5a2e4fc9b02ec568cb4451f3125fca994727e3549094d15e56c4d9575ec2b51d0af18e56c5d8cd28a4fc998d5152172444518b317631c99a629486585d98e22c4792118670854c5da7a4fcb593314a27c4489122e65cb894919a3848ea7218e384c488f1124f44e951262296678b58c74fc6a95d0a32ec658488479c2618aa9721a21ecb59331766c8bd933296598a88bb19a6d89fa429282cc4fc599a22e54b3262a445c999250d51029f8c5ab6284599492ec15c599461524fca50d126c22e5d91d24224c4c89e8be53c519631a230ccb1251a2a386186895a5348f88117622e658468b94842e4a30d11c4295531322a42ed3f27266811e689a12ca534a3a4a484ad8c897227c204cd12a5c49996722e4749f8bb36543)
(br 109
(k 8 26 0x3fa6627a9398b2fe23cb895d12754c9f89b1aa55c9c94524247432c5ec3445d1961ad3d0894cc495af24e6544ccb34a426d5111113655d31065a66a489e9271ae5d8999512f649d4704eafe49d3b1335ac4f468c4fc989aa24aa99290d662c659453265bcc112514666857d535cc4fc988b3292888b9953196b589f911145354c29492ec4f4a29275441768895124e51c66af613e929552924f4afaa65bc27c5f0d6294296609860fe5e97b08d2cc49c6697b0ce2944c87b122388cb16f2dc3054508f3545145c8b32be2dca9089545331330ee24c398530772ec6a85f09d32c1822dca393f534a931c48449c9e95f30a5445e9335bca289114d4fca497b2a64a53b47c32c4f52913327563)
(k 9 28 0x29a5f447451a3e2946a89e96e25e9c8318684aca8625eb693924e2dcb30cd29e3989794529e4454906631c12756c6097b2ca6ccb88af0fe57c708734955311128609668893ab652463854cbb24e23c538d616e199b33068f859897a929d823c88a924a46a89716e292a784e8cf31c2dc9387f1122b45c8cd13a534548c727c4bd3b1ec23e8885da4a5245e8929a22b697854a9e2244785da7250ca30b316511e989732960cd174cc494af82cd8f28e979110b350c70ace18e4c48b95329e35467ca7a3e0af2cd3f14f56c3587316e28c931ae25225e45d3b06b1251ec5b95d28a4849f8bd13d4e42cd490a619c9795752c24d3113d23ebf8a319a2225d8d72444e95f2ca5c44993f23e4eca48990cc972344c117a56424d451122b4a98a319a2bc2f4bb50c5b449456a3e639861260d115a619512f619c2987712e33c5b93f17a17c59c7b0359a2a184e95224c2dd2127613317cd547c6b94f5ac4f4bc9552b628ca997d28e354a79312d6524ab93922c2cc27aa197658c688cf02e8524451f0b331ca889ea5230c3542e94328c4c5710cf1dc4f44994328a4a42e98218233c8f9291c2544638bb59c3448b943334524988712ae534888cd27223c6096724e4a4639176bc27650d6f2f262cb597b2925f4a285d98e4443b95112655c979732529084bc67ade22c5193d2b62f46897d11e31c94a4a04c89f1665dd4947c5b54d2e2444389390ee5f4978a492f4f42752511f354a886696e49c19e5496f18e3044993b0aa13a2ed2718633470a2e24a94a66658928b30ce244b287310222c4989513e45c9095115a4e4a79311462a432cbb2b633c5792918e51c9b)))
(br 139
(br 113
(k 9 31 0x152484cb0a92865689535e1d45f29a3448f96f19e56c2b44b1b62224e98b02f99a4f93b0ad32d3305b2726a8569860fe27d1d050c8a95b3344e9630b6568ab1b64ec594d526605d3f05b1563382a45089d12e658d507b2322a4b91cc334ab9162c60ad2ca5fa7221ca68d1244264b317b36407f58c3197f1422749c94550c4a89711628614e3988fac6888bd98f2ee5fcb593930e67ccb1362621366595211147c5497f19c1ec21ccb5bc8c8449212222e45588d12222d4d08154c2fd3f08d3640ba5698617e6d88f8474aaa3eb18732ce26cad8208975fc4cdaf0554c44cd9f30e2a65256f0bf5145bc88a721529d8b597f222be83fa9a0fe50c3e9213162ccaa8aea3e274a684f13e0fd3f08f9311fc278872422fc4894129ac783f87310e58c8e854a424449c845a626d9aa5d89989b96344426427a99af636d3909b474306b1a9e0f69083d8ad4c42955b1116245b49e91e0a92b44597b28a5041ece116b23ca793f1b64751f0478734cccb1892722b446a760a915a4f56d55c50447c99996474488bb464c7)
(br 109
(k 7 25 0x17ea194d27224c618670bb2cc2eca713305fa669ea221664b8aa91e53c2a55718b13a6689b0a915525ccb11922c2ed2708f0b944429cd51335cc4498b15653c4e93b1365784ed310999aa8f8cb2922668e9271368a81cccb12e30c4787513a2bca19111224844d92719aa582cc578ea49c2fc8a8a71aa53d392fe4ec9909e9821768f8609162bcd71b32325349d9572e649cc589b29e2669c98e1331152fcc111231c4d94f13a44563)
(br 77
(k 2 1 0xbb2eccb)
(br 101
(k 8 27 0x13b0812b2534549272cc90a7631caf84f17e5d8612ca22412f514574e11122a49397624e5145b14e1b49094f5ec9c8259274546688b13d24c2a4a19212fa4549c8d51563349ba9624e4c4a19375cc24e6098627a52d5712733c23e27c67a3a13a569710ea5bc5f8399aa27a5acac856a925545f95f2ee5344f8b4a8627a8887d2ec126548cf17e27c5f0399521d4528bf1c41d4c31191aa93827c6a9529883a91e0e647c4b9560ab4644649d33429c8894d1562cc6788f13e9b88c9311265cca1911075304ab87133e30c264e113e4ec33d274e427c3a84f9761769788c95f24e294ad09f4dc8893931d33)
(k 9 27 0x12f19e2a43851529a5b44f89914e25e4095909c95e2ad1116d1c24f48c8ab12e47c5f98e14b274c98a927249c9f8d550c2723a8d618e15ea587b04b2accf9262323043051d26e444d90b326e2bc2925985720447d890ba0b35ac93937046a1859a9a1662382eb4616653808a20b422bd590c71ac56553272294a49410ee888384c150c548632762bc93850d114c45ad670bf17a8c888888a7a9c82fcc10c12bcb184707b1dc3584b4dc0f69b91f3522ac938609312b68899723211a5e83f25ece82544f4812cc6713d2942fc204469661ac668af0771fc2043314e0c65584097a294ad0228ad2cd4d14304b0e6b588c94e4e4a6824a22222579270bf4ec26e5995b5f4239aa9985986a9024f450d590f62949c8470d621815a14a3e51447d3d2aa0eea685688e4c49c860a8618419ab197e2ce3987d24c6b9761760fe6085ca222fc4789d1114dc344cd0a56842952715e63c5583845d5f4294c71435942762ec57857a6e49d430ee2fd590e15bc678aba2a2869c856cba9452928c93d1395343182b4a52342fd570b349c2cce114b28a2e5432b209d17223d432722962ec7714b2cc5f53b1562861dd4d11955c23d273043045f4bb0ce182478c72769883b870a3e17c478bf0ce2cc9c85da865ed114ccc30d91664e48b)))))
(br 147
(br 103
(k 5 19 0x121494a993123253c2fcb318e34455d1d15a5ccad88f186999391ae51c9e93f)
(br 109
(k 9 29 0x35d3d32658c5f9512724fc908c31291466b8a515217c3888712e2553d266244a8899ade32c6889b02a45fa5227d7b0c13445ecd713d4cc489510b95743c912444908659aaa184f4bf4ec5f44fd3d2cc55d150bb2c698899aa61432fc54cd716e4f45589918e32c4d94f4641722f65b84712a3546ba8652c54c254948a122a1dc14422972608bf90e5182dc9f16c54c8b14a0c154cab05188714aa199619628ca917a2fc27419b5ed432de57c1ad4727e6088b15633808d2e4c127c5f8cb99a54c8aa662860ee5185b09f1fca888b1432fc5e9221ae1430ea6093a6183a9472325fc5f91531c32cbf851a52454b7a7619606893e3f8bd0ce1e44889514a3a254a861dc928bf11624a639510a653461a3a0671224e9661aa2a4244c124a2844e93d0a92fc13a6090e2945fcab0ab35c4cc7705ba863384884e9724a4a89252a65988b14d30c1ed11054d43574b48ae9413524c5992660ee928c71310f65ad8b25230abd89da7a444a32ed1f)
(k 9 35 0xb7a3e2b46a97d30a4dc2ecb30d954c9c89b8af13e54c6b88f0f62a46a86d2aea18a99360c354c2ecc711e2a46b8b315e51827e5d858d1f574688890be50c54c8f2729d89b1ae3a8608632222dc7f0b30bb2f4459251361ae478af0d9344668ab5444e44ecbb4a4a394f26227e24a9da7a63c2ba8f8a30bb54c978aa89e2fca385f0bf23e6387f0b3344ad94f1ae1664daf613f1462b45791906d47c479532869d89b0bb2ac8893a17a46426cbb1a215f14d494bb23a23a47cd90b191d50c97a5223d3b11f35c47c92a8e1764748f95653c98a421192ec5fa2a1392225188f9565548c94733623a5544946a8a09025f447d1116e54c23eb19a91421dcbe8b72be5445bcbda4a54d3715946497976146a3a4223ed585183854d0cd634cd9510c322454cd50bb2a43391d03f976568a897a8f84ba3250c5bcaf25e1372865d91117a55ca88ab16e51c6197eb589294d4ec4e447cad31a4bd5b0a9a76232ad89c956478888a8a4a5ec4953b15158c8c94708117e449932ea4bcab8c194725ea188f5cc31c2bd7b53c1732ed212322b4494bd28e4e4b29292862fca7a620d931a2228aaa650c5f94723a6893d4cc5541a231e2bca7957485554cc988bd0f64f4bf89ba7e27e4d88b13b5741fc4dac651c6b8999562a54b0a09512f49d92514d07f50c35458d3725e2f62754311f31cbe8572ec5ac63d6325e57d8b1632a231c97ae6266a784f942b69762fcb58a54cc4788b0a61766386316613aa78d52e626d5513752c13e8fb36010d3750c8898f2d62cd1f5fc1aa8f92f35c61a422a2b28608ce56c1a116ea19110c121c50ca1156908a19ae354618a19892f44c95b1434ec97a521574cca589538a6c45295f276354ba83fad68e8a1a722b427c19a908d51862cd1f0ae184638ad3441a28f8ea1512ed3105da769e85e8c7454cb)))
(br 153
(br 93
(k 9 26 0x568a51b23344fb3a0fe5491d58caf8bb93e30a908a1b4e292a885983d95227c2e82f92657ca88e63425aca8b166a8525512f413a1c6549aa2ac5c96f1426d85ad3f2b21dc9e9450cd36cd48cb14e2845e982165242d095f2d663c5283988d36c59b2612e32c4757759c32a2f93d19e2fc3b8a315a5bd9f0c11b52fc358770be25c90a7615a484c306d93a17450c4f98230c528951211f45e8cb27a2ac508ad0ee5b8498549aa28c7088d09230cc719d18250ca894109319b204b2a929782e85f0e309095526258d6b17ca883f1461ccc989f2b629caf8b39932a236c71a326a93b54c16e6d8912a238438c12477224508b91212cc9f8a8ada4f44852f16d2a2568c287089d2b4978db2b2a4828ce3152354b886a8be4bc9e8ad166a182a450861912908b315a4fc2b56d0a1334c109f0a92422e996a68484a508912e284c10a51b655890a762429f8529c6524638519961b66a86d88d2a631c558a52e42dcc315a18e4885bc8912e14a28c4b8670f22fc8d13e2e4328c71222849d0398f66945ed3b1b623a36d43262598245a52425ea4a17227aa99371c631c978a68f6354a495b2821b624246aa232c0fe4fa860a5284b70a109d1f4e10b98a63849ea7e2f6568a49211c623467cdb18e1c29f8a4a622548a96613f3846c8b92921b63b8488fe31c4a8b32fd11)
(k 9 24 0x4445c4730d62ac5353b0c129c67870ae24c45f8bd22a598599a214358d190a35246a9222c64849315329a16e464d127e264619c62ce3f8709960911ac2cce127623c6a85299611aaf8618e225e8c85c4cb2f6454b731c484658d163407f2dc518c9ada6089d286544529b61460775c4658bf03f996558bd18266c1cd1527c1fc7189127a33cb598e4bc5995218257ca18b71b65443098119613a52a4a1965346091516e4fca993b306668a69492f613a6a93f1122e26886590229c3345089d242708639c618218e618a30ba38d2507b19652868a860734946a8b30e233428ccb22a50c539b65441b63989719a56c9d8ba98e1fca883d91207b2dca59c64549f1251aa5ecb69430753444486122a544719221715349286713256cb394927e544a09531250e2bd93b36459450ce317e1025c95326e1dc4896b22a4f459952aa84ec5598e292658bd0e1344a182592e102d089314930c54ca51251965b8a9a2216650c63a7e18e4fc31ce313f5ec558bd1a2294670a918e54ca18cfad62d67191114330ca88a6b421c25b87194ab88618cd1c627454cb3634ad0a2a5e18ea68b90c72ac6a861863996534c10cb19c35431ccb29a3982ccd12d6bd8608734942948c8d96142cd4303d9664f82e25b982a58678a72a431ccd09b9672f668865a7a5441cd4b29a1525589f33e0e6bb9431463f8558b198e1b25997a16e0d931ca18ad5c4e31510cd5ecac8719aa5b48c866a861864984a9529f81526aaf65b449891186494468cd0d54641523f94f0cea195136d1d))
(br 113
(k 9 33 0x5c8a9ac65689d24a0ec3987d1632e42e4d50ee15427c7109f364b889911a5196707f22a5b87502dc3a9b22a4a30ab32d210344cd2b48b0d124450c6ca3a07522a2746a9472dc534ad0e69f8334b914632ccf013d211aa22d6323a444bf0d90d122cc30a908b4fc6592a14b17b28cd916e2745f8c315a33c6a96f12522cb309f1461ec478992de22c658cd1662fc619252226d8a1850d632d65bc5eca1a7ec593d1634dc58ca32ce2b49d89d85353b2a25b5211462a2a389da6e13ec984dc3d93e5bc2e4514a90c2bd8b5a7e2844fcad1b2a18c30b1a4288a92152684b709f292244d08a19669280b317d6b29a444468a331e1fcd52de4ecdb8a119a4945288b18612e56aa615a32c2b4d54742a42a541116204a89151692243545d3325b43d8cda524f45043f93d2a25189da8e16e9293114244450c5492229ab383f85307f5bc5088b186a99b65d82dc294bb32c5c89f1521c45185ca8e51458c508bb33e684c58db3264c4c38a3163484a497128e1fc88a9a17632c51ada1464885493b2b42ec3d94d5cc4749e98f12664ca494735e5accc98b0ca5b4458914fc22cbd8db28a4ec298e111ea984e89dace28cc39492e262cc988b19a4dc5d9732ba244a9a32494c7)
(br 109
(k 8 28 0xd50a289d14224d4d14d2a4af9510a90f22744fc2a4873054302fa86b48a694314a274509512be248a68509522e8509a90bf5447f0d71ec9282983ba765b85b9865d82a6a68a18feb79291325d4368a1a4a286c587133464c5d95f0bb2a4409292ea45850c5da7e4f43983fada59c14d5f0e253d1101596649424c9f12610c688a13042e87b24a444c588c87f35c1fccd0bf1c410cb713253c19a861cc4ec8b2eabd8468b73021cca4971156544a38932524c42322dcbb4fcba9252221c4368910a91fc4c8d519c4785bcaf93d17651cbdaa62fc54d192ea29a5b92531c13d24a31c4f8b72ec888b315257c3994f2764a453af623cba94d28c2ba50d292d64fcb78ab1731cc498a698654ca28912220aea7a4ec9894622c928a6aa62042985ba8a14294845b362e288830c7f17c5582face2aa4785195260835c1ccb714e519aa18628cbd09f29a344b352c2a419a30ca898b52ca316e464cb)
(k 9 26 0x22c534c725e54cae8bf1465649089fa8635c2f433eac85b9431aab78a1aba2b45fca30b75343542b259ade5cd6b0d5554484c32f6b588b13e6dcd09732b657d2110219c9e8a30e152456a864a49782f96eb1ac65fc8a9b73425a4a28c316e336978b1a425348c98e0f658c5bace1651690bf4dd6b29aa489f16e49460a3a1432dcce8ad1525345994a019cd52ccb9ad630c4752528a4a452a7e9d86193f54cbb03648b4ec7093f1ae4845ea9615d2c65cd372d625c6388b30e59c9f9450a34a5470bb4440e29f9260a74fc5686d13a5243352111e1ec518fe143152518b30e633c3f8e133e61ca88b72e259c13a5b8ea35c49945043a422cc888a51022745185bace146484b4945051a76b18a131e4454914525e5348896b12e664b898f0a659c3fabe0b750d29059a92ad89eb161aa499760d398eb591625231c5699f2ce1d4c397128a6882ac5692612150c9e94914a2b458d371aa5186a9c22dc24c3f8a917c2b53b171292398549492cc50c598ea0fe5445b94935d4b13d2862aa15a8c98f2b253c6b89f0e22dcb31260a95254b0ad2861ccd105692688ade24250ca48ad14b1453448b30ccb))))))))))))
(br 103
(br 139
(k 9 27 0x1b68d92651cb588f2b24cca0849d1d32c408a0a9a23a5285094d14e24cbf9471c22789c89314e274418e69e8a0a421c2968b98ad47c2b4a08284c3a7a8e95913e5c50b04fa266a84b46b0cb27a3849d8bf14e9c8d50754841c49093e8c82fd1b0a532d310478ad0a74753d25a30e898539b631e508c398a226b9a0e1133225845fae21228c8a2aae2e28a85fa0a14ab190713351c3846a8c548420e47a7612293852a6213155c9992d13e0e24888120e5344689d1135845849932413f4c4a29911c2264c390536ca497f24e51c90a361c24153d1711424c4594a696d17e41ca0846557196a298926248852a3627c338629922624f5150b31927086593f0ce9688d9312668285a8a5355393848288d09651c969450c227444879102282909131412fc46cc903992e8f8408bf1922d88d8bf4545c85992135423d072b4a92220a1262569050b619c419390fa2644f44b88589911a5687313116c4152110629c5291e17288816c8f41c41c49d7356453c4b89c9b642d1f18b20e8c84785b0a936c838b944c4448d82853b13246c479570b64e43994f23e6bd0714e2944b9262b64ec41883ab24448591327c16c11d1b2225998e27627689888a4e53ca288d2a615a5291d0898a52d6505392642951f11314aa689e91148429c30898a2222445a0a23e23e3d9aa2fc18a2cca0a9e8d8a384f9aa4145f95913d535190670fe16a3c98718e13c4f55328244d0734c44c59c4789e9322cc448ea0b631c898a521627a598499a620a5589f14e27a88888a2a5688da3a26264885a3e18131447ce111a2a66989ea42325070ad222324bf11d464cd)
(br 130
(k 9 29 0x2360a35245053d11a2a4ac87d2f2514a684f51b1aa9c89e8f6545472a60d515259d391474cc59c713625d4c485fa8217eac8438d65344e58b27a8c8b396612b1566a83f2364f51517918a544ac87d2a6464bb8d52822ccc59672661ccba94d4743143ea4a2721394654714e46c6988711b31c8f0a31aa10e8d8b1a4aab8be9752ce4ccb18c92222b4a28a129a9089c88f2a2464a098914e5dc889611a228e9595729245423d25242988cb12b1a62660212ac18e88ad612ec7a56628ad166514a69411394f4c385994e21c2924e52b17227ac79210f65088e92536cc189eaa608ea56484c52e65049ca8e12b32c6a88d242534c49512923346987b59c3148893924a4cd1308da3a44ca495329660cbb9572d6484649155e444c568c728e2728d92123d252921ecc69632c232ca59393065ac509531722046888d15a4844457b3125344454728234d310a91266245f8b311e1525691314e334a8856a629fa9e14f46c4f5250b5b2e959672a653453c699aa3343b89283154f1569599b2325055718e8582e2aba4a2162a625c8131c498db15752c36d9704ba4a36cb699224a31d330ad2ae42d770ad15e4382bc974fca28858c72fe594bb94519228c90a3608946c9f9332a65dc2fd570f6334529a117236d411572d69586393d5642e212e9593d28258d572d661c3984e92b28c27c4712b2bc4384b88715e568bb8534a59525a45690b55c4383eb0e6499615e1966488f26634c488cd18e5645ad2b59c2b29e93f47409f55ca5a4a564a08cd15e3248e8d32564cca98ee27a16d27e3851b2ee5445791d13e568c92f24c4559192f63154704995a314598559122fc408b928a0e62b43c8658732bc3d8688812b25343d8ee21c478a31792cc524c52a42ac9f98f42c4acac8b318a2445056734c25d253551f)
(br 133
(k 9 30 0x9f8872922f2119475874f427e5d53b65c2a54513b5dc3552111d1dc548a70a9594558b528c5f88f1961929f93d2a65343b9213221928899b2329889e88e8bf46cd3028d311965644392e5ac3b8b322247490a8214b4445a9191aa5356708a95d2f65dc6a8a72c64fca2a9e2d49093d23266c2a4bf17d34d2b06292127a32c4391b0f236ca496b2224fc2b5452c6a782cd255c446d4114524a6bc359211664f52b336ab8ab85fd2523a1fcb39632ee5354b1575045f52b2321dccd064853a6258c55ccb851a625652b0a534c4ac8713b4744454128a1669e93f53c494b906497eb388ea9a12b4c453996b48c7062d2b2622cca5141324318d111e58c5085594e2e45049296d0f254ca7895a3a4f4cd05f94a568b293a12b504c727e2a415a8d96a13d5054d05a97518c2a4928c929438692a6218a524a7aba282cb89e925276958474a48a946c7912b2ea2b2315254442b54d0b54fc20c5694923d7d0c512517e2d4a687b11e9d93f3552709292b22224a17528d1111e9d85852b11223d411254f49fa4e2c2bf9532965ad2d069a9a2d493893a4a122518570c3a4a8e9970a310e34ca894f28a464d51671dc4f8a585699658d570a5aaebf8ab893a4a648b4aee29a2a42a4b8927192928a59aa34c970b4a4a2829398e19258cb885954b1aa5c52527e1dcbb97f1a6122638b1a4e8d8b593115a3249694129e4744fd454ad1f)
(br 136
(k 8 24 0x9586288dae634c68a7a236b494114f544294b2aba18a90a9e9e8ce31c3d97f17e2e4538ad11e18a9d8631a661c89a5a12b2bc3f89598a6a869aee18a5444f862a7a31c4aca72ee60d1506498a61cc18b327629cc486310e928545152d22a29299133661cb98a7a3670468921282534aeaae08728e644359c133631d2b0c659c12e929154ec8d8d3282a484891529a3344e8a7a922b45096d2ae574688c94c40834744885b11d2ac47a765cc3f9132ae19a27a8a84f8ad4953315124a4e89ea422421fd4109111617257a5a0b6314c702ca5a204ae9912e65f4bf9152a253492840a4261c569772922cea09690fe31cd341c44c4e4a7aca48455d4d14f58c5955b2665444185295a56466489a8e2ea958b3a3a2ba51c595312f2544ad94d5dc29a2fd3152451cc515b23a51d3b05b159292538cd95a14f4e4ab0a54cc478528c74ec4b4c51aa838ac88ea9e58ca48bba5613a6d8c8a762ca5f4b949527)
(br 142
(br 131
(k 8 29 0x15e3a8daa59a2434b50b3a32a48a3a7a16ab98a585b294385691aa2ca5a51513d58cac8434a3296a885a88a946a08d99160b53851b1492a26688691a336324508ab19a52d210a395e4846a8a52a23189e85094951c3e98b21a504d3086a8e30a9d89e99a34c5a9211aa6286890d11a32ca894118a6dcac8db24219d4509129692868947192334568a129e484484c5282968a784695e34cb388b06895608ccd84f14b12c3583f1b6a384f4af21c28d8f15915e32c21d7b5dc545250a095ea99631513351f0631b660cbf8bb9a63f85087b18a3443187f11a56c5c8a51320fc5691b07b34cc70ad8ab2bca98790f62642b4a311658c3684596a3342953b0b50b5344db0d31566286d9721a22825599208329c1a2419af28c2387f31d27)
(k 9 28 0x2d4398bf15a4957708c8d54fc499491af46c9089fa1a1675848d8b34ac4f48c8ad2f65288d91a2364f4c509749451cdb2bc46c4fc773343348d866a4a5388d98e0d52bcd30464731c25ab1627ea989e96724a4b43392b18eb189590e0528db4e5192ea21ca591b2422329f85a9751ec958cd11a1a29e8d31472b42d5254ec5a57918e5c49728a48452d772b22a299892ac24b4a085fa7e2cc4f4870b329ca495330623636c6892b1465eca8a7627a2cd4d0d34e41af3853d342484b294d2a21f44c9492c25cca092d266a389d92b59c2cc62824ca359ca48b528e5e4d509915128c31d251aa2d4a68e11a686a9e02395e5186a8cb344354870f62f6598e39562e42e5211a614a5f85298e3340a528d1936c63c868b9a72a7828d830d65ccb494128e1945858f2769e8ba939292224969511aa2cc5f95a146648132cba722ac244a527e3246d89713932c9098a10d30ab499133661cb19772763345a8ba8a7b622949c8a3b3618aa88b30fabe8cda56316a08d517e32468a3615a2a2528a891236c2456110d3245c8598db10e68a4a938bd8bf1275644b92b18b52c2ac7b17732c2ee49ca35442bd530a89aac78528a107b2d4930bf0d149cad052a4e9286583c946628a391a0ce4ac6587b3842b44e54707b354529a60973443697f11a2a29299216a5cc51cab18a1ec469250ee2e45f9b612e2b4c71473351f))
(k 9 31 0x20e15ca386913e644a49611072649097111924ea0883aa22a2324a113d53c152a7a6214a4543a8a119a29c5595123c19246c9894a19c479610721948a98a26231441cc923431453c994fc4e42952d102534469412964544b8bf26648559086a3635446d4714e55c9394514d24e1dcbc8b31530753544ca724fc8a864a3628ea2a3227ea48a78f611e28e62a7a07b49cad4e4b396319256cac8af152224c89692c216ca88ad292284455331474f458c8ca4e22a464b49610fa324a486b2ac52d4513927a514c50c5192274b191329651c4989f22a5155d02196a49c638ad23c4548da1a838a38a38c546453cad14e908a392d27229cb499104195e15c568b314e1dcbf9450d666d6727e146938cd27a9580b22b4a549c49d3b2b616a908af2925642b4b32ee27c6486d8c92b64849ea325c45754728a16699849d134b42cd2b0971b644d3f1390b196a938cb0b54acb893f12151c294c92922cc4e51959c4846a8cb4342b45485696a23c2645b0b548451d272f623651ca6b1e27241cab11315a3d82bd1b1566a8908a91b665852d6b2cc41d591672ee514a593f272958a69212262b4d30593242b4cd47d41384264324c504d49c8c93f0c524e4649c90729525))))))
(br 109
(br 131
(k 9 32 0xab4ec8f12e384a892108f55c8888319252ca994327211e24ca192e20d3b1722d4504c70be0fc658a71174b4a287085daa260d0d12d21c45d732221525444d9432ee25d4b1172acab8a893d34e60cac8c52862ec968751aa12e09ea089e98e5dd1711729d21055941192908fea7896a2a13b4b4a0a32097534a08628a54b4b489909d94e64860a7255c2353d0ab1fca98e14fc55c8898914f20c23d3909e29ebd87713b29cbb8a790e1fc4d9514942224b81fa766dcc693913f12d444ab17b33e4189dafe12ed38a798e5dccda4e0d51722649c84e992594a08e114224a2444b98a306469514ec4ed1112d2923546696d29e554cd89751c4b5431413069093e11e4f450ccf843aae2d4d387318e2aec59670d511e504a1a9e1763b89327e8b8a393e1c231ccb24e28d1f04d96a0488d65d8c294220c9f24e18a5183e90e12e13b25c9f13664826cd50e621c3f1c21764fcd10c514c1924f8ab5fc2d49f99616a2eccd0494bb25a45d4f126464318a507e3245592727e5385d8870e6176324a31365fc4684f99a59c629272e450cb68a523258c2587308e2d45c8c513649c8b83f31c504928708a514216c6688b23651c5184b97621cb98c913e34e5c89e29c7b0518b567cac8d51963344689b242504968ee0fa28a25c9f18e33866860c8b97632c649af1392ac28cc51724946694b53c12e24e55b062841c53d09754cca86322e3849c8671723353f07b31c4e49293e3f81fcbb33e19cca85c93e60c3448d07e0b64a8a11262a69387519613e5445457711a49cab16b31c286528a12e68b89f8e62d4708c547c28eaa87086295527626c2d4629c245c4f2e62d231868972a796b07e4fc1464b9761dc176439562e62ac9f9632761dc673051d)
(br 139
(br 95
(k 8 22 0xb1aca27498921236204388439272368598917265415249ccb02449950d390b5624b68a1a322ba4556304894531254963139464b691e052a628da166554108c95214a15250c992664891f2624844089d41411323e484a9554450184a520a1c4ca89522a5484d18a6484e46488732c3f8c715c264988912342428297607e1849087123e45450cb527255c6592d0ee1cc418aba26464478ab354354558a744411b354859121348a93d18a3245c88d1262ad1d2665d92d222174399392f620c4789318a2e42d4990bb2ac22a3e88b0ca314a90c918a2b8a0a3209d49c498b513210e5488a1063250b08f1212a48d03b92e286498c910e2345d8b9474c1)
(k 9 35 0x1799b2725cc216a192117cb18731360a932c9387f0cd4444984b9322ed4f065a624ec9992125a2849e91d1162ec499392222e4cd8e21763381225a8fe6a829c7f13231c470c7304294649694c44988d1422e43887b132474968bb14e4e488a9e35429d6732e27aa491528e4ec831334644c4234a71964b4998732e64644989907092e5489b2721fc48488829ab985546cb2888a6266d3d09cafe525150fa42c53d2d2661cc4d82a4911023145090b0ea658468930ea4e4c1139464c713b3540f6639390ea5286399a4784b85d93328a464a088325a32c9884ca722948f09749c70c998971fc3058f13b67c6aa260c4afe5949098e4b4668bb61c1aa1aa9385a9824743593b25c1ac710ce1aa5d85d8b661c5085391e14a6285d8a72344982746288132c6a8750d52ec498a132426c7f04888332c0fcc9096304458a111e1ccb19470ce24c9d87f1364c85aa723345ca7e0ce22a658c517618a888479aa20c6491d02e4e43f95616a13153cac85f1c2414529133065ec635732e24cccb083354384c511a24c8d83d8d522615c999764e4304c92221763f99b0ce18a26c5291e12e11e529111264e429c8309d9422d98709716a608c931c32ccd0c12765045294330e19c6a93f2e412e5a8171423543f86091e5589e1aa4ec9c85f24e2d47705b1731962646a96128a46c17c6592e5254f0fe2ac8702da724c49092d29e244304830ca4145094509931420c2393a1825c91d09932c28433093294304b51764cd1f))
(br 143
(k 9 32 0x1acbf3043f8d119a5cc628b916a8e8468ce204418c914f1960b6a193331e1c4c70af2ec12c9f0a590e4fc609561274747712749431c3f0a190e8581964398e3d82051d2ce5cc9893332e0fc938c394331ca30c109f08332d0b55c4748588324a27d530668c702e95e6085191a0fc3d89f282272a88e127e8e849aae314b890b28aa38658659390c750c418a39461dc928344af49c408488aa42c628658fe0fc28c9f47418e8e8f615e27ce11923a84f8c72ce1dc488af26615e9e93924e27a42d4726429ea09270992d653cbf34e1c42fccb27251cbb8a11462bd1b0658bb0c1216a393f384508a51561569c8a324a2043a84f98a2e25f91e232122388d104f98307e20452a3a13e5197215428c7f11d2d451c439823142fe55a4e0a24e88d0b52645495711e6a8504af0fe314198672e61765f8ab12552c6489106d1469e9452a62eaa393127e4cc1962fcaf0bf0ee21cd50f6b3812c9f0a319c27c990d61ec498c591e67c3b86aa26146668730c921c28c7509f2442fd550d551c8daae3361ec55cbf1961922d94731d05)
(k 9 35 0x13f09f96a284468a92f6544299434ec8585113611d4fc4953b53c4eca51961dc3f88e94e15e2d54d13b1d45582a4bf55c4e4998cb0a74943b9572a6534579321ec13b13d4f0be42ca30c111d28c9d9332e66dc5795723242c339c20fc8882bc45aee0fcc59d709e61cd3a9a60c7089907551cb195311111626c5a9631aa2f8c90f628c970d522232cab2ae67c2d82ac4c9831fceb98f09e58c16cac9c22862f9870ae54ca394e34e32c1ec2f9392ae32c288990a61fc6a88b2220fdaf30675c2227095723632cdf94e15e2625189719655a9e070a8e29c658ab53c8304b8d52bc304ab4fc08629c970961322386b2824441dca309750c298608750ee28c3f18e67cab85b1069d89f94f42c0ce122444ab0a6c193328646c5286095723613a4b86b0c920c3547127a50c2ad1114a50453a762aecd82eeaa8c1a3229d3b15566c4f5412644950b10b32cbf49c0a316c1796750c2f83f28a5cc3898f13244c9d9190928324c10a62a452841a36464355252229d94f2fc3551d33632c4d8ab1462842795315329ca694707f38429e1412fca38a74ed4314769c658a33362ac0a525a54ca3b1a11c928c10c16c463a8660cbd8a31568e8c1a3657823a9e9832f654caf22217c6385b63c2fd1349c1825fa1643812161cc74ec4850b1962ac578a08ae35420d250c74e4238bf8ee31e4389c94e4448f048a7e0af4fd1b0ea2365d8d50579aa4e4a6a6617e4e54f0674c48e84c8f633416ca319644490a0a09724251853a4a3546591115e42c9f))))
(br 112
(br 139
(br 79
(k 7 22 0xb08a94dc4888711625cb48b5a266585d91e3344a8b50a916a5144b8c923a2544588711e8392109d16a5ac4b8c50bb44cba8990e622c4a9aa13a598334cb2b44842eccd82a9331eca38674dc4dcd520e23c4c8ad116888838890aa32c830ad1110ce1fcbb12a2d44644a92d1422ec8591d2424149c98e18e2ec4716623ca711d16645444d2d23e264ac8cb09921c44d1121614744cac8cd09b2b4859114dcd3)
(k 9 30 0x13a23c0d32b44f047a7a44c9b93b24e2745098f14a5d86a96a42c648c51262cc54834cb593b53c498a519651c628b52fe2f93325c1824ba7e1962582aa4a847a22354508a50b34142e87b0a932c8e90725c2ed1304592e438598a919c1763149990725ccd88912a24c5a89e334698ae0f62cc258571064dc698871dc14f354bb05d95a699570bb4cc9385998a4fc4e8a919219c4c8cd2723f83f8a511a26e5d84f0bb324334b30bb15c67cc102dae632c5da7e1431829ba1626e4e4a788e0b6d780c64a84785f484ab85b2666089f9661e43049915a1fc528d11961823d90525c11613c1992d08e6bc5699b0f2409730fe4e45d8cd2d420ea79371961fc8713d27e49820e42d3d10ea790612621c938a78be102658a12b24445288d0ce42c598571326994e1432ec3045d95a314668b51920cc5998b2f642c1664b8ae51c6985988724c2ec7f0ee4e425a3e05647f15b18d072d6aa94304f32c25d8b28e46c5083182d94a5aca386d1064b4908a39022348391e1371ec53ccb28ec785288f3142363147b2ec53c2651b23a464b302d91e17626e5dc7f4e496927242524b289717658c4789153c4184dca741c998f611e53c4b0a728418c8383f0962546289e8884e4b891d1964dc27a9e2944db5e07b53cbd81f05fd071eca708e0bc26c3f2d61a69d86b07b25c17c8323a13c53cbb13732ca3b3e09e11a4447b14f29c254b305e12a1f89089660826c991826484b9af0c134c1f87323261c930548b518c32c6091e2ed130b511d0cb484970b624c538bb16612ea186b09e61c698ae09723d0b0598a914722a8da9e56c1791d0d642c5d84c8fe32c1f84f1424648709718218232c5091e2d45989331651c4b50b192216358bb47cc7))
(br 131
(k 9 29 0x16a4cc19231eaa8aba66545412965fcb295d049a7a89aa6514b1855a2a4649c85a8c549c62cb394b2e6334cb98733e5fc8896331e5f4649212b649d1d23605aa8252cbf9390af49c8e95667c8db06055a7a56ca29671928e8cb0ab2a46691b24e9f8a69532b60c9505332c646c93aee2825acaaa8258cab93f09615ea585b1591aa558bc8ae44cae9825144844f51d34c5286093f29c47cc90c927c584c50af18a525391551554851105594b2fe909392361e4898450ca11d2bc871a6294a289f18c27e55a6615e688a18ab29e1dc3e8a92b255c479333354709f088aaa5b5470f64e4a691523249c6591b2ba5149fa6e15e27a3145f4c78d128c4b84f8ce19a3b8632c6146648d518215e334a2a7e8e82bc4fa3a6385587914627ca70c722a2f813d1d18e25c5b24e24e454c791e0b524c538ab1525645285f11e2b8554c71924546a8d121a14e1565aa3a18e2f8a91ec27c628cd27a5246a8811a256452957272274498c718216cae85f11e8885aa2609531486864952192538b5292354688c1086a32a38ad09ca2a8884549f2264e45798e49d330a38c92868c8a727a2b4b195d2aa4448aa6e15231c9c9870ae2546491319a1822bc4794658cbf93746d3b)
(k 9 39 0x2b450d412565ecad89b10652ca68bb1320fc50ccd14a2964782826695a828d30479766888298a1aa5aa8e2b2b0847547296414248b54e4519332bcbf87f0d316a1a65d86712e3245993e24e859570c51526581fd0b1412bc6309992e3d8c7a7614715e59c938d11923051f0e61164989b2c229c9c8b32ae32c2d8632765cd3f0224519824545d95e484898950fe272438608ba24c4b961102294688b31a633415e4393b0af48448495ad64fc899aa324334ad16b0d551d050f615e61c259a732c51d57060a765388fa16558498d32d652c3191d1465cd1b027a564e4b397526660cbb87b2761fc50caf44413e42c2bc398a114a3446489916682a3e304ab9612721aa1ec8595619a8d8cb14608293e32d1f182bf94f2224ed3717f1194e42644d8a118a294858b344442c5d92b14c2e8a78ce27625a4f48297567c3383f35e36626c3390b226464958995fc2e94d2b618dbf282152658c12360c12c68591b47c32c570cb30eb584991e05f53c42c9d9a71124348c94528228c9f08e34c4791d2d624cb9b1e13b4dcaf11b14e28c29c16a278af3044c820d1b2d65a4a9a3e18246853a3a25c11e29c8e95729a1ac339771524658712e4e4a30a742c9305b5fc2f828c972821469c91f1364f84ec9f20a12a4e4a693d2422ec60a2246d372e6a38b182163d91e55cbd97f07e4b49994d63c2585b22217c649832a64ac9b9bf0ae474305472725ccbb88314653c57a4e13e1110fa55c7511e47c8d9390af194c79372ea1a24a8d30a325c4aca111b41453c9b0689465285293e1462949928a13255c5254327227c304af25a514a951c4447b16608f47d0b1964384dc6584f9324ac5385fd374445aa1624ca78af2d65cc419391fcc7)))
(br 106
(br 139
(k 9 35 0x91077156164c90971a427ca528e1cc22cb90b921c51caa9432266896713f09b53c488892321ec8f97713f58c9d84b13a0f60ea9083b92223c338648ba1224858307d1c42048907d2424e84d9653064fc4791912a2044891f0e2224790c553c9f05ca42c8862890a22254648d1137274408c193326cc385b1068992703da0a26e5c98724e19c2d88312a548549050ab3248f8d20fe28e54ace5251f22a464b689b0fe58c1d84faf6644b295b29e28e47d410aa23e4496b23660cb3883a5a19647d1309763c19c8f1554e49390e12e0ae41d130b62aca52ec31210e969392664ec2591114a2424eca7a8611e829765d421d1327e49c858c915627cad089089314828812ce13e9085d95a2640c553d212e4294488fe1114850724e14f12e5d85c94a2642f8ab21cd304f9921c43d85508e2423c8612ce16c568d313222cba8d111e04aa9e47cc92a44e8a52cc2ac44c6993f2ae50c4789913a28e5593e32c5989722a5a818d2123e20c448d30da4cc4787b1221764e8990ba242548b510725a2cc8e88f2ac2ac438ee11e8993f3042b416ca518a2cc4a87312e1024e8529762342642eca50da23cab8b3116438698ba17625c5a93e2ae294408f21432945a88f9a62b427c9d2262349398f0b542c910bb0504a52ec9d8061cc1f98f23642cab9721029082d44c88593a244810ba0ba4693912a6081768a972274554a51393051111904397615c5985b0be4ec4587350c8f87f11a31450d1b2ae11a8a90b15a264c911f2acbf)
(k 9 33 0x5185590e63c0e4648a951c8e84135a62ca79912d644c9992114329e4b9762d4598cb1471064dc908b516654c244bb0bb14c474a314b46c20ccb071294af16d0bb274b58ad1222cc6592111a2a8828af28615c3391b1965ac5989909b95327ca31826285595324244c9b9a61472ad2747c6bd3b1af0e21a255a221464141d8672ee28e5587710e2cc2d91b24c13e8294328e49c8d8b327632d3f09f029a6e2bc688b52fe5ac25c771a624d5324e4447f12b24e41465ace15e27ea39271962d48f14128e4ad570ab18c858ac85581f49f3141d8530d216c8c8314a31dc598710c62bd371822ee8e8b51a623c8d84649f1822d4a1ad659c0b319c3f88b0a52ac6093f4dc5691d2ca5ac418458c60fecf94311e11c0ae28d3b25c4ad8b2c68584b8770fc1113149c88f2664b4b391b19c04b1f4a315a17c5c88b14a25c5a88311e594a292142c238631a644c8e90d2d650d4f0971774ac930a593712c47885ac653c4f9130e625c49a3e15e15622427cd34dc42c991921722bcc10ab4743f89321c21612288a762ac5a92109d1112ac4c933304565a10a323a2acc928293849cab0b94144b9190e21fc239652ee47c2348727e2d5572fc4744b49381265c95121d1d266578c507927c2bc9b14744c6487f13a1eca68a509f147474a293f093a3a5586091e2d69985b2261fcbb03144646d14a2b53b2361ec458bb2b250c2d9454749995708749c4e855a3e1fd7713313328229ea18c90b93144788d23255d470c65348fa4211f0a790e44cb951cd309095e28e18a90a3a222bf855a3e4fc5284f9471e42ca8892a15e8988f0f62746494d54c548908d31565a847d1d32d07))
(br 100
(br 139
(k 9 32 0xc113149c8d96b2ae13c2d8830ce4c4568be3154f0d615a82911045a9e2b48d9b20a92b47f19b33420a4fcac9af09e1e44a87319a2644da9e498538ee12c50c8706710e2a46696b27255860a320b289853cc11412aa5486b2ce50c628d941c4641fc4384f14a3150735e54ccd9870962acbb05487f07f50c5d95b0965b4279af53c50c89a4e26e1f91926624c8598e04b95218c9b93f156a784b10e1dc999961330a922a5748e8ad2ac608872a642c468b90ab2ec9718e10e2588392612e599a70c74e441c7718a8f8418415152b22864c8a512a5396b12e4ec2b46b1b22ac41d1914142c334909663142543888998a5148a8a7116334829212ec10512d371561025485592225c2a5130ab264265151161b2b48a794e1524185495a266889964f88d81044196b2b45505d543504c088dae227d151152644dc95143216908c4ab24cc2aa6096b2628f92d11509f1762ac3492d17450c954e43644ec9c9732d28aa3a2820c2aa9155b4bd8bd94f49c242a19312c22ec6ca0a07e89860a3228a414259131052a49682a5055542f84a9820ba4886ca3a1322ad151ab21c5552732c5dc9c92126622a9d9711565ac8d88a99624ec18b5af64b489a2218d3421566588312aa083125a5acca95920a27c2889111a2ba8893123a52854911314bf)
(k 9 35 0x1470a9a4e544ab1665c45f53c1f96b11a28ea19770ee17151cc718a10724e5054708a28e468a88f6314bf92513c0c650c928a088d49c498c72665f8c508a5fca987b28e41d3b0b89152269b9330da4e44a92d28e504b295d29a624b696b2a248441ca886d116244898c620e6684c8ab11a50d530bf11a4ec4c98e052156839360911764d88b1965393e143156a997133e5049c9832ce63c989272364ac7f15304fd2d26c4e55118a50ca2a8e27e928a7a364cc27ca18bb30a59c86828ca887d0f224c6cb0659cc519a304929214ec95831c6292541c658c12ce8c89fa4e1392ac51ca315a50c27d530a360c41ccd2ce24c6089291a1822644692b31c2ac9ca4e8f855850d5341c598a709f31c7f087025543242938a313e4953b2fd1d1521464cc2ad3f25652c9c96710e23e264a88ad27e1329ca6e5b44d8544ad5344e4a8a8e17e4981764f9610966b5370e25c4ac8450d2264c494d10e474b28570fe53ca988fa4a26c319392d624c9f8a750c2564853b2da5c4a69474444651b15132d0504ca3e2320ac99a254a08b8a222944da6e4f9672ca69c90823a3e49cc191b11f07d5d4c192723659c4a87525cc718223e4dd4f028d370a350ca7a4a59ca294714e46d051452862d86c8c12e2658528c12ac26253a7e0c14fc4b9061462ad4b09fa0abb94b2da654a0ab211c4dca72ce27e8a9a73162b4988b8aca4b49091d0cd5ac4dcc10df94f494cf8a325a594c591d60c53c3f04c8cb19a9b9a720a304c592d2425948e96b15c494a1a3e13247d630aa93267c4a8a525a88811128c2792b2824145299f06b25ca193e9b9772ce59419d4f15a11c5383386d18c6085b1069d85c427d3b2b660c28d4120a1b460a6e59cb28b334e5ac2b98e2c24b4a78c12a2444a093127e32d271372820968f96327649d1b17718e1dc9313131629c6086594a222c096327e47cab2fd0b))
(k 9 32 0x4458114a1d4a589b95a0632825f93e3044796518b282ab95317758c8e85a4bf1635648e97708f4ec63d5316150432d5717747d2715d14e4b89305f98225d1714f26223c8b9713444ac4695724e2d41f8a512a47d3f1170bba2e6593f12630445c8f1a24454d1432323142aa9b91b0ea17e6388faae8597110b5345d91d11f01518e32c50aea0fc3d98b15a26e6297714e4648991d27c99971314b19892a252c9e91d10e216568a7226464688b91a62ec1f93b286a984f89723c54ca594307f4ad6b0c54e454ca8a2213e9f85689b0b927c4589113a3645483f93225cc789c8a91162744b8d911aa784c8ad34c25d5704f99656cc78911a22e459a320cd2b53f05499a2e46385d9a68f84649923c2844b97117e6289d93f2ae2fd0b09ca82216c08a12b65c442d3718a8d80735ec9b2869b95b1161dc478872360b69889c94e1764b8244c52fc65cd3445170c72624743d89f15a4ac45d1f0c728c9311b17632caf027c4d8bf09f315173125ac699212a28883f14646455d2509b933494688a50ad5ac49a3e23e1429897f14f15a5ccaba6e4ccb194b32c26e26d112a24948594b0bf4eca712511f25d1d0bba3e2644b89f2224ecaf1771612fd2b08f8c5262344668bb2e25345295326e29c47a4a9f8464991962244d97b1665445088729e4dc3d9531722b4888a71172ec518d34e4ab41418c29c8f1a20fca28a316a12b2764744d93926222c688cd26e29c11e4ca32544858ab294b089ca9a2ec338ad28616d14931463a2213e6990b2322a42e462a861b2b084ba9a14131c69a7213e5d855a3e8b81134e48e98e46c5594a464b6951216344668ad09750c539461569fa0a29a445270c70a346c5493f15a264369332422e45395ea3907))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000011000804000000000000000000000000001, 0x40000040405d5448000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000401000904000000000000000000000000001, 0x105d5448000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000001000004000000000000000000000000001, 0x1fde48000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, false), (146, false), (170, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, false), (142, true), (116, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, false), (117, false), (123, false), (125, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1.result
