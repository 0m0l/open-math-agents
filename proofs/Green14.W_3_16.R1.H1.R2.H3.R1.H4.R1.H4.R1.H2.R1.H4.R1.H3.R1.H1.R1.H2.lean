import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 6 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000001400405000000000000000000000000001, 0x401d5048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000405000040000000000000000000001, 0x405d5048000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000404001000000000000000000000001, 0x1d5049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000404000040000000000000000000001, 0x1d5049001000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001400804000000000000000000000000001, 0x1d5448000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000051000804000000000000000000000000001, 0x5d54da000000000000000000000000000) :=
  ⟨(br 129
(k 9 33 0x14e23c698ab2fe27527216634b884f8468bb17a1941e85914260a4224e27ca78912825c45d132040a6e608cf51c4dd5112153423c6193e2453717f49c4dd431a633c539670cd97651d2f0bb63427d630d326454460ae21f51109e8eb45d450bb0af91e2649128634c67a361829184f8b9142236a389928638851c8f1762ac8b8991ee3a831c910bb27c8b92321659829cbb19e28e4d9331ec49c51c8d94f4bc29c990a14cca3091a6e5044f8bf26626e176c689d14293945146aa8274a194d2362a29791713242c598ab09f29431c7527a9b8f719e658264508bb4dcaa8b92825c4a3a920ca0be488410a627a7b8890ea2e45088b14d33c34c4f96613e4f4c308b2fc26549063a36aa86992f50c484609752d61f43389529a5245989914233ca08a50ca46c9e8ab32d1f08f8248fe5343d89b24e182a7a4226ebc8910c746c3885094624e46d5111b554679920bb2f41c4ab0cf1d45989918226c2ecc32863ac6986997e32c8f85f9921a632c939110ea50c648bf2c68b849aaa8982fcc312f0c12ba5b4c2a424443f98e3ac444afa7a2229382fd414cc31c888b0aae4f5590c134c584584f750c49c90a362421fc9399e28646c4f58b14eaa84f8c717224c2fd110f21f44a9553025044104e8a15846785caeaa48ae97531a274a191126458434cbf23e4f4a19551563acac94951413e2ad2104b58447ca3136444ab863ace246538a12862d642d2712f28649c6309915647c5392710b324f70c34f48d8cf32d2b09597e264498a3156142618a512229c5c91111f4fc998bd17644c8d832d412a6244a68a749c1725f8cb4f45989593d11f57c274599225544a848a9a1a6a497117a14e5d8959366384f92f27e4ec9992731a1949ea2e1a60ce9e92b14229466cb90c72ec9b94322e54489a8e0b39365d8899222cc5f8a193e534a491739ce9)
(br 123
(k 9 30 0x5cc8c95128247c6394d27625699891873574aa839a8a2baa09292a60e6b78a70b30f44a4d710b5252b0b94cc4a487a96146a686b8949665151f0b7264514a99291ec2e48c89ea189991f23c4b8b08b34f43246395611f5749e9492564a4a991718e2344d8b3302264a88410e252c5588112a2444b9a64dc48ca586988d16e57c4fd4310f4f52913d45c2dc574d347c48d4d11f26ea08a984f2ae34ca695f15e9093304ea56514a5a1628c34c48890a4627611a5b8a194b34c48d5714b6b463894aaa16e9e9414ac52c5b95f4cc4ac4fa163982dc4f4d329ab09410a14842b95f2662bc468e70d347c9730418254c5b9a69385b91f0948b334c2dcc111f31c2cc930d316e388a2a1618ece89e92928423259b161a6a48cf4ac578bc91f4ec47c7b10f1474648f0971a624d3310b0d311e3248589527a336ae92e16ea194728c51c31d0b1841cc4fc99179305230959662f46385e92911e29cd30b942c579ae2169b89585b8c114e2e45e89f09935caf9495744b8678fa56ca88958b343c52490a46534478479230be2bc5ba320b335c91a6e4cc9b1411614a48c9792925449b90b52c2cc304c58c912e26434cbd29254c518ce94923225c63cb72cc4aa56232478e715e1924ac47a6e256a381c4c917a6b9d608f4f5274bc16664917266224338c12e22662cd1f0ea1929486491631c31d5514a18e2fe31c9e84b9465986312f35c2cc52c4b8fa5b8464b333c53c9b0f21564485b8cf22c45c638932544bc519272ee2ac3051729c2dc24ca715633cbf4accb)
(br 117
(k 9 26 0x16e0af4846188d94d5cc73a6e28c0b343d3d54caf9330cb1329185b85b92f4dc59a2e1ae4844d8b70ea5049493324622c8d11734c54c21e61890a46264ac94d4dc444b713d4fca092926639d430294b31ae9e8bd12a28c919222ba48c4449b05ea7aa99331a628c9fa8e2c26144d8bf12a54c91a1624248c9f9171a6a489faaa27c32c45c5c89091e9793b15e2829989faae4f45c5490b750ca9830a4616e35ca31172444851b4646b8bd0bb2dc9f8c109532457a5e25e8d8e70c922e5145093f156a98a2ab2176a088b12f43c43c2cc5b9ae17a5d8ab17e948a89411d427e888a318243c649592440d75149ba5e224739852e652ca789fa8256487ace2522a25852f27ea382f45f8714a57118109545d332aa2c2505190bd17e91a2613230427c8b831a924f4a09214bc13e6094e14c4bd5709732c13a5f8b34fc32d370cb18261890a364645744a4b32865d44a5452b24ec9988caae51caa9850aea5e9f93d1162ae4bc4f835abe50c8b96543c684585854841324f8b326c30a87a360fa22c22d5d12e2ed370990c2294ca8a7172144888c11452249e8908f25e96e1212dcae8ad9665184995f0b928c4b8c91021264c88cb022442dca109f2f42dca70a32542dcbb1961262525b96628a32d170b31462ed5316f2ba32c9089112a55c388599328885394109e26c9789519628d1b35d2b)
(br 115
(k 8 20 0x28645c5d88ba322dc47d110b335c9489b0a5484a3830ca4a3e16699a1ea092928a59c5b951121194a189b2b63a48c9652aa8d8598a5182264a38d70bb46d3d1170d72ed2705994b21e254ab91b24ea9a260a52245585bb0a2fca793d1321324d8608a192222cb314626e5d88fa9207d6251904d8c21ae4093318544c9e93b1336042ed910821766095921e27a1055110f524605173a4bd09122e22246d1f1462ac7490b14d46446d4704d9d25d84ca9253c5f98e23e22c4995311e26c5185f50b48457885a4e23e6389928a43c28d49059a1655c9087f2325444d9561d28b88fa224a49f)
(br 107
(k 9 27 0xb71663252b1762bcb887b11e1271263d8b704b9a64c8a89271410f4ba8d316e2244a95e5e85589915d2dc9393a12a6584f4b32842647488f15627a8991930257c52c5d99613e17c3f8a717e1027491f29a2bc208510c22ec265912326982acbd2dc34ce08e21021d28cae20bd34ca78cb13e48c5793737a6342a91b2c65d4b4a2249c22c918bb17a54c888d323690a2e13d2a627a49a562f417a97aa2166aa83da4216646cc31212264789529a1866385ba2e48c0c6234e91321ec9e93723e484a8a921d22921e8912524843894d0aa634d308a9e92919e2ec618b70e21342a85e9022e43a93f0b353cb29552465342e87d0af23414e2a92a4851143c1722f44e8b73a42f53729e50ca69170e223c3d8992422cc6591b17e2c652d2314534c2643d8bd2a2534525230e223c5ba1e2564dcc70bf17a2c2878912961c443c9910f23c8b8b704a93223c2cc9129a504be91934c4dca688f0e2504c72360bd5fc4e91f4852f16b17a31c8d92f1325352742c222ab8e91964649197f23633c478af23e2ec9795128649ca3)
(k 9 38 0x4dc5f8bf16655c4ac9342c4d8951372ec4bd332761ec6488d1226384cd0b53c5785f9d22e42ccbd15651ca993f0ab2322ec38865a9a484464b72a62aea295f12248c3f88d45c94895a221513a45ba7a256608266a0a569389193350c16e2cc468b912231c88a561eca18c127e2f44a9862fa49ca30bb26e2e45089128e554a49451323046193b17a4fca99112524f47491e29c48c539271462ac578b71162d6598a6a762167494b2222f49f917122234a99432668f85b8b0a7a21ea894d28e59c33d1728a53c8f927286554a091912a8d84cd170c658ca895523e49c3a4cf44c4bc31c2a631cd08a74bd5d11622460a1e5542a98d2964ccb884c83c87d1121c49996e304a18ab29651d2b1434844f54f053a1e4ad270bb256a084a52b48c4ad7505ea5ea282cc5ea7a2bc498b70fa25c2dd4504ca5e52ca398d29e1f4ba94533a528ab45c5188b9965345742a663447a1e528c11565c491867a8a114a89413a445d190b313d45c908c746c4ac9f14d24214a8b89925414a29c5749913e484a58970fa8888903d46c4a8a319618e748910aa4bc4854d05531a608ab2ea51451d172325051f12f2c2a486582eaa2895146674ad8aeac2958b097628aa79332969785852b2640fa5fa8e2569386389f23c32c8fab22aca982ac4798274849ccb554a887484c87d1d25545d97111a5052b52430427d215342baba94d2965845d94712a196c59531d25445f8412928c88fa3616e47d0f42cd3)))))),
(br 129
(br 119
(k 8 25 0x3a91d29a164a391b25620c2ccab1d2286748a310223c4d93e29c738830a329423cab0761464987492e5d8518749ce24e478730e28385e92f24e474a390e1761c450ab211627c5d0a09725689904190e2f44b8a727a224408991212c241c4591124e4f90d0e755420c3b136144a392b30411f27c90a6e23c1d4399112ac4bc8108125e8689892f5142ac5d8a22865685394346c1d8264f715a2aa539266989d890a5e0e68694723a5249e93111b20ea08499020e22b51117527a474a992b156584869460e22ecc28a22924c8b089d8e6ac846c958730d6498712b24345e9311023499e27a4742549313a20e2428591d2b25054513143421cc11452f44c89392b1329b85c8812ecbf)
(k 9 28 0x4bc5d9071ee27a8e8bd0cb20c24d2313d1725652b0cf1966188393e11e28c1c48719626e6187310610e4a89917a5f830c8b07927c5989908b2f41e57b07a132b38a71962543dcad03c8711862f44f89739c39c8b20e32c52976087114a11060f72e4619111321ccac8bd19625c7526c13b4dca69531494748684aa361725289909f9765e859a2614e609ce4ac3dccb50c20e0e212a5fa86738751061ce608990710e6598a50e72f4558cb28e33d1704c89f50c5e8ab1868f825cc314e2ac444cf047986a3895b0a0942ad1712a1565694313e19e27cbf0690c62045650d2a646c8314f2267384bc8115904a2222898521a678c29ce50c17cbf12a5187384f97e2ac538a112a4d841c2a9312561c4ac99e39c568678c645ca18a70792fc39c951965da4e1362fc444e729a4ec41d1d11d43453850cbf4ac29d2323e45ceb0e74c4bf2764cc12cab95a2ca60873a425343a88b996106bf92f146262888484e71d258c978835f44dd272a613e3a46595651c39c4589517a1ec2f47f13e28c409531062ac9788f2ec44427d173ac32d2b0f74742e45f9272a68f89784f9d2444be8ab0ea2eca395729a304c30bb46d0b0810f22549588927a294a296323609e6583d87949c8885595a14e2b47f17a26421c9b18614e4995f09323c45c205372c649cb38892761164c87f21a22e4989797a5f84d93711ea385089f17e2cc4c91f0932b49590d09f29c4599e11e11e3c90d132204248ab12f1542945909f30423c4c8ea2c64accb0e925645865a3a0e2194ad3dcd3))
(br 93
(br 119
(k 9 27 0x10724c4b88314e11e33ca11072544ed55216146738338a60e63184089212e388478664b921a518a714228624c5191141c6993e07959c3293724e126b0828d0739c3185f0ae1c4418a746c29cbd04199e2845390b35c27c388a110724c9b02049f1064f48d8e22f44986514e34840840883172838650d22822c959262484b894a1460e64788da0e4b48585f9261467391d11d14635c4753720e0a641d4d14e0d229cbd6945d0518af91e6b94904162c1053108f4342e4650b2294ac956126236444952c227c2f44109523c23d210a50f23283ca1a2ac1cc711720f2509d208f236398bd14624c2945707614e2c8538ba11e168492c26644b84d88f0ae1063482d0921647505d2ac484a113325e4fca198d22e4ecb095523a624ac913434b70108b748420847926124388389561569e8348ab254aa8a1172524ad23c4128c7385d14e18c8d8a12761442cc9312e20c2045c8be172328408b91c44449504a8971c46911b35c1723a93711e568408458e227c5385c91e2b4ac9560ea41c739360e61ce408692f41561265c94629c508692941ce3c85c94a2a64f88f0ca484568a121a21a388ab3a426e23c5685d1e42485f072144a082b9371a4538a312e29414a4590d1464189e97a0ea5596ec282887127650c2e91719e53c5e9132822ac144a50fe204299070ca0ab20420507082b0829447ac29e8a68cf25e5044988f1425684097e1262942953b12e27ca492d2262f4208a10591a4a69592822e4558ad3a545)
(k 9 31 0x24c388671d219e50845a0e45c5684094611141ca5050a0e19e869961364b8ab06590e2950b10729c2f49594526259c9991723642c8694f24e24c5587118617c9f92f12e41c678a3136284b717a8d92d11650c188831132ac2f5070821562f5110714ac34c2c8ab45c42c909113a42045111724241c6914d171444208711e412e4799e20e4f44a9461465f82ac8b2e441ccb03fa2e5384bc9510e5249b0590f65684848d9025248390b22e22cd08e928403329c8e8570d233c8b28249c999072162ac22c7508d8bd22c9b146284b707492a1445c89b1462b4388a12ccd708f2464ac9887f0d654cac921166284438879a626c48c8890b30c4454314d156434e910b2dc29c5b94a21e4a8a327c1463890717225c508750a892327e2f4a08b92aa53ca9b1249c4bd0d2924dc8110722c0714f51b44441d330bd2dc41c9f07b14641cbf137146598988bd09b2dc8d8813128585989193621e0ae8d8b28ca4b4919a12542cd3d08b1041e54926641c1049f1720f25084f97e748538b312a41d3b08890e1d41e48b2b4e70a512f2864444a8731565645f9232a64f89708f2cc41d2b08e11e4d87394620e3d8518bf43442cbd12f25645c6b8c61ce568a19960b2434519132dceb))
(br 147
(k 9 26 0xa333c559491863050d27e4f442ca19171ce22e978a68ea10660869a1e908c4a56312e08449195048892d2ca2826190731a524c293d2866b90f2ca4b48895910f1ee958af97e256338409321564c51710f21c951ec608951ee2dc8991712e2ac51d0b2ae46c1d48790b2365045b89b39c434e914e236958618b721646c74825c8926c5388d9566b820ca30bf34ccf0cf1ae8381449b26453474a225e8559212b44f465861a1a4b4889412ca8e8658609294355511ecaa1a11e748990ae4dc4dd2b34c4e8b90d615a55874a3e25c3f87b99e55c888569ce1824bc4089b1ce25c4e8a317245d0b15326e434578a9a5221a918a719e1ac5c89d0fe25d0f10d0ae23cb7069a163044e8af12e1fc678a31d2618618a8a1a83891a7e4f8a98a346c8892d2b229c6999e15c5786906b89928ce710e28221aa9a8e1a651d3b11343c46d1d14750c2ac2acd74ac14e8d91345c26c4088711e1ac3f86727c2ac409492e408f27cd314e4ec26d1b55426c258b919e9986988126e5f8678ab25cef)
(br 165
(br 57
(k 9 27 0x11f35c50c2ccc139c39c5e9d21d6538af11f2dc2f50f0d72b40e2758b32462b4518d323e304458ab1d295842d531d68989591f1162ac3f8af10e4dc898e72168883ad111822dc7489323e39c8997e1131ce204518952e242cd701e21c3194312634d1b1130e239ccf1d26ba3653ce71261ae898749660f68589f10b1862cc4b0e92fc42c35cc328c4bca699e0ba28c7510f58442c42d0f20c5351113d4742fc8995a4ac35cd305f93e29c9b91b27a26c418ad2562dc899829086b92b29a4ec4191d2926586ba0e24646c9b92f17e4cc9585b9d644c2050710f1d641c3aac217a4c843d2129a7485b94220e2dc8999626e41cc10d734d0d022cb711916e908a11966b8c114318273873a222163f86b86b96e43ccf0b71710592844a859a164f8811964f44391b1821ae5386ba4229e8985e89f2bc29d1117e33cd345c2f4888b30bd0b344499146236679070cf13256835cbd50c2365b982182aa8aa8a519e5c89992f2be45c878af20e29c678b71164f8598568ea33c2cc834ec27a28c22c5935c408b913e4444c8569824ec678568c6294ab0bd1ae16e8b8a0a265552b0a32fc4bc8d86b14a22c5544f96633c5f89b14e22e4bce911b2265585334cef)
(br 39
(k 9 30 0x11652907126408af12e11635d2121e39c7586793e242a889094613e4a824d452f435c28c329a62bd5314322e1d683a321ae4d8b70a099629c4f8c11ce9f8a18c10bd28c658e92322dc4d986153204ef1451ae8585296619e27c8c8630a33bc3d84088e9a651c878952a63ad170812f45b90b15e111204790992cc4910b27e3bc569210cf32c959170b343c42c5b9ae41c2f45b9d613e7383589b4cc33c73a269b84855f0f72424dc5e91350c3dc759961968b8678959ee35c5195317a4bc2c92134c2fe9e9314fc484124452b4126758519165b83c87126d290630e20ea598c31ae0752cca30e74447488b19e2167782295a5c8779131ee34c27d1111758455d2b19635c4455109b116264439111852e4a48cb112254ad02127e3bc578e717a3045c8cb07b294e910b16554469a7611f44490a3a07515a458438e21fc5e89923a5b95620e34c55c5e8bf2dc43d2f2622842dcc30b715624c3acc332c474839290f25c8264712421144f92f1ce30c2086906958430ca1172748204d314648c8384f84495e758cb18643c779313050d)
(br 75
(k 8 24 0x1ae2aa35c1373a48b2fc52a160ad2cc578a71ae4745c9ce166958859260762acac89328c21677a762169790711915665865888a26679330e910f1fc6090b196618304310e21ce618ab26632c9b0418891d422c188d22648887113e284b71d6858e92fe4444d8a510b2ac5787b25e1743049325617e758a70eb1563bcb70b330c284d712b0ab2ccad0eb13e8386199e21a232599961e865851a322b47491107242c42c98a922944c91720e172738889de1963bcb709f22e3bccf0ef2f42cc42c55a262dc6192b20e32cc11243bc3a88b9ce4344448315e2045382e49f2324bcb18ad2cc42d1d25633c6184d87497e6b87b90d1666588992b41c43)
(br 36
(k 8 24 0x408a50d32646788b8e21a63d89510e1ae558e709d434434af08b15e5e83891910e27c274eb30c3ac388cf43c4648692b17a50488aae12b22c619172222647588708b2f4b711f1172fd0b0bd0872dc738630cf1c46990b28c2b0ae459551861d43d93323643c528071d60eb42c8c8e90f643c9f14e0e43dc631172325786b87128c1ae458eb0d227cd305f91633c758a32322f45386315e254190aa916439664fc11f34c8984196e27a33ca98b74dc2190715e15e8d8698d655c9784588daaa59869a660632bc5e88121627ca30ac11611685821a261592f0961acc393f146b1828c4f85695845a1e77855)
(k 9 27 0xbf09f28c5b86321621c8b8d32363dc5e82643ad112fc679191ae46c5684f8d728c605070e21ae27cb70409a6538408a30d72f4870ad32c21a4f9363c83c828c9f19e6990b156778758872cc17a4344a89f1e445cb90eb42c4350f1860f2658b307919628c810bd18624c598cb20e8d8b71564181d4e7095a362bc6787514a618779461de4e8a10a52e43bcc116e1ce4f86b8ef41c39c9304a9862cc8109f1ae858498cf14a2647390716e8b8cb09b0c12cc6786799642c5b89f10b1827784b3dc39c8d87b99e48c5e8c31962dcab1fc35caa89f19e5448793d26e226869490e94ac48d070bd4ec21c86937172294a689f19e41c5593b3bc156a895f2761de5b8cf24612a30c919ce10e8387387620e49a361de294838810e224c4f91d27633c918c34642dc4dcef25624d170c350c27421d111212dc5e8a30872ac5286b97224261a1619e35c4451732c10e898898ef19e8b9a61de0ca5f8a097a434388a119633c40865a2e17e2cc678d72e4839ee459111ee4ec068ad19e30c9991b33e08127d6f14a2743dc658e720e444cf96f24c3bc4faae1ee5b951154508990561670b945ca9a1613a86841a5629c0ac598cb4641549b0c117e2b4449a616639c15a760f65b8539420bf0ac438d3544eb04193e1ecaf0af1ee2043888900e04c908579de9f82ccaf1363bd0f07b12615c2985d1d22644f8ab14e2244a49b2160e25c869a1a39c24cbf09f30c46c888b910e174538f72048385992f2464448391b21a6586996e3f86088119e294b28af06a2242e82dc7f3a44c9112f43d)))))
(br 75
(br 183
(k 8 22 0x439662f43485f25e4ac1267797e2942565993e1ec538408bd2226b83d95e10f4ac5593b30c2fc6196e1de8384451333c2ac39cbd14a2dc6190715e4d8959212762cc1ec979ae45c4d8b72166582ccef19639c6547784f9824bc5f8cb42c4744fa2233c3bcb74cc35c42d1118229c558609661aebf87ba7a2bc45ccb0b915ea982dcc139c2dc77a0e1364346093b27e18c748e713e2bc8f8b730c4ac6199e4584ac7116627c5680c48b2dc8585ca2e2f442c5b917444eb)
(br 201
(k 8 23 0x1192228994917a26cd725e29275861aa617a8f88fa7617a252a8a0e27c1ee55a561d6ac89308398627c9f93321e5248f8931822f4e704b17a2bc9992f26e55c8695318643c518188a11867589f2dd3b1d623c538bf22651cb19530eb2ac878951665b45086318227c738b945c56c899372be4bc758d70eb2fc4dd110d70e62ad2b14930c2fccb1112a616673a7e8588588e96e2225e89314a17e5c9310b320c42cab0b327c514558b94ac5384f9312225788591335cef11314d4645b8e717a3bca98ad04b4bccf)
(k 9 22 0x26ca69ee4ec858eb1ce43c8b89f1de13d484558890c60747796e186a985b444a422a6389d227a4c8c289f1de8383ac812e4464858e9524204948e92f412b33c998cb204a98c323a1de8591f2e24c42566192a2a24ac989d62a64d89096e27a948bd4444643dc9086794629e5b9292b23889fa26256c4832c81524988e943442c474868bd23e75875a264842ac7b838a762dc8599625644ccf12139c4ac859de13658c4a91f17a3dc1c4b70fe12a898b1a323bd0710b2424bc9e9d21de2e4b88691322a2409470812f42f50b26e485110f716e534b18b912f3a48391145c2dcaf03f9662b45b90d2260e2838ef13627685895a9e3a4076a9889a425548e9171de9b89090b2c633d4743d3d1ae12a9590f14a45c5684a9d227c738979de54c5c8778cb33c5c4bd0ef0691c4991530e71c4899174441ec4d8ef232838618bd2dd3311312b17e7b94d0b726e39cba90f42c8e889a2221665873a0e30c57982d281825589b20e4bd2b1ee23257c4a84d91645ccb0cb60c30d5313e43c598504b719e10224d2f12f30c87877a1a1829d94708345c4bd070cf1ec35c9f9961aea989d88396e16e748d719e0f6659ee898ab89303d564338ef0c34ec8b93f1ee73812cf70d22945c8ab9ce53412c7b97a2b22fd110b343c2dca30e754c484989ae25e6182551114665a1613b3dc7485fa1617a4c890a9a1968b88b8b92b442d1105f9ae8786193e47c42c8b9ce1ee39cc10e709532d0711933c1367b96e2161ac4d8a296e39c24cb920e2946b8cf3bd330c30a0aae9789920e18c8794522217e5b8bd12b17a4449b3adb7)))
(br 57
(br 183
(k 9 30 0x2650b35c5787b1ce1566085792621c53877a0e2565f8b70632166187799e13d1366b8a111e2e435c7908b44c4c88111321c3bce90ad30445ccb09b41c1c45b9864bc2ac950d71ce2546192f42c304908c31d232c899668d8598ab19635c528739862fc4c46b883186678b71fc39c8587f1de544988b31021024a84496e444528790b216e3a84d91e3044cc4d9530e929c3f93b0ea3044185596e0fc35c8f58c4989597e48c35cc30d733cbd0b3126254558871d21fc458bf18639c9193e908e914a136a88450be136418a88b21c44849d12f4341c49522e1ae264b307158435c810592b49184094e27c2f47388b3bc25e598d72e4444bf0d71ce8985699e21633c93113256838ac8811723bc5689914e50a1e25e0b31264652f1614f4c09311824445ba2e1aead93b28610b2228b93725e2545391b3a42dd5911e2225792312b26e8985ba1a2fc2642f4b714f27cac8444e95c44448f1292fc8985b8a999528440a1a1d2a4a1e10f4ec958d72aa47450c9f08725427c24c952b45f9133bc2b48888f0f62dccf34c4bc2566b89321e698c327a1ae5b8cb26e2b24f4a70b741c45ce709515a598618d715a304878b75c422e9794923c898618bd2fc16e5f8c12b244c658b94342225151728646c9494124621e2dd3d21ceb)
(br 192
(k 9 31 0x41d432225649e8b317aa8895817aa1aa65f4b69552ca56c8c92929e9e8cf20e27686a1e21e89821d3b1ce41ce91132567789da1612b43d2316d47c41d490839d6658242a191f21a2e50f1d63bc4f92920e524b29752aaa6835cd31ce64c8394950457c75a6207134c5b89f2da4c4578ab2ea4748995b29248c6588f45c3bd1f136254a696b2be474408ef17224c6189f2162fc918e729e8791329250443d430d34343bc28277a2616e859461862dc4c51333c21a464a31de8388792b2524c45f8b919e23c8391145c21a83996b187785e8bf35c56d0f0a74ec39d4913e47439cc320e13e3bd2b11345c53451a1610d41ccb10d0c316e9594929a32c4ad0707147c2dd172167589099eab819cd709f2dc578ef0ef22e7388ca4616e678c309517e48ca08e927a39c89875a2e3bd070a32b2484a18c31de8586b8e72b23a44ed13136878b28a31ce41c868990b317a74888a3a256568738ef2265b853d0b1de90875a2e27667aae1ae4648397d28242c4d8b732d33)
(br 135
(k 7 20 0x5944a89923a888859024a48c8bca9a44cb6861ab21a62cc4f840a265647489b12a28461ac2142585a11593224650d0bc9022882dc451021ec8c88911e2648684a9d246d710a69422c8a693d2f456440a921de4ec3d853a562f46b8cf2ae39c444c32261de5b8a98d342c2cc778cf46d21)
(k 9 25 0x46c5b9491de2425692b18729c42d552362f4b88c32aa2e4a4b0e438bf13e5ec45aea2924345b9172a62f41d62f45990b15ac38bf0b927cbd88b01c2fc8398620e09e2fd8715629c27cb712d4518709f17e8389315621c598cb226484858ef54430c4788717e2164f95316e2f4868778559ae30c2b93b1d623e8d84b2a623c5b90b049a163bc7593ec384ec7591113c9091b29cd308e8779ae27d871166788691b13622c498ab2262cc9094921645c778cf39c24c678cb1562545b84a9861322dc8897a99832d0d266464c389e1ae319772be5c4a4b9e26c44cb323e3bc8589996e2f4908a710e5188c8b7256256a190b09f54c478292508ab09f304389412e233c8886b92a292164444954dc3bcb913722e4092909525641ca30810ef4446097a27b9e22c90a5a0999de434aca3a5242a2408ef1362a286931282132888bf35c568498871362285f9595c43bc498ab4ac34c4f55f21a554b8867a5a524ac89ba562fc8b1071de2cca308b9a64a84a89b21624c4597111e2ac258e719e30c5197a1a62867793e13217a5b90725627c7388f23e2fc2e483a1a12b53c9791f28c28d710a71ae2dc478ad0d445c948afa365c473a22758ce13345c2545e877aa232d1b1861a69188d8739de8984fa0e0e754ca492d30e5ec698cb26c18d192bc09e758859ce2fc39d1314e41c4650d0e733c42d170ab17e33cef12b1ae42c558cf32c1567795e17e1566b8899de2bc438cf19630cb70b321648c3d89521a12a898899ce12a838cb26c45c9592323e30c7490b0e73bc908cf22d57033c6b9a626c5b8b90964f45182291b24623c4d90d12a8986795625e28c4595539c34c77a922265f8c319619630d070ef27cab8ce2163bc95a4254d63))))
(k 9 24 0x2acaf11326c2b0b343c408598aa1e464c9302b4ac5b835c2b30c30c0ac6188f24245ca295364c55a1619e35c8b95516e42c9190732c48c9da7e19e30c739131fc464959470991c43f90b16e29c9b86190b35c43d1f22e1869f85b99641c4ac9b07b15e918739566792b14e2bca18e72466545f85595a26ca98b90e927c2cc8997a2162f4418cf3bc42c598559ce4bc659821968385596e7baf60bf3a4508a515a2e454cc113e45c444534d70f655cab14e2dc26c9d986186918cf14327626c3d8c32462b4cb0d719645c77a0e2322dc7789b13e48caf22c30c858b713e4ec738930f62ac2accf196998748b8a8a13621cc10f72b44784796e0f74accb0d74f4534568b34ec2dc6097a1d247cef11922eb0845cd71de88865a4626e35c8ba2609f5fca9a1a22e23c5f91315e47c918ef4cc2945e92b1262bc9b8b718621c999111dea188999e29a136889430a56d49784490222e4c886aaa2cc4a84a95a21a26c9e9d21864341d9130be35c4d91e182a484d8873bc45c95aca879a60b927c598ab087304658891260aa32ca713241c444e721617a5f8305170f247860a1a21a2f45988f26c24c4d87106a4f49b88910e5b80d54313d32c568e724616e61886a921865c8bd13e42c5984f4870992fcc112915627c47a2213e2f25388f2262cd5322c39c23cb714335c538ad0d72ac24d2f08b2cc50c9e99608350d070a9a0e4bc4a92312b4444bd131435948584c97aa885f8cb1562b5194fc2cc5e89b21a32c8391f16e17a8b8a490d16621cd32bceb))))))),
(br 130
(br 149
(br 119
(k 9 23 0xb714e09929c458d2242988be95649c5493e28c538870a730c6ac2ec8d2dc5da420e69492f2d619d8f24e2aa548aba2a16e22c438db1529d8565574cc484cca62509b504394216e5d8ab25c50d410ad15d18d390a11a62ec6386936a4cc5189b12e27c3f84d3a42ec36cab25e30c2ec9f1a62165b861a861a64385086a142519270ac9d22b44c93b4f416e2ac89176245390ab07f30ca70e931c1923f8a713e0e6488c70ca4ed312f428c2ad3b0a619c488bb1161fc2dc9f0ab11c5386505b2fc638559a6628319531560bb27c970961428b8518ab8a30d69383492e2fcdb0ab22c52c5190e0c54a4d30a12b444c698299562849b8bb26c242698672ae28ccd94e1a64c4c71471b62ecb70b90db27c9489913a176b788733613e69a8608718c4684e8fe2625c8a08922dc2443f94e316569868889485e9864fc8b84e8a32dc2dd0b0ad25c12e5b9720fe134c72620ad27d5510b1564a4488b931416e5194216e9985b8988c7aaa1129493e2ae5585bad64ec16c9386b15602c870b74fc21c5b9866d88b89708766c5b88118e4bc30d0b29d1f0971321162ecab93e51c9389394e2ae2593b2fa0ec504ab0971cc55c224a730c4fc5c90e15657cb593b18649c439a60ce2164b8a713613a438a389a638af93b0a62aa618aba1631c55a6e17625e318c72be1769993b4e503)
(br 123
(k 9 33 0x1fc27c42ccb16e598a08be4cc9196f0b62ecc589ea7e27e4f49316754c2ce35aca196b38cb126594c5b1e5d4d5859b261d4a785f33a2ca32c3a8962a4938d2126278918cb2fc16e27c9355459c938b21262deb2a6227e1149396f24645ca38c98d254d730b397e5546d885a9e9d85f8cb15627c9b8b927a49c9f9331328189d8a2aca878988449966288d0349651c2498db10327ca09770b354c40dad1554ec34d3114120636ca997f16eb889da4e2ce1126998b2f440c9998a1662b4cb4e426c156859372f41566596627c5755309b5d42acc52062a49388d28426c58c9f21e13ea98872461b651937075a7e5385089b2622e45195318a27c5fcdb2ac2ad3b09f5bc64c36d63266a78858c717c1264697e21617e91a062fe2fccb55c28ab288d2ea54c9190328249c698b347c2423362f88734c3a93309259c21d730874ec28cdb28e1b65b86d92314c2fd6b0db2849f86308f93e34c6b0db55c13f24cbf1b68586989f09355c9b0932ec1ac9d8a32ae36c4d9d614e21c2dc9313e43c5cd5308748c47cbf0bf6ac13e39a2e42cb30a29b647ca096f1414a4515172762fccb05ad451cc2a48106591f70c598a74a44a43d1764fc879272f42ee27c811332e50350c16e1025e88d2cc5b45b4d347c5cc8fa4623e1085bb161a6858b5aca13a31cb2a7e0812cc5c8c62fe594eb11f55c18cc8a7611f0c636897276988c504ed5d2dc2e475ac2172ba96512e314b693724650866cc709218d03063152204248972ec4a42b4bd08124c4e9372062166389b0934c45d8c532d2f)
(br 117
(k 8 29 0x4452f2265b89496613e698c311b29c9185baae11aa38508e2242448979650d22458f1b62be458539022362cc8713167416d3b034894a22438a194e27ea3888aae5f85b8b31292fc4456f11152c46d9d1521a42384449f186538fe0bf234518931172363f95317630d7314512907e514b714e204bd11127a10e4982e59b2dc4452117a2ce194bb09f111274630b91422485d8a94ec1525c85e8ca9c84e8a916e5f84092910e4ec5b89d17e33a1e22e54ca28c51c234c8d96d18650ca7a6614e30c2dd2f0a1234a09534dc5149b95511646c398a118a09d27dab27a26e5f8a318613a4999622e29c4cc438a72cc9b8a295a25e658538b32644dc4f8814a44e814eaa92654813c90a224cd4704d15a5e81246b0934443f8a713e2fcd19470a748c99a7e638444c70c644c2fd2309f51d03)
(k 9 32 0x2c24dc13a2b4c75ac5385f86194e13e1024d8c325e0beb589909b21c28c5ca3e1365f80589f24c2048594729c27c248870be5545f8e60c9555370872166598e8184f56b45c09a14123e81926639632de4dc32c872a623e6194b2cc2cc658bf2ac23e618cb28651d1b0b0a06234489450d624cb794b26651c5991b12e4bc630aba168984cc519961469388b22654ca28ab172284358731522444698b18a46ca39762dc8789315a2250b15244c4582597e14e1acd59c226c2ca5f840a2e43831d2f0bf2ca45c2997f42c8d0a730c31ca1846a8a4f8638a09211525c44c98b2fa514aa9332054f0930b890254a1e0a918a5f44da5e2064989918613c44c9f1cc17e31c5d8c51a4a185312627cb288599629d6f08798e51863a3618e5b84f8bf51c2cc45c9f2f45bc51d0344431c6193b21618c5d91349c272879452d649c27cbd0e646c4b94754c5541954520614e55485899166638aa97e2dc8ba3e22e22e898bb2acd30878c723653c55b66102cc84696e25c43c8913e21e5e83588e2368f9472865846594b26294846d1f4fc18e17a32d6b09e50ca989794618c87a1628e8a94b27e65caa9290cb2ec28d272e64e45ad57053aa68888b84496e898c517223e8d8a11523f88f8399131ac2186329648c2d86711f42c2dd170b714c408911a613a6185b88e2ec2849717312e4a4a992309e44c5d89110259845d112fc2344b89a12e1525f8d210b47ca305fa2e4d845c5c97e4fc9305f16657c28d1f32c28a8f9532c231c5d92927217e8893e0861966388b8e61acb18bb242504a98c32be28c9393f4ec26c2a46b0a146c26d731d21a424d1f0be4e42e48f9270a616c3496f14625c2f98e2fc5985b8c71722fcac89b25227ac28812e24844ea2212e2ec5b96527231d3b43c136878b710b1cc658c72f4db))))
(br 137
(br 119
(k 9 34 0xbe9312ce53cad943296818a5aa6262ab84f9122224c9731524fc5b80ed311225e85f9561474f5170bb2b44f56f13d2ae2fcb0aaa1554c45d8ad4ec4c42dd4b27e4ec8b8a930a5749d05b8da5095913f2765648b9752d650c4c4d32de12eab94b116a28b194739c124584a11222f4af12f16e51c4b8a313e1fc26d1109d39c52d172ae2bd4d21e28a30c3f8bf1a62ec4c89b13e2345197f2862869e8a2a5e13aab84ea626745f5030971764fc665032e2a085486d2bc53ca11452824bcbd4cc136888bf0bf4c48a8af0bf3145e8a11472faa78a79411d426c8f05da82b985e9412442ac8905c9115045e8ab2fa568ae99929a9e83699243d270bf8a3a7ea299511a28c3a4b915654cb58b6aae282889432760b95059d0db15693843c895e462c9db0a3525cd5526212e45c2256f0c355c568b71725145492f12f4cc51c56b32156a6a7a8f84ed4b15e674d38471a609e0f4ae933156ab85d0c30c48a89704d95eb8850992156409991536145844095a142224bd0ad27a324a39521ce2b4648e62f22aeb088f18a514584a123e23e568abb124c434c9984b9564c56f3366145f93e15e52ca29572be5ac13cc31b60a36145fa4e152a38af91634c51d3b1333246151550c1cca185baf649cbb08717b2dc9389f1ce47c2f5574bc29ea58d314755cc683aa7a2ecb985d97b2fc205850652f42fcab95d5c4204ad44529)
(br 109
(k 8 27 0x15e20613a938ea27e5f85b8e64545542fd1f574c28810af2a42bc274508ea2fc1e8a909451c248b228e2bc9708f88f97ea38b616e7583a83aa2a4f494a660eab194514317e8f9030d22a44d8af1420944a46d1294cc88a4e28eb884554348c2deaaa7e2aea285f94507347ccc97d0ea59ca98af14298850d272464c4e916714f49c4b89b24651c98a9a17eb196127c5e88b91114259c4b88b95e27a938e929a4a45b91b2ec31459947141224509452764f44b84ba2e4c4b9898ac224e4d922282252a1846a222e2c284f8b217b1434cc9f1c11d44b95d11aaa899a9a14d49c91147266818a3a2a11250d671533164a4a394f47c8b89486546c2aa3aa7625255d4509f4c44ec48ae60af16e2cc751522aca2a7a73854d4711f12ea294d1d258439d3b054aa62044d9334f42ae9e94d614534b0a461574a499af649d0f)
(k 9 30 0x15250c999ce1cea596655c3acbd117266bf96328e22e4d91b1172ec11e8b94b24655ca09454fc8a85b4b325c9d8a315347c12939c979662f4b99610a62244d9572364ec9f92328eae82a4e72ac67422e739665744d93d28e63cb196117655c9d93f2464bd0b0af32427cbf098a2e4f4a38b1aa6555270af8a2a6655caa87306921693a2e18c3688b9162cca58738fe4448d8a304fa2e758af32c0af4bc888b31ce758bd0c942c8a92712e2acb189fa8e28c4f4bb09f26c4585317e5b839c2295a61812e5693129a63c3a8670fe21c1769794d17a6147489b27c25c5eac229ace9272e613e8883896e8b9292366987582a4af45cac91f13730c4dd110bf5ac27a2353729a4455f0bf12f17e584cb2fa30c5493a17e5c84dcaf54c9d8afa8e22e1248f8b30c622e7089311a314518bf1524b82bcc345417e8b8a6a3e4449e91534c30d1b04593d4dc4f4a913a28c50d532fa15255857a3614d13a17d470d615a8d97b2b6938939861561169b97e2628a9ce818948224e7186979852e21ce8f8a9ace27c9193324e2fd0f)))
(br 143
(br 86
(k 8 27 0x3d95b2765142f49d9266984791627434d6f14532c27d3712228c5c84f8d31032346588b17a23cc70a59a6cb8534c70af9a63a48f28632d0b0f71965785550321c152639272965bc9d8cb06498e8589d172384458935ac31c554d346c1ee32d6b2ac485290c730c31c9d9a115e24c998c31454850f1034fc46c30c7f2ce24c54863a161314ccb317221cd097b10b45c45ccb39c2f25b56f25e4f4a28a5aaa186d2857b261867393f0c34ccc28f707326663842d4b2ac5d52715510e8a8a18c740c4b899859a1639c6703f9664cca90a90ce50c9e8b928c66cb8a522662bc8891508e224438a71ce8b84bca393e57c45853986102488b79562a45551734cef)
(br 95
(k 6 16 0x69b269b93e638ab1313a49ea064fc878879b64ec50c87a161ee948879035ac36ca1a8e1a640c64a5e0b336d110b71634cc31d0b19622cb393b2d64bce7)
(br 158
(k 8 25 0x29a10b28d472a64cc5389323625c4929a66ca589717a59c4588926e2e455a0628451c9b85b13718e8194d2bc28c50d470d229ce70af1de54c5389326e39ca689711b4cc638e1206598142949991b4c3059a060e6166489de42c31c670734a41d4b70912ac5e9bd34c2a6599371032e49d9330b32dc12648a16122c58a1ade4a48d8a106726673ac63123126442c93718e2acd096d34a664751631b6ab9bd25e7b8708698da5485791b14711b31c618b736c644bd9661523bd43036a96248a5a9a4cc30d27129092534a30a71462a8618b325c55cd29ee18669a1e1b646c36cf72061026399616652cb78d894318e59cbf933276879571ee21e6d9550d30a9164b18ab28e21e6da3627e5547310b28eae8cb5140da574b329a28c6191b10b32cc9)
(br 167
(k 8 23 0x2ac42d6d286554db0ce31c7091b11b40c5496651c262aa947282628598949461225787b0e658c5591e28e3dc8594208240c2acc72aa23851c878b89226d85917a2a43f89722e454a28672c64481b63a96651c5196e2161ce87843c399b6998a1a522525795b059a165592322e2a68186d8c52ae554b197522e5ec498ab31c9793e15214d27c8f0652cc4b8a315616e27cc712131423ce911b4a451d2f34c262aa88a9124fc7399b2224a47b94e2065a4c90e718e19423d0314646cb59291ee554484a299b31a4ec9885936c3991132c1b60f89093b28a87887a962365592315324e8589884951c4b88d90f09f4849497b34c34ca70ce236266504c714e4c459a0612918e6990358c554819961962368199212249d111271ee28c4b84fa662a69d88a9124a428cb714b29c638cb39c53)
(k 9 33 0x48812c8893e25cb309128c9d894a1e2b259448890aba53840a2a2bc36cc517a26436c5b8bfa4e39c45a865d44988f2c656c5193322e55c534cb27c9d8a0a0629a55894b160a336c6996317a488819534dc36caa9155ac5050b14d3a420448a3626e1a694a1e1de1cc518879b62bc919750db5ac36cc30e940c244f70d314640d6314155436c749551422bc498bd0c326624d3f14d40c919751324f89091b1d427d1535a075534cb2520d351c5b8c3196978504a69b645c5e90f2c668427d2125e264948cb21673b5204b146b886917a0ce515470911ee455551711d451d290a132c5154d14545c5752109d16f23c558e71d227e9b8a31692825c9231434548182bcf70c33bc938c5a0628d5703dd9b246a1a520d628d2f27c28a54929127286618d309e25c51a1ecb9124c4206aa8c72362cc554e714630c3bcd31ee5745556714d06514e29a4c4ab0a759c0b4a695e28d7114712f5159908a95566c538a1146564938d3276c28328a71de554578b914229a4496f24e20853aba0fe5e9222f624418e2cc911947b8a917a45c91945242da87394d1ee28c8b923206206989212522ba40ccc8a922eaa87796eb18578892421644e8ab0824c45c8651242cc5385c98631c518aba5251c2a5230c89ce65cbd85b11655ca395915ea186d9213dc276549a61869b894a4e878818e729649c4995508f15e31c819b62c69884497a45c698a09de2dc908a91031a62ae514b79b62dc5e8a921e152498ab2c6484534cd730c308740cc9)))))
(br 155
(br 119
(k 8 33 0x33a3da6625c5e87111e50c4f95318a2e4b194f16e284988bf2c28b8f72424a49793b24e4442fc25c5bcaf4ec2a4e705333a2b40a93a1ce4bcb185f19209c398f75cc1ed1116e0af584a110b27cbb11217a15a4e42bd432429393107f4bc4f5112e242cc30bb21649cab10b1732bc9b05ea4e2ba9091509e2a44b8731ee4c430d2f1562fd5705d8e725e4eca085da8e0f42c8a395a6d4d4856a225e44457d09b49cc2a4217e9885698e1115b4b09592ba61491056a42998c9073ab2574bc9614e449c9ca7a2229f8569312765045f93d2c257cb89475542b4448a92ba2054d14126651ca98512ae136164c30671865e85da8617a4385d952076559852ba8a85052f42d03)
(br 123
(k 7 29 0xa9a064e49d94d2ae21c52d2f2520be9361ed03156918ab92342c9e854d39286938810f62aca3a42244b796b16639c9d97d30a2f4a695528217a8a8aaa724f416690a8a1ce9f8a2a1624213e1248f49c2fc819522c213ea1a525d85b4548bd4a45d8a18979664387b0e729c5594713b48c4bc9b0b32fc1665d939122a090b3ac26c5f8af2aa2a49e95729a4e4b896727e31c858532528782cd431434bca59332062ac4d8c50c742ccb)
(k 9 33 0x23d614f51724e14e27c4d9212665689108f2041ac7318a264538408ad2461364797755430c9715e2b23a855c9f15742c579771ec42c870b6619412424c46487b236614bb9172c62e285ab61364bc46af615a9d98e14b18cab04bd7d26c17d1753c0be4d92f2165f8a78bba2e036936385171832bc9f0af4bc15c35062a5e9e893a8215e6184f8cda4e5f89ea1665855d2727a30c8b9162f632e22eaa9c22ac2bcc312f5b423d0b17e5983189f24617a2b48f2f629cbb93b0bd9365794f0ad4bd471330cb48450d271722a4468912ed030c75ac948cfa7e2dc878be9752e2554a59772ae4e4618b313946c5b53f03529c40c63aba5642ba9da8a2845b94d057a722849897242c2765990b12130d0f08da769e8194b30f651cad9bf17729c85898847a169d83256128429c5497a53457c8597326c23c59a6643c42cb7057a0611e9da5e8b88b8bd1434845f92332c4ec5fd2150426c5b9431524bc648bb166949d604d1922644493f40c5587527618e62813ceb5ec2064d85591e708558d650c2d68b8ae09b15e639862b653c998ab27e48d270c343c3ac3aca72ec3ac8b91625e45c7f12f1522b4ab94f11e4b82b96622e4f49d91529e49c598bb21e8581923d8aa88591e2f97b2b61d4c72962ac1984911250c5088b27e2ec9f54c51c9d95927a5049c94d11610e4ec488a910322c5e94b27e9395f2861fc49d0b14332c40c8890b18e2aca293d0c757c57d7b29627a6593b45c40c40d2727a5ecaf87f2861cc5daa62064fc8594e16d2825d8a911e2844494f2ea22c5584f88d4445056b1714c4a39454842065d9472c619c3896f2ae31caf87f17a9789893d17e11e9c8cb2ae5b42ed433ac2b26595d4a407f23c999432a631cbd8bb27e9392130c484b708b9561126188b9d62722b4cb16e4fc9084589d15a234489332065d8458c3156174c746ce7)))
(br 152
(br 144
(k 8 27 0xb9936206324104a190317f52ca38bb12c51c36aa60821a8a59460f424c755845d89f16e51cb98a125e45c9d18e28c32c811ce49c5785d06926d4d0ab8cb15e28c938e727c39cbb5e4216b0ad20ef1ce24c639021c56d18a1172049f85316e2bc2dc9f1ce53cbd0818971764084d8ba1c4638c51471d49f8b71de39c5e8c315eb881a45f4ab96927d032da5145e8e715e328c68b9a8a4ecab94f15728a4f91a2ae25c34ca713f31c9d92708d40c0d226cb493a998398972664bc6187f634634af2b45b448cf71de1ce9791712e49c5790327651cbf)
(br 94
(k 8 27 0x12214277831c9f0e629c949362b431c568eb0ce53c29d672764fc5988b2041a4638638e64ec6196f12622c9f89f25c409662b45592714624c758a10b25cc9194311627c538508da4fc658fe0409de50c9b2e653c2b8a723c59c4597328632c0e85917625cdb0268d21b4af16e11e204b68c70e62dc778cb2521b42b4a139c0a29768b85d26c1346d0d659431d2706a4a4648a70b2104204ad091284b6a7a10b3bc918a60e71a46394f1de28c2a8671861cc5784127227c65)
(k 9 28 0x1ee2969796119248ca18919d62828582853d2c626d170a71dea382457b11e166698b2a8642c4e8ef18949ca085983bc9124e32ca796902274424aaa51d110bea225588b9553250301cd6127c9e84e98e11aa397e0b324649c3894327639c208ab2ca488c90911d45f8cb2229ca0653ca393d2de24cbc888a5e2f2a18d6a7635a444a1a662fa8b8be90322e4e85a4aa9de4fd2913d17e758bc9ee35a858445c148c55494b1a1de8a8b58bea5e50d450f70979962cca18ef45c9393d5345554108d05fb4a888188ba2b4af8d6a4622a8585fa6615a454b48d2166328d89291b63bc469790ba034be8656f44559d1b1634a29415b462c919272865f4a984689d26d650b314b40c5bc2753f2f632c45d450499b68a84fa9625e94b8259464ca594727e45c6d1173bd612042225689b11a02c8d28b92258429888a46206938a29032c25f86d90329a4e44796127a26ccb17305a2b44683a06945c919271de584658bf0c44441c89210329a32c9d1140e42b4752e411e368ad02429a659452c2a08979392828a85150b12f13e2b4b58bf2828189394b32c758f710313f28a8bac225e5852304d8479968b92f28e0ca91a9a2064ccef0eb2d25b49389984d8bf27d0327e17e6d8938db29640cef444810911110f4938752bc164919272da0d2aa91529a22e6585995a29c1894214734c9f8eb26648c59ccb4a59910321618e5f8931762cc618639b62dc48c57d3928e136ad94f2fe5345b8db3dc2ce859ce32c16119d030bf42cef1232da26cb08b7216515430cb0332fc32c5988b12e2ec9b10b2b488831c6332e2fc54c4d1765549194711e4cca18c527e8186589b16eab85f8cb11e0da4d9b61b62ec17e819a627ca2834d4f31c650ad2e61d44695708d122a18cb39c42c999de15a11a4d8b3176122628bda062068584996e196739d608a1b42cc9111e32caf45c3bc31d234a571)))
(br 158
(br 147
(k 8 19 0x2244888113223c2fca30910aa538d2936192154cb18555c1b64089b25221c618b715632dd5071054664408e71b6348a10c30c728c2848b8c732ca389b2162446984890b29c6648b9ee20639c4c83490e77877992ae8af01d07f244349390b22641464cc63929204208ca224508c915a5e8348d28a1244948638ab252614519320aad68b90ca15a1e87111a12840c3d2a41ce948f718e2069c93318632c32c752362368586d8d324451c9c90f29c6485786913258c548ab13634c6d9572661c41884d3bc6d)
(k 9 29 0x2b24bc43d431925353314e26614345d0f4ecb195b034c6393b43d2f2c65cd53117694ae88ba9ea29332de1b43a95d0af3dc4c8c911636c878a998f4e4b18873bc2fd5710f28c5f4b49852e656d4b06da6665888a8e0da43cc306586593931c5b899ab68b8a92aa43ca194711630c6d8a717e758878a195b45ca793929629d3f1170aa10f272444b30b32fcb187129a54d33117186638999ee21e5188bb4a276ae94b08796629ceb11732ca39ce01c5532c29c8618b22f4508ad0a1a2e5e4a69022babf8a995297816c574b31262049987110e5344d93b4bc2a96931c24c5d8e758c21d470815550315b1a65583dd3b28e5bcab96327e3ac53c9f84d8ac9b69c850ac22969d8bd8ef55c2727798634c5ed6313b2fc2ae75ab627e97856cd329653d6743c176b4a8613b3bd5d1969489f8324266649963ac584ef1525fd2f29a1363ac50a062665688197255c7385d85dac243ca697f30a2a456a761966395915651d172f2504a9a1606391e2ac3890314658c31d2f282a7815e284bf89745ca992928215e9d9b629c638ae9692962bc9f96340cb30639a64d88b87116e58c5192f0d626c8794d51c36d0b1a521e5682e687911156574d3216ad8c902bd3918e60cb58a716159c88ae62dc8594d2825945088794f4ecab89fa5229ea383254f4bc26c29d0f56c4ec978e6758b98a716e4ccad97620636c879860db11e8b8eb50c2166389b2de514758a30fe2bca59571862acb18bd1922b4cb03f9170352a4870da154a387111a63c32d6329a2dc51d0b39d1b))
(k 9 40 0xb79032361728b90f27e454858998b953caa8bf1222ec5e875142286ae9730bf2225f5392766d8a716e094a866da7e1cc53cb30bb4bc39c99ab617617ea39161434cd150db26c13ea192f0874ecbe9a62526385f4c72aa664af93f0d662c5554b0af54c5093b2b62ec4e921116818698c51d24eca09562d2574aa9cd0b9504c31552e25a50f1331434e5170a1a424cc63a167782aa9492f1162ec2f2a19712aab49210baada286c2a82282ae9170be8f629c358bf11226c53c8713a554ad88b40c31d0b0b930cef23659567013928e6149d9b69393f0e61b653c3989b2d64e5331929490318e29e484458912cc49c50976206558a79d225261890a2e29e85863a8277ab210f14327e30d2719231c13a8195a1b65c8bb0a155450d330b365c43cbe95b5cc979de24e9c8819362765f4a98c725e8b8888d646d4d039c9d8af2062ecc587393e938b71631152b52f1b615a858a690b2668786da2ea189b1d646c5f91e32c9184ecc89151b64e49f894a662868b8bc92943c45d4d13b56c42d571d2554ef1263ac39d1b19648d450ab92f05d8a19b6714be8559a6908a1ab215a618a1a9a14f43d5b15e54d3b22a25e9494111525236cac97a1ee9c9de24cb2817690a8624c3389f15e55c6d8c318e56c489592824fc8b93940caa8eb0db48c45ccb11746d61)))))))
(br 106
(br 123
(br 129
(k 8 26 0x28cb90332ac8697d0bf10624d3b28610e45c468be2869791f1221ec10e2ac9b0c647848cbf5b42ec4d8a325c26cb50870e22fc3d88910648c8b95f23e4f84f8ea10e1224f8991642ac1ec9f31421c3d88f0e628c3e8b518a1063695e25e0f68f8aaa562465f8af0834ec27d5f10d18a558bf8ab4dcc70c70c65948a94329a4750b0478959066393f04398e4f92103128c8f85187e2fa398b91472bc4ad7309b2ac4b9521362ec5a90d0e61329587512b16a44c5da7613e2484f8b60f68f86288923e264368c72443e8a499d136559a60be59c3a83322e45428c4f88714110e5c88b88729a474a91492ac234af47c41c57d2309b49c9994d5f44bc47a7610647c5d89b484db08f26650cb391725e48c5352123a2ece7)
(br 115
(k 7 32 0x518b51566387310e4795f0f618c388690fa59c488b908927c2a4930a926450c9d16a11e5588f8a96ec1124f8be49cdb02a4db0a95ed1f0e218caf85f0ce52c93a9e25c33e4795e1462a48e90f15e2ac9389712627cb70a78b73ac298650c64bca708f9d61462acc70f649d5b0eb4dc2a69b97618e27cbf098a8623d0b12129a5b4aa86526220513)
(br 143
(k 8 22 0x134c748caf97e2e49387f0b923c18e5596e0fa8b85b95225c31c9394e1524385f0c52442046908f1522048b87f12e15294831cb71cc2a54b09313b2a4288992964dc1f91729c5a85392233aeea1826b164bcbf8a324e17c3d94d1325ec4488f27c2644fa2614f54caf92f246ad8899566980a4b718e5784f8a713a4ec31c7b10e1125585483e98e4981f9462e423414d312bceb0c70ab3ac5f94310227c9792324e25d070870652e427c731221672a4a6939266454489460c40a6479262d42a45b8a3274474398fa15223c4687d06228c2d932132112478d227e2724789f2ac43caf24e2ba5cc3f8518f621cc48691261229884f91a2045a8519320c54e50f0b908d224419522622e4af17c43c5a8a915f2ac1f4b705b3143484189a13e4792741cdb)
(k 9 28 0x5d91d11223cd3194bb2661fc5a8eb0f63151705a1443a89909d1a625c5f50b2be314468a30338c625d2b1729d8a905b17f2ec878b91463ac8705191e89829ca92dc11a54a0e1520692dc4bc811925383498e16a488b9136264898699462ed0d0b903d92b29c584bf0fe1d45b88711a2246290713231c6908328c8987e18e09b31c6920e44c5faae0da2fcab14309b0b71368385911a31447841ca91225d847a6216e868d211a4ed5708f28c5c8479566d82a44da2e0fc3f92320e36c2ec4b91a1ec3a83496e21a2dc469071b62a48906da1a5188693b17e4ac51aae09729ca69390ce3246d95716e28c2c8710ea1fd3117212e5a83da262689f064a764348789714652c5589da7234c5389da6611e9090b24624642d31054a762dc6998f05348485b0a18e2dc859230c72a65396b20e1a69789d9b62765c8a321e9589588590759c9b1230d316a57c4c4b71562ed3b1312d6859071725f8979312564f84892b0872044ca262423ac17d132564749d87594e4bc6246da1e152918559130ab13e4e50d282474bf0db18e85aae0ab48c838a098f0bb4bc5583f0c748c4fa562469988712b15259d0b29a1454ad0f59418e4e4bd90f3ac41c149521569596d12e28c699430a995218c518ab26253847a5e156918699020732a4bb0b52462765d8ab0892dcbf17228610617ca591d25e23455a0e6d85b92311e21c97853a564dae64981ec978938c7256bf8b512e2fc9f8152a4976515210a923431d571a4868ab17227d3713113e127434989752425649c9492ca29c8e9371b451c15294a0e23a9b8a1a1e45c31c86a6218e4dd2310d10659ca988f0fa1d41f89114b4c4879232864dd1304da1a21c4794d11a909d611a1ccbb06516e1724d8a191a484238b508f264438a907e6d85a8a3a1a5f81f4db25caf))))
(br 109
(br 131
(k 9 34 0x27d0317e5243f88f02a4a49d94523e2344ac9321e5c88193208b0fe4f8711242043a9761a426c4384f8e243c910991cc20624cb908e49c3388717e12424c8921e20ca185e1362e4450c511a5044592d0e21445d92904f98a3ac4388d24c8b93b16c2ec2349496f236a19551161765f9ce0992fc63044a8610626c4490359c2c85125219caa90d27618c47986041a860b2479761fc4d93a1326385f92e034a4e5d8fa07f13621c6913e50426c9387e24e9d9291031342451107339c38c4747f24c1fc618bf24e8f96a10f67423c6915d454b2846a220c42745909a20c5a84f8832240c42292e30a8e85748f4b46144e9360d226c8aa1a5b813e958b62564990313639c2ed1115d4b44ac8f92d5244ac3a86d2442ecbf8fe12d40d2718521a1162247d1228e95610e1a423c5b893246418ab0831cc8e95324e0c65c88e9361362e81798a20639c968b71d643c4d93e18a23c43c8d2ec1c416cca90e54c2346913625e81834a4647440d2706286a18e4da5a18a1347382691a40ca48bb2e59b03890e11e3485d18a10e458419361363384da4e2644b447c8727c21c36849936234b959ca9)
(br 143
(br 95
(k 6 11 0x13926631c38c7f21615e8788198a34c21c3d9431a69385594721e5b855a3a24e314998d32522dc49d0f0e62ac9f)
(br 113
(k 7 24 0x4692b0a923c8592712611c15c938750fa87828cb73141565b97211e3284787a11e2c87105b8fe4e8b51021492e499087946524408991262ac8908d95213c4086927e2aca489d13240c4996d20c21d1d07f12621c5c9032ba2043d87311220c388c52162d44e8a324428c4e44c9522dc1d49d12624646846a1e1c428d1d13f42c52c87a8e21e42c8f10b24e2243f8b511e488938b51321723f8a911e2cd4339c2dcc30b71032a517)
(k 9 29 0x7118a43c5585490329643c34851ce721e5c8730e721c5a83a8e72ac17239d4121e5149122e1ce938a984b15d28c5594924e205850a917245c4ecab44c5c4c285c9521ccb702e9410e245c949062b28794d0ea10e4c89118616e4e84a54b2462dca993318632e8193e1ce5a9135545945154d29629a868afa9248c8a840a82e691208765d1d0992cc9c839820ce721c5c8b50fe1ce16cab87105d2a4ab1a60ea18e46c8310e5b83993a106498c30739462a4418449562e4ab94723c4e44194740c2dd1303f95628c628b51a644c6188f24431c23c4888728c2a4b71862742a43d1321f430cb916a52d0f0558b72245c89d45c2dc23c5b8a92f650ce713a46c8b96608920d1d5cc08d15c4c84d08d1f45a851922b984724e19c8e89f1262e4a495e10e484399ce4cc28c6d1d618e8190f1262444e9172348987107518a5582b87113a2ac4108f1fc23d0b03f2d423cd30448e61a44e87d2dc2dd4b0878da1cc1b43994920c8e8590b71ec2e8418d25482dcb91522644895e21e21c2ac0f49d2dca18739d623a859171a62865786286289329a5248313a5496649c2243e83f11e2044c88d0e242c698b30d245c7383984f2a41cc549470fa21c31ca32dc10e448468c728c398992661f4478da21e31c9119f18e28cc28d309f40cab0e721e498208891fc244599272bc15c2a4c709f28c3f8af2160fa1fc5796e1cc2dc57a2e1a69385e2f823d470c515663847a0634c8588796e1a643c43a2608927c43a4e21e2dc7104d0c71cc468ab1322744389108724c349062168e843cb72cc13ca593f21e2cc28cb710e13e50c3e8911324e45191131c31d2739c5353c21c21c7594655c938b92361065b8758e613e618b50b725210cb309f2443ac9d0b72ac27441a2e21e2cc224c70c420c690871562cc9315f42d2b)))
(br 137
(k 8 20 0x4cd0f0e34b4b716a2a64f92713226c558a7a222442ec38c47aaa43c234a922a11e3989393e22e5985da5e25e49c9b2bc1a423ce322226c2d88958c45c9d8830b643d2b0bb13111a939212e621c08aaa94d2a4a088ba8a5748a92f13ea384588714745c2d9731c634c388c511213e4d88340c1f445c8f10f19453c470af55c4e89f11726c388c516611e26cab96322e43d2f11138c418891fc43c53c469525044d9432166943995d22a40ca991124c2ac51c6716a2242ec9d0af55c4448320605f2ed272c6222958a393614140c4d93e13b1a4b721e24e2e44d8691322bd2d1265f853244554e328e2be4992f0af53c53d43039a9e4f857cab20c53c8113a10654893857952878939432d42525c8ab22a4490b08f08f1125493115645453c9f1065b88789f11a48c9d92f0292bc9993122a42cb196614727c818832fce7)
(k 9 31 0x22c8185bc9d2ec5c8b30a31162cd1b12616e5482ca4607539c8d88b16e28e938a91660a4af0af0af49c5fa3a42c618478b908f21c9104ecb345c8b92e4a45b9572765f92318e176938e71472ac2353910b18e758910e727c42c939462461664ea8622e2d87392721617e8ba5a1ce2fc938a618e4988b86d0ea244b69272fe2dcaf046a861ccb68bb23c5595e14c5a88114622c388c71a63144e8b717e20c4b8935cc15745c559668d847855a4e42c489230bb2865f8831261562e44b90b14620c9188f17e2cc20d1739c12273a7271a6222e0af22a5743892910255c96a2e20c2fcab09a4bc4b89f1469888ba1624c8194923ab0812f244c716e4853102f1c619caf1315245f85b90627c4990326c8786251711143ca193f063a2e85927085a222249f96e06916e41a8e22e9687593e13627c9f90f4cc25d1b0832ec2dc968a3292718878e308e55c398671563ac4389f22228c5c89b24c23425c639212ae1b4448b5132132878d24b44b49b06748c2645b11121e1c43688908e4a44c89b24c5c8ab13e1ccbf4ac18e818ab0910fa0b24795e19c1a44b90612211e4194622e5d8918b61310e245c9da4e3145188f1365244b9c61c68d8348af2cc22e2cc9b3ac2bc9389743c23c9384d2524f8468a32ae1c48e89b16a27c5c8878fa5b87590f4ac2fc4b86716617e819431c63ac5589b24d0d))))
(br 117
(br 137
(k 7 20 0x4d45c8187d05bc959368390e4dc868c50fe28c8f90f09f2cc2cd4312338d532d228e87854a9a5644348b20627ea09072221369684f9762cc504a6a4214d1762cd1724298836a5e5788b8ab22228c5490d0d25ccc392b28e4dcd32163261361f4b8a225cc11aae893554a38c915215257854a6e29687827caf256868559765b84f842cb308251c5489108d2bc3383896e1f440a9e2422ad7310370457d3114f2065c8a78a945c2ac8914341ce7)
(k 9 30 0x23623c234b713a13e2a52f12604f2cc449372924b44c8911062052b0b310629c7186491e5551f11f0892dc9ba7e1361122a4b711e8389085996e5cc698ab0f6314418a726e16e4785ba16ac854911256458a3a1a12b27c5992140c4aca48b326e264818913865ac9f88f13a27623ca908d12d1ccae85489e1ec3f853a1a45c1fd3711612647a420ba4c539051593484ac93f27659c4782f32a2449c99723a554c297f06612f24d2b0ca2251f0b515207c3e83fa6e8398e12622d212a4599672aa5642a4830ba234448b5122274ab92d27219c3f89913e594485110959765bd0743c57c548548a623c2e8b725e0a753c4889950caa890a9240cad8a7847b0a9b8498a188353c458b513a245590bb41c198639127383243a87b2da554b891a24224247caa8da2e48389911a5483d0b91f41b49125a2d4af0889664dc8f8e72062bc14c9789e2e41fc9b07f29c5a8435211f42cc9901f94e408910e71ec27c8f90616e338890a716e4acaa90d15e8b827cb741d4b0548af0b30a738d170af5246388d9ce25a4d84692140d3708d16e4b4aa86325e27c1a8e316640d2b0718b62585a81f93e2dc639791ce8889088925a59ccb94918e166329470b345c5550308927c31d2b1860a629c690a90fe57846a222427182ac7190318ec299742c97a3e1120962dd2b03526c719260b30bda4269c6920639c4d8894dc889493225943989f5a42228f88125a2bc5d8a1a5e24c40ce312d22c9b849a1e28e45d29236206618468a92ce3152b05795224cb741c8708314b093434a710b55c23c6703213e4386310b2cc4ac8b059c43a3e2cc558da18ca912b29e978599212bc1fc7310d2ec166468870c642c54a0621e4343195d0e62ec4f85f2164c49696e15243c8d8b711661447ca711240ce712d26ca3))
(br 113
(br 95
(k 8 37 0x8b50c4c4349162242787f08e4c43e93b0631cc4b8831265ec1590210e1cc532ae19ca708b9165c87123e23c2ae8b8e72e24ec4b86725223cb50bb0a194e938f6252b682054323e24c1f8712d623c3d9a63144688b94313a2346288f0fa4ec8f85b14e4c843c9387f29c478c511734c468bb434126868c913243c85885a56518458e723e1545c9561320ce4695e12b2e42d4590ce26e738830a3234648a19172ec2347308d2bc2d4710a331421c4788b18a558d340c2344748f90f17612e34d1753c12e3488e5ec24ce707d4341f5392462162347393a22e3987390f28c5784096a13a5596611a10b25c51966224b7)
(k 9 26 0x14e878888fe8b8b712617c45d1f11e0fe23c5b8b30b710d2cc5c84f10e2aca4a3e5185990f0b230c919370c622caf08f90e8182ed4908d40c43d1726222c3887f16e49ce70438af292598e715714328c95a06ac8578972da51c388831121fc628c314e22c4d8ab16e838738958a321c8b90306d41c2f95914f5144b8af10722e1465b89715e17cac88123439c4d06d31425645c4690e2244b85b14947c2f94b20626c5d0a6a9252c418fe256a98a6a1a08f39d3311743ca927e21e0d25d93f11d49c45d2d11d43cba902514a70e21312d49718a2823e821cb3234234ab087a864e840a3e14e20839c39961204468a68fa518b893b23e9588789343419252c2783d0b24749b9665b8146a79ce818be89396a5349695e0570a1a1e3685d28ea282bab262c399410e723eae93303f94ea48a2afa286ba90d1592bc2dc7111f14643cb08af11a514830a712343d2b057a1e6294d12d26ca948420c21a4196e21e2786314521673887a4e28e1472a4af0fe1541f8871ce4c46708b21a398738ea26248873a2a24e5d8548e7574485370e7146408534b721a2044da2e1262765d99915e454ae88118648cb69272a639d0711715e888b694d29646c5d99f2fe4fcd29973121ce969152f624c9d91718a4844d91f1a6818548934ad13))
(br 115
(k 8 27 0x63a861f4a994b0ba29c3f91724291840828d432d65fa1617e5c89104991a97816a85a42af88595622e14d1b10b2dc27c47a4e0b3071485030fe29e8584385708190e5d87f16e13e4583f96a5f8408ba2165385f8b51212bc5c8a7152918ad94b22e97832a369b85585fa164483394b1523990f48c4b85d0e229c3f9270bf42c28c9327e1a442c43d4f4842cd2f1212ac2e6908c746c194998ab17c292519722164884fcab0a911e2ac3f87329e63841a9227e598bf21c2cca18a945c48c5587f15249c4485f12221c9f47c29a40ca98a9aba51c51caf2622062bd1750caf85f85922c20c3a8e229e4991b0fe17e8589091712727c8a96d06540cab14f13e5b85b8419661665585d2a42065e48f1321f440c932621c45c88108b2fc2fc7f0bf574531031034b48944c4a42822bcbb0bb27c5a90f14ea184688f11255c3688b2665488ba461fca583f95654c2ad1b14128a23654a262dd07)
(br 135
(k 7 24 0x4ec23c4f92f11a2dc4ec931162044c88688f5bc4343d10627249c4587b11e2344f9471465f85f8a32cc1265f9761172fc86a6e3493723a5aca692916e2d44488d07e31c4793912b2b64f8a31264385da262561769d8550da4443f89323e2d5210628368934ac8722610621c5991a14e24c8f88d1744481f946549a62e4ab8af)
(k 9 35 0x15626c16c51c5a8730bf4345984d92631451c7b0a3a564ec8e88729a23d0b12b20c53c4994d2be49c4888907b20c28c8713e24e4784f97e17e0ecb525e8f89789f1672fc4190b18c47c938631261ec9b89b07e21c599566388b0439720bf31c9f133126958afa7620c458c529683814d074fd031072aa20e96a260e642c4886911f21c11e5193a2cc9b8a393620e1ec438479464a44face30cb793f29628e939231162e489a861fc2345988f8c525e0fca185b11620e9d8b308d21c3248f8c52d649ca691d48423cc331c11d1312e1fcaf14325648ca7047a0e47c4387f0f6136a192f2fa42c9390d1164ad17043844a3e1a40da4383128c28c5d0664ec50c7312641d030872bc484ab10745c2795209bace4841c41352147c599170634bc8592927e6394b08744c3f8a746c23cb726212b47c1152fd0b44427c449732ca4ec2fd2d2922644b8ab45c2ccb713731c5485589b09f2fc8e8912ee23c4b9732825942fd3b14e54ca493918e4ac730c71134ac51d2d4bc4ac899272e626c23c8930c44c8b90e14e2268f8859172fc27cb308f2dc9c8b60971345991d0f621c0a64bc6187b0fe1d44691342c5489796631c5b8c66b41fc5fad612e418549ad23a8f92912f23c29c912aa0c71692cca9a162d4991364e46914f2ca47d1b0b713e4ac2da1a13e4bc42cbf0b321c1025f8c630c23c9b08f17e52c8f8755542fc2fc572168b8ab1275ac2fca391f11e30c9593b2b689a06085a3e9594d28621c5b88b21a4e44896b2364a4aa88313e26c9334c17e25c8711e1a49d8830fa06745c9b21a4ad030961ec3f93328a18c619a617e91886aca0970bf1364f8a734c3e93f29e8891b04dd4f2cc524a729a14e8889392250c89a1614e05b174bf27e2cd2d12f41c4ccb912614e5585395211e5b8af13a28cbb)))))))
(br 138
(br 81
(br 134
(k 9 31 0x31630c5598e2bc9d863a3619c3f8970c729cad854d390a94ec58d1b10627ca589da6612e3f8af1392ad0709315626d4f08d97b2ae4cc5789b36cb711b18e3845486714e5c4a78c8a5e51d5d0aba5e46c53d472e2958a108fa061fc5394f2e658caf93952425ea78db1262843f92b23e9186d96612f384a199615e25e63a620b736c4f8cb2ec2ac659231762cc4087f1361ec708b728e5f818683a7632c5e8991021ec5589f31251c9193149c20cd311f44c2824c49c9b62cc548991022824bc3f8f60b65586d9362846583397a1554ac930478bd4bc818cb1425d84985b12e20c4d85996e57c558a12e434c9ca9217a32c9892f49c578144732264ac5e89924e6488f8ab097a862bc26c3d84a264db24e4888184ca5e2f49f3dc50434cc72e625cb1957156594a98c925649c408a70b71c22844991b15549c4c93915e8387f17e4c4e31130a3a06999730be55cb38990c32bc7184c96e2ac55d1b10736c31e57a4e1395051f0408710ca22446afa5d44e9a10bd60c8f97932a5744c8e12da978a3942778584bd15f3dca788d0f62a45389f16e0834ecc71562825985ba261265f89790732c779270c3226578af92f0cb30c6da662261de999570ef4c4585431864eca10f734c60c6d8ef38c44c2cc6593e4ac41a9648d29)
(br 94
(k 9 31 0x20429c4984713e13119c8f0fe59c0cc9b2b22a84087f1ac3d819c8113e2bc4787f192064ad19104a1c8439520391921ac811523984883189150c3589713b30c7395930a2764981d0ce2a45789f0f62680e8a49022a49d9a93221ec648a2054584990c70e61064c8a91662081a8990825a815423c9d87f10e59d492521345d985192408922c25b8a990b1ce30cca99933a644ba9651564c4a487b2842288d8ef2924ec972f60bca18a92ec3387b0c61cc4c8510822566392d1020992dd2f07f4c432d130ef0ce8f8288bb4e42ec930a901220e358670fe418564639de1fc3d95326c2ac318a910220c8f0512bc0bc7788106323c134af2447d1530832045258b29e4ec9192f14b4ac705593125c423c510f62bc525a93a2664be92923612e0fa2489f0492b45586b11e2bc1245116a48d6107d0821064092f16e2d45785124e6a47381944c34c738af0e64b44acc29de1023f8b72368f8288810e45853907d0410659100908130c478af4c41040e420ac2488a496111e508284e732475)
(br 84
(k 9 27 0x21cdb1ce738db38c39817a061c65083392e12e358a71f40fa25c5b0fe7083845d26c0d63e8bb2dc0a62090614e1f81a82e8630831fc46c430be2086b0ae474108812641c81a8339022882045d09b36c3189a0e2498134318991f42f8231c24a42045b08190b1c64a4558ce47c7391e1764982d83e89a8e8af8e70bb1cc3f94207f2843183917e0a8408a11c63bc2d88f0f61f45d85f2cc2923f8e105b1442b806c390a23387b20c31c3983e8fe06a478289062cc8723419c1043e89a1c608710467174088830b70ba1088f8720ba498ab0e2448284478c72f2468510e21c64d87f1793840e62696611a4c9920b723420c150e24f836c398bb2041f4ab0be2dc0a48f1420e44483d8821322889319220c4f80a102041052468e609a5087b0930ba448104670b63883913e26cad12909a2044387f1260fc5089f072104448512e41ec1ac8d11b18c4783895615c09a258570f620c1686317c1a8b912627c6483e88717421c2e95a0fa1082e9320e423c5110326c25)
(br 64
(br 116
(k 6 19 0x4ecc999b2c248cc7103524aa8d30a4a3e6d8bb25627651c7089b1725f881a1618e3dc8d9892c25551d08d0ca4f8738fe08f4c44fafa1c2598988b39ce28ebe92723e4b4ef)
(br 186
(k 8 22 0x3851f2462a69d96120c5989308d1865944da564444ec4189a08e47cb284d0fe1ac0525e13638d2d179035174c912227c286a08a09610e2aa80530a5b4b2a3a13229c6385559c5c838c8e9ce16c6d92b0192241542489a0aa498911f43bc524e706b0e68195a08324649c8893b3424ace08fa1064743f85b2262443389f2463dcceac262444afa18e62c419991071c253c359414444f90b1665f4718499a611e6483389325c42c939132565583bd2d5843bc268671ce41ca18c910b25c8889307e18c70a0612e27cb09431c234ccc8c723a3dc52d0711f48c648859c64ec5b1414bc75)
(k 9 26 0x6a2e416624c899070a22984f8d629c388831d430c9708327446819ce71f47089b1220671f41f4750ae21c3f83f1264444e91f0338fa41846aba13a2389b04d1c45519304bac2266639de10e838c30ef36c31ce703e88731c24a3e18e8d8c183e8d629c918e71233dc8988f95636c3bc4f8f712e384831d431c488ad14e25c3e84f84e122238e1136a9846ce70bf444ab9231ee24c95a520e747d3b12925a5052f0438470ca5241f84d0d6106738711122b44a4c73bc4d85714e24c39c3997e23e9d9c61de39c6d8bf1c226c7f17408a2cc1d07324c618a71062b4b320664c618c9a923bcbe87f0e74c43186a186115110932064ecbc87f1741cc42c6b24e34c3f84714e23c318c2afa1f85f8b60e60e69d87b0e227c4b8490b61fcbe89a0ef186c980a11a0cc9b015cb51c44c9490c60fc9887b09a1ac4685b59c4ec31c831661fc5389d97e26c19d2711e718325293844481c4b522225c2d863093114b91220958e61ce818a0a0e20c439de47c2b838c871c4524f70ef09150cc712e23e20c4b94349c318d308f38423c7f0e723e1fc959262e24c438a36262978ea13b20c19c8911e49c9783f08f1441d911136286468338fe0e65f8448f611e2cc6309f0c711226c53a9246c948ba0e62244786710e244e702fa0c8ce1ec3188f1c60e426912ce83a92609b0e6a49310d40323985d10e3882984d10649cb9155ad)))
(br 34
(k 9 28 0x39c4e8b728eb996114941c938b730a07d32c5ba5620e5d8838be176978a395e0e64d9b61765f8aa91b2624b49192f252574a110b16e4a44d8632ba5c85784904911a3e86510e0b316c0a98507e4acdb0ab0aa194290a12e40ea5984717e16c9689b0bb1942fd2b0bf57c5247d1041f4e106d91e11c1783f15e21ca386d8ce26c5f8a2778584514e414450a3a07d23c4d8cb17261439c39ca117e4bc7b843aba0e6328c625c18c438a112439cb30ef13139c978bf42c4ac469c28189589588f0a393a3a84da5aae83e9470ca5c84da622569991d2726381cc8d0aa1442499212910e30c8f8c71262ac2fc5f1c223c8d0730843d98515e0ca5c93e1ce09b6a49d1c22e4359ad3321ce3a85515e1c873821c5c882166509310d623c5587b12e10c2e4210923a824b324e41d4512d41245091b18e2e86983e98e0e6778469b61264f91d2722ba8f92d09239c6587f094942234750ba0ea5a8551c425621cef09d17c31c4b15e0ce8f85da7218e8e85d0fe16e4f84699217e1c8468871ee4748d92b27647c9696603e91a1444118e30c5585b25a3dc4989713e3247511f32c31c648e923c1663a96a1571923dc638291cc4387508710c2f89b0fe154968cb1c571)
(k 9 24 0xaa2e4168892b2084558e12822345f83b0ef1921122b49f16e15c7183991a46c2faaa911172638449b6322ac82097e0c32343b13418c1d49f17e564508b32820844683b1124e829039c7509c7491f0fe1344683b144332a0989222584509590aa324978050a24c49689210e154aa86a02d0c62342a91221c4e96102a0641a8968a2276749311660a45644922232820c20cab27627427cbf0d632c538a095a1545a8920d63a83a972127504838559ce2bc34ccb2c213447d3b27213e23e2bcc750c1548f16a096ab22566393e234208ea23e3bd712245082f2779122ac508bb3423a42eca087513e4691d27248c988b0a562a6125110892e431c4e9b60ef51c42c8d24e1ec918399cec58778a9882b88c606a20c7509d1f43f83b16a2e22a8638ae2081ab320fa5582643b15a21c4903e98e0fa2b4b891a0922eaaa10e18e7390b1b61fc4f966075274bb02491a24c1689a0ea2b4a986b09a4ec7389d95e2ace306198e1084e8b3332508558493823bc508bb09308424c4d1360741d45510e30c1d5412e42d4290241542e83e90615c7393923a38c398c30f60c63288f0ce0be0764787b0831945d8398d60be4d8418fa4689594f11e14c538ea2d44c8a2a48438328ea0cc2187f09202a5689d0651ec1d4ab16e0630ea2691a1962883a8aa0d406c3184b8ea2d80d05228471))))))
(br 109
(br 90
(k 9 23 0x5e90607520c44c931fc264490991a43bc7b8992cc718e70992dc126264810a21248184d2fc1d43f9432ce2dc938691632164c8ab1742e41263a8fe5784c85d32c1fc9b07310e2aca391d28649cbc90b04d26c8909693e0ea20c40929156444318e719617c718fe12c1ec99194738ea18c248511561649d90d0d22f46588315e24e58c2bcb90964442e8168fe166438bd2640c65c92615e51cb185f0d6174329110b227c5989a1262ac938bd0bf17249c811141fc3519c1026149f09f1a47390d20610c9d8cb1c430c49c3fa563bc98844563126264bc8810e23bc819060f60ba4199628e57855d494741129591d106444438bf42c28e409c210224c3587527c42c9893b23a4acb31471494ac419360d27492e08338c20c4992f41cb08638970e61fcbf08714427c6502a06527c6909343420c708b940c20c5c8e21061cccb0c323e4489b0c31c22e45588311f24c4d83f8e608a438598b927c19cbf16e3bd2b08916e26c5f8b921aa385b94739c9d0b30ca23e0c63f8934341649d19614418c9b0578fe5c85789f07e39c658831562744d815074434a081d49c27d0b1171c414c0910e07a6b4812222c624e658ba05e0a20bc8fae2194598e1132132348092222162e898a4e204134b913b1c43110b1021c4979ad27651c8991d2861942992d20e614ac8cb24e4e45c8ea1362625149705989a26c2250b2223f85995e15e25c838c754c10487057ace2e93b2f491)
(br 99
(k 9 23 0x2ac8310d4e45b91123624438d3113654c8b90611e3387f1c65bc38d3f12215e45c9b10d2f42bcb750c39c2fd170914c4a9ae215e6585f9474bc17e418cb0af38d2712f0b94c4f70af2862045e9471324bc558832723a83dd4327c13e5fa1623638c4f90b08a26d1d0818888e720c999272fc27465065906558c30a924c2a4530a92f42ac750ab0a62f44492211a5e43f8708ea114549272bc1560a96e15513a708472f61c4a196d1a649c5f8b72922a5850b395210655a3a24611a5792d2822727088324e0b68e8bf1021c44e4a9171244e30870ea2dc2f97f01212ca293128e444939850b739ca98c327d1f05491a2242a84710225c2344f97e30c2dc1e881096164498fa236474b909f1942047513b31e40c8d93213e17e418b924e4e80b64197f12e54ae62222a68f9561564882297a8382e51129232e9d85f9260fea3883a4e2524f92309f3dc8d90b0bf05c91a4d81f93e1d43285b89b1f44889a32c65c14321c4c91a23a3491b22254c3889318627d5510d2451f1292f411751c831ee41c6183f9361062645f1112924b83dcb913634c9393e1365f4a293116e858498832f45bcbf95708e718cb5ac4444ed2711a48c4f8bf2ac2e457c832fa5cc918cb1562364992709313e6187189d92625cbf95f0a95cc618e612d42d334fd2b)
(br 153
(k 8 27 0xb71c62a48915e23a5988f26258c9c8bb27e23e9588112e51c47d2f2c226c4b50b2465cc4bc948e32462064b889a1a47c8e92b11349c4c53910b51cbf18502b95e8f89b2c6274859220b32bc95a3609cae6579271561544e89b0ce2625b838d311d45cd6312f0fc8d893902127434af92e17685857a8e17e8e84b96523a5dcb98b90932fc968e319647d2b45c2f412b2f4732dc12e3a96605525caf94711a488548b327c2f4959760962dca98a99769689489d176938ca91f0fe5c83d845d61234718a5a5269c226a0ace57c44c9f18654c63cb708949c5cd47136578a088d13e5f9de2be49c8f8b31393bc5cd1b21627c5b827cef2a49782fd1f3a447c4f91d12242c89059ae65e848955614276b895524e8988591332ce7)
(br 63
(br 189
(k 7 20 0xb65489a444bf12727c8591309f2727785588996e27ce711f24427c690472f42ac5f8bd1ce244bb034a3e1642a8652221d4488bd1324784445f8ab16c7191308349c3485592223c9d18610b25e5253f09a59c438bd13e5984f87d26c2cc4c8ab34c44c4f92625e27c47c6909b2f45997d12639cf709f15638ccb)
(br 171
(k 8 27 0x2264ac874acb31362fc478e73065045b8d4a3e27e8989faaa45c7308e8e68589f9534e444c95ace2aa938898e751c25c73986136a181cd1325e4e4a191717e5783987523a27c1ccf71ce32d23095a7e52498857a7223ca38c310e27e8995511d2faa089fa8632c654bf19545c44c24d5325c3dcb712f26273895a160b32bc559110965dc438c321611e448cb1ce918b627e22248d1f12e246738bf20e2e23bc7390719645c86a7249ce30f71de26c8994124e57c859231861ee5c88993e2265b8479ce1ee2e5070932fc2fccb58c554a192b28e48c3bd1717a47c38891b1e262738579961472bcbf08f9c65b8719292464bc3bd7d1362fc5b8971865990b52c4448b83aa524bc6189596e23e2454514558c658489ce51c32c4891247432ca3a0e12f5f447d715051b)
(k 9 26 0x156286554a991d28e7b87baba32c50caf28248c7190b0a3ade4bd1314341c3dce71131c632ca1873aba41c958831661065b85788d12c8ea362e217a34d4725c46c5784b96639c5c9b71022fc3e9762de2de9593115ea48a39530bd50c88949246292172aa9294ac23c6984797625c718ab236b98cb58c15e8f92b2a63dc839751ce1ee988ab17a256c685596734c1c6489173521245b8754745499918d2da1d52f12b23a2a4a092f5642f5292922edb10b1883a22282ae82c97a51c7388d9434c41328da3e32c30e69869aaa51db7054a5e4b8719390bf4ad4907391d46c719492bd8d27eea847846da947c3d88709a27c34848ce72ec6189b14914359cb31a91568687191f2fc152468b30812443dc9d13226c4f92632c136598249565e86993f25609a39c5991a46c47d1d12e13a4f8bb2dc2ca9590711d47c44c9792e26c47cd30b32eca482ba860ca1568392b1121046189d1268daa60fa1942685b89b1448d8bb1d24a440972a282ac8117a434aca4e12627e2cc5b89f16c16c8713630c30d271435bc3dd7d14142c5551313928e4ac4d91f2de49cbd143226af87b8bf2fe65844c4339c2e62d8ef05b50c8e9172725780ea9f98716c9590b2ea12c4d96f24e1de6189f82d95e49c4da8613f50c958f70c632c8389b15628e898e721649c5f1132dc44d5f0ac45c859292565fcba96b22249ce308b94328e2d8bf2561667ba461ce5789d28a5dc5492921a4c4e316e26caf88f93f24620d1711f4bc45c972162464f947071a72554a391d41c41c7184f8ea23e4185c92232ca38bd49c5fc838bf12632c51d1f4ad4b0ab17e45c9c8e728a2dc2ad070af29224c5e9522264f97613e25e598bf1362248f88f93244cd311f1de39c5b88f2261728389d09895e50ca98bd2cc2cccb12926248c8991f20c30d2710723ea3817891216274890ab47454d2b46d9f)))
(k 9 27 0x13a32c3e87b93239c1ccbf09a2044491d0ba292558739312dc27c598bf28e8f81f4bb2f45c827c7308e3486b0b32f46190710e1c47392e28665839c732aa04c0f8a612e27c5e92f15c27c7b15549c0d64ba8e13e8184b9032fc27c2ac9723c2dd1d55c4908304939c4ad1f25a4444ac1309a32c4485d87d02617c968cb2fc25cbd09f40c9384449d11a224298449321c44f8a297e20cb702496e10e9388302632c5e88f2da24e709031a65588890310220c5988f09a2ecb919c5489315e13e0ba4c83dc832741cca91120e6558558692f434c30cb30d43bc4ec8f0962f4bb09fa0e38ce71530ba2f48114712f0be3bca48872ec9187792f16e43491a561568f82ac8d1de54cd323a3e8259491ce4ec8f8ab1c6156448c352c23e258e72fc4ec558ef16e2a4b919617245c658b31472fc9d88b95e112738e309f22613e73b6611a9c827c5791a25c7513b27247c8983a9c632c730e30e125c55153276234710752724b43989d18658c8388993e4bcef0bf15254d2b0972565b84ba161de2343bd072461de958778e2246a18b694320eb393b2161725b8cb3dd5715619cb39170b92fd0321623e69869a763bc34840cbf1f42ad3f17a2764984f9662626585fa2630c21c838e619671881897a0e7388396e17e27c41c8ba522ac8e9390bf4ec4a49d9174bc3a8bd05f8fa1a48b8e31de174a91112dc3bc5b91a48c2fcaa9ce1ce598988831663bcf70ef1c651c73aa617e49976bd8b61ee2349b0870871de23c9892b131234ab0ab4341896708918c3d8739861ee2ec9693b0be598739321ce3848585b20650c9790d2fe6585585990e5e84392626c38c778f72c2434899470e74bc708890ab26c2cc9911b55439d2723a41c4c53b25c17c49c818f766c4d97d1ce2244789712732cb393e22e50c444778f71f43bc8f112286438cb0bd26c3bd850bd49c5c83e8650694c50d0bd2e21343d96111a5543a90d06226ce12bc91)))))
(br 123
(br 99
(k 9 23 0x59d2b20e53c4ac9b24c09f4dd4942c2cd5b1230ab4acbd046a46134a783a9263bcaf94332623c2f8b747c47ca792911f4dc5e8f616e47c85a761d216ea189b2be51c9d90720c42c7497f2be2dcc297329e4c4e710b06350c4c8ab276216499960fe478ef14e0fc4f85f54ce082585f5fc438959366ac9d847c8e93227c4d827d1f2b427c5684b2f47309910e15a1a889126094a908109b2f44c8b30e22fc5685f27647c24ca902429c4c89b06952454821d2b21617c4dafe2564993b3560f8338ad02da3e4f8549662924c85f92642c4d843ae623e5591a0995fccb34c29e17c4393728242c4d8732cca393b2e429291891a6e3a48390d16e1aca38ef26226caf09d94914748c268a3a3a9588f0c62ae5c5371376544ad7f16b4bc48c9d9ce1432da3bcb08e725e42d5d15e51d310ab27650c9895926e3bc2e4988d625eb9846b82156c583d19b26c1ed7f13b1991d55b1712762acbfa562565e8cb09f1662e4778b69c85ad1727657c9783993e55c24d071de17c8588f956156578e754d03)
(br 90
(k 8 28 0xd317a4a49f84d2ae22434c8f14e38434d1f0f64ec4984e96e1de8988fa460ce558438a71567386989b06a2dc258e712606a558fe0509a62647f1262f434cb72462ac4793b1cea982cc268ce39c9d8bd14e2244184395654c19cb70562484f89b0ef2cc9704b2fc19c5e99617a2cc55cef15a5c4a491725e4749d9232bc2cc8597212f1264b8e72f650c659571a68188691727648caa8a713e654988e71262563bcab0e70e95c5531721ad2cc8e93b12e1949189f25641cb092720491)
(br 101
(k 5 14 0x25e69a1a45c1a9572f57f22610e818989490fe5050b24e0fe5589313139c2d93b)
(br 147
(k 4 12 0x488bd14e47c5795d2922a4244ef0922fc5b8d3)
(br 63
(k 7 30 0x5b966474949310f6504af8832ca4dca488e97f45c319614aca099d10e4dca390b25e15cb28b58ca1664783190224c52c9590b13257cbd12b4a4d312944c31a6997b0b321d7310b2442aa2a6959492cc2597326eab8a98bd1734ac2cc8d1d22268f8a9a722444989b20e5589791723a4a4319731321644094913642cb911f049a2e599471525f811869847aa6398e10fa23e27c8d33e2444391310626c9f9732ae24c5c8a948c0874a4ef2bc44ce7)
(k 9 31 0x5249727c1143997a08325d830d350c2f5730bd44c1423995648c4d91e2dc538990494ac8588915a1945583517248c4191319c25c318651062e44f89b11a224550aa8e63bca093f1324bc4793912e21c83a3e11aab825a760e929c4688911e2645689f2042765d93a13e5f846926a28ab91339c3bd0307791717a55c98907296a2816e8f8932ae27450a8a2ec4099f0ab2f52b1454ec515131ce0e745c919411412f49b8a29de85834d2b2765f8778779765c84f8d31de5249d8bd4342844fc95a925cc8991723e4342ec8116e55c2ecbf0b94ec4fce70bb13e5eaf60409764e48f13644cd322e55c7087b1261ac4d99b20e18c869531064f83f27e47c2e4a70e617c2e4bf12e2f5030978fa20c358ad27e2dc4c87523e3bca2877aae1a8b62565ac2d874a46474505030494bc498250a49a60b640cbb055a565b820a9e09422e3997e44c4391a12f27c8b8bf0958b65b8be96748c5245d90e11a8983e0b650416c731022fc8e8a710e2fe3386a2061574ac5b2460b640c8b88726c8997223e0e6778d324624c5d82daf61025e88f05f0943bd7354c0b71cc5d8671242d9ce23e4b8256249571922045e8b9126a28672fe25cb891d282859661293bcaf17329e081126235312ec4c9072be47417d2b1371ce4f88eb0a1764acab91d2463a5170e7206978b88b32be29cb39592aa4e44c92b3bc8f8a112b15645c9d95f13286844cef0872ecaf0779761768b9230bb42c7397a488a9))))))
(br 116
(k 9 32 0x2689b2d65542348f171624c727e30c9b29225caa8930e61f43888341d0311b4742ac56a7609b2351708395659c23c330ab4ec40d892a42ac272638a940c2d48f13926c4b91d2464bc41d172fe28a2a49d3843848b9660ba13745c4d91d26248c978b90964fc8d98e2d4af8b329c27c4189325e30ca593f26648c8fa8613e1cc4b8a728447d13019d030e11cc9d870a5a1074ed4313b57c2ac9b15346cb793f31cab89708d16c509132bc474b70ab1fc0ce11e2cc2f8a71362acc716a8196f05698e29ca596f0aa1245ab3e25e4b833b1a18e8d9452661fc20cb734c4b45753b142434a39230f645c9894949c13e1269d9231554ac708839566387b23a51c5b92727e5f841d032ec13e524818bf226698b51522ecac91d25e244a29272ae4fd0b0a912d1494cc704a7ada1529793140c41d1b063a363f854a460fe5384dca992f5b4b313162430c2a53b47c5b88d92f44c2fc55d4f2be4ecae88713712e4cd1710348c2a51b2b2474c28892268585da4e7385d8a38bb57c57c57ccca5e14e409a115f1444bd5930c57cb7089ac21529c9553842729794321c57c3185b12f4b4d311328a4dc988d32a6b88699372ac30c234c71762fc5652f15f1a45b896aa625c3f8559429583852f16b2ac4393f12e2bca18b726639c89a3e1033851b1390d225c6986713609654c9f10e2ac708554a99432625795710229cae8d346c34d1f05b39c5ba2e26639c958988bf40c5b9570a22ac70899a2e176ac850a364bd0b0e110e46c5249895326e6191749cef1031032864ac3f89b14942c8e9232264f93b0af30c29cd31421ce5a84e86a1f440cab21a24ccb)
(br 137
(k 9 30 0x3a9a638cab8af16642c38d472662a49f55c8d8285574c4a293f2ba1668f8812860bb1ed2f3bc34d370e32fc38d0709f48c16d3b15742c8d1570bf4ed2b08691a49815727c578bf2ce25c3d88715646cef26e34c5055920e4ec4ece32345aa06322252554c89792b21d4648910ef51c8d23e11a98898a6e2be9d89493e48c8594139c4fc81a5a0ad1929897a32c46c618778d64ac4f88d93641c3bce317e06a5d85d91b2bc9687785c5572345054317e46c9b92f20e38d330b324451c3592f4fc4ad3b0619de11a5b92b2762767195712227c5fa1a1ce34c968e313355d0b0d320e166ab91b26e1de978abae625e8f8872762167189997e39c2cc738c328646c988bf23e5649688726e4bc9d95e25a20e6188717e27c9da7e0f88590717a39ccb0cd9864bc5f8e72765650304f8af0b342c5b9de34c8f89597e16e7191b03526c3bc870f617a6588190b39c9496abf83bd5713658455d2916615eb3848a5a24c9591b07f1c683883a7620e9b9232164bc2f4819452624b49192f0824ec548ab9c624c3bcb32f642ce70e30bd1d46188d0fa42c648550ef124598a90fe5ecb712f0ef51c9d92d26e5daa61ce1ce4c4c310666cb18e31921ceaa96725a47c5b838c61aae5782acef54c9f94312f31e5d85e8e746c2f4cb020cc33bc559532be2dd070e742c4ccd32569385048f9313bc2092b0fe514b98979421869692325246c5485b9c624c9d81949b1c650c9d92f28e2ccaf26e16e28661a4e2ae5f8af8ab15e4b49b95510e30c9194527624cbb0ab8e321c5f881a8e4eca292b2a68384b4ef42cb9)
(br 95
(k 9 32 0x9784399631cab85522e20499a222164d84f8be1fc5d87311138440ca91570e64ed231030d42fe81992196558af4dc1c248c979170fa1cc3f93b32d3f13b26618e8188f28611457c8117f2a4a38bb41c4dc42d2b49c24e658d347c40c4d87328e2068b94b1034ec15caf1031244e96f2521eca287f1762ac21c19263a064fd0b23434c4f8931563169793f15e49c8f9472be4a531054a065b42342acac9410e24ec9795f40d330fe11a9189ba161414ccb79452b24a49784ea464ec8b96615693899a3e24e444cb39c276699550ab1a64c4a4abe2bc4dd230d347c408b327e4a45d97f22e49c45ccb28e1ed0d02f90b26c499232565549391f27e4a4a387b2e434cb710b2764b4889ad08b8b62d5031174e445d571565b445d2308d39c2d4e115e2dc4ac04b16d174ec5588fa462662acaf13b40c4dce72165484b891a6e2ac5b84ed331264b51720642c1ccb513339c4ec3d9031ce2644e87d55c44438847afe9c96616a444998a1a3e4348e90b49c48c3249323a56cbf9032162069b84ac935845792708732c27453a2221a47c830a189d83f47c9588f8d64695b2c242c2d8cb15e1c44e95a0f632c4c89323a47c8587339c39c88a72639c60319362ed030b6176709292ae256558b193351c27cb311145c18e27d1126616a819a62ae2ec1f8c716a5149f933296504969c62964e44450325e51c8583993e7383989f08d2a42d89b09f10681840a5a2d4538869121367089a0f620e5d88728e6248897728257c448ab24e40caf0972dcef)
(br 67
(k 9 30 0x2dcb78bd2ae638ab19222ebe89f23a50416d392be56c4ad472c62bc658e713b41c4ad0b0619de42d3f0c71de42d2d051cc74ac658a3a3e38c4b5170e347453cab1ce818738b32062f48597911e22ea197614e1fcaf8b70f626c8b8ab19618e548bb16a1c6ab8e72169382bc93929236618b32ae48c4e495a2e24c38c40d3729269c959572ac27ca189723624c5397b11b2ac959232be45cab94547c38d070e34ec27c8393b32c26e818554ef46c4b9290e349c2cd1f2462063bcc311f24c659ce1de2d4b752c1667794715630c9d97b21621693871aae41c38cb72e416677829ebca6e8182ccef1ce41c578cb47c40d3b0ef56c56d1714142c9f840cb323e95830cc719640d431071de514bd15d18e342508af32a664958692ca0c75fcbd145176469790ef2a5614bc4a450caa8e318e2dc38cb34ac9694127626e4ac9695f1862dc8591d28217322220c969de30caf8b516e9493b28e2a54b0b549c918778a114e6549d92315646c9ba062ec3bc8f12b286514a09912162c240c96a6e1de9c89caf249c4dcb71764752f34c40c8d8b595b29e29c7083da0652c8da462f44989b2be24665863a5e25c1c681a2e18e32d0b11f136a382650b4fc48d290e32ec2345ea0e20e1072ec31ce32a446d0b10b4442bd4f0961c646d1f2be20e4985e9967389b90723e29e6396e1bf31ca186391711e20ca92d657c9f8bd25e2d438d0b49c50c83893a462e431d2b27c2cc858539c62068d8889035542dcaf2be2362bd1708b9c641d290ad10320c9b09b98ea384da4e27cef056cef50ca591b12626e46cc727638c53ca711752491827cc742c50cbb04d8ce5a8bf91b25e40d2b0a922e938b734d67)
(k 9 29 0x7f39c54841985163252719de4ec39c77a0e12e3d88d94e1de1de59a1650c2bc949360ef1c6578a711a39c9d9861de698ab8ef10b4ccbd82516a18c38c7f2be0a938caf0599c64988698626c6996e2662625245c8a912658cad8a742c9690d2864fc888ad23e1865b91d0ef41c9493e28e4fc2fa818d330cb38e316624c8e9074ac256ab8e70af46c38c97157434408ab95229cb393b2861c65b90b20e34d271271ce6588185b4c32b25e4a28b24a44dcbc87131c2f48192916e31cd31360c754c9492323632a9b8932562dc57881a0e2626190b0fa1debfac20b20fa4d88a2da4c4bc85f136114e89296b41365d97914342c818e72ea1769694109311f34cb51c14ec8109b97a15e9894525239ccb13926255c9d98913224c6385ccc341c40d4110359431caf13132c34d294344ac16d5719d3325a4f87f0f615c639de25c6593b2e62b44c86395e39c93823c568a730c5a92727652c739330fa2bc4b8990fe24e65a0e0e11968195d2962b49d9430e239c23cef12e4ad1f07793f12e818e721a12eb993b1962bc3187f256598738ef46c096638a715e46c658b324c39c2f4449de1de8691b2dc46c619a61122dc112619de2b42faa2a5649d0b08180eafa4a4c70bd3bc5c8930be28431cb7166186a588594e20e4b881a3620646c9b8972ec4c9270ef34c579363581a91f21a2842385f27e114318778d64ec14e3589b23e45c9f85093e8184fa0e2069183e95e1368d83bc5b14e2bcbb0ef16e59826cc71262649d0bb035276054d31362cd4507d09440c2f49d97315a224938af1ad570ef1763f8e72a52f))))))))
(br 98
(br 79
(br 119
(k 9 25 0x36c4c91f069a3e55c519110b744c73039a52b08698ae11315c8912b2221ec9988b142584a29172e428a6d91f26628d0b08fa7249c518830e6444aa91e0b9574be8691945145ba0e1a64a43294f20e55c3d94e15d1a48991f2cc2221cd492fc47c5192707334c889563286b1421642097105a17c3d8ab2522a42a88f12e2e43a89120e1c4bb036a5257885927137484899332224c4b0a06137444558699422cc51c5095e0af2ad0303a9421a4838650aa3983a9372d40e6a49321421943485528a5d8838b51322848f04ca9208a508651125c86d8b911229c908b5a6e41ca28af1112cc40cbf1762c84ad1f139444818a1262614479220d247c5793314640c5c88f156264a95b44cc47d8511222c5388f96e272558a911353c0d2a3891156508c29a62ec838a3a062d640cbf43422429d2f22e2ce89907256296859870a32dc28d5721e25236c9ba4e252224bf15e129092698a31062bcb304911e8186d8d328aa082489915e23cab0ae9225d859c6d1464dca989910f11e3495226e45c4389b9222ac889412e2224b39450544a44c8c2a224ac8991f16e224579032e41ec54cb923e20c5d88b29629c52d6115640c2ed8705355c44d6f0bb42c55c7326e17640c5388f2ae28c439661729584588f2dc34c488b922454caf66c1cc239371521665b85487323c5c9074cd2d)
(br 109
(k 9 25 0x49ca48e90c740c40d310bf444508ae92715621c5c8bf9474fc3998527252c518485532aa4749c8bf1728185fa6228a9581d48311e384958bf15651442caeb1621c49c8b2ce4a4c72668f82a4438490ea23c4198e2ecaa8991564a4599130c73a46b05f98e4b826c7314629e26c3492149c638970893845f96e2d644c5d84d25624c9894123a2067088fa528685151f2564cc9488fa1a2cc508931291ac4b52f22612351ca5aae1264b8a486b4450f05594254c9793928210e8e85b16643c2f88f2ce484818af9532624bd1f047a5e5c49093109a4745d9414344b9ee10347c9893929e26cb093f15652cb794516644c94996126256252ab92725ca18aba8e1468f854a462ec52c91a721234e5030c292e1b51112915f50c9c94b13940c28ca9246382a3b3e0751a45c88716958462d4703f69ca294b0e69682d8d25ca2654c248150aa238bf042126448650470e448849aca52c142229561561a48d0239423a89492e23ebf8a290d2822accb0ab38448c5b52f40c4346592d0620ca948872b22a49957507)
(k 9 34 0x1931545593f26e20c919312824a40bf1ccc991a2d42a8a91128f927081a465c88731c488638d21c21a43387f12221c9590745c206134839432d64a4b292d31c9b09b0832fc8692123e1d4558be14e0c717c3d88eafa2ac26ca727e20d0342c4c45f8830f6484cf87f16a2444391f2de888198a324c48c3496608f96624cbf59c26c55881a6e17cb394f23e21c9493f2bc2fc839371664fc948af25c49c3594327e458a110725e2564c438937107554c70a32ac4bd0b11e0d6538a08752e2524a58e12625145983aa064fcb79371562851f0a34a45bca29291560cc458a12aa1ac9b8a715e4385388715e2cd1710308947c3894525243498a4225e15685881a2e514e932c07120c968b916a26444890a1a1068f89105b1ec9b92f40c4b8bf0819364bca188194647c4387f48c4bca7070a065593f2ce2849488b20ea382989b2561c43a88b2421244694513741c3f8508e621a1ccaf08d2ac999291722a45f97620612b2e2444a09211329b97d1175bc5a5450a34a4cb0e64345f8b92a6898508b31764444592925a24c57a1e095a8e88917152242b09450aa53c0832fc4396724228d0b5244bd6529622251d1312603f226cf88f14652c4489398e6589ba7228e32c969d20d226e5d8a31222d29695313723c559211421d2899291265949caba2ba32c475492caa18888c711a2a42989317e4b88b848a26292468c7156485310e62165fc889851d230a48874a1e4e495a3e2624a50d07525e0d212274a2e14cc291306922431d2b1172fc2a4448a10e623c899360e62448993218e5590d40c17e2a5170ea4dc2a458d5547c1d4a1075256398234691424d881a2625e4e48f92b2824852711e20623cb28a923e4c881956142438a33dcd304ca5642c5d95f1c22fc948932224b4b7)))
(br 91
(br 109
(k 8 27 0x21d0b22c86932418e92825c48d0751fc47d5705b1ac225210aa11420c6d0f61325c8469661c423e2d8fa1752344d03f0d25a83691d0992e49ca220a32344f0ae8ea1f4264b94b407f5ac7592d1464a45b0ef22c4388316a22421c4c87e44cab1112ec2643491e0490e64692e0b90d2889210aa51cae89716a0fc4c93624e2663991d13607a4180d05626457c1cc6923a42c4682f06949c158b390e4bc2289b4ac1ec2c83b60c49d0f08d2ec1a45bc730731642308702f0a63f8878d644c1d48f0ab17c1b49b12b2224747305d01d11a3497627821c710b225e3a84525ca1)
(k 9 28 0x2563dc5191a264948439211d28b9372cc8d82e4eb43c24d070eb59445c8b09911222c3ac8f05620c5191f4ec1667586d2fc20c86a260eb434af06d0e62d43ea5a0af22c5c8bf106264590759668581268792b4a47b886a0e256a392f0499168b85997e1268589e4441a41ed292841464342cd2147c8b90b15e23c278518892fc4191320e71828ce322e24c2789b0e32fc8992f16a224578a128e43c8390d25c1c64ac6d20e444ac94127a4b4b19550ea4748790b49c1d42cc2cc991365fc5790704f2725186b11e4fce313d2ac38d331d223e90841c4ac4b9261ece32be3a56f25e1392cc2d9ee14607b21c5195347c7b83f89613c5788f13619caf92f1cc13cb78a3156a38958f711e85844893171236578439322ac8684da4211e2bcf73ac2bc398990be28c2693f11e4b4889431663a45590627a2422bd3b28e4cc9592f09a4fc969372d645c8587b11657c55a4e1463dd0f31c1469587d32658ca192d11e0ea50d3f0c71341342e4a144c2ad6f13b039956959133dc1cd3305193d4ad1b0ab146134970ab0fa2341649914246c4ba222ee54c1d44f28e0acb8aaa09ba16458a728e434670b7a168785148da3e4b499a7209925a2e55510f1f42348311b4e45f96611a08d5750b28a4cc3d86d1424346907315621a8d95e08728457841aaa1123e8418c726428c7b13b1129c86388312e4783995d13228e578519660ea4b9451064348d38cef06904f2bc2d90b22e3dc9593b26620c2c890a224b43f8a714621c4d9651263acbb))
(br 85
(br 93
(k 7 17 0xe320611a3d8ef2a48f05f1724185787e0fa3f84692607d1526d90b21c3843e92e0af11a7789710e8d84585d0921641e85520e8885c92d1d42a49094927a4c48692d0ca234eb07511e36c1d89321a19c5488b0e250823cef34c5384784f0a12a4f7)
(br 149
(k 8 22 0x7080b1de4484489e1de9388e9321de398779521528384752911447cf707d2be8189494207341c938a10bf1ac8d825894ad6384ef05b45c7b839a0610e22c7d1292cc6d8399030a624c7b84f20c8d0b231c7304698e4987b9064845fca921a22c93820c8d3bc3dcb30932fc919030bf38d3f0509de1c636c9394521a4693716645c498cb0ce2a68384697e898468a126c1fca088d16641cb286da3a40c4186727e27e2ccf72e417e0ea12c3383d16c948931f4888cb0da0fc2a84ba2613c9889b1722842111f0533bc278d31112265f8aba2e85863883903264508d30a13dca7)
(k 9 28 0x23a0629c47cf71c611e2fc758449b68f854a1a17491937504439124f49b8150821743e8498b2d08a09274fc0e4b51c21de49c9911f0ef2064184195e4685051f15d2347793d1d419c2c94113b3bc868f626e50448c5b206a987788faba584e09333325c49e9032a6ac89190327e21ca091b11e88a720ce2762a53f13b54c9982ca220ce869772468386d863ad63bc3dc4ccc716634c778e305f26c0b24990e0b26585795911e4b4b293108f5c44cd535dc5f825a54903196b590d0ce3d846cc71ee38c3d8cb1de2bc834e40c4a98ef6b5170e313d17e17e8b94b1522cc46cef059b3620e3394138c31ccb13d36d39099445290bf42c38ca111144c40c3ac830a64cc9189c97e26c40ce30af1fc4b8a712941c29cd32163dc34c5789ea062523e90b3bc23e639070e924e7790312e9f81d4870fe0845f89728220c8189b36c0832de278a310e45c8395e3a47b92317e42c3f91b26625c2d8d31b64780ea718a70fe514699de116758779072ca4c48189b36ca105088da0641a1a1de2421de4847520e578939b625c574ba99d2e23a51728a1de858d317e4351304795e17c2b90b1460c4388a120616c0a82f1161f42e89713254842c25d0716c5f8eb18e14925d0322223e6987f14e18e7b875942051a0e2d896a065249893722242c8b8bf1a649c5384f23c4345488718e578cea380fd1f0eb2065f9170bf5cc508459032bc41c8b90e17e91802d1f17e2a82bd0746c33e6399627269847cbf21a45c839c60a347c718db25c43431cdb0eb45c939451961d6598d32662969b85490730aac93d24227a8da5207531c938639ee2e454863a0e1968187111a28445cac8bf24649c859032963a44b91638c1d41e92d07520e5a87d1720fe5085c91a38cdb4fd1d)))
(br 73
(br 99
(k 9 25 0x6d8a31392a43586917e15e4186d0a31d44c52f1ad2d45b17229c5182da0e25c698a915e2fc36c830673367181066da565a4968e354c2a42d85488a1d446a3a2be3ad2108d1334744452b2a6b88b38bf48c46c2d93b06645c2348e9c612e6587190629c5f88d96622e6992358d290b525a1463693915e164a28d69664886d8b913234c6585d02ca7a3acb51412cc5389e9672bc2d4bf0db4c4175330db0bf4eca991b22259c95a0617e23465a461ac392719462767482bc590732a43e87514612c4682d823a3e338ae87108e48a0eaa854854ade4bc48a160af40c1f4b3117244858871552e447d6f10b32c6988b9b60ba75833a0e1212bc488e610e47c2e8bf1664c838c991661ac0fd0317e206468d30b941d2b0bea7242c8393610e36c908450e22fc25c4891a1d4449075744ac0fa71a3e2fca307f10610648c6da3e172818719d61065782c9121068e88ea0e0fe4c952b586d8a90fe484708710fa17436cb910e48c1accb0972cc2ccbf07329c4e4af0b325659c2a4db21648c97896a3a2d44ad7106b1cc41ca724275a7e27a13b4e4469c602f38d171390992e4db0db58ca986d8fa23638c9d8752a612d9b1231cc36d331392aa1ac5f83f2be59ccda060ea48d2f0a70ce6983a9032461ac988cb1a650475ae20a921a9ca0e42c8f2ce2fc2297111a434a7a7245c908970ce4ccaf8e925e16a12f2d5390ea1f4db04b23648ca30519b69d8244b534c25d0b06d02586b32a3693d1320ba3490e2e4a90838e325c598aa0ea20c3e8a929c09138d232bd0f)
(k 8 25 0x8b8bf40c878e32264fc54c4593b2164ac8baae21a8385792e14e978539961423f87189721e2fc5787d21c54c4b9c6879070e61eca093925619caf91714e474475032261a68592f2a42bc08734c6d43c978a70ea40c5f8992661f48b8cb23c4acb90878691321ece30e240c3e89117e22e468b910f1ac1ad5314e3a48992f2cc5d823c9e90e06b52c0da9e9412465488ba3e0829888fa9212343ce321a21a9095e0ce5184390d34c47d5d0e60e345d030af15228c438fe10e9583a88b9c64bc2a48b8da57c95a0e20e44c3392f2ec48447a6622e41ccb3ac2442364396a16a5f88d015d0732ca10bf4e415d2f0bf47c25d0d13923c244838eb1a626c9c88f57423d030349425d8ab90754c1f412e43a0e23c86847a7211e5d896a065185a85921a19c4b5492ba1ec9886b2e417c1143690e1ac598479360fe5c85d82a4cc4c8972a6548658bf0bf0ea4b99b0fa2646989b2063ac9990b15d47c489311ccdb))
(br 109
(br 67
(k 8 28 0x3897e2e8451ee20c698a110f23ca91661cc8d8550ca166468890a12d43a82c9221a64b8b0896a5242c778991221ec398f728c0991d65face23c6987516a25c2649108f2840da4787310f73ca30fc28c42c47ace2cc7b99b0f6234b906d0938d22e5670aa1d4328231061325a8a4b360d69f89711a638548419363e823c692ec1f40891724f4898ce12c3d8da1c64a45d089474a910603d0a4bb0a91441f48b10b264264590aa276328968ea0a359c8d19b1de3dc8b91d1a647c910b92728885f90725c348cd9422d838d1d2525dca086d28647c41c9496b28c3e8911321a43d863a1607331cf70912cc25d130f723ccb)
(k 9 40 0x4d91a134168712764a43e8570831c22650324e1c49996308d4e42293128242c9798e4ac8791d0fe11e4c5112525180da819368b8398710da1fc1e9110d683849c8d929172889de16431c4c9161071c6264229111de1fc878469ee4c48d98d0231b49482d972154a323a3a82062065185e22c8f86b08d42c3f93f31c478751de1c42d92212223cd31032765d819a5a03d0ca6387e0e62e44c8d30d626c8e8591224a42e94225e1fc5096a10623ccb09594621a8384c9de44c4185aa1e0b67b91714234c4d91d1764b816c7d2a431c43c658c710619c4591e0c42c8910fa1b423c41952114388d21113bc2650f2165041f8690ae4749c89b0da12e5191f051a3e7b82649711e6142c91f1ee434910f732c2382d8ce2e4968b515259820c0b2348ce2cc8692f12e5a86b25a40c2a85b1521349484691e0b51a43e88f12e134888b31fca091d0da1c43988e8ae2ecbf077a5a176348548fe0d2938eb1c24442687511a2441a4a11360991a4b503997e3ac288e10ea2345a8910b52651f0751325c8244a128c132488e10fa4cccb0a11762cc548ef1461cc8f8518a21663a848c8f264339ee070a065191122e4b45c8990765bc47c2307e1a42986b25e0ce4d87f16a32c47c8b0a923e5f84c84b89a2e49103e9522648f31c7b))
(br 76
(k 8 25 0x8982e98e13f07328c5388f31c27e7b8ef25e43cb30b344d0b0598ae28c8b02cd6b27e2d42d9132ba29d0b10b20c918419165f846c2cc6991b15c15ce32461cc16c6b22628c7d06a0fc2895214920c53a1a0b63f82d90b6ac9197f25e3dc899272a4888910f71d43f82c9720fa5185991a09e658244b31721245491e2841d45f96a11a2cd0d0b905b31c348cb16a18e059290e629c478ca18e0651a47597e32c8b1ec01d28c75917116a48a72265c49493f17e21e0ba0f93d14e4b42387309625c5184748593720e4fc8988f07a3e85916c12c830a20d4a906914e4a45faba18e658ae92b1226b4b891121e4fc2443d93d29222c3590f13d1a4888430ce25c1cc6384313f13c458bf12e058b25549491d152598658f71663bc3496a1965082922883a1742cc6923487)
(k 9 36 0x719462162bcef22641c7b9171d62cc888bf0821f45d8450a31440e42987d112104898368911ec8383850b21e51c4490721a3dc971124bc38d4727247438d2b10348c7b98e14c40c6b11f434418698e324e23e439230620fc85a9e18e4ad5f085a3e4787f2263ac21c2f91313b38caf1760da1f45795d17640c7597e0872cc57a1e41ca305b2161aca98478e62562450327228e9788596609a868d317e2165d82445990f42c9704396658ca390f17e4ac978d320642c5da762762ec5f90f10634caf92f2162b9453bc3bc5d90f1ee4ac838911d657ca299924638cae90b2e440c474b334a166ba8bf11241c17c389071121743387b09e4b8a48438da5c8439c68b91a0c71665545d9452ba4ac3985b244590249661742082584883f21c1247b0e240c969460825c85919623c4491611a14711a4390f1963685906240c2598508a1f4868d208b8ce11131c9110638c9590721e28c1cc71a1622e2cd1309125c2cc8f0b31391ed0d07095e1142887e0af15c8b0758aeaf81ccc72e431d2905991115cbb1490da4391a4b46593610e1de458bb0af2225d48192b45c368579361453bd0f08b4ec38d2305741c15e369d61de859420753ac7792b22642c5f89b12e5a88b92b2924843e95d1de538a9)))))))
(br 90
(br 129
(br 119
(k 9 31 0x2761222769ca8255821d6342c4e4858a71c65c4518c62c64c8b6841c5d56d2ad41136534a189927618e85a8e139504bb88a132aa8858b1a7638c698daa7234858c4187512e55c518e30a35c48393929a5595554c12c4888118e4dc718a49562f44dcb311b5c4858969592164eca189d1424dc704992e229d470e34c438d332427384e4b313627251a5e1a60c746cab4ac19441828ce750c26c710e610e349470e14bcad0751454d1d242c8f1725acab85325e29a63a8e0ec3996309e92d276ac94b2229c85d0d20da3884f48f2264080ea5791e52c898b92c24849783487a4380a273a8e21ca313d096584348711021cca5911172aa8a38912742248394210e95844936102569861312440ed39146484a394325e86820d0b2c24c49096d21a5045697e0ab504b08c32be2869b92112730a286585412662054d09b966978538c342c535111274e442d310814ac5c453c9ba9a51caa92f0871424d92b20e5852d0ab25c2be39c8b13620c869612fc9f)
(br 105
(k 8 23 0x27c5589384894e4792f2562aa1d24fac2156898a9ace23e8688f82ba2e5f84f56121c45c5588116630caf89913632c3588911e13e8f8ad1871cc5fa6e24c568991425fc4bca7584939993161564f9311361a48f8a392b15a9b8708ad23a2844c88906927d5306d43427c910991025f9ee132384e311d46c0ea1062a93e24438c9b10e1126181d49f2b4598b59562724dc4893208f1963a89311221c598ab0e326c1b6398932644ac3982f8aa0b28e9112ce4c4208312e22627488fb0a2628682f9b64e47b92211e12ac613e12229c7506b24c4d8ab1612564dc99091167264558e918c2c64c89f5ac13e29c4d85f1064acb08da2eab58baae20c4128988911d24dc8f92f10c8eb3e13d1cca4a7238d2d09e9ad10c869851024842486d46cc7)
(br 112
(k 8 23 0x8710224caf30a25cad0c642c3d86193a1c65594f2864ac4f8830a3a4e6d86193608f0752bcc323e2b4c29434dc50c8394e12736c9b92f26424c6da2e27a5fc8593b2462ac4e89910212c888a329e55c539172cc23e9b97f11d29c4f84b2221232bd5313d38c21c9d11f2ac6d883a2625e519d61391226185d10611e5384b89c91d47c9309114e55831882122124408ab12e4384888327429d2b13d292aa83d89d36c3324893d0da74841c83242134979370c62040d63a8eb2164789127c29a418870ca23c9909f0e61672f49126cc704897f31c598bea7a23a4c8489362661b49d0a713e48c858db26652c9793f226a98418b32bc47d3724e25c5183d9562b4f7)
(br 133
(k 8 27 0x29c22e65c9714e4b4910618c64f85390e22246c830db06327c618cb1c65c5c30632b4a6826c9b95a618912364cc9099b26258c198972462cc4998e106658e31463a449cf723c25e638b319622c4189d1022645594f1c621d2b0e915a1ee31cb893e1c69584d2fc27d1d0978d62cc418eb1c628c938b1871a5610e8e8ad1165f821c991226586597a23e2b431cb330c2828fa36b5817e4b9964449894112636c71832cab29c29d2d0ab2f42fc7b93e3322fc8b9d611f29c4f8db1d63985c9869f84c51723648c9392128658c9f92d1c61d24fd471372625395f04593e5f85693f1262fc43a7a1223a5650b90bf38ccc97f23631caf89f474e7)
(br 147
(k 9 26 0x1b44f9862866d8cb1c60be4b8bf0b931cab09e5ec5f8a314e2b4104bd13e174328511424fcaf07513e26e2788d87a28c128bf21c0d6a684b17a28c3684490e0c49b93213721c3692d1861160f93a1869585786d8da156638e320c264a69472562045688d90e4dc4f85698669427e5c98728e4ac418874b42e461af207b13c4180e09f20ca32660f620c458e310eac8968c49724e886a622481ac9709720c2849f1173dc568e717e29c6907509713e45c8115a28432c8f0ab186738659ee10228861ab210e5f8e309090e6380bc812742fc448ad14211671828986434691c441c2ace712e12e6390d0cb3a42acf70c720c718a706b2bc388ac9b6488458899564746d8a127e2664b8909c61967b85c94610d2443a89c9164845e8bf8da22636c61a8e27a8e8658db38c2ac8989705e3dc832bc2e444c6d95e2042e42c92212e74a2e12213c5785ca3a438558c32b49586d89d10e2b44197e0d238ca70871d244c22cbf1864ac7b93e318488289434349b8c32921223884524228c4e8870c32b42bc8b0bd132224cb1c6292244a1a3a1122646d14709e9585e88b15e29c3dc910da274559061ee4aca38ad13e8984c97e4d8418cb0e751c9c92b23a5541ce278f713a6d81da0e2b25192f08f20e6187b8db47c1566594e2564f87197e0bf13e6d937256084268e315a29c2f88f09f2e427c9b0db39c26cab09f15923cc31592f427a8b959244c70c31b653423c5114e2f44fa1a27636c438bf1ee61c8d8b921a4dc738e350c55)
(k 8 27 0x5c88f18c508992562b54722647c8388122e52c738991222bc31ceb14236c9f0b922c1ce3191f28c1324192b20e27c36cbf2263ac2a91f1ce4385f8c729c20c7b8a325644c6d97a17a9b8b09661062f43dcdb17e6584084849f1324dc8392f1ce55c6d98e28c5389f926a986386392655c5e53f25636c8f88b26e32c5990746c36c44cf72562844f88b166116659531d686823c458c61265f8a72ee55ca389926e1ec9590723e28ce30db0919ee41c8bace1222f52f15630c196a790e2ce5382f92e23a4bc4eafa18e9586d97e05f5b49f0bd0bd50c5f89310e2743691e18613e3895a08b95e6d8c312e508a18a1a0e4584dcaf19613e438ab11e0e26186591611626e4c97e07110e23c61ace2b44e8ab12663846cc713a2441acab1ee24c6584f89136c2b4c317d5f07b22e7183d84894222418e4887123c958ad0c720c4e83d98613a5589300f8831564dd4f08f4bc8989f21c2bc479c613e538bf5ec9b))))))
(br 147
(br 75
(k 9 31 0x15523a0d26a48f89eaf26844a58913e2f29f88f1ded68659ce0cb1a5170e71969789d91f1670c495aae22ea68bc93129a888718ab8e92221347394d1426d8af08728c4d8479562b45549f1071ce618638db47455471a7e1062b4d7917156658ba843a0e3dc4e93d09a38c858d3ada2ac9fa56a494d4f53f5248d9570e14ec1a46b03d684478a49ce134578a10db0ec8889f0639075251f14954c13aa090f1ee38c358b71421644c8ab4acc898914d4c40c6a4aea25eac91759439c889ad23a4a438cc713e54c36d652562628bb4a03f8e26d8c722e0e4c895915a1ac26827c318e7226e48c7274524750cb6944adb51de2286d88f8244e31794ec99873a162c8c4b424a4188ab4f4a986d88a1028886395a2524f8bc93d3bc36d9111f2769581226d8890a321c164b7554a5a820af504e48a11ce252a98ef5b42044f8c4941164949116f416442c658f715e27c73a823bcbc9112c6ba858c8314d43c36d0715a2ac2bc9f2563a488a92c28a48318c32160d6a68aca264486390706b46c830ce2b25246191e292204e111b51c3bc9590728e46dc108f28450487b1215343ca3a5227a4ac94a2e16d504c49493a43bd110ef0cb36c4f4e71d29886193e5e84f8691ad43c535a115651c958e4a3a2448988e9553dce883912f17351d890c4aaa6c5290693a41a5910b6b925244e8814c50d16f06da9a56c8593b14747d0f0db31c43d6b14745c1ad3126e27a4d871aea29c7b8e90873bc44cbf1494349992f0db27c38c9d90b3125fc5f8bd2d62926d9062d62ac6190d4ac2acad10d4745251108b9b6474618e732d21)
(br 39
(br 134
(k 6 15 0x17a20e6184496e31c5f85109127c27c81065939244ab06597e2dc559321965188a2f4368512f219444844899524958ab1962f24886986d9324ad3926c36c8f97213623c448488cb11e8988b1c641c30cef09120caf)
(br 94
(k 7 17 0x54c778479ce0fe4d8479123dc5b8a71292bc2623288908226c53857a3e558a388f2161a4990ab1b630c9107793b5f44f90714736c6992d2ca43d7f0699363bc408991561de7390b14e63889956a38991162dc838d321e28423c778c31564845b90b0c736c9b0d34a430c4d93e29d6f0d315642d3709b156658b296d165524988e91b64a539)
(k 9 23 0x5c84c8ea6d83491232c27cab11e4ac2ce4c8af06b27c618ab14e6386d9c61c41b63486399638c2ad170db22638c558ad11e4c49791739c34c638419b6a98e0a5613236c9597d2ea4748390b2ca1cea0a2240896b3a0caa6226b7b5a1026389b1a61ce71821c7507439c590e3054b694d2561023484d0ab0c4ef08b1de4ad3714217e2aa1b44498e13e53836cc72647b84f97d1167385c8619c6778595311c655830ca198e2ea6990b1563dc5091717d38c8f05557915527c509b645c858ab0991462844f9ce2464ec698e3216478b2a56a98858ef13643c4ac3bc8f0d2be8a720e3a45090e0a1594969c512d5553f08f11720e3bcdb15a2bc36ca114e0da1949b08b8632e48b0af3dc36ce709932c1de739561b62849e88f38c4ac50ce32b64ec8595938a5e447a7eb784389f216216959071de38d375240da27c51aaa2fc3287134a36c0a317e59caf98920eaa83f25632c34b5a25ada9022f2534d29c206913e36ca785f22e2fc2e8ad1c2aa86534a1ecaf16e2ac32c5c8bf0ca13565136228a988f17241c9f8a32261a6778459ce38c38c69873a2e4acab0e34a4264739961d22844491f3225e48886512d1acac8cf989089204b696322e1069fa52102a485ca560f62dce308124454c28c813bc4acab36c23c264db09926c538ad08327c5583fa1663b0a106111534c30e3284328718d232c5f88794e23e32c53871942bf85585b9422b45f8c714e3a53d0b70a721c5191213e2845f14d149444ac8a738413e1a4a126c1563a8a11b42ac738db0da32c7b9170e315659cac86913620cef2a64dc6396d0e727caf13d2ae95873887a7a27ca497d15655c9792b47521)))
(br 21
(br 69
(k 9 30 0x8b8aab5a2462cea4891ab60db535531394344f53b17a29aa38a186998e4386390d2a638c38c8695370517117474434a691d0e738d210d31134dd2b11d1475350b5d41c62ac698bd0e942c83aea4ac6d91b2527089886d8813856501f902484658450d226c488a10a113e2ad0d1c441ca194d2aa5648891d08a21e48c8b98932a2fc898ef24251d0d2524c5a513a27636c30ce32be48c839530f629c8d8ca93b1de4c44ca1a42c5b871871aaa698ab10744c3bd170a69c67388e89122e6588892151c282778e70ab38c618cb2b436c26d0f2f43bc71a56a5a9a4ecad96523a62caf89928e45c4f9290f654c558899ce48c5388fa161a65b877a361125e8cb12941c5248595325623c8b8a720e2fce30c31c62ac83a1a20e2ac448b713e51c5f86b0e71967195336c3bc4889b18651c3f9130d321c5390b2ca694718e716e41c41c718bf1d26da1eb18408c70a112219ce720e36c5cc9b0ea11e38ca310b2b64ac9f07511e5584196e21653829212c7530c4c91317a48c3189b16e45c2444c8478bd22e3a92339c30d5f0a11366d87b14e5787190d1362bc2697e10e2445795f32c2bc7088f28e4ec5b83a94620c4f8ab14e42ca9a3e15e0d22055517a5ac478cb0e341c558a716e44c890e717e32c719070f6384558b714e1964783493e4e8718db08f39cb98a70db47c23ebb95f32c50cad26251c39c9f0db1ce8b92b0489ce38d0b1431b60ae7197320e44cef1fd7b0ab1ce17c5f89b19634c478570f618638c9598e3a4b392321617e5b889889a7a8b86993e21634c39ce92f429241cc32162dc658509a62f48710754c186778bf13e868af90d0892fc698e7156112409630911365058508943c43ca10894742850b0af2f450c9f36c1d2778899b629aa18579c621e738a18e351c50d1123a9084f9111962ac7790729d6f)
(br 51
(k 7 20 0x21e38ca595f0f648c858619ce2fc7b8b71960c630c21cbf09d26c3dccb09a13e3a84395e10238c9136c27c9d95f1323dc538b724644c8587b1969b8c292b34c264439132f65587786b1ee36cd68e71065e81ac4f8af3bc8b88121612c538ab0ab39c658e317e478444718cb09d47c558e736c988af2762845ea521ecbcb822ac619d10e22449d86b1496c41a48109d6441a4a11960c65551d11f14d685293122da535310c344d0d)
(br 63
(k 9 25 0x94aaa4f49893923a594a694925642c3bc831071b6a18c59964dc2acac8739b67186d97e19638c959134343dc6da461de2dc73a360db44c7189b45c3bc9590d18627c3bd5912b4e436d9b15930aa986d97e2228b89c855a2e27ce714d1ce434c58cb2161ce558b92a6a48a6840a62102a09792b22569e8c4b0a32aa489189f4dc3bc6d8c316e474868cb2adb10e71964ac5350d2862b4b9839d4d524435791855ac978a1a225648ea42b188791b18616e958a71de236a3887a261c68586da0e3dc2fce70b91d428e6da2e0ea164bd0a732c558408c3136434910ef22e38c7b9061962ac6195a18615a778ab14e45c5b8e727d4b077a1e2fc5b91f0f648c30c8318539c8590714d21641ce30ad2ce2f4cb08146c23ea69494344bc284db05e9224d8e90e91de4184d97e23630c8710b1b64ac8d8e914c45c578bf44db10db13e20c5398512b38c56856996475210c724248c658a9a2636c4f94711e55823d652aa9cade18e2fc8b89f17a3bc1aca192322618c5c8a336c1d4899ee136958b99432ce2dcb28e330c23a8fa160bf21628cdb17a4ac868c332c3bc908c71b62dc8e86d93243c3bca113a2443bcad0ab45c23d2313e2fce75ec31c518c314f27c5b8bf10629c30c8f20e1ce658638ef62c2fc7b9070f62dc77a6e45c1867785d22e36c9b091272484638a713642c6592b22e41ce31071de38c27cdb0e339c8b91d2ac13438c9111f1b48e92143575)
(k 8 28 0x911b68691d15a26c6587510242c838bf16e21c958e73aa21a188452924842b4248488c339c9e92d25615a26c6909a07a0d643996256908b2aea13e18848a1a07a578a0a3a2e69c98e1223845583115e2fc5b94924242c4f90608310e614869de0e21ec3593e42c7194601e9de58c912162564f86519607a838b714e39cbd02f28694127a1e8e730a4891d25621c228810af52cc38a716e58d1b029c812a6bc98913d0f4244bd08a474c884088f52401d290bd15e86831cc338c555390bd26c90a1e1461466d88117e146738519961c4698691367b84f8449362642085d09d2464384e90610e5586189f3a45384a45e90e10e3a8b713e1ec5385c97e21a6587790617e7084d9c6518aaa360f6132638db21a27c3884389f1d47188890228653c7789f16e1d489a5e16f2dd1b196069264bf09f2ac32ca734c6d))))
(br 30
(k 9 27 0x12211e4585b9124cc4f4c313d1165091d09f4ac27c5508f2e43bcad08b8991122f45b9162ac9b24613e5384f89b1324e4568a72ca1b63bc4dc872262245b84f8ea2b41a4a722c36cb909ea4203a1e2de23c4d8539562e50b0698992dc478698a73bd1b08914227c5b9ce13636c4492b16e29ca493a2262dc22ca738c22247c9b92b2761ec4c8d314e5947384c9c62b429ce111e2e4859161342a97e13615ca991d2464ac9d8b29863845e8b709646c5588f2b629c71a0e0ea13a5f89b26642c718c30ae43422c8f0aa2ac5399612210e4c86d93e4bc5688594e1227485546d96555c748ad30a8d84ca7e1ad2049d0db13213e7489d4342b24f90d1221362b2779561364784894e2b44c82606993e26c5689d154739854844cc098ad132274bf11b13a29c348ad34a34c868831961345e8920d234c4f8e711e3bc8391b12230c1353d1d22b45c8ab1361a68888397a32c39c6590e2aa51ca091709b38c859572360692743a88748c26ccb05924417c5fa7613a7382889a2f4559b64598e3dc2745582a97215c559b61721986327c22c89256134569370e742c6984f8d20459325f9c623c27cb70ef1c65383693622e38ca10b193a2849599608139c4fc9f30c284778658c323c558811322dc53883aca36cbd0db16e4ec4c88f1562f46585e9862e50d19c264508590bd2242450d11b614a48ad05e90d30c8b8ce2fc7b8a71961ec1c23d8870da6d8449372923bc8397909953420ce307b23c0c84515a4d857c61a9a5bc6388f0c354c4191b2e62b4918899ce5e49b830cc741c48ce317e29c1ac8705d10e5584744887536ccb22caf)
(br 3
(br 51
(k 9 24 0x6d8559ce32c32d1716f4441b48729627c51c9d1566d8f709d3bc2752b2de083274e30810c413e408e21c68593e26c1a4ef0c316e1f8a71562b436d1d2562561884d0db32c51c77a2e25685916d68d481788f6b5330b910e25632c204438e72166d8779c6d68889565188b8ab25669828c409b63dc578cb18629c36c9f0e3083286a695b2964ecef1a61021b64ea560c68588f956155654b28b2afa5bd3f16f1de1425c90e0e33bcb78d323d490bf0bf1dea48e115e27c1b4b90ef23c5b8369562aa948ad0ba1943889487b1a623c7192b07b0fc348ab13a32c8b821cb922c810cb13a28459155694450e71de1de1728985b9c647c5f96f2566d8a49874447b8a69431422b45393b16e4fd2912b1c62bc5689132c25229c8134c4783591f2ad850ef12b4ec8587b16e2ad370ab2161373bc3598648c948a716e45c958cb08136c2aca32f42ac5248398617a6d8e309f55c5b93b0db16e8f8135492fc30ccb09913638c508ab1961941ec912bd0d)
(br 63
(k 9 21 0xaf18621e6d8a124642c538b720e0b936c9f0e309f36c909ce1b620ccb0db13e0c8509292f44a44489f17a9c8a19492721450d0812fc77aaa4349c88992336c36d5306217238c830ef27c38d1d0874ac36c4086d96e8388993111e558958c723a858435132165345cd432564e491a8e226336a188f9ce41c7792b12b42ca3a7e1b631c838ef17a4ac5b871a2e1575fce70899ce8587793e2be1de738b717e66c9192b216a3ade4586391d1021b63a847b0e1b68b86da2642c4fce70313bc4341741f4e40ea2655509441c595392f4112738c751c57c4088b95656a3613a1b4868891544e439ccb0e347438d1715f5fca385787544c85865a561325f8830c72b436c73a1e25636c2f49b0ea2fc508739324bcd79de13631c7393e13e83a6606d95e718a717e21c73873a422567791321620e38c8688893d3bc95a1e0af3bc5b8bf1ce2ad1710f129714bd1292624fc4092117e4348ba8e1b62845591d19642c8391716e29c750c302539c5f9071965686d8a321626c3d8710d645c3bd071ce2b4618a727d4b)
(k 9 23 0x2ac328c710d1562f4910d21de42c5794e1b65f89589115a43c578a327c17a4893613e228618bf1c615c4489b196434558b71c42b4778ab08729c5c8bf08f22430d070d332c21cdb1c61de4d8e70bd11e29c2f49b2b22b4912aab78bd32a2048990721667c6549cb0e38cd28e72ae4cca5a1e2a86d8bd13e4ac5f8b711e21c388810892662fc2f56f14e2dc43987296699ee11217a489420d3524709a114228c4d8b917a292c892906a434990871064e995564da8a4af2674be83a8891325d453a7a27a5e887b0a4c4a081787b26eaa8c293d2aa1a48105c9023880bc89106156908751021c86d8811162849894923ab28269c21de2ac1d48f17e16e2c85194216e538ea5546b5390b232c838e32ca2428e8949063268b8a0a360ea998a708f0b229c4197a5785c84da5242cac91714e2dc478e717e4f8260ea156418813dc1325d54911e29c6392b1b627cd08b7072624389292621de9c9854342bc48c9912147432d3708a21c38881057a1a2f4a10ef29c2fc9d15f24639c5386d98e45c9f18517e0d273a1623a4dcf704717e2dc5389f10e3dc6d8e34ac31c858e343c1f0a713e2a8da07395e27c958da1327186395613e6984388911e5384395a1a632cf70d31322bcdb06d434224a109f6945049d04f8da46c558cb2563dc698ad6141b64386d93e29c5f8b706b3843884390255c3852b0af4344341ac810f66187788113e4785688f0db1d42e86b114a30af10e2649585714e096448cb2f449)))
(k 9 25 0x10e27c6b22c2a8c7154459171c63a45f91e03e5c84448b196c281a8cb26406b1554930a36c4c9c203e3484594211618e2a8a716e2f4508992242749b0409de2f46d8ad0be13e36c438bd1166b4750ba6144d8a128c39c228bd0aa20429ca32ca3285185397a39c6589b0d24fcf7034855172594811c411e5189f0811d4568a70d231c1c49b21e908408bd19629c5c8b70d207521e408d313e2b42c86b09a09a5e8448d22a847a6626c2f4991492842f4408ad282224388591c24cd8504c27c878ad2524cc9891d1ee0ea3bc70a921164c8892bc23c5085791226c4e991272868251d45085514d18656949121654674810bca9ae289e9c215a88851da54c427a32d21292615ad186ca8e709a4444d88919628452585149242204ad262b1848455292959410ef222da83a88f0aa1564f89b02d2844f585112ba870a720ea13e538591360d2448ad0e20e2c2829059285550a313e2ac6da3a09d5256512b09b27c44a1a0ba4c82a8328ea5e82568989f08b50cdb20e6d47b84f9de15a65851d132ac1d4558e116e7183a89d2b226c659861022644f8449862ae4e84f8ad26c322a4a72998538db1c630c4db0e13e3bc3a8c714e2fc26cad0ad3dc47cab0db4348e92b20e0c636c8690f38c39c6d99608232c5084d17a0ec3484e852384595ec17e2bc659b638c32cc30cb29c30c9f07126c2f07c7f))))))
(br 165
(br 39
(br 115
(k 7 17 0x1072862bc538bf2260a350ccb13f2dc44cab09f4dc13e5b90723ea9857c891424dc918bf22c44d170b710271851471a4247c558b909144c5f9171b6858318cf90e4dc2a8ab0872644b88b10b2441c57317e216719532cc50c2aa5194747c8392f22e12285851a1e4dc21e71a427788b89f1de2acad)
(k 9 25 0x8697232ca98d31d6246719070b92fc9310b30c1b63196e1221d4e10f721c6b41d4db05cb2e318bf27c4342e4db26409b34c9f1b62fc1fd071860c6658af10738c731171d632c908e34dc6993e5b91736c47caf12e1b63186d91651c24c6da1e2cc98875a6e1264748394726e7188789730c5fc9e9960b74ec9b9ee10e3dc36d172e5550a49723844383a9322443685924238c650878eb43485848a6e32e7b8cb13741c29c65123264bd11124243c8b94510e0c63285ba161b61426190b2e450c85a6e16e719de2464ac5b9170e25586d8d306d97e4b55525e244438554d31165391f0db21e4f84b8a73bc554a311141c1a429c9338c558779863ac5543ad1732c21e7797a4084351711628c5989f14e4ec988c326e47c53c718b30bf2dd0f09596e43434d1f26e2f42dd5309596e8b84d95e2f2709d613638ccb070a1e57c970db166142a197126e51c91857a2e59c4b95314e2fc36c8693d34c4ace10db1a65b93b10f2f42f48f8b32ac2045e8db32cf74a44341969e8ab17a59d8916628c29a8893e504504868b33bc1ed3b05b9d621e778ad16627c8388b0fe2055315316e264878a9966434351531de85857cef21624ca990f13e4dd2105f93e22c858b31de5c85f90715e2dc2dd0d38c3bc518af28624c3d8671962dc4f98689894a862245f9b651c4b93b0e615a708a715e45c8988b8a70e22e4eb0eb4341862bcdb3bc50c599851864bd0b0859d69b830c75afe36cab03195e29c204bf20e7185793711f25c5f94314e27c61a421865fc45cdb32c38c42cef1d648c8b89320e4344f8c32bea9821c869d622c22445a2641c3bce30ef36c388448e32225f8c32dd3f))
(br 57
(k 9 31 0x27648c318d325e2ac8585fa4254c34d170b70f62c9421063685f93a1144096d12224c2be8f9461265585f8c62e46585f9661062cc499a61321ec499311c634c9b24622e859b612b36cbd09f9b62dc4b91727c2fca995f1a61ecbb93308a18c4088722e26ca18b32464bc658ad059a2e4348f8ab1962b49714e27d2910b4dc4dcc394f2824ec858b727a2e48d8a321a54cab89727e41c204e344c1364f91f0832fc27ca706b21c2fc499022ac7182fc719c22dc868da9368388699621a9b88b85090e2fc7193b26e29cb311709f47cbd3ac2ac41cb70db46c359312b64aca18b322622e698e314e15334d0b10b1c632d3722c27c36ce30b73acc30cb11b2728f92f14e21c9b883226484568bf20e10e598bd13e57827d4f23e4c4b9835a8644c475071172246581fc90a3a5088589213e388bf0be2fe488599c613e9c83f91f2726d93b08922629c228932dc4f49c9162722dc4897a20e2dd530db12227c29cb914345c4fcbf13922c59ac627e5ec31840a2e5255539c13f47d6326e27e9c8d6a2e27c224a311718c6b55709c86345c88a5e1b68385b83193e4bd210db35a06dac6488c6484ab93f2e28d82dc6304d46c698e315630c9f9532da4bd2b11723647caf08593e21c4dcc31364ac538e309f34c5f8ab2b457c21c54c832dc38c5595715a2cd0b22e41c9da2625a4dc9892f23e1c49d93313a12f25c910fe2249e91b11625a4e4a716e30c244e305e92129ab19422fce702651b36c9991f2a61b64f8ad1162924d86d97e29c958d30d350c838a695328c3126d9c613221c4596e29a4444acb72ae19cc3554ef)
(br 75
(k 8 26 0x41d5f32c5f88b0b72f4692dc959062643a88109b16e438931222ac20ccb15e0f6264498810ea4845f83d96e99883aa6136519b62be8986d96616e7189e9491132fc20499a0e4bc9b88ba3e2f4244e90d629c569c216e26c318bf1c62ac9d91323e2cc458e21b641c2dd2b2262e45193e095a5e38c9d9111266d8e12b64c49b91f0ba3a4518cb30c29c5b949196102618e316622c6d9ce167474338a7a662ac4f95b26238cb78b72b247c39d130db30c4c4f70e92fc9793742c2264f89b2424442cd0b03b2b45f8899ee2166d88896345c5c488a6e13e5b90717f22297824436c3b2b6598e316e22e8591f1714dc9793f1ce8d89e91f25e5b52b04ecdb2ae908bba1a19cad95920e5242cd1f13e2369b859a6613e8989994628a958e343c3844c4db2666244f88b93b13e898989461429589b554ef)
(br 159
(k 8 29 0x24c4f91d22c9492125e1168b86da5617e91861a26134868bd1ee116508ad10f1de50c459661de5585f9c6166116276709c653842c4a51122c749072a62ac979431ee2ca5c8a739c36c708e71c630d1b11113e39c910989162b45e89912627c3bc9114e1c69b9290b74749191725e2fc17e3bc5b8a713ea19ce1de838558569c67095e1c646c7b9961e84c845179524da9650e23f8132339493847195327a2e4508438ea4344481e96e06716657c4e87a4345c9261c2488710af20c859990267592d)
(br 21
(br 63
(k 8 22 0x1425989f1321eca389320e48cbd11641c3bcaf1ee1ee95850caf1d43dc9f41ca39231264bcc48631c287845c239668d9b60873bc498bf28c5387b90732c36c4f8a70632fd5f0cb2ac50c5f8cb13e4448d85f9c29486d92314632c8d95328641c539c614641c18ce32dc23e43c9123a4ac518831261de4d8ab06da1e2b9292461de7186da3657c5b8cb30c1de4e8ad13e6b48d8a31422ac538b596e24c4bcf70db5941de6d97a8584388f95642ca993722e50c5191b20e48c3d8932be2dc718cb44c1de21cab26248c3d8930a350c2bc558bf1266d82f8af54c44c6dabe1323592106d28448c909962f442c5594e1164843bcb930c2f4b712327ce7)
(k 9 27 0x111384618b30c638c4d9471de4a42fd1326e1ec4bc8715342c918d294321643477a3e34c3ac8394524434c5ba2e0a32842b8ab0f6204a48691262f49d8cb23e39c8e92326e45d21116438b713651c9592910b2fc2fceb19616e7183194e23ea985b8a71d627d172460e21b64d8ab1968384f88391736c749720bf3ac3aa260db17e21ceb14e9788589f17e2dc538eb08750ce704094e39c4f843ae214ea9853a1a2f4915bc3ac9788897e2e4838ef4cc20428aa18e10a72e46d07a2c29485c9361465b85fa6e30a90859a2e12b124ef09913e1ec408930e22f50d13721a21c910db12614224c870f62dc5e8e722e2cc3bd1325629c8b07391671a1e0bb9de32c7385f21ca98e318613639cb70872e429c6d8e343cc388ba9e4bd1b04f966104388b90831264e8db1562f41b44f8b915a4385591205727ca10ad32c42c6994e0f621c2f89f15a4d8438bd1de27cb73dc1d43d8870b31264593b0eb48c1ac4915a0c65183d9121164348d8ab106618bf09108307539c538bf1124589b38c658f70e71de174979471461223288914726c658bf1ee6d82247513241c5f86912626c4f92f1ee3ac6583a9b6238618870ea06336c77a8620c4f9421421164496e5785386da7a1328f8859ce1565b8e30409b65f87195e16639cbc92918629c5b8a495e9b84c93710239c979de1564f847c9319638d2b0e914232a45929274524448ef3828685983189b0ec4181d8e21b65f8a70a14ac448d398623e1088fa1a2ac36c930c34ecb90ef28e2ac8bab21ee43c9993b11641c6183bd3d2bc2cce716e246868d325e27c558cb2f42fc4f92f03b41c5388b9560da5b8978db34c7382cd492bc34e474a69728784ea1620e5e84ec5b92f3bc539071962568987b4dd110e10b321c2086521a32c2f89b0e727439cab1862dc7784d1421165e8af0d467))
(k 9 28 0x5917a1743284d2ca1ac4d86917e0fe1665188713e26c5e85e875264430e7172878498bd12927c4d8aa09a1550d03aa925682c8e2264db242174328a71de1145e86b16618c5687b0e227441c8109d1d441c7486b0c6194208bf1361ee4385d0a613a56840932132274568f64f84f8b712621ca105f17a30c3d8571421024386da0e32c614e724429c77a3612617a488418931b44e86b19639c3da761d6204e310716e23e5f93b2461ac1a4870db1341eca110754c5e89326e44c24ce711b2cc2fca704988739c5c8db17e27c54d372464c50b0b74ac2b44449f0e728428836966164408bd21a4ac4998618665811cbf16e29c659a614e42c558e738c8b0e92561561365988914230c8386d96e29c6986d9c6292a7a7a2c29781a49e9b64ac2689b2fc39c2651f3bc5245592927c39d71053a922fc5b8710b724c9d8ef15630d0d0a10f739c538bf15624cb911f32c36c408d326244c618cb21639c5c4ef0ef2cc34c8590715543c9894d2669ba2210f1ce2fc618b91de4348115529c268b71421a855853a1a4449497a3382fc2450d1563d85b9261371b48915a3843845914e0f61b49f0920da186599060ea228b694d21a29ca486525250c5b849096444bd0e106d3bc5b90e14e21c2248693641c7785990610e708350a12b46710f11b3bc8f8e92262dc9b8a717e21c35850cef1b66184fa0e1ec45ce70c332c5e9165784f8b714e3848389b1112fc9589316614e3bc5c89b1122645099f0921b44e9071ce0385b9c632c48845c838b71174bca992b11f29d871ce7593304c3d))))))
(br 75
(br 183
(k 8 31 0x898a136ca491122e4d836c9b16eaf93126e47430c1fc418710c322645c9b10f24cdb1169588790227c5388995e15e3184d8c71961b62e8710c61ec4089f4cc20e8991d2ac24c4088b13e43c5b97e21e5988bab62be8f93b0cb0959065b8958c63a4908811668d8908cb2924745689f18e45cad94f27629c599ce08311239c2f89b27654c478bf15e5b89ea1e47ce316d1532dc899ee1c64f420d0711b45c4789f0832f441ca715e15336d111560d24d8ad04751717e6d96613d36ce91ee708749572825248d8c318e21c978a6a422fc2fcdb0db44487874a562267b91d0e34dc2b4cb42c216898e31363a4b90ab1212cc538c716e2fca49411d227e484a6a16226b090726e16e2cc5797112142c8983b46c23c89873a1688885a6643439d5510b1322fc488b909944c4d8ab38c2f48681f2aa44c43d1725627c4d89da9a2a64f4e71412fc256a99422268590709b17e4851109d10239c3536cef)
(br 228
(k 9 22 0x8897112f2624ed4d2ea474b28b1ada10d4c4e31c206dac6a6a162c6ac85b5634ac4c53709090d2e24746594913b21e4bcdb14942cb28a4b0a2ca474839494ac38485896292554839292e5571ee23642c44cdb32a1c2a49852ca1464452b0519b6388519de0968685e8c31c23bc86afe2761268590d2e438c4bcef25239d170ef24241c47d1d26e444b709bace4acb690d126aaac6958bf25e17ea092924206a8b85ba3a17e4a56d07611f5b4e112644423eafaca2fe1ec4f8ab18628c4d96d1c427c3d9652dac287089626e474258ef146858778e323a444948e91365ca661b655c779210a11de888cb18628c7389591114645c779412ea89828d2b21e4cc639c6acb2607792b47c889610bd4a48e91358c58c959871ee4bc898e11322f49495928c5799f0ef0b71de4bc4ece136c6187092632c1deab88f25e2fd0b12b1c6504578f70f630d130db2922169595f23a5857564c24c694e11ce2c6858ef28e8d89588797a52497840a3a484708ad4cc26ec992b11e5cc4cd0f1de326bf8aba261c6a38daa5246c7395545d3d)
(br 201
(k 9 31 0x898bf25e30a8384e8af26c0f6a3a2e15ca99b62cc7389314e56c44c39cb720e71871a3e11736c4f4e311e44c978e71d25b51b09306738c39cdb0e31d257c4496745c5388f27626c56d5925e14638c9d89b14e47d2b11d1369b82589b1724dc6397e8581f91f26e4ac47d1b0be2fc4788318638c9491311139c519552fe53c57855a0e6584d88696e2acad91710223c738a726e47c898859962e4578bf13f2ccf71b68985327617c518ab22e23c3a87117e264618832b632c9b88125622222e6595711e4bd0b10b46c36c9f23e11342ce70cb1b639c930b741c45c6194f26e23c4fccb15e47c638e72aa20cb30b69b671a660e341c4788baae26c5988fa9a2528795912144c47d1b2762bc4389f25e3dc5191117a087ac6534ba92120c4f92f13a0748982b97e2bc4d9b611736c9e9d2708a4888a162265088897a5cc7b8205134cc9b8a71562566388887639c42d0f1134340d2888351462049890d27a9086d9552222e44d8a32fc5783393d26262c8688318e2dc579532568f895873a267189990b06343c5683b11627c4cc832a62767b8ab22222657a2e11f54c515172664bc858e746cef)
(br 210
(k 9 28 0x2268d92b20e31cb715a22c9b88f23e1b628441ce730c53836d1b2ac5988d99603396343c8b9b64d84ec899b6708879970b1a7a709c635623e9eaea1172766d8a123e32c908b1aea30c45ce72dabf88997208928e9093b1174c4ac92b0aca7a9788db1a23aba87497222e9b8672268587090b19638c389131362dcbf1170b0a2e5653b15942cd689eb3622ec488da4227c242879ce67c2858709ea8a9b9751174c458c6725e2fcef09893d58c4988f14e4dca391f19639c838c31632dc24c9895926e858bf22688827c534db2aa2cc4bcef11f1ce9889eab22e28e8aca8e13686ac61de5f9462bc1228989f0cb36c26285a7611e709370cb2fc28c858af3bc27c8583496e47c42ccb17295851821a1658c8e92b196598658438cb42c42cb31722627385c946226948710e74ec4ec5f16e1b670843a422bc36c9b0acf70e10a11124a45791108a2fcdb05ba0e6187796628a14736c7095918647c5944c4747786da368587790f11741c7397a2563bc858e71d2b8860d0b2262168d9962623823848116e11462494b0a2feb889eab22e4e31ee14d4f42597f22e624b08ac8bd4bc9b89e8a13825e45994d1c62c2d6a52252b885ea220d2554b69652c24a4bf9114c4164b91714744ac2fce32161b69788e96620e618af9962748158c86847c6da360e65995911e216658ad28e22c7088594d2625c4ac96138c3857f0073bc1de398cb2225f8f74853f)
(k 9 28 0x839132ae29c5784acb762416e8988b20e4eccb95b14e738afa668796310f51c4893123a25644d1714621e4189f04dabe6384bd132bc1125b9ce0a34acf718941c499b621e2b23dc9b11e24c8f8a726e56c459075b42566d86da26112738ce1362dcbf099a0e39c498812da8d8a98af2cc073284b71ce47c558af16622c408bf12643ce308e90729a2dd3d2264848d90f1d221c4d8639862f44f8a325e3dc4ec6391b25e43c2f9070812fc4d9b61b63dcaf0db166889c22261ce226204f757c3dd1716622c7195b27646c8399609da569789887f25613c979132c631ca98b945c4acbf11e2be418ad14f17e4dd4709b92b32c8da3e1b6a0820ca117a4ec4988b11e2fc8f96e23e6189f11b1c64cd0f0978ad11e5c4a389f5f48e90f2824eca68e916e1d25f865a6e44ca98a31727b88984f8d251cb88af91f4741a50f10e73a162b21c44090d11b15c3498929223e858858694844acab0ad242738a0a6e23e4eca48a113212273a661464f85c93b25646caaa2228a222598a34bc39c36c9113a98838d1f0a3102275132221665c96112f4dc5388f95e226868ce1324cc6d92f15e5f89593b0db4bc4f89ea1661c558aaa3e5cc4cc909ce4dc4cd0f04b2aa0d29e8e72e28d85e84d1ce1a8a48a12e44f48da2215646caf45cef)))))
(br 156
(br 34
(k 6 21 0x2622cc568e128c43aaa694555590755b48e83aa5e36a96821cad15e658c897a2dc1d4ab16d3221c6aa9b50e2479452ca4347489b)
(br 134
(k 7 19 0x36c9136c991fc7193b0aa34c538ab0b924c132578bf26e4ac4993615ea986d91b3bc07f2e4db0ca1545fa3e1b63bc2251709e4c48f8552525e82f49b1262bc658b90af19683847c7327c36c7b4bc1de4484d89936c5f96e1b654c778ab0d434c1044d1de1546589f166524aa85117a51871)
(br 56
(k 4 12 0xd2488ab1645f8558ea1445b88f10e2244d8a3)
(br 94
(k 8 25 0x21c2251b2464b49894d07f11e4490e4c44583a8d62cc2883a88784d26cdb06b2864c48f8b30b35149b88f10e4882c95626258c5d03bcd3194598cb2643828d92927e34c9992b2622cad4baa12223c554f441dc50978e71d656ca193710e1746654d13251d3d246ba8b1826a7a748438be9a12b24a4d6a7a4c45989ea86754e28b098f25e47ca49315947083d1b4224a49652ce02547da92ea45c3bd912c21b6a788ba622c25347511b2ca2643a95b137684b19431454cc50d0f1175d4ac8d0a9a9e8b39170c33bce90b2a2e5b42794d0d651ca09591d22589fa0e1d603e8fa5a11227e4c84d16629c3a88baea18d2b0c5ac294afe09e1743bc8da9a1362ccdb14529a878b0a522c635877a5a1b650d6554c23c7790f05721c7386a0a71327044384c872ba8912b250cce9314441cc418ab11e4a4a3)
(br 164
(k 7 23 0x11f6645c92b2645f85f91f3855514d2241685100e8eabe86517d5842faba8da17d2649e9c16449887096129ab8847c7392f265450b8a464dc8b9470d2a18b889916647da10c74740d31663a88f5542e46d2ce29c45d3d25e2fc2e86523a50d110092221a428e3bc4f893264348e11b42a86509a4d897911172174a693d2c22ac8e9a12e2194a295a1c22a68b8cb15f47c9192b1ce1c24fcd6ae25848888709a144619312f217565)
(k 9 31 0x15308f0bc6642dc598931561fc698354f436d531991ac2cc39c35674969320d2bc8258ba1664bc1a49913e23c04435aaa2ac24c5d25a3a8289652e42c6539d208f14627cb71560ea4985b82a13e21cef0e32aa4c857936117282778932cc2659d09eabe6586db2294ac65f4c49474f447c8b923236af84d86a27c1443a9720eabc81a8cb63c5545cb8a22eba82e4db11222c4d94611741d5313d0fe26cb30991172cc559b525e5048d88925605e269ded684d86b27e32c8f845caca864fc9e85bafad685bb8a2a6afa3a23e0bc36c87166b8836c89286754d09712fe54c31d2b08947c2c644844ae21042c9a90a0912d69532f25b88b13e2e498aca36a09a674ab85131e595612e20a47497938421e26c1b63496e50c891c227c778b3172a28da13e2cc12c9e95605e978359321cea98698e720e0185fc8fb3241c9e9c21a62e845cb350c134b924407a54c9933a4ac658c309a16e538ab09926c07c9f09919d1b57108755c11e3a8990741643519d2e44ad2d0a73a4132978e909a55c658410ba2ac969229b823c4881e93224c91b32104708778ba27c48c5989f3a54d05c8a71d4478ef1c227c5583209e9de3ac5b8e120e45caa8353825c426aea2aa1c8690524c4b28414441063a84c9663ac1a4d314e0b41ac8f0758b22a85998615e7084192228c094e90911a63bc658e70320b42a9110962dc3a87a0ef2643a9720a42cc698cb1d627c338211061d43485104f6942a89e89a0b21e84c8ba25e488290821c27486444128c644196b425a4c8b70824c4748db1460a4288c311e2441d08e89125ac893716d704148e95c410487136048cc8e319634c538ef11e45c3a89f17e2acad))))))
(br 183
(br 39
(br 169
(k 9 27 0x12b071a1e29e758c62469f96510f47caa9570f744c8b83190f39c485110e31ee3ad8f3dc9087f1364749791f25618e568e315622c2e8652ae2044507b8c6b18319633bc50c44c7b8c655c8f8b742c6d8369d225a25a7489ea1e484719570f73ac4ecb70eb4bc3f871ac60b325e38dad2aa44d2b59c0eb59d792c68384b49b11620c488e91de38c9d84d8a113e3a4c320e144408891572ac6d8e22c61432cc778e344c6d86d8ae172284f708f4bc4bc8595523a4a49591120e4c8478720da7485388f24644c718eb2862bc06579216448921c25b45e9490714f47395f07113e39c898e124657cb691717a2f2989716548e8c797955431eaaa225d41c52d09596e4bd210709c6ab8539570f734cb311116677822aca09336c979131ce1ec7b88b23e4ec71ac6cd86d8e31ce29e7b8ef0be2fe5589493622c434eb11f55c242878914ec42c7b8db44c23d3f089a161366991f2be3bd170e71363bcaf0d32523ac8b9131ce9784c89f2dd4d)
(k 9 26 0x1a81a9ee0b73dc69a1a2fe6d8c708f06a4381a94e06a06a42cf718e5988599639c5fcef15504490e4bd7f13e58d1f03538c43c4dc1a50b5fc6597e0eb18626435282524718cb41c0d32160f89f28658c838db0914fcaaafe7485f8b30732dc618c715e29c51cab0ab56c284e708148c4f8cb4841ee1d49791f22e1ec878cb07c5fce312611e409070932163dc658d31363bc4890e39c5f87f0e726444a2606a3bc8b8e712631c4f95a14e2fc2688b93e41c4a4f723e142cd8ef18e38c8588119613e618539569582b4eb13b4746d8ef18632c474e316341c3ad3f0ef1a63dc57917196504d692923a3ac3f93f20e55d1f077a765048e92239d0f23a5949899111657ca09772fe6144853b0b73bc9488fa7e41c758db50c1dea193f22eaa8758991b62bc559370db4ec8394922e4fd470969de21ebd9370f60f68b894aaa2867b96316321e738739636151308908b98e498a11de12638c838eb1de5384d97e1424bc990c72ac1a4498ab1c6284b74ad3d12911e14744c9ea2e2dc5f95715e4fc45cab92b13f2aceb0409d68386185b95642c5f9de22645ce712322611e8597515e90827ca121e124658652ea5948e8911022fcdb10712b3bc3d917276256758ab1ce1d66581a91f36c36d3109915a4acbf1171ce908478bf42cc74442166d88f9ce4448e93f2522ac42c738fe21e898a7067216958879161568b8599c60a11b49b07118e29c3fa1a1ce30c21c9b14e8384d8a12161b47393b23e7b84c84c96626c718bf10229c444ab09a7784d8ef1563dc758e32bcb9))
(k 9 29 0x1362844c8ad0a710623a4c89d15a1a85fcdb19c36c75041ac65b433875262534a09de0990d46587529a4cd550498ad0d4bf0bf20e20e47cb725a4848d8a71de1de2dcaba164a52b10b1b639c5793e1de27c911891ce3bc5fcad1226b425abfa164fcaf92333658c27d2f27617e27c8392d4ad1308589f2aa38cad98909f4ac55cef17e25a4a45795544c4bc959372ea5cc63a42bfab215a18613e224b715e5544793714e32c5f877a0ebf8c709f39ce907125620c5997f0b7534558c31174ec245410db4a42acad0ad2043ac508d30693bc6d90e0871b441117256a48534ef13f38cc2949282b188f93f07b45c838a13a436cbf0c72c630c7597a1362842ad1b15e29c949174841ed130b718e2b45991317e2bc53a5e28245ce709b0e738caf9431662048388717e126284eb1a62faa486d8a15951d4f413e6d90710e13e89874a161de8d94310724c31ce30c74bc24cbf03f1b69d8488ab23629c9d8a193e4749789d97e3a4e7075099164a10c717e7597213f15a6392b26e46c8388d90e25631c9d91b2267792f09b1a66586d89f23a578778c742c2525089d0ce27c2296e1d63bc89a861de2be8fa420a632c489ce1072ac658eb29c10e698899d65c4908489ce41c8f0db1d620c778e716e26c478778ca5fa2208141c3a4c716655d5511658c5991d15e204568910f61de41cc318e24d1f1575649191705b9b648cb59a60db2dc63a1616e4f88b9d609b41d2f10b11c1de6d92f1663a4e70ef1a63aca70ef2164ac6311e11b39cb193f2ae3ac83a261ce44c8b8a748553))
(k 9 29 0x889de10e7593b24624c558c327a2fc6d97112f42c658e311309f3bc7590b10e8f84f8ef4dc3bd211451c63bc3bd5718632c13e599d61deaa8872b42ae778cb15648c418571c61de538eb1552dca30979d627a27c6daaa13e8b86da426382049f2aa13e869711b613c438aa8ef35a0b2b890d31c48c9797a4888689f1de47c918779c60bc554db1554b465a0e14e2dc778bd46c1b68f8c717a434a08631364c4948ab0ef44c598e317e15a4186da464bc8b849a3632caf077a7a3a45589317a484554db2461565391725e2fc2826d96e21641c2acad1b64bcc709115a65844d0727d3f1131d65549f8579d21d28d84f98e2dc14246cef0ca154388aa96624c4497121632cdb25e18e22d2111716e5f9ce18e13e858699de38c9488f92355441c7189ea3e2e4830b722e8984186a1a630c8391754c32c6d89f15642c91a7e216554919ce065444b089b15a30c658bf1132e47195320e27e54c658e30966d8484812261a86d8ef20e2fc89a7a18e47c898b31362ac218cb14e38c9190645847ce721641c6d92325e5191b58c2fc439492424bc3ad1704938445c5f89323e384db16b66c4fc6da6618e41d230d332c02a8393646c30c4f84d9b632caf055a7a34c5ba1622e36c4dd0b2922cc5f9ce1d62867189b23639c39ccb09f42c634742dc36cbf14e25e778858962e4565112a653c2fc5b9c61de38c499110962e4918ab5ec23ea19872c225a9b85baa6444999d628c2765fa0e16e1d65f88f93e28c859071de2ad5712f1de9088f91326629c598e32863a45585b9b623e8585fa0e22e77899946e78698db20e6584bcd322e22e8588b26e47c45ce320e21665ac613e21c5996b15628a6d86dac626e71897a1623e90890a6613e2f8ef31c54c53a3623631c498b314342c558cb4fd2b)))))))
(br 162
(br 50
(br 93
(k 9 36 0x4889b16c5984f8ef45c3190220c4f4eb0812e461c670438672045f0832742747b0408b912241c9f1c430ca70e6122458439c60823e84c4d316145c999de56c56877877a4285846a5621e919390ef3a4234f711706b2057d12b5642fa7094ea491b0d344c117234ef41c3bc9d10b22634c5f8ad2823d88998614927c6188711a758978ef23644c44c8b12b3dd7308b93618c7d1531c404f2049f24420e469c60bf0960d64693a11a4cc8106b25c234b30a48aea987f09d1f49c840922504419b62fe13e48460d31234238879d22fe968bf8b254c45d3908722e568409222fe388468fa18627ca709f2cd8f08110f22e2cc538e3524ac9132364a4389214f4690ef20e55838c91870a56a484d11a2923e8ab0e22e443d7112246caeaca43445c16c5f86b1172cc3895a4ac868db0ae18c1c4558524ef2fe5348d91321e41c7b9021ec718d307e134af96525c234398910fa1645593a2e436c699431722cd2d0ab166538468b31a64381a4539de618778db11a2cc559169d87480fc9b25c209070b312c7587594e1ac918a198618c3d82d93d11725c5390e10233819ca74ec3dcad15628634c1f45710e57c9986b1061543d8391661024b8778fe1443bd070ef30c5844f4ab36c3dca723c398558d31661cc3f8eb12423c8b13e5e859c9b08714e0ba4f87145c2f87f09b2fc4592309b41c42c898f70e241c9d10b09648c9d93d1ee4885f9232b4204351c66582fc9f27603593e45c979292364e54321c50c9106713a244b309990220c468f610e3e87791625e41c6593125c2e47f14329c3bcc30ef22e5683bc3e92e5e8779071d25582e44e9de1565f8ad38c166485430ad0d44587ba7241c5594d1175fc74853a5e10e8d92d1862f53710b08123429c970a72cc235432722ca389594f4e7)
(br 75
(k 9 34 0x54c8109619c7087113215c468358591161ec5e87127c1a48904213e4e85e91e4a4a38912260bd3bd3b04f1a6174899730f62f4ad0bd29c0d327c690a48d236cb314e2681b68b9664ac639132ca1ec4385e93e1b6858a73122d8568bd07222438867122594539362ca27659a9a14e83841c3397a2444f8ad2ac43c2689f17e2b44489d12244ce910d22643c2ccdb30c46ca69c60b342c7784c8871569d8348a6624b69312361665e85f94913245c730bd30c46d070bd1de9482acef0e241cc496d13630c2f50f44c31c6dabeab8b908721634c558ad0d329c7b87b8b927c3dc69a2e25621c858a74bc4bc5997e18e7488998615618e61a0e8f82428f93e45c7b85f87f1ee46c838711869589b14e2565583495a23c2cc2ccf720e45c5696b24427c5696920e36c85a261b6719961b62644393f21e204c293b216564a69492d61022e89f9d213a908638db4cc2cc56a5e26683818a361025e8879862166584c50b29ce7)
(br 57
(br 156
(k 6 15 0x1c24c85f9161125589b8e129c5ac7f1d6c88b30821743d93d2364ec6d89a1ce7189d9d211a1165e9361ce1364c8c31d22fc6d83d9566589d81898e1a45e8e308d22cad)
(k 9 27 0x8716620ccd8bf31a594a48b91ce2ca0c45f88b2925588914e26c4c8bf8a18bf91a3bce708b2b42344c9a61ce348a18ad5249f1490995c45389b38c29c5599615a5e84c8d497d14e39c9f09f2ac31c9b06905f3dc4589b274224bd0bf38c1a40622086947ca485917a568568ab17e6589d89ea3634c718b9a2620e86871a6248c4c4db0c732c910ef13e23e268bd1ce2746758c3ac18c53a761de9f89d89a21648d1f08fae6948538ad2f44ec5f07f44c2cc858a728647ccb11f19671a5623e4f91f3dc8d8eb0fa30c438d311226c968be94e13e5f90d0961722cc5589d0fa2244c8a722c0c6458b208b47c830831666584683390e264e30ef0be1164f95a2c634c7592b25e26c8b9071ee36c6589597e3484c88b2f439c4dca720e2fc434f717a2e49785e8a713a56a76a587588988993eb890708758c1de739072ac1a84884894e9e84f89a0fa27c4d86720e16c8d08f89d22c7597e13e5e8488a722427c21ca70a7264264bd18e0d442c779132662fc758db4f43e85991a2ca4b45e88b2ad2b0a713239ce312b12d14e4bc9f0998ce8f8830e75ac2344d1d226cb90218484c726641c690f620c8d186164488a71361a629c9f15632c4842c88f13a29c318871563a48b17a56b261492fc748390b1a3e22cc297243404d27c8d1161446184718e1ec439664ec538719491164e8488830623842e8b222c5f87b27641cc28188e238c53a3e18c558e910e2742c95a26c2b410e59afa4ec618a708d22c29d3d0bf10629c439c611a4d8d215627c5c4914b424430cad32c29c7d13d2f421c538aeb225cc9e8b19c61749908f8cb17a18653ac64489192f1b65f4749132160c627cf70ad0d45f85f856a3e468a497218629c31a76112274458a194e4386d861ad671a5609115a268a71361f4558cb17a21c4489d19d6f))
(br 39
(k 9 23 0x12b1224f8369560d2244990892564c4830891fc34d1f08f4dc22c369662fe338224ab1661fd2909108f54c208e31de3846d8b327a2687794339c4f47106a1561b4a48bf1364343491a13625e3bca70fe3a41a8e31a62347d1490d211a4895a0e747c2d96d25250c7489b0425c85fa2e42c9d8f71a67584691e16647c8710730c2fcef23611e6384593613e3488589b07e23e348b908916c718ef1862b4a71c109f22c8f8ef18e1d630c7794e5e84f8539962a85c86195a2ac4781d0e2172448038aa15a2cc538d217abe85686917c20c9b0bd1566582b48d38c7f0479d6204838e30be29c568711de26c6188d17231c2f44d19c2e4318ad2264fc3f8a71c616c27c8b0c31968392215611a2e51b0db27c6588da862cc3688d94e1164c848a1615a264eb04695622c758ad1de9c850c9f3dc1c62b89f0d63bc6739d5d0d30d32f4778a711f2fc0d23fa922ac15677916244244438a730c27c4590711f3bc5f9b61433bca491b0ce7185f8ef06317a538674ec264538c31661b64f9960fe4b48f87b8a49a61ee3ac9ba3e54c9f0d31368985fc9f22e3dccb08b4ec27c878ad2f44d1130a642c55cbf24611a5992f0b350c8385f9b62162ace30a71de618cb0ad1663887d059a1e27c468db264e752c8710220c5c93b1de29c20cb30eb1c427cc30b31f429ce70e72343dc30ca7132488538d20ae39c6188317f27ccb081122234448690c34ec5c8539ce2a8264890cb2445c84f9020d4468b60c739c6585b25a132698bd10217cab053922234e311f19639c5589f10e16c9094917a5683acbf22e32c438e31662ac618469ce18618c559de14e39d070ab36c4c8698e70d327c558ae20e29cb922c1a4618bd08b23c23cab21620c39cb90ae36c368890ad26c38844c9b14e2349f0234ad47cb304095a658538fa1ce32c52cab10e1a432ca721a26c911fd6f)
(k 8 20 0x39c8b04691655877a6601f2447084b0f62344c89b2768d85f9a611643829c831ce7b844cbf4ac29c4bd471ce5e87392b1665c84d8b31ce244b590711f2fc718db0d287814e1595611a5c82c86d2364ac869290c64c8558620da30c478ab2f41ce5387097a8784c9362d611a338e12522ac5985f0e22e44c93e07d39c34cbd0ab36c39cbf0bd3a45c83122c2528f8a709f2f47093b0da1ec4d6445393d0f636c5f8e31ce2649d8710a72cc29c7d09f12c2a8831a41fce711648c2d95638ca18e11a6156318990d24344784d1364884f93d1321b4418158961c4488489561327383532d3908d0c745c639ce34c7b88f9662fc90873a9238431c22cbf4ec30ca709132c39c870b317e4e4690cb26c2924397a23c21c7785f14e2fc9d0acad)))))
(br 76
(k 0 0 0x0)
(br 34
(br 169
(k 9 28 0x8d3bc4991712941c858a11663ac3841fc632dc52c8e8eb5ac1b629a7e23e4349887f30a524a19730713bcd312b14b2aca38c73dc41c779ce16625c738ef1ee41d4f14b25671854877936478ba778d243c738d30bd31c1f85728e22c2f8598bd15624ca909323c2a4e30b31ac6183e8f610f2744594212b1f4710398fa504b910712e8e84b9022c81c4398962ae1647f05922c1b421102ae824ca91663dc618ab1ce5241745908f07d1072ac278962ccbd4e424c478710ef25c45ce328e1c6838459ce28e39cc309091e25c208691663a47b89b156638478971de3dc638ab1c24e83f97a5681527588d2dc8b90b10222c43c9b0b739c55c26cb71ce2342992b102598ad11338c3ac56a421de55844ce315a57c9991b25c1c64b8e71d62345d12f04089e2ac999674c49c9792b2554c298e06d28417a9c9661d69794313a25cf732414c23d0f12e0e62745493622c468810bd1fc5992309b42c4996527625e2043f89311626c5c8b34ac56844d4d3ac25c4bcef45c1dea691738c14c758db1c617c56a8622ea484e8ab12e12e598a48972b4f708112e739760948e10e62dc55936156958da31c7b8bb27225c2cc55ca112b5948f8c318e1d6a790b0a636c8d11f3bc1cca583591f174638b74b423cbd0eb08f26c22d2b27231c6904da8e4ac485170aba26758abb0a25c23cb72a42044b8bb1267382085306b47c5505311e50c2ac7ba564e84686d8ab0ba508948e724c1748116e23e7091708f18e5e84793a25d070479ee55c4d8619de44c5086b1d641c738758e72ac52c4b8c72741ccbd2b49f)
(br 191
(br 70
(k 8 23 0x18e1de598734ec8795928e12caf8e107d45cd30ad3dc758c30eb07b9a614c898c325e18e10959134478b727c52d0708f21c23c599b62525583e83e85e2a4150ab27436c4f9071eeb284587f18911f36c7793e15287899a0e09e618c905722e2e65c8ab04f124b70b72743241907107d1fcbb09f1171ec458420fe0d31b46d9360645488723ca1021c7b38c1f45311e2cc46cad07b1ace2843b5e29228521332252b69130bb1669789d93718745cb28e32fc46c2992e07283852c90a2645caa9312366445694926e4e48eaae7386d89f04d2b4598e323641d41)
(br 37
(k 8 21 0x5b96e508e70692fc30cad11f1165583f98e0a11c48706193a15c598ab10e0c84588713c13ccb0691cc2a82dca11340923697a2560d21763885d1fc438ab952154638738e62749f0632661745988715a3bc6992e116274b90bf09b15727c6919231c3851f27639c27ccb0ad30c1b4b30cb21c1ce398b32742cc659561364b8b9204324988e91424344087397a0d27784089a13a2ec718e710e2ac5c84f17a2a87123c2ac5483491e15245a721661ac4d8710fe18c699431d638c8e89d0ef0694ac22c4712e26c36cbd09b1c6438739d217e4acab0b712e6995210234c4f09b32c2ac23c871669c8188972e438c758548fe46c4d84b89e3a465877a6634c8394221e38c7b899966324274eb11f51c2ad1b11b34c9c894a56a589d8e912e2ac38c8b9472c256c4b8ab10e9091b09729ea48bd1ee13638d071d61d29982dc974342cccb2ec7d)
(br 79
(k 7 17 0x8b0490c71a4d32662cc618da2ec1f0d60fe8680f8ad0e2478348548e230c599330663985516d0cb16e0f80f8da4e82b47f13a7b856a3e0e20e2439330e62b45d82117e25ca48590aa5c8284568d2274658569ce2fc8f8f60ae11606c3d8332fcc686b0861fc648ab17625c21c9d0aa47c81)
(k 9 29 0x3e8630ba31c5f94925a25c1083113623e5594119610f274369ce136268eb1c230c1b4c907220e05d156969650e64e4e703f25c958c30c932c32c5f8d31c230c5b88f1665d82b82a47d0e64e8e107e25c2e8211860e43882a1521fc3102dc870672aca4873aaa3e821192174458c306d23ca105b89d0fe5083f2e23848b8c9282144408ab26c1c423c40897136549290a130c204e12721444d0618db284358b3474350811961d24e8748fa4e4708b20fa1648e8d21540423e94b1861043483e8b23a4438a79925e8278558e70d4c68c917a2a42a8712b43d831c558730be2fcab94922e16e4783109b1fc9d8e723e32c7d1861742cc5b87f0c617c478691c22fc2049b0e230c6d92e38c2f438cb710e4ac8d85f8e6136638238722ac4e44323a1c6648638bf1ce2b823c6917e21c738db1d626cbb08f1364085e85e99219c4092e11605f9c6458c71b650c239ce1162684b87e1165e86d17422c4085b89a599520e332444d4f2561041ecb70fe17c6d8ab0e321c2dd0f0673ac6185e8ab26c0ce558739c6368348db0c32ec8f034857174592842842048f136142558408620fe2acc90a12920c4630690e434cbd09a0d26195a16e16e5f8a39ce14c19d0718e3841b4f70ab0a6624bb8c70fe226719de30c6d8648719763ac618648da4783bcc90ce31ca493611e0a6508bf0aa0d42c8e70fc242164bb20444c64a3e20e384cb0ab0eb2dc708db27630d2b06d2cc4cc36ce322630c44ce743c32439c811865693a0f8508549ce30c9c84d89a10e6d8bf1560da4587312e0842c8558971ce312a39390a20c494859a1e3e8948aa13a5d84d9022b4b9))))
(br 92
(k 9 27 0x2741f438942a590b11e0fa27843ca487115610c1884d0c60848e84a0da4f95213a398284252ec27c5b88b0423dc5d88726c1f49312e15447c3386d136176134a90aa1f41b4410e21241c9170b2a1a2ca3684962416d5d0399521443e8712d2504d09a92da4c436a520510fad08620358711c624c4f2920486309a2ec458492da1ec1087d1ce21ca1234176a09a1382664c283f0ce15226931292124524552ba4e43587313e25c508b20a22d85d91a574c294116e595a109a26c4b89592322e24c4ad1f2a40a23389b0c414446a3a21a1f44b89d31c434410931ce574710a92820541884d1363682d9421421c49f03687d2722eda72e624c0c821020a5e2d85508f8fa2c85da160428e826a822e6c2b1214210e3e8c31262ecbe8e72921ec2a93b0a22750f18323e39c2c83122e1cb2212618e2a48d2822ec618390921642a8ab29221c4e95a20457c458c30879b60c47d15a2ac39cbb0aa11f1f49d08124c4d83e8e20421b4a107d144e9)
(br 180
(k 9 27 0x368508fa2045688d12613e4e8e31961163a4e708b41c1424fa5e0fa2746d8812822f4b79d622e5041ed0d16e0e343c571412fc5b08b0868d827ca11662aa3e91d1922fc2e8ad06b2045245f8cb2ca4d8268391022848d1fcab11e46c1684b17e4fc1747f072104638e11d60f62683f95a21c0498fe5688715616c9d8ba2ca36856aba408208ad1545e83bc8688d284a48811f41360122086752c4082093e09a9f82e8422f4c991607d38c2b48113664c6388f1a414239c571a138c2488f18e2ac5f8ad2b2474409920ae0d223ac49552b25085d09f31c624e90029425e8390a12b22480488b1c6174248422ac10438c249425684983f93e4085982e95a2843512f12f32cc95bc4f07f02b81097a4c409052124649131071647d0aa2fc5649d07d2ac1963493e0ba5683906a0ba468559024b84f8ad0ce22c2b4c91b60e44e84e9d20eb2b46491b05d44c6590b0bf3bc5984f93a06a3a48d90b1664d9021962488f05964427c2cc9d1a427c970324412cc4d8e925a1a4b70b30e92047d1910e9275590c92f473045c9b0932b42b4ab0aa25c810ef1b64782b4812cc36d911415641644109d0960d4868e928422cbd0bd02441c24c8d9d21de5e8cb0bd25c29e779660a63bcd30749de25c4792910e4d8658a144c2843508f05e26c810a138c39c4987493a5f8fa04234cc48e12b221ab89992da1423d9410720522b4810154a417449234bb)
(br 70
(k 9 30 0x558870b323c4084f85b9560b64388b09207127c838ef0ce10e7185f15c5242ac7b2ec38cc913a1c62ec3196d1a61342ac6b0f616c9d80f09230c2591b13a0da5481910e4794207d2dc324b315a5745d8491d63dc4789f0bb1347f06715a6385988391e398598558fa2049704b16623c55a722fc2fc4d8638521026483593e13a9d83dcbf2b40a49c91e0520da758bb1860563896609e1661c44d8fa23c5686718604822e4d92916615c5585d13c618191161ec3884d9761f4a11211020249700c976012338731442845696529250c6986718e25c598e32a4930730b35244789f1163987b9664e4918879b612e9d84091e15a8b8398ce16623c7b0a2268bc8db41c104550b321c2ccc31492ac0e62fc2586238845ca921e22e6d9072721447d02a44b0e20e24f89a21c5596e043d971347093f27255c3d95241c7b88b9d621c388c3156b28134710321cc248391521f41506b1022b49085b91e0e44bcb304a256c88548a213e0fe5686b0fa594648821b65249988f04d4e53116c2fc43cb302a4e8548ad20e36c4e8871562dc64a3613e12e5686d01236c878671922742b4eb0972cc1cc8f16e0eb23ca90ad30c1f45124c1fc4385f2ba2b4758ab9560e2479070eb21a1242b8b71de4f82798650a3e07b1261fc458671c62dcc895211e4e89794210e16e36ce32ec284c30a116e31c4989d11e8d81c4e325c19cab14327c0be5488f03d9525d82f93e1245b88b0ce21c5589d2fc33227c4f1992845b8ab41c31c48d3f22e4c4af88123636c9085ba1e13ea48d0a0e6441ad39054992b991d55c5642083589a204390638822a48e9a1322524778872b4e7)
(k 9 33 0x1fc4d9020b42994d10e18c709071863ac3f93e17c1423695638c3599318e13622c1ec458d21365083695617e738639265482a4931365b827869076136548f710e136358592f408126ca90721042486316e5745083217e1d63886916e164174a105d1242d86b2ec1c4498f71b638c3f8631cc2844f8c71ee1648e84d34a2ec2ec5d32c4a4718c717e21c408731765982044d8ba284558731664b85989b17627c10c6b0e71fc2fc730bb32c2dca102b1242fcc892e1021fc592742924e8b30e224c26c5d15426d390711521d65f84589f1cc3bc9b09321c4ecf709b31c1024986b07122c3988713c22e408a59ee31c9d8871ce1549d05997e22c439760e221c4f94213a2a49717a5681ad611b63a40d89304a25c8794705b204248cb17a13c1eca10ae1c6102568bd1fc17e3489a0e92743984f17a2a93910e1c4218ab23c38c25d1f1162cc698ef0c734a4d9930c716634cc9a1e41c1932748392936e6d89693639c658ab1261ee5997e1a61a67787b23a13a5f82d90242c2dd6b10f24c5586da0e1567182acdb39c1ce3f89711b38cc952c2cc6d8b7053284558e317c25c3249b0a195236cbf28e41c8f024c4d97e41c3bcb709b51c5b0bd1ce1a45b8570be4585509d12439c7f05b1de5086992e5d824c5588b12e5f90b1962367785f91e2568383d9c63983f88f12e10c658b72562865246590d2ec8387112610e1fc748cb0d625c2f94211e2486986b2042047313c1de5e8eb23a32c738c925e3dc958934e47d))))))
(br 93
(k 9 28 0x4711e0e8438b224c9e8831360811f4012738b325626c8680243524c8d13e0821481d8531a413e4786b1060e8738478531a41f93d1654905313e0fc0d25389f0fe17c469020d24d8b717411a4985903f88718625c4f89b18c3985f0f60840881d1d21a42ca921665382a09b25620c3491313a4084106a18c204b327a6582c8b708127cb888715613c8687d1c439c5247d1023a44f8290b21242097329a1c41c9413124a4b904f93a3bc2753b2e62cc274db27a24c5c88d0fa4349101ac970fe19c2049f2344ec3f9ce2dc0e8590e229c6589a0d24bc7b8bf13625c2e8cb22e21c0b23492607f2cc5c971234ad0ab08f059106408ce44c14c3e8f63ac3bcc30670fa4983d8a210410e12e539614f4298418ce3ac1d9431a63246900e8631ee408b70824d8b710644c6d8c327a0a44981f15614c7384716c248871960fc3f8390f61a45d09b12e3589f15a12e2b4408470ef2ac7b8570821de8387d19606b63c9b0359de12e6d8ab1fc32c4793e156738c780e9de39d312441d27792308e3dc9b8c31a632c8993f0ce36c2586b09239c598ab15a27c4388f1ccbd)
(br 57
(k 9 33 0x2560be198c929c324bf23a1ac2249b17d27c2242e85106a1a471020c8129c4f91d0811c4648419cea983696608908720c2d90d18e24ca712e1042685f1921c4358439669d82f413e4194e144238538b213444902066388c906a2489d8e72e426d391c623e5b88691e10b2868e8c92a626c262648cb1d634c7b84ba3e05eb18e709b31c25c248fe5e84da7219c3245990614e2f8e30ab2242ac638b316e36cb911e3e85988f0d220c338b88531060e410457102584204b91174341988f0d624c2dc6927c1347d11210619c3591d0831f42992b10222419c9321a558134b31721ac708630fa4ec15c3592e38c6485112621c478691122d85b8b91562ccb98c926c8d06d2922cc2ac4389f1ce418368d21261f463029072b88959de2922243e8835641a421cb716432c73a6e1064d84f97d2fe2c241902256156408b30d22e4e90908d26493a1de7590b2365cc2f89722647c3589f17219c17e4f91b124449570971663d83594921c18d071a92767b83d88711f27c85899ae219c4d9de0ef484c323416cab06b0862e83585a1de0e8348892e2388388b211a6482f92632c3244f93a2f4ad)
(br 75
(k 9 35 0x7229c0ce408bf2263bc3589d21e23c388b70c938c6d8d206927c9e86394e0d46d92610d2dc8d08d2ac0ce34871106598468b313e24c9990711e56834871102738649362e42160e8930c62b45589f1722cc910395c43e82f99644c718e125251c8e84f19219c4f95622627caa8ef47c739210c60e43d8830fe224348b30630832cc39cef2b45b82fc812e42b49b0b3136618658910d21ac3e8e71c63bc648291122cc5c8ad29c2cc2b49f10213e6d8469ce3a4538cb574310ae8630c321c9091b22e24c3d88309d23c30c8121a3485f0c72443e8d31563845c8151640ad2cd1f10641cb98e70bf1a6498569c630c6d8b70330892dc7d09f32c5389b13431c1ac6d90727c1acb308913e558599ce1a6b883dc8f912658438b215a4d84d9861125385688923c174569711d22cc2c9060841a47b08d1663e8b906990b4846d85d1121a65389b18623e4ac6989b13a65859a7a1368383e8590ce23cab10b3a42fcb9205490b30b220c0ec499170c72de45cad1de1ce41d5907f1742cc670b326c27a598c720e39c2e93b20444c24c6b0ae3d9221566181fcab20e2047d0e718e1f42c94e14e39c4acb31a628e358ad1243bc2cd0b10e41caf85d0a739c6387b0ae384498539868785846b0ae5b83f87b27cbd)
(k 9 32 0x4342246919639c498ad0121640742891e0b2388538fa1925e8b91a44393b2362dc949711de30c6985f0d61ec4183111b1fc4345f8b72763bc89156082568558a215a2c8145492e4658368e21663e839c368b346c32cf705123c910ab12615a1121987b1ce20c208e3136144558208be4693b0839c21a410851192368168368d24884d96e15a2762b46929c45c269725341645585316e5245f82988226c150ad1a641c758f717e2dc9d8a70be15a448670c42cc31cad06a1122b49f32c1363493b1560545c8e2ae826c4f8db14346c5990f22627a9f922174758d30a21363e82896e29c244412f41b45382f93e1a42c8711722443a4bd204112539291c61ac3d88309a13e5c91b10e2dc3882d25fa1a0c91a6539021ec48841a521a68d859cbf32c29ce30bf39c2fc8d0e22525c8da0d20da2e4948eb2362dc8d2cc32c7395611a1ac449212362cc3886212239cbd0870512dc5c88d1223e84884490e27c5395a05f0ba498e70d21de39cad09309a3240a89b0e23685f4912f426c4f8ab0e247c8108d2dc29c4d8fa13e2dc5f8c31433bc42d4910b55c3bce309f39d670811222b4388890914f4cb1fd4b02388324428827c930f620c3385c89a46841a7e21c6982349f21636c4d9121c42b45d0932765b82b49307210cab043c832445597a1562cc488bd19243c42cb90e220c26cb71862b82b4910690a22f46d29c2fc9d8832922ac5c87b1663247387117a7584f83ac6594e324778e11a63684f91a11219cab0a70c4810b30ce166a593f06d34c388311c63ac448911723e8618ef22e41c6d8cb0cb29c898b713e27e85831d7d2ac32c3d90b1362ac5f2960e32b45388113e8783e83895a24c658b717a13e409a609f1964484982f882468510e21f45e85e8ab204eb04d292204369723fade2789d)))))))
(br 84
(k 0 0 0x0)
(br 178
(br 93
(k 8 25 0x4b423cab0be3e8e317e0c43988301a1240926daba2721c8438a21b63889713e11a42c478730fe0e42f8c313e4d84682da5a574690d311a4b42487113e45822d5d312664c28712e428614e9e8e94b44b91b29a24e13e8b88b4c43f9990b91c639c29d1b22e3ac9194d57422eae8e941c5750d04696322e5a47b94d63443ce120e2e45592727aa490206990d1ce23d0f1c62ac1f53b08613e4589e9d60b63384593d29c812ba1cc578490f4819175747484d1461a44d87f2164bc38438a5a27c41cc31d626241ce712f48c45c53ae22565f4919673dc4f48b927272206ae97129acc82c93d32c3849388ba9a8689d88ba5a8787485584590e4c48685b13e2c95e4881cc9f1270fa2e445d8528217223ce90a2082b8874a9a092458a48f64344504fa4e0ac6d8b20e749c8698624e164ab05908720c32c738a71f43d88f42c1149b0e217e23c4f91a0b6164458694c49d)
(br 115
(k 9 27 0x29222e41c5598e2fc1fcdb0bf28c4ea3eaf8889231d64f82fc8d6242fd031032924c55b17a102538cb13920ea084e9391c4c28989c61b65b54f18d5646154d0af93327640c28d2f1d24c44b8af23646a7a12230c438991712be52cb78992664689d12350431c235315744093d20e27697851a1e2e6c28a990f2f452cb99332463ac658c308e5348794117a29c4ea3e1321064690f08e1cc5e8cb0fe29c4e881b0a8d89195f17a52c8f8bf14e62c658639c62628189d282ad84ec8794d25e114a31c5430a715e2744c9491022f43d1712c65bc979390e348c5e90f10f47d2d06da3e4c4448b19322bc618cb08350c2ae8198523e5748f0992f42e440820cdb2923692d30a18c19cbd2a615e639460db28d0f10f25c28236d1f2741b69c93106d28c4690313243c4c4af10248831c8712217cbe8b921e4fa4e1c627ca38eb0e32acad93f09f2e43a49897e11b20ca4a2e1632e54308328e5e82fc47d431d64f93b27a38c3e98e09724e4f99613e46ca712717a25cb7a1e11a2047488912d1c6558b92450b)
(br 181
(k 9 28 0x17e46ca18e312f0c749c96a8e63451c9192721a838b1848a1615610ea3a0628241cdb147097434e110321ac68a38e320e5b4b994311e42d7f47c282489ee18e06249cab12326c26c990ab23c47cf715d2448d8454e458431c832164bc7b9392f40844388f881a4e468938c626434d230d226c6192f23609d2650b0e322c40c47cf738420655a1a0c747cbd1412da49cab870ab2444a395309d30c9184ea8626c978bd0831fd070c315610e4e89b1323843f8e32452b0cb17e20c1fc559364341fcbd11e8b84e92718e1867088f1962f42f47f09d1721fc9707095648825cbf42c38cd31643329c8bd29625c8b96f07a8788886d286584ac8b91324b43a5391391329e8c4a626142241ec6d2621fd491272924695e21d032e51f33e23c3189b20e38461d8319625cac86152d2925049895b093a069595607f47c859113ac3a52316308b47d4b0a316360d2f13120e3a57d1030eb47d390db24e18e859311395347090d59c28c47cb93dc4bd170f722e69893a1e22e24641c3d2ae53ca393310b34cb0959332434a08f72921ee9c8d488b0492e42f9431a6435031032727587594627227293a1e28e42c959112623dc698a325c12445c9d1ccbf13928e296a489b0834448b92d24625a8784526257831d2721610e6993912f1d222d031393ac2254b1463dc988732f49f)
(br 159
(k 9 24 0x4e42529a624b496128648848ae21790951121610d29d310e925c5f8559021c44e48904104a42c9907f2e4264b08e93a22bc3887f0af2f53d09e97e4681eab22c24448198936a2bc41d9d04497a43c88a7a42c08fa1641d9d17acc87d2062054104ca56c285c93950c264264ab0e122440846986a4849d9928627a5e94929c0e26dae227a2e44c90b18e29ce321a1229881c8b914e1f4411b43ac8588197e122408e318610230c4f9492e238ca70c349c2455909f21a45c8394d0ab49ca491227a444b90ab62452488a8627a5e8a4932ae849c31ceb2de85893a0e1d6a984c9b643c204619c624617a9390f2bc0db47d851033a4b090f3841564f8911c4282ae91721638cb94b43ac2fc0f46923e36c2381287225c3985f27c718a49860938b212943141614ae9721c47085c91a29a2fc4505c94912e4ecdb1c231c659d22824b559046a824b4910bf082868a48711224ac3844887122e585590e353440c410494441652d0bf4c47482c89f1141b449cbf0b241c5f51122e24e868c719cab09743c9d)
(br 71
(k 9 27 0x10725ac295d4f49789dace1eeb887f29213d286524afa063ac3fa2e22c748b1a1a12240ca30a31c425e4c8fa21a21c8904088b1d23dd0318e2242450d0da7082ad3925e1f4b187312e42c3d917106264444e136c20e489360461024191a0594e4bf0b88da1444e49925e1a43d88311a27aa48452bc42c2ac6194e2bc4497a33257450d492e2534b09111392365f56707114e969331274c4918639d21a6978888339865649788b41c31cf70af45c164bf09106d4f4228810128ce5e88fab20927482ca920915055d04d2064185787a25cdb1a524e29c8394122e2fc36d6f12e3dc369492ba86a8e0d636c7487b11a25c2345b17e14e4193a09d1a43d8731671b4268710c32a641c8909225a21d5904521a7484592225a40883afa10b1c221d1f1d6266838f72ac2fc4cccb45c216979071ee538818e91965e93e2722f48584f9b630a524e311f5bc40816c6d25a6144589117a204a30af25c2bd1709e9a638c4f8eb29c6350d09f2750f)
(k 9 22 0x22e9588897214e38d3913e20631c659ee12229c7d13d5e42e53107b9727492d38c4e9332464ac9894b1d230c6d87f1d60f67ba8e1d640d0d0db10d31c53865888a8e5f8959ee5586590d0b39a6434a71d63dc6da5e0c724432d0d12e26c4687b8732fca38c309734c244db0bf3ac4587f28c12c4f97a10319629c911c62fc51ceb1325649693d0e35245e84d9b65788d8458af38c5e85e9a64b438d430e33ad0f0258a713b244878e12045f85c82e55d3a48893921e18eb894917a29a8684927c4343695e1c22f5590311041fc6184a03489b21638c40b4a48985112144a48bd17413e30c1b12226c9c91715f2e4578e123445c9189892327ca68459b61969c88b9d60b28889c87b94731d67046a62286418cb42c51c41c494bc53c578cb25e3ac6d89d30a2051b0eb20e48d0d08b1ee36d7106d08a32c32d0d15e4448d8810710f45f0af1172de42cb898d1395847597e53c978a321a9d84194320e7187492724653c49d3d1674344e53b1274c4664f71074b4c28a390d2361fc3995d12e5bc65ae219626c4b5071474f429d0d1c68b84b5471034e52f2442ac8689795f40c32c8598625e5e91b0ab36c46ceb09f1d65c8e34ac1366d89f1ee2bc6191b25624e698278af3ac664a4a7238d0f18d97))))))
(br 50
(k 0 0 0x0)
(br 170
(br 42
(br 134
(br 164
(k 7 17 0xa307794648c1a50f384384bf10f26e59830ca32728f86988791f3849c9261a93857110717e4f89397226c0d24fd3b1861c64992712740c48c7093e2d699881a9a4e430c8e99621eb88c61461c24f8919264e4a68b91365044ed1f2e2af8931c69191f1661b6408839862064d8409961367b8ef09d29c38c7b0db1ee3bc8794d0825c870a4e1a4510bb1660d2368cb29a1f4448eb1c614e4e83d89b36ca98499d22e517)
(k 9 25 0x5042244711e2cc4984789743c12cbf136348b91060d2384a39231363bc93a061ee5393a2ec1a51d02187b1447d07d0d264836c5393a474388c4a8240834a721b61b43a4a72442525b8210ce1243199110626c5f82d8709121045b9390690f64983d9360931047d0542891a1611223499611227c7795f14e17c048211c226c0887f0fa14424cb90498a23894d1965185c84a4819465049c86d27e3bc8b831c932dc4a4b92343f8710f70fe16c7085f1de48c8b894972408a68971724e47792214316e234930f612e358499363a43886d13b28cb308112e1b6474a08410126445c91a32424c6d09745c70a3e1663483e9961291f4a70c40363989b23e1124b8391d61a4708384bf1464f827c8d4e44788e92211e20cbb0469263bc6193720648c708b89370ce3bc47a76598b90a311b25c478b918326c3f89f1ad2245b846a3e11aab8ae9c2a088f840a761cc5c94e08d1025185b93e1a4778499661263585186b2ae41c9388909f44cb38e111e1a4408778e31c26c4cc97952c4ba3e0f6128a71b69483a48132c4a47129a0fe3bc9389b14619231941272192948a09c207a448150b09470d325caf87f1ee8e8408ef1369494122e4689497211f4a415c7794132223c539171b69d94d0961c42c8631c25b8648da05924ca684d8f60549c9963e89a0890862fc244931de518c30572043681893616e3f85f8931363bc618b722e5d8518bf26e4fc639173125346197732c0c4a713e1122dc1d8732064ec2986b13629abc8cb1d2644488711a45d))
(br 174
(br 86
(k 8 19 0x30c5f8c912626c698b484b88a4683ac938f72624e8b91ce4dc4d89893732c32c73a520c34ac730eb0e26993e0c638c7584fa6e1fc388b90c40311248d1ee07f235170e22924e8a49531a424d290310e24191b2cc9b9072a6104c587110638c3d8930624c48fa0623441c738710fe47d1b1724884387389b59c57c4514128c1081a549234624e913f46c2fc7487b4c46251708d5c4674349920c92c23494731232cf71270a31c622a521ce9e98e28e49c2091b19b4a444cc1a221c421d3b07b2564f85180ea26a5889ade10e8b81fc8d3a4074c911325249c5d9ee24e31c958872fc11f21cc319217e8893a1111648b95f4f4ef)
(br 78
(k 9 23 0x12b45c49c95a765fca18bb969654c19992de2fab588892b51c5bc444e338a6a4cca3e20e5bc8b93f16f49c49c7b16f50dc112709f23e0fe5fb220d441c8d1915fc48c93aae1b4408912260443983a24c1a81c9120a4a304fb222061c4a32263dc398bb67450cb91572cc16f48d915846442e4639c65fcafa2223e3229d8bb16669c91a3620649c5c5432de2cc8d93f0719b610e4f85c8ea20c5991b47c2ec50cc714349c28d111ee5845991b22695b5aa08959032a63bc6588da762448b9d208d13e30d4916e59c898cb2ae46cb08b317254cbc9692e238474a6e09736c57cf718e32c8189b15f1ee9383a8c738c32c53d2716e5247188122244d1714b22647c5d8bf07338c8d9611d2324819de1261de469031922053b4c406b4bb1a48f0be1c44d8cb15f29c1d1262e459823c690e231c3d87f11a16e448b916624c571060b31a43d8e719224c468871120a85cb3a1661d45d8711260f4410b328c1b60389313624e5b8b318e368d68389b6136598e720529)
(k 9 25 0xc30590e72448f66c2e26da9e2be6493f0a347c13c7f04f5bc758518e707b4ec1466d9c61b69c8c950c30cd309b2fc29c21cbf1d62e4b097105b18c2047f1a60c6a185c8e2262658a08b924420d1127c34c21ca30db26c478e60d31364085112238c27cdb27e39c28c7f24c1ce4f91f2dc1063987392234cb313b0a721c4f9273bc23e51823ca32362dc2dd1f0b20c48907b94eb784797606228a4e30c658731c24dc5d93f2962a646cdb0a344c2052350c34c5b9d614e23c498d213e1466da724c429ca18e1444102938bb0f624c758590b61463f87116e5c8ef06d17241c1b4571922044b9312de1ec2e4930e13ac1b4d308f27a658478c327a6d85ca560a629ce3051a7a6392227a2c2a08e70b21045c9492624a4204e116e5982c88a3a8444b90931110c4b707b92644cb30ef0ce1365da0617648c5ba8e0a492648cb347c26c7492217625ce712320e0b34a51f1865248185babe2047385c98e34c318b8831abe5f84a5132ec2cce107518e2e4db0b30b31148727c47c4ac6d96e9d850d1f0db39c46c71a061533240c9d61b64989898e10e0486397e26c478189020c71362cc6d1c223ca98971b651c4080a0932041886a04909b204c72faa484f8db4440ea8f9232563dc339290fe49c3dc812921ee7087197e30c6385f13623c4d06d05983617c731365248888f1223844385211e0ce4181914310426c6b035144598bf3bc2522091117e1244528c8d018c8724e34c708bb13e5389b1d63bc388c72622e4206538d326232438863836996408469763bcf70bb44c24c0364688727c5c9390313dc1269e90227a5394909b3a4b309b13e2e2539892224e43897e13e26c449272222ec3896e0712e4599b61a629c708830b249caf90711e13c898bf11226c748b914b27c5b84781a4b824c649030b629c6d0912cc388520812e4188490b621c27c3a8821fc2e49708d2ec0881d08e1a42c87111517)))
(br 184
(k 9 33 0x5991f16b60ca994707a5d447cc317b44c4dc4e9c21c24ac7496107a5253f0b34cc36d1b11123ea18a783689e2fcb39ce332878948e6524be89310e598a70e230c488ad1121c26d84e86d9122b8bf2c214f2cd372362221cea19022fa1669bada14326e8e9492564a50f0889b62cca391b26e4da9612912629cb74ec1cea591b1ee48cb691711d384af9960812cc0e88b88a2b46181522214630c274eb27c2cc3d11143c292b797d25213a5191b02a694db09a0e72741f4eb07d36c5918e0c82b847cb31cc9d84094e13e568a30f736c4791b1222928788798e2921e93334c06da224e87115a34c8d87a234988c711e13a2f655c8fa965a428cb716945c47d3318e0b74cd3b1cc489413bcea8ab94916e54c958d327e46c778ad0f718e102518e723a23acc97d1363acb092911f1313dc4ad131922767797f17f53557129136658758ab9ce888739530ef36d691a61de8d8e629287b2605d3bc6987b0c624c6184093e26c2cc4d8bf2740c4b70ef2b41029991f0b65bca59ee05d2050f07794e2b5110e729e30c958e115a5845d4f707f32c698c4a9612b205111d4146408b30813a4b085993a4444d82908a4c40bcb715a468738989024cc879170714742b96111226c56840a2223c2c9220ef46c2988917e4ac4d96126e23a7b989196384af975694970bea6248ca192b2c22628d82fce74745184f9d65e44c4f711b5042750f1171de948948e713e134618779375048e92b13b34c758ea996998959311311656f09d12b4fc4dd330ba1d44795317d5cc274ad524bb0999694c4748bd8d348c9f95f1c22223a4d99892beba8a4a862464fd2b1de1414dc7253144c2fd1f077a62cc84d91728248c3a5332c21d244575296a986554333a534638b3936392779332c254c7093a14b54c8f98922e384958b0a7e50caf97569439c8f8ef0da45d1b11b47503)
(br 164
(br 78
(k 8 21 0xbb48c8789f26641c6393b1de0ef56d2b2de15750c1a56f45c36c5d90f57c4ace10709766587b8e911148ce70f71d228c918989332465db1a0751de38438d4b2766647329a57d1f1310ef45c498e728247c2048d11f38445c989d24b88f88f9333847393b17e18ca1899a2e2464ad1115f26c47d7f074b329f84da622764c4ef40c52c98888a6e2a6999471172ec1054d1463a569043ada29cb38a3aae52ca997d08194eac89da82326af852cbcb924c4af93b322276a09d52fabf86d8890d22e45689f2cea68ac8db27657c958b788e838438db3845ec519ee18e4c4e90e320641c4b92317220e5d8a70c72fca586d9d228e778cb14d45c3a4e766527)
(br 54
(k 7 19 0x32cc722e7192327e57d03087224ac8f710354c2054b12711a9b8bf0a195f40c93040a861fc4d8d31de45c7306728625610e40a062068b88ea961cc9f0a31362064f9172fa5c84dc6388d13e40a2214e27c75853a2e32c45c4396619688ade2fa9c829c811462247d)
(k 9 27 0x4dca989b8893dc519312561467189b1d21c623c40c4b89b2fe41c9b9390825f88b9ee44427d591d254c38c81946468398e309f2245907192b28c5989f09f1ccdb14311241c2249b14e1647d11113e1644497218627c348bf1d25644d8db26223e41ca18e926e4c4818a32822628887187d1363a52b1112e48d3bc57c6b481a764dc998aba465fc48d4d15312b26c4dca71232564f8ba17e2ce36c5d2ae4ac7b8e145c45c919d2408938174c741ca6875664c58b3afa18e958732723321a4a0a6e54c31cf70c70ea40c2494d2822c912146778519662826d87d0bf2e41f51108f1442be505630db13e2d84fa6e286599170e321c724091120db2f23bd7d1a40e36b5690e60ba229c526e644bc9393842821c26d8b197e4dd071722cd991411171a4f72341c2cc9d234e1869b98b0fe5f44b93f0a34cc2be8394326ea98bf9760fe5c8bea620fe7389b91f2cc7784ba1e2fa29a2ea2e17221c4d82e94e718474731767485e41b62e9c65195f11e2763e8d894d33e50cc9aa608928d8b26e0e128cbf13b2e4664a722e11a29ce91795f45f4f749c81754384918e72720a340d2709f174288638d21fcb78518833bc47d591030a347ccc856a464e48d0d38a321d2b08124c29699937276144a08819465649596624636c4489f08d4dc2985d2fc21c5f8ef26c48c9b92b0e149cc896f2725387384da0e20677893a56be8408ef2723a45f89b0a2234b905187520414e28c8121c9c8518bf11e164348e12de40c9c86b1260a4db1368886d8349ee4dca58e91ad2fca695909f0e12b48945c504709592964444388f91a5bc9b85197226c2c9391664ac29d171f45341265188d17e8f8778bf2b406d170b30a441c9b15327c5388fa8e3a44ec3bd1714e30d3706d8ef45ca093b4ac27c8b8a7444234b925d75)))
(br 204
(k 9 25 0x234db17e23c2e49f0891a48b8a70a21c45985c8fa0e25849d09f13a7788f92214627cd30b326c09e38d0711b28c1de73a723a48b89b49c23a4f8730c729c5999649ca319621c9b86907a1cca591327e27459859a2e12e5d838c8729c45cbf17522e43c9f10f2267488f89317e28e4fd7913a26cc494109f1c44f56109f2ec74a0e07331c3f8b90a221c9b94127e2fc8b89d14e2cce708f1721c44d86913e5e4a796b17e3a4709613bc28c5f88931226683889ac25a4bc89197229a3bc73a6229c2c29894d6540ba9894d45c29ce908d12657c4d85d4f427c268a71a4504af94d274584e140c8115a18e36c8d8a71c24f49c953172139384b313a2dca394113f1b62fc958a0a4e2e4a5931246654a395327a46c89a3e13a7488d9de0ef2ea24c9196d2be36c4f8e11961c275a3e3a54d0438e119245c44c9f0d624c5f95a2043e8a093a1c2748db40c13e3f89714e1b438d171de5045d856972324598db12614e5b8810a71f447c8993a10e7545b86d1265653d39c59)
(br 86
(k 0 0 0x0)
(br 64
(k 9 26 0xc713128224e9496927a30c30ce122239c9d8ba09f12731c34c7791f24e8185129ca09111b41b44f91e13e3a84491a2623244385924440c2249f27639c9709f18e11281aa61761b49487536c09746ce4a6221ce893b24e6d89b14e23c5f84498e25227c8f92e43db105fb628e82d226a62d48958975841a64fa961ce5d89892323a4ec5052740c20eb09293840fa94a221862348e8bb1c24ace911f19644c36d3b5e44a4618e71d221c1f9412c240c3a8e13bc26c8889314e3bc618910bb0ea30c3889b12629c4d08938443a7a5187786d85387a54d1f0ef2fc8e8949ee2768789f8cb2ec47d0308f9ee31c87a4618e38cb49292627396607394b2ce94ae62fc655031290f750ca590327e48ccb0a746c50cdb09b14e888a1a0e0ba1eed2a3a08769411a598a74a48e84da225f4c4a7a11223e4f8afa0613e98827d0326c3065f9964446d0a727a47cb68ef2be39c4f5892265bc6252735a48cbc9115d41ce4385399244c988711b62d2498539a623488a762ea1a63a82e93e224afa9a11e0128785b04d32c57c7312740c5fd9d1031ce4f8b08afa065f84b8a18e6312958a71661868193117e8f843c4989a1263e81144419c3e8e710313ea19072362fcb08f73bca370430c51831966146638510fa24c2ec5f17e38c6b5030a34eca6846a2e22624c518ea1062cc7788f17e26c1f51107e27c11c4f8ea45c13639c468bf7240904fb92a69b62be4ec539d25c82826db5a4c44d85da4e2829f8ef1ad40c2ed5f0bb1443a8449c212936c25d312be49c7b8c710e9d86b48193e1ec718c327e39ca70398bb4a49d94615f262c49c134a4ecc688d1123844a56909b1c23984ed313bc6250316d6a4bcbaa12e31c53aa645c13e988a32f229cafa225349d)
(k 8 24 0x9f2246189b0c319227c36c8d1a618e4986d8c72dc11c690452fc31c649532965389e17224c658a716327c388c90b62fc13c4545c65429c5ca4e60c8b93b12638d3f0a70e713c229130f636c5f89f0fe34c2d87116e47c444a33bc4ec4887790e3dc8f8cb18e1d4948b90e25981444f1923e82dcdb17238c778e71ee4e84f8a985bd4127488ad641c2dc4e9ce16e9f84e9de13a748710fa17e1f49319632648c9f94322e4e48908329c2244d0b334c27c9b23a3989129c888e720e324288872724ac9994309f47427ca3053a7a3ac999392fa5e53f11747c7794113313123a4d91b23e4fd830a312211d5f0891c65f85c8fa2be3bc8b93a28624c4e8d31272365195f4ed03))))))))
(br 174
(br 81
(k 8 20 0x6da6238c2f89f2821c49592d0719b61667387118d3dc9c81251b3ac3dccb47c2cc73a261ee21c8d8e334c7084585f1960d4388ad0d62849191311e9388f89325c3dca708f84686a6d8e327223c5092d2be48c6494141c11e8f82693e0c44b8479ce4ec5091114e5fc5854f0632c296873a62818958bfa0e2228f8839ee34d4912309a38d431868f9310f724c318919c225c23c38d1f41c3852d1a60c350c48c9346c29e50d0323641c69a4e252134a191b5fc504cb06da9e38c568890a620ca08b7196738a18b724e3844b8d325641c9f31c2849896b2be30c5f450a2658456c7b92d25636d2915f54c2458528222269819a720b628416d3911a54d1f1111114f47082da825c49c92b29641cb0a860e62a65852d2521c49891f20c29c4c8711224b8a0a3611a122438c30e7504a48f71c21725b831144ef)
(k 9 25 0x17b0e30e31d6949432fe40dc11c249c9b89ea8e27257c989071c69f89491252440c384c716e2eca493f17b2cd3b11b2721ec4f9431031c62ec69a2277856897504c687789fa0650c958618fe48c8d83f9761c239ceb1121c2638758892dc40c7593e0ef14e9e92734e6988ba5220c8f9952fa5c57318e5049694926e51c9592334e718a58cb2525045d8b741c3bc75889644c688f8e31de222d396f1a751cb087799146c3ac7394948c47d370ef1614fc49d6f23683861863a064488d9ad222384a392b20ec6831cef22e49c27d072562252959c870a101253c5d93b10e5a427c4144434d6109755cb88e14a48d9270e71a644844a8618620e39c891de32c598bb4b435a449532fa4445d97131a8188189f24649c32d2b23e2e459a822be2ec4f8c319650c50d270e13bd3f1372c238c569231ce30c6595f24e46c39d034c425a618b712e32c568930bb2057344c0b681a864a44498e2a65b8a113e166538819c2252359472be3bc9d927059aae246a1881276898598224732b42b88f08d1b43588708d2dc524a134c2b4b695f1722dc9d88314e14e4489d286284385490d4aae39c3f89218ceb12e16e8385b89f1de25c3ace72ec45c939967b82222746d2e43481d0b714427c20c9d10418c8109905427d4904fa3e41c8d9232062340a94930c1883acb910626827cb196e448468ef2442dc7108f13e39c4193d0fe5d84c88d13e498cd86334c22e5b92e2c223e46cafb12644a989f10748c3f97d2620c69d83f8e08eb2dc778b09a694827c690c634c2b8731c6244438111720651107f1a6a4849c7f0b64b858c8f06a25c4993213227c228625084b56124616e989771773bc50ccca3e22e8d84a54f27e48c4f9492ea4ad110f71ce25a4c91f5c42569e9491ee1268d92e24639c8faa622e2728d9292464ac8f8eb1269d88b93f25a2ec9592323e719662be50c49c9f32cdb))
(br 54
(br 129
(k 8 20 0x18c5c91f18605e53858dad1069393713a1267b8319921a64f8648c33bc36c45d4352c7049893d30a2e4324992c624c69a2606b30c4c9131b632c1dee093e504810a72824ac98ae208f192578a11a64687b8c71de34c958e35242e41eca72c250c7b84198e36c758578a738c14e779025c4698cb1264387389907b16c438392e2172af8c9196292478778a21dea58438c920c20c2889f1124086d88f10e144648836142348fa46518698969de31a8d9391963dc4f93123e24c2392b24630cb3)
(br 147
(k 7 22 0xd336c5b8e3132244958631964487f19228c2883483123432cbc8a3262418419022222442c8db10277828c8f3321048893a15e8b8698619c613a38cef1ee28ca719907f02f2bcdb14e30c468c928436c618a712d20c615110f62722246b08916eb984e9ee28c30a6d8c313e3dca11ad234b906588328c2e49f1320f4508e7157256a58f70e345d49)
(br 165
(k 8 30 0x6d9ce51c9186d87f38c9b8891d654c8791310632c584ab8cb2e27b84490e16e8382788f96e5785b98f29c29d671770b736c9190f4ac2dc538f71ce32c1185745cad824441966124448870f455c8b895a8648c8895326e1ee8387598632c9f0b30a136d9915325641c8b11b1c65849b8f72a6444d30d30fe41c7b87393ea48a18731722644390707327c1fca320438cd893326e5f4988b9ac254c9f90f12d4ec8391b1852268b9911612565f4c499126e41d5905d444444615175d427c8ba922c2cc9de2c247ce08e0a5246c658e32461723bd9926244539)
(k 9 28 0x1574b4ef18e2249593f2625048e9110a32444988d33248c8d8888a232c2dc8d9573ac57c2527795e24c4a4f72e64f49b8e71961124a51f1722ce112cc95313b39c5657327e252998cb7044a52d262132c482cc9909123457c9f17224c5384c9c632d1708f48c88a7227e39c28d530b336d710f72be30a7791b0b3504919310ef0cc9d0ef13928caca920c7104478871c61342c8cb14e11a5c8fe141252638db26632c3195321e4dc6b5232364fc888a495316632c758db24651c1cd1b26e43c11a3994928e27c879a74ac9f88e8eb565930a35c41d632d9321e51c918bf91a7b873a261d136c4f92911232cb991145c2644f8ef246238918f70598d25e59128235aba8a0b122e45849926e444e0b6e2922e42c8cb11e29c7f50c29c4f8e72be48c6d85103a24c449021ee4ac898eb2f630c4b4ef2d246cd309913e124598c714e2e4208899222244b4b704c96e1de16d390fe32c288931062c64484c9a66d83fae20a74e4870d32044e82cc44ca113cb891a09ea48778a396e2cc4089d14e34c659ee0ba224b493f28e6148989f2ea5c43bcf71292c66ccbb96b32a31c7b8e320e4cca992b2464748897113a6d865902525430891292ee6d89f1860fe8e86d91a1dee08248cb4444454114f54c4ac8faf648c39c8b96b2a648c839372566d4758931965cc55cb344c4f5310911744c4779ee11a46d7111b18644d430ef23e50c9b9131ee698598db10e20c4985d0b334c449021a650d491cd6f))))
(br 164
(k 9 23 0x2664ec9b923262234e31474ac5f4ad12b04a7b94102891e5184ac25384222439311b64ac55d271c952c45d8515f1ceb59730cb3dc36cc18f71464cca398d22e4accc9de22e5bc5d8959951c260c2b87f0a627cdb1272e651cf7282a186d93124657cab881ace25c3dd2704f9de18cab941102124a35349d0e11022845d03ac5d98336c4aca31ee31c5386d8cb52c9d1174e448c2797d27229c8e86da4e3bc8b9c624e9ba0e1de2762f69593328e2565eca0b924e8caad6326708d318d124cc84ea9a392c297314320e4452723aac87b8db2241c23bc938d336c1b6719271a655d6712b286b789196f52c29a2bc874dc36c36ce330652c9596b14ea98a9b2231a3bcb9093b824acb891d2a664559272968b78438eb02127e7187b9273bc4c5730ef0cb38c3f8e128c204538a32fe2ed071c90866c4cca562e21c69190752c9d1532964cce48cca4eac8408ba2249c91d5b43dc718d30e0a6645cef1271de568438fe6143dd73088b82958b98d332c49d570ad41c3826d8c625648ca991724ea5836c4cb82144c19170995643f87ba824e4a58a5ae2614c8a8609f2f6698634871ee7792d266112ac8eb13215e4acdb0f750c1d0e709725a4ac2e43da4e5044f8c33bc49c6327634c758b892b3dc47d230ef41ca336d2328c7b89f31621c9c92d2de35a8b97728e1c6b8844a6e1b6c684082210748c7bafa564a082d8872962cd9116b246cc9c21c61ee8f96f27225c9588f9de18e1c66da2e0929b8718832f24dd270208ac8920485121c49c6b06b0f64788b9693525c4959271c2445470ad664264b923575)
(br 184
(k 8 20 0x1c44c8ad3525a4449790b258450c4cc1128eafe2691116154c46844b821024444888d52c22250c4d28cac88f8a58974acaf91710344c40cef2a65344756f0b7444708625a5750a18810be444438c30e6a59691d631c5187f11a9485849129a754568811d65a426a620821f45688a25c591de1ac4c85110e5643bd2914630c0648d1c2244b08f70e25044093a23c498cb11248ca195f18655c5ba2616e8f85b9ce12623c4f9b62bc8785388925621eb08e31c22bc5b9461de63836ce318e2645388915e4ad6f0488a30bb43c638e7204578b721d2d)
(br 30
(k 8 31 0x21ca714349c2c224ea7aea41c9f04725c2cc990c31663189d013a36ca1094c891d102c2850a22504289310221241c87111129659ca09722284884394e264509a60ba93e4087d27a264758d39ce17c204930812744f4d32e62bc4b4b70e088a264699c641c50a2608732252c2f87328244c0b34b440927022228a1275850a629c6189127a5d44c83a3844a42cc43c899270a747c5d92b4b44f495a3a25a9891b12d41c81071284a081509316e21c6913b0a11dea5822a26129284db0b34f4c89311a65041c96d0a73844c9c613ec296916e17c2888a0d4064c310e1028e99524e102388e1282054268659222649893d0749cb5a0a716e04839132188618a71a64483bc4fa521442494107234cc8871062475590810a749c778990ef58436d1b1c22dcac88713a282349396640894b4a71742085d49f0d324cac98d0822243d88716e2bc4e8ac9424e4f7)
(br 194
(k 9 24 0xe20c43e8e324e4cca586d8f64ac458390829485118e5042846d8510926a4c89611c641c65850a560e4ab93a021cef13a3ac3185b1c6508731161441ca52504268129265c856a3a06da3a624779791335042e527179445751753841cd8d0b921c5d9021422750308789f14e5d8518af14e26495a4e52c0e293a0e3ac24e6248139c54c49c45176352708c62c20bb5850f12731cbc97334c4ac38ca129649cb70a12962a629caf9172045e4e70af6a454cb09775bc54c134814ec27c6c4871324ed2705dac252c51927384ef08118e14e265272d25bc204d30db384578b747423c36c4391711239c5846318e4088b96e398838915840e8eb18e2649f11238c938e70822dc538a127a102bc86206d902778d31323845b92b4441deb0a06312c8a5a29632c49d2b2ae296a69790874441c259b26222b7895a8224eea81cd632ae5a4ac8e721e1fcb391717549cc706b3329f8458758b319631c27c5b5d4388889a639d0313d31223a4480fd27284b788136c5d85b93a1335058d19913a444398891a65045058d46c38c204bb1b65e4498b308b40c5081f95e22636c9d0c716e3985a4815bc274c4b2211136c448458c6222c588723a34c6b0e32f254c93a9632270a5a2c82ca7ac48b71324cccc9370623845088913d5e4b7808b2220eac8564595047789111d5841649d11324e2291b05092b114a08714a497)
(k 8 32 0x14d3129e9231610e23841a44ac9eae627cc88568b95042b5131649c8c722632c34ceb20e55c590695e4b49431c2234b0871092174209121121084f54d14d14129a618a705991ed68b793e2569187d204382409b62ae5a517272282c889a2065088b941565752360b4881ac2cc8c1a8621c47d3b16e26470859b222d2585c11172bd750891a4097584499733821fd7512243c7391f0d2754448413222ec57840a822dc3127e56450a3a04ac5d4e34e49b88114d2e45d82599646c4b9952262c9472c25a5992762858d25218d5353104faf288845020698a9acc9912b221c4c8db2c241c5184102a4a49d0c908e52c818cb22618e8396f0e11793bc6995338c2e5d13520e32ec778c92964fd610ef4c43244189488e31c4e88188328c34d1304f1765bc3385f12234c399b62e42e45d8b61ce5985189f08335e4fc9995f50c45c470e353428d070a7324ef7052d))))))))
(br 115
(br 158
(k 8 25 0x7049096620c538cb25a49c4788b9c61c429657d1f1c629c9b90325a0b33bd1711249c2654d17a50d3915d142614538bd1329d8af9273a20e4a188f96622c778ab192624898b92b432445da1312408a494d2228588f8aea4e25ea48b32224b490a822824792f11a2dc4c95f1429393b12f5e48593712744cb3893ad22ce524a9a7223e4e51112718e818889b6106654a094925e47d2d12732428ca185099240c538ab1432249b9574856316f1960e350d890a168442d1138222250d1f121116a088fb3238283893a7210297a3a27250c6652722655c31d1120e42c818909575f42de47c559372fa90983222a98e09432262de9091f0aa17ce30c72e470430d6f1d62e52f11f24e2e44ca5a17a1d6cc9bd50547)
(br 182
(k 7 18 0x41c449432e638c9baba6b4574b399120654c5593920e4445ca826542fe24a9a284a1a9a3ac9997330a23e4bdb112742ca799b13748c48d07147246c688f8978c751d111732964bc919ad4e54913716638c389692de36ccc9a91425e4c8a260b196f535332a65acab98910217a324bf989322a084fa22192918a0aba4dc97a420892051d)
(k 9 31 0x29226e28ed48e31064e4205a1132694da94107244893a9e2dc389113bcb49d1034b828f9b1342624a087bac6519392464dc438f717a5ecc68e35c45044c97111f26e3dda90a62cc9f1491fc27d2109f28e52ca98bd50caf8b70e26d54d0b741c1a4b889f20e4bc6d8113a253c9098917a6d44cb2214f5249b8e33121c45b87f2844680ef1b4e320e968c8b6a45cd48972226649b881244648d894103a6541c9a519262450d2f3a268447c9395f7044bd1714922e025a936a52cad17913e244a58b322e3bccc9412e22f4b789728e2b51314124644cc48c92964e48895f16eb9850c8fa5a48cad94f2ae28e8899938a28653ca39112a64bc8b86451f22e4bc892463ac45d0717a40c7ba721c6898a10a3a9e444e28bd2d655c979411432252116711351cadb521274e4979472b420ebc91366c3425051f38a41ccd9a910252c899215cc0cea092d206204e2943121654d49475fc1de9c8c4a8e2b54d1a14dc28e485c125e2869384dca59b32eee0afe1c6469c90815e44bcef2fa66cb99390a228e888778a6a4ed48bea9e2fec8849d992464dcb98511264b4bd9912866f5410eb41d4915b071a86448aba9e44450c8d15ab8883992ae8664db22e49cb995f2b64bc5c8972425a51d14d071a5ab19371435a45353b1ad5245bd33090a9e648226938b91de1f4598bd276bfa8229a4ccb4941292b988897f41c524ae8812c6324b49172b44dca08a0a428e847414f28d8b47cb79492249b82928fa9a55c56aa61a54b4da95f16e2b45e88144c27dc104dc96912a6b5225a47d910fe2664b48e8812422dc7112d2066949b94f15a1fca5ad24444b4a48ad222474415c585)))
(br 137
(k 9 25 0x40ada32c2ce4cd6116e55c579de29a71841ce361459cf7081a6e2daa98e336a8f857a461031de189852ae4444acbd2fa62d27504208acb826a4508a696914d50429ea9a864ec4ed5d25651c30caba6e15e5051113745c50c778af5844dcb7484534b09722ba484b79170ad22e9d90724e4cc978b92d2445910a6a8e50cb48c920e584979231214dd790a12e24c8ab49cb492f29647cab86da6622c498c312f28c27cb90ef54c45d370ef0ef4ac9b89ba4e5b88892732c47c5b9d62c220c5c9532563ac6d8c32ce8185b87320650c93a0e0ef284839c61de2dc7599216117c2ad971264bc6188f17232c938db1c6578b3877ac63ac30d0724238c598a19b632457af29682428f98b51c38d3b0891c65357908d50c508e11021465e877ac61ee8592f091206284979a624c1925094b10617a778b92dc324568af32c34c7792e1c63bc6251f1424c88192712e24c398b9156244bd8eb25a4cc6988119641c779b619222e569531d636c3bcb723e4dc658909413127b8b92cc11e2b4ef2fe2f4bd8b912628cb48a11572cc1e8970ad54c65877a0636c1fcb730c1fc7786996638c818cb24e21c7b9074ad3d)
(br 181
(br 71
(k 8 21 0x40c21cc710338428c9d87b3bc21d430c742c2bc470779464f840c8598e9189e8ef34c4b88596e638af3165f45c8ab266634a994f2ae324b78b715f08e2ad033ac42c574ef4dc10e9b8ef2862468f84391f3ac5190304b4ec2dc8911f53c4dd0b19629e265273dc13d5ccc39233dc21c9e9d64b431ce30871f445a2e10e24e55a0e2d218663831cc32bc5b8ae90338c45856a1625c2accb26e34c4c8819ee3246b1430e21fc238b71ee3bc17aaf8ab2925bcbe95325a9c90b09c922888d30c720c3dc77ac62c64b8a793e41cdb)
(br 49
(k 7 15 0x1ee638a1a2e48424ea19393bc2868b9212cc41d2309342c4845083d296718568a110238c2bc9940c3bc698c718642c3f8b31ee4b88b92120e4f8b78ef29e4852b0b909ea0e2467b98e1663991d0ef48434d2b0972052f0e31de4ac4b907149256559b61de42c3f8af18625c6990306727a6389594b50c399231d632ca3)
(br 5
(k 9 27 0x14f0ef28459855a2e1727582aca13dc142838d61563987d0c356c91ab245c9f15e818350e60892e44ba1628436d070fa0bea788e86b3dc3dc5315a4ec1c2c59d648c53c7796626652caf9231d6b7a3e25a15681840a164cc4e4c30fa2cc5b95b24645c28ceb0e64185e8998bea4e6d91712e1b64088b9664b49190b0b340c2f44588129e45c734ac3bd670730ef0fe444ab34c10361c579725bcaf9170e648c2bceb2961de6988750c49c7b99612e1a64f8f709f15c4c87795e2dc47cab0ab0b32bceb12112e3e8698be1568382e90b20ebc83acb32e42dc618af20e35a6e13e53c2e50709f32c27ca312f12f4acad0a688e3249b94333245d5f0b90cb27d8f042d374bc4bd2b2cc3dc24d071964456f0590d62dc558471032ccef0ef2663dc8187d22e1ee6590724636caf15d0758c359c444ef2929c9210bd45c30ca329e13e3bd2b13948c1329c94f2d220cdb0ab32c1cc4dcb342c58c8ea0e26e3bc970ab15e2c683a4e08d2becc9a71262bcb985698614c664b30976d4475530e148c53c9f1852924c82f9b61274756909f15626451a5a81a3e6388e89e87310255ca995d13d25c9989c9b612681a3e12e18e438ef42c1664b4c726e9588fa4623e2dc5794314248d210c716611a5b89920e284778ab1a640d170a11321de4b8db15e48c838fe29a4e4658eb25a40c234af2861cca30ac98520e524b895d2c654d1f31e4b4a78eb14340c8592352ce3)
(k 9 22 0x2bcc74850306b38c1ad0b2561862ac959271de56871a0e06b31ca18674f43bca114b2e427a779661033848592b1de2e4508991669785c9071c647c5091a1260ce55859a167b8598708ba234eb0b32f2156358a115a5a41f54f0ef45c284831c66982ccf720e1ee558eb17218e718509de5b847c8582f34e5f47b98e0af2245c8ad1022f4509113bc34c81a963ac1ec558b715e24ce303f126959460121a45082c95e2442e89e8da2e25b83124e27a5e9210940b72a68fb761f4d396f0b715e718dd90602d1724485b9c62f44082f50c47455a0e02f1b42c94220e4849391d5f43bc8f94313e5987785793b16e3dc938a10e66345996f1495c49c8599028f88ea0e2989785ba3e3bc11c9f0ab57c524b94acdb06708f8ce779171173ac1f454c533dc166a588e1ac2cc778c32065789e8b71533bd8711f57c42c8b8ef2069592304134c34c971062922925ca0e0b347c6185ca4e474958698e648c8b9210b33ac83a6e1ee6583f89ea9e4448e90725a2bc918398b79b624c8b8cb1863ac2dc7795e40c83a3e71891895a8644450d5f16e25aa392f14334c51d271494e42b4579393ac2cca69ee0af4b4cb09f1ee9b881890a16bc896a0e30a8e8a49793bc2bc518939922f449897a721261e84709325c2bc56a2e14620cdb1692dd3d31c4d))))
(br 71
(br 158
(k 8 22 0x1d624d394e4f745c5b8c32be2862b4870f710e4dd5b0872ac4585ea1624e25d3b0811225185e90b102385211421c63bc578c31963acb793920e49c518408e25e450992097a064cca1977276d09952a64852d12f12124e9d8caa16242be8be9ee216998b726e2769684b92f54c4ed0758c2a6818f70be95a85885abe29a698639d641c4e4ef1214b441c9c89ca063bc4ba5e14264877932358858b79633bc4b8ab1d64b4819071963dc498b7192a088b9331222844b93b2166d86d84ca0614c7193b2661d68f8aea161d6838a116f4844ba22709c2a18510ce1329680db262dc5ecd31b6206448afaba0a117219d892ee56c9d8ab2faa78a19ee312a08b997d17a9c9370db41c3dd6111f14d36d2f071a2eb7828ce326e4bc83869a3e4b8718e12162845b8d344547)
(k 9 26 0x11f12340cad14149c4bd631674444885e840cc30c728669a926954710713719c9713325e6d828256afe206b1a4217f1dea092726636c839475bc484504a31b6244e30a491151c6d921122ac8c902c90311238c93b32332d69494e435e839410e34e4d090b12e56477ac20eb14748d49122644bc8ad10c5057f2b22445595328e5c51f0c749c2727b8a626e658c897155c5047bb0a22e42c489411262845b8c3196b085cd1f53c42d110871ee30d070269491562e51f14241c88883a9e5846494604394693893a1645c919c6276096818e31a613275828d1f42c38d112c241c6b10713e3ac718ef1ee42cbf97112e20ebe9b614f58c2b457d6347ca396124607f34c758ef15655d37081ac247d711371de64a42ae810d2107594147cadada15a7198d0e2142d491717251d37156206618778961fc484d310315ab4899966216ad8cb1b61ee75885ac625eb988f8aca4e264e300d95a1de718cb1b68ba9224464885921142694c497b2be2bc8b8e316e2e44856d24e3254f1031d63bcaf88fade42c47cf71534dc38d171b615a5bcb19270ad3bd2f127282aea8615747ca187f22e2e451d5d24e6d523091b825ccd287116e744a7941312684d49b54e42726990b2d26c4ab8b715f24693943192bc8758e315e2dc938509de40c4dd174454d08713e2bc398a114318c38c439a62dc88811d371c68588595610e5c8a186390e4ec8b93325e2e4445373bcc5897897a3ea9842c531c645c779b622e3bd0705ca3e11631c57ad212c6d85bae629c2249920e20e888d629e10e638859c62e4838ab11645cc58992a69382acef0c71de8592f13e23ea78c918b1c63bd0728c2bc9184ca161c68b93324e4bc83ade1921969b9235852d))
(br 49
(k 9 20 0x57c8594e25c2ac7f1b628c32c718c317a1fc518db2bc42cb30c720626e698ab1d632c4f50b3dc34c558a31962cd230db0a72041fcab1723ac618e34ac3dc9b9032864f84f85f5e43ac5ccf72dc36c36d230db45c1ad2b0a132c6184f83f9022bd1d0c75e450cf741c2822dea4a222ccb39610db45c59d3d0af50c1328ba66292a684cd173dc28c6396f08d2bc30c9f16e25e4b84f87a908819172564dc999434e42969682590b40d793bc1722ad271ee1cc4b5431d624e85883a462063bc7b9420e63bc6da2e1164ecb38eb1b651c8b90b31c1b6a186d9de4ac9190b38c14e9189716e27cb4883a5e4eca59591d642d7911704594e2844989f16e20c919171d6a18a1ada2867b86392b4bc3bcab4843bc4acae93915e2f4f71c632c50c5b8af18e75895a465e4b36b442c284938ef4849f4bc91890a3a9b855892e08e0902166a68a49032e42cc838972de888918ef53c3bc5798e0a17042cd3738c4447044753d1c14bc9092d284b89410fa5b52b1172469c8b7881a7642c49d2f12f2cc7589ba4631271871a422bab0af223a34c41ceb2c231c8186da460d6618b30a71de8589b86d9568b89b8eb18e908839c6c589590b18e18e938a6a4232c53c41cc758442ceb10738c31d230a71c68bace2be2dc6185c9b60be65865afe2de7188b8f70fea785c8c727c38d2b50d97)
(k 9 25 0x42c9f0fe9b90709f2dc1024f9de26e7b853896216498499b61de2926d8b32461b68e9270958d613c6da06126284568db4ecb90d320642c3f8599022441acb908136c484eb15c4442cd1f2562dcb88bd0ef48493946116244658a70962de6187d14636c3dc9325c1cc8b8cc9492e440d1d2bc5e47b98527a36c285111275f42cd1724620c42ccb14726e759215344ec7790b09ba565b9472c248c8b84994e71828c9d96f2fa664c8911524da9892e2614b4877ac22428e89d9ee23e49c48851a5a3bd4d0cda3e53448d075e423e5188e91a9c861a6e15e15c5387f28e28c3568f8c942c57cef14723a11c3588336c24c970972dd3d31c2ba57d2b12d15d484ef0ef49ca78cb12b3ac9c8b716135ebc83f9b112349d0714961436d1705743bce348491ac225cb485c4aea56a48a4af22bc5b896a0e4e4731a72a650d472ae2b4a59b1524b99d11795a4da8cb33641cd092b2e22d2c299917925aac86395f4e51f0b8a5a2dc41d615042e4a48cb12342c8f8eb20e49cf714712b3dc5c47f0a147c2c85056118542c818b0b6aab8afa5e2be45d210b749c31d6906d4e42cc8f8a131249da9475ad)))))))))))))))),
(br 112
(br 76
(br 105
(k 9 24 0xf70478cf1261faa6204358a315a12a9c8639d628443ce309549c3a50b07f19f0e32a456a6e24c478a327a07f1a4e924e27a5083990b27a3dc7492f1668fa920bf30a14c5997327a07e3998e3aca591524e8888f9511424649e8a992a8d91314913633c51902508690a3104568639d219423e508e638c558b712f11638c558c710250c5910f5c42ad1b07325431c38c8b21663c930e321e4dc918a325e3a4859522c224cac93d24e35c719234e52b15307343ca48ad2464f42cd1f09e52c938d70d6578bf88884d9d22fc35a1e2544dc71aa61c69d84f84f28427ceb0952bc38c498af136c785f8af2cc2fd2713b1c6464a594f16646ca499e4f427620c3f89338c7496315e8f80bc7f13e4b4a98571392cc31d6515547c2cd93040966c082590e2a6b189e9490732051114b25e3a815c692a4939ae16e47c24ce93dc4b45653744c2b29794523685a2e17331c6787517e42c5986b12b1cc5085f8f723247c518c72042bc5992b0b333c63a36236898599566d83c89592a2924d8812166448d885a223a4358358ae12f15c0fc9f2cca691311720c31c3f8af21c31c21caf49c4744f88f256508218172b445cb19262264f421d2729a47c585470b345c45d4933c4bc1d43f15a50c3589783f21c27d2712b24c564cf3dd03)
(br 103
(k 9 33 0xb0a5a5d4999272764dc5b91f20e644a986918513b22236a7a2b42c855c59a7ac49472461024f48f88f2062b49ba5e17e6142cc5fac2ac88d88230ab6888961302624ac91f28e8a848c9681123e1ac32887166369595144b440ca595311e38c8d9372261663a83128e244568b720eb096d2b21659910f17e165390c0b5a5b4c8a3a0b34b4d29152da594438d718a46c3288320e2b46b53d46412c4388115e1a4208d72744b42953d28a444ac92f272332b0a9a0d62fc7b87913a5acac95128a21c5196106246c1741888f13e1954d0312b446c9cada236c88a290210246c3c88f0f6544a794d0816a5111114dc25a6049b966444188792bd71034a725945953f09f27ea68438ae256a988191e11e1666d84f1ec4e45997e256c08f714b11f40d072462068e85983d91e2da9f98d23a5349b8c52ca9789c946a482b53d2961649784396636c174f708f1ee36d6714615a15a59a2623a1ec40c870fe22c0c4811221a46b06935c10e4984f25e2cc4109b8d25f85f94a1e4a9)
(br 99
(k 9 31 0x2545b90635c7b8bf31e4bc918b19b61b44ac314db1cc36c871a438d3708b8e31ae3bc692cc3ac718c60d25cc598f62362928fa160570a628e4fc8c8e916e27d1f2542c84a18a558329531524d84f8b712e17336c8315626c7f0e32041e407e4d8fe062758970ca0ae5582447587e5984d82a1664184d8b30f623e759071b63481886d9272163486512262a220438ae1fc3f18a084244590bf0fe3183682a2a6528830e41a40fc6d0621e44888303d8d21b4591022a52d09105d3146b91e1490743685908f3143dcb30620f6418791d43dc438791021a49d0750b225c1d82c98a38c6d94d25647438c9509f20c5582c8a50f2244570ab1ee3a4b312b1361fc9b92f1663bc4790e07b27c5248327426c748ef0a91de46cb18db20c3c88f1c6274628421d61de4d8db1474bc71a168188d8571773bc14c1ec349062cd1111f1de8e84a8db0f62947b8ef22e48c398871fc3bc8d9230f64d89e8db2fc164368422368782c843a3a1042e87904f12e4ed0f0d41cc4f4e31d62326da7e22e1ed5914d10e2cc7b8ef0bf474ac8474b34fc4b03bc831c69d88b1d64fc1e4c51b618a3d83992a08e4ed0f08da1e2cc3bc7f1224d859a560da4e89ea3aa981ec590ea19c8f1112564ec2389717e2cc99923122164a291525a38ca691942c930730730fe22d4d1ae46c1b43d09f40c8a855a6e1c65f8910bf1ec11c750d70ea22c7796617e3bc870ab49c07b4bc750fe43c718b712a21c8f127274af)
(k 8 29 0x13607f0ec4d91f36c55a3a49c41ac65b91b18525c9d92d0db1c64bd490954443c8348a12364d836c731c6b882e94602f3bc930b73ac4784a89f4dc2dc2e8db13e558718db40c2542543a86522c3c832628a28eb06d36c4f8a321c1d427c7311646c7188f1d659859869206514cc97114236c368a31267b8a91020e3524919131660d224e6da3e12e9d89b2c21c65248301f9c6458150ad1c628a4b92616e41c978e90c4524498312be3dc6b9472463a48392f22636c4d8fe0ad0d60c46912449c38c9320417ca30188571d622c24ac2104939911d228c3ca221264797e1d61ec21d171b6578548590fea689d))))
(br 84
(br 116
(k 8 27 0x5f81e449aa644cd31612a65e8b3047aa65d8499b60e695896698259b60c43f96d2ce56d0f2aa53c54d4907347c4ad3d22a1b6918b351426ca50399a60e635d5324423ca2a0e11f1ee4ac5691734d0307b97a27c3d81ec9f2762dc244b314e6984397e1763f90715a25d370b70bd36c4d8ad14e25654cbb14a2fc9b89116640cef0b2a1648cb986b9b61b4978a52ae45c9d8ad16640c8f87b12e1266994120e8d88f8911b61fc3685725420c498871de0fc6b8510d317624ca98af8964785f92e21e27c958d30f25241f8310a20da2090302a17c0e82507a4d84984d29c29a4988f1151ac8b9a908f0b44b85f3322e825a7608f34c6d96e1261742f8871ae1b49504a90e1744992212b1b4269666386d88185d12a638d70822f4ab)
(br 86
(k 8 31 0xf64b92922e10425939256484e32462447b845cd32060d64b84b14e20e8e9232262729592124c27c204898d2a18719de0d697821e34c8394117425d130824992f46c1744f94614e8583d87f0693dc3184f0e63bc858a309a5984f9d619e1ac878eb2423dc9c8a32162263dc7b28638cbb09326c29c8b0a10a12ec4f88b12e26c2085909a6b85242599e35c3182b20e08c4989b0e61348f06920c38c9511309312e7192b12a2424192f11e4fc838ef1ee35c758bb1165b85d86b8810e61749392321e2dc4b8a713e1ec9589197623c5199e42c7589521c216348eb282104958718eb21649c2c8870fe25c458a312aa484aa7623cbf)
(br 91
(k 8 24 0x9306a0f64b8c71564846b80744985f86d27228c1889a0d220ac617c0423693917e28c1caf20d22c83692e4848306b1422e8398d312612c298bb1564e4418a321c31c2783107e4849b9571ae21c2e8c893947c3f8439422ac5f92a0d317a33c518eb35221c96a722ac498bf22c1ee63a721fc7b93325e3ac838a12541491308236c284bd19e0d41b6509ae6a490a9a09547c5d8ab06a28c2e8930fe2f4968731441ec4a82e8e64bc1cc7f07f4dc9083510e53820c5f9c610e498ab1ae0e613c2694d272284d31162ec2591e2940bd2ec6b91323641c3d88b126126438eb23c1274e57925a2725e99120c10e4991f0422a61a8310732f49794e11624c4e4a71a40b42f97111e624ac92127a6446b94d0b24a85d55529a4843493d2b25f42c94517a2082986b8d323c7b8db1de0b48382e8ae1067192b28479)
(k 9 26 0xb990f1c627a4dc8f8ab25c43c4a88105d244c723a0a62368597a9788714c2c8630f61b421c9b0bd2aca48ba0bc5283526b97a3ac978d4a064b4a48ef28617a2c890ae25543512138c10e638cf1634bc3389f47c47cbf0ab18e4a91e10e1740bd61252484979550b22be0e82e86d18c4f9491c62fc4d0879362544585e86982699e2f44189f40c46cd716150c9190f0bd52446ceb0a538c3bd5917e4788da7610448c48a5a0553911b0859de5e8d70bd4bc5983d89ea5e2524752b2844bd3b040a9e4a52d081a727195514d1534b49093d2821348195521627d1310305d204a68d352421c4f4bd0e61b67791b0bb35c528e30791344f939206a184a4bd2fc4a9460639de38c8991e25c5091d08f33c958478ef2aa524899432ae21e5e89f0872ec7b85f28c29c4107a29428c950cf244930136638f247c45a361264b85099e2cc538bf1ae17c2fc679b62725849f09b0bd0bf33c8f02a0c426a5e21e0f64782913e20c9109b2ac2445194a108678e318e25433d391a426c21e4b83d93623e1fcbd1634ac26d1b09123c54d2314a10625caf93727e45c479332564f84da5e6391306d136558639de0ba07e5589333c13613e479371561b44091d256639d61b631c4f9131566b84d87911e35ca303507313b50d3d22e4ac4f93324649c6785ea2628cbf0cf12224c38d0f13d4ac33d1510619e1a8f723a14627c9591d36c4d8519ae3acaa87328421e4e44785f31ca392b23a26c488a114635c338ab25507))))
(br 80
(br 94
(k 8 22 0x11f0fe619863da5227a5d8879074dc3589b0762cc6990307b1768b83d8d725e104a392b29c20e408949862cc6994607f4a46b9ee0bb35c8987f1a630c6d86b12e40c9f8412563988393e15314e19c4389f0fe25c7312a41c3dd033a44ac10495aa641c19d151367784b9733121fc3397f1494dc6253d0b20ec5454d14d204624acaea03d20474ac2245450931d651ca78a991733a8792723e4ac3f8399a641c7b81fc7310e6d8698ef1263dc758870fe1d843892254b709716e24c2de4dd2f1ec12a8b92319c43c8592324e4bc8733a24eba89e8e920e0f2a28fe28a75824a2a20e5182444f5612a25d42e8832466b8a324e43c75a2226e21e5b8a324e6983fa0647c3a4889893bc54c35d1f21e4dc4a5071035849f8671dea6a361ee26c26e8892f42c4dd0314e24c2ece91462dc35d1311b4fc8f90710f20e12c3593b0e66748590330c13746cd723e24c7492320641d1710b176226968c33bc8f)
(br 164
(k 8 32 0x494bc0c9652764fc8b92d29a6156124e5f4b791f0f64f49b9452aa1463bc2089b22eba869021cef1263ac8106b34c34cf709d9de47823c4390227c490f70ea4e88791d12f3bccf1cc939032962bc4189b12e22c4e8f737a754ce9a935a664ba99130a5f4aa86b93e24c43a2e5688f94338c24c52c8193d2562cc3d98638c7b91712a36d5704aa5e1d4188590d227cc510f0f658430d0311e45c7586da3e146474ef08208f4f48f9d524e7149780ea3a544c898d05a664be95515554cb78412b4534578cf2751113f27a4dc40c8f08f33c4ad6f1ee38c27d4b12e2564d89192b5544a8758f62063bcaf14e35c5ac1ec7336c36d1741c51454c41d371a41e8bb15a274e9)
(br 194
(k 8 27 0x7183689f2dc758a51660f64088883a93e5f4bc9512b25d41249fa7a5946d21621cc50c51641ec5b8ba08d96e229112ec2dd4d12216e4e8519026d835cb70c446c35cbb0da3386289f23c1731ed3d10728c5dc9ea2248c9685d92b40c9f8458d723c28cef1171762cc8192327e3bc9592d1a44f88da6e12e21c4789314d38cb733c2224f4d725441c1650306b2cc458eb0cf3bc33ca30cf3dcaa90b2b42dce907b0e3206678d713e29c26c872563dc50c8a94609f1b4b711b23c5149e9d20db1e4408e353446c7494d254d3)
(br 204
(k 7 28 0x4443bc6d8baa688d8779172e623e978db20418640a0e11e3386d96ea280ed731b4c08c68814b45e49faca1024e9612040295f09a52c1e83123641cd88593122b4be9752da175ad14d09440c968252fa604d496d252165150c52eace82cb222ea3a82c89d2525355908aa0e1b6454815544dc35c8398f23e5fca9a8a674be9793527485354514a6248392226e314ac86d0b238c978a6a664ac95)
(k 9 36 0x1021a4b28190718ad0ad2ec4449f12d33c0ad46ccf4f47b8952048b84915a6343ada522a5d45456512a4091713d4b43fa5e0999263bca59032863ac9f89e9c62548122e8383d867294174c56b40cf1741e8492ea2b42362e86912a5cc5cd2d1c64f40692907a2b4c32043f8a50242c22e96e2c21281505d2a21682109e8ba2080d423c5d08134c36d290f63144f4cf6b45289f0320840682505a1045b8f208398634c67b5a1fc4f8af1362940a84105a2dc108ad0c421e4dc5786da3e102779176b41ad4f48133a6348e92938a2ca8a9b546c19c679030f636c129171ae838779072a64fc8b87b16640c5d93d0953dc578db1aea182e98a35a1025182d12923c28cad1654b52f0718d25b811e33c5d9916b5110c623a8d8408ce3129684ab3a23a2552f0d6aaa0848e99131a5943f8d718a838b71e44503bc7b8e32524089699e5b420467a2a22a8d8aa95a085ad11e2dc6b93a2442680a4a31764dc948d315a0f24781922a0f4750b2a3a11d11741ca79132465f4598ef27eb09d533a46c4744fa2226e8a8c50cf16e53c5847f1de222629d531a6748d97d4ace28a1aea23a27c958f715e4bc819154b416e9589f2be3dc9d90b2ea6348b88aa5ab28594c68ef5444e9c536a34c3bc968e61b63d862a5287b5a22e3bc8193d28e33c8f16535c6d0bea2a5d46d8450db4f4bf94721e2b44896d2ca35c6d55513a2ece909592927a3684f8e62223c9371c6042478a505d1d425a1cca195129e3687514a1741e95f34a25cb6a1e2445d9555644f4c0a9a1ad30c5689e99e27a6b8b29764544548f25a534629912b22dc16ed68249592cace8da2c945)))))
(br 72
(br 116
(k 8 27 0x14e2b28f891a064ec528b315e3bc54c579866a4d08ccb227548a9ad2a20b685931c6996546434c6d9031de0746193f23e4dc0a96551431d1111554423ca55c40ef23ea291b0e6464930d26282cca695e23c538cca6e0ca4f8ab15329539061a225144594b0b234c164af0e6144348871654e4d70af15323e1b657ae214a8393b0d212ec2862a2218e7b819d7111e12e639ae34c1a47307c4448fa9a3bc4b91530c8986711e1e431c25c6b1ec186a9a3216621d5905718c31c4bd111fc0b49f14e22a4e84f8150a2628444c31aea885795334c40c4fcc70c72bc6995615518e88b2a4a805a8a91914ab8852a8a4e4978959130593bd9909f23cbb0194c70e6298a726e6b42686711e2acac85d4b45453d03491907b4dc629593165bc8d9ad22a4a97d27a29527)
(br 71
(k 8 29 0x18e27a0e63bc5592a2cc3bd132b28886193e33a2c84f51103b0c318e288d3254a284aa2a48c17488b0a3dc7595940c2be584952ca26c5d8d31d64fc879232be1fa22664a694128a2f2b684395e222ce8578b29782c89d92a8b8618a51341664a81f90222ac294133a13d30c269de07e254858e31de40c6153d09a3dcc722e314aca3e1616152d02cacca3e6c42a89e89a639610af624a0896b3a12ad688f9de084568969665641353f46427a2a835c779171548a8d314d25a27a3aa0627a0e81111b276454918a54e41a69e8632544f47305a0d61345d584408268a20242ec7911b332272a095125a2c8cc90714d2a627c3a93b30a8791511b49c41d412c20ba8992d2b212c42cef22e8c80a4750f21442110715e7b97a0b68ba2b52f27617aa295519d47c4bc4a96123e2b53d0f215ac296525ac8846c9d95359cb29170b392a2f43ca224b42050309a5646788d8bd24645c6792d206134593223dd71)
(k 9 30 0x4f44a89713e05709e9e8c315621e4b85922a5e84d81223ecc83a8961869384d84223e1944b8ef11624c898c310688857af22ce6784a98a1fc952062744f8e318e24c578cc8396a440c9b03a0b2268a50951e45842914545c164cf2a20d72aa5349191530a204969435842f88323e54426a220d20a4211071ad5844184aa32294978d317633d390692cc2cd710a7a3e41c12a8f92f4f431d3728a4e49d89b90740c498af0221342bc818b2bc8cc9ad22647c498af25e23e26c498af12eb581d30a1d45d87909a084b89193146b44185e96627258d4d12e44436d711ad21c1e46b92a0f21091f0859361ae16135d172f247c4e4eb2169e8d48a623e7188ea061ae17c879451365450706b8af2f5195ac1c65994a18634c83a2610e5d89c97133c2544e4db3151b1ec50c4f4678b247c6294e03d8b247d6321610726c4d09521c5389d1661946281d0f217a0492d64430c8b8839262bc8d89d136226718eb0932ec204f71071ec205850c32ac0e89706318540ca895735a4ec2cc9314d14540cba9170b22fe51c959172c24653d2046144d05907438c43ae26784e4a70af30c779160d23bc7190b0f617c339171363dc4b8a71564a857857b0a5c47b88711613a4a94535cad)))
(br 52
(br 116
(k 8 31 0xe62293a4e41292107f0140493d22215c0a83d0ba0c49b15520c09326c27c8327a51c8b87f282908d704ea426d8c310e4e41e8ca16e4b8aa82207a5385da9266431cb30652f428a5e89a145614c50b20f646c5b8570e613f1860f2498aa8f66383592e1060c64995e0da1cc9f1392dd530a719c29a47c97933236484b282ba2a63a2218e18e8a93a4a82746d44e879554778970ba2fc3698e29c8a91b27a93829c208c51e4490d30951e45985d94e2744ba6e0a716e4a8bb17e30cad)
(br 91
(k 8 26 0x11617915a0c49492d2ea3ab0a4ed110ae4bc318792f218e9c89e91346c4e59915a0ef20d4d0d74fc36c6991323a3bc8b0791c69b86390e1c62b48e9b50c615d410c722a54c3c91b4ac9504a8ad5542e87928a6651708a92a4e80b4950ad5044103c89b13d08e4aaf227262820c951645f44125a5144e8492823682fa3a8ad11b5e44a8f71b69e89e8792eaa189d33a4bca294d4840af13d46c4f4c72543a8628e629d39042113664a08ba29ac28208920924e8ba95a0ba2b4bc89d4851909514e5149483a8e65e85e91113a4bc9f84595e17c7b84f09d21c188490fe08a8ea368bd0964f93b12625c3dca729a1745f8638a69c61c6279150ae18e44ca69162744b92a1c6274ad06d33d61)
(k 9 30 0x12ab187936cbf9330ae2c6bc8871365349b8409c648c8d91315e1366b845a4e10626cc308112c4e85f8a733c26c108ea13726d3d22e49c878d71ee3a8cf10647c5788f9491363dc8b9262f435c8d8a725418e888831ee33c5e8935841543c86d3125f49093e10b2c243c75893254909292fc46c3aa261272364aa9a12614e27c6b90324245d110a722c5554909f4dc25a8893d2ce4ed2f20426c4aa32136718598b20bf11320c6508e1643689b11125497058c6ba7a022aa8a72ca6b4cc94917e17e2aa6392a889190b238ca2b2212609e29c3ca2225c4f83117a16421057a9a43c3688fa2229c9d0a72922744907518635c3989d1361fc498f713e38c5241e42f4291142c8810a725c1cc650453dc4e54d1164dc4e8aa8591062cea6887ac22f4b992314f4dc97835a3235c9531c29c1748133c2ce52ca291921e504db0a712aa48492724dcbf04fb0a6642c86b92a4e4c541c7b0f711114e24c5991f0763ac7b8154d30e6a986b10341c34c4b27c778444931de29c4442593e5f81fcbf4f48d82548d84b2522cc759171ee20c3d87f1a64995e13e1fc3aa4e11b34cd710313d2c24992914e35c7b90e2de0baa68af1174442048712b41c20439a361264ecef14d2264649591d10e5042053d0e33bd8109f4e49384acc6a9261418d790862561d8490aa645030959024188392f27221ca733c1024983f0be114278a68fe2ccbb03f93e46c46c930964f4838f710e3bc318bb26c2ec4992e0951ee598872261ac30d07090a926b86ba3e36a51453a860955e5110e349c29261941226514948f72c2aa817633d4d6d519274ad)))
(br 64
(br 73
(k 8 22 0x10331c8b8a325627c21e5e8a31b630c4f95525a524ef1ee11e45cd314e2fc858a33dc9f8e322647c81845cd31cc4e94d0aa1467788716636c23cc323620663a8611330c8d9530f2164919152ca4b49591733c25c0be4191520657c9f8ef11e6186394e0f65f8ab06728c20c638961861752b0ea0bf30c6393f10e8e85f9032b428c5693e1292565683d94e23ccf41c23c6790313d30c83861a261730e6619de12e5d8478bb2f423c9098e1866d819e5685520eb097e24219c7908f08b1ac368510aa5185f8a71461e44e8b30da144398551ec1e420d0315a52c5f8568e61448a85f25511)
(k 9 24 0xba8db26617433c6704f92a719132162ac5986795a15633c979a611e33d1b0bf14913d1668591e18e7586ba7e11e8b82fd4917443ccf0bb3bc19e778bf28c23c2f88712e53c45cd70731465f85205f8f6a48290ca4fc6705fa265d423d1727a43c75ac20be44c4387789645c7595a22e8385382f83d94e0d44e83a0f63282907b0ca4b84f8d60ce3983985f2cc28c8700e9462e9b60790e621cc709e44c518ab2541b65182903d9064b89e8ca13e6182d06194644c9504a8f68f85196607f2aa2cc698eb092454390ce2ec1486d0ba25c5f09e9860ea5195a05595a0489717e29cb0859946458aa8a311627c539150a741c1a8f20ca0a4a50c511111166254146538f70fcab86da8619e4848f13d49c2b53706795a8f851d2d3bc4b52b0a7146718569863ac0a523c4f91d4447192b31c53427cc712a28cd89792ae11c7191f1d636da914312e3ac6d8ab10638c3c88b352294b28b212a23c8f92b1062b51b1490db11e48c5586b0e61743a92b106638c327e0da51a0e13e8b966679431161de4f8d344433c7523a0e656841a0e2ac958e31613528d81987613a254698a212a7585692d0f60ecc309391e1ac539431d6254a30c72221ac8d8d30ea30cdb0d318e2ca8d8b211a0603923c15c5f9610c312e41ca692f05721c1e8521540649505d812418d48a98bb28ca705d8d70a47b0971862c87310723e558ba29420e61819c8f08f1764192e3525f86b11b2cc20e4795608341c3d08f29c958528a750c545710ef20e11e8d8951662fc938a4a1e29a979461a823c1cac247c8592d10b0d722e9e8478ce0ef23cc36a454c6ba9e27a5f8a4a1e4ac21c6a4c341c23c3c93d1ec10e9ea5e1614f5510c6a528aa2212f0ea34c3bca32062948a91e0f4458518d318e35c528ab10330c35cbf256b08558b21cc30c6b94d08f2ec4387325c29c4b9661662ec2cc8b1461ac7b124bd))
(br 116
(k 9 31 0x889550a996d4e45b99d32a634c29552de4a84d07310e24cb28818bb46c27c8f5c4206b28933427149195531c4449d127255b52560c4498399392ae21c3532a634108a50aa1740e8268b257ca79852a2d686c51112422a0d4268b2be841d652aaba844d110c76148185904549c9784d534107072b299d4e49b92732a5b40e84d35a1244e84530a8c86194b09513e3982bc1f4e46280fa0649c07d1514a29c2489d17e6b51f12325642ca393f16e4dc978c32a20a55c53b10e4e42959131223c2689f13aa284d9912722e28a93724e6b45c51118a28c4a89d18e2e2ba98123236855410b0a1653d08186d31c5f8a318a2223149d9195949591317608c2689306515e2c8d6aea30a9e83126e5149c8c34b413c2a6279261134b47333a1535356d28e4acbf834c9f1342744a89b11e6b8498961b6578a294d54435ca3041a1635c968f74f41ee498a717e35c9f92b236276a290b2a25b4979372ec31c6d8bf29e27c1684f8ca23eb892b2962748993725a8885d84192630c958979ee2945789513e28d031572de47cc297532211ea88a52224dd2748405a23249a724f420ca72a212c2494716e21c458f71ae206a288193e2fc242a2a1617e17e32a961b631d0f10318641d7d0c34ac30c4994548c30c2064faa68984f90313b255370819064cc8986512612c618d710e36c959761260ce24c9546c1946d86d97e52846cef28cbd)
(br 140
(k 8 27 0x12f0eb10727c4983d94a08a4d89785a254b8a9a1262bd7511b28c11b23c4fa5e52cbd2464acc0b12294ce8bf18a20cba86d2766b4490b8a9a9b91d22a06708a8383d852a3620e478bb14d3bc1ecd312f71427c4b1074f446d8d0656048a97a1b68e84a8da4dc1d636b5a0af41c4191b1245345d0c511e5186d8c75c53905949535a9c83109a20e3285d30a27a2492138c6749d0a697508f4852f1264e49b88b2e227471a5a02497a3bc858cf10e4782f5532163ac618db1363a8351164ec6298d2ea38c1091f126ac8b888b0b231c0b46392a1cc9093d2b215e18e4a89353414c450350c41b44d09561425e9c8db2f417a478c5062604718670c617c5f97508f1b4518269062484992113605aa68a317a2e824965274b7)
(k 9 28 0x16e13b15e8d81461692a9cb3a6149489ca7a2e20b2c28bf0ca29c8a92b35a1b48193d4b4c8b5209da725d5d50421249689eb5a16e8f85d5a95c5650e30930e32bc1cc9b25611e938a7093254534410952aa9c8b291f454b71ad40c43cb2a361631759155c1745791b146594c0a860b2978208452fe4dc9e8512062ca4f4b6955302d6849aa21642e89d9376145351f13a644a28c2a5283811e484af20620c1d84914e24c45b52103534174a71644f8a32861b49789ea722684757d35a47c328452b20b4b8819d1d5548a89d25a8883105d88fa4e638671de18e22c9390f13a26c4847791525254c2688b1ae43d1b29a2ec7b8eb0ef44cb702b8870e64a48989d2ae534b72421744d89336c44c8f93e33a29a22849a720c47782e93913e52ca39232aa534af41c24227caf09f2544ea5e2fa0b4698eb1763dc9389f2ca44c8593b2464bc4e9291b65181953925e12a4f5ad175514ac8bb11b614aa84a89f1065154d08d91e4847b8a718a564aaae217d6b44392f13a2946189f2fe51caa94d14e83a06be89513a5546d841ae651c8e84b0ea2944f8478c72524d84aa9e13423ccf17634c6d4d70db09b5348a9510453bc44d3f27a25585045042594a39150da4a4a891d27230c650651152aa9b8b707b36c36c532b2b8831c4f92a5384e4c71554a49e8ef2fc2549e89eb0a4a4539711a62fca306785d89b8f6be8b74f4168a525236c4f8952e2274e297536a565214457907b014a062369b8bb1ae3bc7b90b2264789c89e8ca4ac9513d29c25444c8f28c4a45197e1464b4413221069e93b2de48cce88726e714c098514d31628c6187b91e074e28bf4a4b282d12a6d449c43892645a908235ca591541c29d4325e2a62dc83a22514bd)))))))))
(br 116
(br 136
(br 138
(k 9 30 0x1ad544a192a60c968e720641cc895311b147286638d31725bca7a2e12a9daaa2ca558992be654c683bc968e72be48c9560458d7d0b992a29e778e717e23c6a8ab322ac850d1b20e15146d2b2a625a4c995016a86644d49a12de8b9b51515f442c31d0717e9d95150c8386525a21c4d8a127654c638ad122264b910723cac8369aa2a255b0a2a25f4545477045bd4b17d31a6d52f1a94cc114a88639031762846591b30645c998c3254698c2ab252ca392f5842be39ca88c3254c697d32a6853723e11736c8f8bb18639c7790b12260caf8ab4c41943882d0a234c36c790c31228189d16725434c4d8be4ec13a3c96e0f2254598c707140c451036341e44997d25654c568c713a12a4c85d15f24434d3b0db2dd5513709f26e9faa22a64dc6988f18e46c6d818956256a889312b264ef0d715f39c77a3e0c33bc2455f09a274698b708a1b5611551554fc7394732a63499ab2b8822e969950a2b095930a264b8b320f2644208554caace17e4ac658db54430d3305d7041e45f0392543544c8624c57106513215e26c312aac68418d218e5442f9761aa254d70650da634e080a10e5448b96737a564d09992c2704ca8ab31a2483bd5531a5c85c8b0b825546b8bb08a134248690f41863543113a1345c8188d25688191720e9d82e8ad2aa508b085090e32c1e4951b61044e8b918e354328ab07410e3c85c9b6664b08d512631c5584a9322e23286914549)
(br 158
(k 8 28 0x19343c958671961616556f2822aabc8053aa684c08c50b718e8dafa0c424cb91ce23c3d85125a0e4028a893216e9991f0bac29b50ca08716e26461942cc89594a0cc942ba86b96f17e3bcdaac223c328c70a2908ab08d8528832a69096f2fa2dc458db1551b47112b264558c706d2e4664d706d9422bc2884d18a29c4b8e70ba2ac5b892242208878aa0e5a90a12a243c9093112e604c48a50aa5045d8c32f422c7786912130c2488596e11e9b8db012d512845297a11e08a3c93712e29c508bd07b5f42a84907918c498528d217426c651cc2aa2f4d294b17611481942b08498d31de39c388b7186638ab0792e4210990738da5bd852824dca390f2962ac2a8652ea5e45da920f22cc4c8391562e40e43108a56891)
(br 150
(k 9 40 0xda9890ca21c7900a0f2d88b2b426a4349992c20690ef12243917584584b724e724d884393b29eac8ac8e228458c790bb18c18eb08921610875546d90350c028795e42c2aa873af23bcca9a12b24e8aaabe185594650aaa265848f061ac209398632dad1ce41d5522e684af8d74dc1de618636644c8778712ac13e4880512630c559992c25654d1031ce4ec8b90764410e488cb091314a68b724e644508830e60a7a6e314c59655e4da8c72a64ac83865132274710456241cb524a83bc73a8624c5591709144c5b8c53220caac834aea124508a697528e315070720f22292b7040b434c9928e39c9b8c709f2744998919630c27cd502644b0f665cd89a12f262441b5aba8819891e462831427d035545bcc30ce35c35ccb16e4a840d617042c2399476640cb1074ed7931260dad1790b4328b9142714d09d516f64456499087354e0a4e3682ad651c1534cc98d172988664af99d2f23bcc492a16ea68496a4418e2654ba84d0aa194168190521e4ac9c50d2014e098d082084188664398ef2864a9b50420c4538930952563282d0711b4208691a931420c9961418d07499584174ab1552746a8b96045544acc31a62fc109c552c0d2b08d494f614ba84180a9084c877a9a56453975041ac2368b0a9649c638bb12a2ac988552f412a24e6b9ad09619c49c87392704114bb185644c48832b21b4ba9c51aa388bd31a2e541)
(br 144
(k 6 19 0x11f2ecef62cda90350cc70696641e5132a25d4d48a12fa27eb08a0ab629423e5d5a90d2a98d49561764e85087915a27549)
(br 94
(k 6 21 0x13e28c419490824dca38a10795cc4a8510ef41cd49611361ae36c858cb18e1fc49923264284c319d154194a52822e6988ab)
(br 178
(k 9 30 0x14334e1b622cb986242c2088f0a21cc2ad0304522e3c8bf4c48794b04b9aa0628d8a52069589d2c2b88284db4cc4c830d3f1174c4a88cb1424cc6d88b9725844c8910b72ac4ea9a5641c5410731a46046949885113122e22891903554144095c4b08b913a04545d2b09746c3483893241cac81d2826389584cc7928e5646391f13a1a48b88ad681cc8da8657c628b706925c35d0b0c7614a58c2a2643c6050708da86144a3aa256461446cc750450c9190b40c46c40d070d231cacb5a2a257c2ad0709745c8585ba1e95818a3890b5c4878b729641cac94147c950c70cb18e5bc554451e448c9592a0c333e3c94747c4acbe9761aa268189a60f2c68074790621441e49518e28e4e8ca216194c512b18e254318920e63542289d1a40c4970990ba1e80e89d11e508aa8512e41a5410790ba1444a8971aa24c5597d0d298a921b62545b8d318e45ca59472c20ca95891123694b88c50d21ceac989236cc84c8872060c4289c518e1145c83d0d2504989990e22452f)
(br 166
(k 8 23 0x704194e08f2188a12f299ae62845cd510d647c7794915ac2869123664a09592c24dc450d32945589d12226e1462949b89f1e4aa8390a208f1e4778b353c4c82285d10432c9d1231734dc91018a2e18e3c90311e1cc4e95a30a5d44ea920914dc6189d1b63bca4ac20c750c9b5c42deb88b8a66266a784895a26eaa8c0aae274b08b90d265493a6213324e26c50cb32b26185999620e2acdb13124c15677a3e264584939332dc23d170490e22449d0d48e22dc4c89326257c738b315632c49d170ad1868f85692e13b1c4998ad40c27c2a8d721e41c36cba8f62ac9113128e4cc5b87321e17949c8ba864d830c498d247cef31c95)
(k 9 30 0x1431aa57d854ac4c9130f6d98972fe2bcb387392a2569b825622976ea94712b27c2bc9b9dea8981091b5a35a959595bca595322e31c27e54ca3a3613c0bf52c56a621aa59a161b6a1885a7626e8788793119636c8da562366385991b1a68b8368550992fa3892e18605a30c4997627ca984f13223c46cc700887b5443189f18e39c2286d1cc3888db6a45c4b9612557108594718eb89170f634c31d7b2c61245c8958a2818c78d3a7e5ac6a82e89138a655b139259cbd86155128e9589fb12256af90322e54c639912b29388d95306231ce49370da6b4be8b91261340ce4a8a23541089d15e0b41c8412622b42ea8230212b1754dca39832544ac9713e16f254859031b627c3f87b31a9382556f2b660cc6abe25698831c952754122e294ca8d51323483624c8954dca988389f91e18660c3f8bb0f60e8db02d26465917136508a983c8954dc390d70c405a4c98e06d0449d0313546b4256a889d18e369721de4982681892a3480fe3493262895836c691ce23c4992a2742989b17218c568aa13e0720db18c3988a22c2fe5c89d1aa31c871e42e95909203a2e51706b13a4c84f8d224c2a88212a1661ae65932132a584c8ba18e32c932061725d8490791de24c7390730c12a628d21366a8a21de1268b89f1865c46a97d4c549))))))))
(br 80
(br 92
(k 5 22 0x6d8fe4c8a30f6594a68a909a30c5d82910d084208a513a124186228f24ec36c4cb4221c49891)
(br 172
(k 8 26 0xd327a4bd550f50f2ae4fc818a32164cc42cdb1ce47c730e2292c88859862a6899511550ef0ef34c858e0a9217a5d8e718639a8a08322e3999625a9388f92f22e32d1506996e55c4b90b1ce08b4b4529511869b94d28a32cc28bb08a10834c818da134388e706d2f4448cb22e2ec8f0618db2541884dc731120946d83134ca284d27a4884488f9a64542c2a28bb29e9794731a22aa889da5623e8b8d6aaa24ea48990da87a2549395129a5e8a8a6e8686d8a4a5624c9d)
(br 76
(k 7 24 0xcb0f244c8189714a5e87b15e28c598db12a28a2c29b92d12a17a8d8d21962dc9309534c5854520647c9193b2a64dca88ef2924b47311712d256658d32062b8658d320649c8f0cb4541fc5b86d90325a514d351c35c9b8730962182b88b17a4f83d92b21e27cb31b421e3692b0732dc6588f0b327c528ad1ac2369e9a125a2948a84129a448a28a897d332c28a9b023882c65e90643c9589f22a554518af03a0c43c9510da2950d)
(k 9 29 0x3185d2362e81905d26c2746312f1cd8905d0d430c4909d2bc188c0a1a3122f84107a1ac3f84d14504f44185e17c28c41a5641c298e60a28ae8d93614635c26ccb1a64788dabe1ae4e86b95e25e5149682d2aa618420a69d8a3a1a3686a46d48430c4349e847a2e4d92b0ef4840c82304517c6d861a361cc4e8e20ba11e5490e11b1c41fc8f2941144b4d74540421c4d31ae274a88cb1861e4209220da4a84b45eac219c5292707a46cb68910f22b42f5810494f48929225e12f4344b22a21aaa90b10d17a918a4b6221ab782592351445c12ca288717a9792315c4bc25a7628a25e86a263028f8a48672aa4ecc285d14912c8b8a2a3e2b59109da8a28a258872aa1c44a9173020968aa5621a0cb434d58962441689509224c45887024266a684b859a1e9789d98613e5152312221a30d5528e28a22ccc961292958ad04aada6b84a9332ec2ec9d54c1de5e84a96e51caf93b0b724c7b82549d36c6188701b561625450b7114048398e29681d87110e5bc21d6d22a5d49d9b12f21b696a4e0561763d81d85b82d54c26c6305d15c658710f454c29a4487a1f80f55357c048b787307c5d57d1c5614525270c296e51cda92b2741452dc6d12a48cc294d34a5b4a4819052ca8a6a7621c27c514c32b44985e89d1a68b84ea5a9082f5812c22ec54d2115e1fc438912aa2b48190722e52465a7a09e9ce4ed4523e41c579a12c230c43c5e8c342c2f4ef16d22e3bcd09ae28a698c8aca28aaa8c2a4e2548aa36348b08e09431492f436896b62454869a512d28a45c0f4a7ada5f4d28ad4844345e92116e7785690e554691031a69e834a16112244a90a4b423c85e86a07b5b48595529a9387107f10e2743690d2aa6a45291b11e1c40910d54537))))
(br 144
(br 52
(k 9 28 0x2da17d2f42f5412c29e84205e2a87110b0f414d0f53d1ec36c590b72bc5682898615a4ac46d0f24c29d0d22429a6b8ad2742749f09b0e25d85689715e354459c51762744989f32a43812e5e93b5145394707615c9585113b1c45b88d87a13d2ed3713d5d40849d1aa206868af93e45c4344e8710fe27c698ef1862cc1ea9a5280bb24c9b1162dd3d14a434168bd0bb27c07c1113a21c2680f8b7104288f20592949e91b0ae1164e8bd18624c4381213a43c2dc9d35cb18d30c61ae778b352c6182254b1ae418a5a5608329503087a96274958b20fe1c452c9d30229c63a8e07b1cd9309d10b22c9f09b16e46c538d715e31d3d09b14e1fcbb09d16e32c3f8c71ee40c2e8830220c42744124c0a72dc2e8d51863984493640c5989f0a21ec418da11626c578c30ca35c4990318e27c2e8d50f61c44f02bc93106328571e40425e91718e3547787f12614c4e863022174970d31861e40831047927c188b32b44b09d2062de8688725a4a82789509525c1486522e12a2c89d9b62942e845c951121944d8e212e398d50892740564e88213a4ec930f203c93e2bc6514e1b4898970a53544e8711660a70fcdb1031a6448c308951c4ed2b03196e1e4d70841b60c40844f05a448b31ee40c5d89f08b25440c550a50624b84d8971b40f5b10950940852d1031ee8b85d0f2104bd04f0d717a2542dd0f2245285b4389165d9030da1e4510b712a31c618d52b55314d0b7274194890875b43689514a03d2de294e493d614710bd13e11636c9d14ac5838b4a0aa1c5750b718e168a6879044175b10bb1ce1e4310bb14e1e45117d13aa486385d17a21c1e4b714a2b89e8b6a825d45b92b21e9b86594917a17a6b90f05a112be8bf08b1441e5752764ad0d0a085a2748790d042c8831c212dabc8a498935527)
(br 86
(k 6 23 0x655149b90b2a65448d93b17623c1094116625c2d13a254548104791125b8ab0ef1522543285924c0f20c4be8935c4109aa0249e845)
(br 93
(k 9 28 0xef5c45c44784d29e4ec6b8cb10e0ca52881a261168c8b35342624cc9b9ce40c97ada0e75c5452c20ca9e8ab0a914626ca88310b8a062be73a9a4f439cc315625c246b884ba061561093d0625283c893a06ce8b88a527432c4ed03434710739ee4b9ce5290d1c413c1538a1521089d05a174148548a208739d3b07f4c46755106232c1e8590240422754d1aa144558311862941e8150b2584a287216d15f21ea69ce27c819612542a62060963f95238838a4e14a9e83f8620e22683890612a9d86b8bf1aa49ca318a152a28738bf25c294629960e248c898ef14654c6d94509a20c208e61962e89d50412a7389e89a19430c438f2274188a09960d50ca0b41889d09aa0979604b0a5a05d57c398a50fe2ac4cc535312764acb08c328ab88970a921c314a30be254a09265241063c85111e40c258f70a914e6b8970fe0c41948714a0141e89b2825e82e8674790211063288f02a2f42686b166a68af86509a9e89e8650a4126a68cb2a65f49b94327a40c0a93116422650c519531ee4c48c8b710ea692f26e0a4088414b45f54914a024a089507a435a1)
(br 28
(k 9 28 0x538998f62cca514e5444789715228c21d6d0af0ca32c5b845585710215044acab10317a31c1fc9709e1cc2dc4116621c0d4a915c23e8794117a2cc5106516e2942f93a1064a84a8878a232c8988f1ce25c5598914a134328d610e1ce448cb15e14693841a063122064ad710e64d84491e0424b8738b88f24e89518c43cb08c328232c81832c5520c890555b4534a301f1057113a4b41283508a62415e8789da5625ac88a32f249c79292e28085891535c40849d14d47c0c44482113a2dc224551561ec4f4968a22e2878449ce258b887b1ce354618b7041154145410892ac32c6b1411ce26cc48c30e63184192b27409e4492712e1885e1064aac609a2e81e4c48bd18a084830ca26c438a512a25ca093e1b63542a85f10f17a1044b1061363c85d1170f61e44b93e1124e82a2c48f2578950af14408239da90ae1943c89513e25c9388f21c6d1030e60842694708a1ce358448be3542542898621e3d8af1a52824344b8452944e98913e0284b8a725a274478e70da25420caf292544c489f1641443986d2da21e3d8090e74f4225270c621c2e89f312274a487a0658e71e41e48f0fec4865112044154512921128f84d8318a9224218410aa0d42f4b08da33a4e8a09460a0afe39996b882ac891861545904d9615c4a095e1462a4950950c427c21c4d8b32a4558af12a0c420c1ec891361fd4b0121aa1a81348928c23c3ca7a2783c93d07954c2a46d0b25046d49e91235442c32c999cec2818b2a31230d9722623c1b43c86508454c9d0950d56f07a1524b82f44e8a31aa30c0a93d09a1b44b83d2822542cb122241894949cd7)
(br 84
(k 8 35 0x20cb88e6354534398f214d5c49b19d2c21715148696127a4b5a935c1fc0507a1645045d15621c479372a6b897523e28c8696d16e1ecce93d38a0144d9610b221ea483ca5a40c1cc2597a27a1e8a6a8e1369584da8209a24c5e9122ac5110d1aa29a5b8a324e4f86a8a312e0b41490d106048698db14625c538b30d31345f83685d0f64d827cc739c628499aa13d1cc8697505a144b896e28ab688189328e4ac258c51062246aac20c61b66b82903a1ec1a85d2f424c4189f1aea08ab08402a2f45129447c4ad031de28c354d71032cc4488597e1a62cc7b051a3e5297d04d4340fd6d01195647d3d10323e4f4db0d32dc22c9b09b18e2dc31c9f1124f4e71c45c4b08ab0e651cc494110635c95)
(br 32
(k 8 26 0x3f0930b727c558738c6a987f06aaa6112a58da869332565848d8d52765045586d25a5184f81f83e32828d710d49e82244dae21ce498b8a821a6328ab12c29c739890ca27c16e3c9850ca584d727ad284387a1aa28cbd1b63546388b1264ac5989b06a50429c6d1cc328ab07327c1eb2621e29a4f8d710e354a383d1566549586d0835058104f826c449ae3544f9ceb885188932c9e92d31238828c4f8f20141e8418794ac27c288c307a388ab40c5043ca4e14d11243436ae21c4ca83d292514969272741e49598907a30c5986513a27c5586d1640485d)
(br 4
(k 5 19 0x1068193d22e51c5b90f0cb1ac8f89f0621fc7394a35c535410ba1449688b)
(br 56
(k 8 20 0x4a88710628c4b995112b889d0ef23e19624681a562dc9795716321a4f8a69ce52820ca50bf27c0fc73aa64bc81afe13d2faa085157140d470e71566595f25647c950d613493897112274d7055a9a13e32c2f8e70f21063d94a0ae9586318a224210950830211144a897534ca97527a1065292745c0bf20ca51171ee6589598629aa38e712a9d8b889b12a49c7393d07f5045d08702a1e4b794509a4ac9d8a504b40c1f8a214d13aa09991aa1aac09752f26b4ca93d4b41066d8a51663124d8d313b5e44357d1465b4a893d24e8783d)
(k 9 28 0x4ac08441808452906145411944a8c304199617e5188f15e2685287a17943c550af14a2c82545ea825b843da921c039a9ab991b43cbc92d2da30c2a9752065047b0b7059294578870a2a385f4168ca28c684db0d61643f8951860445b85506501d504a689514130c42cb68535bc226658da9ce2a8590a68f6d281cc16b425b83984d0f4511a921c4b9ae1ce45c0966b8972ee42c1ccab3020f456cd32c220c42c3128e19695afe1ce5342f54552c0d7286da8d4b4aa68c528e4ac36c47cd71a631461a8a21ab08d2afaa9852cd707a25c2cada21652c8b9372da3bc23d1f15e39d950d712e0c62886da1e10e329472565184aca3906314b6a06b884182d093434a281111e45c6b961035d0d0c5710b221c6d08f09331c6b84d2fa0425e8e63bc6388324e1353d14d16435d370738d71cd2d02135424d0d08592f1862544d94d35cc08a51264b53114d11e4f815c6521a2dace8d509aa882f47351429d4700854d35c5350f0511069e815cb78e75349f0cb4dc4fd0d16f25aa2829c32aa662429d4526e4354b09b0a221c4a8a695e27c6aaa251c2689e0a2674c29272324c48791b1aa4dc869792fa29a604c48bd28a434beada51dc504d89f58c578c328e21d0312d0441ed490bd4ac1881b6278a5aa24c49196d18a4dc6391b04f34c13cc30c452ccb11b75412aa989f15e30c439752f4194ca89b64c2f44997f2ea64d9d13b28c1ae3bca314a26c15d312ea5144a83293e136958831cc0420423984aa96a699504d5141a8320e60736944ccd55349d9472ea43cca92b60424c42c9f276062528a695e29a5185110e81ae23c8a894d2060e6a28c71aa5044589707a1549d)))))))))
(br 81
(br 40
(k 8 29 0x12d2ca152448cb15e1c4a93261ac2a8c315624d2b17a1b43da821a909a544578bd505470711944ad490d7254d28645410f62bc4986d2f26c4cc8bd27a5243f8952aaa587922a0ce35c47d330db46c7b9a511f4544acef5c443452c951661b4b89156845c43894727a5644491f2366445492d326878878e72e641c8f92307e3bc22a21d5151c51cd7342071434a4a9a6645c5591536445492d26413d030e713621ca48ef2560fc268cb17a282434a48bd2a49684a91e12a4997622a0bd3bc7ba5651c818bb21eb084d846cdb22613c8a9991666b92b16e524b08731aa24c5ca6215647c9893d11e2fc23e6d95f2764cc91927206594968b317a6649e94926254ce70ab4ac54c5396e23e69821c6d8bf504a486d12a2bc5ea0e1ceac86bac20711b6b8a1e2362ac254891865245e88d8f2282b09313bd39)
(k 9 31 0x5da3e528d317e314968ab0db32c7107e27a5e949262044504553322742ac8691b13a6241184d15e30c498870da0fccc94917a32835c578b718624c39c87114d69590da6642a94917a4344e8122b4062a092a1392a5a1039a8214c3587b12e0640882901223c558a513a2541084d0aa1942d13207913b294568a91327384fa061ce5784994e23e5b8bf03894a2ac47cd715e21c4c8bd3dc1c455832a36266868ad1312741c4951327789d8e743d7107208fa1a2824a89d09a1b4710122bc1f88717a0841c9a11241ee4189716e2bc878cb17e29c4788b0f60a4108ad14a274248550f26a80e26d8831162292b23e4b4cc90d1411b4628551862ac5048688b10e1541489d294504d50711241b4390a90fca48af34224c568791325c810e4ec5589917e739192563883f15e24c988bd292a884ac6d90717e2dc2a8650872754111e2ac1c55306d3bc3d8210a9294186528af1262fc3d82685a868618d56844c80e48d98133223c4d21a2bc659231862ac3d8990aa1941086d35c8786195a22cc889522414125a778f7141186818651aa208cb17635c568bd21e294a889504226561))
(br 72
(br 134
(k 8 26 0x69097a2e658bb15614a53446d7139c4f8898cb1ce618398ef23209a8b8991562e24b88ba2a2a4535a147c1ec698db13ebb8e711e256618b089dab297816aaea2826976246659170692465c54d0acb2a48c9d8ab13e41d190d322e2066590711e9c87390725632c6acdb2062064f8c30552aceab8228e4ec4bd4d20639c8d92322ace848d4d2726a834d711dea8863869232232ce9511de4c8bb91525e654739912a24dc5451b6844541ecaf12f32c36d0312b2ac4f88d9ce29a32d51019a5e618ac8a91aa4ac8ba8ebf8960f6176076478399a62320847b22e186ac89a11e3c80904d1c4ea8478a209a6b95705111e35ce70711ae3483d8a68d24e4d5132a98578af93b28e6189d1592f25289c9aa15e4f99519d53426c4189d1596449949c1ce2687b15e40c958830b21e4aa9450e2274b9)
(br 92
(k 4 10 0x29926535612a24c4c29891512643c855)
(br 84
(k 8 23 0x478c7174388e7112166288a512a5e4268bb0c4b2224ca692d27a4ec8c8510846291f27227a4dc538b314a2ec9590b2263bc45cdb0a7aa64651f04124c3bce70a99261744d08b91f31cc556439cd709591f6444992d082534528890b2264289aa19c6731c8992642c3bc9f26e1ec478ab041264628209aa2c2568a50512546b8175390f44b51f04aa5a134e70b2d0850c9dafe27c4992b2463bc39c4fc9195728e4e4998971ae0e273aa60db46c4b04b10b3bc6d8d74ad4510314e2cc738ef1ee42c5d8d74542a69c89ca2a46c95a6e0e7206246a9a8a0935148591b2fe9587112a45d9508f0a9a3e2a69c9a63145da32b889c86aa5a46527)
(br 158
(k 4 12 0x199256464b991f2ae4b48b9652766b44c959)
(br 74
(k 8 24 0x1686199956432a938ddb824e4328e0ab22625656518b2dea69ad332348168d24391b2724c449c9f09f62c4e46335a18ecc9a119127485b620c727c6184bc691174c4db166236818571ec46c7311b54449c5648723c49c4fa6e27627c46cc358430c13c872560544fae223e32cab15906b17629c599610d35344e91b11222e398830663481749f5c44580d2b387e618969712aca884f8ab2bc1a4388d30ab5c4858ef05d614628a74ec17430c692e24ac8b91527631aa606221640c3f1ae156578cb061aa6348a70ce0c63c8578fe1b643823d530f621c859ce06b21c818570a619c1887f024342ea9ad36a4dca695149c51)
(k 9 29 0x36c578f728634c8788aa1627c454e72562ec26c4c54321e2cc2cd371de0ae85849a561665788192332c17627a7609eac88591554445c63a9a1261de8da3218e268638c320c4b098a064dc6d9190a752c39cd706b25c4dd151152325d84d9de23e8583d966314116989372324ac2693b1123146b91f1c4514a19313542065793f21e25c7790b09b2ec6287798635c52906a9834cab14a3143bc958c730c4e4b7b4218e4b8738c3256274690d335430cb89760f68a83f8c51de42c579a129a4649914d232c28a390b15ea889f3bc9b91729e50c449071954646648599531a41c559895344e50f0b6ae228898b224ec9584c44c4d518ab8852a322624e873b2a41c34aca10b5357d1715d433217453c534c49d94d32a1045688920e43d551195644c88caa21a628eaf94329a4ec9c9592a22e2878619de17d4c4ac8992da9788794329a4c57f20ea284ad7161442c5d8579862626a839c5d1c45989d0d28a8960cb4e4c289d2a2d6814c38842ca71744795711b30c53d030ef28a0c720d4d13a42d1f08f08f14489093186568c50632166a84989f4ad710a298e35caa8ef16639cea8af2a24c853d3115a4ac44907232314ba9650a25344c8d22e24648991f25eac89f92b12e2ec838db31244c8c9652a2c289894d2dad089cb5a0715c48c90b455531642326642893959414722ec4b32aa87792b18aac975382534d0a5a22e4b527))))))
(br 152
(br 92
(k 5 20 0x5db4235c618b301226caa94725625c418ab13e704569890da1c41089d)
(k 9 36 0x11e5e8c30ca464958670a724c4d816814136d2f18614e8f8f61b41ecb70ae34853cb98490ae3d8b2176498a4a560bd16114415d2b126349a10ca1743685b8ce1ec8b14f23c3f8732542c62cc49d4d22e454969551261ec9514e41831c338a48f21743f92a4f80a6b09990bd26d532920b4bf84917e4ac6352d30216154c8f8db21639c4987f25441a9a6044d9272363286d2a20f46a9152fa515c103117a2581451947b1a45b85e8e6354b284924e23cd094a0e61a83dc818bb0a22dd531de4545351913b46c40c54c5145c0d59505114f35c54c9f0e69b83d8b70e724c8f0499362366187342c26cb190b13e1542e82d0ca1cc23d370832944b5c45585b4bd18e1245b84aa6e5244f84192613e369450963540903286393635c5b8730b22bc2285718a4dc0d4a706527c063926b88570c4858f71ce2dc629370e635c53aa617a47829c4da8a554c092d2a2369270a897a0741689b18ad08f20caa0849084c489d018e619162dc6286714d2744f85708b1cc2cd3b2541a47f0732364ec319370ca19c2b87f11432cd506a20c55820c972942548f042137554b292b0fe62c6285d30657d410da0d2258790339ce17f39c950e727c2944b0bf4ec48cbb05d9ce8d83fa3213e418c502ec955fc36ca5246658156bf9964e88d8ab28a958528ab2a622e46c738976ac6388d986274a18529b614462a0629e32c6a86d18e36c2992b18a2cc1de4b89f0da31c2990622c45cd7135711c41c45987f0421146b8af0da29c4d83691e24cb094118e2ad3d08b8b24ec418b7047c9f1ce29c628cb09f26d7106313e5e91b057ae2618538c508318a578551962a64d92629293808ab6a922dc691e422d3d027c5e89d09b24cd5ae265418d1b0d70e62f42d0930d47924e4f58901216d165410ba2ac4100fe69818a0644c9f27639c1ecbb1361741a4b71e431c971660742c88b0e646c2288f13a024d09413120846a8931564f4ad))
(br 176
(k 8 32 0x434229ad0da254a491509a32c9c8bb08d9125fc5789f1362ac1361fc338b32f4a488d95e12a6588f25a17a9184789a24c2a5ab2062fe5d8a21362a4559ab1262cc2107b1142f4868b306954c6a84d12620c478ab12e12c818aa1522e87344c2584fa46434498c30922fe3484f8b754c2244fb1e4dc24cb30870442f4310f622c5788f12e0844a8da17a9e81265489a1b42a85d4643bc4f45b8cb4ac8995317652844cbd8a26a49799137a6849199d2fa50c6a92d2ca10ec28450a99124a98918a524e093d0da464650892b424c9d88996e3544182590e2ac2a93a25a2f49e86a2060da4e94d156084248a52e5410bd29225595)
(br 160
(br 40
(k 9 31 0x20e12b2546ba4e25ab79530638439ae2f4b792a1fc628bf16634838a961741c43f8f610e39838b5608d92d0cebf8a693749c95296067254bd05a07e5587304d97a4783d88f164d584d023d391361fc77afe48c9592710e2aca52252322649c9584d23e4ecd69713565fc2a86708f294388cb0ba21ca48b30121e84483f89b2f4968ab0b223c4b5270f6174598448e25244389635626c55a061395fc2587324e22c8684d0d42ac35c9517e294228b318a26c43836c890c652c3d8731aa2ac638b306a5c467292578b888d820e8d90e2dcda88198e938ef09e27ea98348f636a3f9712ca4a84a97a1641c54518535421c730c323c54cab2924342597618a22493035c891565445797528e24c5d97a9e83290d2e42aa938591b44f422c8914a4ac36cbf08934c39cb305fa5681823cd71741c49b0671ec39c6d03fa564984d88d9162ac2e8932f421c498d725408639c8724644c9592d0ba4347783895654c2986a91e12a35823c7117e3d83116e5245e8932eca9)
(br 50
(k 6 23 0x9f17618c598ef17e5289d012063274618d20fe18c4e86a1749692706a4c749c9b91b09f5c436d531592ac6190d2547115a15a2c82c8ad0e7294b90714f41146d165524628bd)
(k 9 33 0x16e3548183f03a1ac9b91b2241cc9304a0b4638af2921145d89f026c2398e3390d05a1123989f03f1126a8318a632c578da0da2bc549162cc2a41c8570c6114348b21ae49c4394929a5c46a90d20624c4f8b31064e82a48709d18cb905e89321c2c86a112354598591761164f8920da136439862ac29411923c4589b2364eca90548730f622a061f834c528d71ce46c9d8b71b6434a918c27c4785289e124459562066584586b8f62a64f8b725422c6284d07a36c418d20830a9134a525c17e478690d71ec9d039d7f24e1346b90d1961a4450e7156528fe166134319270834ec4ec9527a0f43698617e0ef2fc628a51a631c2fc63826a8a0d46b91339c31c6b92b1a6314b2afa176119520bb39c950c51a41a45d5271242e47387a10327c6d09ca4e2caa298d1729685d820d031762292d07a054348e718a5d4e08494f4124d69960e748c9385da06634b891911320c96852a561726b8548a547c0fc3d0e7514114690dac290e21a1a4318ab12e2743689522451c2c84fa3e1ce48ca691323e15c8c89791f5fc9d88fa561362595226648c47c9f9235b495b821ae1663f86209a47c6d0a909f2ac458970fe0550d02114a4486b8c71162dc9d8891062fc8c92b03f3dc6306d87e48d2d0db18e35c5990332c40cbd881a2651c3692d23e30c2a53b1969385286d274d51c422d5339c5c51f06940c268228b20672559d12b634ba8150420e454ca50c30d4258d50a55145c42584d1ce1ec6b83910e1648902747114a55d556b408a1ce529561341c869434168630694b4276388da09b095114a6b6a3bc35c891b65d40a8210720b4318d514a938868779560e41692d09a18cb91264f4a48bd15421c5482a92622c5c95a17e2fe54c8c92b17e49c3584d18628a8f8c510632c7115a1a4d694909b2f40882d27a1245d)))
(k 9 32 0x5243c85d1964c8959452f41e5a10bd46c29a4ca4e1ce6853d17113451caf06d25617c9387a11e2544d8ab0b9264a9a2a342254a689b2aa51c2e8ab07a19c5512b29417e5245e9ae34c228c509a554618cb156174958a712a15e458a51644ad5905ca9244c478a71a6292779452e24ac2bcb30d3254ac86aa1a8789192f24e3426d8d309541c8792b14a2cc559594e42544d88f17211e5e8d508b2942e8872562cc559592ec0ce10e458ef26461d1506b25435c731964ac9c8bb18a1343f8ca086a5635c9908a2542893914f45d7f19d11b5fce72861cee089f18616d5fd0b13351caf865a462da8f95311f09f39c39ca91436ac918f721653c9587389636d651391a512d595c45c59509b08caa2bf8c314a188ac8aca329388b89c89611932d5121621a8790712744c35c7390f55c5c52325e232b2873a3e20e18d4645fd9932c3502764e4db5fc7b8ef3824dcbe92317f39d710fc2ca1f8311ee25c698bb266434a8aa66554d07b18625c4c88713e564d591f2560c491a0624627e7399522e4bc5294f2ea5b40f4b884507e594e0a9ac482565487391b2f24e4c489f5fd1524e2a2c884913a434ac9531aa30c52891a9a6555509921a18547c2e66151f26659c47d4f17626c8a9551664e55309613e77818a562568689190b32c47d370b2a562253b03103113673b2ab88b89036254511710d4ac5490721e4ec534819195fc5449ca4621a738b8aa62724648689f19627273a3e23ecab023122aa0968d825a5611e9987b29a48ca98b70a296e4e44587b13e2fd1f14514554c970b317627c3ca1a17ea8820d4d14d42c9ca321522959507308f12c4399610312c4b98614a6544e4e718e1546b87922a4341744392e54c2947b1861aae249c4d0869325c873a7a3887b89ca1e5343d8c327a41c73836c658d34ed1b13d5644ac46c9948c1328786d4bc43c4390d0962e46517607954c9524c96869)))))))))
(br 92
(br 134
(br 106
(k 8 31 0x1ee39c6d92b2044acbf04a1e4518ab5441d5910816244d87392f22626c5f92b342674148310da9882d04ec81604210b212425c3927222626212a820938ea478811441e4c895207f0a89b62cc9b1267393b256464c48bf18625c459811340a81348da824c4a698914e2fc419a12524ac8c9392942263dcbc9891b6389951266b4ba820523524d0812a3a1e41893924e8184ecaa94f0a2a087929a1349c91924e2fd1f17520644828c978f71b635c39c1fc4da06544c291925636cce81527d412762fc4bc898f70b236c548bf24c1887910446c498d710623c4589719e3ac518f722a4ac9904d8ea27c5f8a710625c4788b0f64a4938210f25781c8839021e42888f0e255c8f9030812621e93915e1d491)
(k 9 30 0x52ce72563bd2727644ca687b15627c8a9191d64cc9192b10324c39d1f0e728439c7792b1b6878a712e1ce7b89caae282628a89ae13a2849928c4e4af0a084d1b657c49afa2fc8c91d32a5e4a6830ca327640c3d92b2822268a91917e9885098a2da5e5451ad1245782894d05430c498891ae6548e879104042a6862262a4859932312535754bc30ca69a53a25542ed8532a66436d891363128992b0da0e2c883aaea4644c88106259cbc87928a1261dea78e71d605329ab99ae0f68c92b1361ce61aa2282514449192561e4bc9914bc0a29c8818e72ec39cd709b654a091925698a3618e5345348f0e22040c4991ee2849108118613b5444e94936c24d1f1751b4268890ea40c5784c94219e29a6d8534db22e4fc9b89739cbc9152325148f9992063889992724639c948a892b6c49f94515e47c9d90359c1b6a69221324a4c484ca8a5d5910534a136cb69ad04a1448a91923a59cc8842050812c48892f23148c96d0725244c8920e709319e134db12255c62aa2714da8af28a9c86d8d713939d4b081093264bf189145644a4a5e0ef39c6d9c51b53dc8a83bd7d13436d510db24c2ad4b17d4bc30d4d04d51c578c50ab2444e54519d2fc4094950507))
(br 164
(br 136
(br 54
(k 7 18 0x22e42c9e89e86a9667386a8ce3bc21e30d3d23c23c4da0e1367583592b0ef30d5505311e55aaa42c269390ef1e4578b30d748c9993b2ca1667586aa06156628a128c21c8b8b315e4bc4f9071ce1d49d0b30c32567787b20645c3bccf18e8a842cb303f22c579270622844787f0b32163594b10b146558779363ac99)
(k 9 27 0x4540124faca072264c713f6146a84d0671ae5183a42c6a89f05f1061f84f87226c354b308b1ec2cc8f05103a6385184d9b64c84f48f23a27a4c88328e08835c8f93d024979032b498840cef18e2b45190b1ac1766d84f8a335c578cf1147506b40c3292b13e4745d89d2aa0ca8a8c33bc268970be1cc3d84535a20c088920d728c35c9929633c1fd2f06b2fc398871862cc288328ad1146a87b11e4c463051812074568bf186354550621323544193311e59c838ad0ca0ca85824c652aa5f8b292e1140c6288831cc2a94d0c68aaafa6646a81d195195c929a584c29650e6114a304506b146048778e68a80ca29c09176e48328ce154358329561cc35c750531ec4b8991ad23c1d41d4650aa23c9996529a518a596720e4bc5f84b15a2f8fe056a06778c5a562762a8eb26647c85842c6517635c3585f59442c454f440c8f89ea16296aa82a97e11e47d071d611e73881acaba90210223c208932962ec4b88b10e30c1663a8eb19c104a306a19e2689d0f626c2494201d35c4589f0ca13e5f93710b23c9e86392603a4d86d8ce26e4389594b26e47c2b8c725e4ec8b8870ce5348a91d3bc35c5f91d27a24ce709f0aa29a518958c6618c68caa3a454aaa8e1151d45ec8a90e4ec5ed750408fe30c7b0aa2a6a389341c074ad0651364ac5f8478db4548384095a08a738aa84788a61b821272060e8ef29a4f41ecdb126678be8312f2614ba88f0a25948e88135439c3bc57d0736c114b39862be7593307f1dec18af94749c22c6d9154ec3bc6d87b33d511e41d40744c85188a08a5988b18e30d3d38a154aa8a109a594c5))
(br 80
(k 6 15 0x6a6d87f20621c991c63ac8589b0592ec264a302c86a618978c31ee1b4818eb2161865184d0ea26c8f0518518319664c86da663ac5d90b11e6b81a98638c4da860b227cc508314631449)
(k 9 26 0x892b42285182ec7190b3bc3593f20631c2c93d1c14bcad1d41959d01d5842cc1d64f8e34649383a93633e7b8e0a8e24e5685917e36cd50d50818eaba8b32ca36c3595610e5485489f03420eb286a1461ce3ac419aa0d43593d1ee2fc638a90a933c11f355752ac1d48b0a32746d1de42cba9275444e47509a2a25f4d69910e749c8e9b6262c088f0e8a621b48e9aa4b428d1f1514ac455171952ca35c8e927176354959174bc41c518e713a4c47918e11e8194d03545d4870d64f4a1a0628e978959de27475127534068c514d31c6d86333a24c1aa8211e5482488e875354891411aa4b42a89191d40c318c515211e1d46b9125343bc99584510af0da26c818c313e25c4982d0921e4268450121ce1c81eac220c2a84129a194568890c44b450c718cf12e31c5688b0db4fc7593b6046b4990cf2ac51d271663bc2b46aa16296505a10994f436d2f09692325683887887246a19573422824742298f5843549916131c4ad3d04523e21d2f04fa3a48d7922e132354b310f15a354a90bf1aa5042fd7b1c64b45591718e858a091f2c643d4d0a31ee3ac7786aa2a13e8f85114d1946b50f1074ac194ad12311453495a7a45d811552a20ce838750d631c8b92f23a164538f24982b52f1aa0f73547193f18633c4f8c71d63bc8b8ad24d311611752aa4cc958792a461899aa64ec318ef23a4bcbe8baaca15a85847dad6842b46a95527657cb085fa162ec8e91550415a475614f42163ca6203f5d496896ba201eb293f176474be8ab20e6a4bc9c90f26841889927a93a060e30b6a86c0a4623e41d2d2fa594a293b24e27e9b8bd88fa864fc99856a164b4678ab2be55d4111f24e7785992720631c4b95728a2a441cef25a47c9b9654742b53d0bb25a8b89b93d24e4b52f0d512745cd08791de4b53139c81)))
(br 84
(k 9 32 0xf607305f1ec8141c289192466d88727615c8e99d2ca2fc0e82d13eb086b83d03985f0d6228355848f99d4bc5852d14a1b42050306739c2844992b14a5b43c98113e034aa91923a4f4a6aea2aa268114cf0474cf46c285074f48a91911d27aa285133a0f6c08b09561429689e975246738b089a2065295523e0cf2c2181284739765d507236a68e225e2c817c7110e678d72164ec1c4db362744aa94247c738ab126464ce92d3425d4288a564409ab087b1264483d9294e423c3908207315c4517635c2599d0464ec710710f42046b07114c08a8f8f623e208630451762041a84139c204c091f2aa4acba93d03a4ec0c83508220c258da176b2852a5a0b41c84d88f23e35c458a20e223c7389f88b1de1ac898b347c3d8ce17641c9309689341c7186b0c63ac2590b2062ac8e8830da1ec8903988b12e2cc20a0633c6b8ab0e723e9f86b902206b289f88f24c95a361760e2758e31061ce8d8db0fe22c1c4ab1260e459504044a0e3386b0c6268591561c44f8a11021ec9107b8bf02a18c97840ac244c1093e1fc538bb19e30249881b22282268890410b44883907116439cd70f25689481f84d14a11f36c22cbb2362b44b84b9d64ac4d8e304fb2223d2d11b2cc47cd709393e24e819131121b66b86715a25c7b92f27e738e2a081106768414136c8590f23649c9f91726e4ac8eaaa0a41c89694125e4fcd8915256b294529a1ee36c1aac21148109f08a0546b8bb00fc455044d83d06a3884fa5a112d082ed431ae268368722cc2c93b14e2084b4810c449839d4127647c979a10a221c418893aa6743387325a1ec498812444b4793541027388913e2ac39c7ba062ec9e8ad29a584498710710839ce47c2366b871225412c208347d031810c4538930838e21b4a114d0e23c9b60da1ae3886b9426289589593e1ec7193b2fc23e22cdb23a42c3589f0da09a629030f22842049315a294584bf3bca3)
(br 194
(br 44
(k 8 24 0xfe73aa229c578ab41c18839082144a69426740497524e1e43192d11640999129102145a10713144e89301ed070c64fc8b8a15349106ba361072852918e24c48883a56664aa92d2064c8a88a2a0e594aa93725a4a46390327ebc849c8d9b63149688b0922bc27ca10c62ccd08c70f745c6705da062cc8b84f9424784f8818e245c6395a04c8c499e6d83c93e40ce28f7284488ad18955c6243909114436c1c5032aa46c2887f0822cc62a8214140d7564435c6292d25644c5f9790b35450b026aaa0c44c824541594cc9a12da45ca69452521e4858512f2204d5)
(br 54
(k 8 23 0x9f9aaa091518e3bc8c94525a4f413e578922a24a4a28752ca4648a93b25a4c86a9064ac55450cd522a5149e8c53428188384c9ae19e7b849146314a10db25a3bc59859a164fc67a7a26cad8eb2862a69b86d9de398628ef28626d170a127a0c49682799e4a52b0f226633c9fa4e18a8186d8cf0d72644f87924e6386386d8c51cc7584ca060ea6783d12eb0840a821024fcd50a318335c27e6b9b61ec40cd522e0c69484ca761ae5443d92922e4ecc483d98a50473a7a08735c898e74dd55091aa254c9d94f13625c4c8b33225549b8aa98e20eb089b91e146a08a145511)
(br 80
(k 7 16 0x811148f0a2aea50c8586b91116613e6d88a1025289e91e252188e21b640ca28e329a4f4408f60314871de228af0fe1ccdb28c4e8d686d8ea4c8cf11495903286454ce91107788a26cdb0db1025184114d0c4ba8c51e496891)
(br 64
(k 9 24 0x27a94aa69584fa2617e8a84f89336d110779ae31c5fa1613e36c9daaa1b645da10ad5b4535452322aa24c95a822561ae6d8ad276518898db1514ac4997929648c49d150ad5b44cda128a24ea091955c1ae09328cdb14133d113428d835d0711128c8d9a1332072bc9411412aa28c528451c49e919276b2811450d3d22a888a19de15a959ad0451c48c94b13f504a29a1624604570f50b2ca454939ad4446b43913e1ec194211650748c9893420e21882d28a4c823c554d70ea36c46cb307324c4ba2250c0e91928a2b57512b26e4cc839750aa9b64fcba9266844454129a5148b9aa1110d741c3c89136c3d888aa623c7784f4d72364a4d6989264444cf13d31c6041e51113e48c9f9752da5682aa94a7a4dc75957246684b696527652c8589124e8b8a09aa12ea29ce22a534a081e54d0a69dea88b2a822a273a225d59d01c9071460748587910b195110a30c420e32b0211c31c711812648ca5a04b9ad445552da5348a94525a0748c8b288a19561)
(k 8 26 0x6a8209ae31463849504148390421e40a31d66b93e1ac3d86b9663149e85f926126638504ef33c5541ed3d22a4fc9591b0933548386b2823bcdb12e8894513d082b285695615a0c628c21cef26e2cc1e49b44450488917354a289739c0af444930b328c2cccf1072ac31cad12e9d8a086d89e8f20e5552da11e5684718a594a2a0606528c6a88f294bf89f544819891374f4cc856a666c4c08c0a2e33291899b2229ab082953d4ac39d652da4548c9450671d638c6b8ad08f2ac21cd518a0d739ca31031ec2cc9b0d714a638af94d20633c8b08b20c2ccdb5040e721c2793324e0847792b2060bca51462ac4587b1442224793725622c8d89b0a23546793b14a4f4238c52325147913f0db1434f441d1524e2266ba2209a51852ac227a9d8ab12e22228cad0755042941518a948e20830d744c8390327a206518970d519e568599de8884718a2ac1c83c8a21881041954d504a29290421e49d)))))
(br 204
(k 9 30 0x9791b09a2bd412ca674c49071325841ae478cf13e47435c7b1531d60fe42cd72562deca89caca2c257c3a88f0f64ad812642654b12e1466b485a2a27a2649b0db27433cc34444f44d91528a554838584d720e5555f2841422ac4b8c313e1c4b2a226289894127e4ac8598913e6a8778a128a1462fc4d88b25c629551aa4c44186246444860449a3207f53496a622f28890328a098a5e6945958929664c47d7511153436c8f96f1ee3acd698915aa09a114111e8394557c8d9553024b44ca7a0ad0c43ac3f08f24c7b8db06d98e3d8619461034f44fd832622b4a29552fc4bc504bf4b447c4449314d0c4959031463dcaab0204397e25c3994f4449b8b31761ec719131ae738a691b25e6c4d091114d5d4d509e90f2be48cb59150ea555811aa4c86b95625e4f4c0a2e8581949e8550a21ec559b120628cbe99d30227aa6a625d4d696520eb681acaa94527a27a8890707f23d5f14b5e46b8b31114c4c099d0d54b44454d58436c14ccf0ce3dc23cd70712643d8a31c60e28386baea5085197e33c40cc31b644c958d74448a94d13d24c8c89101f94d2069e9c506a6349996b33a4553128a206b69a12aa2de36c6789346c28c4984987e6ecb69a119c25a47a0e23a12e28d3d2da244a29553428f836c6792d2564546bac255499033a3e5048b97d11e674b089ea622228191901892b32a88a5a454b6955266c084b44b4a317e4c414c8f1328896b11d674aa94520e684b69ce10322247c2ac711761cd3d03a5d4aa99d05a6b44f48f06a5689891123e5cc0e92d1865b4a288f12f4ac839427790209415a9895f25a0930a28592f15e40cd52ea594838294858e21ec488ad1ce3543555507115a3554d0ef2bc244935042456d0916844c4310a08a695ace93d11f41c488d52da206c48679314b4bc9a1204204618ef0f65084898a0fe6242b4ef2da114368bf14a9c85099d26459)
(br 86
(k 7 20 0x8a8ca4448992b06540c2c83d181222474949612a2535c90752a2389191752225349308a047114278672561268c87f0c606217e33ca89291ce4f8ab11f074518e21e42cb5a1e50b604a89612823291307a5d421d2b072464388450718ce2a22290b0c60d43cb5a0ca514a889f03d1c4229ce07a194930b2b384cc59252514388af9111e4b0a2e1ce0f28896128211416452c6788a4540e8752360f488b5a51447c73a7a45cef)
(br 214
(k 9 32 0xaaa062fc578495842c9272164648a9324a4288c518620c1c4638f61e439ca315608a584638bf2324e48f13a0caa7a30c229ce1de679531061b6459650a327c598598c498650851a56315511152cad08890c32723a8739612ea5943906047527a5845107a146958830b225c5784787227c268895040ea27251a82136448352361e4145a107228441020e6da864649b92b13ea890335441c36ccf25644c3bd031463ac9383d83d8f241c4789730c1466188f0511ec53a8607f33c265a71464f86d9271de454a887a20c1445512d2ca4a4a890f2ea5541e93d0c71ec188cf23a1ac3909b0aa6a86a93b13220c1e98329e8584192b19e29c7782893a318479132ac3bc4c90b0ef27c969171b65086798a8881dea18b093b186819291c654ca30c34fca88b30a71c66d89110f1b6508b299e12936c7b10f12d57cc709319e29c738970ce4fc43c870f228c77861a568d85f85d9b640c8ab0214209336a978ef24e9e91f25a474d495533a2065191903d2444f58126439c30cc09412da2368184f9031fc678ef1c42fc509320b799e509414ac23ca198e0bf161474992ea0a4188790aa114930a1a3643c8e92322a4a4ce84221e8c8948a08e28f89e8819752be4ad6132a4545e5654b41c440c3f49d0709330233a598912c244c4f82aa5a594d09370b0a5a4acd89a12da42d0323e49cd513d20e43c9b91315614331c739761b61768398652c39c6189f1b647c8990f2fc264558722c22ac5553723e4f45509e83d06a44d0318c23649c509b640d2b02843536c9493b15618ca986b0e746c9b850a1e23d510710a18bb1c53d3ac50c6392b0a643cb30e70352fc5389f0bf20c2fc6b0db4ac478eb1032569d8ab42c2fc3389f15629cef1472ca2829598d1aa43c3d92925a454cf44481)
(k 9 26 0x126518f22f28392725e46c1c87b1222254d35212629a3caa20e2818c310e206519177245543893e23c36a36ae4a9a838aa851a62a98aaa164bc534aa8f608f2524dd552065f822e36c09554d5444285a1181093a9a3c92f216222d4898b4246481a3e2223024dc791514ac979a11114c4858e31aa40c44afa1555449912b554bc93729633c3bcbf1d6888c49322a27183ca064bc448caa0e47cd89a12328a8bc9554744c445c8f9a12a24adc91de262818a89324756d0c08a1aaa4bc9b9b106d5e4c797b111544be9a123a22283b92264449ce2a220e3c8990e2225452825844749685197b2663acb390b20e888930e331c52c9398950c3bc3bc85a222cca18e647c3bca103d9ce41c2852d13225a88888a3e6d8968a9a86c08474a136a6a48d8d521662493896a22604aaa561ce44439d1d29a224718d520e222638aaa82674498508b22568f98125c5149692b12b23aaa92723e1566559d11d5b4585a112b42c57d433121de33ca11556050314d46575))))))))
(br 76
(br 136
(br 164
(br 98
(k 7 26 0xc4a38d320612c59aaa1ec3594f0314dc2d12e0861ac174571240c84a8720d431c3d0418623a88b9596640c743c7328e1fc3d91f33e25c35833862b2834afa27e4744bac20621cc4d9560d22ac510870a23285f88790b4f45991f01225c8f)
(br 168
(k 6 18 0x454d343c455370f249caa89793a39c2f87795e1a69186995613739ccb07f25e2fc9191d156838658bf26c25c49cef23c3bc8a90f54c15c978d72ea194c697d09ba2aca97a04eaca454aa90712e5f44da5654ceb)
(k 9 31 0x34c34c8ea7a43c5353912e23ea585688398e9389511732ca18af92723a52d0b07f3069f89e97d0ca24e8e8ad20e50dd50ad23a5f88e84daeae289d13718e254658971ae41c918a32ce39c758ad19536c819432962fa3d82e92722e5f849d6f51cc193f0d318e255395544ac9b92f12b474919c52665bc9399e3322c2c68b09730c74ac75851936b88b08408358ba1e49cae2664b789bb1a10247832b525f86989512433ca112b5651513709ea1e4ad7315524ea38478832045682797e2dea1856895ae651d390791b62fcef02b98e32cb08bf25e1944790e0db4ac9e8bf15513c328ef156858a9943196a58b1857a6e1a64f83aa5e3ac3bd0b1ce28c6d84797e58455a0609b17e2b53719622e40c8f12a1943989595636cb089f1ac17e9b8cb1463aca5903163584558ca9572de4fccc9c527a6393947432c6d8731463aca9860cbf18e1ed0b2742fc418cb1ae18e8e89d33c20423ec798e12731c1fd1f42c478a30d72ac1fc9389f39c63ceb0cb2744f4409b61a647c6b0bf2868186391f33c2c63f94715633c0f49d28683aca0e80f28a897296204bb90b654ba9850d483a42c9987921e9e92f27e5e8579a6454bd0f610c8184f0be41c6b8090ba25c54ceb1ce23a35ccb0650da4a8a31b617a5f825d5320c1cc0d4598da25c4a98e1a636c658e70f66783684a8e655827c950da3f85993a0125684a8350fe146208478d617a778209360d63989d15a3c8638ea0830c716640c4b863ae648ca597d10b4dc87961194518698d62745690e10e34c5195315639c6792f0f62f42d16f24e6b86d8fe25420c358db0a21e4518ab05333c3389f0fe2748383d0ea3990218e1364a8050ea42c5984b19e34c254eb0921362b8110c439)))
(br 176
(k 9 31 0xa31961421ac1a8961de508e224c16815e21c1d30a0c85e066478878f615e23d470638e24f82589f0c443c21cc723a236658639b61423bc039072262dc9f1264d8388ce3686d86b20c17c3909713327e50c3f8571464bc9e8312a2369ae06a10f1ae698d617c6385099e2741c8358c62488e832ca89ae2961cc15cb79960e62983d09b1fc1d12606baa6c092f09e47915063896818da0d4510ab26e31c8a8822b44f46656512e3326b838b82714948c8b0a2e267915126544650518e21ec16893116144bf09b3141ac4785f0721661ac6b8621ec9b8a9a262949793d1d42ac236959b615c5292209f1c4554d70ae0e23d86d8c617e8b8659d61968e855a2a54c2fc67a061032fc1fccb12621e4186591e0f65989eaea6381a87f0e44bc2568b93e36c15c8184f33c5189319623c12cbf05725e35c9193323669c5f98e16631ca507345424c5f9d669834cbf20633c5591329613e398db15112e978aab5a286188978b30ae48847aa626e4bcd70cf156639de4084f45f0a6474248d20b99b62849b8af0ef2cc8d88f11d32c978e61dea586314b2fc4ad1515a13651c5f88f0c62b4eb0cb1ae23c8a8af1d635845834a960ae3896e18a21c568af0da8186ba262363bc6388315a1b432cd70cb13e818fe4a85f52b2c64cc9193729640c4f47b15151c6a46722a1535357714d714d68a98b74b42fc95b1a1de2562b8eb5c42a62b87b24440c1cc652ea5448a82ea5218c4b83d0f61b4918b70fe2449f04fa5a1364884887a2dc5d47f4bcbd)
(br 80
(k 7 21 0x30a26e4092920645c2cc89aaa4f48790236c5f51720669857a5a0ef5454d0d328e3bc4bab20815459d15123c3821c4d311ec8836d8513e34cb70b726e36c950969aed082e83687a21e9e95925a644bd023d0f28e25c9f8d717a368ef29a1854f48134a3524a90322a25aceb3227a1b627d511de2f4a581d22a5948e92d2b26445786911d15e5944089e8d623c6d206678518cb06935cc5)
(br 94
(k 6 17 0x12b05d4f46a4410737049f614639911041cd3d11e4a49c8ca2444f46d1a94544b44892922a544cea5e1ec3f881)
(br 14
(k 8 24 0x43cb288f2722ea638bf1062b450c4f51d0b320432d6513913e8f8439062866389d09ca7a32c3a91e2729487793d0ea31cc289d4b4544acae224456840c949025f8e216523a5c4816d4204969ae3144b4410da658af06d3bc23c9f1ce146598659b623a2889d1290cb4b4c706b6c44a4bf0920e2c08910bf0cb17e55c47843146438c717140c9390226e2089586593a4dc7791b0cb23c278af5440dab889f9026c49e9ae1de32d3918aaa8194146a8835a7a408ef13d34c45c39ccb44c31c6589e2dc0812569e91d28ec0b3213e32d9115116f4f4cf18113d1a640a062a227eaa94726e206b3ae212b66539095aa25f8e224457b522721de968a38ef23a4ac9b863a362055505d1651c42f8fe0e6c285f8ef23a1955104cc6721620c574f439c6b0bf07f20d030bf166a5832c4f9071ae28c5588f1024dca898515c35a4e0411c44d88311e21c3599104f31ca58492dc10e4dc5590313e7044131495)
(k 9 38 0x4b41753905b98e4acb390723e27c4b88f24e6341eaca2e2209130c62cc778368c75d45f87f0e4be87501caca0d41697d0c412b32c950951b463841023cb71961c85a5f5550aa92d5c4c28b88caac89d64406531c558696441a91f1ae2743587f0ea0484ac9e8bf0a620cac93930a2b5910ca69832a9a17ea885557117e5642b4208555d10f62b53d2e22721051d05d5642485651d194950aa92ac2832aa206d12a1ecc28490ba1946d8225445f8d60870e663a2a12a35d4d17117e1ad370ab3223a846c2e92a5f43986b1561a49593d1fc04126e2ac6b8a50da188732721957106a6989e88592a478174c76a41d59913ae080e46d33c06955441c1a40e45f02d1042887b0fe1ad556445593f25605a9b833b524a8aa8ea124cc91311e194c50ad0f24882aae08da3149ca522041363f835c35ccb4ac8e86b9de43c3389713e3684a4698da1e8959061b61b4458ef13e1949ea3e19635c8f1710a2598410830945684d84194a5f8638ea09b0839966b86713e3686b8ea0945f8d606d2cc4789c9ae11e0494d0822445299e0e64e80f48381f97e33d5122e1550f47595322e4b45298d39c2ea1a85d25e2b48e81a31a3283991d14423d65093a3e1444a4d70ea1ac2b8091d617c52b0a40c17c758a50c44f4294d36641ce1d4329152fa50d850640d318ee083d4f44ad5115348cce8190a24548e92925a2fab280a239a7a21c4783d2521d46b95f66421c0fe1e8e64a496867a2a4ec1cc5f0ae3ac17c750ca2958560411547c45d2b20614c8705134c174ef19e2741fca50a51d45686503161433c638d311e2cc3d1d605335c5994b19e2b4735c4810913143485f8411360ba348598ae23c838639d617e7386b19602faaa2b9430512dc1448398a1ce5f8628822aa3f88d8b70f620e50c6d98e1054d2a20c4d70a349c0ce63a2a0e64081e4c7194818208c70ab0c4ad25471))))))
(br 80
(br 192
(k 7 21 0x4d8d2899d65e88b24617a6d82d15e40c598a686d34c41cc50625244088199e25607e0e2409ae1d445c4b0d60d24b96327e0d2818479ce45448c95a9242c5851d32c20842cdb1a61ec418571165248188108110323c9190b19e6584096620e4f54d0b73bc254c512435c67821cbd2dc6284ad2932c8a89515316e7788ea06518408d30e61ce658b72b451c12d1714d33c3bd0716e19625c5b90f13e6d895149314e3)
(br 176
(k 9 26 0xe30852f0d24b43a8409de2bc5990d2aa0942f4cb0db0fe0ec4ac4197a22c598631de4b82b92a19e34c9b87314345c7b0830bd1a4254cb0ce1ec41caf14733c34c571530b70ea5b49695133ca19230c626c69a56c9832c3f8cf1de4b88390648c6989e0bd34c6788b29a38c759070b764c6d93e2b4694db8b743c4544b90f16e27ca98ef19e8e8658cf12e4bc6d90f0cb25e69a9227a22e6d8a30bd2dc9192f12a3dcdb9470ef33c3f9ae2920d21749b94964c1cc7519327c1cda506a0e6388313141ae6588f0db2bc4bcb70368e6348204d31c643c499661962dd6707f2a2514919952529f87ba3a126678408621654bca68eb20e5d4a193f52420e3998a26ec28398cf0ae5e81fcdb17a1a4578631661c65b92e1ad474ef06d08733d1507515e2950d06d90225e9488b8ae252658658f623c2568793f26641d3710719686869a3a17f314eb10738c7789795a22e25cc28bd1de434afa362ca4bc3391d4541f15705721a314778971c622ccf27d6f1171172043dcd30810ad2cccf0d327c45c9b0d31965b88789f2541ee44c8b9a612936cb715133cd704aa2a7785694325e41c758cb1de2553f04b1ae45c9492d1464f4084cf1de5e8578b713e86827c951171744bd2931427e8b8cf0633dc5192321e3bc7195711d19e83a92a582aa6989f1d44091d0d3136778eb1b610e7b86590628c3bd2b12e11e8387789ea565e8a48d32b45349691d18a1b45788f33d03)
(br 200
(k 9 26 0xbd45c730cb4344352712736c4a57d10d5bc36c959c62524b89699e0348db2dd2b0e342c6289521e0fc4f8d755c32c17a658658e68b91e2761ae858eb143314678e32ea34d531432ae818cc8952520e65e82bd3b434a30db1120d31cd2b1365f41cd4f05ea8a6949391f11253d6d047a1e1d48191d4f4ea84acbd4a417a8791d11ea88868b7b6ad6826d3d0734ad9918935c2563991f27a1d46b88910d23ccc8875d4cea5e08f4b4868e33bc40c4f8ef22655cad10d0ef21a34c59a5e1dea188708723c20665ac614628a97a1667423cad0cf23e1a46990f13e2bc778b318a71a92658971464cca99130ce2bc968eb22e2a27188f0db35c2dc9f24e1964a90306bac6a4895a862924385b8d72564b4b28572f458c569363bc254c541c39c4a4978af9b659c36d435148593b2ea25eb29330aaa56a891d1512544a56f087a5623a4ac2de94b0a5449799307f25c2f487216c4812a6ba5e4749daea2b4cca7a31e8f8a592f07a868958a587354c6987b2ca1669788f21a898869de1a64ad030d30da35c9591d25e42c43965151255271b13151b)
(k 9 30 0x898b327618c85886a4e48c8d97a0fe4dc9e88f4bc2c69e99d24e6989199628a62834d452b42f46d87f10e664598972ae0fea299d12a5ecd70a99590ea2ccba8814f4a69271236152d07525a778b68b589ba866b98d25a5649193b24e54c6786ba9a38c50ca6ac627c4f456873a3e48c969d524e978b691e286778b6a1a28635c9e90d2f425a698cf43c15a1756d2fae086987323e2867190d17a25d9509b0e649c7790d26e535070db13e58c7186b99662a9216d52465a2a10252cc482e836d6d1cc1885927a69450c8fa962ccbe8975145b51505d4b49b89e83f86b0f626c7183d9066d83a9023521d4790bd21c39ca306bada8982dd0f5ec1b66ba5e19e56836d8527c164b353427aa28da21eac849d5930a6948a98d2fa2043698943462a5212f21634ca186995e5cc20d3b0cf47451843cbd39c93a7a418f72ce0f4c293729623c5d51324e4a48a89523a5b89e91b0f627cb291d166d48a19451a6614a592323a5948a88f1135cc948baa6e26d6d0d71025b435ccf13e1c44588f26e2da598eb2169f85d52f30aa78614d755436c5994338c33d070aaa3a7789b8c29dece846ccf0da17c838630e226c1647312a86840859a6e362a28972ae2bc6793f13639caa98511e5cc49d3d22a3bc36d0721a38d49067a76524475331ae564b791525e1ae9b886a5223639cdb12b42c33d2310d1b641c4b12f23a42cbda7a17a4352710b1ad4f44a99d2ca49c8a86d8f68988e8959b62e86b93d534cb0698ef27c1641cc812cc2e84f9162dcad1471435244351d1494bc1cc7509b4dc4bc9f19d292779293155114903a24647c738bd1b64b48992f20e6354534a5d48a871ab220e8684f98a46d03))))
(br 72
(br 184
(k 8 25 0x871ee28611931c8785992e7b89627c57812c7926ca98639ce38c778438cb2361cc578ef1666987789b2f413e20cd352c2fe4389b4e50b09625ca38259ee0fc5fd0321e1968f89f12639c969950c7136a98959a613a598ef0412f4db11706d92e22c57afe43c7792b2a64e4ca8a917a27c4d8d61964e47b94b09b2f454c9710e2a4d70cb0f723e4657f1c634c818ef0f754c919390cb21c8691b0872f48f0a501e9661fc3889f0f61d539059166b388da6e35c328819963dc3c8e71591ee4787b9aa6785152d2ca6b4cb88f2aa1d43c8f710e0b45483131420420631c313aa25c25c63903534778a93dcaa85150319e3546588752c4641514b4e4ad)
(k 9 36 0x5e83287b32ca78112164ac32c67902326698ef0658b28389b18a0b2568189aa17a97886a7221a8e817a5991321e554a190715a1e5c12762048e8d718a1d4658654f41d1044c6a9a2043c8410ea196ac9ad0bd6548a91d0d75d44e92b11d3bc4f8409660591744e88121ace8c28ca2ca5b5391361965683a98a8c80ea18c7b86b14a2743299615c47a1a2cc0f95307e1744392f21e4f4678d31de27c7109e17c6293902a074298670c615c710d624c288ad3aa674738bd2fa0e43bc1c66d9131132f46a8f70f40221e8d542c568daa322c85685a1e428a9791f1ae41c9c86933a21c4f4858c48859362ce65a8a5e8ad16d464aa9ad1740f45d51915a554310938b236a8c95915a3558504ac175191cc9e84b91e5e9071de4e4d69271aaa881742b8208d60824d9532f4d68b30e210745d85156314da8d54b42cc4b4cb11e20c568ca266174958e71962f41ad4512e3bc3297d38a674b285cd6b10e314a2a5a2b41751b2265d427a47c7796719626cc692d2daac8388ba6743291b1aa2b4be89e89b594baa5e0ba088a9a0e0b4c2b320cf1a6358f7474624a893a1d40f4938310d65544b89c87132c4e5190cb54434a32b3a65425d5307535c25c8d9aa0b25e89d4359109d9b61535548ea060c69785d0d618e3dc0e96612f31cef10334c8982590e07a5e821d0320e3548985e8db226354abaa62743a93e1031062f4c71562cc528750ca9e8818898e313a6147591521e46483aca1d43291e09b174d70510bd1746b85f0ea1941747133c25e25cbf8c516623c2e8964f4438d719e6580e80e97a23c288d50e22743a86519696807a25a32a06478b31de0e41888308324c0282e97a6748109b1c644c878ef1564ec1acd30a933c0c4cb11e35c4e8652b45348c92d19621c6791d0d22b49e85d040d591d4652bd61))
(br 64
(br 176
(k 8 20 0x34c969a6778f70be1ec8984bcd319e0f663a060cf40d1b15616625ce30d328c2868189e98e8389789f1062cc5f94336c2a4498230e25349492d23246ca88d33ac2a6778eb051a5633d2f20e5e9de4bc8992305a1ec2784b11e2a45f89719e4643f90735c50c2f9072361887183d8ae1fc3986711217e2f8a493a2b41c8750ca35cd506525e0f41453d29436c5bd1715648c475ab0d71ec1eccf11d4f41743f8ae2de2b428ceb05d2fa6b86327a9784787129410e1cc4f13d52cd30d323a8183989ea5e12c4fd1750ccb)
(br 184
(k 8 25 0x6d8891662548194b2fc54854896544858d30fe35cba8e30ea1ce47c7192b5fc2fc312a60e20e25f86529450c289124646542f92606a3c9aa1531a6464959b612ca18930d61744a8e623e354438731ae254a30d514a21c354e714940c9b9232524b40f4310ba6784644486b12a21c518e746c51d152564a4969492f412e529191ae1ae8d83dc7f39c52d2312b232758bf8c712e8b8bf87329a48c3a8399ae318399a603faea46c9712c20c34c4b40c4ac8e91727618e17c9f893206399230ea20625a8610321c35c21cdb1cc51a1665812cbf0620be3d8e30872cc498d50e62ac94839c870e6658259a629a6783f8bf97e38c8c86a9262ac52cb79963bc6792955c39c398399964ac949ae1d629639aa646cad)
(k 9 27 0x8390304b23a4b4c592322641c5bd1929633ccb0cb5f40e2659c627a5249694623a55823d0754dad1961e48c8d31b6554c28a4aea704878cf2a65f4998ca8e210eb2913246454b69aa14f0be8f887083a5a6a845c712929d89693e26625852a4623e7788f95a44d4d05bd0b286658ba9aa43c4f4449ce23e45c4f50752c54d130f221e1c4839463bc32c7799e10e3584487524c32c9509513e698638871c60d6678899aa34c4995a2f47314d03a8fe1565490b1a68f9891175f4779132ca0895348b8558c732ca38874f49589986a865a7a4cd1f2de0c4558e74742ac838962aa3889e97a6b86b834d4947c9f9531ce40c5e9b530a2925497d226232b28a1a56196d48a6a0e1ce47c5e92b23a5956d0e2758678d490e2943f89711e0d65f82951949c28c4b16f12b22c8c8ab03fa3a868ad11e25425c8d9132cc35c1d87b24649c258a50a25e84788d90b35c91a8625636c5689521a5f83d85eafe7599612b32c32d2313e474879471de54ca6b0209707929a6b9961fc878bf15a3bc4f8950c435ca287316621c5253722627e43d3d1493bc10f5252f2f4e708723a41c39a2a1662fc3f85f8e71a65f47791b1071ce2fc3588f6a44a8db21c28d5306d90e4344799e49aa23620e21a62c6a699639c4b9571520e747c9992b41c475510bf4558113d4ec4f493236514aa92d17a4bc8682e8b21e529)))
(br 56
(br 184
(k 9 22 0x3dc5f83f0a5a6e8b87b95a2b2398db09f3bc2a48717f20c599391120e65686ab2a0e64a81a8950ca2089c98a2fc3f0b243420c3103f1ae3bc5b99517c31c5b89c8c716e21d731476543dcad0d607e4f8bf50c23c418db1664ac5f9951de194a547c09c94a1f8b712e2fc2084b9ae2b51f1ee21cb093721a6789593706b8d30ef33c95a96206b3a3e43440c949332764ac8689736d1b13916631cd52321ee6390b0834541e88b0f60db0d5392aa1d4568369152722587b8b34757f04b8f75fc95a0622e40c6d99e10e35c950474970a51ad7f17f23c9184b99e26d0d035a3a0d66b84a95a5cc4b91b2961ae7b8cf10312d21c8694b12abba6e6588d8bf0ab3dca18d721e2dca31331aa3ac6595b1ae654919552364b47b831c4587f10326c398d7236bf8ef0c716ea9a6e1de6d838cc728e32c96b560f73540c4db03531c45ccb2728686751721646c818ef24643899835a6e6785f8a1a1a21c969460b331c2cccb0db52c778ad19e15ab381a92a1967b8a1835152758bf0d717e5188a89515a2fcb747ce7)
(k 9 28 0x27a46dad21a4a90f10612c5483d1c61ac2cccf15a294276548ba1d44e86783d042194970fe70420c458a18fe38c7788b8368961529e97e1ee5584194336c1fc5486b1122b44788334c3a834846cc71de25a1a0bf0bf22c279851a47592d3144f45f92a13e27e34cdb115614759131391b47b8d521aa9827c7f10e25c4782109e6b4c289d1060743a83123a0623699e818628311171b618e5587193e4bc1751d13d2fc22cd315a09f15a3549787b1664348e9526786513a10e4bc9509b1d50314a1b5990eb1b644c6a9290ea2742a55335c1cc2b42e89d1ee1b48994b22a40c35ca6b324ac1082f5fc1b42cc8718e104188ad12c6b4868e30c62cc6289d1162b43d17e03e4781b41f6140da6b99e19e4b822c7f1363a86790665832a3bc7193721e8e92322e3568a896b0a5341a51912d9d022c6d32c548eb10321cc2855a5a4a43a8a512a5188384f8a309e17d0d27e0be5f89703523c9e8871ad6045683f92a21a254ef0b333c528398a29ae2c81cc7f30a23c4388691d13628ca186d27621c9191621a4183688319e4ec979b611636c75035c157548e8eb16648c22a0a8d69c93d17323a22c25d0d2469581b4db0fc1648e92a0b36b5810b31165699605932c4186728e294a990f1ae3141888a93e5148eacaa891f))
(k 8 25 0x49c8b0ef33a082868c506554c2f4b31641652b0cb47413a2caca21c3c8868578651044392a156c08af16639c8d8b9a561fd1d0e6594aa8db0e74ec8984aa7a2364ecb290d2f44e44accb2262bc9e8db17a46c0309521c4e86aa1661417a39a8a14b0c49c8b33029480bc3102f1aace93d30a42c9596513a93b2225615e338c516e23c2f4358af35c8a89db0a2aa2e82546d43c1665783d1963146b90eb089e9451394dc4e94b14615e718c51aa1b68386d99628e8689ca2a1969582f52b2463983ad0d19e4f4838871a64ac858b18871ac578c528e3bd1d1071962769c8a288f21c4ed0d17320e1cd2324d49))))))
(br 84
(br 144
(br 106
(k 8 23 0x13e17631c6995a8185d8c721625c878b720c174398ad24c1c41f8932cc2061c4cf12e3dc8e8da0fe12e33cad04f2cc938d216e27c8e8970b34acdb0b727c479130b22ec9594911640c4b8931cc869371032cc939c621621e478a212e28c9b91d21a45c919132162ec9588b11e0d2969ae16610e31c6d91b2161064b91319e11e5d825d2b2cc27c4b9ae388e307117434840c9f2b4a482e926268435431c644c53c718812925048f28e29e4f9ce06924c4b47309a0e3204ad12b25a524938a30fe4ec59d1d53c46cd7073434175190d32928f82eab25385d863a061ce5995715607e2ecd314e0d2368b9a2e42c4a455a562266d8bc9260bb1c4368831267183d94610d40c13d4d15a0a52712d35c31c4f8934640d54926c1061b54309308e4d8cf16639c27cd70679268f83992d29c5c4e294601420c5907321646c9b88347435c34a1a13731c5b8ab1b633c1a85923e35c5988c91f29c2cca31fc41)
(br 141
(k 8 25 0x2244084d06a17a134538a51e43685b8ba17a9489484d1c41350d12b40c2552f23a5144a45d8cf4a4169751a62f48192327e16e8992b25e43477b126740494214634c779130f627a55c41a161262f8a2a7647c38843a060e26386b99e21e528e323c55c35cbd0ae4ec8e8438f60425b81087b0d60f4298b310623c8e9262e2208678c717623c5f12a30a204710679462ed030bd295610930bd35c818ef26c14221c4594d2dc47c9713b42c22cef2ae21e29c8f94d2561ac598bb33c27a8ea0617629c1090d2326b85097a16ed08d228e25c4743f98e3aa6784d17a18e47d4d0b717a6b88f8bd11247a8216e438730ba084268a72762dc8c8d308728c3c8399126788f0b314e4084fccf2a62cc40a2619e21cbb2160210fe49971216204ef0b735c33c4398e146ce89b2b435c5b86914a17c9b8878f650c6d86b97a0da4a85e91e11e6389b0a10f626cbb0bb38c4f4226878bb29a1c47b13612638c8f514e7)
(k 9 29 0x6989f05f92f14e3142128cd4839ae20f428cbb0e34ac36c4f86d14e4183192f35c4a8ab0a708912e624ba89f0520444188123cbd0108bb28c458e30be738399422e2208634649321644c7792b1ae20c6d89711639c212e22f4208a13521121e8698e70a220c949131de4ac868da38c4a8ab26c29429cdb4f450c448711295c48707794242c36d031ce26c528951568e8a08d706baae1fce712e2164384187a1ce0a86d8e729439c890459ae2ec950699571062547919e2249304492636d2f12902c82e9ae948416246795712938c868892840ba3c97a0e635c1c82114a2f5610a125e1fc9f8972ea4cc9385f22642cab8bd11d39c7b8ef15638c38ccf0508a31cc5590d35c6d2dc1a6a68a712635c09321c8108711424ca1050a5e6b91d33c33c458a717618c598d712610851883116284498e310412c5187b2161ac318bf0bf21c9d8bb27aa1834c678ba2c8498812244a869838869a8a084732dc1e43893656854c24c8128e4dc939290ae69850cb710243c4592d38c4dd030a73dc3f89716629a8693b2161345d8630e61e4258a725a524e320626c978b312663831c4d9292b55704a89b16640cc74f43dc6990e39c43422c7321625cab8c71662044d9ae1065285f9b614e5e813e0383b09316e718c714e21c4b8509765684b89f2fc868d71b61425988b33c0e6388a208f93e49c9e91304733c2690b0932dcad10615a5d84b97e19e388d721a2cc6d8bd0da2944d88b08469)))
(br 160
(br 56
(k 9 28 0x4b420e969132569481a52d38c5143526e24e6a835485a5a25835c6a8c51221fc8389a25d5308731c4fd1b19e2cc2a69d8f619e8688389eaa64782cd3b0ba4085985f8951ecad15619e1b61c6678d24bc7b8459a613e6288912a08b1a45109713e4886291e12e33cd50db1291a4d70b708f1450b04599e2f86d86917e31c8701b0e333c488c518e1048585f1aa35c310bf3ac2b4528d52cc5588318a1ecdb1021ac07cd718e48c1a84392a25c2dd0b1de23c568569664bc2dc6da7a20e4586a8db16e6989397e1162ce8393f1de2dc6a88f12e2fccf13d2ce34c418f71ae27ceb0fd1f0b30c723c5691d10612f35455a560ad2cccf0cf38c1350d01b4cf21c4b89f06a54cab94326e49c4d8eb1068989511336c36c9ba7209133c638d511d21c2e8f71162546d8eb47c44c31c9f14a36c5d8951ee348528ab18e7782b49f2fc31c1ac8994b10606c458f63dc9189e95614a23c4f89b2ec10c870870d47786a9d60ae294bf04f91e2b4188638d211e8699e83a0606215340c958bb25211f33cdb11611f21c5ba3616e868319d625647cd315323e4348d9ae1b64d89a19e5587b023204a310d27a42c818c70c72b42945da3617e7185f88b136254db16612a23cab10d11e1764a86d97e2cc448351ec5fc54cc715312c54d0324e1669f8db15341c2cce304589a294893542dc3d8b313621c5287f2061122ecdb28c23c8684794635c5986a90e22c46cbb0bb31c4f4f70ef2fc38d3f33ce7)
(br 72
(k 8 24 0x13625c499124dc5598e0fe224f71de22c4f86a90e06b174730892f46b86389b19c2b46906a8b24189394a15a598c5040d1b2ce4fcc725e4b47b8ef1ae31431c55a0e4a83383322c89324e2249698e3d8c507b2f45297d4f434c6289a049826ac23495a59c1130f4ad25e2242b83da0e1444f81d17a35c458672fa1cc5904a3146a8a533c0cf464ad20458440c758bb13e19e83a7254c49d3d12f44c0488984203d2242d034c895342953917635c0660854d0121fc3382d03a22cbd46c2ea26a3220e4641692d042074738833dc584d51021ae01d5842b89e8b26743f88b01207c4bd7f2f46a8e70d512c4f48724e2e8c512a2b48f)
(br 82
(k 6 25 0x890b29582694631c9b8b717c1349b1de3386b033a7225c5f9470fe2dc35a0e0fe1889c91e0948e84521653423c351762c2348b313e20c3d919)
(br 77
(k 6 19 0x2ace70830d54b44d12a3bc41c9307b1aa1889f15a27c6d88b29a1cc4123624c7184b0f6434948d22362b44faa60f61084986d23c59c4797a1aa58519039c8990e6a8c517e2f4108bb15a0fc4583112a38ca3)
(k 9 31 0x8716609f2865693d25e5c45d27628c598831a633c20cbd5d42b411e20cbd21c2f90d166b0856a9a0ad2fc4793b0a32f4558cf07220c5984616115a8185e8466a44b0c727a5951b11f11e6b81151f031d651de36c169850f641cbd0be38c5d1768c9020bd23c5b94d0be2cc1460d45d1668183205410231c8713e2ec3d87308720e674ad24c24cc505b87226815a678d318e438971d606b90e268438da518ab16e20e5e856a160f44787b22423c5d83f89312e28c5f1562dc448db09638c08920e2dc6d21c8329a1263dc9b8bb0ba27c8389a10e4341e94723a2ec5589f08a204cf08f8b7224d70cf2ccd506a97502997631c204bf1b638c55839175491126442cc5f89f21a2ec5b8d71162b53905d13e24c8d8bb11e3994d0b70c61b4a293721a24c7185f03f96e5f84507a2ec458bd16627c2e89a0ba3d9ce16e1745907f2c215a438830da1ce5b88921a40c9504504520c2585d1761d6498390d5224338d707a2f4738421ae27c3ac498ba1026a8c51062dc2c89509a1882ec2544386d0fe5b8699262084398a4a424d2f0b70c45e8cf07f1ac20c4992925e21c678c527c5987b0812063ac5d8b70cf46c4a88312f12a638358bb1641fcbf25208327c23e679263984091b35cad05f0844b8d21022cc268c516e6443488912a1652245e8730890c6434718bb13458c8b0439123d844a6e16e22c4787b2fc1a84504490e4a854c9524e33c3f84d10e4dc5e8731a42246b90317a2fc7188b1561ec1291d12a0d45d84528c1ecb34e42fc1cc4396108a5b85b8d212a3684a8d717e22c359031765190b17a314598821472054908709323c5196109a2f43ac7b0d74e42544106d1cc254b71740e65b91321634c9192f10e0ec6382dc779129c8254d718e8384491e1125590312638c35cbb107524b087b1022cc7586953421a41c8f93725a6b8e31474ac1cc2d2c225a2c82508a0f46387b2064745d80e8ba2ac368b335451)))))
(br 80
(br 176
(k 9 32 0xe21ec204349491de4dc2787f46c3d97526e4bc5987129228c8e95a0ba2b8102518ba0944885735c1c43111b10421c0151b09313d23640897252474ad11d15c108af9162299e0f43990d0871344a434d2f10e4f85197a17a27d4303d99e21c1c4d70399a61fc9f8f71463bc719060ba5e96e0bd10e20cb708aac8a386789f4bc4d8832aa13e6b90f0812b47589316e4784992a0db1344181d02a19c084bd2ca0f4358d723a1ecac9120a713e6992b0821631a63dc212b215c58c690d75e4225370824341ec5d2dc27ce30b733c2dc6706d8b735ca316605d2dc7104f91723c9b1b428c6d8731361464782448f2f41e82e9265642083f91b1a423ca709a0e23ac6d8419ae5b8408b727c1a4952ec35c24cdb1c6514a49371de6844f90d06224433c691126285d8c510e40c2ec9e92d28a46c538970bb2dc5193b29a0ae27c8736c174930bb042779370810911ec5b89f2f48685389f0ce24ce301ec3390236c690ae1269d8d70bb05a1766b8be2241eca70822dc5184090e434cf0d710310e678e30212dc4b59d23d07)
(k 9 33 0x2360912cc8189325a524a391d25660410f21c810f63dc5350322a10e4bc4487912ea491d11e5688e91635c21ca309594738c6b85721a4749796e6789b12b29a4fceb2664dcad31a6048f93f1de29c9788b21e434a391d1ae42c598731d628caa949136738818e324e20c3990b1363ac4393e146a1821a4ac8325e1c64a96e22444c8b102126778b308329c4889b1ee2926b88d90e10d24c568c499d15a3dc9f2524785689596e5188b90d2566041ec46c69514b292d0ad5245383496e28c4599e69811327ce32564342b87107123c5b8891ae6789714e20c4386b9461cc224eb13683851867a3610f0e22044f94929a6789b1ec3bd4333a1cc106348cf05a25c4a88933a252a68e32dcdb09114638c869810d20d35342f9672a64bca293712e1fc4790d32222434c7114d1141cc872ae4fc778719b65bab21060831a445809292564979a10be5144a89136c1c42106a1b6408839d629c46c6711b24c47897936045129174b70ce16e348e72926b8204d728c22e5b95a23605f23645c8111e474ad1226049599113e20636c958570f627a8d9371375250713d1224749b92f1c4ac8a316e434cf2ec3026848e8ba114604712526286787590663423cbb12227c23cd72063bc96844c2a63c92f23d1b2f659c8192d24e0f220ca327e3bc9582e8a68871cc5348f2dd8902a6c48baa293727aba81653d0d449c05d5344482d06a5f51b4a4810aca9a454e281a45d4a440b3204246da90b72368684f54311e29a9496d08226c34959604342a1a9205a4bc435813324b48a85346910e949372920471a48141c12b0854536a5f49d9493424fc9390d146204918a1b0228a2450722ad889b959674bd))
(br 72
(k 9 25 0x2e8830d2aa9ee6a8358a733c07a3d8e2094ce95a2cc6b82918a2241744105d1c6b28448a22ca0fc8f0872f45286388187b11e1c4cf1ae03a5e81e9b60e25284146c17a26d2f0a619c3bc818a72aa43435a3627c598830e224c20c5fc871a46d8c51340711344485111620c5591e2048e87b0820544f47789b21e13c6b88316648c558db11619c3d87e0c4498694b42f4bf86394a33c33cc523a1ec6b85e88e94d14a24c5e8d229c6b87a35426c3d8cf1262f45d01747b2f4ce8a50ae3544f9890e24b48f0478ba40a0e24e2b42868d9262726a92b17a47c0f46a8a192b2264f4ad17a2ad3b09d83f354510bc91f46c95a1619546d191131de4348f8ab2aa27c8c8f70e23548f1392941752d07110e10e77933256434a991f055aee07c4f55f2e639cb696319e27aa59131892c6a9a2e1553124ad611ce5b4af91b23e2b4bc9152a64356b19527a8c88c93d49d0709c87aac83d89c90323e39c8c9130bb05121c5d23c10e2e83d354564970d542c144b309b08f2943d8db18a0547105d0e20f4ef06709a2cc5e8a50f63484381de3491933cc71aa35c4795a20641c45c64d131d639c568a9a1e1d68391e36c7792b16129eb3b1221606b2b42c871072b98eb1de224584511ae2267386791e1666d89c97a0db1ed8913d4651b4bd9106aaa607c0e8730ce0943547109b17431c6b05d23c21d590a71125344983d3dc36c538ef0ce2944792d2b23dc9599e1ce2680f4d50714e433d451ce1a62695ab8825c40c5588731c7b1ce34cac97115a23c95)
(br 64
(k 9 27 0x1a62cccf0e636c4bc4394e31cab88324c0c50709f2fc0e8890839b63881a49346c1666790d1ee36c4b90714e20c448bf1ec176438c70f62ac5249f14e2fceb0279d64784783999e36c4494608cb5a52cb988aaaa49b3a149256698db15631ca391d2261264182e8712ec23ccf03a2245faca09f06924cad0cf28c1b48f1d60d2838598a490e2ca17459a8a474349aa25623aa48ab22e0d4555156741a4418ad14618820d3d08f33d4d07f14e3bc6789f2661165f8b321a23cbb40c1ac14646477b5a0b44f86a8ba19e838832fe5348706d2fc448448a31c42a6aa8b311e594979a94f4348314b413e838c725214b27c8993b5349e85f92e2cc448448719292464acad226474858831663dc758bb24c20cab1290c711f2fd3d2325241cccf07a224a68b30966d83494d0f729a45c639266985f8d323c47c4789303d33c27cad14339c698c71564382b53b1061469184b0d2584475191494cc5d4b321a44ca68a695523c174712ca224d50519ce1aa2fd070d610e5d84390608319e39a061060fd6108705d40d4d06aa1e1448e92b13e1ac5988307341c930399aa2583105d1a444a5ac0827e112a6a3e1f93d1165f4354e721a1125588f25611f4f5292ca58427d2f2366b841cbb08e0843d8eb0a60ce21653a56069ac2479ae146878b09061a44497a11f5e40fc188638310873552d12e27c958e24341e86aa3a584a29292321e44f4691124bc8d84797a52869821ccf2b421cc712b1ee33c20c7183f84f8ae2b46787e8f8a71120b336c679030cf3dc8f88c92b17c7188924c17c528626a8112439aa47c9192911f54c968a30c723c678519c614e3c8ef39c17c354e70ba23c959ae12625c36c8911e232354a288c87e4384399e2565192946c39c18ca32fc4a439c8d92928c448a52f571)
(k 9 32 0x18a17e4589d8d504348b60ca796e348d70a22a64d85b92a2245999d0fe1de1de4f93d23c27c3488f16648c7589616e2551b0872b425c6a91b15a1fc2dc9d92a3d85b94621a17e458d710625c4487f06a4f451862166678ab12f25a13e2b46a8b317e254418d24ec3dd590ad20e50c8706d9762b53d08712a26c511071aa5584bc9f20e46c3f88323c13e08d593125181fc9f1b63541093b0be0f6458951120d2758ab14618a0605720c4f88b17e48c5986990653c9b87f0e66a8bf11e16e5d895aae2ccc48b99c628e51820ca18e618c438d60e628d390d725c18e5b8db0ba38cef1342a6398871462ccad0d504154d1b0871460ba35cb733c16e8f8d50c436c7b09f12e2cc4392317c0b31462b44f90e0d44d3ac13e6a93617f27ca991d25a59c9d92b10e23c1e55912d3dc1764399e10e7783d8a20f618ca306790e2eca392327650c8b93711e31d1b11b36d0305b8cf11238d1f1464ac4d9560871360d42794f35654c7b87b3549c89f039a3e5b83c88f9b6718bf08f3bc354cf0ef1562cc2ecdb28c21c6a8f71c61e45f8952b4e75c402540c25d1f06723c679230e74e45f81f88f2dc48d2b5c423d29103624448ac8ac9aa45c919432721361ee33e5b9061aa479230bf28c28c438d611e20cef5c46c4a29613024e5291132e23bc9e90b24e4ad8911f25c47c6a8fe40c4d0bf1a409a4f52d21a23c518cf04a8384f86912e1fd2f034c9b5c4584891453bc8990d20e4ac5351927a2aa9486946ca5))))))
(br 80
(br 136
(br 141
(k 9 28 0x43c6b8cf1a616e1028f9471654bc9b8b39ce1b667b5a1ce35c44d552ec69436ebaa7a8b92712b4542dc4112927a42c678b39532042a6d6a3a27a5d8c8aca45493baa19e19ed69de10b2869ea9a2761b6658d71ce2767788f93b15e42c4792730c3bd1504990e5984f4bb1de4dcc4a2e2a236d5f0c52562982085326e3bd4d25416569caf8cf544da820428e8eaaac49b52ca5853d24e35a8a82552b2c245d9d09596b5443a98322e2eecebaa382a6860c29ccb16e6d9611de55c8aaf227a4788f94d4a53f047a2e39c679151de818629b633c3496b2ee5f47599f23e644baa5642c739170811892525449d8a723e6d8b30db50c758369a6276858254db23e738914f44ad2712b4544f50313b3127789594329ab0895881a7a9bb0a14a116738b71de4d89f92f21e1ecaf89b14d097aa28791324657ca394b14e47d530a89674f4c4a1625659ca795b26e26c4f5432be8b92714d40c77823cef454bd0af86baca39c9e983276534bc8eb15e014488c32542551507929abe9612e636a4d88ab1a98859463d893522ec36ca988a1b66995b28e0745d4b336a102d289b11642c2050315325416e3a93729651c4a90f2f442c914f4af8858d31362f44f56107b53c2be29a2612298a9a3bc8ab3210e21e39c778eb0e635c8116e568a886b8cd87643c5bce7176076da89b0e71b649a7a34c8195f14f42c2f29ea3e2ea4bcef02ed5328e4ecaf9916949b91f2063bd4311d2861ec5e8b0b6a44d9d0cf16e32c9193b23e3266995f13f3bc8192b2c2c28d297d2561d5c509daea584c50a5a8634c6297529e4bc9ba2e0db50cb78e714d614be9c52be44c699514a521)
(br 155
(k 9 24 0x544698d70871ae40c839ce0a61668791310f34c5e86585e41c8b99e0812560fc838e240c6984d04a6190221c9187b08144c838af13d29434d210e710e4544b98620e5e890a4e94865902698d71ce4fca483d97a1ce93895a0e0864a89d12740c490939ae34c8a91720627465a8613d32c4f9032b239d0b0204c31c4a78bd19e2ccef05d87b274b710719e2083487b1a60fe4f88b0ce0672866191721c21caf12225c5b95a21e40c9b0bb10f30c3591f27a12e5e8a715e2941acb72062067385ea9e13f42c8b9431174ac5b89b2066586b8e7104206908812b44bc4bd152aa55c5b86d29a2545e9de13e40c73a0e3988384392930c3d917206628388bb0c333c4d87396e21626cbd08219e8382992e40c4ac2f4d716e45ca590314e6988392122e3146988fa1625e2f50312b30c5b8af32c09134c674a69864eca79571c47389717a33c578b711650c208b33bc5710f2420bd44c8589f35c9191f0d732c4f5032aa1968b8819de22634ccf12f2068389090339c20645c9896f032978794548f)
(br 148
(k 9 31 0x1b6c28c2995036d0f614a599511e5fc569475ecdaa7a22e4b896ace1668f92b24e2ae5846142ed432561d648d4b2766d8e4840b122ec939a5127614aba2e08a1b6408e71d62dcb794b18634ad68d354c22e57c7391f4f4ab93b06d5ec939672964acd2b2250c438cb23e2dd632de52c6b8a72ae48c41c9f1d634c2051331e51d7955429ec286156127655d2d23e51cd292b12b52c47c50d2b012ca89f26649dbd1550b19b659d432662b4ab92f28e4ad8d1330970db5bc9994f2862266294b24e369b556469427d852f41c958c6baaa27ae08bd25e4cc93afa1022565e9271ce614bca2a4c42864ad5554422ea190721e4b46297d22a5e43151f2622dc939514fc1d635d532b60ea9596b3125f454c958b725a8392312b44c4ad2f12d2cca389f0d31026448f97a4c4998bea966348ab321610f68b83a9272f4175792b20bd1a6e0ace1e43489e95925a55cb30cd8bb36c35c678694f44b4eb266c288b94b2b2bb86992715a26c599861b67383c96e30aa88af8cb1ce59ca894b15a2a2be9793322dcaba7ea686b89ea265bc4b93b2664bc7390f16e714918b98a6226a686bafa1ce4d95b13d29aa78caa561ce53479029314c286998516e644958c547c47d5924e54521)
(br 169
(k 8 25 0x2f4d70fe4790323e29423cd324e1c49586993e10434c9b08f3bc49cad15e0972263bc9589f204c308f41c29a2592f25657c8991f0be1048389b08f2f45794604b2f4b706b9022f4528b715ea788787514e1766b9ce096628618a311e9d84b85e9ae27c2ec8f09b3ac818a515e07b35cd308f12625c3483b13e3ac7788790b10b35c5e8da27a594aa8eb45c4f47593312e4c54d2dc1b41ec491a6598698d718a2dc9d8a51c413e6b95a09e8da62a0e176738778998c64ec628b72562f4699863985b85185d96e23c38986306369210ea45c9d)
(k 9 28 0x1490ad3bc39c1d441d491de2445786d36c0a33bc633064bc91836a2625443d0b0e262cc315112a5b821d4933c4acb28d6ab2968b79332b25254d2744fc23cef2568f840a7a322524ce97a1de2ec7592321641d8514909b1a642c4f88b8bd44ca584792a20e778cea5636d6f206cc830cef2be50ca787f13645c8991f1ae13a2044a8a5286658b713f3146984d97a27e9e847a463991d149030d650744093b33a6546297929ab792d3124f45e9a54c45e4569a1332634209893225642989b2ca14d4fccc9652764b4998a325e644ac93117a1a69e91e2cc81b6a0e724e5649d92319642c878a69de5244f51f2563146dade475210d2678ef06a4b43383686924c2b45d0ad074758c493a10336d430922944f89797a15e33c5d9030ae25c839860752b41fc958d21242b8a71b621c8191534c0d6678d717641c398970d320c5785f0821343a87f28c4ac30c65a7a41c4f820e45c814ad651554548989e84b9511fc909152b22552f0814c5a50a792f21e52c8a90307f29c4b8cf2042863495a17a8384d0ea3d82544383a8463487f07a084b705311732c6787f10e6942049d13e2948382501d13a2284087a19e25cad06b3bc1a82b96e1042683206d1a4909362441acc1aa22a29d95f1962ec23a4a9ae31a6785da9a45c0c9030d691721c65a5a4c421c2ec7f4f43a832c451ae2943991d48443c124d722e5349893d0f48a88b8698c327c678ba10e0c341cc197716630a8787b22a35c43d21544988a52062067787325c41c23a6d8d72ec0d6439862b4528630ef33c4e86192a349022dc7118a1d630c1765e89735c2dccf18a54427c818cb0f648d211a61a6878839de2065649d8a8a7e22ea18ef2429784a8619025446991312d3bc4e85e81719e368922ea1244f9c52be43cc2819246595490d71d6a7883a2a2664ec919130bd4f53123d61)))))
(br 148
(br 86
(k 7 16 0x930908f64ac25661aae63c7393e12130d3f14b28c1ae909361266584e84ea2a30a2047f0cf28c9f89b24213c20c732cc4b9ae1a4698e327623c7391720e50c4b8b718626cbb081121614e890731a6548e9152f2644aa93d26293860c2589b12647cc31c63dc8b89715e1a64ac438af1ee45c4993e1fc27ce70712cc8b)
(br 147
(k 7 23 0x24236c6ad431a15b42dd5714351ca989f21a14330a8698f2a6a892f09f32a2dd310db41c2d6c29672a696827a65b1e51c8d93728628cbb865a3e54c98830cdb1962426b91739c43440a5e0bb4348b93e1b650c9ea0e2f296883aaea68ac95126e45c6253d14e7148d840a622248a89f20e9f89e95115527a5b8c299e4c46d10763c738d31072dc6951f09228c52dc52ae4b4daa9a224625a92364bc615590834c436c8696d6345355106a454bd)
(br 196
(k 9 25 0xc295f18634c36cb726227a6449583f8e22cc758d309230ad08a6a62a2867844cd719e6584396e34c204cc9ee14687815f50c758e727e33c6ba7a6584196e2cd170e327c29a5b8cb05313c969512f434c5e8b71ee98829a98a8a97a9603d11721e2dc2f51b15c3c8739c625697a9629e8381f12b27434c8f26c54ca8859afe86836cbd10222c24c4f8872422f45788f1ce618a7166236718408bd28c2f41a8fe0db46c4f52b11350c39d1725e0fe519960571c427c5b9311a43c88f14a0b41c46d0b717449089a5e43c91895a3645c1788691e21ec08659c66986b8350420a44f4cb14634c9b1cc20e6d8672562de8d8a32b61ac5383a88f13a7583399e0c346c758bd0ec598619c617a4986784996e29c5989b1fc41c6d9ee0a3484479ae11b1ce44d6f12b23a1d8958ce27e8684da5e3ac5999619e46c838e71d622c5988125e16e1246585b8da204bd11e8b89592f13e55432db719e2bca393f21e38c7581c49b46cc0ada4b845ccf14aa88c30d750c710c624c5445d3320fe33c9e8972424bc2866d9ce3d83f94e22e434c285925e3388383f996c783888e0a532cb3086b024f832d435b432c0d47f2f44bd2d0259966984591b13e2f41cc7f23c30c15c539b6434544cf17a3ac2f84342f8150c638892518418c311648c4987f0f21c4868a50d327c599360831b6398479d60ba4d8c30790b40c67189b0ae24c6913d084534a50790d40feb989323a38c65a560711650d03497a2489d2dcbb)
(k 9 22 0x4f8838838da3d8d725e30c4f87b1ae33caf9b645c3192d20431a8389f15e4ec618ce34c27a419372f22741487131e24c3f96e0250b74f5072a25b53f0cf0c36b44d8d30fe46c8f14b06310e30c8111b6144583f8e60ba5b91528c6141025d89e99e5193722e55c6193f2cc102bb8b30f636c6b86dafe2dc4f4cf1ad30c1751d22a658408249b632c0853d1ad6f4e29593225b4da9a501a614969152244ac698108730eb1a43696e48c45c89a361a6678d29b60da838249460520dada86a0baa8841d171a66ac5188f10754c7586590714630d2d14f36c9b0fe5e81cc6586725e3489b1a4898cb1ee4545d8fe2a64b8a99260e24e8578f722c1c4659020e25183a87123c0a4838711b431430d632241143f86d22a678a994b22634c314cf0692dc29489040b5a9786d0810da5189218612e97966868654db0f4619b538a2745e86d05a5b835da525e658050db1d446d8519e08abe90d09593d2dc50c2ecf728c7189e85dada8d8d299622ec28520e66152d1129088f850d1b35c9f89e93723e87869a2e27c46c979ce33c4f4448d30a61c45790d19e20ccb12e28e1b622650ce735c33d531a64bc33c9b8d743c35d1713e3f8698cb38c39cbb95323643c38893146226758c313d21a53c6193134c71823e8794a1d44f8e713a26216835083174439b65b832d13262434c288991b21e2bce325ea882366b90d1a622e6597a1864588b95521a51d430691165d8519661965789f0bd1b61e48b8eb1960732f4d7176224b726c45c19e32d5f1fc718c314625e86844cb727c27c7313f21a4585b85b86ba865d8cb0b72f46185b92325a5acb3955664db0bd2a63ac898a30f2274388e318636c5bd0d13e1cc9b2ae09fa866d91325e55d5141d4d))))
(br 172
(k 9 28 0x28c4f96f2961cc9b9a610625428cef0d327c678868f6104c30c34fc4591727a4ac53c9f0c351c9d94b4bc1d8490e619e5391715e18673886a3a20caa92b26e818518d342c50c479d62cc50c50c7536c23c818e719e1a49d026cd3256978eb1ce36c4e89798633c348a52ec54c2061362456129e4787f05d54c1a91f26e49c54d5107911290886a569797a27624ea691527e45c998a7a3e21a9b844cbd0ea4493d10d26c10f254c339c45d1d09b3dc3dc6198a1de8589689ba2e7584ed211365841093f2664749693d06a6d8869171ee3bd2b05e8751267785e9b627c4a88fa1a12d2f54d22a23c9385e9ce1d623d47137474484f755c30c36c77a9a55c1c4751ee4548b82d2745343493d23a4ac5388f1ee1b67799e0ef2262556114506b29a69915434858eb1ce1134353710d1b6678a691510e43c9684d8ea5e85ea7a1ce53c778db5444f436cd326ebc8898871764e82989b2565948a8438d22249e87308f17423ca523e4744f8478ea61821aa2ac2624a78959de5444a93d1454745e99d6452f2dc1863bc969271064546984b87345c3bc50d1722a4dcbb1172769589b9151a629a8b8c60f62bccf1d747436ce72dca49c62aa13a9393725a22e14c5553d1260e6b087110342c254b71c65d82be968bd28653438d274f48690605d45c9792719e2ec5e8ea10d5851516b2c629a9e90d47c2dc5d8931862952108b93a48445d450b0a8a484a4867aa29784e86a1745448b8eb4dc25c5b9c616e6189793b42d2b0f720638c3a8499490da2fe5850d15e8b8a299e21c38cbaa6e0e31140b45d2f25844194921a22521474cb)
(br 52
(br 101
(k 9 26 0xb310212e6d9030ad0ad14e15a7b8c09ce35d0b2ea5bc204568675842f48d94d12a23a8f96e0ce47c6ac5b8954fc3188b38c35c5b8be0d72dcaf1490952dd3707315e25e6d88b0be4da7a0ad1ce9e80696e3f85b8bd0fe40cd313d13d28a6d92b0b2084ce90d20662839c7b9b64dca68a513a1ce3390712a30c3a8591ae4340926d9370964748a94d28a2742c90d2dc71256c4979342604ba9611761768d8ad2aa42ca494d23a14e1cc3d88711647c5683d13617c2dc9f92e8b94b16614e5348ba0629a12e8b89538c2dc438bd4541225e8750da2ccea8451c646c18ca6a2e1c4628cc91b42c2449515a6145853b05d15aa491d4f44ec07d1d00faaa8b9490fe03ea6a1a23609e8b9611762bc9791f13a434c28a69ae0b2b78bca6e23a16ea684b17abe88ea562b5215fc59c719332565249f9211494ec9b8859374c44c4bd1212741c50d1312061c69090d534204ad49c2dc869372920d0a4e9e92121aa68a290d47446c8690357c18c8b8b326640c86a5e0e234a93a760bb49c57887106474b094514e91822c7f0ba2f413cb722a5245984a0fe498d09311495848e90d314cf)
(br 131
(k 8 20 0x2f41085e89221ac08d723a4542dc8a90d55455495aca1c61cd3d0c4a5a13f2dd792aa2e8868bd26c38ccc8736440e62e90d26e628778fe22e614c08870c32044a8969ae302628e219e1ecaa8314db12ca993d1760ce4a84aa9a1de5e8491b46184aa5a0da2e94519e5341cd8511b2f44750d2dc30c6790219e2f44a8d70342f47f22a23612c6790d10d36c4b8c314d54c3145ba7a26c715843bc6b89e986a4829abc897a7a524ce991684aa871276315270a2b424748a895b1249caa93d16e45cad)
(br 91
(k 9 32 0x2f46b93712e26cb38278e31743885d9b617a484484e31b60f24a84a8398e28683885d25c50d1507c12c1f86312a3dc20cbd15c12c5e886a8610826c730a2ac24482d0f224c0485d10e2552f0731b61d82582c8e24e82089b1122744987f21a5351b04b04f0963d94f2561cc4391b12446c2783c9761c64b843986092a28908e31cc38c2112f262092c48592f42f54d4f42f5211cc358ef1ce4f4898399b61a6758f70730b25d82f15e0f24a85e89e0a63d91526e2c25349d0831d430c6d92e1fc25c698db1c45349686d23a1649091522435c0ba3bc731ce5e82e9b64349b14b1767181b6c48f61ac8b8a723e3dc778e725638c618791264544487f55c1d4398bb0fe5142285921a62aa61453bc3bce322e13e6b869a3a25c8a91b27a2ecad0a69c60fe21c449b62ec418718bb0fe34c8794b0ba498d2a2a6784a83884919ec491525a684be8484969b6c294d17a4dc4f4aa91533a4dca692d5e44f838a1a2b527)
(k 9 41 0x1271de408f720625c5790b1363aca183d9c61de4985d8238228ce2a68f86b2044d811d2138c204d701c4811364f9030d69b820966286579271613dcd312f39c0d64f89217649c9d12721c6992644c3c8732461b44186996647ca388b14e2bc5d93b1d639c4a83f14a14c6d94321626c6b8bd131624b28778d321e51c5d89b0ae1cc4b8a51164345e84912a2626ba9a14e33c4d8af1ae4c4210bd07b15e6992b1de2e86d86d9a6aa821c67a2e3bc9590d19c17a45cd727e4ac498af20638c758db19e9e85346b8ad1ec6986d2ce19cb293f1de25486947256474aa856b229384344899e43c908951ae22c3990b1d650c418570ce19e4395f1de26c528e28d834c870ad1663bcaf11633c2789f14338c50c9b0ae25c33c9388b13e2f49e8ce0cf3bca985712e4987184a1a67584393d2368590d25a618584a723e2bc8698a09730c5e9152be09f2b50b08b18a27c710bd0e23387f19e11330c909de14d2b4988bd18a938a694960557))))
(br 196
(br 64
(k 9 24 0xeb05991d17344c9895a4ac4b90330c2c25cc7391d1d64acad22e439d6619ce1fc2b8f722e29c33c8714b35c33c6192e25a9384b5212742b56f4bc11ea18eb434256778619ce1fc30cb322e29cc290d0ad25e6baae0eb12c619b61861de434a328a45c30d532f49f10e4f44b87f29e21e5e8db25a1d65390d24644c8188e93d39c1465d8e234c8b8e60bd1cc0b4c312f23c1cc5f0bd14c28d0d22e3d8474c31ce49c2b87f14e25c869031764b4958db22e34ce314a12711750cd700d4d71fc8797a1866783887f08712730ccf0674bc759460b32863d8830a328e538a527e30d0b0bb18671835c9724e434528bb1d638c8f07b11e6988e8e325677a362a212d30cef1431fc5151b0871ce54d3f14535c5350d08d90e8e88688991b3bc8e8ad0ef36c9e87f13f55c538d71d4544b290313d4b5270eb19e8b88b92d256604758e72f5070e7073a426d81fd6f4bc4851d0535ecc296715a0d72466da5619e8684b94d0e67184fce73ac01e6d8338c31d646d2b41c8192d09fa364348392d15a2427192b15f4752712f2964c44bd5f2ca4b46789ea4e44cf707308f1ae5844b907236438cf45c29cd307f0a623c6b89329a0e25342f25a48c13ca50934bc898a2ade0e29589d11738c568c342ccb)
(br 4
(k 9 25 0x26253c24240d314bcaa897a867044a9ad1de1d63bc898cb1a636cb708229a83832ca9a0ec287789d25a51832d3112225432d1323a1043b09b0e22791e5141c4a5076274114ab8b71963389507524c15c2d0678d31d6a689514a3c85d8711fc23c26ccb14608f1c4c30f20ea5782d1344bc3d08207551caa91d28a3ad7508f1b50d12703ca0e96847b0247413e8699918622d3108718c2085d12419e274af8a320c3f8931160fe3a8a2aea2444385d4ac40c45a7a0a698634d2109f5146592f20e4acaa86735a4f40ea2cb320ba1643b092474598910e25681865b92707f36c4aa9a5ac49d431223ac29a96a0e25ab292b1074748185ba1620e919170b709f26c489a61555346791715a4ac5d847a06658679467184f4cb1463bc3bd070248f2174438751ac19c9b0fe0d426c6d08591e1d43696e4acbd08e9172be5bca39034ac939a12aa24e54c33c713420929790335a51c8ea7a12b4fc779531264bce092a6644acc887525e6850d0b710e5185e9270b3a4e9ea9a23a14e8390325e9182e6594d72f44986d08f30c578eb14a0da4d85d8c34342dce30714ac294368c3555310871171763c84391616e3f81505a22e36826c7924c18c2c8b31165286b97a08a4e8128710fe3a83894b10e5d49789728c1b43d4851b)
(k 8 26 0x1c636a2aa8da7a694bab5a19e9195f2da17aa982d2ca10b45d4515111734257c65a8a5847b8a319ec28458bd49c0f29ea9a0ae0ef2f43c91d1cca6a5e1030732f45989f2463d85853d19e1149198529a498a69060b4750a69271061e419d4520e24e8597a25eb38d08ad28e4fcc08cf2c28b89f0e221ed68e32aa22e459231de4783c93a09ab78751851cc258cf1760ea5192723c3397529a6c423d9108f1644184911617a0b22dc1a8e6246839ad1e46147113d075a2ec28ef2a628c8594729a718d6850c6d23ab0b02045584318ef2562dcc099125e4ea5a02591e11e2dc538931cc7782f09aa29b507a0d427ada8ea5841cc2d14a03d8ba479361b51d4194c432248c9797550cb68c8aaa1cc818ba86d684c0838ac210633d2b0a297a30cb08254fc33c5782513e2264792f32226cb0a622ea2623c8b72565448e9268683382e91e20c598751de26c1796120e13491)))
(br 64
(br 101
(k 8 23 0x5347f276a8848ca68e21d89dafe29425c3f8ad4bc52c1d8c60e71fc7307f47425835c9728c434958d71ee1ecb283fa3a47c9189517a5246712b0ea4992d12b3ac2945987f25a24c5e9762265191326e4c45e8ad39ca490d25638c7b87b9761ce9d85d91e0c64eca70c348c39c4b50c38c5d4e715a534998f71ae8b88b8cf14e8186194307639c9d92f0a72ecaa8a1a5612121d1d0a6aa24ac6714945c27ae0a5a2b44f4a6852a9e38c958a70be1fc56a629387380e82f25c518bb14e24c27a3dc6d9c51c49799d25652839ca538c19cc311218656a161ae14e5292f12638c8587129a2b4d3)
(k 9 28 0x35c21ccf1ce0d743c474a1a4247847ade1ac13c9f02f89f0eccf0ef24c438258ef52c4acb32b43bd1506ba8623c67a3e21e11e5d92713e13d0b1d607624d0308f39c2b4878b31ec4b98609699e5186b0872cc758519760d721c3d89393e40c738b312e618879434341213bc8990f22a27cad12a4348f85327a3dc8b851cc32868194f0d73ac51c569ce1fc8f4bc24211e9794312f0892b42ba4e4545350312e61823830ca31c48722e206758b08feab83ac4b1866d81ac871d613d33a39ca330c448592f40f627c819862cc4e86b12b28c9d9130fe24c8b8eb1c61867384397a36c3bc970bb29c730d329439c29ca19b61ac2e86714a17c35c7111240c958e31263ac438ad0738db50c938871d611e718ad2064acc3049cc314e53c5992b1b621c56aa224c8b8a533c30c2b4cf57c17a6b8871d638c598e715a11e618a742c2b4ef08191e2b49089509650c759672561cc418b322e0c32f4d71de36c498a710e6984ac8724254c8691d0e72ec2f46d8e60e64980e649d9b54435d431a636c8586730c484b093140c544eb28d1b09f06719e4bc7b86794639c4b50329625c8d9de06a3f86193f11e5d89794e36c27c731d61b66b83f86199e3d833c4b9861d69d90324e0ce5181914a12c96893a864543f839c7513e0ce6780d8f649c8a97619e6b9990e61b63bc959152064b4738eb21c3ac3394324657c478952a621c6b87e38844d4530a554c091d1c652c7b87f1463ac9e839a0635cad14319e8b81a8338ba98621a1aca33bc938eb2f507))
(k 8 30 0x9795745cb720649c6d29a32d2d20e0243c897236694b68c2aa20c295127636aea41c9794d514c88b69516048a83a85d0921e51d06d4f40daa88c52f225a4753b2da594a690767443c3c93a2c248827433d0d26eb096533a5343c93d2240f23dd851966744790322e29a868b227a44c595631173bc4f90f1171248f92714530291848a1a42c19e868ef0ba584a290713e21ac088925aa6814a2a674bd14536a0b44f8b721a08ab089d1c60d4368494c4114ad)))))))
(br 72
(br 134
(k 9 34 0x731ce16f09e3998629c29cdb13e2ac196a6b4a0e28d8b794314e34cd50d50e725e5e976196354af0578420e227cd545417a5d8aa95e0565289791e2cc7786d9ae14a738a70951de2bc3a9560d23882952f2ea1043c85713439c9f04f3553904f0528e28c89f0ea13e268a88c62bc154bd1de314970188e206234ca19aa4645b531081a5e57ccb0505616b53f1552c2ca81a4715141cd750d51a6282a192f0ce5d4af93b1de464a29c118aa58348699aa8d838aa207a27c188d60fe27c4bd374e45449c8f215636c388cb1394bc15e6a90718a3bcba8972729d8288f619d9d0030420c6388b313e268988a0a5e4787b88f26e5e88c8819962ecca8891062cc3988393e19c40c8f1032627b8a892e5d42bc3d8c325e57c4f8d30be19c59a96a689593b087abe1ce9d917282978d592f4dc534bd56431c13c41caf32cba84bccb534628ef11529c15e6d8731de2ecab10752c4b89f0d30fe50c5789713e6a84cd191334bc818ef1c646c8f5fc4b29a43c9f92b26e5d4545392f44991f27618c7589b22e5ec719032da57c23d4309b44c7788b9a63dcac829a3bd6123cb694320e474a291926255c5848123e97857883897042a686217a5d43c8f72b273841c8d89a3888f87111f23cc50af20e15c408e31de39c4b89310730c1c49f14e34cac8d20d205f1d49b12605326caf2a229c4089f11e6aaa617d5648d88caa650ce499534a0d2ba8aca2e61460cacada2ae9994b22a0a208b355595449b89d0c2ab2a688c97a36a2f2186d099609a478d29562f4ca89f19514e6a8bca2a29aa8a6205a0e4ca931159474919172f22f45454d0a8b42644511595d48d8896c40a2a694f24651c449190e23dc8b8b5975564898baa5e2a28aba20d7a7255c8191f11e274bc9152a2744a5933186c8834a766544f94d5540694647190f13e2f4a791f042a69031ce6b48e9552044bc9d89d22a1c4ca828a9a2048c8bd41d27)
(br 94
(br 101
(k 9 28 0x1ee1768c8bb45cab93b15646c46c8b98e1ae4b94b26627eb18d31d61ae52c21d3f09e2acdb11711b31d031172c2baa7a1eec6859d2f4ac31d7106b94d2a22cca194f4f4959411561fc478c3276454919034e43dc3ac8189c8d745c5451907f4ad3d7044bc1d49b2ce8388b93139c1740fc5c4988ba4a83f9060bc2784191e20eb3841c5d5d4175030950d74651711906b2a22eac24ac44883883a329c88183fa5645cd30412725984b88f08411e7b91b25629a4b8e720e5284788182ec4f45c89a7a07c31d2b26d7f15927a2324f48394b2be6c4d091720627a98a9a27a4ac499a68f80ec3fa362044184b91e2323197528a6780510824c4c5acaa085a5f42ad5121614d1748109593d2fa31cac91959442d1729a0baa0b1204209aa093f3425b4c49596d430aa692d4dc1749cb8a2fad2816841454139225415d527096a864e4b891f1275d4a899d0d48f65dca084118645d4d16624e5bc5bc290952ec9c9ae2be0a4970294541fd8511527a9884a8f233d11)
(k 9 31 0x2b8c70a698e4ac9b156164a288d9631fc254810813bc30c2f1433ac50d370279b649c759120fe18e4a8b084493e43c8f8e7254c711f5c446531534dd8b0b4a05da368cb1e0fe2542d0951615352f040d0731d370d754449c57035a8658c6314d14d35cd31532064eca38cf44c12a41c27a9a14318c6d96b4e413c5d2264d869815ce72264da8a0fe25c9794508e15e6989b1061784180e92e08481040c952ce49cb88cf12e8d90e23e18c3f9192f65c4ce85d20662ca888ca6255821e4d8ae36c1681369896112e2a83d1a64544398e0aa5585d0a22042551323e20ca8a223d8164d709320c26e1b69892f232149361ce4491342c4641e9531762326796125e14c8190b1360d24a84f10e20645d3728a2ac4f8f71ce5982c88906926c0f84f10e12c678e713e31c818e613d1543bc22e77a7a0754bc9c897a362069985205146c8a91248c11277a261374e46995e16744ccf04f09b45c7792325a21c8a895272174ce9ae1a644d4f1233dc23644c9b1ee33c4bcef10e25a9da0eb081342b86619c838a69ee2da358875040a4448222825642e844a0e42c8d93d46444c8b13943c2ec7b95901ca364aae22323c8464ef09546c9188c9a653c2acd724e26c8590f03a33c73aa20b09630964ec3912f4648d91f134d09710a25044e406b4e52f0bc4387922425e8c907022144a092a2725988ca16c885f53902465405e534b18b32825153d2262a82522a22c4181109f1e44088885a04a1e9910e6156254b08a228a455390554642161029787933a0491129a044268af2c22ea6221620e074259170ae40c5d1994e431ca508939c30d5905d3bc1744dd3905e45c6b8ef2bc1124b99e27225e4a9a620e7b88c95920e4f86190b10612c41d1b1ee5c48baea09535c838d30fe39c7b8892fa564ab019d394bcb31648f))
(br 74
(br 136
(k 9 27 0x3892739c29d0b2a24f43f8a18f65844d9530634ac2ecb386395618c898b327c17c9e9a922620c318a715e41c4789b2761fcb388b40c21c559de0872ecc50bb1e45e46a46524e18c1fd130c74c450d610be0f66285702f2ec958658a70cb31c530a712b21c9d0c726c1cc418823bc18a638a712e1948f8813528386388b24e4c432ca725e17c878af13635c3d8791de1544b8ce0730a62cc7790703a104870ca38831c7b0c714462869276a9857c438e21ec1c81b27c2a2659566d8bc9a911d11e674739412e2454c295652c4f5310f21a41a4712c24bcad03f1ae39c458310f215aa98438d21ce6582b8af4ec35c7b1d60974f4db13e1de2b44f8971ce42c62a0621e534659360872b52b069052838739031de41cb089b11655807e10c630aa26c7796118e2ac278ca1cc3c9070ae27c4118e13c1d9271d650cb091d20e32c8d90e5446289b03f10e4b88b0871fc29a1947394336a584458970ba054691cc3d9710650d625c6313a23c558791c4c3)
(k 9 31 0x30c41c0e43f91f1ce57c4554332c2a8659360f2628d31766d821ce72b430d2b01284121c0a8e214309732cdb15a18895a5a3bc30c8f07b83f11e8c8479de34c5d9561865782ad4d07b0e29c8630516d4578b291e0c74e45948f0e26183183a0659869c9410e23282886b9071964dc1484f1de144691374b42bcab0ce0a24795121c0c481043ac24ac8b91f175464a89d53424c43881d0820445d86510705466589272332584d09310ca968319032b22c81ec7f1760c48b8a70ae9781f8cb20407e6181c90e348ba0c71de1893f03f1a4c480a90e196319172b53d1030cb0c6a0851362684988e3043906196448712aca880650e254409174cb2621969c87925e6d822c2f8e2144418621de186289171b61641885f0ce15c3c95e15636ca68e356405a2885d21e45c7b0438ba4f48c91f27618921d392b22742ac30c630ab0c430c2242a9561fc438d6a08618ab54413c3f95e29a3c8720ba262558779865d4c28870539b63dd5114d41c810458af31c4393b0cb4fc3189708710f20e638570ca204c58e336c4fc878974dc30d2b0ad3bc8b8d222e18532c26d7b25e2ecdb0e340c478979de27ea89ce1890d243810eda834a72104c32be2ac85a8219c3c8a08e22826d8c884a1552b49d107144155b11b56842755103a2041021ec4388f09e19ca187f2bea08630a2624ac840aa245c5d6b52704dc81a4e2bc8b95141c7393e1868f93e44c778e35048c9a114e35c62a0e144478812ca56435d312a222657d6119123e978a6a7221e568839ce07e41c1d8eb2b2144628d323e40c4785f14e6153b07b5c42b46310745c1661a4c30625788f88d98e1ce40d4d1b6206698510d323cac93915e5587389f4b553))
(br 64
(br 86
(k 9 31 0x1034c53152ce72263289321e41c7b88311529c6785f2ea61450d612320e418e3f8b326217624d170724ec4f44f46527631850d615d46788390f1ae31d19141614690e71431a47913b07f45c8a95709e1cca5823a06ea840c738cf1a5ad05d1ee5d429c795c42620a740c691ce21c87b8261445a4e14ea889e8d70c31ce5c54314353450d410a5abe988bc85611d21cb315335a4dc20d312e252d0b16119e8983f8790e4a88aaa4e8884c5170f230c4991f10b52c3dccf0ab35c49cc711e0693dc4188f99e29c47a0607e40d130652ccd304f4c319e55c6b88f20e49c978f72ea5b48c8475e4a88a89ce2a2088b8a8a0a4d094105d07ab085f13b23e50cc288b11e2cc858ab1ce754b89510a1a7a14809194ef11910e1e49d081a9a624aa9610e65c4a095135a0e5a91331ee5346b8c71a659c4392f20e474ba9510f218e8c9611613bc0f2328520d21c83c93ace809e5d85d0bb33c6b8b321e19c2f8a701a07c088d20a41989d1ee754a88792e22c8444aa8f21641d)
(k 9 34 0x14d382819552a247ce29153621647180528a044a68698c73621e45d9152da514b28ca3dcd0832ae2bc91710315614c2e8972e25944f8f70f238d31089a224bc2cb3a10e07433c5587e1e51b1510b2ba8638cf4648f0831030fc738f60f63483110b24c1a4329665840249e8bb0759432e24b4d691e3dc1087f06636c4444f0e6818d71115d4194e708f19c3c89d1260c43485210641c40c758bb1a64643f06236c498e70d2538b88b38b794b36c6786da4e3ac7b93722638c1ad075e4418111a64641d5510db1114f4b335a2ceba859a562ea2a22e8b214e4445d99918e0e85346525631c2c9162e22e2a6b422e24749e9071d6515030650ab0741942922250c9393d45c19425c5d27a4440ea820148d6888db0d212e2c84b82c8970745d1114ac3c89d05d29ccea620a72860a669a7a0ea19483896274b682d19e2eaa880847519e1c83288e1442a9852e246434c5d0296b408ac26584784bd311b6544970a21d44f89306217c028112c20e41942913a11e2c8d706d85c50b0fe39c659550226645d4c4d68bca5a0650ba9888f25a41c1c8554441654509f5445e57502958432c8888ba966986d96121ca70a711e32ccf0968a7222474a8985141534ba8877052705d1e4d5))
(br 67
(k 0 0 0x0)
(br 44
(br 184
(k 8 21 0x5acd340c1062a68f8a73541c8973dc288354ad112274538f22061eca512b30c6282b42587152c5296610347c67ab23bc1aa448ab96635c8589d12e4ac2e8ab14e1c4778c536c6b8e71c62328f8d514a45c29d4318a6d8eb2160ba354858d328622a418bb18e7b8538f222e14a678c717635c8f8f702a458528af0db25c5586d9660f47b0cf0fe0967b9430f2498678259aa29461a066588d8678d517429c2e87118a3bc679511266d88da321b696b2a0d53dc318b32723bc8d8ad23c36c9f)
(k 9 26 0x32c41c6d8cb0ab3544582e926a08c514e23c1961c5412b25985982699e5681c4478b35043c90f342528658691262b424cd54ac8b8388a895a256558a50f220e7b8512b20f26a82cc4d28a58c8c8650650bc4e89318a6d854c134db504505892a246496852a560f61c8510ba46d6764450c50c93825c71294558b31272b4276a19a615e9e87b99e24620e55a56a097918a818478a09aa1a44b8c527c14e1c5312b22d612ccb15e34c4991f0a26d8ab46c47c5f5312566752f1175d4565650696544b4cf17968412b4c4692b25d4ce965342b68858d34741aa32c6389f42d4d0d34f444c4e52f0d357c1754d19146c4b5a123c0d23553112622cad09eb2a32c5358914a1c45598d36a1b68f9c513e614ba91d2ca4b447a3219d2728ca0e1960cb36c618ab0cb40d0b19e26e8393918f1b62ac9fa321d639c9c90320e20e6d90b1193dc31d7b1764b55313d10b2946791f1032ac4592d10344c8f06d9862ca8c8a516642d2b0db3540d69791f11e44c134f704b126658d734c41c678d527d410a089e8db14e194694e4ce9a10a262818cad0baa7a51462955236a0995117564274db34209a4b5313bd9908c8cb096cc99524e2369e9572862ca8395107b99e4ec8989d2b4e097519162418e8d833cc741c9388392d2ca20e95a7a55ca193913f33a2b4baa5e332156464cb2161ec5994318a6da8220e5049f0678e71a42699d0cf5d4c495932a7789594331244cd514113a294a88d5685ad))
(k 8 22 0x1232c5346a8cb40c4748c98e1961757511907c52c5d82ecc75344b95312340c32c930d547d1d0c61e48585f1aa2ae3f96b0a643c8f9534ac2ec818b350c47ca894a2564dc8f85f15cf70d508b8d6678cb46c1ac73845d4b19e57ca794340c25d2b1aa35ca897518a29625caa96522a8fa2209335419e658d60ae19c6a90f1ae6183a8c331c26c710f71ec1aa7b94a2ac8b1030f24447183919e4648f8c514e4f82ac1ac9f286224713bc3547184b0739361ad311062a67b88fa2a13652d2b1760f6544970d527c47c4c48f9aa5384452b22e43c918bb23650c4491f2966b86599e13b5848d94d26250ca58bb46432cc50ab19613c4d8bb2325143d8e32cc0d32ac753bcdb)))))))
(br 144
(br 86
(k 8 27 0x1590b25c418d3082069a86108e61e43f8a309323c4e91f19616e6385b95e06340c7b07b0ea458459ae03193a164a493d1262088f28a0d21d463879084c30ef12731c871616054d332614c89a12f25b4a493d28230c4588713a1fc1a47313d18c3c81d1465c4951450c324c348cf4a4055254b71de2fc6b9031a612a6184ba525c4458a31c445c24c752ac0f4498a703d2ac0f48b0690b247cb093d1ae0fc6594d33c4789508714f2fc6391d1061681f8ea03ece83a86228c81)
(k 9 21 0xa18e6314368a5a263bc33c50c2b0a740c6b9462867b8134a325c2fc678c513c25e3d87a286204999472524ec71a5609e4194e23c458830960741ae6d8a20cc1cc5f0c62fc5184780b44795e0ec148e617e3483118a3689693a1de2944585f13a6043d07187a52cb785117a4985e86d25c50cf72dc35ca188323628c57d3d0c530c7186191e0d28c91332c36c5186b96e08f9ae6584341545135cb75c49e8054b76a42dd2703b0f435c2acb72f449cc706b8aa31c288719464345e9470d24085b8d71262c835cb71024781e81e97d1752dcd70d716465a5e2c21cc0ac9509336c35cef18e1ae4084e8a621e35ca30bd23c33d4746c04589a1cca330c4986910213623cbd09791e278898b22de47ccf0c360428c9709709e6388d9062821ae319450d71ee4d825cbd1b628d0b1c61ae69996108108478a321639c6199d3524b4cc949302a3a06a686783d84e8d25b85b88b26c9588311d1ce5287389e23a8190326c328f718a3bc6b8cf05618ca584f1d430c81015039c511ccb72b220418927096558348319c60ec298ab13639c3991d106314618bf25c3dc2dcac91d11d5044d99d1c6738c51a60a21cc409ae2fc36d290bf584a3038c4f0ea3148f82798e1b4b74b428c318e30420f43a92f11613c6b89b17e25c368c713406b4744b0950e728c30c8b2ce2e25b8d2afa29ada83496d5d45051d06925cd714b0e696835ab20d2a28a18e718e5f4a689512e9e8a503da3e30c6b83d11626c5b86912e1fc25cc720c2dcc532c47c81861946274678ab05146c204cb10313639846c638ea32ca523c71))
(br 160
(br 40
(k 9 29 0xc72c20491d428c8111f524b881f8e228a86827b3a45493a8e09ea68cb0638ea36c8f8413222749f90d35431c950d51641b607446cbd2947786d9562c64985289343426ebf9362364dc9514d11b20eb6a4e0951655310d09a1cc22c7528c434948d52464b49390315434c6789519649c7110e9c87b8718bf28c1e8592a631c5581d49cb5a9384392a24c1165f8a48ce24c8d8cb0ea4d893a7e31e49caf05198649cb09032367786a8ef33c5d49b8f718e54c4d89327a254a485904285a3a1430812fc32c6308733c2ca06116268678ce2dc3f9391031aa8682951f2c24e4868f716e12c5586b1366d8a49de13a22cc70cb25416e9c87f0c640c398cb0a667426c212162545597a20e4344d8bd0625243f8591a40aa33d3924d2b018ac2628518db46c0ad2b2924b46390d1561540fc4f10e0c75fd6125428c311490f43a80e89a18549c9487510e0e24343f84f2cabf96125a0c4658592923489c96d09a0f43a86901a1ccbd14d0a34e4af05c4951c46854d03d52c398af0b24e84e8960b267861449cef124a49651369e85e8ab08413a6387105a134d507324e478278aa93917a12b32c63226226a58279ce1b643855a7a4a8558ea09e2f49b0551023984d8a335449c5185523c26ca489a11624e12c4393d0624d91f0f42f49c8ef14632c0b4db16e134af5d44b44ac1799647c388519ce0e27788f15e2740550b0db21c2584799e44c5e93d644d7)
(br 64
(k 9 26 0x50c188eb25a19c5298622c2b4ab0ad24c6d4a31ee14a67831ce76b439c568872fc5e840d1b5941242744a81d0ca5f82111d0e620cc70fe39c12c7395a23e49d6503887320c4584b1461fc56a9a15a678590a313a17c7587507a22c559ae6587b8e71b62f45f96135a164638a686735c868ef25c32ca68778ce35cb292d27e2f48d90d23c49d1315a4a4678ab28e3bc1dec0b6ad68b2b7a302d494925a352a6856b422f45549e97d6648685947129224c5e92d1133bd611653028c81fc568ef2545288f0961b410919675070bf15a6b4858d308192aa18d69262f51509515a6742564ed655842c89ea9a47c07ab294b13a196569ae29aa490d1ad45496a5e5146a81b631c5e9065f835cc318e13c8704a8e6558678710ce45859d130cb06936d552a618c9705e86917e8384212b41c9386d9ae97823a638bd42c8d8ab20e7386b88718e478a192607e1d4294db35424c1c43492a568354e711b1ae33ca49711560c46a84a986534cb25a24ca986d8962b43a9461862b442ce706b0b2838d30e746c51c8397a778518ad0e242ca18968ea0f447cab0a325432cd30a531c32c2592e12a2c86792619e3d84ad2712725c569aa10e29430cad23c22c3f8cf12625c5591f18e28e4791b1a62f4ef052a8628ceb40d75)
(k 9 29 0x18d030ae39c3384d23e2dc86873843a0631c7510d2060e4ab09b0bf28c4392612e2943a83a8a50fe0fc4e88750c1d45288747c9790718a1a440c2dc52ac226c5599d2363627381087519e44c979aa8683a89b1b6274348a50b89b68f9963881497041c85709a054d51040ce518652a6274088210d20e43da1a0cf28c6a8e717e31c4d8b702a0e41f8af0f624c4b82d0c41e81a1ce40c1a66a821cd518c5b831104294ef07122c524cb07525c0825245b94631c3d89703a29486ac22c20ea6a9562aa578aaa7a0ea30c678ea5546a83120611c388570f618ca333231c4b8db0722957504224822cab22a5843999105a6746d8658713541c86911521a108c708b49c28caf0d52743548692e1569e9ae13a2c8868cf03a83aa1a5187b11649c55851a06c783194a0e23f8269ae21a41c7795e21a5f839c4d8bf0fe868690f62ac5b9270ab10d28dad3322946bac614a2fd3706dae21c4870751aa5c40e87b0ca1241685792654c6b8a531c2942109316539036cd70ef27205a6d8519aa1644e8ab28a8686ba4e2084fc2acef1264ec9492d2dc3d9272923544bb0a06265820886a7225c978871b6615031494f45c5991751b6108ba8d531d4d0b70d216e1f8ef0438823dc4b9b608273865a3605a05a348d70cb16e61a4e2ac1561c4cb1ce40c7790d18c1c4318ab29240c96aa60729e80b46328c4f4930248821887b2541cc0d24d93b092a68750da24cbd0738ea40c5f8c710e4b41f8cb1aa4784b8a304e828c2d2542587f0e26197109a1543a84f0758ea5584e99e0d22c85f9071962ac4385fa8634c930592dc410439070eaa48d716e1ec5591f09e6742689712622c189aa23c40c43872084ad)))
(br 147
(k 0 0 0x0)
(br 158
(k 7 21 0x26e31c8d94d1565949692a0c4cc90307a23c2682114a19629a22ebaa8642c49831d0b2ac3f8ef14318e2ac56a0e2a64a424cd328c1962b5031d619c6b97d21e4a48f071031a5e2aa698c319e6585f8f614a3f84995a1a61fcab14b0c30fe818d328c2ac818c312647ac208e54c94877ac221e45c8f25c18e2b4678bd1248b8c28e28c90203496e4aa7221eac834b2215a20859)
(br 64
(k 9 32 0xad14920661877a9a1266985197e1a6258bd14d1464642599629a968a69ad594108a187199631c4b55314941c17e1fd5547431c710a1aaa8696511d14932d195d4246a49171ad464968a321e15a8a91e2aa2169693b21a1fc57d330e22aa28e2a9a6286839130a31494cd6d1492a68c840dad5941d456a9a14950d3f0ca6a83bd4d11341c8c8cb33c0551cc3282b05a348b78cf32c8388b8fe1c4568ba95610d1cc9d12a18ea684e809e34a965389554c33c368650aa32ca69070d6498618ad3bc2f48f032a322322784988750c3f8ef28c5b49584b4ef2f28e831a8a1de6788ea1a23aaa8568fe0ea4794d40c23c9f8d701a47464d452aa5343d03fa9a1deba8d692b19635d1925c46c4992f2a68aac219641c1cca32de25c8aa520a34b4a28aaa1628d031b629c478c721e45c868a512e1fc0dabfa8a194d514908f9aa51ada4a45244b4a3034286bfa9a2fe2ea5344793f18e65a3210312c5190d21eb081ae8f93f26e30c9692b354868c70c340d530a6a3267812ccb15635c478c721a30c6d8cf2a6698658bf0f60ac3184721e5543585928621c478730521443282d07a498389de2861b6196618d728c3554d1de514210ba8ba8ef52d49059534a29292b4062a294d23221c9b8e733a8d84e91f07f39d150034cb534569152c224c950212f571)
(k 8 25 0x2b2678eb17e50c628d31b66b42b286a320f49c8329963483995a26c4782115612c5183a86911e50c6a98522e594a68ac90621c56a06019c551a46b96e96825c3198327252c718c32dca18d30f69486188712920c878d71b447428c2a9ce1944783d05b9ce4e839d0d4ec4dc46cef0a347cb0851a864e4478ea21a48c859171ee1fc6388f2760f4958752ac12c23c7540c1d425d1b16e0fc4e99e2062ad2d12915612c2dc9532c5686d08c9b621a7b87388e16ea191f09723c36c5115a27436cc310333c40c6d8f613a3c9aa04d8da50c9c84f5fc8184b0521941e8ef15a23c518a18a243ae20db0d52368188f89a51440cc70cf4e447ae246428d2911f0fc13d2d0c732c08c868490d61444783f13a1cc630b71a4a5))))))))))))),
(br 116
(br 99
(br 138
(k 9 30 0x15a8189d0f62b48fad635cab2aa0a14cceb1331349f89b11e3262dc3d8eb1ae23c4d8572ec5dc7f0ab1f61fcc1903266398a7062a061ccad97311d1fc5c8511022349f84d11e4cc53a5e16f0e6559320b62ec142b58911d65595524c156979662a6182b59a613a2dca38a713224c9c8d327e4cc630499533124dc3f8d30e61a63ac212ac8c91f13f3ec5990313243835d451762445082ecad9734bd391034c4288ba9022724685595e27e8f9332aa2651324e12223a2ec2d88f1661046b89110e4ac9b9424c43d8ad17d1fc1fcc117d5c4c30c0a66142618b309311f285131812924cd5311f34c174a4a2223e9884cc9d5c42444e8b93145cc8f91317611ad08b88f64f4235312ee624c79520a147d1d11114293830c5b93f26626d2b55c27417c811426248888896655c564c31575f41ecb711f44cfb33c2ac1568187b1aca791d12f68c4aca322255c2ae5597323a8f93f2661331acb712b33c47c8192627a35c1a5456244e44452f23e1f4511321ae1cd6f1032a618c9f87b23aaa84e98227a35caa91d27e4dcb311149c554499331534e497a261262563693d0f65c45d8990fe619c215219c40d3319e1ac558aa95a25e9b82f89b2ec554992224fc5085d8a3a2693893a3a12644c9ea3e12224cc30a31562dcc10ad19e24e4d8b318228c5d8c307f1845b8508d62648889d3ece7)
(br 98
(k 7 20 0x4994744c4595b1114f48fa561a44447b0b75dc12d530eb5241a4bb1132821523894f22228212a888b22264c96108d304ab08d29222c4987b2661725e93d4e41ed2711343c8e89102c95621c3c87d2262744a86715b4e4488929d612e9989c8f6276938525a527249c998b34748784989796e5d9c21a624c899110a3274444b30fb4742344e9562929c846aae2f4cf)
(k 9 27 0x11f2e45593324ca79111c23285d8fa2342e8ae8bb2f42546d08b1fc47ca10e71332ecad07710e15a4789b0812825e8568922264bc3f972244ad88894222c5a52533c2044ec9b94f1424ccbd0fe384488aa28e3846794e21e0d27392712b21e47c2dcfb0508d25d88e126318519031f65bc15d1308149433cb715e558738ab19ea38a38eb27644d1106d21c4cc990cf2345bc4ac24d0322233c999762665185d9d625e59897a2628aaa88ca4e7082acbb0d740c7595521e3eca712b2261469987596628e8189992622687867a223ec6ba9e4e85688c826cbb49424d031822b53305ba5e7585b85da5e8988991a34c40c8995623a7d91107da8e4cc8794e1c22dc459612b614c5f8999264646985d9564456f1331ce938870bb0538c2509861132ac7385698615a1527097621c474930e10bb5cc9d1331c2c28b58ad2e622c55857d334ec618fb2dc6149b84ea9a88824ce126634d1947c3ec17299897a2649c889192ec3688d18626649cad0c29428e88f8a934ccf5e451c26c5f8a395a818b924e11127470a562565b88196616e7d856a660932acd71a615a564bd8e10ad264c30619334acbd1271ce4c4618b75543ec498b92c28e93909d91d2323ec5b24e47c608a92661d67085caf211a558811220c63ec9d29c8784449d1ce889030f21268c9330fe22c8e92524e16e95859384274470ab1945683105b95a39868c359025e82b4815042ad3127217713a5595f25e4c42b92217a618619725d8569630fb4cc5052725e08d2b44d9534aca78958fb51c50456a3a2222e898a7203a4ace133d3d)))
(br 105
(k 9 31 0x5c8958c307110e0f22c98a2bc24857a66528314b95242942945911e4685c88a18a23c9505512226c5789551c1c4bf0c50b9294bb05c98623ca495a176408598a715a14a3c8618bb15a478449024f85688f1b46a4234b90ba564b88952a25f444a2a193524ba98d08a0f25c8810be2ecae8c25cc4f8311164985687a094a88349111242e85c8610ba22ca8a3e1363887d0613142b4890b4a225284d81fca54449c91d2a625c538aa102518468bf09f23c6d14922e44454513256102938710c515a8f92267829221d99244a88712825842298508f94a1945faba11e368891514541b49f1024c81225c8bb14667854c5b08b24c8789f0ee8f849a762b40b68f93b2044c8bf16611e579032a414a1249d9591222b51f0b21c4618450da2a49e8b8a2a21c3b85487117220436926266a888a97e152204a88a740c4c467844a3e2b440d61664194398870da4748a8a92544ecb31712b2644bc951525450bb115514468b91465f4c11270489821f454ccf11a1c42ba3e28c6191710e25c4d8a717e14a1cc8b9260faa49611320d259847863c8f47cc508f18a1fc6788711a29cbe9610a61ecb996b30225c499491321cc518ee0a754d110bb0e65788888891a0624887d1662bc2458518d504234c68392624543e9521461f4398bb15224c810af4ec0886287a07b244990a95145cc8f8812942ecc12e4db016c812e420422c4904a4e4c695a1c420489098ad24a86794a11a1765288912a4ec4986289516c8e8d715418a3f8c326440c8a8ad51416c4094122e548b493b1472ec4b8a7304494a09112764c45389da5e7585788a972444568c31825184587b09258cc395b2963524ed4708f49429d2f11125c2ec7f0bb4ac1244592528c2b8188a88e252825cbb44c44c97a2e1512ecd747c22e8f94713b29c8187f24a544528af12e27a59887244ab)
(br 117
(br 98
(k 8 25 0x4894a478a329e19ca38db13a2dc5f82595e928930ca149244818c30e12ec97a2a0fb54c495034e4a08a39390914c51702249145d610e114936c3295f2c224c9d91743c43cbd0b9ae2584708bd1465051d1311494bc29c8ea7e1c468d410964e4a584756f4ec4954f11d45cab0b715e15ea988d1822a44b89911608d274a30af2fc8e91717a30ca0a561816845e8c31562ec898a50e255445d4111542c505331825c855c70a3a494564ad9f64ec9882ea2a2d697842ca351c4c45652540c2fa61a5622e878859332e62bc618519732ec9890f2d6266275171514ec9784ca8617a5996e0714749294721e22c8195112a5286188b82ca4a5286d12a276a48870a351c2949d15214a5d8b924537)
(k 9 30 0xab232514a494327e21c4c95114a2dc7d92521e35c8894113e4e45e8c323a0b0a3a408ab10f2fc9988ca8a36c16c608ab30c4ec8f1112e44c4558db35ca709d18240c5091117a4e44f91d1865152f14544c2dc28c54c930b6444818a10d24e89995e2645284e9c227c6195b4ac2665b94914254c4c8e10b315660a6e2664ac9b8812d651c978b71432064e8619b61864dc8e9311b62e4a389f1225786d85b9711132bc9d1424444bd172924e49b94314e474b98691121fc5990335c2fc97095986708a945450c2ac5fa06294c095705395a1032b57122e4545c9860c31dc51a3a17e27c9891515a24a398b913a45c89aaa1155ac928a910223a55a9209b16e5f86322628cab90322ea385b91d226294a794715a4944748913a2cc5c8812845250f097aae6b83b8b91332848c9b62924ec8e8ab09d2dc9304d2823989911216e20943312514b88a08a21e4c8a3a292508358ce574475471ae23ab089f1614bc45cc10c14c45742246ba8a8988e8aba7a5189b93d4944bc2ad2526ea897a8582051924a13a5148593711168499848a065f841103111104ab13b5cc2e44791513a5789712a2e65b8569ae1821ae929421ae514284b74741a4559332564448a9475244ecae9030950ba609491420ee9582853745429d111732223ecb70a515c294b930c1ae2b52f28e4ec30d67102274878a914a49861973226574b78a3a724fc5252512b444a88a5125284505330af4644cc57a3a126b589591d222a1854d491225844493f2264748c8951822945ca162562dd3b36c31e6744da162ccac9031f62ac42d2f1712c26049f89f27650d4711d56cb48bea722da8794909dac24e460a7a544695251250895455d02ccb0a26c6a62142166c6a221b62dc9d9372b627cbb95f05b54c61a560a12543489f0fa134452f4bb))
(br 93
(br 162
(k 9 31 0x4fd7331e40c9d99125e5accb96d0a151c59ae611c24cfb12e28e8199d13a54d3309793b44c7d8db42cb789dab6286aa863cbd2be2753117e4f4a48c58ae9033126dcb49552b250c3e9b50bf4bd0b1134cca98cf13328eb995b1334f442d0f1732742fd3b09d1ae2e44f84ea1e19c508a930e2f46195b266a4827d4927a44c818bd28222a5629c40c9784b2b660cb18b32e65e49c94d286544af9314dc1b624c289375246796128e2244a8c31535cc24ca125e156568819726245249f2a23044ace116e8a885897a6633c5e8c31b63eca094d27650ce702681f52b224b095f2625e89d27a17a9d899a6e39c4dd4d13f6244ac99a7228e5fcc8931141204c49611c235c208ab40d190a515f50c44cb711363c5653f25616f57cc315f10412c7310b102818978c352433c2a4b712e2f49318b1862244a93b102186ac8c116c2047f0e716e5345291331687839cc30812542f4a90812844b8a71722749b84098256457d434cc25ec78c7abe144158812926b84989fa265649b93d0fe43c95903276a3844873a6654c69d3b2622869e91919330e9594717716e5bc33834a1e51c4f84f9ce61ca18c3a5625654cab5fcdb47c161124bd0679472164bca1ac25f58d147664289b10895c4204b8af212a488450a145428424515524524b91c20bd6a436d9d23250caa830a924ec5f9520bd27636c7d90f1224cc8123e2e4c48a94f51d)
(br 78
(k 9 27 0x858959264bc2847b16916e28ccf0b7126738490a14cc084ab07d564548329820ca0fa8893e13744455ae212233c598ab22624c318671ae40c4b8a103e93b1662dc4b83649c42cdb16c464e709113e51845a7e2922260da1e0d7534890e703f2dc538a48ee2924894313728c338e62564fc1cd0f1ae4bc8a927206124570cf1ce0366d8971264bc60a661ce4d90231a33c6d9bd13f2c6d8833a666441c84091213e4984086d86d8ce17e224e70e73040987d27c4d8739161cc53814c5f2ac4cc9395e266122678eebd827c930448b62fc959b64dc1c8950932ac4704892527c9983900a0b23988903a2925584a13309527c4d88b0eebd89211f4ec9890b2264acad8408934cca693727e50d0f1a41f4928970ca122679810812fc245031262bca8824a223145494a4f5692051f22230abe81eb322fa9b9892c2142aa9b10914bcc695d13d5344f448a4e0f6b891309145423ea4aa22762769ea321264441049ea3e0ee6b8979664ec4ec5708999e938a498a18a5789f94927a2ccdb149194336a49222d81f4348b61224bd4931a3044484a29254c738afa3236ca3062a9235ca692743c0cf5bcada7a4648a8b79195fc3e89ea864bd330db2aa5344cd3d2a4e1)
(br 138
(k 8 20 0x12e30c5b061a564bc899690bd88a5c9562c64acdb0db49c40d790ab0ab51caf8e724e40d5b05b2227d8ad8ab28c51c9f92f42c24440a860489562dc678c495a36c5b12b13e5182d98a262256a4972102524479192ce2ac9793142c1141958433c608e11ce284569660db6653312e738a728e49c888a112a13323c2487d1466d96918a2e461cab0e730c49c1912f1cc3844895e1229f89984ba3e5cc81927222544508398ab314122284ab2669f839c7330c2fa408e105d2b56912b24e578b6a982e511034a063ed8d15367c634810ab4fc58d6b18d50c1229fa1631a678978c31024c4a48a123a2068f82ad634ac4accf2ba4fc51d0b07b5ac205435ec204b715322293823c678815ac5c9a14cd37)
(br 174
(k 8 21 0x26c5112c9f0bd36c8891e1b6738cf09391e6186315324c5b89c87328c528244652222845b893152254528ae29a9784a89328642c6d8b714a445610228fa142528912e4314b785287d27247c5097243c9290b1fc23cc692f1465ec939030828c86b82d9729582c28592f23e4494d1722a4224a114a254384910a12068989293d2065188987f4e42945ea221b61129590b464ab051854d255ec5bd4151c9399f07f0e615c7094a2164ec9591f2c2488c98a3286544a391f29aac8675594e447c25a9211f28cb70a197a5245253b43c224bc8e10c22949e8b70fe63428db746537)
(br 198
(k 9 24 0x9f21656c938c31112f643c50d0b27221e568c2a4eb083089f26240c888569612054d10311e43c8f9312724cc2b8a92f24a8b08bd0c2508a510f21656c8198a0642de40835a5e598bb897ac242ca18e6222a8b1e4cc4cd3d0cf22414ce708127c10214b16272494a70a94745784fa222542e66791d15e254c48720aa2555118a08126249c2046914c7392b08127c888a136c39ca08ad11e40c8898915e554508c51844ac8e86ba3e4bc23c9f3124989998614629ca513306194e504498db1ae2627389f47c35d2b1661aeb18b1b0e21e898c3a5e39aa625e02e9125e8b64949885e92a18a348b4a9a2b42043f94a2844aca914716f504348a927a2851f27210b1f654cada5e4acb788b0f6bd84a8a15444f49c8a52b621692856aa248814aa39772b61ac7d9891b64ad6310b544a32ac244988b728209a224ac91d27a504a50922c62dc87982284d681a4252821245b4792225e84796f13e2848105e90230c2f4591845b4bc92a142255510b71866b4b08952a212aa09115542b44cc4f9822c252852a4e1023084885d2a418460899a82578184ad18a88885a1e0894749897a0922f5510f42f41aca517e22460867966131294c508925c1aca304a986aa8aa9b952474b0859092104608910308cae082111f6b4aa8e715e444444329412b42a47906514ac28253120ca1c8c51424e4b9)
(k 9 24 0x22442cac98f08123c0c8b35a4172b49595ec8184510b166878a488f62c2e455af21722248ea4e0d25c4ac8630fa2dc708a507d17240a6613e2e45b8a55544fca39ad24e276aa895a92464989412e208f5ad6d206262a192f1812828ea6e14a18a8883908a184c083097aa880b65588f16e50cc529a5845a42d8c50492b53d0db2a6938409722922a62d9615e4224444a4922a889e8b0aa2294888b326224a95840a4e14a5c8b7226878a88891592ac2b53d1fc39c618811722f45ba661492c69e86bb3e17285893a1e56c14448a661c28e829491182b89311710c2a8a6e23a2b22225292227a9c8a10bea7a6088892f36a1228eada2a6b48165534c422418845222a68548795243142453d58429414a9e8b24cc569250b64740481d08a1f43c8a110f0fe5e94d1344f4449495e42ac3e9310452a416491142142888c20fa294b9095a514913117a3091d122342998c50c55042ad510812c22f53d0593464ec890a54944745caaa18a2245584d972444708b492239c6789e97a1221224aaa20d22247094221e2e440849295531550a55343093d0fa1149d8b90b9524554a108914a4a89e8b9654194a693d544254314a5474254bd4dc2b6584bd93d28635844a761122883053d2c6408408a114a445271a328c2950f26608f29d6127e4c4889812c69e9a30d62c64e49595b5dc4985195633c68cd70b361c315510bb8d63846b92e1869386d8bd39d5319914a3045e84892e2624a8a88c15353702ca7a342b699108a4e4294c529a5cb4a5bc55))))))
(br 87
(k 9 29 0x479862545491754c438e70f215c8e88c8ce4990f13e2a61e89110f08f14a2842b9864744894e17a5347f08f124a38a08a723e21c8897217a2e44f8732cc2e4b702f51f2e4d70db09128e28c338a723c2e89f16e2e4c10c31f640d7d036a7a4e8a488e8db1c230c228a54f4879132562dd6116f1721cc4d92b1161ec5e89309628c569031c230c5297e18612528244ae2474608a59031f6544738fe2e49d85ea8e5549c8d721e4ac5f85f9669b830461a3e504a6913222494a493111f1fc5c8b723a13a6b8932722fcab0228fe54cd699910e29c1125588f166384a914624c2224686b88a5c8889321825086095a062524c30c30a154c5592a12b30c508da1c25acbe95928e36c6b8ab5444dc6b96e11a2e436cbf26e54c818fb0d22ac7093a8a8a989b9862ac07a4f89254430d330c31562946528e156498559721724dc55a06156266619030841243087928c21c1889f09f2a49984f986ba854855426a6e4f9471b44dcb30b918251c3e93302a2a44a8530f604f9864e446a6e3849585328e2b827126488384fb1662945593a11711f51cab055a8e5052b13a554224b72e64cc61a260c327c8b92b1464cc1745292b2222cc6516e24c2cc49a761cc2dcb914b51c2e51319c30c276529222f45594723c28c5992b43cc5)
(br 96
(k 9 28 0x5f4548bf13627c268b314625e4f4911024ac9794313e54c6ba3e25ebe86da4e4482dcfb2b22fc598572e654c47d434dc5085597a1169d86d96f43c12b30c9c93d564548ad26e4ec454a31ae2fc40a060c315640cb491927a4ed1f13b43c54ca69ae554979395e44dc9f90f2a611528c3f93b17e1ec4d90f14c81a8e08922c35c9721e4eca389b166a285b8970ad23c7d89b17e2cd331031422fc6d8291661156104687736c508512e449430c51a6e43c8989ea2e09a9592f0db4fc26c59a6628421c27cc31b624427ce727625699829a8e2d68183995a1ce5f829a1e1164dc44c5335c8913d0b92a5310a32b24bc9593318640d150a11b625cb887b1020b922cb71461a47084b95651c598bf09b93e1568c93d39c40c4f48b1569d83f89729623c5098d14640ca384d1665e84549f12e6b85192b1c226d0f1ad0b02f8970d627caf8570a65ccab87f11221c4d87720424a4bc939ce4ccbf0ab51c95839cb311626c3b9ae21640c7d94747c2e46b8e10b944c7d89b0ee2acb70b7069454a108d0b747ca69452660f42c84889e92735cb089b0ce4084890e0b94cd9d0971a45589393e13b4cc8f9712fa9883b9330fe21c39834a3e5148599b0c625d2b0ab92712ea989eafa928a136c9d08113e4548f88f0b310f27c819ce2b25588193317a156a28ba51c244a310f2dc5c89b1031366b8ac91923e45c939452de1fc5b90f21c17d1cc5d1734cc478b916e6194e16e0e652d1f24e092519330998b915622cdb1dc2cc9105325c2aca70b70ee2acbf10b40cc5)
(k 9 34 0x8c8bd1724c4a695529650c9991122a21c4dc464a088aaee2852b10e39c9898622a5653911518a898216ac97f2924f49c88f2be4c4a68a130c4396b10239d250859224ac898ab15a56c57cb910224ca7afa22a314b308d11139c4087b12655c568e110e4e8b5a4e1594dccca3e29c244314a51262b44e4b922213eaa90b13a2055328ec6a7aa29252325348e8ad29223c4ad8923e4e4ac84c4a493923a534b968417a358930bd5154103097e9b8a2b222621022b53d282a982c95617a24c309130a73ec5285387228ac88ab131282189396d439c818e227c2aa4f50b244b885589e8bf286534ac93b26e40d0b0ab3ec36c878911ce4d88b14629cbe853aa62b42dc930e2448478499561565194326613e49d130ab3ec9b855a0614a3b84ed410724cc3e97211e5386d94114e474bd31431425c930ad40cb306297e29c3093d5e41ce8188d0ee47c498a293e5f45c8ad3421ce598990e72dd15055a162cc6d94510b4ece109397e24c8189b0992ac2fd0f1662b45c8e127424c474629f626c858771562ae9f83fa4a0b65b83989122c2ac8588f96e51862a4e0ee2e49892727e26c958ab44c2e4244fb2b45f8b30598be13324d670b35f44f8bf14622ce710b0fe44c0e62d9f621c4c49b08e9b63ec4f92b0cc25d7d26e18a5199324a49cbd33c56415aa4867a72d08a49c213ac090f1225095215a454d7)))))))
(br 136
(br 117
(br 113
(k 8 32 0x9594e2e43d95b29a504459312422ae25643aee21e8b8ab8ae2563b8b38ce242b598653c295471262e251cb714728c30c8b9760b3495730c3296948528b744c53c9704ba5653c3d97b3065ac2dd7317e6385b8c32ae14ca88952422de579b73022cc292959724e445ce11b72ecb994b4ec49470a0617e2e4569211662848b88f2a652cab0a19532ea9282ba7a2969891712a262368b70570774946853d0e24c4baa561662ac4a8a14e444c959392642cca38c30ba19c478ab2761ec8787f1769499221e4aca193b13e454a596727245ca69211664c4d3)
(br 138
(k 8 24 0x579ae2fc3f8bb1a654c54c6b8af2842dcc70bf2743484e8b7142618af9229588f0f62acc19412d616e31c25621c9d18e2ecc30b753c30c930b934c2e4d714312953c50d412722a29e9912622dcbd1515c42e45b95f13252ca897117650c698ea978aa9490c32b44bcd72622cc5d88f0e21725ba2e0910912745d85d9461752b2a2504b596736c176aa88f28e14231ca79472dc598971562fca893938413e5b8b798654ca494f15a5444ad3927a2444787b2822acfb)
(br 93
(k 8 26 0x156559aea494131661cac953226554a683da860d72b53f2de2768784b8b919c35d3926210f30c7d94e25e4c5170a31869581dc9f13b45c3a8ab30443c9d9412725b8c70db93e2bcaf8ab2425ec2bd531215a42b4c70ab174544558c95b444c5b9515bca68608b74fc40d3b12543c8b8b7953292694508b924a5345593f4c49ca8e27e13b2b669c5188f182ae91718e51cda9391395f42dd3f2a69782ba622ba25c639b71034fc5393b28e4e41891729aaf96f1312bc4fcdb14322e878608b915a16c3f94908a28d2b4f416e508fb14e2cc9589b06225e5c89da1e13698895a7217426c2994630a26d3f09b0f629c4f91e08a2745b97b0ba1a45ea7a1362e48117e10211a5b869073274618a730529)
(k 9 28 0x4ac43821d531cc7d95b1662564950f0c716623cafb7663c2769eaf21668b8a78a988792b2ee30ca48648b71662b4cc97d27e978fb5ec53c648a5256204538793222dc6105f9922b4408af14e524294618c9244478fb2569283b92e0a321e2b4c30ad25619c47992294af8b70592fc0e8ae88a1863887905b8b25c8ae92b524294811cc2c228d2b2fa52c4ad5318e524599c29e93a26221e5991731e4ac3105b0c34945d0a48aea5e4ecb89551b64eaa20f69094113e0c0a569e850af29c815e368b71464c8c708b154c486913e07f3244583a9722cca10ba0f2468651a630c5b9861f4a383eaf61d43f89792e194276648992ac4aca30c92bc4d8b314f0b72845c98e11e31c3487512e1944387b2262ac7d89b0fa1e825cb915e2281fcc32f66d8a78b927c192264898a3574bf0324b74acad8ab16650c5187b11e25e7d8650ea31d212741265b8c30b748447ae22561320710f662c4d0c21a55d21e24c9d0921e42757130a0c45794a10e16e5c8c30fe27c4c95b07a294328af0a126c25cb309934c5197a18e2f44e97f2e22cc8786115627ca384f1a652c528bf2040a54ac4d85d29e2ac9c93257ca38db0bd2bc28cbf09931c3a8d71a63025b84e84e8991ccb9095b3623c5529c0e623c4f93a0f45c84f8ca2f44bc9909f2046b81e8408e636c5ea5628e29c7f06343c2e895a7213cda88d30529))))
(br 105
(br 104
(k 7 18 0x1460da4989b2f4ad18e2fc1144091e1261545d9720bb26c5c98206d2b4310368791742892f1b65385389ea2ac886d8bd27c0e66089b0f231c518b91262be5685694e1b44391a0ad2bc558e20aa10e6087918e3a8534ab17d2f4468fa25247c568bd0921d41883a8aa43c4f94a15629c4f8a315e2b4e3)
(k 9 27 0x298792b45b0ad1745f86911a47c14c9f15e36c3a85798a29c27c570ad30c1cc650bf2942948717b0b65186283a91e3882fc1c4652944d8a715a6380c4bf08b10e4e48196618c3b8970fa1742986714626c538af1765244ecad0b67188b85f02729416c5728e25c6389f10e29cab02c9491562cd1f1490c72cc878398b32f427cc317e186518559ae2942f4870e26287901cd150e251c5289f17e3f8ab18e5682947f2042fc5694d0e223c408311b63145592608f2955d0ad07124c408db0b628c1646b1562cc3a8da14a10e5e8751562043695d0b62b4911150da31cba8db2ba204598a498a5388f8af22e10e5f9150d22349c89f18a1143694938c990e317e31c2d86797a18a5d8aa06714a2a82aa1e0945d8af0d728c0aa3f851af6534a5921256322388519020e2204598af146878622de17611a8aaf6de88f83112b454990528aa22e9592f1d418622ca51462cc578db0ea35c5d8f222a2bc4d95a1322b41ecbb21e5bca5975244034454988aa9380fa0d94d2624a4908810ea1557b14a25c478ad0f410e2488f07d1152aca30af43c28cc31171764d83c98e0f42f4598ab1b64886d94e2b4388618ab24e45c4bd4714e21c5f4aaa7a24c3884529a4a4ae9320ea7182447515a1f42499e9c8248258591fc409210591c42ac9308f8ea3d83aa5222e8782110f19c484264c335c2fc2502c93224c328750e24a44087a22a2947909930a204268c31362ac3a9221325383d9760927183c8910e22eccf05eb1a4845594d15e264a494b22a568e65c81d451a3e29c2046da5635c8782e47f30c29c1fcab0da27c269221665e8538ab11e44c939290ce43ca693911a3224c9360a72ac478b92725354705c93625c23cab09b1743a85594e57cbb17e1025548a93d2821d49c95f29a56822e9591a19c6b8971762e4518910b31645f8a7314c1))
(br 99
(br 113
(k 8 35 0x28e4dc3853b0aa88d2e212e2ba5660cb715362c504bb09322c4d84bad618c2d29d9472ae5747b12b15ab59710e260cac9794dc3399f31e4c4a687b1374ecd388f2fe59cb4993252574ab8acaa661824c24c2596e33a618674acac8bb0c61ecc1b0e17b0ba6193132269cb398f28e5744d85729a4e43d8930bb54daf18b2c673870898a7628e9584ed3d2569291540c5044ed3d26e55c4ed212924549493929eb98ab852a8e1ec6497e1395ac30ca391f2c626c4baa62a65d8949ce256b4895a421ce98a1e0574ac618e70f6678bd8989472f6b58b710353c8f84ba762f64ec5b19b58c47c8b08b24ac58bb09e85d25c949474ac51c9889d17622c648e72fd13)
(br 125
(k 8 18 0x958570f695946b19572a630d7b14e2521d44e9156444dccf1931463095d276276318bd851a9e8182ed1f19e51d130a72560fe8f8b718a29e6789d0c21865d85d992226aea7a18a1769b95712a1465d51513258c54c61a5625664898a0629c4ad3b4e454c4aca716f33c494bb24218c44d290489765185da7224233d030531461fc30cbb12e27a679670c68a84c8a308d304c517445454d290f628cb19212e629c3253b2260b31fc618bb14e26e678a32ae2a61ed5f2768f855d5313622c4b82b0ce28ceb9772be29c43a5627635c538b91162ec489772be1ec338cf31473)
(br 129
(k 8 20 0x3364e44e96d0979c2a48cd99e1365d8978ce156899410ab4c44855510e1312ece729a25625e31425c9114e4989589127433cad14735c25e9c97e12f5745687b2ec2fd3712b2aa5f424d612c69894d1371ae58c35a4a33c5b09d4dcaa897926504a789ba7617624d5f13b26e43897862a723d8cd8aba6e5ac8995539ca682da621ce5f8ce256ac86b8c52a6c2a7a66d4715730c688632ce57c678e711e14f4e4b88bfa7a51ccda5e292ae9890b3262a08ae976256aa89c93728e244d595d1ae524aa8bb156614ac8f62565256913d0934c4618ab2fe5cca09492aa2b4acaa68a86292b2aa4c527)
(br 89
(k 6 22 0x13ab1b4ea98a9aba59cbb8e70a69e88fb0e5242fd3107b4a444d6914e27a314cf08fa266192126e18a8789d84ea3e938d7894b321eca094926e43c53a72276ba915)
(k 9 31 0xaea7a12629a61848aba69cba9a315d4fcbd85bac65045cd5312e8f94f27217ea38c36fc629153466ec2996332653c519532ae75cd381f30e51c5b851d5915954c0feb58a330c5d8298e62de2a62ec5189114cbd851aae4fd850c51769d8c591f0712845192601e315631472521323845191513a8f84c8713149889d95a505810932dcab0519412ac5b8c50666784fcc35dc0a14ecb59a12c62524f51f292124539868783594110e45434867312554bb97e1921255f0b59872fe47c9f93b2c65588729e5dcaf8b719e4ba560a318655cbcae62ae61db51ce2aca79471792fcc188fac61cea989e93b22a23cc597523e5b4af94730e5e4c18a31ce58c930a7873142174932f260c9713959d2f09d16e2521865d8c54ec2ed832be2829782ed2b54c564949571fc7384b93d33c5bd4f12151c1325d4af9535544b88b15629a6e1612b25593b26e554a087f12e60c3d89b0c3454b397929a2565d93919e4bc7392949c4a49b94f10e58c5589312f4f4632ba2ec5c87667b3622cb395736228e4992b12f5f4b49852e2176ac8b08a228eaa89ea7627ec48264c505614c478cf312b7846a9a17615651c978911766289b2d24ecb394d0c639d530cf272a085db0619e1465d8a6a8e9884e92f17618c7397e14131467892a5e156c19670c65e44e9b130a2fc51ce749c54cc18e72ce4bc93986081132324689562b44d97b08128c264bd1762f65b823d2f33c4e45598629e15e264d092649c59ccf1760a6264c516c2bc628992fc272bd99b39d2909d93d24caa8e714133c314911ae304478ad05ba7a2aca305927433c9b05d2ec49c629c25d497055cab4f4a38c51762dc6789f9865d473839a6257454d7b09eac69785594730e4fcaba8228e5ed290d115a5d4ae97b4ec2849d47d13)))))
(br 87
(br 138
(k 8 27 0x27d4b13221cb09412b25449b9491262f47388f8989b6618989561725d8619274fc2ed3d0c31432ed290cda3e25c5f95f1ce26c9495a24e6b86da2e51ca793904b132286568750ce2868b8559a21f445cb70c551c2dc9712657c2ac5b1b626c344b909b26e2e45598217228cd70e31b65f8bd13f2ed2b04886195a27d533224e452d8307f4a4a78d71570bd5bc52c3398624c9fa5623e59849895ade252bb8a728260d43129262b48489767d817a1fd3167cd886d27a50439d6b2b259c28d5f28e306c696928654503)
(br 78
(k 8 26 0x11e47c3886b2620da598a70732841042986531447d2707a618388a14a42b52128e53c3691321e0f43e8ab4a427d2712b45c1cd3114e1534a4628a753c9d85088f36c4d90315551c5452515547ca69922f60ee5b8ad2ec5ec4897e10f4a42285689b2dc51c670775e4478a30915443251f29a1c471ae214f2445d89f2545545d8b70e30ad23e9583d30c4f4959f66342657d1571b6a68c912b2924846d0c940c5bcb889b0da8b8aaa4e12b5254713f6642446295914219c3a879254e1081943324cc93129a4f4288650e228c4c9531ce2fcb9)
(br 54
(k 8 30 0x1f46ba26569211664993f11a2840b714db34ec60a52504a494b24a1249883085b8e62de2b84f8fe28c2b50f0922cca189483d0e6a583ed2964c4ba3e10f29c898a1242be847c8f45c11e29cad1c227c988a11222549294b0fe45c87ac20c129d2705e8c91cc9d8e122e3445b8c34ac23e4ec248510ee1f44d97a14f2649094e344468710f21827089119447d47064aa630c324bd2ac3253708f40c256559812864fc4392912a43c3391711e2dc115131262cc2843d98625244c3392b0fe23cc90a10a11dc4392911a2cc4985127a14c710e11941c24789b8ca4884897a2521923b8fa6285089f3265bc898a315a2645ac9d8508ad52c5599312a6185acc30934a46887d1368784c85192a2343cb0209144ce709525c2450304898a5988792b36ce3)
(br 186
(k 7 25 0x9f1721d44f9560c27085094a0c4a09130fa0f4c50f22cc344c307924c30ca70c34e419cbf08191351cd709098aa882563094ab888f9392f46349906185e892629922a2051a965bc4988722eb88530f64ec4798a2845c8a70c21b63eca789917e2e49c94722e4ad4924447c629391722345e979103484c1)
(k 9 24 0x1fc1a25682b51f2543a8bb1843e84a94a15a488648621a2a489497a17a17a23c9131438c4c8b715a2f4a092927a5c851824440cad54ca71762fc68847d5129444c9e9c617a468538529762dc4c8e31463a84789baa29382b495aa638cbe899122498648910e65f4c083131415c2ec8f0e22dc3a84a87513e1c6529a2122294c91321e852c62a6e49c31981126484b48a76844dc6495147c3c89f2c22da908692b40693926227a52870a4a1426289291a5f4248955e41fc2fc9103d24e4792108f38c094b707528c2f4491325583453d17a2641e9850e238c9c94d092314b90b929e52c9e9512d20c4b880d1c60936141e8a32944fc990991725e8a718a2349c89709294b4a0a11221441d48d12ad29a109216e234c50bd0e423e5d8e618ab797d13d2e42345e8ad4a44c84c94e194c10b70ad17e314c11363244b86287224c528e10c91e49e8b917a2642d2189222e248435169156184709763244995114e1421a43894717e544e32829085854328e38c329412e4ab8990c91722eca38a3aa25e8544a10e20c4c50508c224c708711c62e44ca061315c4959252aa504308b90c629c708bb2440991855710f1e4489514f4250b68c2074388e117238c9e85e98a3043d02f4932645c8690791d40ea5ca4240c11e569c204a5085d8b91322fcc10ca0c32ec5f9c6057284719172fa24c9c89f06219434875172384c5056871614e09471c22e4628e30f4234388795c4450a11322427187106a0e45c93d11f2f4328469252ae54c6488b11e2e4328692624e49e985314a89ad0a12943a8920ad24c0fe509c640c938a70e31d424cbb08f1261d4790720f27089f0750c42ec3d0a11244a48f8ca0f25e8568650420c41c92917a5c8c13458d)))))
(br 93
(br 81
(k 8 23 0x568bea489d28627c5f8738fe2c660cbb8159ce1ec24cc31dc67cb714e19e26e618ce13a30c95a060bf4dc2ad030ce50c4784b2c626e8f85f972a38a391f14158d53049ac633c9792e33654d1317d26e454929531614ac4bc9b91328e4ad0312b4e42749791e1024b8aea4247c39cb957c30c4dc2f87b2a6af9134a44acaf94943c58c2ad1f0e74dce315325e938958309862dc718b909d2949e8488a62fc6082441852b5244e59918249cc284ea42454e13144aca09272721534ad3d166484c188f92b22a57d4313d2865dd7313d54443ce315358cdb)
(br 96
(k 8 22 0x3aa724842b69092f11349c2750309d4fc5709bb429e89e89f93d2422b84f9024e57d0b926e8f84685c8d715c508ad1364ac6186939a4fcaca521222bad0a2a0c315d0f2a60f6a096e9f89250c504ad11a2c63189397e26c4fd030c34ac1ec27569226242a192f2622aa4a88211f282b4b3611a25440a2a4e40fc9787b2865044d8bf11e0c62f92524456c93890a7e40c9b89b5344e4bd92151c1ed0f62c0a6b78731364c43194727a4549c881a5e1bb27c6893d136b1894a7e2425b89ea1e16e18d5bc9f96350cb990336e5ad2b0e116e898b4a2e2065cabe1c2164559210e11743a98512a6284785f93e44c6b8b72d62a655894abe58c8b89e8bd2529d86316925243d2b12b13e1dc55a4217e4f4911292565081a52925cdb)
(br 91
(k 7 21 0xd10c9254959872de0c4b48e70959425584999226c7daf618a4bd3f10212e6d8b6294204b49c22be4ac57c7318a25e254c905738c4089b9c2192d08469b690868a260e14bc4bc7312e5bc8b87b11a2e64dcc30a138c1ecdb1ce0e125690a3e18658cfb1371c229c7393e12a8985089b2264093a19d3846192b27a4a44b88d15a294256619422be6884a4c362c4ec8115f12c30cdb13635d0f)
(br 86
(k 8 19 0x5e9423087908f07348418c409c20826889509d21e234338811d42fc771212725ec7962c62d151c239c898d7184338792524ec8a87f0e6c083103c8825c8718410ee4dcaa88f2762845c82097a2049109d25c08225c590b619c3487f1a22e430d210542fa9d93d0bd47c18d433220c343d252820c69f97b14727e4f50309093b544a391f2b650d2f13d13a4b89ea7227e8a85c9530634f4b793b13a12eaa8a123e9584ea9aa48818912761c2958a50912fc878bd22e44d5f)
(k 9 28 0x89825d2722ab0816f50d6127d6912674c599871866f4275911171cc688648c348427c708d12923f85349c2f987092534a094726e244738cf0fe62c3b9130e657ca4ae613a5753d070ae62624e981172156c285caba2628a8d11696442453d40c126978bd192284c295f1135bc1dd274e430ea99932d639c7093d2e657c9c8730b0a4e1cc9c97327a8991736c5449e94932624c3254725e5ac9b894a761ccbf12113b26eb78e71b662c4ecc33261cc5bd1313761c50c81a4a4a48a89da727183b89b9c640c398931664f4a18670e32fc2451719e39c2ccd71371ae618489b622e898d129a16b40ca391f22e62c45d131ae27644ca18670a6274499862ba688a389d1667188999e2067382fd4311f39c8b8cf1a21dcb99b62d89b8c328e49c298d71ce1665f8a39563f84dcaf92f1dca38933160ee2f9272b650c598731471fc1dcc306125e5f8cf12736c50ce70a112a2acd74857b014d3b0d62cc5388d0be5ac5f98714a384bb91768454c8b85f62ca48539860eeaf89e9ce35c4f4db43c26c2a86487313e27a9c87d1364884dac617a2491719f074468a10c50a736c618670ae27c9494738c3842ac8a903245270c31562f48b9130f624c3986294d31657d8d1b638c9d89f1dc174234e11361ccd10590e327c9d03ec9d3241dcdb1ae28e6787d9866441ec970621cc2e8b314e4fc4982e8fe2ac4d85589f2f424503102192254a49a222a3148d5a4172248510d22842e83c98d3442cc3d11a314408508c20e64e8b797d3844d8b789da3e7189489736d211171864dc6b8970c32844e8770e1344644b90ea27630c8d13b1cc4084f8d12f41cc4eabe192598931971864f4598e322e6d89b43c8f)))))
(k 9 25 0xc34f4b597729e49cbc8d1102122a887513e122b882752b24e5e4a88a093d634cf08f4e44dd5f1ae25e314b90c51ae29d5309799e738628bd51c4bc958bc97e25c5e8b910e55855d2f0c55c45c4cf15a264ae959292554af95b08705093a618d71562e29ba5625ea386889d39c12661aa617ea1a2a25650c54cc512b33ca38871a27184f8a0aa62641246d0a9a7a5986d93f1ce5584cace6d457439b1a2264b835d791564acc6aea1722acbc93d25e28492b4210e49c898e718635c2ea520d63ec398ab12e2cd37015a960e71fc55ca308639892a9e2969b8928b315c44c738bd9860ea6d8a19f61922b83f889af628c674a422694839a563ed5b0208a34ace103f84095aa593e1864c51707513e2b45095d49c2526186da4e8784889f2562847d97b1c22ac39cad12e0ce384b89691b654c5189f2cc27c70963256d28458b31421ecbc92b13e5a451b2613e2444ad3d57418636c3d43c28c534c316693a3e4e8a58b795643c5fa8e4e40e695854c879432ea958fe2fc8b843a7659c5988b04a47f4fc4fd1f12b23e2dcdaa965bc2ad5327627cfb0e70f64b88f92b49c28d4729c2ac5985398615a928c925662c39d372b62fcb492724227c6ba060ab16626247ce717a7d85717e1f653873a7e1ce1d5030bf1664f44c8b72525042cc754bc082738fe1566fc5b9970d747c54d3f28259c2b9b61b68b85e5552b25ac598bd09f4a47094f26e504978689ce2b4a386d9ae29d2704e89d555274ac3d96f2824e49f86b9f60fe2d98d12f23e634b78e613aab94332640c4ac1994e2dc508ad12261a2a06da9e47c3b98527c36c750b31464a8ab9f64dc2cc4b8a30b25584ea7e156a389b9ae1f6538948ab1ae5084686d12a3ec4ad372dc1c251a1e2425c836cb317e2e49b92213a1ccb494135a19c2295511e11323d850e14dc5d4559724a4990bf0d74dd03314c1))))))
(br 96
(br 94
(br 138
(k 9 26 0xa928a224d48a315a254c89192822fac28911325645094698af60feb795d16e16b44c8ca7226e638db1031a615e51a8e17d4c53f0bb6ac3445092226e1f6b7a8a2deb989b8991444a5591034f45ec399530a34a463973206176468a291224435c7f4ad610730814c4a5a2e2722723f895ad62245ad531615644b898a8257424aea1024a45594718e4ac9ba4e47c584ae8892561cc9e95905b14694927024a8a8f851a062b259c911312523fa8626e22e39d451a62cc4f5671460ae5b8898d640ca184794e2b2a98be9716144084dcacade224a9aea2b22489ca5231c85a6618636ca289713e26c638c79ee2045b84d87d92e4cd0b08910242c248321862b8a08c31413ecb58ad4dc36c2b9562b24885b8db06730c9389706b42c36cab122b186188594e2044689128c15e5586b98628c6d8fe0d742c5691315e3ec36c91206b3aae10e22421c53899122409471031ae0e65d8b31860e6699330599029482e9421ce478ce0a366c1450b1862ac39175142a18a198f12e18c4f8c31566ac7391f2ae54c4694751428424aba1022245d89b1ae50c5596e0a72cc5d8e72ae1562cd0b1865751712707a15c5d8a2a8216e4f91927a2824c8bea6662450575286245b10693220ce9e95d2a52f)
(br 148
(k 9 29 0x1ae4bc899432e655c9d81527e4cc398299521133ac564fb2bc1c8810251f65b8999ce1423ec899561565687d8ab9ae6d89585b93e34cd10ad0966186b8a99b634c958a912e4ccab9371d656d0f03290e1b6b48fb1ae55c9990f49c1fc258670c350c2ccd712e55c9ba3e1120ce6d8c709f50c36c40844a266b85b9a20d65188f0a11468786d9862ac3ac25c7f2cc0561cc7f15230cad42c1022cd0b0811b45688f15e21c208553244ec858e716e43c6496715a256559470c64e4978ab8eb4cc5651f0b32564cd4324e192216408a11122ac758b731e0e6478b33ec2b45b9460f626c518409d62a855c4b30ca704794206512c8d0821521c87308d2cc27c9b2160546d89716e1743442dc9b12f1462e9020c2ad24cc9785b9594943d35225ec797d18d4e45a485a7a2724cc1904921e1fc4b86311a9f92707d8b64bc6daba04a204398152b44e497a8a44831873324bb1471f64ec4952b1435dc28d0b21e286999532da4fc3ed451456c45158909eaba51ca994b3a2978ae87a137565570895c431e342249126a4318a31454cc598a628a08d15ca11142ba9295728a564a18ac88925e204858c90f4a715949c5b45b5432aea08449730db35cb889ea8613c54d470478da648318b32865d81e8890736342a89b20450c9d9a625c518bda4e31e49ca58892b56109b92b29e2dc9e87b112758d711e2ecab8509b61126989599b674224152ce256a192715a1d636c938d34ec2249b8a31a6998449529c8858509b627c1ccbb0db2bc4cd37344f7)
(br 158
(k 9 24 0x15a2cc2b48951ca292b1ae2a4568a28ba2dc16cfb1d65384391a1462065985b2042cc91092a3e2ccab04794e6382242e89710228cc48510d20644d94e26828c758ab0b72cca7112112338b392231c6b0a732427240c758b729c264b30a72049385398e505330890322cd6308924a9b8978ab94e2dc928ab26e2bab084bb1e0e6b18959124ec0daa5a660e628c2ac9764c7585395340c2dc2dcc911e35ca38539d6224558d60ce29c4688715668c4b93b0fe3acc70a724a12b625571323eca188928254a1618f42c9d88f0f630c738af96e5bc208298a72cc57cad1372a423c8908fb4255843c8f12e0b6559b63124e42cd61282564b7859aba2ad5318d2b250d331672620ae979332862867389593b1865cd6b12f47c8ca8a08f0b6128950322c29b95e5d85588d0571542d84931a3ac5b9332a62168c86350b55c54c4ccb345c154c693350cb78d298e2568789b96149459c4dc928c75651f07d9031224ed610e62dcab9532564cc4cd0b18e4dc6b8978a0a168c89d92f47c4cd0f00e50b25e5dc2892715ab086911a4ec5856f127564c2a4a25e4cc928979d623495a72368a19172324cc2b97321e47d45081a8e4aca28539564dc4ad592722c2648b3ab616e3ec5704b1928b927574f7)
(k 8 21 0x7711726c2448f21e2768c93323e14627d5709ba625080a48107f28461a5e26e1dc2847b4e426c518ca44cae8d12d64ccbda16266a39892d2564a790f1974e44ad751ee2868f91a0815149c9612321024794e11e57c9991f1395d45387319223242d7d2d2614ad14308ba562ce8c851d174dc44d6d13750c4e4565452da0c8fb1633926949d9394bc4e4a2afa28e4dc97aba5d8959172da5a4d29572c68789ba4e0a74ccba9a90ae694b09a113363d2514321c2ae4ed37352644c696d2a6176a18db25e17668497a8a28ab48c9a3234d1f0bb0432bc6d94522e25c2ec138af2b24f8a9a6626654c9b89b2c6504530bb1cc5b88185325e45c5b8eb0e655892887156538a289397668814917232156928fb1a247c4c9a67b8256ae861a76b08a0a3e43c30c4ad4322654c7590f23ea28691a112550c899675c44ad3f1374cc30ca0a5e15616ea093326ee4a16448c7))))
(br 80
(br 100
(k 8 28 0x1291162745b89710e25e1881d694aba0244e99905593a13a0d48b91640c634911b4438823420aa0fe0ea18aba21ccc8829283ab129789d27655c1048b0aa3349c887075174615d103a86d4a48baaa1a43888f074bc8458aa9391b43485d10e568959a11644ac9512b6c419c256ab89d206d6a622ba166a1a3e15aa689c90323e4942ed130e624a4e5331335344f88f9860f621c4f8eb30a4bc8b91323ead8ee2ba2ba8593608a494988bb0ae26c188290b221c4587706a534668458ba0444a9520a95e42a55725616415531272216b089b117574088910e21754509b05593a0a727c59a5225c4d8fe30c1ac4e8ad22c1a80fe938f72fe3a90e0730da2acad19a1fc1897323e15c4f86b17629c8f0f708740c4d88b13e30c998ee099a4e3ec4109d6341a88f09d1dc3ac5513e4a81b52917521)
(br 109
(k 9 21 0x1762664e89d1cc558b716628cf728622e3ec898b789d4cca18d123c3dd450f715727426d330692c23b8b098a3459514706923c3d8e72ea245d10e29251a50b0f7684a68b793128a4951f07b90b584a191724e13a9991f18a09a989a9342534091720c54e44c89394757426c9d21647c988592da362a688fa8a112548d10845cc26290a7639caa9172ea44c1a4a2aae216d097924e2ae59d1f08f812a68c6a7228a6889962423422c438c311a2444d93a13a1d87b8891241a4c509b1223dc519560b314626c4893a2ac9faa60a32acfb0468e628c3d96b29e554a190b24a6885584526449ca3a720e625c1dc4f17643c8b9132da2444953923d590d110f2863ec8906910e49cc7a264c45986888a1333dc9b0d721e858564890d28f82ccd718643c318a908a4e8458b08f650c55c7f173274688f70b913a2dc7519f30a438ab14351c3dd3907b5ad4f0f71c431e4487f1ae5546284f8824c89d83d91208a6897615e5cc4481f9ee15e5193b0c613e8589716e0e26191f4ad29)
(k 9 31 0x452eda12e643c6392b15a19c5785915211a4f85591e2446849b0a90d6438ac85a1f6cc9610ab25235d210ab0241d4738af10e35c9903aa0653854a6225439c5d9a20d634813e156619152664487da1626ea9ab20ea7b8ac812176948458c32ae254549032661565d9d625c6b84390b12225ca688b31c6642244854d2acc28970921cc638452522a47b8d21572acaa94d12a4c8226abab2084b588b0e628c3384fa5243c638ad12235c8d1211594542ad0b2aa1225d8ad28a254398979a229a639ce25626c4886191225c7b89b9a24a44d0411a219c564ab09f1329488598e51ca7045ab22343487725e5845791526227c22cbb3145d1291532ec63822cbb122558a2a3ec48a391523e0e6638759462ae28d2714729c4e494851a563ec7595e2cc42c8f8ab0ee56c55d290773ac6388594e24e4a42fe85aae0bb49d210999764ac7707521e1b4559392565143b8910ba5388598eac8cd857a862baaca2a6185cc2e9863148f8990bb454a3a2e0af3369590321c3ec234ab12953c28d0b08940c5984495a0fe228b58ea0892acbb08d22a1d48187b17221c7739c4b06184e88f1141089b13111a268a2af2c488924a0da9c8228ba4cc8a82791518e42c4548910e1cc9588a8e208f114f709588a5581ec451154ac9d08f986baab202352b13e31e208435649888f114c50aeb425e48f89d3a20c69299912a6c4b094d2424c42901d45709a1742247322e4ac225750891769283a98e255590754c48a9a21122563a84cc9f2864c4aa8c7166514618248890461c46889e1a2da91a036852278618e69c83a8561ce1751511521c1864482a0ba0ea448c61f6548974a41d44785928a0643b8ab3422a42d8b31462e4c489d03b8ea4380909d254a701cd0b01a08c1d8c70c613c598c50b6188a711e26c1281189211a1a877077114224592aa4542249710e0891b45d0572545d54d264b7)))
(br 206
(br 115
(k 9 30 0x1c217e0d6409761fc9f0725ac1fc970ee0fe3890f18623d330949a25749888f28a2fc335252d628a4b87329e6d8ab0b38fe42ca90399522b84695e0a32f626827d8d1fd7504697656862c5c8ab10e0fe94857204a706d86714e2ad0b1ae14e5690f15e15d570bb12547c8c92208d4a4819132325048b95909a9c82fd4321631ca78d115a4a8990248cd0ba21c618991fc598ad12a29c42d0323e26e8b8bb4541a447c950ad0ad1fc518af1344ca9a28259c9d849d5928e5c48f93f296575371215342e51721e15d50c458c35bcab94f10b464be8a690b2ac55d5b13329c0b39f652cab93e2b66b8b711a51d4315a30c53d7d2ba43d290ab2523ecd10bb16e25c458af0db3446187312919c2b8a71325d4ae8618b253419c8f2fa0af2ecab21e245250a71f61525da722821025d92a2e22529ca2a4485582eca693e1fcab8d718e29c5587d8ab15d471161766188708c8fb51c990bb28613e949472b658cab887059244aa8d728a25256902176266a38991c26b4c28558392a4438ac945204b5afa1f68a815d250709f63b8a709f55c6b892a1e13294899a8621ea283b8564545f96e12924e172999452aa24a5f93e04649cbb12547c8b85dad65cc112a19ae24a2a50f133112614bc9672aa44c92a9a1454cc928ee24444d1536c9d)
(br 129
(k 7 22 0x2d64484f8a1855a4a534b09cd22647c9f93a36e9893915c28e4481ca6e31cbe8a71925789b83b93ac589f21647c5789711e31c5713124a4e8653160aeba8ad1722242bc8d1341c20c48927e44c668572aa23427d252b6254649322d62565ac899564948f9553142aca68bb0ab584408c75041c2a391f2d62724c5574544e41024fa6e9984782bc4dc2b8ba449792c22655913a2c25389c98e057274c91722662ed7d141454c3)
(br 143
(k 9 30 0x42c5dab25bc3255b13236c5796b28e5c4a0895a9619236cb798d2e21b6cd9172765d45695b1c24ccb1885a6ec28484891b642ca29795b42de4dca28b61a55d0c34544a4568b9053514c882a9a24549baaa28a3841dc5c8710ae3845991a16e4b8af0d72541fcad0710942b4a924e999372e258c8591710e30c2a4b712a1528785b92e35c2e49b95e1763991915a51c30cd313728c89089a8a0ca4f87b3161212dd3324e51c9b85b9862e4568a32324c49d0e10f72dcc70c32822e49908c8772742b8993254d0a9044a5251c69a422649b9911295045c91531458c8997315e5ac6b84f8b908929cc69292d62b44e89496f2648a986216a382d65ba6e35c3452918e5184850b31416e4acc334e9989992b45c2824f8812e644c59d4514327427d331474ac30c4f84915e9489892928c5358536d5709d8448d12ec2ecaf0ae55d4d157102bc8ad2d613a648912564a4216448d111e4ac948b315a15c648a722c15c6d96e11229c9908b2d636ca28732622b489aea28e629152ac2044cc29d3b224948b5a9621c858ac93e13eab8b593b5745cc879b61772ed4309d0ca204911ae32421e9b844a52a3862c811b6102948d71922644889b8b4a86244999c15642526d933122324b790b1c5850c331c16e9d9331a660cb589121e35c64851a8e44c234c71b63b836c6658d1dc94aaa1862a5310b7b1a11a0e6448711862bd2934525)
(k 9 27 0x1316b4a68f722a1b6a09452c62ee7d93718e1ee5582ac9f11a898c914e0eb45d890892f2564a69862662660e62cc6515210ec29b626ea786d8ab2246384e840a521b6a388b10e2ac3d95b1ee42cbf15d0c72acc5089266538bf93114e18d2b0859275742e80911a094448311524c8908949b6618ad063b5a5bc878912b619c8984d15a4cc4e847899b7e504ad8f727c4cd571171b62ac4591338436c3dcbb132c48998c51ee3d8629735dc2aca70bb30c770770771ee6d8c33243dc2e830c85a6e5589ba8e156898a3a723363843382b0c63eca19754ac5141a52112c5d5192620d33dc5d9022262ec9b87b11342cb58f70ce50c7d90f0962b468a522f2274c912511e2e494a6614127ca58338f734c43d5710e04927c879672665f8629562cc6b4949411ee4b8a0a2e1ee1664f87b976c486292b5dc2ecc336c5b023c9493e14c7b9390953ec258998ee14e688b644c50c1ccf721618c898c34ac42c598c322636d0f1290ee254c905b0398b662933116464bb119224b74ec1562ec618991128a92518f534bc8a1ab21b69d83884f821a6663c1ed6b0ab28c9b8870e65dc619252244c8b593b2aa468ad4a40774cc8910e2ac94a661dc4389b22a22c228632264f85d82e91250c454672a4454a308d2445689912a31c9ba8e17651c479c211a0ae2ec5d12a144b70488ba1c444aea24215644c7d9291c2469850b72548a84f952244c519210e044a666d93e35c5192718a234488469722b44a828cdb43c4ecb9ade28e7085699245c2de4a5432ec28d3718e146244ab12712a45c6386da1e4dc3d9667b830c6491e314948b929caf))))
(br 52
(br 115
(k 8 30 0x4bc18e7d8ab1662ecc583da664544a52113d1569782ad8f216a28ab89f4c427d4120427c55a7214e57844a9a50ca70da10266871282514aa8494fb2349e84f95222c4889293a13e3387d8ba454c698909f55c50c870b358c15e1ca9a1972ec244b310e8785388f0fb2ac5984686d24443a7209d2fc548870bb1744556413a12565ca711a19c478af05d4f5590e22b22443884491e22c468961d46b8b315a6184e86b11644c2f23d93908225cb30bb30c2ec890ea2be438c593923e558458c72bd6b04e85f8fe13e318ad2ac5d8af0bf50c40ca70af54c23465c9f22653c6388f4cd471131561cc538c30ea274ae87b1664c8484408990892ad292622344885da3e5146151508d2cc2cca1a1665c2bc9ca9e0ca50c50c459764e89288113a454a18e215615e454ae95530a50c8b88d216244989451022744f91eab85589f2a42445d93924a0b28990b2fc2c6558bf1dcdb)
(br 129
(k 8 24 0xbaaa93a0b29c8af29a504908292621c41042e89a5e4568a90f716b2b44b03b2042049f09129a2a4438ad2420ad2ac5d8c194e1366b8c31312443dcbf10b22c4384d85fa16a785d8813349d0bb1162447515b4e4c910b10e54c5595f0bb27c579392824f43a88b1a635c47a8e13a245151ae8f8bb0f61761f95f0af584484a713e2b27b87ba5e4545650b0af21c23c2708f4cc2bc23cab4dc23c7311f204a391211612b2ac9098642c30c9d12e26c56861a5e11e4849f28e2a44091a11628e148a914e2740a98a1593dc8f93b0f621c1749f2b64cc5790b18a29c1b4a916151c9b82713a4c89981b52f26649caa9370b357454a823144e97912725629c4385d15e2b4558a926647c2c844b0a4dd3d1792c21657d15d534614c69892e22a49992f22615abca72097b5a2ad3d28e4085557916b22521139324e1)
(br 143
(k 8 20 0x10b08f2524f4ae89d30d6b04cad64ac39956226628a706d0409c2b58c32cc1c2a693e3ec22d4d2ae1b4ab13227c2bc5d07325c27c559661763dc338970ee4e92b092986538a91022566389598aac82ac57a2650d470c307b1564e86715213a5d85495e26644c858ad25c57c8707f35c5149094d0aa1ac5389726214c6696616630c8b13d1c41ec2b4c317622c751710771c4913246149594328e204d305987baa64e8d311608f2cca91222524f89e912176124b889eace2a48a8912bc4f4c29170ce49c6b8811162746188955c55d3305993b2b24c49d10e1525cc5d8b323d6f1570c323c698b365c2bc98a56131132a98ee24a31655cb493166c9d9411224acab08f514db)
(k 9 29 0x9d44c2664f88f36ca68a7039afa22cc709f35c484649860452ac4f82a5532ec4c82707312caf84f8a6a8e4dc87b0613e3d855d132be1edab25653c7590f24a51c9f89144c9393d19b1b4548899761247b9b615655d170db18c11e3dc0ec3689f0d6449b629c8b8949d62ec9b8c729a998234db10e27c938c726e534b30db252a18b89592c2704b694d2a649c9289baae6b4228aca7a0db224568a74a4c30a18e111a45c479122ae7b88718e2cc558bb484096186909330c61cc3dcdb226478449321b64d91506d2445f8ad08a1b62aca910f1765986193345c3ec5992b29c2de5598a17136c909aeb983ecf711729c3a94d24a114908cd1332b4c92bc57c25cdb266334812162a61132acaf15315e2a4318ad2ec2747ba6658c2ac7b98e15f24a649b7082564a39290ae1b49583d95e2243250b1d6538478af0e21043687350c57c5bd332e62bea1864a2615c9488911a2bcbf1af28e6989c8549925ac358bb2cc23c599320e6124448991165ac4e8448ba628409251d643c9992b226192b482a57942c2a54d0821561b4890c95742a54713713a2f24093e18a2045493945c5754513d0ea4949c8ab132194628b2112909410ab0bb5ad913840891ee4789d2ac3585718a27c2a45d10250caf89921c0e41ec274c92625388b0a72ac2749f1332342b8af35a1745689930c23c2fc9983389d4a44793e1223a8991272cc2ed171131332fc7708f30c176b39122425781252921c27411e4698a5585f8559123189987513223c264891f64b8298fb0fb18c2acc508f4ccf736d3b))))
(br 38
(br 115
(k 9 26 0x8b0a318e1465f91a0e65d86197215c2ec4895e0891749485c95a24a1cc8d27c12231c6b8961225791e1211745c8ac896514639472520a84688925c1944f85d29c18e564358965989e88d2742ec5d93e8593727e45c938c716622a13e5d89294e31d330a362c2fd131250a423d6b09f176274d787509f1942796b282454451a213e4588a88a95f2ec4e88b2342dea194525223cbf97d2a631c899331f62ccb5a761532fa1125da4a2e5030a322a2065f85194e25c63aae0fe0d65f91514e224abaea12e4c4a092927a9783d88f12e2cc488ae4084541f69b9125196f27e22c2e49728a21e6388f0ae0ee5384484094617c638da0a3224c30810da1f64948908a0e63b85997e07a8c8399861f68a833a5e4e8274469125d83988f18e1ac5c8bb2bcb7023c6ba5242ca308215c2f8970d65145988591a12e5d8bf06728a554468bb2324f427cb717e2ccb912511a204b58bf28a55ca184499a11a5c93a13a2cc4785d0ea618aa9220b92ecaf09891e27a448bf4540ea94945171454228b94e4db)
(br 129
(k 8 26 0xbb19213c958751a6408a317e09d96614e5d9024543a864aa64f835c810e40e46483b27619c5f8d317631cad0ca1c42e84115e25c216648bb0c62166b8670aa0e44795d0da344208710c92b49b13123e49c8c95d09f0f62bcae8b3494a08591614f48a8d12445848b06884515a4842446d0e424436992618c50598859924085d9862b427ca311625c6289604b5649089d1ae51c35c8112e2fc6991215e1022b239aa60826389d1594dce08258e22b21c8bda62186908d123419cb9)
(br 143
(k 9 28 0x192998c51221ac3292b0ee2f2538412327088928e1744684885d08124ea1925564c788d28e0e61c85d06511a1d43d8965ac1dc4695a08b50d173841ecb30c9104234c52ec94813e40841384ac8c50ba5aca38710ee344448ae10b384c712e2e42429d95e28c16322c6386709f1cd0b0ae1ec22c8d2662ec1144593a05128c771ee11a6285d89f23c274e110b2665388995e19a2e43d8af17629c259f62663ec859665b8469191a7324a68538f65ac59859092514948710ae22c2e8b78c92b42cc6493e08b2ec12c9f12228c46917159464569122e41b41b4c92741741cc4e91a1b42346895e2cc274a72dcc31a611219c5c8878a68fe23c9283d8451025d91514d51c5c843cb730a54c9994755c9d192174224908b90ee3a92b14324468854c811721443a82293a23c6189111a518a08bc9252de4494715955c61464aba234102449a22e48a8aba8a242495a916f0c690266cd14c4534abaaa193554948d1352958aa9224f8408a3464db)
(k 9 26 0x12b2044888f2266d89b22e1b65b8338f64fc4f50f089344224bf11322cad828cb73ec6386b5330a622cbb9412a656c5187509e4e4eb10f17e2e4978c708d26cf709b25c4f47b9921ae5684bcb729c5f45684894e3344598608d08d2dc408bf0bf2cc2dca72743a84e8e12ce2445c8db2246981b6468ee1b4388910bb0a69766d89d2042fc5d0f613311e3b9924a415d0b05711e1dc0646d91a5b89b8b72cc102648b721619c598b92521ec4794e0db1dc890504b9122224939b62ccfb0771222ccd327c16c6d88d16613e4e91608f36c2fcb718e1025c8b312229c6992e13e3245988d18e5683dc5d90b16c638d315a244d105d16e1dc4596b15a3243ec3b91223cc34ec0a44a48c9312825344a53d1212ec5651530c4853b13751c4f81d4368f722a4649e9411c2174891712440493b0896b44a4224bb484db06d93ec28638db19a174618732522ec4b84787318e4a44fae21244d8298e26481eeb789f262554289192561dc629730d611e5d8a309231c311366b49d9852dc0412ae8a89711e16e388395c4948db19a1b4c284f9922280f66d82ba2a30c5f9691364c435a5229c2287318e1b4488513441b6689212e4af))))
(br 24
(br 115
(k 9 25 0xaa2bc259461464689c9861fc28c730d725c194a90668da1cc6b95d26416c6b89713205b44ca32b6878398c32ac2dc3f850cdb26e23c488fb0894a45c946186568449521529793f0a931c2dc570a325c1fc3a9568f9034e4448db55c9f1332443449713358c2a56b18e35c5687d9862728c85ba6e1f62ae2acaf51c0c34cc7549c55d3f0db45c8f83ec8940c97a2a2261ae2446696b15a5344848f8ad122b789526e4486b8c61ccb190322c4e4229660ea51c5c8ab07512a28c5c8bf1b6094ac94527c1124099a1662b83a9312443ed1507f2e235c2b8bf15631c9f933166948448cd0a31d43d8d728618c35cb343c36c224225132dc4f4b30d725427d431a213e5588c9222fc6b42c2867d8af1312cca9836a4a21e6186ba5e40c558b91292a42e44f95a2ba488ae8b71324482d9331668a82e8b3252206a38b74e4a70db0cd27c708ab0925741a8410b24e4102538ea0a42894d1861145485d15a0ee1ec2a47f0bf28c124ab16e25c3a8af0b90942fce10a335c65c519730a32fccd0b930c634ad23430c534ab22c0e6449220ea2349e92f15930c5b8db25426630d2f2b22444cd6b16e5fc6d90b454bb)
(br 129
(k 8 28 0x4c86891a2a451cc50992242657d0c5114568c92ac3244c88911e5389e84ecab11a488952f2314448671ae2b85dc7b1772ae44ab22b2be83dad61143907b15c2445d15a2542254109928c22c314990363444b13b57c122558eb51c564a391a1441f86710b50c264b5a5e3a84c9721662fc4497506b3ac669151a635c4695517657c2b9021121162e88f89614e4087308123c51cb92662426295527c2ec2048a9565e44a89d8ab29c2ac9f04093e2642644b1d414e558ba2422f24f98a2664acbc95d0acac28c88fa9a23e62862a428582a579324e1042c8f176254328ab1b14541dceb5ac4f853455857224b192b0ca1b439871044a6e1c49105742c639151572544545d08f26e4f885966ac8639921925e45990b13e4845d86511e18e23c951392245694e2e4c3)
(br 143
(br 87
(k 7 24 0x54c4a9b6a18ad12229a998990e99b63986d94629a59849d6f252618568a696e9b8618db45c2525b8db27c234b918e1122642e95614349c5593f18e4dd47179384244569921121863f98b0ca11e19c4c97736cb79370892dc5bcf718e92832494ab22e433947147384a70b72824c49e9531662acc51552b28a8898899863ec534db1535e41fcc906d48454c639d34cc4f855b0a19a518c28e62a6264b90db19c2dc8a8f718a35caa8a34dd57)
(k 9 29 0xc30c3073504b708927c4883a9c2156176708571321c53d14535c15c5599231c9585589f14629aac85da2e6d8a68a69f60ea4f92b3dc5386d98a1722ac518c5256186b18b7a423245685c9ae186a28a912e186638669ee1a253861a6eab82acbb07f2a4a28c70ce3149b84b9f651c68a5e25616eab8ac986335150ab1460a767cc308b45c549470ce614d30a3a524f4aa96f18538427c6718e16e9b89105ba6e6183a9921c2568b8a621865a451aba16e334234a316b30ca283908d2e42249e88d264708ad09f1766489e8e113227c2b48916654a9a08128c5c823cb71724c89510b21e9b8519f61864885b95218616e518d72341ccc70a91723d85b992192568a706b96ec288c86da164fcaa91318a70aae1b62e4488ad22a314538c711a514d3056a7a1545187313e5d4948a70da1922b4c316e1124891518a5586485d95631ca38d31864dc51a5e1f9430a915a3241288f06495a51c478b7152558b79c231c16e4a87217630c8909f35c38422473514484a99793341f6344618ca114288992e4259b615c3387f0865bc8b87b0be244898c308b0f4538950c33245691518e16e5486492e13e30c7311926e70830d1316e36c39956ab85d89b93e29c288669025acc28a928e19c4b8c91ae2b44889e8990ea70a4a1ae11e5184c96e0ca2e4a394e2a42dd2b0aa8d136ca696d2f24f84ab0a075345370a70a67085b92e14e5686b85691e4a461992a189583da664a45c8a72162ac3dd4b2ae51c6b8c70b3176518d30bb2d6618619121692dcd14bc5b))
(k 9 28 0xa312e6daa64bc4ac898a317d4bca088b2ac28cd708f3241a28a8eb17228c6d88b19a6187588b13e2625596328644c698ac9661929984789f1024a45597611a2545d9860d351cc505d8f631461ad618620425875a8e3ec890f717625c23cab0972fc8b8a0ad60e6598468b9122338c336c58ca98559b61b64f947047976998a3a26156988558a7324384458db1d47d84bca731c3ac488f7272494b587b1322e4548ad14e3ecd308f26236c7d9863ba7628e06b14c5388598636c5d9170ea4649587715613716c408e61723186191244c2a4b34ec2ad152dc4cc4cd2b09922a9390f26e172338998b945c36c4f5591535349084b30c49ca31372fa5c4a78db28255529179141534a594f1461768a9292ee5b8989192f25349b941256a388b927232484e10ab0ab1465b89108a2a45998a12736c7d855a265bc4ad770db57c67d3d0b943c454b716724e61889a2e16e30c3388f2d652c8b8b34dc2dcc50bb18a758478a315654d475843145dcf74941765b8eb27a0f723cdb17231c3d89915612a61816e44b0a948448ab05b2445c8450a23dc224b715a6882d8971162dc2586715a2640d45d112314a94ec2a66d986264519371d61442287f1522fc2e8b911a949412323848b81ad2b2ac93849cab3142dcfb0688c31329494d30a8989989f0ab0ea3884513250c4a89996e1b68b8a9af24dc7085c56b16e618d1455570731561292ac750fe15644cbb15a2544885d8ab1ec2a4e10519567b8558c61563dc9922a09b91e5596b28ea99171172cc22e479d32661322dd2914119c22a469721763ecab36c50c494452ce1c40744b2521b44a5211292dc59986b981b59919a2a4908451862b44f9920c612218a479212523a8e112a2a45c83685992a4c94729caf))))
(br 115
(k 8 20 0x2fa4c8a913e156518b31f68a856d032ec4a52512a0baa688c93d27427c94a8613e174948991869d831d2f0962aca689f1864fc2244fa863ed1f0a315e3ec25cbb0b92cc4949f1391394557d0969985d8b914627c4c91525231c4e98f0a355c204ab42c4a45f84087f0f6254bb18e2bc384ab51c50c7092112f286a289f24a156948be90e206988a38965746194e0b21043a89b89d2549c9151322166384ca521863888a92e3441023a97213a5f87d8859ae2eca697d27243c4b887a2627c274b9276448224bb2acb71472865f45f49995d4f455d310b909d50d5509493aa282651f10b274a093d53442d7508949445454a720ea28a4a8229022444b89d91613e928b32ecdb)
(k 9 27 0x5c8a305b94643c9b8c71ee3256b1132ac2ad5b13631216eaa9f6282458898fb34454d3f14e22a6182ec630a71cc458979561ec2ed5318e3ec2ac7b9a61562ed131331765b83397751c2ec2ec73122224898d1095166228991162565c8599f6216638870bb0c54ac898b32ac244399a613e13e5d8971522ac458a2a8e2c25f85d96608925d2936c5b05d8b656c9990b06645c988b307e5ac339869d84a4b705d30c3f8c9129574574c71552a64f8aea8a19c2dc7d8c725c1cd3709711613ea2937186708aa9571725145393f1a22b51515d1861cccd868a2e558a187f2b62b45196b12e4dc948b91566849989125e2d6618c914e31427d2516e5d89985185ba162cc4f9b60e6898669f6324278a70c931c64c6390b14e5ac9f8cd38419c4fa4e1b62dd151272ae3ec5695b14e4ec4f9332263d81cd9b16e454c3033a8a35c288b912229c9497617630c45a2e1c20f65d8b59863452f0c334c2a42743699530a9393d28a152ae897a2a1ccab0fc2ec5195b1f62444b88b0e62a6898ad0bb29c4dd851271852ecab15349443c2745c976548c28bb35c638b5a562a66988a96b16e618898d31b631c671dd1f09f09b43c1124f95613e338c308917e4c89499a2cc1ec4c9ae1125c8328ab2ec538909412625549e9151155c45d41d0ce4e4224558da1447509f3140da4c89b176648618c91360f64589f1125685389f1ee3ec288991b6324c68c506d13c4b8bb22a5c491059a6e16e638c5254af4ecae9530569569e91f286144228992c65543392b1ae57cad9330d729a494ae9310f63445fa162a65d94108127c2d62050b13e3443d8ea18e14e5584c8ea618c693d2aa2fc9d09ba861dcb093112a1c42ec671361ec578d351c22c534ab16626c998c315d68427c4d97626255d7925e15a31d3916942c929920ba28e7084b31503))))))))
(br 91
(br 171
(br 117
(br 80
(k 8 31 0x95aba97831d2f26c618ad0ee1ec314a31125bc06b28d2f4dc26c4b91e53426c4e4a6892ce84d8638ee4ac2311507d4a4b909798e3c818e948da71863c6d12928cab0a318e0888b8ab2bc31c9b89312e474718a71554543c93329a0c57512b24a2ea63b0a0ea266138711866744987b274164a5063899172399752961124b9150f236c5190209d5749792526e5bcc89390f227c8e95130a2bca693135c1924e4709435747d863a2645c5297514e36c61951262475450ad0ee1e43248f0fa3844a48d1021924e898a2a28c3d8b92ea27c538891b6548338a71b61ec4988e92e35c5189d0814c438cc313e0e2648a92541dc4bcc725631e5485b06b4dc528f72e6146a188914e4ccbd)
(k 9 27 0x9f27450c8c82312a2ac7b95d10b38c979921c62324e9c21522189492b22c6d84e87092a6183d83a92e6385c4274ad3242797522a4e4274990ad2e42755d0621d42e84e91a22a6284e92a1ae31463818992274550189922646d09f9ae1326291208d1721444e98a2048a91929a4f4474c3262518648e111a254a90c90da0da2a4ad07d2e4ba854a622342b5410c923a7084a4c95748a8c316129a2b45c93a29e5183689513a62b024987196f21e4e44ca724745292b13a2b4c70ea33a4482e2308e16743a9921b40c4648f22565387089d2e21b4a093131444cdb1ae15a6182751517229427ca928c1644948112a0c49893315230d4b0a2a2a42c3e8aca322e6a084ea2e0fab883ea4a216a6aba1f64ac898c322c9e8474c554413a448a518a2ba5c8c3262262204c709d1b42754b1331c645c958c526224c4649f25e5745c93923a30cc913445c399470a360c8990b17727642c8b87938c22c8b98628238c4dd0b1f6474c70c310b4dc5fa6614a2757117728262427d0b1f645c8e90f14e54b023b8568e32e22947089d06115c4d81d495314604708f6136208454e11344f88d0fa132a08890791921884a92911a274475852e213a4484d2823884546d27209a708a22a25c4d70648e25484789b1561d4519151c636c6b8c528230d31061533114959312e4af0810f225643c6b8ab15a25424c811842fca910b3dc538ce9610f26446b92b27249489033ac227c510a926e5784948915ea88338b90a25183089723a5649293d11a1b43e8792a25145585c9522284b885a8624c8989f13728a548450b61557104997233e53a620d61e46b8bf0b93143e89513e126988a9324bd))
(br 123
(k 9 37 0x28c57451a569794709358c228a704216c4ac9d116146468648bf15c28d6b2821ec5288f2ac57c9b13e22a2584d11d24a344a894525257c4f9412322c258c689452a25048c93d1329797a2c68b897b0613aa190f2961721563985588f2f42f50f28a1262646293a252258518f6146c187d8be1465289b09eb261ec4785f30626c554a127e4ecc7090a7e45ca392f27643c7d94528613c9496f16ca582d8499f645a161f62564bc4596f2be64c6382da522fca090f27e4e44793124cd194b306668514a1a568f8678519214ac479b311660caf96b2c65dca59410e6134668978fb2d62243c94f11e52cbd22e43ca1ae61f647c39917306276a195e2822bc499312421cc8b91923e0fb3365c8b612aaf890ae64e4948bf4cc2bc4cc334345332bc5310f61c219631292f45085082997a204a308e90f256578c508927446ae22be8f85181e8e647d8b12a0e658c6795611f14c9d8a71425c4558435bca29b61150af52cb991a4e41b49f23218ac38471563244cc7b09f504325170932fce3)
(br 102
(br 192
(k 8 25 0x15e22c15e4e98613cb98e630cbb96b16c4fd6318e1ec4b8b89461b64d84594e0993150f0af61c5051912b13a534a092651ca88cf0cb95530622ca68db23a54494a7e30c9285856351c5344ba662faa58518b913632456961326136618619a29ba1633a1412424a49329e60ca587702330c4653742c674af3460ec4ccdb2a29d8858b790b47c4793f26e6b82e49b97b42c4ddaf12551c619392624ec709ce0d115e3d8970b924cc394707728c13a57992146458519ae7d83244698e272be84ea52252a896131228e62cbe93b1a2574a693f2c24ac3b9251f635d0b0c747c8785c95d31513)
(k 9 32 0x272898908d71929484a51343c8b8cf0d747c43c6bb164ec534a79251ae29c9885b19e47ca592b4bc39c2d8cf0964743d94715a0b64d98e36661d3713318f2e28a8a71264bc458d723e33cfb1331728c8204b08ee24cd08bca9a5747386391d5044e89d8b96445051914147c1025698934450c09c9312e20424d2f23e9484d89335d0b0590c9204ba9390da11343c61870916102638af0821c44b8275251149c95a102385410934c4494db1461c2ae826622cad12e28c8103a0d4248590a09026b9892724645055d2e42e4c50739464fc8788793a584458c72624a44b8af2944a41165288942c5688594e25c5451516124cd113447c712c2534a887b11e39c8a8a712613c9d85b116619190fa08f224ad15d2641129b90f15a24c909711193450b06286b42cc710b324454e102c946548498c7089226519022c22643894d2ba4c4689720a362c9b9ae1466784ac930934ccb191328e2665183b98e11e618519334bc24d3b23e7d8878928998ee858c527613135d1f14e33cdb0c42b44dc891521265c91711e21e1c2224c327444ce709351c40816c87926b585698e1464b827d1326c4ac7709318612c6b8890b915251a2a26e5ac2d8a3262252689851522e46397b10225d1f0c323235c8b13909d4a44ccc50d625c9f86885350cb18388d12724c52b0af58452d3b0af44c739b609d1cc648b921e5388e91f2c230c25d1513a4bc898c91ae23e6394712128c539f61692e44f92918a23ab089d27e0e21246d9130be26c5184b05327c9716151c2e4c7094902958a0889102b88554a964427d5d16143c5c4d7094ac2648590db0891ae2743e89b2ba948aaafa29a5c8c50b95848f85c98e30c64a42126073a529993e1464484a4e70ee458fb21e2b4d142d9d))
(br 99
(k 9 32 0x11f13339c22a6186189729e4ec65c90b26474aa8c54a458c97855a8a8f84e93d22a999774ac0ea9589d4dc4cd83049a724fc9d9ab1394ccbf9bb12f4ac4ac24d2f27424c4db06266a68738ab0d65e4a2989306b183993b11e22c4d899a72624c90c347c2acad44c1844e4a287318a53d2b0934ecbb9835bc4548989b3025045495d13a58c314a087538473873a722269d895a6657c3da8e28e4c49583aa7630c1985b2ee13acd89da7e272998c90961dc2353712b47cb987b38c0930fa55a566788993d2661ec8f84e9860c2648508ab5bc44cd107b2a426ccf3ec1d422c24d2b0ce08b4ac9911c24c7913d28a5048112b2e4454ad1551f64ac9b9862562b57f2e22764cd1d13b0a1047674c30fb44cb8850ac6276db8899ce252c18508960d1454310b188e5c8458ab0f656af614658d4708f87d25e5144ed1311c24cab28e0c27d845a6e4ccc912b09d0e738c498b915abd88f2a40d619c7d2663ec51c4c8c529a25c3693d28c5d43a8a516428d1d09722c1d49307d12e3ec49961116258b891530c25c6795a2e85684a9a25c44584f0f2484408c926c4a53f2ee484b1b0e4bc9293d30617c3d93314614c24c718ee30c4789993d24a14c71b36226a68c3a8227a514a097a09716d1f02653311e4b8770ce5143305b1865683245b1c6494a69410a60ccc191311e4cc508750ce2b49b19b2fe44d3b0b911e4589f8d0a564f4468b093260ca08ad2de4ec518c52ac1422652b0e312c38cc923a47c2a57109b4cc74c5597a9b82991d2e258ce71cd0b)
(k 9 30 0x9b8e62e4a5a1626642c959632866d89f9c21b43388f9c617c12645a762867392f1421b622c5f8bd14219d131f6858ab0d627c1885d10223c4a88d1124548f8cf0fa0c94ec324a136e0dac18469260c4a08284731a25689f38c42d3313212c284db0a09b60fa558cf2f42b4e70e722c1f4fb08d13a42c2391311227c9485697a204b907b17a5f8a525c2342347394a1b44c8db0964e4344e109f08939c9c89909629c7d0cf2569b8950e32844a49588b19e1ac2594323a5f86789314e5e84f8bd19e40825ca517a5c94609311e2250b1a25549c9311132aa94851a6e5343453d28e29429cb91c21124a47089517216c359b62fd0f0a59472764e49e9311475dc4a48d1475849989993e958be87b1168b88f06d1a22549c931142534548ab12935c4a44e9922f42544a4c33142ac94a828984989d9864cc52d2b23a4548b92128ea186493314635c1e4c513a484b91290da252499210b64acba9151172ac99a3e04d4acce847d33272b59932e653cc18e728e0ab4ad1708f4ec5e9191ae2e56f12915613a649361852426b86b91e4cc1e8b894a13a4a88a9a22a41d46b8a90d65049c84b27645cab1212e45e9b625623ec193d12e2a49c95112b12c2549909957c4ac688a90da50c2191606b57d1516b504a78e71369b8b884e899abe25cbba3e61c6b93923a2ac274a3062a665c91313d5841a29985ca3a28c6b9131412acbe959454fb04ba26089484b588aa524c450a564f430d4d1295541429589d29a7083452b2b415a949192644dc62a8229627cc99811a213e5089915aa388f8d12e427ca909f2fe24aa39ce0c344d3938caf)))))
(br 146
(br 115
(k 7 20 0x42cc718627c1e8528812242248b27252c31c970e20a1274af0224bb294508a72723086195a1b418e528a114e688284bb35c0e49917e09728c30c4f30e1aeb78af27e1b68783d89d30638885a622ec43c234bb484294e10bb31ccd15111231cbd)
(br 143
(k 8 28 0x4c8558989765e8535712625e4325552ba27c9e9522163dc55b0630c28c5999a1762ac334a34bc3dc8786d1863343e84faa21c6989810bb2852910f1ee45854898840a421c84127a2b4388992a26045093a2860735bc7d98622c6d9472164bc5188116f43c5594e1766b86d8fb18635c898bb2bc2b2a394d2ba4ecaf955142072574388d11c25557131c6c416db15ec3d30a5db3a5d4a594709d19c5e8ac95528e344af0533dc4dd5f0d15a44849d829a6663868a522964cd3d0ba952325312a21a21922a59d17aae816c9d17a4b8a30e32f652cab137262664a68972964852f0c71134bd670b994d1c633d372ee2f4ae88b16636c7d92922628c0e65d8c32ba44c5990b17343c6d9772f628c5e85da52a19671333dc38d3115626e9787097b2be4c4c70c7226a3ae22963dc5794235c7b)
(k 9 28 0x42c42cafa5636c2346d895a3a2968595627c42cb31372568786da86087a16c38f610b21e4e49f9431433dc2728e224639d60a32ec2193f0ae27c859ae2426182ad4b28635c9f8c0a8e27c61a262e64a463d1321e54444d831131ec44c95986186a1836a7a306286959ee2568e8a198f3ec1a2176b99131864f52b06d60c3d8c193743c44c94971315812bc5c44e8a51121423699d0b2574142b99a21422d8688a16044088d2160bb1474ac3686129e5087b18a4f4678cd0ee324949ae2685cd2b29c0b64dc648c513a464d587bae612b5c4c318e23c5bc5c5292344ac5656b38caf33642c53a66312978391630ca9d69785323235cb899d0f25cc558c90ab5d44788101cc5188910e94942548548a20c22a5310892bc28c6790b0a13147d96327a1441b4812665c442d3131c42c579a22e6604548d11125d81ee94b1e324579191561420c2c089931cb887b9a21425d83ac649431763083a15e4486882852921e31d892bab985086223c4f831c611122884cca11122bd9d0892a4544816941431cc6d8ab15a29c3b8c21445d8c90c703a144a199d2b235c811522cc3d2f40b62987d84685b13a1dd5926e324a909f5359d13775433a448629082246289736690b4218e1d49905b64438d610892f2256299c233a7b848499b3a584af0c50e1152718f715e10c278a70c95e447895ae618c7d8b32ac3dc618e3266c18384530533243689a1025e85bd0b15630c5296727e2bc7ba6212b14c42d3310b22cb08ab18633a639373441cc599421560a69988118e3845096744c31c599751d6484256ae93135629cafad212ea79430f74fca58a69292a44a47b99a25299a5e2164cca795907738c4593718e51c9c93f0bd44c5792b4653b)))
(br 151
(br 115
(k 7 23 0xc717a224688bf1264fcbe8cd2324c4a789b063ad65ec3593b44c23e5d8a711e4a4af93f2ce4c4a789b62c1125da860399769989d11e29ca19521761766392e1361ec5396327e3349d9720f64ecb307318650d3711328e5585d93d3162e4ae8bda5247c9d94f15261c989133ec28d4b)
(br 143
(k 7 22 0x4cd3b5a55f14e60c85a8a2e42ec9305a55f2ec859511cc16dab18628c5152b113316544a192b2162cc5caf615f2ecb1819a8e5345c8c32d650c5993b5cc0ceaf87110e264cb97716650c859474a42ec2f6a299b322464b993d0395348a9292826395628242cd592122a5744ba6e14d58c5057b3340492ec673ec2b4668a912e5359f0ab2563ec998c352c4aca18cd17262c638a3332264ba9411315c410eaf9f6534a59331632ccf7)
(k 9 23 0x9b1ae19cb487309a57d2b2c653c6684fcbd96b29a63a261f628533039a263d93704d4f4584145472ba4e4a08a2a9a09a9e895a3214d27a57c8c8ad24d3303a4dcbb0cd29a53cb395d2c64fcb58330f62a44a53317e4dc8ba861363ec24c485332ec558b0a563b82d8fb2cc24c639632321211453314e3348b85da862fc7d93730c2a54b13d1ee37a5d8812964644f4d10bb5a45989584d8a358c28cab0d728ec196711d12e5d8c19f61453ad931615cc3ec0ad25c7dac2759662e64c5370b318a3dd4b1294cc52c99a3203e58d131130934e4568f7232226859332c6474c763c324252324bb15c4087b9722c24c85102849913e2ed2928c455750815c4264891750a3574a283d15a2249f8d717627c189310a2a089488a9326384483d0a22345287910210e146988ba2b4508992a42c631c8aac228651ceb47464450d151614a48e8d71925a45d97113e62850d414cc176a28aea524648e97515668b3a5e84c4f70ab4ac8b91958c25ccd17e60d0b04992e8984babe2263d855ae62163394326e1434743e8570a28faaf89712138429ca5077334474ae93929a18c334f72a25049f8b62426289ea262ce465332ec334999f612e2a4b304993f26619cbb0bb16c368b908e3ec5f9861ee4cd4b00c2b093d25c9f89d28a252a19921268e85eafe1ee9c8a1a56256252a19763565f93309d4645044a5434dc19c1ac959762fca59b709e4fc9c9867583592b12b58c30d732fe23c5d94d0ee2568c86314f4cc4649595a0f6504b315d4e453ca692b4745cd1331d3b)))
(br 156
(k 9 30 0x469872be30c6b98913e958bb0f643c758bb19a30a9f9454a4bc889a9e544b39630a952c33d3727a38c3bae61766d82b231caea5658ccd8952859d1771f636c668e12a25054329a142a38879434743dd1908e850a56504c70a12ec8c9ad0a1544b88cd145282282449292e24f48a95227d3307bae61d6999371c652c879451372565da2e22e988618ad0a11d6629130eb24c314ab0a14a4252569922565c899929224385710eb1564744f9372961ccbb91711650c23cc92a41294cc5594b3aca191519a28cf70b9142152449b62f624c8e93d26268ca591318613357d733ec177454c31b6534a095123a51c4d9190cd4a44ccf72f61265586193328c63836c4d89312a675331867d846463a824f4989893324ac6189f44c57c639511ee36c5ca1ec78708a9112142248c90c2112234cd1565d8898898bba569491923a22a6d9c65786d845d312a4a189b12a5cc184890af21c648949375445d49e8a926e4c84485dac6314ae91d2ee43c7b9292b2ce82b4891322544789f0b9145610a913221e2898e112474224a92ac598628b919e4cca38b305944c5d90f2a24744a94617712932246a5659ca893323a13343ca1a6e1462348eac25d43ac99854a568b8b312928e4cd130b0a2e43c308a9312989425e86491d226464264af21e7549489495a2de61850b5a5145f85097f132144bd03d8bd4a48e91931c5141b4c72343145e96329a284891612820ab2bcb18db166144bd116224538552e41336cca899d614cd05d87d12b22cb38b34a44a5132861167d85ca2e254a399119a384a8aba2561c624c5d8a72666b5291f625687871aee1428b8999c227c53499a3a1c65145d90f23a448a0a3254a7614244c615332321c244cad2764fc1b50f1c65744ccb92621262c9710ad22c24c449521525f8bd10f29c4dca08e11b64c4719192ece7)
(br 166
(br 61
(k 8 26 0x10f0fb13a4f5332a22ac5851704e8f74eccc98b1724cd430d10ab45ca18d709f3ed3113328467827499a7671899a960a6344758a313a36c558cf1ae5049e8e318e858a5870a3a22e9995d4dc5f42bc9da628988b8b8a6642c7b9315141869d8eb2268c8998bb172384a088915671cb993b16630c42d3d0933ecae94b1332744f55114544c4dce3232738878e3093192174ad15222c8f13336c27c9516f2944ec9d1ae2d25144309d42c4b94714544cbb1f60eea58549a512130c4e8db1ae43c8995e13734e42cbf9772ce5744e919262514af97651c6bb1617638c38ca928c2ccab0b79525c8529a71452ec7d95d2be4dc858ad0472748794731c5bca18708892ba2a46384738c398719b628c5994b1567b82ed3b26212a998ab2851f)
(k 9 27 0x1122043e8950f751439c4d07a2644dc635336749f8b0a7a5742945505497147cc78e12742f2ce9211022bcb097513a4f44c8552342a4d08e11122044c8750aa18a164ecaf94b13d4cc4c8ad19235c474cd1d62be8987395e1ce2bcfb29e2de2bd170af1f69b8858899ce8c887899b327b8cf13c09b9765eca5872cc90f08f89d13235d99262334a7898a42858eb19946442d3b11f27e4ec879eebb89993b0bb42cc30a313b4c439c9ba863ac5794f1373ec15e9da2e29667898b8a4cca1087a8645d7313e1ce28e509872ee59ca797315e5bc7190b16129e2e6a185c8c910b2ed3313b51c8c8e34844cc5789a13a4f48ca7e33c7b83849d13e2bc9984f94625c2e8614cd2624f4558c71cc688578c738c31ccf0620e12744d0cd3dd1f0771a251c64898a1e2b4bc89b10b59cb082ed452168986889099a3246b8cf09aa781dc5189b2c2555215cc2424e8cf2d2704308b90621d468857b925453f06389a9e86390b1768c8722262241dca789913622499a1650c9f84d27a2266789fa3227e558e315e3dc4f0468299729989fa8a2262ecc702333c2263ec2328a9d86b8bb08d4fd8902698e61c6ba7a23e5188f88d3dc4f49d94508d4850f10f14744ca88a31563ec7193d13c484999d621e28ca19451732ecb78fb1c63acae85850f266908890e66188fa3249851861a6642cbd84f10f31c5d8a14dd830af13f0ce9729988fa6e669b52c22aca284c9c610b1c6d098e2164cc75aa231a9e8464a793f06242cc73dc146669ae1342b4615332424c42699e018912674ad0fa14514617463a3e554b089b27a484a50409b64a8224cd2bc069310ceb1a549812ed41))
(br 115
(k 7 20 0x62cb78c31760bb19d3727e4ec8785d95e26ea88ac93a1769e913262564535559d2e65fca38d71765449d890a3e2fe5453f0d15ec4cd7117e2e230a568a31ae51d1314b4f44fd874a417a548d129e2fc388b311e24c8985493aa282ec5189747ce3)
(br 143
(k 8 22 0x34473504bd674e12b4d10d125417c8105d32458cc52ec2a2a2a260b66d8b301e89a176aa9472a21b428eb99371863145b2ba52ce304b95243c449461165c8a38ad0e3175750ad2742b4d70ba9525088793313338c598db13a5047108f19138c38c315370e232555137276284a58c95e438c50ab22aa4e8b88d119230c248a11715bd2914125252c5ad1d2de3249593b22e3366d94767452c4aa7a2522ecd72261ae5c95e0c31b752d4114258ca88d72ba4c8a0991029ab25745cb3a35c2deaa9792d29489baa26681a2959830961ace33165ec3d88b2962aa4acdb12b29622c6da8a256518a087b33a5d89494557c504ac9632964549f95f27a62d9b13b43cf7)
(k 9 28 0x16109997227ab08a2a168e8c50a9454282859ee11512a57ca38a32f4a12a21263dca58b30af3ec216b08bb1a2c287914f28ca3b3a2ee9e8a90bb0a3ad2b09ab15257c9eb1a30eac97a15e176499ae176a281ae5eac259c5787baaa28aac8b3216509514a42d642d2923c284205612742ec3dcb094b2de1ee45a562563995127e5743dd4516f23d2113327a2be95a1e3367183ac7d90f2c610b356448a62bc598a32f4208bf2f257c7095d2aa544688c31c628e90a6e28a4cc9b8b93565549093d19a274458b3031ae6578c31c68b8b094544c2ea5491515e2ec584d14c40b636c3ad7505d52b67471847a1657c24c3114d2109a0620a6b4a52252aa87da6e4f40b63ac534742ed7b0e31213dd1704991d584ac95527a30c8ba1e5445085d90f2161b4ba88e8b0a427585e97e12eb385dabe2169b97b0f745c6248e9b63ec1c64b92b4a45985c9161c61c4708ad2ea5485f8c90e24e88785da165ec598e30712a4930eb14224cc351416f2eace9415846d8c31c62a45e9591290fb14c6495f28eb4829aaa59c9e9172a2579130d9a429881c23d8a11f62b49ba4223aa29830a11841c62ec5b4ac2843f1122165e84791623a5489328223a57890a8e15e15cae88e9022f471aa21ee102859470fb544579372aa0f68b93a1761862bc154f4899312553b))))))))
(br 86
(br 151
(br 100
(k 7 21 0x2ae4e455849a0644c5999e544ce98f27608f55c599033ac2ae54a522165f87907735c1ae4b85f9d62ac9c8812f42fc8189b276538d08cdac24ec3b89e9333ac15675aae13a548bf059a42b887597a11e6898e0a940c9e8c747c2964e9390eb40ca18d124e29cc30cf0f750c5f89d9261eece919049ac2b98908f753448494ada38426c4a4930ee25cce8bf5c433c6190321631c92aae1724a51f13345c2853909d2a4cd)
(br 163
(k 8 22 0x668a718e2ec5e83134224c2da639430ca24c66882744e089d0f213eb086689d17624d510990bf33c2ec6713647c5e89f066a822fc5e9521126b88a94b2062a4eb12619eb08d198e408818eb17631ca109f34448827a2ca821d4189a10c732611c59c910ea3ac810a51e43ad49081103266a499a2c23acbf1492a44e97210333c338f708d11e5d9330fe2444e9452c2292759c20d72ec24d0303b31c4f8d11033848f9632b62928586792b2a49394b0a550c294eb4841fc33c9b12258cbb8498d219e524bb09326423c7d97a0931fd4310327c2ecbf0cf29c17a6797931c18eb1a3e18e8985e89099e9385e82392611e7b9561f6758498eb35cd3)
(br 82
(k 8 21 0x12433c2fd3713b2c25d81a56130c63890972242be8b094eaf85d55f5042e4699d533246499054481256ba9a22ea504698a718e2ecd297a09324ec6a5222618e44c688c22869491723ea28a695117a1224b8791460c4bc82e4bd5844c8711c234a688c694534d3d23e124518c72562655f342384a098b24e674bc91902a484a692a23229cb48ab18e282b092928a53571075a4a24c7391f27628425c50a8a1a2638a89321d670921172176a085c8e135a5c46892967450468a3218e34c188bd0d29e863869a8a48a6617631c29c671862425c8990613442acbaa4e176122819a628a2e4970bb18634d171434a44a4284810a33444c99a0bb17a1a46106233459894942264484b912a4982ec911564ac9497e28a2f4ba93d3ad1d)
(br 73
(k 9 27 0x1ae5d9761d4b910e25cc48a10e20c4be85c86b95634c21c5f1421c49105d97a3445c9574a43483ac2a62285b34cbd0621c45097d0ab244990ab29c21c1d4b928c5984a5672fc66864c9493f59ca68950912765d95111e10e5084a46d3341172ed892661b48184799a688a092928cc302f5512442ac5f2521d4668a491eb886b993276292618a131222a664d312a5c4368a499ad08508bb1ae2fc698b30fe156688710ca20408a309724cc7b89748427e618a11ae2e4668339764e8c484b9a6548408cd1a22a49f09d2c2544a088909d4842ec731a2194242549022ac2a45849d0625c8509492324a48f92b1ae256b9895a2e1742ec972ae2f4438bf0da28c619135ac102b58691566849114924217699843a062cc204a125229c2855712130c5b4fb3342825c881a422f4488a9a3e4a419d6712145cd30bb172344ab8cd1421762e52112b2f44f5130f713d474a8a0619a2a469a52be99e2925c4688678bb2a41d4a32a22a24e8a10a908e4082e5032ace7)
(br 79
(k 5 15 0x14933c2fd031f634c8a929156344618409d62fa5488ba3e25c5c8bd)
(br 64
(k 9 31 0x5d94245cd18599a61764482ed612e4688698891b42ec5c9ce2e2638b889093a5d4a90bd17231c274a921c2cc9923e2eccf26e2244a8a313a29c2ec772165046b89b06d1a62a54910e67445cab1321c22cce72ae1322a4c70a956c2cc5c8992fc34c63a7627650b422fa2a25e93d2962445f9b322a0f25c8d311a2a4709d61ce35c8596122a4a48f87f10e3ac7b8a1172a1833c949522fa699c72a61ce898630cf21c66d2b0a93ec9d90b1761a133c4ca2e2fca18e13340ce5d9170891767585c8d715673875b4618e3682e4eb2644ec9d0eb2e25482c97e1424ecb88751ae3ec4c9661491ae5d9c2176668558f718e908176478a32ac8f8eb0ce2fcd363c1c2598a48a09452a48992b0b22ac224bf40c2fceb1220bb33cb90a318e2441d8a91dc2e4d71a2292172384b089140c948eb19c17e29247a062545189b1d635cd31511a242c34851972172438439125e8708d32641646b8b30eb23caba2e0b92f4ce87513a4842ccd350c2ac5987b91e21d3b0cd99e5149d999382684a89130ce50c758991a231c5e94226e4ec5595347c544a093728a50c2a45c976172558c727a2268f85d8ab4ec0749b39d6b)
(k 8 24 0x342244284c719e06d584c89a11d6475891a61869089499b1d60e4b087510e28c1887f18e34c490915c42447110334431248850b42ba8619320f645ccd0bb0d3242284cf2a42a424845ccf15655c6193348448455a3e2844845098e2662ad2912240d3d24a52c8b91928656c4d9532524ac8f85d8b323e1d4a595623e618619d6c486688a98e2fca48892642a25d8c722a4dcad91f2667386186b8ee244a18e719a33cb911712b33cd30bb1563dd3b0d709ca6e1b42a4691435148b8818c63348f075a6e3a8678cd21c26621c2ecc323d5314534c23ce709119a4c85d81d07b91ec489915234c758612f42f45d87511a17a47a5218640c9d8a325644c3f850a2a34cbc8991a233c34d1723e55850850ac2186a08950ea0a91fc9923e24a4a44c97d2f21d5bd2921529d8508e21a6b88a2a4222a4a4d131c216329291565f8bab589d)))))))
(br 146
(br 100
(k 7 17 0x1562426190323290a764e49e8e1103544274a1137266286585571572aa9d8308724ac4ed3d23e8584ea522764f4458b312130caf0348f218e2fc458ab184a7081092274cf2fc598c71f613a26ccf0b35cc4393b0b310321ce30a14a457840a3e2425384e8e330ccd10312931c249a213d4ec8594d2522644f89d0cf4e4a91292a23445993d1d62a4bd)
(br 163
(k 8 23 0x1f63dca59272ae1f6478a706394a8588b0a128c3ecab054cbb0c72aca103a898ab8a1266554709d61528f870a8609931c3ec6314650c8713e18e718a49432fc2ec718c0a2628c2ace110f52431cd114f42c26c9f05d9c64e49486913a2642f8a112244d430a335c11cbf39c2442ad4918e6983acc714e3dc548a30ab34c5d868b4a27cbd0cd1ce35c7b88f0ce1c6b78c717e29c22c870873ac4d8bb13a578408bd30228434cc714314a758af10b21c4f8e7161384384d113a1c6548708a510e27c5f8a713a8c88c8e118e3ec439a13353b)
(br 82
(k 8 22 0x18d0bf2044842648155440d85081474485692524ec1240f4c33445442ad752f43457111e4ed431025f4b48a8ae24ac639370d2464558cf266488858e30612329d8bb21e44c9389da9e31ea8ac20bd5d4698e124234467830a52a58224c313e31c9d9551ee1a49492117634c508f21a22054d0494fc2663dd7114229c474e30ca142268c72ea242b49291322aa534d108595350cb78a9a4e2643998130a63c50d290a34dc90aa21f6b08719551ee42d2b1291ce0fe535514fc20490a761322524497e668408e12c23453d)
(k 9 30 0x129630e24dc911c25e450870871242d28d12e2134ba8678d086d2f489061a723458d0bc98e7183c8912ec30cbcaaa0f231d4d0cf17a948509290671c43c94303a22419a508d21a27385093919aaa8579a63420949111f18657c3390b10e4c84c97e18675850921112548858cd2663ac5f93924e4acb09c237a1c6709390ca3dc948ab19e5349ea6e26e2ac948e310e0ce8f9194ec34c15236a523ac5593323e2242241d26e23e9d8bb13d1221341884907a4dcde8d11522240e9710d2d297a07b33c558690e21d43c8871320d133252491242584c301eb121a44c9712f46241e81d1a65548f96f0721c4689211525c4bc98e2a22a4638bd1321d43c8ca17a2492906107519e50889152074698738e22c2b489e9a213d2f55131a1a2aa89da4215e708da10347c7b8a90c342c2ac5499e31d750c30af39c388bb11a5845e96719e4dc59cc71565f8679333364ac9b94317e474858439370da5c4c31ce176688688ca31c549293345d5ac4e89d8a897d151292678875bc5181d1a122431c5588929a29ca893250c2ccbf0af99a5349e866a760f46b9c20bb0ed53050a1635ceb0e15541c2518f71361d47d8ab14235c9387911629c7583d27c38c4acd72be29c4c8910cd40c19cc7133524558738ab2fc39d3d27618e75b1e1762926688727a4749d8bf2ea5544689f252264a90cf14e28c5d8638ce234a189f34429c7389b19e074449a517628cba8a92f50b2be4fc5190f0cf08a509271162ac898e314921ca18a49a2292c78eb14931c2de85a3e2de8e80eae614647c75aae16659cbf0a914d2be90a0623a18e55a760eb2ac991491435bc9d93727a738668b31ae2fc30929136274548c71221ec5c4455545d45d8d715657ca488918e4680e8a3176244bd5ac81))))
(br 161
(br 100
(k 8 31 0x29c6b84f9aec49165d4d096d28a8586b8d29594b10b4fc4a48194228a285170a99c651d6909d99a40c4397529654d5129a10e2a468a7a4e424d0f1294dc4fc42d5728a4f51d0f749c42d3306b9161ae7ba3e09338c9dae625219a5fa2617e0ce9d8f72a623c899331427584e9f60d2157284b097b1725d52128a4e4188711213843359d2e26644a8d10ce0ce9d93d30c3dc5f97a13a0da878b90864dcce8a926611e3188b13e5ac7b8218909513dd3b17a1214ed0313d45c1424e86722e23d1f28e12635c4386922e49c6194d14240c8fa262267595e19a2063d83915e3dc8b81c9d62f4b3)
(br 163
(k 8 26 0x224498e72eca325643c7b87f0932ec4ed6112b54ccd0874e4938328e72a44cc8f0e34a439d130a71ce2ec2ecaf34439c684cd0e72ecb904854127a4e49991324e27ca9867276664e115339caf866a6e818709f615e7585f88e97644c8f9272062647586895e29c3845b10e23c319221c244c818f70da21c759ae4540749d8e710e2fc328b907b3ac7d8a3087344b887580e9463ed750af27c17ea095226616c5494e5e80ea70a921ec9396122a4f45c8d72524e870827ccd1022e4e30e32ec2948f0e1264204a9252274758d722c172528908f60e25f84994e35c485170a619c4c85cac65242285b29a12424ce312123cd3)
(br 181
(k 9 33 0x4a445c9707e58c3f9530508968597611e4988717e2165187b8a32e422e498b334c1023f8b93ac334254930fe28c2ec9d88f2965e97324e19a5789d90e276458859a213b38ca2a061a65cd5313b13b2ec7190b23e335172944e8718810921349e9630da22d3b2fcaf933256224238b313324e4dcf70ea09338ccd0ce47c43871aa610e25c8f8a142c2bd032260e345cb093d1225149c93722642c8f1d6216518a493a7085e89311e5cc42d032aa44c4c8871272cc4e8b91d634c518cd35c24e21e19caf09c52ccd116057976938bd2ce4e423d491294f4ad9152664ac859451c612947ccd07f19c470af21eaf85797e2160ce7190e276146949261265c8af85da4e6989d0d30ea2244c9451c24dc5088f13a21cd7085a6e7598609312e2bc87a3a21e1268b9c652cb795316619a9384497a23c5449d0e33446b8939860873346b85c89d27a23cc317a2cd1f0a097238c688af1664eca988f13a818a09392a64ec9e91f44ce7)
(k 9 30 0x45c7093b2ec7b8b79222fc7185d8bf27a504948e339c4386d22a5d42eccd0e12644e85f8d714e504eb0bd04b39ca30518d739c9f0bf1765c866a9a10b30c5793922635c5f99b1293ec598a48e71162fc4b9412ec524999021ce48885a062822bc990af1765e881857a529d86897123e7b85e93b1c65484b8bb19a38c5053b4ac2f45c8c327c38c256718872be39c7b99a12e5d88eac244c3dc5792145c30d3306695e4e88f9170a65985d8ce1c654ca308135c5148f3842540fe2e4c3062254bb1292f45bc6d1022268185d93338422470a4211355d3b0c327c38c38ca71332e4b0843a5245c4a4971ae6682ed212527b8708e317654b42498619291ee29c4b84919a1e4548411225dc24c5b13e2ccd317e69b3aa092927a514a89912c22a239d7138a1261e8951ee1860a8eb0bb1025e85d8c30c4484970d21123c8188e21213aca10309a66885852117e38c2c890aa21944b8712a655447d290f21ce1ce619426684a44498639ca993b2062cc5f93d0892f43489507a38caf03d2523dc6987134a2046693d264634a08cd3842045f9892a640cba88f28211e578619c62564dca99d628c2a2599a628aaa89e9a2488959291c63ec2bd3b21619a5989713b2fc224509760e326ea09ce102898bc85fa82818484bb2e440c9d91d5145d42fd453dc17e344610f29e8b496128a504bd0c315e2765f8e31a24dc910b923a44ceb6cca5))))
(br 166
(br 102
(k 8 26 0xcf49c2651d13b19e1d80eccf3ec0f62649b93b0ec7393a08e902c29ee1c22927394743c4850b0a50ca33d1f059a422a642ca0a3e4ec8e8439ce242be8990cf27ca911d0cf1843a93913e648a498603b204b8a260b92244e8990c319e308e14642cc578c31a624e5d8859c62744cc4fd0b1334ed2111d24e878b8a7221e30d49149276478b58909861c642ca5039324484fb1ae34c30cbb0c35251f0d31768c868a26b788e88eaae24247c8791d03f5bd3f28e12e2925ac6193a2053b0c919e5c866d4718616c7d8871ee54c6b8e723c4cc5c94626689847870a669c9261c69d9490ca26c3d850afa6191d2a635c5994b1a65ec7b90b13b53c4cd1328e292b883aa722728c825ccf1925c89da4e2822053718d34517)
(br 78
(k 7 23 0x26e709892264fc1c92124e194549332ae20649cf7204a98730ea28c28da31ce194c48af859a66499570811426243a91f31ccf2761524384093e264578308a113e4ec439862c25c81ec3098e31626c399c624e4f91921e44c484c322e0464cceb0612a43ec438632a64dc8b92713644c9e8c32bc465510eb18e2bca10610e4c9)
(k 9 32 0x18e1247b8971d628d330d12bc614993aa684b081e98d4640942098549c102c68493026844cb32092695170af5c4604150eb1762bc518c73424fcb8b3a102348479711e4508b89991c29c818e30a3e4a830d3b524276618990af2544b8690922046ba820c23245d8c74740d2112708a5184718b795e1c4094d1142204438d71ee2cc75893992061634971411025c8648f234263957146908558a5102604388a097227c598939865c499939061b3a4a88f9271ee51c4689f242688478f26983c8a11a204a648a50ca31c558b91c62044986209924c408409665045190b0ca2e4738b789317240c8e949146624909d52fa284cf18e0cf1849e9410cad088f9a619e4489f2a414a30cbb0ce0f44d8e32ae40c4389f1ce186114cf2e2102688559ee2427085592e1a2204b90791c21c8509660fe6483c9d623a6389308f889384a08d327e6249c90f22e48450913232548908b893f2724dc8999e0e2618279572064ec890d0b3a6489094225451c638f7344176b78e70812e48193b12e33830d1f142584409712da53c9c8c92ae33c7ba2e18e14267952142208c2a284dca3a061893444092124e464c70c3224142638c90945bc819a644c4cc819c652c31c3d29218e4dc7ba8a292485410d31c630c0ea8e92122649c509190f2639494ec34464a2e0f2224649490895c4af064a42204708a107a5c4a49d61a2224a91261022f2c0857ada754b88678c75245252124e06399e408a515e385850cf2a44ec7b8af24c1327d94f3245251716d44ca28c487199224c519492844eca99792a2514b79272163844c8c91ee2ac54913464610b9181324c797d2a2194a083092651c699494e575)))
(br 100
(k 7 18 0x4a49593d2aa252a89ad33430871b024f49d9290871c6638b995733c33d990f740c1ae4991728e2664ec898a123c6395e3686388f116514aa92722e3dc3494e1e4071614be88a385711512541f6388a118e464a90b09262a4bd)
(k 9 27 0x8b048976a28a30489767085e8da23a698af91d5d42a4410e106d244af0910ab4a4c7067a5238834c914645145e8c312422e292619c634c9484a4a133ccd1492be52c8e91526634c718998bd1ce8b8c494224eaa85ea762669b89ea5225222aaa92722e34c548bf4ac11e3083d99e4ecaa8413dc4f4464cf26e45c9586baaa544999c20ab19a31ca112211338d671375c431cd718923a17e8b8c31ae4ec1d16f18959c650cf19a2de9985da7631c8f0cf34c22e4c9895545544fd1550426e478611425e8c28bd28a4f4aa89915e4ed291756b0990959226194e19a0d2618bd27c2642455322e0ca7389f07a3dc176a999a1ce5485997e34c284bd034c911cc9599e1423848f0d32ac17619c718c223c5982294227c7b819cbb0f64584c9a611e549570a92825e8ab8e719e2ec5987b2662ac910914ec3844acab9c62764799ad98878478734cc959462ce1ae5591306d23c39ca919a27a2ad2927e29e44d0f10319a7185e8c34ac45c4a48f5556b0329612641ce58c99176a080919a21c4482d1491d4468c09520c4bc97d2e417a30c338e60c247823c611ce5488717e2cc4a4cd06519e208a28620e6388a48e71322f48788911a0c4b9047986164458eb08f2ec548bf1667085c8bb22e558514650d72e43b8870a333c388618d239c35c5995648b1e4985597638c758d30692ac8188d21e48855a3a3ec5857911719e3c8a29421420e81a4bd4ec4dc508a717e33417a488fb33c0e93b0ea5e42286219e208a0a4e2fa2a45788d08217a8e9454a411c508891ae2bc668e207f33c5e93e2ea4a48c8fb2fa5e4549812e45d4c686d11d2264a434d152f44f8e30d32fc2457d19a4c828d331c64745d93b27e334878fb0bb2829488c9794dc5f8bca4e738474949271f6b08cf4f4474525510ea6344785da3249c8993d38547))))))
(br 81
(br 146
(br 109
(k 8 23 0x538a50bb24e5084086d2f4284b31862bc1f69e91e0fe998999ce15e8f93928618619a194938811a235c771761a25e85d9ce2ac5486b95e081344c487d06243cc88750e21a22895513d6cc4cd7113235c5093147c2f48f9a6a9a8e2eca78eb2164e4988972661027385d9422a45988f9a63dc7d838a5615e30cd71561ee678ae854ae26282eca11522049897a9484787711f3dc16d5714e39c4c4124a50d11c427895a721844e8790ce1d4af17142c21cab23233ce3)
(br 82
(k 9 36 0x2bd210b2574408990af1866892f18e18c344872162a40ea315572ac598cf17618a0fc344cd0bb2a4598990992042ac5d98e15157466a520fe1a26689a1124e8548b318a42c9e877112488488a1a4232ea89292624f450cd14bd1f04cb026749e87509a5cc678bb1222cc6888f46407b1324746b05a0742e98a27c1dc8f1361943f8871021a66881906218a549291761f4988791665e86282e268a3e244c30752ac1f68fa420ee408790912ec31d811662a83b815431224a68b32a62ed714dc7189710e0e2558ae98e2e2cc80d0750240c8438712a24e838b5a0e2c2849071334244810811f40895c45918424479155264554a68bb24e52c9e95209e98e2fc8113ec08ae9512f427c5488f13a21cb496b2165f46394d3321d4aaa420bd54c97a6210e33c42d531c631c9e8673450310b0a927c598bb2e62ac42cd110e33ce114317e176619213325f4718b30468bf204a791329642c618244c31642252106b2cc7d87d4ccba85da3a21e6889e9562064c85d8708ea4f42ec9d0592641f5910e20ea9891d242344c709f1765e843ce32bce7)
(br 64
(k 7 22 0xbf0bf2a43e89f1760cf40c9d0cf1542fc4d0c70c45d47710b2842a4554a138412c9b0773ac4bcd70bb0cf3845f99a19a4382444e92933c5096614e4c8ac91a1764e8912fca498b2fa23ca98c709f1552ece1262176508870bf2ac244d70bb4f438d750cd344539ce18e1522865f8b342c31ce719e19e545630d123a55830b4a0655457109127a9587b8a94a43450f06b1644ac1d10e2ecbd)
(br 163
(k 8 24 0x1dc5e85e99e1543c8ba1f45498d0e2314328a70631dc910ea1764485e9d60c72f4990ab12242ca11ae0ce2449b8cf2fc31c6293314e264af0a907229c4d85592231ce305d97a284579ce0ba1762fc578e302a7389933439c1dc548ba18c2698119e23466957095956508af1ae1423a89f3840ea5588708d28429ce10c529629c5d8751123850b13e18a2fc770bd1c221c698af17e29c7f1290c4284979531a62accf07f1ae31d5709b956c1850929264314314af38c38c284bb3343845f89397635c579ce1389584d8a72622ec558eb0ab2444789e9522846797a1767185f8bd1d6578558a72662a4978bb19e18e859c213e668508a72522ac488689c6738961222645ecbb1ee52c6687393e29c578cf0391449d)
(k 9 27 0xc70c730c310ab177644470c70ab1fd2f0bb1942348f0a11229c8338971a149c890ab15ea787590e0a910e264a19292f4449211a27b823c43a1634c9c8c31561d44499e23e156819c62161fc5d8e319a2ac5088939c1864489583a986508e70e72522c25099a0e627a8189f1763dc6980902a5444382d15e33c5f9a20f231c688a713610e478492520d65097a0ea3144f8491141a2668bd1941ec5095207318e194c32641ec47cd11191a26788f0ea264bc88919a39c248650c31ce1f466aa20e7224b0a42122344a90d14a43909108d2a43c8991a21c43b8af1761d4e30a898a4a48f8e30c53dc678e70959a21c956ac84489118a2841426291e1a22886888598abe8628fa12b284750c526442c730cd2425f4308791a21c8a4952708508771861344a4890c32bc698509a22ea068129761423c85d8509c27381aca12f42241862edaf4f4578c71325d43a92217a33cbd1753444c949244be999092234b08484a1224bc8bc98e17a9e8bf1c60bd4f4bc9520a1124b08e12a227c8e8712e23225498a1a29485e89c99e2842f4a917e11e629552f227c15e314ab2241426189911634c4389f1d4284558bd4a46d0c52ec5e41647391a2eca8873a5211a4f8a89322a4cd5642248f861959284284ab0c21a2488448bb11a11a689310c21e434521012554b88d713e144234559228184897e2a83e8bc9423146888905e98e224438e12a430c244c71d618a878d30bd2bc3146697635c524438651a62bc7523c42c2f4c526455ca794d1ee43c9b91d0ea1dc578990bb39ce30bd0c72844c91f4a433c3dca117a2e28f861a3a1c2629290c538c292129761322a45d83a0d1244551491d41f4d712f3ac4bcd324255ad62e8ce8b0a924849d)))))
(br 151
(br 73
(k 9 24 0x548d0972176558c32821646b93d13a204a882694217e2ec4a4a50912e4618c706714a198d70f22922447503596318e4a4958d32f46d05f2344a84898a1ae668ce94d2426245e9492a4204618b9252312689421a8890949426191d0c3544a085c89617c0ea5c9ae308508622fc17c9118a1864e8a90d3186464791410d75445119a17e1565c8c61ae474489ce0ea4a4be93d23a2243c8cd23219ab08191615344e94a4c84e93e0cd2e44c4a917a5f43a94923a0be4885faa223a628058b90451dcb184c98e544bc94d29223c989429c8b1825c912ec668489ce17c2447315221c758c48cd2845385e9a6176478751ae142244449860a9334454a10cd5249c8509324f4a089131c13e262289525843e828932628ba033986ab8699ee21c1865c8c51523dc4ba060ce2069598e5cc25c6397e2a22fc910eb0c32e4d70b918e738528c333439c558c30b22344a89d1223a8628b925639c9494206730c9f09d0312a45f8c7089334204a133c71)
(br 64
(k 7 26 0x1762a46884f07e12c3f8b987633c4885d8b91f66751f0a921c2a49f1321762a4a88992ea5283e99a23e33c512861491dceb1a629c1763b87519e29c3589f2a2708a897e09f294b30a506d13a709750bb3343892b1612ea5f8750893ac4c8a79372cc1d49105f9764f85990e29c14e958939212ec4887117e67898972818818b91034744ccbb1f635ce71411754c4a493d2a22ea8e84c8b910e33c55ac20d63687b87b8d323e678bb244bd)
(k 9 26 0x244a88a718619e6897110e1d4284cd0a14844c8d31031444f83447d2c23ac1893305d8fa9498d0671b44c8511192a4a493d0c4a2a44c8c8a78a2264959225e8508772921524a5310e262823c1f4ab2ec1248706730c4c8c49213ac05930cab1a28e82ac891d43125d92217a30c628a21d66b85d99a0bb1dcbf0ab0ab2a4e70a919a17a334511221a2c48baa424a4650e107b33c558bb06730c2ec7517a0ea4c8669ae244c718f33a6986c45d88747c1863aa1618c468990c72ac5cce1048986a18bf1a63ac152166708991861ecc508928427a638c30a26889599a18621cb940c284668b926e34423d4339c31c958bf0ca344284cd1a61865c843a5226896b58938995344e83d91f1a627cd28cf24e52c558a91d613e598bf09f32609163d510d3344bd0d31664845f8d10b26684c8a90eea68548bd19a274908a6972244b09762422ba9593d121474474d11c22f45d89bb3a26e31cb494d13a1d47093227a1568e8c72445a53140c1865d8708b9184989192422a2688712ea44c4c88e9227394a1c28185f2963ec758d72342581fd0308e5583d8a22421eccd05584b3850b0c722a44c479751563445384799e73831ca921c6987084e99e4f81c8e118e244508cd0c527c538ee18a2b65da3e18e18e34c489564c81dcd71a627c4e8cd1a2144138c72e419a7390b13a5844f8e12fc12b28468a52144558bb1395c44f8a903a092a097a0b92ac759432663ec858cd22634c6884d0ee1447387397e388998cf0a2684739212820ab1f4c51321525f89085e93e758448a135c1ce9499a0899565d89b10e2427589513235c5f8e719a708628ab34c21c558508fa10e3d85d8ea1526684da6629c2ac5393742c5e8910512642f4bf1a6638ba18a2e2988638564cc8e85daa22ea5e88f87085f6749911f4a49e831cbd24e2ed6129547)))
(br 156
(br 109
(k 7 32 0x1423145845e9732b2a99572fa5542da5619c4f895a82152b886695e948a5aa218154c999a11dc7d8a70b95dca68b09294f434c878fb1ae5dc4cd731c65851d15121ea3818aa9a56a484893d29238ce7095ae639d431334649887b850a521727384495e4644aa4e29e2329394917a34ca58eb23a3ecab0b912238c4a8ab2922348e87b8cd29252c5488716629d5309350c244bd1ce504a3a2a0bd4a48f)
(br 73
(k 8 29 0x6b88c8cf069956c7aa62ec488c34ac3d89f0e3504639425c4548f711a58c489512821ec4ad530d73acbc86994153ca4899a3223d5f14f13e4644545d8e62ac479c217e4a54315f19e40c5f8ab14250d310b939c50c949f61ee186a194f0f6544718e119e39c7db0e2924654729a1322a408a5c8a911a186509ce142488e1063aa630d2b03b9425e8559760a917a2845ca8e28e2894d4c42f46292926621cc492b33d1303a95115b54d331c6334459291a63ac7d8ab474266618b098f0f6544ad94f4a40c75acab9862fc3b8d744c4f85ea8e22673863a9a4744ac99a861514a4d31331ce478508c538c50c44d6b4c50f)
(br 46
(k 9 26 0x1764ac898c52e233424ea9a6638c40d7712b3125447ba2a679429384d2a2194aa94d1032aa55cc711e18a9e8fb29650c33d3315343c18e939ce1ce71840cc519e5547193d1ce5c5370e72c238d9d5645c450a6219e26254a320a112b33c3d8895f45388c9ee43ca48c7a62232738a49f650d5f15930a27ca794d2a2464b095b09998e819712ee54ca48619d634c71871a862b287850b868e8544e72ae27c564bd2f2584b893d282185290c50cf2a4264bd0c729c2a5152323345f8939765c417663a662b67b88c93347444c5d93d262719490e350c2068c91d1769b8eb05598a31cfb08724e878584a1152145290ab19e69a8e28e0f2709512625c4288710c50b4a088d05925624ebe9331765481aca1262b083588f17648867899a4e18647a6e0ee2f4284c519a5249e8bf0a25049889218a31c739320ab152938bf19a544899711321c44a94109a14489103474335190c743c28e8188f0a12062fc5e9412aa2ed2b26650c879ee15639c2ad130ab4ac8c8bb38c2a4738bd19a32855c5e9421449e9554a56b)
(k 9 28 0x2820624884897a38428449c5098e1ec4a8509562644f85597e0ab40c1c8d32625cc269812924cc2a4cf0e119e4cc4fa3a284c50bb1521365097a23a39d0f0991942bc5f93326e2ec558d30bb4c44749f38d470e71560fa4c9412662243a85119a5c8156508cf0e254c4f9712a2584a188727a2bc5445097aa38c34a42545c8265512f42a45599e5e46b84c99a385190bd2829582ad273145e8c709e98ac79330f718e8aad622a3186290e0a117a2a443ab2678678b91ec98867a9a639372c653c3e95b1522fc479592a63dc43abe2564f89e96b26e5251d0ab15b33cb09371aea38a70bd0c62ac468e10ea26e50893aba26ea48b919a58cbb0cf2cc2ec4d8d715e2fc618bd1032845c8a739c2e45e8c494239ca389ba4e94833d032564a4e31592d629c948ab19a25671a961ee17a958e3296564d31370bd3dceb12903a9ce55ca3a4e1cc4a52b17238d430a71ce3144f88727a1425e8f71c251c698959c60e751c5e8c3266a493143c4b))))
(k 9 32 0x27c718811323446984f88b0c62744a95e23e2bc409031a24388596613e40c938632d65ccbf04f887292684629591243ec858858ce2928e8b59592cc698489762a6c4aa226e878879525e84c8abaa651c2f56126e2fc5390b1211768194957c6990e1c64b93724e55c2f88f0a52fc318a08f617a988eb14e2cc204750bd43c33838c5f94a4a44c93e17ab083450b4842f46990b57c585491222ec12caf2e42eca11ae2161668e90f10b48451ca997322a9b93322609f51d2712b21e49c898b335c0faa397e70829d730a743ca48c3abe252d5819a4489398a5785e94e5242d895942ab85393a14e0cd29d5724c4dc26e47873344a092b0874a49e89d1268f844c9335c47c47c388a524c938eb17a55cb930c5246194f27a12638c858bb186958ab92b47438c8f1512f442c7b9421c699824ccd1574545d8d707baae5099930a5ec7da5228e2f44a9991122845d88149c24e2e294aae42c7b9331c61326294d1662ec9d093aae2849899b1862cc578bb1a65355309d17b12b1324497254c47899895aae9489597a53c7194d5cc34416cc5129124124bb14b2f46183e9ae057a8e3dd29306b98a59270bb1ae4747d2e40fa6babe092234a594913e474619510bb6158b12915f3dd5304914714cd30bd1a29e8a592153438c4792a14b4a4abae24cd1f36c17e668c2848440b3a2e5371525d82e50b3445788591e0bb42c9329e29c4dd530a0a668989093a2a69e8939421720ea618bd0bd2a4598bf2e215e6b8509764f5290b92664f50f05c8a7a82669372ae40c4dcaf11d3444858927a264948818bb2fc2fcb338ce7))))
(br 76
(br 151
(br 112
(k 6 21 0x2444e89f14e51c3145f93314e2745985b3244d91f0bf2a45083159d27a1d44e989504598910f64749c93375427462a9218c2748713616634947142454c711f39c1f4859132866b8599f60a7324c306198e2fccd)
(k 9 27 0x2920bf17ac88c3152b58b58eb1ae2855119a534544e713a0a496d284cc88f0d6275a11863345c84b97a2a45f8d302acc70612e42757d36611331c75986216098638f635acc9171ce4889593928494b2213a2725c8a93664acd085f1ce534668a249833a498a90ee4541d44b244628e7252534669390a91722248a92514e4dc9497a1c8232ae95158c3a88917262c9b99914212e9489529a5285e82ccbd2442f4b93325f43c91512a1b42e8a10974a46693729a2a51d0628d7256ae8952724a4508548da39c4f8e20bf2945e8e751d7d14a49c8992921651c8a8bf206494ba8a125627c5593713a334738a929a31c5c9021d60499725e89717e2a4d313331448855b1617e9b89c8a92cc34c750699672e4d713912934c939631ae124c31ce0710bf1842949da7a4655d018b42ba9270daa1647c9498a2720ea48a2a1672f46d31c1522e52b1ae668314ab26e4fa823aa19a17a309424e43684ba326c43c84ed192449e99912a2a44e99205ea0645c9c91d2e6314a487f2767b8c325651c898bf14a2164f42729493d44cb191d20627442c53a8e0a27b889a562ba144368950ea2049b9830ae524a390b16629cd71471422cd150b32fc29c5998a6386693e09d942498c513a24409331d572e66b8b90d623c4f8c322e55850cbd2062acfb08596617e3dc8b8ab11e5344f99224a2ccd728618a958559122742fd192261668a8489152166183094211d454859471a1324c7024cd725c478ab28615c25cb30d62245f8c5081274274c30fe949d60ae0ca27c4d8b30ba2545f90e06438831cbd06720423c910ea1a41884a8e22cca507f40c5385ca2a081184ab29a0ba1843a8a71562d8194b31b4294cd34d61))
(br 156
(br 112
(k 7 22 0xa98c71272cc8b8539ee51c29c9594738c6d8d70c524e5f9370913244d87193e2269e8458c90d627cc68a7122558e704111d52464865332254af1251255245f9522de554ba8931ae45c314ba98e3082a639cc717e27c6d8ab30223c61b52314aba2a0c34541b47524e56c7b9471922cc1289304ac6d1d4c71ae18e628629165089e8cd15e45519)
(br 80
(k 7 24 0x256b5aa644d570ce50c479331362f41dc4ac898c26ac7d86918a498b922e1ec7388907b14e7189f0c714e05ea56498a71f645c938c2224c3030a664ac6298d24a3dc8a88a97a50c3d88940c0b6324938f711a6142787f0fa538e7334334949b60ee0ea538f211624c3c966156156648750fa2548a8bd5442aa5d43e91d38c03130d9945438d8508a91d33a43ca69861ac950c30da5384a9ee18e6b86d966155256369922e4af)
(k 9 32 0x5e94e114358d706a4546490f12a192638c20c2478a3a922ac0c8752bc4584dc24cc715623c612c6206a18fb13622c5f8d33dc15e5e9151e431ce307b86d2bc4906b8d2a5212664864a3217a49c8c91e2ac252368e22526986d97e21ea491512a5782a65e95e61864a6e0953dc8b1c6a88898e319266ca987f22e30c5f8870ab0d221c5f8c334c498bd3141924dc448930fa38c628ab544698620759ee5e8751b638c538ab17e3144593e0c90f71c49b8e32bc638d30c73143a9152cc314698ba98e1a4538592922bc410c90a730a574a48750823155133415622615e7584934a1fc638c52f45748b0af1d430c578ab12b36d491844f83111a5c8a904cc948f72565791326e26c4dcd70b21ae6397a17c3a88b11e38c194ab0db3142ad192aa0c52ac958c706398a2fc719194ec17e6d9a617e5790317a548c88b912a574ac8b322a2ac490229720f4d494d2aa574e49b50db124a893711638c599291440ae9372acc50ba464cc9521443388e95e40c5e9511121d46b86202d9b6628b91ae2cc11e2497a4f80ca4387111223c458091360745f88d0ba254454af232309590626185e826c5f8c70b25e8c238c558da1521b4cd5042e45494713e2322e89ba3a22c558b315136c8b8c31ae1125e92527a1522e44495d26e52c9f93b0b936cbe95917a9492721e19a539ce0d31d6a487d023cc521e1e4d32fa1f4498929d6454bd08f1b61758504f4c534ca3aba18a4f439ac61b422a4795211e1f44685d0da2a4314730c51d4538ae1152e435c538b23dcc289f17e504578a91942e4548e2186455370c52322cc9291d20643c2a5171ee34ce305fa7a1d4a09560c321c718b30e229c5487515663836ce312627c558fb1665f46b8c314e2e4e703149f15e4f48e91313630c6d97a17a8a8e70c21d45f9b514e194498ab1c6a88be8bd0629192f56132491)))
(k 9 37 0x1732264cc4794251c4d8872a614e6191927a1ecc711225c738e31b627c28e508892bc288628e22cc1c82f4a1136059284771c6074d48892322bca507a274548bf0f718e2a45f9a12ea5546b8a11126341222ccc71861ee718d713e174558ae892628294c71524645793d1ae114a48e717a308ac86d0c52a4710ae94ac085e9b60db1b45ea520524c36649d95f2d62c89f1ae2fcc29d50d218457831d9d2925f55d2759101ec9d1661b450b023acea94d2925a4d289f0a113a23c27ca9166558db1ae1a11b4d28f71425e8daaea6344489120431430933136094c911f14e42c528f70e20e431cc526e324718bf13a2a4cd050a165744b94719a17e284458b315e30ca509599a6d855a061224f85099221651c4497a18e30c5e98a1ae42cb798313b474474e31f618a5584593e17e8785e95e276a48a9a8e1c68984ed0b40c0a1314bd324eb0a50c72842ccbd28e14a7185e93e1666d84f99a7bac20ab3142a45845e9190ea528ab24429ccd0bd27cd301c4910a542c8c8d73ac4f8669b62869489b0a7284458b793725254c508a52cc3ac819561868f823cbd14747c47d430c34a44f5032663345f8e334c19a188c2916244ea91f14e6488185299a4e854caf96b2325e88f0ea2cc5398d2aa38c4e821c6d3345d4a523a26e1b4c311d40c5588f9925785e8fb1133349391f2165746196b2b20e44090314a2ace754408e92e558c70f62446d88706227cc51360eb16cb307735c3247b91312229c6daae13316627cc52fc3c8b0b0a0ea4086393b23e614a50db1a41e45594227a738508c730c114af0c31b42d651ca984f0f657844a3e44c858a49865743e8c511e1c6538c70b20e45284d902324cd0c716636cae8392ea554a689da923246689f2a4e1)))
(br 146
(br 100
(k 8 30 0x36c732755728e1868799d0af17631c2ed471272265589d5cc4f48714314343ca70a14bc2ae3147733c44ce309e9712a461a1609d0e6232858ac95238c62a4227a294e10e12041a4310e215248848489b4e53497a621522bcd11271229c86892f26650a760c52a4274948a11a22acb197619e4589999a61c7d92721e4f8ce83d05295e9d94325e52c8588719e6147d9130d24c44b8e3156694549222e95d13d11434a48448b4e3e82e8d12040d2129c21760f44d0bb12f30ca10bb0ee4f89087193e2849889127438c6392f1762cc4385398666a3e0fb1024ccb89311424a43e8408a10faa897631c574792ea2a4bd)
(br 109
(k 8 27 0x628484284c5224bb0a11d427c7119e14e718cf23258c859132a65d88718a4f4948670620ba3895219e0c49094a1522885497a2266b85d8a915e2f4d30cd18a19c3a8ab0a933c738d70ee34c5ea621d6075224af1a629c59cbb1ae2f49898615e54c4d9572921dc7389f1c62340ee669862a65e86794215eb088fb0e4642ecab0bb42cd110f0f612e8987510e35c4d9570cd10f2ecaf1f631438d0b14a176558cf38409996317a524691424fcbb252548d129618c3a8a52ea25c6b85519a4087b8e1136464b08ab19e21c4c53907a314338c30c52943a89f1ce2f4b3)
(br 82
(k 7 23 0x276b8922234c728e2a4348891421525c4c525e19cb183d97a0ea4d8a395618a2cc5e89b33c2f43447530c33c9d9551122bc558d10ce124468c329a1226354734c51c61a4210b2447093b1524bc559d633419a618fb1361ec1747d92218a698b31c220468821cd32f47393e1a215e2f430d9d14e44c70a9651c638f71162d643863a162a44f89b11f34c758858e72cd0f)
(br 78
(k 4 7 0x598590a72245487227c388af)
(br 64
(k 6 19 0x344910fa678692761662acbd0c738440c55b1a01a4689494217aba8678aa19e4485d8ea1426b8678b333414e448d11561b4ab8d727c758e7)
(br 46
(k 9 25 0x558f707134c718cf1523acaa84898e15330c53a1e10f31c55a16186468638aa18627c3898a0a12bc5390b19e1f43f89f12e0c46984d1d42a22a4912aa25c228490a10cf2245442aca1345a51512521123c8a108a1f45497a2e24684cda53142a5212ec0a8b4a5e97617a29c688f728618c4390b28433cb89792a46b85e98a21e31ce111618e718629561a633a5593313655c6bb1a2a657a8e03491a15130ca128eac85d99e4bc438610fa1c41e8328b218ac78aca724a44a4a91ae6682bccd1162ac3a89f19e35c639ce06d314818b78f72ae51c2a65da665d42ecc704b2bc2259d0cf4a4368c50625087d0c69765d44f8ab98a224ce93b18d2ac5085595e4a4879520536941b4a12521446990f0625a4b89310915d46897a1a273afa15e1e8e127619e4cc2518631c4d97618c176508ea1b433ce306195e43857aae15275861aea35c0f6578a9072628629a625c122548c69a2206508490b255cba9130c6976678d7186097314618da5a4ab11f1ee33c858970fa34a2bc3c87d2ec558b89521a69885098a1222897a156176508aa39c0a1224678e30fa26cbb0724a4ab9131a635c738a93356b)
(k 8 25 0xe10b324418c3146910e584538452f46895515518a3a8cd0c52342f50f01c8549c2142678c69225d88719d26c314f71ae55c2eca70ab2bc34c694bb21635c558af2f42ec898a11ee2bc69a1e23e4ec578a10af2f40e49b31c458678bb13e66a8e15e7384cc532064f90b2ec458751433dc3992f0c621c31cfb05097651cab8872965cc3eca397a3148199e19ec78818c731e5dc859432ae18e5388d2ea52cc30538818f633cbb31e2a4cd1ae11a19e549c6142758e70a98a9a065d8eb25e23e719562ee57cc78a9a063ec2f4e71560eac28eb1520ce9d8a390e578678bd15e30c668e721e5983a8c7284388a195e4882da7615e7184d88a25c7b8630bd124284eb0af21c2bce709117a558858a1184384508631a20925e91a03a976508aa0ea2f46505098633c4d99a1ae3e8628cf1c651c999431222625e84da1e3347595212e3149d81d2aa334908e711a2acb35ac4b)))))))
(br 100
(k 7 20 0xcf15142c5d9292ce5d44eaae584a68e12a2898c507daae9b875a6229c2a44ccc71769e8b32861d60ea638c314e2cc5d8a62164cc50c538b33ecf7063a16688938a8a265cc8c95f2ea1b4499571292a444cc71a252ca189ea665e8548b0966464638d10298c31a25cc90afa4dc5994333a5d8cea8a2323dc949270eb3153d2265344f5334ec29ab195729618a7b866a660f731c7116d28a2f49eb7a1764f83b8576751f)
(k 9 30 0xc5242122109291560c4bb0e21443e9711a613d2921c48c89b10e55ccf0d331ca90c73342ec489a214212e5589b0a1093a424ecc495657c6b8c722e42c668b929235cb182b0ea248c50721fc938cd1222929c96730c40c524570fa2e4b191f2a6334ad99e0b699866cab22e42c9992e18a4a84cca126cbb0ab18a69ad619e2ec248672c21d46189b1565989985d1123347d92914e73829a668912ec2388912a34c758d706b9560cf0849f0fe244b9055972ba82c2679725d4b886912a59834d4d1123344f95219a142a68950da1d4ba8b3124176242a489f10e8194322613e998d71d62545586d2ea18c698ba1c42cce720435c27c2296b34c206409431861cc448b0a92312db8b5abe58c628b8a66266245390a1114bb0891a253869966047244b90b1833a0634c9989524e0bab59761a66b81422e9764b81294e4e4ba8b910e2cc270339426382cea08ba32e6a43291927629cb6a620ba1c9892ba5241753d051314a92f44e82e861c7d86911534d314e44a8a10512243ec4b0ea1a6619510a94842a46116320434cd107b93e668eb03485e8f22844098e0fa6888932e34c31cb98d330c3b8a49330668b8570bd3dc7d97613e4e86184f952388678699722cc368c51a229cab0639422242acd313e274669ae2720ce639511021ac908951a2274e724c2a45e8a70ea2165c4c715625c4d8315713ac0d2584439225cc9493d1363442689317210e5e9a6152668b1892528930ce0cc9085f2a46889514a1a64d83f8ea0d6c58c598a4dc47d4b09619e48824c4d9a64f8e10910ea2725c9561521b49994939c31c9d1031a66689ea8620653831cd335c2945591323e33c524a919a7d8558a90fb5254d016c9b31d0b18b1ee0baa2862a721aed08819c21b72f464cab5a42f4c70ab4848c8dba9a5246789c91933a50c4e4fb4cc5351f2ed47)))))))))),
(br 103
(br 105
(k 9 29 0x28c4f82565198627c204264590a31b5472921fc989372c23c97a0ba2f8b302d90e3a94229c3286383c9865684d8c71c428c2b4c30a123c4b8a715625e63821cc759c0ce9c9661363882e9025042f8c213930c4b87f0c32045ecc730a574388aa10312e979760b325e46c478c70e22aca10b321c4b89b9761aca08d215a0f261a7a13630c3109795a398508a312b31c3289314e2ac5993d0be1b43498a0c660427c7909f23c2f84f8839061f6339861425986195a29c25e50946132348619760e65596a09f2842f4a314e20e5a8e31765645594118a3e83f84d9462d4bf1291030e24084da7a614ae81895a0d22c84bc93a963ec8b91f2564c4bd1311f447456a366c826e7d92b18e0ba8d95a1242b4a70a12ac5184c97e0ba5d88706515a6c8408fa314e914715624cb38d912f31c51d1d0a12ec2053d1661764d84d8621563982048f29c1b45391d1367483c95a15a5f83992e11e0d69c87512e474568bf264b9)
(br 108
(k 8 25 0x398bf09b2cca08a71562d41cc99073174b388d8813a4ae95913721c7f2361d43092d26225e58d3f3065dc3d91714f2cc58d411a722e2d96720e498b9a8e07f2ac830399222364d85d2f651c418b552c27e52c4198958c9712b17a2e29787b14f2ec4acd12ba564a3895a961225690728c64c9f0b323658c58c6b9251444a58516316633839ade2c2ac91d1414b4504c70b30974c53f08f20c2c651a5664d0b09fa4a2444f90b12f53cba9691314aca587d0d72565b4b489f204bb83eae210e638b494b46c2f49eab213e4ac990ad2568394711b1564aca396d0fa1d4b497147427a359671ae42c9f8bf23a6154140c58ca08498f627c59cb312b40c1e4bb1560d621cc70ad3a44a44c4e92e4fb)
(k 9 22 0x24453d2b0674bca091d08e897ae24ad5746c3157708f67c3f84190e06b1cc971570994bc9d09911e5dc438ad17a4f829d1b4e462d071ae0814ad47099186558a38e925624e3a45693d2823f83f8d62725e83c8b997d1fcd10e9050a5e524c193d07f2b57b12e2e82cc7d2e6a788f4bc3a5472620baa488195a1cca088591b345690ad0a1174288751a22f4fb09587f2844bd690c32ac3a90b27a1cd5917e2160b61a4618155a453d031721cc9f91b2742b42b4e905d28415c3597a0fa47874ab21864e8bf24425e95895a8e4dcb1897a364f42849717e27ca090b08d92e488978bf49c2748d9d25197614610e958c890b2e641c478c29663f85197e25c4185c9262a24f41c53f29609453ac214752c1989590629c5d82e92e1868584bd610e23c841a0e1764e84c9672fc2844795a17625a50946818a5a4e2ae17e9c9710a357c475490bf5442b49893952c126488ad5042ec284a31724ba36216b784390b1861769e91f2362368e84ad2d24a4e48e87321647d5914b2e4fb12f0750a21a44987d1663581f932124c88a711d2e41ac7306b0cc1664c8da0e223cd116e2741a2819465596a18627a51ca78990911cc2f8872928188ea6e09124a8190731e5044c94912d4dca310b16626cb794927e4dc8394f2e65c88e937272245750a338c8f9270c518621c4bc518c326e5091f11f1421acab1065fc28ce31774f428d314ac0ce9784ba7a204688990872e44d84394f15f1aca492629e558538ab132146438a2256aea3607b4bcb990b1665244d93f12f4dc418519c647c93ace2f60f653d372561a2419032367d86182ea562565686529e18c5982b54f46c244c511b274518733a4c7)))
(br 97
(br 49
(k 9 27 0x18e28d6116641c958bf0671e4264831364e8488ee23a28c3492a09909d304b520431c3112b6443d8205952b41b44d85191e2343ac5918e0ee2343c87b1a63583caba13e5e8812e461c759d218e28c418ba4e42fc2545e860972248b316a31c5789d1d224421c1dc9913a20c4a8b312225e478554b549c6b8979273a5510ae92219c4389fa3a27c34d171060ab1dc5bc8715e5648ba561069385a9aebe8a88eb13a20460d2714634c544939d225628c938ee35c638c122e2343495a0b525e4f46095a2ac419752b215c3b8418d62962ad271463a4304d71272cc264bf4947f04f93a13e5f47f24a2bc27cb90bd0da2683f88106a0b48e8fb2b427c5706215a9c9a209917a204c88d722e1a4438b311a31c3ac911a23f89d18427c4a8810992b4b705a8d220c60c5e8a31ac275290bd1845585aa2e2649c94214625e81828cb913e1ccd327e1a6cf895ad2296a18699794a42a63995e1a650c8f14b17e3d89b0ad05d304ab055a5e63895881a7e7d8a19661224bc63a161465a49d16e5392a409461242b84a8f62bc41856a7a0a34bc6716e1a40fe9e98209b92220c5d6543057109e8ba688ee858e61223f92722e15c348398f626c358af16e20c2ac50c7f30442d5960c28c584811e41025187914e2bc2b8578a31cc1465e8fe2dc1062547f0574e4c154c1564689392ac88568c106620c758c710219cc885f0922dc688620c14bc9f0731464e8568a312a5a82042ac732843c95d2e20e42b46916a1442283114626cc885093e748418a34a40fe3c8ad1463a4b92ec2bcb48b89271724898d27a274398a59d61564dca1a2e2a649cbb1272fc4f4c716f42ce3)
(br 205
(k 9 28 0x47c9598214ea58690f61025b8c517325674874ac214e3c84dc912fc52ce313d13729613e254a31d634c790d358c25a494791c62dc63ae209d16e4dc5197531e42c539071e42d52718234c63a56504731cd370f65ac5197b11f5cc4ace310616c5f8519752b25c50b0e327c4aceb12b41cb187592b52c6989692b28e4f45394120e81895a4eaa8859370b658c838c516627a538a124e52c748b70c72bc29cb913d2742bc4e8f216a204bf4fc26eb58d320e28c4f57712b52c5f98f28e2e53926415c538818f626e5b93f344254254d103598e519631ae27a53842d632a65d87d8eb0992551f0838831f62fa85a7a1ad3f09915a41c308fb18a29cb18eb0a342ce90a349c55c538a30aea58488a32fcab03d17e42cc18bb0958af264608ae34c638d709f41c4ad391593ec5ed2709f8a22849c8b32b21a5914a42642bd37252204254c70922e4508d11a62ec0fe3584c94e12a5d8509a24a4c113d09ba7a609ae1374ad270af1820924aa0e27a3446399118224c948a11725689390b12a244409911d634c7d92b0d117429d070b927c558a895e2d413e9b9431cca3151262216a18b318a34cbf2f43ac4e93d2f649c2e8b50b73145f8758fe0e64a5432c625654cd315338c6089c9764dd17)
(br 192
(k 8 23 0x23a15a2f44a91f28c4c9290bd4ac2f43122e67c9f88d21cb987317a494a88a386238cbe8959372f64c48f90354c50d6b1a717a9c8aaa821763aca08d345d3d09c9462b4578b88e65f8aa8308bd34cc519917a0da4a92d08228ca083cae242cd68c52d42044ac2d5a726428cab30635c04ca7a4b420859654872b44ac8d0a316a3c86997e2a228ca097a146988bb0eb1328b851ca31a69497218a2625c9432de47c838b715a45c50c9d1712d4344af1764f847d6b12b4f4a08611772559115d1a42d42d4951d631c569952ba28c22e47d372864944696d2d25849e89e95a4b4ae8c70da4c83689916a1243c9312e45545688d0e65c4810af1722d4ab0c74742d4bb3a419518a4c8b22d44a85f44ad710da4c88a474665611c111e5e85105e91d2644e84e8b22ec810695e43a52d1c14a44f53932250559)
(br 36
(k 9 30 0xb502c93a438d30bd314554a312708127d2927e13a3c82aca3254274c705397a3acb693f18e3524e8b54bc2d65195518eba85581747711e14e9c8d724e518571662dc2ac2f4558d66388310725434c8708712a3c89f0c52565a91704096a16e9593a0a32742e9365084fc9908a34e4e8550bd45c55853942051274b50993143283c91a5c84e89f38c13a3ac992ba28c34cbd1022ac274699274a42344d27e5f828c0b6ac97a19c23c7b08226c71851a522742f44a8f20ee3489592f2fa4dd1728460c830eb1f628cb70fe144bb04e8952724752f18e25e4f8873061cc296538bb0fe31c438652520362ac9d0eb50c50d2728c418284810f238c8baea09d28c4a97e087284d30c72dc2f4b934429c69c7f0ce34e4c86b04f8d12752907f07f2645397a09d52c2c9491a2aa84390625e1cc83903216c18d70bd11a20c5c8671592ac4e97617b60c979a71a21643985e8ba505910fb0bb60c5e92a2964bd171590c720ce303f946264174870d614e4a93105d17a9681fca745c19ca111738d7506b0ce5a9825a4bb26e40cab96f24e1ec698174bb31cbe83909a1843395d1462341885908a1941685110e1fc3684698a1a6284b91171e4e9)
(br 46
(k 0 0 0x0)
(br 60
(k 0 0 0x0)
(br 156
(k 6 16 0x1a25f5432344a4bb1c6608508c211a628bd0a13ac1a4b50a116a368b88bd17d284264e32aa488aa97e0fb31c5a8b71822ec519725240e45e8613442f)
(br 23
(br 218
(k 8 24 0xfe15a4bca198e2b25e89b89a0fe518b99d62aa28d0315545c31cd315631c912b234cb8843a965d45189f9372845588ea5e27e5c8568a318e26821cd315e8b8e60ee122398b70ce17c3046b09a2862889d0ad1a45c9765ac52c56451aaa2ac5e8b58af137305751274bc108b5a0614e6984dca312f304bb1552b42044388316e1a4509171349f0b789a4dcaa8af1325f8508731222bc4c8398c2206628ab2d61225d8308a21025c9d21761221ec6b0ab0b22e46398223a7481a46b1044dd1709a09a5f8620592341d64393a11a5184eae20c45f82892a11a284bd0c211a284e914345d910930fe1224c8408e61262b8a113f19c2089d0e90e92644a91d5c42b44c8951a427459895314144210b92ec2aa22a2e0bb244bd09a5a85e89794229628c3f8ad17a6085eb22314234b91593ac5fa5217a1cc9791f0c127c2557523a2aa8388b96e23e568409f613a5c8aa89f6442042c9420c4d1)
(k 9 24 0x81274418818831fc628e312a24c3047b22e18a06cbb0a33a4296518ab3ac2042844d9294dc8b8eb06624c418fb1143ac188bb0ce34828c810da52c759531f65b81b45e8831763a41b08212c4a95a1062b4d312b1065ac06c6727e2b4328570c238c6289d2657b1070a352c2ad0312a58c2656f16e0ee45c83855aea2dcaf0c120c244e924e2ec6993e05b8d628c7d9430f652c1ac4e9822ec4a9175ec4f84a8bb13e0629f9030c128c7f0c73a41fc518ab2d62646086114e27c5d9a6122938609292bc8d0611a228c6991724e4fc5797e20e4dc4a8488eb0fe4c8758f622e6089fa5e2bc558559763441ae608c71ac344638eb4a41222c84d0c21545697a11a132578c718a2f44184d1ae0813ac4a95a3446d09318a2745d8a717a2bc8b8ce26e26e339291f618e5591f15e5189f8519025f8e612a204568210c72845d8910511342563ec931a652c5f8ae1026086389b8811fc49a160fe5583f93f12a24c268ca0d212a4c98a1020b48e89108a1345d8ab2e40824c999065304144b91222fc55895274b5))
(k 8 23 0x4088710e468831642b8a70731ac1e86118a639290831cc9f8ad15e0844f4a72d60e65d97a1821cc718c50c232851873144164398b90a20f5910718e61fc578bb0c2314690958e65549904c9821cc6288a146117244731324fcc88af2fc244bf8438e62ccc88991562ecb59a915151c1ccbf274244938ab0d234c5795d043aaa608489422dc4c8bb27c26c4c48e93e13e509a209f204e906b0812f45f86227e1a42089f09a26c558e91463148b8990912ecb5)))))))))
(br 94
(br 133
(k 9 25 0x5588316615a58cbb2fa575532362929b94725225aa09713042ec5a85d92a688524c11f43085d8ad1e41f4599321a226ca114326eb789f10313e2b440ca116e1225a85b9322ba316598ae93250cc108f0ab3056316326e68a5e0ad0b327cc128e58d4b13713e54c8e9492c64ac31cb72a218ea394f0fe21c5254b2361e468aea126136979720412d46894b1062dc4f9030fa4a4558ad2fc2cc59c53d251ae2e435d7510e475030b34b42e44bac65bc53cb78ad28658d1b09f10e5b84a91b54c53c929412baab898895256474c285da5a4a53f01f5712cd4b0a0a0652c8d91d28e1366397e6c82ac6c95a29c31ca107b2e43647916e12550c4194b2a64b82453124a5257112f2868d9290731722844893e09f2451d12f28e29eb495d2ec2b4559a22864a41246c97e29c4a8c72924c89296a7589b88e94312a46c508c1081236b194b2dc4744928e3ac56850c538ce4bcbb9472a61f4758af92e5d8a58830a23f89b868a365f8568bb4a447436494a9e2b4a392b2c63445f89b9764f825ca991d256399632f66dc8d85112667c2e8bf2442fc2fc9707d2dca48eb2e4286a78c51f64bc418b70732b4bb95f09251c9596314e43855c770b925c7d8c513e1ac5f95612226e5d8ab23c55cc185c9034dc615b333e0e6c580dace28e254509832522e5a705d26e4d8c196e2fcc8839a862f69791b31ca3)
(br 117
(k 8 25 0x12b05b0792346b8bf12ad28a882ddbb16cb90b73ec16d030b908d08d1e45b16a2550703c96e4083c8812b48f8db9511ae8d80c2358956948f81917e6385c953244284dd8d315a5585b92b2625b98524a5248395b0a6a984a8a32bc6b89798e13e8183d85c93e5f854c9f0b63f84f9a61461228d8ad2960a62e8bf1ae3ecab0ab1b22fc3449f0640b69594e5cc34c28cab13e8f85587345d8f12915a2dcc190317616e49897ad615c538a5a2e3ec8f9660532b4518248558ba15a3992d1471ecd90914e4364af0a30ab284d3051a363389c96e0a128cb505b9b215c6b03a9428383d8672862dc57a520e62d49c8a329c25c284ab23e1cc5f9a215650c488731f64acb786b14e47c2b93e16e24c3d98e4383f9170948fe4f8930b91cc4091f09325e8d85f98e0f2382584d92dc2524f96612e31c2b55329c14624ca115e2545689b17e3ec8f8b798e2cc4acb712927c4bc8f8812366c8a721c99)
(br 125
(k 8 20 0x8716e61c608b32c629d5329ea991b1262ac5386c90e2cc971ae14f4f4c70b717547cada6e06b16e9e97610e698a794629e1769ba0616f54c9b94b1a635d4305d8c74f4438959635d48d8638b711e21c318b514e56ca315327c28c27caf52c5057305ba56a18519a629650cab8c740c40c21d1b24d5f02baa61e44c9292e25dc4ad594fc1465b8ac85d16e638b91632066b89e92914631cd31635bc19c63a7e0965bd4b51c2dc52c5b9471469b8c70c229c6294f2060af4745189f16e49827cd3182574ac94f12631d290874fd67)
(br 129
(k 8 20 0x4b43992b14313d24c8398e2864b8a707d0af21cab12b63ca584389e92d51c54dbb34c63d3114717254d631472864f89ea4a0d2aa6498c7a9e256af95746c2b45d9472625c4bb8988bb27c4c54128659d371660f22cc26c5990e1261ec9729e1a64f84d96a12e27c479632ec34c5d8b50fa2e4ab14f11b21c4d89f3042e45594e26c8716a3044786992e244cf98b14e53c9f95713ea98cd87b2d629c4e51b25624426cad1562ecc712b12629c5d8a59365189896728619c3d8338932845c8ad3165dcab8a314e0faa79a29784f56118e4dc5d92525660ccf9912ea46cd704c9a646c4bcb50b928c558af0ab31cbf)
(br 105
(k 9 25 0x2fcb589b51c0f6a5826d7b0ae2d6a192718e10e55a8e4f48e8d707f4e450d1f4bc27cbb1611a25cc9b8bf05aa724a54b09f33655821d4358d1711f04d8ce31c938ab4bca3584be97123a27c5d86305e4c42285d96663cd398b2525bca484e426c7f4bc6b91d0ea2ecc293d4dcb5ab62863069796f2922ec9b85c96347c63abe07b2d6a38495472724dd4b14b2b41ecbb41d2f272284a89292d25c4b79491562d2544989ad2929b84ca3e49c5c49ca96252a189b93957c28423cd722e628569395dc4189c9692ec4bd1d12f0ab35c8e8bb2d51b0af0d728e41c8713e0fa5d87b1365249897d2a247c5592608712e2e499083a5e2d48e8d126c5f8bb0bf2b4234af0990fa3148f87517624c5a8d127c4dc4f86328c2ee2842488d1724383122e0ae4f8ad51c28c2e85713e5589e83a90e1dc5684f9ae26c4bcbb3052b18f27a23e51ccf8b50fe2ed2f09f58c4f4c118e2ac096558a115a20c9491b18e4bca312f1565c82b84b2b227cb18b91b24f49b05ca2e5989c84b09726c398791320f68b8af16a358bb83ba0e67c4b8c715e4983f89ca5e20c9392b13d1745a91715e1cc4b85193e46c304ab07b2c25983a91e11e4ac930268c211e6c98a0d60fe704a10fa0fa598958832343b88f0613149921d53)
(k 9 30 0x93172364ae89115a18e3d8c107b2ed1b2ae17e688a70b30f6c385992e23e176599ae5ec0d6598bb27eb18568b6284770fa25c2b8a70f606428c5b12620c2849790e26c10e959ae1764786096615a5f823cbb3442ccb92ac2ac498bb12d304ba85594618ec18638f616346d1f04a48724c39ace564bd96f0b355c31d3754c04546c5c92621c538d71062fd7700d6b49614bcc08832725242646ba7a31aae853aea8d89592e55cac89597e2e4bd96f45c0872aca30a12b44ca8e10e26d070505172cc5f99526e5dcb18c730657c24d2b146a183985aa3621cb7846c9fa562ecc10b50c4308c504d8c507b1f4a39462365393f10e2b44788d9021024b9b20610f26c90723e2b4a386c9764989e89510e2a68d88392660cc70b399126255c60959285390bb12f58c25d533062c69f9471314f42ec498f22365f88734431c1464f4772ec338875ec1371cca08952c65da8614616a359321824bcb3097a36184369752ce21c1e4671666b85592b2725c96e11d2629785b26e35c41897aea51cbd855ab22365f8a0a869384fcb70b31b229cab89592f272518c51391fc5c85908724445c671392fd1b0b350c3047b0d92b4a3a961261262722ac870872ee5b88317e8d98711b126c984c5535bc4dcbb0874fc11446cab47c2dc5d8a316c2a695a4e12634a8d8bf1464d855a0e2cc5bcb49272ae25426d4b2ea1665f85d96e56416cab45c5d48ea8e57828cbb1262dca194b15954c9b8b92ea264418871ae2fc9f))))))
(br 105
(k 0 0 0x0)
(br 91
(br 117
(k 7 23 0xa388727424cc70ea284559411724a42fd8327257c2842865f93a4741ac7532e254478794bc2744f4932165a89c8959328d89595f2bc6b857cd71322be5c94625e29e50c959d25d8638e91664f4a59833ec2fc718ab1534f4258a313e2865d951282156a78a1a9651d0708d1322c21d4b495924a40846ae247446cb51760f2569b21721b44389d16a25d17)
(br 125
(k 7 21 0xc6a18b913a1ac5a89f13758ca31661372ec2ecc52b259c3caa608f4f4d10c525c26e60a9615352caf14e24c4ac4192934e2a6cd95f0865ec3387931e60ca39635bc2d295863aee51c5194f14eab8418970af31c499390f21562bca307d51c5c86390e2cd1f17b14158cd715f0c52d454c750950c45bd4f16629c49815caf296688578f235c5da3603e976339872de1464b8c714b1a4258b88f23a431c8717235d0b)
(br 113
(k 7 25 0x42c3585c8992522c66093928cc18ad59d711ccac895ade62c2658315a256ab89b10653cc70a5a5618a4faa60a331c42c959824e51b09f0c41ac51883142368a992b29625d1f05198210e28cc70c72848f9a229e28c3450b14f46c9c89f0c62ac95063a5646c9d09b94b59c1d4d10625649e8950a369c59ca5b0626c4e4ab2bc31cac97625252c50cbb41c564b495745c2bc95868a3627c418bb2962844a9590d22747907d18245c5693913a474bf)
(k 9 27 0x1d2254b183652f0311ac2aca98b50f218e1f8631b2748979820a66897618e3a4872ea12eab85d897b2e2a24b8afa86126cd84523a5dcd59bf28e27c5386728c24c53d535bc4bc5d868aa664caa9434f45f811a409722842ae5187529e146439821464e8ad18a2542544d8a30a32ecc713d14627a4a9a21263045da7210e2e4688da12a2826c8c112f25c419430c428c6085991a5f89c95509b20c2a6af9572aa5bd310a9ade69cca9772a22553d0c15042ac5089915a5c4a88952be12aa0b0617660d4311d04b4bca093f2a22645596f0ae9b83e97e5aa36356ab96f27e07c1594f0864e41cca746c338572aa2b42d85a8d925c46cbf0ad2cc364c515f25e2d54313e51d4b0d11412ec369a70a60e60e65d8950ea5197b11b2c69c8a998e1764dd9313f2aac1852d1b50c20cb30a326e6b82e4ab4744fa3e12615f24cab14325c51a0e2a626c6092b07d5ecc9839a8617ec183649b10c3445b0a321c28e6886728621ca589958cc38b192e13746d6f09724c099092274a31c42a85b156184508c111e4a4368973141b4690a312e4bc6094713e2645689d1a25c89b8ab18a3646097b4fc26cd70ab1462d41cd3d2b23144e89b9820ce274e907525c28d292ec264408c10b888a6295d1422344a8d727a2b44e86d2cc4f44759534e4a4c197f2e20ea474558872365185a92a0c49781d537136574ac9a71266444e8b519c2d5470b32b45d98e8588e91b0959564f446d4b074956254b495713a3051715a4fd531975dc1acb888706b28d832861565dc8b8ad1773451f0359462ee8f89d18e61c9f96f29e52c8b89b2a69b868a0e16964d4717627caf))))
(k 8 26 0x18220c3053f5c4c687b14623c9104785aa384e97d27c2d4d90bf2e42fc759760d2508274bf3a410e3498a1723446d12b1723a45d8fa1c61d228c8325421c3a42d2b40b428cbf1b205a639320972ec4a8a790e265630811d22d4569ae1b22d45d8c509560c489591d22b4244691572845f5410c74fc4fc991032fc2d51b2a238d1d0979b2504ac951262524b793d0d6274ba89f0519b25c8a113217631cc10871371ac9fa5216655ca3a9618221c5094f2c627c3e88f17252c718bb3447506302158c6b8eb12f2ec51cbf05f4fc27c9b08f27e4384bd3f1763992918127e23c8d8970e61f45d8d72de9b85f81fcbf4bc4fc8712a17651a9e468304b78534ac108639261463185fa7e15a6c89f8d220c4f8319223ac31cb50eb1f47183e92e18e474c505f1464bc4dd4f13d3ac54ca713f25ca897612e51c51cc11a226c4396f2aeb189496335c2d4568d123c5d))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001400405000000000000000000000000001, 0x401d5048000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001000405000040000000000000000000001, 0x405d5048000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000001000404001000000000000000000000001, 0x1d5049000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000001000404000040000000000000000000001, 0x1d5049001000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000001400804000000000000000000000000001, 0x1d5448000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x200000000000000000000000051000804000000000000000000000000001, 0x5d54da000000000000000000000000000) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, true), (138, false), (130, false), (90, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, true), (108, false), (96, false), (90, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, true), (118, false), (119, true), (130, false), (136, true), (138, true), (112, false), (115, false), (109, false)]) closed5 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2.result
