import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 5 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000000004004200000000000000000000000001, 0x92c9249040000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000008004004000000000000000000000000001, 0x12c9249240000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000200004084008000000000000000000000001, 0x92c9a49240000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000200004024008000000000000000000000001, 0x92c9ac9240000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000200004006008000000000000000000000001, 0x92c9ae9240000000000000000000000000) :=
  ⟨(br 141
(br 119
(br 136
(k 9 28 0x2442bcbd05393b2d64e4484538995743588d38c9189795d454870b327423a5395613b4bc8988f0d64546b85d47c48c21d2f2d4454d10772e4508b515e65cb48bf2ce5e4872764a4488d123e2ac2b4970b929c638850a14844e9261a25d88a89e8979321a4b5312234264a323a12625e3f85a94e12f454a3139234234912a211529c46893474b90ad0ba1155442b9710fe2749894d2ea5a8910c26059f04e48d29cbb0735a447cd508f96a5e86a89916a4dc4b8872d61fc499420f22964fca196930e8a9511769485c8b50f214ca88730ae25c309374846445a8aaa2a3e85385726e25c508670a34bc284b50a720c1cc9d0450ae5d89ca520aeb483f91a25e23ebba42474d136c484a50a59320aea724c9a715d47d5315317a5a8210bd29428cab0a48ae30e5c93712e6d89e92615529c4f45393224450a3a22a14e5a8d211f2d5210c127a5f80da349729489089117a4684e4a70e614e908b518214e5f9372ec2843c88512e2ee5a8bf14a2645bd2924e2a62e55d0b52f44f4c1344f30e32721b448c9d24231c5e8b515636c689f2137153284bd242354529891a25e41426d8ab27a5d95d0aa1764e8798469a2188bc8aaa529191905da427c85d90a03caa23992309d2cc4c93d2441465a49933210e6a9211566082e88731c21c9b8d72762142b8a995e182598ad156474164d50b315e7c85198e18e21c930b323436cbb0d112490a7207f02890e978f32a636c8989ca4e4c83113d24436848a620da4e4211753328e84388a04893b30a294795e45eaa23324e5a9151624265191392ac5744ac851462868e92718d2de29c264911060a4d49514e449cae9422ecf909c9f25546909c932608498439325c4959373524c4b08d4a72625150479f24e5212d4ed)
(k 9 31 0x2d24cca88d136c9ca524d45142aa949764d45a85aa7238cf90974743e4c705faba4942587987e5d88f0ba4d44a4a30ab3b42ed7f18126295895a9a17e2d4810f32f4176d38a71e663c930f32643cc873e44a476aee1e6978a88494912622249b8993b4264e308a4ac518a9a9a1a42652f26a4a4494f310247d711ae4e5190e32624cd2305e83f8933451d0d2214478978b348c8c81e63f8e31265e9320a9464598c713a21c348a1246be82f4810f324c4bc5589317a26449d5315123a5c4388bd112438598e6494db0871e62ec938ab274474559421a22e8a9a4635c25e799832ce48c5d8d15dc63a521a2051a569797a2520a32f4d09514bd390d21b6418b31712d44bcd717117a798949761a2284baa3a7685d89310e48ca493117e08f344a997a5445a8f315c0b34bc5592511248cc08bb17e1c498a5225e1c4f30ba36c8d45427212614e6d94324a4ed292be5f4a694926a27222a475292ba5349a88ea923088d0ed2ac50ac20b925e948bf17a798a691d6042f4638b55c414e5caa22944895a1b60f3464f925e48c68a421564ac8e894a722444e4b90874844847d266524a893114e54c918931e66a89c84e454a5e2ac4e4d11024f49a9513b45c9692924948c93b1353544e5210d5534c10bd08e9a25d89906892b36c344bd24a0969b6688492ecbe84fc6d5ac1567c85d15a5dc40a8a31c52a520f9534b50db1f412694a422523e4558ad25653c528b90ab2ec4797508f484ad94b0fa538518910a354c56a6a0a74753d0ad23a12929d3948c2a2554b39430e22f52924a6a849891a72544958ad17612690a6630507))
(br 131
(br 124
(br 128
(k 9 25 0x534b729628c578a5a464cc224c31513125aa5a25a48d272c29696a918db2862ec518af0bb49c9b8852c25f40754d1aa2f54914b2be9587f27e0b71a2968b518632ca484895e2f29192b27e2343f93317aa396512717ea98508bb1224fca78bf1522466586198e142244750a121c48ca78a99a2264bd0a91a2284ab0911b621c550a94b429cb70479552ba2a4b729616e54caa93312662d231532ce52cd6a8e0552dc4393318624cbf94f2f451caf0498ee2845d8bf17724e53c7935e0ee5b8ab0ce26e3599122662d8f27e4ac23cc72d429a4c9831225a49994714e2d44395314d2bc2dda117631c3a899a0a42a720da132428095452742758d12d31c5142a49d4142a48d18d18429c618f2132898a996a1322d43c85a93a3f8514ab1865bc96a6616a16aa494629e0b230e5f96a4cc8990514f36c2265a9a210e4da720b50ce5a43f8554e4689332f5290a896a2ac918aa9431424ad2d18e4a49b8b095236c3453f0a95a45ea3a1522842545a8890922344e96e14e2dc350c714c234cb15628e54ca8a66272224c3036986254228a711253c4693916a3c865ca183088757cbf94f0a3624999425843f8cb1745743993f11a17aaa86d2a22eca59453542666a92311e654a98891b628c5588d1962f45487f17e5fc9f94f1c521)
(br 133
(k 7 19 0x26657ca78a71512925e54729a19c4192726e21466ca3a4a13a5e4a109155429c2852511e4144c89a8c25489985d8ab1325fc9b8a52ca54c51933494b4b1a28a5a813c509764d49f8c726628d2916721cbf18611e644750bf2ec2eca10bf49c2f82d46b67c57ccb2b62ac5b8af90628ed18a3b1e31c132aa8bb5fd2d)
(br 93
(k 9 29 0x27e13924c8e96e5545094f06c2594326a29c4885b9a213a578a6a5aa385b8a725a49cb795f5dc2a49095f12e1fca285b96a16e688b91212844959b14e9485baca090acea39551f66a84e8951261e44b89b14e1d4488b954451d2b05095114705f4fca9085344b71472bc630890af51c338970ee4b44a93929a4742249b1a213aaf8a70d54d413a17c89272474b096e13613aa39720972522b6a18af4843189528421c5e95f16e2844a95b2565a98620a25227227290a8e2d4a28672b661889a9a4d42bc6189135453a6615e14e242618f2274544b710a12a5489096a12a10a5b9421264894a2a2184488a894511a4745293525a4ccae98f2b629caa8d52fe9086185e126a78908b4986214968531a2244af0239863444786b152244484a123a4aad604a9274e482ac229e15ea39452862d44cc7f48441491105345230931aa5f85085aa422744b8bf1aa23c25c450a213a2dc2e9a214a1147103496ab789509314aa885a8a12ba5156508f14c16e3594f2aa3444a4a10fe2e4b28a517e19c6a94e23a2aa9096112934451cb731e13aa885089e4e41c49514a1425a97f30c12a17c8520a1a41b85311a594498711a2489b62462dc538828a7a423b97f10e63c4786892109c284c3226139544cd8b3a5247491abe1a22d4299652fe4744886b26a1a2939b62ce16b59d5f4acab)
(k 9 25 0xa38bd2de2a4a295d272126258a3a7e15e4d849906146aa8770ae24227454890a9e4b85189c92d2cac185328a4944e50532a53451c6723c24cb7a460ea4141d44397d10a4e4928b526e4b47d8908ee17e91890a0aa38419052dc30d2b12319cca94e15b21cb789b2aa254b595d29e48c7dabe14227ec195f0875145a8bf0952648292b121554339b629e16a1d48e85f8d116a9ca8e19c29caea46266a285f88527451c9296523a274a693527295829d2b2247f0af0a74e4ab16e5eaaaa18cb31a66c2dc9713612e618ab14351c17c9c9472a42a4af11e54430c639aa1a2b7841a5a2da91830c8f29e31c9587095e4146702aa72554908ea32617a29e4fcb78872d4428a79b614668a7213928a438b4a42a383ca0a08121430c7960430e9c97e2de368344850bf4e48e8c74b44845289b19636c5c8ab0d12fc7308727e958c084cc7f4e47d91d1722644e4d10d12ac4852b0b94142d5932bc3ec4c8d11212a26192e06120c3396912e41457825c8327e7d8a3266549264786d0a1484ad8a3a5a4cc5194526a5241fc6b20a11e7d85f11d2fc1064e5531b612e3a96f2a2aa8ad8345452d2a996b33e5bc9a9336640a23fa5616a4842a4850831e44e5353062428e88ea0a28ebc8909f62fd3f12b1454e5650a91aa2145a92d2bc17c9995b1f66dcd18cb15e53c508c717e3394e12e0e69585b87f0b72bc5c8ab146a88a29a20e65a817d45214184bf1214b4638638bf2a49393a9485246584e96a4941ad051525345c85394226691836cb918c70a8e31c5e85390511e5582be5f94d4d49292725a48c638ab5e491))))
(br 112
(k 9 31 0x991391354844d54729e9989caea2ba34501056926585991751354e49394f08a3546095d5245255f1392345cc4eaca2725949ea3e2026349996518e6445c9990d6584aea9a135266bc965256534b094928e5f4c693d5142a44e87f24e5143ab124540d12844c8a915e4994b54c618812fa5ac6d9014549392326e1a2a392b26a6249094d2928e85a93d2924ac7d92113a624a693311d5f4809375440bf4cca488f10a2dca29261524e8998b713330c468ab2929094f09d23e6895f0955444384e9b623ea68a7a2a29e80ad223e5a42ba909825d44287d9aa2643549fa921a45256529e57cc4848a9a4544688f2024488f9214940ea998bc953514af9232ca0972b5350db2a2c682dca95344d4d715d15254452a7a26648851d2109730cc109d58454525147033a66498b709a54430cdb0fe9c91d4144f44cc5ba4230c2a53908f15a30c428a30da634b50a92462b5010c344c274514ad16a594a696110a4089c8c72fc18e9089d1d42d416a56a425bcb48fe186a885a8519868a89c945494186b39332d62a6a397d24a35c568a6a5664424d4526a5245491f1124f4455131f611f1847d8b71522d5210b5272495232025e8558b728a5ac5251d28e4844848923e23a80845226112214c308d1864e85792148cd111f12e23c8a830d45156a38a90d14e424cbf13910e5a88a8a94942d45f8830c23447f09353c47c5a8b915225c568c31145a424cb54742a50136d2902a5012fc2b4c329a53c5c8bd0c71475152514930451c7d125474125575490db5148f89d1425a8d11011b6634308a323a345291251475749b93f4545149491d2ba4dc9993d0db25434491202454608d75450b)
(br 128
(k 9 28 0x6a9453545f97d28e6245b92d0732de1848f8af30c9186da722465ea522469985e8fa1aa3b8b51821aa4a89106da524b4d10969b6a681aa90a5231d7704ca52244518c71a25dca91211b62446a91a04f4cf8db3024a4bd2ea919861fc468c7122354a29692a2454a3aca08d2a46086107d1b61692f46a9423485112206a1f8ab0bd2bc29d6b17e1525a82a4a74a42a4d10bd3024c84ac99142304c34742fc132a29b6344c497d0d130c4b49518e1d4ba80fab48cb122548c71a22ac61a3a2d45d4bd0b5594524c10990fa6b49997d0da254ca98929a4743b97517a6a86daa216e2d25eaba8584a88f91212ca487910a2444685727e1324e84c861b126890b1232a42d268a521524389192927231c9e82884ca529f89e93f2525396e16e15e94a8e04c9525b9232162346194968417c6191f0fe24c4489917e4fc691210c131cd50891825d41b5890d21674cca90615745b9a10c12642a8912f41a22a4b72421e44a44e976256ae85ba7a1126a8a78732b42564e9862ba91861a7215a2a4bd0a71524889c8a931c4e55136d05)
(br 106
(k 7 26 0x5389d09230c9994917a1d45d8bf0da1fc21ca916e4187308d12a2f4770fe2ac3c8929b61c42a52328630c15e53894a6625261887156252919420db4a45e95d176254751295245546190215295814e8f9521e4928590fe1d440951414164a198d2561cc368772a208129d1f18636c5d88f8a1494b9029ca124ca78812922fc2c89515214e60a3a0695a448d491f521053952858538c722448899)
(br 104
(k 8 20 0x17e25242c484ab4744a5352562164a5470bd48c2f48e894a7228c428c122a27428d0b10b17c9581b51d4fc59d4d23e618a49395d42924851d52c30c2ed2944c47c4c93925a5f4908a30ab2be264a716a14a5b8bd11d454654810bf48c478908a991d4e44744747f26a274aa8c35444ac61ad20fe8583fa9227e50c959390fe474531692461723fa8e2ce9681b49917aa288e956948548a28bb0ea54c5491d4a4a4879122a69b63a8bb0ba554ba8548b219ca6851a925848e84852951c24a94a6625242852aa21891352252130428ea2932152858a290224505)
(k 9 35 0x11d26a2f45a91536c9985da9a1b6c091f0bb2aa0fe2565389d10a28c5689305aaaa2e50b10b14e40853b6228ec085d1391d4db2ee08a2c234aca09d2842a50b15e5585853929415a9291a3ec9989c92b176204c302a4a727e2d55329244c959911f62bc61a3a1521525a87f2662344985095542d234a405aa164b47d9330e26545295244c34a522ac6191203fa2a30d1d3044749509992b26a2946d87d8c24a4c0a7215240a0a0c32e64d4a787f2165dcdb1292dcbe87704215c36d1d0ba23482aa225214253c3e85a8fb2a4284750d62fc3f97918e2051d1294d4284892a24942eca723e2522d623aa78a3a4a2d49196e152568c30a70a12ec3e9771022345f11d63c284712fe12330c8f0b52fc0b554d291866544687547c1861c42e91d15a17c5d8c729e2fc3f8b54a49311f11e1260da6191d1520e25a8498e6948af9765dc24823ca718c29c8d11f4945e9721452842852916aa89b60fe29c5f4b50b5474ab00d22ecc31262d52911a6d89a90e0fa5583a8ee2042889594a2a44a93a4cc23a619822a636c931ae5542e89b14a1729c97729e948570ee25cc49250fa56c5dd471292dc29c811790fa1d4c6a3a16e36861a661252a44e9562542b45d97a17a21c8e8bb1fc1b61d4388d22a48909f98657c30d1f24a3ec538511021764389c96e1028e8bf30447c4fcbb15a4a49c8928ab4cc2a4bd12a16e4091d09d1d48d2a282a421290da4acb294d2661245a889246274569352e4608584d731a4fc50a1620a4a8608a91564b49a92b3028e93217a36c91))))))
(br 107
(br 125
(k 8 31 0x1da4a453c11e15ca113ca989b3b44ba5e5fd2124e534a3818cb724e20c9ea6a09538454a7e0852dc5495a25a2425494e0a5254af05b9c265890a6645421c4a9760bb3847712214e274c108e9024d4948a95242a45b91a1c215e90a0a1351961b4409da3044d5290ee414508c327e4c8398e144416e9092f0c286724e4fcb7a5250848454d292565b93527e5249888d2a457888932132488b498212a8a853c4f47482815e908a13b4889252de474b294d24e51c488908f2254aa9051694f43b55126253c4c949182798989214ccbd0c10c1444c7)
(br 133
(k 9 29 0x6b264948950bf21c23d4d23a2349aa9218c4d4cb0be12d3848c8bf2629789d0ab1065d859c558f315a2254917617d5314e1328f8a504f25e5b8ed2a48887f08c89496e5fc998872ce0873045b89d53c4648554c97843a220a921c5d8978b51525fc93953302559050572fcb787f26aa4852d193b420a76a0259805d96aae84915654459a029e91d24a12a9891f302182a289ea52252112a493108f404998c12a44452f0991821e423c988c109e548bb0ea2b4598a523e16a3f8a292e252c08aea668c84a9454d42ba494809312525aca92661743f89514a2cc8895117d4d44cd755a4870f230ca786116a1f45d87516e304418892a2152a487f0ba0ee5688d1421c24a9112522cd151354142b4438b70fa294a78c312a264a89010a51192aa4c91d252454a88952d41323b84f11a5a44ba2216a59894a6a1d4bf03b90510e52c8f17e106a984b8e611e5d84f48f10e2045d8bf26215d670bf4d4464b306312e9388c8598b68c68893528a4152f23e1192024445f91f2924b9e611e21c31831a5e4149a9564897a17a8092924e1749886123c4a8770fe4743a89d14e087464258c329429485166414468ab054a5e2325a8968b0a5e2b6a491d0ed49423d9f25254c870ae2523f8658964cc254c316605e559c216b4dc8c94d2524eca996717c9a88c95a2024649792926a8f89b819c914bc9489724e604b4a2225a2a424a5497a5343a91d2221125084795a49c828b310529c2cd1f3040b523cb087d12e7091126a4ec94871262414214572022545685a9821d49989d2fcc7)
(k 8 40 0x8130c519370ea5bc9394f15e08f27e2bc518852aa5343e9525143f8a713a62ced0a21743a87691d10a1fca68751c2508c12ca30c9e911404b722a20255890a9212a4c88d080a7e1fc4684f186a585ba322423b84a8a929a54c4ca5614223c5791926697804c96e9f85aa8e2449093306148c34952175012324bc6187f2225f8a50c311a2ac768ad27a294a8929232444a489141413d2727686197e4744689da6649d1112e5144f51511552c4e495070a229884a9422329084153d3044ac908ea22a44826c4c8618c62a6c496a27e8e9330da5349889ca425443a88d0d21dcb484a87f2848c84a92e4142d4ab0b52425788ca2a8088f81ad0151c9d88d1332fcb2890a6e2429194529a27e8e93124a49ca792b0f2548488ab147264a291915a2a4c8880a96224408c10f2484139055245149c93d12a234559532922444c8c11152252f2f4222304508a92f535)))
(br 99
(br 113
(k 9 37 0x7090e4745c9211f2087244b492d102284f92265dc3a9af10626c4489512e24a5794f13a4fc8096710250c5087d3844943a93d2024a49a88d0d2474bd1131c297a8e11e2e49787d14245470a7610e3e471070a5e5acaa91d242524988b92524042b8f928c23ca726625e0a921ca788d28a4a49093b13a8295523a49c11e549210aa4aca292d23a25c4ea0208c90e97a2a2d4414809774fced0b0a5e23c3f8bf10244c998a724a4d44553b1394c49f9193047d86092f0be1dc8089712626c3f85793a2cc508b908f29c5f9334445688c84bcbd51c9e870a9217e2f5250ed234464a50be2fe9387512d474508b92aa4a4465110a529c3844442fd3114e4887515517cc5870a9211e92848a4e7c8bb947252262524bc92922212d2714e80a160ed2764383e8c108742c469312424752f0be2b45c8f91112bc384bf24a524998b50bf29c7d93f4dc20a5496511246406751c469372a49da4a256254b502b9c22049693d12e5283e89620a4e87caaa0ce384a10612e44bcc11211d4568908b526a204968f94749889c85aa3a8a88e8909f23050105792f27e2728a8ad14a5a89710e28c8c9054a41464dd1516a514a695d26a49c5d52b0b5474aa92128e2349e8ad01aca921c4b92b0960c29f9270ae4f49b91d1468082bca912a23c4e8ad2ca4043a87f11a829da26227e12d012523e45992517228d0b12914f51c51cf93ec1827688117242c3f8a3a5e8896e23220c4ac4889789127a9c88331627220d4715a7685310b2d42ce5aa2627651d252663ed1f)
(br 125
(k 8 28 0x28ced1121a4b2876aaa19c418ad152272608909722f4989490af05154ca1a2216e4c4d50b916a5557709fa0abf85b9b327a2a4a4a6e20a2dc8709ca7e7c89107f4743046cc57d9b1aa304a58a71da8889517a414658892922443b4a90c31054444e94934416a6188f16e4cc8992d20a29cf951c3b4a3859a0a5dc7c8870a64dc9f8a353c09620c478892dd2713f0fe49c3b421cf926a0fe23cb72fe4541fd1d15b57c1e4a720a11e1fa8e26e2f83f94f24e5dcd52663188983051117213c4e45f0ed23caf8768ea524144969432b69090530c4dc9b0b717223e689492bc51c898a32ca4cc539f2061a8e2f47c89b14e888af15c4143554749c5fd77068a3e48452d1120a63ca48f92ee26c319392fea98a3a3a24e1da9c8a3a52106548939aa4849e91d0ed2bc870ed24583)
(br 109
(br 133
(k 7 18 0x2ca4445694d0f92222d4568be30c1f94e4f48aa7e2aa5c847a5e0875552713d2aa3a8cfa522ee708548bd0ea4b4498479864a4a99334045dc29c569010ea30c528404e14b48a8b525e2dd3719c1865388f22a2a45099f11214c708870bf9865dcb582f2660fcaf8bf0962d53724ea38358809da13a619251192e423ce116a49c2d5111268f83f85f90e30c509772a64a51d)
(k 9 27 0x28e45444c51cc34a4384bf4e49d284c48710ce25430c8512923c4548d1aa54c51a3e28e4e49b8bf2c21f420d2115a548709211522949aa3228e2f43852924c5544a5134ac0e12e454a2a5c42b4a10e126a4e8549261f490a5e127204a7050d472524792b0fa1c2448a315a14528e70a3e232539551371c4ed0b8ac2a4844a52524529252ea4d4968e1242354468351261649c87514226e4ea8e554f90a1aa64aca495529e484508f947411e948e11062fc9b91f24253c3c8a14c42e229cf926a2749e9611aa4c45191d24427494823ca915a1d429c498a32e5212ca1f21f22e533244484711891f2928489295c41292e4b29452e64644894eb093d09149c494e111f226618708fa0952a49395514e2b494853ca90ce555393b5050618558bd16e5a8810594f51f11f27447c47caf22629cbb92b4cc215291396044b8998b6a524f44e8ad0b92048e9812ee25ca4a420754e41885d5a447c0f28f96a7082755d13d17a21c8e96a25c585212924a429cad1852d638569044d5d4ad334fc2145aa6e0ab4e45aa4e2aa4ec7091d25e17429d390c34a4235272e21725e95d0429725a8712d213a30a2a08f15a1a43f88d1569c8d514e274909152d24a4ed0b52667ca220618d523a5087f29ca187122621c284b70da4b4708284852424b4af04994221c9103e921284ab061a8e4a451c949da186538931472ac57c55aa628c8893a4541e4358a720a2929491d1aa2ac4895a14e2ac438c30fe1f47086d06d12621c8f13c51c9b92922a5e81a41da4790e474428579261da5683f51c95849a6614e258570ed26625c1f84323a07c5382f28e15c5b84b26e14e95a7e2ac1f5132a416e9b85714653c578830fe284898a70f92ac618be17a29cbf01d467cc32852932a574b294d12a244708ab0fa4cc5746186d2e254d111112f48a823c2f8a73b4498af2a416e24ca91aa30d0547d01))
(br 133
(br 95
(k 7 28 0x33e2d4c78cb2663445c8751ac8091114649c2d4999024ec1465488f2024449d9332f4598609aa2541d57f0951fc4e82585329c29c930670b521d2f15a1612f2359691662543f89327a2743485aa222e41f5192521d45694a06b4941f85726a2f46a89d06e4a459843a3a5547c9312022b4518a71a2ad8258d517a4945a88092915d1f)
(k 9 28 0x3b41fc1fc6328e3b4178a389e15a469b3316ad8570d549c18c4148f0ac358f90c30a61ac8e9013165188083f2ac59c6182f142474930c33160bc4b06b15630cbf8be15a1fc6185f23a5284c40b031ad24642321cb593107e3444a87916b28c2c24391914c10ea39f20c351d4923c258ab0a32ce2ba5a58b3061469889685f404444ad57c332296514f9155584988ad172bb85698697857c3f56c14ebfa3a14e21c9e8888439da8093514a4741dcd504b25caf82596e0966185b95a9fa6e4ec49c9797112d1823844a8a914a19cd511a2025b82f8a52b45591d2cc14a2f8b302330cc58a32b628e9782ce4fc51a6e0ed5a4888b522a4b45296b2a6bf89b8ea4a48f059d5f296525371ac5c52f0fe27ead90e05f1464dd672b43b45386328e938538ad0be5586189124c74d3b0934759f1012e216e2d4568a50ce2f4a58809461f25240d8a64cc8f3066186b05f2445fd272be0d69793b0960c34042592f2762b4a14dc2dd1d0c356c28cab126c789783f182454998a48f914e25c8ca8e62c548948a3a922a53d08756c25c2f155202252438449da4ec0fd5b0ed57c92a4e27a10e489194dc2084e8a515230429d011e425c4bc3aaba21451d0113d4544bca905eb884bc438bd1563846094d31663c3a971574c092722a5184892a147405050c113c2d43e4611524ccc59150ea4041795b07e13c6705f2b410e5a8c113a1d421d010be2ee8299f09e1848a89515a3f854949474cb055a025546187f11e079404408889291d45315a252448b9175464244559522aa598ad94b1661ac17cab05749c15ca367c4644a93d62c2a41a4828a98be809252dc49817d010ea444948b92321da709250fe09740449986258538ab0ab30c5289327a5a8a5882a8e3382acad4ed1f))
(k 8 27 0x4791256c138692d43896b25e4cc568a327a3043e9152f423a23a8092511a4843a897a52a393b3843444490224a5287c93a1c29a88e8999f24bd1108515a4ec4e88947c2524489d0fa404308813541f43550117a2948f93b0c23450512511d25e5844b5291152d4809c223459497a0a1c24e8ae85aa3e8889c9192225ac8092f3545141469ca52484ba9812d2574a193527e474929f25b85c5390d1474569550f24acb392123e4d45294d12f4a40ee8f9aa24244894a3209093a2d5472ce4bc9c93707f1aa5ac5792f2b48e8674442743aa0a1c24a4f907f1392424ac9e8d11563046a8d787f4447092912a2224e91512ea3888a3e182a6905404c3)))))
(br 95
(br 109
(br 143
(k 8 23 0x4c9390b94ec4e5131132b4aa8bb11a216968a713a4945488c94a2165543f8991a25c48c8859764e4a3a521c27984ea4213a2b535145354264539222525745483fa3225242927176242708912a2828858e110b23c5ba6213a13a5c86710a2642e41d49d17a15e799211fc998ad13b04b59c3992215f234a1976122938398539723845b8bd0faa88538af0e61024e8bd16e4e4618bb2d41dc3f8830e615c9344419c4982bc9929c264770ae1521cc6896e14e4156510b14e488689291fc28e9c9aa1454155d18d099245110b327e998ae8c327e9b84894f152344bd0d148501)
(br 159
(k 9 22 0xe12229982794e14e2223c96a5c429d390e149452429cb92042d4991391e62ecd10974c4445191655142d4539f214e2b49c96d24a4743694528e214a7a5213b1f24649793344ca90399723843e49128a30c9e86d1a213a54485151464344709192524c890a722422741aca71322425b85d8be1f43887316625ca941420c244a78b50be49821c6b122b385324e0932143588889304e2ec3e9223544a45708517c9884995a28e4184c9553e44784610e10e118972cc1d4b714f63c27a23c5b9652660d6aa94b1761198f2329ba162664a42151d0e62cc4e84b1332ec2eca916551451c8316e0c34ccad27213224c2dca71a2274384bb2d44a47093924657c979a726651cf34547f10e15c489692624dcb291123a1064a48891d2622441a569126538245694e48a9212a22663a829ca91765a4908af13a7c82a49913a484b71332721d45b8930fe708469332724dc9491d22214ea989ba166882b44c9224544cca92f411c2a49c9323449893353d01)
(k 9 27 0x530b544cb3a8e25c598fe12c2b45f27622a2b88aa525cca792d28a3e45489111312e4e8619152624ecdd9970fa59c4b97329c2ccb709d1cc29c4457324c2d48a9472ba22a9991d30e2dca290b1ac11a809511021b4968c31692328a848ae25142625396a05740448c1391e5e8a508891a30c9d0a74bc4e4a29331326a8b28c357423c43a262329a81ac689674046189d33e09d51d45172294928b53e4292c183e8c396f1ac6183594e3458b366186cf8488b215a9888f0be53ca583303698629c3e94516a04e3592507d12c2b5310be2ec532668582d43e8a50432744087510a2346b0ae13a3b81f09e23cb7043aba4943e88ea2a1767092f13a4441ad6b0af17cd993b22653c998d10d130c9706d28a2ec2b50116a1ac8993525e3e4734dc2e420c9d0989061b497a162d42223592929e5fc3e91928e2224a48c8a63e49894e2a63e48e96722a1ac7116911a0a68a8a52bc3842751110b2226cc4a9324648704193a1ac9793d2fe21cb3091172264d51114e4172428a914a10a5a87095a2626a86a9f2344bb05caaa44468853a8e3848e8a39f22229c96e938888bb2665e4a39892e253c5e9190d14046a8e10fe24c2a4f920a4a521)))
(br 121
(k 8 26 0x9b85950b2a42450118f304a88464bd4e49485750b20224c439c20b916e30c52933202828829522f49b92316a3852111f15d2a6484bd13a21c5a8a744413a4c4549011763b830d350a94144c9390c34a42aa9c82489e304998b54442e6c783b8a69da3e20263d1d34420210b1ac771865558b14e1529893b52462c60caa90106b67c619211dc5a9f20c30e68289b26223c4384d8d65cc8a8828ae9788093926499a8e1f49491f0e62226186a97628e498ad91121c4050b11f4ec2f81f4bd1a2a88555013e44844049d1764cc3e9b727267432abf9652465b49d93965c94ac227a48465cbb0b2afe999295241c2265111012d43eae61f22ed2510153c5447c84c8aaa225ad0127a2de8fa6e2024d43e5114c42e654899aaa48d1509914f2d4294852b61ac438568e62022549d22a1a29289c8fa16a484c309ca3e1ad370e12624949484ea2a41436880a4248ca92dd3f)
(br 113
(k 9 33 0x808a39673e428e9798b1061f54767cb509929c4e87d21662c9a8c10bd484a288522a9f83b86e1fc3985f13514a4b8a3a9e13c9305f2543e44c90131656cb592f14a59ca913b4dc1c20d63b9321f41dcd529e438574a49350ea4848e90e53c4b91f2cc21c5987e1f22f42cc419351762dea3aba5146a94f15d1f527011d4705a9f21fca29d734e4543e9261cca7a7e4dc2a52714721c21d2105921697821c3c8731461d45911a1aa5384387f0e64092710522249c1d97a1029a8408e14842785e8fa0b5264578ee10e264a959c4b1470478ee42c870764849f9154940a724c47ace52cad96f26a68cb582b8a72b6514bc87f26223ca390b1762bc7709e1f42ec9515253c4fd270bd2cc24c2cc8724e14c399370769792548c1134e498919216ae8f91274042029ca4224e4198f1352b442c93a4a2424d51d02a5351dc4e9b731a29c44cf91022549096b29e24cb392f51c48423c4e8933e4b507ca322b4808c123a354404e10fa49420c5aa2a4842a49aa2612a15a548f92022650512521659a7e5b933)
(br 137
(k 7 19 0x33186a388fa768091d26a5ac3e9150ea23e16e8091523a26cb309d2745e8912ca888a3a0a27644501166222af811e5a90e7c89b93d47417a4384332c4049b1474544752f4fc25c3b9374cc47c4ea521274044f09d8f94fcbb)
(br 159
(k 8 30 0x549752524d41b95d102544498688991025446a8931b42645d92a2b41c24a4568792aa4ec4a8d52645c94f1262ed4504c96e4e847ca90d6344408370a62ec3f94e16e8a828a474a93843a8932221326089d1724c48c8d1244355330e12461c24a986082932a293529253cbf89508e164988a2aaa1d4498bb2a22e42625395529e2dc3c9aa384688c33e42a4598d12665549e8e10bb4c4948ad23a5288084ca8a15a8a849a661d42e5510993441b4c32f42aa4749e8b928a43929132a49910ba474bc8792324c4a29292a28081fc4b2dc445151822142a44a4f92a25fc8f906344404b30f92a22cc9491d14aa782cd012545753b02b92927a454aa94514a4c93a1a25384649928a132404bd12a3044292606b1524eca887f17a11e4aa024c49491523a24c609c21f26185495a2ecb5)
(k 9 31 0x3445395d16e03f88f8d64d4969323b89d14e07714e2592311e06b5bc8724a1c25a8d113a5489d9462925da6e23a528a89aa13b3161fd8324a1743a9310ce1c4554d50b3922658a516e28ca59f233a5acad93d1a24c43591f6cccf93311f0bd16e3e4439332ce48c518ee56c52a9e15a2d44e8a707710e7c8a516e1b811e29a6e4a81dc5317c22a2025a84b10e2345b88a94e1325689723e3b88310a4d44e98608f24a439f20dcc784f2924d4688950fe2744b8a71aa9b8259463165b8ad2662ce47d3b09530c30c830c331e8e814cbd1f2294b388353c254bb09c2041722a45b8ee4a4bd0b9096688439761725389513a35410e1acb38bb1dc9488326228cf915529459c7c8874d5270830a29351ac9888f88712c2dcad0b711521c6a91d08c384928be14ea394f05389247c5e856ab65542787d20d272762ec2b97f54c2f404657d8b0d66893b24c32c5192714e4ec3a8b715a4cc61a5e23e404cf94531620c8e8aa8174b71ac8094506b11e1345296a9383593a1fc2f8419b32a6474c595b5c42dd4f15a1f25d87ca4a4cc11e5d89920217ca78830871fc998a331e1dc4e83f5fcb3))))))
(br 91
(br 147
(br 90
(k 8 29 0x41841889a3e4e47c9da0a910e6d87c9124dc4646892a1c2b38958c65d8958962742523e4833cc36c9491929e454a703484a9f230456947272af94f10a264ab27a137226af91f28c658888c11523447c8e12464f4770a11322142a43b51f2263489d03ba9e7c8d10bc2ce3b4f914e4545693d1a2478798452bc1462228994325259c9893f3e5011392ca808bb0fa47d1311353cad889aea204338a78ee34444d4b27a0be6d879aa61da21c3b9474aca184b19628c3311508f4e44c8a89f211e808af1522b8a68f9053ace9488f0ee7d857a3a15a224768a310e2f48e93f2a62742a4cb4bc48c18c9f96729e4e41dd2310212cf91394f44a4295470fa12ca79232a41dc690809f28e8a713f4ec27e3e48a98f23a3184b4bc5188ca567188f8d115b3e46d94f15223e5d8ae8ce1060f8ab1464bd0b)
(br 81
(k 7 18 0x2527d8be11a8a8798ae54c3595b04d5393ec4ea5e25ec1894a3205f4551112f42c42d0112f44c25e2f53938c1b6768534d13ec8c92911941436c9d11138c0ee79a160be6c5012268f814e9aa5e8e88992f3e43cc47c79a2a60c3e4e326a12a4e8888d623e8095b12f44caf)
(br 162
(k 9 23 0xad1724287d26a3b410e4e4af9374042546d9392563cca710147c224ed089384a913523e7d87d8aa14e252858539391aa4b43e8c127a4ad010a94144a4a9a2a14e2a8719f6a782b8a929644c6086512a2e43e95334417c2648f2aa1329f8b31f60be958bb0d51321f80b5012a24c4709da16129cdb27425c9f8ab10e54c7ca5e0db0fb57c3e9523b44c8d109714e3e52f19c4a889256538db07a13c4189708a264384808fb1322e4384c12142647d0a11b632c8f8ad0fa384ed0991829a89492f12a47c5987d90629c559012a6688708ed4543448f0832f44f425d052c212e718d51f61e64947d9c22024a50b1b61f23849491f2843048088fb12584949761f629d3104785f2ec5691f2522644b8e127454cd10ad4bca91011154a49c8f91542512927e3ec8289fa32304b08958f33e4252898709f64f4b08f320a3043e853a325d85d8b2a7e68c949550f3344b39531662b48f11927e554a79c607d3cc7da621f251c3cd2942c38c569314bc6d08703886b10e7c93a15a4084f1662264184f4bd2268a84e9b61326882f88f4b43852f0ce4e437)
(k 9 24 0x1c22744751136c265191512244789e9552f44545e92b6c4465310d5254444b09312a22348284ca1644cd1076aa21aa969790ce20cd896125e2148e9f20b24d42745c9f252c5447d1351f27689c90b34425a68a7a132828689391122649a92a2f4584385292022029f87ca5654c9d91d14b2027987ca0a2024a4710a72e46889a853a52252688a142c1da96a3220226a7da62548508e11a22e49a85c9f22f4338971544447994f21623c9e8a892a4751510120a3b44d5132223445e9822748a9c2172a884ea322ec254a10ea1f446844a521f24188c8f91c24285695520a474b30e14c445436ce144442c958f31763e47d91320a234d11051a2464888872266086d88a9663e46892e1673e4a99151822b43e53f23c15e688e12325d4278e320a3e4568579b65e83e5352a602151d2927627e8e9052323044145914f42c385a90d521698843aaa0714a451ce12244ec8c996548dab484e8b312a2f4688830fb1a26084f0ce4e437))))
(br 143
(br 109
(k 9 24 0x4c92d1523b4a192527a4acaa93b13b4e47996a42cb28e115252c42d6910b51467d5306e25ab792b27e94885a6a32a4f41fd69167344af8812a6574aa9811721a2a888d4544a4858b906e4e42d47f284384689294c44ac4551928c184618a916a3552107f07f0ea3b4850e62ac3390b0fa14e8a8399392641a4558d5232454bb15d5942ecad0898c34e442808a44c7f20c859322b42887d2d51103fa264fc4c87089916a30c6545d94e28c558ad0ee8888aa6212f444618a32ee4eca7ade2242e50b1212a49d1150ed1c2978d51425342e52926a10a1323695116a2846a88d0fa888454265111fc2488a9da53c1acb51861d85a88e22a968898888d6908224a110a1427085d94a2e45f1111728c88a95213a234a32bc234a28909da5bc338a30ee30cae87f0a94644c8bb95d3444a85493a2524284c9c211a8887088d545050449150b24e93908a2543b4e115a2f46887085d4693b4828b78672ac5e88d22a574a901f14e1dc3a8674b4344094a92724444e87d25a454579321763445086e0a72a43f9652623544e95104a0dcb88bd22a5744c8549a23082e88513a1dc3a8bd1aa2645794613a6189d89491215367ca926e5445e850aba152688d548501)
(k 9 27 0xa38d527228e949011c2444408bd09c9aa2a47d1392642724ec3b6241529faca2ac4449d8ee2d42021d9392526189c8b34bc2428083b93f51c1fcc3344414948988948bd415010ba1524c5352964b4404549a2182c688096a0ea9e8a2a5e1a25185a49527a28caa8b310a30496906858949324945a93f1868985d0962263385e8c10cec69310c34f444d2f0a71323a8951a20fe9c9190ad414270bd0e1414414d118612d3445d0d1272234a78a517a29c9516a252908828d61a2889764ac256909390a51422e42b8615742348293207f575130a3a429f8968908833b54f14742c2563e90213b4fd2505921612c771192d4e30ae9774445d8890ee5447091920257c548d11864fca3a2a11e4fca582f9463449d87327a2ed530c1094a222225ea422724289d051a724fc3492526e5a894a8a252368908ba4b44ed1511146427eba9212761dc708ba9212f45292a2429a8889212041a254d7711a5746193728a5a4a785d2ca25496a7a13d2ea6891926a2d29f98b42c2226889f98212a9594f11a4a4b289d1210d615c39965232548469011825ea0a7984a4a91825743b889a7230ca69052a22043f8829312543cc9c88292b4a4988a912b4bc4bd3522a688898499865dc9e95d25e414cf8812a25944e9354440d14a52b2f21a2888f30ee5a83f8a315a5987092912f25a454d129e5149a9310f32a45984aad2a98799552a21daa2879a7a2e4605291354442255d17715e9b94f1b72bea589a9674e45dc61a0a1da3cc9c8951524152b12b25c2a2688bd2f25c42b86b15267c5785eaaa23c56a5e25e5dcb3484fb))
(br 155
(br 109
(k 9 33 0xbb11114e2b49c83aa3a4c48c8bb0b91c22f93f4544fc47a1614609daa24e5155a4890a32622849e8e11a2548859f211228c5d93f0e6154ae8c304a26428caf0d680829ca11760fa549352a22f4408e11014f44646d1724946889ea224bd2107c9391ac3a88d1122644e51926a202b78923456926254497825047a729091121611e618808f9574a5836a2a18623c3184b1e62f8368ce33e06d44c80880a5a1548888522a1c268ad25442153931a5d8284a94ac634a596f1015748a94d2aa4c41b48ab424444549915d3e42a95110a42c971350da4849d8c323a4bca594f2de10c858e676868c96a8e52ca897511a4f4aa9311aa4949a9652464fc888b914742c27a70a2a28c1d52f27463c4ac808f34fc1787c90b13c4fc8ab3e4b40990fa47a024c44088d1aa42c218478e6344a909589d4048582621636829c5484a1b4d19432560f87ca424bc2ec3b93d27251ca792f44c15f29c858be3385a4568812328a8d529e3e49893d25e42c9092ea2843851a224644c8799131122ec918994fc3b8af13a42cb5)
(k 9 34 0x25632ced11a53c968991824d4a287c8fe28d1922a50ce30719f29093107694d38c2d4f94e49d876aaa2422d4ad04a9da0f9272898b91822f4e319662ca19314744648a93917c4848f089a729e88997607f3e44b4a283193a4e46093d11a5dc959653b4574718afaca5a84a8be2269da0223226ab391548c40438c951da1da17cf91726a8978809f25384791926a2e43b4f944413244ced1014f49a86d2622424ec9a88925e8c91514620226a4bd1338492823d1312f17c1f96a22a6587c94e10e9185d8a735415e35a3a5488a8909134744395f07cad62023f88719657c91a9a2269a85da2223d3f0448954042f9512321f4438d527612153c9c88d16a594ae9672321c661ca79f24fd130f929c4fd350b5444928ee15f31e4fcf92761829a8a3a5628c9793d22a2e4c308c8b914e7193f0e323a8a8368a728a4b46189d3e4479021da0954ac8c9212be4ec23d4f12b17c51a02152538c32964d44089f98f3e4f31131521da9c9212aa4c4478a709914e27a479432428088113911e888405133e45c9a206312121c5686712e2e4c99872de1b52f25a2a4a2876ad225ebb95f11310ec189092d32c1fc9595e0c6478a79e625a484608af30c4bc608a911117c4783b16710c6584b29c21c898ad15f12c9885f1863cc609110f3256538af15223c5e8d12d460c2a4a728c2bcaf8ee2c211e90890a7230c63cf326210a889762564d43a8a31764f4609311c226a2567c8c129e23c98ad24449d11d222575153ec544888439f229e8c8a7a9629c7184b0f91ac53c7c9460ea9787c97217c2f468a6a17a1e67c91d302454a29751693453f13113f28a3e5010be4d45c84fc8726a8c8b49a20ee5192f2a50b))
(br 125
(k 9 31 0x2de9594f2ee5cc19c19ca110a4996f15e2f419ca94ac96a522cee584392b68c53c1524e5292de3399f2262bc3331e17719cb313928a256a7b36242bc84aca95944a42cd394f44f4b3ab6252c189caa610e10e278af1824e45489092e19ccd865ce31fc13d7734612118cb31a24d4a993d2268e8a7816435a8a278438fe44d4702c9122d4c30e315324c8f1511512520fe3e44994d1a29c96553cca8a7a7a4c40bd13c8756c474958b5554b784848893115d38cb296f4ad7730637ea98338a92eecf9131390630fe43a8e10e478b386d12113caf0590634a4c33b40a124cf925a51421ca90a15444757705f0fe1b46714730c4e49689310a19c9e95e242608438af0f94848891d0ba1c43e8d12d44b05e86d2aa25c5ca422241c69c8993043053d07f214a38ea0c628a102a88b2594aa8750f95bc9693d0318ea5994726a574478a92744844b9292222841aca907f2cc619130b91525e95a0ce3262a44b12a12a3a8c315b1869c85485e0c65988f0952b4a7)
(k 8 23 0x25211a455294ac6a9352f25849687693f4744753d17160caaa2624c344a70db0992f28a8ed2321b69491d44422a94a6215a4a4a791916a2a4988c11a28585692b2528284a52b0b508d5151325a5c44795d3e42a45c8e12c24f4cf94511e3e45348e9111720fa4793528a3449e8479514a51325a0d68585398609e4984651515212c9494525a65a8e22a35616a8a8c314e14e5194f36c1648f28e2227686d9f223a659051269c8549450ed145384a88988e14645c8c10a317a88a561da5685194e2629f8454e12c24b4988c1246554a38bd2d44a50b1152162585ca3a0a34e4a386d14e5dcca9450964c4585052221514ad1908890a8e92d3e42322f52b1d4454aa91d67c28cd086d0e61fcaa8ad33e2bc8e94725a9a9c60da1fc5787523a1aa7089ca2220a7c867ca93b438d5116a2724aca99612b62bccf8b529e2b49da3230c68814e4ad0523a4b4578a116a71a524c521)))))
(br 87
(br 147
(k 9 25 0x79821c911767684a94e4bc46429c7c8a1444ba8e11466d8b4a4a2224e4b90a71da4c85e88f344a89724a45e94f24a4f498828d253842f4ed0db524808951421b68993f45429c4ad15262294a191f0fa244899011153cd2d02749906722a539251f24144449111f53c4552d11544cdb2025985d892a261768890122a718798b312f2f4fb0fb1a26583b4f929e344559192a645468cc594327253ca39b6414b593527e9185e94926a3843b4444f323e2643cd0125e2cc3e4e3244248708f32844bcd112f32c4448287929e44c248d11f238c968fb2e41f29c8f32ea454689350929186d8bd1f21225c8769f61da8286d9a22244acf30f34044d5131961123ccab28db10871f210e798b327a47c388b911240436c7c93217a2727c9310e21f4969c61e62845994a3443b4fb0769112027c8b31a2898688891f24741ad012acb506d8b927a51c528bd22a4a47093120211a538769c63423e8fb19126454cd15a4414cb25e48ca9)
(br 113
(k 7 27 0x21c5e90e464c79292e25ac9a9492561c470a22076a723848c89d29288a46196828b90b92a42847d07090e10e5e9f6166354528cb4b489870859a22464768fb2264d49f8a92649983ec768ad14a4996a15248d154bc4b877)
(k 9 32 0xd5534a58a52e22ac929290c351cdb29e2644a89c8bb34417ab39c22be4489b850a267682749a8bd0ce6d8509aa2e4a393112a53c948d154415c6196a1aa9686d8ed2a41464849495111a2ecdb0bd4446a8768be12c5a92b1062cc166b38ee8087692e09930c80a320d12e65a4969190fa234a78ed266b38c324c3441c2234db2f4bc8a11122e4598952322a44ba2a222264a792516a484448930ae4b4548ed252a98464a90ee2e45186d93a11e1dcc4929146908d518625d0509c986126708ed1722cc549f60d50572a6469290ba1ac2e57509524c5a89925a6d88088d51c30c5c8951528a88c94a5380ee258a397a38476929234398a317730c2a4990db29453ca3915252264888910fe54c518730be558930bb1865dc271192b65c84c89097a3ec398bb26a1989482a4772529091526a4b8809213540e25e89124224a548731263549485f14229c4c8ae14e5a9e61f21da9c92108752c8e8a71aa1aa658b90932ee17a4395314e888474ed18c3b4b3139024cb51f2338b32c24cc9f9492a6484a582e4911394845a94e0ce89a22252448a893a6d8888689115446589b14e24c9ca8e166244908990bd24c688b925c172544a49f63848f933242344568631aa30ca38db4b42cc4e5132a44ac545471aa47c998224db2b451d4b17a2e244ca992b2922244aa7225a5489713a48451c8746419c36d1f28e484bb93713632c4391d0cb274ab0cb17a4cc61889a722a5050708cc96128e24cb92264c4384950992cc4e444cc31264744a8b53445485199f2524c48c8e11512cc2b87096a2a49997a1371b49e92e6d8a58bd0fa474888a912e4ccad95314253c2f89b19630cab12b21d1504a4973ec26d1514e1c26182c88f4643ed1f1b679a5e1da0a71666da2a1b65a8a91f22ac4d8baa9e2329089ca5a21c4995b19641523)))
(br 125
(k 6 20 0x12b2724a4930c1444304993162949f854a6a2ec3cc4d4951724e4c324e8f86310e3e43cc979330fe4442548716aa38798874dc658b3)
(br 147
(k 8 30 0x912aa4bc4b55f2622745543f42c47d3908d2eca294736c4a8859c611a2b82ed0b3e42344b0db1f2176889392de1f2a792b12a2525490e13f36c9888128e4bd19048ac21b4519292a244436c9d0f934442ca925e8288f1051a23544750b1424445c94a1b63545493d142344ed048a224b45196928a464278a2951414528ed11e38c988952b410a0ed4448592921c3391d25e10ea78a536c3188f95a23c178e32d42344449912a2ec438a91424c48c88f1c68a847d2b28e4e45d8910be172444ad1112d49e859a5e23247c9511e122689562164145499623a3b428d1130417c1232acb7ace414a28a32cc344559761761f8ad16a1668f83b4992a495a0215326a2ec28d051113051f29e21c4a4a905e1a22ad010d5232584408a52624d44691d25447d150db2969b8a7a922223044394516a5250b0a13e4294318b523c304a48f94bcf3)
(k 9 29 0xb922253c9893927a2d455860a0230c5d854d110b913224454a0a1865188290220a4988896a6884ca321864a88295d04ea0a2a4174b35149e9250bb4b41a282aa24d411cb9262242544ae9353123b5192724dc5a85a85c9262cc24c271a22ee4c8af9560ba485890469e65d98b05ca722582d4690fc2ee508ae2726181f93a888bb880912a3894869202a79b61864e454d2129452ca893d2625149291928e4fc2b92926a1cc4e4c31112649d888956304515050db2a452aca1222742cd3911a264528ed0e653c3ccc31825149689526a272908a94bc88aba624229852e2204948b31760f47986d24a4c4a289d2322944489513212a1b64e8b322224d011394d419c489524b4204c1354344559471da684349651aa0814d5191321a2808a50d14a430ca88d126217430c94a025942ed4f0b92a4db060aba6451114f1a24fcb50d3b3e51c2e49f93515a1e660aee0d65581b8b956c4a93b176a984683487536ca78731452640ac8316a20255860a6a0ae528bb2cd0b05545a9512725c93f1762cc36c990e630c4f5332d2132808ed444448a12622a4a38c112a46515))))))))))
(br 138
(br 121
(br 119
(br 96
(k 8 27 0x5640ab49c919464bc56a8215c4f855a7225ab085328248c772e219c4bc9710e49c2b8bf0812f4a38a9153284991391192f58d03fab211235c4f951136a08bf2d447c6504494625c4397227228ca70832829889384c89730e2ba53a564fc9889fa3e1865c8bf44408112ebe99927e554318bf15a2544fa8212e539614842e4618d707e51c5a8ad35215c548b093e194508a74cc1862d51117e15c8f9231524cc9786926213e9089527426c5e8ab12e2a45c89d08a2fc53a8a14e1f4939761465aca895b2aa2b290888a56242918692864fcb09330894bc29d531451e45483a9474e420425c9f194484448ab1462a49d1492b2484559611422749ca621365f89c89d264ed)
(k 9 28 0x9190713a204494ad0d22342b51d14e14e4fca388f30c54c5ea3e11e5589197e12b09261a52888678bd4e49903a22411e5c4ed1262fa11e4cc978a74949583893a17a4084ac97a8e30ca7b264c8a0a4e152948be9415e42d4d708147d191191863a85f2a20c34a45a82051109d5a4569751262ac678bd4ac4a58329e19e9392d08719e4a523129156584bf88f23a53c9392d28c5bd1f266254979421024a428e6195a2343e89324628651d1123e16a9f84e96113f4a49191f3b42fa7693f2a41647f0a949c4b8619291da578a197e1474a4892325052117d252a28484348812848f851a2225c4acbd29e49ca09452322fd3109f11e2661865252920e24c3e85495a2d52112a242988468889861fc4b8d619461c9f8e624e55890a8a53c8f88faa60934a4db0ed464174891272f45f94127a5d8be8838a71d42c91f10a53c1845d8970da215411425142843a84b0d652c5bd550c350c4852b24e48c5484bc3498129cc99b612e1b4ab0ad282288710cf08f06c9c89713a2a44492307536c610cf53c2b63a85088129e538971615f4a2926948c29592ba144408bd927504be89d2644845096a10a25c4688f326624474c3132284490aca0e48c26d271262bc4e8a323e284ae94f0ee2ac4b8b517c326514a493924e47c3091e0be47d4117d1023582fa426a46745858b06b5049094f2723a8494641d44089711224c9397a19950441c36d4325694894b1e51c4857d0978a32144512f4644752714747c252408a223aa7894a725a4a295d08ea425a95906d2f551051af61cca08c3a464e41b9270a323e0c4a711f08f20423c9927a1325583c95e13a33ca9a9611e618498a71a429ca32d448c664428a30f2bd92716c50cbf06b11e21c9394727e296618bf0c350c49d1f127574cd846a8225d21444b9))
(br 109
(br 112
(k 8 31 0x26615229d3314e5149e8a92825c8b751cbf2be17c3f93b0e624c518ab1760bf4bcb513327c23d2313a20cc587725614e62cb087713a15e5c8bd2522ec9793f49c23c768b52661ac4ec2d4a91762a64f8951332742e52731611a2e44b0b92ac5144a8be1725789929c3984e8fe17228e578ee3164ec4787f15e1cca093f13eb78a397a28a1525e48f0ee204ca8ab1212e40d65ea821fc20cb523a1522049f099076aa6b49792f61daa285795614eb78b5274b747c2bc9f90e08f2fcb887714e28c4f88310e62c558bb13a49c9711f27e4945488d08f9724f49594e24a2e49914317c23c8f95614e978548fa1324b83a85491f29c3e97e16e4a8a308f2825e8948bd1324947f07f1022645189313a252a8851892136238c592a05f585430bf2e42c87d2d507)
(k 9 32 0x9f14c4797d156604a593f12a2044392d27a20ca288899e4a4605472dc444af0cf5844d89d85ba225f8949614bc2dca711127e48c969492822a6a38ab2c25f4a29290a74bd7114717ab98978bd4e427e7696f1561212dc5389d47c8e85fa5221c29c4851f49c29ca288d2924c8b99270e62044189b10e64c918b7584a915311e33cb093112e27e9389528e2f4a29f60b54449785708a474469210b5252538931761765e8568ea6042f95141c2328f88fa7e4cc919492fa49c4e9912ca4a45a88fa82604a8857a5e4483eca08928b25a42057d2968397f16162c41c752be13f4a45aab22345e86b2aa4f48e81d45e88127a24cae88f2928398128a495430839025a45e8a35445793b0fb25e5fd330cf48c19e40a56067a865449593b16ea3a322aa136a18ab0ee23495a4e11916e1b5411392f51f1071275045193b2465dc558772564cc49cbd0b747450d2f0b51474ccbf02299e49ca70a717a24e7d95e14e3ec8d0bf1592dc3a8a72664e51f07d97520e1f6b092350c1dd2b16a23a53afa17a49c9591f1562241b85e9f61845a9590f228c538a90ea92a4223e54c9595f16a23e5589b19e14cc397329650c438938fb15a9f80f51f2fc3ec3eca1a420da539390872d433d410853024987d8b617e23c4693211e55a0e16e1329395e13a51a225c8a084c93a17e41c3a8612f4275591761412f4999121e42f4cf14e47501))
(br 94
(k 9 31 0x12f1890995641fd192042a5270e115235d1f0b50bc28c16e769525f84092326649c9d939262a4847c7f21646447cc32663ec978bb13649c17aa625e47c508bb27c2a641d5924a5949e94128a5749f840a92184a893113e5a49c99e0bf204519332764949093124e164709a93123048f8d713e5a49ca222bc1763e89707d484a48cf1428f9272aa624b296f28a144388b7152524b89411a42849b05aa326189095e161484d70508f2838838732e227c408cf12135d7d2a20a61323f83b99e32c4f8bf0fa2bc91857a3e2dc9383c8b235d110aca7e49c838690cf54ca78aa01e50754c2ea42448908ac83cac24e45494f2853112116b136a989f1265745d90b0b74649396904da4a2eca904fd6f4bc2249724e2dced05d92554d1f0909121ac4a93f5041ac2a49b2162ecb53848f02e85f8d627c708af15254c348952621f45185fa422666185da3e14241c5523d010e114735c8594f2a64bc4c8a119e444808af4ac1ac1125b93d47c0ed3314f52c85923083a72564b494f4ac93836a322965494905491e6b8448a92463048ca5e1464f89595325e2a42a95e04223c952ac1d41212844692e2b49788891e2fc9c84533c0824695e20e3ec890484970ea56c8592f23e23439942618508af1841cc990af26c558494e12a42fc7d9232561ac4b8af16e518998fb14623c1851f28a594468ab2164bc8884529e4e44c91924cb9)
(br 144
(br 128
(k 2 1 0x29c73)
(br 84
(k 7 20 0x53a0e15a2ec309274a420e5396e2bcac89997e13a5591f2ba4945655911ebe85ca7211aaa83caba272168c5a3a14e41d6b0495140d29c88a2ac11e53a520692dc235451729285b92a2665146d09c96e5a9c225e2764748c943262275532924e4384bb2c22bc8f94511a3e82049f1292dc2597f15e54caf9712b247cfb09297e33a4f9271272dc305830d73ec12c4fcb747c47cab1275a4578464b72eced)
(br 79
(k 7 22 0x2b2538a19768f98727e4bc9c8a317e21c658971270519128f8cb2464acb709f9425786092912b3846595b2b2be89f99e25e4ec479252625a4a095d2aa254af91f13a49c4e4e135ca48478fb15654c5d8a70c149cb489391a524ac89799e2fc474951962756104e8c13848f9232924e4b0a320f230425ccf23e2ac449690a22fc4e941292464ad05d9da182a09390793ec9182fd414fc56841a321b4a48cf11a4a545)
(k 9 35 0x2fcc399e0d2479721269785c9460e62e83fa3a11e23e4fcb92dca289494954c172888a314e2fc8e986142ba86191127433c50cc33b42dca18921443e8952042d45c8bf0fa514928cb1762bc368b21ae33d713125a49c88885a8a72e4929391965845d8bf31248c9785ca3a11f25e5093a27e768ca9292c248c978cb2726243e9250b53b54715e2664a4c392f0bf4749f87f08124c5ec9d15e2ec3e92527232d0728aac85c8474812d4c487d0b754c20e5c9272a6a49710b22844e9451da4e4c111127e23c5c8cb27251cb893b246102678af08135c2e51f24e514770b923a2845d87f25e4a4578ed2ac2e44a4792924443985d2e25a4308ed0fa624928cb2724691905f83e96e4e48c8b91566084b99e0bf20430c5b93941c928611f632c5d88f19e3b8ed11a35c57a820b713a4aca389b25e35c5587d989316184a98a330ca485ba3229c810ee1b41788f15e234948b922454c54c5c8618158b954c3484b0ca608cb29c2d4ed13309235ca08ed16a23c9b08117223c751071f412a539122229488d11f0f22548888d0812d46592911e2e49d05aaf24c49988d1961dca28bf1729f84d89d0552e4970b204a8fe838971ae4a43b92324e2dc469462ec4bcaf91f1822345c9392ac2d45c8da2725792538428624c349021232e4558b712e2bd1d0a133c4a4a3883a221dc8f87f15e2ac6b8973524945b85d0b42e45b8cf23e1dc2e911684204510b5224b4919081624a285a8c10da5142e88950435c678bf0ee47cb488928244416ae217e4a4ed0b9234ad))))
(k 8 23 0x12712f1292a4a987720242c7d82765b92a8f86b90e1c25d94b0b72d416e5aa4e2e488a7e1c20b74fd590b754c5785088a2ac4bc8d145254d08c12ba4043851d23e8384f9464f413e22412a8f98207347ca115a5388727e1824b8609ae1c223e4a93a26227d2704e96a246809490ee2b4af28c4093d20e5f4c896929635c939512626191f2d24c4aa8490d24646b92729648ce111a12a8e96e1ae4c48c99611f13e7088fa5e25e6b839aea25cb494911f4642dcaf11a16a809521c247cb90658b541cc58fb10228c9894b0439526b85d1869486b851ab288a560f216a2852b29241ca386b28a2dcc184fa0252c9e8ad25e2e4cf129123087222609332721fc2dc4996a2bc568d707690e42c4ec6092e2dc498750fe2bce11290e142d4707693e2524c8750f25443f8b50992668893a22213e708c323a4e43f8ee1828384f8bb13a4a85484f8754cc8391d08f185014fc2165d972464bf)))))
(br 119
(br 118
(k 9 30 0x9789312e2344397514e5a4598979462bc5d82ca4a48c388ab2e214348c4389728e27e3589b0791532d451d2913a36c5f8ad4bc5585f8db0994bd370bf0a48ab5e4c495d2d5270330a30fe264a14ac484bb0990b510eac8e217e2d53918e0575649f9a926e49c559531865a43988f3320928f84fa460f2568b505712323e25c9f06d584a984fa4e16415c9b88151c27c830612b4990aa5ea2209f0da1f4539594844c8569761c45a8852924e44a8c717a3481b4bd0872d4538ab0612cc5785e8d28c8ba96928a604288ab12a1c44097117a214968c72924e48912909f18e518ad03f0ad4a42cca336c36c510ae13e508b08a31125a4a2847b225e8908a323e31c930ad0e24c856893176284938992564284f9210c26459529e56cc98e32a6674be97935a664d49a12da5d4d892b32297969121575190af95a124ac8bd28e5d43388f132464a999110aa484683893e4857112112b4a48e8388bf1cc5d9471b647c24cc70ae1374bc36d2323c2ec854e423e5191917644c938812aca90a388f14e25c9b8aaa4e204b884f90a1a5112c29894114326256caa8591264743e82d8a74445146b0991865794b2d6186518938a3222418124852844952b04d87328a5fa722246389c8992541466186195e49c4c91e18e558b384793e504a88830ea5f4b08492525144e4ab0c320492889079092508408c25e80cd131b6242889766885054705494629d3913610e9584dcbba725644e8812ba4b4b89253125245593210e3485595a0c62cc639590d626c18e55946a98a09062ec4bc21c9384e5534bc9b23e2b29588893a24e518518972ac5d82254144c44c50d2b32a25c5191f24e28e55911282908a09952a650c5da6e25e4ac9994124e204a48ab4c49f02c8752742e8508fa2b4344851022424494112110e4452304e98e998538c728c5642f5392224847912322254cb78c726660c3c94b52451d1312132a48d3730cc1)
(br 84
(k 5 16 0x4983e8995c45392b2722245da521768382051d4842f84c8bd494469b62525086da622ce688c1)
(br 109
(k 9 26 0x2b4cf17e13a5a84f8fe20c5e8612561663486b0591144683f9862ce4985594e19e2fc750c30cf2f4348a712415a28cc30e24e4214a8a82146ac861afa2ac41ca72aa30c9587126607418859272948cf1562752f2ba03aa726184989b91e2ad2f0afa8683851d3366c2ad750925dc3895d04095a2ed4148429c998c327257432851a4222841c812d44bca48a09024ac4e97d16a12491932056a669091a0870810da4cace30c2047509923cac94907541c264492fa186205510aa574bd1530a74e4ae8919860bf1d495a4215a4e8958990c429c3fb3e12b48d9503125eb58568a48c34e57b0750a9a0ebc9210ce39829d2b2ec28c9ba3a0fea083388707a29c5184c9361565989d0932ecb5444b912a24a5049585197a1474a4a09720994bc618bd4e42f4a09395c41f4ab04a53924a4c9231065143e89517a5f84bc9593252cbf96309951c2e8971562541fcbd41c27cb510711e5d85450717e2bc3589713629cb88511761749c89c92a1d51d11d172908518518c34e43989707515c1d4af28214e4f88309f2ec2e4ab07f2fc1d45ca425a42aa5c9392925a8479370c32045d06d0812d43ea3a2a60872e52b24a4a48f93724e48cb48831762d4bd444d106716a16a4a4979022ed3114110212907518459a5e5c8308e26c44189f0bd494958bb2e25142649b971272494b50bd08f102a092917627c3a912246c8848d4117247c40b021024a5512424c519)
(br 103
(k 9 29 0x4a46bc83a729496b27e50850a6e584c32ce246bc80f4c330aa1893966132ae93d44418e41c3c8b30fa58c7188728a23cb39612a65094e29650c8d29e0fe29697a6609b27c618850ea2ad490a325410626443a224e851a821465f85bc51d610964dc638619561a44f91d4442c96a13916a9097609b2f43588525629cc48b517623a2644ac6d1412b430cbb4a45648eb325744a5490bd544126618a10c22cc1649d08a29c5aa4217a2422b4ba8c25443a8720ea0d6958b52464088392b11ebe8a58b58978ce12e189394ac4e5410e60621cc590b348c9083c95a2562d8359360a74e47506d2428e8a197e12b30cbb12b0d671a221110991642353924e4841e87505923c6b17648c569072acb90990ad0ad2da5f4a795325a4c93913a5644fa5e172204ab09b28c4bd2b1768c89788516a38cbc9271272049495329e29c9988d4c42d42d4a109927ca89410b5159445471111f4222be93a226174ad0a11d42d5390a34c4908ac97623525)
(br 93
(k 5 16 0x56a56464688bd0c347c30d2b23e25c9e8b9445590ad11e558e312a59c998bf10744c93889)
(k 9 26 0x24a2d48726612e28c4d83988116a25c47833ace256be94f167504999264c84383c95e1f44a89b11d19c2e84b28a4dc418959452665442485d24a44c4aa8e1cc5ac8f3441f4978a0a72a58494689421a25c8ea1a29889786b3041844a4474399321d421cb94444bc5c95a23a28c9794b24a688439822f647a461231269589511e26ca88b48fa52c3a8831234e4a786092f28a4944191323e4a5412662d4989c62724acc118e5a43887312e4744e4e31264a4368949428882c96a35c468ad1722543495607f0609322b83895647c1da2225e498ad17e49c4a91328a28c47933050a5647c559c61a49f23222411e1321fcab0ce1463284d14115c2aaa09026084483a89f504d10c22324983a95d292051932d4a821329594315a5c8928a5a8e2b228ea0a5e136aa8928ae2dea1893142be823cbd2326b8a393a18223c5c94e0a3a726892526e465291392344a46895914228cba95f1454bd211131390b9344a32561a2248518fa27c4a88d09c8a32526897d2b25c49906d5042846385ca722352104c9a21a2368ba20e558a19390ba2a85c96a0bf2f22ac5391f2e4418952b42045ea6227242a3a0ce1328e8b910647c6b9370639460b219c870f218e2587d1ae20c3449f0d12bc31c5d15a4852b05915a27cc109317d25e48c338d726e47c3b86356c5b05908720d4b08f10a3044c94b26e28c9b09f15a5584388316a2fc1e82d124304478a314726c2ac578b526247d1d2ee1364f89d16f05f19cad0bc90e19c3b8d615d06752d2f34415a9798e20c28e9791f18e20c4fa862466b85552f1a26549289d2b220c4f8af1566ecc584d86b28cbf8aca621468f81ea8635d2b1fc4bc21cab0962fc19d4b2921568393f14b0fa4c4418d726c47c978d632a0fa4c8a106d1cca385d12931c31cab13a27c2ad2110e1426b8ad4aca7444c3))))))
(br 125
(br 136
(br 104
(k 7 23 0x6198e639371392841acc110623c9e8cb13e24c9d96e13e9089d8f21729f85b8b923a20c4d89310e25c599b62525d84988f93e4e8948db4cc2dcb509916e2045c97a0874dc3c93d2be36c9fa1618628d490752162643985d0f22724a439926126618359b625ca385789914223c6190e1864849d0bd2ed07)
(k 9 25 0x26619e19e59c9993e23a2ecb748452ca1a5635c2426393941c15a31d212ce19e1fc8f20e1d53f21609713727cb4a427683e863a7e5bc3390718c14327c4853f2ca6789098642c1acb72ea36831c8f32615f4e5371ae59c339072163b9470b709fa562d48e98e42c7682c93e1023c85ba8e19e5dab22729b8632c230aa392531c6b87d1263b45385b8ee0e22149f0c315e3c85ba0e242ae8638b24389c8b70f21cd3d10711f30ca307112123c12627d870973b4ad8f20ba9e89b8e616923cd706b91e1cc8f93d18e9f841d292b4518b72f43b46189f27616a2c25e99e2ee4fc83ab21da27d5306d98641ca709d81d8ad20e369592722045a84517a6d8cf2dc27e2b49c8f2a384fd4312b4dc2c91d2a623a248a5a0e1fc870af27e4ac3a89d2f24e453a7a15e0b24e94632c1065e91d2721fc5649f0cf2bc24d472ce25c4696d13628c538cb5249909babe2749d8810855242ecd70c751c27cbd06b42c54c7195924c1425ea0e0358d225c4098e5b84f93260831d370cf21cb38bb12e19c33d1f0a110421c9d09d23411e9094e102498438932bc4c85e80dacaa965ec4398e42c9d835b22574b703116a2644990b1028385785e85333c7909b23e17529c7f0be24c2b4bd91e14eb38b283f85727666d2b23e5dca494113f42ccf0751022f44689928242c9d8ad14c20e3f97718e674c397b14e4848705707e23c3395e092a0e505651214e49d96e1324acc589d13621c299432164a447aaa19e21c468678fe2bd1d083a7e2342f8572ca24cbb86715e2dca08ad26621cb395f2aab080c65689923c6184c96e0a6578b294e2be3385693a2862b43396a9b9b609b93900547caf8b5594db081484ad8bd28c4e45a94b20e304a887951cb90a999f0e62bc19ce330e0826385d12e8f88709714e8588f8a3304b3))
(br 118
(k 8 27 0x26e5b8812c250c498c313e90860a92296a383a8c11764fca18510f22f44e94913625c409a223a2344e88117a5dca30c70fa90a7226c5e94928651c4089311a2546d88712e226b0a822f6a884fc908a32766084f8f223440a6209b885344479334e49289d11a2d49f8bd15a57851a1612111e2425b9470c20d6578d12a42a53b2b244c538c31262043c8a34a41b627c53a6e4fc85897102524ac8a32644a44a4d499912e5e44095914e53c60a4224c859511664fc519421b615e27c15cdb2dca79472be47c5389085ba866090b49c27c4a49d952204618951214e4214c72ba2522a53f0a9224a489da6251c8594135c2dc4c9250f22346b8932162bccb056a864eccf)
(k 9 39 0x4e44097223e5e89582b4c7214548ad09b5449084916e2d4aaa0e172152b094e25c2b58908516a29ca8a4a0fe23cb88b712e494710b91471d45a9712564e9b61260ea2dc619729c82dd4310a1142b86310e20c5d8751524951304850710723cc09510fe25c929b62ec7908153c5785d13923420e5c8c316a2142d45f0b94e49289715e174890568a099e1729f8af2764acc68492665142e48116a6d97126433cb30c727c53c4c8af0cf41c3c86b0ad4fc1cc932aa2a42344ca6e38c30c349122ec4f97a13923c2f85d1322bcb889f28c57c50ca949c6ba521462642d4b71291465e8274549274a54712a2de3f97123e6884dcad12115a25ca384989b4e44a8c341c41ca30d12647186788397a30caf93b1511a2a38b70ba2724685c96a20e4c8b34a43449095f26e408146838bb0e638ca89492765e97112a2054f14349c4f84995235c137344a88e330a9ca3e8e8494a9102474345394c42728e85691d018cc713b15350d2933c618250fa224b709724c33c814845185ea8e0fe9285b9662646b92723e5744953f13918e6884e51d1324f8a92840945c86194b057d2b4a4a596f12e2f44a48f2fe51c4691d36c50894ace4f41726dab21b667a0e1a22a4c713e5d4988439ae8582f43fa16658b08a490716ea092b19618e1865ba3a07330c5490b0962249f14717441d4f01fd1d17259c9596e4cc5392726441c9311320eac8b88d14fc2f89ca3e23a47d3b099494c1)))
(br 131
(br 112
(br 133
(k 7 17 0x25e5e4a11b64c85097a2665c841b0a1332f57b05f2a43b82854716a1b6a08ab2221425ea4a28e20d5912f31c2a641a522669f86d93f28e4f4c49112d22e41f57b0755e45555109928467a3a26624a3a9592d249c94ace17a2ba5492935c0be9b8a294e264545110c725e9e8b3afe27ab484dca133c3e8d707f12a5fd330d12224bd4704cab22e45e85f15210eb38cb4fd2b)
(br 136
(k 8 20 0x35cb509316e11e618b096a12554c750c35ac24d33156139285012f42e4a706132c428a98b90fa1d45b86910a4dc9c8ab304678428ab0932343487530a29cae85e96a1265c9210539332ba4f52f2962e4aa921146408428813042d4bf31c08228c3c86b0a32852b0fa51c8093a2ce47942bca725944e47928e10a6189c92b2e41f45e4795d44e4ab0c35b4b083ca4a16a2dd21092972ae8a389316e30d690485294ac808aa8f24e83e9966889c8c311e32c559791720925f86d12b494ae89d2644e41d4d11531728e85ca4e2a68f85cad627a4184c927146a185391a0ea4b81f51d2ac2dc4193a23a8089c88f97214e4e8229322349286398616430c7d0672f42e433d4328c4bd3715916e10e5c8990b22f53f4acdb)
(br 142
(k 7 23 0x43aa24987f2564843186918625c638cb081254468c10c32642d4bd0a8a865c85c969252264548d72ac1244b84c97264d1f0d11212a64ad7d2bc204555011820951fcd10a9264958248a91069484a8a92f41fc5fad22865c96e17247c6586b1ae554c289729e5e4a087d0a73444a85c982234344991d429c4c8a3286254cf0850398ab4e43c8b915229c4d88554c898c0a560f2808a999e29e31d690d1264a1)
(k 9 25 0x18e21cb50b26d8af14625c20d2515222433ca113a14e4683488d2d6184b49612aa20cbd055aa6a7851a8628e33c34a6617228c508ea0672d431ca724c23cd70a90a929cb705a94e6889c84dd5357ca284da8e50c164bf0a3aa69f8cb07f19c344538ab23c4accf24e16a6b868a2617e1fc67a662b8418752561b69f86d97e11e5e85ea8e1362ac670bf44c6b84e47548431ccf30c23c1b4ab05b9124e4a99821842ac9b05e98e2aca310a2f29f8348a31210e4248909365a810ab484b2b220c6b98e4e8448b50da2752905e90616a9c97226428e368ab0bd132809792524e4aa82b90a15e4e82b96a08552cb19721010da5b8bd1464a4558b916a2289f8b5a4244c51867202619a210131ccf1674a4a391f614188bd0da1f4448d114358caa8b712a25c51851a4208f4849d1534dcae84aa4e4fc809b6a0811eae9672e4b92824a4b38b514632c578ab16e6883e93a272ac88d08d19ecc8494751465545aa420d14e495155272608319422524e44a86d1962244e459156574c70ca96515e234e285d12c3a86398214e5c86394208528525129674174950752641646895910e9c8284aaa5218e5c93912a26451494955564254c119c142619292a252cc38af0592d4e18439a2265434ac5549c85b84c942958ac95550c56468af22b24aa7e0bf1822d4558c719ca903595e15c9987d1721841d8970fe36cad8ac9363045a81ad3916e518cb1522ba5581363fab22d6aa95d1822b29ca565e89485ea4211e638b512a13a5493935d2f))))
(br 136
(k 9 31 0x958fe2b45d92f27a35c1d4132959020d61324394110167c4098917b4a423a5f9721426396901b2ba51850a420fa5a8bb344274284c71a4b70b723435c5d0f225212e43828c23d210ae5252931c4bcd10d12fc8f8af0931741b46887e15e1823c8b918e2889e8af28e6346b91d2722e48595611e18e858ee1464e45f89d1064c84c93d4045d9860618ba1d4a112b28c9085096a5848e90106b574a085c84a4a131c1e4519065e4544ad312594859410c2408164639424e863a921f44c99e12b0a3a52092a9af66f48e82e9254845857508f5549e823cc308728d391290f24082b8fa27e4acb5159574a12922164a44d8af18616a4983fa022c26788e8ad1535053712516aa48a992b5a42d53912918428da12724383b2a647c498830572fc288590ee1b41e48f15a2dc2d4810fa2bc391391862dc8d2642b426cb50921889c955296574b495f16e49485941292c884389b32c2669c8b712e2bc1fd292ac16a30d292b22522d46d2ba5045652517e524c708127223c26c5a9262ec2650b1ae2b4264b70618b232c938b515a26c509492ac24c3a98e6084784392616a5589710b23e6188597e2722acb70a107523c618974a4284948974fc2d4ba8b72c22ac9391d2ba978a58ab2bcd104b8a313621d7b0794e4618ad1325c97a17b13a4c86b0c21322dcb509d23cbf83d0c74bc264810b755433c4194616e3e89c97e25c0d44bc3f8532d642cb19721743e94e2865d89c8b51765583e8b91065e828cbd02990a4c85397e1064e8a19861465a8a197613a2652f07912e5241c4bd0b22ec6191f17220c2e84b8be9582b9566881d4b90cd9722d48110a2344ba3a0a89865545aa5e604c583d1872ec264ab0e216e3084cace25cad0b712b15a18e484a713650cb384e93250457ca08fe5c8611021746244e96a16e4b87d1a430c4e8bd404db)
(k 9 31 0x908db564c4965097344258813425e42c8ad05c94b36c3446726632cada82282aa868aa235c264429412a61cc3f8570be24c2a85e94617a558b192f274124979670b217cb508f10a2d42897627230ca10711a4638408a888128a484a084d8ce1645a8b71a20cf59c4786d0fe4c89c9460238ea1fc92945226a38733222245a9652824e84194e26e50cbb1652ce959b628409d50cdb1026397209936c958a496a1729094f0b52ac4485124a1d417e908b715656caa8af30c645950db5445386d98e174ad05d881484484c72346ba5217a4a85d89094e4bc688990b22b4bb88d0fa47ca920230425428c50a525044b8952d6664c49692b226452cb91822a4b708127e1ac3452116a1f4930c11522e4c70b590e1d49b12932c15cbb0645293452b12b33c2846649912680847cd1081304548898d12845c95612b51ca9a925e97d050a02539510608ea5642dc1d4c10753444287e26c5d8ab0a12bc3040c15643f2845d0a498228868a3e1462f4b915917246860868a56234304b58ab28e90a264044a45c99e1421d48989499e254a493f2643444c97e18e3448130c1a22ac5a8951fc4b8b717e30c538ad0a72a43e8689762aa14330cb91d42d4cf0d147c809b68e840828cdb0bd5fc3e8ab504a8947149474aa82e49914e0bf474a3149544264750752745044eafa11d504ab0aa97ab484cd412ec54c5ec479b623a9f93317a2eca79132ce4bc55a526885e94935c23aa89690be6045c8950fa2eaa48d719e95817a958ab0bd186c1a5233c3b94b11d31c8993d28e254609422342aab08aa8d136cb392b0b22842f4d715a13f4a5790692e4c49471821a255952081266634a7a525549792b14251c4a87d5650b)))
(br 133
(br 136
(k 9 26 0x568304bead65c8af9a22b4c38992469594b1061f429c8f0ad5553f0bd1c24cc598870aa8a68e9672d257c919252525f84e8c72525f4b48690f229c558b313f564cb1590875246713b12930d5b0918c725267d3f19e4949884c8d25a4b714638c172b78af9b633cb8833cdb2648e8bb09927c264e10b734431d5526218221c2e89711a36c3c8e113233868ad22ce4ac5a8d11f423d3d051a5217668821cd14744759915127c2656914749459d3309d0c21c42f8550fa1765cb3a09f3446184b97a9884398217236c9498e5f82b45c91e1fc5586d94e11e4f85689f1296045586131c4f4e10b398e60836cb96744a53106597e23c7d145370d11724a44ac438bd0ba184338cc94e2ac948ad12928cbc895ad26389f10638c5987902dc639334ac3c8c32c65bcb09371322b447a7e2f44f96929628c7186733ca105bd2b28e504998ad1665256717e6b8aa941266544a59472b20c727c94a7e2665c89f99e58c4a4ad0c333e2fcbb9332c64f44f53f1666d8e31752c64dcaa82ceaf98e554768c34fc658929822be4c95b28e2522e46085c97a2642f85a9b6252408cf13e5b85c9293452b03055916e959250bf4ec919892da2b49e8e32b65844fd792965044ad472aaae8709ae9784e85b8d11562b4b30b74dcb78e316732c5d84397a26e6783c89928e6652b0254fc2b45a8cb5245e4a49820cf36c5b9721824a4a598e35c2f45549f2ba4945d93328e2aa8e8ad0a99a25c8b48d14c4344c11ae0c12e4c704096a4a4a38d12629f828c4693f3b4718c726223c598948e32f427cc11762b42f8b919e35d492fc52c958db1321641642d4db2fc27cbd16e13a23c3088513e638b1a521b62f456a6235c4c52f14527)
(br 146
(k 9 32 0x548bf28e4ec9e9455c42c8491121a45c8791c44bd8916625c30836d190e21643488917257ca78753325e4b4883176a08a0afa29c17a2a4db33a09936c9f1062a29585ea9e11e26eb39a22e22c9790ad2cd290b95242961a297a52508a28464a297a9b93d29651ca085d292344c71512829382852935c35d310990a498e17d412264bc61879171574265271664ac5c8a717e17a6897930428e23295a5e30463ab216e17a4bc464c72a43c8893025a4538c128a0d2a0854af2132ac868aa22cc525311312844dd2b1ae7689594919e30c2e8ed28e49c6b82dd7131c6d91a11e26e1a24783446b59cad97e62ca79131c624e5985399e14e958689562241666794212f1c65994617e658a392e30427c4dc1acc591351ca93021842a44909f224bc94109f4643a8b90a9ab2958989591425192931c4dc59c6851951c598a11a24a42e9231b658c938b91764acbd0bf0b333c688db20c46412cc704b16a284851194ac9485d35ce1)
(k 9 29 0x24e13e9f80b276982124b498e1464485a9ae1332f43b4d12a44682f4ba9964fca985845992b1825e49f8a327a6598e5645f89f93e6597e14e5d92314620c9691d5844c52b0a71966b89595d5a435c4511d3b4309522a61665f9322d4264548931565044492b13f4c45e9a27086b94213f24e708bf0b5625290c10a324e7695a16631cb90d728e264ac98636c039304568bb2aaa091d11215294854966282a986598e23a5c92b1425642a5311b635cb705f93e2f4ac9710c22b42b4c315628ca78bb1da17a5b84f9325ac5c8b316716e2a44497d2e23b4d72564a46da3233c4641da9fab253c4497d15638c9b89724e5149e8c717216e1b62f4c711927c44cd109d8db464a894511218e9b9892b638d9d0c74f4a786894f09f2de184559451724caf213e264b30d129e76a821da5382e2a08bd264a799e13231d5505b9823b52b15917a9884788c97a6b89894209917e19d5917a49c6b94527a554689522342e458c899b613a68868932172c68a5b2a16e544544d126e25c4c95f4ac6c48d0b896e2fcc312b12b36d3f05c55b2b4d093328253c2dd510db27e4f85ea628c86dcd11321c45488d17a2b4af9613424cca105b9a24cc478751721424f9561712c66d92b1426649899e16e36ca294f15633c9f98d49c224b09ae9485c8618a74ac5149928e0992f63a8952fc19c478c72d44acb093b1665483a8a32f42665f8c74fc344cb0bd1565445c92b2626085a8d12aa32c5e8c158c18e4fca88bf17a304678ea9381a876a4e5c4468a395210a304810cb12c4dca325228ed089387194644c5993f5ac3042aa4798e32c508b329e28d590a71c64c8478b513267859cbf18e6d8638c14ac9f08f2ea12c4cca0853a622968c92931c23c508ba48cd73852f)))
(br 107
(k 0 0 0x0)
(br 137
(br 103
(k 9 27 0x51ca198d2c617a9c87d13a4ac5da46544495290ea15c6189991a1b64088512913928e4fc23e6daf61b69d9995044ed5114228e5452b2ba17a1d4ca9612fa56492a4205697a9488d31c4849486b2042f4949865c82dd210c310a9c8b51328e850d290bd2e4428479b6574be87d2b23c82052118627c9f9891b617a92885282544ed11d24e2048f9462ba584938972ba4c8a08bd252a39910fa6d8870db31c4a49b0975444e89c91a11a264408ea17a4a8a10b92cc4a49f09d5c42e4618bd4ac36ced09947451a5e13228e36d3918e1b65b91d4042dc24a3692b04c88a0ea4d90a474638929421064b97216e4a831d2f27e47cbd8bf30c2dc4387d11e2a8bb0a11325984a85098e16719cab08750c2e55d27e25e9284197e25e478bb080a825986da3a10a254c32d42cc4ad395c42645454720424a558b310e26e2acb511e2fc4b89298e4f84fc991e40ab615252d22ec9989f09f5c4598970c21e44a91a0979424cc4f87913257c2853718649cc5a56518468950b74e52104f8c74bc958bb274e1)
(br 118
(k 8 25 0x24a1414fd2f23e5789b9c22b66092b0a912b13736ce1151344544c12420c22d2548d118228c469211ac4bd3f23e2a2a285054518238cbea4a28ea58a2854a8e4bc5552914652c71a4e1294dcaf9652aa574b892b27e5048e93b182564bb068a865aca28c124a4842c64fd2f31620d471464744bd5f2b652ca7ac20ad494469565b83c84c9a25a4338a306716e4a8bd2aa4745d8709662b45a88d1826586d91e184b4895384c8945302274518ad12513e3852117a2aa575651190ea2b4991963441e468aa225e23e9098211e6191d1375042b4909274a429e4691d1024b4a096926e32c2c8d11461824c9295c4bf)
(br 112
(k 9 24 0x60a6e242558bb4bd371fc5c8a318656ca59230ab4e44dd3b25213f2d54707527e5746b31a31a33e3f97b30657c5d85aa866d84795f5a427cbf94f09f5ad211210fe242ae98227e26e2d2369b64ecb889c95653c908c113f38d1f2dc48ca393b2de5f428d6130e21c58d291769284652f17b53caf8c13122f6928a7b1a4f44bd4725a484b484c95b27636ca78833169c94b11d4fd2b04f8bb0d636caf83aa5e24294897a7e28cb720223495a4e27e38c9b85d9a21fc38d2109908748cb90cb17a1d4b712f1322466898611e5989ca5211e1322d21e49093b24e21c5b8ea1ccb916a2ec4191d0b52541d49f08d2a4db1471862c265a025f850d7f0b713e242608b51422a4b488f8d64fc4ea8e1b64ec1fd471c69c89c8db28eaa859a560b321c2fea383496e4f955256624468598ba6584e54713932c54860ad68e8494b8989167464b4a8e574a78b4ad636c508811c656454ac208f59c50c9c93e196b78bf4a41964fd5d11e494ad85baaa59c95a4e0e35aca794613e13e182b8a4a1526892917555423468a721460da5b8812322746116a4741b49297323a9588c9396844946591d2b29981848f16e47426d3f1554ac5193b30c2dc4f85c91e16e5e8929524cc9c91d36d2f0ab23a36c51ccb404c7)
(k 8 21 0x13918691a6e2de1394dd1d47c2fd610548b9485290bd26c4849f9965e89f5f54b51d3f1595c49494f27638c2f501152344518a39966382dc1ad474756b17b4941fc5f53f18e4dc549591c648d2f11f0af0a931d1d2ac23a2522e48c97a97a5659c9388084c84ca025b9712c213f4e4bf09f2049984695217e2dd1d07f2722e28e9a2286b588088095a638a0a4e16e2bc1323a97e49c548a29a217e5d87f2be9482f49915a15d19c2c8bf15e2523a9724ac2657107d17e27d5105f972344b5129274584a911a16e8ea5e23e2f42e28ca5e15c4389727627c4e95105ca8e2c65c49925627d291522324a4692421292e4c712123423527494db))))
(k 9 26 0xb317a14e32c8715a0732f4439322025489f88517a5d8385210ad2f45985997654ced16b24a2d459a5626c2bc5e8ed2ac2425f87724c17e5e93e2824448094f1761dc385370954fc4bcb313e1025e92511d24a504550cb2fc444ad0e116a25e90aba0814844f84c97a2fca08bb1564945a8fe10167c8e8ba2424fc958b311e2ad7b12b176a296e2021662f297a222044785696e2222d93b1115042b4444993129c8a9965282204c48bf4a44bc9ca3226e9285692b10a204b911116a5584e52b136234c492522223c3b92117227451485384cf0ac83f8bb97a958af06954c938ab05e9325c9374444b8c727e2763b4568b5156554a09254844bc950b724a25c559521792649f94508897a9995129e5045a8889da2ac9f05496e448b889f09da42769514645744ec9f15623cc994f16a1429c9650cf2dcc491d2824948ca6224a5d84b8b512b2726788512b31c33cb917e2ec5e895a7e132498978bf12b23a3589710627c4a89593b2a61752111e60452c9da7e132888a59534944744452b2ac4844f86b2ecb7384152768e10ee1e4479772462644ac76a564e55525a4644bce132a5e45754f0a314263888a422724184c96a5049189512b4744ed3f11e5b8959561da384970b74942a4bb3051f))))))))
(br 144
(br 131
(br 128
(br 124
(k 8 30 0x828d2388af13926c1164e8bd2ac2664e92a0722a8388c232c5187511a6742e8a714f29c4394f12649c9d11a56c5e85ea662f63585d13614e3982f4c71864586a99e0e236825cc328c2dc5385d6240fe6aa960fe29cab0d51865785748b18636c2592b0e62bcc49450e216e4e88d15b49c9986aa961a817ac094b3122e96a0ab1c4a299d16e5f45a89d2ec4d4c69452ba9c94215657c3a98910e36c6785ea9e30c9c8a7124b0848c459760c21292ecd50d20c23a87312e19e9c8509122462ed5f30c2848709d2fc1864a48f09328cb509d234658f210e1ccaa8a111248c4b89314632c54ca79233662549589314632ca704396e1ccbf034a525e85e9361e66b85b92b1262fc4d88b1961c45f18e2bc24c5385ea469989188b1265582c2478424e4328792d4a9)
(k 9 31 0x13517a0e4bc9a10ba9892f4658712fa5146a8b72c2ac87982f4f313a08b2d63cc69354296a992a4cc354a707228c3cc8956428e6a91f5a4354798ab27e0a42ca92608918d50b246854cc131c05b9aa2ac5187128e30ca117a1aa79961564569692926d89a84e85797aac9a2292308b509503ccc118eac8cb15a2fc5d85134236cd51a26a4305691122345a9491e44dc3ca7218923429d4518e4dcd08a9aba184228af2fa2ba29d770694cc688b50bd24ca91350896246a9a116a67854c23c8f9861fc9f8619aa6d8458b5942798cb0659e6688af87317632c6ba460e25787997e0db2845b8aa912a78689272722b46a8a14cc27a36caa94525a2aca1272344c704918e1165099e0892b4519231e61744394f0a129c3688b1962fc468f216e17729c610db2fc6583908a53c63847073344224bd1562bc999521865aa521b62544d8c715a2841a22b45fa5231cbd05b92329e36c3f1a2b58948f318e53831d4f2521cd5f0b72bc304c3189252678578d1182558678284c753c5b8cb1762fc578ab1292f4ca85913630c3686092a5aca49aa0a14a42a4bd2d51d08f23c692a4bd0e625c4a94518e1165f8cb14e2bc518b70bb234288750ba58429c4695a04915a36986154112568578a221c2c8468922fc639610ea4e8568a91e45ac3c95f07226c558a715a5e49c8619121163497f15228e54c9c95f16e21cbd0fe2fc9f853a9e6081ac499520fa6d85494e1745b8751861fc368548f22bc4683a95a0d2308551142a4a18c32b22aa94a3a0619562dcb08c7304224bd28a1f4469290c20921c4a90c1144d105d97a36cae88b33c2465d8ab35505))
(br 103
(br 124
(k 9 31 0x3689988b23c49823c7930cc292d15e5083b0ca15e638284a58f26a8810e609e49c468790a16041c54b06d15422c811c24e43985095e1726a8c71864d85e97e27a2bcb711d0d65580425e8e11aa4442e8ab26c5b9391022485094e09317e29c790a12f42a88925418d1166a9352521f68e92d2ea5085d9125043981c4751aa1764586d91e26cb69412ea29c3997211a1425b8c318e4bc8e8508ea4cc5f8af0e6505790b93843cc8107523a4443c88d544610ae9864941d92d15e2dc5f8a72f214e2dc5785097a4b4329250762fc6112a2ac70881282544a311d36c458f32844988f28266c968732ba52cc1894b42072a387da6636aa89670a111e2c850a562525d8a2979384578ab03caa24a8798872e4254250a71342f44a9121464b4c28bf1c2175252d41454ac355472841c415ea58ab17264d2b59c3552705c8ea17e51a861267d83c8b91123ec5a97910e59cbb0871162e43b87f1c22fc4096e17652ca985b8db50c7d8892662fc5187923c50c730890b70dc16d5d17e0650dcb526667c0f43103ba96224af1510610dc8f08107c4945a933322938ad82596a644bdb262ba2fc7f18118123c6a8b715e3984397b2864cc3c8fb1261ccbb3cc9d)
(br 112
(k 8 28 0x6d88d116544299692924a43491105391e2bca38f26249283d28a224368ab0832d44449d03096e2ac2dc9d0b92d52b0891dc13a8886911e4089594124e51c998c309d184c9859141186c09252ea1cc2dd391241024192f1865642244b0b22e8c69492a21d44489d2542d51d0b3a925e411c418af23e5c8591272948e9aa0750e620c8eb3e66c23cbf0832d42e4930731dc4681849d11e2ac9b95308a2349a9290e6408c580e16a1263689d09b25587040a525182d4730dc1b651a4e12a6a8a48bf0452d44a8fe12a2d5390892bcad)
(k 9 25 0x478299aa6a8ea3c87707528e4792511a12c204ad26c3ec52c8f29c49c3d06d15a3f85746d25247c938fb2f45747d94a22223c9791d14a49c2998e1aa29493036a862344785923e24c2f4a50ea3884589b11e3ec3b8569de4ccbb08b2dc4749395615a578234778bf15b14a829161e63a8469064bca38210bf23c50c8f88f9f658c9481ba8e6d83c98e0a71a4ad0468e66182fc6d8e20ee778cc91e2b4579764e831ca51021dc8885d9260fc478479161022991d2d450c5b923186164b39530920ea478af27211e4e4498bb08a30ca523e16d2fa8295a4b4a8830c9310e22c3f8bb0a61249c9614d411e4587717a1b43f969176176568af3542dc6a8a747431c710b711e4b49591d1060732941fcad50c36c5915b31c36d1f0ef2ec11e529161e64bcb508325e4e856856a961dc4786d1164acd504997a578fb504282c285289cace524a08f32fab688b2a2282d89952c22728e85e8a623a614b709d4d40feb193931a26cbf0568d21c44786d2ec1a41088b15e4d52d08b17a6aa52308222c4888a664dd5d27a5144bd3530254c1e49e84f1762d4bd03f8d2948ac81b9762943c8af15a6182ec7d9815651d093022a525e87512a4941e51d26a18e5288eb0a23a5745e84928a2b4928d22ad3909d1250fe5d91a28a9382d479079039154618d25449e88717528c4ac949472a630c8112963444888ab21d4578950a31e62053508117230c5b89515e368ac91d1274a48d13d2ea5749a9592941274f45715a474468690ea47c2d53304f1766197aa184a44f1762524ea5a12f4ac9483c9e60bd22d4b23a2b4929aa14a15429e2529a8aa5e82a9de2541e85f4552f26385c96a16aca831ab085715aa18da23c4e4251292744441a579272ae89c9472222f2ae9815d43bc4a8bb2ba28ca1aa22524486aa4a08b4a52d184a1)))
(br 93
(br 124
(k 9 30 0x4e416a4b436942235290ca514928a51561e656d252848987514a53c4a8bf10e24ca19230a24a45593a14a584a185112a4e53d12514a2ac211b10454f4469250a156c4a855a3a48c28abd8750c25844489324653ca086510ea38478ab2f4274a51294e47109d156888388db12528a252494ae92d2823ec4b923126ce91e2868887f08756c538af14f2460c4508970d230c6d94a25a5584e96a5c8c48224b7246a198514e27a929112722d42745117e9385c8970559122544b83f94a38aa20930ee35c928c30ea2f44fd471122bc186a18fb2224949391e564be942294a886517417a18c559392246d86d8b9274228558ea15e538558d225413a3894a6142945397e14e21c46875272288368ba24814a45a8623cd51291472d4cb11108f252a397727a5649a92325a5fc5c8af1f629c2984929e2ac5dca391225a4a87989d2949c8918950ba5a8cb1aa998c788703529c9597f1de44c5ac779e62fc1614a46aad659c9c9552b260caf90528e9f89496a2bc5144791317a29493a4a35c53c9593d3ec0ee4986317227429e479aa20c358a54cc1f69f89287127229caa96705e5747d88909e274b71ae53c2bd231de2fd5b14f2b64cc919565487983184448f12e6b4919352745382595e6188d099926548478af1e65e8478bd19427412a4e850aba478ea1b630cad89711a2f45787f21c24c514c31b62e829847a8a49c5e96a11a23c7d84797a2482bc9d0d22526b87f2942f456ca532c4cc254619a317a5783691e414af8db28a5744584790e2fc51d4f15b1916752535479)
(br 104
(k 8 19 0x1521e4288a116a20a468a08951292348e8bf14e15647c730bf21c2eeaf894a7e49cbf91f0be5b9e620a5043887916a124608a08ba44882839a522e45aaa212324c0f9270be23c2acef0754fc9d0f32a247cb08492464d45b9052224a423c5d36c1b42bc890c2156608b51425e81d52923c2787711621c5b8493cc1d4929112844a93907513a6091d0b9414234bd08f17b3bc1f89511a1b464c532ac2dc23c952bc1e44b4ab1741232752904b2ac5b9451c4c3)
(br 96
(k 7 19 0x20a0b5a0a559371263485e8c78bd414279492fa2fd410f321c3cd230a797a8e85597227e4dc22cab23a4e43c8b944464cef0f323a4a847911050d051dea891620a9993d1112f42f55f08e1168f84e875254254d9a8e13d67d2323a61851c9f93a4cc478f351c4d9910e64749185d12649c2fd5b2541d4bd0c49529e85f89b12630c3f89714e1f48896308b3cccc9335e45e51f09d5442a4790752e4d5)
(k 9 26 0xb5a0a11e898fb25612950c17e43a8e4dc4d8bd3cc828d2254bf8ef2264ac8f93708f2f4a294f58c2dc7994a18914e9488d48c16e7997d2c24dcc18632d621c918ef17ead853d2923e2d4928fb2b612923c5f97d2b2798a517ad687d85ea4a5785e8db1292dc1ccad1e61165fa3a29e26a6da7a12928e799774cc2dc7988291e4f44f4bd26a1de8e8ae27a2349c92511e5845844793a51482a7e08f0ee21c9596b13649cbf85f22cad8a788f29c116479e6105494af0929e68f83682f92620d33143474d508f1372f4c287d12630a2292d14a4d42f456c124568711a41e4a52be2f46b9392465f4579864f5290949b6a28349272ac1e422c6189317a3ed294745e48e96a1b62f44a48f1122bca90b212c3987d0c64d4db2b61e41b43189726a7794524e2ac6b8af08f0e44487715216e9189527430c9f834a225dc9a97f0d72944a49315617aaf95b07147430cfb0ab4cc0c34a48f16e1fc9a98924e2ac5e8bbafe798c7a462b89f8569de47c3f8aa91e16e30d290c326c12a6195e26aa28a508f25248c3f86129e4d48e97a1563e91a509411250478da1948b0ea186468ad1391164985688d0ee8e85684448f15e2849a9412b6234f30822fc4b8a70c6474ef08f1aa25d5f0fe0b226c578fb1422a4530c31aa5586a8a91de1aa6186a8da3883c8bf266918b504387f22c828a913a2ac5a86a8e25283559d082986354afa5218c5f88724e2a45fc8d0c35149e9b314a11e5583888f1fc2b4b50d99865085094e111282a19250ee4ac5a9270fe29d1f11f0ad50c948a111e2d55136cb9))))
(br 143
(br 121
(k 9 28 0x3086896a2543b95d0b754c1cd590f22e41dca931614651cbd96316e4cca98519164784998212631ead89515254cbf047af6558c30ad97e6a86a8a92bc2a42a4ab1422e42e52f1aa30c9724e124b728e254309511452d49e8af17e1e4102549720d252839a5e24e6d95d0a54e45ec4a49a93d54c5793914ac08bb98924c2fc97049172468968c11724e46898615223c7d0e11729986d8c1354234508c1116254ab29c51c4acb72be564bd84acb96dc564408976042845b95212e2a453ab60e62dca39b61866b82b8fe172578618812b264cbd12718228ec08a92ac0da938790fe28c61959061604548bd15ea99390b917a30424ca91ae54c51d3f24e1ae258ab14315262c971431fc1ccdb15e2680b52914a5a9121b317e39a608db0ee168558b95fc22268b322bc2e46105c8ea1458112a1252dc67cb92a429494b0a0e62545f9020892dc2dcad1822ac57839972614a11291725a8508c135407c56959302644998d70c1224418930b70fc49cb925e112618409590ee2e45f14a2340e66d91e1fc11a30c8b1022e43b92e172688b515e1e44a8d53849d)
(k 9 25 0x5c82b4b912a6a83a8569566085588b2744a4539521292acd10a9147156555052945a8c48c116a2fc4187518e23c0932b54b0ea11ec982b4692041a4830ad49cc0aa628e605770ad11425c999410fa494d512b4bce118b156354979471822fc479770ea2b8a395101095a708708b220a605770b90ea979632aa1c25285710631c5a91218217a296a39262253911109d384d712906b2049a95512e2544ad0512b49c54d6915a2f41aa5c8c21724487d92b2a4444d72721110da9494517257ca9951344614548d50b2564a98d108b2e42ee4599320a2b44a91228624d9f04baa2978448349f65449e95917515c6a8b917e408a3a72708254e11022f43889c942344448a92d4b71531755b2aa1e4ac8aaac623d81256708568478e6af888b922aa54c3592d1f62949ab6e2824d4c125e2f461caa98d11235cb1959286256cfa0a2d299835d050475545694757460ca11791726a8a19353064bc7d93325c57ca99562229c98611612727e52cca95d5545153527a1fc5598d25e54553272296a086755530c24c9c98d25a5d49f96d33e4f49489d15d204b49510fe564b907534464ca595f1295ccae93f27230ccfa8e29e4e4ae88896a5045144e52934457457d391aa4bc54a8ea189c8ac92927249cb713930c2f58b11126a6389c92d2e4fb0c71aa1e4558a91f42d4204969591aa545410948922dca70fa16e5483a92605e5e829c9cb0e2dca994730c1ccd14acdb))
(br 148
(br 83
(k 8 22 0x16a4e4658a31a225c528c711a2745f85f8f22e42847d95216e3cc399061e64e45a91e1d42845484744193f6cc1d96e4443a85115623c2ea4e11e49ca38513024743a8a51722a4d501a8e16cc6a88f0ba7348887511a294558c318e3bcc58b92b4354a384391e3cc3544b13632caf05b92727231ca11810a14e46596a19649c9d1393445789c8ea106468274692b42bc5a8ad16e234a91ac4b436c61d5323c578bf13f30c2b55525e1420b641ab62d44b854cb69b679850a660b703524cafaaa6052b07525a18e3552b12c3cccb04b843a4e604a11a20ec2886d25a1e47088111a2a4584b51962b51d0ad1c24d83cc6d88f2d43164095a1f26184791a15a528529a225e4cccb0969022e85a89d0f28886387991e4b4a11ac4d49782b56d1275549e91e2a2524a312f32c2aa5b92f1240a2798be1525787f0cb6142b52d16115a2e84e53525a31ca115312f6c5113ec61)
(br 78
(k 8 27 0x4ac2dd67022cc32dcc79412be31c6b89b2663444bcab1064b822245b263e46395f1b65c85b8d753c1c26899628c25c4086d9aa31cad07311e778b396a14212e11e7c8a127a2049690519636d3f08f084611561aed98a792315636d5f5840c27c892172a08d506b942204ad0d505f08923cad38428e478a318e1cc4194f15a77870a22c082d4a112e2e43ed331de354458d11fc204248b920a36c1b33e423ac21094728225c5688d0d203a95a4bc7c88d28e5c86b1ae389331aa444aa8d11965f81f256c7098653c5cb0215aa08cb1f6444444d116a5785684d8fb3cc1cd2f08f07e3bc4715e16ea782c91a15e65879a6618110e55465ad62b8ab0fb31c5f8d10ad14a2346b8c726a4cc309c21966a95215a16a3cd892c226c2bc54942312659330db31c22c8d0f34446a85b8ea3bc5f8b09972c656cb908d0426885f8a520d27)
(k 9 29 0x14231a3c92e1862943cc8b0ea23cb90552041548d0fb14230cad0b94b49194506195a3684fcfb2f42fc2564b94f2be48c47b26b584b88b29eb185683d0da29496945102a08478ad1965a83f16e508d51060bc278568be48ca787d91e17a4d850946142778cb17e02906d204ad384558af0c3070a8e58ca7a7e1fc5798d1565144b8fb0af4acb90a78c24d49698915a4ac7095927a5285b4969230da568f91ae2aca298914aa08184f313f4745594525651c5e8569c25a85e8b50b91e51160412b2e44d8ad604528a12aa12e28c978af30c968b51569984788d0972945e8b534415e30c7917a10e458529ae2ac3483c99615e3a8b718e1867787d91a0d21e85a8db26623c7085297e2bc638cb0db0b52fc4bcc30652f436cb918e3c82a91611e2dc8d16130e53c4793f302504bc90526a5b4708bf0f4284619de3082d4a525e554de9233123bc9a8c315e2acd108e8ef16e284658fb16a308db11e2acad0e10bd3e5454e425e2ac8f0b208f4e4b713332c184970b39a23882dc612b4344af13316e11ec3879a5e18c3cd3f2561cc2c86cca12b42bc27ace16e2f8cb3ec1f65e85f15623c0dcb718e6b8369aa1463546585f15a2ac6b92322c164418ad15e20a999de548604b90970712a4bd0d20b91c48d0525e45081b4bd1742e4969555042aa388c215299825db133a284c303d2a24cc2e8c30c24aca095529405e8c24b88d102708c30db1cc35c7908d2a41847f0e115257823cb93bc2a4cb18e2ac23c8b2b4142368b91524b4d10ad18653c3f8f915e2841442d17a344b50b516d1849b84daaa16a6884d0d15142895912f2a49a85a88f04b30c998fb27e53c5b5371554f4554b71de4d4269f21f21546895e28a26d054e489)))
(br 153
(k 9 24 0x1560a916a4088d0cb2bc5c87715679877a561e61f4a30609e6234518cb1de4fc578c71ac17c57479a5e60428cbf15e618578708549aa799060d61e6548ab2b43325594b15a2a46a91e2a62e4fb1411553e49a851102344888569c232c2e49a8bd13f384579521722f49707112e23cc30af1f215b2e465952304619511366a832c6112e6b84197725a2d4548cb20a14f11e3558154cc70d12ac631aa224a986a9c21aa828bd09b0fe20c8f0ad30c23c5903712ca78799f61f64b8568f332c3ccab0bd1561fc528a791e6b8bf92f31c3bd2b5741c45688111e1742546d0af3543ccfb18218e51c9709715a3584b9563a85f9231ae2ac26d2f1f225c1d412cd512e2ac6b95e1ae54cc70ee2a6958b08d53cc4bd4f52c59cb08b5075186688b08be3e42d49798e3664d4aa87511ea9850c9b28453d3d1de9c9260fb0af18e7092623425cab0ae0212bc55a5612f2ad27093282304d70930a525c7c8a711a0ee9389795612a3f84a91e14a778549aa126354bf3cc126798e11021ae3cc5f0b515c3b84a8fe1826a8f907f0ab4bcc70fb23c24c3b96753c354ef0cb2fd4b08f13f1c2354db84a91e1a4610e125c17cd702d9a25f8ab070897156304448ad1720ac1e9595752f30c9d)
(k 9 31 0x4d4c18c118e254c485110255444822c8718613524cc715e254e10e12ac22c4a8810fe2bc5f88d2dc172889351e6554559b631216e6096124a2acd708d186508609aa0f34942e54125a1441286b12a1164082e5412d63bcae9121e4508d50b70bf3cca30a50b91848307553c5744fc6b14624c66d432462baa38db30c49cb592316b384778c34ac1fc54c8f3ec4ac5c87924e25c5f8c32bc30c4594f0fe59c6b956186639f210e3845592b1821f65b88b2465487c8a293516a304a794b15f44483135384c687ca460ea30d390f92729b8a29530a13542245115295860857cf906b384b724630c6a8fb4744742852b2ac5145f9551273049588908f24c554d508f284284b90f94b4f314b0831e6aa90e1543484b0ea05486a49579384b7155344a48358f216ac583cc5a8d62a4cb1122541025b8f30ea2947d05e4b5112c08ba1e65782dc6130c102124528b71864dc889692923595a20a62c9b83e88b03f0fe3589338433e7998b2464fc828ae15d13d1123a25e4a8c33040fa3283e8c21e6bc93f15e9c89785a83d1fc449561522922a4c13545c85b87c9231126d91d14a24c3587911612a274448ef1e6548d10f32d48885ca721aa5585d0ab0a9354c104aaba618af28406e1e49ea961f24188b0db48c16e6742e58f36c9788b3cc4447c96a2a6a78418b62541d4c106130c30cab0c32bc8f0a9044875204b198222c4a8d11f236c1744bcf330c558b911e53c9751ca7)))))))
(br 137
(br 119
(k 9 29 0x1562d42529c89d14ab387712e27661c1766185a93e21c578ab0fa4e4548a551c5184fa6a92881067a72918284ed16a30c3b95a13e7c89b2d61f4328ab10e294678bf51ca193512e48c93893a5265c5a88136c27251a821564ec23cc309d33cc485d2822546d88126a2b491a3225a15a555232563e44e4db2e44e4d10a08a324e1f45498928613a3a88109f48c51ca196730c3c9da28e9d8449c62e463939304146a1a3a18e2744685087a0fa2c9292ce19e4f84e97218e5681744f9868f8678ea1865d84592e19e48c5691f2824a52709494247c21cb936c7187c8970e323cb38a894749c5685da525049e9da07124e5a4bc91f3b45096718e4e4234b91b62d42e9a20ee51c47cc717260a2205798633c304ab1362043048317e29448c9d51c27460aaa3269589ca3a1cc304a90284af18219e5ca8e1da95867a3a2a42d62e4ab19e2fc519c6272b3b0e27233c8f9632f667c3b93e152568548ed0ed27c7c93325233c304bf15a2bc0fc4791f1465c8db49c11c0f228cc314a21ca094f0e616c5999e2ac8f8508fe26a608a931cd5)
(br 103
(br 106
(k 7 24 0x12726cad93f17e2562cced1722960f448ca332615a2e53930c3b430ca140451ca193f0b94e493941384146158a11845d4808ed53c398a799113e184294e10e64e49aa4a47c106a39671464dc9f88d30c4086d2962cc398929c214aa08ed2020f25c87621c17d334ec0ee5089b09b4dcb385094623c4e5410e649c13a7c8a513e28d2505194276857a561862b50108f3844fcb314147c5b0b307909d3b4ae87724a504f91722dcbb03b93a234ab)
(k 9 31 0x4797260431c8fa8252c938bb28e5acae9230613b45989506d40436d190a598e6183b52928c0b92b48e8c2564948fb0f2708ae8bb0e64f82f46d89f12a294ed0ed2b47d87328246480b122c22e4518a79f627cf904f8c72847d9832322e4284db1c299823a52cc70e25b9410e62241a4ad17227cb50c313d16d266948a307f48cae84a91e2b29a8252e20d2808ab284234db137186146ae9f211d16a27c4395912a15a47a9e4f48f87327e7d91908e8751f64a9352b226c5588d186708ba83d11e48c2b873156464518b5294294569352b2474a287117aa080a5252a091e3087510e2ac468938f2564509729c8a08731062cc4f8790c72e4388f91464e83b4a1041a8231c718b911e2757d1da114d98bd17e5846184710e0892848315e2b29589b51c06b51ca114723cb5030a8e2e85da6a7c8a389b4e42867c9350a22fc968ea13915f3e5470f93b53b09d06d2849f05c89d1da1d49a92b1067c85d4645447695a1da25c9aa3e1f25181b4b90b92b47189e9f22d4e14942dc30c8c95a5c41da234ad1865085a9f20e64f9020ac8da5084f8c323c328752821432849395a1724e4949411565a849c4385b12e508650ea0f44094a0bb30c490389722ac638750711b51d0928d24e8618ae95a0d25a8b923a708544b68478f213e9483695a1d459894afa4f49a94261428850a3a2e84e89c9292d4494b92dc30c30c9498e2dc368a19b6274c28b317e504408c224e2b25094611e13923ca10c72f47193704a164578ab3621442d48113728c23cb330a11e2ec5e8712fc51c388d22ba4e44e8590e20c44b9272f61ccb703893a23cb93e511))
(br 99
(k 8 23 0x27226a444166309c227c51c889820e69d8504db2b4284d50a38fe558a347c52a229493d2663f93f2c24944793b19649c958ad3125a870ad611a384a90d50a93844f82e4c309f3851f0e149c388a50d54940a64f95628c304cb04fa223544a52b2dc4444f8b213e4a46095a0a94a42a42a52908e6a8b9282444709b64e8618948a947c609110891a253c608689c24e8a30aaa72b596111132c958a18a39b632d3327a266184548e12326aa6e2520c227a9289291630c358b5222a385d13728c9c89c8b52dc51d3f196554f923a1421aa2963c98622c2845693a15e2cc871461424a89a95612936cbe96b15e2545b97a1aa2f44e8fa32cb087c89d0e221c568b72a432c5687d12a5642888f13e1e4388ab2d4688574d52721ac448a924e60a022725ac7c81ac9c96e59caa90117e53c9485b09f32c2e5110e14cc8e8a105093e3848b0b73042fc4f89d15e3e85ba7624a56a8e11124a5b88b47ce3)
(br 95
(k 9 27 0x51c274274db47c1526d8c10b626c5194319616e6a93b0b72b4ed07f11f5154f0db4cc36d3916e4f89722256cc59553360ac6087d11e13e6588711f2b43a85b38c38c65a3a1f2152354a19da1aaa593917247c2d8659c65ecad89b6dc4fc1450f95848f2aa3448882b1962b45aa7e23e9c86d8ee196384d398b2aa444b89692b64ec6d8d11164394351c1fc4394a5d8768af97638cba9391665b4a794348c2d47685b9aa47461a022f64e44f8c32c625d2906da3e58451c9d1f24744fc5b8ad2027686d9012c23b86da521aaa785d4b738d872d60f91431824d4aa87d1962b452a8e13e9493323e3c83a89f1965545691f252184811472a450c889b61b6444d10d50c127ce106891a13a5293323e28c4084d8a323e3a9720c21d46a97a24a4446a8949453b48f96e0592aa4cca08d508b52c6327e71a4e0f927444464c9f28e7693908f15a5d8159c64041da48c9f3042744793317a2b48f8529022e43e8e10532ecd50c30d1232708919723267c96b27a4a4718a195252c80a761aa4e49194609193a458db27e5ec8884313f2228f92711d52c185390fe38cb70ad1822045e89f0d14a49e93327238caa870952354184f932d37)
(br 91
(k 9 30 0x28227ea28605432be58cc7a5228a3b525182252b382726db2669ccf9672fe5d4a58a5a4a4fc3b8c151c624ab0ba9c27185549aa522d47695d282172719391a21c66089eac64fd1107d152384a29991da1469c8db15e404508c31390cc2ad290ab67c28cb93541f25547091915a6a8184bb2d21769a86a93a5142ece325628e5a85495a545250cb1f288854a3e24a5c88fa8627a11630a7228e30a5d91f27a544408d11724e47517d1c6554958bb2321daa08275472867c8b93324e48918306593ea38b92aa0d53b5352725856b04f94351cad9391c658459cbb23e4452904b8892fa184459762ccaa84695a1dc1dc9d1022fa9585d92920c60cafa3e13a5c85c8ea142274d51291762524e8572321d49f36c21c948b533657c9587d26a256768d10b532d010db18252c558ad1292ec659111c65d49c89ca0291a4e4742d6658948ae97638c709191726a84aca113e11e609992821529487315a11e3e8cb232344708f93b43e4890cb1da38c7f2a22ea0d2b091d11a2b4308a125236c7c8b51a22a5010f91ac2ecfb23e4a59f37e504b88e112e5fc554db15f47cd595906b58c2bd8729649c60cd5ad62523848fb3223e5c8a0a3213e7c91d15f4fc3e4ae8c332e5048e96b1969187695d15ea882fe4593b19647827c5364c5fc6d97621c358b195e47cb3a8e2be23a5d865a4651ca58fea1850caa9f23549f87d23e2e4184c328a1f2a08d10f938430ca0a4623eba8c118f475391591f65d45a8612720ea708d123a2ea2ea349da37e555511394f447c9e9392565c850ced3e41f4e344537)
(k 8 26 0x1aa1564787d1a22249a96b20216b23ced0558d52521aa15ecd83b88f2ad4732e0ab62d371f64fa3e1da91849d8327d4739615c5c9870d652c7d89b3465ecb58b327e48d4304ccab47c5c98723a5685685695e35450cb909f23c1dd010d51fc5986a90e6d8da9474ec2acaf813a3e0e14e4888ab24e4d47c9232d64f87f59c0e11471764ec88a4a8f9011c64a43893e5847c96b06d23c3191d10e36c970d512e3849c89fa2259ccf8ab0af2229994b13961c5c9861da1dc4586a95e2727c92312353c8e8e113930c3f89728c224cb))))))
(br 125
(br 136
(k 9 26 0x5b8e32dcaaa965ec9f9331b733d2f0ee056a5ead89d25c4bd3b13b25e2dc4fa4a1da27ea99ae1394bc35d554a423aa5894aaa5b4a096332657c9d953302bb89c8409c23cc4687d5249e8ad23a979b713e1514bce11da35c35d5f11625e7c9530cf5742bd3327a1f27186bb024e5430ed1c6177555290d714e2dcc095e2ea5ccb693b2c657ca096905ca5ebe8ed12f4e438cf9316cb867a664f52b0ac85b9f24e4578c99554a427ca709c96e3a871953166554708a7174a48949ae2ba64cad0ad4cd2f12f32c272678bd0ee54c4e8b712f1cd5f0cb60421d4b59c4f47c86ba666385b4aaa524f4999a225e38c5e8c31e64ccc112f0b70fa0a12dced1824ec568769863cd4b03096e9c88f0ad57c52c608cb1e627cb186132625c5694e4fc3b4d70f90fa56435d4318239876b0a1f215e5e8b530a204688c113a2e46db6e1b63e45c84f9c6274c70b7252c08568bd10227263a661352849498d2b227c285930a1614634a50975d42bdb71752d41e5810e65245d44e58d12e0da188b52e4286569c224a3cc9d0ad1022899e1a23053d4dc12e1749c93d4dc998a718238430cd708d2bc5ecaa93d25252465b1a1164e8f90e638c21cb9166344ae97613e19e30cc71764bc6d8478c129c61c468bd0ee7985a9535dc5685e8a22a6499670c29422b29496e1f427e5087d282204a89550bb13e1429cab29b8bf8cf20a4a4c9811ecc93e798479b60da388a30a12dc2847d0508f2574a5861146124638af16e5e89b95a16e49ad213e33c388511022d49493a0f21425785098e2ea574bd0c72343b4a5049a524e9a21da33c5695517613e5b88d0c1274e305b96a23c3a8af1a216a3b8a50b71824e9371591644dd3912925c274e303b91e174ac91a2f412629c9f94b2a24dc28a5212924c592b4e10930ac92e5746d1421265385b8ea14e5d870a6e2b4518cda722ba30c578a52d4554c72e51f)
(k 9 27 0xa18ad14e4945fc79a6617221c53abe23cb08a31962a417a7c87993a1e44946d13e1f42aa514cf96e26ca90a90cb19e59cf91cc3a65b9da1da1525b9c213e21c708ae1392dc2a4ed17230c928cb1e6ae8674f92da29cb394907ca525795d1c24b8a29614fc56895326384b396e4e44f8b314e10e548ed0fa4fc658f356c0e33e57f2525c43094b2aa254a491d15aa88708b717a6b80f83915299a5e09496e23d2f1c656ca885f13e58c998f927e9d86789d1da2dc9298e256584769333442867692b3042b4bb05b8f34a453cf90f22522dca514f5443e55b0f334450c8109c96e3e4a88f317a3443a87d4bc2dd3b12f1e66b8c10b73842be58caa86928a5b5291293ccdb12931c53c6542552f27453cad8290ba32c5ea522046b84ac4331ced49c1522dc5988f36a544679b10a927c24933059c975144797326657c678b966c24c570ea1445c5530a91f52f0a762c5d84fc5ba8a6dc9d8af13354c478430cf316c3862d934a42dc61d453442dd97145174f30b725e7182a45d4d13cc408a319e3b817aa28b915e2559b1662b44b8a71c21e6548a330a1f5270a931d1f))
(br 119
(br 130
(k 9 29 0x1332944384988b0d210e618a71e41848f12914e51830aea5546128a584228592862ea4591d13b28a28c9486aa5e4cc8eb1a1c48104991d294718bb19e30c229391aa1c43d08d146ac8b08720184f30d54bc1eb1a53c24e9495a15a3884a28c5848111a3a8538a51462b44b8250c408450c528711845d83107aae846899a5e30c438a50725d49d0ad12f1864e8921852b41291d2fe3ccd08bb2721023cc93aeaa085f2b48b2ce53c932ba5144e89997e2541c449cbb3b436c870f32942e4a316638c252538610ee22cae89513a6a85c9561472b42bcf327c36c4389f1c62bc5f8a31f429c4bced1c62745698e5481270eeb68c224c2b8652d24d4ac94511a574618388f22a4504492721d4b90ba44894891ac24bc4f84905caea549891762ac23cc70ba504d10578cf1e42b8999b607929c690812fca08688a72343e84993a3b44381d47930c3cc4a91217263829d392cc5591d1ae27c550689e61525d8d519e584618da24e5f49784398e2cc2e8710ea224568d528233c619512c29289584952b27416622cd527c4484b1332944bd551432a42a51d0bf18e9c8949ae13a5d899857a8e1729387f0b92244ac8b0da1e4a8829939266174bb0cf25455894986172a085d8ab4944a4bf0a394e919e67c823c6d8932ba1241cd1f14a2acad86188d1c430cad1461866a86a9c614e978a39a25c94124a1f47695103d1844f86d44413f5151f10259c9c85492b222a394f11f2329d88f11f31c2ad2f0bb5f42ed6113b49425ea3a9624ea18b390e156918af8be8ab48c50cf312330c9f93b0ea14527e799252868f827d454bc2b4c70bfa8a3c85593b2be4aca5931204b09da13a2e44949c89717e2a4a71da51c40a6624e18b47cab25e1869996112a3b55106851929c21c6914650c599410a74cc47849075254116798fe232cc88f8b20d26198907f5a41d4799721529c879354c1)
(br 68
(k 5 13 0x3ccf32944a9672ba5042e8c726a4bc918519520e25c8b5)
(br 136
(k 9 24 0x8f9431c62c88e8c23541daa58618e62cc23cbb1e430c9d11f28c57459af611f30c4dcbb3cc2a2275592d428e678ed2564dd230a3ab2326618ac96a2b42cc971c6978678ed09b976b48c71c62ad2705d94e2746385d83693e2746a94b18e458730732966188fa7e5ec31c53a5e18691a5218629c52cae87984ea5e28cc34ac48d270c351c0a530c939790aa4587a1aa0e6538ea1aa11e6788d28e47ca18931c656826ccf5041b453a3a14e23e50cc308b49cbb04596748cbd94712330c48d371274bc48d415ac0e2798bb14e23c47cad11d28cb52e414e6191d19e2cc3a8679b64dc1724a4d513e2bc30c5d15a0ad2e4a71e433c5f8c33cc15ac68509865d81e4d538c4746aa7a1554a4710a71c63e86796a504558ed4e4a1a6e13eb494b2824fc4793b0a1a6e6188125e48c2ac27597176114a082d0fa52c274c30c360c5aa9218b2ad7912714b4dd470a58833b4c70bf13a50d3d063a8e4fc9a93b24625c939851493cc9e8bf29c4f46383a95a9c8538f30692ecb908138c4ac18850d2b1cc2e843af24dc9e89595948c48d2723e12b3b49f09d1dab4830c812e414e5089f18614e1c93d1da9c9aa6084e88f17e05314a4682745330c5f9e60a52e45d91f1d436c618922fa4a49f0a52bc5749e89494a1dc5387d0f25245105298629c6d94614a0e25d8af2c24a4479da11a9c84bc8f13e2bc3f95b0923b4a10369762e813ecc8874dcc10a711a274c70531724f4a49290c15e49196708d23c5185d06d13a5083894a4e4ab09e8f25a9a212b33c5a8958519422ba6a9da1662d48f28229c29d5509d12b28449d834942749c89f0f24ac29cbf2341aa494959da28c558a116a17451c8f2944aca39e61ae20495a7a0564ac25ccf0a749c9784594638c6a9720f22e4718b528e14c598a71ae1e6479552ecf9)
(k 7 22 0x13a2cc204f32e21cc9b9850d25743c96a17e928c35844ad450a515e388ab0832561c4619da25e638b0a460e2584c587f133274b195b12f28c5997225e718a3861867972798951562bc59c791525c4638b31064acd50f309313e4ec418a512a1fc9a95b27e38ca292b51cbb))))
(br 113
(k 8 24 0x2749d2e43c8a129c4a89393727e458870a720a4785c9121372fc939f216b22c988e219e4dd4312712a21c4e9962662fd410a711e6087c93e0da15a254611122ec608af2dc574458bb26663c4092713e2bca788927e3e84e8ad1f23046a85713624c5593f13e4ac8e8a10ad142678893b45a8958b71473e44f8bb0bd4e4938c14642ec1ccbc95b0b24a44bd331263b44d8bb11621c3ba0a2569b92718254814e939aa1aa5f87912710e7c87c93e1425785591224e2727c9524142846a8a733c2a4cb40415d2dc3b8bf15e23cc0897a963084e9da1f49288b09d2ac12c568930ee2fc459522ec2dc958a311e3545d88b17a4f85d8408fa3b44f88b0d52aa708aa9412b413e50a721da4686789f17e49c5b8ed1562bca08e12f42f5250932e4564b485520a94a222d51f)
(br 128
(br 143
(k 8 28 0x1752e20dac48592f267d531a74dc4f92d27e61cbc96d2624e4aa8aaa6a24c4e48d2a43b4750975644d5991aa142564578bf1e44e44695351454d051631862725142a5693b4ac8d54a41532a4ed2b25a85655317e4ed33071028892152a29593b4498750a92f4124cf0c313a2a4ad0559862e8a29354e41cc4b8a929c54d330bd0d22dcbb12913e5782f4572d4891530ed30c2b2a99391052a69a93727c414950458bb0d69b97a09ac485649f0f22747684b0d251c3e84f97e6a85149f24c1764f8bd16e5598226a0ea3c83a9122a42292d2aa4144984ea8a2b294860976252468608ba2d4224478b52f4d1)
(k 9 27 0x1232fc9f1961f4ae86b0fe28c498751561525a8d50769ae5e835d3328a2ac828ed3041b625c568cb16a548bd18411e5a96e0a94cca28d52865745087d26e1ae5a8f22664dcf90d71f257827ea997a2667c82b95e5cca189993e2ec4cccb30e6245688d2d6448354ed33c2dc1f2358cf28626d3f26220c6593315e27d2b060898b6e1fc6b93b30e33c2dd2b4dcb98cb15e5389b93309e58c6089f32661c4ad9f17e61853861ccf2c61aca58a733e4fd371232a4608971ae30cb98cb22c11e4a4aa8952fcce9732fe50c958470d61f4c49a21425d41f25aa7216e2ac4f9432a450c9d31208f2dd6105b9da22c710bb16129c278a30ead18a1b2e152568d507d2f41425a94709f2749f8bd1aa9589c8ad1aa0cf3e4b51e44a4c49a217a4ac3491d26a57c468d112e2a44e850d6b2dc8302f94e4dcaa8d50d650ca393530429c4c429cb727c9f86114621cd79970d620cbc8973462f46888b11e3b85d8769421dc5192b15a4cc3e88713a344548ab1822d4a393f26c4ec9598b23a65cd193f3064cc8294717a0aea189b5fc07d142538c11a21649f0d65e4aa92917a50c9f9475cc354538ab16e2d4af09f09d27e2bcb70f23b42a4ad0a73442e887182152a28b517a354cb04f9da11e5a85f08b3049f8cb13a4a429c4f48b2dc5794b0bd16a4a44b8cb0fa5cc3b87520a4d44e8af23a558f935d27))
(br 130
(k 9 27 0x19e4d94333c309725fa6622c3e85f90e17e514a931610eb98a3b4e0ad92e99abe30433c9791e28e4fd2312f2462f85f854a8e66c618ad90e5ccc988b1b62ac5d98b2963586088b0fa54cc59112e63445793e0d11fc5787d296538578a732c266678ee12e9d8678f91291965f8a9a7657c3e5510cf25cc58c10ee56d870a51464444e8c315e29c9893909495e97a562565b85d4cf0b73e4ae87d13e27e689330a910244436c4593f2e468936176bf8770d113e5385c85c99e5149f8b74ac196948af3063e4bfae60b73e5510af13e4bcaf8cf26232ced09f19660a4e04593b29c2dd9f2a425c7113a09d185411861525d92706216e448184ad153316ba99e33e29d890bf14e36cd51532a2578c48c332269c9d95125e1b449c5584d2a2a98d549414e5c8a317a1f46a89295e3b4618f21742049493e0a92b224caa94e2a6a08ac98617630cb70c34fc2ecbf054a8a76997053902354793040e6cc8539531a42e4810fa25c9486117a8884484499b3041c9470922dc1e48d0b22fc5c8a50c24a41cca9129614d147c30c0f28f93f2a650cc115e2fc308ab0a72948887d24a3b4d7)
(k 9 25 0x61266a189b96a24a5f8a3186136958770a312a3599e2ac528af13356c548578934c4ce8a392f0ea1dc4b8af2e62ac528a9186bc8cb1370af49c5f94e14750c9b96e48c29c619ae0b733cbb0810a1a664ec50d4733caa9730ed35c4a49f0c329c35cb715f54c65815a4a53f16e17c5389f316508e10fa554ae8732a69589f9822ac2845a8cf0f209735c6bccf2724f43e4bf0b71f5990790ea4a4e483d15a1b4768261863b4c12aa12e2dc9d0e117a2b44b833c8f2e5811af2aa35d7f02e4cf27acc88d10e1643e99d14e4d45b88b2aa384bb0ed10236c458cf1f23082dca111a2ac5e99f38e2b45c8cb1826749f84797e5542f47d52c38412e5099e21ca988b16e61ca58d750d3704acf94fcaa87d19629c5e8539ae5783044ea665fca49af33a5e448d3d30e246a38930d65544fd3b14229c959a2544a111e1842ed432f2176709532e65542ed2917a1725b89595e2a64a5471472666b8cb1552f250ca38a534427c5d9820a35247d0b728e4ac998cb15e2ac608a72743845c867a662a2958d11825cc6bb361a252ca985a9562745e89c96e33c948af3b5270bb96e22c1f4a717e1fcbb11e14ea38aa9691cc2ec3c8c22d266d9307335c3845a8ab49d5312e08d27c1564f88d0e60b49717f6041e5930a10c11e52715936c284611c22d53708b0b7304564e117e344490ed12e564bd050ab23266090213f4dc9d87906151c9e95926a554aea722f2155204c30a127c30ced0b72aa6884e97e176528b99552d5291551293445f95915627c4a5812be2f44acc48ad1863c89c98249c5d95d282d9854ca108d1da948bd2bc33c27acc94e504494b50ab1ccaa8ba93d26a294b1955156bf8bfaba0bb2fd5319b49c56c8d0678da33249cad8c1274b71252bcb947d11))))))))
(br 147
(br 133
(br 150
(br 124
(k 8 23 0x12516e2529e811e6ba5e3ecc70b51aea685597225e494e30d72cc36d3109f28c678a394929648ca995b31635c6d93119e106b18b72fc4944bc9d16e13ec59451024f4a68fb08325e244599724a4990b524a9b8678d712a5444c93f4ac57c7095b3162544953d1b64dc958b732a2fec19292a21ae07a9fa9a25e4086452b29a67ad64045ac5b97f27e3ec5f8d712a5d8b193109d3842fcbb16333c9b87da561525b8709660cf4ac9292f11e31ca39424a4d50808d22ec545451561424045316767459cbf1353444396e1d45c8a71aa2acbf98d29a57c52ab60b29183b8af8bb21ca688909e2ad8b09b87e17e5b85f8d628c5291e2ce316519020b72beb38a14ac4d4fb0bf18f17e5b9ae1462dc55a5e838a285aa6e62c2dd6f13d3ecaf8d70a727c488e11312a42d4a51aa16a55867a5e2ecf3)
(k 9 32 0x27e31c0c727c2dd6927a3125a4439162e4a390715a12b28e408ed2462dc478b92ac264b30ed20e3ec9193f166a485b97e1324a8bb3048e8d750413eba9832964bcb08a4a7e7985492f0a35344f9b61525289799e0db2a65c8951da244a489f5445846b89113e32ca592f2923b47d84acc120e65448ad629c3095112f3cc27c950ab2b4504b929a2946d8cf4d42cc5f8a095614e47c6d8bf4d49e8b717613e2dced0a49564942588517e2ccaa96116e5a4c714126a5c8bc8b94743b4a6b1a0872644507698e2885c96a1121da4085598e4745d8b51744d44489f12a5245d89d1da65422969544274979612aa2d45057913e29c7991d294534e89521463cc5a8408a61493ccab1324bc2749f0a55a4638bb4a4d10a58b322659c6d8c714a29a4f8a313f4bc558d70bb33c35c9baa60d256a524acae9251da304a10ad2d66a8a889f1b612a204ed27a33c52a6204eaba6d96911232c6a8598a098ea98f314134459d1f16129a9f8549a113a3b4678db4c418e549ae14d5048f8d71aa3cc8993d4ac36c304a711d2fc5995d1aea887d8a72822ec4188b1a231c6591d2a635c54cf31aa948e318e929451722445d9411462b4659ad31e312408a39aa4a48e84f9251d42a5a11a12cc1dabaa465a42b46389f23a2fca0ac24ac5d4db04f9daa6859d252466787692325e55876859a5e31c4f92b0ea6b8a592f3cd4938416e3a84a53f26459d1f2be52c52cf309915231c838c14f42dd1d051a0e5a4bf0992522d45996113e6786584ca3a52454aea0ba264918ad19e63ca49c212a1c29ea8e12a2a4a59131a21e6518bb09f35c5f8c73b501))
(br 162
(br 128
(k 7 21 0x2c23cc132574f30c11a4b0a0a1e62887995633c4f4829613841c22d634ad23ccc89512c26149a9aa04fb324c8a5912a083cccb2264cc508c71c235455a522eaa484e84e96e27c244bb1661e450845a823b44c8a93e41f2ba96a14b4d49f94125215abe84b12b354a488f2be5d8892ca5041c85d1222acbb9532be59ca59333e42a4bf13532c1564899e0ab4a4c705f4b73e4a496a09d1aa7c8c738507)
(k 9 27 0x1071354ac4f94d1ae29a5485f9aa28e978b929205ca0a4c5412d2354548790a9254a494b3ccc131a5541425d8d7196354ad9492aa27e988f314e9482e5291da5a8988bf16e2f44fd0529a41c4389890a2d46788d1aa284948db5441024a4a94f427c598d71522f4c2967142544c69551b65256109893e31c27ca733213ebc851102354a48e89ae2fc2d487169284468cf1b64f4549220bd26a1564f87d1221ae5989515a5545aa8238c6a8a719e3b46d93d1425249912b1323546d95d1422a4a49474941761dca09512d26d8853b4919751b61dc4193d0d7494b48d5176585490f20a91aa2ed29554524b09411496346daba1da4a46a8bb0bb36c9d0949492b46395d614152569251aa0ba98895282a984f8bb304524911512c236d470ae97a54c5c8bb10e5048f92920e798a08a8ace47c4a9691e69586595510e4f4a49611aa4ac488f329a26483a7e15a584a992b1a1574839411322242a4db0d55445ca0a7083c96712227c5396d1674944793d20a2fce28a908f354a486a9c2246b089f96714e2fca4b520a6535310d52cc29cfb125141152708792da18eb093d1aa1525b9692a227e9884ecd54d42dc54a9a29e2dc8351c19ea089887710e6a833d255d42154d0fb41c494a105127c264bd06aa62338275252d41666a9529582cd250b34bc23c3596e2de2e85b8ce1324a84e93b1224d42e97909a204a892920e3b4b28951c25f823c6b2ac534bb13113d494bd04e9164c44f8a7176535052566b8558b70a896e2ec5593a4c4296988892a47082a4b727c2dc6797a17229d2f0bb1e452cb53ccf9))
(br 168
(k 9 31 0x27cbf0bf22241d6923e1f42fcd70ed32c164ab0d12245a49e9292224bc4a8db14a7087c8bf33c3e44a46d1a2214b30bf2045a4449421f25a4b715a16e4d46d8ad25e4f4889252e427c6b92f1722fc7686b95a2563cc5c89533c176808689965585f88f0972cc6d9aa998384b319e47c8387094a202688711121f25b84490e494798449421666587095a1f2558438b722223c70972518ad5244088d0ba1d49a8fb29a5048296914e4f4768d52021122fc768d520a47cbd1052d638c4797517e2cc4f8812c25349792a112bc89294a2025086591f344384808524745a46887993a354528ed27a2548e8889c24143850135223a44476af20d72f46a9421c2448679012b47915f11e25ca68f313a33c688ab17a5c86844d5791e53104c4bf17559cad8cf2666a853a5e176839791ae27c26e4597a26a558850bd5342ecfb08b13a5988892f3b441cd1055a7a204529e617e5c9f24886891d1162cc3e8ad1da2545589f3122f4574aa9472823128e88533a53456888aea35c4a870a7a4085ea0228e488558e225e33c8e8e327a3cc929011da3c87991d17632c8888ea7e5289f88888f54c798d123a2949e8e316e50455af20c3aa62046ba524f49287d1c65083cd0125233c409121ae4748893123e9583cc8e94e4ac9496f0e22925d8a312523c28cb329a14a144ab2e42dc1665588993e21416845175174518519e613e7684b09f36c2fcbd0bb5345ba224a47d8979c21e65d49594a14a989f25a8888959c20e4479310ae47c6b8598b22924f88091250427cf30894140f24f9690b20894fc8f092bc8a087d2dc4dcd10a497e1f4be8e32561245b8d53b4344344b488fa822dd352623b46a91d2223845995616e2925d4898974ac4d4d12e44fc23c8926e11ea48811462d4718d52f4c1)
(br 180
(k 9 26 0x1f5114944dc47cb395b444bf0bf28e9a885146132658a09da1f623cd50db5544443b4bb2b6254a58a31aa4ace09071f65546b9475244446b94214a1b6349551ae2853111204ca923e94b18e354a38d7312614448f92827085f8a112a164448cb2923449593128235d3d0d528e4d45195513e1f43c8890d728eb08cb4144f4f312527a2224c96e0714443e84b28e35c8f955166254688a10521643c93120a1dab58a3a7a3cc4f50716e1da44a021424c40d6214a99a21e6989670f335c7c8b294f28453cdb0afac26a8b08bb1a24d49f8c713ea6a521f241c9153ca59952b654c585330c24dc9891f13e13ea693b2fa1f29a8bd17232d250a13b420e689121a2a48d089ea0e2443e9330d216e799491da51d0113d1e6584768ab1b610aa492b29a4946a8b914f27a4aca13124d44ca3a0874fc4f8bf2ba584585670d528ca994d13236c838f923e28e798808f320ea48ed384a90bd22668451cab11213a6b8791415842f4e11415344d43c9a22e45046b8ed2642ac9a8992829e8a093541c0fcaf8ed29a51c4789f27a19c5392521c3b51d0d11c22f44c90752427c9281d49f5849a8b91312a4689071665f89e855a626a817c4fa82226348518ae1947188f15351c3cd3f17e1241b5611472a65749f9da4f41d4c71aa0d25494d276474344b92dc4f4b593326e47ca593b28e6149593f2a6524348d09e629e8e89f40409893e7698e44c8e94124a534418d514210e534a30fa2fe284b30b326451c5395618e35c524d523e958c88a71421742c8ed132a5844c9f1329a8638ab34427cf309925627cb71010c73b4bd444c1)
(br 148
(k 0 0 0x0)
(br 174
(br 84
(k 8 28 0x4044d4638cb17a1e63e92513d2f248ce10c73ec23cd527eb083e53d1c42dc2292306d4d4388ad102354b28ed17a50ac231c918a132a5f4558b316e4fc768d515a4d4798bd102a585e44f9374954d1251f241c658f32564fc4c855a6a27c2ecfb0fb2f46d8ed10248c6a880a6e488585351e66a49294d3045bc5993f15a32c978f329a36c76881182af8b094d3441c23ed255242aca582d2d627ca98d116e5f47d9a117a48c9b8811da5a826a5e8ed29280aaa47c594919790e15f427c6b9f21532952512f292d0897a9a4d429cf30e13544a8569b647c1f4304c716a5b8529a21c211e6b89f17655870a029885588912a1f47995526a194a98811a230505)
(k 9 30 0x1b633c5e82d08a53423c9914a10223ced0b229a4fc988f32aa51c31d49384524e31316a40f2a49532d62dc799a940424498a8213250438c63a4a4c43b49f10141c59cbb1533ccf9023c3392238c4c8bd0b253ca692b49413238240922a48d1202554769416241c2428cb0e2264928d208fa2221cc58e312a644a09312443e4ed087404a992b18e1c4204d10fa558719254f441ca4a6e1633e48904c9c220213218e2ce52c510b51f48392215acc8bf9761552646797e14b385015251111134440421c991c2768b71e629436c3c8993222ccc48b712a18451c4ca026a870b524142fc598c71b62045296525e4c53d0b318e1e4524db1e65acd48b714a415251110d15845ba6a2841aa5d9011c32fc638639ae51c5b84093e17e35c30a5e13e28e30b1a0321b4f30508d5584689114943544f898a5e51c80848d41444838990873cc91091a2251c9eb1222216e9896a1220bf24459a223ec98892848ac6518839614f42ec8552449413e2cd1159c7090126e2469e8a112535c7d85f88893e1ae92a6233c53d051332229a8f31e4f907c8b71c2838809965543c93d1aa2049a8a11a24493a0c7262254e113a4dc9593d26a3ccb09052022f46a8ab16e50426acc8a323e66ca387d2be20abc9372561e62dca39115042449aa9a35c414e11114945a9322ce888bb3b43596329628cb094d1aa2ac4187d20e494444b308135c31c791e64ac688950ed2f40e14446b98e3b4408a30f23cc5e92b1a2254750e11a24ac9b94d2823cc5e8d51da4c857c9194b444598889aa4ac688991112f46b9371e6254b0a020f34043cd474f448c89524c1))
(k 9 32 0x5e43cc558ed27a14e92888a0e35c444bd5245b8a78a4aceb68a4ac2125524889c229217a809631e635c5baa626628d4d1334145351d1112f22fc5b93f27a33e9293123a3b42dce350435c594bd09d27c444ed0ed4142f5011aa152558a4a562625b8709122e45051d31c2f427d4126292897a924ac9e93f0e223e29cc593d34456a8e2926590120e292798cf1311413e5231251253e46903cd413e49d93d2961f29296e36c10723c719f21f2928c11564f45d0f31565c83cc3e4e1504505491822829e92f17a48c659321325255516717a2c67c89f2564080d62acf9256928d727e204658f32da48caa93d172528358c11f2a68799da1728e8725410b39632aaa08792b65fc504ed2a62a6a592352425640989474132358cf2f4165524491491e4d10539b62cc274c716e2946114919e14a63953172a68494b96d44ac31cab0795bd3117f1e613a409550831ae2443c9c23b4808708790745b82497a44c6dafa11323cad8cf20e294518ab1661e64057d0a4b16538830a591e4fd530911e623cb93e5111671da554c798531a54c688a309f4ac678f31111492646896f29e56caf955392304daa022b4b58b7047a2283898bb2224524b927a6848e9254dcb5)))))))
(br 131
(br 103
(k 9 24 0x15310647c5da72524a88a085aaa22bab084c9224bc8f9b620a9582653926622d350db1b42728291e1b64bcbd1632044ac5c88703614111663a722ba5082153926436c508b96444e44ca462cead84e55d139264ef12f4a44ac3a8ef0fa114b489c942355511391742ad3318d0f25e8b19021435243e8a10693bc9995b05588f574928812644e4a48454ac2ac5c98e0d63bd2f1492a28e83097a2ca9496a88830aa0a525448289ca6aa28950799232ea5a88f0bd244829691562526385b8d2132a2850a6a2469684891a4742555114518e6a8a48c71e501474929412662448892b246256474a09292d44a5451322243684c9aa23aa884e4c74d4256828952745f84e88528a5c85a95a256408959355241724453928a47c9e8a9a521f448850a3a1729a82844e4b5172c59432922828fa562740c74e46929228c9792b12ab185587d07d2443c88113258c2d44713a2e45face0ea1645f89125247452867146439b67085d8264b72141b84928226c5f88d14128a24a509612225c84592a132578508c225a63850c8b544264a30911e6445330f225a15e2595128a1e628c509514441648d1020533ccb70af26455896a5610e2ec4d8ab28ab385d91e4e8bd0998af24a5093516e5044a85b9329c820c4a96e0b24e84f0ae0d4238409421e44882588090617c439132b651836d2919c4749489d1765f85f9720bd2d65098e20212a7996718e54c9793923c264af0428d62e48888f1025596a09525e224b514f28462c4e4a154c2d47913924a444a88630ce28c8293d26a4889b17956c254d52662644b4979720d6578bf29cf9)
(br 128
(k 9 28 0x4384cca491114963caf0f91aeaf83e96a28c1c4871161761ac8291e2be9588288891ea986392b17453cc12ac278828559f24ac9915d04b3e4bf0ab08b332444548c10ba478bf25231cb497a2468e823cab19631c578bd35460c5594e5aca096f12956c3853730657c4a4459372ac8eaa61c29a8a304353c258cb0f92ec23c9489d27257c558bb17e4d52305bc9b88f15a5f97529ea982ad536bc5e8bb33e5fc968b61532ceb78bb50c44c4a8ad14254c5489714612caf95b1962acc70a114e2ec918d520a4f450d6912e2465483098e4d45f8cb1462f82ed674ac282959352b644cc18d52465796e2723e48e85fa52256a099f1962ec9a96712b4f45851325a14250ca9935226a2a7e1514d4344444549352a2a991d2dc2ad5f16952c4a4d547c05d4f4444a8a0a28c23cf92ac47c48d5f2dc0d13e55f1aa22c5193313231c5ea261e414222c608cb2ac870a2a269f85b8a2847a8648ca8a0a47423cd508f44ca58795ac0d67c8751821e45395310e354ad94b11631c4c8bd27e23c2f12b19631c4f15c3e438450c45845a7a7c8a92dca49110d21d44689915a26c6083197632c2d54b25616a28ca58a8a565789a9aa27a27a5b9352969f82724444496a4789715e2a46a97a0d12549f9352568f85587c88f9524d45596e2de2acbd0c113c345531aa28a3052b1390d12dca58be0be6589a95e16e22c8895327230551414f3)
(br 93
(k 8 27 0xa186312e22c5783ba465b82d5232a250c4590e244f90d13049b8b91294448e8af9231824445e88f3545281a29495159cab0304548a123a5ba7a4452b12356c58c9ea7e1165145a9231521e4ae8870f950c17cd118211636e9f9630ee63caf8b524a479115ac20a55a3e3bc18cbf0529721165587d0913442e4d505baa24449d0a6a862a2958a94b410ea1877a561a45e96a1f24d5450a10bf2a24591108717a6889fa82112558ef14e9485589c84597e948a114e1dc3e91148c03f29d2b3368f9b61672b6574a494f23e44c959112ac5fa6616e2545691f0d22443c93317a282608a90bd4e4a48b91de17a8882450529415e9991125257c8f8d10fa5cc4595614f2e67c8a921c2c6948559a212288868a8a11a4fc488a662c2944ba8612a9c89f9521569191f36c36c2dd3f26647c4a8bd1523bc4d88f2d4f3)
(br 78
(k 8 30 0x439f23cc2dc9f9550a91f21825b8af3cc63879a8a2be958ad4d40f93cd350f32acd113d634a29612464d42c9630ea3545295b24a244559f22b4608c70bf36c3e4a715e3bc54a0a27a3ccc48691b6415750f34441e67c96a0f326a5b8c12a62b45f8a11722d44d4ef1a249488aa214144420a5baa21e45a8c11ae25c478af17e2825a4c70db4944a815cf33444448d09935454a3e25635c91a920911ae3cc56945504a89891422a43e4b90f929cb086926a968a282d51f15e584979e63122b427ee9adea888d0a32041f2a893d132b183e59526a968b4aaa1728285449a8a1089414918e10822b45a96e6b84c9de0a935cbf13f32c4b4c70b511f36cd106daa2888709aa16e2e45f8c715a35c750870992d4898ad1ae0425f8ef18e56c468cb20d29)
(k 9 35 0x3442646454d10e36cb68991de9c9993e49e9351391025c877a8a1b44e452ac60614e4690f928436d551c21c2554b18a52a43a87095a1e64687999616a36cbd0750999522b88711ab489c854a5e6ba521529284b8949526a8438a525e4cc918bd1a23c85292226a3ccc10978b71ae9495d26a32c4a92b1de31c9e8ad172354488c14b416e23ca98811722946d92947c2dc6d84f14125c9995b27a5444692325e1e46589b514438ef15e2a47c939414584688529231a2545393120f31c22a5351de4fd790ab5a431ca89aa1234f55b0ab1aa48c9e8a30fa2545f8b911ea489c8a921c4d4b715536c1f6a492b1de8e85fa221e63169595b2662b65143a8892ca524a8972266474fb0b92bc888d10f22fcf9097a661a4df97724656caa95f16e21c8e9510ab344b504f5792d44453926a5a4344c112a23a5488f12b5144d4a8a0a272638d547c25e5b8b91394d52d0db0b50db524478a796e47cf3052a5a20c46897132354cc93d16e8e86315322c2d4af20a23a5f84f4855a42e475145292568969de32c4753f26a28a6385155315328a6d85b9e64149787992d204998aaa462bca91630ad16a414db2e60f928a4f48296ead9230a7a8a56c5685525a9a879a6616a5587c8ab3bc4d4cb0ad31d394a4a7)))))
(br 137
(br 103
(k 9 30 0x429010f9222a887ca3248c265291c2133284282808bb2224ac294b324428a4f93226e6d8ef087072264bd0ab1468c8444612b44ca220b42496111a5145f8bb11e2ac4a85ea464145b8db15a2847110517613531c5d9c23bc6da9e14a2148904446d90a999452322f4355352e459c614594a4222488d5176111214990af14c558db26a2dcf913505b2020b63e9aa4ac3554526e1367183e91e2d61f47c97e1361f4c7035aba38c9b92310a23ce112b13266c47a9e0fa5d86a89b10e2b4530ef2e46d8f21721f2508a53225448c8294913842149928a92a72088847a0247c5297a2bc718ab15a0d2508e1132354913b428c2ce99935444428b727a4a4246888b326a2e451d2f2d24a54119b0bb1848288d25e2445194113e1f52505da3241428c9116e2245093538a4a4929da28ea285c8e1252514ad05b1b623c990889662847088d1f24f4a2a560f9244a28e11664acc69750e12243e4a11324a4d52740e12ad410fa2844a8708a333e274a8a5e1469189aa52514c683ea3225276856a029684ac768a6a724f4a894525a1da80889102a089c84198e18e5989c95e2eca88330c723c23cab14618e4fc9593e8885ac6d92b504a893d28a2849695f2542224c97a1722ec569014a42825c93911127c9e94525a7785788f17e18e20247865095204b706b2cc4e4bb13a1764f84389d2322bc4f9b61061acd89011014ac3c8b591e2bc4449f2724c89b9454a42549c8910db27d5111111e2744a93708f204215390bb464809292ac4a447895abe2ac4088713e519f209f36c28d391769182acf91b62b4638bd0b39561462f93e156a382dca3aba4a4568c723c4e48715b4fc14da34bcb5)
(br 109
(k 9 21 0x2991244427cb74a4634a38d529a8f8a29115d42a5190a2a3e9285c88895547d5d09f2525a894a5a1329e8545290ad28447cd11de1dc8ca7205f13a5b9332d63e45989b10e25c2a45696129a50c8c91125a5784ea7e272778d61f24452b05aa22634918a929a544a292d28e4f42fcf91a24649c92205f2dc248871361e4998af2723844889496a33888888a3e31c4a4e128e53447cd12464f4488579293e4969191d427a15c32855a3e27cb71de24a4e88fa2213a5f85496712e2744f85323e29e9a8ef4a41c2558970f25147788d152568468a1945494559720f9214368ad2321f4968a0a220da548250ad16caf0b90870ca15d7f2440a18c24397e22c4f8b70fa6a850d111aa3e4568970ad3bd332ec264568f92ea4b4549451564e426cb512227d2f11117e2d43e52925a5144bcd10ae17e9284e92d28a494ab0ad2f4444d50a68ab51c515250752749791f0a13542d51112920c16a1f2a28be1b48884b93a28a92832906354bb2dced)
(br 91
(k 9 25 0x9587d2ce5549b9431664b49493a0da57c6a8e30bb27c8c888a0225a9484f9da1823b4d10ed14722c6886e172264f95a49c87c87c91908b286948a123e4e48287c8ed2ce808c1166202688808f94ad692a413eaea5e0d52ec4141549d27c3447d1724a496827d012a413d3d0f91ac3e49c8ad0f93544fcbb2a228e9282b9662e43e8c123c2a49497a0fa1a28292b24a2f8bf1351514151f1394bc3e4a682a8ad4a4aa880a8e13aa089f9822f495894aa2768cd8978c660cb385495671a8a32c568a117a4d5011393e4a292d14756c1f6578d60854053f0a9534384750f91b4928c110147c4941f64649d0ab47c2a52951cd51294bc5043e9c60c1404a69291964951131c2224a49c8a7a0257c5f91f56ca58fb10122213d2b31e66c7194628a1d44e89f16652c6585d97a344345290cb59c2ed3f14538d2307c9da272514768bf29e50c4f95b404a88e31111964ac5d94d1020bb3e4585752aa3045f8cb0f94e4e317d3b43e48c9255143e56b156a384790125a1a432861102274718ad13e9187c91110e3ec33a5e2024bd3d13947c28a57c4f92f17e116ad8e33e44e5232225549e92d4a4b5)
(br 85
(k 8 25 0x6a8f91724f49684a87d1aa6382027c98e4b4a894d2be48c5c94209926a509054a43e4e30af2f42ec544cb3b45ac4cc1dd5f31e4e4cd98325e38c4b5232bc5dace05707e4bc2e9af2bcaf8671c609e768578bd2ba5149706595ea38c115a2ec6b0f94d49d3e48895127a5e48295f0d52a45a83e9da21c3e4975ac7192315f2ec568c125e2f8b3101125344a88951722a4949390c1354638b317a8f82d4f905d9f2488b915225ca292d18251c458b323c27438c51ced2444688895a2a42b5290518bd38d3913918e2cc2b9293e416a7693d4ac3b4448bd2ce28c9c92f1664f869d051293b4bb09295123cada3e7784a4a892d2ea4f95d2ce21c7c93909d4bc358ed1c648ce1)
(br 79
(k 8 29 0x222a895d29a4e4449f20f924a504948fb25e27e4d4489964e894a3e224269da2f41965548f8bb2fc608ad1522245e93923228451d015141a22d45f93a4b4a293915a32c5e8c15841a22a27c89925a4e8a115a0d26093917a3a84b4a19353065345d91f3b5370316778a127ea395f3b4598c18889f2284a69392525d8890a39da5e9670769de9787689d32c22ca523e0667d91e1232ec2fced0fa28a948a32664d45689a9962a4598bd1f659c958a10ed252304ef25a2323e52f1612223044dabe2246245492947cd501b49d12247c459232fc568a11522d4958959513044490211e17a608d52be4b45486aa524e419d011461da658478579369784e9661392bc45a4625232c8914747c5709f8ed2ec5a88b2224795b26647c9497e11e3198f15d5ac5992d1a215c3553514625a4089a9121769b89a93a11e97967256708b5882856916809292ce2027c8809112f4274fb0d547cc7)
(k 9 30 0x7c8ed2fc5189c95e2242fc770c711140432ca52d641431c9d1662721aa4045e87d07c8b6718cb09d4fd471665f84c8b51822f4808832244d8b511a6ccc18591167786326a32c2796727e2f45a50109b20c518913b42744a414288a0238c9a88951c5449ca0a1472fc808831462f4ed1553ecaf0e31da1427ca562223445e98d0ee26a80967256354ae92d28a304598a393628d5f0769de2d42d49b1c65142d45e996918419831661524b4af2565d90e0ed222a385999628c4acc725c51c5a829632c4584f31ca8a8e6c476923202634404b51462cc871f612e5d85dabe59c959c20b51465144e8a50761dcbf00e63c6893f14210c274af09b2d6354132304b54046586394a28c28aa385f29e23c358cb2022449f9da1c64d47c95b2bc7d857a56438cd8a31f260c9196b1233bcb186715a4a44d8fb4bc31c5792e29632cb595d2b625c958fb0eeaf9330d52ec3f0af2021f23041469c97a274828719220667084da7e20c32d2b0e148caf863a022cc8706595e76832caf1de4b8919762b91f))))))
(br 125
(k 7 17 0x14d23d8d51c3049d26647d2527a47ca0a4a5343a98e204535450e12e43229296109f982a09e62ba9786a91f13a6d831c9593e2dc6d9391524bc439352fa264ed05788f18e3b54134459c769791024d46d8871f2a889aa521f25451d)
(br 150
(k 7 33 0x68a3e4c4bc93f10e585752921d49a94b27616a948519c216a7c88f99e2ec598c717535cb38bf08133c978ef13e47429ca51da3845485194b27651cb71b61f45d9e659c598bf18e1e62dcd70a74c44acad1c647c574b9182585191191465049d96b29a2949a92918e59c5f8db1de475391962563ccd50ef1da685251751469193d)
(br 162
(k 8 40 0x18209598247d193545d88f9da2f43e8b51a24d419e404a392b1363545589f2665443c9491222ec2e4ef0fa2b46091f17a8c81acc1286574b28991b6504aa9291a24d49f8ed0a74ac8088927c3c87115a144a187d10a684c788f09f156768b4a02202548a09021028c85e91a3546d84091913f4044795d1525b82dd012649489485ba825ca3e172678948cf2ba404998a72a2344f941429619ea094d3124a4c88c10f93843e91f17a8c96a798988414274b52ca2f451d013cc3bc911664fd191a2384a48ad0ef3049aac21f21232628288fa527992b2929e847cd559c304c70a39f25f8304798ab15a2e4598559da2f49585c99e3845b90113231d0516a614a496726a4a48fa7217a202504c495113623cb59612524e43bd190993e45594d1661e6568c71da385051762fcd70ef156978a38ed2be4a49e92f30a5249f93532c48ce305e9de4cd25)
(br 119
(br 130
(k 8 34 0x13a23cba8af1b621c9788d1aa2b5111022cca097927a4ccde8c732211ca792926212f2ba4e8a91aa31ca09f211128e4e93d29a204568af1da5049493222405d3b4912664f4b08c710253c4c9292f4464b90ab11a294ba9791f2534978a32c231c5e8b9132444949a228229c5d947172274aa93527a3b45488caba23ec48c489934443851c929352aa6cca598917248a220a347c50d115e424561179232988275110539763cc4586b23e56ca596b276264ed0488d25dca789e9475040eced2324c454956132b08a09721126aad22623b4c73042a2888b90bd2049e94d2824c49488515a67833d5147413a7c93148c1724886118e28c9989511227c988489522462ecc10ab54448d3d0891aa7c8354612f45d427c558750a26643588b26a29c638b790e19ca19822bc5f87d11a254549da09994e23cc11721c48894117a4c8538851da0f499889282154a88a94a539)
(k 9 28 0x7981026789b13e51cf326e2ac7196a06912267932102769290479e6a6867a4a1513cc575252745445111d29a5485aa622a25784a4f32ec1229797a2c2474948bb2a21726797e2c6638b08678bb3cc4e94d5a45a4958f33544bc8f9512ec598bf1aa1765288d15a2f4408991a24f8a8aea48c5445da8e0ad2fc2fd9115e25e5e9da0813b4538ba12428e4e8c213e10e2fc578b9274850bd1513e4508991725a45d9c613a1e64bc2644f9462aced0799468f836a8e2ecc105d31c638913b42b92f13b27c798af2fe4fc6b867a5613e9b89592f27e5383c8479f2988574ed17e344bc8a88d62e54109792b2865cc4faa219ea0985262a38524ed17d2655511928219ea889d47c264be8a31b6534508791a24dc5ea4a1e62645e98223e33d1d0a894112b56ca39370791f24f8570c74bc8e99e19e8f8528959f24744f95b17e54c97a32153554b395b0e26a4a092b23e13e8c91d3122f458c959f235c274a126e28e339daba8428f326e1565c88311e5d96a4a44ec918ab0488d513128495aba214458ad1566797914e19e8f86a9b61c6578544132a48ea5d4d6922114a68f311a4d45e9721564dca88bf25e54cb50718d54bd4718509917a3c8b925e9484392b0b52acc718231a16c4792f09928c1949104caba5d4a69491822fd9907d114244c725212236c31cc116452460b220c72d4a98db2825a48e8ab29a16a4888d26e5b4389f21826a9da1da16a798c117a6885c8751f22849b96917a4a47188f1825da728893d))
(br 99
(k 3 4 0x9da722fca98c1)
(br 84
(k 6 22 0x52436cf92dc808a6a623e44092927e5549a925129345050c152c4652314b35c4045a5051da2ec8fa3a2729789c96a38cb393d13f0e324a36c9fa3234420a80a3e384a6880a3a23a6b87191d3b4a493d5d448cbf)
(br 113
(k 7 25 0x6095d29a2b46593516e4f497a461560af14e43933244a584393a246cf86d12e28cb49512560f25e91f2525e4b991d2d25dcb196528e5342f4a34e4a586d102256a88f933c9a828c5e85c8e154c528519024a49a9511765951f2dd110bd1565a828e575191825345093548c95)
(k 9 37 0x13a16e17933cb514254caaa222625186aa3a1dc6651f14b23ca785aa7e16e9a898b2235c50c3e48fa56578a192b0fa8c89b0914dccf2aa35c8f8d515128419e7c95e2b429c2d65389714623d111112bc5b9552e4445230b92aa8e87c8bc94336c5088923e92847cdb4fca38264db1227687c93f38498aea04894e284468750f92746a8a513225cdb1114a4c19991124c49a87c95e2b49f0b916a978274f916eb482dc4aca328648c3ca221dc4d94f12216a478e126608b4acb08ed2aa5246a9231c24dca794e35c23e2dc679b64f87c8b94d433d2f0f94c55d1962c223e5182d44f8a12a68886526a47c6a91d1721dca78cb15638444aa22dc6b92f2625e86d8ab09f274d104ccdb0a723e5598328e4a443860ccf50c5d57312930e3445593323e3b5370a735d1119622497a7216e1465389b19650c3a94928e35c9a88727e14ec19821352624ecaa94909d2dc6249893e8892323a2229c89710e4fc578cf28653cbb1433623844f8ab0f226c538a1a924a93d06b0a797a224a313e2ec5b88d0bd384444990f948cc893f08f554464852d24d4569311421568e89b9824f44d4d525209f28c9d046a964a4d10ab13a3043055d25416aba9312aa544948bb47c464444958a092b47ca327a584304d528e4ec9493f11f4d4918f94e5010768bb544519291022143e45e9011462545693533c224b70592e42e52b0d726413e354329224a4518b91561222865c8851f22ac9b29e19e53827d0135c2e4990b92dd3908c97623c4a8b71aa2f4409291322e51f07c97a17a8884787c93a2328f9762dc4092915a2644a92b10a3682f4990da6588f9a213123e1569a95d13632ca193e13e6b84f92e282688870d126a5b85583c8d12aa50c6b89b27d5127258447c689722545e827d1f35429d2f0bb1221253f30505)))))))))))
(br 150
(br 133
(br 159
(br 131
(k 7 23 0xc1176574a58913024ac14a7989490e47c8e89498e29c5d9a20d14a5350978b197e2c26d8bb4a4bf95528e474609351224aca90a915f2fc2d49906125436c4c8cb1824d44890e10e7985bafe2d2ba87729616a9ea021122741d4c314a4dc538da9724f45f8db1ac2a9b533658c3a8c31f62e4528811062ec9e92f4a44ad330db31c489f214a29a344992aa564618bb26a475130a90bb3e4d5)
(k 9 31 0x95a3a2482db1656d371374f48996e4c4a38a70b70dca98249c62825c82d9aa0f31ad75166182179214404ed2dc5c88f94e14e7d895ad64a42dd3d0f921d4517511947c688b916644c1b94b1b64e8152b4a9a5744f8b915a354514a72965ad9f04dc94ad24ec8c96e52c898da252464cb0db0b8a5236ca28cb1da5e49891314d464a08c12dc5396a2324a5612661aa2660e21aa6088117259d6b17f58432d014644052913716b4a4f31592523cd450b0ad2af88ea822024c4a08d12ce22c5387525214d1f0d544c32c6aa461373cc5b9312323e42a50114e38c4e8389761764a8ad18230c6d8b313e22c3b8b92d4bf0b708f29caa9450b551c514b91f64f43a9331e6978214b596f1f25b96105b85b9964a49f2ce5dc308d50adac2b19550d551c2d670a023267997e1e65a88f8e62324ec659772523ec8993d2c63cc39a5e0ad0e1354d493d2aa4047997e4748fa960a714a5693116a3e4a38f31862dcbb11d252a6af605d14a7c8b926a4c48e8708a51422a498933354808ad16625e6096111f3cc2fcdb1da5349112905d9427987c9aa1aa8c84aac22442b4538b54042dc7ca822329885d89129a5843589f17e36ce111904fade515672ee2e49496316e3cd2f33c2d41d44a4e12623e4458db27a4048512f284214d50ee2024a85698218214a65926085304b08a116f404528d11f21a26593e10a10a6a94e0b91123442b9611c644c850890e66093d08532c9796e0ad32c8c91d1f24f4948a71aa3689792b23e44c8093a11f30423c65935464448b70ed404568a12621122dcd10875ac384d50853e55d09115a19e3851323a3e49490152c27c658ed2023444744f96e1c211e7698212a3b4979661f23b85b95a1da6a8fb0cb13e354a709510e36c5348f25e27c932a4c7))
(br 143
(k 9 28 0x31c31d6308996e2ce345630b762c1823456357458d251c220258cb49452522e4c32ee2c64c8cf1aea685357f2cc2e46089f2ba2a44c8e12b419c708b92ba244a892935462c344aa8d9b2e57d5d27a5a4c097719e29ca28d74ac46459ca34d468aba2e4e495f28e604464d514e35c708bf2aa24a9e93510111ea29292961a259b9e0d12a6a6856863a9ab396d67c404709291a227c6b8bf2ec47440563252838689291aa27a1b9e62ba344bb9354bc2a43586aaba1c227ab1a4a2564d4bb33e1724a5070f306e4a86a8f30f367cba93717c4dc2dcf309541c730f335c5746aa961a28989e95d2a297af62d224aac8d512b28e575192824a4296b89472aa9782a57b41c41cbb2026d841c6d89e176b38279aa54c3443b9e609e9283447d9e645828e35916a6854cdb0ee58caf9371766785b8d52cc17554ca3b3e958cf9ae25e4f83986da8a2844f94107340436d2914525670827d2f34436c8f092a8a4a55f12926a2ea809251aa4c48ca6e23218280aba1752dc678ed1c24a4e317535c6764c252504344f32ea404af9311c26188389f36c36cd50c349436ca917b1a2978689660731a25b92552c304689011e62965689b8ee48c20cb917657c27c6d92313a3043b9862f8db9251e628c5f97754c13570ca32be3845f8b8a964644953106896ea994558c38c5fc9aa6e2b43b8d52964951308096e4d49885b9e695854919202304204d12625744044bcc10ea76880a26182708d50b93ec4749592f2e262c9a84492f3b46d8a512f385410c12b23852531c4d4a592f35d6f)
(br 131
(k 8 31 0x1010d29b8a516e67cb48a48b797e67ca69595ec558b3a662ceaf854a8a35d291375441a2b395f50459d5b0db292a397f16128a2e54b0204af93d28a58cad9335ed2944c3445292a10136cc70619473444a8d718e52c245234bc123264ac96918e544d1102ae891848d41264c10a2a02244a092f1a21cc3054b0bf17c9988114a2e45d8f315651c63a6a28252460a4a4ac4a44c85d9b6244cf1612464dc6b8ab252284bd92b47431ca49aa12f1a2294b19554a4b38831ae16aa38478d752c4a8a3a8a0d71e64797f1062fc8093a25eae86188110651c68abe2023cc498a528e548a094b33c59c3b99612923c548cf4cc4dc679221422fcd51330ee4bcab08f25e5fcb9043a4a5d859caa97e1dc2b2a386723c19ca70a313c9485556f404558489ae2dc57cbb1a31ae58c5f1672be65a4604eade2be508911321ac418a71462ac2853733c398a933a62caa8d74ac29a8095b316574bf96325e52c52cd731cf9)
(br 155
(br 99
(k 9 25 0x768a39aa4a421c709312b29287305f13315d4f4449594955f09ea4a21c2f0898bed583988e90a4049299e1f24a4b709a9822b2928ed1136dc274db18b6ac9485699e2a659cad98328e3b494b3e15a0c8c58560863981296e1744a93e2521828c9614bc494b08929f2524949311a24045ecb90892d44a86a98214a3988e8a92dc35c76a5e05188611292aba4ccc09290432dc4a88527c4f05752f10ebd8b707e13b384988ad1ae3ec4a88714e3e49f1da18121c8986b0e64f42787707e559ab32c5c4aa8c08cb4a43a8899292c24ec9994d1127086198215a6a85699e3ec988aa9a20ea48894a0232aa3833d014744bc658b71a22ac609da0d723c65abe2d6959464acbd98519e244b58a533262cc08b928a5a421ced2c22ea6894d26657c565311812d23aa4ab78978d71222b4609471472528c93d26a24a768ba9333065b42f93529a5849495515a528c2a2625e4c43a96e2ac2b4cf23a4054b09d1521c29e9011692324045a8951161d44091d3b4385810ed3044bc4b12f52c23cdb15a1f26a8608d70e1494948cb4ccbf)
(k 9 28 0x9488713525230d2f2a64f45c82a2368b51e6554408e11225252f3e4254773022525d827d2f24a6d84a92f1763b4448870921b4d1068a264582a47193e1d4618b91423049884f93a2144386114e1ac199461f23b427d356dc29c6888752c2526b9252623b4958d12ac12a5b8db2264bc5c9b70fc2023b4b7182354344a916a384a2a4a52c3a8d12b22d42de5b9e627c658db1aa16e4a52f1727c8950d713e2546d8c12f632d190c98873e44f89525e5d467cdb29c4f5b70c30dc3389129228c8991e13e998959290a94bcb08ad1763048091d2625d44aabe07111e27c9e8a73cc978751221dc99195276514d09590ed4c45ca4a0d638c5c8a71da279f22ec4297515a1dab08768592025544098b1553cc4887d043a4a62c409553e4d10992ce5445d8ad172458c199f26652c5699d11635c98a3a05d344c115508f464989aa2324a89289108f1771ad672aa13e5b87d26262c8091d36c5ed130d11522446084f9e62966b8768fa29659d2f4d4bf1250a68ac9867c8b912a5256f16e0c35bcd50b736ca584a9764a48e86d8e12b458494a6a11e4bc5f8a313a54c3b89514e73c8c8b7a565843e9313cc0faa688f2628083e4949f6404989930dccf))
(k 9 34 0xd70a494138ca58751862ac8c8a72be56cb38479960991222a4f92926b9511674c421cd11da6b979262504a886116a5743a8a70e1294ad8d10c72924284b19609f31d6316e30cbf1729286395a09f0c71c664ca58c3106574488b515a708b70e11d48c8b90d22ad251021744c9824d43ec5acd74ac5242952b25411e09d2fd25256254659f27989294b36c2de574709632d6464afa4a59cad94d10a5d4958cb3545346d94b1aa8e84ad9f48c1551f25c48726a5dc99830ac62b461ace2aa1aca70b352c59c3551929a5049a95924629427d292c63cc508b933c658949f61da48cb089315a544a08a118230c2aa769662824a4aa9231424f4a50b31745bd3535c24a3cc508ad182524aa9775bca28fb2b62ac156a49963543e4b9186a38548a50d74d4498a31020d7524b196a51c618b913c464a88a51322a46086aa7a2847d92a16a1aea28d517b4a45184f9290a913c248278c23b46a8da2464a84f9021f2a887c9665843a8b915a304b70b309f1e624aa38b716629c5bd7f2fc7d8ab1726881a22c2539452fc7c86d06b2a44a4b51aa28c498ce1665b8fb09e1cca59b616e514609411c22ce6885bb2e4ccd396f08c9b658c5c88733caaa261222929288116e2942927689d384274d50695843e4a128a5646885bd1951c2453d0a4a8e2489a9722de1128c9791a23545c935304464a6a262b4344b78db93e5b4a397115a4d4565492ba4f5412aa2b638c4f8d74a429c708892522b4408913422ce4cd5512944c22453a3214eb08709491f41226b94727a6846a8b7166554ed1131ae608899473445c95263a5e0bf5bcbb)))))
(br 131
(br 124
(k 9 24 0x30610e4bcf315951ca12be184b38ac8b48c74f5410a394e3547989913c564d11492824bca3053a8e4cd810d12fc14ea38d136c5654b12b0b910ea3851c9d50451d2f14158c51c99091644644c0a6636c174b533c1596043099e5054d1431594f45c899aaa6c44f17e254af93528652c999aa51495899b0235c31aac9ad1aa4f4998508c2a385ed81322c4867c9d28e2d423ca38ef4cc2ed450bb362a192b1aea082ec910954ccab0d52664f54914118b2ad390ca96a59c4e4a30ea1e64e8b90892ec6b83093928414a68b1a1b6a289ca7a4cd291291564f451c30c8f2745bc8518d53c4894b1960ba59c4a94b2d42646d84a9a25fa029186549a8309453125645d88a9185112224a9c8a39023226a96925632a2842ad01129355811231025294d2a4a88a795f0a31429b92f0a6a52688af28e1426786d92f31c4bc679f625e31c5792206d30c284af0e232c5f8ea1814a46890220295853aa22a22a26797228621cac97648c5bc6053752c4ac5d8cf2ad1d)
(k 9 30 0x504a38bb26a5c93f1aa664a58912ba1aa4a899a561864a51d0d6976294498cf29656c9999926a2444c95d27e255610db26a4cca595d54410a4a4349b629c4489113230c3b94d23a4fc0ce6d89914a2dc619290c29a84512a17295a720bb13a4a98d2f25449e9e62266794727a4dc9f9632464cc9785691d1b66192b2e4498a712a52cae8b512219e1729aa722944a4d513a3ccef16328e4dc6a96b2ba5bc9e95b1f65444882e51d4e4a583ecb94d49f8f31414ac9989518ea482849195b0a796e1b65a9e618118e4fc8ea3e7d84386b5ac284bb2660a12ed1308122529182244a90c119e29d2511d08e93225e51c9c88529c4488327e1b64fc54967112514b54a44892b09f9e636c5f861a6a17e48879a5616e8e852891a524d44894b29c578c747c3cc948b9152214618429324ac4194927427453a4a44c50429279a469989497668830cb388310e5249f8cf1b41864c92b1e6132c484c99e13aa49330db114639394d4388509222144ac1135a4a116e2fc3e9b630d1d09192a31c8916a18660844d6913f4a4b395d06923a27e5b9672649995206da3e44c4791d2524c8c750452c264bf27e2ac9584eace23a289752260c3264db3444a4244548994749a8c353501))
(br 124
(k 6 29 0xdb1310b53bc4d8af23c6198b26213733c5a93a2de528a91432fc559e659c9f84797235c5986b9961b1544b594d1c21e6c98b9132605290a3a5e354ed1762dc8085c925171244c093138c33c558d524a63a3248c9c8fb)
(br 137
(k 9 27 0x30c5195b0ad2cc4589b3bc3bc9f0c13b427cab0ee2bc3b4a91252ec6704f9da4a4d10cf4040b333d4f0c34bc5c8d110a26c4588f3843842e42645ca5e67c4a4ef28a1de8c99e2841aa5d9521da688a6a0227423d4f36c5c49187693e354548e315130433d4b0ef554464db1c21aa5d90121c658a196b2ba2bcc796729a1c23449e9294bc27c6192f4ec4bcab19e1865686792935417e689161522848f9511a23049527223c4742d49c8af13a2a52f18635430cbb13940459c6aa66344db4dc4e44d5671da48ca09250d50e14945c93915e48ca090123a674aaa9e2a4688c11969586a96711f23a2cce133636c689252462aa9793b0a1ace9c8ada8232c19e4dc8fa9a63c808c12760ee918db17e478769de9f827d670db2763b4ac95137e10150c949762527185eca91c66a8719723045ad192726ac60c27d2927a38c4a93964c2a52f4dc4bc7085ca9e464519011674accf09f0679b67090125646460b6e0da19e9789d2cc4bc4bced0ed0da8e86b102688358cf52c66c3ed2f246c491d2ea344a79511294bcac8b926e4949c8813566d8808369c22cccf1aa26a618548b397132e4dc97b26cf8ab0cf25eb1868aba2461a25594652d1f0768da1c65a9451011c26791d0e32e4514c317629a344809431415151f11927233c719014dc4645c8cf23e0da38ce11b62849c9aa32e9ea7e5b82325349f09993e4e8c327a20ce10a10b5385290999c2a084bce147c4bd391293444a51d11d404274274a92b24e45a8912de4cc2444e95a1c2978b9232494db0a913a7785084e89f16a20c5b9c22de4d52b0b74744e48c95a1432d50107092930cd533cc7)
(k 8 47 0x29e5b85f09d1cc16caf0da24c9c8910a133cdb1560b486e6db2612c2b87754cb89a32f25745782dc5cced2ba2ac25aa624ce097f0eebd86d122548c11862d49996315328c23c4586b06b266538c10db2ac5a8c334413e2522a4a787523c2588b0e62865786d19e24c4893336c5a9630ee3053f06b2ee1cca3ab613529ca08d127222436d2919e24c4a8c32ec27e5f9ae8f88f86892a4d43589b17651c9c8c1a525ac2dccf8b997e5ac55839ade28c6796336d371375245a413a1dcb723a1ad7517551c4d8c30db29ccf8baa665ec36d3f19e9588ea7623e14e478952b619ea389b1ae1dcb0a468089f91921c2668c92352cac93d3cc404cb18e202718b91aa494978ef)))))
(br 156
(br 131
(k 9 29 0x63a2618e4ac565251125444c8479223bc11e2ac214a325e52c4c8612524d4a13e4a18508fa18e7d8b533c30c31ca11722fca88ef29c11e7c92a23c5a9290e2234c309618c5693d0b52f4a08911e64145292b2922529a8bf2ee5d82843594e2ac5f91326a17e5d97725e6885d8a72a4414c112626a17a5c89518e2145a8a918231e958709865dc47a3e12b3ccac8f928e808b7826ccf20250c498fb2966384bd672b65449e9433e433c89a6a2ce47cb90c752426ca58630ee62c5d8cb5dc33c31c7f23e18c8286197a3052b1791866887c88f3cc5dc638c315660d370bd25e50c688b926ea385789798e3ccbd95126e3165388f17ea986894d17a6145b56720a4d4a8a528884785a8619767c8ad18211e4a91118f25e6894b12f294708c5826c8f5bcdb8bb0fe558ae861a6a8f83b8a114611e4a85a89259423c890b54bc928b925211e3a8610bb1564885d8f247cbd0f935c2ec5e97e13656c4985e9721945a84da9617a7089494a30c3bd3709518654c3185d0c356c224532acaf01dcb911225448ab62647099e15e2fc29cab32d23)
(br 137
(k 9 30 0x159316678fb0d6224658a91a226c33d291721dc1aa9795e31a3f86786363c19cbb09a99e52867a22594c1827ccf0b519e778139720b64a8a90cf2f4c594309f3ec3585e94116a4449a8a515a4643e4e11722a457976252688cb51c0b933c528e30d628d670cf2bc958d115232c3bcbd0ee19b51cbb15c25e4d4cf2ac18619e4c8ce26c5796530650cdf8a115653c2145289916a2542ace11f234433c9b17a252618448ae19e4f85d9521193bc9a95ea38979aa444db0579673e4d798b2da5047d9512863845a86aa8e13e9484d97a2945d85e87736c36cad12b2e48c86d94328eae851d7f4753709f3044dc36c67067354a18c13361aa9789b98665c7789b9a24751f06d93e1fca68e140415a08f51cdb0b93bc5e99e344cb955202252bd89b8ae2cc8f97e08f05655d1d49f15a53c88a021fc27c15e4f8c131659c418b50c213e3e4478db29e20daf0ee808608c60db2bcb78f929e0588d0d12941ac4d9861a213a8e28e5f827d010ad4d4598831824945191d08f2863fa3e1b61b65cd1f1f2978808af4ac4647ca760be1fc318830a64dcb491f2224ace30893bc0bdae63ec2e5474445cce12c2504a79375748e8619994149488885a91e354519f22341b626ca11725e8b392a17251d850fb4d4142709352ac2849a9a12244dd2b01d89b2844a8ad3bc1c451a32136254184bd13e18c468a51aa28c2f5191563842545e8fa4f49133cc7)
(k 9 38 0x574959c6214af9832de2e56714e8f88f29218c498f916a3449495315630c33c559e604acc32da2ecf333c2f54930668cc79851725cc5697b2ce54c5782d4f93ec68a6e1e6358678164a59f624c7086b15630c6893547c4bca331c1313e4b395d25e344fb17a4d4a491951c28e4bc8f9c615ca98a71a232c7ca461da29c5a8f30ee2f45992b0fe24c5d93b2ba18e1425685cace2f45d8ab26e8f8539375dc59d7315d48c619b615928e4f8f313715623ca392f1c6539822de2f4af8af26a2ee60c9e8d528652c6da3e2ccb392f18e5f85f91f25e6ba224945494f1de1e60db181354548c32621c43b8989f2918479da38ca7860a5e28e3046a931464a88a3a822325d8a08f9474ef12f23a4f4a194f2a24c4928db1e6678979c225e7d86d8a91f26392908c9de9586392f4443cca7aee828574d10db2a69b8a929e1ae4dc53a3226ea485f8db0f252d3503b879a6e66c6a93527aae8ad18654ca4a462ea564a5a8e23e578f92522cc9596720a31d01)))
(br 96
(br 174
(k 9 28 0xbb17e4d46a833ace4f485a26226a897711f2f4a4847d114945c9530c320a918898d51722ac5e9c224a98851cd717e48c5c8ab10b4fd19088ace51c708ee222464a70d74ac40427cd50833842ad050f22e41564e91228e5e93b061a262227089899628e5f85395a22632cab16615680880abe14e32cb78a315620a4fa561965e8a491935c5fc6ba96858b495928e7684051323229c6b95217e4646b8c31524ac9d9261c23554f13b47cc71470c7464918899564f4808aca9a2266a9430bf3b48fa6e0acaee4c45344b89894e888bfa7a2549aa3e5246b84aca71ae63cbb8b92fa5245fa324dc35ca28d52f44c50b12b14ea386b9514bcf306396747c8595528a4f447d41112584a89a929e52413e888b6a9250d3f1ae4bc31d791522e4444a709d28a584a38b91aa798e11254dcfb048c9d0c34951928608e6388f9a253423ced1055449b9612924c46a9de24671831d1f0d22fc53d131011e430c689122f418547d0528e44c9aad20ea2149908598e2fc959aa2a6978ef1352829189a9722d2548549552464ace104b8bf25e9aac210b5642b8ab4941aa7089797aa4824c858ad20247cc728e48c18e4b97a3cc5d84d9aa2564045d9791594f4979472fe4d4a48692ac4bc62d1f52c384bf0d113a4c95144507)
(br 162
(k 8 25 0x1aa8993b0ee2028f8b935220a7996117a0c74fcb58b5a8e8c885a6e17e6b88c9375243852527a4bc3cc27d1334442c47d051a2a08a088524a53c4d96122635cfb085a56988e3079a0a18cb38c31365245f93d24a44cef09d9074152310710b59c35d250d544c42cb30bf3b4718859f62466889b9e61aa3cd2b1371ae4bc9191f30c48c414c33bd4b1071191074d4f32fa24c959612d660ca393d13b1de8988997e1de768e31f6524918838bd42c42d370ed4943b4a493d1f69888c9c235cbb)
(k 9 27 0xa98fb26e3447184fd3715651c4094b26a29cf30859132fd2f0aca6a54d0710b4ac41d490f33bc28641cbeab251c9b8e1102524345131da2568892f23a42cc30ef1e61e638c8997e8c87d8951de6b87787790b27c3bc810ef354558b51c65e8838ef2e4414a693d0bd09347d4b14b4c43b4a5a4a0c71e642a3a0ac93e13e6390a7d8e30a695520e4f455847a9642a2611f0792963ecc71ae38c8990a2f52b0e321659883a6a2824c4a7882941214a49073bc25627a9fade3543b4bf16f52444d4b17a29c464f309518e6b8859662266888994724ab3889a9e1aec683452512b44c7085741c718858d514e41cfb12b0d117a194559e659c4ad5f2964dc71a3e1da7792e065a6285961292494a188f0d74645591f10b3cc718639f641c6884753127a47d011133bca90a722642c344b59252223bc548f341c3bcbd0ef51c8e877a7623a6b86b92638424cbf0e123e47426e5fa261949a8fb17a1e66a96725626e7793e38c4148f8f32a64f4ab2ed692461312325f91d2fa494618bd23e4ac17e4f9aa2ac5c85bcbf23e478359012324ec9789310b14c474c31262243b93d24a9f8ab14759d6f13f3b4a7855a3e29a6b98e216216a3aa616621654a460895644c90b11e2b2929692c25344a93d2a24c47089325e2de6b9f61254c485919222404a70a923e30c3b98511e23e31c971565ec0c342d6f59c42d5316f29c1e64f9f62f4d105188897e4bd0b27a256808959e6254264548ab46442d235244449e94329e54c504851e61672f2b7a0a48c27a48c5fa4aa49692c2554a890141c48ce302a4f32ce8294120e7783ed25292544a693d282464a78d72aa474498b325629279895a0e1ae22283a5e0d720e4ed492de63caf96728e918a99671ae8f8e302f50548c464991ae4f4a49de29a42cac96b2f657ca793720e3bd1352d75)))
(br 90
(br 174
(k 9 33 0x12513e4ac9d89314a1c2aca1624a5645f9231264fc448a530c32d3110b107384d10aca46a08639b6202898810c73b45651f17224a1794945388113e858931b62cca1949176554494cb1463cc28d23132544989f206da9e7c9612a65dca585da8e4ac51d2f20e4ec4ed731254f44989294a4dc9188117a3cc7694123e67827c6d9f208f44ccf2562e44a867a5e32c3893d1462b4798d71262047691f1a27d8a38a498e54c8f88f9470a1274638d70692b45e8910f3524790851943ec7989123c5588f859a7e4c82fd3f4041f64fcdb1565c86789113e02131c6d8f22b45d8ed0c747c808bf17a0ce4ca2618e47c919411462ac898499724ac808c69325450706d8f25f45e90b14a6885382149f3eca992515627441d0b04fa26226534528a72144bd0710b24c4e8ed31c2accb0cf26441cbb2022b2988a324624a799f288849497a2671819e27ca11b63cc4c9314948f9de42c7098e224b5899097a92504ad9315bc2fcdb28a2e4a99613525442f8429f250c5d8930ab28652cad8ad1b62fc498c310669c5987c98e17ccf06ba162fc618ab404bb89294e21622697a9e11144d2b12f28c494cb0f91c29b86d8a8a6e17a6b91112a4bcf3097a223e5230cf38c4bc28d252825443493728a31ca98712b21f25c8ad1ae4c4ef0b947d19)
(br 186
(br 165
(k 7 19 0x4dcb38f31f61374751128e404578404a92be4c4a79ae1f69589792b0f94947090b1115243e4b91255cc4a8a927a2b42f48141c4dc80a3e38c778af86788f51c464ef19647c5fa2624a8092b2ce8991d2aa2b47695f1ae20e8f94325e20e778e305e99e2b4a18d13ec33c931b632cc7)
(k 9 24 0x1a24ad010cf09658c54849549166464d709551c6193b42c51caf1f22c24dc7090115a50c658d10cf4fd130a10a92fc4f8a710b23a464889432149185f9e629e519b64bc27d112a46127a54c769550f9474a493109590a6d888a3222242d01604444d712550c534ad29e4bcc711329a32c549c61f228e2b47694129a344988f3246c09de0549672aa50d8136c214ab2465ec95888ab24c422295a323bc978e32768f88893f27a1a28f8f927653ca3842ab225442c33c688bd444aa93d23a2b4518cb44c604d725e7d84944955127a40491851a262542a4bd604aa84aa92514a0847ca92225592f0d28384742482497d404990492264ece128e092224db0812841244488f1e65c8448493442244094e1c26393119938c1240d236c638d1665113ec33c6388e9027c84c9010af3cc538859f625e7c87c99e2026b85c86191e5089b8c717a344a98f9384988e31312b4791591414442f96115a284a18cb22659c718fb2624943ec89a7a24a3ed4911319e7cb021674647994327a47ca692507d9b61f67c92b06d47c3ecd112f2bc3ecc70ed35d11141224988798d74043e43ba4638c5e4ac8ed111534a28771a24048f95517e4dc4493d0ed4ad13214112858d729a4744f92323e38c3e4ed27a24c539522322745693d23e534689313bc126a4863a9a10a094a511f2f41467ca82554a285ea7a274449011528386892b0d2684a68495113848e95511123ab090111148c3ec9595547c24aa4a621e62166393736c4fc9590144c2ce4ca82202448ef149149494a694329e1f6b09310b25548091d1de7c8e3052a4a5c86d8f310b4bc3ccef26e47c808e30cf44d191856f))
(k 9 32 0x33c4f879a9e29cac8aca7e4643028390b2fc6ba52152268385252442a5611a21f2a0894aca2747684a4acb028088ca3e2869887088119e2f4839412543cc92a7a19142d2f0e1089a0e4bc10a898930d62fc5388e35c16a5212636c4d0e15844a4bd0e14644e849aca2926448c9221027687ca8247c42d310db34417ea09292b280880a7a10733c7984a52f0f95650b1de29c7189312a2fc268899b6102a49230e1464564508e2232135611194046891f1812fea08979da20298880a7a27ade20e1f24487c89a504505011263444e892a62204a19651963b444c7d90b4a42166ba5e2169ea9608f44c22694a0e4dc495191ae47c9e931202226568ed1965d87082594f42c899470f930c578d71de222839010f91f642c6b8ef18c6582ca4a1f25e89f33ca98931c642c598a72ce5b4a295515a32c9289e97e474489310bf4643e4ef12941c3e4951120b34a4a109f404384d717d52444c809a24286d8b32ce2b44bcfb28e5546b888a5634457879a02222838569011ae30c8e93b47c718ef04accf1a22b5470f93bc8f8bf44d4b0f90cf17a478711a22cc4a8bb9b62aca78e309f3cc4951f0b32b43b5671de1f2838888ef20e2fca50fb1e641c5594e32c4f4d72ed51)))
(br 84
(k 9 29 0xd117e65c35a0a17e8384f9762cc2ecbd1254ac2ecab0bd176bb96712e4dc20e7c9ae1de718c71311de1c2aca3e3b43cc47cbf4044946b9f61b6204508d10ef4a4809070c713e5591f44c2e4494c717e2525e89527a4d482840a6224a3e463a321c24e8709661c22044893d2622cc4650535417a4a4d715c4fc29cb348c2fc929b624641cbb083a5231c8c94f26e254ab05fa5254cb093712f3e4558bd26a2ec8c90529a3cc9193e25241d01070ab27683590717a20c3846a8be4945586393e9587c88c91e4a4808b319613a5f88315615a5da2685832ca711931c6d85c9de534388c097a3eca192f0c728431d611071428f87d86a98e9888f8cb34431d010fb2ec48ced24c3e44d4a68bd31c53891a0213a4f8809352fc4bc9da921c231ce31073cc7d8355052be2e479a562026b870a6e20a31c58c8388f2761c26b94f14e1a44c8b317611e5f8d542c31d131651765e8b90d717e4147993a17e71a4a2c22f4ef14d27e17a565254c44c489a3e14e2c2be9651c626a35c2452513229c5da161b63ccbf32a1de2fd0516520aa48978b315a2447c98b1764dc779133b431d012b227e98863a8625e8fa32ae91d10b2264acb388f2be4dca494f32c5e8f923228c414ab31c578d71da36c7782cd0b11e27c578ab0c744cd51131263b4519371b68089b8d4a324a44c4ef1613e44a4cb10b4ac508d13cc2fc7c92b1ae4dc6384f4d713e17ea7a161e69884795692836c27cc7196898bf1ae3cd4303e54715659c6aa2654ce31310c73e4898a7132524499431e62bc688e120a7d86d8ed1722944c9591a24f49a89ba6229a899671c63ec92a3e216264414ab1223845e8b093524ca4849a0220abb91f41d69)
(br 162
(br 66
(k 9 31 0x5742e52b13e48ca894d2862cd051967c85ca4a18141cd10d136c4a4ef0f34bcbf8e310516629e26459a523025fa261723449112b2546b8345051ae44c9595d47c5744a5130ab41c798d740441c51cc712528e899551233bc6b97f1a15843bd5109f4046891f1c6254a10b910b384978fb23e41c6b8c71de2cc5095a22638a809514f44043e5051a29886a89b9e647c8090b0a72ac354b30d532c51cc72c21122e9251ae8c8c744c9f8db20a3cc618ad14e35c5f82b4811e65c894b2222648880aba1b308e929c22267787c89d1dab08599a22262cc5ca562024a88090747c4053d03844742c959011da36c4a9371ae5fc9e8ef1a2a482e50717e4dca38db11f3cc41cd129a35cb08d51de5fd4107ca0a988899c60ef41c858ab2a633c6d8b313e2449e9411c64c48fa460bf3549497d1f22cc20a6a9de1745586a98e494a18d74656f0a3a26254919370f931c8c892a16554a188597e3cc464d71131e68087c99622659831cf94bc4643e5053bc28431d010f92465c8bf1de8388f92924a44cd152c50c5c838a0e25229c5f8db166494a4a164dc8082250124a8f9311c21f2488cb0db1c25688988f9124a83e4c32263bc928e113e50c688cb4ac3e45050748c3bc8fa3202e9f2234bf9612be48c7d937494a891f2863848093112a508768bf35cbb)
(k 9 21 0x708449f24644eccb23e2fc6888c9728f9192263b44c8db11950c41cf910735c2ac829e634447d3101ea26948948f34bc6588c8e114e4a468a46a585c83d2fa32c4f8ad2627148f8d5232544d0a4a23e3cc42d070c732c9788c9ae1f66d8ef0d533c4bc658db2fc32c839a21a29286190715a5087989911e20c569132e442c2fd192262b46d8b31de25e41d1f11923c44ccb52c971dc8f9130db494a093124629c568598712e442ce126e226688d70cf2fc1a2929de1c265883849a0a1dc9894711e2845c8cb1a22b49491324658492a7e19e23e7994324a32c5f87d464bb11914d3e46a94925647c5048c97217a92847d012162647d880a2613a7c88ca623bc2f4a114d19659819e79947464b90c74bc0ac899194ac2261e883a3e6886791916629c5f8ef1a247c0ad074954b0711f6264928db0992b42168c9c23bc8f87c9aa1725086a9da2169e88394313e3cc6aa0220e5447c844a2636ca49a219e4948ca624b87c9052462fc8c91f06aa3e808d71961f651c9292323e83882972262414709a221623e7d8ed232499764884f))
(br 168
(br 78
(k 9 21 0xcf20e47c5f87c9352325c841cd14942fcad04a986186899561a265844cb91e63842e51112a4c48c9011052624649488c9de7c88392535c344cb0f92e44a8db33c4789323e2327786d91a0ea3b87c9021725f8b28f934442c679661de2ccd70b332c610f91aa42c51cf309541c6b8ef24a344658bf125232444b925d8110121644c2b50720a23e41d110a549414a35cf91c430c708d11664943bcb907716651d110c30e24487a23e2ccd51371ae658708f92322229288c9de35c44cbf1a241c51d050b3404344cb21441c6b92b24a36c8f8ef17e2e4688508b340435cab15a1aa448cb0f91727092eae84accf25e36c598678d11668585f92e24a6b84dcf93bc80880a0a47c2fce310b3ec445071111861f28987d9b63bc2e4bf1a235c2fd01166578558f332d4b105107444858ad24a22642cdb0f923c1e4a70b92fc2fd371432cc6744a5253443e48f9053bc5248593126a404959051de768678ef2168c8858f30cf23e4dd1109f4ac9e9071111ac33cb31293447786a8f34945683cc898f928e3bd9d36c464898ad254122888bf24a76a7e13e658928bf35cbb)
(k 9 23 0x6344f8f229c1ea224c470847cab1647187092a17a448850bd2e4528979f21728388c9de06d2f41e8a51aa4d4614850f32e47d88929225498888905226708888d53e42567ca0e23277b020b499e35cbd15e41c77901166508a08b926a2267c94924a6888c8889722267789f1114d44450524a166658d50f9384989010e12545085f88397268844ca99370f4558d51192e47787903d09f44cf906147cbd05ea225e4838f91de284464b910523e6886b8bf2cc975744442b4fb20e44c33d0b0db5e49886ba0206d9c217a888f25f8888a3a6e47c7ca321962263ecbd38c36c978610f33e4838929a23bcb912f16747c4b8ef20232c6b966a58828959530f49889e9ae4743281ea3e2fc4dc7909b87a8c8cb0e1222b08468ad0bf1d4b903d03d3e4d503d1f27787986791e42c5f8d712615e558cb12a41c4c4d506a9b62fcb90bd156568da1f213e8c8b30b32e4688a11262b45288c8f91ae33cab57420e888891f22946a85692a2fc23c32a32428a18ef38cbb))
(k 9 25 0xa08ac9074d49293120a5a45989719e31c7d833c4f4bb10729e51cc714741442cb310536c98a4a504809433e441c33d05097354519371da53ca18f313236c7d8d74ac4d483937102594639750d126a4c463a8233c5993b25e4f47d92547c47ce302ecad89341cf93bc2b68381325190517e33d07494b90cf0c3156929052c632c95820c6a98e708384c720e9e8b196620e4d4a094313e3b49589516632c6897620e568b0aaa14641d010929a25f880a3e26a1052765da4a354979de1aa3b53744cb918618ea18499f632c31c4c94e56c44cbf04fa4a568c70d24b9532963e4ad8a710ab4851ccf634594a385fa5ea48b195f2d266cbc96d2e6634a1ab212544cbb0bf4040f931ca3afe28e5c9592761652e46196d196b18a39761f2809772b65254104895b44d3d13d07136c498c317e2ed311672922fea38a7172226659531132ce2e56b13228c14e57c3f8db31cd38ab17650d594ac2fc639c620258c5d9791723e4ad8d148c5dccb9e618e0e325c9f09f3ec03a27cc71766349599e5dc62ca98c33cc24469cf329c29d2347c3e46a89788f12e25e4c9861f27990512f3843b85c8851fc1fd23068956658479761f2414cf0619a25fa0e88855860cbf2028596b1c250cd38e3023d473e48584493e2047085993228e718bf12a6783ba461f258ca3111246bb885a6e132384cb0ad15633c6189b29e2eca711328e50d2b0f926e29c959e60f327d1f1651462fc809ae1f26041769aac23b42457d2b230c988ad3bd19)))))))))))),
(br 99
(br 138
(br 96
(br 118
(k 8 29 0x11d26c4844d88f2dc1527192649c3ed470932f43ed175145b91d28e4ecaf95b2c25945392d24a4dcaa8b92729789ca0e0b915e25c8b8813ec739a22863ec9595f29e49c9d8719ce45c5eaf609110223d113bc18635a66126484b895f28e3ed67125292858858530d659c484412f64cc498e727c524b889f11e6489d8a49211ce204c32223bc5e89316638c4ec8892d1221c497a165181125792f38c4d8392c24ac2487d13a29c29c690c32e4204a91212f452d470969c65189799245c5b89f12f17a8393b38439c524ef29e2b2958b70ad2ca24c7088f29e2ccc189b23a57c4ad0b24e4dc5b8911432569c85eace888ac91d56c4f87094345c2cea192b09b5fc5998f22e17a8588f1a25ec9fa5e296a393b21c2744b88711e20c688b30935249093928e27c4d93b26641cbf)
(k 9 26 0x7389b29257c259250e35649893648420d272be5c450d2545c2cca1a5624a5187394311d21c388752be4ad3901ad1d192619ae27239c689012561d44092744c4f89592117a5b84e4649ce49c8b9492869d89791309b4850709d9310554bd484b2a2ea19790694c92ce4ecaca86a4826d594e4b89253ec4bc9ca8e3bc2caa18a194727aa48ca97b5643489f0b324cb88539172fc5b8254c94bc5c85e9121862e8d110e858538e313f29657c6ba5e51ca789f1254e477a320854e48b819c42a723a8550d249c5490b5840ae6194725e186296718539ae0b2ac8b542c30c9b1de08f18c6497a093215390bd1262045995f0ea4184da2e1862744d8910a257c8b8718ba1d4498d21dc53c284248bd12a204568a3202274274b51ae33a2ccc191f16a51c51901126a9885881292b28719926193b1a24388589d10628c908648ea0ea9c8932dc30c858c927c174af94f16627c518b512618c51c95a16292688718ea2166493322e73821d490d620c4095513e1a45ea4e0ea21c8585f4c30c3484ef13e1dc4892717e5ca2229224c4f8fb24a41c689612f24e4b689b14942c17aa4a22464cb11f23a14e2bc548d620c5a8bf09b28ca28979ce1cea58909ae56c2b2619532be39ca595b24e5152b11328692889a8e22617a978a315256ca385329629695a661464cca3ace2267789983bca352c9b877a8e2f4648b08ba27c4792b12a44459cd70d724c3bcbf0c34bd0b095926a78b0a2e05324c8584b0ea1ce5e8aca721469292f10b51c42d1115e1268399625e1ac2aa5c92f0aa4ac3a89311e25429c3191d1125789d12e2f4a298625652ce708308530cb50e718621c7d11153c50c9fa2e11726c3a8810965ec8e897a961ce4992b56c22e5499613613a4393f12a28ca58a5a224dc8ea1609b4bc358bf15228c6491711732d3338ce1))
(br 87
(k 8 26 0x50d2b18613649c4bd2b2422e4448ea5acb287113e3068989312f23c5b86197a13683897835a0e708d71de26216e909f601845ca7250a4241c5e85099228616e56ca99f65ac5c8e720e49cd115a18698820d3920e18ca91134bc498549660d13253329229670a3a0ed49428ccf0e127c6185d0cf2843b4ad0e1404474930e27180c22e87511aac9431461844e88d1592cc5910727ca115a24c5e85102c89f6d4910e249c4d9491251da49c708932be41c7793f11e2d48b97212a27c4d9a22dc28c5f86724e1dc478870c630cc90c91812dc13eafa7203926cb28c933c172c19531c42c89f9867da220c939ca18568a74bc3248f0d13b470917143445470b711145ccb)
(br 159
(k 9 32 0x2321724043b4c923257c9995a242be8712ca24c5247691e15a5d897ae21daac861a76202898475132dc484b89de0c34846894b32a524b09012661a29da0e0bd4bc4ecb720e95889a8e1432ca565173ec33c568b28ed3222e468959362979612928585b8bd2025946899612526c44c538bd172464c193126e47ca58aca866187399645c438659ae266a38bb0c313944ccf09ca0e5f45d8cf4ec51c30d073bc4cc49a162c22fa3b5252164744993938c25e7186d17644c9d8c59961866b89316e57c439471de479c22723ec4c50b2c219e999530bbaca1cea484692a1226586893b17a858b29c2a589db0629257c8598326654ca19171022753d0872728082564ed392e2184498692fa428551f632c568711025844ea422725f85a8fb05b8d22a83492e29c3ec6719916a29d0b0952424e8838b7136408b33844690714e23c4b89f2a634e9d9d12660c44985513642c328711023ec4e9612fa6048517e1661650129232d590aca564744f91728e57ca98ac8cf3ec2f47115a1c283867b0620e9d89596e59c21d0b1871074ad3d057d2b33c7090b4bc998bf2e40752144688f2cc5e89314e3842ccb70fb21c24c5b8ad14e6186655f2e25d8bf32511)
(br 101
(k 7 27 0x11a1cc898530c21f499822e42921274932a42a8899761d4cc9392222f42e92517e28ce10e20e74442f42f4e11263392f2442f51911747439cd109d2223ec6888d20e5b84ec9c92529e50ca385d384248892922d45689523224c3a8710a92452d)
(br 150
(k 8 27 0xbf28630cac94716633cc8885a7a3ec5b91349423c316478e74645c889a721425b89c9a297867849a5e1c46b84a9ce9d8738e11de204b590b2868e8ef1ce2447694f2a62e45b919384b69712aa4f4ac89d885a32978709a21ce38c7da7233e4c4508912160b6ad8fb2e24ec99a3a1ce29e584e11862849c8d70a93bc4a8d11434746544e49294f3849d9724ac7d88593b4c56f0a9a324e4b59591ce53d8110b0d13b47d8c32b2a48205191724e9462264ed0702dd392f297871ae28083b54925e1c4a39312764cc7d89523a8b864898a92404c88b9122584ad)
(k 9 41 0x1c60e3385250b32dc839490b91925651115a2165f841d3d14e0856a52f0e31c4b3861a2610aad89515a2fc42c889662d64ec549191ce5844d95b2164989792517e2cc4d8fb23c6a4b495d2dc5648e94f2222d6a39432b657c7d93b4e427c498a4b5233c9d84f9f611d26c958cf1f68998f0ad2be53ca191316e59856ab61c65f87d91e41c4ec4bd0b1f657ca190730c1364c46430cb71122e49288f20e524a79730c34ec9c87110644c24ca92b60c33246887d0967d9670a71362865dcad11e33ce30ad0ba2dc4a96613e5f8b60b311139c9d89f12f26c9c895106428930952f424c8f0aca2242c4698656c50cb994f29257c418fb1664ec6195a1c28387391d44c56c9793729e4ecb717e39843850d1111138c2e9614f48c85b89ea229c885ace21656888a0e2fc4745ba2621644c83a5ebd83843b8d223c3389f10623420c6d2e4718ac8a24cd110c21214456908d2ba5091317e2fa4a8a90564b94445fa0e28c484ad24a16e3ec2dc484e12e4928c31d44949ea160951a42dd2f17e28c7d8c324a98847829d11186514bc9132b228c6b9c2b8844c691074bc92aca1860ef30cb916424c711112440ef384b494527a5c90724a1c4d10691c22a501056986172428a311e53c80a92095a22349491527385185915a1c45b92117e44c5490220e4bc429120e719e584d1051b5a478cca4a2b45b8618932aa839a13220da348952d2514908928e32ce5646b8b317e2544d8e726624c5c90b27641ca90e34bc41c909121a2b88978b720e444e10aea22489da0e12761c2a18925c4428910e22b4549254649d))))))
(br 144
(br 113
(br 112
(k 8 31 0x9b1062749a8612da1944b88d2a41851711b1d420c6908d2241f4811172fc2151111629211b23452d2f12721ca911639c8f23a1364a84a88f272494af0ed0c613e4e94e12d2a4930564958a321428d2521c538930856c424a42a7210a7384593e5c8928a314e6781264e84e949444654af2264e48524a254c307907a5148888b2b60c49f8af23e154a38892f427c2148d0c24449a8a30895e45f8af0894942a4bd12a24c8e830a7265832a44c968a92921dc9590a45c40a3627c678bd13a12e9296a0792728d88114e33c4b9252222244388d0ea28c5d18312a13c5194f11254c3e8c19261da2b84b93928a2759912f6bc1f5250ca1265c857939152494e70932d418356ca92de32c938bf116664194b545c0fa3b4a31d439d2b09b09a0f43a8b51465e82d8959264e4a709d09d0af3b4850b525452c890b925c3e8750b513c2bcbd029ad65392b30cc1)
(k 9 33 0x29c79031a224d4a1a7a5643e9a70ea6084d97a1cc2bc8f30c518cb1792b42684d88519628c60c552244444781514621c6109b17a32cb51b5027a6a609111968b8215172e432c4196311e2bc5186349c2f43a8b88c22d42f4c11c44748893e2e23049e95913923c3a8890a22d4929de2224e8778274c34444f89b14632cad947102828428ad2f22244785d14632c8d13546446c45c8712628c6093915e4bca90a90c31968b89d10a1e46095913e1d5010a11110ea3c92d28a15d444852e2272ac81d4a12f424ca311110a82888a7a20a9289510527450c8d0894045a91933c1125193d13a474349830c651c8886196645c28cb90a316618c9313926c5b4cf13e10a4684d97a1350853bc4d88d0e26187d08b53c22ca302e9866795d11118220ca7a2e1465e9421462e49291d2922545e9a14141825e85e9862344f90523c17a609252d42751909aa2e146829522221729ea5612627c2f4b524a6584587514221c2f5432725646795d11711e6185496a2da42a0273856827c4d95a68462daf20a4b42b4469632969782994e20c2ed3909f2bc2b83892627e95845c9311e17c3e88120a21ca38892724d51b2a44ac4685490e1d42e89f39c236548932a60ae8288b0aa2bc4e9462a65c4c30ad11946c2a4a324a28ea28730622bc5a88b0aa174bd23a44428c1c450c3488918c5392b24c4b8959de51c1bd4d54b10a10e578c1a722d47d92b0e26183889a8c65e8439362de8b88b8e749c26c1ac328c61f429c751462f49a87113a2057105e90e1ac25c6913514b46ce70a7102564a987d1064ac44947214569526083594333ced))
(br 125
(k 9 29 0x9a82ec15cb750c658af09d28a839f21429c84d4c329c2ec871112d429c5e85b9128e92d2920bd23a5b97714617683925272548539823442dc2942a68e9173065b85aab215a3c84b0854fc57c5b91d27cbc85ba5a20e4e97620e5c8d118218253ab610e50c5b88925a9d89a9110f91d49c84e8f914e224619452a6af8619a23040ca5b95216e3e53b24a0b7444bd24e8f8284b708526c9f9492e24e44a8c194a5b45e8205532b4b083aa2223450c8893a27e2a68eaf20a1aa62945e9424453d0a9a726885b85ba3a9d84e4aea22272a98a1ab62de5288d28a2225e9591c43447c9111362cca496f45c445250f94d44ec8893d28a49496a3e6785e89513a2b44090627c5994914e5bc2ba2e14c3988b1861432a48f8a714a9d89d9461462a45393b4e45b48ea2223a16eaf8a50ea2f44385ba2e5e45d93614646c8d11d0b73049d8ac94647c57c9c85b8b2174b0a226885b93933c4749da4e15211f1462cd832dc9d8810aa1e45e8c319e9a80465294f60cd7861af24f4b788da722768f82787215c22c4188d08d9062cca915e2742b96e102224d78bb23a4f85ab320e229465050d3530c9e89b2b62dc549592ee5184694e2762dcbd13926a25ccf08113923e4fcad15d2745e8b516e889f216e2a46191f14a33c9a92b09f29c2a4bd494ed)
(br 115
(k 9 26 0x4e93e26d430ee1cc30c5b8cb20c9f976306b98c114619ea988f16608ecc861ada58c50d4b1891aa3e49c93b44c1a26583888e95f4446094726a34543060a363288e8b329e3e4870bb11146c6088b296a988d8ea09d50d3b0d11766a8888791aa53ca98754e41a2518b333c34413ab69862d5130b88c32744589b17646d250bb0cb46c6885530e58ca58c129e44c4f4f44ec51d1b18652c6088f2265e89d8932a62252b10e3844ac970b91432dcf912a4d446d0514a6189f0834ec5e89a8bd16a3e8418c33422f48b0732a42dcb308b0e120c59888a564ec448a913e2f4c10bb53c11b24c0ec9d30c3585b05653c4586517a4782dd5f116414609a21122ec5ea4a1766a864c4b9861f45e93d2b252cd7850d6b62c678d10c3444158b591b2764148889311a254678d517a1dc54b4222c2a48329e2cca30529862765b861a6a23c6844ec5705620ca324a2f428ccf1aa10659a268f8898224710931e44389f0965a87514254c418b32ba2962dc4d8a4a5e6185e9820cb44cc58af292458418cb2ec32cd1050cb58b53e4609968b82fa0a0b322cd508b2a64bd2b4041828d8531de20c4989f15e5241de13c5b85f2363064788315e61835b5e194304bd0c124c304b513ea189c95214713b3bca92ec23620c4a89f1268f91613a2a651d1b26c50d4f0811825988892f1362ecca91909b344a4a5616e12e6088514b2cc458a31f253c548d5404ed)
(br 119
(k 8 31 0x1393e48392522218ca597714657c8d846cb596e3451d20a13a6a8b30afa3628c6a88923a2043c9491523e4ac9053b4538384444768768a15dc8c88923a5b8b0ada0e12dc5d0e14e4445051665d814f60c852b65d9473e41da7c8e211d3851303b51f2cc870bb2b4444c114e22629cd54ec47c4ecf918263cbb85d85d96f2968887ca7a344448a30b53045790760c5b49dabe20e5b51309d89a93a8f9c226c4949e84995f1c29a89b66423e7c8ea0bb47c4f11f2966a850d6d0b7a861c8231365ddaf08fa7695847ce11474445298f0ae4d44489b24a14c8394e16b4ed0514714629d1d0aea3e16aa595d60cb58731c22de6887c9120a31ad5f0a50e44ecb71261c42145702351c3044f16b16c294568d12ed430f93544d8aca56286275492320935b49da722565b5af11166444452d3b29c305253b4c3)
(br 107
(k 8 27 0x8d92d3b4658659c21c493a760e117a8d85a4d51c25d87514324c3848945c039976548bd354838cb4d41532ed3b46446ca70ed4ac24d1f0d52844ed0511f0cb4ed110a73041ac3b9965285317a62c3988305da765489713628c598a115e1464e86594e57c8f88120e58ca59f22369784389a8f910a35476a2e28482a0223e17620e12621c2310625c478b311f0e44d99904d8f221d3d023284f916d45c5a92f50c18c4da3627ad789e8892f41e45092f13c13b2d48e9da20a4e93525e41c6a9c22363b4a70a32223552b07923213c5e8ad16a4e424c7511e18c4d89a94e5244e489304304a59072365dcaf89b16a29697905404c3)
(k 9 32 0x2dc9ea362b23e55f1022e49f96f11217a3187520a0ba70961097304154a74d4928b511f4e4b194926e44457d3d1054acc313d2224148d8e126c46c28c9eaa6ad88f93d52c4d48291132c4f4405831012b66a92b0611022e43c8c12b65149287d1c25ea2616e1f46892d2c65acb78cb13e52c89a3a12b4152f09fa5e1462cc3b89713e16a2e91f4ec50c532c218c39897a961661769da722563885a91725e4981a5892ee4747c96125e51cc1895a7e52cc38630aa2bcb1a22222538ae8254568f2404bb23e4649291714e204d512f59c28d37050a0a4448093641c2228f8b32720b1ade708a11362b28093d25a9589da322d4172418f920e2d2d7856a2e2224e88f9da10a3b4d109d1692e4e1056a0ecc83891114a25c4a8af0ba284688e14d41da3e4ad1163450113b0e12ecd50a115a4ec9b94b23e294808af1365e83b44497626c5783b2021c85a5114ac4d44049b4bc4ad250b69073e4ac93b25e4745b53509560c1ac1c8bb2564651f06113c204bd09b294a311115a3542789d2cc0e2888a524a384978b317a41cb550cc303849d30e514c327e58c9694715e2cc4e452cf91c21a42983ca3249c409aa12d384850ad1ac4f4a385330e11a9da3a15ead87c9072d424c7c89c9c25b8474c315e2ccbe895172384328bd2e2574b594713a2b45b9361c29292b44ccf))))))
(br 156
(br 96
(br 113
(k 8 24 0xea4f4928711520e4808890b392f2f44bce129a60cb89271de4d4ed25625e13617a979da51426c8eaee2924b54d035a3a4bcb511617a4bc8088927a1c45493551c52c1f52f23e22c989475e412a4d99226a474809111c251c8c90e1c28988e8e12b632c9591b08e1c54f24c7d9331110888c9254508ad28615a284870fab294d1163bc2e4318850634742154d4f44f49791929a22ca48571ded084d912136465010e11d4664598969252a6474a595e29c21cbd1832b423c5249b4bced0e129a0ce3591312a99844c631de385350ad1c4c314223c8710632cad8b51165345e83b4ac8790fa2d49a8d6778319922b44d47125e11e9385789a4644bca903938415ca687d2661aca31110c33849a847952464930418319527688991630c4989a9921dc5a835a4e2e421c548ef28c6585088b0e21945c9711a4890b91223843e8470c6214938438392bc598a10a11de618389261922845c8af0fa2cd331d4e7)
(k 9 29 0xbc9ce4988389e85d10a13535c3910514e4d86313515cb0a664b42dc3890747c459861ce2695b09694629c59a3611939c4cd070c665a6649986254268571521f4688a71462f4a796b13620a8395b0c346c4f81f49332d010cb23e448518bd11b18c43845a7a4145b89f35418639c658549c22f48289f29a998b74742962cc6498517a6b8cb25e4144f8d11aa126514268d113e5ecb88712b23851f1ce4ad3b1331964ed47024ce74d44cd4706b21c6497108b47c9d92f1a24945a84149310147c6a98613524c5ba3a26c1ce8099626670a2627625447c8910e77830ca716e7d8a685b89393e24ea69350fc0d8ac8a938428c2a4693bc2dc5111d2362d430c9b15209f1ac9998306d28c9d88e9522b4fb09f5b44887794e31846c792f44ed2f06186d1368d88ea7a4bc549262fc30c30c851522dd0513520a56c9d90e1862868f8b528e4cc30c6324e2a43495b25e414a789f25624ce712b16e4741c8b50ca2443486308f30c8d89b1f62fc518ad14e599da1163245b93d2a64ec978bd05b89f4048f9863548884f9c21a24a8fb24e3bc4ac438e71de1f4418bd17e244ed0e71da56822d352764bc8892b1f630c8e8128831722dc1a88f17e1f43c94d24e76818ced1721644a9494f44ccef0ed1149285b860d3523a4bd071de44c9e9274b439c9d93324e46ca691123a3ed1f0b912a7094605723e838fb13e2beb593d202444a392f17e56c459272365389989e9266584749892d24a3449d92b39c978c312a2dc29d1f10e26a808539162fc938cb2cc75))
(br 150
(br 93
(k 8 20 0x26a20e9d850d072a62cc9bb0632c6b89a8acb067d82b6838d74ecbf0adb068d85349f38d83186354498c919e244709312d646ca18ac9c6a38448ac9f28f89a8fb19e144b791f14238ca3af22621c64891f26a384a39ce26a5344a8510d235c958cf2be8088e828ce746c404951ae0e73b4e30e727c6a8739f247c30cfb021ce346c568d51424c47c8931ce3bd470319f6678739962a64d473ab220241c73a561de5face1c22f25b9351861967191f20226a2a4d544c34439c689370d22d4498d52a45c8911474c4679611424053d)
(br 183
(k 7 27 0xb67da3a27a7c89e9664648098b33656ca68a3192384bb9352be2fcb583ecb599e898bd91339c5ac4751347c47c23d1324c574bc852a024f46a9354bc2b2769134ec5388099612f2a651897a3a5b4539830d64d429ccf16a62ca38c311d135404ad2f61ce928709963ece30808e34d433ced19635c7d9072ee4f52b)
(br 18
(k 8 21 0xa123e404a69351de584584c91013848c8950e12e43851d2f20a3384389da172254509a223ced19222623cb319e4ec958bf24a41c7d8599f2284294ad1960ca284e1244284488a719651c709193545b851848972224539310b72847084891f39c2445c90733c2852b0d11428985c88914e2cc4d8c3142254929c6146808cb101292584bc8e32322e46491d2b46d11b0e11da57c938b72f63452f27632c3b4d50c323e224659010a14f5430cf23e4f471a261da3851d1f611b284284fb14a3b4e886515a324f90a74ac8508d9c2284988d136a6846250112f4741a51312a2fc4bd3d0ed5e4b5)
(k 9 25 0x47c33c56ced3ec44c9307699e598899361b51263e4a195316c76ace1f241d010c351c474929c61c63444ecc34bc38c44d0132c0ea898569c65f8a382cc5b9f27d89319266ce18e722657c958cb4f4194e31da18c3a8d52be2dca18d123ead8a719e66c29a76a5610e24c4b11d26c7c8ad9834ec276c19f62026581daada5e3ed3d28c60c3ed472b63248f8b334239c49867a2638c65889a021833ed3d0679472622443a89f1967d85d0f241c618a72022b429d672d67c8cb95b2ee5652b0f92fc5752f1794ed7b11f1352be47465b061ce7194920253c60d530fb51c405132762021ae76a5e1265f876a562024bca70ed25e3453d46c1466783ca4e47c3e4b70cf25e4eca39ce15a5c91911f4d4718711a716a8084d8a32762e4599611c63eced0cf202a68294d112a1a43891d5c4344319aa25e4ac9d9472261428d9251a2324528cb0791f4678691aa2dce107a19e23e6189da8e4bc3a8b312614271931232186709010892029a88f93d3e4404a706a96e4d4284f93ec254cb1354ac6d0a18b72328e8e127a2867c877a762769788d93b3b42e4650a51f2808a387c8ef1c61a273a361f2a187c9f656441d1357433c808809c219e768f914e4ec6b8b70b7286838718e132c344fb05ba3650c8993b14212a328b91c451cef61c3b52b215c9))))
(br 141
(br 115
(k 8 30 0xc7946898771966cca995f11e4c48884b18617c9d9774cc4389b0a9ab69288b09aa26146c193b47c47c888cb2d428699861a3e445472962266852f12b2924c45e8712863bc9a848a32146928b28a31f415e61af21924d4a195a24a24a4289309a244b913126a24c1f56510e5489296a7186191d16a534a295b2a62a497888a66494828a1a622dc77a7a1222ec5092516a0ad47c1868f9422ec4692f3e44d54b1912e49e9122be688388a90a32e424c779222be689331862862f83ca56085244568a52662863bca309b21c6b0f92f4222a191e4ec444d09331a22d4cf9471162dc4986b28a4ed1f10615e28d8311928a97824c389722e2648a929a4d4e30e3414ed)
(k 9 35 0x5c4a957449911172324538b52924ccb8a5e494988a10ed4145754326a20a26ca497114e518fb0a18a959cb297727e534b893517a2d482a3a222af8a291a3bc8388e9331662ec5a9430a3202146414259352a45a88f3222cc2e9da5c48c851a224bc7daa634451c5d93314e40444ca317e414979f21722a45f95d2262d4528bd27e4d4b287693529a594a295d1a2464928f90a34cc44d011164455309f92628caf97724a2ed0509b4bc8f9c21da1f6648bd20a494a98b52b428e548ad20a2f45f99115e294998a70c644451919262344709010ae5dc5992f3543848299628e60cc997322627a3bc5094f15b44d531661da4757713d24c444e10e123a595071651a280876a6a176658468bb22682883870a968f92f2dc0a732452a5e5b4d394d03ea5e5e8d112f12f18c4193326247ce111a176a9851ce11da2f44191f26a1de388a92e64cc468a519c3125488892f384988b91a23249988d2a64789795a26a5b85d9f21da6a95f5ac2ec3e40f95cd332c257ca9a0e474458a72ca5dc5b81e4488a71f24fc5a8ef41ced2325c49891124c598cb11f21c979474ec60c5d8b517a4bcad8a12a6414708ada024947d9ae2ba26c12a21c5e92f38ce123e1d45c8284e31c423c6b9713b415d50c4d8ad38c3a92f1da13cc90c923410e4c4b8a86172a99f6172538308ed4d410a708d51465c48f88d27a1c4b6a2623aaf85c84da6616a584ed23e8385a86b8b5384af8ad22620a8396140438c4acc91728c83b50122441c9a88514e404979711c268854c8e93b0da4145393519257d071da2664294710e52c8f9f20f94443a89323a3849d91320a4d4b89652d64bca39012dcc3))
(br 159
(br 66
(k 9 26 0x4f4a73065b4c30e344c7d87d93e40438ccb04d9868384d96e1da404e71430875ac9795f16e3eccf0c324a47433d3125e2fc808ea15a6192527a539431522e4598770a620c6d5130a52241746320220a7384d8a71524044788d1ac44c6196e1ce658bf0c45dc7395325e2567796d28e1ceaf8cb24a4645ec71a3a2bea1832d012224c4928d123a3288f88e9c6c189e8fb1c2494648d12f2898f20d65ac4d92b1f64448e8444c350c6595e06d2dc4bca3a262ba3069d8cf1724149295527a23ab6888a565843a98628e2567792527a4644594e1665855b1f619e50cad96b26c4bc538d1404354cb0c925e2b45c8ef23271b9222616d30d4b20a6bc4892f0c34ec1aa599191c25349da5623e53892ad61daa988989a0cf44d4711356c344890c314e54cad88925e39c76af21667d85389ea564d8958cf40444d610d532c24aa3892a0a3b4658ad38c250d10cf64c418ada8e1c6bb94331e57ca9889b0616616d3b1470b63b4c30b505c926598e31944ac30d3b29c26c5352b2bc30c92887106234af8b73062fca1882a76b589e9533ec4ec8986899e1da618fb28e186324e35ec38ccb11f28e4149589d8f95349796d17229a8c88f9a26144f476a3a4954b16b276136b691320229c7185b99639c32916308a190706530c5396b24a56ca38b312b3ec718cb1f21868e892aa623e9d86892b19e3e47d90744c50c8999d30a1c45b95d2025558311d1c2b68958e346441c719012fcbb)
(k 9 22 0x2227d91f28e60ca991d0cf44cb588f06a9f64645f9051664ac70a4a4bc2ecd71de1da29c679262763ec4bd1341c0ed4949f2963ecac94d14213e569c613b41c384e31aa3eccb0a115a444659ce30d11444cf1862fc9d9612b654ca39370ed4bc8c8e30e34149a84193d1113bc83a3e2023bc2cd1f3544d5251071aa20d1311f09f15a7188f20e1f2808809aa1869e873a2203259841c1911e44c658e324c1c4718d11ce4ec6a9da18644cfb05984a438568711a2384cf13b25613d4ac4a9054448c8bf0ef44c3eccb10541ca984fa3a18671865a4a5d8da3c85989510e27a898e70bb24cb70bd2223ec3ecf923235c7791307133c44d0708fa26094b70710779727688924a4bc8c89b1c66183b44584a0cf30d1f14e25e719c21da1867793d1ce12cad9472021ce658d71f616e678a71661da7188895a3084791f29a51cad9532ce2fc4c4f91651c2898989f61c2958ed113464718b39132b42252512b22654d012ecb5))
(br 87
(br 101
(k 2 2 0x7a4f92f)
(br 66
(k 8 21 0xe1244b6892a564bc3e84992b23e464548d514a2249e94e2d680895a9e136724d11f20e109b2a4e31a27684989296652c8e99d222222b692b12a166c285550544d3306791f2565b55f1a22a6889f61c61f25a84f4e349433ca71252cc414958f914e54d4f0b334426c5a8ad3b45b43b48b11f4ac539531f2618358469862cc2b8e48e622c2cd5b25629c719f613d3ecb59011ce1da7183ecf91aa54d130e34144152b17e2f638d2f1849f11a44c6490509635c838ef1f260c5ccfb111384528931aa1ac4acc3082a5673a66e78a387093623e224929550ea39c828cf22c9594d12b404a48c19f656c3ecf916d1535ac38d5b0ea4bc468689362029586a889a8e3e51f0709c6c18889f61f65b8c2186146498fb29d87)
(k 9 23 0x4946887d28e23c14699a0247ca786d1424a9052f4a309323c254a512f2a450c4d8a92b415a4dab60ed1b488a6a71833ce30a9222344e716c0414bd28c289224d45284f95a23ce322ced0ea22c4d88d19244453826ccf4cc2446701911a3c8930931c64796611a384c30ad1194444d94d2be324978d10e725e598c311a0cf38c4983d3842b40d0e32a52b07c99e3849288b0c26945093d12b244768a7354c317a4749595b1663e47089b0ad44c6488d0c347c538930c31222ccd512b0c327a44c24ce3172344448871b48f946778d7095986344a792514e47ca589b1da83846849c768da4449f0c223c618a529a15a549f62562f4499ce2b4256e48711b4184f92441e4d50e32568c86d2565187120e51c4795f26a25844c9b0e333c571861221225e9c2226468369521c22a4a502988e8711c24588d1f21466a88f25e146689221f4244ed0f230c8705690e24c888549aa0d66789b0cf41c46879186068898cf028c8b39c385251aa2347c92229c4d4b325e07a6883852b30c398719dade8e488711e28c529f60f24acb58e728e0f42f4e325e4644d8ad1aa4fb0e11f3ecb70ef0892dc678d123249c23ce1061a22958711332024d8a70a512b21cb30e138cb5)))
(br 195
(br 51
(k 9 35 0x30d012ee1722b4254ef16a28c978a1a3226e4bc9b0e12f4e314e16b28e3599e19e83871853a0aad8b9895986598464e31de474a390719e25829cd54ec4acd713b19e4d4c89672267d856a5656c498a73665dc2f94f2be3bc2d88728c20c4991303616c5394730c0643692f09344c9b0a322c245450ad0ac2783d1112d447c4f8932be4449791e1865981cead9c6258958c33543553b12b35c29c8f95b27633d070cf1da7d87696e0ad38c9789e9862246b8a72761268387193e14e6784d9f60e35ac4fa022dc8509451c39ce320a56c4693d1f23445b9962a42263844d91d1ce33c33d3b12b29c5b89e9de618cb11333630c8e89f1da444a496713d50c4bd2b38c28cad95f47c4ac9d9f6b788085e889a8e4745a9c629c5988e8e74bcaf8d720e1da9d89d88b33c44cb705ba767d89e8b525e23a898719f628c3eccf12f29c2d53b13b2268288b30c4ac718b332233cad8aface286b58829962549d9190e34bc41883871a3a898bf21461)
(br 91
(k 4 9 0x224958769a21767086492616a8089899e2b45e8b9)
(br 60
(k 9 26 0x389132ca5348294f2221da4453b13e54c21ce30e34946589dabe276839371362ca0d728d531aa3bc222a9a7a2b4658519362cea6870a76958838c31da978718d5061a3e38c9d9531ce2cc6aa8626ccf14725644ca692f46438c6595b276a4847d35136494548d53ec39c2ecc313d3ecac85316644c465011c22244984fa5e49439ccb09329c71838c7133cb51050ed2e44bcc91a232c32c459c21ce8c8689011da6a8fb0e70914145096128e38432d1922623c989072ec44cf90cb4954506788b069094e317a35c9d83f0713ec5988d09584619e4594309f1d45ad8f0194ec28cfb08920238845af66186189611a2f47185c9c21dc5f8b514e2b85e99615a0ea518ed19e2cc9d9191361c44f88d2560bd38ccb39c1c251851a764acaf93525e46428c8d0ba2263880c9962ccbd89b16a4984790e1862346889aa5e26c8e93104f38c41cef24a15a444518bd4ac26ccb0910ed2e5190f925e1da51876a764acad8cb19e70b921f64041da518fb38c6586b20e2b42987194e12c5ec930a72cca9056a3e4f48986923a1d48283913623c6893110e166468a91c2464415250ad39c2f4498a90bd21c4f8b91ce2a6718c91a229c30cfb28c27c35c9332cbb0891862f43eca908e4645990117e2b4779aa368718bb9494746890109b564a9870a32194af8899f20c34744d9f65342a5050619f638d3111f136278474fb2e653cad953226838cb1132d697847c709f257cb690528a47497953232614a4a761ae47c238b32b62348c8549f626c658ef29c3ec538e74944bca69051921c6bd8d132e2f6af8a6ab62f670846843a5e3b8a1a3e1da9d9134ac85)
(k 8 28 0x4f4c90ea4ecb88a5262494738d108d284448471aa3b4234988bf2267c832842ada4d84da022e22d4449312028c850983202828a708d16a28c9892523267935042a3244c829a723a35cac93523e49444430ca332e354a191f2ca4d49da561da47d071967087097a708a12861a4528a72560fc5c89b26a3e49d8bb19613e8387199e2262b82564f8e71423890e0e2568739663546b8518439f27d828c9313e32c678ad2343848993d0ae474658932d43b4828f91ae238959133bc91))))
(br 91
(k 3 2 0x2261c4444d1)
(br 101
(k 6 17 0x4445a91d25e4147c85d9261f29e8b34bc709191aa20c4f88d29e4d4a909f11a24c8e8b51f4928d139c4bd070bd35c25e4f8d50ce538fb)
(br 113
(k 8 23 0x17a33c790e28889b10e3ec3e8c31114041b45d08f1a4a1111294b09250a122298854a320871e45e83114223c3a8672b24bc8291924a224c908c8f24448083d34a1b4610793b4b88bd15249c39d3307919c21d2f222518a70bd1522945389b0ce52d2503c93331620ca49110da5c55d1847697b0ba0f4d294518633ce129a17a3245c8518739161a4a185d0c21ce478678ce1729785ea6611e538fb4440cd5529a0ef4ac9892f4144441b4792b4415450cf4949116a07915a8883c992414a69592e24c412a368bd384244709051de4c4acb4a30d1d)
(k 9 33 0x6933c7c8889da1d45e8a51923849a8e70c24948e88f17e4144991309b09b08d10e568931c239c46444c9b23c27c4b0ad16cc30c34944bc414448c914e1cc6896111a11a9a9251c244c7c85b23a47cc32968383594b2563b452c332be35c830ad56c4445a88095a20e768a514e4588f8ed14e7785684a8ad1da53ca999d1ce644c18870d249d1126a3848c91d17e2568284d4ad44c2b48391e20e9289290535cbb1e450c47c8997619e498a58a623c1e4569ae46422cef25e2fc539aa0bb54c44ce72a41da0e2619531e43a9251273548e83c95a2be488a70488d52ec5688d06220e2b46d0a62225c8a716a678af9527d815a3c88d11224c20a564448d1172959611f250c8ea0e0f292835d331ce41c9291e3543b4fb30c5491f2b60a6a0e2b47913e0b6678d10c3354b88ef24a47c7da2612626c9119c0a126260ccf0f939c778d118626ab08871e43383c87088b2545c8d133a4647383cab62a51311311630c9e95b2be4ad432e21866b82bea197653ccd9532326bc938e113339c778490ee19d11067a2697857d3513650c549f6053186489131da17c6a8b913e1da678318fa5d861a9623e2d870a4a3441ac8d07517a2488090e23a1acd70bb29c4048b1e424c618d72a61768984585b1ae1865dad60cf1e45655b1ae3bd8b0778d71e54b2e20872ed110932a5430548cf1de3441e51f44c5c8ed14e35c4883e0ed0a630c6b88d2ec4b03912229c5e8a926c13eaf8912b65c4fb0ad0bb186508c90953b46892f14e2e43b4a91f65c52b0bb0ed1f62b49f07926c258d71de1de44ce70ed12a6184f84798633c5091a1cc9786211a2e45391f1da464ad8619f62545f8ad2e22f4438a919c6d05e8c91aa4749ea2627c3d093694a30468930ad192618d70c91f430c8b0889cea78519a21867792512b29c7908b10e44453851a563bc6b8932445a88091123c33cfb0933b4b3))))))))))
(br 150
(br 128
(k 9 34 0x52946a185295a9a8a4a5e0d133c182a19ce1cea68539522ecc913311614e858a551c9e81c4609ce33c5aae228e2ba858d116a29c850d11821862d4538d1266858bb23c34433c4a8ad29a64ac218230c9e9ae14a286648b51525b8534528b527a7397132c32428d5d46c4ccbf027c71a1620ca914214aa194f1a22d46488b10b39c3489790e24c39d351ae0a350c9a97625e61851a562dc23273a261462a49795f2a61745d893196344898b746c30c978508f2214a38b533ce120e14610e5189128a15ca496316aa19370a339ca6a1653c28d3314e29ac891b2ee49c4d8a289fa1634442d3524e524a997b2362369b8a70e326c23c9f1614cd2f0b357c42c42d1b35c10e60c59a5e5f88589a9ce57cc88bf1265d9070a6a1625e41ca3182618859a52ba6044bd1b176216739272d241d3d0c914a46c5398317e20c4f8b7986a38a192f2365b8688a533c29ab38b72924652b3b429c24c5b94d0a528a534a489f50d2f2ba49ca78ed19214e5d8a69ae33c4585c52f1769e899aa621c08b50ca328e6449e8b530c4cd0712f16e8d85191b2fcf9)
(br 124
(k 9 31 0x10727651cc48512323845650b2865245991b1da2364887109d90b2866a8b314a26ca491b34446c5d8d75c4312214858f2d086195a0ad236c08911763449394f1164ed790a394d2364389d34223c22454a0e344fb16e16a39ccb2620b497150caf8a9b12554acace2368f885b622b447d912621352b27149895559c328cf15a645330d8ace24456a922dc1867791f2624dc489913542ec2a4ed53442ccb10b1965388b14d20e46c999f649c5353b61cbb5a4388810ed5cc7089dae24c48c9592ee2aab396316e49c4ed5b26e1023b49b91d20e2ed4d040a165646595b24eaf87793b24c3bc8594e14eb58af8619de2dc539192e2474ac93316624cb5a3e1861da7791f1665646592739c4cc1428f933276618d114e3b4cf02dcef29a39c9d9da22c5388da665655311b0ae2ba8f8a1ade58c578b4abe23ebc89da62286938cea662669b8c4a0e5649d60ca31a71a12843442a4d513b19e5094f0d53ec5b83c8c951c664811a1276d893310b32c2b6ae861ae29890750d3d0ef192294b590716a53c768859a2384438859ae45cbf14326a2a48c8cb16a51cb88528871665246484516e2aa7084299e2665084e8cf2ce28d6f1792b2524d11834dc09e68a860a52445092616e5aa16122768518cf1c226c389ce15542ca49671c22fc769731424dc4e8b346c24d070d749d2f)
(br 140
(k 9 30 0x44dc14bcb69613325249a8cf1661ccae8bb08110a49cc493a604216408609ce548648a92b44bd950c30c1384584815345a84287093a528938e110a1cc528a919e2ecd89810a95851d09d0d5304710e323a10e6a8a514e47c6785d0822ecd8836ad260438ae24c45e43051d1c24d4568a519e4883248b25e29c3e8b518645c658cf14a4a820460a6649cb895d29a21c5b8a7a3e2ec71853a4a22c618cf092b6a29e5349388524a116b3af21145493118635cc90c11c4304e10bb2740792245791d72464891294a30890359522cc8116a2dc5e45bca314e2b45a8b713a60897a4e1468f8ac9761592a41c654a5e38828d0b1c62ecc097125439c23ce344c13a7098616a678519790e6514b69b130a1c4678bb2e225ecc897a26294b08a9324565316843243244d13e38c3889123a294709172fc1ce609251de6542d54d0e233c488692c2294b90b790e3222a6d2847aba51cad8a9ade49d2f0e15a42be43b0204f23cbf14d27ec1823685ace30cef18139c46c5f99114e2d44a94d3064ac9dae21ce5c835c859c215ea68712ee57ca785c8a93bc318c314939c214bf2760a959ca491d1864acc895d14a4eca6ae22c2266ae95f15b3bc8e885a6a4eca7b06518a18c90812cccf1af24a152b8ab223639c438952dc166b08bb354ed)
(br 112
(k 9 27 0x4d430cc913a3bc1d50b0751a4294a913349425e4d44189d28c4397f23613f4bd1715324c4bd1d1de18b38ca295b26e25e92a164ec294498a311b2ecd70c10649462fc5399142c9d91713eb48c33b413ab39aa2dc216548549c665838c9793a1c664a2630e1da6492509d354348b533c3168595b3b4e316a20c53d1b12f4cc42d5f0ce45c9d8519862ec27d1314223c67840a9a26a3292510a2dcb90978c308514e928cb29a6649a8a6a567186194759c508a394f23c51d8309f13a13e658a112699845c792ec10e9794626e27c5388f15f18228a7188f49429a5499d2c22fccb16a1c64dd2f19d28432c7193a08921476aaa858a6a762b65ac9d8cb44c28c1464494759ccf1250e33bcbd95b2664ac9a8bb13e33c8989d47c33c8f96e0419764e8a928e5349784e99610a3a8279826a8a38a90c324aa6871a5e1166a8b73421c64786a92f17651c9d08924a8f84eaaa73ab209d12550c4bc6b38c678930b489d182858c929e2d49aace18218251a661829587393346c42cd70a69592142756716a6188b8608b5a9a2d50b28e30cca87512f49c8f08589119256ca32ec304bf08712629c719c52ee57cb599922e3244f88f14330c6b8ad88594654c6094335e30d2f0a333c4952b3b41f428c9d0a324e4f9470ba2bc5d8931163446b8bf32d490ac8c12763c852992182a486924a2dc6a8b515239ca384d23a53531)
(k 9 36 0x8e86a94e127254a195327653c438e72c28b93b2d251c304af947524a78609ce49483a7a53442d3523a14e9799909eb5a574490aa1f44d4959272b429e8b92525e292539522921464d4978951d4cc981152ac8938850d720e39c5d8e32a42085d1312b44389a16f304a1ada1864f838c93982214890238732660ea8d89f1c614e5f94f19e51c92838cbf45ca68c1a3a98820949126d087d0a221c978890e438c24e8594e5349995d25641c4a9810722eca19da44cc913d2e4124548d52940979daa499533a494c289f0e6664a695d0ed604568b930611d4c4494c11da33c4c54d25e5b57913529a3b5692262564c439d4d1721745189f1da33c3995d302ac84f91229a83992126388bb159294c88d0892a7a5e48e87114a4d5611aa2847916a0bb0c61de3048d8bb29c508af14622e498519aa53c8399216442cb913e21c25e1f5492663ec4a8b528e45c5094320e2b49d99e2ce0eaa48b928e54c4393b22e7386a9522e244851a9a27a52828c6788711645c8392f182134c947429d352263b4911592742a433cc92922ce304ed1315ac8b91308d9929e8890c939c10b3bc958a91667693d22e2fc5b91349429c6794a18642d2f13114a658608c34d433c2a53541cd1)))))
(br 162
(br 140
(k 7 21 0xc35948097f0c660ca389f17a1ce7096104998271880a9a2166b86a99e13a9287086a9de147384e70c12d4384a705c8b51e5251172f467ab217a286354873e42e4e117a3e49a94316e1de45a1645c678930ef2746a84e8f9192604a68612cc33c9a92a15a8089a9c632d4b0e32363bc6a89d1f227c24c4ed4332c5e430a4a5f8a98b09aa10273899a0238d13)
(br 128
(k 8 25 0x13d38c2895f23e5ac6a8292585173069e95f4bc1923b50b35c898bb16d0c942c6b9a72a657d1b0b8992594ac8e71da6194d08f1aa7c8af96e27c16e858ed1c647c61842a5e6786795a0b72662246a9f227c569960854bca589538439cc886aab25e4a48a91123844f8e31da4e85da0e0d21aa488499522fc39d0b1da30c24cd70e125435c870ba38c2a4ad07c93ea484a8933254b2562442e8890c96643b8c310625e5389f16e2cc6b8d51530ee2dc5985d25422c8597e5642a471a2641c659821aa67a6a09d24c5985d99633c618428ba0ba4a90717e0e4568ed2da0ce9a8711a21351ce3c95f17942c658d71aa608b4860ab23e4389072923445909f2669384e8c10f941cb70599c610ab68bb16e57c9a92733229c6a8979ae6484989fa9a11eb189d2fe5ac38c870ad3241a43b89b10e6087ca0e46c3247c8872dc19627c8520e25c4a88f24e1dc2152f10e3245b9c254a0a2e20f2ac88913e3e4b5)
(br 90
(k 6 23 0xa48be8228f91c24cd4b535791423045e870aca9887093a2921c87394d5643e4708821524380e5792e44c4d10e12542e8bf2264f476889)
(br 68
(k 6 22 0x29cc924a214468cb0c126a27c489c21825b86095a2844092712a234e10c22f41964f94e4ec2ec930fa2928b8709da3ec304b916e244a90c160c354f90d544c2ec4bcf9292304384cb11e1c4428ad2743253d)
(br 152
(k 8 25 0x1521c8cb07d24c126708c929c0e48d0391c64f8c30391265b85495a414e31ce47c4194312a32c32ce11051345b87d11630c7daca0739523e49f88d214419330a95945eb6a1c25f87391f13520a5944a9470bd12250cc18b332c5e56125e858bf0391c249c5f94d17a718fb304384649270cb0a74bc569272862dc6199f594458fb11746c4bd9123e2fda116517e5342a8bd12a3ec3e8c311a284928ad16e214414392ec1228d8bca5e53c658b712f3e42dc978e314f46c5f4539713046247c9aa12646c468e718638cb4aca8b84bcc322e8285ea8e9e81e46a92723e5849292b0f946c4795228eb49490d5284428fb16638c5b8c315a308658b73443e44892f085324a49250f26787784cc93a0a50c41897a967087c9862164a85493e4d45b8828f94f445d470e147c3bcbb0f93ec196a38c112650c9a8910e24f4e31173442668292f33c3e4bf15a4949d)
(k 9 41 0x18225e26665ac21c46a8b715a1f4508b094930c304b31f61c62e4389760a72a4d119e182354c48b31722b49114314233c5bb061222050b14d47c2e947081142644c082b2b09da41c6594d1aa2dca90ba28e3ca4a0c9584488a1097a926885d0f22e4850978ed524a58e713a2b4509471722c29a8b71aa5346109108d49442907196564c39a12862e4a9a4a184688a11ce33c478d511624c5b8429862ecad892a3612f4944595b62c4bca1ae224a4189d13341ca79550a913a564978770ba2e5490cb2165253f13547c54ca596b1761c6b1860a662dc6a95b19646c4e94f2aaa3853a762ba3bc4d54949ce15e415a10eb09470ba42c8f8794d45849a94716e32c6a94d184c19892b217eb2ad20d209338ca911a2f4384c91222b4308cf1f62cc5d94716e47c8592a1a21842149117a3047389d20e32d3d0b926e10b1524889d1722848f1ce344778cf0cf41c46d3326a15229c998931662f49e9961c2ac84e8d14ac46cb7161534568711593544bcc114747c93a0a44c274a79432ca44c5a44e9aa26a3882752709d24e56c6489b10e2344990b1c42e8a70ce23ca68851074bc6591b5845845849d45c4d45e49aa6645d8112f0c313e20c659174cc6788f16e49c46cbb17e708bd13313b1ce8990b22e33c9392f13a3849112f30276899849d35354738cb2362dc9791734429cad94b2fe2ec4596512230c9b93312f41ca78cb4f4216979732f2344a78bb2a644c32d1b5c4f9))))))
(br 180
(br 96
(br 66
(k 7 27 0x10b20a9e91d29e39c658e320e5ac5b91f13e20ada84f50b14e0e44f91d2f2928beb42564414ac93a22428e6493b3b44954d226174324768689aa32cb590716e674a999530a27c44d5540446c9291f2262749d89f16e564858d520a3447390e19659c5f95923e50c8d8e32922dc6491d30a534448ed3840d6808931713b4488a71711d4495312aa27421c690da2964954917e1dac28959275b43b51d4445b42a42ea9a49519)
(br 54
(k 8 26 0x444ac94922e4f42243e9352ce216539171493b44c4fb13135450d590cb41ca91171612a438549614444bc89d27a46cb0ada2223549994917e3b44e93d5541333b4a917a47c88a0211f4d5130859524444591323a46d050a913141476a4a152444809a23064945f9170a956470a3226a2928b8a196b36a1f4688fb2669883b5112625251d1524f4475612262aa8f8e138c6b9264446a94e6d41150129e2e45487d16e3bc458d113d47c45cfb1353b44048913a4151b0e12761265489d14e658a49011968386a88716e565250d724a32c71a32a588883a9174d4688ed2c2474584989471da59d4913150c25664a7a44c5b88ea3221638c6896117e44c9e91949427d071073ed27)
(br 78
(k 7 21 0x4c442c5ba965843d14e4c44a8bf2329a81ea7a22292826a1e8d28284c45653530a4943d1d46882e43d5243eca906a9ce41c898c30ea3ec9f0e71860a4488b913e1f48c8548e73542a48c87d122709262564cc21cc30e75245254f20226ab6861a7a0ca8b8889f6344445250999c289870a322fc30ca725c1867191b075494ed)
(br 42
(k 8 28 0x648bd22e038e71663545b887039d4f23a648d50921f6122324a71113b41ce4895a1da998d2202ac86489e9265781e9011aa4482791130c5b84489115e1228e9c22925c83849105980e738a700745c5b8d519693a960c61f43a93d1661dc8b88310e3545bb262622bcda9050754449e844a021123490b1722d86ace10d2a92534c9871324ac8a4a022029e82793d4c4248b928c27c21ca10a72f41a4ad284768b711e45c5389f06b24c618cb17a2b4688590b620c750ca202324498e22025247d0c92021c4950922ce44c6a91d2245c9595bc2224948b91d6f4384ed24e122828b792a262535012260bca161aa5f8889da404aab7a37a4a913326038279120bd13d3d111344ac8f21111263a8d522e5848e8ed0ed524d0888a0a262535010d51c6404bf226075285590e71862625ea7a3444f49512526a684c498316e3548993d2b2448b90890e33b48290b23a4c4e125c4d49287094d24a1648923a2f519)
(k 9 24 0x47cb0871a3a3b4c190522626aac9010654f44f52516512539c4f8cb09f30c718619c21dd311112926882a4e3216405191311314d4448bd2aa5244144d27a4944c51f1a21745b9111613b44ac88a02152175190b5a161c2718cb1f660cb391349c5248c91d26250cb08768ba4444a9262225248c888a1624a8f8bca624f4768b89594044748b935112404538b762c2dd072c2a5b922622cea48ed1520e444876ac22228083a9014f44c505131222ac870a2612e5b48ea322162628d93728e44c8b90123e474768a4a7a232b085e99620283a9626a4f442c9113538c838771f644d2b098b6a5e49e8ed495ab1610e12625491723e4ac809110a9414192549014f459c82911494524d10a9112405192fc6490522229c5b8a4b0a3b450d0114926c60c4f5554dc4c4a491e26a594c8ad616e524568bd134688538ed12a708b90c92242251925c1da5253d0952fcb389f20a146658fb49c465131350974c4888b90722228c84648920a4c45c9c208328c828712f4578674cc4c46493d1222f5112c25c54911113411c59131414328439522dc8e8bc9c2122768a495a26a388708fa2e4384659122928c84993d1968389142c718391aa114768bd23a414618710522b42c8a90ca2e4688b72322252552dbd)))))
(br 84
(k 9 34 0x8086aa7a26a584f91721224c4b8a32262ac90523a5341e49f8af2e24dd0118946ca38872762345088b96e16e98a7a27c4f579131354449591722628e8ac8859da4cc6a91d2628c84f94e4284748d9762dc8f93b0f942c538cb1da2e4ac8893ec4d4b0931080a624295929ab583248290a594438891da39cd108e90a4049a8d141c34442a4a0915e4cc9011da5841694d11a41c308649a22e48c89297a32c4c4e752414653c5fa622c29a94336a2c2d094b33a6142156d179554898aa9f2564b2898b120534cd4d09890a828988d52da6d4d09051f2564269551e4474890c2404e11310f21c61e5352020f2b08b710a5541e53d16162432d050e11268383ca3a2629284996511d2ca858489da284388ad23e29c448d12920cb4c5010ed4f442c76a4a16624c7696e41c670cb0f93ec718e720e5788b96114f28e9e8b930a5b4aa8f91123b43853513139c4c4769aa3448285ea322c2a48414e72b41da8c8f9135384870b71da92a363688b93527a24c538568c39964643e5011a25244d4989923c88596e23245c569da30e8385e4794944c4d510126a17a3e519119534768989aa44c404e114d52447d071174953f05fa3259c58531202554a49891653129e9130a73543252517226a68812689a6645c808529da7ca3627a41c9399d1aa524a69254155d08c9aa2dc6596b11a20282850ab2554929311a252410528eb594b2ce4d53112a46c738b714b584898871f23b4809493844f47092541c9d)
(k 9 34 0x8e9a87c92633c70851a6224e25428c30ca71f634443871122a58bf44429c4895a1aaa789883c926658709112262fc9f0e12dc4487c97226a4f5050e12222fc898cb46449c889da2221e45c8d10b2222aa9052944446aa4a12a8897133a1c4a331253c4f8a79aa2b45b91f0d534444824511312224388ad464808cb1352aa7389aab226a83868a4a26a464809552628b8708d524a828828e129e39caa9072c24dd671070d25f882a7a20a5c88c9da26a3551314323244449d072b27cb321311222ce70a8653c768890719c28c95317228680892a5644c82882a7a2324f4829173e450d4706d1f2344809074dc276889255258709326233c61937159464769351723e43888f0c31723e4ad17e0a72847093720245caa8793542548096e2b2524870f94f423d0516144c27c238891da2e48093d10146482a3e15947c9ea0e222465254fc28c9d9071ce4c422270a922025b8bf33a29e569890e25549e9250752e4384d107910e554ad8d127a51c1a501226414929aa1aa448519da09d9de52c7da6a45c8595b0a347c5f883a0a4dc8094f3e51b)))
(br 142
(k 0 0 0x0)
(br 174
(br 84
(br 141
(k 7 34 0x1c2b283e4cb28c4d8b342c274e32f247c5390114b324a78d71aa3ed3117157ca39530f94d442ca5a762543e47098322e498a493521c404b705ba6a8988b92526a54ca39892929e8b08932e27682d4658f94c49993b27a624a491316e21d2f03e8f91c6a698927a45c439131122746a8ad1da73821c44ce73e4b90a710b2921a4af95325e35d652c25e49a8930d7324534489ce1715346b9da25680a3210b4947ca0a125384d1)
(k 9 34 0x8ba6226297844a32196808a69c21c69285e90615a768e71254144944c52f26a47c4c4f91614043296d29a4ac8c8da8c91314644c5a12f439d4913541476892a7a1316a49a9611de6242aa659f250c5c8ad0b2342224bd23215a384e729224a648ed20a34421d0166442c5688591e51c4cca38e32c26591705950b384a691f49424c709ce0cb4c53d0e14144c5490e317a8c8494e12244d48c9da24a688718cb405630b59f25843e4c929247ca6870a4a2e46888920a46432c9e9134043eced4fc790fb24a24a35c7d8f239c989aa24a44c7396e0792269a9251f60f2a48b741c49424c9ea625246888923e1ce8c8ed0e74048388fa263554928653c6891909a4ac528b71ae39c4191f10b3b4499051664d49d8989f64f46a8859f22b24f4269962328989e94d2c28090709e851a4a3250b1aa53ca48b326a1aa8b93b22623c28d2f1f641c738ad0fb13d25e8596e308978b092f42c5692520e3ec4f94e2d64ac5259120a5647693d0e72b29a99b11944c4f465a0214e9d8b38cb35c4c4fb20eb7b0e25e0e150ca5a1644c598cb11247caa93b0e14d4308f90bd10b224bc8c94644bd4d1062323549793139c4ec9795926a29c4d48c9314cd5f12f13e62d61051a6253cad8b31f647c4bcf919251c385136841ce8c9371f64bced0f94f45649ea0a26229cd10ed05e8ed12ca6a1639c9ea920cb534648d722e5850120e25632c22e4992f24a2044fa163ecb758c3845e8c91de4bc11e979c63ec598659ce232a690509f4942b85990e27a768599061666a8b090126a5348f8870d64645252f1de414930fb44c2cc659132dc4f5074fc6704b25e47c599130ae21c9e91912638c3ecb71da3bc73859ced4043b5490f9226838b08f91f621c768d135441d051194949d))
(br 100
(k 0 0 0x0)
(br 78
(br 48
(k 8 28 0x256584979862843a8692625ec42873a9e14667828ca716a708a193d2ec5fa2214917e4bc1e4e31f68893d5543847797b08e53cb88cf17e2847ca0a0e13e5350bf0f91c23c86192f52453c8541c26a20e70af251c738ed2aace8a48e132c404ad0e21614d4b90cf494584d49912e24046585913d444988752aa4ac928711025b853c6b84713358489847af6414978e713d41cf916a222708cb3225549294a24a448488e11122e49a84790e2044c48517d2c26b89a8e21463844493f1726784095a0c66589a8f920239cb724a8c8318bc91313553cb892f2f629c244bf0a309e946b292f19e9883a8f27c835a2545ba6a4bd7938444480aaa24e12f17e98b066bcb69012aa664590ef414658bc9121011e591256494d5)
(k 9 29 0x2261ac3d0da1d48b87da4e29c5f9f2254208358b22626888897249433d191da414a48cb14914244caa95912a2e4519c21c24483aa0214e4f45f91326a1a43892b0fa1044a8970f9414808cb2aa494449aa0ea5c4829192624043485c882224650768811864d4838a34445b85ba3216e20814e9a87a5244782ed111d4d89c2102658524e16a427a409aa2b45245907515a6a4ac90b2ca32c6a9b11c4392a49355540a30f4354a722e2b43e48525625c810e21645f8410ca255310519aa4f45f8518bf5244388f19614a4f4590e2222524b934439c164d116e8087c91907241c978b914a26a70955101524890d114a2226788926a354389312329289d85b99e45c1a46b082222bc8632262224396d14e0e4829352aa494709611a227a5c9422488083bcb34440e5490e228c19e30cf91de9884f881464344bf0f93b45a88c90126a32c8894e186042888712944648904289f444b915914e4444f8a52aa2e4389352ca32d0509791129ccc92b2d6624508a31f250c8990117246c5a90720a4d4aa8d53842144f8d515f345251367c8e12762e4a39011da4648995520a19e9a8d71de1c4478a513e3ec6584054939c9e889a0e14292859911355271190d1524348510a30e2989010ac93b28ce10e14141c414ce12021448c8ed0d29a821c708ed08c688bf0ea49c4f91e25646caa9011592029a89f41c3e49391b20a6242c9552f26a8988872b41ae7093d292464cb101224355250619460fa4984f4c323c42871284bb1e42845184b04d95a45c2b8a717e3ed110ad2e4838711261f24f88891e1f228c6788914e528d1051a22b0873a0a0a339d0108c946708888499c229867029ce14443849332c49c8c9013b411e2fc3c9f23bc21cad2262f2808a114a0ce538cb0bb384aa96120a4945e48935491))
(k 9 24 0x92494612c2165126719334645e4cf0d22dc2ca7082529253434ab232c2622844c4915e47d8cf2ca624f90719c21c68c97a41c568710e11f28083097224a688564f9202448564bd4f425e46d192925c4ce8bf2c2102569591f2554839da488870e22545384392f0c65988327a2e4ac81904f1240bc4a8931224583084f26c2044a9960712e47c9f612a344bb08708fa7a495870aa3ec659011a24c4998f92c6c0830c858ce1c4458c390e51c92885a3e2324f50109b19e27c4192b1869984a99629c2e47c8a73ec4bd271592ec1f13d0ef0ad4acb90b94cc988a49a20e4384910c240425e989f213e295270b949430c7792f26635c658bb4644f439c3294913641d43033922858489664cc7d89e94232c294d12022c67cb9e2ca4bc19d3d3022ca8c99d11960c52d010813b4404956f4064598390921547d8bb12f1a4658f907c6b0bb14942c5997e20227c618cf20e32c5d87114a2145e8999013b49d8a49192b25e49893b5342ec35a4a21640465a4e2023e4a99471da5245f8bca9a664568d10e22f46113155419e57c318cb22e21c5e8424045e4912923453d1e41164ad3d2ca5e4318e116e40432c95a322629d87697e1169288ca6610a1c8b39f23622449e87117e32c285011541de858cb2763ec418bd19e30c838b72661544649515a284388c213330c598739969784bd7923e51c5e48f90e13634933098af24a8808f95942ccbf27a092ac8a38fb2e46713d1da5942e47115a194838109f6184cc9491194045e955101344294708cf1ce48873996232594f91e53f0931963427c8ed17627a5c8a5a9a1865687116e16e4f45e8a790e1c46ba3e1c24a8958d74643e4a70659f25f90146d11))))
(k 0 0 0x0)))))))))
(br 93
(br 113
(br 121
(br 144
(br 96
(k 8 28 0x96354a707667cbb83f15a2742248a95215c198630a72543848a93615e5889b94606e3586a82f25c3845887515e2f86a97e3bc224428449522c43bd7707d254384ad0971aa4e8538b12b24d83a8a913a12d3114224e152258b59365ea2e2a217a9b93924e2727391527a8885e84592a2844e84b10a2a4778bf12e298458af0b12cc7784d8a72f4509da1621627687d08b0ed12ab595b17e2cc870a62221aa5987d0d22849894e0fa2546583917e2145386324e28ca987f1c24d45c83556b14e438a115c2c453856bc8769592224dc9f98905754c384750be1fcfb04b95e1fc3584a9361124e8b91de2b45084a9171de2842f88729cc3)
(k 9 30 0x24e1b4a391b1ab27e23676952544bd0ed0ae8e22b22e97a5f49689d27c2a52313f3bc1cc6185d0be49c598950921423084f9de27456a6a05730ca89792ee49c919394742544f92e17a6583888a91f2a44e95527a30c3a93924a738d58411962b442b421da46d1910e15a1b44d51b08f1e41c8309162f29f8d093a14e4f83097a0acd50269351ce1f48a95248c4a8258bd26ab586a87213521c9292712e5dc4293d3b43549f13513e48ccb0bd2247d85d23a1d413e7788911a6195e3162f45786193e1864f4539172c249cae9352a2368939da2743a88d4442cc184a91422744d88924611a4591d2223bc5742d4c32224f9721056ec6585eab254c2f4e712e1ce3b44b85f2a6279190d65844287523a21c618a30ba25427d115241da1da8b88704e48c538af0ed5dc8a876aa626a259472a4a88d523a4448d97e19628c17a3883511630c518cb09512451cd51722b89f84789b51c3906191e11e5f8d554c32c4586a9da1ccaa8712bc4e8a398b2626250513f2a2465471de4788b1664dc7387717221c3a88d1120ac508a3092274398961aa23c5f8af11a22424a4604795915e235251465e99912aa484f826c2b1de3c8af11a49ca486117423c4b95a29208b30c578f2274938bd1728885f8b7a865445c89707a224938b5474b10549592ba9188b8961fc4b8ae9572a613a5395117214e4b8548b15642747d1466a8354a90e4043a4a479522145c8751aa25c5197e08f51cc30b13bc3545793f1964f8658b917e9a85184f9aa9c8234a913a1524f8a314e22ced096ab25e45d0428532e51108897230d1d08512d1867694715248c4e8619625a84f8d50a4a7e4d4918349aa1b4a908f2d44fc5d0adb32538588a91364e45395e28c51c9a96906a184624491aaa8851d252344d451ce746c185112f429c548618fe1861a48f1aa2e44b8cb08d2fc2a48709d2c42e5112b4e1))
(br 112
(k 9 31 0x2f408f1dc4fb064fc9194d1312bca98a6a66544464891234745c9625843b4474ef1190fe24453c8f12e5dd170a913f12ca7a8e16227d512fc54c8b92345414a5fa720912fcaa87f0ea1ac538fb1da2d48c86d10a28c6189f524182778c90b927c6193313a22ca49174440828c91523a4449386252d24e1dd4913a22ca695127228c8704f97e51c938c31ce2bc2fc5494e2845e88b12e9a81fccb11248ca38571722d4a98458af18651c4b9aa2fc248530d613a438a111e304648750ba1e48a85d1369289ba5a25c2a8751652d44b4c1112284529111a14642323c8c14c42a4478a128a2d41508b25a174608561ce9184489713e9a85293a1869f83c89b1865753345c284318c1089324b88a914a77821c8552422a549371de5181e49f11e1d40a8a508b0ac2088909f2bc9f89b08a8f2609492f424a514a903ea2e1e52d0c14645a85d1421245c8969121524e854a9258ab22ae27e49ca895b2da274609692aa1054713e0fea693707f17e9a87792e26e2f51d0c321d13)
(br 136
(k 8 31 0xa385e9de2bcef2865749b89b14229c7923249c1225e8a9a72c18488272cc428598d2272768ad0ef29429cb912e27a438779ce27c2cc568a50ef4e4bf09f45cc8825423c4aa7225c738871e44d9190d252442ab215d2664f43488712a4893a2ae51c8f9052364dc4b88513a45c5c9191926186490509d2e49ea6a0e72449a99626619632422aa2524349621390c329ca79de18634873af65b4a185eaa217a3a9270be08a92aac8b916227a488851425786b0b114e598b495925c1dca3093a2e4385ea6a1532cc5e89ea2e1f4439353242d2588b32fcc1)
(k 9 32 0xc1093854457494ef08f2ccb28c305985e8ae17d532365749194e041494598c625a738a1a2a648599aa2ae2b27394724e44c61a6a0954d48a89b0e2054899051861047390e18239c4d8911de8e85e91d0c656444cc116a3553f1350ba17a29c7518639c1d4851121cc4d88f0c321c21ca920a284af029c874d49f8af23a2d4a897e14e2f48e93f15e1227394a10e244518d527c24e4b4bc85e9f622e8a8bf3243bc8912a50c578c12b218258864a6a5541924897d26a3b43249517e50c5884dab2474469512cc2e59115a2d412239d0524e4d45e8af3225844695227d4912d2d251ccf93d2f43a89713e29c288ad17e4b47922a534519391865643e8310da2144e90511a1242c89c9aa29403d2f54d1aa1ac9b94714a24a9f826c5348f23622c7d824a9230426ce72c43fa2e41451c6094f0e61fc29885116144828a53bc538a6946306469152a439c938a911e27c468a520a574779420969628b9390ea4f43549c87511a1891511763c2f6c3aba25a9989e8da0da4cd3f15d49cb2877a9a1154f4bd0a941451d5115922aa48a332417a608974d531054a6a2a65193311630c304bd0a28ee4c49b85f10e2fc4b9621624f858a9a26a28d1d0bf26e2cc162aca8626a9895312260c62cc908f0f2258589821921626098611e9382553724a474a393511e4383984b1b51713515d4dd13060a6a4c4489471592f4588bf2bc324618618822f4c192707f17e0fe6189724ec589104144c39caf1131b42f4a30bf17a4f8478bf12e4dca685e9822bc5196226a8e9de28e2862b247962244454b352519))))
(br 115
(br 106
(k 8 28 0xa893528a55451ad6256ae9872b6654a794329ab388c9473b44d52723e17a9988ca4a232c181e436ace9c92322227246492854896982234574bd272324808ab93a182578808ba23eb8a6a34a6349691f24638827535202a889690a27ea385884f9c288ab21922729f8874741622cea2a324448da2e2ba09f22ca90ba4e43688d10a9884c4c90792c43051127223445ca923a2e53d11f2624ac888b32da13ea88bd4142a645d3523609c1c9830872e43a85d25613e9184aa8e13a2551113126a3e9050a914e28c4387d2f412a8c84a95228c5985793e1524e8b92c41a43c89ea2e4149ca0211b4d49393125647c2a5430fa5443890124a4448d0a712a8e8184a913e2e48b8bd2a21468d82c4a94c48f8588af152a192b38521)
(br 101
(k 8 28 0x2590508d2a45689113a20c519170d64ac1cc8b05d0dc234750831161ac518910fa48cb112a14e2a48283991a1ac4e8ad16a0965882f09c48c9087f49ca78458be09622c8d8bd3361f4a181f03f48c2a4998be28c3588c92a528a798b16220c4599f12a278908b10f22d43584f0da07d0fe3b883139484388850851e42795225a518c10a7254a78ae0732f43302b09628e4d9272860d83245f60c29c22c4197a14e3f85f29a1d45a91113a2445688b9622543594318c22a6489124e0cc9708290a24651c7711a222998528259921b52503f2242e83b9622445a43313323a1d83e8461222746b09e25c0f226c7d10a444488372a23f8258a618b4143c94e16926c8b25614e4a8a1888917684342318950dad594908b2342545312e4cd4f03e962152829212862f84cc4b28c9f)
(k 9 27 0x159272494438b90851254ac9a91708910a9688892a22e8d8ef09f12aa28519221591365195224a9f99211615e38511202908275112c413a5887f16a454989391422e4ad0e1079484808891922a4ab88912a284389514d48f93325656c3ba3661ca685191d2442a48b27e48c8b9470872bca28b522a5e8938488d2614b591d2a22249291b3243249715a274464a708a23a9c84e5351d422c548a70fa23a8da424389e91712150cb5831ab249c8ca2213d2cc2b07514c5ac21c7528c649212a4a894328e1543887f0ba5645c8831661ac4b891142152518ef222768484870ad22c9984594e0aca186b0a628c779c209ea424d4952621e49c8ed111142459171921a48c8e109527446ca71722b4c30a90a11fc5384f29e20c2a84d4a721ca68418a723a5188b92529a50c43a4e2920da45a7a05626a509861465983e8a90ba0fa318592622cca195e24222c918c91061dc3e9011422cc5192a0ed2a247c8b2664c43495908b12a5083487d2249393d286a3846c9191516647c9391d24a20c8712a5689c9452924c4912f430c9884b8bb89722d6b07d12ca792d24e12d2445495e2361f48714d1234c58309a9913bc8ca2212a9e825d1b27e54c254af22249c95a4228a0faa693d24245ca488fa22bf84396624213c488bd15245c46c371862f24a84396653c51496951096ad84aa8e1521e4ed0911f491aae1861528b8191de2cc2693324a4f42285f2a212c358ed50c2cc3e946589821662a2569450ba27c3b8bc9110ee5645289f1725089115251d05)))
(br 97
(k 9 30 0x5291b0ea5247091911a354438888b108b9361f49a8893044689f9c209e304b914a0c11a4368751da1c44488d14a4e85291741451c9a92b44c274d516a4b850a721629c9192921e480873246274a68892bc4d8ed0972843490511118248c4d889232428b514a10e18cd50888fa3eca7087162174388853244692a043a2248c308712321e47690514e32421c9b2543488d14a3845c8b51fc2e44d8c915e1746a8b50972943fa4a0a21c21c26088520a1624e8d516a254444a122c3f9190691360c122c39925046664c18392c4418458da1365082d4269112c43689e0d22c9330668b88d12121c5391e0792422341e8a73543e8690e21448c94d0ba524544850512540da5ca224c4414769420854e4a508f22e8a8428b91aa4d49d08f2d428a4e93929a4b48a8b51428093e11e0fe8b8609111624a88b8f2294348579422e45395a1691b43047913e1548990527a22c1b44fa022342b5150c14444a853857284a181e44489b38445c918592664443a8793041a4a709b2849e880a0a25408c8d23c52826c4f94245c448e211223626a4448f92a1b44e48b27a44c1d48f304af0e10a714348cc11da64429d352622344751524a0af224ae93126a534468555649e90513e4454904d94e1824386091e44519048d2120a45c8f15a444b11172223546111b2d4bd08f15925a8b98f2e64e4bb92b14a3065391f1534fc5353312122256829c9088b15a464c192d55ced09594e9a91d0575ac304530a517c2a2a19152624644494d23a2b41b84723e4ac9995e0e11174848f0a629c9c8b52d61454951923e4c4272aca662425448fa2215e9a91d51c22c648b91620fe3b4c124a2744689b4dc2729088f19216a9285ab064cc448b92ce4f83045744cef)
(br 139
(br 49
(k 9 34 0x850d50245ab32ca49922929291910121c9f14213a8885a4b13040e24b8cb112274428b51525b48a8a14849386093d20a484548fe19612a6091525a3a88c86487d354939da2b226c888951da244508b123410a494a98735643564fa0a35427cb10d61242e91123621c418c116a1fc509c24943732c3487116a2844b8910aa67ca686b12a2c41e49b07e41432d1127c0dc2318206e8d81f24e1cc1787f10e3b80fcb11361226491516a2cc3547f0c916253c488870773857706096226c5a915142b28938c90ac2146a91a182b5afe0489aa589050d61842485490a1aa4149d0ba25443865a224043f93d2362d4a5087131354488a1202444cb8752f65b4ac8e114a27c484178950ee11ccb2321963849b0354143247083a9822e82e9212d627c508872322a47324e2423f94e0599aa0e5690b2284448909c24146588d152294ad02b5433b48e89516a1d45291908b304384b108c96212e29cc13543045d06aa323882c4ad4140fa608d51314543896d09e29cc90b30c15ad0106b0fa4642a87122a1d42c4c125a0e63b89508d2b45a8a51213543549d09693e428ad906658274b11c2324b6856a2a48c6653330213aae8a5444bf0c91821828d8891422549082443a87d12a224c108e2363b91907e27450d2713e2d4b10bf414ef)
(br 147
(k 8 25 0x8f2c42c5432a64743a85ea425842c5110ed1fcc1091192708c199127a1ac2e96125656c38a4a1829688891a1824b8a510a15212e588953542ccbf6147d92b2ce53416245a86274166369aa08f2a4331532549a86a88f2922fc4a94e30a5286648f2ce55c6097a222648909254f455c5988b0d6444bf935256e9847847923524889912fe3ec56847911172368a510656c9b01b5436bca393d26a534e59772f63ec95983246cf91d01fb060cc9721c24423c9b172294778b505d29c2c5110d615820d3d22226c908a512e1544a86b0964b4cb)
(br 43
(k 9 36 0xf22443a839304b895d26a11425c490c24543887f10a27c27cbf0da16409a1624d87927e1363288b0793bc3f82fd2527ce107d1244b49f9330c24c4a191b196b08910c11c48093527a534a908f1825387692a1c25a842858996528908478bf2b23b43c93f13e54a0a09620c316258a512e254cb22215438891234508589252e44f4368a714254c4a82ea020ee8a91d15b28a2628a8aca924149e9354945243a8b10754c55d05fa626047789f2ba1223c9a12661b48e84aa2a3884c54953440416c3588b1361363b952454cb1251364f4658b104d24a2949b97f2a453c711315acb689526a24a778a4a9a9689293d0da2948e8b112e4d4778549012fc4aa3613529a60a2264826d331da324a489e9de3ec1f8291a4209821d4308a116a142489050b11543054d0ba2342c51114a2545148893e1821d82d86e1de41854c8f28626d8703044b136478479622845293522232420892a0a53423c5d12a45823c4b1365384589083723c9588309f1dccb16b1de20c3b98308f122474b28e114a2589096a09126c1b8c95744c48888323a04b625211c24d41b9828d8182909522545294d0c25b4489352222342e9870fe22a709010aa4749b88b2564397a08d90a548ef2ca3b44d8b51422c4285110cb29c22cbd1cc04391e18411ec494e909521823887512120c3e85492a2fc254b11692444b83a854a422c4b914a2862a4c912128a808708c1444d5)
(k 9 23 0xe20ee9f8a51526acb482312e22ca782a8648f2484598970cb22ca7a4a0cc4148aa2a5142a93f23a2e436a4a0ee4045a8b9142908332ce17a32c71135174a68961fc4844a89aaee27e549aa22a3322783712a4cc2a8cc8ee2451105d07932c6b08507e2541983b12e23c4594f16220a6a93a17a20a0f2384412666a8b522a5642a890a222d24e8e64783f0aa1745a91510a0cca99ab30e62c2a48a89620a4e9330b1242384648914442d639b3e0ee4748a9330660eccb12e04b5b41b5352f63bc70897266bb8258d65f8384850c90793845893723a224d52da254225350ba0ee584a696b2d20ccd992b12a4645888b266658ef04a9964d8658d6968608a18e13165f92109f2243e84e92a12a8d8b30e12b44ac8d10115a4ac9e88929a3548d95215246c9b91929c3044042a4c1324324951221928889a94325c515050a92b43052b0bf5b43042ca5fa4a4d44e92b38426c5d11b0ab9c2254c129c3248893e2320c923c429c25342e89526a27c5696d4b54904d91e4649588b0a727a24aa197b3049b9350e2354bd060a4211e25cd512a2fc292609923ec4846a95a28a1825f9c227a8886a89717e4f49d12113a1746482595213a1748b2922144793e0f24951502a4e12fc114c10b93b44848c88f2563ec649553549b93d136968da13546c54ce10d550d1d13d1222745887097e524b691d26a234a68a50a93544ad1908f2548885f8ee1824d89720c87))))
(br 145
(k 9 26 0x32415ccaa4a284d58cb11a2e41da2ba421aab690112513f2a47714311a888a492123a20a6a91129c2923b8af1161c4355570cb4b44e8ed4d446d112bce12ca47423cb1202244bd0c2292484b091122a294308922423b8a4a5a2742cc1b4ad2365f85685697e4a82c8e122c46c568ba16624a46ca69590fa15a909522548511127c444648ad10a2245c92d17e388648af4ac13a70a6a076952cf92729e4d415c8b0a9274ab92b1224744a88e94e0474e49695328a096a189a8aa4ac4a9115ac3b4598a496225423d5323a3249b3048713114e3b45c91108f51d3316a0a929ca185399629429d0117b4441ccc9111136cb8538fe1961dcbf1392ce51c51d251424449f14f0572bc2b10507d26a6596d12146ca788b16abb82bcc106097a8d85d14a147304c90e24944f8a1a225dc8714719611a0872fd43484bb8bd0fe1828d8d506595e3b83b85615e959c20c12bc4449f0fc2bc2f4ed0871665846a93917a22450a4220c4d8772662d49a8a749c63)
(k 9 29 0x4e49092515c9586d1463e94928a36a9f83ea3a1222e81f48753c1dc23c7d4cc49437029218a0a1555128647410a6486e17c5c8a929e2992d15e2744448b1f62d4414519115345444e8929929a84385fa22588444bd0be2bc8988709d2c471091105222534535771222848504e28c5249091e53c898af3b43b49aace1925389085e87711614c1b8a74d41b4aea6e1924b51d13528623c1587f0c6b989a88b23a1f83688912a2445485330e2c4ac83714e2f8438928da29c9b890a3a17d0511d44c4d470913152484828b312a5788e8533ec4d54d0548c676829c534ccd50a997a24a222a489d28a44c8f20a59c5c8608bd0e205c4a813ced23c24a578b141423c89172908538a914a2c44a86326e47c388d50aa22c3b4c132423c59cbd4642bc6a8fb2365349c8539c29688888d8b94849c9490ba1161aa53982224354e11673247d8170ed44c82a6a0590f25248c8b908b4d42e46d20a23444a424b82b46086335e564389190b12927695225c4a85499253c2a5830ca24405ca714a12a11c5c8c922262c4883308215c2d88f1066a97e0709161c2564d5484448772a65248288d0892725e8a50a7324484bf18312a42891474226648bd08c9c2444a891323a2442f4c90a961c96875ce14fccb153088b0e514a796b2f49991327e4649691e3ec4b49f862d19242254468852922865f8fb26644c2a92d23c2c49d0479922e8a11722bc9a9da07d12a9085315213a4b4768774d44896d0452f41f49f9352da4b4548ed17a1582994e0cc1431e4b11c22746489127e2865f88914e458a89f60be998c191d44c4642a5212620ae2b65c8751431649888908b1f43851349406c9718b20a15c4b8561354856b00d5251f47705f0cc2424fd5b29d5713522229c1c4a91872f44889715d4fc999961134fc969190753b48f3549f1390828bf2445e95911a2c5250bd2a44e92126a4b4579de2d547))))))
(br 121
(br 144
(br 141
(br 118
(k 7 17 0x47aae3c8bc9a245caf8b714e26a4a850ac24e43452508d56c3845097a16224ca885911a344b305855744c475372b629c44cbd12626c528870bd2bc599520bd3851905494e44cd51771394745988f22245c578a727a162348a5126464ef)
(k 9 29 0x17714527222eaa98f08b9a12dcc58bf28a9b8928c796e4dd310bd5b45dcfb56c384afaa625a51d791162ee598529173bc444a39891f6584b68af2be54d5705e435ab65854746468ab66145995524a29c8c96d17a22ea29951535f4474ef15b5e451d3920a4449b8e752417e1a2708a515f2dc608448b12f4304af2a61526a89290ead97f11e15e7d9834fc29cc309c8e12dcb69892e657c4595324a2fcb08ada9217c479191663ec918c35bc30d3515f1253849a9611f225ccc8bd34e5fc69d552e614556cb08f934e5fcb9a7e55c9b96d23a4b5131372c29d82f49728e5e45c83e8fb25a4947088713a224b104b9f66087085d3444dca70bd1a25b89893728e56ca297d2f2bb8459ce1372f42dc8b0fe6182b4e11a123a4d4c10e22245111327617a988b5a9218d4c4beab651c88b1234e2ccde99118211644a0a26e2e4d507da2626e5e96d2b6b88b88d52b62e51913528e29c4d9732ba5ac8c889aa656c2d4bf2762cc5c8ad9aa3bcf95441893ec8927230c5bc45d1d2da24a9a86b1461e4919425e430c9509cade45ca8a222cc3125f4b726a688b68a21822254915b21c22cb91ce151304931113bc284a525a26a5f8248b50d21e40f25aa224945251728e2e49196226a2e4d54f40ec25ce108d4d42f87313a23c599050bd2a4235111722ee1c25b85f17225cd115f24c57c49853b166a8af94a14e3ecc593f2f27c8889de1471049d9531f22cc4997e1a11aa209251f622c870a2abe4ec9893d26e2fcb10d394e55c888b717a13f72c77ad61161995f12617a7d89d2bc5dcc48469521d4438932324144e8549aa14e3bc498fb304312709a2126235111352e4116b595d1aa7c8da15d29c4991133e4ecbc8af9825ac2c46b0be3bc9f8b539c4ec4ec51d3d2f244d5326e2da9f84395e5ac2bd8b30d1f))
(br 78
(br 131
(k 7 22 0x16b4fcbd8a12aa5dc529732262d450d2314e4dc2d69bab65747d8a2a3e2a29287ca7a1f29688f9450d22543e8630a33ec2864a8d517e1dc92a7a3bc30c688cf2b2898458875bc3047c96e0e65484694e32c1131e55114a4f52715927a9b9234d419654865a6a2e415e6596210e448ad94a27e4d4a195d41456460d7b4445752316a22647cad9612461945f8d53e5470b513f2e515)
(br 87
(k 7 19 0xa9a321aa709511de27e7c9050925b43ed550e11aa9a89aac22cc2c4828ed2a607255cd50e129c51d3523e24c7d952153157354a91f630c590d51f62553d04f98615a709121622fc32d7d1c2888618590c31e4449420fb33cb9)
(br 175
(k 8 28 0x2b8b731650c7d8b319e19e3b89f1461ccbf8ed0f90f92dc678771523444d49f1993ec23cb30e428ec18ef13ead8919471a29e86a86e19ed383ed835dc196c19ce2861deada2e2228f8a19470ee4b80687793d3441dc3911e30c584ed22647d6d0390390ea2143d1621f44b98208d384b88a52a65b44f87d98224a9a93d068ab28f892a0a10a1648c8b711a1a4ed13d39c344234b120a678f9194222384468b1344309230961de7686a8d21aa5293d0cb33c3b4b704ec6b2dca18cf22626c9f88f92e12cc31531da8b87791739c1e4448ed19e5a8679f6ab87683b962172464c10b151445ce111213e5486191a8a82249f0952dc3986109f32c688790e12340ee468960f28887093616e508b91f2294254368d127a5ec7789b11a14c2b9150c63b4a391730ca7)
(br 54
(k 9 26 0x12a6196b1264646548f16622450ce115745c5495b1111827686a8c22225a87c8c129c3553109f564598c4ad22b2a29da47cae84b15b48c21d4711f33c414b711a24c6256d1592a68887ca7ae687089aa222227c8b90927d838870982144651112a6144109552621d4b89191122a4a298945430c678631c23ec2889316a454ad0d510e344468349724645b88926a1d5252c21f233c4a8870b727c499170e22b2768b50a30e4574512460f92d4bf0ed0ea6887ca0a1a23e4344b9384564708709f26a8688950e24541c4bf15a2dc498e12a4186688931aa3e8498569c23447d9352226585b88713e2224a8b930421c3488d0e23127c8d12242a45a8871c22cc8f8b91122dc678c1465b70cf1c23b415cd50e61f426e2b98612e3183b84e08d11656c608ae25cef08d0e122c4b0619de5382a4ed2fc186b587d14e2d4928cf1f656c664ed0f92543b51727c3b4708709aa51c5a8890961843547689224e518c121d8b)
(k 9 28 0xc61aa76845d59384739150e1544a38ac9861529883555966432c50ced5a4678688d5234234890a92865a5050828960e4b913126e3846a9051da5293d0c308714e286609da1525995511a0ee554e108b8c3384b90c11da2cd05171152565311171c2448449f64949eb4214e508b49250ee6247795d2c21c4564b934228454d3d2464ec9fa221860ee1a2468b1196494678479aa24c1f43593127c7906945c1f5610531c41e4679420ee6083c8cb16a29c3e8851821246892a142354444d10a25c4828b21e543072384738cf14e24c1c4b11461da1648f0ef2842c4708ee2fa988708d110e148490211aa21c828b10924449505a9862fc6a87726a33c6906592a5b8678cb20a3bc9b1311421f4618950ee3844d8a70693bcc1564234588cf0cf34430ce114330412c6b09f4d4828a12e41cc06c0f48a93e7687691a29c50c469c227613870a8e39c498b708d1315f4cb0a748c23c23d8335451d3515b24a3b449a0a54830c2ca8656c6a86aa7a284898cf3e426a888cf1f21865b8cb12649c608388b9344fb0aaad622e4455b127222a8896ae6354445052c24f47c97b1594c409f5445fa6e5bcb58d52b62ae8b88724a5ecb08f90794b49e86599e04e938e712ea189ba2628a5bc7697f2ae234778f909719e2845387d49c8b8a94d414e6a83e8e12c4318589160f2618bd8b22867388b92e1625c829cc33e429cb511326e43a8ec585f81ac693041da5488d1963886119e14e6a84f9862d40d2608d506a45821c9f49411a5491716222c16cc11dc2c46a8c12543b46a9050be30c5a9251642a6b48b726a494fb0ed2b633ca39c13b2724c49253325449e9a90e28884f8871163bc3bcbf1362149290511a0e2678609525c81c89b2ae194b68d514e3bcad86a97e2d4f968457)))))
(br 106
(k 9 27 0x30916554ad91f1da4f4389450b2234ae9bd2a23e4ac83110a4fc23c22ca70852cc588a308b29445c3686224c29d5d08b30cb90611620e4c4979146564428f94b44f8429a21622be8c97d15e584ae83111a4d42c9591f22149508d18d344bd02c46523c1dd5b10a4dc8395d10e3066896f12547c0e60f89e28c23c6893e14324e56c51d1326ec18533b47381354726a234918630d23b49393726251427d3b29c494bd12605951c9884fa861dab782f457a8e27c8f1664748b0ad95e474399531664ec8994326e514838690a72f422ca526a15e1c88ba7e14eae89f08b3442cced1ceab95213f1626898b08557c8b9a120e1d4515511ab2a2254428930b239c598a513e1942cccf0ea1629e9160d112aa28e124a3e91d1192bc2b45c9860fa22c689da22e384af162514a895551c494a516647c51c7d27617a618b995113c545590cb24c45d2315b24a1c8549da151152255ab17a688a18a8a4e19e9c91f27a24c76b32c683447507230c5e8a912627e7688c8fa26a4a8da1522c224c8f09f24a45c459572b65895508b2b44a8a193d2b621cf923e12a23cc316610e2c4d14b41a445ced17a56ca28d11732b63f89524e38414cb9272ae8f203927a4a86303915e4f853ab614ea884fb1213e7683c89513e3b49a92e13eb88ac89227a518459c227a1d4b905990a34827ca72a43b422d6b2c42144a8fa27a2c425c8b8fa1b45497a24cc1)
(br 92
(k 8 26 0x790f24784faa20e4c31662a250870ab639c8c81d47911a0e4cf0cf1941e8b515121c186478c20888e23c9621664983c94a0b1135514ad8531e47c8690ea24c3097e10e5444595a11a286618ac99e08426c690a7094918391192942388887624c3bcbf22e428568850531de22db3022aa2ce87dab61421c8888ea22e5f829b6a0e2a283a9a214a308514c317e1a4e1075145215790b51832da42856a8a2cc5089f07c514b106d09f30c58a2a0c34445a85999e3444dce128a414514b11e53f09a9475e48a8e7126294a90cf1162cc779052322c41c99d22e384478a914e57821c7914a4d4499460da24c56c8aa2e2cc50853049a3e29c4b9b524656c8e93e08b13e70af21c23bce70933ec29d0509a83927cc3075344c1)
(br 71
(k 9 32 0xc312722c44d5f17a618b32261dc9388928e1f45a95f2464d83a88b3bc3b51506907d6649f09f21c4983696e2348c8a399922a7087c8bd2b422c3e54732c5bc51d4520a5ecc196b27a4c4b88230c25a4445551990542f468abe0e4674652ba2a68a84594713e659620fa32c5b85fced1a4a90a397a27acca0e286454bf03697a045912ac95522a2c42593127a41c54d4511315a2c46196ecc861a7624c4dd4717e57454a3e0174bd564d09793625f4c495f224288871261d43e88d0e25245a8ed1f22b4889150c21f2589190a3abe50c9e8938bd54c4289e943444444708da12e24ca18870ae27c8d0e114c988688a396266442905222225370f9584415070c32b41b44dcc30a649cb09071261864d9420bd2c42888713e24cb593b2224148a9452c229d4912512557d191e551051ca11530c46d1c21d4bc8ed2fa554af91515f2c43087c83e28e454a9070a8a5454900f96d514b9831306444b497b41c28e5480f9420c5611450b1544524b516b3e45450714551c28561058a4a548a99455e454c9ba3e17d2a4b0a2a2224e4e10f91c23b4328cb214794fc2a660ced2be29c5b8a912648c8b86bc9b31622cac9451de2865b868a6e29c6189351c2a5611121492c5190a91a24a858ae208b2c4750c32b411951cc316e45cf912512a384368852c229c4f89332c2c44484a9f29e8548428711527c8b147c5ec9f91328627cb09370b148d074b415238443aa62fc454b11da4c4969110624f423e5493d14e224610b12541247c94205e9621b45482723221d531252fc9689515a284918931e428649cbb95114e3ec9f8b334a2a5535f42a45b90a32caf)
(br 155
(k 9 26 0x2b634456468aa2684a48ad06913e888a5149332588a1a3a2141e4e10ed1511da3687920e4f4564b12929f88e8892a43b45f8929c21445a9a10d21d45688906d544528cb16241c3b5490a9ab28f93d0ed33d2d0790a32c44d8cb0e214e3e83491a16239834a5a08b0ba3484582a508609c20693047089521456c76a7e0f25a89a8689da414708b51645544753d36a20aa9853a8e2227688e96a182708254c116ad0a721621422aa8897d1e4778b51a24145b9352e2a887087085926a3bcc116e2864d4950768d1292608bd0521f47528e12a678a30d12d44d87089213e22c27c7f1de51c5b89b12e254b105893e25a5a8a497a33cb69351a42c90527cae87f09f33c5e92d23a634a388b0fb10a55ced0ed2d43bc518721165885a9362a253869cbd1622483496e27e9c942ac9171fc3b8a724e4ec27c8b30612c9a86128e2ba1acc18b128e3bc4716a28c1fce10e613e6585897e1624a82fcad9da4d48703bb069f89f91a548ae0a910458a3212511a658ef12a3b43b4658e21c25e93d0b1159495510a9124678851251522b2a89a223a544ae92d1a92a21d4d1112235b10ad9531c49a86d0894941a85911d1249eb321c2a489f89f9a29c8ac89514a1843a88d0a9144ce93d2e22248b0a916ab0851c892a213e828a29621f69e85b88b93e4d49e8fb0ea29ced3042a46084531a3b4a88b146465)
(k 8 23 0x32c4d8890e20966885e8fa2542f82691523e4f46909b20a17c3e92621c52432c792c57d5f4b51123ecc89790924e4b696107a4144697112a2145d1050f25f84f8890fb23e5e85990e0ba8a93d0bd254114b10fa344c10b888a384564c14b42345e89f2c22f2a884d25a3e53509f0b10fa17a538bf1de1c47088709f2dcb098217a5a89311a7685a96124a11a688ed33c3449d8b5232224538548a737a4ecf90b520a235510e12b41a252482aa24c49e9252c456c4fc792de4d51715f1594fd2305d1da2544f8cf1860c2548e29a24d4b09250b12b444a5a18603115a3585e9361a24591d1132bcb70b108e6786785e16a2c45687d15e5f84f8871e41fca19f613e292588be0d6554c590515a5acae85ba3e454578cf1163ec770a527627c7691517a6649e8b713622c5795b2924e4a70b597e2de62cbfab62f4458af2ba30d1702f88713e2a51f27e33c22ca722e2bce754c73)))))))
(br 130
(k 9 38 0x13a192344509891ce29cadaa61249a8650912664fc732f2a88b1494be96d0c95845945688524a5251b0c9604aa94d11b2220c93451f162266a48950d25e53d07556413a1928d84eaa6344c0a3e56caa97d142584f911b1a289811ea1ad2644bc8cb09d47c9a9072265b4b09570ca554a693d13529a7ca4e02ea7a51c469610c61a42c87d2445689513e2ccaa8b129a24cac9aa48c46c6aa3a06888d13e24c619f26a9614c42a651c5ea4a41c8992723e5548e8ad1aa274ac8a10d54c4a90448a13e4b0877a2248ca68c923a46cc08bd1a2c682ca4d4519a929a524888a497a29c7688714a234328d513a488cb13e565514dc2669a8c331a3b4599251aa604a48d129a2bc8e8c92e40695844fcd51232a43455d1da48848a3e1225c8cb16e28e49cad95126627a8d95526e2a422d310b947c7790a1922a4c88b917a1744c4d52a2584490c31613548d93a1aa588489311da48c9a93f2c2a682dd235645684595126a5349d8c32364dc568b11525844e95923e3b5135140ecbc8a89315644e829d6910a0e49e8752d62c45e845186474438ed2363484751b224344538930d24cc2253f24649cd508daa24c4c909fa8a4749a9522e4c10919161f2a884aac229441ca10b354c49d111114dc9a82cd272e42be2dd5b1424f45e9371168d8b095326e514c88a326a554738a911a27c889de1968989e9131aa4dcbc8b32928e82b6c39f24dc7791d4c42a2ae8ef4fc03106915c54922214c917a1b42449f4942a61044286d324438932c22947386913e23446c950c92844dd311521523325eaca2ca54d45151224328d51f44748d877a224945c9861665249b92718627c468ef14a2f45c8528f22dc2455110a768b294327a2cc9a9611922dc4d51b26224c91876a7e30c898998a747444cd530539)
(br 137
(br 124
(k 7 25 0xb2ae632c47c9d16e28aa38a132c9395316e25c5087922c545811529a8a2a8628a474478d52365a54f0a55c427467ac21a2ac89aaaa56c47493a7a23e6184b90724e594ad98d27aa692310a16e5a82dc54a361dea99351221e446cbf13e33c27cd527a30e22d272a21165782dd1f1cc4f42d44588db0264c6193f196a38a3a9a5648f1510af47d570a11a224e5aa4614255c499b123e2cccb8fb1868e89188f41d39093aba28e5a91b18656d19)
(k 9 31 0x24427d350c94b4608648ea26a9e843aca4ec46d1d1892f45a825c2493b23649c469da4e84d45988b14233ca88b961c4d5270b927ccb824cc9172778c3064952a386aaba2d42a4244d52942dd1d0c324e5e821c678b727a19456cbd54ca79972762b650c9d9652de2e4d395313e4d51d11d48c17e2d58b51cd112313d54c5c9472ba51493aae1928a89a89a9a23bc8a8951925945ea0e1472a4ac9071f630c498952465949d91513e53454cbd16a5748f05651d2aeb88b529e4f4d08690ea5345e88d14a2e49395d2a6545374e446ca289d26e2e4b10769de49c51c8d892a8a5e864a722ba9b89ba762ba515350510bd2c4af0b106511e5e93527c51c5b8932c2544324ef10e4d54f04f9625844386d1665a84dcb126a6184d4a93542c51d0bf13727cab8ef11e49cb90649861869a9828c8a885f8e61fc9c87511a244329a230c6089f1723545453712547c3444f9160d14e51b2aaa989ba9a48c16e9c999116304b488daa247c9ba3a1514948f91e172938354d151c494ae8adaa216e9f8d12f44fc6892e1963446091f0ed27c9388f92e26e5e85e82e4c10e64f8ad13aa8a6a28e30476a321254fc48d61172474c5a2a0ee1fc8f8d095724a5cc6094f11209691ea9a864fc54d5f13a24c458ada766dcbe96e24acb89c8771825749f97d2da5a4aa94d2765854712e13a46d3508f272938939722362724548f182274bc8c34644b45f86888b1cc4b9691862e51d3bce1))
(br 158
(br 124
(k 8 30 0x9d214b2b12634b795b2da344aa95d2d2524ac9712a22f54509147c17aa28ba1995bca79b13426445e8c323e1945b85b94e28c22ca1262112a88a54e44b53f15e25a2be4ed2710b50cad9230a31fc3454707f56447c538635c43a69899f45c49c4cd392342fc544af1c4d50912dea6814e3c94710a2dca8a7228a2852d12e28c9f89893a194578da14a3548594331e4cc7385319e5141cc8b9453244e5471331d4ab85296e1224e4690fe2341229692a2f44e4a11625355304993a254a986d192284a69230d29a8a889d05e89147cdb907292b784eb1a2545793f1514ccad85709d48c98a2208b88baca665452465ccbd98d14a55531162644bc971292564b795329a5a488afa19e354438b715e3244e49514a544a983ca22b08298690c2214b494d1aa28ca297231a2e51d)
(br 136
(k 8 24 0x8f166ae8f22ba5c892a920ea2c45758d0c613c538450ba3b4468b7292688a497a4dc648618fb27e56c5082cd49474474b919232c23c2ccbf4942f47311d50c2e42c93b56456c9d15317a3bc9a8c10e61de4e8b947c9982d4bd2929baa247c7926e24c5b95115e14e8d8a50a7324b882bca7214344a10c316e51c498a515e54464b061a2b682b8cca364884d88d9de6088e89112616459a921829986891b2de9188f91b13714754c7911b26630c5911f2361688da465e8738a74c5390b523624430cb911a2dc2c95726a4c4689371423251703cab22846495b0d213f266a9a2e5e45983c93a0578ee8b972172608478bd4e515)
(k 9 36 0x2360439a21425b8750d13bcc90b21952d095354248bd0950954b45e95d1372847914a0689712ca534c94e460860a3a234328d514a4483a8c125a62c4394329e648a32662349391f182534578a116648c8d8654e48e8469aa24c528b883caba5e922182036a3a1548d8c14e4489a242c348469de534234d514a604499721823b4a188f12a51c3452d2ba2941a2584a193324e2bd392362e4609925944fcd517a42c9dad226e9a85c84892d112192468c123ea986496e5f4498174d11828e8ac953192494d5068aa6ae8be85cab29f8648d54ec4e4678c496e3049f8410f2474498b9284528ac8c12f4a68778224d53445e88d2b22e42f55d14a9aaa20750da214c912a30c739812ba594a688d17a4d48e8fb1728b8929390a21a42e94724668412214589524ae93f04e44b87326e5b436943324a885910e48ae22e2be8a896e24c324c112a153544d52caa286189a9aa4e8182514c9172234a6a922545e91d1aa274b10859422dc5889508a144b089d22e5149694d0d23b46189314a5a8a385795125a254499233324fcac8b5092a485ca3a194be89d2c23bd1517d1625744e84a95d1a44e52316e2ba528354d1564b08474692b29a8b88b8a5a2e24e4910850ba1e44da8a1aaca86aab2356b294d08d54446cbd09117abe865414a2e608a8a6a2a28a9920b7186609511513244d95d14d23ca192d2b22c46791528531)))
(br 172
(br 60
(br 106
(k 7 26 0x25a50d5327e574aa96126e4b464a7223a4dc648b3254254f911e24c4b8af1722143e4710d142c528688631da4e87d84f9a25485e88f9828c89c8a949447c3e83e94a15230c8f1ce25c5f8b90a949423d1918224a1f4bd3841c2a993f24a464b1)
(br 92
(k 7 25 0x38a72769190a247c4e5352661544b8d128a4f9825843b89289615d495471ce1824988c99e2c24e4a50c12b69183a9662aa574928d1142475170ed1a4a48ce9952fa5347698513a5744fd232324948b9494445882a6688ef4e4c90771521de4f8ed0e21de9c9511114948c91d16222e598cf11732515)
(br 78
(k 7 26 0x20e47cf927c3e8711361c29a8771261a4ad85914a0e2588bf08f07132ca907514c444950b12cc7683b88f9861f47699e0a21867091222e9286793128423c584f914239c3b8970e2224928a916224cef0494b10eaa888728626c679232aa47c8b8510854c45484f9c225ab081c875444d1)
(k 9 31 0x304b110a17450cf91da4e40724f88b2a43e53512e1622a49319e1a44a89d860a6a2e69c92319e5dc7d9252f430449ac222e1de9693313347c4cc09d1f1f653ca712d524544b0a6a25a33c7393b1963eca891f1de3241dcbd12a2aa584a19f223eab870a4623e9f87785d52427d355144b43bd4322a2a69293b2be5bc39cc79552be50d3324647d390a9a660ed515252ae21c91afa162838e64c421c0ba7693e47c344750d22f445ca50872c4535071494d4324cf1392de614539172d24d4a48bd4742f4474b54443b422d111513bc1a24f94e2629a84f9c21dc3489d8711c25e89d8e12a41dcc913528c1865ccad8cb22e4f8c917e3f82d52d33c58868870a5a2c4a892526a4386895125c570a917a19658a3213e1250e4b118210e2e9311162144645a9da25c514951390e28e8be8961a29a85894a14613e4d87112a2144484b2a4654dc51d5d26657c8594d1662c4a4899b3250c349194947c9552761f21c2a39252721a2a48b312554430d194b413969c5994729c348931622f4a6853a321dcbba3e19210e68a0e25c2c4658c914e2f4524d11c2594a1a2e1f29f8a3a4612554c53d39292889311470a915114e9691710e1a42889554c9d9551174c42a29295d12a8589cb0a2729f88b8e153417a708aa25a5458d0a11c24289f91717a2542896a10e26270a3e1a28389ca222668c896919222a4a6e26248c61c76a4abe83852d5844b454d3927648c5853f2fa4cc47cc92be162a493112e41d15058961494438b30a21c4214d10d224c648aa870a6e584a68b323e968a9a7625a9992312a2327c8a9a722323455d15141c4dd3f1251a2585495148f))))
(br 88
(k 8 34 0x5149ba4a16f2a45f95232c508a526e929573322cc518b707a1543aa5a16a688968552927c896ad225a8e84b4f92be4cc919253560943280fa54a5a554a191d1f68b98107a3bc688551c44b4188f9544344478c912a1c42a87515c2a4350a91c248cbe8d12a29f8c08ba1f22483494944454c9f870a5a8a88f8bd1192a49f9551663ec8a8ed116064918691921248e911304304d5045c7d0a2664388b31de5ec4986aa7e5f445ca52a4ab8ae97a3e42a95122a9888c915196174a6951153384888491824fc919312bc12a3e445a32104508310fa4545993f0721dea89230873841f5111aa1241de2be8ba324cccc93f1823488b8ef2fa22e4547c952988d127424a688451193e4b9)
(br 95
(k 8 36 0x579c24749a8533b48f1172142c81528a47c138492722e4328a338447c5109648c4b4a51172920c4c91de10e9a91d0a5464a92a22cc3842a4713e44dd310b91d42a8a287514a4a85c9aa32e2e4a88931f24541c8871aa1722893a2622d413e9691d26a0c44b87f0a21d4439952a65146a89319eb09490aa2e46909f93a21427d1729218c7c87d1662551104e43595d12e1d49f01a769652624d42a9510ed274275111113e4384b509d0ea6a85d0712541c2548a225a214c934410a9989b9da254a28a314e26c3289aa721fc3e86a93524c45ce109d1243b48e89d2324c4a91455244d4474a92e40b24f9111365245c8a923a6882b93516664845c9d3bcc1)
(k 9 34 0x8f89d0ea3bc09e3a86330c4987093e2cc6a86494a1121d44297204f9126a87d30418677a2a1aa294478b91365489689a8fb0fe6091f24a1c4989390961742b8a109d2d44c51d10a1c25486899e4442a4c914a9b8608c9172444678b55242846086522a5e89a9390d632425a8b93508b1b42e4451f61943985491e42c7c8548893544e4c33844b55108926a4485712e1548c85908a2bc8398226ca691523a4e4304510fa4943848c8f922e1443e95248c2e8850d24f86082e4c12a47c87c9aa1f2a88e213a2e4a50651721cc479812ba4948a91d1f215223cc9524384b508f13f354b30b316a085304b914a23d110892223b4928d526a4dc5287d0d2524b08b30e267896842ced23e5e4b288b11241c3b4d50e24eca916a1749189c9f217288876844a4aa48968aa12d4e4c109c9122e454a3a0e14b4a88750aa146449921521942245493a3ec598c909d2e535344870549922627c889014e4796e21c3491d12633c4f91f16619452a5a2d4154f926a48c2a4d508f284999311371d5390d50d16649d0f925aa28152b08e26c42494d10a1544486aad22d27c94517a2d5190f91425789fa2a1a2a484c49b9421164fd39292464c0a22119119354ca9454d4514bd0d53243e9230a99aa9c86492d11454c9992331a3bd79131344195490449aa8e8a69394442751530495))))
(br 95
(br 200
(k 8 23 0x15a25a305171a226c678184d5254889150d13b41f44391524a26c359552743553105d2d4354b31de1393bc4884891713a25cf90ed3048383c92a3549311712a14e7c8779724c44e8b3294214478511224948a91f2324cc4e88c8e22325c8c11a24e4989072a4d528a45434849972524358528fa254384910620d6608354b92ca1a4b895d0e242d1f013a3e8c8688aa9728880fa3c85f2ee4eca8aa610a1f5451827785486a9227c8b30e108ba5a7689512223e7c8d515141c3591e1721e45291116a45cc588725c17225d3503ea6a8c92515248c8a9452742a53127c4642e91f2aa48c4e96511728a98951151354384451173b44b4d11721527c88b92e0f94b468a3a1f212a688a51265a88b8931da60898a2a276604988b922a8888e91141cb1)
(br 164
(k 0 0 0x0)
(br 207
(k 9 32 0x1aa3255154d35354234c90c6634aea722bc4d8bb9661313254511d236b488515a27446c691353bc04e8f9722d42e4ed03986b29c4f8631361927785c9da2e29f8af09f2745c4691662b45aa4a2e24c48593b2aa514b29350ed4745a87698210eae8b923e274a903c9a24fc5c8b51da274cf10714f4c49313f2e24d52309f1928b82369aa725287688b9928a851d3111e48c8d91f2da554c0898a8a1612a5151310912a5350552d26888a9692bc0ba8e89314a2bc549350b2554a288f2621928a91b0929a2a385497147c56c8da469c8478b29713123b4d10b54e4aa96908714a2e5350b24c460877a2aa89c21452a445c6893b1dab48b30a93bc4c4c122a1c2a98b51725886883ca6241cb698b2e24ecaa8aea3e24aa99231d74dc8e8af3022a611a6891f15e4c42e5354e44d4ad9372d2114609550b25c48faa223e544c90d114e3bd1b0c11da8b89291d0bca3a60c8f8cf14a9c91b2d45948e92328e254b89171924ed151172cc20e5dc9b93e1227097110b254348931922bc8f44426e50c9c8876644d84915e26e399ab19e25ca28d511f10e25c8a8cf69c0ee3c8a715e0fd870972cca383594513653c5c8731da8b8778b9182114ca87323a3241f8cf2ca3544394754426a43a3623d191511351c21c49f8439a24751f0d54c4475770b911e58488a0e11f23a3c94726a4c453aaa13e5483453923a4d4a7a4623624698a8a26a32c388d511e8c8a291b2aa4448e89d45cf9)
(k 9 37 0x3687c91926a096a862cd192aa3690e10e9187cac24fc6ccd109544450d1d1251c2bb89f8f91a217ca1a72147494ef1772721655dd554dc5dc1cd1d1176843bd1b15b29d310a194511d544731315dc2f898a8e0f9246d9b4254ce388e9661a150d190b93bc4fca1a6a23a2eea88b308746421d530be10e9a9471b49bb6e0f95446094e5b4ae90b1da2e4588962d4a98ad08b8f9272439535542e51908713756ca51972744e49695750c0ca708cb14a9a82c49113c4dca193e26e67827c12d3709c2312a0fe2989b89f23c33ca30608a51623b44b232274858b513e2548a94325c21cb313104b22e9baee22e4dc9696f23a454b89512a64d47308d1711ccb58ad94e28a4b82304b4d45997728e77b161176cc3457728e3bd331352624dc919431da1dac0868a721193b4388d12865e4919310ed3852d15b3e45e4385192462e4aa84ea62584b8911182a38968b0a2e8a8aa8b528626a599371a2c38d08f91725c48c85ca8e45417d112ca62cbb8d12b6a884995113e5dc9ba661f24ccbc9392a29f89c93f1725c48c8a90a754c9b8ef15345c7c96522a8ea9e26a594355472662ba9192522a3661dec5a2210e9fa0e13515a4fca911d3e445cd512a2226086a9661f2a88385531827787c93a1524e4a8a6222e544a393346caf))))
(br 193
(k 9 27 0x13f0d535493ad22caa287d2a4d086b3845955d1376a5171de10b45c3cb1224ebc8aeafa46c574c48af1f630c6097b535312a62e44483bd2526e3b48b9952f65c44cc8ba624b4b2859a9e13aa88a79170bea189993128a2dcc3859a5a2748daba061216399968c823d1726646d2309f97a2cc464b4a2e3bc5ca3a0ed1c23243aa4a5e45b8928ba2626a87123a2245c9a211b11e8c91d2d419224c248b9166a889d22e1142f4c111d2545a4d10b56051115f1510fe2cc3b8ef2caa98a9a3245c57896aaa24ebe93f2b60ba2661dc7788b2b6a695551425aa6a620e2918490c31a24e850c8c91e12491955262274a90fb0d14b51b11b47430cb93e44744a8d125a838a88688f20a9aa25e8d14cc3448912d3243bca90d1304222999722cc17a9b8b7a2257c1111e55d2da4dc60a9e5543452d2d626ea69071f69c81daa99274e47090b31e3ec9b9aa26e3849d0a92ba275310445371dea89552c22a29693123217a548b313a575710b89a2918778538499de3997711e54c1cc9ba662a6b985f1863ec9188746c474a68d52225849c8b52de5cc47888aa61de8c8b307d9aa938b913a41c919f20912e2a88e12f23248e859969304aa8930e14b44b49ba321de2f47d8870c125d1b24623642d3114f26254842cfb3e417c2e4b316e46d390f91da27427d3341c67a6a51832d1128e3bc6088928a5c45493309fafa98877a321da4944fce11264cc888c12f48e85ca464b44c4a327258515)
(k 8 25 0x54c998a7a3e3b4bc98b2de2b4308914b453ca68cb1de2f483848a3e5bca4aa21c25f4c4a4a23a248690665493125a49192557511091a9260848d250e24ec4e8c12a43b4be93b13a304a69650f2a28b914545425c9d8b30c31cc2f48f1962babe91d24e2748a84993b5145ca3211717a5146591f4646889127e48c5c9aa2d22be9f9492f48593f19e55c7092d1aa5a4a68b7514525510571aa194c10a2952544491695ec3543046a95233c0c8390972f4beae21aa4cd191450919ce5492712e4b4514cf1172945b9115746188d8791527d8498514c146ca891d222778a4a2a1de2a4918d528a4e82a51b3e531))))))))
(br 119
(br 141
(k 9 32 0x3250712e1f229a8c860a6a25aad8969353244b4589372762b85348c93728a7695526a5e4b78952e23e46912d26ebb88d15b4c454d390b1182888a88ada725545e8f910a5dc6b96f2224c453a3a0ed4e43051125a9e828ced0b13e4a9ad65b80ed5dc3a92b20c3b5431c255c199550a91433055f13928c4751313b5ac498892325b88895f56c4ed510b12347ca4259c1dcbf05fa76998529c24c4bf28a1c4bb98911a284928a92de0855c48e9250ea574528b54f44494d1722747c9350934842d490a220c90ae9e91e1c25689e9ae2222a4bd1431114f42dca9266152324931665882a4a183e91a908a69f22f45c9da1213b4708bf19225420c515331da224a79532c43a85ba5a306585770b12cc18c4b305170b12264cc9b8a714616e7c868a763249e96747c28c45c238fe1da4442f4a325c538889921461f8570572fc324851672342146492612629c5e8a367c22e5891135c29250c8b8571921cc4b07e24c8f03197a35c5f95a306344b70a89921926088d16e2d42a54929a0c9305351112745c5450a89a2928a4a5a1a244847911166274a68a35842c4b90d725a7688894a9ea160d60910ba3842bcb71421c24e8a7304569062a2254ae88525a4e453876a421625e8274c116e3253d13b22c5a8c614222c5dd3d12c1fc5c93d1125185e8951462989c91a0fe1da5793d0e22749093b10a1d43b8b50a62f83195327a4d85194a1464644896726a4b44e8b9272484889071cc28c2a4b71822424488b9c2244b39492662345e85189d24213a5b8a90a32d42d4710a3224b135c4b41cc9524ce7)
(br 92
(k 8 24 0x2164694e2b42393525a348711f22fc444930c33b41c49d93e1a25189d8c32944f49d8af45c2943889091130c28e4152125a4f47c91e17e4b8569da10530ca324e13e30d2b15ea18b305394645c46882926345330469a22b44987728a15a5f8911665884593920a64856a2620a1925644751350c9b847a9222628d3316249c8a8af94716a5dc4693523a5aca79152b629d2113b4443252b03aa260ea99847a764ac648853445144448f242414429428384f4792264b4518222618f283888a165148b8b1152a683f8a30c3214598a91224b43b89713e2745795b2164ec27264a0e7381464e49f142275590721c2a6861a222229e8385114845f893a260ea2a4b59611a2186909132168281c87717e25c8886b27a11127dcd2fe3b53b0488a60d661890946444e70a391309e4148927a2748890b17e25c68827d1324e12c8595f27639ced12d1443b91715a245351332ccc1)
(br 78
(k 9 31 0xae7c8e12dc208830690ea1f2389152c4318888b20d256858a922928c85b82e2bc0709532162547c8ae888b1226478f20f92dcab9ce0d2538349120508d2a18ad26a18c578890575248c858a1629d250690632c47c8890f22227085b95a16e18caf29220c2fa5600cc7d0b242c3891e05c4aa222349293e2fc1433e4565472222c28292530c584458b529e5e48a8ed24e4b49296944cad893a768382dd432ce41c9a90b2a620e0e25b9f208e958731ce1f2448959532bc4451909096e7084449d91541c5f11127c232484ad24e2345289f20e5f8242479190b13e4398a511a39c4d92b1122fa578e10af2b43e49f30c30ca18e741c59aae13b1f241d212a64649387728e4147085b95a89813e45ca39f2294768b748489915262464ad9532164b4939255843f0838ad0790c67091907a0c25b98622427c7124a2982c27093d13e25427a8892b20a2228f9672267c93730c4450b13b0754f47692d21645493b1209f20e4f4c30f2a4888a622268c92521454ca189327a53c939370be23c3b89593e1c25288d08946473925162518889221131c22d48f91725a7c9194cc27ca909518622c4b8e7010469216a193d1120cca98770ea5b86b0f21265888d14a25692892a3203f20a2254328c28c56a666b8428478852264b4ed030cb11361cc8f2c21243195b2261553b4711111442987693b2262448591a3c97109f1625488904793d444f91111863b5350c316127cab88f0ee49c9b9131625182b23c83b946889c2688598e11350954ecb592521628cb71134143b54913b39c1a45b94e4cc164d11111c28c84f8b32922fc4193345c18c7387d02e27c5b84648b44c50d33146226839620708631212dc9889f1a41c8715a44189e8ea0b21a8a312a144a98a49a226a8c8318692c421427c358851a4508830724651130c2262dc5193e0633848991527a41c928d12322dcc3224c1)
(br 71
(k 9 30 0xa998660c09f4e5532922a2a388d27e8291f1474c4969190485111da5a5834dc6486890516221451aa61c4a689096a22a9e8891514e451d311474cc4451f13d2429698620aa292750c2725150528e14916a7691f2622a6999871c25456f2324455f2ee26647c345051525142a282a4249c8c9150ee2442229b92136626cb695327e5dc9393128a415470d70ee49ca303f3856b111133142494888b53b44888a9c25dca99271524656113322247c3b91924c4e44f4518b113d484ac97d2c229a888b39a2324444bd50c4b5451c2414939193e41622f5312320c326e609111251828a8ad16e22c30d3d2d624c4b8b324ea18609da8b8a982c5051f25b4ae94d2aa54c9e8a4a6e08e5e89ca320693053130c45c30cc11d42c4c90c34cc5447316612c1115445396b3048f9451054e4a687d16a3e43048b29245c5893327c1927085d2723e49ea5a14e46815c184c3272a894d0aa55427d1f0d24f47688d11f4fc8b919076a424f52d0aca5aa982a48322e47ca99372c4b713d2422c4548790ee3246b91724c3e5074ec1270e15852d0c151c4693b2ba2d43049396d484568a312e4f4ed23e4cc30c999274548382664f9920b1186a88a31526048f8ad11a25cb49c24ec5b89327a5f4aea0a20a495450a29864f49d8bd1334148c9273e51315926e5849d91711a2445e8a91454c458858a321e4af9332922328a8e10b509f28c6b93d096992488a497a2b2548a885d0aa30d051532c2384691152344f4b70a3464524308c912227c6b8a91a258a4a20a2c42c4f92b4454b789e8a32b2a88585154c48ca220c306c3255916225420cb712d0c42dc18a222628289b092a0a70861a860c32c48910507915c9685b12a4f88b8972cc1d4a33050b)
(br 155
(k 9 23 0x2162a2242444c327c3f89722e2bc4583193315903fab2888e1111192829491626184fa2e49c42cd7042a1645cbf12ea1827c45ad630c3305aca992a6196e56c0a62dd5933e4d48b8a920a524709214ac2866082349f5a450d2d14355cd48330b710b2225ac8b91d1c24f9865243b8a94ec50c5a52123a5ec5f94f2ce5bc60d3523e45c54d3d0a2a0a11a2f4a30648ee3c8d707520a4a85495a858a492b0e22b4c78a35cc54d5b1590a354d330e113e45c428c916e4f488a9a1921c48c8bd1a22b4c78b713d444a6a720c927c828bf29264d3b1cc3b460a925a45e8b51628592b24209542c76a321869c861a3a13e39860a2e21617aa190515e4748b88d0565cc9c86888511d2549e8b51c2618c6294214488ed22e4e48c8e111a22c578a524225861845a863843988d10a1628293d2425b88bab61822dc519520952a66844b9821dc398a923a5253b0530bd28c9e93920a2947688d09f20a144850961466185185615e8ba663288293b24e06b30d2b22a4f450d6b0c328c30c969151464f53312122a4f45195b47507)
(k 9 27 0x12a6889e9521a49d82a9621623e54d26a244345070a94b4344e102a96e5e8898854142f45d1072fc4d8fe2fc9d9050d61a43188592e41c2b86196e1dc2f47d0b13b42c4e70b71b44584849b2140d24ba860964885890517a5485896612a4e48c9151663b4588b70951c44586d1522fc3b4548d1232524851434843b93e1da899821da11630c224a70b13b47387d09f2544844a9362a42f45891944c598548a66083b4c112a3445490a24c2a4589f23c89a93123245c344f91922f44ec6493126a45d0513b4e42dc8b9832ce2554d0f920a47cb394d2724651324a1f2858385890a9484ad12522a2d49c85a9861c53927a454488a92323442398711a2944994615a18ca707145c35d2d09e9864b4af10b0754ac9f1432a229ca791f15eb388b8a356435c4448a942222648a917a73856a7622e5f85196744c1924e45ea264642f4f914330c30c384f928c3e4708930f93b43595235c384e70d1152565150c345c9a850a2213920c9e8931ce45c88a761468596ea9869c294e713e214b085754c5f8c90775fc4f4d71251aea68bfa7e0a657943276276839174cc73))))))
(br 115
(br 106
(br 144
(k 8 24 0x1172c49c92d1524ac564a2a3e544458304a71164f4528b11524b48b9b719e19e8e94709ea2ea188f901272ae853aa29d83e92d15d2a49a99f312474a39170a34e4458a1ad659c4f9da14f3844e53b2d61524e4bd12d5744e49d9da1d422ccf13d45d2305194e1669d9072865c8a19192f247c8b8bd1da51d250ed2aa6b854a2e9e8548774d44b5190831c42a55f19627a50cb10fa196a39070ed4945e96b2561472a51f16b1853b55d17944422ce11191c22f5511172e51b)
(k 9 29 0x9692513a306989471262246484515b10b1669887911245952262708551173048391f1915441828ca4a2664949d0518f20c414839192554449810c25747d1721832a4c49712f227ca992b15122c9293520e47c3e8791122e49113119126a60a021192cc4aca93b4b123a17a9c8202448b921c64895895aa235ea2895a5a56c42d1b0a747c3047092b27e544808ed35d19057c8746c8e9434e416651a661c2404a899651c304808912ba0954d4958a924a45cc90d24e531098aba4e52316b2fe53418c50c3f57c50c7d0773844cca30a955c2a51b24651c2a48b87913a6584f8b3544304ed11626248ca389d0f25445c8ae2324cd1f15e58864a0eb38ae892b062e4488c923a4c4a398110a4e51110117a2a4388549622544e91125a474988a188e966534969392ae286918b708b1dc1dc54ad611f4eca74fc838709111922cc1169f96229c5192532c2c429ce10b12a49c88c8a71da8084e87142c2e8b488b28a1169192d20e4648598224698a6a0c1514a895519e2f4a68b91c24e454850d7b0b32865cc874645453132a1c296888a4a1393048085d3b427c2543e889304648b908b2a44e84e9da3c81a48b182654464ed09d494aa8890794b45e8b908b2a44b5312c52b56426645cae86514e1d4528550c24e53110e182808a311a22e44845caea6254c188451da54444962272404bd19e0c14c51d0a94d492842a2220229c8b93a2725ca7a1c24c41829595924e2dc589114044c4bd06114d5946093d2a4182809122e4bc9810a72662cca19271335749f9470bd46c54c7708b4ec214cb23a1f5391390f22722cc9f54505))
(br 141
(br 144
(k 8 28 0xa38b3ad65e434641d3f27611d5114657c5aa8614617d6714326c5448c94e146a489da626197f0c15cc2f4770a1a22294d705e98620c9c93b26248c6b9532924648b16b2a422c574f91522a250c4917a1743893915d6c46088d32c51ca185ea0e1166592d0ee2a66ba4a45c32c50d5d0ba1ae9285e95d28428c2c9861528b85490a2542551109d05d2865cd6914624c30db132a162bc9111254e44a9490a72a4c14f432c7c9b12be4b43e8a924a4152b08ca6a1462dcc3272286a3861a760bd12a25c54c7f2e624c51879272514a1a6a60820c8b3842d66095d2a41c49c96a25642829c5097154c428a31522d4a29512ba6b8618428c129ca29892ba50c2a53b11a38457d2b0c3495050c11c22847ca228f8ca85497a4b42dda922e30c2e8a18bd304cc9510a7136bc82dcd722c6743892a09b2f5250d746435c28cbd2c45a5112562224d45497f2e628651861a561acf93b40a31fc4d9f22a4b9)
(k 9 33 0x6320e7c95b28654c6b8548548ed1863225ea321424b4f90b5b223b896835d190bac88c223260c5e8cb20e524919551424586b96a25a35d17041a462944596b12619645c9b26a22e9583f89350c1dd1f0a330c304971352bc57442cb52dc1842495a988919471da4d44e92d22e928b92c43e4658a72b654c9f9920449923844eaa2244a48d70ee272548bd06495224c4e8ad0fa47c968c4a6a22450829ccb0a92f45a89d15130c8f89307141c21c9107f284f90a190e7085a92e13621ca892d26a24c8c8ee2ca6b94614e32c428ad42c0da384c32e41224388e9524fc8f843aa224c61d2b23242c2f53130412d0634e4c915a5144e8b53e46b0bd1864d435cc145ca38858918518630974cd311261ad491314fc48d791da51c182a4a6a136a885491217d32c9193f286224618ed28e25c5089d26a7c8b919217a3e460a3217a8f8768f922e958a485f0ee15c8b07d2bc325072c45394729a24cc11332c4b587113a26c21ca911a29454d0b2461928e95d33a1312c4ad16a28c768518ba1262b4690c11925bc9a860a165b44e8ed2a68b85394241c45c850cb0b54b45787722e23432ca914e23ae2848a3227421c538b52b4544bd3e49559c0a32b62d4f960c958c89171da29ca18c91721b49c9828884d45898241c5b854946152ae8648da1524d86490a272184d88ed2f25451d112654a9947085a2e968a8a4a0a9324588d711a544324bd52421428e9a92d3047695d3624a86549511a294ae8a1444256589792d43049d1472e53d09c9525b4c49792d25346589d2920a54e4e111647429d3521610a5244e8a1544488d70a18934e44e48b1866c4ca9712f24744a98247c2f53d11d1f47680dabb9432f52514945c214a882c9824e5110c32e505))
(br 92
(k 7 21 0x214b309e888770f24f82cd1721c4949b0b33241fced111182388b10531823b4a31521821528b9061394946109b1669084f8c947c272304b320a4848b8571522145286911a5388883b49f0a69c8b119e48428ca727621430a0e1464444e8679da45cf90548a759c28d052b427c599072d42b42a8b120a0e2838a994613cc3)
(br 78
(k 9 30 0xfc18276a5a7244f8588ee0a24287695a2dca38910c13844848298620e6783e8398d227c428958e225a5b89a86955c2c99604932c568f20f21c258882a022448d0a913e47ca1aca0aca865887914332ccf991306162349210b10b42488546441c30d052664ec67ccf08559c599f20b755c20c2548750c548b308b27c3b8a794e09515aa19ae22225a2dd4328e0b8958c141413e0fcc11ae9d84383898244424cb70c62bc398a70c12a4458b30eebf818cc113e29c5ba1612d3e48c99e4cd5309f04a94930c9d9f22cc3b93314e444a30a38c11861a465a32224529052461162cc4d88d0e21e448a2292824c8b10709b1073045692a8ca56608ad28e3e48b0439628889da2a49426d232661622b4830952bc254568871e44045b81c9822c85b9c261822d1145c2555b08353c494771071da50ca90b12cc45c9f0b342c2863887c95a20c4447d0b2222598519122424284f9c26783b4b720e3845487912228c5288d16616e7c94e0b125449c4a9124644cca915a2446089091645c5989aa4a286709ae053a4256c859232aa4cca29c22428294927a4d44d50108d12424c7712141c4851115a2223a925045a0a384c1111111484b312528c4a89107d1660ee4584596e0c222d2513e2424946b8e123215c548f22d4b132d7d0b129e9a86310628ca89a330642c9e92313312288888a425ccbf89996655ccb10e14f48cb7099a9eb389193647c48c6093b1da21c8f89b0a92dd4308720a574ad9492668386594321612a99899a2e6b8a18d72662dc1786ba76a988382b87150ca488ba663849298625a21c5b8631365b4a491928e49ca78b510748c4591714e1dc4895b2ae2cc4f93b3e42a61cc4295716a1dcf922232c3e8e121622c9186596745c45d2513b27c284b333d6f)
(k 9 24 0x1dc2225089e9113248530635c5e8a91620791422c49a9494452112159c38488a160b12a435cb5142116528c922a27c4f4bd30642cb71214ec35d0507ca5a166588a514214e16a6b98612a3e5510f926653d8b0769924f8b5896a865485989999267c8294f23e2dc33c7942c50c9994f23e484bd0bd1862d4539572669d946242624618a70a62dc5a87d11a2ce41ca18b7058a32a688d20a5241e5892a43e4c48c316a968658664cb1e53908c8b54b48a9492722a8909234c42426597a2cc4389f12e5a8490b20f4539311164e44689516e2e851d3925a33c6186b0ba2f4438b13841c216a3c996154968710d630c6785d10e3b44690a1012c470853262464910b112221c6193917a4c4769070e22dd2502f28c8724a84f8f2186989710d24043687d07d24448480a0a1345e4850a74e429c5b84f9627089189093e2c44a9522f22c44f8b30e27698209b0aa242839014fca487c8a91e49c9190c317a45890a4a2449680aa5b87935c5989117a22cb10b517a6783c92d32410a8b9210b11f424cb51064941548b9930f24d845d933064849e95724a214a18cf1061ad2d09b2dc5985ba7629c63c1a458a7e24c91080ae617c6b87725a4948b94f19e60c9e916658e6a28ad)))))
(br 125
(br 133
(k 9 27 0xcb2c52d23e34434e3453529a4dc998a7b06384a39aa2dc32cb509689a95359c459f253cb0a861a23551d24a12d19649567524494a395f2ca1969a8b72745c42a26a94d16e29ac18b511e7c8a929e4dc8e95d0f9524951352c257c999492fa494a3a8a24a1c2a893f12a26a68b3e0ed16e96868a3a608678b145429c6084f8e128c478d516e19e7c9921512ba29e9387ca9a4b4608a1a2ec192b2924fca39454c43e42d2354a6b223e4489791151f25a96222a648a897212245899a6e2142c4a49828885c8448b91a27c8519c250c2e51d1921a252495931444b084f88722e929350c91468a82dca312521ca913113723c688f92fa24aa1864aa626e8e89ba6a2a6888a4a2a1526a8b92c41f24a8e151429c2c53125a4548e9492ae124458b326a172888608cb26a2cc549923e450cb09a225a32c730cb1dc1cd530ed222494598a90ea22c4689299224aa289fa2a478688f92224388891533c15c4b9aa3cab255cc993f29e5c4af9472b22c4a189fa5a1f28b9aa2ae3457d16a2ca57cac9472aea285e92b25a6086a88b91e55cc912d0c8a5a25aa89f2a9857d5347c58515131474355370c909732d491315345642a2479372aea99430c10e22f46893131a604ac9aa58450c6a92b275110a4a2230c2a93725a274959434953d)
(br 139
(k 9 28 0x54cae841a5aac8ac9865c46a96913a24c7c8ada36136a69651592b632c60937524688cf0d125425a708b71aa4dd1d1594546649b8952de888385252224dc4e91b15a354618ac99e958bda7e23a938aca6a1694dcada6224a24aa38c927e5944b53725649c9a8c1a2216924e0cd832921ccac99f1662f661a621966788d8b4a4a1f296865a924e8a48b49492be88a2a1f22cc969721432d24dc9a94760c438730f259ca98b91923b4d52c43044a8b5142166588d1116143494b48d11cc50ccb0ca0e69585893a22ab693714346c8e8a1a4e4d418223d1b14a45424d432ae4dc3289d24a548588a919230cb08cf10e54c3c9aa1521626084ea2a4dc30d4516a3444c5592a65b89293522446cab9594b424cb097d1664ac60c5f5432e226ca4959514a98af2d25348e9f29e89b8aa9892b225a5b8af29e23ab0849a9224a93820caf09d35c574930d121c514b723a49d4314f286ab8aa94344410e35d434dc2f4678a92cd5b11e08da3a54c928b12e2548b319e164a48790d72842a65b9f21523e5610a93442d25ecaf8a9ade494b728a5843c9490ae4dc4e8b33041624794313a46d114f44f40b722439a7a8e85b9f2294b09251c22b427e9e9434445c95930c4742dc58a6e4fcc788919e6545482e511162ac88eb1232c4dd71088972be86791a26e2dd5b28a2a62ba5148f27e4dcbd4541624e91b2229a84b9272ba4b4584ad08f4f49a94509e91e514968ad24e7c86896616e54ca79b33364fc258b111a15c384589a913629ca28a118c4f52d1836642dc931663447ca3615d54d3708f1534954906513a2bc478b48f22c4a495916115c50c9f1664dcc105715350d573b521)
(br 124
(br 103
(k 7 28 0x26a4ac9e9332ca4c4a48b52b21594ad450ad4b417283a8e13ab091f1214741723884eade5c4649472924b48e9590ba2445a9620ad2154d05c89a8e656965322564a28b08ca4f48e94923e2cea693354c50c8ea2614354c018534e443aa25e4b895b2665f4ae94d10a51ca29591061fcc188b08709524cac96d32255c298730ee22c41a5a26a41d3d12d2e45b8972c2272888a2a262cc989aa16a2449e89715a2bc5891d222484cb)
(k 9 32 0x3890623c306419aa214b996719266c13d4acd51922f42754723a46d392a25bc5a9a328a22c4e9112b65cc9f95927a4cc8f92d41c4b8588369aa2d4989910a623cad0b132c28e8da2649823c6a91123e498b32264c4ab92b23a4d4939670cc2b459cd526613928a54c9f93d24e4392d51c63046d4341d5f11b2bc274a714625a2722d496a9a1594acb08cb4d43844d9262be8f81aa2bccca6a998b510e49d1309689b16a594298b913a49c9a93151c4b1472c432c6a89d4448e93e10a444c78af2fe14cb899712e29c938492ae60cac9352ee5843290714623e478b91964c49e94513a9085e850d2d12d54c5a91e27ab0847a262625883104b5532224e48f4842d4909732a6af89c93125a5789085dd2124c2a454d3944c968989a28d8a18873222361529e94d25a2b2688c914257d4515917a2b45513d584630d128c2569e84f8a515a55d2d2262f4a695f13546c544a3222154d51830a644c8d86b0c6444a3857d3528c9d2dc55c15957c70a72554b694926213a5893d11b5145a9a712e29abba562629f8a9895a7e90854d3d3364c44f53f4443844b9112b22dc6a888a7a41c3555f11b4c454d4d12d2d43553911126a3fa3e14504b4f55333e46c6496514a444c093126a5648389713ea1890890a3e4e5130969432424f4b88286eba5aa9890a26a88a9b3e2a6d3977131594198b52b227a88896b1e2424f89eabec18318752da25ac184fa6a5dc57895abe26a9f89095a554a4867c95a6a4fd071432f418d652c21422c45c96129254c5795f27a4fd4d12b15a5b4aa94927a5c4b092114a2d4a2a7227a3069ca2215a2dd133b426aab82dd5111b2a29ca862a2aa896a924c49e91f47459c3545c8791621aa274b715a4f431a5a5844d51113925a29c8f93f1c254c5b88f2225251b11b2b2a28c186527a6bcaba262ce16e968b513e8e8bd51cc3))
(br 118
(k 9 26 0x45443a7e2c4244bd12d354568a916617a4e52b1592548d9270cf64428e4dcae8cf15a5a4549c25651315f28c4b53d0ac9a24acb709983c8b1544a68e119244d4724e4945996160c35c6092648428c912e55f1162cc968a91ae2bc514cf14551d392a62dc8993d06911a9089097a0d2324a105ba42588839372e254c4994316e494b088b1662e45493a17a30c679512ca4cca395a0c328c938652364dc45846c9c8bd2a4ac8c92dca38cf3842e5494d43044e42722a5532be1e5212ce30d1b2b2544a48618e61c2678708ca19e324b911b16e2a483818651947236b39350ea304b90c35c42dccf1071cca49a20d10aa4f91b11654cb489718224c6b9711062a4428a515a29c5889c96e6a8679668e838835d5314e304568d514695824d2b57c5654712b2dc4f51b12560c27ca3a660f28e89e92b4fc272688a11221165c99e0b12e24a8c115334423c689c26544e9611535243055f0d724c15c8d85d32a2c44388322c2863c8e12f42c41e4bd1a229c518871cc5dc5691d33d210872cd11)
(br 136
(k 8 23 0x3185989f10e4dc6194326a24460c6a89133cb10b126a5b86a846aa230c5b8a5262284385650a1254594af17a1c22a29586b1a2134c111f266518544c15c4182a89432c254d3f06093e284a997116e2f41e49514a10a6784290e3a833d3f5e42d49f8d1172588a3a922864fc9892b2da1723995f2c21666786316e8aab214713aa189b2720c63f8a50d513a6786191a0c12145a89d2dc2eee894336e2a68d9490a71cc4e95f4ac3044a8d219e27468a6a19e59a7a9c8c10a130c428b515a2344e4d1162654438a989527aaf8618e613e4e8a9a920c613e588f213e5c84e84f97220c4985d0ee32c2486091e13e3991b15a60ce113d23e274708b929423ea995110e1cc9a8a527a16e6b8cb1422c48b1590959869b93f2e232c5b93517727447d5f33c33cb30cf0619494dc3848f15357c7911d46c1e53d26a1864d8b72f521)
(k 9 29 0xd709992523e9c95127c838711472dc226a8a6e0b392249456aa22a48f86122646cab94326e5185197a25a618999510519c2688b33122549d0e113a3244e4a887117a2cd1333c28c5e89f2841aa46c910e2124c48c316e41c9289d2c40cf4b4e119254c508b71392c2594a956433d3d09d13d28e2bca90f2988689432663246595909f2a4a39072262dc2dc711424c5450bd15a35c688cf28632c54a420d530c6793328651c544b10c346c4e92115a41c38972322a483452128e564244cb0cb3241cd350b72143c94920e186519511391c49092d24e4f8e12664dc538972ae15f28cc31165dca38852a65c94d1534945684b5391921e415c658a34844d5072922b4a888529a4a85b8732a42b4b307315f484bd09b8b74849692723e5449994709657c2f4d115224c5998210e18d32e5f4a89132c24b4a197927257d211474d46496e5241e46486097a6184f4a91c24d4a4a621575449085ba7a59cc189ca8e689331668d828d5125a1c2a393514733c369a21dca988311624c528a92ae46c5685494e35c2a4b74e4544708ad2d256ca68a564409f4e46485d0d21d4498971e4529690aaac854a7a0c39a2a89621265987097a28e5453115109c986244b884b16e1b49f24e35c538a90d25345e8b12d2324498e1262608853551d))))))
(br 107
(br 124
(br 106
(k 8 25 0x24c6d5442543b52321621c5385512e10eae87692614c29cad0934145351724445c4997e0bf27459cad063294a68b72c24448c8e222e5e9214443095d122534ec8859161161489c8511142989c9121c40c29687130c53449ca5404254bd1235842469e93a1864b51922e038aa2968af0ad1b44f58d0a5274295270a54645ea42242554a68912a224e9ca0a3c8b589192225648c969211864983c91220a5b8ed5142cc17c890ee0f24e86512229c85852a2e1446794d031a8642c578a724e1fc4892a1d45b853895116438458c3414850b71231212468b8a767c5e84592324c24c4d2ba1164389ea76242242439174b44ed8523e25a99849ad61612550b06216121c9d0ed2c2574c09671125948f9332324b4a696b2163c8b88792425195219e1166192b07959c9190b22e0368775149d2aa5350511915a9989897a2fce1)
(k 9 25 0x229625795a7684b15d2728888b9452343b50b10e385530a31230fc611161da428cf2ae14c7314e03e15729ca88e61524848b050a5667c359832a22b4588653b42a850ac22d65796e24683828c318a70aa5442c8850852221435441ea42524918ed2b4285450712f428561116142838e642c529860af9469c885162444b792d2fe50c83a664ec27aa28a19862fc54d1112d41c8282b45090130ca28af1522c483a420b754c5153f0794e42dca915e59c83a461523844689116213c5387710e5189f8b715e27248485986384a8ac24784590716e28a919012ba5842991f2624f48284389510a28a214a10a11c24c4b29512b42856127a0e23c8d89626189190753c3b456a2e16150c4590756c286514468a29629a95322e998449071c2584b592331e5ec3b8a927e2cca788b22e1174848395a5153b0b71334c4c696928a4b4c893d42c23ca72744849190b09e9210ba4b44da8a27a918b314e2bc88a2e1620932a4a6a8a4e4a88af4cc2c4550a912d23c6d0a308b4856108f1c24289e9222722c4cf15a294cb))
(br 84
(br 112
(k 8 27 0x12d45d1b1232c42c5150a63545693523e08b90a8d8533b43053312611d33e15caea464d46a9831824549b88d0f251818c46a464dca69152024743c9612724d4cb0932923b52b0318c12c49693727e2743c8a71169d8528cb1ac4d4519172c25b891845a3a57c578c156c4792b246224aa9452dc5552d32a28a8a841aae2460d2ab96f33650c9b88da3a4386087d2c42b53511749428c459aa11b56c328cb1aa4b4929352942743999526a3543b9231964991f48445c202ca8ed12227e4691d48c9a8a50a628cbf08ba8a574b482c52314a96858a621624984e9da24a4c5830bf4542c52b12d4050b)
(k 9 29 0x2dcb107d30429e90979292214a69252665ac48539073464b0a3a26a22d011012342c421d2316e4782dc46a3a4cc9193915c1628592611e2dc9d0cb13a484a50d62023049592a22a0712de3042243087d1994044396946c9289d2dcc78a690b24c15e5b8989828c962236a48571531cc8ea426aca286533261ca693123222a524989194fc18813c6922c288af0f2126588908ae5e824a9093110e15cb117a528959432464dc999490961332c4b7a6a1e410e308450d24d44e88b10a49898a3a2b426258a362365286b5ac22a215012342348c8a5585171461462f43c88b2d645c45c4d46153b2a627aa196e23a21c4789612a1c84384508322ca513d2769c89e8a348c46d1f2569082462cc5188f2562b6c493b65cbe85f4c43897910e47c449620612c432c91a4228c5388b29a54cb59992ca4e4bcace06348d3311f4642544789d0b10dc2c53311b244918790a629c45847931304b0a1623413b2c5312e22443c96118221c2993924223a2c53d24cd516711b2ae28c6a8b494a2f48a9626042365193b58426a16e9daa60a72dd1d10e13d46cb093711b46432a8da866a82dca715caf96d0d548c8a94917b2f40e28d96228654c3c87116248c9a96d22a26a5e95f24e4e4569496241b42da438b725a29d1b0e62da3c9492be23ca30918b70d2438b30a61ccaf8af2a6ab83188714a55c588bd49448c6aa5630a4ac2987923a45c5788f07f12b355231462f496926908b39222342a62f4a29191216251b24e4b4b29491264e4838479465342468dace4d446d370694cc5744987342c20c519072942dcb393a26e514aa92d0a3534a485ba6a2ce8384797a2349e8912c5013b43b48c9210ed294bf))
(br 94
(k 9 31 0x11e49c4f48888f5248f95b2564eca792724a909820f2ae8b70e224a2a247c76a424d4499112027086188e9c24042d08d4c410146d212a24f48288d0ec0fa1e4838cf202908930932c45713d1122c89094206d5247308eaa22a8a98cf23a30cbb90720230849488aa25142a2a48f23849105ad3752488a2a1c24046507905711d22e0c6ad83e9da1c4caa364ac3c87099624d2120e13b4848f29a1c21e5510691542625892120e574a69051daa48448b72d65747094d1da8082c52515a8a8524e15142c4829512a640443893145224911310c11a43c8b2292196589b505a292248710c257448873149454808479c288ad21824842c8aea62182245012466a82244447912a589011c2284838b70e25a89084596e21c479332a245418c2e8a50c116e4754311a14443a7a0fa5bd4d16f24c2d47084a98245501121514182919aa0f2454890a11513053508d9c209a60a761aa6786a86aace488708ad3b41262f650c9a95130c9398257411e6195b484285251212dc76a0a9c826a5886a94524c4d5210932b4c10934540f2909da1822244d9154e45a82d473244528cf1352dc18258a3a16a1c418cc144519)
(k 9 29 0x908b4a025948e96719e4f55324a32ca6841a324d41193117d2c2534930b14ac18258a660bf5a433d21444485230a51422769c8988cf11b3847690b22e5849a9514145a89a93a06d42ca88ed46422260a025e44146a912053a76708572b61128e93d15b0d28b87086524c4747103e8d26a84ea020893045d0e10c32b5390c144426c568a720224c7909d3b410e164e12d426c4487933c0fa6a90710627434937186474a50bb9170e2618cf2852111113d4e45286599e224305310c1404bc91924424445ce12fc8b12101cc872b44e83b9262425a88d97e4d49984591a7093d2020e146ca690123248488883126589070b39625349d93509e1ac9e86d23a5cca1961117414cb0919331dc49961286214ab94d27241c8091116a678609114dc5189088b15a274ab8a722a24421c6d096164468c3182478ed5241172c4c10da4b44289d1462fc468cf1263b4d097120a1840c83912208aa2e444a68b52e26646a9624d4bc95320a22c690d51824d4cc97914a8084acc30c11462c8bf27a1846788894a4b4444690c32148a8b512b1248e8ed2922353909aa7240422e58a6238824d2b0931aa608f220a14e60a72214bc87724e1c458917354858730c21e4348511221d44689d22a5245291d16a44813d2dcae917444a89422ba82860a02144438ad13a2243a84449a9011a49e95122a4ac389052462d26096218618656c8aa22a485688f08f284428a30e2768348ed13a26c1a4931123c8284b71da2c4a509d14241c2b549272678808388f229c2c51735521254234222568ed0d222e3b52108d8f2519152c45a8a50518ad33c9d0a12144982751730433d3913117126a8c84a8f20634ed2109d33c24234aba1828089a94e13a7685889545c4cc9da720611e52311a6a833d191193544d8531465442c50523a584305310ba48c768b511a16442939194b3))))
(br 103
(br 106
(br 144
(k 8 29 0x3842e49d93d0a662cbc92b23e44c418f232c348b71da28c1da114459790d22dc519067c86189315d3b4ad16614613a3a84e91a2cc56caf16e1fc1e49708d1c41e84e8920ea9c8513440ea27c348931163c88d2723e44acb30ca4288981ccd150cae93b0ed4645b88d23e1da164b491923a5747107148c11d790f945c438238d222c118b32542ce7c8933e49588b2ae4e8a332232c2e8872f22349c8852e21a4598b72461a25749d8b70d247d110932e447c4593f22632c5f92516e1645188d2ce708ad184286458b323e494b891913a2547694a0831266185d1da08c9d8b714a48cbc9171661262c9191161a43b4ad40451468919202234bd0e115a2953113b03091622e9d97912e21c2cd2b08b4942e4d10fe41d431460f2918275452ba4948eab21a21fd130d147cb1)
(k 9 36 0x4a8c4a564ec9e983332112ac9614d4a184910a51c51505266a89132462cc8b93109a8839433025c48b97923e689310772343453d126489351865649e87541c1988d12e20e438a312620c3b8bf0ed45c4ac99a264e8b713124e27a8f877196578309667c844d350fa2343a92310626a1dc5191322e4e9313840843c9172466648593d20a2dc318930ea2c85993153426644a3a133143274a28b715e1245996126268a4a2b21e49a8930c2544708688e22444ac8b91d0fa4c4249591a21649520a6045ba2222212a4887723a4948b95a0791227c8e12023489985faa24442c9251461c49aa321f220c9287d0b24f45448920e44c3497a1225284f8af20a44cac8e12322942c8b32e412a898cb03c97a05f2bca892a3f8690828fa318730a320c10a5190e4641f4e112315e44c8c8ee1270ee21c3f86d1066897e10e4983e4cb17e1dc8b0770772fc4985310a20cb90ae9c21843f88092a4cc769252325287c8ed2b42e426a519a24647692515a254b30e12dd390465330b34c49e88b2744d55931a2bcc08310951c2a88bd202146448b908a344b106185190ea89472861d4498a524e13e288ad3426241e4b10d20b298917051a6a274b89591261649889546421c518bf083174348750ee106498cb0a193a27c939472544c4ad1332bc275190792cc49c8c9727c85f8cb1061dc1229aa2622c564591374cc9291709d4c4e11130af3444d4b12dd2d))
(br 92
(k 8 25 0x24213a7c845a7221c648439362d45284395e13a588489421da485150588531062bc4b9161dc2c9393160ee8a8a12561ac3f84f0932444388f94a1b51112b16620c3b85152354c48c8d12320a484d112547461d071f2222a888f87f11120c8b86d30c41d330c31874446b0a513a284598554ec26ca891d2764848397e1172fc43a161f227448cb344c85088841c732fc2ba869093524e45c4b87f1641988309710730c4885708d1648b08ba463b8a298b26e25c938e10d246461a3e54c20e4f8832a652427d17142125332160713451309f11c1d46b0c30932224589f06644c35a562223246d09f09f294a99051c2324998130710cc5887511a44c1711d1a2298b31e4186294a292148c8591d1f296842c6193311d1b49a9f2294918611da2ce92861a3e4e4ad)
(br 78
(k 9 25 0x988d20ee8c88b96625445cd12c420c3b89b1461cc388872b44984d48299654c5183f2e2245230188d1494908710cb294a88388a2415590a61641231c4d1126294828912322547911205728ca10a1214b0810a688610520e44885289244c344b10429a2bc83095a6584f94613e1dc9a91215a8c8a123e708494d11667684588c8e145c45ca110e5e48f8ed20a28c898892dc16115a89989186344459172924f44290b20a1469985a8b74c444d450ad0b528d2b0a30da15cbf1214b416e36a3e22e59a867c842899aa24ed3516f164ac88b2b62dc429472861131c49398917ea28b53e421523045a6a48c5652b26e2d52114a1f216f484c3414214909472924ec488a52462dc5aa7a45448d250491f48fa0e0619f2284659255841e57920a384918285612469087ca162c4584659222621225f82dd61484c88b124a59482ad21a23e4859332ba48d5902d14a3848596524a5a8908b20e22b4518b71628c8a8a560b22d29589d8a49594ac7c8bf0b12764d52723251c838959351f2464a4a86256a8aba2b29180d4b11a2116388931c22864aca124690ade1a20bf5843ca92154388688b35a45b91f1494f45a4a12b23842ca2a09260c9a8a49f24dc709510a892b1e4348f9166ac8a4a4a162125050d1164b68828cb13e4893d1592560791649aad624c3a9710d21dc49d232762dc27ce14844f49083e962345155f511)
(k 9 30 0x2f48a8b527c8c8830d614d32cb12f225c226a196e47c618530fa1a23e4490911961f45d09f5242c53114d16a4b5011055841da5a88d0f24c4850b538441c68a4a16a254388e124c3e43c8b51a259862479122254368b30a6584458850e24d88a86525a25a4890145cc9892b0612cb98932264149a93b32c22d070a64e48f8ac88b96224c838ed1c25a85890e1a22c4b7117196598a48892322f49c8792b42142c47c9173449f02c96642c4a8ad2664fc5788b06e224b587113645c3587d0be2fc464568890fa1c415a1249c85d22a215870e24fc830472fc2b851a4a0270bf1ace392537662c5fd0b2ce1f45994630c1d93f55c2b4af1160063e45e8b124244c5693612521c8b86e17d4312514c28d1f06d16a1a23e8850852345689314a1364596e0d12dc4cd6b2162fc598358b3272ab8aba7616e298eea98e628488826a838772862f44d890a263848b942142988908bd16a21c468a526226ca308513928c50c5090541c578888b22725b8b53444e428d1124413628c989a2a4870ace1c245c6890b2222fd251151114e44292d1c22d4cb03514616a389620a62dc658e11a44948895907907d245050d14741e545085256968494632a69f89991d3b430668a2612244465a6a06350c8b1111161dc3584b2a68b992015d1150c828b3a162d4cb0b54cc3b858a2654c4845a946192448530a34042f4ad10a1165b8c31da3844fc88885a4a1e43a88b23e54c2c5132762a24292d10e1122c4b70cb2bc619a20952626887d1da4fc458af1860dc928889362228587727c16b0330c49b1162d4c99962865b8c345c4049d85aa264cd071cc3442868c996256214898ed484494e10e14c4565610cb22c48501117089344b08e12625b8a495941c464bd19537))))
(br 133
(k 9 30 0x3d24c2c44e860a0a50ca78e124d1724a28c0f2548c225c1dcb323c4ec5489516651c95899a6e0e617a324588852462a44b2564949b8ee01246b52126298518b11826882a44a88345cc594f2461b4929571a24dc2d846126c784e95125a304328130464dc918a30a69384b828c8f26a1b4918770a61cc4b1fc12a38424d052a4208499361743f8130c12463449687513c12c770a61cc0ea479464d4958ae28a0b145c1a42713625a238968aa0dc4b8910d15448891e14c1921848f17a1265894f06e1fc2989146cf905999209c4e8830e627e2ccd509e4ac4cc930ee2f8a50c61311c23e98b0935840d82922255c4b9273060ca9b8a30a18bd26a4753722e1949385f2ae3e423cb127e4444d9a21528284dcd130411c454b091918251a4a0ca23c5892d0dc324808a5222182588f925691803d12c7724e17c8f14659849c519c207a2445196214a3c8952224649d09d24e4fc7c89316653c2f54514c9f0498950ee589271a2444175370971242a45713a4743186914a5a84f9232ce096248ac96620a6a83308293e4e83b88d8ae1d4598259aa4b42f89d28c4f45986917a414939470b60c14cd170bd4fc13ce113e29e4fd230a31e48f085122274348a50b318c7302f17a1462b86506649c244399aa4dc1d53313e2740fa2b91e1524684894a4a94e13e514046a793b236a183694364c48c3304f54420c9d91712e13c4fb0611b25a4447c94f2c4188552a21d45e8e628a8a9370b127448c49a0a27a2996e09f1a270875246514348a1a7e2c49a8f922e20c5146091d2222449a8ad1623e45a96f12e4983b8468ae248a8a0a13613c518930ee4d45a8d11172c51b147070a864fd37246444498c918c20c4b93314624c4f91929413e1a23190522249c5144b26e5893a12245c3449d1624cc42893354bf)
(k 8 23 0x2c460925272829830ea4ec2d4bd22208eb091d1921240ae29d231011f4928d12264cca384fc8d091a429a96508d4cc93890a0a0f29293e1528e8ae9234442764cc9f544d509d1ac2fc24c51a0a57c99897226b78a682fcf94ec5e8d115229e57849a0a0fa5389aaee57c35a3616a39824627a424d48e8515011aa49448d5b12644d0510558413c68aa21a22e91505e50128e8293a2263881aa7a254354688f927a454928b52c444c3453b1ac26c498733248896e28e554554b74dc1dc9f2426a83617aa285b0d625c4e9370e68981f20da263a80db4e236354c911b26e5ac6089d28a48493a0a5dcc9882a6628cad84b22218d8b)))))))))
(br 96
(br 113
(br 97
(br 75
(k 9 25 0x932844a88f0951d4328cb0fa2242249914d12539c798ed23a578850a10952c4429452224ad210b1154254e10fe058895484428890feab84a89e4949986526c2544c8d50b2444769452422244393a22e3b49096a111524649191325b4999352fe1f44486512a4088c840a422427097216a10e40a2a2420d464917112464554b91514ac2d90b1261d49981369ea2e12a908892322e5151325a4a2826c812c4a706948c8891c22bcab85884a4589d1192d44746a97222e538cb4848a94d15742c48458a8a116bf83e92a232284c910b4ad3f1152421ce17b3250b07f1a46a8ed132404545354f45c8799454644f54d11d29a45c3f89310e25569098a960ec439332421028d88b092a169589e9360754f44d0b14641743c9552644f4651721624e88e12a23a9096a27a1329a93123e4cc5c52b05d45d112cc1212049b0a60ec2c9671265a42055128a22a9f94d2563b42550b13203f26cb308896613616aa1a422429f84a9c2256768c651cfb)
(br 138
(k 8 28 0xf4a71429f87f22e58c4e96f2ee55ca184a91e2ae0fcbb8a622e9b8b942c0ac932d648414e3f99654c2420fe5e996738224791661d825e5387f0fa15c3c8bd174b58cb16a2845c92113a20c2848f12c2cc55cf307f23cfb08b97b27e19c4986329c5a8b914223c1e8b326c4ad130e711e358ac8bd0672b48992106b2e49791d1662327395312a1365381f21c2f429d4b1f632c8c89b10a14e3189d12a1ac8992f0a739c29c930670bc5c8779021de2f852ca72cc29c4a8450b2274648751322e4408832863ec598931fc2b45e8b33cc5b0e103ca223584cd2b2f4384aa93926223c50875132464e70965249182ba8614e76852c2d92d21c8c94915a29c48cbd1da12c4488f0ea7785086312a79852ca70fe59850c9523e4c44c8b31428e8a19f632caf)
(br 156
(k 9 23 0x21422c25435ace1e8072aa11c871661161c28d9ce112ab85994212a21c632bc18c7f0e71664c88c89e26c2cc3c8a11121d4648d513239c2cd191c21c43f93f12a478b91a712a264708fb0fe12a7996b19615c4d94e09593f254af1c21c44d8f34dc10e4793526e29c29cf32d62321669a9ce44c7094719c4bc578b528e154368578ce0ec29c29c2b24a2645b0a75ec6a52b13744c29c3d0892364384489939c46c4a8f32a644c9297b0b6126569430e219c5a89e14e50825411c9310e578831662b4348a109e19c8b1372f619ccb13123228ea184b0aa32c5a9510fe19ca692f12344c1988723c07d29c4f2262549b2f413ca893d292484452423849e8ed29a524850da1363c87d11210e32847aae0871acb30b31fc22c4d92a1c2264b50ed11e2ccbd1212d626c3a95a07526a4a87990e534448889ce2d6918438993842844b09910e4b46a933332478439533b416c4797a5783b4439365385dcaca2229c9a95312352c998ed4acef)
(br 165
(k 9 30 0x5e9494948d91d0b127a1fc498ad0ea5249f9a54c4384888ef2541de2f535154899610bd0ef4d41ac952922e49fa32404222738671324dc579534ac24c4787d0f23cc1e49912a136439662324f49888f1722cc9d0ef29a4649295923a0d6598cb21412a65c4783d3841f8510a760c5084796211c284a38ce69c5c4b30a73cc54d4d0f252440935256538711ce1542489508f2b4174ef05d2842c8c69120ce1e83687f26c4597a0e74c4b50572da4bd770c792b13c999772a623c8f84c48f51ca6ace13d5b447470aa61de8f85e9061de4d4470e74ac598ac94217a2241e94e1b4af0270f239c4ac5f16650cd789a9de20c8f853a4a12a06c5ca7a0a74d54729a24abb82795328e478979192565790e14e2549988f2744c44acef24a474475191ce42822c9502b29c438851724ac4e93329226c89a6ea88265490e71162f53112a2569e88f17228eb4870ab21deb08a4a4a09e2c247a32232898778bd11e4047393d21d450a705b21414221c3886b13632c4f09610e739011e63c8478439425244087523a24c8b04f2862867795a2d429c9d05691d21c590e70e11e44d92a09e1de538750aa09e22c2b4ef1623485690214e8e81908f2542b45907789e48cb59771ce3b40ca920d24e8920a716c8904795a09e5381e93a2d42b8be1e614e278472ae2044789b0ad21c429770e222c2b88e96a1ce4989d1fc52479a3227e3bc958630922564f48b1471c41d41c8892140571e444adaa1845aae0d6438b6a3214e9a86d2bc16d2545707921c5389b16216a348bd2320f53706d18b22c4d8830a724c24cd52e40da2bc8704b0d624ce70b61fc23253b4e08b21cd392f0febb8b52cd21)
(k 9 26 0x1172b47f04a83a9c28b9251de44426d210c90b21a44d9132424bc359531f60f4ad0ad10219c738710ea24c6d06b1265091e0ce5992b05e89526ca983b0ea48c0fe319632ae0ecfb1062cc7786709516c524cb1724d45092b1352f64c4a88e124ca70b3091a4245ca1a363bc338c926a42cac91311b38446d2b07f40450ce717b16ca288b21c3bc49853a562d42d86b0a746c7d90b10429c709132e247c9195322e284389352865ec5a86b0ce22c858a9ad28e84d83f8909de538fb0d60fe242538be298832262543586313a1c44389b0ef2845a91e10b2224c4ef0fe27a538ce25e4844fca712321cb3077b4a28e45c9b1f61f69096b196b181e69091d13c6489929a38431896a2e8d88ba66063246264ab84b3bc1f91722c11e6489904f29c19c3f9132e4571132464bc4bd174ac29c44cef1da17459aa20c923a4a9191721b44489d26620c4acef0ce13a4589911d12a508339667385c8751262244e8a113260cb583f94e14e8d8411960fe359130a72540fe53a6e0f22548b12310b2367085d1422648e8459661fc8711711619c658a7166738478b39f63bcb5aa610e38485a56b785384e9162643186b1024fc29d1710624c7384d8fe2cc658fb16c8508c8a1292d28932da1661c8a71121e44c8cb1f64acaf)))))
(br 95
(br 121
(k 8 25 0x9f9724294f12a4986590611746d5b14f06c3186715e21ca985888715e2e45b0318b527e3b4439534854b1170c612a16d4b23e1d84b05b22e8a85a49e93145d0b09514e46d6f18f28c28c6b13519656c8f8b508746d391550b4aca584768a709aa723e932214384970e126a51d5907d2aa8b88104ca6a8c92d26214e9084d097119254b1087274264a32a406b21c6711125c3b896a2e29e07f45c25a1698829a4222e8c8abaf622e42cb52cc09ea589513a5ac4d4870ce1064b84b9111ac4d59b0b118c25c57aee04e51835aa61224d4258a2a32444b68a942c1da6a8871929684c93d30e514aa92d1664c48b94f2662d89893324248d150ed25a45c5a8a7076264999232d6bd8438ed29e2749c8771320ecb59332462d455c5312229c1fd1b04c8c6258a356cef)
(br 112
(k 8 20 0xa486b4bd4b21c8e8a323632c4b50b07d12a1628591d27e4584589a4544d418cb10ed4e4198952360fc2b90b126455231231d44d4a48972a22b48c9111462e4499022d4568a9494ab94e458830fe15c254538b62461584591e1264b8a30a91ac2c64999624a29c65a5e1268da4210a22c4082d92a172498a30932d4770525252625a42c46b1728592127221629d1103d4d419c4385ac8750cbb83307e1fc21d930761dd231a710e2b97f2ae2468d8a33bc9984589712214e15a459262643b4b52ca11e8a8539961221dc4a96221617c438c910204f22ced0fe28ab2897a2a4cc3241793104a4d41c8a70632c42f865b3e22c23c4d16cb1858a3654811e25a458cb204a90b92644b08b12d2b4494b114e4bcab8a28fe454b193349d17)
(k 9 33 0xa188588f06322c22c4f0964f45380aa9624c99a2208ba86319474c445ccb25a27a4d4a907512e26a5491731a5c4aa96523a4b56b11740450d4508722e59477a3633229d212ae1662a52f14b15c51488a4622c8aa2e1dcd196103e8c65994b0764449c91b12232c298990d623612d45cb32b652c6592328e1dc9c9650fa4745891324c2c42164c966bc845d3525aca88588b61c4745888728e5949c9230821ad2506d0a18c68b9570d64e4488993bc0ee5891522e258478ae0fe21c1b4690971ac588588fa1162588a945594455392a42a492859a2e9782d24b94b29e5449c822c8ba8e8884b2ca42c91b060470d643aae5b44889925eb59330938c659c2d9630a624c4c54f1233bc258b390e0fa2469895254c32d2f29c2a4599466484044794526442c56d01166438778ea0a90fa649115c415c9b8b354c52497a7e21622a31911266222bd8649020c942c570b34b441a2e22e12e8594b24c14b11cbd8b311e4395b2a616224e45a2e908888909164bcb295523a4948a8b92c21924c8571214b485896a0291852d47246152459210ea56cb883323a11e598a34e4ed06310e48445c4c50b0ae27418ca70ee4b95310a10a2bcb914b4bc12a9a92628c54c4749725e4cc1c87722e0ec2d88ba3655cb308b216918a191914710e9a8ef4e412e8589331e4e4a39230be44c4f07790e0564c89d1261269099322e25822e858c622e598af17248c4d499272272978a349cd5)))
(br 101
(br 115
(k 8 27 0x45ad2474888650672541165889324a1161943b89e1b9330fe162bb86b1061524b84987f27422c4a92f06a5683b96a0d24082c82548b91524c4b87f08c551472424782a87d02f484a30e12560824a8ea1c245c9911706e4884b4812422444e89912610619423c6707d1dcc98911261543a9622964549e87d2862e8ad0279265ac9293328623c31a5e1ac5a8be0fe19c53c4f27a2642e8ad25e254c984891e11e8a8a794629e23c9293328e1fd4b1062723b97a24653c9292f256474494ad0b3a6a9983f9322425aa2616211e538750ba1ac3389d2ee14c488b39460d229c8524a2d428d3912c2a4494b12861ac998a314f1465e87f12548418c9596a27a4c82a5312024648887924225d170774bc2f4978a39c225e8b94d09625c2a4c9222274358a323d27)
(k 9 33 0x7710259c5e98324652c18d2f12617a3f921064a9252c9c87f10a4fc9a9b73162243e8568158fa324a911747436824d172f43244884e2781369887d24e2785e8ce60c3a81f49b0ca4542d86d04d32424d4f0ea1e51708121426c9908e17c5714619212345cb123a28c90893a221528d93f04e22e5e8852720ee49d4b2c617c8b0670a7a2e4993f10a48448c8b5ac1e406a3189308e26c2f14b17c4f4331322622f4c905f17417c7d0499522150b25e0c616233896a38498278c64a82f51708b0338c63e8ae2f43b84b2c25348091525a4f48c86b4b13245843b96b2669783c88142d172a43a8458c92443188b2c4a893924246413ce10aa2141b8328ce1fc3c88597a1b4998858630962d94e23222c3c881264495130671ac123384648c64a831850d172deb49392a2455110bd0a9264458c90be1b42a87512a1f82646327418c45c812d414e1b53127212a9687529a52c13d2f10b2f42554707f4443b9130bd2d44c9260bd42ca323c45c384931325dca683f07d1025491313a22e568b525c49caf079117042a62ac93926a4741a8aaa5e60c2f54b0351629e82585e89e23822cb117c1268b92e264a711d0692c42592f04996258c5a86313c49c5f10616d2109794e3f89ea8616a2c85a8d644c18c3f8932261aca192a09696254836a6a57849c3492f29612622d2106612c238554b10da384428bd2664744984b26c4b43e8ce1c24b8648fe5391312a164359431324088b9211172b4408b50952c4a78bd2729f9e604b25e5381628ba6261cb192616445d6724a2d43e89917a28c25c9784e5dc1f94d2861fc919331062bd2b))
(br 87
(br 115
(k 9 28 0x1d4889de4544b85524e1c4494459c21fc338538c60fe33e5aca72a422d1d16613946c3c88b12a4649a876952246a783a8fa10a2692535446c4288912a20c4591d1353844b8b30ec25422c7794921c448a907212f0974d44895329247422d231c2254870874946327e2b82a8852561944187111228c22cb356423c4489112a1f49789c96635859a6608b2554716a06d2a4a886b0f2224a18ad1221d453c769664542cd1d07d2543543903ea86888768aa232354711211fc2b45484592a244149c21664acb524c25428c3bd1114e2549582c879106224e121c2cc9a89e92a4989589325c4b47d11b10a49c5980b24390a28c5088922c29c4a9c227224c318b324e7989c8b64ad212660fa254b51191de1ad1517404a8fe23d152d62d4a38a30d61b4a689c90a25cef12b49c2848b11124e4ac459672264fc9e99f5a48e8ac897a2a4948e947464256889432ca4fc919130fe28c4992f28e2d48e91946c4ad0108aa32404a926422c144950d615249d830ce02b48475072244494650a964c4843292e29a4bd2b0ba08b4655112b03e9520fa539b734a1ac8b1229683c8aa1213bcb52c42445088c8c61422445c86d23254ca692b25e43848a924fc9a8891521433b49323a142464478769222a43c8488b94945352b2cc22c1d5272c41624585d10e0c4338588c650c22c590a724c5c86d0d6708458930fe0825385d0870f222c3694211651854962228418b11529981e4b11c22ccb512c1f40e21e4a910e2724cb1a31a328c680e2244a8750ba244338548321622244e4710f44d48c92526251c568530fe12c2e8912422643a8891163681e86d28c0f4768255440643e8aa11614647895256694c98992d411e4f4b49552621b48b1de4ac9794349c2322b64cd2f16c4493111e474b5a2a12a21c4c88b2ccbd)
(br 121
(k 9 33 0x11d2aa5ed2712718c22c930439165b48e92f2a626d390b656c49c7736e908538369da26c5887d266548498b508b4853f1352724c89089b45411925c2a93536e28451842a4e1b449a4216c4c94f266454ad8ea08b08b21c97a4219c9381b0760873b43e95216c464b113f1dc2624d45491927a1b42a47712a285211da5385493226aa79330768a1926909350ee4cc554b12624fd4952c1162a488962152499f624e4744642fe8da6a61c9388b222538549f64fc3b57713612649c7f1271343b55307e598c497d0b15647695109744421c589c2262a681ca3210eb68a3a5a04a8ae5c51126426493a6a4544d49382da6647c968b154c284264888ed29a44c36aaa2cc9b3bc0ac9e8514e48b0b22b4d28890961c429c7512f1fc248550da244ab83d05728c51c830891163b8318538ba4bc3b07709351c5b13904a0f56909c8564c89892107924ca901ea722a44455719c4bd930b507a254b28451134749b1571527d829d2f09b0ee29d532d620c33897a4624c8ea2a27e4749e91108b4645a8552c45548a84da22594a691d2322429c935262296a7845947222594c1890a9646498af624254c25b0e1066149a97b4cc534fb49cbd)
(k 9 31 0x1522d4909da2c4bb91d1aa1622f58d12f654a792b11349417a3ca660563a89787a077354850d524e3b49ca5a14e12a22cb28bd384959350bd10a2255535a1f44bc25a4788b384a902b9c23c84e5350ee4644a8b325623c7795308f3849908517a8e88ea2610a3bc5488e83d29c9587f3542423e8b487a544b10489162844c9bb3224f44a9672fe19ce19ab10623c8989193529a474bf94f2863554b3262cc5183b25629697a4e438908b1106254971432561c23b52f0a61321424389622221c8f12e20c464a30bd26c358fb45421c448438ea2642a4b10770ac1d8851351ac4449708897a2b91505490e28e4e49927e1470965483b056454bd0ea474a99da1165952b07094e1d45892516a58c998538960d623c5c9112a250ca993f3b52f1461522c44c936246264ab94312a0ee15841aa623c2988b05708b29c58a8e28c2a4973556b15a2cc2a8390b623c4186b27a1fc388911121f49a84592a1aa9590e14e5e8918320ac3385e88916a978a589b0d64ac8ca2a087354a913910a27a54915264384114a900707a2a4bd13552461d2f2462961b49931a15296885053842b2a1f51d26a1b4bc83695223c918c3a5e9089e85e9c25a8b4922a38979f60fb2f44bc5994e06d4bca98b90ea1fc9a8b31142ccd509b47454c54916116152214a732e10ebb83f0aa1ac570790d620cb48851c22ce1c25388e0acbd8438fe4444bc9b0bd50c59d5132ea585992214359c539772a23847da2a7682f412c8b0f21592b1523ec474b512f3b42a9233264b4b10851521f44c8b525c93)))
(br 89
(br 115
(k 9 26 0x1de28c3bc3b4b123c5c89906e08e2f84458b0fa0ec4c90e1463587682e9462d45507791e998459530aa3b80ccf311ebd822d274ac19c478c619321c8b9262c60a326a2d44984f3125f48e8965349798352c4c8438931ac7996f50c45c7785452b11e3181ac6349c7991d16a4b8b894d1e64cc4ad1714622e3b89c9322e45243689916228c872a422ec191f08f4045192f2a224c3597923a286999152728c81b8969de22e3b83ba560ec162bb8c60c6a78a9aa212e4bd270548964948e89722c4bc8c9261161d44948e8ed23245cc98964382da86ad8a95a4ab95313d514a78428da474db8bbade126d982325a45411ea785f12e2b69f95367c2658312324a264a19b726a4745aa9662c444a585254b306a795b2a69384983b48f2c4c586b12c1da8889924a222b494525a2a487117143495190439621623c8750b162c4a8b48fa1b42b63cd491da5348087d2866dd4b25a2d44f15709891e50d4f3165fd670671220cea495312e21ca342c11722c9a8333bc9799f2a21543b84705f25c52c930c62d49c891af627e8581de8891d2fe60c8b2b616c8b8bd13218cc989709123d4f08b0962a4a312f22e8c845c5f29e56c4c4409575c45e86d26662c2588b4ac3cc3bc8b21648c22d1d23245c978a5a562228a89921ca7)
(k 9 28 0x5d09f87e0b68b8588be7987984e0ba8892e03b46492e49a2e22c929330ce3f88caf61e61364447994b2c4bd87f30613c6308892e3b54f06354c24c4b14311e3cc45cb10da0d68e90e11b2563ec4392d09622d1723a5448895335421c7993523a54d2717a0ea3a88b2a21f44c91d26a5885d09751423c2f9260b128a23cab92e1f847a2a0c64a817ced24a3581f89392e63c4f1111262f476831a9e4384b9572a652c4c93524e5450105854923ca32924c49a92b12a4b8670a61d4c59270fa28c7d88b24a53c438bd1fc21d2d42c21c318931921b44c9332364452f093a2e1173548c9021e69a9790ea1e64c84c8a61323e88b0993249992511e12c5e95325e21c7708e87724c474ed2d43b539085a4a0fa9f83fa66264498b52422ae7688da2e2166a88b48c1d449c259e624c3cd6307516c5547f17a2d411158ca791b2e24bc47a920ea5544109c49cc599325646c498c92725ec4b94f08f0fe24c9f8fb2f61b4c799f0ced385b18c12c24cb1a5e4fd1d266262404b191123206c9591b05f24c1d8498b60464584091912c26a8d8fb48449cbd0932d51702f93929e3384b11e06c4982710b25ca98498b646c9912b2161b842cbd15223258845992236464d515544442d1d10b0f322c7f1151528b85489605d29e4ad0b1024541d83722e318299324382691d09622c5a842c7f2044c85c52f1263393314f16c474a7a369194e0b518f2657724e54c18ca706348c4588f05d29e292918f314922c3587d0538f24c8b39da2722f5550791326a8a491e438538bd1361ac6488b2ae16c338da08f21c3f1452221629089b2b6464a99230970c69883f0c92143246d08b4b453c990d549c5e898a2a8b852c3695b2ae2d41b90b3cc3c91713265c9f8858a323c2685385658c2d88b9361ac4b09b4ccef))
(br 83
(br 115
(br 67
(k 8 22 0x4f12f2a4518709b32723e9190631b44747f13252441827a5623656c97854a2e0fe9585f0a916713d230ef1525088e1493cc3eaf604b46d930a9ab652c7791122e4ac4192304718cbd87f02e14c5b13d2028583f8518fa4f4978a125617c0f8374541021a4548a122c8507f1511166494f1e628c2a8791729a89135e56cc98772f627827a2e08b047625211215b43b9151c21fc9c83320229656c5b0ad1e4bd8a102f5aca909689e56c46d390665aca99250b62a44d4a3256778518e142c0ea4590a1a82589127a5149696b2a246448c8b92d3bc8f)
(k 9 40 0x4b52c779172f64b4a993f256494b59672ae096478908ea0962383cd3125a45c9297f2ce4fc958c61621b9192de2144b93922c4c845926162d99332b613517d3d07d42c23c2f8b60c62422e88f1fc17c479174bc2a47913308f0aa244988a90b61954b28c12522c1585b06d55c9795b19211e5ea9617cc996f12e4e4bd8932d66cc1d837216118908bd1465089592a0ea25c9c97115256c4187917a2644acb10d2916858930bd12e478f308b60c4f4a99590be2842a44b27259c4988f1a74849589e64c9984b88892518b55c8e8a92f61e48b11ea586487508f2c4298992b62d82d92a26a5eca886d2d664c8a845b1642c55c9c87d2a414d1d1e64cc18c9708b3bc2308b12112c478b91222f44b89928d4f0bc8c60da17c224b12a44a8589de5b4325110816cc2a50b05f5441d817d4b14c2a4a316517241812c8164c1d48514b12a23c930a94e421437232264b789746c11b12cb12324cc4c91d22e0a589645d1b1c955cc1a42126b79150a91e424c9710b03a9261b43fa3616c2a55722a4cc231211172a45f0b111b13c2f8778ee3542d854aae47446c2585b22a2e84790614c4c8361621e40da458be20c24c375ac08b55422d3113c8a87f08b0bea593d1324ccf308309e198498e114f1f495099232978a989a87089624ca98a9a5e4f54b15b4b416c4b44b454c99330232a44b89928d63))
(br 121
(k 9 34 0x5a4859652224548e9352a24e48c93726614f4c48a91d2a24649c92352c4c4332e2564978272c635e4996b0319392663e8be0c6438142a799305619c9993d17a31897a621344c4b132e258b58a10a12724647927a0842692f54c10221c7904210e779460f25ac2f8338424bc318762c612ca993907625c54ca332ead84d51927a4c4a78b10a945c21ca312e2722fa362f24dc15c2d2588bd2365ac8596345c9b86d23a4bc999391469893614645c55ca79271624b4a39391174bc48b1222242a9224e12c2b91d04b93611d15b3849b2721365e8d52962784596149c4e8d68fe09e28e3062691625a620f243818c7f2840f243849a624bc1994690826d3724e10ec898b15953c22d3d29213515c55cef23a2f41e5490ee4cc1384b02e16b4845e88597b53c8d9372663189e92104e4dc5e866988989330a91dc508934bc370a30f247477855c55d1b2f66a9230d50be56451ad65248889323a2369b8a9ac6909330d556c24c9ca7a27224cb195712e49c9b9331464f454ca48792363b49e9024d8acaca0f228c2f86310e1b44e449a3649c338754bc18c4593726a1365184b24e4f4998b29394c456493a3a31a8882245d454bd11126651c4089722e4d47093213129e58c4b8692a43a88910e152b78bfa4e28c5152f26e2429e9512664744b4484989164dd6b0ef1368d899025c352622aa2258863ca482b16a4e52123a4cc5e8a39de17112ca3a464c412f2c2625792ca7095123a44498a4e13522c988ef58cad8970439de8d8138762a6cf8cb9261dea785f52d550aa91613626251d2722a3549c8ae3244c826c7091b222324a290b22a8b81724e2643b94b17a4ccad8c612d2724846325412c3704b24e338938fe15b0fe318b119215d2f12128c484bd94b26654cad86609b45d63018d551551fc9e90b0f2c584e14726c9317b65cfb)
(br 73
(k 8 23 0x11134e354858ad92e4544a93d06952c1d8d38b664c5186a91122e4f45e8964ac51cada721521528ba362723ec8883699235467c75132242708a311b0ce4a8be0c611542c8b91b1464b54f23c52495935242a8919033ac20832927082a97a988979da0d23e84585497a5099704f1c2aa897811a2e51d6b117096a98339322622f8525310fa2544c54b1422648a99227e4b445d1b23c4845e8a39c217c479aab1891993054a2e2aa979512d65e48892323a8d831af60f22a4a104f15285828495a5e17c2a89516c152859460ed2a46a90b22a26a9c951222a7842ca33842f49094f0e152cb5885af62168b91e4385487d2622144886906e16c88881036a36908990f212f0fa46c8589e769530795ac2f49506738452c549112c49b)
(br 67
(k 8 24 0x22e18c7d09b2f44f12a09617a5e70c9581f1de25e12a3e8c91fc16c2f54b2b60bc1086307d2ce45c4f26c9a83f8961361b9c34bc958ef11c16d7b1272841a41e9160792f4b28ef2722726486488e1393243b86484b08a15c4718c8c864a222642a4a39aa0b126d2f0ef1aa324a892f13250845cd52151b04e5552324949392b2f46a95322a2848311b11b2ae1a48b24a5e4648d514c2324743d2465649591711b3bc888e1117214a9ad61520fa1e82f88e1d49c8c90ca1e4509150a117a3f92728c52c548e12224bc2f8170fe0fa2785b24e2143843e91b1621debc9490b14047916b14d0b02750b2a4918518632044286d0ef26452cd508307c4bc484ed2b24448a9230a912c52d392f416c9511b0b649d172d60dc8f)
(k 9 31 0x12a17420419c978ef00ed399335616cad85313546c4f22a1362f5270ef2649587f0a935425423a64a360f223c5e91d09382b9027091b09189e464d548418c9522c2141165ea4e4192b0429163ed590bd0851d45b08c9aa9782c231a4e4c825e938c61987692f1272421029793312a17c2d91512e18c4c96b15c15d1b26d170e117a63c9897f05d1311e41d52f2222f2584e12a63183193d262418708a64ac08c2d9ad2d6264418ef0bd0ef1743c87d0ae2642f49518c9b11b19f11e3192f1364ac2d8be10211b4f4a592711e494630e120c22c319471525e84f5452a22245c8a9106564a39aaa7822a9e8978c665c5d2d623c204a912c3545ed171520f2418ef1ab2ae12f18c2596b52c2997a11e45c4d96b2ae4bcc90bd0c62d86685845c8598907a3542b95b2fe4ccc992b0548462648e92d46c630c68c625815d1717c8c8632ca5a4768172b6354dd95522c4c91d26a0acc984b22228e8597f2664ad27027a4e97842c2f8c62640ae2f92e3ec4788ba4e2164181186e24e97b3e1270814bc6352c25e93aa208f49c3312711b52cab8032d62624b8484630ca548510672642ae8597a0aa88824698a4a238fb2a605b18c4888112152cb795123a4cd2f16b0ac45c4f49289948c45d7f2a625eb59113260ac1b0664d96217a1744c8ef2565182160ac69d1b18c958ef53ca988593d0b121614c158370b12161b4194d50a62f44f53c4a9521171524dc95916b7822c6323c4a9372a48e8d503e4449982b10655ca58fb2d6022ca908d4f38e4cc4195745c1b87751c4853922a11e45c9711716c11ea794622ec7885866152474b59452a24542b9392563248ba5e2642704589a8ab9de4fcb5a8e4b4c99621fc4292b25e45463c5e94645d63)))))
(k 9 25 0x26422a4c93554ca68b5b1e132888bd1374cc1f88a9da2d4544b10ef1622a49708709722a9b84789e4043bd1913d59c21c8b0a689698812cbd49c2a6778b126e9684b92a08725c2788b32e4b493a6a8583bcd548409e90a3a0da42d2f0bd08f21c9304897a4843b823d2523a0ec9a88b21c4c8f315c1da9c9492b25349892f0ca4cc8b0ba5688b21c21d6708b0a4228a49da11e2a847a6626a1547d2f45249306d2644e8b51490aa53cd79136344b82f55111e25cc687d1351d4950928b52f47688b09640854cf325e8a8768498fa266709831221d48aa5a1da09e09e7688b21c4a8928ee3cc24cb505a84e2b8c58b62a69782048b53c4944593d29e44c9691e10e59c9748452c9893d0e153452c278331c20e42c5570755b4a6a6a116d9888b0614952d5914f1daad83b54b54c1d4a6a6626a1f4bd16a2864e49911114d07d4d4e117a2c4a9893932798a782790e64c5a92d11f12c548971723b43a915132859de1de2c4998ed116254a69930ee2424989733e5dc9c858a4e27a4c90b192359ce14311525c8732e49caa9130ee4bd2b)))))))
(br 115
(br 101
(k 9 24 0x2d21d49982d24a5444f4812321f41c9492b259412e538a938429d1512b242454b116a2324c8d10691325a4a488b26a01c8ca2206e116588b51329383a899292518998a71021c24585892235c1668b87f4545ec459261623e85896a2224c8489a22b25248a8710fe3844051730c49c484e110a4552d0b317a24e9189090222e969770a72165648a92d1161a54911124645c9f11158c898a594309d48c8987508b0664f8b551c15491911344344990b52264989383ea2e648969132222646492359c28c418931520ccd70bd117324918e122244c9112120a4445192d0e248c9983f9433448b98647ade09323ca68bd26a54427846493152232244a891328e4788b93e11e248990a9404b110a1269c854854902538498a70a72a4970b128652cbf95b2667082a4414549622862795106b2144b9024e48084c9a220293834547494a68fe0b61fc5a8c3126264338918ae0eea48b31a28a89e9270c945cac89ea921c21f49508146480a1622e42c1022594e1f46888b05393e808c30b15fc2f53d0a717a9c82d88b94e30c3388c96625c68a2a2164e44896a11e1c22045b0ae14ebf858a4e22c991944149d94324a5348990b5a42a42c453a0a2f27092516a2644d44ca320994656510122c45c90a7a20a2029a92516a595272a21320a48c9252424b48aa923449d5142746191906e13c3a8bd0c32464446482b8919161dd350d615230c9310a57c8c94e1524c825d3311656853a5a26614e2a231891226b794309524c9685395251847822ca752c4989127e27417a2794656cc392b08a1f424ca91472641dd1715b1529684596a4ccb1051ca71623f89092ec984b85893112e45d492a222eb785e97f64c8c9111a227a4290542c32429d334e51b)
(br 97
(br 141
(k 8 21 0xa768d1f30e4941a416ab88832465883ca2252447ca29c22e45384ba324752109e90223e45822c89296589470fa09525ca70da06d2544583f85651c4854b5bc28e4bb2612aa2a6a04b8fe909691352245c9da04f2e22244e93d23a9092b1da2bd2d0a11da9c818d210af4e411e48c25c83484519620c625c3f8512560f4a71322d651d19125292474908af0a24643e8b51464e4e12f4284c996f2a62bc28d3911e4b449a661e4854e482851624284390ba1fc9889cae24cc888810a122c444950a71da1e4a30892e44c54907f2643b49d3440a75a4908b91164b5351065fc4789ea8657d17)
(br 92
(k 7 17 0x9caf62729986b4ac8996925a76899a3e34ac596314664c2d89cade51c23821c538b623c2584f25625c29c8112b226274538fe19c19c4848124c20477a660a74e468897126204ed52c06d3bca716e19c478519022842149d05b51c9587692e24d6b04b0794cd17)
(br 162
(k 8 25 0x1166952b22e3ccb78570b638447c9ea764049992e202b58708ef2d64642b85b454c989e93b2d635880921246e083245d0ef524708d123e4944ea962b24f4b5935192a384bd492f22644a89588b12a2645d01f44c464850d67042653d16b51c650408ba5648288f8a70d6214768c9132d5850c815bc5253b0954044f5c122664c4f02e94e9c8bf8a3a7a478bf93b34a968a588f0b62648289311619423d1325a1da2c5872561928b8d104794b13d0113a4644ac2dd131de8a879a6614e09e35b261de2dc6b9430a74d495ad616623d3954c1c24789da8e44c2394b27217569)
(k 9 30 0x8a8971a416875162064148390924cc4a8d117b2024c8892ca2aa708b4a6a242444b4aa22424551908b36e4ed4906b64c3bca314b0708ce4841b91f22e9d88a93b28c226a59172924c44848e9351e69d9231462f43289322c4c479afe22a3f827a5a54b20e908214892543bd171a226422c77a922d8a18f326652422d1726a25d115bc13ab78a31130f32660b62248088f2be3442c8a30f40f5132924ea961e61b8af18b22c2922645993a2de4591523228c9711164d9908b0a726a1acb31a228c4b1492a24ec1ad4316e1163f8b30ac4ec4549d4b44c425a2553b48422cbd1a2116b39170e126444cc90c928c4ed492222787789994229c8297f22628c59a7202b0ef29c6ba961214ec4589e4649681ac458ef23e414d291904f3b44e54b22a9d94731624c22d6b0e148c52c4b266478538ed1164288c88b4ac4ec4586e08928c50c930be4cc768b625627a23e9992b13544c4455127ea58a5a5e5341e5690b54e42dc5b14b3cca18fe0812d625a77935166359392fe59cc592312651d930ef06b14e0d677a2a1b48b8d108121452cb30810dc1ac9308720c2585b91608b44c799491660dc9994317c6b88c88523c29d4704c8d152c28cef1fc3b435a5a11652c8aa561151661fc6b26ac993a0b5a723588717a2cc8b93d0fe48c498b132614e4cd4b2bd53))))
(br 89
(br 106
(k 9 27 0x15b11729c90a96444ef0ef06c135010a1ab64e95f09d46421d3515b2dc13929d3317d404a294323e3b53b04722c2dc7787928627c4c86313c464135392a415298888aa257c4c8ada32484b109988b29c8094305e47c5b91915b06dc303392323e55c8c8b712d8f0999113426449882f23e6249688b192259392420ed2708b09c8b65dcab8b756c9084bc8fa76538bbb1627622d4b15b35c25cb916350ca795124e21d6f0b1025c4b47c9e89aa962bca72de16c2e5173cc0ea998a596213c1c83b3065bc2c45b1e64b445c9292f23e3b48091116e5381b0ef0f316c538579521628c89f10e2dd5b0ac0993b4a723e5349288f9625b4a882d8aa2742c4889394d447d190d150c47d271192724d4a189724e1dc25c2b40421c3380f8ee25c2f093ab6465171112d24b45494d27206c41a6695847c9aa422c45b8a924e4ac4055b2728989585baa61192b619c47a661e9c314b63c0af54d5b0ec0f52111f12b4cd4f06744c52cf30a922c1f4978a910e44c4092138663c459da498348b78989355a51913a51429c7687510e5445d31a10a3b49e8b113a4d52d1a22320baa295127a5ed0101f53131a2e54b4445448890113293898952117286b496d2e2534ac9252a214ebc97b09a266888a89da1da428bd93a2864985888b13221c4989d0a4c68694a5aa25eca198d11ea792e48d0b)
(k 9 25 0x1464bc9691116e0be9394320a4d42325390b16e49ca188f88323245aa2232455210a70dc29c850999625480dca70be768648bd08a40922204a71532668b8ac9322d21d84c95223e4584589258864a7a2162b27994b24645c564bf93b1e6a4864a5e8a84593d0c92160ed495c447c204bd13419505029ca59624d44f9e64ac29d4f22650c2c52516a90854cb48832764cc9292f524ac9da1520b142c89a32a684c88115268a8a1da2f47994326619c898a94e48082b6338ed14e4844389722653d4516e1e68c8b52f61ac4f50b1161168885b93e4988f898a6624a4cca796f1195149893b13149c4c54d14d47d0b2422168084cd3b4e49789ca2210b48cbd85b24225cbe93928a4cd430a1a764cc9ca262924987790b2a24cc98891a76162a292705e5fc5bc9d9052724454f12629e3b9011011234e48892147ca183aa26a591e12604b1de53d4b2560ec9a88b25c0d690b1612e8584a96919c564a30515440928888b1324947792122a48d491214b426aa48811695654509696e07aa1921116226778f30a59de8a8b61da6884b93509625e8891524e28d1904296e1ac9989520a5248588a9460b677888a32143445270b713e9aaa60b625647c89a4219c24c4ca3222c2050b12a2862650508120a798d12a49d11d26a1de154ed15249c27d0b09324e14e5b85a9da8888893a1e64ad210d10994e44fa7624622225a5190542c9d91325623a54854a4225c33833926438ac90b2720b64eca313a4bc89921464b9))
(br 121
(k 9 29 0x8f89906b2162422551f24e4588fab65449e84ea2a2842d4551212621d4a790728a6886897227e4849311b2bc4c45f0a909517a589352b641c56891142162908a287d22a4f4ad90725c4387f1261024f857946354a48b91a2274830b94cc8b8908548960ec429311221ad452d24d41957f12a9095245c8e84a8b142cc190522208ea8883a9623e44450a461af13447cb10ea54531083a422328590a14547ca7a7216f1ac989a527253c8b9630962853d22c2c44393d56c99820e4595252c21d3d16a2966891705342cc993925e4cc4295b0461ac7f06aa3e4c413227a7a162d287d15b42c99818d2d12d21ca90549aa236b79075a425a85b2627621d390a9a3e2a49086b2e44e94603e90e12c838b92aa2788fa4227c1b8a58a91634848b9161ac9302a69d86b26242c8128d15022d7328a42d1f11f23616f47cdd84f13228c999654ecd981f48b67c6890626231847d2128423e45a0e45c12c518ef2f645d5b0bda7618c8b85333e58c2312124c4ec648d64b84e44d54b2362148b2163443f93322a45c5f08b0b146c99993077a369c8951472a43549306d2e48a95e5384c9211623545a93313a45ca5a8611b47c8c9530e10d29095b139154be8a7a7a2428a8519722bc22c4c92616d13)
(k 9 38 0xd25489088512a4648f88ca0220420d0b27e23ca491724c2a436e4186b2868592e0d524a2d4a192e54cd708f64c3552708127c0fa5b8a925a3286aa7220e8a8ad88889e45c46c989592d641451414d5352c6a8d19261a24282056329e494aba3a126126a989f192464779455448b05493124caf87f29212431a560d72a593316126358c898309e1e4ac86b10e4948895120c2365a447901222b19592562c66a89520a1acc998b24a4b91529c2a42569ca360b653a6611623c7788c94e49c24c9f1ae25c4193327410b4d4969252764585baa62645a93d1da404b38bd22a4e4909491a245c998a75bc2bc9c9212225c83b480856cb5a725f4c591316222680a4620caf23e25a11652c909de2dca7023c870fa9195264c1aa56d1349c4b91503b48a93323e444c9aa62e4a192748c810ef2264e8808548b6454d70ad9235f4a9a7613a13a9088109e25c6493911e3585ac929112724b4b194d1c24bc989272e623e9da46246444989192d2544c2ab650c999490d6b7834a6a9311322dcef10e524458950992f43549d28627c29d531312a4968b4b262a69d84bade096a4a53c9e9112a2a993b13e4c51509d49d0b0c69090e6343c96923a4b45fd3b12e494a725e534a1931232324709651872544443a8fa1534d56b0c952427a53a722764c88fab61325a854a6611247c24a5e56f08b5ac5aa421e4648990652a49996215347c1553d2663bc9c9771494eca18e11225e820a2f551624989112f21e4a49690ba4e49988f0c622c968a91221ac3e89934458c8f95112a4cc4c85328656c2424e4a741c9308916215c9695b1522766896912613cab8c913246470a260bd1de9c8871625783c82dd2115e4484916224c1f4810b725c4e4bd0872644e4b912f12d4e4a911f4ec3bc57a26324ed0b72924e85e83e9de464418778462546886b1632dca196f11f4ed0b46ca3)))))
(br 107
(br 97
(br 138
(k 7 19 0x1745c52132a409390ef29245d1123a0ba1de888b73064bc90a6e2168c8859232224757d222205492722845b8ef07a25cbe9792322d88c8ca05b5c4c909bb1e124be83d1c231e649193524b52b117242b089b8232323242b92b28c324a49012321d49c99523a444b30909125249d)
(br 156
(k 7 21 0x7f47d01174a492b0bd4f41fc950ef544a716a2b41de9e9461013552103192a14e5ea661aa9689d8790fe14e338538ca32c2d9660918ce5389d96a0c6518cb1f62b8404909aa32c4a8fb15a21d7b16f2be534598e126647454d2326c1124f5832565aca29532763542250522c47c3bd371ac4449091e13f354a893d20254c3ec7f0b722c93)
(k 9 28 0xcba368088f20e49442c8b2aa26a8f8fb28648c4d4812564fc7789e1aa4d429c4788b27e4ccc933209e4acc89572464d44593713a4cd494c4324a48b514221c4e8a711226482b4a2025e88582550b292428b71624d45e93338416a0fe1de588d513d29c4f22e24c2f50108b89e4ac8fb1a4cd6f4442a6828cd882a1629c40949077a7628aa191725622c22d1f13c6551b5bcb085885b4b44047d90b26e3bc9f842a5648d67266db811e26c2cade279991164dc4e8429022f44487a2560c64049528c47d1908bade47422e9e90523a4444989d5a4a891f0a708ba7a4d8e123e35450893246404458f210a1e853b4a23a448a32329086950b0a350c5989f87128a588858ce2361943b08b24c2cc9d13d23c2a2978a31675a49e9aa1aa4dc445a55ec4d49eac20d5254509491022925ea662924bc4453d065195544b128a224384d50d524c63d1f13d22c3849d11eb785e8a88634d4b4a0211d102a490516938488b260812c42051f1052748088891e2d26a851a329092e11d5249f9551512169a87092a28c4ccef0b14ac918a68b727e2c45e96525648cbe93549412d170e1274545050b321648c8297924a8f8b889526a2f5011613ec0f28093f4f431a2c2778a4a4a5350b23e4043250527e474514d515126a8c8694c409e589052e22dc458354b797d20a5c4a19de8586d27e16e8f8a49262924c4950ef4f4958a484d0f259849a2e1aa45d0106d2d6b0877870a2e4045c4b325664ad216931247449844a8655cb08594f48288d849ad211ea4a020f26a84a9c24644151f4854b)))
(br 133
(k 9 28 0x1450465452cd932a25ecb18419f628a35493093444a984b84f25a60c2ccb125e4ccb1a362fe50c6586726c4f4548bf12610ea19161023846a8bf1de414570bf9028a82a6545190955e48289927a5348e9020e15446a992162355010b50814c48088530a46ca691d17424d2d077a629184f5511de59d11054531204b393d0bd4748099511b4444c96925a535490bc99228a7091d22215c658b09268a8f214318c3865bcb393318c958a99de4d9351969b89d0648951c28b8b784a8c65f4b109321c2d45e84e1ac324bf06325c59d1117b0c945c26d671424b45489e2ee2fc2589722c514b097d48c4cc9191126e4ecab98312a50c418a73bc24e5bd1741445c5f9aa0fb32a5e94525a0c63ec1fa2e16277893a6609e91887126a991e0b61de4584f2465b84093132d2518ca18b30a724cb69922dc3256513222e152a488b1de20c571674ac2a49a8ca0b54c42369889329c3a88934a63424c8f2f4205570a95345a51d09aad252c9684096e324204bf25e8c845d450cb2ae655491de4745b91945432450c8f13620c524930c94643251d2ca2048a94d58410264a0a26a5f42b961116594419051324e83c85e926256548ef05fa324d452d170751f44648b2cc45d270b13ecd50539690baa296d29a414658a2ac225e8c8bf23a22e4ad2d08125c45cb0a2a16225c259de708828498b0a8a4786513a1666a8a697a48c49d3513525e8c8498c94b501053a361aa7792b10a204c68bf25e4f51165c16219cad89510e55ca92860cea58b192e14c20d8f2464ac14e318b489d45c4088512e4ac930630e13bc95aa21263595309890612c439050c624c2a5352560d629c49ace152969162563bc5e8b12a6888708418be56cc98972464cd270919172c497898951149514932561ac93895137445150998b614cbd98332610a4996325648c4a91124e4d44189732d6b)
(k 9 34 0x4c9392923844e47d5544992f20227a24c7091f1e429c7788b23c46c4f45ba72514a496717156c93a463662dc2052354c07a5b84e63cc1833abe5382dd232be1983f0962964989a85ba229589593d28a292445231111f447d3509e9aa4ea9e14e47d1d11b08da7a539434bcb302554929c29c91a422b827a2dca712e1f51b1630a705b8a929c3fa7a2144ba361f4b312627a2d89daf6202458808d64ac63123242324888cba3e2363588f91615cb788f0b7275251230b346cb511b11b2569c8975ac1234844c84b25e438af0ce50c2d93b0a1a362a44ca022024e85ba5627a4991123249d1713910547c5a90113a38440aca28a2922de25c54a020b765ca725e4e42d57924a5ac29d6d053992779191492725a51146c48c979174ac4149d1263849b13b0d52dc97828c22c8c96e4ad4f31e1662dd2f12f60ca696513954c4149b32a232928779015ac5a89d85996e5e84592e8d85b9c2a881aaa589d2d64c44794924c5251b0a912652c5ea2e2468888d9c209328c8896f24e2f4571170599aa499512222f49c8651c223c2b91b2a69d88b9de1ac2368ba5699848cc90d620c329770ae1a4b28e12224749b9614540a2a7a2149794b0fa6493348c3244f499a8a5bc4191123217a908b3054a8a4b49345c24c40523414415511173841528b94507e1fc4b84b1c24fc358a324248d151450999c24145991917a8b8ca0c68e824d1716529c978e10811c29d9352a2474325050ca4848aac208145c8292127a4045988b2324e899a6e658a9820d1b2d2236a188daca27aa48b49924bc325611154dca6a2e14c5185256f2a61948d92f2d216ea889744429d450c9264998588932a6222a89aa12f4ac90a721aa4e84ad33384fb)))
(br 121
(br 101
(k 8 30 0x22e2a48994b28e2cc5950b464a92c4a888b0fe2169a83ca5e52c3854713341c2168c92e2ca544bf050d2d38571093a3226955226a2854a3a25a9e90515122e1171e4ac8bf2fe5ed0b09a4f499858a5a9891104c885a921645a8a28fb27c88889204d11354e44e51512d1312a227d0b2d22c48e94b22a344889394fc0a72c42b2a38bf27a45cad8fb2042d825d474149a99b13e1628aa8a9085496f0a713e8b9630a71dc5948b09b56c1368ba6614e6893d22213ea8851d692a244c839330eea589ea4e14e22c358538ae27c3f92e10a1fd3f0274e44bca88e118625e4b8b193e16d211171023449e89ea424e4a38c926a4fc3b88b22537058a2e1523e9271133ec9090716a30c1c28a92e1524649909f1512fc7505b2cc688888b4a322542a459895514a89132429a88b09f0fe25c6889917e5384fa0a4e8af)
(br 97
(br 138
(k 7 23 0xef09722e708b1292324899195fc812721315153d070a2e4649d17f5ac4fd3b13d4842c2409192421659513b27c3244752113a2c4fb17d242888a48444aa9b32fe52ca29494fc9e90222213a70a421668b85994e2428c84845b13e7797213e0f21de3f9362ca8f8b30ef45cc584b1f613a1fc838ef2265b84ccef52c27e5b8b34ec09d4f5212664e4a754c2a67784f47f2263ec3392e5e85acef27227c8f93123a1c29d92f17a194858b09f6518af)
(br 156
(k 7 28 0x4b5ac598af26a26c9d9352925549f8af5ccb592f2a660c5e94b16626e329da23e4f4a7020cb747c53a3608313676a8612a47c4dc9f27e7d846cb71aa8985192d41c3b44153d12a26a8996b5143b57b0ed1de5944f88b0fe4d48c87d2a22d5610159552c20f427b9222c2a8710ea20c5088529a1468988caf65c84c8318ef29c5085b15925e46c9f91326c4ed0708fa36578fb51c4dca48af29650c768769de5ed33)
(k 9 26 0x3ec29d212e46a899232254ef0b622c46498a161de438a892113222c9f88725e1daaa91954c45d430a3a3241429d3d26222c2696511250d4514744c4854b4f4a19450ef47c4d91325a37a978a492145c3bc4594b51c27652cef23e26c4491725e4389691f22285ade11729d33048497a8aa58409364b49888b0ef28c9f9620fe132544a392d1a23848f8ed3ec9f8a111626c89a364a9352423b4a88ad0ae1545c8a111616c14e1e94626426c5384d47f0ea4fc8992a2644f0792862652d02b28699877a3e0c845c68931142538ad10b1da778a98b11161fca328a1de4c858a269b89d9730fe5eca385b22628c29c9b22e22e7d90b13d2dd93063216222a693e10e16e2d8fb1a22cc9885b8ce29c9995f2742c4484a741c0fe7d91928e4d4989732864cc7795e0893bc29c7f1aa28e568b916a27a5987790618c2647507f21c508144778fe4e83253129a21c829111c246497a161928384e877a162d88c93109d484a491610b3848e91109d54c464d527c54c225211133bc4e84157f34442cc95441a2538ef0b65448fa66166324b491b20a444329531aa274b797f0b79a2a88779212365bc649c276847d1b1da57888843a425345086723a4c48c85b15a254344464ef22e858768ef1f65448989e1de9987695ea590a1da4c48f90b1312e2cc9a113a1a44c459af22c42f5131353842751109a946474a493e112828990bd2623b45897b2664bc8e911292ac8bd9a73242cc1e4d11aa2744c8b919244c82b1a27a4a89e93545c54445c4b22628d190d11311a22cca2a6a26ca59050ce5f45c96111f464bd9331435244c4b78fb2c22cd1d1313542e247ca484a26c8ca362324c49e91d26a2cc99a2eb488b91b11709550c7d8a314227d370b10943e9611aa1472249d1351648c83e87913b564a19451aa8f82b84f88b5649e8b30713544447d28a204b0840a927688f87093a2ccb948497)))
(br 95
(br 77
(k 8 26 0x12d20414e5499221c5ba364dc978b4a2e1f4a99622924cd6f16a0fa4c81ad592665a4b68e12ca8c8b90a94745a42690a1625bd3d0c91022d4b795313221c3251b1454647f20a26e888194b12225989185487925e1fc9b91729c4385b2d628c4b84a96a27d2102152112e5387f2162cc9f9335442a429c9934434454cef2f6414908b72aa1de4fa7215b48409e554cc9525e43f8b120413cbc9922429e842ad2102828359a20f2a881f4814441923e92e0b65953908b8a71f44f9992da3445a85a1021d8549720851f4a183591727c4b8ca139514b33b42c42a521222464368b31a22e49d13317250ca385b04f0fe4089d24c4c42c254ca924622e648b307f2644bca30e13b48e911204204204e125e3256f070870aa640a4222228a708951922d4490a32dc2c28b9262324e8194812e410b204888b72724645b0ed2e42045d12a2d4498a727d15)
(k 9 27 0x1fca92742a85d10a0eea486d1a21d446cb71aa204264b90d12d427625a3e84b2642648504647c475390993449894e4845684e90e2360d223e199622745c87d08c8b929c7689d3542c83bc330a95a48f93222e2043a96e0ae46cd10e10b24384e8b11723582c51b1da2224c89093326a51ce111b1dc2a51d19f45c384d503134415c85af6eb91325c1643b88b86b204368b91a247c4e92213223e1f4b125429c21c6b27c54c8f87d1c20812c56f1152645b8b289d5142424e8fe1323582649d1440ea999721114ccd10a193e47c908b127652c47c151de214aa87d0da0972e4b715a2a42c47089f1a255496951332409da26245c3b49f3545b09aa9610a4842dca70974d51b097242464a4935266b089091f2e40968ba1612e4e83f83fa2e8a853a72236b7890807cb085909640a2e3b49c8b916c2322e4b496f2e23249c89129c4c89d35413a2d8b916e41c4d53b14e3543b93e13a2045a89909621c8d8d649845c7796224c4c8a92bc1022dcef08c902548b92421de344970810d63b82a8c62169b8538e10fa6a812cef244354950ed2164f8c908126e4d4688d5272484590a71da1f4931492164f48a8c9152988a58d517227c688ed1324e84f8d12423b43f86aa1646c4e890aa62bc8aa3e5185b87f12627c3b4750d1474444649311a28584c8b5222222768921da5883e8d10b73b44c9112742144e8992622c48c89da3e1a2859aa07690256d450ca2c2908d114b3548883fa322bd170a782daee4ec979391aa44d5b13b28c3f8af06b52c13d0b10ea985a53529245c5a53d25a4849c88faa22325a8af46cb3))
(br 91
(br 141
(k 8 25 0x8f9891534f42295517a2c49b9614848294d2ca4446251d2164c44c8b7a329bb2e8e93f2a64ec8295f2ca11d2a65e5214d47089919253ca684bac251425d1911942c1f69ea62b488c85bc7089d23228c58935225212629683ec4ed6b25c988a72ca14e59823aa632429c4f29e4d4474ed54426a769452ca56c545371512cc7d9230588a70c65e4ab9552ee908aa96a54cb29452c2544a78991929e85e53d4c453ca29312a285a961534844296123e2e4889313443b44fd47121554be9170894d42684a93a264254b120a25a8e92329e5343b448513584b28c90b142c4d426913464264d12a447c2de8e9212229e92d2aa0d2c291320a0d2c183b49e9055dcbd12123ac78a684c9da9f83bc575446248f92d29aa388e97228e9a89faca1da53c9e8fb54d39)
(k 9 29 0x22c2aa53a424c43f89f08b47c564b10421344749c89f14251c9ea263447790b0b608c1a43b4891130acb291d1214145193d2161a24c8c926c2243a8ed14e2c43e8851de1a4a58aa16b26d3f07dac629cbd94b06b09726c57853aa2b584ba6a1fc4dc1de9b9073b4a884d29e4648b09f26e25454ac214508b5aca77643ec3f8ed0692a44f8992a68a8769661531625847794d26a5a4a8a8a1d4828e12728989c8bd0da164599692a21d4b094d2b24144c9354f445c90977162cb822c9b8a99f68984d0ce3bc2a8af0965ecb785b32e8f84d8b30b308488a166b420c5148b2762647088a93628ab08a2a16444a59394fc51415c8b34421c42c7d16227c7d85528c6512611d4845e91726a0fa13c07c2794e1fd5308b15c2c89f08a92d54c9a8d223a4c821d533242f28f8fb2a29888eac205b54c9f87f12151422c8726e7083ecb126c54c5894b27647c69262194a68bd26a1d447c891c21628c9510b125c4c9161fc2d84ba2a22ab08771f6a38278b113e14c1b88308325c9a8670b21d45987f07f16cb08aa16247c7d858a2e4745e9351464987d94f045ae245c7794f166589594f45145ac2693d28a49d2d2a228a9fa162a623e44945136584d1137099455112042c41c212c888892422b9190ca1b44c91645410888a1624c2649f27a2422225989f1021c25491511125c5647d1611525649b86d4c4384930ce0fa588710b49162a43f8ee0ce508991272aa5948593d14e448d2112162348aa4140fa1e8e10ef454259460d61dc5386922a116778931422248714722a19c3b8a722e232428a327a49c859651661b4829364e86885193d4e44d8b328e4444994b09e1da548850a9aa28589a93a22277824d3948c49c77a2a15144421d391c227ca711d22a2cca59134648285384f95333656cc696130a5f4a28935aca589b23a14e9e915484484939470a34e4fb1592424644f90b45cb9))
(br 155
(k 0 0 0x0)
(br 89
(k 9 25 0x454514b117d444464990994d4264fb0af9625848e94926a47d311a20fb1fc8588a87d8fe5141a49b0992a67694d1174649d8cd8d64088f8ed07d9daa29351324ec3b0ed0a9a4e4ec4b9312044c96228a4987689921620a938589f64e876a720ce02a9389723245c909724f8162408d125c204ed1324e41d8391261d4bd04f51769c4991f2f664842c8ca2e47c9094f1163ec6895113d3b496849a726a8a595722e1948c8b524e4547d89b2bc524c887693645c9a85aa1624223890b4e26a2c485a962928c8c895253c91876a7261d1b11709642c57c8c8bca76a4921386b988d8d622ac38a911d24e8588591545c790811612363c89f0ca2645884faa64e470d113ec4f4ed1172426a842d4f4d4ad87d93d2764c43b5490d549c88898a162169a8a9843a163c83c92d46453d156b41a754c2c47da4270cbd8f25c46aa3e1321a418c9f1164e83c93d1da21c4c8471aa0f2859722921da4848b94f4f4458a59622145c845a4e56c2e4a923245462c5ca162c24c4fb0992624e89d90b27d9708717a23e9a8a922a49c4f89913a354355390a92e44d49191f23a5148a89d1025c4a891725a524ed5542e449c9921612e284bd12f27c42d5b0d52a4d129c46c13e4c50b29a49c8f9115e427d390a72d424e4fa2a24e4f47f09922c0ce27a8d97712e49ca29515e49f91332446cc397a13d5e46494513e49c0f5952a64648a8651165344e9112c43548a8b10ce32eaf89d07e55c4f88aa4e27a3544fa72a784f4a59925648c87524e1aa90898a2a13256555153445171391aa42cbb94d152514a894925a4543f89c93e13a9088109d2c44446a92e1aa8b84e51b2f421c5891720a649133b4ef)
(k 7 20 0x27a1065e9aa50ca389112a588a908b47c1aa909491427682c47915c44851cb11da50ca488927a1aa8f90e0ae2c45399216214e6a87d2641c22323194e324268572eeb084486a9165c820c4648b3545b09aa3e2145a9172325249693129e5843f93e296ad88d87d2464843296124e51c448a125a3846489f26c26d15)))))))
(br 69
(k 9 36 0x12e568951123249d8911323848e9311464649695b26a4dc9588705153d26e26c4892b1675448989d2b67791b52c4f89724e24e55cfb15258843865a465387789f2fc3243848c88715e25cb124c44491a020fb2028388715e45ca297a07f4445885d246222a889ba764d44154514b2466489190614c4ed1922625648ca196b1620f44284293a19c3b93b3848d84e4ef26e4eca312e49c548bd23a24c5390717e8f8619aa14702f032adeb390726e2bc48cb5a3e246cb8479431fc0b948d672d61ac5892523e56490a8e1394ac9091f28e0caa58322d651d5712328e898a5b0661851a4e0ca5f856a7677823cef0ae474285071aa4d46889113228c3552b26e49c4f89e1de8d8a917a1de8b8970af29c499da0524693b48f8b914630c194670870fc16243a7655cef24e1dc5788d94e274478619aa12c13843a2e474658bd20259812a4e84e9da2bc4f8b117728c2155b0b1a362cc9b24614610a5994e09513ab7a8e0b33b48fa261c224a889452324c43b44e9074844d428ced46c3b49e9361773b52b0b329c48461a46a583284149b3b45982294e08a8894312b27670876a8e44d3911122e4144f8d52564b84e4b30b10ae51c44a46549de1fc938932025b9530478588b48d20622d51109e2a4448b9146414b70a73241625b9321469684d44c9664144e96b1623b4870a327c20cd107d0831a44d8ae36621d49098a5a918e10c623628cb48194409c2a296d27a2dc9a84b4812a28c9050b12642449d0b73445248d92328e29c4f8b708225a4c99226213e9a92344451c9a9232e452c5396312e22e8d8a32464b4d08328915bc4c8873541325b93d2923b4648b14dcbf14b0b4a625448f27e4ec51832842aae9b823c5747c1949f8ce27a2a29294928a45c8713126a10ea2a3201ea329bada28e91828c3454b49452d1922e48cb70439a210a709371924644489527a968ab8b796e958b493e619de49d0b)
(br 119
(br 97
(br 138
(k 8 18 0x708485133b41daa58494813849e8bd16291815d1750c19c588bd10226e1ea56172204a30b08b112c4e937226c78909431ac45c45c3591e5785ac2752307a2d8bd0ba2861aced16b246588a18f212c26cc99552c650c7f14b31e5184d86b0a331e5fc9894332e3f851a3e0ba538bd4ac2969b95e88899899ab25443493a524bc8acac22dc8ca62292918b90b1172958524a34b417288a7a2625e89e8ed0d621c5c8955145644453d1253848c9311625145e8b62d65c4889174dc2b23f91760d0b)
(k 9 24 0x19c5ba1610e3a82e4a109b2043a9da2541722d91f0ed4ac3f94e1324ac8591f12ab189da261da1361363194e59d3d28e4f44446723e5fca68c94ec4644f3063b4c59670fe2622626484a9c2204688b913d52488a16242465130d12924b4414ed27a444909362620fe648891325242551910b4b452488a7a14e14e9d96120a4dca1913484204d99dad284152135a5343a9512663444a88291220445cb912d2644f54907f1366491310b13d324959dab790a13615c55c9291f23c8594312a264b10ed2bc42c4b4124b94ac9189928c29c9283faae16944487246262a291903faae908539062568b833a8621619c2d2338d64840e49d23e4785a88f1c42643595e2a651c6a95f1660fcbb81f885ad619c870e223221659d2513644c1f8870b148cbb91f23c16c56a6e2bc3549b92b48419c448b11da4cc5987f25620cc192350c584a19bb09629c3a8af25616d170ac1255a53127e4d447c4b24644c9593d12b48455c908d615726ced0ea1322854315310e24a5387115a4ac4daa22784650b20a4444f57b14d47c484ed08e21647890a4606729ce110b2d40e4990672c40ac890852bc2649d2dc4dc858b911e44c9196102b50c42cd50ce2749998f28c42c9883b51110a5846926a135274e10c92044c53d1463443848915123e11e859614642568897208116c6a8591462be15cb93861469b88bb1620a479190a32c5210f54b07f28a4ec1aa88907262266aa925125414414b91124b44ed2b11112b48d3d0a29122e53529c4f49b0a70b314e414b910a584478968a715c19d4312320a9d9210b913e6a80a4969725184794b2b423caf3b42667692b4dd39))
(k 9 30 0x13e25c43905232858489922c49197f20e2e4ab97e1daaa8a111e2749c8aa8af46c44848d1b06651c5c9211624144f95f2ce274aa94e226a6854d0b14223cb996344444cbd0a290648c648ed0c62169e9730835449c9210ed44c3b4899c22268296e1a23b4829112364f448d8b2621fc99a5621625c9a94d2ae54c3b92710b52c35812d0b29c8293711e57c12e85a3622449c9d11b2f448cb114b21c23d1f08fa468989ba562222644495f0d14d4a6835488a162c48caa218c7089e9da2329095509a9c22744d91944c54c2c52148c4546aa5a08742ca91692268288d8ed20a23e89a725b818c58a461dc8394d26e25c539050d64ac3850b2269994623620c9189eaaa51c9391513e2849893345c9d86a85888894e2d425c4794d10626453d112dc4448f9463862c4a794d07214c3a85f13263c269113544455b15e8d88993a26a29e888670ac3f85b1364cc2666494b24a2643a9591362748c92122208746ced17a2dd1713d12c4ec565172221674cd5b27c56c8ba0a45411516e3189916a4b4a28d51594c53d0754e44e5051252722548d8991366483192d0631aa9c9830b14844e56f3b42729da3e18747c9d93e296214549270ed3244e91513e2c43383393647c7f1a71da5345851725a2745891b22a99a4629a12ea281907a13c4095120a11928a4b85889e0f5252a62145a4a904fa4a3584ba7a24a2988ba5a232354479322d423ced17210a16a9893a1522149e82aac255cc98b929626a4384b8a916e8d94e2b60ba29e9893316a48c6309a2a44789b13e3f84b84b89621c548b728c11e5889d1324b4919611da5c4aba2a02fd5146d3b09f4949892314f4d424aa9a2a16a5c89291564d1142cb3))
(br 67
(k 0 0 0x0)
(br 49
(br 87
(k 2 1 0x4c8c3)
(br 131
(k 7 22 0x30c9d17a1f48894b0709864448a92d1114843b8a93ec6491d24616e23c548ed0fe8d88d89725e48c32c6516e4444793613a5f8888fb22623a908a91472424aca19c21966488f2024cc2f4ed0c346c9f95320a9b91e454a987712e15c8e8a926a56c8991b0fe4cc8090524629c5f9a22a232c6490517e27a918e122a4cc7690225e2fc8887f13e274b593312e3b4478b71c2498d5)
(br 89
(k 7 23 0x466892b2dc9d8408cb42c42c3d0c30bc5489b3ec585272461024986a93e2165190112704f32459c8d92712e589211da2725b92316128c88861a0a44c6a91e1495848bab60a71fd530339622dc919351aa44c828a90d628c9393a17a3b93308893a4ecbb9171322f46491d26624c4d8811aa2d8bf)
(k 9 34 0x7d19c535172a42a4bf08e1542b9622d4828ed2664781624197a4b8548da2dc3582a4b11321948d88126e2d4618371f65449c8971fc8984448b96128a5b44285d0e24b89d24e56c708ed48432cad11716a4885eaa61069a84c94212e9585885a97e09132c5e9190fb384908488ea25c9c90523c2c52b1452dcb0832c4b89120a58a3622aa988ea2616e44893a463542221643a8673ec6a93a1371962a4fb1ac99901254284564b71aa4c49c9330f25248085f1222d4548bf3444dc588e108b85893a12c689110ce4eccb26e30c2f89b89e8589ba721f651d2708509e808909da1961d92303aa16324339150662549087d96220c7691e0ce5b83faa61da42c6b0a69da2c5130890992dc5092e3549993e11e25c64c03727c4787110a344268c332c368832022d96113a3b423c970cb49c05d1b24654d0b02f4b122e52c4f91d1da1743c88312e85895256264ad8ce05e5b825cb1226284548a996e4bc339232024145f8ae13e0d8478d64cc9b058a162164f8c9042d371a27da221925f88a96e22a4649c96b2b632470a564147687692b3549990112b16e4e8658972424ec9c8a946c4ad2309d4d4a994622e4447708f047a2e3ec9a84f97e4ad0b0ee54c518ed0b63544b8b724c28c12d4fc408bd22e8591d20a30ca8847961454a5996186384998ed2a2b78a2a022c22a45ea6a0d68c893a560ed4bcb091d48448511045452d0b13e619f65acb993317e9b84d8e154c09f42ccb26a48c9d0b11da1928892f1325b828cc935430c3549f4e407f0ed26c4f2e658c998a307a4e4fb2b64ec8c93524664c16758ca3a924649c9212764fc9590529e45ca908120c0da414a395252c9c82b06e4987746c2427091d1aa4449590b22e5848d84a9361c21e92e344a7))))
(br 101
(br 125
(k 7 20 0x9f32461a5e564a88c30ea9893b0969c2534899252969f8418ca1928a93913f44444419c4b8a314e8597a28a49c5713d2ce4bc89a6e1c2908408549628e87091d46c2c4af013c930a730c4294d4c43b94b12e2d28e861a5a49c52c4b88310b24ce108599246ca691d0ba2c4b30a9162908af2228b827d0b13a2a4d1)
(k 9 31 0x708c3194aaa8a484a58932561211272c24bd332a24b49293e1648093a132888a38c326648488a6e20a688239012f44dcc90aa88127d1d0e1186585231371023e82783e89327a15c13249a2e1d48f12a1941fc339864748882cd3d2f4464b51514d414d37101166828ad0a928c24c2589122228c1e97b2c42c44a8c31462049d03e97a2ccb48954ac2d2132524a920a404c923a1452a44a9c254416db708c9863289e97a2fe8a861a6e186888a30b0aa22f430d374d414628a648962f4b191126e4d5271450812cc5199d4ac12e598a927430c258812c4a708a98668853854959162b48b322a0964b85990149c4c5230a620a2d253842a5e2b4c312f1314148084799216624cb12a224e8a86a186274a322213549c8b92b13114d3711d3442ce9b8a91374bc828b32f49f42c32419cb109f28c918264b125a5443ea6a162524c308b986bf8338811465b428d152a25149193512e49864a222861864e9374ac838aa94e12e90823d0b3445a45888f22249c519131660ec23c4927a146808c92460ae1984b90211e4549313729cbd2cd4927cb895f15f4ac44847a0251ca593d1c34144444d306274d69972aa18624e4f9a213e58842d673840f24f92644c4ad232420ec538fe1023bade1924d48b8650951d48888ba0a2b45a85148126e4645a9112724c849ade22e8a90110b2c421664875041a167089322a4e414d6f14525c8288aa6e4445193e1264e870a421dc6897e11e45c4e8ad16a30c5881924995228ca72a241c9583708f3445988397a51c42c4a84d2261d49e901081324a8864966444828448a32024bc8b88f2265e84ea422ce2028b8a904628c5992129c474d12564b815cc7a161c22f4498a713a2c48e90525e44ca910b5bc428619a24841d8b32563f895a962463b848ca728e3853946c27caf))
(k 9 23 0x42ca74c44c4b11aa28c8f8c91174ac8388b90b29a2647696e2a65991307f3445448f8b70fe4ac6888144417a8b8ed23e4948894d4f44c4a8a3a1261623b48f13e2dc2c94523e90813ea8a5e47c9d91329a2cc909721262dc3f88f29a51cb29171a247d1b0b3058a4247c5ca3a276888889aa16e7684a8ed0f238840936222a694513223e5149d9173841e5471212624f44dd111372c412d4312646c3b41a48126c45c8911b474564d51325e892849a2244c4ed2110b4c4485611313542549d0e24f87689b13a6892e13e24ca18d52162648b89893d0e14b4689531da1da90890a3a47c4849ea222b238b260e125497898a8a1c2968889a21a229c6b1114844e9131212224ec408af95e324ed69445ca495535a24ca98d11692a2a3868a2212a5393d0d52748988e88ba22908409dab790a09b44417285a92324518af8fe17ab38af14945c2364bc348892f49892538438876a562265b88894923e6888f870ab2a2845d492c25149b93b2d21367684e8ed0a745c571493842dc4916116e25e2dca72a6275510572bc4f48f0ed5645649da3e1c25ca42a581f4ed0fe15ca18e104aa768f8890709da4c44bd1127c19d1d04493b3b4d107516e2b45089312a1444794d2561a49e8c915e3884bc5393e2dd474e426c4f8b128617a14e4089d1a250c898ce2161628b83f13e4b89095928a2745c8bda2654c4a96e0b115c768d393e22e20cb709f14470ca72be3f83c897272344d586707a0ec25cb32c24b43589f2264782a63f96e2cc25c9f32616eaf85ba2e166324589372720fe4a89f29c838bd63c2164f8769a22f41d88f28c4740a5112bd15))))))))))
(br 90
(br 101
(br 124
(br 141
(k 8 20 0xd65e46b484918a3a724dc9585b8b211c4b48f1664c44ad431434ec07f4c4399624e4b692b12e9780d4e72222149c8bf15e25cc305384596e2bc4888527225d513ec39c28d4325e57c968739522cc5790127648c7da661ce8b9190831374bc5189304997ab385294e45c5985448f18c28cc304c97e5b8b692a1312f5450c494d2762fcb895728a1cc8c991306ae831ade1325b90114d14d4c4a914545cb102491e30c4a9b115a5344c85896e25e1b8bf4b50b)
(br 155
(k 7 22 0x1171360f31743cc538b722c3391323a264b10539e69989f97e1dc4cc9714613329a5892b0b12dc4c8ad0a74bc5184294d17a264618ad59c888a193f1124b85883b932444bf42c2dcaf0f31472dd072223f8a6a624749c92d0f218c8c8a891612a5883f9320e4254470ee08125c4c9392167d86195a08e5381ac730951122a8969325dcb7061aa242c9684f226b38a18c331652c9d9132c62ce344b293354459d7d1514ac5458f2325188c8b72bccf)
(k 9 32 0x28e13117129a2ae30c3992f34614ab38b342ca7a5a44c4ed8707944450c80a4622c9085b92d0f253539096a6250c5b89707a44c539110fe4e4909871167dade2724cc9d96159426698afa22e14e458ae9f642cb3897af6242be94b26625d4723c5750714756c634cf0613422945bac60574b442d310b14845b54912240457ca516f1b4b28b89492262257d161344418589131e6232908a699e5b42c5650b1664448a6a5a4083cd194cc5345ea722668e92b5442864bc5451108c96242d330b161c4b56d28e25c1747f12f23244896a4622290891aca096244a723cbe88896513267899ac60fb23c738732fa4748395b19e45879a72c58cc8618c1a66544679433464ac5992f0770b333cc98bf1cc2a29790a29a29aacace171534a94b43f8d12c221633cd28a913610b45c958a70ee3989696e64c2c53314d19c42d234c459cac92e44c4cd4b19e9795f1862f44c897ae25e49194929e3cc9d8aaab26ecad891b0659433d332c22664ad1912f52c89ac61172b22d69593b33c839132464584b4998f31322f52f2ce564b29133ec2c20f2428b11122f4cf1362a5210ac91919cab96130e48c1b9832c64bc4bcac8fe52c4646522612e2152109d99e458b39f6a3899845a8e9c8a58d08ba28e89822a5e276838428720baac82e82a132169652c22ca9c890afa19e58a02a284c5450b0a0253433d512b663c604812ca2c2988485593ec52833d2125641c4c94929a4bc54afa19e8891d1cc5c42642c5592c22e8bd07323c4494d14a6b48891d051d215157d0b12c262c529ad2624448e97d6d46756564cbd8ac842a4244447913162458989c535a444b297d2264753313152c102465611f64c55d2729f8af)))
(br 136
(k 8 24 0x5888b89e8d713645c8e8c30725e85397a538fe45c6b8f209e4883c8722ba4a88d8d213b5452b2c450c859e60b11e4539170fb2449e83933d4909d14722e49c9588d9ae274b114652c50ccf46405eade588f2ac87386ba2e0e4678b714a2f5011492369c84587322e0b135c5b8bf1461ac738a1a2e5e51b15e0b745c9d11b254678fb2642442649e94d17a29418cd114b0ad5d08149c8c9392cc4fc498679a23cc3484c8c314a4e9012ca4748d95958419eb0901162c082a29ea9229c1e52b13959c5c5591394fc34485b021a44e8a193245d3704e91713630c289711e6a482b2478f25e85e8fb22e4c84c96e13aa884d95116e808a49221324ac939511226245eafa5e41325e8579a29c84cac213259a2a1ad11e6649b962544544a48b75f4574cf1594740e53903c9628d89193b23a2f4af93914a1c45ba7a58521)
(br 128
(k 8 25 0x1192f4e3242624be89715e8b95f2760b745d6f12f2869e9622cc338d10e32f44595133a2a29882c559484969ce28a428ad0ac8e59c67395f31635ca2a7213938c588d725a5289e93113125e58ca8ab234496a162a25f49892118948c9ca361ce17a2958909e952d4833afa0e21482c4a946c39cb715d22a8b831a8a30c42d192f25641c8591265244f40e75152d1462168d889232064b10da25c578b32b21ce4b51515d184529320ba42ae217a8388b85952708b246a190b0ee4b43589ca625e4e31a21c6908ad16667852ac21622949d)
(br 104
(k 8 27 0x272b89892625640ee47afa2f4b295523a33c358fb15e4486112a4c43e962214b089293a08f11625d3731246c2c51d26649c214a7151274b093129421624a42ccf24e13ac491d236528b213a16214a46c59855092a89372622448b91d28a9287110a5848104548591b242c4890ab258851c5eafa42c8a9510bd5942f45724e9293910a5847902b23cb52a892322e4b46793d0420f44897123a1648a96114a2e867836939312554a287d1f616233c7122a448858b20c64291b11b474564a293b12a2148e8a7204624491394c42e9612dc46d79125159484988852c24e4a9)
(k 9 32 0x6314648c6b89714a2dc4fcf30f25e8a7276214498ad1491020f230c679812e2694859452fa16f524c48b884d22ea297a928aca5611b2b21e4a91454ac710bd2b2cc93f12a2b22747197d28a24ca397b0be9529f8b28c224445d8113f2b257599246ce8ac85c4528e71c5891860b46782112a52492a5a17a2b22bcbe91b624d2871159664c0895174625790bda8e1c61757f2be2bc458771f61169388aa7622e5c52314622e9e8930710f32462b854a5e1fc5654718945412c5d12552458d27092a8eaf851d595e4839ce24a5642f51515938c8b9860a4a4aac8711c64549e94514e2549384a97a67a4212645c2f48f1c6858478e339cc195b26e4cca9057ca48791061cd0b126549362666246b95f24e4dca30e74ac4a87389322c39d570d21cea38a29861cebc89596e0f2678af27aa685154705eab217abe91252424845aca42c4a94d2f2a89625841ce719154e411b2a4bd1ce30c79896a164cc67899ab238c2498d2ca5e445d610b2162449511228e8b313216228626211e8a8a3a9a4cc534993425e96542c50c5e89d11e62cb09455642a2319e6162458589650b156449885b1e51c2c5a1302116a88b88b21ac309615242f4a523a13a122b284ea8a0ee0811e4b893b29649c4591e33c6c54316566451ca199d5341e4409ae3221c6b89331ae9f82beb8aba6b4a293a3161846b8310d75344ad252962b2a197129e338af2c45345156f2660f23892f15925ec18af4c422cc58990b250c528812242b258a3a17ec0a2e14745cb088b0a696f2364ccb10479622f4f31468586903cd172945187f10b51ce304891e2949f88b24e28c9896517a408534b8962204930f325c2f4a708f08b3cc5153f23649cb096e0b12dd790e34ac42c9791b266294d709694e28c4b87f1162f449a3a5485c4991225648e96604dd593cc9d8b8aa22b228c4a99e4c4b108f454598d748519)))))
(br 103
(br 113
(k 8 22 0x9f1021a52111d2e44590b14a22a2564bd3915a42c8e93249427c12b4bd151474e44b8932b62748e9323ec9084f890a922424984097226485845d0b2fc8995a25e10290a9612a242929162862569084fa1622ca338425e928b323a4c49e9175349914e20c6053f15d45c488b90c61a422cb3342216c789301ad2f264459da12f4fcd99a114e495390a30a32cc988712a227ca528e27e8e870a428c828c2cc8c90b4044bd152648e88129a24e9291f0fa216509512625147d9212f40e1495450831424b4458991c24f4448e7202474a309f484b104ba8611d1c44a96224c3f84188912629cae93d24e5e88ea722425c94d2921272c44b9472b624c768a523a29c59a3217248822d1924e4c85e8a742cf3)
(br 92
(k 9 26 0x9c9325f46891d1f20721fcb08af18b1e51112f3b4b308593723e889171da2fc8e91928a4b49089327219c8b15a121204ac98b0ca1b4528a124a2143c95725e444e10aa13e485070e2095b124844cd771328892d1672b44444449f2429c890a3a2228584fa2620e29656937266474898993e413e839a209e27d2f08a867444909667d8688858d12cd232a22642953d5748a86d28a4b49c8ed08e0e28f91d11138410238a4214c50d2f1213ec3849095a1254845914344c0a38e24cca4853575111063841c44fd112fc89888a724842ce3f8830e64ccab89328e48c3842d22e2724c91d2925ac3853b07342cad0e11322393e22a222858a48fe598545112424cc968a128a7c89089091d1c4999392262fc9d8472923e50730c26e7c92f29a5f49191d2664f4928b32161441c4a51325148a82a2454a391f484a294d1c47c85515e24c59a7e07148459a7210627c4e88912225c5388b2922cc1c8532ba4bca28551f2144d114b0a98d611245a864dc8f90b27a44d270b33b4f3)
(br 78
(k 8 21 0x5909f1660f2708964ec3488948c8c8a293214647c12d110a19f25f92f1660964550730c1fc5985854b1c24ac389372422594556c52c599650d22c44ccf914a4944c91949c12c971152761c44489da322224656524a1a25295313b3b44c9e60a723e798448e20fe838aca460e24c81e8973843852d07f2cc8b0890a73ccb7051a762cc798a112e5689b98650d2b0a34bc9f9850e29893725e1dc6bafa15a8b898a4a0f9444d10889573e48c9661325b8889e62a2b68a8a7a232a987ca8a1e62324c8e14542b2ca88928a5c4689190acb2a4c8ac94a96a1623220e7c8b127a2645992544c28a0793e489aba1845788b0970e6b0a424c49693d29225a38499079454928a50f334420cb10991c4fb)
(br 155
(k 9 29 0x53088a161f2508908f949c1ac590fa16ea194911f464f31432fc3b8d714908c3e425d430852dc485111434944885ba722c4fb08096e3f862ca716e2944b93f09f14e7d829d8b2ce4c43ccfb28635c5f89510b1f68891608529cb392f0f22fc4b847244808e104f9f63f8e60b70574e48b41c344444589e64c48c91724e42c448116ac9e64b8b714a286808a11c422e2f47d9164043cd111c24c84b88c8f927c5f89944c4649093b1da1548895a1513ec63d4b4cc2a6264fb4ac1fc3995e23e1165087d1490993e50b11f17c1ad0707913e898c1a6235c2167ca860bd4648893d23a1e6908991ae9d840873116b1842c4b4cc1a34455115a4946b939242958858e14543442dcf920e4e4a681ad1f15b3449d9493cc99885a56968448a128621c5695e5182049f2145691725a50d1123e4cc249194e42b44706b154978f32540467d8c62765647993327a1d840a2612a6b87c97e12c3e4a89121e6458a88fa22222c2ba020812642f55d262484a88e210e444579512c417e4c94a1f24ac1c48b28425e4a88aa2202f1ccad0e21f444845a0212f1fd2b09f11c254969ae1165884f94a0d650a161f21e65887c91222c1d8d7132404264e12324b870a0e23e1020fe7c8d642c42c9715152cb18af09712c4bc9c9114ac4ac8b0e141c524d728cc3)
(br 162
(k 8 27 0x969e62645452524234426490afa5949e84ca2a1c4988688891324648587d2dc384ed10716e808798a70d21f45e87912245c3b89f2561864c96216e16e20c6704f3cc838ad0b7a324f8a492f45c3e4a11da49c4b8a8a4a0c3264348ed2a21e45690722652479a2a4f41862b44f1da15425cf304f20c38a4216744c858bf16e3cc358fb1fc38442d151f24654b04998698813289a3259c508852b24bc9294b2c64f48a9312425983397a0f312c859232264bc20c6b16e45c959310fe588968b33444847c8b32623442c4b72c22144c8e11da459024e47c89120c4f9172664bc3cc9291725e908799211165f8772ce35c9c88504c9867085888b29c3cc931212724fc498710c61fcfb12f41c485230934c42c47c9a22b25983498312f264ad1213b44e4598ad4043cc4ed592ce2b44c8359ce2cc4052f25a534918ed44c73)
(k 9 32 0x189096a16929a21e68c86905d3e48b842a3a0e2b081e4f95342c44a96114e2152f0d11f248897868a4a708969614042445750109f4947c8d71e64c88e8e12b40d6518f33b45f48a8891e61fc4c835ad63b50710720244c9091913229c8b8bd11618c93047cd128c498c32261c41d96124241ca692f48c30642c8b1463e43896129a2f45782c52d2644b4ad0d13843e49325e45c6b9232dc50c79949312714f911244c28cb116e284928d14b43455d0e15c4be8a517a1513445e9c509e1e4c085d10a3e559089594388448fe3125c4ac93217e76850899454bc825a122188b5a9a5955116e7c89f1161c4c483ccad16ec089794a5c4ac8bd0f3494534b293f2648b87c8c33b451c2f4f345430cbc9153842ce9684fc99454a889296285a321164b53d0979433e4575792323842a9151514b4a488b1497643e50738a2fa9297105d564214a527a2f444cb118905d14a1a52515a3b4f30a314238a4229614d28697859a4e59c76888a66594f91434c49e8a894d262564528d720e58cae9110e22dc9ea762a627c9107114b2cd170f33443b493a5a27a3b48b11716691822c53479444989070f33e41e4d12a25087c92d0ee56c538d72624548b9c21210a7525112ca3b44c457d213e46890716e22aac92d14a264484713ec4bc938a52ca4cc928991334ecac91525a48c4fce11224f43e4d144d612044847c82a9a206b3448a8bd2ae6bc3e8bf3cc30c4f8fe1dc44ce71131f2b38a71ae14a22cb307f15a4943e4993ec3e5330c348d39))))))
(br 107
(k 9 33 0x9908f2dc4383b4b7202524548ae1fc2b65ba2e0572dce704a96e4643f8a510ea884445ba2e5f85e8a62221325b9390c64fc8c95110e55cb19062de0da2fc731222a4438531ac2dca713a14e4f42048c8850e64b42c68c9328d88c88091614cbc96e0ab97aa4a4623224aa4aa217e568132aeac69792b11909b97a2a64c86926c3c8bf08b20cc19154445249893725a5444598315a17a4ac9ba2277a1611b16314b46ca893d15e26e80858a424e4bd0c49492f52f0589111c22450b2fc4e89f95b20e5ac959164d8ef10208b42c9715b4ec8fa8622e3bc8c88c8444809192f4a88ef2be318448ae1de5287925a45d0b0859324e4a58771de2b4259c24ac4ea660474b7276384bca424543392f216549510f211ea4870a721625787313222e29c90a2211e224970e14ccfb0b70b71de8892f11209793d1422c44e48c95260c20d3b2a28d8588ca5b88f1027682c52123e919151234049994928c03bd1b5751115a28c612f2284c497d24a4b48a9510f21a4a691d0d61fc538a92c25149892113a294739192cc5bc4a82908c9da3bc8b84cade09b88da325897a8582f4b122ec488ca3e2929e8a8a4aae877a42111132778950dabc828d374542c48a88c91e448859161622544597b27445c3c9515142c52d2c20908a19da4b48e8590d258445af21cc8a89d3bc959170ad2245e9422cc28688a92604b89a931247c9b96120e5155d2324c49789d0ba3b48a8a316e294a888b11522496921111284bca0213217a918e72be2dc359192e25348e93f0bd47c958ed25a584778b34e425e2720aebc92d25690890b066441fd193b413677a162924b88c8ed47c23cbd1420a3464b10492741fd6109b1464ac9f8b117e25c97a6613a8b8574ef08b45c9c91f2642f501384c3)
(br 95
(br 119
(br 133
(k 8 26 0x5452d0925541fd1d38446c4c9f25642144d11b2bab5840a322ba0f2a893115a15c538b71593452527a1792864c5251262dca48d1454236308b709654c9e8712b234256a8a2324e853c53ca1a4a4dc8c94708b5dcc59c22866193d38c768988a8a4a474345151c65888d84da5a5ac9e9724dd1928e2443b48cab25444e89689b89e7c94f2963265887684eab299896af225a8d8c48e31fc5989992e50c9f838d194745c896885344465151452365c44e9372866245652d23a3452511d4f4f312314652cb784ea4a464c58aaa6e2a64655d09eaba8d88da7622a4f4328b1091275311312cd11)
(k 9 30 0xb306196227c7091d1664e87124e4dc548b10ce5c4ac84713228cab89f0c32dc599173b48b22a16679843aa61860b130c9d26e56ca99151e6a384b89915c9989993916e1792c2499430c351c274390c31845553316115ced0b09262582649d2c42c430c899571e62a4528952867689d54c3b5374ec1e610e9d89312c4e89f26659c4594e0e122c51891a4a1467987092226252812ce12a4495171232f4589c60e3276618b72724545384ec994cc214719da23a518b3121071a4a1ccdb97712e55c9b88ca2e5542753352c96871a3a24c2662c57913a3b44b55526e162a193d4ec444b3099a96454908733125dca991d14b4e58b13d26e519e62d62c49d9a212d26e799f20ed4ec938d124251c4ed4b14b2c4998a341c2645647c93a2a44b8a30f92224f871a2e2cc488a722c26e4f49c94527e54c4e87f09f2a68a8932d605a9d849aee0d2a589b946272584a19791325ac8ca663e4f328e2c445ab635849849832962798b7146264688b90b14443441f4529624e8f90a993e2f49088716e4449e92727e51c349451f22c4a596729c2e4888950d25248988516e2647c9072ce4645889d242194ed0aa92526e52488839a424649e8a9af2264f31a210e45c388911325c83693a28e4e4f916628c5794b1ac2dd3126c2a28e8709c64c48c870b122f29e8a90f34445e4990a52747c80ae9da224749194524259ca19171324c48388b2c43cc870f92a628c9c8992dd1b))
(br 121
(br 77
(k 8 23 0x2f41f517236969255240e6aea2228e9c8a4ac20d6a281c4b14840e63ea2a1452c49c858a42238438793e427c4a979152124a39152163e51902f44c2c41d9152160fa328fe2369e84c8a52e41f4930733b41f49d0e108b8e69097927a0e668876a3258421cb91210e6498385652168a97b15e2223449d10b2222e4a39f216e4dc5c87f20e70c43839aae274b985f27e04ca38af1326ac85aa6a180854dc3c91775c578ed0b11cc49a5a4442e53911b48c25a2e8ed0e21f45c93d51414c5888527a908214b94544eaaa0311f4529511392441072f4708fe45c439321324e46111b17a368490f20a92c52110b23219c9f97313f544909153564f8b08b124c19c5490b2e42c42c4792722dcd10d1216464909393e43449d23c46c4789d1da474b3)
(br 133
(k 7 32 0xa38c306e52ca1a2e53c4391f2764dc9785492d4942a96514946c4b89d12519c186928612aa3b4b897a0fe0fe8c8a48ce8a88aa7e2a60ac9f12d0a9464a30ce97aa88545194749e8929192925c89511b2a612c9b8b913a1ad110b708329c8b88713a4dcd115922a4748896614e50c8f93f0a32dc8b86d0ba52c979371190ce3c8c4aa2132438ad09d2ba3f85751f1668889793725cf9)
(br 141
(k 7 22 0xa91c24ed3f07f1512dc0ece12c447caf2662764b85b94e272c48539215b44fcc314615e4fc4b0b74f4294264b7274254549c616e1f229c4b2f41622223f9651714947191d2da1642f49da7216268a7e23e3585888f9524cc7187628c4e8a706c30c9983852138c5793d45c2a4b30a2a3e17a588e112638c575112668c8588b72f24649e95123e4e42b)
(k 9 26 0x548930e129e9193d25e2f62e454a422dc6886885e8e313221c419c224c345211722bc4e82a15e4dd191553e423c5c88713e8e94527a4548884f97a4845292d29c4548e93723e1c4909112c40e64f89511e264b708325c29c29c3b23e518264e11722c8769861213842dd6f24c5447c8b92745ec33a90a3e23ea996135e11e47d79266525190b112628c7d4ec30c3989d23224c5393d45c11e7689d1a23165889313b3e4a39531c6a18b08258ed23e1daa28a38fa2c4a1a760969b89ea2e2bc7185622e25cb3020d1728e5488b94e2744c84189e1fc1fc6314725c3684fca92dc1fd1114b08f2c4d104eaa612c2f9460e64984c9660a95ac67c1f0aa04c3182b1262643f8b313f19c87053aa645c2787f26e21c24d6316628c979f209d12c3e42949109d28c4b8e60e6428275611c254c331631452d27a4e4a48b907f4fc1ccb10733e4a882708a1b42a9ab29618c4b8398ce438548f9264264a99660e615c9c95116e664b78b102a48451cf924d5b02747ca961324781f25a4087d10a21c3387c9462ccc302a47328a444908650627695113a2442dc9313216e588e307a0aa444970a74e44445c91919c4e4889f20e228a5c921356594589112a632a5b81cc15544464931322cc194a32ee18c23ab623a21cb19551662643c8632ee8a83398b13c9f13f0f213c5c8850fa1b4568911022742c4f90b709e274a714b18c294769461020fa518889621880b4730ce2045191127c274c30b79f22043e56124c2dc38473162162548ed13a18c9e8a319414b20ca9264274b34ec6b))))
(k 8 30 0xb8959464ca89314a47c999272ae584a48399da5542b292a5a0bd5c48b3024f40e680a8a2168a842d0146c17a85a4612542d510588810b14643c95924e858692c22cc1848c9869887689297a908859460932468091b1229c89095a1228e8908769325c88b9171629286932a1744c80feb182b2652f42c578730478965442e90122c27c85096a165282b44593eb089784589f45cc312d22a2bc538972f622ced12552c5451d10b1174952311727e2b8a192f2d60fe45ab6096ab88b92625e474a5a7222e4a84590b202524a89392f415c12c4f97a55c4c9391265189194725e4945891748425c5687712a17a8c8a527222e548b90854743388b9322162a4a346ce1)))
(br 104
(br 115
(k 9 33 0x214a708f0ba3e4a493928623e83aa626c1f25b8893bc730b11e412a154732f423e52c97aa64380fe5ba361c43e8912f60e63c84d8be0e61d89690e0c42b0a52463992d3bcb994f20e21c4892f28656ca397b0dc18b1cd5323ec784092e25a8b84da7e27a339e622e2784e485b6e05d2c4888791f22943cc9b1225387990e16e8e8a9a0e16e8091610b16ea9a5608b2dc4a9210f24b42e93925e59ca792b0fe13c3894326607642c3b97f2ce5cc4b94303d26c958711cc3388522a40463054c8f1524e45b91d153484ad9e641c9f09b23e8983c93a162224ac93920245446cb72bc5c44e55913125a7c8a891224ab28539394cc1cd150549624b50b11b29250c2e9212728889c8f915e4b51d02bc9c93b1cc8daa62dce10f90b115e3e5532164cca50b74045444e4a71124b41e48114a1dc8f0791f24e84093e077a9653d532de1f48f92720e4e49d94322622c8728c147162124a72665244f89125a3e4f32265944e915202a28ac93313328c2953d28e1c43f92b11d42c8997213a2a6274f91491724b50b139454444a710b474a285397a2a4b3)
(k 9 35 0x8882cc8f0588aa14e4089b9de1944885f0ef21c2cc9097a4585893e1663389eac217a2c5450a72e41de8e89c97a5848889c9f211e59a36274f32664ac11647c5989e9622e44f89d0964ccf348c08b2c4548a50fe2ccbc8852665845c91129229cf30953e49708914210e7c85724218c3e846d252c4224929022ba889e64048a92b2dca48b90f21213cca91510b24e42e915202444711222744a8778f925c27a7997a1393cc9f1cc0e6624be94724a514598b923658447c58a4279a262bc2ca5b816e9e9e652498a161129d9230be1dc2b8630870bd1f27993b22217a319650ae17ca712e0fe479611720fe4f8af0544ef3e442d2525a484a488f26e2a43c9621629989d20215e8a94623a1f29691b31225c908ce9892c45e859a225845c94513a1cca49333ec1ad2f0588791522e4b691d2c2524b289d0e64cc9e9e68b87d92125a44c9d92f08f9e68e92b2362749990122a838162162458539391cc409e65b87989228c2c9150f25245c90126642c4e9c222e14e1ac30856c1a9130722843e8fb12a4c488ab2494b10f34e4225152dc9992f13e21c3f8b31724049b))
(br 97
(br 119
(br 124
(k 8 27 0x1594dca996747c8b9232f62d65c88ca76524888b6a56272a59310932769084996f51c26447d39262464b691d112484a38fe0761ac4483f92a0d64192b15326e40933151474b113309e4acbc8851375449c8b90e6258889212624e85651f4b41e65889d1724d899888aa651c5cafa2624e561133262a283cc8f12d4dc8c8a4a9659c52d431232628885192d15a5c8a89235f41854542c146968b3a0e16e2b49d92d484a48b123226e48ca695544423e3c93708948539121514ed)
(br 112
(k 9 24 0x4ed1f29626c0614848f159544b108158429658a6e15d24cb90a2936204428b913e4e44b25a2bc4449d12b162518958428ad1e68f88f0fe12c7309b52d772e52b22e2869b94525a26eb08b7aae0f2928b5a8e2868385cb221469988b91160c4e513023c7f1ac908bca720fea28a117250c8f92d3cc564b10a98fe8c84da3a8a8a88b113a5748b91d2fa12ca39611464581fc45892a9a4b498895242204e726e24cb38a98670af49547133058a4ac5a2e1ce5c816225a4a918459212b44e52b38c3cc8989994620c95851a962dc4ac9095a2429d8a99372de584484690c24ac951192c41ac4e96123e5ec968909161e6485112764ac5bab22665449694515a2dc959420792145189d0612b44a8b70792844cd071620fe3493676828c989514448b9571e62a28e8ac94d2924c8aea3214926e798931729681849d0fe5689b8bc8fe4b52507917f494e302ba224745686910e2648c91725413c3cca891e588928615150b)
(k 9 31 0x3c9da11e28c2586923a41c565372c42dc492a626432a48c958f2124cc81755328651c14a2a6a4f316223c9199528e22c858ed27e4ed490b15345649293f27611ea69424742ba274b113e2dd3109d10209e3b48597148c988850e6475890ad27614c4f8ed07f1a5210bd0a9a7a4c94d2164ac98b020f208f4f49958427448cb123a4ac428733021c45ad611164ec858ed09d4857d0731492653744412126e889133124f45652b2662f2484a32622622952515a3c840a3a12ab0aa209d56459047a3e2853908f22447cb0a5a09f1da2b4a493d0fe4ac91885272909c614d42c20458a4a26625a574993cc4cd612761328e8574713b4474ad2621674753912b44490a3202ea32928b71160a49b92b2264ec739232864f4839712fa4847692d2c21cc428ad272a28768ad28a4545158103c9da624a68851329c88e94214a9081b88f09e28c4983f93d19c2b9070f339c2a24f4ed04caba8f91d0931469c9170598ce1ac47d5101a5251521c28c43895aa207a4593a1e62b29b88ba564ec9f03490e45d21444b9)))
(br 115
(k 9 25 0x1621c63c92a524509133845194d15a4441a51f20e0933852b0a11da2de888e20815243494d2da57c518850e250c8891f1594ac7f0909162848392b26c12b2c55922a5e41694923a3b4891491114ac8e8712641364c87f0e219cc484aa2e2b4519794041c48888f11226c76a7211e2421e4b110211e708a58960b138476a8a0b14951b09b4ac23c50844962404958a538c23c4593211e07f1e4e34c4bd03591222c9c844a0226c4c4952ca1b48e94d1c244446c9927e112265072dc48424ce12e42264784047912e1014e4990d212c428813842550708f1011627090754423ca9a660934e4a103589daa2a1a8a03f92a52c50a862146306710a95814c7f11e116809121512924aca28fe4b47093a16213f23ea9a425fc8e9310892269589d08f4441aca311f262a581ad1f14c50c4b2dc4ac23c57d1b0be59d2122216723d1f0b744c46c8996b29622ca492b222a889ca0e474ed1430ae2ce83835a562364487692e20e4985193a2a24293611346c2044c9511434b48f0921344489d2b44849992d23a26cb93e40e32644e8479f22e47687192e4d8731024ecb3)
(br 125
(k 9 35 0x1da38ca112642d592f203b47127d5912642c588e613e4d8524479624b8ad07941c2c4a306919c47c4ad0b0b238cb91211172be514a485123e4f97129a18c4a9311e61647f03c9da2949e8631c69c83895e0b11a4a291b13a5b812a23e4f8fe67cc898311724c9e84fa1628cb392f17a2c48d8a50e28893213e22e7994b2261748e89b92f4844846113f4e44bd110ac8fe28e71a3e0fe43847d1124c4e827ce3216568a486912f29a2b4508b92c259ca38670b94449f236474ed1210f257847d112361848e86924a5e89094612d42c9907183f95a216519392765944e93e45c42c9923647cab8bd4ac4ac9c93f2425844c94524a838908ed2dc2f49096270823a408ad11e164429390da908ed1252f45794925a51c4c90b2242162651112e484af8470aa18c57931142599472164c48f8850ce24d2d1532dc4b93b27e62c3f97d04f9469b8b915a52c2e4988af0b94dc338632fa5244d94322e88896a5614954447d310b14b51b019d0b544aeace44c1115551f4844b423d0b2242ba989212741fc96830a16b685451110b4ad6515125a8e8908a19374b4898a1ada0fe9f965292474545471472f48f95f12b25a52d0b12d4eced13b26e28e4852d23e8389089b9024ed6110b12a52c89907242a288f93709323c5b85ba8e26ca29614e4f9)
(br 149
(k 5 14 0xe1102484ad2e2224ac9190e22f452815e8a95d2929788a9194e49e9322c44b91b)
(br 121
(k 9 27 0x23d372a644c8f91b1c65e92d22a19c4a9626042046110e2165b9611720e24d962232478ac8fa5844287915a1da4483c8b929412e4548b912be85908912e5e81193b136164318bd2da9b86d13d2548ea4225e4642f5510da2548a92d22e274b095e2424f8769661da9c817a3c8768b22248a858a4a16eb091b23e2e49ca422cc4e84e951332624a393d2722945886117a264712165084752141c11e1628b9212f2a184595e1a459890a3e1da5c82648a97a8584853f2661fc9b8a33224f83b54721627c8d8a1a76c485981a4a4a869096f2fe3b48e93b2662e485af62428389b9212dc286aea320fe9ca2208310e4f87193611e26cbd26e15e264518960fe4b84788114925d1b08f2429d843890a6e38c6b076a425b82dc952864b456867276454438971361ac5c89918427cb089da222548c93a1da47d07057a7e28d3305797a2548389d1322dc4b9620d621c7183f89f5250b040a4a4748a88ca5e52c9b94725a21c9988308a91e4d89b8aca1622c9f11544450cb715e24a8da2e7084648f28e524c882ba2211628cb099109e5b89b8ce10b47cbd88b21c4dd4513714613d3311925c2dc4a8a611f2c4999062664b5170ceaaa514a8989112214b0a42112578a289b9163f88b89b84196e25d1f2c25251b0e141c5649093726c50c42c13a8ca668b8532365cc57a9623e5983f93f2328989989d8589168f96516627c4b96117246d1d11b4e4f9)
(k 8 23 0x13270a5e22c9c97f0c227215c38a4222e8091327a52c4a88917a4f89912625e408891421848993d09940419d23117294534ed12f4e44848b95a25442c5723c1128b8a39da204858a529a4c48c83848f19c8e88b90a24256a36202384a58732ae19c3092f2362f4e090b2fe4f5371011421f4429510d23b49892114a5344087f2cc46c8b89925c2b45ad2f2463b45293d0f252c5991b10a4e4b902651725e28e2322789e8671ccbd1190f43089511b15c8f26e22e2644491d25cb1))))))
(br 113
(k 8 30 0x5248c851d252c51905d4547d89c8c22922b93d3cc1e40793cc8f25e26caf0da18434a420f23843f14a11923c81085a324482588f9163ec3b87d0d2298979261e642c7093e2728e85789f21612c4d86d14a204489194c41cc464a389624a7d93d0ee184aea361212bc3503386d27a46c9791932a3b44089323c4d89092f322709522723cca1056479162708a127a44c3851b12a2243b89214e1ce9ca021622b27989f0c6388c08e1534404b30af20239c990909332864bcb11552167087713125e3849b93e1527383852527a45454a92081464a48950c21c45293d1245649888caa21847394912a4f54d081474544989420ba4bc4f8a129a4c43882ea329c8588a52924e50108da024c8a6876a3240450ce12263cc4c8af24ca3)
(k 9 31 0xcc93211b444b32662a65381fd0b2724643482224c8b34e48faa60a12cd5126629cef0a725e51c9982bd1116e778692ca2648e85989da3e51c3bcb70793b42cc9111f595393e41e65b92f27a494509120ed0ae1c4a489f15e44c9991d1124c9190ae8f923a5451b26629c3487d112464f324a32888879112464509490ed1193cd39226c082dc8f166464449132168a83cd192a42363b4f30b74648e84acaf4549987994e524859c21f21e62563cd59292a992f099494548895f41f226c499654e54b46cb392324e1e64791325e256859490a74944e51d28e23654d3d1194cc8aade08f2cc5088d96e244a393d0e2455310a196e1422249f9252da8f84b0b726cbe847a2a1e49e8af4843b44544596e4cc1524794e838598e11f224c8d9f627a484709652663b454c9fa2a222a8879a9222a839312041121f2548910f27996713f1f2465132661e68589925e4f54503ca2a4f48f91d2263e4c088724627c9892b1265890109b051c8b3cc4889913e2c4769010799163b480aa64bca191e14e5983e4f31c21c47689951422ca88b344c29c478ae1f222a29d2109b48c4c95b1665782c52513240853a660b120250c4d93b2b6a98b302a93d3cc5994e26640896166958c4a1647423c51a620a129c778711212dca69451022441648fa624f422525131242a48909330ce244408712924f4588ed2a42c4e11474744c90b46ce708fa426049e91114e4bc3c89112128429d0710b38495876a2601f1da224b723a18c4f84f11b1fc28d0b12a1e49592f1f63993322a5249890110e2c537))))))))
(br 138
(br 113
(k 9 28 0xb911d3cc618891222743b927099464484952ca13e7095b05c8c33852b04c942464ef0b91325f835923272594488850e24c43b45b2a430c67a0224256850c9b93d1329284c9232329c84e4a19273cc548710ba909312021da23c3b44a93611e53933101264988c34bc39c9095a1233851d051a0239c56a561da7d97a09913f13f4bc9092d2a43a8cf3842e94915a474cb14b52cad8f313e5ac5093111e186569de214264b39530d656c4ba860ba2a82644fb2a4e9891431dea88aaa4e2e22f4a185eab24bc4f8a330a59cad8770bd184e11494044e4569270da5c4308e20fe18c3887724a524938bd09f274385011666783bcbd1c24d81daa188d0fa28c538f30fe1d493942274b08770392f44d95b29e494a48714842644789b29207f265533127d87795326639c5992323a5b4b89652c25549793d3525e44b86b2924e45086795a4882649319e3cc9382c8a30da4bc468b60f24f8a99f61de9089b12e1da359610bd24e3b85e8a3384b90c313229230c2724998b24e4dc998c354cb896525e2d85ea461ac2349d2425f83e89932d11)
(br 92
(k 8 24 0x4847122e0cc599f60e2498850794cc9784393251c495132321322b2899da1f62229095a2422f56b33c4848984b48c4787d8932dc2265e8b71a2778e106dc9593324e23ea5a462fc3589b3bc9b8b72ae4845992520e4642b8c925e518a891116624a9085e8b331616452c5b23e6786793915f4fcfb05b384166898fb32453c778fb45c11a5990e1de4f48c92125e518909522a614ea88e108f1cc8c84705b16426cef11705b3bc930775b43b5612f211a548bb94647cbf0898830e6162478b705b484244a314b1648f97a17a649615acf3)
(br 155
(k 8 29 0x1f67da2e524538cf2e26187713e888630a991715a47d4324e8e9070d126c30d7717d384a3877a660d64756b15256c50c8b93f067932224468e6143344c327a49ca887d96e0c34fd0716b1629085b91e286a38ad03c8b111a264cf16e5c44493a2a4cb08f1f6324bd111067a222c4fb2ae22470901152324cf89f0cf4848396b2ce2d665a564642864649599623c5e8a94bc3240d13ed1d28e41c4792b2029c95124e46454a2614344448863232264a38b12d64ccb39131922f48392f15245cad9da2a65f822e5b89112a464cb22214c518bf17a3bcd7)
(k 9 34 0x2222647d8bf0ae17e24cf311a0f2384488a91664bcd10bd22e444264b32c21f6618891c219e2f4449231462cc770ad2548386783c97a1b4428b327216456a421861aca10b39430c2384cf26653c8f8b346444c7d95211926c5497e1521922d99f31e5448c87709621c7d8b756c37e56c8c91f1264cc5b1362a45f86b226778838b32265e9ce4b49e92f096a39831072fc438950ef45c2f45711930c3bca729e29e599e61113bd2323e296498778c30ae49ca78ed12a47c3e89325a44c2d9460712f4b714b4cca18588bd1927d8778d6478909111512fc30ce119413f26c53a4660c9994f23e14e779110992cc16626c8f8b748c8f0e745c23cc3133226359070c32227d835a8e2fc41d5b25e68aa613209929c4f88d39ca189317a47c548c915a26c7d91316e56c519194ac6b82dce122235ccb0254888a39a2708f20a4389252261c24886196214e2223b932132344b30e1224264b70711968084fa321110b23b4798952b64cc3b8f244ca38710d1264918911122dc8c89b3bc4c4588b724a45c4d8870d64f48091925624c738b31da54851861a9219e908e10cf50c344bf15a1de245110e71de838619653162ccad94f2d627c708cf3cc4bc838f30ee258909192222c4b754c444658a99e67d84c8e11de24ca988716e28c0da4c9862fc30d4900d4e11321c4a98bf1de3c95b344186888912cc50c658d611a5249b0ef16650868a420109e67095226680879a320bf264ed12f2028983a8991862dcfb58419eb08ed35c9d))))
(br 144
(br 84
(k 8 37 0x234bd06108729c9e89ea6a2748d9aa10a928928499aa50c508594bc2f4438d50b2768710fa1252f42b88b1aa4783e936718f90d52c4528719011623b49f22e25e294b316e14e2d6a393f2864e4b697a4bcad91b26a27c589790b149414e5e95920a5f9c60ad51c9b0a70e34951f06d31a3e8a50468ad54c8d89313e2c46a9612da7688da2e2321da46cbf13647cef11323e5b8588539c626d2d14b21422e2b4bf0d5494538b927429c769667986aa0e01856b2864bc3893d29e5e9c624c5b92d16626c7689d2027386b0bd0bd4bc9e91329e4148087d20e3e438cef4ac2ccd706b8b12dc3893714e2345c91f09338c38c9f10e2cc429f61ce68853812ca70d514327e2591711622e919621aa414392da4d4f312753c495612364dc28e9288b1624bcaf96d2560e49192722e4f846a0e1628e8589f222e55ca51832dc46d0127a1c2125354b135c404419130e629cd10b13eccb)
(br 66
(k 9 30 0x4e93709d30c2548f23639c2a69691d1ce45c4594f1da4e4aa93714a7c8959de1121f6274cf23247cd70cf13a3883ec9d4f433d610709190766191b0ee1ae4594f1da1f45b9aa13a3287c8950da5385396608293e2dc9299e114479612364f44685d0cf13a5845994a1c48c99616e32c6aa021162246a8cb11a5642b49f08292d24a22cc0889272708ad23a3c8b30e2718718fb0750ba6189b11a27426cf911704f92a3e4c335420a6189d11a1f24d94f24e1c82b94a1aa30cb70e313a48c9e94f14a47c3e8fe1862747191212a5c47c89b23656c3f92522e7784592d1aa4f49294f2261cc478ef08b12d3bc4e92f24a27c9188d12e61838ccf3ec5648910508b11a3ec5b99e4f4938f91de9b87ca36584ed08fa366b838cc313e1e4a792713656c3f91f24a45c33cfb0763e430c7686b12e4449d14a1cc8d8d72cc33c38cd540422c718459aa5394214a2564194722e186918892b621c4f8a8a0e25e222679173ec51d131160491fcb30ac8792363194219e4dc4a8891c2116b0a4e09d2266793609d0d526e5299e4f42e9960cf4dcb091b2224f4284d508d9ce414ed23e194b70d529229c4489d25648c8d9de688688708f2254568e32025f823a29c8281184594e1b49591914c3f92f1e6719aa126aa8f30e24749684699e7187f2322749788f1462243cd1f226ac9070b349429c211190e45b8e705399e7c91709b16e28cd103cca7082916a395f3541c82725626c3587f0d139c8b8b71122748c9de0b684988a459c65f86791d16e3ccaf8390fe4bc598f93ecb9)
(br 48
(br 147
(k 8 26 0x509722242e4f912a45c598ef1a223c1c64397e2a89514253c739010d52f429cf90f93b43e9171de063354bf0bf23c2e46b2561425985c9a2d282a9ae12a2c4cb14a2d23429c871a3a45c76850a4a32cb117e254568bd1423449799554438d6d26223a9e82c4e35242f45685914a3557d2c240417a6a9f224a8c85e8cb22438cb96344043e4d52c22cc3e4b91423687191d16b32d370e31724dcfb092aa638cbe9012c22e47c99d0cb1a248cd5079294524e115a2dc2b48916d4649d)
(br 165
(br 78
(k 7 28 0x619f212a7d83b96e38c33cd73223bc9194f09a94f4f4bf13d17ebc8b49a21a2aa838c791e6289490b132c3e50103ca6a554e10a11b417e7c8d12cc26ca188d14a3cc5b8e10fa4046b93533a2846a8711241e4ad0e71c651c798a51962345b97920a285250a10f9354bc90133a554929491a22b4658b220a3e4b91252028c8444f91ce38cce98519e1645997d2da414aa8cb5c449489)
(k 9 29 0xc30b4a6e5884a9a2162328588cf23e6a8589da12a8086a9c20f91e4554e11a2404bd08d2f23443e90112abe86188d17a2c4e30459423845a49a8a1262704d499d1da5c4c29622548086a9a2a8858a4a2223e56107512a3ec3548d11e32c3287d24a24c768e1164494a99615242c5191712243544987716e33c51c95042144598bd2025687c9230b14d49293915a224709721424641446a8bf1267c8890ca0932e45b8cf2b42c48d1192945444d4251424a8a7ab61f4ca84489a8aa47c719f615a35429cb923211655c5c8a72320e4550f918c4d4650fa655471392a256c8f88d1424447188949451c4d4b145c1c4448389725e85e4b117e38c65969292124b08d72722944487c9429e850835495384658650cf11f2b4b883912a2a93d0fa2248b8b22a25849c8d51127687c8bf17a35465a020a1154b30b91393ec6582aa92224529a2d284e4a10794042a23c99e32c32851022ca50ea889a2272354929c21f2384bd0250f9354ed1391f24448f0a1272718ad07513628c9e9610e22dc569720e21e4b598519e674a88a8a5e25ebc93113d2a2928951da5c4249621112c46588f2725848089515a172234e15242c5190b8a7254c7199d2a2524aa8491a25f45c8e10a22b4d690524a449791f26c48b9711a29e905202384c299d2da554354b911a14247c718d10e21945f851202384498ed17a9c8235394c423a3c8fa0a11f29c9691a2544be92a2222c48b8cb1263b48089552414e5086aae22e561068a221448f96b1da4ac978b327233c5b88d20a285251b51833545c8e112a2c876949172569190ad22455634272768b319e11a718bf1965244786506795a4e4490e229c29c71a220cf254449a21c292853ac240433c688a217a196889790e426a9c901354355190f92e46d))
(k 9 36 0x6a8631c63cc3b8b3202236344a10d16441a94f0a61623bc508d10e25a58d11b17a5b81cc791641866a8f93845a5251371aa2d8588921aa495190d11b4092588479c2a48249192b42c4508ad0931545e89d2e4354719132862cc4987114e2e85e87c8da494689121a22cc529961c216ea78d52566446588912b0cf274274618d53cc6586196622271835a261aa8e8e6635d502c45e9f2ce95b1da5e4598ef1ae2fc678cb06a354384ad0894642a258a4a1c22487c8b24f4254e308926ea49011a20ee224568a12e41745c94923234438ac205e9f28d94f1aa4ac598cb286345116945a438d350e32b4b68951421625c871a4a1629896120223e7c8588e11725c4d54fc9b94310e47c5b9192620cf2e4d88650a29a9171ce1f44697120a2942b4bd162284688491aa2e27c8989556741352c569246474b68490b24c4448e20e111253cce8a15a48e95b1a25b458b6a1f25c5011b5584255116942d2448d11622843c925292768d896134a3b48e8490b2524b88892229e81fcb11964445299135229cbd91f19e254568512be584b690114227a5c8a39f22f2918b0a9e3b4b8889292256709196341c62e4678a724a569052e25546a88d1f21f49893d2c21c43e422e7c8ba49456942404689111b45546a86a8d1196538539c633c4496d0e12325685695b2e45b4712021aa768588b91945c53d1314942e5492565852d60432c38d1b2562cc46cbd0569c6222508e71962dc354b59612562dccf22c2b51908d1c451c8fab611b47cf90e326a47cfb0469864484d4a120a38c5ea4a11e0aa498fb2e438c7d05c9262248388d0fa35c658871f62dc50a9e0c3284222508aa093384b91960b93844695a1423688906d12a7c94e0bd1e45092519638c5ca7a0da154ed0ed2a66b4539132464bc738750ed46cb08369aa2f49a8591122e4d10cf1da23cd091f24a4147c8e11aa554a512b23638c225ad40539)))
(br 78
(k 8 25 0x6786d14e1dcf92861da5f8e31de0fb3e4a129e40430ce10ad5241ac7d8b21864487c9662e430c30cfb1366884784a8f2619428d92f3e41e5250a32cc28c80a9219e708518a619e5687c8e116223c538593545b5191591133e4f30a71a23b87d8679a28383c88d29253c25ce138c0e65689b0e21dc529120d51cc7990725628c8d83b1362c4a39de1de2b4b9030cf93cc254e3087344b88a720e404344b92fd4b0619de1dc5c87c9f63cc254cf2dc3cc7d84b1861aab593e19e25c8c88914a46c5f9ae13e18c448b716212445d012322cccb0344cb33c298ed1f253c9b865a261f43447ca0e4048f833ccb2a648d5b0ed39c32d2b0d613632c73966246778689f616e45c48ccf35c33ce30872fd27)
(br 54
(k 8 27 0xfb38c678bf2e4354a724a30c829892b20ea508212e2144284f90e325449850a020e44dc5c91217a3887d0a117a688689da0b922c9187994e45c7686792a12c3585c9171da4d92b2261da7d85e9ae0d659844a021f433c5c93728448c7d8951426886b97e1a265a4e2348b186544b88d70fe46423c544b916e1745307253c2e4449f645c224930ad17a53867a224f4769010bd344224590a216e3b47d8b326a22c3889b0fe2345c8d72841d42c88b16645c658c31263b4808d10726a87d0809f2224708b3254730ed0c347ca4927136464738ef1ae2fc678cb0892b4b083cc5697a3c85b8c616e38856a0226e4389f12614230c43971292494658b323224c5f9c60f2344d506a9f23848d0888e133c688d527a3bc5f8b30f317e7187d8a747c8d84d2e497)
(br 150
(k 5 13 0x528f32da14e679251aa12a328d70e32fc254cb0ed40415a719722a69e92b)
(br 198
(k 9 36 0x3e4be9111f63b4a495930a474b69552c249421c4f93727268868a020d4296589011f411a389120ee3446a8ca1aa2c4a50b114a5086a8828e22349389e91e224b904a9f24046884d06a1f430ca10ca298769012b4114572c4358590a65e48f8ed0c629c1c88909a5843b96d2722cc3287d12a2b4808679f21624d8d708d3543b4ef0b128417a9e90114e47c9c8ed0d53bcd108d162294449253848c8e60e62241cc8d0d50e446ca50732b4cb0689aa30c4a87d1122b4679010a21c41cca513632c02b4ac989371ae51c1cc7725ea589b2c41cc4792619e3549f03894a186344b11263b43a92e1a25e86a85289b0d624c7127a404b085315a2546316b12e26ca79810cf3ec8b88f9de29c768bd3e445c7ca321aa55447832d89494e10d512a2246b8a10c634429ccf1112cc20cad0b34ac3585c93632c32c9f0cb4dc354a51f69384a15508d1aa4f4731f645cb91ae30c4a825473344254ed07f1f42e4892020e627c354618ea1c4a114313661c30d5118738c474ed1ae3848c9620e32c4cb0cf1da38c809471aa5f4ad14b2d64c4979394943442c46512a29c5685997a11e2226aa7a11e3cd310b924c2c435c651c42b43547127a958cb25c2f4918a70721e68b86a8fa162928ed0872fc688719662229593714710e898fb49c55)
(k 9 29 0x871463844f9791a23b87522620a1cd390b124c1162f46b875272398ba0fb11630c733e426a589da042b08604b12924647188d2c23e82c4468e64488c8d1254a384789a85e9da6148e8e6554bc94724a45c718a72b4232588ad4041f2444439860ea4f9812022c46b94211e33c5c85c8ad2f43ccef11b11e5088dac235c6885988d9e638c3b53d23a584d50bd2323cc6a90111250c7796110626c2f4ad16619e2cc738c338c544444d12844a8b908b27c2f44f8cf1362cc8d0ad1da3549a8a117a4f45cac6ab8569964b916679aa4948087d1da6dc5f86b11e45c22ce704d9e67792b0cf44c7d8f90fb34433c891ae08b1cc508ef0b1344c31660cf2c4a319612e4a8354b923a30c448ed0ed24651c6a91d3e48095a15312e4d468aa256c8f8ed0a35b4a385447326e38c8f20e1725689a9aa1c68e97a01938c33cb900e19e5391725e19e598aa8fa1e69288b96b1c255492ab6142258479a21ac172679361aa838959de1c65f8d709a9052f2524aa97d2c4cb1111c69b89b9f6938202508bf11a0ea568b93560389328e0e13547c86795a1942e85111a1861c87d12a34480832134768398c303224c890e132c3b4bd4e5bd))))))))
(br 150
(br 84
(k 7 28 0x929c647c9c8ef23a3e4538891da4f418c9b0f326426cb32021c63587191641c8992b13e24c738d51332363bc1c44297e4f429c4f4872cc2cd1f09b41c39d2b0b335c18c598d62321da77a2640435d37324256708a10d645c7c86aa2626c5b97216227cd10f93ec292384e311244c3589d2ce4d43e8a70d52649b90119241c8d91d0f33e441cb71494f459870a5616e6b86a9a228e27a588a3b064bc5f86b16e4ac44870a368b8588a73eccb)
(br 147
(k 6 19 0x5849a9a24ac648f933c8b86aa0e2dc7d8689721c628ead9ce3bc38c23cc93cc26c9588b1963ec71a7a2a69b89a8cb15154c779191f63cc95a260b922cad88f1de44c809370cf38c35b0625e1de38d231ae45cbf)
(br 156
(br 66
(k 7 19 0x1533e4918f323623c192678d71e6244ed09b11e59867ada0ad384a70e246419e50ca39132029b93e11b3b4618d13bc3cc778cf47c2fc8c9c620233c8f8619c69584fce12561867c8689da46c2dc9312b32432d190e138cd50b89a239c598f3342624ac94d23a4c49e8931c64048c8ca1ce32444ccf1f6344b9)
(k 9 30 0x1423a8679327088f0ca5246b8b30fa2024a8709da344bc8ef0e32fc5e4c91312b4265190752e43844d1351c43e4779122be3cc978630d13e53d0529c22367784a9da2e49e8498e238c8091954423c5c8e30ca4d88d8a511b2843bd372c21946a86a99e1c271880a3226a524b90a71c20ba6784d2022245c9a20c85e49b0ed2545290111e12a6a93109b4f426c890e147c38480a3212a264569de0a21923a97220239c710709aa32c809c62022246b8d1284730cf2023b49b8d52c22e447c6b89919633cc90ef4c426519052a6a708545351aa644d0a562029e865889344610710834d433ce108f3bc8c89b2021ce21c798d71de1643b8952028d867a6e3ec23cb30cb2023288d89e9de5c846cf32fc3cc33cd5202898b889f1de3b4a49c64886182b99e39c8c8e12023b43a8930ef2cc798599c64d44d52b0ed1c241c648cb1e64f830d373e41c6568f320e208478d125439c5c8951942544c89117238c899aa1121e65c4ed12f12a8e8d526a624389311231e67c86a9262e253864a32404354e30cb3843b5595ec29cb09371c62e4bf0c31924c4388ad1423cc4d51f2322e4718e12264051b04499222c718fb0f947426c5b88b1f62e8e115a1c622864a6a1226a870a4a2a2768228ed17e4bc1c8651ce32c388e11aa29c478913443447d07116e24c719350ea464950ed4043d05c84a9aa6791f12623c47d1b0fb2264584d8ef2fc3545c8c911e54ca30b71f29e8c1868a3635c678c30d13ec3bcf33b43bc959c215a284e30e14046108713d30635c658cf2643b4b70821924989f1511d456868a3e1f2344a8893384324768bf25e27c798fa1c2718712621f2808779351724bc4f8e11c6404a11cc6d))
(br 66
(k 9 29 0x119172194246b38893845093115160c4a8679a2404384a68fb3e41c25fa2e1922847c9131364048c9da11b32445cd119e4dc5c8519f232c3289f0933544a9221f23ccb08e3136524194798b917e39c719c2ac838ccb1862e446d191de0f3384989012fc464b31014f4a71172864948d90129a5c489a56184bf3065643bc890ba3545297125e27c5982e55930a554b88993e421c512265e44a85c4d53442e47127a262294c48e12b25b4a103a9f28086a94932462438517584192b08e12b27685088f1923e45c8d5244524b09590825c4bc8679421c49886497934433cb39222c24a846db514a2e4890e11f2768b6a7a26e808b08b92027188c9491723288b91f0a34cc80a562c289b0219239c8c8b912b1f63b454ce71ae7c9131c61f2598708ad3cc51d851470754bd490f317e1aab38c32264ac459de1722a67ca3a1aa3846489789d3443e58511938cb094aa8b4a23a3b47c87c91725639c779231e625e28d331aa2fc479c21961867db061613b4b72f20d532d4705b9f23851b06582624c4a8b31da26ca70779f251cb9004cb73e45c96112250d3d0b71c44cc658f3166254b889111b3b519077a363ec708d724644c5fa3e232384274d123e474a38c94c44dc8da021422e46789513e4046a92b38c4bc708c316e46473865a463cc2e4e309b3bc32cbf0254cb4cca391f2022e4978bf1c6b5865a2624695a7e1c23e4ac9611922e48091916639c41c6b8cb1c230d3317e17e7984d9de48c958658bf38c384688c912648c7692f354585135ed93)
(br 210
(k 9 28 0x9290128c679371aa47c718b959c9886a8e21f43cca10a2c0849951202898c08a11c22e44c8822a233c4c839174172c097e1325248c8552622fc950cf45c60d3d3926c45892f1332c2292688a11351554ccf91552c41f2b8a3e38c38cb0a021f2c1880a262469887ca7a1a21de146488489a230d672563cc1328e92326a89861a8e2324a93111b2e2808648cb19e2e4244d516e262799b135a524f90b92c42c4c68b39da8b845d3323e1225384889b3cc588d71da38cbf27ac08c21531b4708f32ae584978d51f21c4588e3262ac8464c91a224639d012620c94d5510a12740d1604508b91b4799f21f2a382b06a9922327c9220e68e84049916e3252f09d0893245c8950d1184550398f32fc448b913e7081cced4f41323689f23a294448e122630e97b121c24f4768f9232354a88bf22638d59119172614c489f20254cac9552a25882c8d1172324708bf1812b45285d1626c43d06415a1924c8b712a4d4185611da44cc192f0d14f41cd0103095a2e43d0bc8e6ca989099564389310ad172324494895443247d13a0e62024c942368a51620ac49)
(k 9 29 0x2b24bc27429cf90e1344388ef286534b0a662864bc7c8b32363cd5b0d11aabc87c8d11243e4bf2261de1e6ad8b313346c6b8711968c8a189d16e9e83e4b11a244c3ccfb27a3bc5fa3e1da1d4448932364bc9e89f1f21c429cad142648998e109d3446491f29a39d310cb09f384e30cb19e35c73a021a228c658b38cb2b67d8679ae196644769e6202718b0931202598598b9186778a98cf1e657c91a3e1c629c768b11f24048f97e1014d477a261de25e7ca7a3c87995310756c80913246166718e71de1da3448992f27a2548091746d830b311f3bc718b71969584f4992a224a46c1ae8d9363b423cd514950cb11de0b23e44c9351aa528528f3464264950d11c423658a6219e569010529c234480ac220226a709c61da2a67d8d52b626c798d7284354738cf1f6344b90231324ac768b687095a2dc5c8b31c61d48714e0e29e84c8e1194465130e12fc208718e122e5c46893d2b23b4510fa2922b48c92a4c4224538e317227c649421ce3e5011b47c94a1f44c94915a1f2599ad0995c428ca122e2ce3bc952c21f2808648a69f22a8a4962101292708d56444ac710739625a4929012924dcb08b31de3ec528a119e2e41b4953443e4688e71923cc448e31da4044989526c1c47090119440491a263423e53116e2261aa9a91b11b3e4a392522e2dc6b8f31968c8a89250e25dc24cad23e2cc4a9611da41c689312022c41aa1b4f32024dc5c9f22da6b87c9965c4bf0768da9e8658c91722fca18ef0ca2cea48d124a2b43886494317232c70871354385912c24f44dd010f94c4898a991b0bf3e5190ef38c9118581))))))
(br 156
(br 66
(k 9 31 0x33c9988f14e0e614e9e95524e68aa644c5989b2da5ac9794d22219ccf28e384518b70b33ecb90769f21f24791922454c6892a1925486893e13d30c54ccf4ac30c5b48f3bc3bc60ce716e244678f324c3b4650f31165f832467a464ac5b8a99f66b8458ed3065dcb587725e2264d95b09f1f244c8c92b1cc2d64d8c32a65dc35a6635c33cb70760ed30ca711e1945c8a928e2fc77a6e316226618fb47c1f24c4cf12a2649291d1220ec9f8235371cc568b3152464918651e66589ba026899e8894f13e4bc9b8ef2e2384a8947232246648b7053896618799f214e958bc8ef2d651d050a76143e54d0ef55429c6187624609933d2b47c0a1966919a23e5011232fc19e959ae0b31ce2590512b33c5492f1e62545fa6616e4f433c991221d4c28a72da554648a92324742a4f332c3cc50cd11524648e8ef23e24c4595344cd50ed0ee524688649de2e41e65c8951f222ca70932a43cc739361de3b49996618330c689491224ac3295b1524cc5c9f61662a4d70f32fc6586ba028d85c4172888a52e2459a10e15348993d1ad4bc22d050c34c52b0a119e194538b92cc38895a4e1664d88917146448c4c91d32c25429d8527a3b46595540424e678c30b94ad491052561f47d8a72e24c4929591124f4a98e710e24c768b3232548b591b1165f8354a68ad30c20a30839065474e11e61343a88d92b464284b324a4c49e87101b585354b90b339c4f8ed1222244c4a93bce3)
(br 84
(k 8 27 0x9911a295611da19423c294e33849589f0e224c738bd0e10ca39c8c8ed354448b723e11a5c83e9420cb38c4f8e717e8088f90116e9b8a989312a6b8648cb3ec3ec739a208297a488870ce1c4508fb1053241c5590a71da3e8528ca1963593d0b725439cd10b735c2f47988f94a3247689b2fc3d07697e0872649f8c60c65689920a1c22b9531192024997a1ce258d538c39cc907f1e639c8f8651424047196627c2cc899251f23852b1474dc354599722264747c8f31aa3843ccc9106246598809ce4dc384b912a398798bd41c1da808bf26c46c648b313e41c538f91362e4768d635c4049596b29e4c4928732b21f48d9371ae4747c84d27a41c5391919222435c8d32c4f4659f61ce68832cf32dc6d)
(br 42
(k 9 27 0x888ed15a44c518569660723a9611f635c4481e9423240f4b91f2344838cb05e89b11629c508d71963443d23c1645e9262340f4458c907229c768b90da344659aa25e21c6790726e44c4d96117e254358fb1ae292404778710ea4645c8bf1aa71844cef1f24dc2e48317e3444d8950d63ec6b82c8cf1aa71baa146598cb0b323c610388f30b938c56c2e9aa32c38c950f48093e24e3446503d0e32f46f4ed0b20c27c81e96628407a5e8c92e44481e9a207a9e82fcf31de2cd1f1f61366b89794d2be51c7ca0232c4686d46c13e678cb1ae2fc23cb30678ed20232c33d2b064489aa0323186a9861661e67786346c23c3ccb91daa482b43b49f131324190921da2b8911127c808c958b32e4469260324a80c88f14630cd10354689720c8ca0570648d86511e2444480c94e13e5c861a020324d8bf1ae9b827c1164f9aa30c3888f17e26c2e83225449949196224489c612622cb91f217489871262254568d516611a6187d0b933c2e4479a219e9b8d70228ed2e48c9c60c8913425e87d90e0d708d3243b0ea1f222c708ed1a26a937142404168cf0c932c4786795a1264489a89aa02718650bf1263b41d4ef20a15a5e8a12e4610c909f1ce33cb90bd1923e4ed0ba1f42e4d10e232c24c344cf1ae4a87d8ed24a22c619311964ac5f8ef14e56864912172354738871127186aa021c63cc4a89f202354ad8d7172508e63c8b7)
(br 72
(k 9 36 0xaa9c6286799131165e8b308b23e5f88f24a2842f4f90f32244dd070bd39c39c45a021e65387d0e72c227c3e93525651c1746a9de1ac8987123e648d71f608f48cd10d514644c598fb0e32f47c8889e63245c8d10fa41c3447133c24a678bf27a1ac8e8890764041f4e332c1c44987197a1f44a9570e31dca3877a0e17e528a19ce1deda87395a3ec4f4cf1990ee33c5387d26a2fd010c958423cd714211e6887d85199e9b8799961c61c68893e1261d45f83913e202544bd1de13e32cc92f24943cced1a22861f4779466a82f4ef16639c9e85f0ed324358a71f633c6a8311a21642688895a5cb7a14a344448ed1ce1e621c498756f45c8ca26e13e6591f1da196718799f620c3582e4739e64d48f8ef15cbd0226d47c96111a4ac418649660b26a87394e0a7354410bd1362e8fb0a735c2f51312a1c665828cbd4042e45e9a2166358658c9224384bf0d513e1c65e9251f6284b086a9a22348c8c903308d2cc5e8d12e4cf0643bc22cd515a3e44f84d97a41c6b9260d6438166479923328089594e1da6a8e10bd2b44a8a108e9923543897226a7d8d70b91aa4bc4a9011ae2f4bf0bf17a385250711f47c844875344344cb0f427c21c739a224c650a30fb1da1acc90b933c4a8f91433441727697a19e80867996172328678b912a4bc6b8630ec2f4890cf0ae9b8778a497a17a808e112a2b48c8cb1427187d0b91aa234649012fc54c3e4a720e39c7d8d70ca33c931846d)
(k 9 30 0x6a8d123a48c9794711e21c32cf31f63b47395308d35c778439c62d65e86b17e0d533c7987794e1165c8679660ea4185c9360ea1da618d6083354630cf1421d4708b927c0ea7689a1f60ef1aa61a6e20c4a84aac21aa658ad1421ce5c89b16623e7986194e3f83e8619323286891213e35c8c8712b238433c950963448889b14e2fc329071122844ad371ce8085e88c9aa404930c90d11ce1ce5e93225430cad2322843ccb90bd35c15ccb1124051b0ef09f17a518210771c28085114e1324789b0e21743187d2621864d44bc9f28430c6a92a08b2e5190e124c449c60c84f44c86a93d2263ecb912a2943e81a95a126479610ad1349884c8d112abc81c8ed0e12f4988930f947c3292b5943cc7d8cf1c41265c8e138c2946887d28432c5684d0ca1f4508678f9254599491a28088085e9a2448b31aa2f42c86b1da49c4a88da624041fccb3e44d84a9c212a479190992b41a8e309a1f43e40a5115244486194214a328509a21a25c8c21f23b44d87128654c50cd10ed2f42688d8d608d3e49323e17a958b08ed3bc26c79901126294618bd29c26d310d1224404a112b38c30c3b4bd19633c648a109a7082f5110ca234508611125c8a48ed464736340d)))))
(br 168
(br 78
(k 9 33 0x1f6494d10fb0e7344988cf22619e4d8f30b21f25288d0c33546b87997e1865b8db8f95643cc770b73bc3585885924c808e30d10f2658689661692b24f42d905162618ef16e5092e09b2c46a8b72023846585103b8951e42347125632c288b70c32c5b71de2cc928ac9420e4730f91a2444b912514a4488f2c4d130a1f45f8922cc215592e2144c19470e24c428ca11262dc46905202354798e10ef1c24c4344cf17e4043b88896613538426a679a214430cef1e61e6328bf18c498a511a12f344ac9621de6bd491e44888d8fb12651c9790712235441c6a8732c20e6798e1306222b299e1aa7789a9ae1ae5f89aa021e646ca7a0a1c25b9f21f623668972186256708444c32e2384bc95928e5ac979f253c768b91e63456d0438b30631a21d4c31e45f85112210e5c85c91a2946a94e05130c709012254b03c94b0c32962fd651ae7c9011de19e5c92510a8c80e4384cb0b112ccf1aa0ea8887094a16679867972146438689da19e6b88091a3ec3e4b71c63bc5fa4e0d532ca19131de38c5c9491e639c30c3845c9a2354958e34bca9892ab611242832c79172888224cb40432c7692b46432c888d6172222b68d52561ac730894149f)
(k 9 30 0x16611129a354c93cc3587393623a898950ef1aa5e88d9a21ce958fb1ae1f2464cf26e11e6582f49b0ad9de6dc5392f34a1ac930761944a8cf13e19e958d71a21267d853996172598978bf1a22e46a91e1969b92e0590d533c970972cc474cb0b92f4979c61ce1ce479010763543e8bf0b11da2e4388f93cc7d8d70d533c5256111b1aa6885c9191949b8465111da2e4828ad1c2404988d538c38ccb0b125e10e33c38d4720a5e89793d26249897a56112738c90fa79aee51c3d1f659c8991f1da24c959371ce33c83aa626e2f57d26a26e7c83a9111110f4445190f96442688d2e42945c8ca25eb08d71131f66885c8f935433c6886a8ca65b4a0cf38c8985e9e6222464b908d17256892a0e12a329611ae3443ccb30d71e64787c9aa1ce3b42c8611aa07a649250bd3845c81ea9e2246b8d146c2fc5c8571c63246b8d111e1f26a867a6e4b8688e332c550e70871aa5c9371f6222599011ae2fc658568bd1da4645c9c61f24683b4a30a73cc9b8fb1ae19c388cb0a333cc90d11941da718bf19e35c3292610e27a5391f23c6d52c1727388b20e5842b8458f90b919e4d4709312f447cb33cc0fa5e88914e3b42225e94d4643588c93623454ca514217a5c9012ce2a6599c61c6958650b33445f8d7077992172679aa1e67d8679961ce3cc7d90127c1aa678e34dd270f91491f22e4ef0f3164319472560b9324989ce172689011ae1332e49299e19444d3719625444c7993e2322845c8d538c85))
(k 7 28 0x29646ca1935384988a51f2999251da27a7785896e564829470b741c8989f23e16254c899f61925984990e11b4f48994720a8088e9311aa739190989362b49293713e414438b71aa5e84d44c97a494a689d15a41439ce1142584808851667186a9192e416e659a222e38c659252fc5647c8c91334648f876922236474b11492329388ca9a1621225f8cb23e2e5250cb24a898a4a0a0cb2c48b88e97e15a8c89318d3bc598b711f3242fd614c4f3)))))))))),
(br 124
(br 118
(k 8 23 0x43a32594db146274910c2065215211714dc4849b16a5145c4711212dc4843f996286a582ba48a329795511716a98939038a8612230c5d8ab1fc146af936554409752d22729086d9062348c8b7172275110719224c44b55b2bc15f4b49b911464979330ba604949471965545a85aa7245c4e53128a4848f0ab2226884d82249128c11d5c49130256843a7e15a30c4d9911442d46494525a2e82b5911e428c6134214b1fc4689b444324b714d20c28c5b85795a9885748908520c2985d0e25b49a88122228caba42302444b90a31562dcd113f15612ccb12124e45ca29470f25d4a693723cfb)
(k 9 29 0x3f913155050a9a5949a85d11a21c5fcdb4e413d6d09d4b44e4b2a4e072b495708b46451d450c7861afec19b132a22cb68d109e5dc930b52f5290689332320babc8e12e2474ba9470c28992d24252498a5e14d44d110fb2524e53f0ad4dc344bf09a8e14cc4794926e22c928d12422fc658ad1f68282853926a28c9c9862fc328ab0bf22c92a425b41fc7917a19c1e4ad1920a315a4592215a8c9310619462752d07f1562b43252d14c4ec708bd1565484a4a1156484938db15a5a8534a3252688418ad19228cb689117221c408968ea1465288996a2f421c5109d2340cc6708904554ca905ba9a559f62422ca1d4afa722429a890ada0e24892713a465110a91554850547c2b44e90526e2fc2144a4cb24c5296b222325170fb0fe244498829c2224989430b713651d211471c41fcad11d0bc2b5650854cc1fc4f0fb20c50d1111936c2149891915a2744894d05d44444459cc34e42b4448b74b4414670c312649cb547c4848289b26224c4851922e444cb0ab14a2a49487124a2528b9052fc24a46488a3e0667d8c30bf4b4a32ec44c2dc9d15216e5a88704996a5089c9460af465330a94fc2145a8c35fc23a3f93f26c24c4291627e658464a32fc4cc578c313a8886188b08b2444298f17e494bc89d16a4fc9695a15a28c5294927655c4e8b5102284499550a116a909112622429689c952272465670ad1672d52911150c4ed3323c0ce42842a8a2423c8a393a1c24889c97e2f45696d08f2a50516d31263cae88126a49c4a5790ea27432d052324b4b89312229789f8aaa3a5249294d2b62944897513a4144185f32e19c389652da13a478658e12fc4b4ad12f49c649112668b82bc5c54b29227414c8f286c19872b609b72c4b0873663f852c3314b12ca391f1e412d9b0a91354e505047a723185791f2d4a28c192917a45c8fa4222216ec793523e51cc310526a4853f3ece3))
(br 136
(br 156
(k 9 27 0x36c4cc6895d44c19cb533e69c4195f47c258872ee498558b99264588ca8e1a28a88a8c111e2acc3023c3b8865dc9326e2fc3b0c34fc24c688b511e2946192b1422861d92726e4fc4595e0a11fcad03a9223846895d28622c479961a24841d4508b90ca354528ad196bc9a312222cae93669442893a7e5089593657c4389e96a60c61c2307213c8a85a96e27a648429c2093215051332fc21470956354184cb08b0c336cad11f1634cc912ec0afa8646470a6667c5b89998616e9491524c4188713623e5d8a1aee1769b88b24e518aa9492a651cb388fa7a52c20ab1a6a4549f8cdb3e21c54c9b1470fe6181da261766a89ea862ba519f606359c10c3b8832ee0c347cb5a561d89329215aa393708307922a61921292108579361f626d5d13728c28c9111914647822d1f5cc58d270af4cc29430ca11c2304489731469785297e71836cb393d20a30d5d0c328c3897115d1221c4429712948a83111a14632c9f97110a24c6d0ba2dc294d10b516e24cc1057b36295470ad35466c6a8b723230c108af0ce26c528711262d4518d12ac1843c883484ed)
(k 9 28 0xaf13547ca992716942c76864aaa2ca2c94d0ad14613c618fb1a2a48768c22d2998b49551922748511d4f4214b91354645d842c1fce32d45f9131c69988f0cb5545084e9f61d4910bb534185313224f427e4e8b714623ca69311262fc858593842ac518b7142294aa8930b26889e84ea6638caa9190ea1245b9722624f4ed1432660953852b25e5542c699abe1462ac98a6a10e3b5270812dc275190a30ea2c65693d2e28598210b134b59920b70f2608812322d4c485aa161aa2fd310794d4b69550aa8f847c9992f2e24acb53324649890aae8479551a22ca5c8cb6043b45a8a515a3248f88591f4d4aa8e31764f4c08ba4a44a40a14a4bc96a5d82d5290f22e84990217947cc10b517620c9a93a14250c5c8b738c4744199611a32c3f8b214650c4d88b0e25745b88d12a2944e8691723a8899372561729e895a92286bf899a3a23abc9711430feb181ad3f16a294bb0b72522d495a3e03b51c8f384344ed4845a42a68b8c912614c60a9223ca38ed0c930c42d332f24bc17e2dcc14c428c5f892216c8864931284304d10ae97125654c4388312251cc9384324718fb1761c4c485fa1630c558b728e214b686910225e28c4394229670868996948408b712b284618e123a244b50619928f8304e116e554388851023ecb689d196192688b54f515))
(br 125
(k 9 31 0x1c63b44fd472fe2a6af89c90e4d4454a91354cc2ce524609274e49a8630e22844095d152518950a311d5c4b48a129216e8a9531524fc9aa6226228cbb16d44c1829c93512a25c324a518357c8a87696a28e60d651021354e4a10c922a5d48d14d54cb689c9528f8b28d10d63b43249545c1529ca0a2725348291f26a51c998519766c411a488c92ba4b5811a229421c69226204b91352742042a417620c519528e9173b42fe609c616e8f84091f2e42a4ab8a30624fc9285d17626665a6a1822dcbc95d11e54caf8a520a27e5d8afa3e5084e55f2ae2acbb96928a574a493711e4fca99052aa0feb192b26620a8f9a29081d43e96e2be438c31212341c57d06d2f48b93f1aa0d2568484ed11a2b4610a29da38c449021744e5470519132a4c90a32968a8224b486911a5483892e51428c8119222c2aa6a0812a479081042a569088f22a28c928d5274204469472dc4e9521d4204852fe17451ccb12123cd78468a313cc78b8b320925e8551391e41c5151212bc288d56242044e52108e174658d522a2756d08516e2b4b515f12150c2dc8fa7a0dab28810b728645caf8b4afa494b29476242a5351892f452c51a2a2d226a9cada2423c89093a27a5a94d03245b9c69c9721762ac57d471020624e91726a19244c3c9172b499864a7e0ab2ec5d07f355452842269c98527e93854a622422e4518ab11a27432c519521568a82ce5b95e47d130812d43b50534459c5b94716728e5c9150ad45c938d54b529)
(br 130
(k 9 33 0x54830c214e315f24c479c22b45e8690a514408591061244284714e44090b0514816044cce14641c2a2a3e23a38c8caf24fc5f8af11e6045589116b16eb2870b12122498510d2234388d517a9c99109a1d47d0e117526a2855d27413928e70aba4749e945292205710bb2325248b04d9c61424994923242c8f9953625a44589d2e294828ce128e38cbe98b0a99c238c8e8ad2ca4eca59575e43853d29a172a48712ea5a49490b23e2052513912b08f0fa4eca5957316554a29c65e49e91f0239029495226a5c4bc8b727a514c0aba2523c89d26e174659da17e1fc509130a94dc28d1f13a23e8591d3048b8858ba94524c768c13442dc4cca923a23c5553927651430d291360fa7188b22e4944cd3713932ca486593351c28c5da6a2f22e830d290eab682a51f6244945e5390b94ad191492e65fc718b91674dc38d250bb62c4a8a49454ac1dc4d9aa2668e88f23e7083a84e97930cc10e311e28c3587523e204928310ba32ced02ea5232c528ab0420e4ae895b124dc7092526a51c5194934521)
(br 133
(k 9 26 0x9e9a2192478b917a1173245e9821823a8709761c299811e609922e44e8ab494344928fe26a5685484ea5aa289696a23e594304608a34f4e10c124c488b70a50fab289297a15224ab289a126bf85b92d3b4c914519c28d910c132c28c6492d2ec1466488515632cc089b14a182708d11d4244b50649822f4ad0d11daaaa620c92fc1dab49522f2968b9474292518e12922ec4b9925e89516e2ac4e91d14224c308558d22623e8a49a223a5a82d4bf1b65486491221c2b4988bb17c5dd330c93b5150a9131324474e113a12a2fd1529a18c2e9270851e49d93504b8d622c1fc933044ed3315547c50d5310e36c5ca7e17e2b4bc87188f2a423c4c5152c61e4bc8e16542fc6d99612738d2d23e1920db325154944b4a291629a1d4e09b10e2644568b72e43245f91d344344344bf28c58c45c214a92ec8f8ad2f22e581055ace28d334a407d2fce113a1c4988611522b459c648bba862ee9ba661222a5910bd11532456ae217628a92972192458bf89a943574d685fa8e2769b9910bf67c4cccb10e608ae8c128e1c664a7e192156968b93b42a41f4768a99925d55d47d19)
(br 138
(k 9 27 0x3844bc9f9920d6958aa8a934424c8eae21daa287092f1a5774bd7f24a4cc769c11674ec52d6511d26eaf8b88c928c52d2b0ed1465b43b98515f4fd5509fa3a1929d91a15b27e6892b23e23c929332f25553d1672661c29d93d10663cc29311a2a29a14e430cdb07085fabe64aba1b64ec24c56c7517a494998bb4e426ced13b47c192899770fe4fc469125b5530c927e5c4448e16044e419c548890c32dcc08e11a225c49992574cb8af0fe26c9596d5a40feaf8db11e54c4d8c95243442ce3449f9c247430d970b73b4af8b3a929c8648509c22a47697d2aa574bd13930e55ca2870a96654be9552ba3b4d09817242dc5d4e12ba554be971192d48618ed2922ac6d92b0fa54cae8cb3422f470ad22be998709c13425c4b49a332a574768552a636c4088d5b5470e10e12fc324709522be34861a5e2242e849a9636c7696d45c38c898c127651c8e8ed0c934451a4e097324a3898ae227225e9995718230c9f97a5b4b4870a8a28a4a84e4ed4b44e8648cdaca56827e51d714e4be945262548a38a9182a48649251da0bd51cc1152aea321251a225e49849a5621c24c7f17f30c28d9726c418438be1526d82d4851a25f8b89672e64ac6d893102514bf8bf2aa8985183a9a21a25bb122264b4a38492724fc998c32d249c4e88d29215a508a35b44945b8ed16a30c6891e1522e2c493322e4fc3b52738c2745497117a6589c8b7292c08548bd4645945e5392324c48e85f9762727189793f10621c999af4ac594cb0afa4a2ca8993115f4cca2851d135b44951959c4c51738529)
(k 9 29 0xa692f08917a28c4993b296344528d50c22a42c8418f251d352ba4bc998c316366cb58a33064ec4855526e52c24d2d0968db1a2325352ea4cc9b9732965b4574615345c53d4e429a24c56cd124a54d3569c0d08ea3549da7225c484aa93b1724193d4d4a99636441561926095d15a5ac6d8c304f3445b9994d56916a05ea72a392f27654c619c212611e70aca8f857a3217e8e8aa83e92d19226c489651723849089aa964f5391832769b8a2a4a55c25c5e8a91395a46589b16d23c384a52ca244a68c925ea3823e9ca6a5945289111e3843f9162ba51d270a6a5e07d2a45ca8e49425d3b18614a3f8a68a52bd190e10af28456d330bf22c4b92547451c594bca3a5a9c618626a3851f24a4cc2e4bf08b23cb289294a2d46892f2742e450856afe286479191925c44589c8b5172484c317f2ce7082da4f4852bc9a92d0af2a44b8578be514d1042ace2f43c9811c255ca2a4a1331a25788f24a2d452d2d27451c5485a9c65f8998b72fa6c43089713a30c9684992d152688c92323852f13925a384688970b3986908a90c32743848b1872f43856d056ace484b547c0ea47cd149d29))))))),
(br 109
(br 95
(k 8 39 0xbb0ce4549882d1721fc8d3841f2479064bc2085f0451a423892a9e4041a4710522744895259c459190a925c3a85d27220a2a44945951724e439350910d21d49c92126a5e880a3a116468858c24bcad11508d274859194442724592a12a2345e95e0d22bc4b8e11722742187f4cc0a291a5d91e4bc4885d0ea204578fa2620be8b8430a659c548770fe1f40d4830ae0fc9791929c2047c96a13a4742e4b526a3e4808bd1922723892610b21442c8093329e549132ca274569391132d47c84329413b2d51908742c828468a53848e8428ea15229cbd24e24a2d490a7a24e8b8a39064542f51113a14e2a470933404cb)
(br 155
(k 8 28 0x872856d27240417ce125ea7843996146d79c10974c4298a724e4d48c90b006ca32ee538ce146b38538ee0ad25d3f085a5e1f8978b730c18c5da8615a2145a9390ce2e43b87126650cd78a124a67c6591109e35817d430b542c8c94722228c469162d220a908aea324549893908b2868884e4ad12a2944685d0f22242dce1116484989da12117c518fa4cc116a396a1f24e4359331da27861a5e8f84e4e11432844488ea02222a68b2a8e1c27c85e8e222a255270f92a4a4880a3217c1429694a1494548d0f94d44649a8b729e2324392726645454a26272274808911393850505694e32c5194f0d6978a588b4fcaf)
(br 75
(k 8 24 0x51cab8a720a404438930ea11e528c32164ac8a91d1762d42d416e8a9132020c65282f2162341f9521d4498469760bb3848093a22a16a8c9869f882820ca92dc4e8a71264c48e8a396aa789381d94a30c4889310e42ca11471524045289321632c4f1152564744494902f91e808404b710a2ec93a9e2945a8d1a168b82322a4631c24786b0661c41d84312622c23cbb07d2949a9273243245ba222865dc29cf90614048889f88f22264847ad622e9a847a162868e8b514a568a3)
(br 65
(k 8 24 0x2324e411e9fa523e429d4729a4749a80fa9f9528985391724c23245c8f28e2b4b693511249c5c97a0fe5a86492a0fe7089d8f92621f22fa9e15a45c9d093a265085085e93f2ae2587d1da25453c5f192184499131f23495222c4fd190a929c2dc5713f4744e8c34040bd4048c93510249c5a952274cb18712753ce192b27652cb995726a32c11e54a2e2789388f16e3849a9190be0fe9ca2228c1252a53b1452764e4aaa9e49c9592d0f955c2454b12a0fe4e8a30f946444421d394544848c9871262744659712a2b49694b51d1f)
(k 9 29 0x4bc279130fe17c5d897a9e22c4fc57047a5e8f89798609c3849284789288a184a913a2e45d8a10709262ecb55cc8e8272b2a7e53c4fd4d2526bc384b99f266c6191d312828484ed23447c8e8af50c9a8428b542c8888728e49c478af454a389513a47c8e8b50a513a6189394e22c5093509f9522f45c8a71250a9384768c33120f9354140ee8f92755c23c658870ee14a2f48b2ae30d0109f96d4154f057b3649c66c9d19b32c2584eb6219c80a2209491e9f94525a55c14245a3e2d50b03e98b22231805b464ac14729c858161c461afe6bc3851f1011dc29cc90a753c768b916a27423c4b4c30ee6bc854bc0c65391f0438c651c2e96b0e214c9285f0ee29c8f8b517a5787611f2a44e4a71425942845d08553c888cb08f4bc2a47124c0852869c91f0bd4849694522a6194f1da24423ca907695e3f8428c224a6585297210b214948b92424c4178a10be1c43196a1969386620225e5dc7c8b94fc9a8e9a0a12c3b8594a522c1d48097a25e8595710130c4e44790b47c40880ac61954bd2b0851c28e845a4e23a961c250cc7824ca95cc5c8b518625a4591110e29d1714321608d4447c90110150c29c27423d151721e4429864945a88b42c4c4649211f24045094329e47c479520be455270f92162e41388ea584317614323c5d90b15e1c42794726a49c438d656861827e47a9650c415470fa53c9391d18c2b46b12a1da5d8a596a08f18c7714b186508b2a2e1428083393f0fec38432dc4bc6bc53d2f2864ec138aea1649c1f28598f2424e48c98327655c8714f12f2bd7752c4bc7707d1da4780bca790507ea597f10ecd842d4b15e9282782394f52c4597f04e3e42b8af11a1dca726625e2dc43ae62e615223c6483f0ae2dc5c83329e49453a962bccd97717ca3)))))
(br 97
(br 151
(k 7 18 0x2e4609212524143aada2562549691d27270860b121c24789b91910a648708c10e14dd010471374e47116d2340fe649472023044784f42c1b5352528888caba2245a86492b2528a8d195e4743247d31e2329f85e9054d426a64a161b1444a38b5112285211194b4475010aea2263cbe9351263254952c4144b4c922a2428088d04745cad)
(k 9 35 0x575471c2284609552b659c9593544c8e81fcde8ae9c2594d3afe8892d18f2724dca691d16e8088ca4226e404404a103f939444e111127451cb51373e448480b1e4b41643e84dd352844687f44c1e45a9290e23044e511464af13707a0aca284f35e2764aa162964ad150f920224a9b92e1122d21fca499122a56d3d08348425d5525a67c9ba2e272514508e141450c1363844194324227a5ba8e4787ca32252d38a3aee4dc1d90b2cec386087f11c28e9992d2764944ed0b1664c48291326a56c216404a49332525a452d2d23c9a91114b3041f84953d1fc82afe0fe42ca70ad906cf9670b515e9b8a58484f92d65344a91e0ba5751126e1fcc890b2ce252898b4a0a28e23cb389b3220fc5b91767daf08f27a2bd1508b90b286a38a592510e464858835fc9a857a4211e89847896a32384a497926a2cc989433e468ca188724261c7f17f41415a43a6e22e5c8be09e5dca693b21644c6088eab8479352724845b82595e4a4a38b93ec4547da924a8a516e1c4448a12ee5f4998ed2ae574a2860ac24ac9d95528e534b3969262494192858f24d47c92917246415a7c8ed31e4eca393516e3849591d0fa25460a421294e4768e122e3ec9e89b93a13ab2a0a1c251c998af2561f48e9831762b425cc935e63c23c9c93520c9b8aea0a71d134fc44411e708b54e4929312aa5149685d94d2224e464a32414106908a29723248d08d2b41c48c90528a4b49ba6a0fe4d49b9311724645989d1423245687508e1c4c11213ec4840e4fb1292ae888a3aca5343e53518308c60d8f0bb1949f96712117462d2b2765ac1945ad4b28a55c4e8ad25a4dc5d93b44c2562e521414b711145427a3694b12a554255b73165d4828b542d1f))
(br 91
(br 125
(k 6 16 0x14b21d4f27a44495a8e30410ea79051828b8951461f2578a793d2865f4a596725655c57a4226e9a8949572228f813d4f1469893908f9f2444bb9430fe45d83)
(br 118
(k 9 28 0x22e8088d15eb98f91010b24845682788e2e48088921c8b9af0ce2b49595264cae8569392b64c4a29673e42b4988c12023848f02f11e9391d1012bc9aa5e17649c3f9770499522bc2b8650da1d4708c10fa2e44b11a19c9591d4fc12145d012625544d88097a2bc518a7aee56c9591926a4184e9391f261c57a2211e9d85948f2561527c87d2aaa38978f947c2a451a2a1574043288089e2e44396b27660c4048f17512153cb293f0da4745a9351a44051914f4145951f11a10e45cf90874541f28f8a928c9709da5e58cb88ad23a49ca388d06666c4a8870fe27a4791f2224150b08c93f1c49c94523a2329792713953c4e5791195a458497a5223ec089388d4c44e4c110b13c454385292c65349a9472bc3849c8a398288897a421214bcb29612222345c85793a42d0552c18359c989f226c192b089d3422329c93107f2b49a844aaa9794309d14a8f84491a167384529172864ec43a3a16b2bc468a923e1fc9508f84d262359430da4acaa8be2aa2254f11926213c970d9aee4149092b23e45ca78af2d69f87c89d2aa1a4cb14f2ed37)
(k 9 28 0x494c917a20492aca20a7c9910522049089091a2cad082f5255840e282a7a5483e91229e0feb29422523484694b1792c21d55d4bc41429e4fd133e4b909c9423247ca3a1c23e49d14f23a4952d0e1242494c109492f13a2e4e12ba325150f942c42c9c8b191d27292a6210b1c22566089715d3247d0664a4418309f22bc5d93b0d28c8a395d11e29e4b88327e42d012220be33e4ec64897a3a4aca39432c62d62fa6e66c4848289baaa4f4989892862344aa9e0fe5d8ab9661754ddaf10124c2622f98f2c62ed8731609e2429f96325667cab98b2864ec5999b29e17c4709eae6478b9827a9e1b83a9050c5a163e410521184608a7a2a0ac1851d1051f41fd3f2560da4849483fa7ec182424ad0122a4154f0d61b92e1453e4439552ba5349295b27649c9a92d2561b4609652224542024546911a4a4968c10c2152cf89b26a9e89ea3a41a2e25225213d1fd014fc17a708a50665749f97911249c4784dae642d2f08f07c2ed4f1011744e4c109ca2a20ca6836a528c83843f95d11e97a262269087091d2725348994711d484ae89ba2e1f834880a2e4842b88917c48485a3e27e0cda4e47c4b95526ea39ab23a8990b29e1fc8b88588ea4e97835a5a29644d9508b85d2263091925e908428a107f4bc4e88ca9625861c471a14dc44d1d1063b9f218327a5c5390892f44e54d0e14b49088e9821f28c8712bcb5)))
(br 133
(br 95
(k 7 20 0x271fcbd08f3246b22215c15ca30a91dc4149d12c28ca712e13a28c6485e96a1f49305a92522e20a4e8962186486114e2f88a8a921c096538870fa17c938b514c2d4b30c91822e4a388d0c224c828b332267c4e88716a45858c2596a2a4658a30c149c24c8b0a921c342608c92cc8882a4495491ac608b32022d43a89312a25c5188b23ce1)
(k 9 29 0xc918b24d2f07f14a2b8978f217c5184f03e89314e2d4648a48965ac1591e20498935202464a39825d44e88111d2d49d915011cc10fc3b88f1ac4a50512a9f823c1f1da67c40aae24e2248701f15d14ea389e175324d194310263c5f04d87d08f1fc6309b064a7e13c6330e2743e90512a4084d8ae14e2f87096622a494968f913a384750ad21c29c4d9da2feab8a302c222404192bca32bf9af0ed24c1b4470bd5243b815aae9152f4258b3126538b1a8a9784780594e152599431264445187693a0feab89f8fa14e9788b23410e4b427a4c49123c4b50107d28d752525a49a91d2222b4a552c17c25a2e11509b2a4c909b2f49e8850bd0fc5a8468b917a70895076a5e2b48705a8fe2a4a52221110470fc630be4c44a8384634bcc10c108c9224c45386720223464a5e4444f08728d3712928e09108e4449313a294468e128a4c44a8ad3b428c369920a33047d15d1dc2aa439a11fc0faae91e08f146608369665d44a8a50a52748b1632d412d8b47c3b4aa95d28e50cb585d0ee32ca493f1460709da47c98aea2845e84648f10124c36852a8e5a9291725542ea9794622a8887510130424aba92914a5689f87f3249a84fced4745acc796724e324b18a311a21c9ba92a588292f0cb21ca1a2e26e45c8e85f1260a124c478c920a4bd3f14658c1ad1f24a2384983691e32423ca51252e425e4395a11e2f8a112f11c3e51f0931845fca312f45c65849966cd86616a27617c8f895232609111962b4324a311a1823187089e146828a396727e47847cc966c3247f10e28e47c9493726a45c4e87527e2b48e94a0be8a85a88b58c97))
(br 139
(k 9 30 0x5cca78b30e13245e8bf2ca17e478890e1096274c119629450cb0823ce13e45950124225ca487129e224a90cb4d4bd3064a42f9771365ccb59012b62445c897142254a69572aa4ec888478bf5b49593d26a4185e848488a9eb694313660c2e8030a9324449353ec2943e4bf042a427094d0971c2608cb041a42888768e15943849508a04f10e2d45287f1a4448cb17a1f270834aca6bc4b9522569787c8e10954542e87117e27619d4314a4683f93f11e2fc97a0a0174851fca6871196304ae91535e5ac1f86b12a9f92f2c629cb997f2222866bc4791d08e1994726c3053524c08d3e424d012524c4978b922211c9b89b3b46084b84790a1769091d25e25a23c4b9211722d573169304e126a2427d88a8c12225144448d14e1c24795d25a4d47c889324630478a49822345296116a9e96525e64425e809c228e5f86488d29a4d4b28951c420c5f87129a4944693523a2e452854a523ecbd1472027c864a62131384cb0b3087304768a717a2947ca22938b48791275844f54917e2245752112f2424757129a192888a1a525b49a8a49c215206625c5f91124c384b510e2843a90a1494f488aca131304428e116a484810850a7304fb0e125e3b45e91a15252826c85286324528bf2da7c87085d94a29c768c3a5e22c4389b32c10e428fb2223385f888aaa10a5087d14a19c7d8b326a828ae0f925e5942e89122a469471432043e5970c11525e85f12a12a9380dc6b2fc2f4548bf1922844d93112c445351214fc2f5050f9294ad)
(k 9 31 0x23e1f447ced11f444a489ca3218c1da47ce10fa25c44d890ba1165f8274e132c404c90a91c44193517a1923b48095a1c26083e4e10a93b4a491e09d3849aa222225743254f11e2fd430c49da50c8291123a15a9a88d3ec0ed2a5650ed2bc4a8692223246089d4644f43054b26d4713b11e3845f87d11123e3e55d23a2bc9594926a234898aea2a14a44c9a92b29e26ab091d4943e4fb49c3f8a789ba024a4ad8b932252d3914f684408b3ac2414c78889195742a41f0916244b4510ca274574c91055146082a4598fe95864a2a22246880a427693504d88f34e1549a8893b4a78cb1212f4509110a58fa6cca323e2965984d9722c25e49e94d2e24d49094923244cae9827083597e9782a515113594ae94920a29c648899f26249a94306487e8c8475155dc3048711944421446420223ccaa967092b2865a85fa2217e828a126a2a4538548b52f407c670e216a2f47d032cbd0ee25c198570d20ae4291d1365a89d0e22349a91114e418709112022743883308a50c4b8b91524643498214a1c44d87d10a64a8e13651c272122a6a324c4408c1172768a10a14743b5150f944c52c8ca2230e5389c89097a8294f10110104da0223880a32242a595d051a967c894a2a096959da51c0ce428bd29c899522964685c8a70549da4550111a44c8899216a5f8528ed4d4294488a111a4147d4bc93)))))),
(br 138
(br 112
(k 8 29 0x1724b43e92925eb08450559125e8a309d4ac2748d0856b44ad1104497a8e91f0b72529888e8a31724084e9ad15ebc88e92528a4c4948ab664584949ae112b888f885112808428a31641462bc6d28a4946185510a42d190bd0ea9c81a49d1da17a519220d21643089d1124649508f26e47c5f8691171ac4089117a25c4a91317610a4749d86312e17c4387f2ac41861a0e648999612524bc8f829aa61534a48f20e2dc2151311d4042dc1fc7d45c24a4c51711a54c29892a524748f9062ba11e9884320e44c998c21769c864c5324c0a642c8b88127ea192912611e5d8972e2474958a394335c2eaa18ce2f2584950fa4cc449da24e4dc8e90b25e24c35d3328ca913904992a30c5788597e21c318770be5f48527a4a44a47d0d725c928490ed1065b931139444214b9107274b5)
(k 9 31 0x57426254a664743096b2f217c5b87511a45c0a7594c497108145cc892214c5a8408ba2142b45f28e4744449395d22e51c8eac21d54909d03fa222dc2f8d24756913b1f442d2512512414e9385a8a71ae3f8418ae11e5d84090a2ac2dc478ab27423c5112611e17c870b290e2acbf0932bd290a72664948c9310ba1d446a7211d13906951c949a127649d1925641cc891f11a5489d2627682b8a30fa29c9996d126554ae94527a45c1c9490572049782f8874e44691d2243422144456508d2b45191d13350d3924e42c4e5c93522724cd490a92dc595172ba4944e4b096a1535549e8a316e4082d53929241c938a910a1523890b28e14e8e9256243b44451f24e4f45494525a2aaae949216474999250c2bc83b5615a450c4711d0ed50c49d5528e41c9291325611e1882149324a42cb54a43b49c99119129cd08b510a2ec9591f464624892e426e4dd115544093d28e4b4a29690c21da8c92922611a4396b0ad2dc585252ba11a8b9725243e8952fa15cb893123ac0845c5ba3a13f474692a6152979790bd4ccb68512722723a9192222750104484a48f204ad11129c4687d08f21450c9307e1728f87f1490a24ecbe95f1da1d4b88812745789712a2d498986051a16c089706d4c44988d0a32448889889315e47c9593d25a524a38d72764a4c48ea41c4388590a1c422223c388b928a4b45598711220e4894757c438852524753905314e41c7f04794e4744a88d1464a41fd3920e1c4438852a42248ca022664c51711714641c8f90644c22242c9f91d12e15e3f8bf22e47c89a66a188c8490612324744395a50c8087f12615a4a8809760869c88095e2e450d11111214c324e31257ca1898a16114838c30892145c517494c9))
(br 144
(br 128
(k 9 25 0x318c30bb11f30c9b852a8e2bd432a630c7f0ee20c5f8a704494a4e8cb0712b45196b5b42952f0578fe4dc6588347450c5507f0712b4518a195e2fc870a14140c620ca111e1dc3588b14629c18c8917e3a84482ed43284978bf14e498508d52ac252388af8fe5e84f461a5215a8e83089491d5a4b588e9761145a4a507266445c8e90a6a4a125e414284f92c23423e55d08ead2574bd08f986bc8528a14e4b719f23a1421165b84294a2fd3d0854b4ae97920a14e7c92f2625842846ba725245eb120f20f2a392f292514829890fa3545e8612e28c82525b8d22740be44c7d29417c8708524c148a308eac22b4388c203ea3aa795d15a0fa1063093345cbd0a522e1428e831a0a0a45e8a31171844155d0bd10ac88930662b57115d266448bb842a529c85295f0ca7c823ca985710a4e48308f4dc529330521064cc5292f2f2198568f22bc30658c8f112474978af0fe4cc1fca50ae2389793325c53cd712b23e558449261f24bc9e9467685089329ca9)
(br 124
(k 8 26 0x176afa8644ca78871131fc1fcab1460fe538e108514a23ca914f41441ccb13f24c4fc9d11326a998b0a3213a12d23cc783a8fe4e45e53f29e5d8aba5229c55ccb0972aa1985d8a1414a5a8e15f152a38830aa21451ca710733e266a798f4a46589e29e57850d2923229cbf26213329d3713f4442668c89d4bc19b4e49f894952aa9252ea5749693126e2ba22654a6a52c44c611394ec97830a2216a4e8cd9115c49984d4ad41415720c9b8ad44ca58891262d54704495a8c8838439295cc888752324c4a388ca764b4274e120a20e1868c8b557c44c7f0a91c224c4686923214c538b52fc4653313b2724c4ab2ed1f1470ae91e2a6448a312e2dcad15624c9492d26226eb192f1aa102528590ea5148e88d13a4e4ed)
(k 9 27 0x5c4bd23a5b4969331260e46a88f0bb05d8c21d5391564dd111026244445592d0fa204a38d52664289a8f21334445a93a13d4d42ed8941c2729a94e1aa2f29994757c4e52f13941411250d3d2668b85a85a8b754c2dcd509330c47d6b11f30e2dd3511e296578b0883aa69f85d9451456245588715e1fc35861aa623c9594757c22c4d4c341435d330d511e20e61a2e07a20e9a94e1434445a95f1862b482ada27e2fea1a3a4bd290bd112a985a97620e309952d621c4085293a4fd291070d29e88d06ba6a928518634144745a52926a414928cb51c2728e9a71962d41fd5f12e225330bb2f2bb88384193a6a84797d15e49823a949731022945aa0e2ac438970fe252448331262b4a393345c11a658bb22e4f44196311d28c6a89315e35ca725e5485b5112be41c449132860c341c5688b20a9a82241c49330c3585f97627e3187f29e126538a94a447d2515f1432bea996a1114e53b11f4dc20eb69354741024a45691157d331292c64cc30d1145c4cc5392d15e4ec4f5171334dd7707f1172345ba5e11f2dc82845a522a4998a716a4bca591713357d472e420abc9770829a126e214614cce498916a2f46192f1128c824c55a3e4dced0a5047a262525297624c4a51717725c978c315e23e44d330b9444294cb10528c214529352ba4f48f85da4a5d4998af25e4482be619764d4448cb1462224193308341c6b9050a4a0aa3888aea2bc9793a08f2a4888a522e7688391f25a1f4988d72ba4f451c4e93d23e5d8ed2d4e1)))
(br 156
(br 128
(k 8 22 0x57c2ee999521532a4f904992b26e1a43f8cb17e299c2126c48afa8653cf929a1641b8952ca14e8287108a624a192d0e1464a50af14a29c5587125a224750ab11929cad10e0bb384498ab0d54648b1050b995f4bd111520846a9433125949484509329c2a4892f410625e14a348572f491176694a292d0bd106708ab092214244d50294ad122a19f212253820cbd2524b47c8710bd2ac6d05e93323c0c6528b3926af92b1ae2ec3e4a712a0c65685729620c08351d431264dc8290e2ce47cab05711f3e497946549da1f210e09551c690ae3e45292f2561063f952106558af08328c6a88b226284b70e108f1c2294a48d515e3c92f0951fc5391916e2f4c3)
(k 9 25 0x14324e23ea783f95229a9f9530a14d48e88f8e12d447d3d1734bc4884bce3ae6998548489124cd471471554cd6108b4b48c81c24298653c5f8a916a59c5593324a2d24949ea4e24e96823d4727e3551909d99b47d732ec50caa93d29e49c9691929a9ba26142172498228429425386aa4e1431262ac852ec4cc284a715624c6a8da14e21495048a6656899a522be50c9a91d27e4bce49272f45e51916e0bb284c31062f51f25e2bc5f94b1564dc4bd5f13329c4cd1913718c2ed2708b4f420cc32522b4c912908547c5c85d9464f45e9c214347c47c4694e4dc23eaf88fa9e4641a53708d35c1b4bd12f4a53308b05391a8fb0e07f14e8f9370bb4ccc308fa6620cbc83194eae8f20a32e42f8bb1ae20c4a85c95a1fc6185c94e122558f911a3545b9da23e1da2dc3685108a54c870ed3e45e8428873843c9330a130c5c847c8524c2ec618934a45385e8e11962b4949565aa2202d46919254a523322d40a661b0622c539f212930c4685296a5c857c5aa3eb285495652c8e854a7a4dc10611e5388e8fe53c2dc8b17e2be92a52b08389531441f2b992514653ca593d26e574e102f89491e548790ba10c53ca326e0d25d8419f247c384ab19617a4a8ad14e224969da07ca6a4ec479373b4a688b17a2d45085739229ab294f27a0d68e88f9c223a53d6109a972bc82d4f94b464922838948851332324884693326a1fca108b1c44d58915f4442a4b70a749c49d3d0bb13f4f45594f196254458af3844dc5c93310724c244a70e128c384c31961466b9da2660914cc5392641c3892924e15d4cd1305d90a928d72fd05))
(br 150
(k 9 31 0x1742d4408a10b759c354408510e28f8c09922a62e85856757c49d4928e20e8ba522164884099628630caf89308b47c5a88fa2647423ced1062ac5b8a338455c8b94b17e2a68f8e12ba4ac53883a7a244c08d5129524998ed2ee51d4f0bc8649170472152913a32c5a85a8753850b0ad51cae8ed5c457424c6491d16a70a6227a2d4a6899a5229ca59a123e5dc76917156978948c9262514a494b2664ec4996325635ca385a9da4dc4a4b924e53d191292bc23c438c342c9a8b71521765a8830822ad1f10b292c78510298ea4088392616a5f85aa9e2166048f94e0d6252838a92ba2fc928e22f2988af1272964eca994f0e258d190a74bc9b85097151c25e1d55f26e99869c8129e15547d9115e4c49791d3b451c979072624744188595a2625494b32c4a45a8a91427085f97105e04741cbb28e2bc5a883274f90c30ba03ab462eca195347c47c8f17e4cd0b15f18c325190874dc2b4a1a8e14e2949d1bd244284464f928ea782743250b2ee35c488ab10e51da7574244cb137232978a194f4741e4294f93b420e8595725ec88858a5252474a394b25e25e55822c852bc574ed0ed32c5f9c21da2b4b714f25e08753c106a796e28c19847c8311c47c53c5f26e18c8e8af2aced1921c2146a78bf15e998b388324c244348a512a2749785b91e2fc648620a5274cb15a15e1a4a72a501)
(br 162
(k 9 29 0x859491921f24298621c408ab0fa2544882ac853245f88591f29e6a87c8912342856d414a19270244f935535029cc942cc88951862ca808e11569884e996034a02415691353e4b7101142568bd09b91f2ca1e4a79074145b8911922b4b910524e2869aa260448ab16e808a495a6249d1922e4214858a71762ac498690ad3542b48b96e1723c94215a3252726a23e2747692f1864cc8b8cb3626245f9c21aa988bd4a422e42c6493312944c8f9420a12ec9588d1924b8bf0c92ac658d50c92b45e84e94e4c5250810b099248842956122808cb10e1f4205251862dc324d510b2f4244e12628c88c8539f25549e8b90e10674a5070b93b4958b0a261c2488bd16132c45d3115a5a84950b2322149d88d1293545c93328e1194cc50a0a156604c91050862844694e4bc28535085a5221692a2e1052045388f106b888387d232148218934c4594999352325345a94f25e4eca38835842f48288caca3549796911a3249a96144c11a858308c9464a791720e44c5a8b91123849113d2523545682928e4ccb889120a768839190692ec0c2494a588d13aa3ac220e709551aa1c2828d08d524497850a6a1229889988d10a648949da7c843917086244244631260a489844c853241a53312911f4cc9893717e45c658c925e1a4ab0930853b4649f22ee4bd610349262b4a7404a9)
(br 90
(k 8 25 0x2b42e285931266274d09221c4244e12c2494508b8a8e266898d72565549e8bd23a08524485899a92584aa91d1334c42446711f52cd093d163292708bc9722745087c96e1c5110c310a9895a7ca326244c5490a12dca39a10ab584388b91c244c6b92b0e12ae44cb09312569288597a5549e93b04c56308135c438bd0f20e4aa9224ac5d91f085922a683c86912f204aa94926642c4b89d1652fc308c32b442ca10ed2e42e47116e2f25243c9c223e9ea22ae84444454924aae8b728e2248ea2e23e83929)
(br 174
(k 8 26 0x14310b24440a4a20c499270f947cc892f26629c2e238a6a1a5190c89f25c8615792e25089a9252762f4e48c926eb09a10bb055a66464f944c495070929f242c648d720e1f4b492b29e4bce10a39333845c8932c21a4d092f52422555085a4a41464a7a1c24151706913d42c9589ea0a57c3e94d2aa54c8f8f94041ae54d0b06b4042b94f18b2aa49c45d631c253c6329a15a8f8479762166a88596e2ac2eca302fab2a2e808e120c42d2f0d524c1f535276988a385ba7a27a1fd1120e08e5850b11123c414c4a021c21c2888ad3123547c927286a4885abe21623c6b93d4bc40445d1153c768998795544051f0d517e594939530a190b244708b716b28429e3495529224a224ec548a526a6a423c5388597e7c8809ae12240470a6e4bc2a53d15f16e202619271ae2949d93547c4bc2ed3f23e35c50971152bca6211e4d48913110b5c48b9050a129c28579105204c49491ae4ac2e5614949d)
(k 9 30 0x594a68fa10b45ca593b11d3b41f5552664289997a35456a5246445d4920a0494a4388998438a525628c4993315e44c29a5215353519214225370419da312b687d12a194389a926ede97d1172aab28a79335250116d15a354610b1a3a4dd010bf6245193b20a4cc4050b22642865172524708528c22f4468d54f46f4828892161c5350d507d27a4284f4853b45c92225208f3b4aa90a7c85e85e86127a325614941132dc83985266584a691d4a438423a55a9a29e4395527a4286495a1469a8d50c94944984897a26a474a68952163088d0228872143488d0f27c94207a15a214691aa1f4488c911a53815c8395514a51d570bf42c584ed0d55b495838a0a24a328c190545c5846aa7a2a651c8391f25645c7090b0ca1841c42d2ee3e49ba021c2a48a72744cc54c45c538fa494998f90e124d291aa42c3e4cb0e11072f4891291c245d650f95c410e7ca320838fe4fd612be2bc5391f11e51cb2971232354928f93b43544f4e124421c7c8bd27a4744690b1aa6047689155423ac487d0c91a42bc9317a2c2478b3ada27a2accb13d5942f49e8e214e7c8ad0a3094a7a5b4428c923c7c8bf15a438c2a328080bf53d29404c48e11473b4538d524a828da17a2b46493d1c25f45b89314a0b745d0b11a5e4998aaac23549a8bca324949da6212b0ab4cc3e88eaaa3b42dd3705728d0129250caf91716e8089d0c628c55865a6e5ac498af2f211ea78519ae2165388d1aa988808d70be8391f2a627a20c478bf0fa2c29997125647ca994351c3b51910b49c9d88e91f4144c5251722764ccaa9f20e14748c92544d75))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000004004200000000000000000000000001, 0x92c9249040000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000008004004000000000000000000000000001, 0x12c9249240000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000200004084008000000000000000000000001, 0x92c9a49240000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000200004024008000000000000000000000001, 0x92c9ac9240000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000200004006008000000000000000000000001, 0x92c9ae9240000000000000000000000000) := closedAll.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, true), (135, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, false), (135, false), (99, true), (141, true), (119, false), (115, false), (113, false), (109, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2.result
