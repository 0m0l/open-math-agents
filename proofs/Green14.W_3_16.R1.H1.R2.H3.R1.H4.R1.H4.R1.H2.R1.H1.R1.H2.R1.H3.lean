import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 5 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3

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
    ClosedState 0 238 (0x200000000000000000000000000011004400000000000000000000000001, 0xc4008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000010011004000000000000000000000000001, 0xc4008400000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000004000011004000000000000000000000000001, 0x100c4008400000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000004001014000000000000000000000000001, 0xd4008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000040009014000000000000000000000000001, 0x50d4008000000000000000000000000000) :=
  ⟨(br 87
(br 118
(br 104
(k 7 19 0x214254508c2127654b68aa2768791336caa9071ee504928ad13e20c6394a0952943a8551242c86045288753c5c51320e22c4292d14f1ecb690f26a24e9d8839064880f61e9224c85f83aa3e41c8c9135642543dc2ed471fc8c87b8e620c8b95125a214aa93919e31d31)
(br 80
(k 8 24 0xb315652c9d8ad24624e4792f03fa3e6d8a713623e7b86796e0cf2cc479a626e45cd714f14f604918ad27a24a2b4912524b440c9b1115b46b8b71a64eccb604949231860749084a46d882a68d313649c9b869a5e5d467d111255949e9bd07f25e234549270827449107513a568309292945ccb092f56435c658c315a26cb29232964f4b095927eb6a2615607a6589b0819964883f96e2069390f0b72d435d9514a48c31433d2716e19e4f8a714a61a0e1a544c298ad13624444d3b0b736c584b505915a9086b9662268d88d92734c44c5693a24e6192d29e33d31)
(k 9 34 0x11e0eb220a20a6bc869b2220e5d8730c24a8b70754641d5610534c4424b3094932094909412a25649893523432c830521142a816493922176538d32264dc8f8a311e20e618292c21a65991916e4e88486a03d122638c31762dc5188b0720d44384509220c468950c25284d08392a5cc4188d0aa1ec6988226a1869383a94e5445b96116619e8c96a1320cf11a488d332a31c5b9731862cc81aea464988554f41a41fcdb1ee41c659030aa8d21fc4596110e0d5810d328e25ca8a125f8c502648d2be30c518b31fc5389f1b6274228490bb1444a826e8188f244838bf14e2cc2390e23e418930e65842695116e4643a95a2be49c9e94d226494c091118e3a8691324883911e2f24e82089d154274830751322747b1660d46284887f2b4188290695842648d08322c4f4732321349b0cf0d22645a8292324a42292111a1545384c82926223d2d14a274234b30b35344184d18a42812846a4a5044a92129a4d4de89aaea2da9e8ba92529a50412a90b1a2468493d14ab08b9841c951041a8190420e428a5a2c2705891031a64b8469750fe8d84387a07f0a2b093a0d31a4991092da5689292d125644539350d223c9113d12423422c3d0ba2ec878ad13435c9e96113e47cb28952b220e968912142442452d2b210a94848a1243c90af210e21429046c9314e22c4d8871a40e88f06a20e35c4189a1662e8428a25b434c5d92a0d234ccf0cf26434c9706927456a3254949)))
(br 150
(k 9 34 0x18646d0710e4c49d0ee26c5688b29e2545084e9a2494918db0bf40c484572224245488191b2cc21d170920b24881268c84720649c7097e484509231523bd1f11f1de36cb70ef2f465820e5faae1529089117a28c688b30498a33cc8d95926a4dc9385b1524bc83a3e1e6384ac9961de32d231471a648d1117b246484db12b4246b94e09525e2cc528b71a68b9092224ac619230711224d426d4f0d755c6184a9e613c55c4d0c319c244d141c0e230c958d30ea2690e1228d8db0d70a610759c9e8c25644f48b0d32fc688c326a2226da060e227426a3888323229c4594a2f24a95909d4c4564590951d46183895a909762124646d96f2be5349892518655ca78d327e4dc9792725223e4f50722245c6593b31c4ac49c2849398610e9a8a725e26c9116624e8f8b71252a44955709d2da55d1716720630c9b93523e46ca0892a2e1aebc8614842750915713a8c84e9173841a4428a71861ec3391b1e6154418590ea55c491072f455c32c911c226c8b96b26420c34c4da0e63820d030c6464a310313249c5b91713668879a626789c812d2313e21caf8b730633c9797326a5646b88b9534ecbb08332c6d8a305da5647c2390710e2946d8630e24c428cb719618e5492713115255a1224626c2dc4d9763bc6d93513222c538cf1a24989a8a51322f4508d70924f4498db2b24ec67850a4e1769188b8bd2a4658a33cc2ec8387997e2f46785d9355548f9791968d89d852a6254c498a319636c9192b2f24f49a9591ae909371251ae4ec9e845a56242ac96d09d42448ce10e128c9b81c4c747c53d17125212658610d749c26cbf11b28e5d4678cb29a624c89812b24dcaa94918e4842848b4d449cd140cf70478b659c5995329614a948872aa5249b92f0f32b22cd2b29e1e6938cf12f0b656477a3e11f3cd1b1071de248db0919ae46cf702da0e3bd1109928c1545104140cc0877a6238551)
(br 146
(br 78
(k 9 24 0x30c4d852a063cc4ed071074d48f8b724627629d1109f35c40cdb0ada7e55ca392b12b52c9388d25e122a085929a2dd1306128c26ca68cf0d149c5d84da522345b8c54247990312caf8bb2262cc30c6ba462342463898a20e40cd30f73bc236a383fa262527789b176234699b6122138d325ea39231a22fc938a3a625a4898389b62a82a89f3cc619652525845f8d21c46892f16628c6d9314d42843b96e1a628438a221224d41886915a3bc5f8b31b60b2918712264a45b89918c250f71574c49709d9224d43454f0fe44c9182a9133dc2cc3197e226518a4a4e55c5b88990336c4d5694f455c5946da264f4a494d1135a41fd1b05b09c48d070992d41c48496e1073cd351612ca4d48197106621c1b8b50711a4a51232129889a85284b21c4d8ef1864c4848bf2261c43a8344bb48c3449f2441d448c9128c4f51164405b23c2689b1ee1dc8486b8f31fc424531a45681880a0b610829c7f064114a52f2322988290db1c433c992a422650844cb71a48f86da0620c3dcb0a6232a5f94126a17651c4fa2204236c8f88d14e3dc029710665285fa0e18633c5b8bf18a0843092717627c5685121c51a420548bf1a4439490b2c08d10aa40c5a92725e4849e8a30e218519)
(br 90
(k 7 16 0x32c8741d2f33c6194712723279883a522948b8a71032fc31d1311f3bc29c4f8971164448c9b630240c33c4ca5204a8488d90924640c424db1d41d470909236268658689b620c4d8ef26a2dc26a9a2ae1223f927212898489095e43842454b14636c5b92924e584ab8c20bf3cc1a44d294f711315632c6d93b22e4fc44d1b0db1228f87ba524d43dce127233d3103dc75284a69412563cd21)
(br 198
(k 9 30 0x142e88511520ef2442c8c30a094f2761c475344938612421282902e9527080d14ec6b94959425424145bd0289524242e8710ea948289092642a40fe48c2502526c1d4ef07534c33c8d2fa2a49e9112449086a0e2034450cf6542eca511a678f70ee20c4b8bf13623c45cbb052114b488b0508e11ae26c4184a9090914e6f46187b0b23443887514a268508690ee4241fca90e21d4c505546b8ea2fc8f93d2522cc288452644b84109a22c4785d0e20e1234c51030451867091311e22c4c8712842352137a142ca8d114a1882648c85d32c618a916e2ec1d5652f220e9e826a52144234191a21863885945d244de99514a56829469124244174710ea0451a43a8c3252184488a492933c1a56913d12c51d272721a681841cc51fc3dca70c336c174b70ef1228886d89a5082fc678ea2ec229292462dc8c84d34414e5083b98a2c2548348ba5044f8bb1c228c248912940d11d4778d35ac1a65f87151c51ccf2ae48c618619b621c5183a89217e308b30a21649902c9221c4509111b62dc848a5070922b284d2b43d)
(k 9 32 0x2ac899272320ea4d87b28e28c3dd0308f9352848c9961313dcb716634c5f8c30ef14727a7b9a212705d154af91f091444342b49392929a8b72845993133c12234a7b94217458cc30f74c48caf20a333c7b850a72b285a4ad2ae2dc4f89b2365e49884d8ea4e4909652ec23e2a89a26220e44c9c94294828c911e635c4d9191b64445694e28e33c27633c7514e509112322dc9a8d2a520bf1d4a085d29e4ec9491119e4d45ba3e1365d8688a21a6b28493aac0838a120c22064883897e4a45b9191a61225d8c3092424688a706252819c4b8911de29c4d82aa7a508490a22b40d03dc872842853d1464848c9c207a29428e13c33d292845502e99e29c528751de44c5f92216e32cde97b242594538bf3dc16e6793111630cbe9652aa2fc8491f1c45d8310923481a512c69a8e0549a92305565420c4b89b2dc4f87b083b2a10ec08f70cb47c9183d8f745cd293907f46c8182aa2622698b7a10e1844d0f303410ede94a28e189422fc08b0ee55cd28b614a6393d0625091b0fe484889032321645d0e128c08369455226444818a324231c1889f12e0f43d84a09e8aa48c8d88ba623dc3d9550cab7a1e88b0ba3cca108240c710a21248498a0ea2f67b8e119e21ca08a3049cc4a8e60cb494d2523a92310e5e5a50778ea28d1f0924f411f322504752723bcce9690f46883502a1a4288592440f5d50a72949a9321291ae2521d46db4a4c41547ba261ee4591128433c712122f24c81889929c2844d0f72946548f9692723853d13d2ec068c5092468348b884d98a2e862ad233cb28f70823849e99f10931c568b292210e5384881a0925295706a0d22689911a484a9))))
(br 154
(br 131
(k 8 23 0x12105592a9386909a544c08619c21c25a8a3a765642548b11f0cf49cd11032563ccc59592ce32c9d9ee0e21845488d31467a7a484a58951c22d48f9bf09e4bc528d71321fc7b9420591226194e4a435c9d8a118a344658d31c24a42fcc30879869e8938c329c17e798a71a24ac65a3ec385a8c315929c688d323635d550a71470f65f84c9965d4208831a62daa08ba8c522c22c798ba14eac8528aa0c26885f96a0912ce5f9860fe978708a90e29085f8ef12e0f661879a3e29c8d8d349d6b0b508315652cb387ba8e4dccf1de21e638b724614724243c8b314264d31a21a653a9e1591863883088f9a229c9111627aaa8688ba122469210712945485388d314bb)
(k 9 26 0x9c9b644449ccf11630caa9510c33145d848a7a1422228f9de24e538678c314e5058125e166274678bb2964dc6288b22255c958d314e4bd4f0a78831768f9ee10347c33d1b17e2ec538f728230ce10a115229ca08ef0e2ac88da620cb50422d192ae4c49585ac6128cb394b17e29c978f735c2648d8b5196284459311863145389e9de9189f91b34435c9f8b5152948938a7a322d4aa89c94930228eb19291765bc9f95502616a4b893a36544ac93b2ae8f88d98629c989e61653444a4a511a1a2a884398624c174a90a11a233c269292a22a4a70250b3184951a514a4ac991290a70c252c3b87b8f31c24ecc0aaa5091929a104be9592c226e53c0fe50a5229c32ccf1392648caca1426189486d9226883496511614241893134a896a186154548d12ec30c4c49b9de1dc5d8778db2fc36d4f1e640c4a46896635c614b284997e33c5b8a70d12ec5951b2228f85b5291662a28f93207a47c59d652b225497a3218547c5396d0db3bc7b8e10f753c4aa8e4e829c284c31a42485101a29e3088d0e26282cc508a71766191f09d12f244d11ae1866289511a08a548ac94d2ae29668a9e29e2888885501430ca792925e284b08951a24c8c3aaa07aa8a7a8784657518627a4e94123e21e5393934a4a4685550aa9425a840c7144521))
(br 158
(br 137
(k 8 29 0x36cc1a62488872561b6599863cc5b93a1146388b19635caa8bd0c327e484bb09153c2442d0619762081c5312524851f09f92255cc69032562cc9796328249c208492aa4e44689523e53d5903b8951364ac4193910a989291762dc47cbd20653cb486195a31c36ccb0932ccd10c3131244598f310a1dc298831362dc638cb1762f4aa8450c235c4691f29e348244bb2a429a4ac489b655cda87525e41c818f31ae32c6391129e4e4459422ae4649c81b62ca5248cd8965142064cc8bd11a6f49c89115ab69321311de6887786226c3452711a1a23882f54b0955d41fc91276214c690321e458a78d221e548a096b4845b49589b1425ec6595f24e274993dc30c278cd92a23424cab2da1a622ca10950d24e8a903cd311c46996d142234cb0f312422c94a9e464c5)
(k 9 33 0x1a4498552a61c4ac94d61c2569493b262949b65645e8c518e0e2678ab8fe0e2b08a724632c509862ec2465395218648835ca74bc51cad9b129a4a4978b70aa52c678bb2a65646da72878538cf53c48d750bb24658495890877a9a618f710f29cba91624630d6b13910f29d1f1a62622d29494b27233cac9951224fc9096b14f2d64fd231c235c43c4c8c31a635c6d93f49c53cf725e4acf302e9c21d46297517a2541c253a321525689d097142ca88510f5647785513b1c413a3892b2421dc2088b18e2dc9184f0ba554628bd19521448ca130c1deb58d312b30ca381905a23249d6912766448ca38c753c3857910a584a893224507083a463bc9584e92110f2843f8bd0a12b4c323247c978909ae8884a8908e2296888911211c25545987f1766195115236cac931132a0819e36d5743c9c841132244498cb1ee55497887a3e276958518db25e2f42a8b713624c558b317633c4accb2a62329d887a3e989753442cc47ccf25e5b48390f1164ec9b9792fa36c308979764ac49868a4630c5348c98a2d67b8384c312a2a5210908bf30c9d12311918a6196b0c3136488c72424bd1112326e1c25ad2125e5449391f2d22a46889950503))
(br 170
(br 123
(k 8 18 0x1fd391364dc36c62a563bc6916e2149c8a50e22451308b32a2448190725e47cd73824882520e584ac8b50e23454130221ea8842a9a2521225d9c21c2a481fcdb0d152c958a513e26c694bb2a622e2dccaa2624c17e8b9e62be45ca7157505311391395048b94925e2268d98d2063446d9792a241d750f31075046d9a523e29c57d1b1de4c43bc1d53145c282af8a31e626cbe8932f653c1355908b15245d6b1412722b49482531a29a2614236cbc9032d52113929617687849a2626c8b8b514623e8189ca6e23e40c52cb732d09)
(k 9 29 0x21e2622f21e6538c743ca58b70990c22a4bc89b25e8994916a9490912b17e544979171e66b8cb26e4ec932265e4b294d25e1fcba9212965049c8b52a23444a8a11224fca794926e6d80b71de898a39a63cc8d9262ca3f94914229e978b54a432d3727e52c2524c8d11965d4a793f26e52ca4aa22550711b444818508b30848879ae484710b26945a86912e2445387522e5f8bd10627e43c9794b276424819c20fe6386390914e548908c741c0c744c4a8a11c2b98b31ae4c44f9170ee1265687f3bc15a3f9461291fc879632b256c9f94125e4ec9591720e3bcd103fa8e35c8183d95136c3855915f4441b6bf9524eccb0db22615a6b8e122e3bcb747c061136d28b71ae4bc699a14c49094d292061a42389652ae5349d9496346348793f25e55c8394d244504a49654447081e97a4e426c106528e25249c8590ea948989a20879311c4839811a62dc978a52924aaa21161862a50914a3446349134a0343a8e12b4bb0ef2c22265f86ba4253c9b8a71134bc22698a561864ed1b0d732c14e485470f345c8f94f43c3bd7911712b30c8f92f14e5048d8f35bc1862428b96925e46d4734c0871c4a512a2a45058132a83848430ca14c4a59c210a2b2d2aca12a295512921c206192642b2a262068250855e4b6941242294a8a522b230d0306b93b12627cb295107130ca78831165294932a0c41e8592b21445e87510a6044ac6914e888284ba8932b27991323632c698ef0770a13bcb095117e5d4c30a140ca0a721a64a48f91b09243c818878d21531d4d716e384618a3424c5))
(k 9 29 0x18624cc6963272484509b64844192b2b658ca786d9661050f17a09d30cb713760470847a1216a9786d98e0a136cd304111658c5092f15634c95a0e16e274598db35c2265b8b545c6583a8cb186798948388d320641c9d09d5443094917a16e688911494e41c46d98d0821a470a32117274bc8911b6634a90f31a635d5b08b18d13a54a425d8488d11522cc30d5b56456424210e259424c409d3913120e4ac28513176524c6a2ea389483d9425b843921274242259522621c898a3216ea08778f318e35c8188d2d6564e10550824e48c89d11a384931174bcc50c303b98a36c85126234568751322265a9412122446894620e6541664397918a8c8879074a441d6b136166564a30e10e42d52f12950448832d0f4e44e5490cb20e9b89b91935c41c32d2f42418609328d2b1521c43ba1e35ca09372360e46989b29e3448492f4c443ca996e11b2dca3a2e6782c8c0a822d44c9652a25b49b8a08d711e52c798db4a42525ab221328d89116d1229c884a92127236b390725e10913a46d674a4d112b14744d170b51c25d4428991b640ca895928246c2a891276bc83899513a5ac1c92f26e524bc9173144245a8bb0b7344938cf25e45ca789b2fa29e6b9370b532c45cf310f4ac53cdb09d48462849c9156453ce14c4f7)))))))
(br 132
(br 146
(br 123
(k 9 25 0x18e47a769189b0a34cc4395b13227c56847a761764ec3089f41c5e4ab0ab35c9b9274b44b45baae04f9a69d97e1322fccf12d17e2924e89f13233c548ad2ae2ad2b02d83497e41c4ac8397633d3b13657c978a716e62826cbb2462acb509f14631c4c8519022564e8d108d2b431c4d1522d5130a51a2264548ad0fe2d44ac2a50718a28c6898f4ec9b89790726e34cc708735c2eccf0bb2764ac6795618eab8af9b649c36d4d0b552c51cbf0638bb384af94d1a626c938d744c7709f1430b58f6638a316a49d3b31e29cd08225390bb3444ed3f31a286a48b5336918518919766b82ed3b314574918b74bca58294ab16e998a585aa7635c4c89f0b74e43b92736c2c628c62a765fa3e13e4e46789d09f2a44c8d112215650c9396a20441840a9a16a6d83889192226caf8d318a20e4bca513b44c2a51f2ec2465d8af95627c549272b41365d8ad14633c629ae16a2943b8d10812b43087513b50c224c50fe35cbe86d936aa86286293e5fa0615214ed58af99e4bc5f8bb12f2b42d4bd9561b6a18d30cf2dc35c265431842dc2aca9314cb)
(k 9 31 0xc736ca485da2232c598398b52244e85909d18e5f8d707f27c599330ea6d85b8438d717e2525b95f0f61b699844a72899762ba50d2f1c20966594947c32c9112e1c29585d9864dc0b527623c4b8b75951f49c4ec5d8972ca1dc9687f2922443a927222698cf0cf25e2dc25d3313e31c27d3b2a61ec4586793617e2b4949861a64785d8c335c47d2312b0d34bcab0bb1ae17665a2616e2ad4b0bf0bf33c8d93a83825d3325621c49c51c2ec8715a58c4b92714a8f96912256c9993719e48d1b12f34c6b94e11f1dc2ecd72b634c3a92b0772742d88f12e1ae5f85d98e4cc9d9492222525392d26e33c979460ee2d630d3b0b733c41cbf24e2cc5389d05fa0e8f843a2207347cab869186444a51071967089da361125194931404493e2ccbf3145a8ad15226c33cbb26e32c6387b05498a5584f067a4e5197d2a64bc16428cc515a4dc938b32ce274aa87b18618e4ed1329650d330a935c49d4d0c30a333c5f8679122cc4d89d286408a49392be5542e96522650d1f06b99618a618b198e34d231112fa5349d92f14a43831d4311f4cc978c324e2fc4d8d327e6da061862ac5990314625c18c9f18e2ae9f88f06790e6b88d93729c51c8397614ead89b8d74ccb78a58cb2621c52914719e28c5993b19610e2e8678f62ac1ec5196e8f85d8a32fa444959232dec886391f2669385192914b20e6b8cf0a340c998264cf34c28cbb0a349cb7b060731521124f88d0c21d44e976176628990a917608c5a8678be2645691f0e665813cb72224acab0b734c67c5190e28e4cc8f94a1a694869a7649c2e2969490fe40c959271a633c4c87710e4da5e23e57c9d8e12860872ed471294ccb0865a5e2cc6989d18622232cd711f614938224b708b31c3d8c316635c5498a2224da2608916e4e4538cb47c31c772c250c6985ba5e30c1dc5ba4e2665549b12761432cd70a74ac4e4b336cfb))
(br 118
(br 131
(k 8 34 0x63a7649cad91721e58caa8cb15525a5145d98b14e29446a5647c2944498a12f2b4244c318a234a292d1745b89d92b2ac25a26c488e217e528ab0d2534a294914e2dc208cb10eac89592a20633c4395217b31c6594715a594489852aa4ac938ab18699897aa609e32c5a89548c31c9790f26648c30c9b13a2a4a392b16e2554309546c32c196439221365a8ab14a4a44e88f11a49c548b744c32c33cbf136a596e1fc8b9652925744192311a5143686113a4b43d88b2ae25e6386912f2444491f24e27c2dcc318a25e549750bb2aca994b04a9262445486924e12a22d1144cd709689b48cc088729a57c569492ca43c43c514aa8a94a53b2965fc4ec5fa2654c24cb512b33c31d572661361fca894319e2fcb3a062269389d90f14e55c5492731431c6ba3e2dc244af8612924dc9692f0c62044993b0c512c679967b82acbf12740c5a84dc9b2a2658388120b2a68968252a2a2865ac225499)
(br 137
(k 8 26 0xad314d71232a4348911b61b65a86ba8a156534bb10e46c9586291f4bc46d4713118a9d86b9661ae9b85695311a274628a515255c558b716636d0b0db49c28c8d9471b649c2dd41176618438b734c4ac3f92740c1024984926e22c6987f14140c658ad1552ca55d7f01f2d455ca328e10e8f96911f49c28c4ad2728e4ecaa9912f2604ca97f2240b54ed311a422d591325f834c5b1222d41329d8d25345489b13e17e4cd0316e55d170931662d46da1e0bf3dc99854854aba274599464bc8d89b09397e6d88b1765a44bd4d0932d42d44d0b526435d4527608935c5d9961ee32cd34a42545991f2ae4dc458c324e2fc4d8b727636c2cc8f93a3145285f9a62d511)
(k 9 32 0x1430f745c5d84ea92564a589502053b3dcb497e2164b85f9662164389192f27c274a712311742cb98b34b44dc638f725a2cc4c4bf266a788190b10331d272ae1222d45392325a888969462ac4dc27c539593225f4b297528e48ca594349cc307b94e4bc939b625a6589b8bb27220c468a92dc40ccf0a796117e5d9ae19d4bc418ab15245c99927246644c29452da28d290389430fe7b8979024e49695727e36c678bf2aa49898a3625e36ca59332ae40c184cb18a234a993714622ea784b25a132ca97e184264a310e32c5688d15254c5148ba9e3145256d0cb2ac4b4db0bb4bcf70308a33dc9788d2de55ca98ab18a49834c6d97e8888b93e25a45d2309b97e5988892d35c22c819861ee5b4cf0658a28a94ecf72961265195f13e61420c5199e1ee9192f4a44c42b25fa5a52445d431ae314268a549c8da5606da521b6a28418a73dc4ed0b0acada6784a4a292f2166349d926315d50db28a268b6afa28ac289db3a27288a56574a69812ca87817e27c7f57c9386911a2a41067b89f26648c42ccb15649c5f85588f17e2ba568930ab20c2ac41ada14665a066383dcc730a4dc4b883146196919272562fca713a1ee36c488504c7122aa848aa64e4a599513e1ee9392f0352fc31d112b22be988992525a88184392b2ac4e4cb21629cc51390a09293dd432664b44f82aa7b90651c569331565496e0bf40cb305988312628cdb05a93920c988591662743896e2b46290312e8d820c9ca068b848c28cad25a554659332827b8638ba1b64387ba5e52c4a832cf73144b865a5649c4e8bf16e2ccd712f10e2fc9393b16e32ccf0418c72be5b88f14e35cb195b24e4dca18cf2764ac5689ca462543dcc516d5945f9852224cc8595943d1f)))
(br 150
(br 125
(k 8 27 0x1111532862dc85a9e5bc8f8a7a8656c51d870ce16e8594928a978979434fcbb26e25e10e5499e2cc13359cbd8913224acbb35c21c8b2ea23e24494a96122618679332de5646587729e2945b8a7102264618b326e20e4785293e2444bd1134c42d57044a521d4a488f9766385689518e4bd2709112a2dcb799f13210ec18b31ae30ca694b2ae49c4593a23e51c99847cc726e8592928618c31c85a4e1ae7089489f30c112858bd12a2cc3096d25e50c4e9a212669820d1f2dc4bc48a2226e4d92b28c09fa864d94e4c48f94925624e4e94f1a224cdb)
(br 131
(k 7 24 0x24634c99867a2212a5651f2ae49c49c8b18e11e152278470a09528f9430cf21ca385d9ae25493a5e1a632ca68874a42549995616e2549d1472526188185b9ae5e49d95528e50c294d30bb47c498a70d332c2495718e4a4bf2869189f12335ccd8772961b466d3b0ad2f45497f0d749c958918bb47c29cd106994b16c3996e124999571030ad48ca18d331c28694aaa25e35ccb12733cf7)
(k 9 32 0x24e1751669595515232c638b728e858bb0cf45c40cd712a196979330bf36cb28658a319e35c708a4a4e216978a90bb126a38aba6e50428d4b14118e42c21d471764dc9f94b12a1962fcd70a936c42cba8aa0c751d7f05da1651d2f12f08731ce140c554a4a660d113222451a069ca3e18e2064bcac94d2964896527636ca489d0db49c599452ae4cc9b8b714ea786793713729cb792f11e684598b718e2b25349c89f22e9394f1b6594d30b287117a20665c5f84b0c24ac9f94b1062eca98db42c5989d1c28f88fa662dc6186da2249c69a860a32ed0342cb598e4dca5843a862b22f94f1660a332c611432962cc308e61222887514733c28cb708927c2a4d747c36c678870e65388b13a4ec47d3318626c69af213e51c4785517a2cc308750c61c4ce9492ae3846d8d129e27447ca716e26c4ad431164cc619271a645d230518db42c6896f0ba2165b93f29633c4f94f0a2a169586794913e53caa95b2824ec2ca8b9a652c29d271ae4e4ab9432fd31085a6e50ca38a527652c6d885a5e49c918d329e9481ed1713a53c4f8d110e57c678a92a613145cbb0c72d6919570a185faea534ab95f42c3997f13629c4389f28c27d792664a42b2858a94dc28c419792da384a18d30f62a46388719e57ca789f2468184f9b62562fccb054a626b865a5e2622945689d29245c45cbb23c4dcbd0c71962f4449292f22fcab04999531cbf86112a244ab89d0db28cad8530c714a45cad87b20c2a47713e4cca58548d70c25582ece129c2a4cb0549b64e4ab95b26652c32cab53c2a6b589f0ee958478cb2f4688bf47c5644d91731652c569472a652445869a621ec4388f15647c6b94d24636c548564d34dd27068a3e48c5688929e22c50ccb22e2464d8d321649c47cbf2dcf7)))
(br 174
(br 137
(k 9 27 0x272624bc99d342a399d1c257cca9754bcac89caca52c4bc9ca864dcc081d4d12f42f51712f40c2e69192f2c24e48597128e28cba9b54ec2251f13a13913945c559952be744cc97127e8f86151f1c24993b1594bc1ee51c818cb13a6749b84ab08b097a0e2b2a821572ca685236b426e5e4c697147c85aaa10b634da96513a5054d11f11f2fc9789d20e56cb294d33a1c4bc96946c18a2da7b849ae25f4891a646c5eb222de1d45e8910bb3ec3dc9f1a62169d95709d2b43dc5295f0ce2449b9570fe2dc658b317e5ac6192f43c47cdb11f4e4aa8af9432b62fc47cbb196554d70bf0d72a4c54c45348d89b17e45c8f97116e58c2dd3715752cb6947089554555390cb17a8382ec9305b8c72ecfb21607e24c3287536c42d3b1323142b4a90fb3844d87d98618e16507083029a3e44846a0e2aeb28b316d2b4308991c257cd719d1325fc308752f26582ac890e22765b49d1524c4690a58cb6643144487515a2951f27655cc49692f2aa8438cb1062343496516648c4d87f22e41c5b9a61a215a9897a12824c348612ca28d9930215a1b4892761d4468d309b2f4708ce9a22aa51d8908936c410bd15a0a6c0b0a948ad91f1022f4aa96f2f242d11)
(br 125
(k 8 23 0x468e612e628b70732f443d3b10b26c6b8a38734a433c5b9a635a408488972d255ca290f1124a4d112f039a5e948c714a564919471294dc46d5709342c4a53b12340c35d4909c9372a2448ad2161fca48a907f3449491b25e1266585d9668f843c7312230c708d7204a30a09461c49c949444a5a3e51c5e98929a1a4b29ad2162da46c9785bb3a23e519852aa9488fa7625e9c82ed475240d2ce96d2c2d08129761c44e8a9216244a295720612432b3a52c9c98129447c245495d446d7d3222ca5444ea220c24082a51f29220488ab24385292327e51cb0943276554bc94529a1d49492f2922744989c9661a2a891118635cdb)
(br 131
(k 7 24 0x2461968894909d23e6789198a45ca690f14751448cd71362ac6395b4bc21d292362366188891f2ae5549d88899614a8d88ba6e5fc878ada8a1a631c33ccb4a46b97e819510fe29c4d8c51ae2dca38a4854a762b42ed4125251ca8a465fc5055329628247c4d9552a658d430a397a524b19a6206ab85d9294fc2dc8719e23e659370ca88d4ecbf8a71ae2dcb18cf26e54ca595b2868789497e534f7)
(k 9 31 0xc748c629ee2ce8188b12323c4e8971ad2725389108598ea394b10e35c13643a2e2cc48cc30f720442cb7094a165e44e9510ee4e4ab9492065f842dad46c42ccf0b5a1635c6787ba8a8785252f2161126152912245c345032362089d84ed1734ca58a319627c9b88baaa46cab9390b2a162f433ca92a227642cdb1512942fd170db11a32d290912b41466798a0ad2a46289f2a22344143c16e658db2ea524408cf35c2b4628cf14f2ec558a713635c5f8b710f36ca292915b276ab8499960d748d493dd310b5a464e485ab24452314627e6d95329e52c9b8a50a55e421e858cc9ee9888796d63425e6dafe51c5cc5f92f35c674870a5a1e56c53d2321625ca3aae15a5fd750599b65cc989370948a336ca993712e87a366144ec6d89dae2624528870db14a8d93727e5e4c0aaa50c30a9192f2363449d84c9b69c89893b2aa50ca590b1b629c2a54f10e1b64c91b17a32cc28bf1a2c8850cf709ca466396712e52c4390b45c04a18a5f9852a66450f28e45c2792f10b21ccf0c50996444dd6d0a26d4aa8b310e6245e9651a2818a986da1617e6787122e5c4c490305ea624694310e35caa922122ac8388db14a8885d82fd6b1b624ca98baa46206408b3176024208fe2f4628b71521521124e84511a1842249914a4c4408772062fc5e8208652da2a4228bd0921d4409767b81125b9b68d82250324454c6652310e2b45289112e4ec5991b206388a386dafeac840cd733d4110b0cb2b4a884514e36c36c8d13e1967b8b319e1a42347b98517e19e858ad27432c5f8cf35c48cc898a3028b8bd5251f))))
(br 162
(br 137
(k 8 26 0x2944c93b4a44a4b716621c43cc327e18e1968792b36c24c9105d9f6a38978ee0912ec68843996184bd0178549965d9160db4ccaf9230b54a45e8771fc0824ccc712a57d5b1470ee224d326e0d32f45987f45c4a42ed0728e5f85d88f09532cbd95b13e1264889918e25251d6d28657c618bf0ee2ccd708391717b35cafa662fc9ba0612626454aae15324c5484392a2cc5288d2ae1f69d84f8639966984cd9f0f62cc6988b15256d0312f0a540c839570932fc5ba8e14a13e5d986152988bd3144bcb88b29232ec9498d2aa57c9b957157126a38d3256256624ab9474ec4191742c1292eca510245c4a9331a610e6289d93e13e5e89b1ae40c35d7f0bd2dc5fccb09f4dc2ac7708117629448a5616e1dc65a6217a2dca792b1ae40d53091176082449292d4f7)
(k 9 38 0x858a511212eb5a1629cd0859087a86978c51522ac32c5f8ab2766d82453f30c2fcb30bf16662cc295534c55c9d9f65b436d534ac4f97916e31c4aca198532655cb196f0f659ca595f1862dca98fb41c2d2858a91a62cd5b15135c2562565489917a54c9d93f43c2fd6d1a209abc99e0bf4ad4728219e4ac5cd4328e57ca0971296256026ab2879832d657ca0996b08b9b0a4ecad9032aa998d08b54e430e5f52f2da51caa95327e57ca694112b4ccc28d12e65e49c90753c0cb4aca6a163dca3865ae621e7d95728254d312ca1072761b6126439f652cc294a1b4ab8c288229a20e1267da5e55cb28639b65481849314a4689da16095a5e5499615236d310253441f64397a13b2561c4a996511e5d89f1ae1646890b1b62aca7957262104538cb3dc2f4b50c728e1fc61932948978bf14331a314f75244ec5442a50f564a09472661967b94b14318a979791ae40c98a6e20e0fb0ab41cbb149244a3a5e25e2dcd305498aba8c31b612a8585d89994f4bca398e20618a83a962724ad290c515b4c4479431321fc31c62a7220c9f88394343c41d4705398a50d2b07708a0c49490f2864dc3f89f13229cd70992766d88396e7ba462b625417a6990e2767b895aaa26e8189da6625629c4da5e17e6b89d90350c12a998b7102c289590b0ee714b797d14e1345a89120e2f4ad844b1a205492ae17a98898891a92b28548994a517))
(br 166
(k 9 29 0xb742c4e9534a42dccb1ee54caba5e234b594713a3669d8aaa66988810a19ee8b8b59562cc24cc31a621e32cdb08797a9388590e25e45c93887102a083dd1752414f4c4b98ad43c4189b28e5248ba3640c1434a4aaa6612f4cdb326e1ecc788b2fa5ac559530bd34c3b95b2ae4ec9390329652459d1b1028386d90319635c4989399e19e8daea18d14f13f41c8718e56c51a5215a9b97d1032ae9c85e95518e33ca79372c21dc8195715559d472765242ae9791b4c419616e49a528588592949c2ec8110f04396a24d2936c4ec5baea7d850c7d95149d590d9849a8e3ecc709340c2a4d716627212635c9da6257c8b91b2ec4eccb11b262b58d313963424c51c619ae45c4f883aca196ab8658b316ab5865b5a1f65e8638bd2a67b8d34a42750b07092646c8592709d4c57d09f07d96a6596522e4fc32cf70c251c9b90b1a249c2b53111a19635c9895228c6989497a1963b85aa725b84e8a916a43c4cd3b0bb40c3b84121649c5b9b61a215a5b90216e35c8389f22e4eca78892364bc9caea56513)
(br 90
(k 9 34 0x26621cb18db10746c50ca098f16e8f90f0a0a6650d3f06310e26c708a72b69c88985ba3e7d8ab8fb1174ad0b081282228b30cb0fb27627cacb9230c5b93922e9b87b8fb1134cc21d1f14e2cc85b6a16136c36c910ea4aca58a31a24dc8b8ab9ee2ae46cba94b1227d8b2902988524910915951103f8538bf1b6858b32668f8c30c626d7902684b25c5384b1366d937224438a315a0d41e8450db1b41342904a724225d91912ae5c4a39377045289c863124294990890a191245c7320e2c8225910b27b84d8cb0c4224cc9ad13b0973dc3dd0f20ec88b30a1a367d83f8b714e26c8ba7210f29642c52b32148d21527043a86d504c4844844a864cc4ed071361127b83a8a223e2c865a6e51c0482514abc836c691f628c89a6211221c5296d2162b44d9a21741d4e14a44a410243a3e4ec988989a2504114bf08918c42d370ad06a888408ba2868386d936077186448cb1ad2044f8619412fc2249b20e3682894716e42c9b8812627b82494a0da5044f8838ea204990bb38551)
(br 54
(k 8 34 0x4dd4723e3dc989572164fc9b93b14f5043b898ac241c43d1b1a62826589493645ca90c2136a884397e4ac44c6989b28218e498a32643a8ac9020a7594308690ea254911410692fcc30949462fc6398909a9c8858fb2823dc8b91b1a61dc658611291ee348549365442fcc30d711f25241d410d24c4b713129c19644ca326e5f4959172361a53910f1d4c50a913e51c488d71a65444a8bf13242d031313443dc6b8c704097e31ca718a1864fa924441227b8d71462066188992931c42c7d8b75e431d111490fe28c5f94b26643c47d3908746c988f72d6264318a732c2826394722230c3f8d11d4ad)
(k 9 37 0x45c8d8db36a52c528e21525eca79c920e28ecc8b5ac661cc89891a51528d854ade152a5a52112708449a20e2b482245f8a74a44d88f12e164b481a54409d91247ca56953908940c069224a5244694618b314e47c48932204a082ed39282314948ea08da7245da520e4dc958b31125042eca3941544695031652723496925434a348d12f2544408991122623ab0218e4c44d038a5244ca58f72623846884d1525e41880d14e2041c8971464e44a8910ea6d44495a2721b628d5144428e2b51f2e630c4d8bd91f42c98831166545492ae392694b0829b023846889915a4ac228295410892b44d0621a60892ec6115a4dcaba72102254691410a24888985b3dcbb09d9526595914e2cc618bf1b621c7089998a28e698948a2164644693122828d9691463444c8750b71372fc6116525458d610628c226654aae13b4cd171652441125b8d317e46c9b8450522cc294311862b4628e10d313539081a6e0c25191f0ea2b47b851544250b2a164e49589b282654be85908a2163444d8952b4269511a6186708288d2564408b304492a248c552416446cad15320e22ca891b186204308e10ea29427cd3132a08912b2604bc9911a215a41c69a92176b48658ad2f28783ab1218630229ca955c0e2898ad0c2b083aa721e8628a48d72ec4d95914655c538db12e4e4348751792451163423e85885a6254ca08659f635c618b711644c1b62dd1f29e4c5392d212e8b8989521b62dc7da362724c445cc52a232c498fb2d240cd311f41c2566291f102888294c5112504889072d263831d1f5e575)))))))))
(br 112
(br 137
(br 146
(k 8 22 0x27c3ecb71de2fd1f186156224c71461de28c6598a0c73147787722c4ccbc8c214c3a8c31962244f8b71369f89f9164e43ec5992117e628b508946c1222ad1f16a28c468ad15222cbe92f2464ecf32ec3142a4cb41c09ea525b9124ec8b8bf0ee6985a88751c919652ec1d49104f976548ab0a931cbe85aad616a5282084491a4c4418752ca112488591841fc47ca52ca28cc5123122348a111f176554419272ca5344095f22e1a44f8a328e5b82053b33a604c79730fe3bc438a318a31c5f8b722c1d49b13b1361065d8bf34cf7018aaa2ae1125dac2184554c52422f2c88509616f4ce9190251a1555810b09ee185890f726646cc0830b7a94862afa1422b4550f71b43ec8f8911425a8b08890771b4308b32fa2ae5281e98a154164b5504554c89614c4284b0a722e82d4548ad17e21cb289f3dc349330a351c528fb13634c508cb1862cc99)
(br 166
(k 8 33 0x24c2dd0327628c6989f21e618771ee1e65a8c70c31952b4bb09e4086198a11612623c810ee20c6913d32c2b46505b9861ee5a8d313e4283097a18a42ca10a323413a58c7b8ef1792d46986133298a6609d4c4858b29ee6344c4bb2a42dc274ad0ca31c8906387b95a35c5fc531de1053118a2624d9852c241c3cd3727e4bca38895743cc6992b26e4bc778c71ee104548a1266a782741a8614c4584ac9794f4a79912d22242ed190e421e5d89b1164dc9395918f51c6ad3d1a65d4859f609590a9898d5042ec5684996a28e428ab0933147791b0851426187796628e46cb686918e184cb1a60a924c328852f43bc2a4f71a60d25e8d717618459418ca11ee314a095716627c698bb1364e8548ca176274ad2dd2908514624c24c8d1765047d8d31312d4ac8ad4e44642753d26428491)
(br 174
(k 9 27 0x13b0a652ca093729e21ca38ad0da2fc1f64987f23655445923224266508820550dabc96e1123083a85516e5e810483942184a094f674c289b9472ae9e81fc610922a45094a1ae27e362879164dc54cb51361767d89e94b4a44dc9d93d4cc43c7797533a50c3b88166466477a160fb43d2f09b0ad55c99a2e1e62e6aba46126a083b8a11662a42c9230ef2d45b8548da26d790a12942d46b49d166314cc8411962f4468c21762d45b8a52fd3116b2160ea4d92f27a3cc2d4bf152ac8308b990208d87b8eebc8ad4ed9d0ad6bc55ca7840a76c884987715a13c128638f71d494b020ee4ec310bf34c2b4cb17a08f1664e89b10e234949471962a469075104a0a420d232a9e96738a2d452da10826d4be97915a234548bd1965ac85849a662462894114ab0834834cc31d42a8bf0da2ec248510c518431cb70bb2d43dcad14a9c827d3b1666144d93720e5549f91b15a1048b92f2c22844853d282225031632443dc99)
(k 9 35 0x2d622d4717a57c7d97b27610ca19371de694a785a98e314aba5245c6650b25e21e8f8a7a662ec2248389b15a63445d5709b2dc9585a97e2ae5d86bac62fea79ee2663ec6186117a17a3a8bb102254d30988d32fa4ac1899d166254b89592c299a8226418e508a315a2947b89511f2641427bac2142698989891841d4bb4e422e8f965266818508850d22a4408995a41ee31431c694c4664d31762b44a88115253c4c9712d2504449794fcc0847cb514b22cb493f31a34c6190b2822a44c979112ba84281c8b2684204ad14a314948518a51845e45492a0c4698bd0d20a964441028c950f72d5a109a214528c51362b454a629089893327e42c7988726e1dc658619764bc8192723e41c30cbf1ee20e3dcd309d234638999521164ed4f02750330c5b93f17e0d24a90b0ee2345d94f18e2a46595723e4cd210a90bf4c4bd04eaf24c4234598ef17e2dc2c89a2b43a9610622aeb28bd50451c99859986508a586b8f716e32c5e96522c5ac610bf3ccb190716949c979572da9489395728e47c5d86ba7e4ccc69032d27d82cc3a9462f41848d0d230c5685523e2c25da720a335c6390717e2845491f1ee4ca7a1262f44cca12ea1d44286114a59491))))
(br 131
(k 9 27 0x44a8222c548d316e30c638b52ba514a59330892fea48a4a561ee3cd230831e6a8841ad21deb086288716e2fc9f95113a22c4c8c335c5146992b2069782acc517e33c3190314a2a45b8c71a693862903196aa8939591272fca3820a3648c32d2f1121647ba1e1e649c3cc9712331c14e5252f4cc32d4718625631ccf08722c2fc67a3616e2ac5f8a51526981cc8f8ad10e18c5589b1162a4538a10d27992b11f46c284d33dc234538a114a48c3a92b1e662a4a28a17a438b396e24a49cd70b73144f93322e1166188799e29c5285688796e4e8558a71162c82c8c21526387d90f2b65244e9532864aca38d32162949391f2763cc55a5e1364bc558f32d451c498b70b746c5590f13e35c799ee15d2d44f8ab14a0da5686118e34cbf4a458c4f8f30ea13e46c818f319642d472522166393327a1042fc6592a16a17e6388547c4ccd704f17e46c859031e66285393d2f42d46b8a50ea2e85249724a568618ad0d32dc4a4b50ea4bc9d46411e8185d18625c7989b0bca0642c8c98e2ac468a515a1526b8d31231865b82e84095a42c6788d1862ac8c8870d2658658c309f2dc5592b3145cc6584298a4a8548c7186504c48b52b21d46288212e0ea2164096a4ac698c51362ac5697e07531ac888d2ea5749e86d12a24c30851052314a297a16a2ac1ec9f1a6314658ad16521)
(br 129
(k 9 29 0x5ac938f3312534bf8b325e53cce95510e27c6794326e27a49d2b22e08ba8233cbb0cf27433cfb266214508d717a12f45cc715618e4c8639668f8678549f68d92f10e8f8412ea2844a8a89564dc57cb30b326427cf30b349c6b8d329648c14cc70bb3dc52448c9d2d45045a8b32d231c6111630c43c618bb166554a18998f74ac679460a356447cf724e4dc61a5a1f64fc33d1f1862cc9393746d3504396a3145195126648c2ecf712f45c2545194d2a23148f26e31c2b4998c71ee9e83a8ad26452450aaa0b52844c9512ca4f8998c517633d6108b23e52c9f92f2665450f4e41842823088f96abc8ab0505792c65d8c735c504cb0b52a4294d30f70152744a8bd1664589e89d30c3dd2708113e958bca1e13a2548f85a8b267830892179554a29411a646cba94729e50c458a90d68f75e53d2fa6649c92d29a6249a92b14423ebc8c315a13a9e92b0b51d41105909d53c6389f21e4bc108392562d59109e93a2a46391f16a3486188207511625c4d8a5152aa86113a5f4b49412ba5151748433c5ac478970c30c3274d728cca887a160eaac8858ba19ead85198e51421d7905188b15a21cbc9ae2f53d0c70874f47990b21e2acad8c553c33c33d2d29e4fd330b547c42c274ba99e49c9b8518a79166b820ab61869686798e47c99a4209751495062a8a6344489d2c2524b289690e8b84087526a2ccbc94518a08f28c8f945176116a69121042749527d19)
(br 133
(br 140
(k 7 18 0x1de2645392b116274678bb16d3cc2fcd313d19eb289e98e2f4529170a710a3cc132539a62ec31ca51563bd4516513a3bcb1a661a62cc30c4393a50c528bb25e262798538d332c45c90a3e0ef51cc717a968948bf8a330c978ab1762cc51cc719e47cb5)
(k 9 27 0x538658931de52c4bca12368788f12f2f4ba887a4625e63863a7a33a5252714927a51ca585ab1e24c52a8a24e21e6789d25443c93aca12a51ca4a2e176176478ab12a26c4287f14628426cc726e17653895a6618e498959de34cf713d25e32d1f08d96a45c798b31362ac618bd0ca93d1d4349de294679270f347c638d3196314a286509397528a3091b1364a8b58952b251c558ad1b4bf09399e4bc4392b2ec9f89b26e49c6789310a538ab2ba3cc5089897a14e658958f74cc77817a9796310a294b59270bd28ca7266638439322565ad170af9ee18e938b323647c77869a2e2aeae867a5e32c31c97a6618e4cb2e0a69de49ca31564fc4ac871762cc4f4c71552e24c91b22e6187b8439863cc9789926e14a3bd1724e2f4598cb2b416b28cf723649c1b4bb16b24e46c8b051932c08225512ba45c2c98d20428cd316623e63825a6251429ca503515a5e9592fd2d0bd18327a58c8d8bb16a56c4588f12e618879e64fc9b88791b32c32d2f24e45c224a511734c17a5393122e3cc998b50fe2849b8ef3dc246224750a11769e90f31c28c9e8f733c14e30cad1562941883d1552d41a46117a5fa522561a69889593d32c9d9292d208aac879856d9d3dc8b9475742fc9e99e27a31cef30a069a622344a84132c9da8a2f20c230c5e89d0d29eaae10255581065aaa60ca98aa93f3cc558b329e33c8d89d47c14a9889d1862fc4f4bd09ea6256a5a0b54c4a78cb102194c29812ae2f4468a915a4a4c693d53423e3bc9893d05a89a1543a93a30d9118a1744c46d09d2546846849d1841b43aaf20f65283695a11f196bc8a20885499d575754f4a794d21e4acc48c715647c5f945196554654952fa3145e8a92f2989570bb2b4208490a421c4eca323e2b41027b8f317e33c6387509a47d3d0bb4b4558cb0d21964a8d316521))
(br 135
(k 9 33 0x1e619e24c6297e59ca794b2b254c56d2109d51c4389791b3ec314ef1122ae14e978cf1e63bc32cbf10e17ea789bb0a26e90a520a50ee989812ca32c9b94f15a12428887137224c296132256440aa225215a9892f4cc28c7985a92633c5b8d72522245089917a3bc5394b2667b84a428cfb25e3385192b22c8b93f07d8ce8f8b713b1864c4b50fb25277828d2923e21ca9129196908348a192e7b8910a331c4ac2045a87529e989330694a4c6939122224bb5548c8949514dccc8bb2b654d7733e654c096327e22c4651b24e4eca18518c34ac4dd5d1472042527d85aa5e30caa85189d2b42b48b18a9882629596a7b94f034a623eca798124e55c9f887102be8244c31de1465d91b1e653d6b0832a2ac8958ae9ae3bc22ccf1864a521056a623dc32961256564a792f4cc4c82d4870a10772f4288b528c568992b2245395342dc6b851a6662c948ef0d74bc798d293b3124a4a394b56cca9852a653c44a461e64ac29cc31324e45e8a119618a9b92308b4c44a52f08c97e32d471de29e4e4a595b2b222c989f64cc5544bd315444647992a08f4c44993318e2dc4289517a2844c9ee2454506189950c9495105197e284528a90c32ed2b2aa186988c71ee09d28c5d94e1dc264f304ea76284538f714a61c958a916e9b85f8b71868d89894312b0992fcf714e2843dcef0f73ccb50619435cc5d8f30a52fc4a4891235855d0931425546b85dcc34ad3304f8bf3cc498c518e2dc778d719e176918951324cd1f07997655c4853b1ae48c4a8ef142a7851851a5258410e94a560ee9388d99e4cc46d1f0aa96e4a862a76152ac8a38bb4bcfb0a918a152978bf122134638459764a49085532d35)
(k 9 37 0x4a4ab97650c9c9491a625c4c4274d34bc4bc5927e2729b8751de25e3bcad1390b720c9504a9772825c4ad87327297a667d8a6a4230d1b0c318a2945e8ab17647c999672329588f09727c538bf1ae31ca285f8cf2ca2549a8b718e35c8f8a91a6939590c74f429c6189515232c6b92b1a62ed23047c9097614e5a89928a8c8d70cb16a9992717a52c4686592a1332364b92623e4293f0d722c14a2ac5ea32698c512124e4e8a1152799551ee2ae2dc9c93f2ea31425a5d8d30a4976252a29751294fc4b9f616ead96b4bc9388fa661ec1f65d88f20c2748b24609796e7da3612f29647cfb2f447cb302714e1a61fc8c96e618c709d28e47c679de23628a7d8d713a28a9c92a08c97622cf3052ac62d4328ad0ea254428b713630c9f94e3147793b25a33c4e86298e23e548d348429c23e798653225842c9491664c43687511e25c4f8832862d43497616b5249b17a1769594b24e31c4593b18634c5b8cf1473bcbf0a78a392b1253ccbf0bf29e4785fa36276584448ad14a29c95a865d85689515233ca597318a2d4a189926c428a117a4cc4b44088d0ee59c4294919e2544c86d17a2a43f9211424ccd308f48c2fc2fd251365b85389b0992fc26c8f31c48423cbf12a2144b87f14227c4c8a717a314a18b52821e625c3d88918a2f43f89514221454aaa48c9d85f98e52c998b747c779ee8b8a58a485ac51cf71ae34ca2a92b28a391218e9782b54716a4e45d0c7186224a10bb0893dd7d0bf15d25a5d9652945149509691230a2e24a4094d04da2e4e8932b22969a88b91f2b2574558cb1ae4d463a465e49e92227a2fc9492d0b627c978b516624c5b84cd192ea5744652d2aa4f4928538ee2fc598c53bc1e6978a72ec3ecbd0b72842f4c711934c6584999e3dca3))))))
(br 107
(br 72
(br 99
(k 8 28 0x4c53f29253c8f93b25e224bb0bb43c2b88516318447d1714e14e3ec671175d445d2d05d95a458184a33bc44c2ed2f1568385489b28e4ec438c31162ec4b48924c29c898db2643a899925136644448712aa52c439072ea534a288512619697897a7247c549350cb4b426d172627684981b9f61844c8c30ea1fd030a722e14e498c313611a7d88b0fe2b4a10570a92642a88d0fe1ec4d855a0e0fe568bb11322c528750ab132308568bb3b424ca73dc0db2265e49b931184a290f25a5292522e20c458ab27a1d44f92714626cbf)
(k 9 35 0x2995a20c47a66444839130da1a4428571061ec8f8a150c989da1d44f8ab1461f60bb2b487945272769351061dc4f91a2724c4a50ad1e63f85d85d9f63b4a90bb1391965ac5188944c509492065049a8f329e41c8889f26e1fc8b0bb13341d2d0438a90ee32c1b85326a5d87b0bb47c3a889a061763f83f9e627d2509510f2a4254ed14625c4f87f14247c2ad1133c2222564bc889394d4519764c48984ea4a28457c888a523424c7f1842761443a92f20e14a4a93d19e2acb38971847989f02ac9d4d43a889a8633d251462568797e0ab4445f9363bc44427d030ab36d2703084a94a54c518a91361dca499525a25a888a0a0614626d251f61525587dac65d8998a60fe7989f48c44c818db1f643c4289b0bf26a294930bf33c5183f9524cc7692326415c7689d25a19c999752960cc9783f9521764784e8e618c2a44e95a1763d89791347c7792706313a49ca58890f62b49b0bf33c4c8a113e3cc55a2e0d21f68888f0bb1fc4b9571521768785d9462844289323e27c6d8f724e3bc798cf29c22211e21c2ba261d4a486910a15a4988925a41c4189914225d43083a261dca510f4d47989293540c44c5689d2921043a87749c2ec9b13325a7788993e09e4444e9561764451708733c4b44d4cf2fc45ca70939da2744f877a2614ea194911124c23d4725a21e678bf1962147987706340c4d8bb28cc3))
(br 84
(br 152
(k 8 23 0x4a50f1f649c43cc529a2743ec952ba12943ca6a6655cba84ba5e5040ae4ec598631b6458878fb2964fc2ed4118e55c9306596b14d3304987a4ea26119256459333cc0bb44c638a653c979272ae7b82054d05754329a8792b24e51c7991655d210fb1ee2ed2309992325e2ec672ea10c45891a422747b8db13e28a7994e0f32265045347c4ac79862a260ab314bb09527447d2945c2765d91713f47c4e8b08cb484a29570db3ec538cf13653c714c54941352d)
(br 162
(k 9 33 0x4692a2349188901f3eca52ec999270870432949b09b1cc31c7f0c723c4b87d93e0a541cab14e24c03e2e8a112e49c9289f1324cc948ab14e2344289f9031266280a3bc40cf304325a2ac498a71321762799605a19690a1e0864b45589324e25c2ec870fe43ccf0730fb2ec8796e05d16e8390f0fe40c388621294fc5b98725629cba92d36c0774fc05092a7e1fced0ed294b288912617694a2614e4cc8b9290a50f4e28108e2224c689946409a768950e65848c85314e264228879132ca6343f90318e5c46d27a1e60e265889890a0e11e8b849a5a0a68c96108a2186294a18a3693d0fb2545d0952842848d0640ba9689711a29c7984f1b62548987f21e5981553152122e2cc8c8812c21362cc870713b45093d1741fc951652ac4c8890a105a4682e89518c2647710a0ba2ec4688908a1e64087696616c0510f36c1dc2f94a14732c4488512a45c938bc93d232968a52dc1f68794e4589e9250a08ba0a636893121294431421170dc950fb5d424c10c5b30a4f4938830fe284ed0711141c43114e27a5550f01eb028c845d2118a14e8c8fb26642844d712344110f2262dc978879664ac938cf14e18e33d170410baa085d8ee2146589e84114e175190c38821022e98a2323157512d18a55d0312325418a4a94125248c6d937099465350bb22e25a768a718a32c508992062322948149467)
(k 9 28 0x226464ad92b20e45ca69651362267d84595633c285251ee15d242254932ec464574bb4b4594ab92d03f36d2736cab9252ea4b45ed2120e45c2789524e3dc2083f2462845cd611e63ec4ac254c52ad3b0c526629c679de21e2528c89d2265985d8629028189710312f4644bc872261c4508f72d258429c32a42234c718d0ab16e4d4c6ac216e508cb18e6842c289aca22e44cc50a147c4848fa1e226b885090710607a629710da08aae8a7aca6140ea5229e538b288519412a27a5a0c514e33d250c53b4be9611035c40e865065484429751034b5191210850da2781ea6a5542c236aba0dc55541141232968278a10692544985d11448c9489aa32485570fb1942544fd0f29c314348452c6134508bb0872b42e8310ce10e4d83492e1da55a4a2524d48d0908a636c4a88d15a5949b9292462ec41d2525a40c328a73dc416040422cc0ba498812ec6389499625202a1e04ca52584539474ac778f30c541c4a53d1f62ba02aae0aea52878f328e2cc4a94d554252ae93d2566c4cc9433125e4798ab17660483a3e52c93810aea1233ed032820ab41d2d1292268b86d92d1122ac5d94d13a02d2ec872263b451a322525682ed296356d076821c450be418a30ee15d4ec3ba1e5d87f10a10e2ec328890520dc878f315628c4f8970ee8f84a50f23240c8f9260d23b447d1321e7b84a4fb21e9a840c249761fc498b314616c4285ba5a4584bc899f6494938878ee40c49519125484574aaa2e1251151f0522ba204349da628990b31760bb4ed0f2063bc8f87f12641c41cf712d2524c8aea261669a8498b310a2044531ca5)))
(br 99
(br 80
(k 7 22 0xee30883112226428331263bc24c46a2221cb68b69162268b8899f6558899b640c294c312e1312aca30671363bcb30b30b324c7f12310a4fca395324e484618ab1b64cc7d92523e4b4a7890a2e5381fcf70c30ce1fc9c8f72244c88b10223e45d751290341fc1908b0f4ad)
(br 76
(k 7 25 0x13c892ad130ca2143dc611264b4768fb13615a2147d89341c8b8a721e14e6190310e1da59829d1f28c1562cc839171da1fc7b92d5b4a297e0f704a49927038a5a8f88b1da0fe9c83faea3ec4cd170f744c3b5250290bf1c4248614a43dca72944a4750598871a4aa94d0a23bc3f88d2820d4228ad1022523a8898a522442842a8a14a9286d60411a558a30fe0e2528ad14e1d419)
(br 66
(k 5 18 0x1b67b88725e41c9c9210d2559031192266191f22228c53cb8a5a1daa6852aaa2349e8b3)
(br 162
(k 7 31 0xee30c6d85d26643c7688b2e25288322e1c49392325e43c7d9172664a47689f116224a511e1ec41a760898e246487917112528db2fc4d83888728e23c209190fe5d4448c52664f5031660bf21c4a49312e22c1fc89136aa84eca52342068993712649c7793d1361444fa721192ac5911952421c5f8811363689190f232658b8a5a0f445ca7)
(br 54
(k 5 19 0x13eae902464a49393021369683f912174aa8448823149a82d0871a4228ed11a22e53861)
(br 52
(k 7 22 0x7d8a72423b488849a26464b8917694de8448ed5d41ec224551f629d2d12d22c3b42a87b1124084a2fc4986513623c4b88b2624449681f8e206490991574a510e0552943982d09a19c1089708a4e4ab08d124224750a70f4204b3)
(k 9 30 0x558770930891263388b91e1122e8448f60e23f83f916528948e617624c294870f630c5592e0ba47c6294607f0e24b46194a4f83143884d2925349e9124689694e0f41ecb307b17e30c5d88906a2ba2286187a1da59852ada0644f89308929c468a327a174812767691123e2eca09490ce534ca9a506a1140c95d0620bf444bc845a7640c27d1f14d134ba827d31282b284da5a0aa1e8e221e9e844c7f22240cbc92d2ea23c3b93d5b42942a92525a2e82691a2621c83bd3d0552520e236d1f29eb699d2ca2beaa818c490e222d5d02494a0c49e88223e3b853ca532a9688c92325a658aa89a1410c4251024487684652d22483913129104224ef1ee26c4948d6041de8c90f25a5395a08b13e4a496912112628b308d28c2b87f14e4c4408450321042683d14411a2ac5d8c32244392122220c258211261169888100a0641284493e29c518a492d1042acb308a17459021d5d0fe694b684926a594449712940688d14629c2e2c8a5a0929c84491f1ee5e49094d1862cc988210e2ba81901ec5513e294ca9752ca3892d2b425a528ba1212047b9272324e4b28594812ec539c926a5340485d2ea4b44984918a1e85683d4f42b441038ada2ec3b8b318612c2b85d0ce20c4988d10e4b41c8a314e0f4c084a0772b4590a23285585d5312064a4a491f2ca4f4aa898aba56820b021445d4c304d95a40850c712fc4c4c0a5a20643ca30710644c44b89b094204a707a3a844816c559190f63dc890a0933186129261ee51892a062e24683887705424d1112e082218468712221dcb09796f424c448aa0124582a91e5284d15d6540ce5281a32a3280a95509a4649085532a444988c311a4f5751332cc5383d0a31862ec57ca722e0c6598bab2a2340c96d27a174499021d461)))))))
(br 93
(br 56
(k 9 40 0xad0b7286464a888b0123ed311174b4659112061862b47d8cb11640c8f9410594d4319115b44c4f70fe18698a1e8c9da4bc44d5d28e024ca873c98a1ea888995604a9987ba4623290897a82232839551074b444c7f08b2624cc61a6a0ad4c4b713147c8886449d40c7d92607b20c2b4ab0da114aa8630fe1684f0f71191da4a49a9110c607722d6d43c4cd1f10f484818811863ec970968250ea2a91222e1021343092129e47d0f266286458630775cc6591125a40c2796604e86e23c598ab12e1844586d2a212d312343dc9b02aada438126898bf22e9888919640c888b731410f04a7692d20e1dc819691b122c3b5211864948f9170db20645c7b13f654998092742746d96e2d24d87f09e21c248d20908cf24c2585725a26c8b8094c4168630d23144098d11e234de8321361432b49311223c9a8691740da2ac4ea6245c8f98d2d2226a09071172a2968caa4240c1a51125416536a21d5d2b49692911120e40d510d220c2b48d06926c254c531a2248c88213348c8182625592a40c2e9471da898fb1864948b89093643c43c971021548ca8a0c208440d2d2d20948c9a515d25a2249482945c5549695d2ae21cfb11743c5543fa6612124a309133dc40d5112d242618a08aa92644496925266464909da09a444575211f645c449512b44ec2d84b10643c408b71364a43d8969121fc558872662a82424387f184190888c64bc7b91323e134349c924224a6d876902254490630a189521c259231862dc1dcab0b629e3d88911a30830c4d154408899660ce3fa8a1862ae4189327448425299947276b19ab117514185030db252c38291631142dd2d0fe20e4a42fced1b6a88af91330c2750f12513b43cf716325e274fb634a5)
(k 9 24 0x13f1312744c54d2aa4945188b96e1174c44395511e2cc1c87f48436ca705393a7b89f8ed13d0c61fc518650da8c955282b68464318b7166524658a723e9888d544234970bf1ee40c6593610e44c5f8a722e464909550ea0d22798a21e5f87b11a4e8691ee4bc3187f26648c5b8a709e28c90a6a03d232234cca62624ce91734a634c086d06445c5d0b707a22e6287f31a4a84d4b3136136628a7232495450694446442a931081a766289b0ed46421c8b14e30c7d890a1e1190f461a6a242544959330d24d46450f262318555212ba0c4b69352a25951119145c444950525287b8db2261332b4438bf2ae534308a71168c85d05518c2dc950954e455c8d0ad10e16c5389b29a3f8a30898f7604410a7226a28998c31160149c8a74d444c298fb09b45c24c659163dc464a309b40c5b4971192da4e98a1b613a618fb22e5545389509d4d424cbf16e2ba2092f28a13a628539463dd0f0bf07b0bf1dc978c228c879a50773ec554f711944c226a09b620e3ed7913f30c45c184fb0c64646d90e12f45ca71352744088c8db0ba4b48b29489))
(br 81
(k 9 29 0x24c3b843cc318c8f8989962142fc9514e2ac678b31de22624ca896e26c2b49891a0b710e408c32da4ec7b94919e23c9482d2749690224c4c4ed25e2ac938b723e48c6d8a70813bc928770a52143bccf29232c30d2d4642626188997e7987b83fa2652449885196628618879122265b82d156524969f609b4c41268c86d2b4538ab1661dc4689896e1e64a844c9d12a9084e8a521443cfb06d2429292919e3141692d292ca81860dd1316e26ca4889204b693514e33c1252918a14a4cd1925ac0812899b02504938772920ce9c89caea302ca8851133dc4a862a9a1863b47da6a4f430d2d14e2085f91f282584bc88708a14c2c94929a08b294c322632c5693d32a4b42251924217e928191668184e86717b2a63bc3a93b1164ac6d92310f1de29c62986186658ce95616e8f87703391a568619e60c6678878a71965989b4c44c4b092b4941029888b5d443c8f8ef0c20b49b8cf2ea26c79a421567b8208c540c4852d2842fc1843283125a17c6d8491de21c458fb1062543189b10a528cb1422cc538cf2064c82849691918511)
(br 78
(k 9 30 0x585252fcad93d11f284289510a14a43094906121c4281dc2ccbf14217e55a2629ca484985fa264385b8bf41c6903fa7a4486190f1424b890a660694940d240a2681849d7b2ae4cd2d0c30c32263bc0ed22d130f341d834fc598fb13f52c9182cccf18a8184b9030344845e52510a4ec469370ce524048fb04a4a43a9235048b92d0b71ec1a53314ec0843cbf26477a4e5f88911a20ca89816549f88711e13d4cc484ed0ce242a094f24a24a3b8852dc4d83f93e03f4ccab11316e458f31253ec4b9030959425692d14e4d4db11912d20645c8c8d20c853d2d26a4a8959290da50412955c47a1e6d90329241c8b88725a29c8f81909f1da2068f894a1e51c6d91322e5944a55d1192b44d48914126a558bd9030e29697e26a26a5398a0692fc955b44ec5689325e21c3d8629e64cc50818aaba0e49c12d8d2f64cc5692f1de33c5095648c878db3dc2525f8b715624a7788c9e63ec9686185fa4a818204bf0ed30d0710345c594225292263dd0f04d902438928b2a063cc538fb10e22c558611364a4448932da5448c98a0711025f9291f62ac5b87b0fe22c5388702220614859a3223444a6a528099a266da3eaf94d17e2766188513b24c2fc6d8ea26c7988798a13b44c428c522c106899f616e0a649414d1f1665b45293b25630c42a2612143cdb25e0f350447d0f24e4b4bf1c430c4982523e20c5988d26a3bca78f32560e66d88b0213145392f0409863ec9592f0ea4ec8b88b23e29c62a1e26ca10a50a52fc971170c79868793333c226628ab3dd31)
(k 7 24 0x32d0f4a432c87a0e3bc938f712740c1dc34a3e0fe9994126a4a48799513e22c4d8752fc3fa42234264999452cc428294f7204184950db1212b4a10ab29c7d827cbf2068884c99e08b20e4dc21925294a38949662ac7d8a71e633c8198625e2ac6586113610f294c314e4f47b86d11a1d442853b0214a07e8190208130c948952fc30d190ab26a4498a21e1b6528fb11a08d0924f4978a743cad1361265992510f47c7789f1563cd31)))))))
(br 97
(br 137
(k 9 27 0x1654a49c92514209f315030ed22c2085d09e0ce08f106284852dc559a60fb43d3d06996e8880f65b9a62ac59a662f416e7d92609d27cf310f2441162be34c9f23c5e8ab2861125288315a1f65b84f9a261c8d9761363cc698ee18a286568a10812744c8ab126294494ed0911251229f8939da4f847a660bb4650f0479a6948ad9471061dc2397523619ca18ed2d45ba0e0bd16e13d0716a4ec499571f62ae3f89142c2445b90b32c27a4e8ed16e24c5d84f98a10cba93323634c3b90b13632c4c94611e21e4e93d16632c5093925621e5685a8ea2765d87721626c498d1132244db0c513e5549e9470a313a49c891032d42183a8fe2064982249d14a4445b95a45c10e8893b42c3b82049d216494f309d2645e84ec890824c4a295f16e45c938d34a436c819a209d0ae9d8768ad40c879571263cc3b8bd1c45949e8ed28a5548d90b25234d0705a9326586593d2d221ca092728a41cab90f20646c46c931124e4929225f855855a1648c494fb1121b68c890aea0811b6494b991916e9f8a32ae9889192652c36d390834cc574a293d2329b841cbb1b64f8a3a4e14a4cd0f1190b691260c438930ea459570fe3ec5ea5205f16f5cc890fe41c2849b0ee2f44898f1065fc889a640cc710f0c71264ac4f89c94d2d68784994694883b1e49c2dc2146724e27c63aae29a3f856a7e2445a82753b25655c4d92524e16c4295528a2442787f18e99898aea09d294518bf34c2cc558a512616e879270fe55c224529466282754724a55cae8911262d463927272888770b51224644493113a1fc498a313d4448b8a3a4627e958aba6685826d3125649c9c9110c54cc948a32f4ef)
(br 109
(k 9 26 0x12626429cbf0fe5549c88c95a0fe768a11224f4638949230b194e5691b31a2629b85fa4e2623f86893114a46c3b4ad17e49d47163252485710ad0ef4c51905295a5b819cb3a8e49c77a8a09908f25c508914fc8308cac64fca285a88949c398a49a695a160ef4acaf93111e4445b92916a2164989715f3b425a8892924e639253ec10e1432fc8b05328c998b310634c3985f84725c3f88f16e85824e8594e2dd232764948d93a1322249f09098e5fc6587f13a46c9f89ba224649292740c4f4ab94705087f25ca39260bf4a4a50b321c4f48b1222243a898825d0b2224ec4a5570be2164385329646c318ef4acb5097095ace4c91124e4f5190b503092e599270fe99825cb517e32c889030b64f459a6e2564c438842c9d2fc3a93320649c8c95a26e1424e95111249c4c47f23632ca31390a50852743f94516a264988a14a48893e26e32c7d8348892aa5143f92e3bc8c8a309d444b70e259881135284bc89baaa51c9995f10a48c459212720b52cd190b32dc3f88f12229a4e43f8b72c24dcfb07f1f69393d12b28ced0ed1f61f64492731d0f10f11e50cbb)
(br 95
(br 119
(k 7 18 0x13b0b541d4333a24e989792aa1fc8ba764ea565acc099d316294b38bd2aa1ec5a94543c4fc968a1a962329888894343c4489688e2225e8888fe45c4b451a428584845aa1627c9c87319e5989d895a62104929210fe45c349432164e4568bd2aa5152904ec93902106458891464e9170fe4e4aa9450ea1dc5e98a0d222c9d85b13e2aa4c8c509d5249e87709f24c5e87f11128cd3)
(k 9 25 0x12b11112e408890f6102658a31a205a4c8939222864c5450b52f42653d04729c4d43f92b46c1464498a22224c9388b22e2f41cc9f2cc27e1294d498a1e51ccb276292ba89896321e4a4268b31164651b0b752cafaaa52c628a531a5c4ac94527a58c958ee146908a4a4e1a649c498a510e26c5b8831562cc5694313746d2d13127e2b4909275841a4388478ab2445692124e5e834d3b15646c5e8ad21e49c5aa2214629c4b8710ee32c32cd1069264a295f13149c4c52d10f0cb50c4711e11143cb308111262812cb50ee21c538710b5174bd33c46d1742c92822d432ce42c28667a364fc14eac9a61a65e88d90f0e22dc4f8595542ac4f8b549c49c9d98a23c51ca515a838498b19712daad849a561d425cb31564e422ca30d22f42b448856a1e4853d18345c5b44f45190213e388d11322f44ac8798b2c6488b505516a34c5198b12e1dc4384127e4e4488894d4cf0c512533c7f04b98a4943f8ab1792945a89127aa289582d49ba8a8c8598b51569a869a5a256a48751352444b5552be24e9089392d46c8ba162424ac58d250892b45a85a90f28a8384489f314495352aa3449c893a5a4f4ed40c3144648193d2748389d9a60cec184e8861061dc43a8e45c28c5992e20eac86989d29c29c698c551432c818fe06927462a6221e4882066293a122518d12622645e88f166678515190fe5645190322e5a83f89707f4c45189ba521a64a44b8ab14e51c48a6a25645ca1a4222e4ad7b0a35bc28c8b8b511221c949472324851b13f58c2f4538a31666782f53728645c5392919640c908a343c25d0742cf3))
(br 81
(k 8 26 0x3144485087992b49c638ad2aa4ec49c8c91e8584f0f351c31d2328629411248c88a5a52c9c95f2a258c4e8c526a4a44b9672564948d9f61f63cc5f06332c4dc24e6391e8189393e12e11eb392b151065a62859292225392112b464a987d92125632d031212b20f83ec9d21c1127d88f27c2644e89587b2841593b0fe678b392114a4644385399e2251b03ed9d21646c3d2b248c4991125249ca3b0e5c43eced29ca989892e4644f8a558c1f62948909e54c8187f24e6289e8cb18a4587d93119e638479292424d4539e68784ad1124627c13a85a7a2628794124e21e9a8aa895a5a1dc4f94110f4d4d10a121e9c853aa20fe4b49595b1362b2b8a661313452909d494136604a121e445211232565b47d95113e4e49292721e5a81564f511244ad0859a22b44c4a70828c84994a04119c3b98a14242c8c93226a46487912778448878ef10f604a10d329419cd11362ecb7)
(br 144
(k 8 26 0x9f0148ed2d49493d04a41c2792e1045b8ef13634c3bc42c998ed40c7994a14a558438cf28e5c4aa93927a4a48598e16a3689f8a525a538564b51563a8bd10309496a174970ee56d0b20e2accf0514cf42c8507531441d7505a99e768838839964f4929310ee398878b545c27e6794e20e5b8879de4b43bc8184590b41c5288ba622165398e12b2d4f302f4971de3a86914a3b441c9292b2d412e3cc21a1627cba9171da9887b10441c4accf14a8d845ca711e25c3091b2764c441cc70c540c3153724e2dc458ed04b8ba4fcbc91b22e494988a710256c639371033cccf13e252779a650841c289311e64f447902094208870c21b43a8cf17a5d85a82690214e9895a20e43c9e87f23211c479272b226c418509071545b8bb15a27c9d)
(k 9 27 0xc70bd15a5d86110722267a5a2c69c847a464c42f849a1e216398859120f43088792e5a4929351da50843ca13142b48110a21e42cb70ad3bc2b5190bd18e2dc968cf24a48c799271de2b4b30679de26a7d9472aa51416a6789b9de878f31962aa818a8876ac695895a7218e24c858b70b53b458d2b12b274464411a6948938fb28a9284e90f31425242d6d24e40c2ac888a112717653a6a24e9c8839271de9289a89110a5d4c709922220e24d8312549c4490b65427e27e31a22544af8558a73bc4c888a564a4ab863a4e32d2d0c516d23ca18c70d28c89c911256494428271253b458cbb23210f2445d91929c2146913f2ac9a8822063b46796632a42c7f0239f65b862887942264538bb272244245255153d081a1e1a6778c71024ecc797d122445170570974eca39512de23c222b892533c6587f13916626c3f93740c49cef0ed0c21fc4988892742cc71272062ec3489b2561fca1a32232538948c545c5b87d85b14e23d0f13f0bb0e649c69a0e0d33b48599e2227793530e1de558659251364dc63a0632a879390878aa94841d0b20654ca894b31e4dc4f8ef24e43cba9396f4252c094318a8c89396f0a743c778bb28e1a6949070811122645a8414656d077a4e2eca38a3a52604929190cf40c698889962dc40c5d8cf24e43d071a463c49cef45d630b717a26a2563396a29c628449325042d5190892ec778a09221273ed2514740c9c8879871de8b8224bb4b44644652d25255cba93924a6385b89e97a142838629762acd3515670538690ba1d49127203a9226990321e5089716e31c4e4b30711114b4bd09593a2f4bb12b22218d4ac479110fe51c5d867ac28796a24e1da8898a0d329c2a8ab16631ca28b5082124768bd0e28cab212b22c568ab03e0fc3984f12e2dc58d0f065a0e2ad3f22e1fc69883a4e2ec53a36438a5))))))
(br 137
(br 57
(br 123
(k 9 28 0xa189917a32c698b731e54ce48d108a1ded08751455945153d10e5644f4a192214295847c6155448c8b1670ef4ed1b12b157294a92ed3b3a232cc59bd32a1a4a7aba19627d6310f4f4295390932f42726393d21e918568a115245c410c734c31ca18bd1963b54b0185552947696e2ba264a1b0216e2f4528284bd26434c148450a624c658bf104294bb0bb3b422c5d9a2a2a5227a4e4af94f27e604a19451224ec409595341362acb715542caf9170a32749ea660d121e27ca310b31c5f8798d145c2fc5b8852be32c8b055922a085f9da0b7284639a60ab2fc4f9171a23bc508852541fc7794d276284488d32564f48793a0bf0ae57c5589f1c432cb713d47c50c5b9a22726989b14542cbb15721e196998c72a53105589f4c45093d10a1943f91f2365ac294891461469989d0572a45054f31432e6291f0c76242465d89f57c568d1063a3ea18958ad40c276639de15a4d84e93d0fe22c3488915a14a308a30ee18c3b4ab2fc3bc6286293e28c8b9a528634a548ed2be3444e94222e1ecc19551162a46986913a2b45d8a5abe23ec696b2664f426d4529a5b84d94317648cf30568a92042ecb71321847685b9560fe51996928528154a12341d4418c20c25f85b956144284590878d3284690bb17aa98c695a5344285f8ae94a1a49596129a23c5682512a2ac9d0ef1a626c498ab1162f47709d14a266b19852ea25458d45136176aa8aa93e32c184654bb34c2849da4a0bb294428a11a632c99b1a1a6958309e62b442c778d31dc1dc22d535642b46289d23471050a8a4c4999251da17632a7a16e284478c723e43c5e96728218428559095294a30b718e2ec928508d23cc4a9310bb2b422c8b8ee15a5e89288b32c4c53d2a521)
(k 9 37 0xbb4fc9d111294bf61c568a91362f4658931a22d44c88b0bb0489965f8439a61dc34c8f12f1a65ba0e1562725bace10e2dc488d113252c41c629a6858b30bb0b73b4858b32ce4a4699b62365188389d9da2d422c8f0ee1166585fab623241c932ce264518bd1663150f0909da2ce69a060f32ec838b51422f44bcd3166314458a309959c8193e023c4f9425b8cb1361fcab8931226d91b2862f4598a32169984fc14aaa9812ba5945c51109f5649192f27a4c44c5751214a4b736c5e85b97e1129c8a329658c15d870db5b4818cb09f93e4f4768d126658c5e8cb2ce40c5fa1e1533cd430f331436d0b47c5544a96b2e653c4d94b156234b89da58c958851424e4d31a2264568a91652224ec9f1222d45e8772ae17aad83fa3e1768590711e40c99a2e15257ca28a329640c3a8ed26626c3cd0f18a16a6d8cb28642c699f609313650c5f8498c52869795717a59443ccb29645c518b310e2ac154fb14542c42d1f58c1767d9230752166d84dac61f64385d9561b6498479062428385b93e24246498ab61f642cc50fb16342c418ab4cc56c47cdb2165b49e8bd13d112568d112532c3ed3115414a629431362dd3913d24247c7da1e9f858c5540c1d4628989565c45954529a312928b72d648c8c92910b52c4f841a0e1769793913340c5f89c92f0ea40d4f10b45c2dc9c90725e3148b8fb2164486d89318a41c7d87543c671071262dc8c8651122f424cbf19621cc18469b61b61b67da164584ecc50c54bc859a66382dc87a524f431cad1221465f85b93a16e4285b9174cc4a4628ea16e6d86d96a17e27e638fe0c74a427d5b34c2ae628a12725987706288b4f51103d9260b531cab2be2449d8fb0b736c2b49d16327c274274a316a5984bcdb1fc8ba3e16a18a639332322fc6985ba5245cbd0751292b44491929a5144e88301fcc72b448956634628629661666d92b42cef))
(br 77
(k 9 31 0x13e25279976244ad8bf10a284858931da265072722ac3b455a064dca584585f8a928624453cbb17a8b9230a64fc4c862a0e2243145fa7a1dcad9a617e444498a11a22b49d1452622747694b2424e4818ab0ee5a85d8bd3ec29445cbb15a3445a89313a42c7da6620e8d86286991117a40c5592b2b61dc568910fe2748588f1e68ba4e1e6518819672de2849c8bd266264548a323622cad93d13a3ec938ad0ee24c8596609d16a224a28772c622c1f9653ec4789f1462145094b1064fc9b92720e2fcb718713740c27c81a4e6d85d9392624849387517a4f4ac97527e1769795310e204b5844a6634c5588ba2213e818448429421d45d88ba0654c10a2995606d27c838fb2a445c5b90610a1549e8cb16e4398a2664a46292613e24c938948ea4f4409311062445693f36c2f4a28d127a66c9988b22e116839272962669085e9f615517a3a92928a5b42788b0ad1fc6288928445d710ad165085191592f224c628a52da5d4b58bf2965bcb390724e4bc5a9554450b31c17e17a63a161429492723622c6d85093a17a598638aa96a888d33bc18e2c69188b123564a12aa57c284b7146274284911a21564988b9de1465a847a160a134c438950ba3b44e88b10242c689551463a92b08109131cad0ad1dc21cbb10b2fc2ec989e622e22c918b39563cc22cbb1292d45f84296e2642445d9a20d26297a1594fc3b89fa162b44c8ed2d62ac0feafa6653c1dd2b0ab52c5fd1b0459762fe5aa4228a9284891a1229c8a332c2826394324e2b48d9372664ac2453910e16aa6845d832ec27d5919628c9e89340cf7)
(br 67
(br 146
(k 9 25 0x17632ca19191de28c698de9521de5589d1112fc284c516611b19cb702ca444ab84ea3922c28274bb40c1a4db0694a41524889d0aa7685689d23e3dce886918a284810a1071222568ab1a62a44f455252314244ed1b62dc4105d9222d45488f97e2cc628b71b62369495d674268698ed2760d2a183b4ad51c3142dc8b2ec204570b728e5f81553f13a3bcdb14315729a1f634c6917e28d472ca36d290a18c5146a38813cc106349611ee2e8658bb1a61022e8fb11a274be8469da5a49106d8bf7246898d0ea34c9d8bc902314154250ba2645496525220e768cb504174698a39461965b85b8ee1768f89f9f60ba7985ba422ca6d85f8fb46c2fd030f7196176818caa0e1968f8db17e7688217e3b447cbb18a1a5116040232fd1f1da22c5483f93e2ca9498d16607a2685f93a17e7982da0e3bc224419ee0e2224c516507a5b88f96a0c53bc3287120634d111611124ec1855d32a344488aa16a2cc19cd31da22c41891284134af87d96e49c779191dca504094a51c768b312227c3dc990b51a44a4a91474f42a44f871156628ef16e13e2442c8b707f12255c958cb0fb2ac9d8ce1f64087b96a156244570f740c3b4db1322cca10a518a5f4598bf16e54c6db3a16a16e5d93d1dd45)
(br 136
(k 7 18 0x15d2b2554568458ed294c087691f24418e9f88b1a640c779f62824f52b15523e27a63ada24232d1b0a793a348658fb09d18ca1155155504b50d32825f4ba96d25e4acb78ef45c4f42828fa7e34c819075942fd2715d1b518a5085ba7a02f47cef4e43b519)
(br 140
(k 6 15 0x2522ec2524796a28c23d59059344458a2a8627428c5145911e9e88790b1765985491732a6285d89592640c44929294b3584d33025d4948a329646cab8b709f32c9792722e41ced)
(k 9 27 0x11b1462dc488ef2b2584a2862a4e644978978f74f42dcb51b634407f284c71322aa448a31431b63bc910ef46cb28499ee3149386896e07f1eeaa85524e165224c52951f0349762b430aa6937276176bcb020d23a850d810b42dc7b8ef1466245f9072be8788d8ef1eeaa89f0d317e32c5689f2822aa2092f27a7688594317e154f30aeb02de834c7691b1a4a18bd6841a4798ab8c7604db0cb1422fc5e95716a3b48b9712822654743ccb3b4a0943156314c28548c50a92d51b11b2fc8b8b32163ec77842c9331c43d371a613e3bc43cbf36d6d0270da24c3445516a9c8a385b53d36c5a834a9a2f52705d9521762a86107a1b45e8aa96a3445b88509a2e82ec6118e28c3183085994241c478ce34c458309261762d89f15a20c0feb288d1245484c87a2ba3289d0c71546340db225552d44d1071664294a1a6314528db2ae32c4988b9da3cc5d88ba0e2fc87852869a8e6149e8ef1b624c5f98e1a67b8388a11841b4428a10252cc990991de3dcd1069a725342a5071e62ec5f91614209f2845d2d5454a44a4284f72be3bc5289324e42c878f31b61a62444e97e21e599034ac408ae8268ae9da214691295549f8768ea152628ac8a90a43b57904209a24858494979604510ed2ba0b4710c0aba8d83493a1422cc7989f13a2fc4a8ad0ea0bb2a4c507518a134aa9815d4289160a15357d08d1421a45904e8d24087688116a604116388b532a274e085129a16a8209216e4294a03d0ea2f45f8bb654a098537a5e4628f30b21c46111710a164418cb2c22547698111a2f44f89c96121641c9588328427c418ab0da22c5d96a1023484784998ac284a4bb18a61443ced2a445cbc90b2cc42c3bc931ee43c7985592a27c0c24090f12662b3aa287684589510f2a54518a2b45189d2829e85a83f8751a65084ea3e214614658c5116252c88ad216638ae8d322eb08a29da09d22d3d15521))))
(br 82
(br 118
(k 7 21 0xa12061065f93b2ae24c8f90f2dc5f96509f57c318ab25622c498a120634c568910ab2ec2fd3b36c1a65fa1641c13e4ac9892934c216518bb1561a48189f2fc5b85b90a2842525f9267b86989f16e8c8495171414dc8c8a112642c9388b1462148f8b512241d11)
(br 146
(k 7 21 0x16e46c19c639b62ac9c9550ab18e5fa3e15223e7791718e2acb18639429484495a22c31c508ab20669894a561462749111b3cc3cc4ea0e1a62845b92b23e40c5f83388b07a28c5598e3ccc50a32dc8922e2ac9085715a2fc5985f93e2744887b11f22e7988889d41c3ec830b734c2744510322cbb08d2861766389f0bb2d42ec6915f18c938639de17e27c4ecc7176698698bb51c276a189f3cc2566987728447c20cbb2dcf7)
(k 9 30 0x2ec5f8b28bf0bb11e4ec9f8912249b92736c28e5d9e61664ecef0bb22cba84c9a6276284908ef256256ab92909358c798911128585fa0618e2865f849a6227c429330812d440c42a422424e4a109325622cd10d32dcf713930a24c839211022842092b17e31c8c8458b7184389313141ee698c712627c5a85aa162cc34c5949c9767d97120e13b34c858930c716e5d8a108b314174a32562b459a522722d4f303ed291160bcb71662ec858ad2561dc24d3136c53c6292b15a47c3b8b53bc184498910ee33a2453114627669845145204bf1170772cc5b89498e1e66d8819a6206458818c69084a4c727e34ca391b2662cc24cef2061dc8f932aa8a08699763ec8f8a392618c85a222742a42056508a2642fc488599a2104610621391fc409a111e50847b1a2b42ec8b0a140c102b29061a2585410d31f623e6384f88b2ec18565126448594bf1c42347b98d2c22dc4e4d312622c388ef1522cc31c5f8b72ecb490b20e3482253930a3bc5f9792d204aa095f20e3cc548713141429c9a12f20934c56551417e1c891272095591391b6449071a4a296121651caf93b0916341a9911735fc519952d2624b8941092204ce9795543449d04f8fe0c217e6884a3142ecb71062d424c7799d2624ec691312a46985a8db2840671047f1a627c24c688e21129d963146638568308712fc9911e22d290db1e64e42d4bb1162642ec9c8c21e6858da9391524989c95f5044c4858b71de4bd9b31a312448858c623eaa9030f7514a38ee0d22064583110f28422d172725042345493e0fe998509062b52112113a594185394455d)))
(k 9 27 0x34d232aa534a991b28e13e95869a2e4bc478b1a862d48785d97e11a7988b8ab25e43c8fa6615647c5f9de1234f42f54549c16c658832f65f4b59031423ec8b87b9a21765689194731c51cbf24e23e7787b94734d2507b8690e49d09f2862fc938ef1521a48109f24e3bc699b61ee2ca6388917e18c9791b266534932160fe0ea1563f9ee18e1fcdb2aa2165f85a8558bb16a3fa4a34e34431d4d0f727c5e87b9e62aa5f893a4ace81e63faca8b8638658ea7d85589522c3ec2ecf715616a5f92b1e636c610a10ca6985d8d310f2fc9d0bf16a184408bd10b1d42ecad0a11523491e1ee2c6bc9552562ba4e9de1764cca282fc7b8ee2ac7f06daba5685093a1563cd0b10b5545152b6842ba5d85d8569563ecc71412fc688ef13a9e84991f24e174328db2e61764789517e1f6569170ab3cc5d4458bf27c2ecd30bf27a2844f93a18e47c3ec9f17e3bd0f10b1b618e568d109f3bd331571de49c698c721e4e44293319618427cb528a25450854aaa16a5589d94d2b4f760c16a5d8699252fd1b4c408f494ab10b2ec5485d93134c7d8db24e43ced09f0bf36c8185da2e18e928630ab3bc4f5072b628645d3324e13d2fc518a134c15a638bd1de2fd0b09f3b511)))))
(br 147
(br 77
(k 8 22 0x6290b20eb1903222206a188198a45c48c8391713e7d84849f23c40c7f31c3ec671633bc2f46db1a18a45c859ee46c1226993114654ca191b21636cbf0ad2cd1713e5649095f27a344568a316a2ccb58fb1de36c18a7b8b342c8c9034ac29c4f88893a5b8ac88b91b10b4c52b2fa204928ed15624a6292924225a8888f11731c2f49f12b2cc8c8b733c3dc628c726e4f42fcef1f62ccac8b714636c909114e413e0ea7b91628ca889d102224948152459a62245998a152998519a21a6928599562647d86794e2945a8949b62b4f3)
(br 67
(k 9 30 0x27c48a3e4fc4587f14242cc719e4ac8389294e16a7795311f50c2d5bd0ca96736c678b50c622cbf1112f43ccc50a916a5448890f0ce2b44f9660d22cc7d96e2863eca88f71e62ac2ca9f98a31c2cca917a51c5b9a60914b49e8fb091594558408b32722b47b8b51a62ac8fa4a2dc2e94726a36c210c70d33ecde8b721e3cc5991e216444a309a17e17e36d1f0972cc778f720e20e5e89ea8631427c3b4c71de41c3b8bd18a7d85988598a2145e85ea5a2dc6d94e1391ee818ed18a2dd411391da28e8591e272244558d1102274a48c70ea3bc5f88f28250c599512d420629e87a6a29e83a4211636ca685497a1e6538b51da8c87687694229d11564534839372825a4ce9852e65945953d4a41e60fb43cdb0a134c688f71de1e68394123623e21e7da7217e2cc9ca0615622c2d9071de28c698c72453528617e2dc6d90318e2cd25165464272638d30ce2b45b8b34b4216699072064e487a2211e2dc852942fc798bd1a231c9c8678a743c4b5071512525a8fb0a716a5650b0672948888890b11e2a48791f2322ac3d8a31e65347d8a12744a4969ee29a628284b317e43c6785fa062523625096a18a2fc5950f2223dd3911f4fc2fd0705b1292d4d10a11f66d4a696722241c778631464f47b8cf1a6488818cf1de2cc6290f31d350a725242c7ba2e18e34c6d91b1ee33c538b50539b62fc67a3e17e31d0306994a31511129284ed5b42561de5f92920e2fe4f9a63cc3ccb51034e44ac8197f1e63445a9562166389c9472b2344a893d0a65cc3f90316a42c798ef1567d88589499e40cbf8c71de5988596e1a64a45a8bf2063bca38b718e8c85b8b32326d833c8b1f63bc638db2ae0c52cc858ce2a28188f43d45)
(k 9 26 0x4f92b23e274db20e4e4928558a115241c778d122e7b88596e2567d86d90b43c1b65a9453cc2fcc50a10a720e7b8bf14644496851a164a445c8d92d2061468589951c45c83903242b187b9e66986d88116e2fc1dcf703d25434d070b717e2cc4f90f1ec2fc970a140c28c5aa72234284538bf15225c0f49f1ee41c778fe1c43148d91214288a6a08b1466288908921e9c90b31c4b40f47f2b447c628db26246c8b88511628436cb52322a442cb709f23c4a48b9f641c2fd0f0388519024f93931c4acab0fb1b63dc5195a768918478a31165f94714a3b49995625c4794f1a61ec5e8a52d222d0b16745c2fcef0a550c59c5e91f44411e7b96a14623e8585713e18c9992310a23ca710b156444db0db0a70fe2d4528ab0ea36c7b91b2fc4793913e17a77a620a342c838770aa2944f89726623c9194d0bf36d0f0f71070be678a314a29c27cdb2842d4688a315645c2989d14a29c6d9253cc33c3bc9896a5485a8ab3ec40c8585f9b6534688f32b419e8590728e3ec8785a8ba2165f89b8fb13e43ca098529e50c569b614e4491712d40c43d3908590a40c8892522e11e838d13b425c10cfb0a340c8393321e4fd1f31c91)))
(br 162
(br 57
(k 9 29 0x1ee5da46504558bf26a2cc6995118a2dc9692910e494909070c52ac8b3cc9d92341c4f890a9e0c2979830c71252fced21e3ec41c96aca26443cd11355442ecb510713620e5f8d313220e508891a294863a661a62c2244bb17e494a71231ee988998bb18e3dc969211a626c929b62461426996e1f65994a2562ce32c948594a543c7d8d30ab4ac26cc54c45e93b096a56438918c510a2a49093312f29c4c897142276638b512232ca7a0e2cc2525296e85814a5d9e62166389f2562765f84ca5221e3cd311664f4448c50b26351909b0908d310b4c4f71421768392921e2144794a2626885293220e5483dca540c4bcfb0ab1f64c4b512f4cc2540c29690b1f650c4794a234449291a240c4c8852662d4f31031f6254b30bb2f434c2f4f71765ba2e08108417e98845a1e4d44490320e4899e1072fc5e93b16626c5b8c716a4cc7d8db0b31b6242638cf256858a79251174ad710db0b745c9f08594a2f5191174e4ef)
(br 52
(k 9 26 0x7ba1e6847d8ab1662dc678ef17e4ac4c84d31a2246292d252494909072322462068c8a125229c5b8638bb2b2484d08a381098a8c8118832dc48a0e20e314ef0ef4c412a838a73ec4a47689796e2547b87720e314484f32061ee12e458450e23ec5b97618e2fcef0bb29d0f0ef17e254928c52325994a0b386398a29c7694a5f8988d325a978978bf2dc2553309794a9482ec4d1da9085d8989a648c46862a06206a188196a26429e98942262958bd0a197e9d848a927b8908f315b254b312d0a555c5494917a3149d9de1223145e89914e2d45591929640c5992133d170878a948c558bf25a464628b71321149b8b3252494909034f42565088b9ee9892b2064ec2d5190639326d8951354bc21e508c24842ca989da528508bd2422649d959554448050b2276c6850a922145e86114a246558531261dc45cf317e2d44f52b29a18e769494c49d95931a2249100949127a134308c712b3b45994d0c72842459d4c4549592762b2c68991125252d13b1190f4388fb2922842c9551224f462852a56b486392d302164295692322ca3624da621049098527a525292e285887)
(br 47
(k 8 23 0x5a8811324d89121e2ac43ca70ab4ec6893d25614a34c40c9b18a20e498224f318a4f84d94e1322d47b12536c458ab2fc29434cbf464a51a62442c9312662643688d11e2844588515685821ca527643cfb0a50a52fcb30c52a424c1dcc528e4f46d91921643c5484996a344ef0a7156314cf04f9a62a4368770fe21c5a9392ae51c8c8591265b89187da1e45c45cbf06da0692898aea21eb38ef0911f68389dab21b640d211171034947d87f28e5246790e13641851ca54644c53d31c2164ac598bf1f643c5aa62658488b3843c892861c4494c541c43c308772825f887a720b694838ab212254896a422cc40c02a9092d0aa244f71663ec810fb4c46d94a25a126878872062f2908cf27a5249d92a0439f69687712d22c5993b29e14a5389493b224a490342c18a0c24a8b31262243894a8c84d996344bb)
(br 42
(k 8 24 0xc729e3dd2b0d34c434c5f98a50c55cb71664dc0c53dca192d2da5294740c294b09472924c4ad9f617e3ec918b716a7787b9492569984d99e8b86841f85d4943faf2584a52860e2629692b25240285941c4b5510a54d40c716a2cca12764b4429230e20f4a54a49e85d9b6042a0616e1094a4e47792920e1b43085a9e61649ea4216a0c20c6bc96929e614b094a21c55c818cb0da285210a54d49d895aa24f41fd2911a14a4489e8b212e214c52e28580f42eca8aae3b44993b11a2245b57110a40c9c898922528cb2f24f50f04cd314f44292916a4bc7b90320e484439171a25e84b48124a1042e8db16a0f43f8932663446792927a1443688511216519)
(br 37
(k 9 27 0x21e3dc698b326e3ec77a462dc5f92d24a4842f5191322248388718a1192ec4b52125e21448ca398e5549992b2724c43cc53a1e156778b70bb2cc55c969b628443cfb0db3b451c979413065c441d3b1de55d25176838bf0c224c9a88918a4e46893f08348c508fb21e594a887990751c3dc83a661a695862a3218e59a0652810a638970923cc5d8bf1b621e4485f8e24bc69850a4a484969192942944b9312341de528f325e548bd0238c24c93d4a426c688b51b451c40cb294311e18ec193116e2cc2cd5b2521dc9586292916a25c4188f3cc4290f1f617e4485094e1da1da3892928e29c3087711e56c87ace528ab90327697896a6633c23c40c9b0b21224486d11a21c53877292206689430c72141dcb519e25a5b84d9322f4f70629a648c599de8b85d90f28e5c443843a2e09b294f71064ac43cf327614a6984d97a0f726c8799609b2ed070a518e5984d88721e2343086d0b22242897129a2f4b70bd1312eccf02e84d0e21fc49891155224a529232c368bd2fc4b4638b72ae51c2dd1729a5c42fcbd13133c43c339667786589121e3bc67862a7a19c5f93524226443849a7640cab8489a617651d2d0a52dc4c4db4bd0b)
(br 133
(br 32
(k 6 22 0x10f1851725626c9498d12d554978871555643b53b1594844a5850a50d34c56112b21e9a8308713149e852aa214a8c898a920a5122c49122922c971)
(br 27
(k 8 26 0x17631c5f88d0925445b94a0e41e85d88b8c24882947107e3bc5e9472622685987f2142ac5b8bb1364f4949353dc24c5d94f3020e2ab895072124819511142a4438bb0c2298488851311c48b04d9761c4510594a94c4cf0970714c49e9350a632c2e8909367681c4909312944298a0c25385e8b21221341a859117256309492a25a87988c8670fb1c44b5311b614e318248b31a64a88bb1a528051312444c4932921648105f94a15c538cf06a0e2308511022344a93d0b24c855d291562d4628b72c23bc9a91909a26c89)
(k 9 26 0x4ac4a52918e879312949a92d1a6131294a905a0fe4a85389211716e1fc628ed136528bd0a625633c5b8d310a9988b1c418e41c5494f23229c4b88b1362d49894a5d85093b2342a46d0f7144554638e24643094f02a1ec988771362141894a14a4694910f2841c46716a40818443cc716a5293d2642ba529120fe10e7689314e3145d85492a21e19c464bb184988190f4b88050a725645c4390f2442c8878f71a60ee4199517e31c1dc9b0812865d84c9e61e61e65f84398e3bc71129136564b09f60812ec4186d0a22a426cf328e43c3080507a98859029d4f4c4c09592e2524c681368b90f4c5653826544392226a232428a15a41747999e12d25e4d9651669e8968aa90e4493b03c1da45c36d1911629c1c4fb2aa4a4242639424c44d94a2f41369896a18e368510b218e2d4990a522431c9d90f16e29c6793d26254895897a2e26c7d8ed2765e44398d2464f4838892441221dca513b6549885f93154c26d3d0989221f85fa923ec2049da5e12267a5a117294819570bf4ac4c8a110a2a44ac36d312d44ad2f12b43c5e95b0bf32c2b69888d2ae524a998e29e60d3d1434ec1ec9d92f1e643ca483f196244a393d21c29cfb0a51213cc7d93d1ee4a4488cb07e276aea0e14a2628783f0b220e5d96e1362d49a9211324a44384894e67ac60a520c4892b1665c42450f0a56349495118a19e21c7f3bc23)))
(k 9 31 0x48d7910f5945f92b27a1fc558990fb29cc68ed1124894f09e8db17e489160c4218a7a725d4a88d32824b4929210f34649490310e14343c43cbf18e2dc598a124618a778ab0bb2663dd0310a0b53dd210bb0db3bca71215042ed390b7176978779a6246256879da1ee2fc43cdb10f4849792b1a62ac778ed4c44dc778bf4b427e879f60ed4848c8ef1f64d85a8bb17e31c9888d1422567b8798e250c36cef08534c3bd232424b52912f276224a9863a464fc5987b9b61b65093328e29c5b8ef2523ed250afa4a16c948930f329e31d2110326c5389aa5a2063cc479562864852b0954cc4284f8ab1a22d4449c510a4a49698d12220c47a4628425443897a467d85d9332dc22c6395138a4a4a388f16e8c8ef0bb16e2ac5f93308b22448848a4a29c4c8a110a31cd341ca5098976096a96819392ea48c9593108f16a7985f94e5289ca5e25e99883a522061da5face2465b879879976878978872062f45a8ab1472ecba8f32462cc4b42ed0318e22cba8332927689789e56c25d3b3ec206a38ad8c22d4428a118e13e7690f2522f49da4213667817e81897494908a111e26c28481252176969472ca21434c628768a526c468529424cc284c72864a458c8516a98834d252869d8bd1431765b89d87711e2d45e8c716e40c873dc55c5f8b3276156628cf3bd17)))))))
(br 152
(br 77
(k 9 36 0x17602b44b4b4f717a4cc468ab2523143b8cf0a53bc5a8b70a92143b4fb0b7285171292cca585b9465192f26e19c3f88f12e3cc3887729a23445c4b4f70f31dc53cd117a5d85f94a2ac5a8679f63144b4b715214a2dcad0a7122428569212842d4ae9662fe4b4528b316e778388912ca314998bb22e2427b8b710a2847d92f5544b44b4bf3b50b0f70f722e5d8f348c25a244cf0bd3bc2ecf72ca3b45994f2464bd3d0bd09509998a3b44887f3dc22cbf17a1767d9211de2cd1714669845c2b521166858909de53ca98b715652c9788313e4e469825e85ac64f5231f66383bc94877a365345586712248c5552f0b72b50b27227c958b31e634c6792609f94f4b4f7152344598cf26e3bc9192918a24246ca10fb4bc5a87b98e4cca58a34944b43a82052d2744994d2e610a5e8ad1522d476a3207512f31c4889fa562be8d933068a9a31c3b55f14d1d431856a5a4fc5352b099a56ac85ba527b81d4d10ee29ccf0aaa369b89088f02133c3b92f12279a165044f52327222c928d332c0ee0ee7b83aa322744992d2b47789087698eaa87ba462444fc778b32423ec56a562ac4f9252723ccdb)
(br 72
(k 9 28 0x27e45c4f0ce5d4aa91f4bc4588792a2749684b49546c46c47d172fc17a8797511645c4e91a05d97e32c22c951a253c958a12de534b3822cbb4f50f0bf52c54a6a21e33c4792d26e29c4e8bf28c55445c539762ca9a89a92f266524af93714223c568a70fe4e89987f4f43cc65a3e28c674c09492f2284ba8751525348d25a7b82ae27ca79332ecae96343ca392d26e2f48ba461f6778bf0c225c8d96f1424cd170fb2ec4995926a52c9795d29a28c549231965e49e9a60cf3ec658d31ee5587b89713e47c678b53b40ee2fd3512a1843a85d8bf1fc2ec630a923c3888d28634c2d4ef0fb2b4558ed14e6d86589aa46574ab9532964cc5f8ab1b619e8f87f1de3ec7685f9a61769698e1b62367b9231f623c998bd11f17a1ee36c7d92e29c428a143c46c79a5a23655937053ca71793451b10f47c1d52b0c195a9e85a8d22343d87b95614e2ac389da1f65e847d3f2664788da4614e46d2d32ca585d93334c4ac5391f25a1ee7995d1f62acbaa2e176146978a92964cc9691b0ba23c9b840a2e176b585594e0a3174bd33c2aa5a9de2ba4d4cb93d0d15ac699750ab52c458fb11f3b41b68f8cf17a2ac4593b27e3dca39434b4a693322e6387987f2ce23e6796f26e25c7788b1a63dc34c67c969062ad170a350c47cc70d11432744591743c4ec8ba5e2862f49d8f722e5d4b515d27e5d497a6a22e5248f96b25e3dd4f14352c21e4e8c0991574b585a8ea1a6ca9792ea2b429cf316b45c24cbd0da96aaa8b190f296d08c09b122e3629da5a14b3cd9f0db27650ca98cb1565acc48bd53d1b2fd0b0afa9247c2d8a12762d46789d9a5282534ae8c750c548fb1de4b4998cb29628d25)
(k 9 25 0x9d3bc798f70fb08d12a5d88f1de1da5983d0bb22c948ab16a1652eca913a8b85b84acbb14e7b88b11734c4e8a312662834ca70fe5945546987f23e25a2746987f20418d6b0f30f4558b326e3bd1716a28c4997e0f322e4fcaa8b52fc7b8ab3442561f6a78b7156699421f63dd391191762fc7995d24a4847b955272284db0bf1a622c498db146638538fb22e57c6daae1769d8fb14618a4595125223e3088d57417645926195204cc9893026742692912671411e2043d0c2b29612d41161e9651022545b9c53442041a41087f5756d0db0db2dca192112a234184b31e61fc629422a23144cc611c4be8850a905ab4ab28d11291c44a9510bf1ee3087b94e1f68b87b90a1ee6285d8bf102134628a914279aaa16a28c7da72878509611a60c4a392b0832ec4999511f1427984984a146ba88512b21e20cd116a2ac0bb0ae9d9022cc7783b94222e6891f126176558fb1b61ee2ecf316122e9585d85d8bf3cc6d89316e2d4638a10e29a831c71142168424a453c629612a43ec254bf16621e6d8d30d314e24c6d95f51c9680b3184a32fcf30d32ac574c50b51a658c7992d2a41027b91f26622c254a72c23ec638932ec47cba8854ac3d0bf14657c19d3b18a2cc5a82d4f72665ac599761266d8fb0d34bc43cc712d4845452907da528f8bd8d308128c4b933242214f35550b0810389da3ec1e9761b6458a10bf1fc4eca31660972ec459513cc1467b9a214631c3f893464ad)))
(k 9 32 0x1351b68f9ee4bc4a85b27248447cb39212364bc959434944c88b02f9ee28c9a89127222c798992064991105f4644288f8951b62a44c92e1164f93712b34c0a7a3e2d44596125643c998852ae48c8d90b156419ee40c9b90745c45c3b04d44695125e4e4459762f28f90b13e45c909ee2648c8629e64dc770c521e7782ad1721643c8387728436c8b9f61a6478274a91762d43489926a284769660a11661ec4294127250c4790b1125a85a9466881dca781aa064449087ba2e2ccbb26628c978ab23220e798a126e3ec6d8d111e3bd2d1071da494889030c63cc4691911f2ac518fb11e27c7795a0f350caa8225371da8581aaae1dc4bcdb1262164aca188e13e1dcb310b3144dc95862a36a38ad9433bc4a47794311e46c4d5192424e462a1e0f33829a8972f228ca593924213a8c8c52823b492a3e25e494a393f1de206a08912ae53c5a91b14647c87a2217640c4dced2ae43c5a8732822acad91f45c4a42d5351763b48b94b2062068c97f09742c4892d2225048d8ab41c41c3144fa4a08eac892a822169a84acd1282a888f27243c26492a3e18a544970552a25a8318838f623c9291f13e948a09433bc27c949a62c20e23bc8faba2549aa427b97e0bb27e5f851883976858ab1293bc2acd307620eb992309348427e8793925a494a191936c2ac879251b62522ed0b1a6216819391034842fc8fa2e7b85d90712640ca38459de6949c9230ef34cba89f31424c314ef2cc0ee8f90b25a4948792922e41cfb12123e24a4dd230ad4443dc9322e23e5590717e15d2865f97621e2b4b310342c41c36d0f464244d33b4c7)))))))))),
(br 92
(br 98
(br 66
(k 9 27 0x55a4a22e20c7985b1460f64ac938a31641ed330cf4954d07b30c879131641d88f2c21dc6192f2324fcba93d24a5b83d94e0f621d5516a10d1ac3d8670e646c8c81b16a4985589312e34c248ef04d1ec619660b3062434898a30e61ecaa8e31061dd4d14e156698c36b446421c531264349790307a35c9e98e1b4216938e31134f49190d09624a8192f1171f62de9282ba1a30d2b09190e8783da661e631c4fc999ae30c5a8ef1172cc48d0f24c12695aaabe85b8fb12e53c2d48f09335c8185198d266554419a61ae3d8298c3126274519c627a1dc9b95e06e63aca0a70b74cccd13627a358029f60da19a9995606e22d1713d19eb3849c8b1f64fc4d9672b2a084396a28286835c874940dc3685316a1e65589b10619e878559de28e638938cd10f21c9e96ea58a686b96eaa829a43c9d1364387996e20c4784394e0ce558d730c1661fc9593a40caa8b50e32bc778d315715e6b8c744c5f45390d2aa2752f1a42563cc2799e19c9786b11734ca187f28e0ab4f4868f329c3cc6987f21cfb0b651c8f9652464f4859032663cc5391b19a21a5a92615e7184f4869567788198e1060e65bcb286727a35cab09a16c3688f266156538f310d31c5a94224e21a958af1c631c9b08b0d72b25594605911638c8d8ef0fe558b518e8983cd4d43c38d551d41ae5785b20623c4d8970da4f47184b93328e46c5089b19a2745306d09e2bc8b0f32cc53813cf34341d52107514f4acef04f4f335c838ef0fe20ca38af22e3ecd318e0a73cc778d743c8d11b206266718a31e61e633c579a63bc25c4398614615e898a79361e651c959491365649318640c919f610645c25d0f0f63ccb30a325623e5791717b25c979562aa33c798c324e5388987511734c778cf14d31c3bc671b15245252f434bd)
(br 70
(k 9 30 0x22c28ec6a4a1569e8ab9ae0b42ec512da15635897a2e2ea5e8f30c731aa59354946b08a45c998252125e4a88638b25047120e1ec47a7648c4841912f2dea780829ea42d285d4558622eca494134a23c3d9da1a631c7513d564029a1253cab17a092208f30ab4945d4ed0d69e82498e604ac89f2828981251325e4949a96d266504d4a1a01cc754f48693534a2cc7691716e25c4909a4cc8783284a5888706b88f4f43f8a107f34c5392121e2c24849f1f634a7784f98e1c65e86b96217624a698ef1c64fc63a921212ec6bb3a1aec08558fb2dc6945bab2113504978ef28e46d0d0bb31aa885d9211215ad6d06b9566048784510e0f6538b713e31d350bb3cc6d06644107b5e58d21e31c3f9b117519c1161de90aea2269287f22e43c6384ba6627825c8b81a2ec6b1750143ec7518d0ea5885b83250425c5088a23c43a9a0f306e5b822cb71f6898ef2062cc4192b0fe0b73cd0f019a265d84f8e34bc22e7784516d3ec3d93d4843cca71a626a5293a04598535c4848f92f3ecac95643c4e89b08b15649849a0615e5984589334c2bc3ecb71141ae369621ae47845a4629a3cc9f15b1e651c4b8d338a8b82acd74244d44f94e31ccd)
(br 78
(k 8 27 0x534598ca38c145251ac4388b0ee1144cd91029a388d6a5ac224a1688986228434c392325243682889f0da24c0a236a1a24a1c8cf14ab280dc8711e4356d04f8931ac1c62bc49975504a88a544c2505b8ef1ac5a86d11e15e338cf1133cc09f584cca9a5041864ec47a4a49d7508a1b41299112b28e27c69ab2296b690e1911ac53a66296a488d9252ec4650f1a44ac0e2618d657c3b88720e0ce6788191e11e87ace0c31de24e5b8cf28624d4b085a96a7a6a15e23226cab897095a7e678e314e2bc1b48f1a64387126621e38c5793b1de358839769e86787193e2944982ca92564a89350ca4f487a5e16e1ec388a54840f621c4b89b1a646ccf10651c5b8fb0b24ac1cc679410b73ec459e613e5d99a0959de6187b25e47caf89b0ee1e63bcb727640c1f6a68f338c87877ad622c4187991e1065984849f1265d8619a60e21681894a284a3)
(br 102
(k 6 25 0xa31362ac33c832121c47509a1b48f91724646c7d93f2264ac28cd321e2cc5d82c4cf07b26c698590ee2ccf30f319e46c848a709a114458770da5b4599031a64f48f08f35c4b8b7)
(br 90
(k 7 20 0x24c83a26638fb09615c3cc870ee25c5387988388f12b14c8712e40ccf12508f1f6838974bc176339de13e23c490871de558798ca13e33d211030870d60d68199e18e7d9550c72ec33cab2263d8b310713e1acc308387b2ec2ec872360ec188250da0b45590308a3b45388b16630ca3)
(br 50
(k 5 25 0x484c328d3b17a674c28b723245c798d338a1d4b29792a2564a09a5294a68870b20f41286d)
(br 24
(k 6 23 0x12117634c2694b1da4bc338bd1262ac7990d1462aa30d511215b4b28618a305229c79a6a26c1062790d1464783d1162c4a5)
(k 9 35 0x3bc6b8bb18e248a722c6985f1d4268cf18641c14a799170fe31c3683a93e2cc5d8cf186478b70b114e17c2286b1ec2949b07515e50c8b86d21e2cc678bd1862ec638b70ce41834c5386b15e20c4f89b07e1fc491765580d1570fe34c998a508a1a48783498e13c41841976116368b715428c4d8679a638c6b84d05188f1d41a43d8f334c9a8bb16e5280d0da14813e28c8b0d326c7690908a2ea5384cc1e9a62984da863a8b70b6208250830b61064f8e203aaa2aa8d32da0aa86838a42464a494d27a4d4579260e257c712365d41586716e14d5509a0840dd4f2fa24cb293521a4f445ced11e28c0298d02a94a5d4618b71561dc028211241c4a785716e57c5785b09a0fc45096534678bd0524b8390a216423c358478c893d1ac868aa0d65d9591251092ea47b7a534d285f4ba89b534b2838a7a8989e831c718aa8992f0754943b8b227a0ee3bc8f6344f40ee13c531d47d86547102aa681d0710d42682d14e30c228a50720ea2ca4227a2ec6990d29a16c5788b41c44cf30d2a9a4f4798ab18626c49921032134b70450ed17a3a9461160f4868ed24a0b40d26a1ec1fc1d48304f1a42aca307f3b41c4450ab08a46c5b8cf17a0ea5190d18e5248f0ab22c6d06917a0e40c8750ae5d41ec9f13d24c1b46716e2941ec4509a2429a8368b253424c551042dc2bd130fe2f4928a314927c2693514a4843d84a14f1763d86b34a5945185e8964341ed8d0b20143982113e2365297529a24c1c92e0da22c0681921e35c1a9752420f44f8931065b4bc82509a534a48390422bc479352c4a10508ea4245b87b01a0a63892131a5442c857a1e46c31c730c71fc2c48b04a134da9812320bd1c46384d1e60942c8690f6699350388590f428438a46014284298590e23989f36a464c082526a518bb041294a68970a269487))))))))
(br 146
(br 118
(k 8 29 0x35c8386d86b9862645588d16e2748389dad69f88ca564b44cccf26e30d2b2ac36953504ad8a6a3227ec494f26e4b4a193b10e4cc9794913a2866da4e26663827e3394713e614d728630c9b94129229c4e88b1464b463a4615b29e4f49b92335c9989d2aa524638cf47c5989f91331a534a496712e2dc5f95724e31c55a2e20e49c9b29628654c5593b11a5acb19812262ccaa86396e4cc4d91913e226838c3256286918bb0b34b450ca4a2e7186b8559131b6274ba8af8fe33d3f25a25a5b94b0d730c50d3b0cf26c4bd1d3ec4dca094319e286a79810cf4ac4b4bb14f136b0863aaa2825545517b29e4b42aa7a11e26c519552c650c63a920fe8982fc43a4e33cc30a195329655c9995f5ec919812c24f4399554ec2666390723503)
(br 88
(k 9 40 0xa62663b89b1b645c8d11630c5531a1f6578972860fc8d0e620c4d8ab10e0ee8b8a714f0843385391638c8f87983b8f65f84599e09b1049f1556841dd790698ea1a84585520e0942f88311a4e84697912e1c822c751f635c3188312e16c3b91e116618b324407f13e2a8ea1044b8a711630c1c87b2841a90c4508aa20c4388a0fe2449908f2dc1a62094607f11a1e6698a394657499899879a7e26c6998d2ec34d1706d95e26c938452ba34c4f97e3a89712434c4693534a604a687f2fa0740698d05a4b451d552ba28c58cbb0551141a80f62a92d2ba24a9e25c1289d1420c45b9a948435c539171861141894a0bb1566b92d13a1fc438832463ec4d8a31c622c538db16e30cb289f13256853c188971f630c9d91d33c10ea18db23a1ecbf1ae0c613e4e9212b40c47f05215a2082a8fb1664cc968189865287513f2344c84689207f35c189460ce44c6b87714728c5987f24e1664883fa3a698ca27e1ae4ccc498126a8387dab626c0ce6b9552be2787f07f0625b86989792e8186b94e13b4f53722e2ca0ce4353f00a21a97a8e38c35cdb091286264ab90d2761548c87f16e6786b8bb27a41c8b8ad1c628c979191b626c35cb70febb857cf31f650c4d8c32de44c719170d72dd230d72de33c9f09b16e2dea18a1232624a38e32265549e92153c4cc9f8b74740c68384515a28c4c8b72de45c458f31b66b4059a51c65ac6352d226226a39a126a4852703f8939326b8b747c6d)
(br 78
(k 8 29 0x10ebd98b38c2b8a716a284868a311348c4791f05f93245c939e626c2b429cf336c598bb1271ec29c9e8db234998898f341c2ec8f93e17e848798d32121ec9189b2665b87190716e47c8bac63ec2261645f9434f43f8b314e42441d2713e36c7d83f9c60e349d1705f11e5d9861c617e5d86d89f14e4dc5b92728e7993329a5f483a9e2c62ee264538b73cc4d8d331a1653ccad8e349c22c79a8e29e9b87f14f4cc53c5fa560bf49c5993327661871a5e10e848aba2e24e58ca78312ae1fc5a8a12664ad071092422dc9d9f61b68689f9630f349c23d0322e2cc718fb2662643ec7f27ccf)
(br 158
(k 7 23 0x13f1334748390928657c9794711a23a9185faf65341a6839565dc1ac5f94726e206978db2ee2cc4d8a1256464a199e54d992ca4d45088d132534c295f2865d450d4125e51c9192153c14e4aca58bf2446d9330a728c9097b3cc36c8392316b53d3b067a0e4cc9f96e07133c6d8a747c36c30c2bd5f1560f6698bf1225d8f323226c5ba262462129992b2062ec5b91314323e48d2f0d341ce3)
(br 58
(k 8 22 0x3d89f0d736c9088b15e15e799170d747c2649116a21ca722623e5f88f9560d726a9792113645ca191907b20e26c7d91715e6984f97e3067984fb3e099a3eaf9191066d83f82491a438698d71e62bc5688f11a28d472ec2be5386b9e644d75034d074bc959271072aca18b18c7176154ad8459224bc2d442a422ca69a0613e438818a71ae4ec2fd2b2424dc9789b2de3582fd4f51c41d0d10747c52c4d89911d57c1ed092922ec479410db5dc4ad432424349d9f611e48450c8317e21c4287113226c2d4af1a62862fc910db4ccf333c5fa8636c3b8830d61c40d87995e22e4d8bb15d4bc50c731272ac18e4ca6a10a9085ecdb234063235351764f89a89f14a41c6394614e13e28c6b46436d231071f62ecaa9172262fc1cca508d1049192134ce3)
(k 9 32 0x7d8cf0a735c619230871b6284429771fc41c679762862dca305d9f68f93b24e0db29c488cf3cc49c33d0752c36c4cccf14e2ac6997510e8185a97e07991a5d85d8da8985d8b725e0e6698c319e2fce30cf2aa19e328d72642514b2ac2651309925c4d82108a0d61fcad11e22c5782646d29c508490358db33c31ca715e55415e33d4b47489812a9e23c4589392e35c8512d26619e818972462448391729644d670d3026485094478ad122538c313e518af88722e33c7995b15635c35ca30421ae1ca3e0cf0cf1c49686314e34c2509928c1c44506226c5788b0359320c438863156054de8fe122ba84116128438c350712b42485a13e26412244c250cf34c2088302530c6d08a1565688f13622c5784cc8face38c6794e0fe1a83cc995d4510ba8ca44c1951f0724242497e1560a2538a32265544789b0922843686da3e5a8244899190e4249351a61c4508cf17e5d814e1283d2b42647115e109264c68fe1c65f88f1160fe6982d86a33c44ca10925d45a822b28538cf13e1e6468bb16a90833c3f89734ca791f07f2bc4f871136044898698cf38c5088b03f99e5a8bf176348a5))))))
(br 154
(br 88
(k 8 32 0x19508a4ec7d80527e614a69652aa604a892125a474108152ea14e3282296e094654cd18607b21a27c459332a29d8cd24e53c5b88d2741144d1212f62dc879332a25943f8bb2aa21c45821294594a69552ea4b49087b284084490911161343b86524e284a7883a660f65388d1d425c3a89f14222c554bb09f2dc6685207b2744883da9e22c468750b74cc26640d4f2324f4339634bc0f645a3e04227c4894eae8104558d31d4108b71c62ec5282296513e22c4909130c474310618ca4e839075284a304909f15e1ae34c7d83528620c458922fc7504566418c3103b8870fe4744f8751b4669851062da4690f06e24c5f8292ead482c64bc8f8fb1248799947428c751266a41a8251941c65f83a9a625c2d83691a1949d0c31a61ae4ac719466943f91d29e2bc968bf06aaa89992246499)
(br 168
(k 8 24 0x4f4d71a629e2290d2342346d04a28c6741284ea7a24cc09851ae4ca5e35c8384c9de43c7983349d33c7d895b0a2c61b89da7e19e4fc6b8d30a221c35c8d49c4fc47d3b0fe35c398552fc268538fb2ec276cf89d9461469390f27a1cc8b12b17635c678670990fe5f88f90f5bd4f1d41c64ac3a91b2c640c9d1264ec9982c9ae23435cd31660ea7d8ca1a62ec5f94a11f25e2ec6d9ae34d550a509d2924fcc09772763ec268bb1ae6d43890d27a554bd8b26180ac9989d04133c5d91f0931541444912719c4347f1de0ce23e5f9323a83a94a2cc6196a13d0934cc189ae21a6988b0d753c1b51f0ef38c434b799e1344f4bb06514e6189591f34a528ba97e0993cc7d84c9de294b54740946749d10d12615412b922ecd68c299a0140ea51aaa4752d)
(br 158
(k 8 34 0x14627e99834a99ac2398475996f44ac8b176554644474735ac19c5b8932da30c268bab22274a70735040e66baba1a54cd6509d0c45d54f1330ae9b642c574d72ea38ca3a9e55443d3b23a5b4b1a3e2664fc8784c8ea574de8bb09a0a735c9f83101a1c426867a9e1a4e68ab16e0a5991868c823e4fcc59772da4ac8eb224c8c314266410e6788190b31c234bb0d730c6d06d34c5785b54f1334ec9d1652ba186cca3215e4fc699bd3926a4c296d2ca53c5751923e22ccd282228b191f2ea52d491164ccbb27e654a69552fa13a4b8c71ae2cc6997515e13acd96130a2fc498051e60652743107526629ce69552ea13a328290dad484e8678dacc8a7a821164cc498d71cc13a67a0e29e2483983128c274538319165b8ab08790b2064dc838931462fd7b0e661a422c619e2c6618c729e2dc8b0921ec2dc8d26607730c33cb70f65543a89306b0c4978a61e62dcd71412443cc508a7922558509412bc55)
(br 102
(k 8 25 0x57ac6574968968920644ed0b0d75349b8fb0da4c9891762baa091f0495d4265c918524435c8f86b2364dca384cb0224cc487dac21328e963176b2859581052154a398936a869491d42066d8bf10751c4b8579f643c598550750db1c41d4458f624c5985b499244cf0cf0f62bc4688714e28c2fd072ec40c8587b27c41c4ac3899e1810c68d9322c29983bac653c41d273cc9d1411a12ca5584905225c348451341272747d9e623e879470fb0e2b18831ae1b48e96e0fe1264c91f0722c28c8910265915950b0a20f62a8b1a1a2ccb5)
(k 9 28 0x5506753c28ca58cf22c5f92d352614c489094b17e59d810910aaaa82a8521142bac89320e6242a7a820a55550d097a9e5389791f0672fc4ec528494843ec958f32dea08b7a9617e33d1b15556c50497a6628c4ccd30bb11a2648793317e244699410ab1544849319e2bcba9aed0840d4723e38c369a527e5ac9092d26642ca4a4e27e4dc4dd0b1e6296839330db2aa604bb8a52da58d1f2ce14749cbf058d4353c53d0d4643cc6793720e24ca38bf0f347c41cbb06259c29cfb07d84a529ae11f3ccb1a36b28618f31e619caba9e2cccf0fe2bc9b9471c611683890a0656c7d843d4f4ac43c6b0fb20e42c41d034b48d83389715e9782dccf4cc4347791f2b651c4b8672324bc838a50d62fcbb13334c2649b9461c61c66188b01f47c3387b15e1e65d8b32062ba6985f8990e230c1650d1c6284598fb11f59c5787b29640ccf11f1573cc958fb21e28c819b61212fcb394956c27c67a669d85f85f93336c4349099e40c7985a8cf284644d306b50443c2fccf47c5985052b4b5272741325a8e309796a2ecd29650ba9a6518509b614418c930632fc5d4ef0e23a8594388eaaa9850a30bf294288591b6194b0862232488229675f42689ba5a234124268a12fa234b08a56d42456d0cab4290a3a016d5d24431c6785785fa4e6d96a4ec2fc3d86d20c2d4930cf1242eca31d42ec8d0f30f320667879a4e2fc53d0732a5dc10e67ac62bab68930cf1b69d8798b213e4ecfb26617e5185391a1f66993a03290e20c3f8930da2cc4b8a30cf2849f97d2aa4847796a2351d16525a56ca396713e33c36d2f10e2fc9086535c2d435c5a9271664896d12617e9d83f09225c49ca30910a62d459877014284350a11a41063a8da1e6468468b255820c484b38a3232438b30da4e8519261dc2487f08793a2fc2a8f65546b91d30c39)))))
(br 90
(k 9 35 0x3cc9f0991fc5197e4dc9994709d21e28c2fc9f0da1950b13317e3cc8794e1b63b49b075294a38ee4c89110e4742f85714a3a84d0aa1943689d2ba0d433849a3e7781a4f30ca4b94d0a1a1e42c4b99a17626e6da061da504a393b14a1b68694d1e64cd2703bcbb36c4c956216478779421de334b30db2142fc8191928e8b88f8f32425048b95521e14e3f903136284a68851de578434bf41c29c878af0da36cfb09b08b11e859332ea52c2068593e2565d8550ee2328b87990344c4cc6308713e45c3b88f1fc3b485a4e2ea2ec919de2660d24ea4207221e4e9331da1ecb29b613228eb291d2fcc312f29a36c4bd4322e20e938a69654dc5751f08529c505550934748188695529e48c5d90f137534418b322e47c524fb2763064cc8f9652be8e8a18ce25c2b4c311f24c2450710723c1ec8394a13e368a6932768aa8aca164cca688f15a30c9391d48442ca18bf22647ca092110b30c9789324e2ed47085a9a524ac903464097a162b4318915547514e464a494d1660e45d8c33bcc705454f13f4647785da7636cb183f932ae90b26e49c958850439f63bc838668671de42d2b1073b44ac8d8ef26e6d84386b4642846d93a23620e9392b166214999671a40ef1ac1fccd28e3a84e90e3b448932a687792715d47cbf03f91e1431d495a9a5f4ca97518523625c9d96342c214ef4843347d9512ea36c9090713a5948c851d2b24e24ea79072825bcb29370a2438bf23e264f307f1de4ec939370424ac1291f3526d4169190a21a42143bc6b36a47c2fc7b11f464a18ea0f621491081a7e4c84289f8fb1d44c811031a4ecb91f5942f2428630da1a4508916b45448c9da1191ecbb4740ea9789f1e620ca88bf12e0d20ea6d93a26642ca134a2b228493b0a0ea2a2858a89f60b4d29c528265479897334544429320854ad7d1412b236c6d07daa236d1d0ef13a3b54d434cf)
(br 82
(k 9 27 0x2aa1323588f2da2fcc31c44e91f16222e3a850cc31325185555159422661a322ea3cc18a3a17e2b230c7109928c509c61861ac1fce306b4744f87506a3288e8779862ed0d09d21a4587188e946428719664f8c64b8a728e55caf94f24646c9f92f23e1d45d93322e2cc45861a0e43ced1170733bc7193309d29c4388b09d1dc428b71669685d92d0ef28c58859a427d8b2809a31a2627c879da3bc4fcfb23e0fe8b815c3108a4c82ecaf91724e0b47784909a1892111e21d2d04d22c1ac750bb0715448c92d2ea484551421461323b8690d61342a94f0623cc568b711e2843d0189273b48e8b723e3bc5047f09a4843b4552ea5b4650932144bca701eced12e1555126e53c9f90d22e284aa8fb25a2ecb135c1767694125e22c8b91a05f9c64244b90d16e23ca323e1867d8a70fb264128550e3214798ef142134bd12d14e04921410a8eaf2382348710bb0c44d0710b42a9950bb4ec5e91712d26408634a821ae4684b4fb15a1f65191f1de1fc1245f8aa19c3ecbb07f45c0dd331420f628c89a122163881e84926442c50c99212498328bf142538ea2ca0d62845f8ea5b48691d07526446822159276a38969591c625c3f9612da4cd370e34bc9391710b0ce8f87d9764342fc5da0e0aa5690f12712d50cd707b16e8e822c49a5a188aa932234ed08f93e25e5d90f15a35cda8851325d45951d2764fc868574ed5b45d5613428c98e0a7132424630a34ecb18319e614e9088b12b38c2f49096e19c0fe2fce34742dc29c652c42fd2718d2428b825c630ea2745392f4cc45cb31512ba14ea388f25a0ca5190d3bc09a0f6264388fb1d4e30e342c8390d2326384b4aa96518c978c694e2fc51cef16631cd709fa424bc438bf071114798fb14e2744688b2ecd3)
(br 170
(k 9 25 0xef29c1c8fb2160622863ed1f0ce46c2992d0af29c86aa22163bca79161f6b284b8d22762bc250af36c8b8518a721e61840d592f25946b89924427a5389696542c868bd29e4bcc498e09730c484c7134594859a609798d322604d28692642529a22c4acb79472ae484968394f420cbd16547c799171b6134a78c338c0ee29c2c5511fc2263f84ca8648453849a5640c568b111327cd714345c50cf30a71592fd0b14f15e27c5d95b23e42cfb10b38c36c9b0af2f447d1f24c3d2424bc4385891e1243d91725a1b6289ae26c264a717a38c2ec51822c911464c8732fc569de14e0d73ec8190f23644c4794727642ca313e176768bd22e17a718f31363682f51f1e62648501ed2d29656443a8624c3891d1761da4d881a5e0e29e897a260e28788495931226cc985faea382a596f2ae58c4dc7121a43c3f91342c2152113d1da38c9791d0ce1c63f94f2be2bcb18899ae43d1f09909944c2652f3bcc713d10b2c49794706baa223cae91b3223bc978712642c4bb0d73cc51cbd09945c1de2bcbd14620c2f8770fe29c264bf38cd31d40721890d23e45c5d88b96210a2c54f1511cc2885f93e1762f4710c709f17a4884893623e498da90a35c26cd32a21b65d835cad3cc3cc4587b07b34c228ad2c444c27d0b4347504daf24b4958d32a225c5ba121ae1446d8c71064244785687330c2c49f34212ea88b71511c46d0d225e47c2088516e36c8585329222c36d0908f2c4a10e31622b28f8750a10972b46b8af11f2ec5890f1cc18639a561864883d8731fc2b45ba1216e2f45892d53c10b214c30142c45e86990a1892f4f40db106639362164f91309124c6b8339172fc8d84895e09593e1e8bf57c0e25daa217a6183886397a4b84b8bd2c41444187f1ae27c388da0e25b8693b455)
(br 178
(br 50
(k 9 22 0x12321629a938b184eafe9685ba3a1792dc8388e8fe5b53d0db1273cd5f0bf0c38bf5e53d1794ccce88e8fe69889aa223a17e49d0309f38c25a9ba8e1fc49c3f8c711d38c8196f2be34cc4a2619a8d8d60b3a2635a2e26e9b8ed30e46c1a84eab6bc8358fe20ecf88598e58441d670592168188391b4cc8b99e22611d28ebc883aea9395f1033cc4595113d42d4f14f27a362938b3a0ea488e9470c593a4f86399e8c836c5916333c9684b88197e71863a3225a4cc9113f26685838c5917e0b296a3616204e97e2c95f1362c4679da3353714d0c34ccf31030fe28e85a7a0db38c38cbf1463345653723226c898b1474a38f341c8b9592925348c91d07f4f42fce31460b26d9131626982f8538fe918b1867a0e4dc618999e619e938799c61623cd1d0ad137474bf0e31fc41c798cf20610e7180551c4fc3fa461189f893a061c6969170c74cc8588e8e64244dc8b9471464cc8595f2321e653ac61b633c698e31e69e83f8d344c6b50c28ea59512664fc9186b2262c4538388c736c2c67188b9e62fc28c972dc5751b0db1c63f85fcc71e628c51d092365450b0369da5447984c94133d2747c8d8c712629c8312e27c5188d96e5643f95f07f18e9b84284f8c62651d063a668994912d0fe8b89f9333cc4fd1f0c714f38c7689d1262c48d8aea3e3cc3b48e986544ad0db2824b47991d0fe919f611729c27d1f1173b442845c6d2c44c8538af9620e24188510e086798930ed22c630cd23e29c6393327e21d230a30f61da4596e266206539272821328f8b71da6d84984b9623b4af88b0b7a66424969467d89e83f9f627e2d84f17e1ec459a613e264588b733cd7)
(br 58
(k 9 26 0x24e3cc7128652c1c94947c27d5d29a56c26d3d13d50427d0b13d42442c8e8f329c2ed2d0f34cc47493a060e2a3845a0e0af47cfb0bf45c51c4c90b14e45cb19271423ec8492326626c839c612738c58c899332466250b044d0b2649e94f21aa38858fe2be8b871a3a1471fc4250b47c1328585093e4988594723e1268e92711f45c2652350c40c50ce321c25a4f89b10724cbb31c45c4c8a113e55ca88589064fc438852820c649827c79a325388984327e31c158852822ac6d8670b1545270bb4244585d9511c40ce4c89113e4dca493d16249c8b88b14e8f8298a710a1624c858a0e24c36d1f31245c2648b09f2b47f1430ce57ca793f1162bc2b4c71767d9ae23e11621a8f8e21228e94920641c1c53d11d1fc20cb10db2668c89ba2e1e621a859031c629ca494149c67d2d0710e649c8c8d61422c4539092823cc8b87f10749c4cd1b14338c33479a160d7245190db15e9b84f8c71194346b18c1fc8d90b2324b4938a721c0fe588cd13a31c5d88721245c6d89997b18e29c559f64d84895d1272749689b14e1245d97e6782ec6780da32839130cf38c33c999b627e7d88e86b1b638c8c9131cc4753716342c23a9b93d2ba798a192d127216a5b1211d4dd1b0afa663ec9b8e345c4cc9388f0fe2fc1491b1274746b90b0d72ec59c930b119e2ad1743441c264fb1ae1ec4f4f32162b28b899a364244cc8e887236898858cf49c3fa8e2ba28e5785d9ae624438af92d45c574b195615e3cd1b0e331c31cdb48cd3)
(k 9 24 0x14c1fd3d0ce1c44e8798d710e6189e87993a12e7184b9ae318559b613a4d816e1b8a71c62c95e13a29c8c94918644c6d94d34c2bc5398e1ae4dc838872261ae61861a8223ab391b23e45c7db2a28e24e85933226534a09070a73cc31835cfb13f29c8d92614ea784993a27a5786ba2e19a29d1f0db14e638698579f6718939131562c64391723a38cc30e429c4e91931a49c8b11f27a29c14d330934648d8638d744c52c6787e2968b8b188b1f6a68a688b88b1ed2704e99e29a698c71b635c31caf0cf29c6912723629c8711f19e1a65389f9165ac29caf0af28c4fd134740d6998cf14229c2591d14619e498e32466188a0c899e128b20d41e8af18e28ca886d0c6968451413cc8989b1c658438ca591323e8e84908394e38ca094f10757c1649d0d61e6694cf0311061a49b13325a858aba3228e35ca08f314758c998970d68fa7a27a33c6d93713335c96a9a21634c3f89707a7045e54d06a49c8698124499)))
(br 182
(k 0 0 0x0)
(br 186
(br 66
(k 9 22 0x2d65642343116e3bc38c77a461e6a78c709d1233bc5b8cf07f47c9388fa9e6149905331a64447d2b19c1323bc89a7a398638cf0ce27a4c84ca46418b594f14f51ca7041a7a20e2841d8b3146958ef2de48c51c6730c58c468a4afa534264bd13b6344f5570ea4bc8d9272b2488a491b3ec264518a71a630c4fd230ab4844fc6911f41c48d1324e40c7d9ae20e20e4f441883ab26b45baf21235e493a8e0b2a68939636141d51912764420eb194f09d5347d9594ac26441c7535d2d0a89f61c6a7853d7956465d1f11f4fcb5895b0a6448c8a740c598db09148ca38599234ac4589f8db0d22f4bd8b7484a593b12f38c40c711e61e60a7544c8ad68f8978ef58438c4c8c69e8a3a5a3221e62654f18619e9e91953454481921236584ac9671512963ed1f29a30d1347428e28e6791b0a33cd791634b49580d05216333c79a16464349ad0c713f33d1d1515f40e4c30292f428c67a9a14e31c6792f25a4c89594744d0d)
(k 9 22 0x8f9ae49c264ef15615e9588f12b51c6988ca063cc2fc47cc71e6858858469da838968ab33435c8f96217e1fc699071b623c5093a146264464e30cf42c38c7f07f2bc47885b3a31c41ccd12d29242c95a061da35c938fb44c3bc8ca3e15d22c718a733a2644854123e7983ed3b11f4fc898ed1c652c52ca3ac21f690895a5a8e93e0fb35c6787b17e23c7991912d46c4ac2349947c23e9e98e1de4fc38d4d2c24f52113d2561466b89fa0e2fcac88f1f69784c8d70f613f47cf311e5448b0c71ae2344d88f0aa2745f9da0a74bc8f877a7e3b4a688f9f627e8d88f84ca7e46cb392129a89a3a3985942c2750307b3ec4c881a5a1228d9f629ca399f2824f44c9e60fe2f6678d712442c3cd275bc33cef11b1de49ce307d8cf244672261222c442d1f2f451c9591d0ce35c4d90b14e3ccbf0f324e478508832a2234488d71513348f86ba3223c29cf31f613e85aae11e58c9392b23a2ac5e8d708f2c446a421273bc49d130ed41c478d723e63a9e16335ca58498a711322cd32363ec8489f9da2f4ac8538ed31c938a88d3504ab863a4228e858424d31de49ce30e314714e9e9411da4249390b2b296829d2113655c9394b20646429d5123e44c47ce32362367d8668d758429d091273b45e52d4752304592b49c23c798712263b53f10b1daa588faba2c63b52f12751c236a48c722648cfb0f328e4ec6b91b19e3347da3a19e474959321e615e6b95712b3ec335231b62f44acd312b2ae5387793b27e93aa22b619ea3883a561c44c8d74b50d))
(k 9 29 0x18d44cac86b8d307326619e969631d45056f18d49c5650d5344843124625a15690a9e11a5649084a26e0ea999192268e89683ab1a7182cea6af653c2bc67ab20c4c4961246a397d28eb79ae55c7790d0fe3cc4351b21ea696314d49c534ab1462341289396342c53c9998128243559066a9a4c8aca4630223aacac20e35351311b25a4986792d12d4ccbe90b4857914f17938ce48ef2fa41c95919062604479b52164cc8694e15929c12683a163bc878869412ee1cccf03199e42cd68bd11e96867853a162652706799a36d4f08f26e578678af2de2f45395f1de43c29e6b4592265052723248c4cafa0fb534e35445646b867a4e38ca7a9214f544b18c1a4e12ebe8a88d63068c96b1512c642dbb1235e4d68e310e644909616842b435896a8e3cc9591924624c5455923a0db2bcaf94344c3f867a660cf1fcd70cf23c206a78819161fc5591303124c51d0b0971ae24ca3a0e216918819072bc5314f1ae7785449343c5aca78819ae564a392b14733c28cef1334744b52103111e21c8e86743c4749188f25a2f5ad29d3d))))))))))
(br 108
(br 176
(br 52
(br 82
(k 8 29 0x34c5d92f2ce226644d7494859372861ae5744f9da226aa8aa84a1ae22c4faea24a598c702dc6b494479552860954b11a694c08a0aee24a4bca5a7613b1863598a1ae9a85744f26a42c7d8f316a2cc5da9e1a630cb28d72262ec6390b34a2e89a92a0c74d446cf31762cc2087b16e1944791331a5944290733452c93ada0c34945a82a96e3344994311369423d6d0d70744a87794f26642c4a9374d41ae58d252860f69d9272da254f305a88244c5994f11e1344aaaa0d71f69a8ba195104854842549792b18a2ac8b9232663349393b1215b559)
(br 76
(k 8 36 0x5a9ad1959b0ba9a85aa7657c858ef0fe594494174b549cb58451652142d49393623c1fc6993d10a5a51306b275a912526a1e8274ba8ca27c868ab08a38842ae204fa6aba88513a3a8e08798caa086189b08a4f438b1a16a32a4292711e50c4e9410bf1d5bd135574194b882210a29c6181116aaa80e2928ea3cc198ed35a4f4d288716a0ea1ae26c2933a29cb389d166694478ed21a17e9ab5227eaa89aa1e46c17405022504af057a6a504951352341351943f8ef4940a4ed13a29c4dc9b09da4a43c8d85a98644cbf0651aed28328222364a94306523cc6892aaa57446b020774bc9e8c70fe1a64e8d493624a9395d05bb522cc4791b1e62745797130a574aa88d0ea8986592a24a13a9e89522e50caeb7a5041d085a6a2dc4692710a2745a9132baa789e8959e642ca78a18d74dc1d5412fa214ba93f0a73ecb290731a5748988f21a6682bc713020853341d1ae0522e93d53419a9a95d29a5056d)
(k 9 36 0x4a4f94f3024f4a390f2b233423c9d12f19a27ca71760bb13e53c5b1ae334b70cd20c2143d09a6286b94f27656426aea32a3349397d29a16849cc509d4945d95959427c21d2521e19caf03398a2289d9272b25f85dd653321e69282d3023285d1412767689287996689810e6292f19a094678cb17e44cab1762bc7506119a034768552345d427a6293ab685f885106234899652e2186a396d2b235c66a1a08aae82bcf325e4dca791323645c6787524e27c8692a02fcc597710e92b2a5d49d2fa4dc9e830c6b58ca78ed33a3ec275131265644f56d11a574a18d734a908c696933253cc09bd2da48cac97517e44c7692124a575850cd12f19a22c9e9992ea6284f8c32fc2acd700a13a3a8d318e2ec3346291a1742542aca732c49c6184e99a5ba6a06730c7d94f2761549795f1e62746684f98a2ec26d130f34d426cef0ee29c1ecbf0c31de5b84d99619e32caf10d1e64a96a12a3b42bc9f14e16a6185b9ae1c555)))
(k 9 49 0x469562dc678ed17a5b4b28650678d7334628bd1da4349509e8b73345e90a1212d55506799a1682cd0f22622e504d714f2ec9588794f19c5a8698c48ea9186b8ba26a7188390f2aa29ca79e61a64d4798b526e38caa94f2dc484852ca528484b514f504b298d28645c5e885266938484b51962dc598970ba28c33c428c71965942ac7d98a66a9a12312344cbd9771133ec2e94f1c60d72dcf308f2bc315170e625e538429655541dd2b18d2ec9d842966528b504a2fc67a4a02a256a265dcb68aa48c32b2a5644f47692a4cc8b90d2ba17aa692730a064b292513a4d429aac8bf0550a69389517632c168ea17412a568830ca33c4b88a13d21a49ca693516e0649295e1d4c50d485a4682aca88f31960b45b90d19e5349a8aa6b82dc8d03526a559232da654ba89aa9e1543296517e2cc35c8510f2548688d93333c4d55d0c51744e99a3885e8ca8aa2acba93d16e29c678d721e3b4b28b5155294a890d05a5749296d26a274c33022ea6990b0fe48cda99106a654b289b16e29c8794f18e03412b52044e297115a114c289d31a03a5c4568c321e21d5d34a186188d28920651869a8c21e65a95117a13a5756d16d254294ed05589b31c568ea1270f335c4acfb2369a81e883074568b720e26c50d133340c74948b8fb1662d4618832ca28e175132e23cc4390f19a529511da2543096d2364784d4cd0af2545b8ed2346445a8bd18621c22895554294634959c519b554d286baa222c4f90f0ea136334878ed5bca18920a62e8610ca2548509a8639562bc8796528641c5b99a26a329c515a44cc688f2aa494768e210b11b32c35c9a95e26a5a8a716e31ccd11a1944295d2aa4950d0429351332ead498d13a2b41e85f9131c4215433340c8650ba55492a7a0cb14333c6b8c71f61ecb699a19ac188d91e4f48b95524aa693208511e1dc1a86516e53c618d715439))
(br 188
(br 102
(k 9 34 0x5d41d48f9211a529448957574538a5a662a2c28c32fa4dc6396d0c290b2952d1756544b4952d220e42855835d1312a42a7a27a25e4fca594f3026349093b2ea5b44e8a516a5a49b87544cc50678638ca32ccea0e25a6b88592a54c41d4b0a513a33cb710a2d43f8c55947144c87515a245410c71ae4345aa4e25e4850f0b521e31d4d151132294938cb1868e84dd0b21a8d82426792f4f46589e88b41ca682a96531c43cc32da1566293721629a20ea8a4e46d0313d20eb294323a5b4bd9872c65bcab93b32a51c9e8d716516e51835d654fc558b30ad2ec9384d95e9689eaea27a898b2a3614a8f85d4b72ca2442e96913e4ec9391b14a2ccac90a15d22c61a4213d615411330755954d0cf2824dc5289f21e13e4c927254544a792126e162a696a1075345a98a7988592f2c633c878af27e5a49b96d2be544388a8b2a2143f88d38a5f4628cb8679763cc63937186244588ad1320e64288f25a1349f8798629e8629966d419697aea25e12a6b90b1665b4a38f31624dc6188514a898558a728e4bc678b12160c4658a547c2945d09989999e4dca995950c2b50b12d5045790f10a57c3f8c55945449796a2f6544858c310a2d48995f0fe31463a1a28647c8795146c4b46b96d534fb)
(br 142
(k 9 41 0xc2aa9650d4049ad11334c6b8339865c40256935a59c2acba9a54f433d51214579321a60c852922044ca793259461214250620494f58d05a09231a5287a25e2145d8ea1552042dc559232e24ec79b3619c3a89130a59c6189a2a24394d0ef16e1765388756422634c439025b52107705389b186084489a633c3a90a518638a20358929a6599321d4678bb1961345d030c1d1741104919650c294a702653f5d43394326c35c3d053c8544cb331a0ab26c538af07a32d3d29a5649084d0a440c69829cd724e9f8a51514bc1e9a50a2244264c714f14a598baa3614e71921175564650b723e2cc6354d25e544aa8e213729e529850e3594ca9754b420c1ec9b08a3b42ac611543bc3296529a1e6ac8619461dc97867a065a821a27d511962d48196d0ba1949e857d0329eb28a8b1a16a9b93247c46ce316549c268552425649697e08516e2fc9909b1d42685a8ca0ea388599226342654d0aa26e9792130a5650f05ba7a4847785531a5b4939692a21d4a691b21e2a2718af1761c46591a164494458852861943cc4508524c2dca709fa4a77899a5a24a7688d14a0d740ca888d0fe46c4d8ef23e034de8a51e64c86596a568488bf1c60546989b05a0ba0ba618a50a526c1e86a06a1284da1a35c4bc1a86b9462944b8871221223d8cb13622c7525a16a2945502d4968ea19c831265b45284f12e21c05035c7b1d41288725a0ea35cf307b2662a8b70991366583b09e22c2eca18cf1de2dc61ac65f4498a507a1485a8911325385a8222cc4fcb193316e1ae7992726e0f42063596a5b4b495121a1e68f91b12538c4dd2d12d2cc5450f1944bc9281ecef27aba92d2fa268778a70526f43a812932568c6975234b1)
(br 82
(k 9 26 0x1de41d5d25e3b4c68ae9862269b8898aeaa227c9f937186174d710725eca8839515d451d690ef15a34d3b11f1deb68838e316e5d4999230e34ec328d715a2aa61a8216e5447193b0a71f64dc919de3cc4e8851132d4ce89dada264baa9e08150451d2326e4fc504ed25e29c4c94b2662b4b498e23e4bc9103cc3aaaa8382912a194719511da4dc4ed1f04d31c2d53313b4bc2c44a95eac85b8aab221cc8588393e1622ac5da7627e6954310757cc28a1a4616e48cba86bac6564858ab14e9791b056a7626cef1552ea2ed4f0c338c2446989516e57a5a41ca5a5a3ccad9432661848d90305d38ca098516653c7796922647ce29b516a48527025d5f2043391b1065c41295127630c7983d3143b416e162618a31943a8ab13e2bc568bb1270d52d12a1da898b518ab289f89184098a3cc27d7b1632dcd712d2bca58ae8c54ec26c63941286978a187f47c58c538c516613c3f88f30a27c579a6276276918d320e77852cef28e41c9b9032ee6148f9c6132594c88b11413144f8a59862d52703bc4d8ce0cecc8d319b1953f14148419d272ae27e3cd6f127356c289396538c66c79a96296398a395d4cc19d3b069b0a31d4344d25)
(br 90
(k 6 24 0x19643ab2779023ecb285d24a0a4818f320e26d130cb2bc2bc310a31442c4650812745346119e29a59492a4e1622fc8d82aa426a4a09250ca1844d9862b442899)
(k 9 29 0x8b13a314539271da57487825062144534c30c2234328ad0ef5545688b35c2b4fb15544c8693d35a5f47684503ec491cc679231965049992d21a4a8510ba1945349d8e2162a785891b29e27a909bd0495d48692d0ba194a69410a21656d11a29e4e84f4c72264284593b0ab1ae275130532ec2885d08a13a5798a13d2a248cb890f6548d90d29a4b45d8af0931942e95530c2545ec1d52325a534478930711cd9511a308af92f22652cad8bf2da4b4534b134a544308ed0ba48ca790d12a32ade88d352938aa12a3b4569752aa12a6b84aaa24f41a94d2ba2744691f26422c5d434c8b18aa895d12f1c4b29550899629094d0af4b44285128222647c9693a1365744ea6649c49ca70b111a49c4d985106144428753b421aa694134a4f44f5232423b4ae85d2ea4b48796517661ab212f2ea614b1126264b28594aa8bb18e50c598ad17e6b879ada1f69d91b1c62767790b4b40ca4c8955044689d80ea5aa680fe6b8c7266264468cf4f51f00e95eac86793a09b99e31ca094315a564768ab12a4ccb4aca5f4c694d49c1a623c578bf21646c938c71f696923276134a698634a4cc6190d2ba0654f4aaaca8988333d8718654c978a193d44c5f91f0fe286bb88986a1a69d8b2a4e22c25a534d718644c9383515449cef14324e5943f89b2b4b107a164388778551442c41dca71372cc8f8654652fc29c350252ac194ad03d186bb8bda4e1563f83a8bf3bc990bf12d2c49f03d0d30d48994129a5dc4b5270b11542893d14e30c2c95e10d2461cc26ccf0735ec4f94330c51cbf1273bc34c751272b49d096a7a194a68a6a4e27a5f8daa866241a69689f1762cce49991c616477b525a4c08504af2d22fcb2aea352d284ed7531a5a4a0a262825d5bd0fe06a2a86a52d37a634ad175250a304c98e30c6788d13f5d53d24e5a4b89550ea24a132288590e21d42eaca1542b4ed21a46c26492975534ac89521491)))))
(br 56
(br 102
(k 8 29 0x309325f8c725a0ab2649b0ba41c35caf09a1328baea15e4e8f304a2ec2287991718e4cc9394310242c2a2898fb20642c5f95621c5d84c90d2ba6785793ab28578aa4f45982d64fc99272574ce8932264749baca4f4ad2da15e0af4f4cf0f62ca3cc8190b24e1f6679332ac15e4c8531761d4ad0fb2cc4b4610615d44586b8ab16c28c568b325c264bf12d45c9516504a966678ca0f318908a568ca5b811d264af1d4798450ca31cae88516e2745d91a0b3274c30578cf47cae9670d73ec818a7a1e1566384a8ab2cc4e94326e1ae33c3f96f0a251c4b94330a5ac9b92723e31c4189f93228c4e8b3434274b709130c42c458d72065f8959754f53509a93d23e1dc93851102234ab29a2cc8784698e41c4784596e2fc6189d0fb2264bc8f8bb0c32dc2dd0718e2fc2dcd721aca8aca2e12b24c4a88a1855a45f85d184c5)
(br 98
(k 8 29 0x24a154c895510a24a9e8612a25349089e97a1146b8b196e6192b1ae4bc9a9512aa27c328452421d422c4f2ee2ec30cbf0692544b8a303493b274af1352ca45c9095149c2425a4b2917274a695114d144c69555b40aa929232da4f49a90e0b492a7d93322e30c0c97aca843810e2cc2e93308a4eda926a434291a4938b71860aa5e91729a1d5390898c2434a893323415434a9e8bd03d434fb26618e2dc850b730c1548129a17a9386191315e8b839828d9530ca394f21a4e85e88a23559)
(k 9 38 0xaa8bb4944995d26645c578611f63cc4cccb1665d4698c716e0aa3b5550c7534be98522608428876aa22dc3b5ad1514f43122881a0f4c689d2b43495d1135d4b2b2a0934746526a33c17e23c7990f226ca86302a594518251666184982a93ab684f5250d40551de49a3a49c450bf06b4d4811251741d55907d95e44c0bab695a4a845d1313624ca793b1564bc8f90721e27c278951de28c6b88708a4746387519e428b2845b12054be8ed126154a69590c3434b689527a6149a8d710e474aa8850ba4e4910d72345d426a47c3717512231b52434be858d852662da8699d31ab480eacea729f8ba93f37acc8b4aba21a8994d1430ef21a1a6ceaea0f4c697d2da4b51d16b6545d44d50d1f6d685f88a4f42da968b2aba2344753911d53459b2226a4e85948f8ef2866b43988711a5b46192d19e2ea5b8b4a6a8e88eb2a2cc9e84513a61551057a3a2724895a2ca1de4d4474d711d40ca383293558c52da113a23e48aea13a2cdd130a6b42ae9994328e44da51656f45958d08a1bd5946b87a23a5a57d0c31692cc4d8c716e6b49fa9a09eaeac89350a32759509eb52968beaba2b52507524a1914b47685d1a4be95d27a5345988716e2740ea44cd71e643c9eb2a5444696d23c31c568a327a21c9288787b26e4f48f90703da3a89869a4a42c4397e2ccb68c316eaa833c3d03d2fc2346913e15e5999513622c952645449086527221422624595564c289b9366745ac8b92d434b4845d135b427a2a257aea0f4908a889b4b44b4ad08aa78c2a663b426cc30c327a5b54d14d2ea8e95d08f13631c3bcaf08a15e89828cef25430cb30912fc154f316e226244b58f316e0a4a795a18631c31cbf5b44ac3a8fb2262cc2291b16e3bc3b52f24269861891474aeaaa2b2254474852342a2a691d1175b527155264bd)))
(br 200
(br 44
(k 8 29 0x1ae2b415a428bd0aac08c08321569e93925a2bc44c9d0551945345d09d20432a4b4552545a52705552d25440ada1272749093a49c9d8b317647ca190e13c5f92f29e13d2751308f08f3ccaf0ba18a4a8a6a1a15625410a9e94e1345d8bf15e114d737a18ab68ed1274b49c84aaaa13a3a8d22345545e85383a9164cc8d8cf1a64292d07a30cc69751da1a440a3a2fa2fa3149529e49c85867896b2a30c8791723621e35d2324eb288593e2c6d682295a16e4685d02298a2348b92b15aa68b2ad230a0a3234454e412aca8b727286846a3a0954b49388d22e3147533430c01d4b56529a4849c91f334929552da2f55d)
(br 64
(k 0 0 0x0)
(br 28
(k 6 32 0x5b314e2b2a1144b87523a10a418d232c5f80d14e0646682d0aa2085f0c610a328a311e5b44b49097524a3b4c692b16a534168551064e88d0631346387706a2b45e849)
(br 12
(k 8 39 0x34a1a45395d4944b89b05989e9864c89c91e28c3bccf1962fc3f8ca25aac83499a10f2646b24e0945194f594909813520f4de97d2d2564c68cd272574b71561324749c95927a4994d04caca604be98d2765a4ae93929e534ac8cd21c0955513e1dc3a8929752ba554968d299a0f4ca82d2b22945988f14e5885d8cb2ae1dc7791b1862fc5b8b306a01d4e49911e2ca5649097d2e215ea68ba29cb5029cf310643c5a8ca0d29293a0638d21945b89710e19ca50ee1d44d18519a5d4529551a60ea338b711e29d8911d15e44c6184d27a5e80cd2652d2424e4a693d162554115b42d4c50cb16a20c1a4b711e2741a93d18a2f43b8aa125194558778ea27c3bd5511d2d413252a1618e5b84589a1543b89d2b45748d)
(k 9 35 0x34a928186b6a5a1fca50a509429422b326f4c68528e622c5f8450ba0944787f194c489f00a334353025f4b497116a574908baa725344b55906516a2dcad0a52f40141e93a0ba2942d06313a2a89e92a1aeaa88d18a1652da968970fe0b41293d17114a3349509d4343345511d3b4b48c2a722da4348e9852344e4c511d13e92892b1a05fa72328952d42955d29a0972545a8990fe42c698c716e30c8e913554534928a52aa14a4a89f2721a68e8cb1251252944a94d2642ba529761066385291a0e8d2125274668ac8479215544955d2942343115a14a2e8bd1344cc59d1d30e4ec2d4cd10e16a898aaa3e23aa78b31ae2ca1746594f2267d84aa2e099946a688a1955341285d29eb48ca95a0ea334a50b5134075564658a52d4668b70f634d392da4f4068b29171944fc4cd4d116174be98d09396ab280d0755d42952d23e4f52507d83298aca84a8bb1145353316e494254970ca9162149b13b1164f896a9e2265649c94d45c13e428a62fc03449c95272534cd0850c53cc314b717e694b514d2ca13eaa91d27a2dc9690e10a3825a8b733c42c4a8c51a62dc9e9960ca2763359527a094658c55b469022975474b699524a12a938d719633cb28bf10e2c43ec5b99a2aa6286545b98a9e8ad29c4fc3068388721e4ac8daaa49c2689f8ba2caa6842ab21651a55b0854ec21533097434b691d25a29a668928b51944b50b08b4f42a9861a535cac8b51e624c0751948b1a626c438b516e25c22c3aa5a1de5184d03d494a557418e2ec6992b2061d44a83186930ca529a2d42e8318c71767d8bf27a2b42945785d16a2dc6188b1a62a86b99629a679da2aa474898c32f441)))))
(br 44
(br 212
(k 8 28 0x16e9095a3144689d3424d42553d2de24c9d9a5484de8611ae2b48eada45c7690d17a0bd254a79851a62dc9a91d4b43488d1a63bc8fa7a4ec8e81521a4b42e87522e5b49a8ed17aba98d14f26a3358109522631442862a7ab288989d33a4348596d26a6189a90212a4b48588d10a2b4c692213f0b72b43383d0ca2048b8af6044e86b9a615a779a532a13a4898525a1549a93d49429d27033ccd0822342287619c9d94f2262fc4d4c316e2142745f8251ae4ec4794f10a19c8988d1a45b4c28aa226b78b69266742155505d2b42351d0a72f4494ed22eb481ae5590a1742288d05598a17e9a82291a6681562bc0688f19e49c5f8d24a8b711a2a82a84545c1152d0c51d4568234454742b49111d2f40d26293517a618348c3554244244c308a22c7d93316e1049a9650ea30834c913b539)
(k 9 36 0x4683a9351021544f48531a13d3348d186a88c693a2f417a2aa825548e8691135545594f0ea4ec4590a2bc0af2f43aaaa2a99d0fb6345056d2fa19a5554d05529a22c3a98a15a474d70ba194504668d20ea1a53514d45c5548398612a408a69412342da619132745348eb9ac08b68c20b391360541244030c8e882aa8a697a2ac6b90a244348651022264a933604d699d19a744c68312462748693525a4f4be96d6543355d18521a5b46186127a2b4a08912ba5553906353d14d6144f8cf334aa89e97a18a3489d0612440954853d13a6045e8ad122434abb2a32a5552d0aa95a14e5e99d2da8e8aa89d29a2f4c32bab88a681143a8d734ac09851215345185d2fa6b4850ad2aade85343a89d6058d0c34d43148124e4744892d0915749ea4a0899f6226aa8899da29cbd0a21132545d0b735c328190915943a8428ed0852f43bc754741745ea4e08d922aa98623a4688126a122594898752745f4aa84b49d2aaca9654942ea9296d2ca4b4939a51a4113504b697d15a28c9193a2540c8d730a5548e93948424a1d4ad0ad23aaa93b1865d43486193a2549088111a24a9a96d6041074953f23647cb99cd2662fc3280d1021742292b33a6145797117a2549d95105eaa22040c8410ea6d4d098d14b2664fcdaa820921a57530a594ce82aa4a4844fcaa8bd13a25490b022aa5044a93eca84a9212a22756d0bd4e407a4aa6a2349398a27a6545b50b0cf4e44f9270fe079a7aa88914d45b48d13d47429c35d512dc146629270ba50c329a12725944291d30c908ca84539a30c90b0245cce99ae0969))
(br 64
(k 0 0 0x0)
(br 70
(k 0 0 0x0)
(br 78
(k 0 0 0x0)
(br 174
(k 0 0 0x0)
(br 166
(k 0 0 0x0)
(br 212
(br 20
(br 76
(k 9 28 0x29643d6515e33c3f89b1de2fcc285fb4a28cbe82cd25214de8b10750754d41a48517a3bc4949591b20632aea186b8b022540f45fa5a23a0cac09135b447c8e9072263b4be9250c09ae2944a81ea0e2b4b388f216b29a521e214868ef17413f7048507a1140d2b183d11e22cea93b1462b4c29131953d1556346149292d29626a4cc302b191326646d3721e6749689eace23c86aca25ab6b3201d4f49286ba6aa792707f2da6680952535a2aaba96d17a2b43289519a17425eba95b1266149b91f0c3434de8528ea21a2fccd2aa19a094350c299a2281292a1462fc3d4d45558d5a44d42bc7516629c778b71362b45e8b292a07a55a3a53cb687b0ea23c568bd17e0b47680ca5a4349389501a2ea638b687a2ea4d8ca0b3474b50730cd1d5850b7065614b193f1a63b4b28a52141362dd6518e3eca78af1562f45691f12a3bcc288f0fe6353d06513f1ae175650ea22842afa1a6aa82dc97aaa226b285996a4b444d4b1376945ad971134345f85d2be10a2dd3d12a3bc2ad7d11d334474668d30fe9a89a8bf19aa78779354ec434e093549c3bc458778ba2556d1a539)
(k 9 30 0xb518628c2e8c52763b4ca8af10e27230c5fa7a5e96525a014929350e626a474751ae0642549789d92d28c6191323a2722e88b92d2dc5557107526aa589aa4a30a15485095ad241c89b32528328b316e5c45a8671964848e83298a2f49e8bf0b427c26c3b49691e22c35cf314f2dc0f5250619a64283b84a2da2e94a21c9e822d3d22e0b4ca96501d494b695625e5548696d09a5389717e14a5d95920646c4b8631362cc5f8af1965591713e3b46790b25a4a89c89c98633c658bf0ba2547696514e664b896a14a2fc52c8560429e4ec4baaa664b89812c687865a420a52545a8c34d42945991f20643c2e8f310f35ca585b9a627c5392127a21c6790d1962fd1d061ab249490a4e34847c7d8c511e2aa928a72948692d26a1ac908bf19e30c9e86214f4d4798154c54f44f56d0f35643284519e30c4d8a313d2dc4f5210ba12a52834a3a16a1882dc694b4cd0604d74d44d85aaaa6541889a94a33422c65ab21362fc498aa0d62fc6b8ba23c26aaaa422cc23ca714b5b48783092a2269e9621551d4ad))
(br 72
(k 8 25 0xef4ccad91f0f6276778951e69a8aaa5a25a8587f1362da42c9f99d2fa26ccd08da7648c8b93327e214c698b2fa4ddcd12526ab2899830a5a4d485a9e2ca2546696d25a938588a53b41d50d1350cb146294838699da595750c30f44ed8d0cf49c294768aa3cc34c850d34b43b4aa95a335390154b1554429751252ca528cd44c654aa9851865e8aa9951961fcb289b24e44cc28855643b43085d2da6349684d0a2654154bd23e214568ef24a4d53d0a525e214b389523e2b49399d29e564868bd1954b5991250baa6a3bcce83d31a5f41d5552c4898b30ab2b4e690b16526c4a8bd19a5b581)
(k 9 31 0x5591d4e4b291307531c9b86ba3e5b49684a95e2aa4d4ef12d2aae28c322e12a2e896a0e2dc5a41ed3929c5b50f2946250d1750ba554658c316e294b51390a716c9d85532a5a4678ab0ca20c5a90d2fa2546685d21407e6298916a2ec5392d15e2ac6588317e4841287319e9281953523a5b46199d07a634be90d0aa4b44a8b56641d45f9252fa484b496d12a76824c751860ef2d49b19a43c4b8a726a1565949a8cf19a4a86549535c4e5270852ea9089cada10a255990a7b0252c9d89b31a2144d5390ce674ca835ad22ea4a9651653342deaa96544c19cb7a1e0ba19d6d03d8f34e49322e528429a50b53144389b2ea4cc939655642944bd390b5254ed05296e14c2be5b8b54843d92f09b2ecca83da761d42e85a9e61212949f16d52c498cf19621c5f89a99a4351d0c718634a5d8cd0ea21c4d8530e619d2d1a41ae30c5b8932da1546693b2420b42298a9e8ad0b288349415e19c698ea1861d8732aa9a83f97e22c21c4d49f32c5d4aa8bf26c6143ab322aa5689301d56407e095592d2334529650e62dc2a8658b74d4be852aaa1ec4985d15a03476a721750fcb30cd43c1545a98125426a17eaa9952556d0ba8c319a3295529c184ba9994f4b1029cbdaaa44c938af0e62c46122e7345a8ed3324845697d12d4f4c09592f41362cc658c52d42d4a719a0749a92d27a5b451)))
(k 9 33 0x52c8981852dd252862864d8c7294658b3113314439bd04aa097d25e16a0ea16a798d30f69091b0d76f49a8872ca1cca592f07514e694ba9bd25e294c55542959d1555b435ced17e18a1968992a0a55044950717e32cd29354ec868276c694a2aaba98526a1cc1299d0ea2d5391652826689d8491de26c619550ea21c398534b44d49688514e6945a8cd2fa4352704d91330a434beb025b49c95519a4b51d09f05eaea554c2a5a1cc5393312d3b42944295a25a938aaafa14a918cb0752aa4fc999372eab2896a3a1655b59908515627c618bb0aa34cba8cf2fa32c5f89b4941da5298523a734778aa90a1d539195282669a50550ea1747796d1a627c678cb2ea35c598bf12a30c668bd60428c3287b1962553521a48844cbd19a29c6192526a5545b84923a484504c54f4a896e4d48590f23648c9792b2660ca9b8550fb4ec8f943226694598ed07a0bf1d45eaaa0eac68b289daaa9682e8c68ea568cd08b8cab689692a26a554899332cace84a87508a4dc9994b1226548989badacc850cb68954b5270c08b51d4619bd33250c8998507a63435d6534a4cc669272da4b45ba1a24abe8c08caa26294c684d19a4748683cd1314316a8e8d71653ec35c8ea5a1169d85697e23a938ea1ae768768fb5b4294a713f30d5117d2ea2f4aa85d4f4b1))))))))))))
(br 88
(br 140
(br 72
(br 164
(k 8 27 0xc30ef58c4d51b29e4fc4d83a95e26a6b886ab249cbe8b197559459533186668b316335c35c1d09a26aba8a727e23c6557735a674be96d24e53d6937a266c68958a68bf2eab2a2e19a634bab0a0c34d4329331541d55d18b15d0a733cd71634cc4cc2513351c32d2f0d734c4ecbb17527ac289f83a91e5f865b3a38c17432966206185670b316f23c5d8a33bc51c718ada0652cb28b345c17e6bb7a37a58c9da8692851c8f0a391e9d96317642cce93326a2ea8694314d34a5d55912747c23e86a9e26658d5d2d42661c93d1336a4e69b10552ec5e99d31a5b46683532a56831233caf53cb488126649c95)
(br 188
(k 9 31 0x19e4945f8a68cb2d48f8e312d0742d53308b1b45995d0cb3b41d44a94e2ea32c5f9ae19e35c538531945290b05517e2948690f1b62cc5341187721a5a98617e0ca6b8af12a2cc9387519e16a194c306b99628c8990d1b4254bb26c29c19c6ba4a24a47457996434598a51da28c29d3318669819c752fa43c2e85da7a474b68952365a4519de1332d40da6ba4a4dc579270d75949d99503a9160ba5a8d75342d4b29272668685998609a7696d018ccb1d43f8b50ba0745f8369062cd1d27eba8ef0c6754d298d0fe0cc1a8972ce24aa18830da47c0289d29e12e478b319a9e816c631a642c458ed1869685f8ac96a1e82e91d2ca5283a9460c81545f8a70fe2cc32a4a46c8f90b06a1165290f13d3bc6d89519a5696a618fe0b40a8250964cc1b8971ae24c0283d8c60ad4944d08f21c18c8332a07b19c6588336c3b85f93a29ac28569da1b6b28731663341e86d14e1c86691d1260944e94f28626e53c99aca29c41c5387f28624c258ca2863a866a7a4bc6950f093a4a5f89296535c0eab28da16aae88e9de08f0d43a94322c4741fd6547c574b315d2944750d1a55b429c9514f16533c2eca509b1d4978af17e19e858939332164aa5a308ba8c314d594594e310f4745d90b11d47c5d5230cf4bc2d496a662ea2a861ada0ca769690752c69e829a5aa4e5a4b68ed27a19461a7623a4b4a503f8ca5688e93d2545351314d21eae833d3d1da49cca93f0aa2fcba9ae2861cc478390da27c2e8b500a19c518cb08f12f32c518ca0ca30ce309f1e649c2eccf0d449cb30652b40ca3393b2965bc1a9851c650d231274746f4ef49481)
(k 9 36 0x50ccf5a4d699d30abb93732a38cad90b13a2d4d498d0d61860d69a98517a2666bac62542bc6591e3b44bc49c67aca968b196933a5757512512b33c8594753408b694b38993521ae9987732a6756915a2544791708b27c33d7531a4b4768732462d53b0d721638c8b89524e3b49695d2cc534998b3133574858ef1b62549686ba6a29ad893b16a2f54f047a5a35c22d3b37a32a8b99d31a26a4ed691352ca1a8a5b5226a59833c9ab12a789aaba26476ada12549ca390b2fa2cdc121a2ca294ca8ad21e2ec958b31272ea8695d16528e6b90b2464bc99840cd72ee28c7790723656c8588b4d435c5792758c14a968b33b416d33d2725453cb56644bc3bd3f29a2d4e08953325b4d4a2625a4d4598990cb50c478ba9ae2d20e8b78da1aee09331636a4568968ca434cd14312d49c9598d1da26ab48c593e38c4d4bf27e5f462d2533a26ab68af1665d4979132463bc86a3a1324749d8cf2ea19e2a91b14a276858b51da434475652da45c798e329649c77a3e1c633c2d42ec1933a13644d0b1c629438ca70cf5747514d08f08b434ce867a5aba80d0ca2e83347571411e85b4a22e2d5670ae9892d54718b11e998a38a3a1a5748eb0a1b11d44bd890ba34c8e97d50c2d4ae99559432a5a8bf18b5d45506516a768434670b558c5793f1de34cde85525a654ba83a946146528ed2ce25a435070cb1ec4105528623c5d4cb1951d4538652ce2f46792a0ef294679951a62740c9660cf5948e95d1de1546d07505d2d42ea5a8ca6f46552d2262745285a8aa16aa1819491986ae8678da0655942e89d1de154c289a14a5990228e4ccb28bb18632c4199d2ce3b47795d10229c8687229e4aca193732a4bc0e53b0b5334998a522e19676a3eac8c195f15653c4597d12a26a3689d0d7534968af2ea0ca184ca94e23c32c7531a2eac288e9da44cac84aa461676641b4d711e50cae857a3e5d435d2d2ae705651324953d)))
(br 102
(k 8 27 0x10b23cdb08a25c8384122e0ea67846c9920c45cd70b503f9ae3b883076106a18934d44d42869a8ea3689a89b2ec23c419861ae1329a93322630c8b83134c5749a83a2ea32c6d8d710e4d44d0b519e34c650858ea4fc2bccb23a2868784cace03132c4d07547c2d48f03a0751847f09934c6183189935c2649f0410f63694e5d46d8ea55c878af17648cb684d2662c6564b6a1a4749e8a6a5a34c1d535030a6a264d70998ea4f48f6142ae5a9692dc2ea3a88f27433cb315d0ea1ae308c313a564a50721570b650c5d89713635c528d31d41046d1860e44e8aa29a2d4a483da860ec8b97d15143414650c5a8ea53cbea6a11641ccb1262cc5b959186628ad)
(k 9 35 0x12e55c879655348682512a1b633cb525a0311d4a3079ab23145e8da25ade8b2b522b64cd250955b52717d0659022fd591374f44a8ca8c54cc575650813b42556d24a8983144790d1060d54d06e29a1d4b507545c0882306a694b386b23e6b45d96b0754b487ab244c4137a29e9e93503d5b45b4ed0420e4928a72bc1172bc898ab9da29c699355b46298d0ea4cc5a90f0db12533c968d349c368b7146308678ac89b204308651a6494d493527415406b5349d99d06248c9981d5643290d05a524769a92ca5a862aea5b49693524a13420823c5514e50c598c52462dc658a30ba30986226274ad06184098a1b48689f1da45c4cd2527e062478525252ec494af16e06256b2a29c0c8a32ca6b82ec8109f14e6988315e0bb2044d0811863b8250bb15416e408919865649b0b709730c418820ef13a618af23c3bc8693515e1024e96a07b2ec7507b11b0ef11e0dc4d2049683983a16e6984391b2ec5780e8158c23f81108f1a616c3d8af0d42085a8a3a4a3b4618ce5f85f95a0771d45d11725430c408d321a45cac8f30ea154c52945949908707510325a38c518c21e64d93333c33cdb1572bc3cd0d2ce1e60c2578e347c21e208f321a51c5b8ed1c629c5797e17e33c439de25e3bc5ba2603a9e640c898af1de5a97a21a32c799a616a5285383a87719620cbe8c227ca68930623b4d713b30c34cb30250f3174778a71062548983387a1cc3683696e2cc1d4bc8b728c27e698a30da6784a90e24a6183a92e2f43bc1b4d303a28c8985d06a0f44a863022328bc8cf1de4fc899372061dea69b13524d4b509297534a2f45a86d0d43389725a1cd9126429a1d4312b4594391271e61e6878a525e38c77879a1a59c2951f1662ea154d708b1962dcba89326c968918ef16544c799a60529ae30c898ca2ec458b528c2ecad2051d)))
(br 188
(br 142
(br 91
(k 8 30 0x6992d2366140a86d194ac8a111a5d48f9512aa49c2fd251de48c4a8e514a1a61252344f8951ca6b89ea1e1ae8f91b24e3bc2545a95e2265f92d57c264699c62261027d8ef1c630d950c31ae4fc194d31ca4949392d12325a47c939c624a2d472a9a4386988d1f60da878ef25a3944d069a6e3348991f0298da1ac468950ca5d4728cd35c5352d24e1a65f86192517649cca9c61f630cef15435caa8aa9a625c528cd16a24cac97517e2ae7792d1c69784d8a11ae234db03ecb521c598a31164cc5389906d26c3ed2509a34c254650e6334cf04ab0a544aa86553f0a54cc9392d1ae5542d4668fb2364b4458d34dc8106526447d7513f2a2b483ec652aa434898e35942d5251511752553d0652b4176528d727a4944d02a96a25c928ad14634ca113d069a4a9f91a26e4946b93d2ca554568cf534f3)
(br 101
(k 7 26 0x27eb29871063f985146484ba9692aa43428c40d4744c40d231512bc50d1b13d5b41e69fa3e1f6b193b25a2a29988d8d72a2468a191b25a36c519332da9b8469c62420ca53c19d3d0b528ca68bb50c4f91f1512bc4698d0553350f09e9ae43caa92f19e2845a8af0cf14648caa8ed15e9b90d23619e7189ba265b49b07690326e4cc908fb12626c969ae2fc40c998fb3cc2fce315546c534b49632b2554a195f614d3)
(k 9 29 0x5d4d33bc14e4ca0648c8691f1f624c719132aa16a15a368fb1c64cc5389719e46c818e521e618db0619ca24caa9ae1a6184aa9661342a8618d73325349686daca5d825c488af04a0f47505d2d4398871260e42445509a394bf09727e4bc498fb2261d48f90f1b62fc5a82d53b1364bc6d91b1f643c678c60e42a87f19435c810af0b527e679590aa4a8188912943ecb28db1ca23e89872a1e1865a8552b26689291a778c32aa9da1e0ea6d96307540caf89b1ca21e6691b2464b436c77a6e186508a3a4e49449d0d10f4cc46c618bb38c0fe5fa3e24a3348d05d9de35c5386b99a194b310f17e5a846cc31ae57cfb07d8a1a364d8af20622c5a8cb8fb1fc0dc39151122394668af21e57c614b2a7a4bc3ed7518626e5a8c62665d8aca1a24e4bd2513247c236939513bccf06d0bf2943bc750bf194508b3065cfb1d4cf1373942fc8b24a28e999a63d89e88316626c678af24e24e8d86b9134bc33ce309b19e5d84b4d72b436c46a3e0ca11a72a1e15a30c929de0e52ec678c328433c3bcc32d4a3027a5f8991fd5113d24a49c668c308744c25cd725a21e7da8648c36c5194f13e2ccaa8ad2b647c33d0f17e19e6693d4dc2869e859a1e1ae8990d1f646c91867a6e24e8f92d056a7a48c96aa2af85f93714e0fe9391b33a2ac25d031ae56c5a95122648c5ed2d08727a2ac4f8c338c9b12719e38ca78bf4ec35c9695921a3ec488ab23e57c4a83f94e12227e4b91b33ca88519c623e43cbb10f29e5aa6609996a2ec568a1146408999224944f92714e07f244cf1ae1ca6687212a35c8d08d97533c19e3a97512229c72aca14e9388d14a27aa88af17655440cbf34cf3)))
(br 102
(k 9 36 0x3d1f606524e3ec3d0feb289b30a5742954f0bb22c49d1335214a8f92f0329225385b8931b40798d723ca48a5594658b31221b48f879a1a4ec58c9399e2cad28b28391845395d194d486182299847c65aca0a42284a11b24e3296f04a6f4c08152fa6d4369592ea6948f95d1566548692f7144c88d175634d293f2a69e95b2de52cc295721a14a9b94727653cc487f067aba4b5511595248989f8d346c8785d5511768f88691349c2ba1957519e3cc9e8bb04a43d0b05b13d20e42c9123e55c3693321e2689f94f24e4dcae8cb12e0f324eb294f2ba21c9b9ae44c9d96921e1fcac91f25e52434d51216a185dd65236a68ac91a3a812d0a4752d25348d9f64ccd489d11a1b4878c31541e624434c5b89f23643c8f90b0fe124830ee6d4d28478c226c47da91941022953323ec286992725a294d706509411e3288a2cc5395111a2642a98d0740ea1fcb685d29a49c2aaea694524868452fa714ca94d0aa1b4878c326e4cc9eab250c3513b2b228e93853d2720ea68b1aca32c4cd131271760fe43c67aba8f883840a4e24cb19593525d4978a50da47c8696e5a87d8d726653c16d1952d17625c2683912222c4f48109b17435d4d13e525652761b45452721e1fc4f51f21625a2a92f2b454499879ade36cbe96d2164fca3841d4d50cde9a51330f328c4dc4d15a14632899976968aba1e0d65b51b03193f15e5b46ba4ea48968d72cc1aea68594d71321ec4da6653c798b3236899752ba1515751f14f0db59434d4923653889853a5a2ca8d8af2ba619ca15d1caac8af21e35c8991f11f2b423eaeb0a4f43689d11a0e4be92715b5b4b4a420d744c8190b21e5dc498caa761aebe96d13e3ccb497529246c9388d840d37166729131073cc25d0f0e52bc3ccab0fb20c4f88787624c49cd727aa684983b4343942504cd07534618cb1f65249eab2089902194b18a74f43a94329e5641e8b524227d2f159294c5)
(br 82
(k 8 29 0x9db1a8695d0bb614799951ca26eaa8aaa7e0ad3b46ba5e20e49cc29232d46b4ca8e54cc555750bf24e4bc6b85f9761245189393e186458af08f29c35d5717b15e2543cd6325e49cb71594cc274478f315e28c458a126648c28c999632dc7d92f10e2ed830bf1d42dc5fabe1464cc6b936968898d71c64cd1f0d32762ba554818f314e2cc769ae13e718b51770651025556324e5a4ab9861ae468aa89fa4e50cc693b3142c6ae897aee9183ccd747c1a69f9330fb1766b8c301d41c819270c32d4468c5133635130a39ae49c899de9285b8538ef2fc628ed09d176244e338a5954f2d4858ef1ca2b4539693025dcb198d30a2ec9293b25e40cca97525a1ae7d8618d74cc4944fcc30ba35c4e8ad8c26549988d0ca8386bada1ae554838fb0ba8f88f8d725a768838fb53c3bc6b92526630c9d98a49d21)
(br 72
(k 9 33 0x47cbf10724a2da818af25e9684d13f5645a9330e534a5f49b94f2b25b549159634cf2fe1ca41c4c90b2fc2b2a1a8e0cf4b4b321e24a8f8ef0bf434154e8ad2938ed0cf0b328653c23c599e60f42995b23627c718ed0e340c50d471b65fc40d0f0cf2bc3b90d49d4d2ba1a6aa826d4f4f426c6d8d32ec2be5554f1a626ccb011a34d07494cb21a3ec4b9372463cc478b32ba47c778e52ae143494838e31de4344f9ad30a25eaa8b313f1747293712f40cbf12a23e6d897ab24cc8d92744c25a939652b412e0cf58c9b1a667c1c8bb04a92850dbd53c4950701d14341c81a4620e97869a2613656833d251fc33c3f8969364bc95033a4a50c32cd30ca33c7692d29e2a8bdb2a06534d75096976aa88196627e8f85daae25e48cbb93b29a8781364aa5a5556d0a70b34cc0e95712f2ec878af2344fc929de12533c5247529a938a69ca0ea2ee1a6938ab1369284da9e43c4a97e6b841d4d072a6e5f483872a8629a5a855165434b49752e62fd2724621e33d5d1273b444d3d13f0bf19e19e4d8550e342c5997521a3288f15e3ed2d1370a725a7293d20e3ec8595a24677846c578d34b5550798ce5bca3893a2632c719231f640c1289e8be8bf154ca9de0ec6544da5a1634f44ecfb2262fc71a862f60ce9392d2861de9187792744c6d03915e1dc678bf34c1ca678af06d3bc4b8ab10e0da8187316a2fc1b41d0352041b49d1da06a3f8d707f2b419494c3)
(br 42
(k 9 22 0xaf95529a5d44f56b2a22263b5371375dc2fd491574b41b689a662b452449d33125534a892d03134c2d2ab92f2b65449b96b44c2bc9f2aa2542048f9da6b858c2bc9f2dcfb04793a5d4b186114d394534bd98a2425098615124233d3737a6641cd3325e5d4b50291a13145ec650732845d86d12527421c951ca151534554c52d40298ea6989d3cc839510a690f1f6b48e32664847b12a4b4ab86527c30c6b95a9d8838ca9ae47c53ccf09f5aca68670d33b42427697e2365d876a4e29e254e512714236827ca68e50da53c97194394ad05092e4b46988b17e3945686d0c533c778af30c4686793ab695d0ba84fd1330a92a9a0eaa3a269d937494a99772da5448791b1a153c1d54d15aaa933089a42b192309fa4a13e9d94d1a64cc878cf5742bd2d0ab86511a5a4ae84fa66266d987b4942b469a421269682989f24654cba91f2a2394a78970a4554a892a6b80ca2fc62975494495551ca43cb69021da9086d2a24b42052319603a2e8290ef2b4c36040ea31469a262bc4844dc83a262dc2fcf30ceaa8a89da12a54460cb52ec27a57a1e29ea494d09b4b41de5a89525a9385a92d14d1022344a8bf49ce507295d26d3308116a38c9e9232761e662840a1e2ac678bf1de0b52052714d274ba8af30d59)
(k 8 26 0x519ca44c1e83d8ce1024390729e1cc0ca67906142458509e61ca4c86792a47c28cef0a10f3254af1212343155515a0c215535ca332c0424a8e515e2649697e24e30c394bf2744845944592a5547688d20e5d82fcb50cb16a43c7b0b517c228ae94d1deab84399e16a27889ada2ae7d893a662267689f90d25a5384e8730e449c678cb1743948d0c519641c679554ec1d444c409275acae93d25a53c2793628444c7322cab8250722269984d94e3b417e2e8338831ca6298611a5d49d0c5226b28898c310f5544d96a0c84fc968a72044d8ca13349c33ca71da22c468cb276188628bf0f333c33c254938a4927246ba98d34a4847294d13d4b4491961552ca1494d03a484b504934c750bb09418a8691a19e188391da2746195eac925))))))
(br 164
(br 102
(k 9 30 0x9b1ec30d0727a574868919f622c8f9170cf2d418c450b511b43c4589d2c64ac229022064f8318da11e558a70cb99e0fe49c8f90f2764783184a1f68b8ea21e2a81ec7528e4ac418c31ca5782285515f1365a9760ea46840ccf1f62ec2a93d25e698679274d411e729660f63ecc513d16543c30d070752ec8f83a9f62cc36c6188313a9a8938af23446c7d883b2e69829c6327626cb5075314a3045a0e5644988191a26ca18d32ba36c8d88f18a53446d0f12f23e20cc486b0ba46c3ed3516a4346195e658658e52ba4f447c752b449c8392f1764fc4ac93a6653c5950f0a71ec4bc8f2ba21e29d2315a29a4dc959ca14e8f83691f2564ec9396d08a27e86a2e6bad62d433d331561ca61883a1e45c535852ea2bc2a8a19a62567d8a69762be49d4712b5f4a888daba2865746d09b22e868ae8cf2564346989b0ee408919962cc1369b89f2465f4ba8af1474ac2686d117434c50fb07545cae9ae10d314af95125624493a3e1ca2045d83508a154ae9515b445c629332341330ecd715e41c4b9590d3194678c34f422c8b8c32b4f3)
(br 72
(k 9 28 0x8b081a4a658bd1c636c434d32b21de8b8ba847a767d85f8632063cc3f96a21a5384d99e5786d09a19441c38d0d17e1fc194ef0ee0f67d8a18328fe1accb09595524a359632363ec9992315441cb18cb0831ec3f8550d417e3bd5919e32c9b0cb28c19441c532b20d44187f0ce45ca715922e2fc779662aa5d48594d24a18cca98b236074b69651ca4786787b11e24a838a72462ac8791715b3bc4d30c0611fc918e31e626d4f2543944d8e31b64bc8f89729e3bc5f95a05a8ca4d42a8279363bc8785383a0aa2683191e1fc5d5590519de9189aada2864343f8bf11eb283295a6187512a53c810859032ea4e4958af17e4fcc328e50c50ce311a1d438cef12a36c3bcb387296629aa196d0da25423d651254fc5799e0b31353506b1c642c9996d32a24aa191715e29a9f8539b614c3ccb562c28e7789f11a4fc3a90b43433c6da3e22e4ac7194323e2ccb68bf1de254bd06b21a17a9c85324627c998b334c33c4786512511e618250aa2865a8c5a161ca8789f07191e5589508f2bc50cdb13759c494b321a16d51cef14d21a69819cc34d46349c2c6b197727627d3f10e51cb78cf2863bd2513f2545b46794e2c69a87d9234e429d0f0f349c2ed1f0338cf58c6989b0fe53c93a662ba3cc6993932a43cc69652ea5b4938cf53412a5d8371f68b832c6d1a650ca699530a6342a8ad22e23d3710322e49c4d85d26e2548797e10f45ca3aaa0cf40ce506704a4d4ae88d1ca5985ed2524e5d46d93d1f620e2fd3512b43c9191708f3bc6995530cd7)
(k 9 24 0x41986284438f31261e6458af13e0da7289d831a4e4683380a102838bb11e1429a87988791e3cd951a616c9985d4ec4d84fc83986368b688f1ec3f8878ef1c636c6984d27e32a368c18db1ca79a4e0db2854f1352345514f32c2848f862a4e19e9a8fb2ba394a302d4a120e23c5190b0daca87f09a53c2e86511a26c7312516d30cb295a1e64f426c5ec49d692ae45c7d9a51e60839da2349aad29d95e29e7286d5b44f50f2662d4950c312707b11e2b49198650c7d8d329e2a8a32745089b5347798a2bca18b310d61c38d170ed23d272d63ec4349b98528e43c5da9e2ca314478cb21e21d2312716a42c8bb4a27648c7314b2ca4dc93a3e15e97857a7a21e52d550ed4cc18a2a93d31a48c7690d2ca3944fd5513a6195d56415445c2da2a8bf41c9506d34c5b4a124a1363a818a7e0aa25c929e625e32a5d91e1f66588b8fb10f0733b445c4f8ea55c7d8769962a84f88229cc695e0ca8ef2ec658c3154ad0af0e625c5d8ed234494998a7394554778e528cd7)))
(br 78
(k 7 27 0x1a647c7789b03aab25949a88d21a5b4af0034cf564b68ed2262cc92a4e0e60aa19c810c228c568830f62bc4799d246434b296d30c49c395941d8b306b114072b2a5a5b4458af11a3947683294a2d430c2b47511a9283da6a06a4c82a85a19c27c870bb1b41d4191422541102d0cf16a2a8ed21ad4891)
(br 80
(br 142
(k 9 31 0x2723085d8af3cc4087b10e4a8bd0d71cc2ec5d4b70f63f84f4af0ea659f613eb58d094e342594e896b21e4cc9ea6a165184e532a5547689c9862b4254729320bb8a76c4868cb27a565390cb2542084d05523451cbb055204569160751caac92e2b22ead094601ab624f5391361d4ac84112a4347695532a3692517514d674aa93524a5a82cad2ab20741058529a0c259c95aea29a564390aa554ca925724e0856c6118633c7693332a694269652b20aa565371322da196ba92a07a408ac8ea0c2958958e3394564729262ea3945293332a5951f0d08955b46d0d70ef56513175434564b50baa4238d5503aaea2dcbe98534a2ea2a9952aa684c69354f5a90ef06790f2d5630cf2dc2d4752da186a68658fe1764f83687a16e398a70a687a25c369ae0fb1d4929a629a47d130a708130d35041a4a22ce695532a24c24c730fe0aa4080d1da2d8998b514e728b30b50aa43835c8113510e6991a14e2d4950350ea35c990b705530ca5016c211d42a95e0fb2343964414a798ba9652aa22c438a50e60b72bd352541747b1552f45681e85d2641848d09a0aa4094d0bb19e2644094d4942421fc611022f44c9a61a65349592616e3cc3d8990ba534970550cf1962ec468ce3a827c8799613e678c308d2dc458bd12e264568321475d44693319e2f44b8529022644cc751da595a505d4292aa2a9a55644e58d1392b234c0d06728c30c9285da6a26a9c86b94616e399591260bb35c951b447c40cd72da44c14d2511621c528a739569)
(br 90
(k 7 23 0x99b229093723e63430d2b0822fa36889a722165359d0cb19e578ad93619e7283aaca14d33d270af5d41b62bc65933534aab0a1b60aa5792aac88594a0a51365d87790f30c67985574564ed196578b70f628c4b8672164cc939951360e42691b18622c554be8da1844c89543433cb1852a769a925)
(k 9 32 0x26c5792d05330c314b726a18633c6705b8e625c8f24e11618a6187f13229c4689523e4d42ecef03d8679e619c4f98a4b43146792a4d433c9d996264af0db13632c9b8c31cd6d0c503b51f26a4dc339030c623e7d95e27c479170cf49c7789b06730d6d1322045686797a1e62b41292e19e3a893a1e134870af0cf3945389f1de4b43cc5514d1ca4b42aa4e59430c938b720e29c4ca6a0da9284f8ea2da41c732666982989f15a12e1862a8729761764a872a3e29a0284ba4e4d56d0750b727c4121e1a64fc3a8b718a25c730cb0aa0c81d57b2ca3b4a398d24e55c99a5a0bb186b687319c5346793512e49412ab693531a0f4468631061ec3394d2aa1d53d16d47cb2895a8e094538ed21e264af35c574b683d2aa15e9c88d1de1fc3a8ae85682a8812dc3f92b1065b43d88bb1e5d85798a0c2ba8ed35c23c23c5b1767182a85d8b64cc858814b41ecb30bb0b6458799331334ac839a61021865798529e2cc4a88d0ea17510e3082511e1543f83d95e6b92b18507b26cd315a9081ec5b8d335c598971162b4718f311e7294a1390dc368971ae6441852114e08447ca39373426444d8e321665490aaa23c1de3091a0ef1b5351ca574768991022b4a3155272bd94b206034b2969242116b5a2643c998a70d330cc290d2ea0943158d121294ae8ed0c31763682aa619a69684f4908751547d90d2ea29c128ed2ca574368a517a4cc96a9e12a1f630d3d14e45c44d332ba6347697514a094b290d25c2dc44c4e4c5154878a515e4d82a92d49c10eba92d1761cc9e8fb1da43c9989b0fe2ea5791331a57412a9a0ea1393148791f2424b4229271b4a314d23453443845d4d29e1b4519751d4aa92d27625a4a88d071a2e22889aba22e528a739559)))
(br 200
(br 64
(k 0 0 0x0)
(br 16
(k 0 0 0x0)
(br 32
(k 9 32 0x25cd727629e43c4187b0ee4d4e6825135114248972661b4654115350da6b8a713b22c2bd2712d394196579392d426c6525459513045302928b698130c554cf1765bc5696b0b656c778e30ba4f410e5d9da29c8693312e35c952260342ed2515528c494c31ca2cc69a3a0b530c254f31f63bc30d0b05538c598c5076a725648e9a64b47288b8ed2ec174af116528438b511d1b44d0ae9392da5d45990d1948f8cf2163144593525a6694d0ae94e44c25caf29e60497857a761941e8ab13927c4d8bf15d3026b853a4e2722a89d88faba2bc979270ba19d350bf29429c3355d2b296847c7b15a4b46785d45c4a91d0ada664748d92b2aa29a7d92f0a324e1b443893aae146578bf4b48f8418fb2665745fa6a19a5384b4fb14e2548991d0ce26a998ac98a18ab2a7aca89a88e889b024395d16510e5298d13f69418c6285558c25d551274b44b42aa9a0a74753d16315d15a2985294e9984cc7717e22ca592d29e20c4cca719649c5688a928798c52664ec4f88e99e42c3cd270cf33419c970cb3ec33cdb0bf294778b585799e5545d92f20e3bc32d1314a5196a3a815e3bd1f2069c89a8454f411435d3b4ac4d51b13d0ca8989a9ca2ba86852ab20e54cc77a9a16b114868f315a5d5270baaba4d49ea5e47423aa793f09747c718ef18a49c578a5494226b694d1262da2a8732b24344d8d714a5d50706d18a494ed072a9a2baad86694a5d45689515d434928e345c8d)
(br 22
(k 7 25 0x1a86d03a2f4338730cd15a3a8b304a25c3d845264c483d0ad1540d7474668624684198a21c1b56d0c50e40c559018a263345a8bd0ba2cc6182503221c4d1252940ea6684b9ca0c50c4a70aa0aa928b510b294768c317a0f44386d13232895)
(br 76
(k 7 26 0xcd16a20c1b45d16a45d4d1fc0a83a85d42c598a190e19a2d89317a2de146a189f17e328418ce0968ca19c12a3a39829ca31264d4778cd6542dc668bf11e2cc0fe5a86a1882dd1d6f428c9683699ab6806a8e8ea578438752541d42fc254491668e8370cd3943391716e45828c4a8af17a2481919a03a47866ada2cc3695d0f41ca22c1910e4b42493d0e61b44512e05f89218d1d12a42c5982508a25c4988f11a0640502290b334ad)
(k 9 32 0x4746681948f0aa2ac750832bcb68468da42cac82a88d0742343348f0d4334468e5195154298ed16a4d8c305d083194478552565649683a9365285a8294b519411e29475314bf15d1352946292529c39439925065294b308d11e29c328e50da2b24b8b50a53341cc4515d08a3b45b8b55346189a12619a1d48d11e0ea2a81147543c194b50cd1b4050a72ba13d26a534cd1563bc5e86593e4b45f8671d445c27c7511a23ca507514e4582f475154294334655b41d4494c51764f4aa8550a64b8229951356044f91d14e1d45292a14d23a29c8693d6c41ca8e92a12a9683aa265540689c96a11aae8b3099a5a5293623a5340ea53a6a45c968598c54940d4928954f4234728951062cc698a525a28d3335c08a3353925a5344193339a29c3287291a434ae8052ca1a6528d88538ea2351d564ca93d29e2fc8b867195394aa88694e4d43346b30229458d250cb4749695d16a0a62a8ea2362e8b30760741745f06411a49c9b16a3342fca516e1766b822c752b2294970cd2cc4d0458a625c1e8450cb20c1fc2291a07520c730cb2542348e84d35c3345f1b43bc698bb1f65342950b0bd2342343a8a72ae1cc4b8cd134b689295d21633ca68ca0ea495170a52d41d45504d1c6c68578839a6b28aa9351ae334ca96d1469e88e88f96a5947192d14e654474fb1ae45c5290b2548708f30c4911d19a2bc8b8ed2ba1545e8db24a1c8aa8494798621148b8cd2ecad866875312b28bf0cd22c4952707a2ca5285dada1767284d8a5186474e31550ea2950b09294a76892832254ad))))))
(br 174
(k 0 0 0x0)
(br 212
(br 20
(k 9 32 0xca4d45388f136684698d724e434ea9a51d4ce99506b8af1044d852d351da46c4794a61493aea1762f46598511eaa81ae52a6a554474cb03a2cc4d9bd12623c5e89a98a1141d43d5a417e3146b8fb14e114b48ea0ea3085a185294ceb322aa49c1e975634be85789fb4a2cc9984d1a60f55913516a908d2a7a24a314554cb17e22e4d89a9b60971163a8bf47449d851263b49e81de3aa3a4ec8b8c324e2dc1283532a23c7693327a3155921e5f45517511b25d6d0bb0b485d9f68e8a722e6255534a4841553d13d16e16c128411962427984587a19c8682d08a594c4875302294af11d34aac86b8b71941049a92721a2bc9096a4a83a92124a554e51351751031e632c77a4a2eaaaa3a22cc485292553c4d45bac61a6518aaa260ca294b51752d23952112549c14ac2b3226a29447845146b685a52507a1687788eaaa5d47290b24e3141696d2ca17c31487276ac80e8c6a4a4bc0c82d06123aaa9362ea5945195518a242b6a7a4080c45523a254938e50ca4f4ad0928d713629c59893332434c282cc5d554b683d17a2b44aa3a6842293d2640c50ea9e91b31260416a49a6a408250820ca5285d16d2641d4551351844d4e522e2b4cd)
(k 9 32 0x16930a59ca790b18547c294a78c35fc24ac0a8e43c5989998523e53c1e8bf35c27e9d94b24ec485ab3a2764986b93509147c5d5271253ec1758f2ce4cc9b84507a694c2aca052ad219c5a8b74d59513516a53d7d15a32a5a49506544c08747c6ba4a59c7d96f12624ac28b32fa2b44aa3a30227e33c5e89b2448987315a1fc1fcbb23a0ce45893a2e61c8d8d316a2344a8931b424a56c9b93f29e2dc858a52ca9a94b3941b42ec2ae2b53f26e1465a8ea9284756916a654610bf1869a90b11f1f626c3bd3f2ae28c5a93517a4888595b43c4748792a05f8ea8ea36aa88f90324e624cd08d88f8e649c3ec9f15529cbd98104532c49d4f4d4b291734ab681764aaaa768146ba91306d5544dd1d6044d4951b630c4698532a294b691b24e3350d0a516aac84898128e4bc9d97533a554555892dac684a8c698a554878ed12229ca793b1869e85a42cd274d43a8c531a43cb593330a594ca91727e674868b513553c8981d44aa7a53cb692711a294ba99d21a7355916935c474e56641465a93d35a6d4be9a526a5b45f9371660f62e86513e2544f5650b521c0346693635c1148694a2b46145683688a728ac8ac98a2dc698d72daaa836986075434779892fa49c3d8d30da1944696d2ca23e33c3a9332ca5547785d20e9a93d1462b49105d8d319a4d45288a27a468d70f61d45f89b1ca1945505aaca5d51d0ef13d34c5aca509e9a66b94f1261b65d88f89532c28c5d8da12a338b513d11d5a53309992a8b8698ea0af5b49a99e09b32cb283aaaa4d428ccf24411f554911ca2545b96526a49c53c6716a29c6b8cb2fc1ec2e9551e62dc368cb27a474628e5146618c215e35c2bd6d23a16e314a50bb1c68b85a8af2fc234d309130c314468da16a245273b539))
(br 168
(k 8 26 0xcf1767d9750bd17eaa87da7617e0f4ed18a4d40aa5541b976314299ae49c5781551324e4ec369350ca2e8d31466343148d0d70ba5283684921a314c30a50d730c1489f30a194e50ad3343943b4255951b425ca529c23a4a8e50aa314c294d26a435330cd11a2687d86d11a48cc293314e49cc68c321a594268619ca3344f4651142542551d20e28c6798519a3cc6192729a5a88988e88f8ce17e938a52d447ca71811145accd08699a294698352aa4745f84a0ce5bcd70a74b40a45a867ad6534aba8612329d3d0b1a5a302475430ce06712a26ca18a689a6626665487a761850975bc4587f2261eccd19d474475433ec75)
(k 9 30 0x4fc4dc9190f1f647c5bac62bc8d9a51ca434494ad91f25646d750958ea6688e92a0d716326c6191728e30a9a8bf59485a5a21a9d81493f67426a4a89122e3b56d11d2da56848afa0a52545a93311f4943a8cd1ae5f46289b15a3b45506b90319e46c878e320eb284fd6523a968b72163bc698551ca3145a89519a4ecce8da08e9de4888395f1745b8e51e617e8f90b19546c1484518a4d43146b92a0da3b42296543c34c3b4c329c24a154ba8d34fc1e90f2164b45e8ea0fe0ea96a2e1762bc6d96aaa89d91a14b125474a199d15536c912ea1b6c28ce8ed07560cd709143430d1713f3bc35c35c751c630c418b52bc45cc51852ae40c8d90f1863148b8fb3345984953f13e3348795a33a20645c65a4a4689991d2dc3b48badaa681d4bd90d09690b1f69d94b604bb87f26aaa999175614be9bd12d286b28a1a0646c0f323e36c128b7494de90d5952709d9630fe46d5515417e9a8c355c4ac838bb22e1cd244398cb4d4aa90d1da1fd6d0b2a5a49c35ca72545d433d2d33449c2ea6195517e9296a2768789d81d5551666742289b4b4ab8cd2dac68ba91ac483cdb52b5552ca48ca98b72162348f9574fc9b98507f4ccb1845c753344cc5556330e2dc8f95324659d9d166c089fb322aa17e3347543429a394aab024ac7799519a2d4c69072464bcccafa0bf147244778e321647c998b760446a962542fd1b10723eb692714a8993d))))))))))
(br 80
(br 132
(br 158
(k 9 34 0x43c479b6264818fb26e41cb689d1c629c438b715f2ac578b317a60c539632564b42d9761ec768b303d2ac9d89910e1ccab84c94615e4588f92e21e47d0b0ab2441ccbd0b71b447c9d254132538bb0d70feb28871072ac598ad2da2f45b98e0e6978558b717a40c638e35d415e5592f1762f49b8b313a2dc9b096b0638cc30bd15e1743f99e1ae18e3a91a0cb4bca388399e35c998fb1072ecc28c317a4dc5b8b3216698558d303aa064b469883aca6786b9b627454ca78db2965b834cd71862bc6389916632d130cb03b36c278913325251f05b9f615b704d329c4bc6b91f50d25034ccf95658cba95729e9793b26e20e928970d720c2e8ba9373b48782e8d733c34c4bd1327e1545d9490d2afa5b9372da614b290f4e438c67a8e5542546b85590e33c2ec9d0e616e4b85d0d73b42dcaf47c31c5d8d30aa2dc8393719e23e87889a8e0e62597a19e21c538d713a5ec8786792e084aa8bb2e651c2ea5619e35c2e88716e23c518bd30cc5)
(br 142
(k 7 27 0x4cd2f51c5689b24e4eca78ef2b64fc5854b286928679465b4498bc92a46c184b2a721f68f90f06daf2ac87789c8c27182ed255343bc818e35545a8678af19631c9d8a397653cc28aca664fca694324e48c534d70cf36c5352d2361f69c8a78cf1b650d0f0bb5542bc6590f2669b825487a664e49f9275943ec5e4ef2aa35d1f0c71b61b65d83199e1b4e31d44acb096d2d21845b8d72ca0f435d1f2364b4ed)
(br 146
(k 8 23 0x5596513b19e65867a8e2b45a86296e266315230c535c28cc31490ce57cb289794f48c618b1a565d89986bade8f89d0cf0cb34c3988b2ca2744b84890e19e8f8c70a74b4b719658c958911564b4568b313a31ca69654cc518a38a515630c679632ca534bb3ec10719c6ba664b4c48871a68189994d12d4dcbab0a13335c8f9b618a2ca4cccf18e29c978b2b0a5bc6d94723e938a392b1462ac5994d0bb1465ecd31474ec3ed1f30a36cef1551034bc35cdb2965948fa860bb31c6d8cb1a630ca5831d5d29ea385d8d318626d9b2fa1635e4b498a2d2ba819d0728634c4895b296132a3aca07d98a9fb622b69586293a5341763150718e50c3154f17347c5692b4cc20e698af15a30c658b71322cca78db1de31cab92758513)
(br 150
(k 7 22 0x594cf2bc3999d09a30cc896d0c35542945515a22c5e8450cb2545b8978719b65d8938bd55c33c53c8397626ca19270992dc598c30952f42695715a1c65284bca51b62f4d309522c2445d8aa2d8978af16622cda89f186264558bd12629c5d8cf3424cc3ecdb20e6384a93a0a1aca3a94b12a3684889528619eb289933a5b45696b2aa0962752b26e2cca3)
(k 9 36 0x2d51b09b20e34c50d273123ed650911cabe841ca1af22bcaf8b713a3bc5a52734a8985e51309d3955922e226594ed14d1274ed752560db4ac878612ca3bca387692b2ec638c31322dc8b91355446c3b4395270ed44caa83aad20ea8b86193aa692b23e9b84f89b29e1acc297d2ea46c938ab08f14640ced2562f4469333140ba554998db2fa16a93af2314d09892ea6a4c883152759455455a3e1da958bd52c1d41da52c468d722e42d3716a728ea1744bb321ec9388d0c2274678a30a346cc29af0cf5653307521e6d889a7e22e3bc6788724e264308c32165e844ce524e6981965a8ab0ba2747511a184550755a45e4c6a7607a3945aaaaa68c52565d5610578a7146094ea8b3554245a50bb2d44e895aea1548d8e50c622e999271562345e92a0ab3946da460c308d1746386319e2ac4089117a535491b617a4a91315a1b42a9b534227430d6517612a3942aa46b6850d1f13a45cd08ed36a23eb289f9b6276778fb30a292ba91357409a7297913a978a517313711714e43c598ef1ae27c45c750d68faaa15559549043a3e5957511a0e55957d11f56c1d41b4a35745956d08f90e30c6b92b24e5b58d17a20e0eaae99e24e3bc5a93f29e45c4999d2da5549ba9a23e5d85588f8aaaca8b85556567448d5b0c5644595530c54ec176b2aba2aa47d8d17a5351315d13753547149113534535854cc18e629650c747c1ed6d1ae2b45d86194651c318bd2660ea678ba1760a5674185852ea7284fa5649c5956d23651c999030a51543688b1222d4778fb1662f49511f1ca57c999271a626c6783a9de16a35c9f93b1a626dc915553447d2b11a154a79b60ea97853c8f93b2aeae9430ba5f4e093316a6a42359d28e52c6289568539)))))
(br 142
(br 118
(k 8 25 0xb709140c618a714a16e908979b61867181b4d34dc26c5a9f6294b59532c64f4a38ad2ae2ed2f2bc6949793d44c5bc429ae2264f45aaca1252b2698e31222d46189799e55ca79034cc33c8b12f0952e26b8851864845292b16a53c2b45d8c340cc49694fc1766b857aea2d523095ab22ca9b98524696895a4e0fb33c214b71465ac5d92f12e5d434ca534a1f65a90d25644c9f96d46c2dc6b8ad1662ec519631c62445a95714e4b49585b8db46d550ac8319169b8594568a711a428b712a9e8cb9ae15e5296b0a74fca78bb23634aaaa1e1962341349f9132dc568a513335d1f)
(br 158
(k 8 19 0x8a30c55c8b50cc34fc4bd630af4942556f0c719c1b5392ecc682dc955d42dc850fb09b19c578eaab96d28636cbc8d719658c12a9c9761b63cd3f0a74942654b26a8f89f8b198e43c568b30bb30c4d88996e2f53306b8659f621c5796e2cc618bd0ab31cd316508529c8190f31a26c5b95517a14e61ab21760c740caf12210a6189a8bb43c31ca707f4dc43c9b16e13730cd319b0ce5652f05d1464bc818951ae9982445992a16e9289b26a0ba699210631662dc850a3a4a5658d0ab17a4582bd2b2724ed753ec17643cb726a8f85521c599210f62ac5b8a731a4e44c98503d8722bc3888b15631c9290a1a4ca8bd6b4cf14b19e30c5387f16524633cd295526a9b92b1e62ec31d032662ea4d52f0b72668f9c632e35c31c91266272978c3a1e1e624487a7e0eaaa82ec9522c5545ba260ea2ec5996d16e22c5e80d11ad28639360411b4c317510f55490923272254998aa63493)
(br 58
(k 8 23 0x226226b098e26a3b881a4e3cc4ecef256126568539a66346da26294bb94721e25c35c5698e2d4348a70d71ec4f8f312232c0e2779a65d8778a718e32c6997a0ab1fc4b90f14a1c4938ef1a624c5e90e0d74cc639361f628e35cbb10a114b78c714e26447cb51b626caf0bb15a18e5e8a1a3e10e9384f8ab2bc658339327188787f12f25c4288313649c778d328624c494bb0af2de24ca193f36c12a36cbb4cc2ae35c498ef2862ac319353ed2106b1061dcb51251f62684889f95e1a4499431766385a8bb23e43c8d8e31324cca30d31464d42d86d27e24c4c88515631c7794e12a6d4bd07d95e47c938f32860fe5a8831794fc498c71de29c5189b21ccf)
(br 48
(k 9 28 0x5ba962aa519b534a5acca98514a29c428e50a317a554bd8e52d62952d1554bc5a8aa87d9462d4678db5c409536d8526a51cd4a722aa3bca18e516a8986789ca3e3eca59550f34b41dd6714b51c56c8fa26b296e4a8c624c6188d0c3154614851ca26a5a831ad247c21a9cad61344bc8f94a18ece8b49855c489877aaa595750718ef21e53cb393f2f657c5954313f47d5539a1c6ce8cf02aae20eeb288d14a25ab392b132c29b572452c33cfb1de50cb891305aa3e9f8bb30a40c959a516551d2505d2ea2d4a3a9a18655438cfb13253422ce51654943949316a4d8b185c5632ca9c89c94a30c6b8b4b52154394d327e2ca1b45a8e536a6952525a99836c71965146d0953296294b58bb33624cda91321e26eaa93317521a48c5a8fb20644cb394b2666d492a8e50ca6ac248409da4a67820a8e0bb4953312126ea6861a961de89853a1a14a49ac221a9c833c3bd2565cce8bb2da19e86842b0a14e528869262663bd130b71de8f8cb96149c770af8c4a4a2427792f24eb091f4ac33c5352514d2ec9b16114a69433d851ca4cc3946723e24ce317124259449d6d1894ad2d6343cc3cc5d8a60bb12a5289926e174438f31dc174d30b726c2ecdb13722661889a9a0455349696d0bb16ab284387759c6185a9461de4a85a94f0b50ec729432da4fd211562c25349933c584a68e521e5949f8532aa4cca192611a29c93933122392a68aaa5a242918730ba30c4ec89aea2c2534fb0d3294e31252666148788d2da3bc718cf47d79)
(k 8 27 0x2a8b70852bc5192f2263bc659c616eaa8e51652d44cc31d1f24c46925049a666b8429a6186c68244468c331a4b45183d5e4908412ec3944bc599a647c0c8cb16a31c5d82d0c653830a42ab247cb49252da35c1756125a0b24b49d93f25e35c619950535d43b92523ecb82c9ca10a4d8618b51545d99e0b521c6917a7184514e47c899552ca2942dcd70d224c0c873122165214558a719e2343489331c2cc8b04299e24c5d04587a5d8929961c6494ad0914d42ec2acd718e1ca5b8e315a1cc2ac851223683697a0e32149a8a514e36c6349330c3944288705a5d4aa8d9a3e2a89a0451a43ccb506a5e43892b1c62b45e89914a23438c5d8aa08895)))))
(br 137
(br 144
(k 8 27 0x1554f422e398af11722c154fb04e8c51cd251660d7154c32de0e630cbb0bcaaa5a85e9332162d5611d55f3143d92b1b635cba93b11f2bc698629862f45d99d1666349f14b48d95055a9a274c69bd2aa164468f31b62f4ba92319653ce51331769c85a84a50c1863bcb5821d6f0da1cd4f0a1a9a8b98a18ac68778af2756d16d16a16ed483098a7683499d2da4f4aa93924aae80aa5e4ad98a635551551d448cdaaba3ecca885056916858ae917126214d291b4cc0c2bc96a2ba4dd6d0b713f35ced0ed23e40c7d9271e620e6b95d5d4729392940c515e56cb5674698e50aa6a4bc81d59d2e234c2c8552f2395b531a2f2ba85bd4d25642c7786d31a5e49b91f2bab68ceafa2144a89594a08b53c4dc77af218ac3883b2a12a498752d618a8b93923e055214215370d21d4e355559)
(br 141
(k 5 17 0x16e9c98a30caf0da47c1a4b51ca1792bc6992216aae84591f2ec5b49d266136a188f92625c76961)
(br 146
(k 8 19 0x2de5d8d723e3bca59570c740c93835c6d0c534c778e5069a7a4ec8f95512352c550ab40c1ae558b72f6434598b098e998838c31ae49c519e60d29998a554b088715a674b28338da47c5993eca8ad88198a3bc598d318e1764892b24e8b8af9b62643a24f4b994f244598ad2f62648f90711a57c628db16e7689e88723e275431fc5d8f31f66347792717930c2ed572c62cc3b5610939862ec5996116c51cc71655742ec5995718a3cc938ed47c818939431a6315330bb2d4a5)
(k 9 30 0x2fe6290d24e5745ccb54ccb793b216186b3862a5616a7694f28e33a9b98d33250c176488932e63629b94331abc827ebc9ca58c458c315e4347685aa4e2749d85aa561c64289994f2b61ca9b8f32e638c86857a5622e9d94712b20ec682d527296635793142d4959deac88b86391725699ae21594cc5b98d1c634cae8d71de42c9d9690b522e9592758451c5651719b5e4b78932765c5750ada56644b889bab26d4b79432f258d550612ba1cc4595518613f53c4c8c32ba55c30d4b1661da5b8a792a14d315331a41fc9990a07f57cae9556f4a18628bb1e651ce283f9363ec918af18653cda9552baac85d8bd2b212a578c72453d03a91f4cc918ed1160d21fcd715a2bc2ec56a0e21431cc313213aa6835234a7aa38488c350c2bc5b9594dc275171333944dd271912d445d5559449c959272d258cd697153495a8e244b286d13a42c499431462565596115a5549d8b31962ecae89524647d6d14a12f31c2dcb285ba7a14aa185a9e62f43aa3e49c5b4ef18634c27a434b38e517a8f90715527a9788b9a63bc45cd716d26c1cab68fb48c618a796d49c56d2b13d2b29986188b2ca5298a1162d48b9532ae60c6989ea8e56c4f5332562aa728aa90759447c8b95720626c7dada19d314ae8b316a30d232ec3144cce528e28eb68612ea1dc53cbb15a554b292b27aa685ed3307547ca38a1a7a266468aa92f34c939220c715a8b832cd32649e86991629a9389b8912564bc4f9272665e893ada116c6843843916116528b714614a99843a8e14c2dc730a52bcc50bd18e22e628853bc5349b9232ba4ccc338d39))))
(br 107
(br 182
(k 7 24 0x18a2ea25a9e87d926264951865344395d0f35546851716739459c638d3186528a69da30cc50fe48c4389f15624c4781692a1562a86294a5547995d23e45c538ad0bb18a254ed061a6a3142a8ad1b432ce548425458ccb1de1de5d9030cf3ec4d4c70722b4aa98d1863b4db09e92a19e628ab1de1dc184992ba1567d8168c605a0288f12605a5d8168321227689b01ca1e4b4919ca2b4a3)
(k 9 30 0x4d42cc65d2353c4f51f2aa4ec798e50bb45c81897a1e36c30c6d91613b4f44f56314e30cd291f1e611e7d861a1e40c9b9671b63686192e0da3f851cb713624cc58e5186174c691719e4ec76a421b64bc8b92d1ca484c7097a6a4846d8cf3bc5549a9a619e48c6289187da7a4a8368e625e4f8390db2c61b65d8cf1d42ac8b90f1164ac4f8b19f640c568f30951fc1d4639b618a9d86d88530c10327caf12e4ec558bb186678aa1b61fc34c4598a76858d3d0db1d565654394654c715a34c598ed14e438b292f06918e9a92d06934c568b30ba30c254ed29a24a40c8792f20e3bc9b9532b651ca194f23e6f49c935485271462c640c8b93b1e60c22ac9289a9461563489aa7a0340d88b16609750c879391ec1c53b33c1ec7f0ab29c4f45591a13f33cef0ef21c5687d85d9563bcc712f14e2ac5993b1163bc4a9651da4f87689525e48c5691f166938769a614e19e5197722e27c878ef17549c5d8ad0d236c2ec5513d4d429d6530c2140ce9a84da5a6785d91a22c34c468851ec49d1713322e7285390e22e2ec7f08faca4f89ea7621e4b4ed0db5541a476986d483d83a877ac65183a8ba29c8b8ad10e30c5992614e2ec594cf0a32cc7687f06d99e3b5270ed21c27cd30cf15a3b4c36549106292a3b44b8911862eca1aba4ac4f85512629c7692326e55c8791f2666549f8af34a28e57440d4f1e629d5506194f574aa92e1da57429d55246ba85d9554b45753915539439447c9994f315350ed21521135057a4a3b44ba4293847c42a424d49c95525a5d407e5da8e684b298e1a609341c6994728648c7288112a29c41d2b15d24a7d91f14f3bcbb02e9764b8850bb24645cc712549c2ed0f4bca5))
(br 147
(k 9 25 0xb28b50db20613e678f31a638c2e9650c52ca5b4695344ac90aea19e7786da1a107394868d34e42f463a5a18a9285653915b4952f07516a2649286128c2da2f4518b365c29c6316a1542d44c8b316e31c5e8d31c62de2ab2a13a9686291625a26829d6d116bc8629da32e8b94304e8d22148f018d2b1b65a975149594968599a611e8b8538cf3bc2d4c70b547d5909f4948714712d107484b392f22e2accf12134c33ca308f43c598c71251566550316d24634c8191b16e2cc779b6047a9e349c60d241c718ad24223cb592d16d314ed10f08541c5591f103314798b70d323c638ef10d45c36c5512b1e648c6392d0c62cc6d8e322d592bc29618a5956d13a9a851ad62de9088f22e50c5b43625bc719376548724250c51a9a13e18a23c5b96a41c719650b217a38890ada28c36ab248c5644dc95ada634a1a7225605a51851a6a27d0d11b2063b4859b625627c9ca5a26656c6d8a314e2b44e879aca9282d55937a494408a73524e44e965117434518b32362648530c4cca489d2f23944cc53aca0e336d0d0db53c29c871352542cc9f04fa5641c7790d2ca5a8ad1a1087296a697a0c729c4389f1562cc6d4bd4b410e6986d96a2983d89a99e28c4f8bd22c19e5e8e335229c8f8ad21a1c6bc9da10e3cc7790328e47c768ad4944d45197914e2ca4a8ed5b434ab4892a923cd650ee1c499ab236c0e50b14e0b43686913a2b4534ac96a1b6d48428ed654b69390b3a0e9a8a692516a38c351792da26a4e92515433cbd30c910a5a4a3bca393316a2cc9784b9c630ca1861a5a15b30c639615b431c9294e12d4bd3908747c2d43cd2548440ced0e31a6216639215642da96897a1a5e848935254a5)
(br 97
(k 9 31 0xb793d26e19ea58819265b49c90b28613a13d31ce32064fc698931763b44f89a99e19e3bc83a4a9689ea6618a3bd232362941ac33cef1a656c99a2e2364d50f0c52da4ac7989f2d24e4ae82bd0f1c61dc4dca19391763bccf13e9a92d2ea2b42bc850ed2942954712b4fc5d4c70cf4942751748426a678c710f32c839750ee2d4478a1a4a518878ef36c4849ba4228cbc8bb2863664ad3f206aa8c727624416e4dd212d4ab84acba955534ed0b543c43ca5a92242b682592b45c3153312b12b21c5b52112228c9d12b434ae8aea4602e8aaaaa5a27e4b41c4c521a244a513f079a8e33cab93352c2aca317643cce923594554b28a696a2ea919b620e18a8b871a5631c818a717643ca38db2ba48c969334e40e315418e38c8511e2f65db064acb6a5a55c6795d16650c2150f266274629234f55908195933c7791728e2ec42c9e8ed28e27a8385b21c564b718e09a9223bc6714b10e3156f0fb50c21d17176928488578aa20e8589b0be33ca18ac9de6744942d13e2044f4bd16626421c692da2969aa5a18e19e12d24a6995e2cd3d216352ab8b513e1da49434d2d28642c8710751c4ad351375b452c959de10e495171744ac6391729426a9e88b8b510e4dca995910b554b58d62da76979306574cd8a528e5950f04959d16643a462163cc718cf1664ac9a939246998244cf2861f687a3620e494ae9572ca2b4769471071de969232d61de859331253cc48c76a1e155314858b746c5d8810bd0642dcb528c4b43bd4d0bca0e43c96879a6eaa85b9591b4294690c52742aa628a6a0e5e4b5083aeaae8628155552ea2ea839470bebd8a718e32acb8252de2cc24d0b2da9e88790b26651cb791b19e4b4a689d2ba1a476a8621e2eca18cf1de5bc5289f3124e496a6a18e22e838a31e632c5a9030552746787b15e92a42246534958991264e49d94325a27c778770ef29c2dcbb24a4cc8d903086a16638e336d63)
(k 9 27 0x16e719231ca51c3090f0e52ec48c670c740c22cf313a46c38d2b12b4bc4bc910e336c36c9e94e28e4c8638db4945d4979da14a274b30c50f32dcb50db1da96858c2e9e618a7189f8c548c818aaa3627a5392b17649423e349da1f64945d8a71da48847c8724248d071754bc3b4b6a5a658484c71f63bc9b92f14e274968b31da8b89284e4f32069a89aa5e46c3495908b12a21c55883314564ab97645c18d2d12f0f336c9b07da9a1369e8bb24a4d5210bb0799f6ac9352dc23e7991b1b64d49b8a72069f99e1a638c27c4c8e308f93d14660c4cb2e7db3623c3188b2aa5ac1544ea4a26e18a339da19e2347985a04fa6a53c8d9211decb88d1160ce3ed3f0c6208bb0ab2b638c7691b2463cc838631de9689e9b61961566287d96b38c7689f99e23e3ecf35bc23e40c56cfb314468bb1213b4bc87da5e27452d2327a1a696ab21de31c2accf1a6246b7867ab626456a2e1c618a4d4bb0873cc4884d1da1c64ac7d9791173b4859331e66989915a22e5988516a1f64d434d3324642c1d5211334b44b45550b5e43bcbb133494c72953b)))))))
(br 76
(br 102
(br 133
(k 9 37 0x4b4255370128d62dc2f84293e26e9f8c75e4c89714b42dc56a9a26a9989bac215ace893a8230255c3fa86286b190959404a83a9e2869192f04dc6b5358d12d26a21499909246da82552d0d452c4b4616844b44b4978c27d89792610f6852b14116d01a92b107594bf2ea2c8a1ac236c43cb713f3ec29ce54d4a68a695a2149d0b6a6a184a698d5746140dca3037254528fb1b627e5589a98e26a728aeb1a5e4574638a52b442a3e14324ea6a260a314e2acb18db16e53c028150da29408a6a1c44d97909d5844297112a634a08cb2ba31d0d01a65f8b396e29458c6b4d4b89612748691f0da1744a8db136214bc94d19631cc68ad4645342f2a68c24244591f21a2fc4a9352d40ab3ccbf0cb31cb185f94e17ebb863a121e6b5863a4e44c31d4d1270c74b45f91f23256831d352f2464a085faca5285f838a6a678a191f29e44c8c9b62e2604c896a13b2c69a8fb34c7507994324616c9d96314630a999964ac9a88508696e53cdb14a0b73ccab11f3ec2dd2f1330cb3cd070db274968a693525a394c30db1631133ccb725a9385586595a3a861a061812d450ca713616a254b70ea6788385b9964ac29cc334c44c5392616a49c979432da6b42e8a525a59447d3515a1a640d7b1271a63829a8c310e2c879ad211640c952fd5112b0cb0b758c79a7e6146985f85918c5b56b09544c43cdb0b73ec28e44c9d8ea2fcc70c712a504a898506e2745186327644c850b0a565449192d12d4fc4fd7521244cc30f30b7196b28db11331c1a94d2b53d)
(br 103
(k 8 20 0x7f13615e1363a84d9ae1b85f9860750dca705f86e228728772743681bb5a0ab0dc5f92a1a64189a8d31ca2552707523c26c878fb31cd71e634c119ad1363946d90f20e2ac25c02c952bc2ac831f623c6386d1c429e8d89b93d3cc8b8d321258c41c8523a43c7d96e1195448d9630af1d484879a3a5a8b521e5f8b51e63f91e4f43685910a0ac4e86993e35c4d4a70f32bc2bc7987521e4d83f8a0a0627c5f92d1564a85950321e7287d98e3ec878e518625caf0ea45ca18d32662443688f13a20c2acc717e3888781857911d4f4f321a274538d32322d4559172dd3f)
(k 9 26 0x10f1ae4990f2dc3984990a49c2dcc311a34c8385b8ad21e5286b92e9988718e10a2064a8c318e6144683514a5589f04a96e31ca192b10630c4d93724e41caf89f28cba816e9798527646495a6643ca790326e49c8388718e27d3502acd714a4342793525e45c434c71464988f24e234838d313e3a840c65a1e0ea3949a94331c30c87ab61f6a892f0cb2dc25e5b9a62063ec9a92d0e627a5195112e34c5590d35c46455a561ae1f66390323a11e5b87296343c395090fb29441cc313a12d41cd308d06d2dc954cc57c6992b0d74d4a88b736c41c26661a069385b90f46c236999030fb31d1729c15151c5693925a16c7d865a0e30c9388198e36c34c9723625a8b94e44ca690d2bc32c28e4e89323645cd31653cc8988f0ba4346b8a52fc2a22bc3f8cb24c2b4db0a343c1fcfb18e1b69386ba3223427a7d89324e464a70cb4d48d86ba2e0a78fe5588b2a65dc9d92715e58ca18d714621c8ba0e15a4e81fd1325632cbf0971331024989a92a32c7286553f13f4749e88512a4d49c93314f2ac5196d0a343c7f0af15a6d85791a49cf30db29e424118ab1262bc4b82ac7f2b427e49c568e514aa091615a4e8358952fca5827e79a7a4343995d1ca25c8e9092c652ccb0bf2268d8c70951e62149a9f629c8c886a2e1e646c6d8fb13a878c18fb27a0dd072dd1f13523e4744d5a505b8db2ba5051f5442ba8f86b2823a88fa7217e9389ab2226c36d4d07f464b5)))
(br 82
(br 118
(k 7 24 0x6b92f21a0c42d8af2165b94f25613c4d90714643c8184092b1654648e99111d2bc40c71a4a13a86869aba17b34d2d0a32cc1fc5b8af12eab90f2fc34cfb15a29e2065f88724e5b4ae9190712445690921e474c70d30b744c519160af35c950568bf544bd0b717e47c7d8250bf35c3481a9661ac428a715a23c4188b15e04a488950ca7041e8494e43ecb5)
(k 9 31 0x4bd5111e40c9a90d2564644fd2d2ca31cbf24e18e53a164743cc4a85721e6344993b23a3945388513a48c8488b1de8f80873cc7f2461cc4b85f1de29d1f116214359032bc126274bf29e4749387322e22c2fcaf12a2145396608f9465f96e13628c4ecbd92d2ae0d65187f21a2bcbf0f346c9c92324a45cb290705fa169391d11944c44cc730c1ac25c0448f0d63893a13a1e82d8ca4e4568b29225f84e831986778490e621445818cbf23a3089b09d2dc0c25f90222e728498c315648c798ef22e18c8589b0f61244288b0e629c5b8e52cc12e474b093502212c9c84d8b3394848c20a45686531c2b4950c70bf094598ab1022140e29290d26a5549c87323a3089b28ce30639c64bc4d8ad12a1ac539f609da322f20ca79aa21dea08c742c7d9612d429c0ee42d132064ec4d4929550f64e4939c61ac24c719de23e4a841a9e29640c719392e24fc938c612657850ce347424e7191d29cbf1160a338c3395120e29c2789118e42cab13618e56847cc71565a8859f63a84989b1864d4418b31c65445b89d13f1ac28cf314e255330a702e8fe23c2783d98e5f89b14b4cc23d3b0bf2747d821c5f9c6274b306397e48c2fd072321fc575131f625659a161665585f84394e2cc5b95e07f44c4985d10b2fc8b8c715e48c7798610b28649c8397e26ca334c0fe4acbf10a43c9189709331c818fb1de26c598a713334c0fe43c4d8ef2c622c59926619ae042c71684ae89707a48d4117505b17e308950610f40d4490b722c4baa22d41c65fa720c24753317523a328308950940e2aab520c2868a884ed0b24d2d032ac2e08aa94e0928c8853220a4bd))
(br 94
(k 9 32 0x2c27290d07285199e34c47c2367793b16e4bc819811ca4fc678f3186ba8fb2bc3bc9f8631ca5aaa26446453d2267292d2664bcc68bf3623eccc9392d2674869b53921ccc897527ad298547415e9e8b56a421ea8b4229a0a74749991f29a19e5aaa24b4c8857a7a0a74f4c891f23ad4a1202c87112ea88a7232088918b501a0f41694d37a30941119604535a511d12ce4830b426d42bd2d1860c4ae86d02bc678a30f4228a7544978ad11e6d43692d3227287293d014868368b563595010e8e8a329e44d51322728088729091857518e23a5a82926c186a88e30fe1cc190b53b4038c4f92b27e4b45a92a8e95e4f4b090f2066044d8a71e625c69aa2684c690b186064728ed554394911a927a06526647c610b30d628c3288b20631c5b8d31364cd3d09b27a47d4b06b18c6793f47426c72a5e0d62e8b08c310ec88186598cf0ba53c4d93b4f40512f0a424430d3d20c2669e8b321a72485a2611d4f5190579194f5b5059a7ad085791925420ced11d60485)
(br 90
(k 8 27 0x18e2fc83a3e36c679631060b44a86509323229a8e8b296e4d433d6118444d9508f8ba10e67856922c088983599e36c438bf2ee58cc327619e31aa08db32a4349a83fa9a4e4b0a4e23a4d4ef0c611e4d8a68a6861aaa3093542c1860eb42033d1f474938c32263528585f8fe6f5650bf65460491136186184488b3136635331a4494b0a120e64744bd6111f12236d130cb5e42b42913326c32ca309b2322b41485f2fc2123bcb18cf23228d1f17e1ac3189b2bc750bf11d1e6679071b60fe9985f01299e618578ea19e2ce6190933a6149a90d2ba5544785f0ea44c579de18c4d90b5441f65545fa3a5340a4cf11d53c33d511614ec17e8e94d44c36d271515e41a50b2ba0d28c88c922768494bf06d584348b08c64d447d190cf2dc7685fa165449d)
(br 74
(k 5 23 0x11f1fc338d71260871961e8b243c358772ae2342895e474d28a70da26c3992d26642c3a8ed)
(br 66
(k 5 10 0x96986b18b323e51c9791349444c969412cac094f1ca16e0dccf)
(br 78
(k 9 30 0xef0518452cccf0b329c2bd4f091194979092ca21c35834d2713e23c848ca3bc3f92216c0893b0650b2b2e4890e0c6259b11262ce978a18be16657893a1a0b60a831092879a6aa789f1a618c53c1909f654188052761a853d2514643c0881d0ce17c458579661a4359ad32a06c1885a24a7689598128e3cc6993b12623c458831022cc5191324a424452fc26a34c51a4e44c5982d0e20d44f87315e5b8244cf2a24d4b693b14644c5588792716e1ac8996620ce51252b449c42c7197527a24a578cf22e5984882a2dc9f965039843c915953d24e5380e65945949433c7783521248ca68ca0c64f81a95e0f4870b344c65c9d90902a26a388b2aea28689835a4a0ca2f87f0af434498810625f85385385390e1cc408b22566d9130690f65983510622838c778b64cc409030ef2441956517e36cb683102a0d4ad019d251a4b69750da14e494579221225f8929b619ebe81510943c8f05b8d606a4191307a06c5f8050622b43485f8a716e25c9187f2ca21c6d84a168598a725645c578479c6266928848b32dc36d430a733c45d13394125424a71f60544083d0c24349d91308a0e2329466181fc3190b20650c478970d634c4982c90d15618c87a76204244a3a2622c1c49f2fc50c458af1f61ac319463944187315a42475)
(k 8 27 0x11a4744dac65dca798132a424938ef0c338c49c3a90906d6545398e24e1e8494e32bc59825d3d2dc2f29e9410c7122b28af0cb63459a3e1ae47cdb02e9220d46b8652125f840d2524e1d44f50925a10324e425250ea1149694e2cc5b8db61423aa189b1862dc5792609330c838bf29e49d0b02bda518e52c7189b24e928db1790c45f87523622c5b99537a4240695d06a7695107519642c979570f61c4970a252c7310e6341686392226c968a707f2bc31c351b60ea3b4bf1650f4598b296e12261aaa18623e23e1294d544598f31b635c9997907f31c244a7322116ca92f39423e31c9e91d09322c18e9e9c61144f497594c68af2aa1fc848388590ba1cca591b0da22c8e8c354421616811672996a893d0ba088728e32cc25a4897e3b56d))))))))
(br 72
(br 140
(br 102
(k 8 23 0x1564b97639440c8f05d47c29867a0e19e538ad0ab10e2d4bf05399e4cc930ca44c2acc70bb166698850651766b86b8e510e27a53872b1a574a78750a75d4a6826949069574b536c16a22c5386510a3a93e23e1ae728bb45c174ba93d026ab229c8b92313e524e530c34c618612d25b49191b22e44c8791f0bb35ca50b1a7a36c5d86121a53c3885d13e294ae84aad2624638b316a30d350458bf4d428cc314a0e647869a2e0c342d7510329c24d2315a4349d)
(br 90
(k 8 28 0x4ed4b2ce23cd4985312604a194f13a6782963599eb289da3e0b3534268c3276624c093f14e6d8bb2663bc5d50b0db58c286678938af13aa688511e26a538bb1662ce8f8ad21c5957116513a50c868a5ac62f432c79a3e5345385390d36c6353317624e4d84ea9ea486949aaca4a893a5e23a4cd130638f31de8994b1b65d44d50b2925dca78a719e47d5d0cca9a5c48996503a4bc4a9da07b40c23cc31362ac43cdb1654ccce8931332ec9792b1da1da8992309b98644d0b10345c2fd6707698e50c8506da9a104b30cf6144bd7521a087065474cf0e52fc479872c621ea697515e21659917176434f314313344c9f8bf19e4bd5d10f2ca614c693327e4ecba90b22e5751f13b3bd59)
(k 9 40 0xbb22631ca58710fe41c1aa4a3948190b2ce26c8e9271de38c6d90d23e23cab10b1942e82ec7691f0ba42c838f31de45c4e95a408af0d207294d0aa474cb2b49330a5d4699350b295e22c9181ae898af18e9292d20645c41c4394e46c29cf308524c1a8bfa16568094af5d442ce50e527aac824e9293aa584cd6536c274a31492ba0fe29d3d1da5344b83d06a2bc8e88590a1750f0252ec20e7689d12e43c551253bc20e39a6a296869861463bc3d93b0ee1c42a9351562bc9f0ea24e4ec8985517642c1a88f23e22c3990d27a4944f93529e24e1869a8e322623c7295635c8e85d1b65f83bd2519625c639271ae1749989323e45c7290b1c629c5188710a3b46d9661b61b68e93513e49c8992a17606e59489a2e15a538599164cc8586995723648c9f8e525656ca38ad2c64948e8af12d49c879170a34cc42d3506729c42d13176618568a72165b49a82516663822650c4997f15654c4b93f4cc8d899a4a48cbb96d30cb18ad10e2ec308bf25e4d4a78a757431cae90b1de8f896851a664bcba9ae08f34c598b29ae43c38d1d25e29c568953b41c42545383986e24c518ef23e42c6997e3a94a0af0ea724368392faac88527a44c49d331594344b58d2922e2a689d86394a174a494d0da6348b0854745a4e50a55741daae89a14a134c329e5e849ced2ca4cc6194927a574a68b2a4a1b428c650c34d42ca938a727a4949b07995e2ca5f8411b6a78929350da1d44a94f1cc6585d23a35ccf)))
(br 188
(br 102
(k 8 29 0xd70cb156594af8ab27a26d2d2eca48b541cb68bf0d34ec29d370f327cab87992652c35cdb1071fc25ea18c29a624c4f8b297e286ad9370c3274a494d1ca1fc5aa062342ac6394b13a2cc618bf2765b49b88b44c31c9693f26e3cc69a3a11d4cd0f10f46c3cc34d0723650489a4e13f26620e938f3103475651760d41a69691d5d49791b0812542149e9662f6286638bb0bb1d4fb0c30d32cc638ab20672829c838773ecb533c5746b90d2da29c898b2a7a0feca85f90f21c8d8ab20e3ec2349388b23a2eca191b57c3cca519e8f86387f13e33c1ac1cc9b2ac394b317613e5f8358ea1062fc3f8bb16625ca7a1a27e7d85d8bf2545052f15d2d417e9b94d46c10a254568ab1262fc254754b42ace525e12a27d6d13d17e27c729532b2ba867a362d4a788d29c53493a1e0950ea9f88516649c4f8fb16a46c7290d47c5945f8599a640c7994f2950b)
(br 86
(k 8 27 0x1633b4ad93d27e15e4d87f266818ab0c72ec59857a3e1433b5071031766b91b21e1b63b4a789527a2ed0b0391ae3b5090d70e336ca590f25e4ec578b32167d87690924e52c538e315e2cc528db23643c7290b2343ec8f8ab21641c8487f29625449cbf2d43066b93d0fe424858a30d72fc9305398e2fc15522cbb36c574b52467785f90b3cc31c35c8f8e527e38cdb28e15683829cdb3cc4fd3b29646c878bf0ab23e38c9d9434243950b15e6587985f9b64e85a885aca574aa9631764cc8e89b8a746c928f31ae10e38ca390b3ec5949294624e35c5f8a72aa24c5d95d2464ec8ea1e26e57885876a4e38c999230aa26d070e32162942ed253bc5ec4ec83a864dc878bf0962bc41c87885246778a196625a4ed0b4f4c3)
(k 9 26 0x929652ea2125f8a1a2619e3f8899a61761a65f93e13e3288f8af21e938a79370ca49c8f90f3b413649c928af21a27ca6b2a14e698ed2cc5d4329262ca49ca791f1664cc919ca17e06a16529c558a21545989b042535251b613651871afa054408799ca19e3d893a1e27a7784386b1ca36c5f8731461687130c24e6991a0ee1862747691e1fc4b89f099a766b830c712bc3bc92ae20caaf8719e61d42bc599560d320c44c772ed2525a42c478ef27e51caa85d12e27cb288320e2bc41cbb21c2ccb28774743b45da5e10a19ca712a05d8e31845d5651869291b2da49c5b479a1624e4ed1b554a383f24a1fcca95f1552ec4e8751562aa4b47312d43447cd713ea095923a2165397e12d2fc34d0724646c2ed2f2660bf38cc71da58c424a710b2cc8f85d93335c30d5957404d31cb30a38c21ec6b97e29c99842a3a3cc85a9e528cb0cf07691d20e658a798e24c3b89f1fc31d1310f27e56c9b90726c32c6795f3cc50ca508f98ea087691f19e5793b0f320e43cc3079a3e57c4f94714a33c6193b2fc18e6d92f10f21c52c8312a2cc3b87694e0fe5f91328e43431d1f49c2ec6791d29e2fc4d9de24e13749d4d2b6504a18ef14b41c9191f10d0e541d1325e14a5f84bd3b23eaa84d893a9a53ced11357433c9542cb5)))
(br 164
(k 9 25 0x12b21651c8399e134499171aea6833ce514d2d45ea6611e7784ed0b24e868938938cf30a3bd9747c2125a94e2b40c2618d727229d550d318626c535272665645388d2ba614849c60db2d4618cd2ec4ac998cb2762fc6b8c332a34c468e3494b686187794e334579592da19a6d8cf09b5d42fcd317b1de5b46997a1de9d85d8b320643c7d9331c65b46d8930ca34c67a1211f2565e93b42d3d1752c69a84d87f0c342c858c319e9b8a33946589b97e34c2be50c7994e6b8669765744dd170cd4d4aa85d96324e86842c99a6e33ca79551562ed1b1a915a928868d715a498b388f38c2d46195e0db3348390b0db2bc7189319e58c6ba3e24647c8696d2160bf2d4e50cd1ca1c87292a2bc9e95556424ca186509a4ccb192719e494535074256503d90b1ca36c719330fe618928b51252fc2fce515e1ec2d48123e568750ad2ec36d2f0db25416a3d8bf1366784083b8f62549a8bb125164348a70ca5983d8bf27c468599a60e51ec6189f33421c1945a842cc329d6529e26c3d9331252b429d3d043a4a1c93b0875349785f97617e3a8b30e536c2ec9505f8e530caf0838d22ec4f89b0c60e4cd23c36c1accd1363ec33caf24e11a33c3d9662124985786b13661828925156568328538ea2bc8f28c9d)
(br 56
(br 102
(k 7 18 0x5d90728e4f48589710714c4592721e1ca43cb308b2fc1d422cbf12651c4b8b30ab214328e531c5684788d86ba5a34c3f8e5684da98d23a5649c94a17e4e82fca507f31c4988f10b43c5d98d27a61825ac294a4348f89b1651e64988d11630c24c8512a5d47294d45c394a688526a4cc8b8c71860ab1d4bb12e1164d8610ba28ccf)
(br 94
(k 8 22 0x16d11f5d4ab90329ed08fb31a25472a820952bc3a85d89a3ec5f89b55422ec6a9a2762da71a5a0e544d3315523e5651d0e312a6547292d23a2ec20c69aaa45817e17e839671962b44f8c736a534b4a764cc72a826250b08594d2866d48999d5048f9331de25a8b84d23a9382942950b1844294329a17eaa8aaa8e0c25d8a32b24ccc314d16d474cf15511f5d44e54f2b24b45053b32a0baa564298630a99830a3a9e84289f01b1d45289b09b34c47ccb1661a611e2a90611e2d89c9131668b89ca1e12d1558917533c27c27c5b254ed)
(k 9 31 0xf633a33c751ca2cc33d3521a06b1d525019a8216c898db30c2caa090f1265d4ed0ae93ec488315a4e88712e24a4683f88d35c11a694ed31c504cb09f0d324e719470c34cc30d0b1f623e6d8a68752ca8480b3095252124e8d718e32c594c32ea42da910e2ca4985f861a6ab685f8751862ec8b0bf0ea6785f8cf18417e24c9d1345055910a21a4a9852aa475691652aa9c84958d125594624ed0654e41956911a2545d05991f0c333c5693a2345d88712e35c6384e9893b49c88519623cab06103bd631634bc5f98d2ec2ed2d0fe19c7297513e6b9591a623c35c1da959a65982fcbb23643c998ab11e27c938ed5942fcad0d342410e5f8930ee2543181192e48c4f94f0612ac898aea3e4748696515a41ce30973bcca87324649c8f89520e5b4318e52066d5412ca27c5695921a4d4998ed0ef38d0b1171a642cac9e6166254558ad11e43c8591f3ec19444c5f8bb2aa42c1945f8e510aa085daca18c6113b21e41c6b86112627c779230f642c5d86e14624a5f9a60e51742ed4f22634c8595911e27c8692e15a2fcab021cad296768773ec0bf1dc612123b47d8ea6383f81265f8c2594ac97643c16c4b8d345c1de5fa120872ecab17738c184c711a20caf0bf14145c574e51ad4243185f8d64342fd5926a3b49d04797e0c2358d714621e7683193a27c3f8318939de31cab0ed0fc2961dc5fb16b287190b3cc4ed230e324c3bc5fa2e0ef1dcbb30ca5)))
(br 44
(k 9 31 0x9525a216568c3126b88928aa32c4f8d3092ae24e84e9ca19a968a29e8c60d48b8669a613442883b0a27a76876a2647c4f47f0cd68429c699ca15a2e99d11d286928969022be42c3959426615e4a99d09a425712f41da175711255944faaa17a2748d09e8fe4244e9250954ec32884a8635c24a6990b2da61892aaa2342164e9ca0d750c2b4c6a26b2a8217a085ab24a9550cd186615711412ba42496a860aa328568ba23469a7a30ac68e53020af5348692d27a4e8c094327a6b48e85d2aa23427541495d912518e42c4f8cf0aa28c428ed0ca0b3275a11416745f89516517a9690d23a29cd286109d335272d219a13d2be44c8b91f24e2ec678e30cd1fdb1342b28c2b1a424a095d21a5542a86109eaaa424bd0bb0ca2f42a9da17a33a76aea19a46a722761f613a154a3986b688d33a1349e9850f632cd0853a725542ea6a08134cb185954142c429350a327a654b894102a17489a76186aa8678bf25444d5925a05593a27d2530a5b48693d11e01427c350aa564aa83f92a22c3d81510a578d7061a6a0ad494c293505d5b54116933c094c71654b4504d30bf5652707f4e44f45390b21a5b4ba95927234c9a8569764685d4550ed139282aa94f4f42bc9525a25a9389ca2e4244684d1ca5e84289521230c6b92d0851e623c538db1ae2fc63a4e156234d31021029a96524a394328c20918692553d27209529c45867a7a47c69aca45c6189e9020c334c9691324e47c8d90a0a72140e89a0d24b5a133a2ca1950d065174614e531a1ca3099ad4830c45c61aaa564ce84a9f65b49390d212574968cf8c32ecbd14f36c2b44d18d4944f8cf1252742748d0bd2728e851a6a194ef)
(br 224
(k 9 31 0xba36c6798502a144798cb26c938d72664dcb18e519e3a9a518d6044e46ba5a16630c5fa7633a1131d4b50941aeaab2a0b44684e452aaa5686b8a0aaabe8aa92a052c72b1a4cc938cf135412f44957114108ba263a8db2e2a685f43a865a9a10aaa96a2f4578d72765c4ca87236a1de9c8e525a614e689515a2951d14d14d1caa09a90b5604618a73120349697d334295350a70e324e59c6d832b3a2acad32a266af93517633c52c5f93319a36c62d130f327c50c932d438c6daaa2c648c9392d42c16a9a9252aa8f81ca1a24e4dc6792517e42c718a189b44c2155506a176868af1d41d46792a0ad38c9a90d1e6254174bf0e317e0d4838931766194a0fe47c30c6d8ab2665689b8c624c1fd3519e6baca0720ca04a194ad5056d07f28224a28c753124e4b6895424282428951860bd64c978c338a6b4ab943171614da85d31a6652d058d3f23e669992ae28289aea694505550ef2be9289293f4741363a8cf1866f5091754e49aa7a0c34e46249396a4b4a692509295e2126b85696d31d411411d41f6568a30f61d48990328e45c87ae224a1fc5a8ab0ea5b496b022264bc3d92d24a4f4b68af2be2ac519762960ca1d4c71465285384292d31c9ea161b410a5a93e1961ae438a52545049c91a0f66988f92713e5549790d16650c8b9a51414b42bd8112743cc497a16549c4253d33ced)
(k 8 36 0xaa85518d1e6d597e03ac29331c633ce281f9ae14a598731b632d410a20b43685ab4a31a5549b0ca14a4a8c6afa5d46952d24e10d504cd025ac69b50fe44ca5554ac92719e47c66b1223e334e50e334ace85388310317638cbf19626c938cf49442c216a089a136295250a53bcd28552b412b2765f939184419270a632c4d8a70da2543282895a56484ada31a468309b506109b12a3a90924ea099d2fa21ab69c521e234b896919e5e87192f05eaaa254c282d0ea5946b94f4b44bd1314e2ea504cd0cf19a694cc95914e958aa93f47c505571a543c998694ab494235090754e53d065a1a4f42356d31230a9382b4a527a9284daaa2da21c5292530c6784bcba936434bd0a5166698c68be96a5d50b0aa87530a5e8652be32c539171b64bc4a94f21249c6ba5a76819a3f8cb18658c4992d2da14e528632664944a8a792723e868679aeb288d27a4ed35)))))))
(br 64
(br 98
(br 102
(k 9 32 0xab1f61f625cd71650a43a84514118435d4f0d732c214c708d20c41c638d726e48c6588f22ca384688f3cc33cc30c72cc2ed0f4f408b2ac618c74f4c296d1265657501762caa259c5988712e4dc48d3f19652c418c7107484274cf28e27e6b853d7943c21cc34f422c878525b89984da4e4ec6388719633c5ba6621c9e89d27612c398cb2c61166b8699e683865a0643c44c4e90f1e67d86b838a4249843c9d30c49cb30fb46c4f46b9271369b87da9212e1dc4994726e26c7d825ccf1369384f09d43c3985d1a644c658279ae95844c6b8550f61d4619563cc4d88b2920e29087da362ccbb53418556425c469432766344589b1762ccb2845644b782357b6742dd470baa6846ada8b833c7999105325c4396e09d4cca590324eac92b29203ecbb4f4658cf1ae52493a66559812d22a65aca3a42156b68879661514f4275215048b97525413a4bd3d33a5a4248c721e644909490b7714d68750612ecc296d0f61748b97e2c627e878f3256084b509383295741c6b8cb06522c698899665b45fd2b0f63222cc95a2e1562d681a920b25e4bb14711a53cada42a689523e4f849cd711634c268c319e0e23cc9d21e1261486b97613a438c70ba151236c2850d4f0f646cbab2249ca08c32dc254469070521b49b87b08d22c9f1411e61d42e86196e5f88182ad493ccb54d450c4fd912942a2798a89ae49c109071790a45f4cf08527cb28bc8bf23e49c3f95929e4ac8389f2da5949d11324e0286b8a50ee49c658bb20e2fc7509d1ae27c998b22a21d4b282125427412aec8b29a8274429560a43ecb716627c4588d98616e3685b94a49da905f92f19ebc96a1662d45f98112ea187d82ca762959102945c24c3eccf13e174428d325e22e6b92719630c4b89d5250d)
(br 82
(k 8 28 0x1c651c1f69d8310972dc3388b12134c61aaa175236555415b44958d1412ec30cd68920ef5545b8d724649c99aa20aaac8185255945644aa1a097544869652b2d285f8ac8d621cba92127446c938953cc25ca8aea554639da43c23c6b0c3484798871760bb35c9517531ad4892b3217eb482a88a4cc242255553ec4ec938fb6942ad6517527425c46d55246694b289d45c6b4a8a1a13a34a90951564710752426645557909d2aaba89fa4e2269998534a2cac684ea1a3ccb6959644594275254641692964e86118e22c275211f64cd3b2825942752716e53c2780510e4bc4a8490ea35ca89554d413634c9189f12a2aa26c751174ac18e8991621c5baea6b47995921e2ec29)
(br 52
(k 8 26 0x3ecab37a6a44a90d2aa4d49e8a690d26a4f49da66226928ed09b22c8786509f2cc34ca71062fc2dc1cc7f26645c3681fc69a26438cf29243c116559031de34c8789f0da4cc308b314d465270ef29c9d026c5b2664e955113394c69a537a40c8797629a226226aca323b4869352aa5a83cc27485196554638bf0ca10a5982c92a3b427cb511e26c8ca264d58106b10a21e27cb31561dc2d8710b710e0e4a09492561ec338cf1564e8830b710e20c3309f2ec1ac558b34f44784385b90a4d86784396a278a70a710e6984f8388ce13a7984d96e0715955907f4f42e84913b43c699490f623caa97e61817e2c8b30620844f87f1560fc3d87127430c5d9490b4254551ca20c6985d0ca31c3689b5b42ec4d8a72342341815351325e4f4ab20643c5b8bb0ba2fc2ad6d149254d7)
(k 9 28 0x9b2ac7290f1764d48b8a7274a49554ac908711ca2fc5994127a16a9989b14d16a8b88f0ab2542d4fb14e11629a4d8bf20623c4f8ef16629c6387996a93816892242aa85aa1a10e67ab21162d4658a729223c389263b40b44b0cb0f623c1dd2727a27a838ef21e16a32cb714e292564bf04e97e13c4387714e26c4981d13e014478cb09a174769250b25552130c25cd710a11e20cc89211171de1132d48793e2265b8cf11332c09e61a422666986588f31d4d0930c327d5507143427d2f12f1560eac89360752ac44cb51cc1369595528e43d3d0670e207144cb728e43c5a87727444c5647791e4bca78592924f43889b2ec24a7992b24e51c8794f1ca27cc28ed3021d4aa97e05f9861fc8687127c4d85f8e62e81649e92126640c958231da16d1317e16a4f8850bb2ac2fc9d1133941cd0d3221368c8cf29249c9513d15127a5d90d21e33c4f4c31a649c19c3da9a13eaa8e529231d6d09529a17b21e40c9d8c74f48b8e513e4941888992321e10c3988317640c7989e0ccaa90d096ca82acbb5b43287f0ab22c56cd308730c2e85d97e6b8aa07322c539171ca13613d44ca698124a558950b48d))))
(br 102
(br 133
(k 9 32 0xf33ec458b316e31c5917e26cc285d1961ec4d43909a1941d45f95a6342ce568b3242674b49592a27654d03a8b25a44d90a1662ca28616e7d8b244c908c8ada322598e0aa22ca6596b2544d82cc592b4638bf08315a1944d91624cc6a7a3624d48d0598b22fc56aba07526a9e8855041d4b2a1216e0a57503913a2543a89319e27c5596713672817e154289591664e8651ca2c98616e5284a8fb11a43c4295d2125d42eca093529ab28e50fb634698838ea0ea10a9e97526a24cc70f30fb1d4a51092fc2944b8931ca618358d30ae1fcba9652ce40c3b8b30973ec3ccbf0fb42457cdb21a4e89e8fb10a5d44184e9ca2fc8498533c7102ec95b52434428bf1e629487921254ce88318e2cce498d2a22345a49d1844d4b50b287f19e9b87712625c518951562ec4189697e2b259859a9e1768384a8f344c594fb10f25a90889aea4bc13cc18f311a674b498d2ea5b4b58db28233c9089f47c594968bf23648497975212ae8b286b02fa5a7d85f9a65d45991f2da504a504f937276568931e62ec7d91b19e5342c98614a2dc6786143453449d0d14d2cc17686a3636a97886b4a23690825c6520c4cd651755040e8952d579)
(br 103
(k 8 40 0x389f6399f65994724e21c4b8050360c4a783f20e0a64193a1463089f09326c0952cca192d4cc2c8d714625c7b11e13d2a29a90d29636c6991b0613ecb70bb2a24ac939412364b4bd86913ec286d0519663285d02367d94f2ec9b92a12a838db0b623c2e86d13328c328d70db49c3f8d320627d6531a0e45944d09d09521e5b90a166a6859aba0592cc8b059292ba84a97e0388bf2745197634c9383b8c21ac6b98509526c4cc9f2ea23c2e8851d42543895d29a6345b87545c848c705917e2ccc30d306328c9586b0458870f62dc3b89525a8389b0d65d8d711e12a4b829862146618c71072ac148850bb6142e89f3945e43a89583f8ea3283fb1a0feb28518c217e5b81d0b34d42f84b8ee11e5589f06515441818d49254b5)
(br 93
(k 9 36 0x9a85b8c21fc598970f326c1891b1161b4c68e50ba34c36c9688f2ca08f2dc4b8730c64acfb08d1dc658b315a31c5f89ea121e612a7d92f11e40c658d711a544308b318e2fd4309515a2cc7f09d3944584ea2e6342ac750db34c5909a88b1662345927c6184b4a321a474698452b23cc5698d29413a5686591a1c84f42b4a50a44d0ce9852da4346992126a4b4a885224c3ecb70fb0347281d0aa25a17e6987b26a46c5182d11e2cc4a80d03a0f4a88b70dc1d4db0ba0952dc3d8cb1e6644958d32da2cc0fe4a9261741890d31a3948b8a5114254730da052a2e154a893625c8493527a36c5588f1262690725c1892d236424258630da15c398a30f61ac4d90f10624c868b320636c698d718e394268bf14c294c309509a96e7d96d0f64ac6d95d09e92a849170d626c254e514a40c698c31062cc5f93a2422748b0228954d47291a38812a9aaa25948b88b1a626cc68451b60c28695d29a1344e8ad186a481fc84a92154c699136a5a855852965282a184a9b61b6a884a8f630c4f839023d3f1fc1d5092361549d96a0bf1c49d08991f4f456899a1e4bc4f8b507222c8d84d20e15aae8a521a1094f46d8c30f646cae92120e4e8b2a5a534b70a512f3ec3a85f9e627c6190f26c2a28fada0f34f48d099aca6541ec9d34c1aea691f16e26c5695909f41c90863a5a46c6194139579)
(k 8 32 0x2dc4d435c5196e53c8d8b316a27a56c9796e4987b27651cb394f2924ad0f12e57c9b86ba2e9990310e49c8388384e96e1dc5591716a23cc30b334c30c5b92f0e25d42a90915a44ca79651565f8c70b715a35c558c31162d49397518e6d859436c952749f0ab26a4bc9b92720e45c639470b25d48d05b93a4ac6d8c71ae72821e6b92f26e21c9390716a568cb18e1265f8ea0e252828cb71563ec8d816e5a885236234930c2294518d70b714a5f83092a0c259855cb714a4fcfb3cc3cc6ba2e1793cc5a93e09f1fcae96d2862cc24cb523649c268ad36c4f46d88b2ea2ba569651465b4959170db27c5f85f94a5249d0a31e65249093d22e3ec4ea0e10a2d46d92712a14625c7114a274750fb28e234898a32ea20cb18e521e27c6b8db31d1f))))
(br 90
(k 9 27 0x18e36c499331da5949d8c321649c9a8ca86a45507b274c302b461a1641c5daaa274216aaa061b6a685f9de35a9284395150c20e659f61652fc5694d31d095242121d43989d16647c424ef524a199121a5749a95112a6042a99e2dc44c42c7783f2063b4bf1b60bf2951d0c72ac17c930a52dc5385f87732c5687692a33c54432d0b0be0e67783511e1dc3283997e14a3185512a2ca4e852a860725ba1215a1d4478a30b331c2b46597627451ced13e2168185b8a79767988e8ee0fe87897a0e12f5541b68fa3a484ae9252fc2165f9de24a594cf0768aa255410c717e3bc6d8cf4ec4287994a438848db1de33c86a4e15a42c679811432ec0aa9390341c0c4a50bb2dc7789192623a9985285d184428858a51dc0e55905b886a4e188a199620e998b315a13a7786110a1dc3bc935ccc35e4a6986d49852ba2acd89c90bf24eb295f1272554929e4ec2a94326a3bcc095936a294c88b72264744e8d217644c618b70c750cad8ac9962668b85d9e641c1acef13351c534b28bf42c5249a9596a4594ac86a10e4784f8bc9862a8ac99e10e0d27691d49c133574728c324a89876a3ac088e8ed29c1665d90b1da5286195909715430ccf15a4e87995d1963bc9a88e94a8f8635492b24749a83b93a1d49789543519)
(br 86
(k 8 32 0x4749285381893e2aca391f27644c474c336a42c7695d31c214d7045955475211250ba4b4bb0852cc1e89517e2f27286186b8e52aa9081fcbb1c48e92d16501cc4590ea187109e07a96af219c3283112d394214a322e44cc708525a22c1a8ea17631cbf15d17e148474c35440bb134388654947290b23e5b48e8752a229d19032254a501865298331c7281929a2fdad0b289a46c4988b12d42cc68e517ec88952dc2aa18e9291f032bc90b36a5441b4bb30a3b4c695d1ca2541e99610f0618da6b88d2428e90711e3bc17630da55545b851aa22ccc2822c36925362b2842a7e0a49d94d08b10a4fd790e20cec29492821163a9211a55540c98e2fc4a98d2ba4b41ea7a14936c2fcc32740fc4390f20628c6389b25e42c3193b1262aca78cb34abc94109d1c435d850629e8392aa0e330c658c729e35c2e9ca0daa48351251940e49f04f98e3a8ed02fd792ec458713920343281923a4b45187529509)
(br 101
(k 0 0 0x0)
(br 82
(br 140
(k 7 19 0x4751b2164948197b21e5f8d698e2a29d94f151286898a88a38c2ae8638bf3bc34d350bf13b2748595d2264cc59ab217617e539e621a21ea895d09d5641ac9aaea1cc434a705527c5d82ec1b44c4ed232dc559632462ec8995737e5fc52d8f2ee51c4faca2c63cc8e8a72a23b4b30e32664fce490d25a52cba8a745cc30ba9da5749990f15925a8b88511629c7511315d2da4d575191266b29ae07a3b495)
(k 9 29 0x23a0f4ba8a08718bb25ec4a5a4d434ca7189564998768ea43c1d4a098e27e6b859461254ab8e310a48c5d98612e34c559de26a878418bf2be595472660c32745d91d29e49caf96e17e3bc698bb2cc2ec4f0c322616e32e5f93a17c134fb45c12e2745d9868485fa5e1f64385f94631c1fc7d8ea1762fc290c747c4a8234484fb2ec619ae0718ae188bb1661a4198870d62282fc268e51a62ec8797530c5187523e21c1492f12a35d5106b85d98e0649b0d65d4478951412ba1ae2a98d392312d49911410aa968aeb321ae47c31095062b297e22e43ccc8c8aba31cb301f97e4dc8395f1564343a82d9331562ccd354425e5f91713e4e85990a13a28c1248f12143c3f89f30ced1c42aa47416927226062ca82908a57c9d8a312a21c4851721217e3ec550fb1d40ea8b9ae06e8f8e20f4308c724aec8838839210e2274a886735a27cbb06142c53cef0bb2762cce305b9a6798908ea166a581d4d728c20e8593b0ea53c928a75d434ced08e8329aea18751565d4194670559ae1cc358b31dc50d6504d9da10e195094b42dc8f1551565398e0ea2ca4d8699764ec418b32a23cc5189d5641cc2ecf328e0fe3190d0ca48cb28c795627448ca708338c41ced0ab1e63b441a960f323ca309d27cc30308fb2ec7692a0aa9a640c6b87323a9d95f1de18e718e50e31845584a9030e320c858d31365d83883191e35c7f14727426c9d93e0551c43f85b0370922688591e2743b90e1ae27c49cd315627442d1f12d38c8d85187f23c34c6b885a76979590a347438d4f1de3a83d8c729c3947191f2dc51c0ce5da2627c4e93b1ae53cf32fd79))
(k 8 23 0x928ab25a4ac7690d2fc418ef0e22343d89f1e6938a31661e62dc4ac9f16626ca696528e58c428e544c28647ca6a4e59c4f8733023ec5590d1666784d9651ca0ce438389b61ec878a716e33cbb0e51594f4818ef166154be95d0950bb1ca28cdb5e4a685da4a524838348f63ec2cc5b95933c36c754241b61ccbb2760e51213b4711133cca48a32fc49cd35b41653506904f90d31650c878aa1fcbf2120e272842cbf2dc2fd1309294e6d95906b1ec21c359091ca1ca5f8db26c17e9a9092cc564a3045ca71562dc4d8db1a41fc358873cc4f96519e43c728a3214c3)))))))
(br 82
(br 118
(k 9 30 0x27e128c631aa889f9f65d841c614b4ba81298a49c25d1307b12a21ca30fe0624b49f1131465b9ae09709f1fc9688335c5521246c859030c50c52ec2fca32365749698d26618ce312d2a247c8d9030fe4fc9395521e5e85e84d9761fcc315717e43cb301fc899ae5d8309461465985f8aa42c818bd08f12e6189f19c22e25ce320e27caf8ab1f618c47c7d97a3986185b97a42841d2d043a129c93f28e4dc2fca78c532a2b49ba765848789c9f614719c878bb5b44ed0d09da5a2069b8fb55440c93a4a1768c8518e312e23cc309f2724fd2107b1264bc338a30fb45c8392d18623c43cbf12d2cc8f9ae6382ecbf13e43c9d12f19f2668b8bf2da58c1b91d16d0bf474ae92d2164bc9ca421669d8c312149c2cc8494616e2fc7d89311e4ec628c309e28e518630b32ec3389724e6b85984e88d27d230b317a2dc45cbf12637e9783fa4617e4bc358ab17a2dc2f9762d86284117e38c4352710a26c555091212cc35cc331cd3)
(br 97
(k 8 23 0x44c479ca8b8b293e49c9b8b711719a2bc698832ca838b30af2f41064f8d72fc45d1b089835a062fca5a762769b886a4e46c3f8b75442aa62a1e11328e28cb298a7d89d88f19a52c5186b1a66385d8a897a1769d9de062a2e19c771de2f4398b32961ac5f8a30b427c518cd09a3943088513625cf30831512b64d8c618a272479560831ac24cbf1de194668e50c634c314a30f32ac5d8fb2742146993b1e655c21434c9f1264e8e509333424c970932ec4dd030ef21e3f88793549c43d230bd31c15cab42c24e3f8af13e17e779370af0ae3588ba6662c1fd2309f2ec2bd0706b31ce3)
(br 125
(k 9 27 0x2ec21c0c46695a0ee4192e12e5786292a12a5b88f0d721445ce30bb34c2485d8661a6598628850494d48d0cd18a5b45199534a3281395e2ecd70cd25c2f88708a1cc6384a95616e3184a89a8ea3b8850cd1431d4ad0c52b6778aa89a98a4b50b0d715e3bc3987b13e2dd1d08712a718aa8c734c4786b87b1a62aa8593625a3146517519a5985214616ca78af0bb4740896d0754343986701a1945552d1061349097a2740b7334951de1c6bc89711e0ca38cc70bd1d41de698b763416c17cab16e1144388511a3bc178c70f6194699ae19a4e843c970c70ec3b8bd0ce2aaa189526a4e48689cb4a26a6689d31421e35cbb16542c5e8ef22e554699363084199522e2bc3d89f17a15e798a39de1946984f96623a7193b1350fe5d49f96327638caa92513e3bd1f08f31c2869d8578909ae8b897a8e22e718339a622e5984698e19a5b89f8cd29e154870a1a76254a78cd57c484bd01f95e798aa88729eac98a1de10e718d312d2eca78b742c37)
(br 132
(k 7 18 0x634452ca1fc638a0aea43c8185184a629655544ad3934a1761345faba15534c5997918e7283a84d4b42fc778638d311338c4a97612696871a66698ef2c232a7191715609481897ad2146a09a53142fc5d8c518e8590f18424e718ef47442cae86291f2762b49392f3bc998e30d3206b28628ea1a65581fce312b34c2a90f2aa8eaa21a61a67292b26e474cd1252ba43c9d)
(br 139
(k 8 26 0xa083109315e4185f91e3342cc278670e65bcd31c61a69982798e2540a81fcd30c69c6778d298e334338f321e46497026906428555211240e5094bf24a148574668621246509298a4688d24c3d91916e23c328ab2ba17e4d821cbb136638b30bb4b42ed0f0e646c1ca18c9996316e24d4734c394629e611a47c2490f10a53cef0c71132ec929c61c64952702ac438730d65f97628e698931665bc4785f8932324e51f18e21418ac691a5781766398a2548791f1e63bc4992e34240c839b53926a4968d31e6234ba91918a668c22662cc47ccd21e4e8628469762cc9991916e194418970fe1ae4d8429c618e5e8878d73bc3152701054720e908871664bc719a61332cc9d16518a2dc3989713a46c8c92127e43c8189b1a649c7792d2fc2ec8192b2964fcab90f2363cc5d49098a1063387310a27435d3317a49c2ece356c37)
(k 9 27 0x47d5507b484cc90325a18ac688d05fa76ae88506292328c28d0b31c3b92325a25431c872ec4ed1b0d71765b86385d9aea784a8ef21646c898c6176634519950974ec869c61764d89d0631562fc2acc72166980ea5f8c72f2654918b71a65b4c69c6938ab8c71c64fc9593711e47c8d927216728958c72460d44789d97e2ac2fd0b13a8182266b87b2ec4788516e1fc8583f9a62ac4e8c51de59844cb298e2762fc5b8ab3bc35d2310a4acad92d13640c4acb30bb12d4ac819c612e35cf305d97e53cb284d9ae44c4787518c31423cbf2752504389192b41c7785da260fe698b335c17e8f90726a26cc713a0bf1d4e324c3948182ba8992d2ecd73340aa5da3a43c156638639ae1669d8478c61d440c2ac819762cc8d8c513a3b8629e61ae968598599768e82d8599767282144787f2be3ccd70c72dc5990b1c64d816cbb16e3cc95a1e1ae26a4b4a190d12f2262dc9d89341c8c90b0d740c9597638c3988f1664aa660af12a435411262ea4d88514112c0665fa5626631c670bf3944ed2d12d49c2551d21e3ccbd184024c7712e6b8955042ece323a12c254e50e32f424c3d9271562fc9b07523c1ae5d8e52cc428504d72dc12e5d85b0d72fc24acba4e58c8e94f47c51c8f9e617a2ea4a8f317e2ccc50bb1a6668779271a61dc428b32063345ba161de15547d132061764e4e31251c669893a16394c70930c631c24c9b1662068585b9e638c6283b89316e46c3587321623c328c516638cc292a2ba5ea660b63cd0f18429))))))
(br 86
(k 9 35 0x858cb0d72ec970e61fca591705d90e43c4f82fe5d9b627c2ec7b1de1fca38f335c2ed0b2962da8b92619621e06b21ced0a63ec8b86b8ba18c9685f9e65d89f0ea4a85f9071da0542e86322e134128ef0f44756506ba3a3282ed1d0313b4a30cb1162fc475650fe559270d726c254b311a025d1d1142d8ab0c612c35c512ec5f85f13e1cc2ec9b0ca1344696522e49cb708e80da2aa265b94f2765d8bf0ca49cb697a23a1cc8b85d2ca4cc27d6d17e38cc303d0459c612a79844cfb2ec1d4cb0bb36c22cd70719b65f8aa1761286d9865948b98d2bc22e2263a8a32caaa84d24e2bc7198e08e87f1ec3b8511542e8558ea0943b40fd1d2d2484ae98d25a1443a87721c30c638d717e40c7695d04a634411212bc09b0da8e84301a094ae98d25a47cdb0c43b48e93e2341861893337a22ca305d9aeb280b4ed1344f43d4941f65e87d8c738c618252665946b83f9da18e4b896a16134850289862fc2c8852da4e827c8b0dabd9272ae2ecb490f10a116518955444b89b1ae17ada9a129e744c697937a6a42289d22e4cc30c4109a1744692539435c4b88f89521e21e6b8af3ec46d85093394a7816e7992640c6b817d0b36c8b089aca8b81b4429192065348596d1462fc2a8af166394931361852dc9505a2ac7f06d887a16b29510aa2e849986041cfb25e47cb727620e558d71ca2fc950b70513ec1448b17e25c9304545c1144d0d70b61ac2991728636c8c89b0aa3a8a08269ca2e8c32ec30c1ecb70ca1cc4187997e16e458289561dc4b87f274cd0519862bc718b717617630cc685b04255c9989b29a18c518af18e9e843c4b84b92a31cc68a30c6aa9da2728b84d89a0ba3285b89b4940aa4bc4389527c31c971763a825c9518e30c7284d07a1d42d06b9ca4689283d2ac40c328c70ea3ec5599a27509)
(br 78
(br 102
(k 9 28 0xb299e4acd283532a5d42a86510a394878849b62dc698830834b41d48f0970b71dcc50ab2cc14d590cf0592dd43043c530c425c7524c1ca5d8b305b2dc8b0bb10f33c598b718a8b8798a78c21fc5186b1165f8c308b0e516e3d8830cf24c14cc51891d406ca311a18a6986795e0b34ccab20616e395230932fc1665b9132ea4ac5789b36c1ca678b329a4f4968954241ec22c7511a34c20cdb12628c22cab0af48cfb03f9062ec1b91721e17c728b30d61543288b8f624c3ecb71b622c2149b12b2fcc30459762cc618c526a868a216e12e7d8751a60bb3ec9e9211ca678ab0cf24e46c9693f21634c9587512e22e5d9161168185988b36c33c435171764849a92730c8c85d85ba421d40dcc51ca16c4dcd322640c2bc5b9b6166618a618a0be5b8909761d48685ba6a58ca388d1ca838484194730fb2dcb485109b9660d959654918a1a9e234c691743c116628bb08b254504e54241163a8e526aae8728b29e634c328752fc69)
(k 9 30 0x8b21e678ed22628cb687b0ed24c2dcd310f1ca20c3d89314c4f84598a1a67d8610bf4ec0b71cd132da43c2c9351ca49c8d03992518a8986315620c2dc2d0f624a468fb12e06944cd319e4d4729761d40628d24a9f64b40a6679131766d81b077184185270bb2345184aa2e5645f95e0da27a534928590f6594598578bf0aa2ec8389296e1ec59a2622c510c6194144db0db21433ce526a26a0fe939210f62140f44f8d617e728970ca0cc534394458930f69d887a2e5985f9e61de4d83cc629271b634c6b0ca494729230ce5dc7d8ef1361e65f96e1165583597615711614c2d93d03641cf31562bc23c631de19c329331a951c2bce508b2ec2fc3f93e48c6da263483988b0f606b1a4318652dc2149708b1545d8ab05120c4d834ada33d6308f13b24ca330c0fe2264f8ef1fc2b8631762344789309311e2d8d60fe5f818cc333c458a205b0fe5f44ac6b4f43156506b27c33d411653940954d25a3485fa5e1864f4a78bb0e64b4b28bf1251a4db0b318a5641dd3d0e6286a692d0541a49b0999860343086a0734f43b8db2ba4b433d4d15430caf93b22e574478770be25c0a92d05a33c6d0e51b64ad0f08797e328314c31ad394308650860e514ca68b30f61fc7d9130c22dc9688f2bc4d87728c5943492a0db254ed0cf1d509))
(br 94
(k 9 32 0x8b13e1c6ba847d750c709320d3d0ab6443b88f2bc5848e93e28c598718cf26c99823d6139432262a2eca86290722650d2737a27a9688ea324e407e1651332219e8eb0a18e768578cf53c14f18575434852ba04f0c316e4f86121626d9520631c698b329e28d5515d0ab09e862aaa638a68fb08a7190f0fe29a6795e1132bca30c2a7a4d85857508b614939554349693304115528e4f87f32231c998e3246434c495124e50c8c92d21e26cc30a317527a6998525a4e4879da15e5984f4af47485176ac80c71544f90f31a5443f93365434ced22e1da5b88d29e4288984298e30c18a2a883226624778c32bcae8450ba11331465564658bf1662aa34c9b0ac8af0ee21c968821fc3391b2ba30ca306d2ec0884d0c2398ae8e5064104474e55b42269e8e50412ac22d1d0b427c558a38b74740b67d87d8921e69090f0fe1c61680aaa783d3cc869162ae3a92d0e34745042da9e9511c63148d8aaa5ea79211de3aa899a52ec1f68688717607c1490f27a484cf2bc0fe2d22487d98a16c9093714f43c53c750e32fc474174553bc1f61e90f33c1541e85a57853cbb10a44c859362981d51311f474478bb0af4b46794625a43485a4e0f30e322c6795e27c5d8670aeb584d8854cc1133144e56d242464968b6b4249c6795e8b8154bb3b495)
(br 98
(br 70
(k 8 30 0x4ec252ea2da69897424518ef12a24c2c90f0a21d42564e46390f28e8489cada5785f08f12e438651092cc15e55a9e10e79a7a025584ba93e0a098e21d090d2494ed0718b7096848da27a428212559a90b220c3a98529e31c168ed166094348194f4306898ed1b44989f36a5d48bab20b7a1292a4e097146929bd12a24c9c8f310a2dc44caf2a2614d7089ab21846b824e9c8731ae1a56d5d54d13b1e6114a68612a26f44a89310e72824e4586d08ab69251ae4cc26a6a1162547982ed1f24e4bc3ccaf12e2266b9030d732c5ac5e49e8765d481a7e5585591e27a1165b85ba6a51822cab1ae40c5788f31c17621c6b8a62885053d26616e4b8a32065b4ba88f56425d430f315659835cab0af3cca68cb16616e878c711e4989595945c5443ecc74242bc458b30b26985b897394cd02c95e25c6b8750af2150d)
(k 9 27 0xa0a7aa095722e43c9d8cf1565a490b2a4cc1a4ed0b725c8696526a2cc24cba8ab1da6944b869045c2993e2fc5595e0b425ced07f1142bccf1545d4b35b422c6b9460fb0baa1aa795e13e4382a92e15e908baaae16e5189ead613ea082dc873b499ab22a24ccca9351da9381dab683daaa2a89f2ea23643c768d20aa869330b68aa25cd709749c5193509427a5b8c21561444f8a30e64d42e8da16e2aa8b9ca16e2bcbd89309f2ecb484ac5d87b26e2fc8daaa0b42288b05b2ac3d26643c3b4250af2cc4e43a94616e2cc6108d87ab286b8da1ae174288870af14c9d88b1462cce542441c1d4d717e11429e5793d17e23ccf14742c1ed0316616d3ed0f0af1561ecb59330ea40c598bf2ec1442ac7505111422ccf1661845f9e610f32d090baa722cd170750a27285b9171ca35c5987d9564b99a13e07521c798212ac2586506616c4185789e15e678730ab30c31cb70c323c35816d251ca0529c98510f22c2ac6193329e9e8618ab23c21cb307f03f95e4ac7198518e8986b1262cc6142bd910d62265b85790e1941acb32eaa68a68af16e194879ae0ab14d2f0c31169eb2a2964949eb7a348534e323e4cc8593d11e394918b70af30c2bd550e6908418339164b812b1d420a9a5449e8c3166595953b41567d89720615633c8195e42c44cf304b86b25e484af38c22cd30af2cc1c62bd172d6504b2a4e2c69984b9da15727c45c510b61b41093314d48413e5795633c458ed12e61ab208b09e5ac3f87307e5f4b286b18618e3495618e4784988f2cc22c973340a24f4af0513944b8ed0ed35c951130ea0a61d444cfb3343348b14d0841d4e5051554654150c223c7692528c85))
(k 9 30 0x598db10e1845190b0d72ac8385798e1761ca4996e45c28c8f0d711e41c72aea0753941ae728931847d8ab27a4d89a86a16e3285782fcf321e4246b90e42c3190728e25c1fc848930af1091f63f90e1ec3196e45c3cc8ba6616e24c5791a1b63a89b0d70734cc7d90910e45c8185ba16164ab08f15e4f4279f636c8489eb061ecb711f2348190d25a32a978578ea0b73ecb687b20616e8496b41c4343ec4d90d2bc81a8220e2bc4688728e47cb692b2824bc9d99616e4243a88d1b66b811a7d96e21c32a9ea120a636aa22fc4b5170a0a127281fcfb10e1b8898f31ae40c8590f0af3ec35c210af2ac0fb4d48d12b1d50708f9e65f89b11945c6110712e27a1ecb496e5ac8e9512060dc6b8db12126c598bf22cbb06907d9565d8499661443683ccb196e1a4af05526c135124559f63a8a31ca1661f65796b07f2ec1d4ab0a31b43491607721c4347516e1947289b10d2ac6113d12628cbf17545ccf2542261ac1287f1065b90f1ae0fe298458a899e57855a2e049a3e468c231c3a8e5214268c3))))))))))))),
(br 139
(br 123
(br 121
(k 9 31 0x9b2965292915a274549412ca524174244a51662bce12c614a1c8524e12064084fd6b2e423d470a2a06a18a2a1a1714fca4855a72204ae94147c27e136708b916550ca513a988969632dcbf10e17e2ac918b72d622c9595f2964644d88528a898a111a49c26c9c8a0877364b88a7aca16a2088913f20627cbb0b346495848cb95245886c85594a4c42f8e50ab274504b311a27c5c8b513627e8f94909b2ec589c614513a5297e28a0a7214b508a16cbd8b114a1023b91f3842740dcbb16a3643b92b2841b22944d13640c3651b26213c3d8b514e0fe5f85fad62629194925e51c5d95e6284b840d4515f3642cd272944f8a10ba48ca384e9020b92948da6225247c5f94713229c8c8e31ec17e528e616650c8705993e56849cd944c09727246ca3881364bd94b302528870da1065a8a291926c468b923e4b4b715f1132dc524b92ecd14fc5b88731260cbb89b23662cb79632d65744290313f4b4c79312c21769c88d0ba5f42625fa8e17ea294d25e28493a422e24c49c8a29764644097b24e4bcbe8a129a8e828a529720ab29c50c7f2dc28a5298a1622dc5d05b9724b8a797627c474a18b92621ec708b72fca4895a8e17e27c7712b48cd3)
(br 91
(k 9 26 0xc519514a484a10fe5145488b2ae1026c8d110e12cd913e604b988b0d248caa8a92cc3647304298a51cb923a33c33ce10d595619428447b1e2cc1f943055a7e2269c8e525e51ca19215cc2cdaf14f55c2587b31c3452d0e51c25f8b998128e5ac7096509f8d617cafa265ec44cab1471724a49892725e4fd1d13e48c272a194e4b42e4bf34c53c4e8cf18a344b08ad11e5cc439272ae4b4a59671de2fcad91d1362d81ed130a126c5388998a09b44c4794d13ab28e509618a8d87099e474484899a621cbb1230c5484348b92b63848e93114f18eab94725e4b4226629de29e398629b21de26d1b19e5780d45585d91a29e308d10b34e42ac5d8d22fe654e144c2ed1d0aa976988bf0963945ca3e23e4748992d18a21c1a25a85298e274438e523a3d87295625a4e44f9a610e8d81ecab8ef0d65288709648ca193124e14a55893a366c84c4a51953843688f88a2d4a291d14e34cbb0ad9432725148525e234938ab1ca25c5a89914e484a086926ce3)
(br 86
(k 7 23 0x2f63d98e9c94925e4fd0316651c23cb3a3228e9192b0a90f6718988ab28e5a8918a936427d3b0bf50c27cd10e31362a40f8b50a912c4e8971192cc728771b257c8d92b14e4385f96b31e284a383f10e2d4be94d11a26c6889f49c31c2be469663446c92f0ee4ac8d927172578528599567785f8ab23e394ca95f23a5244d8b925a1dc578ef1422a46897607e2d44b8af0ee1744889914a2cc5c94738428e5f8b914a3845088d13621cb1)
(br 71
(k 8 24 0x2269193b17211c38c97123394b985d90652c3851b0ed40c2061b85498a24410a4096a23e5c826d2311620ca10e350c50ca71660ca7698e13e68811d130c738c488d113a10e598b928e25c4191b294938718b33bc13e7189736410e308a70a12d4729472761dc348b912e46c938ef26431c6887097626c7295e10226cb58b90bb2bc768a51225581ecc52c426450c5987f2961dc8d997232528204528c214aca85d8ee51ce11ca2947b36622c4b89d1ca27c27c599765eca591912c0a51221fc3689f1525ac5709671aee2ca27d270a528e318708611cc294ab0a52e424e5295e13e7688994326c2bc9891918a31ca58cba7250409652a86172228528ed49c26ce52928197e1c24b43a9731025145588d8963b45c88305ca8681859a4e136a589393e1034c4e508351ccf)
(k 9 28 0x25c2c4528ee4b4228370a51cc3387189e17c3145d95217e458969360b5294af0372741dc8d0e329c2bcd10fe1de50871a0618a768d914b2d62bc4085f94f286b18a59da1364b8a19162d67790328e6785d90e15e48c294bf17640cab11312d15e2345a96616b2fcd91625f4768b93161cc162364769661da5588133c6388d8b922650852a3e25644d3b09596617e47c469571723b4b293b1ca89a860ed23a44c5296618c4b8a718e21c2fc67a760ce4d91b15e31a65c339564bc19e598f617e172a19168183b9431c223a8f8599a20ee13e8197217e49c688b910e50d3b0d92ac589c623e226598772062ac4e4d925659c8d8b11de9186ca8e0cf2e40ce4f85c99e384b30cf1b49f85885288711a5985629e096678f60a12e47f1450fe688b587b2fc2853b0b3164bd8338b331c49c9d8a50bf40c4d85994229c504b950c2e52f34c990e31364e4728831421420e4348752f6224aa88308a174549a61cc1d44199e3644c4918812442cc5596a142678ef2cc6c93927e534aa9572ca47c9d9132322247188147421c9902e8989da59899091204919550824ec778e3344256678918cf0be1dc4195510e699721520ce0d96347f2ae464c195b2de274b313e25c5a87723e16627cef242528294d33842562acb32ae4bc2ccd116a38434cc50ab26cad91b1021eca709187346c5acb31164ec8f8a710644c81858c8199e3d867aae4bc5c8a52bc6347194b0b6514909571b246c5aa8e0a544c9c8ab0992cc52d1d09639417d23116156418a189e1364f85987e33c57859855a26ab869870a864747b055a268f869a7626226ca70b504f2ac2588d0a93b4ad93b2465acab855906264538b30b333c56caf0a727c29e5595f18a8f8ad87e81889a8e29e9786987b10648c58d1f09b1ac2e48727616a6285b0a52cce331c85)))))
(br 137
(br 118
(k 8 25 0x40c4fc5d97e3444c9272c62dc4294b1662845789594309f5144b87114a6742bd032e6286b28578a59421d41f85b1223ec8192f4fc2aa514a78e316622cb725e2448189f2642153b14549c2dcb108313e49c8197e1312bca28871162ad211452ecd30bf47c3d8672ca25c7d93b13a1d4909a62ec5584c96607f34c3aa9616e938509621065784ca06244958ad11e6c85d8a11322bc5689d90a31427e514a98b317e4bd610ca2ecb70ad1724ec5faca27ece81b4b717e93834c6514b2fc478a1a7e2ec3ecad05fa7e51cb0aca15a5887da4e28a959b217e8f9ae18a2fc5d95f2862dc8f8911422cc578d955c35c364b71322344f8ab10a52c578971a255c818c51364a507)
(br 163
(k 9 33 0x30d072845488d0ca6148c8b917e2644f98f296274604ef2dcb594308d23250c7b0d749cb989704586c9765fc9386d2dc364604bb6ac16e53cd927e4c49386d1722ed650bf50c2ec6c8ce1b22d82dcd917e2bc5c9322aab985885796eb582c5074acd30589072862ecc34ec27e384a28c31722d44f97649cb989723c58c23d8713a5d55708f05b12e58c1fcd30f663c30c8b2965ac9da0e176ab83bd076dc36661ae61ae8c8a5a5653cc504fd652ecb185daae62cad8632d64aca592711627c4b95a0991a65b89f172224548ef15a2d42dcaf2ae234850bb1a62bc7093129a554b882dcd320ec0870aae5cc4b8b54a427e5b95747c1762fcd918a2dcab86195a47cc70c515718e23e5d887384624d92c65ac30cad0f665c7785d93b41c315191a61722d4568ad9864286c99b2e62fc4b8b910a34c55d6b2dc6946c91f0ef65cc491931e5cc2dd650ef34d8b097132958ad88b49ce30890b747cc695712e2745884298a18a938ef0c31766c8cb9675143645c97161449c4f8ee15a2ec5c8c51066042158535c35c61885172b084b8459ae5847b0c70c3364628bb34cfb0b709911e2a44685b2bc5d89f9421769889fa723842ec9113f5142ed9314b1c2c385793f48427257ade1862dc9492e53c0ee5bac618a53c25cd949c2ecd117227e52c9392120e514b18d11b216c364972144fce30af24227e4ba3e29616e6c95b1f649cb58911622e422d2b0d647c30c5b35c47c4855b2965ac959452fcf3)
(br 91
(k 9 28 0xa78504c08fe41c22c4e4fb30caf072b28bf1de1954b2d2574a182ca9c8fe698579624c4c192f0c55144b88c8c728a4e43cc9c90a938771c607f06b2bcd316653cc195313949cbf88f06baca23cab15a32e2bc939e609ca96c79312a650ca297f29e2cd630f331e53cbfab628a978ad97e2c6718bd92e3bc34c9795b2fe38ca78b3116639b2129514ad86cac610eb289d29a5d8594bb15630c688772d251463848d6307f2ac604c311e1c419c5798321c585390cd9aea08ad8c61764b8c736429a1c4439e6448578ad86b364509832741425d96212e1e645ae615b3cc9b17e10a56c4f8430e648c5f87f1767181ad4b2e2554c586c9761b4a289f34d3f0e32a64c45f95f0e622c4b9ab32e3bc7d89f98e59cb594d0d950ca79a10af52c52d8d0fb5cc9c9271a6908718b18ef364ba8ad8ce1de314aa91d2ea2344289f132348e117227e61897a4e1764e87197e2c6638b3296284578ad9f6ab89c8688cc9569f9732464a4c18aa9572e659cd59751c2a085d95e15635c8b2d61892ad5b1311ecaf85d9de0d12be7988350c4fcbf1661567d86ccbb2aa2aca996b2b622ca194131c2bc67cef1a22fc9495333659cb29551122c43f9570c73ec9fa964bd1f)
(br 82
(k 9 30 0x2bc25cbb3cc5794313ab292124e23c3cd730af63c3654b0579b25a8bf2ae4ec484b188715e1c45da062b65c85d841c8b3144e50313e23ca19191561762bcbf0c52e4d706b9b2598d109c941364d308f15b314698628e12f623c8c94310eb28b531c49c364799032ec6889f13f30c5c8bf2b41b26b87d8ab15a638d11862fc23c9c92f2622d48c8bb2bc2bc9d12e2ca2bcd316355d290fb1ae27e6985698e136448579e60d730c7d9071e6186818e11361c4569711422a47f0b321c1acb51722fc9903395653c2f87111e26449caf8d320e4648187130c4d8a91292cc34cd10fb27c4b89d083a7e7986395e20e5a8b921452ca286c95e3145d9de0c3224688870c72e45a9632060864c8ab07b0ea69841ab62ca5f84c88768441c61b1a1a65d8b10c712e6c85f8e11365686c9e62824c49d98a10e27e5f8ef12e27c3891e2762144c88f274364ab8c317e23d2938c31c114384f32ecab84388317e818571a22ac7d84fcf331465ce304f88b2063ec4b8d92ec2fc204bb35c63af63bd1f)
(k 9 27 0x31c618d71a62fc3889c942594b8afa1843f9193521f6c084a4b595e4487507f2348f8bf1666288f92218e30ce30e317e47cad056ca15f4e11031a656c948e308a2cca90af2ca4a58f08f1ae2b4598f316a58840d6b10347c798b31a630c990a08b3264a18ad1432d4588d297e18e5484c8bf3bc25cc50b52ecd910314518e5583f8ad2fc38c990692242b49d16541c264d90c52cc7d88f9de1b279863877a3e26cd10bea623bc959a129a29a8c9452861c6a09860d95f4bb17d1660b527cc515b2842d48731e2a435d6b091264308d909f17e3bc30ad228a798b489947c468ba1312145d8a123e4ecc094b3841c6618d90bb21c548aa98e1cc5682cd5b35c5f8a0a3e2825f4a293f24e3cc548850d2284af93e0e6b586291a16b554e148431c31c5d1ca1166195715638cae89d176948948ad8bb51456d6b0c3364224e323a0aa8f8ad2ca244b120452c4ac9c8af3648c9712ce5d4b089d0af314a085c95d252b286caae2ca71877ae627298877a86296514770af0995bc365454ec55ca28a2976c185c8c718a8f84f8a99611b26398b0e153ca183b9ae34d3f0a2a0e35c4e9431e62825791f56d23)))))
(br 95
(br 118
(k 7 25 0x22d0305292e34c58a765249689d8d26991e9d85d0f61b43f94915a22c8308b2cc4749f0a556c07e4c88352c49c69a561a66c84ea621c655821cd90f65242685b1021fc479ae08f232718d71a6398568a52ec1765c92b0f62cc7199e1032643987f1564c44b89d19e1eca48bb26c0ea6988f2bc22c678c729654c81a0e14b33649cb597314e2244f9312a6294d323e25c8389b2ae2acb7)
(br 163
(k 8 23 0x4849f9c630c29d270d741c778294bb50c2ed2b0ad1dc4ec990c31fca59932f613c839632644ed8718a4c4a19b70d949c5387f2922ecd3071a764c4a1872a4e22c384bb0d92b43f871a924b87195723a264ad87f1ae1c69fa3e07b34c34cc31162b4af0a51322b4539491b227c5794b31c2d66992d1c647c7796e06953c61d2706955c50d631431a649c968e501ec9738ccf1622b53b034a76384b397619e6c91d0fe2bd1b0e12721c28d89f9a618ab194308347c58c9f9ae1c25c8a1b5a1c247d2113f1764849c9491c2988619315144a44356352cf3)
(br 91
(k 7 20 0x3f91d15a27ca99c625ab5871a525eca588b0724e85d13e46c2a87b16229c44872a5a6985298a1c66786ba0e2ac79814aad8274f31ac4394b4fc8387995629cab92d1b21ec679631668f81c65a4af9615acab94510e53c83a7e49c598d318646c3d92e1c67789b)
(br 82
(k 8 28 0x9f1760ba23e0e21b9760fe114c518356ca92f61fcba9711c227469aba0921fd1b0af52c23e5da42514f305d9e6ec85da761766384889711e20c1889f09147cad079a5227e3cc708c52762751f21c236478bb2d42067988328a49c4d87715e4ec9595b23634cd114e0bb28a2c4a59e6152478a715a4649393b25646c69a5a15e23e9c9412861dcb58d70bb4b4a29270b54ec7b0f30fe34c5989d1365149393b23635c9910755c314698af1322d44892d30c31c5a8a912e27424e4388c986488488771a63d83da3e10e1ec4b56b58c244c196b2322a4ad89d10638875c819328e89f25628649c4489f18e5688f9562362ac3b83da5a5d8968969225a48e91928a46c3f9e6086949c60e32862ec598ab2628d8ad18a2d48392124e514ef)
(k 9 26 0x13f30c684e138ca192b1662625d94b13115253c5d887286818a493649c3145d9ae1c67987090347c12d38da123e40c5d8cf232136a4b66292a28c88e1132228548a498a47c308d113a5159511916968463d6523e58847ce31455a51d10734235cd9050d551e64ec93b42624b49411b21a4a287b4845546b8d911f41c4e8ad17631c1864591b50c909b32563cdc51273bc0e26c856a922c44d89d186948568f30ad23c6b8b11b2474938938d72ca8185887b41c2b47115b26c4649911f32a90ac64b4a493b08f83f3cce108f35c2244893219e8c88da4e1e66887098a09140cd90991ae5945d8891a23147109913e0fc819192763649395a15b364630bb23616ca592712e3d8818c50f655c9591b2ca2ed070968c756c9b1741b4719a61e647caf05d3bc3643ccaf0b134cab8e309c9c28f89d4a446c2ecf320e3bc71929242558b9067a32172718b315615a4086ba8647446435ccf0b629c968d91524c881af657c628ada4e1ec35d070cf46c9585c91b20e6986b9361565245d8e33cc34d2908f07b2b46289393e2642d89713623e102969e61e6838949a6708d28a723e49c5d8e12ae5789d8d90992bcef12d6b)))))
(br 144
(br 118
(k 7 19 0x5985793140c6b96e1ae6388f206136a185daee2cc588c505ba62579731124ecfb103136624a58b713a50c58a9e2b633ca38d713693850cfb46c06d53c32832a5a28ec79732dc449190d949c9d89b206698988ad28e4ece3)
(k 9 31 0x2a56f13628424eb795525a3bc598c715527c1c27197626c54871afa28430cd92042de9d9571b22856b063a72528638c32b433c31c9689689713a618d907f65ca79c62363bc872962aea186cb1a1f693862a0e2845296e15f0d92dcb989b262464a18b115a618e12d6284f349c9f9412962a4709852aa62c638b12ce4dc538ad1764ec6291913653cb58ef20e5790318312d30c6797218e0fe7d8529762cc4e85295a2e4629ae0e138c2bc5d0578ba818fb15a35c618be8579521d4628ad36426cab13a1c65881c25d8ba7986397216b3148c8e10e620c1ae6191e2065d9532e22b422d430ad2cc35c56a7628640c8505d9f68d89f8b0a8a7994a0d73144d8bb2fa2fa708315812841fc708e52d44c49d0509ae3424d96220eb586186298e35c0f6449b2528555a12826347289d0e135cad04fa7e46c7188d1523846b9e6408a192d2ae1ae6c9371661767190716331c31c9b2e61c65c86b99e22ca584793f19e8d8628d718e7086186c9c69384dcfb0d733c364f32bc55c63a9e5bab60bb18e3144793111a38d030b120441d631561ae5786848138438d3b0c763c262529f61c67789c97133c38c4fc638ef25a2c4538a93846788b1662acad87095e52c838a51b235cb70b71b225c5a96b28279a3e0b12dc839a62a66048d8e125a56cc788f0834ec2bc9d8d333cb989f2ae47c194a19de2c241c8518e14d2ea9d8d92a646cad08509627c3b97b11616e11e2d97612e2f94310e46ca786185499e2e53b08523622c690ad93b55d2711b34c54c34d2736454ca095d0d28f9c60c335c5798b2e61429b89d9de56c938c710a2b4ab91f236a586b8c316334c4b88d0c32bc4b4e11724c4b994314349c9b8619c61ae8f91b3cd47))
(br 88
(k 9 26 0xae840a524b4819392ec4f85d9e623c48c8191d2bc938fb0b73842dca70ef224315490a726c5586296611e1c2b89912b62ac3cc7d99f20423c5d2be0ee3f89395e11e918a11f64ad471b22448e9293225a49389b26449cef08f2b438c6288f14228a9388b0be1fc4dcaf1de5b8b18e113f5150704e9de1cc4b87f132365671451273eca48ef52c29c4e4c540cc30ee25c51cf32a61fcc32964dc9592315e3067794f0bb2b627c56a7618a8191d0c559ca196f1661e694a3212e314478b315627cb591f15e4bcb38b72e42644fc6192d2364ac3f96751c5994b16e2ac2ec618991164ecfb09d91e4085088c986838b593627646c5589f1ca5aca18992562852713b097236b58d91cc2dca395e23e29240a0611951c224fb1368e8a496920e5c99e2e2464ed0b913221a5545288d986186918a298a147524b92d2838a384c8ba5349f94b28a5951d04c9425246c8a53ec51c8ca4e19e2ca52a06132768838385071fc104e30e35141fcc32320ca5c9272dc28e1c2a78c3256508508ee244a4853c7f364136a798a18a938b92322ac365451714b42ed0325e79830c991c62ac5d8b310e2e426457a46294768c54ecd30fb0d32ec618698bb15a16e3b89f1de1765483b93a0ba2047336434c6c9da2ca2463ec5696e275710d34ec56d2d07725a514b30bb25a8f826d5b24647c69a061e608252c9d89114e26cd32464ac8195e06d3b461a4e04128e2e8479022dc9492b33c15e798a916e2049388f3141f6769722d62464ed3f2565bca58cf17263c779270bb51c51caf0a19767686c9e631a6285d8c51da69a920f3176a392f2ea5a4a487f14749c679431914fc4ed830af3141fd450994a433d03464594234af20612b67c51d4515621cb48c31dc23cef0e62cc4f8819ca1b451c7695a087292509b20ab5245284114e20c4d8b329640c338af1e641c644d323e33c910709421b4994e4d7)
(br 151
(k 9 24 0x18e12e56c5d9c66392929438cc50a550ca58968a49767986395e24e34cd70d34ac34cef1292647d838c8533c2a65d91d28652c56cb91f633c4b49b0d32bc34cd71de5b869a0627640c314fb0b933c4c8719032945b8d706c93b21435cb734c5252d0fb1a626c5b8c72ae5785da5676831d4f2be2a4778e125a35c9da3e14334c2dcfb2962e45a8d114331c16e6c9ae5242ed3b0fb47c34c8fa061432766b8e31723445bcbd8af29663869a0647ced0d33bc2eca49191564a48104c9a69586c88123e35c688e33cc872d60a538c40cab2960e34a4d30d33bc60d3b0c71a64ec5dade1b21c6698ef15e55c8f94b2dc2ec8e8b727647cc78cf3ec38c568c749c1367d8d30b738c6285b90a1f6838ad23e31ced09f19e10a6387197629ca293723e52c47d031753b4515071de408698bb15e9588eab60bb14e528d131e52c938d33cc16e6c8af1022446785697615e9593b12931c8f9ae3584f9290c53ec33c63a761dc47863a061a6798638e61f68f86796a56c6885150723e4ec968e110734c41cc71a21dc34ccf1ae55cbb01b98e3ec948f30362045a89913e3b46895a23a35c5d9432dc34c9d9de0bb34d2b09b1c23145286395208e4f92b11f1fc7d93720618e3844f9761da2dc4c8d10bb26cd338c5d)
(k 9 30 0x8906194511d594c7949224fb15655c5982725b986292798c71562ccc5276186818d120e0ab15e294c516e7645992d2766b8072798d33156b0d3027c8316f1dc56b166b8a115f4aca191b0d731c27cfb0c70d32dd070c59ae4a48f1072d646c7d8a123a5788389915a46c59a7616535d2712b55cd91290d934c619de0c53cc314d71a22bc638948ef34c8d90751c0fb30cb516640c2ccd70b546c6987095e2ac5bd3b07d96aa38548b520634455a3a1f6284b904d94234c8c9453164b46c957156394598ef1ae5b8628d3206b58b2a4e6788194316e2cc9d8e147c1b4364d729247c488d12862b45c90318a3165785c9422065586bad641c40d3b08395e4ed1b1074acab8a1881a8a4ecb33b44fc2dcd335cf327648cb98b52ae46c57830d650af61c6b8a393e7d835a860c530d2b0b724e46c57a9e15e3ec6b91e16a30cef04f84f11e6b85b27648c8d83b2e62bc958ef5bc3bc6b9361273bc5bcd70c54ac448b92ac3cc224c31b227c4d8509ae18a549491561865687d8ef2d4ab8b91fc1322dcd315a2bcaa89f0ce4ec4791b2562d422cf31f649c5c9572cc3cc3ccd334435c699631a24dc224b72e653c34c7da8626c919191562ccb798e0699ae20c318732e62e4919192365b92b2ee18a7d89b156384ab9492763bd070a135ca788918e5b92d23227434c9b15a5cca49270b348c6289f1723065793b1564acab91b20e344ed0ed076a9e63a0611b30cb18618a50891b25b89d0ef2ccb19a60ef30c3bca51c2b786992b3445c8a78c32ec41ca09395943ec57a3a20e3bd3b0fb29e2ac8c89b1c22cc4ecef4b42cced13b14f0a1a9ec08bb0bb06b52c7d9b248c525630a738453d2d2766983f1de27cd709498658c5294f2762e4598d917629e6b95a2863bc8f0af55c3ec3bcc549c2bc6b8c340d6714140c2092d1ca5cc5a89f1122e45b8af1c2a58a99f63bcbd93b14e2ac35cc52ae4fc6890712e2ec79a3e38c87)))))))
(br 131
(br 95
(br 157
(k 9 32 0x49c778c71160c3116939550ae2a462a06186708458939862e439825a32384778a92826788188312e0e4708a91de4a47b8c715eab8ad8f718a5581864789740c77b061c233cb1a3647c1e6549572822b44e8831722ac35d1915e5d86b89f18e3d8548458ad384cb0c31e6898558549862a4910c625c4184895621cae862b021ccb2a061ee8d86285b44c94830d033cc19e4ac43a4e23caa8c74b420661827c9d35c798971223485489393a2d44b8c70e61ec8d9133641844acf712e31c8d91311e55494a12206684a30ad152708848e10e13cc40c589862b91f058952658948f723658caa9de0d75ac1cccf0d7314bb20438461879a32186458710c333c958bb0e146c2bc5699631254832a8a2964a48491327e0d265852d456045e575145624a4862a362ea9c84c8a958433cbb0c55945d06797658cef11915e30c9595f12e22c5d91b11915a658579de3aa8e1ae3dc9f9392aa3448d87b9694a45a8b918e32c35cbb0f738435c618a917261c5a91b33c20c33cc32c446c27cf319649c32d8347c2e427c5193a224588589864e4638b533a60455a06116302518c72d20d25487993a2ec22d031571c4c54d452cb19452ae44c9f828cf72ec2a50313f4644ad0910349c2044b98a2326887b87b226638a2a5e21240c9393516a4f82d4a90f64b4709372562b8628a31e68f82d4969e61145795706e35cb10631e647c870bd9ae3844b8d10d2464a28912ae63c4fc4f2ce4ac4fa8e0830f65d9de1028d82d89725228c4891b30ca50bb19e1271166b98652c13a618c540c2ec4d23e24e6c8730c525c55caf09ca062ec9a8d915e25cf705d9163d87b8c315657c56a2612730c968969768c85598e32ced)
(k 9 27 0x1e6958949ae5255314621c4f851d2d3cc35d5b58c2bcb5a9616b34d2f0f36840c31a4678971ee3144d8b958cb715b47c47c959563b430c58d1f18e3bc5594a0cf58cbb0b732c57d1b147296cf8504bd8a92324dc768af18ab18b91564bd030ada3e51ca5a6a0969f8f711b30c9094119e27d470518af46d2927211b51d5716b0e42bd2f079a8ebb8949022362051f09e8cf32c5189b0f612c51cf32362ac409ad292a582e921137604b0939102d088f8798af5acb09416542b42a4f32dc3cc518ef25626cae855aae528aa8691e647c46cc313d32caea6a08b2bc2bd392362ac5195d27e5cc6395754ce10c34acd92962a44d8811e62eca08b51562ea2bea0a062069b879a5e0d94fc538f715626c4b96e12d2a6684a08b55acb91412a676881aae0914bd490b732c0d335cd94a428e34c2dcf71863b52d2ae314949532941744a4a9186504a98b918a2d4529c2a28a982ce48ad654c6295b26e4e41a5351da8183dd6b1b23b52d1412be36545081a6aa48a312b1da23cb91c21032ac54cc329420654cc31ae5782accf52c4d467830cd954c478a534c0d934c9eac63944794915a35c9a8ab4bc5ac4d4524e51da678e115a31c3d88729658d1f02a4d934c9a8cf2dd2704b4634ac2050310651c3d851ccf34c28e67a3608a174c3045102558978a495f2aa55c4587b29620c69ad62bc61b2a28e52c8d94a29252d650d72dd0901d4569652c44790e1b221cd718a0f6529572a60ef1ee5786bad62eca295f2ac54c6ba06384554818ad0d935c77851996618a38c525e4a4b495d28257c1c8812ca514709e62c651c7b92925e5cc6287baaa2b4b70f72aa3149494727d13))
(br 84
(br 103
(k 9 29 0x1690911c21ee849291275a48c89bb0e514b3a9a29a9e98914b266604a295f276b08a5aea28a4a52f1450a114d6ec57a1252caf884b0e3948d8a2a4e1b2d4863aa61ae70afa47d6128a2bcea9c93a26f4ba9b5242464cc8579c2244b48a6b022ae778798bb1de38cba9914ec8d8479b211ed48d2109302515792425d52d14d27a4649095b25a13c438f314d1e69389123e384ba9296b432c5d95f26e11cd98b12564a47d93b0f62ac1aebe9e62127184f46b91e29c912a61ae31890941276c085a9c209f06b22cd716a31c1ac799732ec4cc1ad032ac424e30c738490ad618e1cc48946408b91092ae47ca98f3352604458e10d923e5a93b1c616a51827c39146628409ae32c384b10392445788486b97638447cb50b54ec5f4a72821762766295e29a27c129723124cca98a31a64684e10909c468b91961466991f2823cdad1091c24ecab87f2423cc6b93325a27c534b113b162a284394606a6648f161146ba86588493e35ca68f3146628a98a32d45d51c224174910e22845386b956194938c71762d45c8538b923415ec098a1424089d4d43cc72854d4b35c8f877a6629c15e79a4e15e718799212e422ce114746cb708b06909e5d8850ba1ac9385c95627651d8112726c26a7d9ae54c27ce305793622c5d91917248835cbb28ced)
(br 101
(k 8 30 0x2261348b0fe20c5a8a71a44b86d1561b2be8392464d40d24f8c54841a46506b2244a48105a8d2194568a728e48c418329ae0c8348b73dc29d2f0b74f427ca30691291749b05356b27c9a8bb28e3dc4093d06e2d4539220251562997727628c2288b0f629c4f8892f246813ebc9b2122d486c8655845392926405d5348c836a6a4892d2fa48c9e84516e484949621472de56c9992f27a4a453c9f89f0fe5b9ae18a4b8ab0832ec4482e88997d2044b936296468a708d1362dce309113634a8a0c64ec2ee71a9a16a948f715628a44d2313d28c1749942408538c1aca75e45044121227ab0848d3d5d45556708d27aa58c695544c0e4a314d2425d4c88bca7a5548d9350525885e48d0a32043289b1ae59c348b10829485394210a28c2dca708d47c9a8b11021942853d224e1)
(br 99
(k 8 20 0xd70d712325e5d94a1768f83d90625e1c6919c21c2295290bb15ca6a263dc4b8af2f23b45a8a50853144d8489125a43f8908f65583d84248135c1ece10aea986b8fb27623c3f97f1062ac9906d14aaa86b85c8f6568849130e33847b97725e48c518969763ec4c8a52be2acb710917638c5293b0532f25c88317910326cb50e317f4ece10c549c468299462967d85d82d8da234ab11324e2e45793b21210a6289494a2341b0fb1c25388493229e49c6b8a31ee7686b92f29e4ec539273649f)
(k 9 32 0x204799570a544c2bd032422ae439764f48f89b1da2144b85c84f27a26c1ca5595e21c3b8a30a542444d2305793eb195309f15ea38578ab21451c27d3b3cc1ca439091e68f9c62760bb3bcaf12e26c428f31029582bca52c43cc4d91310a204a292b0ce0b72944f88724618c4f53b0b52c42dc1a4a511420c5311340c44c5b09f3ecbb1da6c8394c52122945ba4e5f4a351caf92306e11476822436a765d89d9e66285d9094ac9e85d8ab3943288315a1131566296a4d414a5d8ed53c44c8107298a9387196218c9489116e7b88d1320fb10e4e8519da2bc3cc7f0a52c42bd130ab1da9d85b95a146ab8408469460d2528632d651c53d230830fe0d2228e223e5885895e1941dc5d19923c5683ed4727e2349e92f10e1dc55896a465048f96e5d85285182d9e622c5148f2be48c5096e2744885b95a25cd911f27a3dc5786b16281840ca526c1a49a8a505348c2284f9da55c4b8bb12f2424cc3588506b23c48d1f136284128f30852bcab09f1161142894d28e54c4b85717644c4f036956294a30458a58af25e3dcf314251c9f0af0f42884f94606c1b8450a33b44b8bb17423c818a52c45ac91a12629ae0fe1625b9c21f6424a70b90b929435c424af10e628918ee0a348caa93d29a0da97a5a1723285290a26a28c510f325248c5d0819764686292325e4a4b10b111a4bc4792910a284628f351c2ec20c8711e6c8a713214223c428732521b428a9e91b27e4bcbb1ee2c44e88d0f75cc4488494a1ca35c848852bc4cc1acd949c5385397213349c2429f94b10aa28af29e1727b8a33cc514528991162144bc949b28985086ca4e9b82f88f15e2e48491326a54c4382d91a3dc114a11462126046d20cb70af1ee4849986727a4ac6b8911c62c4e10a13bcd3))))
(br 150
(br 147
(k 8 21 0x1650c30d733c8487197255c5b9451b22854d3524f42b613d58ced1ca9d8f30e352c848abb1e624186b58f3514698b70b7244579e646c7d9031462b4364c30d931c848b915738c35ced535791631e66885dc719da57c818d31e6a482f6b289d8c35157914546495b420c315e31c97af24ac7990914652cc888729e29c698d13322dca504acc33b44f91f29635c7186ba5e3bc364d312b6847985583188f15638ced1ae678d491f1da2e8358cf5ac3b46b8d33dc1a6798e30b9634a296b09f3dc51872a365ba8214a504345a92922dd39)
(br 119
(k 6 12 0xbb19e2dc9e89b24634c4384796730c51c9591b48442448c5328c2dc5289910e29caa92315a26d2f06ca7652c438528ba2dc918c329a4f545)
(k 9 33 0x10929a4f93d2ca0cb425230cb2bc769450ad2ac4e85684f99658865a5646c4bcfb0d7156a08999232e47188d99e14a33cf301fa7e48c57c9f15f23c8d8b399e4249b98630c9e9552ca534bb99f2665d4b398329627c7b8d119ea38cb1472f264427e79b126047d8b18f66b91f1794bca786197938c3cd4123617b35ca795e28a3cc55899b3229cb98f718e5045798323638d971632f21ae7984f9865748f8ab30657ca7a46167146b194f4e42ca1345b28a22c48cc717b28c294678d1172308508da04a5ec9d0c757c51d3d12364448d39424b72761760e640c51d3310e6796304b3cc3dca317938c1ac6b99631c2c438c99a8e4ec51d652ea2769e9862c64d8a3b4229e4ec9988d94652c978e32ea4f430cb114f2244284298e5244c827cb132ced0b915e5e4ba8b129a38cb70bb26638c7b93d2425d4d89a9302524d084515629c63885172a28b38cf29253c6b8bc94d0ee21c42996224ba9a90b12b49e8c716e136a286917429258c3689f2c4538ab352604428cb1ca2dc6389d95a2743485925e53c811471561ccae8a71364bc7985953b30c30ce31455d43b4c72951913d0af48c3cd2f32e534c189192f56c9b85792f2463ec33a8e186638a394e16e998e306912256c8192b282678a69632ea4bcd89332aa56cb393d0bb14d1425b8a713631c678c35e4464ab0f357c555c50a51792aa9789b232d08c7a4617248d4909b2be1ee5596f089264718cf5054508d8f351c33d5d1563125b9552724f4d08688b95043643ab521722822ea8a18e4d8aa9472662bc9c8f30c75fca50b91629183dd4721a284aa991266b2a9e28e27a5d8fb2561569982798e14a51c6b0cf52c51ca30a5146132bd8c72aa578294bb17433ce319614a6885193d30c4e45d84c906294b7424d3)))
(br 51
(br 183
(k 9 26 0x57c2ec2bcc71ec5151929e3eca693524e2467183d8b938418cef0bb35c3646998a24629e639da15e28c102af863a464bd130af0942947b9361ee769350d32563ec7b8e349ca78519331c649d772ac18c57d131ee2465199606994a918e31c23bc5aa8e25e156699471da2d48f8d91a25dc38426cab32c32c768bb11e2746c8b548c34c990bb11f22ce31de438a28f71561a6979350cb38493847893a5e6b897a6615e7186593f11658ca3ad625e8f8979b2142604b294f14a5147b8bb17215e238e323243447a463bcb109caae1ae9595b1774dc1f693a7a3bc9989392b1f65d4a0a7e0d346c8711b48c2469ea8a256848aa8a2af24347d8a298a67c478d9b025dc7693551c2bc51d2b27e2467089b0ae2563bc4b8a32b6af8c495f0af3bcab8e127e478d717949c63a26266196a392312746cad8a3a563ed6730c29c284bb0871762e8a391b28c28d57147256618a392b63c51ce3156998af1a615eb99652ba2728d98129a24e7297f18151c5dc770d752c5d86ba9e38d350bb23638c4c89d1722ce284488d721c30cb514e2ac6914705d04e6990a11b30c939b20c630c718ab29e244b59330e151458c999ae424cb0a39a6384619f611b30c7d92f1331865d8e314e18635cab1ee1c235ca320438c28c471f62bca58ab0a33dced33c30cc78af0a549cb58ab14f2ec7b94b0cb0d934c998c314b33c7b92f4ac8f85194b0c538c658cf08f30c918529722ec8b0b19164d4a78f7226ae8a68629022c6ca965172186a08a525219635d3511351c998488b53853f0bb16a32c618e108d3142c49b0812ac918b9514f3)
(br 205
(br 67
(k 8 29 0x14652c3888f1322743491f2063cc418cf0ec7b8a1076a26514a788f25e1ee9d91f0f7384ab1b223e688619361f628ca792f0fe47c4d94b22648c7b8f31565c8a506b0a31567b97713b23c57d4b13f5fc91862a5e1eea7855a3e1fc2e4cf35c40c2953b0ab23458cfb1960ed4ecc523e18335d350a391f24653c458b10ecd92ec23c5188b09e06c178832563ec02ccf49c2b4ef14718a3645d8b11161169593519658cd30a313b2ec588d31361fc978632061026785c93248c2e4d11b213e6186c95a162779c60973147d861a6a1fc4242e4bb2ac918519c226c19e61a4e3bc5296a13e11e619231a2146a38659ee2d4978ef14a9b86186b0862ec57cd32fe2c6a785c8b133c59c9f9f619e7b8618cf1f64d4e30d314732c458bb1f64dc938e31fc40c41a3e276528ef08f48d1b)
(br 123
(k 7 20 0x35ca32360d66385d9da26c718911ec1ece10a7264294b52ee2e42ec8988311e26c4bcd316b1fc5a84093538cab04d98a244768b515a2c4d90d351c1ecd10bb22628c4b8ab12f38c9d870a6a344a388ca463647792b24e4f8818a30c720c5d8d328e0815cc35a366784eccf0f627e8989b26e51ccb0a326e204b594b081172558e30c52ec6885593732c2ac9f08133cf3)
(k 9 30 0x658c704e4c52ac18e2446b1123bc6289730c30ca38690f65d832cab17651c7691a1da3182e9e615abb8d909c98651c4488d1ae3645d99e9e85393234430c9d0831c631c6596a1e65289993e1c2918b90d319e4dc568911c21e6384c50bb1ec40ce318e0f6a592b0a52123849b0529766b8ab1491c640d270c70972ec55a761a61de5d89b16a1f64f8e31da33cd94bc11ec792729640c6b83f29e1fc658bb27e1ec1ed2f0c726c798478a518631c4e8ef24649c9f18328e32c9f8ad16a4bc798ef13e1fca5abe0d70d73b47186298e35956898274ab1762464c863c6291e60cc307f07f4cca505da5e2d8508ab9c27783b9c618f246104a13b42ec0fe5095634c6299e19e26a618e126e48ccb0c313b4cc70927122274948c719e3b49f31c568a113218c79937292234a593d0fe26c688a724e33c4254d0cf244718a497232ca09231271869a8678bb2466ba060ef30c38d3b22632c6789d92f1c627d0914aa384f82d93729427d271a62044c86399e1c44d8a38914bc918919de6c946077196418d312e44c558811ae3b48189b14a27653cf30d313b25c559a14bc9a877a461720ba6b8e10ab32c9a92369451c948d327e4ac819351de32c9198626a40c9195728e26a6193b27e27e658699ae1a6778418a3a8a67825ce124644c4093f16a2944da52c7838c911ae1144b8a50d73145da3e27c32c488e50c54ec799131de1da6b8bb0cf2e438c971631654fc778a320657c5598626a1ae3bca10a133c4f50321a594659a6a68a28558453844f927226186528ef0fe2ec4da721ae48c799811362466190d0812945a89f1c63bc9d0970a134c528ed28e4ec7789f24632cd90a718330c7792f4dcb1)))
(br 194
(k 8 29 0x1460fe5e4294d32ac278af0ab4645e59d21a1a6478a39f629e719770d335c4d855a6a2666381ae768d09ee29c4e8899a236435c9916a1ee638438cb13d5f06b90e2954f06b8a297658c89abe53c538c090d15617ccb1c64e4b10b12962acab9a53124a4af0810ab53d3548c34cafa4e57ca79a62846c8af2565a49987f34a65c718810f73445a9771961628c8528d628c57d130a549c49d353cc35cab95f2c62d4a38d121249d1f0a598e2d45d9de21228c5d93928251c79863a2638c579351de49c9f02c4cb1c63dd230b90c64391f065a46458af865a9628c9391f3cc0ea58a6a2ae528811de14b4e4c716a1624f9c20b92660d6559ae1722c4439391ae29ccaa4e24e4ac49d6b0b135caf05d5274d4d30d1196518a791b256c0869127172a286ba321ae9487692758c284a792b1961acbb8a3236465470a33bc4d4514bb871ac6a398707255c938811ee1428d8c70751022d4a33840d62056b424cf)
(br 216
(br 118
(k 8 17 0x4b92f15622c518c72962ca6b85692b48cd708730c26ca289e19640cc523e0d66385da5e10330ca357c21c55a7611a3145199e10a27e52d3b18a2bc2ed1b1965a4a689e97f1ae48a3228a4ac9c852a5e47c5788fa52c4848cd711e2745387b08f2ec6191913e2bc9790314938cb10cb1492749795f13b284628c711229c6889f0894e53535cb933cc88a70d72b44693914a15e47c4e55f26a5886ba1a10626c568a55dc146618af3ec44c5893b38c4ac9c9a219e38d2f0cf0a540c9f0cf3dd27)
(k 9 29 0x911ca2063ecc70ab1c26586298609e4b93d0a10da234a30cf274688709272b4384a70af9414f4bb0bb19e28cef0b90f731c9791f14e2ba6b4bb16a276578ef1a232225e7b9a627634cf304ea66314c3294342bc94929a122a289d14a408b533a524718ef25e26d8f09a2768f8529762bc534cb1720a54ed651a63849c9192c4314a0840cbb2ae528e11412125cd4d14d28cc08af9960d7176295793024649c9622bc295655f42d4d68ad07e6242d8a50a53bc588cb08d9332ce40839aee33c5892f3144d9191a6196519491792bd2904a0488c335d33133384528f326e47c1ee2ec57a9e9f8b493f4bc4bc61a062be8d8af8d718a3cc9786792f40c9982a9c62664b87094634c4f8348589223185a8c33443bc584d72952713f06199625c508af24433cb53023844cd4b09d3dc2c5030b53cc1226791f16a27ca31392d29485a9c60e12846b8c327a6389994a16238c7990326616c4189c9ee28c9e97619630c694ed350d30d70be2525790d23e5888515a22c2bc8f09c976528528cb13c3dca70cb15e4e4a09612ba2b4428812264bc478a538455c8f88f15a7187092f1162249494f2c62045288f15e2e48983852f18cc70b127444cb50cb26a26c5893e09e7782794534415e3bc8196227cc31290c34f42c47d9962c66986b9ee294514d106b97232c619422d452c6b8e147c8706391e344a58b51864ecb18ab9760d33dc5f1094cc3449a93e16a3f92915b2bc30cef0e132c35d1f28d23))
(br 88
(k 9 28 0x49c6baaa35cc329e9a8618891425948108124ea286b8fe26c07cef04526a708a28ba22630ced0cf2d43bc939b215e28c4b9453145952313532c3148993316a3dcb58f324638cb1a9616b63c9a91312321cd30b4a761ae919892ca1ae9a95b464524b197518aa38a50bf98f35c4d8ef15a27c7993f28e4ac48d452b61aeb189aaaa5946591318ac089d8c325e3845292328e4353713b2d6714ca8ef19e5f4d689e89e5a451d4534235c6992308ca8ac78a5886a764e92f15f2d62047787f13e49c768af0bb4bc4eccf03f9c2a383f9271a66ca9207b57c628f329614269aaa1162e48192714a25c5da3ebc89d84fad232cb29912322d248872af253c524e12c609651c8c9490bac688c84a1865a82e4cf2746354b14714b4cc9a9871aec082ad491c2868394c3af252c95a8a1962bc6194513a365375340da958d727655c4783f9de61c34d4513e0a34cd8f09f4fc5291f0cb26e47cb509a18647c4f92e27e0c64d91f1de6c86945a89e57852935275290d30a557c489270a54d451c46d5f1a132c4d9c210e4d54b26e5a424491b2219630c4f88f0163bc5d8cf4ed39)
(br 123
(k 7 23 0x6b94a28e629492ae28c1fc518912361ecab9c247c2ed3b0bb20452ca39da14a688629c61e64ec9f0d13bc314b51232b434c6b9b229a4a45ace113529622c5da76276898919a6638698bb33c234cb0971ae76ad62048489394a18ca4989091384215190a53cc3f89b09b38c4bc819a64a465899a6a196568708cf2d423d2309192f35c5389115a424708d331cab)
(br 81
(k 8 23 0x40c27c678c69786314e4cc638cf12c60d8f0e1264424ad94b09634c579410af51c7b32a1765c85792226c4bc1ec9f44c34cf30cf35c1a6a38959f64dcaf9132ae4cc3889b1de2668c8959ae40cc308123235c4e8b91762b6628d920612c2f92f0e247c46a761c232c5c88711330c478f313e47c5da4615a2122448114e2e5271270cf384698c515e1045c871922558578a3889314c489b24647c978810fe2642e4bb1c631c35d1909132c244cf15f234ed063abe13e57cc30c549c7091912f4cc4bcef0fe51c364f315f47c44c9c92f2ec30c0f5292ba6983bcbb2d4a5)
(k 9 34 0xa2840a1238451c9129627e52cc08a112218c3f94529e0fe698cb21212e70891936176678ef21c26c508a731c29a508ba1766c8638b90a133c33c850c709730ca398a27a558508633b4285231b21563b46793a57826ccb0fe196558639861de4e87d8c70fe26c6b95e1de5d86b972364ad05790e68852caf19e174698971b21724d86c98e514558d114e4c8314e31a257cad91f1da31c939230e12b49f0f31960d615a488e31de53ca291f1722242b4e118a3cc4c8619b218e314af88b172678948f329d3d1471a24f89e15627c799192ee3bca3863246344568b929438c638cb13248cb504f9c61c2358a79764ec8492b0e3344425230c53cc6c9270e11566b89907d85b2ec3d92315635ca515f0d649ccf1233bc2ec4ccab09133c284e10c61767989909b2e49a94f12b48cd30bb26a4644d8c51352bc26ce10cf4ec568d916a3bc9f89f9ae4382bcc51a61de528ed1ae344568234a51632124485799e3b4408d115a5d8688d316a4c8ba978af8d65041288d23218c3b87b31e8189d9e651ca792f1ca2d46c9870999863cc6c92e52c1c2279961963f87684b89e57857c971e65c8939a21867785da460ab1ac9798e1861ac48caf15631440d2f34c16c9795f29634c708970c61fc919ae1764ec5a46193d0ee4ecce989232658a692e31c978a39c628e7984b87f15e6b85287f12e2acd314718a708448ed1369188218a32c4794b2c61964686313253cc48a109711eaf89b25e142919031e634c6886b94a09b2ecd9046abe0fe6b95a18a708569de1de5a90e0c313eaf825cad32c4d8af0c538c688ef25e61c91857a96246638318c312232c639231a26981acc32642b4e10d909f38c3d8cb2d42ecf30af0ef2ec7998331229430cd324e3845b17513))))))))
(br 183
(br 40
(k 9 22 0x5a8c517249c848990e52ac2ad2b15a0c547cf30c544c3cc4bd1335c2e4384ad25611a628b606b2dc8493a18e47c21c852442dc274cf18e2e4fb0d70b733c524b5122348478e12421ac5387116e33c1c49598a34455cb90d22ae4c8b113a618559564ac590ab33c8482c85b9f63d91b0ee0f33140dca338c19e5b8b9162458459da172318b595331c31c3154f48c2ac93a2616a2dca39de27a1468d92b0a996e7d870a463cc84891a26246559861c62ac9c9a25782e8ad1323bc6388516a16e3b9132461121b4c50c52421c44c8b91622b4c304890a4093627a4cc9c8314af2c6524978cf51c44d950994d415e139ae18a2e52709d10a29c9396e1460ee589c216e1ca91a1211e214390578ee1c45d0b9344a29a61621ee5142a96e48c1acaf0821322bc890e31862e82a90a15e3a81fcf33142446b876a4e574949461da11e58a2624633c5b98e34428c514c30691d44d96a18e569b215e44c3489b246162438ed18e246558b710a1622dcc309b31435cad0c31a60e4558ad16e26ca705889b744578a71123145b91a1222ac810c302a95e26c439392c4ae93310a272538390af314302a399e1169a85696e122408c73842348c8568b22245b9352c2122a78899864c85382c9324f4708d31ae24509113344cb)
(br 29
(br 108
(k 8 24 0x266186528938618a316252c204c5654f360d2954cbc9692c24dca59492ae554c5b5216e31d2f0593b43cc6b95a1e6958528a329a5d850443a4e48834cb71532942dd2753c2dcbd92f2be2c657cd71dea386194f2662c67992b2523ec3f9692f63bcb5b021e62ec438970bc94a408d11962b44c8a392234c7684ca5e31c1fc4a4c31a6588a3b0289830c9d35234ccf11b0f329523058922174638659761c4778c508f2d4918b703f122162698650655746588904a186538710a53149385b8b5132689e616545)
(k 9 26 0x970c66b8b51a242858d5f31c23c870fb2dc28d1b1571ae7b8a39ca10a34889976156a7835c851fc27eb29730d266ca38c31ca53c5d9c60ee778638bb33c2ec618d12523dc2eccf4ac97825cc30a32ec1dccf0a7214a5893a363dc7784b9c626a638559a20d276a9218e4e46b84e9861162e4912562ae5d82acd71a4978a489933c5b0b71c653c949531460d6708d747c4fc49c2e4d747c4fcc315a27e4d92f29e18623e4586911a264408b10f64783149d1fc28ca70c3524488e50b7226514619a22ec679e619e2dc314e118e1366b8a514f2ec38cc30799c24bc529533ec35c429da1a2314768690518d6264528b90991a43196e2c40d61e92108e31c588fe1e69786899e1324842645d1625a82a2a60b2b18c529635cbd8d11ca18ca78f71de26c798c71ec30d130a315a0b62b43b986394b583885d3cc2dc9b05b35c08e79b0e19e30c7d9761ed7d0c50f626c518a515a14a7d85c94735c5d8c7226468718871864b827a7992f2965b8b10d74d449ce312218c898529862eca78c712b3441049b08d0f61a47d8e133c4e4ed153424ab2bc1372bcc30e32dc5d857a7a09a978a70af25c32897a6a1e630c5b0a738491823c529465c83cd2f234186578ee25e44cab0a352448c718bb14e31d850b933c2dc9193f2c656c9781909a4dc958cf176314349ee29e4e4b48e123644c9f84d266194369452c43845292326cd30e135c5d8d326647c718f7244448970708ba578519da29c918c70992dc2c8588af30c7286190a1762bc698ed04726c9189718e2ac618e144c23426cb10a71c64cc7d8489e67094f0812ac4e47da4630c2bcb72b4264448e112230c678d3424348a39131133cc9994124616e618a326a5a89585b8c22d428cb10f326c3b83d10209744ce50b74242dcbb314cb))
(br 18
(br 91
(k 8 20 0xa78d712f4cc35d210c31eebb91b0f3514515391810fe28c8d92f29e1424b97630253ce511a12e34c5d996146778518bb47c6054f23e51d4b1c65dc638a31ee302909530d72e47d91b15a27e6195e35228a4845a8b11427986397235cad8a315a1ae61872a3615e6889fa723ed270b515e21c728f707738c9f8ef0af54c3686786b27411a4d98e1323184488730c30c579ae1722ec6b98f1a269a1215e0fe698f728a48428c4ca7210a5a8428f659c4d8631621965684298e272778428ad15e2e44d8b11323b8438d335ce1)
(k 9 30 0x26ccf0b63445d86301530caf86188d25c234ad0b119e979392664f4958631c64643f9c22246c8190e22c44689905a11a56836a1215a978c09ca0aa5dafa0f32bc244c35042845d8910b63cc5f4971b211433c6d1a432c629732924a42c8c70b61a4389531b20c32ec67942264c7887282215450a4ac60cb3854f0cb35c2858b13f59428d130d330c46c89aae19e53c708b511a25c658d21421ec58a8a0d31dd090ef36428a6991b11b33cb582c4c552c5685196a19e7d86b0f319e5d8519a20771de298af1c20b644c358d235cc306189926e4895f15a2d4c08c53642746c998fb1e644c3187123225c718890e134c34cd90e12b43f86591a3443846198a12e5d8678c32c42c6488f615a25c25cb10f6344678aa15e4dc4ba9e0c52bc5a8ad0da1fc7da12132a28baa38ab0488b51a255462ba231c8f8bb0c70912ecd71c62644cc35cd325646c484439e628cb914b1ae3147b855b02348cb0d724e2c45d0cf1ae32c4b93f30c146618ba95e1724b92f14e17230cf30a1574284c70c32d4284ab079912629c29a82c4d30cb2365788998e15c8f8fb13a18e384f70871eea28a2894a12384c50cb3cc1626596718c34cef0af3642bcd10b11e628c58cd32e43dc438d31463cc658a718e5d87791b1412bca2986918132569ae3644e9531c6344628710c70fe2748d93633c2c52714e13633c438631c631c5197219691851d4f08748c46d272262c45595e14219e5c8c5176348938a310a10a38843936142628b130ced))
(br 67
(k 9 26 0xd35ed531360d72dc32caf0af1744093529e3b4708848c618a5286b9722d54b0e325e4dc970e128c2acc30cb2b42ad270af85d146424d31564d452d7724e28e7b861ac61a6528b19da958b18c32ec146979470ed2ec718ef0ba28e2ec2ed2930c51d4b15f2965285882694a698518af1722d55309b15e55ca98ab0da264688a31724680eea386352c9592729e54d8544cb91a6524cf94d12265427eafb02196b1937282196709351361a658cc324e2528488496e5dc8f83198f2ee718ef0a105d16e698a318667849cd314633d5346c0b22e8269866144accf0cf2ec5b8b526e18a2d4519451aea58134b70725589b0cb19e514e50bb186688a38e144c47c2154b2aa35ca296322662c524bb25636847c5c9a2529e60e13144e8b529e44c2bc5c8cb34c314bb0e13dc978d914f10aa28849a22c6424c30593cc1dc594d32ce4788d9de14732c618b91363bca994b26e4bca79351394f434c4887f5144acf32843844e50947d23)
(br 81
(k 7 20 0xcf0cf162938cb1332ec6285d96e48c2a6679862665048d89b29a48d8109c9ae94861b3e14a2529c94711a4f4a6a260a648ce51272265a89c9131294cc9e94926a534558cf2eeae8bb8c30c32d44d8b72e41a6938fb2524bc3d98116e48c5a88d2ee3cca71d4a38a510230c5c8b518a14a6b891b2e23caa8918cf60435caa8b5272948918c344c33c7d8570cf46d770812ac2bc6b95a1025b826cd33cce1)
(k 9 26 0x1de38cab1f6364688cb1a65145d9090af48c6b89086d26c514979270fe1ee6b8ad1e6114a505b0ab0bb1dca51c218c7994d44c18e3d92226a1c29099e16e44c908631c215e658910f3242678fb51c18c4d87b1de29cb389727a35c6789130c49c30c6ba2676abe644768592822261dc3f1c2186538a69121fcbb8484c3112798bba9612e9488d122264af13634c2f8a51131dc5ccbb1333841f84d8578861dc1192b0b64b83b8ae0be318a70fe1c2a48f323e9785b8a125e24279a6a22618e3d8ed1de2dd230619531dc3f89912126c7699e15e2465b83d9e615ca584ba2646c9583f0b918c2dccb1ae0c6538770cb1e6679ee2788f0a518a4d47988516a18a7089919651c18a558d30af32c5d8ef1ec4d4514d31026783ccbb21232c5689d2263187789091e22657870a6a35c2145799e6180d27195e2846c8d319610236414cc535c2d4e10af2b458c939e62124d86894a212212658d71e6a28699861767796e3583144695e15c284971361b25a85aca12443f85a95a5dc6892f0d21a62e648c6318a3cc778d113507e618508f326ca50a50d730c3b9190fe2b4978d10ef2d465a8e16a408578ad1a23dca59290634bced06315e1dc1b4709362a64085a8fe678718cb15b28a164c32643cc3ccc3136234b389e9761c25687b8f32942729ea120af3cd4b17315e3852f0bb0d934cd70e313f32c5da3e1ae314e52dc5d06314244c9181423d8c65142a8650ba3144d88916e1423644f34c18ce30b1a5e14e91895967266678b716a658174cb1722746286b1761945a8d905d4fcc7897072294558b73cc3cd1f05b8a72ee58c6b89b28a44c264ab23e48ca12ae2b4488da17624631865a6619e71897a4e246898978cf0fc2342287f12e112559a619e32ca70b91564c85c95a18a528698999ae2b4b71dc56c25c57a5226a938b91c235c55d4508f12e26a3b8af0fc4d4cb30cb1))))))
(br 194
(br 29
(k 9 31 0x658ab35c708659da488e512e2741626b8ab2ec2c4991571c4478690cb21435c53cf723647c7b14e1332ecd111b1461768995e0af23e6b8852942c45196a40c4dc57c72956638a39de17628e659b211327ca78d918e344e313534c35ccf8f709f31c848e114f18e478d91a238c13cd31f617634cb194722622c948ed10a27c538d90bb2265147288b14e658e109e46c848a29ee2d46881ae4f5633dc7298eaf8bc90943413a9a8639c28f8ef48c35c51d4f15e3b4358fb25247c6c8ef1c61de68aa60cb14f2ec63a2638c4251f17229653c8f95e2c69b8b18c795f2ee53c729ae5145dab624657d5315f18e9388f8af2e654c718a71762c4a28cb3ec49c5d8b3a128d8ef05c97b1f6595470af35c9b8bd91e48c9395f28a424d314f19157c088ef18e0d25d8b50523444f8268a5204264af0b21c434c9d0e332a5684289b0e232c5a90d162209b215e47c638cb384b70479a62e453cbb15e172bc89f1c632c9a90d1f647c514908a315a52ce10cb1b204593aa3a9651428e5b8fe4d42dd2314753c2dca7a4e1ee4f865a5229e99865a0616e8f9ae7982c4a791a2dc479810d212c518711da264264d91a20d72643d88f28e2dc21d270e228c9d16b1032c4e5048962364538990b15148d94f1a24085c8b74242c4639c2127244245090d2204708438e124e28c9909951432cb12d4cf)
(br 82
(k 0 0 0x0)
(br 18
(k 9 28 0x122938589ae6a449c488d658c2845691f3843dc8d97214b505650770f32265791913a11b2bcb90a329c2365782a1c65a8d106b9a6a794503911935c568712265d84392e10d2c44c8139ae47cc08b514e2bc2bd191ec384898f715e4cc28ce327c09c679de8d8e31ae60cc48fb26657c6996b1e658ca286996b2344647b0e327c778a79a25dcd6896a385c84b1a22ad5311915e57c898ad1de26c2bc2b4a316a7087b98e345290bb09d1326b8a318e4e4d286b9572964e48d8d351c2845c8a71564847b8d3384384f31a215e54c959471463ccb502e50333c65cf31de46c7b8e312b1e64e4d30f334434c6949d350af1ae1766043d9631724cd47147464a982bccf49c63827c9392219e5c8450b913a2c85698e55829ca09ee49d453b45342ac489ee848a79090ed29ea58cf9ee4cca28b51b229e688a7a7a0af34c7091944c4d49f1191c22eca294f31c2c4fb0d7196364688a11a62d4848bb28c4aca38ed1e62c427c32ca31766b865a261ae51d5710913c1dce116a36459cd10a31562843f8e531d5f0a32128689993921252cb18f71c28f8639de91850835d132ca6b4b585799e19ec097213a2a93913e2c42bc8d15a2d47785c88531c5d85c88d29e6888994f11a2c4cb0b118128493a8a28a44c6b8550e20d24e8af09d2d4d909914e234938711423451f09d16a284698390f63442685503d93a3884e8d25150905790a34c169130ad2e4a293d136134288690ca4844b8c716215421cb5384b7)
(k 8 22 0x2bc6899e5a8cb1272b438cef0913b432cd71a619e38c948b9246638a70c70b548c2788109132c439470cb33c9a8a39da0e269838c9f344f716515e1fc204b52dc23c2b4911963ec8f8811da214358b71ca9e819456a7a4c8538af32a264489b20b933c778e3136604428ad1b244c1e6698cf2bc20c49c6b35c27c4ca120d65593a0ea2742d4388a71026c8ad484424488ad0d716e40cb90b934c2b4c70912341729e8d116a214990ad364a30b928e3d9892726b57508a0cb155d50d72724786b9461ae364ad0d72742e43ab1a17293865a26122a283287220649c678ad272728659da28a5b84683b8ad15e5c8e52641d4659132d4b1))))
(br 40
(br 216
(k 9 38 0x16233d272f2464778e32ee6046994f1e658c328d72444699510629c5188522611231ce10cf23c6189b11f1c25685a9352321e6bc9611ca62842859162464818af112be8710a711a34828caf1a6214478a715a58c4d9131864e8908c71363946b94911a2449ea8a2ca5149e89b11a35d0917526a688b909b16a4ec314e1087204154ad0f724458cef0af212688129ae18a4e8718438ab1c67b97215613a62a7a0f72ac629a62062bc539861c24cc9e84ea521a67b91f15620432cb511f3442d4f328c266618719964a45e4e11de47c5a85aa6a314115452c5230578cb2ee6042f89b11e44c2a97f30c6b8578b1252504b09814ec23c8923e2143888118e1fc32c8d0b94bc35c408a70fe2bc4d8c72ac2452b0c32742745791910a6788c8ad3442bc13cb91a49a86398a4e41fc62a8a7686289f0c50c53ccb51021363899509f186358448c532c2bce508128c3945aa1209d2bcd70849129c8830a3234302578d7196384ad1393442f2c09620e52bc7989995a234ae972514b7)
(k 9 28 0xea51845912103274c306d08b154d306189d154d91810640fe2758114e35c3685a186a284e8c52343148504485b95a208b20aa364610a296e408538b71866382b49d95719eca87f0552ac4e8d3206134b28a311a388458389ae2347286d1564ec619320699962ac5688f2aa5144488b1de4e4b106c9ae4fc358e32ba4e49988b13a5149b24e2261f6588a31a648c274ef08f2ac2749f30c525350991da27c5598e145162618f71964d49194e4889188719e5892111a5f49189b32c47865a760a32c45393f55c22c9f0a309f32cad1561a6b585190215a428568b614e7b85196e1168f85b98e7081464e8ab30c2e8b742420627c9d0c53dc2293b22626c319450c21043b8cb11613c3024e86293e6a476875272264949b218a7286d11a384488d20b29022dc5195620660c7b92f25253c658cf18a9b861a8e18e918678a33ec28c93a762be2d6938870cb5f45392316b314315471de2dd0926a1793143a8c311613e6384d08258429c690c324431c9b15a7096a0ef30c5a84399e234a28d318e264d109f1f63444793d0d22c4438919864aca388188f34c30cab0c33cc8f86289993e47c558ed0c31a4d71471862ac4d88f1623cc6999e0e33dc31d1f0c735c478c35ac33c6396e1da40c6994744cb9))
(br 108
(k 7 18 0x16e6993a6b88f28a3b44d8970b72c42b4c708128c22c4897624e314b509915f2c4cf0fb1963147793719e38c5d8b51364f85694e0973148185a9764f4638d70b734c1552709d29c488488b528c2d45b88f2c4274cf30c33cc08b128a3153b0e316e1f6798c70f32ec2dc41a962b413a5b9622d427eb198613e518a98770b720ca585b136102628629e648d1301f96b594798a7322624bc8afa8a938aa8bb18a778224a312e18c568ef4eca5)
(k 9 26 0x958fb30c3ecbb1ee3447794b18e38c9185188b0939ae55cfb07f14a48cf30c5172394a58b54cc9483598e24e384a718a7992326e51cbb93328a4ac8d9ee226688619de18e2dc919531a249c9e8b928a44ce321454ccf25e13f35c4292f33e2ac2c5450ed49c8d94b12331c2c4cf0ef10a31cb50c319e718939a2a4833c689e648c214e3157554b3867a3644d4f0629331ee26c7718e38c798b722608b5947d9332364ac44c6398629c63d2325231e7187ba9e296a490a1564aca49de0f729e3b8c71464a49b99e2261c67b9755158109198e3ec31c67ca32266194f1492ae3bc8d92729e71830cef2c431d2f14918a7986399e28a44cb28f729e5d87b92f0fb55c908d2b984ea120ed28c2142d98e306558a396a4bc31cf729e18e778628a32c467cb911334427c44cc725e2ac5c8d129e718518979c6798a38ed2663cc6391b17238c7d99e0cf1c67b91b1f634a761762ac5b88b0e158c7992719e116a987ba762a6af8a98ab25c57c799a218a20d4b2361c633c5d8c73ed1f0c186cd5f0bb21d3f242618f71463446386187b15654cafb1e2a6539770c71fc4251f11f48c29c898b110e26c9a8d14bc35c5ac20c8149c2ec5b18a57c35d4b1da1da5c8849f66785d91321263c9d88c99e71a0605390a31c94aca4847b88d0a52ac2e8e318a0645d89b16217629c3f8ab40c40d351de1c29188984124229c5d8b153c2e4628b71622ad2f19e699da4f45a91b0813dc639090d23ec718bb14e13d4244f8f32dc21ccf0b730c8689b1131165885ba3e2461461fcb11ca25c7b81197633c428b723e1a4849ae05d9223b55f19e2245389f2722dc6890d23e1a48d06318e25d3b07ba7653c5aa6a16228c9791f13e29c5593f12e2dc639c2176116708a312e26c348852126985184292e2565a8d311a1a4798409ca21247c5b9761762ac589ae1462c4a7314cb)))))))))
(br 129
(br 95
(br 109
(k 8 26 0xa785695e2a44d913119264d718e5149f84c9450e233d530c74bc4ed670994253d14a4d42ed1d0971ae5dc558af15a2645294513a23caf91925e798ab8c724223a9793529c1454fc97a3a658bf93946c2a65888f26a9b85aa6255449c53c53855a4e44c35c990fe1329a97205c9521a541102c082647f65450c938aa10e44ccb0a90a749c678ab13e52c27cc68d111652d891964d51d0bb26a0fe4c92718e13a5494a26e54cb394b2ae524638b515a49d31043abe50c4c4c72ae4dc8f14f11355c539350a94c48ea5e24e2a50947c0a1a4e5c9812b42a82b51b4ec3485494a23ebd8632424bca28bd94323c21c7f0cf26e3985799628684847a320ad50d1d1554d4e308731a5c4af9452725543486d23a2ec3989711323e5c42949f0ba58c2092728a0948e9522723f85695e24e4ec9912730c4849b14332c2649b9a64d4ed)
(br 118
(k 7 22 0x12710e4c4f713e4ac9f9452ac348b916223e514e313b1412ad1308331431d4312f26c484d315b292554a58a71364dc44d5f30c4c4cb0a34d424e978ad15e4e4bb9712d6594559351724c85c99e156106638e319626caa84c9522ae5545789b25e5189c865aaa9a89a9664c4a189794313e5ac7b8b3262698548b91b234c988b30c6134228bb0aa2ac398a30ea67856ca330d1d067a4e15e518d12fe52c8994f0a626c698c51764fcaa9372864bd53)
(br 154
(k 8 30 0x1129393266c3f9190821cc47d5318a2d427435ccf2e44c4bb25619e9d8b198613130c5c8d31c63dd1b0aa23e348618cf1a658898898a362b86295608b35d4f06b9320a31224c99e29cce9550ea2e44491f0992aca191b2721865a9311628e88f855a624aca199618a1c44c95e1562648c8c329435c8c937112274528cf28628c630cf0e24dc4f8b918e0d653cbd9372566b8af1662ac529270559968f90e15547c5a8a5112274ce94b2ba3646294129249c32d314bc2a45c8a52aa1466194f2c62c45792f15621c9e91b48411f4743f8a333c53ca52b63dc5989d12b46447d3d12b29c5252f26e11935cc52361374ed2111d2ac0e2528529466945c95b0a333c1c4910da1746585317b2424fa6218a46c678d730cf3)
(br 181
(k 9 34 0x146af89f9e6504a5594a597f2aa44c95897156264458b31124f9ee2d21e69c840a825251f052a76bd8938a94f42942953b27431ca71273642ee4fd3b38c23c7998a0a53dc3192b2b623a4f88f0728c852a8627e698548630be50c2ad1332c29434c56a3a32c2894908a264b10ab24e2646c8cb276634c18632862c4698529c6978a18ad95249c8c8d91a638d5309f226264a98630630e32a44794a32ca18d315c49cb18630e21cc594a929250c8c9211623142299e0814746c85899e3143f823245902a98d311323c33c631761e633c9d8d3176a09ae15b4fcb29092424746c94122616515764481262504a98ad2c2938d330c4746795729e2d44b88eaca1866c8618861fc638572622ec30d1b1c611927cf70e618627c5a8c51ae84861a26276578478c32944fc5495a09933d530d7146224418ad11e50c6308f47c57ccb11f504236464f723e33c35d53099504629311867984c51d15a50c3f8c50c64f45291313d4252f17449c55859d3b256554418b32b647c57ccb0f7475091092b432d3108fa4e5885152729427d7b11b1ee4bc9d9215042ac6797215f28caf12708f2b4d712150c59c33ca7a7656ca191b3324ad190a3156628a18c52327181149934c4e4a098624ea988f89d8d32867b97b0b95048c8c518754c464ab1867985488f93e49c718c50ab6644c5410ca4846986331c4b)
(k 8 22 0x7189f13d3cc969552ba2ee29c7f2ca2ac2429d99e0fea0879af62764f5091554c43cc9b0e32aa4f52f18a09393e488cf0e621c44cb509a224148cb0d73cc388658d22869884ca121628e86b9092865684e98ad093b49ca33dc6297725612b3dc9f0e34dc57cad16214657cbb14e50c1eea094311e8f8af9c524e3152f03f34c6b92727227ce3132464bd91b2ca57c3f84796229c9589b1ae2ec870629571765597f2865ec8c9371434ec9f8d313635c8daa628238c5d91f0aa3146989b0e2ad88e8a1a3e574a792b13b56c08a8e9ae26c4e8a710e27e35d5326e5ec8c8308453140c29d8b114e5c4478874842ad2f3cca508c89da4e294d99492aa4c45dd4114e26c81081474b384e8af0e27144b95309e29c799452564f46c8cf36622cc527e0569ae2744792119e4245991b2ceaf89ea6e5dc5389ea32262c4867a761834ecb28a30e262b1e34cc3)))))
(br 103
(br 118
(k 7 22 0xaf4e449d6313e4bc9a97f2764aca19450b30632bcb314e4aca909931c2bcd10d91442cc54b3615246ca793f196a18688a10a75e5270e215e2a8598d28e88f11f23a988b89632564e86730a50c9689d30258421d1b11f5fc38d2f264548db11e1047b8afa565c8a792b15e4bc244cb0fe5a49c92d2665142844e8714fcbb05095e3dca18bb23659c4bcc711e69834857a4e60498a422c620cc508da4e484c3)
(br 109
(k 8 30 0x771953021528e9311852846887f2bca1847ca11021c43b87329e50c5a98e18e5d88f90614e4c857a7623a7d88f29c5088d1e62869e89d1a6604a492d2be27c9a9410f34844c95d0f346429ca1a361e65d9310f314f4bc8f0b2a9e49cb191d0ee38d3b13f3ecb90af11f53c988a116265848429c71a3a5ca8a12f28246cb915e7b85191f0a32a43b8fb15f32c4187309934c2bcd111e2fe49c8d9722ca47cbb42432c57cb92424eca191926a5348ea660992e447c9095e0e6999430c60a94643893123a424ab92e30251847ca12ec2e42e4a92822325896514e478624b913a4284f8af32cd7)
(br 154
(k 8 23 0x6b8a593d2322ae52c6393d28c5d93b27e488c085d8b155c35c4ca4e27a8f88faa614e38d3f11f2d51d11b181264c311f0b14749d8f718e315431852c2504c0943232a788d91f4c447c55091169169614b094111d50c46d4b2641c8631762a4b911d2569784c4a3484a129e58c5588910e29e4f4a094947c9989f9ee296958810af2644754308e9ae8c88e9431b223e6b8a49424ac5188c9ee2324e4a4a663ec9111d4bc614a196a14252c6ca621ae4c4c509fa3a8d86ba423626199618b23a5844e95b1763153d30e23a5191b29629e4ac9985f0e67b94311b46449d211434ec06e8f93b2562cc6598113d5ac484f729e52c2e53f232172629ae30cf3)
(k 9 40 0xa2a564fc4ad3b25e4c40e69795b15e58c989965946154f119172284a78a69ee6b8534d752c154b109934c5351b15738c1ad1f0770bb2842a447a1249c4393b0911325186b98615223cd317d18663857a3236427a2be999311a649c4796b5f4b31d10c31322329f88c9225aca4854aca234c089c84f57c47afa4bcb1050a3a5ac9896512766da10bb0b313e548b14b416630c06abc9625ad7d27628c4648f11231c51067055464849a206595223d7d1662fa9392b23212257884a76684b513b162594578d729a628a78a7afa3ec56d2b0f74c434da11274ec6190946c1ae5492729e464448d12362d671aa63425c4c492747c5d05aa3249ca79b535a67cd099931238cc89330bb4e46c91b2d2524b296b1a26f4ba8b511ebe8a296b53425a939461aea588c8d73dc5e52f0914ec5f53111d6046291f174538b950c26257d1f5042bc3dc968d32724bc9e91f1c620c53d8532a2e4a587ba8a0b912cc72ae66c618a75ac1d5430af54c438a98b135d2114f14d256938f713b1ee152938a28a252ca787ba664b44ed434844ed651460c6a98be8a92820b44892d146595810cb11e4ed3f13b2564fc6c93313b53c7189daca1aea586baa624e51817490949464349ee27e399812c65056b058a4e1632ccf70911864b8fb0e652c9098146c5cc7196727e53d31043a4e50453cd718a8f92f0549274f451851b1223435c59a962924f57518924e7b832d9b15224ec4a5e17658d2d42481))))
(br 123
(br 109
(k 8 25 0x1528e94e1844689913a34c4d92f2862aeaf8a315e1ae47c5788911e48cb9881236a08918d32c4b886b91d15e67c9793f1c653ca1a7635c99272554b896b15e5fc4493d2e638ca787b2864bc9da1225ca68a091f0b948ca69192124e4d111d2ac9a8bd88f8a6a9ea193f09f4744fd1914548c318438518d72953513b29a48c519352fe8d89795e1464ec3babe11e246afa1225e50c9f92313e57c8e8a52ce699760d723c5087727a13628d1d3420a64488d0a93b4309631092643a94507514335c5494e1a650d3908f2be4bcbb13b07e50c2143f89f57c538992fe26c26441ac625e698afa322328e97211d2a44c93d0ea4e45095e23e23a5488305127cb50a910e266a69311561d435d5f28628629a46a7623e4c95a63811a6b8c195e5484653f66c478a794b2ba8f86b8aa0ad4746712f1ae2bd3111d17147d8528a23e2bc9b96325eaf92d181262a186ba8223a8d8cd8831ae3128e939424cb)
(br 121
(k 7 29 0xba2045994b2aa4e4a68be8812c51d2821569a8c512b2bc57c9a91a484cb0ad4c435ca511927c0a26b8a948c3154514d1669389093550c9d811a8e91908f48c5389f35c4d9432822bc5592f2e40e518a2894330a26ccb2d45ad2d05398a4ec8e89112e21c4789f15e5d848cbb15632c629190994d435d210974ec4848ea620ce2ec418771322ac9f12149cd312314a32cd1)
(k 9 33 0x18e2ec6c8d72be28c31c6b88f15e6148c94a1fc2649b0bb29c4ecd10c72d425e639c6286484cb1661ae34cb11092e2294719311628f84b8a31a63b46c8af0d31520f6358519762bc468ed10662c3f88e936286be84ca6a1aea591914f44cc711b11e588b510908d474cb1662be34cd121c35c4d51f1622be5c94928223a699451374bcb388f0bb4fc23c8f8bb2d435c57cbb5dc2be698ab8a931d090272504a51ecc70a54bcc193f1626c84ac872126893113f4ec2c63d8d727628c9c92d2922e49588b2362c45d95e2be0fe5192f1164fc56cd3176318468a5315230a90a92766b88b028cb914248ca59aeaf87b0479ae4d841a9a1069a820cc729c938af9a618e7182a45786714c0d97d05357c408a526a1a6458ed14e38cc50d324612734d6b2cc57c698c52c431caf96a1464ecbb0484e33144248e95257c9692b0c51c66989d8e32ec93a5e4f95729e4f51f2cc5a96514e266a2871474a6941262057ca690a3f9a6898831ca27c47caf1393142cd2727e18e47c3ba5e18e9d8a78c54ac4784e4c5102718579621a62565292316a47c418e513e55c578ed2e447d3503151f31c4192b25a49c31d3b28c31c7191308153c5797608994f474c08b294a5ac518a731cbd8b52ba534a492b25a2d68493125e2ec9f88f27649cad0af46c0fe769090f639447c4696723653c9109118cb18448409225488f0b88d912e0e4238550c658ced15223d1305e4ed4748492f34c6281228ead66851911d11d2849b0ed2bc47c9091b2724ad350a9226a0856a5a27e4253132cab)))
(br 107
(br 143
(k 8 19 0x29c3f89193244c5b4249d14329c29ca90ad27c418418d21725085cb2a0ad2e4b49352821a4548a526429d710a7204db1b224262857cdb26a244408a913e18a919712c450c638a31e625c2e8638a92944093530a1dc6c8b121c14e58819cb128c7988711625c5786d81fd2357c968812b42a4d91351542c456a8615a3cd410b1314cb0f31624b4a19270e22a4908870a51165c82345492d2c5810a3274269552265982b5430a99b64845789112e4743f99157c4c53518a32cbb)
(k 9 30 0x136918a713e2a49d8b318e584629b250c9589195a2f2bf861a4e0b148d4f15e23c4e91904fa464aca193924e4747292d15e518588a299623c8c9764241971dd7911a21c4fa261526c4314314b126e9186ca2654c53d3b13f29e5d833862a4654cbf8ad15e2ed6725a50d5b0c50d915a53d3b0bb30cbea42027c4192b364b110e23c4b96113a9f9372422cc5c85496553c5791911928cf31b624618f2be2bd2316b5344e9212a644c4b93b1462a4b10b117228ca69132862a4a993b21c2be9189d90e534bf8a32865d84e8519629a83ccb117640848cbb2cc6383d93731418a79a4e1024d5570628671fc5d83145357d1763f9532042aea98be5042ec464674d44ac93b420b14fcf31090a6b064091e11e9d844c6703dabe938a116634c4b8a726a2ec2bad60811fcad9214dc4fca288f0c994e2c4adac69185d9094b4c305054f2264248f14255c4e8a7af61ec23c9710a2641629f98613c28a5d90937e2649fa864d422c5ca4e27e4d8f305728c23c21d4f31c2329f94f4dc4fc5f13f0a92c44799618e28c3f8b1176579b69e849c2ec4d88f29629ce530c2b97726e2ae5289ba464b42794f0898475b357c9b9864d48c8a70c55dc968a92869f823261943152588a710a1c451891a6e48463853a9e3186196b2262ec62a1218a31c8d0c313650caf8b101f91e48cbb08d17c23c57047976548f30bb186518a799631cdb07295225c4291305c94e6d8a509d28c44c9f9f62642a862a12162568b305c9cac292125a0a20a24e98627e6c8c727d33))
(br 99
(k 9 31 0x262918a5843a8a27c5288f2e64dc9088ea629789ba76276cb897a9e146b289c9551465ed5b0a94241fd1314f1965d825e6d9852e6bc9092ae65cb295b50c1524f852a8669ca494129a54c4c8a1a7a65cad94f2ae5ec8496538c2d297a6a09f38d191091371da4f94f27a4d4a9897a462ac899653145e49d95f11e29e9c8c2ab623a2882894359415a7696b146264478d92a423c4c8db11269836d6344c1559b15322656c6c9433364e47f0af1a653871a3229e29d090a52a64d49798a2324bd2d49c12e314559272aa97897ace18a8986724614f13697abe30c48d372964d48c9214cc27a11ab195648d4b2122ecb895b57c388b915f4bcae9553025249992113d3144f5370ab4c44f4559394d4a082e84bc55923282438a0a422e55f1631c4484c5033a5ec4897a6aa78989414b428c7184c996a184d53d3126549893725a56ca1949242505270c51568988484315e5549698926244c234c526a2929388ea86a98504af2e22868992732a2e24e45d8a557c28c28cbb1575544f9394242ca549274b44d53136d1f)
(k 9 30 0x898d319c2645593114a2c44e952226718c52961b63b462a421c69686da121c644ca30a50e32acd116a13a26a2c43d93114a698fb13e5e42943d98a1fc256768d108ea7a44c4d94519c6c49a98a11d5fca4b362264f98623a2c4d909f4cc4d4688c538c36c2bced4b412f27a2c49095e629521b63646196a50c1574d4a794e44cb30a097f1624ecab99b12e394c32d62ac6885d13b314408b525e2cc6c8e31e64cc4f91e938898518ed0969da5389b0af1fc1fcc50ad23c5dda713e0ce8992130c998d91c6ad861cdb21252c9e98515a2eeaf93136c848672d64d54f2c644c28d670a755c9b8ed16626a424e312e1cc6c8b11f62444c8a08849570b3a968e94114925d5f26e23a5389e9854d42a4e31133142bd3115f2464d448d6711e4c48985492e14e57c3905989f57c9a98961413e2be6db0a2a89798a27a7992d53ccb0db0cb21d4304f9b629c3d95725a50c5996726e25c3ccd915a214478e31622d44c94a09aaee55c3cc1da9e424b191316214e5297614eb392d0a250c9b8b31da3ec4b8629372a62b44b885286718992e438d2709b89749c978ab07b57c36d4113738c5d9233451f))))))
(br 137
(br 119
(br 108
(k 8 30 0x52826453ca524246c999a614a3295324e55c1945d12e204b311e14a1ece328e2b468826c6121c55957284418d1092164448650a51d428853102246518918ba10e9783195e2d60ca5295215a28c711572d6224688830ba204aa93915c18d4718a1362460765295628cc79470ba4bc49cb093921c4bd550fe2c25049eb2a2823ec4887a4a44ec55ad2102c083389b302ae9321322cc8f31c3447196a15e2ac5548716a314988391365f8699231025885ed5f23a23a7b9211294cc5051b11b60c26d5518a10e5f8a0b3623a9f8a291b1a218e8e8ad17e17e4d8519aea98a786391b54ca29414e431c8e87b272514af8d10d728c4d94f30638c62a4607b4cc9fa5e14a52c6ba8e5b8244ab0515792ac9094a194295290712b44a43d8ba2522acb112951c4bc55a761d4bb)
(br 143
(k 8 31 0x528bb1c2628134c515e20c478a130a0a23b88b2862a42ec6523a5b834a360f69d86b8ae16e4f42ecc52364e48e89116a23cab0e30d72ac51931152474488a52140a2408518ce2bc2ad6b14a3624589cade27238cb112205d23ca923a1462a4b51421943b98527c2762dc558a90fe5d95a27a4c48e93b0d22ec708a11222d42465b8c52622d4812cc8d9531622843a89d2125ecae8d727a59c988a9a7e2ae949a723a27c9c9331094bc9d8b98b551cbb1471ae27c2896b0ee4588510e49cdb1331461dc99019ca5504989430a14a49c83897615a2ed690854f44e8991226884753d14a4cc9896913f3dc9c9431164eca08912aa30e2acad09910e3a822c891ac2acbf9432ae554478fe04c9f622c8951c10652c6b1162de9d9c61532dcbb0bb4bcc7)
(br 157
(k 9 22 0xd30f70d32845489e93a2666d8618d64c83dca52ec5a85798a0bb1664646886346c6d93d16a2e86182e9a62ec629452c42ec5842986530c639231f62ac34c5d8c34a459817699854a8e338ab166264438a39a628e2883b1426d94305d9524cc4b89993a31448a7a09d4f4408fb0c663cb589910e34c9189e98627c508a518e6b827cbb11b2c45789d1672cc5a8c74648f0db26646cc196f2a64f44e90913221c176999471662966b84596248cc313e176688b50772ac2c4f713d0c72ccbf13d3ecad0af17627431c2bcbb30c264d30c5294554ad0c546c11eab8250762bc289231562944399716a264db1a210236c1f8731762bc2654726215a8d92f10e31c388c52fc61aae554cd92310e5bc6292f08f31c559971ee4c46991b1a22fc2b48d87314a3d897134e30af1232ac2acab92f31c359330af156718971a22b438cb50893ec1549d0710d138c51cc516f2743b894ace116d893333635ca198613a34cdb02f2cc85)
(br 87
(k 9 31 0x49c5d30c2d4848c716f2448ea8e1212ddb115661454ca386736c51c629ee18e3148e89d1b646c7195f1ee4856b0c51b65480d486a8e36cbf13f282ca8ba85f9ee38c5d97b2de4fc6d95329618e9489494f5a48e94a51cc50713443b93d1ee38c4ad730c309cc398312e1cc41861966256d884697646c7d8948f62acc28d70a51f66386b95227e4e45a5290c52ac1ac991764c4ce855a9e18a8d838cb560c54cfb06730cb70c328e2ec4b91b1625f8d88ad23a2a4528529624a43f894a3618642861932186688a11312cc2acb50971125f9b6ab853d41141236948911292ecaa8629ee2fc5891d2de4ac36d3f03d9864acc28b510635c638639a604e468c28d62a4458bb05130a6d84c97ea3b0215338cd38b71ae59c5987f1623dcc18a3a822969483fa62675230a90d14a4558990552c49c85d1472522dd091294746d81553d27451d83051a8e9089e92228218aa396f34e60c4c8ab2d22445a9192e2274b096324252862a6229a65413a4e28e2fc938aba960eaa98d31224742d61fa5611e5689594728c919c62562ce6885b98a5bd1b14714748caf8639ae26c598bf3dd8f)
(k 9 27 0x14b2562562be1eccc92b4cd4d1755142ec5b8991662aca596f2cea783b9a615f2dd3f18e0ee224588c529e3449596f08d1165688529634c4c8428fe18a2dcc7031132204a351c4882dd4548c31c48cd31a22d45d8c53dc31c4f2d252c6726627c4598316a674c38690bb0b509e339861a24e8b10670a33ec6198a306a285d89d24466d2b06296e0ec7b1520a319c688a397631c4e8f7152698438a392933a28cc312948c8dade1861a66395632e2a40ee5da8e6d86d89992f1525b92718e4e41852329654db15cc51c2fcf72361fcb789727a1b6998fb11e4a42dcc50e10836143f89715f2aa2be238752520cc671f616c2b85695350c25c3da5e16e6284e5852524bcab2de2625f84793e5d96b0db16e2865d8bf3442663d9222cc2ec5596b25e6389582850951c275ab2a6474a087f2ea4a42ecc717e618618ad16657c709870b32d44bcb712e13a688910e331c30d291851a25183585b2562be629473dc3151b21557)))))
(br 123
(br 121
(k 9 28 0x1962fc9cb3ea385723a5144d93228c50cb907247c32cb31762844e83f18a28e061244cb0cb2ec598a301c9224e4598ee27e3983b93619650927075314ca81dcbf2d626c5194d18a1fc4595d16a2cce1065a8a8e8508af2e422d1f2c432ca19271362a4518659ae2cc8f90e0bf5ac9f0bf1764a42b54734427a65858abe2bc4d8a918a6c8ab0e3176264b78ab07f4e44889d9a218a5185da8a1ae6ca4615d32c24258aaa2d4988c514d2ac958a5a7a29694895a3227a4c88f8995040a7a322fc4495f2c4628e512e6589924226c3493d0eea28708a11765344d87f1462cc9088b16a4649f24e2f255450d3d0ee28c939b213e28c9391f1b2689020bf1221143889910e1525a9450bf50c5788d4ec6288b13b27cc5851a461c66c88c9a226c47cb30d92ac2e4aa90a17e4e46c8af4a45846894217e27e9d8af13e2d45088b10e5d94a16a28c2ccc513e16a4d8a18ca19647c7091607147c50ca5162c2850cc51a21965a97623e234264cb1a447c9d0c524e22cc795b23e57c528a0a8618aa3855a46474d9091a864a4a10972e42943648b19610a5089d09d1b43647f0d592728e60466d414fcb514728c514b914f18c28c9f19c31432d852bc2e4a90cb2fcb7)
(br 145
(k 8 24 0x16f23c188af0ab1fc5994314257c55d392ae8f92b2ce2142ad3f15e3143f86328a10e4ec8f1570ee4f4958b928a4fd9f0b927e2bcbd87f336614172ab93928d8f0b91562cc9f0709564c9ae16227cb50bb26c5bcd91a20b518a2cc328771222345793623e709192ae2de2cc1fd3f13e2bcab08f18a9d8a08a0a961c29d93d28a1429c94707f23e5ec8b2642322cc8f08f16cbb09ea32568cd8bb0a547c4c94b3165acad96733e69c47cb350cc70ab18e28e4784693e2741722ac8f314a18629461363d8b11b23442844ac7f2cc2ac439766989c9b111616a314ab23a2825499b28618e9f8ada8e38c22cd313d2b46743289f1a6514af8d13062bcbb15d2b671ca19652be4d88e88b2e4b7)
(br 157
(k 8 25 0x34c8f314a32c24ac2959d1021dc329b115e4f8630a314261c418631222bc548e109f34cc70c715e4c851ca32d48d85295a28634cd10c716a6c85d9da1322865699608d21c548bb0bb34c4c8ad2c42eca585d9a6584548830c61765c8a31022866385c9c22bcb58c535c28c5485c9c234c688409160b62e86910d264bf0639c2314298e309f98a659a52be2fc152529321ae4aced11d46c5bc629760714fcd30e1172314769a516a478204e12b4ab0709622bc5d8a30409c2568870409c26b8589422742a4b50e211a2ec388a913a2d54302295728a16cbf0a350c578b11162d44e88711a5286b8bf3b423a548a33642949f0bb16a68828ca515221c4289d29e32c468a132a4f4558479766985f9832361147085fa8657ca793d3147b)
(k 9 31 0x9e9c24e4659411571ae8c8b912b13e23cc09b33143844ac65a32a681fc4e56763cb79a634a534a08ae10a1ae8f8ad1622d43f8a115e9386586c8a11362e44b8b514622cab0ad1465e4b29670ad4f42bd1d18e948631391442328e8b90d22528f8ca23a548a7b3623ead86588f18e9984745ca3e7081ed290c6aa82b54f53452cb393e2ce4e599033a72c189488d27a2e4344a130e6988ea361573844e4a795b2ae2bc5c96365c8d8a92f65554111f1b228457a4e5b8518d91a6534b285f92ea181b23b48d244348d72322a43b9a10ad25ccb14a27cab14622c4fc9b13f1ae2cc7289d1462848f87b23a364390a313a15676a8209d0f69e86b89f5049395528a4fcbf028c7f2ac4d84f9665cc1fd290cb2843d89d1b25bd7d0a31962c43d8871662fcaf035ccb1b2559292822a45288e9721dc5f9a60ee394bf8e124e26c518af172364a096a1740d32149f1662bc5f93d29e3948d8cb3146885591b2eca18598c514623e5d83091f0fe22c5898d2e22644cd2932c2b4a914234c5142bc4b99655c5a8a307b4cc2b5311362ec8d93f47415acd869a3aaa85d94d50c13e8e97e2ca4c4999273364fc4fd79242584a1941364b757c0528e12ecb710a4ac4c85ba9663c568d12845182dca15ac8d828d5f2de17c639ab29e2d4588c629e2848b09f38c2947b0a30bb285570b916c488428ee1a66b8a597e1522ec2dcd115f28c3d8bf2bc314699b211a658c299b0991da1fc5688d13d2dc6283595e658659a210a5486582534c314698c19166c8698c195e41862ccd91b0cc7089f25628834c8f2aa4ac8d8d11ae318658c50cb34c32c631b220c6706999616a458b70d331c548831274aca106306346ca30b71ae1963b8c510649c548479a61a64f8e315f2ec6bd4f2363d8518d33361963184f2ae2ed4321d47))))
(br 107
(br 143
(k 9 27 0xbb15d2525c479953122519271ca25c849330bb14648c4fd312ba56c979530b94ec55cdb1e61752425b8d949c49cb31dc1571dc4a54b30e20c70909122c2a7209d1562849993f28630a5196e24e7988514c49c5d98e0451ca3f8a30a92645d8b132c628274db1962c44b8598a31ec36caf25e3cc28c6598a0c53b4284811b6558598b11e67087986da8e315271a11c25d87b22c2e4a32c65c4ae9470476bc7092f30642428d530b948c798db27e2be5d8296afb6a558bd94b66c13aa08ab2c69386d8b315622c518bb20c575332dd3d2aa09f4fc529631464249c8b313b13948ca9870abe0fe195472121b62992f2ec9982bc549631ca1cc4085127c9f95314a4ec4589d52c32c21cbb31c2c6919b20a924654c6dabe2ccb88972424fced0b9246798468bb2ac2e4768b11661dab4a4e1162cc978870ee54c4e8f31b62425d8ab02f49c588a5b364fc4244253f48c21c469650da5c49c9571322c45112f4ccb72b42dc1461ec38a966ac8b1b628225c5187b0ea2be3f8d92c66acc893f1629395b2aa6242dd3903f16e21c4b8438f627d471530b62be55cdb2124e454d3f5ec2ac9fa761b61b64593b1464fd430c7116708ce8b72e2384588872d21fcc509d4bc0b63f95f2d64ec3d89c95e7982b4a51521fc628ab2ecbf)
(br 171
(k 9 32 0x1270fe4c43a98714250cdb0f62b44385796620c4b84294330cb781449f8c31fc418972043ed5b0971469785ba1a0b936c9f1090a24c44887b10621c2d91912e5bc5989f0d62bcab1334ec644a52521322ac6189f16e5f92309f19616e9f82dc528b951caf14716ead93b14227ea196f0939b628cd5a661969483d98721c57c939ca15e55851caf2fc16c3b8b199659836d470fe2848c89f2662ac1b4a32524b83b82d8cb1422dd3f30cb118e0534ac9e8b105d30c23c4698348c2686710e2040e631c4b90246425c8f15e28cab0a32942325183895e5b8a38c3276484189412d27d8348ab2fcc50958c731452843af62fc569a50a926431c65a861321fc7b13f2c450431d2f49c1fcaf0830832ac578518f623ca18cb27e30c5f96e6c83385b8a31424e86ca8a172c39332c616e9784298a0ad30d3f0a11664f4918ab1022642aca930e2c45c9b630e2864e855a7e36c59a7630e15a4b8ba9461866c8c516e6586c8a31665f82b46d96e0fe49cb92322c4b78c512718a4f85c8ad2a42a4bf0ad28c5995e7683b8559ca61ca18690772dc36c7f0ad48c48819cad21c514908f61ca51823c6732c28aa19b225e25e48d3f1965fca9ac62fe48ca987f61427e2dc6718a484af15f2c60d92ac9d87690e3ed3f13f4bc7285888d2bc20ca50e528c659520ab3956f16310e27454c6da7e4bca28d90e528cbf1ab0a12869f87b0671dc3f8d930cbb)
(br 147
(k 7 29 0x628a537e6acc89892f210a314b92124640fe9e8a09da6ac5295e2cab785ba622cab092b2721b65fd430b71dc384b128a2ca1865687754c5855b25e0cf94636c3b58d594908a12c21dc5892b12234c28cc30a9194c194551c3b59d18e2cc51cbf0a996e50c28cf31a651c4fca098614a62861a7a2c45f42fc7715a2a491052aca56c5896b27aca8be989147505450bf3569789e8af2cc1569f98e6c86c89f165284ad95f2d24e49e94533a4bd33)
(br 159
(k 9 30 0x13a13a1c80d24e88f212384a3a7a264a114ab28b2976294468872843587513e25c5c85c8392744c95a0c32849128205d89d2853d34c1724298a11616e27c9d18a34d8f0db16e328508ad31c0e4b10bb4ac8c8bf03faca60c9796f2b61da558d31e6464958b28b74f42dc5fa8e0671fcb109f2464885b8479565d8c72bc2fc5d92b302ce8274578b72c430c0fc5589d0da48432941116514ce96e4bc4397627a4285c8a231c5f8ee17e2ec2ec558b60b65c88d2561dc5085f82d95b266479621864cc4645b2b451c244bb132578a3897384464c70ed21434c5f92b31430cf34ec284548b70a908f2445799d21a6045096218a9d85b89f1528e8548a121a1d44b8912564ecbb28214225c30c911c216e998990912c4728a92b434c3286b11e14454ac207f07f27c4396f0ce27a578732422045d962214568918ea0ab2c5331dccb01448b2644e9231861d4528b1142116478970c316c14157cc36542a4830c31c49982c45290e1d4bb0bb2bc30c22cb704a1442b5430fb20c2d86725e48c578c61762a52b0b14ec2dca08af1522b49793b2fc2a41dca52ac2acc708e96e2a44e83311d3225f8b78ea1623365b8a91743365b885196674e38af1524bc95b3e2c25289583b95291891a8669866cb70e21d4a08a9153246558bf314d9)
(k 9 31 0x5bc5bd6528a394c3a8e1425948c93d23cd88a398e5a45955d08f4e434c97989272514d29971651fca98c52566c8a58d31724cc4e9a74841dc14330cd92462deb292f0b74cc6d84592ea38b3051ade6584592318a30c6d92931c384978db0fe32c5b976d597b0d30b4ade4f52f15a2cc5194b30e27436d330a33949c8b79169d84cccb1764ad6306193a11e4593330a2a4594b70b761cba86c98e48c4ccdb0c332c7292f67c4ac999636741462e4b28e116e2a4514618cb05f15a6c9391b64784398e4bd472f658d8f01fcb70659165b8ed06e1425cb1e3142ddcb16b59c28d2b0c7ade1b295986a58c7b263024b9431812ec6da8e0d352cad8c536250c5d9650fc146a59b714b67c398971a62f8c38a5ade6dcb483f1669d85b83f9a69986705f26632c9192f0fe644e51535ec22c484bb2a648c558b91662dc959c736e19ca2ac6af84b8b70c31c2b795b36228e549852524e459816628c9088b63c999810a2674b28752524e4478ab34c5699628e32c519632964e4c518e4f8364a304f13b5bc3f8e134c4f8f31b61b29787309925c5d83654731cb197e3022663f8c331e5a4598c51962ac4f89917e6750903cc2a4b725627c1fd2952c1225899616e274d90b7a966286596f4e42964c97e356594bb18336d4714742451cc72d25ecaf)))))
(br 143
(br 161
(k 8 28 0x2248716a1a4db1ca58c9393b13a2c4af91b1c224e116639572b658c55d1b23a4247297e0db22c638b12be48cad92f1da1fcb908f1ac6c8c50db152394b18638b66581424383f96a294588ed13a09d30e5f8f349cdb0db2cc628e52c63648311b152264769230b62342a48f2de2844296313a364628cb1eca593302fc870be14a5486919b14a4ccb70e10d21541f91e1c2588219666d85298a344187134349b657c5896f2ae2cd230b72122c45293a3645045f8f316c55c708b311619c6894230e31c5685496a234508b12464743f972142659760e124e2e4b725c1969f8e6176488a3)
(br 121
(k 8 22 0x1522369d9292724bcb197e48c7087746ce110e5f8b930a5743858d2c622c2e44e88b48451a8e0a5314d914732c4682fca918a32d5f1a258cc392f0e64f4b585b2f665cbf0bb4fc468a31162cc688cb1564b9270db2ba4f8aa96516a4849e83f89f87346c3915e32c51d2311628c51cbb0518729c89ca521991721c92753c4c55f19747425c54d270874fcc28a909fb2e5d97b05a8d2908569c209757cbd86710651c598a32fc31470a7227e65a821475946adb334a4f42d5391b257459458d975a416a39abe2364f4a316327ebd84e8972e42e527194b70bf12e554af95325e2043153b27a49d6f)
(br 104
(k 7 21 0x93a8e6d8578b61b6398bf2b64ec2dc7b0b714a2cc3391606729459a360872bc5987703e48c5295a2841d44f95f2362b45087b2ac2dcd9035a9649c559461664685b95314a4ec9706d96e1ec2ac671462fcbb04b8bb2dcc70e312e2cc448b51462fc4c99628e4896f)
(br 125
(k 8 28 0x17b2dc61425d3d18351c5499654c2f6a9873122638448c74ec32c3989125e4c4478ab27656ca994127e27a27cc52be2bd230c72cc2bc4f8f62aa4fcc1b122824f49f9392be2945985ba661d45889d36c48c639b218e11a48caf55caf88b2964843d95325e46c5057b0851b49996e1c4ca9310c71cc27e579b61564886394a364b795a1022ec2ae5d9412965b8db16a244e105b9570e613c3a8d912254cc71dc2cc639572a64f43d8548c714a36cb70c725c7689d1b23283f8bb18a5c82eca398e36c288a31721d4314ab30a264c193b0bb6244ec559b216eaf88d9c2276b787b5cc36d27)
(k 9 28 0xbb1232bc27ccb1463365f8971471ec31ca387e10e2b87086295ec18a3a3a0f631c4f8ae98a1a4d28639c23b53b12311663cab0971962b4998469c231ccd870b0a13e5c8d90972765f858c9f156e5848b1e1fc31c6299112e5a4c787f35667cc996f0f646caa98727a6948b0a948d6b14b17622c5889195e1164f8971962461ec5fad6276769835ec21c21d4754c51c51cbf49c978658578a09962ae419735ac3b8a31472125d9230cb1ec31c418a24cc2a53f24e2742ec6598a18e51c6c8cb26648c4c92727e33865b0618a5586397209f25c5accb2fc2fd1b25e5b857aaeafa4210ccf97b252264ba96e3942344c89d4246145485da12438a38b71442ec418e10dc2b877169065a7eab8ce0e14fcbda720832ecaf8873262ac3b9160ab976574a7abe0662be658472e6578830ad055a825b8832a64ec9c989132284871530c270a36176246549660892be5ec224a90a9284599765a8bd95f61c57cb924e15e2ae2c45ccbb302574aa9690a94ec98a360dc55c5a8ab23a2a65d95d15e1c451d212d29f88e8e115c2a4569215ec5c465c8327a5a4c697b13d4848e96e2be4f82ed5f1472dc5693a2f66242bc9f91b55c4f9ca0ad46c578b71625749e8e523a4bc8493b1dc2ed3916b2422b46254f27228eab856ad25ec5a5531ca9397e1554bd330312a3995594558a7a4662c3855717154d3f2d628227ecba422aed28d395713f594b5af619d0fe51cd2a7e6255507f4c465d5d1314bc3845ed414ec2ac505975a414a709552764f45085b9474fd390e14cc224a3a4e2423844fd392624f48e88730e49c65cc38b8b12a393309faf69d92f38c55c9c94f356654a996928222c72a5215a19c4588f11a32c5d8af1562847531cdb)))))
(br 99
(k 9 29 0x4e4b99761c44c89e92f58cba8e513622c699b66c43396f14617f51c358bb2b62b49094b2669d94109788b2de27c728a317e264890bf2d4688ab15a6584785b196628c38d318652cabaca2760ea394315473026996914750434d390e555c909652143289105290e26c598ab0be27a618558fe2fcca9b21a62a4489192ae3b814a6046d9a64c421cbf1724f48c86da4218a54869a12a39a512255cbd95e03157f51ce085bb2a5a4728b911a27c2aa9794717e1c44f8b72943653d1b66986c8b74cc50d570a954c284ad4fc3145846c847ae6173364990caa399d043a8e654949a759448c5bb1e28651d5308f186ab8339560c551ccb0a536c51c5b9571dc152a38c528627a94a762a6579f61f6156978a39862045b8e52ae54c6d87f15a938578a2a5e0ad4bd5725218c4595b29610a1b6578a91a60c6a585b9766cccd8d92b6a38458bb136b784d8319164f89794518115ab89412524e47094f18a5ec849332ae2de1a6c98bf2ae5edb332c34ce38b92ca6145297f1472bc1b6ab87f2663589b2b622c51d6f0af2fc1fd53296065a8e69a9e5ed6b0d333e2fcb794b30e31451c698c521c5697b2829d8224a91723942c88b1362764f8ad15e35e9e886b82232b2870a7229659470b161962387f33a28e4ed310cb276628529b2918b78b7a8e61897856ade3841225a9322e45d8b70af13611a5b8ad19c26c23d2312e3b84c8b6123264cb13121a232b79a21869e8b79b13142bca50c33640c66d832a8e15ea984894a13e9d82ed7113e9188d05d26451cc5099364a9027d3b36c16ce124e434628771b215cbf4fce3)
(br 95
(k 8 28 0x14710e698811b20ce5b95315655c32cdb1191dc568c39e628c51caf0db15527636cb11861a457caf07734c2ed191192742a53b36c618658fe1c44f8ab2de094d58699322b48c9da1da5cca99b319160cce9ab1965ed570d32dc274548d34c4cb83f9651362ac4c8b74342055b08c92e38436cbb08317934a1c48c89d2965955d21a1a5470e622c5ec4b95e1765583847712e2bc7f09d16a5b8d338c2dc6984790e6c85955d1da6446da7a28e2dc27cf30b63b4c51831b2a1a7e1392bc4344c4979472bce31b22626993d1ab31455c8f286938b3)
(k 9 26 0x6d86d8ce57c9795349c2c62b49e8e52c24e4a9a4ec184e89398a5548d8a527252c34d3f3023f849ced2e436d4f16a1866c85295203498a294978a9172939e661430cb3062a4ead87699614a3b44f4db2ec2d2b7a520b52944bc5d0511da294c312e1e656c958ab25e338978bb2a4c293b13e24e6d96b38c11930c592b658cb595711a4bc594c79572e62329594b5bc5493b1961273149f30a4a449c5a8b123a16c5c9293022349c99f30e4842e5851a66d84b976a38a38d918a2f69e9b133a56ca793148c4fc6c813c51cd913e698e327e3389f8ee1c6ab8534949766d89f95e2121b6ab8a205134ca28db1c62d4ab93315e658718579b6568508b51da3144d94713f365430979470db3b49e933112434b38a093f15e51c979b22ccd113e1a219ca10f350c4e8b11f62ca2bc7993f0f36c419c9f2661dc9c8579620ce5085799b364145530db1e6a198613315e688869c65e4b389f16623c4e8b11f6c28b28419b24e42886c9321b2b495b0da29e9982c946654708ab0ed53451d2f11627463ce334c1443645188f2be236c194d15e5ccd888b142296a19e64ccad879a7227ea3817d3d3ec28e7d93e0e351c7b0e355c9798a938ed10e176468d90ca2944bcaf10a5944196b06c89f4bcc08cb15ea383693a1965888b09d1dc919a62cc2ec328852421c45982f14a21c5889d0ce20c5796536c1762bc5288724e28c33a5e365570db2b4224658852d654c6d89895a424419c61c65c8f32a4b7)))))))
(br 134
(br 123
(br 121
(k 8 28 0x15f5148d8b50fe2a4579a53125ec538b32861455c52b16e4d44ed3f1420da5153913b4cca485f8bb2be4d4a18d30af4e42ad2f2663442bccf27e4dca2a9e27634c5d8b72824bca7a5a28a2bc5b8db26c6589d91b25a26c428b319e25ea49450b928e99829ca932c2a4af096a66504b74c42e453c5298a2046d8cb26a8f8be96b13e33c5b9853122ec5292b29e5d45085b8b11765d4a7aca19e8d96f2c22bc4cd3514f2fc5854b0af196b885c8a55148f85293b23e2c49fa728e84d85c8ee1626994f0b933cb089d97e2bea48af95e25a5989fa3e13a52c2fca54d41dc4ecb8a66524519472c22fc958af0714e429545314d7)
(br 109
(k 8 20 0x26c2e45107735cab87634c9389b2ca33ca490a2bc8e94a47c688528d72745889b8aba665c85111d424a2b0a16e2bc9b97b1a647c8f1274ac33c690b115e6582964bd9b2e219b4743d2564d44f8bb2be1d8752841a65ca7610a424188691964c86789396628c25cd111f4d446cbb0d73bc2142d98e10a698698d113434c8f08511f49cb712b1ae38e698d21462149b19633832d4709f4bc9d8b10bb2e451d271ae13a5c49b256968478970b9554688a71662c449cb7131302514b896333c33ca3a721094e441a3e0a346cbb10932d43)
(k 9 30 0x2a41392f10a1d4688b514226c5382a4d308498a38c9a8a14ec31ca71a226a5a88127c4d4af17213b4bc478632ec0c552ca693327d5f0a31768d8cb07194a2bc4ec4899646c35cbb11d15e18c6592713634cbf172588276529a628c4d85899646caf8b93b438d770c51a23b44592726e32c32caf2361c627c9b8cb2fc32c691ae2e54714b13538c9f9371a250c528ef1ae49c8d827c939c6514a58af1961fc6b89b2fc5c93230a4b45f87b2cc214264a524e2fc6984297214496871a8e1a68488d8b918a5782bc632ec6ac579091664c4cb071a3a4d4a0a3e5b8578d32c6474a28a717e5dc9394d1094bc5c89b1ae26459a565fa966596529e31c5c8d329a574bc883292424b88d713e47ca28a79665e4a691b07f34c84abe49c628b914f58c3a88331e35c34c9f26a5253308ea665dd3f25a13146d411c623c5d92b0998a729e474d30c54ac5c8bb29223c8d92d17e5048f84e47f23e658488a538c5344c9892e2574a28bb14653c9c92725623c969494256b0cd9a6098a964093316b47428509342658409c610233858a6a4b4578a516e25a524b904744b11253d3312d2943b8af23e2dcc712b2ed2f0ef14622c4b86297646c2fc2695e14a6b8a111d3649981d4812c4294b910a1765a88f98e10235ccb16b0cb2fc6babe1722943148f34c1aea48d32b638c9594f14949c4cd6114a4c53512b11b53c5788917e31c8f9da9d9562124ec9389598a20c638b51664c427e76a3a17e9a8810692625244acc52e24e43d92f05d4744792d276276848849a609d26cef0b32564e4b98a123a4d46893b49c3b4c716a9982ac6292d35c5888f32e624778c71a62fc7312b50c4cc9597251c28c659762564d45d95e13623a8492d26a504579472dc2bcbe9352764b4ae9432925043392711d4e45d8b92d62042bd4746ccf)))
(br 121
(k 9 29 0x65851caf16313a9989189d30a698999366b8c31331366788fa7619e459621ae4ccfb1760af314688c31a62ec538cf28c4b82dc5199e51d1b0998cf28c5a8b3196077136659530c34b4b114b31433d7317348c35d1f27625d3709888dad25c8b108d99e8e8e10e14b459869a7623e9c88f95e19ea2833cd33ec46d2319613a47c969ae19e7188f85b9434cc658d328abd822cb715ea59b60af35c6d84e4d74cd2b1971b61629193926a1234fca691b4744754330e4ac35d3b14623a46c9709ca3a384a72964c5912f29f89d19e2e45a9612925a49a89a9492c233ca18c54ecaf93913628e618b4a9e29c2acb726e28cae8588e118a23ec68a32d21fc4d8cf0cfa8e36d4f09b29c5b89da3a8d84b8730fe2ec659692ba4e4538b7146bd81fc972c2574a792d292162579ae0cf4ecd313b52c38d310d3514bf15b1220bf4fca492d16a574b18a351c51cd71a625aa7865a661ae1ae6593e2925389fa3a19629ca10bb0bb51c99a8a0ee9d86592e4dc28e5c8d32fa2049a8a32626789d8a79414b4b191d47d2f)
(br 119
(k 9 27 0x519f62fa4b4b98cf49c918af12e26c6c8489562122aca293927e1fc358cf24e24e7d93b31c364b30fb1462a66d97625e1235bca314a36cd30b799e29e5d8b72124ec579232ce2946d86c98a8d8a386c94626c4e8d31322ac5986b9471869189c93b2c4a18bc9b646d4b0244d91762ad1b0cf314a193515e2946d8c3127276a397e2c6939324e4aa89da8e1344289d99e34cc0851a5a122a48bb0a33146c8b10db1464789f29e2dc3842952d13a27c488a2a921a46c93b0a334ca78a3a4e2768ea5e17e25c458bb1361c4a492d13e2dc67885146b78919571234ec428a32e25545d95e0d249c5394d0ee52c428d30c65dc588af1832ee50c348852c64e48e92736c918cf46ce30176c199e8d9232922464f851a4e4b43ec284bb18e5aca294f1c61fc93a8e24653ca390924e5154b0b70853146b0bb1362d48e89113a424a488f1322c49183ed091ae518a29c625aa784ea4e19eb184284d99e6987d8bb0a52748492d27d2f0679762944c85d96248c3651b09f2153b0990a3a9251863a7650cc092d16e2ecc3089143284348969ae23c9d86b94a26e5985b9f649c4289b14b30c30cb1a4614246c33c85176699b69984e89695d1535dc708b56146c96327e1b64251b0db4bc93867a7616e628c718548c46d4b0c50972ec2ec8918e33d970aa9092d25748e89f0db4ecbb0a31b66796317949c5054b1b22444bcc7246b98628af25e25e5d87099e2763844292715e23cdb0b71a448c9138d1f)
(br 125
(k 9 31 0x15735c9b97323622c9f845a762be5787328618a32c6c91b60c708638c61da6986186354c478c19c61335dc32d6332250c5c8c315e4fcc49490a397619e8e8a51062451b26a28e9c8a6847a929392b04ca7e0ee23cd74ecb109fa6a3b4ab0c30fe1960ee628d927c3b4ab8e313331cb707f29c31d4317613e9586191e26e4acaf12d2ac8d86b84f8c62dc528a10a557ca18c891e1865384795e38d2728c58c96852a1214647851b222eca08af2362f29f94548c15e6289916a18a424478731562642bcb128628c538651226588e9c63b49d8d908e9a6938b90ab276424c78ed27e4b4a484b95e25a4d8a713b3644888f09b2641cc4f8af1463b453996176328658a311d2dcb109f0cb2dcd31726bae632c559a91b22d43a8a718a2744f88528665c1747313223c9f8b926a1727685d84f51c34cab93f1ac7182dcbb26c5dc969624ec65c628b7172274c192d15e6b99e28a35ca3a5697833c33cb74cc515630cf4b433ccb1661965a858a96266c1863a4e22c2946b8224c733c28cb10cf50c33cb50d732d470a51c2718a39272925cc6592b27635cc30b724e266639a62ca57823cc314250c5185b9a62ac678b315f19e35c4f94931c19c989272bc14ccb3b4db)
(k 9 28 0x5d8939a215ea09352764c42cce129a5e447ced1734cc51d3714725c424cb0ed34c4cca3a3a58c172538a111d25c1fcaf11e29e5d85d94347c5984cce128c0fe4cca1a8e28c9893a21257cb18e126e3981fcaf1a61cd3911d0a250c399391767699e2be2fca994125a4d4b18bb276aa83f88f97e2742eca71da474428d11a625c8304e4b727e344b59710369622145a89d09c97e348a333c23a678e616e5288494b18c49c528851b23847b2468d86da6631c5d95515627c47417657aee176a288e8e62c42bc9f13a29698a5e0a5286654db1762764f85d96e48c09e264af474295630a206713e13e68b062ec14a6d89e2761c8cb0e62669184f8ca848848c8a765049191d29e5d4a989d11a1da518ab16e1447b055d273125a50918e28c8e85798a54c9994333c2bc9393b2c423a57a5e03f97e5b8ab1162cc8e89f24618e14a5d9b62146582a54733c5c52f11a2e262824e5891ea48a4a6a70a3e7184752f18e534b88971064fc2c4cf0cf4e4aa95f2ce2fc9b93613e1c22868f98e2ac32caf055a3ebd84ecbf49c48cd126629c49d1b1a648851c7094f15f49cb79912ce52c9f8d91da56d1b1564ec4f92f4ac4acb095506951c345631551fcb5860d2729cbb92338caf9710579b67698b0e14dc9985f94109e174428af25a678a5ab624eb38769468d86b13734c5d8c713e618d7)))))
(br 132
(br 123
(br 101
(k 8 36 0x2a44c8b528619d332722ec0e69e95a2bc2c8b32dc2a85a86a22c688a11221943a86306d21c096af8872ea2dc8108156c204a305a96e7185ba96142308558ee25e5accf05096e22c4c84495a2bc6b87510e2443b82b4b71762bc1cc870cf1dd2f12f56c33c831461ae3188f9c62e81ccb734c5ec4a4ab4ac33d3704591d132549552564e45d8830be2bc318a10ea3442a8ad34221ca1a7616a08135ca90a3264318b33120ea555431c634441850a721529d92b36c12c418d72862ecc5)
(br 91
(k 7 25 0x8d48c6993927a1fc48d4750ca594f1565544e5331232b448c9f06da862ac6790625e2ecef13f0b6718948a1a4638d5709b4741365293d25a2346789d18a598bf14723a28e96a4e2862464e5570964c49793d24e57ca78bb95f25e2ad631234cc474b905b1a41469c96730253c9e9313144a5552960b55ac9c97e8f851ca5a46578568551722342d89d2c62ed4d)
(br 81
(k 9 30 0x18e1f95f27a22cbd9670e249d3b0fe35cad91d1668f8b5a564cc2b409f14a8f8ab31c4e8b92c23843f92b16a1766287e4cc68a461272bd2d1232ba4dca196116a58c4d8ef26649c95899a5a978d309f2c666c6b9612ce56cbd95727249cbe93725626e8e92d2662cc698460af4ec6b87f23a2cca49331a63849592d55438c36c5d88b1a223cbd8712ae49d3b2664ac5992d0a925a50d231a6384318622461522ecdb0ef2ac1d4b913d1fc36c7b1552bc4e8ad0ef15a598599a21b65a8c52841ae6d8bb1332cc6999e1762464ac4b943112194b98d116a20c7797136c23d3b26e1726989f14a2fc71a8e276a684e45126e2045d8d32ba5543bd850ce49c66d4729a2944bc49d374ec4ece30bb27629c598b914a265431712562045d8e32fc1369795b1ae18c708cf15638c27c9197613e38cb589d2ca2ac9389b2fc50d5712f3bd2d09695625a598a71de2b5330c525e35c968ef17e2ac93a3e2d86d84fa461c29d9331c633a558b90ca2bc68897a4e1c63f8779a62465986889d2d42cc548ab31434c2845991f31c9911f12b3847792716613e6995f2fc77)
(k 9 25 0x5c9ae29c4188b0a13849b8a19c60ee548509362465998e1ac36c9d1de25c48c6d95e1de26c9d99e28a2bd2b0ae9c650c5997e2562d44d8bf17412e6d8cf15e2fd470b906394a25e6d923284a69712524ec3b82e52d075285810a7252b389196614a348a90ba2fcd30d3286a192f33618c4d89f1ae28e27c2d89d27235d3317720c4b9b6176558a18ab56c27d4b0bb11629c5584b23e628348a52862447089929a26c4e8d110e36c539c62965785796a2722ec5297e15236c9d8691164e44ecbb1ae2045f88315667834c5284f8baa389b25e12c4094349c5345d96619e13b51c9f10e52c5a9730cf2849492f18550c1749b2ae47c5784b1029b8ba8e35d4ca8a713e3d92910e096489c627ccb8832c21953b0b352c2ea529161a63849b10214e2cca39322ca6884f9760c55d4ab1751566b850863a722bcc686ba8e514998490aa1b45589d1a22ecdb06baea2ec558892e4176638a493e2ca9c8469a652c4dca1a8e2e2ca8a1972d685d9492861b66b8ab15e2ccc6857a7207a688a49a6272a5b2218a2441dca513e2846885d96a2645d48c8f1432461630ad8f61ad3b31ca484d14e3845a8b91232ece30ee2461dc48cbb2ac51d272961566b891a560ab31cb30c7256508638bb26c156638a928651c9d8ef25624671a6612338c578bb0c727a274a695f25e2ec87344ad))))
(br 119
(k 9 27 0x28ccf0db2dd3314950c4884794935c2dd4b31e142ab8870d726c52836ca3344524c717e0b9a664794734c16e6b9321769481765491e55c6888723a2d53b08718f524c513b13b4a4ab0a71554a42d4c5133344284cf0995d428ce31291465f836cc34b42ae2fca196b30d6f0d34ec33cab13b15e25262a7a266284bb0a32ae97a5605798621c50a562ec558d718e1ec5b8b32b44cc18cdb1534ac8e84d2ae1862bcd11ad2cc33d6b06793f3125a4ba8af18e4c9474ec4cc8f0d74bc18667861ad66984792b0cf5acab0b997d51cc50a31a62bc9d86791e2645d0a694b51cc387f11626ca79692c64ac8e8ab03f9865695314625a6d9c62662bc9d8db25a2fc5852f0ab474a549c17e3f86d18a204488d116a1426788f0bf2ec1fd6715a15e518368a32dc55c33d3b176314a98ee16a29a67a921460692ecb716626c2d53b13b14c36c7f15a3153346c36c9388b12e534a99372962a4978ab1471865a8c71662ec4b42ed494f45785393d25e5689e867a8e9d8518a53148d82dca30a12eca486296a34c6d8a99661669d8ad0cf31d330cf16e2b45792b13a13a6d8c50d328c2bca717614236d330cf46c2dd2f4a4fb274af51c9c8992aa2843589115a34451cb50b759c28d5f0e616ea1862a3619e408679663429987d8e34741a4b88ad2ce3153b0a330e1ec7088b33a1fcb58b3a662acc705199e384174b72365d82bab89550fe518b31764c4a50b49494cc4c8ab29621cab9474bc57cd7035ca91c6468710aa1dc3687511217616e6b93a16e4589c9c221c2ecaf16a49c10e518af16e6885d8892942a61dcbb2728d835d4715e5542753d2642653b36d1f)
(br 125
(br 109
(k 8 27 0x30c24630c8925635cb28694a4658b317227a938518c723a34c5b93d15f13e938938ee17297897a5217230d4915e16e284949962d45994e57d3908951cb492d262524358a725e22c4f4af15754c9d89da6615ea58b30892e431d3f312112708638ea2be3b92713a8f847c4f97f0fe5349c93d26649cb184ca7e5244d98e4aca1863a761a44e9c611e13e2dd470a14e43f89b09f4bc61c979a62be3a85499620c6cccb9894742bc659ae2a6c28598af4accf)
(k 9 29 0x4194718a1cc4d93f10235c4789118e30cbe88f97650c95862a4e0af23eb795a28e9d86585b94727e4aca299e35c2049d24e30654c9493f09f51ca49c616e27d1f0a995a18e49cb70cf2a465867a3e16347c9395626e33c8f8bb2b64ac3a85b8f62ac9f95e17630c679ae2862a65b93a19662a7a15633d3b1ac2566194a48c33cd71363f8972ec4f8ce27c9697122417650a525b8a70ca1d40fe549562922ae5b91a4ec2a52709f1cc0ca659322442ecbd93f25a29c3a957092244af1270b3a666857331e51c9b8af2a65a8224a714733cb9065a66568268a39768f85d85b9a649c3987f2924ed4305489e15e5b8b948c1cc9d05d2942bc6593b24e2a43a92b13627c678d70e634cc54bc2b4112604c70b71526784091e9b93f15629cbe861a364ac18631ce349c1cc224e30c724e41a3e16e1fcbd8ab0e66448f93a16e5986191b14b16e6792714e23cb50b723e5c8479760831b147c47d9b0ee49cb731431494895a7a6b8598bb1c6528a585d86996e678d72ae176399271563148f8ad4bc23e52cb71ae2ec9f85ba5e34c34d7d276658166ab95d2a614ea394325eb3850a925142ed830f623c4591b1c69190e1292bc3b95711e0c74dcc529216e9785baaa59431d331c62ac31c5792f29228453a4e1862bd2d0c32744bccb13d28e2aca487710249c4e92f25a186479ae16e15a31cd724e30c478ab13e2944e8c625a1569789796e5d85492912371c51d830cb4bc65cafa762be3d854b1214a1fd851474b42ad2747ca3))
(br 107
(k 0 0 0x0)
(br 151
(k 0 0 0x0)
(br 149
(k 5 14 0x28d471694a4a1a365d45f9551275bc5555b14759c49cad0bf4dc4f93d)
(k 9 29 0x579272fc4e452d4733c5192346c2fd291a216c27e679964b463832c9897910630c4ec474cb2fc49ca346caa8bc98e2be1d49c8e524627c5191e26c49cb30bf19648d4336c4e493852d1b19e58cbd9452e6a394325a32cd305b85ba4e28c4fc9897e26c918a71314a4a9871a8e57c1b66593b50c51cd30e355450a3627c5994f60c1274ec52d471474fc3f8cb29a48d1b5bc28e49d1b56c0fe6d9232de32cbb14717e6545597128a50c19e2bd1b4ec2cd2919627ca98c73142be51ccf27e56ca192d0d627ca58c74cc2ba474b594d0cf29a5788e96e48d1b11d2aa4b85fab613b2fd4714729c9495318e27c9992d4dc4a44a4af2921dc5098d1a628c99ace4f433e418d136264cb99290e663420c67859262106a496a0ce20d551392ccb48752a608d5a4344b71521665a8e12ec274468a11321524185daa64ec519ca1522dc709960ee10e6789395e07e4f8a3a3616e16ea98cf0c551d4b0a3a96708679472e41ec67a3a2962bc8d8971466586294b50c156678a38cf28c33d271a2294a1a761465d85b93d132384468270991fc58c9f14a638548264e1146244cf0a3314ca8a51560da51c2d8871965bcbb99b15652cb70e11fc28ca5a3a356938ae870ac64fca58690aa2b44e8b507b3145596924e9d8314a51c228c3f8b724e5dc4ecab5ec524659572961463b97b0d238458c8b1562ec9f0a512232c729b727e2ec4ece123a274519830961fcbb8439660e621c4e97b1461eca396e22d432fcb714652c438a397e28e4c99511a11217e4194a14a28c491662ac5785a99e28628d390b51d41a4a994710e728d10ab1ca5c8a194b4742bc4c8d132c2aca18cf14749c3f93a10e49c31ca34ec52c2a57b16e4f9b67195b0b71223448e89912e16e9e8ad19623c52c9f18a27a639832ce9982ec5488f2762344e88b1561764f94b15e2cc2d4d11474c4db12260c568b2996384a48c548d1f)))))))
(br 109
(k 9 38 0x292a38cf08529a96867a662b42f2a39de236525530e14d44f8e5067a8e5d9731613425d4b196926a524598ad10a958679ae0855252f0778e114f4fd1b4a449ced097a6652d3d0578b51a2a493d25e2dcb98b91da2ec638e348c24e0d2678a197e2bc2c99d46c4a4ad17659c4f8c71aeb284acef4741c28d88d8d2658638ef5142bc5987327e26cae93d292224568b129a34549166256b39832fa57cba88f2ba4bc5254327a674c09a10d72c6b28a49c62ca4b5330ab19e8d9722c649d950af4a429a968578b15949f93d0a1962a483b91215e5a83b9022ec50c2152b2b42eca18850b34ad1b0af4a42d4578d2708708d725e38ca18bb12d25e2bd4f2362cc9f929256528b2841a369a829c2e5491ca2c4599ae1ae578b716a34c5d91b48c2baa79632f259450d370b22cc2ed2b1494a45251b0b1a9aca8a3b0226691ae609f4cc2dd4b1c61acb992b26a4fc59a3a25a2ec5b92b16aa288e94b29e0a92cc6928a20c2646b11e34471943236659ee1de524bd9692ca2cc2ec578b533c9e836a5217232846d4738ca2847a6611e9783293e1866b87790a15e518709961ae34d230ef4ac63a7609e9a65f87f24e4cc6885c8a914949c26d2d14616ccf1760d22a4c08bb17e2949097926e28ea294e2568e869834ca749c9793b2f24289999628e25ebc8cf2bc2be93869a9e2c44f8a499e1c2478bb08f1dc384590bb5144b4b32f24742ecaf0af32cf70428f728c9086b2ba4cca292d0af33c4085ca761023f9290a913333c709452c6658658af22c2bc938a725c2bca517e6b9e68c88d2ae2745091f)
(br 170
(k 4 9 0x18a6185f0b73cc479472fe54c9f8ef)
(br 145
(k 8 29 0x18651c5d9492ae4c46c88f3225d49f815e618d314a2a4999de2d46287993328e2a4629432de59c5a93f1861a69d96210a4fcb70659a69b8578ef29671823ce31ae4cc77a5e0d13bc5891655c5d85793b1c22e41c63148752c528ab13e3944752f15a53cb38a717658c6b98e302256a396f2a631c8e9732ba56ca18cb27655c9b94614a2c26294327a4d4c091d2e6594b79451451ec4caae2aca388b1364f4b29490c527ca198e0e131c8e9c629655ca28a92c431c4f9630af474b28b29563cc5c8ad1465a847aba11e1ae4289d1162b4a191d4fc524ef11d1c250c4d9651de5b82bd611465149a93d067524798b72ca50cbb0f314a152558bb2e615e718b728a474778d223a384a29a62ae689ee1373dd1b4649691f)
(br 157
(k 8 33 0x619650ee588c513a394418a910e344698bb38c4289b95e28c5282cc8f08f0672d4549de1626999d0a9314558a312e1e628e6195e2e43ccd10c525a484b294a9381dcef16149c9b838d1b26ea392d11b594a293d2fc2bd4f2b60693cd4312759c4a4ad85f8ef38c57a5e16b33c948a49c630ca795b27e51c9f0e32c62b423d2f31c24e11e6991b17619e7085298e51cef1722ac518f30f33143bd4f2b699846c57a8e4dc5199d1a62fcaf94523a27cad8b328653cb592f32c1e630c2c48149c9788b14d2745f98127e2bc638d31722944bd290d3314b282bcb1252314c194f10e2fcb3937146a38ab1960a65d9ae0f30a39c6594488b14dc6593f312644ce97529259d1b1de53c4f94318e35d350d70b78b117e9392f2ae4fccf25238cad8c526a59c5da568c828e8d99e53c9c8bb25631c5f8d73b47b91f)
(br 140
(br 123
(k 9 32 0x19e13e56c5d9432964bc34d4f14746cc088d840a4e6786b9561e6bb85d54f5ac5345d0a34d476a922c6102798d71a65f423622cc511e3b8799222c44c8b9046ce32563b8f3102134a189951c2e4588910a34d45396b1322d83b8f319e2e8ad3840d2408b92ca266b58ed26c38c23d472965285aa522562cd1d16e0b70975ac549c63bc2d4f32362442e4d31661c69e95f132147524c70c516ec08a50b91332dc5a89b0d350cab91b2be29c638ab59431d290799a62dc958e34742e45298127e4ac8d8c716655cd12144ac24e5f4f325e6b97316a4a45384ace138c528ed14b4d429471aae3bc52433d4b2cc35d6509a9274ad3712f2dc2dcd108323a638959761da26a62871a8e2e451c67a4e2ac688b746c3cc9a9472fc5cc679632b64753d2bc534a3a8a15b34cd68d133ca33126c4bda4e62ca79451c22b45c851d2710e2acd31da2f25b8c75344ad3f0a31e697869aea29a71867aae24e9e85b8811462ccbc9a93165ad5d2e229e31653c6b8cca865e4ae9672e25dd471565ecab8c75942b4519732ee3b44e8a915e4fcb89492f22dcb395d60456cbb0bf09592251c7999e1c2ab9212ba28e5d8ab46c35c639432e26847698114a2e4a29471a22fd5f0b70f629c7189b1561aebb94516699a5a0a7aae474b98f328e3152b13634c4f5212ba25e9f89792b0b34745f8c50b12bcbc88f1366847695f0635ac4dd4705588f4bd3f52c7183d8870832c4b28c550c4bc1ac6b95653c5985d28e50c50ccf11e3146886b96219e76a6628e8d82c51d26e4a54514f16650c999452dccb)
(k 9 30 0x236c597926e5ecb9a8e2cc9494f2ce56c4294325a28e698628a31664a4a58d32ea53cb39435acaf8c71ae70b020af11e344a48ef18e25a524d595b2fc4f8c32425ecb995329e50c9ea8e1c633d2b1ae14ab595f49c2ae93a5e0d614726e71a364f49a8bb25e27c49cd31662e4a796714d35c9495f25650d631811630a35242ed2f12f4b48d9de1c29e8b92ca99830d7914719e27e3bd572be29c3bd632a62ac68a3652449cc717e59ca192d29e28e6baee0c088517658cc517e7099615e04ba865f8b091e708c52562cc4cccf099a5a4bc2454b2422e45293532a29eb28a59356045ad3d0999965aca593758c32c51caf4a4d70708bb9ae27d333265cc5d8af2925ecc30599634dd1b13d0cf31e5cca58a7a8ee88679c627cb29bd14712d292678816a45a85aa5e0b6214d11a92dc51cb298a0af3144b4d714e5d45ad5325e34c4f9c216e0ca524599b12d29e8a4b065d49797228e28eb294a14a5352114928e99a4e79869896aa613351c2a4cb08753d4b12e2ec9e8c717e50c9f9212ce24eaf863a6e2de57cb18c727e4dcb49612e659cad8bb2523154d12b55d4514f2b6534678bb162286658e32964d45f857a5e0af3cd731635141ae4cccb24e958538bb1da2fc5899d26a50ca29332cca393f12b6042dc6baae59d1d))
(k 8 32 0x3f8c53848e9911765b8588b32846590e2ac4e8972a61cc9582eca130c998224b118654c558b31c64ac4b9221664d4a19412a6ab97305da8e96844a9223a2dea59de11d1da23d372824d44b8bb2925c89b8b726c2c48eb22364988708a0a6e9099e12b51c479772ca38cad8a925a2ac598cb1362e4a9858d470c3474799532eea59691b2484768a5262ba82dd4b13521c779212564a4c8953156524799752bc33c9a93110210ea595b14b51c9b8ed14a9f8c085ba8e32c4b890976296948a515f2bc58d530b15dc2c4f31213651f0618d32c44886b1764a4478af1362945987f1de5249f89aa6247ca70908e11625b95727e54c224ef1b234d6706196e51c968af1765246c8cb11e47ca304796e14a6295712265c5a83b4af94752c4b4b118a15e528d312e23a2dca330c14e619721863183ccaf4fc14130c4395e6c82bca323a55879a3e3bd27)))))))))))),
(br 132
(br 96
(br 138
(k 8 22 0xb3a5e36d2d16e6b89d4bc2748316b2cc4f8698479b64a97d45c6591b0caa5e898419c6089b223228b88227c5159d0a341ce691b28e684eca762aa1b64bc76ac2274628652da5745e8a992a27da90e322e4bc8d8b228a28c698579c691832d070db4bc699370c751c8b8a3a5a28e9184a88912614c8389f1861f430c9d35c23e4ec5e96e2bc498cb1a641c2ca3614626c4493f26e2ac618b31062bc968bd3bc2dce350427ebd84fcb89234b48fa661ae8d8490891fc5854515e32c2245796d2aa514be9de6245959111f2f44097612f514504186d49ae34c7784924e38d6125641c1091a1074ec939652da5d4af8ef27e4dc5d9612ba27c32c6da5e46d790d715e514718ef23e4b44ed6520e246548b71026b4aaa4a12351519)
(br 98
(k 7 19 0x27cbf15e2cc538a30933b413e448cb1f6978358b315e11e518932345192f2341c89325a0a42c8bf08424d230ab126668a592f17e4b44d03492d224be9752ba32cc897916611a9289d44c4bc5fa8a11a8b84f8d706724c2684fb225e48789ba4a20c2e8af2dc4ec2dc9310327c6588991a256598c6a8a29c694af13f10417c8f2541542e92314e3b4459792ca13422846a9227432849a8a11a928b32ec1b4ca8a492a0b49197d04211519)
(br 83
(k 6 20 0x30c4188b51c5f89d0f62ac2fc810fa2464bc658af0fa4a84a97a6b45b8931495541f51d2fa32a1948e9030d62543e97d17a2a8aa8653b40d4a3)
(k 9 33 0x1748f92a4942345346509b174bb312149126334ae92d22eb8989282168bd2fa17609447c9515c2a44984aa3e234ae94d17a5f56f0895d41125f8950bb494aeb4211a11a328953121262ed9517a5f4a68d614524c26a3a09a02892b0a18d47d55047d452244a899926614ba84aaaa12a4c8328fa0a829244891a3e144558b7132928810fa1b44a95d2ea12aaa86917a24c7f02f86d0c62645b92a2e88d2ea0b48e9a12ba266a28ab26e1a45d8a49551769292d22428c5489a11abe8725255345ea8e14d5e4234936d40e43505786529a2fc6685d35a4648e9b532a24c5b82d92a4495d25a0e4555411256142551709916e2ad45032a8ad08928ab17e45c4aac60bc5983538c11a2688a041c5f84a1ece34ec12a1ec5da768f98f2822f436cb593308930c4d95317a1529780c88d2ec650af264be827c9f95519638c5e8bb1568f90228238c5d8bd2dc2329d8448512328f88124c2e247c288593222a414a4a264498b0a8a2051d08104f9762bc718a931e448b708124caa84f9328b84486b9764b4938e308145cbe8978b09766d8b72ba5548e8936942344a8c30d406b84a2a44097652c652eaa683f88d08f1344501172ec9f186464890da3289b23a13426ce3081025224348e309a5483293213ea684515604a5b8548815145e9551261caca10f0392256509a1b43e87f0d25b4838d729a0d4618451466d4ae95513224c409231552cc779850a94b4558b72324e81c88e95647c47c2ccdb28e40c6595b1c60c45d84e902334be85d23aaa8bc92623a505b509322e474a389a26647da10ab16e55c3ea5e194296234ab05d2dc59991082a284e92a09f0a45586511e2cc4a8452fc5e8aa171224329ad04a23c5d84d13640c6591306a2cc4e88104e9611962a88918e41c5f89b5541958505d5d45e8c89322a42cc7d15e28ced))))
(br 76
(k 9 27 0x4b52f5143e89d2a6544a691b13e232658639660ca2fca90a54944bc1ac9d2aa8a87691514e294458db0655642e84ebb2044294830cf1f5470db25a4544e8e316644c8da2e12f22e4ecceac213b32d2d6a4294b7067841a324e9552ea544929630fa25a638ea28a4bc769190c24a80cab293a494d705d1772ca1ec4922459405a929121471d41f53b25e2fc1d49f4b44a9513345740cf28e97a5a38d6532a5d45d489115322aa91b2a2494a694530c11929c9590f0c2669331125542287f12638c8a88aa8a664a88b8a4a534768b20a892a1640e85d0da47ccd2360d42292f0e3494678ed34a4dc5991929a51432a3a24a18e15e8a89ba3e3a8e316622a14636c9b8ea6782eada2eab480f4751b6aa8645252a228d5d02ea2a248aaab222a1b6538cf15e9688986d22428c28d252d26243f8972b25949b9551662ea1748f8af26e9791705436ced04ba2aa28578474c722e1886d2c62ac598db25433c8b04518e5289289294a66876a9a508968590bf18e4a86514a044308891ae5443a8a192f334618678e322a19a448d72dc33c8392f286e88a28cd764124668a947c334451632cca69370350ca51c958b32aa2c2529a923e024668d727541)
(br 146
(br 166
(k 6 19 0x489452845290f19e449812ae2767191b0174892dc3d9b611e309071c95241b65daa21a44bcaf0cf32c2342e94604ab294b)
(br 145
(k 8 25 0x5587b26635c2accf0d2194224b707d29c6b4810a30ca4682252f2fa575790ab102488548b318e2dc9f883a8a1129695d29430d4b08944c44c33c578ba2446390f1d615e8394b5bc2246d9c62f25245d9a10cf224698eb29641c718db0e45e46d94947c0c3284cf14e38c8f863cb1ac2204a491f4bc23e50922186a59b50c344c5b97926e5c4750bb18414289a2a2ce21e6d8c32ea15ea597129255c2dd1f19644c6baa218e0f6112308911dc658578d21d6a58978c72844ed130fb20e45883aa22ccc503d91230c224c508a4dc5991d0a11a46586d0fa142558619022dccd)
(k 9 30 0x14b13336c5195b1c61f632d612ae2bc9696510f4fc2957929e678b9a2a22a77844a2614a468838b729c1a641d1514ac78a28ef2f26d841ca91428fa5e14a4dcc7877ad632c47943226628518db16552c9bb020b715d29465a5e515710a95f435c6d971524312684aea5e1aeba97114a4086bc519420a15cc655490c763cb1a5e38c8a8d298f28623c8995d161594c514a256a2897963089a5ec7aae25e11e7d8c31b638ca59135e444d1f0fb4b49b8448a55c547016cef13341c528af0bb34c16cfb1714dc40a5e1022d68e9962cc9105d5543145d93708a1742c9790da47ca48cb0ab14a65436942176c4844a561468e85088920423c6509594a3082e8fa554cd077a3e226618b094733ca49650a10cf23cdb2b6176758fb05799e83875a9607b29423cbb3340b6678c31a644c7d8eb28c36c839960cf2a4b589f16e2cc268c308a36cd085597d0624b4ce92b022644b08a90bb56c26891294135890911a4685450a908d51c2e84518636d490bb18456c7523a718b286797d5e416e54aba6b4969450ea146c09a11b68a8678cd1463ac31c678b738c6348da3e1a4659155c451c8393716631c3349f2562ec8f97111f4bc684979de0baa28488479462bd4b0a33ac47c4f8ef1562568391b1861165b97e18e47c77a2662a7603e976336a38eb2ce26c3392b16352c519424fc7186117e51551)))
(br 166
(k 8 34 0x12aca1044991923a4cc9b9230fa564a1976174638d31860548394b1562cc524bd0920578421a49d18e30c5985536a1f4cb14209f274544a107a564898550fa228a28910d43b44496e28ac28a307794638c7d94322648c5093712e142578bd0922441ec5511e0910aa2ac5da5e38ca198e34c48ca5a8a1da33cb30bd15e144248a9142174b729418e938d7186504658a923a24e4eaaa04a2245094511e38ca88b732a19e4e85ba36176598c308d94a44d651961055d0a29422a575)
(br 78
(k 7 24 0x1089f32c3488b1461b4228a1594aa821554b294919648cc28b29555040d4d70cb1465048ba263a8108a220e2bcab152236598a50821461a4cf09f14e469222848a81508a22c2986725a14209c190a332c068a5072104c516528e48cc29590fe1f4528a3082144a099a11e2844d8c508a564288cd1460e4458970fe43c208a914a5b8951495448c889)
(br 176
(br 46
(k 9 27 0x508c511a294448a916e2f21428a8bd22e4ac4accb18a2254514928c455511494642551d11d46c9694128633448828462a5e19e19e7188f46c7d93f10335c2850708f24431c838fb2f400d0f09799e31c00c952a428c549de15228a5e9151ae43c668c532c2a4314ab236334aa8d20ab284478c717a2ec878a51ae3344504794a14a5184998a624bb8c323a3348384a9962f43497eb181a51511a2ec3e8190fe7690f31a4cca88e301e9525b85490f32c284bd2542eca392f16e5d45448d0942a44d08f1241c8298a21da4888391211a2f4978c32aa2dc2282a0b7454229511761a84a90f0fe2fcba88d0d2554288ed1120e4551155e42a44686915e25465044a0e32c4187f22622c4d89107258c0c9790921440c4a31d415e838e316e52832d2b2762b29193317628cc505d912668508c52ee4fc238ef136294478a912745c4982ea3b4b718a454469423344bca511d2fc2883d8879465485ba2e11e48b7608d2845551517e24c548cd14a314af50c5b)
(k 9 34 0x314a28918d24747794722e2a42883497a0d42a48d0ca25452841028d6350c284691566945f849c2123a45ca297a19654865163294194528550344a92213b0d411a2f4129150241483509a4883d0ed15417c7d0912542a50f0351d4454310c50ca33c7788d0a21f4a50c505e2a4cb19a1961f48a855152474a10821151a63bc878fb11a488731362fc558af152334694bc3148b923196134c28d306a2946787f12e14a63a5e2ac5f876952a28628ea28ab284112a28204263d2f454042879171ae24c679635246682a5412ca314a30ed142334b2aaa22aa88348a54641a48aa4e14a3142fd15052464d68412ea1f4aa95119ad2a0e1150846b8bf29e3bc8b966025244c69ad32a6141460d2288651561542119e1346da92284285650b29220688a8fa3340249514a22a2cc2f563196614d09752a4454b2aa22921a5a516547418a48a328d8528969551263e8cb2a20f4278550ea3145e897830d2f0c60a47515609a3d88e97e09415429cc30d419623c552cc3688a8fa14a898349524886587b0fa6d841061a0e14a3a855166474328a21c86592f0a711a2ec5791e0d2598db1462945f8650520e42880a5150a627c658651165484b4a133420895064284628191061421d44db760545e81d46b1a44bc5508f36c898bf0556941c85106a25c458a519a1044a96e22428c16c3b8468bb284538690619121a4cd20e0b65798a15e5f836996145284a38bb2a246c999232325048e8cd2dc234b32aa1f428e2794b1160ea358349b646c578b316e2fc518bb2f419a51896a5e2cc8d95117a41ca512443c31491891a8a2a5070915746d91312a20e8a8b714532c3e8a30a95548d95123a33444af214928a4740965187f16c1b49711614631d6315e2ec22c4d2261f4aa85786297628c750a48a328a24b4a1651b4db049034454b3284328bf19a2941c84112a14445))
(k 9 27 0x1630552c6a08b1a2a49c54831ae2ac62a53b23220e5a4a0a8a14558d4310715c35cb705da2a04958d412329786292f23e464a08911523b4e2ab20b60d741ca91762dc8c8af45c4541425da8a5647693b4dc4552d08aa5e2928391b31a6b4be9512e23b48c9595e44bca09372a266841d4512f5e42dd7d1415449694a2e24bda5065a8a8e89782dc5d5545f8a30a08ba514a50ca07a184950a50d4284b32ca23a0fa50b222828d8c8a2a1440aa454a297a48c769a51661942295d12d1843691d12a8c84a8a2942348a28a092a454348b32320d4b28511040ba5091a16d2aac1865a2659c0c91b2862949795928a11725e8ab22548176548952a23b54502a4648aaf22322845b8cb0da144208692a2474bc87d12a66b120c22448d8bf1562bcc094511b28e41c28d1507d2fc57841afe25e6b9131243bc639071a62fc6b9452544bca909f4641f52d2aa0778921066289b156a492d12a5e42925e92225e6b85791212a54848a8a17a4f9550a32840d51923c244548a715e33c0d4d72a227caa80a94265865a3a17a284109792aa2a44a96e292255071de38ca18bf08f47c9b91751c4eccb1520ca4885ea5a2dcc091322a46441c51aa216e30c658638c31963bc6da2a58cbc8bf0a19862fcc4a8e065550b70a9226979ae19631c4887f14624c718cf032514d28652f24bcb1a3a0c61ae26ea38b717a2848a8eb31489a362e85e8919222a48b91d055284b302248f0baa48a133575)))))))
(br 140
(br 139
(br 121
(k 8 22 0x8888b122618b918224c589a648c162698c147c7186097628ab089a95e296a389a8a59a6958458bb47416c69a5e246ae8254eb17eab8a785da8a1c64bc5898a162458c28bb33e5aca289d306a3854cbf42c5bd37058a3e758858af1a651d4b0af22230497ab6968318a51c62ec6d92e12a2ca254184972fcb989d25e2bd310bd0b12fa6985d1322dc18c34cb925c3f8c5176322524c18552ae4d4a394b145574574c50bb97eb08aea5e092b197d3042fca39430911c6a28bb1625289b8c323e5fcad95328e25c5d9432c22149793a16e4b46184297a55c628bb2c2275314cc2fc1325faca51cb79591da1da5b8eb2b617e358769b618213e979c61dac38578999825889a8bf16e1ac528db2ec5649d14b22d0f)
(k 9 34 0x973145e92d2461fc638d315e22c6694b11d3ac6d9371060925d8aba1e12a2ae2c4a489b13a5bc29d610a72ec4753f0fe23c59cbd1867194b0b11762ccdb04a8bf38cb70e31612fcaba8e2bc50c4d95b2a64cca593718a2e4958bb18631c5b93b15e8784993e16e2cc55ce30b12ec6d8c526e52c55d2b3ac09aa29951611b652ca297d3429a97515d2c4ef30450c51ce333c36c5d9ae1025f88f28652c9d92b17225c6396123e2f45890b09b36c5795d13e60840ab2085594490851744cc9693221ead89a9de12e49cb88af1a64757505e99538ced07193e55c938db1a65c45f8af21e4ac5d99e23e2c653cdb1a66b8ac90f14e4d48f96b0fe56ca994b26625c5792b21613e6798a0db4b47695b2b23142ece312a5d44d48f9572ea8e899aba2967796e12d2444b49910a35c958d317652a5e286524488a49d653ca397d10a33c524d731a3bc3ac66a961326d838c9d2ca174679272fa635571495d42444e9b51d60b69d6668bf18e594b0a6a34c6b8cf13b4bc52cef14b63438cdb2ea968b28b294aae86686693a2f47792a25e51c668b29b6ac8719753b447c1d54729214a768c165450c50d5361438ca1896ab25d49586b98625a6685d89aac655c49a9248ca598a19a4d462a7e888638639c614534d331de2dc678b29862c69b8619634bc2766391627e9a92316b35c25d4709324651c4ea961c630c8598d13351434d3726c31c4cd6355c4fcaf0cd3ad07))
(br 118
(br 142
(k 3 2 0x32a46ba895)
(br 172
(k 7 23 0x4bc9105e92283a9649cae84894a3ac79a2243cc483508a8c72e4458d32ea24c4a8a51f421e48a9a0921889d08229a58831c911748b0c4b11664ac8590f06d2e4718db19d2449f832926444248cf0fa22a2e89514a31c9901f4392445e8b72422fc518490da34c4580912a274188412145d431d1518a18e1f4a50ca1b41b49d1112fc194b705d2542948519e28824cc518e23c5d90f12a36c8a8bf2425744586d0ea2dc59)
(k 9 36 0x1f44a8a48c24a9ad0a26d4bc9811020941e96934a6c4ce8911742042e8512921844896917aa6834a5ea9a29c5f8612926244797d154274450348af2744a89331a4cc2686d17a4d5650910691e620c4f8eb21641cb697d2ca33c878412ea4aac21642eaa4a220d610f031a4e4ddbf31624c368812c25ac99a922dc558a9922184269815945190a1241a4066429b62c4c4911092204309bd0da5d41944293a2fd8505d48893a655491d40692754d042aea4aa4216516e4289522412f08db4a4a8351462fd6116219436a6a2c23e83093a2042c88909223cc488545412a4e91557429606e79b2e25c858eb3024ac38c8f0cea6a8782bc6ba923ac8788891eb28a58baa4eab885844a6a9985ac9546c3ac22c8520426842d752f2614a5a7e4840a24489f0f6134108978d220c4d97111e5ac224a31022cd4d0579c642c8383d1961d44b8a32424d4bd03557421430c4fd2f11e3ac5198135a1d44a95e204598a72ba488ce9491225885e9352ecc50758a313f2bc859272362dc4988f22212741c22cf32162244b94d27ea4aea0ea628a4aba1b4b29720ab15e13a4bc6b1b62245983a97243c3e83697e19d0d48a8ba256d693f0a358438ccf4d44286592a23cae8c72642ca166578151b613449888aba1244bc550814842ac34caf214694428b92f4094ae8213154d15d1326048f96538a5c5953521d4a509317a2745785d26a254274cb0f3314b0899a4613e294e30cb1a648cc70be9969f89794d1641ae618bd46c48ccf0750fa32c8a93512a174db0e349c28e7996e24e27ceb09d2e531)))
(br 97
(br 138
(k 8 31 0xa18a32c65a4d89792ea56cca8b2a665aca997117651c6994b2c21464d45d85d162758999de38c2a64dd3536c32ca1a622c252ca39594ac3bd23035d3536c51d071c68d8879234844fd5d0a3a3649d2d13f15941c9b96b2365c45d8839de8581368397a33c698d7256224878990852742f4c50e332c9191b15918e858658ef2fc5ccc78cb262264449b632a10ab29721952f5210629750b943c95ab246d3b0995742ec6b8cf15e4dc698b715942c639772862169d9274b45d44c9590ee26e859071de274b14bc17a17a2e5591224d444a5e5742fd2128a2646089d09a94e4f89d9ae2dc58ca185e9352769792141c2fc5ea5a0ea5d44c9622ccf3)
(br 174
(k 7 29 0x9b93f2b685a5a524a98f3206484628b717f33c9889fa4618a6baea132b08bb1d4315330e2ab23349196d0faa384d06913aa681097d1540752248397d314ac94d19a2dc798cb0d21f44c8920b11724c8810421642a8cd0fa228589653122e44089951460911)
(br 98
(k 8 29 0x5341e65f9230d4888831160d20d49691e578968a235c59c1dc2129c27c9706b17e2f48109795ea689312f1ec29c9b09f33443cbb1272cc91053a0e33c3d8af1763cc148d721e0d41c93a0592f448c750120542282128c41c878a301a5b85191216e16444a422ea14648ca38b710626c989592423ac278cd0fe2ec7512e534598a709a11430869222248518559161943a83d26a0f6668830a324c9895928a2dc4d84492e444598ba146534999722f20ea4b8a288b292534558b226c1d4af04a484048410ba274668a30ab16e51496912124348b910722242c5245d2462caa38b88420b2269211654c423c43d6b53417e40b462d29f8c20ea59488a662f221e40b021331dc5b8f31ae43db11271162dc798d721e2057d0399e642c8190713a22c278cd0162bc518499125345e53f042124be86927c5649387f0d6484458ab14e40c578a32f4850ce9591d4448a28d21945e8451664b4b1)
(k 9 31 0x10b091274274832da5a4b08838ef1071de9788324646c8192733438c839e635c132998969590c64bc8530225e41d0b01054942cbf16131225a3a9c625a1849b89d2665882c6588f338d750851342044906b445650114bd122b285d3625e44cb4a14e2ca85893362174a39b513a334bc8993042745945e9e63bc9593720654c9694e24c9190b27e4cc3097d0ba33451849214caa6211e2c46699e04d3051d0ac8d72c52109f23a35c2dd652b22f4274a309a2454d0a48939472c44993313e2664bc9d302b28bd2564fc2741c64c9624cc108ea48c56499ac21333026b8bd24e31c7593f1de9684c896aca858718ba1626686699e1628e829c3493319e24cac8755944ea62328858a720e4fc9185591d16e48c4996108550ccd16610f41ca194d2ca474449620cb214638971841562c4c114e268588d21625346b8ef21e2cc9999523a488488589162cc5f89f3cc29636c852f442ca38db2b24847794d20e1845f8912042c4cf51436c5e8b1089034b095919a0841a89112628c4e8750fa444bb0af089514678bb13a2a8ba8858d316546c9f90a22420e8593a2864bd2d12d6c442d4504f89d594c093f0fa9986d87d25e5d4c10851545154d14517e28c53b4a13f41c978d721e19c5b91b0aa1fc6389718253429d4765412eb297a0ea5d4b10b2a1647496a220ea594cf1765c817e2bc2bca72645b9811d45982514738a534d88ad943166515333321344cc4c9a5674d697d07728ab284ca7e20eba9622ec37a694b11465a43e8891235d4668933044bc8105d93e25c578b70bb883903114879591c62bc9929c51cd71160d2208459621de12827c20c812644597529a33c1c8459621041144d04a6583e84094e6085893306329c4186119e328349121de5993a19a0ba36ca48213045f8aa16d2b22eab29320c41284d0aa56c1f51129a2ec6088928a5c83a9652f535))))
(br 153
(br 83
(k 9 27 0x2e2294ca97d0f3594cf9ad0921ecb394b14954cd89990b29962ec5c9574c44e9210489e6968668c528c48cb296e25a25ab09b52f25a46689524e4fcae99518a4852f12f28e2dc9197d35a13a799321031434b4991762f4798cb2ca4546285513a2cc5dc4e96e1722759d3329a84fd454742e491935122254214a5196334d3096ada1c94b45c848b02b29912d2584be8970c54fc315492f22c62658d08f9032c69a98d2163cc5292d274146408799074d4d30cd47413a9a8b92f22a84a92d0f32955d4445c459483a6a5143f8970ca58b7a5b4ce9ad3425f44bd1517a084bc98d2ba44442881a5a4c4335450373cc31c77a1626a8e839897946b284a8652ca13a8a8cd0723186689a0f606e594810851341689b0a2334214390922e40e489095264134630fa5f84d8a323a5144f89d17a334bb0c506317e334878a63bc978409762ca8e8a28aa28c1247d05321e3cca39270be59c8e92f2546b04ca8a0ca4489317a25a3e95d2fa474288c52c4c1)
(br 41
(k 9 31 0x6d1466292a608d31654545f4550d218d3159d0951943a8610c52444c47d0c52245c82f4628ef2e23056b0bf1e698981214594878d72464ecaf94716e604b898d52c34d2f042a92244cd0abadad88b28b18893146787d17a25e58cbe9222ca698b30f3454315a516e5e56110b292292304c55742faa4a7e09310f52d6516e6848a93a0ef5845b8db0810812f565342274594595913043059d0b098a604b896d2ba33c6d8bd44428cb91156543045d19a968254329150fa6096210a8e85845ad910c12c4678c70ba6545ca5a2549f97d19a5e4b493218232a3346292d65c40c5f9271d643c4b91d19e34d6b13b2a651c51d0b41c3cd8111d50c2863196b58c2444d8b7162268a38c11625d8a1a7ea2843c9f91f19e5dc3cc971de2d888a3618c18225c5192d16d610b141c334910a30cf182588b90912ac0dcf30b73ac9d03493a28c5c82d9222f4248890bac083f89d12e2ac97852c9d0dc2ad3f12f58446cbf302376888db0c66b8b68c10c12743e8891625143045d2925c5d118e1de13e40cd717e1de678c70f66b49f860a3a18cb30b11112745c8c70922244d04899a24c6b8c71d636c3acab16632c8e83e96212e798cf1614bcbb0f30b113abb8d720e6983d89f1c62ac4bcf3222b1a6a22a67521)
(k 9 47 0x6082752d0929a9792d2065ad6c8847d2d3043f89725e50d910652dc0f65987f2a61dc6d0b12fc3047d0d71d444831a2a2366796318e9a8cbb9206b27561046d7116d58463a6a6d45d165322c684bc8597b34a58cb0b225c59512a13a25a588968ea674da98d334304b2831962a2863c5b8cf2ce40c66ad654c918838c6bc89784eada9f858afa25a25ab0b5a26a1a43298d0ea0ea5f8a3166454b286333a42d692644d58109a09d584bb1351912748a8bb09a22412855332604b916b0991562cc4a84c99a9a9990b9604335a531a3042dc6509a2ec128552f288816630535454bd18a25a16eb29790b3274a28bb18a2f45c81904a2c42a94a19722a46cb08e313e224991226045197112d294269111721d49f84093a2f46297d2141152c43e84094a2549918a5f55d09d2c23044498d5241ecc8852835d71444a793f5b48f9b11de6d41562cc992d2444518519a65f43345899e25e638bb0a55942c49d16d2e42e4b493f41c35c6990725e2e4f34d46942751166417e2e4994544449689d19e4fc5898a2ca6582656557432e5a4a18a52645da8a063ac64caf2156334ae85520e35c6987d1021222e59d0a327458a92172514668c52922ec4905ca5a20ea489513a5e4b885f99631c8884098a2cabe93f2146106956328a584b49a14d4448852f226a228650ea1826684d1760ce309ad0bca8a9f981332154334d317a8e8276878d72149f92324e31cb08c11de6b41f59523a27c678b74c421496842a2a31521)))
(br 88
(k 9 26 0x45a6a1164a9d529a2f4ce9890ca26a1a64594a2ea0c4668bd0da6754530a2ea3cca692d3141a51514720e534799276541f44d41e945196a688a28ab28a70b28c528a45489012644a69a90a20e4bc89d3040fa5284a86a4b4368690eaae8798952ca06d5e438ceb19a244a1a8a28ea78cf2362ea042a2a3e2ba958a293b2169684abb214551c5752329a9f8918bf2763cd1515d2f216e9685791b21e4782d99e4fc32c954bc28a244650d20b41883a87f0f448c452ba1f45183a99a254be94e27e3051d13f14753d35197085a2aa78d703195e6586791e3343cc8b1592744bc8a93712aae8c123629e9386251b11516e47cf30af2ca3183aa0649c758b2a761749aa5a26e25a2bd2f26a17493b2a0629f89a83aabac889aa9a1650622bc1c9855644e8ac99d1948d93f112174d28d718233430af22e26351d1948789112640c4b8bf0c24fc4a8890d21963f8b70620f44595d17233c66a8a1b82f285ab25349d92723a46dad1750cf19a9a93f3aa4743494d28e20619a229b127ed284acac88aa286092a2068584e8758c14d51510314b24e3cd7523651c9f8693aa47422a3e206454449533221f4a389529aae82fc9524c47c11e3aa062449f9572ba56475845a16236979454b42cc67887877a4e33c799071ae4f867a361965389b12e083304b70cb24c655ac990750c49164a99528e18233c22a6a1944d4a7089594304c5091084ae8c486a0241d45393713e27497b3a0e429e3ea9a2e549)
(br 83
(br 181
(k 8 25 0x124f32e42fd070992dc598bb0a558447d2f292132658668a316e35c8586599e2e49d0b71964a849c911561ec5b8a30b21845c89d14a204c5025a519036244917241c798cb0b2254bd04a93a21e4885924e40c4b88b1563bc6b8a30b736c34c3cc8b2e44bc7997a25e13e3a99a5f42f45ca3a19a3bc6b8a517a9190a2548aa6a42c1293725649cb392f09532c49d2d0952fc254c50c5134254bd17d22a4d45e8aa04a25454d3124e4289aa461468e855c594851de4a8cb25a2f45c88951412ac697913a314cd0f32164b49792324e12c128bd32a328698f314640c47cd70f343c3cc9b1351ec5d898a5e2622551d10349c42cef1acc1085a5a38c8189589f4fc55ccf0bf28c6d8819ae25e778eb0ef48c25662a4e2562ea9f9351ae4bc79a3e47511)
(k 9 27 0x5941d6ba95f47c55d2f58c2ea4f9026344bd711112ec3bd2310625e2bcf321e45448d4556451547137184448a992330413e818e320e222a987b106294878611123046ba4e07231444a4212a5f4978304f35943a87d19a27452a6231a0fa2484985194718e96903246254659321544b432c9d4545844898a20e3cc5b94725648c2a8cd2fa6089597525a65425e85aca634a4a22ae8bd26a1823bcab88f8c74bc27d0712b33c42c8394351c51cb70ef35c2dd0f0698912fc4a8a317a2cc34c59ac20925d89d042aca1764bd353125f4c105797e18c9914735cf30a29753cc638d72c249c778cf1274bc4bd0b36c19e819652964bc1ed2321620e7987797e2f26d8ad9d624e4fd1f4454f14318232c978f3296296878eb1c61e65850b32a8e80d24a8421071122494a08a19e3a89fa8e1f45d49528a25e36c5b94a4749909915e124478a32ea35c658b73cc47cbb10b4544bc3127990b2625249191d0994d44904a0ea1e84ca0e2ea2a88599e1e64f89696e274a2972092204518b92f40978424d56127ca192319e114068a317a1ec5b8590c22e44e8813141461ec878d709a4ad97107294a993128a25e42c4c86113a314258858f66588f9071c63bc6b90f6043ac8184d9c650c918994fc43cb70bf0bd36c698811222546b8cb13a1026285f93e2465b9e613f51479a3a4289790b2a604b32d4717a0c69189a8f62dcd687590343c52c831ae0c62251d0978c652c5f9e60812141ec6b13a5f46689a063254a30c50d62e48e94524623e79889146334bb12313e479820c727c778a3a1636c758a59c62c68f84e9a60c727c5f8a31324882554748cae84886993e48c5b98d0b349c678ef0e355c2044894636c758a22164b8ac9761b66b8579472c634c4b8d71b62ecae91f1c6798ad94326a418a5a560c24dc9f89d16e1de53d2f24e35c628cf07b1b6334518cf40c42cf34b44fd1d44587))
(br 69
(k 8 23 0x19cc72ecef29a0d29589592a51490888a8627e9889faa6ae8d720e3cc8793b24e13e27444a3e1594ec5754532a134909491764c46292d1ec47c2fd271764445c8bd18a524a19315949a80b75bca30b73ac9f98a18a6388f99a1d6ad8d311f48451cbb1de1d65f88f9352ca534779272225d4349b61462ca36c4b54746c9f94520e1b69385da4634c9599e09f59c519212fe19e8d97720e51c79a16a786d8c12c22444a84454f334989ad30224c718bb17a8e8294e311e1d65f8719de2cc5b84885b93a2925f86097229425cbd0b332d1f08597e2cc610a51de1dea293517e5d88f8db35c565270a32222946694310341c718d325642c2225f93e12a6585ba466786689594626c28ce313b43c33d4309b304858f30a332c5985e92e1963ccb70f33ac5d87590748433d233156b)
(k 9 26 0x574813041246097219417e4f8ea31c1d48a86513625c4a9b638c172ba99e13520e4e99a22a4288a91d23e23e9a8cf1761946691229a498534c15e445460b0a26a334ae98522a488c689510a5e8ae94a13a5c8c10d2a79611126b42e8bd1616344557923a62453d0b28e1944998512d2942945e8b92425d4aea9a182428e36942243ab2a25e594b186724631c4e8ab00c6b18ea3cc32aea2ea4a8a509d59463841d3f2ca3cc33a8abc84e95d53416e2fca54b413abc9661270a39c6a693714b47c5f985146334aeaf24b43e89513a60815e51c51cb72162cccb2463049d165515150cb4749a85f82fccf3342958712d46cb186788f5d45e4c111f4fc33c9d0bf2b2858859661973044d91b1d60849fa2a28a28a8a8cd18d4f0db2d20eaac8a308595d564678c1454499910c1274359720aca1e3cc9b91f2a633c9f93a335ad10b17247c28c6d2f21747595b1662dc328910b338c35c9d0b723e65896a8e25442c558a30c217e968a516e1064e91b3342cc5b8f31d65144285d12a36d151152ca5844d4e323a274d488e89312ac897912d42cae871a9a60ad64c8c5))))))))
(br 92
(br 95
(br 93
(k 7 27 0x2aa2a855a2a674b28062478970c63045185b14a3ea4a14a3083388f1463a86086a29207d27c398ea4446991b1361fc3084d10622c608922226784787d2c4450921d4288d30624547692d14e20c108350f316c678ab0fe2c44582489a0ea47851982222498f60fa134609520b124222476a4a26c268a90a9304188751b436c538930aa57945)
(br 87
(k 7 21 0x4c9e61cc3f8931361249090a26c3181ed1529e478730fe0ea1cc8936c132a38932825186d89322c24d0708a9b624cb18a320e6383cc9335c214499a611224cab0990992221ac398831463cc3d0aa6941284509a2aced11b3bc1751d4db07a1843f89710622c1d4eb1de1471d4399171062248a93f46c6984d1563b44996215654824d7525a0d4068ab10625cd28252221546084d15222535)
(br 66
(k 8 26 0x1263bc7592534234c8d85b893282799752b262451c77a5e15622cdb1332ca3f824d3317ab78538db16c59410541544d683a8639b612e698a711b24c51cb189341c34c450754ac41c6d97a28e77897a1e25a7584c87b15624c4bca31822a4bc8999b679a2a12e31c1865b8c7126518ab1162a53b08b8c326641c7794e888a38a311614e4fc6d8ab146494e28754548da420f329c698d728246c518ab15252829cef1ae14e2a4f31b68e87586d94a35cb191d21e41c8d8f30a725c498798db30436c5396e14e15531c4acdb294d30eb2ac3ac698529b62f45b88b15646c8986d11e2285287f2a51f07725a264a38ab15230c2ad071de35ccf04993331c2645e89b22a4c4a088f3ac529452c610660841a0e4ac548ab0eb30c20ccf15512b41cd306d8d31d52f08e91626e6992d33a25a978a511d46c558699d620ca30a704e2f4558a50d2236548519262242f8698ea132368c13cd0b)
(k 9 32 0xfa0ed1f42892d0b25944f86a06a12e29c8f8ed0771fc8d8c107d0d4ba9ad19e4c8608a20fa3089b4544848907d094a48a907702d02d0720c47d0941dc451210d45952d0772652502515d0d511022c974949a88f07a5d4759621b627c22414c9783d1dc3cd3314746c698449ae3b44b4c728c1293f0891b420e2d92b22e46c618a31de1d627c36a162dc698a719e4587307716e41c3986390645c3d9491ae34c618cf1fc31c4f91e10722c9b0d32c4750888a09322ca639350e63a853a4a3cc26cd304a24a116368611e61ec0687f2245581d6128d323623c4d9111162dc4ca4a4b8229821da548d20ab2241d43b93e2dc4d46915408928c5886d18ec489b1166941285523a4d4228ab1523044d09a8798923e98d07a1344584448b11e3cc6d8831a64d4128ea12e3089b33a594124b116e5e8305150991b626c4f8590a24d47509922c5e8d304d4591f4970821821282a8d21349086116249835ca31112229691d2822246b5250466383512f28c6b9320942646102165191f1d49911235c8b8c313e0a709627c6b8ea8a8ee1321888892614328cbd04c92522c5189323c2225189a22a60860a6a13e31c550a30772163a8bd0624d43493f0aa7985192725e35c9f91322e47cd304492f1dc2285b1261fc2c91f04a1cc348d306a0c4268c12dc0d24c8f30e6304458d326c34c1a89917a58830e4bca718e44c458fa1328581ad0b26a0644585b04a4f87f1ae224698631261a46089b16e2c497027c492f4a95540fe4c85907a20c3989291631c6999d0a2304968350c25a4a482b912134ba8930aaa28124a302d9121dc8598e20e3ad571ae2ac4986d8449a63f8310c72644b488b4a31227c2a9de242184970215141d4250892a4a5))))
(br 109
(br 149
(k 7 25 0x1110fe29c3394b162c28ed28e4cc7591f21e27c43d2f32a15146d1509d4d42648a93531c46ca528a18e4848990f2224cc6194516228a698eb085454ae8ed4945d81d44f88513a24cd710624e698bd12750c63888a162867594607a0692744c84527c8a8c71364944c48d05551426c8515610a5798210a18257857857a3e6b860a8e0af4552f12546c544b10771152bc4291b26626c508831a651857ab209e4bced0af1265e86989f4dcf3)
(br 167
(br 59
(k 8 22 0x4293a04a538a297608224814d332aa1aea8a2222225e4293121e155591114844bc8da162ca1768d88f34a1f42a8d333c55433c3a92746c798c161433c458c714652888860981275350890bb22c67842d211f4288590cf5042f4610095e54d13511f19eac94526451452446c991d4528252c41a6a88b125e23a2bc6991f33c8588585799e8d88fa262b2624bc90b2d218c898a318e4c88d88b24e2c54d0d351460aea276b194d2ba59cba88f46c9385da1e19e545491d626a5349d94122ec0842a6620c3acb31362a2898698bb48454467a221352f627cc59335445451316617688814a3a2a28d92119e8f8cb88f4c434c6391729d25)
(k 9 31 0xcf15e1fc5589f12528ca6867a2213e798509da10a9984291a10a6086089f2745d4799632aa474a891b26e4d4208929462dcbc8a89320aa60867a9a11aa08a68aa8aa4e833c2d9251062088f1325283ecaf1462746084a0ea494b104fa8219ea688d23a3ec50ca71a69091211d33d0b0989da1da5e8b10c733c3050b26c224224a31662345388f13a25e2a82a8fa11260844a8a4d42bca68c11667997603a93a6b85b92d31c558799a606125a17c4fa4a5d8558631a62ec248aa11b2347790b13a608578799a643c558c13ec3bc3ec8fa6a2e64791614209496861112134a49690aaa28448968ea33c9b0c711634c5d9350f62dc274c11e64182d84e8d32c42bc9912f444998450c728418c890b213e5d88885b8b631c4f8da29a5944d10f23c859462a231c6990b1622ec4e84d0628981c9a50c755c5089d26a0faa68b49412647791109a93a6090b09f10631c5788f2eca2aaa11125e3a92d2360945b8a108d1542294d28a5e84b52f29a11e264989214941285505b2dc5349d2942f15709194e3a8fb1ae22c4187d51c4291d2ae5442751140c778c11d61a68d86bb0214634c1d4d707d474b10d73cc5953321e0ea274ac8eb236264c290f29a694b28c13b4534609332ec48c1fc57a3649c2be76a1e2829092d2222ca3cc854943bc63a2619e1de5d89f42c4844e94d08931c4847d1252c44b533125264348979a624a6087797a5142f485216aa82652f16e2e6888eb21e534699251e62225d8369822f42dc2eced266304554d453))
(br 77
(k 6 24 0x5048b8612462845198d11a1b48191d1553b427ceb06220642ca18bd10c22a3a89f2463bcaf116274454c111522e79831d332266984dcb75442a28e8c733c52c83042a664949892128a2ae8a9231153bd0f)
(br 59
(k 9 24 0x505552ba45c998a70aa8851244f8af13a4cc8b9414dc8988a88d304024a50855e49a833c578afa3ea88a708f5245d53b15f484ae8c58af58d252da061124178a722e4ccbc90b13a3045293559c46c8e96d32a294609353bc26a929892f21b4979132822949906793723a2fe5d96746c4dd0f2aa2aa758879473cc59d0312518e43c9391744c33cef11b20643c9a98928a474939172d2608235514444dc8191729c45c4dd4142d85060a660ef4542dc5312660a661825d9756ec14cab9e62668888799e24e4bc33d5740c0fabc93347c55d670f345c19e4ec3b1e69286b8ab86b86baae2991f2de19eaf8d308f4dcb381da66dda3626646d0b029a22176979251e65385bcd721e24c448ef2222ec69ac6678d318631c4f8b69ae55c45d11077946858eb2ce21e8185d8a329c4dc4bccf1d692802c87a6e35cb70d712640cc100b25e40c24d1b47c1a685aaa10f2bcf362c3cc8787993e40c6786995e176b19271861e62bc87a2e2066389d83da3640c4f8f31566b84ed2f13346c888933bc3cc3cd0329c4bc4f91d42c6b11f11a264264a52925d4aa92713e42ca291d2cc27cba8619762acb28a109f1862645ba4a22c6985d98e24c46ca50a513242d4d13b4443bc43c9d2161fc8544d970ef0d314628257a360994ccb709d0aa6087791619eb28c30bb49430487a2e25a21e9191724a2f5470bb3ac2aa60a061de1ae8d9651a6186819171d647867906182176928a517a214698c744c2ec6b96619e44c930d722e4dc4f8b73cc46c4e89313227c578d318e26687889a4a3ac35cf30d72cc618798d71d630c55d311a68b8878b35651506b90333c7995518e45d1107d0c14cc46c991162a2bc91d1334444451728a1322dc248aba2e4dc879113cc0992bc9989f1032745d84f982a091723a54ca29114bc515750ab8752ec54cf32662dc6989914a1326391b0b333c8b89da22928a087d12d4952147d73)
(k 9 27 0x22a28c588851764cc779110eb0ef44c579771f6338a399e226358a3848d4723d4311313e638478c70aa508a192f19e2f8898ef25e46c799772423ed5f11b08f3045e9110a131c6988790327c5d5130ef28c43c8509f4cc3bcb10ef33c8e8f34dc3cc9d91b2ee17c679062064b4578819e624c454c10a34cc1654d08d51422a4e90a11e264cf0ab1322151135c4bc3050f1a631c9b8f31d620c7791307f4cca28bd2dc2ea8d9452aa24c8a8f31f6598a0917236474918aba4a10ac09351210494948b9410c23044689d2bc3bc9315535ca392f1e614aaa8a718642cd0852b12544d690a65459cb68ed34a654bc9552d2614c10855d410a6091b5244ec1352f10a4ccbc9510da3a83a8a522e24c998250d22dd5d0aa8bb1d4a0a3a0c69a82144f8c147c34c6915633c588a30fb0ea578538af2ed256a418e4285395e2c42bc9f0a240c3cc50c8f18e2d85d8b710c3cd2f1560a74548f90b19e49c898ab34c34c4584294a8d86b8f32742423a91b21e15e9291504a2747783a90a5188a9251155049a88f8da1f44288b1466089d8aaa665d4a289f14e3bc9a926cb82ac8514a4ec8e82d1622354d08d0bb2063bc3d94915e0da8f8928ea4f9171031f46785249a9171549d09d50c3045796e182268458af2148d8248af22a2146094614640c348af2c43045792616e3bc678d72ac55442a9a18e24a478879462dc544f31261d49a92113b534a55cc0ea44d1508b30ca694524a33c4789a8fa3044548d03d274214610cf294215412f21b45440926489)))))
(br 81
(br 87
(k 7 21 0xf62ac6983109231c4488b222428b71f617a0fb214b708524c258268f64bc4783d94e494168453143ec459422744f88a8d726418434c5e8830c22488f11608f1d41d5813141284d1260c4a68a113a264b108b224889ae31c8180d0c20c4758c106a694a68251662c4228a113a2f4ed)
(br 131
(k 8 22 0xb691e618619253cc9989a9a649c34d4f09f3040da69a5e5fc304938eb15240ca70a71fc242619de24634c7791110a24c4c87b0ed06e4b8a758c30c2d8c515620697a5611627cc707f182418929490b74549aa1e04e94e6186996e31c6252b0491444189795613a4f840c4987d5d4b108b2a44d4a113526431c214c55341f4c108421e6394a18a2c4a092f11e19c76845266292b29150354d48884d141624504a50c553434ca91425e81f4770b624c54859112112628768da3022943693a18a4285b92f26a2a29da2a30a454a3a4222a3145298911530476862a9a4d4a48b1134d7)
(k 9 27 0x3687514e10a26e3ec232661648984f17a45453877222618d3053c3688951c1121dd0f10f19cc507730c43c9b3ac8e82d93e4cc418a7845a1e3049289907730cf31371f63cc529552862a4418be24e10a799a612d30ca795521e27c3b8bd4bcb70889862ec97a562ac3ccb312d026c6740c9b92b2765cc27cc54bcab88b2b618a6089314750c59849a262eca692522a2dcc703b847962092888fa0ee2749908f1061844c8ea0ee3f8ba879a6a132888c51828184d51b24a15c4ed2f09630c95a1e3b8fb2061ec2485f09e43c6091104525c2b8558da22c618b71060ea298b61521443092611e0fa558931162dc628991641ec358a78ea1f4538930932644e8a51524284e8931252941dc41a2a2ec76844c772c4318b30ed2a42c8820da2066188d90a26476824a6a312528459261e62d86184a14aa68c122440c7983e92d4545288b0775341e63ba4a12c499111da4f9ae095a2258ca691d31c2aa63a5e20c5d9571f646ca78f31d68582a6969492066b83b9623ac5e8c114e14348cc3062a8e888898a0a46444c706b24e0ea3d95712352c295030c13ec2dc3d98a17330d6313346d2f06b98a49cb190f18244450ca714131d851332823049b0a3aea444429850da8e8294d72cc314448b12ac30c53d1d136858224294774bc1f5112ae2cc22cb70b72f44993e09711260836a221842941a83d18aa68888ea18a4989b2ecef)))
(br 88
(k 8 21 0xaf46c1e86d08a8da61891a5e24c9909a2f43e92114a34c2654d0b29152aa4c97913e43c1094d29234c908a5274275591062491a4b87f0d72bc1ed0f07a21e3a89f03687f6252b28e0da22c6787f0fa0d48a93215e77818c8318624c4d8a51a64e8ba92314a9084b86993a0d462a9a838338752563bc5d4af1a62cc4f9553ac22a4b8af0932746b8929a615e1a84d0eb2943acc529a5b85d44f8af16e2488a93a0eace80d0af11425c6b93215e45846a8a0fa1282489f3142bd4d1212942822dc972421d4544998a11164bcd321e0d45989f14a1f462a4a798678d729a1e64b8ef13e564bb08391b1863ac5b9552744d82509229a6283ccc509a24c4d9551d65347d95e51435d251250c3124bb0cf0d24b8578bb12e18c529122f48f)
(br 137
(br 53
(k 8 25 0x125304891a947c9d9123ec4994d24a6b862b0a1829690b096912618a120619751c4b4892ec314529d630a5982dc8ba4a50c8192f31c1e65d90b182275110eb25e4745d8609e640c40d0f26c22a4d86198e3b4c28fb0fa47c4cab212f31c598c32f40d72dc8929a26c8e9852162ecd312f0d722a798c308922c9385586d46c5088f9761864d8bd0b734c10a6b8fe23e554768fb18a2ec8ba2218a35d030c316e24c6998e1a631c79a4a22e24a6384ba1e46c698993ac25c3b47989318643cd70d72225d85d8f61ae3f90317a126638879d622a2153711534c535cc1e64f92f24e5648588a9a625e8190f1d62ed2b)
(k 9 27 0x931161ae5d8b71566149392d142214758a61565e82998e05331c6ba060319ae27d7321e2f43f9031821cc508c74bc85875a3e0aa31447d1525a2dc3146924218aa684f9264942a48521618e7584ed0f12640c318a91d61fcfb224274978bb34c31cb30a089f25a24c892b244498a2e18e2ec444c330a35ca18c108522431d230a38a631ca1926112528a116626629a6291f2aa164598a12dcef0c10c1454779031662945e94f0b734c3a88a98e1ae34c8188b0fe61888a1618e4b48591721e3bc3cd37614770c70c742c458ed18a25c7587d97618e9b88310f3cc25c778f345c699361763148184caaa1828a8a510a1826986321646c558f329e9582ed1f22e1ae0ee888f323e26c445171ec1ed0f0a52a45e846911304304aa91514a2f43a91b1667586b84991725c7590a14a6985589f18643d59085aca504ac95d0c627cb498e2aa45469845a3e114598214d7274248c10a55340ee8fa22166c488b89b564112348a114a1d4638b31366284e8c10932a4ac9da5b8821030a51826b8d32244ecc70274bc45d11077089186264d713e57c8bb2e1d635c530cb98eac89f89f1a64d86b9da0c10a1314bb18e35d0f0c71ae34c5da560c74bc888c1136314ef0eb0fe264778f30ee186998a517a35c698a92dc2225d88524a2647984c98e34c3bcab0fb1de3ccb753c4f))
(br 144
(k 9 24 0x12f5d44d825d0b2148e93b1122ac51c42cc33cc21533085156528859592761a42ac7f53423cbb0a50c511e55a3623651c5599e0c74946b8c319e5d4564c51ec1f6678d31d62cc998c314e3ccb706d0f30e45d8b767416e41caf12e34c5d8449522824787d0855d42dd3b2aa20e5285e9e61dc9304b95e11a468fb19e554af03925c1d48f1762c8318fa1142144d16627c1f43d0b31b4494291360af2141de4298a11a4f8922ba634a507511a3483a96e8886187989f8fb1e63ad412163bc9786198e42842b3a10a1fc350af1e6d6849b2a0cf18e5d47794525a2d2a690a27ca4ad614128a5348548c29a5a48525a574caa362821ae79a3a08b15e30c4b90a18c3f86d176455590268c513a4cca484514a4948544433c8890b11127c46d1d266534879550cf4947983149d1e65d8515412664951f06290a2ed151ec14a67852a8218aac91f2aa5148a8be93b2ae314ba95d39249ca2a4a5b88211f40c9988b1863ac87875a4a1364acfb13e11d2148d92b42c1ec6b90f15e51c8aae61f642c1124698647c4bd4114e13692881a1e20c8f09590a5cc8f88908925c878d70ee0ee3d94522a4988f8a713e14c8a90b1d630c4d8bb21e798678831560dc9997308a14c3b8bd18e51c6191516634c504aa9153ac4ccf309b29c43d1f2dc6b)
(k 9 22 0x8b0ed30cfb1522bc5e86291e1122a4799ae2cc5584498e1e61e6999a61d653879a061363ec8ba2213e1d68b8759a62bc7d9031562066b90f4ac49488a3e1828584d9de0f3224558bd16626c958932168d85581194130c3d85bb1633c578779760ea8e8444770799126b90b13b1422ac888608a10e4c307718635c858ed1ec1fca70a918646ccf0772dc57854a86cb88198e2f435ca29a62c63cc2ecc317a216638799a613277823d591f6304928a4ad22b279b5213e1de5da222228e86990b5ac43cb726c49c5b8369032c649c2d99e19ead9170c34dc21e769272b645cc71371dc2ec5589f18e18cd717a2066982ecfb0ee99860a2a2061dc63a3e0ed25c5d876a1e51cf35cc216608d31ae46c6792522256427cf34acd7186818a72eca18a913e1ae7d8ed22213e8b83a8cf42c3bc5d9361f65784749b1766382ad970ef26cb70b7089554d30bb12e2f4608d3186564f312514a31c4493528e2dc6ba1e24e3148b85d8f31a66b89b17a2662ecc71333bc3bcb70d342d4f0f30c351ca298d1764ec2ed5d1da2aa88879ab2958fb43c3b8850ea186958890fe2dc8f8a90c335c678af1a61ae34cf30970c530d350a09a652887a8e3bd0713d2f)))))))
(br 84
(br 138
(br 118
(k 9 39 0xbab5217a798d623c5b85595b25c518eb2260e34bd4b29e13a998b28bd24c6a454d7355c25d0b24623561089aea2c82857547c146b0b922e6ce82f5a91266085f9120af4bc518b31ae2ecab8c113abc834ca14942551b1992364284bd612cac483589aac24944685910a46d4326e1071d6b09351122c250a8e204624d4979332c8811a284678259a697927166625591121635957916324c23c9fa3e27e4c92505fb12608b15142d62ea2e810a5e2446944d0932ec584351436c4a294b11f2fd3524e176d097d0f36b42855911e5948583e932624c685088117a17a24d8904d584b2aaa0bd6a4349451121125088d1242c23390a25e89834d751d69b84d56328a34cc797d2ca47d3333ab48a297526a10a509471766453b0abac22855d079afe0b6588b30350965b863a0e20e4685f8c70b26b869946089a4a0a97610a8d83e85589f214348bb13a234c10bca4a304a288fb1a6c4beaa657406b214a592f675690f356409a4489791f2b25e4aeb520858907992a2444e87d09a0d4608520332142153b1133049a9231065e81ac890fa112428ce97a2cc6086905224841d6331e17a8991b17627441c930af5e45990b10b31c7586ba460ba21489a4ab08cf50434c7989310a09a5f8c728e33cd88bd0a724e28ca38971a62dd5915918d624348bd51458d912865b45d4a1989322b48a093a57521)
(br 83
(k 8 27 0x690f6264ca89f11a31c5d8a12162c65e8af23e13f254a384e25647ca9917166194930d320442c97a5a10a2f43e87f12a45c47c990caac8b29695141f424c950952653509528a204c10cf4941e65199d23e2752111f12632d794d50f3ccac8831462849088d2a62f463851cc742c42cb30879e65d8cf1a620e20e79a3e3bc484699d6176958af0639a63cc598bb0ee8b8698cf15e1444f8b29264d87983cd0b5849a92b4b46b040a7e5545d86311204b2444083138a5544485a0ca3d83e92547c1ecaf04a0842884948121427c319352f42049089a1e632c258eb2dc51c952fc58449ccb25a3bc4097926e4fc5791f26a51523048b52224b1)
(br 41
(br 153
(k 8 30 0x978d296e64c6acf31416742cce321e234caac21644c57d161262b983cd4148c50487a6a2aa4c4a123e25a19685a8e3ac4dcb723633ca98b5b066b4a591f20e5f5410bf3cc262b297d28e9d8898a321652d5506856151c554b72ba978a08a348cb682fd6134a53c5185fac6274be9ad2969ab520ba4d44c52d0a35f4ca91f276674d6bb21655549a93b644a28b080a9570caca8b7173684da96d2fa6b4b291f0be913585d914125ece8b0aba64424434d2f5144dd4b16110a4e8584b2ad624cab9475556919d48455cbe93b2ca9284c84fd4112f38c8599616e518b5a0e132a591b08520452c8dafa3cc6752113b49452c858aaa2643c79977342608908be8ee42d9514b1662ed5309510246cbf0a31de255235e4304248ccafa4d4678bd25a514b69a13b2494b1)
(k 9 32 0x17307197a2145f53b504c88a093b5e4348b091a5b42fd5d19e204588ae9471e6ba8a08bd5542bab09422b2274589412ba9684b5592821765e8c12f2cc8a08b0a5e5645f485216b485acac9631748d8bd47c1fc8f85e97e43c4f88515d33c4e8b12ea2fad08391614d4cb02484d504128110ae9552625f4ba8b12b2d498d0b62544110a084c885d1412244e8812f243d8905b0b709f92e49ce31825f44083fa3619691af21c65550b1634d442d3705f9c6598719de1232bceb05914138cc70a198e0a4931411591794bce30ca1c69a869126cc83293a1416c45048db8a678368650fa674348491790baa0b121452fc110858ba54ca38810fa53d550921ec67ab24d44f89d0da194ea88d2fa2f2ca9993121a4cebb21556a46a55957419e38c504af16e9786594632a898930a2996a589d2ea2ae2bd5917d21443c7190b23644c4989524eb289790b10a0e44e8492caaaac20bf42c4accf13a968329592c49905ea82204ec9312f253d210caac25f450965262514878352dd97d504504cf13e2846a455d61654505ad2ca2d8112a3ac6178aa84b28e9d8b1832246d88a092323e2fcb30b30ca20c2688f1125b89f955484246cab221576a4aabb22042c6a38b735a764af9230ba2cca2865965147246b1ac2574be865a420d25159104cac2484b281a99e108b109da424480a96510aaab1204bccb175612a63cc449912be55ca799d14247c6753125a4ecaa8b135a5f5a5098aca9b89d8cf091a5e43cbb9961822ed1313e1ae20c3d89f2a65d4608312dc48d951232a616e3595e0ba514a589f2ea5551f0b723e46c75913594594aa90238a654bf5e525))
(br 62
(k 9 31 0x22e4bc4b8bf1ae33c4fb1aa0b1ab5aae58d3514225451d756a45048507726455dd918d6f40ba35c67b1a6586b8bbaea968284968cb2b6cc8212ae26aba99f226634d0b4a1356a42f58d226e4ac2097b52ca91a6d46a45053157455c156b5a82928b0b0a2c45d52105fac20b2214ba9212f42144105927c5088955428245d310a30919962f498a822ce508b3079a6248c9aa96196cc84a8a35544c48da7626aba828d412aa27c34827ca332cbaa4ad485042f5471d613e9399919e45da9276684ba8a1724908658d4a8e55c9d921072ae8148412c57d054d6125a27c468b12aad489aa62b68655a925a27c9d95f2ee13f342b5a62724585352862c59108d1562c4149951612f44bc4a92124a48c5882e9255546788b91a17acaa82282c291f1314b40a4992ea5b424a304410521243499525a13b4942512aae8929412aa6444f9130991ac5f8bb1625d4b693b24227424842c48778878269763cc6787b5f45058512f47c899a50956244c595342644ba887aaa2fc4ed6d17d1ae684ca9550f66252112557432c9f5e426a989022fa1311c6979a52da6144699121e5f4a992725641c8db122742e655d3531e44ca588389a9961968d91313a61541083a82478be8bd214a7ac226a51c8b94f28445c9aaea04f996245612646444aaba26a8f8811894846248595713e51c2f4cb5556914710a1ec42d6312d26a4c8489de0e34bca189d1421fc63aaa1c65e86590614131c6795d2ec53cd30cb1324d44788527c5044e8b322634ca19793222849a94f47c19e4ca1e0e34b4a595b0fe50c8f8a110a5545e92b0d654c4b89d1a62c4878ef45c29e5e84f98e2c44d8ab25627469a0e1c618f1fc5e97e2c65185e8d62ec55d170bf42c51d2d1a62ea5892113a15628cb33cd59)
(k 9 35 0x7190b0f620e638eb1a635c3ccb397622420e6391a2742fcb312a17a254c10609a62ccac9691e62f45d81524c4d44293e2162cc5799e1a63cc2e8bf0f643c978bb13e5b8b08e31e64ac7592329651cbe89f4941d6358d71e611e5d8b309b3045f89d6642822b22e88d24ad49912c45e41899617e798af1463acb18ef1c6ac9ad24a5d4598b70853047142d10b12a2bc608c70a458844c1c6979953045f9e66c442cba90f1462dc758671de6c40c8b35641fcc725617e488ba2740b728e7989b10627c4990f01242c0a8c7594428305410e40c96d2ea6840a535194504a29555a44bcb19952fa30453d3511720cae8d493e3bc6390f2566859d020e2e99637ebe87995ea096d2ba04b565650bf4d40e46505d0641682c92621eb48b113a2b236b32042a82175796245644e82c9269682b22597e0ba3f88313e41c778eb1462ccb48b710f1cc1688d07f31c4289b1242f228a9793e27e28c4da1e4b4a191b12d4ac9299e02cab2a28650444d41550c57916645c4f8cf26a28c5882d0da2bc5b88d13a19442d2d0cb254a78ef56422e5555951c50c839791de6399931246c609257642aaac90206219e4a8d21262145b8290cf1948d8f32c61265984285f8fe24c4fccf2ca5789d03f83f8ee194858ef174429652ea5749293530433c8d9631822cc7186b0ba2484b88528e27c174152160e43d88305a10c3589113a59449aaa06246c5545d0921ac3f89d182348174950af1a451449541194468851061264883593e6583cc6b1de96ac24c921)))))
(br 82
(k 9 44 0x58425a3282ec5d24a5747d102144488410e408f1e63e8916343f85fa7e22c38d0f2063ac17ab09de4c41f4d31ae2bc638928f35e42fc67a3613b0ae3e9032362045e8af28a194418912ca17e8b9760fa42c42d171c6204468c72428382fc878cf0fe2bc22d6523c638d72662ec2908b2dc4d0458211341c92625a24634c5550b2ba21e3cce32f25a47d28a312908b711640c4984595e0771748b85045d624b29792d240c4995d28a2bc5b8799432f21b9212ec4d445b3a052a68a583bc4794713e9688790a3e95d12d484a28b70bb22c22caf4942fc6389533a2148997923628ca692244833cd7136564a591328e4cc4bca31c615e6989511e1ec19e5d8250fe4ec428979c62541dc4093b10a194d713e1ecb711b1f42c21f490931134bd10742c33cb33ec0a2af246c4d072a09a134a2829696926a31a0ba45a421455649093524a12d135411044a84584590f23c558f315e45c494bb14159419e4596e0f322d4526a116ce8912251f0e323e2365d8cf27419e4586989295d3ed8d18d094189330069f647d9d0fa274b28a0a5a7649a99917956467591125084124350912f2a689297e12d175172c433c858e325a274498c7146254d493215ed49230420e4189d127647cbca4a6b4269bd20e25c8d829322296be8c4b0a684ea9c53321f4da95933a5b4b4819e9290a5949f92326655c31ca30d746c31c8d176a0995085274ae9a50134bf20624cc484903a1ecc88bd0522ec58842a28a295d554564c88631621ec209c528a1449095d112a6828c2cc6b31c5d8290f6488908831c64dc3987997e31c16cd307990a5784493a53423cbd0f62ec5996e25457481161264ed)
(br 74
(br 118
(k 7 26 0x7b04cc931564acc70674d42acbf122554588a141c8e86390323a4bc5084328c6991b1660588ba574bf1464ccbe91b11643c818a112679a3a20c6399931224c4791f15e22c5f85b26e044149792b21fc068410b20fe6a4bc8592822842365051d1ec478ba224b709d9035842068ea8e46c679793126342c95d2b24c851cb70b73cc9b9630d62bc4990f0f620e6392b1224744c9a521416e798d725643c8e91b28269521)
(k 9 28 0x5b82e99e42c8b06731cae81b8b745c1a65b9f64486911a29c598cb07721e20cac9490f61cc578cb2420a4559ad0840883502529c8d867116b090f1060f4c88a123a4c41484107b16448865033cfb2dc2bccb21622e6389894e19e4585b8f62fc8518f0b408845cb72240d44991ab281267d91f01b9268b9120c42c82114114429238c5d0e6164108521f6088b09492742350b08916e4583294e04a989821822bc32cc71662fc2bc6599e156979590fb19e2ad2308f9265380baa08578ae4ec1751d25e5748902f8a221e608af5941087b2dc0941091abc87d09aa9211207aa08a38e31d614c659412661b451cfb0692444cccf0c143d491741f621e799452d635c8b86bb121f4525331749182e92305d24643ce314956cc485257533cb28a0a3eb9860aba0c15248e90b2420a4be8cf1236248996b2ca5751b0919820888b8919e620c32cd72160ba5591d28a292908338cb33cb28188d2a380618205d0a730451246034ae87d1412ba0f63e8af0d22ac6986b99e188ca92232a8789a88db2a5759d112a491d0a0a92908658220ce38c9a82f0e643c1743d1a6474678879ae2442909c22e6087d9ae34cac9211661b4778a724c998cb2d65747d8af08797e8b81385e2ac59a920d42fc890bf5046982ea560c12fc8311748c77851c8fa920dc919451126b8a38659ae43ccf07f1964991d1043cc6347d8cf2ca19e6b9452663bcae8779264acaa8826044888f05d0859117521e304b295d2b2644538210c11b43496e05d24634c67a5e32c14e575490cf3ed7523a25e43d210cf22c2fc47d412264bc8e8baa4243cbe887ab2798ba8cf196274ae96523a8d835cc124c1743ccba9f61ec4596e12236af2588514798ce1366b86305e6f43d8352ca0ba1e9751061f48d8148a08bad488d34a57446c6d042764c89350221a499))
(br 50
(br 178
(k 9 36 0x3cc6b90b18e33c51ce323634c6589b09a09f1e6538cf2362742ea49d471e67d87583da6a8b89a8d4a8e0d4a28a4b32a084496e0a624aba89794e694d894523abc87353564446d812c44d4625475a434c9a86d4c42442744886d25a58ab207a5d4390b15342dca38532364284d90b1122443389713e33c6595917a40813c5b91e46c7987b0721626b8cb13a899a928e4cc8d8d721e5348e89105a0f4a298925a6940a9990da2341c8831360da1e640d455e43496242c408c70b25a4b0932216458a485b8f323a24e4e91b1621ed4b09f59c3ecbb2b217613340ccb09f38c2ecb71ae34c24a8784fa6a7991b4bc2e6258a09c6614a99270ee5a4aca3e0e302951c38d6b12c9a81516e584c885911d05b584a08ac9c61c89b26429634cb71352f4589590b731c8d89945c31c31ca742c46c478a71250944d88511a59c2355929a2648584d33c08914cb71620a6638589325645e84c9368982688993a4589282598226426d1316e19e3484cab2244811ac08529c391021064b84b8f646c1a47f2261c64784d0a709f12e43c8d9c61ed170f321e4d89697613f2361290b10235c5d99e04d4946d02592e3cc479592c21cc5e94122e148858352443cc5253505351cac91716e588488af28245c9991b10a2048992d24a4744d8d719e6248585050b584b4814b524c8d69162ea24a2145b25a2c48d8af224bf0698bd1ac214c715e2c431d4d05899634cb488f26231cd717633c930b719609a458bb0fb3043048d18e33c196564a791f2162f4718c716e3ba5e09222cbf13612c22c930930a441)
(br 78
(k 6 23 0x659331f641c5785322e48c498b7282644b11121ea6a26a289130722b2584b48cf0c6044c88690725e48994d264c280531a4843048d)
(k 9 33 0x9792502e91ac49ad18252cc6af21a45b8490520bf8472624cc8b8a7322c6967514d688516e52c6c5692045e45e52161424c40a2605d5e4189ad392664b49a93220f43484901a4b48982968416e1a116e428bb35a4c43e8ba44c264a0a4a27d7925a52439023abc9492d2614811344288d05411a33c32c8b0f65d4264679171161f4851749892d2da34c899ad30aac833d2509a2ec31a4cc8e8a7134ba9022f21289293e38cbf0488ba6243b88312e38ca08572ea5841289f0f624c5388d06a2642d0292f438c2dd2f2ce1c62bc99099564129750fa27e5d871b0a24c0e492a26a68474818d644c908bf65409926222ca687d24a8e81cb2205b8d64951d29212c3eb5a1b4c49590a228aca9235e41289105a13c3482591a2f41126a1ae0b723a67a4229c468c121624a5d935029c81304494cf0d32dc2ec579ae16e474478d713629c850358b64fa5e24a8981c88e8f60a65b88d14e0a64998e292584a394113e29cca84fa6a5e4458a2a160c12042882d16e3d8af2fc890931041491743492d04aa48fa1b4469b1494498cab3a00ac882d17a6849a82e89326a48860979312b68a086a1821e89289203eb12312c6a925b4ce8911262dd170a09355245e8c13426c44983d2da7d8a2a9a0bacc89293209964443d7928e1f4a6ab216331ad29271a66f43699d1c6c493513ea489316e6b4d0995097b1abc8f307a264b695917a42c60b52125514c699161428e1476a5251d619e7d8915241f4928fb236c084f9474dc5b8b31636442b2a29e6292858a3af25345e4991aeba87d8d71a60a66587b31e28e3e84496e0bad681286d16e1a90b2666849189317a5b41e95929a9084d41a8a3996a49231262dc4784693533c6b83198d304234ef0c10a42b2a2af20b4524bd135264a7033b3a2bca68d32361b4d29a13b25d4b6999474b1)))
(br 66
(br 118
(k 8 26 0x26c38d211690ab2644f8d725649cbf04f97e6989304da5e6785f8b719e4589113a18e24c2dd1d0c758c4688e95624a95895a42256484cf0ab23a6985b9635644ec7d9ae17e2ac909e620e5944ad616945083ecd31c61a64d90b2563cd2f117126488d60410ba0f63046b2dc468930fa2842dc8f0b727c8b8bf0bf55c1ad8920649c5cd750b75646145fa428997e2ac4f89d14218c4789289f1f427c6907d29c908910bf2bc2dc4b0e310663860a061567d8558af1f66b8585752b24c85591a11648c7d90315e41ccf0c716e97a8e1a624e3594713231ca314d1820899aea085e4d725ea69251823ac484939061e601ab49a60f68389914238cb746c0d6a28b0b0a49c9193711325628da91611f42fda5097ac2ba8a38a38d626c51a920fa538a38af1462dd210592428d85b85924cbd14902ea922ac469372164acda9a53426b4be985134c689123a534908ba97a28481)
(k 9 27 0x67945112999451969292d38c5151f02d96e6789795e112c08a2a162aa474be872c686391316eda9370ccac2a6852c978ba614d48a331a216aaad220458438c9696e2bc898932165a5310ba98913e42c5396b4bc1ae44a9655440945196a482dc9284998e29c1c8679f64480f8fa1128e8cb48428e1164487f36a0e4ba98505e484ab08b2dc3489f1c629c4097e1560ba5bab214d242072b491b1820978bab492338aa29a925a4485bab21a4409316844c88d09b0cf2ac494e31f617e538d315e484088678f609e33c9f0bf05427d7d06a3042428e88f2dc4088e9260fe28a558d71a633c0a8830cb5f47d88f1260b2578559821324745f88f06e5b82c94e2046b0671492b25785398e14e858979a620422c53925304898639460ba292564812fc32c638bf0af475550259165b8928fa26833d2528a5548e8151e646c3ecc115544c4f8511332dc33c8b05129c0cf504aa96e518d087b16e5f91201ad7520e638af2aa1c88d0a2266268638cf494408d70e313e608899260cf164b70c728c2248b535790ab08f226608d70ef4cc5b8a723e33c9d17a15629c858478859f60d651ca71ae182134810a75ac31c6588208129c6396b45c1aca388f11a2045399e1a613e7196e97851c35a5e29c8914717504d2049109f5645b849c8f93e1287f0e323c072718d71a646c3189b96e8b854d0b26c2dd4111b16e678539125f85785396e4e8a690b23e38c930858d647c718cf147224509161592fc4949693f14c6991b1161165b89d0b71167da260a721e408bd04e17c1b88b0bd12c134b704d3ec29c8912d31ca30491362bc2583110231c608d712633242c5935233c5186926565))
(br 78
(k 5 14 0x13e104ba9962ec8d9b1182134b10725044c8b70da132b0851)
(br 170
(k 6 30 0x56407412a1e659bd31a644ae94123c3d8fa27c094970b120c2885d8b222c2ea2e92213e4493504b9125b8a103d8d232c489795840fa1294d26a134a087a1da4ca4a2ba4090b1265945e92d)
(br 94
(k 4 8 0xb113e25c2e8e316e1442c8835d4ed)
(k 9 34 0x6d09f1322fca591f25e3e9910820b62ec5b9067692d1962bc3b89104f907524c89b129a0543b8392821744b94509f1b44c8492c459459091134288418991221b4ac9024c45e417d1dc4d94131241c608cf0910962984d23e6742e96224214a9258447c5f4293b44c81f5a90e35f4ab96252c979210f61967983e93e2441c97952438d951322042c8115d4675b505e4cb5242883132a584c481a0a208f962c480a2dc51c91163264408268b25d4608391496554504d28238cba9954c407d27c598c714e33c4b92f09aa48510b2264409312c2175351611da2c54d0531625d426c288813b44caca09a2ca3b43966428a2687a19e6440421976a448d0f5f4979170ef245492c40d719e43cb1102a4a9a6642c43687207225ea3aca2f2da8b704cd911345f81133248d311325855d01fc8d174af25a1ae0678d726cb148c2c54d23e31c5f855aca3b40d2504b123e45cb28369da4786b8c117e45c6791d1d63b41b47f18e1a54709129c5242446d28c3b4524b14d432c3d8390693b4970ed07b33ca107b19e2c45187f0525b833c7d02584117ea485f8cf1b49083916e144b12245786581c85f8d72c47d07a6341f4a30912bc23cd307d26c14c970b151426c6d14207234c890699767d88f98e0da1624bc7d2c221e28c699124acba91d262678604525892c51708f0692c4188c711d33c4d87f15e244ed0af18e34c8b86d14d3b4598349ae28c658799424c4b71743b4798ab2ea1b420879a3e282da8e30d228431d6522e1da67823cbb22435c658a72ca1ae2591d24629269917053504769621763cc878a7162142678cb1ec0cf2ea474698a71dcb10a13b4989412ca5785588794647ca28d722e1563591317d36258898aea6091a0860678fa2187f51c59421a6a23e7689f88f11a3483d1071ec25cd31471de43c7d9461a60da768a3162234f313f1123b4b70771762c42c8890ed584148972620f4539822bc9f09525)))))))))
(br 76
(br 188
(br 102
(k 9 36 0x14e8883d0da58c444f328212c6d97130a24c28a1e8a288a3090f122204505c502a12aca82d2fa2e243c8891b15e24c8eaca0e61496114514e27c579512242555d0a8a3a0b41843d5540a3474a290a4446084296e2bcca8291741b441ab2097ab2544b88911362fcd697d09faa28e91323613ea088e95e0594745790718216ca0aaa4287215530aa88391f408fa22a382bd7535a9f98d29610b4753b1371ecbeaa258448857a826545652f266266b28b29c615e0625f81c90a36c2fc2c9c675483aaa10a5049798e2823e84f85ba3a538aa9b10595d48395930cae8ea14e27c0c438c518b22acd587332266c2e85b5449796126eba98938a17ed29b105b8ea30c5589b26e584d29d62a2be99d4743687d2da50444595075a3e1b4879c53625b4be99525eac8452ba08a5441885d5143512723e4fc3a94111f24e978b2a3616e458a095e5285043088b052045451710ef23644c7d8eb4749b8c19e60ba16842b3a23ac488fa822820a8a554414e2bc850612955509107d1155d0cf58423e428bf15e1ec0e4e307a1f44f8a722447430c8321e29c310590dab2a4a1271e644cd69611c64cd5120e694449c525e654b287994a4e82a219e228ba3043fa4a43cae83e8da22caa89f13a0f44888f8ea1841d4af1416145155903a22447d75145754818a0aca24cb1)
(br 96
(k 9 30 0x719412163b4c291f17e2bd4110689a9a5f4505370a688338d2713326c8d89db4a07251d6513e2a27683b57523ec282ba161124e829aba8b247c3cc5d2ac5347191f2eac88d694e4283396207210aa690210a1a849a4610a468a694116628c588fa1411746f59521e0b44697d03146cb0965246694939752542c427d651b4ae838d0f12a2c4a890b23e23ea081c8bf25e63825442a3e714b094d1614bd3f10721e2fd3708fa0e2fcb59611f653429d0f2162de2c4cb4cc4dc1951f3ac194a69c50b29382fc950b20e42d8621e60d49190f21623c3d88d102156428a711447c43c8f91e5a4799333864fcb59611615d56517f0963ecb481d20e544108810723b4b28838b2584a6926a28b585782c8813cc918228af43c952ba5845b55110606abe99505a3b44482cdad15e29cca923141214768ca10a498aa93a0544687d13328a4fcb08c494543c8590718e3bc5452726e23e44d2f0e319613336cbb92f20e798c70b23bc0d4599062769b897a4e28d551745457545454426688b5a09f6b4ca8af2fa1fca8ac228ea694105387f21e554164ed2e25049d90ab2853571296505452ba2341da4f8da06229c3d83915e194aa9651712ca5759d28258807a329512fa23e6db5a5d41688111a10a3e9121ad0ca4f90f45525)
(k 9 32 0x13318e05faca8f8db2ceb18cf116a29252a2564a691b16e4442fc47caf0fa3bca388101212c678d713620c3ac0e8ce46c44833d252b2444a68ab28a03a5b8a281d31c488ba16e4590a18e444b3032922594458cf08a2dc1906d83b0ae47c3b8af25e23c4d85b1562cc5d07222c048d716e31c1a8ed0c411f2fccca4a3b4538b722233ca6891102185ad0bf18e2dda514524a33c6b91b1121f55d01b4b7097923454a591b24e4cc499b60e68995d15954416e8789125e5554d0b88cac881dd1528c2b2b29510c25588a8fa6589791f0ea3cc1d55527e44d7503aaea13ea68912664bd1106306e418890368ac9b63bd151020c4a892328e5d4499030b75341ad11089214114ab0aca2a3e88319e618444c32ba48ce494f28e6445955914b4fc6794e196554554c32cc36ca514d1712aac89750da1d4d727423ea29112548e836c91a8a234de9510e64751f5042e87f3626942a230c97494274b715128c5448b0bf034578504651220544e9ae0d721e61a9a28ac68a287a5743e8778150fa46c618ed26e53575075475055550c695e4a86591324a35c450275651c55148ea82678624a68eb1262dc8d89d0bd93a2345f88b2c63cc7695d23ed88890ea1b44cc87a4ab28a2a3a664de98d087a8a3ac2e87d1262bc8d89d0c6d2892b2a6144a892aa216324a46d652766b4479032fa48c498af31a254dea8224ab59555c411f244939070e624c468cb246174758b72a233c0a87f1162554556429c57830c67aba53cc684712a2ea1e99530a3a9072da35cb283aa8215e5f80d0cf0ea2546d18d564a6945012d451860348e83b0a60440a86d16620caa8ba11b36c1d96f1663ac29cc30d433c7313b2dc494af0db2341d4d71264b89d0c4b1)))
(br 180
(br 80
(k 8 25 0x135266ba9111b61b635aa26195d12f514a711612f1b625cc32ba514539c62342e85192647c0f4428811165343e9453b425e5cc5788d28a32cc313e8a8578852540fe1a4af2ac454b303d20649c95857a7e654c28a326a15e1b62dc9791d65c858ea1a4598a89351144bc19ca310a8a8598518ce1fc1a4b713e22d6b2ba25ea288f33c22a33ca32564fc28ccb1b44cc6d90b116254558ef23e3ad1309a9862bc18d0f65788a224393342dc114a695e528a388a95e61c818ab1d636c99836ac60e4ae88aa8a0866584aa7e07a8890b0394740c315642ca30f46d86311e2942486d28a4fcae9121668983f81e8428ce24c418430d24d48953428c8b089334c7)
(br 176
(k 8 38 0x51a1e41cce957312654a991b1354444d4ab11e3bca78a506da4e4acba96711e678f30c345c5454b2749f81a5352962948aa8202bd3532c1ac454889b6234448ab0da3bcc310a67433d5714a4e94f4bc1969a89319e294ce8852aa444a59ae1968984f15104e8691fc4588912613d352825b8bf0851744a8c72060444c316e504a18f32ae3bc5795530a20c488892742e85bcaf0f3224a18ea21e4988b11133d350f3294ce98d2260da24e9aaa22ea5550b141214cd09a8cb1266d8ab2662cc2785d14652c8993f2064444a88518e2fced2ba0ca21e6583296e31c679030ba57444a9a206a282bd5116e43c6792f31a4cd1d1550b1aaaa8865166694ae90b085534a094506532c5549d0cb14e54cd898932a1745b9a530a51c8b9413422bc8190b28a4743288a2aa505a9141634c1)
(k 9 31 0xcd16c9f9550d25d438c8fac64746ad3719e19a8586694e0c4ae9072362820529b63ec7191d2bc38c7d92b12647d3f1060ea36c8180d1862142bce33ccae85191626e83838ca087198617e8f93319e3a85ddd941c47c6d0fa2145b05fa828599a0ba16e6699d0d22341e93520ea283cc578a51372dcaa85baa242c1a54513541ccd10223e368850ba4a8c68ca46c891da0719964acb9a6a0a712723e65889032d59594758c314a53c678d7505a92dc088528890ea578852740e4528aa8a51461748e8932dd4d013e3cc456a43186d0ba184769b100a2440a8a50225353523a5140f4852ac3b49990b36a684a884f17e44c2e86d31a5748e8952aa59847d3323e674468630726b48ea8210a3497d2da694a688f22649c1da49c855d49583289fa3ea2866b0a282ae87d0b894512ae689d23a054b69b54d41a42eaaa28a24912114c102fc3d14a07a44c7996e668910d236c189a501a1943695518288829cb72563cc578b318631c5f89519a5744bd4506188d98933e33cba9a532c9d14626c8391317e614818cd12a514acbb228a85852b3a2ea6751709584f9b64e8af236254334a510a5d4c296522626a9f9631e616b2755521620e768d72ba5651131a2a24cc229451de4d488a3a15128a2cc1e90b11a2743512a1f42dc5793f14e13c5f9510d644c4a945194c16442aa12f30c329432ba5043ccb736c6a53516528c5585233c1b432c879b628c4988113e214778cf5ac31830c798ab13e2cda91264ac77a2604515)))
(br 196
(br 176
(k 9 25 0x5451521696865a82534418678ef16e29cab0a715633cc29950223e80496608a20ca50a53221f4769ae4e83a89e31c8982d06789f88a6b47190b1d4048290fa2ca6395914a50828ca118e4a8369822824b49d90319638c9295528e4740a8d719e1d44981e9422145d03f9410d61dc9691d10a2e8930f629c3e9252ca1d46786d2fc25a8587d14a504918950da174274cf34a214504e328a494cd1652aa2fc6089f15e2dc2bc608ab16e2fc468950b66941496538cca9850a14947682dc852940a47d14e2aa3b4ca88d25a594a28294544e91217e08a6791d05a42c42ca090a35a608428ba2cc4b4a11da2aaa68b382ea82594969130ea2dc2546b2ba51467a2a142928d214e12a8a92d18e6b42bc5d0ea24c4bced29a5643048594d36c5150f0b744c23ccf1450c7454b309599e528454db22631c428931da3691d24a3285290b1ae33c23a3cc8799a10a679131ae4495d04494a5f8b298e25e4fced1661c633c898bf1ae2287686a194544c12820ca8a85445b8c72948e9152ba3a81d50b28a206418eb15e35c658f31662dc609154b449)
(br 68
(k 9 30 0x2fc594c111f4b43055520e25a22a619231f653cf330a1826b9a513b5d44ec951152144ec838f35141d4cd0af19a2fd250f32942c449d2d2dc5149d94333c454798db19e5d419e96aca294a2a1623e33c898ab0cf28c5b87d0c2124928654742bcef1f641c479451d61fc458579c640c4f98647c0ca588a32aa6d8a287f25e4acaa9250d227c5786123a5f855d1523a85896b5a12d2c4d708d14663835cb10c242c8a92a2ac428638859465282c44914a5b85299e18f2bc51860a162166191718e2dc5899aa083043d5341466790b02a47c9f88d28a334368a52260da5894204955115e1e9651d4348c10ca5040f54508111314158c3e90f2564ec3d11a5b4b295d28a8a8408192542dc595131b457496951182024a282d8ba6944aaaa1820eab58594c10f4175550c1254254d703d2dc504cf24a5880434bc3d16e33c750969550f44194f2da4ec3e91351c615231e643c9294510a668ba885963214928b10da51458cc111a0b4494650742544545d1da4742c4678950ca5049287f28a31c3d02c4750f5550da1487190f19e594928ed162514aea9a0a28ca588a724a1f4468770fe2ac508a302a012428cd16e31c3a8c60b122a1dc678c7142574aa94124a174a68523348f02b8ba528528af18571052a9a4b4428a32a218c408610da3349d)
(k 9 33 0x25c2494d28a1620b11b442ccf29a1f48e8a725c29c51d2504f04ac7523a1e88a6784916641ca68e328c0daa88b725e2ccb894d0540f63a82103223c9f95901a1a4719a51665344695e25e1b4ed2841462bca1254514350832742ca0c8ca454a08544ce9410a4ba88109e6442e86790b2564fc8f8274b9ab24ac4bcc32366b4a793f2823ac2e88b0a52d2262542ea55467aa28e84911527e44c8e96604ea825944b84f13e2cc458525d445495165084504cf3221b4b124ad483a8c2067a5a494a6a760444edad05b5d428cef0ed5648faa2186368518ba1867594514525c2bc228974bc9f84b4c3204a12262ac3e8690ca0d45446112a454a090a051b224e94135c151594490eb644a297e10a05199ec8a5a514a69410772825b8950af284a50690aa95d1a4a8a822044686d032b529694f1da50c0a88528a5348e98209794251c308ea5347694508587a1148393b28643c4a9450caac91528222a4b48192720e53c9f9433424744294d28a594c131c051d591d48d8249e613a2296d282968b2a3a2c5a910643c0c81532221e368692e249449c9510a184cd)))
(br 172
(br 44
(k 8 32 0x9f93731a51c858228b714e3b29a88b1dea888799e26a518c711125e2dc6a54f2e616e4accf1e69685387f1e64444787b13e43c6a58d12a57830d750c74b48988d20e2541e8ab0c708530c63ceb25a18e27ccb11a42c30c5d08d124368f312e44c146658c31d61b4799568a81472152d0da3cc838ea9b833c658ea31cb70ea678831e641c8f8e325644c2d80501a0a4aa85d08a42c4681507a2ac658c312a88876a8a5342bc18c6790b2d64fcaa835986454850c70f48987215e4582d89f91125ab299a50812f1d4088c74b50b20e2bc4d4ef21e0f3544879172aa4bc7f0b2a6a7198d28a5f865)
(br 80
(k 8 26 0x18e30c838e313e1fc4b830c40ccf03931d2d20e1fc7190a0c359441a8a25e878638af0da1fc4bccf2dc9585454509b4b49599601c875544856146693e23c538ef1c650c2e8b71465447997515e6144687d19e58832c853b45980f43aaa24a845c8f95b2063ec25e1e9c65441b451a0e3cc1b4cb1d4a284906d8ea54438cc311438ca89651e61623689319e204cd1660af32ced4d4077a5a53831d0b30c588971d4a19071472dc3cceb09225a1c91121e1fc598cd12a19a7184ba8a3b55502e86b12a2d8ab25610f63c839460ceb185196212b63ceb09aac61dec78a18c713e6188d0c7186658192bc3bcb30cb1de33c4fcc742c3ac9fa8a0ea18e858eb0af32d2d0a716212a578b33cd15058a8a3b54d0aaa5a42c5595d2862043e84521e20c799111661daa294d07b544a5)
(k 9 31 0x15d5049a9bd091151455756a45d5d919d1b42e88d0e31752264bc5ad1f11327ea09960f45acabb2226a47dd911a2049d14122aaa87d03b94e47c7788f962969b14d48a8b10ee23c4d88307a1242786583a7646646517e2343e85d41c4a82d87726a3b4a51b125e6341b64fa5a1f44a81a8da7642e92b12d644ba99e0fa1b41511f50c30ce291f30e5cc7d95d2aa3b467a8a3625d432206a858a71365c4752d6968390da0745d49a8fa6346c4ba96254411f275a92a25048780536a38cc286d6744d49528641c0a836a8a668454bf19e26a65858a0e28c579bd25a3346b49aaa20ea4b4409bd4bcc68aeb3a1e64d43cd155d431a8a92d1664d55508a95e334950958ea51caa861a2a22c598af12419a8f90b1c61146789516625a4094a2821249a95519c1628a99d2ca2950f0af2fa654aa98d1155d4528398ce33c55d2d1741868a94f33a0f43392b17e2ccb28951b431066a8a4284e95114aa6832da919e6143685d23e2acec86a595294718851665344e95518614a76a2212620e13e519962bc8188a8cb2063cc5594f21e6d8518b733c30c1899d3bc2aa32d1551c32c759031063bc3ba2614e1e69687d2941b61869a8878d628c0d4cf10a3a87d0852ac4684917e174e312a12d5d44d44294119e4aca78a5274c689728e28ea190716e43ccd0a50452751113515e76876a8a13530c2485d1de2dc67a9a11532c7185199e3b44685d28a2545f966b085545289b2560743295b0cd4d48388519e38ca19112ca58475165504a69451da454c7)))
(br 176
(k 9 34 0xcb29c8b8ef0e61dc878726d87695e454114310351b412ccf0319b6558a50390db32cb30229960e82283295e26a558114c315e6d83296e0ca678b322a348618a72062bcca9172aa43c3d00919e01d1d41922a5181fcc329e574aa8b316e0ea1c98d11a2147583ccdb1957506916e4486d8328d61dc4788a9662ac52a264e88589e10a6385b8af17430c998ae98d38c28c930d207a4481893f0fa1a40c88f0b75accf0b71b433c579da14685836c852ac5983bcaf08528d1507198622a519d60452dc8b8ab1de2cd130718cf174659161c60ea28d8f0ab44c63cdb1164b49988aa1625a22a9291126a1a40c95d2ead284d4af58c44cb302e912a698e15e1c64b4c72ba064a528443c32c5791b24a1b4969132961331864ea5e1b667b2251c4583694614a44896aea10a2784298e174d70658c70cb0ba8ea174c71da9a8398da22ca10af2145990b2ba194348891ae444a092a4741a41a42d893174a692511a1f40ba3499622e5985783a0cb4d49d02d8b32559d0891b411242aca0ee1a82244a88d454a681d24a114b289d1da0c85793329a2cc8989d19624c390af12a12a358cb2263283583292a3b42547d16626a4e99d12628ca70b3126858c7844a9a1f4328952165744e8b3226089254a340cc103f8e31865945387b1da5787d2ba182498658da1d42ca6089314614a929a51964292d12d33c45496a1612a888579662ca1dc692fc1b41c8af1da2cc928c70392fc428e305a17491)
(br 136
(k 7 28 0xda27565044978d725613cc2b223b40f450a4a286c685d05790aa891d1225945091d0ed31c678d7214c280d0fa0c44888d0da1749a8c8aea041d4b595910d41823b5910ba978b213a5184d5912fc29c6102e9826449a89d6a427e18cb585d17e9a9511d432292aba050ae242d652a22fd2d12a0c24d4a794729a244ae89d2a26a4a5)
(br 184
(k 9 32 0xb584e95b50c2755534a9a9132c64dca794710a454ae951282494d482e8951551148e93514622a1dc3d1154dcd290b2ea1b4214ed0955748189ab2263428c3b9752ba5449b9352861b447aca08f5041cb2a1da7d9822942564e8b711e2cc639252363043b9512ea574528af1360227796f26e51ca7a9a116274578a310a57c778a522a33c9b9412a251c63925352968368c3032a2a455552166943291b07f5449297d1da534850851f44946d2ca12640c630aa8ba0c85ac65654518518af2547d88d08a86e28c2d06944c12f1943923cc10af07a184358152741861e8ea1ae2752d0b10da21492896ad66781c8650d731c3d81512a1841694a4486786312f0c61751d43fa6a52c33d2d0ed534af12a25e1fc18d0f1163ac2bc9b23e65895a9e1b625433c9791f32c4fad62c60c62246195e0c81e9660ee32e618850b153c3487d166064970970cb5ac4a94b29e1dc3f8ab25a33c6d0c306d5dc5accf25a5b82cd6d08514661aaa22a254678af23c186518b744c594a5096a5e5543bd251963ac50d6d02ea6ab180f48953450c4552f25428c8b0b31c642d1331ca1)
(k 9 30 0x4481151a4b125e186ce9b52242255512a2956529a1162555d0a55f492844bb261459830ccf1625f4b28ed135674a091d29a1352aa5943299d0c64fc3d0c25344295e1427588a8b727443cf308da6a8185194b32216460d550cf216b3a0e27e42d1f0a1254504a505295e274d703d14d0c4b30a507a2142c97ea88594428b122a1b64b8191d61dc598928da2cad488b0c20d432aa22564e83ccc89415448589d0ee2cca6aaa0a12bc9517e4bc8e996244214c700eeb29122ca718c6a164dc5902231a7d87d2fe234169350896544545d02d0950ba2c90311a2cc1aafa0d2194b114711412ab28b11b453c5f489764195851552740fa4aaba10aa685951b24a0f32fc8983992a48c858b334a8e8aa8fa5744e824e5b8d72144e87d15ea681e9252362cc8197d2ee48ca390b2826d4d281530a195d906316525451a6a26a2145d032885224be89d0fe1f41fc5d4540f424d2531a4281537a6d442d930a35ac2587d2fe5545956d2ba674c885d24669479985165a911a0b287a4495d00a2343e9a90b41b42161da42b224544a8b20ae518b11411744d4eb13a2343e86a00e4854742e8f30ee054c29a51b6454d094d0b2b52a09231462c95d26a1b45889d114194de89d22a0caa260975))))))))
(br 68
(br 188
(br 96
(k 9 31 0xab93b4546290b32a5b4329232ea1761dc53430cb7214538bf09f3b45545d12340c3ecaf0855d46687209790a8a8a71da1b455d233aa134ba92524ea28950135614942a89528a1684ec4d1152bcea8530fa1b46289523412c328a6aca588a29152aa4084546685d5c4aa89d8651344a8b28cd12a0fa9d8b22bc214368c311a134594cd1469288a85a0ee2bc2e96212a4548117140c1505522aae828d4d67425eb081dc578a3494628ed1e63ac8785d12a4553b46c46c4ed2727e1f6ab98514e15e9b8952aa246a28a2a6615e92862a06a88a893323642c4a907053a46a292609da4a174a28ed16551c9199d02d5442ec8d5c46550b27e2e24587d24e8f82aa1c90a2043b8a69133cc6290b2ba5444689312a6348d91f5a430a2a86d20617623e578a316e55446cbf17448d4d1ad3b4b286693e14d2dd130fa0499ae4fc9b849a061fc8f83f95e2e96513a27c1505b8ab1745fa5e3e89320642c8f8531f66747685182a534c284f11623cde83d2ca334a289b0da2742a85590a2684fa4a2761265b91f115274594850251ad25e4f9560932ac5d0b71264d85da0618a454af16328e4dc4e92f2aa1e65b9da0ba5f8722365444958d37a4bca28772aa0ca2687d2c4332b89bd28a3144a8a29f647c298930fa1b48d5040760ce9190766c46cbf1233ac48d450951e61ecc78db31a48c205450ba3b455a3e0ed47d6f06515e9384083d0c63b8c683d05a5345d8594944e85888113406c4e91f0a63b4ca8c537a1b427d452346342c8fa17d14e22c950faaa84684e9b605a578a709f2fca285392a1026684a8ba2a88f8fb2a61e64a8d721641c41d412ca0aa8d88d29a4982bc5921549)
(br 146
(k 9 30 0x2ca0b61dc429652ba176669571272aa5f87d0ee5595d0e612cb28cd0fe26c9f88f11634c9390719e19c2b8851843cc8f85d10a23c2b86724e41c698ab11648810616cbb36c6996119e244669652ba604a708b25e27c778798852aa6d8a331a03412ccd0ab1b62e83aaca0b73b47b0cf296a695e52853986176a4845a3a1862760971dc34c2d89a47c36caf13e128911650640dc5394a6684891619c0ba3b8da0ee2ec5b8af2ea194750770ca1b45297e588a381fc9f08990a489810551d45193b1b75945c59d2ba13e668bb29451d4923a43cc70a28c231cba853146454128c32921643a91d2343bc8393f0bf08120e6195719e3b8518cd2144d84f9560ef25c7d8a304648c7996e17e2948398e0a69c648c3bca3214588a50853cd6b1471563cc518a5122758618b197f27c7589d9e6c080f65289f0eb2dc6188d1dcbb1410f633c5d8a3a0e3ec4fcf32ea5c4605611773b41549f0e629287830aca23419c3a98119a2c8c70bb48c1622fd4154419d4d2bc28e428f325e234879332425749395144cc5)
(k 9 33 0xbb294274c519e554ba8b715e03a01dcaf30c5589793e13e79861ad613e4798a36c33c30cb72743900e4c546c4ed270aa694c2915246544aa84d1b64857d19c4f8bf30223c7980923612c4846d02a44c498630c336c4884d3b43e82591613a2dc49822175314a30c22545f44e9210ea34c6683189f17e19c3b82ca46618db12a13a2ca30c669451a67d96e1f42748b0db29a6342c8930ea13c4894517e7685b8ed31c511071493b4a7036ced2a642c0496524ec292f04a4cc2a95529a12141ca681d09a46c8b0c729c14e9099a1f43cc9797e27ed28638638d31e61545126624276a8a242594a68e314e1ae6784b34a3cc04a5594d02a22d4518433434d45544a5095474851551753142d1752044684896209da825285fa0e24e43ccd0b148414a909a52bc3351d0cd5241d57505299e38c3685108b334ab93317e30c769752dc1d4654a546c5148d22a33a01925e2fd9d10a44c5bd210fb4dd411455d48785b9472c2a88a397d08348cb890f52421423cbb42c484878b615e28c9b8b12ea06e2c88d28a26c5288b3cc19c908879da5c4999612a2818d0b620a21ec44c979495c4528b1176a698a09098a454b70f6474819452aa2c27981e9a633a5289112f31c3cc5b2540ce41c79951302528b70a52c42985b92a1411855708f1f46551b0cd5d47691547c28246ca5186282628779f6242878a0a26584a68618bb12a244698a523e33c6394548c42c184bf18e30c4a87d962554a69134cc20e61a2a12a8e81e6a091528a544b08ed314b724c5d)))
(br 196
(br 96
(k 9 37 0x208a8896b36c692d0ae55c5d86d2e25443d8b116e2046d92f0a46536213b1954d02a31a76aca10ab497d35a234da91d0ba1541554108d10a23a6d9630c342c2fcbb05d26c3282d8692c4538428b10653b4408fb0ee1b48eb1a10a26c5389785248c1692d27e49ccd5143e83cc49c27d2f2765446690a28c6b883524b896923a12f47c9192730a4fd4522628ad88d6a5aba95d08f9672b61557124e44c8d92330a5b4b095d2d250447ca0b1a5343b51d6540694745532a5f4769610932562e9650854ec1555106d8ed31a5795d1362dc4ea824b4a28a3162aa84689196323e46c9382f08342c958f310b14cb106b9265182e8f61f64f8ce8aa2045b83297d23a5388513a4a85885d1452c26197d2ea5b4b28a305d02bc5d504c30ca5d44096505451551025c6530c408520ca545a505b14c17461a162a24e85791f3b402a30c3d8b71025c45d24e544d692d2ca5f55513b1de55cb887718e504768692da25a5591f13a1547d13b0588ee1866d9232ec5845312d34ca89070c34ac858c7071a2e8783b9e611a4f84a09d2dc1dcab214276a89552822c496aba15e21495171146254a288529d15)
(br 74
(k 5 14 0x6699a515410526545591516207a838a50c257433ced0a531c3cca7)
(br 88
(k 9 34 0x4b45b9411e63bcb890f28a41c5b92112647cab8251dc3484987a2bc53a2a1861d48d19e2c66682483d0341244d0fa694206248ca0eac289686da76b2851c838cd124ab8771ae0949785186e23c41ca71e62fc484b71215c47687d2942aa47ca191b0ba0544908f947125630af4b4d280d24648425c4fa8a0954900ee248ea50c068cf11a5194522e3b4478248c60f31d47b0650ec29c3d0f327c3e825024a5e528249de2864586d16c08b1a47504a1cc3f8ab14e0ce2dcd28ef14e1fc530ba1f43d83a97623c5188d06188b97636833a2a5441b690a3e4b429d230ef13e23c2f06d33c28cb71dc47ca510f1de4fc8b91f1a61fc538bf11e2d821e3694612e798ef28a29c3d88f16e554a10c31de33caf02da3e2bc968752e241c5b86904a3283cc0bd0f14e1289f20e1e6168190fa352ca8a0819294484528921b433c7790f14e49c4f9461463cc8308b25a514ae93f2a25b8578a4a1e5449390716e22c5388313e1f55506d10f1dc5385393e0ee5b8a51160a99a928928518ab83b94618c458ed1243f8eb01a5154912504930c3d91517e1fc2fc8b1a65b4a2a42146418aa80ea47a926049f95111a1ecaa8631422494522aa181dc9291f2d622c818ed1425148a89283828e518924f8a49032161dc8a92107a27c458a311a1f4f300f4a317571024a425b8255d40f54d)
(k 9 32 0x2ca42842a9a1da5b9852824b45d91d18e44c2e9450ea49421436caf14718620428c368ea2aca681522607528c478551560f44f86325622e3d88119a5d8778d30c336c838cd31c0ea6d9da92820c2599e05433c7523e41cca84fccf18e3343d0da154aa8619c604b33cab05b077a4ab18fb15545c094a495132a4743db4a63cbb07b0cf21e3b43da5ea28aaa162e83b48f90b0ce41c0a8bb1744099511a15e47c0a89f102234474bb494b294518e24851902338ea0241284f20e1341686315627c3d86911a23c9f833ca327e1ec47a5e1252501a0aa6686da8a42c4e86390a5382ec9d95751cad95d2aa594a8833a2649c498899c610a5188125a45c3a83a9da47c1d4a7034c551da2e89207a0c8768da274b7284282578c323e714a49071a629c9695d18e2ec2e9a532a51492a422fc11b38c43ca38d713e479071071c621e8f87749438cf32fc1d66392723610a282928c23bc4f88f8ba2822d8f32ca236b0867aa22823cce304a0ee969a52bc7d87d86d8a331c8d8f322634c8b019ea091631c699570af23e4bced484aa95d0ed134509652c2544128e32dc04b03b2dc33ae227c2890a3cc3b4d712665410333c85504ea842b4a06434c878f320641c898e31562a95d04a0d75c4fb0faa680cf22c851da5b8650c24e82b81e64590a494a2a3e38cae84925e43c33c799f62fc3d99a25a5045055528a1cca689d1163ec66a161030ce3bc7d86631c2a8af1161dc3cc3e93e14222c1493b09a5b83b8d723419c9d09095b46c7196528a50c1dd250773cc638f607d6a4a688b1f68597619a25a47c81a5e5a4a8825125514558f316e2ba4bcb487b1da908494f32ec1de429210b641c3cc671261ecbf12d27423c5fa165394a2ca50515))))
(br 164
(br 96
(k 9 29 0x3499a08d43c6689a05a4f81220c08836caf17e2c4668d20ab1b58d0d291a4d41497624611a5954726a154234db05505476883104234490b29282a87a0594d481029cb11360f47688105b2ac2ca4a3cc6b8fa0aa0c843c4d89f15e0541e95d4954d0339622ece292d23e4bcd296332a4d47985729a3b44f893102aa86d94d0bf2ac4692f1745448f8a74dc2c4ca85d5141ec4f8bb09f077b4a14c33833b1e0440a81d0da0f4249621624682597613e29c7b0672045145d16c1625389a1e640c579361f631c5f8db186162918479c6162514ed0bf12736c618f623e1ecbb11f15e2e82fc9f0da334810b115e46ac613e2ca6a55309a2bc9185d8db3ec9388d0ba26c76a6e21e46c9189b18e50cb785524e4cc7683d5346508b8c30ca5049d92306551c4199a35c5586d1da1342088d1460aa6d93a023cbf594690ba1f4468329761341e89d1564ec9690314624d0b0204a724c518db0320ba5784fc578469b82e8ee1022d8ae91a06d22c6d8f30ca4cc7589f13f3ecae8459a622e6b84b94e5889d2542fc6982e8ed24c9789b0d614e618579b613431829d651c6514769562ca2fd370ab5344e89521421e588c70bf2ac4f84f9de18f24cd71170812547784b17e20c5587d93e0b135c8f89517e7984f8f31d64b48bb5a1ae4785899a1569787989f42c2c416cbf43da909f4dca68859171061ec4f8d71733cc978811f6b884781dd972c436881156c689d07d86e2ac3ec5d0ab22c4e8978d614cbb04b97e126578929763344a8b211648c9989f25a49c9292f16b3b44789d28cc5)
(br 74
(k 5 13 0x5f95e2145598a05895e629e627c6d8632aa236668a70af274698c7)
(br 98
(k 8 21 0x618e285890f1768d8ba106558ce9351da97846c8b186818428bb17e2c49781a20418628c468b113aa38ab5d43b49f08142c90883136618b12ea51c4f8ed10a58c5f8818a310a3b44852f38c4912f11e11e4991731c1563ac3bc7b0e32422ecc323c2fc3d90a10a2427193e31c4bc4d52723643ca3494494919431160ba5d8938f62ba90877a162044982c92711e4bd1b12f2ac58a9a11e43c498ef206274508b108789390f22c63a8e15e4f94611e558928f622e4190b33c27c8792f2e251c46c978852763b49192721e519f615e0ee48c28c7b22e2444d89d23e1a430c851162051b13e14d1746389d2ac1252d17e24cd70a38c32bc2c42ac8b8ee27cbf0854dc87847a9617e6b82ed374bc22d0b08795ea682348f13e55c7d8d725a51826a978ee27c6690f09293ea58a69021464286b9560c2204bf0dcf3)
(k 9 34 0x36c6996918e25e15e6697d0af2845f4c706946c2845d08328c3b4511262ea5f90a16b654638c301e96227c0c99a544148a72ba10a769652422ec75051aea2fcb08190c21b4639bd19a142799a50b10ca8389d4d425e428cd554334ce96118e0b47696513e29c838a126a2ad4511a17e0c64b44f9461ec6d9ad07a2bc6388f0b128ccf1d638c8f8ed2ea52c6386395e29c1c6b19224bc5f838c911ec408db0718bf2448f0779462c4bb1d41623a8ed0752fc2fcbb28a0da5583d0f62046d9e61840643d8578f311e2fc5d85318e27c2f0722ca58c6d3340b40b42f03bc2f28c7996241c4fd7d0320fa1c88f0a2d2828c978db1d40da29c3389713e1d42517e09cb10c21462fc3690713e488390a22042bced06323c0941516c2a246c368c7922b292318f0f6839a50ea4d4768368ce064408c7194334618af0db2ec8f8bf18e19e23c3b88b15e244798651d61625f8589b604a3d8c720e2ac0a88116c7686683a8b6054a08ed17e1e8610322e85381b61b47513e2ac2e9861a62aced23e12f1d4318ab31c36d4b19a508bf282428c086d4840db33c851c65940a9211a657463a9a06794226c4f88f156184348c71b48d49415e429552fa34cb289f0726543394505a054798a70a22046b93517e2ec3a836c9daca0eeae9ad242764b69a532a6049b90b25a0f316c14622c278bf51c36c9f31e25eb58ea18636c8d16b20c33cd70b2986a889697d6057518d2fa59541041a8234c799a519a2ed2306d3b415113e33c579466b40aaea674878bb0da26e28d0734a9a82785191620e4f8a11761343687a13b5d555125514a696231c4905d8af08f1b62e63cd9520e5f5252aa1e62ed3512534c5f48590a508baa9a1ec9089d17e3b455))))
(br 96
(k 9 29 0x930f45589714629c318bb0fa0944e9ad1b511713316eb89353326d4a385c42546c2d6c59d6a0aca2c610a4bd712c2754519955344d5a503d3345f8caad607a8f86329623c6909a36ca889ab4a674428aa1b6be8335355b4236b69656a4534b29332c25448f96d53c36aab94d44c1a9595410372ca34822d413145055109a214b0b0a26a1da9f99d1863eca790b29645cb09513522157509316e29c57877082154959130ba7544292a1353145786293a15e8b95123e254c299d09a0ba4290b49c3b44aaba1950bf1b662c8996e53c7d8c31542e95d1133b43e90317626c5188f88502a334af2a25944a84d55410f3864cca38f305a1056506e614b59555c4268551713b49593511a174a68b29762e24a8ab33a49d4505b8ca94e46da12da7347694111a26cce94d1562661e68fa8a2ea8588f9760cd10a46da127e544a088d2bc518951957243b585014c768a71a461895154518bb0fa9a8e695b14e47ca393f23655cbe815332654d4985176544aa84909a2349a8815951d0b292f2ee6a43b54f22647541141754b684bd576d4b095d34a614ba9552562058d)
(k 9 36 0x28a534bb19e6542dd4524e56c85917116266a591f2a2176898ed31a2e8798da1e666885b3a1f4c296528451833424a6a6149b9b51da14655d6512f69493879a8a1e616ea2aaa5744d5510f316e16e7687d2ba33d4d05d2c24d40c95d29a8d818e1f4699414bc57a9a23e674a39a52ae154a68a6a365f4505850fa29caa88b2144bd2b2ba30a515510d289a2845789f4d571165634a50668a28ba528ca11e2dcec99530a3cc0920ba798ed16e9a88f5841755508533a8d9512ba3a8186b08a72ca33c5b94d28a31c519428e87693348413e4294528646cae95105d4d5150a685b8754bca8935236085534a28930b74545d0b755c33d1f0a30c32dca688b31c25e2e9561da7982a94e22a3e84299a50aea2e2142a291523a1d42856123418e2ac5549a87f15e5194b28a26e4bc4f94b23e3b4b714e16e2784294533c669422fca08652428384bc5091f31a2e8798b7214d697d2ca55c578a323630a0ea5dc8385d11a2940692f32ace897a8a05d2bd152ca2c68985b879a569f863d2b216b08da97d30a63c8a93326e764d898314f4bc1740d2ca44d1b50441c2dd1f2ae2bc5191b226455751412264dc4594512f24428d332560d74ac24d0f16e7989788b41c8d8495342e2a6aba19d504a293719a44caf94727e49c249752c2a881f6b18b2a36518b19753cc63d071614fc0da3a85e2945840d16e534535374d4c514106d10a694859750614546785ba8a474909551743149108525c2dcd30a096e6688393e11510a65481a824d4ae95523a5946694629c9506d94a0b7504618a893e51cba876ac255430d4d1421b6518a715612a678a69de14a2dc7714d3144848b0aa8d2294632149a88111a2ec9d)))))
(br 82
(k 0 0 0x0)
(br 164
(br 52
(br 98
(br 71
(k 8 29 0x25438c81b360e352cf308560424d1b05349453d6703a12414cc319614e9794d0952ac4d85598206594e2752f194186579171823b85589f14f29c598771021946084f93a1024887533425e6388512f1e657879a9612c4097a13e3cc3f8ab1274442144a95e3b42aceb0af1242450b0e331c21e7198226c2acd719e5f88b8c30a143c92842a8210a4d87f0f633c5046391a42ca286d1d603a21e5099a2cc408ba0eeb28772442d99d32a0e4be815126094778a10ba4bc9b8ed2163ac284450ca40c5e89f16621e4a8cf29a304b1)
(k 9 26 0x20638d115d43f8b195e4cc4586b8b1996a59670923ac878658eb1de33c408ab23651ccd0cb534244b10af07b19c5d06694e5347188d97a4288883da36a78428911621ec6508511a60842cc112235cbf0a58af244358a71d621e24cc109f22c308458752c42bc8d3cc3cc578a72ce4bc5a4f365c889031863ec668e32363bca38d7204678d69561e65085097a0d64685793a135244d68a12c43362c5a55346b4a28ba268b8845d3323e9a90b2822c44d8579da2344a8c713a0a74948511b5f44948f96132c45c31d352664dc408be99a2e826cf30cb47c46cbf079a2e3bc7b25a2c49329ac084d85f90a21e758c312208b29cf304b35c2c467079916534610ab23443c9d1231ae21e9791f32c4dc3052f5a42c4668c110b5a49789d12a2d26586091a1b84591726e4bc6b88d1222844e8488ce1ecb094d13432ccf0cd20626c798d713345c5fa2217a2cc558eb19f47c779310d645c9698e18219c718eb2062747790f14210a67a36b585382792222c498cf07533419a428c71c61c65f93e17e334a186725e234af0ab1362e88192a1ae4e8a117a2cc13a429110eb2ac858a11668d84f91f12630c2556f1c625e6789b0bd43c42d431d66586692f28252c469171961744a85e8fe43c919470b313e4988b1ae175254488cb30210a6692f2bc27c48942798578768ce5bd4d08b13605348c6192224c608952c53f))
(br 118
(k 9 28 0x4f82752721e41cc31e620c2e84f1a61644592108b2c4368588fa26a41c4296125447c9310245c598634952ba5144f83d0925f813e32875274248550ba5144a91a0798ea23d750952bc2288128a1945ec0a6bd95e0fe5a5473160a712e2bd472c655ca589b5d429d451891748503209b18d43caf19627c2bc750fa514598b114210c9a84a0ea28a4287a07986726e5789f0920441e8755d4aa85f8b2074268810ca12a9a9450812cc550b10851622549388f27cd31170f325c4d4af11e32d6108790a4854d2f41ac594a294e14ebda8e3292500a23c579572fc3588789f2f47354512613620815c4f87f2bcdb21429d3509a27e2e87996608a368499251f45883e89b55429c27cb108f43c9d08f25e4698210a21e484be95d2661b4b292a23ca684f0d61242e86da4a20ca28bf186678838a39612c64f94521e53421438d474bc20d950851d430812453895276ba85d0ca5344d8250c23e8a3897a1e1ac2fc8308536c2e95d32a6084aa6a12aaa86d19e2345998e1624d44692520e12a29c5996132cd7)
(br 88
(k 9 28 0x15e478cb11611475818aaa43c32d350960f41dc490fe09412e19d751d430c328cb08a5143086d2460944980d33a0615d4953cc2ea3a9a6075654a095d34a134aa8610da514298451160944993501a66832c6509a48825c750cf1963a85e186228cd0da2ac12225d633cc55c1551c32c3f8cf11634c338f3156335230798ea33c4f8ef16cd28799420ca0e358c798d719e11e668d312c0a84913463c48c2d8ea5aca19a55f41c8269a54d422c6685790f23cdb06d0ca20c6d88b17417d38c911965985f85788b1863bc2691e90a4a26632c19a658bf1ae1d4aa8612ea19c4d8a623c7590b1262547d0e312f2fa2663bc71a6a929450d72540ea2cd2521e27c5ad9d15e22d3b0e345c1062e91e24a38d8912521e4cd230d7083174cf1333cc08f49465826cbf3cc669371d42e8bd28a2544887d36c09f1242d87f2e23a838cdb3cc2e90f28a254650751e62450b1263d82445eb4a5d422a9a26a2363d93a0651351fc9d11e21e928bf07d21e27c8b0ba24a4d84b9c620c79893216514c1)
(k 9 38 0x1094e28e52c2a8970fe19c22d1112253ca71ae9a86191e26a5780502226c3e84124223e4a8618af19427c6595b28646c6b9212cc2550b0af2223a93a13e5e890a9a14e2485d08893a2ac3384912a174254bd1840e314e1d57530223c4d9a52f44f94103a94e4e83cc8d8c241c8f98127e5347d89f1ae5acab18e304850309b65748d0618ea32c2291f34a5549a861a22174a69421863344889511712a32c9f8ef077554a191b08135c908832cc4d5070950aa3386086592a4fc418d72ac19ca12fa1d44bd4d1e61245f8c711a174e48bd10a99820e3a95e23c878cb17e31c558b3111184d282d08a1242e94d11a6785e89119ea284cc754942bc47822a4a35c678c717e124a28488ba28a1543e9822f43a88d13412a57857829c2730c084950214d4bd0a15f40a84b12526aa585090203a94e22c9a98e3cc3d8c34444bc2bc9524a55842804f444851365ac251569781397a51436935065204c106194e2548f85390b3045093a12a13a5799e0c11ac8d92611127c298af0af33c3d84f89d1225589304f8914447d95521e8b832c9518e50871a36156285250af3cc24829c8507a38c798831261b426830c8523e3298213e4099a13329c878d72361ec4cccb0bd47c494c108f89d65ca18932e626caf11b2224ec9389529e26c6594126622c9294315647c58ca593e24e538930a145c2f450941075654c738c47c99a6e17a31c4e8c142c2c2658d328a1246385390a2366699e6d819a182a393e1d43b84a46c6188b0850b658c9115e1869b8390f325e46c9a97a07997a4948d90a308558a71fc27c14e2ac93a8e12c8d97a2550b049cbd28246c8892523e2bc3f90a3383d99e12210a4a8da17a4084889a17a24c9b2fd65))))
(br 78
(k 0 0 0x0)
(br 176
(k 7 33 0x519de544798631271ec458eb20e1ac6598325e45c968ef28a0e4c32ea1fc269590ee3144199e52c0f62350f176578d30a331c43c1508529c1763d99a0da3349f0cd2cc10a768fa1541b492841216154a884d13e6081c815c9f106428c706a14e5d8b2b5210a2680502a18c9a8cd36c1466285d144214bd06d1945f875)
(br 36
(br 95
(k 8 32 0x10a07d10a46c5792e3144797a20c6b8d306292e494ce94131223c2ae2bc8f24e9090b09745cb585b5d475845a0e3bc25ca712d26c45cc489b26642ca09656746584585334c22c3d07719623c928ef09aae9621443e8ed0cb0ce408ea18a6380ea23c2c8ef5d44d9a50f64cc2687d2aa0542aa26c752663145548108518c879412ca0f4268c2114bd24a20c6b94608b25c2e9762cc3ac208d312e1440e94518a31c519110aa2143e85927c134628cb1b431a5743157507a409550ba4b4c482ea8a5946584d1361b4518af282194c10798970fa134aa8c319e1843a8a3204cd)
(br 88
(br 166
(k 3 6 0xf30846b90f28e27cc5)
(br 71
(k 8 30 0x26c1fc7b14e1f6ab838d75136668bb0668c31dd5515732c26857a463a81b648c9b1d48fb8a2ae3a8db5d46785b1961345d8cd12122c485550725b57301a19aa08aa88a075314678392ae2ec229a553c29e3147513e43d9d1da0d71212bc3531a09a96851b4a53c6785b0e627c5988b05219e4b8234772ec768cd49408b2bc4ba8e0548b9411de2eaaa89f21e2ec7699d01a1142697a1750bd25c628a32163a89b072054a092d34a034768451740511dc668c50ba186318b1b3a0c6928bb2823a9a51635541b61a9960ea22c3ba160eab283b8532aa9b8b308a3b42d84d1844943b83a206146ba98218a2420ea418819e642c45cc508330c598cf08319d751363ac6090f13e2ec068ed19411a25c28cbd2ae35c418cf0e61fc7588b19aba8ed08a27c2680d182838ba9420c123545)
(k 9 27 0x18635c6692d19e32c77206136458ef0db27c26cbd1660969963358903a53c5e94ea392f24e58cea9bd1666b4a092d19a6544bc8d92d20611a9384bc7548c1d52116624e85b122ca5e8ed28c0352348baba3cc6b8d317a27c0698d25a1cc458a21252462ec4b8ea0f42351b1da5b46513b6944b446965314a29350a785393e1de4d8ea09b28c798cd09b11c2f8319065149a86b03a6d81a96611a0ea4d97a11a26c650494a31863a8799a60eaa795d19a14614917031946308ee13e13e4d8e606ba464da3614711b19c759431d43289f22e2160cea39e60e47693f0a64b853812c110e66293f0d617c598770c526c3cd170c53bc0682580a0540e916ba8aa8cd0fb11a2163cc4b8eb1de554358730971ec4193507a5381393e196458ac892a464d8391daba8aa88a515070ed097196724a8a4a2bcc48bb21e594a2982284093aaa49483b1a15e31445c2bd0726c7784d99e0826b84b852ba85783599e968ea694a28c103d8770848d08a2e826c26c77494ca89718d5641c85d8ba24a7783ba6a12e2666bb3a01d4971dd254ec76832c7522c968858cf40c3151f0c50742689b8cf2840a6234719421428382d1ae1d4629031251ae6587311428465a8a20e1063a87312e1ec7999d27c26cc109b1946d)))
(k 9 31 0x1a8ba86d19611c358850ba4b47588b1666283b89284698a0e31de628cb0fa33d2f2ec4950710f214134768c529e53828c450453b46313f14e5d42088527c51c858c522c28c5d9a652c28cb308d0a72140f5351961344d9b60bb314c703989f1e64284113620e33c5d1c65543b84d8ce1e641836ccf1ac5d9352bc6342e87d1e65e94217a17646a42157176314638d32842c87b09f2f4ac94f08241c908ed15418a18a8b9020442697531218c2e89b0c3634428cb24e1352ed0f0c533c838c714e08a5787d166668768c514411a9297507a1643d89731a1740c71ae0847184f996134a328a4687712e2ccb686b314578550a29da1acc689b36c22e628831366695512f4d4538ba8551f41da2a97a17a0898206d234768ca20e1361e68394f1c65388321e34c5d8d719e27c669251d45343cc41a5ea78bd234858e30ee1948b8f331451cdb5d48780d26a0f42354525a55428d8d05187b1864bca723618c9f820cc522e1ec3190f2bc0d55511b36c29c314af19620c479e62fa6b8519a642848c858ea26c879251063cc6b8b599e4d46986554438c8791f34a514b286511a2085e86718e43c4188f0ca2bc6b0af33423c22c5e9467684b88d1b451c468799511a62344da1647c7694d18e35c478cf24a3e852cbd2cc0cb31490a221dc3294d3121043583d2a23b4598db15e102c68cd2ec61)))
(br 96
(k 9 30 0x27c3d815c8f08f43c5394b19a2fc08a19a1eca75949693e0d6458a38db254850ed24c3b4878ca12a13e12a2fca70252ac2fced0851ac4509f3cc1146510f24d510a708517a36cb98ab25a14e3b8550861944993e0a85388f1341ac5586519a0ed27ca383d926194ae8c317a1ac3194e11e3b83b4651561dc538730b65784210a38c5584b02a1dc4b8730fe62824e46cbf17a1566d84112a428ed0d62882f84b24a0d42a86514e10a358c32fa6549a83597a13e6d8cd0325344b8af20c17e334229564bc4b90f0ca1ec618ba0bf2a23349799526a5588792a3e827c878cb31417e4f8c50bf22c929352aa18ca710623c1da538ca1263e85d06597e4b84f9b61566687d92a0a73b4bd204314254af18623c3e8a735c14c3983b9e634c618fb1d64f90f06a0cc3588b07a1f4418d709a0bf314a711e1da5e9021042e8931b60945797620e13e5f99526a2ec3e85d1b43ec5388392324c9286d11e2ac618bb09a204a3)
(br 80
(k 9 26 0x9393722e10a5391f26622cae94d1510ab28c9794d11f5943bc8f2b6928668db2b242c478a32ba56c498c314e7988787d98a12e579470ea49c6393704447b31428c67937214418931e63b83b8cf23c236b790f25a24c9b9431e649d515cc2684b9373b4409b62acb390b11a1d4ac94b19e4bcba8468cf2bc14c9508f19c2d662887976518bd0bb5342eced08f34c49436c7d8ef1d634c4795e42ca290a0ea2148b81299a3ec8588b1a93b4ce88222e3bc7598ea785d90f0fe25c4192710f3ac2ad1117a25e639961e64bcae90328a714ce8619561fc1883d1221b40a9350aa0af16527c851a61b485891094094c708b91f494888410a333c9b90b0cf1744a86d1d430c9329a0538c728e4dc2091b0fe47c658af594a890a24c2a85d29a33c3917a15e33c498812ba514368579862aced41c102654998fb3024fc8b90f1766749784b9da3ccc505d1d4ae81d4c51541554d034ccd2045788d0ea228114af0f643caa8c312231c8b90a19a31cca81911a0c41e89115e2ec9a8429da2545e85529ce3)
(k 9 33 0x2ca29c9118e28c57821020c518c2a884b92638c228d311e31c578418a395e38c698c708332c9788f16b28ca099d28a0af2624b491aa24bc8b97d20e4ec7188f3cc85156255330ee31c8f8619c653c4794115e3ec1e9170fa1fc9a855244204074a894f29c888539c6194478ba8612443509143c2144a93e5e84d02225f87f032094a790f18e38c5794128c3e88f0aa47c3cc839c931a4c46592325e4d496895146204ca83529cbd13e3a855828a1c97504a0745190a1941a92255457af21026785e976102635250bd2f22e8504af2ca1cc5d51f28a5548b8650ab1ec9790f19610a538750fa12e478c71761744f9da0418a7214879a51c60656528a1145d89113e1dc4787d32a1344a91123427c9a90f15ea684b88329a12c4fcb594d2f41d4618bf35c8786708a0bf29e539ad106408184d71ec43d810a30421ec2f4953cc2fc9306697e4f8156518751264289a0aa5d850c8b8c227c578950be12e28c5786528a27ce30ee0c48d01ecbb1ac2ec27c7718e5187f1161c6a585f0bb20c1ac810ca0f30aa4b44594b65ca70bd14643c6b91b1e622c9503933421e339271463ac2594326a22c5d84d23629cbf0771462545f84f872578a58772361467194d25a49922174c5)))))))
(br 88
(k 0 0 0x0)
(br 188
(k 6 19 0x17f2448792107f444468eb4841a8910ab146a6897947242a28bb1e61229185d314aa9150a3504444ed09147c3e931)
(br 172
(k 9 29 0xc509714643c4f8b71f6484a690a24eb28292ba2ecd485e87da6a11e314a29863142f88f27c3f8ab0fb2bc8f8b290729c5057d0a72549b90a12d2150b0bb0854bd4d24429c3148512409129c5597d214a082915e2684512112a3ac1e8a331a18a45ca69221b4ae9554443148a86292aa8851851a5a5449a8bb2164844f8951d43142fc9114e102969350922ec5799a03ac9094e2dc8109f53455845314478a30922bc4a9163522ca514852ea144539da0842044b92d2a21028a8650522bc3626299a5043684512a45c468ed1740928a88508a42c2452d2a25049088d1765347d0850aa2ac778b717514ea390f19e42c5d94d1161244fa620ea314315070aa4b4228958d30c531c7192d0f627e3b97d0c52ca256969563623a94f1e628c1c6a290721e3ccb716326e5784bca71b143c4b4f31472dc20c5b94733c2dc952569898505388fb62969471165d4a19070fe2bd5519d544850a3a5e36c228bd15e2ec8792b1e653ca899d0e344c4a8752aa768a283aaea2544f8912ca0bc2d8454d42041462491a16e2a8250bb1742dd4f0491141883d02a98a1c8ed15115e10262851a5e146da90f08b5142dd1314f31c852620ba9a95553454434cb718e1742a88d12632c5e8bb1162964ec4b53720641c9193f16549c9792b1172f4c28151275f44dc5d11a6282156326e53c8392b0da18a594290a36144a8ea12d3ec5388d15b2ea644be96d2142a8951036142ed1f12741c95b1e31a10a3aaaa25a2ec9598529e2ac4aa1611a594c312d5741d59517527e4ec3cd372566142699507a554ae8628aa36c5da9a352534c295d36a4acca91f25e554ed44407f29c29c9504b15e16cc32149a82932a14ea78558ba574174410af2ea7681da30ccb2a63cc852163154b0952f45d88390b2464b4659351073cc718ef32a43cae94610a58d13454a1)
(br 80
(k 8 26 0x66a6a47c4d44d45d4bcb8862a8a6340688d2aa1f4514955d44ad0b1b64742282eb120ba2689aaca2743a8174114954540aa108ed4d40f58d09a31452c6d0bd12425476a8a0f34544553534210419e8a8ba6b41749a98a04f86e14c538ab2443692a0ba1867691b2ae858a28bd034515894bc1245990b1562f4639c901a684229450489da2ea3a1da4d45b88f28a33c249b60ba5143d88f2aa474cd0cb0910ce1f44988b0ee9a93ab086187696e45cc489d18a4743a96544c13ab09652362fa8aaba18e3140e64e88b1548ea9a02aa3aaa8af15626645c368a72dc269ad684458ab36a2742e8998959f62445398a1e632ccd0cd12220ca18db12629cc306d13a22c46cc51ad13a578538aa18a4a82999a1161b44909d0da3385d1153503d0950c5114cd34a234094750da23e5b89d23a42dcd01a1863e8cf0952ccc688e9da57511)
(br 176
(k 9 35 0x18d28e41ca9a2a5f48d84d1e65e93f266234a589105787318e2142e88b2ce266be88da8e1fc254752f49f92b504de96d34a2fc899ad05b92a1b44581d18e1f4468912262fc819910ba515950718cf2160428a90328a9888dafa54c48aea1e6248c10bd22646d8502dc9514e2ac618db08a2340484134a4e985122094c09032faae8a288555431e8a99d2e624c5790311a2fc8991b2ba4bc4eb4214521410a3a97a8e8275413348884ac9398323a4bc2085d2162f43eaaaa6816e889152826146b9571665ac0682981dc9512e1fcb730a2bc5999612f32c888e302130c578f61967684a8cb25e334f3274248c72065342e8698c71d632c618ef2ce2dc6d87f12e12a2e8b3116554555a107a5344bc3f9225e8334a716e1f4c115722a12a889561ae36c668c124c13a6689a18f3b4bf4d404aa22998e305dc9d655471951d4a184d08b3053533a42cd297d12f2345e94f1da614c682ea824542489898d2145054514128a4895d1a5534c5)
(k 9 42 0x135254858d709a26c8999518a0d6a693a24e3e8cf18e26a55989061674274b30da454c68bf14118a51c9f92717a23e559b532a6942291515e20c3b82521e1f45543b4534852745592b0fa614c687522ac88b303998a5f81aea6995644418bf0eaba8628cb1d633c638bf22e1dc4593f24eb292110664487b522f43a8251de51cba989254368638328b58798fb32c618d306b4ac5b5474446b93a2f47691517e9a8821472aaba9890bd5343e897226484ce86d115504268ba10a0754d430d554442e98922a45cce98d7642151d04ccb58ab18e2bc7d92b17e1546183a94e0f48e8830c213413a2dda915e1d45f88314e30cc50ba8894709d20e43c638c314e3e9554d4275d911f504c499a23c25422cc523a0f43690f13e1d45396513a09526647cb2a6a554ce99a1485591108425c8115526a6448886d11e29cec88119a2484591d0d75945349a82dd3536c2144f0ba24c8990b09a16e6a4c51353344d4ab31a2087695e18aec8550da29c5f8813045049091d02219c108550ea764478c10fa4544a8a7166468c895529aae8938c507a08447820a7e5549591517a4d4768815140f4628af0b704e8d63ec51c4f33a978930ba3b45387692f1940885e8fa14e4697d17d23aa58c52146d816e236768a726627c628d7b226b446d4108a2ac85594be95d15d654204550654d43b45d0ca98aa5862aea13432c9d0ca95d4bc595752343b45e8810da114db04e9da3e82f48503a135453042dc358bf0fa4d48a87515e1024289216e1f4608428429da40c859651862343a8c73148e98944c3b422a2bc852f521083097aca764be9752dc2748b2565141ac5d0d717c484cf26a32a6291d21e1d4954c415344454d1f0f62acb795b28e3b53522a474a285d10a504478af33a27491)))))))))))))),
(br 140
(br 118
(k 7 26 0xd45746793251c2e8952462d4b683cc8f96a19eba86996248c8d8679b62ec638b08b39664bcae90f2ee594538b71025ea6a26a4b4491652f52d2564fcc28ab1465f4bc9752e25b4308bf1122544c89116a4282ec692ca205311312ca132ae97217a8392905c9e647c3ccb30f355c4889798e172269072421461d44897a13a264af0b52142445956458525)
(br 83
(k 8 28 0x4948c8590216cb30c620cbb90f2ca2bc49982244908852ea2642166090f11e2ecba97112253cc716212b21eab9de2ae28cd7095a464d45c8c717e244878af25a1821ec919261a4e311f2dc35c918b134c1261829493555c968b924e38c9f0d310b27d0712b16a2c4db1650b12bd2509e9761468589910a4b42f8d71a6494b285195e1722f4db0db0ab48c6997125a265350d32465b898a1e10e43c4f842af2654478af1225dc958b09431f49692738d2f04097a1432f43e82ec3712e8f9822ca498b10c226a4483b93a0fa3486089a12647c9911e2c2264db2522bc4884f8c51b62f4a293d0c25d42cc990992c42109d4b4b88a28bb484928a58c511f16523cbd33253c3b9712142569a8a30ea2dc1ed0f24e47c4090b1452649192f26223c9e921254f3)
(k 9 32 0x55c811122c45c9810d212627e0b2499821a46d897122162698c717249c99058a5aca89a97a1350f32f4348c511217a9689f574b28ae9722dc490995cc17a564a189d2ea4f44d5311ae2dcb28aba5aae9274bc17533c5faba25c2e4d318e314611571744bc989215e46148590a25a36c5c4852422cca2a4a2f212a97935242578286b59872964dcc689516b4f44190f18e23ca29828f8a18608b1236ab86916e12679890a1618e3d8aea5e19e578850b12e29283e98a2b25e91f48c50c17e2f46990f176a98d713623cf30f323e43c5d8a628e58879aae2423bc34cbd18e97879a0e1351f46994718426a5e9732621857d12d33c574b70f346c5797112f4948982655742c31d6553c35aa99612be244498cf2ae46d6b1ae9a99711b19e25ea9a6e2dc4f460a9e0e355d4518d2145ac4d52b51cc08978b723e51c6da7e0e32aca391e16e3145f88f1361323048d8852c27188352c55c3051b2cc47c608d710633cad8bf11e2dc5991b50c54c8796341c25e2dc48ac22745897644c51c54cb59824fc479710d228e5b86d962176564c69274bcca979236236488ab9ae2da908b0a8a1829ea462b230443d4527a5949891b42c1a453d2f2ca9285789592f123584bd2e242c4982bcc113e47c2bc910c2264978bb1269a8858c113417a9a9230c52bcae8930c22e46b8991a450c9790a16628c6b92f15e23cc292349c3046d84d97a24c3490b4f42e45c4bd4844ad253ccb50690b517e17c1e6c696635c4189b20425eac9572626644f98124a2147d2da17a9a863cbd104288428c20face8af0bd17e1f4b695d33a2c8928bd2c42148925a27529)))
(br 148
(br 106
(k 8 24 0x11326e5b4bc93110650448c5d8bd2a4678af11a12b2ec4da2e17a698284b535c4c43488d3043048912b1762dc2e9230da31234a4a0d235c7d0b12fc2ec24ca70ea0a153c7d0a926c674989850daae85086d5e41a45391a29e8b8538b515e2dc368bb28a928a391e28a4d41f453aba448bca822fc1d45497911a0f45e42117a474c131c42ca728e4dca79130a6494a098e14e548cf13e46c588b717e25c6092d15e45cef051cb531c3a8411de25c988594bd644469171e634c448b11843bc16e10952484bc82916a2249d)
(br 96
(k 8 25 0x27644ca19373b4bc82095253c16d2516a0d2538054a945c2a5d90ed0b15744751714e2f29296d28a544890258d22282f26389b1b624c1748924e3629f9522d4a295121411714f29c850ca46c4e95241c9b8db2ba1469d8b559415d3b53107229c2087d2cc1a41fc9309323444b5208935244c5a87d24d85087af27783523486324c4483287d204291ad0bca861667691b28e5048987d16a499a908acc845c958429b654c4c4c712e5484994e0a4d48b10652242a85d2a249c518b50ea578b285aa76654ec9b53925b4ac907342664c28af4d42c425c410d224ca895920e2342c4468ea214bd)
(k 9 28 0x1a45485a85a8614c40d494623c490c717e25d072f4228a925a44c988fa09228898902c483a8b2312bc83b49315e574329122ba45c8d19d22e0610a31f446b521145d16a50cc29912c41de3e8ed26a604ca9792da5144791b2841262bc109270aa1d43706a25c308ed0fa1a6508b513e234f30969c63bc8395328a2349095d102224b68f32964c4a70ef06789b2d41f45397a3b4a3a0e0c75e4db0c720c4acc889b2c6474ab1072bcc485a8554a364441857a5e5e44accf28ea186d92b46c41c5e43f96a46c25ced15551c2a5892fc24c8391211b41c38d4313b44ca08891da5b8bc8478a9226c891a18e2fc3b451c592262ac348b71075944789799d50441cb52b25e979112d4814e519412a45f94322634c2a51b11a1853119d0a31f45a86394e5085a8b714e2628b86910e24c259270c225c5192b1562bc468a11b67990a0da2ca9f952679811175543a8890a915ebf97b0af654518610bf20423c578db1762ac5389f1461d444c893022464098e2cc2ee57913112778aba5619128610a36ca917635d650fa2258514115e2248d0db15e15234c5da2e2fa7793711a2cc9f9794c4a89452ba0d5a760a4691462cc5f9622ba2d85584797611e8d89f1de5444490715d176898ae8b54ac66cb3095aba2a49897907a4bc3d96516e5185b8bb1a6aa850cd33cca14940e49d)))
(br 172
(br 92
(k 8 26 0x2d42567699930ab082112629c2c85e8b512e51c8992b0a342c850452c41b49d0719132624ec75216504a3aea13d31c77897a562cc4f90f17e4c8428aa036a5e4c8ca21e2648d0ed2aa42c909812965049f88f12f4ec50c50a621768f9131264b47d0d325633c578a718e2da9091f05393e7190f41c484419470b227c878bb2568b91f1565843b95222e23c8584b9663e84f94e24c6d8af0ea21c328b114217a24c4fd410b6514d313a2d4092b091f2ec214c504f8b34ac6d8422daae85ea422422a44845197a17a6daea23e6644f932798958554c293131c5d8f32ae28c6148b9b62ac4b84c93e132768b20eaae8ef1662ba24c8d13127404d0dd1713e554558870821442c88b86509228c2c86b1149193d0a6126539520ed2344ca7609711a188b521e2743a82114624c288992a22aec29551f4c1)
(br 84
(br 118
(k 6 16 0x7d08295ac2aa9912f43ccb506ab08cf18e53cbaa5a3224ac9d9b11b441c584f34d4584b7022ac24e83e8b21b633c5e96d32245c509b1256584850852561749393532a28cc111f2344ac2f51f25e90899)
(k 9 31 0xb5862234c386d0ca0543b831c718bb19ea789d2c62cc858aaa862762f44d2ae48c205351b148453d611f44f5952ea469672fa4d4ca9cd36a5ac5e8a312241c17a83ac208d4c5131616142149907d17aa189888d08a1471f5852862c93d504262798bf0f32649e8c74b44c4408ef2c2c881496e06218e479aa026aae28c839211f45e84527a50c6452d1263555d079a8253c879472764bc9a96d594156a78aa98e33cb189d1432cc858852844f45096110a3127186790b176584718bf4c426cdb0a31a52dd5513d23e355230a1ac22145f9e6106584718db0e33cd3516613132a4283cc856a44ba422c22cc0a885097bb22c9325a847c7709f16a2dc268d54c48790b28623e58cbe98d24643d3b03ea3eaa879a4e1231dd672e236c2d5210b719e156638d31214bc608a79e623e4c84da0e36c8507d574242a191f2620ca5b9551663cc838c124c2d447cc7284284b08991829e81895ebc831d2f1b62bc498bd11f1422c25e89315e5944e9430a21653512226a108908f321417a53c5da5e25e988931224fd551571b68589aa4624654c9890b0d54fc97a5a0bb234418b513a1fcaa8914f42da9693d2642869783291f15e214a19e634c4993d08542c91899304a705b8af2e621438d0f50c13b55c5f8b33045b85b9a62bc6d92d4c43041825b9768f86086da1e2c85b88f9232eca79550c131c20c8508f1b45a92719c3057510f1fc47d7108fa5e34c7796b2964f8498db123585470e32444b499143131634be9a52ba2ecab9951914d45092d4ac5943051f25627eab8af1260ce2fec897a17f47cbb131584508538b197e2844c4bb10e214858af1dc38c57971042244d498b1422f59524e0fa484d30af264f30af126284ab8db23e2d43f8bb5b517))
(k 9 26 0xc717616c898d312225c559022fcae93d3522cc0ab3544988731c678bb1665084f45197a53c57887216484bc8bb1667988f97515623436897146214c505e9aa2283cc85174428932fc7182106a12e5e8c519e1225d86a9561aa38c638ba1045787994236c368409461c633c5d8db2ba4d4338650da28c491665a84bc6a8852f49885e4d52d47d1550b55e5410f33b429c4b8b192642c2f48703e92b2f48596610f25cbb09594e25c798c517e20c1888f1cc2466a4bd16c17a55a7607f1d42d85518a4bc9f09f2bc3cc5f82592653c4792f16a14e7188b92e2a625c43a8612b31caf1232566d90a2d616a53d532ba4ec29da90ba5042d5311065e4b694614e28c17a3e8a307d2d49e88324c28d3b12b2142ed2f0a32bc4d0a713f2560c49d8af3cc45ce31b63bc5d8b3194c10c511312b2ac79840946608970da17a4885f9353542f4d311a33c29caf04098e5092141c2fa958638639aa9185590b2264f8d30a12cc1aa918c75cc26a6aa3e0592ccf313d11f504858a1a4628cc1135135052d4aca18e4ad3b13d0419821f4479e650c4e8b119e6d8a0895a6a48cb693b11a33c77a2e20e6a434ca11b6182798b32769381d4a11e62c459a5a1e614334ca12dc1429594311e36d2f12d27a2746d8c12262d436caf16650c38c4ac50aae13e968b33bcc4850a8e25c4b4a29415cc50ca094522e4b56503d06a31d811852e242843ccc9425045f88525a18e5b8f31822e855ca10ee30ab297325a3cc5f87518224842cbf2445945c52d10a2cc6512d30a3eac22a618258cdb157504858a119e35420cef20e4bc368c714543c1e64ed1f0fa5b4b09671663bc8595d27c0b29872be79a3ec28912ce634368cf2fe2fcb98ef1424ed275e499)))
(br 92
(br 188
(k 8 22 0x5b95255d4127a9f8919423b4a28928da0b347c8d0cca3ea88af0f31064c93b0494a10a94ec3ba7e2bc9f060a7e988548851324984f8799664ed5d17f24a27e6b90f28a1ae989551da3369d9ad12f47455d5d31c4bc09bae691ace928f31415ec1f4290af1ac59589236312a986ba86574312a8a760da664308b513b1f5311310d727a574a1957494719521523b4d29951416b4308b514e24a1b5650f325e4eca19325b42255528a4f51f0852ba6149336c11a5488e90e27ca78a193241c5b89b93111a47c8394527a3682651d2844fc54926262ae9de0a188f9e66d88331e5f417e428892dc36cbb5044eda112f57485842a3a282a785b8db0c61765794e20e50c799260f328642a460af2148f8cf15524c32897a3a27c1689d2d521)
(br 204
(k 9 27 0x1231474ac4b87729e14224ced16642c42c33d5346c1267690b1fc36d0f13f2362cd1d17b2564fd2f06d30a302be9de1e6117594718db11747c6392314692842a264dc33c58d1725a6d54308b8b3494918bb13735c8e963352555671171672866d8f32bc16e2143b92f4fc970af0f347d530a3a86614ef05d9de45cb2a3633a3047991b27e49a820fa091a8236c8f86b11a23cc089b1d45451d0a33cc8522e27c7690f2f42824952322e25a9791b125284c6aba24616e4fd1d1da42caeb221e617536ca90f324c36d510a75b41b64ad7d50c214b711d4b42d48d9da2da47c6d0c1575310ef28225e928bd18e8385045f9231411f57530a15e9295b3422862f43b91d31e4acaf93f2a6be8a192615ea389287d16e2744482dd1334235c4191d21642842cf324d554845949595523a1d489a4a48c5194301a4c44e84d33a554968870fa614a11252bc63411c594ab1552846790b2464c4a916e15641898955474104751de2e6504494d71de58c959310fa36836a5a42981075142ae83288523a3bc3a84298eba83e85190a10a5384296e3b48990712f27cbd0690b71b43e8890a32f4f30438ab112548b50fa5744f9820b5474b29131463cc838a11120b4768510ea1f4ae92610a0ea18e45d6516631a7696321e3cc4b51d1b4ca896a8212f094ef189574ce97508f2bcc089326441c7791764561)
(k 9 26 0x44ca08bd1da51a8652c5391727e0ef214b7069a56798519132a41a65046d15e4c89592330450d2f12d15245d251255944aca08a0a5aae89283ba4e838a0a8a604b6835c79a4645ca38bba565b4a2895a3a5549389595e604b9889aca41c9789302491b12e0a4288fa2dc8397a0ee62c9794728a694b18b52aa1f4349812e62cce48af4944b4114850ed2f42864294e0d25a83685a4fc0c8c88690840925e8fa0a4092368a215750c2886d2744bd0712b47444952b083e9412a659c4792325e41cce8b718e36c60854a4a26450d172da9d8aa87d17a0745f84528a46c3090724a644b28a72565b4c089947c06d45c4ac8d0fa0faba96d2aa22e4e84294e2d427493052548611da9889792d12f14e615512fa14e9189311b3b444d8927e0a9584b292f1b649cf3054a5e9e8498ed11a48c8f9ad157574c102c89f142a886d1524748f93d2d4256a895523e4b5810a90a753cc09892ca46c3694713f44c308852dc182a896515e2a29698923e2fc5758118e474990bd25a594a99231c64fc5b8ae9828b82a50b1654bd07054a4e2aeb197d2d63cc91858a262ca579810b215ec284298e47d250bd31217ace85e9da42c60a760c74f42ca3691f16649cc696727a31dad23a53c44c5799518a31ca79510f328ea996715747455cef09f575850592ba2cc4112507d14f1a44991f4fc7795d2ce4f4a90db16e4b48d92f12629e51d6545c22e35e928d718a47c778b2674be8ed16ec0827c7d0d21525a8c511f24c4e8752ba2dc9eaaa0fa2dc3689d2ba0d2428ed0854b44985aa7a2ae4cac20d31b6368b2a3e0d4aa89315e5881284908f8c25842dd552145893d2f54106d84ed4728c4ecf314f2dcba8a0a3e1522353d163655250f32f45d507079a4a33c6d92b26e2349d91d1412dcba90a16323aab93b4bc4f44754f64444cbaa4630a1e6aa97524c3cd6d485a9)))
(br 84
(br 196
(br 152
(k 8 22 0x25e5551f5045795712628246cb50bea7e9d87797d16a594c716154c3bc8fa3a16aca84ed476944e8b089342c2dc5a87712620457af22a60e355c578932164b48fa825958709d89323ea090b18246d6709faca354698f323a539211874ac30e46cb55b42145388d96a26c6d89d1a60d24a84092d0a42d4698ba2c26a82299e10a2565aafa0f6b683b91a1821749315523aba842871aae2ec4849d19d25455c7f11a4ac2342dc853cc17446b4a1c6778409aa11ea386e19e2fa6091b13b36ca196d2c2102268851f517)
(k 9 27 0x5948bac642cc797b1261e638d2d27e24658d2513f5941174b497aeeab857b2a56d610bd2ca9d975163095aaab8aba24a574ce9652d655c2dc4ca8649c48cb511b4ed130e31de136959a913f1b45852512b0fc4c83692217ace97512a25ab289315e4ec408522a62bc554958674a722eb0a5a28e9388ba76448959472262246084b5613b4ab8e31de46c5c52328642c2aab1a5e2babb93b52c15f5c4ae91b24e2cc7785149450d5312352c3e99d2aebc829c5a8ef55445cb592f226b097947447454d131aa46cb588d2be62c978aaa7658c91a3e25652c6398f14644cae94727656c5a91f2aa3b4bcada1de10e8f9550d256c21cb095e26c5f82bd6138c38d570ee24c5551d07d4ec47c4ec5a8cf2aeb9860a4e67cb081791b16a28cef23a2363ccbf0af26c2bce31231dc47c935e447c45c7f2c24e84e893a4a46c9691d2ae584474872ce5745ab522aa3ccb312d6548589d82916a28c36957126b186381dc2948c494b712e2be8d95d0269daa98429321a631c6916a51c2d4769262a6938ce9a94ed1304396328e55c50d135843b88d16326cbd5044bc28c938b719d63c40aaa1263b8893225e49287695e33a9d84993225e5dc9daba55c4fd1f13b46cba96d41c14305247d7916e6548e92f2e224ace9072baa08539aa51c574491020440da234768834944947d08517e1f44914e4488f95d1a4082a091f2f4494bcaea7645c59113b5b521))
(br 204
(k 9 28 0x5549595b2c642c918a725e654b593511f2d6a789aa962daa38aa9753bc8d896aba25a11eaaa6e2ee53cca8ed0ba194428af23e1974fcaa8a3af6b2a4a24a4b43cd6518e4dc8d8d544c4d48f8cea5a27e4b489923494991351072de58c6d91b63c879252ce45c5556514752c77883a1624a9191325625e4dcb28b3127554b8ae62ca24a899372464d44d5071de1e68792b4fc5548992f4744d4a5926058d350d46a97a4ac92aba2264ac798a79274949a8a994625e9b8a7a3696ac214f4b43e91733a46c9a93719e58cb992750ca7a3e2348e8310d2134368771aa2645a8bd14623644c554ceb522365e8451323544952f5c41aa6348949c47c29aee2ceca850c8913a2344a8450da3544c8b5614ae97d14f08246c51d13216574b389d59435246d132ee50c9304b841674449252ce7144c8d49265d46a94358c106928c72ee42c719370ee41ca791b31a6d4918971de54c8e87d0bf27e67c3052729e31c8ea3e12651af231a48c6d86d98e4748d8bb2c6578a58b516654c5d97723648c28e92a262263b9550672f44b5430a197a718929e612544c9b8fe26e778ad94f24e5785186d16e214c992558c17a9b92d47438c7997341c44c44d2d24d61504282ba8d508a4b44941bac22c2d082dd2d24a6399112d65431caf07f29c53caaa1e16e5057908b95ebe83cd1708a3048d87d2f251d6d12f22eae8428c7a8250c8589325e518499791b61ec4090b2aa2dc9795d24a5a86391f4d531)
(br 212
(br 144
(k 7 19 0xb88212e62bc3cd5517d0f35546757115e33cba8ed174b685b991246134a398526e504bea6a28223e42cb541cae93d13d25e23e29e5f53b15549c5cd571de1b6a3a826441dd5d0a0aaeca9314951325e4ec4a93134254c798b714741c5388d1da5b4175352ba4f4a308398e45c9309b12e574468a726a23e2e99127a23cbd)
(k 9 25 0x9f85fa2e2e82e98223cb291b2ba4dc1a49a94e0ed1752d0c13bc2bc9691b1824c83f89911e5a86094f16a3b48508fa7e55c9d8992c651c9191b2ba4b4b70b2a5a28eaaa2609918e9d92d23e28c268a116e2f53d13d1da51cd983baba4ac2158b2265544bcef1372c69185753b4b4175a50af2cd250c10ce8971f48e97316a5e8b70be879a6a5ea0e2564992315346c4dca79075744751305097a9e89e93217b4bd651172ca92833d1b2562ed1b1822649f90b25e23d3d20e28eaa88e9de5cc59d7913d44c42d4f0ef2a651c8993f27aae89aa4629e8b83b947495570aba4a27e6d8b720e2644989d1da42c8d92321454c4dd2b29636c7792316e17a28c8e93718e8993d1172e292a5ab08678234bd0e32d50718226a8f8bea7616a9182f28f8fa258af25a17a4988398e23e9783eaba0fa4ec4ed1f0e349cdb12728e1469791d2462cc4191312647c5792d3bc33c478bf2dc23cab91d4f40b2608cf12213e9798d08358c47cd320e25e1828f9e615e5f85786b0fa4b5472642cc0493cd3f1a68f93b18e2c291846a6e126838a317b4bc36d1b0bd574585353b426aa79272768b80bcd71a64ec1b6b19c62dc4ed0717e2768f98512721c34c8d93b53c16e43a5a17e578518e317e51c918bb23e778a395708748c9d96b44c4ecbd843a26638ca9652f249c9da6e2462dc938f31b658cb34954107d1a4db2fa24c55c770fe26c508950932fa5988b95e2ae6793506789d2965e44b8931942e8952dc304a71251b62cc678f335c6983e97e22e1f447c3b89f3045989312a29c9a98e0fa05336c9d9472fa928da1de1f44990a0da17459525182234499460cf2dc6d89311d214b504797d1747183e8b536cba8af1ae2fa9286796e6b4898bf46d31))
(k 9 28 0x56cab84dd3b2ea49d550d50d529d5320e24a8d89fa2624a54d230b9ac22fd4b08996aa789f8b1ace3bc9e93224a2d4b309193723626cb0927166929533b426eb98fa15325eaa91b1262bc9193b3cc684aaa8610a41d0b0f35b41a648d3f276ba94b24e58c5a8d67149e8cfb2a6144bd7b0c76f4ea84fcc71c62fc4bcbb5cc5f45ccc2aca26879889a4a49cce8b72865989b9131c642c838f313a20e4951f16650c97b960d64fc5b8f32164dc9385ba76a988fb1a1a61dc4992e1562ec7995e2ae8d85793b17131c518b51a62ec5b857aee24c8e81799b46c46c69a4e25cdb13724638c2651f0db494224b709904d214af11f0a638c5f81512a48c5a88a15e4b8638bb05335ca792f24e25c8e8b71822fc5d12f1c646c9392323a3e9dea084bc2fa9fa4a42d712ca3bc6d87d2aa3b55d03bdc531a5b88d08fa4a6d8539e61f414e9e9020d52d42e92638a24d5d1611022850b4c403f1de4285f8eeab85a8bb47c6a85f47d4ec554e285d34a6549198d276228af17f1411ae2e9270f633c4f86d91a3542bd7d0af6543b88149417692a7a20e50c8f86533a494a71555b43cd310369261355d12506b214b98a30ba43c5d9232164749789313653c9b96d3b521))))
(br 152
(k 0 0 0x0)
(br 94
(k 0 0 0x0)
(br 36
(k 5 19 0x448ba5d962234598c70fa5544080eed695d0fa4098233ac8858a5a1622084089a114b296110a3525a869)
(br 144
(k 5 20 0x554c51ae42c5f8d31761dcb682ea8a4f48e88d12a3cc2695d14e47c4945f892976c4893)
(br 76
(br 188
(k 8 29 0x4a98292ace609630e327c798af2b653ca98b1a7a0ce69892b0a1824991b08da465989b99e1e65f8639aa13e898979de42c27e8f93d1de44d1d33ab881886d274cc82764bc4d8b71c64f95727a6d8610fa1749194312623e2dc3049f0db55c92818a4646c4e8930372bcf30db2c634c9e90b20e50c4992359c27cef0da13e6784f97e17e8e86d98e0b21746d94323a3cc3e92217e246638cf1a63ccd55042045c53d09f1b4b287d302ae805d58d9d0db3cc9f8d511a214164af0ef27cae8651ad12a229822824fc6a95d23642c7797e2163bc3130227a2bd1d0931b62cccf17313e4ecd354443c4988316e18e4f9431de3545787d23618e59891a4a0af2cc69ac63cca1)
(k 9 33 0x4a85f879a6a50cc6989246cc9572fa26eb892f16e36c1124759d2ea919272566348e8a0943256b088108a29e4ad71059ac241cd697d0fa50d3508bae6da85791ecc93f079aea5f49593508a2c989664d09c92c228e32971614126cc92711e36c8b93f10ab281b65782ca3e45c77a824bc958936a40b28fa26112044b29ad1026155730405d544c12ca2443682297e148504894ec11f3cc5b8ab21648c6db32c080a96513525e07ac48a30c22445a86d1660c4b2b3a588ce9850c118e55d2326a5949baba1662e26093a0a34ac359710f62c48d8b52a2508614d33524dc978ef23655c5789118e9685ac978b2a863bcab85a89121e42c8b89f18e2fc7795723ac086d5844dca7ae22865b80d2d4ac255c9da0e6b4142b091e16a4ac5927e6789a85f41e88991f4747698d3120933cd71664ae831304c089d2ca55c9d92d19e2865080b24d48d9957642556109bac2b295d312cc8b0a0e55c9d96a0c11e66749b9072ca1b4188d332a4d46797508f585992ba55c9d92d0ef285a91072864b4c75b412b584c292a204614b1514106182478a71662dc3e85d5232842cab8897aa25048799e0c721e26caf23e6d8a091216116a638b32fa624a08da16a5fb320b32848128a0cf1ad31cce96731a50c598592ea2245f8c1312cc8ccafa594799a95749d81a64497e58a4a0da332b0828e5f8da1642508f5141b52302523e9a8624bf5742fd850936b4284810af1a623c9f8970faa88778b084a6082255118e5845853528a504c2bb20f3284678bf3920a40496a18e2bc4f8cf2762844082c9355c49b9515d41b4679626a93d))
(k 7 25 0xbc8539821821643051f07d314969de1825752b0b89410ba928c12c4574429da18a308b886d0c132240a2e16e508508ab9822bc5f8c5584151674ae941304308c52545e44ed250ba6a4699990bb47c8b8b707d1b4428af1222744a8a72c235c309b61465f88101226c9e8b714e1b45d88d1232848591d5e49d8af0c223e8b8509220745e5610a72542858125a63935)))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000011004400000000000000000000000001, 0xc4008000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000010011004000000000000000000000000001, 0xc4008400000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000004000011004000000000000000000000000001, 0x100c4008400000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000004001014000000000000000000000000001, 0xd4008000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000040009014000000000000000000000000001, 0x50d4008000000000000000000000000000) := closedAll.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, true), (106, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, true), (106, false), (136, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, true), (106, false), (136, false), (146, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, true), (134, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, false), (123, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3.result
