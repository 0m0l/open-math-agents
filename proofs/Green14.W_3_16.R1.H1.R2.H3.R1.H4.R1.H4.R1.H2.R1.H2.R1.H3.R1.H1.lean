import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 2 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000000004044000000000000000000000000001, 0xc1008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000404004040000000000000000000000001, 0x10010d1049010000000000000000000000000) :=
  ⟨(br 136
(br 104
(br 100
(br 99
(k 8 23 0x950b7166136858ea1c45f88388f19e22c9389b21e0ea7790b0ab0c4a50950a533c858ba0ea166528a12342842dc931561744a87211e30ca70b306744cbb1390e2124a30b28fe21c3a89a0858c2bc829b5a28c5e44d2660f43f92f12a428138950e233c978a314e3c82ad0b02509a758cf1420641e85510a4f94253c4d90f1ce11412a5b8ea21c7588f09a1642dc850871742ac5112518421c6309527c4e47109524c6184aa368a84d8a50da524578830a510a498528af3bc5584d96e0d6518a719e45529)
(br 85
(k 7 29 0x18b1d651a0e44c9a94726e46c2dd2f24e45c2ecf309a4a4264970971d42ec154cf2c4284870bb1f425ca509399e4585d94e19e5984597e30c1e64c99626a33c938b71862ecaf0f326c24c5788f2162167591b08f1fc2a86d0721347985f88f2ecef)
(k 9 26 0xb10b14fc519e61e64284d9ce4ac8989723e4240ea9989914a2dccb0b122c44caf13111325c2aa4e21615e4288b59c2fc2fcf343c4fc9c91f2465d46190b3bc55d2f0bf11f1d45397e3bcb1075124cc85fa120e25788b08d59c15458a260a1b063acb118d44c4f82d2c25545f83b49c14658a5e0c23e939296051962758a719e23479877a165286d07990b294851130492cc7590b16e092618971264c84c84919e09238a2a10a25c4180d48526436861a164548485f8af08d1843f8851c420c428aa1362bc6789f10a4cc9a8fa10a42c3e84c95e1549a8ef0c229c5f8bb0e224b5a0831c4454990ea2dc264cb0e733c1d44c9e61768584a949e69494655c9989513620c3a83c8a51325398d22a28e50845a462465885fa260ba8591712343c2ce519d60ba4e4b31290eb5d4a692f22e4554f04591539ccb10b14f2dcef09314339c7991f25c2aa4d4598a124e28cf329e19c3190b19647c8989716e30cbb46c33c33cb721629c518a10eb2bc3ac4d88d12a33c858790fe4982347522e41c5b8ef2165d89181197629461885a7e2bc978b792e28c30c5da662ae4cc9f99e0bb124a19232ae28c28c5d8f34cc4b831095604da88d032a0857897a1e2544bafa24e29a8f98725e4c4524950f2234518972fa7596214649c778b711f5349c8971768d86784f17642ca083d1461fc9787912a4284f82e94a2dc1fcbf0ea21c2fcbb19e1d60fe4684906161c1e81e8c1b0e1995344911a38860c716b41c52f11b25e6c5552c41d49385109e2f6778c39710feab8128af39c1d4578cb10e2e85b8da17e3e8cf0bb42c1c45290acf822cb129c1865189f10e49c458cf15e18639c979622cc65ace11625c8587f0974bc994a428c2cceb1362fc678598632c457c9194314e21c498b719e42c8d8ea32c4a88b9072ec2ec854548f)))
(br 132
(br 115
(k 8 29 0x2ca14e28c23c8d93713cab8830c34cca50a30e44d92908d14e1268d87910e1444f99a1d44cc5395e25229cab12948c2bca10c723630d1509398e28c4095524a1f4559151421e49994942c1468a87f09542ccb0a515e31c6192933c25e638390ca2bc4b8792b6454949660a23ac4387f286b28a30e257cbe893845a161fc1c8ba4e4578538aa19442ca193916e248b8a4a1d622a5226ca68bc8f202b1e4250c68a22682e87a04d1c4a50a70e24b82892a284b516526e0b342d5925e10e27caf8ab2d214646892a663bc5ed651271de97892a7e94894969142554ab851216704bc85189f14240a8607f1563348d4845e48392116623c750a193f20e92aba28e0fe46ada16a3ac5588596630c4d8ef0fa50c51a922949d)
(k 9 34 0x14a1365b9290552acef17e42c5f89f28e4cc8ab3e0ccc284d0ce1041c95f2522cc4d9d625c29a859a619432d070952d45185d4b714d14d29453a160c275820cb722e43c9899618699855a4a41c3ad1520429485865a52184998eb1f423e3ac838af0c33bc2dccb07f2fc1acb52940644993e0f42a86d0ca1d423c5d0fa20e4a9151c40c72dc478971d62cc611564680c7564512dc618bf14634c3897615e25c4088711632c518b716430c34c959212624949495714e2fc6195d21e5b91b22624c2e8490e245c8a850d0b32ccd1310a2234388f208a90b146698519de53c9c91712e2168d89b2462ecb7226334598eb16a508294cb0ef14e2bc1150ca2884d02a1fc4b9d64f83887f2ba5284680a2ac898469460ae4cc5390210e1c88599626cc320e1d49d05b8812845989b21628c2848f0e21942043909a2de948b28b28ba3e8ba9291445951721e30c3bc2790b08f4dc02513d4d2721845788b12e45d291654ac5957514e29a508949024c452d0f2425296d08745416a2ec3887d42c898af1162fc9887f1560f221c388ea24c4084787f41c9091713111e1d4559de11e4d87794a1024c4a3274cf))
(br 76
(br 97
(k 9 23 0x32d3529ca488f15e4e84f1432c44cd5d13613a2bc3388b1d62ac27458ada13ce70d32dc4b84b99e19e2dd0b0a19ce2dc8f99913342c55d1309fa867589f9a623e25c67a6a55529051b3234c8f8b10f254c9b89d0e4286a48b712f4a485894a3e4dc4a52346c274589de29221647c51c8594e26a5899a292aa89a982162c08478ca93a928a4b3216f4d49709733c45cbe90a2de2051d43c46c26a8791b524a092930280850ce721e3044589b16e21e85845a3e0565ec459de2790f22650c9b8cd16e26c658771564048d93328c18c3888b21e0a3274538562dcaf0539d63bc9198d2362dcbd93320269869894a6a156739131e610c8d8539962dc6092e13647c978b711f34c47d0b24c28c42d0f136678599370ee26c8f8cf0cf42c538951821748552c2264ac8e95d19ea18b30c62349789f0cf3cc4dcd314e1a6b68678a74d434d1b14305b14e4acf3246202bd96e09b39cab049af64285349aa5220c3b8c112a2ac478a723a4bcef4e426ea492323645c8f9c1162494146918ba95d2ca8f8a5a1625687858a2ecc89daaa11d60db109d12a34c429252821883b83ea6e674958a723e2cc42c8f21e274a991b34a5b52f2e2216216c18e725e608a0b0221e34ccd095aaa1a542c698eb5244ad5d23622e9d91f282b482b89b2862cc4195b0b204a5c4b48fa2c4328852c2948ba895a6e5c4a398319a4cc3ad232761d68f91b4e515)
(br 91
(k 8 24 0x9390f66419a87ad224aac8604814fc59867a4624c2ad0112f23c4591e9fa4ebc9021949d99112653c4f8409962565a4ab0cf43c474ccaa628291a0e2c412543d370a35bcab8391621a68a92b16649d1f0b10ab1025e44f83112e214498a728cef05a4d30d34fcab89b0cd32c518b11de22c5a54b42cb994712e9487789b9a61566791f10723c948b34e43bc35894a5e1d4668b112a4e4a39010fe32c87a3613928c2d92f14a594a785f11655c53865a7e25c4950f19949c19a858a309732c8d92345428d010cd2c43bcaf39c2ac42ca311649c9d9232021ce5790f10e2cc4d98221e46d1711f04199a3042493b1369f85b2ae52c4589a92543c8d84a94e0654a455813d2946ca3094946678358a325c5a492b1a09759423d1f49c2ac8daea10204942d2911e4383a88b0ca58851939214f3)
(k 9 33 0x22621d272c64cc9788d0839466583f89e23e41ceb22e24e9f8af28e46c46cb389525e32c3f9472de5948093722a878468cb0e24b8ef023ceb05f29c899661fc838950e221c1944e93711e1364588727e43c4b99e0a33bc2549313641c5089711649c879370a591e44c998a12ac6795e58857a7211b13a5984e91a54c1d90f25e45c2b89520e4dc3187f1de42829cab0ab13a25443877116214368792724d42c87d0e250c5190f23e42ceb3341565388f0fa0ea7788712e2bc8f9822ac9b23e21c3b87109b19f49c278eb44c9188f2e61625388311a43c7990b09b0eb2bc8b0cd5743c82c46b28c428578ca07f2bcaa88514e42c9d09789ca263f92711e52c4d99605b2bc67a8629411a42c9d04ea16948a515e26c33c45956598538cc9664fc2cc8d19e32c3892e14e32c8992b3164749195d0fa2849c8a323e2944d9552868d86790b13625c898850be1f49c8a523615e25cab3bc42c11e6693912e4542e9562363589f06d28c4dc8710b1f44aca79132024dcaa88749c1f4ef055a6e57849a3e50c42cb3304e70358494e72ac4f88b10a25c51955141454a189b30442d1f1153bc46c9d2521466798114a284389020cb2acd3)))
(br 60
(br 115
(k 8 28 0x59b0e2c43f91e4d425ccb24e4e8be8eb29c3e8538bf2d421c451490672d4510bf1c424c5d12f11f22a26c3f95d21e4e94d1154cca310b14643c5311617e42829d6f22642c428bf19627ccd10b1592748109d14e25e5994217e2422343a91e4a85985393a3343acc308f21c28cbf0b116a30c7f27e17e9389391630626642c5a90f5648154c5e48a92712e284b489319642c59901292608274a310b2c44553f1361d44586590b49c4fc814dc2d423d6519626c618b311a45450a7214e1e65a88b0ce25c409230c62146084b9461466585aa721e6618618a21962c54d22e2851b04d93e2cc27c9d125204468c32d225c254a30a31369c8468551d46683a893284c7)
(br 121
(k 9 29 0x2b98623cb117e17e9997622c3194f0531744383348f24c274cb09d33c22c17c9d11e4f813e4e91a698ae87518642ca684519e4284ea5604d0fe4e88706a54c47c878a61542285d0bb23ca70a71332ec9a92108a19ea58851241764e94b0c34cc4b9460bb2c4a109d23e5982c49d09d23c668ca0ea2d42164782ed331166ccad8cf12e52c518651869b8b32c427c8512616a2cc498651863356110f24a1a626d330bb42c408999861663f8b299e4eab2169126b295d23a5343092a11e30c8594708f2c447c93a6224c67843cb297e2845990b20e2d4aa975584ac893a9624e899232fa13e30c589851355f4328952b21d521127475790a304d2ca4d4aa8b509214e40a6e60828eb78a321649c8f0ca11e67893aa61272c4a71665844284d99a2541345888d19a484c88852f24f85a98224cada9209888f32644d6527c498a10a11312861947789b28e215371d4248b31869c89b85890b27647c9592312a4e4608d322e7794714e4d44088598649c52477a1e25d1b)
(k 9 32 0x4c49a94d23a11427687ab221c2c87d33c2e8b114218e5d89310748c8f858a2e234a988a8429860c744c8b9152ec958653bc07d33ccb17626c176619de114588650cf28ca985d524146678c32a60ea428450bab48618c7196334228951c4204c11430459467789b23c23a7789f2a619446a720ea32cb30bb46c4bc4bc6184bc8f1424386310719cb10c346c564ba9552fa41c938ef1422d4a989529a5248a8c10e29d88dac208f5645108d31c4d4ac94d2664085d8c31022e84792f1d432d170c311f2661dd1713e09f30cbf14e2cc274cb0fa13a50c8505911e438478ea0a66385d9423044aad22863bc60a727580ea95861a867793f2664bc2ed2324e0a2878a70c331c30c810510ba21ccb0a49de31c8d0c347c32d1307788f186678cb4e4454c12369b85d84781748f23e3f85191a0fe4e8930ef46c30ca72a65889f0b119e49c2b88b2f23ad870fa1624085d98e1760faac88d25423e588954bc2c55b0bb0a72348512703a8b11164fc1c82d30e56d5d0fa30c3591523a534cf11a21ca99662f26680ea678852eca10574b333ccb021d4933cb505d10260a16046a761c428c8126a4e93908a1743384e91e534d3)))
(br 80
(k 8 24 0x10b1e625c1e88519a39c6786d20e498cf0b33cc6983394e2d40e46788519a5d8a30f320e1465381c97639cb74e4b08759216344e45d83214f1d47393a1373cc578931a60ec7794723e1145b8570ab39c9f01f48d2ec2d09224211b3cc5b8c2528738eb236215150778b7216da88b07a3344e8670240751ce2bc838950c2da8b50da33424a7222c5288531a42c8a8c1146148678e707523e29c67867a16da82f8da5e4c889caca1ce0c82d0252944a87d02227cc69155a4408b1)
(br 148
(br 36
(k 9 32 0x14a1fc63a4e46cc696927e2cc5594915e1a62c6524698eb22c638458e232c75052a3651855081332634558550ba22c8d96a19436867851b1a3e8c68b11ce46c2ccf30b12fc9f865a2624e97969146d882ac32ca516e29244cf30714bd2708b58cb485989b1a631c368a72921f497a3628d930a51d60831c43a9650eb2bc539620f31a62bd654fc1d45d0aa0ea328558da2ca3e85aa4a4787385291e4945947590b2922cc929621542945d08f194368678fa4d53303ac8f1d44590b16e17c438550bf2d4638cb1a633c5185114e30c369761a549c294438b119e14b1852b14e25e698adaae2f29f893956b298915558452d3107a16510e589762c29a869451524525250a503d1165887f2aab482c4bf14a2ac8992f2921fcbea360b12edb102b0e21b42c87d17e26c3183d0876643f83694e34c3a8650514942ed6923c5ecb18a50575a4ab9b128c9d1132f664467821102114d68678ba14c979492fa39c9290a2f68b8a506249c698c71ce4bc43aaa154028650da186428a70a732c2952307214a28661923176194c48851442c54f0b12dc145490651cebe8b099e2ac14c750ba6152103a83390e2cc6791e2ac21ca30721542c86d08a1624083a89b0aa29c6597618669842ccf1063bc2a85faaa0c4368511a632c639610fa21c7116e0ea4285d4542164e8f30f308f1624e9ce03e946b294d11e408d30da2145b99a16523e5295f15e18c1085725e34c3286d0ea39c8a8ef19a2ad39)
(k 9 32 0x3cc1ca4e50ceb1a642cb192709d052798af18d2dc4b8cf14a0753ccb118eb284e8b11e69f8c213a5196910a1022342663096231c3288506552c71061a5e2d25888317e1f44ea36081262524aa83b0da07f0da99927235651562cc5a97d0ca28c4291b6c40fe5885f05a0ec638a316a2944e86d1061f4aa8710c40612c4aa94907123565199294b89612b25a48d8b30611f4d293f10ac285541fc3283b1566244596252ca48523344081745a4b1081334292921629991a21c4187d13a9a82d22347117e1d41c8410a4288830da21c3e85a9692b21f4798830da5840c96e32c698c319e31c5586583291a1d48f86d1464e88519a2952101c47f24e162468389165644088536232c55831c612cc2914b4fc13e388ab1666c45296a0d64185110e0c266a9a05a97e29cf30f32945782b8b52dc5c4850aa96a2bc4589b26a28c3888539c2d4cf1de9c8334468668ca5881910e22c4186d10231c538ab3322d42d4eb0121444289d4944787991711b3bc4fc779d614a8f92709d2be49c228a325c11e638cb42c156668fe26a5984cc4dccd1664692727e0e42285d2027385590b0fe438528f31ce3084e933202174938cd1565783ccab15e3bcbb024677979554c318e47c978aa9ce53c22875156174669854842bc598c70ea21c5590b045ca530c798e712e2ec484391651d45545127439c34cf32143cd4d0f31749309394a4045d8af126484b70b71766944294d30a554498c715e39c77a7208f1162bc908e23bc2a87f0ef1f45a48524a1b41c865272678ac8710fe23c4284f10e2fc5b85d3624d4aa94d19a408b20e20a62c86d0591440e48110a4e515))
(br 156
(k 8 30 0x3cd3718611f0fa20c358751263ad651de4a8638ca5e416e32c9511628d1b11e10717e5d9e632c538750a62547783d0da2bc518b30ce1c8251825580b2b29791461c9ce13424c5790a1c42669194a1a61d610e18c5993729a10a2dc3e88d24c328ab39c698b20244a875a36808528ab15e31c4d88526a144168ef0956d47399e0528cf23c26833ce71a641c7788331c59023e52af23bc5946c294698eb1e63bc148552ac288bb02210a6686d14e0b43283212a196678738cf1d42fcf316612a6185291d46c51867867aca5d865075ada4281a8294f32da4a9350b228c168450ca1f57910733406d254752ac1d6638ab0e430c55a022480c25b89b28622c4faca3ac3f8550e23bc01c96e4a89b15628c4f893594aa91d1823e86523618ebc81ca9a0920c8290712942296a0512540e4ab0e24cc9d8678b72ec668b319646c758451a639d15)
(k 9 34 0x11e6184e99e2142f8390aa11e30c5d8850b533c6984e9564384f082042c878eb2ce2891e0e43f90e2425597910a186a192a3621843f9430ea4d4778ba13a2acb304a8ea4d826c4392a1945598d09a2ccf319a07f07526c50c952765f9352161e65381fc9b0d61345388308217c438652cc11e7395e3063cc668551764ec539350ce25e439860631d64790b0ca59c4e8668d626c3acaf16630c9a95604ea1629c3b98725e4790709e16c878b50ca19c9a8af1566784e8a38ab0ba1548f2b63cca78b50ca7796202a9961fc8723634c1fc698ef16a558cd0ce3cc4289b26a3e8358672624ec0a84b1064545594607595e0d4418ea194318611a633c6585d0da30c518851142165283a99e2142acb315e5f43f8651760e442cc705f9e61865d8999560cd1832148d2465941e9ce1214cd4708d3bc2947510f0c3196b48a51de0f4979652465545d93f42c4fc90b0217e3bc6596528221c21c7f21628ccf274282528c3332808b20cf123484799530c742c4694a1fc498bb2dc1743a8f323e2ecb291514e26c4791b097a1626c951560a44f8393040ea2950b1a61543f88d13a408808ab4cc50ce710244c7789719e0b25f885b022bc7990102a4d416851274664b70595e48f84cc9d2ec174250a54842042914e1848a84298227c5883916a0c871))))))))
(br 100
(br 113
(br 135
(k 9 26 0x244308ad89e2929b898b424749987590a14e29465a4e09f32d1508b2cc33ca311d46c2cc5f8c315d4d48498114e2ba85893b0e4644ac998bf18ebd84f853acab48b288f14626a58858a4a2646a5a12561328489392b132a68929356245e5196b45844c95d29a5258d0a6a664d4aeada2862cc9396d21628515334244458b314e28cbd0b889313e5388d0a721c9285197121430c608875ac5949916218450d232661d65e84fa2e0c2304cb1312a28a86791749d2f084a6e50c3046d0a111a22c588611869a97d10910429d1914f2d64c51d0cf25632c61a6623a4c45196907a5c4be9351351d4bd15145428ec5a2e26a5e4599322f249cc69515342644bca72ca1324f8611865345e9510c32c45ac4790e0c229ecc89a186998938a733d4959c49449c2b8a728ec58c5a3e18e8c892b422864d54f1a126a9b92305892221462c7f05722c3b86192e24c50ca30854dc49458b424553112726ea689293118e3ac9a86b10a25c438772f6534b30cd0a15944898510a2548a9231b412e5192f19a182b291517a4c8b2829e458e2588a994626453c852f60d665893a46162308a9a5e4551d60c9aa6e619311165f8c70721d44d94d08b1465e86d2925e460851a6649430c9905d11e32c0fa658c1494a48c6a621651d4312da5380d80d94e5745e94214e2da5f8bd29a4d4a48c20f328ca8925262284bda2a18e524bb8971964c45e8bf14a28d4f0bf48c50c1f9311315dc1a4cf12653c4392b232266a992f12542c3ccef26a5984a8a72622dead8a325e0c63ccc117b4d412e38a3a14e998a192f33c21d4d2c54b)
(br 147
(k 9 29 0x5b86694e59c19c29ca1a2e1625b8a096559d7f2720ab5d4b38be94e22ecf8830b754cc193704c94e2550b28619a758be9372aa46cbb0972cc14729d753cd4f0b712211e2dc6686088b3cd4f28610e75a961761fd2303192a2dc254b395616e75821ca71622dc9b1761321225399a4ec8584787f48d6f0244a71663ac13c8515b21d4f27246cc69a72ca48d2f22612222c2649736c3045b85395622a4a51715536c8992f17665845ca5282424338559220e45e91b08522c3c88d08525c5885514312e3883885591e45c4292a1566d8488a51162eccb03f9965389d8630ee5949488315632c918a717a5b97e22e07f2fc4285f982254ab0bf2c4898cb08536c468528e22645089b07f3cc258574cc12a2fcb726653c3f88f0ae54c5285fa8e22c19c832163cd1f2cc7f0a49494b22620c4391f0f242c2cc2ac8510e1e55d15d1325cc929e61561fc9794a1569884797a0fe658116558fe5f8276aea1645ca70ab0fc1fc4a83f9420ae4c8a712942ccd08b2264bc5f84597aa382accb095214550e216629666c8587d22e29c8b08f2ac9b11322e59c3e89b10e3cc3891f28628442c7f1324b82b8508ce2ac2549706e2528b83390e22e3c83897e29e539332c42544b8b11325b99e1d644c338488f248c21c8f0e220c5289b0b32f423d5311345c5d8558ee1663f86088729c5045747507d544848a70ab2ec8e9172542548e91317a6784a8679661c45d91723619c33c9714e5f85394f14254ca388b8eb2ac60d430eb22e5d87597e1763883c8a50ea3cc4a99e1d65742d87129e919621222545e8a5142264c683f94e31a918b122e46ca39294bcef0c10c152c4187117a45c59cb71334bcb284d97607f2ecdb0631665f88b90b11a4e46d8bf29cc7)
(br 141
(k 8 22 0x10b0fe0bf29d2f15518e9b8b114253423e8caba1622853509714e3e86da6642428c5f8632de1fcbb852c9715c9ba8610e6589914d26a4bd1709d85fa8ea191753c50c94a4657491a5e30c0ce97a961825f8b118325ca38a7a561869b8958b317e60cba9232722550912f12630c4f0a331c4dc9594e18e318918b112e8b8bb1171766596e0ba21c4c8ab96e22c5d5170bf29c53d1d2162ae174978910ea18ca68c752c2fc8b97612e9b83054f10e4bc5086b1261c45b8bf1765883ccb30c64749786b16e44c3131a19521c5ba467785389717e4d46d9652662ec518c70ef2dc60d171654646592320c4dc5b9152fe42c9489191e31ca683115d264848c328e32c8b9332865949b)
(br 132
(k 7 21 0x4ac9b88aa525b42fd552ca574a6943272504b18bb266216a385ba464c42fceb08d0db2ce4f86d14311e3c8388fa0bf1c4a515128420d0b0ea264284cf04692e10e3e88f14231c4a8bb17e5b81c4bf19e2642650b2451f04f8b712a468910bb2944c8a10b72ad170598ab52c4b89519e1fc6387109f2dc15cbb1292fcef11716e31ca7)
(k 9 34 0x30ceb1224dcef18e5a448d5731a58c30d511654a4ae8919320779569c8c7142474a88b322c468a5a861169a8aba6229e0ce2940ce388ef12652c7d0392cd39122176508599820c255c5289f2651f044cbb3bcf302951f2ec779672b658c30cc725253cba8991fc296558429669584988f42c30c30c5d460a72334488932ca2ca6389ca9e32ceb0c358c4fa5e11328e55a4a1862f22564a46584f52c598ab1362f24a897a1627c25491a9e13e5f823d2f216a88918fe758bb26e5b85b84ac898bd1562946689b26479a725184948f8932cc619311364749a9a72ca32c5192b28e2ac8988f97e4b85b8779161f42dcf31362ac3bd232764bc8987f33c52ca722e2da0a3166285572c61dc2a86333c0be3ac9919e154348952dc2dc758c20aa608228488c26388585998e6184a91f1969b85e9372ec47cf3046a3e544a48c30c22acbf12f1864dc8589148c23c1fd2f16e538538b726c4c45d92f0b731c4c49b0c75bc2dd6305f96e9285b8c212e5585db322644bceb0ab1364bc75a5229c1056d45d150c319a58827c9494d106284588ab13644c2d86726a32d170898db45ca8883136334508e21174dc9a9435bca789d89888529a8ba3e5d447d2f0bf2444c89a98205347ca329625248ca791f27644d6712326e53ca891316647c9d9430668b31fc9b33c2fd470b304fa3e2aca39132fc8b85fa6a26ca19d611326e5d8830c31c43a93529e2445f8bd24a1842eca119e13e2983a8cf2fa13e8ba5e1b633ca30c32cc6098e28e18641a560528fe20c6694b26a5f8c314226c264a33cc59c9893729d33)))))
(br 99
(br 138
(k 8 28 0xa70ea4944984f8a61251250b2e218c9485105f33c348871072f45f4910a32ac5785d96e21646c438c22164943090a1392ca8395523a4c48d9422866186f4db2f60db504bb26246c94a2e276a78b305793650c494359660c62e835a160a12cccd1b616e4a88589530c47d7312720c1428395615e5f88b86d0ba21c4a8c315619c428db2ec2fc6d89129e21c2e97a7585585f90a6082cccf43c2fc4d92b2ea59c9794b12212b3acaf11e23e2ec959662f6618999463044acb70a31672cd0b0bb21626c61a3617e284ab88fa6654c9594929e304679414e4e7)
(k 9 25 0xbf16d25e75839d1f2cc6185d9b60c34ccaf21e11f4e4ef0bb17436c7799e2da8c82fd8b2ea554ce8cd1664d849ca11363bd0706da36538758bb2dc5049392f33e2566791314f5b41fca71271744ac9b2c25f41b64955f25e28c5980991a26c898508aa1363591b1834c53312b2dc5b4679de01853339d3914b22c4d51701fd1f3ac938ab176a796109309347c3196124e2dc89a0e2f6be85da4a2727790f13922613544d4f23e21e5994133c41ca70b3175b514126624c5052b21e44cb085d2924c48d850a6a53453a8e3a8175a10a10b31423a8469361452514e464aa82ea9250c4989542c4f817e5da8e2827594b27643c518c114e41c6d85f844d3f1ce5d8499662bc3acab14633c30d0f14e17626a89a0e22646c618af9d660a660bb24e554a188729659c8497b11ea38eb26243c8d9de16624c36cbb0aa25c5787588b0e74cc184db07241c4a91a0c42bc5d08d0fe5283a94611660836c438fe1425da4a0794949f08f1662bc4f8551463bcaa8bf08f4c50911b2dc0eb4e43913e6189d89aa363bca70690fe36c2a8c10a74647788716e13e618cf1351f048a4a50443d191d62668388ea7e21e8f8a1a12266898d3a361413ac83a4e1275255504f94229c28ccd4d50b5e4db2562344b836c714cc518872821464580e43f30c30ceb0db2443189b093122578424db41c28cab09123e608518bb2dc30d0f08fa0e4649385113e30c558c121e538a19532665743489308f27c8f80d96e554898a48c65c45051923a1b69a853942294284ab18685867cbb15f4ccba94b25e44c878294508ea57d0b0eb30c39d4d10e2acb08a751c0ea8589b286294499130db09b4cc7390b2eca089c91613428c3f9561425b90f33d650c317613e126578cd0f239c4591e11e518ab11325e494998e733214aa69351465980d0720e21fc830e724a24c8b91926a28c558ef2fc2349789b4ac3ac4d9172f45385299e36d29))
(br 85
(k 9 40 0x49d0b22a58c5792911e1222169988329611e4a83391e41c9295b1961fc9ba162bc4b94725231894897424278930b3a16518165334d41fcbf0630631f51304889f25659d0b45418c3502444b9963e83e90a1dc3a88b25228c8a8aa2929c820c33a16358478691165884ad131624d99e10742d9d0cf45c41c3f93724a4e45394b07d2ec8a8af14145c4592914622e4c8bd16222e479b605342c5191d26a52c28d3928e45433c52932216358679262c436c478a31260a63391521251c36c7f2ec4dc8b0cf26c4383e8991822144791517622caf0cf29c36d1728442c12a2c4b391342c458cd27258c49d4b2e64a43589b33cb30bf04799693a360cf0ee20c358b31969988511621c4b91b17e49c5391728e8c8458971462845784597646c8b8bf1822f4b70245172324792f1469882987d09b29c9585b24a22c9392914613622c5f95e1624b8990bb24e5b85b87f1332fc5da2a24e594cb1232662c49312717632c4995f16244c35a160a115e2c43f88f0d63b858aa612e9588a9b624a4d5171462264ca0e216454b33cc2fc5898622629e8b91b12a49c304528a311e5f88992e17e4a4b7098a2e4d897a1624e57ca38b71152848e89f08f12a8581d50b5449a85289a19a25c7d0a097909f2852726a23c8b9092ec244b141c25e8592926644c4f8b12cceb03ad510ee588c316e2643687d10a2962c4cf07f2ec2ae678bb4e448d8d0b14a444c9312946c2c45da16272272898d6272304588b71e61ac8d842a525f851c94a4e46c4290e2722ba859472529783ac4793742c438a724e46c3f8c30722bc5d8bf424ef)
(br 71
(br 148
(k 9 26 0xc25d8128ea33c24ca514e1442648b19a1262ae589711510a55c44592722675858a4a0e709246a2a26c6582e9b616e1d64993233c2367794e09b48ca306142c2726611a1165883306121c2bd3314616c2c44d12e075264468d608415eaa96517e21c6d88b13e33c7d08d0c405a4685f1161f46d0cf14425c4684d18728c2c87d33a2647914c11a8989f2362261e4518a542cbd01c4af07126c259550af22c2ecc30625885f89a0af04f15e389620c42c4790963a83ccbf16409e3ac8d33426c578b709a3582694e1b436c4687126436c4d8bb17e2cc858fa2165e8578a219e2bc5f94a3f8af88d9d64cca88cb2f622ea1865a4e49425c93a262665249394e19628d0b19e07936cbd08b9d6528ef4bc38b023098522a14d1d51712621c269622dc4cd7914d5244f8a321230c124a519a584188590a21b49287a2362949989f17a28cbe9271764fc66a3205f8b252c4948b88b97e21ca58ba0da2dd7106b13c2ec212ce17642c710be9d65552f05d1267387782997642c790bb04624ccd2346d88b19e1f485)
(br 183
(br 138
(k 8 23 0x33460842c9b25c658c310b27c1860dd3328c494999421ce42d550f34e439c85a5e14219e8591b1969187395e16e8f865a2e0f333c5794f0f324c2ba85946839510ea4e43c97b1c44690b2ba2144a91b1464244f8bd14e30c489b61e623e5397116e2bc3481a93230436c910c342c3cca119ebc88b9070af36c738cf0d22c87391729e32c6786d8fe49ca190f4c41640ec2289783895e308c32c449d0b143214234930af4e445c9507753c6586693e11a2bc30c5928c4248b88b962508af897126334990b1244eb)
(k 9 30 0x14c3186b08b1321a42892a4cc338a30ba1865285f8f217e488a10992bc304578b729c27c858b715e21c538c10ba5d81f4b714228c528af0952ec27cc12da1261fca194721e1762890b0c63cca49862162ec7390721e5245094f24e4683e9220a53cca70a091a29c60a4aa8819c91062124044590da2343897a0468b23f8bb13e18c5385d90e5c44989399e14a8c8089820845086d05d245790348f330c3692f22e1e46d89b10e1264f8b714e2f42881248d0f21642883d2321a42f8b72ba5d8cd0428f232cc10a72442145299e1460f21245391a244678c15944d0af28641c9395128e3cc8d83f90f2fc234cd0af55c7785fa2632c5b89713625e30d0b0f21b65085399e1472bc2f90b13611a348c31963bc2888719e22e538b72325d831922308798db0cb13147c3595e23e1e4438cd282464a389517e17e518cb2ec126578c60af3acc10cb0af36c3c97a2ae4d83ccbb23e5b8b3891a2677825cc125e44c518a117636d0b0bb0872dc4586d97e174518790b733455c9914e678ea2669f8e722e3049b92f246674d4965114b68531de266a684ccf31412165da4e16e879130e71de8d85788b09745c518b73ac66491133292674b69b601d524488574f31d66c45b93f21e55c67aca45c929232ea3345298d1476042ec4d1842448faaa0f349c8786313e24c518a09d60c48f94b0a6332488db33a2346092f14a25489aa229a47c4386321624a9989792521e4cc4fcef13c2d299ada61830833c8b1362ec8593f49c6d88f986186a588fa362be878cc9570cf14d36c6683a29ab683595e07513c5782230c0754114a182174618a50d4244954cd7906d95e33c524c329c30c4d9431b62ec2baaf9752f6244879274cca3a620af4cc2287131245caa8458ef4c4a889f14a1b646ca7284b1))
(k 9 31 0x11709fa2e28e5d95e1765faf61765b86b0bb5942ed6b07f5d4f329629c4988f9b60bb47ca386322624c48a9e1de4f82ed1322e84861a724bc3cc6da0e10736ca306b06b50d0f0db48c1ac518ef16e85845cf30db47c838c116659c97a6621e2dc9c90913e48c5f90b22c37e4bca4a2a5049c89f2462fe9994f12313e534a794b272b9891926464898a49762669f883a1624e77891a6222a8b9d60b349c8791724629a3ccaea6622aa78ef12f50c464db0bf47c47c8389197e3ac26d3929e4c48c94328c47c8b0619624554711f0631b69994e2a28989193328e3bd0b39c30ea88858ef2269798d2920cf2cc5b907176634b99632a65ec4f8c3a26196979571de9389394721655c77a860b717e938cb1766044bd8d21228cab8c31b6b28a88c69572f6938a34642bc9312f1de4fca69431227589f94728624c668af17e41ca68ef43c24e5da2e21e33d31041a1649ca686b26251c618eb1473cc59caf0f329c1e63f83f99e1e64a92f41c53498a2e19687a66b08458898c3196266538658b742ce711525c33d070b13bc28e8388d23247c9897333e30c938ef2ec2ec7791320e47c5f91722a9f852d0b16241c9992f09f28d0f0b1a7230c30c53a1e2dc4b8489332722f52714b4fc0e258841d332a249c339391164643e88526c1dca110e1b4518bd14e5d86193f44c122538bb32cf308a98629a898f30a618c41d4b2da0e267879a724644d90b0a597b454619462624885189f19e42c4d8631ce0a657a66226459b69b82451f06d93747ca493f22a799470561c44d89311921c4b87591530c318988eb45c2ed2729a23e29c4292322a2ecb39172ae50c9796e2624dc4d85d25e50ca49232664650f13944c49c5b99619643c524f31d68585b8cb18930c898a517e26e4ccb111917429c8c90928c4cc48a862669185b8b126c2c48fa4e1623050b39c48c9c94d3bd1b)))
(br 141
(br 43
(k 8 22 0x29c53c5b9370b747c29cbf0bf4cc5350f03f96e2c4c312736cf325e14f43c5b9962b653c879471964a49aa2e24e4dca4a461171426da8617e36c3f85388b22a32d3724e9c8594db1862ec8722618622a5b865abe23e8789b22e14a9385ba167587590b0a58bf25e60ca98eb226aaa5217e5d845cbb22618c7592f10e24c5b962216488aea4643cc69de1761361765fa724ac9785b8d644c2dcafa3e1322dc610c32269985e4a14d44e45b89b11643c4b94e6344ccb124e17e418bf30c1d4990b71ac4585fa6a16e5088f8bf1f42dc0d88729c4fcaf841a864dc518c60c68984684255f2861893614630c998991162e88f87d2662fc5d85194a22c509472263053907d1092ed2759447c4d9de1d647c4d93742c2dc4d8a722e1745d93322619a2ecbf099214264c34a42fc1fcbb22a4fc8792f10e49c77891266918518c30bf2ec458c132ce7)
(k 9 31 0x6d2b61ac5b88329ca302ecf329c7f0a72fc4584598651ca1a3e0fe2dd270a74fc3345fa1e11f3cc9100f9b61b65fa660fe9789705d16956ca398d28626c9990f29a4d46189745c2cc3690f1b6244a18c348c898598db1861625b9173ac2cc3f8eb21e2445d9de0a336c5f9960519762fd791362661847f2561462843089c97625c4590f29c1343131a06d29c338eb21e0863f8bb0a52fc47c950528c2ca8518ba26c8985b8bb51d651330afacaa18b71163bc29d3507121c6d54722e58860cbb28e9185d95d29abe83f8a332c2dc30ca31d626c5944d8851fc1fd2732a57428d231968a8538b10da3ac9c85d13613611a538db1964cc618630525182dca72641b45f84d65442899a26949ce16e47c26c4a9e63063ad1713216e2fcef08b8ef2fca793b28e48c8e86d106284618b72ec3bc5892322e30c8a88528ea585faea1152cd2f0c344c23a4d4ef12a2ec87a1608526ccd059a1616e1e65fa3e17e9785396248ca18bb2265185b99614e6a4a32ba53c308750a249c458bf0d2164989190d614e4a87d0a32c40eca129a8f93f0a745c979231963343888536c28c5386b13230c3e4b72ba26c43947042abeaa88b0b714a939231156244551d08b32c778aea322aa85851ca726642cca91729a9a8798630d6264a686118617e428a503896e3aa72116216278ce0849364cc53aca0bad38852fa14660d5505d6642555d13148c2625f94a6248c9350a317e36d390b119a5085f9de1152fc469965d8518b107f10e22c41936264086518b11961b45d96e13242818ca31352939c49))
(br 148
(k 9 31 0x3fa621fc7123e12e418cb0a216426c7d0f21624983c96608d44c9f0cb4bc36827c712f424c3f9322962fca72ce29659c8b9160a61644c8b13342bc4f9460750bf19a469361764187994e24651875a3e59c9785f89944c2fccb08d0f34548483926a18c9c8539324cc9196615e2ec8f8b149ce707911644c8b83f9321f43189f17a6788493f0b622c9387f1d64dc9793319a1c4334cf33e19a5da160fa23e468af049d4b2cceb26e2ec3cc9b0eb2c42c4a710b32c33d670f32fc2c44c86d11629c5184d95e1063f895a5e32c5f9ce5b85e8bb22e17cb38b11462cc9892714e24e6794a0fa4e48588b26e4543c8bb1461e65391713e32c1e8bf0aa22e5298617e0b339c918bf03a95e5445344c554b116e0bd5eca79390eb15e48c5317b534528cf52c3ac3f8b14941f43d11329648c52c5f8930fe75891ace3cc9cae21251ad2f3bc1172c4970f320c28d5315e59453825cb122cb892f07127c498872161b4618cb36c6b45d86108d0b2578c30a21e41747d155294264cf1b642822cb393230c858778f329c0739864bc43859594928832c24c94d19e1e45999a1c41fcbf0e732c5e857a2608f94e4c8f317e1c4418b336c26ceb03e88b14e5f8ef11744c8584d96633c618db16e5d83cc998cb1fc1b4419ce1c43388f8d62f4b392f22616e85865a961326d8265392964cc6592f17e29c7508f91a14e5f90b0d62f479085a664e4cf28c17b30651c8c9132fcf31de45c6194d1324d43cc8b0999e6a583f94659c5945f99e4bc3bd0b29442c214b71362fc5e9470bf4dc26d2708d45c5e4cf0595451505d11a0c6119132164bc1fcdb1313bc8f844cbb06a4bc8594a136358cf0a329c47c870cd14e5986696e1d629c17ca52d228c8b2c449)
(k 8 26 0x66a1652c3596713e54ca18bf12356c9c885a2630c9791f11f28c29d150bb2bc1b4a995f2c25349a88b0fe56c79a2e29644d090bf18632c8b8a122a53c4f97b20e2bc95a1e1b649d31087887a9679a8e0b12dc4e4bb24e2bc979de27e2be45c918c314a5eca89132fc4e49f2ce36c2652714247c57a661232c4798c325622c3e87994e45c4cd1311532c778658a314e85856d3f22a14612d330b149c48c5f09b2bc48d2b0a099a858519b622e6189f92715e54461a8617e49cef2ec454938a72168f9ce30652c5b9330cb116798af12714228cbb051a163cc630970d6ba893893a6273852ca347c28c8fa5e1964cc4fa0e26250cdb098a668b83e8c59e69585b4551752da79a4612e1ac8b93f26a89853cbb3bccf)))))))
(br 96
(br 140
(br 93
(k 6 15 0x15a3cc5b8bd26a4745181de5197a3347d0854042483a92a59422eae96d24a475590ab2fc0a2559ce0e72149f)
(br 128
(k 7 25 0x16e16e46ca595d2646393b15a5444883c89917465821d0f2f412a5b96d1963a85ea6e21e4e5350b72ac8991719516e12e2550f0b72da5d5271271b442c910f232a638bf22e7182dd0b0b727cba90a1f4ab18e25c4a82d10e264518b71265944583e87516632c9599918e17e998ad4e42b445051a662645d13930c8b8aeab208f1569388b18642c8b9231265657d13929c31c93a1e0a69f844cab21630d370914d4e7)
(k 9 29 0x12628cbf44c3e9172ac6189f15d20419a559316342ad510ab59446c3d2862cc93a6609a2488716e73842a6e13124e4e44cd3716d24ebc85e5332a2564878a312e7394e0d42ac5922622ec58b328679870c5045384c99a998b72a225ce724e2fc8989b23c4cc5197a3bc11322e18ca593b24c878bd4ccc713321e3bc4d897a365d4bc8a30fe0af4cccd16e2fcd706b85194e73846ca313e5b8af0ae902286a884d19a52cc314f09c946798ea1169183a96617e0a73cca78b739ca193b25616e6b9232964fc8b8af5bc2623cd1b27648ca58b513e45c578b31ae4987389f1de63824ca094334256c5198d2a227cc311714e24ce73ac2728d8b79d64783cca316623ca58c72f51f08f1de07590222d5314625c6593739c5e8b312f35c2f4b289f9ce8d8a89593cc0728d9511de1ac9f9860d721487a661ce46ccd1352f24ccab099aba4fc879a10998722dd6f0a222c4ec4d12e29c5e98e26a3cc9d94328e24c5b50f27e1565e98d2ca4cc978670bd31c3bcc30c314e1353752d0b1790858453ac4d89314e2f45196517e25d4b15d47c6394726e5444950f123474216264bc96517e3ac43a96334428975ac2ca5443a96ea082e8cb22c16412a5b8a32d644c438ab264458c710a1e53922e4cc1510e44990e0bac19130fa1e4458c711e26c21c7594e25c12e57aca0eb594b70391668d853902102c68bca661391f4bd11f25e4cc4b8c74ec8b85e8851341d697897a66559860815441d647847a5e214578978950ea2f4578871fc639252dc2bd130b74743ca4e15e2fc778a70fa5444a84d10a4ac9d9232621869c9412ba17e4e51f0bf4cc3bc8faea2a214e99ab21868991711315e47c8782117a475273cce3)))
(br 76
(br 113
(k 8 27 0x938a724a4ac9c81ba363ac4583f11e2869195302b9e64043a9370955641acb112e0d64d95e14b4d4930aa94e3f893ace0f318c4d99a21e46ca3058a4e9d877858a4e564a1857a462152f079a1e48c4b90132c10e778b147c29c5ea2e19a3cc759170fa1b44287f2ac12f1fc499472bc3188717a22c809332361de21c47a1e1de538830f23345589b22e0878f2158952361a4ab87710e4dcae91723e5888b87f25cc302ea1e0ef2cc4bc8f2c47996502b48cab818d0f49c3bc391592844d9411274dc23d1f0f31fc1e64b8a728c29ccb0ef2ad0b03901592a1aceb1414540830ec9509291e35a4e25c4bc4bc7f46c4dc18d272f28088d9620da3ad5513922a25eaa93728c47c428eb23a2c49291712e4dd690eb0752f22154b2f62c4b19571150dc2bcf321625c8bab25b849c9b9573cc7593319645c4b8c321646d13)
(br 141
(k 8 22 0x3ac43c23cb747c939131362cc2d4ef15632c44cf30c36a44dd8d48c9a94731a6a49d84dad216b5a53706b2ba1c87393552c2dc8517949c4fccd25e85873a660b350da516909aa3e24aaa13542d1d0ae9ae80877a2a17a1ce588b792729c32d0f0e71ae4b84b8e728c42873a962164dcf319a156998538a34542466b8a32de4ac9b933126214668ab19652c7991526c2cc588279d61ae739dea4810e3f8ab23e738b317a0a339cef13614e9387596e0ea4582552740539)
(k 9 34 0x16e22613f11f3ad791795045795507551c97885a9258842c879626b8b78971fc498b49591364bca4aca47824d0b0e4564c888f29c4fc8988b14656429ce756cbe85889389b0ca284a58b315e7580ad271662bca187f1467393510a24e1ca6624e0eb48ccc88b22e49c53861a5eb79a540452c6198b28e24e5b83f9165ac4d8ef4e41832bea4a5e48c4594b27e504a692522645c4d89f15e6584d880a1641c1289711624c519132b22926593916e3ac1c97a0e71d4f30a70619de41c7993b23a4cc9394905d29d5312e2bc9c92b16632d15039ccb49c9592314d45c24ca31134bc5e50709b674b39350eb1e65b84ac83a664545194b0fa26c9787396e8588598610b28c3cce72b65348b93b26a51c4d91324e7787790721619c7594e2ce5885f43387d272738c319622c778b72cc24c858808ef44c91842c2669394116641ce71de2028a8ea2d46696226c3acb710b30c44c7d12719a6591e1261d6859472ca938aeb321048392b2ce2841fc6b0fa58c458391272bc49d572d22166695923a24c539ce28c09e858632ba16cac8a312645ccb13601dce718d2752c404b71de10b39c0d692a56474165411668a88391325e3bd390eb1de42c73986c595626621614e73aca25c8b93f07543caa94310f2d442cb296e11e458af039c8b42cd70a0a16ad828c7f0b714685a3e216216b295f15e1e65bb1a2f435c559622725249b04b9ae14e47c4b9a10fa634a49e644c47ce710a618878879624e4939de11629c42c939562f42489b284256146659ce1de6192f167504a191f14341caa8a10779869c8a096e45c5550f4544e48997522a2ac525272aa41c8b89c91626c9f89721e27eb893540537)))
(br 156
(k 9 23 0x4785a8f21261764f88d9661de558e31462e8288b51541fc5589322a29c4295a2364a8208ef1d64a91d025534b2855164168b50e74042141905d1e43cc9d91b1c64c48997911e404c1a866186189f0fe22ca88ab03224ca081c8b29a83c82145122a0648e95126a5c479b6a0e41e46d05a1f43288a18e38c9b0b2a820b45a8ab0120644047d3221149a96e0a31165b8ab09339c8a89f0ab18e538738f218e072558e326a9982d0b71947503e91d6149a97529a5b463b322ea3286b92728e47c8d8c735aae89792718e41d331510caa08b20b44f89b14e22c5a830c798934548e9332da57c6b85726a49c328c711627c5a8f25e83184f8c71351e6534c31e4a883697a1ce1de459560c64a83110115a208b70a417a558639260b46b89b03f8ea2ac5785b90a35c6388f19a2543682d0eb39ca70f317a2c80d16a0a43e88b2842ba22a175b526a6188f03a8a649ce70ab22c1d45f96e09457422c751c6454ba9354044042d09a136b28aa8fa0e71fc1b4b726e09e718c711e156998ef1360e41d51519a1545696b13327ca102fc3ea3e3f9531562dc9b89b2d42dc8a89f19469)
(br 164
(br 36
(k 9 24 0x46c2d4538af30c7184d0ea14e0aa438e30a722c738af0e70af30c758e317d2cc838798ea2366b92a0ee194a309b1ae14e518b50e99ce4a8af20e4188314c1e8870b62ec928739161e45eca38e317e1dc650770dc18cc31361360f4b523cb108f0b52161c65388f30c1a8f30ea4d45104d98610e8d93508723c7d0618a314e8098e03191e738e32463cc2e88714632c6183aa1631c2889b2ac11e0825585994622aa984d23635c2a8718a71e46183b96a4dcb10fa144ef00fe8085385d2ea6190e154c291d254558f309a1d4668da0b50bb0ea8d811166174b115e0b12d4799160ba7185904789b0ba38c2f84395e5888b194368511142c428219c750aa2ec1b90f0b60142281d186478589e61ce3f8589ae3348a83e8d70ba32c798e721c6386d1a43cc29cb51d61de5d875a022bc3187507d1de2bc4d93328c1f4d70458d71f44d92121e8d83c89b916588e311b26e5bca39012662ec938af1ae18c48ce307d30c8391e31cbd)
(br 60
(k 9 25 0xc6539621c66185690e41c48cd711539c28831e568d24781a48f0a229d250da11410e4796a14b2d44d8e326a49824c8f1f424c2c4bd0a73bcb285a8fe126808a19c6162518ae0fe2cc42ca724e4a85e84dcc3174878bd286244e30e35ec5f92320e12e7386b0a32d429c26cc323c2f619cb326e51c8a90e588488fa2144a8ca136186498250a653c9288b1222545193314e25c428bd31c23c1c65187192e12228ca714f4dc166538ba09a458539ae06ab2851a46588cb12a24c638851d45d831c5a9ce2f4588b327c35c718a711e1a429c8705712323c7189714e60c4a8a596a4bc35d6530c21d0112f57c0b129d0b2664944a8ea1de43c7593e21e6589892b2164dc999350a75944389f3cc38c2d4b11e64d44f8972ba214af8bb24c1268d8999c623cbf0bb08f4dd0708089e6388d8951622969993718609315cbb08f27c4dd010c3126639ce2024cc11e5893e21c43c59d0b2f64dc998bb19648c5f9c615a6388512a1f45352549d9910b1e625447823ce71d425cc30f31442b4bb17a2364ec959072423bc9f84792321e54d3326a26627c77a4e20e46d4b0d74dc4cd651333cc0564b83192223c30c551261de5193319a2ece32c425c3a98e1d614e13e6ba164ac42ce72be16235d2712710e65873a6a1ae39d070b10a749ce340413e479011d6236798931961e6718c726d7d)
(k 8 36 0xca4a93712e6187190e57c558150932443a82124e4d41151fcab1862ec5992539c31c4bcab1ce0618c65989321c5da1618642ca388f17e39cc6848a2a778498951c61d44792510e518289152661b44788524a084ad042986228550588ea0b321650cb10d6334a39650b12fc2ac5d18e1225f49f1ae32c5d91612e27cf30338c717e15a661624d82e8cd24c244ab28657cc195920ecc8d727e4848791b07631c799011264542c8cd10625c4d86515414c1d4f321422c290b10ca32c1d89b11442c6d09110a568328b110b16632c779212aca396a1de194c310b0ea23c808fa3484547f28e41c659011d635c3bc7595e0fa998c70a32ec7186b1252b4bd07197e3ac9f90f085962404e71e621ca1893026a162fc8085d19a598d719630c9991518e1b45685526a26c2d)))
(br 172
(k 9 24 0x7f2a6a188f0ea2be5e8a19d645443c589c620e2fc18658a2e4d8204b122a21e2fce310e24c1fca73cc18ca992b0c75344053725e196838752763cc50a160e30c34ad4b0eb4ec9784aa8614e9f8588a594e4bcae84112a285470e32fc4550b08f39c54c9f17953423c4f9760ea2c53707531cef0eb1162168793f0ab0ea38c2acc74cc39c57a2a32c2dc0fe4045122a2ac9f95e44c43c8598e45c454e730c23c1d4ab1c632c599760909152543a94f22e71845a162fc738bb31a2acef045c932ac5b84acaf22e2cc999c64dcb29e616622e43ce30b74dc38cc706b15e2ec479ce07f2ac578b712a618cb25c1443a8f21de15e8a83e92e3cc758559965e83bce326e18c4b90712a42c758bf18e39c3bc718e71d60a5956534879de39d0b03e9567990221e24c8b0812dc114998bf1ce2dcbb0c3404a30a99763ac9b90b0ab3cc8085e95121621c498b738c42d651ce22ca11640724285b92f38c4b842a2e1f4779372ca1b4454b745c898b30b71144dd0b27e2fc2ad330ca27e3e8cb1d445422a42a6630c3e8ef0da4dce711618639c790ab08f1fc2b8932ca1363e8eb1964cc5f88b2040f4b50928ea6d43e93319a32c7385d0da634458c32ca1e43284a2161b43a89b17e07d4cc930cd38c3389091617e4f8b30821e44d08a96e26e798c316639c4d82ad075e498847a7e1e4b284d2ec38c10aa187d39c858c34042ac2794b04d26c23c27cbf0ef30c7908124c0ca878e723a41c9792b22a4fcbe90b25c4fcbb0ab10426c559572164842ed334dc1748a87540420443d25334204b52c469)
(br 168
(k 0 0 0x0)
(br 36
(k 7 29 0x123534ae9ae38c9b8718d72424785398e32c574bf0aa94e4758918ca73ccaf93b0cd45c939231964bc638bf4c422c750458bf5e46388f2cc30c439ce17e3bcbb0810ea31c328e3236574a3082284790c3454a09a915e04d23cab0791f42624092a1645e8b7)
(k 9 27 0xe3071a627990b29a1625d8d71961629189396a16a32871a661264791511b1f42ba718d74944f85345d95d15d3bc21ce30a73cc53499b1a5d4b695524214e9a9621de3cc759252ba4c4a690b0b1334518852048aaa631c21ea685d9de5b45353f276574aa9210974d43bc75aa644c29aa99353cc14e318879e647ce308f0ce35c8a8e317627d230ad1625345a8cb1ae24a9d89faca4544d877a464048730c1fc5a93514e1f4459271531945350b07f23c8a8afa4a27c4cc92849a16638a186322a204c305710230c639de05aa7e49d1f0fa23c9191524a2ec871352ca534f314b484e7035c27ca5947262a99622fc8a87f14e479650e74d4658f316529a4cc4289514232c8a8538b14d51b13326a41c8a8bf1ae32d6d07f13e6385da421e618c4792615d29c478c710e2144a8a122a5b4909c63a91b11626cb10ca5d4ae96d05723ca784d90e29a1d49313e32c50cba97a41c26ea69de0aa4dc4dc9f13692823c61a9a15c534bd2565950b0d714d42c4da3a186aa85d8eb17a30ca59bd1835948390b2665ec4f95d19a17a65a6a1372f418615c8b9551de2f51b1743288e95d2f21ac4f95519a5eca1962798458618ba494998a717a638a785893517a8791b14b162b28cb2aa718498790ea31c3f8718ab11e52c77a2e2ec176478499c635c7589991724414cab2c416235d171ce3bcaa91d16642d1b0ef12e194c307182e8ca24c658f221c4f8619e6474aa9411564d80ea2ac4d07f1747782924443c971361946589f1764587189f2dc2ca4c45b83d282cc8da35a5d4c689732226c4f84f8820a61488791619439d011991745343aafa30c8e85d875504aa90a1e611e2ac63875a2e2ece723622c31d6516e5089a8751f4690752f62843691716e0bb2849f28230c1882e90a1795045917a53caa8cb09f644568950fa2822698d48569))))))))
(br 88
(br 124
(br 113
(k 7 18 0xbf1869092e29c494bb1212628b82eaa209f22cbd0bd0714dcaf12217a5185e9514cc2fcab0c61212bd2f0999251c44582fd134d45b8912ba6788b88b99e4d90b09919c45931202544a199e2fc264928b9a9e6c51f26e1225384c4af23e998438af48c48cb99762ae2ecb70baa624cca193b2da5351713548527)
(br 115
(k 9 27 0xa892723ca599e4d45390108f30c8b889a5e4c4aa85aa8651c4cc9a867a4e22e4d88b25e55498ade2662ac8b94d1335bc30c6b0ab4bc9890166450d3f167186554509313324045a9b611e29635a3e23e334b70c315b1164ac9d43c24a4ea4615618493966107284a194719a30c36d6f2462cc8b91f2aa4c4bb0bb0b34ac6190f22e48ca19ae28636c89889a4e48ca595526224e4797e1351563f8950c241c478a729653c19a7995e44c1569091610222cbf14349c4fc9596e2cc26c8ba4627e17ea191f1422ccbb11f25648cd711f26629c9194f16a2bc5d8c3132404a69b6a98618af0999863f8bd9161464c86694e0c45ac9f14d2668b92529e0c25a86196e1b6278ab94b2fc48523133262284ab12335c4046685a97e50c3392549c4fcad8ab28e54480b029b88f84ccbb36c4b8a713623e5b89aa8e19caa8286a69311161dca38f30712dc40aca554c48871564d42b44788b1021dcc88a713651c799bd3122e9860b730c359a531249caa9492d426d1708b13547cbf1492ce4dcb793348c48c4d45d4851b)
(k 9 28 0x1761564e89b24a1ac9b95d0ab2645388b1074eca58b7044d2712e5584797628cb39370d626e8784f92525653c45a8685887887a86618959874c426c87a2e2264cc44d3548418687a3e1322acb3123091a2e5d89916e1fca88a70930938a6264ab42c1fc6511720423d0f0ab25c908a190b2662ac9191730c4cc478a713e494908bb28c20461a3e2ccd711310b4ac8f92516a20c538af17e10b25662c1594b11e61a1e51c5b92f0d745c9d8930c354c839234fc8d88384995a4c49592f246194ae89921626e3389ba7e29c1165faa612e22c8f0b52bc19cab14609d22c5597624292898a02055c9d5f49b93133c5391f2e652c919534cc42cc304aa3e2fc3395f0fe116a783fa7e25c2d52710b4bc47cbb1564cd1b10b26e6b9b627e50d273221864b93a45c2750f23e2de518a394e2bc45c679760a42084e9420bb2749093336c49c2a293933296b792124656c9d92b3226a4148412b26691d067a4ea4861aaa2a25986195605533c51d172aa1dc50c998990e255caa93f0c252d072764ac8f86510629c1c4c31222cc8795b2f453ca19512b6594ab9491512748793b14e45c8e9992fc98836ca889907f30c9d8af08f2ed3f25622e9984094e27636c9288b41c2554b21607f33412a4e21e17e4d9072962a2c38a12165e893956a989f8d295123e2553324644cab94b30e53c8b8b510f10f4fc2d46524a4ac8b96d30c4586194e27e6d823d492a29389f86124e09733c9b2f455864d0f2a25f85447148427c33cb529e48caa8ab285371370b357ca68bb1316242ed1727622e938c8a1614e9991d46cf3)))
(br 148
(br 60
(k 9 33 0x1170be264db0bf1b64e8e7067a2e2269283f96a46c8589913e4d85f9332cc4ec930974ac1fc5b09928c4eceb092a2e24a7990b1ce21c2d8eb25e2cc4f07129a1d649c8f24a2349a82315a42c5192b22c28c8a9210ad2fc44c7986730a5644789929a8b9251d677825cf311528c998eb16a5387588722e19e4591511714e6d93316a2fc9297a05f29c49ccf13224e8b89f07597e28c478b313236c2f92e17e3492f24a26c999c617e2b4478b299e28cd71431320e91ebd94d2ca294468610aa1c47f0924cc5689880a00a3393b31216c7794b2aa26650c958a71ae5948991f28c45c99a420a528d2316513c1ce3090b1ae624aa9212d439c5a96517b3bceb0ad12e458296caaca55455451a3e2ca278a6afa2866b825cc397d35ea1b1221c50d2322a51c978a746c12e22d7b14e28c278ef0629a98624e22a0fe102619273cc9b09b24c4388b93e1e62d83f8c611e4591b0c33ac594e30db57c8f84791a053499312404bc936759ae32247c92a1619e9a83ad271364d4858e329c49cb30478fe2048d88b26a42cad33404945c6d89750c36d5f0a61e65a86b9d61ae858e713a1e645c4e88718642c6d8971ce118e322647c45c279de22c42c718db07139c4b91f1862d477a361ae45c8f85a97e9084fa6a12e598298b310623d270618758a68a9460d72164d53329e0fe5a9250a530c33d5f06b39c3bce311725c2b83f93e0aa2d4db13a0491c44789d1c61a42b88589e4d4870d728c2d4998be16a14c3086919a1d41c45d13a28c831152665988d84924225c52916ab82be3897b31242c8a94f23e5549a857644458e31b6334a49592422cd2b06b8e21865197a13a1367388712525c678999661de5e83f91622e494d72b4bb)
(br 76
(k 8 27 0xd66686b91b18446c3394e09429c4691e1ae1fc310cd2b435cab01accd1c6555912f222c8d88722ab484185d1de17a2d85f15619c458922742aa308a710625c8a8b52dc2bc5a4d71b617a4b89d24a4546507588711e26cbd1165985984796a564b48a715a26c8a83584d8c247c898e314e2dc4388b3341563f91516616d330612741564b8ca0ab1fca315e10e2bc5188b52ccf0ad09711613c5688733c22c9d1272cc8d8650cd35c35ceb1362d4692de35cada9a2922cd7b0d63345bc7f276286b189d1460c29986937a0b51849ab3222c604c6a366944fc4e89b0b71364798d33215e1c53307f2b4286a5a362369a8a759419525165454194478835642362364b84196a3085b0b51fc34830a2a29c568a355413ab289714b1948aad20c4c305183f92e45c29c8d0222bc458d291e5645b9371360fe1499a074328711de2cc75)
(br 36
(k 9 34 0xa509d3ac4688b22a11b2fc67927116798e325e1062564596e10e20c5f0ab9152fcdb08a8752fc1c4bb1fc0d64389d16e33c2a8db2bc2782d4631942e89994606a6684cca335c5e815c738cd1fc3a92712522c1946704e97659c8d8c31165f87393128e20d9d08b5544686190e2aa10e359272be2fcef0798eb1ce1195e27e3bcb70750bb19e5b8e713a2343285b84f1ac30cf307f2424fc999852d21ac5e8650b6494ac97e0141885f8ba0fe668b18388d65785d8bd19d170738ea2341c4bf1172bc1163896e22ed89790af5ac1946908d5542fca510e088b49550714cca88919866b8388af90e2741c48b15156c5184195e49c2e96a4d8908c39b314a3bc75aaaab9511212bd4b14b09d5952f27e13a4bca8a6607a5187589b1e642cb506106155dc509b49cc2899a4a1462bccd0ef18d55d4d08b16a5bc9293f24e3bc3bc9d6bc4fca699e2a21c59d021c9d17e3342a8c6174928451028a8668668d21143088111a174528a31fc13a8a85bc38aca6191b1432d4459512163bc5b8978af26293846a9acc85a8cd1b630c519ae07116aa58871e63bc858d70bf49c2991b07522c2d8691021fc468db0ba28c1fccd06a2782bc858ef0d614c0748d0b29164eaae484cc83f89e18651822a2a0c42a8cd16a174bb0a680d9de454711b622cd88cf29214c6b84d0fe16c2a8b50ba204bd0518c317e16c4517a13c2bc310ba14b2bc61a2e2965a869046a2a1d49d0af49c6523c0a65d94b24e1a43284e97e184528f305333c454c319a2965b96626228c24aaf89b2163bc5e851a2a2ec6786916a47833d3317e2d44eace0af29a4789b35c1a46d86519e3346b93b10e1ac4d95116a2752708b2cc2752126a5585b8c316619a1748d15621c5e91727e3cc678bf11610222c6784699a2ad4b08b49c3340865191a5940e8af23c2bc1fccd19e30c5e8c215e528928a52d4a7)
(br 71
(k 8 32 0x22c4593a2684510227c6d8758ea2ac2d80527e1746b8cf1572ecc297d2660443387f0aa1768a822c22cbb6542b95f24e35c2a8bf10638c5b97d08b1d4528e213a5685943088722e6343a97d274cd022d210b745c9f89d55c308551de564319990cf454598ad08b524970c311718635d5753455c5a5331863345594b2b2134a488b4941d43109294d332ac83889d5a4a484ea6649c274531940ba30c175335a45589399a5246546128e554908ad0612944f)
(k 9 39 0x2ce8b96a12c4591307a294858fe36c2f8ef0572bc5389706533c3186b0ea3345b8af89391622a519332424093652420429ca30be22c3891a0e21364089727c2343f8820618fe4d87513e33c528810813342048b2aa47cf30468ae082329660e249812e4087117a17a5a89087122c9b15e1025289302f42315c5391a0ae3ccb304d99a2f48a8d726a29c650cd5246104b90227c668bb09f07a4592f23e1ac1d4b338c1152663ac7f30a388b291a0fe9285b8d60761883f94e19c0e23a8d716e0e21e8c314e1263585b94a4d839d652d424ce313e0e23ac3acb514e3cc8a9353164cc81040a4e4848d93522cbf0bf16655813a618fe27c3a8b50158612b25942e9162cc2043896927e618a50b70971c47f2be0fe5a8b2a662ac46c279260fe32899a4a524bf03122a1024d88b09f2d4908ab29267825d6935c1fccd1a430c0c339c7f0ce5ac8b94f24a2f4778b717e2748124e2940f4bb1c616e2fc2a85f14a2cc719161021a49f14e09b166104538c2468af92e5241ac4095611625c092b435c4583896a334598618ef19a39c67867274870970b51b64584e838a6a5f92522a19e5184dabe16a6b8af0674cc22a5f9262cc2fc4115529c1ac8d08d11610222c9b1354842bd3305f91a6b89d02fc8d1161486724c5a8a894e1165999118409f1c4810d233c5f81d92e2ac5386b13a5683203592e26c4f8670fe15c7103d2943281e98635c22c5309f494558810a50c4998204190620e25296a0ea30825c3d2b4494cd0c32cc83)))))
(br 76
(br 103
(k 8 24 0x10b19a938508b30cd22c4a8b52ac22c4f1431e42d8971271071de558914545bc2cd4311647c9d00e8db23c2d8b34fc22c858fe30c2184f08236c831424d44b85b14e2cc6105592e32842d6f11630c710b30ba1c85bc8b1665b83c81d95622c8e8bd12a13ca586526c2cc2cd1528c284af0c343c136284358b713e16c7f0b711e4584f0ca27e4b8af08f36c284a308f07f49cab08f1864ea6e0b30b322c793022bc5196b13611f4dc1c44da861369983ca4e2169793543c2bd13022cab49c4a92f2d25648591e2dce3)
(br 97
(k 9 26 0x4120221e1ae8d8eb11b39c23d2327610f42d2f14e246b68a195e3bc25e3c8719de28c9b8a715e25d4b5245342789760408b50cad8a730245c718ef1e5250654d435cae9815040fea490f26a6045b90b3348f8a38c8ade474929372821045bc8d99d14e474575336c4c09352a647d3f09ba922342bc4b91e12e328b722e4bc5d52523a5041cea48ef124524b30ef2ac8d91f3028a88a826ce71d62564bcef2b612e7187795e0ca9a83bc5d2cc25c5197d35d491495048081930247da9266494aa88d21648d4327610f494f309f96ea0891ada4749a82dd1f36c26a8fab61ce4d88da2621e5384788d0ca57892823ceb0612bd3f27656cbe91d26a778478a716e504ad91324a46c999c624a2ba5046113525c50ca335c49477956bc87112f1de42c5b85ed3343c8b8193022668f91314b2ce47c599434ac35c458af4d416ea5853a368e8a48879c64cd370778b316e56c8ba9609e558e326eac8778b71c622cc99812c64dc518d71332bd4112f1ce4dc10643a1e5049714325e45c998a1a564748d8a1aba2cd156642744682742748d1c42b4228d226e1c91d06c2483510f19425cbd0970c44a8b68ef28647d150af19a1944f05187f0d747c998e722e23d1b10f22c9b87588b33450d53136296bd89ba2a1ce5589b9de07f23caf17569)
(k 8 26 0xa71ae0772f4438a12bc38c9727e2b40db25cd746c3a895021645c6d9ae8d8a32b25e94b15e5a915027b325748d8eb1061fc3a86922a1841895524a564b487911625c4891e1d61a5791561ce29c29c8d01e69991e25d5f0d65587387395e4d9350e749c878a490721e286b49ae11e22d1f0f3246564a38a32dc35d0b0839562926b89112e47c518a716e4d4eb09709b43c524a722e4d44f9c60a71e44995d07226c1d4a31b142c5e5350a32dcd48710c222cc089146c27cd714e2ac8d8a315e998412be4d423c5795b50cd88a10e308f35c9f8af21e15e799072265657914950413326d4914246d750e260444c71ad22dc8aafa11b35c38d592963cc8ab6a6682dd7915e1c6929352b228c5ac830f22ac1c537274149146284a1a16664d48db0bd47c8093326a8d9412f25641e4e31161a44a875156274b3)))
(br 60
(br 180
(k 9 22 0x519864c430ca9a661ce6d8879252fc28d870ab99e21c4b85fa4a3bcc39152ec484619ae2aa33c4d8971de17636d3124a8b8be8e717642c838cd29e23c5189899e47c494ef08391f14cb38971ce6d8b780d96530d1707f0c35f4b327453c54d5f19e42ca713122c11e5d898a2a3bcab817c668d723c2b80d93a61828cc336c23c310439762786783f98655c2b92e1171c445d352b22845253348430cad93352c1e6618cd0ee28427a1e1311b62e8989462869a88720e24456843942274188f32b2928519071e65386d89284788a21c8b976a787982e91e45a6eb299121e2fc8a8870e2738bb2ea474ae92e13b4cc8f9b628e4548f87510e5749db120bf36d5f0ad5b42eca316622e798af89b2da53847d9142c2865d89d89714d28cc310e29c1c50b35c2ecef06192e2ec6448b1ae07648887142574bd0f30db2ec2cca70a722c454ef0a742c25ca353d1b0bb0cf23c518eb1ae11e458a719a25c4e93e12e5689f13621c508a71663cd5b0922445e838838ab62cc8b0712425d8a191e28c4847585194e22c5311723e6d845d212ca5744c58733c21e19c4597e30c4c48f13e3ac678d211756cc399a19a33c478a74cce3)
(br 56
(k 0 0 0x0)
(br 188
(k 9 30 0x1360e46782fc5d9d633c9093b27e43c2fc67a4e296518a75bc2345731608f30c6db0e0cf14730c8f8eb5bca786791642c539de13318c4d8ef186ad85d423d255bca795523a47ca69652162b2ad9313cc49c23cc314e2cc678a32b60a631935194266678478bb08f1766795b13e11e40861a1612e758618cf36c50c8b1312664d4af89f19e87ade13123ca314e3f8a487391e5fd331d66444f93f302174ba8f330e56ca591f27630c45847a625649290b21e2ba9aade66839c3acf32fc2fc8b04d9ce6d85989b3342fc9d8631664f8758bf3bc858618eb1e65d8474bf2264943ad0f11642d0705f9e611e6d90b29c2eca354c33419e93867a1636c1d52310e4793b1466b82ec669ae17611e669ce4ecc49351432fc17e29abe18643d0b13517e5384b8919ae5188f8e718643cf30a749c5344391d26257c318db27628c5396a17677a360c610e4793b1873cc858c39861864d8568a7186ad887a6a1660ce6788797e9989a89b67429c49cf318646c33c8f3bc27c30c872661d4eb12711a3bcbb15b28ce3)
(k 9 24 0x14d19e2750123a4945a829033d0f25c4dc4f1761868a877aa622a738a70cf57d310b315d24a4e90f08b52c53898a2a13ca98a52840a4278972a622c22a0e21e3bc8a8cf1b608f2ecf30bb57c4b84b8999769b8719d65e8928758f30f343c778319c69884d1530a44691d19141c9097e0f31b639c8f13730c598989952ba52c8789d33c718a7116668186738e72ec5e9468d8972ea42c0c66199e26e3289f030ca346c488cd13e33ca709d2fc30c26ca738c10e7389b17e29c718569ae4bc329d609d30cef07713635c7389f13129d270a71862b8668bb18610e738bf0ae0d4328d74941232fc6187538c668e70d21fc0884919e15c8b0c319e4dc5e92f21e29cb502754319d07011634a1ea195b14e234aa8c3a4e57c29c5a8c317e7783290b1fc30e358872b6a982fc5a9de42c669331868d849c879c6454a795b186599e62862442ec519864cc5a86911617e9384bcef10e1595f0bb3341867989297e1467393626630e939d623641c798eb14e38c459b616a20e5d8db0d44bca1861a6e38c5da1626624ca185716a244518eb0ea2fc2ed2719a17628e618611262fcaf89f26c46c978ef21cd701d1212663cc8a9761d4668e30b62444b83bd2722c42ca733c38c598779861a4668619b61464d8619d613a5f8ca29a3cc938cf1271ae39d0b08b3bc67cd8892b1224e8d8610db664aca8624eaa887867a4eaf85a8c3266236878cf4c42668d85fa4e4946783a99a4552309397a33d2f07733d3330e49c2789725e46c33ccd0bd43c5f8279ae1162ed4f2be17a46842ccf1d42b8a713339d370752747f23d49))))
(br 52
(br 90
(k 5 18 0x15519e5da7e3ac4fd0b0cf43c1acbf28e4cc2ec5d08b52450d071ae20c26cab26246c8f871)
(br 180
(k 9 30 0x11439c530cd22c9a97619a7586502d97671899a362ac4d8b3143037083116a1a2e4fc2284ea0e242758ab10e11e568479e60e217639d4314c52d5f0bb02b22c1c8ce1060e245a4a0498a622cbb24a4d88b8eb2dcbf07593336c328e342c2745ba1e28e38c5986724a4fcef02fc8f2ec2dccd11b27485866a1e21e22ceb13e2cc1b68b90b15a558389de2947f09b93f2564cc3385b88b2741e97652c2750f05344c5988591320c43ce30ca26655844c1b8ab2ec878e345ccf00dd312564d4db2160bb36c8da6e52c45d3f23e43c738ef13626a1c6909430fe57c2e8a791e44c4d8459de4fc838809b63acbf0951c62983a88b12621c3b86da6a176858439de18c27cb71d643ccc822d6560c45d150621fc9593a23653c22e9a91d1364dce32163bc758ca1de07145ccc89b2c63bc9b9070db2b24942b9765252125657485847d174fc9894b5041ce41cdb5f42fcb308f13714138d170a647c4550b125292474ae95f0fe2dc22c9d43ccf06b12a11e458b32ac970458bb23c18c4ac8791621c8f8931661fc9d03b8e21951b15610f1c43b96d2163bc438650fc2d84d49d2dc4fc0c52120251cab90b23647c9990f2ca16c9509513a298458269062dc3f89310e1dc208291562cc228ce2f60671764793a0284a87113c5ec43a2a0622a81343d11e3194b19e2ec778712747183b2922ac4d8191261142785512a36c3b88303b294ad03891e36c0f82d2a60c4598772f64ec798bb0764d4778490ca12e4a85b0ce2b425cab0974545d10b04991e3885d3221dc598b71564d4cd30c1fc4b82484b91e284a78bf1668d89296e126a98290974dc2d8644c32f653c838751941fc8599a12e559ae1b638c558eb0cd4542fc8b23617e14c4d90b16649414ccd4cc91)
(k 8 25 0x6783a839d3342c4d8871de0823f97622e5b81ea1e52c1b123c491662fca584f0aa2ac498830ba2044a89288126e19c87862618188521141c6a68cf23a5b4a08bb13b6c48b11724a0c343d991562ec8a92e07f2845e43113a668aa8a1850c8f48c75845a1e4fd7905d9c65985ba2e09b2ed330291fc8a81fc8f04b8cd1765542d07a166ca93a1164f8478aa2942ec452852103a91e24c3cc9110e20c4b8254939c6908911d63bc5989f12117e26c2a89a43c8f02d0cf124f322c2ec410799221489088a24a18821c531940634cc9292123c3f90f26a668494cf0624fc8d8452422ec8a8cd2662e819c9d2b414c5d9210fe254d70718ea0ee4b9070ba1ac8d93310608b18c1e84d1262cc2d87590e20c5687709525c2a8ef0ba4782548f35c23c7f19a1372fc498f322a3328d8570832aa718679ae33492897244610871ce25c4a8830972ec458458ba11e6b80da6a3bc33986a4871)))
(k 9 23 0x28c7589b15664c8d87f2ba1361843387f29c23c4f07f11b26cbf16f35c33c2bce32b62ac758d749c2a867a2a11e20c26ccf1d62fc6b8518eb2363cc5310e104bb13117647951286578cf0ba2cc23c2994646c558a726a156858410aa99828c3091e2bc5385b06338c438539566242a93533428c3390b1762cc28c478e726c28c578d726e39cb290e10f1de478e72164185fa3614624e6694e0ca4dc8d8a71dc15e28c9885f1360c629c8305259d331de21c15e7990b1463bc919672629285d0fe2ccab0f322c23c2acbb0fe0cd23ca31334dcaa830a8629c45a0e468b510708b21635c3399e0fe758a391a1162a843aa643c33ce30ca05523c79848c7986120e43c1b91e21c8e95e1e64d83b96a5f822cbf0c626c87a361e6538479664a839ccf17e12a8389995646c50d0b11b19a59814c3091e4d4859d613642c6d8a32ec2fc146a799e33443ce30650c52503091e5a81d44399e19c469de4e8678ab14e2fc2549190f19a4d43cd432bc5985d8d61062343584517a1548b07719c23ca306a0ee2681fc668772341a8b32761ac650772d412f18c8f2742744a88d90622c3b8f30fe0d45993521cc3))))))
(br 80
(br 99
(br 156
(k 9 28 0x3f8af0d220c2ec9512621cb70e23343e48d06129423c1908d2bd0906e0e2458ab08716e568908ad12a4bc6d8ef1a60dc43856a123c85b85211e08747c4a8cf2dcb503e4612dc9987203d11e22c4399e2dc568cd0f224ca30750e30b70949ba121e43888f15e09e1e4bb15d214668ad0451165288d0ad0a52bc5b8e70b724c484b69765c4610690c24ec778630420b44a83096e23c8e8308e25a819e5b89f2d42c88519a254b693515628c718428eb12a3e45d8931d446872da87c893b6a38c758ef29c0469b6bc8c21e4294710a52bc148b310a0dc23c8b06116e4385301c99e5a83094e2ac5189224e22c308452561c422c3894a21c8d8d71c634c24cdb08b27c3aca7053a0e6780e2da94a5a8490f92dd010930b708b124998ab1262944fa020c21c82511a0c2538ef2121643a97a11a2125e94b2423344989f1562542dd65055a122dce723a2b4428a70ea8a87591b08f97336c738cf226266938b72de3bd4f14f26a34c838a761c5cc3aa5615f5e457d3330aa185aaa6564266bc91b1f244c9592f2b22f253a9616e0c21d45b9530a99f2c1ae671835d752b22a6a6a6e1370ec52c899095cc2dd1b0ea15e738499362ac0c61a4db2ec2f2af987574a9834c5316aac8298ad0532eca310735c2eceb09599e4586788b38c3e4a7594266af8f91560e45191b1c635c8388999e34c5384f89515a50c3889313622c439b61f25ba022e62a68099130e5744055f25e3bc5cd3529650cac9711335b428ca7059424bd09b17a2dc4dc8f9712da3594315f25453ccf0e352c2f4a745599)
(br 124
(k 8 29 0x11314d2c22f51314639cc888d34a57cc297d2ce5d4878b2a3e10f28d1d06c2262991f2be43ca59732ce1c53515d4bd3305316e8d88ba4e14653828d65296458738ab22e2ed2509892523e4dc9d95504a28c838ad13113c4b8368485b85b99e24e4dcda9592aa6850b1a51b4408308322ca5688593a24484856a6623c8096a0c247c67a4209344c49d2126a294b3899a5e25e5b871a9657c44cab08b9567386793310e38c4c4af1561265384396a26610e1295a13a2ece708b404db0e316e598839ae43d4f13502a8855e41b8bb1262dc468a70e43c829a388a667c438d097933e2f52511e0a6ac91d2ce1e423ca71d44cca6a0223e988999c624e404429b52766845b8d72628b85b83aa860945687122e908da9011a64dc848b52aa9788588b43c9f)
(k 9 28 0x41c750478d26d88509339cbb1460c2528871172b4408af14f2ac46819c568ab10e33d691025640695a51723c428a315e2cc1a4a500a184370b49b62543592f0454849a8612dc4844788514621c568af102184559161b62ac5b88505216e228a50c22483a825699a62ac8678e320440555342102bc98912222e908a792122c2741c8292420282ad174544c45ba2e114669152aa21c558a51221b56916616e21c738ce08745cad03724ec488b117484028d214a3080ea484534cc3498916e8e8b21172424c49a8d714a4ec759591221e420c3721622e738d234c6d97915e22c5593e0ab04539c4088596e0a6678a3916116bc99113eaca4a10a34c858ef0c628cb28930ce12a5287f29c12408a3c8db1ce244308495e4808712d411e16673a3e564aa82363ad2f14f21c4a96e335150af4cc11f28cb72ec22ea7823cbb19f2dd1f2b2136998932aa6d89795a11e5385b88f2347526e5b9754c4ac846a4a4bc534af09551c27445d4f39c2dcb315a1465384690e1b6aa85a13a454b288d08a334ac82ba9a1d6739331160ea5390214e2661b6978719135949b8e753ccf02c94d2da5d48d2ba554ac84ea4a11a5385ba2a33c050951762b44e92f31236cc886d85b97633c7191515d0a4a68e711606c599550f22b5312b2348a6821cb7226564978b319e36c5383624cc8a160389b615e738ea1065b89519a22a4688b0cf29caa8539022b49f05baca53c5d96926e4c4ac87525e5285849b93f25e33c9984527627cc2a9e6d4be8a52ea13e39d254842422164093a534b50e711512714c56a9e1464e90b0bb5344c56514a29e458050a34844f8a72ad091591174544b89123e0ea28c3ca9e146d08110c26a45388b0a386da9e28c4952f2b25b47515929e57428d3145490a121020283a91523a6249a95511685819c208eb15a1b483a126849f0750e41b50116a1c4bd)))
(br 103
(br 113
(k 8 29 0x44d27594265331366245195728622ab5861109132474c4a3e132bb82c8573cc2648b09594b0361329a8db0aa26d130c60e4f90b591559448d5943c2141ac9926222cab0db11606d2149914a4f87c9591a621e3fa5e12f4e449d353125642a91d13e26ca19511f434c4c84fa6a25e9c8848fe23e1b83fa6610a10885ad607949c9b12f0fe4246996b1311a44f90b11624e529de133214568c659844c99063424424d31e61544d92e09f0d2568572b21f459893a1215a319891354bc858210f222ccd08723c4248110945c4c4b28859271564ec909331064dc4b88f22e15466a9e5382bc2bca52643484c92e2743689c9460842988f0c62461a5090993e428cef10929c2950b1094840c64ba2e5b85182724c9469789b0613e434ca3a3a48421ca724e31a47c8b21643c2666990b48c34c4c93927c8b822c79244bd)
(br 155
(k 8 25 0x1b623c5b8d24d49391524239c8e97634c2dca783616e918a71094e424a3e49d2125a8479320d216c538ad1024f84e9150c24d49895914e5448099a07f12e4794a123564af01296a4044e91615142c3a93907626c808a79f2244459230d327c27cbb05a4d43091d2f42d4a889d21225e264bd0b726c2756919a11e5d83094a1027391d15e2482643097a274b29a91021332ec4e8ef11652c878995645b85d91548c668349652d434c4c94e29ea881465e8b706cac9230bb27c4587793229c6684e96a8489890921e34c2a95e17b18429d650d64cc8b9010f34c46d87514d2144094f3e44cc4c8544f32d4528a70bb48c6687796e2bc808d720e0d6898db4e4570858851f22dc359311d48088114a45c2dc428fa22c5388991d1ce2548588111e4d4458ad2643e44c90b2122046988f15a4f85699a0ee2744d87f07f2644893122e22c690a33bcab)
(k 9 39 0x5943c81e4498690da28c9896510e84827cbb2ca1b63485b22a25c5311345c8088b8c21b625cb705a47544cbb92f13e2dc989610b6484369a60da0d82992a0f24283c8909765685e9020bb45c778f329612c3585b13634c371172944883c89729c2548b23c14808a5d8bb4cc9892f25647c8592507a13c9387110a16c738a60a44946121e45c7512222c5197d14e4d45b8ad04a7c85d85d92621c519610fa2145399a0f923c808912fa4849291d2a20a4348bd2d42dc4f95117a1c8b315e02c87d1ce2120c8393123e4752ea334bc89135aa798d2e26541d4871260543c97b0b08eab680db2dd7d4944889b1661e4bd96d1a42c23a8669024242c8694c425ebe98d28e34cbc9432760e4ca93324e4fc489ad0f2484ba9712da9184857d12f0d248c738ea5bc3ca2a0ea075082be87f0b22b4578b0a4a63402a122d4caaa216f4c44c45197d2b23e5091312056507c8ea205350752863bc9590f23e4cc8b88b14e51c2163a87d1165b47390f22e29c7794727e6a4c8ab22b436c9090b21e29c8f96e2de988a792614ea88052ca4d5692740359a649c408950be48c7986d2b24796a11e4584f10933422d2508f19abe8390ea11e8a88508f19a4b892a1e28c9a8af166474991610a32644e8808f2072274830db4e42f48b07f2124d8698d233423c8497616a4e4a51662bc4908e95e23a36c6b91526409b264988bb26a579ce1328b8132429312bc838cd24220c458910424f8b302c9768584f91e2b426418c9c92b2ae534a393b262485090664742483922e5b82750920412a24c3693513a26c4887f1463a8af94b26a578990318a626c4e9ce29c45836a022b453d170552dc409f20ea176518b324e2b4458813bc164458110af4e40c8ad16604a5d83a85a0ce1643d2022441d561102124a503e8952265d94d1153342dd390d30ef0dc8f0b72642548b9250fa2648a8ce1325984ca9624423c8b1a4ab)))
(br 105
(k 9 31 0x25c7982523c978972f217ca19351b6216998ad2a24042f4d719a3cc23d3f23e2bd0712f2744985ea1e2cc7187590f2562ac6d8f30db2ec10e9595927e2cd0b1f24044dc9d10938cb709791e2644588122617a8f8e32f22bc4e9de1e642c9a8bc9990e3424cf91d2a22aa98847ab249c28d372dc36c2ac798b25d89d04b96e124b595d05f1f4424d70ea4cc4e9021322ec438cd0fa35c690bb1e41b45d8d70ea49c4894d0db4ccf90990b7424a59271224cc8994a1592124c8910b728c478e313a212348ac94a5ac7c9330f259d0f0bb22d6509b95d2f42cd2725e47c4cd1b1c63ac5684795e0e328c46cdb11d2ac38caaa5e20ec38eb12f49c1fc36d874dc404bb11b36a9096e20228c909331562ecd710115e898126718572f45688f156214579b52f229c459de0a736c4387995e264cd4e423c23d0b09da427186d97626c2651310f3ac1fcad0eb35c5788995615a2ac9f91316e5983a9513bc3bc38c7f14a44c6d8af15629c4290e15666887890a3e11e264b7216334568af12621cf308f96e29c799024f8a391f2024547590b25e54c4385793235c2ec9314a10923c26647a024c48a89b9ae5e88490215e7185e88f216294c49791f215c57a1e1565985d93a1251268a9a910a2943a9892f222c4e8af15a7785192b0994048f879a6e2cc2ba4c89ba127189b9762aa9089d2dc21c6b8ae885a5e5b877af22b42454b13a4cc908bb1b63351b48c16e2645710b1e649842c9923c2167c8931326d85b82b9b64851f0252662ec899212165286d89211f2dc9d0c6a365e85185ea9644cac86d1222743ca0213a42c9891d0395942963ca3e6c48113311ea8847c538db21612881424b5)
(br 102
(k 7 23 0x1e62d24dcbb0bb36c1fc2506914d2649790f38c4986ba362141e68a946099534489212624d49c95a6242b411a579c615e5d85d9461324291b1221843910903eb6a42430976a882bce72741a5010bb0fa45c758ab13224c7194e26e4244e8871c629c4ca16212544810bb1e41a443cf32cc2347591a36d0713650c9f9310e74ac9d92f04ac75965164849152351712e27c27cf30f21ce498870ab264598e321e20559)
(br 94
(k 9 25 0x2ec4cc8f26e114249461b4ef0bb3cc148710bb1150714c8fa9e3ac8b9390922c80ce84a9e3ad1b02b9463c84dc6d976c683c815c7536c9c9ae1ae2165b90f23e3bd2309c9767c88382b9b644c6107511e4f83a9592046844088588f15136c7c88d8c2a789f31a4b82acb3085a5e6b8db24428c4f87d0a61245b82665192f24e27c38a72a890f122718991832ec719330ae5190f0a32cc388a79e621e4784bce31022aca70631de5b84b8a7a5e6b8718d61ae9088493727c1d627c5da12d48ac85948c2349789f33a5c4919431ae54499a7212f23e11a5d90f043a7218cb728c20843966176908518d62124d8811ae1844905acef2ba57c4d9610c61de8583e9e64cc9289720e43ca314f20415d3bc5b89728d1b24627c479328a854447a125647c91b0f2264918e33424582b95131a1264c9892b24242488f2d42dc322cc9321d649c8f84c91e1ae1ae5da364bc4bce30eb2d489a7242c4e49f12e24435c38cb73e501)
(k 9 33 0x16e17616e9ca364cc5794648423cf921622c2bd3335c8f1e625c9390705729c5f5250d7082b088f95e22c0725793a16e8b823c8d5641fc578d720e3188d8fa0ea2f97616e404318f90b75644d9170fa25d371091092345395912e4dc8b9c623628c9936c1010a61d63a95920e48c4cd1736c3e83a87f42433853cdb2464dc718f31ce1fca308f44c1d4ef2ec4c842a161b64589113a5583bc42c8f0f9234bb1365647989112e274718a71324984c8aa9464383e448ce326e404bb1224f8236264b714e4cc578f928c9089f21624c14e4dc2c82495923c4591708d96e8497616e3e41295922e1d50105516e45ce313611a3e87193e2364c89336c46c871142bc29a5b9ae19c4f89915638cb3036c57a6622c479210db164898e316e2748b9092ecad00e49f36c790aa85b847a1257c9292113a4d4ac84e95a4e423d0709d39c35c5b9394dc4fc8fa7623638cf31592022747985f2be06c9f90b25c2429b83a91e39c9383f27cdb0299ae42c3e8e313e3cc338ef0d644c5689d2ac36c7922a5d88d96621c4c8911a42ec46c479394845990b25e24ca508522a42c539020bb04196e6d8d221c5388f202544408991f224cb5))))))
(br 76
(br 102
(br 91
(k 9 25 0x282246738479e622a8788aa0e2042749c9a62bc9c88f3cc34d4b1694ac3cd0f10f39c9d8478e716c30c9702491e4183f847a4e458cb9468f84548f11643c4549d32c24a424ac92f0ea50d1558441c5393926a45cab08135c454a089fa6a6a49592f2466c42ad391362f24094d2327584dd810a34e51b0cb1e65344788795334c9a8a70e7464b08ab12f3ac465170a735c9312b2764dca089ab6a674c297134a5d44094f4dc56d1b4fc5e5611d64bc91875a4a0a2938a0a2a2a645491ab224e43db107f21e58424969072674ba85b0c2684bc88332a6344d98524a5651907f14f39cab0a99ce1ce9b91b0b226ea68ab1a684a160a70d66988f08f16c24e699162564982913625c24e4790608f14e26c6b8930dcab06b47c4e4a308f45ccf10b0ad1fc5189b19e0828484f87f234368858fa2e28b873afa274538aba3602d2869a88f0a745c4d9d619e1967389b093a9e8589302ca8684885a3629e5388d9462166993909f9e62b49c8e71020e439ca718d46c36d171174dd1f12f29e0cc4d8a73ac136c8865883164148cf26e61ca78ab1094e52b5942744189b0fa5c49a8cf14e2d28585390b3ac4255925e14b4dd6149434c9395927623c6584fa4a5e4a79471ce3ac9792323645c9c92b45529)
(br 97
(k 8 26 0x7f0b620c8a83b27252c288ab10f23211e6792f19644c6d8e74cc4591b1173ac39c8a946146388272b69352ac8d09f0ad33c9588d10613c898db1d60ad1fce7236a18a190f24c1563f92e0ae43c3e8558ee24c9191510e25c978db1d646c419a622a43c25c871434fc498610ab1dc8d94742c23234c8d95a1dc308932721247185711e10f2b47199e0b63e88d12e8f8eb1b638c5592f236208f92b214456c8f8db4a438c3ad1f5e41f4cf13613513e8f90f0c66983e84f8d68c88b84d5174a418d1b0a333c23e4ea1e25284862135104251651745841f52923e1751502ba1e3ad490eb4e44643592939c5943ad1f184524948929a60ae878cf23ca708d232144948a728645c4787192e072738879a613543c679171ce18c948ae12933cb295628611e2acd31c68a81447d1564545688f13511e2c8d312e2344cc7108f18450d09274af)
(k 9 29 0x11311324a0dc9492f42c9d8db0c64d44d94b17313344c419392ce41d2724612e8d8d703f94e6989391e107094739f20fe42c838d33cc71917047c9f08f38c85915282524f310f1849c92f0d64b86d1220dc838870c20e42f8772320fe498419360ee4e83f91e14425c47c8f08326c258c28b64bc9190f20e42c2889334c10e1846b16459c0eeb38d227cbc956252424388592822ac4f33c34c7194e15645c879d612633c278690e221c8f87911e1843f8a735c1364e4998952324bc1c99e2ac278630e221c408e32162724589309745c5384ba362166b88384fa3e21c8b8d71334643189b10242ceb36c0724546b07f11e558711b626c1e4409ae0ab5050b0cb50c1e54d05b2f636c49cab0a250c8ca5213a4584cceb21252c9391b1b64fc8788f1ae13ca1871272184438b221623d1f07f1332ac1649d0e252c9f99e14352410529236694274711294644552523e4b9ce0da19e39c4b93a35c4789b1027c95a1ce22e27445d1f24e27c678d622c8385704ea0e6990f04f8d6518699ae14e274cb06999e4d426d270e72746b88b12645c9784541123c659232ac1271a6b28d6504a994f2464bc1ad0f14e7186b91a3cc1e61c5150c6464538a189f38c3ccd31ae1c68f9371f214e21e7199e4b87187f12e34c3e46589f25224c2893a568cf1c61c6a089334a6348389d24a43cb4af21048a9590e74a4ec88792b24e48d4916d2522ac92a32252848479f20cf34d1f0e720e50c2591721e47c438951f222c358679c62c850561252464510f31c634c678e21ce6b87c9152524e4938d725e27ccb51c4a43cc8d09ba827182daa628e9783893a13a29c8f8cf26a534f91ae0933cc8b9252525349a85119e5e4898d715c3cc4589308f1ace70e70fe0ccad184af)))
(br 94
(br 128
(k 8 22 0x4fceb11e464c095d2965844d90b09f34c9389f84791334c50d392b24bc5199e2266595309a99e504ae9752b236c4796e2166b8464db45c21c8989f9b628c658eb26615b34d4b12e4d430a0e10723c24a2a11e184da8493626649a9190d729a3296d2ba24cc88a4a5e8785bc9193f42caf93910f32c4d9431a61d65b813d3946442d270d345436d4d0610c34bc6da521b68b86da9644d1b05790e23cae8ad16e15e6d8879464cc358938873ac2dd1b1270c333d1311527c4e4a710f45ce3)
(k 9 28 0x14b25e719432ea4fc4ba921de5a90920e53c9294126a14b26c59ccb2824d43ca6e17438c38ccf36c4bd332721c64dd1314e1913025858d1a142c9a913272aa8504a4a1614e2b9531266b852cb315a29c2489ca3642497a3e342da85a8592aa4082791f24e4dc4797f2b238c6586106110e2dcd326652c2dcb511f36c48c59d0b23e1a6899330d349c21cdb1c622ccf0db45c3bc8f9330ad9c6898939b645c1fceb2bc30c468468fe4b87589389742c6988d15e6b81fc53a163625b8ef23e44c29d391272bc29e3f8a71844e4698a738c3bcbd98645c31a5388f13648c184af19630c9b95b0c347c458b7034c116453916a45d4b077a7234cb188312e35c0ad6909b2d43bd1724d550b70d352ca98970a346c6588f99e36c36cd726e23e9f93317749c25c4687f1b68b836c970ef52c46ca324e24e699132668581c53927d3517b12f3bcb185356f42cd293529225e9f8678539352923ac978b542c8fa961d68b828cb493711e47c4388b52ce3495290ef11e1742887919e0599a66789b15a3bc46ca342c7984b8db1363bd270f31b63ac6592208f2dd1f11b1b68b867a7611e4bcaca0e1468789790723e3ccac8b312933c4d8c32ea45c4888f27c2b46107d07d0c44389b0f31043bd1b16e11ed48610a25388788f24641c758f31b65781c4af05728c8789124c43c0fa2b93b2466984315d1f44189f2923c97133c59c3116e0fa0291a636c791c42c9490ee3f83c92616e43ccb08716e53c498eb19648c18851a1e4cc5b1860fe4d89c8a21842b61fd692c236c9791b1b543c910b349c1648f0912b48b83e94e19f0a33bc5b077a464bcd306236c50cad08730c48c8d06b2441361986b27caf38c5843587f06d0791ac1f45d0b20fa2083f91a1dc1ac9b28c189a90c21444909b12e0723e8492aa6c4308790792b44885920515))
(br 90
(br 103
(k 9 32 0x1464e8d084588f49c8585d524b89811a113acc89389d4dc21623c9d2261ac388a31160c893b5231a44c9723e11ec2859a1e13cda9092721164dc898931862cc5190f4041e442c9c8a331a43c809132fa4ed6f23e58579137109275591010fe1746b9562921fc35c1ad012ac6988993a13a34c8792721220cae9191c41e42e897a724dc30c9514b4642551713a20e4fca78d71ce24c6590e29689844d395645049723c44c798a321e36c99a3eb2827c5993a1b43590112a4644393907f4dc1845d08a1c81acb295b25644c8f8955d4ae8ab0521c4c68a193a4083e57d08f2fabc84ea9228c5f43909d2ac23c5d17d5c42750f17d4dc5f5412b22c2c090949434c5594b0f244c499590ab32a494248611ac3291f2822cc41a3a388a312656cb793b27e42c5994323e3bc8b9131b64ccec9a92960e41135bd390574dc9290b1de25d991996346650f0793e48497d0921944081e4bb91f23a39c9c87242d792b2a684790b12712742c6b12717c518359b624e28d4306b0cb23d3f13b2661a69f90628636c38a2e1ce06b44c8f4e449c4995911e2b4c891f2c236c898a30ca4ccf310b0db49c8b9ae0c342c9c8f32cd29)
(k 9 23 0x30841a160a63f90f1460d643c57887116358ad0ac3ac9d16620c47c9ca321fc4048793613a7784e9e609d3bd0b024a726d87591f08f9d64ac49a8629a6d8f30b71d685873a2616e418739660fe4d819ca5ade1fcef1842ce3090f25e25e358db2124fc458a306147cd70389531554a5010d724621e758a30ee8587596e21643c8104796e498499b61294057d10f14b54cef0d71deb0835956279860308b72924fc849869787f1e61064385712628c30cdb24e3bc5686b25c50c3ad29075a022de0fe94a4e26c3323fa3612a48c9396e0fe4054711b2ace71433cc1fd0f1274dc1ad07049ceb2dcc08912721e44a8a32264dc3f9471b68c84bd2712f4dc9490923615a20c1ac9709e2ac4d87712a1064796e19313cb38e70722450f146858a195524e4047388f21e41d1704a90150c8589d29649c3483914a3ac39c9389b1463cc8ea1e41d330870ab42cb30770fe21e41d012bc0d630c99a5e1fc1e52707596e50c879331360c22bb062443295d097a1e49c1c843a6e10c8da162ac6d9ae658798978f328636cb70479553e451a0e10e11e1dc4bccb2b219c63c8b2024ac21c7f1b628cb742cb72724ec938eb1e644c8d8410d22446d8791468f88f8a093b42c5189d2b244c30d0120c11e578a52863ccac8db1464bc388811061fd3310126c5984e93e1964cc5789ba022dcac897966424495811e628c8fa1e2364bc559093024fc5193910b0c241d0124e6b81847f3bcd3))
(br 86
(k 9 26 0x1ce1663bc204a713e4bceb1562964191330c164aa8fe0a730c2966188f12620cb38b34549aa1e1260c23f8811064ec1de478fe18c2d86d0ef274a712619e8789f0794e44ed1b0478fe5b8ab30c0f2679660fe8381fcc31b64d9a61de1fc8090f26e3cc5b89320e0ce678ab13c0d220c9d0da18c2791b0ee2ac4688716e93834c174c316c4e4511360b64784989e0a438c8d16616e2cc4e8cf1dcaf020e759a619ea582990e5b8b30f24b81845108f234950738eb30c3c8ab1e646c8794f0c33bc44ce30fe41c4f87789d21c2dc759b61c61dc3f88d1265789724e45829c790c322c558cf12e6b82acb32c21c44b8679a6174b291f22a3e43f96f2a64dc8d8a703c99e718d71022349111b09742c998a51f238c13a2041ac7f59c8c89b10650ccf14e1c65b899a2e2ba7988989d06b33c7912726e838b38c32364e47193328639ceb21e13a0d65391524e16448ce326618638caf0f31ce2044da6e06b2748c88143c43c4f0879c64584b88b4a49c89fa36a58438af05f15e2d88d0f222a4888b1694a42782d27212e8d9191024ccdb0a708492e1b63c8595cf4546443c99d35a50c612aa4e824c9726a42c6da3623445429c611264a4e32729781e49d1b6077274632165984088b35c226205670c614c4d94b1ae2343b9791b64e4418b32ac0fe1d9071ce27c9f87709e20c598d70f233c858ab1024cc5392a1154bc948e32462acb389f2161e46b91334ccb)
(br 82
(br 97
(k 9 27 0x4e8358c212e3c91713635c7781e47113a26ccf14b5e412ea5a3e27e46d1325e228771ae204308ab1363aca09092461ac458fe0c29989783593f2ae2dd4b26657844c97266184d30184759a639d651ae2bd3908d9360f24e90a0511842490f2962bc20ccf0f206a4088511346c4f04f12e33c2f8ef10226c15c4e856214a309d1391ce26c45a261ce8d82bc6138c5b8ef21625c8481289710a3bc8489b28c87b4212e13a4dc478ef52c8b91f236332ae93b25e3e4b0955212214bc86163419e9c95927e2127783726646c23ceb0cf1de3f8338571e43bd171130fe4b88b90b1c6214598ef4bc25c4d94619628c4d8831e63bc2bce327e46c4b84f2dc6ba522ca0830d21c43087d5941485b094558492f20c43c8a31024a84187f12913a3bc278b319635c790cb0740564e87f2b24647d09709d52c1b23a4e41acaf06121426c3f8ba1061e44b86111e4e42512a5384e4af04d53752ca6a1e44c94830a662721d8a31392520fe5191346c6049c9561d660422c6127501)
(k 8 27 0xb31acd30d342c34ca30fa4043b83b9365bc116599560d69b85993a25c38c7111e2043f99e102ad91942c47ce307d4dc8d89395619e9f8428be19e4786790921e45c8d85f20e184970613bc42ceb06793928c718774bc0d66795e0ea34c5993929e278478279a61d4418fe25e28c9ca0215d214a7884aca5387587f11628c1567593710647d3907f4fc879ae06b146a58850ce17c3886112e2ac458b30ee1a49d2dc15e4bc4783a94e699f220233c9b9ce015ca333c4984a0a333c750e34e43f88c8c229c2d92a06942c2b89523a404358771d635c3195323639c7c8f21c628c5593f0ee10b49c3189b272474518af1161dcb32ae41c759171ce204a991b1f28985585185618c3e4af25233c1ac38c4e8233ac4ad690939c6698a589e25e85897a1e0b63ac8788b254b708708f2444b8af272254a70631e444c858cf04795e0b64e8912662046b0af21c4a88314624c3c8e226ccb))
(br 97
(k 9 26 0x318658c22cc8788b0fe1664b99311760441843ab20f2188848b316547cdb11719e998cf3ad6515e21c7186152c658630eb36c7392f0531fc8483f91943c3acef29c184598970b343c4587f5742cc43cca86daf61890b23e42825cb315e47c7787111e1ac9f0af2665942bd090b327c418998fe5751314b2261fc4387948c26a0628f90f292539132462151b15528219c6d8358db0aaa5e759751a610e8d88115529c338c22523e8aaad2053836a58cb4d420433a4a1a64dd5902d9964b8658fe0a713ebe91f2143ac6d9232365984b92543cb703fa663ac578ef14e424ab05b9d62364289f20210a9994609f28c28ccb07d0ca5788512e13e32c9182d0b71b438c390153bc34d6d06542c8f90e16e3bc810cb234418208b70fa1ce3194b2025e4ad87056534c1a62091a2aaba84f90b4945951f1de538a18519de42c4b88d0ef23c418b20d632c419560c60d64690b19e47c5b9232365988f8d319650c9b8a18cb45c4fc698eb2f216441933146bd857a522f67394936d15)
(k 9 29 0x2cca333c3ac4a44dc3304147c9f9792b28a834a0e1464d50f0c23329381995e0db1f40d8930c622c3ac8f13e4b88106991e28c5987711643ccf11517cb70678eb0cc3492710a424208810ce27c4885f0db2cc778a2027d1524e2147d34c33c911f22bc3089729e17ca708f12e22c518a707e1fc7c90f1de2bc4892313e4684545a452d0b24e698650d216421e8a92723c1648d0479d655c5790f26a4948b8631162043385106630847a9e11e84853c7d2144bc971413e4b713e4388592708f34c468db14618c8d8930d625c758f206733c919592aa54cab825ccf2bc8da261de49c4590b0fe73833cb3051a2a4ac8b91b24e424598ef0be39cb72ac3cc1c4db1021b64f8578fa28eaa88711923c2bc6b0f329c3ccb323642c21ca311634c21ceb0cf16942c518a71b6185070a71e41e50f1271565745247f137494a088da32166538a311342c42d5509750c3888739c25e938d31ce56421cb4a6e1d68a89f19e36c5587588610e458468db19e578478870eb4bc4f8cf06d36c9f9091612cc33c433624b89583325c859812d24acb193b36a5ccc393522e125d326e26e699070975744590906b3ad7b0871a64bc5782b24646c738eb2ba3f8938e328628e978a1a1617b49cf308748cc68ba8b0a7e5ed25043a46b8885ad20cf1a44bc7191a22c4fa2e12341c929552d2ae86d89490e8d8979271291851967c17c3f88590e25c6d9022964245555943cb732c23c2cc1582da4e22c3899e34c3f8699b60667589710221c83)))))))
(br 148
(k 0 0 0x0)
(br 124
(br 60
(br 128
(k 8 33 0x44c8390b21e4cca98528c610e5193b22e58432d190c75a423d5d2360c67185ab1a1d44889893a19e61caf94f3424cc3a84eaba2449d9695242d48c8390c627c488a503a4ec3ab2a11b2ba24eba9335257d0678d30c69c94927615448b0a23e49c4889391e46d6d10714a4e471aaa0c732c1c85518634c4895f19e1469ba6a13a22e5d91a08a1869c861a6a14c2889119e21c458e2175294ae90a29246c4e9392fa4a94d05d0c75346457d12f52423d371656642ec6d8292922d45195b25e2545388b26e16861a320a225e49cc758439c43aa624e71836c694c45349892f1b621c6313929a8d84791b2340a44594a18e29c619330e314d351270c32ec8b93a568618cf29219e42ca720e53c228989161868b84eab210727d3909d234cd)
(br 78
(k 8 27 0x11e0ee499763cc1b867a4e46c234679a6176518298fe2048788495a25c33cbf0bf4944948712548c424929ce0c25282f8690c40dc908cf45c4f842c5699a34c8b8698b32444d8e70cd2fc5182f9e619a31c988e31b65d85f9192942fc5190e53849d4912626c9285d90e0b433d192622625296a19e31c464e717c4789726a1444182f9026746988b9c624c5188c94a146c389505756c3347f11327e43cbf5ec5d49aa8e26a4391f0bb2ea46423c612d419e46495af6b685d88748c3cc33c8518e4844b8bb1c651c465171b64249f085ab2524a58cd0b3a924384387f4d44b89314a0614c4710672042eca3594c3)
(br 178
(k 8 32 0x8d92713e554a690f564a594d21e41c2b8f31ae1844991614c4c5091b628c3cc719172321448794d13e21c499862126986393613e176498db4cc0d23f89a11636c31cc342c1272946989310e128d70d715a638a30a22622694e0db2b4911611b4248858e314e52c4895912628c5f90208d8ae38ca50a236c49812a325644d90b292534248812542b48f90b0e22ecac9391262542294d33412a27cc309215c7185d97e10e09e4089f1c60d42486719615ca7126174228612121c82626689709b31cad126254308711961242b8d31462ec8484533c33c858e32720d44386d23232c4b8bb0e229c6984512628c4a91e17e39c184c32a624c5d83cc9346c31c24cc332c3328f93924e32c8710b10e23e5385a18e34c31c7f33c524a68cf23e14e9b9272724c434c9f23c4e48e9312941344911d29a33cc8931204b504d94a49c878d310231c8390b0cb35c8f86592636c298cf11e28c75)
(k 9 35 0xa508731c294bf04119c31ce70a6196848529264749281ac8f90b46c29d1b1845a90926657c1286724215538d1321e1e673830a3e1966b89aa16528659b614e2eccd0cb27c4cd070ae9552c230ca5215a10d728c32c298e32442cc651392364a834c8591930a39c612ba57cb68db12e27c428d091a494518e329a2448f038da110a42c1d4c720e2aa5a87105aaaa5a51f266528e71b6244478cd1469b84a8478ea1c4519351c62148e94d33c04995d2d4338c25548f8d726227c42b420a4718a31222543902aab09392923095d24a4749a93706215c328e30e225c4f8856846d4911344c41ae65b4243c9991f0ba13430c6706b0a61dc4b84d3cc38c910e219424c245b523c27c538a30ca1c8cf16a42cbd0a520456853425e47823d49262534931842f8538c647429cbd09b1a4b50bd12409b2d4a74dc4cc550da1d44b83385a91e4f8439020c20ea3394a0cb1368d91f19e27c7107111a7185d9460ea4289285d8d75344f8659022d4679192b40752f5312925f44092214d2ec36ca713e42c679591862049b8ad3358d))))
(br 156
(k 0 0 0x0)
(br 64
(br 78
(k 8 20 0x2dc20e3598e266798970ad18673863a8e0fe27ce300daf220ccf19129c29cd30c713e34c418710ab26c27ca890e33c350831792b54f1670d643c8991b17941c188a724a5f845c7997e1b4ac815ccf43c9988794631c46ca3a5e12b33cc090911631c5591b3341c6799b69886988ba624fc8d96d2b24849285b11643c738a319a42d23099aa21a69892124a42c4b96a0cf18487871a4219e41c9f09723685856a4615aa785f8369c68b81b4e31b68485b94a0c320c20c531c63cc839170c234c52a660cf254858938a0af2d69212d44cc9a86b14692a860cd5041e66195a31c5e55d1061868c84ba6208331ce324a0ad16e66a6a18e3b87511a29425ca70569b628c31c830832543a99e79a6a8d866a4218446c832464eca88a08b752c1843911b4644d51308343c2dd2707f57c838574f32be2a2438751226d89397549438c8b8a70973cc8d2fd1f)
(k 9 29 0x909e645c1fcd70c306a19cb288329c30c950c721c266269561563a819ca72fc17e4884928648c8992106220c5584f0b60f4a084521230c4594b26628ccb08ea6e47c34d270bf31c419911464cc24ea0a2e12a3a8998c7564e3026ac0925282554d89270fe368658e30e7504aa85399e48836a122aa898498db5444d25e2965182aaa5aa290823e0fe18c9b83730c111ae295512162dc6387a0da1fd910b2a320fe4cc2448b2264bd3524e1c4849510ce28d5d04889a33c5fb1a0ba0c89510909304d2fc2885934a29a8486d31a47c6b8cf2442283d2a21c8c08bc88d2fa6d492b5a4bcaa921146244a8863a9e254852b42ac4592b1b629c2ba999960a48c85384f0934cc5b8a51ac29ca197e09eaa85f9332ba4ac6d92747c25432843aea858418658cf28c32cd309f106a184aa4e1fc27c6797e16e47c5189129c29d550e4c893104aa1e534a083923ab292125e4ac919132aa23c8d9962a20a50713139c5d4f318e161194d315142c5444886a0f324c464cb10f24247c3cd1333c839270cb10733cdb09522636c9390714e8583faa60a732c4998e17e59c909a6bc81ac5450b0d49891f0965286d8a517e33c878932321142a8976346116503f8baa895a5a84249504a83b2561144d8932b417e8f8f316e42c9096f28c28cab17915a54c395442b52709346c4850f1a626263815cc325c30c8510b22c488a881655120e57c9890f594679b518e2442b58d2b2116634c2941322584169950e2114188bf16e30c67aba12490863aea116428972122682b44d45c4245b9852da0dc9a88b22e4685f8cb12a214858ea184cd))
(br 78
(k 7 22 0xaf39c718510d221c858531e615e6d8c22625683284a1d4184cf0bf2ac1889f11b06911e3092504a4c45688b0fe5a83b8610ea43c358f32cc0e26d8639c62948d91721e2d42d46da1639c4d8bc89a9312b4ab0ad04a36c4f9660ce44cf349c1162accf2fa0a61c85590e4a822c798a20845f8188ea15a8b89b0a70e4468710c2668368328cf12621c4181d0e22b4a0831334a3)
(k 9 28 0x5394d32a504458bf15d1495d48b9952d4988850ce1c40ea558b318e29c8491b23c31c2114d29228834a4a4749a82ad01234574b6866a3643c335312124948e9356843341448f5444748d92a0a20a2598c218e2ac31c8f54c266558a728c33480a6e11608b5bc8f0c208b27c6589b1065a889aa612f2625a94e0a723caf08f2544285a95a2343cc69a3619e32ce711b33439c29cf32cc0ec7392619e12a858b319a2145f8a319639c09e6584799a25e5a86790a20d3313345c39d1b0e72369884990b3ccab11909792699853a0e45c2cd1f059a667389899e44c1745296a14a41d1d1354942823a9132324749897a1c141cca9a93425e45698934a6042b4e72d25b46691321e4d48da026389988f09f2d430925262254b48c711a4dcb693523a32b6a0ae23c6b88090b2366588d13e39c29cdb11b2fc25c4799e11617a52a4e17e4988d9332cc33c9510a19642cad0d70830fe6592511617a9390912a2fc428cf10b19e1acb52ac23c5e8479330b6678d747c4c44690b26a14a42d270a64248f88b8a1a165e85699e10a538999310ce46cd299d32a624c095d11623c4397130a4dcbc96a296b6883a3a2664c484a4a0931b6bc91311a0745183f95a21c428750e2a698e14d174a88cacc8a088b0616d42bcf31262ac2625f8931368b8db12722645c568bf156678a30c72366d4308a619e4289392e1271d525067a4e4a85e93e0712950913115a2ccaa94e194e30cb0c715eb29191461543343b88705531c3911a1643882881acab07635c3911a36cad0932f436c4b95b15e2f4a89371e6308a18519660725e44983b21e4dc798d728645cad17a6785e88b21245c309c61c650c2b4db1561165995516a10e878d30ab39c2c8669ae15c14c718cf10e2ac48c8b28c33c954042ac32c71aa21564d47198e3285d44bc899171ce35c8c8190fe1643512e185011c628c3885a89393e2e8db15a2540e8210d20e26688523d7d)))))
(br 72
(br 132
(k 9 38 0x8588586d956938931461cea59961968b85fa0e22c4cd4721e23641d1f0518cb0e224ca9961216a59d619657839d272161744d90f1d628c498af27c39c7504cd2732c4d88d21e47cb308995a23c4d8279b629c3a816a558b311e19c56a1622c5394313e4c48d91732c8785a9d641c5189331c14c5697d0d22cc36cab0bf0a439c5d09d2bc2fc7d4540fe42c658651b67385109d2cc5387512a3082d44995a4b83a8ab059a166388b97e056ae84eaaa58450d3120e1fc42c8b14e18ca50739462d442cb312656ca88af13e29cef0c72161d451840855a4e1843a89f32cd710b22e7180752ac438cb0e285a4e1fc269071de43c578bf1c61848f9a60cb2048587106996a32c3f91e0ef2fc8f96b0ce1f44788b38c4d8b793e2c25985695e09e27c650b31d41a642d4b15a1fcab09b15a638ae8478711964bc9893313643cd6a964e8a7274558550da1f413a5f91e38e5985296a0b091e52aea704275a9079204ca97902b134164150bc9963483916515e2cc348290f23a8274b51c414aa8a6e1662bc610164a516636c2535a1043cb0a15e27c53ada0e22cc2b83a8ce26c2a86d0fa194b689e2ba0e2145515f45945f84e96613a5789b0722ca558e35242748987549432c52cb315e26c32a9a25e2ccc70ab0395f4a68e317e6644d8988ca31c408ba22614a5f82fd792ac578c713a21cad49c1a65289d18e35c5587d04f3bc8594631a184b28d715e23c409510ea1f45587925c0fa2ac9d0d210e3088110b1ce2e829454cf03f877a5648d151a644c6d92711545c8781969987f276b088b16a48ccc92541c31c2043e8b515e1dc3f8d716632d2f09b15ccf03a9564f86991321e41d370870cb24d1b1611155044544b84f31c5d5511515348d9490ae2cc35cab18d1850b0878d72ea44c658db18e25c8a99942c42c7f09a0fe21c8b8f20fa49ccf04d2d49891e0cf4dc1348f18e18448c6da2a29a2d51b47cbd)
(br 140
(br 94
(k 7 19 0x3bca39170fabe88123e6d47527e53ca9867a4a6b55d2da03222d4111b27e1468793302945c4391307d11616443aa60fa4b83925e175010c711646c40a6a1de196878479ad2261168590f0f224c4392513c4053f10125c5302788b0fa3a89727e31d1d1012d45bc1c6878cb52c13c8b16f5f413d532c208b23d270d72161f4ab10f25c5753f1022d551)
(k 9 26 0x2f22cca592722e59440a6645d3113a5387d1161964788110b594ab21e3bc1ad0b24e23cab10b19a4986388f40439c6693a1565987390e20252c8b2b43349388598e4f82895e47414e6386d8cb27e43d0b2d43348b88715e1962ad0b29619a938ef16aad89389389399a73aa20569567389d0e731c4387d22e3bc5a91d15ea381ae8595a274939a60ab46c7587d12a52c428d322e1b69390f0e23bc408af1d40d636c5398e334328b323a1d44ea3e1161d4538ab296214388d324e4c45785050b35c8f91729432c0fa8f96127652c8d8ab3ac89845c6d95a2bc5187d0cd27c36ceb14a26d330eb22c8e92516a13336c1d86723a1d44f8ab10a2943f89b19a1f44e8a329c36c499ae15a698ef21e5f8639c61374cc39c9324e23a4a89f0bf2662bd0f0bf21c23c4f83595621c4b96a0932fc568af33e39ca088b24e21c4fa3e24e32c5f88512e52c3a8e322e6d8498db10e26c4594b29238c53a361c6598a321644cf30f30a511e31c2fc9d1843cc4f09f1666683495610b204498d723e39c34cf308345c24ca70ab3345795a14a0fe5a99611e2745a8cb15e36c294ad0cb1942d42263097e31c3a89d2041a65a94f12648c6592523a36c5791752c2044f08f15a66a7e1ce44c8594622c17e9986595a15a638a311614a5985692e0212043b1794943e8ae8c7166614a491d24a5a84f99a2a23286586710e2b45193a8787195107127431d0f0bf27c8f8598c7106778db16544c5052507514a798a0855aa256822cbf15644ce70b314131c6585057538c595370ca0f2504504b50611d48993a04a2e8575656142b56d175404c69251a42b4638710fa1d4578791b61757d0ef16a3cc56a9211638c698390a221c3899a0e23cd1d49ccf))
(k 9 28 0x1ce9887f0ad0b31c61fc6b9b65346391a1d407e23cdb33429c870b324c4a88a853a62678988bf1e65f45991324619c5194d27c29a4984793e274be8812d4274718b518e28ca50f311a4d47d14d1e62ba669752c21ce8a94b1c69286d8679e68e84e88118e38cae86911635ca688596aaa88b84e82fc9d27c4386511e1a63347523a538519260db334c71ae1c64043f89d11e5687d07d0cb15a1467189f45428c7509f45c6384f2f429c950538cb3cc4e94a17e1d643d3323e2024f85509d494234e311736c531061743387728e47c7190715a404c711e0db2b4738d70ae194234c711e1d4710bf1fc4a8ef1361563cca50db18e3bcb309f34c36c73a1634822a5e819a2e1a4be8651e47383493a2b45785398e42c1f51d156286a094d24a6785f90f19e2bc5e8eb0a515a2bc328ab19a2789f22d692a218411613c2752739c6b8d31c61991ae2bc3f93f4cc4397a0b24b88522a1160e322cad1660ee5e88512e13a8a9b617e4f81644587f2b43a8652ea454699e61e62b4458870af2749289b0a239c428950e71743288f0ea30843c6b0fe156978838ab1e635cdb17e0ce4f9472d41a42cc5589f15e26ccb04d0c2274ad1e638c3a83489f23c2ccbd1462148a99e1de13c758d71a61ae41cdb0a23cc8a8bf0ca39c4a8fa17a5d4404cb9751972342b94f1cecc81dcbd31c4f9792ca104094b512a5448a8750ca148a72c215a22c4d9330fa23c4cc809371ae1b624cc709333c4796a19e798a312a08f2d46587d24a0a27388b1c628c23c5d1e64f852d790a70a4518e712627c9287d2340a732d271d41c6c689f20e1746583a91e31c4cca32f41462cc7d1ce2b42fc3a8659665385ea4a8a89786599e2547183a9b6494458a31e61f4274931942ba5e871a4a4b8f207f2fc24c679661c624c5993e31c2cc9b1461168086793a0b30f29983908d1f4db06918436c4794e0611a4ad33549)))
(k 0 0 0x0))))))))))
(br 100
(br 131
(br 132
(k 9 26 0x47c5bc5942ecd111a1c4b699e46c55d1f266918a726e31c31c3094d4bc2a673aa21b646d3b016e3a946334ba95118e17231c548db26e5352f28428b4208f49d611470c7196b091f15f23c47ccf13b554b69c129a176a881d5652ac53537095144f90ab25e1b5284752c24cc9b94d2da19e288a70a15455905d9b249cb388192750c33d232a228ca98af1512ac24eb29752e428c28d331d65448f0519592ecfb0578e227c14a1297249c2ecb703a8e2639c10b9122d08408910c25456d0bb1044bccf1b28f821c5195927662cbe92b59448cd92c249c8baaaa087384ed4313654cdb2c628c5bcfb0eb4bc558cb08bb028d897aea25e9c88bac24dc33d130ef28646cb68cb29e5949c9131ce9986791f1761fc69d411564ad51050a862dc658a313622e899513644ec2a265a5e8785d88f99e9385f88f8a325644cdb1962ac8b84d8a539c2ecb719e2265e811d6122e2ec9c8e723e508408712a4f94f40db1d4f9564c2855ade6c4998ef1d627e979421f43c83093203a9f25e44f8671ce40c308519b65096733c2887115209b1b653c2a85d3e41fc9999e2343166786b17e3ac548cb1321f55b0bb5bc57d471de19e5b82044d27c44d515842c22c2b399e284739221ce27a7c9471d62a26da3e19e40c5d8ab1064ccd10a125e544d9015cd923e3346d942184ba8711225e4998a931a91a4a099a2e32ca892713b36d412de2f44886395e564d08590b754c538a095616ec08544cf2263acca9653025091b2f224a5549c99512a5f4d10499d64fc3588314e28e7d8bf23e45c6d8cb0d146c9982b976738a90db27653cb28fb2722444e5412e515)
(br 124
(k 9 31 0x28c830b12e45f8b70d219e27c811961f6534890a531c4b87d9521b42c2309490815448d0b924411b584309792b20ea154354cc958a71222a4ae94d28447c30b0204a5854105656127651ca98ab19655473941236998334a09765349d95326e2bc999f619e9782943089f1c431ca120646d1f11b09e5058102a4db0db49ca11b2539490a71274ccce9122c225e89a7a0db46c505272269585b8309762fc5292b29229d510891564d45b8c717a6048f91b0825245487d8e2288a091f1274cc9e9532923649ba469c91708b9332ecd888121e1764cc7989f16e204e714640c6788b8bb31c6588b8cf4dc45ca098131a2c4a69492f25442ed2324e55865a362a20ba42cb116e2a45094e1429ca5a2a247ca38811ce1613ed3d17e36c36ca70bb23e51845d8124414e6d9620e72ce5d9511b62fc710a722e2045596732c2c4539b222e31ccf4747f18e2f8c75842ed0b18326ca99371590d923cb10a224e3489f0c72bc13cbf33211e3c82847522421c9696e0ec2482fd5920416223da11342365d83a99e664be8c712e27c4bca715f1628f88da16162408308875842c53516ed885890b05518e2b24d8588765d8ba90228e33cb711b2068b84395e0d651cbf23e468d2842c9696249ccc9390b10fe1d46118e1492c4796842c869082144584810bb214684a592d27a5649c96e2245d1351a15a49109b97e2ec5ba8223654ca592f28e48c818971ce3cc488fb2b22bc8f9372162fca489ea8227c538791125e828c4cda10a248c3087395e2fc750d220431c9107f5045a441849256214518bf15e1a44b88712d49c5399926a5041897627c449720a71844d89132c09b26a244a124e678410b22e48592b17a6c45f88714e2c4269990921a4245410a21624089c9125584388508d32c10e469b6104234af17a1a4558912a525)
(br 156
(br 142
(k 9 30 0x4c99e3bc1d8bf19607d544511ce2dc1453b1b648c758758db1463054711a2549e8db5442ad2f15e39c5b94b24629e9d8b7a2a7d85853d14e4541c87d09a664208920ce264610b09f607e7b8e211227a30a6794229c2e88d4941b4519130448a724e3bca12ad3712326e2dc4d8ef15244ca58b0af2c08294b922a104608cf5043bc5c851932174264eb0891544a83f94a29c468a934456c918d1196246678559f64549796927e1568985d8d63aca588908524c548c10b729c3ec928eb4dc1ac8a93717251848d791f624c3591316e28cf715c2dc3ecb927aa181a2518a927a304508eb1de1828a95650c5c82aceb2dc6d8a70eb22a1d69b9572d27daa60bf2c25fc51cd159cc789ea9e10e81840c7f17e539530b70fb67c5f9ee2d29f8db1de22a32c738db1a22f45f9d68d82945397628ca3a3e0fa0a1495a1302504a88a73641123044f9f6142538930a25043dc6115f4f44f5250bb364365131150ce688518d947c28c9d99e226978538429426242888936cc7)
(k 9 35 0x2a21fc7795912b22647d9928e334ba95b2ae5649e9e61412ec5055748c4954f14150c3587da964fc55cf70a736c48d4d1961e675846a2624699891a564bd6f1470a333ca0aa62820b733d2326653428cf709b36ca88a70a94bcab0ab30436419e9293311217655c99aa244c7b81462b94117e929b22a45455f1b6ac8cca7a50caa94d25e5b4c0a6e0aba9a2baa08a75bc8f8b927a5b4aa9372ea54c99a4e59451c28e798bb2842e5411526c44cd2f095144208a8879a822f43c8cb19e36c6c8a91846084d92b25e2544942896e18c4f8a928236cab04c9e6284a996513ec085b52f34411e73a6e8a86852518922a739b13024ccb2a3614e344509232823cca88cf25e5353b0a38ea5e4939a5141364ce95d2aa5b4539432664f48989325e27ca891b2ca4ed61099a26494c705594e27691844cf328214e6d8919ce5d8c5850b02524899612a27b85e8db0a129c738d146c14e6d4a10bb344a88689126785444c84116e5c8cd0d2224308790fa2f4578bf36217ea085c9a22a4608cf47c2826d98e23639c46cdb23535))
(br 164
(br 142
(k 8 28 0x5049283c8a940c6585d0ab28c910ab0b428c4124a48c2f268a36b3868afa36415e638c21222883e8494911a232c5e89f1b22364bc4d94631c46c6159c570450f2134a78511a21a43697224ad088da1e1325389db6231a244bc96136253453b024dc2fc4a91b112176518af17a18e6790f22a3644ca861322c868846a4a5889291529e364d09b128214c9b8b114e608e198108709e5d89b1d627c638439b6162a988da6e58ca589ea2a24e9d863a1e4bc4bcaf08d8ae7385d8db10a5c9f6057afa2e8952c65ac1a21967d9225b44d8a70522541cac204ad8840cab4943ed53055a4a5f4d8af2184304b128623551)
(k 9 27 0x5f8db46cca90b25e2f29a95912d14d604b909954c46c9aa6e5946057d0d149ca88978db28e4ec7d90b11a24e9b89aa36b08488b0a6a6383ed2721e2c247879953604625a12561a4739231629e85591b2a248c8512d11e6bc979231f62869595512d59c265531274dc49d7d2d231c9da825d424e9a88713e5549589a9ce26a9b9a110b2c29e89391e54cac88da8e24e97865a1e1564dcaaa8225a918fb304588ab2ea52cad959362344a89e64bc6094126a4ec9184885448f5e4a986b1ce36c65a1602208591e1f5a10c14ed7d1a2182d896146c2fc55999153504a88d117a5845e51b0b414ebc8bb31c2c42ed0b13221c978bf19648cd91790ab146be9d1062234209510a22c8588489562f24f8bd14e52c518af14131c2c8d120643ccf1411222c453ce70b148c4c85894e2f6e08d119a5442a93513e2245e9721b146c558c11d632c2c4308cf704d398d33254c28d611612e433d3d1b625aa08744d10fa54cbe91240c36c819335443acd90d131d671471e629c4f8af10e4ec9788594652c6d93f13539ca992320643c5851b1d632cfb49413649c5784a906344548c11725ac8f1332fc499031ee3ec4cc4cd4124e758bb19624e4cca885bd3324e54d0b1f65585bd2736c0cf42c8796715eb799513e2de6d8e71525552d085156958624928d12aa50c9994f27e85a36196236558db19e9d8a094314112b5450b15151c169034dc174214559a220c498169411d4c08cf17a234504b931d15))
(br 141
(k 0 0 0x0)
(br 160
(br 142
(k 8 23 0x7d95327e50c9192d2d255c136409d649c2fc830a32443ad0304293e0c6294a336c4dc970b91467382dd53206778a58bf14636d611150fb2ae214b90d61f46c97610b204cb0db33c17628c852bc42c5f8939961021ac2989712a27c5f8931511f42fd6f04d4b4a583f92716e8a9ee1327783f90b3445e4529171326784a9761d62088b8c12c4ab0850932dc53d4313e5a45a5791762d252c6da7e10ab18acb420bb215570fb3043dca30bb23e33cb394b49c4552d09b364c7)
(k 9 21 0x2668fb324c8af18e1c45f8bb0997645e436cbb2165f4b38fb5843a8cc982938585992de53cab98b32a5b49f9896c409947cb927ec095916127e52c55ad236a4cc2accb13e8b82e4a50925a4b10751f64cc469b11561840947d54449c32c35a16146818818b92ec40c9f15e29e49c5d89f23c49cc70af16e2ed3f0d927a2bd751271765584f8ab26e23c6396933c5a42d217e9b8ba4bc7390b2ead388d09153c4f8a31b629e559629289e8ab12762cc09530f74cc28cb91992c416f605b52aa2c45789b30aab9a112724abc8d92c65d447a4648cb91ee36c6585ca161262dc68956362a8851a4a2de358858f733c172518af58412259cae9031d6344ab1722dcc5a4e0612bc298309723444a96207124a1b4b92ae28c2e4531563444a87d2ec2bc589b21d63cc23d331ce47cc11670be2e4564ef27e6bc42d430e747c758d94ac1363bcab15e1769185d8fa32c4089f12f13e53c919721026784d4bb47c2c2478b09331c4408916842ac6794740c2bcd945c42c8b8418ba49c5181f50b14cbc8d3a4a53c4f4db13e1826c8d131d2d0bb0c715e7d8eb14613225ea191736c1fc978db2ac2ad2d1431762767593f2ca3dc5196e1a2a885789baa64fcb18cf13f12e2f4db1767385591732c31d330bb19e54d271271362dc45c26c51aa62be55855b2ed3893a9e0b1494388bc902305510d391ea188193f7041c5650820ea3ec8f96525e4cc938db2e4659e627cb724e0f31c4b109f3ec16e929ce164208d109f33c4886d9723045bcf71990f75bd2d0369725d82e4bb132998928b399e5e4798688ba22e7d86b0993dcab09f12220497826d331764fd7912a1f69d84a8b2104308489a22e46d8ba8a359454d271ee6385588b92227ccb42d15))
(k 9 32 0x15685976624498a108a1763a87d14a54c3888d1252fc2ad3b2ca5f421612a6a2a62940ea5588d2764d44a976588858f31ee5b86d12d17654cb097d2144d4b90b91254dc17251a6a7383cca347c4dc8f92e0eb25a42c938971f63bc5b9561c42ad530e72e51d12f26a1d45b8bf1d63ec738710924dc428f714e2ec8f95e14e14642d2d12e4fc578f721e23ea398912650cb297d1f624a9391e21614725e478bf1965d52513e4cc2bc5faa6234228fb2765f410b15227c439c10872965b8a74944a8a511a5085d31a26445c4f99520612f4dc0f23a89523d2d246266a985d3043056d05d5d432d7d1511440bb23c9792b276928a726e48cb3896a2e50c7d96d2fa58955092855352509852aa044bc96d2fa14420a9a16214ab220625a79851c5745c25a11e5dab231cb69752ba5f4548a50c22450b0a55543cd0f0bf654176928420bb32627ca193b29629c204a9057294208710c2969952a6214938cf072574be88a2356118905d162ac8691822c2be92314a9e9650469511171149e8493125086394e18e209950a22c4148590e21844c829d515e448a3a6ca8e23c4bcab2da256ae88588f29c4751f0c23ec9394f055aa29d93f3b211ed49d10e76c423d37091156bc85592523a5093322e2646089298e125285a10c126eaa85452b23a31d691590b731d2d0f72e49ea2a14d132509952ba53c7d8f32f25844795508591d4ac559352c22869684752d27e4d4be90f2baa6868a6e12d4d48f93f22a7989691e36d5115348c4dd691594f581)))))))
(br 101
(br 113
(br 123
(k 8 25 0x40ca382ad27085464a185592e5bc9fa2e0fa24d2f0952dc18c4fcb72ec0fa3651721c0fc9904c8890ae8b8912363048a8a725e16e439792262ec5f02b8bd45c8a88b93212f45cab0f230445ca70a72ec8f03ea3a3f89895125e4cca69490fe4d447a1e98a66479291564b45e83ba3251c9d8631172fc3f8a70bd2dc4f496871624047a622ac48b5a429194544a9392260fa14cbc9a1226184c089923429d65292548978ab28c0932c24b48c95218c43a2e2fcb285fa3a54445cbd2821fc519161562625389526a25c478710f246ca184a51726a4e4999192065485287e1524588a94622e2f845ca92069f8124a9234db)
(br 103
(k 8 28 0x2ce489512e25049788711a1324a89309752c2449b1674fc25c9f0a092e1fd0314a28c2aca5903146359430244db27a8b89f12626c918f30a628d3112f21628cba9250924e44c8f311a2244387d29c3c90f1160f24ac4bca310345c9492310f44c1f50b1170ee23c3f95114e1e5150514e429d2716e5e89388494f2061228988ca621ac44d472ac2053f0f222c87af205710e5192712a1325285310a25c44c7d2123884292f12e45c9987f1162ac9c94109f11750c9388b94a4e43c85e8a54d4978ab0fe1574bca340c9d88b88b1467c9290913cc43d2307d44c36c49d171f218c3fa122dcbf03592e50c4988311e2dc3387911217a4589b1321fc61)
(br 95
(k 8 24 0x929190a945445854a1224e898218ae2268e94110318c4fd6b03fa5e2826d90e23a5b8899d616e61884952b298912a3e49991d0ae30c4398128224c97a4610e5d80fe8e9194bc8a889a46304ab097a063e44588489fa829193e14e14e4b8bb13549d4713f3cc2468488493e49c53935052a367c825c7d14a4bc99a2624e558a091b1194d48493340c79a6e08b1526c8bd07246c528b88c20933e48491b4f43a85494e13344d290a94549389e9a125245493a822269a86c915152504488610ea4a4499271415b44a8a514e4688a83e91a13cb711d304214279568b88990328c6241e64b86114e464a90f34bcb28998fe22c214c313554429d1d09114e498455312c222e8c90928a134bc9652a230c998bd26a4bc9f0539e6a482a53112223c59d4311624c4a9a12da49d230a713524c3a98228d0f)
(k 9 33 0x11521613213211d2550b2364b8852622f44a4a928e1872368594123a9782a53723a7c96e24e2643e9092825585e8f20fe4748492217a609331591f23ccbb10b2944589784b9b68181fd0b27c89814a54a6236444caa9331d656ca28851164c43c9774a48c91d13f3e41f84792a0ab25c419330ae1a44587107116149c96933236528eb0ee4753d01f5611564b91331e5bc4f53122a4cc7588b30c44cc10db2f4a51122544c9291265fc2a4812de30c8c8bd1562e64790925a1824a56910a12453c8b28a144759335640ae4b9760c32645489e92a4742f4f911a5b823cb708f29c870eb26297817cb708f2946089b20622c5d8bd2664fc97a822264a4a29152b24cc3c840a625041c4d9113244635030d91372ec950bb122448758989569793e8b84b862c45c11a3589323c572a44d85d2661b5310c2226262978670da2244d8954643cc918fe0a94c4a701f44d12e4f4a90ea44c4489515915929c919b2424810a514d025a5e8b9812a48993e0a914e27d312f429d1d08517a0c261a9208f2a49991d11652412c3593e24c4d8a72443cc5e85ea3aa882f4790c312645c5488f1120ba8594e17a2149912736445c9510b23a8c86b22660a1e1495c42649f26622cc190929a4c4a3))))
(br 85
(br 123
(k 8 24 0xfb2be2326d9411311f4a38a512f5ac6c9811023027d897a6229ea0898a664ac225194744547540c4ccbf11e1024c52916125e544999151026783ed312dc33d3b0990fa2447d86944c304454999221668c92d09114c1f6489322fa3e96f07f27a4b55f1020fe1f54112f4ec8984891324e1f48a91e0d614c504972f2574228810aa6782a8539029488e87d1a50b0979414644652725221cce87d29e4ac8f122624a78950fa25c5395b0864bc8a92b27657c9aa621524649892b10e1f49d92613140ca291918c49c549f63162760cd3111e04755c3e8d246c24c571f64188ca2609144ca792f42c4c42a4d92dd17)
(k 9 25 0x4551709e96640c4bc47a2e12e3b85993e0c64bc7f0972dc54a160c3262978d628ea588a90e22a28e8b93311e20c91929152214db0a89b65784b8b714e7c8b38af24e51cb194b26615c689391b65e45987d23654449c688a94a5130339150c615ca094517a14e3f91b1f248cbc8a5152818852fc10a4c44aa0617eb38a51120852fca90b211710e8192e23c11e19caf94f10e52c99a2e59d1316e5e43f8af1666c89385792745caf88b9524d445493869464bc92b24611729d0308f44c29d370fa0a714123c9742c21c4a96e22e40cb19331ac216344a593149c609190fe2a46d86b1f248c8996631629c949131f25f9e622e1b6364988af24615e8482aa262a24a857a2e9385795215e5b83f8b746cfb1170b71f625ca391346c9309a8751128190b1263eca30a28859228989a90b27cb38c58d60d68c92210b1aca50a73643b893855102264858771a22949711214a0ce9390a2c25349a93906a124988990722054540c42c12a4750349c8b8b714b4649e92b26e4ec4d8862262986d833a069185783490b2324889b16e4189310b089a06938831314641585b1311dc4da6625e244858489b63e48c9092626044d8830c64a442c6b27a24c7f0972164dc3f8358be18c3383388e5188588192a4a4a593516e16c3b8931321ac2452f1b65981fd2707a4a46c88528e45c5b89b12e4e49894b23ccf))
(br 71
(br 141
(k 8 27 0x25e92a169e8b71b226e9789ea2e5944b4a49f260d0f10f464365312722628a94d2961469488b0a721619d2710b2ec16e978a514648ceb1171614244a8a71463e4a694928e464489270712ec4a58118234445d1526252c9710e1162a4db0d92fc8985484548ba864bd291b64cc9b88711749c6252d1221a44bd1929207f1464b4a494514e4cc464811a294893a6e8588ba1e25e9c9133dc3444d87f0a92349886b14e25c3685d12a1d451c6910e14757cc30548c622a4b96e24e458af92745c57c890a9132488448710a74c4bd10b1524c48996922e464c114726642ca50b73e4e7)
(br 183
(k 9 36 0x4bcd799b24e16e7d8bd19e26caf8c126e30c9184a4b724e3f893a4a858f313e39c51867a6652c9e9392623ac2444b88d2a24c4388b895228c2643588912e0f44a8753444d8798f712f42c9189510e5b86898610e30cc1454458938f72523cc9893d1d621c4d9761f622a7994e12542c919f2097a7e798d12621ac4bcf71f60f4608bb2bc4cc1e6a088117a344548c1262918db1b23dc528bb1161f4bf0b70a93ac5f88b17624e678db0c30d64f46d97317e52c7592e1ce5387d8db2bc42cf94244544bcdb1f23cc598bd15227c244e7126204998cf0610e25d85d89f25e51c51a161292c24c8fb116216a39ee34242ca392327e19e97a4e22a3dc859828989b827925019a4a599092324543b8bd0c62b24da1639c89897a4e4c44542dcd94f43e49e93329c12e8592f5ac25a26c359e61324989f21617ab392f51c24e15cf31ce4589290926239d4d084a169184c5151e64dceb0930be4dc319ee8786c8849522165296d126212a08791612f44a48b1294b42f4cf02f4934a41c5133dc30c7989b24620c9995e0bd11a388790a261c3489513d424bb0f729c2049e929152ac896896a167c825d4114a2bc898a91b22c8b09410622bc5d87c8d91323090f49442c5392d24427a59c712aa24c9b93317a604618a724a5651505d8af5c4538d922a494938912243ec5d90921643c4a4f73441c4b098215f10648cfb2ce4cc738db14e33c24cf74c4262548bb10e3042f8309292942f4911595b4578494752523046c92f5042dc578a512218c608948c697a5489b62c3cca746517)
(br 155
(k 8 24 0x2122a4b726627c304a30a32245786b12e2ed1514b29c3ed59127364a388a9ee25ea6839d1533c4947d9b63e4798458f917e3aca692f2ce28c7b91513e49d0f06194626c28ca71321b2548618fe25c948cf176152918430a324633c630a336c5b92f1333dc26c7ba4e16e49c879e68584b87595e36c998cf0bb42c73830d0b1d6878918619d62bc6313f133296878879162fc5d8871d679a2e08d1394a4af13e43c938cf1ee1121a44697619e3dc5d8c32fc0e25d97a1864087b852a162ec4d8692123e4a91092164b49104ca524e45c5090fb544619334541ee33c85aa22f45d8a91462c88591530513)
(br 148
(k 8 26 0x1b20d68a96710e28c3c89709339c5f845d2f49ca28db093a2a4487da8e24e53845cfb2ec49c7d875a2a9987daa21ce8c8b897b2921e46d93d24a48ca19191362a4498b728a1f65d8bf14a7982dd1508d2fc9e96714636c455231022f43e83a85d17a848fe22a2fc28cbd33c46449c5e98314e4549691945c0fa979664e450d571b6232998abac620c5188ba8a22a3f9ee07d12ea092d264f707d36c938f32464f42a4931121ee52841a665445e85b93610a3c85494e27c132308a50626d41f96607e5d8a30a30a91acd10b730d0b075a2e266a794d2ce604b194b2722667b89ca8e0bf5c5450af1eea888587b952264e70f70af4bc1c4a91760fca38c313e2a25f8e70342ce9790b1ce8a85d8f710e2941897a22e5ed270bd33d13)
(k 9 33 0xc229c4988c95e2cc489e6878bd0d92dc4f8a310e4e45f87991911627cb394d25a25c93a2642429cdb11333c3ecbb28253a929999b2c651ca789327e50caa9650849522f4d994316e9e8c133a1494bd2d2e215f494798795644b49392a5047c84fc4f94314e53d2f46449c9f97112e51c5e9832ea554a18d92824248cb2625e464cf01dc7543cc994660449cbb1b644d0b05ba1e49ceb09790f2a217e9988b464aa93d24e2f4578871d652ca69392623ec899ee2ea574849672d65a47990f0754c47592d18d5347d91314e25e5054f0615544b4ac94d212a58539f24fc2643ac989522ae42825a8222c578bb2d2186c382952f3e443d830a94b44d887ae228260a7a19e44c8ca4a2625a450527266a38a084c8c2254174910a913429c3d085304244750549225288d3651709f1f5251263dcc095d29630c3f89908729c3c8590920f4204951512dc224710b70832cd2d1520fa464bb1191526084512516644c48859a325345f8a92ca1e47c83d08a308968538c225a448da17e2a4248eb0624cc5d91a29243cac82e9f22a45e8c12fa594c0a7a21e6885e96513d624bc94129a48c678d9232234929514c4465390a916629c52c5d13333c498859b23ac254bb17a12aa8a12a2915)))))
(br 141
(k 9 30 0x318db08b0692a42f93525215217c87929116528b325e0e7294a3063364364c30630ea42a620c64bca39350d24a44d90b1fc4c87b92f14644c819170f219c4a90f11629c2a53117e14e5290917668828c3185d9ce3ac6d893a2a43c1c4f73129890b0424685f97a1862625385f17e60823461ac229c3e8691362943886d97e39c6109b14e214619131d62cc5185f94a36c289151ce438388a90a924c4c86b07f26c6189517e17e6c88707d0e2126548830993645f89b09b2344c4952dc2647b9a22167c8498a904f3dc6c8991369985e854a6642cc112922424e85885a524640fa5e9ee22422cfb119364364f908b2dc1f43dd3125226c6c87927a464a911927a49c4490310e30c999471b242cc129c810fb24618c5f85f9b614e8185389745c45c930d944c3ac9ea1e0a929c819f221e45c890a70a92dcbb10f4cc1fc4ac930434fc8b8a50a522428d5f0a32ec2942e97e1154c53308108b3454711523257c9f9171526085ba5a14a8985394743c1fcf939c3ec1a51722a09345c21d0322a49d2f05babe4bc818fe44c24c598b743c2dc879132065f881a3213143c43d190fb21eaf92f17e45ce73dc3b0a720622c998d91d60612ccf70e22144d8498f72264cc9395210e519231271d626c4bc8739c2cca495d2624547d8851b222c7c9092464dc17d1760429453889136214d110330c42c7397621612e8a8fb1062ec618a713622cb70f710b45c918ce454bd0b71f44088511a1e4318832c23044587b96616e7d87ba4e08617d3d1121ee3049510b0f2618619271666d90310e216a384a8c116e2164c9091862e8859361b27c85b8989365d8fe216494a69233024d48e8739821829694714a0d6688f91d63ec29d312962dc898759b22624748b8d9226304f743c152ad89729e294538bd1465bc9797927a4a49994710924c45cf718644c40cdb0a945459ceb21e0eb59cb72fc57)
(br 64
(k 9 36 0x464a709f304bf132534364b70911840a48d1522325e8858b214e7b8aca6a1262dc9988d13e3cc92903232534a092326a2f454a6214e448438f710b19e3dc9897a12e8b85b90a1464f88497e0e226c7f12d29a164d91171172a4a70851522fc518a709626c1848497a9e89283dcb72651909989b1d61f48b85396e5e88d0a336421c8513e2e87d909226232519862622a47909f225290d907d0da5447c885134364950c21d43f88997a26c8e93d0bd3dc609290a33ac798424a342c4a49910b0f244c3dca311626c7984f92618404f9b23eab21e49e8930fe0f49892e2f440c7b97e5488586c97e6188589317a7d8798db12724a8b88d1ee4d49491d0bd1462349690f18221e54a1612742479b0e2548c8a891917e36c678859ee234aa8d62322a4f92da08d43c85881a12688a58f30bf40c7c84913d30c998a91ee0f713cc12529884c45489e4a443cc317a61c7c893a125b4fb29c1c4358298fa20c0d6ab95219e5f83587f27c0fa6c8a913c2a4a710b2f41f41f50f22c2fc538aa24e3dc6c8f910629c4590923a43c758bd09a9e88590f26c3ec8490e1d625c7b92a5bac217e1c44f9031f64f49a8a33649391d0a9464b6ac24ac7385f9ee154348870ea2444a45197a1ce84839ca354450c8490b0ee1f4cf087164364f90fb14342d4107d25428cd108d08197e6c98619e32649d0b12a2fc948870a93ec738849d65b839d0b22e2a4c10f91e63dc4f8a91f640d31098a1e4246c8f92162621759d1321334c44890924e4a443d0b1f63dc5b89490913628c3c93d2a42164bd092f56104ba168e8989821522f4488952528c94e01198626c6792928c3e8bd22537)
(br 72
(k 0 0 0x0)
(br 148
(k 9 29 0x7116e2cc9913e28c5396118622e3c85108b9ee184a91361543dc7d0931f65649994a0993dc4f91713628c2cc61246474454af12f2fc2fc510fa584529d60f74545d8bf1661ee548a526630c28d2324a33c8e8a71e66883dca936c2a44691d1661521d44687d3445393139c13c11a309660fa49c4695216c2a53313612e538a31761ee528388a20d6688551868588b8eb25e22e49caf0930d65b851a622fc42ccf05d0a35c4e70aa8483882346110a36d0b1863cd5110b1b23dc4988705f26c3589f07518627cd489324a5f87b99e1321c85490b4543645486b22a42c3ac934bc294a68a30ba24c438850621648a87a19e9581b62e88b5c42c83d1ce30c59aa22a22a4358c310e22c4296b29a164bc9616041f427c8d22a42c9393525630c530610d12a5450b88f71b2528a20a63ca267b8c6a09192260e42a8b48e21f6518791861ee5f9350fb4c456c8d0994542fc899361761550b0c31467384c8af1fc0850fe4c8e71847d90b22a2ec9896e0f72162656129c2142108c94622a9886207910ab08a21ee4542150b14e16e3f945176688518f71e622c6d90b27a1ac4d91307d10a4c91906895e528510a31363895214a42c309192121fc3891554449022e7595e4d4711433dc4cd2730218c3dc7f12626c544db0f733c544f31ce42c539120a18835845b2d24e44986b06e5141fc711173ac42d1d0971662a51311322e524a28a7212104550bb4cc424a30713ec584b892f51c50515112092a16424108cf1f4539331f62244f86b22a23451aa214e1f4a391511a42c8c8458d65149788a8fe0c2a88a0932152108790aa248458a907f455310a909b23415c9914e1e42a8890c4bd)
(k 9 26 0xa322e554899390b21f47d933085a5e40c364d0885a7a8ba1225ac084ca921f29592710948c2a44e4991f645ca4a2a8a94d30a664d88db30245cae87d2063cca19472925c4a2afa0a8a06309394942a28aaca1255453504495eac87c87129245d1d0bf0919762bc368971c449c990991fc458849361165b8f30d917e454c310b109266474a518407f455232f612a8e84a9b20828486d09f25c928610d636c8b88491612aa8a8615e25c5f9a10fa3e4459511b23dd5511522e1171864aa3a5249284d932428a391d1f622a8b828c9742c6c91a2124f48a8612662dc7997aa084f88714939c538bf0a921621d032d2216b0843aa22164cc89a1e14e2bcc30a92167986c88915229d173040924d91513e1442dc8508e164aa88595212c5188489f21c2a4990873dc3ac7b95e0a333ca51f6146544a29552921e4b095909a1849287526a2bc5507f09f42cc310f27242c7b91207510e2394e688799031f657c7393324e30ca09231272ec3cd2d22a22a6d8f70c08bb50c7b8e724657d1d14315e0e24d84d0bf2a4978db1434543653545d31))))))))
(br 121
(br 138
(br 113
(k 8 24 0x21e25c28693a6221eb88aca9e2324382a4a74a443d5115324e21c94a9221e4a45d91b22636c959432b242d6527650436c5da7e2828f85185057b22e5f4c0af642c9593b2e22145d29e9e91b0bb56427aaca7e5945054b0a354447d192525b849d4127e4bca49170b756494a4616e9c84ed1f22e12521c9895221e5388d9724cc47c979462665597e0a3504a887f2521b43c9310a22042cccd0e24e41365193f24e5e8970a32dc2983892a16e4289f9424cccf)
(br 141
(k 7 17 0x5ba768f98913f4e4919271714a42fc4893d12e17e6253125249c50a5e1192dcd915309162569098b12a4abec48fe51c8f9191332729785d91952489898a7629216529c40a625c492836a722a4bf097a56cb831a462929485d92949ce71692e25d4ae923112364a58c4a7a8b8a7927292858949711715a57d)
(br 92
(k 7 23 0x292604b496224449d511514bc7595e3a8ab2fc4b8478852ec2c5550912cc2bcfb1171acba89914624c51d331275941465fa5e28685a821325385785388549c358b746417646424cb72a2a083a9621951c52524e22453a3e2a21625654943c4bc47d514e447ca1)
(br 148
(k 8 25 0x988af071544c0838a2e2dc1741fc97923494a48928fb25ebd93316916e4cc57a2e6c5172a24bc618928822dc598931b1124a4a860e22d2928f242cb11563021f6a89022663685884992f5444d83a9862a2558bb2242c4a8a4e0f25a4ac8712a44c4262b491a3ec5c4e70c252493893aa2144918793021564490a09719f2664d8a317453949246564b287933c23c5d93f19e4cc3c84116650c5f9790922ac5492f4e41592dc549022bc978b328649c990711ce09b2c49704528c5791924e2dc368aaa722642e65f94f28e49c6692f1172bc9ca862967d8939251322c8132a193909a24c678cd2f24fca49312323ec8f10628c439b60bb39c4fd2f17e36c669312cc2fc518d89624082bc5b97e5448c94f16642c739270b34bc21cfb09b0244984d94636c850852ad41)
(k 9 30 0x24e598af1365248990f266604b8897a96594c793f11236c3585785797ea388984893226d0b0af1444bc3895214125c8115129c2a46190b0fb1c4a30a09f658c938eb2ba4cc878a3141205231192a25049cab227e52c4b8a31d65541d94322643c8f92317168c978928b714ebd8492b25d41a81a96636c1748933a588224b125e4cc878bd12225c548a71b68b85b8e70cf5eca1097a6239cad90b22615c9e8fb2862b29988f90b5042fc5b10321c4d85fa8e0a1564978593328b8418e752c2c454a7e1369381525fab642c6d9571325cc2f8a12864ac93917226758a09b20fe2fc9f88f9465b83594323e56c7d8a11714949e9bd43c1ce518630fea788c9125198123e29c9396d2a2574b494f2ca5d4288a12321f69c898a662626d4408856745644c4bd19a174a78890d96848c88d4944bc9395d29e2048c9331b245c711271863ec85933232654c08952b2a48c09322a24e4610c4aa245c5092211229ca58bb22e1b68f88f9f61426c85d8af1d65b90b13d43c0b5495c413111446863152204aea4a0c4de98133a11ab8892a9e19d4c4238e22544c4a10fb266b28a4aea224b11515f436c5786c89b2eca58939d629e85845caf3ec2fd3313328c9ca8247aa614216e2bc938eb146989792e622ea5903266664b7889179594be9232160fb4c4a994b2064b4919a92e6164359335043ad51050a569788b9032de52cb6923266494bc8b72a25f8548a14e453c5d8c30d62fd190a75244bc269661764cc958b72162cc758a356c4bc5bc93a2e4b8a89271664ac9e89b1f62eca590b44cab)))))
(br 129
(k 8 28 0x61a1ea8935135594449471b22ca8594f14249c9582fd1707f29c519b622c958eb47c29cc32fa25c36c14e4da2ea385fac223e498539b213b29c5ecbf17b47cde94f14287847c6d94e44858a4e12e2b287a160b120c8588526a5844985f9462825e899095464cf20443c2fc8119e1028589917a284548a53bc49442d592ec5982cc3b9de2ec6d8a7a2e24aaf88c90e1b6b2933099a325f9561312ec49840a3e3bcb289914a2845592711251c6c8cf16643d231251332ac2ccd911224c67a722962be3bc7c8672ea5355b10236c9784bca71391b62cd3529a3bd1f07f13529cc313751c47cb294725c14e77a160873bc8595615329cd88c11a2464a496119a25c5590b2ea60c4d9470872ed270a12628ba362465784189713328a26c9d93f2365f90f29221c524ef091151584a711948c15c184a74e410a85a4a0ea2944e5412ec4d4928992724486d853a722eca10a8a16688544751f229c858972c4b9)
(br 133
(br 140
(k 7 23 0x5642dc94a96b2a6e2e423cab17657c9982f54b33c23852cb75d40eb69d4b45c0ee518cf22438d7b2561d643c9594353c25a519662b228a22423d7b15256ca793321ea58bb1727788788f39c0948ba7797f18653c1ad3752c4dca30a339cc5a3610a25c5485396616c558a314133d2f024497182558bb14a2a445d2d2ca53ca18b325e28c514e744c25a4dca32825151f)
(br 146
(k 9 28 0x2cccf49c1792c44c95133c5d1bd52ca38b0a2e1567585597a19e8f8a59862e4518a914b24e538759411a224e3f8f91b209392e2e89b2c48f8a91465b8a49a73bc0232c4558790ae584948c191a2e84a48d334428b914e28c5497604697652418a8a2644b93723e29c978851522457113d2962dc8b91f0b4a7a1a2a5a5228c9b8d919a8d84b8938678e71b22cc4769c5b8a315252c66a1e2d21a2358b1284ac8524bb1272964794323e5887726a1fc8b9c61767c92b33215c308518e7252a88990479766887c90228423c408a71421843e8991a215ccf0b92f4758558a712e22cc30bb364890e314911e47c8b96929c77853a1e5c452d510b11042ad592c60b1174b714530c47c7d97615f49cbf9632a239d7512721e9782ea5214525c488a91424ac8799a3ac4b473a2625e518878519ce99af60d798b49c19ce7524a08599de3642d8f90cd2dc52563059a4e5046691f2a262ca199e28439ca30a11412dceb0a12ec3ad290b11722ec3e9434cc252a5975053966a48cd46c334519330911292ccc59591424cca72ad4f)
(k 9 29 0x19e14e2cc978f230c5d94119a3bc7389396e19e358958cf56421e9b94628230c9b8a51422ec514b91125c4758d11b229c878a89464bd1f0bb2ac33caca26060ab26c87919a2e49e94f1ce29c68a2e07f304304a7302344388d916e33456d6123e8da2e9f96e30c9b8b31f649c999510ef53cb28a308939c338b11322245d8ab2b22e9692924cc5c53511f25e28c52c5c96e39c710b75949eaae16e17626d171cecc88d9812664282ec5d1620cea59b114644c979a20b71744494f2ca39c8f0b70995ec588a309e8e2738344939812645883f94a2e88908c146ce8850f25a49a94538a176cc86127a1c8aa9ad32a6142dd651662ec5954b14624e9e8a2962a08504b726e3bc25d1710a2ac51a561372644b92711a224998b11766781fcb11161e4519331762a4a704099e27a3345d95916226cb708da7a6c4979592fa2ec3888f156204850d12a45285588528a564ef0a35445389205d4f455d1b15226aa78335275ec5ec49d1763427e93aca27a4d4cf08d9495f49b94b6041fc5d8309521c8a78b760c4d4c1aa228c4bc44c8f3ac2ec518cf4cca0ac2948738538572ec3450f11b1c6608779b21462c4cf1521de29c738771a25988789e82ae458d9264518851c61f45d1762a453a524d495895312564b70538b71749e9592964bc599330b7214679f2081584584d131a1329e8c2b8a514ae96d0d15a421431081364ca9c10e25443e58912a284549351825644913f11e564a594317657c47ccf25e1767785d96118259a8209496e39c4791662c598718ce57c9795b1772c65193b0cf52c43d3f26623e758c308b4ac39d1305995534658ca38e323e4ac89916778779292ed7b044a523647c9411665eca48e30e349cad9332563ac5195696975)))
(br 135
(br 140
(k 7 17 0x30c778e728614e978af0c34cc23cbf0bf26c23cb30b733c53c4c45d2ca518978e719e28c8914312a15ea58a896628c6785397e6c4490851665c85bc8f44c26aa58891462965997b06b146b589a8cf22c2249ba360561044c88d9522f4498c151c8b858c4b24e5ec238b31165388988713228c9b38c22c2cd1b2b613560d532762551f)
(k 9 33 0x11e1862bca78a726e6c8bd26a26a16214e479531262fc7594b182254a295b4f4a1852ce30e334e2bc2b95b28e224359351a230cfb4bc38d6552416238ca29375349aad2097945152589b12c25c41a258aa24dc28ca1494b69652ae2f460ab214911e928d126e3bc5f94f0c32bc30ce72ca2a2a289aa4e24d3309a9b2618eb1361e44a8cd2bab08a8a7a24c678a30c12245f96d15156c2dd4317b534de8b0a9e51429d272041522c5250b1344c69c137a594d8969182514492761027c82a52515e2cc9d94d12649d1309e8af2ca5145f8b10ba12529cd1544498cd47c1c630d2530226c5f8d128a8b82c4ad89317e7196f1f2918598e326626c688eb1ce14e6195b2be24a6c91f16e8d8458c109b08a152ac96125ea489eb020d92a56914356c4095104d88b30c6795b26626e539f22921de1664d8ac9022fc23cf926e1023592f22656c9988923ec585b13c50d3b0bf16e758478538b15445294526a6b4249a214d2dc598d11b238c4491327a4d4b08ef46c29c29cd926657a5a0fb51c4f45d28a31223cb13a616223d5114d4cc29c618524b154499a6e05d4dc3104d947116d399e26a494ac94d276bc82e93756c22d6513f11e53453c812768f84089a93d29c6196529e0e57b14b18323c6789129e24c598af27a6c85853508e53c7c8b12be36447d4d11f1b4a495b15d45c1752f2668d82c44d8852b25b8a11224cc528a30b12fc578b348c2cc978932ae574a783e97e2f48b820917126054a505723c3684da6629e508a31f609b09e4b8b325e3bc478779512865298326a6182c4972e228cae96511a4d4ea8bf11b4bc5c497a960672a58729ce34c422c5899d0d256c998a309a0c444892a3e48c7c838926514718bd12e0e2368b099a214b9))
(br 137
(k 9 30 0xa387595649c24e5d82e55311a4bcaf1d611a5f8a312f28e8f85199e26a60a7225c2acd10d955c305171ce0974d42a4bf4dc30c8f90212708b176688fb2ca4fca2aa2304b1055c8b11e21d3911a2649b92f24e25c55d1719e7184d4a88549ce49c4f1516042049918625c208b10b0a4e4bc24ce71512cc718db1862ac3ac8b0bb1567785d97e186588779275143ac8112718513c9760c22425cbb19e68839c4f19e22cb28b1186a587589715e6844d92704f2eccb9432f62c5af0d11352045889728c3bc2ccaf4ac50c4b8e324e2cc2fcbb0af544558a30d627245cb08d110219c9b8e722c36c4c9361b22fd8f12f4ac22c5d8b11a22043386b28a25c17e589ce4bcef55d290978b12767795329a5949a88b1d630c5189eb1251c9b8499ce24438cd92be8d85891e2bc9a8a90715842a8bd1022e4558b49422c23a8d910a5652508f5ac9b89a9862c2a58d09ce604519512ae24e2fc6792f14655c738c326e38d390af1764946191705e9769f8a32ae52c5894726e204a29f61ce8d9f20a94941f4af0af264428199222f6a89711d628c2655712e2a6458979f22ae2ec4b9860af30cc10c34dc51c9a860a8a0a93654b12611e7c8a2a868b85f8ef12225c758d22a22e4a29392362a4608b339d19)
(k 9 27 0x28e38d3126e58861a7a2be8d85da9e0fe91896b421222625f92b2361b89eade26e4b4a70ea29a3082dd3108d29cd912d47c4b446cb722c2ec5595b08f5bc3b96310629cab8b92565785da822ea262244cca7a4bd2729612e2acba85d97e4b4428278bd4fc4888b18b142b189e8b129c4fcaf07f49c4c4cfa3e28a244d90b15649794b4942eca2891312448988bb15e9982a25249aac2514c494e176618cf05392f38d752b215ea5871a4a19e254a5a8224e24436caf1461ac4485d18647c429254cc4bca292726652d174649c89f8a789f95e9e9472b624e6c85d9ce1ceac94b04f3322dc4d96930617495a5216e38d5707f13d2eca58d927ea28a293f1b623857969224174a289a9471f2bd8b1296304c09712d269cac893976538a685d99a5d49394b15314f45c4389b2de4dd3d1b216ea387c8c34bc1462c4b74a447c5385ba7a4bc8ba6a4fc0fe9e88b28e4d49483fa4e162498890f914e51c9c9292ec4884f5352524bca339c2c23044894d49c558b32a663c9f844931624a785dabea4a3629e3e4b7857cb78fe514448e30b74a4ac88745c9c84594663c2ed3f23e36c4fcaf29236497a462be584a492929e2ac4da66544fb))))))
(br 91
(br 125
(br 132
(k 8 26 0x8d8a32d2284bb11e514b795727a2de638919c654429cf92ea24a50d0b13e9b89199a17631c518f92542ec2853d13230c26523177186518b38e328a60c6393d25416663a168f85490b4ec31c2549189f2ec8a86399a252538b3aae4ec85a4e23e42caf8af28a51c4592752c1329490b4bc5d4ae9612ca514a692510e51c4a91b276544ab83f9c622c6393d3ac27c8f94f1261464a97f24a33451cc715e50c2864a85715e2a446cf92464a4bb13714e4f4af94117a53c7c94d286ba89191556428c2bd3752c494494c742c42c53a7619a1748f93b25213c8594b1669389d859a1648c8d89195eab8b78eb1664dcc697529a514ae8cd24a55ca392723647d2f39c31c7c8630bd4950f)
(br 133
(k 7 23 0x1372eca588f07f24e2c46189308f2ec4d89f11d31c52d61256a08638a88fe948b094f51427c5d8c727a928928c713e2551f0a91292152f11d2ce5d4ad8952ba344f71661dc4dd5727a2ac60a2a38cb08c709e47ca592f28c4945e9f211d3450f)
(br 168
(k 6 28 0x43c9c8cd28264c3e8a12ae2549e8949023dcc493b1152e439cc110f47c2557511523c5588aa4e38c4a49593b11e614ae9711ce54d432c24d455cf90f953497945)
(br 135
(k 6 21 0x8bac6474f72564ecbc8572ca2f47c95328a19a3e43094b1ee264a707122e2853524e0f71528b8f928a184cc95326e14cb28a34bc9287ba2a2e430cc7061a6254c4794522a3dc9d92547c30cd1)
(br 139
(k 9 25 0x1ee332938185250311fc2648118224c4a8ab29e56420a2a2b2ae83dd4327c4f5350388b94544094d25e22c2051d26a4dc7196217238c454c725647445893156304a696126ab4846da52de23ac084934258cd884d860aae2f44fb1a0ab92a2ae7b93b62457d4317a4945089f29e8a860a5e29a188468cd14e2829e93512a938235552e2605ad2ea095890fa2048e92517a27a6685b12a4d4a90bb23647c7189f0953356908317622a758a908f5a45a5751434dc5783f98623a2d8b49c65886a5570fa46cd894f19a50cba8bd13e4949792729a2155d0e30bb0812ea4788b18e48c6889b186335572d21564a838d5718624c4a9d61ee589250c153497937565310990a94f54513d1453dc4c46894349c4f4eb11b5843dd2f1992bc1845d11b69446ca1b0230c3dcc711b5a4345590549262e4ad92709322c8f8310ba18c3dc8328a5a46389b14ea58474a28c6a9a31cf713e5a44589b186495630a0a86554549312fe2acb895914b4951509b12615549caf14e2a4b14a424a8d9750b3ac29395925e334578c729647cf9)
(k 9 30 0x24ecf8c328e334a5a8224e408a11413049e9a129e55cc49a91415e45dcf716547c3ac4f8e309f4a4b195b1861469b8bb02e4f7624d18c313e1dc5bd2926e57859c8e97514270475a72af94f0b92be18c3a8e32aa3ac5052911f21ca78c35e447cb78bd29e204b189caf69e8bc894aaa93a4624e0469469ba523dc30d1f31c4dc5bd4357447494831d390ee53c9f09f5d4bf98f27a55ca393724e5753b0b11a24f49c8a15a409c9c657cf71862723acaf8b13529b92948c6395d2aa204a7ae228213626eb3a523349e9572f262438d1f29657493a4a05f4a4509474ac54c9489f24e4949b893af6554b889da72575311b51726849e9b10a2504bc95531e53ca592b2fe6a4949250f74c55907f0952462b92b2ae31c50553093246a789f0a995e3dc4991e11d31d1f0a3a72c4898ab204a8ea63a761294ec9193720455d2739c2c49788e93529651429c5f1164ac9e82fade2a64742cd234bc55d4f3dc19cc311d31c9b898863981474e316311e21c93967139474958a72ac26a1b4a28c726e2ac3f91d4c44c52f34409eafb2a07f474c695d2de51453d230a749cc78e311e5d854d5f5840be5dad20fe53cd3a8e24e38c8ea4a12f4c49589947c28cb08f714d19953c9292b23e29d5f1024c457d6312b52c21498b1a32e39d6909909439d4507b9529a8979451d623c8f8bd4f41fc3a89b11e51c309620a906e7394f1d64587b91f15626c5e88f2ec264b388712f585270a331d290a78c21c48f84394223c47d311475d4a581c87128c475a10a6a3e26e8e9352c4514c6a5e7c8a383f88f0e748c28caa9ee2cc958a398e1a29494f4e43dd3124e47caea2a2461ce0fe4e4b89453dd290f74d44ad1d0bb4dc5e95707f11e5c4ae9392ea56cab88b17a38c9b91523a98894ad22a657d610e72b67c84a8e324e3dcc750d1b))))))
(br 133
(br 146
(k 8 27 0x10a6796714f286519230cf13c9791709b9d63b8a723e11a458b3067a8253c53883166464370a8a8a1fc758418d112e2cc3a8ab13651867a4621454a522d65c91b13e08625e2993d08e27c42923106478458a325a49c8796226e23c508b11565d8204771431ac2f8a796620c4d85c89b1d629c5988527c47d1b05d0d627c8f14f2ec2051939c14227a2e8d64bc5187393e638918a318b47c0fe948c724624e8f8b119a2ac8796629c1fc8308f14e5d92b2c6bd84786b1666183349e8eb22cb187714219a5985098e34420c9b0531042781753d23c25cab0a58308ba598cd14e58d2f0eb21e31c4f8a730c4a46692f48c25c20d4b1522cca99371a21048e91b2c42345897677850c9b26e28c638ab3e40973bca88ab27a11c2793713633c8f91b09708f2645d1ac9387f0994bc23c2ea9e1362ccbd94614620c9f08d1061dc4f88115228cb112f48ce3)
(br 141
(k 8 32 0xfa186388b959459a6a25e18d4bc9f94326ab0838a7a5945184189725e1de548a71464087795614b30e4c9ce25e0baa59a22e29182cd6127a1f43598f13d3bc5393b0ef4bc2051d0ef4d4a28778a9146389ee9489793d5841899923e6048c877a4639d292de49c55995312474ba9652ba51c9bb4225415d5853529e704d08393045c44785c89b1566c45d8c714639c9391f25e949952ba5ac2ad1709929c3e8a29822c24a8519a221e28ca90ef48c8ea5a1c54f4b2873946b483aca1aca31c6195d2d24749b93d166345150469ee264b484648b22a30d4b13628cba8c136447c252a593725eb887194b1de2cc669430e353c93ac20ea2045383932a6c47392a28a28d231290a35551512312a6889da328485e9f21894f48a9611a23bcb892d26a4747b9422aa2524184938a5e4b49353125749e9a11825d4b1)
(br 171
(br 113
(k 7 21 0x2a4608b916648ca884f5091b248ca79352a25089184a8d64f82ea324249518e26e4f8a911e284b199b29e2ac7f12906b2644dc950ce2849191f52c5386c82b98e4d88f906119254ac94b22e4ec599292f611e8a88a9092822848b88492a3589490911c4f8a5937252a789b13727a7588ba6a4b81d48111a4aca88c71062548f85505f33c4549b182166538a126a4b4a30538ba2824a8c126a4b45091f2464ac9b95513693849c830a34a4b1)
(k 9 24 0x4794f1b227c3582494667cb18518711425c8a78a1a5208c4f91621e11624a760834a453976166638a792b14e15ca292356c50c344a311e10c9185f2040d69588f25a48c978a12b65584184d84d9322549b96b22c4dcbb2ce47c2f8918ee1025884594e1f25084d8a712a598958978f72843349926e29c4d8972ac2ec2648b16212a3f92325e25e7b8464951f42c44192e4784184c8924b43a885162254458cd0cd204878a713613650c8f868aca48c9d94f4dc284ab28ccf04b847916a789f26e1fc514a594e28a49c8a93612e9f8a097608b3dc518c70fe2ed1907f11623d0f0c716628c3f84d8a34dcba85194e849ce28253c2852315656c2867b9322861992f09914f184478ab1821ee45842a7a254ac86caa2284589660a65048792f29e9b8a783388f11659ad6246464978548862cd09075232364358ee0811dc9488c936519173ac19a4c8b116656c4f94714645cc312950c20d1723262c8e9932c654c2f8c13dc1292a44649514e418a113e1dcb38b119a5d88b894a8617c9b91f2a6a585d93f19c20c20d2925c8784b84b1b243c2f9372a627c9fa1228663814d292a64b45598b1421dc4f917306758554409064d92f11911e29c639430ce5544583dc6114e2a4be87d2b25a4c091d28a54458a520ea8489f92d212564288c71062c434945156254609514f422d1f08f43cb3424879752fa554ac92b25e4d46091d27e5449483085d3aca284a9662524f8b918e2ec588a730cef))
(k 9 27 0x8ca5a514ba9352a25947b92712d3645193d11925225215c4249e91925a5f47b8461de38d1711933c2ed3b0c34dc45b0618227c6d0b92525853511926a4b4689af27a011a7e2f9691a25bca599712e24cb19af4a4990a893f60d750812a230cae9552d22c46893d0d11025a4ca8a318e948e3051902284a2951424a384ca5a958478b90bb14b3dc2c5514a43dd19316132a38758949de84867a3e21271867929232564b09632fa574aa84111a594a38b0989424c71515d433c4ca6a1d69b89aa2ea0845d0926a7c83e899102574918e313e4645189b061504478a29421c41e83e95219e4183bcf72ec464c11235d47c97a2ca2649f9592762cc4f93d2461a2a78aca1e20c3352b1621c68b94705c946252c692b08f3ac878c71762828b88cab27b88c9828aa864b4a305f24c4f84b8fe17287859a8a1a228cab1421dc2cc8f17b59c3dcc726e1668f823c264b32824ecf714619e24cd126ea18504b348c18e498cd2ba60c158992f648ca58a093514e464b33bc1262cd2925a4648a8cf16228c62cac8d26c855825cf717231cb323e1dc778c110445cf906b18e49c4dc9f29e29e5589394e132519c614e1ee5986c9c62ac4b8a0a562fa7785598e4dc45d551634f43dcd124e5147caea246156518cd15227c2ea1222a4b45c96122e4eca892913e26e638432c6424bd8a321e52cc31930a0a2a1c4ae8b1102544971c612a3b8a791514225c4f8b61c6a184b92928a07c2387704610c7189327e4b48f0a7909464a29552861665e9151422c4a884784b9662c4d4a82a58948c71523045892d0ce1fc9e89f1c69390f14118646484a4621238ca30990b3304409231c6284519561c64f4a595b0ab53d1704c91e38c549092a225c9194f1422ac2f4a34dceb4bc504176a091721e5442c4aca7e18e958ef0b12f2296a8a5aa18f715649d1d))))
(br 135
(k 8 27 0x993ac6188f25647d1b23a28c9d95125e2369595b11b23a4d4a995d1433e44c9254f4495590cd4645c8a9af62867589f29e2567b88c966738464eb2868a853c13cc312614c5e87d2566c5310c25ac92898a3e26468953172455230118a711b1fc95a3e848778872b21d68e9152a24d49591f0ee29c598f72325844792f1f26c83643dd4f23c9594512a11e30cb10eb4243643b1a2186248498ee2fc3bc9b1722765386ca2a50c7ca2e11b09e4acd922a5448f8a71f29b8739092b24bc8b8f91360ea8a8f731c344a896128a204cf)
(br 132
(k 9 30 0x21d170e348c3f8c30e32ec4194f0e329a594459511864a88b9f22cc21c4ec8da9660c5089f2f64e4248618fe48c25cd917645d1f0b3a523e45e8b3a2a6381d42e9c623e4b88b15e3e45d88fa7269492871a36364cb95f2a22f53d04188d0fe46ce30ee31c4d8d11422545d95915e4648a95f18622a9194633438c22e2a4758811f2718b908330c318b325c45d1515612e3ac9d92a4e44d8cd11f28c4dc8b93f0ce918bd1165f827c4a87f1d626422e4aa7a7187512b5649ea2e47c688610fa2649487597e4e44d8bd17447cb31172ec47cd910623ea582fca5a3e5188b15e1762ca4a88b48c66a8625209538d1713e30c278a097e48c6c8548eb18e439391162bc5d8a319a4985193729c12e8d86689b0ba10e71a52186458af11708d46c4a9412a2758a70952860274a4cd17a284bb0950c44f8ac8cd27a9c88d88b1b23ac57a9612927a8b939232494ac94728230cbf3bc45c31c4a4973bc508772462bc4dc57ade1dea1891aca1dea38a30d92fc2ca94a56256a8861a3e3447c8a74bc0b89468da3e17630ca0a7a14648c2653b14212640941254ab83f808cbb11b47d832824dc9d95750cba95911f126a5847cbb1dc4ed2f11523c1726197e0a348d4f093236246949d60bd2ecef11b1763e4ab94b25e16c4789313e5ec4d85d91653c7794e2463acb305da3ea89ce0831665f8ab07f254b592b09da2e4ac7ca7a1666388b8ea1c645c9b15329c5788b08b92a48cbb08d9c648d4b0771366692f49c5944c8a71364e4978ab117284284a319a2f4579231162eccf)
(br 156
(k 7 28 0x991d615e2d64c8a30f72cc234551569184697e304304c31762463048f92946c5054f0f729c30d510f74c430cc715b1762ccd112351c3052b0a994326231ca892b4dc8f9792d2624ac93f494bd27e30468828c3b284bd95718e27c578a92fe53c5992b0d13dc7594112f12546c9912917e9184c92315e52c948a725647c4fa6e236142758f723ce70559ee4743dd2b33d151161f4938ef)
(br 138
(k 9 27 0x8b8344bb4a45f92f0a12ccba847ab23044acab068a62594ae8ab46c45c9494e282309190b91562528d894a564c894aa208f53c2ccf727a25e24c438c21dc358c328e56c46413247a825a43591b4dc26e948949ee4f4ac8470d656c59b024ac30cb12762828e8951420b330d3112b25226e3164991e48c8d89292326c26d5745c49c558a309f30cbf12724aa89d62463024dc5052f13f49c990478b348cc317146c252b8b3a302538a08716246051f1231861c4a791b14e60838aa228417e3dd1d4c427c8f92f4945949191d33c2a42a48526e1b4209690ee988d91144b9810c24a423c990520f7154a114e23a6085f98626c2845044c8e246c87060a826a4235310c24a44c51b0a73dc758c70bf1b45d87509b2145e8ba0e26a49506d2e51738c3ac5887f0d62468c93f12e31ca89310919468f8a712b3dc4acbb0bb49c2ce4bcc7929186988c713218c4d92b11d276a59271314fc4ed191274dc5954711948d1b0eb186504918a72cc12553ceb26e51c3596714247c4651b1414c4688a723ce7)
(k 9 37 0x4f4ab46c63947306c49194c446d2728a66446cd927e52cac82ac4758924e29d312325f4aa96b1722e68da561842048c898a3a5f4a29552465c52906950c30e9497123425c479a20c61824196227c55c968ef1452ac588d929617cb08bf50425a9891b12618446cd928a2345889f2d64fc6895523e50c638b94ec48caf95328a51c2f54d08f50424cc12d62c2ac9192b655ceb03ac8f0764744ac6b276254688a126217323cd91822365393f2864995b23e979ee26d171462cc618538c58830508d93dc8d90a11e11b534f926e50cbb1311044c575041a62608aba7e0374c48d8fe0374b5690a91765385d5313ac5ccaa9992fa1b2968fa1520dc2a48db0231ca18b107d2ed2907ba3a0dc97020ca92ea25c5f89b4c45893d2d22f44aaba2622348e87d14226294895162305270a11621f44aa8a182284c09690f94f44a8da10a25c990f7175304a19bd3621b45d98109555c3dd5d18e5a44a5450f94b54102e4419ee4b9572e22fc5d92d0ee1f4538c712d11a264a28b12a44d8a11842ba25c9f8a71d48e87bb420995758d2525144aa328b85885892a618a338c0d90eaab8a10fa4a4b0927236718234bb3bc20d4d0a14f4a58cd06311a5f83dd1b27e5349494b2be264779262bc3dc8b0ae4dc5c88b98e2ae284b08992ac0ea6c8cd18e2fca194723e2bc938b12464f52f1411628e8949d60994accf16628c618e74d412e2ecac94b18e5e46c93d146718bd49438d51)))))))
(br 96
(br 115
(k 8 30 0x10248c939172b25f4978831268a92b1165143ec29c9990261844a2623e54d1907f1027b8409d6176a489b8bb42c29c8f93143c5988b8a717e49c48cb32865142bd0f12522e7588a8d624ebe88ba6e18677875a321ee455130c32264645f8a722c07e55c751ee3bc292928a329c49a1647853853a6a42c3885749a94e23c488f70cd42c4192b464428bd1424e414e2b97649c4c5431de1225f8539522163dc9c9311f410b08ca72722a4939431de284990bb14648c6193125621c5f93924e4585da2e08f30ceb05898629c458539521869193f23e4949789ea4e7d858a268d83b8b355c2792f29a494a185117a4889710a17c3488310e3ac4bcc30fa28242c9311923614685a3e05d30c3ea7245c22d4707514627249a7a22a224a109f22a9884997e2624545092528222c778fb07549caf0fb1fc4643e89aa724f4a789cb425c442d4126215e8b9153dcc7)
(br 133
(k 9 38 0x14e23ca19672365942a8890da1744a9031954b499830c8f1a717b5c45885d25a599453bc29e59b0611b2cc81abe14e4d93b10f48c95825e4b9665e859a2a07d2cca91030e325ca314f097162929232ac15651c8d8b126a779d61622ac9f08f13d29cfb10f22a9f829d3522a48d3705186b12a2c4e31d62cd1d05e4a72ea20c9192f1564dc9695d1f614e20c7d975494e349c1352cceb3dc38c4ec77922174d096523a4cc7d89b09730c4bc690778c65589f0e32547587789714e5e8b79ee26e43c8d93f4542243a8bd0f72ac7d31c236929031462544f93f23a3ac9592311d3ec8a9760758b10ba559de4d4a18f70e347427cfb0bd47c11e9289725649c8e819c9e93b2a64d4ef47cb30ab91e8a85d9611c65184544a83592222c499661c44bca31ee4d43dc7d09527c4556531d410ca899524a291d26a0fe92861b0651c9b92722624a589510b31441d54127624e31cfb13728c38c9693547c4f84fa060afa1e479d607f27e44c9991b07531ca28950ba4b49196627cef09288f12e134229452562844d8830aa1fc429353bc9194f26e19c4f91d24e454ab05651323e5045889b12e1fc9d92b26e7793523649cbb06722a504b0827c8797b56463a4a1429a91d0f211e58a2e23a282639ee6c821e5198650c2acf70ab0851fceb03e8b33dc5189712a454c70ef1563ac5985189297829c815ac3dc4bc2acf73bc4584a9862be63863a8614e3586394609e4f89b15f12a4287b92e4548f0c31660c6558a34ec29c544ef2f427ccd18313221e4ac9709928ca384797a20c4d93713f4ec46c9a8472564bc9d93718e25c4d88117a77859a3e2965592338c2662f4c72d650c27c7b88b22a598a318628e71a261de2aca90778892ac52c4ba5e2543bcf708931c3aca923e50c5ea2e03a9ee559450da2a44987113618c23c9f0fe28c8f8cd08f08f44c4d8a328647ceb2ed19)
(br 139
(k 9 29 0xf7454bb26622a638af9864544129a684c48293b2164d487122643c5f8f736450d6928a46c1eea08b138c43d6105090323e1ee5f8ea1f44f8cd0da4f4578c314e9a8a28ac8e312251c8f8a717e1c4408819625146686d27a9a915236b88495412362545096124e758578bf0b138c75936115504938acb522beb49252d64bc208891420fee09352c246d1d09aa829685644b4ab3644f8a723626c618a0962778a90758b140c45430c8a8eb23ca688108f29c23d890c358426d0309b2ac2bd270932a4fb081312a2840cbb46c4b853c5e8af1567d98e16215226a3182793f40ca723e0ba9788a8a726c26cc303342794e214470ba514a792743c12e6194117a2449d92f15224d4307931c919c60ab12223c319c650c4a92315257c5789f1365f89d94326656c918d90d22fc48d1b1d67788188317656c5091f11b23c3e88194e2369992b0a93ec3eca188f31c46d270bab1251443d351761628d88d97e0ef2ad5702699a5491d1271de2a54d0bb1f6a185098e7184283321e4fca285b0c61e43691d05246caf95326620c4987f26a1b22289112a1f41f4c73ac2ac43ceb18e176a190325e579ee9884bd8d26a574a08d92862ec8f89f15e23c779450758d91124796b23a17e4f8a909f634a184795e28250c9fa5e7b85390330c364c71b503ea3a5d4beac26a4ca95325e6246352533a1566c8a2a8666459d3544c4cca384790338c1f54523e5d4584d91573dc3654168519)
(k 9 30 0x8b4cc3f93f23e5344d9432a2204b58bf10f38c9314f0bf4ccab0a7926a483eabe266978978931564c8a392f266538a38bf4c4264758a70e22269988b4ec3dcbb0c717e1c6878b149444c6393e12e2365387190a4bc3887f23257c518ab1764e44f8af30c2a271a4e13929c2fd1b13e44c99a2a07b97e938a7a5e24c13c3dcbf17a9a8710719ee9f8a913b2eca185ea4a22c4c8a9a3e0bf38c970a712e18d0f13657c49c5591f132a385f93e17e4947188928e24c8f9d60a743c47c9f30c30caf40c40c40c3dcab2fca387f27e2ec4b92b2de5f4618af26e31cb0a8211531c539611ee09f3dcbb0ab4bc2ac930819567185388798e24c959412265449791f1c63ac579031561c45d98618e18e49cf72d243ca189346cfb0eb08a9ee54c9287f3167d96f143152494938b144c50cc304d5133aca192722a9789b09c95654c9895b28e47c9987f0574dcef0bb1d63646193323e8c87b8c32861fc8a89b11e3ec810c306ca267796626e206778a9a6651c9e91f07d3dc479150fe24cbf0c31ee47c5897129a594a4941262a28599492ae40c23cbf1ee8784388f0f72665582997e156458bd07ba726346c87f2ee594a08fa1de4d859a621313bcc30bf4742cd1f09324a4fc9d91f2ba26c43cc31564cc7b9412c42aca11f624a5d9c621e07f11e559ee55ca38c30f738c518559332ae5f8bb1474643dd1546d23))))
(br 81
(br 151
(br 133
(k 8 23 0x4fa32204929492122e49593318650ca087b8a12642649197122a4a49f36c1667b84093e4b81dc3a8bd1ee75a1e1ee23e2f4db13243c5722610f29c7b9f609647d3b1251122845885b2965dc2f4a71f644c9d94f2527188c853a4a5746c94113e4a45e8a1a662842f50914a1414a4c31413444ecaf96644cc7156162162948aba6e22655859891156479630b343c29c59a661667b8448a11021e4949320fe6684792e1568485997a1323445894a14e50429c8110a2343c87113e25c5e8a531ccf)
(br 140
(k 7 23 0x739868a8a91221ce929391b2684a7871a662d6b084aca733c52892a522b29184cc6188714c7113512550ca793915221c544c3166898c486392311b39d152722949297d2b244c679332c236487a1214a2a408e5c9022286d4912ca42438c711124a49912336c578c30d656c599511567593315d3dcb087398e36467833d6b38c2457d2924d492929256a081d4a724a14e5d4a0aa22a4f9)
(k 9 33 0x11f0f925643d251f61226d85ea4629c8e86ca362c2a08c30f910348c7b91f2824748d9623448aaae618d90be58ca59335442950915143c2c44f2761dc9587392e3e491857a060af3ec2b93e1d67b84c551276172849152526d91b075252294e308711223e6888f12a24ccf0738a64246892923630cbf11331c212b6836c7524494891a824ac43cf705309f495150448a66788a903252276849a2a185c8eb1c630c9c91b2644947d83d10e13c9a8a519e1145087d91e4e44c97a3886d4751224c4a084518634438cd91621c87d91b10a2a28788da2a14e8185f0e725c30c6b11f4ac4247395e08da128f88f9b6758758579b62b86d9662be0ea7397e1a22c48495616667836cfb0a50fb46c118bf17a5b49190f39c3588d9233ac558d919e4787d91b22a33d290eb1b62fc8f87d9ce33c95a862821266890f19e2a646c5c8b340cf70818b93ec8a8bf19e262879c63f821d0f2663445992b1f21f28987f15e3ec618879ce36c2bceb14b3646cc879ee2629189889b94b2a6a88f72c65bd1f14946c46c618b34e415c4091f15b4c4598f71b63ec2b0a890244cb19332925bc9c9615ec29c9283aa626386d9235044e48f098a4a30c6391b29e4cc4c9394544e499a520b339c5f847c8f30c4dd231293ec4f8a719e584638479b643c818a88a898640c6d8c72048da121133ac478aba462522ccfb2c62464254b0a74ac5851d1f21ce3ad0f03b33c23cdb0b33dc26e3dc8140c30c39cdb2b63dc9a96129253c5f9131f64ac818b346c236478f717e63abe2063448a84b88f3ac918f91373ec43d6316d4cca98e711531c4948aa1223e44d291153dd4323424a3c8599a211a588a112220438c7707d9b625c879091c43588493e1d638cbf0852aca9)))
(br 141
(k 9 26 0x4ecc70a192d30a10626ebb8c342c29d3547c50c5553729221c9c91e6d8439520a72162c4199352e66d90324c30c23cdb25cb786d8fe216a791311f3ec7586185e9c64244c8632ee1fc38c8f2be4c4438b343c1f6639295341092622a48c94308591e2ee4188726a40ca6abe6d86d8fe44c878d147c9caa627631d1d11f1c64a4bf0db2ac1b230cbf48c454539062cc9693b18e858a127214e9884c9a21669186d90e24c8e89b9564ac9981c4c71325344b93125648d0f11d276718439762864c51f12321e40cbf0bf21e23c8c8a112234443a2616748cfb3dc57c999491752329d823d312a42a54d13b50c1d4262848a907f29a12aca7c88a9120a1a5284b022860bf4551948c1d4a189b22a508949ee22a2a4d107f2be8e89292d1714a4919330a93449d95b0a14dc284bb2928589d88fa16224918f710926229ca497d1328a91d29a488a18d114e3dcb292326e4c44a53b29a3e44d9620a717e3f853a3e9a85c5292ce4dc9e8f723e1624544391a4ec3386b31e18c4584f23a2a49aa262be3ac57c09eafb1e618a913619c6389ab4648c59c49a8622cfb0b10ba2666189297a1ac89889a7a11224cc70853dc5492343ce7)
(br 161
(br 115
(k 8 25 0x2f5292663e489a120e4ab8689122ae4cd3d068a722ed250f9284489491294644a4b1091a26678898b14ec1a22448f8b112689858a4696894919266344f7068a3e574a48bb1ee4cc948fb0fe55d350852522261583d1421129b8811d62a44b87f17648d1d03fa1298891861a3e18e598af126296678990934244da1e0752a68f8c727223e8c8910c63449a9311f64a44c93b25a494678b11ee47442a820b325c4284498e18e9984baba0fe1b84288a33c1b64087a172214711420852044f9a218e344a512912e4ccb106d90626ccd03d0813344289909b36caea6e13623cfb0b12524dc24c632a40e2848fb26631c508f72ed0b)
(k 9 34 0x40d1d53c9e93123226ce311e4acbe8b92c657c6896f2a631c33d2d25210b0d14a45f89b33ca98b918e8a824a478afa5253498a9e60cb18f91722fcad96b13699860d0b42425231cb399e5d84b8c610921663967132498c316744c578fb05c4579f62f44990931cab8b317e40c112639570ae3eca790938d0f12915719d2310b25217224625d1f1f64f8bf2fa54c4a51d2c209491d25c42d0f06e3ec9f38c2524f91d2164ec57aee18ceb03f831d2d42c5896f23a52c9991947c27d0310359c5791512e3ecdb0c086da667d8a12e2584ac9511f2252849312724b49a81ac9f47427d1912e2c427c4e442485a3e1d4b9266254548b114226ce30ae1fc23a2a46691f1624f8af1f2878478af3ac91822d2312e4cc639351f2474bf10b44c0d116225c2fa162de928f926c43c2323e10a258c386e5ec4f9632ee4ec359390bd44c7189c91629426c9915e2fc9199e1f257c5793b17e81a6e0810bf2265ca465f463891a6e5d4a792b2b2544b194d2c236442c6d93b2464ac3f8990db2a433a688c70fe8a83597e152c3a521d61a28aaba10a454598c717e22a94a32141252344b192b29e28258a2a44ca68a527a1b6579571523acb09f617218e9495b27a5345f95d4cc16631d0b4d42e49705324657cb78c7082282ae9350cf0e2ab92b25a36c8c8a12ec2ec5c87529e2645787f2761d6318a10b92fc4589b9712be6388a99e252958389b63648c95d2664d539097141454998c71768f87d94138c276255154c448c464c743c19e6d91f40cf7))
(br 156
(k 9 23 0x1231861fc4f91923a2bc7c8871664cc7d844cc32ee5aca98ab1f224cc726a4ec48d0314e2469889b923284958639b624629a1862b8b957ca882bd5f4a49d83b85ca065f86d96f3e4545130fb29c2942fd4114e1e47c88d2e2344b7a6a23a44c8498e33c15127c9b88f13733c7114260c208c738c23c428bf19a2644689523a3445087d94e54838c4d49f1c44784118e29d1947c2e4af88f071ada8e8a0aba53ca6871a5a4acb088ca621529d84585fa76a8a464ecaf9852925c4b595d17a504a992b25a4643115118e2fd3308b33c38c9188f27631c5588aa6233c99881a32298a709b9526888193b1512ac4ad130f229c6888d4d46d457c454d10ea214249590fe5044591d1b229c9991f1b6a884126a2ad293dc26c23c4dc4d8bb285231232a42853509b4a44555f2662e24d53b11547424809446a5254c928f72b22948e935276a882247baa25c84c89b84d98626e4cd5f14e574573125b41528a91e1866393b1294d4224b93444ec57d374c41fc8a95d25a3e42a87530a5e41c92523a19e4d93b2da3dc248bd0824d54108f13221448d1323a13218935464e7)
(k 9 30 0x9993b14e4a4678a125a2c45c4892963450b067a164c4958a14244c4e309b48c14e44aa219e8e9030539632de226a591d10b4cc3f8c709118e5999e6242ad030764c444c599c65ec96a9e2265f89b95e2a43e440c6789ea1213e71a161c67d89710330c3ed6327614ea5881a2625248caf1512fcb786795f1f636cc715f29a4ed3314117e2a49d93d26e4a4988c747448d1547c19e818b311d2167196725644c9494b12e3ec578c726e9a840c6d92927a52d1f15e4748992b3ac23c33c71a6e30c8e9352762242c92b2a24b4ce8f915e19e819132f22cc75a3219e52c5451d1425c44793d1d62664ac9a8892e2a49311ad0c35accb8a926a4f45087910e23d371711867d84786310e4c45f8c753ca68a4a461864f4af8c71f64cca69314250f26e2ec9194b11253c4697d18e8a82c491a2a61c9e94b2ae94891ab22e4508d11234c45454d151624ae88fa762a28994914b3e43ec3f889aa24dc6395307a48d331134b45044c8b914e224ae95925a54484a322322351d1514d44cc8ea1e0751128a8551152042b89492e28463899058a524695d07a10253819c8f1425e8850813340915454913250468929212214b90b90b31d4879d61625047d8a72ba284bb42ce7)))))
(br 76
(br 141
(k 8 26 0x5c86b08d0da4891d14f14f38c24ca292e4e48990308736c40c5d26a4ecb88818ae778db22a4fc84871a4e1c6878d92448f96625e43c40cef48c48c36c9728429c3f92326c25e599f614e4a429cb945c0db2e4a71b23344288b0a72a48108588707dac21b2859ee4ec6d9152cc4e4a10f743c8f92322e1fc409d612e25e13323cf703187f3dc7790211e6685908249c4d8950f7284eb14e1ee818479f60661144791736cab0e20f72ccd114912e2a4689ce2c243c5c8369192c214e878fb2861f4738952049184391626ca48d12721ce428cd1662acc3)
(br 151
(br 104
(k 6 17 0x1d69498622a9c9130af4d45087595629c879490f242c29ccf053922598948759031f655a4e234252578e726e454a90c32063dcef)
(br 184
(k 8 32 0x36c1fcc31de54c7191e5145e85799a30841119214548310521f436c62c8f206454b328a424b78372c64ec89a160ec758a510e24c3f9170852a4579221b630ca29ce25444844caf0af47c4893f21e15cb08d91ee2f47789721640c4a94513e388244b31ee43c5799e0c308e2342b95e40c9a90b17a3bc6789110a2a42a4e34dc2bc12e8992d19a27c7b8fb22e1d42ccaf584148850fa0d652c8c9151ee4ec7d89f11a3bc858e206127227c5991e2a44b8a710a6d836caf22429c464af1f639c429391de454209869483f83dd0b22612c2093b2060dcb58a51f648c8b87d9b60fe3e89f24423c5110b214578a90ee2544495602891e11c679030fe558a90e22f48105647f364a18e711a43c858fb1b62144b92514e2cca1)
(k 9 34 0x35859cb299e364479150af22a2441b2c494949da11122468c95615e948358c21de2acc30af1221e4428951124d49307d2f4538244ab10a4a48990f0922bca28792a65988a836d411862447f1413bc9a83f8a09de2ac6192608e3bd2718929c449720779662e4b29451f627c2447710a30c3e8a49b22546685997a0c323cdb50494a160ab0ba21c3693926a4a4528d912aa08124368892ac308fe10e5c8c314e43c3c88538c288488a084a99e27c7d8489ee44cab07f184465291122f4538d920438ccc9662bc30848a16a082d07615c188d9175232a4857a6e16638c850fe54ca29291294244a8c30922245e810a6d8599ce3bc858e3156295411094a4618892e419a208892929c81d4910679225590f0fe364aa8af22639c6d95328a0849c84917a30c28b121e4538722822cc2524e4a4ade45c428790ce104a99450d638c5e8c22449b8951b229c4491a02b8b924c8791d20654c4893718644c4495e204778e30bd33c3c8d91c45482164b95621c7d8f725a46410a779661b28787194e04125d4903dd893bc8b8b910b27c439130ab4244696524463443d654749c81d46110a3ec25cc313938d290e310e5e84a4a7061887206778a726a144b312a27c9c8711e430c3ecab334252599172a411317d24ceb24e94847a2e27c489031562845c95e05d0fe38c9f95d29613d0b1de1dc4a8870f250c8e86b01d4b32443b85112a2844294310e1843fa0646466893047a264b89391d22e7b88d0e211e284bd0f72bc2cd0f33c23c859170fb2c65ccf710b25ca98578f726a4b4a28811d6a1829a6e2168188d0a710245d251172327182bca38a10ee38c859262051311708542c899030b32bc4e4579426784791712e6188c9272262cc9f36d61)))
(br 156
(k 9 26 0x7109f17148c3bc931b633c0ef54d6113e59a261de47ce30ef24e558a70af09336c9a8b314e38cfb11314e33d3b0678e311629c7794258446a06046a260e27790315629d7130c09e3dd7125649c538cf0b31528f92d276124e70ab0ab11325a77ac24fc3dd370eb3ec2ad2723e1c6538c31ce8e88e847caf17a388ab46415e2322844fae21e4428a948c076284b48d927e579432663ec8f8cf51c8184914e0fe558b31714ec618b923a8a83f9031267391926a474939030fe1d648c739721ee41857986126778c21de1295912a1152bc410778c24d8599c61724f84a4b314a38c8199e2121153dc778e72e43e9192f422a738cf3343dcab041186584d90af1862ac4d89514a3645997910a40c315042a47b8ef04551339c4a4a910e4742252726a47c2e4a99432da124ab9de0458ae8986330caf12a172818578f710622c508a524e4d4778fe0c31662b8ef27c454a7059a5267889a8a0932bc4f8b30ce1fc7d91519e5585486d23cd1)
(k 9 31 0x9717a27c468559223354121e464898ab15e174251224740c82ac8aa82819192260fa4a42c91945c2bc4921e358a099e21645c9a9292266c8a091509227c8e83f9b243c8991925223466885564108488b32522e4310754245487914123e3642e9290a2a523ec8191321e598599c6424548c21440eb2bd1520643c898b921638c8c8791b2424548e21b621c898cd23e43c738610f2424548c317a4083094e14b2f62849a91334e21cef27e4dc938af0cd43c174a0a2e1191d453a9e3ec31a85a9219e24ec497d29a21c669331524d46d93f15e2f433d4118644d3d13d5642ac6d449cac8cd4f50b29a8488589692722e899412f630c3889b0fe2b29e88707d29c579353644748b93e2122048b8db14e12e6796327e3eca0840a6694ac207f1725349694b28a22c59a8238c4883ea325646c87527a44c3c8a921e0c284a462244fc7584495e2ac718a914e22a7d88aa2e1c619a558579b6818b48c314e2051f0890ea39d0f091216a4842c9122a5653d06108f2bc5e4ab36a1d49ea8228571075a2a22a33c4796629c3f8359560fe6185390e2267783a85d43c2968b91d40c1fca911a1e4d1))))
(br 154
(k 0 0 0x0)
(br 71
(br 141
(br 124
(k 7 19 0x5d92d31c84a8e38c4649891347c31d2f1b21b6a68b10b13ec51d271560e34c454a2e14a26c58a461864cc538a392e22c9389b39c2c49788729e48c488971422345491317e2cc3ec9b43c12e6d95f17626c5586d91f2462acc324e45d0b11723248c9c8ab17e39cbd)
(br 148
(k 9 33 0x2161562fc619255843c8810d4368d118638cb48d90fa1fc0c45d08bac2469452622247393d089494364a929c2ac1f4468cd0f230c558e71024c4a712457c77a7214a4294d09b1c4204779270e2898928858f71de49c3dd1708c989621862c2539452622c292a3217621c7b99d24a7d85384bdbd1b644c558a9272595610c71c42051f1192fc98853a4e1273acd10a939c42c5394b0bb3bc9394710b4cc9c94d26221cf70ab0e729cfb038a1623e9294d1ce3345f9272c42be3bca50e72e429cb10f722457c9b14527a31c61a1613342c8489b1f6548858c319a2fc9f94d26259d2545c4f10b11650c939471364bc42cc310b45c4492308139c688ef0a93dc3bc7b9761a230cb310e14a8c81d640a165582e89b29212eaf8d91522aa528cd24e4f4b2962212a6825c5496718e535650a5224778f729e29e93a2614b50c938ef24a2145d8b123298aae3021c44685d89889b25c929491ce334939621246047905d1b48c8a90b315626c449490ba4284bcd11ee9ca2a12e2a43594d28a4f43c87126224c1887f1362ec29cc7139294598b08792e4bd)
(k 9 26 0xafa2a39cb08971123445885898697855a261ce5489b39c5098129e344c49311164f459889162918bb1b20db4bce3039c7f4bc4994f1662ecc18ab10e53829d153dc15f39d0953451c7191943c43c989832be5dc9c91927a4dc7391323e31c6c8f71d645543055a62454a793727e364b494d21e31cb089b2121cea39433ec2627d9090c610673a4e24677830c5d8b11f66f48aa62664978a7ad24dc624a7abe24e968deac251c998634bb15239c2a4db14a22a468bf18e0ecf718349453c7b94336438c3dd3d3a626c9183b1a257cb99692964dc6c8e7286494999de225171452324f4778d91123dc92949162be8584bc8429615252d2aa2f48b93316257431238d492868a86885d084525750921454657d0895a43881ce448db18631c55a9252c2253d1b258454a4a1de2ac6d8bb26630d2315523e50c8c9250f22549e99542445c938999ee43d4f14f1c65086d91f18139c718f72d21362ad492ba28a389150923645c5555950b)))
(br 146
(br 133
(k 9 32 0x13e0be58836c8d26c288811b222c638318b11a236ca90791a21443188b04a0f43e89b2241f4910bb0d2244549421025c86d88d0f24f4588a1172538538c31123585c891142344538151620b4ab09719e36ca5927266364758850b126649c689411de26c7d8eb2ec5c4c715128222ab888d13607e5c8850fa164689612cc31c738639666744ba260fe26c26cb122a244448f21b68c8638cf1f630c6d8a11d6978224db1863582823449b8a749cb12260eb224ef0d94cc04a588850b229c759765ec49cfb0d65585c8b1176918ea09f38c898639de226738cf05136c468711092a250863a6614e548285132ec8783e8f25e8812443a91f1de1563bc8b0b61166885903b956448490cf36419c33cb117c1227188b1fc2acfb11736c0d64898e12e3883893e136998538f214e3e85891a0ae25ca084b2860e24f9231062ac7d8a72ec27c71877922428a592707a2148c9130be7381f48109f244bd0a09c6122504389622f46904898e39cb39173061f49794324657c9989b43c2441de25c910913647513e24e39c830421dc3e863a26162348490d91e49481886923449cb08a224e1e4bd08792231d190b2122688db2cc2c4458b323e29c3e8511024bc718db29625c878d908931c429861760a6488610d21f43c9130e20fe1c48d102122418489b236c358c33ac5d)
(k 9 36 0xb33ec6d85794e25c4fc9491515f4cca78bd1fc4f85791223e5488aa8628e58873a9a1525f8ab07f3bc6c88f99e2125d84bd0908d0e24f4af2be449092c61e46688129625c214ab081454598bf172156978a905d9de39c4bcaf2965887392f4cc30d610bb17a20c9991531c2cccf4a4454a11222726ca2612e2ac5882acbb1d60c325e9497e2a6cc91527e6251317a31c4cc9b12229c7d9c60978eb11625c63a522a49f89fae210a10a8a9ce2451326e8c8598a191514ea38eb43c1ce678e322a93822ce30fb4542888a97a2e44486113343c50ce72921d68c85993d23e39c9992228438c4554929a4dc8f8fb2522ac5d9620a18e251c1c5895c4408911425649791921e89839d1528643cd111921e38c508b13124bc8fb4211f1767dabe116678988c31c64e4ef48c17647c8d33211c9e8910e71fc30ca711318c5589b1b21362ed270712f42ac850e733c2ac49d1314e7188f8589c654833d61464f905f8489d64bc6391f2be25c4dd2745438ccf0fa3bd411a52d24f457c38c2c5414c4176989f64f4578bd9d68a8bab7a1162fc5d93e5344fd5d13d5143ec759721523ad4f13f28a4a523058850d7b36c289711c62bca78bd9d648d15564123454a795e2c88a91228a5085dac21413ed4b0fb15e3ace70a91d69685f4fb2ea38cb096717e5752708a8914c42c8710fa262548893640ae60c9e96138c1522353129c5794b17e39d0f09b33c29cef05885891a2f5451222851314725a43cac9414641c62fcbb12e18c22ccf0e312e4d854a5a1c62ecc70fb2ac31d5f13d2bc2c4c30bb48c3ece70c1a7e8f94b3e4454558c334517))
(br 85
(k 7 28 0x4541f51928e5149e95f25a85a524c45887d1a25b44894119e4ccaf899a328b824e859c624c1d86b166b38719f2050a4e4cd175cc22e8c9b64dc42cc30cf26691814d1522e5f84a5171867d88b9271f684819c6788e2c51304f52c22e758cf25c454465231ee3ec9395e0db122266408a145c45c9f2163e49c9492324dc9191316614c45cbf2121225788b8fa2c4689521ee464ae9390da504464850b325c3e8a72923449b8c326248cef)
(k 9 26 0x1c4af13e22e71829894835a261f41743897a57c8c8a50ea5790b0b127c27c7d87d2a445c7d85f18e58c1188b9ee42ca7153226678538638a614a578230fa2586790b16253c970538a131ce336c50c369830f23bc638a917a0ccb58f912e42c6788622a1ce15e8a8d644c36ccf24e5f90f06d83890a21c2588d1d62165386d31c36ca91b214e7d8898eb39cc7454e71f25ecb5887162364539410eb1aca58739f64c4454f721e0322c41ad090c243c7d9311b28b87d9a25787589990b36c588f922a3ec878e31fc214759de22638ccf0db07144cbf24c50c54941216514498589d61b64f90f26e38c778bf48c2daa58a557c1fd3707f47c988ef1c652c4088594e4545c48931c26242a1e266214e710b1d66c8429f614e3acb594b1f65446c89f25414e5c9432a24c44687107648c8990f08639c7d9411d636857c7794e3c86399a09f3acbf0d90cd2163f9621b24cc758588894549186d86d2464547585d08d1fc438a703891a124753120cc688514241fc4725a1d687849875139294a088546424c3a8b114a3595e11f22e7590b14336c389130864b98614e4541dca922625244cb11f215e91894913122545190eb3643ace308d1ce638a088d1a27b839d4b22a4b48ca1e22a4a4998910a2174c194d1291227d95f17a49c6390f1f23f84b94b3bc3bccf09509f2445384898e3ec11c7715f1f429d1504f3443c84a8fe12a3ecae8c31261a442ae20a25488d161424504a88d11b29485847c891172309190624249702794a1fc1f8571b61b43c88d152254491292c425cbd42cb3))))
(br 146
(k 9 42 0xba558755441131d4a89030fa3ec5595e4d8610c659956d69312864fcba9472464cc7c88317e44c9b840cab3648a91f10b46c44d3d0ab0ec8785587d3ac21c6109b3447d87588199e578598f926644c4b90b1065448d91939c33c0dd170ab2fc3b8c70c23ece307f11d2263e83191226c3b8710688ba5f93e0b333c5f861112669221e42ac38cbf2364c42b8e708a1442c87d0e2262678d20712bcdb03449f0e25798613e38c27c8d879344bb09495631c358bb13610f2161e8513446c86892e13c668630f21a40c86122c248978db18e4e449d152824a431cfb16144ca88578ae0bf0fe57a6e1662483890330c4a4959410d62c231ca0a3a3e435a38a2a0c25997617668826c7d9763e408ccf0ee136718819155c48f8188d615e488590bb3451704896126c738830fe36c8f8d129e8d84b8912b21c425d7b26e36c8d94f24620ca88570db38d0b2340ef26c7586323e156678e70ee4888b1a230c810d11221d648c6d8899f61b67190f2a22327382fe9488e5bca591319a13c318c342c9b23e1761768b8db23e22c4b95e166a78638af25e3343c91f0c24485f8912acb90db22651c6388a9ce744248b92d2584ca97d29a2c28e90f22e2268592f0cf21609b31cbb0c72e45789ca4e176a1863a3634273846aea7c822ccf26e5c4a690f22a2355106b18e68833c238d6988235392a2668364cf1d636cd89711a24c48128427c1a4234a488317c8e97e4bc558558ee13e2884b0532444748709497121e3897d0721ac3b87f25e2c2438ab1f42c25f9b617e5988a8bb2bc36c579f60813ac45cef1b65082ecef22a6886d8ab42ca9)
(k 8 24 0x5251d2523e49d85f12e2ae3ec4f14236c8f91726215c388e70509ce4c42f8ef19a3ec898f70a11b44c4491b25d8938db0fa488810bb12225c3bca107b8ef4c5171f222e6d9562522ecd104903f9ce124a51662ac39cb92c2618618910e22046892d1424647c9171ce8784a85d0ae39c4988d10e204308489315246889710326c1568aa522e44740ba94894a7a574ba8912d28b94a25238c4993325e5d48a91d10236455891312898618870573bc7ba1e2724c487915464bf0a791621cc327e47c739f62265f85f89e1f226c50a4e3bc26d0b0bf22e364298831f21ee3888924c9587c9022523ec529a22c220c448812ea574508bf25c4885087d94a988858bf43c2442e50b5241365c92717e36c9790b4540e252a320711a49511722a2246d9271b20faa490b2324a47c95626223a48898b12284be8f9115464b88858c34a442cd12ccc7)))))))))))
(br 124
(br 91
(br 108
(br 131
(k 9 28 0x46cb38990a62fc6b8cf29a504ac93d06b236164938af18e5548f8879ae14c58d2b2a22854b26e176a18a3090a362049b8af14228d2311e2464e8c188717e33d5309190e28c6592b2368584c89d4943293921c4094326e43c1dd232564b48e8659234f423d2109d5642a44c89d57c2824393d10217c5791d14b234ba9512b24845d08e92d2824e45787f1ac2048f2420942645d2be0c41ac412941dc5799e15b2aaa985f236484a70a510a2d4af8630872643882513a104a108716a24233c9d1265f84593d15e1424390111b1611522852525a5d48090f23c639592a2a68678650e218c5489914a2bc6b9466984c8848b5204a083b09219418ccb13748c5149314e0a11ac6baa61a6ca86993a142638ad0d316a32cbf16b0ee2b45f8cb33c12d504a19a65448495327a29c8093923e4848f0cb45d2f04797652c9f8af21e25c5391d17e46c5196214225c4d88d1525ac6592d15a2644e8a729e28e3162842f86934c65a4a05f52d0b14b2c45782422bc8f4945392d16225c3fa4e1214dc9ea1e45c2b4ac96108d22e589762428f8bc8699422ec8f943474f3)
(br 156
(k 3 4 0xc314e534a08ab)
(br 133
(k 9 29 0x264678a2a9e6989b12e554a185723e38c212c89ae106ac835a3643c63a960cf4958b14f26ed0894852c875042a8cb3422d4508513224243884295a27c3f88206993225c408459ae0d6528ad21e31d4b3422e834ca791f52caa94d0e248d7509685d09d1c46990f18e2d442a96684c59231425d5710a694352d512024ac33c25d4f0f347c5d8b8a6e0fe2ecd712d19e35d9125621eac819471104515751c6588264509a626e658ab28e58c23d4b2ea26c0a8e325647c8b89309b19661823c870fe214d7096b1647cc70990b532c6b8c70ee10a508a594a27c410970d6a18698932ec24a93865a6e17c8f8c715626cbaa361521a64e88515c19634d8b10aacace12d20c4e88514a48c4f87f0ee46c698c313638ca3046d4d5842052528a09424ab08ba294ac9710a94b43b83895a28c1c4b094229a4943b8822c2ba8b114d28a38caca02162a88658698b315a4b95d19e28c508d724e8481ae4c92527e46d612fa2c4ac9514d52f)
(k 9 33 0x11f2364a45788490e17e928c491f12946d2110912e2088511f1a64c843aea17e9788fa563cce310956413284a7a2c46791d1ae2863cc29490a7a1c623c9b89d30c2f856a86908992d61e63595d2de56c338a913d2ec439961764852d0cb42420c61ac60e32ed230718872ec9696b2465ccaf89949c30c659ae17632d2b0bb0a935c9589712b24e2b4509c6588438cb24250c4e88f1324dcba95f24617661ace19635c8b0f302e89723c429672b616c498b125657c4e93f286618a124649c2f8c752c23c35c4c9965782145d9c613a618a7ace18e6594b34a49ca185dabe8d8908a90d635c24ccb23631cab0c49c650c498b50fe57c958af12e52d2f07198111e25c558fe32c5a94b1165f8a589d16267a2e13d06523c5486b35c5995917e48c4e8872362d64dc2cc53ab632c50cbf0cb48c47496a3626a9585aa42698b104dc9595335c8b10624c5989d24646d4b14317e19c5789716a29c659360ae204c894b24e48cad89ba421024d5611661868f85f4c3316534438af15a49c8f91e53c33d311352744f4e299d29a17449d6110e698338d346cf311b11663a1e2122ec678d72464bca3))))
(br 92
(br 113
(k 8 28 0xa788325c7d820d2131c4c93d1362ac33a2e28c578c0a5a1f6958d313e2369785f9e62821867da3e23e9a88ba460a32fc698c311b47c798a0a462cc6844d49d4851911b28245c9097a24e12e28c63a3646461842a5a22e4f8bf15e48c8f93f47445c31d791b618e9e88d93a5085289e902104289210c20c72041c8610a22bc538a31363689e9521b15049093a514204ab0d315e2b4939321174f4a129a8488487f1f649d5104987f34c4191723e4f46d84e86d8fe26cc712f28c4bd510c727c31c9297a22e22e97952296296698a327a5644f93f25d0b087087274b1)
(k 9 31 0x7992f1462ac5980da698652ae4b4338a329c5792336cad94104ea4e2129088525a2c2928472aa284358b315622c4249092d25659caa8b308e5391d29a9e8c3061893a7a798990fe5644992f0b147495850a461a69694d12333484a1e21214ea790f1868d85889d2ca69cc88af29e4bc6d9251ce06208e58a0e48c8494113e7d89e8a58fb29e48ca08a90c220c9393f4948392d2122bc55a2e4786d10e13c549530b62ac5392310a1fc6d8618909b68d88b91628c5995b26e4bc95828c51d6f46c9689f3ec5781f6b0a366983cd17474a8a5225e1b64bc9b8934a42fc8d88139c30d1721e8c8538f32f415e7d91b25e13a738a11664748c8839b62048798e09d27a909350fb43c5392f23a4642889492614336d5101c926a687d91926443d230849ce22c9192b15e534a593525a4849f95b24aa087d94210f30c919620cd5349189941c2a4bd12314625c8794b1165f861a2e26a1628792329a4a45091d24a41c9e9410cd2bc24d3f13f45c46cdb14149cf347c14e4fc7da521dc438b312620c4c92b13f13f3344f861a962a449a3e23e4b8ab1453cc4fc2c461a3e8d8428589f63f89a92d18e4650f0fb27e46c31d0f0fe8b846cdb0db28d2311b53c46d2f14f23e1fc6391b24a56cb090f25e59c334fb2464fc5288f49c22c3f89714631d071172844645197a12e3344190727a23c5392b27e1263883093a14aa88839292040e2b78360615bc4124e13a18d26461161424424539512042647114425c3112921443d5910f116464539522de49c959420fe9182889d1422a442847a4e92897835aa2284838a71529682044793f2469691b1754644d5611075941849d08242431c519670da5148da520c24a52512d2858134d0b))
(br 84
(br 128
(k 8 25 0x14510f12946c6999621e4a9322c421e8d9351565a49492321c51a1e4bcb08af26e28c6d8ab29a4e49892920e6b8919291465e82499a20e5d89c8a749c1a64c9271ae2f5190d70653345e90f47c46c9497e21e48c83853a3e73834c6690f42c9194d1b61b68f8879961967389494e23e54c53a721a695820e2487f36c2593714642c5e92721e8d9162162c46d9230af4bc17a8d94e2ec5f9c62861ae858b18c497e25e4f52712e2ec58895232514e319a22c5789192f43c83a2e06517c5e88717e284b5)
(br 152
(k 8 31 0x4b8fe8d9372fc25cb525624e46cbd25a19d170ae3ec38c9311925e6988b0ab93f2fc939e612f34ca70a722ea395911928c4a8208fb33414e8c9ce2728e88b9760bf38c65a7a23e1c44088b19a0e49288d27a274db09fa2e5783f8a6a8a4945f8db16624c9693f23e474ab8d327252c519ae14e2b44189323e4fc5983f9c625c0d23fa361f638cbb1960c222c5993725652c9789527a3ec8f8719965283597a23e29ccd07f11a2b45298d17a55c559ce25e49c8d9a612a134b5146848718bb0d73ec35ccd2c435c498539a62b4a68a323647c738f317a32d0f)
(k 9 25 0x1c69f91b04643c858e70be4f44246b9b621645c6b9962bc23e5f90e1ae7d8329261265184652924a28c87885a7a4e48e90934c1943f88514a1322f8871ae27821c7f1a62d4b29551255d44954511935c42d0f12542421c2fc9d564519022164649e8a19a62fc8b95521e1f6328d723a12a2b51f10442440804656a6abc99a1f622c5191922e34c9e9761571a62550b0d338c55d2f12626a4648e89315e8787190e13aa2824c9519435ca310b1322782f8d71fc38c5785f1ae2286b887909294bf07f11e424cd0478834a4a292508b2741a68494e1ae4991d0d346449c4a51b2fc3344bcd72324750f10b1168b86989a99a79817c7f14e24c5f94b21e658274d30ce13c3b8631e61a66d87f17e2d45191d29445c659091f613a21d1b11934c519c6408b38ab9b649432d3d08b34cbb09321e2ec34d2723a1273ed1709312a1fc59a364645f88d88d8fe6d85386d97632c6990f41c29c5f8bb3cc0fe9394523632c17c9713743c32c931e624a49cd30d30fb2ca8792927e25c8da6a24e34c6597685851cbb0814a4b511928a5342350927a4d41fd0b1a64e4578fb176718c2b085d83488736c538479ae0f44e84e8e210616c3f95611a408348d711456842c35a7a2ec4691b13a4288b8bb26e2d47d91b47c10e698b515a2345187f27e47c8b88515e719421452cd0b1273ec978db33a4ac2651f35c35d2910f39c36d1b0db22c234389e62d433441a2e1328e83cc712fcba86b90f1ce2048e91b0c23cc8b88b5343ec35c518b52524748d9b645d251c60319ae45d2525a28c2493524e2947988b1ce3ec5a8951c64748d97658823c8708f35c21d6116a22caaa524248e9392945149c9096841ad1f1672ec1fc3108728415c5088b296184284e31a415c3490f16a2ac568a514227c4b899126278388a2092538b08ca176ac838c712fc0ca94939342564c88512344a4a30a58871843290f232684ac8a3604bd)))
(br 76
(br 128
(k 8 21 0x2c25049489b23235c34c26c69a4e29e8785a9628592f12921e518665272ac49d1f0ab1ae8b8214490c27186992e1171848390f28a658879ce19e2bc518d30b14b4cc9b60459969492d21e8d8458d312e2d497885a3628c8c90f2f42c4a28a29b642c659170d335c46ce330c28c838618b534c6b8cf11647c28ce70a521449d3d15e55d3908511b25c5792d1166343288d9190a54b4a313527423e9c96a16aa286b8cf2c416294a2e051a5ac1a1e5d581)
(br 88
(k 7 22 0x1864b4668610e27992d1428b92f0cf49c578a292628a216679362d22bd0f13728c43c5196621e46d1d24622e46ce30cd39c28c579252362748f92f24647466a6a2f226a8d89d24e39c92832a524bc4a88d1c67d88592911b1464fc278e728a618af36c0c27991b2463ec4989709d36d0707f15e28cd7)
(br 160
(k 8 30 0x7386688b2564bd1f1294644251719627ea283084aa2e678a315d34c1b149d191174a4f312712717a8f9452b6494fb26a2ca6845a8cd1ce9c84e8558fe34c4b8a341c2329392919a28c7d969062665790a193a38c9794d0e333c658d31e619e839251092f4919354f49682967d8d71a6948e312933cb489793f2868f865a0e4d45192d0654e4931370cd12e19aa5999232514b49852aa94883a566d52927e24c5995b2a651ca588f13f47cbf97536a3cc9590721c38d230974944dda112a1669784ba6a06147c6b969062495790a51c12f4669554f433c8504a84a2b4528598ce3825a8fb08b2f419c9710945c9184e8b5136294e349c22d2d094a5e4dcae9351294fc4bd1924a28ac28a2a4e5a421c6713d4b46182d42529417a948a527e209a625e38c6197913a41c5993728d0b)
(k 9 32 0x10221c7f29e494aa92f1460352050928a1028da525a49a8490812748e822c813425a48da2e094208678cb25e534a28419022cc9591d26a4b89290957447ca2a7a1a68388ea1e26a534878252d24249684127a184cd1792142e228a5a8c20248785d0810cf515293426c4c896907194a2742515d104204951464bc428cd0928c84a49719a2f4968a585d12e4086249c47c595094e420430c590824641884915e4e4ae90f24e2143349d27a1845e8a210213d23c1246b10e4e8af1460c615893a2e19c1282f8848e23683892e4e412925e4e8e24249c86704a20c42ca509228c3107f0da33c4f08709d124b5052a7a4e4950ad0da5386c44929a4948513716538c4599911e19a4088a12e3348d08589e5e8848bd19e24e9c9810322b4b493d09209e5a8cd0569c61282f52912f46c9289523a2d4571295e43388514e2e810e3692f04a5a49c8a34a46693d13a498388ca062296c085aa120944a84a8854f49c8bd1442bc6790927a34c4a8cd1162345e8651042bc0ca4787730c8d89725e0928d64e9a626c4182394e1664994508c93a47497aea13a29c4bc930e24382506b10429c4f0d70b643c27a9e14e3f8698af12e2e89513509a9a68d89d10923c4086b9374a443cf33341028491d24a14a25d2932c1053908b15e25cbd13721249435d1915e4e42bd0723a45c8789533c3cc839390ee59c4789b1393ec6196a13730c9e8870b54bc2d49d19e0fe938bd15e718c2b089c8698e323a4e4848c228c42d3d0d75141843585b09617c4d92d10e2bc8f0933cc35cab1ce1564f46b8e7286838479b645c26e928931374b41d8ab22e11eb293923a0dc8799e12727e2bc8799e744429b50fe46c53a3e12e0c25a9a114623cbd109204a1))))
(br 88
(br 107
(k 7 23 0x1662a648c85943195170a2a2e1fd632a220e9384e9f64748f843a525d848d174fc45caf09f93a11a274968871428b91d2022bc390952521f64792f10e574938b313c1765bd0b24aab88b90752c30d0f0fb28c43c519272042bc6d8a34dc4fc41c4e88d2ec418db16628cab99a24e204a7)
(k 9 39 0xaf11609ea42839532ed2d2421dcb194b15e4bc469f639c56879aca176ad847a3e2ea498832f228c242ad93f25e5ad1b04da2eae89096b5441f65da6a15e9483ec8f9e68588596614b25c279572de5e4ae86726e4bc9a92d24e46cbf0989212be20c2088145c485070ad39c45d2b16642d4f0fb2364b48f8a316648c5f95125642c9a88b43c5d4b510f2943cc9511b29c2d494a3a14745c9e9532864a4ab92309e22c3fa4a1273ec23e5da4a22c09522d4d24a2d42489d42c535351791f6318388cd4a442ca7262474579b611e50822d4f1364ac578531ce42c9f92721e21c5a91740406e13d170b614c9792b15e19c518a71f642ce314310629c5988b10209e1943f9252522bc51845aae2865d8b313152c2ed5b14e4acf309f92b43c4b54d25256d1b08b4d44a45295347443d0110f48c45c518b524a2b46689d2be5ec579232029b81ad3f11e2d247c972564dc25cbf2962bce30e327e11646d2928a23e8790126a4dc91a1623e1160ee1451b0fe8594511f4c4a39252422bc3195f17e39c8e9b6087a6248c7194723c2bc878830b64d4ad92b246474a1a5a07123c918a70ee9b81ac5389b106879024a450c9193a28c0e24791f12d2541c46507f13652ca39371021544919143c47ccd0bb27451a3611f4c490aea17623c879512964b4ad0a305d484c083116a47445c814942750b3ecc310f10725a5098b11e20e4ac5d9164d428c22d0f50cb392f051a1e8f93114d474809291c61c649d171661292f2a293d1675a4ae892a96644255012f6564a893527e29c20cb51461028781348b16a2cc3b90f0a24fc478951762b52d42ccf))
(br 64
(br 78
(k 9 29 0x5f8e32fca88a52561dc79a4e28453887015ac26985f8c76840bf34c2f8c31b42c8770ce31c61087342678124569451b5cd0191c4ac86183497e1e8504bf1c63ec958d30b2284970f321426c158a510e5189499a14643c9383f8ae4bc8d89599e0d638c870a742c0ac8d99a2866385f8f32368b84f87f1367d894887a3669843942c583591710e6446787f2ba28c938cd10a2acd708d898ac20ae84892734569a12fa25c9087110a4a88d9272824f49092b086184a589b0e325c3384b99e1e66985090e15a4594512735c4644b89b0d35146b92727a8584390b31c5184699a39c2baea0a33ec39cab0fb26c4fd5b10f5447980ecfb47c28d1b1172fc10e8fa32095246684908bf46c79a8e13d43cd310f33d5f08490e4a4564c71562fc4284392914e18c7189b18e2fc90a4e02f30c63a362164a46b89b24250ccf1a63ccdb0db18e1b63083596a4ac8793512648c25cab19a45c49c878b099a51c4f9513ec8d85191742c26c668bf22c22c0d4b50953ecd307f24e24e53cd329d07)
(br 102
(k 6 18 0x1414d4b089aaa209a9881c5094f4a2845a5a2621c83f8ae07242826a360fe8388fa2e12a67867a4219e42c8491723442c46c9093d28a36885986424518c70ae57c24ce71a636d290cf18e16c61)
(k 9 34 0xe327e484878670bf24206c6b8fe6989099638c9793f12955c8f94e16c1887198e5282108d28ca582292e04d2527188b1c42a92529a1942e86d0529292a27187198641c6990f2421168f8d70ba2548519e0214e3284c721e2545188b10910943cd315b14249455a6a1b66b869a560e21fcc308b32c38d230ba19429ce7065a1e49ca29091362ac9486512a48c3894f0ba494a695129625c7187198e7d88792727e5d4b589b34a45c6195728632c5f8a318e64c4b92529a4a4a591f4753d049d610db2144a95908304722cf310f29c34c7f19112a5447106b10622c3fa2e106558698c741c50c5710909545c9faea528550ca17436852929234584cf0a535d0b11b14e29645818c6b35c18ccf0cf242878678621c6368bf0e305110a22c4d22e22e679752124bc908978fe092424678726395a10a242a585f13643ca285f84f1b41c86508525422c190852349e8550c231c4b8a324c4b449c8c8aca9648c7d90f484b2896a161a628c2f85513e12b34c28ccf29c34cab11f38c738fb0e332c0224647990e3024fca196326e4ad4d42c5842494a13742c71986a882f8650aa284928ad0920c8bcaba0ca1a643c34d0b2364c45d4988f30aa45c838baa420922f99e4a89091d25a1a84a8930aa5342162e8690be658fe1c66183023f92a124aa92d2ba20ca58cf24e10c87a3e0bf1c61b63faea084a50e321663843a4a30823c5d02e9c61fc839092164a8a3116494558439060ba498a125c5849299123e1744f88f97e28c24c619910d256814851956248c89796645851d12746c528678bf29c09745cbf29a31c4252f19e47c4254b32a474518a518698896843a8a8c829a69a161643cd191c639c5f8a518647c8eaa210e29c5843514a2fc611610ba294939790834749695128247d214a4b5)))
(k 9 27 0xbb034a121c45189b12e21c47c5d9312121b4c712647441c41c392d5651472142ecd70c743c1c48488542c242114854942427d91a0e321cbd0e3139594cf04288a5388f06da363cc6994526e07f34c2c648d1b1263ec3cc6d9a65d89b0bb35c87a8e26e11e838bb33c594678f317a0944aa162421f641cdb19e43c2d50b10b6843389325e63824a8598e35c5788f8fe33c870db11b1f6a392f2a64d48e9952e23cc6790b08e10e5392317a2d4e318418431cb2a624b49292145c3ec2be848ab2ec494d32b635c29c8499e10a87835a2e28a2ecc48ad0e229c3088535a8581b6348fe21c250692544d48d90f07a29ca32742092d27e9292701146d4953914a106298538bd47c918228e21644a8858bb1844e8418bb1a44dce726224a4b4699232862ed211260d34e421c859ae24a638671262168f8bd3ec3ec6789d43c29c879434743ec3ecbb1361ac6792b03648c438f345c31cc492b17a42cb19271f6534a58af24628c5d9391a671838d1f17642c38d1708f35c2f4594711251a45d88733c08a928712fa38c550690bd494ab16153436c9512512a4ea129e84f4850919ae31ca508536c4f43d1b55642946ba5a14a3495d13a33a469450611ae34d39085242564a288d1541c44e4a72545688791b534298a308390b25a3096a4d501)))))))
(br 86
(br 99
(br 109
(k 8 27 0x9c88ca4214a5d93112e2844889c91b24a4b4988a11224588992118c4a4b299e09150c8f96a155484488aa5044a52f0cf1654652711f2422ed7905a99e8388f9712ba2ac438a10722ec6793316a244a494108e57c9893a26619e9493611f2e22ac9492f28e2751b136538a19272c2284a585527e11e9992d2622441c9472825b4af8a708e26cfb014d1333a33ca6a6a274a48912824c4928471365c4c392f25a5e4a19c610a52d8119d614b78d7204978b089227ed88690892e452d2d0f225a504cd17625c9a8251412ba388929425c44649112d49c1374a58128224e928a28589481c5390949128d92d1360f2859865e40c644a9e4fc2ec9486314a9988d94e2364cd4d0af93e9784392241c678489562665084588a505010891161125385126244c8d)
(br 82
(k 7 29 0x32c2fc4f9c646494a2e47c25e71a1620e55890a662c225222a261c61985388b9966b88988615644c5d49f216458979661ae0c641d0b28c44c18d0b43c42c6b89091b45c5790f21c216898ab15e57c8c93114643c9091730c22457d0122e4bc849ce44c9f96f24ea38632ae52cb18b31462449894125a54c9084d9864ec8788da86226998468d932c47ce71560d91c68d89493150d171432268589c95e2422428b8ab41cfb)
(k 9 26 0x4f8e319e49d2124a1160e23c8bd58453981122464a497918639c1c8838e74044056508097aa08b09292426049897500d56114142c41ccf5f4849310323343683d2524e92d1211349d282684838bf22643c8b8e31174249893b2aa4b40a8d0b2aae8b0991302a68a0a3e14e4fcd0aca232534ae9120ab44c7d95314d30c52d7906193a4188999e12942ccb14624e7188c97e2ba5352d15f24e468a587f24e4848908ba3641ca994d26d8f2049c88f8468518cd20433d0917a4cc3352f42c5f8af27610265921096a168782049f10b30cd710110233d0727211a26ce705d1868d86795619e166468ab13e9384a48f88b13a29ca4a161869291725e2ac9c8e712924a6593b1762525f883a3617a30c30c8538c46d2112c49425d2924243c6c8e31225b5135ac4bc8f91310b24e9293110b504a58450e321c44d2110b22646889a361564586908b2522ecd708726e47ca58af2364fca995f3ec22c6b92546427c518538cf4cc8094f08a2324589123621c59a1e19e1f644898a5232c8089d12222cb684697655c4054139c14b19a858e720450d41272272808408f213e278739762165388b11326e718a597214e228409560fb27c6915d1124e4d730d3508c863252143224a08e342c224e707f21680871a665e97914e2046c89d08f99a3ec38c998e707f26c404cb1722524090f1274244ea2629c0f24597e1966c885a5e22645caf91924e43d2127c38c4d92519a2149c8271024d497aa617a44cbb0899c652c8b89393629c8799e2be2424484f99e464a58899361365d894aae2963350b113684465651132429c8738e340420443d2120221c5f54b2da4e826c479f642c204e746c46ca730d47)))
(br 92
(k 9 32 0xdb10a16a1c4909261244799a0c4208a92ec104ab0db11e4483693a0ee1c88394e08a1687f0a0a0e3485794127c4c8a517a0973ec919491e64849492511e27c5389d14a2645e96215617a24ce745c36d610a711936c4d4b1282534a19171e6494848af2444842ace720420e27c4c94324a14c8c86911e6d8f32122f50b0a09ce2664a5130cd41c8489aa0650c8b853a3e42c35a5e17a49c8192d21646c8b869122204a190912e7189aa1e06b204a18af12727c5187195639c5e871879a32a889714f50445c5388b24c4784091920c29c548ee1791acaa89711e31845c5124a46c189432ec38c938db11e1dc498bb4841dc318b20450c693962126544550a908b1767190719a2bc8792f1e61624b8e71462442c4a0a4a1c6848e2156544a390f0e344c588588e240c7f0f31025285e8a914a5946913532a27c108491521dc3f89308b26a3892505a1a48486da422ca2c93a5f81fd1f17e51c8c9332521262243884d9625748c9ce1f68b889916236818589e61ce47c851411e68581fcbf13642c999c60c626c8587f17e2c4a70711031444a4ca87a484348852744947990b22e25a5896122623c1fd212ecc3)
(br 113
(k 9 26 0x4952744c8188112127c3c8fb12e4248d90b08992e216a78a928649c29c7f13a4bd1712a1964bc9b91b24224c8995126a26c47850a4e6c889a9644cbd25e0ac4988f07e12c4c9271024248d94326a42c79a3e176588938991f6114808a723642c589b616221ca30a70a72ecab0991265a82424293911e21c7f1162ec1c4af1324d4a58b130c2bc2bcbd2cc50c1229f87f12546d170db4dc5758929614a9392f08124e1c51316925222eaa8a748445d6d16d22e4945d8973425e4b28d950449d49143544594a8a7224e96853893a2e2d4619514041864e49394f2b62ad132f21a4a194125e4953512512f47ca084f8b110eb88a708b24c5a90917a1fc5286315616b50c54a2e8197e1362829092f1222bc585253025749595110a3cca58a89671364fc5d5212da24450a2652450c4294b0fe2049b86723e9884a51324a5192d1132425ac6d8a32a24b50106b1252c4498bf2f24c45994323e55c9694114e30d350972921025a89d0955048092d0b34d40ce9392f36c25ca33422144fd6b42c01baa2484478a116a1a5130fe448990f229c4294313622693a7226224a9a90113549c9587f2924e45a94b14e18cb69092fa0a6a8826535091495131274b428c228b513b25cb393f22e28280858a6a54423ca70a34250b40ccf)
(br 85
(k 8 25 0x2ce46d0b16a29c4093317a83832d074dc27cf31333ec4e84ba5214e938b10bc9125d8408db4c436c7d91e22e59ca890b26a2427d9231626c8838929623648b9272fc2049490b2925349c94b1964d4808990b22247d8a32a22ecc30bd28459813c918930be36cbb12e27c978b318628c8c8519962525f9ae0ec7f24d330a20fe2c4cd03347f4cd1713319c4652d12922c46d4b11a26c9c8d712e162938b315f2d441c5397e14e848b597a11b2c48b9192ec2f4a113922e2265188ba4e4b44ba02738898939092ce29a94873a324b49088c9264c4509024e449cd70a35ac4b84284a92f162334518bf20e2848112740442d2d27224c2051340c24c4697609132c4e8bb16224e44c5325a0b140ca71072fc1fc4b85333429d3910330c41d214d42649288d2de4dc949211391324cd1317614c8089b36ccf)
(br 71
(k 9 31 0x53152284a8976244f328222c3cd1313627c8790908b28c5782a4bb35c41c6b89f21e2bca08a51022443f8a31ce7d82ecd710227d3312f1f639cb313210e35c7389f13222c890f327435c2425d8a9232928811365b4a0899116244db12f1462626d94e1491768389d0b139c948498e70c627d1709d2a439c7988749c878818e747c598af1311ae1fc5494e1265f99a1072ec464cd14a504334af24e45c22cbf0e72cc8789940429c5e8342929ae1767d89d1322544f8f316643c53962294a08912022050b0932d44949493903a484a185d9e610242c7f10b27c4845510317a3194114d28648c8994925249450c9687724a4a45d89d3ccb1044a1e3482c43c8a526e4644286943c858bb13a4d81dcb12e2594b0859252544988891572422894108b252408588c609e42c4e9361129c9ae20647c4cc9f92d2368591336c604588a5a823349c93211742ca19292721b68ca022321fc5a97b2d65047d9392a22743585520222ca58878b126c404464cd224e70fb0c65784651f206544a08932024e4a597e618234d72121a4a08b51660ba7989114e2bc4c8a536441c2c4518950bb49c848518854bd0b13621650c9392f46442cd70a313673893a2e2ae0ba20e7991720230c1592f1ce2157d1fc42c26c5d2124b8069252524e4338929222ed130a30d72eca08c317a29c930a58d62962d854c5b06e4bc8494110a2050b0ce22e6183c96625c49c9691928212c4657d2ec1062ed531fc2c4849311264ea061413cc998d725e47c14d030b11ac8090722e0bd2ec4986e232b68990992445a95729629c40c12c7f30d4710705da4a5443693f0f225c40a16206899012325b4334991222065389b36ccf)
(br 78
(br 190
(k 8 24 0x6911714343c798e730c1c83190713e0ee389622a42c49328224427c6194e27e508668850564cc7986690612a5389309f36c40d1b0cd2c45492f24e41c8104f99a29c494db152244808b326436c5892e24a0e44c8912bc43c36cbb2d46c8438690c318c798a7099504418a31360e42d25e41c8989b24235ca590f09b49c798930cd36c0d48512a4642c9020a1892409190ce3644caf21125d890966072212498811361c43492213230c30d21071494838912c442c09525284cf)
(k 9 33 0x9194325e41c8d90115e1027398510136c1fc929864245fabe17ea89272861ae286618a71362bc978a1a4a2656b166109236a195124c4c4db10952444892933127505230871422c50b050a12c286191b2ea36c4c83913642cc296a17e4b88515224630c859a12d624450ada186808a099aca8a08ba9868c86d88151c33c578bf0fe9482c595252494439412ec127504999024a498a422ea2ec508a9162335c50630cd264a09250a717e1221c90613e3485f9021065885792e5a43f92121e3646b853946103494b30d706d36c8b0cd46c1628d9ce08921ca086919e5d84c84089f1b219c578cf1445d8390d2498878d71b62c2818b095e48c928939063cc538bb20e46c73a6623e43c978b11663644092913e39c8d9f6092a06408871061b42c8390126b44c8bd8f20ac499430739e6668418930ce21d4b1032163344704099a44d211572429183c97608e1ce91a3606b902b694922439d0130d35066a523cc39cbf11f2362fcdb15e286878879ae36485893881a3e43d51048a86678b792b51c50d4120e20e132b78bca864c44c5290af4dc49c6bac20725f85f8c346c33c5f92212741c79ada20641cb0a8218659c4089919e334a74d42bc5450311717e1fc859e619a7d8d912935c4cc93891142574a395128243ce720e11630c439412ec2fca192922e41ccf55c49c5a5432a25844d93152450c9890f2165044d8f320e0e4a896a0cf2ba618a71e62445d846cc324c5492712e1862a27990e2064f8a095e0c350c798bb2d430c9946565))
(br 141
(k 9 34 0x22418d290929b6252c894925a1869a92114e588589911f630c368a242c51cdb47c9c94d22648c9f8b117a1fca190b20e186af92725e26c8ba021b6598948809126585f865a424050f0d21291e44a939362362b294d2ea524818db2421ce9990f19947c1fd010e75e44046d12916434a620f24048516a08790e3c86d8fb224388f30b139cbc8bf0d2668539520a730c908a50e212721c3192f14a30c859b6b08438b11e66c830ca71ce4c88f87f1120a310e73996244a58949521ce9787d96240c5b51708733432cb50a71b68392706b14e30c878cd13540c1fc818cd3cc36d0709332c4a4a32fc10e838c342c8112e20604726c3586c9522025e844a6a26a58a0e3cc554969292ce8b85a88b2b68c8658f34c445c2fd034bc509430db49c16248c799764bcfb09912e8785f9660b12fcc30519621c44589708d4a46686313621c498498d2264448948be2522889488b146408588588fea392f13f0711fc5f93123229c2886d25e2d57109994e878a139c3b)
(k 9 31 0x53ca0979266654c69492fa55c65a024bca68413222c4aa9251691628b8a59f61b2b083ed8d4c4a88aaa4214e504988a52422c4a30af1522644392719a3645d84c9b611a799170a958433cb114a2fc45c5f8cf485130485553124651725e55ca5866a9a4b44592716636c9a91f27228ca89ae08d2c45291f25e36c3683d0a22644188725a52c5a8a314e29a8088519a2a40f299ac222c4054127e8586b9610714c46c8994240f32062681caa228ccf065887464465350a54bc938cd21219e90a1e2061864849a8a30c329d0f21244cbf040d2524226a2e21622e539f625e2fc7d9092422a4a692719a24e8594124a45cd710b0a74cc8f92d2964941233347f18633c5f98d35c908db0db21693896a5e2160fe8b9273cc33c52d09232136998919ae484a30c32661b6519f694829cc311f11a518619262645a8a911f1132c4498d739c214fb24e23217e819b607f50cba8832d658422cbf33429d2f08b146a685392522e644a08991f62d48489b41c21c4b4cd206234938a916a44843cf34cc1b418c6d922112544b52521263f83350f26c13129c912c44b447cf328241c3c9330911ae4ed0319a1868988ca52126848db0872d4a31290724299e19e28c4592724a5ac799472ae3ec5390742d5309b1410fe24490a8628c898fb1321dc439611ce43c5f8f324a29c43ca085187f47c989290a335c738a89550ce744d4917242464929a12ba40ccc9122ae5886ba562fc17e8194e61830ce72065a851a5e17e83835c81a16264438e707f0fb39c7992f4a439d130a721e4d8a092945c29c8b0a741c5f996186484538b51434cc4295d24a50498848a3217e21e43a9614e3345a8c34fc334429ae226848519ce0c31fd170cb41c50cdb01b94621c6da3e0fe9399e9b90225c2d4a1))))))))
(br 101
(br 102
(k 8 30 0x4cc276538599354cd7911e22c9127a0b24098d186594b088588108595641d3531a216b28510fe4c851a121861ae598c24e4136464a183c98699a621321848d0790ab26529242119244739090c22349091325230d5108f1c4156488811161e43886113e43ca9081122254bf2765f9650a24c424961272484a89411f61649e8852664a4308690e22546185f8f236c5489951c11e2e8c324254489090a8e1b64695e25a4c49d8752ca0b4be85710a0a4a0845092534b091b2522345982451712e35c838a72ac2ac5905d2243084495e1c461a0213e4c4819070d622c4a85711e574a08fb21246c11a3c88f29c6b8a31662bcbb)
(br 94
(k 9 32 0x38c5d88b09e35c8b90f1ce23c4b85d93e1a60e22fc719261544783491aa186352112e27c8488d5b4485190311d4464cf08d29c30c498fe14a25238a1611a2888490f0c723c839331174a4ac95118e44c1a4fb2ec878d3296908c30610e252863a6e0792951b0bb42c18e4f87f19e7188c8899ce35c3690325e42c7190f07133c2ec92862b8827c8b19d31c2c8d70f223484925104558124610822ac3f8312d41845a89f18e2ac9708b9ae26c4794e11b18e5d88d1a614c1046b93e19c3f845c9f1ac5589708b9ae5386388b52c1fd2f0a721c25c47986136272a196a1a62d4594041a45384924a2ac618b51448928212925c8d86311a26c4788b10141c40ccf1ce2de878878891fc188618b31444049f0d31c4404a712910146ca30250b0a162243893d18453a8a19e2d4e326442c174971492248994509609e4984ba7a2669d84b8761e69898125647428d250935ac46d230a514d24cab08f10131d4709328238a8c91d2124944048952c20242cc71845149e8ab40c22c514b533c174a38bf27a4cc518390e213c91861076294a58994dc06745c5f93e24c6389b2362065a852a9628c48c530d310e26c818cf1163088b9567192213e0d68089315613143c7f0ab26e4b84ba362623c88b8b0a1694822c94a027383c852a265d8529460c21acbf12f1265381e46712234c458a32363cc8587f12626ce3069564a9)
(br 90
(br 76
(k 7 25 0x22623c4740c8c8c316624c9996113f24a15c9c91d2123f82b1561561284184092e948a31166788588c88133c458a32124b46ca1e2322524b95219e0fe85a0e232578578c60bc8fe408a939c049af223a3250c478950f222c2547f11322e9b8a327226e2bd2f152364319c61221b2579362521fcc883112a21c890a307f40c9190715242c44c8b889a524b88ca3628a1ce47a1e8082b89323a4645591b0fe4cc8590f0af1364788925238cd3)
(br 64
(k 9 26 0x45c6caea4cc8594d12d262544a6845a5644ccf14d1fc4990f10b1566385f8492a40d46c95129c0cf1854d10e4243299d23638c8e8bf0526448c8c714e0e42105348eaa2968a90fe45cba91918e424890c722e14652c8c91733d290a314e90818651a860aa498db20e12c3b8870ca29c6388b0be2ac43c5f8c734c29d291520443f8a55841fc53855042224948a939c0528c8a91f60ac34909262624c88591121b44652925c30c8c83586910e0641683b0862328d891096308c710622c4653f1fca090913f41c8e9170c342c738830d22446391b0b2a323092e1212324b97d2365648e88b18e4ccaa84b94ed285849729a94830c972322fc87933236064a30498830764a9192520fe088aa25216143c8d84318e0a46118c54428d610c63654b053887254458a314121661a0620e12a879a62e8678871464bca085f08f5844fcf30d62f23483092219e2449097923228ca591b23a55833d0b0726188b89131c28cbf0c73ec988418a30f24849892f0d617c28cbf18e245430bc8fe8386793314e574e70bf2a525)
(k 9 42 0x2444398e164a89032022828594a514268f24048790715e34caf8970a520c0ec871212ec2450b2a22e8438fe15c1764045d2667384585d05417eba9e62ca14a808f34e412243a6e27221c859890b44ccc304386b1742b8bb0fe154498c307a0b40a91e33a133174e71b630c1891d0c2202168ca2ca13950d011a657cbe831312104798309b628c8598d114126809652a24dc718d315e28812e5f8c720639c912424e4691452ca948438a512e0682524998d2be34c438f212e85a9a13320e40c488772be15c9b10e0f28c8512a234c858bb1e62bc4b824c792944a58914d1a4210328a314e2e83912e30c9b86927215c25ce315e6782e8db13124c95038cc340442ccf0624c4288db3122543498d1b4072418464db23a48c348fe558808c31242ac458a328626c369291b6504738c32429281563f95525a5c4512420844b50b2320fe929431362664e4690cf24426c9308e8d20ca2897d28a18494925186a6841c611ce1cea18491c60c480919216244a52240e72449321641c225010692fc5390f092494a903287729a29c8b8309e622c9b88316643c7d88711e40cb69072be10e4a4a69390d6678808cf14a28cc30a709b41c878c309333c404a30740db31c6790714e5b4a69260ca2948704414e33c478c2988b290104d8c22ec678b32be2e89a0c429c4109314429ca91e423243c908e3202499a6119242498c3254a0951156b083f8bf13733c598a325e45c5790714e25c45831202136438439a62ac54829c7929428833d212861a489055912a890b0952164841890125258492851504d9)))
(br 82
(br 99
(k 8 28 0x1763ec2097510a17c479331c625242c9e8930931841e4db29c8084696621e204a39352624749088713e2167d90735d3312e22c4d92111924c4ccd71f652caf85f8d7126a185da2623c46a2e23641d3909714643c858d726627c478931f61d4068371a638818ca709c42c6d91710e1e84a47903b90a57c9a95d07934c4b88d03a1042493929c5ac408b323a52c51a6614e2688f0e29782fce711a44c878db20e2cc6988d92f22622ce31f642c478b212f2cc4f89b0221248481d17e1342c88f0e23497115e5044f42151711929c8990713d42c4c48d26a29e234a58391755e42c8876241750914308b97e308e23ec9108110b2148c94b26a23429d4f0920fc4d8bf15e4e4ab0739763ec358110538c66b92f0d20542687510b0cc8482b2e22ac8c8af12226a484d30312342487d837121126308e22161e88122410f24c7194e1227d9470b321c5590b0a720442d0112150441c41c9f22c2268594345cd9)
(k 9 30 0x9982150b4dc8110622c57986a188312e21443c9b10e4e49793511a42c539b20ae3c84c8af10445c8c83c84288ba1635c6c8672041848b11d264579861b297857882b08408851c443c9110f2165984690b4040612bcd92064ec9593523a4648492313e42c9b9521211064e4579862443890115244861926047a1e44c8bac25f8bb054a2e2665d8af9b250c4b89313e15c9d879a5628c6988ba6e2d6918db2722cc5449ca2625e8488b97e2668086c90209745d0b4a408f30c468a917e24d6f2664fc5d9ce41c0925d93111625c899091f65a46d93710130c518484bb12628ce70a74cc30c8113217e8789fa5221e858538d32166c8858e723c4052f1312442eca908f2cd1b09714e08f10325c4a89310e5044691b11b20648a2e1228484894e0b6b09891574e41e4492fc45c891091224082fc43a2e1172fca193926a51d0314e4749590b5ec16c25cbf30c2ec4b9b21e699857877282404a189313620c3c90b21246c8189726453c8b1467188591904692e818a917e216518809ce0a339d330971c64044d91924621c9693726639ca590317e28c8f1071f645c8594f0be6b85390734c4bc358d71121012251724209246869a1230c364fb2bcab))
(k 8 30 0xab19e8989b28250c498d704a9a68590114e4b48e8478af43c7183f8ab2164089790b21e4049f097a2612e858e32062cca3080a2642c8190f48c2cd1b10b112404a392310e1c42e93d12a4b48d90f0f222c53a2e41c08f12e2064f87f2b217c6b42c6b8f313e144719330fe1026989e558330d736c45849a1e1225381b63f8972ac4cc9f066094208a739c38c9491707a20c4593711e2244f91d0a2578194d71ce26c8488b14e23c8784528c3c84f88ba265d8b886bac22244d9011842bc558bb25445c27ce71220a24c8e222e156738db28e25c5384a9762bc719651020b49aa6208f2ac538e70e21ac4f8bb0454045c5432ca5549897e0bf45c7391d0db13e3cc8e94e4cc838fb16643c48c539ae1024a420cd712a858358bf1ae184518953644048915913e5d8559131322444f95e4695231c90951)))))
(br 121
(br 103
(br 129
(k 7 20 0x6189917e49456441c99a4a5a8af1122442eca119a2969792b16109d46447a164b48f86189991f2d4838d90bf2ec5652d0bb334204a115ea9849d532965a4cc95110b4b4a492b21e588859192f55b25653c479612825945f95704993a1751928e24e838599074d44ac939b2102668465252f41c42f2939629e88788316698a8a23e9c91d)
(br 131
(k 8 30 0xa589388b52ca7af2588479764e4ac8929b614e4e8bcaae51c50429d2534c2eccd08f1641424797a1429789c9461272c45d85927251ca097b2a29984945e8b12b242c4a91e216296ac94224e52c859571422543f8a31aca88519024bd8b0a31422c52b12d1362ec3f9472b2284c09532c2274978bd50c162a2a1e11e5f893093af252c23d392a250c8789344c2f25a9751755ac34c51a4a2a29985fa722f22a626d4349c6688514714728a928b524e5d84f838946a0a4224e8f84e5250ba8e84e88b13229c50a6a2f22146688f97649caf)
(k 9 29 0x2962d616a2ccdb29e9395b1274acae8bf2761662d87114b1324748f8710ae5788e93628c29a9397617649c7391f25e52c9d93714626ca695d29e4f55f1452345d1b65ac4089f12e38c57cb5ade0a2b192906b13e50c4da8a12e5f89f841a4eb984896b2cc5847716121c57d6915f56449d39097286a583f89739c578a34944844c95126e514668bf1462453518712151c8e91f1464dca592b2f62cc739860795d423c518e315e4d4910ea11e2cc518af11229c4d9712642d495127624484618938b32261d43b89f13655c538a32664c8af2a2b0828c24c971a61063587f14e0ba4a84a8722744496a2444d9021c425c699572fc24e4e895113484a891f2e2504bb04948f4842645192224c1c823da11942c91f0895445997a24a1a64ca5a8c84e8999021841085538a1a4d88af0ba13a48a622420b15f4388bf2c248537121334265790b524c4dd471664642fc938590ee2244889b26e22c8f87127a4b4a681c5450ce5893311f29c4288c93225a6c9021869a8588b2a8a28d310b51a6204a115e1452423297a08914e1164f986284598af0b14cc5849096a242428599324ea1e1624b42c42c46703d28c4b94b0b35645752f12d334348bb0a32f44ad4310f21c4b0ac9b23344a8bb122a082d45d91f21e25a3212f2d46c93318629c5d92908f91e4a449d372ae124538a2aea24e718b592e5884689110aa885a92a17a1224ca3217ab085899a16211292ab22e84f893a4a4a452c9fa261064d94110e4bc47ca314529c44da111f286ba8539421254dca7ab225238850d4d254428539290ba1d4509320ea4e850b165841744a92d28224451a32129316589432b2284ba89510a264b09412a29e8478a710a1c43b8832c2234488951444b4cd20427430c990e250c504514913645d8a14d50b)))
(br 95
(k 9 28 0x5888796a136839130972a68e857a2e09745d2908146c162a887f2328184897a14e6984c4b114e5d848a6a11a668a295b15b4a4ab82da3e28a98894a6e152114e316528613c4f8d646c2ec5746514355c50d030d643ccb8af0b1242b691b16d4742ae98a32ce85497a13647c4e93508113a38ce296f2065289f04ea06518bd1a62bc6694b30c1ac8d90325a43c5789b244710a90bb1529894b24213a40cc30a92f429ca519a10251811545236595171434a4a886b0c311cb114634c5e8cd0b117a5484e8a6388114a294b0aa8b8329522741b4811a614e3c86709d30c5189319a2621c4a50d42c47193e0e22c55d0af2a25a8a29721c648b1213a1262444097228c204c317aa08989071862628b8e323623e898a2a3209f8fe29c718af236b79171a625c9ea421071fcae8d312e52c2ea8eba8898bb1194a441ca721e2528b84e84e9029e82368794e6444f95516a50c5988f047a3271871a9e20e5d889a520f22a438c8145c2108c9292ba5388c9c640c4691719a2325d85d89d08729ca91242944a88d0da0685c834ca51361ac3114640c668af0e32a430c6111711c46cbb15d53c11c8711b5542985d93e2346d89317a3882045391746c468752f254466852a3a41ca290321e4f45e8951742e49493d505610514b11ce0e57b27647c11e17648d4315b57d170d60bb45d1f2829f8a3ade2c29a844d5f23e4d4a49372628d8a711b4644dc25d1752c4f48992123e57852d1328c2ec5a88112228c8da5a1434fc4fd13474698478af9362a49b93b15656c3588fa6a5745185d9a658c4f54b17915256c9b91f1a69685d94e8384f51723e1628399923626a438a32c223e4f88fa6e35e5588f8b530c46cbd16681a4a2520c254894aca5c43a90311f4c49e8cd2a250539)
(br 105
(k 9 34 0x10f2422668e93129c24ca29b214e93897abe12f1724f50f2564c4928ce0d63b8a5a7e1323f92310f2bc264c09b24dca893310e9095d2962145494d2922429c9412464f4175252624784d55d12152c3f8a595e132b78a924e2149893a05ca1e539231352743f93128616a47a062420a741c8f2ac13c3592e21e294a785f0ee1fc9e89726a0934d4cd9852aa19c5487f25a23c9942c26e29d0f15e4ac2c9312868c841ca712123caa87f26250c7d92327e28c5791912e6d88d0af26211e42c9693941ccd05452d28a24c5392113a4d50f2624645587712e4f89b89b94e25aae853a4214aa184c93a40c668af30c43c85885a0e25c9397a48caa8a12de574b295f1522f44b93d14e2e4a794924e53427a5ea4a4d45285788f2ac15e50a5a13327452aa242c4f51d09d5050713d2a220e5152723a54cad93b2aa50c85a0620e6689f262464bb05397256c9b87f1264fc3b88313628c61931242234a58ab1b64ac668bd1768d84c52721647529)
(br 102
(k 8 35 0x5d12141c2590323e16c2483aaa6478b912e11e9481754d27c4a5312c4b093910a1f63c8951170ae21c4c49724c45d412ec2cca305c9310b21a4bb2ac8d93725e24447d0f1522044c823c2e97b1468788b2961dcad9331562cc47cbb256504969290b327c4c88715e4e44a51b12d40c4b48ba16102a8840a6a6188181168f89d27e24c47a264c49584ca5e26caf0479760bb23c5195d1062552d41c1728390e1727d89494725c599332366d8b59470ea5a4ac95511a214ce85da5256c9989510e252498790af2644a49f14511e4dd2d09d2a444ca308b46c4a4ab2721723ed35085132a08588710ba604429072ea24c4c88d12a5044f8a91724089104791b2c42ec954c4226ce8abb62194b689325e4b4ba92b29a2449c92726213a949415442e45889aa364c4a089112a49c418a911e44d1f09b15e4c48d8a91722744694f13e24c9a93343ce7)
(br 97
(br 115
(k 7 23 0xaca7e3b9292ec2e96d45c969472964e4458a30a389b2ec94a3613647847aa22be12a5d89e2369a85893f13a5785882753d2dea197f29246c96a1e2364a51d056d1b12eaf95126a43ca707f21e4e43b8a31764d53313b2824a49b95d16f4d4a192d2c64fcad92b1f62868b93916f46c45cbb11351d1f1210811728f84710e1745e95d15e5943c8a32b62be43c47ab226e46c2ed2d51c4c92914544d19)
(k 9 30 0x4cc2acb589b1164ec95a4221ca88fb25a23c22e13aaca420fe9e8870a525c4796b2a24ecbb09b23e1c44644da6e2cc9d92b2a28185550323e2324a9291765c4308712a285842c4d8479764ac9483945c969332c44cd350a72de5183ed172a24ac4c95e23a2bc4f9252ca564a696b2a628cae92b26e5449d93544c4dd390fb0d6554a1a9606c93345d5f0b142c8c8a326a44ca5a362660af1b24cc2788117446cbd90a1ac388b94843c88d93a2649c88fa0612ea58b51462c44b07d8899365cc9b85f25642c2c423d2146d1717b22c23d4b1374cc4ccaf11940c45d6d0af1369693926a54423d4351c0bea184a9c65bcb69f6136479970fb57c67d370ee28626d9b2ba2da8d93323e1acad94b0b142d1710b21c9c8af89b2724b4b69292fa0e452949097474ad93b26621c8d90b2ec25d0304488f0972745e8b91325043ec8145c8193b2162bcc793e5ac294a190b544485354fc2042864b44291313c8f14627c5996d1611212c44b96528a5a8b9013c8f2c45a89d94a2e51f07f4d41c89688f09515c419432924f4c88b317252cb0a161365e8518b532220c4a8852962cc5e8b9226514b087f19447c6c85aa5a5951b047d352b245c4387f4842485ca7a1941c88513246c4d90b1625149d12126a514a49612965651909716246cb0a3a0f2364674418b33225ec9e8fb2c48d91f4c42c4b09470652741c85b10613c8e8d923e4d53304c8853ec13d7316210abd90310325c5188f0d91acb595113d4ec5993314747c4b50b0c1a6647d1929c3ec1fc9d2bd0f))
(k 9 37 0x20e0ba8b99129212c819624c45191327249ca085892a1a44288911a478a916622e50824d075843064849f10e71808c49d1707255c469552464c48e9625782c5170ca2145aa5211738d1f12554c4a4a514e14e27cac9392a240c2989311e2a4999352165588fa3615621c389531c64a45c85096a58449caf2a215615741c9f06623e5a4af24a194ae9030d6286b99162be23c5784723e539310c3a3e40c919731c644ca18b546429c5a8af1c64b8a395f4cc0664ea821568d9b639cbb11f12323e13324e4791f0ab48d072624eca091d23255ca98a514e5d8b908989ca9e579591f627ce31230e30b65789320e9782e96114e4b847c839592065da7e0bb2be5ec9994b0af464918fb23c49895a5e4c48185da3e2e54706648f14e27ca195b30e5747d8a930253c819652665c4b09412a24c48c97638d4504849f1211622a43c91907920e3489f23e4781389254c0e4589c62942ac2ad212bcbb10615e5380e24d976534819272d21842a93114a5848c8ba504488b9296265170a491923e44c559612e29294b25e28c498552822449f8a51722cd0b0479c642c9d9232be4e48c94b2264fc998a315647c5da3624e17451a6e09b2bc5d93308f4c43ed1b2da2368e88b95222e9384794a2b6a19410bb4e450d190b91214651f0b913650c8c91f089195230a754447cb30a386b2562845195529e27c8f92f2c45993b286534a293714a4748c939236899ce5e8514464b923a23e8d9332161c49b97a87881))))))
(br 131
(br 81
(k 9 34 0x2f480893093156638a523e2ec1264bcc724684844cc71365448f88b2bc6c8cd0849265f8638559762fcd705da760a697899a1622c918a927c42c808bd21c818929621330ea504a897647c4889b0bb42c4388125e14d2165d99a09f31cb910b25e27cbd0b94ec2f48b0d724c578639a67d85e94e0872943648117a534508a712e4ec8189f17e2c4b50849724cc2bcb50e22a424cbd10b4048191f13e2c4990bb96258c8589708d96211e8489f2ec4d85882d1422049794e25e9d823cbb35c4f442c8f03ab168f8d72766381c4859722a4870b11232ecab0871628085c90b2644b4a595f2424249c95119a254808ab25e6988f896a165a9b617a2825d8ab13229c2ecfb2762762f51b12d17256cb10bf25ea885e95e43c998d707d8631834cc4dd3b08a5d4a68872c43ecbb0fb2ac4d49f1214245482acdb2043ec8d91627a5f8a6aba15e4c939334e70af9214f44dc429692ae4cd2510925e4cd2b0afa4aa68958962125750f1335944bd43179404a4840a8224a9d90b10b26e96863a721265d858a3a2bc752ac5d87f2a627c4388d13a24cbc88b27640c5317e18e24c5586513a8489291e59ca885d19a17e40895202103494b12820d3284a70b79625844a89d19a404a894b11650489a16116a1ab20af17635c8791d031caf4e423a4a21ca11332c42ac81133162668910af19a4c93706b1625389297e505350ada0652c9d9332562745da3e16a59c9284d98e2ec2d5432064ec4c90b09296242d1f36ccf)
(br 51
(br 103
(k 8 33 0x4cc5313a1843588709aa065894b23a22c93857a5a4e480896a2e13a43c9912a24431ca711d102274b51392f4285090c893aa4836d2d2722c495b0216a2ad410810b14d55117e5586b10e5ecad93b29657cab9432122d42581ca0649c2e85590222c4985793210e4e857a1e29c2acbf1ae24a2acdb12542c4951713916a4a89790b0ba2fc328a715e264bd12514e1946d8bd1321c4899430c28eac210b2665589116a296478d712a174a384e93324c11d4310e29c6d88489914eaf8579ce1264586d97e43c2d42266395611e4c89314e2722ec4288d09e29c4385d28e49caf17e69851cd32165eade0d342c34c87276216559511ae24c4cd0f0bb40c43d432024e44ad3514336c2842acbb10b2c44952b12616aa8850a724042ac5d9674d41765a8991a4a18bf44c204544a6a5a1b6a485aac2202a084ca6a35c4d44793a26a204a116b2f49ca4e13342c2c54345d45)
(k 9 29 0x6927442a825845cd952e48d8792a45a89d14a23a4b8630ea589232026d88188b2461b6a195523e15c8094f2829d84194e45cbb13224450891967142558811252826dabe65423d5136a5843a854ae651cad96f08fabe6549c95b24e8d86d93623e46c9188fb021d449d03282a18af8b093a1d44388f0db494ca95b2aa8984592708f48c2c8a72b64e48d9562461228d9614045e97e1569985e95e0509762ac859411225e9f60e710e27c4793b20648cbb29e5044d8ab29643c999171f62bc4c8a1122204539261561622ac08a9191e644848612ec5f8711225042f5611232642aca505da2e39d6f058a4a504558a0a2e49c2990925e2649d0ab29a604478bd282244fb0a9162264b996f23a24cdb0b154445d1f08f24a4ecc89610bd4cc809510bb49c9a91f25e52c3589742c5bc8135c2025f850cbf51ca887f2b62bc5588926642c538a11f69b84ec8b92f2c2274d71322d44f9b20bb23c499950a797648c9c87128235c4894a15f2acb528e1224b82eca917223c870549762844d85aa66a690f12325e51c4388914e4dc5c95e14e224c08a912e21c8593214e10e52cb51b680829c529b6404bf123236424939252962ec4f421d012364948f1415644b824d232bc4f50f25e4745f8b92f415e2fcb528e25ea68970c6234538bb364d311723e4949689ca5e07927c4f11f1ac9982f50152c295af03e22e27d3709343c1e44dabe226b988b9f613b2951b09b20c42cd30a108d0d3216428bb0922d4289411063586b9021a4ab17e0912ac50d5f1a65345c93b36cc7))
(br 71
(br 132
(k 7 29 0x5da265045c88b2d640c5a8af2a63344f4d31ce35c1c53915627a9789ea1e14729c5fa6e29a6394b0d745c938484d31764949384bca72ac40d170bb44c24ce74cc44c49cbb5944cc6d8908a757c4cd6524e2ad1b1330ab4e4908e717e5244894148c50c5045c8c729a2a45283f97e6d89922e39c93a3e17645c5f8993644949384da6652ca993725e264244d314e1225582ed2525e52c4895726e22ca98ab24e2d4639332845b51710347ccf)
(br 128
(k 8 27 0x5e8bf48c48cb52d2a08a718e2062fc55a2e24e9f90f09344ca289f19a2c440ccf10b15697852aa21561844c8cf28a29c87a9227a624698cf33a27cbb23e39c2449e9b61034f4738cf1b647ca88d32925154d23615614e48cdb18e184a08990559262fc5896a39c34ccf14a9685e84c8af22626c931b21745d84b14e3345289f25e47c2ecdb17e504574e714135c67834c5aa4693a720bd13c5a88b0a11ac3c8970b51742d46108729c284af0d33645f8cd13a2665885f8d729433ce70a727a4b4bc86127e51c9192f36d21)
(k 9 30 0xc742c114aea8e22e678a54b4d485928a22442c8daf219e45d95058a36af869a1e44c6452705faf234c5da4654c978bb6846b8cf1b6614ba98d302364308af13931c4089d1ad5e42d2c897206d24e4bc4a8d94e446a8a6542d4b1284be8a1aca17654c147364d346c93ac22722144c8818c71766796117a2754108b10b1422ec4a8cd17e4f4678a909a296588d9272968510b1174a09752c2ac842c3351f18e2ac878cf10b4cd2d28a4dc8b84b51f26650c5e53f26e514878715a497840c69a5aac8a29b211f4b5412ca44c24d3d2c2a685bc26d1b2c44e9650fe234858d925e49c2c4d718e2f46796152403f9b65f962264b78bd1222bc2c4fb0ab584a085e96a07f36c8904d9b62a49d0a9969123274b11325844f8ab2de6b85d94e1f66c8c715d2de55ca392d2964e4cf16119e4fc578c728240c4189b2341b6548bb47c17e6792f2f65cca98a99b22a44396f13652c638af9f646d271531ce4bc918939569985e8bb106162458a928e48c28e5d94b36c45c970c746c564ab42c18e176508509726d8b52822445786da464cc2666797a2822e88585d3642ecab34d25067ad62946b8bb2fa564a3843a1e39c6d8698bb42c47c932a625e89889a66a88998930a1a2e638b510e494af8ab24e4bc5152312e22643c999ce1ae102928e72fc45d1b2820fe51c4d830a826d88d863aa65385e86399e5048f8ab24e17a918a71b246c8b05e91b2ec4689f14e564978971022e4a989e9ce2a6a889d0b936c5a8c70db1768f8d93ec174334a71392ac5785a97a2662ac2e8db14e46c7d97650436d2313d0b94cc5f895156528538bb12e4bcd934d21)))
(br 76
(k 7 30 0x1843a92d10b1424992f2844292d19a1942894929c999432e429d090e2698890a72c451d1d0b127c2351f0b139c549390e72165e85e8ab1a62bcd702950b0821743a86b12a26c559a6a089689d2d41672d45793d2824d46d89d14e698ab1ae8082c49b14722c1566d96a28a49835cb12125049d0c216253835850a6a184af0a14e44282c4ab334cf069972224538a123e25c528a91ae2746789f156408529230a094513a6985f24c578a71ae25cd9)
(br 90
(k 0 0 0x0)
(br 66
(k 9 35 0xdb1174952533c8b85712e26c6b88b28e294bb2842785d12621c33c792361a636c3f94e04110e1243495514a474bb236144a491a156a9855a6e1947d88106d94a45c1ac12c898fe5589781253c2947923e43c44c4686317c2883c8db0a65349d88325e308485591a650c45881266404288610a129ccf10114e184909172bc36c898ab27c10f34c96885a862bc938da91a184a10a2404410528cf34c4f1010634845d09ea0234c558af25a1444092124c30636c8593b156528d26384f8cf08213c08c24caf31c6d8651023885f49b912a884699a13aa081d4c714a3348e9412441ae33c439765ec8095326e266558cd282204489ce14e2166385314124c7d84d87f12d29cd312d4cc31c9d0d313a9288e92e136a684da2e0fe558438ab33434caf0ab126204e72e419e5d94b1164ec289470ba404979131265046b92b20648c3890b2a2234278912a634c9b8810ca21c8d9b20bb28495021cbb11a3ec4d89336c5789f0b929428881122364a9)
(k 9 28 0x3084e9620d32165e92d0a24d44e87511a4ec5d98e998810b921c4f82745e9761ac4f93710221c4b89b39c18413d3513a5046685d13d2c44091d33c2ec9d9032fc24c439b62d236c2c4610a6b0a4b4a12461429c8890b12a45849d122172a089f0d704e9ae4b4438c75a4b093917a18e4b49a9421765788904093a548b90cf34c25ce7135244284590cf50447c144b11422a4738d629a4a2865841ce9097621c26caf08d2fc9d92b14348ca6873a4a57c28a909331b221d1b15224a2a48d88712e20458a164b48e85a4bb25a474409ae14aa085e8cf2c28189f45cbb08c932061764d8d72da5144f82799e21c9b8892a2254ab865122644a088108114a20c5789110e184bf0639425ec9389b20635c5791f19e364b68652825444505d94a6985d99a04e9b6284438a634c52839c6d94a30972176294998912a5090d70b133c2d6588d711221cdb216284a68d311b2f434c858d931c33ccd0d718e05f2c49d1521642751f0bf11f39d1b09d4242c5550bd12324ca105893aa89412ec21213ea693b28e6d8a10655d4a586da7a0942085f89e18c2fd132421dc3690322e25c438cd0b22f4b915e458274439b62bc2c4d720651c31c4da6634c4987388da462365e8a52ba554b294d2c224aa388da3a25a8590927219aa88c70c727ca0976364fb)))))))
(br 81
(br 151
(k 9 34 0x4cc508aa244a890f0cf2f44e8a50be2c4aba260cf42ca710a11e6686786788731c6688f12e598878992e42de2acd32bc5482cccf2b62bc2fa961dc2d48997e216335010a14e4908559432ae11e4e5670b543c9691d40c19e878ab232216849252964841ad030899a66c8a90632cc528bd10b4a43b8b94ac42c52a3608590e17ca994b1266792b2424e4548a51724ec9991b15e44c5fa3e23e19a2ba47cc70c767c5ec4f99f2ae6cc528972a22a4a0a6e316b1a164ec55863ae614e33cd32562bc33c3f9391525048494324a25c9d8ab23a818b536c13208a9294326e6795108599e5a8a917216a9c88997e13347c4c88510e8c8d913331c2e48194e21647c57a56272554439252166985aa4217e8d9c623642c87a4603595e2f4598929622a4544b544c25863a36226544bf2462662cd4b1290c74cd0105893533c9294b2762548c8a919a2e444cbf2822649895623246cdb39c39c588cf35c4f4b79752f6504989512ae52c9992924a2ac668b11b635c91884a2614e9c869a3a4848f9030e746c2bcd910b38cfb)
(br 141
(k 9 33 0x9a9192024ac8e9332724a4a9840a7615c5497d1361624694929c3189313225c529231562f414c295191f65c49886d922404668a113623e4689317a2ac5f98e26219a574928b529a2f42a53147c4e96f14e252909491314d44a4989a13222ac4e4c31322042d4a926a9988fa6e1722f49108126c2ec3f9422c447c59c918a911631d293ece70668c310e5394928626c7d923166404858bf43c17a12a12a988989624cc338a730c4c4bf0fb244509ce1491fd23119286534b587755c23e73a6e4ac17e738832ee55c9b89b23229c5e98e18c23a73a1e17e558b320242d5b12905a8a195f11e618bd39d1f0672c44689b2322a411e31ce725c31839d1f0fe4389995613339c3faae23e31c8ea6e09b39d0f1664045da2605f95f4d4a99864aca194923a5349d9231562cc7da0617e47cd908f0c30c329c90a1e31ea589b2562cc5a8a919a4e49191310125c5f85f9b22ac7d92934c42c10cdb14e23e2f8b32b609cbb9672de1fc498b113225ce3)
(br 161
(k 9 36 0x42c6d8c310b19e2c48f0ae2d419e8c92916258c9f1064c44b8b31764249d93910938c4992108199e2068588199a2f4848a518e58c4e53b063a5a6186dad61b63f86392e19e90833cc724c42cb58671522f45d8b514a4ec4e9211264ccb78c740423271890a765f822ccf35d1f129129504968411222845895108f4044f8b527a4c4848bb16638c9a93924224d670e347469833cd30cf484af8631522c45c8b314a2fc5d88b24a54c849030ce24caba261b635d2b24621235c898a916a2c48e87f20624c918bb3ec2e431ca693b1362964e88f1a63344ccb91f6618a908f2f454c808c62665a86693e0934b50b0d72fc5990302c4b38d652c85a6e61c9585a82b962ab93309726c30c2716b1361c46697e24c26cd70791ae45844c9d19c4c4bd0c331c27cb333c20247c9d9ae91a1e9e94b29a68c968c706e246298b513258ca89412724d48e9332321fc2d95b2f64ec9289f25220c5f85ac8498633cbf8bf232494c395f16a2649991d1065dc6b96313e5ec31d3b47c12cb315355c1ad370cf03389726c52c9b8d64e4948932ae13cad87f0b6618b313557492849a120c709e48cc326a2344c96316a1fd1f08f10131d3309b2fd1311f13326e5bc3186712e4744d9632ae618831662d4db084af61145f9390a60dc968c72665bcb38cf18626cab88fa32474bb0bb1b624cb79233ece7)
(k 9 33 0x11e31d2d17248c1d89d2524c46b8a98a712e0ec918af1ae4c50327623499a3e26c6157d1a666cac80b894242a5a2b24ba162c434d3310952c989411ae14135caca069b885a6a25289826e40a5a26ca58b32462ec4b8a715e4d46bade1b635ca909a8ab40c3189f17a29cb792d11a2ec6392919e5f88f8b918e26c69a3a1593ed21137464296998b7abe12c2e8b514e35cbd8bd1b623e5d94113614eab88f97e48c8e9372324b4e71231ce15289889a3e26c9589183647119eb894d2b224650889a0236d3710912626cc708098e9a86d89b1f69489195932e5b4258a52a657c968a724a36c988d734c2024dc895440e2849015044047389299e4d444d1f1ae57d2105b475136294618bb0e28988927a2d45f8a9252544918d914e54caf8db1a635c98a3a9c823e54a4a23c3f8849b65449689b1a613733c9a8a92b258c5ca1616234c972b6085a3e678932dea98a889b1a65789a8bb4cc44cc70cf4845451d05ea3e9584ca0218e36cfb14e464e30998409f644c484cf26235d371262a45f9010274d746436d0929a42c89a06b090f))))
(br 76
(br 141
(k 7 25 0xe72061fc878b51360a711f43cfb0ce56c8988b23226c0e21fcb116a14a4084708529c2149b116292c893939c47d0326642cc30db0cd3ec97ac24045082544d94e10c428a516a2ac898712066c8a7826eb094f23a4ec9799109d204a743c4b8879422ac12f43ca7294b88508e22d4949011522f4d32164bc9583f0ae2ac9c94e1d49189d2de56c949030be4cc898fb20224c5891f1865985e84a98622c5a88f23e34ce3)
(br 151
(k 9 36 0x9395e1561b65ac2596616ca381d5032c438c2b2de1623f82e97a2124a47195e2d640c55a5a10b49d01055a92584509394d442d430359c6388558b34742c293a3213344c47a3e6792306739c39c6308f9662066d92923a464474e314a2043187f1ce538204ab45c2d4464af23a39c5291710247c970bd15e47c4292d2724246c90324618c5890b24c1666791d2724fc45ce735c2bc4995216d26a50c9592723229c248e723e504db10e27c2b8ab1ae2264b89117142c4099a1261fc4e88925225c3186b28e19c858b1206474408a11b227c5a8e31667d8584409190a7274cf1f63349ba1e0539b62748986316221c29c73926244cd22e19c4b86b32215e7190f1422ccb905090e4cc338630ea24c4649129ca79272e42e8858fb38c6c88c91e48c4492927215eb88859b61224f9410538a52e46c929286252499411128487185793a224858e21225485995621e40c598e32f4184578db1564aca08e32525a84e8e31720c2598879222ac85a2613a2cc8592e25251c4cce31472565acb51352ac23cdb12643c2cc9d0af29c2747116b0ba24c5997a0b342c47a82122a199e09d2cc3c8950c223c578fb126224918448e2284d70678912d4644a70961c42c943156554528a913a2246b88494240843d3327a44c9490b25a266549232722244f8ab28233c40891334d3)
(k 9 31 0x24626c8e91922e4a48f88b2fa206598af17d3ecbd0ea2245a89d28e4d4408ab22638c6c8db08596213d2049f9432e248d1708216aa089f9ce1ce2890925a1f640c2750b29c25d3510326c2c53307391728e2043694125c188892324245e9611b226c710559ae2c47391627e40ca093e2bc13e11696a1650cb788505644c5750927e4d4998af47cc310b09638c4f98d0ea5e44e8ab26a204c88d91b62c52710b24e51c5093710b2e47d86b91e4fc5e9430fe2264f8c334c2f451c5e92255c9693326e4745c51705d49c9a87188f16626ca38718c30fe26d132c42445a92742424ea1a3e15640c4d92b22e47ca10b11424dc9491f1362aca39ae2262262cc5d39c2d4244b30e24a44e8c306b11f22e30d0311644c9484913a2ac3f9330be26c515272c443a1608b8baa59752661d49e89d05d16a898ab0b3226508c30af1c629c458c351d6106c89f10e3592d3425f47389d22e22ea3a8209d42c4d91f0832d434c4cd132cc42ca705d464968ab212284db10324e2243a89710a35c4893d13627450871204cf0939c60e340c9a9292021364d51333c32826caf0c32cc329ce26a49cab03b23e4b4939251661e4919452522d424865109504739b611d33c850e32a433cd90852025382f49a94338c598750819426d9011b230ca0865252b0851c1ac2bc5d1864ec4f85e8b626c53cab2862cd130a14242599e29c528930a136c40d23109504d30a72022068f8d31b22ac8e8af35c30c8f8d73ed3911f19e6690f)))
(br 154
(k 0 0 0x0)
(br 71
(br 141
(k 9 29 0x28e2948f92911a2a45da8629c2fca9102214488809a623e9b93319a6d8bd14245c50c6191f28e21c36c6717634ce30db07f30c668bb117234b10db0bb54cb30bf1b634d2f0c60bb36d0b1230b52952711322e4a49b0a19b640c5a9771421a42b8b314a2a4858bb17a18c939160a545c5e88b1664bc498a919a51c5d8d33ec1a6858931f64cc919131b65594d13f0bb0b117e1c69f93730d432d646450cdb11a17e5488ca3e29c51d5f0b10962348093f2922948c8db252858cd1562cc979270bf34c971672321869694b2422c48f9310a74bc59d0b0c33343b890a2e48c1dcb30d92fc4b88b43c1a64652f09317134ca490926e4642950b51c295290509c6c886982597a3c8718a1534294294e32045f95f2a62ea2269084a4b9274969310f214a4889710928411261a0212e50cbb0a523429443965464294bf0b9534db0610a50f4258930ca1444188717e1c44b89b2962cc468791b21865a8811762e84a4c30c352cc79311222842585097a53caf92123e234fb0a50e342d271191424849892d43c38ca18bf45c2cc4699a6381fc528952621c54319a2444dc30d252c44382c54326c24a5751f27451d0f0932342865892311a24cfb09345c295191162724b56d0db2a4938898b12324a44e939142334488fb11a2a45ea660814a46d95616a0fe618a929ce7)
(br 146
(br 109
(k 8 30 0x29c892e4a78d72e661c2e52f1062ac598b10969766794b10b25c42c55cd728e4c4a08b310b4cd431834fc4fd2109f8bb57cbf13f266266638a747c14e21cc711a25a619f62664bcaf11f0c34cce70652164dc9b05c84f93a898af15654c9694b1664dc7d8a71862fc3c9a623e2c4234bb2a418e8593f38c55c998ab1f64dc9793f15e34c5fa462ce31d3914319e274284a70bb2a444cbf0bf48c988e70c73ec5583a9860ca40818e408ea274b942435c8581425d8890bb15435a16678810b125c918bf0bf12e548a6a2617c2848718617e4d8b395e2ac2fd3713729ca088f89fabe29cb9143152978678bf34d0305ca1622519)
(br 145
(k 7 24 0x27e284849192ec18caf0bb1c659c9c9092964d87f15615e819331334bc2ecd311f2669ba625e4429430e22bc46898a8e55ca0881122284318ab1032f49491913e34c8492f35c136579ce013cb135c4d9762ac408912821ae5e8d3296564458b517244c598e31f64bd0b)
(br 46
(k 8 29 0x55c489628199e08a738b30b11e42c53314e2bc7d84b9431ce124458b52662bc2894114e27cc30d221c4286791a35c2ec971366792722619e3385123e4bc49c5d94e22410658a2e12235c9f05899e59827ab21867d86910a19e468872c25050b09131c2ae8594b27e4e4a092722e58438d311171f69083a9ae27a29ce70712fa1643c8892c28183ca520a4936588315640911fcb108e18cb52f42d471869076186419130b60ca458870cf27c2c85507f2fc5e49b2c2092448489ce1c4468949ae2144a4c707f1162144488d12235cfb2042fc4085915e1a43087111a27a48a120912d41c4891861844288d34c19e488489172825850b0b21c43c8859ae484849130b13ec348a1833cb542c6b8691666188709129c6383f95e14e698851126c83884596a24519)
(k 9 31 0x939430a713f30ca99f627c22ccf0e35acd594b09f34c9992f0b507193627cbd1f63645c850a2e2c430d1f1522bc38c5d97e13e1364488b39d1302f4d727c5391f22e30c5895309f38c31d4b12e2be49c999172b2584a78d70d72c4a98c617a3fa1644c6184f57c8497b0b512e19e40cc32c2859410b529c1d46b10b0cc3c8859f621c25cc70c719e16c4488b27c30cbf0e213e19e588bf1cea18690c392e22c278bf26c16a0b12d4652be216558bc89a5d4a392f27a2fc40d1733c738c71f6424a08592443684d8c72844284f8538ab3ec948b117e5c819cb112227c8b8bf1ce4848488b10a31cd711320647c998331c613c358791f620c4f8a718e4685aa320ca54902053d5942c8b99e27c47cc32f626c538589f61626b8639722bc468a911f1c65f84f95910e2fc719434242fcaca5e19e5982e5032ac2c4bb1312f43ec61933484484204b54641868b90939c35c30c7916a29c4086b9621624f8630a721c57885a661c690885a3233c3ece717e4bd4705e9c642c42cc31722a42fcd705e8ea3c8539020812fc5e8892522cc4d96721631c9993e13e4682cd452b25dc4689b15264c538bb2ba51c9b861aae5ec51d3330e4b49393f1722bc5f8e32c431c2cccf4bc19e818c32ac908e75ac4b))))
(k 8 31 0x47c2c45ac38cc72d4cf14e4848991710b0cf52c9302d97a3f9372463ec548358fb2bc42c2c50336452cd70c743c4b89317a13e2985b1668794f1ae0ec4e86b28221635d292724642cc87ad625c27c278850d72944b93924e16c1d97329e54ca198e18e71894a421663ec31cbd44c3ec63a9606742c969310b540ca182f5135641d92113a24ccf10f10f3ec9491922657885a46698126528fb1664848994b12e2bcd324612c8f91713e2c4b909f33423e10e819c648c878359a635c8997e19e1ac22e668bd24e25cfb232738262464359090da4dc8112e584198409b21a4cf142294244bd0d335c909391033ec162899ce214598cd0cd1622588584b2e434c464898b138d2310310338c9c9231ae5f956030a266388999e4dc5591f20648c18541055a267392111338c6b8739012fc40c2e4638bf44c4f8b312e42c679230cf23e28a8993a1ce5388fa4235d0911323e2944f8b106e42c818d73ecdb)))
(k 9 30 0xdb1a626ca192321e42c5984851920249c4cd0b0db4dc6c94b10e07936c899662867d829cc72262cc5d9a648c22cab0a78892967d89745c47d0308c98e5c48092126218c3b89725644c819170a738c2f91f1b2978598969868794a0c32f26352124e52c978619b64a4489ce12212d29cdb1ce6688e853853a9e3eca524e1a6879912ba524a6917023b22738699561492c23a873a9a668539860559223a869186294892465c87388125424c4c4ab1125a4a49231b639c809292741ae36d2114f1b663a26275590f225c8193635c25881a3a4842266391d2de15c81a3e156564a70b339c156ac86793a4bd17093a169b839cbb1668d85648b94731c872843223c98613e2ac439311441e44d8d20f218e2b2558970be22c4e94229c8e861224a084f86d91a3884f8858471ce38c9385522607229c9b2821943b91931c6c85f4531426b889a9e50c8187120446c2eca11569180826d9611061c4c70b330c114310872847d84086d9362386192e27a44861956082919030c3156699721762266791f25a484718e722e1b633d471661a69188b9ae0999a65094114e57cc70d3464618512bc1ce5084f9a647c6c8b310e48c6b8e32442ea4a1ae1422e42ed1b1ce6d92f14a204a9))))))))))
(br 121
(br 104
(br 133
(br 148
(k 8 25 0x1ad3d2a23f85356f11d2ecb10e71067344c99a1ce758a8a820fe9782ed173eca5a7e1ce5389b95610e6988b0a0858a6ea693b0cf584ce8c699a13647c9b8b51b233c53aca13e26454a6a26e39cab0a8a6a8994902dc8115539d7b0994d4a493f1d6296c48cf4f42aa52a5e938a313d1ce5bc2dca31862cc4f51f24e27e69877b0e0ef26a5b92716a2cc6193f1a6a58c699a1de97a3626c668d910246cd9962264428a91d624c738739561ac2c45d98629c1527789b99e6745398328c97851a961ce938d30e732c7da6609e96e52c4dcd907d2ac499de27c8f917099146678a5a6610a7593f1371f647d2709f96e49cd30eb04f1c4328a70fa29a4496a1a66587d851a9620c738b11562d4b31691564bc8f9510c22cc4487d3340324c885092132d8831112544308da07d14a2c4498872865b8a71ce548588892ed2d)
(k 9 37 0x17d2ba11eb889d26e2049594b13211e11e33c2929995d10e5d8a58d645c574669ce5885905d962508c38e72cc2a26185890333c5a885196408d35644dcb71d608f5244c8a923440d41151191292588a931e6745059949c5044c90347c322a49610e72e4528b71de33c4e95d2e245c9f91310247c4bc6694b11f24e5e497a7ea0827cd9282c082de9294b5648f9652f22741e9bd2ba184c88cd1464f45bd2f24e87855b6225e34c5d8831d6494bc8930ab1662dc5089324a6683ed2713a24c618bb44c518419892f2a584108117299892ab224e6252b11f43c4cc8f92b312b485b94b5c43648d0499723054954535023c489b24f4439321545a8710da6345087d0b2214268612a22b254452c2b22e9ad5bc4886124e6c8a720411e4c88112411e38840a82304668610ca244429555341592c45d29a12c29c930ae1242ed4738a6b489153282d48264a9902604b49414d423c7902653535a6645a955564d89250ccaa2a698132a9b85649b94d16a1c4448ac9821592dc93879204d9092184d898110a29c4a8a23322b21f4b48493649e847912264308711225288991f286bc84c8a32045588f12a144658cf564d88acb320f4a69350f22cc2049114214652927302574818cd1274f413ca0af25a44d5510c229c5dac20fa5482c42c503176214b795d10f634aa97956413255a822a6a6858a4e1b29a8935252d01cea58279b2878a71a65045bd332e42964fcd94dc33c87aa60c11465c976102968a5b022262925d8b316e10f2e4a327a5d4d28ae16e52c5d9560b12e45d9490fe0feb08a59562969a86092a1e49ba4e1492c452c589023084c95217621c6785ca3e49c2e50f22e81a3a1de39cbf94f26e1f4aa87391e49d1b))
(br 129
(k 8 25 0x504a926e2fca18d314d49c9589ba4624e678919de117365410cf5242c4811829887793229283896aa226211ea993743c43c8bac219e535391725f44f4559331de43c8398d2a22d68f8bb08d53412f62d513826bca18c327a17e9993116b47cb88b315343c56ca0afa15143d4915f1de47d232c5250938bf2c51b10f0ab14e7782c97e24ca18a123e1566985596a09394e559962cc2665f8611162a43c9392921b44c8750d927a6992721e1b28388906b2b25f4a5927152538b32e450c5892320e49c8f9761493bc9885f94e4bc598c315f55c8ba3633d1d)
(br 131
(k 9 34 0x5044b8cd12a284811822fc558751522e4449690a55644e8bb1b2285251d65b4af8bb13a1c4938491722fc55849d2d27e19ea299931243c62cb9544aa8fb2f250c3c8a92c428a9294e12d2dc518eb2da39c4b4cf19a32cc69890ea2a4498bca8a5544489d1562e4529320bb5445c8ab1261f4b68a91a649c7d9552865e45289ba4643d3314124a2fc558a917229c5d9470c26344e8752a20d92dc558a9172294995845045885d19e1ac429b50c22243a96930665cc695d2c256c879331526749fafa12526650c919625e44995124ea485891a1412a2928b92269c8b68b916a2dc538b099e2ec2e9492aa4943340ab1552510e334ce8eb23c4a83c93a294a18ac833d592a650c55adeba88d24e2e4b68712c49680b151ca891e92849196584388c1272a2a4203fa821725b962264264d314154c5489091a2429c8a547cb28498bf0fe5641d44094e4842fc4cd612742741aca72ac29c9926e28ea485f8b712e28ca485c902265410b714a6782e49f0921fc3e8a31563042745c91211a50945152172224468a914428446a6e11a5b84e99e174bb4d40ae6c8991022245387d96205ba964e4ad8b10c2484759b2a98a93125e48f89302249f146245510b1564738932422a447ca50a51b29c85494e0ea2c84996a1b44c9721b256c53899524364cb13914228c658a533c4dc678655842ec9b9990b22fc358a91265ecbc94924629cb29532564bca59272ad1d)
(br 135
(k 9 32 0x1320d930c598d94945b8cf31244c8b93b246274c196228ec284cb1a24aa28a4ab62e460ab2166b68ceaaa24a10a162be811e4c9b25ec7783d2865545d1725755928a12e3a91b13a9e846d495e430c5b92d2a63045496d2aa334a2ac2286514a983d25a554518cd26e33d210ceae22e252d2554409e485591721b26744c93327a429890b520438849236528589611021e5310bc86cb125a55113e14e2e87908257c5485109d2a23043e85d16f1725444e8ea26e988cd152515590a50755642e439146304364510ba9083885fa4a13ab08911422dccf1311722dc508a5102a3853d592fe2a47d8a32869984bcb95243645e4c319a1f45289d15213a2e4b3265351350f23645293310a2648d02389f262514478b96242885d0d92e240923082294369331328f8988d924e48c2e9491422a4248b091e2929e8b716a2c5650488389622d4204a714a2647d9724b4c087f0a128649d370711843642c4b93129085caf216e1724c8b146c5256509b24e998ce9793124f531159135524a8ac224a484a48a5142678588a4a6e54849d513622a44685d38a48c52935302144c289933a624bc96547d1d)
(k 9 31 0x6198926a94823d1b48425d4108d962a58739462524f49a858a4250430d4527e5ed1f04ba7eac8588ab3642c52d0a527c13a2dc4d88f45c2e893121564a789fa8e16e8f84aa8a4b4369761762ac2dc810ba1d45292d32c484b312128e53c2f8d92da5849891627a484d3045cb7166948892ba4b4a2935242584a0844a8e12e6c8d318b1292dc9f95f13e484bb0b747cbca4e26a4a45295308f96e5b4af93539c93a7214116e5d86251b13e4ec9ba5234cbc85b9212ea5b4d497926a4e44fa4e5948fa3a24e1764849495945c2d91f14639c8e92f166919511351b233cab9711514b413e5d89114624c308a922e39c4b94b25a33c6c8eb1252c51d09a8e72c247c67b129385655128ea28b289ca6a1e46c892962468448ab2944d44955127419e9b9511593bc25d172f213aad92715951c9e83a91d624a285d9722b27389a87913a4687394517245c9387127a4dcb123e9082fce7156294c69471622746ca361625649a8e70cf4b433d610f22e47584ba2e1b28e861a3e27e5f91b20428c778cd2ae22c7591b24e3044f8e71522e48b8ab1964c839cb31272d42ccb11722725f873ac619c264a32963bc618a599e0a39de53c1cb062a40e45f9392a253c8d16647cd78cf2ec4583acb19ce33c59859a3e52c618ef05d2ec1764688108d58ca597e26e1dea8946278939430922143a85d24a584cc8a91454d4a88a896148423454a721769685889717230c779322fc8b95b16a53c2f97658c7d8c599630c4597916647c4088313215673b062964b51d11f0bf17b4bca791f39cb59692c24dc47d173ac5449c8ef28c6509b28630c3f86d13220c5988b92e28c51d511564bc2fd3729622c2ec65a4e1272ac598a315252c4b9ce30e15c938e72962f22c85d97e25c8f9deab829e5f8bb1627792f08b47c7d8739862cd1b0eb1de4e4a78a326e33c8da5694a262be49c9aa9226a998a7)))))
(br 108
(br 103
(br 78
(k 7 26 0x21e25c9f96114e4cca291f0fa4644888790b135294810b1186818495354c440c8d087226938ac98959442c8caea2c2b885b8e216244c28d2515e29c989214a444c5895a10b4a48188126444c850a316247c9f88d25e24ca3857a6a4c49e923242a085183e90e26e564b114a1e4b2a0e20e46495)
(k 9 32 0x10f04c8ea4cc5a942254a1848a165042c84c8fa47c2c5130a14845343e8589324685da6a2ca98825cb104b92d5154110b474878712e226e8f88791a28a8993107140c5053510a3289a89a8519329b9132424c56114ac89452664bc1e93f30224e2f296a824ac4289126e224388950b216e214a10b125a49c9e90f27e224488852c2a888d127294515230b5087962aca422826049f92121e8f84dd0f5c42c43e8a1132515130a70a72dc898770fe2245853728a24429ca14d420c5a8a70fa32c499711275850320414e32d6126e515191612824b49787912a44c9589f2324844888d23e14258a2a2b42162b54b292684265911914748f93d25e15e8987906507906528c4b87f26499841a9a1544f88b0970f223445943266204b88ba09e5685994e5885910b1431a622d4b10b2342cd1309928c50d5927ab083824c8814549e90a28625c4f885a3e58444d271264e4568b314e5a8979132965648e92514e2cc9c88554420451a321062049987d132184d085923222625a409692724f4a8ac26041d97114e528294584b544ca0a4215a98a5212e24e3f84f9764dc89889ab222a999710569762049511330c54c5654b2525a8938c314e2cd0309ba824a483a3e23e484518819624582655910a2b4af84b0bb1d4b2891126508819962528c89b92920e5282c51516641c8f9192269784941025aa8222cb493d16b5249c95911a83a9a051481a4a4dcd7a9a25ccc962206328b7286162c084c8915a4b68d308110752c7797f2da50c2c93f12a4cca493750449cc08b7454565612e22824dd1f12744c5048d2ca464528a19331af34c9f88b10a2ec518a596629434d1f08344d2942c8f))
(br 105
(k 9 28 0x29cb91592ac5a89f11e4949889523252c175152522b4468cb14123a5b88d92f2ba2d48c92924622c23a7791b25a274a2929262464a58954ac9089f26632c9312722a47c21cb726a24499044a3e40cc305ba3e31623c8f89114a10e508ab1120d65a8ad29217c52c970475592dc2317649d3725632c3c89525e8584a51f2ea254a594f27e5344b852a16504548ad17224cac8cb3ec23c4bd2925648cc09712a2564988a092a28c908911422d45c91d1de2468f89d29a4d45295e29c4e87d0e2409232ca2244d85b8c4ab2484a511e2b2a68ef08b0fa3ec479261a4474ad8fb4bc21c3c87127c294af11d24416e5299616e29492949262548ad0152ac99d0824745094a46c2c8650d218438a5a4645694924a484b508f2b22b4408ba1f65242b52123430cac9191522d4908af254584584a911e144819270821743c8952ba594c09251421868a854a6a2bc568409965a44e91b0e22449943c17497854a5a16e908af12a32c5684096a102a688d17621e132538ef0b728c978538fe26c2d44092125a1ac2e94a0ba5ec9715347c294bb122234548cb15e8e8468b551408f42c38850a3a5b8a915a1e4978cb29211eb08bb122485250b911eb282e48f93924a1ac3e89b1962bc5da3a1025a93711e5144a88d1525846508114a2d49e8410f2254b286927507)
(br 101
(k 9 38 0x12f44c96925584b891d12230cac893aa2579351512ac9884c92f5044949d12624e4f85695926a27494a4222a8c94510240ca690b0a591312f234504aca7e186ad84bcfb55c316558c313a57c5aa7a4ac44d1915711a9892e22a75855d2f2964f45391940c1860be5292e252569270921867185a92623a6086191e1d54309ea62464609212169984797613e44c8b0a71562ec338fb1164f489a9e25224e388c313e604928952622ac6094111314a909331432b28a894a3a464af45c085a06ac87111a11a988a92964649988c92a5bc9692945c52c4594f2c655c9992f3ec9e92314b4848e89fa2614e7585291d27a44cbb0fe5553713d5044587f264aa92d312474b4923322684c087d0ea1c4b897511a4aca69352b24e4a89312322b49094516a2944e88126e5b810252ac22543f88d10a4748a8410c21c4928a9052a6a5944aa322b2599490a54c42043b12115c48853881304124ac95e2b2328ad05387f21623d590859025a8911522cc568b72ca2bc8a8610e24c8265352162268e83ca86534358a915a2544c48d25e11a15e3e8ee2b2122988a713247830ca512222c5489715e4f85a89f11724d2138c11a44c408a502b902c48714d4428ad1322549d43c23a5046b17923a5a8bb15a2bc2644093e1763a88ea421210815e5412745e45489d1645048d12d15e528579f61825055505a902a691511d59507)
(br 97
(k 9 36 0x2823048e8ab1722744f8a524a22a589312a21c4409351362528592d1162eca288aa4225e8c93b26629c818cd96f0fe4dca285ba723acc79310e213e47519081544a18a0a5e12c27c51a1610327c8c88327a9a8475032944bc8aa5a27e94853a8e44c22ca39412bc25a9794328e2c42c4b723a5d49ea9a8f8ab91f14e204fb0fb16e5b48189b16a5f4b291d29a44c9f90b46c082584992da0ca5c8591122543b8af07f44c4e8ab13e113286ac875a82594a6abe1562eca50ab4d45149a9412340b622d2125a4ac710eb1ac52c478b724a504c593325a21c11e5ba6e0894dc7712d0a54fd1f12a0c151513256858a091f26a27d1904ca6e0d69a87114a464b98b111a4741d91540c57ca70b128638c9b94d0e2464948b714a9896a264a99692f65bcb28612ba534b189d2be2142e87512a234a08ab17655c3b89a95e3045889088f2944d4a09595b45eca58ab12a4bcab87f27a23c5792121c15e558329722ec46a2a14a4d46087128a51c8aa6228a57ca70bb4b44a51b3ed1708ba865345a8b931229c9284cabe2bcb685296e102438952961662dd1512542c53461292544388a69371f629ca88af2fa1f6a982789738c5c89d0b746c28e25ca59812a2694544a713a22c5783910e2dd5926e40d250b7097206928b8a864ec9b89d2ca46cb52c416e5445a9624951f04292f5649d89292e898a6898aca4dc4289f112524c48812262648d08d93711e2742749b96f564389512c43055514962429d2d2da2dab086111a2152123214e2cc3ec5b9032964ccce951262528870b93042dc650971022e84eaca0fe2948f8750e22745b8b32644c438921234264609812bc25c718b926e89a6a09904727c4b90b2661fc9ba865a4a485a8b10fe4f4e30e321c1f4a70a5464898a48890b72e45915127a8f85b87194e988458b916e294b314946c29caf4750f)
(br 93
(k 9 26 0x6096e4c4494838b713e2d47d919236908909421211424a4a091b0fe24c5b8ea9a83a8fb142518ad1520ad45c5393712141cb69352364e48190b2ca27c38c9ba3a5343c8a92342e48e9de594288fb1522d45688b91a514ab0b94a48d9572762429b85f0a14fc2b48f24641d131412541562e83c9722bc478a112a9e8484b72462a4a68952262e51f08d0610af2ac45ce344c4a95926629c29d6526e0c24b84b8a72e43bc6911f40c25d311132c28c87d93327249c98a361de8589f1462b25b8a88aca428394a2261fc2e45991f1942552710e1724f94d1312ac28e948ab3ec3bca311514d2545d1820ab3bc45ca09725685784ba2e474a493313e718899150ca05745c8a94d2662e845c5d40c2bc4a4a68ba8f88b93e29a4989284911a1c40d89f29ec4814d152162588b95a26624e8aa924785652511e1c4568c12e2544a485d10b4a49888ba5a51c9e913113484919274dc2169496e2ae2dc499130ef1dc938b528e45cb28872423ec91a362b228e25c4d8ea0ea48d3708f27c3069286123a508b515224c19ca509b5141248d1592824a8a288b13e2549b8a511a4548e8ba25a2a28e8e21163ecc11211725448a95a0e222d6541cb1)
(br 70
(k 0 0 0x0)
(br 131
(k 7 38 0x28c9722e53c1c94b24e114b49590ea8e89f2e4aa89b0fa28e9b8408d61728a88f0a228623c4986b2aa1fcb10b92845045c91f29e0b44793d13e535451272740a622c758930b9194308fb2c44487d2bc204518931622bc5d2c211e3ad490854e4136408711422bd2d12a2a456832a4745852d1d64e4a48ad5045c9825a854c8128a474508ef12a224a493223ab288e94a0a12044c8a92925847794516a5949789d11e294a7)
(k 9 35 0x10f0878991364e4b291946c3294e47cac9470ce2042c48e9232562428d91926a5042650b05b47c508ab2dc47c2045391f454499461024c4a1a2e2b28985b88b28e4c48b83e90247c970b712e2cc53a8a16e29cb08a328a1e44389525e22a5993e14b43c9392b2361e44a97527a4bca492311d48426c9f2ba23a519332822828c845a2e47c9c9134dc26c7795e2367d92723a4c96128a524a385ba6a2b41d4af12b254a88aca721364093725e4b49892110f25e8f810296a824e43bca09324ec9892126e4d4a310b46c26d131412428c842d0f24c25647ca08852648b09b4cc226939212ca4749b92f2622d49995616e21c89a2e2320fa5549916e538988b722ea684c9f61024c4498990d61c47d8a5a5a15e8f8ab14650c8d91728242c264b712d574b138c08711624a4f46715923cab87709d25d0f272504579664cc495150b30ea7582bd1521694849a8e14f16a77a3613e2bc8d93316a25c529464dc3ad170458b53bcab13f042a42604ae95511d53422d511214d4214c10a55848c8530c28789fa524aca08534b15149c88f890a1e9389291d2bc59452d2946c0e24851703091f24a42a82162508512c230454a2a1165196e0aca1e5289126a2245786529c10e2f6484475592c224a9aa1e1425488ba2a12e27d2909722aa088a90f29a14c539620d68d8c8a3224a5196e2d47d9020b122e579250ab16a59858a1e0873bc8b94a3ec40a2621e454a085892124a4547d91f22e4b92f0b327c294a70b52aa2944d8c1282164a19190d642c8f87120425c5894110b204b710f1d416e8590f16c47c454ef1f6518274b122a5784b8a315e899c65c81168793b2724c4a192b12e26a9392f2c25549f8474a746c9289d1192943e86096a2368f96654ca294722e4dc4087f0b123d03))))))))
(br 140
(br 96
(br 94
(k 8 19 0xa38c326614e4bd0b3bc4d90f0975651524e50c46cb31960a48914545392139cab09b45c14eac88940c46c28c811565942688907e45d4b10f26a22a73a261024989091322e47c44cab2ec28c8994326245426cbb23e48c4993e07d21648c9593b13552ca328e2eca292711523e909172dc12625c7d1522245a88b22e40c44cbb2bc2bc4e4ef21e4dc43d3109b51c4c449887966978548b513c26c6b11b2dc4dc97a160a33bd1f17625e4d49b91d0d6898458912168b81fd1550ce3)
(k 9 27 0x1d50b0ea4f849a664dc3e94719642c57889156147204978bf2664e45595d39c42c73a820a7156859c69a871aa21c62682fca321640ca191f1722b44d89f0fe49c3bce345421645a2602bc9350c9883ab4247d3545c044b508f88593927c224a71c62ac5987d15a9a846c47c779022ac598ad4d4baaf22168988f9ce2162698d2a21462e4558974540e56515e618ac87789b94e45c27d1f1032f25f8ac9ce44c42d5107d45425c999c62c25446d204c6835aca22a28c658c325a29c368ba104a488a055a162668a87d504718b314e2a457840a1e122b291314409e5042097542c47c91927454c6893aa226a8b8851522d4539652dc2ea818a90c65249593b2724cc579230750e343ca1853aca5849b92752c505a122e14e2e442853aca48cd09392ea9788192a0ea0dc2e85f29e27c3f8938c642c4994711f4bd151331567388784bc318934542ace728e5e49b94522ea0afa10f1d51331a1962dc102102859de32c752261fc4992f22e39c6853715e12f1d45b9c615ea180acb6a1e5749794f0be2bc1d84907227c278e7206b28b0839d471de53c818932962dc87b1638c39d490e350438cbca464ec4bd4345427ca18b714621cb28a715e39cb910b07921e4ad1526a4b4bc9451ce59ab215654c2aca7073b828a88b28a59452ca993b28a51c428a712e4dc8b9c61c65c825ce32664e48193713e45d3505c9534548d94529227c279275f415e5ca8647c8926445c9b91b12642ca088716e594718e723e2fcbb13323e14e5f93711245c738a912e4e4938b5049a3e21e61897087ab28587f04d32c449271ce10b43c8f9a12829b9022161fcab05c9322542e9312a24dc9390f1ceb288b97628697885a2612e04e53853a5e2acbb8bb17e45c2fd33272504938b738d1d))
(br 92
(k 8 26 0x27c7198639c5b8af0912cc13e0f2478a0a9644c4b85b8c2144c312f2cc488519ce858674811665384cd174a41c6878bd4846d8479864cc4b8af2264a4308a71661e4439213bc6d92729e17aa3894b3a25e8796545418623c9f0be53c4b8af1ce4549390b2ec08f54c5188da5e17c908692822bcb2a2a2dc5d8a52b64d48e94f13343c21c5194b42cd31591024d48e9411264a416118647957122978e31de11ea091b2464ed1511544c4d48e92527648ca79471ce24c909292265d8a72fc12e4849791310f11647986504498af1a62425b86992736c30d291212ec7387193722e48cb285e91540c43d471474a445c9ba2613e24cbb1ce5fa861222de909452725d44c8db31a594a088797a26e5d4a092b2724eca399f242a885387505e9a64ca2a0ea2652f0a0a3a5d85190f10a2ec439452a25d50b11d1224845ea2e4a51f)
(br 168
(k 0 0 0x0)
(br 144
(k 0 0 0x0)
(br 76
(k 9 31 0x46c5b8ef21e47c718a71562bcb293317133c519272722142bca912a1965c44a8cf08f8ad16eb88cf0fe3ac858791c42051b24e4cc9c94a5d42bcdb13529623ca493328a43c4a9751b650c5796534c4e454a3a28a34c6592f1de33c718c0a1e12499ab21860a530ca18a312a36c8f86123a4091b15e4cd0311d0af0c29a92204a88b885a6e94902474b691f1c643cae841604489492722724a5652d40c24e9660fa0255148e93524e4e4819c109746cac82d342b28490ca29cbd00db4e571494bd0921944e8a715630cbc8810a9564a18b324e47c5c4ad0916c430a2a26a2162b4972664a432c9f1564e43aca912228c44cac95e12e4984fa4e26a8182448f1de28ca715924e3bcd30971f405298635a162d45787f1262165197523616526a5653734c7193924e5b8659b60612045a93326e26cb289127249c50d1d206194a289d14e286568af11e14634d290a51f4cf0ef19e43c93894a3a5d44a8a31b65648196609d30ca18cb0712bc3bcb32ba4b42b54921e4e448a2a0ef19e8a89f1164ec9a94526e2bc248ac94928e5148d93b26a4dc5b9c6474205a112f24c4550b10b634538b30ca45cbd58422a3bc23d03184a29b126e16a97891035a06b289b0b536c7389f12f2bc2d4b30698c21c85a95611e42c8a8b71ce658858ca15e2d5291c61d422a578b526e4cca29811ce42c9d1032962dc938e31b62bd1714b22a2bc999035644544894b16640ca308f0e71251231b660c4187f38c911022dcc0a2a45c23d3711568440d450ca124bd11529628c979371565e43a8614e541)
(k 8 28 0x2ac1c5290ad08991f4d4bf0c221e718e71264744a4b52ea10e274af9172ea23e5f96e2266d9022245c56515e2cc1351c5712ec1171592750f2fc43d1f16a4e48e8ab0ab2ec2fd7908f97e2789310f22447cdb25209d16a5f8e715e1c68b90f2da1451310322c958878bf34c43c899661c648873a160cb42cb72942fc2fd610d25a4659492ca2bc599271768a858448a2a7193922e22c5197116a52c22d6114e57485913594595492da0d2a2840d3916e558568e34d4176348f22cabe91d0ca23a4084913b2864e52508112225e9291210358431ab0845454d88bb564bd))))))
(br 144
(br 92
(k 9 34 0x2046093516e48c6689a91649c578db1611d4758b72a228cbf1b64ec5393d29227a91877a5649c184cd0a1ac20b758481072114559a6117584fb23e07111e2754325e644be8cd4a4cc959292d88fb14634c4f8ab04261c1a8c35042845896123e49c4e8fb081505750851a6348518a09d60ea428920a113a1e43a93b176588a30b147c9593327e49c4497d1a6928948a09625d4b695a1f61545f9330b65245384395e1e4504a315a60a2a11d27a4fca38ea9c86096a2aa5b4a511707d962224af0da1e469858a4e4dc1d51f1ce22a5b8a71c628c459352f427c7189b11711d26c929592ec47c551172f65e42493d28a57cbe95924a588bd12522e30c0e24b8fb2b22f53f0729a8389ce27ea585d9172527583041c4c31565649f09f1548b09c97a13c8f0bf1d624a5188b18c51cab8e712e334af8c126a176b19750c34749f8b53bc54c45c9f0972f46d8b549c2f428e5e9172c42c4bf10a3bc5683a99a2b2608b52bd130224c34d4538bd2ee2c48e92f1d622c28cb711e34c77a3611e0b75642997a0712f4a308b1e42869297e17a224af1352744d4ac91d34c10e58889334685910498ea08f94e4dcac9474d4898bf22e56c1e9431f626c4b9021367191519a6088e8668a34944e99126a304490bd48c1c4b514a24610224e4f8b712e24c978a54d4a389d22a5681884725e50c9b9491122fc9189d23e51caa92519a428d493524e2dc4d53d1d634c4755919a2745299d2922b2a39455850f0329622bc23c5049707524c508698f228c062699f61a68f84ba4e15e458b709b29cbd1332d44284794115a43c9d0bd29450cbe94533a2ac938d32ec4dca295b2662ec4e99a16e454c10304a747c30493272294b0845d1f51c5094309f1a428d5928224a4e85288913e2847d8d312e2b4bb4d42ec24cfb16a5044585d95e43c2728a94e4bc7784f94a2c445cbf47507)
(br 96
(k 9 30 0x30d792b62dc51855a2624c9782244994e9e89f0438c35bca7204669271c62cc578ad26e2dd1f040986348bc976102998a108145c1128f88b26645c22ad2504224838812663340d6448a343ca0ab29a8fb0594541f6408a214230d392920564891fc979561449f90f0a72045f9610721763c8b70448fe3489593724e20c5f8631662d44a8a71420e4c796b2461c42ad352862dc8990f39c41c93891a2a5845a93e112498408b746c3ec30d172ee4dc4d4a894e26a978ab2721565f8558a11363488b96e156939c622a4fc739274cd1d0aca861c6778b735257c8392727a2d65d8a9a665444b4959516242aaa387f16e57c5686512a49cc493d28a5453122a1071a4ab07910f4756906912a2054102ea921ce4a9451565e42923e17eb8854d590795549394325a4f44c51d23e2b4a28952828b83c88323e2cc7d8ab2fa49c9b8ad22e4744aa260498d22389f1c43ec45cad95521e5141fcb533a5b559087913564cc9692924f4a593313d4558b0e20ab51cef17127e4cc9daf20972048aa861563a8eb23a28609b3ecab41c1fcaf13f1de50c5787138c17471a3e1569391208f912878af8b73ed1b2c417645c6192e3ac5183f9ce4743ad351262aca592713e5444dc538710ea1f47d95b24e41c3b8ad14654c758a10a739c5989313e8784f9274cc30cb4a3e0c329c7d9331ce8d843c3592720e1f4658ad224558a114624c2ec9f0f24f48fa260a141d3904b8fe2844f93f23e16c878631465849c8930f21c4a18509368a80fa448c343ce307392f14e4748b89321e2c44f9071061dc3a849a8647c8915a1c4af06922a0a45783913628c4f89314e2d4a893d2dcbd)
(br 56
(k 8 32 0x19e8e8458bd9864cc2ecfb0fb2dc1557d1172fc308b50921f6a084d8f2514618ef2a2664c196b0d621c2ecb526e39c4789f0461de9591544c44c4544551750c5791f1572d42797e49c44ca199e0c25b88b8bb0ba48c4f92f24e454fb2369480d24f4a896d5bca98290922342e97d1c6b499d2aa6689e8c4912554308ad28a1245a8cf43c27c5548a9121543b9270c215a248af1461e45f97a08a96e5bc9593331e56ca58bf276b49130f209faa6b495b24e57c9b94b5aca39812a22f4248b4afa2048d94549425c4e9370c24cc5a8bf31a4b4249993025f4a28813b22b4a88792aa6c466a0e58841d1d0ea9c89e8cd102275350cd15e2d459)
(br 88
(k 9 37 0xa1844aea61cbd0bb24e2bc5194133c1e43541c524612e219e8e8b317e19e2ad3305d2d416b41c8b266524108a725e4ecb891d30225c5ab6225e39cfb25207a2ecc32622ea8f80ef23a2e9121e4289315d4a08448ea24e6d8b312a1944c4cf0d24a447cbb0892bc4c49d1752fc50861454262619412462bc8399a04556928a9480a4bb2f230d5912f5c48f91d2622e83297e284c4b3a09502ed4330a5ed5922a57c9693d224528750ef1e45d11a112948ac8bb6244a43524e1865d51d2822fc50a2e2be5d51b061897224af9272920e43084f99a274124b316a0ba3c8351592764f45a97128c1e51d15933c5fa1e8788907f4bc958ab3124dc4e8a115e52c57cbb2660d696871a620ba1c8275474548f8af9f61595151316f4f48d833c5523e6a4c48cd17646d712d216a22c3c9330752bc39cbb29646d530508970ee8789f1f621c5f85309b41c9b91f2564bc5a53f15f2869994b2363482bc5389726e41c678bb266ac8bf2d646c9e9693bc194a1a760f236c618cd13e10251422a13c328e71762f5592246d93d1745fa2e22a5254104390f5147d96925e2fc8b90722a2849894123410723e449172eca58a710222677847a2a1841024d99a2844e82751529643c5e88911a13c538f21761d44089d0bd22c278d2107525411240ac92ea386789e15e6684927e1dea58a39152ec892622844eaa20a397a65471a9243ca88cd22645d2703ec5ea0eac97112f43c5d91f2826149691b2264eca34940474944a90f23a624cead2084508148922d449433d7913e2d433d0f2aa2948e9750972fc03a3499a19e5082106aac96e19a0b6a267791227c538a196d33c5b89497e2265e88aa8241c14e678c308a2f4669a111619ebe8e352420e55929129224a2894a260643491f1f638c8bb822524e830af216e8d83ca1e179224a11154c4ad)
(k 7 22 0x4e5352b222c898cd26629c14e475072b26250707929c9d9232a647c752e23ecbb09d2cc568b50cd204474539c61a65288f10f23a36d1b0bb08f08f2ec8d8eb0fa43ca585a96e928a315a12ea8856a4e584308352725e826a5d89323e29cbd16a0e43087911a4742f4b713a8b829cbd0a611e4b8fb22e11e5d9790bd38c1f69c96e2bc5688513a33515)))))
(br 96
(br 160
(k 9 27 0xb14c44c53d10356cb28b4a8e22e7d9790754b4166558b7264a885da72584244568994d440d1f05891f41d450bca661564c9272a24084889f15a28c5a89b16e2ac619791665549c8990d63ecb913f24e264e313f12728a3ac5a8ad0b92cd1f19612d2dd2b15623e4989e8ab45c3184d09914b5a4e70a338c47c7f1761325882c5171172dd590990ab4f45197a20e27d4909393238c5c84fa061629994b0fe23e9fa3a1572dc979970c6134739612c638ca28bb17a2aca58b12661568b9de8589389b0bc8b248c5b93313649c9896110325e359562fc2dc5190b0a621c7d89b1261326691720e1264b89115a2fcb90ab13f47493a9213b2dc619432aa2b49f89b10a49c5988197ea984c8ef1364c428cb90aa1c42ac8515a254af4cc4b87d25e2fc4389f12226ca48950bf28c568af2c20fa1322c9490ef2bc2695315a1b8b30c65549f8651fc2fc5e47d9569c82924bcab0d23e93913e264858930e22b4b097a25e4b48b93123a26c9187f0b70fe93897ab225e9f85b8871f625c9512f23e9c88f92f2a22e44989724e5784a8c3286998ad04c9460ba5792209549d490a32fce30bd10a5d81563ab122bc5b9512fa0e42bd5917e2b44a8712c515)
(k 9 33 0x3bc51ca9857a5e9a9771471a491814e819534d49f13539c584b701f4e74541c4af1362dc5c94312a3349e96159429cbf0578e71525ac4ca269380e747d9f2a24ac5f99917a5849994b2a644c4cd234d50705498653c52d3317661c2b9de24c918870a139c9d899a8e5445849b12b2dc55d3f2862e5152ba2fc4544c93341d5916a20ea28fb26e25e2364bd5f29e26a8188da4e24e48d0709950c4553f0c316e5ad3705d17646c9ba260a1aca5c915342544c297147c2dc47d151332fc899c68e88a91f0a926a9797711f22a2549189b51c47d2717e39c1d453a362dca293713307547ca995d16a5d49e844a8a8384d9f6328939472da5c49b8a909a4f4af89b2ca29e5b9332a240c77a9a0e344c5a8a720651c44d1b22a0ea1689aac220639c38d35256554a3ab20ea214450e34dc1d4512e20ab28ca394326a49cbc93726426d3d071a3a8f83aa9a9689b858a3e1f4514a70ea5948d88da662f29a92f1475242aa77935286ac95109aa36594a6a7a286624a89594742f63c8a315a284498b30549624745e8c311d52ca71961ac9785495e12e24cbf1d121445ccd0b149ce30498ea5e4939510922dc29ca5986b083c825d2f1764fcb093b11f15e719271594cc8b87921e0f2538912f40b5490922ca5249d92f46c27c408e316e39ca89390b746c45c71b12146b587195e22e5c45888130c46d4923e1422f4518e716227caf8b715287a3a23614625559194bca2a21e25e15250d1738c204b71ce09f45c999561c69b88ba8a13721e8e85f27e19a57d1725e8d95112f22a24c8da9209b38caf0b149c13e2bca92a249c49c7923a8f87191b13d45d4d093a1ebc88d8e348c46d393ec1622acbf26a22ca384f9d62ec2f53711525ca892708147c0fa5fa3626647458a1e22a46c9a9de1561625396626a5ec9b95115645cc313316257a069890b))
(br 92
(k 9 33 0x176c485e819c81aa2528a25e42d443942176285590a146d1d0a53ec474693020e230d41083a7a5049928e23a224838a728253533029c34cfb24c309130844188b1125441765286d15e22c4bc8931252c2ed1314414299ab21f63488988b26434d414d417e89889a6a7183a885042869946539570da48c8988724a3ac7188f96e14e5788e9f627ca11411842f4db31210e2885e9123225487d976282618a08991a45fa2a22e13e3ac9795e4fc455252c44282592e2ac1c4811ce4dc8f88a93328a7791b1514d41028b96e2a4518a70d25f84096a11b2d4a51162647d90b025c6d17e2d45593d28a44c8da2e4ac44d1f0b628c4fd3713f4bc2265faa216e44cef0a34cc4aceb09f1453bc8b13f2822c49d94b11e4542d95113f13e214b70bb3bc538eb0b4a2e9b93323610258477a5e23e4cca30974ad0b30c4549e8479de50c7d94508b0b0a969396e27ec08979332fc36cb495916e6049f8a32bc918778a1a5e49c8e93d2564dc7d8b728aa089ea3e17e349a69482bc612d215a8b8bf4545d8b49461ce7589fa4a162ac93d26a53449c8b23e10227d452722144944951524ea88418871021e45f92512722c9d93758429e8a98123e5145f88b24a39d1b1531a64acb08459de2365191326e26c4dc9f11f49452c93a2e1022c9430d31369f8eb25e13e5d8e315616e3bcb342c53c36cd31564aca69251622ec519371ce4e4a891b10a99a5226a388a89413ec509072066684cc7188922a2a44288f15e308cd0308a71122144b89f15606134c518a7156778692b28a8c326a5145495115942c9ba5239c1628a90726a2b45497e115184bd52487891)
(br 148
(br 88
(br 152
(k 7 29 0x22e26cc497e136928cf15629c6194f0921de51861a56256568fb12519a39c56a6617e8d8739d619e9382487123a49c5688f29e24c7d8a710628c6796e1a7494af0778493342dcaf2a411a4d89311e22e6d8b31f65d86d8cf32a2fc9f0569861865d8d28a93d29a47ca2923)
(k 9 28 0x8b85588b0cd1acaaa4e664928a30451b614c9b8779161de679762aaa885796a12736ceb09d9760ca929a92a23acbf0b50bf19e50c35889194a8a960bb194b30a5157204599861363bd2b04b02282291e4acef3341e4a72764bc568618618af12c2e8bb18c2ed3f0af48d8b08a30ca794b1564ac738931d620c538af45c1246689f27e53c4e8352b250428d2520426c579b615e22e6d9520af23c525430292744097e09d09711750c9b1264ec9797e3ac505512264ac2fcaf146264710bb19a55c958928bb5044c8a72cc22650c778b3334a88a749c4bc5252722653c5452514324a9f844d252ec57893841a869999e8a8518bf22626622c4c8ab14e294919de2d461a3613f26e6185da2e46cfb0bf19e4fc7056511b55428c9f9ce1b68b88d852256a887d87116ad48599d619a9387da5a5342a51d27a0ef45c7d97623613cbf9731c650c958a71162cca88ef27e55c9d8bf30ca29372dc12728e3298344c13e53d1309933ce730a11646cef065664a48db1132d428d3b16e2263bcbb14b48c2785a97e4948e8ad14e5049993f5e43062fca69c12a4515431276c446cef0b55442ed9919e17e2ec679812a2c78928fb1de60d7111b30c1c51d30a1132ec75a2e13ca092b14e1865b93f47c20c1fc4196e62c2dd1b0ba53c978e709288b2365b8b55e42dc4108349c20c9f12618616e4c98b2b4758479760cd2ec8904b1025e4bb8a916a24c7594f2964bc938e74cc1de618b510623ca30c323e4dca78a92964bc938ef38c2dcfb0c313e558458c323a3ec5589f1ce25c5d96652425c5294e08f09b1745a92e11a2647f08f22c22d1f12527c23e4b92738c0a49d12d07f49c4794a11f20c4d89722a4fc5d98b15a0c44e96e0528ce27416c9720c4d90222a5185b9271271746688a9464fc22cbb2cc1fc6686724e28d3333d0b))
(k 8 31 0x77823c4f92b34c22a939371021f4cd2dc49cfb16136c30277a4a1a69187da262941151c46688d16eb088914e604918e72bc21665a3a1de34c73a360ad3351f08919a5584dcac8a32dc739130d329cb507796e08f36c3eca52262e245849156604a285793622634824ab24cc44ceb011334cb23e1651705b99a2bcb308996136cbb09d1b61fc5591f082296348d30d346c5d8a713b39c204d69652dc57840a3a136998b508722e4dc758a30c619c4b89d16a5289287f6042c9492fc32c2342096e36cac9792924cc7d9691969282d10a1a42fcd30cd67419ac48db5545856503e94e8e8668a71ce36cb304b0d4498658e222e5685f9368a85b95e0694546d97622e5293724647d31))
(k 9 26 0xac925075156b4a2a4fc918932ec4b840a6e2d28789b88a19e40c8b0c312552ce31695e4938a3824a1e48c9392517a0944551d5242f4494bf24e574b28ad2ea534bc9220a1a0651ca094b24e5346916548d4512522a5341c6a6a1e4745e8c204dc971c6b48bd116349270c2244bc9f609d91d17ab48afa1e40ca69231ce348ef0b89de2dcbf46c2343088795e6698111d2a65149b86524aa8852545020d5927a61861a9a186538931d639c4f89196624a518719451225fa1e26e5d887a3e17943c38d4947449c30d433ec15926d030ef4755316921eaf87789d15945c73999292674af92723a1c45ea2a22e2fc408a525e664a69032f22b6454ef11730c918bca1e8d8f21d613e8f8bb1de19a7196523639c31271a1e4745147191b1de204116a692543c4b8e711736c55822a2a5e8718db0ee19c518fb0d222c8e8e712423e45cdb1de4e828d2529c5289503b99a5985991b26e36cca9590d2534718a512a29c8e96e2e21c68b93310f47c43d2313729c47d750a62b2a98ab10f46c47d1d0a9a4a50c8f92f08253c468469224745793b316236ba90f454454b72fca9))))))))
(br 115
(br 148
(br 128
(br 151
(k 7 26 0x32c8f52cc307132c438d717e6a45386d95259cc996f10a1622a48d14526655a2e4e48f86596609347ceb11f51c25cb70eb1969385e92728a4cc9c8690bd534514ad0ea344468b32762dc8f8eb4240c336c25cb747ca30549b6212388ad15621c468af8ba694a38d49262aa429891474e42a62e89715e2cd2714612696a260b72a519)
(br 161
(k 9 30 0xc31d61943e89f24e49c9e94725647ccea72634a697a0d6518b31064c8690c98af22626ca31662d4b104c96a3c8478db25c4e4d70d708d2bca909b1462349e95907625c4f8932ce5d81ad671064d41d8a38926883acb51524d46d8bb17a2c4571132ce57c9b94f1323dc308a91ae2ec8b8692324ac858e18bb4cc1c5450d15045155b04949d7d06d9623444e4a78ad2642f85193e1ae344a94ec23c2b4c32741326890a23e2645e8851d44e417a6d93d424a29210b33446189fa3e2827b84c90a2129384d87d2ecb713315a232a38792b227425c4f9210f2258a30bd2ec498b30ad30c0664c94710a484bd96e0fa6783f86b09227449d7d15a624264710fa484a384b16e5a85d8bd4d449c75a5a16a26c318b727e1946d8b31061f45d88513e1321f4348712f45d0b73440be30c991d64d4ce94d0ce20c5d88913e2b42649d1442f448ca90be2cc618cf1a22dc345212342f47532c2f43a8ad1864f46d8931662bc5b8a316a1e4c7)
(k 9 28 0x48c5bc6d86b4cc1ad4b14b3dc2968493622675856a7e0ad32d450a095ac48758f728c15265a6a27e15a8496e15a2cc5b94118e33c850cb132514d106b93232d2d0d1089a9e0fc538a78cb264a90a9226c38092bc9525686591217a6184ca824dc2e654a6615a4d82b53516e4f491a4e18507e5494519644c9e95915a26c4f5272aa16e68a1208f47c5b8d12b24f49988f932afa7219625c568bb0a230c2e8cf18e132248f224e2f4bc94f28a2f2a395925647c47d5f16e344b51130994e49388d1d417aaa94526a9091913a17a0fca59528585f95a214958f702fca932d170569525149ea7233c6185690e21636d950524b454d470a397a2bc5f8ad13a5f4638c344c2f5192b21441528588489e96e216a7828d3944c9997a1964e879113564124919a22467b92705ea26a388998624642ccf1231b68b85192d4649904c9a23a84f88f0be5e4aa8b313933c688939ae17a3e8690ad25c3a88d10a1e45f8c71762e92110b1d648c4e88b13633a59d391065542f4d70cb33c32ca709d13e5d889952214274a30ea1526891208b8d717419693a462a45b90b264265470bd27c908d12d55708f89b3122d49d9762a48592d12e4842bc8f10b3aca589190b23e52ca32662422652709744cb1)))
(br 132
(br 104
(k 8 28 0x17215c519132866948d9593265aabe31c24a5a92e16a9984fa4e20c0e25a8890ba3682964988914e5a85aa4a108612044949d0a345459539139334ce8a904d91b11e1444491312e30c4989d334cc84089c96e5385b93e11e338a90bf2ac495450a31c4494b32342d416f2d49889b0ea409a9322544b4a4a0f42e89309e8af8ba26c8104a0f5890fa1849391533a3349c8a90928ea4e86a2961365187f18e16e4b838a4e1d49986122a1044199d19a4e45499609e86199ac492333a4c48113d494b495128e11429c5d0a72dc204892864e44906399a30c558650ce2cce299919e2bc6587116a2e54d)
(k 9 35 0x2ae5f9522ec8a97d0d711220443a360841a96505f95213c2a45686b3122fc539022ec8a9964bc105453225a43085a85f95a98898b4215a2fc8d2b20a94f4c29152d2564ceb022fa5c4b4a4a1241a53906953418551151174564d294325e5f4c691b16e514d496901a5941a8210921562e93d0626441762b4891841a54d2726244f97a1511552a4813342f47505452506a409552d2514a69390821d48d991176274b90b70812b43a8bb50430aa18645451162bcaa88707213c1966d88110e0e29787555c1d4250ad47c16e1947124c5385aa720e267ae20e22bd150b75a450c592b216e9e8bd19a53430c296359961951564e8b335224c8f94d1366d89b95e2b45348714b454534cf0a1a969c83f9432720b22d50b2f424c49c77aae1869eb220830fa50c578cf3025a49993915a2099a14b2dca192717a454678ef4bd410b2ae249c6693d2aa534890334db16a3ad4114e2f4579392e436c54d3d15a204c891514d4bc4bd45226564b888968410b2d5590ba334d082527e1045785bad26449c86127a53499a4a1523ac1ae32c1c4b536c9784f13621c30d135c4538b91562f42e8cd3428d9321722f43e88913a0ea5d84c9260e28a89899a0a4104ab17144c5044b0b91121c8388b91145684491a16e549590a084bc5cacaa59325641499d0cd2244f5a13265e4165334895c42e55511b044a7647d431654bc57d3d1de44c972660c3225150712a411266aa228224846d55152494ad0a74c48102088918e2ec538bf3341c4b5174a30624812b22344494d6044c8710812b4790811551963bc938cf0721444f86911a2ec248ab15e29cac9c52245e92f19a62521))
(br 104
(br 133
(k 8 21 0x2665585d14e24c234b31961d4a685599a1664c8205512e423c519512acbc9551f62645a9990c22cd331263acb10b54fc16627cf716222c4c8a33322acb70b90ab96e224538ab196518b527e146a58eb18e18426443a3a9682342acb14ccc489910a22c4992d27e0fe5bad210248c2047b96e3ac6389345419a52cb70aa31c2dd991b12044e8610b94d5270b719a3bc4387d26a548454b119a2a43894d10a2640fa5182399a2d43bc9b1962869f96e31c29c3dcb72e42b6a58a924e32c669560a33bcb194948d1b)
(k 9 33 0xb484c9ee3ec7585889e96e2a45c89d09322a358cd03f9452ae5b9ee2925a88a88d31c2a4bf14b3bc2c53546c46c7594928e9285889f842a363ed150c22e44695926a6182d28da2a4d47b97b1de494aca660ef46c5a8eb1962349a94529a91857cf70b72c54311b2fa1f64c84da4a1ee6589791b26232d151333bc455690f70fb4bc8a8ef3622d49300c9431deccab20b124aac9230c42745c8929625342e8ef11a3089192f49c2c45588d2a49aa2e24e3ed5108a91b28e4787d96e2d49a8cb48449c959331d62bc978758ba24c639661412964ec978eb1532625c49da361d6a88fb4541884e8fb5a41f4a909932c46d2127a1f6b288d29a50cac93528c0ca2dc26515262504acb32152d888a862126a68510ea234309211722d4a8925474514548c727e0a357c5493b0a30a348cab8c727629c7b96e132a3859a4a1864484c8c33bc3dc5c54753d1509950ca89270992e49093511a5645aa7204c96e28cc785bb1651c2988f10e27c599f622c9d92528648c8ea3e23615e7792b4e49294b2c655c7b8eb14326c4f8cf1062344b95f2362ac5886189b11a4bca2892956a3855a4e0c348cb30a18c310e27c938ab23620c46a721c93254446c810559322c4a916a132024cc359c4593220c638bf166cc8cd14d2c44d846c811eeab8a90990e24684993926e4ec5989b454664ab91f0fa45450c578cd24a618b317e2d44e88d15248458a46518558cf27a564188410721642886127221c3691d0ea1c43e8b31431620d66695f0ca3ac4688710610a1acb30cd24c4f859ab21de559272642c54716a16240858a3631c28cbf17419a55857c812745a8930b51c49189c85f99a4f84f89916aa1824c8d2865984e8b526c26c27d4347411a3e88910a1c45f9526583352b17e1743888315e2e4e28b14d513))
(br 92
(k 9 39 0x3dc811d64cc578670d21d49e969494518991265e44e91b11b1461449989d30ca7831c812363885e95113a9a861b221861842bccd09b0fe8d93508f15a1c4972c452cbc94f0c724c598ab12e77824d8113e2bc558b31361a45f9912d42d251a4249c548908c30935445686921409709cb111b36cbc94f13228e48cc310a2a4638b50a2a6828ac089910a1628d8bb3dc6444b95a3bc9a9691524851712129c36217e33492aa21e430c9744c515a11de52c2c527236484538309322a52f0498ac8c7166264f744cd899123629c8fa322a23dca38db1664645d8a729a47c92a3a28647c418bf26624a758bb5045b826451a4a46c46c568992ac9388d90a1562884f8f21324e87111e25c08f13e28c8da4ac089329a5a44e869322638a912505e887604d299129a4d49987113a24cc71844ccb30830eb0fe25c4f902286568b312623c15a3098e132a689d06118e5448e90a05e8a69286217a3881d4995a410292a362a4b70bd0ea2644788110a2a4a71812d412e12e92962214bb42c24a428499469c8a18205170a31232c51b604604db13342c45ca1a822b2d0842c2054b09a90230851112c087513a1a4c70b10ad25d91117146296898b5216a685058121410a4d4a2a36908a185896e2f489a5e16293842d414742b4a90aaa369c828cab15e2cc538930fe36c5a89d2722145baa222e2468d8b12ecfb)
(br 156
(k 4 5 0x499b68a91f17e44c3dcbd)
(br 88
(br 137
(k 8 25 0x49447a4a0f4938a90c2764418792f4d486d8a307f11a1d499156448334b492b2ae5585e946274ad0358ab2242916f5e4224b506b5542a4a588b22e49c7589f15a3891f0ce10623cac9350f224c4bc8910219c4f92715aa1826c8f0ce36c4999724e4d43595528647c77a365144d92e4b49086da6616c558af10e0fe4986b05a91e52c438931c41366d9061324688b0af3bc5355109d1b609c4595a14b204459531364548f8af25a494ac89929a51852cef15a91856a6a6184589722a15a148830c249c2092f1264cc4e9431b65e45496612528c918af1ee11e8a94708f14658c9b1152b4938518831125e4569564ac494b30f715a9a99e15a2bc5a84105208b09b1844688715e47a4a2a4bf)
(k 9 28 0x7585692e4b45d8a91164cc558a726a4bd7b0fb57c265430cd104988619262362ac4f8a72d43acd70cd2b430d3513512e5da2e3bca887d88b95a48d270bb09930d1f0ab0ad30c5d92714c908618bb1d61024b85e93e1ee6d89f95e48418657a5e55c7105d84795e2ac539330bd20d170fb18ca887da423bc4685d8e214e5a85d8b535c5d0ce24650c9a8d728c186479270d629c1fca31762a4458832dc2bcbf1661d616e2665189713f3ec98a4a3dc2644495e1de3887792b0e24ec6b8db16e26e7ba5e16e4f83acc32cc1d43bc970ef2a2518578e22b4bd0db16e938928b72fc22428cbd2a44ac9985b95a48c9397611e2b6af8959d62fc8b9331531fc7793f13349445d2746c09b4fc8da4a2367793b26624c264a926e54493a928a89984bcef24649c9da2a6783299a19ca293f50c8a9271d621c498d715214626cbb12e2825b86da2e16e2ec5493a16e35c8115615247828d3312e146a08eb15245cbd0bd11e274408eb25a5e4518cf19a4585d89997a7d83f94e11229cb509912e2ec26cdb16a334bf9430bb1329989d820d590ce48c472b625ca589b1662ec3c8b51b61025e8fb23e50ca30ad12e23cd703f8aa2b53506b8d25b8668a30b315a21c4799e17aa78b3a2e4ec50d372662ae59d2b14e22a7d84c96e7ba4a1232ec5386696e24c4b86b93a0ef2b5330ca2d41de668669762c66d9460d72f49991e26635cab46d0b))
(k 9 34 0x5045052f1b61d666a2a4cc899433225248e843a8a28cc69590624b45e8b395f18656ca19532b22148e93727e524b288994627e578454a315e16e4e8ab1d62cc618d7145334a4aae16555c8eac64b58104ec6d92b2c6be94330a4cd4128ad884ead213a2f2515652de49c42933362334969491255a51b03897a2162f8ab0712d442832d172fc2f22f95a17a4381c4cab224fca187935c1832b57922e6685f89908a97e2ac4e8a71f642c811262bc17c858370ad26c2d5170bf136898410991f41fc850711ee8e846cb717e2148b91908a4742b9790c224c1c4b5156348bc91a1328a9962cc10b5e4ad3343ec6b8bf2ec53c308bb22a4645384087f04a104ad2f4a4ae21242b44083e8ad32c918930ad3344f8539952dc2acb508d96326648c6d8a33266bc9d996214fb15905b9967da8611608a5697a266465474c4a90591523ec4f88715e5e99d07a0943e8ab186154208c71763341c86b46690256ae25a43c8568a21842488d0d21d42e92510a4484988d534a8921)))))))
(br 142
(br 92
(k 8 24 0x1391391ee9c96912e53454982625131215442889c91756446d250ab17e164928c10ea242348a39f68385d8fb1663bc284c747c4885f91728e1444b8911024cc7b883982a089c88fa0e5b8a889987522e4093d12e2d50b12123e3ecbd08b90a1825d94117a2944cca71174bc4b8a90c22dc50d2d1514fc9393932247d191071f620e909411222a5490a0a166449791b0b34f458d391421468389ca26184bc932266464a4917133232608bb16e504c3053a162de9989994d29230d9315249ca597924646c508c723e8782664981acb742ca313931c308af15225c9f927048a168784ca3645c3ec54a0e2961dc4189b152564838a352441c9991b256294578970c22a48b94e484d1)
(br 104
(k 8 33 0x5444599927a9c95626c5998b2fa1c430897152304b589c865a6e304a894145477877819e518c12ac548931322ccc589744d2f0ab316938be84c94913e13c4b927272559f62f26344897b16662c4e533534a192509ba724ec958a92dc1de1c4468832f655c608a944ca494116e22a659432461567d851ac622c4dceb27e8389594e22a5051f0b714a52ca38a715726652c938779163acab0f218454a1618241c9292d31a594b59350f2564564892628b89694b12232c6192f0fe1849f97912e156938618b7454538bf23e1e49890243c0d65393117942c22c511152fc469330ef28626c53a7211a5484c94227a5a8454992dc4cca513d2624cd211028d8319212ca19c778eb2e24fc9787f0a22043a9471394cca09172561844b9270a543c988fb10b12b305491394948d8a599611b224a797506089113e2058955cb28bf1662849692f262504b8860a728a849d3947c216c48bf16a204791152dcc7)
(k 9 34 0xaf2921432dc8a9323dc454a111222c5a96d2662fca1a3621c705131134d43dd2713e9c8d09271e45258b0bb56425e1428aa3645c8793513e56531069132be8a092716e1a4da9590725948a88314e284449891248c85b8565372645388312625cc490254427a8584e47f10e2cc508bf29e52c9d92f2561425ba2a10a21c4198529222c5f9072668d825e5b9f629d3113117e5a49691b2968b88d91514e2fc59ada14e52485a6a216a883f9511162bc2789329e27c9b9122da24d1311b1761d43e8812ca4bc5f8a111245527042a66504a48959335446592f34a1ee9c92d26225c93a325588982ad151fc1a47d96e292878899332ca8c88fa8649c2248993d07f4550b31cc111a1412aca50ab0a34544f51b1021266388da2e1469985189310a50c8da2620e45426e3dc690b22d28d8492dc538b512a1e446c8913d5b41fc8111531c4f5171074d44f49aa261764e48a96b25e9985d90750c45d2730441c1fc91a2a684a1a9210706d1123f98249c4d88d17a5e4a489514a2dd5100fa9a9822dd1b43c31c9b99e9084e44e42d0a7204b88691262144a98222ada82669b98b12a60849a3650cc696925a5648794d664132654409822885389217a10627d150a72142b89b0a2254468a51260e4a69a121e988b505ea620b44a8852842057905e899292149594f44648a9892d6084389432ca41ca690f1426844c9792e24e48db625f4c08611225485e8b526222465)))
(br 94
(br 128
(br 99
(k 8 27 0x9126a4c45254d05a0f4ba86508a1b43a8b50fa0a622c11314cad196848750ce3121484514b30c1224f8a51563e8b5174045812a09314241a489104424049552624d45f5890d41092b452a824c49a83936a2246114d5c42245116711e294618b514d2d2569310fa3884654128c0fa20c309222d4578b39562c827c4d8baac830c458b5665390ab15e42c5a92f1242b49c8a326a42ca108b32a1149787d08b30c22c970c357450893a161420a84896a0f732d1712b24242ca691f22e2586191e6085084d8834ac4650b0e2534528cb15a504b7)
(br 155
(k 8 31 0xa1936464548752a21fc998630ea1acaf21229c5a8c312328c3f88aa822f6a6861a3e146a586da2e478a1ab64ec4e52b27e49c49c549433ac44c3f8db1d656c9593b266838464a342c46441c1a5390a94648f21649c8b1072ec1164646522e174a38329864542ed512be49c11e9e97142cb29820ca4649090922a49c388610ea2ec5096e0af4bc6d8ad12f3acae9331335348b89b11341c41cb70b742c6b931119504939561ee4848f9172321846194316e176ce890aa24fca09274d41fc1fd5315e234258cf17e1c45294313224e2fc9b11e20e6d8bb11f2425b88b89b2866182851314e2fc4d90b28c57)
(k 9 31 0x89859a5e48443d3114e2a45788b12f45c29852ccb30c4191f02d1ee175390c32b41ac548c34cc4cd0b18241c294a30a921618cb712713112149c22d5d0aa30c4394732c8f85497e2c426d070a34cc7b8af0b12cc264b7216918a3a2a29c6b96b13650c9e97b1194e45995e53c418cb2924845b86728252c5185ba0e47c484f71164c42441fc61a5e53c26c891962844584495a41c5ba4642cdb0a8a262824cc8c946232858aba1e4c442d270b315249d430609667b8a5a5e2dc2a45188d1364c4a895f2864845b90b2266daa62662a68989b089a0e908bb097afa939711270ad41d351211354bd490a7a4e4cd19139242454ba8539334bcf70978cb174108ad1362dc9c8495042849a93d20e5045d8a59868b8979335349882bc9093d44c9393b2965ac33857927166504a593b08619d3911625e7b8bb14d1273dc4e5130fe658938b50fa4eca09492624248a9d60548fa465131163ac6d931186504a31272dc284758898fa23c3189b1334546d85496e122a08d71332ec25ccb41d6f1331672bc29c4d9ee49c4cccb1664c4a7a561514cc32d2115928cb48afa2a2b4a48b7262464938658f70914cc5790703fa664788992e15e958319b612ea582491a2dc4c4609525c444d4d4bc32c8b90717628c5ba82c585351742cab)))
(br 132
(k 9 34 0x544a38a523232c54ae20db1f49794514351d31089654545331711126249284a0244bc5d12f4f449419653aa228c839495642b4448d222a25ea89335f44546b1391d42259105d26243ca18ad604464c093213147cb69270922bc9991b48c605171310caa68534529372fa56410991112548990ea3c851ca92461a4568872b25d81953126e20823c9bab250ccc96923649c9d8610ea22ab2893a7a27a0da154a728644d890b76445d51f13d0ea28e8aa7214629c9908148c4f58108a93224624a2e2b42dcac8890c21a45689911ea681089197645440a6250823d3327a45cc49712761845189b16e28e5d91f246908409251521049c8519321848b8ad0a25349197222a0fe3ec98943276a88464a8a5e49ca584b2765a42ea4a2a2998b9132524a294d2441321d6488812624bc47d331fc1fd3d1961a490828c9920e64c5b96b2724ec24a2a1d54106305124e918b8a26104309911135441683e8922262b8d70a32a6998a589b11a2244b8610975443c98610723d2108b4ec46461a3e12748d31056996a28294519365085a8a323e1e4224c32424c4651471864849993109619cab9410b622c9798e24e54cb30a12eccf01e86d28416aa6842124519750ba044188a911227665861246104284285252046249e9514542a2929452b48c9490cb29a1c8c4844b22524690db16e4948a8cb0ca27a409321225354305b8a6996a88a202594625c9110e26ea58db1152643093f2762dc4948c8a92965b49f96528a409915c40d68f93726648c8c95110e1f45188f9272448b8a59272b426635a2a1723a8bb5050b)
(br 140
(k 8 24 0x674a96048a9310d26c41494308a216b884548129c6195a5f4c4804aa292727628c5b8a71124bd65264ac8491451742647b8658c327628c59a2a124cc8bb5041c4750ad5441d411ea095d0ca13c248b92641e839322134a29330f7544938bb49416505a4c9912da504548e2574a287926a4c5390f715944d2114321e2ecd087b8bb0ea45c4f08593523e4c49d92328d671452a42ec2464ccf742cca9ad262c685450f48443c21d0b22442cb38a49512ba514f749428c55a5e15693865ab20cb2360e4a19ee28cc696d28a31a269510f7114418b313222c61a264e418c16e9b93b28c9095925e18e4ac9b8ab30c4dc2ac47a8e4ec4190b44c9c8478b748c51c9888110644c92a360492ac919660a251ca09370e248cbb454c1)
(br 76
(k 5 24 0x3bc8392728250c3289d94e609b522e3ec8784dcc13dcc69650872a44890b28a10442cb10e220467861)
(k 9 39 0x879452662bc8f14647c8d93524e09a9465899d2b2514328ab10226c142ac8c323648c8f1595c49382ed252dc108cb06a90846cb128a4f42687508d0a4c8927124308638ac93528d390519628984d4539592461849392f093962998b70713dc8d91f272908aca2e2b4c494d2ca5c822e5c81625ca0e49c308c7116389892b232c5b88394a908cf2ca4545d87d0824c541089a6a4e45a88b1f633c5d94d15a32ca093122aa889292212123641c8f10728c93861133534568912b65c4b29510794f45d93519e45441d410fa32c9ca9214207d4d4478ef10f564a69651023ec26a589494c4898aca2a3c89c91549c5b850aa250414c8a95910246c508b70fa14225cbb16a22a2853911621e4551f0b721e7b85b8bb3ec26214277ab28b83bd3944c5248aa4e1175a43e8412623dc598c32265249ca6a34823c5ad155241f4f729a5944555917611e4593516e1b4148b50e22b4508588f247c409511241de23c40877a620b15a4a4a6a2727b8f22dca88fb29cc108a86926a6643288313e4ac4b9a127a4dc0c82916a2454942c0a32624e4879131f4568d0a4a07f28c4784129644c3c8f724e15c3a86b2168a93d3040da56aa26045644549aa7242ca10f720445498922294468cf0c22c82e94714325e9291e664d494931a4f4b496d22e29426c5d2aa1429b84bca122e17430aea31c1091b04d8af26e5a46388b4947d8b508e54c5d86122e2943eafa0e425c44cab1074548f84707f3ac998fb10622c1fcbb0bb22a8b96d07a52cc118927a32c8b8e21592c48d11722a2c49b87d266555272720e2234939394ed21065a421824791b24e919650408ac9564e418cbb0ab45c43d6926e226a89823bc468710c131c7d9494d411e3dc8f91b26a909721823384d4c12ca41cad29a42c489121592c41e458a2a2469c8918b11fc2ed1f0fb51ca297d26a1961622dd1b2b24550f0b15348391307d2247b86117242ca9)))))
(br 88
(br 128
(k 9 25 0x2a41660ee6893241c9d06c5071c5350ba26a6089a941534b282646509930434ab20692dc8b9331a2525690b7077344a30ac8a729a26c41d3d0e228cba9211ae329152622b2ca9692ca3c88904f1522443a8bb0d21e445d692921c44c9150a757c48c8393636c47c4c9592dc4d5270a30c113c6891524e14650ca088d16e5d89b1b622a618cca3e25e28cd70c1146388ca20e30ca192125e32aa495924e2649d4dc264619432b448c9198657c5989b1b633c688b750c4b93315a5148f9170ac9235bc4854b15218652d17226978a195926e21e242758b71325ad2f2662a45695d5f435c524c142c28642c3f9824f4548af26e36c42c299ae3dc4b4cf10b25c5a5450c345c28cd15344c52708d1522dc8f95d2622a696897a662b44c5652d252443c6b12f4dc4dd1724e26d150c310b16a2668f9172da332bc87129a5646793228ca4a820458a7266858eb52c8982797e2644b9150992dc548db41c8f0a097f28e42cbc95d12e1ac7b9212623f8a3085912485352d61124689b24e1462ed490d1182548b484a9763128b86892e5248a88d10b2644d8a395283852d0736cab)
(br 104
(k 8 30 0x9194b454524f71724dc9d89715e5149f92723e15e878919864cd250f22a424e8a8791725352f2ca13304f0b35bc6689b42c9d969032102a0a4a0f44b8a956443c4b8a92ca24c8fa5624621e48c7b9725b88794526e4ac8f8b72e2534919414c4146455413ec3ac4c88925a8b8a683522a29a4c9231022945b9ad1491245c97d17e1c43ca3615543c8da4226642c4e8811565149b92d24e47c7b99d2622a4b692b0b925a49c9d8ab2423ad511211723885ca8214697851a9a1725243c8b33ec8ba6a0978cd132448972d21569294619c4e8a69352e4bc87923651454a2613552c13c409721e419e48ca31263ec9594525a53452c675245444499a236ba89687919a2fc711491844b4b707daa24b8564c489e47c28c791755045d49713533452d250c22dd2104f2163349914d2a4504858858922a45448945507)
(k 9 36 0x13d0b725e53ccca2a4cc2a547081266ac89b0d748c1892be8d9f633c8f0f74d4568afaf22b24d5251593bca689fa861764549992526a9381f69792328e5349a9522b51f28a05d16a8d96507ba36a48a693525ea286b9522bc22cb708f2cc304618d75c4304514c31ae408a393356467a1e15d304ba8a5a4a48c7787f1362fc618291d44b8cd12d49c2ad5d27e3dcba81d4fb0a6114ba85d12626c41c494542452f17d2b4c086110721624c6d8cf1864bc95072a489d28a1c48fa820aaa3e10f4d45b953594678b8a2a11ca793728227c4794528e98896a0e24a85896a9a5644ead213d02a51b4f4fb23e33c8a860a5e152304ab10f4d49287da825343ec9693327e4d4a1ab215646c919431893345f8bb19e2b4f70ad5142ca8aa6e98838a0e8b9512262245c816f19e478b528e43ca889d4bca19451ee2fc5dab25e49b814b5e5474951312522ab483350f2d225c998f71763ec4e9374d45640c6b787923c29687aa64cc7b825c892ac11e44a2e4dc2ad6908121e988a19f613715724a47912668bb0691131f6449990ea2549d95305248d1508949cc10cf22a51d490305151a5410b491524a4bc4daa61821b11d45559511a5f48a9121848f17e2ec3c89d117504a28e214145c899720b924a2bca78a72568792723e2ae458b526e3ec1c5410a25b85f8c103a9825ac4d9510522fd491512242ed470691252252b16a07f4bc5d99a0a6334db1790e43345f9721162ec7905095636c5ca261f6918cf09299a4546b93d1165d43c87514114e608b523e2826787128c26e0d6559125143c89d0bb09e5f8669720bb3326c47133a6d83048935c44ccf0c29a8928b913d23e7d88b16a1449196e8383f9551de0f209347c29ca5986448449ae185351252ec4792325e14b2a65548945c23e449f6182998608a73dc5f8389722aa5a8b496e5251b48442c9192512e4fc998cd1ee0ea8a839125514292968ba03ad49170524dc99)))
(br 154
(br 82
(k 8 30 0x512e43085599e5198e46d392e248c4e4fb27a19ea895326e2e44e86250755c2b2c4a1e20e5452b0638c3166d7a3e2dc2e50b14e688790389a240829d070b7344a10308d141c7b96936249d4114d4c4535171311028c88c95a1964882b5071961d49797905d4649381f43f94641c0a4ad4e4468094891c44b825d19244308488a34dc4e4908d25346241106598e2b49e94d0221a4bc9071e435c449422e21686593a2dc0e23e8459962cc5f89c97134445d332a501)
(br 58
(k 9 34 0x19e2bc53a4212e8393713a2cc109423dc8785119a45cd083529a54424881029c812da908cd0425a45d8490a262444c83a725c84b8f209d41c6705ca0ea090b05594d22e25c2c9710d235c4e9422dd01079172488688bf2722ec938cd5249885d03cb124dcb499933a122988639124e4388a316e2ec349961723346b8cf3621744b8bb27232d190cca720f72ac95a4a42c8087d14e624624d13a25f44b880b6a1ca0e35c8791f202cf863ad60845c4d11075e4485270ce272778498e242c890d088591255822042154348224ab5c43f84484b21c1fc5915c0a6344c722e32c5f8bb14e22c618f2116316939252f24ccb490b166a8840483aa25c48d86924441cd0a6e2d2988a899917629c6193325a4949197127246c089a152415e072558a70c72d659c6b93e1a48909119c405372623280e51b1250896243e9568c8539330fa45c688790b429c28c39124464510f720ea08278a38a9a168d92d07a49c6694b17e44c839b118e4cc9e82f28f94645c4f9191564cc938f748446d710f712ea89371513443dd412044048c96e24a13c5389f0a747c668695793442a24891b624166a0a9221e42d190a719a2a28591228444d5d14114e9c85f8ab49c484928a722e524cc9892a25048c97627228cc32e4c1)
(k 9 29 0x242558bb08d9421429b84d18e1424949d0d116c3289728cd08688a20a2a68508c717e49c4b8ce176388610a11a431c6b8d10a25b841c892161843493952414e2cc8d8a3344790b74c453417e558b317619aa288f8d23dc7d8613022842dd714e41095914d4c49b89d2a434438925244284ad0a8a160eb2465e52541ccc8f71f60c317e32d5144c19d170892348d8928421a429c449421723c850a6224a62471125464184ad0b92444c46b8ab11a1f42486113a4f466971312564a903455928c8b90b20e244248bf3321a45b8a915a505b11133aca38b7122b78971962ac25d0b08922c43cc3266146a0820d0b5742428f93341c29c930a712643c85a9604493732aac8b9544d109f2a4224228d1121564cd0daab28b861aca0f252c938a936244cc8971216544ad08b87251d31052c8394e25d210f72ac5b89321622eac85ca8257447c3c99a266688a94f428c5495d1a242cb29172663e98240810752ca70a725c4888921c688971862ac998f7262504a30d22423c825c8927c22413cab45cc113d2fc4f4b730249c2fccd19e1343083c889234808ad2d24e45d)))
(br 160
(br 76
(br 128
(k 8 25 0x1ee5992325645ca189198621c5a861a4650c2752732c7b865a3245496847a3e1968586b93e16e12e978b52cc2d44b8eb0fe48ade2de52ca303f9ee45cab0cb122a6893861a5e9b88f85a91e49c8aa7219645d4508b8b330c5592b1ee26c9395e1d622c8a89110e4cca58f709f28d530ab0d72dd0709d0eb32c4783895e52c8593f24e5683dd1909545c8f93714612432865a161468385595e10e56893127514cf11516e2543f92b15613a618cca165f423d071232bca28618cb45cd1)
(k 9 36 0x391150e461af2664978292960725987d2ac4987ba562f291855a2e25a8f96902dc751ee49cd084b43927a54ca793f2d26648faf21fc4ba1630cb932252442c8f048d271467d8ef1965349594308f22a4f44b4a342c2aceb0ab3dc21c8f972c4832d152d29b83350b51442c41aca1261fc9594d20e47cc894928a23c5a8b916650c4549ba16216758f74cc0d624c3f8cd2b24fc91a163dcd093304e4dc1ae3a8cb1564cc4ba0e5f42e9450743128aa72608410e233c4e83a8174b312612e2cccb1361f65798110b5a438a2a53432d071074e4779431074ac2bc60a2e1333bcc30b319e1d51f14a08f3dc858670fe50cac8930cb1165592b2dc2dcb48c32e45bc9289d24e42ca6957166524b48932863ec5c9594f4a28359272565fc998fb23e45cab8f725e4e4a69432da15e6790710b2e4a2a5a055d2727652c779560fec493f2461026255323e8a891afa274a69430652e4a2af2688610ef1961967589b15a0eb4dc9d9272ac958859b62bc5e44786b30c1d693847a464ac998a31b6514b317530a1827ba7221632c6d8f71864aca292625e8f8669ae1ee2ae5986592f2b4a994515e4e4cf133294494b915724a8b89b99531654cbe93950d190db29a26ca182dd2710e26c4b94322e0fe5a8ab32c42c919070ea20c5591725e6b94b08113a3bc8b0ce4e426c9e8ef0fe51885a3216e50c9b8a347c49ca511f1f636c4e9721724fc4f4cb27249857c8594d27248c8c98b0ab4dcb395b28645c6b8611fc838ef23e4ec528a308f2e53306595a75848d150d736ca691727a22c779071d62d4af06593a48c32d332a65144d8ef23e196859660b94641fc8c8b712e22c8a95329a4fd1f0c62667784cd5f29635caa95722a50c4593d45c4d9861464dc93891a7225c8f93307f08f48c7791f28a978858a33345790733d09))
(k 9 31 0x23d750d22ac1ca321648fa025b4aa832c5693f1861251945c5d94b3025741a56929a3ec9e8a320e08f22e6389792e2bc4588319e2cc47d5109d30c32c390ad13a25cc08cf2023f89b08f3bc25ca59463ec2fd070ad17242d2311f0a341cbb04e9965344a90b0b32b47d8ab0fa1fc4b88b13620c6d8bb27a93a1213d42c7d96916a2bc2e8a32b222c4a87d10a52c8392b0d22ec7b9012dc10a5c9071229686d4b90389071f61645686116e51cb926eb28424a194b2668faa21f69397915e22c9585d10a1f4678f7107404348ab25a9c8cc8d10ea164c095525a6c4a688523e2b45d8f727a2dc249792d256531041d1f28e564a893b1565c92f0ba4e47782ec9ca0e9992716e5a41fcbaa1232c7b91931233d2105950942c56885b42304bc8fb1794b419a998a312e5e4d89895442f28595141c2e52712d2b25d46594530235ca892719a36c30a4a2322484bc8b8752e43ac6192f3042125ca0e8f810692827d250fa758bf1962d4574a3125544c123e3345292d0c27b85e5251a4334b90b925d1f29649c4d8ab0ba214248690c20ea8b8a8ab22dcab8cb24a3dcc487ba3225521041cb924c7b8849252f21dc6da160feac8d718622c42ca51363ec658954f42ca558b715a28cbc9094c407f42c7b86b22e47c27642c7b8ad465230953ec2b89305941cc11d636c6689b0c12fd150f707f0f706b4b4ba87f2e50b0c14cc528951224c4b284922a6885f50910a4e85d5192964c4c889523e4f47b92d22a41c668c725650c928c32425e4ac99e40949))
(br 82
(br 178
(k 9 36 0x8b848c60d1f26618e8582c956688bb02916a1f41a9421e41448904f684284990c09713441108f9a242c3905ba5e5389189966509091931216264d156414d1714bc8b8a723c5d9692729e93f0eb49c272a188d2be25ea989ca4e45d1312f12f54c4d91714e5645b95611e4e5072164ec31cb4a561235bd1f12f10f54c9390b23e4246393f276aa88b891a1e5e4b491f2724fc939a10a25641c8a725631c5687927698a0221e848832664ac7d94724644c8b9073160643085bb52704c89792d23dc859a2284cc8791322a44908f2442e659c619571d657ca595528629c959334e45d90b23e5a4878915444c40b532c5b9232aa28ca994b4244b9c10c22ead4897b32644c09712a2064d12b21e44889920e2a45690208f26254447cc316e4ac5d8ab32a53d0124e41c9f8fb22e42c998491029b86584797e33c254b70f23124884c4a9204224ad1271964dcc58cf12e1e4878912e2204990a31245d822d391ee2ec858492762b45b97131d1912f06394727649caaa5e809792964ccb4880a566049193f08c96ea9848cba9692ae4ac5d9792768092727e4cc40a8617683883a6e244ae884aa22b57d09e92f26648d0914641c9599d1225d4a893a25e4cccc96d25629ce09a127a45c424910993ecc094720e44c4e8f721618e50a3614227a9791720e11923e8493733255c7b8a70512dd392361e44f468951204958838722324c8a8ab22b4b9)
(k 9 28 0x54431d310c489ea721894f581284268348c25443c83893d3446843a9510e41a489016952224638a204d0d26843a8cf4c571133245091a126444c3026193127235c678d123c48c391135b44f53b2164ac3444bd1331c18e5b9432162cc5da3e2440c36248f26e1320712a48f176168894b41968592f11a2dc989561521aeb4a2e808216c49311868493718e5e4b692b33235c424cf0d25a47b8bb0f2644968990cf2162341c8853221e444942248c690b0ea2141c8892666844ad511763dc208790d2644b90672321dc1642123f84f10a44880a320a2248638d24b49882c9661e440823d192e41a4a109ea1245c8c9de9786793622e43ca913909ca0248d091662844bd191a219e4d88091926e4fc7d8eb2968b92d1522e49909c9a22a47b85d2fc12f234a32024ac53854a722028ca762325d90b10912b216688689422a49889d23210a5f8419763ecb73443b8950fe3ec858a71761f4289a131a5e42694d27a0a233d091212243449d0d21e44c885a5a2a44085d8a72164f4b941c54448ca194b17619c3e92b2421e4638449364e5011214dc96884902234988a9080a425e4448ab0994b44093d13a10a858a91374c4d132d59))
(br 144
(k 0 0 0x0)
(br 190
(k 8 38 0x1492f2122689912b249c4a8a919a3dc10951c4cd2327626c6d90755c6694b16a534b5971186574ba98255991464b699908f6c4a594d1ae11e668b71de684b896b16a9794327e232404568b53429b8cf08f22a26c469072962d4669b13024dd650978c316a25cc089b29a50d015541425b8c124650c4d9332f25a49b93f292214a58cd1de9e86109710726e534b2981256808a1aba35c6786119aa28998e249c28e8a8571ae6343a94527a33c5a89d342604309490cf28525122060a8e3dc5b8db196424a298119e8c9551362846693d2041969e949156334489270c259453915102274a91010b7564d12364c810a8cab24243089d2ca5c951)
(k 9 36 0x549331a23347d90b22e1460cd2dc508af15c4048f0f224423cb30b72265586d8cf125090224309762cd091229284c501226494858bb19a658548bb1ae32d1b1452662ec3351f30c28c5b88914256492850b421c48b885196524c708998e2dc618bb19652438879152144ad09116a42c65884ae2524548db1392dc2b4c32f23dcc884d8d72a648c8f8950969561662bc5587f23cc122e08f4e49f8a321e6353d1394dc2549bb0221e2a5491392b426e56a1211a424959421962bc9b99e8085099a2022029b8b731a41c4e4ab1f642c48d4924e1128d85bb324f4c49173442dc5692b1521c4689495a45c833c858b507212432949112849691ee2aca28848615c45c979182928929391962dc5a89e9521046d8fb186594d091722a44c8c8ef2664aca792324a8a9951ee29eb28c599626651d2f0a3a5e4993f0cd514a188ab1a1565953908c94529e41ca1aca4b43298d2f204a45423d7908cba896aa622dd110b6c442d370392e40b28a8f715c4bd910ba97925a43c859072923eca19852aa4dc5d2ca2a66547d94e2d45c9252244553d2e253442c8b96516e689820b72042884129a41c2354960411ea485995641ccf12502d464998a928a8485a851d0914e3bc598b52863dc1c8b7172578c12842244d84b8571fc2f627ea1a469c84292f2725589d14515e46891a9213a186afa2a272454428879d64ac55897a8a4dcb70852462744b9372de524a5a161334546d94727e5745bccb2862baa293705d214c08cf4650156499))))))))))
(br 109
(br 128
(br 88
(br 131
(k 7 20 0x19e9191f21646c9d92d13240c5aca91ae2dc4b45b8792f25648f92126a5d8aca2a2b25f8538bd17e978cc85da921c4b4a8216e28c548bb2365d4650b717e4e82dd6529a6688a93d2ea2828f959302674a693513f2643c89f9521595155710362427a4ad693326551b0bb48517)
(k 9 34 0x14f08f96e7b9132846789b12e2542949488a0a44990329a2343b8678f22440dc7f05d9ee4ac9a91526e0a44b9520bb23c3b85f27624c898571c640c3c94b22c2844a88d22aac88945c558b30f727c2345d8cf2bc22cbd05584b96e6793207e216484b72be52ca38bd1664ac8a91327e206678a61ee9985494e15708f4dc3f96e47c8588a95e5342bd2d22652c999032922243c8a730c1527b90321627c22ccd0ee25c5b8bb13a30c3dca710338c5594611713258cb68bd12251c8a9412fa5bd4327614ca992d2ae29c3ad0b12e52c559331ee40cd708915e11a4c81dc8f2444e83dd491e425c31a520c31e4a30b6b1231248d490af1322744fa52312a68ea10b4a44c94916648445ccf1fc1865786194633c4c89f0f2334710990c30e36248aa866742656d09742c2645594519e9a84793a19ea68b3175335590711493343487913e2cc4a8a32a447c5184ca2e3ac619ae03f9d625cc31c63dc518d714e0fe5496e9784545b98653c9d89b26a2a45388b15a25e718242719852be5b4b395d58ccc8ab2264dcac84922a4cc9194b2d611e8189b15e2445d88b45cbf04b9124cc4984923e2644e89114659435c25cc350c9181a497132af8519ee2ac224348992a41865191727e57ca789913a2a4711491ee568539661ee35c518a72be42ccd0989372922a4948419ae4785314611e998458c348c9d8998be1ae9f91f2ec2345493314e5f81b8515292766b86ba7e25ca3838a6e5e48f92f2ea1172bac495f28a4543597e1325682348b12948c519861462a4a712d0c422cf7045a52194a28990690f45a5791296646b8a314e1468a831072132248ba09920c2a8a10ea2343b92b2be25c25c519864c54d08d0d21c4cd2dd1b))
(br 76
(br 94
(k 8 25 0x11304d87f4e453a522b465897084a165b88f90b35c272329ee27e4a51911306d25e3295d45c16c32a661464e50312f41c8a89104596e11a1247f12f25c2b46d12225e598891864cc3dca306524c2929793908ca728f844a522943f94e1a629d3f46c35c4a529136548fe4bc578d30cb23689854a3e22e44d1512341c48c8a9ee0e21f4568a10b61944baba0644546d04b9ee6789792319e585032961570914fc818d62068394b2369b87b861a3e35ca58d328240c22c8fa0e2268da721171ee578d34cc42c8c8328492a4a709708711a1f43695e0fe538a122410e54926479152464f4af15221cae94729a4ec1fccb0a126c9a92929e0cf23d17115246598918b595e5b8918f729e4ec9b92922e998c30cb09b4544194e1373dc464af25253ca313327211c4588744c40d0b0b322e42c518b71064ec9992326e30c2dd3f46ce3)
(k 9 32 0xaf5ece30bda72558569220ad38d432ae5144790b33c5482952926e2ae9592f2462bc8c88b2724b425cf70d32724649488b1242b5451523ac33d150cf47cb70a528c2ac2b4d341c41ca68ca1233ac448930fe1b49987d12229d1b0b721652c999032c24a48991b2740a74a43aa3648c274612ba46442d350a945c53475a0e5045348d917332524b89192147b9330af52c8185387f25e33c478af2963dc46d1723e42c4887913a40c9994a25cd7057a0615625e2ac5b09f96e4d49593325eab85594d24426a4e91a26a3684e8a096ea2a2e4b4998e31229793f276282918c0ab21a49485d08a4ac45855a061fc3684916e51432a322322a4a29571364245b87f119114ba8a329c126558a314e4fd0710327c0b62441dd3312618c3fa5e21c4689b0d251425d0719e22d130b72b25b4ae9712922829192b2724b44d9192ca8a84e5192265049193b2ae27cb3067ca916e9787710e50c458cfaca18c3885b8fe252c288d14e29a8390346c2aa55c9725e48caf86d1224b4999031468580d4978451062741f92e1241aca70ee21c17d7913622cc58549291c65788d89e2064f84984e8d6838a291529648c8384f1ee11c8199e12e5588a91b19e5995a65846c898970b895e8baae4648184dd1b15e75847cb751415a32caf4cc22c528be04711a5788ba26124328a72ae40c29d352160eb2bcb713338c2dd1b28a9784e91514e38c8d8b791b18411297a723f88b84684725a21c4b89a8ca3529b9391c65791b09742c3b88b1b42942d91f0fe3c89b09712626c4187910e3ac539662360ad2bc8f34c282919132324b43c92929a1169c84f1a64f82751f28c2524651b25a0b24e9331662dc9c8a335cc3))
(br 84
(br 94
(k 8 40 0x11a46d7538a234ce94b2aa4ecc89811ee51c2496113b624958a315a5356520e22e899533322628f852d894d44fd0b08f5f42fc9f88f23e109490694643089a91b2329c82dc8d90715a18c758a332a38c488890ca5341c9351491f55d11a91811b35c8fa462acc48910fa45cbe8a3594b08890c20c2a68652168489e8692124649c8530c24dca48894bc4f41c4650922b43189e8421fc4ec1c5311a47b96127e524194b0a120e28c8c4a7227230a9e1962468d832c7d4bc1c4bf11b3dc758389461c656ae20420425193520e23c568a11124e4a707b8af14e4bc7d126234448478fe28d3302dd6527e44c46d0b1968b80d446c7127e3f82119607d4fc3753c16d4b05f99616138c918891a62ac8f22626c318920b71f410a122d238ca993f15e55c9592f24617e898f74e4584478cb1265383e89b09b0fa44a6611e18c4495a2d642ceb13310625c848a728d29)
(k 9 31 0x1c417626a252be96e34916184125652ea5841a83c88d2b44a88529a0a42148d8eb28a594519791565d4b083513153456822d2955c9f861236454b712615c5582913635ca6a2eb88234f712e1fc978d729a41c8a86105432c4288a10e1845088912a26c55885052114a68421352343911b1352462ec8d88515640c8a89b12241d172fc16e071694f713e4644d53f20652ca492d22a514690b2a525583514641cb09751f44d46595e2cc14c29a6b91f10a2b4ca97d17e23c9b91a45c7b8614cc2dc3ac22c5da363dc2f8931c640c8989715ea78912664bc1563e8b732c5f8cc84a4d49991562062d9961228daca1961c45b87f1269790b1762343dcbb8d711a2fc8504226a8ca2e08f8e31f4b7196518226b09394d5070ab17e5994a3425c4349a611e21c3e84512e35c4d89307d2ac838711462cc578392e21562b457a666695d08b0fa038a521a48c91b32c9c9331d61fc4394a0e4328950979ae4694723e236668468a52cc2dcd303892f4a4ca9a10f25c42d8419962449994513a14c4586512a5d4bf0c491a838b89890ca1f4948cb20e51a122c24e4a7))
(br 80
(k 8 28 0x3a88b0ab4cc8b87d2ea2140852dc9c88b1c64cd5926a534a513a29a8d83c8e22622944e97d0914f490852a7284852822e8490b0c633c53921234448531161b5590a51d4294298421e48f15a2b24e4424249452b2be8d21031a4a69330090755652f3420844691f2620429182491205b9075947194d25e14d232661d4b594f0721845398918e25e51a7213928c909314ec146a6a1613928d351310694e4ad1234ec8592b23eb48290a61641098115a5445b9312425349a93325e1b4488a33a26643087d1c4bd0890e221571)
(k 9 37 0x6590b424518ad06798e4ec5588f0bf45c4f88b1466248d92d4641853505129c57d072946994902ea5e1961a83b87254cd0897a365a438c47a160ae5046989b10342ca307d21226d071492342fa558a51a425e518e222e524b495129a4c4464392b4bd056a6a5342b86511e1c4790350a51c49d052c22d392b42b424c712bc8f8870af3dc818659ae1863f87d29467833d432ec6985d9151a64e48d0619963a82b43e8750ee638711ee1e45d8870fe20c498cb11a34d1b0619962b89713632c3c9571064dc6191f04238c7590315e52852a7214a8d8578ae2a2ba86d0fe25c69852976564a707115a4886389f12e1e4a689114e22c67a8a1243284783e99655815d8911e194a284913614cb49492ba5343a8a721256469a0e0a72729788707f2bca68511060a731c1c4c304220c30c91a725351b07d0c404f23c5d2ba24c388af5f43088d02e91e20e4589091a1ac1c89210b23cbb0a524469823c5d25c42c19c369860da5787113318c1248d0c334c29c4f12e24425c388a18c6234610c312929a5744b8870c263ae218e08e4789715e1c46990722c4a44b8d25688593617622c3e9170fe26c698c707d2bcab0a6a72232ae97527a4a425c7f10734c9a838a861844d8ca0d20d26390b0654fc23d2f0912ac14c3e8a70e44b8538fe12e6188d32cbd05694a4a84a48586198e32cbe84f17641ca782ed294246794a234ae84a4a54cc425590791f422cab10b24641c7b91f1ae2ec678391a6a688c94d254298a70a52443284928c17638825c7115e2943182952931c8a98621c5390715656451c6189226a699752748901264489b22641c5186331c3087129a2b4558af25a46418541294698b317e2342289521415a5d90918642c6b87f2b22bc30ca31061dc4d87108a1446590710a1f44a89d0f229c59941156668b7)))))
(br 132
(br 148
(br 144
(k 5 22 0x612962ecb92a225c939410f254c224a31961746698516a1a46749e8352c2be84917a51497989)
(br 76
(k 9 33 0x2962a413a658c324a4ac9e8cf23e5342e84f2dc7127223632c494d723e2bc0e28591323e67892a721965489b2d4454278b26442745aa5e102698a7156102308b30892e20d41687d1a626c548a316e5e8cd05d0d242c619550a2534ac93d15218445d9116629c5e8af156164a508968427a8b97249c2161525b83292e4e93917138c4984d86533c33cd30a9454454b905c986278cf1f4498830d6554a18d70f222c3a87110b2944e8ab26625e17aa1a2e28669812e8b86a454c310b38c1b46512f0d349c999153ec1c44511b33420c1c4d72d42dc668a32e40d33ecb727c33c92a264082dc6199633c718b91042868d8b2a7a2cc4f54b18d16c1fd7d13d1a6bd86ba6608a579390af44ca688999e27a7188b98d2165f51512f19e92849cd30cb35c4b8658fe114634c322a7d8c222e2be2dc5593916627cd716a2e4699d6b082d44193f0fa4cc558cd1361fd1715e48c4f88b859a164f4cf10b28c24e6590b16626ca38c33ec20d1f11f1f69c84d9433ac25e5797224e3ecd308ba8608345c678d7296ab93f2562168f848d575f42868592b4bc1563f88b12e50ca58af5342ccd314b2c67d88f94b28c4f44f44b8824fcca8a1b0a0c56913f19e45c2d4975142953909715e28c7da2a19e42c618658fe2e4e314306135ceb2dd41)
(k 9 44 0x5a8511965149e91512e29c5583909f15ea68bb0421f41ac23c8b88b8a532c2895313e7185ba3e0e49593914634c8a8931ae29c1c4bb1125480891464bca9134812f425e47cbc9811122bc6b8ab13e654be8450b75642895264412a4a0d728c55191124302408b214612535c678bf2622bc438210b530d3d2d2454a2892ae22b22887d0924e4ca8253223286d04596e35ca913e30c678c712626c4b9c5102362d68b89960b432c4532a35a2dd850b54bc0b74c4b50fa4f4c2b2245422d390aa194712fa5e4b494517a17a65525342124ac8d21a529ca88cf1762bc5d052c5707f2042054d13624c7184091207d15c928d71a629c598bb23c1c4450a217e348b08454e42f4652a42e8c30cb544611652fa654228b3156184116b0897186164598af0ca28c558692f4249392a21442e88222a20458422e658919612dcbf1674cc5959507d10223cc48390a220c438932664f41a9ae454be8ab15e2cc5d840a4a514a90a5544518492744bc0c5650825e4c891527a4947508f1612f4678c71662ec5a85127217a518490e230c2e8750d23c8494998352625f49c952114a685d0ea544cd28210227213f495812365a4aa98e19a28d5104e4b78a322a29e53897a26638cd1360ea928a923c718b31473eca8ac25145584795e2a2204bf08f90245c6397a49c21c1fc9d1060341843515e28c1c8590626c42a86d15655413638835156116538a320420412b3a14e5e84f8a32a20c54d28a08152d250a09026451515527a9c85e8a323e094c889f1c62749c9450b25488d99a5b8185253625a49e9812365542294533a5349c8ab15250441879104b9)))
(br 94
(k 9 29 0x14f31c8c9315949e8a90fe50c959412a22fc579250a932c14e929f62dc08d070971ae2bccf0cf28290846c5c89111ab08752a22249094d2822dc25d0749c47c47c993ac19e8387f11229c8c9510914ac5997123e30c6b91b0eb1ae9884b94723e104308a70ee35c558b71664acaf14349d1511920610e5488fa861dc464971a65bca8863a4e12e9f9470a124e46448941112454b893214e2844f48aa5e5b8658b72fc40c5b8d32324c4598cb2de20ea288933d3b02ac911262048da5e2646385792e18493854a0e2665082a24795f0a61748389324e2245f8b54bc23ccb11a15c4d8b315e194cf24289847c309512843285d11214c558672ec5143424794228a928412920fe988509251125d867afa184248408ca20e558baa422de8a832a8219e19e479152444bca690708a49c509212fa5c8c09212628da4616e2ca5d89eac211a538448ba122348991314542dc5c8bb5045344c99e24246c9594119e26c8c93124c48d1314330c2bc538afa2a49c8c848a621d449ccf0cf2844651316e22490a5e132236498a70aa47ca092b1414645d9a12424c49389b4cc2444bc348754f4244cf1124848a94116e65a2e11723c9292723e33c338512e219434c8d92529619c8a8538d75c4c084da4646481040aca2e88b8d713622c91089942a88408cf28c14e50c8f11947c4d91330e3ec95850a4a49c3098e13d28a509710a225e6785d2a2524208610a319e4893f09e90226c418893426051725649d7d1170b531cb88a924e494168490ae13232857d3d08dabea28fb0a749c495a10921d495923232408b8a2a2c2c0892892a8a4485388f544cb0a30a324e658b528a4545988b0ae2ec3295350447c638612464aca4891286534a09270c74bc47ca32e44bc2853d30233c9f9172863029584954b2641b56916947c20447aa210291840a3210e49c658b30ce50c758d70a512c2a89b0d21043e8b511a2ed412dd0b)
(br 82
(br 144
(k 2 1 0x44871)
(br 160
(k 8 24 0x50c678c192220ccf286938b326219e4793914609d49cc4a461328c891a8e286498659034cc48d530c493a638eb1233ec4655109d0bf1fc4ed5322e4e451a3e02596e47c4987d4bc519530992d42dccb0ae5f46389f2a212259a1650d4349cb194b2765a45b92b32c479231664cc4586595e17e6394723e28c2dcc32a24e4e317606398641ca885b87f20e4e88303628c19c4513d2d42a2839763888b03507f1ac5190213e7188594b2ae4fc938a316a4cc4e8e3264b9)
(k 9 31 0x58c9f90733222e9990b10b49c9c88f85ba7a8d8afab2a688f95f5744fda515f60459caf8aca2e4fc33d0733a5e4c495d1c62ec4bd1f24e46c85a2625e45d9113d23616e859173222754b0638af33241caba9a44c4e83914e28c65891186584c09f629a2c28589d2a244c34ad22b2c2828c5b8acb0e41c9da7a4e45343d33a2243499113a545551812729585b89165422ea685489947d7102eca919698881122918a8a3230a4999127e32c5189b0ba224548310c29e9432f216e858391025648b8a993f23638c998b3a2e2be8589792750c45d5929eb0822649ca6a5e2547190b1762868d99d0933ed6129e47c8192b2ba1a4710fb27653c9591f1616249795952c2768991f5c430e85b0215646c638bf1863ec8990326628c65ad208590222e32c990d220e489394f49d8584248593222249ca7a1e89da06674b8aaa14247d230bb0691fc2bccb18e0fe4e88b8cb26646c5391e14233d2f0421e446c6592222e32cc48792a6284978cf28eb084d8cf14e38c490ba1c626630a7219619671a060e32a4a31175a44bcfb4c44c45caa20bb5c4538cf2b21d62ed6113145c5588913b5444bd0b18e139684b91612a248a32b282163f8c31222ad3d2ba24ea894b0d227a4c95311e28c838509530ae2343493f13e9d89e91b146998a8ab2085a7a11e89ac22244f5510d341ccc845d61296538939f61595849d049ca14f45494b1f659d4f25667415225d3d1722743090313f49ca5b225752f2e248d7d)))
(br 52
(k 6 33 0x5ac93aaa47cb596e18c30d2f13654c4990716b1c6558094b52442dc4b88320e24d430ab1942748f0cf4e42dc4e8cb4554103693a30835c9d18633cb30b3284991020fe3a91b18e1e45f8bb1122a490931)
(br 76
(br 138
(k 6 16 0x61a2e2e51750c7188ba4e2cc55cfb1173ac25e8ba160b94bcd30cd4e54115941c538669492324ac8990724a2cc9c99e15e488a9)
(br 166
(k 8 22 0x23e494598590722ac3a9450a3a72508931722e2e091b12542c8b927125276b08b2a6611f1842accf2ae194b69171c642c185452d20e4585710a1224c0b4219ea485a867a924888f84f8b738c518cf2a65143ecab039204598b90caa08126a08cf0a12c24396a2243089b19a2164a89795e16a5985a96127244c5993315e6185794123c42c6b95210b23e4e4d893b1d4b9031a8247c8588f0c2266548ca1c623c8391f0ea27e678b92442dc7189719634c5195315e4e4838cf6053d)
(k 9 32 0x5b8cf19a9e89f1ae4fc4f47191e41c918ab28a1ae2aa6684696e2ac718b099e2ba8b9c50cf614be8be8dea4e659070b75140b4618cd1ae18c5a8b74f49d0e34649c87711a2bc3e8b25b44a8cd2c21743ec61861cb72568b867a5e2aa6b93920e1c68f8e203a2489194651418cab1610e432c2d4af0ba488719721452dc678b91ae34c4d8450ba254610d31ae32c8384e8b945c6788391e1244683928a2440d64e8cb1f62d49592723e978a30c318c5583111f1847f07196a1743e88f0630e5190334b708a21cb912234c7188b99619a6788ca8a18c604d70b723d0b59425e6b89716a34c4d8cf19641c85926a08a702dccb1ae1944a8450b2972668ab94616e839235042b24ea8a2caca85d0c319a33c22865172be8912dc8d92328e4cc8f90712a27a6b89f1610e435d27181684168d31262ca6788709d2445c96a0b72e4611954942dca71332a41ae5aa324084bc5789112e27ca78b31a649ca98d72464cc658b512738c6789788f25625e6798919a5544b86312f49c8393a25e23c7595323e2ac8397d1c6b587d90b0c6554758a320e3356150419e858a919aa49192724948db2221630c750ba99e63c9d90b0cf2dc458b520e45c4f4cd2842ac2047189b27645c858cb13a1448c90733c8901066192f274a39492c22ad411a629c524b293b2c267891a72464d08890ea19e9291315246d711611424ec8392315e53caa9192e25258d)))
(k 7 29 0x4548591711e42c5d8931664cc4d8a31562bc334e30d719c6189118e41c67941234a8a9a1242a479060d752764bcc48da2aca889f065334b90439462dc4ec9f07f1c61148b98622a288d717e33c4b8af1222745d9392e231a9291b0f21f44a8a91c4658274cb2d4234b88ba042508488ea05785098e2dc18e928ea5254d0a21348d12a6348b96527a4548c92b0ce2d44e87924232d59))))))
(br 140
(br 92
(k 9 29 0x81494a493328e45cba92108f2ce4bd410b29ee568948759174bc61ac211e529154bcc49770b0a2eb28c09d620c4bd270d227c958bb2a230c5f861a46918eb2be2fc9b8e329e4ac3dd651224cc2bc948eb146978bb2a22d456a8217a9086394aa184bcb28f74a4584992465d4b696925a5749286946c5053b12f09095323c3f98e1d49384504d9022a4bf0c727c1563a90a1a44845f94a0ad294bb12938c34c5e9591224ca2617a18650529242294a896614629c5951710e1d49492d28a12325e29cd493f28e684b695d4545296928a30c992368f89294147431cb28914d459c4743887592f4a44bd155842dd411614fc34d51099a5e4f85b92f5d423c97ad617a256b398b3dc30d2527e57c978584f72b43488534e0d64f8e3126638b51332a427c990ea05b8c29499a22417a7b8b51d6c687b8cd5445da8616a34c539221ee126638a71c61fc14eb3a5e1c64892b09153ca311d16e624265252cc5145385daa28f831d611c62c29f9231062ca9b8949662ca8f89146d0b0bd2426045d8a7062104309912a2624428890ea4742656126a9c85d9172862249f9472762445293531a594294bf13f4e44e5270bd28cc8847aa21464fc8594722e684b289f12262d1d0bd1862fc4498d0ea5447b8a710242c8ba3e14a3dc3491546d03)
(br 168
(k 0 0 0x0)
(br 144
(k 0 0 0x0)
(br 76
(k 9 44 0x12902d41892b26e5ea8a2e87114a5d4b496d292574548410a2564bd0d654cb79473124fc8d9632f26f4d29692925d4b695d31a65420871194428b308138c66a1610632c4506d5dc565030a517a2d4c310b0943a89495945408a5f466937514b694925a574ba9030ea1c48a93e1ee46c6194734a634d696314552c9b98527e0ecbe9032da45c9686524a38cca9152ea574a4871185810ab4d49d92f3624e45a42051b08145c428cd0826c434a5a8c24ecb594724a2949c88d87622a9f8948ca011595032fa5d44955d2da17aac88b956129204511594b425c4a4af44ca48b29220f71c48b85e96e184538af15a2cc559794d57111302f52945c9f8cd146524d88d32ba5d49c9a14bca2897a6a2caa989792216532c5eb1a2cabb89294e3ac8d822a060cb4a4ba93f28aac889af20af44cc30c31354bc6b98d1464948d8452065645b8ea0519ee3349b97b2d24cc33d130613ad290bd204ac9771864e4818914540bd40ccf24e2dd3b09791b12d2c6195431254cc494cb2921a69f85b8790812a5154a4a28568389529a8116b29352b47192214a4d48a8ad17a5985b99a152aca161962d4718f7272334818752b24fac20cf594c08c311e1b44284795e2b432881166124d884dc495451362ccd895d1c65a88b95e20623cad27215e6988192f30c6109116145cab117334122c097a117514c28a28c22ac668e332a5f42493710a47c5196125e49c759334a44cc3dca312e27c38d0b20625234c678c320642c4991e204328819561c63084796615e47cad06115e204eb45541)
(k 8 28 0x558bb2721c42dc6111d0cb29645ca18d32c229d0327644c8594928a2b5652fa1962dc5390b092334928ad0ca9a8c68a211e16e45c711464ac16a16a5159114a214b8a161f48990224ed686997e0e22051d0bb1a62cc5f92d25e5946582110a2b44b51316a184a48d24c466a52094a62604a502fc5a8d29493127240d7112914442d1d0af24c558911462b4251710a52d49c8cd2242045f87d17632c669494542ca658d31124549288a88a90a34c5a869362494a2a522bc598cd1764d420ab215d2041373dc205335845688ea4e31a6049db8210ed893f33215aa2885a6a5a4a482051b0fab8a5207f4a4692061c45791f23c4d8a716e48cd6969126114b293b28628c208cb2928a845cf733a25ec695d28a605590b2b225148a8b5286474d69222364d4b6959292514b28ad684454ac8a20455943492925e5748ea6215a1e43e86909432c2d8a504a1f499856922124890b895d594538894e4bd)))))
(br 144
(k 9 32 0x1762945588e9121125e85d90a2dc2ec6916a8383489d45c1691a42dd514d44788113e44c42a4a2f22f4ad1890ea54c3e93311a2747183113e5441a4fb1c43ec3dc625174bc4a5132d25041a844c890971d62bc3f93525a30c4bcf71f64f5291c45a839097847a2626cc08a70fe948b532a5d47d97d1e45048f25a1e43f94f2962f51711a49ca392f2a24d47b95328a5f5251291ee51834a6215a4954911346cbc91d0bc8928ad2a63ec678a70bab48a326e544224ab4d45a841a8229649d4909713a978668720e28ea0e1462fa5d48991518629c57897946248578f714652c8a8bb17e14ca997928252499a4a146b68335075449d898a3a1769a9295642748b81a48392e2525d8af1291fc518a19d61dc97875902389451c615713a5d9ee22a988a10a10f74c4285071863ec6682123aac84087224abc8a7a36234b72c423c5b83914656420e8ea369c82ecc71a62bc30cfb1ee9484516653c578bd2762ac5849f14e2845688a9625b87baea18e2dc998c328c45d6b09f1152dd1f0fb1ee9c84545189f14e5d49c8b12dd1d09496e22e22e2fc5e92d2de52463a864792713e48ca38b6a3e1eea88a323a34d2f13709191ea192b23e2f49c8ad14653c4a4a71167587b8588a717a8a94f0fb1ee9b8b31c628ca992b26622e8f82f5154ec57d511a62f29388a8bd2a25687b90a92871a6a25e18d3dc8e94716247c5f93d50c5d94a27224c3b8bd09f2944095f1564944a57d0fe17e8b9230932bcca95923a8982d4c723a4dcd09770ee21c558a725e57c474b72465b434d351468d869cb127a5ec9c8ab13e49c5189ea462243a88ba2a246be8cd12f34c23e5e94e22a51c8f9760b74bca19ee1a6a8834d1f16e284b4847c92962388bd17951c5b426a7214c5188da7a564b0a6a10a50c638bd16216a5f8639f617e2dd150b28ea0e5c8cb)
(br 92
(br 72
(k 0 0 0x0)
(br 164
(k 6 20 0x236534a191d302544928a311e50428c2c45ea169293324e5148e9361fc428310a2534978fb1527b85697e2169b88aa7203c8892f249c7d8852fa53c9e87f29a9491d28a4d4978c263830a0611e29a2897913e1a507)
(br 148
(br 133
(k 9 28 0x14e17a8b96908207f584610a627e568a61d45395f28a1fc8f8b508a84f0fe4093e274c88930a72c28d91d01e95a52892ad26386916126427ca292d2664fc4987f13245d41014d3730e57cc71321fca30610f2264b794131a64c668a928a97822c4387f13e504418fb136b094d0e244c9b94523e9389791b24a5884f92f17a494429615444799d0fe50d252de684a284795a4ac5153f08211e28840b220fe5285ea82544a788a93e2cc584bb0d215a28cb10c74bc29c2b44f9026684783f96620c38a360cd29c4f9327b83f89f95929ece9912564f45f58723e2968d8a683d4b453c2386b13623c6992d2f22cc674c32fa0fe7d92504d9431064092727e2cc5189f88f2b44e8a60fe50ca78fb1ee2868a92d61c21422e308bd2de2a48f1c628d2f08124a53c9392f0716c4208390ea4f83086d09f22c668850fe4cac229a08127e2387f07f1c44f8f729eb092726a1026695906210e334a92aa288978979a61868f94f0854fc3f842a4e2f429e4595a1167baa217a30c4f83f94a265690bd9024b44b4a925e27c4c84113aa286908f2d25148f92f0991fc5985114627ca883594a1a62f48e8a50a220471052aa23358904c8fe2ca4e89b13e0fe10a7b94ac084e83093722c429432b4534a1a5a3022f4e350429c4d88f0c213e47ca78fb14629c479160e25684594a07f23c9d2c4b7)
(k 9 29 0x14117a30a31c5788513aa087f1c61d4624bd0b731c96b0218e389610b7474938310cd15c548793dc4993305b98e618515412b48d8929431a4266b08c34bc504bb18104c9ee928ab1262944e8a711b3ac9786715a4cc188791765a4b117e8b8585391023dc33448cbd33a6c45588910a2f2348792720fe698750cd18e408c0ab22a499a4a49c1321868bb0e5042988b9ee3669d9330d348c2ae2c640b025a49c93f2a69284789326648c4f8d22c22dceb0f75e427e5b9812725a4bc93b246ce8a09612fc2043486693293a861f60531c53728c3eca091730e684204a0aae1a4b4aaa14326e2b43a89d13227c5188b94e266719531a614e93857ace2cd611124e52f0a98c323ab08ab0d24bc1145eaaa5a51b1254ac282aa9732f24743a8b30c23ed91027d253dc8e89d10a3ec4dcd317630c5faa20276049192b23a5f4758ad26e624c692725a59422e92b0a2b23c99d236644aa85791b14627d6912517630d510990f2598fb2c51509293324ea885f93e31c0e32b4c72862ec4987523ab09910bd96723c4086998e27c27d271514ad2f0b095a24e97a2e1a6494759391252f5810c724e494c091f1662ac5a8589028d817a308871a62acaf26513))
(k 8 30 0x348d328649c5695116e11d284474691125450716534289841071144af83a85daa259ca196d146839792ca2fc638c31c646c1094a1465087d96e14299923226079144ad0711a53500b729c458bd28451943475072462d4af9332564ec44883a6aac85288f16a28c578c31c64cc568b71ee1848d83a842a6821d511424fca693d2b24dc7b9136041371d43495341c8986111e2b24d45eac22245644f95f23e22430aa22a22888f93548d2508e8a889d88ea3e308ad2ba4bcb285451f4d50726e4ac4ed232949987b9c6a084282897a564a08694541a44983f94e38c7b92d12d4f44483f8ab10624c8393b1a619a2288914e28c2086510a1d515057a6a8989f10330c99))))
(br 131
(k 0 0 0x0)
(br 168
(k 7 23 0x978b715a0fe4e94e33c4e8b50fe4ec9992b25e24824a3a4951542c5399e274618cd1121ee6b93b23a4cca30539ee5780a497a1628c9588594e2bc999d6146718bf01fc7142c7d93329a475270891331c47d8b50528988585d91628c978eb15e2fc2dc8f14e4947d8f747d292ea0e4bc903)
(br 148
(br 88
(br 133
(k 9 22 0xb311e20453945116224f70e211e9288b8d244c4b428cf714b2ae28c970a313a38c89a5e146bc83f9661ac9f99e24a8f820c23c6325c528a71263ac548b535c1ae978a314e61871a4e09791e5e92314a47c388174f728c4e8a913f2d49692746c1749783f94630c4988b12e0ea1e4e30d21ac328811666684e8718a73342a88116a35c4793e12535c46d170be4ac4f847a6e2cc23d1f27e49c146a191708f46cf716a08b45cc32ec22425c830cf274718a309929c47c8b0a520425e4b99a1ae146678a717c33c4786693a4f823c7917619e51a661ae6195a09e26e3ec8f94f22c1c467b52186c0927062454668a708b0a411e4595a11e6b86688b27c23c4b9661663344795208326e4589715a5d81c42e86509f5c492906604538ad13a38c410c30a935c4e8ad0d727c2a48101133423c4099e28c5e44796612e71814ea791616a548419ae1024d83108f13c334b31c64ac7d8920bb20c548d713e2744108109d23d2f644b7)
(k 9 33 0x19a5ac3593b11220c46cd72aa4dc46cbb15e2b44dca725626c2862ae4da4a57c5d9370e22b4b295548c5f84d9d617e2b4c313749c264569252b25ac8d9550a929c9b96e2e24ad6906ba369987b8c33ed150c30bd27e5b9865ac1fd1b15652c16e4b8bf14e2d85f95219c1fcd70479ae30cbb0992464d84e8b72bc46ceb1268a8a195727e46c71a5e4f43352d0bf136614988fb1c63ad270bd5342dcb51314cc22a4b9572660ce8d8bb29a5688b28a10604196e678a7863136478990a091e668a28be1765789317a4cd4309715653c938bb16e71850c5da9e294af85f46c4c43c84316a4ac67a5e15a23ca705b3ecf745c29c3f8fb1065ac338af24633c4f9370d635c4fcc31662fd350f716e2743396f1762a42bc7f27e2d4759272d28f863d251452a455ca38bb4cc8f85f9d64dc96866a4e2ae5682ecad24e9a8929361764cc6c5571d645493a8623e33d8104591e8da2613346c7b89b19e4f455ca08fb276064988310f25ec668a930a52cbc9532b22829793327a5a52529a38ca793523e5182ed1729e4cc5989f1262246188b0f247c2dcfb24a44d1d))
(br 152
(k 7 31 0xcb16e7d8a74549789fa3626c4b8bf26e2ec498af15653d652aa4f49a84556531a5549a93d29e2bc28b121f6938b51555149980ab25cb515555d6532a4d45787f3dc0cb3dc998e2528b48cb15d17058cf74bc8da4a1262dc454fb4743346b89b1162d45291d17aa98ab8cb1764f8654b714e45ceb0b728c25e65a9a1f69191f)
(br 176
(k 9 30 0x22e0bb53c2947f13a57d0b10b4bc9c8bf22a17a0532f4599ae17c3e84b94a3345d8bf1e4196578530f219c5a8cd1a62ec8d8bf44c15c0fc65a164789784e9ae2bc458bf11e114ad04196e8e82651524e8d86b42c1fd1707a11e35c450ca16e7589790a2742f48b0be1ae5d86592626c35cad05ea2a22caf1172d44bc4985eaa68984d87f1464bd1d0cb21638c2b91d1264b8529a61162748d97e3887191327225c8d8eb1a60bd23c518991a644c4b8af1c4598bf0492d4668718bf2b42fc8513a17e11e5e8b312e29c5783924e2b90e056887274991c629c3c93312614a5984d15e1968988996a15c428bb19a25e5f885a2a16e32842a3a288ab05b86542c32d1527c17a7182dccb10a25c4fa161942dc38cbd4542f5131172d4274d317e2165d82f50b2264e4358d314614c8a8b724a2b85d87f1f61ac4fa3a188454aca5e4eca693729e4f45a8cb03e89999624d2f13335c7587f0572fc32c4545cd689991529e46d1d0b716a968518bf54c46cd313e16e6682bb021ae3ac46d3f2c64bc4fc5b0fe1066585e8c60fe4984b9c61ee46c2dd2f28c1ae29d4f4cc32c4bcb727a20c6693f2369387b8cd4b4534d342c49c9793323a4b4495150d642c498cd44c81)
(k 9 30 0xfb45c969452f247c668218d71462dc2f81f4bd23c514ad23e1ae0225b99a2142d52d08b96eaca1610e698bf12d44c42c44d1f1ae3dc7d93e09d0fe26c594bb0ae8b89932c458a311e18c4f88709f2ec32d7b0154b46b451296859391470b735c4b89b25e3ec45ccb2a628d150b29768f84c88b28652c289391462144489b10e2d68a9a622a5788ba2624c054bf2364fc9289f2ae48c3f996514668658b706b96a2ae56838a4a1f4430d713c53a1616e8a8d6a8e196448449564b43dd9510a47c0be5b8a734c898428ad24a5f90203f9323dccb23e3ac8989315e21c5d8bf1469a827a4091f13e858fb0a24b49c9150692d24295908144c558611128e85a8b71ae2fca28cd0e419622c5689e9367b87d1d6514196409ae4ec35c97a361f63ac3e88f50c22d3712e2b253865912236208af17e08908685a3e2163dc8aa3a51c9c84e52f23e898449565eae215732c4c8d72360e45e8d32a627cc4832c8d90b1c44fb022fc2ed1324e4e4999792942c949))))
(k 8 27 0x8d9a92b211e23616e0151b5a56517a156ac8a188e8b9530b730c4f9331174942dd41454334349c628691935053a2a8e85b85b8ab26e30ccc8af1222d4938478d235d173ec2668d87915e334488ab1362341c935174067136549eea688e88d8f23dc758cf29a5049a92328c3ec959531c622c5f91f11a2dc57d1b2b42369d94d24e4d497923524a2824517117292929a132a54c9d88da6a51c28d4101c64ba86b49992e2504bd8770692ac7b89f11e2748a881246568c494328251c678ad26a47c61a9a15222e5f8911f62543b8a114e6642bcbd0bf1a4ae8ad26a2d46191b28233d2f053c9e8bf62c4a87913a4cca39432a49d96927e33c339371c64d5591592d25949e8e322a504a994729230c5a8bf1464d88d88da6a8e809d1b49d030a189a91f2b4ab871a3a24693a0623c2fc9b2b223446ca92be2dd79)))))))))
(br 133
(br 103
(br 128
(br 131
(k 6 16 0x1565e43493b2be5f49e9370b15241b296a822f2a28a6ad234c49c5291a1125e9592962c43091629c428ad12d28a5594d2264d42d4d31372f4658a094656499)
(k 9 29 0x948899760ba589191292a21853512311e55d4b129132b0858935156424970b14b425c618a5a125287193543c2d454d1f22e2ac53a0614d12e3648b909232a0aea22e29ccd04ca6e25cd098f2fa31c26a8f88d34220c4d8b129226e9697d2764f44f52b43c4a52314353c4a5090a521c539462524b48512916623c63ab225243c349170974241a443c992122ec5e8ab0994a53d0bb47c59c9f8c717621456979332564b49435042b4abaea212a88ab8972542649a92915aa284fc971170a54a4bb14643cb10951468c89b93f21e60ccc8c71762b4589692329684c89714643c5dac22ce25a519b2334b70919412fa25d2905e9374f49488b4246b9452f25444a8bb1b225258a4e14129658ca505394a5693d2922c45e84488f4a42d8710ab2642962156b2fa5186393f564544264b34d41565996e146a182cc89a4e918518b12562cd030ac9322c466a8a048956588570b13345e8c709915652c9f8791621dca50c747c508b71ae50c970b316a234538bd1622646ba1e16125ada97539618c569091092ae4b8518fe44ca29234dc55ca58d71663448796b2461249a84b98e18e968968c218e278b110f14656895a061511b24b8ab29643c63a8a1626698609924e4893f2a2284968890f25649490f10328c504c714928ab7887a322d69a85990a18e49cb7186162669c69783f929294be8791364d44f92716e29c971662de6c85aaa21b26885b8b52260b4b489e574294e30e321438c226b794a48852a5a0a549c8c92326a2cd0309791930e1f4b4941564b087124e5f44894d11226c4f93514e234264b75141229795a16629c3f8921275f48c8b092e44c948b51632dc9d92b12748c45d5911753425e528d12f235ca696f2ba2b54f2ac28648d032525189e8b515a294689760529c64c89397a2b446856a6a35c598b743ccb))
(br 108
(br 131
(k 7 24 0x2469684da9a1c44b4b72a619c4f9151150a09629b83f91e214a4889122254a30a134c658938a31962dc2e8a114114634d5132a5f4b508f28a254bb1593125284098e23418eac8f722a8e94b5643388b2ba50c9d84ca5a55ca291722649c658c726627ca883c94a244a4ac211747565063a822ec5a85d19628c388a1246594be9512b43dc998cb1a62149d)
(br 101
(k 9 36 0x204c322621cb5871246186518a48a25a86308127414644c812ac1dc370994d42ac5a8821562f8550971322f2a08610aa18c229492b24543f8410a23e82ac9d1d440c2824c956b085593626e13a5593e16a3c82d49687f204950205592ac8509aab25f42096912a184a495123244813c9a8a3264878792a2598ac84b9022ac3a87922623c4d84c9662244a8d21ee2744788313625ca88264f715613c3b87121e4dcb389d25e48cb52dc5243091a07f4d44e8a321244c8c95112a1f4911762461225587b93a44ca894d146568918832b226c4f8bb10a234449132fa244598a09565451d094902302c885a9270f22ed2d2d21028c82052916a4b46107915954431094ac22088c922102848a1aea2324a4959331224bc4d5272b248c164a304b946848850572ec0e443a0625696a821190a25594322622448a3a5283f8819461ee4e89a87a1e43084c86510261c4489b21e244850ab2544b537103234264b7129129294b50a542428c2dd412ea1e4bea2a22a14655a3a2ecd1)
(br 146
(k 9 39 0xa0946051a825a88992e16a358b723cb087109a2824f9021844a4438830e22899508a31c5d89b0ea2064e8b306188723e4b43a97926e51821c819461ac30c8324e4dc8b84b8e216a4f8611292ec4a42f9162b24e84b96e4784e8a32cc13e688ee26657c519230d15644589f0b720c9b09d0a4184910438e22443b8751041220962447523c0a8b507248c3092952416a28c619022cc6b89b0d20a4208910722749195658850c689622cd350b10588d24e8912b456420c96a8234c4d8949864ccb094918e654228411662ec308910d23e89490a1562143e9511228e83a9120b71a23a8b317627c2dcc701a06c28c290c72248b84e91e25c248b50b122c534711351140ab2dd594742c9090c22443e8ad10a508ab2c25ac9683113e58c6895d3dc4390922a4cc8792720616c52cc311f28c4a49b0c31c4245370b31dc244d30910e2a28890891a24d47f1292b24084188925c2c4a11230b12d6418810e24249b8891425a8458f710e0c43f84398f1375643096a1623a8891031c4b08b59a21164f89b1420ea174b322a34c282589224782c4651ae1d4144589664dc84881142228558a31295048513711e5147d08510621c28c8126e09e8487728a23c65c26c8f06e344428452c64587f0329464b85989b2961a4308b10621dc4787f4542cd2715943c4a44396134cb715905f0ca9a8419860b41d48f0fa25c448810d22825b8712121663452910a2d49d04916a2444e8892b499)
(br 151
(k 8 27 0x1744a4b594113a2ac3dc9394a5644a4ac89d52cb326e16c408af98608f22a6190925cb324e3bcad92b23e52cc385b1024dc358970ad21c4f8a11566384cd0925a2049b91948c1327b88910e5842cd27186204a891918e9a85048f127544504b3162166968479632464ec969ee2b4688a12d42cd0f09d0fe5b849c5693713aa084cab213f23c3089113a4acb09020792cc8f8ad4a42d47f05586b59ca69495bc8a88d11323e454959860d69a85592e18e4fc1ad2b09e2cc4e8ad2dcd30992122b45b8e228213a918812da5f4a89af2fe49cb387d2c243c8b91516a29e4794323e1c503059861a822b4504b14548c84c9292ba279491512923449987a5344b48ca6a1669188a8a126a13d2b03d2324a4f711540c166a194912d6bcad9092b240ca69352462854b09698e25a94a3e518ac92912b534a49231122444a89d1425b485)
(k 9 28 0x12d11e0c20fe4c8970c645c7b85929634cb88714a4265612a210e8485096a2966384f93a22eba8b5a2a91916a187f26e2744b90f27e4d4939510b093525c3f88f09b4b41e93f24e21c8318e07b91631c5089d50c5731614322c7ba3a0358ca4c9611a25449f87d041a965292715a43c4d47f14226a4e9665d42cd1512b26e54c5995614d4a43885d15a584b3894a465d848cb31762acb192b1068484589b90e6996e29a5445592a2528982cc4d9033dc4f810e4089b2dc3e8650ea106b093523a15a2d48193523a194618bb0ea30aae2864e8891221e4898950e28c8344b88ab4a447450dc12d25ac4788112227468959132585412da1328a9332ba0b74a55117630c4a879226524851590b74ac918959614dc4b4f70e222a2ac8504c9374b54d08f22abc88aa2616150d4f0a546450c5d96a115265750f712d50c4baa20b34b48b14f12d16aa18ab18ea58a898612a2c28c8f74cc50cad12b1028185052d2521e42dc7d0ce23cc59370e24644b88513a5d51f05ba9a29a47c47933256a096529284894894b6661c8992b2b646450d2d26a12e55c4593311a5d44c92910a7b84b4b71322144ba3e2a68188c92925a40c40d1514353d615aca3)))))
(br 132
(br 101
(k 8 24 0x25cbd08325cb51360fa5185e4b52ac569150c229c23cb30ca4889ea521412047f089030ac25e8b31861fcb88ea1222b49d0b5122388644910e2282408d228a22ab08f22dc12e92ab214140c5049b92916e48d2f02897a3f85aab216e2c85e8fa2c24e8274816040e24b87f2461dc2789121c24459d6144c4bc89903113244a69595c459c1c4972060e2a79460a559c1655915a2f50f12f0b74f4d7051a8259843c9704a2749487f184991270ab2de529030f21464e9252e2454a49a217a344bb)
(k 9 29 0x9e9425b86385082cd4b19cb72b2654871272522784c8ba129544c698144c3e84e8a22b5292b2594a798b21e57cbe96d2ba5d4ad9512264cca2ac215a668338f209925d150a10754f4d112b46416e9487d22a4ac8c80fa4ca52595610f22249994652419c1323e95927a2b2a692726617aa88c713e4082519a17a468750d218923c9e84dab2234638cd1662ec205130bb2aca10b708b2644117d16e4e854489081284348469715f4a495a1323345c4bd14421c898bb04a28419d2319a1742887d1c41469486704a13ca493d0d617452cb5345250b509f1661e44dca30c22e2184c888931c2cd3d14b48c534992f42896514a4881c6ab9534f45d9192c613c6693712931a2748799119a4548c95a8b85a8a693711638c918a688749c55c8a917584478a7ac60ce69866a7e4acb712215a45c5999109e0623e83fa7a144a516556541023c4496a4c8818d314e528a88ba0b5204ad0ad17ab08568bd1e42b4410439024e86199a19a63844c5389719a47c454c715a1f4929a65081ac8f1562645384b0b648821c3b88d0ca1f4a29221e4668a113a13c3f8c709d4a48796615628a598791024dc2f4318cd186274204892b22ac878d75c4504a50ad285230b31866885685a91e62c4f90313a3446b8a694218c6687d1c440c538892462a23e8339562749b8ae8a1564688a6a96122a48a5a520a12f51507d132362618e20ad2042cc995046694612b1663bc539463445a8cd27e49cb196f28a146638b19560d625c239291661342f9a61a62847f0b348c3b8d70ab23c2cc28d6b09a23c3b8c71de4fc532dd2f))
(br 140
(k 9 26 0x34c25c5b93a40c224bd4d4968ab2922442064892f2ccbd18623cc296d2ea5a4a492f2c247cc697925a2cd4b09a9561e41c861092514a492513c16e52c59a6a24a32c1287f28626c9134225c5e8a291e5691513f03096e2cc4d9ee32cbd8a2a264bc698a30d34cc2952d13f6c4b48598a31652751503092e34c5992525e2ac4f08b525291290e21943e92d17aca828a1162e9ad1a643d810f24b4568a312a40c979752da574812925a85853516e0e4969231566685bd3527e2f42749f98d30a2aca996d2ba2ae4d4658a322634d29604ba830a2a26a1a694ad20d316a309754bc5ad4910322a5748994b1a643c1669aa7e54c328a71562d49125a0e2244cd5c438c2aca547402ea4a5a8751a62758109d2ac4a85294e32e5b84e8be13a3e8c0a2a26c24ab209d6c43f86d1661ee5a94b17a2b4278ab92e22c6c4d30b0b6238ca5a060cd6b48aa4a2ca2b4254cb5143dcae8ad0fa454558bd0ea3345184209d184408e315628c4b8d3206528274a30825d4568b519a494a29222ca196a29954a42f47b85a96e22a519030ea16630c9293a20650ccb0a316e495750b714649430c7513613c3599523aac84e83dc9d0dd3514320616ea58e32942dccd1452b452cd360425c8a8949961967b9031575e46991f4fd41)
(br 104
(k 9 24 0x31225a1669aab22b24e87110a16a5b8c4aca112a989aae25d420e408ab31219cb116f2a68e91518114a22a618cb26a5192714a13f204b71252143dc9993d2d254cb30c34745bd2d2644d5511762d44bc51922a084689912a174112ac8b51021245b89d26e184b104b45425a589415a449ca52f25948f06049d5645285d0e22c4b894d0925e4b491526abe88a9250a5204ac92d0a5244454b292d5ac5a5355843c892852d3519648c2e9662243e8558b128c359792861252757d12b4b430d3705599628d1d0a1946a982acaeace1ad0709921412c2c55324e5bcc797d11a4dcb291e12548c58858a8641c3f8854554908e9122927b93f24e4b48a87111e2dc4b48114a6384c8b12c6524c792318697897a9a27c598831369984bc4910631cf712f0c410e618cc9ee10a6395707a9285889d5442042949e90a3f85282ea2ab485196a296458494891331c44391f166164559150da0e43e84393a144bb029ca32c42acc318e2ec5a91f13c25e5a44189928c665b11434cc7b91517696861a7e1669384f459a4e25aa5830aa1a5acc88f0a32ae2d49588f3dc1467bae22a29789b8fe146559690a593715651a2a1669f85298e2ecb70a513331c23c9d16a44c610ad94a2648a89d0b515651859a5e45cb183fa7e18414a599ee266b488a94e1565b8bb32d29)
(k 8 26 0x8923cad26a294ac92d534278b305211e3c8650ad11e2942786511218d432ec4f8a092e22e4ccf70671362cc1496928a25c3bc8f22c25c2ae5a4c09991749588719a0d48b26630c990419165a84b8b714a2349a93d23e2645d8c313e2d44388b11e4e84785247b8a62d41fcc350c9694b2e222a3587bb0e0a659861a3e2dead8a59165185194e09919c9195618614a4b8a89331ee5186b05d524204ab09d166d984488f56413a519321665b8e34bc2cc43848c492b44484f15929c3485d8c258c8b8b50329464c85192e38c22a5190211208a388b523e2264e91710260445c598c22648f15913228c409330a35443092352c27445c9923e45851a6a0522cc2048b2dc12e4c84dd5128cc683f93a4d422c28c4922e52c668669322755709d1665b82a95613a348418a320420c478d72d41fd333dd25))))))
(br 91
(br 128
(k 9 33 0x4f52916a464ac88d25a5045689e9594d46897518624e0923f88f09d2d4ac90e1f4d312717c50c8ca2e126ba91f13e02490e6997a1a66886596614d21d0f10f26c21c534d330c558439164c8438b515a2142e8d931c09e50c1fcb310f3444245d08516c4396b2a22d4639960430b64c98611a264a09272464dc5591b0b7a828491936450a5e12f24e4a4cb06384332d1b11a20c4f49711b21e4d43b88325a6188710f19c3f88b14252859ca925a464a08a518631cac8a11b25d834869a9a2a44b90f2a25a45d9591412343a8a698655ca192f2324a85a82d51b24e21c7f25a2aca29321d42f8ae9352128789392a31234a7a534b78712d246426e5145593250c5989324616c2d5572d22368c8508d23025285f13eb3893a5e0f411e438a519650c5991f13e0d6978ab08d24c21c7f0a51264a95225a4d4a095d24e6c84381fc994f48f89f0e20ce978a12742649695113a49c4691912a3648509510e364bb35c2648d9072524b43e89b14d30ca88a52862ecab92f28c29e43d3d24e2ec6198209346c1fc4a44bcab32c4d8a12363052708e12b49c4693f1824b86092f5642f4304994dc1b23f98627c4fc950bd28c4f45192f26e5d49498e12a27e3043b953256939832b23646196f0be27c5188720c12aa68cb13e28cd338c08d25e6893727a4b4a28d70929489d15a564618952325d4838c70e2304a099a25249c9189925e25225291a3613249d0f12f5041c44189f0a91dc3aa5a38c49d7508d9768393f14627e4b84bab2334458d12c426a5486b8b31465281accd4a4ac8c59623164a48798631625c4288b1464f44a8cd0e24a47514d2526985898214d295751290d215297975212504d097a26a28a4d51924616a3052d0d72144d527043a322ac9f9595044dc971374a451828c6ba9a6989392923626c8797a4c85342b0b125e9692713a5085e98e27e25a4f52741ceb)
(br 132
(br 148
(k 9 26 0x8b1465bc605150c2146978528a325c20427d2f31ca883884a0e2c88b089327431c870712b422c518bd20c23e274658d74f42f9a113e21c34d2f146094ac9910cb14a28c7d0b25482e45704d2b4cd08111f594aa959156144ca9915c4042408ad2341c4584b918e2aca084908d2b4410810ae564690ba07121c598d715227c2783896a16422cb91ae308a924e38c5589f22a32cd08971614bc7d9690b22e46b12f29635c4597b22a54c4f93d25647c939a60778c252c1846d0fa25c1443e892b08b93226849196933429454ab226e47c7d8ef19a2cc3e9461d62de52c55a9a34c3acd71611fcbb91b2c62c67d83face27ec89230a55a4958b3a2a16135c91aca0b2ac8389435c5810ad08149c8a8cb2f65a4a286d1264bc2d8498c31664b8fb0ef28c32ce30cd1231fc514cb16625c519a60cb21c97a7e2865546b9d6a084bc518b310610cc096916107e13cc88b552c6b0612862a45aa7a06d0fa1648116a498a72f4990a51725844089d0e228cac88d13605632c8a9270a32cc4db162b44383884b94313a27c8f23e1f45692b16626c47c8b1c63bc5044087f13a49c4f9ae28c34d5926422e4b86991627c338cb1de1fc5d8a320cd904185a8da494d311a62c3e84593d3bc5186987d0c2124558b305129ccd1254541d4bb05732c1f4410710fe32c21d252a4d1)
(br 104
(k 5 18 0x625272965a491a9a698bb0baa7a7788322e18e6583f92b276aa852aa26544f5590821b48a971)
(k 9 31 0x34214a2e4509952b245d6114d6042e815cd31063bc1accb1862e46b85d204b894519a28a6c8a69172764bc568cd3222543e85d0d2514b8aea4642086d0be1f44d86d27622d6112f30c2898115a2d4519190cb274aa8b0a7a052d2f594c299512f535612ba4acaa923062364a50820658479a66c9811465942d53d0ea55452ca55348c86593a4ac710d349c4949392f27a2a4d7043891a5e2d4939a614aa586992a38c778a32841565291928a5c82c2b5a9a6684bca2aca32a50b224c819646c61850a2e4ac5d8c4b029e94b0b928ca50d2574285591b2174b894519a10492afa13a10e408ab2563343a9273124f4ac97124aa8861a2a17225e47c464b934c264e30b925c5956108b16f264ef0d345421c4593a25e9f89e91513723e8ca8604ea5e758952968b869c812ca47c4398e24634cd711712f4fc279430a26589793d12a21c718971a631d2704dcc3274aa97529a34c8a91a2ec2329793f1a653c5d869a4e2325989d15a24e6b94311752c5c8572aa1371ac644871ae0a4d09191768f88f9460c326515045ceb22a3bd2f1965348f8d32b25545d93f24ec58534d317635c4d82917223456a462c2564833641c43651909745c77838a3e3625d5270b535ca891518e2b45d88d0c414649c28d2325e2ae8f8ef1f62aa6b8aa9a62ac9910455c0fe6986592e545552d622c5188f9de0ee2e52f09a4fc558c717666863828cd91863ed2f2f61a6268d70d332c9f88b99a2ecb59274ad411510549264082d53d1752a4a59690976dc8c8d60ea2e59117d2a2535810408d6a08c5b421520ae509461de2c25490e0a32a44b8311261d43f8bb0c2144a08cb20c142b0840a823689f88219115a5094d1a41614949f902b8824c8715a2944d86911a1f41c91924a2828a843ae20c4594a291505906d5845c8ef4f4928a0a323584114e13d1aeb28a71de454a126423c3f88112e494b8851a2a0e4308a7174bd)))
(br 140
(br 96
(k 8 28 0x1dea59375044f91f0fe28c4b92d075a3a9f90f0b58a891ea093f3dc3bc9ba2a2a435a408ac84aa7e1fc878ae9ee3a97534251409e9b8f7594214e30abaca4b8a90f707526e4fcef28e24c558c32ca4ec8792b25a8a8718b29ee8e9320951461fc558a0aca1b29f9026383ac778a09ee29c8111d45c288a916a268a089b05621c1c8512d22ba638413422ca4c8b2ac26245851d2f443c8e821d413acd71652ba8d855c52ca316a4ec9b8a59d63229f8aca1e46c993321346c871b42544be8265750a32ae3ad5d25645c454c308131c38c4ca7ea0875a5a1591564c8b90da1c44f8950fe6646c84d2fa544411ae9785c99a28c811264ac8f94526e31c5e49791738cda87f18617c204a70a227c6b8410da2ac5982797233438c28c5054b1ae3dc7507529c6d47f116156669322ce52cd934213254a6a08f1de4744197a254bb)
(br 108
(k 8 31 0x1ee18b57413517124458c21645594a084ca83b8a22e432aea0ab2055150445da121e46c8a865a8a4b420c294612d2194a09150b25142889d4a409794b082ba8979ee5e43ad990f75454121e46c5c8a5b1228cd08092948a8450ea4285c96529643c968a0a868e825c810c29a8c59750752748ea4a11d204710855c429413c2b23a1841c88313e3dc4d84b126102228ba946104b5135041a524d44eac20e2b88210a25d48e82510a104a915a085052a2e22e558cb16a5c4b588714b2057519549427422a8a455410a5594548ad0e24b452d690254d4690d71a632c1a4a50a25845048b8c323638c478212d258485038ccc94aa08cb34243c31cf72362c2b297111e20ca288124a3088e8e22823a8ad26a4545d)
(br 92
(k 7 16 0x24a132718559251d6c594f1ee18e499230bd22e36e7b94f081265431060d622c59ca310a21cc30870c35045189f07f3dca78bd2d22a41896623a3bcba8ad10a53c7b92554408e229153dcac9910624c9752d2514be8b318e0615853533415113f505674bc2cd0f14131651c9f88321e47851a4669845c6b10e29cb591b29e4bd1f)
(k 9 31 0x5845852f00e2759a632c87ac22d425c4bcd310a194558b52a40fa9486225e4a4968b50922148a9860d34a4bd0975a4a293212f09d0711aca28652a4428410fa2b5610ad1a45d87517a2881325e9c6194249461c641896a3a56434c979632862b265843a2a28c38cbd042a5e188a2a3e12e778d750410ea0827541454558d728a4748daea0b513a51414522d2908712648c9d2866b91527e2c28796926406522cd713a24c428b546c4b813c3b95d2a65a43a94713a2949f838a3e4c95926a474d31560e251830854a5216c7784f12e4d45195923a7185494316626c4b8ab126152718752f54b18e0d62a44b8bb14e1d45581594a53f2642d90f31e14cbc82709e514504b30b346c144ab256658c73dc4dc3bca9282236186758e309934c8e88321c34c584d7153644b53bc8d8d658c5e92322a2144b8549461463a89318138c699324754b0bd1de30c2f46b8d36440d61d4991c4c48850b515238d251811a63689e28a4b49b9a131659d990c350c638cb09306b126d68372a648c558691163ac5189b0fa1b4cc8c73dc2b4698439ae1247b8cb10a1d45d0bd087ac20cb2a45e8a331ac892525a4c84cb522522e86d332624be9414bc2746587f0cb34c8a90f1463bca08539ee0ca1dc3487d312504b50ba1962486d18eac821c8f9250724c91d27e174978f70921ae308959a628a4fcbc8d732ccc91b18eba90228234c979a112e28ccc9691d643cc691525a4743a87b9652b247440ac22745d91b18e4a84e93f0a913a94894a8a1141692d2d20a08ee2a44f8591664e88332a174369b52f22ad35027c99274229691810e221e46d8b2d2654d28a73422cc368832f29a85d25ab89752fa254ac86518e66951))))
(br 148
(br 104
(k 9 31 0x3161274f44dc4790e334d3116236518c59de11b28c6585491b19a6988b0d349c9904d9464dc6592748c334438a915728c1022cc9919d1511524e7d829c6c94622c93a960cd1dec597622a49cc706391b11a2cc5387f28c9393d27e34c3ed4b47404f2644f52734c5a4cd0d35444f56b0fb5849592528627ec5869b0e24e8a84c92b2ac30d1d2ae45c11b50ca33bc4bc4291509f49cc712f24a23cb394327e59459847a3e3ec5c8cd0d322c8b8b50fb49c47cc752c6b0710a3454338930fa1a68d8a59991663ecab8ab13622c4b4a711e4c87da6e1154bc7f22e4fc2e4c724e1a65a8bb1b427a1523a8a92954b11a26c9f9de5644386119a19c4985594e23c234bb13e2cc9595b0da1fc8b8fb1a622e5a8b91864184188719a2cc6185f2465ec4783295258ca889f1154bc9b91f0994fc3f8b524e4b4b106d1164bcbd9b70fa6642489f14a2c45485c9263642cca59430a75c45c49b19a4c8258ab9363645485f27649ca78ae29a1b4fb06d1265a815db731c55cb18fe1625d84c99609961c6c85307a15c4f87d9521fc5d946166166958fb04950c3642a8ca27eb789f8d61522c426c573bc3bc299020872a4196ab9412945391e10ab884fd430fe4c845c7f4941945182a54f17c22c518fe1027d851a460fe2b84e15228c6c97f2a62d43f98b24e286b183fa7e29c5993e30a6649198314e4942f896a7a45cb189b24e4ec9a84db1e32d1b20cf7)
(br 108
(k 8 29 0x51435d8b09949c8b8e30cb1aebf893b6e47c638ef2a20612cc7591b10258c31c9312754449ce30a89c617277b0e18eb88d70e312b25cc325a1d69b89b99530e58ca791b08749c959511b74946193f34d2f1371564951d10618654c5988b06b47ca780910a25c5c9ad08211e26c5c9de18671877a7e1ae9387790616135c61a361c65844088731c08735c8b1c62e88f92f12f30ca0845a4a2e41ac4124621ca7892a3a0d621caa96669a9606a504b9584136408528c2a6831052102298210921a42e8c48a213a3e84b996246928408e21172e58b11a24a1f4469522b4106a096a1668e8528850ba234144b5544584aaae214324c419327b86989b1911de3dcb90fa2d45d8c328c12d1463dc8a892952b088511a26e5c92b1de1324d8265615c40ae5caa224a4184d93a40896a3a104ca82916aac88b89d29a13a928a314b22c4684d96a16661851859986718498ba1ae5683bc832ecb1)
(br 88
(k 7 17 0x5191b1ee6688126e3f89722e15729ceb1361c44791d04f2d423c918f713a104148ad2ec4583acb3132036458d716a6183bc8b16620c27cad0cd28c968a50c3116758778e2474b912522a7d89f8b31064b4bf8ef25e3ace3)
(k 9 28 0x618bd1c617b29e56420a5e6983092d1264bc55c7f1f66341c8190827b8368cd28c214264c5943204258650822744f9d65a41de8d92727e25e6992d15a21428c810814547b8e22364fca592d081454c705734a20c8e83919a1d4b489b0e22cc208a313e27456afa1f65584586188b25a49c758f715638c5689316623c4185f0ca4c89f18e2743a8711440c21fd2f1465a44fd9306169449c871ee0c26394a09f29e7b87b94e23c208b31c616f1ac5198619a19a408a209961ca78a18a32ae23c4f90230ebe96913a48c4b89197a2ac334408873169b8bda567787188b47c4b47b9f626e48c3685f2ce14c208871c6654c396b09e5645992b14e3ec929a60e26dc569373423dc4e8a508263b0210a1f63bc75a960d64787f13e17a8a94f1694dc9f8758c714415c4c9ee2863dc928c72f247c348192aa2cccd0a2a3e4fcd324e4bc21c7b8ad17b4bcca96124a0c711caaaa61322f5430bd9321293d04c986204569256042054f0c71d62cccd0cd0993ad2d0f720c2de7ba4638c4fc2cd2f34c6150422a928a50c22f48e8e30bd3bc294f719a25a42892ab217b4b4a293f13e53c5395726e1067b8ef03888e0c41489f2c24bcc31d6106a19252055113714e1fc418418861ee4791f07d38c7d92d0a6a3e6982f93732c514d70479ee1fc779372ac15cbd84c90e17c518b632c458459ae15c4b8bb03d34c7585f0ca13c518e206b32c9d12512f1c47d05723410c698d75e410c2b492af26688505f065264ab0f719a2ec3e8b510a35d2d5c45c43e8ab04a5346b9792b28e8590830874f4518f71042646993f6542f49f98b25a46c4b8a191619ad084b99619a558758a72f632c931661967d83585b24e21c3f9062ec2045e94b0ef334758bb1667b84f823c9927e22c53893b16759a619653c4fa3a0812363bca59720e23e8411062ec2f8b319a518a599114625c698cb1254f569584a9))))
(br 94
(k 4 8 0x13d0fe14a2a4c93f176134a8875)
(br 108
(br 160
(k 9 29 0x1270ef1d6116698c71761a64fc7790e19d2d2b24dc6589aa5e36a1ae8b89953c35ca7869a5ab08f712d296a189f865a4eaa89692f162958851231a63dc958412ae53c21c4c8bb41c9d9372aa584429465d423c2ac1ac8b12e2b452cd30fea28a29ee31c154c11722742744c8ea298c2439570ca564288290b21f44e87518e58c7b830972c083bd4b28c1ee4c8619722b48506b90628c4ed7518638cb114d1452c44d099344605350598d32646897d10631c2ccf712f38c38cb12c64d52701045d515690a69021623a87ba6a2b55103046b8d32654b1461544d89f08f146278210ce0f42d46105d2b4304938b515a268d14b44b4bb49425c554839531a223ca18b329625c1fc812f23bc38cc12644bcc71760fa1de2acd107d07d38cc118626c598c728c25c658830ee554428c21022882a87f6442646905d2b44bc8d0d12c421c588c194626c24d230a327c5992d2aa594ca8ad2e5150e323e26c49d2526e3bcab8d120e2ec52cd314b35c4dccb12d06b4fc4b49f9de5c48b87f19627cc707f29e4ac4c92d146558b598127e2944f91711a2d453cb31173044c87d1967b8839435651d)
(k 9 29 0x26e4ac519912ce53c9f8f70b149c3451f12b22c0ee5296a1f43dc50c4ea1e2ec9b86ba5a9289391f2a68382b44e88d2c49b8812aaa2896852d2d47d7112f5f44ac93aca5d42fa3bc8110f2e46585c9ee27e4ecd314b2ac49d2b4744b48382a67ba5a958838e321cb083f8f745cc084e8c3116588eb07d1422d44b4d10aa1942d45092b2a62a49189d0fa4c85088214431d810d21d65885d182878ae8699521529583d2aaa2831d4329e38cbf95b26e584ba90752c5eca292b1ee2cc6592e2563dc9f945296a885894328a5d8850439422043aac221e9b95315638c992a21d65c8409521021e8658f71662ac850a1274194b509a2962a8408fa0eb264558ba11e38c690a58baa284c8f728c54c9b9070fe182a289d1462a4619621461321dc6588f13c5c8a10fa132418c70b12a41ea5a2ed2516b1c634c9f95522e43c548bb17225a494eb19631d1512b1d63dc65895aa222ea292310a26cba90711e1f48d0992460874fca7850a1e9b9351152ac5992514d52c53579048d3716245c6188319638c559633222ccbca9a3dca891529626eabae21714dc958fa29617632e759624554347559))
(br 84
(k 0 0 0x0)
(br 80
(k 2 1 0x5d8f7)
(br 36
(k 8 41 0xa323a644b0ab22e4c10ab1de6088714330c9593717247ca306749caa93f11e09e3447f0d122c474d70c1074658d311d5a44544090a0ab4b43699a25a7585196b2c24dc368eb0fe4fc2d88f6c44543a8812aa6c4478d310a1883dd1526e0e47193f1722146994d1d6288410a1b32e09322ec0eb1a6104751ee6c49b8e33525549909a6653504ca7a5a86886697238cb115a23a27a9694a0ee2e48f93f0a223c4d8518da1f42693d199164a68711351a45d8b515a295650eb26a205450779a2a889d5043088d)
(k 9 32 0x25a3a95128a26c1c96526a5ac8123aac9910752c41492722a5841de9687f1592f24b49387f16a6a4811ae25a759b113f1467182e93d5d428c5a94b1c602c75b321d61629aa8a28ab493711511e5589383a9d61567b9450374545a87d4944b47b8ab27e8e9321021a4c4927052644b0915069146968b51342c44b48f1c427c1d56b5ac42a5e3bc9910647c390be13c2887b8d249c3688f2d25141aceb0c722a9f8558fe146458b592e0ea4b41d07f27e1ee838fb47428d6508f0ef2145193f5441ac4d8a30b24b4758970d210a3286d0a322c4d08318e3aca69991c630c499451462a87187789fa964c8ab12e9a8779150753dc3f91f1661347d99a09f146a685190e25c3ed152ca10e9a840a2e6544753b11d4fc289691c4b90690e25d82c40e5794b44b4c710a5d4ae93f3125942c40c128cc09021722149195d194589322ac4787b8ce4fc658979a60329393713b31d15023cc1454751370f70ea5c8b223a2ea2c5175645d86985910a5745d8f724e3f8c48f74d45a85291d10a1414b40ab4549f9272043fa3a12d47487ab21829a97221e5a89511521e1fc939621566588d5444b423c990b94748a8b10c44b49e91f08f43c8aad246c2642824d8873161fc6384c94646c9d9ee29c2e4ab13d1625987bae21326196917632c2e46195923e4b4d30ab9153dc698bb1565a57d13d31249c9b8ab18632cae9b12d22ecac8d318e46cc6a9a1828e8a8a6a2345aa4a68824c7b91621461))))))))))
(br 97
(br 119
(br 96
(k 8 32 0x2ac5c88c8a321c638671ae1f4418290ae22c10e8a8fe0fa2e8cd50411e5193b22e35c4913638c4a85c88f11620c5a84d0ae38c5915a232448a72042044509f1e426e9aa9a12f29a408d2112b88b12d21122c54915914626a5c9910b910e2cc4187f50451c5384738c504b52461c634e538ba22a44838c92a822069a8cd4dc28d710eb14629c3f95611e4fc1d4eb25a22d6f1152c41fd4d1411494d49189f31a22428d153449914113d26407d5f489a32265150f22964489a89f31ab494d1410a31f4928eb2de50c9e97129a6249a949544bd)
(k 9 35 0xa51a259c3ca6644cc08a710e33a5183113e4b4408339a248c279590a331c75844a7e4f45349e8448c2848438c71a215c6b8a722e4fc75909106a58af822cb12b57104f9712b24fca58cd50d614a44fc8ba2a1628e8455095d42c448c48d4d2ea51c968872b549050cb928c8184f10e2866689527a19c6895923a1028a93550423a4249a9410ee29c3a88728ca28ab0d22f45a8ba0ad4a44490a11550c13750c7f2ba35d330ad52c2b4eb14943c5a84f10a40c992322520519725b4ac8d70ce5c45ea322542888d1622a24e92319a8a94505ca8219a28d2928aa58554408cd265a5094a96a481254131c4cc8c855515204c893d2c64fc9194518e5259311510a2964fc448312749e8528c2132b888d1152c4918518ba8856654114b52454559044a52504cd0f2688455415743328a8b140c2825c93d28a1c48197516a524ac85d0d2234b884089322e19c288612e22d4bd1153444a54d0a557428ccd0538b92049f8610ce2244dc7f2ba23c558b513a4ca122965045693d18e2e4a29992062c4a89494d52f09d066932275090848994a48d31e1a2be8688ea112348848a21024784ca920a59462ed2907243cb114d2b22045d0ad2f22c5470b108f12931e3aca30ee29cca9121444f87d13a524a39a10b24255108d25221e4bd332069a84c8949624b4b190f28a38c3887f48c52487a3a25226cb18c717627c968831562ccd887d11e5445694550428c265092465e85650314e4542e84109e334848bd16631c8e8bb4640e35343e97d23a27c4e8ad204a096a0812824c89d21525))
(br 107
(k 9 33 0x4f46592f0c0a7a294499232642489189f176a687d0f21712d48b89314a58858a8a2344ea0247c9587112314a9684e8cb4d45688491723e2b54122a4749288b827c990992952f10e24a9192b16714a22cb089f126568809960bb2c5354a42529786595a25e809412865848e92509e4d55109d15a2c42e89494d5c44a54314a2c2a091d26a0b29287d05c5092243c84f282584a193523a494878ce12e658848522523884bb2214d5d44594309ea897920417a4a43c9352ea474409122b42f41e4918932669486995a43c6584ea6a5d48e897a820ce34c6b11b22c1d43584f49423a92a063023f9328c8a084ca022946592a2920f25a87521e4048c92d28e50c4f12e40cb58611022f2525450e211e80869ae225e9b96116b4a413c9b2644989793e13e3e8a29292cc1e45888127431c879295944a5350404974bccb0ab4744bc890cb2344a48c8ab08216c4f89726a2cc3b8791966048e90316225e43d2d2944bc40d411624a85892f22e32c459192e22041fca520647c848589662542d5011568d83ca2a16a096929766c86c86591d294850a289791f2f5192d2544a68d9132474968a59164cc3f88e8a709a18c478b329a8789527a19725ca594921e5888c8871b21b2af91f13e81853887a3a5f4b485a88e94546434ace5d4bc89527a2c47904d88515aa091523a4f48c976075162a48bd1362fa538ad23e5c44a93d46c5f46c9892f2544a48972de17a6395728e27c4dd0323e4b4b589e9031765144ba3625e17aa5a3217640d23404c1)
(br 99
(k 8 24 0x8147c4294350421e60a921a49f88f1412f44689291f2c21448b92d2b428647c8115a948a194a2869a82e4a3094972429710fa23e4e84e91a11e584a595b08e47ca51154ac948612ea624b89a22544e94522a4d4d09492324482991f0a562cad87d26a47428c7746c13a3a9094940ee689561725a8094b92f425a9794d26a2543c95d10a569a615a8084d4a085397a1d4598599b26089d19a02ccd93051d25e1c48511a184c092908a972184528892ea5697106695a8489a8304bd43c21cad252514a0a02718358969592945a96911207946c92835af6948cd10e254a385d12f1a423c8d0d1524b882952f2368088ca6a2f48e847c8114b4742248511e1a4808bd30410112e4794113e24c2995b15650c59a5e21c2e86911a252928bd424eb)
(br 135
(k 9 30 0x7d91f3044e86c8c1264364a512a2d44bcbd0b9424304ad12f0ca808cd0305190ea295371374044046706b1f6294a690242440cb928c1824bc990a513a4dccb27a528692d25c4710c25349291523a26ca888d1021824bcd910121c4489519a2864048f9460a30572944a88932ca3a120cb30446d0123e5e8418b31b2254a89d61191464c90a206304518852125c80ca5998226c4a88922a5545c91b1013acb10ac8ba1322e495a1245c8f95109928c4bd3510a4548e9f64b8569490b314a2065ecb088110a2e52f11b48c2f6919c647d3d0b10d15c4609594b44b49bb0629aa884b91f182294fb08d9622643090130222c7589710a52c8197d22e594d90b30a49b2304408230e260c4e903112588a3972102848ad24628c2c5714945642946c885146a69a615a2e46c82953712638c9f9331a6184389321329691b24a5c48fa3224a2648d02c4d9565150b51031963ec7193222c4b9151031e44548117228c46cb12f48f0a48cb56432d350a347426e8199323623cc10a525c8a8cd0a521456821c4747919a4d4bc98218438c8e92a0ce9789b94627456860a3634c205810815446588f1653025288da3e2c2b8852a128c89a91d2a24681c63c8cb3048d98127a18425cb92f452c599552d60f43093b11e4cc4a92f08f40c40c598970a223c568792746886594a27a5e89da3647c27c8f9d64b4668d34041c66097d09226e51838d014d45683d1024548e8b924a544528fb2c4a7)
(k 9 32 0x15d23d2f1a22cc25a9b9462e4264b79f61465d8669012b4172a08d912f28a8092d0bd4946691d232818979c621440d3f0eb14151459d192021d6968971f66083acb39014d4ba88d27a4244b52f1a649446ca51351d65944f8b3a5e4ad2912913540cb1052a527d892a3a5382647713d26e26e258589c64795b0e30fc4242f15717c3046712526c11e81a36132aa871a5208db1e479552ae56c9796f23e8084791f2aa26caf94b20c4fd132562124948f26e5bc2b8e32d40813648f2ac2d88310e206aa8931362744a8cd0f22128d85a91224a40c7d22a2025e859d2f3044a51912923226c6089e96a5553f32c5845e9712025048f8c119a4548d8b913f2c44596317652c97a8610911e16c4a9d62acac8bb20620c8c88f92d22a929012660ac92d4bcaa90140c4a8c10b6334459332de2ecb3a6e2ae3049b10908e56c6087d2aa2f4b3996196a189f8529968993e1826885294b0979326046095b40c8d8658c265440d892fa5c46688515a4549688089727e0b665a6a2024684b94527e1ac8a865a125e84bd032e41fd1d0e3494215291030d65886591b344294bb1672b21acaa89f13f4a4eb12f47ca713f15727e5749a8c094a144308953645888527a16f494a5a2a12e162a093f3045685d94e474968d13ed17)))))
(br 94
(br 128
(k 9 30 0x25e25e2ae9389794614ab094e26c5689f10f2cce312f50c998878cb2ea4cc9f8ad4ac10f38cc111ea989e97627a584ab0ab25c5250729a20e919410ab13d23c4f8a323269827641ccb4f4759752964dc4652f1564cc5f4b5a4e40c23c4b90f34c23c83a9a14a5da361464bc919192a652c43853a4e11e699414245851313747c2ac978e32464d49b94d28625c388d34a4264264b52d227c4d8bb2ea53425c690cb2a42a44fa261525587f1165044f47192228409e878e213e5a4c10ae9968c88d853a5e56850c25c9f10624c9986727e658a71364dc8f87f1163585396241ca5a2e11944c9494d30259c5388b0c2196a494b13528652c27d2915a718ae8d25d429265a82196b4825ea094932c5295d14e4a4308bb11619c4d84b42447ca09d61c64fc759330a25d43496929a5c4c114941c294478658972d429507182196558184a51d44bd2914e9e89790f2662b41f4718751362996b14a29c2488b07a1c45d92928c20eb49091462b4a131c12346c8f1272c24cc818a3ac654c9191712250c4187f2ba4cc8f1271a654c9b9232662d44ca9e132a68459332c22cc538ea4ed1b0a70fe21cc112726e35843860a9e50c999232be49ca90c12853d0e22528f82453d12e24c528a91426244596922e4ec3596f23e4d507048c872b61a635a361c4608932862cc21d3b13b45c4f5330488bb11625caf96b2ae2e8c11669395108750425c5289322e5349d9691422a443a0e10e9a859a3210e53d6f59c47c948cb1222acaf8c71042665aca98b32ba21d7d2064eca385d89b1665752317d49c8b91f099504499352c44a49f11b13718248c93a7a5448ca1e0672ac4a48d99618e49858a1e12632c9702e926a184990e129264b34bcd7)
(br 132
(k 9 27 0x4b84b18e4dca793b28e48c409270ba3ec3bd132a21d44893e0ea598978d660431d1b27a11e49847a064543084795225cd311b20c3bd4b0358a13bca88a9206504309272864d9170fb29c3bcab0911321023e991191156128548911e411e9e9152ca1f44494218e29c2a4ab1421e4670821222243f96b2ce6446389f2e2288538c2544a084b82acd321e1dc9115231c1d4a109f3ec308a70729784ca862cc1fc55a46091204a085d13e2ac639266b852c9324622445859a1e27c3f91528645c539133ac1224b88328626c948a911647c3f91322e09b4a4da8a1a2a6381ae8aa5e6a4be9a1116535410d304521d670ab0891ad511a143c25c790612cc4f8a89421525395a09124a638670c72844c89f21e2ac2b84a4ab3ac548358a12a2604a78992962a4418b321e46cd302e98e7d84f95a18e1d5430fe29ca304951324646ca108217443861282142519761ae2443f8512e208745c8f09115629434887062104289a125263863b0248c5381569e8be89b14a54ac21251f48909118112e4490e24a585a10b24648113d15724e40d2f54410e24c6b9512462ac4c9224f8232454c713621c9101d1fc18c4c84909e15c3f89335c919512521562d46390222e308bb50414a488c4a7a2924f54d0912a4248ad0812642098143c02687931c9ba7612c9113621ca79810ae4a4818bb0fe23ca88a71252a4a305f48bb564649292b0c723c912f616c26d812c618e998638c2122699291462ec5489913d49c9195144ccb)
(br 80
(k 0 0 0x0)
(br 140
(k 9 26 0x4d8a652cd710622c5c4b50fa07132d170449ee8186592543c2049789321c8f88f849a5e6989789310e53823cf72ec32da10cb15634ca292f2e28983589325e524558832266848e8a73bc29c2052f2267185d9250813bc684478911564f8a72925184d8cb2264bcae90323e43c24c1361acf70da6590227c1c4e312929c208a3072144128358e311628c4988113e488a0a2a1292260943c9c65844b8ad16a14448839112778a09292cc990ea0a0a4a6994313627c4191b23e40c4c8ab1662367786389938c264a72e457413c4c99625c1aca30929ee8a84958b2ac50d2b0fa22c4184392f38c4fc71ace2ca15f31d5d19653838d0f1493dca90b513325e22ca714620c438ab27653c4ba960753dc448930fa59c878a740c31d1f0934cc8d9451025749294113e7b8818931ac4bc6590e0675ac6448f09e16c3686b59c4d46504d04ac684b8820f724c9291d25e3c82649309329d4b0631d41e48308922cd70cb22a598ae8c59252922651514e46c5048b8990bab08392da4d4b489a9122cea284d31a7781f4a289b0625741493f0ca12499917276a088b14e27c208791120f72ac47b121448f9761455f4b098d2da4fca588aa662d44589923a899820b0913304811a632c5a94328e0fa2c8658499c622c4f8ba191204ad0720c40439c65189315a6842889f304a194717634c7112516a2e48f87d0b5594458d72e234c910c1104528474c12964bc529431226543057d0a24a46997122551)
(br 168
(k 5 20 0x11e21d2926a2925988d21e29c4928e24c2248112938c3e8a50b22e44a4eb07234c488cb)
(k 9 29 0x8f1492acb08e305921c6384909917421c9a8ca2ec11e4c8da0cb1a42294712645c0c8592c222cda8ea1325245d88f6242ec7115a1f41f456aca322ae858a8a11e35c999272961e4a692f1d62647185daf644c2e8970612cc698ab14e0b516620c8f0a0afe11d2523c8f98f24e5d83f8c245c538918a92ac9a8929320e22646b89f14e4984b8934bc4fc999f615a458b912738c2cceb0bb0791769285997224a388b525e22c538e31f647ca32c46388992f32c5284b84984d99625c568e31565486b8cb14a22ca703099649c758b31a69f8538b9176778af98e0fe5186586518e38c9293527e4f81accb0fa4fc2a51b18e4948f0bb29656c7d93f1a632c52cd718eb48a1a82175614a407525e5c4c8982554b486d11a1a54112903ca525a444a4a11e7d8a722e24c4c8b91d65893d1895742c5a1024982b08b096b18423cb48ad2264bce08592ea5749e96117218830aca1962243487d2a409323c494a34a44a44914148c758499962243dc991a62e4638928ba5749e8e20932a4390519522523625a454a4a4fc9792721e3dc75962023ca91c5292e21d49314e25248cba91325e0e42e8931f41e4b91121848395d27abe8510ab51c48a2a25218ec091b13241c3dccb3b24d453852c7b88b1463bd290cb44cd490722a15a3025198e515610539c61a5710c72e24487b871ae2cc831ca1a528e83dc8fa52252778790d21dc38c870c66a4604c749411e658fb352664b888b20e29c639152ac28cb1054a5229ceb0a2a364bc558390ad224584992860ad4a48d96232cba8b08f2065584638b514e2c43b8cb0d215244a7a097196948712963bc8792f27a9a88da3a41c1ee1c43f85b0f220c458539d6152a28c712e505290d25d4ae864455a52cc9a13b24543aa4a252d48290b26b85a89713220c6588b27e47ca087f1d644c519a624481))))))
(br 64
(br 104
(k 7 29 0x7508f454479d64f55112a1746692908f45c23cb10eb46c3389911707f29ca899608f13e448991f46c8196ac98927a334a59151d646cce97920e2383ea5263849d1718e8486392921245c4c9511513ac5912f2264f4958a720e4548494b10723c6b10940c2065bc28c5292327a29c4987f12a2c48f0b945441d7918e758b3a522523591b1294243047d3bc424a11290a33645a8b11723348488b22a5446092f3ecab10a47c878f7)
(k 9 40 0xa69b21b29a91d25a608390f21a4ac87712a0a4448a7252284474b92360fe40c338f71d656832c47a3232cc5877af238c23d2d504348a91120833bd351131ee4b8a0a2a196b884dc5a91e2a4449151c6b2823d410d64f87b88f29cc10eb46c3dcfb29a14e32ca691b0fa3ec778e3474698d70cb27416a4cc3f8851163ac5195238ca88a71de21d29094a2e3ac698d723629ca8a4e2541126095a0979171de2245385f2a25349991e608870ef38c8e9790d646c7d9292e44a47b87f13240cac8912a222c7d8609d6164698949c6668478d716a22c4a95115a0912d5410fe29cbc9251f63ac34ccd17228c77a1209a23d0709311226c3f8a08d64747d93d0d242425c7509a604a6856a522546689d31c5086b9621820a61143590914126411e7b8d24a44193308f26c2a8438be2064f89798e6586386b1828e863a360478994a48e9353dc4a88b29627cd708b91e7584b9c61060a310e7591e2144d8770d62a44e91b212474948951ae778979420479de088f726a5884a4779670fe44c2f817c8f1064cd173acbc8a113e21c45d3523a2c4358159f646cb90a117225e5a89934cd92ac0a315a559612aa50c7d8e328222c4d8d31b20a42c8eb23e3bd2918e19a848a10a69564795114e214389072341811410d92648f07d58444d2d13a2324895132c9a9090be29cab0a72143f8a327e47c878ef18e28414135c9e92d25640c8b91314e2c284865aa219c3f8fb1463ac718ef10931c50956978710c72b42a2659610e24fc5190f23e31c77a3a01a96a22c2d85f1f65589b23e43c3889915a31c5397212c2b89f28641ca5))
(br 85
(br 119
(k 8 30 0x2e8a324659ca386d26a27411c8708226c488b90fa1ac6386394a688ad1420b12ec3a96125e26e28cd11222365085698e1a2358508c7494d9052a5e31c5696a2361ac3ea3a2822e4850b92642b4e308f18e5986c951132495190eb16248c968a902752c8d9711a225c638bb04384392217c750da2643f81907a1a44f84f87f2ec0549711331d3528a2ce9e8ab8bb05d25c6887f18e23d410b128248d153044545d8a09821a44b8ad10a1a24c88d14a31c91a0e16222a494d9142424d7)
(br 151
(k 8 29 0x2b431c8d0fe3448d08d494969152a24248c849a521a2ac88499a2545a8c107511a7b8468469ae548468c129ccb0ce3ac4a440494a82428508cd282212468d116a2e4a30cb48c2cc7b91e02c869897224b08ea1a4668b94d454a0e08187d18c4b99659c7d8a311e48c1967b9260ee5a83196628424ceb1720a935c6c8a10d72cc5a8b934c67c23cc141c29c8186993e20e759a22b2425131591ee9493225a12d364939175042cca710946c5488c91208514e4dc3e8ad31c5a89911e52c33a02212a88a11d604f31cd10c71a63f88ba0604f32ca31f620232d0704c92d1f6a08a927a3ac3f8a13dc41cb929435c8b9151724ac598d91ee4949486b0ee29c7d96216224e8192522a55c549411d628c698b91b2464e3)
(br 79
(k 8 24 0x125162494d122e364b191314e4048c90908f40c32ce3564495290469a21382e9ee24a598d30c10d2364848aca524045098e16130483a4e1626b85895a0cd32c548a108c932ab82729a544254d90d12c4538669ae1625688e91a2c28089294111625c7b91d0d144c6ba0e24a84a8e1722c4698c1176182638809191823645489910135c8e90332c18e898871f6226658d71763347ba0e2823dc7d87ba6653c819469a8668f708e3ec508b32521f6404c10cd35c698d921238d23)
(k 9 31 0x2520d71ee528b519a14a54a9e0fc5051d15f234cb0d741c508bb1a22e4588589171f638c918eb20e608ab8f71ae34cc983f060a9e294b1959126514369092524049b92e35c9991b0d6278d305296a46cb088d13a334848ee19a1f8d132c83b5e1ae14a2d45d8b912946c508d11620ea60a9e14a8382f91ac7881849cf723644c48a9e2c4718a11163ac5c8d30ce05f166a798241c6893216732c1328d8cb2521823e9750cb4948c93753c32ce30d63ec5d88c90a09aa02659ae162304f715941ca71271ae24e1413dc4048488b1326b8b91623ac265251a245c7187b9422ec29cc113c32c7d0d73ed4f1250be46ca393717624c7d9670fa34c7183f0bc32c46c96a02305075fc1961a6669ae282838a11163ac5a88b95128e3ac509ee20e1f8b10529ee5c8bb1a20873dc8398219671ade0ce1a62e88d20e638282438c7202464358e32522f94618e0d2948991461ae5886d17222c608a71061ac405072b442426a899230ce938b51d62ec508b90564c711332c8ca3a6086587525c32cad09498e668690cb2645284488710144c668b90d13ed070cb1d62cd4f20610144c838b334c41c7d8469291523048c90932c6b0eb2c429440507212514948b124653c8189953459c41cc71f61f6aba2e1823445fc438a926e659031722ec698d921246458a3612e5180c14746332c465130a0945266464cb56450515063274568a917f33417f32ca8ac2534ab84d2362b53509b0fa334568a96045085051d31c32c8d0511529492317229458831a0e7b85fccb182534b78a338c7f0a504c88928a4dc5daca454969252e2524a71d62b48c8d914224c918494a396217613265a0228449824cbb2b41d5092326b8a0a96236598b912916268865a26172ac8a3068962454529251723ed07058a0e6085048503aa322249e9512444591515246c518ad1623ac504c10b12ec509073dc8f))))
(k 9 41 0x23c9f50ca791327e4ac5089789492d344af9511164d44f84f92f28c6088723a1a29296625c20c8d8ee2522e47108f45c718ad0b91461dc4c99a04b8c66c87125e2b49e88ba521dc6889493e2d45141b25a88b292224a093e928c10d91373447514325c9f84595a266288af87e1a29e8b5a3620cbb22e44c2ec609d618c9192f14a4789499a1664e85049983f27644c9583922e51c9e89f2ec365351a25c846cb90793443b9350b925c7592325e3345a9261b2718122a09152aa56c9e95329a24c5293f2764d48d96633468868a5243823c32a1d4c15244195529a4f44589726a2b4469130ba46cb313a51c498b5252344669320d926e3ac8a8f72362a44589928c248770d621c59a3a778609251030b31766c859a961e4448a913a4f4758b914b4a42653f16a77825a362064bcd10a324c49d1d0a34b48ba3e08f2661dc4389d2ae2e5410ad11e6c8d125e7d834460a6a25c3b9272be4ecad91f2564fc8a95525e5443452d28a4f48e95d2663ec5684c9462d466a1e0aa83aa5e6687f0d63dc338a516a948fb11e53830e4b4e30e34d50f24e4a49994112f45c5a8bb0689d64cd4d40411b5aca38a52464d48097618c8e8a7014c6310e1de4d91b1d6248a910629c4b8b504b1de63c8b88323d2913e4bc0950e2a089ea024d84b86546c23ca09d624a7d83294e11e5d89696627a5244954114e248a4a2a28240535026d473645144b5448e98217612a609261323644793a6b8364d70a298228cb78f71a218c8f0bb274a991d1252e49e828cd11b2174b78992a6565150a89590bb5bc978494b45f5270c11fca58971594542e51d0d13dc4e93d2a67d816aa29b2504a48a929625cbe88b1465bca989d27a474eb0a333410e688ef1ee334a294b2a625d3505da2e3446693713222cac8a34041b23445c94527a54c8b93f5349a94b19a25c75a3629d07)))))))
(br 103
(br 139
(br 101
(br 108
(k 8 28 0x15648ca2a4e464265352de274538b388f12a4b48c87d08e50c255612945d8af07508a1444d48d0ba24c428ab0d22ec4a8ad2fc4952103e96511662c4890224e2828c8558d2529350a52b43885516726223c4585f0fa50c8d1332bc2b4bf3dc2425848487d08e3dca50ab2fca289914529c578bb1452d55910326259d1d0a50f74d43887910a1f4a18c316a2fc5d8af23a898b388f1410d251446a8628a958af1312ac8e9232dc1165b8bb41c1160ae27d4343c2784b0ee11a4b92b29e4ec568ab11e2dc218bb24644d3705283596e49d4b2622ac4f89115e2543c92f079274295211214745d8ad35c0e22049913a5b85523a464899ee18c6893511a143264af0992142bc5b94d2561e44994a56c23d330b509920c6893515e274ab13e29c1a4bf0249ee2acad1334246192322a2ed29)
(k 9 32 0x27629a40c6b88b14e2bc38c22d031ae1e4ad92b2261c644d9115e4c89f15a45494a4e604b88550c614a4d8939122c24bcac84187196a30c2d41c62dd4123c20cc30f23085a91629c4f81d4912ac294d715e26c1d43908f2f41858d171224184ad1452de13cad96114355c249590f24bc3dd2727e4b410d3315e5a46ba524c8bb46410938c8a9a11362249e94d3125a453935244244d71293dc248528ae2145b8af09b169244ab0571e44a4b523c5b85a92e12e8984924616a9385b26a1b45e88b1361c64889392340c4689f14e252568a198611a11a4891529a5587b9031f427a459ae2064285b8f715a579320c32944884597a52c7b8bf10a2dc568af1ae87a0207928a2dc50d412648a93d10259c2655925235c294bf12a2349d028293a121e49d9672e226c6b92511943c1a54d2d22bc9a92f12a3dc4691d28648a620a517a4490f2665048e85e9270f24c4979152824749989510a274e34842bc468811768389387b87b94a27c61a86252c496d1292dc9a91d22a25423c4e8ab2524c8234f744c838949760472644692207b9295644494a475211035a4286908592628789a8991e443cb3903424d1))
(br 131
(k 7 16 0x1352669e8aca4247492863a6a212338b3a5a89842a8222c44c998bd1214d46885796e1e44c9632869188e9b2246242b3aae1b29d84853d2845b85ea428489d1214d468890962494425150d14b48e8494b15044544cd212124b477925143534a28b114123cd90a51214d48e9411625597628a16211a80909246a08a5a6a2b29e92525a47503)
(br 91
(k 7 32 0x3e93217c9d93113624e26469126132558c72962bc45848423cb1296ac8bf0e224c2c4458934a4f70a195738c2cad29184f2ce5645f8631264bca589715e584908bb1164dc639010be1dc5387d23e274479433644045a4b135c48c809310e24b4908d71768c84ac9f8c715e22c49a7a52c5d84f19a48c5f92f1ae848284f724226c5881ace3424458d7286408a58479ee6890f)
(k 9 37 0x81a4a264d92124c49090126e4a477840ca191e2341c84092251c9a85f2c43e823d0325423cd10ab2744943bcb156c454979422065284794e08d2ac5a89d14a5f894899334464bd07b956918909272324d89290a0b1a5e558f72bc162898a70e210aa188b26a2943e8cd17a4c48f93717e9d84ca6611e2fc9312524e3445e9410e24c4a18ef1369588998e12540c808af12f4d4a18c7136214c305a9194049f94d23e2029492b1194cc13280a8626c969151162029892118e2844290938c40c93889252162898f72464d48c91d2ec40c55899202214999092566b81014ac9d9860fe4589f90625e6b8af29a4c8a1099344b488ca124c49189b24287844893913424b291525a1623dc3c89d12630c719011022f4b897f3125a5310a6a629a840509584284ef16719144c2c9a12fa5a48a9091354045fd312e2226b093323e35d2917110f5a521026cb11420b15a5751267194b25648c308d91332ec368af16a1c64c86389d1024ec318bf26e5a426d211de8986c8991121ee949232764ac4d88118e43c830ef22620287986a184049a9263646384c9361065e8809862ac84a32141404848791de2c438d291410ab4a4848af49c4a5311092023dc89a322822c49492b3652f2b42b207f23c409b20bd494990b6262464ab40c94850cad4ac5a45a4d9352624a1050cd917a29c4693140c939162069985d90a1622849b06b13226c579a20bb20cef11930c4ec91a420bb23c9489f282264a593b186808458ad05295a61a1e1de84814149c8a9564d49890140ca592b10a4ccad8f70bf1c48f8ef4bc2b4808890fe17491881352534bd92726a5644c89589b11694898a123bc4bd1938d57))))
(br 145
(br 131
(k 9 30 0x90899858ada4e94d2baa088fa8a29a96858a6e14526ea09222a65287911228428c659030a13445f8cd1765742c94314a5b4a6890a8a4b559028a68962c48a116e574ac8bf0ba2ce9291f29a2b53509d0ba9b2908bb28a3129a91f25a4bc4893729a9e85249d594485390a324e4c88d102274be8cd332525351794b49b945099135484589425d4568850595342426894728a5943e95d2ea2b4818cd10a5358b27a1429284c9221a44d8d72ac2c49c828c9e9272c4ba8611332b4388852264e45a8ac94a908d3132244b291e0529224e85aa8a4dc479790f21322d4528d919a124c889d284284ac91214a244810a10625a12854d4942ec2056534490a1215927249cc6861092524978515655042b521141195091624f49a97a2822ca4e44e5531414dcbe91e194565950a1a6e35cb394b524d298d1390aa2b4be8cd5b42dca5949146334658bb17e084348a08caae8a093925e2dc3c8d909215c65aea09923c5a89117e2bc2646914a9e8508a08b71ee4dc9e87f10a4c84c95f136244a50a094a28484a4e5585d5412065885889c88930255a5a26e4e455a420d11420a10a4a51ee52c5349119f0fc5cd2d189484ab0e20fe568790aa0b72655d0c29aa021562822d42b8bb2b211c8190f14154c22521099284c69a22f458844afa1a428479136136a189114129a55c53d6524e4f4659b22a659d491ae47d1d)
(br 129
(k 8 28 0x1de688a313a214848812ac668612621c4569662ac6594725e2fc9397b1274246b96d1273bc6891f25a24a988bea3a4e5410929323445d91e23229e59c36453d2f49c9e8ef28e3dcab25a528978928978cb3657d25a3349ca6a0d94bc9c8690a655c408af21223c5a94224a49c49ca59de2bc5f84797635d530872722fc9797a09d494a09353622fc364988b1ace51c5f55717eac8a98e24b4b69270d91325696212f09917e2be65845a6a4ec2c4ad49c23d531463dc20d2b12f1dcab28e47c5e8871ae55d0112f212404a995b1ae47c4092d1274d459cab8f728e564bd9732b64ac8f8d74c4204710ab202698af8f70674d52512531625ea992d3bc0ce1327b9561dc4393f2ae51cad8d723e9ca9a12f2b446469a723345f89c9ae4f4968a0a4a2827b8ef1624d4535270938b129a22c9e932102929b21622645d9a229653ca696d24e254979352722fc9e9712924b49888c94b4246888d32d45)
(br 135
(k 7 18 0x13a1862b23645a93a90890a9213a4286c95a2b26584e9215142de9aaca09d6245b87129224a56a6214556509020525424bd23a03ca6226545534808cb4045f8cd2b2204528b127a4bc2f51528a4b48e8808b14c442525242214e3)
(br 101
(k 6 22 0x9b16e808b24d48c88511611922c8f1271e4404479122263e84f501282a19c62022f45291519c424939412042453326217a908bb1464746c8d1)
(br 142
(k 5 19 0x1b25a942928b323e1f43094f0e2156978e328689949122504688a1a3255ca6931)
(br 107
(k 6 23 0x1255243c96d27a574ba9652f22449c9012322aca52861c4928ad2b6274468812562f461a5e242a99352622141428a86715e1c4b89352322645a9652ae30c5d89d15a6c8b728a5348f909)
(k 9 32 0xd325a3425644d8bd19a6442bc2650919a454ac85695a9baf68987510e49cd3404af88091a9c869a6a132a484a91315a2cd191015c40d30a153499266224e317e23c4587d17638830d4d28c2269c93f29e574a688d25a2028a94928a24e4fc5b13a4cc156509a623d2f07191523255d092045ec59ccd13a22ca688f28a2d44544794525a2344d94d25422cb327a13c5fa82093a024552f14d424910a325e90856a6215a1c6132568370ca15d0112b4bc2768c93d25a13c5fa824c42b52111628d430699c6274a993322a4dcb591910e55ca1895a5e23c458bb47c2444a4244e32325645e94b2664fd0910255c9b9432824d4519314940fe22d011a62b4850978cd1461329c89d454468a526a2829491f10a50c4594d2627785985a84d53916653ca58ef27e50ca29152a6274489324a426c7112f2145d8809451763e894a4a899092ae534d908aa5e1293bd252965349991f15e2ec45957262404b11090a11fc3694513a4b4949251023345a8a30b3364529352622c445484a4215ea6884a3e22a2d44e94b212484a295716626c518d9464458bb2dc2ce2522ad1552c3b93711e47ca293328e4fc939a21465145a96525624a13659943041a4a3f8590d22545651319a52c9d87910a8a9352ea051a2a4ac3c88f4a45f8950fe4cca28cd17a9c88a8bd2ae594ae97916e2d49c95a16623cab09c9322ac40a3228616a898ab24c4a45152553444c2cd4124415a948792921a4559711124e48c97609aa7221458925364a11414bc2ec9c9492e2514408ab17a5d4309572824cc978b72329088b2621162724852904a4a350c5b9a216e5a858aba272a0851a2a56c12926d4324e57c3b8bf2624d5370a31762146525e1391464c87f11e2fc5d89119a2dcae8b52824a45895616a2acad09925a2b54d404f7)))))))
(br 142
(k 9 30 0x2d4990619391965294929e132a08892a22324892729a7184ed4922668832ce30ae345250518990a523432c8916a18c8ca0607f2a281af24b49a89b0cb49c28cef1032cc9b8d31ae55851d0321e8f85286517a4e4f70ab196908a397d2b24bd150f71162d4388bb312584a18c317a0ba718391262949391f2724846b8d31962c28ca5221e21e8998e1621c4b49390ce534264d124a1a4a38a5206508658c71a25b84e440c8926e156a0855ade20ca49792c64ec2ad6123e50c28c1f4bb31c28c3910354c2ec793441d4d30d22064ac9917a0af40c488a50d21e45d93b0e22dcb489b1ae47ca19621424944382b94a194d08b10f22fc5e86716a34c3085599626c348710cb264b489144d070b7266428519ee4dc77999122898a3b1226abe93f12555c55d2b29a196938558a635c8f89b9a619634c9393b28e3164ca0e132a18558bf14e0ac956c5996524578ac98634c599272424c4a187d1ae47c52d074bc564328b12428784c84ba2616a6594112f5349895b13324e9593b1ae338226599a63dc44ccb10330c40d531ae14a7787d28647c8790717e4285893720e50c3bc81a728a89093f24e55ca6883a865e4988b318635c30d0f12563c2aca09212a249cab98929aa3851d071468a82d50718649ca393b4e40ab4e5133dc44c6711324ca9ade2fa3888394317e21c4b8b13265ccb188314647c328bb1de24c598f72dc226779270c21a24b49e96927626c4f86141c4588394e524989410a21743445394112255c9894a1a2a68f721e10756487947092164328850c2114a4931282145250891a46198e1a63dc428cb16e55c9891f24e35ca692f4a42444a4cb464d9)
(br 148
(k 9 35 0x518990e34944eccd2f62cc5d9652562fc9ea3e29a515410f245427a8f94d27e2cc47abe2823f8849361126b88aa6614d3bd27262176534d906693d4256105895aa184ad15344428276848c727e56c34d4b07d4c4719de2125994312b2c457869a4e1126b8495094cc364718e21a2428358c30964cc558d723d2f0a4a2a344c29272b2584428b517a2944493d272515210b115a2644794710a1f41c87927224c409ee15e659350778813222cc4e97d2825952f2562966593b28635c989514641ee0ca658692c25049da322ac9093917629c6887b96230ca68d32128084c90916a27c3c89a92e1325188f1022124d9510c32c4425250831464d49b87f25e9984c9274644d49398e1091452644382e96a1e5011b2112a88669461012646c8a513a2022644e89f2b4711330ad4e52112728e584810d910951cb8a4a5e419a4c9250c2114349272a224a6ca322b2534a184c83588f425710d95445f92b4bcd309920259834d391462fc3e9371023344384f97b29a50cb192125c93869a962cc1acc791e13e5d9531265ac58a3e2a213e408a327a3642ec5192b14a51cbc9622a22c48aa5e14729658a661152b52703093230ca98c725e2ec4bd270a2544bc9435849689286146411a6ca72286909de0c710e20c4f8971622ec5f88d256519a215a34c4c8a51c64b4a68cd1962248505a8a532c558234cb5ac28d1508a8b32c5250cb54450cbd0cb51c2ac6c87d2e22644991e2be28c9f0d12145942254329a568929b132232ca68d22cab089a93d2c290892815c991262ec959a29c85e89f05f28ca28b115a33432cb54042ca658ad2c25ac518b10ef2f48a92b4ec50c4f9252a21a51909913914a688b116a1566caa67ba2623e2043f95b24250c6587b8cb404638979a21625d88a9364dc38c848d13bc454d90d129a494bc9212ce23c599191ee2d4ab08134c46490a4e35cb7)
(br 88
(k 7 26 0x4c456855a0e4545988a91e2dc4c88aa8211e2ac5293f29a4b44494928a4d45b8f740441c8a97126a1c45b88f08943d2114149c2aca0921115265330989461129086924e27c4c8772762ac478b7282718c490747c4942a24cca292d1c623c895644886122a2cc568990f249d13135132929412762ccb296d2561c4a1a2a53456877a621468f8d726e5bc5792d0a9a06839272924847b840a1e2dcd9)
(br 94
(k 8 29 0x4f54926e31c44d192b228444c8ca725343488798680880ae2232a893313918443c8c92b0b21243488ca72534ae95118e4cc838e2232a0880a3e0d238ca089119630c4ac4795918e8c9472a28a8a49592c2234a088f19413924e898a11ae2448f897404568c711e4f4998ef1ee40c838d32241242444489723243caf8b71ae5247b91f20e2cc65a029d82ea4a08941c2bc479c6908909391e4a28ac91920428487a6222611328c12b084b194f27625d6734c9381096e2ce10e508ae2ce349020ad5849b99620698889889a068f825c5f8a72043594711227c4549328a41c938b73bc28c0c45289912e16a488b5b162d6bd8b7126206808d632c3f91e0a344c5790f24e1dc538ad16e4049993b31c6b81748911e2b42894914611e28d613221045794120231c90879262618659010c654c4688f0c329c698af09731c204a30991e4650af2cd09)
(br 113
(k 6 28 0x2a249c9a97d13953cb197127e26a81880a5a34cae84ca7a534a293311a898079264a519a808acb1a4b4a49452a22b4469332ba2c23088529a878ef22a49440931119244a08b709d47c40521)
(br 154
(k 8 38 0x62c664579565aca297d2be4dcae8810f234c5fa0e274388611011a258cbd8612ba4fc4995328a2044e93225c66a2629c56889a4a52c4e52b2864645b84c9661664946c9273dc14e83933484988839ae09110e6c9130f241c8c94d19a1c4448a18b3264568a12a613a5186b13331c32d0112b1422245195126229c80926202a288c8899b24086c89924e4cca89a62a613a68a42878639191324ac668f716e4c4a59213bc05b25c4dd4b09e2cc3084e87123298868a4254ca28c70cb4050f10f2b4558ef272334c313920e8f88094309d2cc8387d23e504668a11594c503)
(k 9 35 0x92a2641c5b98d2ca24a8785ba026c43c97b0274e5591095b4a189105ba022c269a262fc5393b266142818a318616e388911a232c599672e25285290f50c44c838cd2e250c28a4a9e8848aca72a886458b2de5444f93f29654c6390f13d34ca1a4e0991464942a879284285071a2968809071961946694321e274404b745443c69a922a68f8638b78c3594a58aca6e54c568ab11e5d49c91f4c428640450ada41c69a4221e6b80b59968794a574a586ca4a41c9688f5648a88aa064cc939ee14a2dc4b8f72b66344e93d18e514969491131666c921262544ef05f91320e32c6191f1ae40d3d0fa644b88ad1ee224a195102dd0f5843f8899422c2838cd2964ac42850a4a2128a8929ee05aa4a4c8c325a454ef109544425210521644b4838c719a174929122266884ca861a298ab22424690210718628c6595f4242345a9451130b34ed090c28788f0972ac428cd1de13d202b9a72202688969ee0cb4f44c93b18911aa28b99454e46ca062be4f4c59032024dd1f0b8a8a4dcb08ab1965647b9431dea5896a920ef4244794f272344235031563dd3108994a41c584992a61569c94928e2dc59d3b2962128794528627244ca4a5a9384f49ba0243d2b0c715e2645993d0ea2d42658d0d321e47ca19b22124acb7109524285314954d14b0d914a2fc6685596a22a4e8294584811665b5090c64c4a395911a65a065bc34cc706b50c3bd2d28a4dc2c24ca4a56c9586c90347c7b82451516649c6c959344a485292b196908d716709928a49447939146524ac9470ab4b428cd940c778d724226649846a2a2dc9b8c713334c34c484cb4ac242454d950c11e69a3e83832d1510347c4dcd114a31ca49431ae484c350459c9984c909202b282654332c4058b0d94c4294d70f221244850d1330c2647ba2a1964250f1091962d4a18bf18e2cc5b88f07a4041324845b94124a849de4546684c9ee4c55909747d19)))))))))
(br 139
(br 97
(br 125
(br 108
(br 56
(k 5 10 0x1234c44a52512932c40827a424b42653510a2525c96d)
(br 161
(k 6 15 0x8791524a584a59450c148427c992821151fcaf0c12ec6389896546c132929472c22949091b10a2bc65a5213e32d3504796227c448cb10a4d455)
(k 9 29 0x13a9a85288111355c8d16a2e46084945c92957cb69620c230428881162252c88891a24b4990b11825a4a5858a6a5b4ba92d53413143c8f12e2969a8528992bc1fd3d0a691a9489a8990e423c4713557458503081ab24d52514110a6092d4bcb29355842c9912da4c43b8d11122ec5c89529a2d4498b118243c2349294727a478d746c24aa0818ccb4d421e929a711232c2353516a11a52ab224a4d54d092abe4b48aa521412944d4ab16a2e4588a09824b4579291ae97852865a528db9e10a24a14aac99957c4d59d0815842944708f2e45a8af9252c42d4b29632fe4b48a9454a42c41052f1256443e895196224308d11815b48a9322e228e4d4918b54a51b13f1025145d982e089a925162454ba88511e3040ba9294d2465c4b38cb26a52c32c8712a44c2b292aea27e4d52957c96846a4269c43c2c5351212bc969294bc48c9092946db313112d2648a92117226e51c9199527652c969692ca4d4b12362be26ab0a522da428ae915305a506891e162608870fa1624a8af0ce2245a8cb11a2a84d4cb252254908b110a64c60864c42a4a58ca58469962c48792157c235750854c4494818cb296479a713110a40ca589908d26a484658b55642c4c10995044fd290612bc6ba5e2422144c89aa528d83448f0a7304438b515e1f444895196234b68aa182494948891724eca58cb12a8ab2e26a0b094e4a4812646884695e1545a8bb1722826084c962121304565252525948994d29646c6592d23d8902049929c638bb15e11a5296d08d3445a8b912a2a65889aa9a132608608b91122946590a69c5046098129654cbe94d31a5c4ae94518e48cb28a51961329a92d2da256c4aae24aba84b93514527e4c85aa6211e3384787a2424289a88e1541fd2907f49423d5d25a27a818c14bd7b)))
(k 9 34 0x25ceb17651c57a5238eb197f0af4b42bd3515f4fc4a5592ba40c879152c429c790b7604ba80c4ac9626242e87d16a274c089f1122349a999494ab8851910a09d61fca391f2464f492894a5a4fc5353519a4548190f2ae2521496226c44881264494590c182ecb146c3585895a9482c54b27eac8568f22824d49298923a5f4cc95d14e56471a5e44cab97222a46c46c9f95d2962e45796255c9794521ea189285b9152e4c69552521725685ca5a5149e85c97a15f5551b23a13d2d246d7d14313656d590b1494564b71412e455d1f30425c1fc890e35657515909716e94a5e1122b48d1290b11c456cad1129a8a195914a4a44b51b2ea4944690a9082dc9493b2ba51c57c2ec4b8a74a460a36588670908ad19a43c8193f2ba304b10c297892aea112ab8ab8291325545291d11a25e949355044b54d05aa52182448a513555c1c96513251cae94d1295048e94550c4a4608a50ce5349a85396eac8a18892ea4bc4684b0ba55ca095f0ce2dca695910413f2be4f52921e554ae96252c2e89519a44c4a52f092a52d488aab20e4ba95729ae08978ad24a574c49692b2514ba94d2ae485915c421c5044390f52c578b50e21fc4e8e32ea12d4a52f17644c2e80e3304814743e85b94a2b45a85d2e22f49a89d4845053d11ab08978538f22b43ac1fc2dc418ab3044e8611234a45a8d216e4a42909d0e45a47714e09d43c538d7236294918f22bcb107919c4dc3c91d28a40c3a8ba4a456ad21f46389d0622d42492315e27c5a46b0b12541a52105aa522bc8f96124a27d991992046692f1c427494a6a2464688e90a22a57c594c46586084a43fa2a4f4b725a4844a91b0b92ec265352621764684494a1120c646d2927446ca189495e4fc818eb0b755c4e90f2c44fc5552120643cab9452ea12ed4894b124b49aa5e0c72dc9792d24216e9488911a8f9a21412b44788aad232d6d))
(br 119
(k 8 28 0x87982574a2a621c44f4890b22e48992d2fa2b44c4609134d43054d11a29a5e91d0a697652cc88b72fa4f4ac9a12e2604988eb15e94856aea0b74a5091912521022dca516a1745e93115e2348eac22524285550929a44c8792d26a474454b12643048a8bb1d61e44e8890fe4cc4c9133442b68a85896e1362dc990bb1acba8a1a962ac9593b2462d450c8b0c14b4a28849d616ea6a820e330519095a2a504388811292647588529622a6095d1124b4a288aa424ec26c8a9c629645855d2144c51d1912926a5051f49419a172948853ac989191563047194327644c44d5d09e58d2f)
(br 117
(k 8 20 0x8f0a7236959b21312dd3743c2e55b15f11e9488a9061dc304e311b1594d4a68770e26896d11510649454d1b06ca6a71a4216e495190c11351354c4d92aa4644794d1352645e93325265838cb915e20c68989504102454a6a6e644c08aaa8256c25e32d3759c5052b14b09e5c88d8cb4844dc8d89ba5e4846582596a1e44a96d17a2253d12f08f08f4cccb46457cd10b54c5090989b22249295d28a55429d3517a23c9494111a26a688fa2822b48a9812424c4688852ae25e465a124629ca393516230492a3e0d932ca38bb22a5545391f15923e504c10775343648d0a72c412e8f9a2232928538d94c503)
(br 113
(k 9 33 0x23a539824943889513a1645a89909b1f48a86b13e14e27ccb2aa47c5f88f15a0c7304bd1571193051304ba1e4cc5daca1025b85ca8253429c4c92f17e59c3588b12a2d4478bb10f32c9a85c93e2ac4649d09944c8d94d36421e4c850d591765a4ba9b246ca094a2425048d0b709927c5f93f2362f69a8cd23e9486588f182464c488111913623c4694e2de5a8ab0a5274668bf2522b45ba622521969f92b2c62ac4589ea1e4cc638bb0a52528d8cd05b9025c85b95a102132389360ad2dc8d0811434a4890cb2365a4b895928a5b44d95513a2b44683891290852a6284822c1215654323a29c3393623425d3529a3649586b053a6a1ac46ade574224ad0c287853a5e1dc438bb17247c5f8992da4a4a08b72c41351829e95343cb193329a2f43b9152421fc8989515621e5688713531c17aa189546c0c23f97f2522de4b96e1964f86091b17a2784acab92e46c998b6ad24a45b8ad2c426ab7830ada464588c14bc14e8785891a668448c11625d85887925e454568cb2fd01)
(k 9 31 0x16e0ad51c254b71262ad15296274365750d94bc448b52c4658aea9a29ab085e92929a2dc2ed61424262589252c22945e91f1765042b5291c4294534b12669a8848a546446ca590f13e2ac538a517a4b49291d26a4644249d23e21e99884aba196a08b126429a6c90a14e2c48a88a8b74c49a941232264c10ba84597a8d92928a57c219191431fc4a4b711b57450d3528207aa68878b621e21e8d8bf242278484b758c254a6a660b552cb122a0b12525b93b2ec274a191517a4d4998ab28253494a5e176638538919621325b858a424d44d4d91354644f858a2a60a0210126c26492a6e164c988111255c8f89d1b251428213a80a6a6586cada214688808a70cb344388bd14a2bc5d91510a47c5891a29a304ad1352e42ce47cad9352c21c4d92023f8b08578cb535090992c2344ba9532dacc87922653423509404408931352c4425891724741354dc5fa0259c49833a66474898853649689ba2a30423d250898bf266af88535e304538cb4f426a6593728a5055517147c9da5e14527a84a361b2234428af2a61fc479452d23445683053525e234479592c484a62099404264af1353643f8b912635c5f8b38cb1ae538539531722ad1d1412b462d1f1352ec0f2b08931132ec8f87f17e5145c97a26a928a546503)))))
(br 94
(br 91
(k 9 30 0x23c2844ecc70559526b8439824184789e1748792f08f3dc212509364645f86b86b9066588090714e1066b87f26420cef0fb0872ed2b0750fe284848ab23e29c810430811ee7d9723ac29ceb0ea1b47787f16a20c3ea5250c478579360fe558358a22844bd310eb31c3ac5399620e908c10c72ec264408ab1f61645d82113e4d4989210e22e91923e18e808484811d62bc478a11324046085c95232c8c87f3dc5f9262ca0993dca0a0228260894a420f73ecb921e152838ef26223e3bc6ba321d64850909910f404cb0a92fd230408a987b8ab1062356124e94952304cc9750f7232a081d5195749896904ca324943092912f4c54507b9522351b0930871ee20c9e952604369694549086087bab2534c096110e204d09652ba49c308991525085a4c131c13f0ad8b0549ee19ca08a7032184ae9150ba26c498c12642655909910411e4c90e27e5d96914218223c8315931c20d214041fc3b8ab24220c508990da5c88d88d2622048e9412421b4498872fce3)
(br 73
(k 8 24 0x2124a41569795e2ec11e5691d2c42ed2120229c152539c605d9ee2ad290e34047591d2624244ca3625e63871a320eb26c44c4d48d9590fe2794338c5848da062868a95f1320f2548970a727c246479761362ec2bca93ec1f621c9791e5a49094123231cd73042bc4882e4ad2c48097e2a48f264609ee5a48a88a9ae1ee8788c9222528e843ab21f4404550c10f29888ca420e2a0897857424224608811521ee8c89126242442487242212a08449764d89793e0a94a44c8872b231c4f85490215487921121304489413ac204609f60f2468bf32c1361aca109b244484890eb3043047912f1c44f490ada1129a880859504404b109b3ec4c86397218e5f8b690132c594a08a12b24048d0753bc3bca09014ec2026b8bb09b32cac9522362244c8b947507)
(br 85
(k 8 27 0x1069495246c6b851057584ac9330588f7206929612964cd7b0b20a946c898e32b2225010cca624888094250490897ada0a93ed5f0d75a422c91a122465c88089191e2845891d24a2e49091341c9a812e9aa42162948a692549c9896128226a22491102164484b90449d6848898f71ae38c588b912e4d95a0479762bc549090da1f4b08479029493120e7785c8ef26638c5d93146444c484eb176136809311153ec4784793538c9387195202ec59565413bc19c2824844d84f14e4d4a29c67b94b2be25c8994f15e296504ef26227c63a3260815c3588908125c7d92320e35c419520e32267b83e97e4247d9071ae29c8d92310623840412cc1122182a096f2be7b91d21241c9887514e35c9b0d7212232608719524849493e0f72a49e95f05e13c9a8a72462824088329e21c67133136638609191022a89792310e5b4a29692962fc419590a25d4928c7282484408ad234cb)
(br 79
(k 8 25 0x2265d9153042b509282226808911622262d65d91e11e91849cc12bc3dca90479768c89994e2462a49990923243d370bb2267787d8b135c2ec898f715e31c759014a44642ed311ae404848ad40c4842b4c72523bc488b12b24648188f2e43dc49483a063bcbf0eb0b10ca6b9012644c4528bb0ba22450919122264495212027187588098e978388899822fc438970ea50438c9911242438c910c131c1c6504bf0b619c5d871a26564948c112f35c4b9074040e2449190d7404538a50f21ac3e88d2824a471909484cb)
(k 9 27 0x8a9d61624790912341c4c9010c141c6088314a285232965cc4c8609d6182878910fe1ac638ad35c2ec949ee22c9785a9291292125d8a725e65863823cbb25e1e55914a20c488eb2c226484875a522842eca91213ec4bcb944c0f7304bb1961ac4589715e4ec5392f21e20d190d72fc252759de2321ae4dd0123a176a089106525c4588d8fe4bc878458a72fc32c810c12c454d1f1611027b85891f1eea28af1f6102758b940c3049392915211a20ca70ad2ec305190fe11a368568c126c4857508d50420d4d06d06d31d2f1011361825399610f3045d8c747426c658a926423cef38c3ec3ec26d07162419131014a48f86395e1064a4eb10125c15e609ee282778578d60432841823c88d2a6588a918e424579292ec03f3048492935c5d86729c3ec258404bb1746b88314a2045391e1821614dc358890f247c8e9150c14c457898a4a41cd70c13ac4c48128a28641c98a123dc5ca0611e40c2d84d94e1e45484848193623c1fceb1de418f72b22bc89820cb4a0e23c1743310940c639762e494a6620207d40c9491323cbf0a2959484b49311621ac5d88d04094e5488da5247c2024d88f3dc2ecef0c1504488a51292641fcbf1727186ba5e24e4d42d5412522041ad2f0f218298850cc1282909130a722a8488d17611e2024c5031c61dc7593b2de41c1dc80a1e29c419132a41ee514759091f6949032824549887518e2ec7190f0bb304538468724843045553c404469412421e49497e09b2fc2a4295010aa4248992120629c4691e21e6382d90f18e9793b1212ed3332c57)))))
(br 113
(br 108
(k 8 26 0x2fc2b440906454204b91532a44e92f10e50c8e8a10b092e6084689e2764ac7591d5d44b4c496919646cab9612ba4944788d13a13aa08ea142a6820d3d2ea528b091b071424949322522a450898982274a68a0909264528824d44f44bd3f2362645344c8a121c21c75099236608b386627c21c8d0834844d4bf404588c488d19c4288f25647c2a47f12e4184196a0fa2fd9b17213132d4128614aa9865a5e10e2824b8821723a8c585fa6a4e8a1129142294c70ab12e21c3f82d52110a2a45094d2ca4085353123453aea12e29c428c597e4f8ba88f12b20cb101149720425d35082214c112114f46c9292723e4ac8c94125a8e86599130e5f4a988d1624044f44528a0fe50c631434d4b39231424744f91f264f7)
(k 9 33 0x14f28651cb092f2a44987b9564fcbd96b2d2214ad9454a428e55a322522d94123a484bf0a918e24c4546390a26c5384294a2749a8b12e4454a10565193dd751210b2a365ac498ab2fca9895142142a185d11a5650911d0a52854d0f72ec4ec2a51b0ba13c2a89d0c22543b87f2c254c4288d1294bc318932d6082558c72b212ea089b29a05b2c4752862ed010262529092322556525e5644084924a4b4a28eb22a6244244fc469ee18420c712c205697a521d61a5350bf27ca932c1144fc9b1422525685114e1f42e89516a2745d8cb11a4d46d03592e2142088727e234b392f02286311a16cad92f28a215010da204f71d62543ac4b94526a604b490927e8c91d13e4c8b088309d494ab94d2ea5942e89511a23c9893d3ec242ac97527e4f48d95724a624969712ba5144795508e91925c5c824e58cb38ef23e55d7b3dccb9551d6464a293f2641327d8da26c5aa820fa0fa4c8a14d414349caba822844a89b1265549f840a2a46c8eaca23a11e8c94e16f11925d5922a26c428a74c44648e9a114e2e42051510a2689e8995a42b28e9572ba4c48ab1a14123a7b9695340d22fc4389b25c38834ad2254ae96216225ca293f25a1dc2585b14221c4991512a214a90318a72c426aad92f26e2ae9591b2644d8ab13549c63a0215222a4851d2ecc1))
(br 145
(k 9 28 0x24e808bb1012949088113a4d4d71095bc5953f0d956459c66a5247c4a51505da5252c969452425d49294126241c294d9126264b10af3bc10259c4e8b92861fc4791f1822c50722c504bf2ae07791e49c2fc8310e2bc20c9b2ac498d109b534a184793f2ec3043bc9b4ac08d26d1b2561999b08f0ce21c778c1152364a095927e4ac3f8af0bb116364959065888ca3e7b82fc7f29e4dc2d81949484f404a0866a12454ab9592565d88aa3e17c4d88d9de4944590754c1ae6593e4845a8a51025c4a295712a15e5c8ab0da19c234a93442a4a113a1fc92826c9d8af23e514f71526097514141c49c49ca935c59cba921085152688cd1822845ca361ee3449a8b128a4a4308b50f72bc8d89d2643048b09932cfb084a365bc4f9531162c4778b926a8789895729e264a393713a46cb591524a35c23c3dd1b1761fc6b9372ae1627da5216235d0f142484848949961ee22a659211822b28488a97655cd90f7464eb)
(br 73
(br 117
(k 8 21 0x264504d90609f67b9690fb5645ed2d0d943ca388391b454534bb0d7252848358c131c4a44850912130454890a621ee668aaa1e21246866a2a1ae5d85c98ec486c9292622ec8e8d73bc2c4908479b21965ad2911b2e432cd72562528486588da563654d07da9629a84935242a089598e1b21b29690923631d075cc4744bc4a5733dd190a911b4a432c388878ee29c2ec7d15a6c86b9560e2668848a09965c49913519a2523648f1f62bcb912f21e8c8196a093246c988b924227c4a91d11a2ed6112f23a424a111d31c35c479071561627d8a2976236958a0a3231cc164c3dd613025a4c487557c848951554842e8668cb2344a4ae91b2c4508af9821f656c0ad4b276a08af8cb252ac8588d92bc2c440aea26a3682c2a7a5e5044bd550c14645c91b2643645a90934a65c658c71412645c8ef2fa4d4b291b41d83)
(k 9 30 0x4552b17229c4acd90bb3442ed290a90579566c9de256a58534f7252b986893246426494a0218e27c8c92926c12946cf7176668559ae08d4a4a08af25e4fca593b20e31c4fa1223641c4c8459de4d58311d12e2d4978c111d3648097e43c4045484ca1e5a4a092122a2345589f11e1026389a88d242334b48a922a6891d045a86286bd9612d64745491525a9489892b21e31c4d98b2aa57c4789f232b79295857d22a4849a86d15957cc892d23a554a09ee04c1590f3526acb49194fc4fd5b04388315694895a322b23487ba3a4f4968b99435044ac9b18b286a28c191613a9093b0ce45487a961a25d8264d10d12624849a91d18e4fc9790f1766c9151362528096946c26509032a1e6b9960bb17e7b8af15241c688d92964fc3f92f21e4ec20cd72c423629d8915e1ac9d85f28647c3dc579de26cd790727e5ec3bc7b91f15e50c9fabe156a584a4f72fc4acd721ea98a68bb0a091d29a7b9821326b86b95229a35d61090a2a5c85da0e1734c4b4a360993445786d10a29c3e88d13a22c5a98115a2a5290a2a824842a4b532cfb))
(br 49
(k 9 32 0x17c3f9732fe43c578b2a9e29c9f865a0e28a46cbb0cb534b589484fd8346cd708b64c3651d2561961964048b2962746395f12e4ac2366b9361613ec3ed2909b3344a4cb0a94646c84c8d11fcf70fb19635831c7f0c749c7b9761f62ed0704e8d90bb46d651629f82e4f718e17c31cc12323645ed0126e4ac3595b1372ecc59091ae41d4104788a332424ba91524231cb49371822e45890750435d1d2bd431610909722a4608b112a5a46b9192023648493f19a41d4327c06518e34840a3a8791512e4dc5c91b0cb13c4387713e08332c359ae41c538b10f72ed3b107286364bf04a5432ecb09371724744789d13e77829d1b25611e778d72ac1452d42d8c72ba2748f1b2484295012124549f87da1e4d48e95b1ae97846cf72425045c8a193f2b25049b29631c4585485889b1166b88aaea56446ccd0be2645389d17231ca58b09290b918224a4c9710c74a54107f1068e8bb3dc22c478329a21825c8c713a4f9f61ee778ac94125e534958d71522645396541c4ac8394324227c9f87ba96504d90ab4641766ba1215e35c4aca52b24d49794d2824fd010969de46c5c94b0be35c9397f18e4fd3b04c89b29e4ac808a93dc979091b23bd0f17eb18eb1152422e4689410f717213c438a519a106638990d14a4d786091e0bb53cb193e7b8a111e2544c88719a13ca384313a29c358be16f46ca197b2c66b83fa5e7d8d917309935d010f71762e4909430b631c45a4e11e84831d150b64d85da7e18e4850715e18e57d4b2322361327b91921277825e559ee4dcbd94b24e31c8393f4ec4847da1e25a262c49450b64fc4294b19a3bc52d091212128786691b454364459562524e84a51531c494bb06093631c6b8478fe3645dabe25693887a320a1304358d91767b9d62fd53)
(k 9 36 0x4a45c8990d257c22c9b8fb1a20d21d45b0da6591b0954bc15ecf8d605f46c8f84918e304548a11f64744a86393a35c578d99831422548e8b113a2e48f8bf18e46c6b0cc334548fb23e2bc4e8c72343381327b8e22fc4b8228ea1ee669150d23041c4d914247c4e8af92f23e454d708d2ec8e8670da2586586c91a05b3dc4d9024741b0fb18226c948479a22ae35890a6e4646c90121249c9793f23e2fd5305c9f6564848bf41c294408952321d4638a91b21a445ad61ee3ed3b03492e7787b8fe1072ec4787f1ee26c9f05ccab2624d45393f18e52caa8451de7b88d2761de5d9090bb41c2ec4751b27a424809a22622ed410d92c43bc7b91620e8f823cbb27e2bc8e9411366b83bc3bcf713222c9aa361fcac8b928231c838af29e47d83053cd71a23bd1b0d7594839350d91debe9190f7584ac91d1824ec1766b89d9eea289d98e204478b9282a183a8612520a913229565030a86a093b26a1d4959ee09914111e16c81045294328ad1560ce8d92b3dc6388b08b35cd914156c23cbb02f88f0852ac929453dc688ad12a10a90856a2a2046386d11641c8d0a908d2948395e0d95cd1d32c0922043648d0ca1b22646911b4746389532c8a8a71de2e43f8b143c4849f0f735c538872be4b4be9650ea2948e94115671cab95923e1a27b9190f74ac8497617c4d85d95e15ea587b8b60d746c8b0ab2045c9070c120e6390f54c1a426c4f9252bc469611565644b88515a2541945288d0d22043dccb25655c9d9450f752c4386892a548948d148414a688b20b250827cd131c4a4a705d962584a28c715aa091f0a915631c2888f0ea1ee2c8d114e1524098222a15e304308a13dc558452764d4438d114a2c453972152214608cb2aa47c538b52d22526b9327d836660d2928a48411b2a4cb0ea52c6888116a29cb09b21b2a089514b464b189f2a626c608b905f2c4f720e16c1968da0235c8f97e418eb)))))))
(br 97
(br 142
(br 125
(k 8 27 0x21e1214545896e5c93d07922a5248d8e3063544388b71152e41fc3a8b91562144d8934e42e49c8d725e4f9822be4dc9ca260972c46b93711a4d4af94713e18455c5e8b129224c9188d28e46d1529a4948909b8b143cc08a52925782c4d72ec4e44e51547c2e48d8b52761c44f85ca2623697a52236305030b911b4bcc090329235c8791f2642dc5c8609ae2f48188193e59ca69252964ac9d91f14aa085b8b92a24843c9312922345295904c92157cb74dca59492a660c9d88d26a564b3875a8e545390c12ec2dcb10c12ac4e52911f53449896857a723acab9610c252c5b9312924849ea5e16e4545897f21e48d1b10f40cd112922a35ccb)
(br 129
(k 8 28 0x2b258a4a2f44f8a528e25c3389911f3043048fa322a21fd1f0d64644d8632762f426d0f28c5893f03aa3e59c4293b2be4ac4d87716a6088f8bd25c47c878b223ea38b30879134649905394716a27c4d8b311647d392822c45d9de0c255c5f94713b584a895912e27c878815e4b9159059a1e2c44ecd91325e4b92565057d1255343bc55c9994651c4b8c11b25585f92b2bc0fa609b113e2944a8bf22a24c449791626b8559960bf1026c8d11354c51b)
(k 9 36 0x55c4ccab8bb28c4394726e4849f94b02dc9492f10626c99292688b317a2e43bc504979292d24ec469494dc48cb70ef2f44dc5d86b2ae3e89b28d1509b4c41328989315659cab8b3136534529b22264b84dc5ba2a51c9993f05b9d625e779322a68f87129a95855c69a5e538a1847cb91a2898b11d64fcbf0d90a317222a9085114a234339692822f49d9493bc988b51d66385885c96e524a88a718e4c49084c9de7184a51f25e25d2507793228c2dc312822424cc459812e21c45d8af48c3bd1f0a21744f88911a494988951d642838c990613bd190bf1d62dc7185b9628d823263951172898b71620b313271a3e15e5d85795607e458a311325c5395f13e6085a83896913225415e29cb6a9622d193265bcc103d2f45288d03189511aa59621fc2f427ca726c6984d40b69794e6084d92e53452898962278612ae4ec3051b0a51325b86c8752a2184bc8b11a646cb9012f1d58d24a718b52f25443f89b464309812de31c9d8a516e4f48dac204f12e214d917a31c3e8951122e452d192c24ec4c5510c22fd4909928c2e4ef04bc13c9710e29cc984ba361fc50c9b0a70e25e9827197916e57c9d95714634d210a49721e46c89934a2246094b12e6885b89b05134c4c88d17a2c4aba2a0b12dca682798214e428469662924c82caa220c344ef0814644651f09794d24a50c3f9822145291b12e454e33ad0f0c10449c60e31ac29c469431742789b2262ccd90ca46c6893b0d957c38d612662fd0f25621e44c5989313657d2311527c2d49c9412c24ac4a96e2f415e718a72be4ec5b9792664e4598bd25648c5fa321d6948ab32c2625893111a52c3ea36164c18a50922545187112e2044c4658855e444823660ade25cbca4224c999151331b26388aac21333051943c2c4652b64ac2dc52d192b64ac97a3e51c364908d31964c495aa22eca09391564a4d7)))
(br 119
(k 8 25 0x8f2ce2b45c868a5224c9f91544c4a471b0e4dc5d5410874d44d422660a8e59c9b97a235391395244e48a8ba9d652ca2a861292863ad152c4988988ac94313a294de9a52a62244c97d2ba4b48a8b928aa3a1e1471414dd1529a4cc528b12924d4988ee18228e5893311a4d4b38d114a43d2114114b2b244c99a4a8c8282518b1102634a393f242242689430b13ac28c4989517e484aca322726984c8b10ad4dcb921e8a9355dc2528a9ae1a6564505390c1484448929a24ac5554b13954c5052d27e51471871b1a2744553d0e32ce54c9292d26a534a295b2c68f8a5a6635ca49314bc2b6608988baa8e2629e8a0a2a4d4b108f1845c85891222a2f49a93b1565349888d4e414a4d4b924c24d451392b45d49aa3210a2b26893a8184e8c10762345293511511e5892f2624640b952cb792928c9cab621e4645792626c9d88b1c6534b7)
(br 107
(k 8 30 0xbd9332ae4650125a24c429252b64e423c9694929aa388ca6e1125d887a6226e296878bb10a28ca39193642ce80a122724653f1015042dc518792fc3643654127a2c4989021b29088c85d90123c8787f3044f4608589b2465450c116227490a2a1432421368a9034fc3648d1464d45b931115212af8a6926176a284fcd92124e83bab67d8ab14310957d291151091b22f49a91940c808d31564f81850f2a62ac2184f23651c429412724648a8d32b69785d887a964dd1f)
(k 9 37 0x26208938c484cb16645411e8193222a608669391c50107134438cd913944c132294e310123ca194727e4844e4710bd54c9a8719961d69b8d915744c98a3217a286478ab2264cd091093ec534578ad3acad92b13922c9d94d27a4b54124a1324088517628c3c8409121d65c8d11824c42329ba021455355f08c9c65e88a9622be464b393d4a44dd3513544c17127cb18d157c8a8b917a5b410eb6a822c4609313ec4e4365410af2ea334a58b3404588d109f3049889ca3221292a068f89b0470470bb23c2983b9d68f8958ce226438b91366991b0951b22824bc1d611ea6a6e9c89d4041e88089e2145d8a319a4f49294b25a4c4908b911b304688719021412645d8658d913e51c9e8a32422e4d393b2be254959d68a8909152c44245c91b1a22b25893d3ec141424fb1723044088b20234c588a347c5045893d1594dc8f8872be4ec5d8d34fc2ae908d92b25149e8b120213c698cd25a52c8da5225e4e49fa6a5b84948f93d22a2f425e5c90232d412e226a9885291b23e688e30b94a4a38a192f19647ca593f44c1728d96e26a08d40cd140415a26c9d95b23e22c388d926a8196213a13e6c91912a1029788aaca14aac871a3e1022942e9311965c46688712a3f88491a2142525c99d19a1746593911a3a892a061729a85295a07640cb116746c2e4bd09d25247c5a89508d28c4bc5b9622b48c8bd404eb2fc14a2c4e322a143132ab8b910616c7584c9471fc17ea193e28c572762e21fd5f05c93e9a8478712f447c2b826c8988e4c8af34c2ae4ac5740c46846caf9351461c53108d13632c6987f26a8091509927c34cd110a0b117a4548f30459c5fa0622a5c8598a517e6c884859d3552caf8d322a40caf19c1d64f88511a2cc5b48f14657c8191f17e25669871a364389e85f9623445c9151961d66c92b10626c5991f2dd0f))))
(k 9 39 0x10e718978a90779722c4998bb14e2fc638d31ae498978b92563398111f1ae38d4711b50c0e346d2f3ec44c7d92f27e49c4e54727d290b91ee9085388998e3bc5a8b112e3ec5d8d715227ca109c92f2e55100e458a26205294941262c28aa52624a893924aa48998991f646d2306388728d411220714e4928c727e50c5da322a2484c492543c25225d613225c43e93d2b248c5d8c71a62040e2b09f66043dc1024d4fb2e434a4235c15e7d9d62424e5510b965445838a1e2365a89ca824948c96e24a15e51ce32b24d49288324e47c3a8a71665c86111a1f4d08a5246604b89511121de508bf1d634c5a8a94e4408d71762c5030b10e216e8a8a123240c9c9250b124463a621421a615e5c96e1465f8c724e1526b85116216a7794928240c24a89a320fa488892ac13e2367d9132a4438bf12231c71891a0643ca89412426585c850a7a0d24f5150a12c29c8a93424945a85c93929ca685b8ef2d2a08a3a3e224b2981162162a48cb122838458eb1960eb484a08b109e5244889f1271d6b392f14220e7d87b96e0eb3dc578b21d6549561f6599331411661767ba0635c2dc6b8ab1122a4810bb4c42051f0b714f1ae2de5d8fe5ac998fb27e1f6a183fa6a1ee938a7a062044e4eb081a72978279034c51b07b9512ac4e49f9512be5accb2462044b89097650c598fb0934bc8fa262764cca39510f732c918b743c44c5d92f1ae8c89c96f25644c4589724a21e25d3d1394cc4e5152861d69393109f3ec0fe7b96e20eb489ca3e27245541113464c709c95e47c07d3dd1914232d470af4bc40d3b2664dc9f87f18e4843dc9b2362a28a88aa8611f40d270ab25e31c9b87f2425388c94324e918a3ad228e46c4652f2468782d5192462ec559252824e5490931567d863887a324e48d93b23e2c43493724698834834941264a88592d2464b738cc1))))))))))),
(br 129
(k 9 36 0x91a924d4aa99d125372a66c44589f2a21f4428713821b4499710ac8449322ba5c88f1352bc6b8f70bb112545371792c4b89821024d430d513425ac49b6252430981504c682fc2bcbb10a2249894f0da58c54d3f2e215930465a2e51c4c4ef1aea09510b252569045102da8618ab5f445ce318e22ea28518ad33c0ae4cc1decd9692863ac5d5170e3494a8a9224c2a6a4a9a1c460962144188590da214ac8f21892e44286536a1e44789929a5f440831153524c09370b238c6398d28a33c9107793722e13e5588796611e7b89294e16660962162518558da1e61ee6590f1563ec5393a164569522822e44cac246c246579411665ac2e8712d228c408b90c33bcac8f310a16228e799262fc6384fd2529c22e4c4c33042e4ab0c10bf3cca90a09264889296110e5150f0a92a22c80eaa097e0ea579472c24941088912229cda98d1623dc87859264d108f9311e649c288a913245c408ab29a50c2585928232cd10ea1a2578d713e4d4569b608f32c2b56107a2ec6b86193e5a4a186d0b20e4bc84d0274852c66345646197621c49aba6b423d851a151c1d64c97235c568aea826083dc7536c0d7584a18bf1462e53510e4ac5d87d10a5742c89d18436c61a9226a18623c539271ee24cb48610e251c6baba44830c6115d304790c104e8ad2ac99244494cf15213ab8865a6214e30c578d7122685510ef1c633c4944cca348c8b97d1d62466b8358d732c48c7795224a54c2d8cb50c38c98945141574a88ef19ea388d92629a29227d4314d4dc928a493328e47c4898d262918759721ee32d1b2b41767b89b9ae30c53847a4a2ba7792309f2a4988af3044945983f9961de518ae9ae2a6568658732d63bc9f94d06a1f471a8a3629b87597223e35d1b4d4b146428a5d4790d12a4c08ad0ac9a29291b0a315e4495d2c21a44c8b90c14d4a1)
(br 117
(br 128
(k 8 26 0x5d47b8949ae41cc296234c2c4bb15a1645f8a688d94f2322329393b514aa95125e2d6989892f214f4aca2a72112a09292dc3dc53a6616243c8c93728238c498f718929c6982a9ae2fd4903e93e3125492f2325e4b59413424cca49531dc2fcab09f88794e5895325e1ee998bf0b10f24cc2e9592724f85891616449c4cd2f14256449d1121644c5b95610f2c47b9292b24bd2b0479167996626624c938a111a7b8a72be55ca392b13e22cac93720e35ca79412461c43c88954c8793f0fa368224b71c646c478970ee29c839191161c43c9492d65445f9370859665898616e3082443e95622c3f88c94e1443a95f10e4fc4785593e1843c8c331c31c53cab13e1568393711b35c3dc8d0ad1d446c8c94d0ae1c4798a30c2274469432164446b8a125231c870c71eea08568891524582c84dc8d2a4b713323223c9493128228c7991122642cb315d13e20e4787f30cdb)
(br 136
(k 9 23 0x1491164c8b12e25743689494e50c9aa7e6c4b484a5352ba164369892325e4d8a4e1722dcdb12724a5358d0b12520e42c91b26aa88958ee14e1dcad95152c57435ca72562525b9172cc2e435c618b329d390cb1a68789498e15a6d8fa8b93129c45d1b02d1b44089b045c9f29ebf9560e69c86185393a59845c9f0ee2048393f27236c8f0ad4bc2ac4e4ad31c4d4598c72fc13253a522725e4a8891252164408ad2841865384298e32c4789f26a4bc55898b1a2369c9511a622e2acc124c45c608bf27e4ac358d319615663a8e29214223c9f2562625395127e2d22e45396630cb1083a7e49ca38a11ce1b4c294916279a6611a32c47856aa220e8992315317e2e4a38612827983090e3ec2e450a2e22e6189f894aa23688b966119544ab16e09f45c5b9071ae58816422853a6a4f84f91e13eb8892aa21b445d8d0d72cc39c55a726089283ba2e4d46186d11e2cd0f2ec2fe4e91b29e29e9597128e4e4a194b11b1694d4c3a1e1dc458d32a231ce3)
(br 140
(k 8 25 0x8b9562fc478c71669987b92b0d22394b0c15e414e95b1a42c31c8b87d2665e4b58ef5fc264a90a31846444fd4136c3dd611354c4274448455c417f27c859591164acc10c260456827c479322e49a94b2725e456a821ee988568f75c4b7029cef1322b5330c21c4c09492625c4b09862fe1143dcef5442a5290598ef26e50cab9532622450b1561ee6d87b93e544948c72e26b83bc2dc9f10b30c9188b92611ec285f9561721724288a608c71664c46d8612925c43497613e2e4e317113e4c4b489126a256998519c635c22d290a754406a9a8930932b43e8a311e5c435c4e8c10c43dc912cc28c5b899196634608712a424c2dd2b2a65246593315630c5391b1225ac568d7072bf84d4ae8b345cbb056a5e4dc8587117248c4898526a1864c93325238c18c9394614e54897856a9a4d4c13bcb1)
(k 9 33 0x1b52643bd9126a204478b49de1623a840a7e0b146d490ab35c6d9a10b24c8a490a1749ca52162c680e8da0a94e4518c315a264588853625094d0e245c04795229c9599624eb48879e62dc5183095a5e42dd0b14d09f2a4bc91622e9f9292c4428519222842c9394c41332ac738f313f1e64ad6509f5a49c8d7176225291861c4a6a4a0912664f8fa274258c49e61c41088115a5485892f14641c8da92262c684d32a6c4bc8311421a44c8890b21b492aea1811d58508131a38c539752d25147d9850e243c5d8915841725ec27d0b0f34fc659a1099902a3850a4650c2056126a144aa9394a43a98d17643cba96911245c9898556426450aba1272e4698f72165244e8311221b4ba91714d4c541011653cb114e3ec2c86d2a4188210c2204bc87ba4a9891b0d2174428ad11224450959282584ae9395c4a8827e4ac3b95326e246a291b1254d4f708f4cd3909296e8589d1392cc28ad4a2e2164e4739656243dc5754115951cab1b527e4ac448ef2fa2044e88b0a951c8bae21667983bd3912646c738b731243c4597122e6188995d2c422639d4116e5947d8c31264ac4ad1714e43c4d4a0a4a24ab8892ab22a4be8595a439c5348984ea4a48c5b93e3cc1269989d21e618b316926a2ac9b9625d89a8ef27e3cc618a72b21e5610b30b3494458b11023bc49d0b5442668587387913a8b94109d564928564b70f22c89aaa21334953905948c2c4490b33cc45c918a726649c9c9561761e4c34c4c1))))
(br 123
(br 115
(k 8 25 0x1f4a49890b254cd8a6251450899172564bc8525254e430456a6a2ca8d84c88f93e4fc5d97b10b5152909916e49c608cb21e1b43b96b25e46cbab4a1254a443d3919610b4ac4ac94a62548fb3125e58d09294911e47cb191b604539351964c4a68bb2e25d4488af8b726a5c498a726d84d4ab2722ecb8861162604bc8a11b643ca48590c14955d0e32361c44296b2ea574ac8931964e48b04cca98e3126c08ab1764d4b89311961f445a524e44898e26a305511251821c49f93516e50c4988b09f38c38d3912b4bc4288f054a56658959761c6a88998a70c211c9f86b11e5c8ae975176514478479220bb24c9f09322c2c6aea6a6042ea2e15211e48a361222dc448429726d8ae93131d190bd9b628a8f95b2c643c0e665a2e1514a4588a114e4dd0b1452528d89591624428643c5395132d2f058a1e36c578bf4cca982451b1514a48b89911e47c4f9261452dc8d9f61964c4bc89f304d1)
(br 109
(k 9 43 0x1e5290da264a68410b26149a949049423c2a4ad495652fa54cb90ea12445885965264149025e4495472822ec6b85923294813e92a52a48a4ada554a6883a8a282209851614d58118d1c42ae5c9414e406b205650c252c939531261c49a9492aa5349ca620c24c575139282ae815a1b5252041cae2065a56a08d72726343c8971521c42c87514e2ec569121252b4b6975272614ae9350695c45d8612b25146b9611121744c8852842ca4c92223449410865a52284548b307a6042c94d26a4c43a8515290c232a958bb2dc515531815042dd1b12268809231c3a85b4a49995a32c4495930a4d44c94910a5d4ae9450e2584489412742b2468468852ec252524d1494488d71564e456aa21522921b40e63495256854a9a1361d5070fe15a3889490a31a4e89999612b46c8d1291842a4b70fa29a48d3108d31a8b8229495146c4aa94928a27c8f94d2a2614d09892620e49111713e4dca48492ea5843898915e48cd10d150501)
(br 103
(k 7 27 0x216c09852da4d4ae9450f25d4488baa9224a248464ad5c42465988b16e1844990723c4956108f544ac82b4b12244ad4115d0b12dd01091a4a1564cd172a249c879792165c48c8592b2988638ba1729c84d4b12e2574d88891766a4c488b2ea24cb09592722e42e87d26245ca1036a32404498811c4404494810da5c4a893110b41c508ad214524284b93ec42c879250fb2444093126a27cd3)
(k 9 30 0x4784e47524a634b33048b87d11a274305610b22ca5488b3022562a5290e22845e4272609250e24d4a94c42e4408a909a48826cb9196a497e45cba94523632c4798d09a1962c8ad3021a43049115d2e42b47106d22c575610a70ba534a29812824944587d0d259842af213aa49292e24c454a321822729a8811f61c44688b2924a55112931c27254cb328a5c4989513124a42a47d0a927c5084998e24e31d4711945c464a98a12a22349cab21292845d1390ad10a62404845042604ae9454642a5a11a60fe659712b24c494951524a0a0224a14948cb302d93e568fb07342c2b4598bb24c1dc49048a62408928b3614ae8858ef2329a812c48c9f2ed57119176558274b30ad2acae8bb0c22243e9012823ecd713124a2749b8ab0d724a22e5da32608878599c635c8ba3626a57829ce31f646cc08605494a49908b9c6388598929191561024f8931324d49492b11a1248788db02718712a451477a0e1de46c3f9332563eca090b25e29c4c9a22322cc2588114521c6b8bb11723c2055711951c4044791622e5789790b1fc2ae42c4b2a45345254524a634ae8c10d22244ca1e2365145d85d9264a41fd0b0874dcd132cb10699550b12a5292c62525989f07f4fca689fac22e2a09272360ad16294a8a152248988da5d4a895d0b94e428a9c89c89f4ac5154108f26448cef2366082b5292c227c9898e09f304bb04c85915246cb898d3051707f10b1474ac9c93555c4f9272a224655d3f0698962ba9597f0c2a2842d453bc1de588892ec42cc74641724d495a726543e8612ba31d0f1592aa534a89392762ba30459a8a48c559612522562a51b0c231d01157236112a2861044aa21f5291294ac165010a29290fa4055116c2242508d1f642c3a8fe2ae1c4b10892ea5e4491516040929494d11651cd29752ba24cc090b3125e47d88f0ea4c894ac231c5ac80952302256948c722e46c918592e46050f344b7))))
(br 135
(br 136
(k 9 30 0x56435cb113e33c798a718626450cbf5242656d1422663cc9293b25627cb916d2c62a859b0e19e63861d432ae29c8f96d256ac84c8b934c30c5990118e494a999d2c2644172a49a65c4c0a7e1ce47c538a1202688710992dd5d12549c6041d4b904a4bc1e84c95a1c46b8d08b2132348c0b4a5842483a91a2dada8ae89a0e46c49d142184608912e29a8a782925d8b350c938b718e53c9d8cf1a60751e4d88cb4d4c0aba142ac8a1a023058905994d54c959372da654b093b28e3458d045d810a6164618252ca40450a9a304488a4932565a903cab24dcb093f18e4d5310a195d4ac38d8512b0cf28e5bc998c32daa4a2e09f45c8f16e4ec27d2723e16245c67a0256427e4fa623044ac39d171861c5710b10cb27c45c9905914cb88491ae13e60a6a09f264569352f24c4808911b41c64d4b118233c6b8d316e598274cf58449434c23cf30ca5655326a51c608b7a626883c8ad0d263ad20f21723ccb311e3049f96f0f354c9b91b0a731c234b70c126a6183a93f26539)
(k 9 32 0x15309f304a39812ec8d9ce594c484d4659822c489af22fc638b31ae34c6249c8931522ccbc9e62b64e57113930c308711020e7304604c35644e90b23e1371e63c8d314d2f2a28af01b4812a4d68d13042c5711861625a4a2a922d245c9a854a165243ab123061527990b1664ac3e8c312229c6993a079304618b218223d590c34e463a621864d430c588615246b88113a47c85858a4a3cc9904d4e7494a992f342144b885308f1c432d0b09f48c8d8ad10a2925c4599353cc0f2589221741f4810d224c438579865644489938c10b28e799a231c4e8e35842928b9850b25743686918629c3e8871262342e87118e5c4b095920e214448a31226782ed3912635c638e30c221c468b9102574679811625080c15648f87126a31ca2a622043e9810c22b45909b9822bc4e8588c220451d5922e31c8d95258434c990bb2245c8cf2ba5b8518cf1824fc588678bd962a48478c35742c5070b335c30cd30c315a1a44e90b31c08957483979514388c70c25b850b0a11e4dc5f8c71a60932c631ccb1a65e4a48e35145683ea7254827d2b13145cc28bf2c24dca98539c641c368c7292a78548498a951431d391a69985855934501))
(br 141
(br 140
(k 7 23 0x2bc132458c12164cc9497928623c5c8b104896216260979252549ce404a88b30b734c4ac598c135c6345744dd394cca285598e42c31d610a735c2a4892e2538ad26a524549891461743e8808a25c410839172224938e71117244c9222162a44c96e111264c3101544db)
(br 136
(k 8 34 0x588a113a6846d86984893326c8faba196588f314624d3311636c429a1182284550699431ccb91331c6d28568da25e4dc9f8d7246ab94f02456d25e51ce495b5248d04893326e4bd4934267cab88d352b28a4abe2ba6387116e172524388b734a4ed910b2a92b08bca4e1763cc51a6a07308d1534d57947cb3863a8e23c5f9172c248c31d3714d4fc34c9129e404369571aec085c93313b55c2c52b22e2458d2e225e50c55d1f30249cc6b120d7404738999421c4658b118228c5baa211f36c50d8d0ad4cc979471614fc808b116528e53cb88b32026345089b2864fc97a56102639491a29484585c9b614936d331f60e339cc728e0b32852906d11a2bc5f949091615010559663e8739822a234c5f8a730c5b86d8e326539)
(k 9 30 0xbb28a6246d8999ce1720db0dc999e61245d811a429251840fa95b62688c0883a564bca30851a23a82e4698e31e6274599471424bd8d27eb0834d6128a1649f9490922f24c8da04cb02799a11460f4ce8a10d1624a94a43cd751895741454d4a994917e6191a1c4514b11ce1621ce449e61e41d4a691f4cc2243d0f34bc1f4ab0235293cc50889204a385d86d07a1d5790e716e2fc593444eaa224a4d4c49610b7344c70958c6a5242cd10a92fc5d9370e331cb0ae20b91e6265291611c5390c70a910e2dc4b8a118e495812e230c9c839c5f89718e5549ca525c863966694ba859b1a29c578712a2584ad0f335c3026d53524a514bb92f2c22c2b28810d2624718a90c26348f90b13a284b88b12a24884d4409a92a651c438ab544b395d1722645884927e244a292b02b4a91869c89d2164fc58a66608ba94745c49c948459e614e5492327e1e410e548c7146244389391ae1d434c539560a74e48d0c74ccdb06b94e47c8912927211a2844d8a71264497125e2cc5f9860c72725496e11229242ca945c41c8b8a79e64fcc117918d4a4a49a20cb1e62ec6188d2a649c6ba8a45cbc8a2a9248c578a33125889c98954501)))
(br 147
(br 104
(k 9 32 0xb11321768f8db2462dcb1947256244aa99126a1de39c6d9124942ec3cd511822ba3a82bc8954c958915045e45f8af1a64949598d2ac41ca711f16723d3107942c16e495510ea4c48b88ba8e1ce2ad112b6174224162449472224789914639c5f8ab47c24a448b220e5385ba160ea6d9355a442c594ab5840e24496d5a41c87790244541089176a28a0889704094b11694d45956114d11241c3a961216c88bcaaa23e6a55d135222c48b4a4a56cd28928f22bad88613926d427d8d14e5c8514652228085b98e2829b81562ccf31a61629583e87218454d7933a29c60a626c44882124616ec48c49b65749a889322264a90cb0b71724d50711e2cca894515e1762cc5185d9968985395651c51501040a0e588858d311e28c578b917651cab9432fc36d53054ad263850d6928a5445895339c18eb49512da9f8555073bc32ec385c9a62d25056311e26aa88b105d2c241d5313539c2c4598b70b75949a9514fcf305baa21d52f1691691e62cc6596d1ce468594f32c43e88110a2e4508b4ace0fa6d85cb625846c43144529)
(br 84
(k 7 18 0x2ca5e45b8992d26c4d0982224c68610ef2ea46442c518ab39c27ccb0ef624495350f35e4b115a2047396911a2c455a621e64c947112685290a6a56ae8638812843cc5988915a4dc638812ca488b91294e412c0fa5897920e184639892dc5391924645d01)
(br 154
(k 8 29 0x39c798db2c251c5b88d0b92646789f2667992528e32c6b8e716930a8587397e23e778db1f624a67a822564e47126e2043089ca52252509a5081544d884c8491566947d92b1022e4ae8a0ad25887d06905b8fa53c608a11964e9511ae33c285290cf204599371721a113a5c89914453c39ca78c12a6265b32fe9c839c7d1ae5886794b29c5a43e91f34e53cb78af1422d24c9472a633c3c86126e20462d394ac4cc33d072fd110ad13928c949bd3626943089d16e156b487d1025146598e0319ce888991126c4d28b72462cc778fb14e5146d8cf2168b84a4b11963ec2c8db1e630531)
(k 9 35 0x14e2162c44a436cb9162889250fa0f3445511124091917e3046b51711740436d39139232284c70205111b48c8b32fa5546091713a0da638a11722c4a69514fc1114e51113242c8f8fb22e68cd099729651cb995b6a4d2995099464a199d06d5b4c889ca4ad697d29a5545c89d1422c52b129141204ef1690ab504448a134a5e4ba831a95867a2255a725541534e458956225012fa5442464f96f22e3ed3f0910f31f642c50966b0827c838cb1e62dc9184911e3ec4ca729b84e4a1107404c70792321144c90b1126d833c2ec6d8454cc7da72284445410790c45b9252162221c917232264304a70c22245895534a5d4b90bb19e284308892a22c4258a8a6e48cbe8c73bc4649d0699de31cb086399e7249f89d22e40b0a0f32e43c8d71625444892b0fa3ec8b9615140894fc6a52b19e42d410c11769c8a1072166918609de1dec482598e051304b110116248c67a2e28ebc8778b724651c6b855a3e58448d0118e8c8a38b713ea885b95113351c4c8c717268450a4a1230b739c8b901464bc96126e2744c8b914551c638808b2284aaafa1425044c9b609f1f4658a71191ae8b9a10f22d24784ca7228427c1249d4fc465892a222e5982cc91132b088c89936c4ac8f94d2a656c8c8e70994cc928a713a2c433c99a2e4fc599472c25c88c880aa2be87989904299e494b95e42143a89d12263a220b928e2657913a33c44902ae8b48c11de33c4e8b128a544509190b15e531))))
(k 8 27 0x6d8af22220454aee2e435868a264d41dd671c633d1f2924e413271a3218232c9c91924a25d4f2522ce3ccef0d10d147ca705389736cfb0d119e3cc7da5e25e53c9f91f17630436cad20232c88a46272464549510cf3cc988cb1132ac719011823ec88a8e23e2ba4fd111de4949a8c3152464898cf2ce29c598e32fc4bc67a160ab2ec4451f0d215e448510c21c417268982244568898ab23e2b4388c130a1dc48a562528085fa1626c4e8559021014a4a927233d07)))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000004044000000000000000000000000001, 0xc1008000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000404004040000000000000000000000001, 0x10010d1049010000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, false), (130, true), (144, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1.result
