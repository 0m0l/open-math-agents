import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000001000144000000000000000000000000001, 0x1d500a082000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001000844000000000000000000000000001, 0x1d5108000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000002044000000000000000000000000001, 0x15dd008000000000000000000000000000) :=
  ⟨(br 91
(br 133
(br 119
(k 9 26 0x4dd412ac478492c2628a110209a20497242256388b08c5232144389212aa52c458f228c102144bd2aa5c84094e1722e497092154b09020bd25e47d4d1e44dcc513f2acac89b91e10292892aaa11e5a84c92522c17aa08a1222ae8408690f20ee5285294217c628ad1361c4bb3641722951d1554848f91920abc8a084086b0812ec8f93b16a5e9214f436415d370bd23c458bb0e2255510ab0b926e3e87b0bd1dc18a9b8f20d24189ba66156248670da2822ec2e8a088e0fa829212225ec4689914e5544a86d2041b259916116478c22228a82ac1b1261745a89f0ae43c5d83111e294184513225c4509520bb10e4545689b2a25751114a414a693a13d22a2b44d8770d221c9f861099a9a879024dc13d2049094109e4984327e5453b0923145389d89da6e5d82897922a545591612e21ec599912324844d8bb2fa5445293a6689285d8ab4ac2a44ea7a1268f8b9088a1e60c8b0bb19c9b84588352c9782f4bb4cc22cb31251264bc2a53316a544908bb18b2848885c96622c4dc45a8620a2cc9d3acd7)
(br 117
(k 8 28 0x9785e8d912622c519232225bca9a9e27a8784115a58423c8791d46453d5510f51c9f8bb08e8fe4743c94b3648a89707715c5c4b334c474bd2ae172a986ca661ec5485e91d29c29c5851d25e9d89d1612826282997607717a29d4f22a474a30a50d9176288a12d422c364d30bb2f44e8c535655ca9a469b8364d316a54c1a6bd91e314828bd0b92cc9d8a31ac43c5c8a0a6ea1827a53a1e3649f8c526c0932645a8bb5043f891a9e2ba349812aa50ca694726e2668b90f10528424c264d94742e4508691028a8a091d2344f52114d142484559714942864848b0b34dc9986ca460ae9789e8920ae5d8b50bb2ac1b49f2f450c55523444d7)
(br 98
(k 5 14 0x2544ea6e54cb094522e10f274990f222c484bd15628c5c88d)
(br 107
(k 9 37 0xee4797b12a4ac458532ecbf88d13a4144c88722e61cab8998ce50c3587b16624c0f96f095877126998a7a4e6bccf86b0f65bc274b322e24e458fe2f648cab84b0d624c1985b17c4ccb908f20c0fe59b1e0512cc9291110223ca999b0ee58c4d85b10651c9f13d17266c2ed3747c2382aea187d12a29c9286724e459530bd35e144a68990862e43c8a6286b183f01655414c4f0ee1375bc7b0d907e418a793617c4792326611659a9617624c13d234bc0c22a4bd19a2d44a871153284265510920bd534999432aa544b92c20fe4e8a68ce13a348a184f46124d0508f234204669210f617a4589b0921726ca3a11623d1102890517a29a6e2e22f4b343c027a663b847aa622c4387b08608c9b97648cab94b16620c8b9561154dcc292129e24c8c92b27a22213d265375044945552b2325f48a93d63c2049ea3e31a2e24ca8a1020f24c93d12a8e848d1923a4ac8885711a47c5aaca414414a08ad29a5c85093711e4145c8921021522e5650994dc908cb16a29c248a11b21a4469152d615a82a2e14232c2ed2f08d3645a9172acd3)
(k 9 31 0x9997a49c9b89510623c4f89d13d2de21e13e4f4509023f90f2ba45d3706606610c8f14ea785d8be1b22ec4b27608614d6313750c63c1dc3f90223c4fac20d623c8b90610217c23c8321e49c970d90ce5988788f15245c8f8670bb26643c54a8a2d49305092e2465287714e264668b5166438939050865342823e92114d1c47f09ea9a114ac9211425f46909345c414671272824844b86b0710745991929449c54915166334504970c22844b13724a0771a54d12e2cc4991f14a26e95a221052049593f0824444783b8d25d849c998ce9d83b90e4e99623e23c8b11f19a594c798726627d531230b30fa21c538950f61dccb89311e658a52a651c9d88b10652c8b95623e518b911914147caa97d08d4949e88a8888991dca082ba4e1b2a78ad2324f429c2b94a2b224a6e2461423c8bb21c47d0524214b14aa7919119414294a12764f4569610824854513b4ac47c87a3a11e4647d91d2ca1ac9e92b2762ec49aa645c29ea0887887a76a288c8a7296298ad2f2444aa88fa9a256908b08cd1844acb3a4611943c7da6629a478504d924627c538ad22254c5351f49c8a89988caa651453d1724e9e8a084ca56414a697119a4846c97d05319a2b8ad22247d2f03e9b229a5286b05f47c9d8a712a0d250847d8d2b428456a2210e1769d8a51b2bc9154dc8114b06b14e9786cb0254c4592511e2cc142a78bb0d61026c8cd06ca9e1048708f44436420a5e9b9561322948295508223a29ea084ba3e43c9392107d5ec918614ac8a89791f334504d08aa49445c9d9051269e80bca55341fc2a4931b25688f8da5c9a611e4143344e90516a5f441a1e5144b88b10e28ca98ab1722f49b)))))
(br 130
(k 9 30 0x5385d832cbb2044785d89334c32d2308f2bcfb13614e6b9f648c9f89e9766849989b15e2ccac951133264a089e94a25c8c91128e2345193a0a114e254cb17a1244d95715225c9d9472664dd1710f10225c5289d17a5145193b2662ec919b21f643c6c85512e28c508b31362945e9720ab9f65a4451524cc2a8950ba144468ad1662045c8970fb34c6c8a34543ec699561372044595122247c5c84ad4711a21c3d94f11625cab93f296559790bb4548b8b313a43cef0ad0d312f4ac8797255c888a71b21a69187d91e2a4508b313a49c34c8a9331ae4accb13324625c6c88d15a2945c8a322e9b8529762ac5e8fe15a29c6588b15225c4d9371662ac4e8ef2fc47c5582ed1f0534cc2e88d2f21425185647d4542a8950a126c2ecad1232f427499a7a142579f611626c2a8510ee2f49791d27a5c88f92324e254979192562ac51a76176284930ef2cc2e4d321e0fa6c91731c1260ad2ca40a7a1c4578a522227c9d11a27a508991723ec5e8d08a0a7a8e86b9465e4598d302ca4e8c745c8892b0fe5dc8e85d32c32c498a51564f4bb0cb2f4a78b31a64bca184ad373ec31cef4cc2568c97e0e235c95ab21fca112e256519433121545984ea221025d84087222e9d84e8fa23214c9507d2461543f9392e4698698bb2ee6245c89f2b42045d0a218e5648e9320572744bc990ba6589b89d2a44446593b15d4bcbf4542645293f0a25045e94527a34c48d331f644498aa20bf4ec9b93f29c256988a10934bc9b9913025c45e9112a223c598d32464750f07716527e51cc787116634d2b29a554be9511464cc9b94508148c204bb0712562848b9912828e808a9593a48ca88610ba8c848c81142264ab0b94544cc8f364eb)
(br 139
(k 9 33 0x810cb22ca388d1724543f9ae1962e4af12e14a0b95942d3647d13c989331653342845692619c16ca908b25c439272421b49d9021422e42505946cb02408b52425543b0d91022488392129c554a696330e5a4c998129e2a6ae9371651b223a86923256b792143c16c2947b1422329b91115e4ec2489d92b47c53a8e2f60fe54cb2a3e23a538cb2722d4ac85d14b1724648e9c1082484939890a2504988af1ae1c45a8ad3653d058d1f242534878cb22212c9d88715e4984911d29c6c8a11841025ad331b222c4b87f14a5586c91111a15e4f4a12ba222aa8ad0814c45c9392e24351534c09e6b88b0fe29c8f1de04c996196459ae4e85c8559ae5e812c4c8a09394ac5bd3317249c55857a2a53c4ad3b0d917c24ccb27a21cd313a51c5e88f31c32c498ef26c4dc18e9589d26232c869372722e51529a504282218a70ce1b43e8ab0f22d4479752aa222578c71652343f8231a62228a853a3a22218434c8d0d3204444af25e2ac65cc722a29a8e8ef24c595391412e53314d28218e88a4627255445463ab2574a68ef11535c9094f26226631d1118c53c8e85511e2e4568b50a29e82324e93723a4e5331a62ac5c94a12f28227c4c87d2a44389b0da53c9593715e2d44587f12e5749197a08b142234ae863126278070ce2b40c82b0a51fc35cab07a15a1f4b295e262444b506583d0c6a593a07d24c970790e2274c493108a24c2897213d24c4c83b0924dc1e44b937204bd09d2629184687d16a2e4aea1a1328a9b27589884c89996517aa09193025744b92127a4545051d3ac474468e220e8890f28620cc5)
(br 136
(k 9 28 0x9904bd332eccd98e4fc6ba568385d96a22ca889995653c4d82aabd94d29e8385a8c712e28c5793f29e5da6e27c554879334ec18e184669a62f4508972ba5942848132c50c34d6516a58c9f8a691d22a998c713653c9293113e4ec93a8e21e20e4094e2424ac9d1551334acc50a193b2e24bcc71461f45052b17a21c9f8a51ae0d24ea3e0ad14a408c51362745597e27e23e4eca891516a60c4e85594329a18c9296323e4fd470f627c60d370c728e4546b93f4bcbb09355c4ecaf0ab22a234a321e778698485075348a91e20e1a69b9672aa4949892b27e53c4dd270a52fc668a728e1a68f88b1462565589b17a3147789d52c3664bc9b8c72e2698ab27e50c6b85324a4c44d94f1de2de22a31c6c95622cab94b24e2ca6990f32220e99a561769d86bd0715a4cc218c529e3bc9da3e06134c4590f13649d7b13b27d53017cd347c5e97d1b21a69b89d98a156ba851cbb554334a30cd35c34cbf09352c274cb0d34c49291548c34cb30c6a4a50490813ab29b2b097912b2fcbe84caa21ae4ad1529a13653c2d451d2317a5d98e0511153bd2b14a2cca59511a62fc4acd929a35d5505e96527e2cd2b15a48d311231654c4ab0770c73bc6593f16660cbca7627e13f57d2b2862aca88b329622a594a68bf0ae234698af1322d49796f35d3314e1753649091d2662ac29d510d94542fd5517a24263a0e2964cca69572aa53c98891a7e3bcb98b323c32c4848e8975846b8bd0815f44fc8f43ceb)
(k 8 34 0x1764bd470ee5944f95727e10c9c94b0d94ec3ed331331f64e44ca7a0c26287d9522bc07e5d906102538409162566b87f02a97625c628a70973649c8590da1e44689915222c3f8d72ae52c4f8af24c22cb90831ae314468a71b252c9987f2ac2042ec9598e4e49b9331ae52d1f0639413ec6c821cbb4dc2485725654c5c85c95628462877aae4e44f8af0fe52ca306c98e47c6ba4e11f28e27c9399118a6042ed413ec504d917235d23052a7a24c5387f28e3652109e9de878779662fc14e22c358bf27e26c8118e25c3f8ab18a658458408a70fa6c8a9062123204bb16632c25c4d8b311a2643f8ae196999390610a74f4a113e64450d710fb156a08bd8d92666444f9391ac2acb090724c4f4c51611614f4999431b25c4c88c5594282958b494d5947d9072421362853d31ceb)))))
(br 94
(br 133
(br 107
(br 108
(k 7 22 0x4cc41847916124812463bc3d8672ae43c9b08903e9764bc449025c40ea8e2d4504908821164989095a0892ac8d03092e3c85597216a4c84793e2422e5510ab2861fc9786b26e1e42ec7709927c5a86511a2b48da2210322c938891022ec511412a26148c8770f61fc4d89f15a124415610995145c9212462acb3)
(k 9 32 0x54c3489093d242be91729c8e97128226e3f92f20454d6b28613699823c8120c0d62848f17129ccb022c8129c7906316129c3903f8a72fa52cb790223c6592121e4bc22d5324c898478a704094e9e8478a72565bc7f15a4844d01d13728492a8e31a8889baa214224e888eb28e24ca092f0724f82650f2cc1161353d2d2644909452920aa4989f28254424cb31320e4b91810eb23a1749286713e549112a24ac9984591e558999812e250ca096b25e44ca38899333ac8192b0659025f4a09812de26c4cd1b172574898fe14e8f89f2a2b28a38184ab22451c990b31e45444d03e8c2044568311321b42097212607d24c4589b53c3d84999654c9b91b0d6256c88692e21744f831112b5824c9928451c8f14553c418b91969e96b07a574a094d0ee23c898430a708f17229d3d2a4188a28909050c61943ba7a4acae91329a504470a9a7a5584387d28644ca6912282495a310f28a49c9b9472824bc8fb6a23a5056f0ab2ba4f45387228228e5389a08b1b44787b19619c438691361dc3e90507a50844ae24082ad8d102132a8a222e25044ac9791f2e4b789f1632ac52d132a62a68785c8ab46c47aca4b85948107f505230650a123c4f8a8a6e0a27585091611e4b8b30920ce5585594e09a8896a20a474a69410ba152a29b52e2137534a2823ca90ef26d412e2408509410d226c2512128a448a28408a148c9591f116b28a282524220c2b5412ac5744ad452fa44c8c855a926d4a69650894cc25d2f08923c684a1242b0823c4d0330fe3088e91247c4588f8ca1dea99261671475c49197d0925a4c4a8a53412630a921c8bea4a1021024758923e594ae93328a46c5590523252415451040ac2328b5081902485411452424cca491b15611c5095a081584499121de53d810814dd3d05689a2368e97d24a505110a10a1061444ab0ca5042c851544bb))
(k 9 29 0x1462844946c93d2049b85103a4ec4f8409127784088f29c444790a09024442856107d902449652a2484a510e49c20c5a823c54a1e1f4930d61846282a46712e53843040a8a2d81e4b509b2a4539131fc45c9f9632664bc9d95128a1fd6109712648c9791308616c8b93b24e29c3f89b27c2d4a291b21c2483b8a513644c1f4c52c221ca3027c890c28f97665844c9593b236154bb847a8e7787914a0fa9b84790e49d530cb30221ca091708f1fc1c8652e226c514810d63ec32d210bb4f432d6518a0c2204d924e10627c47a1e22c6905189f0fe2229b957266778550922d4a585111a294908528d222c5d82b9421de7d92707929c919660570b31945493b2fa124438a724a27c5a9de0ef14e2a4a5a3a5448988d1322d4a988b24a288a10a146c8788f9464845851124645ceb0fa24c4688322e778552423642796f07f4fc5a9570118fa5194b0ce1764b88b10e09d9029e9492e253c459251421fc4f8b32a24442ed2f242758a289713e4948896529a1d6548a896a4ec7d88b1464849ba2613d2ec8f09e8613bc9092b1f64d8cb26648cab0558494eb0fe40b124dc29c284ef0ca264469230742ed3b10e28265853a4e0cb25d1f065156358a091f24a4f8a8829d1732c918a523c458204bb28c32c464a08cb2ec3bc6922e288235410c2284b311b0814949b8c54450308d92b3bc4f86d0f2264478a31f62a28792323e49cb9))
(br 130
(k 8 30 0x1524786b9370af152544eb156538a88ab11429ca324626e2acbf13e29e4bc2591d22243caf95113e2ac9d86328624c228a332c3bc9592724645c49cfb21e35c4398e040c9322c4bc919966b9271463ec548818a912e63c4f92f22e5143f8d73bd1f1031de49c9592f22e4ec918a515209f35ccb1462ac7dac614e28c4596614526e29d0327e62ca493123a47cb791b1412b4d751c5189f1964bc5483fa4e22627cc72664ec26c2de43a8e29c9d89f15250ceb07d2bc26e29c548a52729789ba765bc8f81908a2cc4f9de07d141184509de48c8d90313e29c224af2220e4999652ac27c5785d1963ecb48a31d60340c89b28a0f42a9312221643088714a14255aa25d83189b15e28c598bb2764cc26d2b13d40c565232a247c7d86ba4e1f648c9398e1668989ea1e20626c9191f22643cac8eb4442cc27d03464d9)
(br 139
(k 8 30 0x5949788d286464558bf15e2050327620632d330c7574d6853a0e2c262869127624ca8638d750411665ab214235d1309ba068f862a4223e8886b889a3e4ec9f89724e40d4d1430fe29c9e91b2de49c9992b24231c8985595e3144b9b215e46cef0a194e24c958d90f2564528c51de8e831c9b9968782be57a062acac9131064449182e87b13221c579260a72ac81053a666585488346c2828f9330d711a21c9993b24c4b85383a27a2a8be93b0ac5951315f0e4358cb08e63854850a6627c5789727e22c285032464d85794112606963ca0a622629184cab20c4d292131429c3f8af18a14a2345a87f2624cc9193720644cab364eb)
(k 9 29 0x41c81a665740a731cae953296d091b24e27c5188f47c5348f8ef63435c810408792c26b8eb0791027791b15631cbe96d0c71d62ac4092310e2bc6112326cbb0ef24a17e8192f0821543e9372462069391f23629a8385fa1e2d43bcb31032364c85d94a26e5789389f2462069284d9d61d65591f21e2ba8991b35cd90ef3140964b8a50ce1fc294338c61ec458a31365d8a90fe2943bd472322e42ecab0bb3149306314a3153f0559de4389583d94222c9f93750c18e26c5194f2c6294439765bd2304da0e938638ef47c3bc5597e14a8794b0871072462944b97618e8f9211264bc8787b3ec18e498ab28e47c528889765383ecab2bc3ec2847da5e1766b9662ca48c2ca7d83ecc72e221c5791f1de1ec890a9314529762fc6b8909b252c8893e0638f65d89f24624c1f4fb10e1764583e8a62e43683e9520c22ec7d95e1de4c89c94618e878b317e4853b0ef0fb24c4d93f2ae49c5986389329c3f87d92f1724e48d8af24ea394b26e43c46cbf12f35c3ed232422ac88a661233ec314c70c65944ed3d0a346c8c89b0fe2ac2ad3332c2fc48cbb15e54c1764398e1326c8a50bb14232c6389b14748c5f8c628e50ca7065a6e48ca318d14e88828a5d90231c9090627627653a3617659831c7b17e2bc5989b4cc16557c549421944d89710e32c234a2a3e22c6c86594e102878c514a28c8d8329662bc93044899222504c714e4f8919330c52ec4b8498a098a5484992f141314ef0c522c2ec584c51243bc889233643144dcd928cab3ad1d))))
(br 145
(k 8 37 0x594638572724c4a389f11246ca98930eb4bcc489513345c6c9512b64ac5990b1422d42fcb90c744ca68cd1a6474289410a1082a5e13c598cb13e8595f16a20a4e848aa22244d8a90a94745f88ca7e45cd710b08f34c5087912217e3f88588e1dca5939069a0a5491b22622c5682fc9c941242284be95321a44c4d8832665d9d62cc938d922e20a5c84516a334a504e9567d8758c722e36453cfb24e5046691f21e468b7888a2a224a58a92a242c35c549a640c8f90f22e49c438cd264838c5)
(br 125
(k 7 32 0x9593f31c4d93320623c1fd1b14a558b6a262a4c487b286544af9271961b28f855a7623e8585d89f34c49cb311f24d0521e41c10214e6c8ab28614e4a85793228a5486c9665f4489514142bc930d32b4294eb21e14a7790711a5652f0569072725944e9212621c4a515e264639722d4628cd)
(br 131
(k 0 0 0x0)
(k 9 32 0x18124a01f48113a65b0222c7589586b2064dc6c9721a63f86c8a21963484093e0c6598a396a3154106347424c6c8c53bc102c09510a22849d86591927c929331d6315590970c53bd3f159196898348d92fe4bc478a320628419a8e88f31e20c474d935c8997623a23a4094e23a284408831722644e8912ae23c4389704b99640c4587f45c32c438b534c668b32942b41164cc6986b0ba34881282534a8850aca1444b8d913e2d44c8cb0b524453cb311355cd713a10e2ecc50d94fc2fa44cbb24a5044c88313652cab95b14e4ec9f8b33ac474a54443646b93314e40c338890a228c3f8a9142244408a50991422a4488811261fc448a515a6991a0d934c2264c89d45c15e65a064cc59831d132ec22e8187f25e4ec5c97e0812742088728e2e45d88b27e244a904ea324fca395b2924dc9d88911e22e538d92061022364e8b92fc12cb30932ec4dca93ac5b46b8569a62ed1108b9d636431d132341a68985395aa8856895825cb913a979ae1964f8a4976126a884bab247432d3b0fe4cc35ca727e2cd0b040976204c293a1ec6994d28a4fc818b3226c98911152625c8478fe6a42757d1164ec2eca71125e460440869276504205314f42ed5115742c2b5390652828e834cbb1162644a88d0fe2cc4e90b20654824cd71a68b9de13a0874644f87b22e0c4bf2221fc3ac7787929c32c9310349c40c990bf2cc89840ccb364096514b594b2564cc9d8932de54c9d22e8f8758ab46c1b25da161d642c6ca1e1765686c9160ef2ec9889d23e22c3c8991665c89888104094e8c885a562bc1f47108126c47c9d8932fc60429cef5e43645fa220bb266a293d2722645799122423c42c7111254c5d931544d30a70a734c4f94b09e2a48f90b119364459225283129590b11e294ab08118e898b312b444a8885a7a50c1853b12e1d68d8a71152643d89f22e4cc2acd90452e435ccb0cb14a8182b88b2a62b4478b949c8f90f28505)))))),
(br 136
(br 108
(br 167
(k 9 44 0x14628ccf33a5643a88d14a5344f8494a48189b91643c939171265bca99791291224551b2864ac25e8d93735c46c948e22525380b624d290862d44d9311221fc569667582b849a365d85386b97a27ca590216646c9d05699e4acc71c60a342c4c95610b2ec33d4d4844944bc4fd0b33c5597944c164951132bc5748e94304e9269794722e15c4f8439562344a97e0fa4c4a188d3440612cc5d9312f44886931433c5788b1364ec758e32f28385e88715e44c5d8a511a274208592e25e4b6859a9a2ce4a821d133145f94126212a4bc638a520e57ca387712929c8b8cf10e11a5f8bd13aae8a6956484c91471a94a4a09272564c49b84697e2265d94b0929668592155440c40d3717641c5790f28e5048b92124e176978a3a261764a5431295bc2ccab08b31c6b851a6273838809750d210825ccab96727652d551676141d93f2fa949532ba5049890722e4741e44b96116a344528c515a29cba91d0ee978a592f4dc1e46793a0f24bc8398e102484ab14b11d4846289d0ce2bc9891738c3ac25ce32fc35c5e8a728241c8b92f1565744ec59a964389493129626c3a89d1322f46791731e57cbc97d10e5d4a98ab25e2aaa0a3630650c9d8bd0d1564ba9a12f251c23690b325049b9315341262342a85f0d21d44d8f221c5549910231c688af4540b24a4bd16642cc99810e214ca595d0bd264578970b331c688e30710ce4bc2651523a1dc5d88b2361543a98a18a6b88d8972d4204ab15727438d0728cb7)
(br 79
(k 8 23 0x1370ab1432446bac24c42d4d114b47c938af014d612f4d310b156568858c92b28789b90f26c34cbf0d326e8b90715126ca8ac25fcc290703497e28d7913b49c5651532235ca18b094350452d4d1155b4455472b617e17e2b89d4c424a5a9021922fd5523a81850cbd1291662dc4d9320ee478b52422945684b93a11e4845da0e1a68b91d0bb2048f8d13ac12e2cc4a8c50952acc90aa19c3f88b0c940cac91514e1925d89889d10641c2e85528240c408951225186295e146528ad1a616e6888b90310228c568ab2fce3)
(br 90
(k 8 25 0x10215546c3448125e5b85bb222b42dc8f0ca2742dc5da9a1791a29b9912ac48429081176b08b090b23a44c2884118a34c1492754453434a621465da9a5648b92b25e5d48e85d9d644c5989897e40c4a89d1a216e4989924e34c790bb04da16278eb16644c819272561946992f1c4534a58a3a0642c4755925e1569591333c1322c23ca9a6445597a1790e25b92f0b734423c9599e0a2264a68b315a558478a5a6ed4833d0b1944bd910eb2a65f4358b30575e56114729a5e84ecbd1a22fc578b099e1563acb710b40c7387d0e2ba82c6a598d2b229c93a5e2de52d0b12f5dc57855a3a22673aa219e1a45b8ab18a2fc9d0d718a2ec698af554534739614c525)
(br 46
(k 8 22 0x2954d0bb28ca89612fa29a6489929624411e6495e29c5f9bd18a15a28c8391b23e35c4eda92f4534a596f5d56119e3aca59031162fc628bb10b3243247d1c614e3448104889923c44cd717e3149d9791a2164a58ad2ac2ac5d8c95442f64c9ce1d613255869a5e2ec858b0a76176ac8e7286d38578bd8af2f4648d1535250b3ac2a081f94d15e29c6283d97a988538ab12533cbc98d0af39c9097512a5c4989416442fc50d610990fa244758a1a360fa988ab12515c59d410591242ec750a306a1644c9025e88d12a39c6884c8248fa234c50d315a254718eb2bd15)
(k 9 30 0x638d3155294818bf17624a5e8ae8ca38c4fc4784ca82194ad1293442625b9852065acad9170ea6296d12b1c64851d062a961d48b92f26224c3f92720633c5d8bd2da8d89f91d2ac39c5e83e8f23451510b2622ba3a9172544aca31221a6478a529615a2ec598c245c41c5713611e4986506122e3ac959563528e83d1610fa24c6b8ab136564812f424442d151266289d1a21c421c1e89d11652c518af18a146638a50e24c95504998e28c50c529d635c4d8519561d6878568a32ec28c63966087184758bb22c136a593a5b8698d716638c488c514a2ed0308722e2ad270909a65349385297623c43863a1628c89869a9629a40855a0634453440d31274cf12a2de216ae889a9649c52ce314b29421d6d19e16681892956093554bb0af16e908718b317654c81a9a21623c3b9070ce234af8a529645c4c8c51562749512912a2349789d2fc31ca0a3a64881897867136484b196f15e52d370c744c9394727e738858af13628c8b85f83d14a28c2a88d0ce5b89319e34c638c18bd0f64bc2cd0b0e214a2f4a69921042f4ad0af16e9289d92a16e8b8bf12933c2dcc51a25d8938bb296738959311315d44a9212ac5e438c55ab25441e8d147411e699371312ac648e31a23146b87197e1ceaa85590728e2048e99e8185987b1592ac5d8e315542c1e45f96e16e638e71a2255150c57b)))))
(br 104
(br 138
(k 8 24 0x35a55af657cb989f27e4a8150c329e12a4f8ab4142dd9502d2741457d09794215e2888a29e27d910619462ec439850e22e90b098a067386194f13e6786182fc9d27c3e8af09f39ca78ab20aa4828cc328625c718d31473ac3d8711762ac5783a96e1752524a4ac9389327e52cb891714257cb3aaa4bca784396e2ac6796d1432aa59c578411262ad492ba5691d06508128c6796720a18406c518da174578bf0e21f442ce716e948155312921881062e8870c21c45095f25431c7519e2b539)
(br 148
(k 8 22 0x932bc3e8bf0c32960f46494a2ac28ce70a52dc5b92f574469252865f47385b9925349385b97616e57a9e15e2946991e15515e0a2a693a24e528a689a25c5743d03893a928d314e1543287527c1466188d14d2ac7388f16e40815e3884997e2dc5389b18b28c47863abe5286d1765f505027caaa964fc9d0c22ec4998d1561ec1761864f8e35554330a1d43e8b71134159106394a24c294bf1564944f8cf1ce09e5197d0da2045d0c729a52c4b8828da27452c810c349c2dc4093e1865d8828a52bc15e2cafa2ae46ccc98d5c42dc2ecc315e9284090509e17428ca512e14a57ad20595ec4e93f25e53d5d2b40561f45785faaa5345b8c89561561ec5b863a1630c4f25e0f46143e8a25284d8821943686215a11e4d98510e1f4248510ea2bd39)
(k 9 28 0x528ab23e34cac83914627c3254d1864f8ae95669c6383e9461564385d8e226c42c4f94a13e1ec1f4c92bc0f65da3e4e8308c341406ce709d2fc06c2996e0818649c631d7b2ac698af23e19c3244089734e34c4694918e828648e212a27cc392f1562868591b2dc27ce71d432415e2ecb718e325b51462fc6186213a09a5d87529c2ba5089d2161c4a1949262414558bf146a7830cbb0e2484275250aa474828870da11e3a83108f2945384e97e14f18e22db51465b99e0af324538a31022ec5f8ba19e0478c229246845206c687114d2acae88f8820b41c83086a29453481061164c30c30c4414aeb6a31c414b714d53cad03a8ab17e49c4395f4941d52f1ce4fc4bcc68ad33c4a95b14a41427e4e95509f6352115d47c0a342c4f8cf23e4e85f86797646c718a71e41d51d15a415490950c42945d64457451c9519e325390b704f0756d45d91d0fa8595b0ab58427440c751262ac5d99e18d53531272216aa96a2261c439ca316e23c49ca72b213aa485daaa41cbe92123a13b33c5598e176414d313b2062bc2f88714a26ca5881a8e34d3713143c324eb0a68810f65b42d4a133ca9867aba2344e8a71d65551b081a6e564565212925a45d49daaa29aa584fada5746491342c4ec1b48ea6e51ca489d29e27c679071070ea9088eab240c4dd0f0554c45188da261928585090312a2b452a0a7181469c96e2ec578ad26e41433d490a51744095524218627c34d3711e2bc3a8e317646c324eb5344e42dcaf0ba1925d9131d634c174414ad192618c214d39c518d3262554b50b519233c9d47d79)))
(br 100
(br 167
(k 9 32 0x1c646c1c55325e9491d11640c9585997e26c2bd472422543b84d89523a538389424981c52914e51c9f0598e23f89497a306256899511c65d85789797627c50895122684538bd45c31ce70264b34a4254e342c38c5f90525e2ed370bb13e21c2ecbf15e2f4638e714e2484188b18e51c3f8459422bcab0ab2741569784f2f221ca99752964dc908e318e59d0706913642c38cc712928e26cbb09327c4386396625c21e4988b26e18e4393f25e2622cc6388b106535292862ed6112f21617e9588723aa883ace346c1d449890976414638521c62ba858bb17e1b48e9052ac2354110b07d2ec6397a12f2ac4e90521e52c9b8631dc5bc279832ba19cba96717e414368872ae52c4751b21e4e4a712920a5796e05f92224eb392f2cc8292b14e2ce5e89d1560e25d8a5a162f28984387941c9099e2aa39c3f90310e684bc89f1221162ec3a95538c4c90b14e1325e8ab1742064f821ce31264b8770ea1fc67815cb32445045d11323a4c88d97a16e508a71551329489495e17e2aa5d93a25e495070991765585d8995b4c5)
(br 189
(k 9 29 0x5f84a9072ec6783b9562bc5e857a3e1568585598a1c6314252898a0a421ec5e8c725e41453422871aba4148e921294bb0bc9864883d8bb20e5581fc3909a1a43692915e23c628bd0f449c990e72162ac978cf40c310bb2dc0c43d88b15e45c73859a165344d8a699e1e45ba962844e839c5fa9633c4140ad4b2ac3ad3f16647c6289497a1364ac6295e06b2ac2ac8f13226e5991f0ab3143385997a29631ca10c312944c4acc52bc242528859562fc5791720e47d6f1842cc5585591e1c42d92f1ce33c8f8670c52bc3f84ca562f5270ab13a38c38cbf11d2bc2fd4340c2bc8393718a126458ab2c6256638aea5e1d64ad0f23e15d31c41a162424bcb306133cb707b29a4c4a089297e13160c95aaa11e3f8a692726e5f49f92b2da50442d554842beaa94d18e574b714311a8e81ec4a8b2274e28af11f5744da0a0ba1e44995d226414718a517e25e38a525d83611a5344c8751c6574af93712a2dc38c8face1328e8578fe16eba94b12f252828bc97e1424acab1851042565d8e34c41746387d33c52c5d85f95e4c4978ab3143ac948af10e5ea725d92112ab093a1c6ae8bd2a642cb195719e2cc89861a4e39c49844cbb57c418759561762d9390718e218a838bd0912ac19c4e932818388911563f8b19370b6264ab9030da1e4bcb0a17a0f50f0e3156458628ab09d2ec828932bc2bc3149d20a1f4528bb30a4e5290e31222aca093719e4d83d8719221769490713a2ac274b72fc9f)
(k 9 28 0x1061c6529171865d94b5548586192f29622c4b8af23c17ede88b24219c47b0a176be8554a55d42ed2519e37a4948394e0a71ec390c32442442447141430c639322525349297a2542444c85395e1865d84797aa885385e9764948587b1323a8479472064bc5d8cf0d242c1c84796912a264909416f458452a525583e848a964c4a889525e11323cbb2422fc4c50508f61424a38ca691e2549099d5d4156b091f11a254908f612aa0b420c318e33c8f92f69c9294d15e2acd087b2428e88287b1d48d88b0fa21cba96708738c2ed130b71b4a10f230ca584d97e11631ca70750e210ea892f22e2365b81d4b32564bc8d9d6082a388f93f4c41c4551424a8508e32624acab8a72ac574a594d4a425223e3a85d286554c72262ac99094a0a2aa414bb17e5d4a595e0b31761e4c7296544948a71161f45f85d33c2846397a9c82e8af2261a48197510e22c3a8930bb2549b8b716638c4b96d0b34744e4ab0af2f455ca121e244c513a1220f24e8bb16123c23c930911ec4dd0711361423c830388a65981ecbb1222bca58972ac2ec5593111e758b0847a4e4dc5593913740c2ec7b16124c2eceb51c18a175610f62ec5587116623c759852de44c85aa61d68f87583c88f30c528bb4a423c4c8b722c3ac16e7593a44c3d8ab2fc9296e5b8eb47c838cf1862ac528a717e44c8b84ea9a296a391d11f0f644d3109112e8782ac9710716ea58861325448b04c922474c5055a4a4dca391307b4c50315721e4c47f0ab26e0f68288f0ce1c45f9762a22fcae9032626354105292e265290bb4e4e308b1762448385da4e5048585da6e176818ab26c9f)))
(br 76
(br 97
(k 9 35 0x6984787f126184858e3115414358d7044d6f69c829152ea5cd1f11528c2ac5198a22a47c899032ea564a58a355447c978e322e528aa8a36443145197529a2bc4d9514745d13a22a2ac42c611ae15a6786b1262a25988b1462aa628b715e474544a513a1565546289b1ce4ec28c9d0ad49c40ccf27e5bc898569130c23ac358b71662aca88c538c38cac89343c1462cd251062ac274ad1c656c898612824fca4a1617a8e88e94a0d850c8aa828baf62f64bca589d22a09d52cad14e33c0165598a2aa6b85eada2f63151306b34e45c678bd25e28cb09431ae2ad5d06117b4550509d23a5559111d3224551f4ac494d299531a3142ccb393719e41452d0b126286898a5a56314978628620870f4558bd1a633c3f86120a1d6978b324eae8629460fe31c7588717a34c51a2abda5215e34c2b4599432da254a98ab0f228d151166d431c410a32266288aaaa1993022c86b16e2ac678a314e2343c8310da26c8a971352948568cf64420a3f8ae96d2aa638c8a5218e524a590513633c8b184554628e22262bc554c722a5d4a58eb2b2474e34e421c29c6511e1b447c110ba00743f1047922623c6722e2dc4384395a43c558358fe20c9d0621756102d93a47ccf06b1060c55117a0ce6282091628c2ac7712a0ca57817d1ac5988f0511949d20a1b418ac247c8e85d17a4884e9020598ce568870ae5046b88b12240c3589515e3145b8a30c51dc478e20662bc558832824a44a91d21e45c629c61d62b457a721164d93e18a25e899432b624eaa8aa93a25e5690f1d645c3143ac9d19e4bc519530d68f8a581dcc53225843c8a322613c63aaa958679374e44bd1d13924c51d0313605640c278c742cb5)
(br 103
(k 8 23 0x12f2de46c1a69390322e3428d90b1c6a6844c5196a5588596e2a2958a688994d1d4c714921621c5350322622c4bca32742728f96117a4fcac917256da85449794a2b41c96d5042f41669b93b2ee4bc4bd6708b53d6135247c348d70fa1644e92b322948b4b42544509372d45389b0d32cc8f8a5a160972d4a30a30d325d290b54ec13ea8a0616ac686111327426c4e86131c2ccb71c69285bd0b1592a228cd32060ea8d96713924e7186390e2a25e83a8728e834c4790b0e340c5584f1462066b87d12b25e89828d4b28e4bcab8c727e94a4a5049c9852da6284a446ca31a613e2c2b391f16653c8708731cbd09127428cb724e16e718598d21422f83f9362ac244598c72b41a64a4b193f11e2dc8712638c818b30d217c4e87f1561854a47d31515)
(k 9 30 0x23642c85aaa8a9464748798a4bc3686b96a1e4828a52dc3f8911363ac938518a50b649c758a11222d4b313f20a23e10e7192911a22c5186d14f274414ab11d2942cd0b06126c454312dc53ca710b2d4c709788d8948b61dca30a32ac21c8b16a5b9170f65b448a960b74148b92f0f620c1889712252c5a8930fe2acad051a5614c3190706643c4b87b15649c8b94b1662d4af055a0a8985594b2ea5f4a695b23e2bc5a955272634a891722a21c5d045a163ac8288594644c9f206252454538971292943e830906102c68a313e18e29e4b96e2c2358a587b0ba4e48989f54429c651432261f43f95e1264548f0948278d65050b2260f49c84995e22630885a2a474938912cc2cd0305189b42ca18612be4eca39a729e4e48b92b18e2dc57a6e2525bcda89123a47cd386b11552431c5d3225b4c6a3627e1669285d2261fc8a84398e35cc51372c2474b52f41561d50b12f24c216bd93a2165a8d713e41c358af2b6544a58a7206738284a69492ba47454c97850851a721744187721c2089b22e136568b345447482a76252c889789325615c628b347c23c2b89b27cbd0c738c5587514e2d4d3)))
(br 148
(k 0 0 0x0)
(br 72
(br 189
(k 9 27 0xea19eaea62284978e717a2ea9b88293a42c39d4f18452d792b20c219e9793f26ea8889b0a2babe84ec85a56284bc8d71a627c59aaa18626267a2e0ad0c2858d318e39d25031c5285d06c4a93715e2744782e94b12a5b44e95514ab78c28f8858c32aa292545051ce27e6792f64c33cb509f1170c21c44692f32628cc319e628c6a3a14128e5bcad93130c4d9170ea2d45086794a2ac30d1d0a38ad30d2b12a27c97871a8647c4acbd1ce44c82a4e0ad1062ccac87f2de58d0b08f3ac8391717e26c28ce32620eb30c2b4c717e4e8478c71465586192a12a2fc9f1252562f4c51552ce4bc8289f16652d270958bf2a652c5995a9f8414c318a45c598e350c33c23c33cc706c8395513e1f46294239d1508113a2ac2f423cab226599430e74dc529530b30874ace305599e858858a62166b8978bf34c16671a4e51c2f49b98a087274389550ae0e29d9411261ae958cf2265e498895ab64745285f8b311e62895a8e28e9383faa6618478bd1c6578569552d503)
(k 9 32 0x858ee4ac308810ae1368397a1025f85592654c42ceb0ca19e8d81f4bf15641c9d0bf39c2943e8bd2cc30d1f0c329c46cd708f0ca35c5f8a713a5785e91d13e6984e8752541c44794225642c5e91b1022ac11ea599e2fc33c97137474285070bd40c49834c8f29c1c96a19e42c12e678a5149554a08ab1265a95d13a6386180c2388ba23ca515631c5090738c12533c5710723cb6849a2a1947188d09f11e6184b98e1069f84789d1c60e5552366281740e46394e47c3488d0c244c718b3494174bf1614146999d1260bac283f97a19530a44c518bf4943088135a414a099e08992f0c238c5fa4a415a75440ba1cafa071a9628c9592722e6344999f11569cb391320a6d4a897d11f234c316646c39cc7062aa83493a294b695d2b4ba97d2da564a488311626c8999e2ac718ad10514aa08958bf4940fa5f93e262a9827cb31d651c498ae23428d1d13114c4c45d2aa2fa2fc899ce2268388d8ab2d444c1d4a32de25c408a51561750b0ad1ce5788d9ae0612ac67851a361266389f0ae5e88d90313a38cb697d17a20e2fcb691d5ac4684f12a19e899550a662a9e17d1610988ba5e97d2b29296d126414ae95523ade84f89b1d4025b50935e4455511662545286794210f30c858d319e524a895d20646c988b314249ce313a3147b))
(br 167
(k 8 25 0xc7056a362366391317a41ccf0bb23453885947226254168b51d65e4a315e17a6b856a0a18e2ed5313e18e7385190b0d75548e8bba9a27c29ca520a408a38519760bd28c4f8b3454538af2ac4dc734bb1561844a8af54414631c8291728e4ec958a720e44c4b99e718638ab3140752eca689b12b1a4598498812b4cf2aa314828349c629c758af11a2ac9d0bd2ec5589d0eb31d2b2ae13a538e71065e4c197327e41c51d3b09310e62895a6e08731c4850720a2ace30bb25e31d6312b52c2aa638d723a2ec9093b29a8d89796643c534978419ae2ac4e8e342c42c7198923652c8389ba42216928598e317a54453a761465590533cb7)
(k 9 25 0x758c70c71465595b11e52c898d320642c34c454c72761565d86393644c31d1f07d10e4086991e26e31ca50ab18e6b97a13615c5696623a4c45195124245c3887b0fa23ce30c715610e5e98a0c538caf0438c52dc3f8b313645c5787b0d24e85591618e738be94b2de5642055131239cad90b0a347452898a0a45c8f88f95938c4ad212262eea68a596f23a1c681a7622a1665ba7e678cfa264acac9151fc4545598e25436895aae21c26cb314e1564682ed152ae51cb706395651c8d9d618e414ac9150fe44ca58a71562ece307d12f0ea1ec450d7234559460c73aca595b0f61fc818b32264ec538ab2bc564598c734c18e5b92f1c6614b687523a6286294b20a28c3c83dafa2b435c8b87d1561ec5b8639d63225f4b1a362928e8b31472c6ce8ac9762b51506118e5b43688f1461697a0492f42aca315e39c8289511638d514e420444c818a325e47434d1f216102958ad33c33c35d0b2565d48d93923e5b823ccf314aa859c9092f262678a696e20eaa95913613a9283b9ae19e958a590734c2dcc51a40a55e490a9a624979751024c4ac8d7136584958a72a642caa8c556c1466785b9ae26c5993712634c8e89554410b136478ea544208490fa1b442c6723a08f1d48fa3636a6397a5a8388c508f2ec5b84ed372268384daa62542f5050822bc598254bb1ec2f4ad0bb1a6718e70cf1762545988d0aa2f42488f2ac9f))))))))
(br 115
(br 131
(k 9 42 0x7108e8fe5194307e0bc5cc7719a25412c9f0ae29e3397623a5b88f21e25c1228d94e29e2d8bf0a610c50541142484a68952864ccbb27e1268b85d97e27c4f4a71332dcaf90f12125c4554711e2642d828c28c4b46c8b94712216c5f97a0966489cab253d631410934f42ed3321e14c7b09c8a0a6643c4895927e23d630f64348314d5ec4cc266498b915a4dcbb8964942194f5ac29a4e95e15e16e5051b1ac0815053317c24c4193f12a25c5f95619e504870c92725ec5e92528a2fc8d8679568986695b142244688d924a2dc5795121e53ca39590a54dc8b05ecc9156294998ad0cd534334a10cd10c468bd117564605252ec488d119e44d3b15114749553055a8e4cc9da9627a26e4354110d4fcaa88f13714e8b8899562449c9252b253c485470d914653cad9372b251ca111b54c146a394112229c9f93752ca89361b228a4f4a495d23a64c5592628c9f92122a14624c9d0bb2822dc5393b2f628ca493f50c4793721a61ca994b4bc4f42fa64a4a0fac5852a8a192489811722f4868c0a2a2f28d88ab220a91b29b85da6633c9c8b517224c9790d155324a1a8223656c4ecb91364e4448a70812869e89914328c5446517966429e978a32764f4a0a8e07b5148d89910eb389d95e236678a895b62c4e4a88a3a76276ad8911b24950d1414544e42f51527a4fcab47503)
(br 91
(br 125
(k 8 22 0x25212629e66a6611d28ca70cd49446d2104195e648579161169d8264a31728589711b19125d1f12f30c5145349299229a9491f28225cae91b2724c4c70a314e31ca10a314e25c8d97a21650c5182b52926e204639632765148da6625c979310a312e8f9a21529990b2c6434a999a2a68d8972ba5449891f11a2b4574a12b24a49284c97a2365388d93a8a82988f95123697850ab217cb38c715e2364d863a0a14d31d211414f4668c305313e1dc8f93d14e494618af12526c4a50b041af68684f49b46cc90812b4bb)
(k 9 36 0x1761ec454484d931c549a32aa1ec2997629ca98334c31ac4c86393a27c1ec8f1729985d8d15bc4cc5e9051324a4359ae316ab88318b04e9863d9662debb84bc5497654cd59872ae2cc5f06b9764bc2799f22a4fc4c94f2ae9b81864e8a90a92346c93926e23e5097618c4f8992ae2cd3b0bb1434cc47ca90962646c8a713e28cab8b911e45459ac612f50d4b05c88d119264689861864983dad63650f08fa8653c3193f25c2fc30cbb22c4f4ab1360d9174928752ba5c45392112547436537049a529c8174d11b29e8c58d9115464528954cc0d65188b2de0a34a4a711c2c68a8be14e5a8a0a3e252648668970c2126948ab5344550d049946262b18a6a7a59c9b86b9b217d2f13a1b29d8548548a74f45e82f5a73242d49b0d90c4868a08c94649284593d4e44e5290b52b44bc8e9425da3627e18e8f89f29e29e879830f620ca58bd04b29e4dca314f27a9988794f35c4ec8789f866a7690887a3a29ea586cca34dc4ecd115a24c63866b2651c62c9ba6618e60c2193b14643c41ac621e4dd5311d2662a44189b94653c4848b1af43c2ad5d28e8caae26e23e54850a425d82585c8498d917294a9e27447825a3e1662f9370cd48412ea7992146252a79a22c66382ed4f4ec4a4999aea1853d3726619a3b8b8a762cc5bcad0cd4642f5450bb146a184c8d74f419246a420cd28cd1494174c88a2a3228ca594105d0cd69c648a94f42ecd713d23a4949b09b4dc05e499631212ec6ba86146644a10a10933646b8d12d51b42c334af))
(br 86
(br 130
(k 8 27 0x5051f29e6d45089d4cc449510a1a3e53cc89b34f44f50f0c7ae2a2828533684558c711f51c534a8a4e226ab85094716b50d37063a9a9d9152321321c4b8849a8224e508b94e41744f5395f409a5c838a9a1e46786794229cb8891232528408bb1275044e55138a28ec790b2fa948a2866a522045591922a4ec939a22a24f48f8bb37a2829d88998e2769984c93a17a47cb91a2113624a9a2a126505290a931231d711bd0bd2e5471511425c44f4fb2052f)
(k 9 30 0x11b1fc5f9430a19324bc559261344ecbb08251423ca906124446c45c4bd1f1fce2995342464a28cf2041028da2a25e1844c9b20ab49c8c88b216a3818e528e22e46c88fb422d44f8415349ca820cd1c45c8a93422742589790228c3c91328a574a49792722457d1122721862947119e2fc6c841181204489195441c4d10cd18e5242589d1a2508a285194b5e410897a922648d05254d3aa674348c22364ec91141104236a0afa102a88311412d44f8a6a7213254879112344468727d8d925e52c3d86192246c3649313644c265912fa1b28593b14627c1fcab09135c102a096a22a5f8a917629c6788d1123445d012c8d51c4e9b127a5441c8d90ba3452516b2fa624364558b314e6853b1122fab78b7ae21452455d1710e44ec8b93327a6444b18951c4ed81127276a18a88b891317e6c49d9a12445193d32236442c5d49446c3189910242c6189b11229cb913e19e50844a720a51465094108912c294790ba364b8a9a5e843851ccd0b953c715a728a26c438792040d9910bf27c0a74948163c2e48913d3aa56c8593336227cc895d28a544aa9415f431d390cf1562fc3c8a71f62ecc88a91125045d34227a44c9299d2ba514aa8ab03609cc89390815f43445d46c2754d0451a23aabe8a889a7145483294f5c40d8a193e2e28d8792824e44494d0ba1c8408d10ba21c8d0cd22628a5548d2ba5345f851cbda9a4945d8d105a1348a9452aa614c78bf5442a45d19d644645411841645c95125e494689473221745559d1124e46757d29a1a20a8960979323345f8a91724f45da8e208578870f2684c09512826c84f51b25e494a297113e5449c95d29a27a504612f40ba5d8bf18e12626c478ab51c0e2a393204e618a38410ba448c88c2102668791a529))
(br 81
(br 141
(k 8 26 0x5da3a6c95d12e454929390a51c44e8951412a45082944b34433c9b05d29c4884f44b0ba12e1188722a63898a2619e6b85299a29a1a26389b23427222aa0852a7a8e9252265f8a68be9522745ca522fa0ba3a94d16a4e45496721e4941c91d252284bd0cf09d1566388914e172508d72642e42e5411412fa5a8cf0920ba948aa91a0cd5043a94a252ce89889e8ba284bd1411423345c85c96a4c82321aaea16a38ae2262928ba94322a5b45288d1425c4a98949324486789943481)
(k 9 31 0x345990ba5f4544669574a4a58b321a2aca98688a39725ac828a90714645a8a10b94c44a51f44c6647d899a52a08639135642344c929262414a58b91421d4b59192a633c59a6e2625e8468962b26cca39992ba52c5d85d94f1594a44a5472b65cca487daae17328257d1d2ea12cb18a52da274478b329630c89ace9988992962c4cc63ad628e8689caa62164a53716b2c613d58cbb29635c614af8d11ae24c89a66282bda3e24227a94a62a189c8bd13253454c93122272a088997262c8685453931643455a3a26eac85d94a27a4090b13a818334c722a2a25c88f1334a49b835aa6244869872c64c45595d252498d11b233c4e85c99a234414bf12e2522e85c9522d455cbd10e2864f4989020f6c38c48b958c2524c46895956d470bd31e0d630c638874544a4cf29a2745495627a16a3594a898272a09294ccae89997d26e4a45f98929ea89311425d86686685d972999152ae23c508912ba25c5485d96a6245f8871562589c93d1054c4a094d23a142a487110e50c2ed370bb1ec5393318f26e5045d9312e46249d11322a86a0617614a4a4b688f2825f48c94913a4142757b4ccc39571ae624ba88715625d210a190d2a6618d92b65248f9291ae2ac4b8870bd53d4b0b98bb474ac95d15b434478478a598694825cbb2ac474b5226102294898b536453cbd1294f4234669a225243899a3e7d8818528d62263d92911e21ca58529f62f46b9669789885c95b4f4a9a1e27a42c20cab0fe1544d85e95e2cc6b8bf0bf30c284a71761b2448224812d423c63a9a11242c8d099334534488c317e2ec908711424e833c2e89126440a1a1225c41746b887534408ea112122564558812f44b1a21a230c38891147266408ab21a40c435510cd43d1d0689860d12343893a6843e844afa644a887909d2a24c8409f61d42e8d90d92f4235314a525))
(br 76
(k 9 26 0x2ba61855a4e644a78a916a3646782d44baa28987da7652c4f454d51226454a18c921a4dd030a991e29c948971725e84991526e4a49d8bd1f622a488d915225c670b8a862ac5a8bd31c3ec31cab28412e5c9ae2ba40ca5863a4e13a24d5114e126226648a725c2745388aa0647c6392205e509661514742bc8988998e498c0a2a06b2a249a8221a3c86390e52c232498b92822a50511d4f422650c934a42bcbd050a5e52c3c86199a1268993d3244cc504c3106184818a71ae16a4a4bd19231c548ab1746745096d2aa604c88aa9263349e93725232559252535130821dc4189f1ae33c31cb3322524449030c90ee26cc314e19451cbd1561265a85aab2b880c4668c30ba1f4418ab5045a94917a1ca7242c27444c9e91504ea26a395e0e24f8d719e31c4b8539020ee33c4d96a1594bc5787b23a81863a160a584e4d8c928429c830c322c13aa88a11ae31cab02ac5aab24744f95514e1e48129a184578a68e2c08648712e22743c9490c9464509812cc26c5eb2215129c2bd2918e1c4cd4944bc40c5599e1365c85aa262166484999a1ec2acfb1060fe548649032f432a5e94e1f626c5a91309e1ac81883116388a089b17a2e85a8b935d1b)
(k 9 27 0xce13cb920c6488d12a24c3f89727227650976244548528cd18e2445497e17650c4a4c712242cd18832762585d8cd192464688c75dc2a4cf13d2865e8a18a108663c488cf1723184e8a149c43864a2635c2944089d18e5585dc9321645820cc712617a899f613d2ac294d914e1225c8c919e1568988aa5e0da668d140c13a0ba224a51524c4c89391425d8bd1223ec89a6617a4f49488d1ae25c8f88b10233c5085794e1168589f0bd15e4a4ab0af3442345399a09b324b30a11565a852cbd27a818334c72924948f93a57494986126598598b61666793922a1665e86196a2845486194e35c44cab12758c3644e9311132d45c898966262a2855a6e50ca490d11549453a061250ce4a46698619e59a96081364a18d712a2848f89d16a29c4685594a344678cd18e324974bc27a8191310e1e44b8a119e2fa7d8931412044a8a697227453840a520964685a9a212e6490f0ce2824588199a1333242d4a52922344188b13d2f4c746c8f))))))
(br 130
(br 91
(br 171
(k 9 28 0x11e4c98629e2645789f2e42bc9b10212a28c4e8ee15e5e86199222a5087d84f4c94ac2d864a6e29a6888117a284a388f8fb1eca798e13a4553f095986204a384c9292a251c4d94f2324e91615e8b84ac9d43c31c4a4649190c34f4a793a2f45092f28e9d86b82b49d30c9994e09d2bca911525c28c949b31924fc29e4999130a5849e9630f6c99732f2534909192de2529d9510864dc8b94b3061264e95626630c8e90f024d6130c5794110f35c7d8431314ccb914a11531ca109d45c204274751812644a8a13242bc64a8613a5384e9520c31dcbf07d15e324228b998e0a64b98314650c9b97a7585c8d12862544584ba7615c1dcc711e2ac4d8eb09914b2941884d04d9161b43d22a18e668ad0ce8b64e98609b23e5194f27617c7590213a2c6689521866b81dc4f90f19a29c3398614322c5b1022a43e85c8a910275861ac60c44ec970f63ec4d8ab29e648638638d63ac478a913a48494951386644cda6622a26c4ccc91ae508518298d60ae4b88f18e58c6b89b1565e91d25eb092b14d62c2b45f0aa5f4b794513a13b554508fa26c6b8878c398e61828c5b2ba2a4459a21672e26bd434a414c5711e2ac2d650ca298b58ca78a916343cae86730e70c61a7e24228cfb05712b26462d630da4741722d8ab5ec7d8d392e15428c568d117c4749f06126c6bb26186474eb0a31f6999268584d8bd12635ccf11f09da6e0ce2d8ab22a14a5494b27e05d4ec970a353d0b0a51324688594f18e758a793623e28c9f2721363ac908cf0d12349ca2e22e99833d1f2764cc8ba8218e2563b89ba3e5cca59862562566884c9864e4af08d2fce3)
(k 9 25 0x8b88593d0d145d3b09db4e2ac5989ba1658c9f8eb2961a22ac3189709738d1711c42c8b89e2f613347c5453b29633d371414f43444d0d1484878ba1a710b47447163174a584f3ec13a5c8d11322823a93e0e345c52d1f2c64fc1ed332b209e8784f9f6264a113b2665849b86109f2bc42da711f28447d0f27e5449e8ab60c4cc7da9e18622e998bb5cc2045c87d093172b99310a91762164ba761024ac90a1e0d74aca113b1162484c8b92bc2e65da6e1728b87d8bb2164782bd3b0b627a4c8a914e2e65093a25642caea2a256216758bf27e4cc518af38c11a2e4e314b1762b50b132276598550be1424a85794a166668498bb35c27c388ca8622aa2697930c2546483e9522644b94114a334408d70812f45d0534e33445c9792c60f2ae91d22a2659d47d430cea665745852927a29e14a518411521f45d53127e4cc8c8bd94f58c4a49898e146438c6ae618f53c75a7a35cbd0bb30c684549510c319ca0983156bd97631c2ed730fb6dc2784f92e152599ab0b352c13d6312b4fc8c84fa6618329ace93128252c9e90b53c53a76126264548a114e1d41d468976274a8b221ae4ec4aca6ac6296598c31454cc25cfb14b266cfa3e978b917a2fc9e96118e50c3c926324a88a115f604b1824cfb4743ac6392f4ec9b895a321521c49b8bf19a324b1a2e1f64549492b15a184e88a928235c669760c74ecb30b915a2ecc303346b9192a251d4122a4f4978a318e12917a334189172e56112b2849314e4c8c08a933c4ec5191738d39))
(br 86
(br 151
(k 8 21 0x35c2ac478892440c9261ae5d8a72f42f4a30691221fc4c8be1ae2583f98e1421fc9d8c721c284a90b927c1725e88a92221c5389f1765f85d9a217a598cd0b90488ba1244c83922434c668490ca3f885afa29c20648a8a1d663823c349125d82e88d34424c24c671a2948b59561725f9860c32448f87709a0843c8410d25c45489f24222450881274312509210f21262ec6906922451cbd09f2048b85d8b32265586388142c19a4092134c1c89e890a922f4638ba1266182cd510932842f92212231c5d9a21665f99e17a34c5188712e334225751a224447869932284598a592b21667847d3d31c5445195318e99824c992ac5f45e9454a4a5)
(k 9 35 0x204ce83112e35c438cd1722bcc09271a119e9084dd710b92044708211238867a9e10233cd12924e54d0610909124fc9c8528e242d7105a1244086517e31c18809174514c096122a4640252113a1b43c92b62415f344999490920c4209a130c4e88a2724ec598fb14e4549e89513a24c8584511a3449b92b0da104ab0d109a0c4209710d733c390894a41a633d211a427268440c93915216b58a71f61044e91f30c529470af35c4f4210c70c4604811661a4991810388612644685d3224649496124e61849a2a129276309560e4219490a51349094717e2ec24c8119ea084093919a5485d8cd13333cb68a2951042ab890a92266d0899256454a1122047d3711c2788d27217c5f8672e659c4b12709ba3e38c859510be2fc3388e26eb988fabe4f4a28b9ace2e8d3aae0ce8b89094e16b282499721269d88f8b91a2334408bf16638c1727190b1663345da8227a2cc9914211638ca99172bc2bc518bb1664dc4b89eaae4ec3c86911f204a3a52528b582fa56484ab92735d43030ca519a4494116614a5c8972721024a46999e1025086793a2a44c8a39564549f09c9c633c3b90326627cce82113a14a40869152284b894909f344858ad949484344909562457d0b59470934ec5b0611149b86998631c50450a3e1724889f15614b30d0b08910223c34840942504bb16621c184cf0822862865c8a929cbd))
(br 81
(k 9 25 0xbd09718ea98911a248438a72224a08449322342e49124226e6889519a1764e8328ee2164844e94e09d3345e9372061dd5907131c19ca530c2423349c8d750c7194d13a42d4706cd3728e8f8a897a17a9888f94748438c2709319a57838a061152f53913935c3b93e21c2344499e2ac1374c4a192b26654c2ac934e4aa9d111d6240489921e47c9090b284312b58b59520562aca528e524484b09310a50ea558a72e45e83a8a95041e4c70818ea29c29481aa2172558bd2441d43f8890ba27c538651565449904b1122ac689420cd206529152422845593a0aea7a8f99d2622ac909392c25f4a3a521560fa2644a8621323c91511a0e24e88187922a1749c88d0712744d0a513aa88cd0cd0cd294890a52ea484ae91527230c4689513a13a998cd132ce85c8a517e34c9f0d11325454905f9a2678528bb2a42a44c4b92f413e5c8d117e17e4e85f17a2a49109919e344a124d2f05c8d314e1c52f23e0ee5284704897229c54aae1744c98109314e2ec67867aa22848797a1564f85499a0ab40c498cf3025cc879552fc81)
(k 9 33 0xd12c22389709a2743c88913340c294b31762a40eeab9032ac224688970f22cc54a9a1445494a49c3186b29621cb985b1f640c4b830d1f34c2288d16635c710c318e12644854922274cf0890a52445d8931a40c4a10389260d811c448912944a8d710334c4b8a90b9aea674948cd13a124b309329c5d824956de855866912408448bb51c55cad8ab21664833c698a892228447176194244892666f45497a1332ec294c3166324758aba32176938249152ea4cc948125471e4548932f455cd127c40c5c5332964dc5451933a232258648bd15615881abe2667d86d1d61d6ab828573335391610b947c5e975272a485e8ab17629415c8910224c0ee5d8bd2a45845db3a17a2448c8ab152325750911b430ccd1a1524294c70c3031324548ab206524d11742f46983f92710e254c30ca204be8d729208f24c504bd14f294ce8312e42f49f0c72ac46515040aa25385e9121e440ca893a2a431ca10c33343ac8e93d3241894f45ea822044f91513a29c4497d4a41941d51511a174c889f0b311e5e84b9123345289509e9922945e84798e204a70c71d63b82cca18a70feea89e9f625c478eb2e635ca7889232544a38619562943b93a14ea485994214a2ce334b914e18ca199d1674ec3d8fb0eb2ac3acb30b952422a61a062850b584061992538c21428a830c438bd0820c4288590fa38cc72e4819331660c28fb27a5d4a38c711e285610bd64428517161554a68c22cc998e3156578648a708f2f48e93b25e38c55aa2022ac2308a11166b803f90e5c9631c6b08ab184d308a9512f4ad92b26e4a4da88b28e574718ab29a555410a7334548145471924f81a62bc93282948ab92b0f64749b8d320651c8b8b338c34915152284714e4991151925449e9290f22a559))))
(br 133
(br 91
(br 108
(k 9 34 0xcf19212e2c2c893f0ee5ec408a19163ac45ac24fca393b3a6564528928d75eca689f28a3c8388a22e20bd4947909e644aab02116a884e9420f25a8a1a2e15a8f91952c17b3aca787192e6448b91928a4fd4b1264384b88719c29e5985c54b54c338b50f60e24596314b20ca191f22e4649589323a878ac97b34e1c4c70b0a8a19cb192b21e4948e91527e4cc25ceb18e192718932b22e853d432ec4644393317631d4108e8948825745d8c716a2954301385e8a6294aca521dc2e5334dc585250544bd2823e8e32c2294454b91364087194147c4948ea32274504ab09284e508a0a56518a594529a69c29e3c8a590e24c8b05ea2a464a69461466389d1762841365d8622d51b0a322a2969492507a464439a229e58cc18286b0a9e2d54134a64c688a0aba6a428d7d12953450c431432c69291f115143584a0945236534ae9934dc47c3594327e3448d96311e2ac5694552c2f464a320755844e8b914a14aa08a111546c9f83c95a31cb308f01f2ae53c2ba9699a5e10655427e41a9a51cbc8c503152910eaa9476746489fac21a29d856882176998a7b42161266aaa5625287861541474296a6a5e282534468c93525e4ce8aab2251cd2993276584979335d409d5ed4b49438d7d0a08a5514b097146521)
(br 143
(k 8 30 0x2d269c6392b2e262cbf9472ce544408b526e18e46c4b98b55c18eabaaa19a6456f16725e5c82ea8a1ae4ec9f1575ec3353f176a08d110f15a4fc9585692b55cc28871414f42b49f0f235c6452f16f28627cc092f2042eeabaf61025c8abaa20ba205454a41c4458a3152344de9852d21029e94728a2d43ba4a0d74f431d7518b59c7d8d12c66448789ba4a13260471ad227aa28bb4744a452a420cd0ba5ed5708b5443c82ea4227c33858c5f25c1dca5ae24bc5d82e84e8a938d1b0cd2822829ea3a27a3345495d30638c9494112e4dc9794b2e2a18549a2648a592125e344568a51ae21c519421f613e5193f23658c2a4bb13d43ca5831c9d23633c5d95a14631ce309f2842a42b8830752646189d1c631c908a12d416a7193d25d4d)
(br 157
(k 9 25 0x181286554cd12a6741884aaba09ea285c88213a3b8871294944fccea9a19a2044a8d11668e89491d13a5344649912a3c84989d1922684c94a1191e4bd094a9612916ccd12974c2a543099252498a1925156908aa945176a884a4cd24256416d2534425c4689323a514418c52a215a6889a1c65283b95546c52cbd0994bc152268bd14a9e8548d119a2ed4d1745a42f4389a7192314568ba2561899d2f227e90843aba27a97890a4a534c08d211943c19a57468a1e10c0f24992e4bd570ce2cc52ceb097a3234892a661863b89b97625e144bd03492e7193e12e2aa4949f15a2ac3b8d115231c4e92b2844f40fa11c611423444aaba58c4f51d1372ec90831d3725e4852b0bb6bc18459d5d5bc26e638773342ec7192b2a42744948b1422f54b14d1160eeab8b32c638c959061769993f059a6e484242a6a7a87af61d64848d849a1e52c978ab0c9172208bc99e10c1324189322c0f24c8430bd2e4b308b12e4a89092b1565f4979592ba554929421c624c5c8cf2a428649855d612a208ca397d0925ec2185726e2d91b0ee6685350f4cc6884b87196629c5e4ab0fa1c43248b0ce344484a10ee278508b4a8660c908a72565da9e1262ac9b8e313a46c459790bd2ecaa9710a59326284598e48431cd108330cb5)
(k 9 30 0x11d11d564315211594ac648d711d0a68c54948e942035585292325c42085114b1844ccc909910e35c3d8ab1d62ed3d08707735c9992f15a1025398f14a23c3e9520c25997a050a8614c618e314a47447490a7e1dc5652b232c089519a4cc9e92f2525c4648d20992a46384929a18440897a322b43a8bb1433244bd615040c09022848cb122a463d2b2f4999750a31423596f0a233a648952b2334aa87124249818e4f4a313e5441844092e2848e94515a0c2a6853c2b9021ac50952092184568f25e92113a334b9137242494d11161861321f48128a31c7188f0cd2745586396a19a5683e94629e3a88b28a464c894115225c2a8ad4f47d92b1565c8668a91a4256949ae27a4ac950cd23a9089788e932b88204cd14131c90ab224225e4f44e8952de3349594513e48471314468264cd29e0ea2424e86d11d27a26cae9451e44a48d1292a5610621413347107123a4a895a5e0e24f992256484e18c910615c479532525bc8d8b518e3ed3303ca4a4bc9086104d19ea289d0cf5441664caba23a5184c8a3454324e317d55453d4d12135c104ad2843348c9292ba156468498be126649370cd26c2e51529643c548b534418e5a8d129416a4dd4b1720b6308a92c61449f93325e1412e4508ab2e2518a894b43c13651828c0f25c548510d25bc358518ba408a089b0c26385994314f4949f91d2662d4234a7a6e24a4d840a7a29e26c9314331c569d6126172759ae5e846c274c715528c315590f22845042796a2827d8a08a0b168c9321ae548408a0a9a5c8454a5a5e31c3ed330a34dc4197a1062325193329430c8c91629e8b89ba1e19a18e4c88b17243d2b08b19a9084854d3445d47591b21e2ac1324092622cac96f11b344928b50932a4418518b92361bd4dcc727a24ca88834cc908565332851d09094b38c174a913658c998c309b3347d89b8ab2c63ec9591653c4f845a1e20cc91dd57))))
(br 141
(k 9 24 0x11e20c3d8b922e144758ad17650d3d0298b52ed2f08d09b25c4383e976574a305c93328c4390f1122d4a78831522b44d9262761d6b094a0eb17d35d6129c3644c84986b244518412cc27a4089e98e087264611462cc184a504b90228ca70b90c431c510a32ed810d70872cc979421020d723c9b15a2945194152ca29292c620c8124210226e5da8225ea493b1425e42048d18a15a4a4931293442544a4a32822d49f93731c68d030952cc174504c51724c8a29750f628c0f659a7a23ca50931412fa2ec688a34f44854f27e1469ba3a558cd0448d92b4174a91462445049913a2825a8a714215b3165bca586b5ac184a088d26c199932764bc5097a17127a2d4b78510e23446692118a122a0ad62745388d1d44bc9e84b9764dc2654f2963347185e96a16a53c35a82408a688116a558b30bd3161c657c45a3e3648193b0b52cc2acb0a9e24250868921276bc94a0f63145e9490c51328189b9662851d33c66899156232ca97d34226c53891142344d899d69c1769e8cd2c22e86685ea7a8e89e8991e4334a785d4a42062e93d5143648f13d0ba514b093329e9783d93d49433c8f8a10625a4878b917a25e598d952c69c6c893172284ce9292e2584aa8274b888d1ed25484c9)
(br 146
(br 71
(k 8 23 0x16a6384d9764ca92ac8712ba28c539151765849086913a09cc31a22cc628618e328654cca9710d247c264ad152314a38a71462ec688960ad5ad290c31593147194711a274539212262b46b8c71423448f8b314609d8f05199e2eca385d3644a43aafa4dc5d4cca488a89650ca293d13d2e2d08a29472e26758914731440cab0a32cc30d5112f26491176604948134911361f437a67952224b7822571514225510892ec544b5204584584912866c8584a90ce50c2c85113e10261869292a685454525e28cc4943284bd02ccc7ac26c89d2e22a42ccbd18e17a5d8c30771a455c7114e14e38d1f0a748447cd109f2842a43c8bd1a21dc5086b15f31c998c35ecc9)
(k 9 30 0x5e8a914e2746693219e8c8c735c7188b16a25c668bb11a5548108136431c910328912526c4c097a5346689d0ea1a45a882122624b891f18e4bc668690ea234b30a22260c2a68872ac0c55849156418a488ad27c2f4204205612de16a5e8e318e5748a8cd2521a48f8aca9210499159234c30972522ec1ae40952be8454c731240c4f8d91565141382eafa5544e8948d920638c4e8c247cc0b2214758421c812e230c668ab19e8e8074bd0a92441365985d3642f45109d1042a4eb19a30c8f99d06218a4f87d09d464c905d13b252234ad1ae26c4891d1291924748a93e25c548d93626443d82b5291523344e8c91222d4d899111a474cf2fa19e5d8e21b20c9364ab25221c5683a93a35c30d4d11223e5a94914d2f40772acc91843251d081932132558cf1b22d4264bd17535c30c710ab4742747b2042b4cd176a885686b0a6932898b50f63145d8454810965e8270f25f4534710974746689d284176678949866892105a86313e44c5384d2245d86793a3143c8ad122122a485595211326e4743c8632aa51cc09325f4568c536433c559a211f30c628b313231c5591a0ba5644e96109f204ab8ab4a49086391d284174c887929e2d41d44c87d2a22d481191364598bb0815341f4758c34a41324089216b144410512ac244b895212222ac79421520e89f2f440c4691d38ca3))
(br 151
(k 9 30 0x5e825c59cc70ee8a9435842059d0c7534548bb1661242cca69b21b2678a6a3e48462462aba13d2445051516633c6c9592e234444d4d242ba8679190529a225c489512c22e4bea7a27c50477242174b898f22a3882f5415b426ea099d28662c628b319e5c4a68891a25644ea06284674a69195242ac5e8bb2e244c8f99d0f22244e929102534908a10e2242688a52340ee5d8c30fe1b49986198e22e669430c33ac2ed490eb52c524a18eb25c19ea2a061022e494a2a2825487710e488652961a4548cf17636446889089574174311515344552915144c0a96245d18457c488f228a0e8af9455c424c9da66276535490a928e29c4113e0825097a568c90d90559b2b08d112922e9e943064a7a8f9210cf26664c8995946444ca091f5b424c3459d0bb47d4d0c72ae31451c2b19f2ec3249331e2ac3693330c47c514c92664dca19421b20b930cb39435051516713d1028fa0615127a27827a5209e52cc320613d5351f0911a4112b0ada0c71864897129a22a5c91f1614a45287d1611dc3516111224851b2e18b504998971122a48999d19d545190a50911b49995a18e40c871452845ec899925e85586197aa491e18629430c9119a3643acbd19e4cc25d3d0a598629c2f4cf129534668a893a2e4a30b318b4ad0305ca7a5745999d12e62c948e21d62c2598cf26640cc905c97a6b8ae866af62ba6499d2ea5b44b9472861868f8a3a925645645d29a44c6a4ce9a532a685191292242ccb532663858ca893f1125653d0bd5842ae4ba763acc994b12b40c6c919161674811b7143023919504c7574c994b2062e4c59511414a5910544c94dc4dd4132a44c4651f07564432449b4211f5056d0ba51c5455911f5d440903292b885589e98664c6c96719a28227a8199e32aa88b388f18e2cd192da102cea2a28499)
(k 9 28 0x31c7d10629c5c8910d3b0e294ab9770be19a27461d1f51c9b8bd2962ba3384757529cc3032ad64cc8994f2cc5085da0638c1e45191324216d5045aa3e514a8933292126b889f1290a5a26514bd094aae9f8d909e8ee364a0a4227e508409a12665044c8bd2f29d844d3351c266d9a8619d27a5e861a2e3343b8a12ae9b86ca9240c08e18e448cd129344ae8a3206618a904497a5d851a9625c40c518eb1b238c5486712e4f8b305d13e1761291712e6784090312e2a4b547c5449092926645c638d712e2a46c8a294287a9a0994f4265411434a45345d0d12344ed61099524c78692062455513d0bd4a461889121525a713e52c47c69d214f419e5193f1122549ea6e27abd84c96a27ea7861a2627e485471492e23445a8d924253c50a862aa4dcb88a1242ce90353417a4f54d28e5b4aa94131e40ca4ac229aa28948bd43c35d1705ea262eca08afa4243c4f91735663c679034cd6b23218e35e5445ea52958a0824d292f5152b45c4909991f643c478bb2baac8c9)))))
(br 139
(br 91
(k 9 37 0x173302574ba9972de59c4a8bf0f260c1f84d27a2846787714e3651b272334549430d90931721925089916a344232c99633644d92e1b2282aba2a2b22fc4396304aae84e8ee12a9c84b952718b795e272bd84d8af52c1c655871a761e4669bf32e29c6c97b2962d849a8e0b9a4225423d3d2aca38af13e1ecc194322c8f84d8d919a24c4ea660c52bc1c49d13615e4784e95a2968a8a516a1e4408b91a24bc538e330c2bc6c96329613c338792662d4bd0a92b218c718930999ae8f85e8fa2b24a89c9a226c6188e95e16a33c2bcd7136344718c35344bca513b28229457a4223a6688f9331c62bd2904aade17a3c89db062662592f2522864bd1f09d4f429ccd2562de4b8c18bd53cc389b08f15613ca192b17a434af04f13b5bdab09513a2842a8cd25226c978129268d8418e309e25cc392b0a0a7647d21604c90908ac9922765088d96a3e94129a2625e89792129425e5295a25e4856109714a5841a4ad4f44cc4cd3d2566b84793d2bcd92ec4ec629711894ac5295929a11646d2910619a998d11521dc508bd12e3650f0792ae1332e418cbb29e4c45593d1166c83192a1728a8a70abac24f4a08991764bc9d9313360f6af98a2666b85c92f27a1364097a0791ec4e8a95cc584a981e4a111e26d592e22542a695a660e2c88aca1a192aa899a3225230857d2f4c41a49c86b29e2ac56898a5e2d4ac89508147423c5d11d6453d06b1334bd4124c1b24989dae6126948a718a27424cb521c3246283d8af27456897972454538bb30c1929986b2e629c5046498a35c324b910752c978a698690846cc92a62545651d0c95344e92b09555c4c53d11b5045689497217662c3e89ea624348a8ad1424089e94a12a3649914d2d44ecab98619255d3908f142254a938ceb)
(br 100
(k 8 20 0x67a3630c4d82ae3f88b30c30ceb236186276558a738c1d4a1264264bd04c986a18558712821045095e1d62e49c85b0ce20c508a907f2bc538e347c2be9784306620c719133025d84f82ad2f12e7585d8ce21c4586317a29c419430e22bc719b22fc605611421848c94d12b1fc584d92425d89914755ca5853a6627a4648e82ea4243423cab2bc4f43ad1d244474bf0d90a94ec759732ae2bca990d0af23c5585595738c95a822362ac999131c652ccf15534507)
(br 103
(k 8 23 0x8c897a722da8a88314d44c44d0d08113b534a59414f42f49b11638c504cd2645f8bb0bd1764ecd585923e0d7584d5a5e13213ca388f5044bd9113d4844a4d11412442fc47cbb1566c88f85591eab8529425685352f1868e84984c9562b435cbb0c53345385d8cd23c4584c4bd26c2ac1ac9b19a29c47963116a585687938c27a479314841ec2b54123a274558a52fd1b04348111e44c418ab31e2849588aa9625ea698106755c4d88b1c64c8bb564d911e1ec4e8990fa1a62c6958b1a66498c511b5cc4f8a70492fc4848308315b15c8d93718a9d86991612646c5f0d32444f4e30a1176668509372424d899aae52c22c698bb2ad07)
(k 9 31 0xa084c84bcb913a3ad7311a1324bc812421a644894a1e2ec930a98b94bc2b52111229c25669a522569c827a56a9aa38a39b350c2e22e4ad2ec2829cb228f8aa941272314a192114a29c5da764c414a9797d28e2de4992214e126948a52828e82acd360411e26448848a821c44849d2b44a51d1564c4af04cc5d8311fc3689d13e21c75894a3e568771222bc2e93b22a1d4c091d34427424c5288a8d24c8bb15e134c0ab213916c61474d30621042896d14e27c619692fa27a40894aba2444a49ea820a14bca188112ea68830af27a4d89791e4c8999762ac5f83d83d8a51762aca084889935c9c8b54f44bd330c54ac4cca114e1414f4bf0bf56c15d4f0d350c4f49b91e8d8534949392ce26e97a369886754d27225eb993128652c8c89144c296759332864649d91351c14d4ed6102ed4d03a4bca7ac246c879ae1ae1020baa192626c3c8ae8bb30c4a51359c8c81fc811641751f0a917618887b2228e29c4d88210243846c43a82488a091f236d089f1560662bc8791e19d3424ed614e45095a13228230c8115e156488bf56420424d15097236234358a90ee2242847b2ec25c6513d4dc24c9e972172204ad05092e4889e8a126c4785d8a11728989b89b9725788993e1765387591b25656c5393d18a24c9d88ca262b4ab07b07b34cbf41cbd))))
(br 142
(br 103
(k 9 29 0x584c084d0c92845d9292e221aa089e97a2725256122a40d2f1c62ac9f94d08760410e2949322a8d8628a22362a4cd071174364a491b2442c2a385d12292859c61062174aca520188914bc6cafa63c6691f2b2b883098114264840c61a7e5344589b1ae2848f97526659c868e3302334284a554424c8184b08d9262cc9c8c315662831d2f5641949bace534325250c50e42ac5d15147c9494708d922528d74f43343d85aa362ac4f5610c9534ab9832ea294aca824c8649a214e2f4bf0a11923146ca4209924c3a8411225642d46c8a915646c2113d6b42ed4902a1522686311b604a892509998e1a68689c9332422251b1c650870c910e452433521272544928a20e24e45a951236484a48d917436424d1b24a9484388d97e176638511864a4d11292565646c8c729a2524acd1302484a894a0359268d8d92b251c5491914f4f4a494d24216d41095a5e46d37052a664ac4398f13940c7192547c17646cc728e30c8f90314a2a4a88288ca4a4bd28c1c45444bc79284a08a71164f435d21132294418bf19a21c5bc9c91519a2f45491f232598a68c90fa4943b9152724cc20cc723e7189782a4711428d91f2662949094614f1f4929192ce0fa8f8528e324a4f4458934ac9d8873442366c88d99206146cbd2a234457ca994266ca38ab1c64d96e06994215134c574acb99791750c94844e4a118b2fc668b0a7a2ad1b0d916a328669472b25244992f43410d24c5494734c5598a1a6284ac92f24e194309470832ecbd0bf1069d85b8b513d5242853b1567183249da363344ed5355c1769dace3224bc9d88317e4f41d86504f4911928dac2544644a894a236c08e30b514a1ecab11b21a28c9ea8223610ec48a516a144d140d07)
(br 97
(k 9 32 0x12216b24c9494d2e423e5c9a61225e8c715e1742cec084f12f4fcac9031815844e53312738c3196a22a494b88d325231cc088b2044a4279493022bcb8a860e24dcab94329a6044989ba724a48a86297a3c82a29ca7e1e4539150c64a8818932942bc29d392ae2949b89b13e1e49784918e5244099a2c25442d46289621c4a85a8722a29d8438ba50c2d8bd19a20863829c498872e455a5e174528a899a0ba458af3023085b4c519aa0834c5a84a9a23eca18a1aa68f8ab91f4ac315490868c51c45595e139224314992ae8187d8bb2945e82f5390ea20618c3c8871a23892926e0e45288117e4acb910323e8a81729c8ab18e55d6b0e2584528812522fc4d93d1494549584d176a0818d2b4842568a92219c538bf0ee8195f28656454d4d1ae21cb19a50561328a88199a1aeb888a95623e9b8a691f14e3150d17317647d2908a9a26389e83910e2345a8751561765c8c51574a42689e1a22ae31c930932e45f8329d6132818ab0712a22ea720992043a88d08118c528bb0f25e8498134752864dcb917a4945592209a34448a920c72ae49a429785788fa8687946063a52b088d2662549e8e318a33a9288b103604434af28264826c4f99231c2ec31c930c94ec5190d2545984a98a25224cab8671d628ca70812e4528b508118e5349292f23247c9b94113e4345a8a30931c45c8aba721728a88f8c71040c528ccd16a1884995e29c9905da3e344c397322a314ac8a51722d4908bf38cb7)
(br 100
(k 9 26 0x2f4d38b318e9c8bd2644ec50a6e1326c8638d91362ad7b2062668c92b13947c4e4bb1390879664ca861322ec9d86889931c3b86213946ca99c612918a29c508d92cc364e353c58455a8e2c20872cc639323452508d92650c928d919a09321cc50fe2ecaf9470ee3889c8d91265f82ece30992cc3b84c98e2c25f83dabe1325591f28e4a43892543438c8f8a71032ec6c8ba12525e5993e2a21f6948b3256364af0879b246450d2b14e4f45e4c0a362365c8950ee1360fa5589f14e5e88d95727a604fb0694e43649c8fb1d6638639614cc364a115326624c4ad3d2b25787589994e548184a718e4a4a889715e6683b92b25e204628a147c1268d8ab3443345652923e54426c9518a2767584695e18c558a90eb15229c4da7a11a6c89e97a0971f4548a10ee29c24cab15133434a5e5d8a694f1b251ca9951302236b091f24a1429c89c9d6564e32dc4ec6c89910e1fc46d2b1d654c2eca715606b2ed3d049a361265596313e6284986c93d2dc548a794e1fc51d2f15e56c4c85d93ea184d8b90a72ac4c8bda563655105caa251caf8832ae1b47589113254c2ecab15e46c438d940c1b25b89527618a2e53d0fe2442549907b0a213e1f84a9322e425c8721e1fc48ace2721329e8e212a818638639210fe5d99a13b2ec6738d07)
(k 9 26 0x12f04494a2042454714e0f6b38ac9660c25788315926c9916b2ac5acbf057a8e2fc4bcbb2c650c418b08a628e9d855ade364c8a0e2b21ae2e45a87f29a20e7594511517229c5a933232638b31612ed2f0454c757c35857ae69c82524c8fb14a2a45a8771122049588a9a6978bb20e8d89c97e2ac930628b92644189b2063ac528bb1265145f8ab2524f841d371490a7a56b08a79f64648d9374bc5454d1514948f82ed614a45cd431612a246533142b490306243c9291f2ae58c2ad3726651ca194d12f54424d8157c2925c48aa5e50c9995914a4a59104b14a2045ec931ec2aca38839762b28a91b23e25e9496b32250c99b4e081364b513710e2e4419d13120a151c99125312544a6abe26c8c8a92e20e494a7214a2449f28c2cc4ac6392621c27d5928a4a45d89497e272308a388729441c810839465581d4ab46c4e48da76a08a08931410612364e44bc9c9435ac3c89794a564188529222d5612644ecbf0936842f64894617e126638bd9a6294244d914e1125d8c0b4221e31848a5e8386383d9d6172698fb0fb2ec24cd70fb6848f9020b91d487939096494ac841092c884b89b1662bcac8a98bb28d5108914655a7a2322841524385b18e2bc4b8b302a90251850976b0825c811762a5590a12ea5149c8250c4142b08611d41d62bd6127e4ccce8751722c23589f1754e49b8bb454142ac8751694549e89e9722c29db42115564284a710445450b2247c4cc28c992524f4348b913e1424b8af0fa6282049327229c5a9330812ec43cb315ea8815240ac2465711071f646c26443a9e5349989f0622d43ed1f2b21245d939504454438bb0b515e25c8391f1762348ca820b23c89f0624bcac9713641b24097118a4ec929512722cc758a92fcb7))))
(br 103
(br 151
(br 100
(k 7 23 0x2cc4350312e49c284ab17323c5354b28a4843f80f66392647c628bf1522f425d130b31522fc671b21423f9330ba40d1b08196692849551266464909412b652c9ea0e09944c265034ac2cc4692b10229c5e8d929625c5489d0a65b9331422d8410fe4ac819410d616ec381f2361424b85b8ae19a25c2e8a793a2a55f089a0e23c7711327c9b81747d2ac5b4d107b2fc40ca50572ccbb)
(br 94
(k 8 31 0x8d98e508b507e2442646b0a62fc4fa2618c2485d15219cab92529641c2642765443f90e2fc9894514a2449324a41d030b31ec21c8993d2924648f889a562728d93111b5040aca50874a41ad3708f53453d3311b1ec194b328c1664894b2522949b9470b631c284409464acad11b252938599032362085988f09128c24c7b0ba1f49c8aa13234828428c7d46cb709335c27a5048f0ee2b2508970d715453507166224528838d7069284ad11524a534598a928c2b4224691422cc412ec2b6534a592b0ca4dc5991f2b45a8638a718a5192911e2ecc31512622e23e8a512621cac9292e653c3093b28210e1ec4989f0320bc228a30b668c9988ca2656cbb94f0bb58c56d3b59c2954d15122a204c8931284534b1a3e26e126296479326184793713928440843a8a1252854d25635e8d91f06b4a48902dace28cbf13b0d658c8d98a2364dc948572ccd3)
(br 148
(k 8 23 0x21c4b89d18a294689594f4a08b35ccae9132a2256ab9211a22ec930bb2dca59330935145cd4d09918644c3f8d31768693105b1a618656a4a0b9a1a9992b28c30c2ed3316e544a09211a24c48f09d92b0d232211c99a8244c930c2484988d146c0d22943e88d28a5c5410ad494448790a518668892aa248434c8111b534344a6a620e265ca0a1a8f8518c712e15a6995914e2ac5d8568b313e6449998b23e164a287d2a25285d8a21a652c959335042b4bf03e96644c5585d1762fcac88228a908b0a1a08f2953107d344d9)
(br 160
(k 8 24 0x5295208e5693b11e5753d18e584a94549592116e4dd7b322066a068a93e122122498ee23631d1f08d9030d25493b1841529eada1525854509b862a88b08ad28e56c9991b27a45418e529222fcd911b13d40c4f51f186484a8a9a22a9c847846c498ab23ca51ae11e5987d2722b4b511f5241343885ba72534a4a1a0773643d8b70fa4548693919a3a8b098a08f2d45185b0ee40c6c8438d310213cad11b2dc16c5193709346c868a889e59846d7d1464345ba9a0711023a8ad11e21a6695110e2c26c92b29499)
(k 9 30 0x1a6a49392842688109289d2ba4dc4f8290fa598b51422fca29b21dc524c314b55c5b8bb08998d5848695d28a2ec5ba7613d4ecabaa2132468d12422b611b294438c327a35e20e869674ec294d913f51c6bac224aab999272276a88a892547c284529511b241d210a523e4eca5840952988618a52621869e9a21662b451c990ea2d4558d117635d495344e49293d242958b084f4a3881584434a12642b4bb0fa2a2528a88a55ac4f4528b50fa314b695d11241c5f88d142514910528a1265911614ac29458446947112174518a1244628bf0fa558529a23468d93140c16149d3d0fa51cae892aa22c2c58770d944c545751262a2958751912346296d22a5148691909a484689391441b2236a489d5345f9453626d486812ca111326495945284930a12b44cd6b0ba0c45f8a50822ba3c8a908d36428852902d091516e4f44891910325662c869452963644693916e45499b2221a388508f627a988d20ab0acac22ec68a0635cb59534f4d593118e56c9c8aca8a24aa384ca1a28e494b486d17657c9f94b1594e4a28d15cc8c89da421328d85454d126ab852d614544344ca3e19715a41cac9611a216ea3a9a2443685b9322629d9152343442649130c544c595b28a4f490a56c488185b1264e4c896d0994340c254830d0d294a596d1474c4434992a213a68a9a1122645f91914d2949c9912623146911f2362b4be95123248468ab61028a8688615242a29291524453457cbb2062443e8bf2ba4648a91336571)))))
(k 8 24 0x5bd4d1a63145289593206124e4f4ad1665c4c89452824c45192b2f422d3b1920699532b4618b3051a96719315344592b2768f86ba2a4353b2a631c3094d27a3446496f16e126958b7abe30ea089ea962569f87f12b29a4f468aae2264ed3326e23e9382b8c72f539052ac2644a789b0fa21c9387b11e27cad8999a64348993b3643023646982e8d347c23ea998e53c5bc364d34ed13099176262408d217a95852cbd4dc2cc5d9921464ecb713b4fc4ed5711f32655c4d93f2561462d88b0fe7186c93b4cd250930a0aa655c9d84107b2253d0a515324d130932e2c88598ae11324c8d13952c18e2cc5b9575c4a08cd09da8217462a7a3486693d06952d310ab08f44cd39570ba52cc909d0d25f8a091324a0f69886b8c22dca584093128c264b32f4514ab93d3125052111f0ad44c9d94b17e68835d9128229435ca0a9e69c4547d1a21668f93114f5344f52102e95a2dd453651b))
(k 9 30 0x29c4b8fb226978a913e38c4d829cbb0498f65992b1c626ca7a361265f85d88f2ac14e2ac8f3644f44998612f23c4f93b0ab91e4993a16129a023a3e5ccb089b1ec7146c534ab18653c8689f29430caf1550930932e41c50d136ce8590a95041c43103110440818e334c3226978a54f45854d0ab0628d862a4a0ab584759b2029a5e3ec998a914a1f48788b2ce21cac9130c726c9316114a6c88d9c61b29286c94e2b2a896609d14e92893062126389712822e4af16115617d0a29e94b26e1043e88d19a9c95133a27c9db020b338c23caf2864bc53871a364ac9e89eb028f8a695d18a20c20ceb16618e2cc6285d28e53830aa227cbd2644bc10e4babe4f4a2a5e2a49313e25e2e8718af9d69c84bade3343ac8b09d018abe639862725d89784bcc724c4b94f5cc4ed0d053a5e9289793b2ae998758484bb24c639f6106a58484ab85d99a52d2b09d4f4999711214345595e1062ba4bc9324a2bc4bd3d1574c4a790d4fc2aea98c318a9b830c5785711a4ecca98d30a27d6126e43581095a7606b494eb28a174868fb2668789e92f1762ac22c578bb15659c979f652c71a9a17b14c31da724a0c35459d28a4c49087d8ba242b88439c61c64b8bd96613224271a1a27c30c5d9a28f89c89794f19a4f44e8ab97327ab09210a7aaea68a288747c930ba8d89894129a5849e89909f2e4b388f1360c25985d94e52c5f82098a5e84987911b26c2f93f3064dc9d89d28631c998c09c647c2fc4da5611a5784689b2ec52c4095113a1445d959082504274498e3302434b39c54c4908fa0f24bcb3364b7)))))))),
(br 134
(br 136
(br 102
(br 115
(k 9 31 0x6297721626d2b22e2b29183fa0e244529634fc2d8afa5a23ca786288f22c2569492e46c28261a3e0b230ca789313e819492644b49c8ab2525183090b22e23c9c92326246c908eb12e47c519421425785784ca064b4908550c62046291b2161e4cf0810f245c9f91b2924e4bb15f12b106628628a642c27ccf10b25c48c8f13f18c3154f0c52bc5d83f9462f23ac55c4c9065b8348911949883a89908328c4aceb14a2ec490c528e47c9093121618aa89650ca2ec4b9251c41c84194f1d61845d88b1e449425c9906d2bc5187111e2745294218a4a4a1a2e1d628c8d86117625c46c8b11b26e44c4f9074e44fd250bb45c30d0314f1035048b87125225caf09925255936588928ae9312c4242a0ac65b42ed171651f441c2992a1ec4949d09495e478459462444b4819392642bc96a2613623eb69861624c43f90b23e4fc4a91b2dcc909114a2dc42951102314bf0990b14e4c489f1461c43c82dd5942c53d1f0b72723ac4599616e2c84c94a216b6850cb1216af8618932142c4a109d2fcd1)
(br 131
(k 8 29 0x99099a4623e3e8550d65cd4912e52cc08a1a765644fc9ba3a23e75961075959574678b1206124348790c22bd2b31229e5244756f04a3ac4e8911026245247917e14452d591591a4aea4a1235b453d2526e1c4c08b72c24eca592b324564ae933296264d111d2ca28e9b92b12e2dcb78e321647c8b494c29892d21849f8510ba5b4649332f25f43a8851d2254528b70a1992b08710e9162408494a1544524c123a3452122e17609f2ecb70f636c3086499e2ac2ec8f0c919e3acb10cf5b42dc9f8e228e264af05938c2645e4b15443ac690b719e36c65abe1822844c89114a2c5430c12fc2ecd30859161845893f24a55c488d317628c2653338a628284bb0ba244698ab17e74a5a0d21a25d857a3e2be0d64c9622764f82298a2da57d1717722e51d372fa2da99850d1726695895aa60d12c52113f0a353c5d8719a22bc2a8bf47539)
(br 139
(k 8 29 0xb28af252564ba96d2821dc9b1425743587b2c4478e9132266648999b62b253c5d95f2ac4c49c8e2176ad8ad8999a6968459391422544e8610e21643498d122264c5096976315471472be56c9f89d2663acb986b1393155709f136314a38b1256618328af09c9a63b8d152c2ece304dd290aa5053308f18253cc92962666991f24a13696852a7225426c969222667180dcc1314bf0d313f4a4ab8912be47c9596d1c64b874a360f24e44787593218aab8bf0b13243893704ca7e4e84b95734455d1b0eb63417e9f9371fc27464ad21922c4a0898a72264caa6613a4cce913947cb7)
(br 103
(k 9 24 0x908b5858a4a4b8b32ba53c9c91b07f18457d2d20605b1a64d8e925628cc2a661164183f89726640c9c8fa12e2944f95128e494bf13704ba7e589862d24849515709b4fcaf08131428c4b836a7e29457932142a79372a2588598f63144283c9021363248f0532ae2143c87b0d622cbb0a11f42cce907f0f24c820cb125c4dd13085a9e8f80b6ad9623a4c30949621e46514f5842c43d8991864ec818d330e0ec298b32265788f933236718648812fc571331a6166818931872ec578c312b07f21654449a6640c40d5f10322c26d1b1332565784dcb134c718858499a62c48da3ebb84c88108f2a25a43d8811265098a08355caf84dab62ec7194932e2ae2d9136440cc9b8bb2bea389f9370fa4b84588f1662bc2292d1491843e89317630c4a8a50a2174250a113a294628b21d25f8ee1160af146a78baa764cc4fcbc88b274c918a2f2528850a527e2bc8d92312e4c8998af12e2ec699892461329faa22d29284c84ca6646c3c991352604c493120429e4c8b105a654529914a41322bd2b27227e85ab212e494ac8a32c250c459313124e4998a547422c92a4206d5641f499a9e2945452523a4844592d3a4b7)
(k 9 35 0x3ad332dc8d9032262442569f9532924b42dd5723a4ecb194b22646c3d8a309d0dc8188b4dc4a5890bb5b42da4e91d2b252cb193b2261ec3191b12613a818eb1b62cc4589757c4a430d1d42c1472ec5189d29622c8d8931d64ecb71dc0bb2dc589331d625ca3949206a187714624cc484dada17eaf89113c2465b92d2422944a87b2824e4a496314230cbb13222c1ba6e0c12dc550c657c7587f12640c4b9133125b49f09185dce92921fc61a665f8b11426981dc998bf2924e426cb111e27213c4796530258c5b09f4b442c5a531292d2a6e0dc818eb22620c45899af66245dd6d0b757ca18b31b6a7850c609925784c92d20617e998b311e1624b89f8e24e452c5fa8e2ec13e5f982184a48a115e24449aa216e4fc9c9330a630c4e85891e1323886106e524508349222bcc51c61d20bb4fc5dc959251d25951d0bb574a996e2441fcbf0db61c0b31fc4184311e27c6195b4fc57292272264c511623a518a0ada2aeaf88ea8616e4fc61a6e1065ed0b1692ba3a45b4b134c4e4bba7614126ebb8bf1462a65b4749862722f8c9246494a79491235741a6a08bf4ec53c6d89d9a6af84f8cb2d257c258db1461766191e2be3a46195e9985247f15e55c9495d25c276a893931e57c9492544c4fc8995751c17613e698c35b49f899aae1d2a8852b0a51c858c296e34489868a520814ed254844e4998d129e61c2586b2f632c4593b1395cca9857a421655cd8f2ba4a45ad430e242c91899abe51d630bb8d31dc918a897e55ceb09c96e5044e8c531a5d44796d1d225cb294946d1f)))))
(br 117
(br 115
(k 7 30 0x46cc332e2cc51c8dafe6a48b9570428fe9f96f14627c4ac630a62acaf8544712d4c290729e122544bf0aa16a4d91921611e22c2162f9662d4658598c61fc5f9891212723e8858e22728f88d09d162c0825a3a2be9884590b5b42a89498617e8c847c5a9434e48c94a6882c4b514a2645188f9161fc32d192a224493069029d2b2c4c32462d42c87123244cad9170b1244598932bc0bf2c52b0f2132919072165b858899038a3e59942136284bb)
(k 9 35 0x958b996244cbf8d32868c94e528950be2bc4e87d2f64fca082c4830f65355724a22c518698e92d429c930a72842fcb313213214e5889d1164fcc312128e4fc8986097e6586191e2664644c89323a55c2f88f0fa6882cca4891139544ab9252524ecaa89d29cc383d27c51c7147c266344ac8552da46caf8a31224643f9772fc9693912a0a747c4d8ab2944c8a10bf2d46d84ccbf14e6094711ea786085289f9225f87495e2a2a38610ea18c388db0c1264558931a610a5084e9a232c4d8ee16213a5a96e162a5855ca8a668181dc6194314e3042986097e2c429cd10714651f1560af544929362dcbb06995e28e538770c3254428ab139304505190cb1e430c4e8d31623049293f2e6a5847cc323c51d4f15b28e1a6589a219625669ab22ec4cc2bd1f36c2c494865a7e1d24ad331474e45d8558bb53cb715f11f5b51345c29c8ca161213a45097b1765d44d9612ca54ca39511214ec4896d132464a495d23a5645b86997311ea58a1a2642cab9312064b84f86097e2923048e8811d2564b101f56c524750b125c4649111d26448410a5397e5584f91d24c204749b6266508539492725b44889992d2c4a191734c304908b61332dd4d0b11c417e2d533162256af9a20b72fcaf93f0fe6584cca08910ea27c4b9032ae574bf2a25345088b23213e5a84f9964fca793b2b22668b869a4a36c688589324e812cd313907f1ecbf0bf13a2d4b48770b61c45708c94a6585faba1966089913915e4f86089c97e6d8538a31a62845290a1a24ba3e12d23a4845596e13e5a88f24a1566885a8c247c4ba161b6204284790a12343049511f2665883c93a23e4ccac8ab46436ce90e92d432c99919294484972ed07))
(br 97
(k 9 27 0x14b1252ee594a885f13a34cd496f32eaca56206988bb17746c46d3b0cf58c39cef0c3aa289a7e1254fc4fd2d2f65bc949430e91164ec8994b18224451a561432c44d9591822ec689772f69089ca921ce8d88dac6a384845ec739312c42185b1829f8af07f56c698bb2dc3bce309712b39c8e8d32865389093f0a5a8e968e319650ccd89f2de20c9491312e4746992b2368582fc5b9472766bca19212de2ecb1a7e56c5594b23a998988538d309d324588649331fc3444e8c5214a897e22c184a88852b247852d132364b82fd334742749f17627e8585f9593a44fc7483fa564c8a09652a28185895b24251d3b0ac9492c48591b18a1648c89f9d22364c889a861d24e4a71311d29999e11e2a25f99f32628c909291764fc8e8cf09fa628d96f16d18a8994339c27c9f98212d1035dc4d87f176164a1ab21629c881a762745f9291594fc679212de474ef02ecef18d36258a0628c9f9212de2ee9992914e25d634dc1de648d32924a44c8e928e29c54d192aa4dc458658598a31dc3449709f4cc28d4714e2bc2149ca322aa71ac6162182254688e916a2c452a42314539192ec4e429cb10c50c54dd4d24a524524bf1495451d15d0cf58c7492129a2ba5b89dade8d8648b796250ca992924a5044892b17e4fce716f0b11dc5f8a311628e688e31ce18a8da268f89f93909b8fe2ed292324ac2c54b0af0d12c5470a195e2865d91615e2745d9de2524b862aea2d23249c97e18a2ec7793112269825d4b17653898a3622671846cbd8cb60cd79911323044c53f1622d4b78d31312bc5d99f29627d3313f11646c999d22522fc58d3947d17)
(br 137
(k 9 21 0xe70588994a4565472bc27d370bf2f622e2d5291825d85f9a215e4dd1d1474c49585d8be9562fc36c9f05520c2fcb52e617e26ca30ef3145cca50bf4dc9495e4743c89f0fe294ae9472d656c314b539c31428cc126423e5d9a2ab8324ef0c92fc5a49b99e12e8b8ca93114aa389291731449455d511361948b8bf2c25649c830a625785295142c4dcab98715632ca385798a95a7e23e564b496509f3146593714745c4c49d15642c9107388b9de5849287713f51c9895e1f4658971c642d4b0304ef19ea7839d5750c9d95f26225250c62a6e2523bcada2e13955c9d8af2ca3445895119e7185da160af39ca88c10e73bc6887726e1de858e352c2bc56d174fd2d0649de1625f88f9a20bf2d48f9392d63485fb0e17ea585a94a17e17ea592939c27e5891d2f2154348952d62cc5a8e733c2c4544cf0a59551a4b519613c4287d0a9a4a749391162ec6095e908678e70bf51c3456d132304558db0989de5d8a78cf4dcb28910c91327184c98a22d1b)
(br 142
(k 9 28 0xd26782c45199e3441e4b512422c950ee1625f8458b225c1848116617e8c8588b30b134d6313316a6596909cab24c8588bf2ec264e90b7176558689c617e4dc998e92b62cc30462a3e3bc4c8cb0a71842c4a30c522c47c47cbf25c41d0b1c64889989b99e122a78bb1323bcb08c11d2504a485f98a38d1b0d110333c4a8c517e216b18bb23e738509210e719e1b8a329626e858ab1023045b8858374fc4a83c9632644840dccf3bc0dc9117e2c6718679634cc2ee4e43712a49450a3e0b3304b28a1151264308508f21826d8a8922a78678e71261e4278d123e29c5185d0a21b64684b94a3bc544bf10a2324cc910e72045449910b52c4b083aea36c8194b27e524909370bf33c778678cb2653b061292594e91f425448c9f96216a22c5293b41c2d5212561628f857d4f30453d4b0b165418a7789725612e678bf13947c388850b21f54108f94eb482c53f24427e58a4a464504929d20a51d2464551624fcb4a6614273867932578628bf1732c4b293114e18a7392b12e16e348790c11a28591b2661a227242cb11822842c45fa0e16e4c949165564738ac8e7314314db4dc4cc5f9312bc29ce905a8bf1222dd7711a29c859de1a4508a529e2bd6f17711653ca89410ecd59432d2272345590d32fc22ca30a10e4504e91334943a47d08b31428c5794e076b8868a321622ec578a30f24a8458b11464c89c9832423a48503c9621a46512b2666d99e16e41cac8bb12e48448cef38c9b)
(br 157
(k 9 32 0x4ccbf0ef23625640c8c8e924616c8d99e38cd08a3176232998519a21766581dd1b266242538972aa8f83389723e2dc991511c6a585b8ce97e12d2fcbb1334fc2ec8b19625d0711f11f484a58539de6994a25619e9f8e906141c15cbf1411d267d1f12114f184838469d23b85b8e9242928990c95043289514a5c4be9611825e4aca422d4b195720e38c94919122264a892e29e1c683a9607b19eab88d2be4945d9631a65bc948972422428f94e19e4fc544ef40c3bd3108fb3e41c54d4b05555c4f8cf11f484588994ccaf02dc8395e9f90311f33cbe851ade3029097309919e47d232ba52c4c4a59c646c9990b5d42dc3442fce9294a49430a52ec5cc53cbf2965d4c90694644a4c107b17ea88a1ab22b26282fd331b752c9590312e46d6d15f42c324928a531a17eab90b2427789fa620d12dc508990e23a4779733a25d46299e2661269f88b12e38c8d90321648a8e09112d464aa8e919225a4c8972625342fd031594844b5292948f9492ea9b815caa8632bc2d8770ce22c5d9232c655c2828f9574cc9695d29646c8189726e41cdb)
(k 9 29 0x16c2ed3f0cf4b4af867a0629c33ce71512fc5a8e32522da60836d1f0b53a4a592912b28c4fd230bb40c1a5591543147192223e41ca9a6613941c9292915625a91873a56246998c19823a42ed1717e47d4712d2b22065f858a464644e52912328c41ce33bc0828195f27e1624e52b1a63bc9b85fa3664428d4b14f2442064645994e36c65877ab634c9f86131433c8d89f1b62ac598cb182314690c550440d2518b2ec33c9591b1424fca49591922ec9c9912ea52c6d8fa1392fc658c113a4fcc89751b634c8d8c545c1923444887f29452ca488514253422d4f14a594688c516e8d8db09128c6789ca567182c50330634c498a11c657416214e9b8cf13e28434d4b17c648bb0cf0b12ed4f29433e48a7e22e575750a319e2599109f14e6d851ac69985d86294256c325651171422dd3315933c3883090329e4acc08971472669c9620cfa2e1f49190328625cbf1033bc2fd193044cc918e728c29c77a96286166679b619e4cce32bc19f3445897e3bc2c4af18236c4cd4b2b29485d8bf08d97e5a42ae58b222caac83bb0650c53d2331a322bd99e05399e9693928c46c6793f162236ba9432b29b84945385f92a628c11a228d0309510328cef02c4bb5651709fa2e58c5d9431ce25681877a6e28c2c52312b33d470d367c7f45c2d8cf27e35227858a4a2724f8d3064a2eae8d4aea14ec989f95d19c45c912fc2ecb70bf2bc2ea4f92a0492fc2dcc10f233c5090a17633c33d392ba5185e4b164454ca491932e494a195d2c253c4992b2f681a6622e29e8d9331233bcac9c622e4e4578aba0634c4592d32638cc089736c161306998b71ce2c4bf03065d8b14ccbc9492e2494bf16e22cb1a6e1765194d0b164cc097325625cac9911b694936988588cf1c64ac8f867a064cc51ce91b64c921)))))))
(br 100
(br 137
(br 116
(k 7 20 0x15e4e54711f0bb3bc2bd0f17215ea18910912c4d8a4a21e3bd6b0a78ef12246c4e9451965ac4b9211f48a8b155c4a48b0bb27e5948a8b114647c8d92d25626c65986272ab8690ee4949588d31a4bcb4850d3947cad89113a32caf12e4fd1712922e9b8ab86592e45d0b)
(k 9 28 0x51c8f98125a4ac2ec8f8739323bcb587d916ab8598c325624c718bb0ee314a30929ce67867a6e03b9433bc618cb47c958e31ce8b85e5572fc2ec5eccf34445c738a3916a585c4678bf2ec6892b26e176478e751451c7d8ef24a30c9b8cf11e344bda7e18933c5f86d1de8d89f8e714d5949c94b18643c628a29632565d49f8c12d213b2c4d10c54e44986197619e3e94351c2ed57139165272628bb22c43cfb10f18a5149693f2ae3ecd491b12628e5d89719e7781a2b69692ea23c4898d12ea389d0bb514968e745c3bcab94b13f25cb68db13f2348d92f14611630461a1e22e6289d99e59425c87917344e3092a1e5e443cc314b4ec39d1b0bf2ec4953f10f1ce4bc3896b59451ccf2ae8aa62071a4a24d0f1163bca19532763ecab93f1864e4514b299b2fa554a697626295825ccf46c9689c8d0a5a8bac217e21e1ce4acc3234234cf16357cc7a4a4b46092326c2786194619e8d893087962688b78b4a8e9f8455975ec57c30ada19ead85786798309e2cc55a4a77851cbf1a25d8778928c32d6664971465b51f0ac8c33bc738fa28e9b87798521e5eccf8d126e50c4996b1365b461c4f22c12eb58d12a628cb69c612e344738bf55c57cfb48449422d471ce28c60a161620891ec2ba8e0b34c497055a8e55cb28632fc47c8796526258ca797b1264784b99e28c0e4c18a32ca1deab9364ac4e52f0bda4a8a851d31314344b2a5a2569b90b14b2622c4958790b12a4494cf10232c5f82c48f0fa2045c9862564e87792e0faab8990cf34452d0b068aae519ce0b494d30a58c529432bcac88f2c22e4689974e4c682bc2d9691a26646186d0729c88f2964c57b09b4ac8589745d29))
(br 102
(br 133
(k 8 27 0x5151f1de6046788b1ce674c49551462768d8b191f60c46d710974bc4ac772ea27eac88da4a16e564448911461dc9fa5a25a46c24d3f0ee2ad6114228250c9d84f0be57c5192f1c633c3bc7391f16e928ab12f3ec5853f0ef30d2111f27e4848d8711062cc6088912228447d2514a2645c84b98628c8a8ab22e7489692128e46cad9432be4fc978b30f6594448a11262ac7185ba2e28c73a961de4849792912622e5b93b2963ec55a6624a176a091b22a4ac418b31562c267a0624249507)
(br 119
(k 9 28 0xc0838af29c9472d2174ca85110209a548969822443045989938c50941494d491b2464bc9d8bc92e40c4985e44d2723c84b9222844e4750da588a38e31845e42dd1b24a25ca390721eb08718cf0c225a40c419a111e4dcb315e2ec498450ea1b43e8991422e5490bd97638c45cb127e25aab96931a51445d0f5645646082e9592bc5f9611c625c408951222645c8a12242f2a28cf8e32ba4bc3b9621d4c691b08dae638c9f9334ecd6a3e0ea4e4ae95512352438d252f24b47152f2d232ab08cf9615bc5b4cfa3e0da574718bda722bc4b93f2f24b425e8d90323eab96919551427226ab2a084b57b2de4fcab92523647c8796928a32a369b50754c42d0af92d27e9891b2f243c286a090f24a634e31395bc1c69ca3e5a4ca8896b58903f97630c5989711e57c578832f233c9994a102294508c112214a8f9410af184e907515e4cc9795b14a2667d85d9ce28e61844a3e182a089291f2764bc7d933272266a083a88a30436893142294b11891d2584a08c29089283d87d0921d4ad9231863ec99a42244584294452ea5e4999254c48f899274292909752e24dcab94f1416a4ae883ac257cb4883ab22c650cb49812be53cacb061c6a58a0a7e27657953141116a39170908752ec3f8a4a8e2a445a723a4bc90315943d7d0af1374ec7389ba923a44ed5508156426569302266a084c9414b42c53909d9121529698225e5043f90f4840c22644495e2cc7192d29ea582ae96a2e4589099747d29)
(br 161
(k 8 23 0x4b84d90733cbb15209b25d0f29614a45c548930864eca58c32fc2ec47a6612e26c7b09708e41c8b8a10bf4ec4c8fb0cf4ac998c620e6d88390623e45867a06b49570cf43c9992f14f41c39d1707d4ac0a64d9b611e2c8478da11e8f8498e73ec1b42c91222e4588f9061123a4c313320e22c4195211e25c2e87b0632e4348c11522243697e11229450915154af0e322a2c4a786120622c679662ae13212657a1e1f426cc308f33c598ab90626e4589dade29621845c934fc43c90a3e13f3a545098a1e9989893311e1b42c4af2c25d96e0bf2564bc9718648c7d88b0972ec54caba6e26e9c88fa8a12e47d3f16553c4dc97a6621e25c5f8bb1665dc458fb24c24c22ccf14147c9b96e0c0a2a4ac9f844a3e22aa388aa52578970db28430d0f13951423d3345c2bd0306da7233c4c95d1823a4b0857a422dc4bd4f41c4ac61895a621f48f92922e50445c94a721767d89939c7f)
(br 91
(k 9 24 0x2753122e5d45e4c695d51c7398113228e9d898a2a25a748ba8ea352aa83ca4a2764c5391371f6ca8b49655f4505210b12ba20ebb88a90f13273ab21621d29993911639d4514f2768f8a292125a4ec5983aa722fc4b5070cf3a42c50f4fca787724643ca392525a28a9c8a0b0a282ae9072aa5a51f14719e988ca941136564aaa2a09a1d48f8e928a4843a5950b443cd498525a5849f88b8ee2fc28e98a9e41caa91f0711c51d492881242555410c13a4585956b44ed7d16125a4548facac4929057a5627e5f94527633e6b4c1a3e2b651845c772ec28d4b0cf5845148fa6627e59847c5b136878739f627227674a0e13947cab8831362ac7393b1662fc7d92b2964cc5f50711f2560fa5da7e28241d6102052924c4e87516287a9e1574549489fa5633c458a327648c2c54b1172ec4ac56d0f22e99855d473ed315ec24a948bf08f45453c7f0932ec2544d99e08b19e1dc73a9e54826d0f62c1f445a3e0fa0fa4b83f9622f89989fa822589293323e23e2a54f1f6304af16103fa9ea08c10724c8c487d2e626443c5d92647c4a8a08d24cc74a2e28e5643f98631211628d410cf5948a8e70772c42fcc30932bc254bb4ec48449559302282a78790a24c4055752aa1625056525225246c908c35842049927597)
(k 9 26 0x5585f95e28c2bd1f11741c8785310f23c2bc20cab30c33c8f916156ad8578f618641cfb08f8bf55cb30cf26647d3708aa5630c8f8ab25c2069589599e2fc3d91f21e738c216c878af26625ca29591494942bcfb0fb4c44589906a1325047d0bf4e4454c4afa23e11e9c91522e43c609332c241c488bf1022645d0cf28c1844557d5b42ca578211060d49283497e4e8b093313245cbe94a15f2fcb689d1664dc589564a421e1fcbf15e33c498a11322942bc8b1463ec8b8528bf39c38c22ccf17e4a8504e319e40c4a8a113220c33d6511645c7384595e3e833d652622fcca93a1171fcb292d0c222c818af2664a4588932ad7b2a422ca7848d3f29e25673abe19e3b85ccbf256818fb09893f246afa1e21e71891896a8e4fc95a0e19e48c838c14dc454839852aa4dcb78a129e14136c5f93758c7185b23656c7488d9ce8b89f90f29241c0fa988a519e45c83b122caca8a49d24acbe92169414692892a626c4ce97513f584748e327453c24a67a6245c6190f2063a5330cf0fa4cc6d85d22e1ce6189d112304718b91562fc2d9035145d87d85884945c9994f26e41c4c88ba72584958878cf484266839d225636c8b89130228c5d92126ea086da0622a2eca08912924842987b14633c43c992ea7389593f2062ec8791720e25d5d10730415c8b899a0e28c9889720639c9b92b1825fada4a421ea79332ae4fc43c9992522e7188b09295e5d87195628e518c30bb27e14c929212de1ec619492ca28c4b8cf21e4ccbf16626624c3b91718628d2b0af18622c518bb2ae7d89c8c4a5a28e908c7a665941ece941c5044085512e244ae8a315b51c6190f19e41c908ae9f62b6a28909294ace715714139d035ec9b)))))
(br 97
(br 157
(k 8 24 0x53a1e2665784ccaf12e8f881a3610329d3711f2741d44ea52252598e317621e286578cb8ee4dc5d54711f0ee22c8194726e2668789997eaf82cca71c63e8978ce21e28c458670d28d8188e308b50d7b23428c292584bf21e4888311647c4bd392522ecc512f15e25c2bce913a38c629470e94dc43d590d65046897512a4c8bf286a39292e65bc458831f62cc4b92b2b638c5d9332361dc630bf0773148d86b0c62e45990f4fc18a978e228252c43d150bf484658bb1d222c4cc770832bcac8fb10f13c5ed2b1375d4b70b1a3e5bd0b10f0af33a4bc2bdb71f65389509517e2349295b1624bd0314722c5b852d0f1122e49908b42c2dc4bd031164e84189095e5982d9762062fd371c6778878b72064ac4591b26e0b725c3b93f1228f81dca315e5bd2f0a72debd88f90f3bc1024ca5216238887a862062bc5049d2624a49c90f3141dc1c457912464bd8a32ece7)
(br 177
(k 9 28 0x8782fca315626c4d1662394b27e2726089d11623eb988f97616c56caf10f10f11ccb5cc6589798a2c41995b2d62044a89929a38c9b8b31773bc4d857a923ec4fd0b0af3044bca301f4bb3bc51ca695e8f89b9163b84dc7f1722ec6283f8a61c42483b92a3044c848a1e2cc4dc9b07742c3d8a394b15e57c6596521e54c8d82722c4ea0623e23ea387f09b32c8d8bf91f4642c487a6e56c2248fa522ec2928792923e71857857a1e2b697a8642c9711f25e5943bcbf12e10f5244653728621e989332422689092d6242b68c9465f447d2904729643c319330663bc818fb2bc1211fd472964bc558b31f647c9b89711f40c8599610f52c6593714646c7d89b216af89985793312e40c5597e1494dcaa99b1de2fcafa3e26c858fb1dca711523e0d67490b2325ec7788fa665142ec7790b12a2642c4e94b44d88b12f43c2fd1b11f17e38c4d8a5a864b89491f4dd1714b28e2b68d8fb09d45c2cd0f16f1c49489fa863bc2cc538b13144a41fcc522c4e4b588b21e4fc4b8cb47c50c50d4b2724fc778a317e3ec4595e0fe1b4a48cb94e22c4b89d07f27e4d8a315e3142544da3225e28c712ece7)
(k 9 25 0x12127e494bc94b0895c47488da6e196b096927252447d3314723e488b68a1a661dea38711a23429ca5e0972068f8b127e2e29989157c28e718b79032ca4e4a4a3e3a48b12117147cb293a2365bcaf9331f639d5b097922464a398a1ce26e5cc87a3e3a4b49652c2a68bb93f16e51c8f8e32562064ad3712b4650b0e745c1623f8979212ec5f89799f25c39d3913f3a41258712f5ec17c8d09732c26c2ed211d22fc9688b1deb784589752c16c8da662662fc7389740c26c778779c6464ad9211d24cdcb1f6a0859859a962dc4a4ef1292fc2c88c94e17e4e8a592e574a1897a4212e9b82fd2f26e4644b89b28ca2850d730972e6a99c71175bcc09652ec4ac5d9430af2dc1b56506d07c2bd2d13932c4d85d9de9f84ad152521dcb2823d172ec659f625a7181464fca28c52ed2f15f52c45897302455490a988b2da57c7d89151c51d4522e4641543fa5e28e9b87387a0a34552d27e2424a46d02652952cef07d9de4a44f43c17e8c8a3a5645457d2f1473bc51d0f40c24a292a292109128e22d2d0bb4fca192922e7791516e0d2b789d2ca32c5189742d5957c9f91525e54c51945147286a58a5a7222aad8ef15b0af4e5330ef574c088aa5a27e8b8a18ef22e5d8969332e61fc4b96504f43cb710f22e7d829d2f4ac4ccb2a6e15e4bc2fc971365ac0fe25d0f2d64a4a708a92e8b843c9d12e5b85b89e1174fd5b0a73ec22a4ba564e443c9fa6e1c645845cbf21e999960d20d287a3625e51c539371de22c4645fa1e26ea688c92e2ec46453ab681825d4b0a1a8e878a30b746cd88a3892604ae8ba91540c28d2910f53438813d4b3620f42c5150da122ba95d3140e251a7220626ea39162363bcc09291f645ca18aca7e484bb39d31)))
(br 92
(br 167
(k 8 28 0x2c4c523e5189c95e39c4e52f216454a59ad15b052345591de11e29c518db126314bb1892fa42ca291523ebc83aad2176286418ef16e28e458691471c4a590b0a34bc1c43a92650965018a3aaba1c40eaab9de2acb128e685290a326439c7794a1623bcbf0369627483a48b1f42c4c084d0da2fcd69452ca264388a48fa34491129159302a69692744a4ae96918a344a29022524e4579493425d519145256534ac862aca4fc45d1b22a22a8789c97e2066d87789baca9994b12514a276ae8c0a9a94a6217e4fc51caf0b34544c94d1d23bc2445fa8a1465b8a59b615e458c295717b1b4aa9452fa534b48a31069c85b8ef46d41)
(k 9 24 0x9284ea0648c48891a9225e8794d0494646882dc9d4a44947909710f495210b72065584e9b64e42dc4dc5f8b31ce4d8a512b4a485885a5e518588a131449448d1522e604685291293bc3ec92a4224a689192ec4a4908b716f43c8b05f883a42928991f64bcb291721e17e2ae8b8b709943c4492f18a8a8a0a322723148bb02246778928588e91b5292bc11e2fd4117534442d251124e4624a514126451c4e8e91e4564589392d25054d058a824647105888a4085f94d4cc534c514d14a2a83448faca3e8538bf245450c50c529c5b96514616e6889712b4a49989d12f22e8a8519b61432bcbb071296484ac8912725d51914715e2ec4e44f14d4ccbc9293bc3bc9c88aa325e45b9332824a4bf04e4692c41d4498f24842a891102256ba85da4624aa08ba98a25636c87a9a22e4e53325226eb2840c75176244e70a31b6388738bb252529369885fa72a3aea4bd4314a13c3b84cd7524c8f831892534748a30a726445890897932534ba8792963a45896612e39c3b94b1c447c29d2f42c4648f8af26655cdb0b34fc1c50f18116643c504bb0692bcc515d14e1d2578912ea53429ce70b1504534970a11c415e8c96615e7d857541264ef04f0832c44987926e3bc9f87d12e0fa4e83ea1e2724c84b96616243c5751f22c26422d1b1464550b2dd3b))
(br 77
(br 172
(k 8 28 0xbf1544fc29d572ca4e48c89145c6d9650fa2543ca5a5e49b8a311622a56d0324622a67a62206a682a8db5bc33ca515b4843454502c4af3022244ca2e48c519653ec27ead9de14683836c5f89722a2dcc98e74c44c5230e740c7d9071ab28c1fd370fb4fca2895a425754714f27e48cb794920e4644a9211467184e9314a44a44542846552514a25cce8588baa396d2ca33c9495d0cf48c4a54d0b140d31232252b08991153a4a280d16554733a9887d12a2247d98d25a4dc2788b2a648c9498148483896ade8790b)
(br 133
(k 1 0 0x121)
(br 177
(k 8 27 0x1751f4739233469887714e38c678988bf4cc45c6b07d2542c48b0e728c39d1b0e73462ea67a6e14f60c91a3206b4c529094a2e1f4918912ba28c302235172ba4cd4f28a4dcdb0738db09e3143c93f45c408e30d62549b947236514539f61b64cc7d91b11739ca50bb1152fd0314708e206a795d28a5bd0f0bf15e4cca99230ee3ec739952fa5049487dade90817e8b93f266454819891662ec6795d10246d4f246484e910f24214a5f8e714733cbc8a3a325f4b296f17646c45d372a6504948e925c51c73a0e147152988550fa2744b8a50d61e44a9450ba952678b312122e25c53907131534a79762ea22e9897e28eb785889ca66748909c65f4ef)
(br 153
(k 8 35 0x1572fc5595f29224c6587914626e9292914238c60caf2ca2726794d0cf68c238770bf13a2ecb70b897e28c68835a8eba8779f625240cb294e037256679b61b687a6226255cde92d2ca5149482c53117e5148192d1315943721e2ba4dcdb1312941151953c28e4e46097e17e3c89284e26e4fcb119f43c2bc4706b1dc4c57510329c4a45f96e21edeaee0305712dacf9291b64e4a6a620fe2bd7545c2bd5505b8d643c951491292fc51ade25a4e5210b141c24a524a695725a4a48d88153c9192122e504e9)
(br 182
(k 6 16 0x58965312969570af464878951396b54f0a34ac9b97518311767ca68cf8bb21e28c81850b064fd4711756c28e5358918940d754c4464a29d222a5bd2112327e43ce3)
(br 187
(k 7 24 0xa1858a5245439d034c4aa83e92a4658312e20645d452de28e5285796e29e7d92112922a1c44c8b334265caf9652b65bc8194f16e95898a6e2426785d89695324645c8198f29e98a362be27eab898ab633c6895d2c25f4b28a3a92554908e323248ca996f5d4246988989c64b4538cf17e5bc53d293bc8389085fa8e878a394522e4e4958bf2be2626793718a41cdb05791717633c9292b2ea46d4f246484e9)
(br 192
(k 7 20 0x2e28aa62504c48b7a9a40c7790726e5148784b4cf25222e40c4894e5f43087d21ead84c4bf2eab089496f29419ea692b11b5d45053f22a43c9495520eb288790726e5c4be8fb2824a44c45d48428ca29532861fc4b8bb1f64848796f20e254e307da6238c7794513933c838912c246471117256252988a322a40c839b61292724b4c48bb2822c4ae8812caa791b246484e9)
(k 9 33 0x8daca624468ef14e24ccf1c645c4b97b1b64b4a18af28e2ba8785d5474fc4fcbaa061163bc689172d23145393f2ec5d4b29832fc22e6d90f45440c8d8739372fcbd9171de38c5192b54c17e8d9432f61b68b9af0b13bc9f92b12e1de8188d946a089b98327e94a621192445189188d9155d43bd0317e51c9497b1034fd311071624ad6f1b628a40ca51ad43d4f0bf0b8a2e45451d751464aca6a6228e6d96f1451b67197d2824a539057d1b1f654c9594315e45c96873a2a38c5d5471173bc284970ef40c25c81af64a412e8b9b635a38c9ba1e30645cae9291f64ac87a7e9895520e5bd950a092b22a2c443d29236a7995246748494a2a8e184c18a4a2a4fc688ef1315345d96f2464dc838fb2fa50494a4213722e13751c3f8a736c57cbd97e33c0dd190bf3bc9586d8b150c24a628db21e342948ef1ac22aa18ef14660d8911b38c4fc778af22a16281ab69884fd3125621e948e314656d612aa41c2fd6f0af0c491714643c5b9932ba39c349472fca6a624dc454c1b4606e43ca395b1de818819b6554b790753c14d43c8d9574c42622b976908a393729e5ec7794327e3ec9092b20e15e818db2de11b4c4e31211f4be9412529c848c5794714745c818ef0ef38c9097b27e989532deba88a92916274b3e09ba628d92111543c17e9892e21eb78af0e72ec21e46cd696b2324dcaa96114a51cbf45c2f65785fa2e33c9591b53c22a5fa062ae6b453983282484629432564b4a784b89e4e44a56f146454819b61ce4dc9188da2e40ca996f5d4454958bda2e7489ca0e17e244b499330e5ec9693915b5d49095f28e3ecb790721e22e749033bd8b))))))))
(br 87
(br 167
(k 9 28 0x3488f8fa5d46d834a0628cac8968a95bcb28a52325c41c53921e1562fc498a30a33ec4588f0bf45c4e4db16f046946314e71172fc3047d0e72ec50c8b1151665bc7f19e1763b81c48c8ee45d1f0a412f16cbb15625e7d90f29620d0713916f28c5894b17620cb75cc33c96ac24cc19c505430db45c244a320e39c8c84694e0ea5d8a51194cc504cf13358457c1fca31224b4a69612925080ec74a32234c194b56c22446a521462fc4498a09e5b8628b72822664895611f1b69c92d21e4fc304bf156c48468a11245504ecc533c4ecafa5e25e3f8570bf43c28c87b46162296af88f39c276ac92950c4a4db0cf1ce4bc9ca322b21d5bd12d2be50cad90f45c454518a917652c3e90f2dc40c56cbb625311762fa2e64d7b2ea182b499f0bf4cc45d3113348c4bd590bb50c23d5b1172f6838910bb4542f68396e25e5185fade20e67883a760932ece7060a5a176b191512228c9da3e26695829cdb1231ce5d92b1568186d94327640c518cf0a0a068f92b2ea4588a93b2f687a8e1d22528788ca664fc4ec4595920c598ab9562823a507094a2e7d858a062821629993f48c4a4ac9414b4ef)
(k 9 24 0xb084196168ca590f25e36c66c5fc45c5f68ccb14722c2ec0e88e25622ed198a346cb87d91e03a5989f9251623b8678fa0a3584a701d14e20c47939296275191de0a65f861d471a325a4e481a4a45c43c9faca07f67c6da661ce5184ccbf2c4598999f617e27e7d8c516d32c95895b462dc4e5190b750d1506317e2ecef0dc23423ccb847a8e29cb111536c2c50f0a70fa6083baf21f6b288ab522064fcbc90f5842be8794616229cbf232c48998cb1254bc455430332665f93f23230e958fb147266a688791648d2104892e24a5887716e29433c9911624a2852121e16e518504cf1544548f9391195649494e23e7784b91514229cbb0598c2484608a315229c4c88b16e4988a8e73ec17e4188b0e228c978e70aa628bc8e71821b65886951c2824bca98962dcbb848a8e2643ea662863145486d122121494bf1de242989031465e44c4a71213ec949191411221f48c8b73a44847da1e096554a092f1d2998a093219e5049785b1266d93a2ae484879651822428f845af20faa089914b28c256539252a65e50308d21e3a45185193225e54ab625e39c8f93f5bc49447cef206418948e73ec2063048d0a320c3e92f2422fd331248a91a494508a512f282488931de22c504c39252c43e8fb0589473bcbb8fb19647c9795b4cc4c8538fb21e7386090f2b6504458b11421c44c933296126838fb28c4bcb30ac9462c499947302678588879f65b82589125e1f44c92519e50c5b8a5a8209613277a66122599d227224a8a89127e5ec998a395b3bca6aea1972aa3b87d94e18c2389336c3ec18c584988a50cb1dc8d106564a70d225e43c959ce1122385389d4645b846a821ce51c8f8b31f5210ed3b))
(k 9 24 0x8aa2a8b8a111529c4e91b2324dc4588d9de2364557911540c1743a9031422746d91511532d0f0bf0cb29c8a98a21e12f43ccb23640d5b1031964fc498db2ea45c8789d1421d533029c5d2fc108659524682ea549c62a65388b14217e5885f8ab36c2fc1f45d1a23052f5943883141aa5e494a987b2660f69b87118236c5888b1f62aca094612e54c4ed1518a5049f89297e4dcb308b22e104958ab0a63454d02994e32c174a928214e518a11152cc32c4193b1422cc469711265d59d1251c4d8865a9a73833c53a4219eb08d0a3e634484449622c2bc8b0ab611f4e44854d12c2f25889c9a256d4f1611628788ca6623233c2ea161622247112114d274589d2296464e30858c2b28598b10892ca8c8d124443c45c345472ca2f94d1475e454832ce356c5855f10f15d17c3899e4a420d3f26618b0db51d0f34220ca18bb27e46c22d5f06d86e9987792927e274af9c52661662fd0f52d770a129a908548d130225c538db29a1c438cfb6245345354726656c38a0628e4fcac8fb25628cad9b50a34bc33c5f22e39d3907194343ca391b09711e8b93307d2fcc485b4cf1c623c9f943097484a593734439cfb06311a6249c94e19e4cd5f14d157584248a131225e389de19e3450358c29ca395b15645c2cc5f8a72ec9f8b8a6643ca586788338c5352919d312244af88313a176b08cf1c652c9994d25277a9e9885383d9ce23e3bc9f85b25e116738672cc2165992217641c9712f1ce2c4a90b31cea58539c61ce2eca311f36c57c548a312e4bc285a113a1a21143092f312588bb20e0fa99822cb136c20c4b8a3376388a79393a40b25484b8e24c8658e929ccf05497627420c672562be538519220ce43cef05393ace8514913a42ae5da862728181692e5fa76528b7)))))))
(br 142
(br 116
(k 9 32 0x3bc53d2f1a11572f224c5c8a299a284ef0c21764d8d0aee4ac8b9430b1aaec683091732c29ca28894dc5e53f145276878a08af28653c9592327e43c4e5372c446453561595330a727e4842dcc141c3bc8393e24a3bc5b92e03e976509493021a44b8cb14e2a42897924a0e2669210c224a599411322fc2721de9993658913159085294c309f939266508308e212e589412422826195e0992bc4842bd8d28459844af214425c6103894a5d8509520971854117e13644c4c84d14e504a48b995e5885295930d6f33c28a2a4bb0c22bc4293314630c4aaf231a2bc3911a0c24c8cf1851d65884a9b6a090f14e2444fc5c8a7a8a63461a92292515711812842c4514a7a926d4c11121455249f9172665cc5b86593230c4cd4d5942e2a294a292112282bca66d0858d45089305190db0a533c929170fa1763596b0ef2e4224cd1960a52c4bf05894a6185894e0db504d091930415e588ef172334534c31825ba728f8182a2a8219e589490b15f4509712be1523051912232e26c8c869a4a4f8a31d6584276284b719e3ad0734218655c9d92b594584891371821869fad227eb1834d0752c308224b4a7e8b855cb72c253c4fd65276998204998a50c220ec089116233d4522e584a714127e9089d93746c2a45b88d14e2442b240961294598b910a5245085291f6345188db4249419eaba6628a4ccb115677a1611f0b72bc6189717229c29d371375f4b12921e43e88508923225c2489b1562e45f861af21143e8a72945048588919e4dd210a4a82668a09320995245ba1e0b12244c8bb19a2e49c8510825246048556421e13c43d4b0c22ec2bd332c45c87d0f221466aca19ab08294a588d2425348119e1fc3094132c3ac4b89596e4fc4fd0b1964ec4ed4f2924bc45c9f9490fa5f89ca3e14ec486694b12158444885292878b290f1614cd1930529)
(br 104
(br 115
(k 7 20 0x51a3e758bf0f25649323e2943c9413345084c9722445e42e52931a4fcb29520a89269f88925c2a27594e4c42dd1907f17ea284d89f9293ad0b09719a294ac85d48414659a0646c4949895143c2a45f8c30c316652861a3617e3f8611964fc498a10ea0fe24cb50a525ccf)
(k 9 28 0x17649441d1f332a8959159484bb9172561e4549190bb21e9b88ba6216556d2f11f11938c598d32962ac49a520bb4bc658c32a22c45142c53947c1546194646c41d0308b8c327640c4f52c42d210a516630c488a930240c5c858a3e8786590326ca724624232c5096f132594539252324c49c841ca12c49786594b11628c6188138c52871a1e21e2ecab8a11725e5330a92162ec8992f4a433434cb12321d49088b2a2244528b514629c5ccb91c62cc9312914e4bc5da7615219a5da460b11fc50cbb11a32c4fd291431e4538a91a626655ca31292e29785451343c858519394651f27c172879372664a4718bb1071e42847f10f64442c9f9260e341c99aea29617458a2e0fa25c3ca3e21e659162a43c9a913b4e4c588fa9e594b89612625649487da2e2728386990728c24d4b15113c50499a1646c47d0f1392eccd0b914a285210b10fe584989292565bc47c4d1c629cc096509e2ec505372324846594b2b26181823b9762d45196f1421764989721e4d96e0ae102658b71862ac4686594a5bc2446982e4d345c8d8891462ec4a4970b941c93151152124928891714e490899a822c45b91b3024ecb99130b143cc48ee18f2ec999192ca57c97a061764cc8397125e4dc988cb48c2d4949250f24e425c5b952152668539862a24645897223224ca088d152224911891510922e5392951f0c31362e419cb52c212e528a319a1e454891564bf0589521f42424d86b23241c448a12ec4b8998a928c20d030a324c5d51f0b74ec65826d3744c0ba5da5e1365f84c455c6b16e5191b14229c8989b1261dcb78cb1c625ca508f9461624b9860a1294519210f212e898b12d41461d8bf16a30c3e879053a72508528921462e925154cf))
(br 140
(k 9 31 0xd328ca72fc718cf126624cc8511f4658ce8d24e41c8752a216e28cc50aa17619e5f8a728a644a594a1512041ac5130c32643cbf14140c14c690ee32ca88b529224cc89362bc1744c92a16a19e52ca91c45445a84c98a2c25f8af2243142a4a71842648f90b1c6644739591462ac528711662d428cc32441265484c98a2dc388cf0fa1443097112a2d4c88891223c89c85993316a2fc584512a46289990221e489234bc2bc998b516e1d4ac90b1122fc2d49123e30c719912e20d6a8aea36c23e818214a71a65bc5d8db15e9988f9a10429c86128a0bb36c710a72441025fa8262434c5dab621ea58498d214613e6d98a18a186a593218aac87790f17e505290a342c2525f9032ea2ec629b12764e44490b23e524a28f20bb4c52f2e429c4a4bf18a3ac204cb0fe22429cc312e2cc6d8619c61512865f9452525249c8db1868f8a08db0d62fc8f9390728385148193b1d629c599631865951f272ba8b19572e6266a59651d630c9ca2e1024a85f89516e25c8393610214e3e83927217e258ab22e1c43c855a465cc548850aa25445cdb1440f240975272524b2a6e1224cc988c34bc266214cb8e3204b28408a21565488fa161544a8a588120625c9107d1e4224991610c689aa893750406e618bf0aa1c8718a326e3ac5990b18c4dc858e326c52c5f88913e65c27cdb1324bcc50b713716638c5588b9d6a585b9b627c3ac5517d4bc658974a45d04b97e36c9187705b41c264e305d28c618b705e0642a47109929c264b30b33144a8bb2bcc1)
(br 144
(k 9 29 0x9c99a8596e57c504770bb1f461842cfb39c9b861a5e20e5390f0c327c41ca51b61169582524294e5f9752e44bc34c669de176504b887925e36ca1929256585570bf5dc3f90b0a14dd331290c329c4986197e22c544cd0fe14ead8690ef0ab2fca68c34cc8591219a7185799e067a72509492f24a4108351ce1de5f8c32c25a89c92a1442e88d13b15e5ccb794933a0cf2bc3b89b2dc75833c1a8b725c1e8ef0c26186997228425c930cf1242468392f2664a49b96f2ae25e2e8db14d33c5b97629a42c9995713e15e8793752c1433ec4bd0726e27c1093327e1845b82e8d20d45c8a121e4c59d28a5046184933456c41ca130e20e579412f2176ab85d92644c9482b64c4a696d55cef1c6998538b725e2664bc9f8ee5cc719432269da722662ec2985ba5234c7195112e5f9620a52149c9962d24bc4bd291163ecad8c307f29c2d25ba6e0ee29ce321618f0fb2ecaf2722e49f8b52d627c544a71b63ac5f95f16e162858cb41c15e588c31361c6b795704f14e55d2917257c9b82fd3b0fa30c3f94526250c3b8a10d2214b49372dc3eccd43cc1)
(br 96
(br 156
(k 7 17 0xc325263cbb09f3acaf8c30ee8b88b94314e5bcbf1c615e24d0714f11738cc78c34fc2ec57ab615e24c5f8fb14e53489aa204541c1c4cd1722cc5188b1291f445c7b02d63c4c83594e30d1f14325226c7d9512a652c9d93318a1168391b25e6d836d1f2da19a5f8cb2fa41d371370af52c20c3ba2e20e5f88b9c62ae6d8a12761b63351f0b127e23e8bb2215752ca70b15d4b7)
(k 9 39 0x4f8af12a3153123e2fc978fb1a5691372c4315911415245247d16a2666d8c30c51c650c9b87d1865b4a4b4a13ebe843c83b52644be97148c1265894e20e4fcbe854a625b8428c528230cda88a16522c14d330fe25c5d9d52de3ec5a55b0fa2a48f90b1866d48d11b352d08b4823e4584510a2c4691314cc919a11f65f4d48a71862d58d6f4162a09496c4314c6971322a282bcb721e1e48992f17e4ccb902cb5230c510c526e1e4d29a12da6442965b8bf11f3142fd3f0c543c515a118641c4b8a75a42e4590c56d4514b11175f48116d0c5034aca0b729cc54c41e41105d98a594b92fa18a6dad218aa28718826d44ccb11411641a4a11696845a8c30e45a42668795327e4bcc522e5048f9450c5694a18b4a16685d905dad250440b122d2286b2aea34a38c549452d2a685894125e46cb78792e647cce85ca8a624505492cacc83156928241c2053b05d0b436c3925e284229710a25d4cc9891c6594469495842dc58858a924c88385ba3e38c629690820e4428fb1861028786d8e2244504628b21fc5784094e2d45099911a2c44caa222417e9b84d8bf2962564dc71a6630d1715e664664b10af32c9d9491461574cc618a74bc3126a4d883ea164bc5aa7e6644bd4914e684519716943824c9b10e21f4d48b52928f88faa244c2668b9b61622f614c3587d1869885494e14e14e2e87f544c284986da9e388d691326c5a45a45396e12654889aa25c88f882152545490a72924bc6d91305d5447584118626c264cd5845445397b1b64dc8909738c5cc296a796e224b08e317e2924d832c99334c543d29))
(br 162
(k 5 15 0x19a22c738c315627c4188907a264368451522d43e861)
(br 92
(k 9 28 0x1910610a51c5332da2da879c5276408266b488b0ea428d21025385106d2c4215750a793f5a50314f6644a499a961622489f8fb11630c53903103314cc8b1564176b4b12075634bc98927e6943493b0a22c4cc975495311031312ae2ea5fa6625c3ec518bb2062c53b1b618a91840d0f4943154b14b14e3ece7098aae8989f90f1324cc20a8612639d2b20ea8843cb498a664ac93f1a6a683144ad03162a8898af2266ba8a8aca296b4b421b156cec95931252c628668b4a6694951332a08315311625f49b8c3024aa22649bad65644a4db0b12fc43d6f103594a0907524544879572828f829c998bf544668850f22a48903a9420b73bc3c93f1a62d44d8498a12bc24c9f0a136cc50db184288bf0cd186448508a30a22fc949371b6538b994a23e23e6982897e2bd3306d8e21ce5082914a30ca08bf2ec3bc8b86919a2fc1a4c54c4252ac8a891f14e1e49f8a12b65b8bb08b30c2dc9b17e14655c890bf29415e4589b36c2253306b20c4dc45a622e62ec578ef11f22e4cccd39a5045f8990c2499629c82ac1dcd33bc204499ce264528b312f30c6d8628ef1165b86992e1de4e461a921ceb789d9572fc24c6689743d1b0ef0971de1e48fa7e27d0b)
(k 9 35 0x53ce30db23657c9b94b52434abc9253aa284578a72829996d0b717e40c309815944953f12529a97838d2533c494c6892292de89ba2e12633434c71af250ca59712daba85d50356434cba96d2be534acb32157093334248eb15e5b4b2a66504314691164ac719171c45ad5118613b3345f9912ea1465794b24a524ac97330654453c7799e40c8985ba7e38c186ada5e39a8ba72256276b096527e534a498118d2921025858152c5855914a2bc29c4d9612b2878bc93f29650c9d87d694126878cf0cf4cc3e92b12552c7d85b93b1165d85787d29d310d31312bc678c2196388668bda1e4ed13053a624cc529131ce2bc3091f2cacc8c197d12652c31471112184578cf226334ac8a74e432c6986514e31421e658af1743494f19a166ac8812562765f93f4bc2dc6782993f04e45d20c990831848b99a19a5d89c8eb21e3ec5a91733219c5598a22e5f8564cf17e4d88794e22e1163acb72921de3f8892c61665388126219a4b8458d3534388699762725f9261de2fc92869a1e4e47d91309233c4daa20b712f25c5b19e2fca492b136564539861de45c7d90f13b22e5b8eb18629c9ba660ab14654cada727786716a50475853136524c527e4ec9992b2964c43092f09910f22e2dcef0c222c9592f23e58c9299a1365d85b99e1123ec9594b0a64b8448bb38c1169c90f0c22d4a58a908b334831312941c44498622e22e9297e2b225c0645d1264c4a709c9363eca09330b7544988a736caf2c529))))))))
(br 148
(br 117
(br 115
(k 8 26 0x17e2642fcc521e4c89722e1ec4191f1122a42dc7912130c0f26294e27c578bb12b2fc30c5f94627e559192e42fc8b92d0934e4b892144c06b3154b13e26c538b71761e4b885b97e5a88c8cd16e2fc5d0b71952b22a41c5813144485b97218625890b1228e564bf0b92046252311728e2644086b14625c5d17621e48c8b9130ca4ac618a317220c8f889176668125894c463c9195909b2dc4e8b91764843ca9a588538bf18a264349212342fc459710b73144e8b322630c5d8b52b21c4a892132c2043889b1562cc104668b92f623c448830e2588589261022a85989f9728588b90b12c3342050b126db83a96a1624c4a90cd296296189211524b4390cd1521c43e8851122fc658551741f48d04e97e2c52312d464d1)
(br 135
(k 9 33 0xcd0cd2cc748db0fe4ec2988f1252fc8a85896529c2fc8d15e24262c5547132c14a5f8b109b147182498bf27629c3a4cb0e25b8b0a4214a688a78db3064846891323e4fcb30a917e578518b7535891a5524604595310932c432d6109d2644c54d0bf2bc26c712420af24c5f8cd30454c484931625985b8991d417e6d85f95e4484c55744c2cc40a3e1322c4d10c116e32ca70bf0812625b84d98215e58858a3e44c8d5ec304c30cd1864b465a6e11a25c4c8688fe26c968b717236c5785c8b116a748a58b7162608528a598249aa2264cd15e304229372a24942b8b50b536c36c6730652cb085313a1625185f0fe2242c4a492d15e4788315247c51d130c132c5f85c94e22e468578cd17e6198a29e45c45ccb26e1524289b97254c30c4fd172bc29c3a5374b44ec4953734424d2315515ec58294a71268f842a92698658c11362625b86897e53c6185fb4628c5dc8b0c32cc25cdb05b10a5742156554c1eca995e2ae2ca9da3e26252d171151a26052d0991a630c688a31b62fcc591723e4f8a88c152519)
(k 9 33 0x968c538e6dcd39972e65fc5298713a30c4790a429d2a893f334dd94b10a5f9652fa4fc4f05594e9882b8f625a8585f8c616e908969b6564c08a3116242315230b71fcb981d4b15253704cca1a6e5fa8e0ce418609660a32fd3b02fd4b1464cc9f87f1162c4909514dc41a562a28984ad3729230c4c8b31061ec4591518a256538c12266589194327c51caf1261063a43a4294672fc67d370b323c2bcdb0571524642393e18a1ac274bf6444e45f8a929a1fcc788f28e8985f89baa22bd210d1182604748748fa2e4548c0a3214ab29490e95744b5572162429593b29c27c6299a8f83a4578cb1a25ec2250b302524ac91317e585210bf52c97060a7e3446591933e19a3a422cb75bc5657f1390cd1d22ac9b232156cd94b1a234c51ca7106a7865c9f93e5fc969871a63589695b1161ecbf8669561365d9471414c43584990630cb10a714f1264d90b2324cc2dd4b17c19a2ba33474936564a586b08265c2a4cb23230cb714f34d7308f29616eac85396214e42ce94dc5944cc8f36c594538db13f2dc7f0cd0a734cbd8c523236c9b94747c14eab9150fe9584dd4b25c4e5130224b134c3d88b0ea5642e87f16e25ca58a72c209b3048d2b644c52c1749b09e4544284c4c16945b8a72c2274c514a14e5d8bd94b36a154cb96114a234c48971d24789591f30c52d1911309b2dc9905898a14e60952262504cb2bd17)))
(br 137
(k 9 28 0x2860bb2d65649f1b62b2629172869b8a8a9625e5782c5374ec3345a8bf19630c629ce22e55cef1430a33bce90af0c54dccf0a50a52fc3bce30b35bc19cc511e30cbe9de3145e48f99a32c5f88d30230cac8e70ea1de19a4995917e2d4b18c323e16aa39620c145c589d211a2fab8a5e162528315913020e45287d0e25a4a912f5843bc618c25781f4ef2b232c618d295951c2d55111734439cb90c10e42bca552c55c2947392f18609ca34dc2bc7393718a30c668691632c4cf13728631e3f95725e16a8b824d171f628c97973136bd8c502e93b2c4a392d10a28cb49de5da7225c4dc9d85a51f2d6a186899e15c32ce714718c26e6893610a468738af22cbc8739860cb50d4b0af23e2ed7b15742c55c47cc33bc39cfb4842a42bd252a20fe588c524214f3bcb90ab304334b592310226c28d4711e5a4bd9630ef38c6d8cb19e2ae5a4ac8ce3149917b1de6185785198661c3f9792ca5749892f12e58cb49572423146587d39c186739f68a830a554ae9950972a6ab8b3624a585d302594969590cd0832fc5788b18232e304cb4ec4bca3a9a549370588cf1b62d44ca6e11636caca8e56ca6858a7624c344e730212e578618478e25c85c931454534344b952c25c4d8b93044dd2d54426e6d9311c622c3f9471ce32c678bf24a16a51caf073932214c08c13347d8a3986628578738b09692bc2fc931f615e9da8e4c417e9d92e27c304b307d17d264ae8b31c6534988e718aab8aba5a778264ef16228e678cb2f64b49b92f3a50f)
(br 157
(br 97
(k 8 20 0x4c85391911f344a511618a2653715e14a3484c946334294909d210a2649f88b04294e5c8972b24c4564d119a15ea188c98aa3851ca523429c99962286132779820b90e48c8bb15e234589ce19e10a538e32560da2e4bf09f1a443ccb10f39c25c830a8a428f8908d34fc4fc7191f2ec2e4c50359de5ec9f8831c65dd33204851d49d21656c34971232454468c510f11f28c9916a14e608e315e1825d86899a17e47c6988f946314528a710f22c22caf34a3bc718bb2c4296bfa661de47c518bf3a4b7)
(k 9 25 0x27252c5f93f2662cc2665f87b23e1166592f26e5485496a1162fcb11a1116778458c23ec1625b8ef1d26984e8cb0812144994e2322cc42cb714e4c8878bf2324b85384b17e25c5652b08290833c8317e34ca592f12e2642dd3723e68829cef13219c628db12147c2dd3913928c8a93316a55c35aa785893e55452cd1242146ac8e902b94e698ab91216e4ba1e23e3bca58e92421ec68a8e10a29c698b712e14e4089794623e928ce93e13f25cb10ef4e40c6498b7304bf14716229c4f899aae36c9b9762b2544a58433121129f92527251c338bb342524629ce5c84e8d27488f8e930433ca52965649886111f38c47c9714e14a4488c8469824e52f1411825f8608993bc25cbb06934c22cc50bf22a4b49c9812b213c918ef16e51c2fd332a47386092122a274208712a22a4458a314e2cc698499b627c738bb09d2dc629722a24846988b28227c5b8e718a25c4696114a32c7515924a12e564bf1d2264314710c612e718ac92f28c274930991473bcc1077ab2be8608c52d417e5394a11f1c4db05f92e4c4d30652b25d8314691a647c6d8bb1461064989d11a106248a91d2264b70e71de18a388db17e3a44c9725895e09096f25cef1c615e999872a248c9288b2561166288795b2464ac6da8e1526584989f097152408c524a28c528752fc4bca3a8625e6984b8bb1968585f94334443ca395124234d1f63c9097d0b62748a95517642c4fc9092e4b4c38909a62c2a588f9721069185294b2cc12677921166878879961062ecd104b89d1f4bf0530832fca8885242494a08a51622645190b17634c68a665b85b93f07b2bc22cbb14643c659ce08b13a345210d343c628a50ef264a79254dccd))
(br 152
(k 9 35 0x624c88c319e6b4d9983594ac88bb2e2ec644aca862b27d8ef0aea2e6986dccd4bc1fc588d328e5649596931451c5ba4a5242947d8b71865e4a492b2b2504589472bc1ce8b9594dc2946694729e30c50d370e22e219a8b94d15651c5a557214628790a50cd2a4b70d14643344f94f35a6549f94d2ca2dcc109f97e464ad86718a34c5394d644304ef05f92664c6189f182494a68b72e459468963186304a39461363487785f9525786448533c2ecdb15716527e578cf1f6588778cd10a2a4678fb322a4a66172196609471261832d299a7e5244b8af1336b4c8891962266678688cf28e5352b1ce33aac8db544494494af29a5846089711630c689812e624c958cb1ce3ec97a960af24a2a52f1de15e3e8811361821625799a1de25c6915714b2bcb716530cc084da92266658518a919a7389293314636c4d8959862566699e1910f234c2d97e2ca286b98a0b02588a918d24aac857a5e2d22bccd08d29c6185499639d170b71b62e47794b1464ccfb4541d454a4a28e9996b26e28c4f8cb11a55c27c850a91e44985494e5f8e716610a2bcb70c6962494cd00dca519a5487538aae8594b129638c7d8db2b64dc5995d1ceca85883a95e6286294f1a614c3c8ac9365754d05291ab085f8b11163ec2f85314e5445109b1622948106295e14b53cb110238818a928d212f2147535a204334e71951c45642989b5342ae5f94a5c82085124a204658752a224c6d85f96e3347d0c508b5ec495891654cc9b89b9a62b26449794e544cf0bf05497e2cc5794a1c43e85f9a628c5392f102584c48e719e3143a8db46425c1d4af26e4bc698cd11a2dc5289d2c22046591910a618518b125e2fcb58db0da1e436c7d12f21416e5788d26c53824c9b20429ccb0a4a9661858969334c105d02e93651c51c2e9965f8aeac22ba38d4b25e494204274a533438cc11ce186588738da31a274b93450f)
(br 167
(k 9 30 0x779d24bc628bb17e17e918149b6d49822a4c08752b211f45c7182968bab24fcd4923132304ef19e36cc487796e2b24796218f2c4678db3a224c2b98916a1623bc698d24645492f132304710cf02617e2ed17294564a713921e33c429890fa2ec5f8a09527385052d2925349c92b2d24cc589592c2162565510c143c62a8e28e17e604b116a162678991b60b12fc291843a46d87514a28c5a8aa23e3bc9196322e36c5d8a50a0a723048f97e126409510c522e304408a513a42cb70c51572fd3f16325e52c459a208b45cd311725e47ca594e1570d32fd3f59455d3718d16a47ca3a921372dc539571511627794710268434a660b71524fd3912f2bc2bcc50f27385b89f2ae4cc9b858a9213ed086b4c12645284289334c1e49b94914d55c2c4db1a4688519ce8797214952c9192b27e292878cf15cb10fa2fc428a5102292749a1157272a0874b025ccb288b1410b917e42a6e28e24d610b126e51c779693025845fa5a0a38ae7795113e2ec958b31561365f96518a22ca190b3040d22c460895941265471a622cc095d2e60ae17e4d88b216779651494dc51ca52a40dc5ed572165cc699a20bd85555ca88ae50c6990b1768f86083c962176174174291b6408590a38d31363bcb11021844e9121d2be8878b11d42c4a50b91b61644e88f1d24dcb292b14a47c9f90b18a38c55932162504609520bf62c34d2d13268a2e10b47c2d9371b62ec4dd331331a44e52517322c4dd4b0933bc274858ef1768b89993743c2644cc9314622c8b9362ca2ec879811a651d1502e90220c679650a234428c99179302588b31331362c468a1e176628754b447c5888305b104548bc91e2ca4e8a51d25796e1020991de4bca324a52cb117e1625c836a7e2ae2e4bb1395c45258d2d2316688ad89b3424fd0f39ccd)
(br 172
(k 9 35 0x2dc992dc549c5362554b88e31a6858a51461a29b92f22a43c778cf17e1ce2dc9d0a92cc3487930212f62c738570da2a48924a2ec6294909c92652c9f95125651c9b89719e1a226ce70d1114344530e725a1e4290896042244d059b223484d916574265490c8a5a39c4908793251c298bb1a66044593f5e439c39d15494b112d1962dd610739122fa9c8492c25e46d9491021f5210c093f204e911715b2249288b0a62964fca4a46162978831962cc1d4e317e162958850fa584a895e1ce1ce8789baae26ea18738c62865d8ab1214bc24ca909f9ce858c58879ce7788794d10a348499b61ce6287791616233462885524524534ef34c214344995944e48794927e594a68495172423a9470aa1641c84e88a22e109790fa29c4e4b5152214748929325797210a26e68a3210f62c4b8e727e1b43594d24a28e16e9697b0a342c959152864e44bd3f0b73347788c86b27e52c779ce4c84089f92f2745b86d2fc34416d39584151334993a45d8b518a6041b4a88be8ca50c5a90b13f3142649d18b534b28e90ea294b10e713a1d4528852ca32c458e91a453465a420850974fce727243c7488b2e418b344a516a116588c52422e4d30b112512c659192c23a41c88790aa482244187f1ce22c5d9625bca3834cb15c4295171172dc878a392127e3ecad9de15451cc52a20e4b09192bcc3)
(k 9 26 0x62424d0f1462ec6d854af612617e548cf0d108c5792e22c2a856c4726c49533087932628978a927c47cd309712f34c6293313613287a6e23e25d5118923e9190b0224d12823a44eb1621e588b916525a3a4ad8b1152998428da23c50caf09f0be26cc10e317685813e4088a4945798a26450cdb45c4fc87ab65742f89726c9c8ad91e52c9095125e42cbf87d13950cd488b1514dc8f8a19121966882e97e15e2fc5590a73867865a1e10f22ebd8588cd2bc5d8a30fa4641f45896a21e2bcc10b13145bd4d2a2a383054715443c2fca1a8e45cbe9652e44f83047d0e723e5c8cb29c6541a43047d12c628e7162468d393f6a447d811531c5196544a69432965ccbeb165dcd5868a8e4fc4b5170d116cc088b89f47c348878a70824c9a10b117e5784e490a3e0e2578b319625cb089b2327488f89726651cb9294544a397312e56c9297d2c22d6aa823af6314544cb29a50448469a8617ea58a3a2a2967d84ba7e13f47d0b0bb21e2c44b5472fa1fc4b93f45c51cbe94318a464e70878b634c5d88bb6e1769f96f1721fd33204c3)))))))
(br 88
(br 160
(br 116
(k 7 26 0x3bc4989711f34c25c6126646ca197242c3f85c9364e8a892f56453d170c084d9a61241889325a53c6d2049c8a90ba1b645c8d0af1942ec951662765a89d99e2766089907f1592bc47cb712e12a778a317323c4682bc7758c33cb30b31043bc9b05b92e5f85b9722c68b98605f47c4585f95e2a4a48ab1262645a857a2e3045b85f91726c20c8fa4623e2fc9f1232a24788f8a897e5d83888f0b72052d21626e5985f8d346ceb)
(br 104
(k 8 28 0x2e8620ea0c428c28c3128a50c819321767585b9525c5391256549085e4cd6041d6c0a9a0a41941886d0e4126c0b3201501d1243289316a9c8a91d60a5890eb1524bc5a89d28a30c909890321941cab21c57916e6f492971242544c695d3b2654335893521b42495905217c3d8c30ea2344d050ccd0e2234bc9450a93ac97932b2881041841a464e8970b722c1dc7b0b75f4264390395644bd4708b12e268388cd0da4bc5f9a92b21dc0c90214b23e6a5812b228c2492f18148427236951334a3a4a11f1c42a2a68532064bc9d17e0a41c89924cb90b709b19a50c991865b4149992426045a8928925141c8814b423531)
(k 9 33 0x7584195e1d6458759262aeb194527611e9789282ece72aeb58719261decf89993e4bc3bc73a461864b8999152bc6245d91733e665471471c631aa496d2ba24cb29332fc454b74c42ae3ac18a9c9461b4739a92ca534b90b930c328b512e2744a89117e5744685d09728e4b4b695d22a3ec5b8eb2a46554952c2a42664dc33903124a2943256a683927617c5f99f24a29e5792f0c4a92a38b733c4e4b688a4bc7389728e064249510c21392dc5789f22a184c68ea0da929720ea409231815f4148650722745489132a5942e892a9266827438a9c88a5f4b294d20e2fcb935209ca6e5c91f5e44b8950fe29aa48b50ca17426c8d102244db04e49b92f2e48b98d2ae5e4a49230324b47515227450ca58c31b65743a8b9654188812ca1746549112d0a4122988725145aab213629a918b707251c499a92b21725640ea348af136a182585a0642685c8722d42884b8ca185250b95140c25c9b61252e48114929a4a85d1772863881864d8af5dc5f97d0752e4b689314619e6d9590726a53909c85d1a42e4712fa2fa6d8af045a4a1483912a186a68cf14d5242504d84908b13e2bc690ca9c8348b925e4dc4f9c1102565430b91b461861a92136308a485228c4b8390b929292849559274cd0490495148d48448c6641865b88b20636c3d92f181206499451569c89cab2524919652e41c8b51491944e48d0ba2924a8811222a5b10b708b0da314691264c86689116630c5d8ab1460d24d85b9d60641488d10225433447c8d9de0ee4d89325e2c68b90312252426c9f1d641c136368692bc990669324b83344c8ca594268910a21b4408690e41de24a620692bc408912fc4ec14c0dd172764bc40c8b16e988a30b317e15e629d61d63bc5ba8a0af16e42c4b9490f61ac7594722c3f81dc7591625ca486e0e24d8630974fc55822c831364fc9b93e4bc8b99a09f3ac5783b99a4c85797d5b42bc8d2a4c1)))
(br 184
(br 116
(k 8 23 0x10b40cb68b72ae554a594921e50c28e9d97d2aa6a4a590b54430c92a662a24cd371251035454513b28e4dceb11545c1225fa3615e23667a261515344552f236cc8a29492aa23e5792f2362045b9173042925f8c148c28e2d4514c319ea891323645ca5052a6655c8d8eb0eb48c899362662fcb689f2ae11f2fd472a61828b8ef22618644ccf0d31862945d8cf11f53c57cbf14e54cba97d296578b985788a8a89da4a14a3ad5913b05f16d4ec8995b0da52446986978651472664d84d9472ae3ac494a711623e5b8bf51539)
(br 144
(k 9 25 0x12a0d24482e81d47c578d330c69136448350af1c40292e4cc25ceb03889b25c5393308a1e8a110f4c4d2829ccf1a64cc79045a6230c5783c9f65d85f8cf184564a28ef1ce186a6a9613b1d6ac84498647ca59552668a825ca29591d66649688d0ba4491523e0149b9316040f29292f23e254508af29a62426cc11a6168564c32a229c999371d6514468bf00a0b49889b5b46c45a8d31f64dc5b8970c247c9997914209a0f2c48b708a25c308691c4538bf2941a4534c314e4941348d0310e2a29d91421e44d85fa623ec262778a1a8e999590e71f64cd531d62e647c89a6e11a29c61a5e14a05d1a4c329a26c5188d15f36c6980c94e30429461a8a23e7585297e44a722e61851dc4cd574e4ec8fb1454dc51d5112e5549680ca9c912738a899d2aa4b4529022765b832e678ef0c342c529122dc224e72460d5590893628789d0a52842945cd3921648c878fb6240e24942e8d243c969d92a226c450896a409f4ec919de554969a908a2dcc1262184cd)
(k 9 35 0x17312d55ca490325e38c61829cd147c1e4bf1de23e9d89784cada5148b9ce33c45c2349945455c4bcd123e3144786693e33c6da2622625e8a91f25a578ac8cd6040ce1d8a311e07c1683508a0d32243f8ba104508b70c252a722ea28e4cc51d1722ace94511b134969590952941fceb24a1762bc4a8eb16e508cd073b3a2ec929451d63342692d1b430c314578e751ca78bf28a21e99840c9150ca5853d4924a2045089507a274de89728a534ef1150648b95d0e22dc13630cad8e207a4594f22a5649286d17e28452a7218622c4b96514a6984599e272494699170a530c368971225e44e4778ba0954e4bf102274610c3122514c69952ba56c5091b21e5e4698fb17e33c99b323485295322e535810664ef14325cc08b71a48b88d38c1425d9a205da2e3448188b1173046191b11534c2354519a0d2758a34e49196521ec484883d8a68ca928c116e1c4528524dc878a14cc4e8611f628c4589719a34c25c53aca344ad95916662422ca39ce09151d2f081a6625cc49731cecc877a361371ce4d8eb1163449797628e4cc22cef14225c9283464da8e284c08a71a687896b321823485db125b85d8c544c09348d0f11b4bc5f8a125a2dce310f28e8b86054d2ba1a49d90314e4bc9691315d5d4cf0a4a1e33cba98925e3ac34d172266644e871454334ac92f16e39c678a717e284a5096a8e29caf9372965e46995b20622a8d8cf14722e52889a8a292998968e72262953b12522a44c7597e1763bce30a54bd391e53121614d12626e9d90337a33475817e99a6e25ca58e35248985957922660cd28cd37a878e71654bc4ed151156044cd99092a2aaca622248b96f23e42c4cb5208d0116968baac84d0b50fe47c8788122652912014064969322da5948f8a50b411a295391044b49294d31244cab94f1ce5148fb022ca4b4cd14d132494293445789122a52551)))
(br 172
(br 116
(k 8 22 0xa704524a4dc4dd232fc9c853a0e172b2883a5628e5d93f13225651cc322620628e919392267786185f853986579231723624e88aac64dc898a529a8b843d5118615e928ef2262ec9f94964445452c9c9865bcd095725a4ec5494d2ca53ca29131762d452a5e18651c418b317248c4b51710f5441fcb720ead8cb93b26e5bca193f22e1428395716644c7589d96e8584c95e618b714e42c8388b292194c6857a9e43c40896a8a55c43ca28950da9d84a895b02194691494dc4e89594a48ccf)
(br 104
(k 8 27 0x5b93f2f643c81a624d93b20e5bc7909b2240c643c8929a6183f85f8e726ceb00d4cd1e4290820f224243c9d93125ebd8be17651c2fa260cd2256d04daea12e5b95712621e8194d3025c85c92f1d614e4487f42c0e71e41888929a1cea1890a7242caea8e66496981206af88390b34c0ba39c7917e0ba668b528a17675841216224a9051d9d744c892f25656c9901e53f5d5650b91425f4d69310ca1d490844a4a5345a8bf0752741d4810519030648394300a2dc148518b727e1b4cd0621044847f072112698bb17e4c45d5442627387f08217cb795117641c9790b28a264818a2a721ce898448992841e4b729e1129d99e2a238c8792116a25c3f8a316e23c5c8a108a0d42093113a204a5)
(k 9 28 0x4ac8a9250698452462e49baca2ca34ca716502945cc52f216537a114ae99a7d87d97628e52c8b16b2b65749f91533c069634aea1e718669032b64542a4cf0b2b127d88a9a657cae8bb18a2452d17551d376544557526c2f94b05d2bc5d5a912d44c5c887922684c882fd475e44b59d12325e50c4b93b2967182063c8ea2e55d49443d4d0bb13f092ba887b3a0844b4ae975146928878959d6a68baaca618c48bda4a6441d56d1a631440d7515225a51ccc8ba28ea68779c61a65285199e08a0695d12a9ca622d4684a386d2644bc1352b6c44948bb021de1a68789897e39c54ca71f61394c46d1394ac4950712b2465353f13124a8a8929121942e8b51324b467945544858678af0af34c534a89472f213c5789d96a529131d614e5c82497e17e28e67a723824e4cd0d32162dc5d99d22a9791321633c5f833c971cea683696ea18a684a19d0922e91529c0750f13129ab68ce8cd0922ed5117519d2bc3f8811763344e8a50e44ad2d0750ca8924489716e14a3497d62407414949114224b512f22a5bc9f8a716e5d4a68e714ad88518348925c86750b05d43c5f94b172bc83a8b90d42d4224e74e4c315102d5d4598b52162ec1a8a190b0252864ec9b8ab56c5186d13b204d490f292454528a106a2dccd0bb4c4225130f21761766997204a4549da7219a50ce30e321e6d9f61a61a6978979072722d49593716e5f9451154ec2bce72de2623f84d99e17e7189d9de27685839c67a8e3bc54d490ee21ea693b2b61631fc778d34bc9c8979f612e9b8779761de859861ce42c186af8cf1de42d471162de5d8a30f22e513030c5d224a293108a1944e86197925a3aaa221626e3ec5dd0725e2cc558ba0d41a42d0af28e26c6982e91242c7b05d2f615ea592b15620ce702e9124781a4a1114518b70739122846988f1de2dd0f12f1ce43cb906911e39c9d1474e4cd49521)))
(br 190
(k 7 28 0x4a8623ec9993720e2dc698688e73ac718c3107224a50cf104c0a720a433c33cc31764bcd49253a429474af22263c8a904152441c5789795b4ec9b83aa5643c525250c344c7497227246c69a9e2566289184085a6085b549256b284853b256664999252c644c608d12ba46c818a9082644bcb2a292488cd)
(br 214
(k 9 34 0x242758a314b34c7785c9860eac09131f64dc2e53f4e48794308fae658cbc875a6e176918a8a2643c5c9d22c64842909f874a72618d116a6c4cf147172a7830c58d5f2964dc718fb1264cca3a722be7494f34243ca19c11a41729c8cf1392947913319e39caf93f1de45c348af2a462a9a63430274a4a24447d15029a73aea1469c873b123bca58e346c625471812065ec38da50e3624a18d29de1a2a58fb48c4cd2b0b99528b899a4a6f45344dc95a72a88ba92b4fc2f657c7d8a716e2ca6793f286694ceb02544c48c317e344dea1e07392666d3948428e44c65c67946a68b58d23ec4e53314d38c578c4a42272958c4842704d397314e45c5f93f5b45d51531a9882f2baa62668ba9172ca10f5e49cb4a634e092b23e30c74915226544d08b5362244de8cd242608878879523a52d02eac0af243c9f9d918245cbd9432961a28996d34a624a392b242988c0921494de98d22a21e968cd2c66c474b2a0a3a720a316aad8b91223ac7194746c33c73a5641c30d0f0d123638c7d92b48ca1843c3b4cc2dcc10a8a567491714f0b928c958d132a8f828ce726225c5d54720e43d210eb10330d655345450b22a69cb998d25acc84e44e4eb534468908fe51c2e51316a174ba9891822a45b53b12a2727491532a4946692d55413f57c5c907206a693314d5e441d7321e2724cd37121304484530c30a430c9ca5622630cfb0fb48c5382952112e27c5390717e43cd10b945c484959792464cc8193615f4e4918820b94e555051c97625951a91a29282953953c494911d63348a92d2243a499)
(br 166
(k 9 24 0x1a65282e8a547c7789b18a33c7d89b986186898294b91d24b891a9639c4ccaf0e924681845a1e14247c5c8e749451433c971d62bca59031ce5b462a5623e4ac328893043042cd1f17628e3acbc98930253c9995e25647c999a61172e4899de0b74ac9b0d30d326651c9d94b2dc4794a0a547c5786718251c2dd172264bcc30bb39c29447cc315e4bcc296f33c4ec8f9172264bc479031ce33d1b09311b2261d64f88f07b0e4699172942a49d8492dc33cc30a51863ad4710716e3c84d8d32e4d14e43046192218229e9c8e724a1725d8cf1223ec5ac75986a484ece321e1471a4c30c35244f8a30c32cc4aceb07734c8386196e1d63c8a11b63442dc5a933186528618524691454e55f2763128793316f48ccf0a505298644ca4a724ec919761d6294c39453121d6688678c12d451d130d33ec928a39861a233ca28711b6654878c12861a4490691d61485a21612e618a32762dc50cd33425245789c9b644cd490f2e5210a49162424bc44d3951c4dcd30c32ec5ccfb0ef5443152b0971233bce3057a1e4845b8691223ac958c34cc594ad9232a226e9990f1c611646d7309c9491a625c51b362869093644ccf1491ce20458d4726e5441e4db16e34d250c50d321e4595b166918a49c64ac8199e2dc22cc127644ca58af0cf15e928578d311a2944087b0ba28c911131ce7592f2a446c39c6793619e8989baea52c544eb24208497925186688d485d46da8ec493330256c3c99945c36c6986296e594979170a625ea383d0d32a25d89714a2766189ca5609130c578bb39c274d12e531)
(k 9 33 0x5389da9260cc893347c525230bf46c3a49b0a729448d2b09d92a3491325e33406d11f1c4a991304d93a5f8a7122a2949544b922e1e401c517454a2855d154fc3ec618b756d892e4628a18688f2314e71221ce2e8e31171a4999a907585f9729192f22645ce0a6e0e7624698912664bda109b33c29cc121e5d42ea9e234a297b2be2749b97928640c2fd3b19e1165b826c5d10639c1e9a112266873aa6182978d0a2604d24c9993b24656cc6953286578738e251c1a63885799e2465f88b8fb44c45ceb049344538c10c109646b120d322c5f93f25e3448b82ea66574a52a453c4ecd4a6e454af873b3a6449f8fb18243c46c87a5e26643c97986a48524578a52664ac4913a2569f9131221863899d21e305514c4099a3e2ec898972563054529e0a4a58fb292a891b22e4bc578692da334e88a93425e4294b922433c538a929643c4e8b929e28e5acd126648c669792364bcae91718a304990a28b92a21a5311864ec4c50f20e4dc51471af230e6448995f3664dc91a7e7142ea8b8a32be4fd2b23e1174c51508ba625e5531173443a4892966c5810538f260c5295322e44c3345395d0e222a2ecfb22e1d45086d624618bc95327e45d910cf71448db11120c33a5812962646892f4b414a749931522bcb78c30e94b47d874a6652cba91322a6448d95d3025e497917664524618a519a1a555)))))))
(br 160
(br 64
(br 92
(k 8 26 0x13e4f8ef1a612cb19472ae5185f15726c488b5051aae5586108b3142dcab8ab3ac9788f91e2648186290b26e26c8b9861a247c28d2539c30c739171a21566688f860a161dc47d15242216ac83589b314b70e74bc13d071d24286988f99a3445a92e04988547cc136c40c6981841d5331864295545430425c3d8d31d62d4450c22a51f075544169250a33a4739372fc3048f86087799a47c47cc3134308b51521824582691e2a24854d0c109f41ca39b60ea334459561311522ac8f0be2ae4d90a19a35a4844d0c2214548b54ec2ac670450c621428c712fa26c5a8c30c25349708f99a36d170a313e13c669ce22e2ac98a4a22e39c1ce38a4224a5f97d29a36c20e90a32c08428ab13e3bcc49171a24c55902693e11f09a909de41c6d94d3a4bb)
(k 9 39 0xba2a44cc8a89b1a2624678a31760e43a95113a2dc2fca59591154bcc34642a5690739561365194f1524c88d06192f3046907d1367484d9b61824544c94f17e24430d31146604ac869156184468752543043bd3b1564b44981910a1542c8692d255c739812b29083043a44d826a2e28d3309d4946197e13a3122a44d9171347399623e3bc7194f21633c7385d20c479812749f8ef25e4949692322e55ca398524208b09a5b92f10611c2a88f0c626c8b8ef65436897342634548fa15217eca85a05b9522e8db1ce48471026d79304718cf24a0882ed2d266684979252aa6c453d8d0a96546798b24225c9b83bcc158cc096d32239c6db5a0bf11e494969852aa30cd098d146749ad21425c3f89d2542748b8a91c61755909d2641828dafa1522fd150ca99e3bc8a8e71845e4911a207d3455105d16e988428ea6688d84a8ab1fc478cf17e19c698bb30239cac85da762742c8c331428c1365d90336a6345185189a1ec4ccab2b6604418c3116234499173a4349591520c141c9f06696e45c969210fe8581f49f11630c8b8a91261fd1f0a92442ec8f8a926230c4892e18232c990859822455111e39c0d62685dab268826cab1323085b8bf1d42a51511719a39c488db314eb0c10d240c548d11ce484b5))
(k 9 34 0x8f9b6ab8ef2464bca590327646c2a4bb304358e321633c3098113b2749985cce94842a4590af0922a890b2a0e26284ead215245c17e8f9d21829c860ab65444cd470fa17e6583e96e1d24848f8b342c4e4bb22a272628553ac53cb49332424dca38510826054913b1521c4b48cf13a2767498112e4dd63099ad24883bc8f89f2a2608eb0e95f4304b7302184488cf17e1644e98624236c628512ca45c6786197e2542089125e184a885913aa282a4488973ac4e91719e2dc979212a230cd1025a5ba1613a4f8359666882298a18426e51a3245423629e5196e8f82ccd10a31d61a4b70391fca28611743448fa5e25e3450705599a52c759961a23144bd1923c1d62725c98a2d48a9030c6554498cb36c30c669c6050ccd47cd112f30c6d85d25c3148c89111a1744b87f1c6172979de09d3343489127238c5a8c51de18413a688d6548184c31ce4a88c8e32bc2142bc1c89f2da624d49491520726d9830cd1dc658950a93ac598599468f857a5e29e51cb1a2a14636d071732ba51cb68911864fc53d2f21658ca289b11646c4b9c60688b93343945c60d9108a92d334978b723e4ec4b551172644ef0cd15e27e4990b28a3ac4fcb70cb45c25d6b0973444fa962761462ac2142e96e6689f9d62549798a608b18af27636c9f8cd33c07d13a28c4588f1062543699a1d61883343193a3895925a0224d96e19a47c77a761a42dcbe84b8e22d4ac94f1d657833465a8e4fc8d88b26e3ac838972fa5ac9195d216514610af1965586796636c2dc5a8256a8a164648d92f22e2bc6788f2f21847f11a5f4c30c309d2dcb93a4990a3a921de54877a964bcd08611333144a8db0a945c2c89d19e9882161a24599a48c4e91516a2b2618cb1664647192f2061728f9070e706196e8c9460d64b8818cd1263144b87f0c528c719de0e33349990312e28c758ba22a5786451922a1a49693927e58ccf2644a8bf26248475))
(br 70
(k 8 31 0xba104ae8c33325e4b48610e2244b895111242c8f8af1761243c9a10d2554508998b897923e33d391174bc4a834912112618490b210a50860aca0d2548c4ac214417633c61af2409810c21d44e444cc154430c9d01a49d2852114b2249c8850fe24c4b91720e6890b07238c9889516e36c508b30a22bc5d8490f21a4a50692ca31549075a8a204d89612a2524b69951861645489d24a184c08a5262d0827d7924420e9d8690a61865789712228430847a9e19e928489521865e453d3313a2046590b1fc41c9b09d18642c838b33ac2bc548b314a5acae89119620e7592605799e618ab1662969b95729e8988f875a668b9d2a6899)
(br 96
(k 0 0 0x0)
(br 164
(k 3 5 0xc88a119e314bc889)
(br 82
(br 172
(k 9 30 0x1d22721124089d9131026894d44ca292f186254248790d2654c6a422423a89097f29a4e84bce936c0726889d4c4cf1212e47d83a4b96842e57922e0d11d634d212962e4a299d2c24e45d8fb2062426d9171453a4bc94e19e2ae3ac3f8cd2461a6449a21f65d8958d12e48ba0e1d219e98aca2441a2176748c308257d3731228e97874a464ac204cf2621722044925a585190a112133c3a8c329e45cbc965126274489192bc4642ec9f1ce1ec3c8590ba2e4499650ae99e4fc5c9034c49c8691f6244a90afa564ec519632964bcb08d110a26e7588ca064fc684a882d11e124909892c29684853b1d62e47494212139c838c31de4dc978a929e2424bc778cf0f22449b8e92747d9795344b4908ef1d2898a2a2e85828ccf1de45c978b515116330c544a70428cb1d236d512e22ac39c9128653c9187928a2d5031d68c824885224344b90db14e256a59612264bc9d15e10f28a1e475a322d4578b91de4b868a721d2668a90a7284990a722e2cc464cf25636ca78cd1de2fc5b8a320e1a29d8a5a8a48c55d3f29a2844fd391762bce3)
(k 9 33 0x3a40e225c38a3e29cc33a4738bf1232ec2dd830c24c46d8a31311862651316f43d51296744429610310e23c8174d12a434498b0211f5a4a8aba2a233c498a725e2fd2d1315e42669894568438c75843c6b22e53c578d352c5d8214d13227443a8a30b21242897e2964489991f2e42647916117e1e45da8a1a2c48548bf2624a84ecd11125845487917646ccc95d1729785c95136c2c641c9b9831d618647d030c352c4b90f28aa89173525e4c89992d2574b092f1521e4c49d28c8172cea6622c668c330247c8592d112264678e91a46c55523e28b526187f1265e46985d3321a6c48cf12128c81868a9611362490a72322b288f90b684286618d122e44ca78b54bc544cb0f2226549610a909d2e531083a425d8af12a0b52244d88b20e48c979950211869085452b2464bd9d09d5842069592f2c2ae840af212f20e4dc95b4299838a720441884112118625c692ca0e41dc9b8d325641c5b8b912a2a43c9391022894f08145ce90cf13b20c409c6099a3e3b92325e2d40b52ec81986449171a253cb0868a722ca4a8bb90a1d2408790748af47d7908938c62c61262b8827cbb16e32c4b8cf1c63ec309b6a6830ca28e312e1e4990c33a447c30d192564b41ad4b14639c83aa236c3a4cd0a88ba144428590ea184bc8690720514655d13a45cb092d1c65f9a10e915e45c4990f20e39c71a9a2cc544b50ab1662fc689521a298922176594408690a69a6448610ea1765c8a71c614f534cf0699729892d1133446698d36a264a110f121022521684818eb0f2604e92ba4dc3a52b24653c8d9171f618499a9a2642e4a715120439c910a8a9a2425c8a71325084895238c668a892126617454899232334539713457d))
(k 8 31 0x8c8688b928ca189ba2e4ac9f9252464550b0fe55c3450f20e24c42d2d0a33144b5152863bc5a93f0b94e4315235447186287d33c21487824a538fb30c778e30ea519150d225c5d05aa7226ca10d15141c66889c972174a29a14bc09220e48a326d88792f2062063acd11b633c858a11366581a2b89d63c8488489d64fc878cf24a2856112a0a333c9589111655c7594b12e38c8b8c511e4bc5a9151de898628ef13a33c718cb334464af0912a433c24c658812c2664b722612522add85092f63c778c32f224caf0af2cc1de8597229c554a92322d4c88a8845274e9)))))))))))
(br 136
(br 113
(br 147
(br 87
(k 9 31 0x998a7aaa0c32c4558cf14a348bd0cf2aaa482555513aa083192226247ca185896e1fc5990f10e30c288a508b2441a4cb17a478aa8a10e465c568971226d8214db15a32c528bd0a1334438c312e5d82949c8d23e850858a72538998db13a5042951d4642c4c18cd14a2461f4a112e3881369688f2c6544b138666c4b97d246634a589128e464469350fa8985ecb10ba0448f843a322cc5b8cf1b6334468b78922f45d95510a1f4388ad49418c5084c4c344c3144f043174a482115636c468ad16e18a5e8919762923084e8bd1c45f4cd0cb14a2f46691e554590a12861fc5b8508d21c4678b310a1f45684754148c4cc61872274aa85597a44c2c8cb4842a66188b14e26d291065548785508a25c108332f2234779290ce47c9898626c5d92305d9863145089b1a4a784a9552525882c4631d430d390590d21b64d8bb12e234b7077a5241cab0db2f408b174c31b62f5190912a6122254c311a485133042c423ccd24606d3349c933246c28c12ae43c52d3508755419ace9430cc334ab0cd4a45951912b1fc32cc292a2aa6d8368669862cc5b8950d2568588cd26c4e4122ac9827782592b18636c5588f19c334cf0db2f452c5948729426aa5947272272aba2614a0c66693316248c558879332462ac9517a26d1d2641864c89d0a1896588b7256614c88ad04ea424c43a8ad1221742658532c5988a9852542c42c4c319c484659362864848783d23229ea58332f40ba61b061865583e95912a6284a94a13230cc59572a62c4628c117a14f54483a96186418618592ac1f49b23e0ce26d3144c2c42948747412a4b85b28223c598bd1362b448d330bd49411e4a88998a558a72ecd9)
(br 119
(k 9 25 0x12210e0fe3247d1224e42d8cd88d22c1acd90c929e508899325583387f12e4a83d93a0da43c9085f1b20d66885b0ce1a48991f17b244a196221e8e83e8aba266282c49b226478608912b40fe5ecc929443cbd04592e4a8a727616c4b99226e4d88f0f608b53cb10fe0ba52c2d8951165585d4c914f52c3106490e9088d89b06c2ad910331564dd390991222c45589d3141fcbd0bd4741168794a5985e8d111a524538791b225c06651c15d5326c2585530e2acc908117c9b84dab264428e8994a4741369b8bd9170da4948992e58889a9e5d8438608ae922458a12264848e8d115a4ec6c843a3629452d0f14f26c2547f0b32f5230910564692761ec9b85b244b309e1fc4282e92e12a4d858a4229e8984d9a225a5744b8d1294254a70489252c43f95a1665e8648bd13a25d1933c34426c5b28621c8987b30e26445851d752b227290881113264ab1492422e68991f26250cc10a898218a6489914a2cca18ad13a21d37055af64885e83319c16c564ab0f65ccaa91f1665bca185711e21ca98a70665884e8ab1731dc4788714e19c8305d0955eca185735629c43a1e2ae33c4a92d0ce2c43b8a728261ca188728e2729ba5610e29d3b0c38952c48a9510fa484174ab00a14a428bd15a21e598ba95921c538338850c41163b8872445ec9d52cc3)
(br 103
(k 9 28 0xa46910e2166187d0d66ac8994325636c5cca127609e5699b0ad25c9185cc9720c2b4cb2662f427414c972dc22c4890b1964783394e09230c478a706591615a4b9220c6a08670a614a2447d0630f2308588ad20411e58a420ea10aa4852992688628689629c8294b316e344a10c31362dd3308514a4c9132542746187103590b19c22c8705b15c2796608f52c9090611652863cbd9622643684aa161f45092e0c613a598720569d8db1a532c2cca705714e3346484f0a725c428cb15425ca482a9b656822cb11321ac6d8ad10a1ec8992114e5e8bd98514225453c2848b252589133145ecb761c30c6d8b11a25744a94d28e50455d4f25a2ae6349d95d5cc898478ce2aec88a4a962ae198aea46296cf891a524e51b0a70ce14a5985b0d613c4384a98a0f25e8c910f36c1e46d96e44d190b312a26c3d8871b64a41f4928971322144e99232c36cb70b7344244810b72f4295131491325684ea420fa1d4408a51162644b8908cb3445688f2261165e8c52847f)
(br 137
(k 5 16 0x55cbda9ea7a6e67cbf92517a29e9a8fe13ca587711e838c32622c6a391f)
(br 135
(k 8 25 0x2b242c9094b0fa0f24d92a4784f09552cb10b11ac8591f08f106908a594e11e5698608b3047704d99d0a62543e91f25ccd06d14e4845657b2163f851c9b09b3258b091314508d28a71825e862d1728ea786197b1221fc951921f4628c117a0d64c861b1e3445d07606c1748b1a712c2458b1491ec25c9b14a2325394f2cc4d42c52536c2340fe5389730c568989b6186338770c92f46299619230c4e8a51624b4a38a13165943246187b1366449a92129c4d57b11736c6290e0992cd230cb0a732421cdb29a494ae943266344528bd18a23d07)
(br 131
(k 8 30 0x1530ad22c4a89b24658c2d89914e4cca18bd0669763f89b1222844c8d905e0465390e09cd394318a2f421cb153c29c29c8b0fc54c8f08b18c08329c9197b22d77043916c780bea79162accb08f14ed185285890e3144789e2ee17c338ee29e20c1e4a508584f2463f90e68c5889b29663c4796e0a5286244ab9375bc5d87710e5fc4592e12e21c529831321765889123261c47a3e0ab22c4c88313655c53c2ad532864746699f1223f8670ee2c41fc4b94e296bf8a7a4a47cdb)
(k 9 35 0x18c8f122176564608950ee67cb79312328b8830bb21c9593717f1332a61dc196c79792aa50c989ab5cc32ca990e62c858b306317a294568c31669585d91e29e8b8609212164194e16c53c53cb30fa45cc58a118a23ca09310d65582e9313347f0b346c09b87b1fc1f90b09e5389b29e1dc348f221c2f88d16632429cab0d6338a19312160c9244c1a9e2745d962097156464a728219c2d93125a4dcdb23e1863522c654ca8a420ec3ba3e464559310c356425d1d01b13c52847a9e0aa986a192ea0986324509572c29098f29e2aca889090e1dc4ad1925229c5cca79933064a45d91d2c650c564b315954d37175192a68358c34cc5fc8f07717923a624d486929abaa3e26e9a8428439562ed390a88c94aca18bb2e62ad952620d94ac8f98329e344558bb0d921ca51fc2c44e47f31a8d83f86c83f90e32d5905b2cc1f8ab0cb2744688309529c4e51f30630c5887712e4c4670b98ac9562ec4b8cb21c565951591ac26eaca3214a364648c11411ac3c8bb25a4d4a393b2662c57f2864842c45d8a524232d1f262242478be04f254608ab2fe3369083692e4649b05047f1824392926e63c30441a3e1421f84f1362f4988b136cb7032cb72924a46d8ab53c1f87723a2946c98d2fe0fa236bf92e11e9992119aa583f93728636c908772f6465231210aa8b32862852112a23a6d8b10952942f58d14f2441fccb03752c0fc528d1156634908db1761dc658be23c4b94e5ec4c85b23e48c8b)))))))
(br 135
(br 102
(k 8 25 0x534791622ccc295d15e54c9b132524c89890b34944cd153064844cd4b137262524c891b30652c5fa9e2da2bd0717b20e2bc519374b427c3f86d95e22e6084c946292498579861326783494a15eb886896614264827ccb1662bd2505289d4c4bf4d44b4a994b31261ca69074741a4588491462bc509291323042bd0722e628618b124a2cc9bab222a0d2a6827d3754cae9630cb51c90868a5a4a4a785742c45c1864892e53c248930bf2941f85249f34453ca1097186588598b20be4c8599921622fd4704b9862b45f8b323c2cc4b99e24a57826c528c130c598c599647cb694f15e4749192d62425c13c9b41d43)
(br 142
(k 8 29 0x29e2bc4a8bf2b2186254ac9535fc1865647912a244a716253441d2d12563c25c29d154c441c9893626a30d2114d262ad8214a716f1843589517e36c4b54d242c38ada3620e8f82fd352a25849089b29a4b48d9591dc5449096f1b6495231152de52d330565332fe2fca49152c6264b296b52c8589b2363bc9196f14b5449094f2a641d77034535304678c32b2484a695b30e2c48d92321c5acc130e5b4c28ef25a4ccb7ab25a44c416d4b3644a84b94a284244a314b2c429c4f15909152ccf29a0993054f052c7927c3f89b1465e84f8598d22641b98a29e2caa591b26a304bf0c112233c428bd11b30c5996918a2965fa92142364588c148414a314b317a292588c22324cc588970c2494db09f11653c4d8db32d37)
(k 9 31 0x13521d4b13331416cbf32632ca384590a23d8b1323bcc19a125a2445294d15e3145888714726aa49192522528f8a1aca2960a22da6e32e61cbb97b10e544ab9651ac6b27c94891062484608b131a5f4528538ae14eb2a6e2968a94d08f14ea38a395e36e62d2d14b20d5914b2428d8ac8a193728e5385392e45c6291f32c46442d212542442c5432fc4d426457ab20574dca6a425248d91f5b416c3d88c9962c43888d26a3148f91b4ccc309aa965184b84853712e2f4358a15645644f0972c42c45eaba1848a8ac89915a3148aa5212d12ea1b2246c918428af2a231450a660f22c4a51464d8439b61422f4649552ca2744b8cb05294e27c1ec6490a20427c9d2fc2f42f49f3640c2488d9196524458a11ac2925f95a0f2325350710913bc3f8ad26a5184f8692bc15e1fcb69265345195526a3bc28cbd3042348a8af26a6d8a492509222a649170fa4a46c98a3441ac458d1048aba0be4ba8646c6d856cef52c2bc7118a2863bcc12c436c1ed5d01755925c6795b33e6045e8678c1644629622ba344658bd1840364b8db6245748d0db27c1a46090a1b68a93615e52455c2ae4b9170ae2fd5915e17e65a862f6a696b14729a9993523e15a26d372360d627c418bd09726e5f85715e2b4174b1182a5831e3ca9631e5f9172da0ba7796515e1fc31e4544b9962c5590f62862c49b94726ca730d31)))
(br 141
(k 8 25 0xaba6a9b89baca264b192313b5bcbf8a5a9e0fe2fd1d0b15b42cca70a312e474538ee186a383f8c6166478db0c144c594464c524623cc48992444582fcc31225bc438db18a4851714f23e6450b0539374c49b05f92e66852d1318617e30d1f23a2aeb986299753c318a79161472951909726c47d0b0bf1fc53d2303d0c55bc6198f25642c334989390944e47d14914442d712420b14e52d17e1465b8858f22164b8c90c32ca8c81864baca284458d12429a890a469b99e03388b14ea7a62264b78950832826f45d94d4744b82ed4f2c4474871bd6ec12d8315715753d1324216f44c4c54f64453c5f9212964ed230a52268f834489aea2c45f94b0be47d390a31492c4b99211162645288712e20cbf99114e146ab9192ba2c22c54f2264d85f98d1b229a9491545cef)
(br 153
(k 9 32 0x13a8b95913a4dca88c50c2488ad182644bf8d12c6484b78159322844f89599e12227c8f8cf47430416d1714a284568c513a0ec6792325430448a9e13e4849b05392253cdb20e28233c4686593e1dc33d07137344345350ab186648688ae13e5085f98a1566099a16e1a217ca884fa4a9b90709f33433c6693223a3b827ccd47c33c910ab13e47827c3f88d16e32452a6e5f88e8cf29ca314b19ea385b84291f244244cf3221a41e4c311f17c4e49509152c5889b28e45c838ce26e56408ccd0ce28c5884f94a17c8e84a8ac9865b88e8b60cd324bf09623a3354f28e0f22c5070c320e47850c8bab2504bf8a335e30c669492321fc364a720e6444794726c0793343889517e3449f18a22e5b8a7a3a12c8c8668be9185f8cd36cbb0770bf28cbf9571512325643393518a2dd0728e30d3b0918832322c451a0e524a184785547c90813e3195341d4b2c619e27c3e99a33e28d1d1430a312336d1f4c42dcad0a7a0e3352513b19a4c8919771572c6524908cd13e12c198a347c4c43190663c41ccf1323b89081fb3e2dcab0668ee2ac48c9b28223ca192b16e4c54704fa3e61816d1f15c14a418db29c1dc2b8c32fcaf)
(br 138
(k 8 22 0x992b2959211b64ec55d411565795d14e1465047787910229ccf16311f2bd1d028cef0f23654f52c6488f97e2ae5048f84ba3a27629d630fe564b788ea8612e36cbb2425744ed251922ad0701b9464b498836caf13e52c558fa18452ccb0fe324a183c97e25621ccf09933447c958ef2624b84750729c91090a76334b98ab17e324989592f652c6798626c50c334988d92ec2eca10ab24450d2b1755543352d0a14e43bc9492525a27c9c94f26c4c88f8ce5bd1706d8bb47ca58a09492864848f9de1dcae97b22e918474a305f3350b)
(br 144
(k 8 23 0xcf15a11333c5587d28e4b91f0fe2cc5e84b9862268b83f94e20e4788997e22e5b83249189f44c5889319e29c598b717e36413525a2b4aaa26a58951662fc5b8a73043f91d3bc24a67a761864d822ccf142364608ef10725a4a49594b16623c648cf344a093b13e2fc5b8345071de8e8a728c30c25c5443f9864d4838db1362744e4bd11f1c513060a3e5043899a2dc304668852762cc504bd47447ccb14204e986778b7a763348e9254ac44c8e97e142678ab96f29caf09292e5044d51f24a26d692a26692909f44c58d4725a4e451c44d173bc1824b92d1425784b91341c27c6689aa2e13e77939136342bb9254dc4d4a094d11351c579532a2524ab0838899568b9371b652441caf5645bca70839de8e8136b7a2e5e422d1d282544a4a4609f48cb896931e5fc479352c25549295328e45c8f95711f2aa2ac30d3724ab189195e5b88b88ba265f89b87b2824d4b691d25a48cab8a74ecbb)
(br 75
(k 0 0 0x0)
(br 156
(k 9 27 0x44c13e9b91d22c2d8db2a656c9d94b15d26a9594651c918ab0648c10d9192284cb9470ee504c528c31867a3248c58d1f0fe8389ba8623e26e47d1d25623eab96e0cd41c8f0a1a3a2dc3f94e2264d85891d13e898ab17a55c3d97716e4dc98816d1326ca3166504539432561a49193b3bc1f4608710c12845889591650c41d47060a3e41ca38b62aa4c89d8992b215744c7791d262564ad943292b5a4613216c51d4133c1568991f2524641987719e50c9d9312825ad6303e8b71625ac1f51d13250cc195b2e25254f09f4a42654726248ca085bcbba9e95a9613123aa594729caf0ab92d26a4648e93113e51cbb8b714a524a193b2bc6c9630b147cc309315523e588c92fc8b88988e9130ee226335570b313e43a462760f88f07f56ca9883a8e53c284294c916e30c688d9162558a70ab23e5784ed7329eb181f42c4c32ac8e91f2864ec4d8a720e7783bd1323e518564af22e3bc58843a3e36c30c5588711e2944d9731b6898aca462d845ccd16216e8e98322636c3145b9172324386d94e14e619492a63bd3706699210e5893523a28c4f8a72fcbb)
(k 8 28 0x9b9461a24d42323649f1b6226a7a96838838ee50455d2b01f4bd44c648c13bc146a590b23c19ea594e54c41d4308f19ea385185199e9886789f1de9181e49114e5f8bd9071de55c929472ba5b9170ab14f51ca980b643a0e54c3ba6e2265186697e464a0889a6214a4c4ef10736458c8c9512821dd1d286226474989430da27d230a329c5649196e5d81a2494a34dd4b10e63c3b8ad2d22843d88305193eab86d1222263386112629c4dd6314f16cbf94141c5f8cb25648c44cef4ec42c5995b26254ca192b0624744c4cf19a2c4479632d23649d86c8ef45c5b8a717e61831eac93b28e0d25096553c9a9690d950c304b726254c51d2b107504504ac96212214677a4a20e8c85894e226618a79430b25a453d13186678a794b28230c438a728e2ad6307128648cbf1134a4af)))))))))
(br 141
(br 167
(br 119
(k 8 28 0x52c4894d26e0866786717a2844e9150cf28c33cad22e3445a8c11313143b8a996e16e5586c43733645caa95b2c429c938b726e5d83e95b2a62a69498918a4b4b594126e5f8504cf1552c56f0e91b145487216129574cf93730a5f4b68a5a5a53462a761424e45f8bd3320872c43a9b51564c83e9a21d24b4d915b2442fca534a1662725f88311a204509271362144c8e917a2dc148772c22ac504915d421c558c51311561dc6294928c5f4e90912fc1f4bb4542de3a53742d1d0872524b44893b23a56c5f83faae1dd13)
(k 9 28 0xeb14a5b4628872564ec4a8ab2cc5e8ba9465948e90f21624e9b86291d36ca389b22e5384ad2709d4c44c4d91273045e8cb90b28c6153b14b23a878439b621e7583ea3e5b86889121e52c9d8eb46414e6289491f36ce90871d651c2a87d14a3a45989126642ca49190ba8989d65b8d92664a93b146296878999b61b68f99215b26617c4193923e5049589d0860c634443d29192126c4946312758afa2a2528596e5b455c98a4e524818e93340cd4dc519892521fcc896916a29cb723e07c91866a2e364a496d14a4645989391d10e4dce92ec8995f2768f887aa61a43887730a554589412661d65b89da8e1d25d88727e16e668aa88d19ab689f9362528988c9492aa3353711926e9689f8a7262624a48932ca43d1d0a72da47475a2a03a55f5a43487d2726dc9f84f19a6253120655c5a90f2da4a517029d754c49192d256694999532be1763048e99a19a325171314e43352912b51c51d3b1172828a8598b710e5d51f12d44c21e98a321392524d9372d243c2a9b32f21a4b791f10e22ecb9472765b555314bf0a310e23a18ca3848a4e4590b0a60ae4d93f03b0a6a4e2448b27614a5199103b9668e8af83e8e94c49b0cc52c5392618a42c4c9470a32dc5c47726614c568b106356ccd14b2825248f85323a4fc85b0e0ee29cdb02c47490b49d5f0e947421636527162d39970ee23abb95716e1470cca32de1d2cd83eb0e24c244db10e3f8588cf9d228c9f91d1b65dc26cb733624ec39570ee21cbb08714b0cd130b291642c298cd16614942c938db08b18d1d0cd24e4c43e8a726c2c46d885ade6ec5a9270862cd4d12723a2ccc093929a3f88c8b344c3a485a7e16223a7491325a26cbb4dc4c457ca586642d031410b73345357513723ac294b22a46496859aba296644b10e94fc818478b336d2306498a2ec0aeab93629c899470c92dc9d8cd16540c0d226d313122dc438d12da44d192fccf))
(br 90
(k 9 24 0x11f2c27788c97e28e618b12724849f8a98baaaa8f9410bb5246d85291f122184c297d28243c969d214aaea762aac5859ab60832954d08f59445c879364ac23c16e35a561623d8ab1760ab464c509142c9c88c94a26e6c8e906c90e778778d4a562ed551060e942cb30cf4a424419c872de1226d8510db15436c7d087554255a5252364315390bd3a49aa3e15a3a49585896e2ccc30d906742caa95d25a4644b8b70d94aca392916645c9b49c29a7383e97e1542fc2a98636c4b4b29350a1154a699e19e26c5f8339869c8738c330623c7487b17a25c5f91f25252851ccf27e39c7788f1625347481912e47c9102f9ce23c8f8bd1b64585f86d8bd4d46793929a19eb287b10e30cbb44c4ac46469a3e23ebb9390db25614a9c89b29c738244608bd29c618b349c49cb70e744c8b9d60cf1de19e53a9218ace83c899584618970ef1b61957907d12b364d10d9137484589360d93bcb092719e30c6d88712e594539761de418b795726e36c4ba262c23449389b1b652cc68972924acb30a098a28c598a492225c344bb102304bf0ef12e52d0f04ba6e5d4a5a1613620cbf90f4cd1d)
(br 145
(k 7 26 0x1471655d4b133d1d2665dc5f8db24219e4845f9572b6b68a0ac63244e4b699a29ace8e90d30cf23a669792be3bd4928e9b88e8e945449d290b745c9695d1371b2aa8688689de2dcb284795b45c4dc8ba822824b49c90f2965f85b8ef49c58cada522da12277aba1572925dcd18cf4dc2fc9ba2e99a6214d17e9b9290ee5548a9312669d8ba9312ba8c8eb)
(br 156
(k 9 28 0x19f554a98d133e8f8a699a30ca09532962ac5349f898a2e48495a6e61422e989365b88714b5bc9a8538cd0ca9d89ba322764dd470c327651d6d05d53725651c7f49c0bb13f1fc62a6e5ba3a0afa3e4ac9d99f30aaa86511e4cca99971362dca698f1564fc8c847cb11564a4c191719a939473ac4dc36d272e62aca589b23aa49130b10c322e3f8a322622e6085d8c21923e9290c351ca08898c33444386899a2629982496d1825245d8cd2264653b07f19a2c45ba4226629c5b9132924543049998a8e8a392b1665045588f1364c499919226454eb2fc0bf3351f0ce5bcb685f9a630c8988715f51c4c49b2921b28c88f94e146534d694125636ca58d12262cab48b4a5a1366c9871760fe5b889a321626993f2429b856d412be1623156d10e454b293b18627e9896329252c314698932de524af8a361c5f84d94e1b699a3a12b57ca39491a69399e23a3343348e99e256538b717e54c5053f2aa19a8b9890ad9a24fc8b88507f2fc6084d8fa1b42853315f1862fc5b94614626ccd4c4256af853a6645ceb0a315f58d4705394a1f49085b9462fc234eb0bb21c2dc9587f30c9f86198a8f8344a5142314aa94b17e15c3294927e2ac8ea6a26217e75a320fe23e6c92b2329385b4c3296554a99352561625f89a95624e948b1a322d20fa3f98a19e50a267386c8284a493619eba95314e0fa98a3a17c33c872ba44c26e4398a113365270874ec8b8b788b2ba45cbb93f2769485385d8fa8f84c49b256265150a352cef)
(br 46
(br 211
(k 8 23 0x2fabe1ce17cab17a2ec4fc871462fe6190b1d236c4acd315f46445d6f0a71d63144c55526a3351f11f43c47c47cd31d62ec4193f4ec2328f8bb1b24a49595b19a4549f89b2c6504b308f9622aa9b84f12b2ac8c887296256758e91a636c59a4e27e8e933524b796b13152c4fd1516643c26ca4a4e23a4d48aae2296bb8989375a449caba3e2628c8b2a524845c49a9691264a48a9272cab18bc89b2fe56d2d10f232a399e14b39c51d352765549fa261714dc30c214c511f29d3125616224461a9227610e5398215a2944ece94d44c4cd131344315170989a62929aa5218a4544d90f10e334c9048a6a2ca96a3213f1fca39290972c421ca72fe2fe8c9d612d3449aa265f8ad9270e94d4aa92925647c5391914111526c8ea621669d85285d9365f852a422f229d2d13544c33c9489a94a504858d923e688b792945cef)
(br 200
(k 8 17 0x23289873867a4e47c598d20d275861a662aa6882c4691825f87586943c18234a2e29c26c899de1823443451325a3a4878b29b21828a889b021865e88f9651b24a48a9d63e847d571d619e8984ca1e23e998a4a823448b8bf3343bc939532964fc9094d2ee18aa0874ac23649693321e8e91e29c668c326a14e47d270c35a44cc8a9360a7305170b11366783e8b30e22042c8348de962bc8c32fc29c5f8cf11e2f449c9b0fa28c878cd34c2fc668c54a44d51911715652c12b1c4568c517a4da7e2cc29d3523e464939d21ce535130b128217c458c51b244c45cc13bd31)
(br 178
(k 9 25 0xc68c68971862eccf13743c758948e91b621c3e8fe094a62c6848abe254bf0eb47c9a84da162562c29899d2163144c47128c1264d91d2561f46d84c4699365f8eb4fc18a588bf44c3a4d32565894b1b643c12a528c92fc2fceb19a1763d96109b26434c8310e3642fcc10e71dc8c84c8bf1b251854d3123e1822c45fa92292ba9771493ac9588f90f4d429275a8e36c34c859192be5854b064aea4ac6da4e538618629ce2fd131245684fc4c55f0c9314a594712b49ccf13109b4dca5a1e1868c8830cf0c329c3390f0a620c43a3e4dd3123240ca495325634cb9947132504a58872de4fc878be14e8b87488f9ce758488bb12614a4291918a2b4608a311919f26d0f0c51a6668870c11627597e2be19a5d90f58c2fc2eccf44c3b04d8b11b22444c898abe9b8629314ac858d323225c4ac6c86194e9394713745c56c36d7358c17e989d21ce75861a265580a69398643c5588c98a19a6d86792734c524bb1ab50414c58d1924e538938cd2b643894899a7ebb866b0a0a74c5610cd45c29ceb0a99d630c314cd22e51c4397e27e2fc33d772523a43151721e34c9393611930c9388b44c8f)
(k 8 22 0x4c8a5149334305ad186252748604c331458468a4e232334759275d41227493b1de4c4759b2256ba8bf22e43cc30c352c34d5b14926c49cbb0e951c47c859d61d6948af89898647c4a4eb2f2c185f8eb3044d4939b62955512b1ce33c778752f2334948d915534d2113513539c98877a5223c5fa261315a49d8c11a25d433cd92a61d25f8e724217ea08a09de2d2b7830ac218a4c8a595b1ce3bc90a92292938132b098a1a46c9331365050b4742329b95313645c5992712634c55c679de23c9585dab62e2a5861a8e1a63bd4109b28e5887496955422693a5213552c779210eb60d0b4b455445d710c35245251d2ee58c9d8baa8e2aa93848ac21825984d9493bc32477a821de6c8ba8cd0db244c18ba9b22e274a3e1de1868f8db1d63348b89b26515))))
(br 157
(k 0 0 0x0)
(br 178
(br 13
(k 9 37 0x4c4206ad8e712e1ac498bb23a9f8cf1d229c30c772d636c998aaaa69894b2de57cdd9a32e63045558b2da1228c97e51c27eaa9332a657c6c94d2e63ac3a54145c9386786794e4cc29c558b71867385bade1312c4bf14218d5d5470cd45c31249d3f1a633cb7893b3a3145089115762c5d55f033a628b893b765b4a38fe0a749c558b722e474db07f0bf0ee9f9172be29ceb07f2ae65c5088b12e51ce94ac18230c30c4999e29c49cdb252334749174ac87aee1492fc9f8cd29a17cbb94b28e49c8f11958c21e0e930c568b14c58114e25c0ee42a3a0ee4fc8b97e11d14edd8b722e6b4b197623ab785f8c314663c9fa060c31dd4b0b1296365270c30a749c74a562624744693336c19e14a30cbf1169891d1425bc818db15611e4b92b29649c6915f11e33c1867497e2b4d488796e186698baa5617e6489fa4e1d249d0b22e66a6e0771574accd14e3763e8a330a17333461ac619e5683a52b11e24898a321ce29c5b93f0a70ae3bb060b10a53a4c32fc17e2be588c54c4858d32a614c8c92b5d458c2fc0ed3f16223cb695f0c314c8c88b31e324a685f2a658d31256262698b1ba2664569220a72ee3045685f2444c9b61732c45b8bc8a726eab91915a9389387715728e5390b02497e9585fa7e14e4589318f25ceb47c28c33c5183b3465548f94b2a62324793f30c4642c4c92fc758db1472ed13)
(br 24
(k 9 23 0x7392a53467aea19e5196d17547426c67b22256ae89ba1e1328f833d7529454c8e95528e2ac958c93a41a693a9614e2ac5d8ad1822dc879b607d4fc5384daa623aa494b2aa2629594709147c324349822c4bf0748fa33c5897d09b2645ba8209d18a4a44b9412fcb18b726e2ec6c94b1322c51704ea662ac518a50ab30458858ccf26411e67a4e16321e18c4196123a4c96e2c29484cd3713716e4c93629239c94a560d33a517099324cd0c514e3a4998994641f44c9190ab26a464569d21828b8588a525653874922182a6866a163642dcc93ac33cae8ad1762fd130ab97e24e4c4d30cf29cb685f91312b51c9a858a7e5bce712b14e5e46996128e49cb70e91692fd1714728c858668629322c4518c90c64ac8b96908f2daa58679313a45851309999219a748b12fc192bc93122e3645882c8fa4ac42ce91492fcb08c16a5371470e919eab9630cf49c6c8318e912abf8c14642629f9170c654d0f0971822443d83696217ea485894a19a7490b09733c5d89b94e0f25a49d09f93a568b4a5227e87898aa624e4ac5d87b1821dd1947cc3)
(k 9 31 0xa988a8c92524cc474334c31466296d0912666986496e464bf13f33d311365bcbb94d296262a494724e1a54fc4fcbf12945c2ad5f12729c19d4b13f34c2fcdb15f0eb4fc528db23a27ea58cd2dc34c5f8cd51c6948c94732e5dc51d352da49dad0cd27e24e51c7f17eb78758a0a62748a31551424c4748bf1412745192e13630c524cd12752c39cbf14b4745388ca8e36c748a333d2b0b72b65248ca1e0bf1863a44890f1b22842f94d4c4bb89b28e49c8f136738ad1821dc588a31a63a4a586312e19a5f96f0c30ee678a0aee14933da30cf4ac14e939b626a2daa09495f449c9894210e26c619852dc4c436d71256998ba93319217eb48619d22ea4c9494fc6946694943c29c668b76040eeab8bb27e584a496b0a30fe584c312e27e4d8ab0cd2fc4b5330c31b2a6a3a1862d24786297e4ac5388733226c4ca2e9b826a668cf18a15a6186693621e8e86ca4e1fc39d034dc136ab9912a65ccae94d252c289b8db55443c3a47f4656305113f1ce2ec3e9750772dc94b2e3a4278b7aa615a6d82b53116e9589f9415cc51c9594e282c283a4574a317661a320b72e6bc8b115a4acc6860a924a436cc90db465270324c30c32c45b8cd122988c133e5f8569331b655c2b45fa8e5342fd4127e14e9390b23275a3e0cd30c588c50c532430ce90a3364be89a93236c30cbb05f9861866791f1b62ed370cf28513)))
(k 7 22 0x62a92534ad9364545b53116e5a4948455495e4525551315742645f141464176a99ad17e474574e7162535130e717726d3311d43c2cd1f0cf1ce17e749290cf34c39ca311d43c504b70468fa9899a1d224266a2e2925388a93516f49cb096d29229cb1861ca717e1a668873a9a2625ba3e26244d191574b44c4454e945c2fc73a3a43cc30a0a322aa95899a62232858d922a0d35049a85f8a339c9388594e5351f095a9a1c5170bf44ceb))))))))
(br 85
(br 119
(br 147
(k 8 21 0x1fc55d132f24dc62d4f24a162c683e96a584a588ea92192908a523216a16aac8c92da4c49c8a592d55c2d5610bb4642c49d13148ca7a8e2ba162c58bb14abd8408751a2324186479761f425ca70da176968d311314f2c43e961314574538971a64c889a6a2e64dd214a4264479371922b2599610fa4c4508592322f44392209912b30c4eab22bca585898a166508c596d20e494b09594845e8909a61625da2a2722d44c92126e2cc4b8912548d13a2945a87f12226c218ad1173044c8609624843046b0c52f4264ac96610e538698b13442bc9692a0995646894718a818529132ecd9)
(br 137
(k 8 23 0x9c8d908b5a51d17d564c59612da2a221d251075748c84fcaf48c2bd631190c3495470af39c58454cae9612da1ec4f88b544739192b6a58a3a622568b84c8b12b226aa3a5223a3649f94719227494961296ab84589898651c51c8724a45cc6969083a7251cb5123274528975340baa387b13a2c430d8b1ce2b6be86ca96644b686ca3a4ac6f52913e29a918a38bb55d210619614fc9594f11e27c739192525750b0458b498a10a9492513205e24cb52bc688c31662fc35853d172ec1ac4994615b2bd0708720e9f8ab8ee0a339c838bb42d2d)
(k 9 46 0x2854b2fa4d45e9712ea6943fa9e24c5d95f31e2b6ab8c92d64944d8b113a16a9f88f2f222ea68a7a8e074a2e2fc5d96953d5313f54408745cb59353149f89b30a5d4c088f17e264649791629c95e2526994932a25c51822aa7a7e81896a164842a2364af1352f654453d494545a829e8a9822c46c86b1a229d3908aafaae8a78649d24886193f0d640c8588b14e34d250c315916a29c518811822647398a968588d9074a7e4e442d150d34a4c985b25a3655926c30462942316908974ac146958234608e74acc514e25c698a3a0641c5bcb111e34441cbb14f26c53c9f1b2256859215b43648388f1664e485a3226a4a4438911462d4a58a7242364958a3a1652822aa78d92721fcac9731628b86b1a62c29095712228c51d490e94645289b20625c5bd3f58c3223a44a8c92da4d4a685da5a8b8a72ba0e962cd311625c62ca307d52c31561045cb129621448a2a28c6889d36451d030a3a069f86442dce92ba8b94912e4e49f953296ad89694a60c3657908aad294a622a218a9690b0858c54b4a695b2a26ac6f45909e25d590c35b41652112d4e44e5291312164d8489b253d3709f98a0c28a8811d2264648a79162443f8b12ba4e4909031a22fc598c59a62948393748c31441c4d92b29ead8912c657c2b87711640c9b843aa22845e90b0a315e27d5714a09b34cd916616a4b8e705095e364264a312e5b86ca420d22c4bf0b10d928cd11370d156ca88a5232364bb10329d1d)))
(br 115
(br 155
(k 9 31 0x478aca7e53c988c30ee619363f8d11962dc5a83f98210a4a83702d8fe2789a93f52c52c5f0988feaf84f94b22627e3f8560ee27cc9a9e06b3046588608655c3e9532264ac1585b2d630ccd0588fe4782b51316227c478c30765acb78b2ae64d413d2b16610c8b49c334acab623253449d511275d45652505b30cb498113f52c1fd352de4e8479511425245bd4b48449c16224e669135949a9212a23f95b58c42ca710b51c10714e32d592de12c23d2726247412c1d9312b6af8af93e3f8ad91d58c0d6668c327e2d858a4253c4a85947f294a5a660c111614c439250c253c5682f3345a89d12a2c429e494cd1622f9191b22426184f0ad2949483651d29cbb09f0c22544e86690e2324889b1333448994b2fc23c8c96f1593644e95709d2fc4cd4b20e23a9092d26a2dc1ad0b28c1fc988d1182464a795f21621c254364d11864cd270b32942c4bb0c352c9a8a30912a25f85883e91a2b203b8fe55c4f3764c98a18a2a85889998a27c690ad0d6858469362fc2649d33503)
(br 197
(k 8 25 0xb129a364a891526a13ca592114e11d13a5f8af4cc4387f16a8aa828192729a29a58931232364358a704ea4ea39290d115e474a590324e9986295f13c57c6189b09e0fa57a429584c4bf14e49c9093e1914acbc92924252c5191d2622bc998d91862ecb789f4942fc4e92510ead824449c99a9a2646c887232a78a314e5cc3f92123c22ea795f2de54ca898326a524a393313a28c4387f2b2484a58bb58c23c75959242464d58bf2b627c498a794e5981dd2704f53c4accd16e27c6296f11e29c999631d62ecada1622e28e15e62a5a2443ad0b2824849585a53313e3ac7f133132468759360cd264a526a1333ad1923a83813c2652513a939172b6464cb06c98a18a23c8d2625644a4b108d28c4ac7f12542c4d4a594724a5352716524a27c990c546513)
(k 9 28 0x13f1254cc455351355b45b5210c54b4334a5a5619acf841d4f4e426496b022565289294f1074857912536418a9598614f2561b275a6641c85a322cc28e9589290b2664e4bca9e464358bb49cb18bc862aca544af93521629e9689a93a2be3152b2b6898af314ae9152da1f42549b102226619351472665352b16e294568c10c12fc30c9113934456c899b205d304591134645e4a70d128e4cd631272cc1acbb4c42569888722e34456827cc52fc5386691e5749c87d25a1829a85196e2d223c9b1d617e8c860af24844cd6316642c1162cc99a621ac65a4e15e56c9387f12751cc696912e28c334609d622e56d5718124e564b3135464928594c54c452d2b173485134a425242d2d2ae136ad97314f52c44c991276bc8a8d799150448444d2722a4b54712728e23ccb0a322e23ca0a3212744c5d91d2b65083ac8b92916e5ed4f05752c44d2714229ead8a79461463588c94b3965ecd186b51c659151769c82c45d96312a48527524314bf14f4fc1fc9291d0f658c5089291e1ac938c34cc4b43444c8d90d64a4a495125a51c47a32538bd8589472b223a5d85699a2953f14f2749098f0c12b62c4478d13ac524cba66242266a9ada1494749694f42c52c539161363142754f45c4cd1909321689a0eb783e8d126625cad8b113e2566184d8fe186538910d123c908a30c32167585895e09549cb717618a29c3f9172664a44c95f2421223e8c32322bcb18eb146608409390b20be524179320b621c308811164a45790a644688912426688e893a4abc8939030ce19a4fc3ea7256c4f8b71362cc688a317623c488af1d65084aca11a22744089110b25c94899095464b194f32c2b2264bc99a2728e86086b14e184c08b52da9a88e9d64844754924a15d1fc8a93932c33442ceb34428d1941c1fca58c51511174d45087f2a608b8aeb78b78fe938a32420a791662a3a10a8c89a9654ad390a5a4e8595b44d7d)))
(br 131
(br 117
(k 8 20 0x1f8db19a3044996e3444885953f2724648707d25c1824c9390ae2f49f1332d428425c7d32417a8a95e14e244bf0c911d2665099d1024641fc51caf2662b41f5172be27c5a8999a229e53b162fc254498a712e1ec8bade27e27c53a1619236c50ac25d82b87d1422342846915e2f24883e97915e21c1887f17e12a999153242ec9f16a4e847449049334348991925882450b19224e22cb11264e449d1914e2de2925354f24a34c5f8a0a064648b93f4cc464a590b15e2fc9993f15d3252d23c22e999212bc5f94b1928a84d51756c3d89093a1a645d1913e2669f97d13f266858578bf22aa988b03da2a4b427d1729c4549aa924744b5131172c4e9)
(br 142
(k 7 22 0x4e45895112a5045a976204a58359a224c488591d226427c4e47f16222c928a10b7264304bf3142ec970629761325892b40c40c4f94e0870b2ac8b512a5d4a589c962334578a51a22444c94949c2b6284bb16a3a52114905913f284358fe0d24f95731631453ce91215a444c748b10ee29c178a514655c6989326427d2d2964650b02dd4f1229f89f24e52449d6112736c9584ad6f29c4fcbb1412fd15)
(k 9 27 0x7f0c10bb22a2bc6980c9a22f55911e15e4a98b0a13248c9391322ae1fc9094a0a54853349c5446095f2161426996228c176a89b616e7484585cc3488f21c274c916a0fa3588d1021828593349c49c953022c426a3489f162748a313262813a62a4e196609331a624e4c9210d32844b85788713e2047d12723c748a78992dcc08a526c30452c4a91913213e6d9962d4458bd10b34c4986d96224e478a31d2488bf09913a1a43f94d2924e42ed7b22a2929282649f047aca584929151d2628970990d222c689392dc62caf19b155590b08cb3147b0db29e4cc5b89726c454cd8cfacaaf84dd7911a51cc89390bb3a43a517292495350a11372645289d2a2344af8811226985d94f24652c8bb1218a29e2bcb715936c3d89f31257d530c512522e3f92b26610e6986995e1766488d2c43041fc911a227cbf0bb1d29c98129a45c479972a21027498a25a9a8910bb324314991175f42ed2105d979234d105f5742fa91a9254c5256114f24226e8193a1614d45bd4f0c94e4bc9532a20a6a48a4a428a8b58a4a2a16b2bc68a662c452a56b68cf89f90e0d2a782f915264648ae92e26d0b14d1765ccb595f34a6344892d615371334949a85293224a4e469a7e24a4b8998d323c56515137484344999154ac34d611150cb5bd4909109716e4c9252a64e4c69572424cc4549f0508b25d85da9213258aa20d225c4c9512bc4e48591562412a2f8971322bc2548f3252733413e2d8938858858b6658831fc32d6f15a17c1b89312529e2d421cd114a45cbb11913f3a49c8bd1923044c8ee1d23249c8b522e2e6629530ac27d5b10b1d22de6592e1252325d98b26e54c62a8e0c92ec8f09297651c4989713a6646089116a264a99610bb5bcaf04caa256c858c52c4584a996f165314bf0a51021a4959531622dea391917a3442bc931222744c89721645855d3917e5182bcbf2a6484af92711623c4b90b52d13)))
(br 139
(br 152
(k 9 24 0xaf9b23a48185d8d927c465291061864d89322a27e3a4cb0cb53c3ad3306c98625c8a8932be49c999131d653d752560cb3a4c88911262ec958d934c26c6596126e5b48c92b12944cc789babe19669ab208b3a47589c9891824a4ac84daa622c3a4cb0d12ba4b49388b10a2b45293923c6499a5b84b899a7e4549595f29e1a25d88318a5886594f26e6da2a2dcb285913a254998c525226a8c8a79763342c46525634c6d82848f1364a5610bd2264189991512951c1599622632c9f98625665c2554f28e56c3e8a119a1d26493f0bb3044649ca2636c7713914f4b4958931b64595e2a62c44cd1517613c644b68c13124fc5da06162628a98c51262ec6d9470b22d93515d22a2ec30d734a455c6191326a53d191534e42ecc093930e0b69a9932069b862842a2a2ed2d08caa612a629992c22342ec9d0c13349489fa6a40caf15b1154a52504999a5b97e0fe4dc1fc910bf3044b88b176266258acac6122a79271b63ac364324e9142494b18b71162ec698eb05f49c9a8db274a7)
(k 9 26 0x15f0c50c149caf1b22c4bf9372c624249ca713725c3344f0c54fc186364c51622449f0c92fc17e9b9a216234cb0989192244c284f8bf19ab68275372dc1fcd116a49c4ac971963584e4c522a2446c8b117e27c9f90317676468a9e3164559103e853d970dca984d1262c52b07f29c688a51764fc2c49f24250816e66aca4b44d86198a4783649695f5643353329e0fe0ee2fc4195e30c4b88d4ac30d6312b2442bc9496d4d44aca514e17e2bc4389726c909d20fe2ec7496e2d4a58d916220c8189f1b62454f2845a93f0c22344889b2be5743592114b2e69386299a40ccb08b20656d7f0af4d41fc32c4d87f53c6195d0d949c35a561d26749705792712751c4f8d953c908912b22c4358d317630d6313f19a6349095f29e36c8184ba8e9b85895b26a24e909912d24a4749031b6186a594e17652c4fca599a40cbf4942828a8d928e29c949353ac304a787d1164ac3f89114a13a57893093a966c8a5ac62b22dce90b712ead8d317614e12aa79d6176314db09128e4e4bf14b2724b45fa6e8c84d49589b2bc364234cb57c3e83046595e8c858cd949c4a4bf020d653643f95725256c608931622fc459633144842b87f2b6304488bf27c27c628d615e25cdb0c58ee23c5685f9622b63597625a176a38c528513))
(br 147
(k 9 27 0x4cc59452c34c8720622c2ccb123c32c90ade2168e9354dc26a43a561964ddbf08715c858bb22a474489291163248714a1f44d991087256a4935266116a58eb53c4744858f0bb4b49505da6e32c8a96f0974acdb03fa56a38b28598489b63154f26a26e3f826d4f4544dca7a72162a392b07f32d3111d16229e5288597652ca48759223144d8d324a2d66dabe24a1822cc6891517a26d592621a6a589514217a3e8991b61665886d9253ac19c4c9311422d46d9224f86184e8d6324688c10952ec1acd909551c3247f14b1a2584ae96d2de524a387d11e2945689d12a4e4308eb2ea3246d8911b243a3213f32e2fe3656f4acbc95312b62c32c5f1151b236d4f06da5699826ccb23c5283b97618a18a95a321861969f9062329486187f1823365d92529e106488909421b24c86194f2c44c4929b68995e1b20d932c59a4a324262649593342ccc10b34e4564a593212a3645d97546417623d4f0fe5389289936c32d210cb1211fc4e83f11e1dc5d96f1321324a4cd17f29c4c46281f90e45892866a9ea99330bb18a3655f06691e42c6c8b507f2cc908a708d4943353517d52c55d2d63c27e4c93114e14e608a51424744094b2320fe688fa2424cc9509a8fe2cc358b2b1a4945a9330873642cca72422f84c9b62161ac9985b26d370c907d2823149b95d1322d53f07f36251cd108746412e6894a18a578d94acb7)
(k 9 36 0x3a4a999a344b78aea462c45d92d26a09d53d250e94ac9092d24a28c4e85f9a216e9495126a6681331fc5193a254cd3241653148d304508d916214a4da6e0be27e5f8a619663cd18db30a54c9a92d18b4ac9916a19608d2ecbf0772545087b0d620c598a309f98a958b12a224c8a89b47448c9b8988c24882044e8a510e484688911fcae91d1624e49691530c2565fa960964ac919a60fe4589195f2925cceb09b8bb4cc0c22ec4a8c94dc4d8c322a1d4cd0da2b268893132284588a39222942dc871b22d42eca32963ac6988b23c11a9b8870c13149a8b11364f89a85d95f0b299a494c50c53049a8b10c154419c5892226252a6e1824389312b4547591d40c14f4dc5b97e21cac8932b6364948a523a0b74dc7f2de51c53d2307722c4ad6d0a323c48cd30bb3ac30c9f2c657d870c32ae28e949a732e2dec3894a46474a99351b340c3b95e1461fc908bb11934452cb113f1625acca94b30a634ba9192da28d47157574344eb122495131030d1103122465312be2546d8bb2421d22ed1d14f12c40c5f29627d3311d5bcb188f11634ca701fc77334628ad1422ccc996f14e4b45a89513627e5d94b14622c47a1614142c97))))))
(br 148
(br 71
(br 116
(k 9 26 0x8b96ea695126e22cb094914626e598db1762666989f8578c510251d4f31a614bf04ea1e34d5d25a55409f45d3730c21c3353733c1626194a15e4cca395126e5bc4b8bb24633d190b70cd1869f93709734c8c92147c4650b1de19a2aa3494f2fe29c3f89b30a5cc53d5d14932c8b8af1590d27784d94a16a3e8aea3e1de43d2d0a7aba564529852fa4cd1919518d3351549c53451cef0c316236c6694745c33d3723e8985dd3f2c254ca594f21629c53d2722e4cc8c88796e1628a9550b54b4899d61662fc4b94712615e8b82b8af36c2747f0aa234368831a44cc930a213a4596e136294cf0cf30c538498a794a4083348d14ab08598af11630c428ca15e29e5289322a184428c31766c8698578a52dc4d90f11629a6695a06126644c4186d1662bc9d1462ec328329a622c7106c51716e1448a8d891ad299530e52ca687d057ab2cc851c6932a275810bb2045396131431416e4e8f21f43147109d14e2ec578c549c2884d94a6484d93f0c530cef08b2662baa79372b254c7598d46424a4d91714e294618971b220ca485d95e0fe458aa9de15e2045284f13e4dc5992714e22c7589743c518c52c531)
(br 108
(k 8 27 0x53cc349426d3317633c358b32862b44cc14cc349c0f22c4c309f13a9898115a9b896875a6639c93b2216653c49d4315a4186593729e176a1a2e0a2186a58fa07b2c4a50939621945d18a1d60d352c5889b49c3488515a2945d90e15a162a795e0c2a4e54d3742c14a938594e415e989de266518588c31a25443ea3e26e2b2618ad2662bc3291548454c63d171de28c8791f26e51c6289b14b58c49caf30253c43d3146449c8b85a98a24c4d853ce72cc6588517628c2cc971de574988aea8e1469b8a7a3e2b42ecb299e49513)
(br 104
(k 8 25 0x98a9e52c3098510e5345191f2942ecb74cc4ccd30a352cae82ba3e0fe2750f06113a9383106d1262b4991331eccd06d2622ba99b3213214a938fa26e26e4ca724845a493aaa26e8585b9de17e21cc9043aca2ba99a3214a33c539191de96819e5f94a2ecb188d14728c5945d99a2044cccb07d15ca481f56524e648665652b41ac9912721e438418710625881854317e3bc51832962bd8335274e449cbd8cb25a90986059a1e29c5d8c916a21d270b15249c8a514b264858a5a4a4b42fd331274fc52c9293123e2c5172427585889b8d3056a662795910e5d88b1464643d95d19e39c77867a5a26439ceb21625c2c47791949c216148993223346989d23287893a7209d14a25d83132648335374849b)
(k 9 29 0x5d84989711713633c4b9490ea3f8af334338a304f22c33c7116a0ca234c31332b4262bd8bb0625445a97e19e09f2dd1716651c4b936524678e724e22c8f89290626e9c99a42c5a89b93313647c9c98618677875a2616e3348704999a2b81685da625f8f236228c2fc4f2944c48789d16619cb98b511628c19a3293311661c5a88330c3ac338a31de1c45a88b27cc2826d311d65f8998bf2944c4494cd1463bc4583d97630caf11711a614528711462d4618652925cc458aa07f2bc5186726e61c679511d66d89205ba6645c5799a21c6787b14a24a899492623ac15ab298619a15a61a4e176388619de42c4cc30cbb21e4d808c4b955186c187124a2bc4946525a44c21c7b2fc19a278eb186458d219a1c41886914b0b626c7795e16a4084d85322cc508111a1866294e0cd09b9272dc4f0fa29413d1f16a584388a7996c189bb5e3bc32d190cb12e39d0b0711964e82dc9289e19c26c8b13a628274af1624e4918b50cd26c9687513e2b213a3f9961d64990b1b63147b07f1166784e8ac913574b09852724b4628ad1370b7494b508b26c30caf0fa328294928d221c6d89695a26e2d8cb1273ac4d8af12615a49d1f1de314d316516231425ca529e2b4a706196249c5b8ad1632bc32d4f1b63ad1526417e7584b813687a2a2983722e1f4278ef2329882794a30613c6b0ef21c5183e91609e21c2bd1536c3ac578f60db28647cc388b29613cb110eb188b858a9e26d2707b0a513c928a31168982bcb294a6b43f8b718a45499139176274bd85f96222e8a88713128c93898a2621609e5f9966188a87d1b6294a707d2922fc998a729a4552102944517636c5988b26c2bc8a90f53c495510598f66788a9252dc53c4f0eb1b68f82487b1664e4ae8598f20fa5b88525a2942344f2fc2fc5792512e5445b89319e26561334c9))))
(br 43
(br 102
(k 9 29 0x6492b0b73449b0519925f826c9927c2dc5d87b0d21accb0c544c2647910f0d64dc408bf47c0fe5f8ca0c5214c30992bc1841fc990b225c8988510e33c2bcbf0f628c164c90991464184f8f223e20c658b71921e4c317674849827ce9087a3e13e9b93226c578b290a5b86497e3146d8858c530c49c3148d17e8a82dc9933c4dc688cb0f64544b8690f220474976132968fa36e4b97e39c678db10242c6992722e21c3d88b0c928c1ec9588b09249c519371ce45c4b87f18636c9b0e73441ad131510fa4f85fa3e0bf23e25cc90e926caf0450fa3443492b15e36c6199621e454c504f96e45ca885f0f61ac898a31a24c83087919418a5f9064e81acbb1312fc8f8519061ec3284da160d453c8b98a1e42264d8fa15d2dc990b715ebe89885f8d629e3e898906104a4a6a18a42c8983597e10457a5a30e26d15304184458c126e49cbe87b15e2169283e8d211a3c84e9d23148a8c325a33cb306798a24644c9c93329227c308629324d84daf22342624d96e1365785b9a226e25c5b88d3124eccda1e137564c591549c12822c698d15bd1f15919e5987390f1667584d91f1664982bc73a6253c3487913a49c4395d1323048989723e8b8898af4b4b1)
(br 117
(k 9 24 0x13616627473a1e39c1c54b2421ac690b7204cb32a28c1a4bb1b616a44cb10991941a41a4b330c174468b129cb082d47487f176204969351a44288d1554947389fa6628c898a72fc44c29c4b8b72c21e4d329e214468cb1541cec0873a9e45c878bf24e214c90b524268889847c65136344a5b2a6084e8e90bf2dc4d52127649c42c8d0b344c1d26c93e08712664a961b23a48109d29c5846c84d8af3a4990990af3245b90a1926d88f8bf30444c61887ac23a45d8b51a215e26c3d85d13e204748a722a5f85f982ca8929430b0a7e9595123e4e49091525a19687b0231626a8b8aaa3e53c47d0f1b63448594918249da91f42864d9572a25e45986b13e3a44acd30bf1664b53f1433048589f94f49c3a4ad8bf43d590b11a228c5f94b0e22ec2fd330bb1b68b85898611a22cb306097e4286493311647c618cb2262ccaf045a1e39c8f9171b634c748d92562145994e18252c429131f422ead94b1b627cd193b2a64fc5848b96b2a64ec218bb28ea78b314f48c4fd2b12b12e8f93322650c1365b8b314e4fd2727531)
(br 97
(k 9 38 0x1321131f5611132743bc9b18216615e8986914e4846088b9622c2779490cb26e33c898b31de2045888514e7491f49c3a4194969350fa2146289b13e3497e242304518a717e264d10da958b119d4e4bc8290420e41889f196132a195d09944c5984d041164265150aa17613a588af1663484c96a26e9681f4990b2688bd9de0b12754d0c509d534688592ba29c3e8992041f4a698216e5347911326e4aca487d0f2264688ca1024dce90879335948a9271d22cc899a51a24b4908ef019534a4ac209d594134812fc29613e9b9132922ec51aca314418551661a4264e902a1944085996a2fc778c1144102a68c549436424845822214958292925e429cd10d14841aca30aa081064b108a932204a89272b674856c599320fe4f97107d3a40a8958a252406450c9d2163bc189a2154410810748af226958a326459137226345870bd8d916644c958bb146084288b55841286d2f2164a485510a2c4791372aa50c89982be87787796643c21ca71a23044d86097618a5185789c9a22c840a42116204b10b094e28c699490b2304738f215429c578a31824285897e0af364e90811323a46096a22ab211323e4e8991462c2c092b09d2fc1e4b114e304c909d03c9620832c49d16629c1b09d1f41464e9b20c9274310958bf5ec358b3146534938af26a29c4585119426ccb17b1465656117b26a5751313e1652c4898a714627c658c90fa688e90b130531)
(br 87
(k 9 25 0x9992b24a33c539611b245c6587783e8778ca93a86324194c112b17e5551f0779b221e45c4993b27e33cc389fa562ec999d247c234c48b30c925a7797e13247cc1074b126d813cbf11a22cb11810e72cca31590ef1f44c9890873644294ea7827cb514f23436cc12b211a588aa2d64ccbf1de1927492d2aa214999272b21d2348b50e927c32cb719e2643a4d9058a56738a1a462cc3a4db0e728d4f1824d8182325171591961943a85919e4ca7222e19e1ecab932305431574ec2657928e0d21f45f8c132a28d350608fa908909d211aa684c8c5097304b285d8e926c8b03b18233c5185913e2fc5d9890aa0ea628e94b447c114c51165892544c17e4988b8f627c9d94b1434cc9388a8998535a455d4d1ce21eaa85da4622e9388b98a10a608044b11922147486124e9f93624a8f8a322609d3242747532c22e99a562cc49c588c10a21844294e24e3048b028c8d32561051a66314898b314e6c8604c92b2554a5834913304308d91f531)
(k 9 28 0xd127c969392963146c89907f30425c314264ef13e3a4b087f0e732c1e45a885226678c9073ab21164f9621d26d8779a69384e9132ec2ec9321c314a316e0bb29236c778b11d2ac91f29c14e4f8e92c22346489316228c5b8aa19e13eb097b2aec086484e9a2494bf0b14ac33d310cf1761ac5b8cb1061ec8b8a733a234a18fe9996219e8786b0cf56c3648d22e3145386d88791629cc119609e36c878b7325310fa214304870a18b1554a68c94842dc91a5626e4c82c45da4e2b62ec4c97d2dc0fe9393325656c9291748c969d207f55c678bb13e4ac9f8d10fa4846d9252cc0d22c44989d19226441a2e25c6d89299e39d1318322645c5388794f3a4a893925a484659591322265d96f6041669b8b72d42c4779570fa234a992b09e45c4f8d2982344598a70cfad255c4cd371de554629762428989f9492de2dcae8d114e5449092e2d4bf10f0b74cc5d9460ef28e4b4a893929222e9b8d92863a451c8b9765889398a32c5a89934c9b)))))
(br 64
(br 116
(k 9 24 0x25c7d15a18b32c1fcc52748984b8931b62b4275131865d88b8cf2145f84ccbb17e43c858349a613a8b88525a4d41f4c33ac1a44e8ad22625c518a723424aae8c50c312726c5f8939d6ac83492726e2fcbeb520d2898aca5a18aaa84e8c2106568a72c421e49c9b0cf2ec469950b4ac8a313e114539612aa4dc328ad0ba5f8678311463bc9b91f14e27cc30999d61ec4b88332c55449c8a95526cc50c315a898538a34d42dcca8bb0ba674c68c326a05a758fa98843cb116e3ac3391712e4dc778a323e32c4684b94e20c3e8aa1a63ac4ed0f11633a4d85f95d1fc43d4f0c349c26620cbf4d433c29c9b26422c3f95a2660bf5ecc321452c5f898a1e4849389f0fe6dc9713317e47c9f9232ec0769385f93b16e9990f17113eca87590f22650c9d906604574992b261491a325288f8bf08b33c8785fa6649449c8795d22e4c84f9961f420ca312526630c5187d21626c4c97d26a24c2651f09320c9685f8992f66796e0592742fc9b2ec2649711525644c5d90f23e4946d09d061a2a5b8a525aac86990f0da22c4288d2624d4a692d314cd)
(br 108
(k 7 20 0x1a24ac359a21823e85d16a26c9909928c265132422565884c89fa56c884aca706526489b6e1762648789711a154588b71c42645d9de09f29e528b51468c85b8b21211f51f11f0c343c738cf16e5544d895ab253c5549a94f296938c11271a677867a264183ad4323253c9387d24228c9da6610f49430d3717626c8f8ef25644cc5)
(br 104
(k 8 23 0x2322aa9b94324a4ac30d130a747c39c5d0a52b49917e2c4a686194326a33451d5d25626a8f8a5947286928879362d23685fa2619a939610c35544b48fa9a216146878619d649c27ccd1432c45a94ac5849c9b14a32c7589314e2fc62c528b14b44b8c22aa2a8528cb17e1f44e89715d26a758c595d26c8994d0b114a39c6789b18627c4b9592aa93a6219a26c5f8b10995653f0d66191725648c5a94f0c314a75875a26332938358be0922fc9fa620be6085d1262624d8358a515549c870cf15443ccc87527e49c5a893322564528972aa1960c8fa16a308898bf1266681ad5b14e14cb120c246988bb1d627e6997b0b149c33c5ba9a2d22fc93a8629a2c2a194f1435c44c9270b29b8938bf26e60875b0a1433357d10f1ce29c5f9912b250c4c97d30abc8358a52fa2fc2ea3219a24ab4a6a17e4aca19371f43ac619434b533)
(br 96
(k 8 24 0x30d5521e4d8cb575272d224e9b92b12747c574939ce21ec4887ae23bc3acbf1275544d53f0aa93662a622aa0fa3ad3144cbe8a69554b43143eb0a0fa4c8870588b55cc51850d1f2b432c7d10f13ea78ae93615a7785b8ef0fa264c509316a5f8938c524225c9f9762624b4565271d6574a712716a47c758990fa6d85f85f8a6a6e5f49a9852dd335e435aba26c1e53115a25c3aca307b2fc39d1309f54429c5d0aa36c43c9314722ecc94323e35a6286db12262b485f8a5a629a85655d614bea3221e334908db2964cc9595121649c9d89992b30c9189910e50d15)
(k 9 24 0x15b14a388c30b708b33c6189a0e25a85519a28c134a704d1b409a4d9b60e216c7f14f136628484bb26e4b42ed252569987391644c6cc8b9b64d83f82b294aa91f0699361945f8312266286994e14e338c303d1865186296a1311fc970a40d44951f2b42264d89311628c2e92d09a2d44695504dab234c998c31d609f2dccd1430d6268419debc8a195a0cd4dc27d251de2b4758520cf20c618a717e554c5a3e1552fca689b25a1843585b15a4cc2a92b2942b46d0db01b936998a31a61b4938ef23e1ac418a794e27e14f1fd173acaa81b4aa8a61ac9591619ec385ec3593647c7788b14629c334bb4940b69994a24e8982d986988f219a44c23e4b98618a4d875875936c58a689b53c20cad0c5494494bb09b1b43144b9b612626d3311313e9685552b4544ac44c56a3eae8ae88f90650c9992d0eb36c6297e15d33c6d8679064acaa88797e47c1146794a0da25cc309b44c62a623481488791f1ce22c335271de5683ca3219a9683d96a3ac15d5e4929963bc22e658ef0b26189713e53ca18cd5644b456856a4a4d81fc4b99a8a89589b55430c6506528c3881aca30cd47c4d84e9de48ca7854cb721c194cb0ba3e8418668d332c8f8ef23226c3e85d3142323e8c51362145289705286a3c8ad29c18aa989b19628c3d84f95a24e5a84fb3645cdb0cf13e24e5a87512628c628eb44c99)))))
(br 78
(br 116
(k 9 36 0x2341a4cb16a262ca8c20b449ca507914ab088798d364695b125613614b0d6a5a1e2088314636d312b60bf2348c9d6232438a5b4a0b74c53b21616e33cd08b54cc14a4cc589ad22e98b1a08d13b5ed0f19e634abb6227651d1f1312c24ed9511962445c9989916a9f852b020fe1145d8ad2c214c598830fa22cca9890d226447d813344fc52d334ac0a743d3122e4ad5512744d5d12711323e2fc5688b0ca43c3e919574264713322c43088d0a54cc9b8adb2a6a4c0af20bd94b19e3bc5d8b32a629e9f81f54b29e6b4a993b17636c9f116364364eb4c45aaba29e4c877b1a1768f85753b18a234ca98d6c4335812864dc89ae22264ac648579762fd2107b0fa2bc249332326a4428870a629c1083908a33434c6589f2a64c8aa85a1846c8c92c219ad688d302a88349730b132a34c9f9511b2334a994743c41919031164232658cf16a334992f244c2fc62aaa1d643d0b0412622ba6c8b124e664538af19a294419510da168c0842ac88793f5f409f45c3295933642c3d8871061fccb19214c678659163341165b95d1ac5186584b9365a8779732ec26ca59811926283ac8b19e2c44b8db13e4fc5796609f1a45a9512b54d0579d653c22e5ba7e0b753ccf11758c27e2c5a5246634c09554c452d5108ba7e4f8a794e42c4fca79192a66642329894d27eae95132a314a5a1e2e643853c6da1e216464539433ad1f0695314cc4c94f25621c6da6e10f2dc8b226b288f869a2e33cb18b314e554ac84c48d0bf10666a1e3bc8592b23214f43c959232165649b123232554ac94710c6284689f99aa88ae8fa14b43d9510f5f45653711f4ec2dca585b99a3ac959192769991349456413616e468b10f687830b0e54ca192b2e652d3103d9363e8348b149c5389914f21c43d3b15548c2bd7d1713242bd810cf1362fc598678d243ccd03696e4ac4f8db106296578b317616e5f9432a242c9d9333ad15)
(br 108
(k 8 30 0x1c45895732239c6789b2324ac2c53133e27cc30d63ac8f92e29c43c850b162c2c4873422bc30c9b842a3e9084f92116246457a66314214a308553c484aaa7610f1d651c5a8ad09732c698f212650d1718a14e2624b8d325635842d5939c25c8b13328c778af15526a9089f91914f3bc9b90ea58484e719e4c48fa260ad07b2ccb114e16632c9b89b9622caa18ad1e44ecef23e2bc47c9b9171624cd211611d69a89b9352622aeaa898aba898659132422b45a8d127e45cca95d0ad4d4a68b118347cc890e29614ab2898ac24dcc49472664ecd0898b52296a89914644848b93f0778f22c432ab25748c9355f527)
(br 104
(k 8 23 0x53ad2518711961de5294f0852cc5a898852c8d30c49822ad217c6490a2343f94a5f8164bf4fc14e28c5f86d30c5993f0a76445a892132594aa9431649b94d27e14a288ad19242b620a54c42fceb0da4b8bb0c3176324324a52c41d65f84b8bf294610418a51692650f2669d82950f2ae58c5d94f23e4fc870759310fe24caa97e39c4b8879060e44393614a1872c422c4286d19e47c9b89711a6189b664439612aa4d43f83149c2fc2c8e71762cc5682496226c2fc998c249ccd1992963343097d24e3325a9611660b31972fd0f2564cc5a9610613355d0bf324334bb0614fc52c87aaa3e8938cf14d2cc184bb14619e3697d24a6c5131350a326ac58bb15a2d429cb30cd5e4588c926e1f43ac62d2721e58c8faaa2b6e685a8da4cd21)
(br 100
(k 8 19 0x4184dab617c5857103d7648a83d927554534528ef47c20ca59135e407a49c4d8591047f0ef14c9282944146460c8785f87790e29c85a9658c9384ecbf28ea78918cb48426c7588ba4256d1304981c8c2a5830b3e116c1af210f2fc89a3215e6d8fa2ca3024aceb2764846d89b2263bc6b14308347c4c93712b0b75747d17b5f433c9bac224e898a79132569a8898a1a56928899651ec2fd1515107d604b8a466681ac5f8fa36c8988d2f2494b489b10a554a69151466288a84cc6319a45c8d26c5387d2323bc335530d6314451461b44583c95336c43c7b0bb49c3ac4988b0fa302bb87b24ea58a581fca50c65f8c51362ec538658f62964586d1466181a87508a47c458ef0d61b49396244d31)
(k 9 36 0x1271794dcb291722a554958a789b16e136ab8ad9664949b9170d6988ac8cd51c62c368711ce33c1fc4c49b30e14c4c52b30c26cdb09b3ac5a88702f01a9064d94a3c8418b71de2626786783113e53cb310420c4fccd2562bca38419b68f83689f0c256820c26c75454469810630f4528bb29625c4986190e0eb14c49a7614a4f8759b61b65797e0872fc1ad3306b26c66836a3e49c50c35a2a22c5741c5152cc2cc4da9a21e53c5686197eaa8af1a44ec9b95530250cad9252562c4418b314647c27c0fa8c97929cad8832ba45443cb35647919e4fc1a4b515e1961068c90b21c4653b13524aca8bd9273bc43d551371371f41e92703a16e7782f07d1942dc3ea322d4579510c2b0829d176044cc87946302568349622c68f8ac8538fe2cc5793316228c3891916a47c45a56618a192b0ef4948f98126ac883152736c15e658db1262cc51a9e0c321e1fc9aa3251c9f91707f4ac9189f9352864eca38aca4e4accb13f2565a86595e21e5191f0c32c4a78db3ac1e49b9430d648c5a979119256658b315e0b31e4cf0a353c20c6790e47c4aca7aaa5280826594332224c45861256568cf0cb24e43c6451f20c528a31150b74ac7d0959965785b98a0c52dc528b1093b3a56a6e2860fa4ac6785f4dd613349904f8b51a448d7926e90832c679991664c8cd1355cc334ad1761064d83f8cd19420c56a3215526d210b315e28c908bb3ac6282497e49513)))))
(br 50
(br 102
(k 7 27 0x62c1fc8593e468af1465f41c93319626c5f9171692f24ccc509f15e314513048a82bc1d5172ba45435855124348a31865886d0b149428c5906d1840e4930a490a4545895a4b445c2f6738b72d64dc9193923e574a787b25a4cc43845c7388a4f9620fe658850c21ce498bf0ea22c790611864b4348b715e21c5189724a67829260aba174ca8db13e33c498c525a4941c8610b21e47d0c50691e4e9)
(br 172
(k 9 27 0x598cb1b29388c92517e7586086a22e898d10851441d4c5125454314af0eb24e44c628c150c28c39cc11b63142289f22a4947d0ae9251a4e90b22cc870d62c4c58931b233c29ceb1b65845a87789b19e9b88ca561a2928d30af1d6a18758b212733c3e8af3a43bcab96310a5fc5a89312e24e679850ea5f48b8eb24a36c57a2619e44c3d8b515e2164f89309729ccb0438b549c498b72d24cc9d89b272674538899462142e84d8ea614be98a4c85889b15e495310678a7264588c11b42142bc2bca706b32c8985999e0d25a9320af0af104518b50d91f41e93922a4c86962c44d43169164988518b53a45f8688b32c42d45885134a16428d7d1b21b4ce98a6182485986b29228c778b530473851a6619b1d4db1a6494688cb18624c678591d2a6825a89844c992164dd272cca194d0d90b326cb524a10e658bf0b506906925cb114629c8c8411b25845f98626619c4d8a729a1864f85f9a624c5194f272c58698a69493048a9253ac29c8a8d9214125256e09913645a89f17e3e812e4d8b32c453834c4f9624dc598a31265f8c319e44c3ea6216479)
(k 9 27 0x22649c9f94b26e23ec68c698630ac89190eb524234e90fa34829a5897911629c518bf26ec291353c4c82154d1329688aa7629a9a889b120d29297d1b20629321042aa6a6c4898cc95a15a909ad2fa6146752d2de26c42861182b889684cb0a182c69892421645a8bf0c24d551020932b080c1464872c24ad4b15a1e44989b1193ac534b491f12e28ca896124a3bcaea260349329391f14626c4d4c533c52c9d9a622a1f475b2207d16a608cf14e5c4a89351b2585210eb24e2bc6294326a5e49296314e4dcb896912744cb094d36c162ae96924a584a88c522a4d4bf067a324ac9d8591824dc8f8ef0d644cb089b91326c428c507f2b40fa3ac338b712e214bea961fc3891727c5eca314e24a5f9866c8b70d933c3f9210fa0c4518af0921646d8930ba062698c50da1c43085347f2c42b48517e74856825cc32c4308db07228c9591f12544c4993b0ad20c33c851232bc4585898a1a67583c94e1644d4d90fa2a8348458c33042c86119e1c4898a70ad3645186c8c10ea2bc6986093e1845388a913314990490ea264b10991135a5910aa20b2a26a4e4939490995749294d0e229c4288d15a2c4d106198231a12eae8ad117304678319862ccb10b128c234a70da1ceae85d29a0be2984b1931a4b12964ec308b304b9624ec028e714e27cc309b3643a8619d2162518931e414e6090a182458428cca9a6284b8d316628c2c4c319e48c5749f15d3a43a88506996248c9b88552c458eb49430c234e91d61e5350c529618a9aa26166304519350ea2fc92855344104ae86b22648ca48610a21746899119e24c4f8db0f23a4b09251f531)))
(br 82
(br 173
(k 8 18 0x9b08b9b29093f21e34c668fe22e6490b09f1a628c3d88d17e3a4c31040825b8bf34416e19c4388225aa799e1a230c34cbf2c416e27c164c31043d8671623245d94e2d421c67875a1e27e988988852dc898969861d626287a2e1a2669062ca21e565191315a434d3725629aa882ed1750cc28418eb4b49aa6622e4645a84199e26ab098529e2aa778678ef22e6c86ca5a0ce2ecb314b2721845d88529c45d4d2bc3346787f1d607930ca70b32bc7793b0ef44c99)
(br 195
(k 8 20 0x12b2fd651e4779cd11a324410b504e588a8b6e33c17e16c7d1625781fc2863f9d2544412b252c588af29c1ec438b206b364588d11921e83594b4641fc164a726442c5183e8a730c105610aa1325b94f16a16e578c58e23345f8b14b43348992d16622628d4b2162ec7588fa764e49593f57426e3c83ca1e0f4288599920b343caf1761662645b041234464d32569a86889598b07a45c57882a685389f12b1662965392122603a578cd07f2fc4512b2dc14e22a1621e0fe2299e28c2343e87119c09c870750a1a4e3bd1923e3245892b27219ea785897e28c2aea78bf2463248519a3c81e8b710a29c16caf0ce0f629d2711910e698358fe17e9c877a5610b344cd65c83)
(k 9 27 0x3bc5786189b08b53c22c6733c308ae8ea2e65d8a789b2c426cbf26a1ed5d33d3908350c105371a617b4c50f3422264c8eb10f2bc4dd9511351c44da91a95444c5611996441164dd0f28e7492b0831d234420ccd17e34c4385f95e2ec779374fc9089b86995d4c4bc89b9d234450cac94716e4ac9c97e49c7589895d53c3ad852469983a53716950cbd9232e658c5991f2263bc595512f251cc292163429e749430c24e430d210b31a26689911744c9986695e272958bb4d4186c5895a2e4fc93859a464cc44c668e94dc484b4b4226e53d0f0d092726cb99231735848f8b72ec53cc90832c257a9a1d643c485371574e413e61aa2272a7861a263425cc898ef10e48cc58c915e47ca7a4e17326e44c4dd8b2b29391f22e136588d32461d25f976aa8fe1621366ca5a0c5a2e1b29396329e3445f8cf0e94c45191f0a31d25d90b594d885cd313824d47792b23e43c85893aca24ebc9612ae6244cc9a87f17658c5188bb1647cc312730668838aa229ea3aba0a72143ac715a443c778cf26443d3b1276142ec2d4cf44c29e9383e99e3247790f22e1de8588ba260d352d430b3286154388852bc5fa5a0a31a64c92710a45c4f8a715e2d45f8bb56519)))
(br 76
(k 9 20 0x1ac3c87794632c608678d944c4684311327c3a8a793b3141d4af0c31fc166d48d49b23148c9692ba348778314b10d621c968a36a42263e95e4d8b51132c52727e4544290f0608d92263ea962265a8d301c8fa578a303ea4a75875a5621e4dc5aa7622628d1f65426c758358eb2dc438af36c296608d91de53c3052711a1fc464af0c115e6494e05d4ac2dc8510f2cc9d8ef30a44c6a4a4a9e21e3a85995e137364898579de42c1c8fa04153c1d4ef0b729e3e86b49c13c369272262bc3a8938fe0f46992510a1a51907f1462d42e8750c13bc9f94f3140fa618b212d4dc9591316a464778eb15e1b22e8c50dab083688518a2dca78938cb1b6608609d618a8c836d2744c1e43496a0ef30c898eb0eaae875860a4e28c3a9661661b23e95e4dab21431fcae83f85b90a3587b0b20d628c7d14f20c2c48713718a2dc5192d22a4d4ae8595e410635a3e1912dc6904190f1fc8f87b18a28c4f85b9d62f820d1f61c1f42dc9b0f6454959820fe3ad1310b07d1fccb07d2bccd)
(k 9 28 0x1621f4748bf0bb44cb51a61fc136524b10825848c8da53c10626cd90618b54dc27c8337a6a48f8412c47783e9d232d2715b1442d432cc117614c6192b17e064209a90b2184a706996226c2ec65a263a83888f8bf1864ccb528c27c14e588c3654d10c38c31b63046994f25632c5b8ef0d22fc870cf44c23214c308671769394e9d84f8c11621824d81a4b13a45d8592bc5ecc909f12718629e49c4d93b3243051313e3e85b93b3a45891a1391a43e8469b230e389150e92ec1fc510b21a9234c115b3242c4388aa1922c41d55929c18244c969151f4618b10db1d4ca8c928cc5030c691926291324e0cf19228c4698a4d8b70c23523887910e29c6890a0fe073936618cf29e27c3a8c503f93652c5195e5884d90a13e659610bb18a2bcc394b1465f849caf1b24ac5d95d26a11a8a8510b25384289393636260ca704f17649c3684d90acf85787f1864183d0a361c2bd170e922c5a54b0af36cc905791726d130c92ba4547d0d946408d2dc4f8e72565745f8692962bc3a96207d454999461ac1e4a73044cc898cf29630c288c9345310a712b1365bc958f2608af13134c4c51f09b15445cbb186589612320c11d4d905510447c988a71961626c8b36a42886105d8d909a1fc518a72ba162a59134c428d1f24a5848d0b21622bcac8d93a42ec2d4bf1862cc658e20538bf2c4753441d24d8a70d927c27d1f0c139c2fcd11b61fc989151f44c44849f898a1e45c4c47f18242c93936262c3919324429d617608d2c43f8cf26c308bf23e1643586094606d2c4c50bf1a42c47505921c1fce90c51364280f64683f83d91a5886b26c8f84d10e3a42ca2e0b11a62ec3593e30c8f8cb0b217c288bf146688608751922bc6286913e1ac678d11f4cd))))))))
(br 155
(br 71
(br 102
(k 9 28 0xcf8a88a79412dc634cf09127c818d149cad94722624e41d3f1272924e51f16311f4c481ad21763063a4ac9394fd170a1162324a30cf52c9898649c5b85b09d32c4d9592a25246794b1b627c5082353114a544a490724e6985b8ea0fe9c84f09931433cb10588d645cb89612f25a4af8c51a636c8f8c31594c42c4cf0d316227cb709d12a2b464a820f65f85b89d3a4bb11f18a52c5d8db20e33c4f8d128d330b71135a4739070bb45c698db2b609e34c49cb72464fc8f883a2e39c6581763a9a24fa6619e4fc6589f22e36c739221662dca795912733c989471a65c48b91627ea589392e13330ca309997656c628e9196294a88c31ce34c59a06a6834c5b8b12c240c5196d1d254cc297d19653d3323e30a9385998a2645954943c1774cc698691d230cbb0991d23243c8b316244cc394f33c4599f146162388e70589a21767496e49c878748c306922c3089b1461164c98a18a4cccb08b9769ca5a13e33d210691922fc5188d16e49c308991a2284264e90cf53c3a4a893e1022fc618b7132ac8ac94729e49c534838e716e998b1a3e05aa8845d5f2862dc388a1324565231465885d97932c29e22c990bb29e508910912fcb089b146628234e92a22b2998564b7264ba89f02c91a688911462b25e4b1175324344748b165427d2127525)
(br 97
(k 9 25 0xa98cf13e4fc7789719d45c26d0312747c2629c9463a418a6cae627e8983649b2265a82dcd91a2244658778ce325610a5ae24fca98c922e60d0f1332b449c32d1f1492ec818c52b631632c4c88b20652c87a2e24e5a83b92151c74893921262b08a49472b4314bf1635445845fa2624e85aaa464314778b71621168b881a1e18a42853853a2e5d853887aa6938699211466784c8519b23245689516269d0b08b1b233ccb12719e4fc5da269690f116504a682c8e75446c88d40c544972424fc17e628e728e988ac9a62dc778a5862a068b843d4b266bb88bade1b222c3589b214214cf09747c4c432521133564cf9032ec2444b8a5a06858ce8bb1971dc6749b1a22b42ec54d5146447c5a9622a2d986589b40c85a4e9288f95906c9768b853a061764586716325c40cbf9ce23e6984599e25a5186897e20647d5112d67c292998d311a2dd4b04b9031b2ac8b118a554a494d23e878748749761765885da5a16e4b858a0661c4889c91628c62c40d3343c1243d8c91225ac9c8cb12e5fa622061a65ba1614952c54ca705342c818464a732c5bcb10b71dc22c9f94a29656854d5920634c9f8cf26c29c9f9769389f89b2322b45f8a344d65)
(k 9 28 0x122166ac87b16e4cc9cab60f26586910316634c40d332721ecbf0819224585189ca6640d750a517c17a818698bd1032c456a6618a2c51716e17e17e81a1e25c43cd926c2067384897e29a878b719e5254b052a1e504778bf16e14a45865a2e166308528fa7488f90f1d252c628bf28eaa8344bf0cea663642fd032c45e85f94634c779760b710b2943d8438fa29c5e83b996698ad1662168185b90a25c4591f0cf1fc42c0d82f0ae5bcb296b0d61d2698790fe25c4591f12a32d0f0954cc3bc6c8cf18a2f4b13a42e8590d2504a48792ca2644381fc6519608733d1923e2542996a196314d912d5b433d4d0b309d32ce71a31961de2896f27e2748399228441c6994a2b452ca890b2f42cc3186798a3bc358a72c452c6790a488658528d9555210539d22545b4b10b61646752111a324bb092943123594cf98b2162d4339550793063bcbb2c43652126613cce85e93e1764692d03f40c658aca1e21e2f4d31832dc8c93693843cb113a2cc5188b09133c538c916e25c929551764e48f9b623e32cb294710a42cc393f12719c678a9a961ce3f83b92e17a8b9070a32fc6d83e8c908d26c5094d2ed13)))
(br 43
(br 102
(k 9 28 0x1662442993324e22c3d8550e21863f83148190f0e2489461a64690709125c6581fd1f34427d391ce166608db13613a12a679920bf4cd4711323e39c4b93225a40c9389b19225c879071ce32c2ccc142c2f226a3e96942c1a24ca3e23a1844e90f254a68b31794c434c5350b1666045188b09a47c9a9d2484196ac9613020849d84d29ea88136b2a1664840845a6212e7499e1921e467a5a23e266a78cb51c2748fa460bf47c5994f26248cc10cf2629c89f90f13f264c52dc2cc1dcc5102184698e713a28c679420721ce4c8739861863483b8f25242dcc909b36c2721a43c8a334ca105b8fe598458d9a56504a787f26618a6183aa921e42a84b5312849088133c26c8f8b31a227c972c44c4274b70a12c4468c306916e4085098228c274871313448b84c440936278678d608d26c970cf22e8983f9960c126c308690b24d43c8d10ee1ec518d310233cbf09884da666084e8fa2c45083c93945c2850b2922162144e99e5449f0a113e6284b8cf2cc2ca2fc8393a44c658bb94230c598a33a4bb)
(br 97
(k 9 28 0x27c539762f42ecb71660b62647f1960be3045b8a72fa474308712421163642f8b307f22e3b86087121c0c49d0da1ecb10b11141de9c97a18a0b1564d9204116588495242ca5892216e3bc93858a1e3647385899e1de1ce67a9212253871264206b296d37a4cc9c83faea42c658a73243bc254dd9255d44851d22e43dcd26c2dc819333a41ac7389c99e47ca304d8a32d625ccf23e22c22ce744c27c42877a06a584e9770a599e39ca39512ae4583f07f2cc33c590c95b45e84596e16e998588588cf5dc3143f0b26984b4c52aa67c8188728c28d1312e45c25ca74ac49c49cef25651cb78d911628c5b89713a2c48791f1032d53b03c96e26c438910d312727ca712a17c2cc7f1331222e9211462ec4acb509940c3a45a87e03fa4e52cb714664849cac89b13e364d194e1365a864a428785989b14e28c4f8972f450d130cb29656c9591309f2ec5aa2e1032d43b87121e2dca389d0f2254858bb242324ef5842864d87910f28c43825d6525409a3c8971161fc9f05d4843287113144c9589d91347c4c45d88b0fe2264d99213e264ef0ac8779624743519e47c2c464a4244c27ca31dc0944e8c116434cad9032663044f8d90951473bc679762145185d94e16495a7213a1744b8b7132524608fa0a727c4596620627c49cb332cd12b66284b2561dc3d86116e1fc4289b0e912e588a492151c2d5510b14cc5e8a30971e44ec3d86b47c1e4950b10e9244a709f1240692c4a8aca4d49d07913a688538d117a2c8274d132c2d5390a720620651897324bf)
(br 77
(k 9 29 0x45cb113f10316d4cc8b89c98acb8c9822162ac8b72fc2ec648be0c52ca81aea1762c4cf05d8be244658e751c2c42c45f36440c6c88a12a4586492e20645c2c5331b2698a38588d95650f05fa66564cc9932722caba9552aea483644e54325a588c28c107518529a4a93f1a62ccb10b12445e8c29020ea174d11313bc1a44ccb11962f5030cb27250ab225ab0859829d032c4c9099ab23142cd9f25a95827d5909f2ec6998317a2dc64b3a13e31ab28b516654477a92286162ac9312c24cccca4a27e43c778d31ce2dc468bd2a23255549c36451d1719e25c458e744c12a5b8e71de43c3f8cb12733c29c8126651c99092a62244608a1102564438b12a25bc459491b241c4c90b1a62665b8cf25625c878b528c2069991721e12a54c81867c4f4cc4c54949c33d51127204899b60b69bd365272b25c4364c113a45c554d10d929c4946915527245c5189d17e34c648d660c509332d2524ba9812b64b4a38ac99e90842c990c149c264cf2ca4cc54d270994fdb11825c4538d124a4cc51921332504565a921e58422b6a132428610bb0cf6d4b595314e30455d3f24e146629651214cc3bc991795d489a721334e4254cf2265d4929612b642ccc8ef5f433c6296118228569033d334fc2299918a54c7790f4c42d49701492d2722c5210ee0775f48715911429cd11221768988987f11625c9c8452cc2452514610e62858a626c890897216a484b93936d1d)
(k 9 33 0x32e7486108b2b62ccc52ca4cc32c344b330449c68a721765a83f84850f1332ed2715b3bc344370d147c899421322f817e44c62a3a3a4bb13242c5988b2caa788f9212169d84ba92166648688b50971de2649d90f1b65088794f14e7484aa663146488133c27d510474bb49c5384b1d212e4c96109953c47493a762cc5e4b08971e42f95512a6c8aa93527452c13e658db16629c10225c629512d4898c12161dc59868a3e4586d4b339c25c3f9b216d270db1ce9f8bf0cf10714e53c628b32a242c9a88d13a52433d3f49c36d9f2a645c7384e97e2264b95b2ec2b25d91f09f09518a6791619e2785d8b619c33c8f9b644ca78bf2b69d8ab8bb28ca716a234589712b6284c391325626427c67867a4e30440aae17673833ca716a674a496b10216c9287b52c2986c9661661f893a3e09e5bc670938e72ed3f0bb1fc304db14b33e5c45a92b24256ca499612a2048f94b0d65f85d86599e28c5986ca422fc974741ec628a30ba2648b8939a2324cf8c129e36449cdb43c2ec29d0b27e5946d8b11ce81867422ccf2562542d90314b3052721e77814ca711d33cad887a0e14e3589725618a5187f09f3bc8b825ccf2fc27ccb34c8708751c0cf474738ef14e51ca491f21e40ca5885284658bf11d3046288b0c125c3284f9b2226b08b308e92a284ba9a21b2938c913a98818a6994e17e1ac9f16a2623084f08197e4b85b1311ec7386c8cf2a24ac968772cc40c1a4d321e1dc4b8bd04b96641cb290b2666092b0d333c918598c13bc7387b49c2cc778bf21e56c184d322e4cc739032623f8b28cf17a2cc9191723e14c584ef06923e1fc4c8bd162698612560f28182a293b0a739310ee458538938cf1de4c4b317e36c4286da1e4ecad947266a784b51d24661c29d0f18223a8f8bf13139c839461024c4a39171b225c6793f44c91))))
(br 50
(br 142
(k 9 28 0x1272d4b321cb52d487ab6132b793952c2d57909fa96ba87f07525c4d84c88b44c6d82d46b4cc19ea596e484314679461223c82d4a716e44d1f0c52fc25c4c823e5a90e538a33441461d49093316a688912544e43c99a13e13e33c968bf0f21fc4a9661321e43911328c4b92126674829c9f19e25c5188d11f12e1843188d30c2fc25cb33a46884296e4e44d0519391162dc31897264408b52421e4268752f410e5a89c9460d127ccd13909916a4e56f26c5bc4c8952444fc67a960f24b8298d329e1fc1e49b1a43442444b93e34c25cc309f334614b6a5a1845254f42c19e488d3186748698c319a33c74a6658849ca69622cc42d4b35256cb483ca5a1644693118a46443ce91460ea4583090a21e1e49709b4e42d521030c9b2c5330690b12d49509b2f42d47d6842d426a5a92d0ea13f2d4b7246439392da5a4348358cb14e19e4b8599462d4388a584f314a191f0b70b725ce904b90e8993210e3145526213229c8d08791f0c63bcc99410ce48c9909949cb78972621fc468d32ea488358689665885187f16a25c42845a725bc25c5aa7e14e4898616630c908e916a48c589132d225cbd0618b51f4468d30b51ac6a4bd07950c4847107f27e5a49990f3148c8a9a6244c32c9726cd9)
(br 146
(k 8 26 0x19e21613ea59332444d96f2b651c8f9211b62fc2fc49c9b20623e2cc872c424e569030ce1e43f8ef22e41c5388110a39c459b228c2643646792226c6d8a311a3e82c45a99e1b63e8d953c1591629399e196598ad29e36c518bf2069d8938d338665c0d8310f209b5649f86129647ccb26228cca8e713e2fcb71272425e8d314e6c84d12e3bc3f86c9362341b24393a1324f943027d7d2642e8ef0b23c893a7647c264e90e90b53424ec8f9b25e84f8cf0621fc2691f1023a5950a72b423e4f8ad14e244a31a12fc1ac7485f8712d41fcb323e588588e94c4c30064c3564989a213691858c3c93e41c738b7062162a7923196117166589615642cc58b521f447cbf14623442c9994f0792dce909f16613a7499e18433d510a31641e44f8ad344cd)
(k 9 39 0x42ca885a8bd27c688c149c988a717e364b4898a1e0a730c4f8baa4e544ad96f17e4ac8ba960c51a267d271324646c94b22e39cb48bf44c30ca308593e2625b8d32ae27444ccf1072dea58bf14e36c9d96d14610b30c938a31b68792e1b21b251d3124e32c6da061490951075648788d17a2b422ccd2c2204cca1609a3145999e1652724612e1755646d96149c66a7e182a7834a8219e4e84fad21225e4cc98d1464c487a9656ca385e50b40ca884d8b54e430887a2e09b30c30c9512e1863c84a93e16a9186199e0924ec988b750445d4f1b62b4524b314f5a4b10792724ec6990b16a5a450d3f2965b4ac86199e40c4e5473440f25a89f19e1168f861246504b4848a9e18624e5b99a16aa585aa1e28c49d3122e22e186779071b6819d2a686c8938d29084d85ba1e09c9626987b45c2d46898616e8f8608a336c27ccb16d5a42b54908f9867385889b41c3344d89f33c0f24f8a3244244590b70cd32ce94cc182598e730a50cb096a69c9888110a5bd2709b2dc21cd30c233252ccb12a2b44fcdb2420b7314e915153cad94717e45c24533146093887244518850f66289398239ca717a12218240c9b1b633c19d6f12734c519622321143d86916e21c518c12162a25a8bd1d23e821d274e4688166938d1296ac8ac9a633c748cb26622c5e9211466c83a42645390e25429cb110b1e422d6b10f3642c4d10b136c42da72be3bd274ec28c1f4cf073946438b13264e465869136146ab8610b319e53d2727e36c8ba260678c549cb509928c33cad09f29c5f89504c98a7484f90a19e4fc8b8bf0e22d41f87914e5e8269a20b72623598218a9c8818b51465885a86992222c9c8c229634cd90a31624cc14e2c4688b3564a693f16a818ef08533c3496f18a36440cbf0c28798619e1793049f0c32c4308c51d25445185913332c9c8d13352d)))
(br 156
(k 0 0 0x0)
(br 164
(k 0 0 0x0)
(br 78
(br 178
(k 9 31 0xd290b18a25455c9111628c2fab28c92b19e1845895529a2fcb698123e4d49f89f85099647c6950f06598634c678b74cc30d5714620645845ad69888592b54458c95ade27e1866497d1162c44a8d1142544439592ec40cdb0688fe2c4518c92ae2ec4c85f2162da95845d3316228cab8cf2164f862c7f54427d230bb2064384cce95344583f91725c27e2ed5113e58c3c8a32827385652b41c504a688711661cb78992a217eb695747c09f4fc678b74c425d532e239c6290729abc85a5312565448ba6a03717e6953119217c3d8a319e47c4389720e264628b4a6a42d0f33411917e1e43ba6625c40d472de33c748b11423648593f564aa866a6a53ca6a9623231a5a43093f19e192688b11421426686d90325c43cd910f2dc17c679032ec28d814c416e99a9a266334a18a12aa2625d96f27e9188caa219a2c4aa8a129e3252b26c26c47ccb0b12fc8b94b0d62ec628db0bb41d1311f2f221e6494f0e214e818a10d22546894d10b1e4aa85aa822b454d3116213e53c688a12aa1a487941564122a994b2628c832c872962c4d91332822dd432de1862b42c23fafe0fe8c8d90c325c544a71a636c1fd5f4ac2a23655923e2a2648bb37a9f89a98b2b247ca089aaf25349891933d27)
(br 146
(k 9 27 0x2448d10f21427d0329a1f49aa6242c8f95110e5bc0fe3648713e43c10eac96a2de8f9330f20a70792cd5928226c648ad1624888d1794d4196bca621d210eacb7a087544999b6938ac8658658f29583657d2d2266baac210b5f51917d0b43486c8c55349a8a5a621224d84595a12246813ebe94d564d117613e564a308d26a5f8a5903324589861b238a618bb1425a4588b09921d427c7712726c468e928e9084851719e1ce8193b34e17ebc90703ea428f861a8e42ca894f604244ad9bf1ce27c699412aa61cc08872de5444c56348c4f97617c32d2b0f62849187d1465842851f08d2cc4d9071b62b49a8e708d244688659860d22884d4ad216314748a3256344a79171791f4388cf0be5640fa36c4596e45c4b8a31dc3a5232643a49a9c52b221cbc849276144bf05993e53ca086b0c2604909512ea5885a49b0fa4d43592131a5e4c93340a730c5b83b99a0ee7483a4692cc8387497619a5686897e14d1a4b127c2c8750c324e988c913126d95)
(k 9 25 0x1a927e694519d929e5e4b796921e42c5d51f2565441e52715136c14aa88a73a427d1313152c47c32c5388d0b527c104c32ea186429b22846a4c911f2ecb48469d209b49c8b8bf48c44d472b690861854c9f19e5bd271de10b49c8b2a219a8f93f147266958999275044c4c916f1923089fad20db1165bd4f12e7485a4bb11636c648a513651c6c8c345c34467a262ee53c634bc96f27e754d295149c21693aaa2f28f87790719e47c89a7623e40d0f06c9868b96a27e40c738b729e4acb891733a4cc51845ce923e669550b724e98874a26918a08b51a251c16e95a665c48b88b1761d267893ada18a33c9fa1e24e8f8998cd4c41fc568bb13e364919b12e245c8f96d21c52d3b17929651c8b88b2a23a45da2626645c628bb21681996a683652724644cb8903127564519172965a4879324648ca1e3329395709936c49d830c360429da72da22e2d48112753c40ca310f2fc5d8d114224e6489390f33418a2fd794fc58d69051a3e40d3124207748439d0312149c5689129e6c86786c9992d45f9b114616a908bb1925a48ca2612144c988d321e53c4087f147256314c319a3365085393221e264911512422428fa4e28e81830c992d430d190a518610e9386712145c49c912066c90b32d35)))
(br 108
(k 8 28 0x8c86b0d6504bc8710ee25cb710a3bc8f84394b34d1d0d310a748bd26611d564bb0a52c432c910a1ab23149b15939c564cf12a11d294a08c12561643893524a544aa96112a9088ca0612d254c695119e6cccc92107d62ca1852a3e2342b25d9192562644b96a08521cc50564a529ce90b52f414a5d8b71827382dc9b2c44cd4b0a7162304910b716a10e528a716218a4d8a8a3269a4e08a27c664ef0fe5548f8cf206254a3061069a3a909172de39ca794b2a24cc4a95518a33c81aea17633d130cf0fe17c1ac8721616c5d87112a2c44584d8c523a0ee214b721e47c2952111f5d4388539a21a28b9190a752c1dca327c47c5392e14e9584ac6b2d48986289594e0fe2d8cf3165d4968b78ce4cc45829c9f40c8991723e6585a8772562dc459192da5544d82f39cc3)
(br 116
(k 8 22 0x618a730c5d1865f9621625d8851461864a8b711d48c30c4d4a72944b51312d23ade89a8fa13e13e589420d39861dc5d23a2ec2f88716e1f4610870bb2944590b122a785288b23e234538910a64640887f12a658990908fa30c30cad0e45a43e9210f212e2e839132214a785b8c25e86582165b84d2661c8a129e28c5f8a508593e56af21963082b49f17447d233342c46d87b17607b2145d0b61764a88b2460b626a2885d97e234a79072162c49f0d32645e84f96e08d2dccd11f44cc5)
(br 140
(k 8 24 0x474b52953b51c9994e6b54b11d564265353142d44d4c5654a085391d11d0fe998ef12e28d31062a3a2658511d36c899271272b218ab89132665a49894112e67869afa15942d750c35b42fc5a8611321344b94f13349c3a8b70c532c4d8db14692833c9111628c2c87f28242cb695a13229430c5f8528a225c5194e18a89830c65a5a858309ad2b418a4894126625cacb0a5b4beaa209f14e296928790ba5d4911161fc3150b12e0754b48e8bf2d449d1311d43c5188e96e5b58d14b14624448c390ea1e4bd17609b23a968acb0a23a618a7af25f4175350914ec30d991335045e56d053986a88db0e744cba8baa4e60833c9d9591344a8bc8c22d45d91330a49cb697d2825d43f8136a18971822643685910e1f4390c28e8998bc94a49cb494722633c7524a6885057521e17e9a8871b65451f)
(br 172
(k 9 27 0xbd0a7304aa853942122284c52460c313e53c50a162565a8db1250e72d4cf2da0b26089297a07f2dc4582894e3046984396a6286585d24653c1d53b226a3862862a7e28c67a8218a44c92aaa4c8538c312e294bb16217922c11632c9b2ec26c970532d426c7704d2fc2844d94a21408b2c49f14a2145b86b1966684c4c530c16a508c32542c433cbf12e0525a9220723e85a87d12e6085b8c11646902c92d5e4c68a69811d4d1029d790912d4528bd0bb17914e3598207219a509a2969852fa0b71de42c49da54b4be95f06694214d65c69a6299b1a1822d46199d1424c861a420d628421cd10a116a858989821822859d4745e45089999e30498aea0ea534528b20c0a3a52c5f93f27c5a8cf11d49c8991718d32c91947206485430a695b5e5550530b21ac26d7917e30c6d81c99a2f5251a24f8e71332fc4593b24252c4389724e0bc958ada0e3bc898608be29aa38a3aaa5bc29e1aa161230bb182554738bf16e52c4886a4ec6d8bd4c47715f24e9682d44b9a23345e94211314c3b8d131630cda8bf14e484ad975262678538b511619a858cf28e30c6b2c479)
(k 9 28 0x1860725a9131b6154a694f0ad21c2449b30209e8e81111d2dc1865aa16334aa8a50c219e14a28626c6995a0fa4faf21965a8bd05aaf26282894e14b09119ab0af23c832c5a8795e4a10a5af2d48951035d433c474b528c41d13067a4e3348f94124a6d9321961324896d09916ea795529a50429ca32424c45f8a11640a64d97616a2ec5288b186348618cf19a36c9091323a13e5d89696e5d4aa8bf1340998f242d2d2ea2fc05a56a6a1f42c866aa25042ed551b60d29096d5e46298224a5544cca10cf2d46184f95a29aba8a711329e4750b0ce28e5f91f2c44b411a5689a982254a6955226475790ea2f452829c9f28425a6591626613e5dac219a22660a160a75e48591353c30c4f99e14e8b86591f17a294310ad1822f4c68552aa2345d0968cd22e47c4754d27c13c284cd53c1884daaa29e438999865886687514a044608b219e12a4b43918a5d4474672aa29e52823a9696e3a89f94b0cd32d4314118a6d860a2645c9906298217e2549112e09b30ca093523a4ec67895022494304cd0299624886198a1c426c8b27c1145694a23e25c5290b1162ec8b8b71361c4cb0c118aa782b4cf1644c442c698e712e47ca18cb334898a515b45ca11a56904ccb129e96ad252cba97d1e44391323e5c49a94129a136aa85924e6a4b691d14a0e43e8b50c225a4748f9130e219c1349a98310e2d8a3131174308a683344d0a629c3885527c5f8608ba5b4a09551fc474338ea29a588334bb16221caa90b53c09a3c85501114e9696d2aab48988cd0c22c8a50fa13326ca694133c474b55e4d10899272c628ca3867a661f5792623345f9b50bb2ea44c669035c42d5212da6a447d4118a54523)))))))))))
(br 78
(br 183
(br 147
(br 140
(k 6 16 0x2945e4998a891e5049515e39c998b7226628d1176ac85da8647c1a4d91513245d56d0b6a822d45793331a564d48a894a7493b)
(br 63
(k 8 24 0x196898f236ca697b0899329a84c8b71622bccd17b3bc264668b213252af22a29589ab220fa50850c995544d42ea4c8b1136bc8db2aa34844d471254acb6858aaa5e45ecef12b65c53d91092a562bd6120eac82fe759d55e44ad7b4fc2444fd4d2a2d48314992aa0d64d456af247c53cac9912c22bc2499a255410a71411251e4911b6664a8b1215506932d594841e41e4cd0b268839caf20e1965b8db23e3144b88f8538cb4acc3179082188a79de1de9199219a2667588b19e48c838db1de44c3d88313326c324a512216e568a718a1965a8a38b70a533c6d8ef2bce90cb28639c9185787499620e44c6b58c41c9190627e1d8a709b3bc3bd4716309b30d5316b63c8b8619134ac51c25ccb0cb20c8b92b2462aa51d1309f936a788f94f5344856d64c32c7b15919133c748ef14339c4945fd4330c50d130c32dd7b0e92b2282618b124644ceb16115d5b45294f4d4d9)
(br 195
(k 8 22 0x294588db1a6132364ad2561965b845a9e23e8384f8c608b41ccf09713e77841c8b19e25c628d323c0c66c86d8f6214369212bc2a2748ef26a754368ccab25d86c8990da1e46731a03d32c628a1986334699591b64ec67a1e19527c264b52ca36460d2316532436d4f07b1767786c8c93141d683ab20f61ad4709c23e1383595a29e2b857a5632c89813a0e134910e723e11e6591319e31447cc307b2bc1ac3d9760d62b8838cf22c9186c8b523ea784f83d91e21c679070c68785d90713e45c6d8c30f6338a78bb3bc1a677a563484b94e0d3176c881f4e91765a8909861d66685a8f22c2365651473242bcaf94721e33c4f8a72da47ccb0db0af3a46488b08b07c668eb21e488a892156443ca3a9e2869189f92b1b624447d5f10622c6c8eb44c53)
(k 9 28 0x23e2823a46993327e1accd95f10b1e5250e941c53c6196214e6d8b0a2624a2454303cab2aa82ec7d4844cca09131b622c4f94f2ca48ccd11316a0f25d8a71de484aaa6a2f21b6aa93f2ea5748986c8bca9e9a8aeb122f2a18acaca13e16e6590719f23c2d4871553bc358569ce27e898a6a862eaa7a4a3483e94a2b216e878a3a6a29e50d4d24629aaa8a18acaaa644bc93519a9089295508f43cc910f26ac48324bb1862dc5785790634c20c749891a2528cd0eb226918db1552e6ac89a9996445cd750b531485874a2a0a52dc568d11a630c6d8cd2b287887a661e97d1d24fcac94311e3457310641c7790f12130c21c749921d24882c8d92bc364749a627e23c778d121e244564c31ac49474932056325131212b23c8348d32262e6acaea21e6d83e89f9bd5645656d26aaa88394348c51c2bd5919244c4c88312b30c43cdb0b748c670b71762bc87806a661e44899a29b3a0c3116b69bd3123441b2a6962226ac973256644d48a6ac2144284750b6921534c91831f429e6c959554484a0a2a2bab28ca8af18a554408830ca454588c2242504649753342eabc9152ba5849115919a3444881455d2d4958a70fa0d21f5211e495))))
(br 117
(k 9 27 0x25645c6c8af89092e5cc2988711a15c27cbf1170872fd2b1171952fc21d774fc3348b9a28f89aa9e12145c5d8e92dc53c9d94d13e50c5049fa3e998a88851332fc25d3b15e2d4ac8bb1362dca994f29c136578c317629caf86b27e5344fd2113544ca894351c504bc9232a225cd48748d916e38955256584ac94d2762544d947226ab85649f94f32cc897711a0578be2551710e9589594e11a89864aa24cc9d94352cc926657c4949f29e26abd899932454a988b13545c3256d14348c2d4d914318cab94b12507f2429faa22665b891a8e1b24d865a26564e7216018a868a8cb2b22c461c1fd5529649445caf2863452b115504c88a1a9e1625a94d15124a6c8215251412c53f12544c4d50b11e2ec4d4578a317617e2ec92a8245c458cb47c4d5572aa9f98b0fe0d68f8a303642c554b715a29c478712f224a5ecd90d15645e4812866442eca11623a52107d15d4ac951650b6aca2c52b03148420d1716a494c795329e42c4d490a7e99a0e24a07b41c2d4d119255caf89f06132d3323e17ea788b2f648c184e710a24a4b91314b50c15ea5a561a6858749764eca8a3211f27c9d84fa3222c5894d2aa54c5095b0a6a3e908e928e23c4d92314f2da4ecbd88faae54cb091911f39c54d4713b25d43143232318335351925344a9211423445a88b1623a4ad8d923247d0711f2766d892a2e5650f)
(k 9 28 0xf215e23e929924cc2bcd90af26422c912b236ca583bc51a4a22a15e9f8b728e9586da3e22d4f14b42c738918e71b23bd1711f43c4fd552fa5cca58958a74846c95b176535591731768f89da661875cc594d358c5655711f1968788f8b1a4255cbb93312260c958bf50c2429599124a47d690ef0cb4942fd1f3244848a96313b47d6d11f39c3bc9296327e8b98615e24aa788b14e43caa8ae9252828f89724645ce9123176838838a1a2a22a9593310622a5e4648d11ce28cab95130c39c792422666c8b1a1e2563bd6d14a4d8ac9252ea5740d643cb74cc29e92a2a4d49084552b19e9d84590f50c1361ad25282594ac9512764d465ac624a4ad0b09b21e282919ce14f4ad5712b12533c8792e25653c8793345c17e95ada09997b2a64d54f1925dcb72762c64b96d30e2c6738b6a2e0d6ab8a09751d25b45b56924a8a88aa5614f4fc43c6b42c53c579632aea881ad330be5d88b14126a49443c4ba765a52147c24aca8791923a4ab95335a634be892b225d44cc90a9a242a88c8aba256b2899ac627e8f88b19150c15a51ca795d4cd6d14f48c5ec6996529625c6d8cb23e878b69690622bd3541ccd0cf0b52bc5d95318623c2eca9a3e1768b89d93e3a45347f0c308ba42aa8bf14f4ac25c335512aa1fc4ed8728e2563e9172c29283655556447c5faca12e12e8f95922eae8c08a519a2fc64a6a11752c3654724422e345211694948f9769f82aab2aa25b49d94d1a2494cd8a30f627c8ba46107032a7e6792e51c659511212fccc89f0b53a44c9652ba20e9194f0d147c30c6750c52c8b91613632c519ce1ceaba2613319e39ca98ef11645d4f23e4aca095d2a225d19)))
(br 169
(br 90
(k 8 23 0x9589120e29c30cb71422666d8b115e1a64c8c512744c6f54b09153c34c3a4618d949c74a4e30c4d90b2b645c0acd92261fc691332b681893a9e6c5a91251b60f45994f2864ac819133ac3a4bf01a4d91f4971a20fa3aca38e722e50c9a8510ea204688c32ec5e4908899761b24acc30bf3ac81b02186314898bf12e2ec5b89a9b23a422895b023451908ba4e144a187d0ef08a144839171366c8a71191d24aceb16623e5f8585272e256c309354844646ca2623e41d6329e17e232699a224e29cbb2944942966991949c5d90315e25690892a7630c62862893a165457d05da4a99881ab663415ebe90f1de56d5509912242c688d92b65289384aa565fcad9131ce555651214fd59)
(br 79
(k 8 25 0x11723e21c858a72fc738cd16249c4cd4f0792b4aa8ef2862cc4ec8c93116b49c9090b1161ed1f34447c9988b12a2fc6915e0d32fc8f9221862fc8cac20eb0cd1a4b114e30d150c317e55ca58db15e46475a261461ec5987117e628064c354453c5e51f20e3142f9991de4644389114e2cc315131432762766694b11744c3bd0330c23e6195e4c847c47d1724e44c8583c90e688298d239c7790322a544629761172fc879272aa2eca088aa4229656cef29a634568a512724aa89130ef42c54457a0e2b68c8cd9170fa5c42dcad20e2625f890a822548c8a547c2fc8388ba9e43c458991d6b29d21862cc539270c3584488ef10e2bc45ceb15d4643bd4b0b153c1ed0715a40cd9)
(br 167
(k 8 25 0xbb2c629c759471ce13f2eccd08f95e51899a0e44c8b8ef1332ba4d85b96607a17e428cd20cc388b23c758a52325644383a48c91f184bb2564cc899071de266538c395e15e488d108f2cc2dc7f15f30e6d8830eb1a26c8999472824c49a8db0eb1b644c688ef2ec595196652715f17e2ba929352764cc41899116266518839b642c6ca0614641c51c7793617673864a824ec9a85f8fa2064398727e19a12a6498749c45c938c51de3f86685199221c910e91252c4b30c926445c738af20d1512522a5548c95b1272b22fd472764d43ac668c515e2c4749592d251828cb70b72bcb696526a3448f94d10629c73a661334942cd2736d0f)
(br 178
(k 9 24 0x20e05f2fea88c32aa47cc8a5650c5553f0c344c2ec759a22662a2939152c6ae84ad333a44cc5352b17644ca394324e8b8a892b5642566493f2fc4cc939131d622ea59434641ac334d30eb2dc464bb0bf3446d85b8bf30c44c7b1462ba4cc5689115e5846891e2868185f8e9192454a74c44cc8f8cd27e878b08bf545071195b4cf95f21e2beb99b12ba19a8f8b0a7e266c889992b5fc4cd7912745cad85752750c51cd112b2d244c345072c23648b88b91f3a54d07d29aaa86492723e52c51893a2619295899a322266c861ac69a84fc489571a25cd1f286266455171695644cd9111761c36ceb2aa2e681832533464245270c916e6ca62188668b129a5544595922e36c45d2b1a2314538879861d6bf96312744c51cbf8a74c439cbb1332b24d49f91716d3342b28b8578970fe5290334e1f4628589863446488ba8e61c758a314e9885da2619a8797e13345c2d88b1462ec7598711744c4c8db1a658ca595121629c73873a4e24e8390f23c1b)
(k 9 26 0x3aca68c308d344364749622dab48a193f44c574990c346450410d335641d28f88fa7e0a55e499a4e5553114d31456495858a662c2d494129a0fa8f83454d3342b43aa6218a46a4a24e4649093117642c43d694d4ddab22867589f91541c8194d1434d4898ad93539c49c619de24a6894b28227e2b65ba2e19a7486c95b4643145786d96e9885189395e34c5b90726a52c2b64798a36c431431de1de3a4478ad4948c89fa0e4d451a8e1d610f32458a2a44c6897e0f636c938e71462dc668d347c45c938a51b627e83856a8e3145186c95e4d42bd131151d2314bf0a3a4e534ef12526a8c8938ad8a515a364819271de3ad171462cc56d1311636d3106c2325991342c2fc44cef1860be73864a2e17e0d24d8b72c22b8778f60eb2fc618c50f62cc479132160d84ba6a23e44c93818a2e30c8c8ad1425787794622c4397605f87d25c8ca3e28c8995730e23e8a88990742c6188b10e9d82d257c6d97e16e4d862344a380d94741c41d631072b64d4a8a1e1069d85da3220e56c8c8bb39c41d274cd7b)))))
(br 176
(br 108
(k 8 30 0x9f8a08d644d2b1462944694311748485895ada22c538ad21e58c628b312b30c504b690f14aa78cf09f3bc4953b09f4c54b15f27620e90883a7e1927789099e43c1e4a38eb2aa98834c38a62b292e0a5a6287a320991d64b90f4d444c2cd2b24413e4ac3c8912be4c4b88a72ae1866781ea2ea584ca7e484c9a6629610e5b8c31223a4328250ef0cc20842d7b27e574958ef1220a6749ad2da29430d9d2ca4c93526210e3a830c9123441cc908f1c41021e8870823249aa420e230c468832be42c678ef44c26c4c4c314a21c295211596cc7592515a4d48987d1e43bcab88390e20e44c5304e0ca7488d1920a63c8c9a4a0e209d3107123c97141226324be8871d2226b2a320778f2a393f2a2464989910993a44391307d574b69172820c371d350cf15e264388ad192314538b75947f16516a3249549c5049d92b20e3bc205271d24644687526a28c1d53112726c30cc914b2b503)
(br 116
(k 8 29 0x53a1e2dd311d63c8c932a5b45094b0fa205171772864fc59aba2aa9d8cf14a29e668bb2b2534899071165445a90b13219e2b68b95121644ca688b0cb3ac908b54ac4ac81a821768c832443c2955d2342348117633c3d96929619aa0a622967585aa0e0bb4c4b194f4644c84fd65544858a6ab22be9082fd311462b4628bb2d2714ca8cf20e42cac8989028a8ada769985785396d50c338bb2424cc52d3b23211a25685a9a2be2654115d29e484bd85ba16648a694a14d2dd1710b554574aa93129a11ad3865a2e44c8c94119e3bd4708ba9a555591332d527)
(br 100
(k 8 22 0x242464a692b2624fc898ef10b55433435af26053108b49c4acc31754d42fd9f306624aa89892746425693a162562fcdb2261b64fc93893a265d836d2720e244c559449c5f94117642c48a4a17e26698a2e00549c998c321e5382fcaf94b15ca8898aca51c838cca8220e7591913f44c5945d88ca8e5052712745c262bc96924a5dc8c98943c234ef0a199a5d48994b18a20d0b53c19e8992b20e1769089094e176858a198640c358a5a2e1222bd3312b24a1fcc09311365a49995f30640c5d86b1866285290613130c528eb15e4850f07f03f3123029895e6d84cc87a622667592127e0ae679132fccb)
(k 9 29 0x12509f15d49c838614cc6d88705129a678cd0fa17e528928cf1b621c4f94d2b45b892b12147266bc8a31b64ad350912cc1663d94221e49c30c5b87d15a6252b42c344758a1986334438410fa294bb1792be22e8799915919a1f4a69991862949590f2fa6790b296b281d461af23acb499909108d30ca3a4a41c9582cc916544c44509114f5e4779994d43087d17d145151312ca18627c6d91721e5954d2ba4d4ca9690821f45291555415d544cc87926a40d272ea56c1e53313528cb4883829d4b49c3593f1665a4ae9170f2181565551de24e9aa5624e1272a2bc8d110623caca0e6682a2aea4e6043c8a32da5d4859712b653cb4a760cd21e7586294636c315812aa27eb1849cdb2e256c539350c34cca3862a9e19e5181e88311e33c2499a42c7d1072b62f267a76122778a391545c2b69d88aa824aca38879956642cc752aa0eac08cd56525264135594a590b3525452715a5a4aa93b10b4942b53120e55c458a31272ec2ccaf17e2167591744c0fa6893522a5a45288113e908a58286b2a4e4cc9394b264838ef0ea2bc438bca762cc91564b48a58e266430892aa26045656d14f0be33c1e49115e28c9da5610b21c518493322dc4ba820a35f48110f4c42963c92a16527cbf0a5a6651cbb8b7136494a896310e0ea5f97d14653c8585053312a2fceb5742fc75840c9932258ca189730d3514312752c98a262ed19))))
(br 102
(k 7 29 0x264958b6b521795b48b8af1662b54f1a2132142a6ab20e7564d38a6a0ece88a93e19242c62a260b2c882048b132748a894d48c20c3b97329e2b4992262c88d062244ad9a10c2124588711926a445579302624749911a245d65049d4f5e4618b31a22c48595b256604489172465a4644e957453cbc93317949d4102995b14f5e5332161f4ba8c93125c44c895ad2244b29152263a479)
(br 62
(k 8 29 0x22e3029f9432ae5d4b895116e29d5d29e664a899d3529383ba665b44fc898c322e56499aca6c8950539228c88194f27651851913214308db0b70b749ce91252ec0b248a2a0ef30c4f9651e444c619a224e564618eb226184ab8712e25b4a8a420758a21dc4d8d31de39c89893986344d917645c8a92b55433ca126a16e36493819e83a4e22a959962443bcaa925146364c30eb48c49c9596624a41c75a6a2be4fc838db4cc27e27c3f88f1b67590712e5645788719e28c778ee14330c5993521e3ac57a321152dc6793314636d4f09399e898599a21ce0ce4384398644c698a33149912104126a658aa92a01456c9090b164689790af53c52d510d615e6d84955d3a45449a9792661e43595d17636d6513324a8c8aa92526a1d2858c344cc9)
(br 72
(k 8 28 0x4783ca9a544a08cf2da2bc9a88a8ab98643c5793214e64822a95ab2778324af1dea784cd033643247588b16a508928eb5e41d6b68c22b2544e90db19e3a469a461254fc9990b28643c494ef4ec21e39c8ba4a29a45d591433bca89231423a4af95729e5049daba0c22b26193b1de4d4baa321d61d630a2627c5a93f1ce28457ab22b45e587192266819831de684a78b104555929a929d21435646497b16a4fca7b12296858db0a7af25d4998b15443656d0a7af24cc509752a2325351512b2b282b80393502b0d60ee4faf23f857992898a18d95042829592a3322663655d2763148992546527)
(k 9 28 0x29c4d89926a144cc8e722e594908d12161e453cd916924a619231512ca0e94850b44c4fc1aca1a0e454959232a21b2cc8aaa2e2cc544e93ac3648a98324e6449192118642c56d13141594364ef12b10e30c899231624c8365652fe5dcab90f2463bcad9032e25049d96929a48450aa23024ac8a93b21e50c91951554504a18a0a42748484d915556cd895716230c3ac5897350cd2890a82266a8857a2a2425053b0c91d6454c58a11a24ec909551815052b13318a144a888d121364bca9a18a29a454538a31864ccc92264d86cb1229e0ac8aad22f645c485413a41a2438af48c2d5b40c528c604e9104999272268c88a8d31764948b834d253ac3acd10bca4e45cc31250bb53d330aaa16266ad9650a1454a88c54ac24e9991327e45cb28c522a544a086526c24a618b125653c898bb2aa6a4408a118a26c490289862c85d8cf1b23144d95e06d49c5d8a113644cb294d0b23ac1b42c8a1494e913b2662051922a578bb29e574c69832ca36462895a8658c879570b9a2a50443a462569f81e5153bca68958879d68582d461a56a889592526c344a0a322a22ec6c95d2324951312521624a678599b2132a89a90653141ac4395512a2ec3c90b1648c84c9d29388588722a26c7394115e1b2618cf2da6a4a88490751652106b068b5e2ec578950c33645893f20636c9586caf615e4d85db2a31543276285331041b25a8a78939365888b22e29c33cb313b2dc1ce93913314364d11134644943a8cb18a2545391724257825caf0822c468881264314578d91441e4898a093b49449cbb22e34449465a4246432d2b3ac40c32d2722a33c628bb0d1465330b559)))))))
(br 71
(br 183
(br 117
(k 8 24 0xb527e595432dca7892a9656450d491b628c5788f97e39c32d1311548c3446188aa4658844c8fa4aad85ba162424985ba2e24a53822e90a7e494b694f13f47c9197606d9768388392e20e8b94f10752c16e939a624ca4893a1624245ce714348c5f88382b9a639c5f95b12e09f235171211514fc8b92721c91a3ea08a08aca4e8c86c830ce72e634c6d8650533345554f2da1a6ae91347ca5857a322325b86188f9625f83e8cd2da26c438c313e5248c88fa865acac89f89f56ca991722653ccd97623e2be8ba461ce45cbda2a9c85b89398623e7386199a1961d8b10a745c2c4bb1173a457caf0c654ca58d311f2fc6d93f05f9621d22fcb70af3242fc319061626686c9360d6a58930b745c9f8bb41d33)
(br 137
(k 8 28 0x15d19630cbd92129a13eb5a4e494b4892b0e15e4197117e0bb16a9c8e90af26492a4621c8b95f2162e645caa8bf0bb48c4885d99636449d6b12527249d4312742cb4a8e1234e55b1391430ef2ec26c7395e2b48395f49cad9631b642d531431768f83652719641cae89f19e24c4195b1b628e5d90b53c24e5d8618908d2679391262be919431233148f85d93e0972ecef09761c26c6b0aaabead893a1622e6d88b9390cf194a79735ec418bd97e12e0364d8870c64e44985d97e36d074fc49c4194330e58c57857abe25c739231d23246d8bf2c224cac90b464484a38cf0974fc8c85a98a19d4b0b10fa30ca30bb2a236ca795b13e2bc778c32a60f2162579ce1868b82bce717a30c659b220e594679871869f841cbb13627ca893930e32c619175cc4650b16b0579b2544a793f5ec4f8db20c5ec5d97e2462ec579461b256c5689f16230c5f93f12642c1accf52d2d)
(k 9 26 0x4fc8f91722c7487b1b62ecb18839ce47c4b95e2f6a492312323e36c5d95329a52ca48cf12e6555115534caf8a79071b648d430a191f494a8a4233a1fc8fa1e23e45d190e923e41c6790f5b430ca509b1062fc8c95917634c908d12469c82e65da9e23e9095925a244518cf11f2be9994b1472fc69826cb725a87899ac227ea48a092e08aa3e2fca392109743cb7246a18a791f1367384e4af15a2fca989b21e21e998d32c261ca189729633ca392d5b44e48b94f2425ac488909a24fc264688491469683155917658ca4a4a286878454af13643cae8812b22b4528b116e2ec4e52323e13652c5d99e53d3341ccd0aaa3e33d0b0ad1361ec679772da58445d412b64e4a491f27e77822d4f0b124a4d8d12c20f25a80bd41d591fcbb13e1f4438439a62b426cb70bb32c32ca70cb19e26c5d8d946426d430bb47c1432c48b1de1ec538833223644c8bd07646457cbb10e1b2658d32bc2f44a84d9632d62bc4b87b17647c998a72c48584395a32cc318b14e2144b8b51b22bc998872d65ec8c8bd1a61ec5689b0d932ca503297347c838a19232fe43cc59471a25cc9b10e42c23eaa92a2f641d6d08b29c42d1514a14a7389299e1622d46891f0972ec918d914723e7383f96133c8a9de16e3bc22cc361c2b24d8a532d2111f0bb2b42656b2461224cc8788353c3242f15d4e4176594ae89122a8faf61163296106532c2642ecb11a6184a794734410215c658fe27c5b8ad11a3141fc9926c53d5916b1a63165b97b15e2ed0708391615abd91714a19633c9b1eccd066a3e5248b93321629c47d5315f2a2254b098f2aa0ec8b9962a68a92317353c2dc9288389099a5d84b90726c21c4d99653c91a7e0bea4a42cb0a7e2aa8398b2e648ca78a723e0ce87b3a14d41cb68651362c4a78a74b4133575412a28c82ec5cc9b3564ccb58662d6464d309e1a6218bd8f6196c38af03b57c5cc9724642d473a527)))
(br 169
(br 147
(k 9 24 0xc53a46c8a72b20ef2ea2f4bd98b19a92a8e4c428e749b147c56466a4213614d3315950c294669920bb0f4988eb2ea1b214caf16650c9690b20e898e7943296a48618d91de334790ae8a6484c89332ea524a78d129a2269695514a9c85085d8c53243149921620e69865166136488a515a176618aaa7212e2bc8a9211762b4d91a417653caf0ca14753cb29152dc4f88308b1766185b8d60bb2bcef08b15a698b29253441a63ac6b41c2ec15d4f2cc2965788b0c33ac5d93929d870eb0b714c618971222943145d99a0a64f91705343c2ec2c45d8a6578598af44c43c6695a0e9454a38d918629ca58a1ae625c879332162b4a4ac223e0af14c58887216a78910d61ec568eb14ac281ecc318a1acef11f0cd2ec2ecef34436430ceb19a328358c541c9522ca78532a229c999151b225c47c758d92ccb588f8d628477859936242564c29af31626ca19ce28e4cc6285b14e3ac7b032a3e30c30c7b1de39caf15942c16e4b8589872bc538b99de30cbb0af1de2ecaf91f29e2b44b8eb16642d130af19a838fe0f62bc2bcbb162162a18cd0c539c9990b1d630d030d90e751c3586497667c5e4929d20f2ac9b114b43c364a394320e4e4a714b3ac53c53c69ab29985e8c91b217a3255d1fc4cd7514147d19)
(k 9 29 0x21ea394931e314a08a729e57ca593f2c617e39d3330e27e25cc38a32a250cae8d321ead8a78a7a2e61c9f94312e5e46c9512c681a4a282454b995f28643c909511a625cae8d147c50d070a794d1b251ca5a7e34caf951136484acb02292b689694a2b245c16258d334940d2b6a9a2dc5b1462ec4590330661cbc96d1ce51c6491753c56490915302634c897d2c2534b691f50c40ca8915322604c697d2ea52cb196d23ec4856d332ee53ca59732be61cbe87517621c4ba922c623e9f9332ba22eaca821322ec5445da7e7488b9072b651c47d4f2b25cca19872c252d6513317650c599611a65445f9652da142264458851461d4b298a9699a25a4cca18db17e2ec83861a3e8c892896a1e47cef1190af53d392161870ef2f47491f2ec2d25d97351c4c8830d627c6189f96636c24a5fa0e23e458e714752c58ca32168989688592d24252d0f0d945ca093327e12e5f8648c0a7e27e9988a97e5b4454cd0d953c2bd1313950c518d11b61a653a0e2da464a79767582da7393f28e57c53ab61926d8970f622c0d147c6ca7e57cb694d2ba29cac9192ec598d883da6636cacac61ce9689b27225a898739d62bec394b0e740c2fc5ba8613e2fc0c25886d26c2dca123227e4cc3296d0bb4b4a69a21626289109736426d6b0eb29c738a794717a1366285912a50c5391f2662665f8912c22b48c8d92bc3ac9f9192ba2144fc973a429eb294722c2726285897629e738eb1861d2a69191b229cb1a068b822ab1a2e4fc6891f3bd31))
(br 36
(k 9 26 0x12d20e18644c628fa13257861b2a27ea48cd28e142908bf07d3440cd4953f22e51c909133241b23252d50c50ca087f17640c468a1216544a694928eb68968cd22651ca090b1427489f9253bc20e1928b8cf1a643d2d2a2154818bb29251ca0a3211720e29c508d117e13c5194f1de968cd19e51ca50578cd94f2ec5a8bf17a8397f2be1d2878a50d329c41d1711917e19a8798620e4b49299e9985285d8bf4cc5750f0e940c8a88110f1926685299e296898a14c499ad627c6195522e57c9f92d2825945945a9323bc1f5472621321ad1908d44c31559119099664811212922683344d1e42f44ca2a2625342d53322a284a09d21a61a65d9132068580fa579923144649b1d6564618990eb69409e579a552c2548709b3bc418858c32940f4d30a50a544c358950655647496a132234909591760c82d5130c227c4d8871133249087914c2548c90b0fe2345285318a2a86192540c294594c94c4d906113114a6c83ea422846694934527)
(k 9 31 0x29d254cc6295913eba8bb07b454b68baa062b2688538c543c49c9f87b28e2bc528c93a4334748c921eb283a531554a6951093a4a28d4912726428cd90b2a628c8668bf29e344748972d224e8b90322a2ec4c4d90cb16eb98b32b6a0898a5a24a8584cc74aea4546d8bb17e51c204cd0cd1e449cd11b22648b92d41c49c8b98512666cb595f14a56c878bb29a5448592d27e778ba92516e29c494ef2da66c4fd171a2324b294d1755546c89f92722e504538d1175364a6a622ec5d50b1272a251c85a324b4879862320d95d525262454668970d349c598bf21e2ea8592d0c22eceb085aea27ea38bf29a4644992d15e2ec6c91710b3ad1328621e2fc8596d1d246441c2bd332e6524928d329627e5f89fa1e454eb10729445c968db17ea1828464a5a2fd1312e14f4cd470c33bc4fccf048a9636443c97206184408bd0bd1e46887497626643cbf14733c1e42fa2a0e94fd1306117a50a6217a1e42f4899b217a17a2d4d90ea184990bd454364d10439326283c94214e648144cb12e3245288d25432c6189b2bc2045e85e913364bb15d18954451cc329a42c32d330a3996bb86c9a9504e949c67083aea42c8a90f0aa2ecb68eb19a534a59332864b521))))
(br 145
(k 0 0 0x0)
(br 176
(br 108
(k 8 22 0xa6a4e2b25a841d272ec2952126a4544ad171412768c94e32c4b9270b71fc2e85e94622a53c9a88d22e1d29097620e4a8d106b2865a841cb517c32c5da3275816e75a0e5b48a93512a26c8ca1e07f24275a4a14b49c2dce924a28c699de1072d48589f07d46428c990bb3a449d4f1de4385a85649da5a529353062869083593b2f45651509b49434c4589516a958a32eaaa833c4397622c33c4194a1ec8b89916a54d1309911a2f449cbb31432c5292212732c9f83fa5613ec583eaaa0fe27c8ba860e949c265251514ac34d8b0ee16ccf12712a4fc5e8a30cf29c9b04b8bb31628ccf44c5bc628a71364ac45c9f1762f8a591943cc3)
(br 116
(k 8 26 0x2ecc32ba52848a661fca091705faf2538a1b2209aa789313608b14abc99922e5083e8da1942943f91a17449c6182694e12d134ef07789aad94127e45ca394f1b622c3695a1b630c950a995a24449c4b98627e5f8a313551c8389994221654c8e8bf122a79550b71868b85694e3bd1509a96e26a244ad2325048995514a32c991271411866786790615c5d9130ce45c2b4bf20e3bc8e8870aa1f424c8d05d0cd22aa786725430ca70b732c458971849a88729e41c6d87f0bf564418932564c44d87b27e16c4c922334a08b712a5344583faaa13316c5381f2ecc515f12733c8995b22e14a7790708b53c9f8bf0cf28cbd)
(k 9 29 0xca9251a61944691d17e50c2d4284a710b294898ea4c4244ad17a30c6685093314e13c818bf1863344684890b2b44d09117e664228d316e21c27ccd454262474928a1116bc90b0ea2945b86a18428e5a8a38c30cf2d46691d216bc85089a29ab485195a6885290b5541b6494750ef2568a877a9e4fc14b1b6c5b321f49f8cd544da830cb524e26c5e8a712a334c515106b3bc6d89f22a4d59d15955442c49ccf14f3bd790cb26628c53d4b19a24c678a543c1ac5651525a5a4504db19a4d44fa8609b22a2545187d3521a636839332184335510cb22c6296e24c53827ccd36c4b89111523a5e86796a838938a8af289932186628b515318ab18ef12e28c3f9472fa5d4b6830cc54944945b04f98a2544b4ad1465b4cf18d5043d922262498b705a9591b622ca72ea4c4314bf12e3bc518b74748985a8bf3ac146488cf42c13422c612b2614b687f2a61ecba91d0d342c9894a2c62622d877a16314bd02fcad244529751d642c5b8bd18a64489a6a13e14eb18950da26c7588b22625c178450e221c5b8a521628c7d4640939a24a8c30ba1a25a8bd22a2b4699690a119e669191e40e426ca119a518679b60c42b58124212a3084a97e21c52833cd10c222c8b8ef24236c3b8bf14e454518b514a21c7504d9a234c8a8cd0ea2fc6d8c317a21c468a50c22487d2a2314bb)))
(br 79
(k 9 25 0x3043048b9361761766097e16e5084d9b61428a87392222e4c4d30bb30c1766284198234c618db1221ded58a5ade2fc3143e88ba6234d3315b15b3151356447c698c12b62fc7394b2be998bb29a988ad91f5bc2848fb6a22c30469a16182335150bf14e488b50b709b304778a711f2fc8a83bcc12ec334a10a716a3bcd35e42ec4c4a730c792a210b3344b87f2964ec77841d0b3ac3e8872262d4488a30db29c14c2d915266194c31132b4699320690c536c5f8c35a47104c53312542c1e46b1870641ad9912517cc08ccade21caa8c356427e8f8a6a4e52c2a90f1432962fca68eb574b6866a825544cd595e44d44953131a42c0c94129a52c969552dab48a50fa6885b8c507539c2dcd11a618a618a31de1b68f91304898a3acbf1171ce49c8f87d14a5da321765049097f18a12a9f8bf33223e6353111f45c47c47c8c8ef2ecc31073ac4fc8ba0652c44d2d042976334488be96214e8e9070fa2645085895a8a9d20c56643a51f0e941c8b8929a221e4385d9de1a22ecb111f28c1ac4d92a1de344e708734c3d89992d4642947788352cd9)
(br 167
(k 8 28 0x5e94e1b4999870bb57c2f8ad1a25d46085396220c8790713231449c8e9161627593543c4a84da1656c9593f0c64ccaf91f22a09b43ca31172ec43cef10714a7387388b5d42b25d8be1364196e2b24880f25d8752164cc8396e43c4888b2562842ed1f10628ccd04d88b0753ac5088508536422ce908328c474ef0ef22e4cc178a323e13cbb2dc3f81424d8831d247c6296e1fc4890f1162f8b644c22c668bb1623ac4d91330e6d8738739762b45a90f14e2dc294cd09b20c20c870bb47c2ed1310f4ec958539b60e726c9f9d616e2ec16d1f28cbf)
(br 90
(k 7 16 0x4a92a6294a488f25891922622c568a10b128c2c4970fa2b27588392b2322b4488e70a63ac89a160d3464494b11ce2f4629a91421f4a703c9425d8439192aa254248588b75e44b93312d2943e9a211d23e2641fcc324e5b87782e9864b8529270f6255071ce1061ad131073acd9)
(k 9 38 0x3ac938628a5364519332620863652b0c514e8383f8a714a8f88f9b61463a4bf0e744c1866c8b117e4b81366c96e3342f8d10da2443087b18616e3f843cc3182286c89031d61d2698118e92fcd49330bf47c5451314341c30d5505fa2a4ec898eb20649c99a621d223e5f8e20d3364d12c43a48f85b9822443e87b0ae6d82447f1361625b8591d25684d83654330ce710f1de50820d1f17e5185b81b31430c8b069a0e28c7786318a1ec458d123244d0b5ec2fc6d8c315a1363f8d90a63141f44d8bf26645c7384cc9b3643a4ad13f1ac1d426cc529c1ac6284d9b22fc538fe1887794217e3bcd11165d88701623f87d3521c46886110e49c999862f48c8c526c262758a38c51311fc21cd914758c9d85f242618aaabe2f4a71171ce2b23148593b0b2778a319a21cbb077976898aa92d2325685389741c22a4cd7910e124d48d10fa1822c93517a1c48c8c52fc1f429c6c8b1127474ac98617e3484a90e44c2c4cd0a72b42f50b0ad1a23bc5f9761322343e98a1a649c859171ce4db2222a47c839b60bb26cc292b20e1c4a88751150c31e4694350d297e7490b23e544b12660fe4584b9061f40fe588c13141a4950bb1ce2484d8ad1225e8458b22a26d86d8c321c17e619462b22c4d10519066c861a321ce41c990c311d43c9589da5a4cc17e759ce256a5896ae22869a887a8e1435651713347c2969291d25a2f49aa6218650c9daaa17645d6329da72f23049d85526656c899512c48591f1d622e6684b90622c2fd0f20e26a73858b2223ed48d30e228668812e389627487d0739621f44187f15a4682fc5f3143a49506936c2fcbd09b1242fc590911364381d4bf28c42d190ef36430c995ec5d)))))))))))))
(br 138
(br 125
(br 115
(k 9 30 0xb18af504a588d15a4cc8591312751c918cd1262dc6582bc9897a4cc5d8ad16e3346295113113e60840840ab2364890d92342b5790af5255306196223c28cd91941d46ca720e24c56506c96224c598c519619c9c8c127e1fc938a3176548478cd2842de14e4b91e5449f8a32724c8cd2a4c118a544b10812ec3057d11253c2829390e12a45d2109711e2dca789f0fa2a44897a1623357113124227ca78d90fa2f5330c319c42ca3045c8908a588a310e334af0988a32424f4438bb1962dc3ea82334348891d4254214d9112b285d8af28430c6686c8fe2bc3e8579364c8266608b310e26c90931196ac8a38ea19c5b84ca822ed39066a8e5f4859171324945c52116e4684e42bd3158c9686712653c51ca33268995615618a15e5e9b29a80c349c859390b326ca9ade22657826d272428b85312752c988a7a6641c8f0b316c45c5f08711730cbb0ee4ac30d3f32430c62931146284448991264d42be5d87b11e48c9a89912628cc91315dc3e82c4bb2a44fc9897a1865389893d30448d6d08ba629c94b0c115255ccd0c90fe49c9c88f1525b8558649763385e86c9868982053125d1b0af05647f4f4969330c62cc4f92b26244c918449026644ad5127652c46caca926098f2fe15ea78ef23e1951d0b12da284be88726a544c08cd2a6644a789f0852243c8349522ac8d9651322443e93a27e2425642c53107f44c565b133a1854fc89b2693861aa61769295b0b748c5652b1274ec4c54f12719c49d1d2d20b72c425cc152c998a591315214b3bcb116e6341fd2715a24e5d89fa4262444c9889da4e0ca6c85731a53c5698222645d250aca9e264988c914e2744793515a9995e1272c454d471de4ac9f91d06752c99a3604f982a7947136274478c914730c8d88728d29)
(br 119
(br 148
(k 8 25 0x968304174918fe4d54913a29c42a4e25a4398112e0938d2a489714e2b44e8a9146214909a625a8e80f2438a313623c4b89d0fe27c5d92d1522b4d324c304618b913e25c958a314e24d310c51868998a4fc959692de52ca09430ab1749986990f45c9385ca6a2ec49c4ea420fe918539462424b8389661629882c55931a4c4be87d1722345645ca422ac968a33044c44ba26162304c32bc29e93827cb11522cc958ac9264d4af0872b434c990b9127246a79252564e49b1462864d5130b31492e4a989aa1e26c5692b24a4b821cb922630455a8e17228e4d94e24a25cb093514e234958c14c4d90588c153c54862a3a4c44b8b923651cb7)
(k 9 29 0x2a62f45188918a5f43e94b2de1368982f56116629c3e8812262c22252715a2dc8f10e1626682bcd92643055105e9b2a48478cd3a41e4204e90af2a60ba989626444f8b09126185c5314e44f44996f0ce4ac519270d2244438a713e21455cc31a65cc4c51f1422f4a89414749184fc5d8c31224c5613022f4a89414d41622dc8f8a498655c538595bc3c8891d234c8e8d91829089c869282564a095127a2145197a30c44893917282608952bc44c7d1225e4858618d90f623c3085912a1f4928a910a4b49c8a717a598a10b13144e46192513e29c8b897256604478c52162cc9910e27e4c43152b1824b4919d21762f4244c31669a87496e1622eca894124625c938a947444c564bb11a2044a8ad2c23a44993114215a9a91d1462dd212ac3043a4a49390b134ccd0cd2dc4c89c8fa1825e83e9b217a24c910b748c17666a6a1b21668e90e8d82ec518b30e925cb124614e9a82ed3527c27d9d0ac96262825cd312255ca093212e5588518b29e18c5389f0ce23c4389b15658c548852dc27cc30a09862b4958932262cc5883d2462dc98a3e02693e45cab84b15625cd911e24c2c8a914e1463687d15334c568850cd26419cbb0893141d4438a30da47c9895313e2145596e578989412b244c364531752c49185190a10a248892fa2645697a16e204314b10a32bc4c862a262628f843899524314bb0b127c524ab0e930c524ac9132f410e8f92b21650ca492754427c5588723ea09230b710e1625794913e2ac428a118690a3a1465044291f304b90a7a6a3a49d))
(br 131
(k 9 26 0x8f1825445195e25c3f88e9562044e92712748447d4116360423d2d11d242878608748a703721cc908158424e5588123e8e8b091a15e5886488d23a2dc3492d16257c8f99a2824f4a789e9d2242ad92525a51c45d390af4cc2bcb914112619d1f62c1626694f2164b45052713e5844691e5d824cb91612ec5897a18f2bc4b887b022f4a091f54c0da6494117aa48588950fe47ca38650ba24c5387d25a4e4b28af27a2345e9b224e23ca996529229e5789089f93311c11d3504749c15e8e8e96744d54f12154453cada820f221ca79511492c4890bd282b29721623a45099a23a4685b91d23e524b28b91622bc9a8bd2824c82e458ab253c485411523a42bcd9099474b08950fe23539089274d31220c12e454ce913d43c9c9350a32645685c962146524ab12d33427c6692e23a5e8539273243242acb923c3349d36c27418c6d9722ae939491b225d3b0ac8af48426c4742298f2bc5c88ea4212ea485b9b6126538a097a23a8798217a9a88712115e6683f87713e21cc5141172548938bb08b976668db29624c5193b18229c879923020db504c124449c9d8a0972172a998f21645c649b27189094117a15e6489129219454947276364cb)
(br 135
(br 148
(k 9 29 0x2969893665cc39513062e4b7a4e1b69d91311e29cbe9352d2574a98719b251c3a4589a61a6438588b930c5549890215a30cb711d1211729d91356c3144e8ad0ad2bc2244745793253c4693f08d4c45698215e24c750c14842bcd328e15e1266d8b718a5c83a8b3152438ac88ea5a4c4810cb44c4b46598618644c9a8ad172204a38a91a6314748619966cac232453c988c52e65ecae9612e229e43857857ab69f8578fe29e2f8858d323c2bd3513b162a48a49362926185c94913630d55069aa65383046593e36d331772ca162292609335649693508915a2926da7645d2713b44d931272662dcad94f0db20c478e31862344d89303f96e52cc196f21624e7196615e9f8618e3196305770b316e1822bc8988110e6d89336e56cbb95325c69c16e239665386d92d04729ca302dc9b12629cc11d2224468cb13a2b430c8f15256c8988709b32444c619463189a94f45d7f1170b11a6544548c5146a389f1962bc308b70ba1a62e4db0e21369984ba2620525)
(k 9 27 0x28cdb2fa53c52c578a338c24c6511a2042bc5e8a330c36d530fe1923b85c8af28415e6490e192b785c96206730c578a30ee45c7191329e126599650db4c4508ad23c16c6185c9823149f11723c8595723a4ec4c48123e1dc4996251c5648e9822b42a6a19c6162509352ca4b82e4579822246192d292174b288f11a315610890db2c49d1492fa65824c4397223c4e9652de698b088e95729e8e93b10a62d310ad2f49991f135574929552e46585d0b92c44849d11a27a6485c8db1624843b95504218ca9aa227a6749891e594b708f11d13e234478bd13538d311123146586d8b90d65549f9492ca51c6493b0ca54cc113a2c4a90c32a22bc990c911e24ca39712d22bcb084a89e95b2f44c971127584508409824fc23d2d12614e5c5350c32bc9989292127e4d457992ac89a90b2cc30d65059ab2a78b0a6226a24c2bca712e2641fc648a12b62e49f8a92a63142da2e26a85857a9e7182e460ab29d82e85896623d1314732cd91a65b87d0ce1e42e49310a24411e649b61fc2de4999a192448a30ee1a65389713e2b46c85c98a0b92dcc10b9276474b31492624748d0669313249d09d13136d6509d32c5f40872dca5933172409971a62848994915e2cd1d1b232cb289d584e9))
(br 139
(br 87
(k 8 31 0x324648b72729094b15a1944c8a914267cab8acad224419664a82b796525a3046c92b13f1571574fc6ca7a1413355b1934ac30c469d2559430d92b2b08584b785b0ae0bc5395749cbd0b196124e5cccc88d2ad310b70b715a615632ca2645e94318a2626996d54c2c45bcc91632ecb68e915f262a994309d1564e4b8afa2824c8989a65854f04fcb19d233495956156938d308d2eca58db0e9484174bd14b665351631216bc489971625bc6952b24e8e8485951395a44849292b0866244856d2ca5544853115a3a46906d1761e890a8216e2f55b1413142ec55cdb2ac3242258729ec685eac21626c86493206e608912e42725886c8c53a436898ad218ac085893a1966d8b4b622d227e98b3e2d22b658a3a24e36cab0b118a36c6497216e49c9a8c5132112c087d12536cc696110aac8938d916e15c5c98207530c9399133a26cd48b72aa5bcc78ad48529)
(k 9 38 0x9389f2826c8951322b458869086618bd0bb0551fc9f91e176968a90da08130c5b0bd0bd27c3693515216c7d09f03f9b22b4648b111e6190e274498364bb2e45084f8c509f2426189d1262f45c9a60c534c5f098aa68f85c8ab0bb49d4f04a9311725d8c108616cb792727a718608e927a2c45e91f24210e508b91c68e8428a91823245e8930b62e447a9623a2e417a6c8b929623cc309b3244f4ab0a738d6912723e214628a12721765588d2ea2a44d8b90be24c4c8e917a2c4a5aae14e1b44e8c92d2484ab8ad15247c5d99636c21449cc310e604508b90b934c4f8619961214749325a1725e84c4d32425bc648e347c0be93a961764784f8609652422f496a4e4d96e0710b621c4c4b79922c46d94f49c910b10c324e4d45b91d1fc4397f29e1d23e8719222e424d4b05babe6993f46c1923f8d31724846599a1220fa4f82c4cf8ab1a652c5d83f26a17cd90ee12a4f85f48f2f44e98617630c870a918255c488ab32c6bc4796f0be51cb909097a4ac8e9290ee4d8498b12820feb799a132484948a91622ec38cb91a62864d9711753344a5411b62b2aa91b1292829285e89315636c488cb18698a7e14127e2ec4a93d15213a748914c4505212de32c7184c93f30430cd947c97))
(br 143
(k 9 28 0x64aa654cb72562ecb930e16e3387f0c3b36242649b125a4e4a0986186b68cb0bda825982dca0a36938938d336c9f8988ee102274504b71a64fd710bb242284748cb0a934c6c846cb72ca36cb98890ee6493f14619c8f12b1622cc6189aac65c43b93f25c484a79492aa4949c85d12636c968d32664fc4688f2e21724cd4127c2624cd5317248809d49c7f23634c6ca825c42c5635bc49c6195312e2442e4a319a364e316348c282718b10d34fcb882e4b754c2dcc928e1dc28c874ec1c64acb90d21dc8d88f29e14e588db27a244bd09744c17b2dca49270b74ac449722a65d836cb7132718588e31fc3a5812268e8cc84ec959922dc2e8b112e27d6f14f1122f413aab9921742dca09650d369c8f09d29d5305b9623a4488892723046c8b91941c48992111a4f432887146174748994d461c4f895ade4fc93095b16918282a993b2464e4b18a3304438a12424d42f4909b2718898cd10e69c518989c63a49193d30a5c4a496f112264c0939474af)
(k 9 25 0x12e23c4e8b119210e30c9693b4a42a42ec9b27c4c46495617a27cb90bd2be2be3fa7a0fe2ad2b0d90c11473647f07d2a43658f0ae57c26c9d09d24436c4753d13a2643e8a11625586d97211a1563f92917c4a44095f27a4d44e8b90ab17cbb1312542ec484c30fa584274890ca4782de4a4c32be474508771fc5e8b71722ec9d88611e4ac3b85f1b62f4488b925c6d94724a2445092d13a4d42bafe2ac9595727a52c9d8b911e4394e14e4a44892d1b248c9a93b2965046d8c519a2f450cbb1724c4339c61823a42ac4e8871c62f843a5213a58865a3a31e1f85d91e1824f8429722f54f0970b71dc2dc6c93e334348af972276959a64fc4d49f96f1911626c8484c89352cc5f464a7e0ee364bf8ad2eca1a824cc174a493e12e504db25629c13464a7626a242245591525546d88f5845045c92b0e22845496526a30c4c9611224cc5693a26a7486d8ab4741749f96123a4b49989f16650ca58911622548982ad2325a52ca193315a6d92b11d4ec749553043642e8951d24844849d14e554999492562c447a622f44b8b718aa088f15a2743889127a2245c8cd12a21c235350bd2a45084a8999824c890a562864aca494f1322451d38c1745645ca426344fcc91431a44e82e8ad48c2ec608c531a2e44e8c92c450cb70971623a44d89915a2e42d86d1a62a4649b61b6565312262429a8588ad26a48c1fcdb4cd292bc3a4988c927a2f43a51d2462dea094f0a71dcc78c79a64fd1b)))))))
(br 129
(br 141
(k 8 23 0x6188c8cd2fc4689914225c2c5490c33649f8cf1de39c4d4669173042f49b2fa12f30c4d9171ce648a78ef1b651c678e71a623e324cd0fe25d41066a9ebb8b09712fa334bf9552e63bc9595d29eb68ab89708c8c69a6245a12fc5389299223245ce718a5b44945ac66925504c48b914e4e4ef08b9263245955363c5049f9392a669c6697f2ee6d8c32ca5cca99632829795b0bf1868f83a8fe09139d930489ce198d39de11a248c89421b26782445f67c2fd3f0c33342441fd4113a2846ca2e9aa6217e314af8e926a2648c8c31ce4e46c9474ec2966c8bb19a36c5893d1ce19e53c991574bc2ec6c94929633c2485d2765f46d94e17221cbf0d930c53c73a562764b84c4a494e608a792b57c2fc608ab296174af87f14253c588d911226462861a728b82625fa2e19a778892922643f8cf5851d)
(br 92
(br 190
(k 8 21 0x11953c4cd4325e5e44d88f2465543a460ab21431b2aca4a5942bcb11693243a53f23a1363648c88f50429e74923232a8853d1724a9c89a8991412f49f8699b21b68e8629432c414e9c88f1d6508698c55446685589714e608b08a7a6a7487588732426c8e8972b630453a1e1d61d628cc913534c6095e2823648c8a319a99a0e15928c4e4d307517a598c51622b26c89a9022824d4bb1392822651d0af26a74851d5923a6183e99a77853c51caf5646096d2325949190b27632441ceb1664752b)
(br 197
(k 9 23 0x14ea19b65749295318620407d571b69793912f12e5e8e9071262649492325f8324bf2ac5746192557c3486c91921c1c457d652c447c99a4642c2a24f49a99724634c8c88faee5f92510e2cc4da820ee55cc095526458c2ac4b8d494e5f88f90e14ea49592d657c919411b22651d062a5e2fc8f04d9232bc8f88310e4cc2acbb18625c2bd5b11f1769783a9b20bd25c6d91e0d32bc50cdb0af21c8586b08717d410911364ccd484c535136a0849135192668c32b226a748a906d34c4b97e15225c218d315617e608d494e19c6c89947517029cc92ec7494b023a5e6d957136244959192663344bc668b10cd4cc4491f2564e4335632fc2825f8a314e36c2ec6691e14e498558e925c4d46497a758a08b136414621c488b11025fa3a83847cc31322a6648db2162b29289aa0e5dc50c698db1868b86d859a86978518774cc9186492f2662fc29cd33a50f040ab25844bc53a3a574aa89917a52430d3315956c30d891335ac4d899a1e46430c43a3e10e858ac85fa5e9586187509734c28c990d2296578a595b2cc15e958a32ac2cc2fc712f425d0b1071265da6a30e2ac0d84310f15c5e93348cef)
(br 176
(k 8 30 0x5d82693e989470fa3144790710e3644b86ca4a29c509025549595129232a7484ca3228234c36a724bca0853a2e34e77897146989472be3267492b20e21c5789999a36cc88892922b29c8ac8db10629c598d32d245c9905fa623bd8112b0eaa785f85f99a75850cc51666c89992b2868ca6a0b327a4fc97ab21d6988cd17e17e6d8e924a8781d54119a314a887d06322e56cb5959266124548c51063bc45d9309a97e8786196628416cd30bf2bc668a19b625e3bcab0ef4e53113933a5e462a0e1de5dd2b2922651d04d54123226c6995111e4e4751b2554748eb1734756513f1312bc4f8eb29e57caa897a5623ca38493522cc474989de272ac8a10a72b24b92509f1de36c4b8af50425c759b22721468e95912220450a0e1de54492993464bd)
(k 9 28 0x6c897a6a504aa8af9434cc06cbba5620e4f8892461b29287495e20e4bc16cbd4e44ac838bb1864945f946ac851d072862b2978b3256648ac8d9192a491f15924a3a464a1e17e8c8558539412ee564589692fc6c9470d945c42c5554134c504608b59b2325070c1141324af0bf43c2bc5f97a2564d4b30749a62cc9953c2f69a8b1a2e1366199f15e26aa788b90f2664f8a78b497ea085f8d91465049706912f5d4a09513223a4ce8ad13e58836d4123e2ec1dcef35a43ccaaee25e9ca6217e0af2745048517e6487d08ba4a64c509021322fc751410ea274568e91864e43189927c47c8b90717e5e81b94e1923650f0c918a2a4859193226047905f99229c8c88c90236429d3109745c524648693a44c45f8f215e1e50f09918a3645f89d1521e4448829a85e91715117e648a75543646d8c517e08e4b91e0e910a838791b24e43e8bd0ea48c8f92f2322a485aca758778a32664c46183b9822628b94b16650c4e53d25616953cb194329643ca494e0ef4e50712f262266778a71666c87790f1324ba3a698c32762725f90b2a252caf89897a17e6d88545c6294b2164eca388b95e20cb2992192ad8a893224a8382fd7324a9e8245312b2554a7a7e2b219292a1e2a24c4ef1591312c4d90a1a4aa4826cb11de4c4aa95f4cc32519064a2ec08988a899227c6c89947c5cc5f84910e27c204a10e252c589492ea2626d8ac9b241c4c90f2be8e85d89917e36cc107584e95e4c8ab1762fc988988eb27653c8789115a262c08992721766094e17e21e47ca710e6189894f2ea624ae8c91b256cb48e92863ac9c9072a2a385d84b9a62f4a108313e99a6a1434c4af93b2664fc325af14f4d44385f9432621024d4ef132bc95514f47c34c27cc31d62ed6b13323ea3828caf1575e49f9554e42745d9b626245c558c31b64648e8971631369293929642c9d93326a51d7b50553))))
(br 85
(k 9 31 0x928a7a6225c2e6a7a7a1de4fd4713109b3bce70a7af6594c49a926a1ec4b95f1123a4c90e941c324448a11d230c698ef1ac47474b0a0bf22e98ada262a885d93f5044d48eaf21de2e68b9b217e4fc831415248c90b0eb29e998c32e6494478e715a4f4448610fa2a40dc992669795f20e12f4c45387789730c5d9072be20e4c4cd3025acb29d226c1ce97a3a29e3bcd9292157182cb8b119a594364e71926fc3bca717e41cc09331314752b09c89d2c4438971d257ca58832ee1d2838779b23244d94954c2c6988af13a324bc907136474a4a821261fc359532ae6ac4b8bb0a0992314c396d2be3a425edf9ab5cca592d2fc26ca713927a619330cd41c1151d131365170c32628c88b94124a21c4b9572da34a2753d1174c48c8e70e736439cb3292758618cd14f45d0b0bf1773bd2362c33429c3bc27e5ac59ae69894925619a838bb4d44d9d21323a898a3a2f44484d8bd0c32644a93115212430a7223a334334e928492830d1736420e334a89812729a931186284a49251665048e8bd3ac1d683a32b08628cb16626c5d86111e4f49193312e15425c9122e2045e8d913e29c1366ca3a1867389f8d95042bc74a0e23a548a7a4a1ce2f51914f14f45cc91171b24cc919410e94bc3648f1074645989123a30ceb0929de1dea794713648c6491719646563099192254478c30da1ec358751024f4ab917106244608e70ca26c599232664745889f3357d)
(k 9 36 0xcf1351d62fc2a89b21e748838648b30599323aca189527ac08a94643249a92533a5d4918a92964bc6d9555c4122649813a42a5910e220e2bc9587521652c929412aa4fc8b92f27a6a4ca96d136b093a1a426626a4c8cb16630c8f92522e1a4579650e2194e933430c8d04c92b12f3243891f24a2249a93aa88ac8992842da61893232264a098232645ca78c1232182878af0ea1026d96519e285311192f4a49390bd186284778d319e6c84c9330d906c986282578ad20e33c990aa4c453c30cd920e5e86c91a1862bc752dab08a119a478649251865888b8bf1d213612e29cbf21e1226787490e39c15eaca2e162605073245457d0cf28e47c668c9264b08a191726247cb5947132a085493b15e33425cb110e6d8618690b136c9f125232448758a710e4e4418d3136254308af1462ec5f8712da2a44694f16205f99d15a63c5d1ce2b2a38b2aa25888b9d612230c9f0a39624686ca329885794205d2fc5d85894712e618a11b227c699d2262504db0578e711a165312865f46d99a47861864a829a8c10cd28241cc095127a304b089f26a1d24c8618e71333bc8f94f46433c3f8a722e56833c6d97e2ec8c95228430cbd05f9865884b86fd1753d592864ccd0a4a3048c9932a23bc9b29628cc797e34c25cdb01b9b68f84da8e4ec9784d84d97e7385d8d214e6785e8539823e826ca717c29c67a6a0c55647493504297e55cc928e4fc8c8c123e2b24f9862ae45c324e70c96245686d9824d47499a9888c8b113623247c9e8c11deb8961032186a887d0e92643348d17a448cd93b36426c325411d250c988738b14bca3858a1e1b64c89897a1928b89a9b22fe56c8798675902a98664b48a70ea07d30487ab24ec73a626442c8a12a22644497d2f24ad1d))))
(br 131
(br 113
(k 9 33 0x2762ec2ec57a3a0e4b910e174ca869312628872165e4a196b27e36c5488f12a27499a8226cb284cc8e8af4e49dab254411c81090972a487f21e25c4892704759f4e45b98d1b652c4e53b0af28c50c910995ec4d4ef07914f2ecb92ba26c2ecaa94b0bb3bd270bd2823bd3309923e4749714145c127504505351b64c91d5241145594e43c45c5d85397a28c5b8bc9275045053323e23a6da4260892821d1d304c48db0628bd24a5c932244978812ca5acaea2612a4842ac8711f2444e4a72761ec25c9313a23a6290f15a2ec4f8b70c12f4cb0bd33c2e42dc578790fe4bc5189b11e6043d90b13e4c8a08d24942bccb0978c50e24843490f2865ca6a24e32c61043c97982ac94e2b2204bb0a924e2dccf0a99322bc678c52ae49c5da261b63bc9d8810fe2ec878488af49c2985649144c2059d322126908504af22650cc1087a865382a45d22629c8f0af47cbd4644844bc9089512224caf21e544518bb18a33c5e89b2d25b48e87911244c8d1270658ef2bc5486b21623c23c910c12dc5185b98a14e409810a99824d9322b428cb90f61324984c93e45c5d83e849a8228c8987911227c524609323425089eb0214e5d853b2214e9083e8a0a7e29c43a2e8e84c8b72d62044995d2aa45c538bb2264848d0a995e44c908a095a4745c84888227c4d90b0f627652caa91331647c479460fa2bc4d94e22626c6b01f4af22614c568b65d84891329e4750f2f4d909a90e2ac9987117627c4d98723a13e9098f2d623c4b85089945c2b48108136c265490c24946788d1222a4cd04d8ab2162546c8792425948f84d92123c5e84b96e28453847a5e12e5c84ba1e2925053549c25d3b27211f29e5c92109a494aa88f28c2429295926a132a796b44c4845397624e484478b74cc4949a94f19e2929999a0cd2ec26c970ce2446c94145cc9)
(br 92
(br 100
(k 8 22 0x27620c8c95e4ecbf0f215b33a5b94613a6685191217a2dd7b029cbf0f642d590bf4cc3711728ea78bf85fa6657c9b12117e334588912d661c4b9812ac0a25385394249449549023c770c6ac91f48448517149266a09760cd2fc8c87729e266be8611324ec8faae17e2ec565211414cc4c9494fc2724949f8992caac89591928647d8122e22428d4f0a342cb6ade23e4bc6853315e55ca096f2964ec9f86113245c6712117e8983688fa42464a49512ae2452705252524229cbf05b1dc49a1e23e1e42ad1728620c4d8558760ee5b8478c60824bca08a32ca2649d9132865782c47495e998929174ac2bc4493b0ea2f4408912264945b85599a2143c8559461568baa608f2dd0f07524a2745d8b2a662247491f2f65f9d61463ac4e92b27e4eca193524e1464d8488a329ca0853976119494bf13f45cdb)
(br 142
(k 7 22 0x15e9590b2824fc9d9271362428781f5412dc16c5ba9e14f2dca10d947c2dcc51212ac1a4e919a112314408911624c8498858da43c51858b5a3226c93f0519b2a0851aa213f4e521085a9e14e5b8f26986c89914e6083054f0d929c438a7a7e14e288390d247ccc8b12ec27c698e927e47c488c121e624db0931565cc24cbf1062c24b85797a2c42bce90af52c4c86c8af0da5b8588ce2826d89c921081584368a914e124428b4a8226c1b49934d17)
(br 94
(k 8 30 0x2422fcaf0a73ac1c9350579a6b196113e104568811321241f4970970fa5090f0d349c4e45796e1a64cd650bf26a55865d332b64944790b1915044e4ce8bf58c3ad1f2ba2b2b29462862853b04b8fa898484a336c18a7591f24e4ec2599d06242c4c95d2ca53c4490a079564428890d2144a095214e5049299d132624b293529e4ed491222b244c6992729e5ac28d8b0f226c4cc411564946285f9b62fa12e34c57879146ac92723c24226454a822285ba161462bca712147d190568f223c9786715226c578c594653c9d8c51220712bc488a32c41e4a722647cd9)
(k 9 34 0x13924e45c9783e8698319464c89d09f3645d843a2e1329988c88213e5fa822762829cb0222e9586c8bb19a29c698bf3621c4488ab15e574a8939494a48489d224e2e63bc97a7224a5b8cd28427c698db09f47d21012a72146304508c521e4cca4ab227c5d8979b235a8c8a0ad618218d211211b2094578a12924cc9c96523c18c410813a42ecbf0d9142524b2a4e1e489b32060b4e27c758bb29e1049ca822bcb28751a414c489212663ac9d842c9388321e244518bf1d44f4114d92925440ddc132a43cc886ca9e12e1484928461d430ca3ac8f10249c9d95721e2246d8ab12634c4b8a312233436b121424e823d255d408e6c8a30da4ec48a82ac8a78e213945d6515a15e50c9d8ab1422869e94917e308525411b28f8328a12644cd9d1591812821857d314132314a19a62fc478ad23e2ac4894e0da4cc5386123e2b4629393a4b1055c8126653c57a82494c78310c1594c092b1421824cc4f88f27e142579130da3ad3933a282a18e92a21d2a49215844e424c5791f2dc908acb02102b692b1de12628ceb0791ec9383aa762662bcbb2260932324ac9c8a7286ac96d2923ac9d97e16e6283a99a1422dca79d217e0932fc812a62841d4cd0b61825786918a4f8538084a7484db02049334c5093b19a36c62913184204674c114227234828d59484248499b62b4748c599a10e628408a160446466a9215a93840a265580fa5b8c6604b593f21e092698129d215e8987492249c34ceb0c21195049715a1b416e608d31565245086112225c2dcaf33434c9d26535))))
(br 85
(k 9 35 0x33445c909510a2204ae8a70d65a4b0852d215653504a992a4860b12272b289b0af1425e8ce8bf04226ccc96d2564f46688d10a0c128430489312335390a25a42248112a14e53cbd0c1524bc86147414f2dc658999ce2546d9810c234d392641f45191d12721c264db0c120c1f4511a61825e89d17e25456861382a08858c924419a5e44d92d0d628cbd8c929642c4b88e976224c104c8b7305270cd1929996d256192a48510c24944895201f8c927e5ac33991564a123a29cce8991825044896d29e5885649ca2e3245187d2a207f282609324945e89290229c2bc611412c4b498a14f2a2264ac8b12d24bcb28614e4484c944c1732ba4f4c9342184a119a654a49790a2624b2935132234a08649022fc5489f09922e58850a3a29cb087d122758c08bd2e65e4ca91324e4b4ae9512920d2928239426492d2662bc9389b2920eb3245307f39c6d8ef16e1125f8951a62925e95d29e14262979564204611a15944cc9109129c544991492a446808a5d8bf30236c8b99205d524d399115a234eb2ca2644f9395043e96123c1b6266524a99d64e4b68a7149484c09922823ac3ad2f1464c8439820c12646b0991f4325131532264cc908871221ac608ef196858495132825e8aba8e16e2666489114e9a8548691822f43bc9112748432490a261464c8a097e0fa4f8952bd190c50c519a19aabac225a1889d10a1a4b29491460af26a699422b43ac5099205b99a9a9392565755105193218a579170d247440949144334284994cc10a8e8cd0d2c8891045cc93ac8ea42117474668ad10a244448811b660846893146474bf11d12d3ac3ad332c43ac2c4d329c53c538648eb14e999761d62646d8c944ce9)
(br 78
(k 8 27 0x9b1d521141184c499d22629e92885324565952f226a15253d411a4b68811415442bc9113e2243887d0315595445056526a1e456818d4114e648bd9362a634864ada26a3ac8f9831762545f975136c083ea261969083e9120eb27ca946424a648485532da4ec8987112226469234c8849442ab25085ed253341922844991f15e50418a422b4489911522640c54f2c4264579271b6152629a932a44cb68911365445f8cd11ab08648ca88b94f2c44cab21c43084dafa1922bca71532fa4086491a159545193220d22ed21121142668a88fa584e9)
(k 9 28 0x1b23ac4f51d0db0bf3ac55cc90bf26c2fce7127304c091f0d9474364595042fd130c0a82564b10d92324483a46489715244cae87d3643a53d26a5085e91d19e39c5b9191d249cce91f2f22b2508b6ad21424f9130a7136aa8ad1274d43ac5ea66908ab826a5b92f3a4ac893b26969810cf2443a92517a17657492a2617a23a4998124a9082ece928416e34c99146234908bb3641b2ac8c112a1826d89117e28d410872261429a98117e26c5f0c50fe2ec6d89117a1429089f17e75ac2099a6a554585692e6234309812fa484e92d66243496f23e45c739250bb28447cb111f2c28e99a1922b49a8628b13ac3e8a11762a66086499a14289991189474a7aa20991a630264ab25b42a87d04a96e4bc58a820d32dca715a27c5180f618a519d625c938a59063bc264d354c2a87d2bc4cc545191067384cd5333c0a3324eb07f1de2844f8eb49c3256515a488a99b62864bcbf0409525d814cd922e1f48592f1262dc5d86b1921e4518bf1b6284bd012a26ceb1b628ca199234c4faa65b4538cf0af2f48b8bb15a2a6c0843ac63a42bc7d4842640c556d590a36244088d2be928e91612a4ae8579622b44f8929212fc4bccf2162fa5da260a32660b7324c095e2fc6d91f18a2b454565152585530fa2eccd0c506c90e28d410b733c28cbd16251c8b8628cf1622f50b0ac9225f44695115a19e58a262841a62bc990b133ce90629d66d85ea420fa504bf0cf17e28c9c8db11a2a4cd17e39d5324a45c4b91f28e4bc45c93075aa63d875a9622e2caa9ada2424cd631171cea7875af616e9f8544ac97b0d62a52544c2bc670b743c10d0b0eb49c2e69399e1626d86694629cc95bc8f)))))
(br 133
(br 119
(k 9 33 0x6092916e4cc4a88f1462044e88509a9b21a4af8aba825549e89910a1324a46ca925c89a942286968e70c328253c748990fe46c4e8a16040b3364b90518972c65c9350ee408a912a274508e75f44b45d121126364aa8e725a5456d15925ab885642423ba926194f166304738a12c446c1465ca52304508af9b2252878671292c42e98a16267816cbb23643c931461d430aae1fc2a46932a244564a098205da527396238c598cf10e2fa3b8c3073a524f4619255dc051972a78c324a948776045052d0932b2b184cada0e92b2ab8b12523043ba4226a5099a2860e74a460a9e49438d4910a2846c91a14e2ae50499a9e4b4a4883166244ad8870a30b6878e314f1fc61830ca34ac334e7074a2e29c4c92e2522c47493533c3a45d4d946c3345888ba422cca195129e46ca099919e54c71890a929ea3a17625a8e97a1790b962c8798623c7389d0c12ec548d90b753c2dcb31d21823391b19e25d190e72ae232a59430aea96948e930e12e5d8a5a9e1592ed470bd18413eab8e930c2c27483f9329f89f92548513)
(br 115
(k 6 22 0x9b4852728256c4989f15228c9d890a2646424ea09212cc464a71412325d85bd21232658c1089113274cd0649d6a491d11305e9b29293d1134649f8899463345d95616629e8991d0fe26c4ed0f22e4ac9f9274a43ad1b)
(k 9 29 0x15f0afa423f85b92b0c932caf9d2196478a497a4ecb28909c611e96855ade24a256a79b22422653f25e29e4f9292269388317a364b488f13e2cc618fe2525d92f04ea5630c8eabe5244bcb2a262264ad2d14e1062528e9132c651853c899461a46c933242a5826ce946c276958bd23a24a9492d169524d31132d24b4af87707b1364097716e29ca59571a646c71b0e2fa4846c91d13252464894a5a4cccb33c1354f438c8716227aa489f09f485271214bc6094727ea083a44c8c333c6c9792aa2cc5745f2362e44786793562c5382dd211725a4e313f4a429ca5a9219ea085b93f51c49c9f94927c972b602c49730cbf84716e32e89a7e16c6693b1723ac5393328e53d430cb065a4a5849a9d219a302a78b496150c3a44e99652c4855f1596ac53d410cb28297a7a192055a7a6494f4fc5c9692367182dd4329e5c450ce3143504c101fd1d24e908e31d65e87492527c4fc929716744d5651254b40e350cc32662b4b687710e2eca787197223c4852719634c759b214b27e5b94f19a32c559272362ec758d314e4b52909715f4f4a193314e53c0fe74a4e95a2e1594bc3f8d32c63ac5c9472268c89086594f2a22e4c082e859ab2a49210ca992a1864afa2345f4bd49438d710938c3324484e315a5853d2ca0c950d351534ec564998c325a34c9497127633c759272c436432cac92d26653d3d16221cad89f2524ecc112924a6689e8a19722f4c396b18a1f44889929e22e6c9331522c51d065a4249c7193b29e4e84c82e543324be8650ba18a588d911a5c42e48f2ca11e698a79254a42de6492932c50c9995b25e27c2dd2124a324948c091e4088e94333ce914f0b92cc5389117a5c4b287598626c2e461ab218653d8b0a308f2cc4b8c314e648324eb5fc14e75b1e1d653d7b06b1866985e9351923b8cf04289f172ac9c618638c9d8c609f2524ecc319e09c349772ae2dc998d315225c3b94f17a2cccb4650f)))
(br 160
(k 0 0 0x0)
(br 135
(br 148
(br 144
(k 5 18 0xb996130c8e9353bc4d5532fe1de718938ef554b19231794ecad8e922e3249793f)
(br 152
(k 9 34 0xec24d7332e4bca584cc8d1925c4ab96b14652d4f27619a3a8af13b25e52cacafe0c6c785ba7e16e11a52c6493b29c9f8c3b2a232a78b5abaad827c8d3ac2a45796619a7191304e94e1923a93f2e414cdb15b29633a1d4ae95b2b2584cd9ad4cc29ce73bc32c5385395e3a4a89490a73bc2dd3f0a7364598e31332e4758db47426c3ac5c92633c718ef22633429ce71b64fc2d902196136ad92729e39c4f8579b664c718d21620cd2c45689f19e38caf18a15e4e82990a0c27582354732432c2d05313e6c8588ea296545130cb18a73811c2e94f13a588579922f6428579ce10a6c85893e18a5988a13e2a46c86c962292578b31de4bca70d313f2dc4fc4f95e36cb9159205251611592e460a6a08f1b6658ef18a19e668930b718a2bc1a4db15d44c2fc790cb3345182127c5ac6d8b73a444c654b727419a49902152314e70a315e2882a4b725e36c6688f13a27c4996646426a554691c6524538a315e36cb90cd17e2747504991a2dc408469521ce778db12e608fa192564bf30667c2f85b95e2b4629354fc5c86b2ee5842fc659655cccd87b09aaae6d98b1355acb4836c9b32e2b62bcbf2c267cac8d9172a38324cb17e71865a5e19f51c5796329c192ab9d628e698cbaba28e9385f9de1d21f46696526a0b6778812c613e2bcbf172172204d30cb36427c579d62b273869856c5b2bc738eb1b2324b102d95e3245c8eb0ce51c538ad8fe34c418ad97e5ba9e31e594738db2b217271a668b86588982cc9b2e4851c64d46985c8791a62bcc509246433a5c9b233411cb114617b2929286926a28c8d0d310ae285884762445cad08127c778779472d613e5c8af2ca32c5684d94e28c5b98215e274568b9584c3)
(br 139
(k 4 8 0x24ab1ab632c978e327e47499935)
(br 146
(k 7 18 0x2c26c8c79472bcc88db14752c334aca5e2142bc7795b54436cad8ada962e58b18a3a4c89552b6a89692ba2cc4f97b09b53d130d92b62f6a78bf18628e6d89f1667585787d1861d4918588eb32ea59910cd2aaac88d14717223c6916125c428589cea483342dd4f2bc4085896136473a7e09911aa887d1b22a4cb)
(k 9 35 0xb115e4749d89f0b9162539d260cd31522cc738b70539592c49d97e36c2c4d90bf1723884c8c53ac544748fa14f1621ecb493517e28e999de4ec4b8b31ce668132588b95255519e2a2658c903f88e98a51c4d99507133c309595c451ccd0a918951c96ac264423d811351664ecb91921621625c8c9544234bf44c302584ab95113e1329f9351d6a78c91624ecae933204162a489713a5ccbc96513e224648851552046c8cb081584c30a71321f453ce717220415e3e9860fa30c4d8bf27e5989d830c5739c408db2d62fc998a75545b83f86184d96e0b70bcb318a1fc991610dd936a7a662fc2243a8b91ce2c43f9461555646c94f1d239ca714916130c6b3bc39c39cef1d230c5988125cc1060959524ad89b11a1f49689f0c2554d699f32260c6688123a2fc6185cca7a4e61cab8d944c265330974fc264c938c33c5f8c34bc6b4ac829c3f871b4e18629d592641f53307d59465873a9e1b64489f15a314c10a8932308648e20642a85c966614a886b2d627c6d9332c26085d2ca09a986598bf2d2574b2b3a23c698cb0921866c84299209218853b021642888914f1823885c93a3a81361ce1ce328fa608931a633c6595d26421c190756842c8c90aa2b24288f18a2b44e9810e2bc8a493530253d911590aab882a9d21922fc44cc113630c304e710a36426da115a186304429726445655113b28e565810e90e73146d8aa2762c261a664081960a72bc4d96629256ce30b64c8428aa2b21663a972314c10b92744cc713222b2b88448c2172c084b9b20492645486d0c2274c09922ca2c8e910430c33c748d91024cd711a519)))))
(br 113
(k 9 21 0x2f44c4770a888c98236d5349c15e5e9721369082bc9b1964c426c7b29c2bc6d9130db49c670d92342f56b12f17226cbd88913e3bc508cd22653ca490e18636c262ac982485170a7ab25188b91925c30c4986911a17427cd915a112608ac861a324c82d89921c55c6189615724e4857b182364518cd0bf30c7b0cb1868b8ae9b6296a784fa660938f23d8bf19617e3e88d0cb4bcb5860a422f645c7f16b28c1ec870cb53ca74d44d427d171665e4348812d617a1025c86097e21c4a88d29c29c6094228c32c5188753c182aca66171226ac93250c338b32e26849a88729c0c66595e204564bf18a5e4678a313e2645d1b68e85792f22621c5c89f0fa484ae9252a245d2301968ba621844e92210e538bb95326c29224ca93345654f09d48c26cb307919a29c8b93219a51899a6a132898538cb2264843588119a5ac4d88512a54c2cc7f13a4fcc30a726a5c8ad8a10c3364b8861a624fc4c96b19a59449d4907b1969a88b9b62628c8a313532e29d4b0cb47c4951325cc9)
(br 92
(k 9 34 0x4784ca26a88a1a4a5b48b95d27e5e44bc51cbd30a4fca995d2dac48d92aa2a25ec9ea9224224a5753d27e4c5810811a4508c104e9d21c498917062554568991b2224495212c41d234e988991425e48b921112649556f49988cb2253c44c9f151099525230d902cd2150c9e93314f4c497a4a0f46d91317e24c45c4e8a109a29c6684389117e2044e8da748494a49626185390a1f4298495211425dc2e693aa62c4c798122e1d2ad93f26608e9d89e96e0c351d311734bcc902bd2536430c9704224c668e901149b324498c3274698619de2245484990a1f44c890902348188c929e27c3a84d0d2124a499124224a2a24c90a4cc98989464215191b21d42424293644d7b1b60f65983e8b634c5781895214e28836447244518bd94209b11c699620850a929d7b162d889293153c1d41e4979b22c48c9316f44bd330b71624f840b2224a9183d8690ee34c4848f0c325c6c8670f26244884d90227c548b11de4484092616629c5789126624c4c517324214214a7162284778a912444c992f454c4cd8b305590b73024fc8b92518628469ac21891f453c8c861931204578aca42242348b5a2e2262898234c674538c336421c490d318628c289570672cc4b8af0932fca7ac21575846c8c32421443499d22e7588c95716645cdb08ba625e81447597e34c9992f1b22bca884098636c4cc390d25685f89d98252c6693d0c10d2284548cd27a248ad0bd3646da92324182b098116134c47cc30db68466857a2624c5e92f0d22849f951265350c304f94e4bc9da6212150cad94b45c4c4af15b36427d490b30e20dcbd1431862b68b9353bc58451049a623489d94b1f42626093b33a99812c5649b4c4b0a9e131564c4a7e12628c1b4a70909026c87b0a22fc54caf166524e9098a768f8ab86c95e5445388729252c618bd23e2de9dad608130cb087730e2bc498e944c2b25f4e9242524a896218a4c8c591f36d1d)
(br 152
(k 6 21 0x15214e09345d5747429d2d2f24642db1a52c6689134a554bba9e5743a53333a22ec087515e32c50925186364b288f)
(br 78
(k 8 27 0x2a6748692da44c65919058ab2678c51861c4288254268850b2ac81915a314b6902334448ac942132548618b7062a5e4cc928931522dcb696f32c2dca108522408aac82d33a2152117b19634806ce90a1494b108caa639c5895153c5c428521112668a892148c2456532449448965091544564991d4544b294f2fa3bc5452526630c6695523444c5f94f0b23bc8f94332a334c89590e2284a8890ade9a833c618874d45b8bf2964cc2452711e314748a111a45c9293f352654aa93d19a54490ac211e4c8c51661342488529e34c928b70e239c5fa321642288915226a4091f0d2184aa9911424847d)
(k 9 33 0xac88c8b117a7593306dab25acb894b2ae39c9f9631d2604bc87d2da5552113320c465350bf0a1ab293ac22324f4a78cf1b6554998834ec1629086994f2d6182908a31524cc3bac239c6d8bd26a8e8629352b23048c8bd1b27791f0bd1924ec9e95512a2348e9352422643b8891de2b4608c512653c4f89297e8985f860a4227a8f92523a554588584c12aa2c47385853d364b7ab209f304738851223144c8ad0ce36513068553304ef30c2c28c8b0a3a47c898691134943ad1704895a4845893d32261ad21213242a56116122e484508b11ceac95511f4d4cd026451a321825f8e71de44cb097954c9a8b0a3a27c588ad1532846295523e53d510b119a484334d18659862ccc91b614b4f4eb12150c1f461aa2292244518d92f4b291f0778a151c2ccd944c52ca38a8a4e604a493329e4851909ea4216650c8f8d26a40c97d0d91122a8912c4b586b30ca8826c2bc992f51909b53c4656513e1865185e96e2b66985892a2325682d8b13145f82328997a2c4a90bd2344f4db0b13ac508518993a42925891323e36c488c51521d44699a2b209b1b616c7586b244408a31522dd1907b29c8b897ad24fc30d3314349c33ab896d36454430ca785a5b46d8e93322c68f96524e50d4902d04d9223a45d18a2343896216e2bca102d159364738a733a47cc093d4844840ba4898613d524b10b153c56517302124508710613a430c8911336c998a7aca348408309622845496d30244c8f8a4b122dcbe99d0e25947499a64aa60771026c874942b08928a32ca4cc5485196247ca18bd48c8f))))))
(br 146
(k 9 31 0x2f64fc364eb25246cb196b2963bc12125c6c9232765f462a7e2b25d87d15153c2bcb7a5216236d7b09752c25e4b93f3bc2c42bc9727e5ec9913f2c653cbe8ee1de4fc6d87717a8d8a19d6c389d8e91b2604bdabe27e0ef52c36d3f0ce27e6591e2424e85f8cf0cf52ca30ac96228c2c49d194356a98bf2ec5c41526cab2b08314989b2234364bb2ba544262579464fc3394b17e1b2908972ac25e5f9720b12bc77851aa23345c8e197e2c65c58d1b64c43bc5895152c184a89964ed291192c24a464a3615e544eb51c4ecac96b2c652caf8ef27c428cf17d2c44489d1523a497891102122d88db1d65ed592ba64422454ac228e33cb097b2f250d952a22b22f4a18d946415ea9a5a02c4892bd4702f4af2442cd211d6554c92f62046db121862f4cb0c923433cb0932192ce8ac93e13232a644bc8a12324c4d9242234ef49c5a49e92f2ba204a887d1d64ec9895f2d6244509210a3a4e52c2aa2ccb130c4c52f17e32c5a4c50d91f4684992760bf52d2912f5ec284eb13aac86ca4646c16290ae21322748d8bd24e8c80c6579213ac9d95f2562f44091b19e15e938cb0a330c33aa9857a56a589485f9d6bd877098a5e11ea7966649ce2625bc6c9211471d2a98e317249d1f)
(br 97
(k 9 25 0x17e4bc7483da3e2ac9491b13646421c21c5c8ab11e0fe276aa97e2e68f92d4fc94894a364642e455abe15e26c238ab2ed8714624217e4d4971b2a588f8aca76264be9192524743a49917a16c7192916625d592362744695d1721624085f9921928fa5e52c2fd431365ad5712f25a23a4b48110a2f4b792928647cb594b1292bca98408b117257c8e8ae08eaae1662b8bd242464ab1c619c478ba2429a9de276554b10874a4e917a4d42c5210b125c2c4cf0e92044e85e8a346415e9488f3644ecb909111a8d8478ab37e6545c8771466483355115a2749f921172324464bf0cf46c5901dcbd28c0ba3f889242244aa8b112a5789f90e0ca6c93b07f32c4b8b9236608b7a8616212e57cc11b24849489d172324bb1352368f819d5718102755c9083b2bc6c93b13a25c4ed1b19615eb291f19250d6b0cf575471351211611566c89f19a07d2ac3f8649226089515a1944d499162196748a98e963464d6b0c92429485ac8faa6ab8a395308695890931274af05d1912c4cb83913146c9a8af1192748f8e333c3642c4bb13a1dcab8c92042ac4e8ac9474a45e858a624d451c9a8b14843a48517247cef49c1463bc5697b1664b4ba851a624754b25e47c3bcbd8bf55c9593b08f17e56c8faa608d52c3b82b8be33c5191f25c68cb5a721271943249d1de1b2479a30395ac275350ba0b13bc1f44198211e6c8c52acaf02aca362c242b599325262c8e95f12e4bd6f23e15154d27055caf3bd5b19615a958631575ec3b8fe0ba5f494822a8e17e1f462a6a2325689493a1464d4c946ce7)
(k 9 34 0x1562f52f23619c55cbf23254c2bd470d966c28e97a6a17e46d650932368f85f91e2ae464758d913a7388d8559ce4085c93e2726784d447a724689a9571de51ce90d9151102aca4e0af39c428890e31ce5491913a17e8d8338ef2e4748cb0ef2a651cbb0e73ac2bd270ef1612a49393e18a2a43089a93a67a5217a1d49d8609ce53c4389aa8e04a205290c11a44a48c9d623232cb292949c2f53f19333c13139d2919e604b28912a24685e9471762b2679b217227d1f0ef28433c508a91463ac659512ae304e95749088c893857982545292e228c9593d2762ba73865a8e57cb2894a5e0e73bc6555c719632b657cc289b2864ed793044e88f28e36c2bcc299612249ccf06c8cf5e4810c116650ab247409f465271ce5e82acd92c45e4609721ce15eab99225e33d3f0c5142204668c92ae2e45589486ca4e578579b632c9d8a328e7481ce6095e4fd3915715d33cc393b27e3649c8db25e51d1b0e72ba758579531c62748d8a89622f51f051ccf4a4408e315657c5984b9de1274a4cd0cf3145e8b904acaf3bcd89510b660849caf32428eb489d9228c8478b94e449d1f08c9221de59a361de5949d8e319647d7b09c8af3bc8f9460a324e2f4af2e620ca587719232c6d9bf2ca21c8d92d12e57c9191f0ef4f49daae2724a4a195f1563646593b29646d1d08f26a26a7791d2d219e3bc7191d65caf93914647c9d93e24e7584b51912b4e44e51b1472042ad1d13a4ece75ac4a44a4589d61fcb08bd0c954cb18930ee1ce3ad5710e2a69f8939020ef2565552913e214488e92a6204668a10be3ac628bd1261dc3f96128c49d4723e2e418a3395625228ce3059a522529a893ae64fc2752b2a611e15c9b0c13bc3bcb994625254c56c9d24e4ed47049957304e30b330e5a428d471d24ec6491f2e41deab9271963249f8e90c1364ab0e9272464ab9731b22ac8f9d65789c91919247c559290c919d1b53c99)))))))))
(br 142
(br 125
(br 116
(br 133
(k 8 26 0x609534dc699891862eca596f2be47c8b93520e53c778930991352f44a97d13624c48a8a2b24d4518931362453315c4ecb109b0fa1453154109f24412a93b422829984894133450462aa62b2589291940b717632a8a3145e8a712a234508c11621241941747117a2a45382f4b71842cc518a9504508a49620ae999294dc2d14a196292938ef22e604af9072ae2845ea42092a1e548428932ec2763e94614a348658bb25c1f832c4b8a306e304b727c83832c518a29763ea3e2c43f8628bb21c2dc5d9071622944ad3b0ca47cd31571de43c5087f25213e83936176898608a724443c5d93b15234c6591710a132838972be1963f85da3e284cd1271962f48f98640824c24d0f1325b89114a116588439a629634c970668d31425b99117a214a492b22e26a9391f1ac2cc5b94613e5385389f2ec34c4a4b71de9085b90f4cc584c314f594b90a31372ec658a726645cab)
(k 9 30 0xcd4f4c520e304549271a65b8a117a224658b314a30c31e5b97606b2dd6525e21e2ca5d92e11720e36c698bb16e49c4d8c33149f0b31a62f45d8a31124842ccb127230c939de2bc55c4e51712228c4d89724222e5b89e9de294b195620e1228792717a0910fa6290217a204bb13d1423f8878b120e5284093624e618699de2bca7027c5297655c2ed451628392721e5c843c25c57aaead92144c12629c4d98a14e2c450966234608ab1122f41a6778ab0fa21c6297613d2ec4494a45c27a9798618a43d652468d9272bc5b93b14b24c558d294624e9689910f2e4c6893a5e24e6986112721434c93a8a102c085ca6e0c115c328a31564aca18991a64b85b92711225cef12725a514b894121c3049392f2b634d210d32949c8c30af0b73041fc5389b3146188505b32c4c8618909965285292e25e558b9062a7a2146083f9361f49b8a51724c50f45c3bc538429868d88d976948698b48a92dca48af2e219a988a2aae2ec21d4117328a3053912932c6184a4d329a5a4ab8949728b85890f28c43c5b9974dc186439170894dd1308720e2c4a985c95e5049a8a71764ac6991318645c970a09492e49b860a5293a3e09d92626c54cb11464a4b2851a6e13d2dca71122f64a45299624e17a7795e46d0f09494514534c5c8318ce4dc8da1e48444aee1622bc629b614532d2f2ae1622f4bb2562ad33))
(br 104
(k 9 29 0x498589452a64dd07107294204a30872649984b8bb38caf869a1e26c2a28f98609717624caf89b2c4878cb1523b9372eca28932a638c4c96f1524a4608a512252c618d315916a2a45885d90e4844e4a513225ca5894996244608be98629e93a2e22e47cb911f1962e4499292de52c699161c620e5c9772522946096f12234c6194616a2e48589915226c608b114a30c4895114689842d3b2961dc5883f90b34c5a8a11968789ba664f824e4390b0fe5bd07172294498972ae13e6589b1864f4949132665586187187f252294bb8b12724f86124624cab8571562ecb310f0ee8d85d861a3e172278a1ac658434d2b13d56c282938b92b650d0b276276ba8969453342e55f12725c24c85a4211f5045893b2fa57cad9531262ec3c96528a4e55712b29ea884389f52c5045a98d2a6544588a90b12e4a58a8a1617238d21156295070d320e0fca593d28249c4593b10247c49ca0a161424b9574dc14f13d0717247c9487f2ae4849e94625224eab93b2ee998a88b90f22a48f88592d23e2a43294b4a44f54543c43c9c8e32a24ccba94b2429883f9572a64d49098107f57c484a112d43d1b2dc28c8b8939372921ac308a90ab4a49689b2fa63c4a44dccd2dc4985592128c5294b17247c1d4b342c9789392e2168384da36738908a49625449489f1522529693912924c4e4890b751434d2713b11247c9715639c252698669572dd1b10b0a92c45089f25a4ec8f866a1e2d4488890fe4e493a661562d5130bc8cd4844dd391362041752d28227299844aa226e8f896a1619aa488991b2a42c5290a89264c49b93924e4cc859492364d4b92ecef)
(br 144
(k 9 31 0x838d304da0e214ab8d324e544bd03497a878c30bd14913e5c9270a541c95a1614943d2912939c1ce668bb27248c2885d11a27c43cd30b9294ef0891023f8698e31865445e95e10e43c57a7a1a642c9513917221c578c32521fc8785d27a224b505ca2e4a473a2622e1728789f2266d84bcaf17655c224ab26e25296894a761765089eada252bc93114d5244a4b925627aa88a1897a4e4ac9193b26e4e44f8a738c34c918a51360fe1dcbb16e16e9b857a5a55c498669b6302558a713e838778af1b62ac9ba2610f2e449ce30ee30c4093714e5e8578d32762957510f0773bc2e4cd2a612e5e8a70d341cba8e342cb10bb0ab4dccb07f13e1969384bd2741c6685d8cd1072ac959ce12642c618b725245cb92760fa30d4b17350cb498f28258d292b64b4b693129222e5d9532fe1dcaf92b27648c9782eaa2578126578c787758c97a0e18c1fc791275fca994b2564a49d91738c27a27c619292ed3710713609a579460e750c8596d2a228d130c30449692ec45d5b2162c2ac95627aa9857a922e44f53725eab832d3d1122545087711a2c44986913e5b4ac9432625244a55b1292e44a4db09495949d3709b2cc1426d92d2961f44084997a12e619c608524e5244d04baa229c4da522dc5c95e16238c508cb2921c65799a2a64a51343cc107f09e8a12dd0f2da38c9a9231de224af8978c09692722dc534a12de514539de3044392d252524718bd2ec4a4e746c46c698c124e1ce3347f1c61729b8db1965dc5e93b25e2bd33)
(br 96
(k 9 25 0x8598a2eca58a30cd2ac3b87f10b56c1d49715e25a5888ba6229c53d1b0a6a2eb282bc519375048f8972364bc4c9c62865650f09f26e18c3c8a594e5bc668bb13249c7392f4cc38c9986296d46ca589915e41c73873a4e5153d11b24636ca289f23e41c878878f2a488913d10749c988bb31e5c4a4889226a88a79532be5ecab94b28648c25883893a5eb291727630c4d84d87393230c30ca74f425e8d96227a1ce838c32625785c839d7324eb29310aa30cb793e0ab2bc6d89b44c2e65c85ca2e8f8939233325eca194b26e2643c8630ae5c436c9ba9e54c53c3fa2e4bce312f0bb41c9d95323e38c5b9272e2a88b2a669c82e49f26622e5252712d0e32144988913726c26c71a7a13b25a5249789713cc18891c61ec6913712f1f4cb43c2dc61853a5e8d82e4b70ba2247189b0b74b4c18ab05d4f4a09491961fd4f0a710f4eca309313e1265b96212eb193110219c459532725ec9994330628c9b10f1f44993b28221e9792b36c43ca898727258c8d8bb09b4b51307f2662ec9391b2564bc46d3108130c4bd3d12b2dce70b912e1764492f1621047193d24e22e5b92b47c0a724c5d1624e42791f13d36c5f44e496ae667c4d90f12736c24d8945c52d311862f627a9391f2862a45592e17326d412660989628b8b92dc5192b2bd29)
(k 9 31 0x18a4b4899650fe234314cb2921965a8ab0cb2ec1b6658d32dc42840a3e0712044d8d23bc45c9792707629c5b8870924ccac8ef2bc3154104904934ca50bb21e3142049b25634c778af60429d310b314e8d89c94e4e4778b308718a8d8532564cc47d270654b428cdb112045b224f4b71de4da5209b24ca999a1a6508598d32261a44899925e36c5391f1863b829d2d0b324cb79572a642c618775647184f4cd16a224508a9a3e4b88b92d2ae3344a51f50426655c4ba3642c7188716647c4492725a5d869854a1e1fc928b31464c4998a11de25ca59270ee38c9791f27616a528912264f8a789f1c625cbd0a72525585a8518518e2628531365e4448ab2564c4918a5afa22e6d91312e2b25d8e32ae252224c32661c66685597a578948c50c524c2e8db15b3345e89497650491939524b10448c31495bc3b89724e50caba1e2f4488cd272a889391b16e2eca09ce41c4ec989732be2628f91710f664b68bb033a87a52b4a9639c83894a2655c43c334ef46cb284a4cea1e39cabab20db14cd2a4e18a4eca7957266624b695f2863bc939994bc5a5350998d34a4b295719a2ec7390717a49d510bd92655ca88c510f52c9a9230c62625d90b52452c9190b50449c3151b2ac25699aea15b3421a47398a47c619312822c49484a51b15e5185b1351b42ed5108733444cdb0ef22e5b87798522e2946d8b714e22e8faae1b627ce30af14225e21c54caf0fc26d411322c21483a82907ea88578ab87e2644189b06329cb10c5282738978db27d072669c88d90f22655c544bb19a5949d9492c22945e891514b9)))))
(br 131
(br 113
(br 108
(k 8 29 0x10f26d4329e544a692324a4f4bc90b0f610c2d8670fe4eca09452720ce25c2d93b0fe42d2725e2964f8278b91de2dc4889b0fe214588bd07b1365058b28c4ec4591313649ca186710e43c4b8d616325c4c8a53022865e92529e5949e92d2d24e49d9511622853f0b71628f87785196e27c9186728a4fc87891314654a089f062916b597b1061269d89b14b09626cbd96f28c50c978a32d60fa8997a18a48493af21822e49d93d1465b8990b728450c1c450916588a510f47caf0b710e1424885a94a12e8992f18a27c21c49ca118a4f4909132bc2bc4f48747ccb0b119d12d2f4564b127a9b8a325e4eca78d10b613628c589821022c45197244c1f4870972bc2c4a514562c8f83e8b51822e49d91311f28c458890b11745288e14a2764fa4616e21c5e98a2fa2ee9b88d12f5ccd792d0b62dc4dca708e48c578c1284bb)
(k 9 29 0x1450b098a15e47d4128618a30e6096a284978cf12f29c77a3e56cc18a31a15eca09535bc8f8af146142898a5306b98b08522e67793b11f5249ea9e2c68ba721735ecb496b29229cc792f22e968a08d625a408910a298332e4bcd58bd14f47c9e9172ca56ca09534e45cc2f65da9e264504bda4e594b59175645046b139524408fe23e4b8314b12821411061ac4b9825a945102244304a14fcc082dc0fc148553120524c8db2461ac5b982504d88cd099495391225a42252d0995145288d10225d5121e31e2b24d4b597a4bc4b93f12716a5586091a14e2844b9623bc1e45c93e1de358609b62d629c6d9761722d4b70b718262c6d89745c17a448b711a254a68bb27e6c4309a30d24e44e4b522e4f4a499616d15e6090e2862d4cf0589426682bd433826bc778cf14632c9fa8290822cb08a12821f42ea725243f897125334224cf21e32c32c6785d16254ca793b29c29ca50c526448af21963148f8ab16e21e1872bd4b0fe514c108564c1e44f10f25c2bd791250ef2d461d4329247c5ed7949c1f4678c51de25c558b760416a4c9453022044fa82113304a08b4a96294bca721414e44c97912e214969461455aca097628a8b8149591362ac5b92709e524a28bb0d22945e8711452442449f22e18a45c3f2821465051f031932a88539020b64b8ef2e51909f1622e43387b27616c5b89c92d26e16e9d89096a5242d4a1162244a30cf16e6587792e14933c438439622e50f0a11826689684894232c1789313e28cab0ab0ab27c1263f96e3bc87a7e27650c508b509f1de58941050a722d47d14e1425b85aa322e4bb06697632c5b88794660ca085baea28a8c92f47cd1))
(br 92
(br 108
(k 9 26 0x10f1215e49da7a4dc4d91724a4aca0827c8b51431539085b5e3a45494127247d3f0bd92e9389f8865b887aae2d4288878ea27227c6285116247c9595725e5182049b40c3d8670930a18f221c9f2262a42084b07d28c28ca70933a413e408972841e49099127a21c3a46931220451843aa213c2d9192944f44f8a547c0fa4089323e1949e91326e2d4738a91462945105294250c749621420ea204908fa22c6896f14a2f68f8459622d5232ec21c3e85d8608b722d6f1462de8b8a70872d42c49f03e982126296738ea244538b113e47c9389e2de2c4489d212c16f24ca09252f249c628ea27c3887796a26c53897093224548438b128474afa0a30d252cb71162d44489130626c3d91314ea995e13f0fa5b91721e1c43c92f226136778b10ef244484a724a5e8a8857a820e22dc749622723a87491616e484a307921429ea08bd2a41d49b0af22e1f4a48bb1361ec3088b126484a114f1625384587714e4945198a14e5a826ca70ef21c458778f616c4182489e42c49849a1e2165b828c4b01e8f829294d3)
(br 133
(k 6 18 0x5b304668ab1ce524a88a113f19a9089f9a219a8f89083e9d234443a4e28a588a52eca583a48c8d11364f8ef27e5b829d1f2d2544508b517a5942f521232698a3)
(k 9 28 0x1a617e9c8a78c117a25cb588122e05ba72a19621b65796912228c8797910255c9d8db2c45f88519a304909d29e8528b28b10e953c4889f29c2c4650ea304930b149434cb5029d792d653d3d2243a5412321f4204545431de4bc5784715748448440d4326e4fcc494d2d23a8a19615e41f4ac9252f21a44283e9824853915139c24c578cd1462f2409420a8a863a89b12621c4b8bf0753054906712625ca196214e2849785095e39c24cef2765248ca7a2a24e49f91727a5e42bc539425144b8b15940ce5f8a716122e8c8908c216c3b94a0498fa5f8851522c44589b1214f43b927143304559450bf28c24daf27e27e6da8214a27a6089f0a52fc22cb12ca4fc669d25d81d412419d0327c5e86913228d1916e2b29f92f1de14e56c14e5d8348c156c0fc348b134ce18ada7eb986997a07e5b85ba7a22e2d4ef05216252c9da822ae1f45b97924a2d4518b15444d87784da7e4c89783f0fa52c238589de26c8b8bd13289a721b634cada1e24e1a42c5391275ac9f89913945c56cb4a8228c5a50f3a4284a093d2ca544a585117a2644d89128a2044e50316e43ce731409f4849f96527252c608672062a24ac878671065f8a750c5489114a264438a31561dc2d8e716e19d2043c8312ca3e9a20d38ee07d3928216e6d82c45197b29cd314539c2f6c78875bc28a505891322c4688af16e28c47052a0627c6d97e1b627c0fcbb16e2bc40a2e14e3052b0b10c11a6a88af2d24e53f1632760da28c2d8692ec4fcb715e18411c8916529c544e72d24b858951015204830971a2a48698db1065a4a4aa616e878b593d03f14a204bf15128c28d730db1466989914539c5784592e1b65b85acdb43c5153b1892e69786d8b293e2f4528991a293a322ae5145041f8c14e434c60ad214a9f8a08bf16c5189116f18255ca49422925150f3a51f)))
(br 85
(k 9 27 0x1ac32c6084fceb1a63bc5f9d29e9410b12d452d1924a142688cd0fa07d139284ca951292908a8a9e594928b5060881b1628428895224d10449a24f4578bf272bc82bca12c4285af0a71822c49193f08b4f4e908b8fa3449395150422e6088b0c20d6a88a712a2d4bc8a89a28c976232344990a09d213f1f4c11a2294a914112f24e4dc1f54111966426d690510629e8438458b2225171f45189f13629c1482d08a4f48ba720ea464b51412a44698206b272608b524a34861125604bc8308b0a2e1a64086094e3342048b3a44f54d0890449828c93f36201fa6e60a72182359692c2534bc981075145651131d24f427c748d324624c5b9363344dd2f2642dea688713e2fc6687524a544b117322e5083084590e7798a16a1426884b8a11d21f45a8b10eb2f49f0b52dc498a50e902a8fa25cc10832dc5a92719a5e46983e9a21272dc698d61214fc9b854a8234c8c99616912b4853f29249ca11fc1464f8a2a32628908518a52265d8b13bd0b)
(br 87
(k 0 0 0x0)
(br 64
(br 155
(k 8 25 0x13d0c516a1d232c6998129c2329e9323bd450c149c5ac14e74a7a9086292150c4f47494227a1d2a2af21173a4308b529e494564c12f25883a4bb27655c4b8a329a58ca907791713e9089924a5358309e9d29f839d4523249ca1858a42a08ab88997a3ac9f8a11a6232658a315939d0b0a113230445d6316242c2fceb2962169f8a794649c27c8b0bb18242c74927116b786290b5b4a6a5a30a17e7484953d25a5392143c42cd109f9d229ca595721e684448a11a21d25d877a96284b73065bc8789124653c52927112344344b10b13045e8495172ec4f4bca8255d591461d23052d1591a2514a59ce27a3bcc28c2953304a0a320b7214ba8b11593045e5872821a65e896ade28a304b5484d9)
(br 176
(k 7 19 0x9f2945b26c4b8c10e93343e97628c4644f47f34ca588ca0616e2f456c9e9767585092727652c9e99619d1a62848ca161d28992527640ca1a9e2b64652f09692f27a2344f8b514262a1e1d21d2539b618a2d48b95325e4ac29d3d0c55043a897a4a176908cd2fc31429cbb1a6234508b714a2445a9253525e4c493d19aa8824c5f91266414861072124538951a6244528b7132564d1)
(k 9 25 0xc11b258c4b88913f42c459430b72a28782f4b748427a6caf21d62fc365212f643ca786c962224429d255c1b229e9da1e45c8592b2424bc9a95729c21ca10e92326d88c9511462f4a0a3e1511826c93525653c858ac97a284ab92f3062828f8ef49c1825f93d40c2fc8f99a24e1b28793f2060f68f9a2142484668c52823448c8bf20629a5e8538a792725647c2a80f94a52cb70d13bc1f4bd1223141e49b1466c9a61122ea588e714a34c5b89128225e4c96915942c2c4564bca8644c95a422f23c858a4a17a3f8ef07f4ac9f8ada2e9089127616a34c4c86b1742ec90a260fe44c9190e10e9289f91324e40c5e8b50c11e4c51135a43bc90a8253c32ca7a9614a12e5bcbb122304738bd2769785b82954334c27c9b10e5a492941122588ba8a510e2dccf98930a6045445d2d21e51f36422634ca79a9196684d92965d49791f1b62fc669b105254860838a86264978db12a32c1c4c512157c5f90f2961433648923e2eab48afa4a3342c4914f427a27a1f4c1314a08a794b42ce28a53121320fa60a862b616a9e92222652d9d0a9126294c48bb1843149e98147c44c4f4995e45645f8b75444f48faea11f18a4c8bf31252cba9a623e544d10b514a39c4f4bd0a532c5449311357c244ef1522eaa589f36447cc095136d190c08a50f25acb713e1a64fc879b1322485790fe16e4989512329e1ac3b8952b60fa2a5412ec2ec390a097a3089108b1a62ecb108b2245ac5ba7a2422ae4f89b12e6d86297e0bb07c528bd11236cbc8779a617a5f94b12e18a8792f15327a3145e8b13625ecb1a3e0f2a794e09e5042dc7f13e244314a71122f4993a545)))
(k 9 24 0x196484550a75a42c8628bb14625d9f0c116b4f46b14f6644f57903c8d6678609395041ad6515942c27a5099d28659485a922824c8911412a53921e484668eb27a02e94e3591372c3f99f25e5ac2653f04596e4f8a089f21e28cdb22e1b64b8538b122e27c519352462dc6697e25e26a4f9a327e5d85da9e7484849f89b56c69858a7a42cef09c85911229c4c921162ad8a1216688b126c4f87715225c26d591121626885a94629c33c968d12642825a8a733a164428891d2234518b11748984d9d628229ce70e73042c4910e71d228c43cd33141621c4908bb12cb797a10e27ca592f2264842592b1d6658504e90a115326d2129e10a48c9d94b2a62d4a79450fe1c53d0a95a426ca309b2c45e4791a25b9b219e0fa6284c90e254292665414644f4b51612245382ec5b8772c4a08a71ce2142c8cb1161f467a423342b62fd612442ec5a89513229c588cd0b26883a4358b514e26c65a4e4b49f868a820994b51942c50c9085b8fa1742c88d0b73a41f4a30bd29c3888907d344898909960fa6783e94112e4387398a12e3ac7392f1a633c518a7264489b22dc4b9325046d88d1a61a49c8bf17a4f45d9210d325a27243835a924944c8a88990d125ceb282314b49621f426c629392a409932c5396a2fc2885493e36c468b12442ec4c91316a25c1324d962162a88208f222412e5a8e21326581963e96a544590b12865481f4991512c4d107129662891364589231d64bcc4895282464d118a2f45496927a2446d8550d21626ca3e1622242dca933403e9b2a097a21cbc8309321e4c893d1121c44a84b8992c469867922116908cd17e74a8a328a5))))))
(br 129
(br 92
(br 108
(k 8 22 0x2ed333bca08d111620c9e84f94e5ac29cc30539025893f09f25e30c588812a65ad0f04392e258588a098653d170ac8a72c48b8539866982297d0bb5646194613e0675643595106710ca71862c48f8c4a321de3b88fa7214e8b85948525c47ca329413e3445e93330e1dcef48c16629cef03c90a9e8778e22ec1c4ba96214e4f8ad94645c6092610a25649cac94e25c9f86722e30c608a32ac07921c548a11226749c8673bc34852a1e2f43bc971862fa272ac91b2925053f2be0f221c9587118634259869292978598c32ca3a89794f12f2cc5588327630c4d94626214ca49190a33bc5393e73824a8789e16c4589730e262ab95f14f28c43cc32562c439c39cb34bc9f873a2e34d4b)
(br 140
(k 8 22 0xac9de8798725657c3bce730cbb94f0e726ca18a1887873a16a78ef24627a8f9661de39c9d861a3e4f8564ef13e47cbb15627a6982ec6194e0f24f84cd1f1ac55a2e17629c6295e45d5715e21ca49512c62b2bb8b585b1332ec4388953c919251534ec62d2b1172b655c9d95150c62d5f13343c29428ccc8d654c24cbb08727c6645b16a1b41ac8b9412f4214c313343d1f1170714cd6104d2622823a8d25f8538bb0d614e8f8a09de2bc91a4e17e2a68f8ab15e23eb98a8a62286c585f8a715e4f85393617e45d0f14f23e629b611729c36c9f15b30c598b095e25c439530b32868585fabe4ad4b)
(k 9 36 0x9713e2d49f8c347c29ca918b31461a3e34c9596d2825644d93b28610a77818a538ef53ccb8baae61765f9432761b16649d92b3a2334e19a748c4d84d92f43c664ac97aa88698c525e5cc779232829e89e92f2f669c5589b2564ec970318c529c5d95e2b22ae3158b11f505b50bb16947c91aca25650c4ad4f2d643c9295b2461f49d94139c2cc4bc9e90f39c57a960a743c9196d282594ac92b17e3bccc88faea4f4b1056d3d23e595691593151727e988990389760e75dc6d97b1864f45895914f21e6285fa3e18c4d8ac9de4ecb293f14345c55d4114f27a3bd234c44ca660bf0e22c447d171734bc9988b9362c6a7858a7a2e6628ab93d3bd3109b21caf94b21e49d530958d314f062778db0a72fc918ba962988990bf4945aa365f41023344cd0f13336c578ab1332f48b843cef15e24c5f85fa2e9e82f53d25c14e779174bd312ca2644394924eb09451121a649c3bc5293529c619410a7b1e1c51706294ec18a88bb21c27a778a5126bc85fabe0bf4f53f0a72cc2626d89318a28caf0459de28c9f93e2a22844c89e9262a24c4c5236504a29ce18a5dc938e74944ec6194315636c57927106494bb93122e99839d3d18b25e5faca15f53c6195915e49424d3b058a369f923266ad8c586b10610e7784194e1de9e8539662a22a4498b118629cbf0db49c5a4938ef34c2c45fa8a8fa721ce858a88c31761de1432ec9e90f12c61ab24ccab9270fa26225c9309945c5250b1660ef42ce70751492642667790b16645c459265386186b1621c48585911233224d430ee21cd485cd9d5e4262369ce13113f494938872f243c95aa25046513321643c2ace733442c4c59d1f45a9020af986778d314e102878b30389625fa3e1de2fc47c9709229c39d3913d2d45494a2563bc34d1f27a2cc938e748cd1)))
(br 141
(k 8 24 0x22e2929388d2be2b67787d1026892b0d25a43054118a5941e46294933a4946893915b5dc26ce70a72ee39ca10e730414e9ea2e17e9aa621a633c629320a53bc1ce628a519e22d310cf4949d92710e548608a714933d0b27658a4e4d491a9261cc19750b326c3489394a1f461ca30b15dc6192b06794e988a49311221f49d9632ee29c439ce0b15d439d3d55c4c433cb31064acc18c30cf4fc85a821493bc73abe19e4fc438c53064f48588352c3bc5952b16630d2f14f45cd9)
(br 85
(k 8 24 0x27a162629988913634c3f8bb09b2162486904f26413c25e9e9a2938449520bf4c44d83f09e2d4938a719a628179420b329c9f9622564b89f1312bc2fc4ccc12c653485a2e1a22a253933216928544d10594c4af89f0d25049f97915242ccb05246b256494a79311522443d9230fa2842849f95342cd110a7788586593224449d330999362647d14621ca58970cb1ac91830cc54ac5784cca75e429cef10b13e52c918ef2cd190a10a71ce4bc6b18a25e0e74bc53c4f1de9e90b24659830ca79192825dc4d90b26625d8b24e958779730fe58c658eb136464a096b2ee48d3108c90e4f8be897a5642d4b06299627c5cd3145c20c4d8539664c4b10ef27a21d530e728cd9)
(k 9 29 0x12f17e2eccf15210e2ccb10b23ac9c8a69434cc4657909916227c5a8c347c2ec7d2162f452cc51364f49a848d2f09939c2649313612e29d270930fc33c7f0b1126a796b0cb45c8c8588913bc9a85891a26a8f9b2166668364910421ec248bd1762a49c847c87162a087111f5c44f8cd17e3482d4910b32c4b58ecae2224364cb0489b23886c9266c49c861a822ec4f89b0d92a4b08951513145f8cd1744ccdb2fc618831a64942fd351365644c4608a726aad95f1574bc56d4321e1a247cef0a0ab29e90b10e182a88bc9122824c83e8d31432b6538b4a3e14e4194f1363aca5861a1e6c9b24bc969632965a44c8a935e55c628c122e56cbf94f27643c698c315714e98b0e24a30c4bd4323e9381825f8a74c4db0758bb1124ecbf2fa34c6893d07f18a26cc30d129443c8b9b22ae45caf8eb2642ec619de0c343c8bb0e08927c5e8c5132bb94b15949c0f28f9b68c827c6695222e1526597904da1e0e2998eb30664c929790ea21cbf0bb30c5188b9b60ea5ea321764b8d10c549c9e836c858bb27a608519a23345eaa24ac4c42eca910e42c6285eaa2778609594bd611ce14a18a1e47588911a294a70d108712f0f236499296538b530c464bd0d12a2778978a517a34485868a322d4a589f39c09e314b986b4bc5a85d10e1a447d192ec464a90bb296a085a8a7254668db0d12665445d97e11f17629c26cc33645f8db18a5885384997e21c5d88c9de4ac938db19a4f4a892f585452041a27788f9253646d92b19639ca1))))
(br 135
(br 113
(br 108
(k 8 22 0x1624849193646c524770d61864385389b29a1ac49a7a07b29c8b2ee4f8a72161ec499972f622c1f85390e13ebb8538ee5985b0c32bc2deada5e08550c4994f0ee4fca689f0b68b82952f27a2bccb22619627c4644f1622645085391a1c44dc2783f25ea18c52161ac4994d0b60ee15e438c55dc5ac57986a58428b52d64cc6085798a344c389b98615c8b8cb64c16a6084850b19732c1948b0f626c439861964f89a8c33442866092624a2c4b90c31724086594a19654c32d372321acb797714256c43a2e2a622c22caf13726ca725c1229e8871363145088d0d619621c358d11366f4990f215e588a1a5e16221c9a9a12a653c20d4b2f22e46889b18327a909292a25392309b3bc2cc278af2f527)
(k 9 26 0x9287d2e44dcbd19e24c468a50c122c304c30c32c44d44f0cb53cc385f9653324b4d284f9628b825cc35e42e43e85c986c98619176041721e440aee33c3e8cb29e30c468a51261fc8b83c92e3086088b92e29426cb929c24c6789f0771debb91714e428618bf0b12bc49893a5a17ec485790a10e6289299a25a8b89294e0af33c6193219ab08cb13723e1265395117e2a229d31117314c14a4b78538c497a33cb08b31372e44d4468952fc2c4c30a71741312f44087129a48c6d8691de21c4b97232c4a8bf215590ea4fc5f9170814c48988d26e5a45893d0f215e5c929143126a48871491ac654b3053926508a19371d12bd2d04f2921e4bd30430c50861335210928b9126bb9812f25ac408870a530c6585e8b929c27c4f14310a5f85e8939725e56f09919e5a849c993140b3264912c26d4c684d2521324097918a2245f9a109e9b8628cb17a8b84dd4b4c42e4658cf0cf1720cca51b62549707926221c498b792a186c586b18a32a5991f14b30e45d2f09928c25d1305796a6d830ca74cc36c8b97e2ee45cb784f0f25e98215e0d6658cf25a1f4988a9a3e3146d8c28c8588a319e52cc4848ac22543f85892e32c14a19e4b996524b504928425c5091f2de4a45296d0f6594538a30fe32c9909f1492c4cd053a4e2424b8cd1de2644f96f10e1f413e4ba3e0ba59852a9661891859ab25843884b1872045297212730c49d2d1461328f8872462d425ca1304d1))
(br 92
(br 108
(k 8 27 0x2c47489e8d122e6bc3e95924232a2789324e464b71511422bc5a9833143bc9113d30c618bd162294b192e24c998ab90a4fcc391716f39c65c33a4e2928f87395e2762bcc594911249c3d9dea183a4988d126c8f88b122a781865b91f1d2d78914dc4dc9991f1de1ac498ee4bc1862948c96e2243d8a12b62bc498912d221c73a9609b09b15c52986464ad86b0ee24c77a262624bc359131a2548a586088b08220c3097913d484688a10fa4c4ac8a52dc938c306b18222c748ce2a430c970a889e1e4749314943bc7b0e70ce288b115e538459250792dc24cb125e162618495512329a83a9352842dea78a78fa0c44b89f3045448c8711424f4b509b2b22dd2109305a926a581b24e47c90a4624a5387384f8b612c2c85107a1843287d11629c4b8b7344548a78b509e3444594d294b315914a1d250848962232308538ee26e9785b95e2a429d310a7484d3)
(br 98
(k 8 31 0xc8a7e5eca8a369fad23bcd08d8a7a98898af254c8b8a5a6a61423ec88a8ad25e54d08525e28d6d1796342a4bd16964c6749e9372f2494c8ade23e4a5490711a5304248791225b4510ef2264c8a58c22a2d494503498247d2713124a50ca48ef362634a28613262a4b7ac222629aa5b3216e5a4a89852c227cc194904ca52598510ee186978bd135186268979a6186b58c28c10b67389aa2612721caf0a909f1ac499b61a5191252c228c5788713245cd494928a66822d290ca64c9996f12928c698771223348b8a724a184b111b0b766523053a6245ca98871226145a4d303d2c42c54928a5b45157913244c4f4af27e322be8989454a40624094909a4a5610af08b2dc42840a621a41a4c11462f56b0ad9de2dd2309f36ce9)
(k 9 35 0x17e358932045a97914f2cca68991d24949b9130988ea44d7b14b16c2768c9ce4842fc7108b232348a50a790a778a485998227c971192626d8304928fa4481c48930c53c748ef49c224610b30c1242242988779d22524c8749432a2b78a78c215e4b877a4e2f6b08239865385f86248c064890b32d44a52508524e3a4598a1182358db02990a3a4b08a114622cbd8db132bca7a09294e304599611161f4a4a522fc39c7714a68893894926698278851662d44f92712e34593098902344a48af0c124c3495210a1165e8e708930ca19351513446d89d87126a62c6d93f262278948bd96b2b66b4a1a323bda519127a345490a72f636cb70ef3a422c5787716e6986884c94e252748c21264c42f45f94e548344a749d1f0932622628f99a0ee17e214a722e34c214e70912a45bca113d1844d93705b8a74c44897a49c6d8b7986035a326087729a4dcbc89122424c53ac2262584488a128649cbb93717e39ccd13125268a661a226214b16c5f9311aca6a761a4b78a712234c34c930993340ca4c8c35242a29897a24e2f52508b19a5788b931284062124650c21b4529d20a74ec5f94315e9984c5510a52d61e4d29a23345a54928614a938e947cb105ba86236598549a21dc09e2044d9ce9283599f4dc39c97068a7a8f8309623bc4645ed2930c30c688e723e3bc5b0ef4845084897a0c12dce915709b45c8f9251a2136908a112139c4499a2de524428872a2484508bd34d0b)))
(br 64
(br 148
(k 9 28 0xfa3643c8bf10e3bc428d306c9823bc5f8c31ac1ce9899124a5846985b9963444b8891862d46c94e0fa6d8872fca289711236c389250d2214a693d2421d4618d3216bc83048914e3648d09293d364548c10b62148986c8c129632d0b16a224991310cb30c5a8d92263bc5f8891fc364590b706b304cd026ccd1165b8eb1a625e3343587d32c2c8871de44c908891b22d49309b8d91dec58890cd2fc3f89894e4eca694a14e14e4d84da5a22e5f838b16224688d924a5883029e94f46429c4f996186938690fa08532d2f2620ecae2714c29993424b4b086924e1f5190873049894d4dc4485396210a364449512c227c9885b9824d86089f36c8989e8609266946993b2fc0ca8b99a1621f4ef073a5e3345f8b12625344d84ca2619621c8993f36c19653a4a5498a16f276ca95731a29454452a6236c2154f0c249c668b895734a19aa989724e364c09b54f429eb8875a7e54817e4394e3449f8691a632cad8eb24e1a252b0a27e968c88c31b62fc30d890a9294604cd0c12644fd5715144d450a519a30c658619824c54d47c2dc27ca70c110a534758cb24c6d89891a2942fcd30ef1b149cb11456544dc8f8cb262b599308927617e42b020eb304a3029d8d1f452a960a5b9a068cb08b1f4229b217e47c6592e18a1a653af217e928610a50cb10628c5296e668588d914a1823ea660c52dc3286d14b3645287d12e21451889264e9)
(br 116
(k 8 34 0xa78633425e44d93d18a34c3f89532c4c849afa12648852cc558442849ade0dc3c8871b2538499de2c24684daa619602699629e8f98a24c3f96f1de364a911226ca99131d61e44b86927c4944c99a1365886587712a45c4d8d32662f4609b617a508224cb19a528a309b19a4f43393b26e0c5334968bd2643e88593e0fa51885996284184d303b86b42c608931790dc988eb342548a28d225c60442ceb1fc34c6594a1a6294d90a52c43644192d27614f29d4524225c6693f0d65344d8629de6444b57b0ef48c9290e28a16f5a4cd2328f86c88d2c236c9287d26e2544c85391625c778a329617a548a11621b269843a3e1b252847c6b335532dc2a45e8a31368d86089116216c3b8cb10e27c2454b06b1965286087a2243f8bd0a528c2f5250629361fcd392316e224ab8cb0bd4942f44b1d621c529520b145c9712533450c50d5314553c9293147cbf)
(k 9 31 0x1629b9790fe284459813324f4528a32a216468849ac225c4292709e860a36314d29514c4a72fa54cb78589120c12b258a4224a5a50b0a9ade4c86686947c68416e6984d9862d53729a3bc5e86198208fade9e9811a649c77aa21620fe56d3d12747c968792e2c889395118a47c77b0616ea5869a5e0a7142a997948453c9bad209e8984bc9e89b2262855916a2dccb17946c739b22620b14cc66982182cc862a36184276589de1314cd792261968f953142224be96f2165486c8d1132224a886919a2c22850b2262a4ac91f62424aac9790b747d4509e8a731aa59130c2a28ef12e5ec9929e54ccc9272660a524a2fd451ce2d45eb2230254cd910b26a54862860a663e8514c147c3648f86116a1f43a90b344294a990a1574f56d0c28d910a5b5912166646898d4b430432d8b10a2869e98f2f654d591530a91b6254b78d118ac0af20539953146551f0bd6648b9822d4309252f2294acb4227a54cac885832d3d315250e247c4992d1b2b889d892a8644c97893143364a793313d49c25d7b0995c454d810c252d5102dd0b2a42a4c514a1d4448db13b1dc5a8628b717e42c1f54324ca597318618a29ca5996276938970b798aa882a49289b3222549a98a5458158430434c4d8913266043a88b1462546189714a545614c427a368a33162245288596a2f450c7d1b51d462da12f2214988d962519)))
(br 141
(k 9 25 0x588d116a2425b8d6304a789b8fa494b49612961215246894225236c50a260cd4a45898a2c25246092526e548850b1242524688d90c521444c7794217e608779ce15252ca74c433c2fca716b2f42fcdb0b1314b08cd18274877892a625844c965049892966628bd1172fc9b88bad636ce91312dc7389e97d16e6885390a17e36c618872423a45b98226a9b94e1dc588ef0d226c2cd5b093684a782e93534c9196b09b27a5b82cc9b96e758a58ef39c89818ca730cd90d91523bc3f96105d3ac969490a724c3bce714f1f431477877a9243845c2fc8724ce90e71629285b9311d626d6b0e744c6185f9b69483b93129e22e5f9371869987625c1265f89299e2526689897a2545a94519d484449352da1b2c486c8cd16d3acd10ef2b64dc90a160512a4b48909332f4851b10d94953d034a626282c52912e39c779892d222490a9a0b10a93146c8e71a2948eb1491f4428bd1864c89e98322636c5f8971911ce534b8a96334d88b528a4884c8db0932cc264cf0b10b35c57d0bf48c909d2059926548d124230c5aac2328538db19e1365b8bd17e304998a909b3641424d86d90e9b89b8bf252ce8bc9293ac3649118625e2fc9992916e3e86c8509a2928948a144c27aad8ef0ee184b68a12264dcb098a17e3bc588db0ee2f4488d9142a78538539522dc2dd3d13f4cc4dc534b133c908a5a6a1de5948989b29e6c85493329a5ac9a877a7644c9f8a329614d26d4f11636c930b70b72fc678db48d310ef05d2fc3d8eb1b2254608cd14648c4589097a2845f4cf0a926e6d9133a457)
(br 148
(br 43
(k 9 23 0x1a626c2c434c7795e2d4908d923e53c5d16b24215e6c84f98a0cd1749716b29ccb0cb09d962b59a209f1ac4c99924229d6b0c613c748b50f6658b11466089297918a73844c778cd1132a427ce91743091f262145a10a71de32cc309f136152699890b13bc668af1461626197e0358bf16a4f8590fa2e82e9b217e6882bc9f17e18c348831a62d4a916b2643d8cf18619e308510e44c49394f1963043a50b2263bc4c5510a248456c609313440c14c45d1865bca58d119a5f8548b21373047d0bca6e2b65896aac8628a78a717e60854a2e18299838af212e6c8b508594e2fc4da7a19a778610bf0bf3bcb124215e1625f8a7242624518991d642ce916b14e45cd324c276588778d63a48f8c50c313c3e88f9822d4184a711f1629394b0970f21d43e94b11f2346687f4dc3447499627a14ea790a1de1f4578cb2a414e609811de3a45489f99a2c4618eb08d52c214548d30fe25d532fc3a42c4a72662c2928d1614674608d91d29096e131314698610f633c498eb19a4848b8348752d47485f96216247caf0a897ea98a30b592e4c46293d16a4d84994f4cc224498b562415e4589744cdb)
(k 9 32 0x97564a79660d11ac8b10b27c3a8a707a31449caf2d21849e9322fc5f46893d16e5a89b09e96e2fc4d8a31a2388464389324984f4b51e4a6818468932b084c95118a184890b51a4099464a78b72b226c898a313e47c578bf112a890a11f07f32ca79132cc448791a619e5f8b51266846288f8bf2bc4d9520fa52c628312d215e364a497b31245c458a76943895117b4bc308d31265349e9130f218a45c4f8d33ac2f65493618ac9827c7d0f6688751869883f90b126514449590da4b4b4879136214348c533445c629590fe27c518bf0fa214448cd0624c4e9062855ccf1a63153108b144448cb2a45a96f24e3343087510e644429b60e22252102e97e132678c31591865983495e1c4a684c9d20968f8610b324c2a44d84989e4cc8b9271de4c4748c331421c8f8c32266883145d16621c3497d1261849299a0a79666c8eb17e0f24d84da4e12666843a5a19a30d1f0e90541e4a90c51d721c668d21363145495e5b8308b50b53ac668b336cb106093214e18a3046195e14e6588512c2bc690b50e92c4cf0d319a1964d87d0b133c29ea58a919a2e6938992bc33d130d11824384f8af47c33414e62962778ba0d21d44f826c4391f0da5bc698792a23349f1d23443f8b51622bc5d1460ba468c32fc3128f8978af49c549312b252c2e89e9315846687911f112a685a98b36417e9890a0d23649914b19a2c4e909e9d218458937484a50c115e27c468c31464944d8ef322144305310e25e4908d123e7386689b0b10d6528a72a2584334c12322a26c8bf0fa19a29c459522f2ac84183f99a28c45a6219622c32cc552c2a41accd02da6e4d8cb15e1f4a58a70d123e6c9321b252c5891a29a182939590fa52cc9961262184669d215228c108990621c4628cd2143a5212dc2dc4f8a78fe1ac1ac9b19a21c5ccaf14f4c42c4cf044b3e999250bf18a8b84d93128c3058936c49))
(k 9 32 0xb289b12534429644c77a6230c2f42c4c30852dca59b2ac85646b37a6849a8c51829e83445e8c1564898cd18a28d8509b10e1f4d699f0e260c9794b19e1b26896a02e9862f4d92243354f1312663156113116230c5e88919e4d49288527a5f8389590bd364428c594326256cc117e9088f867867a626891718a42c564a593d26226ca7913364cb0b122625ca5867a424ccdb07584b1dc3489127a21c4494f1b61a6314518eb24a5f85fa2e484584a10910fa1ec6d93322e6085b8db2f445c8591f33436d1309898a2f4899591b61324b8ac97e6842846907d1165b9962b22fcef3a41b2548b50eab79252f2254ad8b53824ccd891925a216b09a26843094d0e22f417a6c8a94c4668b0a421965ac998cd146748174d94f41751f0b309933c5a8598d95f40c26c986224564929a21d2d89212c42d6588d12425f867824499364524a59a2494b493d2c24853504d8d13645652113d1c442874a4a162309610b89b2152b0a325342f26ca6227c3443649ea323a5331692328f96e2660c2588b510e334db0910eb2c48f8bf1b62b6a58930ba4cc16b265192a25a92127a1a4264a8a161a2668bd0b30d8932588bd0fa4642fd6124274a8a074ac22962dc4b24644c738932643a489b221352646903a8c32fa2bcd2993464b78db5a42484cba2684a68bd11a17438874a620932645b8eb15e2d4538c324e5886d90a19d29cd9117334a898a328a5))))))
(br 137
(br 115
(k 8 31 0x2ccd914a30c1f8a12be2a218a5c85598a45d392561124aca88834a44a89497e609790b9184c08a90b91de4f4a11225786b02cd29156166608910ab284d912924caf9464c42cc4e49895e26494a32296c582966c9469b85a8bd0b62343c8851161dc9b8c10af16a5e52918613e6886b142908558ef1964845f9022964850b12f12f286286a88d12629488b25648caf98b0d94dc858811963f84d93715e48c528a123257ccf13d04f4a54507793b2964c5570ef3645fccb112172cb8c30d91564ac509972bc4f52f12133c52ca30ee4b85ca3e0a29a28f8a892f4a46284c8a296aca98711f5ac1b2689562b69284dcab25656c96a2e26e4f4c292b11645caf94515625d570afa3e4f84fa961314e4608bd25a578608d94842322acb342ceb0c7a625345b477a424ec4a54512952c52d3513512f56c9b94b4e51b)
(br 139
(k 9 29 0x2ac2d88fabe09f07d3445c84993609254921121294bb07b126589252fc2ac948d619c1ac94ade0ee8582046285da3e594bf0d65f49289cae65bc338e91424388305c8d118a26cbb2162444c9291824642d9c60664c57b0951821651764f84fa723145a93d4fc5c8b130c2c49f9b612f2ac969390d65cc5289323e20ceb1b217b2ecb29610bf0b6948d91c61dc559961961214a4bf8a19314f55726e1866c8a29c6286748644a195756438d311595943656f17e49442d3d07f0bb38c4094215659455d3d1625bc4cad211232cc29733a438cdb4fc4fc514bb2629789b8cb47c17aa28cb23e36c559d64b8ad90b0ab3ac9e8a197e284a78c552c2de2046196b2f616c4994b15712952ccb2fe4f85d89719cc78a5a9e61c27d5f14b20c3f89b1d62ac6d87722c3149c8eb2c236c156ad9761261433049b1432fc4b5191192ec2fc6d97218a25ca90b226498a521363345d82e42f17662ade1290f65fa3e172142be8ee0c128618690906284a78bb1726c8949211364643a8912623ac628bb1424fc9a996578b1314c391f2c654c488a117a56ca192b25e5848c9312be5a44d839139334968d1186204a28ab92912956c5c54f0ab5349e89ca8666caf8ada6204ba7a1f498aae27ab492d3369097617a18a9c92d2fc2ec6c8b94d4ef)
(br 155
(k 7 21 0x2de4f93b1a28f88fa5238c8c83ea9e46c4a46198a069087252909190c61fc5e97e284b50c21964c8b4a163642849d9815649ca7e4c48c84fcd148427e6c8916ac345630d92d432c4d93227aa58909c629453453d4b28c4852908c979256ac89a97650c52a5a2962c26889aa8a5349c874a9e3151b0948fa6d99e25a0fa1c6518c31a250c7591f2fc3089693236485ad60d12ec5a8a30db4e48b)
(k 9 30 0x12f46c2fc5f4d119e1795f4e328632a9788da625a42e4990e34943bce94fcb591946cb09510ce38c9188d97632c408831562e40fa11a389b22725c871922578968c52fc38c4fcbf30453c778cf464294558a91822fc590d90cf2ecd10b116a9088d8831763598b0ef19e508a192f19636c7193b2625ec1c42fd510bd19e778e30cf5cc38d311795a4428719822be5a5250328af5a4908679de74a7e0e34fd0b0a1976b18a192f4a48c92ec38262678a90fa50c6290b1b23a459a7e2ac94a962421c6688ef27c16b29e9a90b2522cc4f8572be4f49d94d28a50c338bb5bc8b05592f0979c6b18812461b25c8a918225c4d90e15c95867a76272908c317e4c425cbb2961dcaf9462a213919e25c7790e2e4a2874a7e204b589c8db1465f86d89ca7e42c518ef2c64bcc7ade57ca1b0e4c4a9a3e12f11f4fc872d62644595f2367584e4bf2a64f49594516a5b498868a7e1826186892929e614b698b0d6284a18e92c43457913f364858b29710bf4a43455330e16a578d927a5b4748d0986366af93130a28a9f840ad228a5449747c53c5c4a297eb082e4b51863083a47709f9a232c6d97e62c5985faa63ac5a85fa5625c859852ac32c2e4af1d625c8b08d1393452117d27230e09f4bcc32be1b2198989561562b85c97e54c15d212ec0250febe93128654cbb17e20d3f05f8b098b23e3b9872ec2fd2904e07c4185b31e28c11c6724c19a2449329a2ac2ec771b22848f8a314a4b8a796618615653c8f8d932a57c968ae5782ed510b31566c98f2320fc9c96a7784a4628831465349e8972e65a4908b33bcaf8db0ef2d461a360b928a27c518c517a46c5f857a721dcef0ef344484c3196146408db1d621c91898a5ab582f4619de3148591f05d54c2bc9310e23e7588f92e48c2bccb10246ca293252d57))))
(br 119
(k 9 28 0x27a1dcad8612a64acb599a29c628a09b2252678a29562568b8bca9247c61894a5a2d626d371291725049e91f34451428ccf1863faae53c5142826693d1a266cc3a8647c929531292761a2908fa2520cc2d9861d2a78ab1b12e25843ea6e16150d511592423352d1610179d21dc484d951461d2925a12a558b32944dc3e9365d8678c30972645a8d11261a273833d412dc6284c9721861865999a166a78588169d20c24dd4912a4f414d1f0a51562384db7626ea189494f2cc484e70932e44dc5a92e5da7e11f2ec9e8d110e264488b794510a1465d94f27614a9eaae2e4ba9514642dcb71624b4b086b18a30c28c6899a2f45085b97250d3709b1eccb8930b70d61ece70ae45c33c4fabe4ec0fa4b5372861ec5091712626e2524d8b61d2c78ab9724ec4dc9494327a254e70d91d2629760b957c338cf29c53c3f85b18a11c3585b89658c9d8a754c2c44ece9252a2839c6294641a6613f19e2946692e264928c329e45c4f88714e19c3f85dd3f3448c92d1167182423e9762e4418a715656c524e32c21b25999f14a2dc668a48a153c4a8be8cf4f460cbd03b9b22c4c506c99e2f44b8b133e2ac528b71664ecbb89529e5849ea6e15f504b094d27a2d4b495b34a64ca78851522f46689733aba8af8ab99a61ca781a4cf4dc5288117713d26c7722e0d92cc870cf29c2f424cb331425c1f4bb2ac64421d4f2e42f4833a51b)
(br 103
(k 9 27 0x8d99911b0a91222648dac2694c0874a664fc968ae25227a9a94b3442fa9492b135584d0a8a29e1b24882d322584998b71714a496ad214f2dca192b23e25416810e0ee3e9d232c4a8b52523445714f3349ea6e28a48a8225a34461b1e0a49614d4571a21a4a101d4d919a314d09b10d24a42dce90e950428945074a6e2a4c899929662c4dcd12a614e99945264284264b31963344a95b2a6144629452821d442a5a24e5142eac22bab21a252d510438d94a4668a123e30cb105d2b28c8958574842a42c45b9624d94b1466c858a3e1744a85b99a224514910b7282b893d2449993f0f228c9593d0fa254668c531221454afa25ab08ba2644dcb724a54c2e2a2a9e49c2c59108352c365330c3684265611414a4264610612f45a51f3a430c174166589b22eca083a87232cb08a7564308a21711362a4b731e30c489611c45249493d46c24e5842454510e7493d14646c53a6a04ca8a9a92d2be5f42dd290e70f22a45d9295648fa320d94a48f85ea32a888c94d3121ac4dd2b2ea52c92845a862542dd1b14b1469a85ba3e6889e8e94846509d962464a58589d22a46c95108556450894a425283452726e2b2a09690d21964c8cd10a25c1a4968cb10a94893a3e464e3)
(br 115
(k 8 26 0xd14dc4dd272cc9588b1331fc28d9d1375e4a18539422f250c5087f1d65b8a4a3e1a25489709ba668c8938a72e44f45997613d464bd14f27e27cc513d1412864949eab22f4a5a8a25626e6894f2d210cbd96309f8b73447f28a4644ad2d0a54cc304bb32c5142947583395626cba8a79169b855aa2296ad8a5a862e44b8830974ac518518bb1fc8c91f3644fcb792531226ca794323e2244b9791425143c82dd852a45d8b93341666046099128224c205452569f825d3f5a44f56314e19a1769f93e24aa888b06ca6e32c5c9632a225c4da4e1633344f9a13062d4598a710e5bc4f4bb1d68f89394913722c8ca5a1a22e495a6623e5184dd3f0c127d4b4a42524d8d914e8d845825c3ba7e95917095b1650c599a2256508a294e2e4cb91b2de27d21)
(br 144
(k 6 21 0x4b96ea18a71d665c69a7a38c4385b9435fc4fa2e4ec6c92d0d9674bc827ea1a2e2ecc58a710e5fccb0cb2cc27a9f9572be958614b72c25a4a598b2f25b4af95b5bc1fd49)
(br 91
(k 9 30 0x2943642cd411fc9d9650d952c94894a7e4b44f84f87727c509d20fc4a8cd27a14e49d2915750413e65b3e1c6a58748d609e5984daa628a3a4970c35fc9589390e06187e1d2bc8b513e4b94f09b2ec32d330bb1d23b85d9a20811422e4589b24a45e94134c214749334f53f04b8771a64fa3213e27630c4d92e4cca78bb1a6b784f8b30ee2826c93b22c34a3b8c307e334a08a12de26c3594609b13c6093d3ac5e44f86a53f4a47196130a4644a8a34b41b227a36071282564cd2523463e8b510e294348d30cb46432ca11625bc428598a730427e658851a2c081597a1661165047d1862945652923228cd9087252718b29d646c7f4dc26c4a86b0ee2f465987302264b48a2a6e09732c3094329e49ce91372a413cb904f2c409e949a25842ed1914b27ea0862a5a26e52c9982392e34c748eb24e4f83acad8b912e2f49b14f38d6f0d9196504a19ab3023ad2509f087364a12560ca53c5fd2b0eb29c9385e9c646c7f45c2f24b449a82624b299916220c4b97128a58c5d8791413644fd6905046456f5a53f15261407e41a9e6946893714e2a2615272c619a968bb4a45046c8689693343c9635d44f495034d4f0976dc6dd5b514a18bb94f176a98d8a5228253d5709ea7e9b86156b2de29cbb8a12c65e5273a412e5889310a1fc3c93d2c6344969c63224a4a308b96f081504b2895514ba963182194b88d11c62e4a88a34651f)
(k 8 28 0x7f0a94a42644f8a5a529b9911624945084f9722525ac408a53441ed2d256544538bb1865c4b294533e24cc892b097505291421d66c8570a72e44dc58929256608a78c11e420c4a48914e5043b8d92569689516b5248c89486698634ca311912e9e832827d5b14553ca19252ae4dcb693d29a4092b0ae2d29f949145504525a113f5ac1ad6f0bb54c3349317274a3e08753d1b0938fe464b78a327e7185c83649f32c4a4659352366094b1062544fd3d12927a8f8a109f09747cb78b92a658ca594324a22cb094f26646ce909b3ac2b29b865a523344a8659d22e49e9a609b27c24d4323e27a6594f46420c12ccb2c6584b78871164b4a583f1864cc30c7f13650c8d8eb1ac47d2b1430fa3145e89314232c4a94f2c222c4391925a49ce309998224c4c9751222c4748d30e926e8d92d29627a7583f94225c2ed1f12b49c7194e1194cc6693f24a2847193d0a13ac9391b34517)))))))))))
(br 140
(br 129
(br 100
(k 9 25 0x126314bf1252a4a58879863a430c871221766d85d8c34ec10e54a4e1761125fa8a1d22a4439961762fcef0db2642a4cf0e71362625f8bb0a30d9254778e90672fc8f98611f30c8708f98645c5f90719e65824a2a9861f4890e753c51c878cf0d91ec8fa4e5385487397d26cbd05d4c321650ca71de41c738351d61865289894610e6782698a2141462f8cf24e5d91f0751251a4a98331331064944990a544628a29ce0a69d86890e2444c4a30a529c2f65953322e25c4398606a54ccf14547cbf05d8fa26c54cbf18a47caf1310e56511626492945102314594be8cb18ca392722e43c3f8ef14e23e4cc1695e14e4883e88b08a5449994a42ce927429e19e4582894e4ecaf8990c22446890b0e751ca51021ce0be7485191f2fcc304e9864b8a28c321c3146c90b2a657ca38a71864d85d90b0813648f9de1b63a52746c1a45d8332621dc498a72fa20e9a989186b285d2f669c9c93529646c6592525653c618af504a3829cc32c624c7582144c8932fa4d4758db15e998fe41ca7a2e1ec1b6538bb49c51c538bf21c41c970a38952ecef0a71de6c829c5d9333a4418b32ca53ca38294ef514658a31368595626243c9712224c2f90f2865642488910a5442089994e5f89933a2cc2ba60c60d6528c42a3e1de47d471410f626c438a509122c41ca311f57c4290f08912629caf36c36ca290f26a5f45e8911461f4b09ad30621cce8b349422c519830d62ec7398a06197e739371de49c358a716622c4b8875d436c5598b1462865f93118a25c59a960a743c7791f42cb9)
(br 94
(k 9 27 0x1411d20ad1d2529b131a0e46286caa2a286cac25c429c7389e8e9296156208db22c4d83648b17e36c4da2e1b42ec53a6626e8784590f1d2628878ca1363a874aa298829436491514b89120cf1ce45c8f08f49cac94b13e3a4204a70cf16629d0b12628c328c526439c4b853a4e608778a7216594448930a72a4204d91823a43a4bf13e1953b0a2a7a26e14ea28cf26460865c7d4ecb69270d94c42081e44098233d59028932244c50791822483153723e11e7790b2565185183ca963bd6108fa7a27a538c12968d87791714e4cc4d8cb2561043589f2ac5f823aa249c598a327627cb288b3025844ed314dc27d4b0b613eaf91707f13ea0823c9f1761de3f8e226e5f828cc51de55845c8125c57cc10ef1561128b88217e4ec93a36749860a791e47cdb18a1042acbf18612e49c838a713e45c9a9410fe24cb09d23049d8a31665784c4a893539c3495f18a42cb28ac8912464789f0ef52c3bd610e75044489308f47c14e3c89f0a343c28cac9de22c9589ea3e2b24b98627a3bc39ca32ac23e359a62bc14e98861ab24d4c08912c21a41c54124a16cbf08f94e4ecaf86b1264d48b88f21e11e838670452fc3494136cb9)
(br 154
(br 82
(k 7 20 0x339864e9221227585117d2bc9917636c2e97509d2fc5682e9b24e43bce90eb0d94c4838e709e986308bb17e2a4ab07488930c2253324653c3489f1ce3028586113b2a432cb50cb16a2a4cf0e936426eb89072ec9890214e274408922622b420c6d91628c4c47d0a341c5a8c30820c24c8b32664e4b9)
(br 84
(k 6 13 0x17252c27cbf1d215a439792ca3644e84f89997e364b291f0bf43c5984f996758448c512621c8d8ba2bc678db)
(br 58
(k 8 22 0x7927c3f8bb14e6196a58462854cc1244738d319e1ce5d8872045f8db09909110251afa53c5645f8c50a710e1fc998c31222fceb09a2ccab0c36a42458118b1b53424f99d07d3bc8793d09ea86c081c4a097e2451f0a742c084b30ac907604b491f27a124cc97534220492939314504489ce17e17e8f90f0bf1a147c9994e23e8b88391f36c564870db51c2cc8fa1631647cef0c34f442c5da8217e1f46309997e4f4e7304b90b91b632c5f83e976172628cf0b32646195e10f30c778bf1ce24c4391f0712ec558619a633c5793a1de47d1b0304a747c584c50fe28c4b8af29651c9e91b1993161728b8971763bc7585c9ce17493048aca558559961026185f93a33d3109722e2ac678ef23e39cd9)
(k 9 30 0x6c862a1e13e738ba8fe25c958ef2be1b229c4e8b213e2747d15950c22e9ea3e13e698758d353c2e44f58b166514af842d0f34c21c9d0c345c22e6189f3140fe5399653c186859d641c30c77a3e1124ccaf90729e31453861a3e5183bca591730c609232be53c958cb266172a39072863193218218630ca724a9b8b5264af8a310656c9594f0a22ec8383e9ce18a6c84fa8621659a7618a988264a589f1762cc4383c9825c8d9146274930e72662be619790910fa4f87f0913149289d2fc1221224f9532be51c4b9861fc6991f1763145f84c9261266c85f9ce4c46909e97e1028f8a32968d812b51c991de46c8f93130ccf0358993bc8b8cb1064c421c4c8cb29e538eb1661725f8358d2266839561560cb62cbc98128a408a298a1a406b30ccb2d462cbf09953c265430ab1862fc7d0a31828d818a609022448d8d30d250c5fa760c130c8f8a32823bc559660c319e4c95a27a988ba0550fa4c4811262aca293b0c32fc6c86914515646c5ac8f97e24c315310d24ec329222cc5a830c810fa1fc4394f28a1a44b8d31662d4498d917e46cef0c117e839d211f314b197926645ca39410e24f43f8d319633c2e4871566d85c8870cb274af))))
(br 82
(k 9 27 0xcb172122938eb04791b2a248a8a2a29c82443c8a28d649c9d9323ac3e92b30cba823e61aa2518bb12a0e25f830d37266104a189325648c5f85f8d3274245070eb45c545391761863ac492761228d9d243cc325648c8d8ab1a64ec939390cb41c7389e95e5d4264db09d33c3c8bb1532fc4a86918409123c9387d30c4e86995650c5d8b916a6c8489520a730c548cb09245c9d85390f2a646c3c8e713e2545193b42c448bf272196a88bb4b434c214d90e227a0ec678d21749b81d9521b24a8678bb36c4cc6d88b1b2172698cb08410a5c8bb0f21fc8789f12e2543904e8a25189e91b5c448c8d93b2a6274e915e1b60a30923c8a72fc2fcc31042e443ce951c2fc1c86d9752e4348e91472bcab1370a72fc4991b15233ca292217529d894c428c1ac3e89d90a2a69893a2763a89eae6312558210bf34ca88698c33642142757145c364ad17132c17ec484d9ce9188fa8e11f13a618851522e499038b122fc950a31711725f9260a32e465a161172c647883aa651ca793b0d91f4a190b52c29c658a90714ec9190b15a678859450eb54cb534409930c2fcb91ce1dc6d97125a0ef30c8b9562bc264b309932c14621d511d245c838e71b62bc9ea8e1a43c8a22d42ac958d308f2743bca710607730c55a6613aa189f20e39c1567495e14e98842cc32cc6d84f97e17e499222625d8b28912a426449c2653713a4ccc30894b4a18db1332fc3c86596a14e5c842c839d25d8428920cb29d3110b2a4810598cb16a5f4579322ca2497126267825c778a706b52c2449530ca18ba8810ba4dcbf09d2a4296859661d6498a98c333c06c29ccb51406aba96a1022663e8a90a26042a8618ea1acb934559)
(k 9 37 0x5acbc89b95d1b2ca88b1331d42ba99aea02a1d4c30752f24e8af84ccbb2fc4388b6b42d4498ba53c2ba4f85f11649cd0a3e23e1d217e5caba6d8a2883a3e55ca59632765649394f1de1755114b1b641d470b918623e75a1605d97eae89b8c147c3f8ae9d20c2bc8b09522baad94721645c49cd90b953c77ada08a5d452cac8db08a2a45685a1c43a96d33c1b21de7497630c60860a66be89b87389897e4dc62c8f90e5c93b24e30c3450b0db54c2fc7f17527442c5d0bf0bf4dce915f15647c9711f18266449883956114ef0951822d43045d36469c438e728e30d1b0ef1d24cc4e861af232c6d9435f43025699e9e89e95927613e758aca4e2e40fcbf05f93ea185f9d215241cdb4943a42453d14619e5148f94730c28d7d11f1f45acb313d48c4d8478be9962acaf06b13a34cb90cf1022acdb0eb3044f49d8eb15e33c93055818a1e3bcd197f1566186191e4946896b20e53c9392b136538eb67451caf12a36c29ccb08f4f43bc7385782054711e1227794e137244cb2821a4c31d62257906d8e729c658af50c34c29cc124c05d0fabc94e2244988731653c5789b1d62546d9431fc7484e9520b92742bccb112304b50cb1a259830c06e6da4e2545193e2cc4e840893922254598b523c24e4f8821863c832d0757c0dcc10790b32444a9ce12729c418d30a939c29cab0d21049195f13e2d4518fe628618939660b65194304990e5a98b1522bccf030d372ae224b514620c23c9b2a23043aca71523443446589d1264f4b315b51c304e706b0b343caf8e71a224cb90cb50c3045ca9e2b653c3ace71966284dd2d27a1fc92896ac22a44e8a71a224ca79de0ab30cce94318a2cc6594f2ca5152b01869e9654dc75a1e26e779454ec43cc59a61ce3141ac759561fc879431de12d5319e85ab205a9862cccf46c99)))))
(br 131
(br 100
(k 9 27 0x15eb297d544929934ecb79390e22ac4798126e2662664bc9117d0854cd511514f4b910f30221e4d902097a665c89b50408128cb934408a5643d946272538e71c6ae85394f2821724ed332ba2a29e8a8ab213a6889514f26c4ec812ec38c544b29352de294cc8d126e39d4f4b45047f0bd9724b8c1135112084a184910a2eca898d2465b4275614842faa481f4bb09932c8f8b71d225e228679b60cb504c116153c365530cb29c5450f574254978a72a631e54d49057aa64f47b14133e2e4a99b6b286786caca47cbc8e315e1222e53d1a43bc478a71562dc74887aa62bc5ca660452720f632ca7a5e3a56113a1a44093d5ec5bc50523484244c79752b253c5d85d9415cc658b7a9211ece9791794ec6d93d141545250450e34bc659532765e48f9a207d5842bc8f0c52acca89b26e1a52d49c26a49c2652d344409a10cf5842f697a9e3144b493aa2312b586912d39c6c871a1629e9e86c90b3045848593945c55c6887d2c25449390f25a3a4518e748421e9a8a8a7a4ec9c92718a92a2618210b364214b725a5b4b288923c418d108126423c950d925c4884d9961025185197e16e25c6c84da6611e5487b112a98db23e1b65281741ec4f10645cd910a28c45c930892ec4e4a913225c8f95e12f1dc4195f29e43c3f89b0772f643c89834a2e0827395e1523588b96523c485371460af4cc9398109b32c4a9212dc4bc3d8a911253d530611614cc6894119647cbf27425e6291322e2caa593d12d204608911a225e909270891322755109c98aa989688ba9654d0b14124e1266d90b2f6bc847953102104ab8af0aa2fd332ac0c60c65d97e45c3b8294bb13c4089911f28c2ed130af2266285196e0c521e4ec4f26647c3192616e47d0b05191e5586284797628cdb2e4eb)
(br 94
(k 8 26 0x24224e2647490b0ca4cc7188bac26344846da8247c504c55156115a214349930ca2dc248e92725f450450471122564918751462fc9b21e53c4f581322ae84ca5a2a624525033c9112e26c538bf1462ec8f59426c4f84530429c5287518a1522955917e5585854525a30462965272494a49410ca9d849ce30c128c58c38c8f4bc53ce902d9d2558b0a422fcaf055982314908909022653508113b3646092f1592bc2053505d8f61d4a516339c1ecc5074ab226469062a1e1c45596131228c4b9271823649109287d2ec348a918a4f44c891135584a5a161321b625a71927244248e9156b2a2610224e42d212b2594a08a71ce38c5589095e10211ea092128c2b290a2614e5949297e2429a8539b610423c5f899935246264a31b64885152127a4bc3d93b1362fc4c82423d90253897a1644c6da860d313c5783d10a1444f92f14149c5184fa1e4e4c514127649cb192147cb9)
(br 154
(k 9 29 0x2665f8674c094b12e538a33ac2e45e5430b9314568590d651cbb0c52443045fa260d629c859961ce32c4b88915a14e5f89a3145d96b0f2244a09812ba6d44584d06a2b4b92f28f8899c60933046593711f4853d0bb0bb1d654c7789f3043054b0d64cc9e8971220be5f8cb2ac2ac43c8f97e38c610cb17e126b093a27a21c9091f12e28c4e86117e32cb709305f9265c84925a2acd302fca593a22c5188721e2b6969d61d68589728e38c2751f175312308b71726882a50f242314c492533c2e42e5650794cc3ad2f12d1f434d471a214e48862a762ac18a7590f266518629b6216898999574f436c6989728a32d1f0b938c679321223047592d28227a8f95e0ae8aca861dd330913144c8db30229e878690bb39cb912e5e45cc578c52ca574658bb44c39c578992ae1a4998b2126358c58871768f8659574dc2a6a58652ea6c4718d11769d820471982968998a491f2e41e9b12fa29685899a42296c0862a6e172878738db28632c4e85c96e9e86097617629d2d0bf25ceb0698db1a22ec719531de2fca19b51431c61f46293e59473824cbb44cb688f94318a9d8cf88b2dc2bc50da5264b909f5e5390b918a484bc8172b283129232c450bb39c1fd0b13e6085c8c525a4cc418592f21745f8c20fa4e8969221a24b86b061264ab1d4304908ad16a36c4b9650d22443144ec514c50bf47c96849a662444c9024f4314692ca1a65a9d62bce911f10f2fcb28b08bf16e7594f2b24dc3b92d0b51729d8b0a260812fd7915e1721d85389217e558591750bf5846b0b09724f4db16132c102658691b642c990559524885d8bf3a44b4286b08912a48990f25e2bc738e92725949099e07d44c9d9c61461969d85683e9722a43090e1464e85d14f4bc908bca2617275889a861c62e44096a1d623e4e8baa664e45385d1332acbf344a5)
(br 160
(k 8 23 0x5f8d92ea564a59ad0ea4bc519251b650c9e8a5a7632c23e5d92124a0b52ecd913326c719531a61365b85b9721729e8359560872e4db02ed955142287535a6f47193d4ed271271b247c3653d1744846d88f23e8b8d92dc514e71460d69084721645c3e95f25e13e39c8f0e73141ce858c524a5586cada2664bc9314526628a909813a4605431b61b639ca895b1454851f0559373a43a4adae626e5f98125e28c6d91f574eb09109f2dc8f86294625e5c88f83711e6d88f8db5b4514e714551c4cd490cb1467181fd6529255c658e326c77873893a3ea98a4a4a1333ac5652f24a85849c911d64bca491f4ec26c13619d270dc4187d0ee344498e726606e3f88f15a34c5194933c47c998a5a7257806e33d9749c2b45b8cf1a625ca893b5ac49d4b11f524579a31ce3bcc086322e54d3d2644e4a4892a9617554ca58ef33232d451765454f)
(k 9 32 0xb710a2446895125e27c4bc4b12f2ac749d644c8794727a2767186092e24e3e87587a1d6304a31131331a23aca32e425e628a9a4e27c718a31d244c87077a4e0eb304b714618a5c8e721e4d85392d25e1eca390f0b738ca489708b32cdb0eb2163440a2b29491b6314b913632cd309b1221046085110e36c314d304a3445b95224e67850cc111e44cc08cf1d62dc968a91ce32caf02a228972584579917441e8952ea174428c0a5a164448b52f207d28c8985c9c639ca284eca32dc23ccf0cb19e57867a5a2d46d93211e21cc587f5452f21652c5793b28a2ecba9131121b6678950d35ec39cbf07d45c688c20cb17227444ba2cc82e4711e41132bc7184f1a228c859324885a8979720e47195d1174b43c89d322344bc93b079514488953641466c8cb13b2dc5687913a2bac892d15e0cf5ec65ac211e5f8bb09c9162745f8972162ec9391f1b61e4b912d684645856240e22ada1122264e909908b15665a7a1752fc5b8658d313e1f46d92f12e2fca71d21e4448689520a297e9988f24c4bc65a7a25a32ce30bf15e1e4458e328a1c65486893e678698cf1d62248992f1228585495d25a544bb03e945226104345435442a8891b62fc408bb0994f4b083b9521e424972ac94a1962bc5d8bf15a2a4629a10821845c8d91a42ed21)))))
(br 133
(br 117
(k 9 36 0x18a8b8d318618cbdab617c299a31b21acc59530d923c2051f10e15b47c9714b5044dc9b11f4ec1290d22954f1223445aa6e564a096614b4dcc58c31062644d8a7494a48b791f544bf94318b15626cd18630ee20c3f8852ae4eca1a660a74f4ab8951924cc9d8972de16ea78e92a6504c7a3623e14b264648c14dc9aa5a13725a5749989545d5f135146504be87524a564a88b70a752c9993e13e45c3255f16e5848d95926652ca493b4844dc8fa5e12618a4784a53b0774dc5948524a4b423c54b0215355cb92425b85b8fe0813048713710e2e44c8811a43254312112f23cd9042932688688b727c4a51f07716e1322dca70c124c348c91029a8a48d911227c5686ca4a29c5a92e1721a24f88712223cd095f10225cb28c929411e52c9d9662428f95f1060ceab84b91f21c12e8f89e12ec7847afe29c8b97b1252964bc9493e6185c8770b9264265793162b43e89e98a30c4f91f042a9e45d832424bcd343c2ac47a2622614e28a898a321e1dc4d88f5644a93d0c164434843c81226c084cae21c43054105494e2e44d89490a44c569a214326e57ca7895564be93d0851d4a09664842262dc813645046105393d3043885d286274484b313d314568a90812dc244694d42049707513509f564a0887204bb090a6a4b42e53d2ca204a50a327a314a08c11132e42e5211025943f8598a94dc5d84092a17699847a362242dc9d324e7)
(br 137
(k 7 20 0x931061464ec4f8670c315f28d2d0bd2ae2e49493d2ec2da5da2e778d7a9e146598cb14f33d6f2ad5727a65c4c8c328651c5155f1662ae9d88b93e32cb292b1464b8a397b11719253cb897a4f49495123c32c5bca294f326678d11169b8a291725623ca792526e33c9a8948c911e969ce13b3bd2f)
(br 97
(k 9 33 0x23e27d0f13623c18d4709f38cbd88b2b606143cef2be1de5187723627a2ba8f91b1c656c3b8519de5b89695623e69862c749752be23d431434bc6592e28e50cbb08fa6a56cb68d32528b85b8979dea087193525248469887a365d4afa962665744197f1664ac7188b30252c26420c269822948b96119206b52cb18bb0fa45847ab63145992b1c6968968c11565f4719471721766492152433cad9a61374b50f1962ca26e32c8f0991442744c902254348791763142dcc918b0a2c08891d216e45cc129216e5c8999560ce45c5b8a88a527ce30e317222e538830ca16c558a3244a0896a424289e94926e122ae8a317634c2154b13759445c978b92963a53528211e9489096e1326795b2561dc975647799530e68cbd9211964ac5395b4b4a39752ca64cd389d2fa58c5c95f25e28c4bd1b12e50c13e948ab93d2fe50d3714b4bc909610b746c50ccb14626e4ba1e11b594b192947c2927791b2ec46c344749de9283bd7f4cc47ce34ec52c13733d1b574a492109e51c1dca70c64ac8b8a589496526ac089e9926844a85ba42584a88c143c2e44a94b0ee2d97b0ae91f43d630cf21e47cd309b90f52cc797524221eaf98b1d24ec3f8cb2b647c9f087a9662c33ce94cc21e2f43b8748b69b92906494343d4b1292825dd1f11f61c4dcd310f23ea392b2f62b264d6311f2be254648a194b0fe194558e312a4ac94937364bd96331e1968789e91e34d1711f0e933c47d0f46c97061137292a589da667787793d14e2749d91b19e23c5ecab87499e156278a61d24d8b70e924a628c38cf50c45c524ef4cc47c872ed45)
(br 182
(k 8 21 0x4ba8a408ab10a23c99a4226aa595d0b33444cd4f11f654978c59612a23445192f5942cd59294a08c114b11f1455bd211451f430ea0b165ac9988f028a7aa78879215645151711b15943c90a5e14b29ec09bd33226aa2890ab24cca888f6744bd6508f946688c9282276909660f48b8ab05e92e33aa5a8a23c9988b9a611e4d8778c22b2484850d358c6b2e42ca4ecc92542cc22e53c4ca6a564528539a65c8cf1961724d85c91e172484a896310223c4296525a11ea78cb19e5745d941344b889d8d2438265351562ec5997d2a2276649592e2304a0af2644bc8992ba2cc6494a4f48f8b530211e488c12a21924e8a59564bcb895928245ce9)
(k 9 31 0x1592663a434496a1e47c5997509d4845845aaca14e3445a8b31a653d1b09d14e544c9121133584bd0cf1327195932c4992d1ce47c7188f04215253c8f8e71c6625791564f4ca8412ca013cb5264749963bc739612442045115a27a5989e9612f412274afa08b244d9074ac24f4bb13714f4ac8f84ca1e4cd5113d184196b293d2541d28f8e711e43c7792b2b29087791b12e236478b5a42544a789d15613258474aba2969989e97d45cc9514544418cb0d8a5a688604991562cc3f8c9146bc8bb0cb62c3bd6b2ba13b43c648b325e2ac518bb2a2a785a4d13168d8a7ac22c2276a788f25650c9ba661328ba525285bcbba6e584b19430a885989132a50c4490a25c634c15644d423d5952c53cbd1296144f4564d12a26445e89f5f424aac9611b252c56d6360c29e314a31121465399226a71a1e26a4cc2cd4f2c258c718ab176544479de24a296a7a362664d52f087ab217a314479252dc6492f1b234c558bb45c2d29493547c27a8da8225645c5d96325e4ec564e713547d651652664943bcc0a6a14aa897d1371deac88d99225c97aea1922c216a8795b28e45d352924ac978caa3e2f439d2513624abb8a1b161ce47a4206d204315291822964c84c9c629c739330c133e60c9d8e72a22950f08f2ec8f93d09ba965e82453d3240d950cc58ad5f4558bb23651c50d352822767786c9c62d46092b23e9088f85ba9e43cd3514b9)))))
(br 160
(k 0 0 0x0)
(br 137
(br 148
(br 135
(k 9 26 0x5a9c630cc318a324568b5196678eb1820d6458b90a91844e81b8fe1824283f97e0852bc9296f28a5745c8bf0bf55c568a32e64ec0b89d51c2bc9b9b215e1fcef1310f6498a38b91161ac4f8c126232c08b2145192d55cd10af3a427cb30c326a594c50c31162644e87f4dc2bcd909924c5aca39b61361ecb29920c636ccf19c27cae86109e54c6d8630cb1fc33c3734e2cc14a2d475845996238b92de18c2a4670c22143fa6e1462bd870891ec19c719de20c6c84bccf1c62e49308913e20c498af2fc270cb1b21b29b87b07d4bc20c4c9864c44f91e11e2fc409512c22b4a38b507e2e44dce91661a251cd915313e2cc5152d276ab83f9573042145494f13e28e9794b2bc3649293502298a1d456cd91c6969570b52bc978b286899e9d8549120c533c5fade28ea7b0e30e17eb29260cf1c46c9251d2104308511323490e03dac2c492f31a4c49d91b12f56432d692f627a32d4b2a21b6ae8db9a323669cbd8b325e4ec6795330c3a4bc93116624c649512e23bd5719727c4d49d95323636c71aca1861862e58b09d2cc2cd5317e172648659b627a718ca865af2d086d8b91824f5850d11b45aa6e2ae28e65a8a4b85ad4b0d10d132c54cb32622a26da6e2bc13261a7a27aa78a8afa1a2978a8a8e12e3bcc112d30aa2a4e07d13a648b91b2204204a91512b4204579713142cc619821510e42e4c91822b46c85d0b92042e4750da6886295d4c4e7)
(k 9 26 0x978e3055d614bcb8976574c08aba7a1de458305174d423c9e9d613e6885789790e518bc8c518124c388d9093344e715750c2a41c4d106ca2e24c55ce70eb20c45c73a9e0fe6587398636c812ca2ae53c4f93222e2b4a551425c6499b2f25a4618ab99650ca997305c9d673a62176ac94555cb29810ef2e6b899912d54c3f88b16a25e5c4eb2fa2ae4b92b2d66149295d5445845ed2f13e1ec928c31323bc7399e16f37e39ca9aaea3845cbb04949745d4515e1469a98112f58445d3111765c4c55124651d6313d07d51c9d84baae1dea282054733cb196116a574b28a28c916a2e44795718a304688ab17ea78b089713d16553d5732a2e4574e728e978ab8d10ba574678db26a5ad3146c24a344579611d21de27d2d2862fd172761d6359511170fa3445c8c92a661c4e8c522c5189696617e8d84b99e1de618e309299e45c45a8ea5816a3a4649761768b8d929639c1f45f94630c688990519ce45a5a25c9887f4dc5e4ae8ae89f13150ca584fa8a53c77a2e23c344684d912e678ab86c9de7186d86789f32c77ab22ae25e67aa204f902224c88c33145689d1a2364598cf0eb1120b33044ba8a2b45c875322274992a2246b28658b31724f4c939c18a5749907e36c718bb13625c29e7389f22e4288b9962b4649512ca6457d131132594548989b25785794319e4c4a39375841124f8e717933c544af0af08b29652937326b084d8af36c5e4b28af28a628678af38c2eceb4b527))
(br 100
(k 9 30 0xd111b1962cce706daca30c3d8b31968785f94624a4b44e9212bc2e53915927a53c918b7aca21ea3843cc55f41f493272a88738ada1e1ce578932461ce495472421ce9c8ea2963b865898aca4b890826caf43c278bd09d28c3b8c10e72e46d8314c32fc9c82c92e2ac499121513142a52d27210c46c931313452f0ab17e4bc9c9630eb29651c9c95e625171310be92b39c8798a13a8b98949c32c3ac4398a3585d5792621acef09e84e53d2c256d890cb4951725e28a9a89c9252c2a7820477a2e22ea79874b4515791454dc24a908c525a5e46096125e938acaa22424b4939a21a23bc578a8a4e3d8968d159411255857a4e4d42d9392ca21c2bc971464dcc312f1453451b2eceb15226cbc96b1462cc9a9512ae30c4e49695611ea5857a4e0af23c7d0afa2e51cc193562429657916312a28489252d666ca88c12f224aa99de15212e559021de22849c50c8f2a2928f609d2bc4d95b1265bc548b343c25e544c097113a5784553c30d3712721e5d4b194b2725bca29371d628c5d8a3ad6b2851c8b22e1469684e9864944854526e3049a88139c43c51ce71768d9b208330c9786caa60972ed250ef21c30c6726e31233a4d46593b0f65d97e28eb585f91e594294c59251722fc36a1e06d3bc878830d624c65877b0e23c93a960c343cc515725a24a8793b1764dd790bf1de8d89294610f32cbc8ef26421430c339de12e5d8cb344e312718a4842793912e1c4a29370932a42a44b9c62f49880fa5492e1ac4a88329e1592a4a79364082f49709746c8f10f2fc26e8d9272cc2742647b28c1f46c88113a2bc368a32f64c4bb1251c60fa8d927176176408b3344cf)
(br 154
(k 9 31 0xa1aba32c578bb24256c3b95911636c95963296cb8ef06654ca28ab0af166878c51b232c348bf1023acb19232564e4a58bb12e2de978b92b60cf5bc5f96315e22cac94521e53cef61c5593d21c4bcb29a728aaf83d9c615312e2bc7b10f4bc988d118222c2bc979b613a12e9794532c132678a51142c28d96318238c9097615e5c8ab0cf15e38c2f5533bc0fa5c85a9824c46897e12238c3088d89113a5a4568ab2646c8c526234490ae221e0cb1eccf17e21e33d2f10e57c6290230217a7788797e2e4629530cb4c4690cf143484ae8d10ee4e425d1b28a2f45c8ad156236518af976314978a197e61a8e0e343c9793e14b43caf94f15227c598a58bd5bc559212ca25a43ce30bf11221c4ba361c6348878991fc17a8da5e19e46c619b209f38c6d91621e18ab294705b4bc43cbf2421866c8550bf1a49684b9c661cc98ab10e65846c46d2f2a66786793e484629760bd17e4bce31a251c3153d1b2b185f9d69b8628ac9d61891ec4f8a292d2e2b28d10af364bb0af3bc484a186b2b62e45f8eb52c56ca5a7a25a978a393d30d170759b22fc6585f99e43c274529661b2568ae9752b227cb295b28e46c5f9451865c8274b91a446ca906c9865e8608b92bc59433d6f15e968598cf18250d3909117a156609592624b48b8af2e26c492939314e7)
(br 94
(k 9 30 0x67a8e25a30462aa256c4b51712628e56caf17e15ea583b94626e4c50f1271829e85745452543c9684786b0fe4f52713e33c51cc50c54dc15e60a622628b9c6186a88d93324f45d8c5186939310ee27abd893a5655c51da30c799ea286793130258c459971763a4c8957574a789393e28e3644c4cf2c22ec95a6e0c349cab0b79b236c9b8e913238d171170e343cbf02647489f1444d8ab5445f9170822a4495944bca9867a8e2fc55a361450b64791b24a58c598c10ca24a45cbb25c2a49c8578a933c2648105694715e288912466c86cb12304929ce2869082655109938c2644f86294638c30c4c90a8789d9761ce27d571472bc2654f0d913143c9c8db2765649189313e38c5d9162624e49696d112364262879162ec5793b29e548ae95115e30c33cae9850ca22d393a421e3b8e72f65842a51b4946945d93725c1ce9e90f25a90ae224207d43c389b1312604b0aba3bca291710f1c6938579b246c4b97216b5441d246ccf2aec084b96f684a787d04899eae84c926584c688daca484459170ea0c4a8a5944c9d22bc878e727a22c8b8911724485c981121514ae8c09222768d861a4e242b68c495e4bc49d651454e4205512c20a2514908a3a4ad089e90f5c4d90e70fe2ec28cef15e43c4f89313260862c5796549c1f4a28a54e44592123625e8783e97227c55d3b19e4dce30879252e4558a31272bc46ccf22e3a45d9393157d)
(k 9 35 0x584738af342939512962245588b17255c778a315319e1722bd471de56d0f14324c2bd2b1823ac13426e6192f13e719532b639c579311c63652715d4c44994f0992d4518db1d22a425e8794b1435ec9599619e25e24e679c69c8679a22a64f86190f39c568618e72ac75852c6599e36c4f89315a2ad450e32fc6845f972b28718d90a32d45c8ef1d62fd231612ba1445797619e18698a36484a509109133c738a917214444a4a28a1b25149894a22c908bb29e1948d9254ec38c1c633c7389f1d26193b30a5f4b79632ea2728d8a91312bc918ab15a3bc344bf1392ec75921295710992a20cf54c5d8bf12653c294d127630abc86ca863a565182968a78618b91828784c874a5a604cf04d3bc3488512639c81054a4e05c9822cd5119e56c22d2d276739812e262868825d310c22bc6889108f2c23445c89d1b66a44f88b1c69385f8af4b44c55b0a519675aca0b92945f8af13a25cc48eb2b63a87190252c6092508131490a2e11e15e6188b93113a43cd186b0af50ca784eab2684438b92f226273842aa20361ce559372362e4719a21b244893242528db043ca524e2bcc31b66786795a0928bda4eac8ad244a39890e245cd08d9242344b504794a2acb18db179286659311d62e4810af2ec30c9292d0a533ca28bb3bc5649c891112484569892e25f826e879272ae4b4990fe2ecc08db12e174499313125989398a26e10e738af3053d)))))
(br 148
(br 64
(k 9 24 0x988bf276564968e93229391f1b62b4348bf54cc68a303a53155c49ca58e9126b09511272246c8991824f896b123020cc4482958127c2b4d119530433c212621523488f98a08749c5d126a289b9455f44c4c4a6a1b2276a9a7a24e2944e8e916a4d4348d923e17e9d8ad1ec196c59314bc4c4e714523e544b09ad1312c25455d18a614be8519ce2c2ac8988bf4bc4f53b0e329e6c85b84192627a739333163146c94b13138d350ad1b2348c28c4aba5f4188ad2b20e7315c506b304a890a5c8739af49421456925029274b0831112266648b51533166080ad8b36466c5fa3e19e1f4539531de21c9d8e32f247c5c8a58b628c5e4852643242fccb18229c4c8ef0d949497af616a2644e89ea4e4bc7191f17e629862761649893d0b51b432c53a9628c22441b160fe13c4198614e4384d8fa4bc274e906b08329cc587f2fc14e4c8854dc2d4419b2182274c886089d2142e88916a324699611524bc5f85c9861964c8539d26289d9b626e55c4d49f31e4ec6d95147ceb)
(br 100
(k 8 25 0x1d614a5f87255d852b6a88b5b0253cb8825d3b5841fc310b92dc0cceb54c2943f0a503323e36c748c519ea989a18a47caf1650c20666784206b54cd913b1b23a46289d4c4498214a532c22c2789713a28c338310fe084358d123e4c41f4d90da24c6594e28a2bc5c91215e134358851b224c4491b262112759820fa45c9d8c11462ba5f8969a217e5389d95e2b69984c89338c544b90af4952f0ae8af17e4d47d28a28c2a851a66274c08515512e4b885c8a913a28c9a93d1169889695115e6049d93d2b25c41053110a274a50a70711727187d13a33cd124a0c132c5f9d63d84787f0a52149e94924a27a4c87118a2f65c8319121362748b08f2bc608b2898aa23042394613a2e4448d910a38c5990e618448550511a25c9651521f49a945342604389311314f424e4c91b304e7)
(br 52
(k 7 26 0x9d32cb286515e14a5f8b51b233c7182b44e9962a432d4b2b21ec3a4af0fe39c3a4930e92ba6992f1b638c4bc7498a16e5982e8faae93e5486b0ea1ec6d91b16e1844b94b28e4eca28eb23e2e471838a6a0769e97e14a2a4978e72765646c8af28e4f4628ad33d310d92ca5643657b18a21c4c8b515a6184ca5a13a92889)
(k 9 32 0x3442d4c1146104988c50c129c49829cd10f24e8e713609f2741e44e959146ae8e727a2f6428ac96a10a52cae9510e24989e85b90ac885855d24a24e73a9e5c85b89f0b928e499b6093304388e71863144d8b293e4486c9311ce30c7586c8b51c45853b0ba4b4b289727a2624f444871214acb0216662c152a78b08b716628cb292f0c317ebdaba2bcca86d94b4d42153b28e98989049ac236c8f991276654de9a53625a4ac89f2e4364ad05f95a6253d01e49d0fa33cda9a532a4bd5d0d9664c088f3a423c89041061af628830ac21c62eaa2172c28a7844aa2be84c4e95140725e3bc3f89f10e52cca9851b634cbe8ad1262bc2e53516e47c5985509328c1f4cf11f5146046044497e748979652d44c4c307b10a60cbe8d325e5cc2e8cb28e55ca78c328a1865959d15a58444aa215e2dc5ca7a3881c42a48f584a891f19e30cd898915a2152d08f1064f45f82ea761f45192d0a327a22c6ca3e5645949e8c58a3ab26543d85d0926449e91f2fc47ca31c60834f4a8995276316674ca933565b118b5f4564b28eb21c20d890bf4b48507f0e2568104bf1664b4678a711e5752f344a5025c5b8a70a713a22c8f32c6d87595e2ca748ae8db47c30c851261d69a8b292d4ec38ca32941c430c3a4712947d0cf4942d54f052af611e96ab20fa628ae91f26a5c8a491f5144bcac9ce1869e814e6585390a2242d81fc4490e5789356438c594a710a46c5b89352c38cdb075a96628938af1869e86d94547c18a9e9351460f64985b15e28a3e89ea3e584a8845d3d49cb90a71c617262a5e6082e51f11f14a1fc35947574ce842a4a4bcb298b2f223c3e85c92f11e2cca783d24e2b4548a32749a85491f4b41ad4506b23e2d89b0529666782cc851867182cc9d0eb29c8f88f1c626ccb34499))))
(br 100
(br 154
(k 8 15 0x2cc5e8c56f44b8758a3204484af1c60c56049093d1a25c88f8711842bcb095228a2e44e8518eb2046f448b62124309321d660825c548990c22449d1a76046089984f0c25bca78a90c32dc810a50c32fc518a938c5741ce9e8e329636c34b020c4e092113a5cb5e0d1274344b09722b23ac810cb4941c4691ce4bccb28a2dcac8e307d25c5284393a28cc30db12432c678a71b257c5991f4845bc5498217225caf64c30c7589126e14ab08b08a746c5789e972314248d90a927531)
(br 178
(k 7 19 0x9d245272ee185512da2ba9e84889d624348b0b4227ac08c0a8a5641464c9a23025448f90a13b1d64e9593a45c48d8a8af6988988e2093a8aa39c51d2684bd8af06da5eb08eb12f5c4c29a268a7a4dc4d92d0d1274d08c52a2584758b09b2266978619451c436497a4ea98b892f4c48f12f11f54cc115316149c264d107b4c434893a5e24e628c5897342254a48c50972642549b13a1ac4398618654ca296b25e2f4c10d128ce3)
(k 9 29 0xb0b5a4f45ed810912c296896af227a9d8b09d22364f4c109da7a908a592d1534f4978eb1214ec49c7593b32d4918b11b4b53113d0a52449098d0a54ec4edc522e654609795145143a8af2f2584514e324a2c25c89d22424434e53aa270424453ade13a448a9342304544931434845bd81011e2694e92854a5a604a1ac214b494968c167423cb3262161274a293133c30cb694925e3acc08c129e4849892d09d4f58b04e99e4f47789ea2e4cc33d5329e52424a4097a29e5c89990a1a53708b1331325388510e1221a4971261224d8ae92525a6f4989660fa1fc4988110a25c9996b132608a912f28c4cc9293a1b62fc494971464bc4e97217a4b4bc89930a448448cb29224c228691a22cc265511722a44ea8a71ab204dc99242619170e250c979ad23662474a7a5bc14a4291b0ba674ac8e91325248f9d622e9888bac227a26e48559262584e318d2f44c59501c4c314e175631515648d8204854c4759992c2364364a92de9681894f4a530ca48bd2c24488b93b262a78759176142445191b266224ac89728e2144e8cf09d38ca78bd49425a4844eaa664ca58479592963acc32764c4af5c414a908a99172d639c9796149c215371d62bc50c7188515e61836ccb314bd87392f56c6c8bd9491b699845c999326649098924e54429cc1071986598c29715e462c598f6302a98c4861bb2304890853a53d13d2662bcce9b11a2544498d93122a4938c12c25154f24e50c5197b17a3a54735224ee091b152242c18eb1495bc9b9330e23449e8a49225e43ad990b1ac2ae890b62172585a10c5193244758bd1525bd710851ce3454f0bd22e54d454957d)))
(br 154
(br 82
(k 8 28 0x4ecd95845c94f266266ac94b10e36c518711332fc3656527a106688bf2e44f96528a30c5193315e1fcc58d119e244658932b4112514490e22a4988b21744cc9e8bd25a2bc499320d6d88998a91b2ce8a39431b24f5370d92628d8989de1864c45a9372e2244388d126627624c6592d1d61a4992ca1324e9453222bc4ccbf36217ece84e95236d1f09d1524845393317a0843885d1f4274275891892e4ce83dac2174569661024bc9e8a306b0ba124b087956425cb0a62131594499331062cc408d117226432c9d19e67ca90611864482e9613642a4af15921ce3)
(k 9 25 0x8331651c6292f1ce25c7189f2e44e832cad25a56427c911820ca6c94b09133c29ce30cb13e5a85f86127439c8f98a6185c8fa13a25c4851f1464dc30c871a62fc2b4b725e1b24f9d617225c6d0b191f30ca2a6606095e7183093a33c1dcc51451868f86189e16347d5d25a1162bc33c9716647c279610c32744f43d1b66585793b53c3023d926161594eb2640a739c930e31324f83ac812dc51cbf19e36c1727387b21c27c5d12113d3acb19450ba52c718b319e36cac92d54c2647d0eb4bcb2ade12105d364b50fa594999711662746282e8991b653cac9450fa2fc6287a644208510c22bc194579224c4690af13136427613e8f89e09e3b89d0991841323095e2620f2a79b215952d2f1251a429c5792f24a4c4e72e5951325249d86792222e4c4b92c235ea989dada46c4385c8fa12e39d2f0872bc9687197e28c4f4c48a59321a48daba0e316a2cccb2ba54c579611721a49092d5641a24b899274c304853b0c2644b0ada314ae9811a22741826190e1a4275311332baac96f29e1e823e6095924a5c8539a21726c89baf227a5bd530d92743645a92e1464c9653ac75027cbf47c6c94725e38cac862aca2b27384c8d22cc678af1b6548684b915a46c50c810489b2564d8a6226e5a8a5891266564718b513e24cc115926425caf09713d4dc8da7623eb7853a9e514514484929723044cd592da53c890810d254852ce3594494c50304e35945c8fa25e4844c9310f4bd))
(br 94
(k 9 25 0x9e85187950c478db09a5c8cf0912cc2cc93564244ad0e214e13313ca589709920467ab247c3894a2ca5482e9b21b64f52706c86c9c668c1daca5ecd88810932e48da621594c4e90c3038c9956491262365890718a75645644d8e72623bca596b16a2b44888b14625c6c91f13e6191b30438c0f292a864b44f89314a5b49888f19e908a291717226e594a71b22cd4f0654b593329cb28a91d22455910233c9891f1b23140ed1b4ec50c20413c4b9590e32156304092e9d8a30174994bcc095d146a88a58e22fc25d2130c57531136276194a908f3a4b78a9a9eb884c84c9c6304548a31d217e9789297212239c4f8e90ca52cac8c12a2a785ca4218622d3115345c9d95e1121221464bc4f28a5c84fa4a19646ca29371126186293630234aa88ba13710aa987b25e6d85386511224c5c92e1723889d9521514bcd90aca8a3646789ea769081814f49930c928db0e24845494f5c430c3e829cc325cc113b3a423c14e9097225caf0a728a3041e5332d627ab68cf13d3a44ccbbaa2594ae8a8a5e2426d8c50cf1474f49149d7d)
(k 9 31 0x35a765ecc58db1962d53d25a102a396113d14e4b5510ba21c0b5791d21ce3e81c8e72b6ca853aca0811a25c87d1d41a65c83186b1666186710628c4587b0a727c778538ee16c6d95b2ca2a45a9220b732c5a88b2b636c699490ee3047f02893a1ce3e9121a449ca48a30cb2d4548b72b61dccf032ca730c8f0b90cf2444b8b515230423c893024b4af0608cb1ce5383511228cc587d1d22d4598af11e2a49b0c310a2bc4f88f10e2cc6d89b99e5742d8a30c30f24e8a90c12e40b329c5d146688609452ba32c348cf2ca3b82d4910fa1dc5c902718eb0599612e4759260e32649993715e4ec4085d08ba6649c599530688a732cad8db1d69784e9ce2a257859a761243c90a15167545099224244699473a4145a109d1a426e4e9832fa53cb7973029c852644ece94f471871aae1863f8718ba2de448af5c423c71b021224989795316624c578e71865447185d1321a4cf0995842e24295d4c4908ce8e8849102a8a5a1a24c4ad8af276604498910ba4b4b09a12a41fc3084c93a104438791374c44c4a914636c4c4e90e20e29e854ca2a861064e95b29e21c9893712a28cd10cb24c0c3214448af25e3ac9d14e5f89b94507949ccf1450c328aa996f24e3ac98a3e26e2642d89d0e247c108890ee1864f8479ce1e44a88714618632caf08f3a46d88f97e17e5489312733c5692224e0f2ce98902d9869787711224c968a895e0926c8951a525a5456112d28a5484ca3e0d130d3110e0b5264db14622e514bf38c51422c619224c51b04bd4323e364748a9274c092d28a9daca528c5))))))))))
(br 146
(br 133
(br 116
(k 9 27 0x9394530ca0a3e242be881ab212729c5a9720a9204cd1373ac29d4314556c34c564a753c28661992176898618ac8c926a535272823349499614f2e42148f2364844e96619749c759295dc49cac95151c0b12051f61455814e9b9d647cb18fb28629689861a4e13a6587587593e2f49389730aae8618cb29e5bc898a15c429cb1a3629694a2e0a72069394f1173aca18a11b2524948b326c314564b925247c4b8bd09b32c2845c91b0fa15c4e9712523acc9121172a384f99a24e40a1e4ac28c4ad271762f43e8b891e56c4b89bb5650c418a714f26a56ca1a9219a508598bb32c25661b022c649ca2a3e2923145d9922965f452d2144c4ac564a08a153cbf91324228c9995b2864a4c08cd26c49c65a1e6786284d9922645a8b117a2444184725219c478a715652c2769594b0a2a6ed481bb2e26c2b29b92f4cca08a2a8e28a9085d92b5bc9498628a8985d91361c13e9b8672cc19e3354525c8b8619452424384d8b346c879de12e1b2a28bd1562849086c8a0a9e4ec2e51f12b30d2705b116504948ab12e30c9b0b92a449c588c91422f453c9b2ec51893921181514a085cb5613e9d8cf1dea584d8879724dc2e4a12e21fc7793b4cc2b25047d850a6e4ec8fa4e43c548ab32c49c9488b1a652c5d89da8228c2051f1294cc4cd2126a2765c5531810e2a888f9922ac47c3b972668949452664d450853d372f4c285ea4e194a09ab27a48429c9b9852a6a193b3acb7)
(br 108
(br 117
(k 8 21 0x8b91f2423143f8a115a3244393223cbe96b14258423cc90d22b4ba9412425984f9762b24d85d89b13e83827d0728c23e50ca592e23e6189b1664dca791b2f428e23d2131643ca184c9431e49a88705aab25345e9414dc2969ba5225a5185193328a5d4a89410a352d4f2dc2dc4f8c51465583250744c1669b90719217c324a326a45ca38bb0bb1fc52d4310711e90847a2609f13c339270be11e8994128a1465b933176a78a78d115a2f41e49b2428784ed2147ce7)
(br 97
(k 7 29 0x13c9092e13ce3112344265611592e4428a59374a426cc917a8792d13729651c3b97b28245cb70fb2ec27cd32562429989b8cb25667869ab617655858d2f11752c4d93325681871a3626e224a092b0972f4a18b11c626c67a8a17a2a29a9291925051f040d37564a494709b93ea58718b3484af89aa5e16e65868a3e25e26cbd0b75045f4cf0cf4ac58413eb09f64ac5ba2e9384d8b728c2968b97b15949d1313726a47cad90319251d3b)
(k 9 30 0x2cc5a8ad15227c448ab14252c3a8992c629a17a136a2962a89551a21a419e514912be122648b72aa5ad4126a17d22e46c9128e204718409961222085526a2ac5d8b758490899122328fb13e20c33c1c8791061747510a274548b72f638c448ab12f15639c6789d16e544448410d2484c91a61762cccb08f326614a694135e104838b70aa68897a6a162aa85d96a16e6282447907a114d08492c21044e88918a4bca685526a214be8c924250ab229632c52c9796639c2cce314234c908b509f2dc5d8fa0b12f23142e94708158453d4b242a2890b522de9a8a6aba1626ac879171c621e598ab1ab1666787d8cf276738b5a9e22e32c585371c696897a06ac8478878ba38c8d93552412e719071912c48fb2a05b8815654119e184738711422cc5d9492421d47d21d270b70bb1364091f0d6484a187b0a323c2dc692be121025564bb27638c5984596e4cca293e2428385b9452b24b845d351569782f81391e23649c4b8652dc5652f04b47c49ca2a2e69cd58a7a860772dc5693e1595ecd389728227c489ab156176a190258820cb12c220449c2dcb12cc214d313658c71a1e1212dc738a490f49c1894d0794d447d3b09b224978a7854a4e28c9f2f4b90738b08b1266504558a32dc8d87389b514b18a7a7625c8f899a5e5c8cb0ba33c4c8c9322948d494507394b49c9788389928ca185ca8a2424b41c976ac82acc965433cbd0b905aab23bc3ea4256c7196b16632caa852d59324ba89dac253c9795d146be8739071de2a2648b125a28c568489a2604628bb2422f4ca8ba10e2ec8f9171de50d35145296b482c4974a513)))
(br 104
(k 9 27 0x23e30c818612c45653b025962938a90990e41d45a53d32426419020986b88d89910ba21cb8b1a0c321e588519ce41c938ac95627c438651a6284568b531a214551810a72e5351591c61754f5272a6654be93b1725bc5494329a52c9108d8ea12f23cc93ac30ca692f23424e0d675a92284bb9632261745b88510247c659032864b43ac1ac758b11ce28d8914232ab891f2264b42445d196648759716042645c98525a50cd699910423e5ca9a1562bac58e72a61865b8bb13a2d4285350e70ee274508879965984291324e3a8c5a9a0c362c30c992c430c93a06226a18d68811921ac4f93529a2ec5a9432e42e4939c6acaa22760322ec5c93b1ce32c5a8a1564c4839d591964ec8fa4e1862b29393b5340acb78bb23634c1e87f0c249cc484ea9a2d4508750e456421527144166ac89d172898274c90e7565350c917226c2e8ad10e2aceb1592921c44d85d15a214508820aa46a4209691240c5089d15613e5c9620ba738588ab2dc5448d12109956535236124b08791526689b8cd22e33c5c93b1ce1fc69859a362c6aa85c91b47c658a588da76a784893d13a3a662d51162554908a90a93345c8aaa761513345ca3e938478670fe2ec698cb25a58c9791f24e30c564cf1d645d035043ac53c2654b39cae92f11b1de9d86695266443d510cd276999d643c9e86b22e3bc9787f15617c43c7588b13a224718b33345a8a919e34c5d873aba33acc87589aac866ac629e58c9d8b921c4ccc305c94e2a2738c95241667393629e58c9d89f11e29c558b51764bc4399644d29)
(br 144
(k 9 31 0x5b8cf4ecaf90f2a25549e93325e5c42891728651cce98f25a0972249d8d313a2acc309b2267387384f94220e46c890895144e8969c60812251f0a2ab238c4e8ab51c1127394b27a4bda916e6696213b2ec698a716e2d459a6a19a2b261a8211244ccc927026986a285d1896a44f8b705a5049d9352f41590aa4483686513e2d49d94d0ea348559a60ea1a42d1425885891a21549021e47c971832dc7792b0bd29c4e98639c5089f1a658861a261049a8f21132f4668fa19a2343a8b716450c47c12cbb146224a395f1565881fa6a23e9788f9c62cc698751452b28785894e23c26a4f8b7a2e0ee5390f2f66188502fb0a30d49061885266be87b15a21e4d8e31564d45bcb30472dc2c44493e3560fd411175a425c5b09711e698a32f41d4b52e447c2e48f97a1a428861a822b650cb70b934c2e4bb3125c4ac8a099a21c27c50a9a2ac3f88f13a29a469d60bb2044e8d329223c3348d32c2c441c2e92b27630c5990f1de29da708126c5155919e0a1156d399a19a11e39c9b0751ce5c85710652c8785d87f09e1dc3594923e20c3a8bd14e15c4599e1367185d90a1765588f8ab3ac2b243c7794e45c7588b30c890e71d61fc8788f08d47c6193a27644c39ccd25623e618b30893aca305e8ba17a558a113a5644d96e25e45c29cef22641c2e4e70a743c998839461ce5b8b491347c39c39d8325638c6192d1566686196321e3f84b98f13a234878e715b47c898c327675af615912b30c8fa4e2ec738cf2862565b855a262cc1fd3309b28430d3b32cc9)
(k 9 37 0xfa2a4758b320e23c5e8b48e72c4a592f14646c3352d2c6166818911c616e558549de03f334cf05195f0fe2e8a2a9e16681893a7a07e5c8a790a27a5e93624e33c758bd2964688192d50c3bc23d2d16e6182e83c91e048a4e5450f142234b123628c4496328ea995f28e6549a9592d21acb187b2665143f88925e2f41fce30e326c468a907528c2cc7d127284a70b92ecb88a1a821c62e5070bb29e1661e4e728646ceb024e4789738c2cc6920622c2cd432445d8a32b61dc1dc59a3e4aca098628e29c818bb3bc14e2144b98641c758a114620e5c84789e1acab04784785d244b125e1f4cf5245148f8cd2de38c41d2f1de19a47cb719e23629d4f12d5c439c9d4ec0478e35843593b2e253a922ec549030fa22e21e618490ae38c8f93710258c838cf2762ed2f142274cb0ab05b91b47c28d3b2564bc9b94f2b2588349320669594ecb1146a585d8e716c282739d62963e87591f5441127590a14547cd303251f0fa214cd2b24d4a593725e5445c4eb43c13729e7399a3ac8792f4cc23ea290f2862ac698e322e4dc998eb0e2214959520c92c49a94f1cea4845c3ecb747c9a8a721e4dca89592960d2a4829ceb17621c8d8ad16221e6692b39c54466a665c8ad90f10f53cb58ef2a22dea18a92c633c9593726630c9b2c20813345847188915a33c7388f16a2cc9e8a71368795110e65a520ef61c4f8c315663c65961146214cb87597139d13)))))
(br 129
(br 108
(k 9 28 0x939170c324e21e5391719e2aca095b30c77907136ac8ad95228c49cad1415ac5993220e5c84ca7620ea682e8779028d89da660b9204a493931e33d1f0991722ad232620ee57c9892708147c56c8791f2e420449d5951430d7d25628a5585c85cab233d071512664c4838b32821725d9362b23bc69a460a141d3b0a71ce1524e52746cb10c31511745591725e6244d8812461f43ac618759274f4a892310726d410b314145c4f83921e29cb910722e4c4a891f4e447c919074cc26e698c520e20e938a92864ac998ef0eb1864d85c94648c4dcb308f2ac67ab25e8739312c22cc47cbd15649c47d1b15943c39c438ad13a3bc2e8d31664c4a70c526426443854a1e5d4a598132c2f44399e16621e4c81ad591ce3a4810e25049995b13d1dc8d88ba3e4acc311b24e9d8618bd29e3143d9432fa5045c92b09d47c978831522b4518b09372cc4dc619ce22e5d95315648ceb4d42c4598a5a0e5249c9750c34bc54452d07584a79170b156c2ed3b04da6e988758c34cc30d450eb28c4bc9889d48c49c98854a968d8988449863ad1f1232acc9)
(br 116
(k 8 30 0x24606697e9b93f0c943c2fd533145784dd0f2762049f93522e634b91565f4a08a72c4990bd2842d9710e28b89d292544b19450bf48c2bceb19a4eca0855a9a4d53d08795313657c9f9892e25049a8cd0bf3ad512762ac2e51761c15e2fd170bf1922350f1524d4870ac8bd45c3f9412624b82c42acaf0b143d3d0ab5444e9122b227a43d235e40cd545233bc3148b95f1923bc98a362464d4a18c5135544619532fa5345e8971de5d82c49e92f43ca493926a5f48d88ba82644988bb49c48c324558db1622f53724e29ca98af17230c9d9354cc0b154d3108149ca78d314332c4c5b308163c2ec192619023345a8a913e192a6a8a14e5e86491729a75847875a826d85f8eb48c2ecaf047a822ec9e8a913a6545397208125c628ef46c1534c4810bf2e414e3ba4e2a29e89b8a73ac4f4651122a633e93a361022ed4f4d51f)
(br 104
(k 8 30 0x19e47c992fa2e44d85c94e2242e4bb2662a21de27541176282be93b30c234a895927a33d4d14915148c6187f1530f246c5d2760c33bd3110f246699431412865c4811522829389d9714e4be8878bf14e49c9b0a69862e4a892763c30c39cb929e57c9c94d2822849d93125e2ac3350715220e5d92714527a49d1719e0fe59ab2588998ef2822a44587b29a54c238993165d4508892861fd3712e39c9b13130c5385fa0e49c2ac5f92217e8b91b1511373ac5c91b09b8ae4cd3132a67c30cef29a49c9ca3e2a21acaa8a8a3e2a4a28911de4ec8708523e48c17e8fa36a489891b33cc9)
(k 9 31 0x23e6d94127645c288690bb2fc36cb111f48ca5823e5d89115a2cc57a6a34c314bd02fcbb4d4b098d1a65249d8db4bc43d4b13539c314cd0bb18a26c5f9862824e85d8c51a650c598a915a2147388f12e26ca58811a4558c7862862ab6b58bc96b5349d8b5a4e15b5149d8bb1569188f95e11748c9b05499a29cb88692ba6d8a19232e4a89624e531137058abe1ce142c78b528a6291712227440891b3e176a097f1372a65a4448a72564ec8ba9e4bca19272925e48797233d590a694327e65c5086d95b2962e4739691962ed371566642c55314e9895f13224e9a92f27658429d074cc11e58951117314b18b318649c5f9612a69e862883a4645d7d0a0ab21ce6685dae24ecbe89105c9ce588c30b94c42356115154c56d4509b2a4628772d230c9a8a34dc5e94b256244a98629562465893b2fca181ac559221565d8a31862652f0ab15e93832d5125c2ec1d65d9728b8548cd1322844b8b11462cd1b02f9172e49b8c31372fc3f8ab2f24bc9394e2a222e1569197b28632d3103e97e2a4508991b60bc459371561fc45ca7286a78558be1624388b92e4ac2c50711757c2c4358a113230c53a5e49c4490217e2bc618a71764e4a09de0659232ecbf2a21768387f15e3bc538892741f44390733c544534c50ba6f4bd9952d65c46695911257c8b8a8a46664a983d8c50e25849a9725f50f0a9aa230c979710e719e988ef27e43c9389c93712230c759452e220e93afa2b2ca9432be292a68839490d23ac548cd1225c45588d13a30d354cc534b88a794522e36c6792718625c838af5045c86d98328429e4e4db1d65c4a689126e51461aa217633453ceb4bc2e5630a7053ae6939230a743cc389726e316cb91b1de1521524e8a72a226e9a91b18d28a5ed412fd3147cc9))))
(br 131
(br 108
(br 100
(k 8 24 0xa996f17643c6593b1c620490838ca713d19d1961fc8f90e33caf06915e5b8908af26c4845bd2f27a284bb0bb16e3c8a089cab23ec5396293854cb08a719e38c2648749c238439022f64d89093a13f2765791227ece86b14656c91b2a4d89d2aa1e49f88310a25cbd8bd2be12e938c51521ac2c4bb1516ac1365d8ae21e408549961762c4e314613a2845944c2f4508ac869155484509392dc2424e889132584a989b2bc2745785d942a88ac893a8254826c811542749b8bb28c12ea88a924e15c9b8a3244eb)
(k 9 28 0x174d312732c208d11c61f43ad3b0d206b132a594b20449d5915247ca789f1c63bc4790e2e42e4759760bb1724fa5e32a568909361d649c96a7a0993aca309d0eb23cd35042e4569220519a65b8e32bc52c9e92f21e25c5185d85c98a3bc688ad122a08af29a7382eca589f1462d4568af504cf09b06290e10e6593f0aa1f4689811722ec8b93d09d484738a31dea0807f2645098a43d591411049789f0fa4f42a8ad0e2534688b913d2ec909d60b71364f451921504cf0cb2bc505495f41a4564314b50832e44e89094610e67a8224423caf1d438d1309f17928a13e5c9a92fa172c492f49cb486054125e54ca297d31e2854f0b9484bd85ca9209d51547051972514a38a94e443d2322606984f2e4b70fe2642bccf11619e8988b89093a1342a899116438e30af1725d823c9b14649cfb0fb22e20c6985797228c2289d13232823d273442ed450bb19e344999390aa5141c86784b0aa1e46889d14620c651acaaab21455345796a1a244c5ca760fb23c20d4117411e6788129a39c4b8e324647c3ecd324426c2e86b29cb10b928a584409c13025d4a391314545c979911461a6584548b713e314aa9d653c9d8c097d121514b113d2446452308f0b192228d1324e11e58cb11453ec2047d1614dcba8698912e429d3b0115741025cb0209798a408408fe2bceb0d30af2dc7d85ca8a49c49ceb4855905c9624f4e091716e4fcbe85bb02514978711d6585690891d61843895f0692e43ad8915944c628a327648c564b123e9c8938b914f28c3593b1d6146a691f27a15e4ec2e4d324e3ad4b0a316e07d704414843ad91504bd))
(br 104
(k 8 20 0xb11165ac5496324228293a3e2d69682e5273241728fa6a1567384891f32c10eca9420aa52c65aaa5f42a233c8f0cf284c08e719651cad93331615248ab22829d821ccb14639c4846599e2ec5f8b944c12d3067149590f1a6ac8a89ce4ecb115147c5a49d98121e23e9fa6a16f5455518b584c6858844ab21449688519639c5f8b726a9082c4a127616e73846b1232c2694517e2e48fa726685c87504e9466498d16a2662aa9a97e192558449522824c8358a111a538a393334ceb)
(br 144
(k 9 33 0x1272049b8ad135234b18db16e2d429a15f564779370a136ca288d07f51c8b9122b2738ab0e70a395eac8db1a4cd13725a2bc8f9a651c5088707215abdade38c306b79361c4524a6b521124689d26e36c4dcd311f25a39d452ec5cc4dd4728a1d45792d5e42257d036ccd2251314d0cf25e7795b1c654c33457aa2234968a691330229cad92b13a2ac9b9360d2698db23e2d6a497d5a413a6696e0d25a96213a47c678a715a2d45b97d30226cb18af292658508af1c65145a86688d1c629c658b716a515474e42bcbf05796214744cb093719e24e718b75648f96926a104bd0b12263c82f51308d3347d1270db5254104d9425245590f1460965793514938c5387d11747c4d4bf15150423c2c54d0fa2149c8a11c61d4a096e34221e27c508972b6ac9131454f429d1f1594ccbd04790f2f45897914225c578e75f41472a258858af660cbc89d2a62fc5399b1124cd592824f42c88f0fa47ca28b51331769a9a65c85d8538e72e4aa85ca3e504469d60af13539c38d8f10a5f5590ea2e660c5585d9726749e8e314ebd84cc9e93727ec79361629685d8b10b939c3a88e1c62e4624a891ea485d89d1c6468ac87527a9c87385895e6143e8b72c215e468ab31a2e85397a3068f8588b99761767188fa7a4cc6d84b97a26c63ccf04d282564cc97d0bda9a4d9532724cc678b9525271390b7a8e4fc5c89b2ec678aaaa6176968959ce1de4b53d08f25a71a260bb28226c979131422f52717e2ac23e4e95e658478a892d2722dcd78bf2de26eb58a3a2e23c9e91324e4fcbb18f13539c96a6624e2751f3acc9)
(k 9 24 0x2f423cb11590af2c4564a128a49c9d8509d644c2c4e726662834ca58eb2266297924e4fc4f9b62c22c2162aca8e6d4ae8e32f25253d13d08f2c58909a98a1c4a08510a32c4998e71c65255109f1ce2145b8af04528a5899a2fc56c6d8eb27658c9e9451628f85389397d2c4508852ec5f44799d1ce6242f43d885284a118a2ec7183117a224314b08e21e4284cd10a1843acc3afa5c8334a11fc2e46907588728454c309722a4c48a719a1a4ab0a123418a5c8a91a15f46b4cd15644c9d8519c617493829caf1fc469621560ef4cc9e89149c11e2445f85a29e33d6127a66826cb11222fc538bd1475843e91f2e414e938cb29e47c4c8850fe2f45d85897d10a1fc5e8c22a45c9c619a2c293aa22c21ce5ca6a2b22a42ed513ac1623ec911429da9217a153284a887917e5c86911a2b2334b11de1f493a6e2744082dec686795e4f45e99f0db47d2717239c9c93b11f0874fd6907193f49d2d1392b2524a30a5ae64e46d93d3562728f93f276176a492d3ac53d23504c9))))
(br 135
(br 148
(br 108
(k 8 23 0x2c41d40eaacaa25c84b83d10a618ad8d62b69e85a8c214e14e30c4c89b6cc7186b19233c65991204674674c314756c5497708753cd109e8b130c278ad18a2a4308691023f8695595841362dc6989919233c3cab2c38618acaa2978a88ba1022c4e91727189d13e12e4d99129e0f2428a70b134c2e4a914f32c34d2f085136688ae99e25eb085798a14f274588c53a430c4d8850fa4bcc90532c22e85895a9886184c98a4d44d8cf13d2965886795a61c2c4a906b3447781a53527a598b089b27a53c52d5110216658999324312a38a398665a260813a44c54b09b27c6885a90e102548738a8a9e62814e5991f14732d7330c2a52f0aca5eb08c08d11a64bc598af1612e53d06893232d131830811eccc93d324eb)
(br 115
(k 8 28 0x2d43ac898ef30c2d4a70c515e214b311626c19a514b135e1044f9363349793329e27c3e8856c45785d14e1d4288710b7264468619124d444d511942e46107266447c7b1961722c4468ac96e314389950eb5141c47d0af4c41ec264a726c5c53d171162669920f61865399e0eb5444d55911326c24999097162bd85689b2142e46111a1865b84ba62226c98619133bc16e538b12622347786199ea585b9830b71362244694730ccd1510ad162b784596e29cc995d2fa0c2a58b5514d1)
(br 101
(k 8 27 0x668c50eb2dc2f93d1361943a8e315a33c5a8a7352514a88290b228a618758648cd1b6c18cf1361d40f2bd8cd1ec278234a906726a4f8b719e408bd8b715e3485784215e29d510cf14e26d890b315e13cc315a9886684f95e154348c32a22643e8c51440923246785f1165443a86492f2bd3107d1a44bcc31362145694513220865c9a89d51c208c315a5445989f44c19a5dc4584b1d617c0c8c30fe154a29512045a8750d22b42089915e4485f89d09e3240d2c49b619a4c8409d61c6a8866912192538750a5a26678c219a0a727d3134c2bc6244d9ad27a5bcb72e22624286293e1d6448a8932262ac9bd28a18a699810bf0812744288915e668a896628e898b53a4544274bf0ba22445855152334334ad16a19a5b8669a60a919a5f9360cd62d3d1472964bc4d8813225649e8c92faa285991f44cd1)
(k 9 34 0x2a42c5310ce1f4448b526a3146994f18609b30c6288b11a53c518db15933c564d32ba2242886151c51d870604b151c9a8a91c65c846a8a664759510a9146649610678f6224226a383d8a31862242309d3341ec9719e64875a9213233c6507b6042c6a387f19e4cc3a95134c7f2fc7b2aa2342f89f14620c449331c61171ecef132324458b517233c52cc309f34c262a49553025a44706521c324fb09710e0652a48f1122e499b0607f4c44784754434ca598a588334b11f6604cc8990cd34c618c918a5b95e28e1d4718973449b8296988b12bc3089f0b11925482a42354b146214af336624b08d313246c6889f53c344579d62dca294e0d207b13625c518892fc758850833145a8b30c92661fcdb0c51a44f89916e1312c44e9a613e44ccf2bca286499a748810c912e26212e468872a4234a314e644c08b50c52264f8b715a26e2dcd30a891a574750899523a4579320fe3249b8ef2a22b44c8c514e2dc518e920416e26e71a62224a4856c7b544274e90a71c6628a8a8a0f6699532e40b32a44f8c914725d131a64dc538b72ee678428c916a6449f85f9026182e4814f45ec4c4629351de1525b88d0b93a48115e102758bd992262d085f8b72922bd9116634ca98c33341944386716a28ca495127a51c5c8c918a17e2785c9c60a344cef08733c2fc7b0bf07b56c718a31f636caf08912e51cc30b70a32e46186730e17c918ef17e6985794f29c33421c9f4dcb113528e226a88a8b6e53cc893d2f62d616251d8b28a6448b1311728d8a3b0a0c3515710a71867585488528a4c866aaa2d62e5493451f))))
(br 100
(br 116
(k 7 17 0x32c65a4229c5886594221418c44c7b2bc515312742dd2d0b15f4598bd0eb14628426d311312c44397d0b154c2c51319a409490b724e32a578a10d219665451a422e6be94917d6f451c57ab21965388f8a2ae2988518af4cc6691e0af274599230af2dc4851f0e21ac588a891f314b91311b63bd1b)
(br 152
(k 8 30 0x38c28ab897b32ca485d17138cb094b6b4152d293f08d48561624cb1ce52432c5257b1d4196b0b7a2f42e2c4a5a17a18869d632b632c5d0909965c54551ce28979712c2d08b092f28a5e55f183292a7857d453466c4d09432b652c515490ea5ecd28bd054a8a969ad0b7545231235742e2a395b2c2ca830ce315e2e4a28b1183314738bd45c34ea3a6e0d29615e5472be515331b232a58437a484a497b51c585170cb60da505eaf65c937030d7b312a3a5a25a2e4b0a66292a7896b622f669cc794b1724cd69097a42a888baba2f6624ca8a3ae23bc3f84d99e45c6c8b748d591173128d84b8488e322c908db19e3bc6686c9d613a578a297216232c5c98618a33c6c89d38626c5896e12e738a297a2f230c778cd1729b91b15b1892f51714f2b2a48659f6a68678a923e38c116539722bc5186905799e2445f99d0d22e49b93a161234a38e33142f6538c51c62cc518b930c196619b226ea79231ce46d35)
(k 9 29 0x1512cc45995152122588db0678fa11e48a26166a68938b718a36c9190e1622a85445494d17a938c51b62fc519c62ee0e316232c4492207f45c2c8892a6538b7364898a330c29c365591469a8939130fabe8544d096125e2846d8bd56432d4d2b65f53715313f30d71039c25e6c9864cd532c21869a8b7a6e19671aa245c58d4d5a42a693a9e03392d584a58712fa144910c22c4af0589c6208684af0d10af244209862a2588a8a462a2a797127416e5443d9b22f4598bf1512bc6d8410d92242a97d2e2314eb2360538ea38d892b2274b90fb13a48ca78b31a42c44ea8a33424e538cb0c3a4e53ca28bf196b08d12e21a2314b5826a966189e8779b11f650c59a4e48ca5893a5e58c5483a9a22deb882ea8a234b113d0a72e430d2f54458450848ae27583d8b33342c51b0c519611e7d8bf2a26d854cb791b26a9e85ca8a3351f08f097a4e29c7592239c658b084723e50c658891d60c4209630a2618851425445e9b233c23e6185895349c25d350b369ccb92330e36c67816647a4e56d2f03ed5927a4898d332584a894f1b6a38cb0b32fc25cb9146159162938750591dc4d94f28a538a897a71a921b634e5984d9622dc5182d628ca713646c8907f2b25892d30c69c448bd1423486193a17a2745197229212e8f8a725a39d450b319e28c618a111a2742248f9721726d8448b11a730c5c88d13c8b11317a2e4850468610871a4154b922426c5c97a0b92f45188e5784484bb7a514938b909e34e5e8b73ac1ec224cf172524238e32b630628c2ea3e56426c30d830ee38c3093d13a5899a27a2268f85787b2c444c5097a2a67588f97227a38ccd0895841ec1ecb11b21f48f85897256c60cb711638c5f93a09715eac88b17256c4d96325a4f48f94ebd85084d94e56c348ac95e1b28988d0a75144d442a7a2cc44cbd0af33c25ce332d21)))
(br 154
(k 9 35 0x8f8a12e428e988cd17e38c67829a3e4083d0fe0fa14240a42102b08b48a10c32049e9331c633da10689022e4c093d56422413a61891204d08c52f21f4564eb32c2a25c8a20bf2e4af0b918a36d490910f22e8d4981292292ac8b92641325c94917e3146593312219a408d21c628c51ca702531452d492b24f43f93319e264bd0b92a42f63149387b1061dc4e922224c38b514239c5b830c4e9221d64b88708e5547d95313e6acce986604344b701898607f30ccb0be20c778771f6408a91121025a8a1564990cb53c16a408b344c244564816540ba619c646c1c4548b718a5c82d4b948452c2d4b91d644c551810e253c3095d1a62cc569691222a45c8d22a2a49310a71ce2dcc496929253c5691326254c4089112f29e224489722a45bc3c93e0ca242619c65e85c8719322a4b08a12bc30c4e8d129e584564870b7284629950c313a4884f97a226578690af17a3ad3101ac9f2cc4589d09f1a4284b722634c4cc8f95e184b909f15ea484ca3609710e1e4c318a2648992f196718ea6c8a489d1d64c4628af19ab882a5310d1544a48bd332684bc8af18a1a48d)
(br 94
(k 9 36 0x12549484489372fa664b4a9a4cc5395109086d4846d8b330656cce8d31a4578a91226144c5693226c4d284bb0224ea582d521112284cf2ba588b4a6608f2c55127aac87d1d60d20e729c348bf01ca4244ca993f35249cc49691465f4a893d2c49b07b4bc26cdb1311c426d3313e136918be96e15e698a92e42c4988c49728f8518db25e644d498a2421729393d30224ea495b09f3ac5452f1515a41e53129e4dc2a29b97b2be4c4214b915349c4dc4d9d613e698ef1521668981fcc32044f42cd5333c286619132424c43b8b91a62a52f07792e0f454d2738264cc89313022a4484412bc18c458589222d4a78a58ef2bc1c8b908126c096579521472b657a2624e8b9c62422bc4d85d2dd591131721592bcb148c31215f50c5dd272c65bd594843889129e4cc5253d2ba28e19d2e471ab24dc485170b948cb18aca26c08a4b420b1565695f4d91311b2242759132463125c8a12ba11316ea6a9e5a51b09b84d98624491890a8e11e4496228430828e9892f2be574a996f2c589054a9aa78c53320a94b5492a24f41124c4b10f247ccc9510825f43b8910a938c62a261f475ae20b1564be8acb06262ad87d0b951c7591f1a94f42b2588b58a1ab247cc88cb13e2fcc32e209b485130fa3ad8912214726ca92660e327a458971a62d4ae9330fe33cb889166449cc52d2a2830c524e3564208890af53cb49a107d2044d9370c246c545271d61c4990a7136184a687114208129c7d0d233c2a2a2a264cc54cd918a22e544b10a9a8ab494909b1272c48f113127564af0514cf19415cb892f0d25244d8492b22bc4f8a13ac410970c515ea395111a4bc8f91714e1a4d08d92b20a7234eb4c448c3b8610ae5ac4086c9592dca38a926647c6d8be98a2fcb913146ce9)
(br 152
(k 8 28 0x19a748998969b530215ead9952aa25aa2952322a48d6a6e1c68b95d2be246d49211454bc514e92d2179174e351ca79172e222eb485caa20e3244af25a316ae8488af2a42e4cd11706cb4ea3a6e172368bd92720429ea394225e4e9910939b263c9f05f8af38c50963296344a887716e9183f92f6d426ce756404527c698c54dcc49130d9644364b914f28451d172462d645d450b939c909491f6166bd86795e1b22bc518cd15a1243c87f13a2e49794530c19e9b9d2a688f866a4653cc493f29216e7393732a29c4ba3658961)
(br 176
(k 7 40 0x1221272ccd115a2fc58da52f2554c08452961f4d913e4cc678e304e0f42985b25a2de598bf1de2dc568b513a6186c8ee1b25082d4d926c174af0d956c3acaaa9e27a51cc094f44c14727a6c86cab64fcb194f14636da52ba5a4c08204d91fc8989994b2bd7d19a0da5c8c528a5c4a8921)
(br 92
(k 7 22 0xc08a49a212136461825cd112152425c9392f13e48cd90d928457ab21022fc2786d3a4308ac9491ce4cc8f98922648ca799a13e364ad0af314b11592961162dc4ca4e1c44289b1b62fc628ea2a21e8698a629a0eea4858aa2315450f651c364c31b64bc698a117e524cc9455644853d127624d893323e1b2284e909938c4847115231469)
(br 117
(k 6 29 0x16651c5b8b515e23c5492332245c978a8ab610250ab214ec08550fa1a43645988116a3a8539122dea49452e23349091f17e46c9e8c5)
(br 88
(k 9 35 0xd9624b896b534b4986194538a69ce1dc9697914d2bc508d34842089106ca4e28a7489916e605511b648c12e908b525e48cae8911d252c30a2624e6282797e2423657d1520e31226197128a29c678d324619549145292688b8981296a786884b98612e20ca48fe60c6897d1c652c25d9d25e1c62098648cd929e0d125d451160fe0f6284691ce3bc6896a24e4f86183228c0326c9450ea22c3b94f1422d46794e36c49c1fcd929e5b811e329b25780c62ccfb10e1c62d847a961ec1c83b11626c209863422a8bd93a3bc4f9232b653c9106893a6982966ca4e53c56cd14dc0c649c4d86c9a21667398628c30cb70c33bc24e718ef16e544208a30da194fb13e48c364b511228625a7199e2a69b8364c31a24387729e34c6d95b13c344a91371363bc7d95b302524478b329e44ce914b1532bcbf56411239c4092d1423ec4d95b16636c5b8719595a438c391495142bc9f1711435645099e1b65251f0e3275211451e44b4a49a611a5483b92d4dc4c89133416e34d211215148b97d3222444c8a924653c688d90e75251b)
(k 8 37 0x5bca1b22704d08771de48cd928e26ca79132b613a67859996224518b5564d89812e25cd5322634c659231b651ce89a132a58cbb8891461b24f52716a2fc568c50d92842a83648126c51d4f0a75c4c08e95441a26c9522a227a6195e1429082424e89fa3e7493d1a26683455123e48461a8a0618b4aa26048b8ef16a6c8a328a3a4a7ab2284b891f18a2a4669214dc54403a694a70fa5744d9511662a21c848b421b2c48ac93a0cabc96b2d21c41fc810b31d4245130d2618ad16a28c5f8c528a334678db2e2484e3032c2866045ecb34f4ce9552ba1a29b94b14b09ea393330cc394f3648995b1462d4548a98e32bd592f26c4d09452e231430871242be91b068893a7a4cc579c13626848f98628c5486c9960e4a38acb021b2a78d32e23a46794517e2d45681394248c668db0c246c9086918a54549))))))))))
(br 137
(br 115
(k 9 30 0xc2332a591e328c90b61e4428a30619626ca521de5442bc779b2908588ce162364a10d925c2ac6cabe0af3644e42725215e588aaa460e4b907b0cab88910972044e4d10ef08b0d61ec27cab25c6294f27232c5fa8a28e2b29ca621450ef3654b2b61c49489b18a22ca7923274058aa61ec509de356a3a72214ad8911fc514d995b2624a4278b30360ec6589b0b64e427256c3eb0e519710ce1fca799e4bc8f891867abeae81622466cab24eca197119e344a6ade5148fa5a08b156a793b17151c4e89129a57c97b2605c956204d92726c4bd91f27a33c2e4c909123c468588d92f44d5950c922c4e47f0d927425d451322720b32acb58a7b262a69587b0b33ec5ac5b1721569a8d097a19e2bd4b3644e5b10479b29886c84eb226c4cb8d113e32d7b5641a25c8c909d47d4d0d932233c9e9b129abe82c4544895648b93d0c91625645088310e1ecbc89c8ea1928b8395f4325350af16a4e82f4c320423cb302ac892c46497b5343248d0ab11e2cc6889d2a25e4669351924589f0a99668f85599616216a3f8cb97a2bccf4852709a8b9224d38911364c43f85d16a2b4508bd1b23144c85f88f26226d390bd3bc2be8f8679de51c489622724c426a90abe1b2948d12ac4e4bea4e8d8628b889722e4bcc891f13e2d427d811a29486b0c91a24e8ad0c5264344649660b3344cb0b92841724ea4213a1d490a9a2442fc4bcaf4c41565f8fe2b25e85189a8559225e85f11e11e6491b1595f42f52123e18a4c45ca5211e4084c8bd1fc2ccac87f15a2d4d1364eb)
(br 139
(k 9 25 0x13936456452cb795e2e4508a19b29085f9a22724b49089aa3e748b898a1472bc6c9354c432c6c9c60389865789d23e38ca28d10648b125d3119c4c4918812b216c6294525a4e4a593e09d29a26c6289c96258491a7e2a44f9311c6344ac8a11fc18aa594323e26d290a1a524b44f8cd13a3246891f1323a45086b1b2b18b08c488d23e4c49095e38cdb0a5a72284ae88117227423d4513e12255858a5a29ac993130e58c2c4db23e38c8b0e928e3653919a2fc5e94d2c24d416c6c9922b2489310cd484c195e25c4b51f102274a28e33bc27258cd90ef514989712b61de9e8c098a5f45154d11a2be908c0a860cb4e46ca6a1434d45e8a930e4e44e5472465746c92d1b68f8ceb3e23e4d4b1a521214d413a6da52344618852fa1866c84097a534485590bd272918908d91526582c545183484c90c91b61b6578a69212c52d5ec5bccb89c93151cad92f26a484a1b5629a4f4b88d115238c8f89aa622e425c989b228a62896ac29f9762523642ec4195632c408daa7e4bca985791e1b24b89faba4f4625450af27e4f45e93627e4d42a5452744e4a598a18a968549b60d92bc4d49f484eb0ef01f92d584d90564af2c4142ac9613647589d1b632c409451c69085d9722861595ccd926a534d5890a7a4b85098a27ad88b79831de2d45696b19a022588bb2726346d93518ac8862cd9344242a392f3627484b8a99b250c629972722bcc695d28a4b4a6a6227d27)
(br 147
(k 9 30 0x1b64d44c4668619121431d4508693645484d8549b2648988c94b48f86193a1925989f0e30c951c548ad12e2d4db0b924236ce92bc36c61902156122274c929a5f4908e928a38ccb0a986d9d2578e323404a6c8e325a2b454874b2246c408a10d2514668b918a2c4990174d90b22625c88d13e1b29a86c9922a44c95e3a4a291b102284bd0bd5ccbc94f2a25845498732250caa91f18627c4c864a6a754468559b6242d8836cb95ecaf0ab4b42bcfb2365153906497b1590c95bcc69850bd2d6a88fb3165e4508b50bd5f45c8ad3644e89898a196a68a386197b25a52c51cd95cca79621b29e8c39312428f84bcd910e4fca39c61921929091a159322654a19b2334508b923e4c864854cb587d484b09b15f42f45911a5ecc895523e4b47da725788123c4b4d114d0bb5645d5312362b2718c79733445648527a25abc88d94227e345610914d4be85cd454e454c98b1a13a578b50649735441fc6855325a4bc598a99762bd590a94e42ed1b1594c4d904195f0b64d47f0aa4c4348c9296334578971c6908bc9392d661d1f33c1b22f43a547336274628a925e284b093113e30c4bd7b362ac8989475344c59d0d94b4364a893925a4f49796123638c559321766885e91a12d54c515390474c4bd812e4bdab0949c8af29e7149597b27a0af6ad470b250d59131534514d13243646196128a274408e910a2b4ce8b319e3341472bcab27a5ac6188128a2747194316633cc912e27d2116b29a4e4ba95d1a13ed1f0a994b0d22a2b797d3361c6979b21921ec598b513a9089091a27c4e4c317334446ce94d4ef)
(k 9 24 0x122274d94fc958e323e2d69691b272514c0846ccf272b88515394ec4e4b90a123e6884ecc926a5f8a79452d63649193b05da3e679532960af3645cccf5bc9585fa5e17e75a520c94fca98ef48454c948570f64bc7189c95e3acbd95b242be818a5197b1927792f1162fc4bd452423ad591431214ecbf46d1f15636c579bf34e3bc2fc68abe2c4162ada769f88f9d20e347d6b11f3ec4ed2f0ada764bd7d0cb19e4ed4b033d73324ad93154c658b52e25bcaf30257c4d51f3422628d85e8b948447d3b0a99deb58979b61debe89d9c6c389785bcef1729a89a99e514be93b1626c82c8588bb61c97ab2034a8a3249d8db15ec3a5228a52ceb25c2c62e43ad4524238c9795347cb795f1f630ca584889c9711390fe2d457d211a217238d3515155589131314ae97e26a6c8c4a5e3a53f09a93f47d1b29a5f4ac89d8af0b52629f8b093f364c68114992465454514b2a2908669610cd4849489b2e28d9430c99362766d9590f628c5789d236af82be54563514909432fa54c57d6f07b4d45149093a1b69c8a9a522be624a9a365d84c551272694d78a32422be8d83ea96344344bf0bb564a19862a29799e08f4e47186c8a113a28c5882b9365d86c8ce1b24585d8f617a4685da3e4ec5bcc30bb2fc564a19712c2234871565449a8d90ab284568b517e5548f9610d938c74a422b2a989ca622c29492313a5792f17d29a27a5795d17e4d454d610ce2a432455a721426889ca622424ec2aa47d212765dae224226c26cd938d3f3bd47))))
(k 9 29 0xa09b234c5083246c8e32c2ac8949a629c4f8589d22a43086494216e2b2578539a65c88d4e43147194725a2845e8e926c4b83f83f9121ecc32c29a94111a15e748a10c32c4c28b18ee2b447ccd18322c2e4d31c626c9ea420ef30c91069ab23345caba08faa64bd2129650c62947252ca83a4c323e2b64f471a422b2a1aee1b22ac5f4af1364a4568bb1422a4334b91620ee648e31b69f8a08718b916e4f5212b22645e8db19a186a585693d34c3249b1964b42f4a9181242b0847cc95c41324fc649b248a8a242584669732ba38c1fc30c974fc3a5470d94b425c5892d244334b98d313e9c871b3e28a4fd770d328e2f85d89f943272cb8ad2bc4b47389f2422745793f26c2bc588659b63a45b9594a53102de48887564d91621b2d085ccd9504548e91591d25a8a093a6c4352a0b1a13d1866c87d10e26c5394319a52caaa420725c8b19762fae389ea8a15ece86c86c8fe504778e91412c4a299d51c4bca08b924222c50c9727e7181b274ab21b2a38e32aa9683244fcb11b63a5471de39c5789f2ee574a1a62938a29371975049a8e327a51c9496f0c358c30c514b7172172648a2a72312438668c358c2e458a8e28a53a3e1ce3bc5493126c284334ef4fc29ca29121ce0fead8e327263c668a296e4f4b78ef27e8b83f8e7146584a08a916638c778d319a4885b88b986112698e725c2dcb5064a822f49a94b122272988a11126444d498939364322a48bd2624b4ae9621b2a68b50a713230c8b9d293a3625a39c6d8cb1c65645d89f15e15e46d6f0b1a36a3866a3e244a892f27e9193b))))))
(br 129
(k 0 0 0x0)
(br 72
(k 0 0 0x0)
(br 144
(br 131
(br 154
(br 117
(k 7 25 0x2860e7204a1a660c129d471814f42e4470c142cc385c93d50442c8b0af27439cb9204568510ba1a49c8db1a12f42ed6919a1a6528ada664f4a689d11a8f82b4b93224f44e8ab272584c495945c2348f9170b22dc5193d33a50cc914513a45c449391ac5855504494e22e64a6e31256432cc91123044e5450ba2b42e4ac94a54c51c7395642c9b92d3445e4da8932aa1268f951226172938bc91f514459530a6a3e85846a6e4f4e9)
(k 9 28 0x2ed5b15b2bc5655717a39cb90b934456cc908751c38ca3b0215e5145f0a29ce2f4509a936a5a464a6e31e99842cb90978af25a32c2e89f38c858bd5642e547266144c4ac233c0bb56c5286913a6049c88b28654caf95721e5c8bd3128f80ea578a503217e408a32165c8d0860a1638c518ad11a2f85c9a232433e5c85c92e4e80d2ac9723ec0c95311a204bc90e17e308528c90d647d6b0e34dc67ada5549e85c84f8fb19e408c92a24f44b94d2469998716e39c8f887196644b589f2f26243893a1022da609162f2224610b9192c08ad0812942dc648c11428b85c8a53442e445a8a16b2f233c458fb5b4d08ab2a22849c91a668bc9370a70cd14b2957951433d2d0cf4f46495117a284579d22a636a36299ac2196555790e960c67854d7913a38c4b8a71421d51f0a29822ac4e95968460d3715931247cbc8d1142a8823e648a166c609614f414a74941272684609371c65e84f8b715638c4b8a71424dc978752a242cd598f2e42f2af8c930e62ca89550cd38c5accb2462aaab97f2c215e998cf1562d6505371410cf1ed3d5bc176b78e31562aa6492f15527c2e45394a19ae38b7ab21022e4539d21c69bae6312554bc8652722ac3241968590e1e49cac22f22aa6891f38c5d4ce8691de5c87191f2bc58447d793a438c684b92f455c4f9534dc10e8f9611c61c69b8a70fb63c2dc55aa623e4f869ad62a6a58a28ab26e58465abe2de97ae63ea4e143304a897913a1764e45a88728448c2ecab2b650c9b92d2f62d4568a5344c395315117a9394b0234d12ac1a24f9760ea5a8609924b45e9c61425c84ba1e0bb344a301fce332c77ad624e284658c921e6d8508609969e82d4c117a2aa5d8c930e57845cbb075344bf13d15e7385d9d20a5344294a133d13))
(br 166
(br 117
(k 8 25 0x1a636411c5048b156254528a16441162154124c518db0b947c4e83108b4e4234cd0d92ec648649960621769c8a39a61741929c99a32c49cb708f56533030847c611965ea82c385e82394a5ec2e98d13a334508b1192ca8a995127c15e6c8588e934c2dc6b10a136b788f0c59b25d8db0e91744f4cd0d94e42bc478a39b6aa823c611423a4a09923653d272674af86b12652c1fd9731a63cd594125a4bcb98bda8e56c9985216242cb696128223cc89163228f8578b7142658228e92aa08a668cb27247c9f45c2ec3645c9624b42e81d4a12925591f08f24c295910791264f86499639cd1)
(br 137
(k 6 15 0x13f2168b89fa5a4aca39430bd2725a846aa228c284cb145162294224cd172688508b48c92bc559911b62d451850996089624bd2729e851d170e34b4958184c94f493871a722d45a50b55436ce90b527238ccf)
(br 147
(k 9 29 0x1762dc658ab19e136cf86b16134c2e48104e88f3242dca19362542dcad1b62ac324a10a0992194b084a2de28691962162288c210f26c678971725e8a08b097a674659430af2c48b05596b2c44e9613123a44098705895e22d4115a1165cb0a11f5054507f1161165890e1924e46c94323e614c498707f3a4a52245e8cf12a25c508db35215c349391622ec63c9b33a55c658578ca15e2ec679c61b6a48978b121c525411561b234c5d88b12e2ac7193d266504d48b120414a6c9725a83243bd6f08b67c4b95f14c55ca491f2a22b46132258447c810b1116524a2961614274558a22aed18cb30e1d255c588c9294c499a0e3524558b925660c859432a2514b08811966745e8a4aae61c52ab20a5364b094314214a4484499a564558791572e448d490e32da23e5c99268826ccd16e1422543c8872ec7487199234438d1f13e36c6986493a20447ca50c932c275450af96214a85852a5e4ccab08116232c1e4bd2b42c48f9492e40ec1c6578a247ca28b92b25bcafaae12e142578951592c4568d117234ca292305c9765281fc9d28a6592b0409762e49f364fb)
(br 90
(k 5 15 0x294d08cf216544ab8812de0d62c4bb0e752c2e46592e38c8786c9d20caa08bd)
(br 182
(k 8 32 0x2862ec998852ae524858e31361846d8cf1961acaa8a8829aaa524c586b17655ca98ab2c48587112a34c529510b139c568a34cc39c529a232ccd02aa64a661c4a88b92b60593246119636c5292b334a2b422460c26494331232d3d133196408aa858a925a46888714926c4988115617634899a8615e9c88b15a468a186894a6c85541153d2b61aca987b116668d314a24c569611a22acab94510242cb9850cb93642ace31b628a6585289b15e3249c91a8b82c46d96b2e65d90f12619a6985799228c6799119614a6ca3e09d15642ccd19e2ec4f85791636c498d93a41924fc99897334568a50fe42cb18931b64e48f84ba7a136388d30a5344748d493a342a2834c499726c83657b2043642ece91b638c9e95115ec886893e1b2344cb3ec205411451b64cc718c90c232c5d8e919e4f4bd)
(k 9 27 0x1592a21ce6881e53314c4ac810815dc3249993a18445851d5b13a8b97228a858cf11a2ecb914633c5b8e32d64e44688b91e284ce85312d2c24587da5614a688aba66524578c93641812e468b222b4cea3e55413a2966c9f651c9c9513a43654127a1592924ccc095317752c9f899ac630a9598b35643c918db2e4309170d617209715e5ecb912b6048b90f11629291ab238c38c998d12c636c8788b21654467a96184a996f50c8f94127a554b10564fb13339c33c5d8ef3025dc7b32445864b0e116b59170fb0815643ed490409f633cb5917039cfb2925ad3f1a64b91216f565230fb28623e998fe17222ea191614348c5ed332745246d88b2ac4fc99aa60b915657cbf9512e661cad91725eac93e2921c67da72588174890ea2ac4e9a212d2245688f97232cc88fb2c2a28408b90b914ca18514f4246b59330fb1d456d3d0a21744287113933ca8855c969624ac4284923e408ac8e31565f4a9a2e1626882ea8a164659912c22284cc22864902b19d21332c23127d9920b1625770ad524584748ba2666a4750c92043a50f1a62924599119634461062474afa5bcb094512eb18b18e92924ccfb1b62fa678a30c92dc292115630c44f8cb13348c2247388513a2945b9a24ac3ec689454e4458ab234cd))))))
(br 160
(k 8 26 0x32c8594311e2c4e385eaaa32a0e2c08ba1024e865a92102275910d911e9c8a989d5cc39c2f5912e41745c9bd27262c5e8d31968f8a993e2da2ae52433d373a44f4c13222dac48d4af238c3047585d0c1324b1081182c289991f4e43a44109d1791fc7d139344324588b70ba27c38d2315a2743ad6b3a26c8654408ad19ebc860992624182aaa9207f27a36c67ada74874882be81f5490d22dc6789d31247c5799927220433ce95d45b4ab0652465ca4e0b149c364bd302ac83ace92f26442c95908b1625c8cb17d24cb93021845a84f9b21b24d87497a0c42d47f19e1d24e87599615a5881f66caf2ac8d49591742b44daaa4082e8cb19e58cab94b16a1825d9ce0b55e43e9890c238c2e8be95a1a65e8cb19e274711a208b0fe3897d1c63bc6792716a0e4748ab1b29c8588e90fa4a8689270d12b45583ad791a2589170d91f4364fb0b22748d514216514589d65644a8b52c638d2d)
(br 70
(k 6 24 0x1274cc6c97730e5acaf9510cd42c4bca70cd21c324978c12a25dcaf9873ac4e54513922cc48a2a8e1369183654545c49c2c4eb2941928ba265a4749795f432cd1)
(br 150
(k 7 18 0x5d8b09d61d66692330e50ca495114a43c518648588d93ac3246090b312668589892dc42d6111709b3acbd066962544bca8a28a1d4a71612de38c458c128a334d11333bc334d33ec2488b0ba3245788f1464ccb78cd36251ca885b90a19e688b129559)
(k 9 29 0xad8a1a161de998668a12c4c883ec9997aa481d658a16c485d9453a42a6719454e42c4cf514b549c5391713a21c578e317265cc695b26e22e9c9831a224e999b213327e85ac217a514da985346624b18cd1454fc689332c22e49ca8e28e1c693a4616a16aa29471454ac365372461625c864ac222e9c8d115b27467a26226525512d25e43aafa12a21e0bb44cc590f604216898ef19eab877b1e17c6247b07b2bc45d7729215e33c6493917668ce710e0e9216c08aa97634c45cc127222e324d90f632c299493ad7d16d1a40851149cafa17e748b73342bc648b92922724791f346294aa962192284a198b18b55cc78b52aa998c78bd58c325270e726658c68466ad69183a4528b9192284d088f2f43adb10eb2c48f95735a28c6990f0be2bc998870bd49cb18b529c33445ca98551b214aa290f5f43346935a312919f65e53d09395e3acb19952a64dc3251714e20449c5e94a27468874a8a2d45ca5e14a21611e9989d32467d270a156c2c4c108f3641d68b97a1922c4810a9a6645c3249d29c45d8704094ebc89789bac27d864864a662665295b28e2168b8fa1172464d83ea665e44bcfb10e5ace311328e2bc42d2713a4586487596239c658d91c61f4608b734429c62429c6ca4e249c522e67445d3915530a294a48e332a544bc8893126882ec5e9b21ac2f5432f249c28ac22c21d6364bd1742c45ac5e94e45cc10b20d317a2ec939b21a42882111751c2ed0b1a22542e8c11c63e82c5171892ec858689b232c67a2612e2f41725297638cfb514162718c69b61f4658bf16e2ac4a8aa94a584428738609f6254298529421f4458c4a8e2aa689760e32c5790a296285845cc91624e858aa22e43a8cf33559))))))
(br 133
(br 158
(br 100
(k 8 25 0x1865d8618c08ba148b902933411c5ac291f65248511705230d890f227411cc49490623ec668691d446c2e4294cc2142eb4208ed68408974d42e4a287913a2152904597245c23ca10be29c668fb1862c4ba89d1846245c88f294214214b908249c2158913a56ca5929345a70bb10aaba2e58c5289f9de4ec24d1b10652c9385386139c30ceb11714e49d0f0c328c44cab14326a9984cccd33c11e619532524ec519270c329c2ece73ec1de618a7344890238a51421d4669290d2274188238a5172429350921562e48b89313a3ace969c4504a8ba5fc518cd17251c5588fa2e22eb692713a33d410ef1a21ce7d873a8230c998778e71fc538c5a1e19a2151711f4b430c8f0cd49c0c277861a1e39c6892726a28c30c9729447c739d61861763bd1744c1166692733d7b05292e2ac609a504b94a939330b72ec738cf0770b68985b90a4eccb)
(k 9 30 0x4ecc30b91562745d88b98216e24ca54d4538d311e30cc117662c8b87f31234c304e92be254aa8fb2a68f89d8e95c4428c4869a6a5089a8c112e182778a10b934c288ea4b447c58c930b750c2d5131f6274288a51661e4b89ce0e714a9a91316a678528ab0810e73345594230c609962da0e25282110a2ec208b919a6881a4e91023045d0b188f94722e4992d2da3ac2e4e70ab49c8111e33c68a82514a482aa4b94147c30c8ba1e44c9386095a2767792d0a316a7386085d26c30c8b9561862dc9d11f29430cfb11f21e56cb89630a22ac2e8932c24b4a70b48d22b4538ab32c6985388b0b943c4eca534430c558e714e28c498304ef44c7589d30216e528fe1964787d8ef05149c5051f10f66ca18ab22e3ace90a51de49c4e8b523e39c9691333c3ac559271ce33d494a45148d87395638c2e245c9a982538698d9a3e5c8625171ce5a475a7e2d21727596e1272e4a291e2a645c618479452e46c48bac246c559d224e30cb893b292534a98b52665047191333cbd0890e34ec112a699a2827589d14954c22466afa0d23c92717b0932aca18892b629a8b9720b95342e97b2c633cb687dad289812e44a361943094b19a44cbd95313a38c6057d0f22d5710cd2825d4c0949172bc8204b58932f428e25cc31747592719a45d451691432e4a514512643c778e70c31ce8993b08328a5b85ec238e2534c597203a9065c8c125a60467b1e0933ad4908792639c679272d6be8bc867ad64b46898b0d139c1b5171170c4cd00b656a8a6c433c692d24196311f534a54a4b1))
(br 154
(k 9 30 0x5c85db166886689338c344d91415145e8c903350f176c58668da5d4a28658d217699a8616e2c68f94a16617221c518bd38c5b8a72962865d8770d146cb0b2e116172182718530fe58c9724e2246996a334468c59768f8969552dc2e4b319e3bc5287712d2526888f94e14b11671ab213a3644bac214e648669462acc30cd2862ac5395911f3164bab606192eb188b91f3346991b28252c5586524e7488f88f8658c3305450bd58447c66ada2cc3c88d1d21729387494a2744a48faaa1162f4469330f25085c9a214a4a4d92b45bc0c930d0f2f2544b89a52ea5a51f10f1dc71871ac256c998e94ec12930d59097334778a1ac22ac61d45083252e69b712762c45c36430d8b43c648ef156514668b739a284bc9b758cba83f897a4e999531ab0cd2c6878ef4fc13f38ccf8a116628c4392e694a58b725a34d5b0cd0892e4e71792b69d829c4b97238ca98510fa1d4468669d22846482094a145334770bc9c6278d107d49c49cc08cd5541b4b68a532e554bb47cfb028e61af2274b692f28619a25d5b1295341a2618a745c4fce706d2ed1f1562dcb09d624e11727c6c9592a25553f2862cc4fd971275e4b595327627e7785da5a2f622465b0e1170ee38c8b52c61c2b49733c45c778cf344186c3946156758b194316d52caa8a339c38c3a4ab0ef2ec25ccb51d13)
(br 150
(k 8 22 0x7d82eca5236604bc8d3182a28c915638cb89412b4718388c2644779a92c23526496d11719e6c8649a215aa093b16f56c3447d8c9214c30d34ac1cec59432f25c42b8b71064cca088f9415b4aa93b2c214d224fb256668324a71475344f9415244a4308c917613e668d33ac27687867a665149f842a9225669852976256648eb564142344ef19257ca98ab1c65247394727e46c9d8eb22ea585a8599ce65cb5814a4f97639d170ef28c15d790b1142344d998f30e2f4b58e71928f8585533ac54d5b25650c9d82b24f9763253f0e733d13)
(br 162
(br 100
(k 7 20 0x6a416e618a74ac8f86692b1ce2ec5398213a748bd04911e528294e96f44ac4e90f5845842ea862c24a49b16e9598531656c678e72be45ca085b17622eb08aaa3e1767d996038d7d234c312a5ad4916116638c4d8cb1ce1569485e8ab1824a4528591663ec7491f49c958cf44c47ca09613ac4ac7189b2c25c87481dcc314e7789d0c147c6c853a7623e3a4a193b2263eccb0659c68784d92b2f42ac7794a11725ccd0bb13a6785d9d62e489)
(k 9 25 0xab8d243c8f84094b44c27d4924e10273a522253b22e29c938adb165044a51f2aa1432762b4c323ea487192b2264d84d9ce23e554a49d658875858a921862252b2f444c9d8cd24e4ac8f9471ce2dc4a8b514e2080be608a723e182ab9632e21ceaa8abad6126a4a522745e91a18612947c892940bd50cd48ef0fa43cb891229a8f88d14a5547d9415b42e2c4b225844a45b849a1e26c4497d28e0d2ac8a728639c50c524ef0ee29c6851f11f2dca388fa4e22673841a82588418491ce528a098529244c571591367d8a4aea585790b219156c5f47d93b4a4294588a717ab6841887aae5d5790aba86ac8bd91f28e654ac849554282abb0a1f64d8b68ee23e305491595843bc2951724e63cba9612d61dcaf88f27e51c759992b22f51318539c29ca08a517a30c278b525e1de7196f0c20be9388b4acb911f31615abc88ba8623e3b88915f26c22cafa26282618959c6256ad845ac25243bc2b529282aa825c7399d2d622d131173bc27ea1a524bcaa861a9246c698b6a4e5057d0e32861de5a94952c30427c2b69f8e725d1725e0972951f1431ce5d8618bb23c4a424c438a09565c9de16639cbd0bb22c4bc61a9622e699f624e504eb364102a084497d0ab1852e55b3ec56c6511f24c2247d0fb5c415aa08a0a52668ad9d61412056d0a591f4a4af96b1d64fc97a8630a5b447ca529651cb58ee1f64d833d3f03baae7794744c55c5ea921572dca48be99e49c5e8d315b47d2b0b71432564bcaf92722651d4d584e9))
(k 9 28 0x739750a532c1fcc30e73bc618d31962ec64ab24bc939d9364ab858a921f6468564c93348f8eb1752562b29fa2616e14e4b91f14655c8794b0d2234e319909d3163ec97889172634de8ef564589512962b2d09490d24cd9d0c3073ab23bc3487199a14ea994923e648b510e23e528eb1745d4ac9132c2b88898e22b44fc958eb24e524ca8893a422e9f92f2d2524958e716e2267591f2f416e748519722866c8c31c62f42e42e4e91b2ab873a9219a24e5ca3e22e39ceb5043bd1b0fb0fb524739571412868f8939d212f47c4d9d624e669612562ae898c58c33bd290831492767794130e50c698b713e0e330c972961434ec3bca12b64a46599a177524a389314a2f4658d9142aa84a445a567386889d91646c5d8d32662dc6694114923c74861b2214339c9f0ef12e22ca099116a3a52917a5c84a4ef2768785b8a515639c30452ab227e5c95325216b28e5542562c9788f13e43cb7a4e1ce2ec74a2e286758aa9410cd38c8d8aaa5254ca193f1d6614958a0a4e24e3ac3b8871ce55cbb963112458529a2366a48365411855b4335432923442b4619d627e5289fa2e4ad6b071a7e46ca998112645cad8a0aaa2e4a196e112a3832ad496d49c51ce330246c5c8932d4126b69712ee58cad96930e1ce8d9531a2524a3a768f8a489fa2e2ac5d95f1493bc5087719618661c9fa7627eab8698c32dc4ecafa824cc2e456d3b15632c2ed492ae9786094314a73897a560514eca498547c22e1de45cd92ae47c7389b1825c8cb282234930ef21e29425c9d19639c58cb70a15644bcab0ef2b2b08e33345845c9172f43645e94914a25e4ed0f13f34c8f8345552dc5588bac20b71fc8f8b91c630c698974ad273ec13e47ca39612b29f82ecab28438cbd1532cc45ccb11723c458eb14628e9388f99e0cf4fd4b0ab39c33c779471ce9d8678bb50c52d2944d4d)))))
(br 135
(br 154
(br 108
(k 8 20 0xb522c448a50f2a685a8e2284248ad1a229c22c5c8871d6312538c31a23ec5307a4bc2b08d1592de5c9311921fc75875926252569131872c268c6893122e5289e15a2d42d4b91421728b8469a215e38cfb0eb25e538758a515e2e8738eb15e44c8904394e174c318415c4193a0a7186278154a73ac988ad0b61fc578c904f2342f29e93124c15e49a261725083d30439c3ec204a716e47c2d4711a22e4c30a533c2e4508ad0ae275130b91941865c8d11422b4468c910e4c4e302dc7530cb301fc449865a86196e4c4598ad0ca658418b315a1025388b22e2e4eb16d153534b09a526230411a619c64bc309811292e4af25c22e6253d1895cca58b32d62b2a88acaf21c62889ea524eca38a6aaa54c30c6582b94e33c4b8b716629456a6e2d65344b9952f28f85688993a3445296127a12e718ef16b4dc61cb90a145d6f16f2520ee9b96115f4f4899173ad27)
(k 9 33 0x32a388a316e2951f2c2618e70ee284578932e40925087197e6c4ce8c325247c4494e174468b597a0e316e2fc438a32042e85111a274348cf2b434c5f894a8e2bd1705698639c3f8e316624c5b84f97e25c469de11f1c6618ad14a3ac3b8e711a1fc498af1b62cc678cb44c1612fc4b92f2e4738619de1fc5145088b0fe28c9389338c47ca716e33c6585114a1745e96a14b2e46982e4d317a25cb896947c6585c8c35e4c49f61f62fc5b85d0a147c528c30ea4a4cd0a517a34ca98bf19e4a447cc34f4186948e70b526e39c5b89e0ea44cb55cc318acaaa5849b87707122c358b31420892d45c86b142438ad17e3bca18578b927c5ac8d16e2d61ce8f93b2ae4bc4694324c30d3125c28c14650c2e8ad224c30ee2fc758b316e2843d0a11261c650c5f8cb1661743c8ad14236c9716e6f498a7a22630d8713d15a2851711f12e2bcbd0b912e4dc2362f49725a61840a623bc52cb70eb22c0aa8f93e17339ca59552b2438a10972bca708315e29c778b71664c42b423430c9f224538790ee8f86195914e5443b88d38c29d3d075284564c397a27a8ba4e0eb236564890a32b4a19310eb4f42251717236c5b893142669820a6a3e448810ea0d4249bd2621f4358579160d6518a11b61dc30e47c3b93d142124af3ec5b8b31c61c65f84499e0ef26ea38e31f64a42251f0c14f4a709d25238d170970a7274598a11612bc124a532c30c5e93716e45ca186b0a32e4678bf12929c50835262124310e327a919923120a544caa91f0b715c7da524f41d4b508933c09a39ca52742cce30cd2840fa285891e41c42aa949822085188d14a2dcc919d2c2324979722d2af82745c93b584508a316a57c4195114a3055908d2b4d1))
(br 166
(k 9 27 0x2e4e32a64ec3ad6f0c119425ce916f12ea8844a2615a4e87796f49c1c66d8e7182286614cf1462dcb111f28a525290d9147286718cf25221d4b12734c3a444ce316656cd18d92c22dc698cb30e28677874a3e2d634c2cd451ce61c678d94a42f494a9225244cb92d44b449c408d31de284a496a2a66492f11a226a193b26211649ccf1d60973ac5792910e0f42785e972214939b2226d18a63349e89889f83db2ea184fd3d1122c4439595cc2862dc649a933a585a32aab789893d51c4f42bd433bc2c2a1b6e1de28ab994b2a246d5f1274a44a421d3d0b120c32a409c616f225470c91552c55f19e898a38ef13124e4bcb69772a66c4d599b2365bc9e9c6a488d8c915e2d4948b90cb38c4f8eb28e292568d19621c6dfa3e1471125154327654c8d8e72ae5cc51c7f2de1922c48d9c61367789393e236204871312dc2c4cf252c388f93f2765148d8ad2c20ba718b4a5a1c6ac8b093b5bc55d490bd88b50c7596123ea385899e2aa5252911f2da3647189b324334d35acc3131091a62a38be9613022969387395b3ac56cbd4f456d530ef46ca284d8c338c4f4db1814a5170b11a630424e608a493644d2912721c2c4aa8aaa52524b696130c2f4224c11a65249d9612629e849d291662f4e904d97a5842e4a52844f42e51f274162c49130ee2ccb484718247c8d96128a2e47495916e1d2c899a252112528770ca334568812b2252608c317a24ccb0458932242e4db12a3045095717a11e15e9496228cad8589662525b8578a532c584a28ee15f1de4487711e8f86592928a2045b91b1745cd953240fe6195e27c778c11022f45c84f17725c5452f17b52d2707f21c24e618d624c2951f13d45cad85852734c5bd5714315e47ca48d309d32d3b13d1dc2e464a622ae45d5316346cd90b913651425cc312f16211e9494b49c30c7f1595b45bc9f12921c21cc90c927e2a64d99a18611a4ba2e13e5254338cfb)
(br 150
(k 8 22 0x22438b023a4568951422f468834427c3c9861365888997a3125296d5bc9885b1d66944f1630f4252898c3162182a18588e25b444cbd1d214a2b4688249923a4508890e92f44a8c24596f2263246c93716f4a4364a50ace189da36694578949d615e4a4a88bd0ca2045a8e32dabd93107adb85893b2da51826e4da265255904a44d8d115f2943085296a3a43885b9621365e8acada27ade4c42d8eb64c3ec9889f2922269493d0e33248f8578e2604304ef19e2b44a8a50c58c594e5e4ca87d0a6674978e329294895182688608752843248b9d2428648a31420b6718af1d224cb689eabe1c42c5430a31f4564fb06333c8f99a09b8fb0e26684925e2544594326246ca2962164348ac942302748bd14e364d3)
(br 158
(k 9 23 0x294c32624ec938d31262dc579b245c19abe87dac2084688492a64c57b05ea2e6588914a16e7d87da7607f2f6a985ba2e46c71986c485c48d8e3584a293b17462445c7d8b71842e84114e4c5a1324388c495a16145cb905eb464ec64864a2e5243ecad1716f45c96224e2bc22e5e82f49710a648af0a412eb89ad4c4d08c48e89f62cca196d14224c579312369d8515171266145f94b2de52475a8e192668d10ea2e4c103043497ac496d14234456961172294b50136a98473242e8b51128b864a76364679d21812da8b9552922e45a88bafa9182c47498912633cb88618b94ecbd246584689496c4276a291f26236caf9c51ce284578af9b2114c49235e418617230d3b22e5b8b517926e3f98b0c316e6c4adac62763ac609a21614ecfb07596e2e88ba8a2a68985cd7d2aa5dc919472c63ec5bd49155614a599b1d61ce8b857ac2938b193b28a162618711b23ec2e8e91b349cd30d12263a4bc84724e186344b90c3304224c895b514514578ba1f651c5c8d20c95eccd8a517e24ccd1732c28b9233bd29)
(k 9 30 0x1130e35641262bd590e34dc1a56f22655c758e702aa4e4bca487111625c75869364c12c422e2fcb111a3ad5b05d1c64791b13a284688b914726eb08852a22b4748718b7a860939b28993f08bab29ba8e1f6ad82dc6ca6e24ceb16f6c43ac939d228e106a19692924dd512f4364b08db28e13e28e61aa228ea9837eb5a6ecb8a999a26e779770c3564758a396224c738668578fb2c4498c31d6a48348af1962e45f881186334738930cb294ad96158c1732ee7d91711a55c7389315a58c758cd196344ad8bf52c9ba5e296334618fb226bd82e5371b220c5796e15b4dca49a6948a388995714715e939531a22eea4865d6b30663ca997b1a62bc49ac6948bd0974fcc09432be8f851c8913f0bc9869d8613324bc9195f24e524b11372a25e4ad88116e1f45cc9ba8eac9611132b4564d313a2a21867191f0971826144594e26c30d1324656cc90a70ad30ccf2f49d89f1ce2cc658b714e50c569610bd524ad8d319e274a885923e5a8649711ce6444f8cb334584a50a194e1928f9d214e26cbe95922617a978a53ec50d170c911a5547d97923e2b4609a21d238c6d8ef1a22fcb08cd1822d44e8691a6324b90cf16229c5f8cb1261823446489330a2942d4bf0ef224234ad1a68f84f8a51f62e8a49d61d634d5b12726c09747c648b1654ad9272e42aa93a8e0973bc69b0223e2245f8ac9a22e42e9171d22c6a399a28e3bce313b3121ce49d7330212730cef2962e639d590ef5c447d6311f56c304e91735ac39c9b0b524c7da2694a8a26e49c174a294938a4dcb115b46c36485145254668a115a2e44e961312544544b08e90ba648cf0bdaaa8f8750e91b22c4568bd29451cd11235e49da621125244995f19e25e649870bd4ec688b5ab21924e867a462de3251715923e6357b18958438d951590e33047496b2be26c468771a22b4d90ea5e56d)))))
(br 137
(br 139
(br 87
(k 9 26 0x738cb4f4c9274d09950b147c3bd3924e2345f5892ea18cc90ee2543f89328e6343a82306d89c8922d44e91e4c4648950ee588ad87213c5a5570c95854d0b12f40bd4e444a9a328c11d21de312649b20609629e88d0b21f41629e8a51b22fc649761924e85b4b126c749560b10f6a68bd17e36c608d92e41b23a8349692e4aa87d15a2844686cafa58432c98b12156289710469b2528469920690ee22c4986532e47c56943364e94d44f454cc90ef3652d049d4d2864e4bb1b24d42eca117227c738a3aa629696ab216f49c3a48f9892e21d2a696b2a630ea18db2b2ab8a1a463ac27a1595bcfb1d2162aa87d15a2fcef31249d4b18f2e6b1813d8131e54cc39571d247c469550fa5644189b2c63ac5fab6089182778b50ea24c5d8cb0e91a423cb10e965c3a4ad0c31f450cbf1722aa8f95351c55c304649de2ec3e8b514a968b09592fa6c8248448ab0e2674c108f98632ca5126324352469611b22b83a48d19452cbf1632ec3249d0750c127c6d8fb1d2324b94d529)
(k 9 27 0x2de459860bf55c7f2c251caf8618ee12e5e85f9964fc508618ef11e4d45a8d11722be2bea585ac7f55c659ce13a5084ea7e2965f92d0c32f53d0cb65c2fc5884b9564fc930b11ce4a49392d17a58c77b0615717e24c9756c136778a3ab666ca98c335663cb788f0ef17e23d7326e4d426c4294d11e1ac659ab24e9f8a125a2f4e30619d238c528b91262c45f9832b657c508bd0bd4fc9f16f13f324c597534251c5e96b0cb5345a5290cb57c25d6313f38c738ef47c25c2f45f96222c9a9391d24a44f494a4e2e48f9b6068a524f89493a2d455823e4b99a30cb12b212927c9b0d1182968af94a23e27a6097a16211238c9713a17a8f93911a508618284972f48f027d3525229471060936ab8392b223cb91351292e49f96d09b34450cb10fe294ac97e1262843044f49499a588ab0fa0b947d3507715f47cc304da52be8abab227a47ca50c14b4ef09d55c9696d3345e87d08f13c26cbf14a2e42357b0bf104cd8ab0ab25a274949372de23cc309b54c2c42d86b27a9f84690e0b6a1830c4daae5545ed5f2de4a4a992326e29a9f84d97a142968ae10e9a99215f1de4a49715727c7d92311e938588a117a47c9685f9822e4db2ec1fc49c2b82959b3bc25c8d2ec2ec8f0be27aa58af9961769f8a98fa0b98be192be92e5649484b9a224ed08410921d425c8b0bb27e9a9861de47c9f88f1622f4e30970fe4d42d8ab96f4fc3e8871c624c8304d4a187b19611cc31352347387519238c5088b1de58c975d42ed2d36435a2845c8bd16211e4d85f13e4b82dab652c4dc6caa61293649a9ab31e20c968a1136558ac9352527388f88d4fceb))
(br 125
(k 9 30 0x11f02bd3d25a5156f2b2204658ab12e1fca89ce69c39d3513621c2ec3fa6a36d292622845e8571512ac2e4811294f44d44c4af27a2049d15123e9f85798629a2526487f12e2048f0aa912ac84f9de2b24fcaa96f3642724a4558d1172a697f2da284a88972f24c4ac8d92e6588b98d110e23c529ab33a25cb69792c2554be8c927a364aca8a192564ce97f2ea5e46c97307f5544083347f4d4358afa3e514e706b52d2711f46c6ac3bcd9ade26cce89330e2ec4589e9b21962949f27e2f4365812e24d49695f1b6a187389eb1e4d42b8871b211e4f9450a184e92939d6f1667799f0bb57c1b2af8ee11249893b0e05595e15c4fa4e2a25d89d10224c5c87728a9f87394613ecba4626a13d3bce70ef4a45196111f21c4f55f1025143ba7623e5441924ed5f5bc39cb327227ca59591b64a45d89727ea982ad270569962149c8ab2fa28c6193e52cb78c189a9ce54ca596127a9489391e09f4d4bd13532432d231b650c9da6e13d2620891729395654c4f4e725a23ea2877a361864c4748b925a5bcc190227a4ba9a28a9d8649b21ce5e8a98d95642ad2307f4dd5713f14d55cc788fb0e23c4f88f93b286949232a657d5b)
(br 104
(k 8 22 0x5cc62430ec5a523253512949d1f24611f1965f8854dc4d56d189284be894ab23642c49e8b51292744a93106ca525287511f3243b843ab221425c8fa9a14a498589590ae508ac94d2524d84d8b30fe6249483f9862d452996678648cf137294a6a5a0e228a8f93d15f5349397d55c2fc32ea68ab0fa174d38a39924a4bb14a33c4f8c30bf12e1625c8af8fa30c30c5598657c4b97b13e4ecbb23628c5f8ee29a29a588ba17e52aae10662cb188fa8a4384394761c4a45143fa8e93845a4618219a5d8c330e30e5f85bd3b27d3514d4b4ef0eb09bade5a4b5b1658c0b562d4749c234a99691b428c410eb20c51d5f14a0ef4a4512ea5b40952c4b68cf535590a6a525d49b8ba1469688f8499662fc518cf3245349e83ea5251c9b8afa3e8d828d6318b54ca396b2da5d454cd90eb54451d4b0c933c104624d929449c8316957c4a5594d4e7)
(br 97
(k 9 29 0xc64e9b11162cc1fc8f49c5853f0c95c44a8a69392c4ad92b15a1dc5c46ca7a1b25589388f2ea5843b8ab1274d57917b27e32c5596d2562b4ab93b2eac382d527252174a69c62f617a61c8b2b62ac71893a8e4ec9594b5ac4a49a92b0ee254ba96d29a47ce90714b419a17249d9705329a4a57315a8f875069274b08389c65649f13617216c4295117b55c6592d15e13a9f84696212e2e4a388f0f6a18659361625e8948fe2724fd592fc1669d8448ac94626c28ca51624ac948afa4e6c8514b11dc63c9da9a17a428939962b22c43b8e32bc144a186ca7e8f8a381da4e23e9487714b4dc51c5109746c4a9d22be53474a5a67894828c810ad4d45782bc8915ab98b30ee4fc9d89530e1724b98f2368f8a1ab62529e84395138c1f4b7a8e0eaac8949b21120ba5797a1c658825d272be4fc4699226cc102b95f52ca194514a4fc6c58f27633c5d93515f47c0bb2ad572aa2b45a92913a33c5f88730e52c4796f14650c2fc850b10b123c608e329a2b44a4e913a2865a95e2762c44797205755d1f51c0fa3b8b5871a9a224a18559431c6255790e36743249d2bc15e949d20b6d18b9b0e1472aeb9a3e2ae3465d97293869c4faae47c4795f27e28c408a526a33d2d3bc5344a4a684f54d23e4e9920d4bc99d08f62424855a7226a389590ba204468519821ac47c518fe2f46784e5472a22ac2aca9a7a51451c9e9921de5c8ac9395e420ca98af30428c57a7610250c4b8a195e23c6792b4a423cbf0af4b451d1b0bd12e8f962093a7a1156f2622e6ac87d28627acb8b927617c9b95713d116a289ea521ab55c9b15f26a8d8af8ee2529589aa5a1124f51f364e7)
(k 9 22 0x51c8f8db0db49c4d849c77aae1894a4e93a219ad6894ac20d2478334b123e5c8749d61c627c27c9395f11e8f8ca5782aaab8b911e61cef12e48c3f8eb36412eab8af0ef21c478e90ee2e4b309711f49d5311f14a324a38b311e38ca288113a2b4cb0ef0e323657c598cb53494a5609f47c7197a15623c0b2559b226c4f8931663246689d23e32ce706da6a2c4ac89b166364718972869b8b939c3049f1b655cc48ac96212e55c55a7e2942c4af9592ec4fc73936102be8598db1292ac4a89d0e32e4478a549c162609de1de04b8ea9a88139c39cb136425c9f8af1162eccb1390af2c4cf0439822ec968cf2ae26c658a528432cc48d927e5f49b8bb1de7486d8a315623c598871433bc508534af33c40823cb1156528679761629b8e91371ce5ccba96d2be294778cf47c39c6c93f2be2ec778db2e425c50d292be5b41c55114a674b097517a5f83887193f26e4b48f8558b324e21ce713e6089d14217e5d8e914a1c65e88f85788939c5d9b204267a6aca827ccf23617a3486789f2cc5588f9c613e33cef0cf4dc6587797e24e5c8948db14a23c518ab1c62fc1ac9b14219e5e9621021566085199e10e598679962fc2bcb939d6b0d91c62c226a3d99e47c47cb11160b949c588a31961628f95726eaa89fa5a0298ca5788f17e17e8f89d14217e588cb0bf33c55d2d39c2fc23e3a95713650c9588139c7192313533cef61cb5)))))
(br 157
(k 0 0 0x0)
(br 141
(k 8 31 0x778e93346188f94e9a96129652447cb10ef4b4bb92b11f4fc66c739694dc39c53af21635356f15b15a2746ca8248c2ec24d1f2cc5140da7798b2925d8b124654c3f8bd4f455cbba66186948bc92d2de1f4919332525584b8a31621415145888f2ec1f4c32de4ccb91c60a2992618c29454e457d6911f2e45e85e94a1865a877a46256948a12dc21c5b8d914a30c9993714e2845885baa62f4d3030cd917a2c47493f2d22e44d52956c9e8e315f2dc69a2e0af8c31734e4bb8e347c54c9729609d3bc4b99aa296132e5bc8b95b2524cd2f025126504b787f17a30c8b92914e1293bcd91292e4364d32662deaf8e326c0ba55445cc92dab892f2be14a334648a14d469cbd0cd6441869ca9a26a1c62389d1b24cc588c927223cb912f192bb8af9172a64d84f4b748d31)
(k 9 30 0x25a1fc2864c4c916e25c5bc9f38c514988c104ba7e55cc32e61b2478c90719865e85c9421724989f8ab86ca622f4c49692b25d8a113538c5892d2ac4d45295326e5bcb992d10a2f45894e1766586483faae5bab618650c7392752c6982155914532c32d272d217250d7312f2de4fca99ce26a49d8f0cb31621c5b8936044d49f961286b18938bb1de38c558b718236c458d32c24d8b1a6e09b3047488b1b22c52d4a45bcb99a12722c4c48bd30655caf935034d4b554b793f1de1d4ad88b2245b8a1936948a10ad9126cab250456c9396f2a623c650a52b43b83ba6229a558a58aaa8648c3a8a13062c4af95726a4c49d039cc797b1a6aa8bb14e948c5a6a63432894ab631e4d8772a609a988ab58c4c5750619433656d1291769695e0ab08912e2bc4d56926e32c2bc65ab25d9730614b4a58e956ccd16d05ca7266877a5a2dc58ce31395d45b5710b1ada284528e92fe644c195534e57ccc92f2b65046997b4d43344e55530a9b830c2249a972335a927214a688bf9c64dc2b46cada1a2335850b914a64a8a19a21c538b932e5cc718aa98624cc78db0db4fcb6aee1c62b4285350fa29a6682dce32e42f4651353442ec719922a657a628f85d95300fe579532ee55aae29c57c8f1ce2048f84e9de316c984785d19636c9aa7e9884eafa38c9b8b08d933239cbb94d16226ac59532fa4dc971570bb2bc4b8cb15a38c58ade26226ab09a60be85d30c528873249fa8a13a51469a9616e2de684a527e16e2fa5845ccab5ec2b9833242946494e19258829d7b23c57cbd0bb8b7962afa4614d4e474aaa52c5f45ea8a38c55ca6a86938208e90c92c49a8b70e92b4324591a62f4608d11b2a083055b2a6534b49614a53d)))))))
(br 133
(k 9 32 0x2d48b93727661c5894149c30c850b60bb2045c9352e25446491711a2c45285ad27322504cf98b2ee6048993b2566184f92734d1f07da9e22c8b9b217629ceb12626a55c2fa938eb28655ca794ea28b09175542ca1826ca2ea58a31570cb14e26c8992e4ac69963116558b096622e998b1830d331b29b91f11628c4da6e1fcab8a73325445988b1066bc4dd3530a2b44b89d94f3ec588c114d26a2fe4dcceaba8f81fc4f99914a659510693ec5c8b10822b555136172584618b315a6144189b3641f629b2226ec3a4e1274dc369570ce28c668a71f64f499a9604e91e3345d92730ea78ab10e25c4584e8fe09b9b259aae6144f93d14e7588b92624e27662cbc8c4a9e6154114a5f4aa9331d62acc394b13650c9ea8a5b8554a72fa8d823c599860b6a291b2c6166938a70a508749ccb12726c2949389fa6e5054f0b31362ae9599a26e29cc29651364fd8714f28a28293a3e28a1869ba266784b8bb8fb1564cc2e44b96ea295d1593348d91714e11b364870b9214334cf08530c10a24c4f8c327e4cd571769d855d4147c2ec55c9744cef013d3b0a50f29388f9b25b87b2ae1725987f0a696e6086c92e12e5183394e2e2428608c50b934cae91f24c56453458972a48608628d90c220cb7112574429de16e3649b0c0a7a1744697110a304b08892ba294c9062aba29c99852a8a6785b89b1722245387b10a24c519491f4304bd96132c1c5650305174f49984f8c10f6294568a34dc6051f1666682dcd311252c499270fa55c9d88529220c4d834c9323e538478c52cc6489719a3042dc9f3ad0f)
(br 160
(k 6 31 0x3024f45689d2ba554b2af6634659771b26548da2e4c45c8bb13f25c45d4713129a574a38c327e7794311b4ac918588d91174b4a4a4e27e9b88b8d91965ec5d8c347c49d4526628ca893b)
(br 135
(br 88
(k 8 24 0x9e0e208f2d44f04f29c7d8870562651f07f0cf22c5b1514b4315490aea924d81c53b2742d429c7789e6c85a8d917e23e3bcd314a498279f620c998ef13623cab8c51265b89f22e364598a717e1b4b90eb32a608af0bf13611a2fd4f14d27a4bc2f9652921fc778bf1364b42e4af34c275450d32d42e4d914533c6104faba302648c1112898a7845a622642bcfb1665146d85792618a5184c9d627a5a8459b21f64f44088d29a5142bd313043ad371511de364a507b15aa4857a2633d4b0a72ba0af3bd171665e4525451b644c3ac898b72d4678990c13ec9704f94519427ca69124f42dca70b525c22c8f11a274274c90af33c324678a711a2a8ad0c12920c1564af1a633c2bd131576a49b14d2aa4f46494a2ba154d91b11a6116629722e653c778969f65ac899331494bc364ad0cf1fd911632aa19cb99512ba15eac88b9d6514235494c527)
(br 96
(k 8 24 0x5b9272144398d1272dc668bf2bc2dc970af36c234b30fb0fa5186289b2d416e7dafa12627c5ba5a23e5681b6578b50aa5845198915c3e9592242aa5795925a1e43d8ad1662fc9984f99a1f4ef0930af224c90579363bc15c9716e28d3d0d29265c84b89f16e3bc988b95142e46289b25a1b24ec8f8ef49c6688511727a4dc7797e4cc3f8a31122b4659022662dc2344926227c598ad0ca2d4a28b95442dc938c919625c3247b25e21c5996508b2bca7)
(br 152
(k 9 27 0x32a3ac69296314418628fa4e8698d926c538458c523452ca305c9b2568698db0b7234c08a70a21f4b295e0169265f8af2a21fc568a31f629c4692e538671161f45196513e4dc4b87f13a1264cc539472bca89271d64f4288184b92b46c90a0fb1a4b301e49d2ba4cc2b83c936044158b29f6144b710a4bc2287b16613a26c9306936ccb09b0e2604a887d1375946c8eb0c5534a28971745745391f26e2b45993d116678ae8fb196898628b92662743e84112e17433c5116628c568af3342743ac8d08b28c5984993624e1eca708d2bc22c8b8b32146053d0c52e2595453242e4126a793d0f66988d45c5747d27651ca289d9de28c8f97e14e598b299236cc48af0ef11a24c5792e08b26ccf04d8cb5749e94727653c3f8fb28a4cc538d33125b8aea5e0278e2364598ad16153d5d15d4fc20828916534a2aa21964f4cd8ad25e1b25c8c912f33c3247f0fa29ea2a4e10614e1f44105694f575773124bc574fb0fb4f4554af29a514574db0af4cc49a9603716e4e8af334a5)
(k 9 28 0x1592de49cc295d17e0b42e8890821325c85c9275142e4ad2aa5344f57b13d54ca79725145b8790aa17d2747d0c933c2e8579120932e4ad0af2d46743c84c93a668584b716a2b565015ccd2645a8fe155584b28cb6440552e5614bc61024ceb27649ca68a699a2ca448c219aaa8c513a5c48d1512b22e4234cf364364a28b927c34825caf29a554196578cf1464ec628612643287910a18a448a78eb2fc1a4b30995142dc2bc3d0c228c9d14549c1d6114b2ae20d25796a1922a83d89f2a64bcb91c45141043e8898af16625c5b8ef27a514690af49c2d4551c45f49789f0f65c94d0209321a44b87b10a2e96119a1887784e92e6649d871224938b316e5741c45b8cf2663f84295e55424e4493213e4988f94e11a168a793a14e53cb91335344b889936a88ad12f10a9e8698851a42bc7593b03e0b48d94d1f645c44b0207d0992755127a45c8d8fb11629cb09811042147919a15a6c94a0fa26c364b919e09f2dccd0b73244489e8cb93d32cbf09d13d334c5066a6ea685ba4e16e534518a717e2765c9273bc1729d8cb1127d91311347c2dc628669de25d450eb36249c898b9266c88514b7664574ad06cca7a7a4ecc39852c25c9710cb17e27c4f4a73ac114c50c51fcc685d0eb2343149e99a30aca89eafa1123154d0851ad4ec3e8a699a5f44689f23e778528ad1124f46589b3ec196ae8612fe52cb59572a653c4b8a3b12a285ca26c086689395a44c628894b481))))
(br 95
(k 0 0 0x0)
(br 153
(k 0 0 0x0)
(br 159
(k 6 20 0x9f14a564af18624e57531102186608988d92c4568a7898986558564af26c23e2f97205596a5793526e50c8f8872623145c97d36d171311622745a94f172324558db1662ec6991e17277864a8a48ca893b)
(br 137
(k 9 32 0x2a28fa4e3ecbe9652b25c4b094b0bb32c9893b25e2cc4d4ab14d4d48ba5a604bc9612564ec3152f2862c65bcfb1852c226c7d88e26a5c89d049aae2b8a894d5f41a44c8aca5a3245d83894a29a6284c9622e44ea4e02da2e20cbc9614e49798710a2eca19d626a25eb9a8e2b22946697b2aeb88939470c54e49a8eb126a5852d4d3025c4979472ca30d312bc30c4bc49caba2e4b42e67d92b15a21c41860a2e14ab0ade56c4989d2e235e9885997205ed8f49c6c9f64b4bb04f8571864bd270992e44eafe0cb18a8ba962962e4ab8bd93650c5d89d262758938c32a2a395e19640aaa0db1d69c94d19622c2bc9b19a2725d8813124c42f6a6857a5a15ea897d0af6149188122e9388b8c3102624b08ad16654455a9612745d4723c22eb99312a24bc5593b0c352d5d0c518632c6d8fb51454c4f9461851b145c545350af4c4cf88ba5e204ae8579821fc42857a3e9392b2ca514972362a22bc968aeac252c418970b112e26a578a326415c528ad16240854c58a4e50cc096527656c958a9a8e47cc30bd89728e61a6217624e4ca4667816d5729625c55cb31f62ae6193b132176968535572bc1f68d90e0af17647cab8852464f88f1723245999114a2742ae52aa21862b46112d2a24c86c4af1667042bd912c453ccf0599626c86c83095e33c408fa1f698a4e0499629c9611024c4429710936048f9351b215a2b257a5a5744ba2e77849d571662345a99f2962ba6c97d2aa59433d352863145597115128c57462a7219e979172563ad37)
(k 8 33 0xd32c46c9610fa21447a9e29c2bcb98d349c4b8ab0d932cb89352b659429453cb946c22e93aba14e5d91f12715e98836d4f23e27cc68bb196b1849caf27a4d4b286594a46c98a962e650cb28979594e4a995b25660498849d1758c2fa6ca8e24e7794911b47cc30931732de939532ba32cb28c330247cb713d4e5733126344b9472b6654be95d1b21f48d93513959449d4b126236b898117632c309492c22e4b506185654f10e32c61a4e23d170af3bc50c7d0995842651f062a2ec0a5a28c30422ca724e51c4ca8a18232c598bb23e91830d394dca893b)))))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001000144000000000000000000000000001, 0x1d500a082000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001000844000000000000000000000000001, 0x1d5108000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000002044000000000000000000000000001, 0x15dd008000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, true), (109, false), (103, false), (97, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, true), (116, false), (119, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, true), (124, false), (128, false), (132, false), (130, false), (123, false), (121, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1.result
