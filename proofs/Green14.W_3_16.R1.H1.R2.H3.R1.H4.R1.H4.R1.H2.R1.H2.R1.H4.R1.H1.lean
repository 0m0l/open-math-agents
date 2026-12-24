import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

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
    ClosedState 0 238 (0x200000000000000000000000000004004050000000000000000000000001, 0x12d1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000204004000000000000000000000000001, 0x10c9249040000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000008004004200000000000000000000000001, 0x12c9249040000000000000000000000000) :=
  ⟨(br 135
(br 128
(k 8 22 0x5b93329e1af1ae2bcb59334b4ac98d1d64c52307d1c618e308eb4445140a92dd450da4bc88885145284448fa6144c45329220eb6a0a13e26259859a2241cb58c125e44c578e355c48d150eb0ae9d68296325a304568a315e38c7b882a7621c5252325e42d2b02cd2d27a4444d871a569194728a4dc4aca98a342c38c6ba0a1c63b8bf10b31c15a7193e41ca7025e63936718c123218e3895f0c742c38ca191927c518b709f41c41d2d15e6189b85194e14e6392f0c72b429c9f0c2678639230b30e68d85f0e233c2b50b29e16e5388d97e2164d826d1b35c2b491a2a15c33c8da220a91cd370d730429c6b94f17e478c3525154c4c193d176574468a1a3613c5388da1653446d3705d1829589787315c454305315ec2866091b14e4bd3315d2d2938598a18ba48cbd8a48ee29c4fa2225e2c688ada1453051938d17)
(br 136
(k 9 32 0x5089b0e354c304a715a2fc3ccb71ae3ac2728d90b19e4c4719193425b40be1325390b1c635c1ccbf0a32451b16558c508ad0a72a61c81cd1b23e465372f62a6a7a6a05aa48b0a6a8d8bcabe6f4d58bcb0e2f2b191f2d633cc289b2f648cb89192dad2826c4c56b216584af98546cb89193425e42f28d8725255d2d21c62a84c8b74540e329cc317e35c6788517626c791652f201c85abc8a792b6d49f99d3429c9312924f4be9a5246454c10a113f4dc455632620e6c38552462928d89e96e8b92a14258c5389329e38cb39721c62b49f8569ce22a5b871ac61632165699e2f2428a31824f827c284a49822e21d4953024644553f09f93650c5b96d2469ea2e5848d93923c1e64bc7716e4ac2986317e23c8394327235c918931465848d8e71865788a8799723ec3e95b23e22e8d88f92e27a5b88d97e236b087da1629c2c48a98613e23c5d8bf14e454619630872bc7311b09e946454a735c2c43ac8f30435c8d89711e2fc618934cc23c3cc91891a2e63424d2f30418cc31692c423c8d0630c41ac9f0f35741e44f9361368d89aa3226a858318b4939304468854ace313f2162b45b8af33cb309309f1664e42b8931e4438b2a7e4f43085d11a27e5d85da0e09b1e45691e0f227c214310a648842cad45415d2ec9c9bd35638c619363888b93f2fc1762b49c88f4fca109f91e1dc3a94e1864fc928fb2dc2dc428c32bc524234e315e594ae939062254488579f6518308e327a4acb0849b5e1c62e89992253c53d1714e2ca858d746cc7)
(br 140
(k 8 29 0x98833d3112442c49485244134a905693253d3510e214e29155e42e97d0851d4b69951842a5a107baba4b48907315238c9a84f94658871915304684b90b15245754d11e30a2a4564c11224c44c5890c218b3dc2a83dc4c9472164c44a85a2252d5c4b68daafa1244b4b918e8b82450b1614d44792f2da53423d311825253b1170b12a61b4c10ba4eca48cf14358545028c751125c50b04ca163183095a1469888711733c3bcc313e684b691560449438ca49374bc4bd330c130c38d472e21825486130244c38d0b1172bc9d91b17209a5356163444d3909f16e24a518b114d2a44942d22e1222bc9915a12a608898f723e3ac8f0a72625743094d3025c4928711362c44c88f13e266518cf0a931ce31311321334c51b18e184490a3ae2524ae9450e35e4308b122a6184fc912e4e7)
(br 152
(br 139
(k 8 26 0x1c52de4bcaf95716f564b493f0293042bd4d4f42e89e8952d2304750754b41159d0c68af2923a9a125ad8842d8d2b415ea693520a214a28fa1691152516907c7b94d19e674ad85515eb894905d91e4cc9b9696345bd3d37a2924f52d0c16942dda135a31630c599493cc2deb88b334a204634f3564514c48f72de2bca4b02312568ac8ad24a9a82e84526a4f44d42913d4b4c68ad46c08a609050ea4f49791b1e64cc4cd4d145174c087126a2b44f8bb19e7196216e11eab8ab9e62ccd883895260cbe92b2362844283a9222e2538c69492b42de58a6a4f55d1571c629e798c4925514285ad30228aa184a8c15f45ec5157d4bc0c111a409c61c49286d12aac8284549e65bda10f318624c4b8911422546b9710aa4b4eb0928c1514b70678f72dcc705b8e630d371252b515)
(k 9 28 0xa29e628c7197b2ee27c6792316642cb28a198e41459460a561262dc304971ce51c7b8e31422364d83cd3f23c6789b95e19ea48ae8c112626c718cf0e25885b8bc9de2c4a48af19eb58a68e7162182598af19e9988d8e34ac5849f10b1ce6385b8932147d05e4393bc7387788588a2789b1462ec67854a5e11a918ae922147245490b1236ab84fd6941415e2348d8a31ae42c9c952b28bc8bb13f15cd889118246c5995f312694a48af4d4584a289aaca25a4f8a608a20a534ef6845e45e4e307d25a4898e9286b8082c1a4a24a2b86d1ee4eca48af2c20b1415332fa0728d84ccaeb063a9de1de4eca3867a4aab9656344ac778f315e9e838d3f2924ec95a2a1ae46c6792527252446cb30e70fe1f49f88d19e719330b727c5d87191e11e26a51a4621646c5ba561662e25b8ba0b123c9a847a0a7789a8b115226c38c930e32cc3b8b713e4dc829825385958305b957204b31360bf23627b5e5242bcbb13f45495851ce7216494b291525e2b4c703f88d2cc5d9c60af2366086d2ca454518972ba31c9a89a18e144779050c71349f04d9de2843991b13f25c8a9352562b45192d15e588778f34dc4148d8e318e28c5694e618771364f458a5e58ca192717635c538b71461464950b18215cb785ba6e2bc8d86b95229247867a8e2de9d879a2a19e958c305531cfb))
(br 133
(k 0 0 0x0)
(br 164
(k 9 28 0x26454ae22252d04c8c722e2a467ae22e4448798629289e86118e27cbe8a72ca3c93b1651129a86852d574738514814144d425a739351664dc41ca18f348c7588aaae52c48d2b12b2ae8d8f70fa3ec46c9aa2e408a2a0a6344f44114ec0896ad24e41d41e62cd2d2723ec8bb421612ba41461494a289791a39c4f84f8c71712a56509ea5a1663ab0228a29c8909915f05d4b52524e50c3c8a320e8a89e89eac2454b92fa19e2c6b09251125c43ca6a26a28a92825e089855c53932a594d09532661e6a692722a4ecbe8b95e491056abe15a778599e60ef0ef1f648cadaae928f715f4b44f12513ea185694e145174a68f72442cc535b126e514bea4e12d57c4694327e4ccb292b27649c9b8b945415a3c83a85d92f4b4d885511a56d171ee5c4778af20ac482b4b360445c29c8d4f424a8b8919de4f457a3620a838718b34d416646d251864cc5392728c3cc46ca32560d48a8931d64ec7b93520a39c4f8af14e1e68382d28a549621331332052d26a102b88c2b626f4d289310e2244a9a52e21b44b9350fe1694d0ee1d6408bf0e728ce317659448cf7028ce32f629c5d8854b43bc7529a5953d1250b33cc7d8e71270bf17630d232662b29285d9e64ac739c622e146918f313e2b871aca8a854c5653313e5c46b8e745450d3b28a4bca684f01d51529a40a7a29d8d03a9c64cc9e9355a42e2d689f0222cc9d96d2ca6f4c6816915685391a131a2cc7989793d4b5611175f45149c9154dcc1)
(k 8 26 0xf32da3bc3a89b25a4ac9d88d1ae224618b71ce136254bb23e2467b8cf1722b44fd2f0cf1324fd0514d0a7494919351614140fa548bc8724c84c87d1c448d3d06d08f29c4a9123025c828c79a6a998639f64886390511f3bcaf015f045d15c53f03ec735c52b26e1ce638b945427aa992328a38c9d89522a3dc224ef0aa604958c089924633d350ef0da112828950e21682451b3cc4d4799154b44f47987115a31d3f1151ce248c297213d20a8d88d25e5ecb69271862bcd098d2ba154968ef166b09422ca2a63bd3516526a8d838d2330c3dd2b0a90a30ef4d4e339c1ce7791e1ee9d89e92b4bc39cc69a11664f48da8a16538c95a2a24a4f85389a9764cd050ef13e4fc6192f4dcc1)))))))
(br 123
(br 131
(k 8 28 0x4b49788d13e54caab425d4449792ca634569511f64ec9915649c3694f0fa2546058916e2a49f8a998e20aac94d0db54499882a562344ad2f4e44e4da93f1651c49e88915e2b45b9590ad284ae88daa20e25d897a569a84d4db47c3ed1522642c4d43bc991522663c854b4a084188513620e49584ac778db08f53c810992a42ad4909916e2ac57604b686d88212f3ac63933184284a711a3028a86db1a1b629d510852ed290a6a52224568a112e2448a89f12929c9996220a4acac93d0ee1f4408fb1de6082668da522463f8bb0db634ba95d2a24bc4686da7a25a938cf13344c2a50513b45501)
(br 96
(k 9 30 0x98ac246ca72562dcca97126e2ac7d885a7a12a13142c7d9669796511b1f65489f86d1de464454954e43ec2ac7587d23254a9231a232aea02232454a28811192a4b290e2162367da8e232a687792b4ec202ac880a624e51f1150bb42c5593e1625449b8af2924f44f93923e45495a822322aca38572aa204479452864f4938e32924ec8f8aba024bcb294d2724ac4c51b4cc1f42a52344c24c3b8811392a44f932039112859c11562c298857102724b2849cb15042ac8ca5e2829e89b93b29646d5115238c8f84ca725253511b0478d72cc548bf2365385726e2dc75826a5fa662dc958a911e558599f60ea404588891de5d8549320fb2cc8141442c7d88f12e3ac3e93305395253447a622bc5f9352265044084793e14929c3e9352ece70a09452c642ca593f50cb893d25e4ac8f9332ba5342ac204e32fe1c63a8ab8ef6349994303faaa1b43e8eb2824ccabaa624e5f5b51434145c458858a92a28a0a7a05211e3e8fb1765c4d89451571d54d14d1571d48581fa66162938daafa50ca293d5753130a1c630a47848956112b38898bb246c693108950c224d894909f25e558912625044d1452cc2cc27e71a5e42ca99430e3254625852823aa322a64bcd093f05d5d48297f1495f49399512b534409552e24f48aad616250472531112525351271712ae2bc9986d09a1d46c555155524d69b527a2a44f55d13d7242dc57a9a9898512768455d951454d45148720a8d81343ea622bc4f95905d966a185983e952254b70c4a621c4ca87724e2ec5488a16ec289f9330da2545494b4644bc38ca723657c57895a86a48498ab15327cbf40517)
(br 91
(br 171
(k 8 32 0x15a2ac5049f08b29d290961248d9630be3ed0b10e23c3f8af18e25454831c8b46420d310ab4549791f0a09568b84c52308b3ed0504ac9f29e14e7784915233c3f8c723645cb1a164149892f2464542f88f17e3983ed054e42325589583bc8b28258430a52124639170be3ed0b10b2c29188c9234fc4a53922a8982989f23617c438831de4a43984a94e224578578c2584252479625d8504b58bf29e2c49d93f216948e725e226919351054ac439311f62ec2fcab1414540b623c7308e57c4a8872b62ac7d8a091927a2c47da268b9d611e44c2551714e14c5f88318e54497a021f60951560baa9a628b9132c25443485689542c48d3903aa2e3ac39929116a083e93e262234a70399022a41d48d0d2588898b90b1216548c22524b41169fa464c45393d04d50c45d2f2823aca88cf404b3)
(k 9 31 0x4bc53a1649c24d1525647c4786b13125267c9693515a0dc2d91f1310fe505232cc2cc8312b22c23ca89051727d88b8a08fea689398d14125a91ac224e6351911512b22a3fa020731b47797626a635131612a28d84c58d2829c84088d2ca4140c8450fa624539592c2574614aea820612cd01101254188ab15d4c44f850c8d98529a4157125a11a8097931256429c9523225e20449080ae258880aba312575312c2d885590125227cb08892ec08146d712d64148993f252264a687d2f220aae85da82202c29592325858112920a49c8f9151562cc4a961232534a0aa212a4f4a89852b2584829f628210533d311de4a4b0a720c222ea6985181264c48588e2414979590b146453853aa2232b093911b3ec585414d54509892923616c16d0115a5995f15e51c44d350b33ec2cc8313e4ec504549564144c5390505352322049493b44c8a9ce226b084f836ea592b50cb342c2568b9432763bc2cd0b4bc1ce4f89c92a5d98e4a4a6a2e6a4c497f0a94bc3089917e44c44d7911b584ba8e718948c4f55d0815ac1c425e98a2e46d1904f42c46ca788da4622eb98b32265adaf05997f2324bd3118b4a4bc8959132be4ec45c8f04f60d4f1355ac859621166bd590a79272562787f28a52cfb0c193118e56444d2908c298bb0d62cc44c8591b53cd78fb50c4c44a89914f44cb589f2522cd3908f2725ac4f87f25e2fc3091328648c94919454246262549f64a48c85892928a3e9852d6264308722162ac8a88aa3614f4a5132a62544d4e7256a8845c45d7115f5754d08a1b42644fa161329a88917e04127c639552ba4ad4315f25ea884ca2a11327c249612564fc9d8852ba4bc938b911e9c8a69f62a255a8229e2cc505292461ac5f915404eb))
(br 86
(k 9 27 0x5893528a292968a2a52124548712f260454d392c21663ac33c932ae57c5598924e1c5132a20612a501098a46b282c52d2264e46903ac4291625438a9a2642725448ba0a405530b3184404690b1252185130a94cd1909920a4d4072b5a465744504c517266302808a913354445ce3272a68588c22643bca8a261a44a44547c08f48c8fa7255c549512ee084589173ec31c7d8e323e2fc409ce0995c49891945445438d0529c8584a4930a8ae20e624d0b1191c49395d2920991cca90734d4db1332a245c779612f247c3892738c20449d292a209f4051915142c5152b2462528a9612ba21cb305894e524545012ac28499a722160a66d8a99d62f2718c3a462cd311391c945c9597923e6844c5452a27da5e07217e1184b2724c4a488c90b36c23d0110e2167384386d93e758cf10b10e63882845a169584f8479b631c438812a62da859660232fd23133252514a493926239c8f86d90b4148995327621c91aae063a168c8392da594a69892924e49792723e48d5d11f38c4d4534a2ae2342948589355b40811e5290a91b68c93126aa4880931116c4a2e2521021814a4499b6859171175241cc711d64e4991291328a88b8859b6226639f6a182fc7192621c248459664ac21d5709310e758439ae10e6385386397e4cc4a89904910a8b88592e08e4795615f24e46431c69414a6827a7648c97897a2a4d449d170d72c417c4598342c29cef0808834648a8ef28622cb28b123c54c8736c21c639f60613025f9130d24e44391914e22e3889312e4bca886d95e18e7d88589da72508b139d1b)
(br 137
(k 5 14 0x53c4c9431532cca08952be48c48d351293bc2accf1f64fc85917)
(br 141
(k 8 33 0x28436caf10657c5f8599de15e5588092a2026b919055a2e488e7055a2e85849c3e9663bc1e48b0b342c739831424b85488d14e2ac4b9190b936c718539ce47c244870bf1c42a4d709122a9c8b095e12a15649caf284990a72c22cca19312a2132579f62ae48c82901252464b314225c5f9c65143588326654c2cc8b8973ac2cc9991916207d2a5730c624e7d8a72ac2ac8b045cb320a4e5272a640425c8d0e226450b1a10ea188b87622422caf075a026b8a19172ec4a482859a2e49848aa2115464454a92620a955c44a021d6588595054cc2b8989430d28b8a18a7132468829190ab40446aa26d82448c94e4dca288d1d6284a88b910249ca181cd172fce7055d012666d94710209149d1711750c1ccbf08b1326b84b92728436c8b9652ec405511ce4a82c53117661cb98af3bc8f05785088ba625748f23e4b5432725842a50108d57c97880a32122464a709110240450a0a42c464ab1de4d4c7)
(k 9 36 0xa18a715224cad8e317e35c4596b0fa285231794fc48d2d27623427cef26604e458a324c50514936c9e92d0db4544554111a4ec1b638d192648f4bc23291a5604b38c4997b19e2bc3f8990e215e4c45bcb11522e477877a5a6d95b0b32822c4508b92f656c388c73acaf84c4829522ccab25620a05a6d8b91625b42655d05d4b4958b30924c51945c5d822a54a465249989109ea2e4e4af9612565152f2827d875836ca745477aa21312828b9010f2554e32f625c738af19e27c6b8ef1231c6a58a5a8656c9d88c89920a9984148f14c54d3927e1667d8ae8e259413ea09b697951119166b0a4e10245cc083ad1712f1628c86b3025444188b2662a2808bb12f48c8f0992827d99513118e82a3e23245d350db156858b886d8b111a52454933126282204b88a71424c82e96622a9ca5e4049aa5209c899266829712824ac296264cf26a2545489f18e1c45784f48f8e9a324795b2ac38d9f2024ad17049d3126a8b9f65452f176a682821569892917211e8295d45c96846a3e57c9c9510951722cc80a3211e24cef13e9790b1762fc85)))))))
(br 117
(br 141
(br 138
(k 7 23 0x11921626ca78b324e59c7193729e4797d22241c8592945c11e444c4a2e244978fb20e2f8738c714c45d2b0fb1c41bd2cd173cc42c7d9ae16612a618d38b88e653cc28891028b8408c25b8a386257d45cca97915a1848c92920214ca912f1ae4a47990712e4aca490b22e50d330c715a5f87d8db28c38c45c8915118ea7a4a2722445c4812fa2869485ba22284990fb2564451f)
(k 9 25 0x2a435cdb20e5886249331c31cb7063a5e9a8a49392325449a8e71061f654a7e11e2a48b0b147c47c9511f1621628296618e2525b9de1ae3bc998b311753c3bc8318641c4d51f14f4447393f09b48d0b08f23e3bce30e327e3bcae95313623c3591f2924e43997e0b3174ae9530e65cc2dd4f0734dc518ab13f10b35c8b0f31865f85f8d748c22c8940445c35d0b23222c6d8a308b31c45c930c722442ce710e18ea384d88f25e71885ac24b436c59aa21e62ac438e7226524518719525f86b93f18e3ec2e42ea228f8718889269c84c93111e304ef12d26a264b0a0e4882145698e25e5590710135c2e4ef0912246086b90128c1125698620e186808a922e24c778fb23c22e47cc30a926c2a4ab0a94bc9f8ef2c444c8389912f42c9c93f20231c928c31313ecb70ae98e3ec918c338c2647190e1061ac558e310b31c3994908b4049c8c32fc186809132463045489b1ae2dc8b8ef05f16e858fb0932ac1acbf0c31f62fc519c615630c2dcef14658872162162949110b712e30c6da16216928ab0ef31c23c9309344c2c4a49f61de12e5888915a18e8f8c3156998358c72fc45c5f8a338c1a4438c11262ac588a324e2dc42c9508718e36c7d0b730ca8a0227b069b92711a36c5188323e2928393925224c30ce70c32c427e809392a24d44b839a224585ba9e1162ccd708b44c30c9902ea228b92507396221cfb0d711f31c799170e626ca7a6627e53c4c8a338c45c6d9de95857c8c8b72e4509de54c31d3f246252548db1461de418afa2e85844a0e5244a48f10544c438fb13f1ae1166391f15323c918db11f30c36d0708598e9985ba5e1e62dd4f40442ce709196e9889f85ba2e12e558559b628c8f8ef03992e252202ae88126a5b91f2cc2dc779ae226654c487134a594aa93d119574a293511a45c7d905262549621e631c6197e1f6142618a922e2248589b29e48c778a338d57))
(br 96
(k 8 29 0xa31521d4a089331a858899255449792310b2865892b1352a644c4494325656492a8a2564948ba0a10b13493ac222e6183bd0b28244d3710b1614c4b794526e49461a7a3ec810a32eca489ba0e4049c9192221052c42324c5ab13f5fd0b0b730c494828d75a44dc58a2e28c58498a7a1dc4386ba024e430e4dc9c95f106244ef2025d85b9ce524414fb10141c88845d0b1ce12642cd720a222618fb20e40440441d0b146414899390d65483f8bb13e7780f8b713e16c438bb11630c3b9012cd531250a65f8e604fa82264619023ec83939232404888a112228c5d92b47c45c24e5992312214c3e96d29e50c808fb26e9985da0e13e5f88090e30c45c889052dc24a9faca08b4fc4aaa22328f88993924e4c49788323e504919de20ab088b9ce47883822d012fc8f8979071525888096e4e44d48b9260b745cbb2ac42c5488596644c44cab11e52421d010ee30c8b8931f64ace3)
(br 159
(k 9 27 0x1222e447c1ad0b11221c8b8d7264414b312a24c2e44a4bb10e24c719424c426c5d8950bb216598c323e122264978b327c6b89489941c3f85d94217eb2a220751322cc9aa222729e86109a132949651244448587520e4bc489852ca204618b310b38c5d2a20ae98e5649688b1024d4988bf4f4718ef11230c6b8e22921c441d6112654888962b681f24e50c9c88b1862c4448a1a46266828470c74bca893709b35c27c4a97e2267189903e899414a9023a324b49492724a20c9b91f246778619f61764a499899a2e1f66b8c723e11a6189c8fe26426cbf1528391e222153444919762cc5484790726252ca8a5e22c5fa0216212935c9e94720248c8293312a2a4db22642c8f82ec9b23e20c5c88139c9285497e10223cb309b26435c599261ae458589867984f846488a164ac9294d1f64149798e45c798889ce2224386391e1368384d91718e41cd70ef2263ec6190b22e39c8388893e5882c51722642d470c708b27cb904a8fe11e8897e20a222a093325e2cc9d8f324624c249070692fd0113924a08e9191738cad15d11115c8994710215a0fa5d50b172a089190b2264dc779620e6548888baa022545488126a4c439c5f9016dc2c485a8e216b58208a94649c91622220244c918faaf8a696110a4ac9c885aba9e82b84458b0bf27d4f232504af89b4a444c828ad0c22a46d09f2263bc9b85889510b3bc9b2ec2328584d976166949230ee23c2c4d71414dd1712922e22e88a0e1372b44f87796218e5d986152216948a288591720e9690225241c89aca28238854a0a216a393909f4449593220a0c248cbb494b7)
(br 150
(k 8 24 0x97a825689924a4f8408b12dc27d2b2c20812dcef1411dc9c8c705b9024cc8f9121332053d1171e62dcbb08b93e48c779c61c62c8799332543bcbf1330e754c9192b2762cc7984ca522be4c4b49291720e62289915a0e6c285912a2623c8912da8b84a8db25293a2a1ae47c2dd2b18e4cd0111f57438ca197b2da5149b95f25211e4dcf30b32fca8961272464a69351de4bd490a89b6102455291de4944a5491491292c5170bb27a4a56141c50450c4c8a10f22ac126a08891624f95a5644a8929464a40ac9d87517e4a4428564ef232282c096122a4c84f94613ea88bb1262545588992915cb705b98e614998bf40424c948b91c62ac38cb316131c589352a22545085ba022fc4f92512213e518794bc624ac95d35a2dcb8a620ee1ae5989526a2dcf311726a264ca967122254ae98941d0b)
(br 168
(k 9 22 0x1561c642c9518688941162224829610c2518588a12929493717211f444898bf06d42ca490122c5049491520427c398bf17615a4a8b9107524e70e32522e8889e628217488893a4a4649c8e317625e80880a560c34ac9c98529e35d151f6080a4e5b92b30a4cd1308a9e61ae88a3e17e162799051f6a49661e635c9587193e15aa48b11ce2e4838bb1e41020ea49c22956514809191864a9371c63cc5890517238893893aa62025b8c323e4144b94f1f64783b8b924a44c459162c49595f25e4549493e15a998870459624781d4d722a598459152ac28c8f9761164b89488f30c4545583108622c9b8893cc30d0110b41424ea48224ae91e4a53929e2ac589012968381c51f24e25c4088922642c5d855a0e1746188b1f4db1251252b444c4f93727636c8f20e254ae847a922166193102c52f24a2ec8f1726144a8aea168c8829072263e8948f220e95828a5ba264646b8c32921c44193d17e36c5691611e49456a4e1132b4e30ad47cef)
(br 186
(k 8 23 0x29a2a102404a689223244961454248ab0fe5e488881041112468b95041245c89a2e2204a48e3146284429050fe1412244d4944543903f9c67d88a8c31f60c89308d10720a408a31f65884ccab8a310a584c684d1c64053111152482889059494a08b15a42c42c87f10e24c1685d186454a488d0321423680912a148b49010e23e86d933166534829310fa584a38ef15638d391150829624048f18e38c619611072fc11e8a8fb2cc3cd1321645c8f1665849c8c727a57c618950fe2fc85a2204a91e26c4090522642c7d966248589011c444827c952141628893d22a2fc4f8f32e442c4c51522e654899391f6568a489ba2a2441c91320e3cc9e8b91121c488a4a3c88a93222e3bc9d92b2261ae45d051272242ae85a32246b08a2a9a216498a19c62029e82250b49429258a224e48b)
(k 9 32 0x9895a4e48b94d0ad12542c829c624c504b110b40445c8f8e73cc464928514891264dc58a52404b710123239c5b92b24a45d5d0b13ec48c958e3444504a39431626244491327a5141854920a0c28c931252404444a09012325b8738ae91f4445b9451124f450863a024943111116e38d390d723e2e48990112e23ca483fa2e79888895a3e42c449011e41c6ae93d1f642c408891424c48092b695270e31ae39ca309f1562cc5751711142c2acf31462c4499220b250c4a53920216e859851463cc2269aa3e0ea8889514557444485a0a244445572923ed692ae5050b06248c5c4a9145584c088f15a2e2ac95d1454c4504f32da244a68858ea31a575110aba16448859262227182450b414534ab92323e444aea32162a4898892a52464a689329277854d0b08f44c3a87f2ba4f4498a29c624a8f892a6252451d4d0b1445170d73ec49c6394940444c38d172ba39c9e8a2a023ec8891f4ac47c8889911e3025688ba9222280856a46216b488b92944c444fb10141c11a988bb34244c8b92b112445250c0a225649492f5b44a442d531226bc9b91f0bf38c244ef10b1226d894a6a172584a7ada1e6264929495144c52b11211680a4e1ad4c462488943524bc84c445494448888ad2544946d8a6292308acb0a53c2b4fb0b315a548299221c4444992028a8f2c3933)))))))
(br 147
(br 154
(k 9 28 0x54447d410f328c9989c9ce23e56c9e95117e2a44f96e2a29484e55153438d2f0fb46d130e34c43f8a891b2c42825685596e8b8a70b10fb5444f88924644c5451b266574284c4a728283ccb094544cd29172ba1fc538912363ec5e4a0a724c8559051c64bc4f8e722e5945887f1ae1029893714e608518e31ce12279858a2e14622c419452a239c6b8e224a5444bd456bc5ad2b1172b47d85694e17625c4f9551ce4fc2044f2dc2c2b4a6e31c2543e8c11622244689113e0e320cdb9251f65185997e1e6494ad0798da8b88b87d12227a6093f2a20fab08611462a292b16a08278a896155d29034a4a6d8639451463045884dd65544928892ae4b51b0f31829984f4968792ba2a4489e6304b28718f35e4928a12364ca16146a485bccd9461f64c93f15e2fc248a912d31c584510952b429c4b46115aa486396e36a388949022a25885d98283af2be95641c8f92b282494a98a78859072263cc92956505890e352436ab2b5253427da51494dc5bd2903b65444c0bb3cc85ade2a2838c12ac13eb7a521651c4588a72522bc27cb71823e89b9ce2f24a42d05da3e33ce35a436c28c5ecdb06c4909519e244798e713e2bc948569b62885ec2acc11f4b30bc84aa9e5ece320e4a4c38d713e4fc5797e17e2dc3898e13e2dccf8d2a5623e539411665c84f8f31668b852c176a7afa5ed0b09139c39cc10760bb38cf30ab1822ccbf0ab27c3cd870551821e5070c4ade7245f8591665c8c4a2e1e6036719175a41b6bca7eae8ab95d262524c39610b95e51b06b8e36d4b7925132764ca814e71aba2e44f91b5e467d6d1625042ed4925231c8b86231229ca795d36257c998991c65a4a0828d1f14e2848d8539c6144608b316e1ce3e8578db1c654c739e623ea083f89f265794e511)
(br 174
(k 9 33 0x9894116e8091b08f38c9f8a92a6514f317e39c4054f11233c979651312828f880af2236a884acf34b44c96113e558e327a654449792d262445d011322ec5196b13e156a989f94f27ab089687955c9b84592d31c53cc4a3611b1563cd315944fd511411a94c4a28a9ad62244c92d13e31d2b42c3cc28d1b36c0f35045f8cf276514c4a023129e8db13e5844c92d2caa486d90b41c2ca83855a169284c4bb1c64fcb091f2a25045489f19e4b54d14d0ea4c42a5654e425648ccf12e12a1c6558771661366095f0cf1fc38cbb45c33cb71172fc33c690ab35c2fd610e346c45d2f02fce345c91aa617ebc879aa223611e46cb347c38c29d2b4e4156678b914eb2833ce30f32ca2eca895648d0b0d727c33c22c67a561424a90b14627ce7029cab545070e31362c4798ad12e1428b8be8fa0fe988679661e6b08918a31e6558be94e35c1f44ca0e1762e45989b14e41d5308b0a353c97a361762b50b07f27cdb1071ce42c5a4f34fc39c1450b17e50c39d471562cc58c58ce738c42db504a876ba88593946c1e43a8da9222144d0bb0bb39c1c50b16638d330751562dc6b89f2665a51711709542c83a0263a221c623e0c12c4959b538c36cb32c235c8d81d4db4e44a8718e75e422ea0a020cf36d510b927c9f86d91b31d1146436c8d9372a22ac9788f17e4cc4f8b711b1b68384894e2647d92b1822244e53f0b32c448d4521618e808a912545c45d191028288c9072761766089ca46654be9471ce3cc5894525a45c9e91f1c64c4a08c729246cef)
(br 164
(k 9 32 0x312286988918e730422e5ec9197917659457b1228c089e61ce28a8ba3633e5ec518c72f216840a9e162538610952642bc6d91727e30412eb193f25a7196517e2542acd72461ae738bb13e1c6639375041766782458945c8d9725044a97b1527194f0ab2fc5895324636c6789f1252bc304e712328c9b8a098e4ac5d91b0bf57c5054705d514504d755c2b4634614a428a9292913ea88132ba96d1221c6b48b49b67445b57d1724bd171892fa8d8a7af219e4cd6511b28c22e8a87d1825d84cce32f26c4b48772fa2e58d0b35ec59491a7211536cc69955442ea8b87194336c8d8991ae11e3b8be92a1f431cbf0a330446cbb39c4c46b89590629e7194b11e22e5045796622e11e678911a42528b8da11e33c59aea29e0ec7704d96223c5d8b31f438c6b92a19e4a43b9ce7985d93e888548718cf2fa5e4bd9412cca29371452ec254ab2c21c69787d15e28c1dc6b8b19451ae5e4b31465949186129e22e1566b95e252548cf2a24dcf309518228ca7a320d7222654c48af45c2a459aae28d1b05d9c62ad2b038cc145c2992b23626c26cad26e5445f8cf1465388d88b95a4acb093322215c5d9651462acc713e8088b82d13250435c518a71b62cc2a4af17611e6386397214e4ca2a1752da595410af36c538c726eb487393151430445a7614e978c6a9a22ebe9512c229a9c9f63bc252494b0939182549152762ec3cccf18e5944a89f2221e69589296136c0fa6dace11e53894aaa222a18b08969b64c85484c9b614e92a5e13b29c928c11228d84b4778bb53c99a463ed07)
(br 84
(k 8 30 0xe325214e8589f96e2165f8990b16c44fc15aa9a16264d710b1c6638799233041fc4c9ce14e4cd2b17b252114488790da2b494a626b42bd6914e8a92d1622649288a91a27c919952da8b94d02cc7f3cd051293bc1351906d962252999172d242cc489944c2853912914e2c507008f4f440b12515170a336c3cd3f0635a4454ad24a156829394c44fc8289132a46cbe93b5e435c5b8990d2414204b1304b38b3ac27d82d2a6899102948948db14e4b4ba94524a3ed611842ac3129887d2da22c4c5453cc8f8bf22627c4dd0b24646cb2898a7e654bc96109f4a445cc707d256839190c4aa62bc29cc7256968514f341501)
(br 74
(k 9 30 0x2a25f47d923342262d498922e04fa02544408fb725411755e42280d2bd9072a227d7d2cab48990db22e504751172be52c45d572a66c4bc93318714c4f4a7236304445510db0f2304994545f56d0a1a822f2a8953654594595151694f58d179282a68ba91313e29c3e8d71e641c9f98d1124f47da7218e2d23628b849146a095127236c839154b418e888999c62645398d2022228b92d46422a25e8b9193425e53120e5844fc1e64bd7b5f430ea291615413162515304202e28995e45f49f143465412da2c6c6880855232ba91b01c460a2aa096d20e46cba8621011414557d28a41c8d9791b627c538ad2245148aa4619d22aa085524641c5091b2f25b4c6975234405951615345053914d0988ea5d44c84ca7ebc8daa5629c8b9a509ba825a51507548c2622d21f57b5f4bc8a70ea6948c9952468089ca362dab0a221390faa083914e2568085382d6548b93d2323128a9070a32652d75445cbb15a23c2b49916e214488e71f6a0821b4a24651827e8b87d5044fd653cc5d5b1163111262ba9b52f229c3e8aa2220bea8220859122145652466941887522c31c790a097914e54d752f6204d292b1221d4ca88b2caab8a09154bc454bca3226245c10e71a226090715346c19eba94725e48c7987122e41c489b11825944491b1023ecc4931534222a0ada2da4656114d1155948d96123238d8d0a098e3cc6790731a5847d879a629c850445a163cc9c885a5636c539171414544e50723296b5a22633c718a12a24c4ef)
(k 9 34 0xaf0569e6949651462ac4cd2f14e2dc5951b1416247d856a0e11a5bc809432d645c2bd4131a0b5110fa0c24c8405310c2ba8b69de06d90b4a47795a1c48b87d414504579a505a5d4bc8949762dc7798922422eb49752e4584aa9171126d467922282594c11290a25841b68896d0ea5a4b91121b6aa87131a2ccc4975161414608949de1de988829f69c844c73a8229c3e94723e45c8d9311de2ea8292934a272c6a322c616e31c6112e41c444a73122a6aa8510f34047253f0a727c29d171651147d81c4db264da8bc8baad24a4598a713e1441891b0f25c85e4b924428e949895b4185194542f2224569552fa5b4b287d42c31c67a2a2c454ce70cf2dc25aa09312c2a1885a7e53460817e8599e28673899a4610b5e499aa65357503f9150b728c6d96625c739e612542c79a0a0914c4a09de16631c4c8ef46c2dcfb16141c2ca928858db2ca1b65186d12e24a9f8ef07d31c4953d1534c5411411fcc68928c717d3cd0510b23e5e4a9892aa2998309322a27d8aba3641c5443092d0aa1e48d89708a48c58836d256244c84947f2462c53f182285151550ba9622454129a4144f4c11322e44c52d2da285170778c25448905192f13e39c6b8a1112595530925e4778899b64fc3f81fcad45444c8b92e1623e8a091731c6350515125e998b29511de58442a361de5049920e94b825148110b1f644c3e8b73422644888117255c6d0a0aca8891920e46c9c9b51122c4aa8aaa2a040aca988b2655ad27618220458995202464b6a0a4f49294d13d5f4a88baa5a5152b))))))
(br 141
(br 99
(k 9 28 0x6f45d0c6575a7142514b0885afa1c49892f2b44548d0832a437a2ea32252778055afa989192522350b32ad3880ac2524850b88ba4c48b9012c25b88f12d16117492a0e262276aa9072ba4f4479610a28baa4b121014a48b93b1cea6898891232525350d38a14a41752f26a585130ad0afa525348995d292b888586da52126978d740442cef0a122a7381a54941c5c89a96e1332921b4ae985604289170fa24c4a8971150c44d5251421c4810a32448914908f45cfb09f92f24a4a49a8d7091252858b769c7d9614141c6a6a2226e4aca68858a692b30d112762869492f17d25e5386196e25636d1310b2a43e8b988fb02998218ab3124ec3e90b32a584a694716eaf84fc40a52838256a191f444539f6262aa826d115242be948b74145d442d3149452c47d3b10b4dc9f94715f5241ceaf91e23ea188890b30c42cd71251c42244996e41c28cfb2028a86b8871020db444ad252252738c322603142c898e21f439cfb0859ce5b92520e224a4a6a202414a390b0b938cc48b7101534388ae9ce4d42ad131f6a2aca1012867194722657c8c8518e30a340424caf1012245d82f91a41c23c8c9110ba54c979291461d4a736c444a191735c2a45715f3ec2a41b4a70ae5949e87522a45c7d9072ac1768896e22677a9e09311644c9a97623e57c454ad9ce518bf0932bc4ec5091222a8c836c712ac5987d94326c22a6187d4bc51c9fa7a07d39c9aa520a1224ad0fb4145489a8c30c649453cfb07d4648a84da52232828928fb2a4e311926a26ca392f11f28e4bc9e87d11222c3a92923c7d94e08b4449292f0fa4d4828a393b20a5d929152584b709493d22a318ab0a22dc2349141c29c558a920e6b8489713bd39)
(br 81
(k 8 28 0xfb4cc4a9250c64b4458bf2866b8af23e54ca793b1353cc948738bf16e8a879a0a46413c8aa2622414f1525b95f2a27983b15e4b44b893286464898a74ac525010fb23e39cbb11f0539114d4e738c624af8fb20a4d45fa0e2a60ae1cce728623e719152ae18c9985d246224af92f29e41d0b0399f64048589717e1843190710e2bcc302c5190ae2a4798990be54d1513147c232588a9404404a19371225249c858a32a7818c5785f2863cc91a2aaf84b98613b35cc38c31324ac9c93724a15e7395f2349a83986b8ea2044781ea861ae388539521862350141c454548851022bc398b8949464405331325749aa5e08c91ed98b32be24c4188713250c57d5d0aa17c39cc314318c4b82a8af91a22c4186329c1626b88f94e4dd4f08f12e2344ec73151404619294bd11053a0e5bca18891261262b8b31c6214388810e64bc1d4e742cdb)
(br 153
(k 8 27 0xb31170b357c898991e62326084c8a935c4456529e1668586d95a22e4d8b925c2a45989b20c2621ae6d92e3cca68e72565249c9de1de49823d4f2ac4d44d5171ce44c858ef2fc26c558c341c44445ce31b62325446b91e2cc1a44b9de0db1ce278a91de30cad0db4148389f9f6538e095318d45c515791794b4a88952ea2528a93d101534ae871a0a5949a880a920ae45caf91313630c5f90b1c6889391f614e4546b8bf39d2f1111de2cd1f113232888f328e5344655f11550c5585911223e465011774bc1ac8c95225e45495a262be8b84985314e9a9b61ce418af9351825989b1654145f89a9de1233bca893517e39d070e71e67d84648f30caf09a87123242c4d96525c8f88b94e1ce5f88f8972cc0ba989293bc18273a0e3ecbb)
(br 171
(br 27
(k 8 29 0x970b72fc479025b90b2ba4b45693522e1c4488c10b22c48c93120e23cef1172844448388f29c558799ae0f345caf85310615ca891910e29c1f8949de2fc899660859664b8d726e4bca790714e4ad0108f1667d81cc214b315a29c45c6b25c5c8ab36c53c224ef47c3cc9b8859de29c42c779ce41c558c30a720e15c589351e621c738ab36c39c839f65d86b85c4a715a11c4c91736c39c9509738c25c25d0b16e2a82b4db17616e438e21ae4d873a3209710b1cc83a5238ca49313bc4d4255513ec4f05388f5c46092f1ae464162b89de20c5595e2522ec798a7a1641429ce325a44c8088f0c32fc4a485861a862dd1713f23e35c559b63021e4d696112a5749a94d14230448885aa21a4c48e71b645c989493bc8b)
(k 9 24 0x12b5f444d3f0ba0bf38cb329a35c42d351613ec6d8d39de17e45c45ce71f612a6b8468714d4838558a72926d8a888c94e85829d0b3bc9105386da1626c838bf2445c5295943044c8ad2521844688c89129241c8590118204c7d11927a1346d8ab31238883ac229a9882b5012523ed650f25484290522e3ec8f89911642c8115e12a0e2a184a91142c216888db6b429c8d0952dc2623e96124a3ec4c95213229d2908d15a2645c8750e26b4508db222164610a29174058505b94e25c1cc88a164b4c492f4d41111cce729e8c8988a10750d253c30a327789e9250b74a48c98d1de4b4af036c73574309251f653c3bd29152174b102e92e2625f8af30a2868090b2322165388096e584838ef2525d825e35d0b10b25c8a93103098658a521528288bb123047d91f204490508a494e4885d132234438571861644a4b7202099514db15e204890c30af36c6b8b722e1c630c539232cc42cef0b712c142618578fa2243092329e7983887795e4c8449f612e2528595607525c6b8af14e1546088f10b1c447cb70a71ae23c5b9121324d54910b1814d4ef22ca18e71e68b93725e65c838572be1526d859aa235c44871a6a1125b8899de2ac35c598c30ef22e58479937186624b742c58482895262444808d720e2aca71351c67d8e626a2fe1a4888b91161ac8f9c61de598af1568c85784596e36c2bd1711723c45cb317e17e71873a160e2838a49de0832345b8ef2165385b90b0af3bd192ec6d))
(k 9 33 0x4e43065787350c21c8b9665441264795115a3043991729c29c8b8b0ae21f44c84f25c45c5990221629d5d0d711722a46a923124f4579951324149c8e21ce35ca48fb1562fc42ca710b2cc8b111129454b70db21639c94895464252704bc949272aa93d232574839de42c7995325644c829350dc439792225849c95128e47c22ec68fa4bc8c85d91926e2844393929223c5c9de1b6838778db39c2ccd711911a548889321661ce44c7d26245422aa4a2e4f425d0b06b9176c473a220fa2228b90a1c64c8e61521f483885222264610e71ae7d85f84d9ae0c142cef10b2646d8ab0ab2c48b039d1923c5d9531361c6958bf11742c9a83985709a26cef1b141c4686d8289524c8459725393f015c9539c7985988591620c4d9392322168f8891622acd708b97e284711171cea485f8559ae408739b61764285393214e478132738db29c454d717e17e29d312a44dc276399612ea2e46d94e45c0ba2650b22c4993911e21ca49de22e39c6d90b41d9f24435e5f8599ae2ac478418a72dc6188f8d736c04a859e62164c4910e34ac8981283729229e9892b3bc08f45cdb2a21aca38c2a02126979371360d645cf30d722442cc309ba7e5b9190db14eaf8858b32fc1ac4984057f11a8b9c626a38d1f08927a112469de30a524b9077a52404718db17e8992e0db132b293530a574959511de4948b9492321c6239ce2163bc9891748c2dc8f9f623e1de8992911f29d3910b09791a54c2a50135c2a44594e1e6a78930a92ac35d7f0b7106af87991e22e8282650b2322e4e309727e4bcdb10b16e6188c9431ce35ca88812fc22e989392529a86b86ba5e38c5f8c313f1c6538852be598738b744c38c9a92f20a3cc558d73ec2dc598a714f24c29c911c636c2b4892ba4ac9c94917e778e60971e68b8fb23e39c2628b96e1c68c8959194d48987388ca6a85842c8511f29cdb09da32306948a72924e4ef2ed45)))))
(br 164
(k 9 37 0x31cb112e30cad8bf19e5ec488639c6465251174ac2985793254438cc129e14331cb795712e6b8b686b8919ce579890c72a6a18911822e41e4609c65eca8a221b650c27ce32b628656cc317259436d1116d39cbd871a565bd3f13f4ec182718ab1b609f444548ab3026384792e9b89fa7202e51158c15a579b6244444949322869f98125a1c6235751ce305172b25942357b24a1b68c8b29522229ca6613309b4a4444b919e8b8532724ac7397624a5186d8bd96d2a24ac5d89539c28c4fc93095094b689144439c05a7395260827e579b64ac5d95318226491a862cc2cc9f8c733c11e638992e44945893b27e53c919311821745483f90215e15e8893227ebf891b1218e5da2e7d89f8a1a4652c9d8bb2b628c4b95125662c2b55729e1dc4a95f15154c28ce31ce1b14a4719011822cc2c5532a428c305331862bc4b96f0ee54c5d97e2665589997216f2a64a4af1224c41545589195e998b6a5a2be2444093129e26cac9634941c6a1aea2aec4847976152204c116f11150d3f45cf3454a69352c24bc778c09891b630c9284098e28c808c12862521b609b4cd3717e4fc9487997622ea98959460fe308e8b622ac63830c9f2bd1125a24aac831c9b85a808999022224dc5f8ab12a31c969b110248813240a52245811533041ce6095205a54d8945445c534b148c33cef08aa564eca18f30fa3ecc489525e3bc99aa21862a277ac212b13230c538b79ae53cbc96711e888bf182624969251de2a4c092f246584a6a722c245ca88919623053541cbe82b4929312b227659d331764dcd893901e4452a44f9822be169174bb3026344a5332968b873b121431e64a4c09712da5a454a2e5949b92e1f6a8a2a27e8c89298e3bcbe93525ea2905)
(br 150
(br 128
(k 7 13 0x558f315223c2dd3718611933ce325e4cc2cc519ae1293ccaf0d719e83847d0b23241ca694f1474ac2252926635c8a98e0a342c4cc9191f4bcc293b1e62bc6b8619370b631d0708b0c74cc539072a42a450c838fa30ca08854a4db)
(br 131
(k 7 23 0x1869993e1845b8910e252c588389769a85daba6844a83891e2668b88595208121636d290952ecef1514ac26694a7e117186224958bb14e1144a95d10b4d4c498b0e2c098e0ab14619e6394f4a428d23054a52d093d0811d433caf09aa52a88509766149289112a534c495d58460830c4c8614a4998ef30a574605350e215a588a71132bc2bd512564948a8911822ed37)
(br 133
(k 9 27 0x4945044d4ab16738c2d28e24430c8154c778a30f26c4c097134e1cc548f31b64d54b0bb6d439d4308f94616e9a97218639c5f8920779e6a094317299858822976254b48a927a4ccaca8a05d845aae79953172455410924cc4f8bf28629d3f0a32de978b88a34dc22a928910ad11725e8a8b70952144593d061b02448448c30b4605450852e5411ad284c715713f2dcbb92334228c28d2f07531c48ca705d35c495b526eb08a08aba6a13512a3cc56a82204719de0a35052b0a336c6b93725e29c495332c2a88718e722e3bc59c9b8411ce2acb59531c645c5084f0be35c146ab99e2fcb189f22c28cdb0a34bc2f6998b898645c5b8a70fa638a18f30812dc99a7e12f28c9987d27a17e458a29326b46b4b90f347c9fa8209f28c538a925e35c67840a665885197694850d371560ef28a3997525e5b8a197616e1682298e2e2988948921de2dc2149f27e5d4b599528630c8f8bf1ae124978a330413e519c615a3044c8a90ab28c998c728a2452503989125e4957118e3045d12f2e519)
(k 9 25 0x14136c98826c579852d6554aba668b8b913338c9b879a5222e5b898a3e2be38c26d334ac2824d8ab9524a4b88914fc3cc5b8b31c61646d9760ea174488bb2d26144a871312b689b87350c244a18b71520951cd2f31c3cc7788f96e146738b898e0ea6d851932132678bca4a1341d53d0a10af2651515755c978ab2a65c49294b0c12ed1712f1541365d9e622e22c6304d8e345cb38e239c27c5989e90a2ec5598e1de2c45695e116518998db1de2ec598f350c1ce3bcab91626c5596109e184398bb12a2bc248a30e74546796e1791793cce71794bc5892317936c225174d541077a9636c4d47395e124a28204ad1ce638b88ef4e428c63a5e0b13ccbb0124c7204519352d22bc5d9611625b8978a31174d4578bb4cd290811825845b84d07d31c5893d22a254a944c2a67993315615e9796f28a0595c45194f26694857a8e2829a8d71574dc0b49a8b917e26a9492528e35c22d8511324a7388aa5e2444a8a74e43cc458d708126a6d9331ce1644bc952568f95d262a885446d8e71c624445d2525e11263873946898b09294cc44c8b8a3304988d712f47d19))))
(br 159
(br 99
(k 7 24 0x4da66889010715c49589309f36c598bcabe204ac96d25e11e898afa7622e44c8095222241d290fb27a5049c94f2fa5545081f2b2604809132da7187d9ce2228588fa322222a8d48b6b926148392504d9f69c85152950c102989522828c880911654ad13918633cb7)
(br 93
(k 7 14 0x1111b4a72cc9b9291b63f83ba0e0ee5b89ba5616e4f8838e71293cc30d3711726e7d8609c60fb1b48c972ab827cc10713cc304fb0daa2838917232514911171820e67388f9e638cb686d286464949074cc1fc8b8592624a48c88914e2dc4f93318624525)
(k 9 25 0x1e620c9b91321641c618e714e11e7d8b90a938c598a089ea224c4cf09513e44c5997e097943515172b24a43684f9713024c892a321662845891924a254c30ce88a1b55105f9c639c4f8d73045150112f29c45c6b8b71ce30c59a22252444aa8d724a26d071291c619e36d2512941c45d1115a22245cc108353c304a709f11136c5492f182464990359c69b83cca7a2e4445b94317e35c2a50711e24a5c871a6e2cc265131cd570a195f2da42c54a2e5e44bce725635c3cc95a3e1b68986ba0e28a92a664b9390e311145c3cc8b97e216538858c32dc2a5071ae2a67d88b89b2e41868586b1f62e4b30fb23c1728b84d952504a991f1ae11e5388b96630cdb0619ce256719074dc1c6549531664ac8f8fb26e2e45551720ea58af897a16282a8846a02464a186045d4a40ba7992f1b46a4ad09f0bf4bd65514c313e13e158a12564445c8739361ce418678e241c26cf3071154608099ae2dc5f8418e31862b4c326e2c49191f1ae1149f01a13e2a85f8e241c608358832548c8b70db08930cf358c2623044087958c588bca022dca91171361c6538b717e41c3ecd70479622a44f8c336c730f316e22e2dccf14e2e4478a997e2568f88f8f336c6b966ab85b84bcb326e1545b97e33c50cfb0f347c2cd2b0bf29c2544a4ad39c3cc504fb1066b84a4f341c1724d8e713233c538b336c186568451622cc6b91716e41c6093e2522628b8c12723ec48cd704336c3089c93224a8c8b120e1e680952bd888888a821ce3cc83a525144453d129754565191ad5b4be92517930420488b2a25e4f4aa8ad0b21e68594525212a8c8b924ad484dd4114126e8891961456494892b524bc838991623828c9012a5331fc36c47ca18b723256c41aae4ac839131312a63ec589012a40fe6d9720fe4f8798b90b94a4b3094abe5b48c97d1829988c879a824f4549315bc3ec4ccdb4dcaf)))
(br 109
(k 9 30 0xc312f20e5c4618a703f9461464b84a9e61623b8b31721465386b8e72b41cc8593e1721cd0758c29c4f9761e62642ec7161c4318e0b192e35cf30ab1ae518979ce1461743a95a0d728c5f185102405070a325e41c5698e2c62344a4ad61c4949c8811e6b88538f32ec136388591122e45686d18639c1c49714e255510c315a254c293327c5502d09f2045d8a712a514619191728f84a91e262152999291632c45c89f20208f25ca710141c2c45150161c39c3fa7206e2d84b8a713e4aca991f30c4446108f14c3cc988b12ec13654899a72554308e21861e641c9754425c991e426445cb925e4dc9914e1846d099494235890715541b56d27a1434e5591360744e4790ea0da8085c8468e70b455aa20b95049789192b25e9c91225e8c9311411172e4b107985a4443110105a5483cd312a6464a08a32a24457d15a089404591192621d4b69250a24444d8b12a2948a0951262494888751622b44e4a091124a4c4b691a5f423c4c8f30c726c5498d252188af89907f2a45931215939d195c4af)
(br 75
(k 8 29 0x16318257ca39192524947389f0e32fc4189310b52c29c8f16e19e5187194317223c948a32ec1c62ac3692917e42c4f8b745c38c60a2261873a5e1c622ea1a3e24a2fc498a325e2dca90254451022ac254c31411b44c4a90ab152948949128b84c4ab2524ec479251ceb886096e33cf30409e62ac88a0e31c15742c9986e2ac5b895a322622988ba2222e4bc678bf3cc086a093217e29c5b92f1ce31c8c9862aa83aea0893ccaf1371c6a8855cc12f642c8c94b0d482fd31202d3a2e4f4888b905d4a452d252f64ec8f9e614c55ca714622e9995115e31cb3071ac61c44893d2ea304809412a230c59a260989529591923e614809512222544185d13e2cc608a311e504d7)
(k 9 23 0x4e4ad3ecaf504508590554c48f90720230a1b42c93b21638c9893d44439d291022440c27987995e2442dc6388642c6b9661e630c5b90b1f6a8826671857869122204c7186a993e2663c89998218642c6392a26631ca90e31e642ca39371ce41cbb13212a0da252839563ec6184a96e44c7984f9ce2a247cb304a9464c4618ad2e224a9b8871ce7187386261c0c316e61c9544499923252514718af92316e47c559713045997630a2544c84c88a3c839d5326e4a414e599c6544c3a961e63ec558e72bc26642c599191cc3cd311f628c8f873a6e2ac808e32a44a4718f32e42bc4e4b887526224c7193d23e42d111714bc44883a522624a8a91226383cd5925e544839570622523c8a8a4a61c814ac919371714c4c13025a4928a089e9828885b83e2c6218b19222ae15c3109ea225647920e10112ac2931098ac688a660fea58bd9851825640c5312aaba83c8ad1320aaa82445ad30a514b699558c224b70796244457114152c6d07f0da2625697d31c07925ed68da2dc79a520baa62504d08910c241c5692527a1e5c12da61cc48b730a5c481054cd088d4c483a664a4569873125c4a90ab0114a94c4368b6a224049e9e62244f9371ce31c26e9889916e174a78893ec1dcbe8b318ea08b899e1665c8548c341c16eb494325648c2c9c9125624246a0ab25b5852bd17))))))))))),
(br 96
(br 97
(br 119
(br 106
(k 8 30 0x2843848590e204a585921e42c42d5b18e2843e94648c47d4705b254890558a32aa524752724782d8ce15611e8589a11e4ed3311626c4e4d70ab2cc9086b89090e1cc4d9230ae23c164a11561c2a393a0ab0559461cc8292b55c1b93347c9f0a109f146384829120ee6890718e4844b08ca166483985c94617c27c5711e59c4a8871a60dc9f8c75042265594b25e26c1d48794611e164aa8690e21d4670ab21e6384f89a0b926aa09025445988504795628d2108932410e28c4284b484a11491124e9da039214af)
(br 150
(k 9 24 0xa0aa64fc9988cac20e66490f1164ac9089c8c92be4849892b28225e8f89cab6272a388b48c54d3b13323e9a8c70c72ce23c8789f2ee2925384fd6107931cc91ae51c1d53542c3449c897939504839721922246893527213f564a8a324848aa6e08c93218ea0a1654c6491309aa688c88ca6a4e8a683a89d0f21949f8af29a5c4a099127a799762aca9a3e4849b92b21e4c48c9692b625e858898a619c5d895941176518a8a7223e25ea385195622c9593b2b6504858bb2e42924e91f242ba897a7a172644989194544ec1dd370a75dc5d8c98bb2ac2ad4715a35c2753f16626e455553cc42c8795b2662928c8ac9330f24649ca2a246a083aa2654442c879925345d935584e112b13f4e442d2f10f3cc5d8b30a32bc5088591e22c439071074ec54c4392f176bb84d88f2925dc438b91465642ec9d1674c45a8a158458423ce144c5a5211211334bc9f0f323e23e4bc4725644c6354b2fe4cc44c5703e4fc21caf0b908b23c55a0e2162ec5386b1921f4598af1423385c8c38bb5249d0f34c428d210c90794ac4e8959a255490885a1e63b162a64f49192b24241ca694b51c384908559e65841e4d110f524195392964bc584b912f32443c6712f41c959154dced)
(br 172
(br 118
(k 8 21 0xab0c995e26c2849f1951744ea6e272538a304dd2542c671215842ad2b09f13a8989c88989d47cb904d9e64bca11723245892b4dc2bc7d12116a8797714644c5397b1e44845388f51c5d4a89392aa274508b941c27c9c89b1721e45584f9128a82249c9465a4224bd27a1125585188f2bc5984797213a2c84b0a7324224b531c2825c8ad94d31c82882a7a5f49d9472c211e9b9491a22c227c4e9490a33452515e22aca8ca95b18e908479472b65545ad1f0ab3cc518b922641c339055a4284c921c4149f8a0a3e43c9a91328e27253847aa21c2979491a225e47ca494b0e69884553127553)
(br 121
(k 8 28 0x26e52d871374bc6495327643c9c90527e4d48727a4cc47c4587355c254464a6912454bb12f2561f49a890a1e8384f0708ab2ec5189f132484bb0da55a3e5fcbc92f2964eca382ad1f54c2c50729256c999120751321e51f0b21944d9551425c8aba7a09928c328519c21c25da2a0958ea47c5894610caa9352623444a89093634c810b913c2e53f0a3172398ee2ae2ec5190714243c4585d96233857d3327e51c878872764d49b9210da2d44d975116b081165449f464ad9632665fc9d8c91a252c9f99909510ea088cafa4bc5ed7728e4f4b093122a85852d151514141cd0b20e20a90885ac21571cd190814cc54cb091f28c2ad7309994623e36a1e23228c5090711226c8788aa16338bb29c26a9080fa324f429d312ae134384bb039a6a2650527e2c46893a1564acaf)
(k 9 35 0xa08449922544c88105d5849e8b91611635051509f2742eab094d634494a697d31663498ad226e5885851543c494d113f13947c99937216156b3885ac6272aa94928e24a8c844a9a2669a85ca1e0ea6889a9394c42052110f16b4acb10730ce5acc914741c46447899275230ab2824d468aa21372c4649762561949f03923c45976554ce8225374cc23d9303ba3ec496716626cbe84497a09f4dc9515e264398a98a9aa25384793a15347d7f023c9d9332ed5724643c959555ac48c505534f4156325575d42ec2cea9a669c84e91319c2ae2583913a48cb91191392ed4d1392824848711f2564dc8994123260cba94d2f26385dab627ab088c97f2824c455d9527a12c225691315ac5c96142d0515d2564bc4650b2fe43c8f95515d534ad8b692f544574a6a4608f266ab97113a8293d022d1f55ca6a6a242684a48c920a634c195b17643c9f97d2ba2f663490aa24cd99121047c97aa25593311e50489b1642c8c92321eb584bca72fa504878bb2fe34a2ccbc89d2d6664898872aa9a832a0a56c9e90b2e45a4ae93d2265d4879552b648d5309aa662a287947246505071195844f45d9471162d48f9514e429651c5795b1d45590b2ea10e51c9f13317ab0891afa2822aac5a0e0ea31c478b525626c5583a9729c8504892ec48d0f454e1)))
(br 62
(k 8 25 0x4797611e8f85f13a558a715e21c41c751023b4878d70a619c29c9193311e47ca317d2324949cafe25e5f4318bb0f256ca6855a6234cb98d72c656ca494b62d1920e0969c93327e4eccc90f2aa4d4f3079939454aa853a4644ca387990e22aa484da0e2a287826d39176928799ae11f06b4ccf313a23c2892322634c9da32a9844cab12b47c9d97d20e264438671ae43c8cad20734642ad250ed10e9a90f324324989192d212ca694112523d0b044aba44c90885ad2216a090f0e14548394d15d2d25e9391151354e4aa8b315e2ac25879256079495750b214e649da638464589353cc5d54d13547c2650f20e29a918a4a5e13292915091a2a9c8508bb32454c479da1464bc92a161da28c28d0b0a31929285591e2829c89d94126aa39075a537)
(k 9 31 0x4ca2a282455490770c75742ad6b17248c4ea3222a9e88a9a20c71dc9b99513a5845053d4842c4484859151e6254bb0b12ac408ae94e24692971055a72204bd10b2642f6559922166389289295629c4853922a324ed0a49c24e821d152ce274899722f24844c853a322a69c8951622265d8b913a8282c447a3e26c5385c93714295853a662629d829c8129a22ca30a8a6a2ae4fc919c24e82589b8ba5d85599244c1572ac2c90f1668f8b1214898b115e4f48c90f2be2b43c86327e26cbb09648cbc8531464cc48cb911f1cc6b8a893a0ab55c8f13913f26e5dac28284e91531c22c47c87256276638538a63244f50713760c51847a664c41051a48f2ec54caf1414544dc538af2c4899da1db360b9454495050a0a2a858999e6282708bb08144ca39510b94d42e4a493a10e51c274c71928c86386391e9884e94722a9183c8ed024a2a4cc9893b1162f4928ed1d45449d09ea2aa483a93b18e9c856ad21426489790b4d44c49293517231cb49392765d4899ab0794cd1908f13f41451976b082f5152e259cb492524620a2e539105544648a38814c44d44093a1c25189f232538b1085a5e22a9994727643c9a925192266b484d8649ae2ec9aa3221e4548c8c92d298a6e24627a43cab86d2a22f43592b42c5d8a71621322e83c9da4d44dd6908f44c4f49a9512741728a9023422749e92f1024d549058aba5a4a88ed25e5c44088ca929288c88ca4a648929131494548c935142274c71511494545e9a213742c5852312343c27519176455316c42844393917215c3b848c871334d49d08f2ec42cc90731022e84ea8e13a4551314b0d12744291319212c509311251424c5690af4f4ed0b905d2ec2e5471924549a81d90e1464088598e264791370bb28c4e89b9422e44cc4725626e6b91322429a28cab92520e325372d22ccb11152321dca38b92621cc43c8f08928c6488116227ca766c67)))))
(br 135
(br 144
(k 9 31 0x415591aa2ae0fa3b4c71aa4042255909647c15c8b19626e1e4bb0355692c22b9892f2368b14d42248f06a8ed4d41c92b22a0e28291d11231c59044c6b8b320ebc95916132c2ca6a454810ed13532a44c288812be51d592c25f42ccd522a3ec9e8b127447c24647d3554cbe9612d235c1c50515e2faaf88298e2d28e88f5b423e2a8d520a5c88f9011da9c9490f3098b6e4dc498b32046b95f076a5e51cc70c726e8b88b93723c65ca38bb48c1a957c51a922a6ac93a2724dcbca0a20a5c9362021ac499151025242051f16228e8ba3227a27c41c539e64bc8e9151f622a63845a3e2a26b88fa0a1375249a88b16921c14d3d2762d623d4706b3cc47cd53b4d309f0f310729c9d23eac89b226474aa92325652ca493b14e51cb91371443ec9593b1492745190223e6b8829622bc4148f0ac9626585c9376c45ac65a5a2b22c52f22e28e498a3a7223e6389c9132a62f29d8b9a8e47cca93126e2b28ba2a0fb564a89693222aea492d2d64d48f84f91f3ccbc89ba267684d4bb2964eca387d354e1)
(br 138
(k 8 26 0xc73445791314625c2487919252441ca491f2aa4cc4095127a8e8b111e4dc3450b2fa18e58497a6225e44c9b9072ae9d86890b19454cb0a2e1a65c829d2b2a69185c9e61724e89b8c72c254c499130f32e5190b122e4bd0115112a1512e56d3221722049f9172765e4ab8cb2a2ac94713912ace88fb2a2aab288eafa2aa52ca8ac211e8c8348c723e988b11550a34c4a88b9274232cc9312729b8a982da7223c4bd372325e897a5a1024dc5e89c98e324132b085954c544891532c42249d5c4e1)
(br 150
(k 9 29 0x9292f32aa896d2e25a4d098d15e5e4272afa3e4f4918951e645c5450b1394ac5453362c5c54d13315162d1912f51c2ec5093b2aa51c35d2b1f62cc8389ca264bc9e8ed039344d5085ab251c83870a3e4d4da863a2660c38851c89464a899224a988698d3a168084989794e3ecb69832d62549a85711632c3ed3b083a765d870a7e4c48c897a022b23b4b497934261c8c93112a3cca898326a3548e94d2ee57c9d8c706388e59a1627a8b85788c8e159c26cb318e18e8996d13541d3313335d6116209d1dab38a39e62c4bf97b18e3ec4d93b22e2ce6b83cd394f41e6a492527a4cc4986d2762549a8c91a245c63a5e30e8986b9134055315932a54c5893f226554c1885a9a4c445c9790b51c42d3308147c928b89aa4f4564d120241c9c89e8b11aa4942c52f12b4e4524811422764bcd120e25e579da1c213927ac58d154c9783eb3614e8b94d1194ec6590b3cc564b090723e524808a11ae29a8592f4d537)
(k 9 31 0x2660ae7985ea1624ca68691324742ccd516b10b534aa91e28e5c88cac21e62b28f94d0da634aa8aba624746a8aaac226abc9c224a354564c7324634b29a12f220ea3a9209aa16d298d13751c594f3126324de91d2c44cc47ce13b44dc588b0a325546488f24a5c48fa262b218e98a0a18e9e8ac9a22564c48c9492a6584648ed4040ce4d4a727c839c10a2214b90e126aab82e51d4ec4bd2b097ac21b45e876534928b10c91612964aca394e22d491191242e56711914e2845894906b41c4d8b3119324325252764ac87081266324ac8891762c49591f25c2b25c8ca2762ec9589529659c9790b0a23b4538592e226aa48b112e5b49293a09714e4090b081274d10a713a9e8a58c9146266709670ca4f4959ae2bc42c8f0d14141e44e9353125e43294d17a27c828b127a5a45788f2b25253112f14916742c61ca69e6585310e1224a39133361c2958a68c94643cd330e154c2b23244fa165c4a9a4a292768709722b24c4409a20c9464ce8a22627d8c1a7a9b89b8ed2a64646491f11e8085e885946284a389f2762bc8386d2e254c9e8ed0b347447d350b3344978b911f3847d905355510bb26e4ac4489b8bb9da48d2512611e8c91d26a23a38427ca70bb44c7d93d13211d1b44596d2aa4ac898f31c24d93716634c8c88f1334141d44c9a25c897853a6e3b47d11926a1e69ba3e27626e28c5996d23e7695126a808a8937232578539ae26a23c6984fa3e0be9585191935c464b313318c9e89a9da3ecd510504289b3b43694e47ca68bd1921da7088ea8e1da25469a6a23e8c8978e12d41263b4850fa2841ac4d8852544791909b2242259911d1da5a91f4cc384998ed35426c999312265349591940420e4dced13647ca68fb2762d4a39132624647131d39))))
(br 131
(br 104
(k 5 17 0x4093a7688f12aa88390a21749184797a23a508c714e11e4c93f1aa15657917)
(br 112
(k 9 26 0x47ca88c72364d4ac88d92b2bc5649c97b54c47d8d13f1514e57513f13547c8d8492cea38a31530fa2d446c79292564b10a302da3e31d3527c4fc8da762366649c8a317c9b88ea463622463e8b12f25046a95923e978ad92b2c25f49da66246ae835d3515d56458a2e2b2524cc93a0ac96112e5444cccb3b49e8648fa1645c8b14d42c47709d31cc69672ea4e51311e2f22f2978958a727a17ccd8a891e35c639120c72246b8fa2664e857875336b489bab615e4cc930d9a8e4cc690b22e428e538ab25e2aa3ed5918e2bc4593e12323c9b91b2b24ac978b912e31caa89f2b613d5f0a99e655c3c89aa8e0a29e879b3258c638d71514ac54c57aaa27a8b8a99f628e8da3e11e31c5387d4e447c4e9aa908aa897992684409913926242053d12f5e431699ab205f6651f0a35446b84aa5646c4ec9ea3a1e62b2aa92b23a46c64b5a0b226649a722c213e47c588871022ad592f4112a0854d1f3cc9e98913d1e416cb914158c6b91d2724ac554c495f272a393748515)
(br 105
(k 6 28 0x4ac4ba6a5dcb285b2ce1ac4596331a2b4368b52a624cb4a3e1568e82d5414bc4bd49055a6a5389aafe11d1d5390b526412e22d1f26e504438672725e88d9ae1ae9184046d0d51764e5212d231c8f16926a3cd3f)
(br 77
(k 8 20 0x932c48b84e9aa59492b1e2645ed390be13e494ed1925248a8f32a22da9f8cd85a92e2ad1d0ab13e5ec278b918e59c4dcb10be23c325171aa1024e89c880a92454929da2424cd4112697897915050a5e8e890af624c27ccaa4613e6484fb3e1e69f8b49212f423c9912f45daf0a892527c7987da5e59c8b8ae9421023e89c9aebf82f84789e8a108f4dc2ea421aa2f89925a8b8ed11328e958638a31553ccc90c74e44e51b12b4fc1ac9f9212ce28c9e8b11924044ba3a17a4f46a89923a35c4085d13a242588a32b625464a462022b21e8711f64dca0863a7211e918c91e61262c47683624248c8994124a65c4286722a4f93f0811924b8a34bd5f)
(k 9 27 0x47c274589e61948d9252ca2426a8909594042c8ae9da4fc2c48e95e35c47c6649e8a99472bd1d24a4fd6911d3244053915d4ec324589212364a8648692b232c3e8590c910e24ca1089aaaa384f91d1ac0c71ad0112b284ae8b94bc404c5a7a3162e49d15522613c9e8ab14222c438971727685c8afaa2d78810f313317648c8b877092aa83527a1643e8972d221c2ecaf172a08579621764bc5c85d9462545889d0579e69087904eaa26a899939404a385595f54c56490aaa46d1f08e9215545d96b1626b899a3e99aae474aaab22ae47ca390e1014bd9f2762024cca8b0609c956ac89d4944cc5c8d533e4e5130a892e10e9caf623e4949993b246538d718e2b28b89b939226578afa361132aac18951e647c5391713923a3549d955564a8ad22362d697a922d22925796208947c579612fe44caa97d1962545c9792922843c97b4f44dc494cb27231c2785f15e46c8f8b909335455a422a87543689d2662e49ca8246c8f92d25e2fe2d8a727a9f8908bc85d9794849725e46c51c80a664b43587d11731c4b4ae95124a768564ed1e64bd390a31322544586b10e56c9986e2c451c4b94e23a4bc3b45dabe31cb493d1621f4670ac88eaa24f8bb11618eaf939162bf88b8ab1aa2649c89ba3631caf063942264358810fa29c4ad2f1622bc4f15122ea484f9ae2821da89a7e31a6a1da4048f)))))
(br 107
(k 9 25 0x858a596615c7d8cb0d651c5d84d46322a264a30a31212ecb59251962046491521c32d170a324d952462329291525a22eb188aada26e9882050b67c2ed392a2126a088ba9622e9d91b0bfb0e4cc4f4c722a1969094110b1c24a87d89e2928d89d9312ea48ca99332c42049751c57c8b9392421ac4b065a16b589e88c9c21c290885ae2272cf94d12349442d4118b5ac484859aa46c9882755c24c4f523414224282afa325448591b2d22d22b8519aa2643549190b4b41ac6a9234944642ba621622f46a931404242a390125a2f2918da1365448084b0c61aca08a31aa9c8909170ce4989ba0a232b5b1e478478ab8bb48c9a8ab88f25a19c3590e18c2e85199245c274b30a316634c3886317a2d49711520215c5a89d2365ac9bafe26c5388589e09914e479262c43f0e10f345446d1d1573544988da2e2ae3688a86489345c6a96729a494a891d4cc384a893924a4544095723c50446d152724f52303f2f246c8c92325a4e53513b162a584b89d27a4549c96a0492ec1b86d1aa2ae9e92313a8282ec82ad269a7e23a1013ccaf9391c248c8b9414844849a93a0963ec808774544d49091d28c26c4e9aa0a649813a4a84a9334ec79aea4d496925232bf847a1629a23c49a0a266454a688724612aab9391aa4b4928d326a4645aa7e4f82d8d304c9c29a8449164ac4851911b2ec4fc7107d28c62d0129611b3cd6b16b1028e8a58a3a6e4f44e94117685853a72296384c90598a713a4f43b09e4c4a08a308b54d0513921691845a2e1464984590112613ccd9cf12e4fcd99971a64ac8593e03b5a44d50126246428493119282534c911d28c8b890a4a24a9c98e166216498aa912274c98bd13e16c928909421c428cbb3551f)
(br 99
(br 151
(k 9 26 0x4053735624cb293d28e0bca425656b47cbf91d27646cb3880a5627a51c9994b5d423a4d8a727a47c8da5a4c451cb39492665cc9b8af2d6574389255ec4145d464a622eacc91b25a4cc2ba95a9224ab084c4794dc4d495a028583249b26e1d49293d0a74148f8ee22e2424148b94e1da4d54923a3186254128e5d4ab8abaf646d1309b1a22e4a08a0aaa5ac3197922647c57a2a1363b44cc908392ca44c44ace4549da721023c89715e4849c92d29212c7516a2e43384093a2143485395613a438438539415ac7708513429c29c2f27c29c3e8c609f1d459a2622a1dc338c907642c8b88a94e4ec9596723a0ea27c95a4246c89049216242539151124e44f9367088d89b89b95a57d0b2420d647c4d8a693e46ce11661c225826ca59051ac4993b2361c225a7209f42c710e125c1d876a0220224c82a2647857d1f07d29c5096728e1b49894912b199296358ad42c6a89c8b94744742d50b1da2744b4ad09b27c4e4a75d460c8f90544cd3)
(k 9 23 0x1051424e4969011373b49a9191aa8c833a3a4e40fd210a74144b89306721c20aab92a1554dc4989514c51cfb27c1ad6b09c90b57ca3051a6e216bf96b59c59c8592b46c3b87d828e859c224a7692d0ad46c9c88ca022166a84fa422821d8369f615f565054dc4984b23c1d43b4a719320a3588f1f6578b3070a2a40451d3509e24cb393d20a23257a2611e28e4e8c913722417d1b0a153456d2505f67c26c570ea26e9a89309e55c5785788f2cc51c4cd0115e4951308f3ed170bf95759c4e9413261aced12a204498a123213e928959aa4749c92d4d42b23585ca7251c969692261dc8c89a9aa3888c9132ac7d856905272164689012628d8ac84b9da4d4414a711b51c24c5b082a36559410d6698ac9012322ac7d91b07251c8994b2ce414c90ed2824e4ab9471aa2bc9988712612cb594b202478989192964d4565251414dc28cad0a5a4a648929a225a4d44b53740452d47064a326a852d012628d8ab9412e455c92a7a8585593507624c4b9372b616c55c29d5b0fc26e859250764d4adabe0be3889e88f52c7da2e29a2562562f95522612e59aae24c16c2c8ee0be2163a8a60791d5390930ec42d930828ea8d84e89713e2585584a96629cc90c989f254539372a6224a38171021f414c5c8ea274248d61391ac4f83aa160ec8f3851f))
(br 139
(k 9 28 0x5d90b18b32c708998cb13a55d3f0cb18c55d8910b09463d7b0ab1b455d350fb26c3852110b4942a64c4e12324051f0ab17679898a362e62ce4d898a164fc4f4fb26e9787999659c899252624dc7d8ab14220a4d8a717c1d48f0b91c44987989e2c44d417cf32ce858b491314e16c909632ea2cc4995b46409c2e84b24242c8a9372be24c899760be5a85c8b31963551d15b266684bd98d13f454c904c91e594a6935156474328bd1762c44982f89e29c9d9314045fc42cbb1aa142ba88e9163ec62c344552ac42d2547c1927093724a524c686314926e909013561c47d84d9012629e844c58aba9a8a5a3e1025a88a90142c49a5e4b8ad8bb23e121136ad8ab2ea4149d8672263b88991e11f2b63b81b92123c4d9134642328f93a0b9274b308ca262424d92533e4c47989d5ec2fe4e99611e47c5846724c13716d1915608e8f8f3242196cf855936494a71252b28a89a93713a47d2f082ad25eca38b490e2d24c8829920dc5c91901ba32ab897a9226e998b4a0226e4aa1617a204b50bb05b15f56c898722542f8b32ea2044589b00f93a658408891724ed1508f1594dc8f88929222a5c89742c136908cb2c2258ab84b4146489989b21647c9aa5e266499c213147ca68711961c24bcaf8ce56cfb27c4dc354e10e226e5597510122c2c4cb10114e9a84d447ad2a689aa4a2969785556931a17c499652ce2cc0ee5da6240447a362c211e8d9f611e8a8708cb2d4af)
(br 77
(k 0 0 0x0)
(br 143
(br 87
(k 7 20 0x9084ba822362b9230ca40446c8e9121f45e86526a79923126388ac8722360e2c38e61355dd3311d59c1cca709a8e23b5370bd0c91c4d516a2645dc4151b1261466a93f14b54c569330e659c52ca711b2cc4cd370a348c5a86b23a8c8918d51da46c8f097a6e04912eb59372ac9c85e8952723247687546c1d42b290a72478b315a05a1b4248a215a5a8978f325a5380ec7da3625c930978ee99842895354e1)
(k 9 31 0x55cc38ab95f2c6cd8ac8e20abab2a0b4e0b68c91325e2ae998fb2aa25e57d0b0e621c919870b610e359773060bab98918ee4cd59047071216ac91655455d1302d86b11c85ab63367da6e2b60a30a623c9188b10e239332eca692f2d62e6d986b1f6a98c595313c55c5d9872462ae859130ee2ae6492f0995dc2269a9da13c8ea0218b09e439b72c642c8c93326e44c27417628c3284d11e0da4088b10a448a122a3b462d0b13aac882a262cd572ac2be9b88e96b2465c88f0ae2745590b36673d2d1050bfa6e56cbb96b2726642ec771f66cca992d29a4cd592269f89785da6e48c8594d51c1dc4588f39e2ec9f89d0da26ea384f156698204102a886929a51c22537262264709562d44d4929310ea32915202ac8570bb254398ed13a14c7d8d314242c5992e2ee51c9307112e4acc68233165ac54c5c84f0e62643b84648928cab05b28421cb301356c2ec2d8ed2b624c8c92113a20428c9514206e2584f11c272aba2606e25c530828da48c8f05f0b325d330bb12123cd30a39c27d9aa27206b4842543b8b60ec5acab25615955c9f18b3328e82ad573240fc9bad226e2993f0ad23c4d4bb384808ab9351723244092b0a99350d648495aaed9a320545330f42b8c90da2648e95b55c156acad2232ba88c9352e449a0a13710e1cc4b85f11c11c36956274959e613e4e52508ca6a316828908da15c9788f46c2ac9794727e2741cc1cd1b15a3244f86b1461469788caae19292a6e28e2649ba7a2ae5c84a9c2858d08ed28e404414f30971761e5350689da9c890a321a25c87688f1240f27690207313a208b90ae4bc499c22721b4992460f22e51d34ca7))
(k 6 15 0x9a9623b4384a34dc899011260d638838a6635452c5591e162258369662a245455855a6a28e8d99614e26e909f625a564b5)))))))))
(br 121
(br 107
(k 9 26 0x7927c751322cc5495508aa2e2a49320e2167784c94622c93849a8e1329e8b51272960d45193d09f484a709f20242ca589b05f52120c47c8585f13e34c8130e4ec20a45a9e52ca7073136648418d318c1ac8597e23e5784d8539a652d4754c26c1265f902524329692964e482a7e2b60e69f84093e13e3294f1de47cc794b0730c94fc6b0a34ec42c5fad61362594709f10c484af2c44b434c7093209f3844a93f23e2fca916b5446549a9652c29884ca0210224d1917d077ad68c9624e8858438f245a0a3c8cb162534a092307ea79211464ccaf83c92e14e2f84093e38627d010918f25f898a7e0c942c2d92317e56d1f04cc7976453ca72021f44c98d2ba2d48b941242be88293f4d45245e9692722646494711f5dca596506b2fc8293d282aa84c8e11212325493a9b89c94b2322728e97129a1ac7090b0be262778a790e47c4649c8e127e9a8a888f9c24088f94614e52ca791522e4fcc90990991d4bf1191524e8ab90b17e2244ea0a15329c4e91d0bd45d210a493d53c8592107951cab95d13d3bc55cbf23e1329b85a4908a3a5a578ef26e318aea9a2d29f8324be94e98829d4f32e49c5a9471474fc9ba761924b425947544b146c40417c1e51f1f44f89b04da6642cbf12a0af4053d0a302d64ba320dd5113e4fccf8a929a4044aa662029e96220227c579161394748d92b24e48c8f99133e4d44511927422c9a8e1272ae85088b13e2fc4a91f27228d2d20a1022a4318a115128e4047d13e22c1f51f13a908b591f24226c4745ad1f1361246495b0ea2eaa696510a5749a8fa24ea383ea7e22c415551334f44649d5044cc9f95516b3bc42c1d4b14f44095d10b32426d470934d44649d11946c8289f04b2322851f11f1429c85191619224c5751b20e47c85885a6a4744ea024c856c9f08b2cc578c915212a27c5789d24e2a44c96209e8594723e26c27c8945cd5)
(br 95
(br 106
(k 8 27 0xce2ec2c5075a49694b20a0ec559390ce48c8c883a3e0a62ed374cc1f4ef0b14bc26d3d0d31263b88c9011012c44d93726447ccf8ef31a4dc9094b27e5a49691b0924045455d61c12e99a1e13226a9ba9e0fa17647cb11a62441293d2024384c9190974cc43a1623226625d2127e43ca891b1de42c4d88cb060fa698390d2244484a8a024e8a891931a414545751924e4b483c8bb5749e90155c2cc968ada420669a85f27a13a808ae8872028589b45c4b4a884ca860924d89093a48c779a256c998590fa24c8b8bb08e4dc38a4248c8f840a3a42c55885a02282648990994e45784c87d282484a98431269a85d9a60aa504b90598aa24c4c8630973bca31210d22428093a08e2664dd5126ced)
(br 155
(k 8 24 0x13562c9793b2469094f2664f4b284fa2e3449c8aca3246c464a197125e4f49f8d117646d0b0408f212a20448a6a5c49c9751529884392d27605f3b5211362642649aa1e262488812363489095926a55cae95127253cb289c92148c2ed1917542c9e93f236345050a893e24276843a164f54111926a3b47d0371761028c92103a86e13d171320fa689561764fccb99321e2a4518a71352acd98d30bb9a64c91b0a342d1f15908c94e5c55109b3b44bd0f23621e32ca0a1610246d3f153286b691f07706a5588c87687d276909760723b56511f4f41ad010a941432c3989b152919620e62028d92321e21e48c9c9192022549b12f196568539171dc5555306b13218caa9461624e45451b20248c8c9052ec8f826c37152264268a32acc9)
(br 141
(k 7 19 0x12f55ca78a90e25a477877a321de29885b3e2a25947d3243252324225e57ca9957153324558330752ec2f93b13d3bc85a6a1325949aa7e14e8e8ae898a1626a649210e226c5a5650bb5c44855514f17d1712141423a978993442c4b5)
(br 176
(k 8 25 0x1212b48795913628caa8a70a74d4810b92743b9510da2544b4769a24042a2a1a322163448393f25e504b29152a21cc3c8fa11925c769660ee9c85551523253c9f92322e43c858950ca2323e8a08af13617285a864e44548c94e0da7683a9a20d68084e840a16464b3264564565351a2594a09692723b53110f242465050409052d2ad84e9da50445499292266a883497613329e414a09022741acef4644cd3913523a176aa9052869d84d85d93a80810e40a2e2645392f2926543586712e404b48a342c4741d4bb097a6a4748b83a9764653313523a76876a0a1434650b2e426c7790b2cc26ccb27c0519da9690f11742c14685a3226aa88768d62628290259480939176648a993329653ca888a92123a32465d5126a97854a46464344ef0d126654ca59510694bc5489d1175ad311072ecab)
(k 9 27 0x990ea176a190f15d4d4265390932d4a890512f0d65388e89742c264829a222e2051917b2161268793322e10ced0ed2465588e890881272504aea6a344548858ca1564289d06b2d4828ed1412651f04e49943c47d512322ec4649d08717628c978731d491831a9611713e3443b9766a4c989b07653c5452f1461ac9184c8d147c45d0b16a4988587712446422e084751328f89995222e52ca09da3441252f08742c4d8ab9de23e8381f44d49107d2751f1350dc4f83908a26c828ed2163bd511311350869786b23e29e8590729cab62c9d8b4a1e8591f2aa15c47d21262544af92f27e2ac4bcd11314f4999410991568388c8b5a3e21c8788e90f2429e8a0a2a4fca1aae11d41c8587d26220427d5715647c2ad213b42329a8b59560e423e839da23aaba0202f9322d8ab15b1c48591908c93e2ac858631ac2645c9a60d616cad94f0a650c4a8af0e62388590e3a855d3b2965ac5788725e2b68f9010e616b47c979563441ac5589f29c20c558963b88a8a714141c829351de1f441c134ab47c26d0f0ab1368599215e4747690f2861d40ea9889f2324050b10b504204558731364ea2e286544648790ea1023e89112a20e2397721e3bc859191320f21cc8709918c21c56c7313629287a2e25e2ac4306b0e60e63e8431dc1ac4d94e21647c9d90f16a3bc648951574fc3b8ed1322785595e58817c4e93e27a4384b28645c6484e8fa13a588d113f3b43c8a309d26c27c952ed53)))))
(br 105
(k 9 32 0x3849797f2e620cad9022e421e2789f2648287323613e458ab09f4aca71214044c53d07903ca9e51c8d9511a22369c8aea6a0f24c94e1a21aca88e129a5048d95b4dccb84c89f1164155547c47d4305588125e3b49b89e8ee2d441a4e50c399960ed11f2ac3c94e5046894f27a51c3587d12a5d81c24580f8d64ec8293d29c26eaaa4e16427ca106b26453d2f1064aca190e0ee6a8bd0a71162ec06e8f87619c9788f8d612c29c5f0d12ac438d513a50c930b926e344ae8b52824f46588b286097a1e5391b262534659da24c2751520225ea897f09b94e2f8a12564d81da2fa3e1dc4d84d932af893841a1e1dd3f12f20a5ac5a54723220c8e8992924ec4f91527e57c972960fa2d4474558bc8a391f484b489111523e879c21565094e09e14e9c93214e43c8f8b919c47cd10872ec274d51371aa8082f92f5044bc908979aa4b84a8d11024f4b491d07d47c4cabe2f412e9e91521e3444c8bd23e9fa0e0730b54549920a4849888b2a22568f8971761022ee54ca712e57c3e8b5132524a78a9a7a52c3452f08917c29c9f10e112265152ac13255a6e1568d85a8829192ac4c93a176a684b97a13a6a8485371aa07c98822d211564f95305593e8f85389e1365d91b27e0ab544a094d292554565312c21aa8d93d25c27cb48b62d24f48d8a713514e2b45089d2f6414972622ec4917f4544849796a13a354bf84b27660ca386b1a24f50f0d519c23e538a10a126c4b91b2644c4bd3b4ef)
(br 101
(k 9 29 0x4f88b87d2bc4c52f07d5e445c5909e414ab058afa5988b2862d6878d10c61e449cbb2aa12e3589789e855931544a485f49ca381dcab53c3c8bb0c643c458a91270ce238488970dc1dc9b14f1f42ada70755545794e0b109143c8bafa0ba43c9717a32421e45d7d2421e43190220a2588b84fa1e1f84f15ecc8274a78795f43398f09e69c5790e13105f5f5170d6554a888b1cc5653f02d5412024842c4769024757d2721569e8bcad283817c5392117c809152b659a2e41c0a7204431da2f4649771ac27c6307926c25d6305f13e0a749c6b08220c829560ba1e44b0970be20c3709f1362d8938ce22c4bc538ab2623984b897a0e4383188b20e21c2d87329619c3ba9e13eb4813255a164649092329657c809431493b4ad90713c3b42549d4fc0970ce4094e22cb493d2724845a89993e8788297616a57ac213e2ee5050705726660c96899afe1368c89985a41c9a83b09252d1702ba2e52c670d609915c7714f58c136bf9022464d48394129a50d271314fc49c918ed28e5048b9591364e8ab0e61071ac56c76943296aa87d21651c8701f1190d43b876a424ac4d52720a4b849d5557c41caa8ed21621627c908ab29621d174bc53c8795f16245c709211271562393f4f537)
(br 93
(br 119
(k 7 23 0xa9169a91f5cc5f49c3e8a08d657ca983ea6e41c8595646c3c8a093720a5189ea9e0a74d45312a0895643902ba0a64822cab07d4dc4e86713e588504972f426a5f453076124b59610892742c4e11462f4a38af0b929c258c94cc2ac648b1050537286585211462448392d27c2aca70ab54c859150a92744548297226e339da1412ac1f52125a18cd1)
(k 9 33 0x2bc4dc56d3f1266bccf98f0964f49395f053ab216c9ea9e14e5788b45c4dc3b0a60af485731371ac21c4592326e538d11661f45484912a284475635644b94727a174258b11262f4648344b335421c198930a622c45cb32bc3251b47c21c2cc9f15e62cbf99b2be24c2585792e16c29e57ae614c35b0609f15e3449715911c1d8578a651c22d372a6a1826a538ed2669b93f29251ca793d23657c4983551f1da578c90b62f84fc58a2e5640f85b2fe13145c90a6e5ccc98a113a5442f93609d29ca31371da2245188b10e3546493f2862c44b9410d61dc1f95f15d26648ca09470961741c91b1622f44984f95e3551f1a2828998ac8ac89b94f21c8f85d2467086d12729e7693309d594a70859654dc4e93126c26c45c76ab253c98a8613e4b876a9a1164851d0a72cc2749505c90e5189084493e5e847c9f2bc1531224d44b95f2aa7693e4fca687715e4c4c38b4a6651c9191f23a5ad0504e96649849a7a11221c3e91f0d65aca783b16658856d2d2865245885f32429cd108b2662424b899a6e6aa1e08712251c8582f27a9b8a91a224c4597926625c1d84f85c89aa0a20a9094717a48c6483691909e19c4b8bd116ac90b29c13122c7712619c9989f22e578939a28f83e96257c51956172156475210ab4f4b084117a1ac548998f2282518a711d3444a85c8ed2743b4aa93552427c8e9494042248b962045a8e909271da2428b8ab2461dc21c8b8ed27aaa84b8871f44b450d212462a41a96243c0e23e824a2e8f890876a5a689aa162504c90930872ac53843921584359990ed28c5e876a7a2b2648954e456443d210fa09f4d49d9471924b95f27e2aa9e917091ab25083e96221e45c9f92713f57d434dd07))
(k 9 28 0x5729e4fc5c8832864d49e85ca8e1dab0843021d1f20e55aa614724660c4b91f2a65596127e254aaa821721f41b5410ce54c3b8ad12a2288f95328e2986311f1cc2ee5595f24619ca302c8e654c58ab64cc46ca98a9906538c58b523618cad87326626453a561192c45e899a3e4e44c855a6a1623a90525a5544a8a13544848c89922a4f4b088b2362d4355332aa29c5c93642cb097f2e650c938c917a879410ae29642c48497a8656d1708762c80821ca713c5882792f05f45d1b15b2be6a88b8e12563b89790f0fc1721a48e8b120c2f90f13a1721729a93129a504970b63551f0ada2e644644b91aa4ac8d95110f69d3f0978e1106504a88d53b428d1528619c12c4711f22c87876952126958a08d54643b8548959aa2d50111749c47415cb925e5395e9792322e564a589d1da454809212820fcb991f07229eb59392320dcaf935152384ab0ed0572c4358b913224c438ab2564d89f84093a26c1b94f16a50422c4c415d2125c4e9da0ea3b46706492e43c3255709628ca086713a3586a89712f42caab0e1323c87689a1693b4bd043a424d44e90513219c8784ea3248d7d08d93222c5a4829412623486b0d519c3e9622c208d9c2979312824ba2a1325dcab94f27248c25ced1aa5c89e86a89d29e544b149c25c8592f29e49cab05c86a87d22ced17a4f41d89b24e57855ced0874649e92111b4540dcab07943c4152708b2363251f09125e4145785593d25c518671342ac9d0c91c247c8792122a5f44eaaa2362acbd0a322a4bc19d3d2b25894e7796621e3b4978d51621c2464aa9312464fd952fe49c3b90112f1aa14c5aa3e0b648d2b0b906b42caa94f2460dca710b20247c919561192ac9390b06e24c4e8b910e8b88b84f1aa4d80dcab1aa264a789ca0a21c4a84d96241c9f95b25e45c808932bc47c8593b1aa1cc439071162ac959462d64c5532664f937))))))
(br 85
(br 119
(br 118
(k 9 27 0x14718e42c4d12522a4844d9a210a8281f4572ec57d13044a82112908239aa48c588909c21628a827a5a0912246b0910d5484870912d448c1aa2ca422a4a98908d60d5484751225b4538bb1250a949c91a0a5345052d087455391592422c53103a8a25691e0a12ec5389b10a1520f83734c48c891725244c84b1664549891e2044187312718c9686b05e25c588af27c5049d97e22a276928b598748c8592b23e2d69385d89e24e4ac8991f1222d42e8af28ebf85f8871c42bc939b512331a5f88f96a24421d2d4e44b44b4b55344e53716b2a65049b92b2166384148f14e2fc4094922a1c6a39350c94c49590b23e1025993704b1226381acc72255705910647c4848f21648cd506b23e2cc730fc11e3451f0872bca494f08744c47d272624542bd0517154cc18719622628581d95a27c5f89397648ca30a8a5a4d46491f24a2b4959310a6aa628d391aa1391aab390b11e4386a91f484325131312c51b0a89921929a8bb25a2762ecac8a327a9c98d1393444ed1318d4ac4ed1b0bf14e9185d91e384a38a3a2a28507)
(k 9 34 0x9585f959504505151152645e85ea8e169296ab9922562f44ac9928e324bfa3219218e988d115a534478871768d8648872562ec2b9372fe46c4dc994b42cd230718c765ca889b97651c27c978c755c43a6a8592127228228e7192312547c9684f93a1c63249694f0ea545191a20874645f84ca5a54447a160e314631d3524648468a726a80b35fcabb2e4549192b0bf4d4a89530bf18c4389891e192978b91764f50b2d63449c92129c22c34d4717728251c898a92ec9b92b2a607e0c9115534945053d0a74bc4f456525152204979a228e4c8a3a461272d61f94711e48c51caf25e3544c8b30d131d1f0ad2562eca315d31a53c9e9412a22b2ba96104a2cc9185197e4bc464d513285a0a0b13545e91526a8384640d2459762a44089b1dc9e81fa3e1124f84490e2d657844a425b4b393151ca69612724b45195927a2044391326e1ac1c91e1460ee4f48912227c3e88f96223c9693210a0ee1462e8871f5150a322a4841783d29e15c9384309621c4d83b99213c56a5e2762a4a991f05895eb58d525e53d0524615738c2048f13e8588598e0fa4d48f89925e27c9193a1391f449d2f18e1ac1f9661c60b123cbb26a0fa9589b24642c6483f102162568b308f1ac38c5192129e2b52f18e2287189c84fab21f4589494846392d2a618e8f88fa5e4f423e97a1624eb0815d2f454584bda465389d87723e54c9790b1920fa4b8c722a2645792346c46ca0848a5e634898a327a2641069d92120428d2b0812745689d93e09e258ae9621625784e87d48cb511541ce1))
(br 99
(br 104
(k 7 21 0xba4d93924e6252f22e23e42c5f0a90bea793110b504474474892045f8af09b10e23a4d95e9694f127355410ea23e8091713d5c4a591224c0aaa08fa14411293902112ac8a48489012250b09d2fc26c4e88312e45405a518fa484498af2a4ed05f10b2fe1dd1f2825ac3b48111f4bc8391334c2a505)
(br 137
(k 6 18 0x9388099224d1723e9a93b2da34c358b50b34644d57911d1267082029a8fa4644093a0d347c8ea4a1c22a49c9194543846a89d4f47d905)
(br 181
(k 8 32 0x17c2fd050a71314149c87d18c45d5f10547c2fc931052f22f49995f1544754913510e45cd50895b42cc3e952112a086a844a4e5252507d07d24c711a62024e828ca945447c4ac9c89111c9ea4e0dc398af22449ca711f3242c93b28e24e324b0867090a4e5848ab123889a99652c82887090a4e5f84982241fa3e4148a85917ea08aa2368b89cab213d26a455412f2104b0a0e316a482a64751f08a358bf0bf27c474a320a21ca90a907e5986494b17e27282a6213e699da11f13e41c47d213b4a49172d43b411254c4e8a927221417c8316676a3e07e5a87686e114224418c929c29c9384b29e5043987d4bc1344e93b14117c5394f2fa1783595e0811529088527c256579260b547c658b327a24c7685f21c4cca312f414e1)
(k 9 22 0x25e8593d2421a4bc8a92920fa9c84489123a49c4ec8592f2049c88f92628ce103a8fa24cd511723a928939f62fc24c40a0a25e2fc29c8ba0a2628a853a7241c6a85390147447ce107d224518fb3241365488f9922fc192ab93e2424488593928c1accb12710147c708710724cd070fb2622a53b13924a828484891921ac828bf124ed0539c21c2838d514610753ced04fa0eaf85491d2fc3b4cb08da4e64897a0a1aa3b5171c25385393e4149a89322e26a5f89d20224a6a8539171a662c988a7a4e768498912bc2fc49abe22e49caf93614e14ea7996e18659670d6912978a142c0be939173ec216b38b9a9e284236a7b86216af841afe14e7d86595ea393718c13e839372c65cc4d89dafe26eaf883a2e1468d8af91732c19676a8e11732d4f09b29e7d83596a22e1f49d93920e51c358fb29c17e57ced14245c53ca70a724c22ea795f13c4f4cb11728e1f5010ed24e4047d8af20a24ca303589b24e5f8a342c2b2989051f62849f0dcab91f0ed0475473b46b13d06b47d0b13d4ec5254f17e29e47d270bf5dc2145f9aa26e5181ad1d0be8385f8c945c4748b93e29e3ec7691f24a2fc5783aa2e8289a1421965785f8ce24c4f8a321d97))))
(br 113
(k 9 32 0x47962769192d61741b44f2f4b8849d213b4958992023844043f04f584499350ed17c4845d14f4e432d1d12d1c21c28ea5e2ec2f56b29ca586b12f24246423ce123a11e658478be26ab58a911619c1f90e2168f89c83390e24ea698f0ed13d49c54854d27485471274cc49493aee4acb0893a6a32c17a8e8a10e21d43e87096a24d2f08ea8e4b95e25e32e8ba6e1da38423a26a4e51849d470b145cab92b11709a8da8f8ce11e0b83f1c20fa2652f0a94ec47d0b26e6a84bc22c7d9c2578970a909a28d1f0af0e4232579255f44bd3710224c9a8bb12f23cab93b08f45c7704d8ce04f1344bcb112e16c0f9332320dc5d83f2965399217a24a3b4d50e21a48e88faa215e54c8b1020892bcb10ee25eb682bced2a46991927632470a26067146cb91509aa4e4942b93d0374b431851a3a21ca991711e14649897ab2192a894b42c23d1f097992244478b1266455012422c245d190634dc4bd3911f44cab8bb1172824656b1251161923896b2321928b8459261511f44c9791669a9aa2162648095221627a29292a4e22e9a85a4909330fa32cc495749d410c947c1c8859722641764ed212a423c93a021464ec498870ce32caba7226a45d6b3b4bf)
(br 105
(k 8 28 0x20a3b4b896b0be25c27d352ee15c9b883aa60cc9d94d2824748589b8d60ed20a5052729a51d672b252caf8708592564744f87512642d2f070a5e0d64bc8f1a212f29d0513167c23c1f06926a4bc8587346c1b46709310257c918ee20aa684f92e23a83a3e25e41d1310b20e27c8295f12e16a9790e2a62724c47084fa3210ea493729c808a3a9641c41c9892324a464a091d12e1f42f8bb1da24caf9010dc16a708ed20a57ca991f2625048e8b90b29e88fa260bc9110112e22c478991da6a857d0725e48c8590509e4e4478479da3445a8a923221cbd)
(k 9 29 0x3842e4839da2bebe9590ed24628d3712613c41d67107354ab84dcaf45c3b45f08f9c23b8579073244c483a8e15e828a395125c2c45184f18c1c2a394e11746cab83f08f27d530909623243a858962484228a90da20c428871321f4e10850671b50508294e3a8828be2463244f11d40451c9185f29a1128283394113e478578d614e279373b43b4a794929a48ca313328e384449411334dcb098b57d2706720a4e851a2a11e27c9781f06e10a708891a221c1987d42c14e8294b2be1622681f52710e23c268b12328584f84cae258c568c59929b898a3614ea8913064962b58858a72744dcd11351928086493745407548caf91362c4dd5724a42cb09da5f8478810ce1f4bd0a70894bc688bd20a42c9b8a391e4b85e848527292202859251595048f15a17e8e8a3a0a25a64849d490a497e10c3989742c898ac92f29a45501127484548bd1594144848089391e0ed42c9115a3244f59c64cce8af4d410e85899a0216253a3221623c8c8649da216589011052744cc53c6712e1dc3e8a797e2164789b29c62cb588a91ea489a8c946c4cca3a6e2926885f9529884b8a7242454fb45c3848e84c89d4543a83ecb59c25384ca024945a8809231c23e82c87d57c2d48089d44c1acbf13d03695e25c538c593e9a83e9361c457cbf16b17e2bd271273ec49c4fa46768549212828b829c7d97d27cb397a15e2fca89a2839961330aa14e14e4f84f0ea57c80a4e20a4e8ed22a08620247a16659831391ac5489313647cb3)))))
(br 79
(br 106
(k 9 32 0xa985da42244448b919276a8e1a61f65da3a4149192f0c720a49869834cbb3ec3197d192a091727618e4d8639592824ec3a9652462545ca92246588414bb22e7083b4d30e145cba9490e226cab92110621c509161da3ec2f4e11423245c93b0fb2424bc4ea4e2c4a489b5440b1504fb41c4948b8ed2cc414990bb1364949a92320a4bc8b8c91264ec48c769162e44c8b12fc4d449cbf24617e2a8768e22545e88fa3a2cc9786993645c58a0213721e25ca397610c638b11262cc8f8809328c8828bd1f65ac9195727e4bc9287317747c9382249b45c504b916216c3b47d95141c598bf1329980e67698e384598990364848c9352025ac459232a22fca984b25e5184949b2bc19213a8b8a308a48c9c8259322c5011364aca092502049b2c49d85f9264e47089385b28c4a858a2e0a6958c18ea22e11e29a420a64ea6625a14147491a664e460d251167d89294741413295a3e6b848c16cd70b33b46993626635c9b8912869d89090f51c5782852114634c8b23e09a35d2b04589b35c8908b17e34c4cc9925e11e76951274ef)
(br 118
(br 99
(k 9 30 0x25e15e9092d22a658b490e2a46992b25e6545c851cbe9961b4c1a4e16ca98661cc4ac9315953c838358be99653c839462568f8c1ab6242242be9f61172161a4b499647d050cb2fc41c57ccb26e47c8a94f06b1cc4981b8b61465785f90e21647ca69432b61969c9a61274bd171351a60aa5fa4224215e359062fe4b52b0a0a4245cfb1570f24e50500921620e5197d25625e538fb17a34c4e85190e1cd5912f21617e3592710e20e419051f645cb91d44bca091d15a4d811e6589b936a39531f6414aa93125a5344c44854320e5acb295529a2d696890a0a2fc9aa2e14332c7d9370a92fd1510509b2ae8b94d26a53cb59071cc57c9b9054ac48470a3e23e69849ca192d57cb085b1964548394626e2be8b851a864ac4c51f42c5f0b8a424145c92d0afa0a47c5196b4e48a8cb13349ca792b1412a6838999414745654911f29ca688fa5e20a1e5310a191f5a4ba92d24e474548b922a8b88292f2b25245f93322a34c3c8a942c4dc5e8a1a4e454b591f14910e225171414bc26d2d325250b494756c56d0b28625a9b89c97e4942165fa9225a97856424d2f36a60c9a96b216a98d323e2e4b48a392f7257b09797e0c626c9a91f28e9ca4e1c24bd6308713918d1502c89311e9ca0a0ad93651c9b8d350c3585f29e29c8f88f2d628d2114329a9584b4909152f624c9a93950c9b9072d629c5185923e4ad9b1170a34e4699f61264b828c6b1050f24bc8393650c8a84b29e17e8f896a561467da662d64b48e94d1f651c2fc530a3a864948b9352569088f20d0f)
(k 9 33 0x1e44bc2c296a8e23c23cbb14949d2115b2568081e48f29d0f08f4c4a0826d2714e4bcbf1271f64bc918a74e42fd7712f11e1794d34c3ec8989b17e338970a3a1e0ae2fc4842fcbb31618c8f1f65343ed2f25626229c9b12150c2fd1312e698988fb0aa524448672864145889790e2449d4dc43cb9000c8f50c4e84e8ce25c23c9124e2a45383f037534648b945c23d3310f12349caf05852d20a19c8591517e5349193526e474d31064945c9171924c4a09022a651c6b0a708f10257c9c8af25e50cfb24cab8a3a0e09357ca30bf141272494a492b14e4c48a9772aa51d372fa2d211e264a688a863292a18912aa325370be1124e8b090205f5f4928968b8bea4609d2fabf9330b655c4887524a9783295e031afa4dd4323a29ca09392da4cc919511a641cfb18b0bf4e453892a161748e94d15f41c8996b25e51c485172f250c4850125a26e48a4e13a2249894315e23c3890b28ccb0459a626c7308587325e44cad84c4a115249cfb11314c4dcbf0af91e17c8e95a20a43c8912f29c408a993a29a4fdcf10b25c4184b12766cd31265ac9586b1462e457a3e07d93510e26d1758469869a721cc2c8b917e2bc8f9660672e44e9392425642b88f25a16c10b585572ec418c390e24a44c909310e6274bf12f29c4bd7703591355c9992f54c4bd1f08990f0912e44c8891062048faa69385ca562ae458b58b32169184d893aa624e5d91f2be6984788108b2e50709d27221c9885d91e17293811e5dac24d84d90222aa992d1063254705caa622c828899765f49293124220c4b95e13119c1052829292d2b2a98b928e11e908970ce41c485152ec2fc829432ea21cab86b42c24a859162169591f0bf48c57c7306311e50ca69a619726d2f4dcef))
(br 112
(br 99
(k 8 31 0x49a564e440ab22e493aca4b4909350a75e44184b3061cc5949b0a992a41c9b8cb2168a8428538ea9785388ba5e22a65912196196484a725ea7842c2252129c290909961ac5a85f2762283c89523a534a189b22a07c5c52f26a62c4486d0966984a84b0cb1ac9d04a91551ca19ad29a57cac88f2162985650b50442c3a88321c5742e4bc92f0a727454a8e534579414141cd131462ea26cac88924217c4aca315f1d441453a16256199130c7a8e44cc195f14620c2594332c32d2f0834ec1124d8930664ec25a2e99824cb514729c8584b22e4bd1f)
(k 9 30 0x20a0fb29cad94d25623e49cbb12b42c28e538bb2624744192d28656489ac210b5856b15d13a5d49096b5f414e2da2a16a584978966985c88f45c34c4091726c8387d917082ac228e909510fb41c8a90b27451c4091320a4e4459512424784e95f11e42c7d84e0a92a24647d91d5f49c88b9210e4cc84ea2a42d0f0bfa2e16b25eb0a4e41c588fb116c581cad2a09652ba55c9c97514e41c5894d13341455ca69074d45055122a3565fd2f089a8e4bc29c373ec25e43d8309c45d5f1432a24aca09152ea55c97a1649d370a916242c3c8bd11220a5d896658204448408d644c5d88b32cc90fb23e22ca08b52665fc5c9131625d4b590708945ca692613521650c1b91d22a6584dd0b2fa474992822164552f15923c498b51164eca98b928c19620c4c85a9626644a93a18c358fb1362424598b081324a69392d6152498ab851c8f2c455d332d64e483aa61175d48c91d1522d4969155842765853328c4dc4848b47cd70b110e4b43a93517545c5850524234c9586991620e4d537226564518999f64bc9d8b91cc32c112658224cb15c8a89114735c32c750cb28c390bb584454c904e12c8f8831262d4b588b0932e4af1050d742c9088ba2a34c4cc6b94e5a4a89390a73245f5591722c41e4931762667d8af23e59821640932216998ab8bb12e41c428870ee20ca393a62c44820d3b17641c4d94729c42c4d8bb23c458be921146414d70bb08b2e44b1474dc35c5999217610a224a68991021cc4a90725e9988354c2ec458b5099116448732bcef))
(br 92
(k 0 0 0x0)
(br 78
(k 5 14 0x2667782996643c8094116b10624cd70cb2fc2ec6b8930e6a986591641c9788c96a1968b8fb)
(br 100
(k 8 26 0x4c4a492b20e51c919172264bc8c82ed0b20a4bc8c84b51717e588911051ac839961626b88b90b06b35d154dc43d3913947c2042aab486b22a4bc8c9052fe544cb2721dc2d8b09f61f65d8ef10653851a020d72ae4bc838ef4dc42ca71cc0b132c8a8ae4041993511235c9192f1de2b4af1052cc29c6b8fb47435c9308b1b4588459223ecd708149cc185b26629c35c530735ac4dcba9461ae8391510b1f62852321e09b494538830e67785fb5a1766348096324e4b4539150b643cab93345c1b45d9175641cc5d9152bc89877a5ea985651d10b2fc2ea8588910e8b897a8244c44c530a722695826a0a49426224c472722d28788a9792ba17d4328215a928d710b28441455ca711250c8392f10e3593611241c8f88727644c97a4e13324c4b0568a6224a3053941474829793ecc7)
(k 9 36 0x4144d40e4cb15e29c2b865a461527d93b4dc1ac5d12620c458ad16a4c44b89914e24448c8b45c4dd270a75449d88b90f42c5186b09741c26e8ba8247c4983c91531c29c83091a2e4941a43921624c208919225442591213328e1228a8b124e8b88b21628c9195154c23c42cc722a544870cb4e4414259de1de45caf0a88a741441865a2e22c919394d40710ca8b8450d6638b514e2bc9c95113222c9d9231462ed012f449cb305e9233ec42c3ed5920a41ccb0495372c4ef0692642f8af1663a842ccb05b45c2789706e20c498b51163ec5190210b0f25889312313220442d4111624c8f09b59442ca184990211e1629ba8e47d0504791727663c3595b25a22ea39622cc4585d1264d48f95553442c4498e16242d012d62d2838808a95842f46392120a5849896b0511e49509328c9c9ae10210b2a64eca490235c9aa6e2ea919012425ac2b89320e5f88b9530ac93649c4dd0b2462d4599391323bc518af2f47da5e2162ec9a9372c22d48087534c4ac4646b11932c9384a9364948f90b12528c29c3c96a0727d84989620428d7d1a622c4c8b31762fd1d01e4c711e414498af22e1365388b0a73ec5897a4fc4c88124604789b23e60caf84da46a98c72c215c35a164148b8751172421ac932561627d8d304b22c519ae22e47c8584e4c70d45788124612c3b8991463ed2f20e216778bf0ef2cc73)))))))
(br 73
(br 113
(k 9 30 0x2d42d4a785eb0e1c44049a83f42c3255d0ee14e5fa5e18ea08578a617c16ca3a7e17a2d4464c72168f816aa3a3a2fc3b8a913619c8314722c51c3889b1524ec9a85b2421dc649620fa29c8f11f0af4bcd512f11947c50caf14623c5489b2764c826c5097a1dc9f8a734c7d8a6843a16135152a587112208e4d8a596a08e1b99f09e34c2d94d27647c958134711a62423c89c91e26aaa88a8c617a4d89d93547448418d016545554d01f08f26a2388f9a664cbe9152625751b31c898a091b23e8584553126a4e4e189aa5a264c68d32a25248091d226338539f697853a7e768354bf26a286588871da5345192b2422bc354648ed47c9702d51f2864fc4b890916a39131a656c1d91b2ba2649a8a71da16c7d89b16623e4b44c8ad16259cbb8b31064544d85f27e25d0b0a94ec519c226a1467694312231c2e48731e284588574742f87719223a538670a726429c8f9433b469ad623a5acbf15316c4749b0a19da26c5fca1a961365e9471621dc26ca7262978245471c234c518b31da1dc979aa1da28ea199317a29cbf8d513619d7b051ccb9b1346654589132ee354bf91653c76a3a1dc338c70ed16ca5ab634e9582652f3ec59c9f96b2f653c8f91926251ca58e123c29a768166b3a5a2fc8f919262a185252d4bca385f29e264458588979924647094e1c26aa1608ead25350b10e4f4588d522a384519132423ec244af25d0f04d54f29c63870a3607925d3f1621433b48d97e2828f87088b43c50d2f0a097e17c599190e620c3387905f992538e116b25c3845d0c925443c8f12f21c21c5a45b1061cc5396246d0b04bca743c4bc878879c2324c71322c49b04898e13c3b94153411e6394121e50c4d88790b2364d4a0a5e1069f88b23e2ccbd09fac22f4ae9691624843894d22a50ca091b3ed17)
(br 107
(k 9 27 0x2021529891945c829511174549585783a98e8e84cc8f256a18578538a131d1f0c743c54c9188141c4fc23a40a1e18d2a63aa2e27ea392d1124ac8f85acc753431c7311723e60c9f97517e4ed0110123e518809412a68381f95348c14eb5a2a64839839a0e14ca188f0bb43c5196205789711ea190510247c47d072f4519792921a5211530c74cca391f0764ac5d9a731622c7d89924623d39105274454bb43d2112a5d4a5847a7a45499a86286588770bb0dc23d4d11528c42c8b89b1cc2325da3e17628c3b9190bc26c6715f2cc43c9714e10726c698a31662ec8a90b22e29c3f13d08f13a9694717b22e59c20d0f4c457c204794cc4545d08f2d24a8919460be9a8ba93f1754c50523ab08358b123243c5e8912560dc2991f11629c5d91528e57814e47aa69c85391f22e4ac3e88b85343c58490a7621e29d0b04ed3929c8f10f2ce4148c93b11e42d4d31ce10bf21e26a8c93908cb6a2049c99f2929997510f07290806a5a08b53c909354ac4ad0701f44d95e524838974cc6385b21623c45a8e08146490af20bb4cd1f03ea424b428d391754ad2310b41428c9092b2760892c4578a31512ec4b93b1f44ec90872266b493d25a22c82a821894d47094916225c85885ad22d69689b0974cc40845a8e1662c5412644d4a093327e2465f8858648e28f905116ae85894914617ca893b2565044090f1532462fc389492d24b44050b10e9a84da0a22c9109ca7612d23d233ecd5)
(br 100
(k 8 20 0x8ea8e2fd332365744ccd51364149d92f07d152858aca8e4051d2562029691b2ba42c5f882a5e23a8394e15e2fca787d20e0fa899195d442c50d332764bd1507d5045d454c85ad24ec0d5151152241f41b8bd11229c1f15e29e11d1b115141236b48768b81f42850120a4e431a6a134709192ca1424d8ba95e2a42fd1512c47c4bc548579c24048c94e50caf94110e44ca310f097a765385315947c2589b07508943caf153276a789790a23e3884549b0b247c26caf2a452c8309d8af1362a47922a8b84d90e12f4e505023a2e4bcb30af10729c5197e768fb)
(br 89
(k 7 30 0xa90d223c5fd3913a768b51422542e8771221f44544bc6926c4848112f1e43a87692b22a474b491f16a43d0b09e8d220c3e9691222bca793923e988b90ed504c710f0b915297917286545050c70e49f86391f15e4fc9c94d1aa42c22d1b384405192462c44c8bd)
(br 87
(k 8 28 0x891528b93f29a47c478a9a1e5048295126625caf93917219c15c1d426d6b2aa4f48f94e7097d09b12c47d0517e8e8d129e41c1f470a8223e1f4384a74d41d8af8e120a8d83e8754bc47c1d487835a6a8384d97e17eaf84dab616b4bc4da8614e47c9794b15c4bd7d06b136908979711c215d1b12f53ced0a591b2664d42ba3e1146886720a2a453850d5343c1d9131134bc5f86628609626c1d11b1d45f9052265048f83345c51c8d8259520e24d87d35438459cd525e17a2390721e9598e11723d2304797a3b4a993f2a217c5689708992f31cb186715a4049591912e4fc6b23622c918e60ba58899)
(br 88
(k 2 1 0x8b921)
(br 81
(k 7 23 0x242a18530d6318bf1aa4548f8448e220247c4790f42c3b44b1411644d43920a26a18cb4915202504299052a60e48588f2f45746a9334640c63a8552e41cc7695221e0bc3593d2161642391b0a623c41c4b0e60fce114307647c9589721c0fa838bd0d54bd1331c4c923)
(br 95
(k 6 28 0x21e5a91731c2787503c9a65394109b4e489869a9e18e8f93f09b41c3e86390f25ca8890a6a1c46a9da2441c89523220a3b49891523a47c858b90ee25cbb1612b48d899)
(k 9 33 0x9ca2a25a85a1e4d42b64aca19c246489a9e27442d0123614e22850c4e9c28f823ce141c29c47c859c24ac9a87e27243d4d11925646c39a0a0e142c8292d09b4ac909353161cc9d94f22641c8fa6609e2d48c8a709b384478450b21a44e8fa08c96a4e43b9690e21d4950d22249a93b20a25c5c94f136a082589a8892324e47d27a5044d90b3541f42f53509e23c8297923e0fa59c878754042f54313a1c4859412922e52f04d88f2029791f34415223c23a5e5f42788fad22443e80cd3508f2a441ce129c13d7f08f23e0cc4887d57c2a44b08f27441c1a49d2e40f29788729a4048e85d20a0794bc4f05b64c9088326c102428a71120c62e82a97a106258958a722a1742785497a4d8409222e23e84d84da5e5344094f2765a87092e12f4849693a1c25ca1e0c7a0e5391f1354bc2e43f11e57ca187109621c753b45d85f27e2649182785396743c9594329a50414ea9a3e4046a853a3611f13a708d54d429d230cda3e1ac8787d1f659d532c250c9591b2d67089d05e13aaf88fa461148084849596b21cd511e4b447d4108fa3a43c8da2a2aa4d45f41c47c29c83a9e4ec9708aa3a27283a5e11d41cbb12104b27a4c48d86d23a2f4568a10be65ca797f132978b38ae20cad8479f60994bcaf98b282534a189d21e8f89789b10e5a47d85f1322844bc8f28262c5d8ad19c31cd514323e9f887a4623e4b9da12b3b47095b2a65fc4c8b92c246c5844ad2f29c29d3f15b53c29d8b0bd20c47c8d88317c6aa166984ec5095b13613cc704d98e7689715a13b1c28393123253847a1613b2a62e29891d25ea193525a29d0f0ed2024749688726a43d4d0c741413529c979190bd404af876a1e44c0ecb50ea12c5098e25e3b50b14f415610c716a29c9a8a125e2b4b904394112e7093a0c723c4d89714e4d51b08f4fc1426388597a59c459192868f8770be26517)))))))))
(br 67
(br 112
(br 139
(k 8 29 0x27e6ba96488b5ad22d56110b22a8d8538ea04dac227ace09e4189fabe14e2192706e17633847a862e46a847aae11e4dc8991b28659caf91d1cc2ec970d717625cb309717c236a38479362cc49d0b0e616cad8cb31c27452ca710b31d2f0890b2a3650c2ed6112e2548a8c732c5a8a72bc1ae9f89f92e2bc5c8b12164582ccc72ce22c9690b1aa8f8858d725a26eada1e1614b443d2f18f4542ed3d053976a787314356c45890a3625e9a887a3a0a74dccb2822cc2cc6391516226c8e8bb14f13c970c714e8c822cbb47ce30b49964dc4d91d10657c4b8af11e47d07)
(br 133
(k 7 30 0x9782394730e54ca1a1e49c419c61a6488ad2564645a89929622d2d0d34744bc9728218e9e9051962cc43c488d309b4ac5992324e32c5691d1062655f095a1ea78639412328f823d0f2ec2468793728e25a2651f16b504544810b4a6e5d49691e14e282caa2a6b85250f2ea3548e94d2364ac65a7e1492321368798e2444c88311646c4b91f2462cc4b4ad0e318c4ad0512d09b23cb5845a0a454d712325e4aca71154fcef)
(br 145
(k 7 24 0x11e538b10d71dcd588310f28c51c9b89e14644851cd754c29d2b14756c13d23ca09ae53457d371925d92f1161a62749aa0e2c27689b95e116398839721b126e6584f4cb41d270a725641c4489d29a4bc5c8ed116778778938459de26d612562ecab8d71625984f4b10af3b493893a8e41c28c9d0d734c35cbb46c35d1f)
(k 9 31 0x958cb26e354398b31212bc49d1b0ad25c1f4598a193719253c959da63831c9b0ee0d69592712e2bd0f0992422745a8ad0ee1f4a992714e6acef08a94e46ca089d0fa43c5a9461965882924d94f26e1d426ca489ba1ea58af1964f4ed14b5748d8b28ac8fa4e49ea560a3454ab93219646c449222425680da1e499256254af47410f12c639da4ac3b91d29e2e49e8452a62883b4c732421ec592127a474c199b2d62bc5988f196538908a8a369384c8911921923e94927a49c95a8218e2a65190f1324751338c2442444e8a929e254e31322d4a890714e2b49585b19254d1f05a88794312c5e8894bced11511ea081a992254c711349c4bd3d16523a52cad91325606c9384b12eaf87687e11ea787527e0ae5d84da0e1762d4d70d72645684888c91e11e6b92b15b49ca78479060bca708f2c429c4bd0728611e6b99616244c5d90f24e46c4750713c2364dc939133b49f89915a41c5d89f89935c978a717c52c6385041325e768c908e77832c479da2a43b8ef16a2b44a92b11b22458876a6e15c5c953176196538d52bc31c769391aa2c45792f2362b44b9070a916a6b89926e29d1f0a9a1e32c2f8d710713c6a89b23e2bc354ef1624583b4b5a1e32ca593d23a25c9394f17614b29c9784b13650c358ac98e25d5509d24e2545389b1a619c659160ed484979de306244ab8cb1a623a638b209b48443cbb196584a994b23c5ac63a561de4bc4b8c750423ca193712e49cab98d46c89831c589da114d08a69061728ea3e1de29d19032a979a644cab8b12a48f8ef0ee54c8c91d1165044d4bd17629c658fa1213bc63aba23a32c8c9751621e44187d13a2a44795d136152539131a65649938d47))))
(br 106
(k 9 29 0x26cb110b2ccb59410be31cd71a22e4a993724e24a504828d1274106809491524fc5c9411628b8278e60a935ca312b1667685186ba8e3b42390f0e620c5991e1a249c2391911228c7688f0c71c49ca3e21e4584e8b11212a44d85d07d28cbb04e8aa14c858631a222c4a8c913249c3889b2b20ae769391725f8a38bf0b612c2e88103b485a7612c479012fc928432cc488890ed31c5e8b908598e5085f93226cd30699da47c5c88094643c859251322c52f14717645c479532d65645f88119217e8f8b91522924e92f1a23b5070ed2bc2cc5c92d12a2329a94120a1629e8c70b3484548a12a626c4f49d0c91669782ea8e13a4489092b47c31c8594613a2843a9a609b15c8c8d720a2f44895112a54c3a8a1146495390bf141224419a20ea0fa5895e77852412aa18770991f4b11725f87117a132578a108b90f25e53c55132254bd96624e4796d10f2a40fa578631769c846caf176224a98578fa22d510485572d2564cc96d2825f92b23a4e49b9512f22bd1903895e4651f12f13b3b4ef05343c1f8672361549594b06623caf07d20c8f8578964dc4491705f16c5084593a2644d4ef2764bd470b925e132878a11524aca389142c3bc978ed11e2ec8794734c4bc9b12122620caa91d21e4e4939012a62164789710f4649d8a911626c648bb28ce3)
(br 100
(k 9 26 0x2ce8392721e23aa39131164dc8b9da18e5f86396622e4dd150a32d26b8768cb22e18e97897a6a45428d3740451cb491320e4fc3993717e1dc4c88b14e26e658d612f31c40854a8eac83b49ba5e405510c7464584b491712731d4106ba4622ea397d1da16c8796214b51c9c8bf2a2464409950ee49c588a71164dc978a32468f8a094716226c878490d21dc8c8732d25446392f3bc26e768c723e45c25e65a8e8284fd1b20a4bc7686b96649c31cef1154643bc730c75043b482a6e9d8a390120a5048c82ba4628cbb13f1de43c2f91f22e2fc8a81b86b20a4ecc709b4bc5daa624e46d172365d4ab9250be5ecb6a924ac5254322a4e4a889b14614652c1ccbf4bc9b82f47d29214c5198e26a474711150a64d42f87d13228c4d951504454a91de14e2ba4551710f60cba94b27644c19650d172fc259411de31a43d2f0972c41c423946768519171394751f11f16646c2988b0664dcc785f09e3bca389b19628c5390f464e3)
(br 94
(k 9 26 0xc74e4828b317635ca992520e16a2651d11b29c31c812fa14331d17063a8e46c978a71162cc5da3e2c4264b4a1625e28c9a96924e42c57a6e11b35d51082a721e44c91307545c9390723a1ae538b4a162bca8ac29c8a70aa31c475272b228eba89b1a62a42bca894f5a44bd3b31a18eae93724a23c8b84bd39454859c608f15e9c8879ae9188b91b17d23ca18b311726c93845a0a28c6582cca74bc43d3910f57c43c9710f11e8386ba461c66982a4e313628c3590516a638598e347ce321e5848999b2be20c9b9770d650ca091f11e0692a44d89719628cc71352cc1c4bb05da1e6988796248ced0a393523a7188b2bd2113922a4949793d16a1d42d50b16227259876aa254c518af0ed29c4f51b11f282919de27e53c77885aa645c95885a6e2249c8af97628e484a08812725648f91e1ae2050f15347493825d0b34c22e51c77a1e718459272bc46c938e32166582d50b31c5449292345426a7191f0e33bc639468c84784b11921691827a4e38c5186ba1e2465989190b2ec26e6b923242454938ba26e43ca9a6a13728e5acd727649c2793523a1cc5991b57c26aa792e27e8388789910f13cd310f29e1a4b88450a61f48e92b0d6638718c720e48c45ca94bc53c8788f19628c5d93b0c641c699235649c8979170a7952296978b531c4c86394614658887a1611eaf88b051a5e65847a76272918a792e12e5991309394e5d8858a11324ec9185734c49d3f20e768a98a71462cc9b90725e2ec8da3e24e4ac8c94b21e31c4b8b52be20c5d92322e57a0226e2ec34d071de54cd1)
(k 9 34 0x2769c8b306943c95853a924944594d2be1669188786326c34d0522625c8f8af14615e659071371c629c3597e1c68a84ed395645843bc454e326a29c4892706728c53d374e52f17717e4e84f4e345c43ca695d22e47d0b1391a620cb89992b25841392bce318c2490b13647c508731662d454a3a2040962ccb4833a6e1ccd31422bc4048a99628c4091d344574b4afa02864dc4a9c6b48a343c46d4f2be32c93893a824fc38d1f1192050b0bb13643c65a8e2bc83850443ce32368592320e7788ca2a24a07907422a161f4cc97112a2749a849292a88a39372824148391b15e05fa826ad0b20e2bc8099649c3b92345c35c47d1713a90842ccb14138d2f08d92132c8791f089504408cd9711023bcbf051d492022bc9588317625e2250f4844bd1b12f47ca681f4a712123c4b91f45c43c8f8711de5a48b06321e858958bf504e30e3264274484a71462fc8a84fc9d5249e9521c6524a09667685041d43e97e404979c641c578d716a2a482a3a5885f8a094726a5ac5390535cc695914d4042d62a4af89b27e85a3a0e316ca392343c3992114114e49c9092320251828d052ec8392f15ea985785f9c62244789714e28c1c8779360965a8832165c8c7)))))
(br 133
(br 49
(br 94
(k 8 21 0x1253bd272d22627798e2643bd1903598e8a92308c98e4bc8e915192af8b492529a2d28ca1e13138c791372be11e8789912753c779461421f4548b112a4049f8a325e264730cb19246551073344136638a3192265410a71de54ca195f1aa5dc830cb34c43c6991618e4bc1b86b0ea12c9395b14e1e49f8ef29e4ac4c88b1064b84b8d31aa5d8988478ef2248292510247450499246132878988f245415126c244832c42c4bb18e8c826e4da3220c4c9532d631cb08a116b4043c8bb57c2364f49a96254853ca7324d7)
(k 9 34 0x638a320431c971724cc958ad10f4b5612fa4548c9531462e4244c72562b49980bd0f47420449d0f0b67187189922411e408cb5d443c8329ce10a73448095f2821cc05f11e54ca73841327089e254ce89d20a344569191065042c93128612e6384a8992d45c8a145c28e264e3172284b18ad2464ac9293520a464ef0809466a83c8d322c0c743c7793f22e2744b863952152718b51727088315a4ac808672be48c938a11aa4d86a8a716a2e48a93515a414989412a2464bf1792625444494913120a4a8b5232284809352822fcd71760339ae6a94d25e0f24dccb0979c64749f824ad62025a4b5a1e292418810e349c8c8d729c14e23ce3246254768811aa5489b87191e5a8538409ae3582fccb1de4e8478494d71c616c4f12563caf94704f17e2749f87e1c63594d2d6a9835c4194b29d1b0bf07d0b526c3c9ae218494812d6404a68d51c22448d88f09a9066b9470bf3b42366b8b512c5049d25e4b84b8d72be2746a9531cc21e474bf122404b48e10e612c2fc972462361394722c1c22fca094729a50ca790f0d50fc9d86b14e6b93f25e1cc4ea660a604946cef28e45c6586713a5d89b94658822cbf0ae35449c19cb10da1c42c86b07e2b4428890938f26385395214e4a8d50e150c509c61c63982f842a1e48c44925042abe568670e63548d8950bf06a778a11624fc9b0a10e322a504bf26426c224812361d4204b128620c17e4d9aa136398c735c2fcbb161009e33a9e565611312fc1a88924a1f4a393f29c359430bf20c2f86ba36146398bb32cc9))
(br 37
(k 9 24 0x23c25c38c23cef204e10e335412e21e45c752cd3b0e347cb19770cb1aa64838c4b9aa146648710d223c6585994145c324a908b2b45a97e0c925c768b092f2ea2d49e95729a384e30cb46c2651f09697e6aa4e21ea3845c6a94724e43ced09938c3589d26c23c6a8e3196404a38658a945c4497a0990d25f9a611522e2924c4ed0a35748288ba325d45f902494a08ad07509717e5191709b1a41ac4d9521b417c4b91f2b41f45b0599223385ac3a8d62a4850910ed28c7332452c6a9421aa4cc1ac989da478b511916a20a5487688a8cb24e34c6b204204b4aba40447c778ea5e81348f88f3849d081344c700f24797a28cef24e27445847a2e34cbb0ef0bf22c70889132338b509e2ce51833aae26c19c471de61cc79c60bf0fa55ca585b1525d4e316a104998cb4bc355770b325c49d1b11b57ca385f9761ccb10a913d2642b823c6b2049a8709661362ccc90c92b41323588f1165750512522e0fc2988b0ae13c8f8bd15a3a8a107927a8085241e4e10be4f4808bd0e2224750ba134478c70fa26c549aa15217a6a97612e4146a93a13a324638d30ae2d45489b1761acbf05491b0b53bc4d92e57c2389d0432fc5981749b2625041f8ce21e11e2997617e2d847d1b1cc274cb2c4d7)
(k 9 28 0x5992d29c8f85f29a4d4459171aa2d26b93226c574a30b4933354bf0969c248c35cd55d448c708d732c4f453a0a161264ef0e131c92896a2a5449880fa5484a9ae1a4ae8989514144c8cba3a224544b90916b438c519051662e49eab22a243d4906b0e62d44189910f23c4e8a309924443cef1662a28ea5a13649c4891d0e33bd3f3845f90222e35d411761465dc1e4b30461c63385b0c71cc25d4f07d1661cccb0372fc17c7110614e4585f8e617c4d9051c249c65a5e22c49ca788b12e8b88babe1068f831d2d43c32c60d311c2a885185f8eaa09020ea0f241426c9529cd7045afe54c4d8bf28225cb49de214134369520f249c4489125e31c1d4b32a62fca08d20ea1aca10bf0b325e5388112a54c9395f20a9f83852d08a90298a9239a9661c4b91d2ca5f4ab98e664a8817ca332c32d7507094e25cba97d2ca475270a891f21e76abe25e4dc9f88b22e49d41063a5ab489389b112348539421c65d4a88854041c25396b29e664a096912e5f4ba9de0ed4c5050cb10622c8297517e6b8ba0e340438d3509713538c25c5486d0ce5f88b13626e6b81a9aa1aea984f1c24fd490ed25e0e44a90517e4d4ef16b504509322a61163a97664834c779322d45089514622c5994d09b31c5d905262544a09a20c94048a95110f1271c620ca195329628643cc732431d1f1662ec698649ae4fc2a4a993d22a778649434142048f08a902cca62197404891a212e2cd41028cc91525d452d474c421e4fc70a7a2e9051a62866382eaa21ae8f86ba822faa68a39312c28e88d9de0ea505250509de6848796511628c698cb1ae2a4a88894d468ad214e5d4a08ef264bd)))
(br 139
(br 49
(k 9 31 0x2c4e329a5842793d2020794148790116a19c568a92c220c2f8a12666b83989113b2c44c8a92f64d4ad84bc992d2484ba84495a2d2878a928e65899899162338d11674644bd0109941432c4785f08f3b4a59531724ed6b08eac243cd70ed20c4845889d26e2e4809160ed484689194944c490a365384c8a712a242564810cb4043a9331361dc418d10755845c9192825f827a658ed266474e141c20c6b9761271522441988d9c2274a593733657cb12c22e44c8d12324bca0858a02414970990b11ae196a4859384bb870a3a5048c98d0cb5d45d5050ed5f43b4bf0cb1dab08828bb14e41c25aa626e999011725781ae26cb102aa484191246415e174d71360550111623c2585f90217e4b89a9da17e4e85d952284204b90bb3ecd50264a721e204e11122e42c5211a2524a1901282242578bb1ae57d1504745d0f22e48984da0a4cc4e902504af91516a404568a115e2fcc708b26e9385f2321a47097b3322b4e30722144942d91226422c730bf0bf5849b03f14e5d82d90f1dca18b3a0e2ee57871a2a12538c3992209532c9388928e265412662840e6588810ee29cb08831166b85acbf2b20ce929432ea14e2e89512246c509130be4b88093317623653aa60bf26c4b8ed0912ecd510f10f35cfb1130972fc26c5f94e284828af31cc9)
(br 112
(k 8 28 0x50c5384f21eaa9ad06e50c8d99609b23656cc72cc2f4af12a18e13d112594cb1cc8a8f226e3b93f22614e15e7691e1da2245387722623c8308347c3b453a761322ccfb13d22c116828410e626c898639664e88d88f27a5d8578a90af50c9d8b312e588b49aa07e24e47825455d3123c2550f03f26c1d45f0e65384fc9750c2ec969aa27e8d84d81992743ccb2260a989155cac8a49022544494e324a18539760e65a8d523614e5c89e13f55c2f9130e64ec6a8b32363b88798e2aa14e598a913223ca093113643c24464aa64d48da5e1aa2645c89647ce31470cb29c4d84187e1dc8f93f16223c45a0e0ea2742362bd2125a2d2989352665044ed751665884eac2099254a709d2044d5071a91628a8c910747cd7)
(k 9 27 0x7693112e2748088126e2a4ac825c6b88303329c3b4c72a4306348b11da25e0d863ab24d8b485398ea981a4d716a29c3aac21646b9763b4638890ea2d44f49894d2ba1d43396225c4a8911e418e5488323e404aea6a04912a4053516235c4d8aa1625785d84489f9764d8cb3ec24254853cc71962ec1e4a391eb48b49da1ae5884496120431c4f51b3ed2708d8aa5997a196204d11611da4c85d82049a9ae5891f18e2754115315231cb0a921da5f808e14e7d97a1c52728647c2f85d85d8b109b29c458991125e890a924b42fa1e24e4b85883484858d07a4050f27e0f28a97a1cc4052f29a25c8f85f226524968952a443c458950e219c2c49723e17ca492d4d4264bf0ee504e317211b524be8810a4ad250c5498d21e45426c772f67191f0722842bc710b12366b8a08e33ec12d3b47d941106a494723e1335251515e2f4c70ad9da634938d728e44c4a8710ac8ea5d905072b0853c579432c450d5925e1365f89787531c14e5541c8da976c1a6a0e32c4a908b47c25c50d3723631c3aa2a988988a69625c49f9591495545655f2ba262a19990954544c4b497a22a4c8978ea15e49d610e34d450d37404c903a93a166648809422bc1e4598af0d73244188b12e588891211125e8246a09362844e9352645c82ccb109549c258830ee22c4d8bd0724b450845a1e7186b8588ca55ccc89912e242638d12a4d5)))
(k 9 25 0x12d2044090f2426593949c4492b0b11929b9530e62e44bc9d1374544f4768af28220cca93b2be23d071612fc24e43c5f9968089126c4590509622a648539021122c90f13a1cc418670659da16c4184b21e41c8f2a62e45093224e10732d1b28212720265ac243cad91516220c399532f432c4dcaf1364748d9531722744f5050e620c5f9011dc9982b84894714e0ec409624ec9585b06495e4597725e26e348bd0a995e3984090614e69848972274449de0b9142768810ee1da518832664645489b1922f420cb12ee594449013542fc5390f1aa5d84fc4787327626c6494e7d81623e86d2b62b45784d8492d4878a72c270826ce1204454c90a734c3bc8795f2723ec3e9460b13849a925232324a09322fc4e5050708fa5d8648579462fc4790f404276809612324e4a092b0b611443cbb15223c3bc9b11d11e7d85317e494d509b0ba95e3bc3996b1464ec8784b2c43a8772c21de2bc9294e12526c8f07d20e5d8fb4ccd7)))))))))
(br 84
(br 144
(br 121
(br 118
(k 8 31 0x8b23c0ef27d37494ac89bac25148089314a4784da5e52c1cd5b0e13445684f97a6995708b1fc4b4b105b47c27d170bb46c518939b625c1de46c319a61ccaf0bd13e28c5892722e4081de4f83e9c236cbb2742d423cbb17a45cab14313647c578ef13e6a824c5596a49d2b070a2e29cb315716113550c928abac648c9d1176ac0e68b88613558492b0e11e22e2197a22e26caf11713947cab12f2be54c8f99734c05754cd314365c125010fe2b24e880aae1e49989ca3e2c6558ada762765a9234dc64cbb935106254a58af2762952d06b08e52c5d93b14626c5787d29cbf)
(br 128
(k 7 20 0x530b0b122fc2ad3526e46caa9392f45acd30491562f4459961165284e9662c22fc9c96a1716242f5752c4bc82bc96a6a2c5330a9a2e22e8d93b28635c999274752f27652cad9432be17e5a91f15634c36d3728e2bc9988399617a938b30c397a6b88d8bf14a28eb593128a24d173e42acd1)
(br 138
(k 7 30 0x47c5ea4a8b939266ac8a728a21c4689324651c2f4493262d48e93b0bd43c23c6dafa162778b30d21561625799615e1452f45797d1de2c65d8cb1075844288f8ca2cd590732342fd1d0b124c7905e97e4085891d35c564298aca4a5149d05794e4745a8ef1661a44e8bb2e44744988913a514be85390251cd304092334c9592f23e2fa6d8ef1391f4599170baa2e658ab0cb4cc51843cbb2144e4d71334ece1)
(k 9 36 0x9b8872725c4b08a51262f50f047a1e5a93b2ee5e4b58770d11aa8387f23658c4d4af2ae5d85d95620e14e5784b1561362bcc785794e4799614e4b8438b995e6d8658839762bd5f10715ebf8589310ee354468d114a5eca494310e0fe4d89313a46c558af4bc274588baa8a1aab08b50bb54c5c8d310e2ad2712f15e958b18698cb28e58c6889d0d321c408b11aa12c39a1e28cbf91b08b90f2ec5395e1964bab61172f45a8bc9624b49a8d3126274438a51aa6b8514b097120aa38ad12e21c4f8a7146204918af24a3548e92f1ae778274354b113e49cc98f932c448932c225cab95326e13a159292588ad24a9b9391264ec24d610d754c2bd2d0af2ad750cb2724eca185b2ae54c9b8a712d2acbb14b2865dc9d93909d62c6a8892922c4ab9534bc45cd11de12d32c5d96a1765c84dccb09f274354539232c254caf1260fe5a84fa0e20e5584e9a228c35d2d1723bdab4cc316156ac8b6a6e2a68e8d74cc9d90f04e9765c899aae176b09891615c47c858a8a13a8d89b8a534c139494a514e2046d8c22764cd3517a5f88b8bf14e5986855517617e26e50c9c96318d1fc998d52f459823cbd0724e4ab976268d0ada6145550506d4d4185451751e414a3558d4b44152518d34c4e4b515346c564d11251572ec27ca71c234ca385c90215e498929ae1426888b0932b42ec68966272184b50539a62fc2fcf90bb294498d70d33546889abc8514d10195532364dd2511a5f8e121e12d50cf90d151c49505047aea21ea297a26e5185f9ae1766a96217634434ca70d336c2587310e25c34c6d95e1a68d84b8a74bc414ef0db2d42bc559f21472f44d51735c890399b651c414d30d3384b585d9560b44985d94a17e414b11432bc26a294bf45c1cd331ae3545986a88d1476b4d12751f))))
(br 106
(k 9 33 0x2bc36c68868b066bc32d2506328c9d92f15625cab96221c4946898e27c568299661ae20c8292f21e2b44f92d0ab8d131c9d47c1ae464b12f41a29ea5625636c4f8ab142164568b30ca35c8b11f16248cad88b10235c3452b3bc45cb908b34c45c25a8b85313d2f4c72f24ec6888b16248c48caf21e4ac0c611ec18a518e8b92b11741cab8bd2f217c3f9961472362f4a2961292275170be23c5189a9230525e49e9492c4116c190e4ac27692aae14cd70638b220e479560b113aa397917236c9f1352ae4e42acf91c20ca35d1717a4ad1f14708f2ac5791f34cbb0b903b91645cb38a117a28e4789ba0a87858ab23e4598b58aba4a97834c9f2042bd2711725c9d8479562ae6d85d8b912e15e6d85321e46c95a3e3bce302f4af38c478ab1a6116838459b62cc2ecd706531c978c4a3e4986d88284184f4bd35d7515a27cc692b24c5592522e13e7187186122e41c1c9720e124c9b90722e35d2d09e97a5888b8828e327c5e9070b11665589718e65827c5692f2ae2cc8bb06196344611561a2419af1c620a9593a22e28e524b09252e62b44e9ae4ac718aa95947c36cd1183156838372ae31cbb0c72562e48f8b12ae38cef4cc0af20d0f0a622c568db13e1c4b391b13655c598a312e2ac9987f1264bc8f917184c19331832ec9293d14f5e42d95b08f47c5190f26a47423e568b210e4185d92a11e9784d9de1a6b38699660ef306478b326e56c99a7613e20c27d170e41643888312a2b8c18c612a2ccab12f13923c4d926638479171564bc2bd2727625c7789310220c8f9c627621eb391f1c63bc91a5610e508958b315654cab92f0c72344991f0c62bc8b9231b668827c8f2c4ed)
(br 101
(k 9 28 0x53c8794720e4747c91b2c228e1625788126e15e4953d20e4cc6396112e12543ce3058a1e5382c4f91026b85d88294517e4f4b11c617c568568a708f15e29c2bcbb20e2485894a102429c231a2e18e23a538e31232fc4b88788b9ae25c8e90718ea38b08fe34c9997a11e047962a38c697835cbd0852bc2f445c638b117e41cb093915a4947d91a318d323a8a85e84512e1b45a8a72d623c459230ca7c99d1628b92d2924d42f4e311a18e428ad272274b094540429c29c63a0a4b49189b9f22f49c8ab89b89d45ccd98f0f941c3847cad62b6bc89ba464e44797625a5d4528b10e24dcbc9230bb0a731c514b13e458c638b1a6e515050a726e5145e95aa388285ea4e12c578a50be4e4a79170e23ec51cb124a9787c97926a2056103ca2e22c219631a622e25ac394f11a1763b92f072a388b89b4cc4bc588971f2bc88b8c725e4d4b087124a4e83b9332bc56c9797e7181f4e113a524919251624dcb09450a63ec69963454454448e14742bc9892b23a4e46992d26a48ca29832be2f44d4698b129c45a024f8638639f22fc2251712738c45c7c95e2927d8d312b2748a87d88f38422a5795924a1c45288d20245c638bf344ab058a4e23c2c25391b23a2945a8fb24a17cd70c7414ac853ca745c31d2d2be14e978828b14cc4f458927266414af8a55e429c4f8ad2be8389985688345cbf09f2ac0ca22c999622ac639612721b44285915a234af05f9620fa8b8d11574cc5385915a24a8285f91628eac870a5e4e845cb127227c9791d18e2fa9b9250be8a85696107d08eae28b8bea5e8d9070a50fe4ccb88af13a4b43198e17c584f90b15144f85885f1f241c6395611a68a0215a25e1fc5593e25e5f9153064f4808b511620a3851711710131cbd0af1171c4b10972b213ea390617a45d2738cdb)
(br 86
(br 109
(k 8 27 0x17210e29c97840ae24ec5a86115f26e47c21d7115e7689a97134c49c928aab1a2ae9ba0a26e13a82a6610e8e8afa0e26a2024388b20a4748da2e0ed2344f88723e5c48090714e8a97e2249c9f62a69297109f4bc3196d06e234a383194e1f29d84496a1148b86108711a828829a628e55cb68a289d4d4a4847a76272828a38c613921d2714713646cd316120450d1705d51b234a708128e2664fa5e25e47c9c93322e929da2861aca3a3a10e4e4448a325e18499a0225e4748b93b454c70319727085c92626a38431d1d35c6ac7685f08f9f253c8b88d0873b51b1ae0da70892a5a11eb18468538da17c308712bc2fd1d26620e8a84186d0b64984191f24e699760ed4bc24a69a2a1a6c691d3063125d834a0222c4bc930712bc23d3303998e2fc9a8d715e28c458891268f847c6931a22c5788921c20ca98730611c4129330da4044591d1140e6c686124a4544b9330730c257806a0246834915464bd)
(k 9 31 0xbd22e11a2f48925a7084991f35c2253324a17a4e4bd224044450f246cc2871ada5a4e485ea626d4b097d24a4b4409f22d45988f97e17e45d0111712d27cc706b9c234c5d8639f2494228691662345fa6a1ae31c31c9f1662fc69a3a0a731cb68639122cc718931a62ed790148b5a3e5e93724e4942bd170af4cd050bd0538fb34c17a5389711e28ce32664990116631c5f8c204f9c63ec3495309f4bc829713e431d4724626c6989316614e5d93a2663ed1505b12f2f42bc1e4bd18c8e95310228c4d96308722c4e8b51a609624a50c8b9f607926c1363c8d64d41e45b1533ec26d170d320c1a49d09b1f60542093523a1cc4190e63869835a2e5f86394622e22e5f91617a234af27c2f4458a32e2204b18b51a62753b03193931c3988b1464ac538251612144e8812f22d46994546c17a4397612b31cb30bd28a7084f8b315e2ec9311b25e1a64fa467683c8c715e48c698e113e1c25a897a3e4cca38bb1ae2e4ef))
(br 81
(k 8 30 0x47c8093e3b48e9b51363167d97d2565849b87ca02276ad849a7aba849a1e1fc2f48b22a2c4918838c723e43ca71152d45f86d95608b47c9383e43ed2f27c1e85924e20c80aea2c45a89714e25e8783c97e21e9a8ab38c5d4458e13bc0fa4946d8ed08329c9598e2c44592316a1f25fa5a1c65989c83c9b641c438fb24a454918b316a2c4459ae24a1da6d8a726e3bc918e12ec1b6839131024049593723a53c21ca71de18e4989a91617a5886d96a1f25c8769a226a4bce111f41431cfb1662023e4e313535c35d3b2b61b635d231052fd1b)
(br 71
(k 9 30 0x13e4dc36cbb10e49c5655f0719f2a194b28a1b64dc27d453b51f29224e3ed8308fa0abc87ca662e211236d174f4176828b226e26682a7218345c63a1e12726e7693d23e698ef07190636c638828b13bc9b89f2669d82d4a71626b88b85f8db58c4b84bafa53c558b31722bc2c8d118e17e878d326e35c77939454ed27ce10ed18c2750510f15cb387706ac63a1e2d4ed21c3f846863a8653caa93124c1da69a4e25c43caf13329c2d4b906d93e2fd1f0873ec18e38d392cc2fd2304ed1526647c6d98e8b843ced23e59c578970fa4dca594f09f29cbd9230c72d449a8e13e558718c694743c3b4c71f647c998db15e5e845c6d8ab15e5f9621da14a1da7087f43c5397d1562c4829333443ec879252aa29c2fc639c615c558a39b617e3ed1f09f2e449d330fe25c578b33e43b436ca52e21e426c8b93e136438719621c65a84ccc724c38ca289316a29d3b15616a3b52d0ab2cc36cd12468084f87698e4945393313a4b44d8a516277a5e0bb3844588114ea79628b9872be25c2054306931c899b606d9768b8ae0422ed3709c97a46829cc724c35d790bd294558589f61765c88b9a22cc2ecd304ba2e234e310122e5f829e5ea029789e9de0d32bc12f404c1abe2ec11aa39064b418cd32e63ec92897a6e63831cdb1c238c3888115e2cc928b51564b82249c98e68868962272779da2ae10e978810ed2f4458fb1c62cc589251a22e4d08971de5545f8bb1568f8106768e120216a528bd0874dcc71162fc559230bd03ca022fcc72e68b8a7a4a3ecf913725e2fc8b91f4151b0ac9b622e2ecc7202176918709a617a6b89508b98e2d49688b0ae2ec6985d8b548c34cab2b216a4f9790fb36c40453a5e1b65c88b8870a736d4712a7c86b8db2d629c5a8ac91f45ca98e12924bcb10db3444944f51716a3449797e25e36c6b8b11a22fc69a2a18e1565ea663bd07)
(k 9 29 0x8da6a4e49180fe5e8b5342144308894744e88114a26a5897d0be176ac88ba2a11f4d52512e6d8af047cbd2b28b89f22a6385e89a98e2ad2f05ea3e17c3f89d22a48c2c92b21e4e42ed1d1ae4bcfb2663444744988aa5e69822c9197636c54c45cc717a46d1f08b2ac45c58cdb2464ac36d1d4f448cd30870872f431c52852a7a8ba021aea385a4d717a589f23bc36c5393715e4ac8d89320247447ced45cdb11a1fc5784b29e10e6891f2fa928a50ab4744997613920a6da4e1a2a392312d3e436cb508d9b69788ba1e1b67087696615609b08a4f88721e2bc53a4a4ac4f43989d22a468768d221e27c81117262554a50a51da43c95a7625e8e8958769564bc2ec5590e46440a8e1254dc9384fa5e4c48795528e47505043a56524989c209b11216c3193b3b48b8770e620cd791913e3843296d286564494a74b436c828b327a20ca39011124745312f1f21da2ed2d2624ac8293b24c16a0fe4749788912636ced0ca494688a746c14a808932aa4f4539f22a64ec9f1754cc8a876ab29c98e0db13e3e48b8bb25653c4188b956554c71263448791d246384979f60af83595621ced2b61cd1b1162bc829231152fc4f9473bc18e7c8b50db4749189f17e2cc499ae11f3844a87c94e2c65d8709f62ac31d1b25a21ca38a994722e4bc2753d22a404db0d722e458af90f48c0fe8e97e0d646c8e93d156404439472462ec5f95e34431cef41c85)))))))
(br 156
(br 121
(k 9 37 0x3bc464d705e8879f26587313224c4ccd71de1f2699791a225e6488c9532bc4bc8c97e1a623c509721ae32c6da3a24e35d1b29c558b316508b2469b95712553c9f891a0e4b45951d0b96842fd7912a21e61c968ef28c27c8f1aa2ac2ca9ba360578c25950549c414689122ca4144c52751c13e9388720e6d9761a21169b8bf1924bc3244915613f5952517228a1727087f0e6294558a2b521b6345590e14dc8789a97e1a69792512f3244d021c46877166458a31346b8c925e0e4931370a725e489a9262384599f225e36c344bb354122538b51315e45c8e124a3451b0c91c2354a105397e0ca29e8d95f0e62fcdb21e41c4794d1664746a8ef11b17e578388a32e443cd30e10bf46c5c91d32217e7c8d52ec610bd06a9b6488d111a4bc2f4a11ae44a3e1420b934c578db16b29e51c4f8af47c998ef0b535c5988799670841c4f9c2266498b319635c9d9712621fd1d0a746c558658bb1f429c6b9921920ca879320fe29c839912c2928a98ef09335d19171225150bf11b11b384d728655c54d0726217e48cf928a30e9b8d10f94cc4dd2d07d534958b593329e2bc9da322329a89b91b09b9f25f94d28e236b585f9ae3444bcb51668f8518bd0b34bd274042f4488a191a5c9232aa1f44d8931324b44fc8f1aa2ac29cb3344578ad8b93bca682fc733249985e86d9229a88391d1aa11e4743f9452a6534d11842f4244c968413e8e9632963bca28ab266ab883a5617e34c9589126a978c48d52ee534ab93525ec885788f1563557109192f26a5c9451a62f44bcd51928f8978879234953708f25a1768e8d349c1e449cdb51c36c29c9d9662ec36d271a68d8c891d25e47cd08d327617287a2a0e22e50510715e2ec47cbf25634c1993b2a649d0113b08a97a6d8ac97646ca589ba0e28c4a8879a2324778b3384ed)
(br 109
(br 131
(k 8 25 0xa70d09f246d1f2761c2a38cb17e5e45e8539921f24c82ac5f8a34744c94511e4bca99a211f47434d4715a23ed093b17615a5a89114a23a6888d1125c8b08d149403f9c222a5e1c28e8710b39924ecd115a51c474fb11a2f4c89254542ec638bf2a646cb08bc94f29c388f924a9a935384218891725cc3c88b29a21ccf93f05f972388a30cfac2234bb08b27e0a45f90a294624ac8ac88b0d64eca98a70ce8e92f1c2534d10bb0ab45496a8e09aa3e6388f08d2e4538399a28d828c489722145f8e12d43449909b9611225c8990c222cc09a124e53491892a6a5e85d95a769894ecbd46cab9452f650caf8a6a8e1daa99370ed29a284aa88b23e91847a5e1da4c8469a227c4dcb098711629ca293b2365f88d9ae29e6988fa6a2fe184a394d1a6384a9af232c4bc5e92d44c53429cb48ab3122f43091b47cb18d312f4b4a193727a44cc70d145501)
(br 107
(k 7 24 0xad266648b51762f4a724a1c45088d94547c46d2312315c498918e62664783253b0fb48d150c711b51c8f8ad11e7086588fa8ac684891212346c5f87328a31d0111923e6a846ce129a24c8f8bf1aa2ed3d14724a354458930ad14e22c92a3e2fc4c8cb28a7c829ca387ca663ec528bf23e405231123544cd4d0d653d37)
(br 99
(k 8 32 0x28e1f20a557ca7a024dc294f91472348a91e17a538809262aced08a9da4bcb594f1c6284308a52e45fa3617299810676a022e4308b0a2a624b88a113e4b4ad07c95a898768e11725a844d3325a46ccb0ad4d40ed46c9a97927a5244fa8e8288da622366488088294e5345aa320ce4dc29d1b2325188a96355c2ec7689794e4cd1d1613544548e9f615a3846484f9466448c88ca663ec988712261c2658d549c49c9a90523a1fc44915142928a315a0e44a857101624348a53b4ac8fb0ed5c45088d0a22ac3b4bd13511a5349984525e1a44f8864542b51d1014b4988569922e29284792f1262f45194d24e4d4509311928d89a9a617a538509912e438d19097869a8e5ec8989313e284988f929e479c21da2e25696a07f0f27c92d23a5e4498bd176464284613551f)
(k 9 37 0x46804a7090e5c88d2025388f9c64cc2f95a57c2b5250ad1c446c650a717a318579260e29785711f1cc4bd130e120c24c7f14a11a4bc9902bd1b49c5d99208b24a404768a5112234938a70ca1cc5ca3e4f824cad3ec29c1725395a4944c87313e698568c910e15c699360fe23e5d9012622f4ab0c917221c929a22362f45295f26e1762847095f2c23445c90e26eab9530e62aca30e104552f0e22acbd29e22c4697b2263ec4552325a49498953266578579a215e5d8999f227c8c93b20a4787091914a2e49787117a1da24cad1a2264b50828539c2938d108d454398469563e447853a02294af89393e55c449962360fe4c9250d145421c829da22a4f44c94e14e71892aee1da5a838d4315c1da62cb888513e4ec4d92d30e5dcb98ac8c94546707ca365388d9c62928e856a6244d2f0712260e34fd1b23223d4f1571571f29791910e4d448d0123629c294b923a8f8ab88d94e57c828ab32c47c438a517a15cc08912e2454688cb1164948991b29e4cca99592da32432c8d95529c2b4bb20a38c5ed3115350c4c499a329b85c91b0c21969e8d123e3b5272fc1a2968993425c4a693b23a4d47c8ad192284828bd196464d5))))
(br 85
(k 9 29 0x1071f26989295e22c999191252e46a85e8e32b2584ab8b50e241ced07691e6886a9f609f1da8f89525e648839320428d6578579f24649191d17a4dc6a8c932c4548e8b91aa3e45a9251da2eca98fb2be46451d1f04a22c22a658b92a63545ea3625e199231fc41c648d52362847094627634447cf92fc5983b52725e8288d94d10a7c8b38a14751f2c25244d52b22662c6896117a5155f2364ac89a4a4c41714955f2364ac349312263853d23229ab2846d07256bb819d5f4cc11f495594dc0af1aced26e4cd5314f2ee54cab8bd26644d1512708d9da54c4fa9a4d426cbd1c2164599311421075347d0d24cd01046ced29e2f47d8a113e2247c87c8e2839312ca4cd3b0d11464b49d8f92363252f0ed4144bd4712d0a323e6892527627c3b4f90fb4d4344a12c24cc978e1232414d50a31a21aa9783895e4984bd012f24ccb293d0d2384199152324b48e92527651c4a89f2b217c218bd2d44048e8f932cc703f9c226464864a461426a92527638c28d0506394619241c54cc71766891f1660e22c88f08f8e25c83893e1a2468649152ae23c9e8d317e428369aa1a252c4585f2ae1fc478b911a264474a313e488708d1172354518e6146829da0ed3544389f2c622c718d311e48c5788525e284829a117a2d48911d464ef)
(br 79
(k 9 25 0xa313110a1c4c722a6489191f3022f4539470d69b84894727629c870c74bc494e33225f8bb14e1acac863a6a1447194725e32c9893b23ab88890979c641c959752be47c918d340454d130568a338c938ef1f634c214c72660a2bc899322828638912aa1644691f1f644c9d8a520a17e244a32e432456885202508828ca12f1c641c9288b1f648c7789929a414ed1a6284b88d71964c48f0570bf4bc4cc2ed4532c8e847a0e2b4404731922bc24e5192f0af44c28ccb1133ec49cb52ca4949d93131c2ec5198311624c9192f47c24cd70b523e4cc9292b38c5146387315e2fc4c4e3132245053e4284648450ca1e42685d8c72b23bc768a32246b91935420a24e76863a5a4750f15e2a69b882aea1767791f11d41c47c9b8e30cb31c519531de4149690744c28c899071968a849ccb096a6a4ecba8d354d0109598e34c11e879362b4a784dc69a26658518c732431cb90c74ec29ca7a4e1728e8648b93ec0ee4dccb2bc60c318a12763ed070bd35416c63a3e3bd2f07f35ce1)
(br 73
(k 8 23 0xd520a4cc778539da2949787184890f2bc8c91d2263545d8769de2d49997a1aa3b4d104385b0ca2d4a29331061e4bd0e115e3bd0f14e4147d9191aa3449902e51d34c7c85ea024cc6885d9da4ec9791341c26243ca72662843b8fb22a1de5d9453242f45386a9de5188e838d3b28c41d4b10e44c41cd117a4c49a92b28e0ed23c5091316a23a4ecad9de1fc299350e220e214f90ed28d1b2322568285d4a322a10c579472569983084da3a46c2d92b2322ecd50b547c1a28090f2f4488691012544688522a29a28cc912d3bc28cb93b42965185e94e46d1d0bd2563e48e97128e4c4a522611e11e1e4ed2d43b5050ef4cc26c8d90f2266aa5e6384ecd522a46c6888f17247c508ad262262829192021aa46cf91c23ec355231765984644397a132328a50bb11d21c778ad26a4ecba94b2324ccd51461aa28cc9073254354b3087a662eaa38712024548f88f31cd7)
(k 9 37 0x16b16b1764dca38b535c648539f641c2ecbf0cb4045c828a539c2236808b526e51cd3048915265790469c2688519253542f4891251f634c708d12941ae2ec6a8f251c479752022e48292f4cc0e1136808b917e3552f1924648e8ad26a4944589920e29c47cef1f635c8284149aa5e5e47d9591aa5aca98829de43c5c897a020e11a69794e4644592538c1c2638879a61fc9f8bb1164ec64823c8088d0fe2b49e9792d62ec9798e4ec9f8b911618e64a3606120a639aa0bb355350ad0fa1c65395e0f92bc9902b9f2838579de35c2451907d9aa1c4828f917a1f4d59751161c28d88d9ae4fc698a125e264778af0b929d1d51c28e564e10a21a4468c91a641c568990bd3bc4493b14729c5d8bf24a35c7d91945441c2ec5690721e6b92f15e2644592516614e34cf90bd1cc5f9190a7324454ef0bd2e42ec77a0a0a7384809a21ae8f8648d71f22e4fb48c870d314e0e328c9d9371f26387f11a65cd58b90e34b42bc994bc53d271a23548e88b27e106474879de25e25e598af2024d48795724eaf880a5615e43ca70c73ec5d82cc70a5e12f46cc71764ac8e8ef1a269869897992828384c721e2bc4193f1a656ca19491f64dc9591d0c7214c887115a264b88639922ed1508da6e50cac93b1aa56c688c90af2145c8ad057a5a5e4a493f2b22e46897609ea5e808b938c4589794e15e779350ef15a34c8da3a1aa4f4ac93b0d54746893f26a384979f61c211e404c721e938718d326423670a0aa38c18e31922f4c09712be41477846a2a5f846cef24e928384e33226047c851cc71064893523a4944c8639aa15e3992b0b6344458459de29c344a30a34042ccbf47c1deb091b0fe3248f8af1062365d8fb0bf2b45c8a348c2465d8bf41c870bb54ced))))))
(br 138
(br 128
(k 9 29 0x839b628c6b8bb0423443c87d2e222e51cbe89d2da4649e8e21b64743928a1a23cc4b2c4428ad02bca984297e8b93329e28cb592315a8e91a16536c979792324dc2f93d2fa5145951f20e43caa9322462c4be93d2c25149b89d25e2646886d956438919661325a8e309934c2acc70db0c74cc8b88d27c25e1cc4f8c736c6b8b524c5acab9071463cc8f92b27650cc885391713e43c5191f11e38ca98b5286594978f362416b4bca3ace684b286d9c612c9b93f1463cd6111d65450c9793753c2653311d1a6d489e8c49552c68b9710fa4acb2afa2b41628b8bf2e2137286196bea2e4fcdb08baea2bd331a62d5310f3196919192f42fc6885391f131594a294927e50caf99529e23e6897d20e4751b17623a63897a6609911a6d8bd29e1cccb11b2d2524ab1072469b8639c61c60fe4eca5b1243ca393f2be5b455c87a5e47c918c72660f325e5c5315f446d3716327e2b4588d73427143c99d10aa2a2e64851d5513256c9593f12d6a49b94f2ae10ab493b08522e8d89d8ab1244746b94650c554f313713d45d7d0f31964dc8d93316928cc911b1e649897aca08514e2ec9f09236cb394b27a2542bc5191a2c462463a360da5e86395615646c9316a9886d88e8f35d442a0e15510754cb490a59438c9932a5f5790978f325658c9d99223ebc93328e124c89312d228e2544c849714be93d162a28b88579322152312327e20ea389ea6628c7190f13d21e19652c4390f38c559a94bc4bc9e91b2d2a18979173329b82ca63a5ea28aa9e61674752d584e1)
(br 112
(br 176
(k 9 28 0x5389f0fe2848e8cb21e25e6993727e0fa29ccb26e26c5d8e329656c6994312d28cc742c31c871660ce29e4797a26631cef0cb2ac5a865834c5d91e439a215623caf17524c1765790f48c2148e92308d2bc698b31022ec438b51266b86d8d114623a28cc70d71f4658af46c4744bc9f1565c45c8bd28a274419631a628aa393f14729c918478832bc46cbb0d343ced09e96932c5a8b90cb2f423d1b16625a11e9e9760f221c598af59c21e478cb52c6889e89b9a91964b4b489d46c4f9ae12f214410cb2542c6d4847a465a4a1842a665644192d0cb47446d3136c32c5d86b97a594ac86389b2be58cac8852864fc99931102a385e94e4748789211e49a2e13e244498671da2d485883012caf32d171463bc9904dcbd29c428a313a54cac94f21e20c9989f16a09f4bc4a8a321e14f19d1d31c4c8871a23bc4ccd712f34c514ab08524c5dd1b41c4cca784e99643c5a95b15646c36d310ed4b44a88790e28c554b9069a1e5d8998b93bc564698d7126274558b941c41c6b92f514f3)
(k 8 32 0x36ccb0ab3cc5389f1ae20cad91d2766393703561c624812861fc7191b1263cc558b306d32575013e9798e2bc6984109f32c558b3192bab3a22e0c2249622d645c2acf327a4749da66196bc83ea9e0c2324538f2099a864bc7991b5d43c90f28c1b43248f8ef22e4ec8d87d106474aaaea6884796a2541969785394610235c3f95728624cb51173242acf307d2ec6890a1554bc235311312c45591310e48c32d2b06534c3cd2d0d31b62aa5c84398e2c4262be8c732c32cc909f38d750324c75d4a30558ba86d4bc1f4f316232c4912a1087996a2b638cb592b0c750ca79750871f4998be92f45c4a89319218e6d82295e2ac898e2a5a1e6ca8799da0d33cc649671c68f8a790f28c2aa63887146654a98db17234c3e8ed41c850af14e1965992d15654c4bcb514641c588ef2644c458cbaa5e44c5188712b1de7990755c092c48a30c720e4bccb4f559))
(br 80
(k 5 15 0x638d142c798fb16a274324bb1c62ac578d31de23c3c89f)
(br 92
(k 4 9 0x2b47998910a41c9292f22e23424ced)
(br 142
(k 6 20 0x42ccb0b526235ccb2d22f4438ef124428ed46c215710713cc3bc8f92f2b234d530422364c89da0e23656828d1b28657c438bd1895a45593d2b2084769071965c4c713143c3b561)
(br 140
(k 8 24 0xcb19223ca38452ae2157106d9024b4ad17a5f4b0891a8a1b6ac892b2250c4dd3114514543c19249487ae29b851aae24c2e292afa26e9694727e2ea494ef058a924c8718ef56459432cd750cef29e55c4a86114629c4e92d28e50c698e31961372e25e97e4fc4989f16643d6109b97e558b893119624c559490c21f4478b525a28a32498a36564c742c35c13a4c95351c9d89510e2a65f8a30bd2042f4b5a362ae28ca3a462b24f85653325a50ca393119635d610be9625985995616a2f4d317d24c29ca397636c24a6b9531626482497147cf3)
(br 100
(k 9 37 0x1172b415ab897d0a762446cf317528ca1a6226242871050d8929252d3112a14c838a32ca2288d8c211a488989f622e4ac990f34cc4dc55d2f2a64fca594910e26417e5f53145c15e4bca593f0d2989b10a244c438791b6124850c21494c48b8a4aea1c4814944dc9fa4608d15a3cc498a715e46cc48790f324a388388da2ca488389462546d4850ad52531085afa998991313ec918616a4cc8988a496552c5c50f2be2647d8612fa55491af25b424a2f4798db2ae47c5589ba361b62fd1708ba3658cba89f2aa5945591f62435c5197f18e5ac879570bf46c79a761e6a384dc7917e9983cd432bc7da62264494615a4c49253466c41486718e35ca18531b65cc9b97d21e53ca59791635ac46c65a5e24a3cca711b2b42054717d4fc2f5652663ed3111726410523332a28858bb94e4949d95310e12a1b4db10b31cd108505f90a26e51a6253c309331322e24fcad1a248c4889525e968838791c61a2ba9da01e531352254209e641c8d19620e308510d24b4558d10531c4b1005253ae2624b295328a524bc94312a98861cba91b29e24caa8af4c4968710525686d9f622e4884504517e5d44a9950a653c438911465e47988d214918b10f32a647caf92322e55c8392f4ccb486110f2647691368421e0928f2718af2768b9471174fc14e7993f54d3108547c1c4c712d18e1e49f8fb1624089892f1625194513241d59)
(k 8 32 0x3122e243c6593f4949b9622b2d0838a8e6c44dc68aea234a59892c422e79aa6312ce86b8bd12c565a127a0e2a39792aa6c41e6c58d113eba892aae478930f30b11962d4558930e23cc63a1634d1b0588f326e55d2512646c9e947654015430b128d3110b264429610ab22e22e31c49a5a4dca39da176514958c721e8382ae28d312c4718d318e684bc9591e69d84f8bd1e638c638d32166644950f0f346c2ea589462a6ac8492f2554b08854bc53c35c35ccb2aa52cbb8a716628aa38d31c62ad0b26e06a97892aa60ef3cd5912a12f2c45d93736c3bca30d74ec2ec4910231cb088522ebe85d8b112691831251c3cd5312f4dc1259d2fa28a8788d8f34ec2ae9b93315e53c9f92f236928912c417a9b94513a38c2c91b12224c54c712f238aaca8616a4085894631c69a6242c494ed147264495612aab28ad))))))))
(br 150
(br 124
(br 128
(k 8 23 0x14e2649888f13a3cca69431662369785f96a1b6a986d9761b632cd31534fc2fc5a93f28e1325393529a2cd1f0e327c49c46d072e2a287985f9326b827ccb29a35cc48a315a8785a89ab0e3253708f085294338cb1564d4568a327a1c4a68db192638534ad20e192798b301493e6592f0519262bc6b8f316632c538bb08a2544e8b15e4308a515514a5a8879322ac71a6611b28c41c8f90f15e4289d10b2a62c4a389315650c2491e332978a714f27e2ec5589f15e7188f8e24ac49cd30d3264ed)
(br 152
(k 7 20 0xbc89d08f29c7184f95a24c35c850f225450ca323651409342d790af38c4aa9a19643c6b91d2361965a89117151ca294d1925885890b13622c5197e29c708691a6b889323a12440832a9a3083092508b0caa68b50cb2941c49d09521424a8f9461ae569760db216a68a29e63eca992510f50c18eaca9e162ad8790b12542c4a314d1845649d15959d3305a8c22b46d82ec6132d55063ad638c4e92723e48ca993b1262ad3d)
(br 184
(k 8 31 0x19658ae6494578931562cc7d8d098e1465d8719965e416b45c978caa38ba8d222c4c94a14aca8328da47424a389da024c8b8a396222c4513e324bab8a38a8a0ed31d1b1252d40960966b8db23e24c438af19258a9a146508538892b42f235c8f8c715e324c6a9a1321a85185891f2952504ca7aca832a3a112568269da23a3b46d0479daa29220b145c5d8db0a650c7d91b1922864bca306121e36c518bb23a534bc99611e288658659ae4c88b14e1a427ca10711da2685f96a168768528611c40e2639b6112bc8d5a961762284f9c61069e92f117324184a319611243c8b899194134ad166284d51170c93b420876b061a42288b1322d4665192f21444f44fa8a1da508268ed13232d0f0874ac45c489ae23e45c9e94523a156508721225384f86d28c4489e8ca428878ed28e46c639ad32a35421ca115a132598a72742242686131a4f4588fb13d26446c8b8c7354e1)
(k 9 35 0x2144a8d50d21b463b0624cb68d306d2245a8638d52745689909d16240821464834976274458230693b44f8c881e9a63685dada28ca10c713a34c29040942188890e31244caf20468c8428429da3244a8cb0922b48c899112538c8852902514d78670e26644d09d1921ae324b14ac35c35c711441751c56916a27497955102354bc835184494650408769765fc87a9a2b47992326a1b6458cb1ae2947d8439aa58c38d6d17e26a539255e4355a113229a588534c74cc0d22aced15a294388651321345891717eb4859c6dad22fc58aa6c894728a2843092204498d204438b5081274124a30a21128e89356457cad0a55b45b53528a112a68c909d10b34c5d80d3544ac450ac9123285f93208e902534d69595e4ed1a909a2b4a696d0ca2247905091d5e49b91728a35c5787929a3089288225421ea691728e57cce95306a494e2989342474368a6a6a324528992da6b43094518d104b38bf24412a24c610d66245f89929a194c89590921e4268ad5a45e4a294d14d0a4538929021e4c48a68e334247ca991b224534c4899126114ec8b50a22244111d5d45652b1795b464962c08ad83554f5ace092b29659cb197306aa4640858a8a2d2b68494bb256ac8838cb13b35575065b2217658a162768787690757c4ad4312522ea986a8b1922978ac92f196a3a7a032c891255909a4f4c4849a9a10e458d317228c538fb06a2742b24393327a6a8610cb2645a9432362b4e1))))
(br 128
(k 9 25 0x46c7d15e23ca507d32c308d314e2c231c6588f41cb88839326d8ad0cb2364dc6b94b1467987996614e11d3cc6d88f2364c97e156294b505593236cd1036d075345f8a69ae274264b50714bc14d264db13e3cc1992732c3446db2a091265890d717e15e6d8923269a832d7143c2fce32c425e36c5f8999e6c18ad0f311b0e49921e0c70e49f10f24646cd70531a251479ada2da458918730db4dc6394e03741c9994317e61c2fcf30a74bc9f927053a366b8a9ada43c2144998e0d74d5450f34dd4f0c715e9586b839a8a2ac5789f32c2ac8d9c6648534b084f9c629e4792332c7984c95e3448e8ab23e2c21e65d9b61963ccd30e32cc29cb512746c32c319372263240c62156721e688db1062bc4391f11d53c348d48674d44988992f23a46c8f90b1262986889309351c8f05f06b1569796a10a125890cb29cc70f309929e47d1b14627c084b121e6b9c226ce123ca981fa3e2ad1b27644c91823cdb28e4ec538d141c8e8930bb22634c9393e23a41caf0af0e258821c8589346ce327e13e41d0f0d32cc38c38ce11b6294588712769788d85848723c9193b1561c45288b1762c45196a14613e8393f21e19c898b10e34bc5985194e20e5799211e1352461fa0e08711e978d66d428d730e234cbf030a0e17e9792721e28c5a8c92642fc8f95326e2c44891b0d3344958b30bf324a389f0bf0cc324a11074ec5d9273cced)
(br 112
(k 9 32 0xa736c6b93728a2bc3c94b18e5d4274b30771a26a83e93e21c3448f08945c3598914e6386595617326251c91996344698a71de44cbb1b66341e46a8db1a23bcf31f614e0f24e96613a0cb31c578f327c6a94712f47c91aea1aa4c8658958bb26a44c9d8479e648c7788b1f6448b328d59077a9a308879470852ec8992b3b41e62849892322e1da5dab23bc518d71a25a80cac69aa344538b522e3b4639720a292b32c498859aa45c898fb26247d590ac996c68428d51f644c8f87d21c355670d52cc56844aea2e44c8db0c2b483b5594f44754306113a624b4a362664bc9385d8c73541964ea2656c3ccb304d5332746d88710a23c4d4f32b624d1709942c1f42ec9e91332c558ef0d531c3ccb32d22442746510a28dad17211713443b1a0f244c246b98653543e9a22d4134558871de2d4638f31ae50c6a84f8ab0ca5d93511431c6b8ef46c2bc858ef53435445d0b14e8e85c88b98e4745d847a362d231d4f2660c74bca30c73bc34c990f356c4bcfb11b1769e91316927a34c5c91350ced5840c728c7987915e768b09962b48f9311ae5b49587694e2645286132410b4bcd318d13a538ef18e13a45cd50d556c6b86a9c609d59d1b0a716a38cad05ed2f29e2ec49975156354958a731c7d86392732c2ecf31a14dc2251b0bb35ca310b22e24c8e93f15634c658d715ea588d8b518e32d3d0d1196112a694b31a10a648a19265d4958ab0d746c2bc638ef60c1844ea8e30651d2714b0c28e89390f15ead83cd8d1124d45989915a438569332ec2d434cf31922e4474c728676897a7a358229351da2742b4992be2ec4988729a25e579432a616a8d8a68af35c32c9ea7e27e8e83b51d27cdb52404ca6e8788589f3542bd890791a2184488891165354514d4c48d9960ca5591f10e15e11e878fb23636c8b9760d1194a70cb2cc132534cb2da5d46a8a70ca4ecd70d72d4b1)
(br 80
(k 2 2 0x42c4f881)
(br 158
(k 5 16 0x8783546da5658c5da1651c43d2f236245490b8a92b48a53442c53b0d2204d08b9)
(br 140
(k 9 23 0x999672a62cc9d8a3058a8e5d821cd547c3e8b51321623584acd517234c9314e13e1712ea5849f3543e8b514e50c519c60a32c4ab0d52b69291b06aa6628c3551f1022e424c5895e31c5f85fb0628e358e31334ec24cad1a624e538a3853a3e8d845ce324e35cc08d3494db011a664e8354329762fc4084c4b117760c6493b1de99864ada1029a8538b147456c8b8878ef4dcbc97723a27c5f9435c4584d70d74ac51c6d9a649c22c5a8d317e1248e8891ae21e6aa3e28e4cc2c4db3221628f9350b12245c54b244f30d636c7313532c928950a310eac99129a23c2ec779aa0c24988e86214e08a928519e64f88b956192184564f3236988a996a3020c24946aaf21c4a50639aa32c3c8950b51c4890368a711d2b44488b134558850893542252516a255b51352661948b8a70a75c49d0cb09d2fc36cd306129c498b52642ec11e8b8d732c27cdb1562cc8f83399221c264558c90ce2549888114a1c4bf092996324a72c50b)
(br 92
(k 4 10 0x6d92f5648789123a438bf1460844291b)
(br 176
(k 7 23 0x42c23c6b15e4cc3cd833b43555b0c724c6d8cb16a1332464dc9390f22e46d492ec308658c241c6589f0990924094e2661c8bb0f220cbc817e7694d10e798d718e102bc8fa1c43b4838d125e114389af1264286590b17e3bc6b97118e024c48f32f229c769221da29c9506354912a565ad1da7187188ea1656828c3c9a22b46b9aa5b4c9063b069a826887a3a6244f9a11c645c30b6a05d9da1066a92f5249d)
(k 9 34 0x9323a0da268c8a5617e4dc2fcab1aa1566392b00a9aa1aa5597618e499da5b4126265791944dc6391b29d490ed1848f8408ed176264458930bc8ed33a4091d20e2642624095a5384943e89a4cc5d8188724284082646d29d590ed08429c0d0a766429c9508204a976514a69710988723e88b60c524a723e09a4c49318326232c92ab2164429a20d120ec18ba94e308878f34acb699218e1568585f93246c8b8989b61aa6593b25e3cc9d1170648689e6ac8d742c42c9331238c3089f2945e40492641e84c90a0b43e8cb20e1944984d08a46d4914d5e43b4d523e4ec5295934471ad21793440e48522e1844eb6a0c73545d9120c9a1643c438af1926894729a306458b31762b64cc5a945102275251f635cc485782168b91e274528b510f32c9f8c1a4e928a4a6e14a312c1892216a1847b5e46c32cc918328c11e3cd7135c36c15e43c0d32c9f91f1a2624624bf2e227d990c91370925f8cb24e538a6a3a092a3a6223e12532d0b25e534438af38c3cc28cc94ac2fc1844924a768534929a229a3247d0840ca579aa1aab696216218e768611b62ec718af1ae2553519243c5a91b534778d728a084838c70a32145695f2aa131324639026bc2928e94e2642c4ed0409da184bf2264bcc88a686da622b47791b2264bc528ed2be50c8eae211f072988ef13229c7690718e4bd591314ac9a8719aa5b4b48d36840bb21650ca39e65d42bd4d24e3ec8d8a310b32c5a8c90cb4ac51423c5d947126329ae588c71a6388a682f9492aa5a4b88c714a194a289f1022fc214a308f13332c3254b0b128c42a4a988a49a207d10aa485128a1a4409b6102108204538d128a6749790b10a64809312644350e22b4324990871166a9351123b491)))))))))
(br 162
(br 140
(k 9 31 0x2648117927e1e606d35d1b0ca32c3e8b51376649589a9a60c935d750cb35443d3f1de31c196ba8d545d811794ed0b0b53025d8134d88c90c2684aca163e46a8e205f9e645c778c742c9d15913a2f52506db22718354568f317e15a6d87c85a0f21086a8921142745f9321e6388ab1922f49fb0213a929b14cc811320d6698870f322c60ce308a5343e8aca4a2d43bcab03c93a1ac9f91310e53493af2266b69170d309442c5c92524e48d5706a8965d8930ca26a538a39b617e6484c92217e1929a84c8c93e44a865a9a1327184c9aa26a4e87c96544c1f4bb05d9aa1e68d8c724a324870d71923bc5d86524c610639172d6b29271c62649f8ef05caca488a726635c929692f56101851b08da0a254438252b4ba95f26648c6a8b522e2664e89f6045e8648e21a4ac94d47c1e632d0512a2acb394d29636c228999922d42d44d17d2ca414bd0c71964fc4e91b1853106a8b526632cba91308248c3c89509992314e3cc4faca2ec7182d0a24d4db0d53e492b024148906450f2f2658b310e25c5a9c111e4ec7985fa4a2ea40871a5648c3ccdb17959456d270f31c68f8b1a3622e4948f90f29c23c6a9de11f3cc6a8a732448c6a93b14f5f4928539f245c649492ca6b8938b31f245c8f92b16535c778d51b12ec254c916a2f46c4324cb2565fca99054fc4fc4ea6a9986591717629a878ef14e2cc5f91f1c6414498c91b617e29d1b26a9886747151c2ec8b832cbd27c4d8931562cc438db12e3244a84c9632fc2757523e1927787d02fc9d60cb196d2ca2f44cd5b13351c9d86591647c959e609bac62f4790cb22c7c85faea5a88f95726e51c958d529e17e5d8ef1922765ea3617e46ca7684b10559e635c9b92723e2cc479432fa34c5d88515a46c0d44c9b624c638858f323621455d4d0855b49392b3245a838c991e6324baa6628e13e44c4387997e2549b8b34d4958ab23649c6388796a29a8b8933e501)
(br 128
(k 8 18 0x6da2e1b68f90f25649c29ce30b093a638b30a19b619258cc70c947c508709665688f8bf2566989789f85399231c3b8ab45c5f9790b097b2fa97a4e25e25eb09431a656cc8a162169599616625e6589f17641c5f93b24e3e4959e61611322ac4b17e12f26e5a4999626d91321e22ecc8b592b2261b6999f224c524a998128e838638cb28e46c7108d2142ec10e8d98e50c7c97125644c878639a62fc3e5073b53d0bf056a2e2ec4599208a998f916a10f27c8f0d315c46cab1ae2c41f44d51708d5c49591b16a4cc2c4e11f211a428999175342353d296a68bf2864bc1c9571f25cca595518e35c4f8b136ccb08d91e22e5690f1ae2c4930b11570ad29c6b99224c5589f1a624e29cbb3cd31)
(br 152
(br 121
(k 8 28 0x11e6ba465383f992ba95326a534828a6a1e58432c7112616229ca18c92c656c9f976091a66414cb27c2ec851232b44ccab12312345c4b8ab2ea29c6d97a176698b31172664dca18d32fc4cd4b093a8e77899a4a21e3bd2f0d74ac60d1b05d9622f4648779661cc324d725e1a25f8ad9272ea36cb48d149434436c4084528e384b119235c3c89f1266845eaf61c29a85d8bf34d1f0f921e414a697d26e49c35cc789717e6592f10f51c2b85893e312684a689d2ea55497969096254be8b345cb2845ccb162708408b32ac458c897614e9a8930cb29e24c8d91f0b13bcaa93f11b0ae2f4bf1372ec458b31566484992534d0b)
(k 9 29 0x4f8db063a362cce11922f49794e18cb898d1a624c6b8b32865342aa97a3e04a45853a462d43089d2b446cbb10b4cc3247111b2fc15636c5f8859c656c5e9f2928978f905c5252fc7789f2464dc2484ba9a49c4950f17b29d0b1c24cca396210f23cd10539922ec5f8bd4d42c4558b31ae1b635cad0d73e413e4798e48c9a8851a256c6493328e8b82cc5f88f1a65684298e17a7c8611a22ac588bb4141c235c8791e3444a8b317e2c44bc2ece1124828710b12f53d0bb1625ac5f94d16a53c6892b27a4cc2f443cb59752c45acd71924dc4dcbb13a29a6885d97e1ae9a8fb08296b49d3348c36d2509f24e3e4e31232ac43c5d89f0bb48c0fa58a0a2f47184f8bd13a36c2fa8e12c2c4d10c695a4148792f12a20a4f8b138438c388ad4d41f4a692f1ae1cc3484917e13e38895324274ab45c0d42c420cbd494218929a61ae7087093a13a9f89ea5614e8d85f93741416636c5d8c924a538bf2362449a86497a69d270429c250c9593726a2f4c70b15342ceba96116b2745f8c92864949fa660791a44f82b44b93d27e2cc811062f4e112a2c451c6b94d36c35d1b26a24a488c945c31cab029c5f9624ad7521e1623889d09204ab293529a5546996110a31c7d0b10b11063196512e15c6d8ab1a62fcb542ccb))
(br 124
(k 8 28 0x2b25e4c686d10a2e4448bd0723242c4831aa0da7682eced584214411791441849d079a16224bc902176274958bf376564ab96326e53c9f92f4f45649e8a11a4624564fb31a4aca68f31a62c25f9691ae388588c70c24fc958bf302718605792442c533107176604938e31662d45392f1aa34c6491718e2e434841142be9530fb12f38c244bf1b65a45888ba7a48c2fd730bf4dc31cd311717e8d89e9434fc4fd7911714336c1b61fa466b80d68598e36c6b942b885652b0db44c9b94f18135c35d5b0bb384302bca8e26648c709f6104184b90d71c42c4e306d18e76832cc71c629c858bb09949c44d1b10736c3cc718cb0f346cbf24628e6bac208393a998e32161924a8ed285351132ea55c7d87da3650c9f9231161965f937064a5e1228589f112594ad93b16251c408e117648c2c5330cb605170b12f224499117302ac84c90f3cc29d2b043ce15e446ca149d05)
(k 9 37 0x246659332b25c4a38b3853a3e5d832d2f584598ef20e35c12f3555929e584ba88731c31cd10994f45a9c22fc384db02cccb11282a9252c4a8872b226a638fb0c22d4688931b60a74ccbb20e2667992328e6342653d38436cd723e5345fa2e1aa48cb09172164f4ab0d5176928665610999aa448ad2f41a21322ec599571f691a921a295892ab224ca69471b63548389f16a2f443d3510f31cb4827e2fc7093b344a18c72ca4bc9b9331254f45a8929725b5491264d4a389f17a8b883902284488710d32b48591f3b413a1946aa4a36ca68b517a5947193509a9c26589290f256204ba94d17a3544f90726a32c77a4624a36d3d1ae51c8591f0e25886a897ac238cc48bd2ea59c5f8b13524944d55b10f4f48f90b28e1493856949c0ab1e66896110221d4920e31c928cc9da42ca39791ae3bc8fa362b245c958b295a48c8d9a111a6344290b0c20d595ad092f2b659422c9f9172ea49c4151b1e67087d09334443c54d230e345c939da20a46c8b831102144459226345882c45acf342c4c8c70f2624ad9331c63452517608d885962b8a4a6245d8c71c64ccb28ad302384d091a25e50c76842d671b64bc3c95938a9286d27e46cd0ac215a6a89a8369c25845692a0ed24ab888b2c246c718911c242a92236a384ca3e64913)))))
(br 78
(k 0 0 0x0)
(br 180
(br 186
(br 140
(k 7 23 0x588851126853323e262474711461f48d8ad0b153415a5f91614a808809a60718ca589322b22c4f90b10b138cd514e2624982fc938b327e3bc9596235c698c74944dc999952a6414499252564ec698c72fa5c5490f91aab08b9)
(k 9 37 0x478bf1668d84cca532c2fcb110a36c5597113d2161e69d9331a631c1de3cc6993f344ed1273854915a27c345071331da3455f12628422eb289f16634c658db21624c6489ea4e684708d72663cc839f227a899633b46b8a310e27ce890b0c93ccb98ad1965dc778bca36192938991a209d9174945689f3b549126384d094338a6b5610c5a4eaa831c9da4a9587c907256a681a4c71a234cb395511b35cb09131263e46da8e35410710762cbd933404b196d24e2145189911a44c958cb2be5849d8d54f5371011569e88d1f21042f46b2265344910e1b64f89334218e108a51da5c4508708a513d2568d93b27e2345090a196388659662366489d9461712364fcaf9652c227d012fc46c990c71da568a6aa6155404f313d2669288383cc6b87d1668d89f404928992a65889e9aa1554ccef4742162365888d1c627c938ad594598931564ac999ad342284aa94d1c215614d4ccc717e8e8d328e4dc68a3e27a23c5684b0e22ac799651a25248589323e5546a88911d3b4529912e42a6a494d0e232505058a4a17e8f95529a354638ef27e4dca3859172284c6905112344769a15641621622d663871aae2fa5e8d1157324b0a2e658a315618e8e93b15920a1372b2859960ab8c912e719628b83250b1de518852c231c415791052b445d1d1421c630842ca334525017a8bad6938ad14e214ca97115b47429c5f9271aeab93740432d2b12616323a0ab36c2c4a5405172f23ec9289394e22e214c912624a45c3248b0c229c32cb11de85845cdb2b41c2478c91652b53b055a16404938ada3a518588e13451b11717142ca391d15a24c70a3e058a2e28cc91c226e8f88f9b611680846d65292c98a11175f449426e588e145c95ab20a510b2c4578ab2ae8d8a314e2026d89f2864ccacad620242825af222e47c42a3a1a64983bd374ec82847d3751c51c4051b2b4475613cd31))
(br 54
(br 140
(k 7 19 0x99091146b0a6a308da97a26ab88ab13e1252f4438ab0c22685944c8bf1722f5251c44cc9309147c5954703487c89a9282d10a51c4988220a185310990c2a482641849323e32d350826044f8ab17a415a113156418e2f47134244901)
(k 9 29 0x6a812d6b1267c99530a27c638d72ae50c7998f1963545c88d244d0aca5b4525471b61790872168d8bf0e62ac209373e471870a7a1f2768538ad1da1842498e1640c2384f92e53508515aaa84c8e208e8d638c4787914eb58ed126554bd1490821242c871324126474f92363cc4c93729e18e7687994e3bc4f429c36c6a9da9a8f341c3b4929c605197638c798bf27a9a92543c474708709da32517125087184498c96344d427d2542c04b32d3d2962e4698658f31aaa38bf0f250c9f9372664954911d1462b4a193f26e3cc1851b13e6355558429222ea59c21c4539671da47c5f838c9b8c74f52522624a6d95528e325710cb13d1967c8d513e3cc538db0d55543e5470e14d44f5791923b5050299aa4489a89aa663247691d24aac85182864693528e384f914624c7191b4f42f55513532445c610e13cc4f8b891e24a6d49a9a131a3cc64ab223a2488915a5084f48d2a62e44c8ab2663bc838db28e24c8992723e4dcaa91b2c26885e8490196a387212d611da22e42842a769e89f0658cb51c708610fa8d93f2a627c7ca3a4dc8f9b61c20cb6b4959f242c350c71c627a4ecdb0f24fc9b95313eab846c8b8cb11b385892be24c9b93323c31c99b3a11d3e4711271ae2cc388af2be5ac65933256a183b48f11d26665b420e631cc9085876a769e946147584769432aaa482148da7a2f571024e6591d11b28c494f48f95326e525651331da2acf30c72b50110111d4f44789f31a654b888daaa08e94e4dc99a02384309e62025694308d8c70e61f4c92663ec308910ae45c1a88f1464f44f89302094e34ca191ab289eab21a612264a6a2c2554659a22ca2b50517a0b28c945d0104d3ec9995926a1847108d49531))
(br 66
(k 9 29 0x3399215e988d32166488e93e216558f31162648f8f929644c8f95f13221ca68f3325250f96457904aa6209a28d1d1fc34cb9057a6224abc8872262e4a694a2aa1c2b09b611b15e2fc9988598e8e83fac229a55863ada29422cf3063931324478ab09636cb689f89f53436c6526e38d174042c2bc92529c2764cc9597d23e54c98a3a26246cab8e3216a58992862568388d97223ac69711e6a3845d3b1e647ca18a4a56236458990b94cc93015e1c9c2bc9aa3224c4a78fb10b29a268952262fc4c8d517229c499472da405b51011012ac489332c229cbe92531a27c988991b63551913b14263414d4cd1d0bf2369d8d5132b08659f247cc89372864ada109320232c4f80914a4644647124a624509121311de47ca69172564fca19c2244209712321c50507ca9a38498ab20d3494648ef28e3ccb68d517e41480870a9276814e7691a47ca39551aa624498992b2384809a20a50c73b46da4a51c4983b4c726e4ec9f863a9a3e49988b04534c21ca721e35c3e4af0af034a365d91a156598469468085291d161494698fb1de38855845a3623c7193724e28c5297e0b8a4a509375642e2809a21f24c865a0a0839f228cdb2365c87c9aa4c53d)
(br 198
(br 30
(k 8 22 0x28e12c9e85f9b6294a78a49f623a3e844a4a2027689313b286648d11611c650c9e8ad12a2949ba621060e2478ab1263547789e8f31a24945683494e14c768fe09627c891251f441c77847a2e3083e9071a2414928e11da294414d512612a2986a95a4884dcbd2922945853127a34418452a4a2ac5081c5192625841c92519438c2d8a525453492847a62384769011c60ca209070655244486aa3a2ac371071f4670a50fa2b49294917a46444892b1852832a622aa3e9251f2464f31b642c648f90c23ec769051c26242b9852da41caa8a6a3a5e82fc475071466d8c925436c528c91a25543087ca7a494769aa1f24148c95a458588b29e6494a48ed1c241c32d1d17238c5685c8e34642f4328f92aa4149e8a51da284688e1354af)
(k 9 31 0x8e919089354799592aa5245f871a8617d465371da27a4652513b324414d1055a4a4dcac9892c22b48ea622621f2928ad1e6196a38559c215a828b9119354584930952244c5011da1f2564988ab1269e85e9321da838538cb17e8e87c8a3a6228e6584fa0a4042ad1d1721967088e93238c568659371721946b8ad24a1f51911d2624647687c9314945c84c8ed2b432cb3131131494d1124262558e33244f41fd1920a6a886b185e96d1aa2e427ce32ac9b91922647c648b31722f4aa95928e584a68c49192c25349290b1da798929053544c86aa7a29e4dccb07f41c2fc858e343c1c49313727d6307f0bf19c988a313d32c6b95347413e42d6324a3cd2b266d585688ea0e4946a89f2b21c2878809e63ec384ef08f26e6b8a51073442fcb30db0db38ccb13123a4985c84fa6e2ad471da13b1843e94712a44cac8e12024146ad1d324ab85589f23a2925c8bf23e0cb36d070b12029b8ad0bf2cc14a7ca4a24a6489e9a21e624a6594915a24d310e317e77b0e192594688bf0ed414659132b25b4aa94d0cb4f4958829aa1068f86894d2643b5070db17e32d1d58c8b0a38e32c4468a531256cb08ad1aa1625e91f1253e44c4c90721253e53d0c924c45c8920e2c24f5011662325c8989c21c2354a994926246454d1f1124051d125344494ed2bc4046d89520a5646a90b11926438d3d09a0e43e8fb11d29c4050707d4943847c94a1aa4486a90b24c3e4ed34c464342605192c2658b30fa294769890953e42acbb0bb22e474938e32f23ec998ed2922442c4e1354518bf1612e4565050bd0d5474a491f4f4648a11a225649c8f9532764dc534a3137524ce8ed1928087c95a5541e63899d2aa4f47096123a9883b4ab26e554568d51372f4589591a23250713113136c1c8d5192192b08ed15a2d6698a11493445c8f949425))
(br 166
(k 0 0 0x0)
(br 210
(k 9 29 0x5696133a564328590e2624928a18f314641c8d849216624659550725242b8ab1421f4769122926483b5350ca7c8d11654c40fa988ab29280826a3891b14e32d192da4142493119240470898b125246896229e4d48999d20a614b691d2aa684b597926645c768590fa244808e1232528528530fb2ac538391da14a51907126084928871a29e81a23f89111620c3e962404438248a54f4c296d0ae0e2448ad0b24a81c6648bd22c6ac991da1e69982bc9989313ed59011e43cd170e30bd2bca708f3ec494d120e0f32665796113e17a839b624a17a5793d35c5d8928a320e4dc799330f34d4528ed2025f82c445905156d59551a26249593115a494b093d08f4045d845c4f93315651c0d38c22e41c5f94f2b257dab27a4147921665843c5649aa324c49b91323e21c9593d031a1e9295e0b243c6a87d0f21c4330d2c98808529a2254584db1252f4584b90bf2b417e588e21e65d8838f324a6482f48b2624045d96135c23c2f4f315a218584a31e6494648b917a6241e4ad23a2ad9311d0f34d4829430f34c49e88ca4a24a7188c972344af10f26e58445c990e32b445cab0e34144050723a658b089aa324947692b1a26ab326c4ab9714d43889aa2e674c48b92da5547c865a3a644708a11a21c69892b0ef22e3545f86b97a26e7c8711422e42c4c91a292823d2547cb081c5312b44d4a49251c2448929da2169e89d93d26e4ad0713127a2b50158c2446c49294933a47cb114226a7c845ccb4c45696d2aa15ab28989493cc5c8d117f384495610cb1c29e89a8f9362838929da1ad4f50109ea4a2e48f8ef15a554a48a11253249888f1a219670892a0e2627990155c5c4c08f91723849893d2028ea7e1f203a51c839173124749b91f1254c451cf92765886494224a449610a13b45c8d127a0e214a988ad4044d48b91f2da6248291d2622b4e146c25)
(k 7 26 0x1991f5b529644d652326044c4652da644a49611420823e4ed342224809551651da17a80a3a0452ad3d0769f2524329723444f4569c20928ca7c9a12aa474b88a11da3246889295a384d50a3a6223c799011da324d890732a614b68d11f21f29e8e12925885f88d9073242c4cb18e194bc8591121f42b83914e45c68864a024644f4d51c25245692a13d4942c8890fa674aa8352022c4a5)))))))
(k 8 33 0x51c033584bd25e1566589313e1267c97905fa3a5e4569132564dc4f9a68085554736c4053311738c2c271a4a1255e51f0d719658848d1b4047191711e31c9b8ef27647c959575c4558369c227c5192f2f236c408ad24a8585884199623c388991de4dc9f92b56447d4d11d344132708db52418e1e42ca7c97e204384a71de202699230d49285e9622c64049289210b2c471040a3634c638a50571627097713e55c3491f2c26b84fa8e4ac8e87095a1466d85195611b36c4b96b11e51cac85e8962942368b9f227a38c811474dc4045e98e26ea69611012ac56996202384850bf14e47c3bd1d345310449f234c6897220248c658a71b623c8f854cb15949d8932b228434c811a23845c84051d584a693728e7986d86da3e4dc31ce31564ac4f8928cb2c431cd715910b2c4f30b1262684b6a66162a486b89f58432d014642c2604bc8a34f44792f15a27c7d8ef1b63cc31c569a6564588b9292534ed))))))))
(br 90
(br 124
(br 144
(br 86
(k 8 30 0x4e85047684f33c4591b2ae4ad4309d2cc578a71c62824646d86d08a5f8769960f26184d1432e436c8c9122ea3c88510e6392b30e13ab19071e64941284d0ed4048e89ba7213e2a8970bf2bcbc84f8ae9da509410e32e408e168ed20245c9184b1e64488b09d2ed2708b88712e28c4e90f11623c5f91b15e3187714e41c619261b63b44291b25a24cbe84508b204ab0871252864093104a554bc8f309a49c56c50c812464ac9f10122431c8d81512a1b42c85d104204448592628c84518111e30c8c84517622cab09f1c6508a192613a5c8fe05d8f227cc311b286769711e64ac539552822e44a8db0db32c498ab26c095286be99e2145391f1764e4969550da1148e85d04a164e1)
(k 9 37 0xbb05f23e8d8bc90f2bc47c9f0c729c47d391432f23ed330934bcac89992f23e4ac4587936a1762ea4a24e2f29299e14a11b31c538ab19e5d91f2243328d8ab14222c4fa022861fced02bc9346c5591913e718938ab0cf4e424c8d8fe2045c89f11625e7d88f9394948783f9760c73b4998bd24a2ac5885e9c64d84f8bd2aa2ec5793921e708a38bc93e8c82957909f09da868788b15676863a024945c8831766986789b1c610e5d8891264645588b21451c698498bb4044b89f09f22c8d89b1010e127cc709b4cc448bd11729421d230e12ac2f4fb05d2c44ccaf0bb49448cbf41d232d622c558c71663ec8995913a52cb99171394dcb08cf2f24c49d9412da55c4dd191722044f8e110a2c22369c8b126254c9d9571c24643f8fb2ec4dd1f13b3b463d3324a6191e0b0a4e13e978af256474a0899a7215e398999562ea214e10972827192d33c8d8b91360cf38cdb1f60cf4ccc30e34dc30c93a3e18733c8f9070e64dcaa92d15e2748d8bb14a48c4d8c340447c5f8bd1868c94619e1435848f10729c4b8308791022e887a322ea588af15630c33d330cf4bc13a1a8b92aa46c9ca56266519251452362ac539191364285746996324a474bf92f2da294a0a8629c5189f1362ac578bd20e5152711915b2ed1708ba669b83f90733a5fcc59831c228cb6925232554b989b26e0ba698af36c2ec4dc792fc33cb30bf28e4dc448b31b62ec2bd252360e1185390bb49c54c54d2733c50c8c8e11562ec9b93a8f8515432aa5ccad95313628c9583c94e30c8f89717a29444841cd34dc21d172362bc14e1a93a2ac5d4a282e986588b314b26e4e4969452fc42a0279850cc708f26c3b90f20e11e5d85da3225c5f89696112525c464ab33c36c6794e11933ce30811566985e9430d21da4a8a194a48c51cc313111e50c9b05390e698719b63c833ca28ba15e8d82e94e4945585391243c26d0726e236174a52c4cb))
(br 150
(br 105
(k 8 26 0x49c91879a1e464ac98123aa38708cf1862994b29a2fc9294115624d2f2b26244e9752961dc4189f12f1455e4bf0f333c9585f9374950b08f50c46c6793718627c6394b17e2ac92a7215b33ca08a541c20e24e8dace5645589d2ec1268d82452527251c2951b23ce313f28e2bca58951c66589294113713a4948d92f2562550b24e64444867b1219e508184cf3844f8ada0e2bc9901685d48ca093b1c654ca184f13e4fc858a9a3228e2822ea4e4dc52cc710743c3cc9b893a3641cbf0679328e89c91b20e4dc718c715627cca90a14b2724c91d2824ec859431c243ca99371c631c538cf14715e798ab0e13444512332d0110b17641c2bd1b24a6d86389794726e5c43988312a4c51b0ab29ca189792625e878c313724e4f9590a736c43ccf0cb2fced)
(br 112
(k 7 18 0x5394721e4e4ad9330b345c858cf0cf1b69784e9b5142264408a325e568518ad1e662c598d150c4e8b133c2e91d29620c5789314a126a69392327184ea6e2e445d1b18e11d63cd0825a5e19e2a65fd4b25e27d470cf2c446ca517619e5185189ca36689230d13cd01)
(br 77
(k 7 27 0x2b251ccb24a4acad9431f61a45289510e46c46c4793326e8384792620e3b49d1072e4a98579a210f4c4a712f2ac45c9f10736c30cb313749c3cc28a19647a025642489c9a24c44e8f21a440483093a166d8ad8a31cc5c97e22e7184bd07093a5e22e5291e236558c30a591e4395917e604248db1961b6a09311391229289293a122404ad085344c7)
(br 133
(k 9 27 0x14627c9399e126638619960933cc4f8cf08754c30cbb1011b4558b91c6478798b1079244bf17524a5348788518421c618cb1c636c638ab1252f5152506a2e4558db05d27c495c505d4dc1222e82a11e768519961142054328e14533c5889d1da4dc4f8ab21c8784f87999e54c6da9a08120c32cf30f343c6d8ab124274618931b61245598e12631c718ab13e1344e8b92b4550b59862d65892326e51c1061c9b6534768499560aa93a3610238c1cccb14651c9184f9da24c438db17e10a3486395a1065d8b929c4c85548103596232c4c849d6b244618ba21e9b82e90e03b9624dc5d1122741744938aac89304990ea187988146c1754705d1960ba6789329c1241260a932ca82745193e6d84f98e20233c2ec9121424c8084f8ba32c4384c9b651c558812b44bcb39412b249ca988da3e36c5692b07338ca39371561b62ac5894e3422fca3a861566388a14656438c8f13e23e6d8931a20726384f86596248843c8f184a3a9a17e11e6388b99650c9590f1867688e14624a978f326e4645ad0117955431c9d91950c40468a365281167197e18ea194724611e9b8ab0c717e538479a219e8785697630c2b52b0cf28c31c31d0f19e404a38ed24636c2b4bf18611e218830c72ec62ca31c66584783988b1068b8a712654cb594725649c5d9e60e331c5d8f311732c61a360bf32c459952a62e45192b24e24c558db26463)
(k 9 27 0x8784998e28c5d8b923636c9f93713e17e7192b28249454c638bf16622cb58bb14115a6d8989f608f2ace30852e436cd10cf2c451436cbb3cc33c4f8bb51c3cc51d451392ac8d89d26e56c768fb09c9462ece317215a27cc71545285189895a33c8788f11b45c28d252461767994118c11e504cf2022ac9949c33d331860ccdb20c55945244189c90ca12a312798f21265698d13a1260c4890b215a368368c25642c5a1137126518b919120424828c2c4cb0651e42ec6153449c54d1726e21cc0835ae22e83c8bb1862fc4f89a2e44482ac392b46444f9812ea6844993131c4e86145d11d5d50109d262248535910b15c4c08ad13a928aa18e21c2e4db0f22048513229a162a98e328624ca39371721e66189d0f32862ec428ad6842ad1b0c303933c8d8cb404244a6a4a13a63829c5f96219e658691722645688510e31cdb099aa6514af8a2a8e3428b8caaba4c45d92513ac08478cb3222ec719251262ac63869172134c6979062274428928cb605590850cf1cc718cb15646c6395905a36c4eae22385e4a190133c5d8ab1252e4c5887a6e36c52cac98e28a4cd310cf0bb51d4d1792864dcbf042a2e51cb389313e718718af14e30d1b18d19)))))
(br 156
(br 112
(k 8 26 0x46c4c86389b9323086388399e4785d11f3cc28e7990f23e31ca711b2ec31c184cf38c2469993715622c33ce3236284a325e1862ec678c711f46c978db1c62ca249230ba28844d655655323653cb5883a6e4cc98861a262264f95915633c48d271074bc538939662368f8519762467987992717643c8f8cf3442bc498bb21e47c4dcc32f4528959c62265648398e175504aa989342564978a315e2aa4c8ab13e2367198d2ba42a0214733c4389f91e1165588091f30c8e883a364dcad)
(k 9 25 0x1b6196438a124618e36ca517e43c36c990c72f451cf31860c70af2ad1f504246d591f0ee4dca28ab0c354c51d7f0af4ac87a022025649f11d156494cf0a798e14a2645193f1fc21d0716643c46c8f13e3cc9589fa4a23a46c928cf2fc31d1f11f4dd4312523e718a70919072ec46d47146594ac95361c68d233625750111b50c4dd412622a62ad1d1b61767d8918bf26e2ccb8897a1e5846d91d10f50c7d92b2824c4ed11d15f15e87a6618e71871a4a13351c2ad2f0a338c618db44c31c8386394e34461887a0223a65841d232fc32d2b22649444c21c52a0e5d8e35ec9b0bb0db33c9b84f8db05513246cab1414dd1f0611a248d5b04799e1566386d9236a4a48bb4cc0fe28ccf18e718b5829c38ccf224db0e331c2eb2230a0cf17ac28f226436ce336a285610fb1b612231c5113e264ed0a314a2b497a621475cc9b845a8238d43071a82644b58a71764bc9889f18e2b46884d0a523c769232fc11b31d1309910e27d071463cc3b51f11f0c65f90f26e48c71a02938564cf08f1e614e8d93718e126b298109f33d471474c42485d9962ac46c5091d38c33c9192517a1765093106138cb899108227c2c82c8f31424895b17419e5949592523a24c8795b0ca46c448a51b64dc6124627c9908d8e31849b8c724e2363c85c51b24643cc892f24431ccb0992fcac9da14344cad893a8e24c918ed5042ec5288791e2fc638ab34430c21c7688d93f264618f313e1429b8b348c254b389f51c51cc711b4ec678b3a1e17e2accb25617e32d410c313241d1313b29698959404d3))
(br 186
(br 142
(k 7 21 0xab186232658d31594ac9d93f28e38c38d430bca5e4c88c9232fc45cad1191c60cb565172042b4688e131c45c9793f28622e50ce32f61c66991f4945f507067ac25c897a3617e31c83876943202b08a728e25e5c88b0e14ec9192b0f31869f8204c71967182f52f46c29c71901132698568a31e6132658d3186344959231722fc9b5542b44bc61a36186658b115628d3109299e2668c8a3a3e2c4d09891da40527)
(k 9 32 0x4333c598a324e4cc4d84d95e27c10cc31161544e89397e34c2ad2309954c3cd6109938454c718cb11742d430cf47c2246598e1231241c86204933c368c313e214498358ba2fa8b95a19e30c189231562b42244908934c45856a5632c5fa0e10e688568978a197e0ad4bc9d186214558bd31a1844bc9529a15a508d11012c5170a695a8f8478b118636c128610ba214689c219e32d2b11f28c918939a612f17e36cc70e12b4588809862f42fca31a21014bccb12734c21680aaa4ad1b4c417e51d312465b47095f04227c8991f13241c798a195ac088989da8636ca993b2b223c5198d096b285d07215458d071412a6af889a662ca308afa562cab88999e66788b94e5ec44ca18989132b4e32360fe564205412628f87191f11f236af8a731249c9594a48c33cac92313a6984bd3116623cb395729213152c53cd685d2b54130e68453c5f9872aebf8d6af22f22cc479a135221c518f330e93898a3e2b25055f31a282b888f8f322e29c9384191f52cb10bf08733c8f85918e6889794524e61c52a5648d0b10b2be5f48d8ad14e59c20cdb15e44c9f8989c6284839232564da4a2b231a928409e6102938658822023cc6110124e918619c228629c6397f126214529632465c8b08cf13a9f8b10539e62b2a1aa61434949f8db31a52ca996324e2ccb39c624a4cc678811b629e45c9f2ae59c6393f2c624c3cd2351458427ce318e1c6939334ec32d3129a19e3cca31711e68d8a28a71c64fc33d252b232c988a32ce30c8da562561b67994d1561e6618c723648c2b53147d19))
(br 142
(k 0 0 0x0)
(br 162
(k 8 36 0x32d0f18e5946794d28254cad9551862ac4f8bb12f08f306589632ce8b865af64cc32d470cb4ac43c61a4612f23ce10cf49c4bcd30428ba30d014c446cdb0bf3cc19e9892f1e61b626ac22964bc5f93213e1c9590cb44c44898830a6e45cb09791174045d95f1c626234d470f358c3cd5713121434cc727626e8d9230854cc2c446cdb49c5645045d2862c4a69274fc26480ace8c82fa504508c31b65657125e858b190a19e5d8679a64fc42d271715fc2c86d98e1632c49f0bf10b1a6979235e42f24f89924642d5b0cf1969589785e97e25c9b92727e5e46d9e624699a4a08b5acc79a1312664bd96d1c224e699630d351c3c9231b622e4991b286838be82652f19e30c4991e2fa31d4322636c31d1b17e0bb5f47989b14245c5f91b2c433d072c211e4a84c8b10548093a09f2aa1244191e2ac918bb18632c4bcbf2c2262a58871b643c899072b2264ed)
(k 9 28 0xbd13e0f258c87955204184a112212226865b62294b280e8979da4f8c309a2445d8a721e3c86d10b1a4ad03c9da18452892674204850939173b4979612b229487b4a0db49d230cb10b4bc6d923146bd823d4d19e674429a60792044888f0d236c9191b1a22ec42c9316567446cab08b99e2489b18634cac8a527443cb133cb5979196534b8957146564a593b1174bc2047183910e5e49d97125ea1831d5b1022fd1b0e336c4bcaca6e2b67984da0e27624e83a6613f33d5f2462be25e8b8792b46583ca9e286798855f44bcab0e32fc5188baa622e458a59a646c38d3b0988cda92bea4e262538679274cc4c456839132284308891a22c47985fae29b92342d2517107f57cc089ba461242629285f9315c49fa162140aa50d2545c2054d30a24c57c49454cf342cce97b092634b188527eac90f0ad554a0a3e51c1a648c992ce44c2fcad0da22c47855072224244851a22843c8799465646591b162625010ad3622456d0ad2362825194729648c684a713221c48d070cf2c46d842a263cce108ba621b650c40a4a46c21e56a6e29a8f86d93f24c49c8f93728c24e92a6612258c8d89931247c8794a24e4cc5f91f13aa088592548c43c2048f5642b45391f28248c998b12b2a388d9372828089b8858c609142ce328e2b2998871862e2679230615845585fa362ca8089b9466588b84ea4e19ea1847a6e52c4dd5914d6642c52506793a9991b3cd19)))))))
(br 112
(br 121
(k 9 28 0x29e47c558a327e274a191b1890b222a24e6b857aa65148788b0794853929a0ca2ec6d8878ba282244b124e15e519370922cc40a32102244ab07f0651562042494e5d4a689f1a41cd1d2f41fd491192b45c8990d70cc9412764849f90f176be92b2f23bc8c91f16b42c5d25e27c4fc0e61ca2e2ac2e92b1de55c9b93d12125d59047a1e3bc5688b12a25c6b93a1de4ac2752123622a8f91926e5348e8289ae1ae1d87d29227a9690222e578808978ba485070398791749b92d0ef564ab91707325c438692c452c4dc6b23e2ac41c9b27e5fc8d95b11b2bc23d2d1074ac57c9b8afb2a54c8f88b15b5fc4d83e92e102a493f35c13a90890a2a1849c93d216216969de117274b904789d3bc5e8972ed470478f247c2c91b2c20f24a84aa922cc568ab0872044e89f14212a284aa915162404a48b35644e43c8d225641ca39372924f48f9722024b9da618b089c965312272bc8b12ec4b50112e202428b2a92534404490ef4742ecb903c9712ca8f8a7a3a164a19b623e839a208f2162ec8a8bd13227d4f0ae4aca195b0e624c3f8538b2a32538730fea998b286534a093d09f4e423d3711d2844c8af2361a214e909728f890afa12149c8c90b2ca4048a8630d224ca592b23a5246b0db1161fc4f9370d6264ad9431064389ba7626e21d3f09c93729c6189f27e13e29d3b29a48c2589ba16242c8823c21d532fe47d5924e9691d25e2bd0f1372ca0b943d4723a46c595190a39371268796523cbf93d2564049b12325e2728e880a3e202cc8a9921624504b918615a4e88f8d223a4c89c947139484a0885132124959014550708f1164644554b17a49ca78264952bc3492123e2940ec4594e12766c810af10126d490a710e8589f35cd3)
(br 86
(k 9 35 0x8d8a30c244c5c87f2ec22e8c88383fa3611b15e47c3fa024793227c558851021344e843c813b44e4a110722e348769072e42bc8b850a0226c96a6612b43d0b07f35c1b4bb30c2ec970b929c25a9c88fa0e20c5989b29a12c3190f1861fc5789f12d6145d8838c32324ecb090f24627d0111920e8d840a8620e48441d1d10143c4f90b1763b493096a1629cd734c26c5d90b26e2acb083920e172768a713a46c979433bc28e44c579a62649d89315646cab9271de25c8b9c61792860d22546da0e28c198515f49d25e4b5210b9114485810322fa988d08ba28448854d3130241d9504a1794845902ed491a4c095720e3022c9ad63409793a185950ba50d492fa24824ea4a8621c619a9332242979da31650d6503b5430908d712e254691575ac5d88f0a21b4c093aa498d0924b408825142244b2b1212f4b57109d0e4b084982e5215251d0309412f25947695720e4fd492640ee20e5146110e6042f8af0ba06d4bd2d2642a85112221498a022ba0e3184a29b528296a9a2862ea5788127e2745583494d1215049328e2628e89da0229a4049da5a1269185594655d1904a8c20fb23c3ec30c1dc931ac6daa6172579452643184c93e0da1c84c8d32ac2882ac3b28624c5c92d1a41cc5c90a14e23c558b192a1da3485515e48823c4045d0b21849910a28c491012842845386d12a244ab94314644c479271321fce34e4cf)
(br 81
(k 9 26 0x9324657c97a7256476921116778499c62ac3b4db1624048589d25a5e4a4899043a2a40421d0f1163b49d880a0e25c4e4d710727613941d2315c40483a3a5344bd2d02c91e1fc97a3627241d5b083a1e484968ef1074543f8ba92e20e57926136859861c69384189f10247427c4ad430a9a769c90729a2a624c3f86d10e8e8f22ea474310859c64591506b1c6578e293a1234049788aa6203192a3ca3a204a69415842045392b1ae504308e323a5344e83c942164859214b44bc988615241e41257511e534b10592ac23a44c9694949c4392b1de1c659840a0e25c6b88a93a1065593267820e6793910e12c4589b0ee0e677aa642ca794d24e13b4e48f09d4bc2721dc578b2558879072041066d91d2e43bd3711d1b68d8579f62ccd10a992733c54d232822a67789ca9a1624e8778db21e718ab0d74dc8d90b1728c819ea98f235c778438ef24e57c4990b12e8d8919394dc1e4ac93a08e8fa214611a227d4908a8ae3124e877a365048e8921de558779c61263bcb908729cbb)
(br 71
(k 9 27 0x1163bc9389f1410d344c9e8b09665147d8ed12347ccf0ed13e5c8454cf24e25a2845c93e584a493d1a21a6156678af24415e33cab1a2285010a5a0227c528b3102244c70ab1de29d3b0fb0d61864fa2e1de31c8b936978a489b137264264910cf2aca78939a629c778b91011e50b0a4a021424f89b1f61e4588ab0ab345310fb1560b222aaca7226d2107d92709955c5588b33c638678c71b44b8a712f5244848a9021314e44aa9a2c43ed171392bc499c619e21c34d2f26e31c8b834c5ca5e4d8a58e342c45cfb0cf22c4b8d115ea182029c95630c408791363ec908b12165e830c35a5e5ac1d8af29653ca189c93624c8f89c8979273b44991f3ec42d570c727252c5784c90224ce30af3444589c97a46477a1e14b33c9189f35c33c9695724e1948793d24635c831762024ec2cd2f12f2448c8ab24625c408fb061a02294a69210c32f4359ae18e35cef1c626235c9e8ef12a2843c85990224c5e8ab42c35c3b4c720c42c699a212230d170229063b4b90bd0d727e4390b24e1ac4b8ab23e45cbb1191763ec4589323e4bc5589522e3bc718d12c46192d12a0d342d7f24e2bcd72721aca79132862cc5589322a47c7691725e3ec418e31de2e49946c0ab10622d395049d91725e2c44bca092727c5ac4929a0b246c991da19eb086392222a8782c47935c1e426461a725d4528870cf1ac9b89b13910e2ad1b17a24628217a9e91b4e43589e8f2594d30ed5141569c861a8a8f89f1452c48789ca262728a81e56b1362f52f14931c1864c91f22a1e51740507)
(br 76
(k 9 30 0x28a4ac5c8c4922474bc896a8241c1564f9b622a4990f10f23aa488a90622c8c81dc4744f90e49c3f97215cbf89392a166ab85c88b41c55c9112d1161cc8390624e15e839572ac594968db4bc38ca1115079665454e445c9388720e47c38c8b96624c4bc650af0ee5585ac83166458a2a5a2324b49589c8a650d5d08313e41d5713929650a0208c9561243ba722ccbe9450ae194b095925a28440896a5ea68678678b12ba51455885226274408b91de36d0717f1fc54c55a5e2724055709ca3a2c49b92d5341023b8af2cc4381fc9d90b454bc91920e0720e63ca022726d8ac8ae274a693e618498aa8fe41c4593610130c8e9192864b86d8a284587f1663990b13a619ae12b40441d390af4549691929e4bc93880a3e1ae7d8ab0c336c418911c63bd1b0af45455891106524ae9131132e5072b25ac5052b11f51420e67a4620e4745311f35c408285394dc2ad2710122a4f51b0d727415c9f11d24e5549595d28a59cac93722a7184f8872862ce938a13b424c8d92d5340cf254ae92b2ce46d3922649d3b21612228e1224399e10e4f8630fe26c9d8e320e9782752f17220c3b91327647c6792320e106a690b12f4746ba1e0951dc3584f9062725992301759c4d857a6e2768789d07735c85959464d3)
(k 8 24 0x30c638d731a34c6784519e3c8d71a65842689db0a63448d5528234451d3f14a9c88b14b13e2ac8e82e92a8089098d2eaa48618c714a2ac408a11395049f9da1da4049f9472826548b9491495f55d101079484688b91475f5450c713615e7192b1de0961162c891256768719171de48c6d9270be1dc52906172688778a124e4fc6d9760bb5249711d27645c6d8810d26b84bd3947c0955253142c53c4991f0d7176778c315e8c842cc725e4ec8b8639c647421cd717680a3600c49146c4d8a1102bc8952ea4bc3b52d07934438d6112d524a0885a3a33c23a8d9412163b4968a507730c688bb19e30a9a30a13f474ca88114a5f5072aa574a697536a22c4e52d0c73124750111b48420e8eb1a18e8c9171da89959))))))
(br 128
(br 118
(k 9 34 0x6244a82885a2b4318910ca46c3fa4e5583f91b20e618c4872092ce8baab22825e81b4af2142f55523e26c890c215a46c838a33320a43f98905a498352c21562f432c514cf1c610e63891a821268f82bc9182b94e2b52720e31cab12325e47c3f84d9e632c5198644a721143124a9a115a074498ba0f20d604f22417a288d61848f17e1e44284105228d3903a114988b306a52825e33c8f15a3cc46cab0cf45c8e91208931c67b3214a148528f218922452a0e2fc4b8450ba38833c951e641c659850520c48992f12629579015c9128219e79a7225ca489b8e641c4e92f0892942a8698e25c434c212b2272a187f23a1144e4c30c21e446c798bf0aa0d44b90724c5908917a2ac6191f23628c4bd0f0c214a3c89717e5e50b13920e4f826e3cc4ea424749eab21e6428a315a41c8d9420631122748d90723e294388a15d42258933a0c62249b0bf25445d430492f44f96224e25c398479272c2678930bf08b33c7f16228c54c9ba1615e2fc9b11719e4ac8991b126718d69612b24b44a90747419e9c8e327c1fc22c4e91b14a2c4798e32269389b2ac1cc21c9b25a47c678cb2cc48c9b8b397e2a68f95925642c6591d2262b449d1b34c99)
(br 94
(k 8 26 0x12b2664dc1636252f1564ec8f92326e5d5590f32462941083512334c9390b36241c4985d14608f12442c8f9231374549788b9c6cc8ccb624c8559a216222e388620f32649150426e504578892da4cc9d9273cc558e319e31c85885a868c91b0be88b11548cba86125e38c9d9270af62454c61a364c8d10fab089381ccc308919446c464cf23e4dc5d8a323cb68b0a4e2a6488a994229c55a4650c11e6b85727a4ac4ed1b23e27a938a314e17e2caa3a6e3269784c93756429cab1427985052713646cd104983894a7988d9435ac6885d142565894e44bcd726e29cd48ab2fa50c7190f18e2850b19e55c1329199608b4dc5d5410da1f48a8a1156584f31a23324492b28e4ec66559199625711594c42ba4e4f31536242252f18e38c3cd1b0718aa50897a2e6542845d2625849e97d20e185210a31e657c698cb24e24ca392312241c264308a1ac249d1b0892ac9892118e4651d)
(br 88
(k 8 22 0x1451211274bc49ccb1c66789312f26c13297ae20baabe978bf28a4dc8f8e356448d6b071a5ea186192f1565188ea3217e2eab6a3624611c3191d4ec55c249430c34bc718c4a3628641c8d9321c693a2e2da4644a91d6747738c790fa634c095328a2864bd711120c4458679a22d6c28e292a57426ea1b5a23228cb88e22941257d0e32a68e8265711224651b42c28a678a512646430ca48a28f21145d0cf0d42ea8c93eb18c32464644d8a30a34b4488931164c883b3a0aa1248b88b1ae12d8903c8924ecbf10b23222e464634dc27c8c93a09535d1b15e17e33c24943153624bb1072ac49c9692b2324844589d31222455996171524ac8bf1764ecce989344f3)
(br 80
(k 5 11 0x879864c8e308f294564c70aa27223a799361c62947f24e28a858d7)
(br 34
(k 8 23 0x2464dc504bf15617ea992b0d74648f91b2644f9211192ca8c9671a650c9e92b18e38ca29312260fe97897a924b4264979953124642c96d27a574be9530a231c71a4ea099e30c4bc659452324e48992123e11e8789715650c4f8bb14e38c63ab21531361fc30d1b26452867a86156938b0a32564718c72428e84fc6791d2c622a32cc31c62ac990621542acaf23629490a2e12b14a799b10c24c45692f25a17e35cb58e318e55c4f8a299e52418a82132a1855a3a46d0b04e479ab232c418d31151e68d907264528bb11d35c718c714e1c64f84c8e32fa4c49095d1965146388f33c79)
(k 9 30 0x10a3cc1489f2421c4ba8689591e4568c323219e32c9789d25a6b47189b22a4fcaa91323e2fc8395f276292465171191452a685ad62caa181fd4327e4b49c88ca4626c3190724c4bc8589f12235cae91520e4659509195654c9b89f2765147194334c14712a479a9116b08a38bf514514558e6216cc8679262964bc85a7628c4ed9502fc4ab262e88b19ea98ca93a1ae2fc45a6e798478590420d625cf30bf0549c84babe11e4f85f85a17e2b8890cb4fc5589b95e2cc30c47cf334c0794bc578a330c799260518da7993a38c23e7996707710e9185913954c514b28afaea978e30cb45ccf08f0f347c5996b2c2634c09672aa55c9e9151571562c90f1c6ca82ea9796133cae98113a47c8c8a32a64cc9b93950d590c30c32ac59d1b21627c59c8597e2b22b25592333c34c678d74ec2bca38ac8e626ce34749907188f1c64ec6b0964cc45a8618caa8b313a35caf9370d323a6191b0d32ac164af996282c284ad5d52434c5251d26c4cca192f514504309b113e1e4d298d2f2515272645d4d107948485afa034ca191f23a33d4123223aa998d33228e858baa6e28671896a3630836a8a27cac88c92b2464b438ccb6042d648c9b8d318632ca28e32aea098115a5f48daba28223ec09564c831242b885d8cb12f23e4c4558c71c66789f0cf4b491818e679532424b48d9a10f227c3cd854e49897d49c18c9913930c3cc3cc631224749689f4644643cd4327a4c48391b24e3024ca2e0b21843447103a25c6191b2f21e62cc458ab2643c8910fe4c50b10f26c0e32be1e5751664c45d8bf08932c6393d33aac96d1866c49390b0c4a5))))))
(br 104
(k 9 29 0x12f1de2c98e49c5fa162166d867a262ca839170a551c228678a211733c478a325e5e521067a5699851a3ea08595252b2e251c2a8a10c20b4228510fe49ccf1b606414a62282aa8a09222a6878bb0a096526629d2f27626cac9434e446c42ca30891a6838bb24c5d44289107121615b484859472fa1994a584a484512d2924f4aca9a594f30ab2724846d8bc9e61b54e42490b2829e87f14e2ec0e4612922e8248a30d341d150f22a60a320ea994a2a6289310894848a949089204be8438f21e62aca709e9b62cc578590f24c4ad94746c5d8798ab42c2248d88132c16446cf321649836ca313634c778911761448b85d8813cca38ab08132d610929464e46797231d1d1631655e49092f1214744c54721e4ac505170cf17425a4494d3cc3cc2ca9286da9a448168aa1844989294d2042557d0f30d445c8a9412743e8a69151a933c7914328e878a687a2ea2e8a6a3aa48928a6a92b8890856cbe91f484ba94514a9293d23a11296892b3a0ee1094d0baac84944851d25a2bc5f88e996ac9151c4b10f30cb087ab2798a714141c1093d2ca4483529a1742497122a46cb086d8bf0db29c2ac5d9e622a7789092614e2e8af0f333c0667991e9c84e4af0f25f44589291e0f29b847a362729088116251832d1d12333c93941136988224f320e32c8da2e42cbd)
(br 152
(k 8 27 0x7691d07317d29a51c5da1619450c952361366d8a39da28c9d89f2c64ac5dab22b26d94724e2b254d2328a35276876a3613e0aabca9a09b5945d54d2865148d8ed0baa487797a3c8ba84e8cf1468594724255c4f8ab2a62566189308b48c1ae858e346c22c5189f1c66d88da768c89095715646c92a3a1860f232c42c8f12c4a84793e2f41e91b4bcb10a31643bc6790a27a9c83c82492a5348c858ae22ac3892112627c454bd27647419e5891923a36c5e92f23e27c4d8bf18e3bc6992d564484ed272348196a682b8bd0a68ba18c778a720479119454348a4a4a21623d9d2c4b088502e996a088c93e1965589314a2328e8ed0b21c49c92206933cad)
(br 140
(br 88
(k 9 26 0x5393742cc494b13750cb2871a4e29a619571594cc38cdb145504ba92b32ca993b12b0e345cd093b1ad5d453448a8a04b0c5b107929456cb897a13e38cdb0db28c4e8ac8db0f29b885a6622eb280babaa161c4518bb2b62f54149454c679430bb4dd151431865e48f8bd2664552110b19e35d470a385fa86524e324a0d43e91f1ae2ec618bd474316658bb23e0b1a2e12c5d922479560af91e30c3bc6d932858a39762bc9396525648465a360999969287324e54c45858cac9711765952513e49c8b93308b51c8f13359c3bca30cb27432cab03b17e06e3ea3622a46d3b0332369091f48c29e678af22e2ec778d72662fc23c11ea392b1b611e8f91656c19e45a1628299838976a2848d1f1cc28e778a74dc25ca293a28a274610ca17e2f51b1272ae53c42db10bf4dc5e92112d242a385fa3613a5da7606790e1466b86627c5789719329cac81d1de8a8a283cab250cab94b137292514adaba1466792719159429d3b12d4cc8a82e94748449caf1592748ea1e1de1de29c5d91655832c5d435d2d1e45ac9136223a52a16186458af14f33c5749d053ab2998ae8cf59445c77a4228a28a53a2a28a1acbc8972be56d1b0ef2ac2ed27494f3)
(br 72
(k 7 24 0x67a822042c93928a5e4a98791410bd1b622d0b0762ac5d10b1942f4188d215e4286794a4b447c85887a5a2bd4d0a986948c33c22a5ea4a28aa68a542c55ace23e36ce316313342cd58af45c29a67b1a1e61e62946b8af5045593a17a17a8a93e2824ecbca2617133cda8bd2162acbca3a4c895)
(br 144
(k 5 12 0x494b1912214969472948a82295a27c4e96127213328e114349e69191b)
(br 24
(k 7 19 0x9683cc8f02fcf330c810892e4718d706d45d811616c41251e651d4105a44c558692c2b293a1151745c92d12a5842509d164718ab196514d68450e21754117a2145c88246c282d8a9a1ae1c81096529a3c8c08711725846797947499)
(br 60
(k 5 16 0x126474cf08136c8f8b08cf3cc8d93229a8b8454f342c139594990947149d099104204bd11d29426889)
(k 9 29 0x9c8918c228a2ca8e95d58458471ad62ca38c49156077594a50cf5e42c2a986936c2bd3313e2f448d1513a4c84ea162a642c638e312a4ec8b8db1865945e8bb0325343484d23aac83491214748c4799e10cab8d70b947c998a5a1658c42d3f0b292362c6b865b5a4e847849c613cc6b94d5842469c9756c43cc9286da2a2168fa6e08faca9c88f9e62e49289f28e5848597913a458b08b29534e499a7619633ce305f9e65346d8cb15658c7189f45c614a18c31632fc7185fa1630a6b8308bf1c634879a2e0cf4548594d11451d591244ac2569f8862726988b13aa29320c31722ac5f9596d4e485d08a58434c61af231cd8949474041455810ca22cca92712628c26e8aa725e80be22d230d4a722751f067aca58c18c9d3cc093594208c327452855a4636d330612560e245a160ad50c35d3959c0613ccbf2724ac6b8cf12442ce32641c68a97aaea820bf0bf0bf0e21b4bb94312e42d3f1462bc4999e06d2251725a46c2bc24c8f1462e4ae94525a46cf30cf17138c5ca3a4c89f0db2ac12633c0e91505a4c8450d24743e8bb30c16422ab222a5e85d0845759911d1250ad0b19e636c9f8e323a3bc9914613a33d250f324c50d990aa3096d0679321e691967116aea822f4ac811234c9fab2858db12b2746b88597a5844949f28e114a98ad069a2a274b69e618428e5c9570ee35c34c85a6e0f34dccb0b938c42c4ea8631d410f315a49871a3ac08918b0876a687d0658ab1754dc224f32a64c9610ba214568b28720c2d09a5332155170275592648e94d2366658d12728636c6993b246137124f33421e6c884eb1a5b45051517a1328e94d18e2ea4548e9335842a91b332e482c6798b1aae4c96127e114ba8850ba5340a6a824c865aca3088b1a66240c9812b42644e93b2a6a188a8bd494595492366654502244e8b919e5e49928a584658e315a50d810cf1e62fc6118e29c8d9994b481))))))
(br 133
(k 0 0 0x0)
(br 72
(k 3 2 0x264928cf5251d)
(k 9 30 0x16533c30a6787714618c4d8852768a8b28fe24c44893a464f45081b4cf14e27c5651508a4f4c88db34224c264a12ca8e84ca922824b48a9da199704d887f136694c69552da28c0481d35a62479959112644269812ca3b4a506197927a9685908a3ccb28a157448c2f435d151594dcca9e614e8d879af21e6429071462b41a629c810a72f46387794746c2f4e308908917a0e43893d10a49ce333d1d0f3125225170174d30e231c67a3a38ccc92511e45c5e8ad2e236c30afa274146bc8cb33a3bc8b95d28a6243cd4111e5c4284959373cc454db15345c9991f0ee3ec2867999e0f4711a90e43cd7923a0e21b6658c319e4743508319626c538ba12532c5fa921862fc9b8af3bc3bcab1c60bf0ef4dc6791714e174f317a478a98cb1b633c8e8e327651ab20f29384d8328998c64785511b0cb2bc6b9071c42864dc509e626c530f328c1c53b0950aa0a83cc8f09b2bc4b4cf2761684da461c645c979150aa5641eada1c68e8798a55e430c679de1de6a54907149cca9125881c47994a15e8a8e317645c3089d1640cf1c461a2e0e41c4890c25e4979231b651cba85e45290725622c558e327a45d411121e628247a4a36c8108f11636d390db0bf3cc9d94328c25a2744585507a454711a4b08a0877a5a4bc3c8af2148d8be88f9331c6454432b433c19e798c714e36c4f9020c48b8a315e1e4978551860e48d96111429e6d84097e25c578388fe38c4485298e27c41c3cc6915a4541699e0e436c8ba360971a43b95724e0e45990718e2fc5784986d9025387f0871c44d89f14c41c4091b30c24ca30d31152ec678e328e1e661ab28e9720890f2508ba823d4314e2bc778c331205e91e9b9891b62cc5789d2b65092b0a108b1751f11f33c448ab5644dc853cc54c9688928c126448c32b42fc44844a869e830c389172845e8c71762b51b12b0ba10638996112a088eac224e50c5d8bf112a49393b521)))))))))
(br 105
(br 144
(br 78
(br 106
(k 7 26 0x48c7d2ed791e42bc61a322545089b07d32c599251b60c3564590bb2827185d91614255861a7a2b21a5010db166768ac88f2945f881125232504ad030caf0d22945f8bb232ac8e220e25c5f85d9da4dc9787f08f20e2845d4bf25e1da2eccf126579790c31426389f1c211ea08a509f17e1fc3989b1e64dc708a518e4bc839411b6a187091628620c6190f23641c7992b28e1dcb389b1424089289724e598769567c84087d1da2ed49)
(k 9 36 0x14a246aa8ef11643c5f9311ae1f42c8bb24a1c48f8cf0a224abc892a0a2b276861b1218633d190b9176448a624c4f90114a204f315617e19ea1830d7907150c2ec8b0c34c414d253cc9b861889172b382fc7140450d4f1632b64dc9294e14a29cd70db3ec17e79a5e25e8d8e31da7c81869a8d728e1c4918469b6224f306d8e248c9a88725a224cf02e0d22ec2c809172248799262ac4094207694e2ac3b4bb17e172a09e61e652876af25843b51b15e524d10f919e638b30e107097d2e4448c30f20f32b22491a15e2885ca4610e6387c97e1e67687c87a1f22caea1e6878d70b91f234876870a365d8624894041f6419011e6498b312f27c1a4458ea1720927088316627ca508f9e68281b62ec9890528a6186ba7649cf90a762441d4f13e50c1452f0791b67d83a9161f4b88ed5843cc3cc21ced089294492b224c469613441869e93b19e3ec5d8790529a26d8529411a2224610f35c48287c9161f430d190f946c8a8e30f33b43cd010f327c71041d4726220c879271ae53c9d8fb1167c8618d13cc438890f929c248678c32b24685c88b50c33c43cc34bc2bd7128430c7988b10631c49d3b0890d13ccb392718ea085399e24e41cf916646423e798f92943e5710b941430c9f1ae9291e1e60e32364dcac88120e29c3492f18e0fa558922cce10a09e69285793e18e389350ed404b09960955044d47091f17e35c7796112a50c3691b0a2464931e6494538a991619e76881093149384b89192364148a8ed1e6618598fb11930d890750730d24989716432ca193e30a4b4ab0cf0c33cc6d91b20a4bc9284fa8613e969120ea30c710751e41b6408931352aca11492321e4498c3404ad))
(br 54
(k 9 37 0x7908917679812e2e8af0a395e4042495f13e18c9d8ef19e35c8f11a4742bd070a391e558578e261879853a1e4947d91326224c5596723c4b8929de53c9393d28a0d2bc8f93b423d0709ba4ab8879a461f28d8ac91b1569a84794513546c890f34747197650830c8f5248c88984da0e08d12e1a440a0e4bc7990f23eac8791421593cc348974743cca71c620e564928a758423c751250972354311511e1e4509610ea14c538e3072c28a1a3611212829c8d4d43e52d2e411f3ccb91c635c4f8bb19e7088f88f2aa07930c8092d2aa2ecaf24a1f4409aa0b93546796611a1864d85c94e1f4498cf13e2ccbf0559123e4cb05d9424dc4f8730ca38c5989315621c4bcaf20246c5f8d70a393e48c6188327a1445590119646c5f8d73e44dc0f9564a115e24c7d91e46c23d411472ac404db0fa4546892f1964748f93541c4bc4988316632c4f88f93728a839c21968c8389aa20e4bc6a9020aca0e8a90f24a354719720a151c51d43050a1e46480a6e15e4b8f925612e4686b1962045f8b908f94254c2249f28a678a19372b64f44683b07f404a28410a2504388930c213c328af1aa1165c86188b27a0ec2888d1263547917e0ae678459892041568f9c28384f8ac9c23e8398ab1726889290135cf32f4354254c31352820ec892b612e3ec5d8af0ee2ac618559426789a92612ea485c9c64141dc2f4558810fe4d44a86947c9395b1c620e38c9792e1124f887a9215e20e3ecb591330c5c8bb12e1f67192733ce109b15617a50a4a1731d43848b1564944fa321c22ec4f92335c12e5c8bf24636c8c8ab0a26247da2a0c34d50111d29cad)
(br 48
(br 86
(k 9 27 0x14111e2826a88312e20412e448d50e21353cc958424b4978a09021769d8a0aa248c931411021a57d08112e8e8931d43f8691b61c4408a507f2ce4bc6d90514a53cbf0f231c9388315e3ec5046a91324e4ecbe88f106524b09352861e49709749424ca703a9268e99e19e07c4143554724c2245323a48c4d97a25e2464992710626c30caf0af35441d3723219ea18579e635c2e4970c322c2e4bd16632c30cb588b0fe1ac354691361745386307a2f4528cb1ae234bb030caf2328f8d72928d9c218625e9b91b3b45046a88b0d5384b088d1f61e48d8cb24a1265e8ed38c1da1da678891b65e5692b65548f99925a48c978bca6a2f28e9510c738c2c94212e4749d88f22630c3c8fb08f36c539251963529185eae2174469190c33b428a2a1b6172ad9470c626c5d8ada4a22c4dced17e292288709414641c2478950d622c8c8d718e2245c89b17e6181d4a9a0e59c8792f14251c1dcd51da5844651b1f622c22cbf1ae49822c9317e4742e88d0a25381d4a71da4dc93889171284e3049a3a8a85c8451862ec8d82909222c7191f23229444895012174468ed1c4284828f29c8112768c71a43891d0f25242888b23229d01)
(k 9 29 0x829b602c95e43833c498ed17e9c91e2365d91f2941f20ea4791d2e4578c691a5c43e8951c423c531751741d1475393448086192f10123a124caa0e4d4a10be971276254289a120a204a092f23c658e10953459d041ca125e154ad9511c63b43289517e7c8d120a2048091d26a19e41c5f87d2024643c82120a3448e8cb1c56108291e1f229ca126a34465a4a0af20247d0714222c398619251b61748f8cf2a65d8971c61962849b1025e830d1b1361692f45d11624c438a50e2142479412924642ecf90bd34430c2848f20a26c708829a222c6d89329c26e3b44690f28435caf1de5e4438a72922b85e8ca1612845299e20411e6787712e4748a9411de28657838926344618a72e42947c867902454768d12025f85d9967984386594a59833c771b60e4478832bc3487329e0974048b0fe24ca89420d28f86391a32c5f9a106790e5983883c99e528348390ea0e27c88d12a5d8510a50cf254e105096623c5f8bb20a3845793b25e7184a82fc7111a22c3f91d2954104b97a25e598711962fc578bb1f41e4284cf18e1c45d8cb272142529da0c3282678ed204d5))
(k 9 28 0xad24a5642e4e10ca26c408b313e53c3cca72e21744a91d0fa1861e68e9421c4474fb08f344204ed0bd32c3cd011394f4959aa614b68e311a47c8c84d0cf2e4254e10b93ec3e9250b911e254a70a73442bc8902f48e99e38c9d9251362fc688b90a29e8951c42f4ed1963425686a8ad40411e67833c6194226c8f9aa14426823ca7384448712021f46885092a1725f88e95a3b46587696126a5eb7a13d2fc838bb12f2e47188f0ea0ea2946589f3cc11e538e31f63b4e10bd5842f4810fa172414d109b14a32c9507113923c23cc72fa17a5c8350fa36c5284d559544bc823d5923676881166508799354042fc4b82053d2e44e4bd1661423a89b13e1162e44791f04a3286787219e7083892a17e2eced2021423e9aa1f62362a6c49da1da8f9a91c6134a89a114e08430d011894e4a4919112144ad5742e45085da4a38436d1b1f61c697850a3e1f2384f31791f4284d105d1f23446da020bb2844e4bd41c11a5c85c9c235c4189f24a4047c8a129c1f65e99606593e3cc8d91f17e25c408211a25e8e13b42041089f11a6a49c94923229cc28bf20a1343b469202144ad5142e48e8bf16609c942142bc99e2246b9860b333ce10a89aaa78708fa17a2bc5c8bf19e574e309791e7d9250e123a4f4a711d1346585386788f2bc3888d18e25e3cc539965245f9da142224ad09f1aa8c8798ad41419e6a9251da1424f91b11a4741865e9e62fc3eccb136204174a70a72cc32c418bd1661c45f94a35cf90769e6384828bd096688284d517e0a28d86a91e344598ad19680aea05c8cf2848e893166ac94f0bf29c7d89d9b617e29cad1121429187d1593b448c76a8a1da9b8511a212ac482ec79a7262c8e89f3120a723d5312a50c2e4d11da5f49b9c225e718709960fa8c90145479))))
(br 138
(br 112
(k 9 25 0x7685791f30c4ec9c85784383a972638cf13916c3e8428c22ba1654512a1a25e83e93e1724e84f84915e1846d0af0d629c2b89b43d2f23cb936ccf2c22543c89ca6e14e878830db21c4d81a218d390f24648516b30caf089a723085c8d10b247897a3625c584ac8490c25a48c9011b42bc9f11f11b2bc4fa86029d614bcc317221c25945156344a09430ee46480883274990c335c19e31d2f1861325385b2b610a5049b0872f44e53705b24c8d8a38a992629c2e847d3d25e618c709533d1d053a5e6d85783a9392d243c6b91b2026185099e24c8f0c306d21c9585c9b62544988126e46c9d0c323a5744b8af12626451c852a2504154b91393444489d20255a0e15e2722845787f33c638d72cc4f44e87f2ec224274ab0f24fc8e89e97a17a4f8b309f35c9190f09cab246848d0f09d41c9909f2eccb0618af0c29785c8bd47c2e54f1450dc30c7f0bd3b43e8a78a2a3e2bca70bd16c5153f11f24614e978ac9868788f93e11e274d704395e6584e8871722ac468972823b46193d2ecf3)
(k 9 25 0x59411a9192f23a2bc6383d2ca3cc5e8cc8bd0991265a4ad1e62cc084850d223c6128a05b6145e9450c231c45504188a1a920cf264a10bd11e1446d9892ca2b44d88d14e5247904fa4651c13a33c7992d5850b08a1a45648927629c6189c8798bf26e30c598ab15e2ec4ea4619e9d84c8f342c658d718ea08ac9372d229c6b90f0d230c3a8f28c82e459a464ecb390b26e35c6390f27e1e6a192d2040a4a3a2825e90f0611f6494498f2614b92e29c90b10b1b42f4890ba2824094512a274b4aa23b40850e22ec5f8872ca9c9da2cca08768a71e4928a12162044e84bd412e41de20d411b63b48784194e46c990879da30d490ab17a658978cb1568e82ad1d149264508890a129c4289d41cd102f53923c8e9491965643487113e33c468f315a98a5a524a187f2ca23c4f849a625046d93d2761e69f93711b48c2465e9ae1e6a290f18e20e17a504f32466781854121e514d087914231d3910a15620e5e8af1662fc638e32c25155903a8c33cc8d9432744ac5651d32d01))
(br 150
(br 54
(k 9 26 0x6da3a11936c8388719630d350693b44d4892a21daa482849919631c858679da30d4b0ad2e40e24c9aa172ac85c84c90e36c811074f49892f0264c32bc7189312250c3549d23615943cbb15a186a585c8c336c8985d92f27c44cb31891aa4f44e8a135215e2a2478a893e1cc2cc914bc355691131dc21cbb33c404768ab23a5a42c90b17620452cad32c2742ac8908f2e4c7067932574878bb0ee21c3e82bcb9354798c71968c85d86195a6b9c22f604ca0279a6a33c2bcd52d223238879ab21aa8e8bb27a38c47426cd52e42e5512624bc7697e0c32c238cbc95a50c9190b23626a508ed0f35a4a8856a6232c979591aa4a85786141c54cf3284458bb09921ca09511c238c2ec30cc746c2746390224aa1863a5e13d2bc5d92323624ca588110e488284bb1c441c23ccf18e264a88e32ac2646d8412b22244085d1064bcd504dc9912529c8d9430722ec42cd50911c49d0a72043549b0309aa678a0aa23b4719312fc1762d25789f0db20e6189e8c20c2a58812844384923a464a890a10f246538cf17615e6a8330c094e27883a3a46436c5d8c346c29c9ba161aa7188591b3224f4ba8490e238cbf0db2469286d88f302494708c31acb90d519e1428389b13a1223888913e1e687883a6e1aa978490a119e4c822c912fc3ccd72543b45d90b32cf91410ed11b1749784a9562246552528614c33879942204204913e4176558b20bb30d4916605a204b908d95e244878b93845048e89112a28479ac2176122438b92142467084527e4dc478f32164bc838b314e3e4878bf1766581860994e23a489691121c48f9411c214e768618659da13a388358ed3842fcdb2bc384a10e12cc0b48e8a71220e4709721863b4ef26419c439452162043cca7142142b089798e3843ccab24cd1)
(br 66
(k 9 29 0x2844c90123604cf91e65044085d9aa1e64bc8d9c232d450a12bc5293109d2a21c48088113e3bd191012fc294708579f26888e9411a25743a833c4914541cf92464bc409722925145288129a5685151f0e133c808d10d120283870a5e20e658b48812fc3b4ef1071424748c91f15a4e4688899c23bc979232e420ea29ae0db38459943196494b08a791f4bc4a8ef0e15242e4d10f32fc525370cf44c3450713d4c43bd191ae0d141cf90a48ce23e44c689c2494779311ae3e42e5195442545f8b328e80af62d8284e107708d95e598cf20e4dc2ac9293710650c475072e42ec5319932c6b9f21f41f25c9322923ec8390b23e2042e4db3544f5310af1762e4d10cb1a2898354af1121a48e8659562cc950ab19e2cd010309c229c5c95a14e1f25988e9728c836d39202344bf24442d1b29ca129e50c298fb1da64428507091474288939022e4a09f22363b4e10b958424c3593d0b923c3188717e44c839a232250442cd12262fccb11d1c2a4846cf935429519070a3647c898cb24a41c3b4d12324e88f8bf24a988950751428085295a638224d12924e4488e315a6244989f22633c8e88592f2e4244d529a1aa0a72e4578cf28615e768c74bc898e31492b45d85399610e799c20a52469ca7a4c43545092a1da8083cc839861244094d2d650c4989f2ce24441c9d19e1766a86194a28a5986a8d12e44dccb14320e6386390719627c344992861727d8ed0992cd2f3e50f)
(br 72
(k 9 29 0xab3843585989191b3b487126246224cf0572ec3855313e19e1c21dcaf1de27c5da3a1041614bca08d719e52c8d9c2859070d115a2ecf30bb19e6a89c85591d3445990715a638598d21da344598bb284264568cb18e41c57a2615e15a938c70ce33c4c8711aa41cdb0f31765f820e4948d9b528e3a84394935441c68b1a9c8a09762243553d0a62723883a91e23a268559c6112569950722048589d2e423a52c9908f11d2e4cf2ce296708db13e44ca8a322722fca48cb3426244e8ad19e27c349414c43443cc8915a6249a8510ea5242c86913e33c6a92a0a73cc658cf20e474a49190932b423c33cb3264264bf0599325048f90f20e23c918950af2fc898859b6224388ed27432c9f40431c7da5e48c878b327a42ccb1025343b4711361374bc8590f2a61dc3a93227a38c85a9615e4f90101ac8794a6592a1666b8930a741c42c499423cc3b4d509298e42c87919166678598c727423cdb036d2721643c8d9aa4940e25794a20e7d8839a21565386d8a61aa43ccb13e35cbb053a6a6546784ca3a19e504d524a31cb904ea1e35ca88db13e29e9b8bc9513544bd271534e42ed4310b1aa515250a731c13a918a524a3446393741c42c5c53720e8d91d0d128a174a98c713e2550110b2367182ecd533c6349b8c5a82282838d1322474a88e32e44947984c8a7295192fcf9)
(k 8 27 0x1471e64bc7792519641ca18f318644c838ef24649c8d8cf25e56440a6a1c46a84d46a97e0d6599f2102a88938cb10e70a8a0ad514a11811c246ce79b72a26343097612514a2d92715a19e709721e62b5310cb17e24c5992f14a384a39270494fcd115e10146c9a95925e11e8c8659a233c5f91324a36c2fcd508f2844951f0a0a02838479721aa5698e17e2049a8870f35442652f067a5e70830a0e52435438951584898b094225e5c8cb0899c25686a92a49411e7c895072144d69952f22e4a194920e264708870c2132929a21f232d0103e48f4bca18cb1e61e65f9250b33544a8710e12843e4709721da494a88a5344490f94c50f))))
(br 156
(br 66
(k 9 35 0x6a839354259190ba0a45098901215c108691f629c498cb0ea234910679132bc992624949791d20a5c444c47ca720a35c839592964bc4989510e26e3c83ecbb21e2543999e14e638509aa12a1851906786aa1e579327082646790524a554391261a42e2708ea1c423e708c228eae85097620a7693d30c1c68c92f2b24148e9411da1a43888c92235418c9923e33c9e8c3294123404d525e544989252e24748284c9425982b4c7226174a89712764bc7992520a30c528bb1424486391b24a49c2892313213e49cb32864fc12276a1e25ea88769b61b6224d51e624e1b68d8d52ec4bc8e9260db265010a121e2ac708db14e224348930b320a4f92a2263cc929861c61565d8979664949891d14e3cccf093176404d70918478cf18e43ca39370e6ac8678c20c2c294328451ce10ab40430c9912632ca095141cf90990ed0ab2ec7190720221e2bccf38433cf90d531c598a88f220244a9210113e30c358cf28a24c32913236474719592e24bc9290514e5849915a5f833d5d24a2844899123a2461c220ed08579b63cc9194b1de2fd1d071a3a8794511d1c63f833c5924c489912bac287086217624d6106351d25646c718ef26e49caab326149d9471aaa8822a322c218615e679c235448830932a484fc879612264bc938d52ce4accf0c251c918bb0914153d0a522426420ad0899524469850c487da3aa39c223a718bf004922c88708621c2a88a51421232855929c2b223aa095f25e514da9671424645ed236651f2e447c1f67698636c4187722649cb08f320e514488ef1361f236c798ed0a25387c8db2ec2367c9c215e21c448a7254494918912fc31c5789b40447c808af2363e499057a462027999613259848d1f2e4d1)
(br 72
(br 162
(k 7 23 0x14e828d513224a2acbd07220a9e8951362cc4f8599c232c414839761c2509311071c26885d85da8e226679f2176276568d51968083bd1b226464929c620a20e5e85d9a24943e9190bb3845995b1962642e44495a1a2bc89aa0229a414708ca142494708f93543bce349c3443bcbd20232ced09f132354264a70cf2848f879a4a28e809351c62e423d051c219e1da8095a1322fc5c92f24c8ca1e0ab41c6a8b915a2f48987d232494c7)
(br 174
(k 8 24 0xcf20a264b393d11e1326a89aaca13224d41141464b90b917a24c2697129a0e45395a0b9414e30d227c9194246c6b8c71f627c31ca70a738c5f8b31965444c8653e44a89e8bb0f938c3387c98e1f25e87c9261326d8ad0f93cc2fcd519e5287d0cb07d31c27c5da3235427cbd1c61328291b38438c50891a7a9887985ea6a2951f15f132354558cb1b64c429453a362547992b1de4148f8ad3b43e429cbf0bb43c5c8c71de534838950a736c9587ca4a176a09130db47cd112318e20e6885594e35c5f8990ab32c5984c90721c1da348571c22649e8871161f43a8f933c36cf30f907529ca10bd27c2ac1d4990fa51c7688710632c6392b27a26c22ca10ed46cd50d51363e4264bf19501)
(k 9 24 0x2accf24636c529351421265394711340432c7ca362021a49789f14a4951f0a51aa7d87d0cb19e29c799c218e76880a6218e4dc5c8bd0ee2aa839a22d6172538e32f21168086a9da1f448d250f334459a1e24a29465a322323544046920a3ec988b90b9494aa92f2b44047c8db1564c49e9132464bc6591d12f38c3290508097a6a88095a13543ca09721492e5250bd46423a5d96720e44c6d85e99e2fc658e320a24a6a8479661aa4048e95a4c42f5190ca282414b9101256246839130ed474384d51012b4384809c62cc41ca097223a65856a321a22e5255ec1e6768a11052e48c8a72923ec1da5e9f249468843a6e87baa2a8990af0e127a4bcbd14a1948988724a0d12344c8db14e23c7186a94a7c85e9de19c659a233c5e8532c22a64c9371c623c1a8d61aa4047d1011c2044298a71f6344b087d0ca4a85347c9a22f5310e10b33e4494d52842cc6a8bd41461480880aca5688e8bb11238c7d8a71aa2b4329252e43b45388d95654c9b8659c60bd3cca10bd1073848f0a70712ec5583316632cd10e10ed404d50ef17e3282fcd52b41d41d4d111e20e269a115a494b90941321321297a32cbc92514e2b5190f919e17a8089520a1564585f93e3ec3e4211c21aa2f4530d11565383b4d11c42f4349424641d433cbd2e42e435ca52cc35c6a9250d2294ad0f4509f21f26890125e24c404ed13623e4f8ef26e29c23ccb0ab33c29cbf0ed38c3290510124a6a8478cf2cc1a4ad0bd2028c8b91558d)))
(k 9 27 0x619762e47d9251aa508b313e23d610b929c2885d8e25641751d20a19e21c30caf1aa2cc4f9c20e14d47d0535241f24792a15e9885c91a3b42846b9070e130c3e89f1725e85b4b9464658ad05110115a8791217a3b48095923a68833c978bd2e4a990511e1c28c8991da3443b4929f217671833cb917e47cd50a126a17a30cf91ae27c8c8e10b933c384ed0cf38c7f04c97e12a5da021de49c718d11724949791b14e21cb30bf11351c919961da17e9198914a2f49d92f2623125c95a24e18670870a3614e808bf1a224a4d4b90ed2b447d3123232cc706394e2ccad8bd13648c658a52a22c25d9310f94dc3e4ed25647c584a984c8953545da021c24bce30e14143ec7983f1a226c3888f2e43445091f1c64c44f89949417e9193513e4945298917a4c49795a4650f5743bca7867a5e4f45093123a2bc3549526e32c7684a97e35c8388e9a21374f52505c8fe0fe2c8bf47c49447cd12f441c5388999e7c88c91f1de7182d89e94d2b24dcda9252848d91f2f25948c82d8bd384a484d1194c429cd10d13b44486a8ad1428089294720a3e46a8b323a33c524b913738c7f5a43ec8293111d2e48c870a3e14e8d9251c628e568cb1a23b441c56a0263aea08f28448cc31763ccf91962fc2549b24a1942648d4f4a685daca14e9a8b29721f26a8b293e19e19e9e9661728c8538bb13e5947191f0a71c647c931e632c1886508226c2888d12a1c48c9911724485e89a11a768ad0db21e1868386a8bf0c32853519631c3e4b30b31962348d8bb3842cc7d09934423e4c9da2b2264f34043544c93141545)))
(br 162
(br 66
(k 8 29 0xa12b244c684db24635c2887c9a26445c4388511ae245612a20a12ac67a621723488111b3840fa2ed313cc13a7099612233cbca0e1422e41c9592641da46931504384978957142627c86910224c718989daa684c9411225f8499472a23b4488bf22636c288710f2534508812b43846383b1861f4ac86310241c4c8491565445d1aa18e49c30ce11963ec8d87d0bb344344619e6156a08aca3e0d129c4f9411ae524659320c72748d8bb1c6244344b927e3bc6b91f2cc36c7997e0c33e468a621492361e491af2568568cb1562cc5f8f3282564344993b50504e8ad1f61e66192f0f92e4188910e21de68855a2646d050d51729e8c70ba28276876942448828f31413543551f0d52e4264450b92b42ed431c60c33851b0f911f355510f9082389250e15342753118d29a384910ba8c8558558e10b3264d52364c45689114e23647c838c7284274bf10734501)
(br 72
(k 9 31 0x24a1da48cf91c642c4f8952f20ed156264f9274495510ed33c48cb908b594a389310236c48c5f92f16647c8d8bb26282867829cf924e32c558cf2654906d92728e829412623b5610bf19e50ca889523e44c638bb17a32c97a6a13218e9a8bd38424c8d92322643c8f90526a26a70a9a2a21722f53541c0ed4948d97a12c4f8350fa24c6d96111a4d423d511c25083b4a12460fc3f90f3e45989f1964bc8397a5044a8db11a2044988da0a27a4c87d1252fcb09352f22ac5d0bb19e3b46b8c721e284898bf24a568c48e10ad286a989f2821c41c4f929a46c175251960cf13b2fc8789b28638c65aca17e4e82e4f329c29cab0bf27c23c9fb0244c1641c9b61413ccf90b3384990459f24955109d1f51912707c88d12645825a4a0a41b87f2365d90b10f2f46589717226c4d4ab0cf2b43e4a11de31c4151f0cf3b43e9aa26a1f28394d2863cc6d82657947ca58951121f2b4893a7a5243e47689b1c25344f8b343c2fd1b0b32843b47ca621f22365f8c717625452ce10fa8c8504f934501)
(k 9 25 0x4d42829a8d547c4bc8f2ea26ab5897a1626eb08bf105282938568d548c3553d0f349425682882a1e24e928d75244d4a12261c22b45c87d1266a4778bf14235492a361a22b479a620c73447109797e1c25d8c71da2849b844a4a176388d112530c558829722f22cd23151106538859ae24a9885fa3620a176989471864ac2c9430a735c559e67c8a389917e1049e8ab14219e3888f23e0bb234d10d731c56a0e21e4d443d050fa3545594118e2fc8d90724a44c8599649cd50bf3cc6791310e2ac6383694912620c87972104132798e223ea38b394327e31ca38a19727c84c859a168d84c9c609230c8d97617230ca48711272462ecf966430c5991f28e23c2c8e308231c448bb172384790bf1f43853104c9862cc5d89f112104478cf0c33845c94e1c235c9888b0bb51ccb0a498629c3e8cb15a5f5510d52c292a320ab27caa96722628444cbb0c317e8388f17536ca193d26232c2fd1b1075f41f24ca4e35c1e44f96615a6381248913252c4a8db27635c6388f2364c4264b31f42324c9071f2684b89752fa4ec958a127a23c9393115a46ca71593443542fcf328643c8d9613b501)))
(br 168
(k 9 30 0x8d8af03847d1f62057b1a24dc8da3e0ad5ec80a264fc1da7ca4e0ed5ed2508591b1b492a9202ac6a8da8f97d2c26649d9372023e57b29242c3e480a364949fb620d74d4a083451b4c415a3ca3e2b2928fe12b4c4385352361fc939252841e64c57b102414a191b15a32c92a3225e1b6689073623e48d9721f259c539432924c44783852f3cc4d4cb0c32fc4f51323e26a25e7c8ed17e47d051661c22fc810e128417e9889798641cd11012b420e3e5351e632ca4865a5e34442912079234b89071962cc44a4a1f23cd1912f24a1f28c972878cf28641c3a93d1aa6244f92f12a176828a729a2145a4a513a0f33848992f10a2746a94220a504d113552442d25224598bf09b91b1aa9a871102624a48ad24a3c8688bd2922ac388cb2822151d09ea0ac685e9252e45253110b17d3cc42cdb13a17a3e8a72364941097114a4151905f94e1e65788f2fa38c38ccb1354dc4f84a94135420a464bf1da40483935236ae86a8fb0bf24ea093514e3449d0bb0af3454d1011c642ca589f2764d46a9371da4bcab13735c13d43cd533c24e71898a6e46c3cd19156354bd0cb0cb46cb308d95e29c5989d1a223cb93e491)
(br 135
(k 7 23 0x1f279923312404b09071864c84c9f231c5d9311c29a8ed033cbb17eac89124e5847c9aa17e59861aaa2f220e639594bc2648c8f31c25688c92a2b250849cd520e4dcaa92f23e4ed1313159c4bc91a922624d43ecd51422cc528cb1351664c9494f410a989a21a29284d4f315a47c929721e62e43e955196524928910859f232c928f326505)
(k 9 33 0x2922b28c9251aa47c20e35c978cf1c251c899f226e17e6ba3228e4646ba821f250867a623bc2e51f1313457b0c599e3bc8f8c31b64f48385ca4a284465311133448d8ed1193846a92e1aa18625c9d9130bf4649593128612e65af623e35c7916646d0100e4fccc88c89f2641c89367caa9491b641c898d511948c768a520a1de5591b25e1329e8404c3384384b32620f3202464bf3e4384b91431964bc4dce115626e9584ca3e3bc5c85f8b941d7b0b90ad465250871565089e8708f94c4d11fc1e43e45b2324942fc2d93213265821d253440f25f8320b63cd31282176708a592f17e30c8998924a5681b49f13230c56923142204428624fc3e4a51560f2414778e119e598226bd8c24ac7791b23e48c6d8c3126294524d120a0641897218d2e22847092f256344809410974c46d17b286494978d53125651f246cf981332c388087c99e384568d549c27a5049a9f2224a48cf1da24a8c96107994e15c498cf0e23f8cb08390120a524c387d13f504bf23e51c659891de6a84fc6a92f1b64c8ed2b4132568db1da33c7c8a55ec4f58d0992cc27e568a19667086b8928e326e47cb0879a325f89792541c1e64c95a17e658678ad3844bc679660387c8a54c424ca10bb196558388464cf2649b9071de47cb08ad2e429223c809f23b4708ef3441aa1da80a824648d8a0aaa2cc979250b94d41c6404f91da465791013445088ca620cf5046d8d55842e4ad0a720a4d4e149c911250f90f946c610e14ec4f85ca5e11ea093515a1a2768a08e1414284308e110e2945f9aa0c2624bc94f23621ca390520e4948c99617223e6a847a32344988e11662b4910e12024649a8d50c621c4983e94a1f25f87115a2e46887091b3b45849a93d414790565354049891920a10b494f9604c7))))))))
(br 99
(br 138
(br 112
(k 9 28 0x43ca381b49b14e3384f8aa2bcb91391756c44b87d14e172cc97a484172619a22542bc910a115e7184a96628e18611a768c923a9c8db22e25c3b42e8d21f4216509762d22a88908517a2ed0105790a988b98892ac204b346c3244e48f12a2f4a08c20aa8ac92151c878b31062ecb912a478931022ac9893a10a2e464a320c95052d21e2f43a885092234508c313e36c186879921929ba721544090b15f12d4dc3b50f2e442c9d09d05d42c891415644dc4f89c8a732652cbe93735687a7629e4ecd709ca3a464618ed46c2824ed372723bc8e95929e33d570aa8a112b52ca79532bc8d95d0915842bd430852e446c491711544089ca62282448a085c46195e9cab211b4e47d0d11022b22e44098629c7687d159224564554b45642aa421124043083b90a4ea5e518296aaab230e202554af0d24dc2488f97227c4e8d7504a285fcb95844bc8f8c94744bd2b0350a32e5210979924749e8a113a2f419c6928a25e5585ea422565c8959332d229c5c9451b64dced0b90d452d6115429c29cbd1422e48f10f07d12a769a114e2145095905790a0ce689921465c85e9b6136248538db23c21e4988f19e30c564ab0a2a984bc6712f2ac8e8489b660ca98869c82748e89bb0ea09394ec17a3b53911d324a18db1ae47c9b92b2d6404ae94511e30d1b0c908912a27a5649794227d0110a514a08b90b94844849e92f12a6246195e27a8d8538b95851741c15e4484e4b49225584897a42c3488d89215e8b8539b60922a90f11b2344289f2b214e2ac3089106a5849d10b464cb)
(br 101
(k 5 19 0x475012825849c9a131e5ac3884b25a4c4594a09225f49095915e27c4a8ed)
(br 78
(k 5 22 0x5d48397927651c2e5430b94bc225212e2164ed344508ad1254c4ac86913e36c10a5c91a46c80919)
(br 141
(k 7 23 0x36d1d2fa5c4b68ef276204a49190a130c859310a31315942b4db25e404a7898a3a22ea193911d3ec36d073241fc859a26888116629c4c4ad14f5f4348871422acc892f0979993250108930cb09392da2725c9191de4282be42a5e2aca197128e36c4091727625e859da21617a769172625246891e0a315a3ec958af2725954925e122769310c947444907322584324bd1392844796d1de2ac8d)
(br 87
(k 8 23 0x8d05126c5387f22e0e44f8932b21c46487687692f21d172b4978b32269299230c1b464a3a24a908ab126a089511d28411a768610b9484a48c323c3253108b92f50c9c8ab126584aca02161474a49211da2acacada09b214618931564744a9a208d0358da8e9013243885088a4dc6196124a4c455850a422544dcb912f1362344a87d2f46894611a12f19e6495309b4e495a8614290824c6b34427cfb0c92ac61a0e0a3156769372564c4468bd1421c4ac88728623c9294715a77919)
(br 204
(k 8 27 0x53d3326e4ac4752d1da2a97126248450cd11de17a5088091e25a5c91909b9922f4b29872b2858a18af8568db50c7790b5d476ad625a2e56127209b89ba0eba91328a47c9c99223a1843aa02584b882a9461929684d9a21a277896ab220e508648ad42c3b48f0d14c46051919c13750d413225c4b088f9074e4909311a23bc32468a1622e5091911e4285c866c68a8643c9b94f1414649c99223c224bd20e3bc50a4a38cb394f3125743e8c31565c45195f102a088f24a4f4b69611413442e4688ba86795f5049c8d13245156d19c505210338a311a2e5750d14e440a3a19e344ef05e9a15d50b18b15529e474b29952da214b097911e494ae94519cac9213b412a42943172474225011de2852d0674c52f)
(k 9 31 0x20e282234ad1171554bc9e92b23a4d96d2c21072e476826c910e26d93b24a2cc558114c91da2548530230ab89014e46048113905f26c9294217e778b083bd2f2769c91e1de26cd10ed15630c8e89322e1049e8954c44c49b8a715627c2b4468a7176594b093d2b22fc438bd4950b092a168c81da3691d30a0e434a726042b4611435243e8951564ec8b8768ba5c44081b4ad05693613e8390a29c4984d9461a2b69921929885389b0e21f46188e8612f44793940419215a678db23e4748b89311e0c44fa82644b689cb0229c558950a24c4b091a10150cb088e86d26c4788d26e5f44293b1024942f53117250824c6795b1864ac508812e4929312e2524ef143286acb02344c89a92f2624978a18d21841924dd073124ad6911d4f427d3b064a824f43f90a5c4b08508db48450c8f0c92044846d97214720e5c4b0989504979da10150d490a302ccad29228ca792f50c4d96d2565c4c92c223c8d0d12827788b8db17e35c779372fa524478811a251c9d92f4c414915f5c4899a15a4e492f2b2574508a1a6264a4a2a864a320ce10217e32669cab96b504ad14b4c44a856a5e3445a4308d12925185f8860fec08688aca5e368a1a8e6488f42d75083a82146083992319251b64bc8f94750428a863bcc8819230c67a825ac9d9462868591708520e929a23022b57108158450ca48a18a7a824eca3883a2e21697992282644db1411a21925582e912286768590ca24a5c8aa58414e8599e1a22acef15a4882be7692f324a39170b9204558a095a5a44bd0b2c23885c94211723e6494f28e284ac86923a28651d391de5853112f2861f4b889119e345010344b93b48f13b4652d)))))))
(br 144
(br 60
(br 124
(br 78
(k 8 19 0x3b42bc5d91e2cc528c195a08e61823c2312633c508ad1c424c428ca08111c11d2f28c1b669d830ee20c4988714f45c4d81c8ad3b4d79aa14730c7688391710e5288d25e194a288522425e2fd431aa4ecb08c320e20c9f11726627c5793d14a28a7684d90e30c56a4a418d71764d4b594725e0fe6d91711227c17e23c718cf49c519da0fe5283b8518a527c7107f21c1848d07108e21c469f6ab88d8a311b30c839c211e27c23527107214518839c229427d1906933ca7)
(k 9 27 0x1aa10a3541753528e2bcc345d0730c6a8af8bb26c4ed5711750c28cb30db4bc35c871010fe22e354599732ed1b17e20215e3099608b9962cc5f8770fe41d5f1260cd4f04b8d71364cd5d10a5d52507f0a347cfb09710e49c5b54327655c5784d9121fced29424ccf06a8cb0ed0dca507f55c5d5250ed214418290ed2242a90711e11f4d45088f0aa51cc327c2683eca116626c6d9591263b426c891865549684d8a51b627c7690711ea189c9994d414a518495b40e4478fe26aab8e117e3a8354a510a38c2cccf0c324c810cb2662ec4d8499662243f91a17635c5180f93e4044184709a1fc468cf06d90719e42a4e1c23a8ed11e5388091f1c63ec32c9c832dab4d4979da47cc30fe49c50d2f12f45c50cbb1aa4143b53b0ed5f43b4a192f0ed404db18324e45ce313926a24e6d9011342026d8c322e465330c314c230c309b3b43b52711a4648ba8e15d5b48124a1d445c4f8a51b60fe1364798622e4488d1b50d08eaae9f62ba22471a4a1430fb5d49f14a2344b897a3e30c50c6b0c359cbe8530db11a30c8f17566427d311732ec929da2781d52d24e36cb68c29da19e808bf22e1535b49b1014644694e1da4d43ec872021f68d8678a62c66185d49f11c25c678e31f61dc528b314228c4088f10634229b0e29c4d519044aea938ba8d52725848b91a0925f44090aab95a19e2b66194708529d450494bb0feae91f2020dc4057510224c3b9331f6136538389121d4598ca2ea272658fb0c2474be95508924c224e324e2ec2b4a32d229c98856b6a58420c13e3f99638c6189309323c6a83b54328c22456a36196228a75742b4d08891d45d4ac9421c62ec498c315e196448a71469e83b5430fe14c618d5126128d09b53842248d08d20e46c6a8e114728545159464bd))
(k 9 28 0x538ea1b61863a87190219e83a3a1360ea428a329447d1b0754942949389b2b28b8498e20ca0931c4210ea2b24291201090a3a91a034a3a67b6a20e2b445d590a66544293a23c1269c84e4c34bc214a508126638d2509d1c40eca30a3565050c4a3a414388db1aa5a44d50536a41c7793b26a9987d24a21c228fb22e1c5590a31b638c47cad0cf4cca386111e1464bd052361b66a8828fa1aa92af220e3549a9170e24f89791723a2241d4d388513e225594bc8f8fb2366245d84f95756c3bca71022244cd1d1b6bc89991f5b42b46aa8e12f0613548791b28e1a447af22b4550e2618569330c333c8b86114e47c3f871294a103a90522e224b90725644788d312146978d0a3a354bd1da08728e769070c64ec2551d09d1c43b4850ed2243545d1792364bc938ed4140b27688923433c46a2e2e4d10509462041350b64aca133c9989b1764e4d511a274a48890e2684146109722363548f0753b53d0ed32c4144e426c41ab232ced1661748e8a20fe26c5685192a1c42b4839861dabe84294328414650a6a0a5685270ad1a421c498cf0a130cb4847a2e26a4e89f0e22145a5270c32947686791726a4a9493426aa021722944e5051968c81a48293b10546c2748d08530c449765d42368295e17424e6d8cf12630ca993b11e5382aa4e8891592342e96932c8f8c345c9a91d04293a4cc4cc71946164274cf0e3186a392b23e1748e91b2729784cccb2cc5d444c8541c2249c84491e2348e89f0ea5e84cca30a34bc9d93519e47c7194723625e51c8f11b45cb904699646c4993320e2cc518892ea0e48e85d27268827452b123122e93926a9e80e48511e13e5184295e14e528b32542544e95902590530c418b309513c3281f4bb15e4f82f8fe21c43d2f5e4208498b228e30c4a99e2342763a93d3226242c99533221c9c91f15e26cb49053445d51d0cb1768b8bd354e1))
(br 48
(k 9 26 0x568569aa20a5c8ed08311a41c5285099e24c8b88291e3b433cf913b3543545c8bd1265248c87d12a2344788914e494768aa1721723a90ab1829d632040aa449960a51762f45cac6214e10f91722b45e9461f22025e90e1c229e5185d9aa0933551914e0a3354cf0a75d44bd61172709271de57c979352c23543e4cf41c76820e4bce1362584b9524256a090549428ea491a10a2fc8106a8a71765d4e109326c465350e26185c92f0b943c5db2213536c498d514630c29d713225084687d0a51c4618839c22843492f10251c769121352e4ad0c3126465010479762cc5f87132c9d0658a30a31472e49d3846a9a214245c618a1a5e1f44d88d1262740725092b35435442a0e1c22486aa3232c214509c63b45d4d12344393d0fe29c718cf1b641cd885d2c26844991d24a4e48ca9227249ca189b0a25248c8954042846a8db22e4143e89b11a2743292b126254109a1282464710e10ba3e49a90708d674929390a5284428d7224224bd0a12b4214678499b617e4388914215a5e972578354e10a147c2849327a23a808f914e4942f4ed0a39262fc42a761124e8ad0e12045c85d8f90a14c49793b2d626ea3850a7a2343e49d10227a5385e9c61f276870a6a8b854d1752424c5c9493441a453a3223a2346888f9c2142808ad13a2028c94917207647ca711d3ec3547088f4f447c384768f92924044491d13541c8b93b57cbb30c54c4d57929e60c4b86327624c8b91923a142a39010891f41128c94e26a1267c93a26a9e84e4a127a468ed1432042725784e97614a5c8bd384db0ed3bd1b)
(br 94
(k 0 0 0x0)
(br 78
(k 9 33 0x5195315646ced224929070525e49d8390ea33c2acd50a51643b52711a0b3354812824141fca314a15414cb310613e5f8db1564084086a84224c438a53b41fc390ad2142c88f089a6a15a838499aa348838c19c630c8996717e23c630298abafe928ab0e34bc80840a0e938478ca0d70bb14a1449d88725e18c894d493ada08f1862cd5f45c1b6448c322e0d23f89aa0e28c5152d11e5b4fb10708913e7691a14a2be2248117e4143a88d10e194558d51264d82046912e494a789f0fe194418751ae2bc2f8a511e2142252729c1710ea21c2a9b60aa4195a3541c88d08128c498499661028b85f94a2ec3289b50c3545d83183930c30cab1260af14c7511a1f6a18678fb1263554f19129eb691714e509f225e08e6a9de24a1aa6191714e1868d9010fa8c8af831a86a482950510a4d436d0727634241ca728e1351352b47521e4ac27c8d28e9789288fa2e7d94313506930c414a546c13e6d8a528c58c4487183a99e21c8b95a1f68384994625e878538c34f449c6191e0d619e7d8a71b630d3301769299e2992f18629ca10a7286a39f25c8388558d265832ced20245ca08850722ec17e19e598af0d52ac32d071122be618ef146ac892a4e2c8959421464045d8d50ed1d42597d3321c45085912428e8b9720d53b46596d096294558c30725844d9271425245c85c8cf125793442ec9790f10646422ec499618932c298ab25a24c3a9b11863e409634a360fa83853ab22942ec559122bc8508511e1d4598bb25ece86586a50c0cc208631964644388f0ee5645289510627c558af2826a89987c8d61dc3e85b1aa2ec9e8e328c1965d4219633020a4558af166a488791220c1a54306a2ec8d9da1560890492ec87a9247c9e87721c898951460c414841072664469792b22b25289334430c95871a5e554878555331765189f2e4e1)
(k 9 27 0x2942b44d8870ba26c664db3063a8cb4b4598ab126294618a73e4778494a5464285010e314f28251c808af8cf4cd43186172779572721f265840a4e1fc9ea3a0a74f48d0a125425a509aa2020aa2b4a38933e44b4b91a12941727ca7a0bb4b5411962341fcd545c4bcd10d521e1d44aa0a1f230c43893156494968ef1aa4e4468813b4076912529a11b630c4389f1026d43a8550d2968e323e2541895720e4e4468d52f270847c8ba4e32c404ad15f26c71828e5ca3aa1893a4a1f436ca70db5b427c7c8ab224474930db11a1c4838a319624c354ab17e144a50b9504778c323219e354d10d5254344658e311a06b24c46972708bc8e32da554494b91c22542883a9a232c8ca0a21e1c2224d11f22b4ed2bc4bc1fcb91052f25d88911f25e51cf90a39f28089291f0fa344be8812f251d430e123451d190d14ec1fc809174742e4e310129c50d3d14311215630c498fe344128bb1c21a24a8d53b4384344ed3bd1b)))))
(br 150
(br 66
(br 112
(k 8 26 0x8d9da36233cd111b45c4bc478689da61876ac21da9c84e8ed14a20c5591923a5384051b5343b45586894e4885250f4cc2e46887d13aa18648ab18621c6d94719e23c8f89f0ed274224a52b245c539761a21e40b23c90130a5c48994123222445cf90332ac879470891244e8811a25299611b30c4e8cd89d4bc0cd4f13913ab38491134cc46c2662298621c63061a5e2e481133296ca853a022ac4f9f24e4318af1220241084104a21c2c9170221241c80d08a2ac5d08f2944bc7d29a18629c8903e8bb22654ca693b3125c49c88928c8da86112689420750f9274a086d2325244386928e619171a224c408ab122294d5)
(k 9 31 0x14a2e4288d50d51c93b4938711c62ec98a72624a49171792045691d0d227c558db0721d4d084880bb4949142c67a8236a45cac8954c42251b13310b4945d1411f413445171282a688ba0e36a5e4978872364c4d111f3544cc4bd4115945ca48d158424438d7936c23e97a72099a625257928245d1d10220c7190f0be1cc3494312621c951a22cc6188e84aa1e4d91713142c2ed250934bc5849893e262ac89c94325e1445049124e4484c4912bc25451a92769921aa19ea090b1da1aaa4852a6236c1c8450d21d455a7a2920426a893332294d09892e22241c89f15636c348752740c92eced2e218ca392f23a136558870712bc3b4751664e4478cb12236c0af2243eb324e4648688be1d48794a23a568b894e2750101c901474b8898a4a202528fb14e1e4ac93d1023541d4b91a245c4e9421792443890114e2748b8b9464176a18cf1ae4dc4f92f1072bc4e821c4f922274ac98343c328b923e5042e4d108f8bb1c4768af0c64ec6790749446c719662ac36c2ec59c751229294727a11e7684f9122824e852a022829789d8cf28e20c4d9a2938648979c611e5d85d9aa52c8f8ab08333c49a2e28645c92a3203920e46cad84493e4d90f09e262768d115e33ca091f30c296988c184ea36618d10c31aa2781c9a127a274198711a22cc64a4a3068085989f3b4202528cb13a3b44f95615a29a2cc4f6bc0e460ccb10e3445994327a5d86497224a2cca594526654c9d9271765a4495432c651c8b892ab6102a68d7196a08448ca16619e518a512f2ac3448729a2846a8db15a2e49142c0ea8589b2024bc4482850b24445d491da1b6ac8cb1262625ac8d8db322404a501c942295711251022849d0ad4e42844883a14a8c8b909b3442450729cf9))
(br 54
(br 86
(k 8 26 0x10121632ca191b13a20cb48714d4404a0a3a2449899512a59c85863166809691422248d94327665420c8113b5049893910e64829cc94643246192f5c42e453a2e4947d89891b1920f2809711121c45094304494e50c8c96927257c9d8410e25c48085228614d3311b52c0f253a5e2a632a53a4a1b6488b584097e36c6495621c4bc1d525156a083aa2e2364eca09492a64e436d4723a45c87887a6a28233d0730cf908b9922048084d11e2288d9190c33244d92522e11430d0b10b644958518f95c45d829922584d5)
(br 106
(k 7 24 0x890859922ce449da5243499124a1e422493922558af13a23e7c89b0ab2928584e8bb56413a4897e216156778871364a9a21a22ad1708a143344ac9f615624c42cc90a31e41884e8c62bc4f86926a6184d4ab1363e4498448ed2443c88bad22bc228e209d3444d05f93a224768c31412544d8ea1922ac859271f645c929330e21a4a4ac214910f28c6043cab26249d22e114e10a31c2112384679a2408648e12cc38519)
(br 101
(k 5 17 0xf92bc3851d25e6248b88124a4490b17e564384592723e43a9564644f8db)
(br 81
(k 9 28 0x1311025c4f92f25a4ac94128668840b125842ad3912f26c1072aced4042047508a174161244a191b3b4ef0ab474204b09892864742e8ada727083c89c8e11c64887521e498408912b26d8809614d46241b15049d1027c8872725a4228e223a23a70971342654c49750920a4389252b236c7d87d13e1d4590859260ba2048f8ef25e24c8e9861f2559312c227419e5d8c316626c19e7c94e2ac959611de3a843cc325e126999c22024e48e89213d3844d9272166541a94324a4c4b089d08920422849344384858931b614c592840933451d08395630c879490f2684c485726a50c4d90b19e36c4f9312367692a1ac5d47c18d431c244c9b9121646b8bf0ed2cc11d311422b24084508930c1347687508a30d6110b38c2723185526220c4088fa165385e443847584618630d429287a662364e485943133284438e31261341a9615d45b4619711220c6858688f25a4ac9610d1134228812622847107721650c299590a14d453875161524950d128654c8d8e11862868583ca5e8081c89264838c9d8db1f211543272494324a74641f2a091b25e4742f2244f90d4091504ed1b69c89c9255247d8a70c9282b089c8816444f4a106190e1125d8a711e0969d883122274d108146409e4088901a4ace10649221c83a89b09647c30c8719220c6d8a1124b9)
(k 8 22 0x508648e24f4768811271722fc6da8233c60480b22172b09490812025045c8cf0ea5849d0630ed1c47d91729229c4083506726c8089d24414e45c558ce26ca194129249c9e8ba0e26885389b13a2ac9e9493bc4e8652727081d4db2843b5610bb1c4275410f941c14c769220f912450b2a2721244504e9c22449c9010e42e476902176236538ba07e988978e117e49c51d1719e20c5d91b34441c709264641c22e4f95648f01e48f17e36c2e88589b9862e4a592f15e20c23d27136508873e423cd11272ac3e51b08f3bc8ca4a23e43ca193b2b244c8d88722e5249c8388ef344508750ef4744d90b26246495)))))
(br 72
(br 106
(k 7 22 0x19c9f0772744384f8ba1a4c8876ac21da5593d10213a5f8e119e04d926578ab0931c40e25589d11e20c1c91719e18c4d8aa13a409a21791da558ca0ed1c4558730a21a43c8291024d47094a09b126286449a236c6792727a2949a8e14e43b4858cf10e47c4f88f1c22fc658891561568b8ea0b247c8589d10214c678bf13e36c5291715e4a8344ab05d24c3c8770522743886912a1d4299420a65689e93323e4d44d89f1b63b4fb)
(k 9 32 0x9786d85d0f23224094e4944e897a6a14a4494129621cad0ad4e4f9141254148d103aa727089f0ad58446456a9a1b62b49289b1564749a9421da13e7c9720c6344708db17e44c9a91d23206c14a860db14a23ca091f2264942a95a4f43a94922e4c44d8ab2c246c4f8ed1a27d87d0a71c22744f8ed0db2e49291d26a298294a1172344559011da3889319229a1de6798309357c9d93717e1261f25c8cf24e3244a92b27c2bc831f61da3bc9783899233c539561565d87691e1da2e45387d36c1b6538b92b4524a0a2e8387084996133c174550e22549285390b26e5044982a9661da578bf05d24a4e4a790729a2991303a94e6d829d0b29e4ec8987924e1c45f9394bc8e87685d384c907124a4385d93e07a224a5095216174928ef2023e4ab0b214e16646ce10c62fc778318aa254254ab0721649e90223a3e86502720be83a82769490b2216708a12ac14255a3a2ee41d2f1f21da4093b2b608349c319131493bc8588f28621ccf26623e2943287d2024e44396614a5f87094e0ba20e3e46490b2acbb0678ba2fc528328a73e44e4e10f9284649266883e4ed1c21c49d07c9490f253c4f8ea4d4ca93d09a2848e864b022929c8db322344504652e429cad10f23e27c5c9f622629c9287d10e2ac52a3251823a76907504d089b26a45c21ce10961543c89c9b6584c49311892950b26641c8e9471b63b4418bb0bb50c598af03a21e7094d08e26c2a9f21f41748b90b0a53e4988db2c24d4210631445e48113a0e1175491014641f2528ab0522ec4e84b2be504a68870f91748b8538a65685f91729a36c7d8ab24a4f86047094a504598bf08e2723c8db1561c47d8530fa0a4988295350a61f4aea020744096129a524750ab254cb))
(br 60
(k 9 40 0x27a2161124d844a5e4948d96713350c938ba274655311927c89a939174c895d256ac9950b250c1a9692923bc2a8db08a4c46ab02272a68410a20ba38833a3a262268389da12613642c939f2204354929da5344e51d0ac9aa268710a494629cc90f911423a508aa4c4d10fa19417638c6313a56842c5392f1da5649290732432af226209d08dbae53a163b49e8893424d49c92f13541c63d9b13557ca185383195a2784e9aa10e45c4d8d513e0c4a68ed29213621cb193d1aa4ea4e1696842488925e41c9cada12733c8d8c31da0fc498671aa42c248821312b4448a2262649f23bc3292b1d415e26ca38db13e768ad1aa4ec8b8550750933550b0751aa938688e24f44e8a126a4a840851a6225445c8929a1266a9690e22743e8ed0a23bc28d7929426229a569493242e8a126a1c4478d527ab08584648ed4e44e4479a25c833c6a93a22452a320ad1834c4479f24644e99608593b16659d595845849e88146c13e3a89d2ea624598815ac3e4891694ac3287d0bb32c32d31169112a189aa320fa528b094e2ce354b09751b649c8991f2c61648d8cb13e2945991d4bc3e54d15b1064f429d2f1aa3443284d1961f539159272768c900753957424860c751669a889062344ba855102194529727081261366191b28c5d0e2095992a692a14243899a861945347d0a7144146649a21464e8690470ba50c979190721c48f0b4946464649c229a3448c8870ba38561095a6a49c89870a3651ca69430f926c8c87109a1943e8ed4e412a839330c326c9394723642c2294f10e06528ced07d3845394a1c229c689960d219e3e50b24e2742585390632a4787108f21c475190c926ca184c4f919250c4d4a718c46c3e53920e50ca106491d1b618cd784a89e1d4c30c35ac174cf072a685392753c3e4bc89b29a21ca52b501)
(k 8 27 0x448a594620c494ad1aa23c6d9f21f2708ef1612e4225190ba9f22822c8c290111720c8392b1ae43c2ca925549a8750e2282c49190f94c49286a9912b4714958590ea1c4a0ab21da345611411c235469059089384aa8ad2e50111e5542593b22e33c288d112b4c4bc87c93650cac8db14a1d450c809350fa1d49891b1aa7089a9de5844d5191311a41a43a8a52e5b11242248082c9f22e4a112b146224bb22e52c4992f10243c204a097e35c5683a88136c439f214a2c8ef10f1129a84483894a80892a9215a32c6ab12584344b90b94642326a9c20659c287889172344ba8d506a9c29587111f5043851311741c8c8a0a4a1c26b8ad1592842249a8a14044966432a62449119354125590d55843a8590ed1c446cb910b494384958b91bf51c658751ae4d54115a41c509310c31024cc5c8a71a24dc6a88fa0e2844ccac90716447c75065494154928d713641c70a8214152d173e581)))))
(br 156
(br 60
(br 186
(k 8 23 0x9520e8e9471aa1de41ca39a125e44c8d95d14a7085ea0a23a29c584bd24a6044f9490da234529912e424ab28e22ca3551f04a931594474b93441866886d15a564528bd24a4145c94216b25e664348854747188718f33ca986aa8e29492a7a1aa324539a115a27c528bd0e236c890439a224c4d8e3302214648a71250fe1425e8c314e23464841684508a720e26d3d23a0e44f9591b632c8d8853843281aa6d91d1846194a24a47c93a6217a2244d1311a2b28298c32ca5b4539812b4f904988e986688bf0b247c9285197227c829a10e22f4478cb322354958ad14a768528b91964944487115a8c84bcd520e1c45188511227c384a515a29c4d87084f9f233c518479367688da6215a41d270cd9f20cd1311b04395a7ca860cf4bd2b1a246501)
(br 141
(k 7 17 0xa30e115a24ced0913ec5088e9a24c48c83e8ad2ba345012bc648bd26a51c528bf1422b47d8518bf1f65daa62323841c2439da8282fc7192635c568b31de4bd3b24a23e3bc8c94e14a202a38579da26e5188c90a1263849a91947c1c2af91920a478a38fb23e5d88e9ae2ee57ca293b23a23ab3a0e23e2da9ba7a6182bcbd29e2b4234a70e23547c88f9421c298853992214928494e326250c7094f2beb08a3a32145384a192f404db)
(br 177
(k 7 21 0x1863b4f94749893d1ae4dc92848a3e3bc2b4234912e49585089b3443548f11f1da80880a3213652c26d1d14a2ec9593b14e36c8c9c222613e929910fa1da6a8a123223e808e10ad14c1fcd125e9387091d26a3bc5d95b2d21aaaf9432764ac98861a322e45387120a49849c8f97644ca988e9b6384a589b26e4bc9588e98623a928768e119e9d8618ed2ba47c708ef11f1c49d92b24d071250fb44ccb)
(br 54
(k 8 25 0x3551d0e221c928890a13e436c508912b46f5052622341acbd0510e25c85cab20a3244988d13248c8de838c768db6f51d23e464e10499a212676868a5e2b4928c31f6838e79190d520a9a9250a72b47d9374ac354cb1463e428d592d68e87109f4c46d8a189b1c24c4aa95d13e7693726a38c14e978cf11a50c9d8e326e5c94708d1da6a87c91e1422e49a870a0e0d1234508c33e4284710e14c51f0a714682850870a5e354a38a71121464da02262404ad070a0e09123e2f51d1da11ca32ba23e388e31613e4a38ef16641456851a626489a880a5e1c28293115a9586899627636d2512546587)
(br 79
(k 8 23 0x23e50a6a61cbc9472764bc769d51432148298110f3242445115e32295882a620bb17e33cb0b3229c289250fa3252704da628e89585da26284ad8e314e28ec38c39967543e4d51872146653115e26a8f8c3a3a7081c93b46407147c9792b28a568539c249c3e87c94a1f2578a1a328086199e4dc999c238c41c7d0e21c2c385689a2baa39312764142845c8c91221f5250e14743e45744a9c242826ca122421519030d132be528d095a10ac38388a21a48c86191335447d47404578b0830cf913638ca991d30e5084d4890e22bc82b0259449d3128e4ecfb1272a64d45e8b919212ac0841016a022e4648e21c29583251f5744055928a2bc5f8a1a62414929dad28644710f94bc9591d27641456841599284288af10a4c43e442887a4e47436d1f15e708245990b9384288a11353e49d94744c0e48ea320a54d4578ed15a23e44c579f21c229ca1405bd)
(br 222
(k 8 21 0x4041441f491192585a517a0a2324658d511a68849cb95744d54508d2bc515250679a29883494226a605050d14ec8e9132b45288f91d21c4c4c91a220a4993b11d4bc21c9a864b3234449a1e0fe3449d966166a28c197e1da5e88e86da4e2146593b29c4cc3f98624e30d2511d30a579f230e8c8b6833d870bb266899195744d49592f40433c3f8999de4dcafb4a21ea288391e4f4414ed12f51c41cdb06a96d2624d5a528a8f8aa95e085226a99431aa2f4439571a24f4af94727651497a4e2ca2144a8bd4742bc44d2f32ce1)
(k 9 28 0xfa4cc528bd286244809350d5464508d126251411f4d48c9d527acc89b26216b6651d1192bc47d572964dc3852b0d51f24dcb38d12624f43888511ea288c9610bb44c8e89e95e829860429aac391d28aa388e94b0fe2d64ad0f11f51424d1310726c24c61a0215e4741a28794e318439c649d2f10f28e9d86192f0c328c4d8a50c3214579272a625e9d848a0a4c48e9da0c9474a58ed11e1c43f8f92867541f2ae91d47c4bcae8ed4143e497a6a23e2ecb5a8a23a9d88e9f603f9f2385990a34749793b4cc43ca1a620a5664226cc90517253c8f9c232473cd110a4ec3bd314ac1351f2a6953106cc83ea265149593d035b32829471994749788f27693870945464cf0c30c32e48c8f92be9287699623a28a7092520e47cc89812623e42d6ae8aea0e54ca68c9262332928cca0a4ec2851d042a3ec385694551da11a14645742bd0528e4ec7c8fb23a4943893130eb2861c57a6a23e999314041c24051f28626c8292523a17ac39da6d86785ca0a0d13e42850107225e3f88d1728f88295e4c41362b491342414a38511861f2988129922bc9d8a147453c66428d2f23a898832be4dc6b8af28e73c8f9c225ea284bc3fa3e50c4d8e109797a9988d12f214318af2ee54c50ca98a5a5e44cb4a3a0aca3e9aa56226a285da7683880a321f2ac9472ba514c49652be50c4687c8fe1769aa3e0ea959530e14144d84d4e1464414af2762027688ca3a30e7d9aa1430ed0d116ca314e38c6648311e226b592b25e678fb28e26c9da4e25e6587c8871c63b525099a5e464465052622325792520e11a404508479c24645793124a8f8cc95f2ee464b09312a6332b285ea4a26a7192f27651d270a126214270a3a08d1aa3e51f2a64ec8e93120a494ed36da5)))))))
(br 66
(k 9 23 0x1421613b4b8992494678498db50c23a77a3e0c22da768a71561724991a1866892b0ed28624d3109b40430c80a3223247c5c91d1ae28e619c20ef4742e450a3e4148c9372564c4689011da2ac7097623e4bc498e319e20ea18a1a264ec3e48d0a1474328a71014ac4753117224a828388a11a277880a321a2294618b93857503bd3b324a79470ef44c19e8ea861c45393712547c2842ed434f4504474db24a5c882865a3a9880ec8fa3a7086a87d404324a093b1c28c84052f20a4ed2b08fa0e44cd158c0d5385791f61c27687111d2e48088f9a2226474f91014ace147cc915a4147187d14e2847d849972202958979a2202aa867a621c2618c220232482a321da2e4688a51861c4778cf24e4488e8c90bf41c8990112a2849593120a2028c8a717232c41c899a23f88e83f9f22e4e48ef20a465250ed0f92449284d9a220e6793123a2024a8ac97230c49d6d2863bd3d4f4f96f4ce8ef286504bc95529a37ac296d0f9384564a08ed37a8087092a1928c8384d524c504c294a2925c84d8e11da5b4d12beac9432ee5e4564592da54c4a856a3a30c779312562da8c87ca4a24a828a6a921f2c2b321f25046a8e114e3b4474c909524c26cd10ad30c77880a624ac3e5252321f2828648e120e32c5592b226468534f94f45caea9995e1f63446185593114a15e2cca19f21922b52f1865b42bce10c334492848a0a768809252844755f26e194418a115aa38ab23e23a898d12022fcbb0910c9126354448f93b4328779a22845f90125ea9824a4145699251ced4ec30c7c94e20249d3d0af15a284598bf20a224538fb276718325051c68c84987098647cb90ed2024f46a8c904f4945c86514e24eb691936d1b)
(br 141
(k 8 31 0x3b4d51014bc5c9312321da9a8689132b651c5d8bf17a7c86aa764145987788f83a87d112769192ac8088f8ed4bc9d88d28c47ca385c9de1f2838c211a172419b61aa3bc285471b65143b5070d22cc530af9aa3e4fb0a30a3324a70ed1b650c7793528a4148e87d9aa4645c88d1425686893b2ca1663e8518d126a4c4708b320a76898a7a1da5aca98bf16628452a021aa3b455a5e146538ae11936ce30db146474ad8b317e2ec978a71c64649a8bd32c36c5e85127aae9da4ec5f8af26a354328750ed294a986112a1b4a291d11a2e4778c91423843ec6d92f2a656c499464148c90e1f214a2f4a28bb136a393b262414508b90fa344a98e114e4784dc8f9564f525)
(k 9 31 0x23e23c878d10e24ec7c94328e26c568cb0d135414a80a2623e7d86491d2e424d311611363bd2505f1ae23447c831b643c929431361565084d9f638c29851972172478bf0e12cc41c6794e1c629ccb15a23e21cef1b429c4992546430836d3515626a7087d20a23c0e4a71f625e4d83ea322326588ca620d67783e53549433c779aaae844cd127a4bc308bd0fa494648bf1124ec26ced10129c5c8e316623c8287193e32c8385c8a517a3246a86126e404ae9b6156354899772d64ec828db5144951911d0e13542991313e1c4354cb11e2269287ca8a1f298856a0a46413e7697219e27d070ed23e6488e88f344430688a513635c509aa29c3893123249ac623a324989011c62f47d9051c2184538ed1f20ab1d4708678d624c3b87130e1267789f1f626ca30751aa6d8708c914e36c2c8951f6146509551a20e24f50724a2987787113e1f44a8650713e4528bd224414b90db23c324928b914e1f5190bf28c449190e229c149553240891f1c64f45848ca02254146359a224e0d66889b17a21cf903f354354519de30e9883b4d14942025594223e464db0931333248ca0a11a26c8290f1aea38650a31b65c8354871f6478da11d2942aca69073448c8a711a658368fb0f93b46d83f9724648e88d2b4af))))
(br 87
(k 0 0 0x0)
(br 162
(k 9 25 0x1192b49281727c84529a5c5250ad464c89490cf4c4611c241c6581c91935447cd10ab14e448112ba9aa2846142295a32c68a022ea26882850aea32c988954f4192979372765e48f88115a5f46887ca62216928b911a1aa9e8e10d52f24f50506d90120c6a95f5346589ea0eb183248d14e30c559471c224a8c8950e32b48f8708c94c4414d10d12243e5010a13544153d46c2c6216ba89f3245591b08726c5d9590873e42ccd11b624c7090527a32c8388f14e354ed05da9224a12b3550b21e44c8fac610a5088b9131c64cc9591f2863388f9660d13b53114e1aa6580bab19f2414c89811424d4b097a0bd354e11311a22cc6591e11e5c892a321025682ac8b91f3545694311e4644f8874041da808d141c226585251da2f46891f2ca4f4325310ab32c324b926a26a83850a020fa8c85c95a8d9222b22ac938771ae2fcd515a2cd3509651ca089309da4a21c979471264f4d114928222579091204495310ed2e42866aa321566789e942414354232598bc8ed46c32ca71e4b89410bb1de43c4f95711e5d49791b1a2604214a70c2a48aa8211da40468851292ac8769350d41a4ab05da6a44846c852e42ac29d3541ce1050485a4a5d8be9ae24cac885ae220eb194709f4bc15693a025941c53510724e4bca391b44c18647a0a18627cbf97107258c418870bb0bb27c67a4a1268d96511b414408499ae51d1708112510e76853244564978ed43c49461a3211320a49c7d9632ec9b85da3649444cdb11b21651c8791726e7692f1252fc1c23c8592cc1266b92f0421a44894710e3ec4d8c323643c6d9021021028b91b21e51cd109322e21c9788f122184298d1284d53e49d)
(k 9 30 0x665353024f45386126a978b0a3626a939052ca51c46d3d1da3c92b22e42cb8897ab225ea49c2164564979493444bc8d90b23e4f4768b95d412468b1203c8bb5e4688ab2166248d9172827094924e47cb8859354042ac9121c4744409793126844f97122e36c9a8a149428c8f843857cdb1863a8ab0a32165289f08f1445fd3510214629e508bf12229e4793535c1d4898a558d250bb13e11e59497afe1245c99135256428871122122295711c258d0512727624aa191726e4bd1b09388520a518ed18658c8fa1e51c28d4109287f47cac94115349ccd93b26e2fe998e11a23b497847cbb122a3849d2545c35c4d4bb42c4954912f1832ed1b13d1434957113525e6444396d1da2949b8bf0b349c8f8d122e5c50f354f913509f2b24bc9da6656c6b8db1da46c35d1f0cf58c2ec70893a1e5648d92f2c6524c0a7a2928b88fa8214eaa92b1a283849424ab0a4e45c7d97928641c3ed1323e22e6b8ed12f14b47c8b94f13749c4d8cca861b65d88daae35d3112f22e2fc8993368446c6b91720e3ec4496524e44cc19791dacd842d270874bd0f12515347c899496046b450d6151c36d710fb1863b4b8917504f90c25684c4ba87110e2aca39135642b270a9257c828db2e21a2a09891121643552532c45c4f8db3e43444b10e23e3f89b1c21f4308c32fa42c8ba8232c879131414acb390b224598351c656c5f94b09654cb896129e50cc097d1b643d890f91e452555047a8227c899713025545087951c43c5051723e50c3cab2043b122ac349126c427d431962b4308910f20aa0c2438713e4054630f949c49caca2e0f23a824513384b0a6a26a1a44ccf928e5548f835491504a492624e988a99172be51d1b09323e2267c88724e30c6589a9da55c6885929246d7940430c859350c30fc9995928226646ca50e127c2b4cf0ad6248b855d0b1862ac679172b25c5250a51022ac8d92532d19)))))))
(br 93
(br 138
(br 112
(k 8 31 0xcf2c213a2322485d1126746b93713e31258996121564348f2658892324dc2e91d11a24c6b8450da1648510f4e415c4f8a323244cac9891622244e54527e58cbd0b128450d5305a48f45c9f97927224c51a3609d11b28cb994123c9f92b2b627c5391710a44c679212b26188d99226e5c846c852b20f2b093923a27c6b8a117a24c619531725784695605d1921fc4888713a2e51738c15e17a6b9191922745c88ba8e67cafa3617c6793f15638c8989f14e2364293936c25a8d95309e9464b49fa3a4849989f27235c678c32b2504539473bc57443c778b94849183c97a0fa2e8ae94224445c5ca7a24c30cb1042a2e8d86251721c30ca307d36c46cab10f324f3042842a422443e85d12130c274b117a4f48d8a13cc3ccaca721868e8a2a463451f)
(br 100
(k 8 27 0x23e0a13cc838950cf474798a114e36c578c362d392fa60d5129218c515472664dc9d91916348c5051713742c32c50caf202544b29452564b4b59392be51c9f9590a333c8e8a393741ca98c313736c4e52310b3cc570db0873444eca30ed5649290b232069214cf0cf13e5f82149123428c215250843443686208393e42c8c8b324a25d4311a20868986144234b115b2aa48c2c44da862cc6790712547c544593cc509721962869894123e5449c95327628c6d91938c0ab3b4cf10736c28ce320230c4749b28e32c8c93744c2fc50c579b617e658ce98924a32d510bf44c2ac9b9231b69c87694622e538928a73cc1c51919f47d1b)
(br 140
(k 7 28 0xa193b26e2ac4a93312628cb58bd42c1e52309da4a8d8299960e2a38acb2a10f495892c42469295128632cb8931216b284e885a8632c5ea821b4216589232442496127227250d01096a662242c4af1962fc8799710f4941f58714721c4949107d40447cc33cc53885)
(k 9 33 0x5689d0bd3cc559532763cc65a925744a9b120e1c42ae4ec3cd471962d28b94f4844edb1564ce83195a24a2753700915a4950b1590f426ea48770ea3ec6787d15436c3495622e8d80e22fa3bd3131247892a362b4791565e818d3b21e0791f6a1a2e07936c65a8e2545255907ab2842c8b8654945694912a674911172420baa48fb2da57cd8ae213a12d24aa993f0ce3b4658d25f42b53728aa09622a60ba509122b626e65a460851225591b4744949daf20ab475391251e65147193716449450c13e5788a5f4bd8fb2da1fca88798f29088382bd1748433d331e62c51d08d29c13a8b890a72618288b126c0f330d1d15a7789084e96247483a7628209d36c45d1d1332762749c9269087f12126c77951122144234a72fc47490a460a0a0e469590f23ec53951332122a4aca08d1363885115a244555493b42829c93b072274a18711b6276589461de8d90b2e436c618589722749b8779464944d82c5434ec4949b8ab42c21e3bd255c41b683847ae28d88591d32c21e85a460ab216a097d2e228c9885723a23a8d9610a34e49d83c99e48cbd0475892e46782126e2aca0843ca31de0c68393a584499390a21743e82888f2d24a88589532c2829c97a11e1462f44991d4e4658928f24884e8a313619e7d8970b94941245891e0849085119645c711420e244c908510ea25c5089d0f22c8a891716226277a360fa32c8dae2768245391070f2a490a6887983125889f2caa19b632c42845cdb19e2ac538c32b491879936162b595113712248c22855282624b08690b2484368852342c57d0b10ad57d710c31624e88e8cf28423a448689565f49b8e30891646587d14625450cad1425845884cd691a2489233325e830cad5e4284a89451c628c6587913a2c5590908db2f49191b14632c3889515a282488c49a22143c96d4e501))))
(br 144
(br 60
(br 124
(k 9 30 0x41c710b389f0c32850729e21e8f87991f33c3cd311662a226cd70d70d224c7089b10e27c8386ba2ea186792324a7d8518ad20e29cbf0cf3b49d1a92f426c5d09f1ae29ccb14317e44cb394f15f47c174d71253ec6d8308939e6678a192648c23426d4513d50c9392526603e678cc8fe47ca88ad41c54c9d88392511a385bd55c43c515273b42c4439964782bc7097a2346599920228c36cad17e27a6795b1da58c8f8a54e40e28f89b2322a225aa390124a45cbf91f0fe8394311a53c4d4a894311e2f4cb12320e4988f94738441c47d5f36c20e6d9172fc47c47cbf28e798a19da4ed1b032cb145c2bcbd0bf36c36c9f12a284428a338c35d171e650c8f999126194958db29426a4a9862cc50c9f09a14a808ae955694694768ea1052543f9352ba26c11ced54428c768a610647c654d707f45c598db14627c0e4cf1173b4575274cc27c4388311e2cc519350723843f8ed232695570c31da36861a8a1da4683a95112d4cc515610c34f455c5914553c14c4f94f19e958c29913b42cc76a6a37a1c4618a51261dc4184b93638431aba4e84e8ed1694f445ce31b630c4e51f4941ae5294316625c4f91615e2ccbd0aa8da2d2968a89350e20955d1551344d491a0212e928aaa2e2ba45ced16110e4d49d04709d544aa9392c6ab88d2b4d5)
(br 112
(k 8 32 0x10f22e3ec4589b27c4487523e5147188f2324ec9189314654c778c31ae13a35d1b1312348e8bc8c312d32c468a73222e82bc478ef14e27caf93b36e28d2d0da0d4c284911a414be91d26a5549e8252ba38d690ef21e47cb914533c45c0c64e84e91a54c249e62cc5785c94633c51ccb23a2c4d117a16248c58d572a2196124ed04ea8a38c9591f06a17468a0a1965287512754c9d891830c8f1c66a4ad8cb13d4c51723e8d89894327a3444f452b8a4b40d4753cc3bc5923ac48cc91f24e1743e8a51f638c294d71de28c678cb1da9c841443af26649a8932d20a48c8631163cc25a4ac6b86523258a1e4dc4f86b9861068f84d49daf235c7d07d294274850879995e46baaa1a29383289d45c464a791f09e4ac3299931249cb488522ec884123a2ba2c83e97a13a468294614e424c1b44692e2949b83a88d14a8b88b9c62469589b047ab24f879ae62f2618a32e4d5)
(br 104
(k 8 21 0x3b54913a4143549ea4e0488d117494659051071742887f0b695d20e3a92a5a4234891452f42364a8891429cb120951865789716629ca988911a284519a5474388b909d1e63b4598a70cf2f44a8a10a117c9686792d246578839f60c641c6785d0f329c579172462849c9862723ec9b0cf272b6824a4693a65ab20f323c4e88d0ca33c9c91d10a28c8d9071727782b2439e6146829231b61aa578c31251aa4d87d09b234498928ba1369683552d4745644e91b2a25a4ae9272864f42e8d525a3889288eab277811d2514732ca79432361744b4d52d2768355170cb43c838cf26e49c515b1404b1)
(br 92
(k 8 24 0x4d86321430a42a724947783a95a27cde88daba4d424c530d523c29c8d28a1aa26a3a83a95a0a65085387f2941d49b0f33bc4f88d08f1e69e83ccdb03b33c6a89f4746909e8252ba5f427d0528a15a9a84228a468a102435458d3d1c42344d077a0a20a30c690f327c5289b0e24e829c9da365181c461224a888b82991624c5089f05099e8389b08a30c26c5691e3bc3bca308e95d166a48712a24f4f30d526a25c5089f12611492a8a24a4686787127433cfb2c41c42944594f2fc2c4c30bf21424c6188926c3cd610b123a3487f0710fe4788f93523445ca3a4611947d0503a9e6778e30618e220a4299e0c32f2c195d29e5aca18459472ce1646523e1629288d1794ec23aa8aae24a82846a562ae919aa22e48c929f611a3cc5384d0bf26c3f96d1de38c1d48f23e1c4519454e559)
(br 140
(k 6 17 0x77a0a51c9d8929861e667892a2e24c2f4db0cb48c8d8274cf1de36c57a6a1e696823cdb38c4d435d2517a414a291714f22c2955913e48c36c99896a2e2289291b1f4d52c442895)
(k 9 30 0xaf047a6e1e63886317a48c49ab22a69388ba6a12449448cf327411e7791728635c678db1251fc498631a425a3495a186a28da82ba6a8382668291e9c8c48829ae1c449a360e20c63bd1b2941c43f8ef4740e25188e4dc4983893e2945792d151274f324624a828798c64d43cc3cd170ed49c6b8a299e28a8299626a25a8b89aa4649c9ea0e15922e48c9aaa60c64e8ea19e25a478bd24e36c36ced17418c6d98907f0e2479352242244d5171ae8d84e879a6e35c8387999e778a29352465b49e97d1da415990ed1de4cc6d87119e4dc8b8bd09d414ad23a13a116ac95d10f0e292882a3e33c1fcd71794cc4b49a9456642fced22e49cd51932ba1aa5751b2c62764d52d09f1da51ccb1433cc46d5112d28c5641fc1c55d50c8f0d51163269b8c315e58c2b95112d28c2488e2ba3549687232657457951236be896b7a2ba779275a4b110722e49487857441ccb5644391b1aa1aabc858a46799550d51d43b50512629c7d8ef12324a6b86a95a2144489b9171623bc8384993a354c312d23629c428ef17e27cac88947432c6b86b9aa224828c310a52861a722549b04989d23c45ccb0ea28c8d91d15a3ccb491a17a12e10e4f8519b646c5791d08793e2fc9d8690ea0e48b9aa1aa8289b2c450c7f09d2349c8ef38c2841166a8ad19e614be88d1363cc33c9d88d2bea29331da49c30c76ada196d48b6ad228a8b876a362368e93d10f15e968892c4224852c24e501038cad1e64144989f0a897e928769b630c5185195933c494d71434dc495072360d722e3f89b09d2c649c9f0d75eca884e8451161f4ac97326e15a49d232fc21c8b99e13a1743293d0fa3b4af3543cc23c499da77845c838d71462be45d591864d8cf1b65b4808ad4b43bc45d2d474b110a25549))))))
(br 78
(br 92
(k 8 25 0x9a82595712e7c9231171c4752b48b1264cc579b6162ce919072116468a509191a18423cf90721b62393b2324291b1361f253845c712764d441cad19e43c8c98615e23e8da0a10730ca30611b646c618a738417e6d9c63bc3e45287113e4d457c23d370b66d9230711f25f8618bda6647c4489f41419e3a8c32b42b49188b13e5888f8c3384f311b21e25c5788f3ec1d42248d292564578cf20e1e65891b072688388528633cc30cf91f611c23439286464578b11c609611c468a889f09c8c8a533c17e7ca9e26a2fd2715934447c504a4a4e5f457c1f15e53c41d7325a20e9b8719374ec38c32a2e26a5383894a33e5cc390e32868285f8bcb3e284358a720e2246336c43c688bf26d25)
(br 124
(k 7 26 0x4947508f36c47ca713e5f4458ab15a24c528a307517c51c939da43c41d171073ec719190cf21c55c404288392248c90f0ea24c8b9861121d452867a4e6b8838d726c5f808c2588b1c441d2711a464a9845a8610e568a50a326c2b4310ad0e29185f9c629e8d825c1b2467989f2c46a85ac478a306330c719aa146798af35229c4f8a19b61aac88b131213e2ac8911746ce1)
(k 9 27 0x26a0d222c58a4a48ca085123c28c6317eac828c23cb14946d8d720e2957908d49c41c58c893445648b89314a4d4918ed20a1f882a360479126884205933cb88a51364d48289f32c11a30c890a241467943143344be8ed14a2ac98875162708468cb0d4294a18510ae21c4997d20e4943a88d1da0872347789b092384d10d246c850af0872349a8e11366a87683b5892344f8a51622b24d9274041da354354cf09b23c8d89f2c4186348722141946d0ee4dc3e863047aae6a8d20c36246aa360d4354af14e27c10a65912312879c20a718641d891da354a306596241c9b91b1aad8851cab88923630c768bf2a624c83b8a3085191b3bc3123548720e104518290c246c15e709272c41249b04930c51cef0d5162184778720a2558932b2234d10468c32f643cb11ae1960d26aa4e41c42858946224a889b4942ca922461973448926a1d4504ed19632a234559352f23cc619c224c4f876a021846a8b167423c4144958410e2254908d9c221c6a8b31f6348f31562364982f93619e2c4ef08729c21d3509b149384c32021645095a1361072c46a8851253b441cd11460ee798768691aa2949a8620d265834a460b64f868912ac84495e49c2c4459010d628c418bf0ee12c4d88908217c3e8a51a22bc491ae38810e24c798568c61ac7787107220c611052925e4a799d35a5749697d1f48d8b886a6249283547d5641a48b2c40d26a88b0925848d8ad0ea24c778f34d42c4ab0b1072528928f330c538588438a08ee1b4bf8f31355c4ab9492b21064592d06d4ccd50d5214c486a8a39163cc998851c612e658ab1de1f4690692244f86594e15e27cab98623e3bd1b38519)))
(br 48
(br 141
(k 8 24 0x45c4695a4941c8590b115e7c84b9425e46a8d115f15e5c93b1a4b08ed26a1c46a8b92021352bc418b147cbc8592263e4b99b62da918589350692846884d97227aa1850cf93ec3543e54747c47a0e07525c5189b12a6a46597917a21c5b4a71f27188f89b87c94e17ccdad223c498870f92945997916212eb98d51a248c47cb93cc20a468a31963cc385372a629c5892552411d3e5071725aca993b1e61422e53520a354688ed2023849ba7211236c5ca320692c48b8af0e24e4464db08f2848e847a461629e8318a522428551091962a490135c4144d4d50e25c44689196232c494f90db38c8097e1da2c4ef)
(k 9 28 0x588cf23c2b41c4930cf23c4497211e9b81c4b945c6b85c8750fa254468cf17a14c1d46526e838568588971d49291717a36c2b47114a18c49047942b08448ba1621265c85891e3b43e89511a404368d13542b42b46d8ae9aa5887d24a1b42c8bd12a2344490114234433ce10951627c86d8e15245245d2c2a88464cf08d1a4259610c6658388a119d3e4708ae2c67182e2878e23547796910a10743c9a9431de504b920221e50c588750fa70823d0f17443c42a92172b085c84f49428c52838a1e3bc5385c90f2b43e84792a04f355791252148085c9421421723890f1de51c9b85d41c2b54910f5843bc879c6e78d1061972344508e322421e3b44f32c8c88e8796214a23d070360e4918b313635c2e8a71de0c31aa3a8b12d66dc7c8a70ba7087d0b32148087c94221eb085c9a219e214891412763cc8b89b494354e313721e3b4cb07c28245c8c8932a6514852023849b8ed1b73cc4a8708ae32c328d10652c47185299915a504d50f924645c769351c211e798b6a3228a6592b038972328db85ca8292850ac22767186dc1f355b114613c374b40ea12a6aa3241c9b88d0d51a42c88506929453961011c8f17e25c2c4932b4538cf09b294b90691741745c9420ba294174b11c229c5f89511a7c85c89b1de29c5086d95a718538589aa23ccb14935c2c4bd09b15a30c528832e21443e8e311a2544dca117a3b4388f94e423d0105c962688498a51c6448708bd1a22243888f1948b0930f32e49291d09333c3888d1f21f426a7c9422543285f8db28e33c6186310e26c4b8930721244687d26e48c4a9621626588c94a404688bd11901d54123c498e109333c9a9722c46b88c9694b43ccf920212e688cb0fa1624a88c9862f45288d3540b13cc4717e53c6b8ef19633ca48510ba4e43e895112284468a517a4dc61a0e11a33c6a89310e2f4254d158436c254d538caf))
(br 88
(k 0 0 0x0)
(br 66
(k 9 31 0x14a2863451b2b20cb2950119e5042ac8f2fa5843454526e21c2b8619da27c4687c8ac87995e20a618ef2ac2aced07c95e2b24e47c9861124d8d723c29433cab1868e88e8892b223c2b93d2022347689209f3e52d1510a32e2828ed0c33449691b1ae9b9421f21f2da8d222e0ea4795114e2bc518ab0ad07523c890c35f4678cb13e234ac93928a15ce108738c10e689aa19423c17e189071a23546791d1de3ec354a991f30c5fc8391d1f655896a8ea888e8d221c3554119e224a79272a60e46aaa24943f8db1de2fc688a394e2a29d86a90e136349416cc14e4388e21e29c9297f1d411a538d11aa30c8e86908e504a387558c43c931251aa7192310f24a8b90511724a4147c95114111c50cbf1a238436c7089312e4748795b1f63bcad11f30c44c5f93d1b611cd5029a4a33e838a1aa225c2ccd508948c4dcf30db23c33c4b0cf2b6528799decc8bfa5a1b6719161e621c3cc6a9171048988f12b2b4358bf0253bc718fb14e1aa68925125093354495412a222445c24cad38414d1d0f314e7c87999e6d841ccf0f336c7da46578798e31861c68b93d2a229c45d1d09320e4d88291d2bc54d1907995e708ef46cb9)
(k 9 35 0x938ea01ac4b0ab46c30cdb1c43a91a1a45392d11e28c10451c6d8fb26a5595a5c826c234479122248d0ca4ac049171f64747104a28cb909a5c4a08750c422c4b89b1de23c1d4268ef2ac1f2585512b23ec61917342468250d2228a19174140625688f9aa8c80e22acf92b46a88d48c50c5caf224c46c388ba18646c21025c6921e28c499411de22e678af0af10430c5904a12630c8906188e0f49388312e24c5326622e7184389b22c4b4ab2b44f88d38426a448d50e446c14c55845a861c22bd1b20e256ad893a72236928298ca33c14d330ad4dc32ce304129c890558ad0e2459332a221c228a74645187d8a72b24941c96114622c8d1aa5e850c8f12e26c9182e46791a8b844a361173e4a09231365f82996629c498cb11b1745192d4f428623625c538ef12633c2f50723c8923a28c658412c21411464485e95e24c8d8e25242c82c9aa5e4969a21393847d1da0d720e8d879aa62729b8cb1462b42ad350ae21e719452c21161f2564258a312e2346d9352f4228391242247d0af4b4768591aa80811e4b44987f1da22c468d22bc4f9c228833c33caf1de25c3550714e08d0e48f05754727a3cd49654145052d20a2ac85305215e6595108d1aa3b4288931c422461946156969a24d4174719f219e3485923227c9508915e27207a26c2ba4a2b45452708d3b41a4ef23c11e7c99523a4d4b887d2b24e40b95108f2bd6102289b1de5445791e0c89387f1f246c318a615622c2b9632a24dcaca0e10422457852047a4e2343e8631361fc4b8ad58c768530892bc5c42f48f0c624c8eaa222e8d84588d8d22bc573cc3cc4786a11e11e299050433b4a88ad08f1364489215a718478e32b23e4a315921e1367c8e34b41f223c4f8ef25a234ab1da2f445d1b04a4dc719511c40ef0e2da9e62b433c6911a11a518469f21161a4618710c30e2a288d23c718b20db3cc8b8c32f227ca888f2e4a1))))))
(br 150
(br 72
(br 137
(k 6 17 0x9a8aa1c420ea095f0ab33cc90ed19e324d126e6d941266494478ed1a20e4588472ce33d3b09f26c49d190ad17241c3889b11e8b861c939aa32c4791b22e70856870a4e4649d8bf0ee23cef)
(br 179
(k 8 29 0x14333ca32321a48b90b126494768a992a5145f9471073bc8e85194a62c174a38a32c49b8928f92e423d1b0429c233cfb0d71c47188b90714210e688510d20e22bc5394a4c42148394340428ce11620e12bca191e1f28c851a1624e9f9b61ae1f26648e8b128224e8b90b27e10a999450f92e4db24a3bc6789d0cf3ecad1170db22e21c8511f26e51883a9a17e42d431126d42e4cf11b3b421e519c65141dd251626489b83e49190e07658852a168d94114723c6887093a272b08a293933c45ce332c15a7d88f22e42c8d8710e132c4d8579c624e344db0a1a825c4a897e2546b86914a07736c768691462ac544871c66484d8af17236c3b8d70f25889395141c504918ed24a42c7086915a26c43d1709d23c24cab1a219e7d836d1f21e46c7d8a315a35c3851710b494873e4d5)
(k 9 28 0x10b3e480a362ac839272fc1967c94323e41c5394d156a28a28a69350ea2149c91d14a42c83b066782e9a22843165f9920ab3256109d19e47ca19c21c24cc838a72024e4928d14dc24624d8319e2c464847a0e4747c8648a999e55853a3614e8f9461832c4429721832fc45c5f99671828cc913715e45ccb0e133ced10f091879a3e7c8858b2554d697e4cca388b9c63b4524b10cb13e649433557747c7129a20c5189aa6e1722a22a93f28e1dd070711f42bced0af4cc4cc391712c4106938c615a679170cf26645d191191aa45c8f11f0633cc0d656a3245c4794e14e23c3188fa0e9188f8e303ba3e7993728646c47d1738450ca392307d4d4988a30ee27e8085850733c2bce311e4644dcbf1374cc33ce11271da8bb5a1350e2134f90721f4588cf2320aa539231194047689188718c29c4f9492c228c568cf384236939c61c28b8a6a66c889b87684f53ca49552624049f9330714748b879a320d157d1b0a718c53caf12738c07d49c8da0e13ca31073544648f0ab26e70879835a0e67b060b14dcb582ea866449189f42cdb060cd523e45cb091b272709311da1627c8d13ec2e206543c9d86d91e50ce12c436ca30ae376404a50d524c525411014e42c46a9252743a8464b14c44c49506a93336c5394d28a45c7d93924a32cf90a51f2509ae0af91d2824d4528cf1465f91926651c328e313a23c568a160c708b91da778448791aa0e11aa9c9a220ea08798d22741aa8b90f246504659071e62149293912a1e42ea92046d49354e11125888da621aabc89197213a20e24e4e849aa23848589b14735cd507528420e50cd53b428ca188520e29c858ab0e23cca5041c9311e4e4929450eada97e0a299e928d72c428641d9b12318c998b12166d841cd524a5c87992512542c3a8d132c2bce33e53d)))
(br 54
(br 92
(k 8 26 0x22c3a90b19e5689f10644c6489b11223c92885146a88bf06aaa223cd68cf13a3093d1511aaac84f9691463bc8989d21630c6d84e8724d42b45128a19e9983bc9f3249ea8226a6543551d4644746a8f91a40e227c6a93d22646c208392163e455925282a88612c27687c89a8ea5084d8ab11327c578a113a1ac718db1463b48d8619de1de64847a7a7088e8618f229c4d89d22e0f2b090b2861aa9282163c90e2aca08ae524274f90af13a2889287213a70855a36214d1)
(k 9 45 0xa3153224c327e49c2288311643c8b8cf17e5e471821c713b422ccb0ef1d4254850712bc5ad4516715c309493249b85109546c598a7136194c88e111e09f1561c4188390826a4bc9890d64f4899121643493a09504e9f221c798291f636c4cc9508a474768e230670aa21921c81aa61aa2279692f213aa486a8ca292208a71e446c859431e62cc4193d17e35c678db1da1924d4938939e642c878af19e35ca18612544786499626c7083527280855838a721443084529238442869071992299c506a23c518fa09f1f659c8591245c348a719e35c4d827c9d1e62bc2c8b313635ce109d22c3848f0c91d43e8851b64f45fae219e1b619214e2ce6d95693855b2a10eac85f8c61aa678559864a8591660939aaa893a09d21c790c326c19c5789b1e62fc3184f0724fc6791724c21e438a72822cc55a1610e15321c8595d59c275372264f4a291b50c1e647c5192a1928d94919e23cef0890ba7081c4c929214cb899506a28c228391123844e4931f4254498a70f926c7090a6883249313a1923e4ab0d27144e4750c91f4325952865c41c5410c92143249f23a0c927ccb1c2988649410d10e47988f15135429ced0ed56430c750ab33c4c4768752025193d0651e65246893a12a30ac20e21aa4a8709132c22fc8093a0d43553909521426ca308a1f436ca7464604b8876aa2524b09892f21d4349190794c430a4a0d559c1a4498b488921c104750d6708830d5144195286a891b20222c2091d3e46a93728a584790d538c1de7089322e1e5130a30d515e448e21f2384ab17e568224e11da1a441cf90ce18c30c7095e1deb082bc779c23a88f9b61b641c7c93e1b624ca19ae2da3cc8387526a3b42b82333c46c51857a6e36ca189f32446c4fd255141da61927095324518851de5384047c87130c6793a09e2c21ae8d98629c9c8ca9a24dc4f91d192d7828c8998626ca190b12649c41d0f13735c568ef0ad33d2b09f38ca1))
(br 78
(br 135
(k 8 30 0x38a322242b4f96641c4d519910a7088cac21f28381aa920b25c88ca4a062172589a220e33c2c525196294898e10b1354798a710e4582c5191c23e45c9250b1344a2b9223d592321f4718d72ce4c4354cb1de104a18b30b2254568710f9284588fb0b13443cced2f2524465250e12e483871961196808f22e24f4bc8b132a2e4c887ca62404659490752b49186aa4a24a7686aa0e5841c2405831629a876a263087687d83935430cad0870724c4508ea2cc0e49f13624c4588335e1073552b0d510759d6d0fa15a4ac6b0d501f47930d5915a2fc7109314c3549a8d12163b4950a524a4ad3d0f30ed23c678e10a63287c9711e64ed430e11a2658a713d5841da3c8d5196224208a10311127086b2e20d53e479a7a4046889517e428a99252c22b44993513d1594dcd516b59c49c9b9963b44dd2b1ae2be9d876a862768386192529ca30e144d51)
(k 9 27 0x13e47c6886b22636c3cccf11e3b45f89b847a3e51cbf865a2e30c5588b93e23e32ccf0cb29c34480a0e0d120e15cd53cdcf0fb26e5845c8e318632c19670a9e28e2b48399e20e664f319c61cef14125632c45d351362b28c8c594e44c8f8ef0f941c16d431194947ca4a48c6d8ef23e53c449912261de688cb202464b08e11353cc22c708c31a21c27d87c9b644c309aa1a23e53d12b50c670709aa56a8a2bc5449a9010f33848c8fb14e1ae2988391e20e3cd230cf32c47d7f1c64dca188ba262323456117210704a3a95a0f93cd250c21c245c6589b1014d4388ef28644c56461a322e4504ad08fad619eb08c320e26ca189e8fb1866b88c97e216778b61f21f232a4a13e41ca390b08550c35876a4a2b489a5620e3cc688a524a538ce26e35ca4868a3e584808b9161464778a720e20e89895a861f292a7e9987c8850f910a2d8892c2354584e131a202355510a89f25c8ca9a2162544b0a82294188688d514a254610b5a8a44d1939e9387c98118645c478ef14e20e76a3617e4c40c27c9b621c6588914253c3e441c8f3443b4cf0a12b4b084f9434d424e6894f2c21d4589aa1f26b9370cf1f28c8588f91da585011353bc46442c184d533c33cf90ef4dc1e4cb1e67084391f29ca3))
(br 60
(br 135
(k 8 29 0x6b8d113e1ae174438511c23ec778691149b1861964f87d0c33b453a8a4e44286890712a5084a8ea4d48e8a50d10b15642c4ed14a4d4a48952021e683a6e0a323d6108514a50c8b90b1623848c8619462fcb906533c2e4534a328659c658768b910e3cc8519e648478cf1f25681a13e4a3aa21f2a691d35a2e49a9133221a4611661641881345caa24f83895a0f95445108f34422e8c96222635c27c519122b2588c31a20b247875384d51610e254c4393911e12a6a9431da474519011422b4e3)
(k 9 26 0x1010d13b4b69351c23e4354899921363bc6b8951268d84dc9f38c1747694e29a33cb098926a1f24f8b30b21a4428a719427c709720ea658c327c498d511933c1c26a94a4e43cd0117e09335c6788514a7c9610e128a464298a11365c8509a23bc284a7080ad24747ca0e14228a7c8d12542fc5885c93e33c778a732423e21ca7b0e41cb088397230c688929432265f84288f1f2384a711717e30d53042b0e23ccf1f449885166404688a7112254509611722028389b1132fc670e13bc47c8b8a71de33cc908b8cf23e494b11072846a83397222e64a8a149354384b91420ed27ccf0b12fc6884f9921e677a4ebd82c51738c5b05388f0d53e4a28b62848095a2bc194d528e41c778b30f33849b9314fc3e415ce12942c4d110a13f354c914e12a1c2529530ee29c4495e202b08e30b114a15c6b885494384a109ba865c8838a719e36c530e32b42326b88b93e5845f8cf286534769131de41c5392323c1c220cd51f229c688951374c42944da021aa7188c90b1de29c4d99d0e250cb906892a46470ac220e50835cb1142928a695a1a21da808b914e4648f094354708899962845fcf314e26e838ef17214e688528839722c4cf11d1725f83e4d532423cad0cb38c5b4cc30c354d71c211ea996121627c1aa6887d0ae3b48391933c276838872e41dc839de3361e65fa6e1624dc4f8b911d27633c7996141c808bf1f21722da9b99209b41c319352b64dc8e83f256464858e129e3bc798bf46c6706307532447c8729c3bce30f30d50d5344cf1b63bc21c5fa361da5c8479ae162b68648ad29c7d8e349ca3))
(k 8 25 0x5f89314e27c4a8f312514213e839921e680880a6e26e858650a123c6587c8c90b3184a48513542e46b8bf11e4d9310b912668821655942344989490d250427c6492a19235cd50d12e54510b1da3cc528d13bc45c778a717e1727c9011ae8c845d131b67087c8d714e4c48c9012261b635c9b8e328a29ce11de2244a8bf2b45781927c9671ae29c79aa22fc5c93f0d520e58451d4316635c4d8ef5043e4ad32219619252a022265082bd1723e4dcb08ef27e9e864a621492b4799c212617e5c9a299833d2708f35c2ac9f0761c26a8e30ca1925c8998ed2fc36c4394e1c23b4ef1a2518518679724c421cc908f38c5385ca7a1865086a8ed44c1843897e26e3b432ce31aa29c5692a0a721cd10a31950f)))))
(br 156
(br 60
(br 162
(k 7 20 0x324cb11e26e688e10712e44989b0b94644f5071194952714e4d4324bd2561aa8991f24a41cc88778e12a626cd107c93e388244e146424a7ca62cc82cc48b3280848c999f2508144b92b447ccc9c62464149891323235c29c9b11f194384ef142226838c88d149447ce358c404508bf94e15a5f8d51263cc8f8b329a4146b8e10ed3bd1b)
(br 54
(k 9 29 0xf30a348cbd24618cd08692764144fa4a24c6d8d717e33c95892a2611e285010e147c1427c889312838829924d48e83ea321861f66489b28627e67876a4e4cc898db25647c30c30ca31b60e28f92b2262b292a6a0a34743b49b1222cc578cf3445086908794670857d1d51c024a98511c2234348891da91838a3223c9b9720ef3247c8932da2344dcd123e4d48e91925448c3294705e91e6889b20220a7091926a65833cf917e4642e4db26e2f4ad04484112a648d106d97e44cc88cf11e68464421cd13e41d44f8fb14434a4e0ea21c4f8fe2cc244ad0d12f43b49a8d12e423c6891a0c92450512726c594ac88f1362f47c9053843b43e4d12b292843d051a29b82e4e1464244d712b1360d2938b30c347c255130ce6146b96d10e186568e12325550135427c1b64395a4c49987d1c2254828c91da2849288790515a284a32763bc659c60569226d8688ea324478b3136234af8a10db2f49e84393d32c21cfb08390e5182f53b53ca9856d5f30c41d370509b630c5793727aa387d8af24c4dc599e613536c508d112630c9b8fb12557cb393d17e8f85a4af4146b849caf1e644c49857a3e28ce11533bd1b)
(br 174
(k 8 25 0xbd49ca3887a4635c678bf0f9414344cb0913241514dd272544152b0ed4044eca395929a32480a0e1f2584ad0f944c1967094a0ca8f91926a1b647d5116627c488694d41d5890451344f48f2b214a33ca11511c4584ad91f28e24c6790a0a2b29191da0a343c8c9651062947d8cf1b649ce10ed194544ad028a6a24591075344b9070889b2293870a4623c185051912f433d2b09f4dc2f51f0f94944a8a889b97e648488e135c2b46b8b31c222693a020b921cd11131a23849b3542fc4d49f11951c51c6da0a3b49d9c61512024f4c1a0e1c6a396b1f6384a98829ae15a91843abe0f921c658a72fe4147095312335ca30db2fc294d510726e17a518d52fe618535350d530d1f14714749cf30bf0f93ec931673bd1b)
(br 66
(k 7 22 0xcc8989f21aa649610ca46c3bc2c9052e42e5490d50c24a85c9a24a8b923e5b45392517e3bc8e9372621944ece320e23d330d517246c890e130a8c82953326e23c6888c8a55344691b0928087087c87523c5c91b23a38ca109b93e2fc6a87c94a2e4539191c21aa4dc8c9ae14a808ef075284a30b90d514a2551d2aa3b49e9011a223c988a11314dc3550513d29a294509f228e7187c8ca878a691d262414618ed0d26249b919172254ad)
(k 9 35 0x26a3bc344bf09f224354cf0a54142e5250a329c3444d0913e4344950fa14a2e8679962f4244d711f23c28c4d89517a3e50712517a5682c88f2842b4711234dc4d4599790fa32c2c89517a23c6aa321a29883a8d51863bc8384d1961f45e9310f9344c907c94a29c7696127a1f47088f1a2285010a50ef27c659c61e618c4988090e30c5e88f20a4d4508d72323843851f0f33bd1b024d351053cc928bf125524288712e41d8951ad3e44949d9c6172328cb1352a23844d4a31363e42452517a6a8b08ed2a26444ece35b4494af96d4dc2a6aaa620933e4828b94f41f291879937266a99553442f44699d08a5243553520e25450a3a20e544c58b92361f29a86525638c5f8839e620e8f817e3b9723e4d50d54944948f91b1da38835d1b292494768d5474384bc8ed1962445f925292255310c29c29b84d4a88ab972488a70752340e9a130a21ea488da0e1473546119e3bc3b4410d5114248711512541f4e117a24a9b88da621b624427ca314e7199208d17a26cd512a284648918db27e47d1b0ca2e49b9a2ea86f4ed1aa33c539252925343e47691d5443a9312f2184b08a12b42e42e4751122545e9514640e33e5d514e21cb688d1da4d41aa9a89519e568d1404ac88f8bf0fa6a8ef11a1c28da6a1260e864a3a1943bce30921746585c8a235c38c6b9051425e85ea7a4dc325072da0c91aa4dc7191d0d2284911869285c91e104324710bd192544248651aa0e4709610ea20e768293e41724892352416467a6216d1227695514633c8984d0ea494448292c25e4618a12b423c8d8ad25428c48ca715e2f4354871de23a6785189514224432a624dcd10709728c8768c31ae41c5389313e3cc2b86511e46c9b9c52aa4f4708d11425650169455)))))
(br 66
(k 9 28 0xa514e20e9393313e2365787c852956678fb10730c988514cf14682843a1e20a77828e918472628d93320e4ac8f93d2823e4d7043a46414878ef13e1da83a6e5091b26e3b443905262504348912a63bc8794519e7986d8c31ae26ca194514a47c2491b2b63b52503e4e121c5196b2b2504878f311e1c44f8cf32c1b6569c615a5f830c3b54d3e4950f90cf2ac4d83f9860ab3e46b89f1425293710538c4a8ef22424c5784687c9c2508bf09325428d410989429b88f99e0a429c8909526e249a209121c498ca13e10f344f915628c598d70aa26c2443094a1a23e51b05789b2461f49138446ca0a0a14a348308d12fc0d24891a6a81250716626ca19530cf49c9f8e12621f28f8ef21e27c47ce31961866b8bf0ca3551d0a520a1144f8ef1ae3543889117e4744aa320871131b6368bf2a21563ed494745059904524c1668e8a12da3ec5195f48c8c88e9860c45850505599e1de618915740c42291d2941266790511e29c598f32b2234a48311a41c66d820aa233cac9c224a19e7098527a5445911d0da5744d8a31124f4a88910b2116a48c33546897205c9e68f9572c24dc2cc8726256ca29050af3ec35479a1e1ac47c950af30c354a31271b68d8579da0871e65c8451422543ec9f1b63449ba0e24a28ca08d51262543e93b1662948e89f1162ac234ed2fc21c4f8a32a251c898af9f21da828e106a93e8785f9e609515d3328a6582852529a5049d92b2322fc8391d11923a55879a3620aa391f107236898e13bc49450d852ba1de8293f0a2184494f31515c4708d115d3b4988229460c59da55861266b694d1255141569291632ccf12522613e8e92b0ce2929893b11d49c8f84f9b6232a38cb14246c708f938cc9)
(br 141
(k 7 22 0xbf1ae438af08097e35cdb28a14a3e4651a22cc4d8a104f48732ca70d74ec0a618caf14e26c36cad2e42bc354d715c36c7091e12726e5f9c620e1b69aa3e2a215a9387126a2e68f8fb0c6464278e10fb17e5795614e2864749a9191c20fcdb1ae3548f8bf28c2bc9188d0fe2845989b2321f4828570ee2fc930ab2762b4ef15d24a344708931da2f46d89ba9e27a8f9771373bc62cd510551cf3)
(br 87
(k 8 22 0x3b8351471f4d51de41c1347c91e1aa568a10f938c324e10ca464344b91832ce1f28986aa0a1f29e95510747433c2e4f320e32c4a93743c32ce30b936c48ca095523a56847850527127414f31f633c5686b23a32c8388e8f91a23ed1310708f3545e8ad21c48c29cf320e4044a8ad23a32cbf1471561426d9c627a4145f8ad226494658951c627c8393743dd5384648d12321949b8769722ac9188c91e254325050e224e5dc5396d1c2474558bd12a21cf30ad4043e55511d0a69e88e9471e6838a3864a264f4cb6942b48294719e44c8e8ef053344354cb0d535c9b86a913404475070ca464414b9634550ad1131332fcd519e35c7d86a9c21c447cab11317e838569074dc2b429cdb38c33c798bd2624649b8a70fa3b5250bf32c3e492a7a0f91ae6a88f2542e46494219e11e658db3441aa768d11946d)
(br 69
(k 7 25 0x47c5e9f236d2326a1942ad672562e426d1d050a7a878b39f63bc6b8a7b061431563bd3d49423c468691365f84750744c2f479a0a156709190bd32c494e314a1f21b65c88f06643c7d8cb1de35cad0ab17250c498712ce44c7189f17e3bcc90939352865f9011f651c4985715a1a44187719211c38c679231da404b38d127a4ec418f31268786312a294708879ae26cd5)
(k 9 34 0x11e9e8db2261b68386d8ca32c6a83693e0da3e4648939aa828479ae0da27c20c3895632c6a88f1ae294bf1471921a47c8cb1aa36c55d3713741c47c568cb1b60ee6785c8db41c385371b423cd76f41e68290715a3e46586b9aa26a8f870a26ae88f88ca463e482925226a28678a115a1aa828f31de2549e8778c619e6d847a0e35c5384493d1943b46a9261e64146d93b25620c498f92263ec49cd519e464568898d512627d472ac5508f23e32ce312716133c598e113629c7786526232c9d9431ae24e47882a6e1aa27c4a8a71f635c838db26e51cb38ef11e2b51f13d4ac3bd130ef14e7185590f23e20a7d8d71de2fc4147d11f29c354650f30d50e2678a72864eca39530ca32c5e8ef21e68880ac223e988708a3a1e9b8a0a5623e2fc7790119671836cab1f638d1308face2fc9e8db10744c8f0649e69286224a2823882895a1366a83699243c36d13028a3a9e88f1465c9aa5ac4994713e2f477877aa644cb093514210747433ca31b63ccc914e414298cb09343c2acad0ab384808d70ad1a25846d8a120247889a562269b89ba621a2624b88d725643c4153711d504c88a12261569a93d0b2156b588f15a9287796b11e35c7993513e3169e8999b651c9b91347c2346a8ca39247c8996727a5c851cc917e164808f917232ce31540fa6494d2825c4328a511e3cc3cd01465510648ed15d1da529aa053355611372f43e48c85d35c778404bd23c48cd1047a4a508b314e1014dd070bf10e36c478e219e24c4395a0db27c478bf0d526c598a715a5c813e649aa41c4a87d9720a6478ad1b617a2e46a8c21c29e83ea020db23ced0ad2cc32ca70d51942848e9a22a8294a391f354568cb38d3f))))))
(br 162
(br 72
(br 141
(k 7 26 0xdb24a0bf494f32564dc778ed17a24a6894d0ef1c49e9350f94945f9e648c5393513a59cb094d0e24f4718851423453109297e36c9a9aa1a229d1f053925324588bd29a8c81166d8e32c47688922621c828d514e2e4ad0971f27d87ca0e35c06935458a7a54cbc8bf23e57c1c94d1f227a6b91940435c478919aa5447c90123253caf8ab1e647c779c222e17e588e120241c6891928e44ccb)
(br 78
(k 7 26 0xf9414a4879a621ae809191961da354798f92c483876a4a27a5245450535217e9884f91e32c508b120e1133e4688e15e4b08439721125686aa0213532d194fc1e64f46898935416276a4a4145c8cb2321722029a95a2a2558468e293916404109410c223c798cb0f229c15a82b121f4769a91422c49297926214c4146aac224a688689720872b492a3211a2e49a8e21f229c989191e627c2b4872ad57)
(br 69
(k 9 26 0x8f2623cc27ce31b64046a8a1a0e3bc3bc58a6a1aa828ad10509f23ce10f92e41ae568cb4645ac7991928641c41d251962986d88f20e494858d720a24a6a883a562e22c4ad1193bc4dd130b10db2b49290747c4ac4d5192264f49293143c20ca4880a0e49479858a7a44c385051b60db384ad49d990b115a1c41a8bf1ae2826a858a7a4ac65907226495511250f348c8c92b23e1de568479ae22eb58a712332c36d07226b185e847a4a4dc32cc90f3404688a7166284494ad1721968c847a620a23289892519671a7e9a97711e42cb394720250c7086a8f91374048283fa6228679a2e216a887ca2620a958678bf46445ca70a611e354d70f33bc41c3c8c91728f8838cb13e2847107f0a22f4ad0892321962e871142344a686b9aa3567c87ca7a2ce2fc9e8d11de47c89a4a1f2505070b11da80a4e0ef2c45c8d119238c3e4d51420c61c2438932b50f07ca4a162ce8e120221c6b90714e5845084795a24a9b8b91a224a6487c92505911e5c858a023846b8bd15a344d508f172388288ca9f81a0fe41c5385324632c4793b27a4dc6b81fcd5414778a6a325441fd3110747c67ca791f20e48c8c9511de5ad2503fa024645c8db2b445c9887717e4944a8a116626c568ef14e2828386aa6a1968c8d70b91953f64c3cc538cf22e19e5896715a35c48cbf0cf32c5247c89197e92876a261aa29c6792336c2f280a0e1f245c23d312da4d4a49231c22b47790b1e647c3e498af208732d194fd57)
(k 9 28 0x5687ca4a4dc2b4ab0ca1924047d08f3447d8679961967185f8cb20a538499ae0cf2c51705395a50cdb12515c3ec9188310e494a79351b651c958569ae1128f91335427c3455126a45d070f90f923c23c891725848c87695a3241da4f901162384569aa24a32c6d9c60ee1b43e8591c6254494d1172584348a108f08f3e4bd1922923e4708d11722b4d56c442c3e4d51c24049a91911911220c6d8932c22e4478ca11e988a18cb32445c6d9c6c986a8d10d5324d486511e47c5c8ad2f24c41f456a32292838679de26247c2f93b2163bcf355c494569191c53f1231313cc52525079a2e8c85e9ae38c36c929aa2324c5011de2ce9585fa3e2029e8959371de465050d515a898928d51a236c7191f12a23cc893d0db27a448a12022627c892a260b25689a97224a2f5190d50c947d055445045c8539a283a1e2c48b97110a59c6d86a87da826496932258423d3117a254598a72022844d480a0e202568809a211270891a9229a495190589f29e8a18a49922c4ce94d14229c8ca0a9f8aa24a0bd2d2478931b6988950e224a5097914e58445cc926e3447089ea024d42029a9130b2234369613123ec4a90524a3247c8d13541da9294d2024d44f8a72c2254388ca0b1524b084d2ca3b49e90711e414b9058a6244c839051ae48c678a71f621c508b92b45345e87d46479))))
(br 66
(k 8 28 0x15cf31de648c31ae33c3c9130f920244c2e99124638c404db1ae33c5c9aa192b888099622e6884fa0e0820ba27cc949420264a825cc208510c242c349aa524a1907236624b89230f2494354b92fc254b89892fa2ac5ca7a1861e67ca622020d7494f928e174a689f0798cf1dea09491c66348d8494bf1aa33c611b664868a621f2498a71564683e48d082504778bf13e404678c312629c558d508d4c49e9da10722e2cca192b1f643c9191b14e38c4d9f235c688490f230c5c8c912a544989422b40c28c8799722ba2e4d51a21b6648ed2621748d8a13841e6438619360ef2e4930b92a24e8a08d2246504a891a13a4485d0cf11b35c938a70fe5c42291f0b21b4ac8d121e174768931de534e10e111a4647c99610e1a47093b2464ac7683923e144678ef3241aa709561f234464a622a23cc544790f93249f0498cf186708f315629a988a49da234289c112a1e4ad08d28505)
(k 9 27 0x232658f90048893848c8f926a345890bf2e41173e46886329e24c5f8ef46cac90128219e8c93513e2ad610879f25044588c905246678ab03899e5887d1da2c2708708f919e6248f9862b2658708712244c42482108b2c4ce87d10e47c449590e2689e62c21f233c8f8fb1ae2b26d9791592e48b9493763ccc8a6a32c68a0e141246688a495945c53c939b60b92a2689e62acd08479420b4bc97111242c4f86909391e14e768631272fc24eafa0e2464d889a8613e48c284db1da858af943356ac9f22928ca4a1624cc438cf20a50421ccb1e626a3c8c894e3ec8089a9da0d23886d0b11c25c8590e1224508ab0589ae618bca0e494ad04b16b30c89a6a23e6d9793124487cae226ab0844a8e26c2fc0aa322321382887922e5848da0a0fa5581e4f92263884648911f4052b08b91920a2fc8d92b2e21c4f91a4505231da2564986d88206907960c6b855116124ac91b2569a94120a26a309810095441a55d3125c49e9620419621043c96113e8c87209f3e4a0a4a2b212541c4195536ca187d0c633c4d8412261443882497e0922c8a0926254588234f92ca47ca895528e3b42883919e24c7921e5e4d102508d09f30c318392243e47908b4f44d8b30611dc4189991b1e611e6189f14c14c4111907424d010794d41063096223e50c8b89f21e7d8d1384d5)))
(br 168
(br 78
(k 9 41 0xd520e33c1aa808f2aca6a1b6518a70c20e42c89110a3bc858ad2f259c5f9472260968289a9c6202a189aa7a8f8b12c20fb2a60890c219c254530ee9a861a0a2fc7d9aa8f88288d23c27a1aa6baae2fc768a71c251830cca8b117e4148994f14e9a93343c4283cd352b43189b15342c2ace313333a2b48396d30a594a38ed1f6a197d2c27c8c19964ec28e449350ab89aa660e2458753543547910a1c2c48b11075f4898a0a8610e808ab1c60f2b089a9f629c769f211265a4e0894d4a1055d01355370cb2266883888796b0c31f638459a7a6a8ad0d6202384a30709aa9d861ace44c8580cf62c7113e4ecf91ae588590ac9c26587c9da284504d110a50ca3a5611f1aa7c88997e4f4478b115f2bc7798d26e3451b07caae44c9990f27a564a090b0ad31246cf30712fc385612e424c41c588b90c229ca996b0fa24c5f8c32021f28585fa363bd351a259ca388d90b36c2ac850e14147694352421c36c5653742c352588c35042e4cf1961e6216a0991196468879aa2ac1e6a09121b6b89494942fc1469aa3e23e55d6529e3bc9d9551ae4dca38cf2ce41485893a1e28ea182151b52424e51c7932c4ed2b13720a3e4a1ab20bb96238d4914a75cd087112227c5585899e28479858ab292a6206124a2ac4f8a3a1610524aa49aa30c12c8b105254498798e2588525051aa25415a58a8e3c9131252baac85894a29c448568999e619e5888b2b2294558e310a30c1c4498388a26a91b09129cf903894a2b26a95f40519)
(br 174
(k 8 26 0xf91f615c6595b2aa4f48597d10a58436c5393d17d42c6ba6223e35c7d94d0fa2c4d515f59c46c83a261de7083e5313443849e93143c43ce31314dc4d4a18518a527a32456a3e156899a90fb624459371c6a088794129a194709a904f5271f66ab1238cbe9352c244c3e51b26e82864a561f2a48c48688a489ba1e3bd051c66489f3224f4898b1262192a697914a4d42ca4a26a15a6d8ef1252fc3c89a96259c9e88f2c250c429492e44cc29e644f30ca93845a7e214649712562949b8e3079a4e4dca396727e3bc6ba824143bd1b0ad14a5382e4f3236b084f8b94944dccb08f0610a6588cb0e2194428a5192494b090142d19)
(br 54
(k 8 26 0x4143851d08d8f36d4328cb1c64dc838808a3354891da0ef1e670a6a0d13842906a95627c95071112d48414809121c4590891c224c5595a1b62fc7990727a27c6789a9aa35c879f210120a3ecd55244d462cda9910ca474aa8bd3e44d4a1af244c3551b11d38c4d4328b236a9e9a926e2824d5691428f820a5e9f24dc8e8e3042254428510ca1d51905f87210a4689f2c226a23ec89aa1d43e5190f223a9e9721a21569d8cb2664fc9588da6a1aa7c87c9c6306a08e497224e33c7792b17243d490ab0db3547192b1f23bc708cb2365249bace0d547c8291b3cc0e28e8b92c2428b6905464c91555849d9924649e864a3a35c324bd0bd684768510b227c0888f29217e7c8cb1c61c4344a10ca40456a620ed1833543b5432ce688790d542cc29130d52fce88ad1421f44f9a126a4c525)
(br 66
(k 7 26 0x1a22348797d2c238c9b94919641c4991323a27a8d84149f1de28c878bf19e32c719371a26489e89f19e32d310c911e2ac8e9e620a7081d8e311e5687cb0a13d3449bae2192405190d514140435c6103a61470937192528b894107659c898890fa23c8c91d2360c6558cf1da2b452a4a105344809312843b48d87d0a63ec928a11a22c8a0864a3a464b9)
(br 42
(br 198
(k 6 22 0x5336c751924049888d344c28a692a1f25889e97a23a708a69261644946da921aab086491b32c47483a8e262568568b1266192928a74643e43e5313b4494b9)
(br 210
(k 7 27 0x28d350a26148289520e5b4354f90e11e4aa9430d54ac8985f9c64f44d4710f94042c4650f94c427aa991e202b08558d549423a24aab933354518cf2163bc3550f2aa47c32cf925644c2ac7c8e31c4ce8e12c215647d313242b4590d1135385370b0a6a1c49591327a2166891f15a5c84156d0f947519)
(k 9 35 0x11f5048e9892fa584b391319e43c2347911b24a5b4b39130f29b868b0a744d085111d38428ca10d51925e8652e2254494b10c932c2f4e30c9312a486493d20a6248d9250ba076354d10ab5244a84a9c6194890c930a2c44690f1426843296123655433a6aa3a524b693d41c32433cd52e4345010b20b94f41da6a91d1664c458a6a5f4879551ae7c8828929aa2841c99d0a227c5e8b12264c4be8e12765b48095528e5848f0bd2c28c8175692c21e6bd9412022c2688b0a921648c9370419566481648f0a346cbd00ed1b0ee41d692a620c3a87e11e3cc8788db1244c405271074ac5714d1944c4449550d14f4a4847a3241c8e86550c36c29a8d97a3445f85eb12324498a613e2f4e30328d11e4808591f24643513d0f95346491d1c6658b494111d2821e6559921da9e87ca6a0a42c86489320244919142388838b49e650c658e30ca23c2c8c8a6240432519674234b919d141344a493d1625342c8b9232928b59491a223ea08b3a4a1928294d0d14f443cb930a0714d4689f223a808a097a6a87c846cf95343cce107c91e2991920211d584989a216428c9511b21e4dc7d8ef1ae044bd08da625042c51912a40468851a3ace8a690719218cab0c926229a7c99d2565248c90723aa18650a338c5842e8f923a38ccb1891a22faa088daa64f49b9312c2194478c4a0217a8c8a11c4234b913726a524988b927a534589194946748f8d10c95049290529a6144757121e1a29e89a8d13e4475011412f43e4b9355c3046b122f4648649561643251911938c768f91625343e48d996079584c5a0e36a9281f54d12a3ccb0871194234b908d17226a6489a9f22c44d97929235c808bd355577543ec1aa49c7991f46c719f21275e48926e0a4998769072ac53861131164478bea820bd46d1909a8ed75458972494ad)))
(k 9 28 0x474479310ae4645345f8cf11d41c2897d2ac4646519219232ca69c615a9b870a9223a324329aa58446464a4a1961c43ec7c92b1a26a93120a1aa47cad2261562c93d13d23c23c7189f2162fc3e8ad26a2f432c3e9aa92838a022923453713715a8c8474710648e29a832a8628e6586d8dda6a4ac1dd1d354c88f347c9d96d28644cb3aa623a4d4570c92029b87c88938c1f26aa0a2026249d9371da4782acd50a7294588a11c64dc14a7a0f946c389054c40ca7c8b20d45b4aa88fa0a5688d8ad23aa4842c8e8ed28228cd11124d446c654d12828299127a21c4f9a11425e4568a54942b46488f24a8cb7a5344f44482254d0ec718590ae23c4f50526e0cb38d191332b4345250f90e24dd3118912a164588ca15aa489d8bf19e3849b92511d2024951f2566ab1a1334749f937232024e89a10de96523a1c4659929888713e1441886497a17a509351c22b42099127a405610f40ea24cb288f09a234389a207517e50c711aa7c88c96224a2b5411256146485926a5c879))))))
(br 140
(k 7 27 0x7ca6648d2523e38cb29372c44489197251c2b51730227e50c619355c45653111314435d1b0cf16324e22c8b96230cce8672c2104289472b282844cad11247cac8e320a27d410d719e498539560b11847c94a1f242826a8d9ae20a5644599e7084ccbf30221cb88a30ad17e4886d0bf117494f909530ca3892ab22bec486188217224849cb14144285c83aa66b089b9c27984f8bf40438411658834a4a124270e20851844b02a13e53889202294cb)
(br 152
(k 8 24 0x79aca9299528645cb885fa820a42c42a9571de678a10793844f876b3a24c559610e11469a83b57924414f524b118645c4993d2b2254369351422ac9b8f32c2348ab8c329247cc6a360792c4a51590e347c8b88b98619e68853a3616246c9197e2162a6569ae22e48c56a1e7c80465fb0655c558550424f45183914a5044a8ef0d22445904995a30c6589f2b235d010cf1362fc6b89291e2b42fd1b0a219e7692b28208b1e67c84195a1a4c088fb3227c8d92b282254b11de32c71)
(k 9 32 0x2922445183936257d050d74dc3552b06a664b88c4ab26744f8bca26214292829895044152713d29c4d4ef1613cc568858b089993b24651d071e612451a6a26a82892a862a649d1f0245254d4b11230d549c2169f92729e33d3516224ea191f092922665894f424c4f8bf0c250c71092a3e4ec899235c414312c52a4a8b89191726c41c928792fa354494b15642c45189b1263b49d92311238c38cad125354839470a2a4851d0714747cb190b2e20e27985f87218c47d2322e26ca48852c2a088b88b8d749ca492314e3cce109129229c2fd3b31a384a385188f2922fd0746cf902fd251074d4f91255643e4b11220911629a95a55441d4110520e47c385592363b49b917186798a19415244949b1de5c88595f15f47c618ab2c24fc9189b24e41c9b8ef34441c6a8ac89a9b648c4d90e2b20a99908718c48c3849a8bf0d2a0b12157355550a990ebc88391f1272fcab02248ba6a4dc919272f26a90b2c22f23c8e110a4f86a84fa464ac57d435241e448cd52f23e4b10d720ebe84fd0728647c8598922e2c4675592924ac930a122e2fc525273b42466aa368086b9592ccf92566a8ef14e35c5f9a92029a8ed11e214c48590cf2e45087520a24e45c8f9e60791f635c56a6a47c584a126e4ad0714a01f535355590d233c529b111e184428b915a4489e870ac2294388bf244384cb0c31965e4b10d51c2b88355612be5ac8b90b3522947997117eaa9251a25250f)))))))))
(br 162
(k 0 0 0x0)
(br 81
(br 138
(br 141
(k 8 25 0x16b3bcbd2a21da2fcd11961a26188ea0223454498962246ab9491ae0a72fd2f2ae344769731f65a55124a4b4318712a6524c90c34dc3bd192860c92bc768b9286344418ab11e21c4c94912e55ca98f3246464af9b62e24645c93d286234a99232fa19238c498f3594448a10bf26430d492ee55c8e88716236d0b05e8ed3bc3b93127a18c6889799657c6d8f3186246ab8778db1ae9b88e92e1dea986b28624c859c225e38ca18a111e264af8ab17a2e4216649312ee63caf88f2fa4045ca6e384768b11a236d3b15f2a62fc778619563ec2f4538d72863242f9b632d0702bd5136c4e4f327a4dc4b96906da5e5e4b48a11a2989070bd3bcb69191ae50d1f)
(br 87
(k 9 34 0x1370648b09c255476867aa62f5070ae1563b8559b623c3446d9952424aca98bd0e130ca7a6e97841ccf25626e6da862e47d8b317e17e1922e46194f23e838b32b64acf309b9b62648f86b10624c5f90f19e41c234c929e56c958fb1725386d8d11623ec6589d2b256c7690f20e20ea993601dcab47c5389b25679a3211f3cc9b86b25653c598fb21e33c36ce157c112a793a839211b64c4e11422c4a494b2565f444d5f2acb69430ed25ea98bd14e23c5c83b95114e41d1f15f26c54ca1a6e19e5990f0db3ec8c8bf59c177504ab0771ac9b8a71364acef04dc4d9de27c19ced4e42b8a71924bc3b49293315a484a094b2be30c8f91936c958b317e1c23245891932c3849ba9e13632d0f0cb25646492939156678af9f63cd2312f19e624b683c8ab1422cc4c89f1062245c9c24dc8f8bf09926c928770979c229c2e8db17e4dccb2323bce30a19b62961421325ea5e20c9c91f1367195f0e343c7d8438ab3bc33cc90d11dc24cbf1861c27985588d1926245e9431c23bc4d92b1f630d070b09a265a3a15528250d372c2474d7)
(br 150
(k 7 22 0x3bcbf11d1de4648584ec6706742d2f33c2fcf31b629e59ccb05f8a11264646dac22b464abe17e5c8c30af9de4ec959432ce324a78fb1b632d7712f2c450c2725c9193bd1f11f1de4f842d534cc5387129e7195b13648c478689de30c4f8fb27619ebb85f8ee23e53c9d9e617138ccb43c3bc5f9670cb33cab1431923bc658959862ac678f32024ed0710f1c632c5689297e2c48f9074dc474d7)
(br 78
(k 8 33 0x27c909c224258a5e494a89310815045048095612b132344488ab4bcef0ac9012424c4ad8ab1f621c6d92324a61a76246a484bce10ee36ca089f42c47c91a6e2822c8a089793b2822546892328636ce122421c779011861868793712647d191c625612f384a08b12aa32c8089b19c3b8fb1de47cb303bcc31124ec9b9c241c7194923e2b26791924a5384a89b11e4f55924a19ca791f1224c43b88594e1c2255611e4599712ca234a08709121642664acc316623c8f877464918ab1b624c809e60c32c4ad08392b1e61dc4f9c24948f9650b25247d941132464a18b31c65c89d9412864bca88b926248430cd12fc1533845c8a9a423445e507121224559610d150441d4930c4bccb1c62cc276879212fc4ecb0959264ed070ac211f5044853b0ee29d1912236c5085915a22446865a6e2fcd7)
(br 107
(k 5 15 0xc917eba8b10ea2ea504c31222727088ca76404a196116633c7991d)
(br 168
(k 9 30 0xb588fa3a3ec9e89f2b63849294926223c5386190724a5249e93954c41c9713d5f46588ea863b42e54f14958425c25cb38db2e45b45c8ed1c283864afa21c5385f4ab272ab9010b94841726191227a2969297d113574a196b54c2fd5511d2fab0a5e0c31725547697d4bc7d8cb1669584750712f54c8ca762824ec5f91f2fa9b8232929de26e97867a62384c289316617ea18db13732d0b038297aae23c8989733ca9867a1628455ce10a13bc9094926e2248c84dcbf2e455cdb0cf2328f9c6286186688892560c33246789f1229c9312024645857d095194708489132e43b85c92b3bc2e4b31f619713e5dc5accf4bc3b92517e3ece30cf17a6589e93b5c44bd3743c4bc4bc1b63cd2f52c7f0e617a478839c220e7689790e0feb39490c34f42e46191f25c4c57d0e150c89853a5653c172979431b68585f96632c11e1fd5316142ccf08599236c83a6e09741d3b076a5e54c384778fe32c9291912f4045c9371b74ec6d91f1f671847cdb2b626c7d86da8644c9586796623c26cbf1534ec658979c64dc4bc464e342d570a99e627252d2f1de47c9089ca7a1c695870a1624a989191532c43253b0b1312be901063276384479a21e638cb31f611d1c6a58f30964ec8597d0ca6786192f17e33d610709c6658859252729ba1e3c86185fa96494b995f10e15cb38932ee41cad94f0bba5e5ac838ab3cc272619492024c48c92529e59d2b2861728f8fb0839922f44f8fb28630cdb0324b69a14bc8f8530fa29c9296962c959591da43c309431e60aabe9492321e4cf05f9575849292f42c4bc1a297a0e5f4558fb0c92fd3708398633c8c8f31064e4598db4ec2ac89885a6e43ccb09f2722fc558c94c45589f0fa2b4368ef21e1044198111e5848993d292474cf13d1674bd4307097a958649961662fc87a023ec12f324ed0cf42d250e14dc33d1f12f36c42d1938c67)
(br 186
(k 9 27 0x2c44389325e27c649866190116215f2ac891262b476a0e192a783eace2ae23ca70c91863bc7f0ca19e142405072fa50cd105715a29c779312424048c8651565f84792e1622fa838a12e41c4809210fa5845085091e192688b11725e854c5cabe1867790b1a21de33c7997e242708448fa1dea493109f1c2b08494ef4642e5432047d829c768c32824ec5592541c41d9f12e3ecdb0cf17e404588c92cc2ac224d12022c44f8a724615641d7d32c30c404e114136c41d3b0ef42c7d8cb4dc38421d390ee25c768b697e272569250c932c9b897a0225e5c94923236c449c61432e44a8872e233c9185d2321a2564b123a2844693126e23a808e347c1864bcb934e3246595312333c2051f08d2fc2f88391e19e4f8538ae1de4bc409230a71dea99312ce36c36d4329253c598a999e32d9f12f23e1dc67cef136464e305698625e7185397e17221d0712b33c41d2519619420c5691e2a647c204bf10736cf31fc25e1b8bf4ec4ec9189c9c29b8648b90c317236d2f26e32c8f8ed25c1866491913732caf8e10e34bd0b0f310e36c918cf162242a98991a219e41ce120223c9b890a762028f8b0a621de71877a1624a47c4ca32ab8f21422e430c8905f9724c8ad292156808650b94dc468a090219e17e9b99225e4e49b89b0cf384e30c94c40bd4e4b926e2349890147c26e64a321861c2648bd1b62cc568a71430fa1929c9c60e32da4095f24623cbf0709c68087090b4dc4e49b9de1024491f1312c44e4204e11c63245f840afa4ec3297217e41d490b1464550bb97255c8093111a42c8c8e119357ca785f0919de25e6da6e26eb38a10db47c47cb31073ec41d3b0ef17e718919962bebe88e82e9923845899e30842d6124a2b4b28b1262186ac9491da1c2918bf2324044bc5c9b620e524859311666489ba7617e8f8fb0ef23e464e31961c627664919162344cf1e467)
(k 7 24 0x246bb9492c249448d0f20e25cc31594f429d310a14ac3bc4ac839868e89191e23a7d94310736ca79671232cc48c6d92b28659c36d1d33c4046d9c61924c47087096636c43ce342c4e441d7d4dc38c9b9071da658908b085556123eac8d12f2a585e8b925c52d31155594485671552b2c993724a4f44746d85ca0e33c598779c632c2849b17e2b4469011321c6648b2a6e9c85c9895752f))))))))
(br 144
(br 78
(br 92
(k 6 19 0x4993e4fa0e4ac3193309e8724387997e1fc43c238e125e2c50513d48c41c9330c0c6798ee0ea5388f9f611f30cdb24e2bc598e3)
(br 95
(k 7 26 0x294559a2ab9af1261a2cc8651da29cd094124e2b46b89f0ea5c49a905232186186409772f25c54b2b24bc91aae1aea08899411c443d3b10f5ac2bc879360633ccb5923282234a1ada1028d86502d99e48ca70f314a808ab0a73b435c8b0d749c29ce33e434549)
(k 9 28 0x2665092b1848792f2c42bc959ae2544787f2c43090f25e21c508792b44bd670db344345591431b61b6ac8d513eab8286588d115abe95d0b65850709390627c8983c9ae43d3b0e122ccf0cf2941a2679da1f47d815c5299e1a21e52725a0fe8c87d1da47c47d5925e1e64786b95e46c7d8e313e1dcb304199e4149a8d70d646c4d8a515a16416cb33bc19e4688126e41c8d9530fa18c568871b6538108a51f2234890d12ac36d010af06aa461066789f1b64d4355011273b443c712e22acb10d12245383c8a52cc35c494cf15e27c3897114e56844a8216211e6789f26a38cac90f11629c55a3215e15e4f8832e243c6b83089f2b43e8a71592cc1ae248390fa3b4b10791ae0f2689aa10227cac90f10e28271a320d735429c894d4e108794326e49cd11122c99610716214e8091e00e8f8589de11c5589790210141c930a756c08e8093e3063e46a93d13615cb08a719646c8090e2923548d9532763e42b9412027684d4f309b1f62ac919132567c96119646c3852f0d7404388931623f84590718735c539191f247c5599e14213e838389f21566794104716733ce111f57c1e4ef0709123bd490632c4202ac8d52be47c47cdb1de295371371de8c85393715c1fc779a2578808d52b223c5388d07c9aa8f87d1595e44d86581e4d73547f09ea5655841479584564838d535232c3e8a11362c46888d11e29c5d4e14dc4d4ef0d514a2c480870a6e3bc9a9250828c86a88f2aa27c3e9592023b477a9210147cafa3620227c708811422c4a493309f3bd2f55c47c9e8d71e641cb08a98f33e447c4b53d2762c4468cb25e9b89b9015243b4b08ac9e668857cf923e4ac469011a26a8508d39627787ca321624c4968d51ae4dce143cc3)))
(br 66
(k 8 30 0x205971fca106b2347787194e27c4992d0c61c4929410ca3443999e0a738cad11e3842025699616632ca50a995e284890871263cc9e91f1de35d1b26e14a3ec7788b1425589691f1372c21c5512361de4087d0791423b4d51515645647f27a12a688539360a72848d09b1de27c4988f8fe33ca530c1c2102658c30813b4a08d72c2568292b20e43c8b30793454904995927648cc32b653c559271de2cc719014644e4359052e233c768a71c62ac4f8450ea4741c91915a5f841c8294f2464b46a93b1b69993724e3e42b4878bf08e20c9c8539e620a77a3e0ea3bc4b87f0c6474579121aa24cab0c338443cfb16614e36c7d92538cb9)
(br 48
(br 128
(k 5 18 0x8dae22bc619f23543a88d0a72cca888f2364e4248590cf1e44e4af2841e4cb0892b45f8d1)
(br 141
(k 6 23 0x3cc2545e86194e1fc458832fcb91421f2b88799628f89c92b41c3cd3d0c320e8e8839a24ec9189a90527648c4191d2242fcb30b132c4bc5f9c61e647cef11f1126b8618d113541c6b8893842bced)
(br 87
(k 8 25 0x1430cb24a17a568aa19e7c8f30b12e49183c962234418ad2b648c998aa1c26791f1da3e44a9aa19e21c9b8631ae29c4d8fb0d63b4568ef1b6508508b908d354538da19e48c9c8891723bc2c850b1a6886a9071da6187c94a0da1722a867a0e3cc6b8d524c1ae589252324e44a8a5112634508fa196344719712fc32c354cf0d52e45f9230873cc7793704b30c83a5a1b630c36c358a720e4accf0a12b438cfb0c33cc33ca99061e64785e97224e33d230bd1f417a258ad20e4986593735c3b47997e20e164679ad20a524aa8a723e5f47692b10668aea18624c5f8ed17a1aa4694325a5248c87d15a2e561)
(k 9 27 0x79887a6e5048e8ef1263b4598e307333c6a9610a52e42723e4c31072f4718ed042684a0949196464708354cf1da38c38ccb0e22f4ad08d05699ea98cb17a354a49621f238d610b11aa5c8aa3bcb920e35c4d867996196438fb33a29c768e10b224c5d45c9861f43556129221e5e88311a2244a90211f2e4418751c61242c969292464b88d72723b46788d12a294568712fc2c4154b934412e588ef384ef3545e91d29e3ecb924a17a538ed30a50c354b30d538c41ccb1332a22b4d7151031a66568871da23452987292254498c333c5745e8a51aa38c678b3332254f905d24a4e4a48b323217a6a8fa1f21f2ae97e1f2448d48db20e33c8f8a711a24c2c95517e4e44489517a6887c88e8cb2c48386a9722fc2c4d119e3b52d06a9071ae15a47937292588998a725a7c86b9260e130cef0f922430c8f9270ca29cb90d11ae29c779661aa384a899619e768588ad1723bce30d51da5faea172344618db20e10e3e44cce333c30d390c335ca10c317a3546d85d1960e43e8cf07123429c951ae27a5085ca324b4568d158479043a0e43cbf96b2ae2249c9252862f49385e94e1865f84099e1866b8b30935842c4ed19604a9f22c46182d90e678779da1ae4787727a2fc8c8b926e36cd501e51d1061f25e8bf33c7793738c8b))))
(br 54
(k 9 34 0x2b4cf13e3ec9b8679b61146188f10148c1c8571264f4f905a1f4ac8ed0ed3843847692a1a2bc8f21cc17433c618a71161962e871a36568390ae0fe4782d1da2348902bc6792a15a808f92246d8930fa38c5f8bd2ac22465033c619230a723c6d857126254f90bd0e4268919354f4328f21f4769712b25e5610f912609e5f9370bf50c0cf544ad7243e5a914e23e9689b0aa46c3e4e306195a4d49191d14e26c1e4cb2821548db121341c93d1da1f45988d2b240814e6797a26e2ac26c631261564787108a11e3c86797a20e4698623e3e47693d1de8d820aac8ed12e0bc2b82d30c2296117a1e49b91b27a2b4490678a70bd18d3526e2b4479430e226c558ef1b649c3f9021f27182047c98623c30c7920a4e43f89335c204b308f98624c5e88d344a10569790ae4d4558bd3e4928255611d42687d2723b46b50109b10238496ab210e688808e10953448d3541421747098615a458d509a0ea9e861a02142468ab97e2cc388fb0ca0e43e8d116415a4048910e24cac9051e646c3c8ef1c6194b089f0e32046b87d17e186468564d135459a920d70bd133204a588b33c1c9012367c85fa822ac718b30f92542b4e10fa8c843c5f8538539f2618fb27a17e2cc479e63bc810d50ad38c410f9053204890a890250c7787915e1149689d9c63889c8f3284564558db1864f4449074742bc21cd538436d2311f344b9)
(br 186
(k 9 26 0x6891f27627c354c31c625e5e88e95b41c5f8618d713e4984b55327635429ce333c344658cf1de2566a85691e2fca997f1e67689b865a8648d010b10ad2bc4ac7c9961aa3e55b0bd47c47cc30b14dc385070d53bc6b8468799626886897e0b1564989612925549c9430ed26c8c95b1342fc568bd2e52314a53caa93928624c16267a3a2e4328950cf2f47d9250b13e45386797e19e7191f08324e47ced4f42f4578b317221c5684d93d30ca10f91a25f4ac94323a26c5f893a5e8080e09c9e6768b119e4c4b0882a6e4647091d1c62e430cad9f2256918bc89a19e2567790724a3ec658929ae0e25f93928638caa85923e29d3d0939623448c8f90cf50c50a023f84992b1593e47693b1de19e6b89d92b30c3b4d512b28430c590bd2fc5c8d10b91aa708ef1b62bc68ab2336828d727a3b4564bd30a24c599611aa1aa568ac97d1da4f4498d52843bc6b8d1384294bf0bd2e433c593cc12aac8a14043e55514f19e19e9d8a72020d533d3d13d3cc9885fa3615e7d8c313d41c354d70b95844ec41d3d54d1d54435c4f8fb1f23cc33cc325e36c25d1f26e41c1867cac22a62f44493713e41c618a725a568688d53bc41c4f8a7276384b90cb0ae27ce31611c629cb30d511a464528e30725f87991f1a28085c861a5e41cb08cf1c6354415372025786a87791f55ca993915e7686d8ef0ed33c4791f08f54c5c93b16635cb08a711d38c808bf49d33)
(br 150
(k 7 24 0x12f23e23e8c92b23a1c4b39432460ea33d0711f35c354ef27a12a7688c9c61c641c6b9361ae708598b920ecd82ba6e47cdb24a1f28386511e54c918f31da3bcb08d51c626a54ccf0cf50c4d8b30cf38433cd70d52fc494b90cf1da10e41901344af0c31c60cb29ccf20e47c928ef08f986798499ae19e5f86791f3444ed3d13d48c33d010d13b50f)
(br 174
(k 9 25 0x10f159172538fb10f2cc6583aa4e36c2546a99e35c2fc5087d1b66a42c5791720dcacaa617a33c32c67a1e2e59b0f93b4cf20a1f45f84112a1648c93b1b63e441897142718498d719e2e48908796224c6a8bd34429c5e86d97252468aaa0bd354e10b12b241c448cb3522945e8b924a4647090f3125ad2b0a71120e450a02a89230ed13719635c1dcd520ea88b311f2fc2a2ac93930a1f46d94e48c22c6a95733c4dc6a8ca1862726d9722561950112f1c22245c85e9b6718a888797234480ac23f8779010ef47c5c93713b23e7186aabe1c67087787191f21ced0c30e324c8093b4f441c4bcef26c3bccd97e17a1da508b10d719e3284a9122fc3e87694a19e599250b12b429c58a6e1de4dd1f0db1aa5c85f9271c243c8c8ef1367180e0760b929c5517e26a6a8bcaaa52421c2fc553e4495190873443b5430c32fe3b4718f32aa388879362b257c9a9de30632cd70b917a33c538db6bc354e119b5b45252b202a8b0e1f21164046897e13547ca72fa4142fcd71de1de7186b9c23b51b)
(br 210
(k 8 26 0x11f14224c9b8b115a584a18ef1aa25e4ece31964f42e4bf11f162838829ae1aa38c5688f9862b6838ed33c2cc162ac98632c5e8a99431166788d8589f27685e8ef1ae33c9311d14e47c9b8d7276414509d129223aac8fa17d33c9a8cb17a084468f935407250ac21da5f892a3223a2f44748996714e49c9d93725635cc29592aace9c22c23549d972a885b4ad06795a719610fa0e4ac8d50cf28468a0217a1626185399635c9e879a02162508ef0af15a284cf0a158433ce30d12b2354e108116238c5691b24a27c7d9662023b4bf1231aa414b91fca71624746b96112633c4f8cd97a162568d50bd1aa3bc6b8a614e71831b0a50c35cb306a9623e8fb0b13b42bc679961aa7082c48f905256618e31b60a65793b2e447458a021025f85e8b10f354cb08b9106164d14cc2f4918c30a124c689011c227c95)
(k 9 37 0x26e5790120e4746b8ef1c238c3361f2498e32c29988b1f62cc2f4cb13350c2b5250b15e459c4a9da1f42c4e107f2e44cc6791f1423845c9aa1025f867846c7f2c4799552c260d01664e19b730e0b32e429cc317a1f26791f0f950c4cc9c8bd38433c5e8871f232c9d9c635e3e4ed1351c23e8568ed2fc2c438d3526e35c5f8d54043b4950751622be4d4bd1b5162678619121f450d01285ab1250b1354355892aa584809a21862f48c8d735232ca49d91e60e44998926a114bc88e942224aa99d067a3a24cc496223a3e87c9352fc624d10b12e423a2e9c20cf196589013542043ccd52025b47687123a9e85e8b14143b5250db615510ad0d52c4808419a219e5092b10119424cb908f0b13549c88f97238c538ad2c212f3b4f90e33ec2b5256642fa3846d9831f2b496d20223eaa9490d53b4408c39674f433caa856a7232c3e8fb24a3bc5f9c619e2a6589ae19e4056110709f38cb96ac2f438d1d11d6642f5550f96144096d2921994d48eac21aabe8bf92b1e69287c99930a2fc6a95a9999e6a9627449797d3424ec9a9052aa614958e115350c344b32da24a3288914e2e454c710cf38c6847d0e332c468829892f46254912a2862f46a95a1422045e8b92924d410ac21a25f91916d23e36c6593527a554c28f31261da5893318635c83961102354f90cb405510f91aa2848f85f90238468a6ede959)))))))))
(br 150
(br 72
(br 95
(k 8 26 0x6889633c4989395627c9b89d15a2946a839324aa90f0d50749189f15624c569f2859391410a64cc4e84f99224c7111d41c1c6529372920a4ca85050b0e4d098913e8084e45526e9a826e649274949aa3219e0cf2462a8d11aa27d2726e13e659071261dc8b0fa0408aa1ccb8893324ca91d24e3e44a87c95a19e6887d29c33c7987d2c246c6a8c935c0f9464f31921354dd0b14e2166788c9021a28e8d526411e32cc591f1e63386786b1f229c8f95310a22c47a4e11d1f24087d0f222c550ee0ee2b89f12627a3884e9ae2c21968e8f311e8c89393d46c184998730e21f42b87711627c499c60cb265010cf0a65688e09923a4cc538a526e274d13bc09994e79864a6e408cb1ae4049b0f915624c8389d14e264b9)
(k 9 30 0x12f2264949a90f06aa4e3848786b05f4ac49d130e226c2a66a9de1a29886a91e11d384989c61dcaf04e9a22847789b31627c5c96613a6b8709e615e3441ca02202205070e31ae8c8598632322ac3b9072163e43894a24e36c4948125e2bc3b89f12f23c35d5f1e61c635c8792753c464a68419c650498a3e0e3664b30cf274494ab33a62c6a8678a716635c9920e26cb10db13a23c719511f241c5289b262464808e12163cc538b31ae8d85c8af4dc50c9c8a7852a4e598368952164c51d0c62644982bcb146c3b9230918ae6b836cb11662249189326642c679e60ae4f8a98cf43c29c678e31cc33ca98e110627c1ac5991b10e2e89b09f36c3688526e3444c90248d2f2363cca5857a9e57c38c2f8a10ae878950e226c418770cf1cc3189313e35ca98db26eb0835cb11c66a8358939c65589b8cf41c306938ab04c93e8f88520e2ccb909f2c224e5990715e22c4d8772362e49b8d544cc914e4d4a1aa638c6d94f26e5848d9072824e4808f323a3842594d14a354778af1162cc498ab0a6568204d13ec59c4394f24e08733c2c8fb1161dc318a52b429c9513a57ca09351493546b9230d726435d1b1da2363b44f89d2668381f4cf2ac688438a726e27caa8771ae1ae6a8e114a17cc90939a2384388fb15a2748c88f10127c148790ee4dc538d721eb0853893a3627c8991921e35c1795f0db26e998718d62022747193756c38cab0979f2838354e10e138c8c99e13e1da558cf324af09f12f21627ccf10f1cc478a51623e4274d72cccb))
(br 78
(br 135
(k 9 35 0x9318627c9b8f32763e4679350f319e53880a0e4ac6b87c84915903aac2619c23b4328af1192cc35c890b21c25087c9722fc1d471083a9250cb88e13444986a86aaa6464b08c21da808718cc9a2404a563432d3514260c4f9531de5dc438cf1da2e4bc91f27a294389251622f2688f920e618589ae2c2598344ed2fc2245c9c613b30cb594340413e71a5615a0c34dca19f26a8264f9202b88a99592462cc2cd611122e42c431072172ca8a52e2328a98f32464bc838b31725e44656124a1f26a8c2ae84eca19f21f64ace11de2868c80550b4dc598d723e29e54c9b8a52322cca1a022c24d4bc9710b21c43088929e4f4588d135a4645299619e2328591f1da6a86791929e3b4e361c25e5acf916241c4f9790752e45785ca5650c56467a4a2a653841cc35245094f1f611e29cad94f2862bc7d8ac9e670830d0b3bc204b30752dab08e310735c354354e13126583c8f94045c4618c19e629c5ca32a88216709e63e4588cb24a48d31)
(k 9 30 0x14333c4dc4097e17e8f92f24636c2fced0bf50447c204bf13727ca092b20246c494712467c8891421373cc4accf34447c80827a7c9012fc23a6e14e438a110b232678b111f23248cd730c3448c9412e41f227c798e235c2e489a6a29c558688585354049b84f9725f89199633d070d70c341c5c8d125629c9b08c9e61643889f1061193cc6a9672863b4a497e38caa8d71562b4264b3246284ef11915930c47cd724653c6d9431662c47687699e1da778cb4c44d489983282224568570ee29c53cc48ed262404aca462ac8582929798608c6b943256464559de3cc8d8f908c98660c7c93b15a53c7d8e31b62945591314e9b8799a22e4e11663ec6d88f14e156979c22b4449532a238c7988ca3e26a7c84bce146c8992511341c3842c92522650848cc31e638861a621c224a7c8652624ac718d74dc2024c9192fc1aa8c8bf50c246809433441d49b0e13bc5c95e2d648c6d89f26e4eca990b1e629c778c699e35c1322488123e2547788f13e2b43c9aa1a22c88097e2842a66787197e1b66b8b13e4404678d71b63545f9791e61c4308a126220268ac21a217e408a11625e49a8b09c2164a091354433c709531de3cc6a9121f2384a4a322e527))
(br 54
(br 92
(k 7 25 0x4ec9e88515a564998752324d46a95f36c344af2160ed264ef13e1b638876a8215e7086b0ed2ac5088e91210f27c5f8ed099192344a7083b3e3185f90f26c21e7686aa1646c47d070c64385385397e3385388726e58483933216284ef076a1e7098610e4bc8585fa761f6559410d52bc4d89c9de2d63ecb39c2284e30409c642cb3)
(k 9 36 0x47c709863b4d51561c46d865a5e1aa5789529e0c280861a0e29c4044d90b27a3b4a78e146c2bc26d1b11b47ca790f2a65083b4e1196b085091f1aa5249c897a022ac285074dc59c539370cf3e48f8a138c2c2384494ad0fa23ccf21627c7d8f349c404479432f24f4a89591da1845589b0fa2141c4939410c229c812fc18713e618af13650c658db24e7c90f09f38476a6216730c42ca126650c7691b27a49c719de0e119e568cb1324f4988a72c226a508a9a0246c5f86535c2b4509660ac9f220c8092b0ee48c2fd1b10f474a988d9968587128214e2fced15e3547085f9560bf30c9591315653c931f636c102354a78cb25624c42ace224a888f23e54c4a99e1128389ba8602fd6133cab2d26543b51b0bf3549b8559f21dc478a71f63cd270cf0cf2fc798772163542686109929c29c839121867088ea364dcef05b0f212c2c8ed0ca32c870579325046a9666886a881166236808931ae1c42b49b88f1c624c3ccaf38432cab2b28c9c23e46a94f276214a890f2be23e54d4110218c202448610e42784dca98d5224d110708730ced286464938918c36bc50cbf05f99619c8f9430e68584491b24c418838bf23250c4dd1f12619c9392a26e2bc46c871164cc4984a9da20c939313cc47cc593b1e63848c92728624ca78d510743d2b0c58e12ac6a93723249ca190b1e65845fada23e22c18685a3615e938730c32048c94e20248caf88713e09f405532563543551f1266b86186194e42cdb0810992a65599e13e22429c8b38c2644389f1c62047096604195e808ab2661c4499611da50c858319022cc23e5599e0e6719420ea3547187312624e4085391f0e2554a08d51c2164a18b321c3b8618d510249c9f11b41c47cd702294e184cf1070672fcab2b4c9))
(br 60
(br 149
(k 7 24 0x23229a85a1e4cc769f261c20d1f11f474a784d52729e2c47698723eaf867b4e24c23e6a9861dcc58fb06197233c30c773bc13e85a6e29c26ab59c60e321e67a760d543c8f8709de9184654d23a48c354c914e4c4d710b23e53c9c8d715e162a694b23a4d47089bab224c76931202324918a73cc56c8f90141c4d47d8b927a3b4718cb1ae41d1b)
(br 83
(k 8 23 0x75c6590f23e3bc4993b23a0cb10f4d5371363bc564e1125464b587ca364ec46d1d30c254408631de47c838831e64ec688931321026199e2366b8878d713649c8593d1de38c2c4cf54c34438ca12cc1de42ca11624e4438990260bc418cf3b4204bf1191c24e48f8871f649c5782f1062cc718bf2e42fcb08b90c338430cdb1063e47d85f9e62cc384cb1ae33d2338c6d9232c246c3e9552721a28e8831e641c9a8b395a1624c8fb1421024dca991b30c4dcd710b3bc344204e32cc20e87972cd87188f8cf10e5882a88793640840932132b082fc8130c4984d8e31324a8719122362bc9a879a6e38c570c312621c3a8e610f23e19cc30894dc9385249932c598732a636c204cf13b19e71a160d62cc319721861cc408b9384c9)
(k 9 23 0x534649623b48f8d1216089354cf0809a24785792f1b624c85a3619e5086b8cf2b41266d8cf41c26480ac224e4a88e90211b2bc798e121615c42d0f08f5844dd0708733c19e979aa23e48cd71071ae4d98619e49c9b8b11927187687690b3848c8d723638c4a89f15a778354c90953e4af8cf11e4943e959102101254d10939aa768679c60c33e5192fc26e658fb0c346ca792523e0cb21ce30c330e4bd530874ec5988f9b60c327d190b11c693847861a0e2ccf313621e38c6598742c2e4769de1321d4838a51da5f90f24a9b91f0930ee8d824cbf3cc2c48113158424cd10b135447cfb10736c9389399e1621362c4c319e4388d8852aa294a889f1122bc709de0cf1743a89f089354438ef23c0ea384259011aa46cc30b149ca10bf1623244a85724a7184f88391e2fc21ccf1c6186579271de3ecad0e5831ae43cd51193bc658f93161a22c456a5e41c4d5372c24f45c91f15340434465a360cf18c499010d72944393523e126af93d0d626a2bc679620ba4d47c9c2619f23248c89f1c22c4658db0d133c809611611c26b89796121c1ae6aa7226ea19070b125e41c6b94f1de8d87218635c689f606a99e588a52be0e4408fb0d61d5271370ad21c9393b1f67189781f9862cc4f8e10cb35c4653b21e23e8581d55f20e49c6b89f2fc61cef08b38c2c47c9f611ada0ee4043552710b46c449071b635c588588d71aa4386a93e25e344808cb27241c8d8bf23c186839392be3546b9271012fc65a6e132405610a51627187c8679a22644d9660a54e4b91591321025c9de1863ae9b8d50b132c8d8e312a2cc38d270c32e4354678e33bd190678ed0cf2c48084a9a21dc33ccb2c238d0f0b141c5c8689de17233c7189549d9b1011b630c6784d4d54649e89510a202529511372246b87697216679859119624475312bc65)))
(k 9 25 0x1f21c44e4990f33448c8c910b14e5c82b29b8d542ca092320e24c538649da5f853a9e14e6b8839b623a41c6ba022021ae25e17c7698624cc904f27c47809ace21c508a70bf34421cb918741c35c80a8638c3449c9de8f8538d72cc2fc4052f11b156838a71c238ccb0f90d53842b4a72a614a688c90ae2fc50d071566786795a2fc7d86b0fa284ab1661948d9371aa19e6886891e27c6b8ef0f3464538678649c67c86591214e15a679c214e2fc319729388588f1aa6bc278689da24c8c86490e19e93877064ada6b83b83b9070e64f4bf1aa658768d51943552b0ed17e264a70c31da1f25393908133ca115340433c5f9c61c608e4c88f15a2946b8ef2cc186858e30ef29cb943c11c55863067a725089f0d122435493262564a0870868a4e4dc3b91f3242643848e8b212471889186528508e223e7789b0591c68c88d8d71aa3b45f8cf3cc35447d1d2e4156648cc94a354498ed12733c3449914e1aa4749b8c92843254111d2e430c79a0e26cf903850156c688db11e2b44493d1864cc384a72a6156678650cf35433d5f1271c4498ef17247d230c309b3e48c871254af)))))
(br 156
(br 60
(br 186
(k 9 29 0xcb46ced0ca4ac508b90a11c27193d12744c6b88ea3e46454d010ed2024647791d19ea68a78d11da40444cef354475310e31c28286784791b41ca1883a3e38c4d9190cf05d344ef0ed1c65c91307120e20e76846a3e2e446ca71234645b4598cf1072f4538d712f47c958650ed3545c85ca32038464cf17e718af93617e30c5c8d520a1c28c8829c6778a985ea362365392b0ca23e718d51721728c89b0b305d3445c9de1bb0e0e21de46c98925344b0891a0232c384b3046a365388da8632429cb906790e19e779c62be4d85c91f17e8c8ce1b640429d1f1ae384384ef11f4645c8c90e138c53cbc91925667882a263fb861a2464778cb15a2e4929692a64f4448e322632482a6e17a23627a499a223e19e9e9423849b8938e113e7186d95a0a1474928ad5e428505232042384b911f5644144d0b919e4489894a1c291822ccf3241a22e8f90f93545c90515a27ced03f98626e6a9271273e4768439a226c5696d2b220e499434059f0c30d7474bf9772ce50ca78b317e49c54d011963442dab38f9306072938cb10e35c5e9aa1944bc8e94f1de89867a0a11e92891a564c433cc493b20a474b68651964c4a88a7464202919051a29b83bc6d8bf2466a87d9f246498a3e0bd47c384ed20a354b91250c3226839921de3245f88e8c917e938f923e4dce35ecb5b3e23cac92522641c828ad1723e4979230d712c4d8d10d73249d824c6b1323548f9232024ecbf1f60d567ccb08fb3e6d8b31da2ee718b38d72ee3548399e10730c8e8709722b24785e9b632c828f916623a2f4cf0bd13e718ce1aa33c4795320a35c474a724a65c95853a322324046ba3e11e83859c932e441d131011b69b95e1234dc4f8d50991c23e4c19612625b4648db33c5c92b11947c328b99132327190149d33)
(br 174
(k 9 30 0x928a1a3e3bc32d231b6808ad18641c8f87ca6e24e5e96111f3cc5294d02fd2714e41d014d44d52b0f950c29c68a4a19e828e31592e40ea24c6a92f584828ed1c66484f4a19f238c80a621a277b3220e40467833d2f43cb287197a3b49e9c21010e4499250e14d45c91f20a4ed130e116630c5f8ad1328c82b29b89b8ce2e46a8a69f6284778d12028f8538e3494b0893aa625e898e12763b482847d3710538c2f4d50913845988f12740417a7084b28421c584c334457c619b12a64ecb943c8caa20569aa4f8f314e15c438932b226432cbd14a23e4ac978d72c2508a99273444d92508f4c466d370994643e5051de2022c2678f31b63b44f891a5e24429d27226464529c2232414708d124a1de9e9720ab9aa679252321ac8f8ad17a29c5c8a52cc5446a95319e49454d311c2584c90cf1054bc36cf924a4ece361c36c538d517e2026b9371350c341d1f0d729436c0f8331e62fc7d9261da47d2f0ed3bc4dc5f8ef38d1b)
(br 66
(k 7 24 0x768ad071254448931374ac4c8470722942a25647124e7c8718612cc49d0111b18c35c5f9362023289394e1f2404a10a720a5c88f8d112733c5c8bf1daa18689515b4524689de1c6405190d114d33c4791b1c6614529011da324e10872922544f8ad1e635c448b323e1c2648b9142194688769861ac3445c8c924c23420ce111d49c649530d61cc8399e2362b4688b929caf)
(br 54
(k 9 35 0x1da59c448f932e5949e9012624948992317e1c65388f20e2868f8d70ef4dc5dc67a321c624c648b9196464ac89b1f63bc5f9311b630c9286a9e64ac8287714e23c43cf91271de354958b399e1aa8099f2f69186a8cf35c40415d234dc49c5c93744c354938a72da196918c90292e48999f2c24dcbda5e1da385070c91f2464ac86a9232da8091d1c64c450a3e1aa1aa4c8bd26238c828ca57829d1f3b4ef38c6b8390ba1d46789314e1c64888d1123543e84115a5242e42e51f12633cd14749586a94b3e438d13113554508aca0224e1f68f8b923c3e4649a14dc47d310d524e8285c8a719e26a7188d1f21c64487092a2b43b4711421f2385012622623b5050f92021f28998117247c8f15923e9ba1e1132e4509312c238c9b905122025250d11612f44a8911948caa209f1a25c937142068ab20858b30a2cc6b8bf0723163a87d12a2842e88f11a25e48cf947c4949ba621a2b08659c224c3e4cf0c31662fd0115a1924c84a8d11665b4c48678ed3e45685517a44c2685691211a4991d0753245c843ccf17a2e48e9133843b4ef11f4948289b354404384cf4643e48e89d8e12643e47111225436cad1510bf49c82992192384410ad4c433ca110f404e361c404285352da50c4d868a7a464708b91f6186324ed0ed32c29cb30a71e647d2711f35c29c7692714b26e24cdb18c0db2bd2f2762fce30ed0a738c6593d0d538461830cad4046b90e1e647c718e13bd1b)
(br 42
(k 9 28 0x4d4f929e56c9898524e44c929052f23b5530f94f42cc5f89197a5c85f89347c8c83e5533446149a8cf27a8e8a88c4ada1929a856a4a4145c8439263bc324d72321a2614e13542f4651511496853709f1b64bc354f91922b4b687ca7a32c244bf20a25e5c845a2617e92867a76464e319d2da5550113541c77a464c4599850c34746d94309d9725f8769f232c29cd710f4ac8988e8e114244c4896d25648ccf0a74944d449a3e1728c8d108f404344650a117a34447d570ee46415a768a14047086886890e1a2c48e1226464b399e172779aa08ea0e438ef1723cc978688ef29c5985e9962fc3b8d727a34280a362025348c8e120a9b8708708bd1724f44da1e46c474db0cf4048992523226a8f86797e2ae7c8709de4ec9b9c6ea9590a10ea254708bd26a474988c90af3b41c257af215e4482e4648ed2bc8e8e31c244c9b9272443e867a323564cc8f937172688718d515a4ecb6a0211f19e5084d08932438c3a9c2266384ed0751043896d0af9272467c97911a9e99112723e688488e14748c868a622da15a9aa02cc8a991f1aa0d53447da3a4c47c95511e414b085ca261262f44f9c61da4d49285ca3e4147c8fb11f38caa961226ab8ac9134dc8091954426e685c927a26e92838da75e4475b51495842b5011011729a88e8752f47245658b3b46849e8ed306a98768b91c635c4747099e11e2e5070c91c6899190b92323251f0e32a698850a0213b49c8d26ebd9ab2a224a354a98d70d533c9890524644c8c8e10c34f433d6109a9aa80880a6e23247ce355d8712716947c4bc8f94e2e447d0723220e709370bf3bc6b90146da5)
(k 9 24 0x4c47f0914748c8e120a44c8093b12526a19e9388f23241c7085f9921aa5981495a0d147cb905f9aa769050bf35c1aa33cd14743b4478a70c336c9b91954c5e48c882a7a47c9b9de17752c899251363846d9191f64dc538ef20a71854c910d13bc354d712358435ca111d3848991920a1ae9393111f2469b84f4c340416c344d51da678678bd17e27ce31191a247a66cc97249c6795f2564ec7c95315f4bc7d86a9ae11f2e5070e3554479610aca3e9b870a0a26e2d68fa261f23b49aa02061a3ab392717223c8996120e2bea987ca6e24a82a6611d3544d4b911e4047195526e23a8992512523a82aae4655103b5075ec598cb1ae49c809131c60e249c7099e25e44c939372fc2651909a99e2028c9792aa4743e4e31f65447690524a4dc4d8d735426aa986aa3226e4bd0127a2e4478ef2561aa928e3226ab8678ef1c63241c55126223c1c9010fa4649ba3ec384d91924e21c7787697223c7083320a17e6b8619921deaf8af84110635c838db47d1b))))))
(br 66
(k 9 41 0xab06788a30cc288d26e26e318558ee1fcaa875126389920e420aa22a2b0854cad12427ca50b221c70861067aa250854cad35c778448e123c35d1902a986538558c9244545010c9087544b30a719e3b4b0985286404499a20ba32861861aa24048c8cb12a29435cc93541241da188d123e4dc71919082a88611aa29c498a5091404244592465f89915123a414b906a99e3b4718ad0c92ac9b90714e384384c30e13bc3bd190a72e41c41c4e31722848088f1a22947ca3e1f238c41ccf11e3cc3293d1aa19e6888e97229c2fd050954648086aa761a2768538cf20270aa24585f8af88395629c768ef2da25e4ace10ab4643e98616b47c3196d11e4649e8d11c23b44d94324e6d88f8d12e45986499615636cd389313e534598f31a2808649ae1a22ac808689c249ccf0d119421c196919ae47c48cd107e3243251d1b62fc5c83f83f46433c930551dc324c30ed3bc4cd050f92029b9aa11335449ccf1b626c779251f24dc5391f2321725f8b338caf07682b94a34441cc912736c4499630c358930ad29c9b86493120246453a3e2cc15e8f9e623a5c8538b938c354ef10520238cbf10135d1b)
(br 141
(k 6 22 0x24e768c92be6143e9432bc8291f2760ae29c5e9b623e838b92a620232d231261a247c5e9373cc25e659f625e778768ef0ae61cae8fb26e224384e335424c718ab2fc2fcd7)
(br 87
(k 9 30 0x610cf1c45f89394338c2ace10fa1dc1f43b9aa2021dd6111d13e2b47d96119683843a3229c0e25e9720e32f49b0cf0d626c5985083e97a718fb0ab1c6658678d141c21c3eaa610e798bf17212f33c768d511e2e4474e30fa2fd270bf1b638ca709f1aa3b8aa1353b44987d0ba254b893d11a4c45381c9c23442c889132778528a11926b82ad1f1323443e93d20a3547187197a2e4778bf4dc32c5c8ca25e1566790711e2e45f93712f2263b44d91938c2fc809ae1da26e719de19e21e4bce31363ec264cb16725e6a9370cf36c4ac679ae1da26e719ded582fc598ef1ae32dab36a2645ca7a11e2ac3b4ef17e3ec6d9273441a21f4cf10f3b4498770d141c32cc911d2cc538bf1e620e479252321da5c8fb14b29e6d88e8e314e778d726ea88939aa3843e99e21c43c8992538c4f8919263ec7988e9b63bc3b8679ae1c64785e88f15c538559422cc5f8768d52e43445ca7a13544c9199f1de2b48383bcd14743b4b90994945388091e2848293158427d1926e0ed49ca8992c38718951a2328558d526a36c36cb90b91c44783897a2342f51926e19e4dc6a93123a6495547c6d)
(k 9 36 0xf90cf2f4718ad1661dc328649191e63551f0d11263ec528ad1f250c598939c635470833d2728227ccb1414644d84a23e9b8354d11667785994e23e3547789915641c689721c633c5e86799621c7785b1363ec9da1e35c5049289a9322b45585ac5d3449b8b914e294bf0c90992f4404d12461d476843ce326a20c8f8a12cc344650ed2e42987691211e539370b936c7d85f9ae1562cc9a89f0a61d47d95b19222441ced14e4dc7199624c29cad1b42f41aa938a526e5f8b91de384598878ef38c3549a9960e22fc7098b07531667abe2be3e5430bf26c27c82a32ae88391f0ee13e1f4bf05523a50cd111a648870ea25e528290ab0dce882a9aa2844780c4f92f4325610bf4149a8a09c606728643c479a24146a8a53b43b4ad0931f43b4649130fa7099e1967d841ccf23e21c4f9011da23cf30bf1c27783250713e2f4db12535c2fc13e719929b84694e0e138c4f96606114e36c5e9922951904994e18c439253122cc2f4ed08727636c539c61b66a93d2e5510fb09baa64f8839b64ec558f314f0bd49c154d504ca4e5582a8ae29417a4786b18c5850710e3845399e11d0ae3e4e326a23c5386511d2e47d8f326e48d1f0cf3bc2b4d70872d62949d8f32cc8b)))))
(br 92
(k 8 29 0xf30f330c9d27649c919672ea2040e26195510e20447a3e619e644c8d87f2aaae97510a1e6929273e43c87c9623b40c320e7992708a4ec91905102265251f268849a3a1e65e943075354344c9119192b488389d14e26c3f92511e4148c9b61b614e6492312e344fb0bf2ac4649a88f992354839591352fc4d53d24a284244fb1625783248c8bd216564529431aa3ed512cc4944f95729e4dc2a89b12e1e44293d15e1fc878ef0b3a862748d8db1922ac6aa324149a9c620e4bc7c93d10a50c859272ea504598e31b6414e1)
(br 78
(br 168
(k 9 29 0x812325248595d27a4147084d5272ce21d2f1310fa44c2c50b50c35c9a8af5041f43c83ea661c44298915a4f4b09e60fa4884894910f384439162ae7688c91f122538989422fa83814cf92a6294a788b2822c87191216255885841d590db21643cbe93b624a5a6a5e4aa9052c20813543589f10a0d73e4ad0f34143e47108129d1912b46c464408af1b61249a9621aa43d490d52025848d8b10b24153d053a3e4ecb08fb19e4044d97b08e23e6b87c93e59ca4a623bc20ea091b21e2052f1791750d54d52f0db41c3553d12f41446cf92827088d93323220297a260958f24dcba8ad1aa4f4e107946c2246aa0241489859284c30b0a1e2c42fa709352f20f28289aac29895f07d41c428a4a7a29443cd51221c41e5012e20d53848d90b22441461898962ac883a821c24f51304f99e35c87a320f27685932c0d721e3cc7907e2ac578634dc678951265249e84091b354c322622ca190708b49c979050f324e66d411c614a808a088b2924048793123246c799223b4f92fc232828ef32a47c838af2f2624c792f26a56433c61a1e664958a712220ab8841481504464559e61aa598679b63b45f8591129284dc2fcf35644ac92a3e23e808e11da4ecb892712255418632d251f238476a1e10b54c83a922ca0e143d2b5f43e5130f946c21ea991b1de29ca48f90c32bc891310c343caa9071da44c92ac21f243c3bc8f9126a83850f1623b46a9415e4d1)
(br 95
(k 8 24 0x2ad2732c9b8d71de47c3555713524c56849a36594839430c34941c8a50c34144d4cf042ca5264b0907246096554790ae232a08779862c28784ca761329e86b9aa4144d9e64bc27a49c7923e244b89792b22d6a4823cd55044d50f0991863184094129449c67a2620a26a928e350c42cbf92715a43c4d8a74bc4dc83a3615618620279a6e5c4b08e324e286a090f464f90809f248ced02050b23626c9794324e7c83183927c428408e224c3e4ab0815e43e4ed2aa1865288da321f2a0a621224c4419332aa524a090109948cb690724e50c43ccf126262528989da3bcd1)
(k 9 34 0x85a9e8c94923249cb29672b252c9dafa929411314bc19d611195fc21d5316115c50844d2f286464bf9f20b120abe96135c494a70b32764f49a85f25e23c538ad1425844bcf93cc48c929a2678fb10b1ae6d83e444c9792324a294b31a20f95853133c478589ae2327089315a3b47da1e13255843cb31c21f28287c95a1dc4789b1f62ac6d9aa46c9b8708e32c248c6b870a0a36c2493d10e12213e584e12b238c4c50b25e414cf1190b13848f15935438413e8c95f20a6b9552b2a08ab1da13215c5694e1561e44c9a22324c4590ad224cb049ce350c978571b63ec21cf31aa1c61aa3445520a3ec989661dc464d726e46c3f8a747c2650704fa4642cb08e32a64ec7c8ed1e629c43cb320e2ac4993723e8083e4c1a3e59c339611962668988391f4ac55d2527a23e13e929232e2af8afa361c246d050919c24787094e11f2267c98728232c829232ce20e9599e13d385491371ae9888f96213125670a5e3444f4838aba024d847ccf1014dd0b11f202524a095915644c8295b16242c584cf4643e43e4585130d547c798b2a5e1f29887cb122c5350f325e4d8b0a921f2af8a5a322c28292543cc309a91927a42c385052922b68387124a1c2588839a2618a51662628f8ad1c60b14d44495920a4f4a492f2c22c2708d514a02a458ad1262626888515641ccf1313b4ef)))
(k 9 36 0xbd0a61f4568449c22ac5988108592b23aa690725e62456962524474a70e14f446cb08ab17a9a867a4a0b133cc48ad414404ed0bd3ec33c598e115a7988f8bc8fb2248d90524a3cc6d8af2926a819e9a962494a08ed0b277815333c5799d4645383c9964bc778b4b1219ea489324a588678521644a88c94a23ad08ed4c429236c6a89326e3c8838af2024dc891de2f4d106b0b64f49a92b116404659312c2164499372362ccd70d524a5c43a89f1562b45e8a520a4d4a09192fc116678b38979da5f44997a19e4a83894a25ece88508b2b438c8f8a615e49c589370eea98859aa16217e6aa1e41c33cd70cf2ac3542f48b3cc174568a520e2ac6b85326e354db0bd1968d8568cb1b6474938af1c646c808930cf2fc33d1f11e1e66b89529c29c4093b2d63b45289f26a57c878f31ae2fcb311b23a36cfb08e85599e43c8388740441ccb10223e5350511220e498659da3ec6d8a9a621968d9370f329c42879966689f205926a678ab17a508658d108332cbf33cab95542c89877076b097d20e25c6b82b842c810b333c3cc751c232c8cac235ca704a61426267a862168f89f0c621c528890d720e5891d04bca723e2266788b2fc2f87709618ca188713e17e6baa61a219e3097a03b1964d47c97d28247483902768154bf1624986b93705e17c398bd30a50c3195f12641c4c46b89347c6591d46c4ecfb0ce94e33c6b8852c26d84b85e830a926784599629422c9f12621c574b1131534465331b621649d3b1f63b44bc5f88b2ae4dc4751f16b464f906117e3b47d92550449d1b0cf384e30929351f64c4ed3364148f91b11f36c8585086b23e4ec6d92b26242c9b91b11f25c7d9a21064589a9263cc1cc418858d65f867a32558538fb1ae32c1b68d9251e62ac598ae20e678838f3196d2833c711b43456106b0ae998851132367685045750c33c9317e5786b8bf11d524858414b12bc7688f9f2344878a1354c9)))))))
(br 144
(br 66
(k 9 28 0x4a9c23c87708f89d224768ef10e4542295a25c3e83094e0ed354a11152ac9e82246a93a388928ad11e074318a12824e49794a14a3f8288791260e46a8ab08f1aa22c4b8930fe1dc53ab22943891a2c244c6a8650e61ac4a9170f941c568a70d51569382e9120793e4ac94912f1fcbd93938c2856d08310538c8392f22e4944986b1b61943989d15a505431071120fe6a87929454c3095912d36c2246b2723543c89504a9aa234539162ace133c3ec5284594236c3847314e524568890d6494d707727429c8d384234ad0529f2398f30ca23c2e84e90e1c22245923a08927276a3609d384d50319c26193d0870619c23c85d25414a99a32112465151515843884646a9f23b5010a51c25599614245412ccf1964644986511e38ca096609b9962b26a91b0cf224a52921da4a8a48ea24c1123f8a530c2742902598649c564750ba3c85296626c22e5289b24e1e4679252826d8529de4141aa36c52ab230ca13444e44183ca462c6404879da414bf08b9370d54bc3551d24e6d89ca824ac24d0f24a41c504ad0e32ac4184146d9261aa8f86d2364ac928a711222c709e61163ccf90d52cc14e1648b0426d4239051aa14e5983a9421e64b88325e49444c8f95a1fc116a389714210e7c9250932b4828770ae1cc7187f0752746d8b312c35421d070e424c6d8d622e22cab33c5b4af94324a3848e821106414898d119b36c2b8391562cc4791b3ec24c38c3cd1f354358ab3bcb9)
(br 78
(k 9 30 0x4b1f65847c93d26a51cad91323e0713ed071de1e69591930c2c27ca6e20c254689050fa5647d95626c23c6884b9e620e5586b1362cc30d492323ec41a361861369b8fb22649c4f9b61b6a1852cc30f346c23c6b1da3ec5589f13636c41a4a38c47c1e48f1c659c808970f946c538ef24e1e683880a6e1e65584048f1e65c4559055844d4468b2554bf06d91e41c1488d1551b62995b23643c358b31de51c958e314e3ec4f8e12e422e258fb25e20a499612a638c5982847130c6d8ab14e3b4528d11c26782888324a3cc509272865c4a09792923840f23586d0ee284890c336c1c2618c219e388448f94047789b0752cc36cbf03c99e0e22586107646c3589b2e43ec709011da30c8a9265689288c92b33c449550bf294809432c22b4508e116646cd707ca0e1863c95b2860be7989f2261562c91929623c3b8830ad117232258c30d12ac284ed04b10e15c2381b21e41c9392314ccf0c33bc12cd712f075344db06d9621b6688ab2fc4ac12c12ce11de1fc938f227c509661621a2a08e3202284c192b0bf2cc468e126c2a25549eb0635c598ef17e5248ca366a8288791891753121e6828f22548a96d2e20d15d4c489522eac96220a184aa92f5041c23c986183355350b1079123185751ae8c85883c8ca25c3e94a0be3547d93e0688f227c3e8090924d48b8a55648293d2aa5c4a08e20923547d87d2ac124625052243cc6d8d114a30c7d8ab22e33c9e88912b525251250f236c82858a5e3447084199e2fa8b91b1594dc1e4f30b1354ed03b90123c1623ca6255405891e4c4aaa92418c305236c38aea0da7d84493e0ee1c8b31aa3cc8d061871079354d11645656107693e33c61847136464898590f21c46a8632b4cb)
(br 60
(br 106
(k 9 33 0x1543cd250fe56c4184cc5538c30882a3e172598510726245642a97a24cca85ea7a09c9592a246cb9154528951367081264597227c528952a22b4508a19621c68d91f0b136d350fa0e33122a97e1627685892b4041422a9861691542853d20a2544d8a53e41f4695171da20cb09590b14d43f86119e22c9e8592720aa8089711a1da7c8c312a294cb03a99e3bc9e8db18619e5e8ed13d164498952726886887d2663448bb4a33c7788b24e2f29a9952d22f26b91b30a1269e92b0d7754b109b1442862a8cf1daa48ad14a25460cac9425849c80e4a11c6c482a9c28e8ca8618ea2f48f9192022340e5351f24943e4ad1b41b4528a10c24f4284f95543cc51cdb1ae116928b31c621c22c9f22e10724ccf0cf24a528950cb1c67c86798616223c4a9da58419e5c96922e36c6189b3441d44d4cf1723e4a10b95541167c95a96832ced12619645858a2e3326185897a23612a279f213e22c8d117196294619b61162c4479721de32c6d8c30b26882f4f919e1fcad0ed11733c619421331a2544b105e2cc5c87f12a3324989f15a38c9b0ef19611e45cb112738c2c4db0bd35c3bc70a3e22e47c5e92707267b0609732a5accf03099ea39491474f49c8af9de5cc3e58723e19e809230e31f49b8a39864bc32c679a21472c5054ad75)
(k 8 25 0x2f48b89a98680a6a0e6679171171fcf924e2e41867ca32172a195a0e44055905c8e65889b0e32cc7787c84a986294c493322a41ca199522e24c2f4b12b226cbf1171b52a245c8a95a3b5250ad24e26c778490ae50c9280926e5645c8b1236508569ae162689f26d96215a5e85e92620c4588da32272829610c3494415430833ec9389b1231da1626d9a21864a861a0e17a598619421b6414b90ad3bc3e4d723c12c8388b0b146ca189b16624c454db1de5d4418d70b22e4e105f8b99b61268f88b2e4778d70bf0cf1cc1ccdb54c2fcb31da08b54cc30bf56c2b62fcc324a4f47688f9425cc8b8e11162e447cdb12f5fc2f4d71de8d82e4b116625e61a5608f2e49b3cc7689b08715c6183b09236c3989b91626e468a72c43b5390ed0ed46cad1432368c89791740436c8f0db0db4bce30529f22344f92a0a229c6d1e61f22c49a99e169385150e3236b082b85d344cb))
(br 48
(k 9 34 0x2944a9a25c4a088d2321064cc4691f2564f48e84b2aa9c9aa3b45387520e1549699d2922241750b27191a1c63a86d14a1c69b825c931de4643b8831964490707711951c71a36568464cf35c2545288d14e20c9b8d7083354718a19b626d530c30ba9da9c8392a22cc438ef27a3542b48910638c6b91e23e354f322a196688224f311f46c719071aa5e9c2169404710e320a1aa45ca093513648c45c9191e2825286a8fa4541aa679471c6a9a320cb465370930d52924f48a94714e1ac499b61743288c9963bc4a9ae2d6618bd1a20a53549693512648c8e8d10fa30c1e643d190eaa9af22ea9783ccbf1ae3448e8bd46c32d072c423c65ac206191221c3a8b11ae0e46aae25081c47991d2564bc8d8469b625c4996226c2c8a710720c769011071d471832cb11e66789ea4a2ea234550cb1b448c5288d2cc384d70f32362cc718d514a5e846cbd224b081866aa6a5b48d91725e2c47188d0d549c4d8d711e50852cf321e4d47197e7c83cc6d94723a5d40631549697523cd50d63ec4196238c9a8cf06325c538419261e62687991f2463ec3592526a29c4b97a1b4709390838bf11638c8a91d1171ac45cdb0ef0cc4b90524c3686d94e1dc24c8f136568238e124a154778d1224b9)
(k 9 39 0xa990721e5f4a18d719e2ea708cea2e4dcc491d1da1e697870a7218636cd10db1da1b6618cf1ae4e483a4a1722c86d8752b4809610f311a508509c61c610e7081d4a19c65e8f32460c67095a41c6d9721e64d85712640436d1b09730c38c5c9422361425cac20c3202448e112e2e5370cf19441cab0e13b43cc3ccbd1b626c7d9371c646836c768ad20a54c7d94121e10e7c8e324e41c15a36c9ea3e43c8a8f91c64c49c831384bd1512844191e021e618b9224bd1c6404829792821143288323c3907099e40446a9208b22412e5699e8c8618fa19e384a49191da2ac499590724a85646188720a5048387d0e24948788323c508cf34413523a1a270955544b91e65e41c8931da30c4a8753542b4538931da46430c799127785e85e95a18c9296112a354389ae1aa3445688f2cc4bc8b87f1365649191520e35c478f30ea30c768932021f44a97e0e10830471d4d51f64149a9591362cc718931ae27c798f9254468ad14430c5c8930a20e47685d236112478bf0ca1726a8509ae2cc3e8d11646d058858a6e35c892fa4e46a96123638c8c8592023e41c63695a658a5)))))
(br 138
(br 135
(k 7 23 0x6b51cf34e433ca78e217a4d97245c6183bc8384c99ea99c214b3843591e23a3284a93a1c258870a021e6be858a6224a1863592f1362ccad9a235c3b48b9252869b89b848c4c92d11a224e126e4e8a49622b415cc923a65833cb926e9585451d14e56c958a11c223c29d0138c2a6a3a321923b49b84c9251362f4589512e4fb)
(br 153
(k 8 23 0x6d8a08b92c28b8c31473bc2e52324a0b92f2654d38731626da5e24a28e9c8ef3cc50c6796d4742e4918779e645c568b124a4bc7d8cf1b6a986491d284234978a11862c4ab064a6e30c26445d99344bc87db023b45ccd136c4b94722e3bc6bace26ea985c9e624692892892932ac8a11625f55f09c92322ea08b314235c2ad7d20e32cb691d404504bc8c32fe4ac26450d41404509251de4e89b96d38c1629b8e32c254c92a622b25dc6d8a70db47c274cb12e4fc6b84e4754dc3cc5f13749471879879a8ebe9434642842a63685d2720ba5898629ca18831de36c4d85596132c4e458a6e2cc6b836d372a66485084e48512a558ef1ae184665370da2cc4886516441c48ccf05599ea39171611652ac9ea5e16132d1d06b27a20c9c89350c2753113d3bcd10ef12f36c7997207526c418d720e5e8a189738ce1)
(br 72
(k 9 27 0x1b64fc3b53725a1e68b8afa3622e8e8809396942729191d282a58a0afa1da7186597d2ca4dc6d9a20344db4e4678b111aaf8a59c25e4be89c94140452d434bc34452cb93bc19533c504db4bc474f312b5f44e846cc94dc36d490e138c5690154427c3451d1720ba5e88ea925b48b9a90bd5444aac222646c33c7792d1622fd070d14f4505431ae2025b5170e123e1c24e468a369b85e8d722e33c5716517e32c5891e26e3b4ad2560ed1dea089f1625f5250c90d74e446d0111f41ca18651962023848f256798679c6b485f4c90c9344808ef2e2504a48ad4c41c213756cbc91b48db114e5f4b29130db54d1909e9c254c9b88906d99ec08e16b48085e8222a6688652c21726253d13d1644f56d1a1645390871a24f4ef02f4991969c8359922b57115f0c92e4689551de4f441053d1d4e423cf30d136c8b97e1a23bc478ad17a8983b5392022b49524a2c219268a9229258846cc9292988919374658d0e1107256c48a0b6254c5055f1b11c4584649e639e8e8345615543853f0a593225a4ac918e373c9ba025b46c447a92192928ef0b29e62a691a3225a4dc6488b972464918a39e62c2be95323a25a584a9956282978e364c4049693f2d2594928b919223caa88e9655247989ba323b51b032d195044a9492b44bc9191b156584478e32da3bc7688d9c228448d191e64749e90115a428568c91e64653111f15648c7989f25e51c6b8fb06b0f336c9189f2264bc8e8fb3245084796623a11a1d4e128627c799961426788f8b31de2fc9189b25e1de3b897a6e41c5396d0bd464504fb0cf524b90769a21326d8ca17a384e34e59f)
(br 63
(k 9 31 0x47426e9c89ca5e2b55f16132c5c4b128241c47c798cb1c614226c598e30e35544dc7199641c3cc8f27a978a793760417a978f348c59c9b8e323a959c25848e8e31e65c4c08d73849189d15a1c45088920245c4f4b696513a1c4c99811f6c48b92aa2c4afa362564e4a98db15346c79a862729288393722e50c48d47282a48a99231e6494839de1c21643c9010e232c4e8b12922b4c09174c440410a2f9922f4504d10c917435c8f1012825689791f22e769071961c41b69c8cb20e35c80ace2861e6199621b617c9b0a1a7248c9589527a468ac901074d48558d72844dce30f32be9282c4d112ab6848ced5244e43cd413bc51c8b9374c446c6790713e11e778c322e5644289c86617a324f30c31b632d2f1770c347c678ef14e35c8393717c2f4e3385750b09b632e5f847ada20c598ad1433ec2826898635c8388d9e654c7797d1494c49b8cb0cb2c236c6b96717233c7797d0cb25e838a111b3cce10ef38d3f07994747c898ad0e141c385610bf4dc51ccb1c61473b4b90f34043ccd714333c19e928ab1312fc35d3718647c584f30688854c4e120e5b5170a58bf41c4f479a2e57ca88cb23e38c89a3a14720e799254ad69067a8e3bc8989197e38cb387992354c9b8a08a79568f89314128e35c929b68c8324ac8712c252424a678b32844790a10a4e4b90ef4c43444c97e272898264d12540c476880a92568688b92f417a30c76a723842e4c903ed07474659a2246958569c619e44ca116958c9b8265611daa49250c94c423c651b4494b109511a2b44c88d9392da808e30ca23c264b90ed284778648b92aa708a4a4a17a2b450a6228e898b1184236919374658d)
(k 8 28 0x202246c0868a5a2b4308c91492e432d2b1494dc978932ac42867a8e3ec619132560d13bd231b62368f8d71234dc26c778b91c428436cb94bc5b433ce132c5682fd230e12e48f1710ed384f30cf2863850108f8ef1121c4b88c3246688ca778c31265c44d8cb17e48c2886111a2f42c8779121729b95925e3cc648ad0cf284754e4284808d14c49286d95f15326e47c618ab15a5c4ac9174b42c29ca361e6928a113725a8092b0f35441e664a622be2e51d1011e6b68284b91864c43454112677879879a3e17a768799de1e6a092b0f347430c850f32720d66199213730c4aa0e1393445c99e35c344b091b32ce15a44e84c92526232c50870a5e23a809c626e5a519)))))
(br 150
(br 72
(k 9 29 0xf907712f15644c931063cc36ca720e6489bab62267785912a194478498648aa2323ccb11721b63886da8622c2389b9ae2664d83093335447d2713356c26cef2fc1626d8354db2e53d0bf0bf36c358470c62ac4f8991de4c49d04e9720d65f94d22e494838a734435c8e91220e52c54d1b28644c4989f0d536c3bc8f22e534345710d1164928f90994bc21cf327a4c44a8b13b40ed3cd1b2cc17e1d52714a50c7789b32a5c4508ed29a2cc8c9c60d11c4b089b16249c719432321443189f29a3b5010112768d146cc927a1944e8ad11e38c6a8db3841c4fb07c9aa0ce5c8b125e3244286b1f62cc6d8338d11621aa7c9561aea987c95a1a251c990b938c98871a021b64bc344d51162648b8ab38425e156358b12924c4568e3256939234941066a9e62722b479a32678919c24e92710e4f48b88f2723442e88088f3b4528b111214945d372622668c88c88b9552a24790f15a404f9043ac24647c94e2d249cc913756c43c5351751c3b51d12f0ca49c3e48f08e26c1952323224e3ece11921472c498a2e0d60d6769012ac51d3d06b14a35c5fab61474bc9a91924a4ea3614e56c28e55a6679864843c9d3848c99e162294474f912a2743889b13e2ac929130cf464e30559a227c568950592747c9351361d46486488d8ee58871354cb)
(br 54
(br 135
(k 7 16 0x979861f66884c99e324458a1a6e1a24bd2520e3cc41937384308712623248e8f927a6586889d132132769aa1c24dd010659c2718718fb1a223c3889908b3bc648bf2e429c9b06893a2245c8ad262284b89011924dc30d8b27a44d2b)
(br 189
(k 8 20 0x127274264b928e3bc3cc97a3e2ce20293a261e64d92b08c9232742fcb919423e7988ea7226651c8fa465b48c92b2ac9d36cd123227c448a11c21b63ccc90db2e47d88998635d8b1391da23e5f8f31ae2cc8f0f32323ec618cf0c92b5170ef22e4648f8d7494384449190ed2266888c9923e46b94732c3445c8a712a2845688093a1927988f0ab3e48b94741c4644bc9c8e128e3ec64a3e25e8b865a0e3bc6188ca4a9b86893a184264d108724c44c9f2a66783c9ae3bc4ccbf09319e6188f0d11c2558db13638a274779411862cced09d196214711412c220ca8856a66648778992e4d50b914e3542e4bf19615a8084f94223ce3)
(k 9 29 0xb589236c778918a48c27093d192132b08bc84ca92254a18ad2e238c8c89d27a808584d88b93845d4c1a4e5c44d8249de2c2c897912729ced0c91f2d089e8d51c427a249421011e61c477875124b0aaa27a5e48f9471c62245c9492a635438880a32c48658c928e58450ab21c230c64a6214921cc49251aa2b45c87099e36c8c89526e2328f8b89f215a718709421f25f88ca6244c1a24ca7a1c427a91a02c08978f317e50c839612324c4ac8c92e211b2e51d1aa1f49287130a3b4509132022545844a8891724941c9a2a8a0e9399e5e44f87512644cac8410ed26e1f4688c25b43851f14e4c433ca12a222421c324ed17e4c4509133bc21c678ab3025849892f1e627c619a13121d4568a12543853d0bf1f2224508e126c388e30e14643bc21c8d87113627cb58db474354e311d44c9e877ab22fcb91ad1a28092b4e447c54cf313741c928b30249926585593751c56879a02132099384c31122cc59c6d90e3bc6587c9a223e5f89aa268d8898bf282404988710f23444aac20c250c4c8e11a26784c8ca0e219e4c9aa28e45c51d1b4f4202568d51c27187c8991c28c833c991aa1c24f8ab13645c4186791223c838899de10a9e84f8f219229cbf0e224a3e4a12e5690c30ea232448a13421863545c8a099e29cf90769a219e7c9260e21cc464659562e45388ba6e648498558832744d8a11b6344e10ab23235c4d91f20e18c7788c97e2324047124a2844048f0ed4dc4a8659f22321c26a8a733c224b911d25651c6a9431de4dc3bd0714e494d126533)))
(br 135
(k 8 27 0x26419650c65274989390d122c5c8c91f21726651911909d49c4bce117210a71871a023e56d061a6e274a98831c62e445876a4a24c838c916218ca709d1167989788b20e3cc2c4cb17ec187c8499c29a82a84292f384658e33ec30c60c9d1ae38c5c8bf0f31947109f883a6a404989552921ac5693d274929431c644c9ba56116474478f326a7786485f9e63ec658e326c12a6589d1624043599623c5f87220238887018cc319e1c8711aa3986590619ea185fa321aa6b81c8b13cc498ef1661ae13e9b9361aa458659c61f65c8678a10cf3e4274b91922663ed1f0c941c3bcd1202b68eb870996344458589aa196344590993ec27cb90cf0b2ad9311e613240468a462024a8a493632832ce126a4647d89c92f4dc5c8e32b622c49d251de28e4d84d8b941c136a99e6538b38e11924dc5898b27a26c898fb1723bc6b8e324a50c385234ac79)
(k 9 25 0x384f90873249886aa920722a8ad1132865c8558f32827787697e254ac89b0b9464388568a1404354264d14f43448911f1f22e45f9c6c18731de1c4508b90c623e46cc328e23e3b8768fa0e63e45691e28e254e30752cc95865865a362cc5f943232584568b91c61c4778d60ea4d8478b112a8087994714a3543cd7920c384589120993845c8ad14a3e47184d1124744d9790e219280ab619226c4793518614946c80962264388d52c22e42c9311422024a85f8d51627984c8e11f268b921721f25888d9a23bd3d0ad147136808b11721644d4a11994c43e5490f9345511e4354b08e21948c8fb26250c798e1156498a10922c2808cb14e23e29d370f328e384a193723e41ced0bf1aa5c832ce12a66786a86aaa6132688cb0e133c2326aa261aa405071721a2a18a48d122626a809195843447c85592a1ac6d86da2615a2fcb911950c1a22e51712a2856105cb02918262a226ccaa4a184264232359c21c4598b91aa2fca18559361e62ac6a913132588921963e537274324509311ae2b49589f17251c8c91d1e64d4709de2fe18633c6daa640454cbf153344474a69ae51c26c56a6e15a3cc678c33e42756d1351de838508cb161196678592922c451c36d1d344344c91511f2768508d1254d51533ec3543451d23e41c9e9252264d47da5612626c838770ae27c599250e136cb903b5492c4a68799f22e420cd1202478f20cf3544bd4712f2fc26ca729a3bc9293738d33))))
(br 156
(br 72
(br 54
(k 9 36 0x404cb19e29c4d8fb106144aa8db126719352b49291f1a248c838384cb076a36da95617a6d53713e234778658af9b643c929072864149a88d1de47c9197e1a2428d70d119e2cc571e64c43bc658cf20e35c46d531654dc6898d2da43c98832d1b4743bcbf3241c6088d71373251905f92f19641ca39231ae0891f14e236598f323c4045e85d1263ec2cc5717e084b89530e34749293520a11e7988d91a1c64f83e8939a2558809ae196404cf26215644c978db0e2236498f317e35c9b90f3245c46485726a33c8c8e329d6108099610e4793308f3e42ad1d06320c4d85705d21e718c1aaa1568d8ad0d125e5e8679e63bc1e4d712f36c1d5250992028f867a0a1c649c9a8612fc3cc4d85f1de33c7687d0ae4986b8db20a1dc3a9926a8648b087d33ca10708659326a8ca1121e6192458358ab2641acdb11d2145699e26c324769de1231b62cd1d2826886788d12f3b45989b3ec20c779aa1e65f82644b13e2ac5f8db232214494ed38cb9)
(br 66
(k 7 25 0x32c57cf909b1061f4d502224a414c90315844741ace125450c6a90754c41c53a6e3e4cb143474b596d1f629c9290720a4f44991f1e68d86783d126324d111b1926b846cdb1c62b8769de19e38ca10e32cc196528510ba15cb09531563544a8ad1424148f23212711950501149324539052fc1664c8ca11d33c4995f28e4bc7993320a0c48f941232164b9)
(br 42
(k 9 33 0x26a3b49e8e10d61aa3390512a3e4354f325e2cc328fb1b61265f87690e23e6b876a6e1e6494a991d1c25387c9c61aa29c83a364c43848f0e14642f50110719e658b696923a688998cb55425622cd517e1aa7186b1f61aa658598cb32454cd70cf41c51d3743c33c7c88f236464929552b433c7088e9aa5048287c97a2825c9252621de59c7d8d726e6140e9531b62f4678a729215c51d611aa648649012fc47ca09a21da1aa51ccf16647c33ce314719e5e865a6e17a7783a9052e433d0709f08b33cd707ca6a1a2af9532864c48e8ef226494828e32fc354798b317e44c448db1f632c51ccf3259f19f112405191230d547c678711da2b444ccb1f641c33c6a91d20e55864aa60ab33d6114e1943548f9c614e3ec8987115a50caa8ef1c659c9b9491a26149e88f20e5c853a320bf2ac3453d11238d255ec1726a8bd0cf4048c8cb0cf19668853ae21da7c85ca0e19e6b8498f32fc4146a99215a4bd3743dd510112548c838b9045a3e494a89610724bc7c8954d42f50522624a8e8a8ae24c44151907c9192f4e108b2844047d1f614e0d67687d8f32ac449550e2544c90cf15638c4a99635a494709550ab4749e96914723c5e93714e194808b934429636d3527a1aa8e96d2aa196719371514144148f11d44c9885ca3217a8089291d34533079a0a3846b8bf17a23c2f4e30e1164658a1105254988709a22dab8879a322da7c832ce147432d3743da511d23e14c47cd116632c2f4cf08f1a24a87c95a0d133c3094223abc87ca4a1f427cfb11d29c448989252a2584a993326e32c0488919e4146a9924644bcb90cb0cb4bc4bd0724a1942b91f09525e678b311e17a718f311d3bc70864a0a2e4ed0d51f238c5f86a99e41c354ab0f90fa2c9491f629c328b924d8d)
(k 9 31 0x5f88322661cb595326e2b4558931421325c86a90122c6491a5e49281c9f63445388e8fa23a358e304c8e2528af8b92863bc8c829072384338cc9921f42c89a1724046502889a1941ca0a17a4f42087d2242e4724d11f2644828bd062294289da1da1f43546525417e29c449311367c8a103a33c4189e97a384a49191a2644718b911e17a268770d119444cad0fa23a3e48c8b911e0843e8d609a8288c8f9254610bd202474928718bf3e4529712621f4354d114e3ec3e4d71421a27085691d0d53e4388e132c1c2568659aa3442b8939561f43885c9e66785ca321aa1aa828cb3241968e8f915a405070b91aa4dc464e30d535c29c8f0cb1aa2b45392b1729785e84d9aa8e86792315a23c79871a32a385f8ed27a4051b1470979e68d9371f638c508ad19e1aa324e10ca2e51f0d70d5324478ad27a77822cd51492e42e4ed17a17a9287d1f6196648659ae0c69b85c8ca878478679aa1b69b9a21561532aca18e133c7785d0a64dc478ad23683b7a053354384bd0ea51c354cb142224354b91da0d48288e8e20a5354ad0a9b129889bae24942ac6588712633c4f87997a084448a48a217a268a10610b23846594a1aa568cc8d7196404108e27c83b4f9202385070b93bc8c88d8209aa41c678cb1491f4c96343d))))
(br 66
(k 9 34 0x30a3e4618a50611f27093d1123442fd0126217250870a321a26480c2498ab13e554d50f911d38c6188999e3449924a1ac2e44509a1aa2e9050a0972384688ea202415510f929c30cad0b92343885b4ab0e65443088f2364dc4a85d09938c539051e63bc618d728433c5c9122da2c22e51d32419268839262414306688c913ca194111d3bc5386511a494ed0d10cf3e4808e31de3cc6b8c320a9e8da15f47c47d470c91c2768892e24f4508e30b929c46cd10c91a27794314d40438c93870a36b687ca2628e60d3110546426eac9414ac309961da648d717e0726787cb5e1c22c84c8a25e4448710cf28430d3d1261f4718a70391964f4a6a024ac1b67c9a20ab33c4a8ef14e4dc478bf41c32450ada2e44148e863464345131531da23c8d9372624ac938a71ae4f4719f60cf3248c8d14958d01c9da4044493d24a3e4388769015043b5431a244c7792b08f23650d1f1015b440464a322322b4a70db14e404599421b622651ccf2e433cc196d14e71b3e1074746d95526e3bc4788e99644c1f47d9c64942e46a8f347c6b89897e1928c850a7a2261aa5f8e34043bc7c9862821de8f9a219e38d2b08f1724dca75ec344651fc30c719471de35c839130f932c12748ccb12f51c6b8a725641c8f895142809530a11968e865a6e226344539072a638c778711863cc8297e1969883e4d14946143551d1c28c8a988d0921f2528990c25842ace10f9284494d10d54ac2ea92a6e23ab699223e1c66794312618424c891073248c88f2022fcad05699e23c7993720e3bc5f90523220aa48d12e5330a112b14d414249c13164f4a992a1c4449370992cc528bf11d3242c8648cf614928918e15c430d310bf23c38cb692b2e423c67a921864046512f0cf1da809a2065475191611c235c544cf0a532c4bd530f349c8e9af1367c8384c320a3e449ccf2024dc958fb1c64645f89b1ae19e658f329d0f)
(br 186
(k 8 23 0x17929e3b55f2da4648291d14f3e412a659c21da5e8c90e1192988649f6192928289720b250883893106404d108ca021c67c8e127a5444045692a26e648a10cf2026186a9061aa23cb90d126c3247691a2561c635a3e17a2689b901142448808d117a51c6491d0d147c930769aa4dc959511422e4659251a2474898958db38c32d070931c61ad1f1fd7b06484c8725645384d3223693111f2a630c498e12622e4269a20da5088911323234450a021847ca362fcac8d513e33c2b5072261949592520a1c68e91914a1a2988769921a2508509052e47f26eb483e92507f1844c8a10b93844147c8a12247688ca6e11e8f93108f26e68823cf941c1da9b9961c28083b450a4633c688f90cf46433d131de4dc30d1f0ca23e5e92b1470ef48caf8bf23e4ac9335424e678659c2464808bf38d33)
(k 9 28 0x12a688cf342604929912625b447d2b2c21a2538709c62b48c87116d4042f4651121a25c84c94220e1c2648cb26e1f44a8ad1f22c23885c942224284a70f91472646493119e6888c8393544f49588da3e80870a0ab49510cf1c61ac2693d1da53c7d8a724a1c4569311922243b4b91a71de32c618cf17a2245c9a224e13224c9589519e80893a264745c8808e20fa71880a321869288e94e20238d3104b0d11ad1f01c3548f93711933c569010b94ac53856a621b6718fe08f2e47187194e1f461879a4a3b447d011a1465510cf18650af617a2fc618e1192464468651a20c66a86a9662843b8b90c32324148f0c341c1b6319e61c627c479062022e4478e326c25447cd124d3306a93e2545083293229c2846b0f93ec38845a0e11615c3591e23e29cf30459aa4986893612f3549192527a464d784aada1944048f1e62246493732c404718e12461aa5c93d19649c6b90720a4dd2b43c15a30c5e8c924a7c8a1a6212a708a72f21f4234890c93ec8c89297219e508438508ea688769510d511e414769724c48c87d0c33842b4950f322423ca10709b633cd108311e838569961e61a26a992bd9bd0611612f4808649aa494385310e21f48c8b097222410e249421722541d4a10e2224808da1b668ad224a24a5c91f1233549b856a6241444ccb0491aa2fc7696d474328569c617a2b4448650532e4385070e24dc829311961c232ce36f41446191e2a28c8a6a0256428427c4788d544524509724c438d011261964a8bd23211a324659c2d28718d515a1aa649191c24044a8931b430c5c8bd34533284438ad2a61242b87324a29c9b9071c21ac354c308b3247d89b0ad1c42845c91e1aa1aa7090138c6b822cad2fc22c4d9e61926585087195a4a8498ca1c22a27c8ed1a24c4bd43c55))))
(br 78
(k 8 30 0x7c8cf0fb634634d11da236598a393520e414cb0ad44c2fd2724a28e8c86a8d10924943c9622325c80c2a09191da7c87c9622cc6889aa4a26a50879912282184689c21a2a487c9192e57b11b2321e6958ed27e41c4f52f2824d41fd2530cad23229c7d89b1c63b43593d2aa51c7796116223c1ac7d8e31de415131b650c33cf310732c2941f267a6a938798891422c88f92b35c50cb91192fc19e7c96123e50d3112f52447c899a21a292a661c22964acf912b4c4ad833c618b11aabc99620e186709f61aa508839011c228432d3129e1f47694328e415591351f2798768f314233c590c319e3b4d10ed0b15252502992f20e35c3e8f34d49291216141c928b30d623c429472e41e67ca3226d0f)
(br 66
(k 6 23 0x1921928d85ca4a29436cd10cf1a2658648f941c3448f12a1962e4ad0ca0b933ce30db2840fb2b51d1924dc768d1236708d54649e90732a4c42b9491125046b8931e61da5687c99e2fc4f8510ca5849b8ab12a28501)
(br 54
(k 7 27 0x3ccbf11615c3a88d13e2acc485ea3a23e798d720e1b6658d50c27c84591f19e708538cf2543e87c9da58433c29c898b90ea22467a6a3848c8449963b42e89aa0a64847a7a1925081063bcd517a2cc2c88917e8e849d6132c8d8a726e4f44788d9f2688414c923e19471a620872b4148b30bd46c3e8cf14e41c35c950d5344478388ca32c2827c8592321a88eac23b450a0228246525)
(br 42
(k 9 24 0x1e6384588d719234421d1f4d43251d20a26c93943292292929aa0d1324354f92922b4448a72624645d0d111f32499871172224a98ae1942fc6d91e24a464438c932c4045c919192b084c51d2323bc47879a3e3ec4595637a4d4998b91a5494479412aa838558db24a465371190573247c8ad0c0a3a6a897972c688387697a4bc56a9a1e62269290523a43c568e329222441c6a972172a1892a321923e4838ad1e63446a88f32c5f49b8508d1354a48890ca38c3b4b90f92b438d310ad464344978f330a525257541da7c8979aa23a92892a0a1b66888f26e1729e9310f9465a511d2321f24793d292224384570ca12f474d5172c688e93129238c809195842f45086511e2e43e8d124a2c8ce312464928e32863b4658ab133196464b4a2626632c928b11a2674648654745046888f9926a81e4649aa82889877a3ab088e89a9aa23c89858a4a4dc689552828394d0f92023848f8ed1a2494a99432c24145843525e23a838ad0ca12f474d512f2e58d64c4d453c929771a2988828f92ac5ad490b21b65c87c90e23e708a4a7a1624d54711f2247d8568f329c2fce30cb2fa8c86d9474043547d86a9da978588bd192354838fb24d1b)
(k 9 32 0x29a156798a99050f9635192c23b4708329a2232a481c4e30e3534558d12a65851d11b27a838558528e29a84d4710ca5c83c8f917a44c828a11e65845c90729a4dc32d1b0cf464ad035db114226a808999a2635a527a1168791b04d8ea5c864a0a184d516b055971694c9342144588f31721563547998527a5948d88f1c623a8ca9219e4f8188fa1645e8ad2621aa2e535494a08809052325345f93124a4d4558389a21c24653717e6d88d9262c41083531220c3b84d0ea25e388d70d7534a385e85fa367989f0ad33c838d10a20679a2389567c8a681124a2b87c91d26215c4790129a344928a11642b468a920e132c224d119423a709050b119e798c4a5e6842ad3526eda83e4f30f317a8e9720ad2e5611351da2f44f54129a634828292924749286251d292294d12362c43e9aa01c4ab3445d0d55240fd3509a1494d4b10f329a134f90d529419612a6e0ea32d8d0f341446cbd0f3236988c6a320e2354b93243d))))))))))))))))),
(br 144
(br 84
(br 121
(k 9 32 0x11a12754c60844a6e46cc48810ee08729c9d0812b4bb89795ea38a53845e44089d3e43ed1d03991b2ec50cb091e14e32e8e8f94dc5c8194f9204112539074d415a348ad9f228e608710e6204579251f64e84594a5b8514448b92ec4e92531654d050731251f63444693a4f82fa6545548d13a2b416a8e294579c214a9a91d13e26846a624fca993b2365742d869172164239430ca3bc568951062464788b0e2172408a151c608a313e294d509f1162bc4797a1121352dce10bb2fc6089a88a182828af01c96e684518bb9f629d1b0b726a204b914726a268b513b20a1c29a87118424aa98bb26e2e4a505194e14e5d9aa0a52ec7d97a8f853811a8f92f24641c4d8b70f2538cb0392ec5785b08711e7d8c15e44746d1072862b44d8fb1472ec6585c9aa3bc388c210729cb58fb13e1aa5d91611e47c47cfb16a4482351f2749312514e24c47ca28a31965b8a98b61c23082d4bb16e24cbe9492325c8a29025847d85b8a727c51d5d08f126304568831361245188117e2e43097a0c2554234a489b0665a4aa9711025e8ad2723ec891532751505391a2947d99b12607354c538cfa3e5145796e15e4f923161276438a38c120426d2f05faa630e9d92325e13640ab616e51c50c4f8da2bcbe98b33624c97887464286a3b2e1028e82f68f91ebb88c85a54723d2703496e24a46860a8e26c4089318921c2b52711f5dc11ea991248c2bca28a2b664f8234bf14a9793a16e21c538a99f628e9f8ef23a8d821c4b11e10e4f9790bb0e6468930a9a8eb4849a8aa484f8aca4a0e65b88d28a0a6b491d36220418c5e9822b21cc4689227e58cae88f2d2708564b7102514b502b97751c8ea720525685288d96e27d6106b11e6c47d84fac24e5494dc11e438932b646c408a50e62847791f354ed)
(br 91
(br 118
(k 9 30 0xae91e4bc7d95b0ae47c6552b2264f44988f14aa98e113e21c9781cc7157c468950fa2a63581ac1ad6154ca29c51b43023983f62457a8611a14846847c2bb422ec712c225e57a6e03527239a6a13554c9d8a991e4dc5795a26a11eb088317622d25053cb1aa621cd18a9aee5ec8f27e4bcada8e0bb0bb4ec8f3046dc8a92f06d2be25a4789aae645453d4713e2556117f5142e292b9a0ae1cd7d12f4dc312a1b4210e2243e8928da578498a513e6244a8872be2255d1433842ec4795a11a4593a2a658428e9da5a4f44b4f915a18250d351534e46144184739a2a69c86b366a289c92f4dc491434144ec20c20d3b1661ac7093d1cc439131f68e83843488750c928af15a14c2348f88f3362b4a293d1ac47c2b18227454c8906b4bc4ec8e92f0ec259371374ac4ec8e8438d65982755b23e5dc4f9f66380ae294b1a860ae398a18da4194f0e213c51818ea1a760e62783323c4f8a18962864586305390621cb313b4dc28c9ca3e08b09e9d8a323e21c22d4713e8989b94327a47c4f4f94ac25450d1323e579aa10e0d20a24393d0823688912d12a4143897d15b5145156127a2484391a0da1ac9306d1aa2cdb304712c09e3188d28c294358a71123984380f85d8c60fc529060da498478e647c3ec41896112518b30b40da478890fb2d23544a90e2340fc4b27451c8e84786d32a5f495aa64fc1c4a3a5a27697896b8a414585353622ba20cad13947c4753d24a2c246820c9509e28c3893d0962944691f35424c4948f20a11e238e1274610ad2c23549e88d04ea7e3990525e4e4af0af22635c3090511a4ac5183988d19f2d42486b20c1cca715d1b)
(k 9 28 0xa723c5698919641c82830a3a28c4a84193e2f28d9c21c42748e9164a8a316628420c8f0b21c43283913e28e2b9aa20a20a20d4715a3447d91a28e414890a185da6aa3a4a2a646c8110515351c6a94a1c229c478810ae2942ec8d112358a195326e20a2345686946c46cd51f62a69289aa722d51f0a188ea7248c408c7172308d524a1128297a17641423e9c90728631c3551b0d52ec388c207094e16c4386b11aa38a3a0a50c5d8720e247c9d0d51c25e8439f64984744987d13a5744e4cb1a27085da0e1b44488111a1c4569254541162943888d11e514ae9764d421c9d24a18d6104693a2044a8710bd48c5291f0da1ac448d11f62d48aa7a23634453a022b628e176479311422cc9e9aa12c358539962c2898b5a561aaa184e93d1c4448274712a68089e8b096b12351ca71662a63589eafe1c4899430aa94e2f4a1a021764049e9552f22348912414ec690526a19454c9ea8a2d6ae8a997a29463a720b0aa69e9371961768e9593ec21c809611024d48e89c8cb11241547246202398af2265dcb587146c1848089532a4b4be95923a144bc8810816243696a7c89b88e8d65745c8c728a584be92526a2944988d1aa654c195f27650c958bd147224689052363ed2f))
(br 79
(k 8 31 0x355471c618e8a8224ad1824749d8608bb15a1954bce30c74ed470368f21cc7188123a8a8639462f26a9c20bb49453a0a27623c408791f628682871a5e454498710fa22c688bf2740b6a393926e24c478829164ecae8d11f62d51f0539aa9188e8d52943543549c88f1420e223a8e2bc7d8a325e7c8368539f28084fd25116a388d11217c318a71f63e44195f22648c5a82395a4784792f2b62d47112625e17c9395d2722d44694523e4047c95f24644c5736615a4085698e04e8ae24cd992f28e47c2d02d91e0bd54c9b93614c4988b10625e2f8a28e211e9c8c711c4e4958c625e7d81a450c8710631c1f8631054bc470692b42755f494c104389d304b89530fa24c9c8a516a31c9795b1f62b5610a9ab63ec9189325e1f6b094615a3981f84e8a730456cc73542ec4d913246234bb8ad14e4dc6384b2563ec518d538c2ec368892bced)
(k 9 29 0x538bf19651c1da5391a17e4e8890732bc2c8708ae2d43b51520e196529010af0e129cbb08122a6b86586591628cbd01aa71aa632c28857a4657c9d831a7a4744494e454474b51f222a5d85a97a23e23cfb20207313a6a8c109d4bc2684d8da1825e8a316a1822f8ad0c148c31c8d95e18e6b8bb3b42725845a9da1cc6a85f15e3ec8f8832462e45d88b19652847d532d63ec8a92f2028383843c86d24641ca989c9820d6194b915e2aa8d96129ca18bb16a4bc5e8a50e2a39260e317a2d44e8bb08aa5e2fa9188b3044e57705ad4723c4591a24624a3ec259768d829cc125e9a80f4a711a46c91a0e474499c24f454c7127617a7c9610bd2944e43494304d9375ac1ad5b2563eca2831cc112c578b34bc4bca189789323cb48fb226415591774d430431ca328e2553b0931467c85852f0ae4e4ad94a0bd1592f270a5e28cb091349451c4bcc71162bc5d93b23458460a3a28e6042c97115e6849c93b2f214f4ecbb92b24c2b87cb1256c9e85a94715e2ec53935182514978b327a9185a9814745148d24a8d9da2365393d13a44c7192f0f20cc4084b51c5993b07e166298769461c415d4ecbb16628c709051c654c9782723c14e9d9de0479763693927a1da3c8630e61c49595e11e1da4e98e0ed2eca50e3053a8e309722f429c839161da23c718af1722f45d8a724cd51050f911a4ec304b395f1ae514a486b2b658438c931664ad773b448ca30c154c23d0740487))))
(br 138
(br 128
(k 1 0 0xc3)
(br 112
(k 8 22 0x176478cf13b27c29c2e9e613ea28978f32246745e96e0b53cc5b8d227616a8e8f31dc2d5070518f21a8a393b1464bc8395914e26c2d88f31c2ba448ea10e2f41c8b70a3224d104997a5c82f48f2342ec5c85e88f1e4490e3112184918b715e29c7999618e4e800a4e9122fc4f95d0d20d45a8592f20ba2d5192042aa3c95d0791465c88d07d2f42746924a16a5b97107916aac83c9e628e4fc9b89f3321464e90208f2e4cd8f30c61f44f947092144308b73520f24eaa20af23c498a72b22dc50ca35a418ebc8ba13ac88c897932c24c594440d6519024ec319312721023c94e164164838632d430c930a720c29c5707991129c9893932a3b84a89d17e1dc3e8bb1462d4479360e32d45b8892f451d4f0a3494146409da14e2e46904493a51c8c8cb29e2549d93124a0eea29391466389c8954745f42d43f9061e4af95526231c9c8d0a6e494a291d27cc1)
(br 140
(k 1 0 0xb9)
(br 118
(k 8 25 0x525890ba5b4a8961049a7e17aa991316a31d471e6ac8acb565fc2cea4a4e3ec9588ea6e2b29d8ac8a290e4ad2f30448cc59712fa31cc095d2c2518a38c325e48c569531494ecc18f319e2dc389712ba5840f2a497a8882fc9f1e62b45a92f11224cae8b319e2bc5913f060a464454322653c524d9a765c44ed590e3494ae91d2c209b15a24d434bc67af22344a8539452c22b2d899d159494568a28b22b2a89c50692c2ca91d060ab271851d115741e481145112b89372841e46b4a123a2dc4696104788750cc29ad23a33c468b72ba49477a6e24c4a9a12e2564638895a40a7194478bf304778b31e62bcb48cf12628c638610d14442487315a17a7196111a25539)
(k 9 35 0x26e508cf4e45b95d2d241ca78fb3426541c6acb62204a48ad13630c811762f67d93b27e10246840b4218c9c85a98e2c2b88510811a43b8b30f327c4e49509f0b930d9d26e38c2e45989b13e4ec284ad1461e4284c333c4e47d0fb2f45654f0b507f3cc204550fa11a3c8611c51d0fb186be8798ad2e2448cb0bf13e28c638bb29e4e4205370ca23c2f5231c60fe3cca78b318e5389191217a5b8b913a5e4c105cab25f46087949426230c638b34747188f13a2245bb1223a688146c69370ea494ce9a1302a993d31232cae8508b89372f4bc96d1961c5390ca0c12ecad85a9021843593b1261d4328cb14ea486191a11a2f4b7075092638554c10c71025b8cb0e21429b9491a41863c95a2b20fea49532744e44f9592924eca38610b75fc578bf3cc2729b89332a1d44695d1534943b87d0c2126638cb17e344598b215930cd48712ba4dc348b75f413a6399e0a192524e714518af2a24f43fb325097f0ea2345b8b318e1841d44f93a0f2678cb15a4dd610c119e718798cf0e21024986196e59c3b8490fb30419e408ea19b204690c33bc9c8574b72cc23c7d8ae8e65e8398bd97a3cc678c349430c4387336a2dc9296718e4e8204c30ee2cc3284099e1c4b51a25c84e4bd05b84f986348a308d1869c8478f22725e94217a7189393b126799495a511)))))
(br 93
(br 96
(k 8 29 0x5148f2a6a3847a6e4f82b94e11e3a8479ae1c25b8bf0a11ac2847710613e414708c314e3f823ca721c23c23cbd16e5f4289050ea384438920ed284930e11f421c27c4388926e3cc8c97a1124987908f4149b0ed11eb084149f14224c3e85f13630c950a147408f1ae618fb1a24d84794e23a5b81e4bd24c545110a73b456ce11de8d821ce111e48c8d8950574752d08f2cc0d26188b0a391e5e95a16b27c0da8c94e6a8a48f30c308707517c418a10e217e3e8b31352549886b08718682ab2186779271251dc6b86aa322c80d6aca6a444828ed1f635cb70d50b435c8c91f384354290f322423c27c8b22641c7d8cb15a2843e89b09f30c6a8710530cc30c6b0ed1165f8d70d51dc1863b5693bc1c2a390122449835c8b3125e49693503f1ac4395f1125b8b31a49d07690e29ce30e120a3cc22c751263ec1d4d1166354b9)
(br 90
(k 8 31 0x12a444f323a1f48f8ed0f92f49e8cf16e29448c938ef0ee29c3cc9f23a1cc6b849a0e294678c320c4784f13e514258770fe51c4a8d727a2943e96e50814c769f24743687d16e1449e8a519423a4e4a14dc1a227d390f917a2e8b70b2294e10b72e2624ac87d1a241d010f92224e82f2888bd2ce33c3e91f2844e82120e684174791a412a9ca920f91e51905296e6b4890d117a2849c89c94a1644489d23646483a4a08f3ccbe86528a46c9e87913a48c6792520e6842890104e942888871512f48c880912388e30710f923cb90b9112384ad0a517a404cb)
(br 54
(k 9 37 0x4441aa35cbc9712222dcc30d256ca786a9c27c8708c25242287d24a2a635c4193510e48c8e95b23e1124988d13e09356ca39f238c4d47d1aa4f48897a1aa8c826a6a9452748d8f30fe24c5b8d71364dc928af0ba584309da06a91e11e569671ae0fe498ed10e1aa3e8bf19e38c4f8478f27087091a1123896126e458a291b3bc1d4458bf0fe1dc828cb1e61f43cc889070fe56c8290e17417a799370ee12c838cb0c64ec829124745b9a20d130c4f8d51125383e5610e233c4f8871266842c876a6a32cbc9492322dc2e8892e22b48e92a0e21f211a6a89326a464a48692e24e9890ba2f41f26191217a658ad4045984d87109b9e626e799da35c469865b4aa92d26253c8f9130492f48f04f9e69d8538c24049e846a6a18c11e348e60d28e84786189f444f908f48cbc81dab091e4987c89317a83830d0751426e799120a71ae59c958af12a4dc1f98612c3b90711a0ee4986346c3b46249e99f12a234b0831b36286798933e418d592760d25e91f11d4dc1a4752a21f24483b51d1122496e186678888750a633c4686b08211a5b93a0c34448e95a38ca10af15a2223843a8ad28a4f48c91e1c4234cf1aa2ccb9)
(br 48
(k 8 29 0x8d94a2dc1da9c97a5f42856114f32c2f4490a722c225370ca38c478709aa0fabc82c8a12b44ec989272864f49b8e311e1943e8590ee6a450aa21121e85ea924643e424cad0b20841c8478d25c8284c329e2343b4ad3bc28423cb94942f4618389f22dc35c931961266a83e44d9428d8568c33bc2e4871c60e12b43e449942478838929c232c9b8a11c623c890bd1aa0a2448ca0894e48c8ef1f55d057ada41c5391d136684be90519620e5285d1aa38ca48ad2324d49508908e8f36749e9f22949b86520e32c439191c22e46783b4a1584928e30b9354a4a5a14233cb30a10ed0b73e5531c65f42887c97a21c67907196112829372c23550104694212a289a203c9422fcf914e124828b90ee11ca78349c21865685f4828a72021f4bc8f25c4249492323b495014c388f2469a20f2528870a12dc384890d1494658458ae8bf1e4d50d52cc9d)
(k 9 32 0x479424f46888d9da5f430d350a14741f48920a21c6783b4951425788d1362cc3445eced27c574a2a4a11e8c88d8508732f48393710e13e6897d2c233d1104f97a4448d93d32c4dc4f51b0ea2248c86511629ca508f28a3b48d8490a6294e10a138c20e4aa021de1c48c8830fe1dc4993524621c59945093186478a52e41425e48091e2e84192719e26c4591d1ae2cc3b8a712a2fc474a511a2248c8510c65148095a1122e4418a11360be458b30931dc285252021da68861a6a0ee53811a3ca224f84f9c2112828d710e1a204907a689862548c8768931f621c888a72c27c8889164143b8b30239770a21a4a7913262254b391f1c6cd91920a4049f1121431244f9c2478348931c256813ebe91b11224c719c24d4918592324945687132c20e3889b10e29c3e92516622c708892949d02cb1230c499051da1d43e8730e24445689f24a0f941c8c9372c24947687511a4596e30c4f87692a17e148e319641c274530ed44424d4f08a13c27c4a8cb20e529552f247c7909d1a43193707922c3b8b316e1862e4e109d1f43e4bd0794945692d07a29cd5)))))
(br 147
(k 9 32 0xe114f38c4f4a51aa5ac4e49e95b3b414e56caa9132a650cd51462fc29c5a883112708b30bf2f429caf2be11a918768bf1c42bc928890ba3445a8711822cc63a5e17a3049b09b1da478538b94ac2cc2f53b3ec11e284ed1ac2d46a93d1422f4598b90f922238444aa227a5394a41c8723e1164ec808d11f64e45a9492d648c8e8ad88f15a26c8b292254c98ef29e286ad87d2222bd4726a28c15d2314344c56d2b11f57c4e4fb3b4b08809aa24a8c87686aa8e224f90650ae2724788123a2845ad112c2354354f91f65383b4608a11124d85b1f63552f0e132c9f0a70a713a5853b25e4148e92333644c3552b0ada8ea789a90540447d2511d4f43848e96a2768c88085294e23ccd9f20891aa1f250a02344418bd15e494978b51533845551d0dab58449f631218e54d392f24d48993d13928a92835a5e2ba958225431f21f57d139444a88aea32354ed2dc28a54cb69192fa584a48ef2ba2f53b1aa23e3eca192314a21c4786b62c384b50b708d17423c9f05220c2d95f28a1ac27c539f61827785b93a28c6a9da3e429c8f8771de5c8af06b26c4ec529230d62b49795311a2dca18af136a383548c86b3b49890726eb585b8979c2659e60612e431c598b91e45689d0ed2225f45296b2ba4c4a28bd3524e4b513513622c890b9354288bf10725e1444f89c9aa53856a9220a2726a8ed17a27c369494944ec82a5615a16a4f88914a2bc638d51721da47c568a193a4c45a96e70851c8f9312ce7092546407a4e8690c22c223a2e96a286a384927a222768e11124e428cc70b71c42845b850a0e2cc5f97a27a1c4b91430f24ac50845a0e2ccd514744cf907c8f24e41c4769121dac492320a1b4b08ad404cf)
(br 156
(br 90
(k 8 27 0x508aa8ba88888a7628a918a70cf54c168678d12941846893b2465547097a2242f55915d0a751cf913b0c74449f021c21c7923caf8cf1961125b8953e45687d0e23449ea020b927667a5e17218e6789f17a3843859d1f25651d13711e17a448b715e25427a608ba202ce83e4891cc23cad0ad1c430869123276b68a306317a254778b346c224568a713e3ec6793d12a6384993712a8e8aea320f288aba5fc889b133228ac49713025642e891ada33c22c9315e28c5b8611534741a4ad17a1045751929270823cf930247c3491d27a2dca52c2768518cf0c12f4568890bd4048c8a112f23a4f87117232ce3)
(br 96
(k 7 18 0x444b71861f44f93b03ab0a8f83551d26a4a81aa9e8e329d2320a11d0b2414aa9251d4e109e8e10e45e90551430c564a10e21944d9452e42682544f9c22f4a292520a0f48e95a12a18614e57c5e87f4d4d51a228a56a021014148911f09546c9e8539aa2f429cb93cc3e9461fc9b84496e24c778bf1451455644994e2cc1c4ad1892e25a4c68631662f477a3618e2f4e30a7aa64f45b96923cbd91d2c2354ed)
(k 9 26 0x7091157429ca111a0d1222538474d11aa5c4ed24a2c2b695520ac687087f1642f453b42142349190950c34642489a8b21c28890523a5688e8e22ba448474828871464bc59b1a2845e86aa6a754b91310ad3b43851f1422f43888924c12a5f84397a1c2414b90e2224e30d515a16e5092f23a4142848c86938c28e3a91f2e447c5c9e623e618895e40e4284e30a73444484a9da6853d0ed16e4f42e89511a0ec289611aa1d451ca10aa32c5f8b33e41aa4a8b314a0c75c4a10a12f46185ea4a47cb68c29a14d4255191350d518647c799191722b55d30a31a8e8c68a249422d056d45c4710a117a1423a8ad4441a4890a10d514eae9f21c27699e2da08b575351353b4689050e28082cc574d5172508e11a23cd111aa14447d590cf4148e8798d53841aa5c9c63a83a8ca1aa3e8385792542e423c798499aa3a8ae98626a8c8392224742e89f6842e45997a17a2cc518951a227c2e8cb0724686785197a29c468d524a4746889f1340c333c8f8fb2be29c68a221ae8e85c91a1444aa7a1c23544f89514214e1ca8a1a21a2ae9bd0ba444a29193b433c5746a8bf16648d3d34268cb594f09a3b4564953e43b44d8cf1423845394a0e62f49a9a10a21c48c88d20a17a5c89514a3448f8579da32c890a30e219e6a89b1ae1f42245c9c61865794f24a2cc1d42ccb929c51ca50d53b447c769a211633c33cbd1862aa8f88f8e21429e8b311228e7c86a9da1da688c20c213e7191f2b21da7c8a70bd0c2624d12fc24c33cc31da3ec27cd108f2469e85f9c614c21c2e44691e538508529724d871966278528f90533b48f8d708f29c38ca10d52cc730a71a265b1a11d33c284c313e5680b49a9862bc6a8251da1aa2a89a95a514469051662fc688cb40479)))
(br 96
(k 0 0 0x0)
(br 174
(br 48
(k 9 27 0x27622228622250ad23cccf1795dc5e4e3063a229785a8e32044d45b8450ea2fc5996116a355510a116a1a86abb211e46c7195b0ae4bc658bd1e6a4833c2c8792b497b522229e92501b1c4222709a21110f35a42d4cf284289a120a6a440a3e38c67b025f4349672ee57c4bcc30e12944bd2527611b2c2495355a438433c813cc59c56aa213b3553d0e32f42f4b3a9247cca8478b72d2828678bd1aa284828a332a674b088f66c5f4712e44443bc598b726e4b4a79421642848927a3442245f8b51e66c43c8b3524389da1470ed4d4979c28c81a56917a5f482949232345010499da29cbc98d27a1e63a8126918cf34e5183ccbf1ae3b4b707923c5993a1420680eaa189d27624c3504a614a509d16624c1cccf0cf2d42dced03f91e4d43c8f3126274a504eab64f4409468884d85b9da2c2538d21422221643a8bf18e084ed166ce8114b730a684a89470fe414be8931361d4528c70a52fc7103a9468082d42dc7310131ca12f426a7985ba8e294a791b11e48c518b0a7a6745e97214631c1dc5396e10623c4596626a2365394a24653c790419da24c3f8a7236404bf0a11c453c22d472e416e33ca12f4d505290265829c9d3842742f4a5224f9)
(br 21
(k 8 27 0x2cc3ca224b46394e0da1e42043ca225a87d23e1f2ac87681a146072b08424145845094a32c0e6509aad991f09a11c1086507a2042887d0d22d4d49312f43b4e111138c1aa528b20f21665092a5242d5190e323e33c1e93d2921a52503c94e33c978679e60b45183d0da2dc719721422d4328b70a21643e89514a6885c9052241e4284d54043843c8b911222c9183c94e08e1e4e32fa4045a8918a12027695a14a0da1f48c8812f45f8cb18e2d4348ad0f92e4b485c8a51343e4891c61052f42f4f94043b48f9a21d471)
(br 57
(k 8 23 0x1f229c388a52921da349190932e42dc389020b91e4d509f344448cb0769425688fa620f2354539193124449282395a2dc4f93133c2946a92a04d8da6787d1a2294659313842e45386a942718b084495a808bf8e11493b45285c8e22dc3851917a224224d119617a808408f31967c96a11c299050d2444a714a1425a87c91e1aa59810e769425b81e4d54044046b88f2241f238a320f259d1f2920c31e4d10d14945a46a8892b4538d235c8388f2362dc3b88b362674ac95107744423c8906a1e4688f9384384e30f919e38cb912f32c9d)
(k 9 37 0xb714e2f48c8e10d2224798bf0892b426c5397217a8f8449a232c3447d0a12542e4d502d91e11e6a8e31c25842f4f306a2765c85308b29c4f429db12542e46b0a512a29cbf0a531c1e64f8a118ead8354b914e31d2b06797229c9b08b11e5986189f2761448c8f30c65687988f2c24447183e9aa2cc284448ed2b59307698611123ca7071344718e146c658f21511113b5611192b43ccb90ed51c3b4e324a2242e4711714f42b25ca3e17a688cb2d42fc9d22cd516e1ac8d80d09a0847d86905099e3886513d294599f20e233c6a97213a928274a74140f93664ac8d8fb2753d2a227d1119613a708bd15a2541f61aa1a4a709d284598e11962f4f924aad87d0814642948289515a4646a89f17a4d4a7a3e13a4643e89514271833cb0972a48678f90e314a70905224142444f919e3cc1a8a71aa13a2c8b317e31c2745f8b30d24447988f0e22f48114a2b48c84649d384a48e33b44445b8951c229c828bd2921d41b4b9344041902769113e45c91f1c62543e85917a17238925292224708cb1492b4688bca7a5a822c5a89e9f61ac6588f0ca27a3883a9727c9a909b5642285ca0a1722d482a3e2b2538e309d3843e89515a5248c8464af88f204569da1f24f48f8e313629cce91910e4d4708a10e12b44a8930ea4484e9a22f4550f42dc5e8ad0bd2d41a8768f21129a8cb0710f2164d51a21aa828144f958501))))
(br 57
(k 9 27 0xbd33c288892b2624b893516e27ca491d20a1648c8d10889722d48c9351aa27cc483c9425c51f0b53e42d4c68710bd344ed07996a44c3a9071a246c9596926e4d4a489515a2e45b8d52aa00e2d4958b72e28f92d3842846a9251967182d4f90a13548297126a32c38a0213e47c3e8b313527a5388d20a4744a8449a22f47687694218d3b4449f2142718568ed20a5846a89f4046d0969da08947ce11191f27984499e3443c850ac26345a9310812e24d4528490b2344448ad1c23b5230f94144b44d4968a10ae6551f2e4385490f94742f25a4d54f4354e31a11c4235250e1444610f306a94e1724e8619873e4ad94923a9e89e9122f44d83888f3ec7085c8b72b43cd6b0ef17a9287ca9e1f424a4745285d17a59c888b30966788f0e2284b508f344b72be58cb38a99675144d55513b4142e4799aa16e838618b62be3598b2f6276ad882a9e1e69292b13b1867d8798b7344284888c58835e49f16912d3848890533c22454d190e2b8a3e1a22d42d4409f218c8f8d11e61d45e8da17a348348922242d47906d2cca10a538427c9b1370f92dc5993a11230c674b513a4444094e1e61425a8bf1664a8509491494dc8e8b52b44742dcf9136093524ad0a11c4d70f90f92dc5f8ad3544bc5b8d50c2384c73b46589b8569371aa5c86391e18e508771967186a83e4b526e35c4489b11a564638b32844f88d8d541c678d11231da4144e8892dc414ad13b15a9a8688d55842dccb40593)
(k 8 32 0x58456a3e2bca38a34d4ad97d14a0845a87124a5c8951552f425a5cad216a584528d51e45858d1353b40ed2b44a8e30ae70a921c2664bca0a25a5245108111b1022a645856b3a31c554bd3845a8712243845e9a21c22b48d0e1474295112e210223a5a9a131a674b896911a554554790a19da5292d0953845e8893e429c9a9111da38d3d07c96a16a2b5d140448c9593711e06a5c87685d14a5b52d2626345e55523e38c1b49695f19e0250108b1645b4b89124f42487115a494a1)))))))))
(br 156
(br 96
(br 121
(k 7 23 0xd154d1b10523647d352f61da30cef13556429c29d1f1da65cad8999473bcbb93120a20a938fb3543544b4bf4fc1da2fc2f94f13630c5bab228c3b43b51d21c53898a8e2624a88e9aa2a69991b4dc515491531375249a93f17a9785489f1362f4931352b217e688a325e5c8384b94546898626caf92328e564a696525e1dc3a88b0ef16e5eca989b0ca49c988ae4144a8bd0ef3544394511d16e47cb922a24d3d)
(br 97
(k 9 25 0x28c2eca70fe51c5689b11e2d4338ed2224742b820c8ead247c50d5327e23c3551112b26c5186a93f3ec9f08f524414b8a3625646cd710509526c338572224750714903fa568896122660c8e9474dd371322d45689f1c24ecac8a325e41454ced06b8ae2e85aa7e2a625e9ba2a0baa288da3e44c28d350329ae27d2b13f10e6a97a0f222c3e87f07923c4389525a44c46d2f1114ecb089b89b94e8e86b1124d454d4511d1d429c4f9710524b49786b09b21c8d84496e112519613b4d10889a21328e8e129a1a46a90512623cb91672d611eac8bd0b9262889610ba0595145ca0a28e9d8448b94d44f51f12325423c5394610e8988f9051da6a89e8871329b9de33a554b286917212a2143494223a568348fa23a3c88ea5a53426cbd28a0a329cd509523e51d35079404254498bd0a72150511130646c2793b2025a8429121c424c829160632925183a9264dc4d89f2f651ca28850851e45a8690b216a28cbd16e2b423d053b4c7)
(br 91
(k 8 25 0x572a6a993b4bc499592f60993448f0d116c54d450bd22c1a49f0bf10e194a912a1da6a8b90549da4ec4491f17a404c70348a74458517124e22480a461da4f4bb0c725e7090509d869354a39452f65445d8a89c225a47d590bf46c8e9110c741447cb916b4bc91a6a1aa2ec8da2623a3b45652d3222626a92323623a50c918bd0d74453d08544c254898688a112a428769261f4552ca12a44c47ce11da5a876a5e0bb214808ed4142544781c9a22246a89f132246458c7172564828a96641ac5d85513b3b45e9314553f0ed25e7d85183b8a716620c8389921c3b45515b27c4f523119384132439770fa9789e9ae25e4448d89f1c24c46910144c31c9e93124644d15088a2a5c86a8e147d2b)
(k 9 28 0x1de11e14e9d8bf19628c3f91326468823d272f48385d9ae20a444458b526a17611ea39da41c8e851ce322646c8a905202244a98952761d45d9111362d4bf1ae4ac9da5e154a991b112594a890120a2ec9e9470ee1764a895a2a232458790655241526a9de344a71250599320ce548a33b415cb50ed4745ca461da28c2a4d5222254458b520a3443598e0392a446c4d89194e7684dd3f4545248b0aa1743f89125625412a538ca2d412a7198e3542a4b90bd28c29c75147544e121c29c10e518bd1169a8bb1722a4978ad1352642fd230fe23c5a8438991168888ea0e26c22c2f4a915a26d051f611e2d4354a723e17a2b8bb1834cc15c9b13b3ec4ed4f08b1a431c5da0a20a14e63a3a7082d49694f20a6391d0d214e9a8592460a74bc639712565949a84149b14e28c9daa618e8e84d2a429cad1432ec0ce549aa20a4587f0b52fced05398e6b92610e2ec18ea98b3a6618e4152b13b2f44ccaf9512d62f5832922aa47d353844145ea3a1fc27e888ac97a9b85391525656c5091d20a34451d374bc11e5da462ce8084791209629a4d85f09b4148e8a3a4e53c8f847abe12d19949c8f2ec5984794e0ef28660c8f09647d230331472fd37169246564258a1a2228ea293721c57c918a9a0a9584592b28c564a39273ec11e91a5e7683848f0bd31ca2a2613b29c5d8a8a0a2628e88914614e49882853a6644c5f1054940794ed3547c29d1105314e918298891712145e8a10f22a89d89da227d89da5e11229c548831662fced3549f))))
(br 84
(br 121
(k 7 22 0x17609647c2dced24e255830e14545e85d8e21471dac18ef27617e9a8c1b42534b289522a4388905f94e7c8a114526e455311aa24c5a961246709a131a13e1a2a9a5a1a42951d28a1da9a87697a27e8a88a9263bc514f911f35423c8911d2e5590184ed2fc988ef1128c89691926e51c1cd3509f3e4988999964fc5e898a2a978488711da18505)
(br 91
(k 9 35 0x1612361f4bd96b2f24b49293f26aa388d9272464ec4ad132f23586108f49c3e54f1664d44f98541446cb51235841848297a8082ed454c40f918499061384a297e0bb3e4388fb1425c49d89f2c24d489b22039a0a7c85f9c223c7d8a129c0968d93113e234538bb24c3ec35d4523619c53a7a12b4f408f49d8329a809252d6a989e9131135747da6e16a63814a7085d8c224c9b867142a3853a7a6a87089e9132462947d9f23546394622613729cf947428c9e9470bd4144694d2764d4388a50a25c46a9122028f84a91324668851cbb27a4ec2ec70a624946891f26a1f244ab220a14e70972123384539014541a4398d72ca4ec8a93517a4143e8d10e297828cd5464564bb9450e65acc891523e1a2a19270d14749591b0c728c564a2a6a0d121d2f08525e29ca295916a1cc468ad0710fa4a8932645e94d12f2b29d821c8f2762f4bf12d13718e1ccd12565e4c894d27626e978ad12f46cd08a225a474a391b16a25a9e8bd29ac085f86391b25eb0a320734f49f92b29a2a65193515331d0112b4140ae5f93b35a5348e91b15b4bc7d8c194641405297a5610625e4794323e639c2354ed)
(br 67
(k 8 29 0x414e10613e42647092623441c8b28a808fb1474941c51d12b1765385d8a71269d85fa6e2cc414c70bd2e4276415473542ec9f10113e4487cab21aa5284c9013448c8509014d448c24680a923bc1acc72c24d44945e8c71325ac572b227c5089a9aa1c4498fb17213e518b3232718718f91aa4ac599352b2294448930e2344638bd0934f48ca5e071a467084ca5e1c48c8fb2768a82cc958fb4bc31d1912629c264731de2369188da0228a5e89f04114e20c2b9c610a5789197614e2654706b2fc256429053064f4308711662f49a8a349428c979473452f0ae5249398b2f626c7d95f27a2fca195911b48cb585f93b2464f49795929249c7da8e1f2c08979a22324f88d0d145446ce108d1f62cc8da4a1f64f47c9762928288d89311a28c5994518e08a7194f24e4644f8bf1494ed0123c12f3851b2865649e8979a233a8092b4dc2bc8c889354ed)
(k 9 27 0xa70ae1f4e11f21cc998b514611a59876a8a1da8a9310a73444044d08f29422cd51121da2943b97608d2fc2bc6111228cbd4ac5f8d50394949691f1322f49b8b513513431d1d11d44c529230a28fb32cac8bd14a2bc3993718e2d44c9f22ca1aa9a92338c475150790f94043e925224404ad1151f61cc5285f9c62bc8291d1aa2b45e8714bc4ec4ec898830fa57c9b9964bc529a212f384a3232b39052b24ac9a91d28a0e151c4486923a60cc729a2bc5e8b50fb57c23cd10bf4dc344710e62569782fce117a5692316717e51caf93717626d011f20ae0e65a8bd2646a9da4f8b9007d013122bc9e9231ae7683493e14446880a6a29428d7125e51c8e8d50912e42d53114226212f31c9588323a2bc968c21464bced0a31da4c8950ed2ec3bc8b0bb3ec2f44f8ed17728cb53e41f62bc288b53e4b287117a146769071324555909d98e54c418fb13222c3c8b528e16ab385396735428ca10c71aa41c47ab216a565230612e429caf08b18e5e86388aace6b8828b522a184bb38493))))
(br 90
(br 124
(k 9 25 0x59c7091e1a4509762244c92f07310e27c5d8b72ca4745f94e56c5f8bd2ec319a132256c9d933196224528990a74bc4ccf316e8d8998ad94d59c2085d0e62654515105e8a7344890d2112508250822a6888a89c24c448d6156421c888b72e246c5f92b1962ca2fcf34dc4bc21c3985386b142ac8b592a2fc284449169b8b3057089135451114cca399e26633c3455931c12630c4f8cf4cc5b887079264a98a508f1123cc9b95f1de50d1b1c23445f94611e1c28d93b24619c6596b25e28c4c9370b731d130c3a3624c618b713749cbb9312aa57cc8898ab24ac5644c8b397e44c518b3b66196c1a4629e564898cf4ec4ac4ad6754c2445942e8c72221ac459a10b2244a12b22143d1234b428c48cbf2de644a989b96e53c938cf13622254c7318757c4c55913e2b26388da264ed5b09933254c9994f2262142be8d9312d65449994f28e47823d6560428eb2a6e2763668d9b13025449994f61423d5911b524c8849d656849515518319e89893ace6ec4295f2b232c98a8a80848c2fd37444a98732a213631a4c8952da9784d86b13e22c418855842229794606121c778b32a616623d2308f30c418a746c4bc5908d865264690bf5142364bc8f31c214104149910b24c94a146448428990d64ec678691260443988b13620c3c8890c709946d912444449b8590d223d590479325645f9432dced)
(br 112
(k 8 26 0x4293728a25413e398d72644bcac9c64948382552f2dc38c2545b8870964ac4d8fb29a44454c7da5e2229b89b8ee286b393e9f8a1888a56a48564e328c4ad130b714622c9d9471263cc28a7691523c248651591464ed331312ce3091f050ab214c6b8b72ec8985d9c65e84bc955841311e4318a11ae21c5b91d0d23cc719132f48f8bb46c544b910a254ed13e1243e89114247c9d84794e2e4348e309524c3b4a509d9262c84997a08a6787696e44c929071713324445e8b74744bc8d85ea222e54931c24a14e4391e2b2428b709f2f44a8a312b24a3f8b392b4548991d09b28e9784287d1220e68e91b20216416879146358918f325e18c404538b72261cc4a88a2e2b085b8664748d8c717421427cf34cc27c8e8f347c29c8e95902a1fcb911f2b259c3e8a322648c9989f294d1)
(k 9 32 0x59c2b85e8f351c5649f08a2a62f44aa3a2b229c4496728eb88808f328c2546791b18e5c44891d4ec2a6768e331249c778c72364b4929710bd474bf15323a528474ae94930a515532a2202b289f08a132b3a320bb3cc16eac85718e8e89334259c4c9421532648a92523e4cc4051b306b29590f25149597a33cc489f2c24fc7797114a4ec6391d30c475131194c44fc6192b2e22dc28893246564798bd28a4c48aa5e2ba19e4748c985294b900e2769790c268477913166524994654d03bc4f85916e4ac79a324c8bd14a6244494d2ca44c289592464c4454a11a42e427a5c841d2f1063ec9d98e18e5695917e678a312b17421cef06914e2fc3b8ef14646cae85114a4657105c9de244c18cf146294459e608a13e8a92f14a13e2e4cf0ee4cc8d93219e25e27c452dc28415e30d1b47c276a9a2a23e488798b710e4bc4da6e1342fccf056493284c70679228c850892083937276184938d71e4a1072464bb11f194bd08b08d93241c578bf11e31c3287d2f42649f1532442f457491524595190f227a4dccf40433c9795311b2645c96616e17e5d90123622c3885e96522a46c9787f1e43583c94e214528c71726884f8af1ae1ac2bc4f9de3ec9584bc5726e54c8d87926c2b228eb784923c330734745682b95515e184b291d15a3bc3597e2cc4285744fb325e4b89370ae6a4c093b2aa4749105728c348453b511)))
(br 72
(br 103
(k 8 28 0x2668888b14e514429191c254c928951da2b4a3a6e2cc4443994a53a329981123a524a39532b64c47c8508d64ec4bcad25a1da8082f4a32f227c28ca722c8987d2c212d15e184a18d627c3988b27647c3387710621c4d913384444fb0ad5149298e0bd4445d9e60aea6e5e9321434445744c85b2f43485528e2b49691d27e54c0896128a15a53488a0218e70856888946384a10990ea29d490ad2024a9c628a4cc5384a89598e5185b08b0ee4f8959c214e5f84995a0ad2f49e88514e4c86394a11627663af209529caf12b4944ac459da1f222c3e97614e4f4fb35429c4c8fb24a54c8e83d11a2222ccae899214264510993cc264ad099354b9)
(k 9 23 0x13b23c658d711a2245388b08911138ca514228a56852ac211e3b4730cb1943e43bcbd3542544044a95e1a2598638ed4142bc891051fc38c5752f068aba4a819ced64428d012761da4489b8ba0671fc7c84d276828768aa514bd0a30a32f51f1350a74ec8e9110e34bc8289994a2468f97e23e8993e15e08b35468882912294414b388b136538658fe4bc2f4ed1f64f93d15aa381368092b1da28c9d91f14a16b2fca705b2843445195e12725626c9b94523e5e899226458fb27c9e8ae07724e3556720a1a44d91d2a64dc9527c35ca50a52fc27c4b01e4bd17e4f8ae17e23ce12320cb3842e85732244c9b91d23641c9e8ed3444f4a115a5d8404d509908b48cbd123294385250e13443587c8bf4bc404c71f617e29d3b09d98e20c4a82f4e323c2f4990af1ac254a70479a24148e8571c62549190a1f2345471aa768928e30e32648394510a3b47d8fe14a38c890f924613e688bf27624a8289d8bd13e4a852a0e5d90e28e264b909f15d27a5294e3848c98e38c2c8bb0a122c21cfb0ee1f431ced20217e1dcb796123247c398e328a3b4991de2b4a4857448c8b6647c8d50d5414978708518ad1846a91d20a175331111062b4ed0e15142947c91d0ba404518d5264bd09917a47c6385ea665c9260a72ec3b8cb2c25147787c9361f24f8a3935246224529a224c444ed05f9a251868a5e1de8c85145e97e24c8f91b38411e8d95e14e4c47d8891163bc5e91f1da6a87c94207529c3bc9310e4bc828bb2e4f3))
(br 60
(br 138
(k 7 32 0x11e578fa1343093b0ea24c508cb09228cbd14e2141a22b84c8bd2843a8ed22661868aa21963282f4ef24a344b91235143b45c9c622248d851661864dca98ed1326784cac217a345310ed2464a86791a0a12f4ad0cf29223456a021da449190a30b930c769852461dca393f27614e4289513e18617e329322ce4fc8f097a563584f99e2462b2889761bf1764f996708ac8a719e234438bf25e524578a3136264a286514527c9896113f254f3)
(br 66
(k 9 41 0x4aa4651c9d95528a47433ca32264f44506228e528930e10fb28e4fd112ce1f4aa9132465149e901164142888bf0d51644790114e234518cb27c448aca4a3cc978c31da13e4c8d6a0a13e9884c8c31122cc5c8f3464075284d50c21f45386913e4c48088914a234928c325e414768997047782cd2f11662c3999e414478570a130ca98598ee56c6b8bb0d27440886517e24d110538c59770d267853a6605ea984592630d112261163b97229a544bca7e15b2849f08894713e5149b90733c3b8622224c84f4c758429a3844f94231d011011424a848d2b494186529610ee9886a9de1de79852a32172448829daae830c3b0a51663989f0a535415e6a93320e49c249452624745399e1f60ae61a6e13e2548f0a726635c9786311238433cc313e1865284fa02124a298e06b2948d06394a65846ca70d520c5849b1ae224808cf11e5144a9263226a4c08890e2474a6945202254ed0b3194f90c32463cc238e11720e12e4bf84728a4ec7c86313e5d850aa235a3084d0d612c1ad010573b498863931254449a218e3448e8391de534a8815e77972798a31661444f8950993e4234ed11246426501262a487691111130cad)
(br 174
(k 9 36 0x4b49d230e65999e4dca38cf15a9594713628ca9a2224c26a6194e41c6b88f2921aa1668891b26e2553f0a325e1663a98e15a2880c2599aa1d4518e315a528678e20b33544389b0965248897e32c30cbb0c71a133c1c630c479322cc458619aa9e8ad0ea1f45d95313e134bd05e86a93e135294354bd13641c5d85714e678c323688895226a88479e61c6404569da0ed2f50524a24627c8d8b329a4ec5192f12a4dca28f34c427c5ea32043a4641c538fb25e32c8d8bb18e544799054d452ac222619e28ca391b2b638c308d520259c2688719644cc71e60a72544d88720e3cc4785720230cbf1da13e354bb0a11dc1f438c9191e3cc338530979c6518751193b4a28d520e5e813e5f86b13635c9392f196464950e638c7685f99e4c85da0a7082cd1111f284ef0a10cb0d530ca98610e25445e8a525e5691214a2f46a8284f30ee35c439510e214a5e9312365d8479661420b3284751866789ea8a32c2f53708892f24e5085194e14e6588f10e19e5998e13129c5d8499aa2cc65023c679425386a97a2ec3546519628c890679325f8638d529e524a293719e1445388f11b264ed09d94e10e599451ae26a5f85391232c988bb1da8084ccbd0cf2cc4f8d70a11e65d89b0ca32c5f8ed154269f20bf0c33cc7c8572225387c8f31942684c9961fc30d1f0fa12a5d89584a93d1961c4bb2f42f428c953b42f430cf91da4483e8cb31c284b334419c2666197a4148c92514608b24ce309347c30cbf1333bc5d8890a30a51c49b07528e224918871165383a8bd23c24c998cf1767988895a12f3545389b11e5984f487344b9)
(br 162
(k 7 29 0x38424c4bcc32846586511a1f4718d50d544c14eb297e21c0a12f26194e4c84c99e202598264a71663cd3d03949448c50a62d19871765ac468310a21c49d92f1c232c8f8f326a1963547093e2463e86793253c719252f43444d0bd27644cc892508232c978f30a21c4468950a112a689120538bd25646c3f87d3446a9327684f4f909f404498e319e3b49b0954142cd190a1132414ad0e11a24f4b9)
(k 9 37 0x2e428c28c8f1f24bc2e8479ae11e8984a95e61877a0a38c2e4cf0bb1c428c5789335426c6790e0a1354b30bb1e61f66a90511a28c9f0e124a4047c91d27a5f8cb0a12b4254478d53b46144f51137a134348510a15a444ce11da1c28c830a621f4554d10a327a3b43eb1219e2847cada524bd2b229c7788f25e48c318af13e594c319e354348e129a114c29250b2284989050a119e4ac3e96529232c5d89f1a223c1c499111384829312f4234ed0e12544485ca321323848285d9aa80811e4c9a22842fd010d411e6884c882a564a8ca17a1726a9662565244d0bd12a5285782fd01099344950d61325984694e1324d8228d50b333ca10af15c2f4890710a88c288931142224a50aa8992349896d2b2404478d12ca47450ac21a21842fcd50d4269f22022f44a95a0bf38c38cb30a723c9b89b0bd2e4358fb19618c3b4f315a13238465949053932688892322b4345010771a25c85e87199e59829cd158433c77a2625e0ae8d8bf12a7c86189d92b2f4444fb29e32c5c8509de494768bf3542f48f8e31de3e45387115a224384ed1964046885e91e2cc8b0ac2f42f45284d1ae26e509f22365989b1c6142778cb0bf29c224ad0d54642f5490bd194414b911b172688598d123c6107094a2848388f09f47c5ecb90a71dc899611aa2b44bce30f933c33d010a52021726796632c731071ae33c4d9311663842e4a39aa29c3a84d1de524688530d12545e8718fa23c92847a0a1728c88887128444850a020c6569761280e25d8692c21cc578490d129ca110e33c828bf0ca234186184a10fa53ca38d109a47c2849f1da11a578479c21a23297a1de1427c8cf14c384e30999f24149293d2f2584578511da2ec5f88d1c26a87189532c344b32321f22cc5385120a3b4468d11c280868a92142354890ef1aa5682f429cc319e28d1124a2ccb91558d)))))
(br 92
(k 8 30 0x18e9788b2a24f42b85989794abd91d2922645f99e54c46833c478a32cc3b9aa14e23ebf8ac9f65e4568a32a6264d69152dc574a898622a0a4ef0c72762b47d90516e265470d50cf2ccaf44430869c6a8ef342c2b022b614620a52882a4a63849a9e1c64c8fb0fe19e5384bccf4cca88bb23e454e10612ce384969332325449f8309055256105eceb9332a66794717638c30897b361dc92aba28c468a992f2d647c998610ae2344c8c329a51cd527615333c6a8c30c24bd230c725e70897a2603aaa6aca3a25e188ef2844444c8a13cc853320c2444bd08a89b2760994544d9c228c3845788fafe5383a88e2229986197622a4f5250473cc850c22245e92d23a68935)
(br 140
(k 5 19 0x354294c7226428770aa27c349c21aa8e9012922565686a9de1c44048919e3cc9a8bd)
(br 68
(k 7 27 0x14e44c33caf0cf2dc5146b0a3344174ed0ca24cf929238c4a915196236344bb06894a38c4396529a33c50aa219e1e83289914a32c5d8c71c60b4a296519e354a68a21da264a28cb18e2ec898872ca545250f91324b46796529a564508920c28281d4249852aa514f91264949688705a1a42e9892ca534679051323888d15a0d52144a8264a12dcb28639da5243b4d114d4b428cad0bb15a828cb10e23461a024d43b4bd)
(br 66
(k 9 38 0x14a095a464ec518a52e26a9471964948a92f23a3cc1966a8b31261aa768b0986514f916e4c8808f931c3e4ae88f18e614ec89f322355111a954428d3117608f31c8a8e30b22221c95b2562545752f22a4f4c713e256538539c625ea988b15d2cc22c929131665288d33c0b26aa4607d11621d2b15e44463a022ba4c8bb0c7202a296116147479827a154b33544ed0115e1aa584a2ad6294404730fb51c29d1b29e14e5d86791616e4786a9131761ccc309d9f62dcb5897a8e46ca790131c29c578a513628e29c8093131c6186b0fe46c4789e976999f22ba5343b92d24a4dc8f91b1c648cc28bb1662224bc590a740431c9b94f14a495130d522c48c9792a1c27984aac2322958959370fb26c528b729e5acf918547430c3e53723a0e68891b1c64ac994fc1aa48c8e8e16145646396e2945d91327a4bc798c3132249421130f930ca13bc0b3404991de30c6395906208740459176289490e111510e26c4f96714a23447c0892726227c5194e8891312a584a2839a7623697861a462361ccf91154cc2646511514e3e4b38a323c14e358a332c2a25b96614e63852835a365acad93b23e22c5192b0fa3bc2dc8312f2cc21d230a526c28cf304929c124e113e25e54c990c3132468aca8a7687c89b8a32264c8cb1661d44693b40411e2891b27659c4f8573121d4469130b2384889766884ac48cb3264768bb09916477949222828988952021da44426c9909b22a618999454ec265230ed28a2ec8f9e61324a9a20e44c5050709324f8619de4743443849912633c4f8492924697e18e0d6768184c714647431c8d2360ec478730fe2542884d2a212726e9e94525a769f247c8a850a0238c5f8110ca1a2222768e326233ca695911a4047c91d124499051c4072708a52562fc778930a23b44691d12a414a495a0b3584808bf2622ec5686309922ca484fce127c7791122a1c469)
(k 8 28 0x17a4791d0ae4445982b8fa33c4bce328405728c5b8c722651c9d9230e632cbd0578898c328cbd3843848f1841841c6308bb0ea58470942514444678e131c5389f0888e1176594ac94247838461254222308bb28e29c4f8b7312808ba2e23280ae888bd0bd11e2a942468978950a1344310bd18e344988830d63bc718fb28c3985096617a5b8bb18529c328754442f559292254c4892092136308cf12629c510bd0bd28c2f4b719e24c5989f2b2164ed0384a154ca49451de7984a8889421847105eca3a221744a9652f4478ed1c24c8384bd23a3cc7689f166564115111a40c316423c99444ad))))))))))
(br 138
(br 112
(br 104
(k 8 24 0x61907216aa9512761249694526e4ad2f0af494638bb05d93e6584749fac25b85a8b2a99432ba6a43e96d2762045a8a9961554c898918e2742c94744417e4bca28750fa1642091d2aaccae22aa3064cad21324a82e97a5b91123e53c5d88326644ca1843a4a28648c8f2760fe51829c2542c2dc21d112bc1d49d181264a292d1611328e9692e41554bc9197d03caaa53ca197159caeac22544bd452d24ec8989da5a41c8e95209793e50d47222514be8c723a28c408c316e988514544b7216c489f12a0ea429c535a5f4838ed13248c89)
(k 9 33 0x2ed670c15cc4c51129e29e9291f11d50c5dc9791f3cc274cb15317e5b8539615f4494e30bf2329b83b48391a5fcd68932be47c9193b2fa28eca8859330e34bcc598f12f5145552327628a8fab229e438b0a5a4dc1995655528a5e553097aa63ccb38e34945fca988d17e3b4308852548091d2a4604ae92f21c6587f1822dc8388d17e4c49f91f26648c978a312a1c6ad83691126c408a2a767155902cab2d882eb3a1a412f1e6478af5645b87317e11224860b8a684d899d0c224c40937202548a989b8bab48a1847a5e2bc4996908591e9384bd431cc5191f23a2ba9d88c87738c80931624bd12517a4c4968490d225e5489509f464b794513f53c8f9270a948c8e8a2a766245196964451c9b96b24a62c4957d23a5bc53ce344c2b22aa538610da4b4ca91d2a24453f0a31362ecc697d2c229c67a4a276618889536044445bb122b2bc83ca320c32f4812d2264b91590acaa229c9f9454bc15297b522ce274b88773165f4b692d26653ca2a3225e25a548bd32c80969153143514be9271ae9d8929512d29b8aca261964bca18c10aa30c518813022552313b2a24fc3288124a3044c9373126441481f49f164248b70d21ad1116725e2664ec8f94e5c85e89514e604c88cf35224c9293313a44c8096926e83a5624a043a4aac93712612a8c8608613122845a9252be9896916160c5185eaaa858c319e24aa185f865ab29d816d431da5b84fcb923e4cc24a5caba4c4b4a22146838515591a1136608d70a6284399310bf29c152b09592764783599619e4a85d15925a12ca30448da2045ea3216b1ac6596e18633d0705caba30511035a7e4448c93128e26c5952b26e5785f90b1464ec839112b62bc65a6697857559182714d998531e1746553f2d65f49b97112f51c2ba97aaa53c959692028985a48394f2864ec5a89b142174d697927e2f4c0aa62dc6599112a59489971474c7))
(br 128
(k 7 22 0xc308d1825e8bf0872dc51849cbd16eaa93262413268af217a38c5688d2ca5849b8b3174989512d20c213e608711761d456c5d9422144e8d116421c5b8d60b26385e99e13a23c719912f25a4a995f3061dc498752ce2349f8f216634a22464448a9)
(br 136
(k 9 25 0x27c2762cc3bc539e63c8438b219c3b907564b38a199e262b493d0ad97e4ec3997d14627e3ec678930931ac5196a5a43b4938a71de54cb31532b426c8593b14661856ade1de9e8cb26459c7798327a2ed3704fc9927a598872dc2cc509c623c71933092146a483685d5643e93229238cbf2620da38caf2a21961856908f5f45d8550aaaba2163eca10679325993f1de2b4408479861c657838afa35c790438a150c9d93127e47c21d2f1ae2dc5f8e613224ea497d2661329e9252624bca8a6e624bd06917a19c428768b317a3c8ad16e27a0524fcca8772be50ccb93b216ac83596617a838cb24e59c30ca499e2b44f4b726459d374ac09796e29c4989f1a467ab22f41a41916528c3098e056c99274ef19913f2aaac9652764f5530f31dac490b13f61456493023c4389b565532f42b25e81465eab2a990b04d97a9e89db222fc79a920525ed2b02d4bd52459c17ea493276a6e11e274b30990812ccb70cb0c31a428d4914924a7684f97e49cc705eaa6262858ef38cc10599020da1990e61f43a8311b4a396e2145549d292332b684dd496c448c2053d13e19c1ac850ba1714f46d09d4bcc305b90223cb39a924a27c3329e986c08398871c40ba3f97a4c8554619da2dd690bd6245a85f86084ec8f1825f873176768b514260c60d1d165142929910bb27428d311314bc33e2f4bf25e6182b8bf584584a48a497a5e53d1e4639a20731de10e9d951087564344bf1512aa958cf30c1869595326656c7d93b6cc4fd0b1c62bcb38770791862b415a3c97e132248499365e8858679612169789d23a49c7795311a23cb308703f19e21cbf8c09a239859a462f45742a88d126274bf12b166188fb2dc33c4bc6088119e4385b8ea256c08a9b06032ae92712510eb393317e3ec2d4688a72665753b17a0c4c70a713f48c8f90b2763ec51d3324a49cf30bd16e1de5546893216e26475123584579510ef3cc638e328cb9)
(k 8 34 0x25a4f896a1664410e479450e6132a38893443c8a297a5445685498268442d531466445255f0d2768768ba9282e99609f5451327a13d42cc31194ec5548c8bd132978b88b39da132b098932251465a461713b4a18750ee29c9d8cb2a230c60ab212d4bc930c714725e544448a32d2554a29da09595292955184564c11023ec4653b15150c584cb1864f49196e04c8c32fd4925e2f463a3a2845ac8e871a86174bc96912f464929614c45644099e1862a25e8c119e2b4b90478a984ca667797923e50ca296516e4ec3029997a49c98a322e491898a5e262a893f27a2848e9e625e8388d))))
(br 150
(br 124
(br 95
(k 8 29 0x27a0b538446c8d95213cb51964d493a024f467830902094991812e41c91d2a2172404710478651724c91d05a8c22e42d2461a41cb3a312268550b51024d45392a13233c4387329e544248c31d42645a8a70e652840499344264286548e27684ec7104d12628c9f86311b5ac68a025642cc61a164d420e3094a27c6788093149c132478931362544388119e6c4264b54bc0e24c9311a2124549e614a398979513b49d0a52ec0aa1853128649cd69192aa23c598590556445c98115e104116aa9311e62ce5294329e32c479220a72446792a1792449903b9320f49888b2b22dc278c35c4264458af1c42ce488f30c624c3484114a50c1082b11e1c44a97611624426855262708ed35453cb591b1264045b8539e6236c48711c21c26884a9862de2e24bc83ada4fc538cf26e50ca29352d24f4990bb2621a4478538ea1c4418491865285a8993b45d)
(br 151
(k 9 29 0x16b0fb0539c227cb896359d0b13654ca18d0885ae29b847aee41c6b8b1839a165b8bc87d9669e853a8e122166429da14228e1f6a89720fb3545193a5ac9d8411530b929c6b09d8cf29c6b855136278274b72944f8a98cf2cc33cd095328e3846ba6616e7686789ba9a102538b92f26245990713a6644c883a665a8224b5312524bc991166384d3859b3235c2d4a142c244508e11725c4998539364ed1b5742d4488b332c29a29c6a9223b4c70a50ed14e4f49b907214e294909b90a4f8429326883454327a2ccad8a2a922f2858cc9f627a2cc4c8ed3552705396a0a2a890a769d91121da4c84393a112e48858a71846b9070a8b3a5b8a9b3216e9e8cb96b33c2e248b8a2a246c478ed53410a598b89f66a8524b5153216b898e18e2dc1b53d32c1cc5a8b31242943094d15135467972155286224a14cc2165b8ed2a23ec710cf0b54cc5c863a1627c6b8cb16e7082657914a1c4ac8adaa22b29e8a89da204d15bc2aa4f45ed492b26dd532f2136919511e631c51d1b1964ccaf1910509da4cc9b84d2763ecd50d55c430883a9a11270821c769aa4e84917113a3882d44eae21c4990ed464a9)
(k 9 28 0xaf16a3bc358d713631cb88b31522944e91b0852ec354e10e21522d5010b910141d231a21aa2a2225471665383b51b0d141d7f02b1664f82a2a3a36405530bb83b4b52461754716653c5455f46c6a9733220baa986aaf63442d89f23c384678a39423443886a97214e2a25da0e13a448c48d51b42eca915115e76ab214d06d2dc638b94dcc494924657c48c62d372921c44995b2a65356716764446c9196620c958d742c5c441c214c310217638a3629aca8910af26430cd109d4d424ca90b532c24c4394a1aa918a696b27c354a684fb3a50cb30509762bc338990d626c5a93733c16ea68f3085354598a51420d528a54c658724dc5295226e0b22ecd53b43a830cd51764e85089d0e2534528a941d590cf49c95054ca897f4cc2bb0230c988d8abe2d60c2a99aa2ba9a842d352a440447ade26a43854d6b4dcc989a94941c30c5995350c4f88595f5340842845a8c66782766a95d0c6538a509b8b93548f1a21e64f84f96a3bc29c8715e2cc0c65399e16b30c57ace13330d070b31532aa3ed372dc2a45a996ac8b49232e25446895513224427cb59712a44d5912922d459c6aa9a236578b5b262dc9d9da0d533c85a4e0b3a668d9231e60c35acc98af24e58ca8a6e56c29d3b312216a6856d0b32c29ccf09f2cc30c21699a9a7d8318cf24683861a862d64dc53861a0e32c555234043ec9d8b331657c8585bad62865a8af2464cc7785bd4316e3bd1b153276539dac194632614730ca7095294638639522765985d95e2e454c5c5432f2544b70a89da2862dc54931292e28b919e518a395b42c28a2ed470f34eccb1712620ed5c5c52a66445c94948c0fb54c30d2350c85879a8e1aea78a39da0b72845d0ed1ac50ccb172c488592326ed886a97928a644528d72fe545071b10d11f6508a28d50e2554b3afe5742157118e2cc3cccb0da2e4248a919129e6546595d624988ed5653d)))
(br 112
(br 99
(k 8 25 0x4883691313c404a911921422c870e61462a467ab249c304e313751c1244ec5c99e2bc1ad2716a2de6087190e1aa274a916e978809492b251c6588996ec091f0e30cb28c3125849d4bc624890855c449cc1039075725250a2a5e24c8d9692d6554269312c2274d502047d2a42288b17233c6184d16a12c528935342d4538ba14e4cc458a992529a524979462945ab4285829c4d8d513e49db523e24442d012fc8e808913c4398b0fa6646796924a34453ade2154915e2957b23e56c9f8a4ade1c62d9330d61469589296154c42d990b0a16c08ad8979361ad4309f0a342ca493f29e47843889146b493b0a524ca9053851a925652f5748081468591d2a497a3604097ea492f2d64ac9d89119e2952711b0a523d1900d4872fe5495d1465a40c9272764048c843a364e8ac92f2dced)
(br 104
(k 8 26 0x61ace214ca8d4b062d4978910c26d44e854a020943b4799324048d8b512227c5b97e21caf92314933297897b2ad68a485b89291b3b4a925e2282bca18cb29e644a91022749f93316a528979011742643988b19627c538b51462451d0ed20259c5a99523e2ed130b20ed28c8918d4c4a88655512e43061024eac22928088923e544d88bf0c29a842c0fa674a915c4587308529c21465146768812a21da9985b95e2168f82648530c224cb07690e5dc4f8650ba30c659760f35fcb59136342a86593a14a584b905d2d559)
(k 9 25 0x1b44f24e5643e88714247c718af1f60fa2fcbb0911cc59c28c28cc127c3047709f2ec264518ba13e568cb1ae2bc5b885a762ce9191b4ac28aa69431ac2b22fc608cb2be26e47cad8d52dc938e324a4f98911e48d1316712529cb90734bc22629c60d3728e176438b58a6a2658421c4f5a42b2898439dac08a3a924c44ed010429da176609012fc9f0c29f85ac7694f1f668559236494a18e30ed1555642e4584b74d52f0b72b638c938d4ace4751309f27656c8f8930d642c8e8f32a651d690ed28cc686109da264fd010b50a317221c5b8ae9da47c57ab246d2b13f3064049789ba1647ca38ccade2c2a289f8ca23c8d8809c626a28c5289911e49430459564c69a1172184bf15923e4ec8db12305331f65748d96b26a146449250e321c184b508951c28c3693211e2162c29192559c6b840a8651c9b8731e64388e428591671f442c8f28651c9b8479ae5ec29c3e9531322085a88f3ed2f3b42ce35c8711646c4d93a246808275ad2be634a3901082214a692523a20229c9932c2042fd35182474ad07687690a2b4bf2bc4d44497223617321cae91b112b38631230fc2993523a2b46586b1e65d87687d8da194568bb2022d4658af08f46ca39260b09893cca39da1e64cc9a95d19542d2f2460e423d2508f3ec21c5d8b526a48ce30875341448909f2045c8cb12610251ab2a48a48bf4c4a9)))
(br 128
(k 7 20 0x48c518c30a9946a18b734214428c5b93257c4ad131134eca38a19490c148d3d0b72a62ce42cc718644c95a3676826413a518a72324f8b715e1aebb9da14359cc30a21a4186bc8c73526648ca269a80a99da5b89313e254c11865a48c891584bf14d2b42d45699e32c26507)
(br 80
(k 4 14 0x8513a0e4b08a724630cd130222424ab233c348a9)
(br 166
(k 7 25 0x8586a982ac82dd0b28c528519324fc63ac2152ac8d5292104579273b418e7697138c42d1d10b2e4574c30cb18223ca19e61864bd130ed0c1564a48b916649c6b9761461613b52f24424e244b333c575314648598328a0e4718ad2b647c638bb1723547789f16f54ca387699e0ef2a5790b914a30d352628c86a98248d673021de2cd51)
(br 145
(k 5 26 0x85152584a28451616b46590723a6884c9e646c5c885a6a18699a9247c718bb16e1743487512633c6a8a5)
(br 140
(k 9 29 0x1aa10b26a524b31de3cd610e65645792b13e49c2e24e8e226a10e1432ce768b728c5fac2216289250e26542fd4706aa1649451979564286564ed47414685a6216e0d6524a382053542c4795926247cbf1aa2ecf32a405d96e6aa768988582f6d69792764fcce96d24e26a54c8e96d2e232cbc8c2b0804276ac2644ecaba3067184c8f31662953324a548b08638b0a7e4d48d95249cd54bc0c24c8859aa59c8987128e47c529892b423ab0876a864fca2876a760e28594716e152ac98915a2166591324a0c693f2b232c8d971584ae96d2f2549471c6979312d41de6a97213a584c302ce9a9250613b45a92723a565612cc958c713e2ec9899e23a4d49a96e264718b51491530a73cc9fac2768c30b525481161634132768620991ac43879b06e88410811d417e54b4215e2d4cf14923aca85a885624152408a2152584710549da3549a85492ab884085d9522d4679352f2ac86a8a944c354b91674c581195256a885c4574c69da388750a24ec2e91325e33cd698926a08b5c45a84f93244c264ed0ba254812241464bcc8897a7644c8e9da2b4658f31476243b45d0b31d45f88d8f317e0c267a6a224204b912a4c4a892227e13542c4d4a724a27eca9891134ac29cc73542cd1d1de08fa6a6a91d27ca4843854a1613451cbb10a1766a92f23a79879a4e0d52ec2253530cc1)
(k 8 40 0x24e4e982224b693232c578b301cced264268553029a8399862d44886110a1431e61cc5782094e27c598953b43284d0c2224a904c93e2281e6539da2d42165398628825ea99325147984509a204308978922255b1615441da799354cc2167694f1661cc6389116a2746591b05c49929cf34f5492761743cca523e0fa5d8768428bb1822cc9d1025e49a8af164989a214a5c82950b1512143085c94e2ec618ad13a584548992dc498750a93542746934262426e1862644f16e5c4c08a52b24c4d11221723986110a1a41825e549342184c18691025493323e1725d8930ea38c6aa3a1da898cf))))))))
(br 162
(br 140
(k 8 25 0xc10c590e2651b0d5236708858ce2162e4d395316b3548f0b51822ccbd0a99aa4f86a95a10e35d4d071a6aa18a4a4a0d529c354bb077304ae83e9522f42d656c42d674dca190e2baa38428f917429a858f92d43543e5430fa56c21d0b16628699a561523551f04a97623c428609525748f89ab02544f33e49f8619aa1aa958ef18e174349490b920465853b262cc3ccb50c12f414e54d6f10a4c85ab0213a2f4354892a43855d1e44acae885a9a2f525564274f917226c538c71665249a8bd564409811321cc2f4f324a5748093115a244cf24e2761521e6859671c62ed350c1354305591354fc5c885935404354304f3302244718e13121fc499270ba4c8708c75246189a99e09d4d4b30d53bc152b297a5442642d51b1311e6538cf13550c4dd011aa1aa9388095156454c9aace7c97e13a24e32c5d93b0393545691b1828085caa209c2e8810b51aa678bd12238d13)
(br 128
(k 8 26 0x3845994905fa627c8ad1826744c92b1373b50b165584bf88da76276a1899a2641c4ad590c3127264a486087320e5842ece121633c59ab214241c5b9f22c232ca90d52fe24c6197127633c6b85920e5f899a8628698a6a0933845b93b13e33ca39a92165a51f0305132629a95926646cb48855345dcb484da0e60c679712a25e4af9471528589d1a223c638a731657c998afa0e13a6194714d16e2ec5489d09a4f8cf47c135534ae8d547ca98a71694ad3b29226633c4ad4d3e45dc5353320e658a995f28e4ecc9a7a2669885b85f1312a4768ac932132a194f2922864c4488f91da1f85ba7e1526885b8c14d429d331ae23c5f85b95a57ca38cf12b4ed6b2c20ba1f25b90726a51c31c549670d226ccb1431aa224959531524f86a9821162b44d97933c76a4e1761f25989998e1323e4b72920f92d65b8a74ac3e49598618651cd146d05)
(br 152
(k 8 25 0x1521274d4b8947069355051662545a81e50530c3546897e0d25b94910525e46830cbb0f247c2e96716a42cd08bf0c12547197a25e508cf091a0a26a59d7918b6747992f1b11355e5a11795445f4490771644ad8d036a5e16e82aca25e49d470275054aca38bd2a25e58911b20a4bc79a922cec885942a495094bf151174e10f31aa42d3d4f523204999510d61e6a387f0b724c6387997e1715850b123244678c30cb2f42e8a104a88293a919472ca2149f97135457c91a6a2d642c67a56126a6893ace0bb2fd1b11b24e48cb507d89f29c708f313d1f65b89b0599f667895ad62fc33c5b96a1e6a385a97a16aa48d14bcf9)
(br 90
(k 5 15 0x29cc70b21a4458111323cc918bf5e4a8870a9244c4493d)
(k 9 29 0x266099414ed1331dab08a8ab21da1dab09521daad8799052445447715951c2fc97876ab2928ac88d8912ec5c8992f420a7994324a8f8799052dc4ac2ec21d2319e31c1486b1323cc344a992b3b451d610871865c4a18cf16ebcab24fc56491a921c938c48d610fe2dc679a10ed21418eaca8e10e488769a216e93854b1a1a22e45eaa2978a490b18e1da978c30ed54c5b9470a930aac8a48d229e568d517a2e43c951122684bf02fced2a43b9672a649ca7861a464ac32c358fb25646c3ec68a4ea4831d790b26045e84897e3c82fd2f5c421c9997224e30c958ed5a4236a8891ac25d85c92b17e6784f96f47c18e718a71862765d9230c314e2ecc0a3e2dc354cf16f584584ed17eac88f92f51d350c124e1e45e860ac22145d0890a711e1129195248d6b1ae2e44f88f2745b8cf0cf0ee30d070a947c22c4ca9a20ea18539821342fc639226044aca6ae23b42544faa223ea38e49510f231c608851722dca395d4bc3444fa4e1765445d0b914e4d442d272461221e45c9a22365d971585053842243055910213e4a89d1728982a4b89da1323b55910247c5b94713a9e8a88bb1721549581889912a709710911b43c83625394f1c252458479204205510b222459cb917629264d1b01d1c21649915130c1325c8d72b222c7108b44c214a4a562444bc4888b5c49d0d512f256539711795a4388350925344ad890e1114e09b114f06a85824cbb594594991664f4224912a404990a44d3325626b021aa2fc354b90999c242c4681c889284c086a9e62c226859a9a5486a99e28e49c8b0bb1422e86a9da1c2248c309126459ca881a8798a62162a4b712330c45ac22f2e080871255108489127264a48b097212a4cda91da0fb4bcac8b724e46c899891122e4b4aba1da35441c87284284590d517e4893a2362445984d0e14bc8995132d350912a25e8538892ca176a88991da0f329cb08bd4f424871344f9)))))
(br 168
(br 96
(k 9 24 0x2a685a3211e46c6a897aa61969e8b73062fd110b39915245f91312a47ce12f21664f4a69723cc2fc9e8a312a44cef0bd24a5349e8ef4c43b471a3a0da1da77a0a25e8e93d20e50cb5937524b395325647c5b90124a4141c9713441e44383c9025a45b84a97a284898251a22e5350851191b4688c327a27a8294d14d4045a9122922e46a91927501262474445490b3a167094d1354ec42d3d28e44c4947da5e1124288f92b1c68c84f9de0ef3545ea0a2d43bc5a50527a7987785248f1de4ecbd0d63ec4d92b3b442c4f9a22c24047089a9a24f4599191c6bc8708ef2e4404369531f62d44294d1da474889311664ac8c96e9384150b25620a224ce8cb102354852765f4b682c8b890a888429722227991d26a23e80854cbd46413c8ca261dea68428d141c4ad6b5641e44d4899a20f24f8bf494b09da14923ce109d24c3444909f1a25b84dd352244f4f312a088a7e4f93513d345052620b73451b1660369423c87d15a6f44a83d1675244d8b70e11a2448368ca5e8aca320bd166b4a3a1352244d5010920f43e93d1192544647093a2cc29d112626a85e9c61a2354778b32e4bb)
(br 90
(br 93
(k 7 18 0x3ccf913e494494b91de4ac2e46597159c4954d17a2dc3445e91d1723e49893b0e2ac8890f31721f2488a54642fc7ca9223644c678ad2c241c9da020f9464ed1012564744e8b32fa5848c9712922667c91b0e12e45ba2217a3bc7990729a474658b32e2254284ed16e164448809a24c53d)
(br 147
(k 7 24 0x439461da42ca53e47193109b2f4448a10a319e8087c92a09210e41cf93842f4528892864ec989071f26889b92f10b54c319e610e89868a7a10b4446590724a4ec9ea5613d3ccef15e594b697d1c27c91f32260ca487c8ae164444912624942560f4989464949d0e23cc568a108f13a80853a3a2328993e1013e492911081464b7)
(k 9 38 0xc31265ac799330ee164af90729eb294716e4fc4299d1844a991226564c497d2925b4a69f2284688e31113843e53107690227a888a11a24951d112222534295252e42325e4af96b3062cca18ef4445c97d2c2524b6885a4a53419e40a7a07954d1d0e1254988859c644c4aced1cc19e2624ace11593b44a8611e4a487692214a8c89d8b32e43b45c9de0b9444508e125e204f3070ab268828c67053a3226caf9772622c2b38b92e29788ca9a1dc838ac96e1461729791b4dc26ce108534429c8c9222224ec98a022324ecac9911c234480848a6e43846c5ca225f8978792f2c48b091b26e51c8096532259c215191da6254913344cf90a52255d00e648a32ae8a107909e384f91a226e2e8aca4a124404890888e69e844844a4ac48988c22a64bd4903caba4c57d101125384e323a5e830830a220b258429a8c89d2c230c4d94908da22164a48f229a51d312560f2809131c2309891192e4449f214a0c27c9662622ba88a3e0cf3e51d05ba6268833cb9202224689494f41845c9191661741844f9a29284644c52f0ed474679f244c4492b1de47c928a104394a689010d14f41f2a39490ee1f26788c9da27c3e50b2021de508e14442cc5252b38c850a10c20c29885d1a21241848ca4a4749e9892f410722c539652f2525110b25849288f196534a38b712a4bc7989f13b14a688b30492f411e8589599e7c895a020e14bca694738c2847c9da14a44913076902224678ad08588730a4ecf9444a68b317a0cc535310e247c7187ca02495190a727a1728f92f1c633c859252628e89e13d3cc6194d26e4ac768ac93b26e6cc309651594ad1129238c678b312a292808aca622a647495a162622f41e5114bc475130f319e3b48995934235c5b8659028c880912119276478f310a25e98897ab22548992b0cb5b4a69070cf474f91cd6f)))
(br 78
(br 93
(k 7 25 0x22459c808a3a224d44ac8888f41c4d51b127244f908210e5c8888d632c569130f91594d4b70ac9f22145b8ad2227683c93d3cc3b4a10a11729295311e3ccb895f256224438b90725f55923e46c3e93b12a4046593d3443b433cf95241e69a9673844f43cd5924a3545b8a14c424a6894927a3e49886aa3241c3e49899e24c404cb0b32941d43190a2b41e4490cf2e4bf13515a47c988528f2564898ed1c24443e5491b149505)
(k 9 30 0xc30f24f49a87714e3846a8b722241430c4452b2f22569885ba5e0c244cfb0613b4214d13e4444689422443b4708b74046583c95a1c224a689721053544796b19e284a48b910a2b43e88d1f6344928811de32c4f9122223e4b2a320f2204978411e646c4391f122284224e10e325e47c8d87919e2ccb90b34942925ca321de5687c8b319e4a8599962624d46591b16668859a26398276539f23bc769310f94043887d12f30c928979722141cd1f16613e1846593b2025c49e8812622947c9a2232345130399f24c48c8ef1668d97e13e2cd3d2224cc2c8cf1865641e4798c24144bd310a303428d9d11b624478308e2222489f232c30d011610c26881e912186415250912b4224a10f9075444b905c87a7085284bc5f9f2244458cb18470830a626249595924a6a8889010b74bc838d50b346c678ef23e4ac4443a9721669291315a2fc4a8929a21aa508888a13b416e7ca0a32c46ce121427a33c8589f2ca0b4508cb444768891a2404988d50893848285f8b71da404a489f186464f913105f93b2448fa22122808ad0793843e4710812dc1e4a108f16e44888a4a1663e4b9085a4a68b621864bc6790b1024c46888c9f2354808e30f93b44a9051c2428204bf1723444a8ad1052cc89a3639aba1aa33c448ed102124428f32622dc24a769a210213e1364086a9221c48988d14a21ca311e0bf4d4d129e0b32944689f0344d5051472165b83c8cf13621c838af2224282cccf2663ec478d116e50d3d0cf1f6344890af3ccf90b72b433ca10a52225c83553515a2e44d4809f24ac8891338527))
(k 9 34 0xca38c23c730f9444524ad111464bc9610bd2e498845a0213e1f24bc8e925052384a7354464ed0fa0fa5085d8a508927cd112b17219e24c4145f91327a33c8b13615a5c8b59f21769987c9f61472ee4f8a61f25797a0e6444a71954c40113e4bd1aa80852456873136204bd0573e4b08d511e32c5f8b918442c5388734424e2ec65a22204539311a25980444642ba4a5e8651c62222ecaa93523ace8a71022ccb08d53b41aa5f88f1961c48294927a4c48c8b315a4a8518cf13e4c4bc89311a508da17614c4491320a27c2cc5c91929c568679f62543550124a1f41f2859a22322ec689da28413e449c242829497a2251c9d8f31de44c829010bb843aa615c14c8c87338cbe8bb24e1463091b444a68892264dd1113e554a79a91764049591328626c528ed29a4eca39b51e65f4409372a67097a2549e8d52f20e1494d10d505738488a6a4c44f4116478479465e888aa61946a898976236899050d54d4408cf08111e1c4bf26e262689f21122cc2ece12843e44bc3f91929c23e3992727651c8c94d24a4cc4d8cf17a59c518bd8a1146534e3444598d12e55d))))
(br 180
(br 96
(k 9 24 0x4144f50113144444d190ef38c524ed13e18621d250a49da8e89b8b3a9231a989252b23bc5c4aca5623e494ed2262928e827cad112564508954d44753d0550554c4348ed24a44456888932474404894144443495923a4d45c9192dc2569a89a9111e44dd250794c453d9712513489898aaa1aa598565352228e8ef1593b44c5011a22162a6888ed5244053d1b4534929552222fc4c4d135a6142fd4922620a9e870a3a428aa8279de2f4828b91a25249e8d513a4ccf35bc2742f4264f30249326a8454643496123a134aa98d29a214828228499c224a354690e15e4c683697a13471a6216746c959252323cd4909b4f4415011352b2214a492527a7689a931344a9071a6a524838ed2864947792b0870a48aa1ad0b28e2dd110889da624d10aa97e29a9290a2221c29aa0a222414aa9e62c28982fd114042dcc4a7a14726a708a316e3cc31cbd4c527131076a7a2a9192ca1a492876a6a11e8882aa3a584155530c344c27cbf0c68ed0ba128ca11115498a0a31a4042f49135423a8c97208f17a3545c8ad154549c238c11698850a2213e5f879a321c2898aaa022cea48888873b41d4b31113bc6884d4d524e41c8d9132c22dc829312025c49527a4e8524e11594445350512b292bf9551524f423e4ac8d90b4fc9294927a9889294915208e8c9671e6a98989192541da54a3a12a0f24f9662221da829de38c851350e44a8754645e8c69594744c5610e15247d8c3135186b3885a562b64c5251da2ce4651309f2cc2fd5527a17a808989de16e6882c89f0ed2844ea220498d24e89ea3649427d5316531a5b4c293b28e554d5112475051b4bb)
(br 84
(k 9 31 0x778519f2a69592921969e8a128623a8385ba4a344475311312028282dd190e26a84650b38c3e4479c21f2a987693d10527a4acb717223aaa8d51e6494405311322e26889eab2224414448391264749893d524292988d510e2dca69612263e4b89531a24dcb392b1c647c529b52b23b4c69013848526a0a1a6a28eb0a6a899daa19552764dc799762fc3e52729e56c5850b06aa6e53ca715338c8f92b2e226a98898a0a1c2ac85d8e22ce44c469591c25c98d0cb0b741d3d0931322363cd1d2c23b48393d524688828bb08a4c5251052240bd46d3d33a54c3490715a385010ed05b8309329a94f05a634a489313eb096d3a25943cd710ed2f4208891651c459d311492864ccb594f1121044f89317a595a1010ac27c9592028c8da2620c721698a0a21c5f899a261f2b08709324f43891f1e627a808b909a9aa1044390114a5b51907cac227a8d9532161c4799f612a688a188ca26284ed0d51c22fc939590e23448f8f320a8387988ca169288d931132a493a17a2362f44f8ad4c4898b92a651ca181c24fac22dcaf9532ca6249e8bd20a42d3511324e59c3550b1ae4f4388852662f44f9053e44f50709ba367989890b4ac1f28990b14641495a9a25642c76ab21daa491f1314945343b56131a5c44e88916e0e3245252921465c44d4bf24a1e65b8c226a89834a62262ac9014655d)
(k 8 25 0x1112feac8cf29244c4450528e38c5c91f1191c4464471424f4465010bfa227688292a5549d852a621126a8384b38bf44444499256254768b29423444485fa020e14d5130e155426492a9226a5c8a48c726a82880a7a1721195ed611223443888533a444b880520253ca49f2308989252c2404564b3048a228289314a20a5b89a92544c344cb1252b4354678ed2fc26449a7a1c25c85c89920e57cad94f202414a493d2767c8e632259c6394328e3e4aa895226344768891424f44ecb295f1964f5490b740459d190a54c460c44555262708b909e9f24450713d20a79a4e1c214c20a3b49f0b2525b111949423cc314224c838ad0ad33c384a516e1c43844a8b33544d48c9124f4414b911911349c9e90516e7c82255920a2fc6a91312a4f45c9251423bc598f91a2428889252623545c8a11a2262708ed1f2c987c9131de4144a8b346cbb)))
(br 142
(k 0 0 0x0)
(br 174
(br 90
(br 140
(br 25
(k 8 23 0x384bc8564e15945259513f294495812e21c2a38c898614ab08a396e0995650111132c49497a3619e40471a8653c2c29795b31646c59c385594cc5b9f2322524f312b16150c564c72b63e4c18b099e53c5b8f311149cb885ba7e38ea3897aa62448f91b3b419e529654c449c5245e8c713e3bd3319e22c51cbb23e25e958979474fc4bd1b0ed38c4bd3115953c889011665e4538ef23e224718b913a2045b971564b08d724e25e5f91b54daf12528e8987c854cad971264ac96b116768cb09942c184498cf22670893a220d75252b1762f23b53f23e4c54d)
(k 9 32 0x1e6a4870b322f5c32ca2c23848db1a1025694717a3cd4914d3627c8210b26a4389892a61494441098b244595256bc1c654cb58811e6a69521dabc88912f29ab885f92f4c40995c4a95644dc85911604c186bd4d1122ec4e9333065651316b2c654cc191b0e349c9f897a5642c4bd7123e1e64bc5e8894943b431ce135a704388bd12f5c49512560444441a621c2ac91361c0c2978cb1765ac7991125610225e33c991e6a49812261329295907cac23cca916109d564711712241714bc998e31ac4a91324498ae60914448d9832262dc38a0212527ec894308098e4ac778bd44442c638d797a768888e1216519271432dc6444ad2f28e678a4830ac242c8d9c316e7c897ae215a5849513360c594bba621c246cb0897b7e54c938412e247c889671764c4c188353451c979433865e4f309595b1e6d78bf27e4389f89293150ca98b2a8e52449cf316709b50cb88cf4bc4bd2b61c5bc958c72862e43698b112274999812022ec6594f38661c61867a4a898c790b0995345b8cb1463cca99590e11e4565250e11da4884f93a1c242db118b4c4c08b90b09da42c2689d14d594f916144c5c4891434053775c063a1649c798e310ea48711526fcb19b511254c489834bcbc96531615324e46ced1f2a18b78ed5c446d3f12753c5d892849a8638c5b90b19646cc58a951c3cd810a496b3b47c8c331629c71ac22924fc8da0221698827d2f12f42c618bd19e4c4c1834ab22c2b686baa624e799134cd9b))
(br 137
(k 2 2 0x3b4ac92f)
(br 74
(k 5 14 0x3b252493821342144679470ad06121531099584448a6ab232c838f3)
(k 9 35 0x2945e899ac21f267835922594cc87124a2b42945917e988859a22c2bc885902624495491860e4348871323cc1e4f315928c428b725e044cc89119e48d2512f146345790d24ec7c8988d48c2a69811311f2b887c9a913451c51842a625647c89306b1654905909a1e48d8a52e248d890a913e5688d8979c62dc408bb10e0e4679532b251d8d0e326425e26ac22b251c718cf16e24c4087914a2649f953276134919a132a2f44c58d1f25844297e2c24e8b0aaa404e11123b40991dacc89d1c631c9b88528e286b098126634450d2b0f249c9885140448d592f2524404cb2fe33c8388125e3cc529254f433c17a3bc7984ea7a33d4905228410ea4a0254c3882024383b89e9e99113eb8897862166274618ef13e3cd5529a09e2aaa494627a6444f8428b3524bf1c1122664495530c2bc821ca39532f2768c32aa494938b719eb093225613e4c9c21c2638a489e96e3bcb386714e21ca394d18eac82f5532ca0ee9599111f60cb393317e5f44f95524ac083cc91624525311a210a13131ce114a4ac65871146724cc88b1662b442c910e1404384991473bc3bc9e9e6153564bd031d59284b095b1de49c568916240f35658d344aa84f4cf04e9335f49905a2365e84f9a211480a921532645e49120246c7089d3b4634ac88d9464ac564e12ca0a1564c709a244a9a9a3c84f8ed19e30c518f30d22de428b714a14a5089909914a3cc4ec8718e2dc9d0bf41c4ec50c4c93327ebea4625ea38a4ab61011e498ac209dade4c45989dac2a49072864fc6395907a03a1090225e584b7aaa2622669793b1de202a19471763b51b16f2462448d93b2ca122a1b1226633c4c5672765654d2a67ca221c20bbafe0e2cc9790ee5f44891f24e88897ac248c5699e1a4548ef26e53ca9892a8e0bb4454d1a25549d8228c325e798f908e0b417d4bca699e51c9d8889e63442382d1f2a48e30c2224b9))))
(br 84
(br 140
(k 7 19 0x4c447d35564994fcca89311b59446c9baa62364392542c2fcbd2921f25654d1652b23e45e9490ac9e646c5ea16535470f92242649a88925410e7c8a359c9a93256c4f84d2ca2243689990b2044892510b564a48bd1c64c52f0a316e808a39711022f4ac92713e4cc97a2611b40444cb70812b4798bf25e10210b4bcb309f28c1ccf317625e4989789d2a628cb714ab08a68f321654c852b217112aa68e249c166a68b094d31c5d895244ed)
(k 9 34 0xa38cb4d49989f31a224429f24dcc0870a4e534b292b17a1f21433e53526e4cc54d4d13522626a91b0229a8586b9052664ecb08a746c18c4ece149d010384b718e624569c92e22556113e24caa98d2b6594a68891c66049587ca6646cd515523666cd397b28e5ac6589f1c209f3e4fb1222556115a9a95b17a634b294d1121f471a5e13d21cb90f924e53ca1895246624828b093a79821c4c90116e2fc3553d0e12ec384b909a1f44a8275012863ec519531134cc4cd2f0cb09935d3d12f24c2dd1b0872e56112f13a2dc6391b1725684392327a54ce309d2364f45c8bb4140aaa5eb0901276604a994d3e4718a12361f44a8ad42c4cc4cd2f28e79a6a09a404798bf13622c40885132b88ef5e41c69a89a98e2646a8a531242d2509a8495051aa286479c62fc28e6392329e85881125176214a71322dc29c933844d4b910b1c6112428b2a0a24c5d9a112a264b88a26349e87110b275591591322cc5d9812f2144aa8b71012ce4bc918b93120b44a8b721663430999584ad8928a54143893d3442be70870a164ac598ad17a4bcb0871a464dc5c831d0b3444e93b1262054910b47c534978b08b29712fc294a30855649a8711f613e9288b0e12ed0b0e148c2ecbd1aa11629c7d8f3176564931661465b8709552ca4fc358711e648c528b717a22ca194f29a2469992717614e5f9f22164049509f29a4945185e88114a29aac8b342c42d353821ac7d8709267191f1230529aa9796517a1f2a19332369e85287093a4f4d14c444c0bd6649b8c726657ca3935312286959274f45689d94d44c4ea0216e9789797e04e84996e2ed35116535610f211426889122294478712e27c846d814143855911b3cc3845b9a2312204689592141b4d5097a6a2dc4294d15a3cc5f8d11c213e4047994748c8284ea3e49cacaf2524ed))
(br 48
(k 9 28 0x149166cc9790911c214e294799270ee1665b92f19e0b72cd0b2ca3846593212f3844898e88880b5217e405310d5284524950a7292084b88e11762cc388a53444bc30c539aa286519021c435c931432cc5ba6248c048871233b4a795313351c28c5b8bf40435a6a88f16e1c44293308f1e4bb0a394f2ce9a85f9476b5270a317eb8842cbf133264a39011da2ec70a9220e20450ac214a888f348c42848ca735457cb30c331c2fcb729224629c5985196e4c84c8d61764c435cbf1662165b89b06613235897ba63988892f4cc0b75c54327641ca49331ae3cd6526e15f4c47990149c4c54f4f448c28441859946345351c21c4b8a2612330c6792f16e2fc2c9332921c4488e12e2829f2048b325e4988c71aa28468a224143ca4a09da7a9a8851c647cad9b124a4ccbe86912233c5699104ca6a798e12e4146708d12e23b45296b19664456955236494a491211b0b7444990f92221cccf14959422d790b710426a4cb222224d4e11354ac53d710cf4942fcf30f328e7785d96b21646c4494729e3bc3e4f30b74942229a8928f9265671c2c185f83e4bf25ea194f4c415a7092a1da46c658e144d19)
(br 72
(k 8 33 0xb58bf19ea494f1f651cf949cd889322619e3991b1e60cf44449a7a2325287994207ab88b298e3222cc8f0e255419e5f8a70e63cc50a6207309f49c5288f0e246511172b08264bf172928888b94140a733c47879226414a39333e4518990989333e53d2562547d87d2aa584928a11126a8638d52b40a7444f928646c838a115a1cc5989310e1f50109a9f2688939193b4224cb04d4c729c8c8993842622943c8530ea1a4b08290821f4959133546584f8e21968c8ed2aa494448a11a22267086b12a4145c87ca922b4bb)
(k 9 33 0x850bf4c4812365c4f91320b21864ca221a43586b8e232c5b8ad1110a25c82ca4a186102989420cf4d44189f0d265cb38991a28989505090a8089e9120f94d4e10990b9385191110ed14e2ccf90a71ac2fcb7202102448ad17216e928a10b09f2898829ae26a1a4e10679322e5190e12324a8e6262464384a10e12e4688bf2ec30c5b8bb33a2e44797113d3444d525142524658ad20222670870889102828524e1142344950889f2554929311c26a85249e94f2864d4838d726e20442ce119e398bf2641320f40f40f4bf4d4349f253cac97114216e708410b20411c2889722b42fc7111209f264598bf14216444a021326889e90129e444ad94349c2cc568b9099415491355541cca48290e2224344771729284bd610e14444797124a40438a3224e4f43449397e5f4928d5082988654e124e3ccb893d2b2414508d1159354950644381b5612623cc769052222b4a79550b2464a492508b2e427cd110e2942d82261d53d204768ef20a05f8ea29c769f2294ac8cb12a194269014d44f4d129e554a48ad24a1043445907c8ea344b91252243d0688321f44385b1c24c946cc85f4632be54c9d9471e67c87530c498a51c641c4a91327a12f27cb32aa1b3444aa93d2643b4bf0bf404264d509941434261a4a14a166264678f30fa18c4a9010c323ca70bf1c43cc771aa14e838d71cc30c890f310a33c768d52842947d8510da4d4598d12e43e49891b2aa4d48390114a172554c720a354e10c71666583e41f49923e5551111e2144490114219e989130e226a9e87ca0e4143b498a862568c86797226228ce10e132c1f2b08e110e294d510549479a4e1e62867c8829de2cc8d83f1a2584aa95b2ce14a5f9130cf2b69e879a0e3ec295250e135c344cb0a51c41d45312a2b27693510117e384d52ec35480819e34a4e4c8b92b479)))))
(k 0 0 0x0))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000004004050000000000000000000000001, 0x12d1049000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000204004000000000000000000000000001, 0x10c9249040000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000008004004200000000000000000000000001, 0x12c9249040000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, true), (124, false), (100, true), (129, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, false), (102, false), (123, false), (117, false), (129, false), (105, true), (135, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1.result
