import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000000005004400000000000000000000000001, 0x120c0018000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000005004000000000000000000000000001, 0xc0018400000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000010003004800000000000000000000000001, 0xd4418400000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000400003004000000000000000000000000001, 0x100d4418400000000000000000000000000) :=
  ⟨(br 139
(br 132
(br 123
(k 8 27 0x11e14a579568991f2dc67ca908991e198b192d53c534a291a106338632ec47c578c729e62c89ad612d07d48d130fe4c49793618ead845a962261065d9474ac0ce478632fa2464d87f23e176b5ada16348d5f11349c26ccf0bb0a944c7709d20431c958be1362dcbf01852d2fc6395728a1525d94323e4bc91a0615620c9d84b25648c938cf4cc2eca70bb05f2bca186313225c18cab0fa0fe25cb692d0fa18450c9d1562648305da465385dabe4cc5fc9b0a1976958478a193620c114a914e63848a4e1dcdb)
(k 9 30 0x968529550ab20e1769b91f1164acb592d31c9188144c5984bace0a0986465014bc4cc9d08b0c74044e9192fc1865ad031522042fcbb5242ecb715f52c49c9995311a26c41cc315e2cca59472464ac5b99e4c42dc91880a061562cd330ba33c49d2f1124ac6388098620643815b28e3a88d59c2e92a644448691822cc5484b1372564391f19e30c5597d2ecd710716e22c5d89728e274b388713252c2ed1b19e2f446cbf16648d2918d2ea52c4c9712ae2049991b1864649497d0814bc678bf14a538a288b28e48c8d95529a1ae808919768782a5471132942591f15f2f4a58b318e30c0ee52a5e2be4082ed652324a45d09d2ca6841fd1f2522644088b18e224558b318652d6d04092f4cc949360894a44e8771362ccb714b28e5949f94926e48c5d93126628e8d90729c46431ca71661663f89b16e30d753ac29c2ec618754cc2ed4318e15481152254a486133212ab09912fa5a5312ea57417699a8a2aa515892e213a2dc59a825342ca54a3212a1064ea5a4bc51c5da561121122ec619311a24e86b8e24ac114830ca1244585d0ea1f4a6a5212a2a429c811a217644895a4e29a8c94a1654a43892d28a2a48c9912de2249906926619c57853c6951c5f8b30b229e4089b256254464750c2264bd0468a92862945258d2ec2a48928222c9785d93a262a692d0be48829ea18bf2ec2ec890be49c9592f4ec55c1855d2aa2a455d290ea29cd59950b74c42dd5f1312be50d6b0714b45ad191192621065392d5d457c5d97f2323b8998914bd1f13a1a44b8731065b92b2661f49495517e13a529490af2445588d29a14a68855a8a2664ac5794e08d2756d0b726c344344890921b43a88d28a618a28ab1361865793208e59855d2f27e4a49994529229c1a84b136534b698e28626c538470aa2dca488d149344bd04591226519404db))
(br 140
(k 9 30 0x4585294536c2949916627e06936c3986d97e21c4fc9b2be29497246588979561628984fc36d4b37a2cc89a0249c909570925787d24e4bc318611066d8890962ac3689f16630c4388997e2a83a88921436c30c5d91e20c5588713627c5286d92a2244588516e47c988ce0db0552eca2a021b4d70b694d296594a292736c988619ae2ccc70db1122f4a49710b22544f880a7e2c42ec7508f226b78999320e25784794e56c8f87f21e56819e5d94b16219e59a1e1628093a2662dceb09486715e898a38861766383f052274598a72b62644b93123e132999520bf10ee49210ba2545891f13617143cb31b64082ed0110e10e618c715656c4a91f28e44cc102ca5296829cc712e2cc618a5132204608a913a55c969312763acad91f5d444c638bf0cf10131c26cbb2662b64e89faae25d432da18e2fd8315b0c319e664b58bd05cc98a9156598678d709b5cc4080ba6625c4f8ab1d62026d8c35941060ba8e0be05d1f25a1862ec60d451025acab893a46246678405273045b49d07f19eba88097e28a998be8b148428e5da5a2d68f92523c50c9b87708f35c35c5d99e31c4d867b0627496880aea28e6088097e2865981d54347c2ecb692d4cc2ed2509d176ab86b8bb27c33c4589b04b2ed5b16711e7589d93317617e6798614333c4d5010cf4ccad91f13e30433cc71d614a6185d89f18e13a678c335c2944f936bf87e15b59c2c51f2025d49984b15a2a45785898218c4d94b18e4dc47cdb0db19e26c6388b13252c609ae2d231c8713723ea386d847a6e6186bd4713a2c4598eb44c6740c2264e8bd1453046d96f15e1b64a45b8c3292585471ae4c45389719e47cef)
(br 148
(br 123
(k 9 28 0x2465044f85885597e579491a22f42ca5b9522ae9589092310e1fc958a950ca2a8a53ca092d13e2943e95526216d23d1f2925ac2352b11f54c48ca712357c48d3509b15ea185788f07e5c52104195e8d8a1a7e14a5f9762362fc5b94525c26c4aca79470fa20d1323e2ec52c8f08354c5f8a70c212c3195f26a6384e8568ab31d3309197628a4b4a592716e17c8b13e3bc5f99e0c72b420ca917a2c44e84199e28a398a294d2f65d8a385ba8a2c427cbd2be2a439a2628a5382f84f94a4d88f95628a50d2312313252c688a96344d52d17f49c13d1b0b74bcfb0bb14a3ec4b86395e3bc2eca711d0a955420d4729a51425d011432bc3984395a28a5d9412dc15e5087d10a25c7507311e22c1fcc711b20cab0bb07520c9d0a914a19c8092b1361d45794513a6885546349c16ea19271de47c538fb2565889903fa8622c8f8ab15a136b983b11e2ec5397a2862ec779632926ac9589b1f649d2304d92e2944c88513a2ac958d14ccdb)
(k 9 32 0x16e2ec13a5b8a794e47c418832eca39372be4bc568b49ae2d2578990832f48f97f05d2cc17d3350c2ddab0b32665f8578a489613a6893617e1665ea9616eca9b62ae0c29f8bd16627c5586d26659c2e94b136485231450bd26c31a5616714e2be5f899a6a35c46cb72464dc5d85b95e4acdb11b22c25d45135136a59862daa984391a49c09fad2214a395f1864dc978a523e4849997f1ae2bc4da864ac57ca1a96256ca9b654c5992717e344c70a292d31c4e83acb72a4b38af1321143e83f97e17e5e8d11662968f850a021622a4ab8bf11a2944e9762c651d430b724e504468a91362748e8b11572ec2ed2d13e9086d98314b1553ac9d16615c8f87f2de14a938d117a7784e89689d36cb384e9de9984589695e2ac9595b0ef4cc36d472a62344f92329661a262466786b8ab8cf9911ae5da461ae618ef0bb15e35c4587f2fc9f82a45e8c348430cbf46c46c5490e1ae33d2b11b266c184d92e2666385b8ab4bc5eca18479762643f8a910e2fc618b113a2bca392344c2d29096529225a9b841a7e292a995712d514484d72562428d877a5e4cc60c2dd734d44dc2dd9f30ceb41c07f21cbd9764fc938eb2964bc4fcbd0bb30c49ca59a21762c4b312d31c514c196d17a26c3a85697b2de15c4f87d31e5d85ba962cc52ca524e2c44e8a69d64bc61a262be4949a9492da2145985d2ce41ca189d14e4fc9391b1ae91811ea59270fa21c2b87f27e1a4388a531c8f85595216e4e92f1662c45e92d36c2869f94b33cfb))
(br 164
(k 9 29 0x11e5d8c6b12174f714e594408a3a7e1365f86252328a5acc78812c4a58589ae2cc5ac918a912e1f64f8af1563045f94b18e205031864bc11a7b8a298e26cdb15f5bc7592707d9032c44f8a71564bc468c318e122688af0b267860ca592f18eafa0e0f752c6d8b314346cef0818d249c35ca188718e30c55a8a2344f9550aa1b41a46193a1ee17e6b8ee1ee538548b113a114688090320a46186a0bb274618bd11a27c688911f44ccb30c72ae514a58db1a22f4598811864bcfb04a8d21544f88b11a2043e9553021241e89d0da2fcb38c324ea38514b1102678458154bb12e3ec1f4db2c47587b98e28a6883e982176a189986d2a42a5550bb274174c32242046d8b10552242a4d11662bc4e8c30f7162a5895a5e122678c49ad332694618c71662bc5e88d174248bf0e413a5f84e9760e47d84d09d2343dca91070fa578b31862f4274810f7514594d44d42065d8eb1065d46d8c717ea38c313518c4d89a99e28e9389585d9f63125486788f2aaab853abe2b440cd110249c2c4db17e31cf717f13636ca998d1076547ba6611249ca38ea182274ef4b42ec5f92d0bb57cf71432b4aa87d15b504939620752c45d95e2cc638c31d627c51cd70db29c12351cb128231c6188d41c655c90a95f418640c2a4f71a49d0f73062c841ade28633c5392d1629987b87b9627785981b4bb274d148424636cb58b2a8e30427d351d12bc3f9762f49786d94731c4d4bf16630c51cd70953ac7781a44a93a678638cf2363ac908b317e4085fa6698849c1ae93a4650c5f8249b61b652c7b98f136af84e91a0892c4228c717e1d43688511a1c8b30c730c286249a2a096b0bb286274690819762fc4188d18e4c4a18b318641c6792705513a2ec999ae162245994d440c988589ae2ac838c313660835c7b93130e9a9652ea5f4d2943136234258391a2574c68c315aa286d9891435744694548501)
(br 180
(k 9 41 0x8909b56cb097d18319e7d99f3221c4558c1967156ae8b71a230487845aca1b4418c72242ad4b25630c5996f1de0cf224494d42c226caa97651cbf09f9766d8494a3a0636caa8fb0da2443a8c110a4c82dc8799e1f6a394f2aa21c5f94e2ce2fd330224b10da9a89994e36cd296129a214c695216e899750db15559ca791317e142589751555844ad911335346458d0e233c26a67a4a8e85f8db29a5d48991d1642862dc6389b15630c758ef2da36c893822fcb797f24e4cca793725644cce94d10322636d2510a2daba96150435c3ed471b656c588618fb1de679132825d49d0ef04186399ea5843b221625f833d4b4cc2c4a90d71d65bd6713330d35089534ba91341c10759ca58a72d6694b0a6a134be99117e1842c5a113536c224fb1472cea69710b11b6534b0a821864fc7d8db266b79132ca5d54504a97636c548548db0e24e85d825a0e29c2e91d13e999711622664eccf0970712ec4688504d2a5031a2505211612e250c554a188d9432ba59cb795f13a58cab96e5f457561122164579b6234b294d06da66a0899861a422cc608af27e818a096b41c484a1a762eaa28286909414ed891414ac40c4e98920e31c608912ca5149d97e23a50d6d06baaa4ac588592ca514a0a4e0894eccf04e9ae87a0202dc9736c938ab0bb26c5985fb6a30c36c3a84e96e114484c30b7284595893321425e8489563885b97b4746084a9524d46903f9b635c0b7404952ec578ad1821341c9d114a3449a8591241862ed4329e164558bf1662c6959532b633c9d9b53a24d4c71213ac2fcef067aea49c8d9f650531)
(br 153
(k 6 20 0x52a82474a98a197e2069792315d5ac3a91b29a4b4508691328192329a594508cf20e3dc41c691766343a85da5ab08b0a1e202898429024c42e921)
(br 103
(k 7 25 0x35c52a6a15693a061cc508a717a2bca281fd352c415638a76234968ef2562829189b16611a3dcfb08525420611c2dc589ae47cb721e174b288d2ae514a58c712a7d88f1711f450827cfb20422c6d13226a3ec8194b1566887d94ec4816e174a6b127d901474978c322498921)
(br 196
(k 9 37 0x13512725a15540c839431ae9a94712d44c7787b9362028d97e2144b440d3530455c8996643c2fc35d014747d8b0896a3e7582566d8a74043a91310a4b4c33dc8f92d1021fca391330a2348e9551b654ca58ad2be26c5542c5352dc638aaaea15d4d5430ea9f6234af91311e26ca98ef1d62645691f18e4b440a4a2bac685d8408ab18e7b95311a2648e8ad10a6354d11d3441b14d4f728e4948989915a3043689510a5d44d52b6d417656d3516e4e84d49d15a31c2543a87d244458991032c4608a59d61064088f13616e7783f94b35c2dcdb14b206ad85da4a10722c4c8da2ea55cd10f749d4111313547d6506d8a59f643cc9a6a1ee9694e0fb14e204838ef2eaa391330c1eea085ba862142b4c72ca26a8e97513534450d4d27630413e6b94b1562dc478a713644c639535c48d87b94123a959074048904a97625c1eeda95b0da5742b45b8991662f45f8af4043dc570bb24e2f41e8810aa588449d61342c5810b14b43ac638c317e2f4688bb1d54112d49431d6521e29cc686912423e48d3518e2fc4d8b318635c7588fa063ec29a44b421128385ba2650c23e2c571494aa844ab60c322426b1a286b296151490931040d212ec959752961768386d9753ec36c9092d44c5851d08189691d2249284eb1ab88818fe0e4b69b534228ab2a3e13a988224b29b651c579232c22625588b21e2745691325627c489030830832ca7d8b29b61f69898e13a90850c92ac22c296829c9d484a691d0b74c41348d08f11a1c89a92211a23e4391211a5349f2ec50c6d9360ab2dc419de2ca5e9ee1ee0820a244a5a534a284d147494ad881052274aa8bd2c4a9)
(k 8 30 0x7b8a19551252867d8b125e35cb58dea0654c4297508352d7131a6841ee22c5d94324a448394741a5231754ac475270bf2749a91f1a22f4979231364acae8db3dc2866d842a065ac36c979675848389aa462968f92b1ee808b18f76842048f8ea20625e47cdb1522cc4d8ef1f61d495aaa20230d1d12526a7588f8ad2243dc4d50129c4943ec6da6a938a096224ac69321521252a45fa6a5bcb295523a5d46885ea8254c4d5611d6112ad88f9622829189a8bf405811270a94747593f26aa683dc494995c51b050c2242a5654d4b789f2e64aca69f6474a99ee49c579231ae40c599010ba30c5f92f1de3ad0f08d97e47c2e27b93f29a0e46b83715e2ec494c71222c4a91d69687b84697698921)))))))))
(br 145
(br 128
(br 123
(k 8 26 0x959a66989b27caf8830d327e2c50309f2ac979570e250c528af23643c4892111a22c568db07707d0a6304349290e212645861093264d30db50c1d4af09a136588a709315e9a97a08b43ca68a1a7e2868f86ba521465881f97a212126688b10ceaf84681f8c6538579560fa29c1dd5d2d6504848b10e24a44585f27c1c48f15d16342423d3f27250c909a60fa18ca18d721255c22c8f1464d9760ab142254908610a628c4589f1b66985f13a2bc2bca71ae0a72f5351fc57c698af2864c4949211a20ea458b149c4a4579092f2214418818ad93e688489462241f4a50af2ac254d70d1264282a192726e2acae98b0be59c6bae61462aca113513649c4a4552425885588d51c26c509210fe28c5597934c9899e0a736c9f8bd0a728c144948c226287894af213122c4aa4210a1642869c97d27a6042a9124a4d11650db504388c12522b45e931424b7)
(k 9 32 0x46cd710a2844f8848a728c558878af2cc5694113230c4789b13509921e4645d92135ccb0b7176176aba2625ea4843d6d2861669a89b28e9584e47721e4cc538849222ec8d92916e524bd1590a2264388550ab2ec4d49111e2428989b3442824d4db2520e2b691f21e4649d0af24235cbd8852ba4fc3686b94647c2428991f136524bb26a4249987f19e9b815d2f50927e2cc9e86d2964ac61838a428993334c50c5785f0b329c2bd5b10f51c2bd2b1351dc238710fe30ca791926e2744d88f1a60909a69b8a32a64ac688b31968989f22c43c9a89caa64849491929246d2706197613325452c948af24e4cca115a1b4428479326984c99615e4f83893a07d4a4411220b227d4912b224bc81649d1132ecd11752ba8483f9351864844ea5e09917a3e8a12862dc4a91b0cb484bc9532c42bc909ae83824c51a6a154a389b15622c898bd11357434cb726246c958c31a2608234bb0ee304558878fa162254519412f651caf08f62452457a6a464212578691825e4a69492be4d44c9a625e9f834d2114651c998c121e93823d591365085896620e8f8a332cb9959292214449792b62c45788e8a31f4bd8578ee464498a525634c49ca1057a4e34cb31061664bc58a3e16661844a6a21224e598c3196ab851846aae464848d11865d85e86194212a4c9491622ba3e90910947cbca0e6786989f23e4bd370a395e2ecdb1270992c45094111a2943049f1190c25d98514927a65838941176304590a48b26184a8da0b157d5d09d14b3045795d176504308c30c34f42bc659b61b62f8609429a88c87148426a8c9490d214c4e89b266424608cb18646cb335d03))
(br 129
(br 123
(k 8 28 0xb11a617c3b93911e214c489d1125e4a492512b2c623c9c91b2bc1b4a393923a3ecab933106608928608ae9469a9272f257c8491b1f6234d70b115e2844e8bd312524448930af4244593628cd706e1249f94d27a102998ab2e646c7794723a55c5885f1221fc458af2a42bc93a5a2d61a43ea421ae528609a215e6d84d9632ee22c2c45295712a2a49f27620c4686108e2124dcaf09f4fc15e26c632ae28c41ab615e28e4f8a33129589c90915e23c7d09f936ce88395714624c2f88f35c42454a3e0af57ccf09314623e9288d0c21545582a93e27ece91b15e22d3510924a28e8388399e184b59a65d88f93f1de1fc578db13e1444091d1321769c9212922c4ad)
(k 9 30 0x4c83184d549232484d725643cb10af30c2c55b1262841ae65a0e10627a13624cb127e2bc3a9ae56cc107d86da665acb10b14942f88b25e1628390f1426549d89d9864f8519212941862c4ca94d2766b8a111a20c488770c622c578932b414732c7d9625585053311930cac9211161ae8792b1222b4484af23a51c9c9de0d732c9e8c32cc20e3bd332f432c8390f1866882bd2b34c1b64795f2ee69c35da312622c30c9b1a71dc36d5723c5794d14a2c42387737605c5488b1065649e94f1a619d4707546c9583191b18634d5b09e90f2bccb07d0c24949988928e0c6848c341c1a6479561574849f16612d41c618a913d4d4c18bd1565644949f2b67d88788f2b21d43b91923626c3f8adaae5197615e17a77834cbd23c9b869b1215e928fb1b62124e4bb2d61de5985daae2126883366992523d070eb43c24c5894124a2844647535d1f1270579422e8a597a292908fb0d323c484b309917a658579ae196ab8598d1274174bb13d13a1f49984504a3ec4885d8af5245953914a17a308998fb224688579324a83bc6727a1ae4685709949c3f82d86e18c4785994223a6889511929456c95a121192cc309832f25d48e92b1124bcab95b32c43d650892ae5d8910529ae49c4192f102968b38831de4745d9560ce5648c9670ae2ad1f0599de4583392b23e4849e97a25a49c1f4d7186594af28c524518ab29a1dc464bb30e4bca28c3a6a43c5e51d2c622c43caf13541c5252714551c4d53d0a2912a081a54924414224a5a08f1a5212c4cf))
(br 131
(k 9 25 0x2dc618778a5a6a30cba95d524568c19766246892b1490ba2544d4b13422fae494d1495e4b289951425633c6b89f4d41fcef2f21ae99a82256ac85d8176aca6a7b89aa6626c898c355c4d4af8ef46c2ad2708f8cf17615226ab22c42e8610cf11e47c5b9b524a56c998d12243449aac228e9784c8911de4ccb0a7a1760549766893d564cc8d71622b5790b7256174588891ae34a5632c3dcaf11e50caf8d324e20449ccf08134457cc125e1f635ca7927282204658cf4f43ec6985499635c959430aa33d471431d4778c352430c5d8d144d2d059256524bd07b9612ce52cc492f0fa104508910ba2ce6586116235c7791b1129aa1e0d22044ccf7292294bc8ad27a1a256c5253d266548610a929c2ec6596216e7781c4591435246899e13a344c30a91860612dc6915a4d4a10a48b24ccbc89e9762f5990a935d2107d844976588698cf0a919e5d89e9961f52111b1a6a98588c30af2ecad05489f2f22c4418931421f477a42898908af1672ecd1054a426b82c4d714e33c6881fcd727c778d34d44849e8ef4ac2a4a094d12d51c27d351de2bca989695a5942249a8851de27d450bb2c428a5ea56242b1856a4e0da8d85d8549a25044c91b15a54c42aae4cc2f47f0af1526b9ee948b08679a20d32eca5a9212a5244e8894ac15624cb798923e4b49516e55c8d92718633c929f62566b867a9a0bb15e27c67a9235c3ecac8a51326d4d08d74acc08a2b1229233c69a5a28a494a19a228a4b43f96e7b8ae88f8af4ac5289f16e49ca99572666d44ea820f725a4acbb18625669a261453dca98b72ae30c658d74a509)
(br 132
(k 9 30 0xeb14632c5e95b1a224a35c8c89b28a50c3f9492de4fc9b85d1964ccc197622c8d8b30a749c2cd130b32562f48f94743c61827e8f8a31a24644589b2864dc318cb1867595e1a24fc4fceb2dc1f68f8eb4a444c5d88996e6989d17647c3e8952666b88b11b2444fc8f1414e4b18aea56204528d1033a722dc9f1f626c4fd2711b2cc4c8bd15d0bd2dc2eca90c62042a4831222644589d15d2ac4d8b32c64ad1311f0912eca18b314626c539532924cc759632566985785ba8e4cd2f08d93a1dc5e88b1224e4539961f64a4c336c2da4945b92743ccf1330e61462a44087d0c24a836cb72742dca2a1e13e488498a321e538a3a4e1229c8ad88d1dc09f34447976274518a926c1a24f8a31525285489f14a4cc50c9134c3f81226d97643caf0fb152558478a316e6785ac6797634cb69434ac2a4136a18ea24c3f92710227cd705d93616e4f9270bb54c998ac94643ca48690fa1fc27c205492825aca58bb3126b8ab256256224d30752bcc113f1a64c8514bb2925683055d08f22647c4f9a62bc9c8a28a713e2ac6daea15e548679a149c5b99d2da1321d5410996d42a44c8fb0fb5844090f1a62c2c88cf5940b2e08a2b22345292f4f7)
(br 103
(k 7 26 0x12b2ba54c9f851a6a16e9d8579162f2c4859a4a30c56461a4224c26446996166288658e223e2645985124e294538b73124949d071077274518b32f235c308a5312684bb0318b728c528a728a494c49022c42744c8d22561ae5d91214a2f45e4a310229c4c8b12450f252524698ef)
(k 9 31 0xa393557c9e89a9ae4a42dd4f0d71fc1fc8b17a0c69f8b3045ab24849c8778c13dc309650962bc3e91f1212f428cd10ae06150cb71ae7b87f0631dc2b88f07b96e9e94f0d72b64ad251660c65e8598960fa49853a3e5d86093924a23c3f8571022b4a291f17a4c82dc499524eca687d162264cb0b71ae3bc890cb14e2f42e92f1621f4c48bb24a484448993ac0892ec5893147ca695b1062647788f87712b1d6779462cc978cb27c14e4e4eb28655ca691f24a4bc5891b1322244ecf751d0f135053ab22249c813e5397646d5f0b35349d8991592d63dcbd0b11d651ccb0ef23e5654f0a73450f2828e85187794e1249f869112484c496526e56c97949252618d31b627a1a624a6d8ab16628c7595f17a2a44e5590af4a44fcb147c618cb12623e9785893a1d6a5823ec69632725743b9b652c60d3f14615c4d88b12623e7595b27a30c65a5a12928e6da4e4ac3449392948424a5d92143c51c4e8b11470d32245b8a39264844e9270b72c5290af4ac5650f1471a22765b921474ef11f03e8d12ecb288b0a65ac5193e125282688a92dc27d2913f21e47cbd09ca4a478698931a21525d86912a1dc9c8948c290850c5b8e234c8e98912a20450891182ce8b587d97a5684f8b72c424c6085b89b28c9587d17a778548671764e4a992b12224a4f9272ae112b78a10a62c45745498257c2a51f1f6558609452642f454890aba3ec778fe30e2f45094b0a3868936908bb0fe5b8ab16223a3e868a4a1a295899099304af3dd130af1de56cb58991861212c4b597a304758bb13a4e469a320bb1264c428cbd28e8793724e52c4e52f11e50458860ab247c4d94910f3dc4f9291a22ac43ccb1863ac698db24246533))))))
(br 151
(br 132
(k 9 27 0x2662667d9431821b6698af16e196838929a212729d2d09d20e898a198e1f69587d87d9ae1b649d130894cc41cbf0db28c29a4498e0ad224939a6049a0ea2a561f64ac6d95b14a49c5f8d129c262b2a369493e44c4b8990ea2ac5795d1462526d8d71f65244a51b0af4ac4a89497a244568c13ac494938c740c24c4cca746456431c8f08f1464985591a0fe24c5314717c57c578ee13b31c87095a06a195108d9265f863a3213b34cb70b717a2acfb1032742fca712b35c51c448558bd4e44c85b9a21c446c5f0c727c2a44f9f61a22247d0af2362dca18c72fc28c578bd29c2449d0c74ac2644e9ae6da3e0bd3ec6ba1e2ca2ea4d8ba865ace938baab25e446881a8604f5d54d1134e431d4926211331d452562622351f2a218e8c8a70be9a11325c4949b6534a8a3620e47c538bf12649c9d88d23632c5e8a32dc31cc110735c8789d40440c56c55a4a4c430d0f25629c4c48d1262565e84ea5215e4ad1f0c32566384e9f613a4d8b710309e1747d9a61590fe4f869a3e49c9f90f14a17a4093211a14a8785e93149c5b8d328c32cbca3235ccf58c569372b655c34d5d2662527d92d28e35c678c10db40c2f21dc478af36c819652b64c46b95325a26d390d732cb083ed53262a683ed654fc1464a4a688128634ca396136c9f9031ae32d512fa5242d62629c99628636cbd10251c568bd96e54c36c4a9ae2a640cc149c31c5e89fa52344488c12925f545129262514a489b15e5f4a88cf19695831c31d3b40ca194b27e36cc69470c74ac36cd713227436caf24e15e679510db2dc2dca89f619e6882ac93ad61324aca887f276204db1a233c5b99692818ccb17a35c24cc726627c9b95b15e21c958cf43cf7)
(br 131
(k 9 38 0x4846585d17e5d4588cf0b244c8f9652024f4a0896834d654d4c68a39010cf30c5784e9a20b29985097a20521135304588345212a41a69092b26a344bc88f17a256558c306943c4f94e1a64d4fb075a1e5bca596310a156ae92d32a584be98d1de4c88092b4f434d1356421e21e7d8cf2029a92d29e4ecba96329672490b2226aa69270d30d24aca093319e44c4e8911ee304c994f2b634c758ab28247d3515559c95963226654428ad2645657d0fb2dc564b1081a6a21eac8c72262f53d13312b4f4529272265958d0592824fd7503ed5943d5d0ad24e96843d5919649cba98d32a44c5e8d12fa2c4a9067a5aa68a69015e59903dd0f5649587ba4218448460a024ec5055f121584264cf29a44c9e9275140a526a3bc5484fa8eb091f2642e8b71022c490a4a1562c430492af2254ae92b21e6448912554412532cbfa662f6908589d6266318870bf96b4cc7793b5cc2f24fa0613eaa84da86286498929a614e568539254ac2424e8eb18e5145e8ad30c2c434865a6a808494a92569ea921a631c8989d1513ac13ac89de2bc332898fb1ee5453306b9562f46586896e3ed2707ba8a58c58af20eb3bc9398d2c635ca391f15e9687595b2864f47d8bfaca58c664d3256404a392d1265653f09598d49458892a66a484389689d3ac5f88d15a15a698bd152524a28b113332c2b6a9b222f634d2b15b2664acab48529)
(br 129
(k 9 33 0x4d8fb12a1dcf71962b4608c33222bc5fa3a27425a4cd591323ec1d4bd0ad5d4aea3e0fa265350b0a3a3087ba4e1f615e4ea1e26649d6511f21e3448e9125143dc8784ca3e9288e83fa3e5544ea8e11f4b4939550924cc5c53550447d1b099ab247c1a4bd18e30c9286148423647d9128a4cca08a138251c929212c40c7344b289ea4a3ac7784d1a643c7d89d0cb2b4a90a93045f84e8fa5042fc9985fa3e32c878659ee4c8928c21a21b64b4a393218e9089b1d431c4748fab224847cd12823ec4c91b13a4cc27c9998243c8908909b264c31250994b4908489523dcb15e427c7b8ef236a885588d14b14b665350d14849d8fb17930cb0815c9929e4ac438f725a51ccb12b12430c448af34c564691b313d28628c69ab21329a8890d33ec5644d050ab2254388911621a4b093518c2c4a50d14851d10f5449399e286196266a19322868984cac60e6ab865a56286878afa8a19655d2116106193247d59282485350f726c1f49a8b10bd264a18c10bf26c690bd0af274508691544844c9350ad47c8d1352245e51b24e5450104e8f7484588cf1212aa958a3a825c44495127e5344893d2ca266545011f64d549059d3d2663dd1d11a2ce939650a14d4aa9491364ac9b88f13518e132698559de2b434c9a97a17a46a3e1654d54108f9de89836c4989b14227c5293523e7b8cf3ec1fcc30c32665c4d08694843ed0f11f11a43ca48c325611f1fd3508dabe43c958a334447cc70bf49c285210911546089b0cb1b65651340539)
(br 128
(k 8 26 0xe65095f1fd2914d4649ca36504bd85795716e35d3f054d3946c910d126c464c712927a998a6a9650c245450caa5290863a3a14631d2b08cae2a893536c15e6589f0d72446089d32a1dcc39192f22549991b22631d0f13b49c46c57c909964dc2f8c119e4ec518d7053a365b88f05b87736c9a8971822bca596326623c6b95b47c958999411a232ca693127a4d44c95325633c32c5f50c1126daa2090a666d87712a2649f95b13e304958cf16e544a09391a24d89a92149c2644f8c71a2879ee0aa9b6af8d715528a234938d70b230d212a24649a8c118e33d49)
(k 9 38 0x47c529de13249d292ac34d3b0c726c2dd1b0b715a51c4c9261de9593f0932f413a51cd30ee2fcab92528a146688812ba4fc5e91b30c7da262bc9885b94e54418cf70f728e55d352921526b89a93116e30c3ecd124a2fc5789f18e4accb11326a504ac88f12e27c928af23e2fc778b72c41a6664274c350cc7196344958ef224a995715e2ce5ec3ea4e58ca68b115531a30d1b4a4b0863ab213e9f88f8771624f440a5a2444fc4a4c724d1312e28ca493126a544538f736c1750c31293452d2c651cef0ef2f42ac912b21fc95a26544698a727e25c9389a9ee1f6608af0ef2fc3dc9e9962c451c8d8b136c4d4d72c28e84a428460912204528a395913e5b8a92562444a4cb09d2bc568bd0af16e58831d291a2498b592511f3451d44c988c32925449a9d61290c359c6991f2862ac548bd1965ec4a46d96127a5f455855a5a638ab9623ed13069a264a4eb0c717e9f877a4a5dc126898c6a52a3877a4e2b2ae95326a25c538d72921967ba660c89592a4a395b24c988ad2c21525841961dc468a114a5cc449431469a94510a56ca38550ce274fb2dc3dc9f2665449c86b9821965645ea5618f32cad9472665449c8b7236bc8d10b72bc2a418ca731c286659532a234460a4a2fc5646893930c32d130b124a1f45e89f1865449c84eab24744c9d6878594a69250994b49f8b391d4cc24d6127243d130a6a524e49a9751f431ceb2625445391f1ae8c815251d79332658bf18614eac9191d690812c5384fd1909f2647b88527213a2c9961c42fca5112284464b10a72dc0fe18c4b91932caf12b2763b89c89f162224989222426b85b8b113a7d88c98e8794925226c558d31de47ccf)))))
(br 142
(br 129
(br 103
(k 8 19 0x25c69147224489de1626245e8bf0b2106578b350c0972855917a344c48aa14d1a4a19a627a1a60b29eab2224a89753123f851d6949c55c528b13329a85f96934d752861562947f17114ac6852b1227ac08cc8e212228cd134a286368688891621b52d1690da9a8a090149c990a5a861329d8a1a66484938488ba4d4a8ac21f65888b24e6646589718e59c7b93d28630cbc8a12244ca4a1511a24584fc4b52c134ab11228ebc8c30d32ec5449a9962f2878b3a761769988f95707e2cca50998fe30cfb06d31a3442aa4a14b6ccac9471962ec9a88918e3ed434e422c32e809326c45995b23e02ea9ecb8a528e3e8255512b2be99509915ebc8264454cc2cc930bf30c0ea4c9461262869a91231d19)
(k 9 28 0xbf2f6499433053329e1dcab85490e266a38af1335e42cc610bf1fc13ea399613e938a393336c4ccab2669d8cb2ce50ca98db01c9263e887156182a383e8822663f84a97114450d250c212438aa22a29c84f90f116494a78cb2c61962acfb22621c528ef1b6448d11a61de4f4c70499412f43bc5e4552862bc308a51a628e2acab8fe2b45e98e35c4c8ccaa61265f89c9660b3a723f9572aa2b4499b617a51c4a9952e221c558492a625d511992c42d699935132224b6a321f6494589472a434431c6d8a92f4598990c730443cbf17934c34c639f6aca3e22619c7794730c464224bc9892be2a28c8933224845f89aa7a26cd712218251c598bd26624c48a722324f83f91931c36d590d72bc2669f93d2a44645191327a2bc389861391525ac4593e554b38632a64f4a18931513ec6b8bf051a9e9d8c70a522661a1e0fe55827c68952282448b3aa234c1a23f86d1824d53913310e51cca9534651f09508e07e4996927a1d42b95909f4e41c4bd0d213e3184fa760d25f86895e12434c27d1f4644fcc356cbb0c724e26c598cb312654499790af50447d33093a325f86108934414732d2726414a4cc5f98931c458d21669d84391905da323e8992a6182a389998e176228578c20555aca3926132a088caf26b8a388930d010af2d623631cef24a4cc55d3f0a95e446c7f1f647c5fc8d9392265f89b15304198e18c528b13ec14cd706726cab8af15328e5d863946176b58aaa5617e45831cd71322a4bca764f849c9e8690fe294268b12b23044d9512fc5084898e18e548890cea6a2a4bb0bb22626c9592727653c3f89912e24c8d9f614f3ec19c7d2d646c45a8e0fa264779a65584cd350c083fa265acab1ae5545da8e13c1c88127e2fccb0299521524587709e5043083091228453cfb13331c3e832d331162bd5909a9128f89faa234c34c549761ae4cc9f36cf7))
(br 128
(k 8 38 0xaf36ca131c608bb1624ec518ab2a60e4528932f62ccb3957112286504b70db26ccca261a65395f12162431ccb2a219605d44c1a4a71965045d8bf12a2b44893134cab85ecdb2da57c4a8a11164d8afa364ec4fc4a51b2dca89ee16e34cb594347c4dc4f8a31262949996733232c6091b30c284af8d31362ec5f8951862cc9f9691962448d9515e4252a188b2a26142c8770da254598af26e57c6091f13e31c4d9ae1a6254cf1332569a89b9a224232d270db46412c5f8898932362fc538832f49a8ab0f72ce658bc91635c528c316634499)
(br 83
(k 7 31 0x5b8a39471f6439212dca796315e2422a8439622a63182a49ca7a18c8d9ae3445f8c70fb27c51c448fb30c2c69ea4e26a345510a9893186544eb24e264318c75ac28e75a3e2b64fcac82a4b73ecf715b23e8c85b8a328e25c4891f15e2fc9394f1a231c619de1de3dc7da6624a30c639531663ec5b99e879291a62ac958db)
(br 125
(k 8 33 0x3050f182294a39590d22b4b39762be7b8930d133cb70b72cc3dd6d0ad182a18711a626c31c7b95223e3dd2d0b89a2a8859cf72da2443489715a3ac658c31a62cc498a92ae50c9b8cf4ec5ec5d8cf4cc588878a90a9634a89752f451c999b61a24c843cc719eb485b868a1e8d851c03d57ca92dc2893b23e33c695890d14e4a88c343c224548b127c4c8878bb2a230c558b31b62f4d08da56496a6a17615331c4e51f04f5ec8912618e7b8991622265e86da662cca889719e948236588f74d4688c749c46ca995b2de57c2c939142264a38cf15a2ac618c12f24a44f8c735c2ad2b)
(k 9 35 0x1763dc678205530a18b14fccf2c61467b96b0d72a433d470cb46d330f72dc2dc2a4f726626448a4a1eea782c54f1269084a8bf1222f45989319e47ca58c70cf28c2989921c3dc225250b34cc2d9de16e4cc4c88715246cd112516e2768f88509924ceb0b31262d66586597e58c9b94f1de1964fcc98a92d6305330cf484638f727c28e8f9210af1765ba7e5d4348851025b4489370c61c4b48689524646989fade176b19210fa4b42fd1b13f24c4d8638d30912fd3336c1292ce2844da6e4fcdb16656c8b1291a6658990b6943116a385493336c3189b0ab34c8c9531372dcaf9d60c24943e98d19622c4c9620d12ec8fa1e0912bc5044e52931caf844a7e18e4585ac6d8731064eca995f15a5545192d47c750ad5a43452113f4942a53d2c61a287854a3627aa781293218e9984c9332cc18e4ec9f90f1221fc3e9472663ac6d9122cc5eaae0a31f42dd41132588d309913f51c4a4b12fcef0b71525548f9590fa0c6959832ce24c4ecef03e9de2569296d1262dcb389295228c8f95618e24c908458612dccb97b0ef2bc28c7d0611c42dcb11820931f4bd1412769585b9961462fd6d08715669ad627632c3bcab2642ac3fa6618e2fcaa97b1822dc4945193327e4ec0e57934c4989d8fa2ec9f0b70fa4d89484c851a525f9671961a4264a91121842ac9090e3045b855a4a2ed5f0518639564ec8d93f3bc2ecb709522c22ca954cf744c25c51887a3212e25887a6e23263867a665acad8ab13619e658949b62b495851d132664fcb19752b22fc908db17a2bc9586393325621c44cbd27a4643b8d716e33c932a24dcef1132ec6091b1a63acc3)))))
(br 148
(br 131
(br 67
(k 8 25 0xb72ae418a74d4568b124e26c3ec539254aca90539529083fa262424fc6992b3ac1525d95e28e658a393e16713e5d92b15a1a6908cb57c0a922cbb19627d3b0ab0e627c578ad12150cac85d126a489089f33c484678eb1a6a985689d11261830c9f2fc15a5b869a022645389f09f32c284751472c45f86999e0cf22c46cfb226424bb143226226a98eb1fc22654c7109934c3a82515e154308971012c4a4a8226a24c5089730cbd09d1092ec458af28654430ca124e3dc284b70eb2423dca90ab17a808a507f33c2f4bf34424c274b70ce2645285297e174a78891ee1d65887f13e2d25e84fa4e17e2a45795a33cef)
(br 123
(k 8 26 0x3ed4530e4f8ad1322144b95116249c3f85d9ae32c24d210cb46c13e5d8cb22c2f4af14e2426984e8c713e5446989924e5f86391308b2fc5893b26e5446baa61a631ca991b24e53c9284b14e7786393613e176638bf0c744ca885ec9f4ac27c2852b3bc4b83e94716246c23cbb0d72fc508992bc1fc57cc728e698548bd32cab04f97654c659451423ecd102b56b44c9f9532be58c9d8a28a94242754114e15249cfb0a928415a54a3602922c3a95f12e424a08a711a284bd0a0a4258951041952194478fb17a504a890114a29cd10d10833ec5455315e4f84993b1532acef2dc2ac928d32be2dc2dcfb1254ec9a85797a1f62ad530d350c2ad2709f3bccf)
(k 9 34 0x11a214498c324caf23e53c9baaa2ac3bd4713e49cc283ad553025fca39694d43f88f07133c4d820a8a1564591b0208cf284bd09d32c13aa189b26a1fc528692ec30c4e96e15630c4987113a1a46590a2025148d0b489f1c46195a13e32cb388d96e2ac969521862a44985e8e29e83bc6388b1ae1fd9f17a58c8d8190a72dca984d26e26c214cf0a12b42845692d1523ac5b9451c43ad4f2820af284c293716e2943f8cf3442b4cb0ac8e2266344a91261f4678a52ec4f4844483685b8ba2f424cad0934ec1a2639524dc14a9d9761124d85d87d57c46c5d9860a1174619a60c7284468c314a2bca38bb27657c68a020d330c9d0bb13b31c8f07d16e174cb13b11620c4787f2421dea99471862bc54d0108b34c4f44c30c990fb11625c2749089a87f2ec152af9362dc418ad14225c9f0eb23c51ca703e9962f4af0b7126a983489f15e3ac559ae15626cef0890fb22c4e8ef33cb10a38a39966889b11e13a3bcd304b52134c2e93b266494558972121865145b8ab12e494ef106568568921a63bcb285d0c226c510ab1a48f8a70930da4042acd12643bcb108333c32c6997603891b24e54ca193a688b11de9a8898389763bca28bd0cb25c4d93e13644c5589f1765284f9ae07124c568a731cbf)))
(br 128
(k 9 34 0x1552da4ecaf89d132136a191f2429e9672f66345595f1362ec4e985061aaa112459854dc569652da5045f855a6613a8485f9326d8428b7534588b31a232c2aa6b8688bd17e51cab8b32762ca9f93147ca488f87d2669086b9160d71fccb06b8d136d3d07f30ca689b46c22669a562341465b8d728e32c46c630d131c2bc638b714e4e4c2853852504ca94736c44d7b0bf14e4ed4b0874dc50d3307f266a485b8992ac29c9f17116e54c8d08d236958b6a7e26c47c639a626615e2c4568fe28c9b96b0aa11b554632562ec4d8a713e6545588d30a4ec29cb731214e69a42090a36a18594db4e49d9490a35b49585b1431b4604c70175134e4d31814dc50d7b28252c4d93f22c5b44eccb29a1a25b89908a1545e85e8da17a6985298e11256a127b831c34c8b3dc619412122cc998bf0a161450c991ae2c4a48d15141f4538bf1a22ac5b95f12e5549f93709ba3ea993129632c4593328e5353505096e4ec8d8bd14a2aa438ab2821a2b29692da28a638d72924fc599352ae9382653724e6780da6151b36c9f9471865aca495926e5344f92b18e55c6793528a49d19)
(br 132
(k 9 32 0x5386389f1266d87511610e578a30aa5443f86393618e6986391a1269986bb0632c6194b17a23e4c8b7052c4712e20cb72be1b6a98ab2721666987511a26451cd10d14ac35cbb15a1b621cbd11f1669d84e98617649a361a22e84ecb714306d14e1c4b695525a1a4c193b15a234a931c4fd271762f449ca30db24c146448c30fa32c5988b0cb2644984c9a615a5d8694e42654d14727e8d8a6ab27d82ce448a93ec18e51a3e2644e94b14e2bc9f8a3a5618e6ba6e2368f8a19f65497b2ae52c998a30bb17a758550c224c5988b15e26c3e875a6e30c23e5b88b0fa26c6188f09f15251c6898e28e4999930a0f44194a1d42a6448a513657c4789f1262f4ad0b72744c8cb09f28e31c548a311e2344c8bd15a93831c5495f0c21d46589b1322bc59ace49c28e568ab13628c658b31fc5e9a626e95a26132534cf09905927446c8b09d25c344a717627c5e8a318632c9b8cf15a31cbf0b295527611449855aae5acd28bb045294a90c20a42a897005e6d8a655ca92260c26389b2dc5787d0bb13e49c5787d1364dc9591326635c9d0a926613a4484518e6582299e15e4c94517e1472da5ac9894508a1d4468a731c4986114a264ad14511e1f6105910521d43e97a1b654c31c184ad4b42f45553431c2b49f1362dc3487d13a16e6d83111a49c0c4a50cb2a42b49587d15e2fca589b24e2344e871152898bd22c14a20cb72ae26c9b8a712e4cc4686d2562bc3ec5489b44c2a8750fa2ec1d44d88728e4e83a99611a678498a52fca28bd344f7)
(br 103
(k 0 0 0x0)
(br 107
(k 2 1 0xa921c7f)
(br 149
(k 7 25 0x7130c5e8bb1a22ac658a39a62aa34c779ee0af34d3704726c34c8d54c9d94714730c6891b0f7126518af0852a431d371d60e66d89d1625081de69a763ad7b09f10e63c588a91d60a93bcbd1b64dd8b13746451c4493b0ea2964e836a4a0c73bd4f1622ecb39371962366d8fa898899571962ec8d8b157c5989714e1a68f93f)
(br 153
(k 6 21 0x1529d8569b62ce448b10db2cc36ccb1463ec758638cb17a2fc909a61de36c63af60fb4dcbb0a3047484bd9992722ec658bd23661859cf71a22f44e8b116630c5d95f11e2fcab44ca98a72924d49f897)
(k 9 36 0x7b8a32dc938a716221c698eb2d230c5b4a189b23223cb59123ac4186533226c518cb29623c5796b17a4845889d23e5b8312b1919162a3a8a1d69695f23626eab8a992149c2dc9303f9a2286614aa854a9a2be4f863ada1a24392751c242639271465c44db365ec2ec2f47f10a5045284595e1f6a58b113a2a49385da42282ab8a094628649cb68ad1622f51b0a19263eaa61473452515318e2f4548cb18c34426c56a4254c2b45f0ce47c4f863b361969b8a38b646c5195f5ac31c5b8a932e49c4d95f2ae32c92956264f70a3a861fc2c4b715631c9297e13e2bc5f8b72cc15a46cb717a22c5d88f0ce30e694548b3a8a5fcb795928e24cbd88f1964849698e242ab8908cb17619daf0f72422ed371375a42ecbf2b646459a7603084f9f6b398331cb585319620c4d89d04493e1125acb722c224a915e10e5f845976242558b313257cd311f17e23c49cd31272bc3e8832761d6a387f1572ec16e49c8f9791522c555484116a388315219c5da7a176a289394131c4b4a3a9a08b49c5086114a1f44c8b12e223c418d117647c5ac69967176a389d2ae4488f88f9a69286889911f51c9d88b2ce4951b0a10da27c3f8610d226c5284524232c598bd1a22bc4c8bf4e428e31d4324cdb0b8b0e6ac9694529657c578bf0bf4841fd5723632c4c8639a2664598bd126618458a78d127ca68a6836aaaa094b17f4b413e6d93228652c63883112618448b72821745287f0af24c588b58b73dcad0b70b146c2b87f09f3dd2506193a26454a7a1ee1d414cad23e19c4c89f1b616e5885e9a62742acb69451a65f8a297130c5543ad4524d470b70ab29e638530d223c308eb1a61564594108b2b44f8990992fc598c30b336c146688bf15e5042f475932186468691122b4930499ee67cc69212b66acbd97f2a655c8d92d1a29da7277a262961665183f9ee30d350f728ea493f))))))))
(br 150
(k 7 26 0x1ee48422440c99302544a78d114e3ecb78cf2665644e47d8b5ab23dc5b8af9512d62dd0747c162b593313e33ca78d11663ed492c21eeac93b14250cb79631ae55c308c31074cc9d23651c678b1485351032b2bc83dd2127292881b2a16e49c5d8b31262fc95a120c71ae0bb4d46793351c64d1f212818b71031d4929792de26ea88a724e8c88f8839321d4a89c1262584bc881a4e4e48494924aa0890a7a0ef4f513)
(br 152
(k 7 33 0x57c464aa9812ba0c6cc8cf17a1ee2768caca09d51d690b49571693ece496e0e4a398129e344288cf4f50f0908d233cc30574f72c230cb284e9a253c5e8fb43c9e91f2d634c7789d9d65555905b8cf50d010a92ac57d492a21092dc99893322234e89792fa808f72725d4a893d1422128fa364d47d88d9a226ed0884a4a2364089d95226ea3855d3b4ac2eceb12b4647792736c4048490f5344ed41)
(br 154
(br 135
(br 103
(k 8 28 0x12b132b482545d93aac8319461122e81049d6241e8bb256534b194b2062bc46ae22845e92220635c9294d0a25142e89a0c3206b493b1021447b8c2132174c49671eeb28bf099a062ec409c906b8aa9582107a274a293b1662dcac9622cea383444cab280813a5dab24ac808af0b3264588a347c0914f4b1848a665956923e5147b8210da0f42c84cb32724579012b2c085d90112b224490610bb2c4a395917e3dc390f71f6b0832c4c83d15e1324e94528eb4a4e0bb2c4518cb12a2dc9992754459c3f88d19640ca58d08aa2f4b68b3a3e1b457459d7328e4a84ac895144ad3b0d1146ac8d0a4e0725f96108d1271fc991514cd391391a290825c33865976588770bd1c41f49527e03d4fd331330e48f83087d18659852c8111661ca70a5124204518b323e2549986d2022ec5909513a1465896723e448589252bc2cc1c44393a28c4594526519)
(k 9 26 0x5543e91f2d22d26b91928e26422cc715e176928a3a0611b6244c999272564589f615e778bf0b12cc4f47b8b15443ec7f0459034ec599071a22bc4c8bf4043ac5d94e1613ac4acb58eb35c7787b97e256638cb0eb256839b107baa6d1832d3961c2ec65a4228e2ed0316b1de31d190152b4a36a39392b2584a889d1d62843389914629c598cb3ec16b5647596528e2cd892a25a49c85da3e3045f86ba6640cb08205031d68c85f9de23222cc70cb2725ac5f8c74847da76498638f712b1f67d91f12e22c539ee2a28388fa065844ed6b24a25647cc712b5a4999472ec938645692b2494a399624a29c9b9031969088096620228c9909d9d68c8464eb2767788388f9ee2a28197e4f8b0821c4587f4f49288d93d28cb285197611b264bf5a4c094716117ec49210a328e1021ea3212b4cd5907791b4cd3906ba422242749925626683a0202eae2052519122fc808210e2204acaa26187b94f3dc5387726e14f23ec1a8eb896b2a61a23ed3b09328e275690b112a838aa87bae2a58bf16616661828d1b3bc13a2548fa7a57cb59530bb4ec9c98935c2a56116149c51ccc95f2a64dcb58c309e9529294b13d49c9c9d614e0d29e87106930c7b88109247c688b148424a4f48908947c4f9271895545e8b35442ed010f727617655ca18b347d59147464b7))
(br 131
(k 9 29 0x946b8489ee30c448cca020844cd5512a24c4f51b1254ac185452645d9d1019e1ae5d9220c4a18c1224d28212aa2745083d16eb496224e2888104f85599e9582ad3332c24e6b92b40c7586b9273ec4044193f2a632c99afe24c274c31765545b9435041764cc54c9524e4ac638aa9deb48b73123dca29011a40fb2dc99ad216eaa92b31256c35c939ee548b48b12821545586905d0f4490a70a92243ed3d3420d28185fa660895a4b10934ac4f8cf1ee5148096151c0692a435ca114e51c308d113e50569069624588cf20290813b22c909330fa30c5e8d2152928b3a5627c57ad213a4c84c8c2112a081a4bb2ce3444faca132678678b4a7a48454a4e2827b836a02144408b23121562645b8af0b233c5fa824f4c88692422ba548bd2be4ed1f06d0bb23e4cc7593b2749e8cf2562564cc6193b2caab84e84c94f306819652a630c9b8b727e6dc9993b17eae82751f26e4ec618a72d24cc20c9927a57495b362c4a58c8a8a12b31c698bb17e3449f99311652c9b863a864ec998cb16e0d26193d4055909311f33e8091b24a2c551035d1b4ec2ac5549f49c17e6b8a72aab5854a8a196808a89a61674cc46c5f89f35c7785e9a640caaa8e15656c9d8ef30e57c3456f296544930d715e4cca29a50bb27c7794b126404aca56266a1846c8717e618588bb18629c2ecfb2a20f4a289517e2f4a190133d49)
(k 9 38 0x16717a34cfb196534b59412c24949e88d93251447c972d24fca994b0a73aca193b0b74dca489f9ae30c35d330b3a3e9594f13e2bc638bf2b248413b4e4aba3e272a194b0a0a729589c94e2ba21c5b8d2286458cfb321a24c89096b2ac6583fa360d15748d8a513a2baac8bf1623043059f13e4ad3311b49c5849710251c1264e4448d112e8f87f15e2565586996e1b6a086d9ae22c34c990d349ca394b19616e8d88f97ec48af95228ea4854a4a7b89c99e3bc8c8908af19628c5494f2b22ac48465d592924e428d511122acf7166236ad85d93e1ee3bc5f89327e4dc3dd5d08b51cad8a11325644f94f2c46183044a94b13aa3a3209913a2ec608a2ada112a488d12a2c414a8c94711a25458b1224426449183242be9992ba6b9511421427b8ab4042247b89c8c34049298e1493dc5995b2029386185f9ee544c3844aaa4044656b1562024f8404d753c93aca15e464464b14ac5244942556935c9395513228427e6d8c32becc8ab25653caca7a0e2a0824c559ee4fcfb0225191325a4cd89faae24cd717a3bcaa89118e3dc9c89f8db1863dd011211b6a394d156284959272a29982d635d3f1011574ec55d2b2861aeb292153c618599de1ae52d474647b93d2a22da524ab8f72825844c8c71562cc959692b24e4a8a66272508911f649ccf0595bf17c13250921306624c39411762ae7d919112678ac8fb31256d531d646c2854706115e3ec4c8bd13a2c45f9b60b115e24c518870bf2f4db16633c17e3dd39133464bb05055f2425d83eae22645f0db2844652b09928e758909522727d89c92146d931391b62246089d0bf6645893d0d22a4a99214942722ec2298149458d990be46c9e9472a64841f50128a14aac9192ac3dc6b9471762bc758b11f646c3dd892a62fc272449b64f55147d03)))
(k 9 38 0x24a6382252562437a84ae23443e91b1268994b1322fcca96d2328f97d11f5644fc8d9254cc47c9d11b5542ed4d0a35444b899a06206588495032862244ea922a24cc4e9ae126274ef084a3e5d4499032d258cab9492865f4b78d7162544c4a820bb2a44ccef0c21d4575692ea2c42c5192825249c96311f46c6ba4205da3e18e549472ae28c4c8d11862f44b98d2a246d091662745892113f35ceb0528d3052344998550e223427c8112e2744c8b895240d090ee1765e96328e5845694d292484504848c71225b4a69331752dcb28bd2a251caaa9e2c48d8589ae3bc659ee2263dca883dd03485370514a09513dc9fa1225c5e94d2d25248c8a115a30c598d72422c431ceb4ac35c638f72ce4cc4c8b32aa3bc9587b88d16e3bc489555e48f9412a25653d0ac9a21ee4594727e25c6197b1034dc9990917e1c4ab8318b713e2fc8f9331a29087ba8a16e4e82dca1a369e88d91f17e898a189c8d12f24ccb0937212514589ee488a18a312e2b45b9370bf4844c8c313f40ca693d26616e8d8b334c1dc519ab11a5fca596f2a64fcb69712f26c4ca8b128a4cc4b9492ae40c9ba8211f1a62f4f74ad0105317e17e818ab18e2cc50cb149c13e4e4a694128a5fcb78d12a6544a791342455828ca88899a6554c49122443a8d12b28f9491964fc958ad1092cc5e90312630c5893d26e35cfb))))))))),
(br 109
(br 101
(br 123
(br 133
(k 9 30 0x2663345e92e2a45b8b094ea793712a24c4d89d28e29e568514b721ca796728a4243582f25c0fcfb0975ac25c5b06b67c22a568be2d62328194e0be60cb3af612e584a191d4cc29c26cb515a5ed374fc2442445f2664d51b05b8bd5844996b04f1665eca711ac789b85b08719c19d5f0861cc2b8b75fc214568a91222745a84b89e12e4d82fb26286af8a18ea60c17ca190e1365e8530b318c2cc935bc166469460a30b65394f29a20c3996214e2dc59aae12726a3028c93123a2754f14d2b451c370c63447708705f57c4998e26231c1cc4f0c612e8184c9462341dc4b85e20625c5b02350c2b413cbd26c1dc5f0a72c431681a6e28e1ccc59f62865ba5e1f62c42a4a70b61cc4549116617a848831474b4988851a21624e82a4831ca5b85489131c4bc8d23c152164bd13a18c3e8871a22243485a93233429c26c971524885f09714e4682a49747411a144bd2aa3448e89212957c3d0912523382388184310e2749711ea38518ea1292d4c71872c429c5b0b32dc55c468b12ee4749897b1262864a53f0994d49394711e40c8313f34650c849832ba4c4b887514f474b09152ae51cfb1fc2c40921d4991621844490925a5188c8bd2442f5271373443591d04b841ac64cc51a5212e8e9371514bcb505aa32ae894a6226217a464849462646889d2664dc28cb34accf)
(br 132
(k 8 21 0x29617a8c8478814ec598e3106276276938b30ea2dc43883272a18979330aa1fc5497116e20cfb13d40c988a0a5a15c5052b1432ea2a4a496d2a24642b9032ca4cc9c94d5649285a8bd1435c4339852ce204b50e22a2688cd1512244bca913a958958ea1014fcb8aca1529d880a5a2561c4b694d27a114c293313d1a4ab12f3ec2829590616a28c558bd0fe9382a86b2626246793d1f62049395724abd9394a407f15753c999025a88f25a0fe8a8af1224fd5512f19e286958752e262cbc84991e35c7d9552b24e4599032661329693124a2bd77)
(k 9 35 0x14f2765ed292925dc9c95129a564589354cccd88313557c152998af52c25c53b0e23a9689a9671665449ca561522e290af22f24885b8c215a2a45e8b12ea4e4c58e32565351909a9526249c95912f2f456945252594959320bd1494a4bc9594bcb889aa56534b288d276a188b05313b1292c47d16e2bca88a70afa9e29c9096f16e9797730a1672a51d057d4930aa6af223ab888eaca11d1f4a6b0e12e2444691d15e1fcb384729651c8b17912f4b4b293911a4f4319328d84f54f09923c6793f2625649a89aa56aea022362344c97128a4fcac8b30bd4d49692b2622d4b29a2112a093724e4940b2ad6a187d1f69a8d10bd554a8850c8da6aa488daf21191069aab216aa2823d2f4e415e8da7a2324bd3316b49c2c53f1194c42f49a97928e5ac7d8c72664c45696511a2d54d1392325944793f1a22d4568e549425e1f48094f24e558bd1162442a53f09e2bc4a8ad0ba184a887512727e6a45a9124645acab90e2b26787d88ca4a58854854a9e8d8588249520b2a895508a565790af0fb6b53947447458a828185889788c9595acae91b2ce2cc9693225e299990bd29c1323f9272ca21c41aee1a90e249c991d42b85ad3d262468610b13ec286ac8b2058aaa549212625447d13f52452525099344bc8890991462f4ac88f0d11122ca4e8af16a164928d74bc968b12aa48498893a9217a9b95150451cbe8850e21627d9271ca2b297872aca5546b8388851f64949b8990a3a4e4185656b2aa958d216a2e24c8ba24a3ec388ea15e28d1b0b55e42ccd10a325611e3399d1623ec344752365e84c8fb2ca2f4ad4a42a44889e912114224612621c63e93b23668c16a548fe33c52d412f23ed1d45409b03f0631fca9474278870b25448c8aba7e127554d69812d64fc58a9a50caf88ea82818d110352440c8f0be33c4c92b2524ec81)))
(br 125
(k 9 31 0x94854529162474a495d28a484a5a5e60c4556314e22c2450312948c25d3f2764d48594726621c469572bc5898f0d64fcbb95f1294bcd58948b74245ed4711327c8593312929c57d6124a1132dc1625792528a4485b95a51c4684ba3a4fc488a32924cd4d1a729a9a853a0612e19c4188b12242c4394f2f49da4e16e296454918a326a1fc9923a1a44093b27e20c4890b266888888348a72821024f8a311e2bd290bf8fe8e89511d13e5488ea6a0a72165494129a444a491a08f29cbd10b206524848690714549f8910fe4d4750a0a86a785699a638898a713e504668912422348e8ad20644539126143206588ab16642c6889712f2d45b8588349292d51d08e92e2c45397a09742c2745593e848b884895e2f4818ce2061294fc9289f25c831111322144f9412a24d48e88d26e1d53905aab25a49c8992be4b49a8b72524949b93b27ea399e099a8630c2a52531252d291414bc5543f8a7444318a8a7619e24d2126e55c50c50d114545045791514e1d4928ad2424ecafa4e22246827d3f2c627eaf8932de4b4a595115f4cc48d2714f4ec3992f1325884cc7f2c24ed4702296a2b458a9a0a92c45694f2724bd1d16523a4cc2a54324e274969091515050311512322a9394b276474888c328e29cb70b12422ac979273125449488915231ca388895e4745b9394d4d7)
(br 129
(k 9 27 0x5042c48cae24c49c8bd02c53d4fc505471512bca78bd1c648451c90a4e2ac2c55f0bf1329984cd6124a91a6a16b25a494d72824cc9893910e2f44ba9a14d48cab86926630c91a6a29a9699d2d25e4b386b28a5acb12724844e5411a22ac568bd2868086ba1223262c312a08a0932244b686914e2025889f15e2745b45e91a2dab889e9192664249092d2c24e4688bd57c2f44c9252c24e45587d4d5230b150ca899e1632ce5e4a893128667ab244c4844b4af0bf1869a8989212f227c4c92d49c51d5928224e28e57a26282265251214cc50c5792524e8482bc4cd2544c4050917a4d49b92157c49c2c93126e5644053529a65c9989f17a91859440a4e2649294d2b25e45894724224680898a6a4b4a894333d2f090a5e44c5588915e21c9289f1212343392d0ea464c71272a26249b9451194c4a484e89b96255c97854a4e9a81225fae29682d4518b133d4117a9a88f2a25e444945292204be9092be4b4a089aae2aa898935404ac869d2727c1ca93a9a2324045a8592624dc5485397a9184f9862325686791a26a17a4088d26661cac9712864dc8098e14f49d4742c1a456427e858b12a4bf1614cc4693918627c3447510e16a5585495e5442b45487197a2c82fca94042ac2ad2f2242a25f90114e4c455a3210e3454d0b10bfa4e5398351c2b4464a708114e5a9010af2a42b52d22624e85867266638b893f232594968a396215280951266152a69272726b822cd11121449f8bf14e0725792510a2325a8d08ba16a244b10910e22ac468ba962348539ae24ab489f33d1d)
(br 133
(br 103
(k 8 24 0x7291d0ee2c49587f0ae21c419230a893330e5ea6e4fca79061c43586323a2c43f8ac9325bc4392307310e58ca30a25a84891d21428c2f4a726e214d116312e5bc9988d26a1449693a27c13a2d4972fc1cc4fc870ee59809938cb513a2c53f30648c9b8a71a24b4b70bf2464cc9896b14e20c1196304e92e2447319c4742d453ce32c216c218a72664b8b113621c2dc9d05b96a3f89ea462cc3945893e1324249696117a524a30974dc2c45a8a31065252b0692c24bd3149c4fc429412de4bc1b93713a4cc4cc518ae1ac3189782196e5049994f1fc28cd104617c4384b8ce4b419cb105f2cd43)
(k 9 35 0x29a444b082310e5153f1312aebd89b0438fe1a9350d6336b381949764c4fd6b09faaa08c219352ce64c4d96b61c1984f13148c48d2f49c239831274dc25c97a8612915253ca38cd13a1dc5a92306b55d2f26e8983f96624e2f2918b326e2a4530cd0b617c3589d2021dc418ad0ce6184c8a93441fc64c2d8a316658c8e9371350ee1d49597b13c4a45f24625e5688e8e32469f85e8690bd2656115551c4449115f4b52729c1122b43f0ad4bc25c7f1cc25e0ae6192e4788884b8ea28e4d44553113216b58caf8b12fe67488a524dc968949774cc5d48894e14e9784893a13a25c9491d16214e5e8ea9f8b097b29253cb38772be5fc9789512226c3a89d0fe2c4c49750a618cc988717b44c584e309d22688a4e12e4cc8e84ba328082a4bd25a4c42d23fa6a214c49110870be48899a9e12e8e89893549c50c99a5226a29e94ac60e3244244974bc31a9791d26680a360ce25c12f5044192e27ea292d26419c9d0ea24e8e88c90a2c417ca92b4bf0618bf1c620c3e9331260fc4395f12a5346692e1132645f85326221caf8952661332fc4c87f27491a4e0bf25cad093a4624c4c94e1025985f8cd3445342cc7f2c4226938972445193e22215a0ee2a4a726ca188f11a2542a84106e1cc4385489a94e4888a9350bd4a4288fa15a2c89f87d1c4102568a32ba4444789310e234610bd61c4ac4891114e17a9f9552b221d090719522c69998713e1cc898910a9424a189312a21c3a861222348948ad22457c3596d23a5644289530e224a388d10e4dc9f8bf0d21fc4789f5041024bc3087d11a4d44b9592129999a2122525688f13e2a4b704092e1c6538ad10a12e4a88904892e03aaf92611124c2ea9a27e4bc3f936126126538ad1362fc4709318c4cc4da6e25e2863f96e12644c872d4c7))
(br 137
(k 9 32 0x4b83f89c92f26e4ca5213a618572b20ea8e88ea2a09122a979592ae60c2b98550c4548d09baf69e84892716a55cc291d51c23494901152264af96f25a4549e894a8e959210c195f29a38c9726e9f83b868a4e15ac293f0ae60c4fd4712a47461937242a09671522f4c592919a5fc4e85c55715a4b4b197b13e2c84e8ee2f69e88aaba236aa8e34bc3388e8bd86b0921563fa5e5784c92f50c4748b13712f2acaf94328e4845ea4e09d4bcaf9011011fc409a726e0fe5e8e311660d3f2dc49c13227527116718b512146c4884ea7a4fc5ea2201dc6b2bc3987d4dc3f8ab2862521fc9088e236458578ce0e61fca385b0fa22d3f0a3a522044a8bd242244958ad0d29396211a13a5b8970be2248a90123a4fc870b104cade09fa025b8fe0fea38e309f8fe3e85ea821b425d4527212e488bdaba366928c34bc4586713e4788d97b2024fcaf846d2f27ecba7624c998276408aa8af10a4b45c55724a4852908f28e9e91527406a949410fa1dc1646111644412e22cc4aaa1849c94749c990990a94a49d89395a2ca479c622a44407a4e92f2429493b50c2b438c97a52444450750ad38c5d129474264a091d10e23c949260991a2978a923a8082dca89431fc939370ea2024597a26e25e4744889f15a4dc2ba8e22c23cb71191dc2424593f0ce939622be272a8847a3211c2c4a90b747422d4307f4a41fd2746cbf02d46913e9487197a2bc4d8548fe2829f87191a2528a9010b71d41fc2245a95e2ac408a920231e999250974a44cc4f08b0a64f8a18a92fd1d1291c6668568498892d4668849522862dd3d14316ea08559191524089291a26e2f4e34bc2d44a44f9024ac4888712a1d45047188d1165ea4e09b2b4998cd444c7119055ce359c3e8bd28a9382bd274fc1f4b107d19c4a45ba6e29e1fc7295d2be4bc9fa864f41fc9f8911368089f96f16355c5e86713e47a4613a454b3)
(k 9 36 0x2220fe274b728a4b45593d29233d2711a4d45e9210af4442f4470bd21c8c95d1864dc3b9ca08e2dc83157122478a1a722725384395a15e2a4568a711a2c48b1192224f84bcaf4ac53d1d28e2ae46430d2119e1b422c9140413a3f91d20227ca3a6619e9885b9290918c31fc4896f15a4dc1fca313f1cc4b88c95e23255854a5e1252c4ae8c32dc439ae1c46885a4b72642c497894a3250cd098926e5f8a1868a529381ccbf0fe29c5193325230cbd1290bc8fe2442456527a4d44ba5e24c48497b0e17e8a89e949286465370910fe2523492f0af28c368538912565a82dce325c29d770b54552713515f22a97951232ae850cb515a49c53c4bc7d4a44b91518622c61d37115244389ae27e4dc9192f29a24c9a95f12e25e60caf94e2653344414e2fc248a315e4e44189392f0a45592b4a44889492f4544a428d2f2f42e68a8bf63c49c891552224989c92f5c430caab060bd4bd7704e97e9d84fd5f4cc1153952748c2241c46193d2e22bc44887274444810893344a8911432724fc5953d2324c89fa662522a52f0a9122255150ba16a2297735c35c35cb515e48cc4977276244888bd5341ca4fc4388f12628d2914e1d4a68af256244e342452435caf8b724a5c4489212c49a888a6622a2c94729a1265689ea7227e448265712a44444888b27230c9997a3448d089091344548c33062c4498449c62cea38618bd5a42223f8d21529b88b07f4cc2788a8949a25f899a72494a7a3a1292dc49933067cb71fc1b858a421b44886197e24c30c8497a28c99a5e6148e8afada0b10a326499a5e6143397710e2cd1911917e538a6aa250c27a464be9210fe2321a9290925886d10a13d4a49d0948ab22a4c4a4885274488d21222e894aca07d2c42699a1162c48d12961422cc48b72868e846aa26ba028d8c7))))))
(br 91
(br 136
(br 92
(k 8 30 0x15542d2705146c9d9ad33257461d1324a48c4fd2111b12c5946711b2462c8639c612753c8309f3bc22c41a2e09f06934d5515e28c1a4c747c34c334468e31622bc5193e9786990b10e38c49c8311a334638a62a22c5191552f455889831d0b14c8d85785338c484ef24617e8b91f0ab91e214a88caa1613a71a5e2161e8459562168c8669625682fc3393a134369251f65044186510a234588e31862266694d17a226554c712f6341d5172463f8574908909360cc9b8672caaaa7a1c61461fc508ab23223406e1cca18fe47a3e18c9f8eb1de0991fc668c71161b4228eb0a64847d8ad44c4f4c34e449c8f92322e274578ef33c33c9b822a3e4544e4a711648c34d1324e4fc8d8ef0c742c1d4a317e24261836a6a2c51d)
(br 88
(k 9 24 0x2052935c5087295e25c25cbf1d41d45087a0b54f49505aa52ac84ca2a0ea2524d4a108b254690770ab91b1a4a12ec0a41063a9322041e8693342521dc5ab52704c888f1020d20d23a9420ea668351540ea3346ba522681849950435c668812b415a4c8cf1764a49d07524a49c8a999083254b48664729029498929a154264ae93d1f61fc9289f102e093523a274650e51864d428cd70ea46819a23c6923e11e22d950cab49152824f44f48eab27040ea728955e40fe9a91516a2b41d5794a42551304a9421488d04416c6b9423f82107a1dc3983111e334c49592aa1548e8bb052274268ad1021c81c12ec668ea22c5385b1a4578a30320a45a83903598619c9a8092c60647d8730a62ec268610ea22c9d13d2542a8ad11a2089d87593e2761d4d70b558c1fd1b0eb2b44a8af04f2ec20c328bb28c2b458c8b08128c578bb09a3349a83204f9023284d15a1ca3215513a4944a4d72848e88b17e33c2d5753b20aa6248e925204ae8149994f48a9410691940a57906927a668bc89d7044f43915a23521)
(br 80
(k 9 28 0x4bc5a83a8d716a42c9092547c778c3069a3e1a4519251865389f91b0b25d827269a3e53cb092526e5349d9350c658c6b9433ec2bc5d87f29e47c9387514e28c7289098e2f4e30d724a2f69c8fb2be4d41328d94e04a3a85d91b50c47ce311d0b285a7a216264eb23e2ec2c97a27c4685330e44cca97905234c9a86149a9431fcfb24e35c4089c9c61c6619252165a55108f94e30c9a9791022b41a4d327447c4e9a124e52c9d98929a4bc618bd0e35651714f12131c518af13220c8f9272164fc539250993bc4e84fc993946b8779760af2645d8b31c64851733c21610a9c8ad15155441927076699431c61393ecc710b2d47594f15545c1865386935c34c9d14f272484a88af0aa5349a8b51ae4bccf11b0831d4578d318627c9b846c6923c1c85915a274a894d2ec14e4193915a2ec20cfb22e34cbd13f0d22ec4f8eb29692a5213e0d31d467ab22d41b48d1022b2aa9271130ec47d8510b50c47d1b13925442ce50c72265349d84f0cf4a48d92313e08ce307f29e4fc9394e27455cc31de1de17b1d48994f0e64ec248a347c4e8b512a31cbb0b2a3e13c92853a4e4bc6792335c0e65d8468572528f8a719e48c9397525e2a27289b2f44fcaf92f23634c918d73ac47c5d8e52c25d4ae93b13a23eaa8e345d09)
(br 56
(k 9 40 0x990e32fc0c322c5b0bf1fc16894afa1d4ba92517b3326986984b1b44a4eb0bf5843955110938c4a5350bf4849d10909f30c6992108a4d5890e51fc1987312ecb89f2fa58c2989495a116338ab10e17e4286130a544848455a49e84c8bf08a2051508f21222c428ee0ea58c4dca893d28669ab2186468a302931c1160d2ac9291a65948a8610a60b446935274bb1091864d81367287323c26d0b1172fc9a8671de3eccf08d1329c8848e5102234228611f60a44f8c713213a5f9392548e82d9061242044c9174642b45444c97525e5549e88d4e49490b04ca827298d11f27e44c569512aa23c408fb09a1d55d08b2ec1b41d55d4644a5170eb15e4a4aca2a5e85589e89ca3e4a91910a2044c89191b3945685d8ad42c2749b0952725444e88f0952eccf13911e7d8858ad2263ec409410aa1b4269511761944285191a4199a0d2234678fb1d64548c92935c13a3591f18e2b24748a925216534909512aa4a4569092ec264351192f41fc5688503faca4e91917a15cbf89523a5f85691d22a48c979170ae1dc4193d26c1244c9ae05da7a898631d63bcb38d731a5545f88309a2145189b1324a4a6a720bf1fc418af1465448e82113625c2586315a2142b91903f9328589d1841ae3f8c73ec2648589523a4e49b822c953bc204a310a2725f88f8ee1167d8af0778d222e728aca3a4dc398a31764b89d33cb5)
(k 9 34 0xbf13a154e08650292b42294d0ad31c13a1552934c2b45a99a2f27193d1091d45989f0ea0d5292425d4a68e327a13eac84518e194478a312e1545919e29a2a25690a212468948592f42b22c813a6694d164ad0f40a44914d0d32b49e8e5644164778b31f64f48f95614e2b44a4ab20c2b22c93d25412946d7908b0a4438ef22a6444789b12a1d4428fb15a6b80e54a5a9312134719150a44684a93a2ca848d214e4fcae8cf11f5645d4acaa21344a87510a4ec4a52514d2f471a3223227ca698912a4eca088d22a2b271a3a03994111a534939a611a4ba1615e2fc454c31553ac329351130ef30c5bc42d3734c848af23e4f81b4ad2e24958d27447cb095929a2f2aab220558ccaf22c93511b044ae93a23e49cc2a2a22ab085990a13a30ad212415a618af2c62148f8ab55c4944dcc30be2145785b22e53c249ca0a40aeaf24948f95a5f9610ca1a42f8fb052214b50b54645186193618634c7d92322e53ca593b2824d42c8a320c4a834ce529e49c4194d26a3f842c8f14625c9386b0be26c17c8333c20c3fa7a2524dc49c69a4a2c29a8a329e33c418292324f4a702bcad12e618cf24e27c248a323220ce30cf14e9c8948309064544a8a089524653c1c95a29c4a53908313919c8a8a71369e8c6a325e85a87d9171143494d2ee4bc6189f26a234778eb0ea6b88f8d713623c3b91b0b24f41028f85f2e22d44d93d11e35c1fccf20c7d8538cf4e44a4631392ae8985a94114e56816cad27420c4d84f2821fc5393b1ae23c9c93e14e7599a4c8bb)))))
(br 133
(br 141
(k 9 30 0x4c44a815298a3e49c5548c97e61c4c49718d52c7f12751cae9231554b423e3f8732469e8cf962041b3e8b9472324f54d11f4d417c48c7f3dc2ce38c428cd16245ca692329ec684b8e6978969312f22548c9772464bcae9612c62b4ef0994dc2e261c286c294b1fd290e23684a9a60dcb188f9ca3bc5da6a1324683f97a29e1082fb3a27e24ec8ac21351fd190715444a57d1610fe8a82a41fcbd14a3888d232344b1a620995957509507f1c51d0d312e254528ef26e3926bd2921453cb104491f1fc588d110a2ec3988b98622c5d13f26aa68554ef26229e8e854aa6214295752c2544ae854a9a202d585ea7a2c41dea1a6a106a589aa8e1c62cd27059a9e69851c6926a9b862cbb24e214458951dc4a429cc339442420c8b1a65d43a88910a254468459628f8aa8239ca5d4428d11de4dc34d3d1472fc8a96312a534991256908498329e4188702a4bb20c3388b92e2f45c90910ea18a1aa613c50c7f24e286b388b9c6286618c3a0248c30d2f0bb47c4a4969b30c2424a9884a7a404978c30bd38c91866a3e3983586d09738d3755c27a8f88fa9623e2654305f5bc3085e9160be9b8419a2296c78779ee49c0833bc8fa5254cd78d324649c5396126e1ca8c87753c4a498a023169785e84ca6a55c55d2d12e59cb292331e4a49392f58c3443bca712a49d1d12f14e1fce313730ca304c9295544a9231ee5c445d4328e59c778348b12f221c4482fd4314629d290bf38d1d0ef3344a4c316346428d3704c97e56839a5e0bd1fc539ca13d2327787f26e2b4539761064a48c8ce97654ca388515a8f96a11e18634cdd9b31622fc9a9573565ac5685fb162d5372a626a538b3a7e0d6a3853a3a0ad26e5fa8629e5982fd1d3bc30d171291de2b459901334eb)
(br 151
(k 9 29 0x4249e8a526e554a191f26a31c30c638ee2ce4288995212a4b97925a26aa68ac9674a49e8ef16245c9f95d0eb56455d3509d45429c6997e186638bd1a226a5caaa17a29e9494333ab18948aca5abc8aa91719a224c88d118d4f4bc95d1725c54d09928e4b56115129a848ea17a14a2345e93512a344a19231d45491f4c41d41fcd318e1dc2c8bd46452c698c30a63984c85ecd31f647cab9871554dc555451453bc9fa5248c58cb59452f25848f97b12a2aa9fa5a12d5344ca8e1312a245444b2aae8848b5252132ac9652ba1a653a320995348d08923e594a8a6a2aa22414cd319a11c3591f1f62546884c93a2329a8a10c30fb34cb18c70ee38c518954b5711792fe5844d86b1710e358435a262044555515506c9b93104c91226c638bf16a254698fb29a0d66884c972b384c92e17252a820e648c7d94d2c49f094a2a1862a45ca7e29a698eb069a524c8f729e13293951094af67d8368bd29c29cb50730a72f557034c8114e3ec5ea522e54508993245c758c723e4649396114a50c7d8b912a96830c8914a3345a8950c24c49684e86b0e61848b8bd2043ac9b1152146b4b950411e408bd14a3b84b889152468668a71865895a10925ca292d1864d467863a6e2125484ba9e29c4a4a3063936a1851a462741649499a2466891f0e32fd0104291e12a3b83714253c3391f27e48c5385f05b1fc50cf70c33ec17a2d86749c30c9e8a78a74a49a93f32649c53d6b23213a91853ac6698b194325ce5)
(br 171
(br 148
(k 8 21 0x4f43bcf72963525191309e3ac6390124e27d8f1de35e9f89f0bb53cc88b4a6a5e49e871a4e534a892e0265b31a53d2e2678678b313e404a98e318622eaa8a1a2a0d67b8a198e29c25d131fc05097a38d4f27a2ec2f51313e29c7792d75d4505da2e10631259cb8976a18a70b3286a589f84ba86c99530a338c50d6314f404554c704192e22e5d90132e58c63a2627d8704c9de1de2ed171ee1eea58a994e2d46189f24e568539511ee4b4a295327e3947196318e296678bfa0249c4fb860c73945d92d47c23c39480a861ca598ad14e29e718eb13649c89963186918a78a711223c6794318e2ec1a4368e515a12e4c8a516230e409861710c28a9431d65a48e94d1ab49c8093d2a2a088f8e31461ca4d8bb14e5a8b898734537)
(k 9 34 0x4cae2584809551d62a463a5a45d1715251c8095512e6a44389f26e47ca292d18e3446785d0a31ee25c5551f1524c8518bb18e3b845cb091f5648d09f1ca694a39632fa5c4d08a19ee504a292d2aa1745907f2465ca6a2824b46898d2ea4dca2a4e0c499a5caa224e5c46248094b31a2cd172a25e851559534172968c724e2f44ba2625a5653d1590a32645897d2ca52caa94f0fe5447b9270ef5349e88d12d5144baf207b9416253524e19ea88a8a3e4fc0e2a89725d4a68d4a8a4dc428ad2265e49e9122c62ccd58e52b2534ba96f11e27c7793d26e18e1fcaa93d1468f8fb08f9f65055129e61ca59135a44b49393d26e27cbc8e51762245484c96225aac863ae2282aa96912745d1511310633c1a4509f65ac3992316628c225410a55e41b8531792b25a89f0bb29c1025185d0ea2949b92d27e688624bb0fe3444488d12e3bc428509025485085091252c9192d14a61854951186534c495a16930c678a92c414e5a48b8b52025497a18e3ec4194f26a344618a713e0d25483a9460fe4fc7b9432f44d4b091a186a88b12e51d1591230c717a2cc519532c651d2722619a4f9011de23e31d3f186a0872a2a28e3dcac9512aa45c63ae2155505430c751451c8087bae255444d4d4b509))
(br 161
(br 31
(k 8 22 0xc316213c13cb511d3ec4655d26a14b6654f08b45c0b52844f1721d6589350fe332b485104f1d53f28e1521a50909497631c689311724d4f70aa89e1caa58809d63dc4194715a4c8948b12de8f94501195a0463a93512e4046388094b17e4649189e418750da14c6185b18e28c4b87f0960e47797615ab08278bb44c4a45d9d629e31c8b8f70234d48f9cac182a48312925c5187ba5a34428d1d0fe2c67d88e8a9102638809d62fc19a4191d1a22745489b11d31c5f8eb52ca38ca069474438368589022a5290cf2641d4d10eb2fca3a2a3dc7786796a94867ad22b4759012621de8e8b497e574b09131290bf2d5171634d46388ba8e1d69b83954b23a8f87791f17e96a820cf0ce4d8bf1665a48486392a2e44c8b514251c26c9f9062c64785f8a125c31c719521160d2508ad14625cbb0b313f20c4b96f24651c7f0439de252639d62523ec478bb3dcbd)
(k 9 31 0x438b520c968f70ce12c3a84f10e14c919762144e82385d9375143bcb522c6384248b976334a099705e17c6886b18e11322d3747c1169b8c73ac5983ac6391e4d87b85da3e5187b85a9452ec51ac6226c984a4238871ee779130834645a877a3a1de9187ba5a1ee359470473ac9b8e313631d8704fcad2c61844a84d8ea459931c651c47c9d2fc474cf8a2a024244e8e52a251ca08a30832ec7f1f62fe0fe2e23956f11ea78c70bea5831d7126a45ca28bd2a66dc1ad8331644cc9977096e389717d2d26bccf97f26e3ac3ad5525a15a0fe419160533ad1d13f4043ac8507f3942527593a17ea384ea461d65c84ea3e34466861841a1245c45c870ef25c919371a21d43f8eb2ec3bca30c30a92fc4785f1de2d29f8eb1c648c56a9628245c45cfb13f10c47c8b1463ac6198e11620c6894125a0fe7d8a309e2e44c49491e1de91891a321769f84798e7b8b61632824d48e8671634fc438bf0be3ec669371292148f87da5a1185189e2328a87b8ea146b489d0da40461c5a97733e3dcb192d1f66381184a88714a284478530ae514b086d20c2f97664ca587f12e71ccf))
(k 9 32 0x918e330ca09162a56904a1ccb895d16a61c7194f19e23aa99352622269388ba5a27e91a6e22e1b85d9062cc4b416a4fa4e33cfb11908f2126384f9f624ea78a3b1a20c599a627e1165a9de29e3bc919ee0c348c69847a6e26c184b317675834d0122e19c59cf71d62a45d8c714749c2d5090e31629a8949de26a49c8d12911a988728ad1de2d45d97aa285d92709689e7d89b19e20ca312733e0beb78eb1864d4518831c652c598a58fe28e8b87d9ee24e9e84fac61f691893aa628a5bc7b97f336554c09992e25849e97528e145505091d628ab19592d25748c894a6e4048e8e3146a784b4919534dc404b30809663f8a091738c5a4d10c730c53c23d371ee2984645309f26cb50b316344c834fc34ca994b2462967198914f49c53d6309b9c62a8a790211e5d8fb33dab0b39352baa7833ca31529b89393e5c459852c8b3bc49c9722651c25d170a32ec49cf709714217a8c9274fc4789387d9ee22647872a6e19c394cf13f4043346993e3bc5da8a24652c938549c61425991718651c4f494a263f8a585e85538c48c9b12944c0e4ad08b24e4f8519373bc334f709f15a51c8e95d4c43bcbb2d444c7783299a28c4b89f2021fc2a4b311e11e698bb3ac0ba2aa968409ca514429134a4475192b223a448650d31441ca21438a52a081cc359025a84d99a26e548ac8512e43ed3531c3f0811122d4588991664d44c5171f6404a088c923424544d12aa26e8993d13d474102a08eb26e1662057f0d14c45691d18e515270eb13728c918cf16638c6992718e44d2d1dc48c9389719a4d45691d1460fece8bb1d654ca594718e12e60c9a8b92ba59c8e8c70e654c5194b2467b893a5a2a414c1164fa4e52c6795d1294fca28a94dc2467dae228e49c6b0831f649cc9a2e0d323c678c72a652c518c32c63dd1909f98e1063eccf11e52c33863897214518c338c1d64c8a59463dc478970974fc548a393f12e23cbb3bc5b)))))
(br 128
(br 141
(k 9 29 0x60c9189c9d6164549312ae544698cd22a4f4ae89693d152234849192a2b88d116f3064fc478eb2262cc35c6b1c61847b8d78fe25c6686b9162ec51cc305494655d371a6a688494d45c45cba8a728e164c286111654cb095d2a2464a693d21247c68852a722cabead22d25749ea421464bc48ceb12f1fc8a89794e2726884e52f27a848b8aa22728f8549091429881fc994644dc4e51f5a42a42a42a4714c51717111a4bd212f42945d953394de872b4a142d6897b3215c1e8311861322c8ab9622243945889904a294a9083112518d29d6335650c4a72c29471a21c62c450cc30ae1326b8cba2634c8c82bb0a3ad4d04799925e29c9915a1d444851b7a274509ad34a6347599d30a344a38852fab89210c48c305d264508388b22a55735a2d25e82f51722c2fd831a217e20ca712f66450c8f92f54c47ca3b0a25e54d211650d2698b193915367c45d5757c4244bd533ad550d717d4bcec9712422c47b93913f53435d531a69ea5217e30c2a53708a184508f72ae4bc2cc5f89709f9c65d8c30b250d17034ad24a4a3953186184a708d3445a461889b12254688baa7a4486b8a71ee518618a73ac4dcd31895451d)
(br 123
(k 9 31 0x72831d4f20c66a2e2242b872a8242445cac8890664684b0974bc242308e526c47cbd09b2644a48f9a22be6989785f0fe34d7f12f2aa4b4b095d262464ab93f28e5349a91507f57cc389b14d452ea4fc9d9992b2484265612a257422d312d64b4a08219a214c10d5f2f234c8a99e17b4553d041a3e34c1d49728d4318e41a42274558950fe28c370ae27c4689088a5e46251927a514a895d045424968a0a2a2c42989938c45c23ce359c50ca097327a5845598f15a2764595d1464b45093121261450d3f2ce464a694713658c71a722824b49a9192ee15c45c7f13e2c4988669064f4b093929a1ccb31174742825cc8b212574b58991a20ac8a8ab0d14bcbf88f8991a22f97523a59c719472c24e4a6aa6176214458a313a34c6691729c1a2ab9391092de2a43388b10e63467884aae19e8b8af1153945195f50c4fc2cca34645653d23a0bb1622ba66aae264458af0be4ec344a32be1a259896b1a45454cd30fe5d41d43f97a2ae5689ca624751f0b3a6a22c2f98d2324f4ba8a329c1a2a18cd4bc08f146bda864d8688cf0d126ccb88d0b21845093d2625e44f92f14e6148ea421061fc2ec98aae1629088538d23)
(br 137
(k 8 23 0x9915d033a4657c4e4bb55cb5a3e25c4a4eb15751c22d1d11f0ee26c4688312e2723f9a215e1234e4b88fe5449bb1a0bd2845491531c2726398625251c47d3f5a44749b868afe184a993913e1fcaf91523e4b49e95d27e9088fa8a08f9a661d4317a474c789f11f484a6834d7b0dc4854f28e2a29c93f2d69d8918d11322a4aa847a7627ca787f166b08afaca50456a5251458989246574ba890a7e246b08771432342e69fa3a28a4853b13f2c631c94a9a23a58d1914d2324a4b19610ee234ae9411329b8349651624ec46ad68b84849f91d2a22649e93925aab93723e22c4a4d32fc504272234af1414fcbd2a24b42f4949410a11844f84b932224a8a125144244c97e2122fcab0c726c1dd971292ae4e8cd1470fe514af8530af5eca199723e334318ab34435655c6b28a54c3991719a2c44e8bf31a5ed630bf0bd2bce30638b2344a999930d2f)
(k 9 29 0xa7894aca4248a9351555141a433967252ce8aaae22f6c383d0a12544856155c8e91925e7193714e35c4dc8b23e1fc57835e53c848370ce11c438c320d5726e22c6b84786b0cf14f4ec5ed1f15a154848c320c4397604b33cbf95f11a16c3584315e1985f1573064d88a8bb18c0d64545489d2122542d8630ce4642f87f25ce30452521c61ac9b92f23e334458833942953523a25267852af62145695d0872f45485ea2a514c7072b2e184718bb17f4745948491960c55cb299e33a554a69215a45648491a0d260cc997f25e274a283891a474569814c44bc4d56558456484a2a17b5a4219731592351f4fd430730bf4ecb308f88e9062ca9f9832be276c38b104786e1629f8b18ce2763588718e4745795f26e5da8664c3985d9c605b53c8f89b55c50c57a5e29c5f841ae62cd6b45c9c953050a122f4428a914e0af23eab828828a822cab08579992764643737a4853f0a91628a8ab90a2ae4fd6f45c2528b8ad2744542bd1730c4853912122a13a848a910929ceb14d2824e4849293344845ed3f14e4e48b0a70af4dca309912122a334c32122a4a78d714e47d2f1152826889c9a629eb186b8bb14620c428cd1a622c688a926a4848e8cf4b523))))
(br 132
(br 148
(br 97
(k 8 24 0x8b8836b4578bb13e4e428652d1739455489b322862868ba5e4ecb7b0664cd29732d658c9d88d9c6052a189f272284a8a7e418e513e5bca396b14e55c9f8b327a4949d82851738c9caf62b2a98eb053ace2bc899252a628c9ca4629644c699f614222c979de0892824c8b3081274cd117102264508a72262ec44925081564a503a93222ea399531a5f4638ef25e3eca291525a25e3ec919454942244d0421321a89285210420579312b885787f11625c8a8bb0da1d4d1)
(k 9 32 0x388a9147224928a110e1646b86d09d0be23c538a31a20be5489b0e549450897aa6534246199ae564142198ba21c224cd0a71ee5e8a520413a27a6b866514899592aa50c548ca8d72fcc48d319a25e2e82ea9a2f45286bb221123ac7b87f0b62cc458871a6a98978a728401a99e1996a2fc53861112112668a51a62a45e92520c9914712e3947503987f07f2fc6889711e2de47c830cc3a8bd11629c71a361521c4bb17e14c9d0e631c068210c219c548870aa26c598bb10629c1062946ba860e310638aae0a4a992f13629cb50bb2841685643d152154a29716746686d17a12e184268a50cf2845d97119a2e8ce859224624728cd1890da0b25a9ae2f42f41fce51741255303345e8fe6441d85b1745486114e1244486320c20ca12644bcc484499a2ec639310e51c45e8ea27e22aa193d2c618c9d89719e3bcbe85b16548c35ceb1ee3ec34d1325e51c175454946909d153204a38929420844b9ad2aa0e27282d0725342484083a9426386b99e35a394578831441d4d306791b18e29c459ca529710b53341d4a38a13441164e86d05a34c1a8a51a25485544d98e344678d71430ea448448ce3ac26cbf19a2e8728752f414a1d4831132f4459412ec5709794218eab8a30a11fc478bb14e17e4e88b14d224668398692a42747191f0cd44c508b89a661499011e129a23bc4b93118e2fc718bb102274710ba1d41e9712947288f89da2648c729871f6132a289dad29293e17a17a2241888f25a2e80fcc717e28c55cd717a23c6d0bd0b24585d88953428458cbd1542888d8e314e7284d0478991d6508e314e0b25d8890aa1241e87115e0ae2644f9a622cb88e51d408f1d44d942224419a2099112b28712aa11213e3f93f28e23c8d88325e688688921123dcb99571d652c9191317651c638cf25e5049fa9a13220ce525a528448a121c31a5949695929a4c8e533539))
(k 9 33 0x5657b4e45595328e698699a22725e89c98e2727ba3e4b44b93f1362fc7794d0f74641d5430fb49c27cac9430ee12c5192713652c778bf45412e7b89f58c294e505ea725bc5f88f9ca58c77a3613219a7d92511f1468d89f29c25c5f8a31ee52ca18fb1ca46c9d11f1f66788d9ae19e53c898172929271a250ca510253c5f88f9ca0d2624a95943dc5191f5c4295550a5544176aa95d2262044f94f3524fc5f9532de5f4a68cf2c2a0849d4d4f43ec8fa8a0bda4a718f728233d570b89ee44d2d11f45423e33c9f8952de2fd6509d455310bb1ee31c728a910251c6788d13a55c9e9792c25355911f17e33c93a3214147c9c9573bc59ca798d2a25fcbc93f2de5344b8a92c24c4ab92d13a0ba8a9251ca4649394317e58c7793d4bc2fc2d54d23e8d84e498915087344bb28249c8c8cf0bb14651cf70ef4bc284e517e5ea7609d03aa264ca2a29c5d9d60d328220c34c5497a2751f1575bc6794b14629c9389386795e7180e6679c6a6829489a822f45196129a5d897ac60aa14e1467d84faf62723f8b52942946791e514408a191924a2945395d13934c990bb2f42f4ac94151c17a7d89f272a68a289d1462d43393624a535631391635e48a89d2cc719ee0af33c9f95d28a2a49292f17a28c458d3176454e513146c3ecd70d73ad2309da6228a2625e8a113268489a9a2244e820d5729a38c6389199e14d2f53108d27455ccd50447d71046a62618a1ab213a1c64caaa29a29aa294123e29caa89d2ec2ec8a8a91425bc7596b14e33cd708d22a3a8618e317629c4493f23e4c42f4694642cc2ed432762244698d0ea30c538f70a9123286728f707baca4fc63a762543389f97614413430b421ca3a8a70712824e8b297a5f53114d5c455d5914b2868f81a53130e5c47b8a72b2aa94a1762f49d923186264b894d46c504a68a92d62ec41a5a1571ae565154bd17))
(br 125
(k 9 31 0x67850d3747492a2a26e0c30752b45189b1a29b8bd0bd44d153266248e8ab28a33d2917128e9c82865152951d4f0af19e2b44189f11653c8e9622523f84e4a3a52978579ae139594c7868a5e4b4af8b122a5d4b095717a38c2f4a598f474a38949ca4ec92a4e0cf4a4a70ad2525c4729472aa4c45897f2c24745787f3dc26e8a9470cf23c928c319a1fc2bcd713e2de9393129e4e44592f48c4bc9e93711653cd32244bd591062742f69c8d3474968ab137454668a719e38c4a4b311551c5e8a30a348c9d96f08f52c54c5e9ee0ad4e4a89773362945e9471ca484ba94b24a4ed271628f810eb3a4e65c63923276474b195727a2f4a99472e2574ac92d5349a84184695a2522a85f0fe2fec38c31451613dc94823cf72f4619ca17a264ac98d5d46b83fa3a1c6574a294b07ba869898f51c3dd2d0479ee224565212d24756f1991ee338ab8d72741ac639161ee55cb105954316648cb48e32de22d6328a2644752926e3344e8aba8e4b46b99e0f717c4794757c35c35c2344e9ca4744315a44c50c6787726e44d630b95849696f18657831cf71120fe7194b17a5745555712d33c2c513067a5a9b8a0a8a2c24a53508125a98a9a1ee53850d1d0e33945692d1ae296619134bc2829892d13228e5546888908a1fc5c8e511a28ed78a913a52ccf8c32be0ea234af1412b5431552c46b8ab8af1868e8a089d2ea5844c8b10ee59ca285f11a4b45e9632464c49d94b0c657c59a4e8a85048e95931cb494726e4a4cc92d0c75d49d8b51a22cc4e92319a2bd1f0cf0949472be47cb50fe4845c9ee2bc18cd715f49c234c70e32966186394b2a42bc4597f22638c7b91f16625d1d0b498e2d2618cd29a4755749517)
(br 137
(br 148
(k 9 23 0x60cc7ac65151705f57c55c9b8a62fc2fcc329a4ec9785f8bb45455cef0c7242a384793722e26c5992f3ac143224751de2725094519a1765886194a14330cab9152fa9084591d2ae5489295723a8b8cca9ab485d80f9124848a8b523a2a4979a22649684e95124a2a25d88b1374847187f18e2f6698a1a3e1769684dd5758c484a191d45ca68588bfa2a30c688ef23e45c718c74bc26447c81514350a1a4247c1125a8994e4595250d119c968ef0972743bce31625353d0bb066932b88d317a61422d2103534461a361522d4af19d27c8ca6e1869791b0fe116558a188b49426e579a226eaf82a52505f46c9ba3e0b531ca18d126c4e4b194748c3acbf1661762bc619de23647c458bf22a1fcb19060e6236668bf1c62f44387195a22c419452655308b98e2d4514e318619c4586894a26438cbd0d112e3f84c99a2fc96847d4107f4bc6392107f474a692d34c4e45a8cd3ac58c0ea369a63ac9d12d0b2484474ad13a144474a50712f425cd12ec12e978bd2be50c4b55316a594c28eb1435a44bcbf24258c4bd471868d8759250692ec6696230851c1d4af09e448b308b1a68f95f17e14a264548af12e3f85f84217e38c68a360d11d52f09927427515068ace3385e95a11634cb389b1661a2358bf13a47c9f18907f13e4585f96a28420c992c527)
(k 9 36 0x1723342643457107712a49c454b110a114224810ab38c4695a32a34a824f4505791522821d5590b10f42b4a50ad16417256a5a0b151c358e3464344494d319517e1a45488f18e8a88a93625c619191624f87187f2b24f44f871a32a685e4548e34bc50d211162ecb08a51410d34545051f28e929511414b455c294bb5348d852852a9a8c8548672ae5f4c68b515a5549b96522a28619d691860d22a4bf2a22aec48b9143564a692d14d464979629d89693b05fa829292112d5643f93d4e42324544ba765341985711a5ac9385a8b21d4455411a25e85e89d25a0ad28e8f8e327a564b18ef1d650c418bd0719329c92d504908d48e30ea4f4459394dc484495412ec3ad1909d49c38c92a9a0c32bc5998d25a20c3991f1592ec939631d65885054725a0fe8f871a3252a4614a18951450cbb2aa4b45c8eb33258871ac249cbe85c8af94f28e29e58d894949b92716659c495432ba554cc9592c24b5411832b28c85895753423e5848c95d28e92aca29a554bd0ad4bd17092a7e7797b2a22845e95910a22c2ed3d15a2cd390cd9652f24ecb397626d430831645c4c312e0ab4e49d86717a204ac98e1432ed370459510b251c6195a564494a55a436e9c98734e51cca8871565549d96b26e1b4d315146413e3f8ab2e42ec5e95215e544bd8c75844f4549511a2a68698aaaa2978598d32fc464408691522e4b107789caa219caa94312e494ca9710ef4fc5494d2ecb28d314727c9184da6e4bc5fac627e2ac4b9231a62fc2ed3725e22ceb0a90c79de50cb896530a1fcb39472ed1b0c3116968588419374f4b58b918634427cc70fe2cc5fa420b5176448a917a2b4468c30c72e430861ad22cc58a2a15728e50d3f2b22fc4b93733261cc48eb2d6684b185da425849798d29a465170ac8a51416153f2c62ac4b8aaa2e2c45089f83faca6344097a1764fcbdaa226e2f51b0c74b4565210c745447cbf38d1d))
(br 156
(k 0 0 0x0)
(br 138
(br 141
(k 8 23 0x6a406d0d2b2a2e4bcb8aaa2b4418692d24ec148a72f4990c322417a54a7a16a31258a4627ac088112f4c49695117113730c969232628c9790e31ca1868b8af1ee1c6978a71553bc50d471460a71524e8890920e29788709d30c4bcad0a3174d712f27e6985a8a90e52c4bb0690995ac8b853a6216a2b97a9485e8b51862a4d113d2a24fc3886925e4c4545992f24685e8bf06b0b34fc4fc8308327e5d8970a72fca915a2aa4f4890bd1846985698615a5a4b113d1526888b8c32bc3bc9f9171a230d374742f44c8eb10a224bc8bf1a228c4e95d2864948c8c311a2c4b9)
(br 151
(k 8 23 0xbd18e5696b1d64c454a2e132c6869af217ab18aa9ee3bc3497d06d0e31de568970ad49c205211a22d42b44d97a4ec758694a44a5190995642fc5696222e12a29ca3186214d71411de2c658a4622e0af23d432ce49c50c7f14e1c68f85196225c52c7711f2fc574ab92116228c9b8c348c6b9ca15a0fe4b85e92a1dc30829c9b2e429c5a91215a2e49d84530c2d45d15915a58840875146688538a911246a3a1de50c4b88f0971a62d4559532467b8a723e35d470eb1ee1a6918d713b3449f)
(br 146
(k 8 23 0x8ba823449b93d2ba5943a8a08589ee55c9f89f06d344345530a34ec33d791a64dc75932544988d70bea2e1432d4568d7594728b12d6514615711233bc50c688a31de27ca39571232aea0a6e54c48ceb276545292864ed651c648c7288d2f254c759212ba1149693d2c23bc45d312a43bc8b8f72ae1a49694527a574908b89524c4a8a3e28655ca094b0e32864f4a28a92a2574a59123443949908d31c518d313b3ac4f9535a422ebf8e31ca27cb39372a64c48f8d715293894a3218e34c5195313e4ec1895d1a26345484c9ca1d4b9)
(k 9 37 0x27649c0c2a091d2ba2f40e25488a14c12a26c568e22a4a88af1465a8d114b24e58cae95928a55c990e25f4a598728a5d4469693823446b8ad23a0e24c8a945d7b081174618b114709d24e1fc5d8572de11eb28e54a4c095111d5646196916257451aaa07b84c8d2bf8af45c35cbf0ae22e8e8b12ee5bd9d0811294844c96915215c588a311a1de52d1d28a34cae9512245143dd992ae604cd9212ea61c265592aa574a8a7e26233d3b1271125544c8b4aca514ae8c327628ca89724b54307292903d2b4418bb08a2344a91d1565c44755906397a2b48ea628b92d0992ca234ac898a86a28aa94e2ae564d49711de504989672769f898aba544a59c6252345790e554c9e8274b50b12a4c48b90bd344282a18af1554fc98a2e22e5388b8af2645e57147c129186448d1262264548b91172828ea8628ca28d32a65449393d11f6a4b8a6e2768c821c3388523a5f8750fe5745396b13e2ec618af11e3bceb14105f8d711a604b58bb2ba30c478ef28a8b8a0a6219eac96f13157c5653f1172ca9b97925aa193d2a63ac8cac20892ec5385c99e34c504d11452a4504d715915a5e82f46987531a5154313e58c991891ae574a39455c428d370bc9ee23c2e8d74645943f8729ee2ec635591a251cc891914e2ca719a92e258c4fa5228e55c2a4bb3521c68e8b32e258c6b91913eb08778bd186584399270ee1fc4791914e2ec8b89f3ad23))))
(k 9 25 0xef1062ca5688d2c2565732821dea388d9ca1de2183bd3b2ec55d6709d91b20c5d8c620d252be1fcb295927e15eab85d8e619e2f9210ef464b0927236918678c72fe9786b14b26c20ca709d2cc2cc9da3a1664ed6b04ca82484b096528a5642aeac8d128a9888e94e132668b90d14a43bc9b23219a9789097a31c2364fc8f262236778b3232a797f58c4a44c52f2d44788710a31c228b1ab2ab863a5a1ca25d6b14f2343089d93f25e26c59a4a47c4c492a4618e8c8234b151418448cbb2243f858cc72e448ca724e3122749899912e634428b90fe2d51b119264e30b2ab26844792f29a52c4d91b24e1ca4d463b32634a285f4b995f2820843aab22ae2c92712a5153115926a908b11352ba49ca28a50b26343a89929a4bc8912128255cc4aaa132568b297a0cf14aa084caca0c64e87509d2ca408ef08f2a42d4cd044ac6588479c611e5e8b185899e2f44385f18e50818ce54bc2c4ad1a2948575211ca5c859426cbd0cd1d420c5a8a526a2149f8a94a44a9ca2241a4bb0bb2c416290a8e18e56a322cd43)))))))))
(br 86
(br 136
(br 92
(k 8 22 0x5e871831d3742c2f4ef06333a9383a93a0e228cc30d31272fc9910b24c5d8938bba7e998a62428b9272fc5785f90e33436871a2e17a6388e8c7146488368911de5384f8aa23c2164c9a610e5d86052116a4744890b24d8711704517a5945450b0b20a4488b50bd0f45e421242475872668f821c532142ec48c530e653cce99113e5944dcc722e47c9c9332a222e21c4f8c733a2444123430c5d8c397e3344f8990bf674519212c42ec85827d1f574d694922e2642ed65122122588a490a8c82c4bf14e2341089da2a5942c4e30bd2428e85f8d611a9988f93e3ecab0bf15e15e5e8cd09334cab84fa6e19a47ca70cd1de858e324e15e4684684797a28c3898e11a588b50e317e17e398c714e2c4910ab0c7234668c32152f)
(k 9 31 0x5089997a1f63684ccc71de28c4ba162364bce319a2ec438668c313417646a2e0c2a78bc90b22c3bd25524d083bc611c431c26a3e08d184110d097a594b49790421144f89c92621c92917186128438932841dc4cc4085d176a489c89f0ee4286d0e41165d8e313e494618fb22a34c938ef2165e44b969082335511644e4499171f65e44695d2164544cca124a3a861b1213e42c2f213e2c9c6544810430a44d8ab0438429022ac2046731c458191d4598b50e311e6684088b97e49845c9335c24c8b8971565d86386d05d94624c558bf0d61d4418e25e85e8c30814bc23d0b08b26ca892710625c6109310e42c4f8c31061445a91715467423c8a8ea46c498df92e2bc928bb34c2041644098622e5d9de0b692742cc71de46c69854cbd2ec5785d9ae494a14a400e97e0f48f83f1641689b0ee1d48b8b32045788f12e2ec1d4a110b2446696927417e13aa488596a4091d24a1444a95d2a2044b0969082234a70670551843996212f28245c9389511e5349c88b1262c4eb0da1d629cbd12f1a6488870d33341cc4589719a4f86693614e4684e8bf0ef3ac4d8e514e334c30ef0a722e44c9c8bf13e2d92f2be0a69382d99a17e8f89b08f34c4544e9d611a4895e1de1de44c9c93323e5f9272d43bc2d4a0929129274ae97e1225389499a25430d4d42c25c26c9315e22c8f8ef11a30cd726447c4a94d25224c3588316612e4a4990971c45e859186214408e507213651861861a5277829c5b2bc29c4f9171b417e335290934cc6b96a14e2665f84c95e6989593331c254498bd1de2bc5188310e4945a88b18e144618a70da23c1c97613946c8b91f2f244c5d91d29a3bc910b12865b45953710e1649f97d23a254368a88e225cb082c6b2902574c71492ca488d8a9a0b330c958bd3bc5349942d19))
(br 166
(br 139
(k 8 25 0x948910593344099a5843388b12425c7707b99a22c3bcb32643dc489572bc42c7bb3219a7588c90b5243bc50891262664b094523a99826ccd26e1dc57a0628e4a48ead223a2c42852915d2cc9990b0625c4c28e50495244288d28a8084b8ef0cd2cc8e88d25e0e44885910a19ce30971421c446438a5221c579410bd4745c4a511a5d83a8a510e4bc148811322bc4691d2324481ccaf11e25c4c88d1025483dd4523a4b4989991221ee579f61322acb50932de4fc3592d10a2ec89903216204588859d6252a285d96a38c999860bd3dc5887514a234759132ae5a4aa93323a4b4719411f65c89388ea162ac988a18893dc625a11192eca2933202232404bd1315249681866759921c0f4a12d20aa5e840b622ac28440a5e2265b493aae0a1ada4c495a163dc4b8ab1c64045da8a9488e86311240489896a162165a9522ca152ba91a6384b4bb2323bc979252de4a4d7)
(k 9 37 0x4a48088f12e2449389497a2e4669491524952f0bc933256394ae8711a65248926e51c5e94525a24e4bc808979125249595f29651c9f98702048717cb190122c7294912e2f45282991e9f89f8a10e54cc96893ace58ca493e302af85e8814bc4dc9f92f2da5e450897a922f55742c404ab04389f11e44c2f89711649d0b10651ca7885202a28bb4a41022d443a52584b88bb20240ca90a9112b48b49792342345e97223a4a46994711349ca492b2be2345da7212f25a474a38a111a2f50b0b52a4558a50ea55c5d9394c425289894a8e49d2531c28671a762264980812ba9f94b25a8585a8ba6394f2a2404818b919a2f4938969761d49289927624c59a3221640427e85a3a264a892527624c939d612f44c5c8bb23a9185252f12f4a45d89797a8d8b1137061a32519571130c328ca78bb28e948bda4a5a4758948bd5144bd1b0a39769d854847a162164ba662325a8239370ce23cb90a91572528988992e718518858933345d8af152968859192364a45e8a915e91897a4e12959c409a62664a43b9274e4ef0a79161624b4669294644b52712d40cae92f15d48c8d881aae28c34c669031de49d3311a25240d390b34c49d84c92d2e42e427d334740e24892924623a8197612f2045496711a4ac448b92c25e4418ab29e514819713124ec9c95d15d464c708119a264a48b92d418e4f8bd2be5144694329e2c4c489116a49cab9712c24c4978b919a13c5793b2464e4fb103232474958b31724a5253dc17681851a3630ca88892564745a8b313b31c9794125224cd7))
(br 151
(br 142
(k 7 26 0xa12065e48131c388bf2264044a8770a74644688b9790e2115311175842f2aa922049a528b9792e22c8988bd1843dd251255444a4aa912152464b508ca669c825cd297a7d88c96222e6b84a4ef0c626c469390e21428d8fb20640424d19162618cc89111a0840da2259908a24c7d8b56242f4a92422c4b9)
(k 9 31 0xb2a2e4cca922a584b897a34cd095113a1843a8c31a106391f32a244be97a408af10a1868a8a920245c90a3217a30c54515202624758a11ca554a289d12258829d313ec2a48d1215e4394589121024643985908a234d69a1186184508710ea35c4489d322654bc8a52fa404990639175944e89715e5244c8b295723e2bca18ef1a61c44297e3dc2c8a9494242449491de55ca19271360e424892932204aa89d122668b50235452aa685651192c42c5252f24842f549112214b9029c28d192f46b8c7172334699271c6574998b5594988fb2429c8274cd4b409113e2bc398471363bc2bcd323e234991172262ac5a98e8a93929e23e818a503d2ea514bc92322a50c46a02122588d71213344e4264af24e38c518ef102544588c72425e880a923ec31650c992e626c5593b2c23ec8b91329e404229511de334718b11ae12463840a929686684c87338c6b84c9152741ac719861c67d8a50892c4a485aaa29283bc3acbf08f34c2645e95e31c2ad471ca8a85f8ef2c42bcfb2922949c872a5a5c8859992ba98a8215130ca087512626cc323e484a791b5547b86124a524b28a71ae2e24843691e25c289150a51a6186638510590da4848093e0c334c30d5709e29c909ca2ac1689d12e448a48ba085554b29252823948085d0e65f84e9625141c41c4752f41c4a905e86d1362f6399264cc4f88d8ab95e6185ea8a35c589320d6a2e112859324e4a89192922c490901334224b511728627c4d829d1711217c4989d13e294f71a630c518618bd28a4649d9de1141525e8c326446cb509f49c1c6112db98e3bc2fc9d23624d1304e93ea7869a3e1865882f863a2646c6999a3ec59428c4f88530c4b49b13253c8d8999ee24c7786197a14a5f85b12717c34ca923e17426c4f8e61464e86396a17a588398933350b20529))
(br 141
(k 9 30 0x11e0488892c46192119a4ac528d72764951911a34c549390b22d57124e2d21645c8a945c25a5f8711a6234938d714a45cb49252c24e49914f0a929e9196f1a657c9f85e8a92725f8a3a0227e5385fa4e05e91a35d493525845f92714a55454a2e0812f48ba6217e8f88a91f24e45c2fd31202232d088d0bd3dc2f9791122325c89942d650bf1172f4af066a164cc8b9de459691174cc909650b21b42292710a1c45983997e2a44085f93249424c58855454454809562165a84789915229cbd0c3a166988a8bf2c61569398f54c24e58a8e2a65788589892b45cc305d93f42c278bf12e2bc2a48594725a808519de1462fcab84f2323bc928af54c5948cad20e22a4618b31424ac6694f11228c5d8af14e5a822a422ac871171866ba5202a69497e8f8e3114938b1043a52778d31864dc46a262022a2578a1a2e2729b85ca4e2cc2bcc316a42c4a45c9212a22044fc4fd0b14c558b4a0625442d711624042a9392fc4a49b8b4a2e4cc7b93b24a4e4ef02724a3bcd30438b117a4545c933116778d344d1d)
(br 146
(k 9 29 0x45438d031768b8bf11740cb8845d1f57c6b84548d2ec49c81165296cc89b0c734c224ef256a0840aa622a18e0bb3bd170ea4b4ae99947c93a262e222eae885102484a5121052c89a2e594939122fc388b92c2c48d726234d470890b15c45c8a71ae40c2c93114a9182e2638bf1362bc6b9471dea0af22ca10245c51c588bb24635c409791ca468eb13a21541256a48a08bb0d626c5f92720657c30ce34e451c44cb2a2e48c818d71a65e57d143226998638891727b95108114702d9ee515172c4a9915266545191520ea2a4698c30a71323dc54a2e3bc3bd230c7114454bb29e132598cd17e22a2fc508cd1f6588334f72f25f4b49654641d4a98b122e18e4096544c2ae898c71ae28c7d8d347c4cc4c8812e228ca54a4464a094b2ae1c4a883a9de38cc289b0ef34c204bf26e27e8b8a71ae49c45cf71270e32e450c6d1ee26c2257126646411236aa223240a0601acf7234318250da4cd651764a4a90bb2c51d)
(br 125
(k 8 36 0x12708983aa2a948972065441032bc4a9710c64e4458b512e8e8c327648c8b9c6272a390b057a2e51c9c89908925c5c8cd1a648c8191e15e4e8a59262824e44c9ae28e40d3309717a58a860bd42c81857a3a34c468b11662d4669ee117262618c74a44c94f19a2e4aa95142c9992b04549c9697724263c918af11a10b31d530bd13cba87b96235c8199528e4ec2c5132829f88b88913f4544e899246474279372a215e938f716235d5710b0c30c68b8a19ee55c9d8a1a4615e1794f09e1dc6b90316249c89abe29c2944693123a4f8a09392fa624908a19151ee4cc85a3a25c4e8a793235c9f8a713eb08818579a63351f)
(br 161
(k 9 30 0x22e8c8bf2465a4b89552762260721aeb2a2e4ccbe88ba2a30c7790b2c443845cbf18e2bc4390b2e42242491a1645488c9321454545944c51714522d1911a22e58953276262b488cb122a28988b9152269392b10b47c908409892a25a4588d31d626495921202618989192bc22e7ba4615d465711de5e8b523e8a9331ca22cd09012762f44e8b10da20447d890af264a595111349c31c4b89b11628ca588f0954cccc9210a651cb894f15e718a89d612e9585251548c2be759272a25f42285d126254b88a51624cca38e35e44848f8d317a2645f8af1992e4bc951266818a890317e48d0b02c88598e408d74c5410bd24623e3bd1326230c5a9334e451c0ea5250b2422a489ae24e49190122a4cd2d12309b0419ee31d3f0b153c439471862cc57a2e3bc2c5151461de31c5a8a32323dd2b0ef54c5f80f51710214c9992b2e2a082c51549c1145489916628c5f8551a649c778af16a504a9a3e10131c4e48aa8e3bc5989b17e24c5d809c4553c5a82bcc345c45ca38bb4cc5143a88925c115270bb17e58a2608126c25a4d91e11e5d8554c728a2c45f08b334438ef1662641321757f2fc22c21cbf53c2fc63aa618e3dca315113a394b194b08f31c5f8992e24b49194f5041265f96a2ae4fc968449de48cc304b11322c4189316628c5889929e3bd1f42c2fc619ae9486385d8bc8b10ea5449497e3ac5185088931c9191621621cef0bf0bf11624c811765a82384591931d01014c812d45c8b145428c454af0b931c5890130c2ec459ae12935c6389b4cc01baaa26c418b545489b0e5c4818b895222ab089daca4cc5c53f2024c44a91945d1d)
(k 8 24 0xb33bd1f18e34d1d0d34dc478b531a5948c9330d318e4f8308d32fc80a262829583bd1348c7b85f9131863bcb88e313e4c8d70a529c9381aea0a464b48c8751195c4464488891514cc6b88f91a27c6989b06131c2ecc347423a49c71a8230c9b8a0a46594b90931c62ec9d95f11e55c7b89120248c63b121850bb25469a3a2444682897a484144611655c4a716a16a50814a4ed19594990af18e89a060619a61a64f869aaa51419c992ae5fca9893067544438b50a11de4d84f8bd49d1311f3dd29))))))))
(br 81
(br 136
(br 119
(k 9 27 0x69848c3a9a64e4488a72648e83d0d327c418534bb2342e4ab0750fa2344c9621320da5d8ba1425985092e21230c9088b25e46c428b32462bc8a9ae1564a85d83e96224c5396a16a2846b91d1061d48c88e96246c8f8911c62545590223e93820ca712e4086511e5888711927c35cb30da0e635c991431c427d0910a284162b19372964650b12b2742c85a957296b884a8ab2324884fa720ba8e8124b12ec1f44894310a1c42c93912a29c4c8a11d45aca58a715618c4792922c6999e2aa0b25089c89c88a4643e91f2644985391a0ce9788fa2a1063a8a1955204464b11392e46182087d0b125e949492322e40cc7116f08c4a49ba2a0fe2841197125e25d431510ea578388b926e25c0889b4f41fc5913527250447d3d2544e42c926212464424a79632865555717221d0b0859372eec58b131250c21d4b21234ccf0aca9e4e4aa8b11721725085094e08d10c558b90c4e34ac1f48c82856b4e45ca3a1392d45888f0ea2843d06712e29c618a10a746c8c9092ec1064c8af29223c5c8d31564e41e9091091d419c8d10925c5091d244bd)
(k 9 32 0x8d17a538ab16a1c693818d190bd264b10bd0318fa588ea8f91916a1d4a99332ca35c9491d61423e4652f19c0c657a8617a25e234599551165891e0c62c4b908d45429c438ab24c4e847caa9392f4418b523a1742285706650c49881156252578fe15e1b44187f0fa2cc8a85991a2042bc871564cc5e9a619a11a718a797a20c5a9331c51b04ac712f4478832664745988c9020fc5899e07216235c5e8871560cc38a3615ca09570c648d5d09316a2f49702c42ba3611a84a9e29e9b94124a1225393516a2f44e88d86b91a2c44995923a5051f2be2e4bb0bb1352745c93e2324cc84925109234c713603fa4e5e92f13617c4793d2ca2449b8488a131c2655915d5bc18e8f92629e5889d11f1632c4cd08116447c9596623a204b507d1c653c9708f98e5d8938d31622ec9f133212a184c83397a2d42d4710bd5bc58841ac62a2958d30b545453c53a6614f4ac7189b25c174c70b325e938a7a3a2a225c849761ca12f285514dc544a590926658c5384389b26e29cb28952b27289d021d4f0e64196a27c668959662569385e98e4099e8584d45796d0b14643894317634c858cd17a8d89313a2e44d89f30c19a0e25e95e25e4793b0c62ac438438a598e504589772764cc579390e215e69a3e58c31d1d0c716434d7307f53c4181d4cd5744688f8ab0fe4bc8e8592044f89798622a2bc639ae19a30c4a4d726430c6390b2b22f4338990bd34c973ec0628f846a3619c2c4b515127c8588da4e0fe4085a9160a147d090b12744c84c9a60ea14e4c9720d72c4478b94bc1728f95e23e23e554858bb15e4744d94e5e8338d325e46c5e92e30ceb))
(br 141
(br 119
(k 8 26 0xb14a45c8872462041728a8b10b14a4c49312fa5e858abe21217a8e93729e2d4909791125245ca5e1764248d1294644289193225e5294d26a334554554a711a294be8aaa9a4a4548471a22d44a45ca3a0e63348e9710e263c978931c64b8588be0c229cb30832124cc688a529a3ac2f8891724784744d4972f45c9332462cc3392f0be3f84e2c49994f1774dcb38f70ce6fc58d5f14963c1984b0c60964b83f87e3125c49691e26629e4ba5211e468b094e5d81f45397a4649688b26a2645a90e8588e93329e2645291911a5349a8912466985e8be9091324cca19490b125e9485f10e2bd1510a49444894976266698a114a2e46694d26a95894a721624bcd7)
(k 9 31 0x5e88e8fa808b113247caf93d2e64dc719192bc49c830bd272404998a548c55854909312484a492b21ca18475272022a454c8728617a858578a65cc3883311248c558834a42f85c4bd0a724e174528b14a4b304887115242c529334bc8f0b525c4bc939a629e2ac528d12e42162342f54f1064c45a9631ca5cc4894e294588979034dc2f85e91e4cc8094303b92927a49c5c95e20c3a85d15621c2188111a50c9989796254c2f92547c4baca15e6685785e8af47c558d325650c598971a25bcaf9252669a84e44a50129c9e91d1a642447935126618949764ec4ac819373065bc2f4e35342325349484cc8f50d4f31e11ea888108f2942251d1322865fc4c9510c34a47f09492355d1504f2ac2ac998a508a4942c5152a4544ab9530a72a42ed1d14d4dc8c8995bc2665da3e19a21d350a925223c668be16f30d2f0a72bc23e8096612f454558a513247cb514315247c5da12276939ae0bb91e57ca684a48f48c469212f49c82cc4797a8085550b2e429e5ea062e68e85990647c558b28e30e20fc3b91517254c8e8832be49d3b0a517c42c8e9032d42945886884690e15c1f91e5941628a9514944a49716a29c8e97623e29c3f8e34d414e2324a4999230e542c8f1721a28a8689225e853a562ac22a5e90b1dc42c538d12d42fa5e23250c689031664749b868a465e49a9252bc2c49a8470c64a48091d35cf7))
(br 146
(k 9 30 0x224cf2649f0a8a2a9589489917454c6194e0ef1c63ed152ac3441895e16622867aca1328f88c87d9866b85046887d2ba114538ab454d315231c6683f9721ee2d4e52722ec3a8a129a2943ec48d1f2661393dd290ab1d42e8638cd204958959294bc5386395e25247ce312f3ac2e4990a91326b89592327634c8f99e276535270eb54c55cc31532564bc698af16a5dc27cf724e074ef4243ac528d119a3ec3dc811863bc8d02467b94133c33c4d9194a4b489f11a1ee4c8919862247da2a4ec15ca90bb47c99927172334a68e32c4224b88a94849a91d07199a2a468857d232fe25cb88b12ec48c7192d0c62642f88333c2ed430cf4649389b04699e2467b8a6a6647c8495135c2947b8e31864f4a894f23e2853914e19e2326b95127207e5789b94a2acab891a5e47c4e5270bb1c42c4a91272e42945498e15725e57ca58fb2760994926e264548c724649c7b8d7234988999869a82a4450450fcbe8d712e3ec9781f8b931c3dc810bb4c431cc347503)
(br 151
(br 133
(k 9 28 0x3bc4f8368ee4c8951355c4584d10b15342b8f71024242e4a509945439468a521729384f92913629c670a725c4688f0ef2823449394927a2545089914e1cc544ab9332c6296719151ca25c938a7092284b11292326687783e93e8484fa5a1224ac688a111e162538850fc2649b33c2d68f9192ea3ec5a9491ee124aa8710a8962959612123448aaba4ac7d2aa264508b92a28c8b912b4241d5670aec396f28605e7d8c39c61220d89b9a206a478958d133c4244f12b2aa8f84d87529c4f4b19152663eca19492127281f48f21238ca484f0ae47c4b8c794e2e54f0f71f6938949d65e895963093abe52c9b99e06a5384919a9882f4469373dcb38a12c649c2f8e316225c14e5e8973bc7292d2a40fc23c6797a58c759271524c44f9a630e26aab993157454bd84f9d616c91933296618246052a5b125bc9b92d11a2944b9312a23444299e334618771524cd0109498626c4a4a72ba14e9588d2061412f43a85d112254ac88d0ca8a853a4e2566242f4a722a6845c8771a627c93a120afa1239a3e1ca754808774ccc7)
(k 9 36 0x15614e2244a93912227c2e8a11524a4d3050d41454d101b94e2aa4d8d328614e47895a4622a2c93114314e23d1908f932184539370eb24d154aca789b266244a494111f4e44243094f14247c8c8a727a94869a46778b8819d2b0b223d1515c14e7b89b2bc504ac93b1727287b8a7484bd08f8a708f454a49212f48d0f723226ca185c8be232be9312664b44e8969de4a4a509e9de48d4d0948d12c25e93b1123ac2e88d18e2bd1d0ef0ef23a5e8ab24617a759312425248c85ea9e2bc3bd3918e9382850935c1524cc4a8590821844d88d24e2d4bd15e50447c7793327649c4d932152488890ab1325c89f342274e326a01fc7d1a24e4aa97a4d4908a1a3e17a9b80a4bd12e509310772ac8e89f0992349182bd8734254c6893b13e47c2f8ab5cc424d713a08f14e26cbd11a27c2f8d71a2549513dc75a020ba2e4328a91422944e88d09a1523e86123a2d44488129a38cb10b533427c2f4af0bd34c4b92719a35cfb0488d745435d291192949c89b11e12e808570ef21235d230ef2349687793a2722f52709917c2ea8a8b5292588808bd12a5c4a983f2bc4248907ba565084e9c61571773bd151ae4a46990147c5048ca421621d4a726a2528e88499a2124549a8cd14e49cc733c4f41314acaa8d729c35caaa66126a0a2a266a189eace27ac38fb09d2bc4a457a424dcb790103ba0255ceb12e31cc30b917a164998811625746792729a2469689d2ca1c64f93d2ce244334fb0ce5443dce50a70a733c6392713e1dc4084d9ee14e4b8588f73ed1d0fb2642424d5014dc49c334fb4242f42e54307d4d4234892f26241fc4684713e4b43b848902848424815444d49c92d67c0fe5e8c7574424575352024c87b87e0b2124d08911025045a8f718e9885e84798e5482f4a90bd19ea894e8f87d92330d03))
(br 119
(k 8 31 0x177474718cf2ba544a58bb2c65fca79332ce55c4b98713257cb894d26a22a7b89e9631ee1ee41899a6a52caf9230cd4b421cb91494c43dc5892323c2ec5c4bd29a8485e93526621c388cf14a4ba164e543067a2a6b92104488e97a35c5289d1c633c4c8f729aa1a4e2ac5544e4c310634c5491d0870d11741fceb1622bc4ac2e9231f44793918672450d711395ec42d4d23a5e820d0b3341148a867a165988a9ae0fa224528d114210c968d714e14a2f45892123a29c689ee25a5489d2ec55a520b24f919)
(br 117
(k 6 24 0x15714e23d7309927c27c3f15249c2955d2624848c9530bd1664ad1d16215e9b895a2a4ecb094d05d858a8223498a864244f91d2562a4558af14e14a5a89924e6b8c31022a24b90b)
(br 161
(k 9 33 0x8d31c26e2644485f52c33cc720618e339c62c422cb91a657c9987f10325cb18c3067d3710e344ae91f22a30caca16232b084b50b504b1885aaa1192f45892225a548b92724848f0e312e4553b05aa1695855d2926a4e49888b25a19e9096327634c18e81a32296b78678ce29e958b11522e48a90619e264589290be4b44cda728238cbd8b52724848e9360ce53cbd9631a64e49093b266454b30204cf1628189b16658c98929256938a791f05226c5995f18655c959272525784ec751ca564a08e31064ac9c87f0c195e8e89713224c4e8b126a7d8394b525a282624bb27222c7d8968b14cc2c88f9325244cca910353447d3708c91d29a24d032bc2bc5494923222cc7067a3a9392b1864a44a5151666b82e68f98e5dc5e9332be40c57d0b26225c3f8c31ae8484b45a91542c5c93718634c9ca46081505152de17c6b8a49629197f29e554b195127217211e48cbd1628f858a5a25c9882468aab24e521266276938ac91f46448c23c5c94f1ae31d3925a4cc938b119e484a5099232484b1951262294bf93329e49cafafa0bb2822cd091ae2c46789da4231c4b9375c44eca795f0be7d8b28505092f45d8cf03f4843451513a21417a478ea16617c990b290258ca795f1ca4845d88514a1c65e96a17661cbc88b26653c8f96218e2f4fb08a99e8ca5223e17c988a0a464688c884a46a68a98b118e2eca088f97a25c2288d26257d3509c8a92c25d9271324cc5e8fb21226c33c7f08f344484b51725350313725248c5999f16a2feaf8d1176252a785ea561024193103f25c2ec25ca517c55c5889b17a4f4b098718e2cc6052326a166968bb0b30a420d310be26e1f93311557c4b85aa0667a1613238c478b923e424484a502d96626c4797a0e50a49b9f649c454d707131c49d4d1214d4625031092529888d2bcf7)
(k 8 25 0x17a9187e8097326e33c5d95f0bd4ec2655d29a1d433c5e8bb54c508808bd10a57cb89534849884511a2e4f724e24624e625410d3564b995114126c3dcaf0f731c49ce32622768c8a709194a2bc6395954c4f48d0c495959c9e95529623cab9772fe57ca0a9a2aaa78d74248e814e67a6a2f4a689aa324c493871a7615e5a8fb26e26c504d11352ba61ca697507229c968632324249b89b262638679311363dc9391a14233c2e62297a4c4458b511f3446c49b0633ed1d05d94a5745389891a2645a9ae818508388891321673dd730b318ea985997a848448b55046b9371534848ea520fb35cc3))))))))
(br 71
(br 136
(br 92
(k 8 17 0xef29cc714e2ac264bf47c2accd26e1233ac9f09913e4e8a495524646c7798517a8588f90b186234538ef2922f4b10b29a610a488bd0a72745592345450cab9510a74e49191b216418a79770ef4dc4e9331060feab88718e42ccf0ef246454929331f625e9b8778ee18e89883236b187d89109147c264458a74e463848a2a578a184ecbf0c327463a2a25e6788d2664651700dd4311a33c77a2e5448489b8ef0fe539de07c8d88b14e2fc4988318e1c43488a11623e5392534c19e8f92342c46c539252a24e51904dcbf2c45588d19e2983bd1730cbb)
(br 88
(k 8 26 0x4d8ac9290622546913a1f4aaa6e5d8d210b4a4cf0e52aa4d885a4622e718859d61431a4fb0e533433c9f09129c1432444d8d23943ec9735c33c2ecd75441ae3488baaa9784a95e07d13a9494127622e9093708b48c9789f15e77a9212e2ec6688b93a61829c3109235cb693213a0f4cc94d2521244d83212310b47ce512335c5991323623e5f840aaa54420c6b9861867789f0bf1ae30c8f94119a5daf213209f1d427cef19a1744084d91f2167286b9862646912a29ca107d91b1de544d7142286618193325649088116629c5248323e274132579ca468bf91b12935c92885ac60ea594929590ce02a8d23a90b2ec4f8a723e33d330eb30c205512968c89485d8579ca2554912906412831012194408a10fa20c8c8912f42aa274bb0b629c4082987323235c7d8a727c418351222f44c88d0bb5e423e8c95e15e2483f89d28439)
(k 9 34 0x1290922143f8d711a2444e8ef29e5445594e0c43e89527226c2e8510e216422e6195e009a90b362444a9331c4728530c221c538970b61de848d20c3252348ef0ea14d0d2aba2e2528588582314c4a55106122e3f82caab8d2928ac9161ca8484683a89f1549488fa1618e498ef15630c4589713c33c8b92215645c1a4c31241a43f88b1c62727784529c2367791334ca103bd171a4538871443bc3a83893e24c438fa5d88d10e4f4858cf1f630c2ec9d0121244284856129c07a3aa5211a2b89102a9766945d09f5d42bc699565085109a194848310da1f43902164f8931c46915e21cbc8392125f8164bb25e34c2ec4f8d22bd4916603bafa5992f28624a5f84e92e5342285d11a166728710fe22c55c6991f1de1145f95e17e3a9391ae26cc28951564c8318ef156409190cf16317630c489554f43e84d09545434c489de212c884089145c394489361062ec978b312f1143ea5232a0889c894976248598a10920dc228c311a1f48a9595842ec712320e32445088b2ac12e408489565f8124a1232654a70490912ec9c91918624c948a72bc2527289126e3bc3693310642c4b8cf0cf2cc539325e81429c91747c998d7046892a2e2bc45cab12e508750712746997624423e5d93e0fe2342a86325e2bc6394e5246785589f2cc33c810bb19e31c57a5216612234a3209d23e728d72361b4759331062446789f264cd)))
(br 141
(br 148
(k 8 31 0x15245c4f52f28e348a3a262cec2b123acab96d12644c4524221ca488094725a495170a3a5e8a97e2245082a4692ec59469a7e0bf22e53c3e97a38c5d8631421086985e9525385a480b126b85e9ee17a13f2625f84b976348a3a2a22ed789d15e4b54312f12f2f55105f87d0f72f58925e154318439a64e44285d9ae1765385d95e5443082a4bf2742f4a11122b812cbb0bb2acef0aaa2a6887799a2d2598898454bf4948094d0d715e27430a2e264b6844ca92f42a8970a929c2f4f70af18c24a24a8997622c4c8a722e7784f45d48455c8999a17e758a4aa2588549791624542ca5ea662142c5250af34c2f4a50bf44c35ceb0b133519044a8e23250cd71c62be978b30d72fc968d315744cc305d1010ea2ecbf1ca2847b8619a222e968ca8bb29c7591f04b976778b38c334d0b)
(k 9 30 0x7589d1729d9330bf38c3f8930249761152e25489ea06404a897e176918630bb1fc4cccd1722bcb10b129c554a493d2a20e31a62bc558b12945089d1524f4a49155942c4b90b15f42c4a70b123466a5e17e1224c933091144918890e624c7288513a2a4598d32ee55c318a110e2345c8bb2fa8588aa4a48c9d96229c5496d1c6404a79552c24bc99931212162858b3143216574ca92f2964ec5d955266164a396d3122e42a5152925f88a9325f46692d2428b8464cd26642cbe8489764843687f3dc24a5d90b3bc688549370848af1422e88d2ba14e5481c848a12b082fca91c53109251c36285a7a5440bf554349472ca2bd1529e1a2a8ae217e2bc3988591f2669e88aafa3945393222e9182a4912765444556917d27a8491716277822e8a9527b82654726e3dcaa8e513b45c459232e44bc205514644bc4bd19102634a187ba463bc48d151715a430d331332ea9d84ed0925e8b8ca85d4c44644550b286c4a9223213b5748bb1250c469311ca6642e9550924f43dc8b881524b48b9484244688264b888d4bc538551424f5090921b49996934222c7b848a76484728389764dc77a725e8578489432eca890912630c4b95f02a4ca8c31a2579512f46ba5e24635c6897711a5b4a88c34dc245690c34cc598b91a6276778809d61de24c53cb318625d0b0bd09992e3dc559572be35c77868952988eb19a224b88b91321869696924a2c5171330bd1864e52f44d4d))
(br 151
(br 94
(k 9 27 0x246849bd59d312ee38c919332763bc595134e4b8a3e25c3dc898b1a16216a5889a664fc5c5512b28c842c898af14e38c778550b28cafa139464c48e31475344fca8ae2a480744c8491a231c618e35d4a889750409a4c4a8a3e33c7184254742c31d6312ea28858bba3e15147d311c63dca49714f4534b110915f1a69ca52212465171472262bc8b9293ec3ec1b52928e262ac8992261229c877172aa815eaab1a908a38555892448c84c857a8e5c83e83fa8e54848a660ab1d4490d12322e4578a7062132a3ac60ea2bc559a60912acce9173324a43995507d2a45909115e2522a54713233c710750f7172488490e245cc745429e3984ba6612e33cf70e3266558931412422449e93940c3dd2305f92e235130451422a8a715730c2a4ba89912338c55d4d092132132849891ee48d411175249c89ea521390cc8a8b118638d1908d0ea9095e2be654998f72864648588d276284538cf47c2843b97512e29450cc322a584a686532a4648b85086a07f28471071254a08af0a12440d47d07d33c5398e1a2a8a022921ee25c8181c47f1ee3e93d2a4908c72160fa8481b97224c45ca10a1152299230c734c12e1b99e25225cb10e310b34c991f60da2e45494e04094a4f4c70ba3ec9190311a264588bf30c24c6997747c45c455131ee4648495f1621dc16d5123e3ec1d43891a40c69844c9928247c7b8a929e40c455172ae29c7f0492329095e2a246444cd34e4e5)
(br 88
(k 8 24 0x1ca5343f899a9222e6b8892a2454524b92b212490889a521ae7586ba4a23439447d5f1221f69088b9ae29c4f881a460e6484ae89146440d510af44c7599a0d2464898f71ae3ac5c92919c1fcef1dc9190125a4dcb19452964848c87322e22a758e311729c45d0313642c998d71de618644991471ae27ca4a4a404948952741454054128e4f44cd132a21847d85f8994a4395250c3226669191193dc3dc8c94e3bc404398e51f66785f93d29a48850cc32322fd1510135c970c4a4a0e544c85a52564d492111312242d79292404a9)
(br 148
(k 8 24 0x54a4a639ee54a26a38a709d34c5791712628e9e8610e30e32944f8f714e34c859ca14e2bc890a52844b450a7221668827cbf0bf42c284af1a245451c9d1d427289871a161844f9323bc1528b93b1d65444b8ef0ea2645089d35c7d8ab87f1f658c4d919266204718a721622628644c6984e8852ae24d0b394394fb1175c49087324a5284051734444c698a727c1ca8995725a4fc539211c69c8528c751c6b8424a53bc22e859d6618344294af2fc5d0bf0e542ccf0e52ac31c0fe57823264cd)
(k 9 32 0xf70750c33947b8e3294a497120216475845c909861948a85b23e3dca4875aae578698ab95ea388091712e26c30d395044f891152254226a682728c9ca5041847288a4c43952d1012624b43114125451d251010c654830d59484a50a51724948492d2322242e541122624a48809524551731c0ea5c8a52125c4a690b22e244ef0ef06e1fc3a8a512e578579470c2319332425e41c86917226e7786d08a8c6494a72922024485393e284c323e3dc488a927444c1d4ef1ee244a69561251d48a881a0215e75857a7224a404850b953422a5c93e15e5584f9522124b8910ba688638a535c13a0995047b93e13a3f9191a65c85ca721f6a689514214a34c4c9150ca3a85294e242429170a70da3442b8630ba1a4a48951422ac912e24046b8e512e67863899872844a32858e30b6214758f71172a4a88ef1ae52854a3e13ea09151a2266678951222ac8102751320645c4b9451ae4c84929254471939262404265250ea4848c88512a13e5489c9171394049d9511a612a75867947202968af9ca2824b469ae238c45d4310b28651caa89f2a20744087d08a3945ca2623e42c6897113244ca90991a642d190ae8ea90847d13494a50b281b8611c44c89ca32544aa92507a0e29694a1b4398728ea1f4428812922e84e8650b91d4b887d10a6444a84e93e4642285d15628e54873454bf0699724e455c4c9170b650c4048b88950447c80abe26e699192425784d9de1725649f1411a440ccf15135c4248f98e24427a8494e204cd))))
(br 133
(k 0 0 0x0)
(br 146
(k 9 32 0x28251d1f2ae3ec44c9711f3dc9b8eb0f719e295031151eebe844ca531ca68678bb1022fc31c468bf2a4598c30c31a4294638ea0cf2fc9922a848a19ae1761ee9b94f28e29c588fb11535c6189b99e694162b297129aa18549c622a7584fd4144c2e4c494927242469881a9a50c8986d57d2314d103594a78811861b49d8e3226226998eb18e8c9510bb0bb2c45289d23e1fc3b88712e52c504d315e4e4a893314e4dc6b8d119e3dc8a9de1623e94d0ae21c224692ec8a8c3465132bc318c31f619c8a96519ea386d0e22042c8851660f720655c598bb25c8314e2325f8c7083344624b491f28428e44d430b12649d0c497622aa3972232264989611722fc7196923e35c8a81769f8fe0f5651a221450c9d0da3ac638ea044a8aa187ba9a684d49ca18951c2c54329248c5394b1ae1ae7d8c70bb40c624ef29a1628cabe0f72c4688bf1862cc899570ce38c8a93628a1ae2bc7b92d1ca224594bf2c42888b1322143689d10e2e48f8fb14e344638812a42e44c91519e38c5994d18e2ac548a713657c8c8a15f41c6548970fe3ac578c318e47c35c8c94151ca545c1628b8ab1022645289b022cb145ccf2d21caa585897e06d22a26c4ca2e2fce317b3342ed3b13e34c9c85d8cf2be8482298e09f3dd3308b8811fc4d93913e35c998851164ec388cd142294638d330c50c284589864ec38852952186578b31a62acfb2a21de3dcaf85722e2bcb28c717e4fc27d57157544a08b147c2765d8cf17e4cc6691f18e9b89191719a294af9332d25445f93b1868c847cbb18e25c6b94126630c9b91922e75838cc719f1525d8b311f2fc2fd511ca45ca085d8c71c66687793a0e5152ab9620b151d1511758c186b399931e394668ab29e5ecb28bf1662c53344d29)
(k 6 18 0x1a640c5588f86793748cbd10338c758fb1092024653b14e3bc2e49f0af3346b87597e1412bc598b926e899010ea5349e9372663ac4f89b0c21cc688b319e3bd231a6468579370ef48cc3))))))
(br 152
(k 0 0 0x0)
(br 76
(br 141
(br 95
(k 8 28 0x2e24645c95d29e644cc98909eaca574c894f26658c9dac22aaa38612f2274818751624b44cc42d5522e33e3ac599375849e8438625a751c51c331a234eae824c7545c8c9330ba2acafad2106ab89390358c17229d6514a2c40d88593a4b44bd331a20ba8b9229a85990323e9284ecaaaca45c8c92f42410923e97aca25e9a93d2a69c89e8a535c5a48aa8654ca590b352634758a710e162459670ef4ec54d3d0da22645c93a8e22699849c8f90659c8596a0c320cb38ef425551472266352d09994345c89ac649430c979534e451d1909d1866b841a6a9485e53d0859670e29e9172764249393726a29eb48bd09d1a5552664641a43a85e9c69c89c93f30c5e4b108126a106388590522ac8ca5235d1110b0229ae4bcb293d13d42c47d3f4a42743089127e4dcba9612ca52899a2e2ca4f51512d464232b28d34e501)
(k 9 30 0x2344fce316603f0fe6183f8610924189b89e26a6885e9d614c4986b2320fe5c8d309d47c25cb30c3172294850d32442f43f92f12f38cba8d12a42323483f9863943e89123e2545c8752c4a711613a24461848a2e438599291c642c5494f2d447c688691622d4ab09a94326e1dc8192522a4444192f0973949689110e2d4a78ab1522e51723e2f88f9172aa2245084712a1f49492f08925c47c8312621447d0310e1cc4590912930c5a9133342f49b93524a2149694f2ae50c4489d1c631a959150ea12b1fc9783fa32618978bd2d45985e9351c65c89792916669840ce32526685494324624e3f9352d22cd3d1550d30b28891914a2c4948ab116494968b30ea3346893547c0ca5c8b32f245c8c88514e274968d126a2d491068a5e48c4bd3925a4a44e48a92d2866193d1a68095e27a2669495d2724949693b0a74d48b85f1662e28a8a787516a8588311f3345588a9727b89594e454d31065f44b88b14244c448579c63dc9989d152294c4854cd315e9487189758c2f53b1533445ad3508345c1a653a5e26a6685796a07f444aa8892e2494899151161d4b105c99a2d44289d0fe22c9694d1523450b05ca22534ab3bc1626194d31e1c4459470c340c4452914a11680858a9e49c5591f1de11a578f71662a4d7))
(br 151
(br 95
(k 9 29 0x10a14345429c1752d09d1728a853aae22a9e8b155442c89a320b2aaa5ed595845c5351294944d48fa061a69c82bd71172888ea5145a83fa1222642c44c858ea21644cd318b29c44cabac62165a885a3228e9a8a3a4e26a49ce30a58fe55c9992726a3acb18973bc29d9108ca269c89c89d1a68886983f95e8188c9272ac4e49b19c44c9395227a0ec2c85110a1dc2d85323e27a1362e8fe2bc33cab0971091fc968d315e498a705d0ca1648194525a16a295415e41a97a5149e97925a44c8c86d1021942c8b903a444444b51843e81981996a2a4594af15544417d0914e4651505a92e9d82c8688e20b23f8531714d41dc69a9e0d69689a8fa4e82983ea6a0d62189b1564542e86d1d42bc498ef0d2464858a920629c558a538c4d48c9152220fc558a92c49113f1a615519c1ac9125c25d7b26e0ea5389b8471641d4e309114e8b83596a1222d49b1561221224d84ba8e2aceb0a39d68f810c910ea2c4859352220fe8983f1c607e5382443a8fe298d308126c51c6349c44c718a74e42f075252465152964a47594f1c655d471454d459c48af65cc9d877aa624e25d4310b4b43bd2513f12e8b84883fa86848a59532861dd1f0e32bc2d4590a923e49c5790940c4d4ab09116a4d89e9352524653909d1555c4204b51562c494a222585890308e204244431a230c5649a9092224dc4cd1312e10c24481a1612e1f4c32744a8850c31225a84884326c14c47d03226214a90548ce6988f9c64f858d352ea5e4a396f27e54c9d8e311f52c99836a322ea9c899b1a0baa293d10b4b42163b8950c654c4b9d610b25d2922a20628e9f8eb2f62ac25d792ae898359360fe21419d5722a194538b117a2545cc9b13e54a0212e47cd7)
(br 97
(k 8 30 0x8a87f1374f4a394b06b3acaf14e34c9a93317929cd329650c3e8bd1622842f9171d61cc5a8cd0b244c8887726e7789491310929d3913312b2bc84857a3215ea188a9d6808345130d33bc8c8a109d2e49f04ad0922a4b44986b2323bd1727e50c19c9986b2868094726e34ca58eb13e8582ae8995e50c9a8d30e64cc8890b1a265d2304dd0b29c3fa0607f4cc50caf38c34c19c8b8b91fc4b88d26a1dc588e309742c4f9473ec2124a4a714a2c45e8630864049b8b52061dc3393614325cd7)
(k 9 30 0x2567ba2e1ee7d858a260da3a87d84ba2eab88c9c605b2bc6b8b11ee4f86b83f95e8884fa16282494848e540c25a45c58a2618c9588b8633dc35c4f13555427d0b1a23b83dc9b13e7788b90928a48c4d872a6635c4989f1561b48194e07d46491334528848972664049b9432324548b90b20624c938ab91538cb5857a3e3bc2bcd70932f22bc2ac7f0e627c7183f9f61c693884a060e6858464932064b845c7f21649c778d7284b501c4af1f49109f1de35c1c43f95625c1fcb50ee15e4989133438c27d270af40ca713528649cd10af1f638c8b8a514e42c77945266204ae86d1224d99e1de35c3390922a404529d60fe19c40ca72266985049292d27c4893a26c9e92b0ea6890909f394398a0926093424ab32208a93b19a2ac44a821fcd15e459446a724645388cab229458893a2228a2b253939232574888ef14a9a87b96a0d61ee4d8eb14a4cc26cef13a15e499351f64444945dd151ee3eca790929c3dd372761eea6853a161de42d2734c34c9f86b1ee2069a87b9a223e4f8559c64dc4284fc9129c28a9a8cd62c23e68af216a2283a9422065786892b3ec2224892b11a1d4a6888ab23329a868a7242427d2528e2c85287526c40c4f86b0e634c9a8ab1b4cf2e4548074a91722025384049394e4b91323e3ac19c0fe338d61f43989e8910ee51c8a8290b64d44b919139234548654043895e12e2aa489de066122578b123e4e42bccf28e124408972d40cc5487707f2e45903b8663ec9384910251440c5c877126074a717b44c9985c92931a4e49994a1b43483e913222464309651f64f4528b12445a9ca14e1f48094219e2042bc7f05925c938548fa44c2988a9366982325785796a8a8b926a15e888fb2164cc19d1707d24e3dc858fb2ba204a293322e2d4e509b3bc508938771f64e4a791122e284118a51020ee4d94e26a819c612a2845a9032261f48a90111a38c588a94ecbd)))
(br 136
(br 161
(k 8 20 0x8b13aaa93308113a9387505a8fe9c85a9625f8a109133cb188ba5616a728275272cc33c33d9f0c62144588b84e5dc1b8bf0a097a778a09a654c4695e13624c0b9370af2c4488811065745a99a1a633c958b196a2568c8750b517c2d4cd038a2e7285095e17eb892e0451f69c89109142c6989c94227420ccd11a23e34c9397245c08a778cf2823ec938691223ac8b90b1362cd2b21c4a49c9252464cc578e305d4acb18719ca17e9b98624e16233cbf15e16a4b93d1de22e5988d0bf30cd7)
(br 171
(k 8 21 0x2824a4999534a51349c8f8a988738c2c4bf2f44e83f8bd2e47296511f3342c41acaf12e58c598719de2fd170bf0e52d44d89713a3885fae20ce07f334b12ac0fe5a8b316229c2fcb92c6394690578fe21c4b89a92729c8d0e524e85815e8f94d2766693326e1c43387327e2ccaa9151d626c7793e28224e7784d92b45c1fd7711717eb293f09ca6a7d899a3e1de4f860cb50ee52c5e93313629c5c8b323e8599e2561de8a93d13f44cbd9231f638c4ad0b0ef4dcc30fb2662cc8f92717e3acd7)
(k 9 24 0x8599e0c64b87f13629c558af05d2fc2f45aaaa0e65c939199256254579372765549f0af16a4fcb1aca12e469131652664dc9d8ab1662044b92919e3bc8989f216698959391d634ca593317e618589ae08147c2bc8997e454ae8ef12b33c13f2fc8719ab8854d0b19e38ca726619e728939711de7583bccf35c35c7312723e1d6898a71f648c4fd2b13f4cc42ce515e19e6b8ce17e19e6b92e1de4fc9d89f9ca18c8997111a57d170cf0cf4fd630ef12b4242453f24e16a9c8831ca1ca539170ef58c19c6787f1cc19c8b0bf4cc4ec972f419c8b9551132bc4ccd71d654cc310b17e61c5055f06744cb484ea7614ec18fb0a75cc1dd7b0ef22a49d670b958ca989734d930a721622c47c7f15e2525f89a8ee4ec26a69a4e24e719330eb35c2046b9f61de10243a261021025fa6e12e2cc57cfb1293acaa87d9a62bc2c4ef0679de45d4112b54c4a4bf12708b2fc2fcd31de33d0b09397e34c9985fa2e3347d84fa3e898588679f63bcd70fc13e5f84f9de4cc159391ae4ac578fb30c2bc42cb326e25c4689b1562725388c9371c64ecbf13f2aa2c87d8ef24e5c8539172666182ac591668985a8bf35c14e8f93321633cd319d7f1d4758cd06b34ca78678e6124218938be1de3184e4a74cc2fc590ef4dc47c999c617e8984cd2b45c126698751624f48f91722aaa825c912f42f42d8cf1a618ce50731d66b822cbd0eb10b2ce2c52724a38cbf0e34542fd1f2661a629d3f09397e4b88599a1cc2169b9271662bc7799e12e24e5f857a322ca228eb45c3ac5f8af1de6b87e13e0ea1142e4d327224cbf13729c7292b0be3344dc438a71ca27c6695e12b34ccf0cf4cc47c730cd35c5309399e42c49cbf09d3ac5585e92622c2fcb908d2bc29d730e61d6998a59c61c642d371632565541cc8d2ca8b88b9ae24e69877a263389d869a562169f93330d6b)))
(k 9 31 0x1412ca948d317218cbd94329a7d899a9e4dc4d84f99a2125391f15219e718b4a4e2822ccd112919e20c4597b14e2a45992735c4eceb1860d747cbf071aa62fc6194a1ee455190d70c34ac8a9de09fa32b89851ca2a45f9624d427eb881b8575194fc5a53d29618691a6a2fe3956119323225c508ab1526b4998c353423e9fad60d748c630d749c688a508fa6aa0891ac60fb5a49394d163504bcaae23235d431271194cc9b94109f3dc9ea7613b5350940c27e48cef1a613e6684a5472fc62d2b0d31dc50c9492e58c7292744c44c13627e61afe1f8591665dc4d48d06912c234d12ca5042cc538c320c0fe729692ca186418d11294ac5a52716923420cef152ab84197e0b128230ca387e4a4d705c9ee47c8a9c93320ea948a50cd2d48c8692ca1652d45890621c2bcd115211551cbf12b2cc40c8f9ae0d65143953f1ae22cc350c30c114af14e3dc558b324e5344d93523229430c579f60ab33c579721472bcd114747c30d1311f40c2bcd715233a2e15e17e9d852850cb91551c65f8af202285351a22d5030f71a6998a0a560b94d49f04d57f14a5ac67a02ac937101232968a39012e2a98818eb5342f5290bd2347782f4f72aa22ca28578e51452f459a5212938cb50b32342e52d0d317e2e43a8a73ac8c89995553450d034242bc3350923234477a4a1361ee6988d1721ae818d110949cfb0f725221249c818579ee4cc6c49111a2cd1f136122778849f62155701fc9f0e21cc6986914a20c338874a45e87197e1d49988c97217e808b309f97e4988d44c3dc81867a3e2cca39370fb23433cb513f49c4fcb2a3214d424cd0bd18c47cd31031d62ccd712b23e34c4d8b34a42342cd013443345e89ba3e69d1311f3bc2bc948b517a2cc419372321ee8095d11933c3ecd71dea1a4608995e949191134ec968a71d64d49b8fb2022fc819869c90b))))
(br 88
(k 0 0 0x0)
(br 66
(br 136
(k 9 29 0x22c9fa52244729432a246c9f96620c5089f88331c8991f07f2ac75863a4e0831a5170871242048b06926c26c599260fe21c31c6929c8d96a05d2cc8d83aa72698698a48d2778394a723412e598b22562d4348e5292164468b330c0c66789f1361429c8eb11a1648f9692361d4498c335cc48632861ac4e4cf07538ca889727a1245a94213d2845d0fa11a598951de35c8d8c30a2454499492bc0591fd1f13933c4f4690cf1269491b0cf38c2d4710e329224c948718ba578750a130c2842d52942c2442848d29ccd0b30b330c859330ee5a430c8d23e20c048348720a645c698570c221c3b9891161f42a8971363bc4199e29c3a93a1224748a9512f25a45789f0c23946b9390831245585909f09f1a4752fc0bf18e408d702249c2493934213453933252494b50a21c43aa3213622c26c5391a27433426cc724c29c910870fc45446b1211a11a7d9a61565789795f2761fcca94d2662d48ba3611a22c5a9de13a485551432fc26c498a70fe2164e4cf0cf48c18e50a9e14e48822aaa0da8d82c97e3344ac9d0c715e23a7d92523622c5386391a23a93a422161367d8af1d646c5585fa2e114554a729ea484e4d311653c45c733bc7517d11a29c8e8bf30cb9)
(k 9 29 0x1891c48b88b14e2d4bf16615e2d49593928e2cc9f9860c329c59a2a08a22c418ab33a1fc7b8af29a106404448931ee5344594a54a5222e1c6216358c311614e4a4b522a2cc5583492224c2e9510ea5f85492a17e2c8af1034e4484890c32847ba3a0bf02397e3a8ab14a53434d392a245c284c3474579490a74848c91f19a3dcb90498b314a30c85854ca515230c830a525a5b4a486328634c9e94d15e3dc4b85d19a80880a72948b934412e30d1d23445c8a9ae3bd2915e4fc599270ba10251c449612d230d171ca35c0b516655d1730c698af3ec4a5390f711454844ca91060b5294d10b2524344b30ba34c2d4cf1ca35d4d071a268c85497e4841fc449711023dc678a71ca2746b8a947c22e9499a2d244c8d0a91ae29c728cd1862fc349390d7205030bf18654c81a360812d44e8391ae166468c70ba2fc57a2a0a527c1085d27a184678d715229c4e8e50b2234534fb2845797e6190324e4fc55a264b49e9610894ec90861a364e4918e32924648b8d71293ec538f722a33c7502954145c8d841a2622640c8b91b186465230f71d49c8e52e41c66193711a55c9c93315649c5488194e14a2845489728e4a44e51316a1c69f894a662042051931c55cef1a11125048b92927a206ab95112e7b87b8d246c59847ca935c1d4394ab16a18c9d9410a25c49489713e294548a090245cbf0295032c25a58527a1b4b89510a52d4729291de67a3a92959))
(br 92
(k 8 29 0x13e42c848492663ec9787f0cf26c3984f9d60ee6691b1a61b427cc70aea6a18c4d92211a1fc458912bc234678ab92717e4f87718e2883a8bf23a5549c8310da31c5785a122438488c70912bca89952f411a8f95122a4ac999250a255c9786b08b2bc2bcfb2ac6548488d22e504978bd1567783a8c715e42c5d8ab01a4249e84255d24a2ec2487319a274530da23433c8b0750aa4f890a3625e779420ea2ec5789311427c4f44d98e1fc5f98617a1b41280d02a084a79334642363b84f0be19c5f9272ae4743288313623433c9f0cf142234531173ec4388a89b09a1fcc70fb2ac228d203693a4f86317e21cb291d21631c57985156244b5)
(br 90
(k 8 31 0xa089d136584088812564e4b189b13a4a8a11029e89f1ae5d4575551133949284ea421768e8a5939624690474695644f98929a044190678d2c689e8ba134309510cf2f457c27c9598e50c3391b2a20a133c6b92e2aa908c309f2fc728610bf274114bb0292f4578ab09f26d2904e8d22045e8c306a3ec6b8c709a2bc3f89b1442fc5f4949250ba348728920baa884d23a1845e8fa2ca4888591f2ea684b085d0bf5948e93912a05233d511762444942e84a10e3086788a8c81762acaa93f18e1fc6913e2bd591222f44a49b17e8a822c33c9f0a125c3e8aa97e22a6b9022bc4d93912513e7289109f254254cd07793e35c27ca130c2524f8ab2ec10242c9e94252c8b8cd07f2fc3b86d09a2bc288ab1362fa3e8910cd2542b23946913e30c558210a220cbb21c3bc49d0b27226c26891176a6827c31c831d622ca10ee27a5f8cd17627a4a8508c627a288409860fe5784d11509)
(k 9 30 0x3499e0950c727caf2ba22c7523619c2849723a554418ef07293e554bf0151560b25785d1f45546796323a6148492118e394268652721b42e83206d2acd713502e95e678d70fa634858aa97e1348a92213a2acbb89517e5048e90b0b41f45792305324c7d88b1440fe4f88a2ae0b633c498d246c918730ee1432553319e2d85327c919431c612e245371d44584993a46ca104b9261ac71a2e0508ea499060d20fa4f8610a60b4949152fc1a4d70d709d1f4848c711625cab0ab1262444a49f2bc3689c92923618e4587d22e0d70f42aa122e84189315e13c3384e92e1cc309391162b23f8aca4226a4886d0ba0c819c9f11620c558a25d827ccf1a624c3f8678ea3948e87d23642c6b90e0ef27c164af1f62121b43e92913a21ca113661858ca105235c2fe394bf21624c6786512a35c368c70fe1d49f20435c5786b136204558872164544b8ef0d70da6191a15e0c26b8d313625c4386b0fe2049485d98633c490848c70ab1d4951060d2508284252442bc6109a11a484419354f415e848932764bc2ecab10645c4886938c49c468af25c2bc9b09c95612a5799e15e6b4a884d98e48426ab21268584188495e4e845caf30c2348133422c5d8d308a2345f8e518e33c8b8c31f65548591508722e2ac8f8ef2841c65a4af1de634758d30da3948a8750ee2ec1fd3323625e618831562528b8254af1f41f4bf1641769c8d3186624948310ba3944186d02421c5584a95e3ec3b84a8922524d89c97e39431cd312919e4585212626c9393729e5544188d117284454c70644a41fcab2042bc9e9225e86381ca3e95e30c948cf1221146397a2046b90b2ca27d19))))))))))))
(br 103
(br 136
(br 119
(br 113
(k 9 37 0x11e07d06616c4197a17c4d8a08b11164bc9c90e29429e43a6e424a318715747cb305196229c9d06728e9184090a14e5582f4672e616c8e88310a2444e9231563f88597245c28c4c8912124742c50b25c4bc859372fc1324596214c4a9612a24649d85893a4248f25e53c8e95b14e2fc274850632e448cb091d21253c9795b17e2e44d06b1165285f8e212e4d82c44b93b23c3888523a2e45f92f0b155cab0fe28c2c52b0b94e453c1f4a313629c729172f41624ba529384e54b21224c4d8a70d22644289d1724ec8b9230a32cc4b8e624248cc3094937232484928ab3944d9172b610e97843a72474474a086917256c8b92f1cc9d9472465b85085b94a1664085291e20c488a709128c23a599091745049513914e2566197a6384b8bf27c28c509790a3454285510ae5bcbb84f97e13e8f84f8ee13e9594714149c4b85990a14245848a4a4242f4c70bf29c4e84ad770995042952f09e2fc539721469085c92f2acd3)
(br 133
(k 8 26 0x1194dc958c197650ce50b21cca08a712a4ad3508caa225d4905aa96b88949422e24889a94b4bc2869498e2523488ca3e1764f8acac647455cb90ac9462ec489752c258c9e895a92146308c71722ae53834a8225ea5a2a292122958b31425e48f88fad2ae8b581ca8ca6a5343955917b29e9493d22aa589492e1fc4a52b13e3028e93214658c4ad410a25245c93b12218c39828c949caa58a4906534256b192f2969e89493e27a5d8b18a3186c196f051a96438949662fd090c30a5986728bb0e660c2ed1f3262c65b85d96617e9a85fa5e16632ab189b07130cbca3a16210a59a9e0aba9e1725a8862444296129230d43071252164a48b1a122cc488b10a111e6193517458c2c450d3d2be56442935474128390ea27430d2b22a4a47292f1364ca7e116564b1858828a7a6240b248a921433954d25e4fc3fa96163394508b51068a85e84c9462749e8ea2de1fd1d0b323a53445a321225c92913e4ad23)
(br 145
(k 8 26 0x24e4f54922a72a82a591d29a292a3852927292ad833a76156b784c86913eac88f9474645244ca561462cc9b0b21462cd29028c8b52c15cab2dc16e4f48b22a1152c44ad4b28c2c43eade24e3f8938b313c27c9394727a2152f10e2d812c4da9620c95851a322969488c9221549d97a04928c4a9170ba142598a510a2d4388b70b29089397223a11e588d72762dd3f08b24c4fc4dcb394722c3093b15656c8b859ca311e2e4508ab2764f49f88328e4bc3b85b14e1fd4b0a326e26d1530c14652c618ce26c428310aa14672859a7e4ec30c8b2522823a84d92a16a4f4ab12917a5b8439729c84fc8b141244274a313e4746b8e61390ea27ca091524e51841c9b0c32821844549923e524a316b256948732765e85194e2964e8ab0619429084e8bd2441325ea7a06d2646cc850ce244b18a72e4d3)
(k 9 33 0x2824f44e8bf3062f48e8978b198e286a58b913b22cd38978e60bd41d3930c4f89b16649c4845ec9da5e26c5d8bd92156c2429d91d13a4a4c29152da4d4ae86b47c2428fab225e9e85c9431664dc4586b1761fcbf09923e49ca30a517a5045d89d2ba1cc5c97b41c2641ac911021f4529071ca174418a31251774bcbf051a5e4a4bb8c72f44e8979364ec212979254dc175270b78ea558939661bd19c9c986a59a653c18e28c6b89129a4744b8b324ea191f2d41a422cc327e464c889f1324bc9387f29653cb1090a3e1c49e94f11f504950419761632ae53cad87333e6443e89307117450d8307135c5f8672ed3b0fe2cc4892f13649d170418e23889727e53ca18930be09c3384faae12e41833a8e15c3b9170a892a28c5a94141c1a44a90721245c8eb2213a9e86108c9465885a9ae0e248976146a583892149c0e25a83a9a125e5098e14647c990bb1162745e8b111d28c9e93629c544851431265c8638408508e22645dd4322ea581f14314331c3e84d8fe2c48b8a75cc31daf20e27e14263a6e06726e5083310e41c5394328c26c55d3735c41c284c72ac4f8528a11265cc3e8a31192c4bb30c0fe30c4b8c721c428284bd2b6524c8a5e0c46bcab0910d68f8559431021753d1431729082856d1321f48f93d12217a186b78452b64f48f8854e49391d0620fa5288328c0c49d1391321468f94e0992f49f13d24a1849c8912121f4bb34d2b))))
(br 125
(br 76
(k 7 24 0x17a699332d45989128e4e4a09654fc6b8a715e1a64f8698fe17a2bc4f8c31ae2443f9362ac2f44589f2e415e2d43f8b90c21d4bc9412721a6b28850b54953f4bc2cc4acbd0ea528598948da9a89581acaf4fc95045a862824a97511e2444ba2e0bd26a2553f0b51224d5632c425c5796e07d1624f9430e22dc5294b27a2cc8b93a12a1d4b48b114e2ac2c8b913a25c27ea19162dc858d30da30c409792124cccd)
(br 56
(k 9 28 0xd25a956604a892a34c618b713d484595690bb32c4185a91e0a24d826c952142824bcb715e26d1712627c2d44590213e176cc87d19a22cb38c30426b43695d05a12e408b522e6242d44844e4552ec19c631a622c692840ea50a6a12a156092b198d15e3a88129412a3485a890942504bb12612a5282493613e698b2a6a2046589c935242204c30af5453f0af09527cbd023c4196a4094b1362ac1fc439212a24ac4f8b6a464d448ca5a9e634998d315e509390a209f21c9093529416a3583214a2085e90b2ca20c3f8191022ac65825d432d4a88af2962945d16522e2f52f04388b1565082e8da35c4b92f0e61fc658af0d21f4428511652903a8bb1a491032a4a88599a26c3e89f2ec528c316a204692741a4a58a50754844e48507522cd0812a5e634a88510752f45049c935244144cd0cd2742446d2e442c21c4f9425bcb695f19a1444d87d1a624c658b71765743a850922266978af0c72e4184a529627509)
(k 9 32 0x17a9585e92a12a528b50d34bcc286990e27ca889493a2524bd3509f10e2bc4a8bb13aa48438bd2e48b82cc5395b156484102508652c6484539330fa5a8508ba20d2912316445d2f0a1254524cd09512f4a5390491440d32042a84523a4e453942144390ab1d45242c92210229c2c9172421543e8950c626ca18cd1a40ee908591a62cc4585112a2d4669492bc2049d08b0932420c6358ea242528438da56c558439665448b8cd25e5c90a06385930c4b9422e43492f14e35c39827c871ae26c911561424843087d2ec2f48b1250a14848f8a50692e49d8b509f42c2ec9112161c558d725e358858d32cc17631ca59368b8358b91223f89d09b1722ac599092a229c6999a0bb17a858a10fe5449c92a478439426386990a2724d8d70c720c478ab14e2424b8a5aae27287828aea24c485591394f45049093524a42d5d11d2425e8a7a2e29e9784d4a52bc484bb06b0c4918949091292122425d95115e214a12725a85290b24645c34c4117a5989093a1631634848b89321e2cc578812a2509350a12f44589d25418e3a99a5b8918b723e27e9284a8ba204b692f09d27c4bcbd27a5442f5332f217613e9f8bd56422c4ea52116148af23a43c1a45306913e2bc392ce09b2042e4b713a0a109d254b70fe47c5784da7e2e4b685d2665d81a4950e6af85ca3a2f48789f4844fc8587f31a474879664ac9a96216609b8952ea349612f25a53f42c5592109d50c458972a2564102a190b0ce1443685528e4743e9511225a8af0af16a248858bb2f41664e8b22161225ea120b29a89a96e4e4cb)))
(br 131
(br 133
(k 7 20 0x698a114a2c4668b512a244ab9270d325e17acd8952be17a9187358c13eb19760954cc9393a256524a18c71769a88ab0e25628c8b05093e59c938d312b47c4bd6309f5744a94311e5e4a4aa229231cb4a96ac97a9992716211ed49790d64acba891858a4e0b2bca9a29c11e588bd0922d5490aa12a16a34b122923e8ac9272842645388b3124dc358a129ab48b4a3e11649d35149544e5)
(br 105
(k 8 25 0xbd13d15d31d3326a23e3b98f14322d3905e94b24250c42a722754905ea72918810284bd2863f85e87d057264a49514bc1fd2124a27253849ab61dc545411392825ac2e98b28624c8b12f15e2e5230572ad2b0a117e264418851222745c8a70ee0fe458ab51c057484a49092f4bb12f2b613722c639210851169c951284454a48fa18ebc88f067272a182f4712ec286ad90625e10690b0e61852ca12422fc484b931a334a48be1cc4d87723e4bc368870c229c9296f0fa4a451c8f2922149393327431c9113213a8a8d20a14e49a8b959411e0421c4a50fa2fc40a1250c4e4590722142fc928d21425d8bbad21024949d038a12584638bb242164559432f2214b49595044249c97a2b2284cd10929a4949a8850ba48949052ace4ac3b88313622c22c8f15617415cbd264e5)
(k 9 33 0x8303f90f57ca69ca2c4878d713e29c3e96126e4a4b68bd49c5ca4624ea882dc90a46579170a34d41274ac59c2c8fe1c45f95645c278bd21e99849ca489f22e2e495a4660ca890f15e2d89398e18e2bc6b0a0a4e5446b92f0b622c91ad62962725a9292b635c938b715ea1850c9a8e22dd3b07d1cab185c87108321c20c7f04a96221c218ba156478528b124a2d49489d2120e4a30831465b81d45882b946545771562dca10212440e24187f0b758cc184ea66174b68671a421c5f8ab3362dc5dca11721fc589930ee60cb1abe27222e069575211464a492b122c499a4605f9caa18910da4a45c87718e424394b72be12aa8887116b28ac8bf2be10e4eca30d622cb197911e4f9762462929a92f0d21fc4d4b71025444c94b1cc2dc3f949172694cb92b0d6624438af1462fca585fabe0b71a45193d34a5b4af94915f1fc50caf21e2829593348c50c5d97a27c256a093b4d452ca19334bc5642ed2b544930bd0a18a117a334424a31656244a89d0722b976256102a496211e5c8589560ae4c8508bf16223c9f05d8ba21c5f89196234828c5ea46978b18a31ac9b0bf21e2749082842853918c5a98712617a174668871722bc5f85108329443c7d1c423cb108b26443c4288755c58c879024542425848b275430a1902a489a8af2c68b87712b27c1a4978ab2761dc1f49f4cc2843484e8fa2fc909170d621e978a0b1225e2ec58c532f6264ada861466b8ab26c0e221e40a5626c5c85794a2c4a494311ea898625615e2544389b0c22c45bace2ec368771392d4274410b56442c4350d7296564ae8990b2644919165841a45a88109b2645d9593945649ca4224218c438931164d4b38e5276a484d9211322dd7905d96e5246b07d1ca57c9a83512229c5a93d16e1ac588bb2f4cb)))
(br 113
(br 133
(k 8 27 0x1372864f4ba8d32ae61cbc89f10f5644d54d2a226a29c47a92504a784ca7626a41887a4617a8a8b1a522925052713518653d1d0c721e8485e89d11634c264a712a2ac4545e98e0fa174a328613221e5196626e5352314149c2cc9784f92e2ad4f07d186504939622ce274cb4ac52d5d1f44c89b18e5e4a08692925644285094e16e84851966296524a69221a64bca4a2a11631c950a525c2cc5393a2ac658cd0a3132246ac96214f4a427459a125244783392a32c9797949c2c44b9861464bc5744397a29a588618b31a4264a729249cbc90943ce5)
(br 135
(k 8 23 0x990165191726c2685d30e14626c5884d86e7285304d97a65846481544136cba4e424544728af132244670e54d429632c458951668c84f9460749d0a315e3f84d8a727a1341fc9d214286658af0b24e4c08cd17a2a84f826d432f259c2986722c2c91f18e25e2a8b32a25c8464b112e4cc8b8c70922f4298a7272424598cd18c5ac5ac9c90a18c9593d2a24d48f92728428c2fc618bd1424c8b916247ca511f05ca324d44652f2dab5827c75604284044bd5442f41b8c217aa185c97e0ea2bc8499a22a3481ba3a2a217a5098616b2bc4a8bf302b285c8bd4f41465e89a19a2545acbf27a2ba5193a09d2bc6692522e2b6848810922fc348c60fe25c518692b218c4f89510245c28cbf0af2f45c8129510c4394851351342fc9d29471)
(k 9 26 0xb91564e4d304a90e61c9b8cb10619c538771365784593e272489190b29a64bd5d0d32dc53d492122424e52709f12257450d2b55c475330bd162132578578e224e3f84ca5e31a5ec579a61b452494a42116264850b14cc132579960af55c428d32ba4849999a1192bcc33942e41321caa0a96142639631674bc31c8b0c72e422d3512f24e59d3b0b948422c99aee18e3484954b17e8e8a8890ac648c9f1c44d4488b910a484509270e4574b10a098e1ca2654b28648c264bd2424949a96e12a4842c48b2ac28c5794f2125044594312e2a2504a592712f2f4464c709750c848e210658838a469584889d0e619c368c70a52f422cb9142212948850b725225c939321dc465350a52524f9810a5116958458a10bd28c7d09797a2fc9d91e17b504245092bc2dcab34d1f09387716e21449d1d14e21cd3292142638bb8561329a88f9020722045c94f62447d330a327c47d5713923a5445ca3216e588409360b73949c89f1fc4cc631865986389f09d099454e50fe12e5584d53319c2751916315625c5c9870e250ccd04ba4250c8c88513aa3858d3313a4ec928972324885887125e2868ca5624231d7515b0b119c5e8c70d626c928b923218ea4858a5625659a4e2c62cc5e89d23c9195b0ea4644c8e51724a41fc670b12949a8571434ad272e25744f97f2d645849ccd42517)))
(br 135
(br 101
(k 7 17 0xfa1ca40a865944fc590821a49d1d45386b143204bc91d2549e8409ae1025b80e68590228cb303a922b488c8954d49ca4a564a689b2724f42d4b314e28c2c87d26a2fc2fc9f26412b5647d13229a8493d0826441d43098d52430ca8a325e8408594846910229c5b94730a044256118b31765e860d194d40d2a4ace1322bc2a8910d26b84c89b12a2f4518a76442544d55d1ac2649d93e12a13a4c8fa132204a4af22920af52495484b1)
(br 133
(k 9 26 0xa68a695b27622c2f25aa3a4c84e96e1fcb34fcb58918e258c4f447cb531c4249b1094bc4749f1230b347ce524e2d69b8458264b52125992326e4bca1a5616a2e5490a717e2c4598bd18c4bca189396627e398c72ba2ee3b88305529c4ba6613f21c538c726e584a5891895a9ab39332ca27c2e44ca3a23a7283f9622b29784c91d17a8c855d2b14e5e4638b31365855d09eaba5f838852a562f4588b95442e459a92618274a893d0fa164710ae96622c5899927a14c3f92f12a284668618a525c55da91432dc1b4b908b1449904e932544a708316614cb195112a999494d427ca183898e30c489090ba20c9a8b917e2f4589491665d85982e9092f44291913e2fc5b895831a92574b52c22924885098e1425d89e8292ca474ac96110a2684899a1764e82483e94346466a6a2664d4c19272462569788ca3e2fc8e838ab2528338bd075394b88390614ac2cc9d2125e48a93d2642f419d1911922c5089d1ca48c4f8992c4a3)
(k 9 25 0x47427c5c8af27c5187d13a5088b2460e28e8389220e414c6908e89d0b231c998e2a19490711368497614e978a18ce49c27c348429422e43595d276598484692ee4f49295129a4d49b85da3a5b88484e88b28648c8a9891465e4a890926a4ec22966408518458bb48c4f85d2661f4b10bb13a0b2388e50ba2bc5c8490d24fcbb8671022dc97a3216e27e5889f22e5b44cd191331140e53503749c348570fe1c49784fad64c82dd3f07145c5884752328ca493559417a4d87f16235c8a84588b9325e4264e527225e578b10b25240a2458992e44f45797aa185e89f1722746b8bf1ca524408b15442565a89913a2f45c8cd1625e5190c70a53949593d1622e4284bd13e9984d4bf1361326b8588bd524545090bf11625e4d89d46452c4bc9b584a306388b284528b913a27cbc8b11ae5d831cb79192562326b9330a14f4711621461c94b2f227d3b09d0a128c4294e132394394a311722c1c4551972f4a38588a319c4f8a748c1322745290a18cc38532a235c538671624d48c93b2ccc3)))
(br 156
(k 0 0 0x0)
(br 151
(k 7 23 0x5c44cc30cbf17f32c9b8a12ae66c8f94f14948c51894ac649c9f09f4542e25e8954f417a5185189b31c4a8b38c62c6a19230b118b18e619434fc12e358a734c25ccb26a95852d711432ae95b1a30c5b9492b6244a325632c32d3f13f0d64b825d2b58ca5809261a6e10a5398e1964ac5ba860fa1c45ba3e1494243592949c29459cc317a5244883ea562ac6688f8a6698618a316e5881655116a1a49f94272a1651c8e893)
(br 144
(k 4 5 0x4ecaf4a450d4924e2cc52485)
(br 133
(br 143
(k 8 23 0xa1a7e8e8732464ac6989107508b395410bd164b1834d3f1229e8ab16d2ecc481661cc994fc3894b0beac850cab8bb474a89722ba2b22d4b4a7e6248c98d2c655c2ec971725b4558d22da2da5ea52296296a193f5942ec6989fa7658c2fd2927c4f4668a71720565f96726e16c558a315d34cab8a8ac69a84ad3d13f4749489faae4d4c71412f21a44d5290994ac2d45117e2e42e55149c4ac9e85196623c5b8339ca1466389594a16a488b917106728c14d3d2f4095370cd1722cc1848f144394b8a962ba4fca08fa2fd09)
(br 159
(k 9 24 0x4a8b550c5f84b97a2e42fc4b92216c4748b0a18fe16229445936958728c3256e08618b212eb182dce513616cb888b17e478a70458972f44adc116e394a10b88a1ac65e8c3382274668e61331961cc35b1656c5f88f27c17ec58e549c2443b85e96e32c9b84a92e4ec5c89e85521c2c4c3095334254bf2ec394918770e66444397527649ca784889932c458bf2964f57908f1422fc458bd2f26986184797652c2d83992e11e4f84894b19a2544295d28246484936286b184f9a62c634ca594e296bc842b0e19c5b98e2e213a3948f2fe4ecab94f0e526c9e95b26a49c34d2b08b2feb18aba3a2463384588f12e58c8e98750c2d40b63fa462fccb0b918e27a958348b21963392313a394528a70e52c43948f0e552c27a8e97e2765acd330c14e7289b0e65b83949b0cd31c5e84d8b12546986597e99ace1220a60fcd311d4cc274a18fe0e605922c9113e3384587f30c5c43f91923c19c429ca2562052709d08149ccb047887574bb069a5650c8e8bb172638a094f2dcb3)
(k 9 29 0x4cc9b0b21ac538850d318661cb888b31c4a8cb16e5245c48f133464c1895a460fa274b789513e31c3a88492232c5f88f28c0594ad592ec2f54b12b47431d4318e9499313e5ec2894916261459d7530e1f4c587f12e2ec55d2b2822da8484a4a31868a8a123a22a918518c316723c53895162525330c316e52c4b86b0871dc639492665dc52ca706b1449d8cd176698518bb32ce51291a64648e9434d46642929594d09993291aba27a8489992b6d4a0895a760e62b2ae9712824f45caa24a49b85185b09f20c3985e93330e598b717e5fc5590212b5458905e92a334428bf16e29c55028d2b2f4a497912b2ec5592e2322ce20ca09374acb1a6a1764cd1d0bd2564584d4a32c650c2f4750fe5fc9d9372521228e97952c2662848e848a4616ecf84f9025185995616c3185e8b722c2cccd0b31dc4a4a70a728614619cb34ac28d370aea9643859d4315412ab39962564cc40ac614658c97091a92424284a30cd1c4bb3954f1352ea58c8a98d099534a59652a25844d45d4598d312e2152b306764a5a9231c4ac8494217a478a5810c8759c5998914d4ac9a833962334e50a49ca425790511665c8658d31465b44d8b3163525290b91321ac51a3a2fd27)))
(k 6 19 0xa52ec35915246728c333e27cad93b2c45a4950ce2144c85b9664acb38ab2ea08548c2c53b30650c9589f0b63345f89b49c4582cccd2bc49d09))))))))))
(br 151
(br 131
(br 148
(k 7 23 0x31cb397923e5ad5f08a98e534d30a526c4955b1454843dcfb0855245b87da8e1a623c5195b3825e4b39de186808484c306734d430c71ee58ca88ef2ca18e96a1621658ca1a4e2b218e33a6618634c408853125248f92522a514a889b2864cc1652b242a98b2a2e1ee6b86389b029d2d31ca48bd22a85851a662565f44d94917ea887f1333dc4acfb0fb24c28ccb13917a7788092127254c6b8a549c32d470c32bc9f)
(br 154
(k 8 28 0x9593a2f5b116e344698af1ca4049694b15e584998e55645ecec9611f69189113e35c968a5a2e47c5ac528d7504575250a549ca3843d610da8088794b25a6889695d0c232c5e9c919a2c480a9a4c9451615242966c4c3a82334bd8c714e34450945322534b0afa125524969452ba294891251ae47d510491032ca524b5aa2514524911234044c8a0a2e112639611252c2ae88b94f2a24052d029501264a899f292514638b0a060ce6b8a11a6938a8a3e25615e62cb39ca1325890118e5455917b51c2862745798648ca58bf16e206498a2824a9265a1ec48c484493a4b4638d31ca43c8099938a2de9296148425648ca51f62465b94f26614a8799710f1a63bcc3039112908bf1650d65e848cab49c394cb02c87d28c3595106195e65848a661963f8579f63129091f18e6887d8a78c666a721222748b94b0d315e9192524e30c52cbf2422ac27ccd0af18e5b82bd2b1f68785796242cb9)
(br 160
(k 9 25 0xb392b1b21d4ef1962744b46191524a5aca38b51ee688950969325789397e24658895a92558b517e57cae9491f6544a392b1a650c1ee9197225a8f8c30952c458d2540c4943bc9f09f4549693928a2d4ae84b1ae9083b89524624c146514993444793904b19624cb50b5424084d317e7287789394b1ee9186313624a908fb1a65b88586189b50c958b745c26cc70b5a2a4844ad4324e1864d89190928c26cb714716e65869a3e202858489f62064553b2f4484a3868a5a45432d7f1a612d27ca30ef42458d1716331c34cbd125286544545091a62f52b04ea424249391735c34cb704ea125344289513e3445a92125a494589ca40834d7531656c77890923362d4869aa250c42491aca4cc4d93b0b3a064eca18d72663bc6992149c4844f875276544b290130c4e54d10345c45d6114b42c5fc9c8d71227d8808938ef092baaf228656c8599529a2f2534baa4647c5b8951ca312d48858fb5848b831d615749d8a6aa2968a88ef27658c9189f25a13e818d313249c488d7494a5)
(k 9 32 0x8f97a246a49432a22a64cc4246985395652d23123574a48a894b24e81881a7621e26ccb1f69c90b22e1a68a84cd3d1a22246c9992a25257d0d124ebc8454bd204454b102f4844292d2426994b27647c484b72de4ccc588faca2ea8086bd2126c57d0f1615f4484ef0d150c4086ca8a2428b834cbd1868a8ae8d917a7d84c8528d34e59112112b3644c9620d95d48aaf22d6294688b12061acbc8fb07547c63872a420ce4f93b22e32c4da5a28a3950b10111e4b5490a5191424ca97d2f23bc4094522aa8818cbd1a653c659672f22c48488a92b292594819790e2b584d11e28e8f8b38479de5e4a48c74b425623c99202858fb4f55909689922e25a165212caac89121e35c4b5152862ba264c8a5622a46896ac2121564858cb3942c54508f96b21e4ac8a8b1172ac87138a584268632ea31d3d0b15441969c9751865e49092d404beb422060ab424618d36244d8cb1f62a6bc8991675846b9172929288184e491312246405592f4428d91033345c8b50a287323c9910f29449c5b8c34b44b45a9332ba50c4e5270fe54481881292514619a21ca4048198e1862345e90328662c4d93b2fe4f4729de25a49cb10b745c1de918c59ca16a8193b09932c7d8b11ae45d2508093348c6392711a5e45e95142c344529394ad4d))))
(br 101
(br 129
(k 8 28 0x2c4a6890a464fca18b112a29c5eab248cb18688bd234565213422c6a3a3a27a44858aba17aa8890a8a2742a25ea62162a48a88264392a22451d2429c92d08e96223c4e8d10992349696517e50c908a749448495a8229e5244e89910f50c9692b1591628e87da461b29884ca72246d6a6a09d24aafa120af27abe901096132929a125a254558b0951474688a49620a32f56b2422744f4b28a315e4e42583b202364a4979286234a292d24a2c5410ba8e531aa791d1654e427280a7a66ca29310b152451d2d1a307d62d4d48c4e41568491d58c8797e2723641ac994d5270519324ac5f42495110128cac89d0911d4558d14246c8b8a9224e4684caf22ce2469598629c2d4b1080a824c4bf0b117a8785e85e8fa9a82f50f50c5c450d014b50b)
(k 9 36 0x5e9ca0e53dc4fcb52522bd1503dca315e1dc558a71865c5152ce959492662244092b28ca4869132684525230ee17a5384897e26c4a4ab1015642645e92a0fa534890a71d428c8d13f12a5b85e901266224ac9290bd2d4b11191cc4292d42c504d90f74e42bc50c8a872a322343a8bf16e4c50b24e38c918912924b45893a0e51574a42f53f09758c4a53323223c96a162bc5393e1ee16b49c8c8518c665c398f712a5c44653f2fe50c9586ca62859394d44057902ac28c9493e9388726e13e6184894e0a758c630ee2468a92b27e3dc5b8394872d50b09925c579393443dd2513b12304fad64b4a09a11ca48ca314e30cac8ab16e22412e619332c64c44896a2c67b8998e62464fc1c4812750b0bd52c3dcb39234acbc8af4242027ba4215e17a7ba3a246344fb08a9ca6b85384fd252420424fc498a31b2162318a71f60dd350a74c44690927c1321f4469394d45892a09f2651d0a71f624c8491d15e2644296e1192fc7b8a33943125644e8a71465ace51025a82325f9322d42d51d0892dc46863292485ad09a8c613e9f939212a681027293a2d44d04d8490ee185090e212a8c9390d24fc2449f2660e67d8a713f2d64043e9321325b88c8990971325a86950c3dc3dca32c4bd09905e8fa51c3b92217a3f88513a29c4084d56728e52c429861464b8a58a72fc565310a595e8e8318d64ec0bf59c9288111cb995b0b22f533098a3abc8fb0c304f24e51cbd93f2645e92310a2054305e94e4685e9232dc204b53450f))
(br 91
(k 8 33 0x4d97b50c9b86b2c65ac39a1e56ca78a728e23c9a8242bd8a70fb0bcbf8992d6879261dc559671ca47c8c9152764fc6387d9a608f14629c3f85f31648ca795b2862ce279ca1dc558fb42c21e4989d2ba504a291525a29c8493f2ae31c9389d9ee53c8f9631ca2863988f45c25c3992126a4b4728672122d43f8af0c659cb994f2a629c9384d94647c9d8930a33dd0117e06888f42c588cd13a31c30893262494538b52a21a4949452424243195322e4fc9d9ca0e5454bc8d9172224ad9192421cc8491727626cf7272474ef0c727e0bd4045a9351320c742c9b8fe5744a54525a8b8448ea18e42cae89527e5cc9b94f1565e44cac618ea588e87f2f258c8ca2a112918b10e52bc45cb90859ca8f83949934c404a713a0a113c8f9461322944289d28a484349191721cc9188922e4fc5a9de2629c94724a3ece30ef1173ecd7)
(br 81
(br 133
(k 9 29 0x3ea125e9412922ac5f9191620919deb19491a63dc1de47afe49c23d370d15bc9689397e1a28f8b191f0ef464a511f31c3bce327c23c55c9f09f47c5f893ad63a6cd92d12713727c6b0a54ec53af6132294538bf24e4a44a9232ca15112a778e313629c4493d1324a4b296f2862fc50902d087b8c72322c43dcef0ef55c4a9151632645f93356450ca688faae13e9994b08954427d2714e25a71a6a24626658cab9de3428a91f24e4f4968a4a52c682991f2fe564b085f3362fcb393d14e38ca18a52628184c9892922c621c9b95117a16a2f4a4afa34c42a82206a684ca522ea574a4aae2a28c8a48d32322644ea6a175544ae92326e4f431d5945455c8c9292c65889aa862a255c4cade3161a2504ae93650cb18d32622ae9183595617c50c98929212d09ee9584a8d125655c5e85eaa25244488c94927a5a85fa1249c438a689d26c264a71351595444e96213517ab198e13a8a8959311624549a89f3dd0f0bd14e1b44d8850c22342c9292561c4a888194258c4a8bf1b23345acc709f12c4a4224c32942242952911a688428a497a5a89a92d29a5649e92316225c948c321e1a2b193728610c7189b16a2c69593211e2f42f51f14a25a688c5a4617c4d8a70d12fc245494250107d6847147c8c93d2c24549688923c4285e91948c2f88d0c32742ce31c9ba5268949049564668911324d45885e9420a694a2c4638bd23e186d08d65642d4a12fe958950b10ea2b24c84097a18c4b48f08131c2d4a112217ab088529c232424bd132534294891a227a9483e9431a28a82645894aac86887d23e23c9d0819092966199a2542f4a104c986968a49192d4ef0688916bc59cc727614aa78cd0be284ab0479622824a45397a17cd089d0b133458cb538ce5)
(k 9 34 0x26eab98629c258b116a2449689312e3dc4f9de48c998619ae365150ef0bd3dc9c951062274998cd26cad84ad2914b4650926a1153dc8495e04892b454a69352c63dcef31c1de5c5151ee2944f88a9294acad93515e9289189197a938b192d15e4d45e9291ee9083bd23132254448d714a3449c9192b68e86197e1ca0ce3945ac4da56424bd04d97a17a5395e15e688424bd14e48499867246394c31271ca2f826a4c52b2325948e9332b6424e535c14a258729ae5948e8bd2c206c9396a0d726c950af1361a25398e04b1f49f09d17a19c7189112a4244f8e52fc1f44c8b12422d411d370992844a8448993442245717e18c938971ae29c4d8f721256c6b43c04c9595ace32562fd152121626ba3e1ae59c43d2b10f4844a92911e3446393321212c938f74ec3dcc49d5252505152c25249e92d14e494a69de1ee8e8a591e14229d3910a2d69386194a14a4489593e1869084f4bd2444a8d913a10e6685e8a547c4545289f2fc9d8af26a698564ef18b2ce4c49091f4ac4652918652cb294d0c334c272639232949d90126623e7182c47d1863448c9252668e93517e5584e47289c97e2d4618af0c331c55ce325a18c7b8a728649c6b3365fc2a24d4c88391625f4468f710e66c9e8e325ab592729e29d0113b11a59c588891c62bc4e8390c65350f06b2625448494d2c221c2d9250a743c4845ea8611a9da9615752c16ca71272fd1d09a9391224f44997a3346384b27614e6887798617c3bca085f2925749c8a71ac5a8a595e2d630cca95d08d3950f0b12742952512527259c6317114b505091253dc3dc80a429581deab835ace4852b03649c478bf2123f85784852b3bd2308e94a23c7285f13a34449d091c63349189396a1629589395e26a9088f92e25625cc312b1093bcc70a50e65dc5092727618ea79511222bcf72ad03))
(br 71
(k 9 30 0x1291567788115d51c27ca52921de9089d1224fcd31ca53ca18a70c738c6691706b1232ac9496a1ee588bf051d1529258c9b94322e34d4b1564ec4f89b2722fc4b986123464b388d10a5ecaf9510d650c688d926e2fc8f89727631d010ef1454844c52720229c2acbf0bf5942fd510ef31c5892d10949405b58d1f10e53d710a088d2a229cac9562c46314b1cc52d4313924231c2d95138c0d6a597a1562968f92124a27cac9a61314846994325a49d3b077a42618b98a79091724b4909432c25245ea4e202a5a2e15953ca58b11c629677a9a0b51012c4ab2f624a2c4ef34647c2443b13a34c3985317a30d2340c0b53dcab20216c5392914a4fc5f86b1261cca193b22e6b85e8b91b225c425471222ac40cb516245ca18849ae7d9190fe4cc9696529a50c508a5244a784b0b229c938b192e19c4243f8670ea59c96a062145c85297e206618538ef28658c338952061ccc711924e48cb19c624617a4a48b96a16aac8819863442f4c70911312d41acd129430c538e35ac2068b9570c749da108d365011031c68f84f9f613e26c9d0528bf0bd68c6193e3ec27ca71562e4d31491561322067190910e5a97f14e3bc8c9610b530c38cc70b54dc25a58cc750c53cd10c32144e85594214a0a14dcbd29e5245589513a6991f3950b)
(br 76
(br 104
(k 6 23 0xa195e4fc3f8ab2fa29ca38a39228e8ef1ca574a294110a2750326626640d0b0ef4b430d2312b49430d1510b1391b29a87714e2e4a286b24a4545e8851223950f0ab21693850d1717227c9c92724a404879150b942cf7)
(br 159
(k 8 24 0x4049b0bd1ca5e54323a51c27cb992d28e2044289d1ca2d4538af206475230af2b64045391d2469a9252321367792709b14d2ba8793524652c94a168c9251674045cd1712b22e7d89e91d2728184d9422322745289315e23291af22ce3ec9589d316294ad94b2163345889b0aea184989f2fc0d68ca8e28624cef07d9369981fc9b49ce310f25c2e4244bd23a4e44d88e83ea56778950a1394494cd13e2065785e9f669885829d0b0971dc6991d27209d5650328e958c5ab62b6bc827d0f2fc59d250bf45c45d4310f26c284819672f250c859de0fe0122fc3587314a878778ee2b68b9331367185792b27a2f4498a528640c594bc95943c969231234e4a38d33ecc30fb0c343cd7)
(k 9 27 0x34c4b8af24e4d49d848c2c9568195b22e464858365032560e67b8971ca15657b162b6879430e51422065797913a50cc30af47c2be3dc57a561ac8c880a3e2fc968a71a65e49313b35c1571fc504e324e45caf1ae50c2ac953ec5a96323e16c6b92d2662444289d1564986b9de25cae88114e1c65f855a161f61de5f9a610e17e309010e60fe4a8af0fa29cbd10b1431c61ad0f1a63bc4ac9a90b40cbc82bc818ee204fb08535cc30698ef1845a8892f21d49689d10a5c94a1622f42f4d315e1b48c90926c30c698b514e13e718ac9622fcd988584d9f65e82f471a2e498939ae256529390d312e35c7b9ca1a63ed470d31092bd1f1091b22ac618852161cc668a19ee25c939de21638c7ba029481ac5392d40c80835a1e2d44a859d0324c2f4b10c317c8b89b1ee1674acaf0a72061a69b8e653c22a3591728a1cca79330a62665388a8d359cab0818931ac1f4891a614c398b215e40c42c939171ee4b8619de1863bc5c90a1de5a94226a3bc4950324e2ac24d171365f88787b9a6126819170e6a1834cef0d342d790728af11a4ccba94b2120ce779432f28190125a4a48a9192168f843c6b23e22a6990b0932d4b1887a8e057ab22f50f55c2d4cd10323258834d0310a5f84f90b30c43ca703392640d1710f56c9d89a95614343d4b05094e21c1d86b0ba1b40594323427c55a661a64d8429de718878f735d6b)))
(k 5 11 0xa89122e445c5fa822068f87ba52394908d728e26634c918b91c63dd1508d0895c50f)))))))
(br 133
(br 131
(br 128
(k 8 27 0x919631235244b4394a58cd12a9192b16a344508bd2cac4896ac209f6c45e98d34a2ce47c428392da31c58b325d4be93d0890492c54936a285270bb24e264618d20b52c4550b098916a4caba13552c59095ace47c308711421d4c18d333252c5f93d19a2d42caa2176525590c724ea2826458a5a51452d4d2ea594a895d2fa31cacaf216e09253442a8247c44ad25187d1531ac9b94329a5a4508c311a5245888510e1622f55707e1545a93d1765149584394526e534a48a725a6995919a948534b18591221445f96b08a34d411761743a9650d2334be959296514a48c711a6c8a491f0bb4a517)
(k 9 27 0x11759c8f93d2861423dc99564448d928a334b59c123e50c53a5613a23cc48cd2e422c5189d2c4334a08cb1592c4688893940ba58976123264688ef2863645c8c723e2b256ca1ac65fd790508ab17234452a562544e8591dea88162998d35a4ab8518cb16e2fc9b9870e622c9903ea669198905ba4664428a95a827b84c84eab227c5f8c717653458a5a12d26438a3e15b48d4b0b10b4b3295a4e030ca311f2ad8924e32c9e8b7224112958e21142245388d13a7daa218e34c4ac9f2e5350729412dca284c9865441b46912a45c5f8c70bf27c264ef112428294d92f22c466859172ba844a4649ca317e45c5594512a29c7d9790d25d46c88f11a12a6889d16a2e44293d52416aa48778a4aa24f8535512ec27447d894d46989b87ba665e8a187da6663858a2e4f44cc7b94922e21c5f84f8d92c458c8527a34c6689d4b40ab9469689aa664f8690fe22c5b8b51a62f48b93217e0bb3dc9e97a2242f549156204538851324d469a8a1622ae7b8ab08730c2949b0b114aac87b99629c4dc4dcf728c29a5190a33427cab8cd2643dc9d0668a7514d30508bd5145a8a531c534668c7336274284f738a504d887bb1616cb38639f64dc334d34cc764d88d34f52b0b3aa626c698cd27a31cada4e9485054d14a254a285d0b9146196558bf18e2ec2669592d0b1394cc93d1726a4538513624483ecb124e4f4b289d17a144d882128223440a929a8a4ac629a294690812da6c8589a931a58cbf8ef5e49105b9b226a45c5e93d0e63eca98a31864c8b928614a5352329226a5d8bf91ab083644c83dc9f3429493d204ba96b26e34c345270bd0fb2927b95125a5744a97527a9585f45d2ec2ec69b1a24e1769496e25a4cd6105192758c5d98d256488a08b72d25f4e50b71752c4618fb14e2fc5c8d912a1cc395170b12ec698c756515))
(br 101
(br 176
(k 8 31 0xd1206514518e5a7a4c9372a25149f94913e146598c4b221f4348b712a365270b1a4e53c9fa6627a2dd9f10960c27c55848946254388d91232645ba2a24617a4caea0990995acbc94522a524c6a4e1fcc794326e5c45d8b72fc244c69753421442486927a255311231a2ac849ca3156564f70d1068a4e5186726e29c39959186524848610a22dc5da5a2468784dca324e53c7b99709a18c3097d176244b48b74743945f84c9ee5d4aca321013647288d2fa144539590e21a4559312924282fc3e8390a23ed351660b35ac5ac47a3225a8a8518b348c990991a45d87296e2549d)
(br 166
(k 8 22 0x27e9f8a34249d95128a29e998b726a10e8e8a7ad216a44812e3fa7e514ad8ab0bb5ec4fd2b13d58ca89334a44f46b0b3a464749593516e2d450c4f87d4fca29514dc2d42a9312564cca29512c66c85da5a46427c5584396a25651868a6a1029684d96e1a28e8559b29384d44253d2323ecbd0d66444288923a2346ca1e2322325189596614640d092e21469a85a9562dc2f50f0992664ec878bb0ea2449e88511272868a620993652d23a7b86892b0f7276574a49232665a81ccb34fc4d868a6e1664f86ca1e16a30c6ca062ed5908193210e51835a4e2ba7b84d4996244a57d07d2ec53c5515d4cc26e4f9f62ba56c9a8ee1324655910f30c5248c9021712ec9b8731220fa2354908257427c7526a464d90bd23a4ac9496a2dcb1)
(br 181
(k 9 27 0x48c8c8c32124545f9272e229c59b622d45e8d91624b44fca294114345448d4f1234f4505270a327a9b849d0321e13a8c868a2a21e72872872a1e5a89e90f2f44048796ee28599272ce3dc4b8370b69584e92b1232cc7294512a22a5a89a9a226c59cbd2ca29e25d4113f28a5e50116949c08e4e8bd17e408bcac624613e518bf1661cc8ca121220fa5889d0ea968969352465bb624c85e9191ee2c484afa2662c69385e92e2dc5d8688992d4264b316254425cf709d5242dc2496922a544688b393f55c2dc428b32a27b93309916c938388ce2ec28c9d39428d2d4a424e9a95131a2aeb2858a1e2328a8b3aba306a28988d62622daa79292fc4ac43d672eea18a49352321cc5b8bf3165e43588f16657c2c695a52256939ee25649c419234b58915115128d310e2574ab9491274f48a9452468494327e2246c89d12b22a4c85184ca4e1a442a021092f5710a32c4235590e52569b87302cd2b4246c9492b250cf70990e32a24c44896a8c8ac8914b575)
(br 171
(k 9 29 0xd21863dcb491911e3ec7116e2cc5e84904f4b289d0e629c3e8b34a41c95105a43c8c9025a82f44b8751c45d08125a3084e9123642f51d0274c30d6175b12341c4a09222c46cc3657f0b353c4b8938fa16f28d4326e146286bfb1610a2445182906e102b78559b24ecbc9ee26e05aa18d623c5fcfb05a9462c45385f0fb2cc48d272064389a98f0a348c1b88f0772ba4648a92b564394d10bd27c4d89a9222ca538519664b4428234b304c1466193a08128cab0169462344888f10a1fc4d8ab3dc252d99622524dc6190f2122c480894a5a2868c9410b54544ec42a3a2457f6c440c4dca79632121b27b8a728a4548c85993a2ca0b4b50e52ad590a348c204bd0b89b2588a0b1e0d630c6c8879ee26e4ac8c93329e1b4a31f69a84d5430b55644e92ee289f92d3420dc588d0a52308ae8732462cc2f42792e3644e96e4c85185e9032644e85193e1624385a89925c2d579099244429c60e22f4468d116248cbc8d913f1ee4d41ac851464c89a902544969492551916a4193b2cc538c309761c8096314f344c195f23a594b388eaa22baa4850d4f14f59d290d11ac21e4a53562c514a4af223c7d85250f20691894a1225215d3dd2b4544d541143256968292b3a9e634b49ad33e2d48a93b25a292bc90928a505276241362cc8190110e5ec5e8851514acb1a7e2562645e9464ec398b292e16e93823ca342449c84a7a17a49cd10b73dc1a22ea5a23259c4fda913f5449693b16e2b27284d1892f49e8fb47575)
(k 8 25 0x10ec497713625259c9a9ee17a4b88a93a4b4ba9370bb1592d53f05e915624b105aa7e4c8264688e54fc87a460e64ca7a1d41a49510e234448fb2823445d8271293dc9a89b1b212a4e92d162624b70e51462fc4b89523a4288791923a4fc4e87b932504998572ea21c91887976598438972821325e8850872cc59d891672c453c91aea1222c45e8d10b143c4c99b097574a0840a5a7ba561594749684c8bf2829a821d2b274478c497617a4b84f4a4a7e4c45e8911c6684b509743d03)))))
(br 91
(br 171
(k 9 28 0x9488c8c4a8a2d48f8d11711a22f5290fb5442549d0514fc2ce2ea5a2869b894a7a252235150691b2b097628616a11a689764eca30a322e7192716624653c5a87126e4f4a895329a5d45883bcbb3dc4c85da7e16a428559b2136a58bd89e9ee2649f9660b331d270b11de4fc9714e11f4b463852ac648c22a418a112a2343f96610c624b094d26aa893b07f49c1066c90e26c9b8428ef29c7b9468e83ec5189d14e9a95d23e4fc8c8a1ac25444295b0fb534a28a1a2a26c58d2324e4241cc54ca34dd0f13710917a638d11272328788790a09e9189f90612e8b82a96a1dc16aac93d2ec132519b23342ec5a96225a49cac90929a4eca295d27a66c6887f21e61c9f91719a31cb3404212529292a63dc918bd13a1c6a683594627a508515096242944a89d10e5a8778a353c11e528a119a274ab0a50d2464bb12321428ca713510a10231c4694d26e49c3f88f1762d24da526882c8d12cc14e9489496a5888c88d5842cc2fa3e359a22f44187528c5884b05321c5751902f89528c2894a514464ab0d245c3b86124e274478b50fe1023bc3f85b3221843681b29e19c9191716a51447877129214e310f1369f80943bc8328c289170ee2749387f156668718b110e28c97264e5)
(br 83
(k 0 0 0x0)
(br 166
(k 9 23 0xe4f71de1dc668d31464f45745e8c2a5211758d3505194a3bd2d0b12846997622e938a585da2e49c439a20731068bae217a51429e779270fe4fc8319a2c5231661671a2a58830ce2cc3ecf717658c4b94f12d49c9e87baa2132544439de0972d47b88317621c4d8b31995e421c9e9a22d25649b8e3142a787ba829f8a585aa7e26e8b9410d14b57114134c2cc4fcef2c51d11902649b1ccc195326a4ec45c8317a21c5192350c2f463ad6166bc93d16a05da2ea19f626e8492743c27e4f51d31250c4095d28a5443089b50c4fc6526e04a3884d8d22f2ac8ab14310a71d3d0a7906338214ef2cd29094a96ad84ca7631226c598a10ce938a788f1421acc495d2a2c88bc95b43c4a449c9e9432653514326e4fc9d92726a8b88e93721e22e84ac21324dca298917631cac8590d249c8b99119a2c52d3944243949ea1e1166389fa8210aa78a0a2e10e1ca588a32ec212508b3276464449a61326884492933501)
(k 9 25 0x4598e1fc3389d52c9f89f8ea6c4b196913f25c3889a94622a7b83897611f4d42653f0991668b8852f23eca9a1e11238c4da0230aa895d045d6310e5748b116358e508e48c4e8b30ae2de4187f0ce17c43a964ec20c668b30ce3989f96f2ec1fcb791712e3bc1c4bb6240e24a93d0712d4668a331c0b522c63a7e53cb184b9c62ccc48bb4044c451838a52a889496538a4f4cd95d1634d4a097f0e50712ec3a95d27a8a97127e52c1ca4d98b38e91872aea7b88610a31c6689d10223c418e327e1de14631d1d22c5984c8da29691848ca326e4fc459ca0995048c9ee0994d5451f62ed2d11d0ca224919452a24b42d5792323342d43894a096a6a459b2202474be9632a24f45d4951de5884c8b10e426a4c88c94a4745888ca5a728aca2a13d264b488128a4b46c90a1125d8d880caa292d2e2e293d23a362685af264334c7176948728518ef4f4b793723e23a638729ee2465e57523225256531068932878b8a5a1b29a8ac97636a4d41c97d1c6454809311768b9516644a4664e53025bc2893b1295f4919a11295146c5190c22528a8bb0ea54413294919404bd0e51313dc9191d14b43c5157112923ab3894841a2e3942cd1923a3453505c5295148e976262a890114b0e53dd2d6245d051843c8322c155011c63ed35087a7eb288b8691de31c98a8a52c4d53d2a2232968392824543bc9a90f2e22847d9512a645c638690c72e51d11d09958c5c97a12a3346c91d0638e28c8a31a25d84c90f28a53c9a91504c95d2829b93617cb493d1353dc264cd39561))))
(br 123
(k 8 24 0x16a23243c0a49aa564c8588ea4c44cca890f5344787298e2fc264458ef1662fc83053519264911152565f4a49352322fcc3891714166ab93122a12238a4695aae9198729e22c5296529a1629a895ac631c818a8a1e2fc43d3114d1168c85c472886464b513522aaeb12256244878b521408653519246504989035d42fc4d53310a2d4bc96d0429662f45fa52266a68aba7a4c44ad6314d256a88ab8e55d42d43e90f1621ca68a2a2e89a859a1e544b194127a4c48aac215d1c4a69792925044a48916229a48848ac21de689762da4d46c93b2ee1d4448b122a02a8c841b361322c52918e2522c4bb86b2624ed5f26e2fd2d)
(k 9 25 0x42867276b391d0e31674dcaba0254c0ea4754b31c61c5ad4b2a6b7857557102598bf0b314f4749102856752d3109491939463a661334dc9a93b14d4b4ab9891665d83954b26e52463a2a13527a4c4949664743a8cd17a22c9b8c329254c5da4610e26a5d95320c4d49984293b55c9e93109917c21d971c623d0302b88a90e2f44593108e41a561ca0dc21c8192b266a792d2de18eab9a1246af8b8ac616708309695a9e2064c881b462fca4840aba17e9a84f14f18c619631634cc6392e25247440a9640ccb966074388a8a5654c458a8aee4d4142ab8b14b42f48d08e4dc344c712d2ec5456317e0965449747c1a22325756b1122c661a6a2329997909aa3226a4f51f2ba4cd591351994654d063b1253531099454465510a6a324cc95a9214a428b295929a4c4b193d276284688c311ab086188b08b59d230bf1ca2cca88c70c72245d8bd1624c45a8688b226a4cc914750f16b072a6e2753322a252408ab9332de4dc9709740c5451f1572669a86195711e2544489d142334294bb0ea67c408b34b44d4ac91552c474949610b55448a9332624b45d90623a4b48a9222be2ec53c974ac1312d55126a17c688c313a22aa592d116bb88e8c32624a48a83312e5d44594b1022965994917a564c7081a3a43830d8748cef)))))
(br 139
(br 131
(k 9 27 0x18ea592123e35ca98b705254b4d43888511a54c4d5211412dc8491523e26a6395e2963985594b1261564d8b13261fc1212ac8f89b2bca284748d6d11e25648d3b2c626a13758c638b1afe1d52106ba6a13a4d8b952c31c5c9292b226cbf8631562749a8932dca38458c733423c5b89f2c4fb09096331c4a4fb2762c44a8e514b35ca392350c2c4ef13522a106909492522ac0e2c48c627649858d591594a56348472a8a50c4e9652024ec3a95d6245c8a29b22aea4a460cd31210435890a863885d1621544e93b22a618aca5a09a9624549696f6247d8ce22a2929093558427658833a522c6a19612923ec4995d0e2a685891524292826ac49625343892d26e3352b2125d82ec4d943484668e50ce2c4a692d0b11ca9a83f9322928484a84699a4d45e8670bb2c4428992e659c9194b3bd3305b109252454a292d26a494c48b10ba5d8bd1322dca58ab2fc5b418ea58712b2524668bf4d4b097b05fa6a5c8a186ba6a4052108fa86348d91350c34854708fa864789d90a26a998b0a5a0bf50c5655b12a48c668d92762865eccd94d29e364c6ad21ca23857b06286a39671432b22bd1f0ab4cc2fc92ac258c9693242503)
(br 153
(k 0 0 0x0)
(br 91
(k 9 34 0x1431365045d51531610149d672524b49889d88f0fe1dc58858936504a7871ab612e39a422023184aae617538c3baa627e4984da9a276928564833dc3dc3997f24a274b195312659c3b93722c1ee4955b27623c20c878630fe4fc3985d87b8d22c4728af2ae20c5c89910a4d97524e17d4310f16cc597329e4dd2314e24a24e719561ca8f8468812a617c358771324dca791f14e668879232424b44297524e1623b9250bb4544089935c21e21ea1a46534a08ab2d64ec8f9290559b28091518e474b30a0a42242565432feb197b2ca215b5382242cc9911595846b9a92de2b6454b0ad2071484592a604491d43d4351c50d4513b26435d7505da429188e8b14b48f8118468ac8d24185b0d62425c8ac8a714a2c4d484b47445569163176514b386b13a2acb994d23e1729a92d10c4c89daa616a1fce312126c5989aa1eab89087ba8a242ad969143504a99472e635cb792d3226a48fa5229a2868797f2c238cba9a925a9b8429292ba2f42294114a584a682f452ab22d44294529a0e2ba92925a22c408d2274484d108d335310a182ea42589450a0ac6594b3a6a2767b8b50da264ab8878b52045989098e1722c85d92d2ae2649199a1326b87ba3a28a94a4a7d849458c4b26e594a093511d18cb998308351c4955319a2740cea19ae106ab88e9667d87309b1065846695717235c4c89a95e2cc39a1e14321e22ca285f3163dc6689d2ea584fb25a58c8f94711d35c930834ec559272323954b13b27e1fcbf05589889b166a085d91a55c8e9ee38ca98d73bc4ec779733162848f93717a4a41988d16635c7b87b8bb48c3bd6b21e52d09)
(k 9 31 0xa59570cd1412c46c8334644fb4fc29d4b3260dc57887966b48ab1a2294949610599c68c83ed4b59d3508c8a5252534a2852922256238851b25044596625c9d8fb15e1fcf7066aae4d93214118d40cb793511a54c9d96660c1f96521e29c6b89f96251c4d8e319a9387d88120666c50448c4d8af12e60c7293b264638b8a061325d4810af4d4464b92ba7b84a4f75941367b8e52c46b84689933422c3355b2526189aa3e186a381ac992064a4e3176a184d50f2769a9452c2654c49312e2524cd9530d22c42384c8fe1324089aa82154318a0a4e16236445919475031564a44d8bb2fc56c4691f24e50c5f8f72521543189b2560ac3dc9493523238c40cb12961326b8832a6598534ab9322068c92726226c5292b25238822c4d9325847b94b15b20c6b92b24652498a1e2ed6b242166778a796725a29cbb93727652c6b838a3dcb894a5ac598bb40cc189b0b117235cfb342176595230bf395430bf2422c4a193b166684c18e549c3ecc317d2465ac9088d1ca27c4d91938c4656f0b30e552ca18d92ae7782ed4347c28652c2f87f14a2fca79651b27b927232a387d8ab1de31cb497729e29c5f8d718638cb1a524782c4a083f0ce54c399430d6778c31724fc638712ca4ec908b19f635c8789d8fb2ec938e31472fd15))))
(br 145
(br 131
(br 148
(k 8 23 0x6246993d28e27442895942a296e23c33b661c4428169321646c49cb324580a36256d4844ea921394846118911c2c44c846a725783dcc49162944e8d74d4112c49411021646b86d13a30c50a5a3325154d2ca24e25a49c90861a720aa809452669a8508da2d42bc4e5652ecaf8909021594e42d54d2ca53ca0b321324ccb188e256534528cd26c19a9a92114e26c3689d11a2154927c34c5ec30c9aace2c4a324e2bc9e8f70b10d32a6508aa1ee1f86990215e4ad4709ca865a89c8b707e10cda85d142204a3a42524bd09593927c8494516e92822d2108d08b2642d8ad9963640f4a5106204a30b52c67d87d8f721c3dd471434ac14a3886d0aa2dc55d5911a4cca389d2ac16a7ba8a12b2844e8871465d9a20d319c29d2b1ee2ac28cb716249cef)
(br 154
(k 9 26 0x5b4ae824a96c4a5a206ae93230c5e86d15d302ab859266a08bb03a8b1504209c50991c4e50619532650f16d12d2645d28a1eea68cd0aea829e85897264424ca58b79862eca689f23e2bc7d887a0621e61d5715d34ca287ba661461652d0594040ae4c8509564cc4e87d13e132578cb1762c4e55646a4cc88949421e27c5295d25a344992b634cb793d1162ec7b868a023bc5eac20d709f2ce3e8ef10650c61962254514d113a1ae3345914e2865c8969f65845ea923123346989d1ca6641a96104728ca08cb1ae4cc9e9590b2908b08a089105927c244ab1a629c394af0752ec3448d06594661aca0e43dcc5b420f7684a9b220ea16e62c48b12a58b91b54842ca2c8a109a2e44c99a13218490a8a24a4cca98d13321a229d6d0cd30c50da116d5043163aaba2ba2bc6188d2943dc66a8a1a23354922465c264618b919a13e4a8ea1342954109934427c644752f4284438cd17a1c8668e50fa3441c9450aa3bc5291aac8689b50bd574e198935a2242bca50ba15e4a8b71a61a25d868aa61143448d14e0fa2646998617a9085b9ae30e2945b89930a6c4a140539)
(br 160
(k 9 30 0x2425a91f28621ca38d713e514ab8670a196e7b93324e3ec1169095b1f62ac9c92b0ea8189512134c2fa9e9493942249094313e26caf1211b24689099614a574a294927a344bb12214624a6c8bb12216e448518e25843a8951324e859cbc8ef484479431a611e5d8910ef1d423c819271229e8908d32dc3386993247cb90ef0a33645b895286664ab93324e29aa48395212ca5341eaea5882e493a064ac408b396e29ea191f10335c4f89c9472c67785b9f613949c9099614328c4acef15e618a19212ec2644d939292294e50af0b926c7d8ab0da4ec27c909864cc348bb1962b2589455b52d08d02526421ca513611a34d2b0a32dcae84eaa61042e47b93e13aa4a120ea11e59d652b223e5b85949b1762bc9387134cc587d0913eca18951624f47797a17a2d46587f0772dc40c9511216e5885aaa61122c44c8fa30c2dc9387d25a6885e88d524ae86193716e4d868a562da8f85192b2ba5244d8c30a31fcd195324ea18cf8a334c146528bb29227cae88d16a40cd908f2961ae938772b62ec5950355d01)
(k 9 32 0x13d1450b9a8e0fc2f4699ee29ca59331f628ca1821c7b9433066c45297a344daaba2ba9e85193d30d390a3a1250c68a92292c89811b2212bc8a49023356524214928a4cc4496d5f45b99135a5e4b11de2149689095d1ca1a6ba9792ca3344e8991a216e344d904ca120ea17ab28e52946894310a234b697527a146344729750fa21c2f428cc357442821d65294295214042ba8092a2026c8cd4e4778528410ea364578cd2e4294810818d130c6989cb32172d694b15e254658bb16e48472a5a132a28b691f2664eca29432ce54c7793d2021965b9620fb5d4348bb19a1d4b289d1b24046895f1a61643e96727a424b0a92ac848422d4329e51ca99655645753920634c5b86d08a15d4b45a9ca2721a696af20e22dcd1121162468a19122e40519ca244969854e44d8d125653ca54244242e4294b7564618b113e40c2aa762864b5490d12069384c8b11727781249695d1a643cb28969b24255912d2949d89696e3444487124e2d4812c20a51b20e528e90aea334b294f276acafa1624b54562414a2344584793224e4f8f759c40c7d1ae312bc8b9424998fb051a06618cc8adb126887b8c5acea98bd92736a5b5371013349ea72604a79610913123354905eaba5b4ca8cd3025ac529494ac52cb12861462ac698cb172196ae8c309140c2c8d116e96830d2d14a2c4a18bd2043345c9de29e2f49b9431de4ac58a8aa6857d0305d9a21b2778d30b2224408e50e55e49e866a92266588b95343bd2b1034e525))))
(br 101
(k 9 26 0x23d470a310e8093d57c908a0a9e27eb5ace0dc5ac570d791aab8afb1217a5382d4484b10be5047f13a6b90925a2ae30c5992104ea9ec4831a92564458808fa16455cbd2729a88493510a28c538d113a56cb589aac218c470bd4c46bc16aa79ae29a4789fb2e32ea38bcaea1329c85997a48451d2b17956c09d35d3f26656d8b0a34c5191650bd0bd404a31621749694728a254505213224d44051d11d2426c822cb12724c43a89d17a26490a3226236451d1d0955045194d0ab19c968af13a29258a7a9389a88c9792be22c408b30d971c35c35cd911621c448fe504b107f26498884ace1624684c8d914e5044e8fa27ecd92d1a29283f8bd3445a87d10a49c618ba13234449cbd2564a8ac9021322bd350952242e26896b24a5342645d24430d491270953449f0d11164fc6b94715e1dc4a91a1393449ab1213284822c5987d264d911d1392f5211312424f46b8b3212364c496e12513d264a48b71b29a8952742e29294317a254ac8492024541fc9906322c4d4a711551c454af90115427c9b14949c2ccb70aca868e85a88b484b143c9489482548b1061dcb10952f412aa18fa2dc2c88f05a97a8a84a93a16224293a32116394870bd4c4849c622a2d53713533622aa795b25a4a498881ac24e4538505032da20c8e96f12a9e88aa4217aa18ab8b1a6a4eca09452722069e9752da4b49892123a50c949ae2061fd470b14dc264b707f424fb)
(br 91
(k 8 36 0x1ca344b59612721cc5d8534b3187136a19160ce4384593a272578a1b1658c26c5dabe0b350d2509b4fc1fc0ce5994332e16ca285e27e5d89299a60d730d149c35e5987755c2bcb515b2725ac2389314226ca743c3954726e0b317628d434544ed671254644ed4f11e21e848276599312722f50f08b28c494e528a53c43d6b25a2bc22d092c629cba9572824544d49c941126424809751162d91947c22a4845b34c254ab05da2a2c43f8811162144556313a2cc9a8cd3ec08e9094727e2849898b2e62b6cb85989926a474929533160fc2b8a30a619c3f8731261764185d88e8788eace28e59d1912123c2f859a820a19662748e9452324d8a19654945ca2a10f2ecb511d2b66988c95342439487a9611623d3b16726a48445892a2a5584e890976494fb3dc494365391ca1325188922a2aca0909252464d70f728658cef)
(br 125
(k 6 23 0x15f4d5612625245d84ca12624b396f26e47ca385aa3a2c24289b25622c1368495d29222c2bd352da335391932ae8a94312a3445e921)
(br 113
(k 6 20 0x23a15eb296a809411224dc9290911e4a443d1f1a63bd390b6a1234c779193348e9320954e53d08d2c48a921)
(br 138
(k 7 29 0x136a093b25613e29e5188d10a4b44e8992eaa58f72c64dca39452ae4ed4106736461851a6634c3dca10f7574578574b12ec5e458a7a2e41dea09a2928408ef2da2acae8e22ce26c5d94f5642e24cac207f3dc9591918653c9394b2765e8518bd1a62ac6b89f5942ad1f23a17a474539871ae514b88691b22e50f)
(br 146
(k 9 30 0x146274668892ca2d42a87f162166bc8132b8a56618538d23644ac712c24c42cd5f1b243ca33122967b87710627a958504ef4e4ab88e94e2bcb28ab859a72146a08710992bc2896113d2ca56c8b2629a83dd4b25656c4695714a348ad861cef28c18c8b0b51644d4af0e244a061465c4449312ae4e45aa7629a2945398914d272344a30ee4c4b093623a36452981102514535892c21dc988a713e3442d42d88b0aa1463187111225657cc30c364c4695714e2bd032144ac28cef2ac2cc2244291a364688b518610225a5889d1670fa4489a9b22d49f8d140c5349b2ca1a428c9aa82a482c416277a8256d030561de23877a622066696515e16a3893b2868f89a8368b09328797211a11a9c89b2de58c9694326e364bb13f14a8485f4b88728f72e69a94d28a146958b395756c2967b90e29e4ed650f74fd030ab8a32649999a5bca1a3203bd675c42c4b190906e728779862e44f95740c8c88727229cb294f1193565d94726e04b1765050313d3bc2989f1566b82cc9c9de57cc496f28e5cc9b91f2ca9d89b2864789113256cc68751ca27d672a657c618af176474c98504f74ac9996f0ef53c4fd192ca26c5394726e47c9a94314669929)
(k 9 36 0x4242cc149621b43a93713a1c4448952665944fa3228446846a42212484831094c4264b513935c6c88128c4249304ca12558848ee3bcf71862145391d23e0b30752ca5c8a5244298a11b235c4f4c30872d45386b8ef1fc49caf18b2ce15e55b2615e4a87791922c474475191575944699326a8f8618619572840ef52c672565e8598d72942f5090a0a565a850a4e1862565a853a3e45849c339ae9d89395e24e5588c85a94126a484de9ab3322449690935cbb0ef2ae1cc388831ae594448a12a62ce5798727626a5d95f1567b87788324e29c7528d0307f136334474f70bd07f18652d1d10217a35c7126627c9d8b115d2bea68a1a9223a4f450cd126426d0903fa8661cb588b4d426a2e8b11091c48323e1365399528c28452826d1d1025ac72932524a28b921461c57a061391092442694614228ca387714e524489092bc6c89d0cd2e45285197a1325891a1032a65194d19a4c4a58b1242162a494526a26a53a4e1ee0d12cc3649b0ee27c5387f2645a86928a424ae9312924fc5c52105b40c5754d172b08848a19a22d46191f13a4ccbb43c1de17a5189b11f099464b327a23453884a6e202618808c314e3dcd71034844052911f1ee5d8cd2869c91e05996740c3b99311e1d4388ef1092e4a393725213d3dc9992728e1dc7797a2024288ca3a0a525451a3e50d392422746684895e2ecd3))))))))
(br 119
(k 9 33 0x9e93528e232498d12b25342ad8b302294992a24c4494a30a35ec51cac8a32fa2984a95717a24a558b910e2c4c1a3e8189293b27e24c988a3a325ec8f959166a9855d2512651cac97b18e6186b9761329582eca31321329d9190935445294724e4acb192d1a69982ec2ec4b8a08c6ad93d0bd4ac4955140c22cd3051a06718959632ce1cd3313949c61840d2754cc19472762e5430992324ac0ce459612be58cab9662f45c8b528e24cac97b09956ca99331767b89b26e1764cc5ad2b494ac95f29e24aa98bd93e8393d25a4e44ac28a8394222c4b94f18e0f728cbb17e0f7284ab0ab19a2645f8fa848998bb5e42ecd712b22a908b38959ee4cc852620bf16292a961761072ec7b8bf95627a8489714f31d2b2f259c98aae1394aca9ab62129f830c84a0e2ac988d72429d8454908a32ec4c8a50d64f49888b27e2f43dd0914e2aca591e2560c330e6c50748461ca512e3125893d19a1765f834cbb3dc9f883a6e25642842ab60fea5895a4a4ed4310749c3dcc397921224c6995b17a5649e884aa659c988d727e52ca1927534334e30bb17a8f84995919a2ec6c85d10a50c9a92114a204588c32cc2c51915147529068a5238cb7)
(br 148
(br 140
(k 6 18 0xa31aebba4e8096523aa1892ace2fc3dd5319a132404b291d1022949a95352c9b8bb16e2026994d2b630c9d933)
(br 142
(k 4 8 0x1152864dc9992723e4e4928d1)
(br 113
(k 5 26 0x728971162349b8c714227c69a12296928cd2921329596d29a26c9a9272662f45888524232c80943)
(br 166
(k 6 26 0x9583e95f3dc9e93719a9289b12b3dc8489b1265649e8b125a5b4bda0e34c8117a2dca588492d29616299aa62a69c8b31334fc29665a4e17aa489593919616254c5b8931545e8a51a23ec96a6a40472943)
(br 131
(k 9 34 0x2ce4d44c8b52b22f46688b1623dcbd9792da4f4a78af22a524638638a89865242c430ca34cc8a91a2a22829ca3e2b29b85e96e2923f8929361769092705ec832724d4af9530ce6192727647c4ca8626a524669252421769987f10a264a98af51c22c9b94926a51c559272a62bc5191f4041ee484d11254d43188b15e27628d2726e6582254f1261ee4845fb124d4ca9790a11842850928229c2f53313336431c9094a17a31db115328a1fc8a93214251c58d532ce2ac8108b334235490a12144e92534c4cc30c2c53b27cd705aa8e2f457cc79762bc9d8a18bb31cad93326e2422cea2b6217a28e42ab233216a2bc458b7484bd9850f754d390b55246253509090624c5593b28e8f84f9322ee286639371864ec409471325249a8bd4f414358c4093b28ec48bd2c414a6384f902928909331766b9f61324cc9b8d1084ab2282b3ada112205210698f76245da8a2d416aa09692022845a49950c3ed490a113257c69869a8a4285594a1095645a8a516755ca99432d24ed3907dada50cb594108d5651f09b19162428d212c45a434d45145614ca9416c42da90939099424cd03888d0ab272458af13a3345aa12524428638bdb622ec578d311a32ca385d48458a7a1092fa47d8954428c7da6a13e0ab59c32cf70b1335511364f4b189c9a61a6638b50c757c34c6908b26434c2844d93327257d672fa31ca51512be2ecd14952b)
(k 8 26 0x32c9b28c28c9f1062ec689651955dc26d7b28e57c4793b12527e1a69b8bd1a27d89b8fb54c34cc71ca0a33dcd70fb1965b4af8959a65eca98bf1ca99810a2cc51a564dc4ac3dc9f1ca698cb1a2928a8af62fcac8930f75b4a99334541625e8b311e54c4089b9f630c518729a635c99a8602cd254ec5d8d716232c5e9f626ea196e132284a09652a66243e8cd16a52cbd94714a55cafa021a2394458ab13e4049c9332a6938598b747c9a895824e65a2a4ad4312b4e428d3714155c538c326647d21))))))
(br 129
(br 101
(k 8 24 0x5a8690af0d107f2bd591662ac174458772d456437264538af9ae2b27b8558c62b24a848559099254b10a30391fcbd09949c50da105d12ab686c85d12a21551112099ab2494b11572d46c84546404a3955715e2ec558630aa224589856947d5a45f8f729e4f4a19713324c4a09892ca1b446a4a1463896107d0ea9c83d0bd25496a6a24e50c21cd10871d43191929624e5588c9ee10ec295112729c468619b24d406e4c97a10e2bcbb0854844f89a9432c42d4ac8b12322243493925547)
(k 9 30 0x1431145c88d24e1d4a88610a21c4ba8bf0ba2444494a28e126af84593f1fc24d191f62ad391192b21cb2e2b2b193306cab2468a3af64b41262b2339434e46c84b0ba699d90aca8625a50d3f6b44f52730216927e9eafa06e564beaae15e2f4244b937a404394c093d2ca22c469412c46c80d13d50c25c488a11b46992d4d4286166438439a649c0e8699ee5fc1887117e2ca5e85792a9c92d2941ca126a18498f75fc2bd7b03f17a20c5f8ab1fc19d630953ed3930255c6657d1b256496aea28649c9d8bd302b082454316629cbd92712a2bcba8e525a25cd10938d32fe4645a88a3945e93d11a564589431a2a69322ec2a25a44957118655c9e90117e272a1a6a1422d49312a072689b10b51254d46c8a708a8c8528932f420c6b8751661fc93957186114d88b517aa088c84294229c468952e22d57d1b11b2588508968712ec4a94131260468ac21252944946883f94abe868a720842fa5287214a0885285fa3e49824ca53dc968be899b023dc470d926a469320d125a5286324e494588490b236424d2b1421266b883232139264488591622d45e9eea68a88338b21761c42497b50c7284d54b2564c8a19162fa6c84596223e558f725aac9462b211f564a79572666bc959950f724c9694627a4e53f1395ec5f45b13f1a650c6c8c099528c18d6112b55c268adaf69a82852506328c8509a8d34fc5a96128634451a7626a24cbe9763063454d0229421464d48796112abe9591261a4268ac97a2e5a107f116115471253ec53))
(k 9 29 0x6395723e132689893ec2e9471862ecac9331b28a8e527e35c7b8a52724d4a692505987d9a2454369326144a8d098e1a25e84c9ca16550d7d0fb24c908368e54d426419cc713d22a31caf12e15e2144b99b55cb18f71622cc25d2529a5b8a895729a4d461a762b2344588a19471b2908f727e5d8a18e526a3449fa6617a135116689150d15c4991391325a93d564489a92f24ec99951262728688bf262c487dad21328c89f9332962344b89b13e29c7d8d21322d49a9892245c49a8b527e6c85e8b53dc2d48509b0d12648c8f711a5a4a8a4a0d20b71a45396a9084947194b27650c6c4b34d4bf8492422d45e96216605b9ca5a8d91624c9311f659c4fa9a167186689850c629c5d89b1665444693513e2fc7b9690d246490ac265a1e0429c614b4d45a8b113538c5e93332c4d87194a878f71564fd2709c838d4314352ce51432bc2cca18ce1ca3584c8d122c1252642653513e184a88b316a688b117a464cb1431a24853b06194a2688c8b1039344bc95915e58c498c616a254a689127218c5093b0ea38c268bd16413265822c9b2762c4a529a2845389316a448bb32a87849490a1e4d4f71b22dca304c9f66988aa5615732d01)))))))))
(br 133
(br 97
(br 119
(br 136
(k 9 31 0x1432822b2a889f1514ecb493526e55c9e8a5aaa2aa52d290978671fd2913a5f4498eb14e569232ea5a4ac8491325049e9352ba5182cc6731c14b5d4aa94d13e2c5371914d491943282524ae85189d30e184588991264a52f0fe728918978ab18e5bc838a127a5196958c44c565372ec554ba94315744c4393d4ac22c9a92908b5543993d1a43ad1d0a31162ec4dd2b23231c919720832925e4ad94317223a9b92926a0d62cd192c44287312b23a9e8728c159c1429b98e0bb4ad1312952c2cc5686d28e164508a391e16c418732c611e7289baf61dc2c4b714e4a52307f13d48c8c8bb14a1cc589832764d49493a08b2a22b51d2762aa4e97e232564538c709951cd897b0e62e4b183ea564ecab9294bc6cc918a495a4642fc58a3a4d420c691594f4464bb172106949d69f89b84dd7b4a4c8838d574ac2ad2f15925ec39630b90638730fe94af651d4b13e0fa50c3989f0ba5d83f8b10ce418a493d23a51c5096326e9184fc9d2fc17eaa94b2864f4948bb23a75a2a04da56338ad06752c4ad5928658c1cc5b14b51c394ab087256b78930a195a7589b93e26e5d8ae93d0ad4fcbf09f2562ec834245645645883914e918bcada6845749d0d63022cea5895ac62ce34891aee1aca1961099574849552ae11e5e4aa9431025fc2e88d2aeaca7a28e5245e895ab28a84f8c627a59ca689eada27cc49812de58c4f55d17a584508acaaa55cb486b212b895118b4642b2a68b12a24ac9e96f2864553713713e9d81896727a52d3505654d27a438a760c2965ec9d9791665642ea322d49e97e14d59c5196314e5ec5b89f04d96a2e53d1832fc2ae9e93b1724d54313551c58d910b92f2124509190b2ac859d430b25bd234750f)
(br 131
(k 8 29 0x14a7584c94613e6088511627a6384faf21125d8448922565c85ca929684d55927aa8855afa12b5642e5411555e4a893d2922d54d0a326e44c5d8bf66c4684acbb2c45e84cd3326e5188717eaa93d2d22f6b78890999465d85d906234588bd08929a668a88a897624896850ca3266aa8bd3324f4b49321695448b05385d94a968ab31c2149989d4ac4ac41a7e9485885ba522e4468b50eb2f4aea8a14a0ea294ad9575549793d12d1b44a52b0d2524469451625745eb1a14914a644ba85d2fa292504891335e48113f6b46095d0eb264469450bb2c45c8bd2b44b4a48bd2822d4979452664f5471490c75656312f17a58c5053d09d5649483b96221c292a19462ac2c49994927a50c5e8874ac3ac588bd1264fcb18ad2fc5045d8b74dc5045ea8e8a814d264af94958c419432529693528a51d23)
(br 151
(k 9 28 0x5b840d592aaa397d10a224a885595516a28d4111329452c8d28a17a1463a96228eb18a3a9a5242fc2fc6729614a6392d16e8c83a85398228e5b88529228d310890ea9a84ca2e28228298851a6a2069b94d292206a8858ca327aab863a2a29a5249a8990a34251910348ca284ca7e2152b01cc751322f45893d12d12d61c998bf22610ca30753341d45955418889133256a88399d65ec8494527e9488c94126a4cc4725a1cc509553662144794714e38d5717e5144cd230992aa2144789b94681851a6245c4b4b70aaaae4cc9593114251c4689d45403893a2f4473324c4a30b645c438a71425145597f17e948155551675fc4489d9352746685ba6256c4287f0872ac2f54911930416e5f8b651c525233ac9f047884a86a0859d09286b88a2a5218719d5517d3425c4aa947534425171435e46ed491291436852d1152867582597225a4fc958bd20619c3ad1526410928c811561449d04cc474a4b11550874a48b8b116a5745f89d226264b7149226918758758a320496851a5248c498b894d25acc8a70b1454a396312d4cc639611670e25e92b46422e2383517e24c2644506218e5e863a86284dd8b710a3aca52b42962be5291e2e45683b9620c74a44ccd12241dccd1352745549b9430be234990c721c294999260ee11263851a961444685190a1462594528627449b0e14e4dca18930ba5b84c88729618e478b110a608ac84dc474a49a8aca122344287722a266898b710e24c9f14b0ee2e4588ad1b327c9e8a71a718eaa91722624ca193316c464b502b6339514dc3e97d232524a29470b629d570a245c4994326a4cc7f0448d130e44c9e8b128c5c89d0a251c538ad22e23cab14b14e2dc2798726a2c44c89d1264cc2da7e28e5eca292d28652cad93716e918ab93d24659cb091927e4cc8bac60558d69589940ce5)
(br 96
(k 8 27 0xa0935046a18bd0565432c65253548c21d3b26e08350d330b495921d170a1a2a898a0a8a2825848a95922645d2d08789aa46a194517a44c84889a5a4ad89063816e96a86519452a23ac8193f05a48d412d6ba89a87f10621c42a3223226a48cb48ad50cacafa09d2569a8b311e4f4899452a22b4bc9592c4204205192d213f4d4bc92d2644657d2865441d5492ea42443d1528a22a9e84fa2621226a8c8a12d2264bd12d0be8bd4cd1550444c50d3545c0bd5248ca2a514278a3a6a4ec9e895a865e45989a96e58aae2321fca32fa2ec87a5651ca593f0ae4ec4b57f18e25a8b88c96e4cca182588c9464ccb4866a1e45c4b5431422cc225514d44b5090a325a89858a8a2922fe96a8229250c3f9452664fc9b90f23251d2303aa265245e8b309a16658863a567282f2729325c891a7aa6826c9a90217a5089d19a21531)
(br 91
(k 9 26 0x4645a8892aa45c4dcaaa5213c989632b60c75548c8eb16a4dc448cd52c59d1d04f2529e8638bb44c69d470751d643d23040a3a39452d2908a09e9a96222655408d3721e5185284d8a519a2c46b09328c3447312362c4f8eb1662468986690626e5d859a1e14a4a5311942648c8518689ca2cc42a5227c9f8b511258c9d8aa9d651c5684dc892ec4d50f0509672aa9b8a717651c9d8854742523944f8d6478d98ad99a2ed170890ee234aa88f1ca11e5d89d16658815a96a962e49e8cd11a2645889d16a5644f8bb22e4fc8ea262522d4588e50d63345994b10a41aae19a08d28d3710e4f44199b29643cac94702917669d171a722e8a88797e28e5889a93d19a2b4ba9412964b4309373424c4a2951162342b490922a2e8ab85d44c2524a4ba88e9697127ac396928a574a391527e45c14128d2d27e4f4a391522e3599b13543c4b4528b11424ec94af223c23d4b0a316452d130a120c8909314620c388bb0da2845294122e454a58e52ba44c589453124ec849312d41355650f1d627e969792624543952948d43)
(k 9 23 0x948e317a16651c24c472464ec2357159cc48999622324dc55d2d302514a891e1294dca294226e1ca99aaa2523348ca56232b08518e52ea52c6696125aa08968948924654902991e52466d6d23a2ce295191424ac464cd106448438a12822645893321e252a49235e421ca492d11e5c84cd6d1461462ed2d2b651c4b53b11a19a2f496a6e52455496937292a0a1222e1491fc2251d2c42250909d21c95875a5a11221c9598e03521c6396a2825e4438c73344a43f8468d389d20509094b4e43894aae252528c39155f48e9352b212b21c990872e40ba16c9a94b26e4c4ab98e455771290aface55cd0a5a2be99899a6a574a490911d45418eafa5626a4750f22410ea5822c8743c8a9372569188491d25644cb528c1fc5692b0d22d45985220c4791d21c14c418ba1d623d2d0d62be9e85f043ace4dc3709309359c9b94b0a35f44a55926a4fcc70a30c72045988326a5655708d45c730aea188a92d0b39468e89313a5649a8852525f8a7))))))
(br 131
(k 9 28 0x29232c9715519cb39230832d44a4a304093a2148a9452923046c95711248c9f0bf93e304919470bf34c97a6a25246c284d3226515011294b42664b420d2909e46c3b9a644c574cd0c14d43044ea0227c252276ab93709921c9796f0c6182b187717a29c8a91b32ca33440a323cd313e5686991b11e3985e9352265d85e85ea7e458a286997a2a227ca325a2ce2a250abe28225c88851a2a5bc509452924f45886b58c335330e622c5d8888bd2523442f5151621a69786712f1dc4fa7e222c5a5650c4fc2f49b97727a6349d94311e949452c64b44a51513f17d31e51ca29112bab39872ee4d427d7b0ee3349e92f28613e4bcbd14e34d2b1291452ed5f12f28e5743b92d16e25e958cd5bc4555712f48cfb04797626a4b4408672ea27c9ba7e1ac97a2e04e86b27c4488f29a51468a5e13e9493d13f2ec27eaaa6a26a45822d294dc13e9f9672ba66ca3a5a25e3b828c2f48b4d51b09f22a4d4a292d1494a49e88f20417e2144788929a51496a5e5684bd2d19a1acb48592922ce9a93725211625c4f8b528e17d5513723c4fda31672ca5689695526e5d84fd5520d170b2a3626a4fa027584ac7d88f1672b24fca527a9689997a25a5d83454158c295370bd5944ac8d04fa562f49d8bfa6e8885ea0229a66828c2ac4699a2f8b51262944dc5193322a514ac99927ca48bd13f23c5ed134a44b415a668b714a24c4784108f6652917a2e4a491545c4b466a6a504ad12e454ae89b14e2526c9590a1344bd8aaa7e1a429a9494114e5e44b5671464fc28d152264f9611722ba88894a920ea2b43f08aaaa5352b094902a289496314a5d4b094128a444a48751a2468a293f145454608692c21dc5c97a1454ac4fd1119a9e84f92b4d445458c4556f2f65149f84b4a45e88d27a1a68889723c2f49a92b22e515014bcc7)
(br 135
(br 125
(k 8 25 0x1112769789797a256849172c22aaa284e89f2dc58d4909d2b29a9991452e43ea5e5442e5490834ec5a93f053a6a959ca05ea1297a7a12f22e4f4a493f1b24449750c20c2f495a121fcb09430e21f45b8e522e224c110a10907a1c45ec9f1b22948ba5e4786088513e5145b94b2c2424b30518b74d4d1222b18a1a6a52418485111654b295f26e60c6696f2ba5eca28b711e51cb094b31c4bcad13b03f2cc8b8d12be2ba6389f11e51cc194b15a594b08b745412e518c18bd29c338d911e30458ca194d30656466a222b45a8b7135344588b332c5642f4a385e92e2344e8a72f23649a8ac96e97884b0629aa589a99a4553115909b98251ce507f4d4305611573444dcb90d11722c2728ad2a22645ba861ca224b107296e4d456a2e4c51d)
(br 117
(k 7 23 0x51cab94e46425d3124650c4793b2061a223c5ea6e13e97ac23448d88b2a25249e9310ac9328e8b313123c428ad12f26a8888d94e12ea389aa3226a554989452924749f0d1454bf0a197e25c6890616613150d3f2dc2929b93113e2f48e8a722a55c14e8da6a20d1713f2622c4458b32364448e89f8aaa222f4809492629a94b0bd50c2cd3d1173042f5230bd4dce3)
(br 129
(k 7 23 0x2ae0c1564b0a5e808959372fc958c117a1594acb09831ac52ca888d17a224b91b2979330e29a8588a3232a484fd3745c25e9ba622624aca509f0c711e60a9a14e584589661613125395726a9184ca8a2924285353714d4ac4c9552f24cc9192f2922345c96117e5685f8a72ae8e84cc5fa6a2b24cd2b16b4fc5549591d27c405451355241ad19097a6a4657f13d15c4f52311926648c9aa9a2aa9b88c91e1192f48e8d913a9889193151ccb)
(k 9 29 0xb117e8d8a716a3342c459a7a162a697915d464992a227a8094914d27a429092b25148a8bd0b11172fca48ad29a09c278714bc638568bd4c41ca319431162c450d171661661b84b88b9669f81d48e94226e4d8b314e6384b92f65c4645e89a14e9888c8979423582c4e510a6689f85399a3f98229a1127291b0da03fa32978e5142264b695528a12c4693d2d25e9611165ec598ad1654548491e0e521c5893119a27a97a460b102750c25d570fe1ac4397f25e5ec6385397a6087311a294ca8ad4ac2b4ac91912f2149593512f28e48c1c53517a4244b9322b25f97b1164749f0a514222ca68b90b95249a89717a0e6588cd27a286474b309e98ebd897a2a1663952317e2c65ec5994d23a5242653527c28425ca19661625c87f14e1c4918a525e2f4568a892f19a4fa568888c93511a28ce5923266544a293109aa32c193b1112ccaf84ca9a222a489e93b0ea534a38a330427c4695a2225a8668a72c428c60a3a0fe2fc2e8b527a2c41397729a4dc518570ce2046309904b9325f85a9621cc2647d0c103d13d2f07d0bf205350c11623a87115a27c468204971822c4568271112625387123223459c8f13e518bd93f09eae8418b30c10ba5188d1629597a16526412327c992d21328c8494d4212b895927a28cc194d2761851115a5248eac209194e1711fc5e8734d4992a219c8a9490c1224599310a34246c86696e23c429a216e27c28aac9894d4448b527e544a1ae25245c50934e2868ca5e4ecaf89a9115345992313b166534afa560994448f0974544d45192322a26c2e85398220c478851125e4a486916a2cd3d03e88311a1d49727e2324f84114e2ccbd1352224f46703e82d5094f4264cd25c5843e94e23c1746705d16a5b88513c4dc8c8b527e09e5994317a2dd1d394cb))))
(br 139
(k 9 34 0x29453b169794710e8197f12f304304232f64ec4bd4b1062cc38d5b2de0b14dc47a7e11e4588195a50c5ea06564b55048c94722a4749493525a16a20c8e9474fc2785b10358451d9f0aaa6a5245e9312524756913552c2064c9b2129474850b523a364439472c62522b48b09e25c5e94550cbd97e2362362ccbf0b52c446c5fac65ec2d96e141554b09672622cc459372062064fc652b627ea18bd2da5fc4bd5f15a52d4d0aa9472ea4b45991d2922b453a7e5fcb387f2962b69796f2beab89b8bf97e9984ccc392d2ae29c40c9d2de52c9f9431ca56c33a5e5346b1372b638cba9811b251c459692124c49491928250c2825f95a4cc4049709755ca68b73340ad14a23d0318219cb793f4dc418a716622c5b8972b659cab93e4ac2ae4ba2612e5d8a187192f26262cbd95b22a50c9993f4dcab856a562cc5385b92e2f6cd85692933415a9babe15f2b28191e2ac4dd4b31c30e5549b8d909b8b72aa59c4c95a4a45589f23c9f89d12e97856a9625e278569621c6668a696615a6087193f47416e5553746c27d4708f2ec418668c126e5648c8bb26227ca707198e274598d917625c418a713e23260931292b09d615b2764dcb396f10a4b8c72865d4a49692ba58c31d4b0c74b48a84a4588992ce56c2d8cd13a19d2d26a5b95f06b18e44c9f18219a9888994b474fb)
(br 99
(k 9 30 0x3f2b45b87d12914a7d8470a614a4d89718257c9e8b312629c7f14628e17a8897728a58c9d8fb27a21c292889092ce58cb88bb2022dc43ade22aaf8a6a622cc2222dd6f27a5acafa52252a195723c1fccd05e9412b25853707e4d42796b16629c66a060a325664cb59192b65a4cfa9a4444a42252d44c4b48c92916e64c8f08c92b535452c611e998a6abe11e81895aae2264d8a719a4f83f88f25227c599113ac12e10e2dc9f2d663c44d1122a2fea588a94b214574a294b5645fd431113349e8a74dc51cc109e7182862529e9352625fca38a3a3244ce31315854b11325c53895aae23acd8594ac9c64a425271aae584a1850c6b2c25fc52860a26a59772562ec53a6e1664382fabe071a52a593712e554a38bd2624cc8f052c7f2b49685f2c2252479312b24d4fb0ad3343aa4f5290d24ec499153065d45955914e52c5288f1823345c93516e44c9991923a888988a113314d2b41a51144c1dc4108b4f43048711d25c3956b2b62d695893034a22539a609710e3054d0d63ec1c8411b24549484a46b16e889572664d46696b0fa4c4758a727d3f0e2568a11434545295b0ba4249e9312c613c9a827ce34643b856a261c62ce25a5087d1a22f5290e217a4793555438cc128e1c6292569131ca888608a495a958a1abe25c5589491114a14222a5689f27651417d684ad1820ac509af2761d42b53f04f2dc224554ad28e5c49f8c116e1f4430bd27d1323cb1888a5626a1fc6095617206723c4f92b294d90532564b8889266982b4e333425aa08a12762f4468612221f48c93d2622768a8471b252463c5296522256423da116e9b987126126b194b26a5187195b0c11ac3a84125628c4b4ad112344294b91114d45e8cd29c2dc728d126a4cc6091315625c5192b212515010aea821f4b895f2022345c95529a364a49570774d44294540d2f)
(br 149
(k 0 0 0x0)
(br 95
(k 9 30 0x34cad10a3344d8a394a2746c8b5165404b585a9628d92d282564948a3a2247440c9f0a70d90a55551b2221961d5471112b46685693a15a444830bd22c32c81a6a0bd2b46c8a72b2294b8ac22ceb1814eaa97a2b4eb0d32aa4b48e89326e1b45ac32d1125c458758d640c988750773645c93e9f88c8b8935444759292c622c8092d5dc5c42f53f132294ad851a6a5aca095928a424b188da620cb4dd2911b22c46c9b9612628e90125ab782f45a9034fc26e5e8cb2622144c9892664b48e92946c75abe13f22265a26196236aa8a320227cd109b93525244c4586d0ea4544ba7e4f4a292d2c65ac9887f14652c11d2645c8fe4a44588546c4396e15546c8c91312e1b28e9660519d6274d116e2cc4185195a25c2387596a236a396350c1292f44b93223ca49892c258c27cad0bd32c889c617a2ce9484dc5e8b51724cc4ba2a4f81d5154fc5884fa221a213e75a92068a525049f4b40d68892d1dc2e53509f1d62c4a59312525245187f22a5943b869a6a4dd190bd0ea8d8a3a861461b22645193e0fe688b51626589a84e9a28082ca759450fe9f93723632ca18ae9462c4ad13d26a8186886997a4cc5892908125c80a2617a13e60ca094515a44caa91519a24d3f14e16cb191b38d2f)
(k 8 32 0x27846c978feb393b28e44c498670e62225d847ade28a0fe9b8bb2765bd350ad9a6b186592e08f4dc22423cb391b4dc10d23056aaa464468b624c968670e66589b94209f0cb4dc5912e4b45d82b06624c4388f2b68984ba629f8b111352c14e279461a61372324a4cb2629f84f27658c398d11ac4184b9360e54bc898b10e651d4312f09e48c069a6e9693122a584d128a1ac9f26a32ca19112c67d9412524d46c91d15a27c6685f09e4b4aca7e11c509430b389f1424fd2f25c58848c9f44c4d865a8e13f12e4b49194710e2c4cb2262b44f91e20c3994b11d28c5daae13e1a28994b10e0d113e699570fc239310be1324789e8e62ec4d4a11722945892f1361a67d825e464278bb174358871627296a1a22fe699463b85691b0870d64bc2d94b4dc48d1316223cb187338c4d4eb0478ee458b3))))))))
(br 91
(br 119
(br 104
(k 9 28 0x1168e8a514351c22c831426c9b10e663436836aa214a5a85aa12106b482398e29c31d1514d2ac28e919431ca47c9495518e4554b0ab30427e8e8832463dc8991713e29c8a9362824549486b2a22ac24c8bac6294c194b28644d2f08e9361cc4f95528e20d570d904993125e6caaa2d2294e509b55c5451d182116424b546c2d4bd04c93b10e8e86517a2248b9832a6574849152ae87821c4f86111a1541e8c722c4a4a512a2ac4192f099156608a589f3345e8a72ae9a84691d0a15344a4bd10923a4a961075304474469b22d45497609ba3a40852d4d2344388eaaa11acc8a72ea58438865212143234e510a27ca084492325e52c429092d44d4c112a1763948e9522e4246b18358a8a868e9090814c47b8851ca13e8f80b46b554438438c25283048e9022551512f115252a58ab2862fc2c6728bf24c8994f0473dc29d1f0e548c3953526e14158c8904a9120724f47b84b22a35850a6a4a4aa9062ae46c4582f0be26c668a52aa2147b94b1564bc4744b36448c8f8b926e4f9320994d4a88bc9594f49b84d2123dc308bb2622948aa1e2122523989e86b2641cc2497652c204f710e26a878b92f4a3)
(br 102
(k 9 32 0x16127a12d44c418e529e25a099394a347d410994dc47c3654348c8d90f08906b1dc4a88b46414d5e4878eb12e2d44295d1262743693d26555176116588a0afa15d25a8c9091765f4458851125384aa8a08712a1324485d046184a309958c5648124613e5747329e236a182744c89726ec18b12965fca790729a50cd788912a27ca3916286a08458a72ec116a1a2e04729ca19269a83084648b2c43893d16a424368850c4834d42d8e525e52c8d851a7a1c4879090920b64bc7712e0344e8b510a4641dc9aaae2e250c758e5232228568da2322b43908329c990d43aa6a50cba95525a2e4b48891b225abc84481a1329e8b48c221c1c89a9161464d46c93d12e2b475a9a26a5e54f28a2a650d172a21462aeac93f424264b48d9157564418b521234845afa2ec5909507294654cc69631195e4b893d13f2549910a14e448b521221e4d87290f2c443d4712d504394a1a4612e898538952ec4f0bc902424b3087a46514ab96125e0e45391b13547c45d4111f44c599792345045a88b14e2346502909e5342484d0c22340e82786d28625c2648311a134a2851394208418e54d46384f9021462c8408d213e6c8538ca09e25c7b9090b24fcbf1661022649d1760ba2649194306d20c890ab902164638d90812c45395a948312534468469a94125229d31)
(br 108
(k 8 24 0x5c94b23650d172821743a823aa09722c828d1d28648d4f1175c4a2889a522d42854d23e554309412a2514329764a4c49232ea5888b8bb4542c55d0b54c42e4a095708745c5154f2ba27c2e85c9622cc2eca11ee9a89682ca5283899129199474474b52ea45ca292d26a1064b45594326a4c845979262ac82ca0e28628c4b4995042824d49958426aa1aba5f83085c93e2b52f15d08b12e24c4d9591463dcb093728a4bc8a9312ba2e49a8ab504508a931c132a091d26e48c8f92922e5ac8783ba36514468a52a22745893529a224ab8a10bf46481)
(br 94
(k 9 30 0x14f1260d65191102695223c9a932104a2931252368ad0a2154528149022544c4a10993042a4398d22528894e23a264b90870da2344191111e1cc9709a86512a5d53d31a4c43894d222ae84a976544444568691823a8539152c25749894525e304a8875176535190a78930ee21e53849aba21e7b8811062b4a381f093394991760e63495128a4c4610b91521614bd1526a1ee176a28a1a5e4dc5f883226948aba3226287855a9609a60a2e1ee3ac28c2646111e24c208eb4549894527e2ec304691c1262294248bb12a1849715a1d4264811690615149a9632ba4f48897518252c4fd991642645188d15a1d4b92a2a089e8713125442697518241ca19450835344f4a92fa0a320ca38a521e2ec5f92f13e26c5389312a174609514c427e8aa8232230850d3d29e504268a72a2124aa8bb3128896a09b4a46091126a254c48b9232638a184bce524c4f8989462b47597f0972e447cc70ab51c2fc24d1b43c27cf715d2a28c84d8509469b82324092e2d444ca35c428c5c85ca2253827c6b10e1d6a390f1ee6086094d2ec28c498f71762844c9370da47ca91511463948f9913524c4b889f0a9514a08729025a41ad3d4a509)
(br 96
(k 9 28 0xab96315314611225c5191b20c4e858d7f45cbc8a92041d45194e2f229ce512f454e527653455d1723e44c28d090e632e9688b13d46c4b53f0ab94344c4d51b1ee4fc4288f14325e46c91a2a25ebd85191f2d64bd0958c3946d11b2d427c47ce55a422a3a94d6344e88f91351c50c919d64c84d48fab22d49b93b2f2634c295114614e8d95729a45cbe89b11e454a2a1e21247c9894713423e5fd3531a5d428d2d07226a9191526e4bc4b51310f116a384eafa0ea9883a897a2a4b4b488516a5f4e528a54426a321323ac8788790e15413a458d21348984591e4544d847d192cc28c8daf229a5a53d08b394232329525887b84a8b145c968a32262a48489b2ec00d8ea8f94f16a5f53d29a10f1325bd1f31a5a4729852fa5346b26e27c254588b913e9197525e2764bc9ba32236394e307510a268329832d2574ab93a1625d848c4786b4f45096925e538919092368a88c94f26e4bc5aaa20e62ec6553f4d511)
(k 9 26 0x548931620bca7e58cb3ae2584c4852a524ec455172a28e8ad2ba13a9688ea6e0ee20c408a50652748b8a74d429e8e88baaa544a291525223a8988312910c2e8a295a1469b849a622b2276b89312d45752d0ad42543059d1d3acb78518ea58c7ba8214653c848a726a46c9f8e3152514bd8b51562aa49a5e10f2648e9412261dc418a51c652c9f8a7156a38948970ea4f82043892d2baaa8950a32945c8ab1062a446c8b12d58ca391711b2b45aa0e21e2a68e85551b2d227ca0a764dc475590714249787589f4a44a57b0a513a1d49494626a5c80eaa793a2c85a84c93b4749a969252164164b950d11102728b911a19c4486d2e21644a8389764f4a293122a43c298848409c612d1d48b1362cc164bb0bb25a4a8439722127b95a29a8c8408a50c25148a9312d427a38aba23223ea0a6a55c40a525a44a8ab2b658ca596128a57451d3121e47c2aa94a5a29a5c8205155ac4497126a0e4a104b9122825c8752221ee878ab1594545052914158444d2d1428e88a90f15a4249495263923))))))
(br 123
(br 154
(k 8 22 0xab8ab9069f8688fe14e518689b25bc3445384f1b2264358931168796b0bb17c344668bd31e13c2f95b46c6389893e23210246d171a22a42a55517a34c8e85514a2ac294a313e5f832a9a29650ca888b28245c60923262246b088baaa6091919a2c4279552622f49e868a46544544a743c27c514e549c554a5ad626256d1d041a865f821d0f46cb30a71622745494103595b2ba59d3f02050f4fcc28871a2505430814ec9691b1293641ad472646399614343c509471a61a6aa8a318e27d2f49c51899316284558731a624c53d3b2b2574a594517650c9192f18e46ca3a0e31219aa185497a32ca893135254c28aa1a521968e89f25a41c10ea1a5e48c4a43f90f25e518a994b14a43d9910723a698ab90f31cfb)
(br 114
(k 8 23 0x21e53c9193f28e4ec9794531241c2469e90713e4ec87ab22b24b4a792728a4bc839233ec2a48f0839325143f90f29e49c668cb5e455c9389f91728e5656113d4bc8d9230d14b41a4c7107624468b145425aac8a693f4f44784ca0e2c85651d25aa88588bd5544bc8b8aca4646c5294529aa18cd1a25988b0a62ec5e9933462e2b18fb18e27ea99172762a64b51b16b236498a325e48c3344591716a2a43353f13f2f41164793f1c4518668598fe28c548552762d4d108f1a228cbb0690fe638459411f632d2d1174bd4308327d290a192d13e4d91b2ba2acb091d2b6304a38bf92d32c196ac8a52b62ac94a5e28c26c9485f48c264b312f21c5bc8791b25a27c5394722c106658b314a46c8e94753d19)
(br 139
(k 8 24 0x25223a7d9530be1ac20c9b2325acd188b23629e5f92f4a4c120c5f85d85d9062185d852584a384d91a28e2c65da821b28d9570d94ec2824590f54c26dab17214f106949f61f60dc4c89d16a334608951a297a86136136398bf1f6b3839b261062365f9562c65342529f8418ad0865f856a5e3ecb08bb09917a8793b17146c5fd4750c2fd1d25a4989692f14f46c499a31f664ca70aaa52534ab94125a21e6391d17234456c9f0ad23a1b52711b2f423a9898259823cbb2e23346c8ab95a20cae9592ea58455c9f1a24ec27d2d28e2129f896ab629e4fd1912d5ac22c4d8671a211e5da860bd514bf12730513)
(k 9 28 0xa099a4c4698952c229a9395923a2a45384fa82304ab92312341cb1aa619c424948ea2525d8a9a1e0d313e2f455d1d16f48c50c8c95524ea2aa619c49c751312a455d6311e2ed6714d23209e97a8e05495722a5e85ea1e1666095d21250c2fd311a6334b1aa62eca385f24649c4792f4f44a4a794d24e544b08b921232c9790f11e9d8b38949555fc55d8f27a464978b517612f4255d28e13e3ed1d084a5e8798e2861a652ca395331c54cfb25e29d2d0ab9325344b4cb2825544f4b51231d4438a6a761843050929e1969389694741c25a4f92323a23c6984721e4f45389517e459430d308c92d264cb0c24244d8cd0da22ca08bb4a4132554459b2196569090ad33433896a862fc6088c8a727c4649492751425a4cac22468796625298854860a8641c69a5e1a6296a090713e51c5d88ea1e32c43d0931c50c9188c99655ca897f2825d4ad92706b4f4a39a92762ae899a314d6544a456a0e2524652f0a19574a49e91514e548a0aaa1524655d0992325056105451950c50460a464ec938a729e2fc59a125ea7e25a060a2655c9f28e4c89698e2d45284f8b25f45484f8c7146a68d917f424aa8288754c42653d13125e2869191a2fe5449d9551132fe53c3f93b2aa419635645d90f12f2122ecbd0d946c17e3a859c1ea0e62c4d8b32464f95722652c9894327a0a70f54f0271632fc4f90633a4684f8a617ed98cea7e19614f28446ace2f45482f13eb88a19071675347f09f2645552f4a4d1))))
(br 117
(br 139
(k 7 19 0xca669312322e4334d911d4dc5550710731c31c6cac229a24cbb059a965e88c88a9664a84b4b308f5545d88726a62cc9aae16713543cbf9310fe5990760c5fd2f109252514424bb29e2cc2ecd91293342ed190bb2ac8e88e9821664b88493e29ea385552949d1313131c9b8a729e23c498771662a4a691b5542251d12a51c4f8971b22c4e3)
(br 159
(k 9 31 0x13e222c182988d136444c197f2ce41c7189329c4642fc7553c5289a91d232564979610a7444d304751b2ae444a720e43c3f0a197e948839132221cc3585328666849ccd5342fcae8a7a1e534304cd2cc2a6a78870d630659a7617e1c4538c22d62a454c948691c648ca729e27c898952224bc2c97a25a19a60ca7155534298b325e4ec309720ea27c23a349115a4919592ae4c4978811124a54105c4bf22c4f9b226a6091d2cc2f85b3064bc4044307f23a71897aaa0d4a6aa9a8e23a8987515a26c53d4102598238c9f09b48c2cc7309f2e426a47599252164598b92d21448897a2524688091d28441c9792615547412d4d0a74442b47f20e20241d350ad23c2fc9f10124c1024fa5e1421cc7534c4748085091d2ccd909f0d6554cd2644a42f4ac9695048c88098217c11e45972254508a913e63868ca718e14cbb0bf0bf1c68e85485fa52164bd14e17a17a8093618e6089303f28e2387191e20e2fc9f04997a878889412b25e42849f11e465230c71125684f88736444c9194333431c4a88f1125d96a0b344450d2f2264b44dcc713717e9484f5292ec4b46389f4644a44052f48d09)
(k 9 32 0xa8a820fe8a90f27a2de8e9310934a4ac91911217e4f8809524b4ab828cbd1525648c8b1252534ab88d11227d6b0d31cc49c850c8a4e53c4faf217e4e88996b3045045f14f2ae4c4d91273345d88793716252ca297f2ae17ab589f2b2444bc91925a538264bd25426e87a1209896b1765f489915424aa840aa228ac4898ad24f44bc4f915332554918bb27a5a5110a10e26244c97d29a80897a825e89794129483979112364ac8b12324b55d11e1720a39011a64f56726250c5292d0ad26d2f2aa8488b159464425111092ec2268493e4749484590928ea998e26e14f19a3051908b49c91a1e17c254751c62028383349951c8e8298a324634c398b30be55c448931c6b5888a8217e41cb89192624ecae8e32ae48c8793e2ec61c8d96b2ae23655d0f10f2cc4655d06b13e8394e1551c64f8a90a643c1384f09941ca18472629784f92f31d350990bd4242a5012f2224ac8ae94a2c431d1123217a9488f0812b42f454d274744a4bb1b2334b5)))
(br 113
(br 99
(k 8 29 0x24e2521314dd2f45c4788092e25451852b361ca51d4b0e513f45d3506128a44d5d27a06e4bd1902254d5045e8a12f2584608cb474409312ea514b093d10e28c4b95d0d225438969232364508b91846088b88a8a8478bd14c44c9b88f1364f8408508899128e91711e27c1a52f11d254254510a12f42b4a914b09b2f51909f12e52ca52d44bc47895172112938cb34c16c9ba5a10e224259471462a42949f0ce1b49e84b8952d4294470a9a524fca393122a4f44a94207f0a44a8610294b48a93127a14c7512d2e413ea691a06750444d1725a5e48a843a8626e0d6b3a522cc239312b4504ac92d08e2cc5193115a14a3a93d1722856113d13e698c1072a5221ccb4241465c48993b4a415a84a4e5749e8bd1822e48e91926a52c97a2211e1ca222508b51522826083595a17aba9312764a4394a323a8f9610a35fc4a4b313645ca68a393e50cfb)
(br 105
(k 7 25 0x9e284a79351b22b52f17a17423d1309f2f617c89ad61ca3584387717aa384753f254c5979262167184a2889a7e27c6ca8217a4448d92f12a5f8a793f182a98c68a30bd4d46ca4e0994d42d629c9d88515a5f91329a2e53f0994bc52897927394a90bf282444b30598e52649f98929e44c4f8a3a5e5fc60a3e0870fe5a4e522a1dc5191d1665748888faa6254609f611f11f44493895232514b096b39509)
(k 9 37 0x45c152194c18fe4548e87528e58ca58ad1620fe4e9432820fe4085314e254558359350ea4744294119c46c9309554c2d44f0a92ccbf29a0830ca24c8e97e2545589b1432cc8f94129a4b84044197e518a3a2222eab8e509709911f204ac84b17e4bd1708a59c5584c8d61521388989e16a8e89b0da12e5989fa9610e2047f01fd3526425c20d2745c55cfb1364a8a305aa7a4d44a85aa36464ac93711b4bc2544d86b25e0dc2182709e3388709965c0fc55d1b5aca582794612e1fc9f96672893a2222647c8e91713621c5982107f49c4744d16224e8898d13f22eb896f29658ca38a7ad6a99821822c48e93d25e1d4a58772aa28c5a8ad1cc2fc9f0548bf21210427a7e5ac308a704ca5e5a897a821d48891d0e54dc568672262c449c9509726e4f82d4e51541fd5d0e526c274870a793225c4f84fa825ad350e665832c4195712726e549291432fc598932d62ae8b83f8bf4bc2942913d0992d48c95111445d694fc14a35a7e4bca3951092464b50ea1b4b595d0820d625e808e60bf0ce4bcaea7e4dccb15a2342d49326a2cd1b13d3944a84f93726c11a4c95d21c27e508aa2022d20d2418a91562cc4a8551fcb182a53f19ca39821522464dd3f2ba2fc8d89e1521cc1a4c110e394a705f92f4fc4985513610429c87232544b1893a961741b85faba2545b026480931352514b095714a5a472a7e3fa820430aa5a8c12ee298252418932a28d84914e2544088d9361a46112f3ec14e3f97208d29c1dc992de2362651f0994644a88d8979ca47c41972132464399661f64f8528aea365f89b28cbd)))
(br 125
(k 9 38 0x10648d1f2b66ccd19930964ec2f4ab30619c59d630861ac4d88f09e2cc1fc9188f2529385992e24c19a3b8bb2ce4b4ae9592a625c59a9a12a6089f0c12c448d7509345c2ec8fa261a243ca311d19626aab90f0753044f4a997a13e4b8344bb44cba84fa4e45c35a6e1a245c6091f22c2ec2ed4f2de838a9841a2e5d46684311e17ca096f2ce1769b9132764a4918a316341c8492d50c10ea9935444a584b5272ba4549894512a47ca585da0e584878c128e2764554311f29a51c9392d0d64384b0a319a21252868a262f447cad0ee1464a889976276b791629628cb893614d27d1709b9431762996720e0a68faa613b444b788614a4d45494715a49ca296912e2f414689a3a4448484b22eab8a688b22e4c49385da3e19849d7f2ae5bc8f90f13e584838e522247850c8b33e41c8f845a225748a93126a4f4c59570b6334258870be3f8969132ca454b793b2522ae9e90726249ca696109e5588995724e58c6693d2624d48390f2de6582e8b7a3a26a8b966638879274bc4dc549071825d48f85f2de23c4a8948898ea9788e93514759c49c9f12947c1d52f34447c34483a52474b091528a3f829ebda52264c589f1454ec9e98712f52c4ed932c651c3b82752f49c49d3512d45449d6109f5fc4d48b10917a5e4ac9275d4b48938a30fe58c9d8a11725fca39075348e9ca26a8884dd1f25a4ec9e85d2c249c9a8e52fe296568a914b2245545f0e513c6594d2de27c2e414c9f28c3949510e6388894f10e5bc6692d13e2555309d2ccd3)
(br 105
(br 104
(k 8 20 0x9b8939b20930d6a6946236368264a32fc5a4468a90da65894839a3644c7f1350a33948093b1351fc988d947c25a508b323649c2e4a313e0fe2a91f47447c0d68da522544c89f11f44c5f8a314d2e4bd07329a4749b88f9ca58c4f9132942c29b9312765341b92314626e8988e8da0fea388e9b247d7b09488f0a127cae90128e4c451a9a47c6598e1422aa22a7291f0d63f8c113e4b41ca554438c726e4b447c6b1969494722a428a90a719c27cbf14744c29c3584f94a2f45f94618e1fd314bc4b475264e50e61853512d5344b48118e634a88419122a420cd911558cac88d8d94045648d08d2ec2e4bd07f1012fc5356317626e669131514bc6398d4a507)
(br 132
(k 8 24 0x4b0ee13c2b48f0a51fc9d84713e15a4a8bd28447cc10c723c4c844c751022949f13b24c4bc8957447ca3aa615a14cae8be1114a5550568532d24c49d93d28e63a4e23e8d831c6b2a44444089932c48c899472762548d88924e5844695340457497a9e23e4181ad1f2cc284549762225388f82fa2258ca282789f09f23d2f29a08f17a2552f2c665813d2f2f64388893754c2a42fa7611e4589189ea364ec7707723e6384794f152404a991f49c23e9d906276599ca26e4bcbf)
(br 94
(k 8 24 0x2220671b42c225e8a825a363fa9e49c4fcb884f97ea28395456a4514571752948893210e518388ea33227c9309929e454b91371965f92f2aa4c53f07f5445188b2a651c4451f11525254d070554d440445b1212a9387295329a52c899752c22549a98951460a8213d27ecf98d2f651428d015742941ca9b8a52c63168394715d55422c8f0ce1cc3951f13e53c9909323446c8a91123a2cc4f91f28422d015a42fc8d83fa9a1d447d1113f4bd190cb1012b44a9191426388d8bf17b41c918cb15d44c1b44f23e15a9789f18e53c519521162b42c8a5152284bb)
(k 9 27 0x6b0612029b91f5ecbc92729662488907504e51825740da9f94b5641fd190c151422c5689f14a1165c9660b93945994611e4d4304b32520e2728cb23641d690ad36411c8909488b2942953512615a46897ae2226a385912f19c80889a3a27c2b2a0a221262248398232cc7052916464951421074a4898a523e3648e9520a114a728ad112204418cb05289521c4486723a2b4418fe1ca3680fa3e10e3b84a91627c1ac4441ad194dc1ad292d61cabc83ba3e0eea988b08fa7e27c8311f16b4d5073341dc21c8391f29e9f84f102404968c11164f44a91e11f3344e86728a23c6c8390ae0ca258611261fc568a510e5e43597e06914c96979169515130d9035841c658d647a7eb586d0ce04c1ac7706b13c1071ad3f5e41ac5724624c32d2f11b25e8f847a9e1ca32c5f93a2b43649f2a446c8e8cb06b444a794d11f3944f8ad2cc1991ad3f0da4746593710e53c5992f0ba2264f98d1b21fc668e607e28c9b91f0fe464b191d15a1ac8992f17e444b9264135252205070fe1323aa7e27c2d6515354bc334ad0992942a57523a18241ca29a72b25c49888f11d2623f8a531a5ed6109309486d4fc129524bc5288131a8d82d26556131247d3510263441d451dc53c2a44fad21828e841d955649489aa4e2042547f31a152a297154c15541d35135464264cb09546c5297515aae82a50722c1fc66a2223e46c9e91523a4b49389ea5211a54883af65144f81fd191722a44b44f28a9785688525a2ec4989d1162544699a7288e83f872a5e4c8c10994449888128c1fc9788f11647c669561011ca4744fa4e334584a32cca7))))
(br 101
(k 9 35 0x24c2f4730a19352525aca090158d2f15744ca390724e15a12e555091522225d8b3a020bd4250f11a47443c6725a4d4c709520c17a8995125a60cb188f26241ca385b29e3645d90f1063069a88d10a2c44e8ae9524f85484ea6a5389a88f2ae4dc87898a4e91853c5ea1e31c309412cc20c20243d4306920ca90ee1d450c8117e23c8089b14e1d49929a49d6b0a610425e549262249185d0329320e64182d0ce274b110e16248cb28970ba21c47439a864c54f0a725e4284189727c27a4c8972cc17e1744185b0fe48cbc91925a51c3a8771622149915a3084192a0831664ca8204f1a44f95d13a164408b10821544d8871666c8549761062cca199a19a6384dc990334991acae91108e23c3a8c710e254598cc97a4b810a7a12e8c85e8a92fc969230c719c5da2609910a5f8951122745388f28224c8384a98e4dc1a44dd1944c21e12c7315a46ca38954bc4ec4113149c668418954444a4550bd12a4d84c8498961a44488f0ce554538bb13a2b4a384c906254bc9591b24384d88f176918a68692c4b512723658c8784990125c398832464f4bc88f2622d4a1891a5213a49cb30c72ec534b893d25254849849a525f82648092e26cbf90f14e28a264a912a18427cc70871d4988b31765ea120d6574aa93725a48c9787514e234878891620d64f84ba8221c1cc439411624e89199a10e238951232cc58d270ce0b24744194746c5d93118e9aa7e16a0d64084529a13c4a45d06906e2ac4d92a2142121c4cd2b41c51d26a2345e80fe5aa7e16c2d48f0ee204468751432744a88515a28620c4987733416c479360fe4f93224623c4c89193764c8706b087ac64982fa862eca909910e598b194e728949132461848d8b32aa1cc8790114e1249e84a9123943691525a24e4a48d8b30be20e3986d25a4c91d0ce29a27c9488f2ec8485991311321e3995212a5048784b0e62a44d89494e5a85a9292f4d1)
(k 7 17 0x22a499ca8b9290ad58c4f85ca5a0c25d85d9a21a22984a99a09f4b4218e528c2ecab052a822824f84aa6a24e5e8cd22c1ca5548b4f4176334478ad4a44d8ab17a294a58e52d444c22c49a822ac4a89495349c6684b4d128c22d3d13d5744fcb528a80849d410ab2d511))))))))
(br 94
(br 101
(br 123
(k 9 24 0x7d0334d49f9132565345344cd61474594a499953c2a55f13723c1529392b5f45c4a4a5e2fa26a4c8fe2ca28e8e8aea6a248165351225344d8ad1262c47512b5143129a84ca2a50c898bb256a080d2478478ba1f56b0a1a7e5c45989f87f59cb194915a408aa9452fc17447ada16b264930389ca132498aaa920712d45d0932ec4f171276615a10e50fe2cc588bb0e22acb58bf4d45c4d10591661264dd3f14150c25c7d4ad290a493d1529a9992ba554248ad0e2292a69151495150f26a2494515624c5385929a11e5a8951292c43122ea2a19d29a0e4358ab16629d293948785895a2d68e89492e5d4b089a8593049e9475441024d44b82d54324d0f0b12cc4d5a903314c948bb0b55441fc490991ca23c43891286358a186b16a124a30ea5f424c9a88d90253a3221e0ba25e87afa15c9b91310e2b44f4b39262fa8a84ca52206d089790f4ac49cb309303fb429592f50c24cbb0a325643c5a9291762b424e4793f21c43c7d09e9225f8b35ad09)
(br 135
(k 9 22 0xb51090849820925a9154449533a102a688d05aa12488ad0721c423c4a8910fa29c993122a418c63126848d10e24f438ca90930964784990962423c408fe0548964b8630a412c4918f2be5385712327a09618ca922223c6243e95523a248a4ad24d88d8571771f44d9321221c42b8a91264f9462128c838c5d8ba464690691352644d51d29a1328893d14923c29ca3a023228c8a6aa250c46451ca716626429c772b663c1fa362d6444a6a4e5888183f8c631c298332760c606a4d8992c6524a30991cc2084f8a325c27d1905a98e4982a87f0931ccdd857066104a704891e1dc1b8730b526c7d8690e20fa18c9916221224c9f0639264fc4c89f12e5483ba4627e27d350a48a93044249909f4448c94e2788c89927a454a388f04f1328893126a50c4b88c98e132348889190e22b57d25427c404a73452f04cd1d2642485d202514939150a746407c30ad62e2554a294713e978ce8aa13546c68b122d64749a8d114e3395104c92684898a9213616a3e8911152649a8c7143465111332b4bf)
(br 131
(k 8 19 0x4a88d1021fc358248a211a80840aaa20c4988092209e1c89788112a44c2b52916415c558fa1a2256204468ad5248993f21c4a41fd0109726a184a2929106204888a7074990fb0d61f4489521262449a9130914444387d1065f858c405490fa2485913e61c4187d9821a427c1a4c711b28cae89312a304710c10e4488949a23a82fc27d411f42fd8914157c24d2f05e3125244a95d0d2252979131012a44f16961c204a39133124d54f1012d44a4d11332527d8248bf27e27c4a45944428c8894726a49c8d84fa6e1525f8b12653b)
(k 9 28 0x16225e318410662124a860a0615c2c45b0e32344bce50810964b82b82587f1f4a30aa9321544ad0925288834cb58632c64d4264a91270ea2048491940ca18960b5a069387512751c8f25e16a4a8d106329c18c9b06723a2b83aa6604892713ca194f1062b5491514d4b796309110668822a061dc998571114bca31491364a4848b51a6498a196b0975442486715238c9d8b5a4e14e1fd6105a9229784894312e56824c972261981256b2221d4a883325e2d84b825d6b2be9399f0fe4bca298f26e2a28ca0612e2453318f136126af83727653c9390328e4bc9999f46c1325684c906504478d10fa69a7e5f8488692ae4747289e88130469897058a4e9488e9522369d868a264649595605a8d62ac58a06444498832261fc1820925187f17e2b527126539470c10ce3444b88d0e21649baa2202be8609031d4304e31432269d8d3176438848990ae29ca397e4a56707d25cc189b10e44c2449da5e1461463597522648c97a6e26a5aca91625f44fce313740c3f8999820e2a88bb29a55c9f0e627a0a949d6b04b4cc4dca3286266978a3a9a5c42552b1270692d28a8ba03494e939410ea1f6a4a6a17e17e4d4a91462551d11534249849a2624e524b291d2044551106b0e31025a93b13129d1911927a10e27c3f89f97623c254b51132ac9105d1f421c4087f0ea27cad0be965204a903aa2658c5d93125640424515342498504752ca1444993d2022d45483a8fa25e23cd0965204c101988f1741ac8114e348524810814f4494245ac1744093627c21d3513324c2051111528c1f48d08d34c28c408d30d23ec6108129c53488989424204518a912e2fcad4a4c7))))
(br 96
(br 99
(k 8 26 0x1352928f90f13e4cc439171f6548f70a11741169e8e22d4568950a22924c48112b0a94d5a10a3a1e0d2808b515a3dcd0971092268348b244c2d6a492f1421c451d6109b0fa498b28ba0364aa2a2a61a5410870898fe1f4a68872a45694112a8e84084095221c3e8ae92f624d08408722549f9131652d4514a4a2a8c84090f11e28c5687129a0d28097133227c454a08b224c1a53123a0e4508ea1155242889315647c7d8410da6644f84a8b22b41c9a11425a5110750b290e1a68a91351c525010ef12c0ce8f9111529e83a9155c451cf7089a2a222504b4a7a2d6a185596b4bc80a5609b3dd0f0eb12b34c7b9a11361368a96508f3ec51ca71164f897835a3e3dc538eb2260fa4d90f24d09)
(k 9 28 0x1a24d45890109b0dc2686323a0ef22a404990ef12ea488791e292918a49ee22a25443d114644ac808f74242127795a1153bca10338ad0b24c4218730d610e3f9de4096616129c8b0759331ca10e5393d2621acb192b3bc21c9f0ea15c9793709949ca306941c21e5392613e548fb02c4951060964782ba227791312613e1de89a2e11e8189f4dca295128250c8787127a53c8b92b0ae4ec8e9351de1b4f70518ea21244c7b9192023e8779061f65883aa0622c9703ea464ec9a87515a2549e8849a24381f6a4a464cc9e8a112a1ee8493113545c23d031353bca3877a22538174ef13d2541c88714242454ad222e59c898a712621d1f04cd41454c493b236594439351ee47c899011355a5070872123bc8f94316223e8388ea26759761492ca8388a99913e9189aa3a2caa6823d610e68488493d2824d4cc89f292978a391d21222c368a313e938b0aa225680931137266474ad95326a4ac89a322028d8c4a2210e2ec598ad1523ec4f8962122928a8831662843dd273326841d5192022a88c84fa228f84f9d620e4f44a949282634a89452c25d484931232474a6927222b49a61a46723628498843c632a45a8ab0a7154218eb0b122c3989892626a4c5170731324a8a791b20250c7d94110f474399171264fc98ad2156254438fe1743585908110e2764787320221e1747f2621acb30990b590f4d4a720223c9884c8b211e3987f23a518878752564048e9470e658c458930b52ca4749b96122252c9788f2461469887329c9d8ab46408e1f44989890222ab891d222538b310f23c2185d0ef2ac9b0a31262ac5489aa325949891d22e8f875a2634ce3))
(br 131
(br 105
(k 8 24 0x8f5241f45c89128c454690b928411a5c89128a48cad0a140452827e18caa94210eb38eb0fa4b9890721469e89a97e26a808910518c225c8b2641569a9613dc284bb28c6391b22a58ca088d31a514998f717644c9788117e34422c3389729421d4908b2ac2643395a0fe58c9993f23e95a5226a08321d292c20628089aa9e31a529232a426a8d92b22a23c1fcc392f27a56ca28fb11628a1c8990860ea75901156146b1a520872644a8bb15615475ad22c64042ca4615aa4828d3508e444b90fb2a493)
(k 9 29 0xa91160ba3ec2ac47a9247c528932460ba3887b9432c625c2853d0fe28624cb10f748c9983e9069483493d5844b11e27c4992325658c9d88727a5048f9332c25747d9462465a4a39352c2548508b14444fceb023cf71a29488b44cbb0bb03889e8525d85da264445185d8724bc3ac7d95325e3bc8711e948a0ac25240972461c43fa523acbb05d9de49c97b12394491222041265d9524d84a47b8ef11e2268b8eb2ec8889f2b427c9991b27e8089a9720954f4a592f162204a997515a48c498b929c4c840422c58a6a204eb28a1522c89d8b512e1fc4d8389161d44097f1a41a5651721162029f91b11b574978811264f4a2932282ba849a2a2aa2aa949ee122478338a311e1a42c87f1322d45c8a9156248758ef25256812c49891202654c0aaa2b48b95d2925d4b0b1a29250c478b53562b4ba89328a4bca09172261d68a8f751c2c449d2927a2e4a3875a2a4cd110949462445493d2d220c4590158cbf11524e161455331354bc4acbb16b2b45d51709347c2b4519554444f56302ac711745289326a808a293529a5485c93344c26c558a503392633a7b8ef2844b8a708b23c18c690f755c126959021ee4bc4f0b19ee4fd5313d4044bd2715a1ee10c2584f2c64049393b1d62ec498974cc0e24f845c9f22c59c8f1333bc4dc4f44c1f69988f09419c9e8fb14e25c1ee389162084f8998fb3dc4598728c1d456856902294bf093102126478a711a2b4a94a4c7))
(br 136
(br 119
(k 8 24 0x14e18e26c4a88497e4642448f1092cc504310910a65c92313e51850ca09092c63949594638c7d10923e44cc886709229cbb0598bf3222c4a590231c5d89512223a8c8610825a84bd092840e328c3f98717e1649f94d1f43950913e9485c8870bb2560822455d2fa535090c710294895162464ad07d21e24ccc8ab236154ba9631ca4fc758b916a2ec638e2438b31152fc4789f2ae2d25383111b4a4664b90b616643cc39572264b84b8221268481853b24644cba9d60ad38c4ba5e14e25e29d150c27289e90f2d2394948eb4fc4bc5f8b5b522e4b106125459c8d8a31423f8c88b31ca424b506516d4a5190a758c99)
(k 9 29 0x5117e212525410c74cc2947110951c9f88d09b97e1dc1ac9705144cad1191f42b4930ad1cc558388388ea4f85341d4a197214a94971156254a38c890222a2888aa1e252a498e24cfb14e26e21d2931ca393d2363945190f14d24450cb90d30568d69498d2365445590f22c4f44790f2b64b8898871fc538950fa5092329e047a66478bf2c64f5090fa4ac7d9a61a64f8388931ac918698e62544a4ae94211331cab0ee53c4d90f14e9788489f17e9389389395a5985049e915092699291362cc938952321b4728a72645882c50f23e29423ca111f1c429d270a32442b4b92821f443c991491162649f0409464a55105449f574538c746443c0e6879468d8ab093a823ecd31490a6624b488f2765748d92f0d32ba4c87d2324a42ba4ca6a29c244a48592ba464c72fce30712d41c4899293062c48c9761434d4a99c93525549e95724e17e9f884a926242fcb91262ba1d45898d392644b89553525d48e93d26a12e4249e9516651f12721e388569152926389a92718d0e28f89529231d6915521e2b8a48454bf50c639130589328f84c9a64f49190e16224859853092174338b127a1f4b49492ac4d49fa52142574a48ab18e5a84f97623e2fca712714910943c5c8ab24e2852f149504ab8871a54d44d4a71352824f4b8a3e13e9189aa522525d91d28ceb))
(br 141
(br 93
(k 6 21 0xa7a52454519531662329a91d2be2321064b9462343e88319c398710971fc1f8631774dc4cc7708f2129e89b8ae1264a8389494d412ca70a9294ef09529a3dc8e93714e51c919350d245d0313527a8f8d3)
(br 56
(k 7 22 0x2a421c8f0ea1843f8512521a45c92f27a719372625548090f172464a387723ea789124e2b4458d126634c55431e6894f28c4192f11d21c38d472324c428d351351a254c9f94722c2648195a0d128c438b2932ae83e8759a2559330610fc4f4438a525253ca395122a4c43e8ab0993dc5711d2523acb50f70ae26c818870fa4cc498d11a64797e1ee22a718aaa3a5f4a69350e63ad17)
(br 166
(k 6 22 0x38ce326a4384c93655caf89715a424689330ae7788b27e3dc8b84a49a9331033dca31a20a312e779352124648090f26421d5714b1ee8b8479561dc3dc8b0e3244b30ad4dca385588f4bc938d3)
(k 9 34 0x14326424c810da43c488b92d253cba84914f1642e9890d2464949512924243e90e4cc4247f2ae16a8b89a93f2664c4948a512e19c4994e778519161463b87b88722a4a4308b10759324c4349092521844a8871669d96b03a64c03651a1e27649851ac60fe21d010948aea88549161d42d4264b08ae41815d1d20222c5989210e09947493102674ba989167454248b5152464849492624a4a88753bc3dc849150833ac8c849a6a47c8088b0ef2921de9a8570221027581388a15f3bc9b8572623ac8f9535ac3bc8e92745457c9328c4b04f4b49264d48b92714a8e9192ba4c4a88832121d480a060eb474b89012124643ad35106a397e0572fc948750d6404848a90e612c2fca309329c459032624783988e93502743c3bc53d1d2fa4c4b292927668c8191f12cc784394a10121c5d0a715c93946169232454948eb1464c87512a1324884a4a91223e85188e1462e81b4990fc264b905d2c42646109929cbf03e91d28647c29d3505d4a4b293b28c489230c249c8b9ca13129c8e92904913125229c4b0d24741462b9170fe4c97e5a88f92728e2522ba9e94310247c8c81aa625f8519614d42b84794a48c8b09910e1ccbb86728e2a46750f09929c9184c856132458519d64980967794305d2d4939464d8264878a721c122778ae1228b88b24e23a4645a8a32fcb338c1164fc599151de7185292e1de489010e347449d5713143c998ae8ef2527b898a0625214e77a321228488a89315112c2a4e320226458854a3a2e4eb2b40fe1467b84714a24ca59231c64fc478e51062b43bc5a8a31d61fc4f5090fa20c870ee16a539012cc132474b3232404988ad2128788b08b51c38d2715216123d2f26e40c630244e30fe634b395d2324248a92927628e809322543e81324890e478750a311e49c4249134426451926096574ad12f4ccd30a30a33dc4c49a9de1de4784d4f74cc3bd170eb3445a87594e34cab))))
(br 76
(k 8 27 0x6b47c51cd31de25e9a8492d65a48c90125220c3bd1d2fc1620e93e075aaa44c8493d5049493b49ca681467597e4045694d43c4fc5fa2e146538424bf26a51cc693d1ca4ac94835a0226c2fc9f22e2e2878b114e464399236a417e9791d2324049189aa4e45c59877a9a29c4f81d58415a778d32842fc6991612234c9a90f0ee25243cbf097126978478b315c2fc9b11527c514b123a29cf70ef55c1dc939f625e232698e52c626a9f86991e48c23269a8e20c28c770874542fc93136146538b084397e938c38a755c1fc56a2e25245877ad213e5985f89e9230691d69aa5e2cc56945116474a696943ce3)
(br 86
(k 9 29 0x554a29150c243ca09491de4ac8098e53c4a4bf08747c22d1d26251c4248f8a9172212439d61de53c9f8951622e48c8bf14a4a4878f722e9981c5292024c475afa1ee212488830e22a43dd471d644cbb08b1422344a89128e404988590c71cc1fd5d03f90e4d94f16623c4a4a938c3bd2304a4f70e643c9d8871292ccef0bb4ac9191f23a2e4809310bb464549031c61ee4592630631c23c6321e38c188c18967d8408713ed292461648c8a916740c9888313713e5189308998e5d840cc72aca78b30711292048489718d24424cd31293ec23ca30812ac1649f1667b82ed1926240d0f109252a48878c73ac4c4e30848871561ca8b88110931c71a525c4b094921e4ac2cd19246778949171f651c9389f072404488e32c41ca3886126225c23ca3296524524ef16248d410e318e5c83ecd30972ec63a3aa68a70b90eb14736a6388a8bf34c2fc9309147c3ad0142434c6396546424c518ab10e26c8fa522524543b8ef2aa53c499333dc2ac8193123e24c698529d61b8759622522628194e25229c4f8b91262ac24ca91a628ce303ad151de4ac9194f0a224c630932fc58863a0216294835b0e17e8f8919c643c8b8a71ee308538698f74a4918b93ed2f)
(k 9 28 0x8f0e621cb091d3bc2793315744c585032762540fc9b07d0c621c8f0ef5dc4598e2661de9491d2464ec4b0999ee2b847a9e20c092a48b9149252a68712c248ca79f617226623cf70d63128788b27615c8196617248c5890126e4757504998e4a4bb9512464d45984b21e2a48c85747c21e7b94b11e57cbb9570d620c1189b26e12c4b8932ea40c8f88b0e23f84a4848b908622cb30ae7584ac8e8b92c67790f0ef3942b8fb08722cbb9c61373ac4589b8c659c8f8930eb40c9997711f31c69d6309b916184e30931c65a88c891172a789a9090ae4eca093d22a4a4ba9ee5f831c312664632525a8930bf27c8f88f89f58ce329e5445c849a124cc52c9b8a1a1e7b83f8931727286392e206559230584a14247b91914a2ac1ad2726238c918930ab47c5552934c2e44049893723e4648486b1ee5492929c48c878f73ec52c4d9232061cc4b90915627cef0a49a62acd1027d553bcc49712925745a96325624434cd1095872a520ba8a96531c4f51f24e1fc4f8d10ef2fc2fceb424284674930fe394a90a543c3949892b40c7d863861cc74245484f50924472895a9243c939ee17e18e4ad034041c4248d14d4504488a12925c812b5d48131c5c94e2023123dd6522a5345aa322c4464c485aa5253c575510b512650472a9a0fab097508728240c8a9612ea5749a9de1525384f9f6087394baa921de5c88a89598e699c60f734d2328d2f))))))))
(br 85
(br 131
(br 128
(k 7 34 0x4d415344ac9750e62144b8d31524f4a29512366589307f3ac8f88f0d32ec27c5d2ca0fa4595314213e3444c9612f25a4a494527a2a42691311e2ecc10cb5345685f92a29a668b5069a6a1a2a097929646c968a11762d4479ca45c1294d4608ea2d4c70c708b4b49989729e51c438b523623ca88990c72fca5075a6a524a591b16a54cbc89717624c4589523e284478cd1ca45cb1)
(k 9 31 0x21c2244c86886b564549471624f88b22e47c4ac4d8f71262449e8e531c5c8a711e3bc51ca508b8c7504bf0891a629c8d8b129223c609760cb394518639a654c8d87da5a1622698114a20c59d470bf47c5d9591270fe34ccf860a3e31ccc8b915211f31c998a91724485a4d312a2a4b697725a5149d9572a627c8711f4f45884f9513dc2a232c7f1623dd6f087316979494ac1768d8c73bc236499572968b86589f2562ec7ba469a88f98329e52c44d471674cc5493b1de22e684b094726a5349d94f296514c6a5e54ca491b24e4f4479d603f99a274918a11ee4f8b511654c8b83ec99942898711463dd4d11210268840952234528cd196638978d619a4391b08b9762c4eb0bb25c4aca496f0ce18ca988b22e47c7d8bb20c4ac5db1a18e778a70529765f8998bb12e29c778871d66345888319a1525f8d112447816a7ba564cc7592d11e3bc4198d2a246c4e84099a2fc9190a116344478c734c4ac758ef1a63dc8d9329482247d8eb09a34c4ea82304658a70518f719a27c4788713a46c811de264698bf4a41dc7d92614a5d8cc91a196918948ef634525470cd196305511ca2e432c5f9621a63dd652b42565495d0a099627ce51595f4479531721ca5d8bf11b3bc408569d625eb291716917232c9498d16a2ecbe9a21764ac9785f1de5d4b08c115a2fcc74540b22c43893e244528ad2925e431cc114d28421cd31160d65a8949f61ca22c699761ca5bc948d32a64f4508b116a55c7d89526422665a9e1768f86397e52c176639473ac34cb911e17e4544a4c73bd11))
(br 136
(k 8 25 0x6984f92b2968f94905997e7188f85fa9252c870539d6ab84fa8e2928d88fa5e29e729ca4d4b49412ba4ccbd96f2c62926986d16a10c278588ce1cc2c8a332c10932c670e22145191d23e2b4728b52562945092a28e2cc34c9aa3e4b89a8bf2ec0d347c948b32e253493a12394b393511f52c1b91509f25e99832ca7212a48574d314e4588493d29a524598a0a4e196998952ae958ae8a394e8c8122b38d647cb531c2b47291e2ae11f2b4528a106b52c1c4b531c3e89d08738c47c95aa20c65885191e1821b91b0c126a5984393e1091c4bb0ad28e4a44f88498e474a08a71761ac5197e17e29c9907d14248c9e86923e22c428991622d4478ee141304b393d26a4749792922a254498eb25c46ca38972ae4ac5d8b32e4ef12b2a69e9932d25fcb793b19627c919292e2534a49334248a8b31c623c9a94f25e544fb)
(br 141
(k 8 26 0x26a14e2cc9aa4e534bf132464a48729334d465d4d07d4bc13a5395326a9484c9b206e0fc8b11d1ca5a88714d262594948b31421326c8589822b44591e7b89aa46146264a51812ce29a4784f11654c508a526aa384a4e526a6685f893a6a6888e9721674749a9d60e53dc819351262945c92e23a4d4d30699a229480a3e2624a42765fa924d4a690145c4a4364ad1322c44a58f0d122e9a97d16a48c4788e9725342b4c112e132729de0ee23c3dd290831fc6682ea7a1313bc45a6a1deb386712e47c4387b94e26aa393324634cbb)
(br 151
(k 9 34 0x23e60a6a2941de20695a823345089591f4d428c28d1334c998809472fc17e488a629c4d98e45c5c89a868a3e4044d9172641325f8ef26a12718cc110e13418c9f0319326c851a2634c469c608198ea08818a32fc938e513a1c66089719a14c919331a629c5095a1de2b24c90a0c72b4a785f24e4cc8b89b1c629c38cbf4a44a438cc12d4b0a0652ca89450ee51c498b52024cc9190922a4a45191927a17ea485313644c468e51a22e4294a71de4783bcad2024f49894926a40c3452b0c74a42f89b0d327c4292324e4cca78cd172264479171c6a68245032564545a91924644c9487326625c5c8a319a58858821c9f1c62142989b1de2849d04b517142544a291927cd79832620fa9a9773043055706722e28cd904397e488424a491924660853132568b8a7a23422e5689118215c8099a2fa40456a4e13e304b50ad2e42b450499099344589351264cc8194d51c334971a60811362943e89326a4054125214c5f98e75814a4a52b28e244298a91426398b2f22b44d856a2e142538991b21a666850972256cb88f2662d45894f3dc304fb16709390268894a020d64492d28e56429d2b22a464548a096a16a4c4692121a2191345351521a45a9091265648a856a52c584b454902bc84a4c71411292fc7190329a9392b1f418e4a4959a24684f85fa064c840d271034d4a695922a24c8c92b65c4a44689923c40cb11f60a0a56989350631f4478cb9ca4b41751518b11e94872a8e252568ae8995e428e999f67b84a43e98e3943448d0be62cae8991623ec47a2648ccb)
(k 9 29 0x1663343dcd924e38c7785f05d04f902948949de28296844a8e04a518949b24048c84092d26649c6ca3a1f628e4c451afe2be52d172de3bca531c4647b97213e9185d8939473ac64c3dd7f1353bc5fd2722e638474f724e45c919f622e4c81fcef23a719a235a3a2144e88326653c4f8b30fe25c6688e89a1de5887793324e1ac49c870fe25c95a2618e1132c43593e20c3f89719c14c2c4ef2ec31c47d1d22e334a79f60fb44c418638a614ea784087e2cc204ef162424f702e889962334eb0fe3ec7b9320eb47d2309723e32e539c6ab82049a98e20c3f8ab9c62ae2c49f2662ae91863a4e2647589328c48c1de9691f204a38972624cc5d840a4e3ec3aca71ee24c8f17f13e23cd317e0f74d42fc818c65247295f13e5344755912e07f29cd309a3447d8bb0bf3ac3dd5709717e23a5da2e1ee24e3dd355f41ee5f9461132fc719260a115224d1d2322b4c709b1264788992711e918918e513d1469a9deb098225227c4a55f0810a94a4ad95d2664b4395a127a4ec8084fa3a4644c48eac20fb49c9e9194d451c68a5629aac83452725213e4a5130a32b24248a913252464c1adeab8205571274d4989752b64048cb1e638a69092ea4f4128672b24048a91909f4742d43f05d5842783ea6a252c789925c1624f5cb0b34a54f1261350fa5dc9d8bbace424bc9312be939132325f855c55d2b1ca565332125148a92d2324c4ad8aba8e166439272c64ec5f42fd4710e4b49d92758459c4cce52f65c4b195b24e5248193b25aaf8166728ad1fcb18a703ea562664c4b195f152bf91560455d7509765c65d3b1815841fc630b1abe21cae895b1e8989a97e29aa3a9e2b2204448590a6b022328992918e2a4958fe4ec5f98f0fc17e9a8a8a9a1525855f14e4985654d2ae4d56f3dc4a4728991262522e854ac209c5995d0ea2546989714d2ae4c5032023444f8a394e478b092948ccb)))))
(br 101
(k 9 25 0x12d4a4a926e978fe2b53f16b13540d2710357449d4909e0fa5d83f8c216b40ca70a916a8d84785d8c61fd470ad1062eca0813c994d47712712f40c8993e13e50d1110325e49d332fc264b31f653418c57d112324dc9a93b09926aa38a6a4e0a957ca8a3a0e318cbf08c91e48c53a061492ccab94d2364749a9035dc2a45351908c9329a93322a3ec88a5e0c62fc3386126649c8e9351663ec4cc812221f88e93514557cb88549323ec9508e92f2220f83e8aa4ec938c111d2ec1fd510994641f47d952132518554992745349993b2be338338b494e44441927176b587194f4044bc918fb1668a93e8784f87d84f94e23a4c853a6a50c5993b2ee2fd0f09928c4392924c2cc2644043b93e57c57d111114ec2a29aa9a184444b50a74650f28e50c43a561761465492b0cd0aa14c4189505d2241fc4e92331a58cfb28a176488a49b21b220c4a96325a4ac4503fa6a254990691765489998d1ac4a57914e0a62525347d12a08eaf94f1522465e54919c9f0ba94d24e126c28c4a6a2fe888ad27c3344e93f25a2b44887d87e0d28886320418c8990e1845a85494eaa91b0a91cd071190a743c9388ca562aa1f47da6a26a3a8b8a8a152564aa9430fa1743aa2a1524d42f8d90965e45194d2b29d95f11921c4d5410959528e89591926a27e21c9914e23c535271153ec5649f93525661d2d1331194b446abe598259590ba4ec8e9132665043a8610ee5fab251c439792c653c8d895102514a89493464cc539892fa4bc2fd3512b1f451d2712750410e59a3a818524b31762c69f87514e2b45f89f9321669592f4a4f7)
(br 95
(k 9 25 0x16a3dc9550c4889b0fe23c38c459664cc21c3a894902568a70b31dc54c9316a20c8093d40c4a93323e49c8e87529e4449493f10e8d89a84fc4b26a8d8a523a5484082d8c62d52f06314e1fc50c8f08f46c12c6b08b2b48986087195a59848969444998831362ec6713541c264978ad04c9c64d4899270b64cc4590719c5d8b31824f89a847c9950410e8ca865c42052922a2065d54906b16a3063e8971031fc2d89b0a94a44084d5712448a84c9292aa23d4109a9528384f92a9785547188b264464c128613e8f84b11e8885c48c89112a5250314e2048395a0c119c488551761fc298a911618422cad07e24e21d0f08e24e43c972cc4a48a93314a2cc9aa367584b4439470ee49c488979267186b0c12cc41887a0226c5d9290719b2304ae84913211ea18a917256c9b9012d253d1b08d9c68e85ca2a1c64054109127c83a2e2262b44f48a9324cc25256902266445471290ba5282b52912927ca38b51762a48196312c878528f745c2a42651131258cb89332ea4551b13b11104b46c1ad0710650c994d44f42753522a2049309315a294ac93509944440a3a22246ca49152e413e445350ba664c696d30a5e48a9752a211c4bd59252474a2a3209943c21d1b25e2b44649f2824cc1a5172261328a82ed11124454a9304ef)
(k 9 33 0x3a8770e64044384525a5d90f13e20455cb327c1985b08b25c8f8732063dc1025988a1164484b1260ca22e5244f92a2244e87521c22c438931ee40c9391f2f212c4f9061ac464b484b26e0b345cef1ca3dc9393d2024784b49996650c7b86b0d24d826a5d859a3248ca69de1ac8d89323e49c438a660820466966518204ef21e1dc9b8392528880d22a42e92b43c8091d09a9ee174918951d65d8348eb51c23843a6e1de8f87b9261de449273044f8fa1ee1ca5d8c20ef3048791d25a49c289172062a47b8394c146c4d47792d22e2a42492b24e3dc48ad607d3049688d14a24c319452464ac7b91b5d41a92929c23c778ad1462244d8668fa11e182518ad13657430a1e0609464393f1571443991708f18c0e488842222ba83508f0e62a49b94525a45c44955142474490c114c12c6708b9824992915a538438ee14e4f9c608b8a4a8255c548952ba454255330fa46423d1b26a28ea78568ee779761deba91f0ef0fa19cba90e49c4f8f73641142b45348ba92778770ef2a44387792a4f4728cd20212a1821f4ef4d425c8996326e45877a223dc91a0e14e22a4745393b20e6c49e8872ea7789f1013047b9112d40569b28b8b31ca574b8856a9a5d824a3e1a4448a927a4d48e97521e4443069994b2f2544b496d2ba4f4be93b2e25d48e8b329a43c8f9570b344445c8e8a3124c124e18250cf714e7d8778548548fa5e41a847a7a464248ad2221ccaa8a1252538539f61463089113a14e5a843a3e0ea3b8d907791f16a5193e9781d44888928c1899d3623aca094527a2b4ba856a920ad365190bb4548e871a223dc0ea5186911a23c8a88a5c846cef1ca0e6608a2952474a094d0a749c305170a923c0fc9528622c4f83e8729de052878730d213e4e83308e0ca4b8931161062e96626a464f70c13ec1d4b915a13e6c84f96a41c99)))))))
(br 97
(br 139
(br 119
(br 138
(k 7 20 0x645110631fc444672ec4acaf08911ea589d1661824096222239850cb15d416c24cbb0bb4cc2bc998811723591d15626d2118716252cb70bb13a718ac8992fc2225894348c4ac5b90e2aa096a19710b660c908b72c22562b54526e2fc719472664c48e8bb43c56ca588393a9782752b2925044ad072c216e9291d09d4844853728a4cc988959374bc4a443a5a1114ac9b857a0e2cc9888f13e2b4baa1224a24652d1126223c7f1112eceb)
(k 9 27 0x564898524bb126584ba8bf2260a091e9288395a585212b22428c887a3a4c54712111e538484bb28244d2d058a1ea588791925624c8e92d2c25049911310751d0910a05e95a5d8bf24229c9a94e4b44c873242294408b526e48c428609692924244d93a10a5f8969091324d45f9268384251319c11a294aba1223cac93724652c4289917e2749a8fe182589310b1464304a6a1e475331432aac49752b2534a995b2c250443d372464948ca8e44c98841a5a52c41ca7053a8e8e89b9192b659cba9612265649194124a47496932424b70b71632824d4b485d2922464d41a54915a0625c8991492bc625252565884d4691844fa8e28e5385890f46484a2202d95724266d132ec4c8ab04594344d4b14d13a2652d1092862ec33a6616e42857a5622627cc88892625249b92b5bc1374845f84594d52d7b2924d450cab8e62264fa2211311227c4248896e5d8999622ac428990e64ac438bf5fc15a4454b1112bd2304e88952ca69213ac2bc5b88f193266338bf2e656c16c5f97b1cc2bc850bb2ac4ad8712b22c5bd5309093a13e21d2d15e424459d61362fcaf8ab59c4cc484af50c2bd2341c5a47594120e1115a4af2a6524af8394af55c2bca72e22ed254a444c474bf20e2667594b22229c55a5e1d621e5d83f8872a648c9d93723ab78514b113e1589d8ad0b550c4291d2469088c91119c274b72b61d6848428cd4a49681828488d1624d491937334538850d658490a66162ba8282aa92d2b45b9872ea17a6083ea2222c91a2614343cbf0c14bce3))
(br 113
(br 91
(k 8 26 0x8d93f1323ec978430fb23c10e2fc47a3646425d5b2f626c810973641029f98212e598978fb2b2484ab97b11e6256f08e880a264d92f27663829d2f12c4bc7708d90e274a29592422c4504972fe5ec4253f1cc8a90926e4742e92e364468a12022c44396f14e2b44d87718219c7d92f16c4848d94311b4bc4bd4d2e61f6bd9232a6132a282044c8c11722255b0569f8a1a1244c7f13f17e1cc978bd92f26225c498831f664cb18730fe0acc71b21362593e09495a4fc9798e24c4fcb53362cc4a49b2ce44cc58b793f5ec1fca51b2264588bf13a3584785091144c319192864d4b38a70a10a14fc9f1ca13e1cc9d14a1fc4a4ad0ad21c1dcc108c91e5897622a276888cba5e534a289193b26e514ac8c14d4484bb12f2c48491928e4fceb)
(k 9 25 0x9f8928a522248c5353128a224acaae1769988b092a7e8783f90f264539371330cd43c4dd2124656c4455328a15a3353f0ad11319cc70aa98e43c7d9451294fc8a88723c4a44cd4920243c4c8fb22a5155725a13a12923a8992131c538eb12346c23c9708893e4c8a392143c2844490125229a4c9453342ecb11092429f91ab684c48f21e608bf25e2222342e4870ad23a44446d0f2665f88788ea36728998d609743d2110f2ec17e94965246474ac9214fc4442fd0f111484338bb10e21e4597549412e4584b96660814a318a143cad9450fa2b45c91d0633045f88d166404b108f2422e49489496a5e8c98bf2669787d8338b51024d84d9ca2c65d88705d5d44448091621ea383396619a5d49704799a84847a7e08f4bc9313325621cc114a63a8609729c599230ba8d97b0893ac5c87287f17a234459322ec38a1e1dc35822c59a1e394a2963262524bf0b110eac84ad0f40421c9f04ea664ac3342d9490d61c44fa1e3649f8eb4bc2c4444bf156236538b30ce4c49795b2529282d23189f8fe4a4a096113f534339430ba5649786b13e514991767d88894531c9685d8b94853513b26e54c4452912f524a183f97e4744941f4c108f21cb08cd14354ca69571634bc61c609952da474a68672e658cac93351c7592b43cba865d1324652450d3511d4ccad9294fc2c49d91d19a5349496612f43c43ca717631c4f97517e8082645398214e5e8534c12529f8bf5144952112f4b44bd3115d42519))
(br 117
(k 9 30 0x26e27c588a3ace8393126e1fc879932c249441c19ca71668da6a6644784d5072aa664a493157c234b90bb42411633846c99292554cd10a4c492a5213f3344a4af17611c318c710727d5b18345422a46aea11621c1628391a69c41ccd15f2143f857d075fc47ab228e3343f89d1c451c3894d34e49494a9604e95941ccd2ce5345d85d16252c4d51115a28e6090f10f454478af8febd841c9a9764a4598a710a26a9b8b12ea5c45691b23a43c2d28daaa20e8a931292495211152b64c48e96708e2367d93721e1dd2f0a510722a428b125a4749a83e84ad2f1627d8a123a4b4990ad9072656710723c23d4908f4c41fcb309d19a929b21761263b89d06729c4583b95a1764f89da2209741c24283a6e25e668c5a2226ea5866b5ead892884976b389d95523c0fe4096219a51ca58b1125484479371072ec4597126a6c88a96625e8e884a6208122a9ba1e13223a13e979474a4ac8909261744790f0892b4278909761764d42ed891dc204a71822425c89896625241cb1089334fb2dc0c13353326213e5988721e16e6c92125e42519)
(br 125
(br 108
(k 7 22 0x948a52da286909591412ca344a08d6528af2e2262ac88313e2ec2350708e15441ca191324a9491e10225e13e9891e21eac96d12941c6715f12950d151291434bc449610ba5046691324a4c8564a38830c2644810ee2bc9584697624a819622d24dc18d25286344a28b34d49688389495e26427d351295b44289496a2e471)
(k 9 30 0x24a4dc8d8bd1621a48385ca4633441d5926211a88811eb88c16248888ead2286e489d92627eac89d262a392d12119a9a89a846c578b119aad976162879130894b4a2872a960bb224a71472742c4b92dc12e9a92d172274818bd03f9614d49188f13e514888812b24b45e94e1caa183f92644c990b11430cd3069293117a5048193551c9694b2422154925e26c2c62e2579472dcb38d117a2d431ce53265142bd6f2b217b484bb0812745bd7f14e27c48426d6f13531c408908aa126ac94d0ce8385686395b41d2d03f8b62d4990bb13e24263a2220e5885795b0ce4aca389929a21cbf92e0bb2b4b189914a1664e8b149413a24c4489f14e296af95e19c888630e62f44086d1365152f13515a4445eda70b6a42444728d750c58c88ab25fc644af8b32da41c969352425883f95925a5144d93216a484a492d12e1ca4c44daf635cbfa5e9f8274a70bd1a2578d712125cbf8b513f1ca11e408a726a2bcb11471022cc9693112e2d4b71492ca5a457d3f29a51cb387112123498ade0af1fc5aa5e8da5218e15e3440fe4098e2244e8c11293946ba9625c5d8102a48b34450f059a2220852cc710243c7511114b2224394964428e929552c635c398b31262b2a18ab13a41c608bb12ea084dcb714b2364b4874744743449913a3044b9495d416aa597a1fcc127648c8e860a4a2ec968449ca2844e9692522e43949907e17624a8796e2beba87316611eb684c97a21e5685a49741c3125b9431822cc1fc5aabe27e5d8bd46c0ee3f95e5880c42e87f31c5989915e25c2923b9622924e881159394444bd0e50b22e44c8af2b42c48da0e468b693e0b71624e8689761742c45c9ca5d4444c70b94fc4448790a13e8e8bd08e96e444ad14324a2c89d92328250d4904ba869482a856a7e18c4fc8513a2dd071892524fc989492c22acb69592222d42dca11622f4af48515))
(br 129
(k 8 26 0x9f2422cc4c91323212141d5f1ae21c304af29643c264bf14d10e2fca390f2c40ab51d1923c52c5f89b17623c9892129cba8a387111e2bc5f8b52428d82ec998b11ae59cba98d2ca838b322620e4d90f23a4c48d1331364284d53308d424a48a713314e4ec8f0bb4b45e8838ce26a484b123a4656d0bb1fc41cbda5e13744c8c95b06729644c83a6655c2c51b2622fc51c99a420bd41c8d91929c4649d25e568304bd2661824c95514a25e26caa949246a0826d2f2d25248c88b51457c29d2f2344bd8915f2668e8a4ada2320cd4654d4ec23d210bf4c4584564bd9892fe584989494bd351750ab4d426d092b633497897af62bc5056906917a9089a9162da2fd3b41c4751b40426a5f93b10a59c4d51b2262428391d262464d909094b35c8d92f2ae26a5f85dafa1768986b966304464ad20e09956ca70cd2344fc9b15b48d25)
(k 9 26 0xbb44c2ed3309e2accf98f2de5d42eccd01ac9b13e5d89316e4785dabe28657899a7619a9585b8ada862e45688f3162ac9d9354bc2762f4889295544699b2fe2ed150af92f50c959490c6594a69410a517a8491528a2dc2bd3513530466a022be3349088f18253866890a0227c3891308d4ac5c9b224a21e4386c82ea8621e132849072224d5331011633647310e29695a5e10aba8224c71422d4474d9454136404a18a72224393546c21c428ad20e23cba9410734cc528b3274202a59160e521c2e88da0256c5291511e31c999111fc274bb12f1c9116a1897a365d4b09250ba5c4116a09b220e6249292f1b29a88390a2c28e89aa1e2aa142b4a2224a41c88a9246521056a6652c22d1b0fe2028788394a21440492a3a44407f2d48113a8a97e20216e9a9312125a4a488126623ca6899a822668889d08729c5d98207746c5551125e4945688098227e50d292961691dd1508da6a8384544787f2d4810b4901304929210e62ed0f09f888ada3b94316a4a5491492742045b891a0e6c82051114d28a87a3214d44480860a2a4a46c966589ae11107f24623c8716209e22256d212ce5d90711522258c498ab2f64ec838d933e5f8458b62fd1b202224498a1256304bd9631623945da8608a9625dabe27c50cc735cab8672b23344b8af22643d47))))))
(br 136
(br 113
(br 119
(k 9 26 0x12b1624843688f10a2564e8330eb66c3987f2865cc4547589494225e9c93d0875bc58899073274418bb95e37aa38abaf6a58242959d6ad89c97326c4bc5095629645836850c95a967585c8a49565c52111513e51d2f09d1cc174438fe918569433ac359214e4588a59ca2744f82bd394749a89ea52464aa96918e55ca89092c6b385692118e554a891d2c616e31caba5e27c20d091ca9d8908b797b31c9e89b16254426d632ae52d3713d26e3045897613e19c3997e256056a525791d27a2e434a723044751917b5449289c9764844e8a396f22c2ae9e94111618e9593b13a1885785b24a51c6393d33e59c8e842a422e84a5532ce15ea586732623c7f14b08b59d231570389565d93e4bd130338570fe3584e89f15a51cbf0339324f5a70bf13c4e4a71152f49184c9351020fa5e96228651c8c97b162475830b89831acc71714844f4134eb2d62869c88f10609a2d89e8d62423189b2aa0714853714b2864dc4f523494272a5a321a14e53512327c0ceb58c3a8652cbfa561165549b86325623c7321d0f)
(k 9 27 0x16e2e4978812121f4b795117e4cc8d97b26a26ca482ad2f17e5b4bd9350da2844d8bb2f44b921286236484fb07d96e27d7b31cac8a70ce4bca89350fa2fc44cbd23615aa481f5352a27284d5212124748a8cb2365456d07d0e546d191132361b4908b7ada95827cb70fe5d86385295e2c45e8cb0fa3945fa8614299a6e0af24c2bca113223c2bd1b15620c5d89d2da4645b82852f16e23c428bb212454b697b2d6464b988319a2fcab93e25c9d8a726675890850ce52dc4795d1d65245398f2562f4b693348c13a27ca08a51424ad3711a26c7588f2465444b9162cc26a929552a226a5995914b18e9e863a7226a9986930e16650d1b22a2b24e52f0635241329a93e48c15e4c85994e23c398b593e25c8d8cb17622c69c5529210263a3226a4cca593928633460d532922665687117248c7f19508cb2a454b593209f4bc9a8b1182a89234ac1024243498e5248d9330b348c21c9f25e4d859428e5a4630724aca4a6a4e88f27a10ea8825c478571323f98213e4d84ba861824584d98e2ec17e4c94a13a13e358cd13623c91942b882e89d0811621fc8f196524568349729084b81b42694769c275711ca438a711e15a6382c5594845c45ca9223613e9192f24a52499ac20b35c49b0b49329a8389760c65291a2463949a9191531ca929332722929b85ac8b2462049987f2ee2ee48cb34ac1a45c92519a4645298e1510949f5346441c44ca3227c1c4a50e526c2643915a234a484c8e52044f4c70992844f41f4c109a1843994909e1b44088f11a31c508b20595648c86d2ec31cb92f50f))
(br 119
(br 138
(k 9 29 0x28cad0ee1cc5589b0d65d44f89314e978c11ca4dc50c438a705d41c24a2e8ce6444f9a61d6578a3ade1a62d4579060949d6a39711ca1fc9093755c51c7594331c6b84a5432ec174a187f1769f85a9214f460c7595924a878a18bd2a643d6312f16b50ca88491422b29089b1564dca09691762c51d1471472aa43d590a89729e883a42286be8a9a5227cce8ab9ae64434c5784f8a32742bc3112935c2bcbb0a131c2bc9e93f29d6b09d1325ec5399107e674a18a352c172524bd12528c485a732a35c21d291710c435c9f0a1175525371554f42f5435dc2aa3f89498e19c569632ae15a7592114b1d65181fc33a965a84c8ba27c52c3e869a86c383e9592ac554a8a6e2863acb14bd2b0991a7584208d3972484494ab09928c5c43e85a2b2288a084ca7a5e85cb1228632a4f45590ebc8478e50ab2c54908e97252409890a1e15c490811432645e8c20623945e95e0ba11e4389d15613a1b86128656c13a7594615c1d64388f0ee58cad8ce4dc6b8b224a50c525474a523)
(br 148
(k 8 31 0x8987284e9762ec1b15e494b693f136528ab1461fcb388710a176a38c75ec6b813a0daf6062838c71ae958408312f450c21d2b4dc394a8a5e0592741495a2561ca4ad7b2aa2b4338d726409d2ec9587f18e21d7b29a0625292f17a848758bb1134ac9784e9351d64ec5f92f55c9f109034d1323c5b8af13228c20e0da6e31d7b25e2149a94218e2dc44c9f26a2fc9790724c2a6978589352a25649e9554aca394e12f07f4ac4193a126568c714e27a9f8979ae2ec4bd210ad17655c9f87f1ae29d83053a5631c2b88f28660c5b9372ce66c9da96398588518699caa68bc8b34f44f8d72da28e2b52148c0e644cbd0af1f42ec8d113264264e50fe21421c5e8852b44aca70a74845f94b27e28644c9f90748c4ad370a12f255c75a5e0669e850a6a14539)
(k 9 33 0x538eb0b113d2645c89e84ca4a4acaa93a27a2e8539462fc51d8303688f10a154538712e5210cca7a116b186b2aa55cbf93724226cb593b15eac89194d24a2487593b13658c90a3a8791325e0ba17a5a8d314948c275812c25c44d4af11e588d717e2dc5999b2d656cb89212ae09d50c418d72f223cb51132565549784517212c6b8338da4d48e932132a68c714e34c29c32a3493a474eb15e2562e4bd4f46a4bc853a92184b08921d69da7e24a24644c264b11d61629da7a292908b1a862769b9550b12b42c4e50b112451d5b3122baac9350b527a95875a5ea585249289315e4d48991d0722b4ac8a113a1f4b114ea88ca93516660c3097f2c65c45787110249443c992b255497843a562ac8985790628c5f8b20c11ca69c8794914658991226274928590e6b4815e60962256458eb0e22145185a93a226ad8c71a61d69d8a392f4dc9a89d92b2ce4d50f3221cc4bd234642a62565a87311e50c554b90732342cd3b09d24c9b84529a2f4978311ae1753d4244bc8793e1ad3045695526a1f45092b1552f53910728e0d2908aa86113a388349620c74e51d090a569b895a6a07151d0f0692dc17a38a7a276478a893d4940faa89492f2644879371624d4c193d3041c45188f1ae6445c98326a4dc3490f464bb)))
(br 117
(k 8 25 0x7107d2ec1ca422142693d0c221c184af132469150fe22a978838712044d4999960d620c6588715a1fc578991722844793a17a25d4309f21e45850cbd10715a9082f54743c3f894aa21465c96d2c42b45788b34c5248486723a4e41fd291912645c8710aaa6a4f8839a61dcbf09f08da6a4ac27c5543c4d52114213e478468ee0fe5f8839a62bc9194e15e8c88790726a2422429a9552862d433a5259c5889ca7a52cab91912948c22d1b2dc4cc41c4793334c4397b17611e1fd431433342e5351432dc8c895a5e1769d85398220eb398e12b0b14f43349092b12e2364ad3b27454ca743c9c8c70b122a46c2baae464ad9292d64ccb3)
(k 9 33 0x1f4468bf2ba54c308ad10a21c4ec2652f394528711421cc1445296529a21ca18ad31c1a5152421ca5a85097622d0f2b64a40e54dcbf1764e85f95e13b44c5d8b726a55c358a722a32c9f11313e2eca493522a29c588cb51c5e8698bd8408ad34c1a64096f266654bf484ab86721e12e34c48ca716a5e8af13f1212048f0d325e3b84b8a717e2bc878b14541622849e85d0ee4542888514a2ac9ca425a4848b5182264469ae26635cb293f1294d48795722a4f834c9316232c9d96e25235c2424797a27eae96d0d32dc34d491722bc9a90f27628c5897627629a4a4116508ad11a389765fc9292b12b27c2eca313343c2ec24ca31834f51513309f4aca702e9761c443d2116a524d7156226454558b73041acaf143189286504929752ba1dd2b26a4cc8993b3162dcbd8359569785744094226c5b88515a6698e18212626643c438b72745a9532764f8a514250c9e8d30924545c8a7162a8a0e058a1e7289096622cad85f93a1dc948af22a24c5ea3604e9a64bd2122633458ca311351cab94b0498a74550f1071dc454b110f11e9e84fd2946c5446995e1462428397612e2125d8a3236176a88730633042ec6716d1dc26a83a5e11e3584d507196538538bb27c1c42c846932304af05da0e6997a0bb0814a497a425b850895a8e0e29488512120416e4acbb54c4758f14710e4f85188115621c56947454534b912960c1a4429253045793b31c14e1749c8b50e631d0f13627c5791324615cad9292ccfb09c96621e2cc4ccc114e2369b87135c21c99a461624c8b335c48d772324d4468973061c45c8a52b64cc50cb79652b65c44991546c4c8b719a2753f15627e948d322626e3b869a5e51c578bb0949a625cbb8b928e43c5d9572664f88797e05ba8e35cb388f27a7d8c131e60c11a7d8814dc2947119a5dc4993325e6384e9162f47f))))
(br 142
(br 135
(k 9 38 0x539350da13cb10ca1667d85894e2143684c94a1f4d08410a24c43888d3944cc810e55442c9892721426389c8921691325887d94e4485892f286ac8b9029c99126624988cb16a31ce551c2e4539692f41592c25b4b29f65e4b488d26e2e4e517a32c919332625ac9793f4544580b54fd7118e544b33aa2aa5a498951272e084c97e4d44487514a1c44683f9624bcd9052a72674978810e232cd89890b7454b08bd15a58c728b92b251c57a422c24dca893b2424c4a39a225e4f84f4899422d48c87114a1449f8ad17231c588bd1b25d89f8a894b14b5a4a685cab21649c853a8e9e865aaa27249871060a724944587f11a48cbb23224a28c5da621769d832d3d1824d458859058a6a4c95f18e978588c72422ecad09c84c9626b89b2e65349797b0c132c394bf09925c584978894ec25d130e551c4f8b51671ae5d88c89b31d330539962962be4d9324d4b69b2818539350921c45b825c9a94ea38af0c650c458b316a27c0bc6593930e51cab8832ce2d420caf17e16e4f84fa5e2e2bf8a72061429293126e0e2689b213e40cbb0d14544e45894d0e22ec568a32f4132a18b716440c4ecb3464eb0a70b11364f4a31d6162568a897615a9d84998e14750c9c93126e1cc9e858a7613c918eb1ca176518c714e5b85683296e4585d89e96e3882bca72862b47590a242584c49712a24c4b489e9328a9de17e26651c60cad27a2c451c9ea4a26cef1674bc3bd2114e3642861fd672cc22ca38a71028d857a6a2ec46c2d52514e7289e8b11162ccb39592424b8569391364d4908979ca2ec5c8ef2f42b42b5431de6386388917629c368498c70c62ec539391d42f47115a26c2248117217a29c8989b2643948992e17a5884b94332e232639666082f4990a72b422cc112e3642bcb132ce3)
(br 129
(k 8 26 0x9595119629c5f84693280a5e4cc405791365a417e99a720a51325397214ead96d0a8a5ea383ed2f226164af9a62668c82d4bf09251c448ad2c42c45593b2fc4bcb196a46c4f97d2d648d5f14e4d4bd95112f2e444851942294264d30cb464a388d36429c25c3e8e52c44fcb5099294508710a72b4908589464b44f83f91b08a5f89f92624657d01013d192c49e98927207e498a3202609ae162146999390a324c9193b0670ee1ca539314bc2185524215a969630d74fc4cd4713331c51c9e95e25e698a69160a71ae5349328e284928ad16a428958e27789f93913d3bc28c4586d10e44c539232425687793e1dea3851ab21de5c8af236364bb)
(br 107
(k 6 27 0x1472a65acaf84f1264d4a588513e4bc4a4810fb284388cb1472be24cb59672a64bcad14729446ca38b32bebc93b11b48c4bd330b14fc6093917e3648c901)
(k 9 33 0x48c5b95b1664fca58834549b8bd3065c44d8c150c4b94d17e32c48c1de4c8778a334c4284c9594ac4d8ad18232c71a2a26a30e91a960eb4048912359c2e2534eb2dc3bcc709b9d638cb192d4a42f251d152464d5570eb26a364a9963296164728bd1622fc699790d14a4acaa21a62bc948c74fc264958ab13e5445f8b194652c5895716e5c8974bc2fd3b24a097a02688812a65a45c8831364ac9a93f1663951b008e978a18ce20c3b8bb0ae77a2a25c9b87113e32ca69252463053327218e48d193064ed3f2fe29ab596109e1fc929470b62ac4dcbb2662646588c9334bc4bd2b0c72f44596f23615ab6897b122325f95113f1152bc5b9252364e45c428c5b93b29622c4b93f2362fcd917215e958711826885b9154a40ec4d8ab2521acbd92b2aaaf826441a7e9985795f27246c5e96115a908bb0b72420b26393e242809a616a18e608bb11a29458943132132519ca55c0b14bc2bc96a524c85281f1422c44989b17e48c4bc7728c5ac929c628e4584a49921c1265193331c18e9c9760a12529c871a422429695107f4cc4cca30a555c50caf9761123b8439625689f8979462ac578c71768a8418a68a1912464bb12606a568b91622be5a88113221c429730499761769f9754ec28e5d8660672849b14122c18e22c4727e51c4fcbb59c978638358bb55ca30b593b15e41b362fc9196e28e2b4639a6778998a1a2a59a2613d08d34c808ab1554ac4ace526225c5d94b26e8a8cb12146c6c8c11663ac28cc72324949c94e11314626d3725e48c7189312e2c45396325a5449d83f8a71622ce949b707654d1b08d853a5e4c4a08fe55c5851527a25d210bb12646c538270c745431c9785954c5895e1622ed350c74ac2524847197b2b24ad2f13c26a9797a2cc31c24d2f22a4d4958e327cfb))))
(br 119
(k 9 31 0xa1ade2860e321c4993f4e44d492a1e2de4f96309fa7a494b1982b389ca321dc11e459a717d34c2650f2ea24c4a54313a4b5474a45187f1294acb19752d66a4ae8a092b4944a4932c22e451d1913a1dc239492f256892851a6abb85049495a5dcba8a52c21dc8c9354840fe949472f6514ba9612d64f42bab609313628e909624b4948a31d64c48c8e32dc5649a94d276998a69332f26b93701262b48b2be54d6f28a2f41d84b1392acb589b2669485790627c5890f27610e48458a561492c56313327a4944f90f2ba292568b3a6a58c5893a83894899ab2304b693527e4e4a584716635cb397527a4c471871ae2156b091929c25a998a717a4e49a92126252c758e3232978a68289352b6534ac8934f45294110a2568392107f51c484ad1472924d52d04c94e9c9310d728e484ba9892622144d52515a4e851898a665e89c9354650305b0ad1454a4899591594fc87a86336b88ab07597a5044f4ab0a756cbc9632962424fd191ae27a99a5e14111e4b49e8b11ae978b72922cc9490f26c52432aa5a822f6b183fa8a146ae93321e3ac2656149515)
(br 107
(k 8 32 0x59a7a5acc49792ae1434d50114e10eb08a52624bc3652143c4d56516b1b42428094626a404892b634c5d9470879b2224c492f15b274b68a72662eca3890a0228e52858aca176368d346c4bc908ee1493948092b1492cd151354e44fd410e52668491909aa82838af9331a652c51883a429485b846a0223c2b9091260dc9b88714e51c8c91527e1fc9f047093102274518e52b62be6c93d1574049696210e388af88f2342c44cd1929428c9e87e1464f4590b514a29c4e8be34c0fe9e95b14a14e58a6a27a2c4b30a54844d4998a50e226a6c9010b32ae6245188928a3649b2da5849c9311354845da1e1024fd4108121e6246d0a327d03)
(br 131
(k 9 31 0x4388f28c958d928a2ce368d19261a2908570e60fc5ed5f34c24c3b1620a634c6891b07e4ac8d023adea981c4af20c4ac5e94e05052123ca69a64ac398d91062c58f06c9a2624528272404bd2ec5291e2c47704ea022ec608b127a20cab88d0e29a84acd3069a565794510626423cbb28e2f8c5a6608f34c810259a62ac9993d1624043b8bd4bc28c579960499a620c4049993d2ecbd19617c959361762f65787315a4042b6908469766996e16e87823d011764a48d8b116e2346c89321e11e4d9430ce17c4391621e13543d3314e51cb195f1b25ec5b8a111e242234bb0fb26c9f060abe17a0da9e8a51165d8ac93a13ebc89eb5617c27d3304e91e404af92b2765144053d2f24b56d09c8994049d90928a5ec2c52525a4384fa8217626d8908d56c136589332823b82a89e9423ed3504fabe6c89a88497a538998a12ce29421c9a9265e46884055f23d2f12f14e1b280a8e32a69ca68ab28e2d4af06d15e294668a726a2f6b285f29a2bea2856a5e16c6c95b34d03)
(k 9 31 0x10111513e9b9392b24a4bd9f6172a98732c652c1ca7da6a28c4196e5243ecbd25616e689330bd26a3444193317651c959291621b4409d61d61293ecb719a38ca4a120d12dd130811a25384dc8a96e2367d9354fc458b309326a5e4588fb1354f5032da14229c2e432caf10607f2646094e07d29ca309928429d3305094e4cd034d4a38c58658810a727c8a92b3ad5f0b08cb23440cb122a22c9293123c32c22c9a91a59881859c5d4d446847a5e1968d85095a1d627a95af62143ac712c20a74d42f53d38c4d4b8a4a2a819cbd25628c174579ca20cab8cd0e52c422c908b914617c870713445993550c29a6596e44d0f0598ce40c2d87f11628c5d8d926656c9584c9032b64cc9f0ee2da2f45d90113a4245195f29c24219c969090da22c3b8b317a29ce32be4ad3f09945443c8092d24a364999150ee56c53a3650416d371153ec9482045e8b32a64a4459c628c8995f50c9b0ab8bd1d6294308808e27195b28e5244493524236458880a3629c9890912f24225e729312dc4595f16640d191370bb0b62ac729012522f49589b8a68993314e56c8d93513640cd3)))))))
(br 136
(br 91
(br 113
(br 99
(k 7 24 0x15d2e4b29150d2564949212822946925e6244d95d29a4948993524e4a44856317212a338b2a328b8baa720bb4a455d1f12a29a4096522a49444ceb1464f445cb913928e6088993623e93a1214260c978a6212204a19960c2464348a12723054b12126e1151aca596f09527c908b31362bc3face28e4e55d04b22a608a38c655c4e44f4acaf66244dd3509f4ec6089b1d6a98a39652f6a1853c87242574ab88f5dc4844557545cfb)
(k 9 34 0x9707f162a792e06c3394d2b28b91911d5e425d5d0975043948c9292a24bc9091f22692825c4ca36544a09132a6b284e95626c2754b05692e398a10972e42649f0da58c9c822a46c52cef2265e92726a4c89d16208d8ef4e4938a51021d4469292f4a9921162464a892513a3094625246cbb09793724e45cbd29c46c09d4bc992fc908a71474942b4970852e45d9173ac3952308d8eb282654b2a5e1de9188323a13d3bc4993b4d428d371371fc9289717614c13272a4e0a313b3949293262c3f9232f650428d4b14749ca98ab09a2ed1f04291b2644e54b44c4d45d875a8e4e823a9e89b264bd0898eb24e1b40d63f8c62149e88f2642085525410606e3a8d20cc4a9192ba12a16c75913114c68b122a5645da2e6082f4ef24e46c978b114a2745688311a1c45c89526a4a49b8610519de4d4a38609ca25c478ab106a785442493d2b2454398830ea304bd13a2c49a8b95044f8bb24257845cc12364a493850b1210249c758a30e24e54114a236274e514329658c9c8bb2a6b285791b0fe5c8a0a462cc5689f11a8484e935176484484b117a658979292462525d85daba1064f8a78c219c15e94a6a18c2e46d1621824c84c8ee2a246c9511b51c46d170fe2144e8b30d24249c8973ec2ee4ec8f93e1f65e88717e51c608b92320735749914148c1f65dc4692126e5ea3613ebc85ea4e494848a38871461465f84c9394bca092112f29c4848da4e2c64f9ca17a3943985e8e54ec54d5911f59c58d4704fa3e51c30a4248c2a67d90928e4084f10ebd85e8ad93e5bc2997927a51c3b925232424539233ac2768f8ad0e646c215392464f4bf8871ca5988f92144cd3))
(br 117
(k 9 24 0xa09625fb329e89194e53cb912a2f453c5aa7228e9285e9f62ba30835cef14f4e4990a71133351708b19a2c22849917a30469871286b48a0851c8b484b497112a2429c85c8fe08b2c49f10724c40af22d213f504919176a411658af26644084fab226a9caca13e4bc4f53924a5a5510a723635caa94d2824e48b860aa62f491a122f23bcac8b212a1824f91d121564919430a722e9a8ef1394f4284bd0ef544495092ec7793b13a5348d8710d25a8a724e164a5939132494919432ca4d48ba3222e44cc398e2724d4908c724a46453d2713245cb30a11551d46389b090a8e5f8459623341d4cb0ef23c598a38a395318e55d551514bc478fb0bf424a68598a9afe9f8a3a464ec9f10918e4fc918cd2ec3342fc990ce2426995114a2bc4f4ef24a42427cb50a722c388bb35c31c5286d1162d453cbd26a335394a45545e9252766242a89518e1f6908aca2e49c3ec92833aea48c878b114e274b90d30ef19c8789513ab48778d32ea8e8264bd18e5783bd5524e8d877aa214e1de928fb18e2d42f491a2e2c5290ef1669e82ed432a24f4519711661de9291b1f65546b92342515)
(br 119
(k 8 29 0x1854147c9a92523241c4391725e4843050f0a128c4fc990d22044585d96248c21e4653b35c1cd4b0bb1ae4d88ba522724a49f92117a5381264c9468a8918879825c89284ea7a2acaa94d28250c9d9170c2474ab85912e4248c8b90d64849a95125224c29cbd2cc22c2753f2fc47c43c7296a4a44a54f0bf1cc394ab11a2b4464949261328e83a93b22e234908ab15a2cc5891f0625c8b49761534f48f92f2765348e88d1264a53906704a9094bc8f85591a164a309325c8b88795e2ba898539660b94f51d13d10944cbb2f429c8a8b13124649096123a53494a462c21464d4b10a12ec9d9372862528b8b50b2464575510c14245589e9372d28a89a85894328cb30bb27a265390bb22cd746c28423e8498314641c9b88b16a5d88113b4f42d49290725e28c9ea42212878949364545c8c116652cc7)
(br 125
(k 8 29 0x348cb23e35d69246234ac86596a1444284a94a4f5210cb124568610948a129a5749a90f2ec4a4cb22a29cbd02912935cb113b0bb2f4391631965bcc494b2ca2548f9472ba544ab91521e2f4810bd264555292ca504a395d16212917a90ad25d91f14126e48ca6ade44c408992764bc4e8972ae52c2750f45c4844848fad2668204b514a2748a91f1a6474878bb0ee27c6694112a5a435ca15e42ec48456cd723e2d4568a5254a893b25e51c658d325214a53839089a4235c6593e19a4ca7222e574a59152ce0a4e09913125e49c8691ae6089e92f24632d091212e44e41fc9f21e5984955315313957c51cbb0bb4dc928bd0528fe28d2947c4dd43054c831fc698a311f44ca1963296c188fa6a2124083885d9162bc2a94b28644c69a422be2c651a0e26e4857707f29651c3194312958d170bd07213d0f27609507521d471532ec4f85da424748788495a8a8a787f13e2cc9d83126a4e41488b2e4c7)
(k 9 36 0x424b392f132544b793d2a622c4f93f04c95127a0c24f5215041fd09264a69752be2acac92127e424a894b3941a44f4b9182284a88992748c891a4a23e2f53b14117a4855303f97a9788495335c0d68f8e52041168f85f0ee57c509251464bc8493e6989b1212542425d9961ca9386ba1e1022ec939512964f49da6a0ab44c52d5f26e4d4bb91d1074bca78b509327a9d90f23226c938cb31c0bd41c1c461212264a787747c9d8b512a26c558cb2ae43c4f97e17632c9a93f2a22fcab94b13a07f4249f93517a6984993215344c6b93e1a6918e510749d29044d211294d4a19232a6838b9232394b113913232c608950954f44d9191722c42052913e2f45d94e0565552ce978bf2a24f432d2541c4a8d718e2ec8e859d0915656c4394f12a2d46ba3e0e628eb294114e2d4a789b12a2fd530bb4a418e698d71091327292550c5888393e08141c51a4215a5c92345407142490858a525d92f12e12aac89ba264644c9272ae43c5c94b17e8b8484d3126274ab94f21e1a6538949624549a8c71965989a8d312112145cbc872a525d89095632ca889aa7a2fc8a84f4919ae4846693917e544948cb22a5988fa322e44e89317a44d1b)))))
(br 66
(k 0 0 0x0)
(br 88
(br 119
(k 9 25 0x1f43b9191c625c5c88d092578910c220c9928621c569c615c54c9f15e09938d7b0fe22e1324f9061325a8758990ee2bc3f84917427c9b07590e8d838d1b24cbf10748c38c5a91947c508504e323c38c918e516a2e45092b13a22c8d95609d464284328612645388f172598718b30ee20c4a8912ba53c568530c624c4f8390fa2d423d1917e2e4bb0ab12622e8c9ae07d04921c97859aba244bd0bd24c1e84ca821327283e9762741f4b502ec7d4642489d11a204a0956494459462760d65f92b23629c1889b09d2ac8980a4bf0621745d9661325a88788f27c918d26447d0ea50c9b93f25e48c9e8bb07d5648a9470ae9172462cce30ac9568f81c9768c86b87d052a8941151282d482b2a5aba5d4b69552825441c9156240524c92a0e348c4f8aea8e4fca893d09f2541e84d30a0622a8875e45684c89a8321a49d13724e116a88b517e276b68a727e2a29794324629aa392526a554a091527a40897891af22f2d484d0ea4d45d9c122a104a88553122044907584d1d42e8d71460ea3ac5f85d2ac5d83ac8f1765546b94f0522fca188716a3484793e26c29cbd09297e50c9d0bd4642742e9660bb22a349511f429ca19471172fc4e8af0d64ec5192f13e328ad524c1)
(br 117
(k 9 24 0xd7047902908bd1352421360d61365e96a11e2f4519f617aa084a8faa482ed211462f4568a10fa3f89390715e4ec478cd17e35d2921c4a41903e99121c990124bd21c4b92b14615ca7891a1e23c8f8a3a0e26c8b0a7045a0e4eccb0992bc254d72a2498438a11ae104bc8cd10224c8d0a497a104468a12f21c82bc9509532d1904643910f18c938fb1169d87f17a2fc1887329e29cb30af2e447c6b8458994d45991d0d728c4d4c12ac0525790717619a6b83f8bb23e29c4e83f8ea2f40fa8c9020ca2a86b8991a49388c9360aa2ece30a72acc1014a925685e8ad2e51703283182b0ce2cc538d2658bd1425645185f97214232c8f07f5b45685e8bf0fa27e2f43e88a5d4ab9150ce5b4328878bf2daae8952641222b4399350b69f91f2ae4549083117e25c5a88f1466b85c8cb2bc0bb19aaf92325223c569a54fcba894a4e4549b1232662cc4988f1060846441912a2664091f07f1041d4bb1415b41d5792b226cc104e89387f5248b8d22846b84116a564524cd15a28cbc8489721965785c97a304390a71962aa3e95d127024ac81916a2945e8ad2f22746088f0422044a8a1072a880721147d252274cd17e54c9585d0ce16a408d723a43cb288b2041148715661411549276534318bb08223a4bca693b11e3a98215e5181491725445c9f90f4d45949495915e43c9394d1c64c8488690ca5c89989190f29ccb4649f)
(br 92
(k 4 7 0x11a3a93215a5f9210fe2cc47907)
(br 113
(k 8 33 0x9a98223c4d845a1e5543589d256244338731764d411e5fa868b8879ca0bf23c5d03188f45cb30bb2f451caf09b32c136478fb15e5582cc53a1e1825792b12132c9d8478a72f4418a39563ed23045c9524626cc119a3943a86595e244291462b429c55aa213a1c8728bd17629c4b9170e52cc9d91aa4887823d7b26c53c898bd2aa494a08cb3829388d0773342b4392864c83e86928410e87848ce52645d8cb2764bc8faf204ba8645c632c626c4d4af2824ec90818d352f2978a32a247c4692614345c5e9330e628c49872a3e0af3952f12f26c4088b96622e5d8cb043a4e50cbf4a40e69a8971465445e8af23e136b693e0b343c4d92715644c9185d8c113310f3049397e29c22c5d90e24c3044b8951664bc459568b823cc12f44bc43d352bc3049a99615e29c4f8bb24632d2b09998245c4ca3e1492fc658cd15e47c8e9652a64ac4c92209943c43c9f03a44c4b88b28d19)
(k 9 29 0x5509f1fc4d88b1354ec5e92b1a96741f44faaa2342664f8999562662ad2b11a20d2904f83fa563493b1044cc4c86a0d6248999215e4485230938c8976454baa2e4f4a88a8a0e4a85d9ca12a9a84da4205a5185451b20410e4a99619a2ec5245da2e32c8f95624893191664087a9224c5599645cba92a2fc6687f0ab19a4084d8cb12e1051b09b3041762fc60a0e26cc491f22e728d21362ac1766449524e4d4338e519a1051715a22e958254bb3042accb09928c1763b8ad18228c65872b481769191d25e49c0eccb1248d95123e0e449af20fe41c498af2a24d49d88ba5632c5da520a34ac2d93b1512bc4b8bf27cd705d88f14e5445792923e21c9389713e28c87ad21768d94208b4845d8a514225c8f91713619622e608479362844b86594e2525595126a28c4589212a21e2ec5585318c27c7f16a14e948949164ac8b83f9433344b89b08f1171766b96d30422ca11a43043488399627c3049b25e47ca88a356409232c26ca341ca892f23e43cbd09187f1265d8cd18232caf0cb1420cd17ad2a6a4c9f608f3ec14e45426c878871a49e8fb13e1954913a0e4c10875e45689a8bf116274509152643049384f9f646cb599619625d592a21ae8f85da521ae5596627614910299a2e55c5788f1965d49794724e4a4558a32368c827e1a48d933136af92711e50ca89962848f9532ba394599190cd45d13)))))
(br 113
(k 9 30 0xd312f43c564a08454952261cc3b96b2644dc8b14e13caf09545c3587797632c5191f18e14b09153c9c9572364dc9090f1f65784c8fb1a628c4d83094223c8c89c8a11f653c4c832a522a28c88d2463ea5e1de5248c8c12ee654c39532f63ac8f90f09b28d270d31824ac7d96609b48c0ccef106246468fb12354c7594e14343c9387d14219c4d8d3182458418a70c22345286d1722845048f12234c1ac5394121e22c508830da2b4992ba3ed4714328e2b4479760a14a4a491917226c518ad22a23cc712917608b31cad16646c918ef11929c5c89945c504539964385044c88b2320e28e94915a45d470fe1ccad91b06613245c0994e4872945c83129e25421c732b697933196172538b31465f87d87d972524949392324cc1224c8d30a61f48993725e1dc418bb3bc2b43e89914634cbf19648d3b0979325288315a14c4d84c95e1323e8b321c5748f0995a44e53b0244c6a724f4af51cc483f8eb24213277ab215e2cd0f2920fa8c8878ee2825742d93b2262ce51851a1e1fc3997e1de8b88b98e0bf0aa54446ad645c6391614622c45cc74a42bc638992e43049c84bd39284468b91665383b8a732c22c4d4a196f2f6234879232bc699f64982567785452b12f44c458914e44bd1912f3ac338fa272918978eb24622d8d24228254c9d92f052234408a10726552722a1164bc57a524f4a487594e2e40ce3f8e51768b83ea6615d03f8873bca78b26449393514225e8c9331f49e88c9162e49491747c2de979172764cca39f65582ae38aa2484369292da4d41c4ef26e43c19cad22e2fc14c1c98e3941f4af0fb0fa19c979553523bc878bf2c20e22c8950a44a4410a20ea2bcb914e1422b49189b062234208512ba43c4795122c3ec148ef1161d4528b911a0e41294621e65863a922526343689baa231c6583914e255190af09b92b2768a9a64d4ae9471163ec998bf21e464539172642644d9391165b41f5192449f)
(br 93
(k 8 31 0x10f544638cb2763ac1290733a0b23a82935248c9b9392da2d48e9610228e209724ca124612a4691d4f4285910322442a2a385598232c9982c8aa608731362945a88b2ae1f44893e2b2388608ae60c50cc726e2be8d823ca14a40ef4ac9fafe46caf9431f64dd5323a13e16a1f4164713bc168778c2266608cb4ec4e49f8eb48d1307788f20e34c6088d0a120e22c7d8c744cab1241f63bca989b352ac8a1322624949612da184aa9351412451708396a12a7d8410c626c0f461095234538911074249a8489a608d4a4899092da1846093545c870fb12232c4f8ad11a4a430a921f64a4288490ae29c5a88d0fa18484865922524390ab18e10e2bc6389225c538249d62d46585114a43c4a94915a0e52109a9f623a7584698e11a44cef13b15c2ad5314e11a095164728e24f94628e2d4ae93311621c5391718e32d19)
(br 83
(k 6 17 0xaf0ad0af304eb0ab3ec4791d0eb264518474eb20e23c50a461d63049f25e20e1f69792b1d646c8784107d48c4789f2c26591948c5192124e454948e512319c4792b08f45c4f9331f632c8c96612628c638399962acbf)
(br 73
(k 9 33 0x13d41cb68a315a4ed092c62fc3e8309322aa4245689f1565252f12e3952910922c3bcb50d35a444d410bf22657c55aba20ea591923a12941c6986127a574a087d11e16a1ca420b59a6948b923a46489a7e1a65ec9a93d27e57caa91928623ccb07118232c8c94314734c4c87d1562a6438509de4ec1329e8b54bd2b083a529181334ac8994931ceb286634a389923256c918ef45c44c75875a2e2346395e0af25e14220ca388134c4688f2662d52917e22c3ad3f23a32d1b15513f05d10e57cd32962d491a0e45c3b88f1722acfb0cb236878508bf21e10234c8c91332d5107595e06d0c22b4579de212838608fa484d30eb27c0e875a760c741d3316a32c87825cd33ec56c7797b1f650d1703eab23ec2846729223c608b9196558408611222e44c87313e1de1d4af1424ec34cc721e2d4998fb19651816a4397723a43c4b9de27c9d8c11f62bc5c8cb54434c8391721e5fa2a0713ac2789714a28c4387d0e618e8b92316a1a64f86995a1a625e4f9f646c1c43e83a906254af0758b92bc50aa21a6a1845c591a64f43689718e4a45c828cab1a64ec2693d14a2549fa122d4ef0af1ca31c8f10910e46c8b9511f618e478af30415e778a31162e43bca10e24c80ee9c9d62e43bc9926a57ca99432960ec20d070af46c5a9170ef2ac15b424ef4a41de308c116a4cc5caa222c48c5311e3f8a88439293bc998b50ee2042bcb912e3ec4f85198e1de50863a8606b31c8f182265130eb0a623c63a1e1a68c822cd32fd1f11718d22a4f4949de2fca888b11a1dc4a4972662e44f88f18232cb3)
(k 9 29 0x12914734cab93f24e46c2ac9192f44ca79332be45c83841cab31c458bf0710ab16494855a1241c418b32662ba27cad17226a4a4c6a2e10e27ca30ab13e91899a3a2524c9d616627d0f09f057836558d325e4cc8b8bf29ea9834cef256574a08671d646c8e9a62b43990e53c2acc724e47c9989516a0662acbf15e17e31d171090af45c4a83a0a33ac2824cc33212164608a134c6393e09f424558ac875a563e8b55444ac074c732c41d0f1170ad3ac65966051932778832922cc2c9170af43c5086989210e5c9330a32d445cab21232d230cb1462ac978970fa49c8f95105592f6cc938978ab52ccc9290e628e4bcc71726986995e48c8d851869a0e2ac31d470fb2b42ad3309b48c5252721e122659d60a321c638cb15a30875847abe304a192324e8b83ac7d09f34cbf0849492aa20cd328e15c2acaf23a1c4468a10ab24434c759721421f49f09f4a448c948c21d61ad170eb2365f851850956474a585731cef1d515))))))))
(br 139
(br 94
(br 91
(br 113
(k 9 24 0x2024544189ba7e6389aae63ecc731a31c6b2b65650117b4fc114550a916c3a89b55c25e4c4c71b408a558fe18e114eb048d212848a88a4c41150126a549372823ec4d8a515a0a45848995b29e4fc952ec24231d1527eb48908f725e0692a49790e1543387510224c3687f27e1ee5acc70fb3ac46a522463ec8f1ca5491d12a19c3a83dc3f88a508bf15a0c72463ec4524c4092916626d430b593b106ab8eb264156404a91ee18e9d9430773ec114568da26c4a8991d62cd27023c419325491508f0dc4c45d92114a5348e88a2e47589546c1cc1cc439762ac4d85524e16c33821d570fe514f71d63949789529c2265a44a5212843b89b08d3bc978b317e29c4a8991842944f96106b2a48e86912a06d31c830ce0e64986106b2643b8558fe1ee26c23c8326e474a08ab14a254bb13f22a7589492f099584ba8952ba4851b11324e11e7ba9a5a84bc55a6a4749b8951551028a8eb08323a8d89aa4e23251c4193725e4d54511944c0ea8aa823ec1cd311195a4c1)
(k 9 29 0x578a281769495e90890937454515470359764f82ed59254939f62269f94b0e62cc44c4849193b26a4c47d97617657883a6e53c4fcad09b4545c8b33ac1d68394f166304a724621c5791328e3044a94d2ea52cfb2624248c93f24e4ec5387316646c8f0eb22a46ca18bb1474ec59830a267789fa0212944c474a726220c8088f16655c7f04a54b27e46c9d919212498a7286156729732c61fc899014bc48c839012125d4b589328644c3f8b327e52c9793b08997663a3e2b6484918eb29a4242cd4b25e46480a1e0ef0972ec5584991e8993518227c23c44c935348c9731135849385b11f2861de2ed130c219c3fa461232ad4b0ef12144d5b0a915613e4992726a45827635a268e85d88991ea785788988d23c8a95b2322269390f1de52c48c9f23a4d85fd572860d69f95308e1768f891ab6156a782ae8991d4a4a19de136938c126a198a0853d452ea19c3589515646890ac24ec2352706b4d422c498ad0cc086a18d229e44c5a9552a6114349572c22e54d14147c8788793e2428e8479827d8b08fb29c50c608608fe5983bc690fe5d4ad8ab2c248cd495d08d4d48e8b0a762e51b021ce529a50cae93527e5044b961276498ef0e658c8a909202464ad94f4bcf713726a4fc938ab11350c9d8a921e41cbf))
(br 131
(k 8 26 0x4d43a90612cb195310924c9b92925e2022422a4b48b921226a99a064eca491525226a4543f88321226690976638a7893156584849752968d8908ab1762c4a712b22c43983484a393725647cb99632064d44a4af1352c45c8a90499764f85d95654c2a4a708352c9d92f3ec3945b4a18592122445498e2062487712e2b43bcab1292bc2a48114151c608871722c51307112915e1569a926252c686122627e5d975236152848ac8a92be8a8454af2ea22c219372764fc8490354c22c492ca236998a093515e26aa29821824d4a70a90d25888482ad0957c588588d226a5c9490a74a4234849062523889b22a212778ce758818069164c849880a0651cb393b2125244c8a722a4d41fc8f16246cbf14913e58cb094116f2c6909032261fca593321240523)
(br 96
(k 9 28 0x27cb104545d3bc9a94709548cbb1021ee438ef1d49a91f2ca4048a93f15249d3b0bb12c1de5d956212a587793343c4d42acef162538b09265d42324d4f72bc13e2ae439152124ccbb09f43c4197510212c49a5622c454fb0f716610e919272664aca5884a26264595190f726c8e88b0fea1826c3f9ee24cc70c70f71f62bc9fa3a48c9d93728214e9a83e9661f698a0614e4d4ad961266514a48b2a1244c47c4d262758548eb2ca6a4a98b2afa5348e9031f622a8089aad242498a360a91d663899956156464f71de978438548a193511f5148756416626aaa8aa936ac89a9566a4f708b49c50cb28bb18e1944594515a1b5491350b24a829cb2ac24c94d13f2861324da3a09a95626cf7106254a68993bc10ea494d1352644988b35223cb11270a72069a8ef5a48982c4f71014bc4bc49a1e11e81847a264fc1563a9de2ae8f87ba8616a47c9593b31d191632924aca389311631c4c91316a5a4568b10b1475410a720243ca191508246423cc74c4e3)
(k 9 34 0x759230e620c9918e1f64249593b20244c9992320611c2a89713e1fc6388d24c5d8ab2322cc4d440c458438e647497854926154468eb12a0ae5a88a9228d97b045a3693849a321744ecc7063a324f849c8f26c624bb166159394b1956718478a48bb38c818a715e24c4c95248cad9612664bc95a3625e938908ba1295249793611e599412f657ca291d26a564848c70ab464f707d89923a57c7594b1562bd1b2061c4156948992822e48e8b312e514ac9092be7b85793e25263863a324d4670c704bcf723cb08a12aa5149889398e504bd96d38caf94b2ce48cad93712e43c5792b1060f723c8789f28a504fb23a1765993512f3ad4d02fc8f1350bf23ce30e343d1b09331c3dc8b0bb07d4bcaf9372960fc8f84b19c23c9715e424236718c72022cca38bb2328187ba464ac4185d84a4bb3dca091d26a2e4ac8c73ec31d1350c04c93308694a2a5b4ba91d2464ec52d6126e574a6895a121c44a92f17e4c48793546c4f88c9292ac899de03a9763dcaf0f71ac3dc4720623c5083f92e2e4408419151ee6383dc819760d8808f726c3ec3306718424cb10f72824748184b2cc2cc9916518e12c25d332fc18e5eca49672d249ca3a522fc8a91d12224c778611322924a4b338c2ec9f969292594359010bb2ac6382a52915e2cc4fca297657450c91a121021c43091a4ec465610c7404a49ee2ce8783dc972325885d8e340c31c77a825d44cc154f72068e84fc58976226639572c22e4fb0c752c2eceb262a683acab0eb31c40cf712738c0ce638af17e548579f697824cbb0f72fc24c5d9de23a488a18b315e808a59212022fca90995d41f6b2ac22ca3bd49077a9255838cef246524a38f72e459503165654264eb05daca5257d12157431a3952921e40cb08eb1f6a6894a121c62ad3146cad))))
(br 117
(k 9 29 0x182aba52899312424541c64fa5e22a568951292ecb091b04a51331d4d07f1f625e449290b54542249509b48456a3a4d44a45d96706d5549a895336634a3a0e12d224b10b127438c5986125218e184468bb12a2cc4ba2622c38cb507527438cad16441ca70b126a878558929c64c86391514e5c813eb88bb29a46d2910723660d211535644990f1723ec24d350bb11e53894a461f6988b333420e494534bb4a48a93508714a7185d96a2cc204ad11566c6098d0979c616694a3a22a5c88e932274538b121ecc8609151352c4719292a460c33458ab64a4b793114e8c89b89495725a574af93f44c8c96131a11331d832ea5944a91b2464c49791521e274b394b14e2824ca121264bc2c42c4932364ec969252c28381cd2927441cbb246126848a70948a125a48c930932c4a791b2624dcb091d24a8a88a9661628791935c0a535c97a8253c719232262ec5996b0a92425748a989494d498d1325a427e8392d24a9488399a2c22ed592e212d2949485915227c40aae22a8d84ca1e19a52c969295345349792946429c46cb34d4534928e32268e8549214c4d9)
(br 113
(br 108
(k 7 24 0x12923a142a198e1dc598812c24d44b8949521764b4a515629c294b504ba7e5f831d2f49c4e88e9132e410e4b93213f44c4092d28a274ae92126a2fc4ca4a0b8a2ab2a3624a25a5053b0ad2ac528529720c62b54309940427d2f16b4744d51b3dc3dc2d91b0452ecb10a38a1a766645685b3dc405412362ec508b51322c54d)
(k 9 25 0x4547f11d0e54a42d51546c1cc4f15b5ec4a48e9355ac464849212fe50c408a393528a50c49a522caac890aea212a08aba7e0b294a808b92b266c49833286b08ac8955ec59435ad61295051511b1728e84096b27c970424989375942794746c3a89fa024ec8e96b12c2764c92949454cab1350aba624d4a285aa4ab28331622869487f049a522b44a88f29e1544d4a51622cc398b946c26241ab61062129d8b62ae12e729472521fd411410548d2ab8b9252558850b30fe50c41aa625220420d2510a4f88d87f2528e9ee1154a44551d2c22e6978870cda2a3388eac623a9a833a7624223eb191530e19c4f9f604a88d50ca0ab22b4549195d44fc9794a25e2e4ba96114a5ac8ea5a1595048c9452d64c4948b542445444a4a1f64a4ada9a14a14aa093523a106ac8a922a2242c64da5211a0f84db5e2aec38abaa65ac24a41ab611e25e4d88e2ae29454890a5216aa29152827d84d88d25e5cc529727b98e13e949452b2595552b653c9f896a6e4ec26d27242584979191414744bd8b18947c5f83a92916a1a41ac81089294584a913649cad89d4944bcb11322ad131310d22d6276464a0a7e4b4a29694d4848d0aa626c42429e559ee47c4a93706617ead925055a8289893a32232a98318ab4bc0cc730bf1412ac7f0f7276b58a09363327d9321068d84a9760761ee2d8aa90629c4792f08126c3dd250e61dc93892a822cc49cfb2361f6969622aa159204429ca19ccf98d16a2cc5484112a1325f94518e4048d8bb45427e97897a4e2ec26c870b546c2249511547c5885a97e262c688a91f4b41dc638955a43dc1ca3227e28513474c1))
(br 125
(k 9 31 0x1230c1474890909424b5291352a4528590625434741ac9b92d28e5148a8873262a6bf84f09660c908c195b0d657c7294750c28ab1a0e14753483956948c4aea1421063fab204aac64787f1161d4968c193e29456d0f2ec24a8e84a5135048395f2424d452a3e63844d2910e2c493025cb1126234b294d236514988590468e2ac976394878d11822145a8ad136204cd08d2745388d8a091b11a29e8e963454438cd11b1ac2789d14325a504989452422bcbb1561124d88e8ce11e4585d91b29c49c5d9231894d4a68af12426aa795f2de24c4e92d22a2428e8a0b3249ca681fc891825d49b8691426449d9270b64949694d2c450d4b12112a4fab61649783182748b176a192313e15e4d8a18b141c2deaa8af2ca4d49193146c27d4d1564bc514a59262362ec4790e9485388a962879ae12724a22d1d26a294a68cd11d26cb91572cc5c9150c22cc5589531c454ad16a2944a4a10a555c5341652924a3497512d5842ae47c96ab2102106609251d4948cc93b18453a3a25a5044b529129484459122b29188e9261574c49696124a25a949231265d836a4e11a2943f8ad12914a4189715e66c4a55303322c2c847a821422284697224c4aa8646c254475314bc4e89899a112286508a71664a53508b182564b10aba3a254b089f1822ec5c48d26a294918b313a24c148b896246c978a71165489785091a10a5a89518213e4bc879a92365d4ab94a252599610a52e45944691525e2ec49952689ee0753dc5290f15e0864d8b913555c3084191228a8f96916a16a588a713a2ac23a4193b20e55ca68af2364dc4791313647c1022a4f715e5c48d9430b626c8a90f28a9292f14e2c44e88a926554b492d3041066b91613a224589571363445c9132d247ccd0c12cc99)
(br 119
(k 8 24 0x9d89b962ad98326a514ac8bf4d4a92245289a96229a4c8b31b21313651d25e2e450c5d9592b6909193dc3dca70929eea58878c1132294688d748c4c4969361b28389893712651453cbb2868a84d43050f1160ca4e8b103741c6c9570ce52d3b14e455470c12422ac599152d2a084d4bb1552ccb48ab28a5644b4abae250425d2f2fe51c4f8a1a3a2966ba5211b53459a120ab48d1f12d28e25228a9291f23a1b2969ab2b628ac38969262aed7890b3628a4b9762528492325e4ec2ecc10474af176a085da76534848c125e2b4458b1a8e24c4e9992ac4a4b317e1b228e448b352c53419a2c52924256454c815146c8b91562fc9d866a122528c8ac8aba9a968a6b323044a4528b916218c4c92310622cae9611b2424a58931562fc598c15042fd1d3dd13)
(br 123
(k 9 30 0xab8b32049b344458b150c11aa1ad6136345730d117c27d8b0bb20c3353b0589ca6084b14d49c5c89a98e23e35820d3b54cbf847c598991721fc578a9a324ed230d6ad89a93f29c295610d114e24c9f85f10e1fc3492915a55c5c8b136443c58883282a584784aa3e2cc404d918e55823c8d14347d4f23a2fc4744185f93507f4a4b329a1526085593525acc85f8b328662c184b124c2cc8d11d0a913c8b0594bf4a49b1121525d8a692d25226cd109b29e2ccb946c19a31d2d2962aab18a0aea25ab585da8e5749d93f1af1669182b54d49cc191f2420b1a522cc3394d2caa095d15a40457523065132a28b12322aaa58555214fc5fc2c48b08c35e479210fe2fca793f14a2789088fa8a9d85f8b349d4312d47449c9495d27647c9092d1762fcb591d2ac56c504a595f15a56cab12d2ec0d85591a156345210cfa829185d8919363095512d14d4756b12350c2ad4711f1769f85d831c8f20c9f9232e657c5f98b2d647c5987f60c2ac46a762fe2ec9f95f17e17d5355c08a638a08b12766088e96617231c9f11d13622cc18b12b431cb50409362cccd09f0d6688468a79a24fc8e95d0c21148c9610ea1a45299925a5d85f8c1152464bd9431624fc668d124e574b289f28e3f859859081514b08d12ba6c88c8bb1a228252a4292a2614e26d2f)
(k 8 28 0x2ed3f26e4c492880a42514668b1a0e51c969270aaa52624b792514e43c9ba7e484aa95328e50c29d1d1431ca29cd7a52254bb1012ce5d4ae96624243c4094d2523353114d4b4938224b12ce6bc8e8a74d51b0c09452c483947252498106a79672fe5bcbb286232364475212c28785f13f41c2c48f24e51c4fa764bcd71371665f8919072b24bc9094324e2fd4104a48eb1224cb197b2be4d48c92525a514d727649ca08b317e55826a598ab35d4b049c9f85d99a27cb4a526b94b25a464a28a2a822545988d94e2fc8795914a4ed0905da521768088b2763066c880b365cc2ec830fe2524bc93129106408ab29689848c4b4948a741cbb2268f8a18a59664dc9d89525a574a2931242584a089704b4918b39ca5886d14e1dc228b4929504d713b484688c12c24744f97654c2f65d93f2c22fc5991b24c50c8ea1e4bc5c8992b28a957)))))))
(br 91
(br 156
(k 7 26 0x3dca12ce236498eb28e1de9787f0eb4fc4fd3721e16a608519662fca1835a3e27a90a2603092944c75942638cb0ea0c71ca28cf722c5049f9a61de6884a84fc4690f26ea993b0fe24c91a2621c758cb1a63dcb58b3916304bb11f1ee5381c8694c40d6898bb14e22d19)
(k 9 35 0x5845852f24248c919d63dca38ab26225c5d88314e5d45f957166ac87591b6242d4cb0f731c9d8b097515a32c4a9212622844b8c71763ad3718949c4bc4c8c73042aa7798925252c939370a32fc9d8c71962bc29ceb1894849895213117e3aca930a604ba9652a2ca8265271273dd41129129504538cb1020a4348c71842842ae7786d26463972097a967193b1ee55d1f0358e51ee1eeb59323acd30519326884f55729e46c9d8e31291a2979472861d69b8a891b2521eeab8499a21a25d9de1ee46ca193b29e4dc71a961a2125891962b23dcc712927a345211212a250c9b91f3125648b07ba526981de7194d2a253d59242654308d14fc2d453ccb1de1ee508459d6548cc85193222c69921093344c49728985f89918925e5387f0c222c658b5a420a12a49d91b1327b8ac9154c43dcb31a21643dcb913b47c22c75aa28784f4b09313124d49f95125249d1b276304458c719634ca694123eb484fd132ce3bc938a726247d1902d97b286718a3153282938a92ae54446c979412be50c949572a2898719962ce45871a6a1372d4cb97b246534b08a3913564a08b0a4e25e9a9152a2758ac8690ad29d2112926a2ea93b12116638b58a0a4eb4832d2324e634a8a3227e282a194d18e1ee9a91b34c4dcd109f9ee8fa022ae2ae2a50f282584ba94d12146c498af14d1641269e932282309510909ee9489e8d61ca12628cf71534d49097b22659c3ba5e1593dcc70af49c18c5350f12a52ca893b24eb4887821cf72a42a4cb1162ec419232d251cac81f2a20fca708d9ee44cb909327c24c4850f0993dcb492910f51c27d751a21ca6591b4544bc5c86926a27ca18c7276564e31130bb2a4a58a31591645697f2a25d45c8b314e2644f88b1a638c4992947cfb))
(br 85
(k 8 25 0x1c47bab22c8a112258431d191524a4588fa1de44cd10e34042e4544711ca24463a820bb1ee2e49596527a2c503226ab8ad14e0bf1de3e8d12622bc9a94714e2cd1b057a3e2842b45f9ee2cc9491b1622ec538c71021a4548d122c4e42c4e32d42725188128e25c9785a8499a22c8c726629c148a11222c4808a90d2758569f6202102718bb1d620c4589c9292b453cef24e4643bd1b0ef1ee5a8809a2a680d2638fa25ea789f1d62d4458639f622a5391b10314e9c8d109b07d31d190f71d659853c3f83f28e28c24ca13dc5687b90220c4596938c47c404c714e3ec970fb0873dc4997607b8fa2c83ea324541d4c71522ecaf3040fa44c4095705e0e31fcb525646c51d152826745985a89e25e7d9392324ecb59ee1133dcbf13e16a4e45f9012d61a4564a396b18e258d12d227c3dce316229c8ca0648ccb)
(br 79
(k 9 30 0xe322640d2f106284a78d12464ec4584a4e351c13648c0e52b1153ac9393251c4cd031162cc638fe054a886445c8a112aac9472c451c9c9511c448c7517629c0e4244711a24984fce327229d190311292a22648b1234cc548b105524c5395a1a62527191514e2ec6392728e7d8a685f9525048c9512d2132ac8694042ca2a21f44ca72818d11f62ec539212522c48091512c1ca3dc49aca544509011522ec3e88b14e34458838cf727653c958931163447d8a71662ec638ef3425443ab4a0f4388554d4072808712324a48a91328e1fc958c71061a2a68b30b515a29c3e89b13251cf707548c5daae11331c8f9232d653c598af10e3ac458bb2ae1ee53869a5e5046886396a2c4464698eb25447c3ecf7264c104053514e51c7188b2fc8c8818e3152639670c74c431c7195f4ac2ea9389611351d3b16648c31cfb0c724c4dc2a531266132aa88b1622723e8b30b24542ecfb0c15444c51943ccb0651222a4148a10a21a4a5)
(br 73
(k 9 27 0x1c5432262362fc54cc391f09e5792b2521dc399de2722bc45a320fa3f85f8b59c64d8d12822365384886d0ee1de5a8a73ac4a4808e32324bca09330ee43d4d12f28e1669a943282464971433ec5483e8a126626c418770fe47c278d116b2548c88b2823ec5f9a61194e4698610d350c5489b0392ec3bceb08738c43d2f10f3ec538698a71222ea7d8388aa2d67795e23e43c98a462d22643f858a664fc87a9a0914e4898972023ec36a82568c70878bf46c256718990e33bc2da5e22c54d33153344a083b8bf25e8989c91b50c2367ba760b21221c98e23e918308a9989244ac8a114e2c40873bd6b2764643f93326446d231a25c8488458c2568505392364ec5692912e4049192f1a24cd4d12f2762667b9692b22364c91929629c9588da461de87abe0990991648795e2d4eb1612a43dc8c97612e4bc638f729a4e4d309a9c634c919f6518959191642596a4d4879692661c6538464a70e431d3b0af1c45048a93b48c8d82bc593ac1c49b12e14e54831d1922c2027190f2cc688bb05d9527d82821f4e32bc6893306d29c26cfb10247c5489726423e8091534cc10992d60994cc1acb512f1f42d53b15959c9c9191667b8564f74544ccd31135041874bcf70ae2c43382f2d22ec4392922a7d83ed2f16b38ca70991527584ca46344cb)
(k 9 32 0x1392c213c4881b9463dc990921468986911614eac8a18f73044e5470ef4dc29c9ca4e272698578579a64847b8caa1e4c52f0459462cc5388324249cb91392b453d1908d9ee15e978a32622b50116740c5483e99614e7d84e43f8b12bc7d9330d222c658a93ac3ac28cf72ec0af454e315f0fe71a6a4a42bca5038d353dcc113645456893929204264910579329185649c9466983595234449cb54bc40c8b12b28653d3f13525c48ca09511164fcb49590d226c6593915234c4b9d624640c4ba3212f1a62849929646c5a9411f620c4588113632d130f715a32cb30a19212d25ec5696d38c938a910626c5987f2a24649e96f16a26a48c7d88b1522d49f95729ca78d12be25d0f0fb28232c9b93f29e5d83ad392d24a48c90303f9d61a4a71325545c8979c61c6c485daa61d6358971022cc38cfb47c46c40c5ac992462bca084c9d6518830d62464d8b094e25c688b523243c29e8d9662b4ef0a91722d48d88114a47ca885a9621d432ca715a5f8718a319663822629caf2322a4aba3e46c2d9370728ad2425648c8b12bd0f03195e808a99351ca464538a92fc158758bf1ac1827597615a4b8aa9ee1422444b8a5152464419031761f4c70359191521fc5895912e3dc9910f29c63a5e17e5a84c9a20bf2646094f4542725f8f70ea544458a11760fa639a61d62c47b8b522a31c978bf3bc2ec639f60eb2c45a8699ee29c918fb32d4721c17e2ec2ec9c9ee4046587da521828a9191a628e7189ca3e1a63ec8786b15a25c638cb4bc2ed230b10992ccef21d3b))))))))))),
(br 103
(br 129
(k 9 26 0x15d13d2d44993515e24a488992da09132c4ba4a4342cd3d0e624d3f13f2fc2d84b91d19a24c4f88f272244519b60fab687b18614624a6a4b114a4acb08411422869c859292a884786706729448a321b64642d53d0b54d49394746c1f48d8a52564941f9af3361ec4195e10628c508a386612659859aa216c2cc4d11e30c8b1fc51c5a97258c172669692722444b8a710e4944cd210911fc4a8938931723646912130c4d4bf13336c364508b94f41165ca1a0b54f42949113d2fc23cdb26a4cd191543329585ca4a246439890cd5a4294a309a1241465a9b21b24a85a4cd4342d54d0cd0cd4746c94d1a42fd390d915d51c5984997230c5f8a52364cd211472665951904f9721725f893122254b48af0b5464db1c41a44945c88ea7a20cc384b97e4b54310227a51c95a6a172868a194f5244e466aa226a2e434aea172174408c30a33345f8b20c316a3f8b92661c4539353642449992b25a2945f9751b225c4b51b4645d44649c9b620458d491b2292c894712a4cd2713d2669083d95f0a132c4884594614a2d93318619a5fa0e318959230b129c51cc320e5a43d8a3aee246b289fa6a50c2ea95a4e27e99848a5a0cd27a2fd3f16149c969510b22bc519074945349e88d96a22c578b9464c5)
(br 109
(k 9 30 0x1250950da3e8fb2ba4cc538812da12a488488f623c3f8771224a87d10616c1a46509123e2f89e9424eca882494622a2bd291322861025189923a928a192724a46c96820b025e43e8a32765348e8552a23a9392c41d44ca6a11b1743a8cb266594488e21262be489372421b49992714e20c9288711e5c85c8fb0d21fca093312a29c5989921412e19c488ea1224092d10e27c28c3912626c574550e20fe49c9919612e578a4a3e2cc9aa3213606125c7f0e24d44f91f166474928852fc28c4296e1431d4368812525a48c8cb0fe26c4c8951462dc8b0938d250c2fa9fa3a24418c398af1971ecb90636040d6574750ce2543f8a312e174268e22864d52915129249c8112b26e47c3492524e1729c82b322184948b12f24341c93d26408a2545388121a4549093b23a49cab9891a44f5392dc46c4c94d12e4ec93846c7b28c5449f11b2bc49d1d1295744cd81464b504e47f2d43e8652d2214c095112a2444fc49d7923625c990994d44e4588aa2d225c518e216a4d44d1392a259857899266244518b214626c3496e13e236a492d0b228c5093923c1162a82a95e18c508b108f2dcb91350fe3125b9512565b43d9274a4cd)
(br 134
(k 8 22 0x1364b8929d22cc3a4a33064845749503a9625b87110215446c2cc5faa21329f8518e204a578748aa236908b90a32dc9694a0953a53509b12e12e3f8a31022cc619250fb2dc9a8555d446427caf23e2dc2a8711024d44a8e61862bc8b09913614a5792d2925d44a90a0a32c4c50b70bf4642943485793e5885b92a6042a8ca919314b19350991c44e5211725a9391dc1fc7d0c626c1a8550ca214264b517e6246285b8af07527c4b8511625c85896627e1c4951510c2529210b152418c628b10e2294504b72042942683e97e1325c8953a41663f89f9161168f92d20e48c2651b06295e9d88dac62364b56d07f4cc4fc971a4cd)
(br 144
(k 8 26 0xbb826c8130c5996d2364d49d82d4a51c4294a309716a5085a8ae2863d858c499022cc8d89b3341169fa3a29a4a4b693519a4543d84d8aa47527027e4596a508459461028d89b04a144968931b42cc618ee24a4b48a93d1421423d8fb0ee4d44d91d2bc2f61165a9692722fc658770e64f4439151a44d86d14624c508508ae5b8a4a820bf2f20ec812da4748d84794a102ba85f8ee28c9693915e5886c85286923a4f4958a117e0e43696a3a84589314729c9994111e1c44b8459421423689398641c3b8bf1625c88f2924acab8a3106b791f2b61dc3f9072461232d59b2ba4cc4d4fb0458764d8a7050ade4d4c3071144294931352fc2bd2d04acb52663a8a516223cb927c27e6c87f13d22c288610ea15e9685aa2a4ec9393517e2dc604ae8a51c42c91d0715a4184e905295e27a5a8971461d4a105a8d250c1d4cd52495)
(k 9 37 0x7f48c9b867292748b509b33448caf16b25c3987491609b16291b3e13632d832ee13e48c45957272b184f90e9f98b1462fc4dc9523624e96846c9b4f41fcb711b56c254fb0fb18a28d3b15127e3ed5d13f246a189f9275ec2fd1928e22a3a48e95d2860e4a485527a464334b71468f9070d916a4ec6591f4cc56c5746c8e93226249692922cb084a9964ec5d46288fb765745a95b0716443b96133e29c9f189306334b095b3023d8c487f5245445d432245a9eb59472b64ec3ba4a282a1919041a4e13e578458b650d0713f15e23e9387525a454a89612325bd1d05193f47cbf1370f626ea09491d24651b1491d24948c92927641c8a84aa3a9e8938b0ad6644cf93f3024748c98b30656ca394327a4ec22d1b30c254af8bf0b64ed330cd20e454a89471961ac5393712221c998b518a2049e8c32924a45c9f69a81964587122a28c9a95124e464b51620cb5d49f08e92a22c9b09555c294519d227e498508459491b266845aea13c2844b9d212e318a70ee0e24d89e89763c07ccb0cd48c55ca30a119a2d8a689528e46c4b9625783485793e4649384593213e3a84594a1163b9571625c816a1fc4da7a04c939161845385251b28cab8b11f661827ca30b61ac3b8c31265f857c8e8c34f4a098d2461c45c5513164549493b2da2f6a785a94129e16caf13f1225f89f88b4dc2c52d16d2ee66c5b54f46c474a792d1164f5350e92a2334a1a4e2ea5744899124a8c8a88b12ea4f4a794147cb30588b52542a8672325b42c51b24e3a42d9514cd2b)))))
(br 108
(br 129
(k 8 26 0x8325c3585b12246c7587115a9f8619321ec4fc8b13f2cc41c17d3d24c4cc9b09b09e4d4cd01f49917c1f88d16221ccb059a7e1225892a16a2e4a304584f10226ca53145384d86689e28c4594714e314b199753c2cc458459961965684fc669365888d127067204c308314a9a89708110623452897116698590b125419a9f9261a68d8c50c508130c3194e2ea334a31fc2042054326e57cb693b0b55c41029ba321862050703ea36a3818a7214f4649fa66306938950c345c4985923c186218af9a616abf8590e20aa4a8ad19a14a428b31461472948b10e1412e4932364cd2112705aaca5e49d88518a32e939074fc1fc4dd5b15a24e48d975444fd1d12522c28c7495d2728c8ad862a4a4ed91040a4a49caa9191544949d8939354dd2108d0b558c4889b9165388c8b134c4fc930951514fd2b13f4cc9f)
(br 89
(k 8 27 0x6589393e07124e4b8499d61866595f10e0cc4b937286588fe0fe9184c90a26e9a86191632e4da7e26e44c9686331627ca522e0b24849aa36196b184b885162294b909f28c4f461a3226e4d4a186192e1ec9392312a28c8c95f55c13e9f97122e4f4a993514a2644d8b511628d4f07f12a2645a92114a8f825c9922a4f4a98a32422545689b0fe294af07d06509f294ab87b12a3f83484f8865a88509112a20c6111f21c504930969d649d1704da7eb184d8621c414a9f8832764dc8f8871364584591f0c21a42f87b16227c91917072294ab11f14a8d99a10a10a45c618ce32cbf851a9e2260bc9b92d12657ca79171d646c8b13e11729428d1324e48c8d88d94e32c8a8591261c47f07f08114a24c652c4b7)
(br 139
(k 9 35 0xab2549b8710c616e328b9132458b711e194ad91f2864dc929730a79169f95d24e4cc7584a8e611e3187d0ab25640855926668668b91ac2dc4a87f12623e4949b94314a24c2f1d64384a94e13724a51cc1916b08c485c8ca5b4bb8cd4843ac5784a9f648c998871028382ee52a422bc3f8c534c584194958fe23c4fd0730c23e5b89695e4ac6189f90249d1308b464294226458ab4fc255212da2444acb90f6242699190b92348d927266454ad15d12a494b109aa7e4843f84591f27215e9a86b2dc484d3126242c58b114730c34cfb2561162a666a5a1d62ac4692b0fe60d2712b46c21448a6611a2bcaf9351722c4959232662446191b56c2dc498c345414a9a92a0cd4fc5d4c8983106494969151222dcaf24e4cc698c3314771410909d6584459714fcb98ad2da246839292723ec4e52b2322724fcb112113f41c58d251f64ac8caba16e49d1526e0cd2b44187d24e29c558914b44fc8712730c2dc93a661862b4d309b916628315352549f)
(k 9 29 0x7485595d2c4628b916a20e4b829aea23eab8af92567c314870e911f3ad230e916c2649295e0813345911f2540fe659754dc49832cb10cb47cd309b28224a7496125a24caa95f26e45866a6623e2d5710c51a67d874829895053082204234b73a4528668b71dc2956d14f60c53d9f47c3a5551274dc2654312514e1dcc1ac21d299853c9b92a7d93d0af18a47d1b0ca4653509a9d2619131350a724c1fc22c71132bb97515a1965a9130b525a46c5388d1722bca7a3a16a4083891d2ac2e474b12061334558228ad255532820ab2e46ec5588d23a454a78730ee4d43898f24a49caf16c19a499471962d4a7a9a12e1965aa6e0a33142eaa992a44c3198923a34c408b5172528939372c425428c6693563cae92d24e29c12ac79416643a466b4a19a1155705cb1e5a84d5512e2334ab92912221440a9a16a388baa6e34a9983355727e1ac9d88126649c3898a27e49c4dce934c9f09f8a89d244c8b14626e8d85926a4cc9395716261a5611616e44cb712e458fb2820d29c8711132ac1fcb12463ad3f16328c28d330b74b44f44d88b26e5851b052a4a3ec4d94114e1c45595e08b30d6d0a523a568a184fcb71d65291b2e42da6151f1f64cc9e8774d43ac1c49749c2b447c6184596e116b889b0b92b44394a174938b12462bcd30971622ac5b996092956458c319649c8a9350fe2bc3e8b216a4f43f93b2e2584a99773125d4ae96d0b21c45692722a0e29a92a10a15e5289511e32c408b116e498114b104784a24e47d6f2d4538c31351741ac810b215f1fc4d8fa0752bc4b8771261fc2e8c31023882a88b21417229d271ec5352313f3ec2d52b19616e4ac659a614a1444992d23a4ac4d96d1f634c658cd14e1745895a19a2c49527d21))))
(br 98
(br 129
(k 8 23 0xba91727c9b895256a485394a30c4885a8cd60c2fc57a7a24a388489461251651a429d3713743448d472a213f1a53316d45ca1892a4e29a4f52b0811223344d524cf92d2c424427c3e85a92a5886994a14e4989ba2e17e2c4c30b116a3682489128c2fc7109f22c4fc5789f1653906d08f30c2344789127c428a711613e49851aaa18d28cba94a5c9630da9e8d3182214a988b15e6045189f27625a939172ee24c3053315129465d9f13d6445d4244a513e2fc49aca16227a408a351d19)
(br 158
(k 5 17 0x14922cab0f6594a98c316e204aa91325227e30d391552c44ad3b2c653cbc919)
(br 134
(k 8 24 0x534b28d25e49293525a5842094d2dac898111a294654c08814645049a9250ea234a68a52c64656908122c164a68b12324889f9392823884589f09f244618a710a294b90249622e4a3139544146c084d0d65443f8cba9e1722c48f06929434d3f0b20921a4951572665e4b497e17e1fc5392516e2145a88f0ba2bc2c4a50b222c4aaee077214489390e225440892ad21024d449139294156518b266b0613f2363482d93711b6944e49fac655c58ca395ea488d9475e4b084083496292840a9a1825191908d54434c27ca32e42e5810a30a31223a85d149204b891922c3028c8954b57512b09f2d69c8c32ca2caa68bd8692be4dcb18a307255c58a822824a88fa2e2725f8a09020cabc92324a4b513)
(k 9 28 0x1461391a56533654c7d98126e5543ec9a91648c4d5270388263e8d32f225a7d9153322557314e494998899392aa2a87d8cb0da254b11390732269f8d626a5f87dae220449cb99332c226c4ccbf12a3ec478b90fb1ac578a326ea485c83fa7e6193e08fa6a3496128612549d492b651c47caf125124ab89aaa217ec19551863ec4d53317546c244a31252c419a9296f5344951322ab485fa3205a0b928e6695e19a2e8c30d605a43857a3e19a30851ccd1862e4770da2924089c92a272aa84a96224ecc91904f93f2e2a686d2de2a2aa95712a8982549faea5a4408c315529a8991b292ad82555b4b426a1a4951868a89f89c95e46cb48c323234cbf1194cd2b0cd15e24a41c4fd3717e4ac2d59930a5242d416a9f8cd2aecf8d32765b45794924e464b10f61c45191327cc1a522ca11e4fd492aa1494dd8317548ca196114f41c95858a4a09c99a9f8a7b3e4ad1f14f23647cbf135147524492b631a2545aa2a1624e4c1b321475d52d08fa7e4d49c91b25a164bdb2223660ccfa6603f9629f8d326a2945796d2721acb189ba660651fc9c87b13334c8d99a4b5290a994f2561649493352466a4e26a2365a8669225c8ba8c8a9a8c8a388c845972b295b12725a949550af4ac5f88144d17))))
(br 88
(br 138
(k 8 30 0x3041a9950ca0a43a8618b72844916628c5787d16a0495249e91f0da254468b736c524b68121b61a64f96d1891f44786da5250c368c30c10fa2d481050b525046093d2dc25c3e9660af49c5b8b3254690db524af95d11e5a4089a50fa1863693329e4f4a1999102284b68b312a348b711ac8825469129104468812da1f5810290822841906d8658b64f45a95f10ea492206196a34c488d21c91d15d14e4cc2666d9221a68b8c3067236b18970cb0fe598a30d32dc27c174c32c647457cb31b62dc8106d2d44b4a487d1224a9d21b6141244999511d630d2710e50c598b70b728c1ccd308d25cb9)
(br 143
(k 8 29 0x92a7e3a4c88bf05659419a4694317e2bc65cb523a49c2352536c4e43a48d4343051716624e264950bf29425d550974844993f1226d8a314e25c8e84f8cd43463c6d0990cb2d460a2614e44c810cb03127d2507d15e2d8578ee16536c92a521b626486aaa05736c498ad16a25cbf086aea0c2aaa5619629c51a6e27e438929660b55745194a1274fc25d5f4843049f9331394651715527e18293981122294a18752547f0af23624c6689724e50c90865166294519552325c8408578fe1965a91b16628c338418a50a52342d49515e0b64f8bf1268682647f11b28c5f9430ce11a538398a32845685a92a246579b60328ad36d3f45cb714107717ea49272661f4bc9511d229c568748ca10d4fcbb927126234b69515941a48112329465d191412aa8e88b9654e40771f50d12e29cb90ad0f627e3b9512824ec8e93726463c1d52114a9584f855a2e495290754f4d3)
(br 153
(k 9 23 0x7d12a30c6983e890986408186ae94a6346709518428c3d2948c9212861543a94927ed288699a16d272528bf2368b8a894f19a818db0e61b4534a4985244be8a695125636c4f8bf09f34c3986d2826551d27a14e264c108daa210291886a3234aa48a6a2e232bd89eabe14d36d431232542fd2b13f40c525272420c14349f8b1a2e27e1f8e924e4f46ad2b17f55c2644888111e6581a5634842fd0319525585151474b50e94b441c4b4c89512822350d1033a429e86a7e2d44a8c8ac621aa68488cd1428b8869f62064647da8612a1964fa6e11721a3aa9211720e53c8ca1a50c9b8b504daa281b0627e1dc60a7a11911e29c358fe24c3b90d0721824a89b0668ea9b85197249c60446c6911e2e4268ad2dc1d48d0990ea1228c96929a3a4574b915d4a48d8ca6d8a894320626c4b8228ca4b49396923a0831a43292d16c27d390634644b5171192923f88e8832d41a49525236aca034a923a45ca7e4a48383b89baa2a79190ab10c27ebb8cd40c40d8b10349c1774fc6527c16aa89811d25a51d13f16a338afa7615123ca191924e1b61f86d96e29c25ce909727d630a394f5444a4b51276f4a492b0fa6ac619212de51866a5a15f3a44f969172234d592b0ce4ec9393d09b4b48c9221225a42b53b2ca4a48c9432a260c9e98b28e4ac8e92734d25)
(br 148
(k 7 19 0x14714745c44d3929e24ea48519f613e9f93716d3a4958a493f5444fd43057a2e8c89fa7aa89270b51fc2d51b286132c088f12613249c5b93d2bc654650bf25c51849cb52ba66834a32132b69b6234294b307f0e945c8993b2320fe6d89f95e9289085ba2e0ca658b299a2fc618b1a4a4f4d3)
(k 9 29 0xba81b4a4a4a1d29591b2328187db3e1f64ad1327227e5296d3322ca494b19191462f68191b31aae881a5a24a574b523a1d2475550bd93f2d212456a4a5746089714e0fa5a8fb0c22f20d63e95d264335391852724ed190b511a1548d8610fa9b8a481e9721f5990b91d21843688d2eaab9b609ba4a5197f2926645f8971825986647512e5549593b0da6241c86108214a8c9490db29c6184c91a206a092d11d34a594651554e4594e911d07f44cb192d146312a79072929286d8490da2645288f2d50d1430fa294c296d1f6232ae852ad223216a9ba4a284a095527e334812865a87d96e1dca08652ca554619250ea16a505990322341c84fc3a892bc89f9325441424744dc692d41a4950a11d49d9210b50b54ad49157504aa8a7149494db08da7e5c846cdb2a25548e9532f650c9d8fb1534dc92a9e1494ac5a91b3a44ac2354941c12ea49990ca304759572361f64a95116a2dcaa9020ea29e5a87725a54c619432f66149295720e44d191a625a50c4d8cd12a4749593b1262cc518972ae11e5c8c09372da594a197e16a8d831982292a88a7949236578544992c69f89d9a616a6184b433a4625cbf97b17e15ea18aea764ac9b9211a64752540d3d22e0555544842048ba4e256a18aa91734c7d9371214f48da922345b85093224e294929d21173a52d2a209545d390955e4244b91630da2ae3f92b1515dc838bf29e27eb78aa9d645c4ad1b05f8ee9d852ada2924a8c3a720fe9b85ba421d2544909021d296a1a14a45c939252924b45a86d2264f46992b4644e44c8b92823a44356526e4b41d53d15150c4ad270cc8ea18652a322ea45c3ea920d2408af92725620c8d84f1461325790d232232618a19825a85187f27e24c908da11e2564845a96307646c4b9272bc9540d47)))))
(br 83
(k 8 27 0x1162ba5b84ac7f264c111a34c48810a5b88d1224544b8932ccb90931662550d0869325782551f2ac4dcad11e16e5a85b87f0b722c698cb0f62544d85115a4752105a96e34c1f4c145c0b92bc63166644ab97f26645c9386b30634c2e48f0fe2d490a061164a4818559a65948a94f1662444c9511824f84f4a12664545691b2a22868a91a4643683924240c5189e8c615ecb95511923c2d68fa4e14618d3308f8aa18cb502a9164f8518a12dcb911f26628c810811463ac57a5210e22cba9032363ac5189511a1f6578b31323f857d2715a4b9b61334f49091721a2cc6089f30c584569391361fcb48c32ca5449489490253c148af2322644894a13e47c408db16e26a458a509f21451856b220b736d230af9724b90d1152cc4344f8b34641fc9b05688d14a5c87d10a1fd4f12a0f62944a89b2322b413c7d13e2144896a1722cc6d95e1220aa2dc5587d08d104458b52844a8af95e26c8c89932ce9)
(br 73
(k 9 25 0xc127c4d85b9a62ac5f8990552b42b4af166194528bb96533451848d2b51c2643353555c254568bf0992c660897095164948608d216e4e49494933219cb19516948c86d8ad12a28c3e92927c17e8e94a24417e4f87727a484d30c1284334cb0db23a2944f97219a4f48e8e90ea14c3e86112a4a48d0a89723a4b1919286524b6890a7a22e4689fa3a4a53512d1720914b4e912d40c9192912e1d28c88194636c4353f1074f4434fb0bf26a36c4fc7f475654cc4342d613e95aa22ae26448929276bc848a6a9f85995a4ad5d2262549e8db2921163f845a7e26a4c84caae15a309d6116908758db4640ce22d5d2f22fc468ad242518b58a1a7e21aae919242b182cc4cad625c8691913e2fc6d8235512b4554552425784fc8b2ae5b81723a85c94a16eaa93d10d3a4294bf09f5944caba2148e9a610a045972389321665b8869a626a7485944297228c2e4c12343a49f0c11464089a9221824a8aa84a932568668712aa309490ad0752e5215041729a85caca1fc34cc11661849483ea562425689f97e13958cb72328b8668559322144748b95a2045092113f25427ca510d32c1a68b8db2e44fc69855ac64ec508eb12e32c58c9e982485354cd1f0398a30e92565795512e5c88b98215ea18568eb14c3682c90226c2e46d8d20fa4a85f8c134c3a4a12d24a445c2296e1b66593d095972204439211962ac1a45c942156948b72d2474fb08d1822b44086d27a2844b87f2cc4cca089518515)
(k 9 28 0x458b5544608772be56cbd9230b63acab87b0c12cc4accb0ea24a474ad135484998aa8ad34c9f0b324419a45ca11824d4908b31232d4cf91b28e5784c8b31821dc5a9431021848d84f8fa4b815e22a1a5f82b4cd2722bc34c509d21f43b84089615e4c91b2321ec4343492b2421c40cc3d8992048b8872fca50991392fc578ad11d2d4c483350d5e49084f8af3a4a48b325434c9fa7a26a5245a8e90b311d3053f2da50c488950a4aa2578609730d61c45a8772aa244418a34e42d5190b5166658958669029386088b19a204439572322d81985b48428d3308346c2643d9511665f9b617b13e458bf32e27a2d49099612c2945b0cb284474c10be16a8d8358419160ee8d89517e32d0d0a10cb2d420c99030a722043a92a464284e918128c264bf36c32c9095a146504b3059a9e22645a2e5b8204972da1d24f88f12a10e6584095a12236c9291a1c4304a112134c244bf0db6043a4b70db0d275832c9f53c8e8304b91221462bc568b70ad4944d8971961241c44f96a6d8608712fc2d49091b0fe174608871a62fcba89b45c16e5a8ad4a426c810a309f2e4a10b924a1a53d0ad2547507f1222ac2294111a5b46191d0921dc2c8b689111e36c2a87d12e1a44a8bf204508c215a0ee3a88d07f28c5f8911561f64a8db5a515))))))),
(br 135
(br 95
(br 40
(br 137
(k 7 18 0x5e4b330e5ac4c50d1292a4f70b321c4fc6709496a7284fc8750c2c52108aaae2c4c30991862c45291f2529b84c8c34644fc86a4a09f21c318bd1622b44a8911524649b89f8ce494db09ea9e1713dd251b64dc908ee11f22426cbb344544a187723215c93)
(br 59
(k 8 21 0x3324f4334b91a21542647116226a4c8b104c34829d0b1ac9983f0aaac86891226a2e68f9314e447c244a724c264689510ea68486af22ae2bc4989aa628b89f9173a42b22544280f94ab2915162224264d115a54852c2a4cb2369a95b15a2c5252944493927a28ca88950a326433cd10a942c4d4cd1973041f51515a22e498548cd5e42a4578c124a45ce910b2c45d0912b24ca164bcab8bcada4345684caa26242485e9d22163e886a2e26a928552424c44944f853132549021121fc68857a4a6d87288b926254a9899302494a283a97628a6889c8991a2494a50ad24a3456508ba964cca795127a5e434545132ac815e2455958cc39392e25b44c82946b07eb292528a2243ea6a1822e45e86909929427c7d11519)
(k 9 25 0x15223e27e5d94a33c9e84b14617621c529361324cc61d3f4d438d6303d9ca2322a44b26a5385d857a2ecb8598bd46c2ec2d87f14665cb18a742c2bcac8bd10a11c294950962a84c4af2c6bb82583aa6a10e4c98213b2646786790a32c578b11592f4569ee15e2f49f8551361c47288912a18c3488b84e68c3a89a99e2c45727c818e51661c42064c8da1cc4647f22a112268d109932c16cbb093165264c111922e2cc8195e1321b4e904d20610e5795215e618498d10aa50c4d87f16a40c658c115e2b432ca90e42644a91909a2e426ccf14a14a2bc4c9522cc40d3d1a5610b095726a4fcbc93d21c4a517266252688718ce1c69b8b136c4084f8b30a916a14c4c53b15a9f89f99624a47c9ea0610a8d85495e097a06338bb09b2bca710324c4e42e49923242c239031262b4bd09306729c588e317646d0d04084b1264641f26a10a2a9392c22e4818af24a8b8264a912a12c5e4cf1662e45e8b11461664948ca7a23256829c7315aa988fa2a7b829ca90a64d4618891592d45c8d8a321123e8b33942a49b9350674642d48736c9111914a1664c84ca1a176818ad182a883453d08f93219e5488f9a239487058d5927a554b0aae9a89e89909c61d0b013487345190b529e3e8c39c64cc1d68f8e34943945ab2e1a221cc314f24a7493113f15246421ce518246c1884289e1121f8728ce28c5ac5a8cf4d450c16cbb0fe688a19360b51a28fa1606e0ce4f8b117636ccb4dc2a454d1f1822544d9511462ec4dcb11c624d0d06d9a22d42bcc31322c46789f0f628c1649321a32ccb88e2162a612c24ce5206b28a1ae655c24c98a2a1268d89495e15e5da2e1520dc398551822ec578cd0fa2fe4d857aa21665185999e27e47cb50cf4f4464e509923e2fe8b9330e64ec9e94f19e9a8548cb19e215253dc5d)))
(br 205
(br 75
(k 8 17 0x8689aa6e44cab86257947c2ae8ba622764dd6d1135a42e2a199931e36c9a9211435853d0c12c24f4d111f2f2585330a193126ab196149432aab93d2da9489a899ad248455d4328a3a44cd2922e495531a29f8d150d37115484538a29ee286a989aade2d6619770990bd344618eb2dcb68b58b5a868596913d25236c5ac9b1d62ec618b122aab833d4327a54cb099325e99ab21b65fc5d5cd7733a65c5dd8322a9f96317924a9796f10b2864d4d3a7632e3669e9133321665b9311b6ca89891f4a450ca70b716145494aa62664d4598e524a7b863d3155d51)
(br 45
(k 8 18 0x1b61dc439524d42dd0d0b70eeab90315a4c88fb2a4d8c112227a4490b14610e28d290db2ecd1153089344528aa2a221cc30a3136224bc96b22a38c1f4718bd53c589ca0b747c1dc8514640d3307d16650c19d1f4942dc5e8a190b19c2f455099304869210bd3944fc4d8b197a36d3307d55c53d3b0cf16238c8598611233c5b9432662ec52d0b17a68a6e05c90e26421c36d771dc1f9531c6a79951865785b8a909b3948194b1661ac588bb14355c57a2e3e88924245c669350b21fc578b70a52445c8ad1822542e4578a31352545e8ad1664c82a90b125464b283f15a2dcb13dc4cc2dc572d638c93)
(br 50
(k 8 20 0x102b18ea30c204b139458ca506b18618c67a7e0811fc270a71dc29c2b83f186578408a55dc2645ea2e2b22b25896b0772945689917628c50caf1742951b0910f62b24c9ee2625b42ed3736c1dc8f8af10a4384d95724c2ae5987b97a1627284d9023ac434bb1a22ae8184d94632a50cb094e1323baa214a22e4d8770d121c1dd6314e5442951b13f1667b8a313d24c50d2142cbd13216450d392160d44e47709918c3dd451450c42f46d0aa6548a82645eab29e8e509111f224244995a41c44c9722ca50c869311721342bca517a54a6a146136224a51723946185510e2422f4548d11b64348b83511b33c7b8e52d42243ac8592a2e4568e9334b7)
(br 30
(k 9 27 0xe55b55928a124a94a56d1c64948f8770b1b12278451665284ca7a10e268550ea1365e915162115564b28a513333c7196b23e2ec29d030a54ec204cb13722e5ea860ba3dc548e2053936245430aa0c6a591b2761c4204cb15e40c9498616a11f21cabb122cc9e8bd22a4cc304bb12a38c3a8b10ee6d8a195724c36c26c7ba7a1fc928598d62f426c49a620fe2651f05d4340f643a8621a6543b94e1625a49c9951555108ba86276205372424f4ac85d8b347c2f4a70a528c4c49e91740c4f4909268583945c92626461848aa61ee624810b52541265cb0a45c2645a8753045484c8812c42cca992f654264d124a0fe3442d4b10ee24c7284c99e1c68b8ba2c61121a44ca2e244398550ce2546884d8f72f44991f27621c578bb2063ac40d0b1172cca50810e5294cf8af03f25498891126624db4641224c833982182244db11213424cbb0ee16a4087309928c6885798612a4e43a9152f4264518b326266828c488e60ce088991022cca50991122945e8812a5350a914a26c594730730c619c6d90b0fe47c8509332c305130e51dc3dd3b1d612610a2d49b1961b6398c30453ac4f07714e24c5991328c2d47285ca1a2cc268a91d65e8394851461325aa2a13228ce913b12a24ca18cb21ab088d8e914652ca98cf2b24ccab91f334b7)
(br 20
(k 9 22 0x13240c908b31362625e8e52045c8bb15e099204950a7684514a909491f5ac2a92121c6786785e90210229c5791528a1527b90d2641522f49119a54477039152132578cf21c19e4d8d222a26c5990d0f6394618bb1a22e84092aac82b4398af464538630ae4fc3f89b21640c29d4310e2869092609912a2e8931723a4268e50a92245647515a4944945a8a9186408928ad244b113f0679362ec9d9ee24c5383d8f71fca791728a0fdaf2c21dc5a8372067289f9d622e6689295109a8d87284f0e60fc9d8bb0f726c45d0307724c5d15121c0bc4a90b10e3a4228b317a344588aa17629c5988110e4fc568e913246c0fc75152104910a722e3dcbf8771ca5794a0cb3047291b09b2bc9f8670a626e47d570871142a4d108cb46214951374cc2a5251571a2a882989515e45c771772ae499b61652a49e95109a2243a8551ca38c6687196a24c5c87317612a6d846c728fe18c4983fb4e29c9783f05521ca894a14a2e49d8bd30c24c1ac992cd3512523e2642ccc11153ac3193b1861363489319613624c4391f1d24cc8b8eb3342a4bd0449b62544d49313623e538539a20b21ad2122e2f424d0d2d4182758b912619c19c731dcb7)
(k 9 24 0xc10e22443a881075102304a88db2e21026884f4912f5191521024484997211738c5eb1219e11249a521024fc9e85515e46c598d21262045688c86b15a6d9292a242c1222e9521d42b4a70db2dc2a44a97a8f84885d1525649490b2a2182ca96223e32c818b319e36d2508f94303c338550552244d9610fa2cca894a13624c608a924a2143586710254411234951182b08954345445b91923e2cc54d6d1594842ed4303da3e2cc3f13f1ca33886a5e8983a87f11233c5d86196226a6d85988718ca18908870ba4d83ba1617a4d4ab9612062ec464af45c42c718cf2a65184385d29e30ca189b2661723b91324a38ca53946089522e13c55c9b1661365e93b14644c3d9610c11dc4fceb11f2ec2f44d9b61363943b99626a8da6e0ce2323b8e52c22ec5aca30aa42c4d91332aa88139772161ac3b93315a10a5183f8af1464c8358ae1d22645293624a1f82cd351028b85a91922e588ab97f196679ee14a1b63ac8d8b155c50d130eb6641cccb0084f7214858429962241793607732c8f9d20eeb096e19626c818a521a654a9865ad63ac8b8bb29c33))))))
(br 25
(br 155
(k 8 25 0xb35cc9b3dc8b85294e3ac8d90a21c29cc30f74ec9e8bb1c61a2394cf13b12c33cdb0c32c422e264852dc29c8687d24a4cc6891727e1d63b9021d630c9d8d142c24a6787f0ce664b193f1822ec7b8a71c69a8175651652949d8b72e62c47193550c224394cf21629e3d8750aa1a47b8a794e1cc758bb19a27e568c316250c2a46696e658899651222e44f4e91d627a7289e99e132588868852621f4a909b1ca1149a89a1720fa4890b12e3445888127a3a8b6a725e83f93327e2f44387716636c5b85b8a526a30451860976688998e31762cc6d9295b42869faf228665d2516329c5e458d3324a2c4e51932722cc929793dc1a25996f42d1f)
(br 185
(k 8 26 0xc7955086a7240c5ad4532e58cc789b05daee26c759571b69f8872c2a884da262a24f51b09b0c63dca28a8886aae3dc348891fc5451527253d530d10b953c61a622629d8a725e2ae56481a86115162494979368b8a98b58439761328aa7e434b085da5e1b6678a7157514ac8b115950ca955cca89938e6dcb08d12a64c46191b19e63c319632764bcb79651c627e928cba8632a9e86795245d3511f18955c53cbd11f44c2b553262196928929d22c69a8a9a8630c5385ea2e584b7)
(br 200
(k 9 28 0x19e24a0baa88658b11125bcb72721889d8668eb136ca98234ea28e51b754c5ad8b17f276b089f9354bc394cb94e1823944b8ee12e32c3f84b31654c5e9c62442764fc8fb2e5785b8589ca2bd4f13313b1b68f8ada7e68ce38cb2b24f4c993913b15e30c688630fe4e4d195b1744ec772c24bca298b16153c6716b1c653c8712e40cc58999962cca9afe56cc487496b2f4578a8a765b456d0b1512a6718305512162cc7298916e326a293d27203c2dd2547cb08a8a5e2a640c3956b2424385b93153c14a4b825ca516e53c9924a2c41fcc119a24a578ee1972d68c90b16325c25c294774fc9288c9ca4888f8cf27642c5453f18219eb18489b612e4d8b717668aee05d0b63acb18c117a214b713f2443d8af16329c174b316121d4315116e4ec4ed430b747ca98871ca8989d8b726a2ec718af10e17a85a3614546460842a8640c1dd0b23615e40d5516e262ca850ce3434b092545c1223945993127a4fc90ab60812f49b11f17a5b85ba3627a5788f976122658a888baa646ca78ee17632ccaa6a1222cd0b0cb5842423890b4ecf7)
(br 170
(k 8 18 0x818cb29c8fa6a132348bd2da32e5850b15b45c42c9b0bd24a5489794f2aea18a896215e5284093514a7b89288712121453892a2e1ee8d98b09a4545888929e32ca196e0cb4cc45d0b1352169e8b12a64348f89a8c794a2b64f8b13dc294ac8b71822bc97917152bb8859c616e6d8ee24a50c5995713e16e688db15945c4f4af1594d42dc4fcaf1eecc885a0616b564bc8b72628f89a875a162ec8b85da4a30c8aad21b654d2908f857a7a4bc7193236c948f75445d13f0995c45b93127a30cc29212a650d13)
(k 9 27 0x23e43412d192624e49e89eab22d69092513d2eec28b284b15e8b8258d114a36c5b9721020d44c92530a27c5c90d5e45ad351450964948f95926ab88818db26a10a5b84caae2ae61816d3329425c8d9a22b24383194e6784649d9571195445e52520457859a6a2b69896511712565cd189f2ae6d8989652dc5950d1892d619a5b8b926a36d1f6542949d8aba622c69e8989252169a88fa660691c4928e922e2b4286ac9572643a4894fd632f253cb89452a65ac9a8d122e494978cf1c62ec19c8ba6627acc88b9b68c8548af29c2869e84388c9c6ac93524a728438a71622b25e5434e4134678b293209abc88922a4f49c8b10a521a5e89f8bb09b58c85966102569ee4889d82c45992e8c88ca522066184490a16a1f4cb0cb4544cd310cf3444cce915726a8686da4a14a2c54f09a92e5d89fa1610b40c5da2e0a916c5286308a2cc429632bc59444842a165b830ccb15e4e4a79c621a32c989251ca2bc2bd3d15b27c9a89ea767b8528818e507133c588ad10a1fcb516b36c2d4b70913442d456a4a42d1f17418f132528ada8a56440d3d07d36d3324a2665451f0f74d43dc114a523658d4f14f21c10a4c96e1d642c6594e13229c53d1916e2a55712f24a13e9891b1b68b85285b99e42c9a8cb159394608db14f46c32d2f22e688ee14a4bcbf9711ca1593945d21a684619a31532dcca98f10d5ac12e3f86736c564bca422322a47716b0cb2dd250bb2526885b89b27615c5d90e898668a52721a49d8591522bc214b918226c4a87297a22425c9116255c1dc4956b0e32945ac94aae2042a4b70a51c65e8b2a7a2546245dd512c626c60a8a4544f48fa6a29e5993222a4941dcb726a136b59b7103584ca8929c64386d8b72ae2c48a8e524289855ccb1c64949c93321a2ae9f88716e514c316b2a6186998e304f5fc55ca987b53c9094e0c31c69891928a4e49a90d45d69)))))
(br 10
(br 46
(k 8 22 0x2cc2c48c8fa1b61f4af0579624b96d1464491904a24c3a8551ca3049f19e1525b86d8b723229826c518faa88548892664947589127a5449ca6a0fa4a82995a0a650ccd0ac8b20b29e82c9822322cd392e226c588929520440fab89a109424d150b71269484fd4316e4643a8c121438c4995e0e2125512d40aa9a91927a2dc948950bb26c3a88c90213e1d5590db40cd10e52a48c843a7a4a4b510a1224980503a104244650710442a44d14326a465250aaa523e88c8812c44e4951353341f4891a428c498a793e4dc4ec81aa63dc4dc5893145c2a4b70b523e598348592c22249991719a2dd350890895c42692927a40c544cf3450b0930fa594a88491525e44284393e2dc67849a2613e9994f1463ac47c4289f4942b4cd1a2254450a312e2144f88115a2dc4d915162224c3)
(br 137
(k 7 17 0x2b24a45291f15221aa78929762a212e929b624a3b861ada1b68c93707f2865b44d8a1976464d10891865b89b9c624a2da869ee24c65a7e454619430bb2cc5e8d121a1525649493d3dc47ce30552c450c688ce21a4a47191f39421c931151ee9089c844aa62a4949192dcb5)
(br 59
(k 8 19 0x4cd652944b96d1221023887f04f8871f4a90451d25e85299e6844e4b107d1312950b03ea322eead926232216989390e31669a8608751f442c891714dc2bd250b8a325888c9b68b832d0b0b123e53d191334d4464451355cc3628b8b114ab2852ada0faa893d5642b42047d0812a42296d19abc8999252dc2f45c85b8d2254564488951d421cc1161182498ad05ca322dc4894a1722a57916217a24c398551d62dc438a51352bc5d87f07ca70858ea2046089707533c668488810fa2546796d08a1fc8d8b312e28cb89762a4d1)
(k 9 30 0x388af2949d85913e24c1a8cb05a85489e154a5214298ad07f0ea2485c9d220627cc11194941685c83a8fa4e4bc8530e428d710750cb2d4b70a90a52d4896748f87d0974941ca38b1216e44854a3633c4d5391d230433d310a62fe4983e92a1d26688c93123e1ec6785ab0e494228960fa2d4d09724f44c4b9a9e16a294551a42d46089f14a1143188195a2b24a8cb0cf2a455d1b15e5385c8a52b24a4579862522949d84d2063042291b344564554acb124649c8e91a25b4b897a27a21c5392122e25c728ad186588494a910230c4a8618ea10a538ad1722325e85ea7a102bc8b28892722542c847c9f1d45e8811894545c57915a5a8ac85511f1d45e881344214b69392625e4448fa0ce5645e90b2a622e7489515a36c7293d16a589225442a2c48b50710853945990d1b645ca29254642e4690ad30c4647d0b51ca305291554d41a4910c15c4304e90bd25414eb29452f24d4a90a8b124a4d10552a242c29cb727a30c5a9212c44645c853a525e4569352a22285b84da7a3448689893b2a48c88ca8a4944651f16b2ae2325eaa617a4fd510338c129c3f98940c9a902ca846ce31364dca79171193dc4d481aa22a42f258ca98a926ad0a662ca8587190b21c18c4f99610d24c819351ca54c2999e06924c1a4b51525b824d892ae33c579b61121125285a99a42c8193d1825e5710b50fa6245994314f42c685791d24f53b0b91b61264f90d16633c4cd032da42c4a8349522069e866af2ac85a8ad26a1b45c8af1666188593b3441c43344d0da1f45a8c136a344568b92f24f4a888a45561))))
(br 94
(k 8 24 0x2c648ad29a90b28a27ea18ac95227a9083e9314649c89e93922a2325689a3024f58d1c91224548d93d21636c53d3525e50c9db2e0ea2445c8a9132514a5097099244d1050c914f5710b511f6356b1712d24e4b12aa54423ec48991c66048b89aa325bc9097130a5fc5553721a2629e8aa89966454b2a10a264ca84b89a45c528a33a4464728ada6653ca984ba1627ae2890b422bc32c7594f564344db15545c565150990af4f48b8518ea4e5350a31725b88a9172a4464a89623b8a88971222b49c89912a614618d11a535e61c688a726e6245496a5ac5295522eb687b8810814dc15cdb14a0ea3b8b196e132498b592e34513)
(br 143
(k 8 33 0x115139224ac8e699913113264c28d125c5181f34e61c154873461d6598689822bc25cab9ca10e6d8aba522c63b8b5a763660ac3baee2a2c78565432c69b89baa638827d970e40c4608a3177294568528aa61c3b84395e10e5989a9ca1ca498c49b63f85995313e26a2a89316227ead8cb3dc2668696327661455d032b6276a789a90e19ea18679a229e6d95307290e1cabb8db30e2bc5dcf71fd190b18731a23ad191822bca9860c9f154c78570eb21c40cb19511264dd4329c1669f84f494a7e12eb196a0b6a7859aa2392654a701f12e4882d8a734427ec48ee858ab8194b19972eeac88531e9f9692d6254528869ee2b29a8a2a321621f88c915394578b495a26a5e5890af26a9288aa622326246d93127e9495213e394d994f0ee06ead93b15234421a168b91ee39813262276598db15729421c998d12548a84390b29c36d131351a236c2d8e532cb7)
(k 9 32 0x56ca993515b2a68d92f14e45ca795344cad921286614b88e51d25ac868daa7216c5acc32621343b8a7113344126ada2e1ee1ee9893d53c262949772a6564c58eb2d65149c89e97633c3dc24d312dc588771a453c948a8a7a22e9895e10d53c56d431a23ad1915b27a54d2f1532b650cb591b1d636c588bb4dc1dc9e91526e9aaae25227ca79251714dc4dd530af36c5b8225374645888a99e302cb886a8a19722a44a6a2b6a19332a4858b0854a6a27a44ca79354644d489a7e26e2ee4f49b9195fc7111926ac786895114f4fd5b0a948453c90a161a24d49baa632e3a4bc93750c2d44355327a2cc90886986394b58db3661869984c9d24fc30d310cf0ee6896e9d8b18989a251458d0d0774ec55d131254bc3452131242c27c4cc7724a38c9ba6a1ca4d56b0a71c62ec2a48593b1dc7b8b7162a78af28619e6249a93b0cf186a18ad15e2769789ab0e0feb589ba1619e27d7709f09f19c9b02a499564f707724c4dcb10950cd3441a4b5252214748731d6454898ad1622a4b74fc26c3e93509133c499150b72c4579b6658a184cd351d62bcb193b1361c49c8670eb27e58d4331628697b2e176a78a18bfaa24c44d9552d229c97aae15729c998ad92e50db7065a7e56c55d4f1dc27e2b69993b5446595504cb2ea7aee2b62668c95229e2862555721c2a429d192ee4844d88761c4d4a79251628b8ca84cc754d4a88b1a8a2b2aa8b110e27e5fd3d42d03)))))))
(br 123
(br 101
(k 9 24 0x2644994f2262342264b8cf2f43b89998240af24886723e22c25d772261fc5e4a11822f4b31352542a44b8e62b453c9b92526c4bc4dd6b48426ab189917a53c4d94e29e5c4bd9252725448f9192c44fc132399211668996e242264af125334077304ac8a92f4204b117922c5089797614e598b5a263342ec54a4a1324ecaf09b19a2bcb70d589657c9a95112f26a4cd192d40fa538b996a162c388b0e209e8c88d048a6614eb597a26a6683996e2cc57afe26a2f4578bb07d2d4cf4344dca590b26a4ec2bc2645d1164ec4491f30e2f24649792652cb5057b0e34845a9e12e24d6b0af16a4bca70b31324689b04dc7d29e4fc9912e2cc4d98212625c8113f1265149893b14e2a49296e12f56460895122224c28b317924ccd04d96e1ec2b8a719e19cb084f0ee27e48a661d229c4b98930261cb595126e47c5647d242464bd39403f22d4f2624dc9d8ad24a2724945890d2425787719e27e494b70b10c21ac3b8929422b45e89512656448ac60ae6084499a122284588ad16e998b190d2964fc2dd330af47c9d8568a23369284d8ce1f447c3e92527a2f440aa212233c9095716e4ecaa95219b25d372d4db)
(br 103
(k 7 20 0x2cc9e9661425b965494a2872a6627a6c859aae2665b5370af4645648c8d92a24e45b97a1334dd53126151494db12561c9093509e93723226e928af17a24c9a96661c998892d42725352530e22c8a8932ae6644a92126a9893b)
(br 93
(k 8 24 0xb311911f36c9a83f11f4949ba9e0f65a85711f25cad89b2d616a4dc9288927c4349a99a10e25e5e85d1b68b82d51f24c2c45f46d8bd0f64d4b2a2e0ee4388cad628c4b93d26e14c4998226a2daa993f139434979312f24649b89c8ee15e928b512e22e669c654c9a9191d213caf98927228ca887311a2e6928970968f8771363048b95b1ac2d4669391d24649892121a1344595915e24c5094f18245c4f4bd2dc17a2dc94937166a78cd10d4944389312e2324f84aaf2485130465532f48f9791661828692114229e8588c88124a9a92909b2a45c88912221c2843b93e234a7)
(k 9 39 0x2dc8b84dc8c9b24fc7490d04355126a5ac4f88b38cd78ad27a5193b0b744c8f89a90d12a2843e87b0e628c2dd130eea78458998ee6d856830946488554e345c2dc972f43644ed131625484f44f4e522e1f4a88499350529c8e30b1434898bda3e27c909232f49b88713f2a44b88b9b66549496604595321a58cab86109b1f45b8e514ea7853ad62d6ca92115b45cbd24617a9d92f252578244a688c9b248ce327e15ea78a312a2853d12668ce299d31229c8b89f14a5990b1194d44386b1062dc4f427e429b2898a92761b217a599b12ca4ec509354dc2cc6d8af16e8f8890598971421b44097a434518b710e2244186b26426a27e464db2a246c548d92f44a85e93218c2bca522628c408b70c221c4b8830d6224710ba4a45696a34a485312c227e0e52d53d0a12aa5e8a79d22323e99d30e2a69c89ca2e1668692325e0b355d350b312644c3e8ab9422bc9aa6223245c45d0d17353c45d870a75ac2bd130a74c4e309e96e2d44c5192d63a44d50d15227c1dca35942844d4b313e9b84d54f09a4a4919a313e4fc5c94526e28c9893931661cb585a96e8f88f88f95e4349c897a3224c4e56b0af4f4338719460ee5c89e96e2e64b89f0774dc4f454d1f0b34dc358932d623e7193921c47c9b9352462dc9cb0e1364f4568b112a234a887721a47c8c8a9272b28949372a61f48f94b28a62428c4d917464468b726a5848689fa622a59536c4dc2dcb54ec146594e316e20c28d1f18f4dc9d8b28810fa2b4988971061ac8f90b29c4ec9f126999825e44fca8a4a15736c439650b62047487f1c61a49d8d90db28438c970851ac4987193e1dc4f55f26a21a05d4c5552c224a9c94527a4d4494e31255e4b309f0d927a5e4b315a304418b916e228272b5a4a24c5ed592628f89c9711ca254a9a262ae16eac9353062443d85112644c990a7936434af8d94cc9b82d4b342ccd))))
(br 103
(br 125
(k 8 20 0x5455b0a89a250c3453d26e45492ae216e2586892a27230a68b321162d433b0e27a27268a3614b27aa989e8af564338c32365445898904e12c9897a24c5489913d22c4f89eac2ac92515762426489057a3e9c8b90935144949ea5e2ae27a68aa215e4bc8f8952724958704aa722648d99a12a5ea6a27a23e9d96f24a5b44f4971362ee9992f0af1634f4a292f13658468898b56ab9870a995758ca29873969b8c0858a5218c5c8d117aa89b6b09351614f49899b1612a44d5591315342bd3908b5142bd5313b2625858715b0bd4f49313726a69caf8b92725642bdcb2a6a18ad9311365845d93914358cd58d126eab8c79391814c49bb322ae9782145aa7a4dc9a93946c55ca595915256ca192f26e5145e8d132d211372b2594929311b6154669390db19c46d2f16914d4c4b1852a7658455d5932a36cc2925236578b28a19122d4548953322e49ca6a25e998689435450d)
(br 146
(k 8 22 0x26a5a4b098711f196a895308b28c748b12ee2a69b99b1715146694d0818728a74649887f24e9a94d2a2614b0a9626a4dd1b11912ead89396505b32c9b1350b510a2bcb314b1426148d8971362a45c971344518c1a3e5142cccd13716629c8f9d21a211a3b82ea6e2a44d96126a54451a1a31626aa5a4e176162a589714633497a06528c390329a3948693f0b350c61ce30ee65d2301950d1dc7288315b26cd788509b2cc164214a93642147489e1ca0ca549af09e214358b332c364d10651969a8458a5952434658e529cb713724e20c578c599732ca29332fe26a8f85cc7d0af32d5112726a544428cb38cdb)
(br 153
(k 7 20 0xd1ac646a3e5449e8c5ab21967493111f40c32cdb17d42c25d1924ebb81f09397a2d41f9ca0cb2f6bf93534e196b099323219c9c95124e5b85b90b0e656ca587b1766bc498e3206a18c30730ce2dc4d94b2162867493123e28cad94e0b72624fd5b1524d46d8e914619cd38a70bd16e36c9a8932764ba3616d0e950c3ba7e1867291f2324c43350d16d36c60d1b05549d37)
(br 104
(k 8 25 0x2a41462453d12e14621d591b20fa9a99525e46ca58618ea1524a89794a4c92102a55958425c591594642a4390729462441c848aca284549320bd5645513d46c565210b52b2186b291b4a5b104c8971b24d48f91917a2ec5a929765510871811595e537276464949212b647d870bd17230c53897142544448ac9612941d4994347d2653d2a21341c8750c2164388b714e234508950fe14a4b8bd1d93645c8bb16a1a82ca5185ba525e44a5b11524c89eac22c2918e89b6484490c38872845e88d2f22545383394646c2f49f9362e46181d4390a52248c8b30aa5e4910bd2ca4c86d8c3946a88bc92f36539036539564948e54c44bc9893b13256c4bca526a2cc5189092f38c32c56d215dc50d1912149c2945196e21c206ac9192f2514729712be56c249292624ec5653947c32c5e4b327646c9796f2c638cb69612326d8b294352d89)
(br 97
(k 7 24 0x5fc5d2e26cd9711612cd0999242514d79530ac9ca5cc599c627d7909e94556519090aae9884b8cba4e484c595763c2c4a71576542e69e9194d465ca19874341ca4355914e26c5e96313e2cc9f89fa162eca593b2362d2caa6e0671422e45e89f0fa6244dd2f4d44d4cd1362ec518b1252214a6b4610a29c418ab96614e7194b1622863390314625ca5)
(k 9 31 0x65c9c886a4649c50d2f20646c435352a20d92bc44a3e26e50d6125226e159394394a28d92c48d8af2a24e423e72a524c85ba420a721ab996127620c4d83f0aa3649091b48c54448d1f40c3343f9232724bc5186311a2444f92120632c3e88b1b22a4931b6bc8538bd058af250c4b34647c4844391f48c2c4cd32a36c498a529a4d4e30b10cd1621365788b24628c659611125347485d122728db4f411b61422d3d13547c25d0d29c4d59528a28a9f972252438b112a184a89391c65849e83087d284604a30a924447cb99434540d672b3e2bc4fd89035a7a8191b13f3649930a11a9089fa1a36c264b919a598244578b2a6a6549793d29628ca70fe09961ca91791669484c92e8c8bb071181264938b113d2a29495b1372a4464d90b31b2be89ea4610e2a24196e0c64648694e13f38d8904c9ca27c3197d21a4649c88908348c2648f92338c9089b9b606b264512c219638c4513d2b227a2c9390b7664a189ba423a84f53f2cc19a3f8b710e1445486324c1d4bb0abae227c9b8b117136c18c5892a12436c4ca3210e27cd93022b2534b095209115e4c8390c22c45487d29a7289ea421525d8b999a2e8264e50873322e85ecb31121cc3595248466a5223223e8190d152514a992916e53af229422c5b89324e17b49ce310e2b626aa194e1392064ec4397950d9f0892dae28869062725ccac88314e11c4d45515238d1f0cb06b47c719321974e43f0cb1c629d8909ca3e624a69b22e656c9b87317628c4d4551b60fc50c830d621c32d3b2063644d4930992b28fa3246d872d44845c89522a4d4519952a21429e8e92964a531))))))
(br 91
(br 94
(k 8 31 0x153264e526a2d4a71829e827af62628a8a912e1a41a48c9761a2cf93b06e12c1a4550b9654564730fe22a7584a94a0d128cb58519f64cc8a8cb52c4348b8b924c6c89c90b1720822b6989b21ca8a8a30fb5cc9e8ac9a2435210731728f81c4bb0fe20ca59211461328a8a91b25780d2a788c9a25d859152264b182a8dea7e2d44b9b2176364af0b8876ca8a9ad630e655210751b28a84d85da2a7d8554d92e41fceb1210b93649314f0d12ec7da1a8982a8a934a654368fb12a5144b8a30ae1849e826cfb1965acad8d914e5d85d8a71469984f4a7394514b90549ca498a28e53044846c885a2e4346593d3ac58c6c9650693943099512a4f51f0d91391f68f95e17636424c9944ce90398fe14a459371663ac7d89b0ad1a25d93317245cdb)
(br 116
(k 8 28 0x2c44a9171462cc8988b09326c8587d8d62ec449823ac398ad14a5e42852505536426d331590d22c4b90bb15a30820ca51120e60ee59a2e3044945307292647c5c8ad1122ec599173eccd0691022c44694e0da25c334af1d627c9b87317128c8988fa1a29c598a90ce22c9909895227d1f2fe1dd3f1365542a8e52522543953d22a13e2a4bda16112458669261b65884951f4344fc72a6619a3086d8b126642c368811321ac498970c644c5d88b3ec494eb16622a4a4498eb0e626c85a4229c53c928b3364cb)
(br 138
(k 7 24 0xc328c5c9812aa7d94f23e2342cc8710227c24d1313d182588554c14a44fc8915a27a6c87d96a2261cc758a310e5481ac992542545497614330c7d8e512a2a43b97f2b629d210c3262365170b518226c5c9170c26d85883ecaf2a44f9630ce5443083eca936c4d93314e30c598549ca3accb)
(br 171
(k 9 27 0x2b28f9550c3885acaac8894d44d4a91661a242d5111f24c1822549cab24ecbb0fb2bc8d8564bd9a25552902513e9b89329a4a4b5885aa65cd5923648c9d9432f647ce50669ca58894ab616623e0d6cbab22b447d4f2e60eac28ceaa256caaa7e1a22a62bcc3ab226e4fd712762b29a868aaa29c17643a9e2b22795b08f9a2a1857952464d907dab28b8728bda5219a9a8d92a29881a2aca3e172a89174344d442ccb8b09a24d4c595515b46c398cb4dc395192864e4988af1b24354b048d5917b53ce08ac98d392185a926e5145c868976204868ad1628f85651f5e4545691515542d5290bb27e2e44d8eb31e39486a6252cb091736c2b65d8d122e3ecb79450cb42c5e4c325225272a421432723043444c99620d1f0449a29486897230a6685a8eb2b25a4549190d230456cfb2362bcbb0bb11f5c4948991841853351f2cc5447d89f24c46c9fa422426189f951102214a79192725a433a52ae216a909551552ccc28af3651304095b272564552a61fc2d4948eb30a5649aa7e2645186194e1663395115526a60853a9e2bc2b66687d9821a43b89fa9e1869894d1291c430cb510b2545083b97b32c3051915b584e513f0b330cb9090959254bb0e51794a49c88fb0a2deca88f9764d4759691726d82850b0b313f1ad1f2f6286d195523619c47d6f15b2524d82855329c594c3276252264cb04a9329a8608bea6a8c89c9b2484c28b93453d)
(br 83
(k 7 25 0xe547d65304948b9936194568b50992a4398eb0c12cc2688d1762942ec458c10a13949191b2b62b25c89b34430c43a2e14a24c2a55960445c6909b18648c8f8b30e61a4448b515a2a44f8aa92a2345298114642861a1a126394b117310a22c72a4209094304a528b9344348931522a62f24590a3ac4dcbb03491652c68951142ac8a895a11a9e85d94b204154c313219c589b21364344e4b114234422cbb1322a4cb)
(br 50
(k 9 34 0x30c7d93d0fb3344d8618b122e3349ca8665418c7710b53c5c88c9a21621dd730659128983accb15a2a48c8a522661cc589b0b65d87d9134c41ca114fb2ca2a49a95e1768685650b2cc54c5789caf60a9564408950a91a49486b2a642c9e861162264334894fc21d350d15bc334e509a95eaf8564d108933498ac627a5ca3e1852cc5654313347c98843a6a272bc8b10aca869085993610a5681fd254f4d90993125643953d15eb0844844d512524c4b88eb2d2132ac93511330c30cb30aa6c88d13e4349093d146254348439b612a20c3b95e2c43649b1f60a923e6d8549d62cc868d12661b2619210a69525888f8b52548589e9366585286ca6a5c8659cacc844ccb13f19a8f91927a4c4334e510e61c334fb15e27a6c8669661969a886a2e38a5c9262424d4ac89b1023643b8858db2344289315b0398ad44c2d86911258c25a3e196858cbae60d6528599b22e44946c9d606b2944b9732ca53c870d91964189b10b24a1a26c8ee0cb2345892916a26d870d14ec24a658d930c1fc8f90b21427c930aca62435170b12653f08f9432d45493517227e928d130e2ec86a4628d5b152584a696324e2944387708a5644d94b27624c9886d9f650c518950b52c43092107745c36c7da7a3644c93517230caf13710d2d49d8fb13230c614d12c242ca993546c0d2858cb13623e3f8af152162499ca27e21c6589715e27c3b8db16224c4a94b26a28c7291709f30c3953d19daf)
(k 8 25 0x1290d92864f53f146252608659631864649e8b327610a6c8fb085304b0a1614f32cb28fb1fc2d48b8fb24c1269f8fb19627e588949822626c8db24628d8712526e4d51b0b11b6254868d11963389482349b143344548a51721a25994f1431fc58a1613b2c57339426c344cb2764946191b1f65d8344d910e1fc4a9c71822cc4b93d36e21a4996313f32c9b91944c03913c4d89915aa1979262688b10ad1a2908a1a2e097264b3364868fb04b95a52c26c391322c42c49f1252a4484154909b27582a9661628699628c176618a92bc15265a6a0af2ec2bccb47c4949993d1624d45791f0da2343a97207221c32caf1d626c9a8a51724ccdb11f15e264998c31162668b8a908a2cc2d4d126a6086890d1663ec898a315246c438a51653049512923e4cc5c98112a4846d84999630c588a539599)))))))
(br 79
(br 109
(k 7 18 0xa793724e304b304526e3042ec59aee3341033046b49c224ad0c120d1f07d26c25c5da2624d512bd35252244234b91624643389b15a2144989a96a7184d835a4e4cc5c9f607723e608b52268a847caf136244244971c623e6688f8b14dc4c48f8911628a99611f16a5d8ad1364dc39529182146499651353348aaae049106ab9350a8a3e44c9297721c4d8a8b0210e71824a6e0ce544898e34644dc8fa662a238c970892524d52708932cd1)
(br 101
(k 9 24 0x12110d2d2091174869524cc2a47d25c5e82056940c47cd106711a2641f03388d23ecba6a27658cfb18526646444ce31365e468ab21322b2b689fa663445e8b18c34d4928fb11322c58892a3226a90a6e19a564c28812a217a338af26a5ec818fb53d5921a8f8ad4fc6684b9d661430c8109718681858b6242c4bc5d93b16254454a6668c4dd2511f3ec42c9f8a94842ecd1058a6ea784e1221749093f2fa22c3642bcbb1165453508d40c19ceb08d26ebb8979376ac186ab8525ed870fb24c1864bcc11a22344888b1d22c49094e0c34dc8a95124a44c9893b2964bc2bc8926a17a7181c8488ea264a70b194e4984dd4b4cc2a49a8669268f860902728394538d903e2c44c890a2aaba4615e2662e9510ad26427e9ba16224174d91ca2ae42d350578ba2b4358b12428a8988a88d112257c5496515a4c51348c2246c93522a7582c45d1ca1ac898cd4941b29b92e2b219a578bd38c3046c95113258c338ad06742c588e509b38c811260aa2c46086b1d6538ee1522ca5cca89ad0b34dca58a922a9a866a0606e589290d91ca908b0a5e24274899a3248d27)
(k 9 33 0x12e10b1a2ab9811462b23f9a2394b19310d28f868a2645445caf1135f41fd2305b29428cb92064ec26c93089a3e5e86092a15e454bc89924a29c359d22f2909660952cc9b91f22a44c5187d30e5acbc8b91f622c5a8a524a5888faca17a2b83b8ea224204a889ba4a47c498ad13225c8a96310a2bc338e908b9d22bcbd14e1665892f1166c829a859393125ec9192526a5bc8684dd0b47c2bd630af49cb331a61c344c111724c2b85996228c294e52265943a8891326693312f10b4844395123e157097544d112689868ad612a99897a4a0874dc8f91936426c4a51322c26e6892f35a6443648b33e60c9295b61c5885e87703e61c358b90bd0c4998952424dc7b06c8fa22ce90bd12a15c9283b9365785e8bbaa22ee579f61b21b2689570aa62c8692f2c2494589190f63ec24caf45c34457d252664348f88ba16244535371d222e3d99a25e1b23d94e28c081344498ee45c598a31d223e668688871ac4ec5313522c3344a9364545643f88b1d25387d84a9a289840d2f19a999825d8cb9130471172529b9422325782385b45444c7f07da16428949660e619c304a129c26c5d9192165e89b8bd25e334869252de1fc5782cae62ed3520608b26a58d372324bc538832a22bcd90e54ccc308d17609e254978bb16248cbd0b153c4e4aa94f2f648ca688d28a4fc8bb0e26a58ccd13742c2c55122626a5448723e1134dcb29461764b84586705ca1633a285354dc4dd6112f3ec5952512f4342cd19047544154a70a73944d42797a1ca8998627e5785e84d976174234a319abb8b694b26a42c9284f11653c4d49712a44c8c92f06b58ca886c8bb21c364670d90ce22ca708719a8f8c38bd28c28ce5344e3)))
(br 87
(k 9 29 0x32e4645fd4329c8985da7e1c6439a303198640d790bb206928498549167d8719b624a0fe7d8ee27e17653a3e176a7829d972e47b13220ca992f26a50c8a87717629cb19210a32f45886d97211a50ce324a3ec4e49d88b27e40cc30b10bb21cd961c02f29ce324240c3387729e4fc2e8db13f1d6cb85397624c9b05a94e53c918a307e2e42e8539762943b8db1b25e4928871865988189194e1328692127e4d440c6707e0e3174c312112c6d99614338caf9af1d226c3f94f25247c6c99a1522da3ecac892887162a889b22a19c4b9b657c8c8599b216625c990db29e232868a79ca16254858a066585d8d924c90826cc11963656b09e9f62cc719950719f647c5c9192c619c9f8a936cb589311b48cbd0e313d36c758cb2d4166af9291c632c26c991b666aee0a3162464c32b647c5d85ea264341d65394f2a42ec5d0bb2549181362b90d16225441af625ccb05397652853d5b1324f4a88bd26a3645388a9ca47c1eca510e30e758ee16a4982f49d88d26a7d8a50fb3345dd4f07e17643860a521326c849af20f66586c8a730cb31870a88ae7d86589a8bd08a7d8b547c5985a90e46c5688f8ee0ae4b8a891b097ae64d96216a27a8f8a90c24fc94b2a0ae22a5aaf213d5eccd1292ec2d4988bb12eb59b6ab8728ac96b0ee544918b132cc28950c348432d3522a24630cb31b2186464a517214e3a45897a17b2cc9491535666cb589b276a984e4fb26a5ac5689b25e5844b894a7a464928b11666d89a8a89322f45284d53d5644d51f2ee48ca685ea5e4a49c86daa62f68c8a589797aa189e94313d4a48f8cd09a1626d8e1a46116528b91192f4e538d270bb15536c668b12722622ed2909329c418ad9d619a6c83298617b4a5251591724a5190cd43517)
(br 83
(k 9 27 0x28cb316a1327585715a4f49788d0e626c9084587d2a22545ac2543d91614c54cc12064d41eca51352bea784aa2e2f6464a1a5e1822629195a13628d512ec1dc57ca319c27a4a9d65e85e9ca0d918247c9e94f2cc2ec4087b12a246248d90ce2b42c8992f42b9a2095304b1099126b084c9221d24e45489994f2ca304a891927a4e4bd2fa1892725e951182ac8458b109758c2c5510ce1cd030c110d2b25886b11f3a49087212a545350909364d4758961162f27589b1211d2c3926163485611190b212cd10c113323e5449a91927a5e92f3940fe608b104a9824d8ad1b21cc7493223e18c8a90b1762b49e8d125e40c4c8469ca48996094982598b11161549287507b2945688d2423947d84c9a24382b2688b5122132cb8bb2cc528459b246c348aa9821b2be92f0ae1d42f4b12d648c5485e9261264689b2e410e12a5088b305172363ec869971422643393d296498498e654c5989712236424d2115a0725c84391a294264d10d128c09b204c10c10e419cd92361327284094622c24cb918928646c6093910228c4b0c1272172908a306e18da1060a2e63d3507f5ac5cc4d44f1b254ca78b11462e4458ae16224c624812624d45c8e52d61fd7b03ea2e2d45196610d63d2307d0e628c8c8ad07d58c2b50b09c13ca52f4232124bd2722b44b88d252224488b910e10e6c8a12ece3085302594a984c96645c204d911a5ec5650d1172c42c4264810ea1645c98915a2149c8731d62366c89cb422ec2088d2f419c608b12362f4a103f962162a9ad61022366c90e06b12f204868412d615c589961969291710e54d030cb046996359171664dc4482346b364438338bb28458c3997a9a83983389b1ac5897b12e2b4509612062eca51610a5172428eb2722ec588ad48418f18ca9903272464bd28cc3)
(br 97
(k 8 22 0x3a942718a517255c89823a2a11a598bd127232588a195742c284bb1730bd1272857f22655c1a25e88e1c6be845ce34d445c509f6e382b9271762cd3b15135e5fc9088c91635e939b224e2cc5e8a127e658408d116c4c8672ccb08b914a1b2988198c60fe928bd0c143460cfb0bb11b1fd130a10632cc5e8a52521f83353f1722b8898bb1362e4938bd14a4848b0b8a268c86093b1425883449b09b1fc6584723619c7596f4bd9709b1c6159304a11713649d81f8a60d938c85a6a0078ba5a8cd0cd304cb06c9c65985da5e21632c5e8bb1b23fa6e26642d03)
(k 9 35 0xd911304596a4ccce86726c2c8a12eca1965146194498772c644c6c9d21364a889a3e214bd22e0e92ec8c8588bb1a4948852064d49d86d94614c2ec9323e60825e46cbb26c859354dc2ec588d61d25685d889a364886090e1d2398498609b61b69f91f2c63944a99a1d21364591b24a36c5a8930d91ac9485d9f616a36ccd0db44c3994a13641826c8123e1646c87310e294469a214230410e508d2164468d12321628f8689b224ce307d87497a21c5292924219c45833b2a6d8cd2f25ac8b9251a24eca897323e4d4818d92869385e8831a254855cdb11647c6c9270a624c9b8a897a20c669172367589f8b11f658ca88670b2434728cd0da3445e97224e4c8544bd22a2a44586911545c748990bd42c1d25e9b21766685a9722ee65c45d1b23244c3351f28622647c8d8ad0e23a4989193a6434a1aae22e4c9261b62a4688995e445c8d0ad1720dc6088b2c433424cdb15926a44cbd11a4344dcb115749c3056309316a9d9f60b12161b89526a22e8a9510fa4a424d3b0cd47c2527d88a14c2ec216949265a87d8b210e549190db5e43084991626445d030bb3645d0cd1a21766da4a5989f822d212323043393724e2267296a27e489330b52a44a83e89f9c649c9a87da661266691536c265030ee19a24cb30a9132245250669326880fa0dc7d8a91266d96a494394cd13240c3b8f60fb4549990b166344bd0498fa4f4358951d22248c8cd2ec24c7d8b312a40c938c1242132668d12b41fc598891c624c244ad0910fc928bb19a468598ad13524ceb06d874976998e52a222c719190ba0ea3d9290a95e4569251a2224468d926ccb)))))))))
(br 125
(br 103
(k 9 26 0x5b4ec3b8830f61cc29454a365785793232c604b11861525a82a5215e42a46d972256a185489525665c498cd17221c368db48c2953327223610d46c9d96e4d48594b25216e6888d8baa1a5649e943216ab83189a8ee43533086a365889993e21a52c999b613e52c27645a1634c276579b646c870b75ec176548d32964ec4c97b26627cbb8b125218d150c78772bc3f8b51c654485857a2a5142951b26634431857a5222d2b09f0a91b61528d95e50c919330c66ba9e21620253c869a636c598b514b25a42d2b0a555c36d2909734442c8697610b52c61aa614b54d310a11fc22c40474a6a50d633324b95b31e4b42625d8b1282564ad952202c396d0c357c4293b25252c21c9d92d27a2e4948a534c2ae2a9611863fa424e4242869431a248c6d9592ae4b533077122077284bb0f618c5387315714e5e85b92e2be2144b92513c344909162e29682dd2134c34cc7b460ee2f4748c2a7a57d3513510d5a4b09250d25e4a793125a2149c88b29ab28af93529a5049ea568d89093332d3716926e2ea4d54b14b2a66255b1c64f49484b9a318c29a3b93d2e65d8afade2422a53b13534c484cb16929634c918a6b4613565cc389b2a6ab9592523456510117654d45074a6a4dc69a5a2024d44b8670fe1ccc98631a226ca28d31764f8a78e8a9626c9e94d26e5145c8b116a2024b9b62de29680a8617625a52d57286296538d127a4a42bd6f28a28a4b88716534d7b17327655c6d93d1c64a4969651a29c8b285da1a27aaba661a24ac668b126a2645c9295452f08b22a6644f88a9a61a696844aa226e2dcdb2522ae5ed2b0aba6a29e6d93d2b622a5d93b2a62d4529292bc1a45d899116598a29730bb53c718af19a4ec5885d9534f49b951252b1848a66132624d124a4e51f)
(br 107
(k 9 26 0x1550cb1dc6588b2e663d011fc968e1a762aecb89319748c2a5270cb14224c439710c648ca7a2a0931fd2b0baa4e4dd2113324e2ae959372a6af84cd37246c089988b29424e3fa521291fc498c30e62c4284499392526995b25a8b88b88b8d353ca89231262aebf88b9b654c4b92d27629e998aba564e45c87e1a636c45cc113b4ac53893a4213945cc312926a48c4b9272664ac6da6e22a5c89089726e4cccb0b113b4cd0d0b924c9f07f2a236ca985292e4a48ba2608b96e4a49993d2fe26c4092110e2c44b85096a30c45890aae3f83fa5648c9a92d46c2aa454b7052d2950ca092d2f64c51716f4ec3528a9891174a4a689927a9595309096e8d8a588ba426985ba1a33634d3511522e2b61fd0130615ca1893256c08a71352864ec468991165ec5b95f2ee5c4c195b21a53ccb08948c1060832247f15634c178670ee2b4b72941b64b5572a24e49e9211562d45291b0832365eca197f2be32ca58ab22a5b88b2de27ca98570a94a5130abad253c50d1708a164ad90d26246c969532f25449c92b26a668548b113e44c869725783049714b15222e939132ae136868b526a54caf2721573053315f24e4d4a30b146c2949695707e27cc309f0cb4349a9a62769586da7a17136d5111b2e52f)
(br 139
(br 87
(k 9 36 0x21d4f14a2d2b1860a522e42dcaf99a4942ec4b8b94d453d6f12629caa94d069a52a98bd16f30c2b29caca0d347c5494d2aa9783fa865845692b07756c30461a9649c34c5891312a25c5c8a71864182d91324e4d894860a4e1dc5c8bd25a23e49c5c8cd2c64b56f36c0b74b4224c12562b46da3e2a4418a72da63caf96f29a50c4d94b24e30d5704189325e52ca994d2be5949296d2865844d8a74e4938c32d44b4618b12442c49a94b2720bc2c94d1222f4438831362d46988b46c29a449831555042256f24e5b4dd9850a0ab68994b0bb50c498e908920c9c9732c24c4548a717234c6d89b484304254bb1b616e589350ea12a2c4bd17d52c0ec988952844385e9862425a45c9571222245a8590b130c5493517a21c830b724c5044393547c16c26858976282608911211d261858b023b8698c3176284a74544a41822e9211322e449a2a19a5d8bd2cc2ec2423497a2a44c91b2562c444869a524bc1129099a2d455cc105b99a938178979351dca19862ae26a6187f19a2b41d46686929e21c4f8951162f4a51261b6608a92522d54b0bd9a621c898a525652c1fcc32de4185c4e91322f4899212c656cab8b512a36c5d9551360ee9a9411525989885da6a8f8598bd17636c4d8d329d01)
(k 9 34 0x2ec3b92728a978c12725fcb7929102214688ad226454859861865a8b91450c129d1f11f17666847cd318657cb108f92e22a429561574d4a694328a2c4699271022268f97a12e1152ed1f24c19a22642cc114a22c7f2cc47c8d897a42334e3061aae50c2d86711663c9b8d32722e434d2f0972ec870a715724e24c718b9252bf8bd0ee21c9c88b23e4dcdb13926e96826e4b9a655c9cac653c34c2b25d9991ca5d442caf8a2ac654c539a63051f1552864984289e0feb9871a4e1572169392526254c5895b1592ec55d391c63b8334949372ecafa262ae9081a68fa7230493942454334ac88f9a656c2eca511f1242ec6d24e4852d115145344b990b112484938e32e425a5d9361823345c9152522d4499211428d8718bb15a6188d8bb22a5e96e0672ec548c115a5cc9c85d1661765b8398fe5f4408b90ac87528a5d8b723e1764385d9222b42ecc11722f4be8a50bb2ccd110a1af2f6968b30fe58c5e9861772ec8b085a8a49c8a92e2724a44b5210b22a44387b1322142ecbd1d22b247cb10b12b44bd7d09b1626085d8c30765b847d4526a539a622a2f6698a2ab62ccb992b24c9f06886b0ee4548095f17a6987d17216c3989116a4bc458c10509a621c1fd2f16a6195704f97a3045c9152de44c43926236598598c114f1fc689af25e9388aab62ca6686991536d4b))
(br 143
(k 9 27 0x146729351532a224c1d87734c6588a97a36c4d48a8cd49c2f46da022ae202938fe4a4a8ab22249d9012f22a4989992524f4335530a32e42a94512e688254cd202394bb059aa6899390d15c41565295322a9985b8e50734d4448db0651228a9510d315a5c9391814f4a70bd1ca36c5c89e1b60e669a561133444c8a11222b41a29a92e1dc588899522e44a55305517628c9c99a282344a798f2a64e471915394334db09e4ac870dab2e1352ae20d4f2dcd39252de29e57c9585196634d4112b61c53c95aee26ac08a52520b14b55514f25697869c774ec36c870a88994d4a71311ca8988a85e9664b8b886da6a4ac6992f0b75ec94a7a1d21b65bc9d94f34e8989a9760fe6988a95a21c6692914aa985e8b71ca2b44acdb14a938658a88cb2766da725781f4d30b90a53a4b88b12dc60887043a6a658e30e926e4b4bb0a2a6e5fcba93b44c4d432d272bc404db098aaa394538872f6256518aaa4e604a293509730e5d91345434c589591829992513710e5dc57a5e4e49f)
(k 9 31 0xcf9625789721a15726a544618951212ecaf0ce304438994041b680a9e17656c5ed0d4e41764d4a1aae0fc5192b2a29682029795750ca894e1354bc9f0bb4a4544e31165148586888722636c538c31963046695b16265ca184d47489916227d0114a19cdd94d28621c9483b9522352f0c357c9ea9616f26c21a54ce517257d4f18250c4ba6614f4cc52c6734622c6d8570ee196a28a717f21c9e92920226e968a2abe25cbd880a4224c9c9512566984fac61352a63b897a7a544498aba564cc544e31355fc57c6325215e1fca9a9e04f4dc2f1162cc334a890e8d91512110b27c14aaf9ca4b45c8bd1ca668728ee484a193b2c64b45e8a78a793e4596f10a14a5485aabe1caa886689b4cc404a70d1304394a7a521165883f921454b707f14e71825a544948b10fe4949f2dc80843a9e214508cd18251827c4396e69860a5614e27cdb0aaa5634c918a912a32c5e8b726a53c334528e90cd1fc3a4611a632c5a852942304554990cb2a5010cd1164ac4f8c12244d42dca50911d25e9792722a8bd93913253850d21121454b104aa0227d65059aaaa88608cb2426d8276909b62dcad121196948268c29822f46189516227ce52bc1126d8a710263c5b85f495a42565552ca28255535115514a6895aa217a334608b71162cc5096529a544b117338c4d480a761865283713e18c2b290a520fe68809aac95e5843696d0c65ecb29510b726a3f9ca0bd2b2909432f613c408554a74d45288a96e19a718d10d6b1853a664943053709f42c970af0bd0fe294319554d49c9291820fe728d146c1211865ea02494a787f1962a49992919a2045c8c11a6344728db4bd27)))))
(br 128
(br 91
(br 139
(br 143
(k 8 24 0x19a3a467c7342c3a4a095616ab985e9b20d62ac3b90e1952fc3b8b32f658c5b07f2b25ecdb0cd2ed3f0f7464af8b985055b1b65acaca7e4c45cca50972ec4d55f1454655705692e322b58bd1b65ec5391917657ca096350c15a564cb99b28636c731765acb18a71669b8a28651712ec5c4d93320d6b79631062f453916114568459822164ba7e2c41a53113f29425d6f0c15eccb8610ab2ec4fcd90692f48c95f14e4dd691290d26981163ba7e2d65cc5087712644c34d550862cc3a55b2a64dc5395f1fc5a9ae1063346885297e514a089507319a3b8a715535ccc8c11a611a6da6627e2ae3b8a7ab25545d89f9122b435d292322b6a09430bb21c4fcdb2be578439330e956c5f8d317a2ec3a4d91335a515)
(k 9 26 0x458bb1364a9291623a46880fcc121c6d8a904f3653f09315622c418873dc18c3b94e0852f44192e04c8e92f46d8a91060ee688874fc7303b8c1054a42364bd14334422c834fc94a2617a55c9385e2ae304b30ad1c63a4988691422d641845a8649c5983e30c44c618418e60e63b85d8b60ee344a92e62264586090a136498d908b29c598aba9e29e9393e1431d24844b8b117a1c4568952be1ac4f0934fcd3089042a525a53f24e53c869310b24dcac8e90773645881dc891a422cb333456c65c938731a69f8b307327c2366c91613e1784f9266b85a8a795f1664a49b86d8ee898988a135c55d4522a1822ed331ee119294970d712e938899a21ae55cb99260b636c5094f1ae2ec8707714e24cd31862ca24eab86b2666685d8598cd2824d45084b1a221d3f14e17a7b9151a622656cb796b1422cc8a91935c465272366c8fe0b354c8986309721c618d703f90a5483dca90a507c7307f4d420c4b1571dc1ae548b610a2a85a92626235cc693716a4549998224210a949372666686b8871266989b877514bf090ab610cbd95922629e9483286b91b1dc4c941182564948ad17a0d70ee53c1b26c438bb4fc2524d8bb2be485570418fe9396108308326c5da864640ca53c3a8b513224c2ac951b6464b094135c939574d420cd314325caf))
(br 159
(br 104
(k 7 23 0xa9113514baa3e23e4c8529121065295246c938ab27622c9e8ee10ecc81748724c55c3d0a5154305590898952a49093d1c64a4ac97612122c419272822fd2d054a26658529130b25a803e48c55a268f88313e13c678c4a4224e9e9370992ccd910b34c624bd05a9291d4468891822544c9362a2564534a89121642e844ae20c25694112a34ccd)
(k 9 26 0xbd09092a19a748db0ea2e28a866a8a214cca6617ac4847c7b8c26c8454e93044cd350691828686c94a1d2224b111f26e35c9f0971b23ad5908a91220c988ad17e25c498f70ee254a909f1522844d89992a1d428559242434254b115e21c428a5312bc84f861152948294e92b24f44291b0ba1ac7b85e93d1d24d4d916221c26c34cd72ae33c950954cc214bf0bd15e4b8428d712e2341fc830af2aa89839a2a0fe438aa935364504cf1262c432cf706b12621c364834b41ac3492a0ca568438a54a4a908709710e34cbf1ee33c0ca5493729e1525f88927a24c589ae2f28686992a26d450a8933664bd8eb2ae1d6c48490d21aea28752b225c949824c86c8428359523649e87715a184152bca3625c990fe334b30329d22364a8b109f63c919292a22b4ac89b0ac8ee0ca6c86da2630415e3b8fe1b244c8310d334bd8630ad2c447c9199610e6985a46528a4b4608991b21b67497b0e94ec5593727a6b8a884da162785e8591752a44393549d4f1996541fc328418d626c47cbd1b21066c50b1121892f4ad06b58c588bb11f1622a49693b29a58c239872be2ec334748bb2e6a799624c24ea7a4621647cb30d734c4dd1b5ac1fc53ce91322f42f4b30b648432cd33dc35caf11a4a8610e212c2a89b2a25543a49b97a1cc758898955141ac568b31b21944d8cb21c9483f9ee12aac84a99a0d72a48909515a3a82284392a5146c9511ee5643a88d4d40d210e898f72a45695911f29e564732524c81a8bb09515465962a091621a5644f86c93613e608ad1131d65483a9621525285497128453d35121152448e30d74f4264bc84ca6a56435ca91763349514315e434498a12423dc3a86c8ab1c46787f23e1544188f8e632c528a91d65e86245490a21c4f8970e3254568cb18224c588892fcb5))
(br 123
(k 7 19 0x5697a5e45a91b1a633c26a5297e25a658e30bd29c294718cb49c27671a4614e438a28ada6a4f43094d11322c98a422424f49b0970bf2d46c8a318232c2fc6324234d3313333451448ca706b504579212c638c8d869a6626cdb0a72e233c5e89911f4d49090d1362fcb3)
(k 9 30 0x13513632ca28d325a2a44ec658af1b2454a289f25a4649a8e948cba891a1a4ec9e886a36484bf98f09944c48cb51332a22daae21a4cc4fade246758435331334d55f12130c698679166b855ccf50c2948697a2364ec8995b2524c45393d25a484618d31662f455d3512e58cbf10d3444350b0af93127a4a46d9cf3828d93326a5cca89211215fc4f8ad22a2cc71943226a9836553055459345332de1fc9186ca3669427cb302cd1b554b288b28254ca689989e226228cd13e17a749594340a6998eb1461844595309e6d84cd5319736cad11315353d630db1a28c9430baa3636ccf06daae4ec8c8d925aa285ad2d1b64f4ac93b16a284b1a6a0759165e95307497a998b793e4a446d570d330c55c4f89ea364ccd90adaaeb193b08b14e9694508b4d446ccf1a290a6e2262669a8899b6484618bd1a2bd8529333a4a78d917a2d4d69912a2564544a71421ae52a6a38c1d25299e4a48c8a7a860a71fc28c9f2cc276519a20a333c2cce91ae4d8598eb4f44d426aac93e6189e8c319e2b26893b14f3a4a18cb21c4ecb78e32bc53c4f99a142588758468cf32c3b8850a728458d571b21ae9d86b95e15e618d316b0d332c7590b2764f933485271512b24b4a09432625144643054525a5d8e91620a916a5ecd11464a8528d127c2944383587f5bca89b618208d2ecd10e61645e8aa068946529661a215a948e9166254cd0939a254466929152614bd8689664c49706da8a19a938d21468a8748ac9a21466d8c13329981fc4cca336c6c89916a162939ae1163445e9712666984595e15636c132529462ec58cd9099664608b317128a7484599615236c5788b3323a4871a610e8a8348a524e1d4609330e634ca708c97521cb50991b23a4418cb0ea1a45e97b1a64cd410a32fc4cc4f8a89b62bc458d324e6ba6a0cd09919a60a6622c689591762a2528aba26126224af4351f))))
(br 109
(br 139
(k 8 23 0x1f44d9332de284b69192362a4a59031162944894f0a71c64dcbb04d87d14a749590c792e258349221841fcc4ad20a75fc77232296a797a2866691f060a8653c8f8bb19a698608608b323e8c86111a23e2cca917629c29cd309b0ee46ca588314e2354f0bb14e4489f92e1a6669ee0fe4ccd712b08b26a5e9431352cc44929242286669191a62425d89aa3e44c29e4d9950ca2b4d791308624cc394b0b62ac6993517647d3f060a624d49487b0ca4844d8b314e24c529191566b95e12a464c486b0372b46b8ab14b24c1d4910915b41d5351120ba6884b96612658852d192941d4259360ea1d26994e38cbf)
(br 104
(k 7 23 0x1125044189b2365d45d2324a91b2a22cc9489313b294bf12210ec482e9562323b8598a25645647519a17e658558a9304124a70cf0cf14a5491a2a213e5495a26e29c2c97a25e5546091325632c4687d2862f49b90d0b22cc97)
(br 83
(k 7 28 0x971371a6249611a42282904910429e67b120d44284695a162bc8512b21528c9290c215244b520692c47514a15a48891867a3e26c3f8971d64848d8bb22c4bc2ea58aca6745d8ad2d64cd7d0cb0c595229e459592f44685dafa1524385496627c3a8a51a67b854858996162578a506a214998ab0ea6b951034952164ce89a8bd3a4b488913d242469290952c4bc81e94a4cc3a85490a5440632bccf2a24ccaa8f734ca1)
(k 9 33 0x5e848ca917a564958b648c5293110621c519450cf2c469955156a78c11764a47d0cf6543056b2262520cf2bcab80894661c5d8ab0cf176438a788e2b22f51510614f154771574c4698931f51f0bd0fc35c6796325650c669511a62f46b09d94f1f537053ccf34a4a4aa96b0a799e34d6d1265447d1565a51b02e6d494d302484b591b11b23e1965eb12284a92a24dcac8a79a611a2c91905eb122a82a4bd10e358a2a523e83f0a927cf71592522342bca914a20c1dc9f14135c2766b8752a25a48c8d31c61ac3b8a117a20ccf126152598cd07d1522853711427c678a310e5d4578d7106694c2965196554329151411142f634ca194f504b081d0ee26cd29852ca4688a8e238ca88851552843a84294a0532a4b319abc8ad08c9ae3dc498a91464ec5e8a79822ec698ab053cc10f661d730ce0fc5882d90e2a2504a799610e5d8bd0a933c54ca1a6e2ac69a3e13b1ae34ca18d653c6786695eb7853cf726c2d68f9060cf2dab98930d62c45e8bb46c46ce309b1ee2869ba460cb2bc6ba26458bf03e9ee2f43dc9306b13e3f8559c61829b8ad1d62942b4658bd0ee4d8a317615a26a488e32fc1dc9ba3650c11527cc10a8b3e659311d6334a189514a28c4d9ae1ae30a6619627c1d2564a2a9e2c4bc89a989464948989523e8558d61ee3391317e1572bc338eb14624c528b132a3345f9ae1462ed370988cf28a5547d27e544338cd26e2fc9b2869783dcbd2b22945d8e31122844f87595e50cab8c12f222c46c99a6e15e7491325e19e3089ba322fc97))))
(br 73
(br 123
(k 9 28 0xe31351574ac8d8e3166538cd27622c9e90d18b264968d94fc8c895a7a23eaf96107f48cb186588b21c4ad450870fc53855d3d2bcaa94b12b44c4ad1b05f95e47c3384387e9d8718bb1664fad627e4ad210970cf5e52f05911228458855042624948992321325793b1522c63644ca6a152265610af1424f4659290aa3645488a2a24649d935252284448fa08b32c870872b4174bb0893341b48f8a325208a5e91913e434819825a8959235345dc6685e9a62ee21c1fd1f12e659630cb4ec2cd231461d22a4439760ae5dce308b1966b84ad772bc34c2d5512fc27edf92b4d411a3647d1792d49f11327658cb58bf27aaf8a697f2ae4349f99e16b4ad1b0a8aee2bcaf93d2c226c334d7276534b1a06a085188ca3e35ca289f1b210a548ad1222c42f45897e2c62fc950531966685e8911522b4a504899619a0c96a13b32c6ba42998564e30c109626cd597e4647484dafa27e4585f99a1822f5950bf0ee4489a97617a4684fa52142548948c217a6c8aa94508e4549996111662cb586b25652ca688314e26c9088734c2ec458bf2bd17)
(br 139
(k 8 24 0xaf1a621c6b84588993e47c9f93315609658440d7d2666b98208b3045e86514a4b92f0d32c46c84b89b2ec970764ac52860966194748950ae26652cd70bd2c48d8ab09e21c4c8a71dc2f42f4971a6308529a207f25c9f92f13e2bc5896a2fc388fe7497e2ecc488d12246c285292f612e4a4d30d322c2fc599ae216448529a20b327c4b9b2166a185f8469665789484b2d42bc6103717e34c578611a24d83b9692525899a10e9f91f296859352d21645087d0bf2bc2fd190b526c465130c1334a69430bf29c464294bf1326b85a8ad14229c4f89715e4489a91a1845e8d91d427e5f97b0ce4ac9789f11a4d44d87310e29ce3)
(k 9 38 0x2fc15a5f86b85faae3044d8d30e63ac9905911235c5089b1d6304668bb1dc2fc692521a24f8d91525a446a7e0fc2649927a52c3a50d19a3649089535c968730973acb191b14a2b4688ab17a34c5d80f96a11b55c6b8e914212cbb90d11aad84fb1650c958a34cc1fc610599823e84fd5b23632c2fd1321650c5187d13e5a44686124638cbb92b61c1f435c4493d252364b48cd11a1f454a7e2d47189f2bc27c8b04ccc14fc6708d89ea164ac3a8cd1d238cbf1160fc164af2d21845184f21c48c46c344cba56564a09350aba8622ca090d23638ca5a461a29e93110335d3f2c23a4cf03e8a523628c5792e5dc8189f0ae4cc0b23f8578e24a48c8358914cc4d50d2623a46684b8d25f82fc8726c2fc4cccd2321cc758872621843e92b1363b8898ce2ea2bc43454a7e184d7039996508439c6978544bd1d22b4588c1095aa225cbf15632c26ce31d634c5451b1522cc2a48691b2562d4568d31a2be96b2162ae9989993e1ae5088b29c282ab8ada7e42c33d430ee4b4698ab17909f17e33d5911a2d6449992d234c55d195442d44a4d13341b47589f22c58c53899284544bca7610e0ad2fc2b85525c608b10cf2d45d8a902b8e64f8ab069162698689d61061325f95e13e5a56b08197e66833cb517a308a10af0d627c8b02653554434d4315a214949451d253b0e0ee2ec448992fe184a18cb11a3a4548ab1a62842593b4cc34c5982581d4910a63b8a32fc4ec5716a27e67866aa22a2b88610750ee338398a33ac33c2cc771f41765f87f15228c870bf0fa25c4c95e21a50c9594e19e256539422b21824c96915e4bc9894308728442ca71514642654515281aee19a2cc22c4498229c304b115619a69844996464304bf35d1f)))
(br 145
(br 123
(k 8 25 0x26a9fa7a2bc4686131265451877174718ad0ea2844695b15e27e529b22246091909f97a2bc9915226e6989b94e4c44dd8704c96661c5783f1464c46c8a5156184538cd35cbc86b86ba822769b91b26226cbc99e23214b2f4b32825349b93f11a664588545415644485e8a70fe2bc559321b26685dcbd19a29cd32621327485ea3e30e978a909ba822bc9899e958608bd4cc56438cd90b333c6b8d315729c2953348456c8c92b15a1421789908e67421d6b0cf2bc2beb5b164c45451f1821324fc8f89e96a334d70af61c3b8d312b2965389f8b5276bc8599190ee29cbb0b14cd03)
(k 9 29 0x29c2cc4a9652c6464af92f05d8ee9a89aa862a25293b47c8980a547ca71965d81b25da3e52cbc8e923447d0d28626c4191316a4f54f09a89aaa28f90315657ccb913136758a895925e5049d94d27a1dca583ba9e9582ec5b54f1325e41f4569962d51f0b312c998579161849ea7e4841dd7931622ca593b2825b4569731594f45e8b31d2484a184d32c2f455caf3042cd3f14a3ac8ca4e15f47c9399a0871dc66895065a3e5391316a20c4d9430a72cc2cca534414b29d871665e4a096b0bd21a4fd4f26624e668bb1a227ce3021d3532c3a4608bd196534908871dc66893a8626cd31212364bc7593f1c634d3701d53f0994d4599825349e82653f26a4b5992321848188d99715e6045a94e0aa998969624c4748d92823342ccab2f248419a4bd7321a1429f8750752c42c5151511665a87491310e40c668a7624308578c11652c43091a1a62bcab0b14841d43f14d182998589191544cd3132c2d4a535c22ca191b23e6545653711b56c46d3d12127a9d85b0b317a4d84495933421c4f85aaf217a909962f21f4e929a27e48474b621032364c93d17929cb108f95e2c45e9430e92a42bc731c634c9b84d50326e4c4cd94e1164a90d0cb56c40c69a361624343a4bd26c2c43185296a26c53946a78438e90cb4d45186728640c1dd1f11f11c909951665d846d3f13f2cc4fcbd13616a5d90d0ea1065185da7a21a6689f839aea534b105d92a2c4ac8d32a216293845a7a2fa518a899a81a8226e55c868a10e2584d88a91322ae7489f8af6242f5312e62cc4dd954ac14a0983f0fa52c908870e61545451b0992cac48549761364481f4993642954d344cf))
(br 82
(br 103
(k 9 31 0x25e1dc9125a47cb884cab2144459a2184188a10990875d4d915e3345d8b108d06b2fca9068959162d18a91191c42fc991426fcb50d11a34dc9fa9a0ba1f86891f1b14dc4b86ba9a20c9894b28c4dc40d1f1624fc549bf1ee3988cad229a30c5aa52214119244389a213217e58545162549ad332152c28310af2544bc9b8f727e284428295642d5210d15443454d103236539692620ba29a5d4b30c31dc508a719a2bc5d985136214d90a113226e59959062484a6a521515150d5e435c6c8bb16a1c435d0d1423dc578772c65f43991f1c629c429121a41274d4979861ae389b10d2114c28bca1a2149f8bc9322542cca917a13e29c5e89527e6c40f8a910a3e91f0e67484849b84530c484a721a13e578690c326a3886c8af26458ca312726c588618510d21c45886217ec289a91f2ec20c9b8bf1ee1328f88514e116348911425e84c8af2367185f929112534748b11762bc4fa7e1ae4c47487713650c4584da6e2f4338850bd38c5150d14e26ea68c61324a85a83997e25e8f9522f20ba6c83b8a712e244990352d447cbf11953447d29089434b085f95268b0e1b21d26b8a31122c44a84a9321b25e8398ee1621227485e90a538578b533416a28c7d2a42f4419a20a69ee49c1f8e312a58cbd2a25149693128635c438a71423349b11f1321dc47c9b9a229cbf09b05d22c518b52ed4f)
(br 95
(k 8 27 0x5c49b9611321d59931252ca7a5a1329a9451450af1a22b52d4641d49a9860a2a3246c5688f87526a5149964d3313335253c3a9190754d45683a0b503323e4dc7b8af265930b54846191912d6a4a2af22328b81fc9f9330d62c42647564d590910d140c999612d4968d712a484751665541d5791762a42a4b108a1f89a81d4d113e1a25e8771372a5931cc988ac835875112254599912645d8d21862256904d93210a8c875a164c45a94e1a22d423e519350712d4599325a4344a7018c8526497176a8843835a3211915e1c4995444dc8fa6a1343129a90b2244d4f712d10a084349552c21ee4c94f262548819760ba589694ec2a4514618f70994cc8f94f2b24ac330994d4989210bb87312ec984d2f44f89b22e29ce913b15215268a5210b3a4909553425c44d93b2c24c4bc9891864b45a929189544cd13329e21cb49191194bc9b8c30a9a328b84bc995e445d3125a4a4e3)
(k 9 30 0x1161334bca10ea13ea593f20653c5583e91708b29d1f10a2a430cb50a12fa4d89092a14e75850ca730a4849b8851522549f94f23e9385149f94b13f2ad1744c27c539132862a44a94f27e4188b84289f49c8c9512264fc4a8991524ecb30bb25e2543644c97a2cce30538bb20616c5093e214568e91324384590d2c42349687f0bb4fc18642d1712a4598928608a4394f16a544255271561c4308d13342b4a3028445966748332a228c4a8b10b322e6689594e4ec29d2f1172ec46579030d2b45d130b325645d1f0ad03b2cd3f15722e29d4f08b14e7589594f21a334e308b9b22d4872bc4dc938fe17a8b84590e27c4c47708b464335370fa0f65389a8712d4d196620c4358712e2ee5185a83f9b23344a87714e61cb788725a4c4748af2ac276579320d945c4fa5e13710eb59452aa4d51f0991b22849888753c0ee5588327625d330e923222c5a94514621c3095111a5d866af2224589290bb2a4f706189714e4a47489f1fc1894f23e4fc598af08a0999b2428891864a4a11351c42cd8512716634899069242588668692a28689992a2a4d7)))
(br 46
(br 181
(k 9 25 0x5588b8b30ab244669ee1cc508d30c62542d43a87d11225454867196234609160cb2ac830870871ae3f93215a116588ab166284969360b347ca30b330c47cbb1a232c8c9611d222cd712235a5c4cd15a4dc6c87d1a20fe40c958c107f2cc469561d26186b8990fa30c2b4d910a334a307d0d73044a8d116aa7859a261a21669f8731168b8688cb2a240cbd90b32e5842994f2be2ccbb05310628c998bb34c166668731223642ccd70fa34cf711710a16a668cb176234284f71a230c9b04d9ee22e5d9c64f84a85a88ca062a44a88927c9689b19621c6b0e2344548952362b447ceb1662240fe19d0320c40ca311765c4d93212a2c43109a05527c6903f8735fc34d532d228c3a90a1a61fc1d49d9222c4568399ee3340ea609ae05665c9b0b12a4530a913e248ad1d646c6b87326a1a4388b327645c268cd12a438e317620c450cb14640c3485b0c60fc2a84395a4c46687358c28c9a82450345c718d70a63446687baa25589a8d130cbf)
(br 190
(k 8 22 0x3f8c08b327c5d9650a144ccb84b9b213e718d11a650ca78b320661890a96284c195b0c150c3396f21a2f2978aba661668d8818d945c30cd30b5152364948b153c2d49099a6b84d4335032424f92f4ec252698c111640c3f93d0c119640d4f2c646ca895613e4cc9a8451d228cb795f15a2545d827ca92d42d4c111616616681a2e17615281a9e13327c668d327a53c6594216a334d90c10cb2d41f44f3022b432ce316258c948b3264f70e91525c453d570a935c8c88905a8c65885a85a8c67b85aa761964c830c47142265ad14f1323b85989a96a264519b22ae4ac8db02162268659a216a948a79761b216a6b8cb0ee3a44d8749761c49487496216a2c4994bccf)
(k 9 34 0x4393b1565486d1823ac6a48d0c21961f43045fa2e232196819ae196d486ba9e1195ccd10c394f1563dd192a26a52d264bf0ea4b42d8d314616a7587d0c233c1888d07d2a49095109a1c84c8eb1ae134328cf13b2a4d49120cb2d4a786111a3042a59974433c3b8bf0ca21c8b8890893044694f12a6b4389556842a48a8b50ca544718490c233c4a8750e21f8550d10d8a325a8420633046786103596acc8490ea2342683f112289310bf0a92648b93d12a21c2acd31a2a08248870ee4ec459763320d60c62cca09965a8d10aa2ec4493102a0356045b07e744d084d244264264631a222e9b9a924e554268bb04274458c5fb42504c30d7042224a10c11661325f9550cb2ec4884f8ca154448d204f25e2a43baea1c4e28eb13e6744489103a8c635c41889122618690d75044686b9560cb35d3316d49c3dd1f13f34c27c59a2e0a133c210a913447c6792126e38c3b8939666888b9766c84cd710c12ae8b8b328227ea287ba5a12d22d990cb47c285910f72ec30c9d97e142678618bb12a14299a420aa989d21962c4344c11762844c54f17534c6682c4cb22c55d3311515b0fe6188f9a64fc5d84c9c61032d426cbb1560ee8f86190644c334304a10c14ac4d8d12325986c9c64fa2e15707540d931171366091f0995443448710309121458cc31a22545d8b11964a4b50c10752c449157122554a29350c10cd3706910d214cd09f38cbf1030a12cc12e4c8450ee2ac5897e1a6438429c614218c5e4b332c4d4bb0b116a45865a421666c8ba94533427c5f866962869ee0d928c3b94512a47c65885042a3e2ea508d90cb14212c158731860dc9924210e3886c8d158c71515119584b50952421b4b129a2ec26a4f8bf3a42f2618bb19a25416aba9a25999eac8ad)))
(br 37
(br 181
(k 8 28 0xc107d2e6538439768f82acf71fc4643f97a20c2ed370599ee8b814e28c588bb15a2ccbd3dce30e31d25e8a92163f85b23654c485171064dc4586b1462ec4388d0c62cc9b0b13342cca995f3ac036a567b88b1fc5094321a2a44192734c2cc47cc10a91fc4dc8707f18c5185896a1d469859a06162669171166b8818ab1761ee5e8d312713b3dccb11f11f3dd2b1c611620c1986710e5985899a57875855a3e688958d730c2f42c4b509145c1d4ab0753440112d5030252f41ac631a22062f4350b52cc1d4ad0650da54932162224550439320ea5788302a0c4268bd17616c2a87319a22846d3730cbf)
(k 9 24 0x504752c23045596a1120c3224c119e4844385a8c3344a082f44b96a6cb122cc1a8608fa1410725e922114109710911a43648d0692840fa248bf1b2092578c10bd6646b86088a0fa6785e9224644395214229c3e91725e22e2ccab1ae1945f8cf0468ca3aca908d1144489110e554d69d20b33dc47caf1864bc33ca30d90ea6b88b8ab1b40da5e97e06d0d43884206a17a7b94e0ea40dad0358da1f4128368bf0ea4f45e982aa83a8d914e1b4599413022283e8b8a5e21c9e8af2842f4a088b1b21668a8611226b4b09d217a28c8f8cf25e8c85783f8349822fc578d9114459521b215e5e87d18617e518a710e3285988d25e29c49c8f891194624bf15631230c750652a4d10590710c2598911121945e88b1572aa518658bf15e3a85f87b9961865e80e96622c508da33a17e81a5e0eb164328710ce364459525a93218618c3b8a1077186538bb0a10ee6788197e34417e6892215e3dc4589b0e929c8f8c099e09229e6097e17e1dc2846d43425d2908f94e0ea5f88b146689320429ee282678d923e3044d4d1264b30ab19e5341082d072114b08e90ee2cc6086d1421824299a33a2842d91f15e1343b86930a594aa8868692d2674249a530a49c18886b323049992929a3a8818aa2cc68d15242588e61fc588e309a47c3b84c9820c46c8552421a4868830c11b2428cd0ea1822d44c8d922c1544c85996a4d46c92219e6884ca2a288938509370c350d632a655c38d1706e13758cbf176071a2e2fd6315e50c8195127a9f89089399e6883a84c9a22ee3193f4ac1865a8a71ee12e3a87d1422285d87b8a757d3313f2aa1f4244d122e08a1f5a91424ccbaa3e24e38c9e88ba7e0c6958af23e132588a30e32565f853a668a8c49431425545883f262364364a31152ec6894d26e3a54f2f559))
(br 154
(k 9 33 0xa78bf0624212f4285713a42e2454a117e1649f0bb5f464ccf0694ec719511170493a41c4bd06a33c2a45e842d486081a4c11223e9120922f5410388e917e244a9171305330bd1840245098622a2e2608bd28218599064c951223e9a910e1241a4a10ca5141086088aac85e9a20a91f4508c30c22b24896a1c62880ab3445e91525a3883514e2fd9d3522546b9b119e2345084a9551d62245f8d711a30c4f804b2a344d8982124750b51592f4488d128a2a4b886908a8c85e8e91591c4624cb1422cc28440c895d4349b20bd0af32c148bb0d620c4b8b304930ce90509866c84fafa19e2cc6c8211861641a88a2e2308bf0468aa6445f8650da4c4b08a929c234e30350aa38c2c982544154548650653a4284690c61342347d17e1b4149121865847508d1869985f8bd344a08618508faac844b321b2288448d717e33c438bb1661846c8d10d28c820d0321a32c5e8ac9422ec27cd10fa194678b3282034108510c23645496a0d95648c9220489a2538af0d728c0f4bd10e4b5890324dc8b9591ae3dc1b94522a0948199d0ea1144383d15e3e847c2523429c0d47b95e28c968308ca1f5990911b42343687d2cc0cc2288d0ca5480dcbd16621c579412fa30c3095912e7481f4450a31d4a10d11463045093f09e1ae2c8b311a0ca308e90b31b4094a90841b45f8a312e2bc508b31a22f44884f8af1f449c6b8a11c345ccb85e9d2618c62c21825f85330a45ca793d1c6144578610523a4a095900a0a317e439590945083d11209f30c149170d64f4a087d21a3a8d1152aa83683586591224441a062845781d4a117a2bc9f02c8f6598a92d4554718d719614e28c689862d427ca11522ccd926439)
(k 9 33 0x5a8a71662fc5d89b2a25c4cc90d1c63444882448505213e718d114210a75864c8526c2d42d48528629c69915136ba97a1c6284870753325447190d06a344488f6182be81648533c17ac98da05924451042142244c328a1941647d1752c4b0820cb50b314e1448508516a4389b0b519e6185992226e8b86588aaa23e89baaa0832f45885e93e16c1aca312e0fa5985e95e71862cbd2f20d6a18ca5140941646785e9c6144c4865214bc91f61430c578ea22e21c9992f2260b41a89b0fa30ca105790a19419e3996a2a6318679361d661a1a07d1dc598a721a166a28650872d4304750bd2842f53d1191a67b8578871a63ac2794516a30d27019aca5548697928a61439aa62282c98521a2857d06090a1860ea1ac85232244590b51443e8198da1191361f5930e65e865085544a2a060a125c073284a890a17e5a8cf1642d42cc5f8f723228c5e8b995e4283f99e1a8358a228621ce31135142150d05a30a554a28bd0f42d43d87728a6189b0bd22a3e85aafa17e2f467551151454618da2ea32ae217e34c60945344990af0fa2ec5995108517a1ac4189b146544ba945304588d1534185284991c61349989b1462ec5f85919e30c3e97d0429665a94d0ca144188428ea48468a5208a11527c22a3e8832642286514e3441223e8ea1325a97a2842152105390a34822afa0c4d90289551862c4b297a29c6085e8852842c8653a42d45f8631a6534b08771863a45d8c11461c609f21434c730ae10a318328b64dc618899551b49909a0d2508c10ea5e97d10e0d2908ba8c11d2534a283109a5f42a92110e58892122284328d10752d4cd)))))))))
(br 129
(br 143
(br 73
(k 9 35 0x18226a9c8469a227c1764f9121a6ac97917242c07c9915213e3f89e8e21ca5f8a70aa35c2e89f1465043898223428cbd0f61468585f95614658872a8a1fc5784c8bd3ac29cdb0c213f2e4cf14117216cd30851cabc8394b59321fca11392ec1352649716b28c3f9311761546994a14a2841dcb925e1ec5e8eb0bf36c558a72ee0d6305390db3946785f9769981322297e0ce518e50ba36c758b30bf3045d9a2a8835c528af1d617a608b32822ec29cb91551762242ab3213268aa22a44a9172b40fe9e9392d433c35c9712a27a2389f22e15e5885d9ee19e2d8db0cf1ee35cd30f71a25583ba461ae2c6698eb1565ac369231465391619e06907c679ae1ee9983b89e5ac1ae4593e135114bf0b90bf264870d32ae688af0bf1a65e47b8530c2132578d113e3f8b50d309aad2ad8af33a4bc9695545c4fc448a116255c458b51462ec558b927a8581726baf2a185a834c6b1724c87b902102998558b345c4f8b115e0fc2aab24c4cd09714e1b616cbf19e2bc21cbb07f34cbd8359d614a2d42fcf714236c338d71165049a95f08728c7585a95e0871d658c0c869464a70eb0e235c9915707e4e46d8771fc57c2285b4340969586b8d63ac5d8a8ab64fc2bd4125c2fc3587b19e3ac6d9062f22e4678bb48c33c5d8579ae25c8d06d0bf17a3f8af14e6983e05fad22d49e9571463ac1f1432ed0b0c127214619e4385daf22d44f9771163ac6da3250415a5d8db1fc2e48d0d70992662588722e27c21c970bb22c7585f9b648c33c4f906388ad8870d112c8b89f14e48c45ac613d1462eea897e858c792b14e5e4b188307f56c6d9a6c589583f90e45c859630ce29c4b88d04b34c5d8eb2ac04229c1b8b50ce2349998214e256438892142fd6302110a2d84688728c48c7b0b916a232a19891422249f9412aa5685d08b8b635cd311916a2bc33d6326429c518b55e44ac5a95b1fc34d0b1cc75)
(br 34
(br 108
(k 7 19 0x24a27c21ca72821f44bd3908e14ccf97620c28cb30a322c2045d83897a2653d0a116a10e679960a515527c874fc0fe9e9ae2824cc469450b209927d352864f4988d109f5446799a1764f4658d734c2ac2d46599a4c4a895511a2a4564b92722b48c9711a61665acac8a911a1d4389232f4f7)
(br 158
(k 7 20 0x9c942538698af3dc43865a462ec394cd0f71424a86da4a19a2bc8d1252fc2f49715934436c9399e15e4944a8d312e29c678b94d4284689692b234c5f88d1742d4334f72045c4758a0972568569551426b87b85a97e1ec1684b1a61ae3dcad11a196598731792ac538bd095a7e1eeb597224e5785785e47f35d5516b42c48c669a216a2e4578cd1ae34c938d133c99)
(br 168
(k 8 20 0x394bf6243a86110235c9a8d30729ee0ea34d3517e2ac6d9821ca4d50b0bf33c0c29c81c9425d8b28db344264729392f2978ec8d28e5304cd09ab12465950bf23221c3092f0ba2044685919a36c5da8a0bd35a8c95a0fe2b4578a75540d65f8ab09934c3e85911a2cc3d8eb0ea4bc678bb1b6928db4d4668bf15a6b4519551993dcac8a508d15925d0d0c139433c46a4e11a6885197a0c12fc5d85d9462b50b0970725651908b15614e358a29ee20c5a4a297e17e2d89a95e48c6b9a603934c6b84b13f33c1acdb0992ac5e83f07d4c41f5230a21ee568bb11cb9)
(k 9 30 0xaa898955302ac93930a2344c89517a28c6d8a29565f8668b927c36c9795a06b27cc109f14c2b29f92d182998a296a0fe98829a7217e2683a8bb22c2ec5a8391322b45c95e1392bc6109935c604c49453624fc65c8c8af4e44e5990992d4aa85aab22b2614cd3dc22c7b8d72a417ec4852ab26885d88b25e2a4644f7366b8aca0464754d49c85693936c5552f322b29811a25b42485c89a5c42e4688c10aa50c4a8d3072ac9451357243445c8ad32a514b69312e25546108b2a422c4c94a2b24094e03f9324bc4fcdb2be19a5283f90a4c47baca5c4519330754e4a189ca82515251a52aa2f45c8d73025081b69f93325a48c1751927217ea2886a5e15e988344336441c44906d8c24582bc99335652820e4cf165093933594968b530aa79451310a51345a9254e45a4a10b55b458c9c957139514611451694e48b09c9b65b543169131133494b5a9e5142957110250cbf0b59522545a8990922e491a822ca2145a849564286345652625043099a15950c5a95304b50436d251430fc58d2304b25c409191394b4465311d58d02e62b49783294a2e952154388a99b69282e89921a2485105d204464b50393442941d1552d2509a91416b43222842c8bb1b61c871152088a28a322c294e49720e21742cc994e42d44c84c9ee4e436cb91421b6464e50873446112f14a284950b894128a548550b249c69854a46184d4851232294504b912a2d46890b14e1284b4b28d319e4c94531e668614cd1a25143287d0aa34c4a8712322a45586884a36cd486694a1244581c976ac84085f8af1a6ac8bb0812ac344db25a2b4b491926249436c4aa7227249c4b8960cd2645c9ae18936ccf1d579))))
(br 203
(br 107
(k 7 21 0x304eb2fc5087b96604fa6a7591216a6c866af62e427c3f9960971ac598eb27e58833a9e1621d84f85892e2fc5b0a913e2cc2fd5517253c2cccb6846984089f1ec264bc95e1722bc3dc3f9962a4698c112a2cc3dc8d22c6445c53f0ca4e4a8866aae0fcbd94329e1313348b1a61eca50a1a6a27aa79511622fccf09f17217e5493d28630422ca19960e62fcaf13d46427d3336c14f2a43e93e4ac7586d8b132d23)
(br 123
(k 8 22 0xb30db19a45c58c6b2ec36d2503f1844942cd4f1225ad7b2662643046d9272d449c549b21565e8b58438b9a4e24e359560dc565230b316cb29552be62c238598ee3f8608bb1621846c87f0a12f41f0cd0912f462c9f14c2ac730558872ccc397924a594418a525e4ccaf92e0a52ac4a8970b62c4b98b31ca6accd8830372ec9e89916a5f85f85a96620c938db25658caf03086726a1f44c9392ac53c8b12e9a9a52ca5d4d19392f21345ad332c653cc3ab227ec092f087087505571761b61fc372aa15e1563fabe1565f996156244c18bf0fe2ec9597b1b648cd3)
(k 9 29 0xb11b625e4b87f0db1dc564d314a2e45e89a8bd14a36cb59432ec25cb32bccd16a1b2ac8b12721ec5d93125e1324e4eb1164948b8e1a662e6bb8a883757c49d630572d657861c45906a7815c950835653f0030ae1dcd30a8b165286997b10e1acd597914a3ac8592522e2bcc59330835acc192f176d38858e60b31964ad5925e684b588b2ac20c9395717634c3b93336c9f0174951354f4970af494494a525e3340eeac9255dc4bcd11b612e2d4971525a4969af1722ed0b2ee66c6d85a906282a887725e63c5292b32a15925cd108b1762ae418db5cc9290e2ae07d32c958d315e4fcb98835642d4a514349425cd149c21c6983bb0e55c5d85b2bea785494116a0cea788b13e1065787719b6bcb18bbabe5999e03313d26a36c549825d472aae1529f88ca9e3464fd8716923257d7709734ca184f86894a0fe4c83f9622bc395770b914ab685897a2d269aa21b632636c46489124a1a2e16a27c3e8678a61fc9f93d06d50c2723e92a1566884649f56417a29519312564b492e12e27d510b515e15e658758d64c8ac88b9b6698ea1694d42e54318d5449c89907f32c1ac5492212eaf8bba662c657c77048a2e558448a92724f4489d61b669a4a13232c344ab1721962e4398912244f8cf334564754a092d50c4f55f12d67cd484cad228675a165f8558678c136c598d12665acaf9630f622c21c0dc2cc8d19e4f95f32c6982ae3b88b2ee1fc872be3345687b1d632c339764f523)))
(br 151
(k 8 21 0x24a5544caa248cb48a15545c8c117a1b67b8ab4d4554210cb5ec5554309f34c554d916233c5e432c9938662c588a30f648c21cab2f633c6d94e0db5549a8bd163594988cf1b22b2a18aca8a2aa0e8b12a4468758c5a2e1525647d28622e358aa97b4cc1f58f08732c33c6107d24a21c5794e1424944a8895e417e5cd352e44953d1512b21d44a8e52665dcb293d2625e4afa722b42ee3b9171ee1d6358a736c2a42a8f71ca5a81f4771ee15621ca72f21c45a87f1a64cd232ed1710e364588ad17a6242bd5f12e1b626a5647d2fc2fc578972a65e4cf0bc97b24a36c7d54457c5596a2645e4a70a71ec29c558928ab1acd18db34c21c5f85f8d6264548db50c2ae5f9d615255c678d34aca50a72a21a65d8a30fe21c678a888125a6bd4315214e6d8ac8ee2b236d570cb1766bcc98a8956af857cbf176758c78a523429c548d348cd1)
(br 86
(k 8 27 0x2d49908b32cbf1744f8ab1022445393228c27cc110b2cd6b1512862d5a10990da588458812ec304488990811512fc752ca2ec50cb528a8c82e8bf2325784f8bf15e2541ee35c8112a2ac5790b30a4c93133417ec78a799a698b89b204c92a2843aaea154988851662eca28d32344f4d10811d65e8254af06114e6b84c9a62ec264b497a2d28b840a4a0729885e9b2344a50891322342d56517a2ec4a8d92a42fc528bb1a22a46997214e2a228c494a72662887f0873ac544b915e0f7545310389aea0869a5a1ee548668d31524fa4628a1029382eceb5444fd6d0894f420c2da8612a2a8939511c49687b8bb4c410e4489f5041b45c92d22e50cb10a92fc154408bd1222546889996a45c4581d1336545cc918d717ea285189513e22ca198711c4f44f4f71c4214a94642fc2e4a713e3345793f34cdb)
(br 177
(k 8 23 0x6988b1762e45983909a184565733223641dca132654492848c6153c448c2839a4650ca78658d329c13e5da8a1765286595e58822ca893e45c5a9312e650ccd0b31962442cca519a6881f8344ab13216c6c89721c5e9232be2ed3d0c392714f42ca528a48c2b20f9762aec08a2931322494aca7e0e62cc448775dc49d530cb1762cca890b11a68807d272169e99e2722a69a8559511a645c859256fc54d770914b4a184d5694fc634b4b222a29e8399252d42869290b22ea285d8cf112216b49511a6668a994f2b612eab87714a0d621c5e8992ae8b85d966c997e2a25643d86135a2eccc95511a2e229c545892b2284668a94d44d5250b95e42949293d4c453c98a2e29e4f45f96a27a91828466ab29389a8d8ab29f89a869a4aa285d8bbaa227c544b317928aaf85391a11957c53b622bc5652724a28a69a721562cc588cd0a92e45e89f364f7)
(k 9 20 0x1a45c80a5390d12e5890a213e5e85648542c2145e8a52a42553d07514e22c4a8a90da2843e9821222e8518c124a2ac5a4a912a588176538fe2fc528b29524b436c588a524e5646695f514a084183f97e57c21cd750c5e4539271561ec8b8d734c22c548458bf0fc558b6b981748c8591fc27a4890a2e460850a4622c54852a4a4d4164612cc17e3f8bb17a11955cb307f35c578d319e42c5392d2729883e83f8b621c5990b264a11322a48c8a30ca14429c8b2620ea418bf16a4942e45093115e4f45a8d21746687b97a2c44715907e4c48c85d1d4919352b22465e8cd0b55541d4a11523482fc9f0f72f485851b1217a2185f956b58728a963456454af21ee2bc6789a16a4c45647d29432c459730a645c4f4b32ec4f432c752642fcac93d22e494518a104d2cc938d704c2f4611c427c5ac8c9962948b8d11190a512cbf0a91cc2c4eb0b5a4e57c1748b24a14a549ae1ee3a8464872eca185fa161a242c559a60e622c6b99e1552844592529c2fc5a4678a55948c93d1661845589e942272af8a94d427e50ca905490e9a8f72fe26a559191a62324f5271551a64e420d2763c55d3336c6b)))))))
(br 123
(br 149
(k 9 32 0x2c2112b5a9e5542a46911b2e49e8d4a7e3324fd7328a2c2a585ca5e60453d77155236544978cca965dca2ae225ea68584a956c4ecb597155c514a09274841724d4ba8ea554b89734fcab94f2d628c3f89f15e5fc658ad30e27e5f85c94e4b4bd8539264bd5114126a5c4b694529a294aab5613f0fe4b441aa2cb8b09520ea5c4528919723483a90b2d417ea892726a4b4a283a8d2534b6957302d084994132e16a6784394e126b08ab0d732c32d2f2242a4a69414858913f1524cc2e94f1022542e4a53524d531020c69b2e28c5dcab09e554264a553c9f95712614e2e448957142b593d0bf17233ca8955262998578cf17e4d4c594f1665acb50bd0a52e4579772aa53d6d035132588a79330d34fc4f8cb99e2fc394931971dc26d7f0aa8ea2295717f4d455d3d24e348ba8b52aa55d2f02c467a9e4fc9996b2fa2149a89a54ab210b26a342b695153c3044d17e5c4a694515129e35d332c217ed699524a2fe4c55b13360426c5293e5cc39428a3fa9eb585ad4f2ae2b2a5892a9a6ac2955b11265d771312ee28cb58b32a25f44994d2bc4cca689994553d274642445685683f2469f9550fa2944d4988a10c61d46588d0b32ee504989352ac5899a0a54fcb90ab15c5dc6b9330ce25c538b924c33465cb327c2d653c228931325047f13e2e4248750e64ec2d49b2f429c5289717a24c5189f27a4ecb99952ae4952f14f2ee2942299126655cd1822a3216aca9732464bc5dd2533cd9)
(br 134
(k 8 32 0x2366788da724649a95121626cb31061cc2d9532962ac488a312e3346081f4a51025645493123242c9089c9322d4182a78b50ea28d35139132c597e0bf58ccf88319e56cbb8ad93654cc588b27c29e8589b2b66989a91b29c4c49325e14e6d84684093628caa89716a34c2a55b2f6514ac8892a662c9093514e1a697844a16464bb04997e154be92f32e57c2fc532d60b61482314b0ec3d8af8d625c2595b1b69985e97d19a5645588315f2fc6d8932bc1f4204a914b27eac8ac97e1322fd6b13f4d426c97a7226a2c4be854902284285592442fcac99a28a52d1914d296578c597742c564db32c022bc8454ec182998afab620c2253b13358456da30c14e4a9898a9e66c53d870b934c1a6a789b2fc1529da962625ad991792ee8c85a844a7e5546987f1524849a9612b653c57cbc9212ae5f9895fc26c27c6b62c484af0815cc276548b683eaa2a78b6afe29e2293546cd7)
(br 140
(k 8 25 0x157266096af87b156304a78c093629e6d8d307d09326cbf15731e2f44b8ab14e36c6b06b2947289515253c5384b0f626c6d97d1b216533116bc8358d732c0930d6bc89b31657c658db4cc2794d2c621c24c5185c92e29c459ae2b6598420358c5b1e26c6b83f07d164bf0d736c32ccf4cc4589a2f25786781f4bd1fc4e45a9ae09e698a7a663049e8a799619e35c6305dd6b1fd7f03fa9ecb9630590a935c5995e15336c3d8ab13629c339590ee65c9696327cd6a4e0bf03a8a71225f94a998728911b21fd4b0c236c678af09a604598cb26a22cc3a621025649a93d098a96a78cf10e5ac4c4cb9661acb195b13e2f2658bfb1655d0b17f28a52ca69390ad89b0c642ca596b1665f9a916a21d4f0bf29e6097314f494be88b1b217e26c9389f262698931312bc26cdb45c53c5f92511267c53d5f2b25349689311625c4395115e1acbc84fae654c8593d19633cbb)
(br 146
(k 9 26 0x15f2965049e945162162a88d30a94d4bf0a51a42f25f88111a9889aa724bc6d82e53110e1723e8528fe2d458858a72a785904f9765081f4bf2625e4ad92325e49caf0d362c544a084924e4d4698ab2c21a42c9312f22c4cd1512ee34c558a729e21c978af3162c45a8b91424c8a88c49524d45388d0b25ec91927172598599851026c8272b894a29e9a8af88b29621ce3a4614acb933151246418d30a54ec979271b66789f8438a0afa5581dd3f26436ccf3422a29a86d95e2fc6249887d3522ec5995553c2accb9631514fd6b0db1353653907d122ad86d8af9562fd330a10d32a49c962658be852ca931a1843a96128ac4865af634c2e4bc97f49c2b55f0c49524d4691313640b25857d1365945f95b4e42e55109aab628c5383f97e4e49d8af15b2e48d88daa2172998aab3262c5fc9aa4e0b949c5789d97e32caa893a7e33429cd353c450d90cb2a4684ad1a61b649c5297229c624bc9991a62e4bf0d94e42d4af65cd7)
(k 8 25 0xaaa9e29eaf97e0bf53d5909f92f2f649d795cc5d8aa9b61795fcb092119e25ca08bb2e62acd305faf29c8aaab629e6c827eac98519ebf8d92e62ec438bca5e504a59551362bcad93929e6585554f0cb62c2bc65a7233cca8204db5e42f45aab61964c89328417a3647f1712b258d3f15933c3654109f932c295716b56c1fca715152c4d51b0992b2578538d7abe2652304da7e52c8db36236334bf1265982e4992662844d8a312657c5384699e1fc14446d4f2bc2f24c8b91121d4b51790992d49c8b92fcd71330a25545282fc3e9ca204669366245687291a35a858aaa422541f4d3121364565354d4a88a317661c4b8af2e61ccc589f11a594919532765b44d4d71a626c8b08b08b2944096515634c4fccb1822b4998919361ae4f85e5332fca90bb4bc4cca796326a2bc979732362341fcd3139304498a59ae48c6c8b30db32ca70db19a12a698115593521d49a97e2b2cc8a78c24e4598d945d31)))))
(br 107
(k 9 30 0x6c89181ba6a1865199e0fe408db05f9862c4a50db0a546c8c9870da2545496521a5a89e9411514349892b24c2ca464cf13433c9e9512f250cc792b29c54491ad60feaa84ac86ab616250453aa24f89e98228617450cdb14a2364c92d2762045458912556c46c67a1a1a6254318a52a251486ad22865482949a94333d310cf1522644d8b2a760fea8a3205494a2a29a99e959830cf0c632e8d8a50c14643e854a5a5ac1f44b4cf545230279621fcad15127a0e2ad943055464255891024ac2465395a4482d4a530614a929310a32e4c292b1435ac614cd02e86e1345191b4f4d91350a74f49593b30636d5553c53c6783397e26c7584315232c2a8970b2aae6144a88d26a2e4cd1862d4d58c129a485330890992665b4528b8aca27aad9432c4228998da09b5450d0b11a425c5915149415e469720da1824aa722563889ea6a4c4c4ae22c43294531255c868a5256504b49510aa18c234b90971c42e4db0af24c24c3f98933415e4c8b125a30cab8b528624c5c9422860fe1c4b52824cc690b9162434a89355b42549aa620af4f44b8b529a4ac969126785a49521a1a45c9a62ca4cc2950d2624ec5088b16926622cdb15a24c5954b10e5484b82d4cb26413e6693d2b44689b12613527cb909599a52825cb520411a9e92b0fa6185e45a9022b4c29391255f4b11350d29882d4b12ca4c4679526ca7e0b90da2845a92b33c595352d6554568950a3204908588c114e2d4a68678b22e45682e8db14eb48c31694d429ccc88515a2c55119750455d2106d464aa8a09192053d1612325344a95212a20454436c759234f42954313e178aba425544f52b2a61732aa9e8ae1522d95f0e25348909e9861465c8cf19a2d4614ad1252c45492136453c60858abe1b66786d30a2a4cf89524299a4e13e26cba87f05cd4b364c31b6262668951252c4578c10cd2fd17)
(br 139
(k 8 30 0xcd05d81984942d3129616526a9f95316a2ec6995f13252ca08ea4e4bf03a9394c4a7142085a325f87324e216b186727e22c668a11a6a18176ad90b10b5fcbf2624fcbe88b1425546685f9b62689095f1841d4538851723446097515234c5e8ab19a5f8834c45095528652c308db53c52c9f9664bc464909b225e33455827c53ab65da4a0bf4946c8a2a1652c558eb0bf2546d92125e4484654314263caa89b17e4bc870890890ee5f8cd2bc494204d907d4cc4b50b1b64bc498a12c41664c4909532b2ad859a9e50d73)
(br 140
(k 8 30 0x1b25e55112a28cd884529a6bc2d6a18c3162534c18a79af1861ac4b8d92ccd3a7a4ec50d330a74ac4cd9d31629e65c316a78cb8455dc5f55730ea18b29590c35f4529515ec55cbb1874d449cd9306262858770b293550c21653a621f43ba9613152c93893aae9183454314abf855d2315ead8cb92a2a4871161ec2785a95e29ebe89f0ee434988a32b60d91f467132494358971865fd3b17d17e25c65a662ae56c21d512966fc4b84515b494ca93317e5352b0bf1572f45c8a91323125a8b132a4942cd730a917e2ec598b5302bc8ad97d3262d49288b1322c4cf885b12bb89382921c4ec6b1862864bb626784f8a895eb18658c117a2e46199d14a4ac998af2b40d92cc5f99e2ee3b86b30e434cb8ad2c655c5d89b286af893)
(br 103
(br 147
(k 7 16 0xa88a19b653c5993526650cd372c99ab227250dc114328257c6b02caf6196a797d172bc831b5e2462d453c8b19a5ec284d1286c5891866a86174d695f66c29aa7a1621650d3f0d89668d93b1cb06b32cdb4f4504a898f2165a46193b29a2949293f0472b22955f2ee1af20d4f1514cd2b)
(k 9 26 0x2fc9d86d9354944345a8b129642cbe84732e4185f97656c294ab9592fa3345d95b2463b9972ae5f9390d24942fd7711a254a094b19a2a2688d94c430c8b0b52bc5cda30b54f416a4b8952b25f41d4bd0974f42fd0b0b511c5f4b10732e46694b04b2ec12c8b0992bd4312509717127292a8661c968928ee42cca94118668c3e90e2625046888727a2a45786715b1dc9317f04b92510e6591b262cb9330cb5dc2f4619a21a22b8772845049286590d2ee52c9298f5ccac89308750c918472cc5a4529771264c430d591775045dd3324695825614a4c4bf09632e5885f9a621c7731e2626daee044919352864f456c2e89513e4f4688731732ec65c4890d1524acbf29a19a20c3e9460fa4c4cb09aa7a364b98a515248c8702aa7a27c5d85b30e46c658b0a5685aae14a21c9994325656c9ea4a1591654c55726a2ae869251574ac2cd232be18c698958bf1624f4cfa1624a4389892329657cde84325a99b6215b2cc6593d2be34c458af29650c32d2558c0b31dc588bf022114519251b6bb94327a63c9a963246238468d328a5b49693909116aa18989b20a54c5791430a8a462d4b4b2e5eccfa7a152294acaae1a22953318914a12a98a1619736c9e94b25a5444a93926628d3529d4f1732621cca28c310e564bf935165262564498871325f85f892b2e5146c893242a1825d5114ed48b196a0cb4c414e98a86688a18a89634c4d797953c1f45a5312f250cacac209765d2b18724652caf9832e6ab865865b2e23455d2b135284988db17353c4d45459750c29cd3025a5650cb18cd1762bc932469e85f93d2f299858d4311b53c25c5b0e24849c94d306143594cb2c22caab92b4352f))
(k 9 30 0x1252f2a89b7065a4ad38518ce1763e85396a6542ed870971dcd18c31265cc5489e93614312f2c4102a197626a4caa2286af869152162b98b327227e9889312f55c24d8b12518f24c6194f56c28658ca72e657c57d330934fc29c4995f1565d8712722f23445657f2b652ca098b1862e65393b55c55c10d512e64fc5895f53c1629f9a62cd3d2fc5a44b93d30e85842cac93337e5f9a70b556cd098d13f53c5995732e29c2d455d2f4f52b02be99a7e176176928ad1a626458aa25f9232160ad42c999974ac9f1b20fe26cc188314a1f4344618ab9430609a6a78a12422cc63c978fe25e344cd8cb21c2b56b17f2d6618eb4f431e3fa5616252850d2f0cb53d33052a9e8585452f2ca5e4a9961272254908db2164f8a7a4604b9322c45acc324215a6d8aca469e95314a5794e57c5a53f49c50c199544b498916a564bcab24aca299f1d668c5a96b18214c4d94342c619412724944d4cb12519c5dd4f077272644659762aeb985d8b10442d4bb89161cb192f2fd3f14e56d0d)))))))
(br 133
(br 103
(br 91
(k 8 23 0x39413cb51124b44292e26c5a84d17634c369421326c8bd0990e92f4278b32f647ca506997e22465843a325482a4d31761fc7709b16a39931051a9627ea896325a1365d91f236688689314844fc9b8b532e26e8d84d9ee5f48f8bb26214ca08d34340652cc4d86b4dca084d97a1362d91f16a1364b8a789b20c698f722c1364586723e28cab92129c294598528b50a553ce50b30d632ca90b52f44f4c39a22a64d92149c0da6894f16226c2989717e2843a45f9323dc116a18c248422c6994e5c84d88309750c5f8309a61065183b89e2d453cf709732c54ca724e5ed33055c9b0d21c4229312144343ba3e50c50c6126621a5a93b08b4b42d44b4992fc286aba4214a28cb30b3364cd)
(br 154
(k 8 23 0x4fc4953c5955123e49c564a714f58cc288c92d5b4909312d2262618232454751c447ca96c4172364bd1124f5410618ea9b8508484b92f49d852912344a092d1961a254ac217236431b8a161464689c51422ec30d690b523e4b45dab216a2a4b31b22e82e919112b88485611724682a42c8bd244308b30722342d4b932a50453c65d370b33dc4aca3196232be91f2c6614d90fa1725655108d4f42f414cb945411a6198914a21a5c912ba81a29e9611374349598649c52cb512b21a50d9114b4642cca1a5a286c385d58706b3451f12712e6582d5872a22a25391514446d3303730e4fcf70cd0ba604598a314e3dc6891a53c2fc4f8b336a544688b922a65c54a821862f4598cd364990a72ca47cca8892563644f430a8227e998cd1460465d85e99629e55cb30cb2fc4ccc488b4ec1b29b89714e50ca096329649c61c9f92b166ab89b8630fa2846c92b6548a9ab187594998bb30ce9)
(k 9 27 0x588b33a4ba9191193644a8b51272525488ca662ea688b8ac214f2c4264a10bb32c5c88a9523648f872aca0d90ac9f8a92d44547b072a2a43822d3f58c58d0d0b148430cd10a10e52d43dcb1a1a1729098517e1165d8659a21763b8d90b1454750b11724a46c8a907d3a57d0614b94fc8522a28c106ab96a166658e5264908631622ec0a82ca5a3642d4d10851b24b4a90d114e1448a89a1ca2445487189f1f4539331a427c549290c6296598d907d2c42d51f1a24b4a10d11522ae428d91d2be8722545e41aca90e32d4c893d25613f2a59f0b11525844ca662562a4d91430fa7282fd2b28c0d65a8a7aea664a28459ca27e5f94b07e5992106b2c6868439751961b44887f17e2a42cce50e626c2d45509b5944a9611326885f8d14c434425454a7e484868e51333a4bb09f30e49c2d4e52621ca68872aca4b42d4a29b24644dd0d0d1484c3175591512b222c5a9292c24b430c044159b325a4a53f2369b8bd12a464989970470ee6889f8b52863383643f8b54fc7191b3424389b94e27ea585e94516a38c348a7186938689571862d450c2293b0ee54430aac94b2a65153705626e3450d2b626eb48618974c53f11b13734cab94e286af88f82f4e538d2711f21ab1b0e262be89f95b4842d42f50d3dc49c65c22a6e95830c2da6e3dc2589514255c3dc9b0ce0ee3dcb091929662ca996f20c5383b8e610693895afa17eb193b4cc55c26c53853b6a2a9652a626e8d84fcbd4c43dd3b11b17a938938988ce8f84d91f1164ec428399526646256512a438544730731769d8b91ca3342e48514247c770b31854dc6148314b344a18ab97626c4c5631535f4d953ca5)))
(br 123
(br 95
(k 8 24 0x50427d2b12b254ac91926e22e9893d0774d42625ad3f4cc5981d4911464cc2a49b1192aa514b115a2ec2a541131256668c591314c5053b1374d52d1262c99518228c5c98114a1342d469045126258128ee132c896b31629e8b8cba6614f27ebfac610a4d8b2aee8689d93312d5049ea4209653c9b88137e5444f9812c64f45492b14f256bb92129c2ee57c9fafe484a094b28a28ac4895aaa26a4fda909b56c5c5371511191d445499152a789996e26e5553d1170752323e93727a8988a91b242554a294b28253c5283eaa2598998b50b29d89e87d085294e92f41522489b1625145e93d12a2ac53c64d590b15549893d28a408244754d44cc3ea7627a4984caa216a5b89593706b27a4a4b5334cb)
(k 9 37 0x196226668871822f4b5898a9e0b52dc1dcb34f4698bfa6613b21c968bd1b24cc3b95b2ae116c7a5629e282af9312d634cbb127059ab622c2988916a19c5488c9b25b98710621c2f4a70a534c4b83b89b14e2e52b25a4ec5049308715527a5948c96315549d4f26243425d3527624c25d331192f44fc9990d15225cb730e1565399627629c989761272cc4fccb12629d5f04496327a53cb705e10e0c2658ee27e4ecc10772ec32d8705ba96c782f4cb16c304831bf25c13253c7722eaf8608ce8984989696627689895a32b789e19626419a279662ec584505972f44a4ad13628d370b52763a44487313222c4b8850b32f45c8a59370e64c4418972ca4ecc10b31362624188b23249c5d96e17a5185e8b729c2d82cccd2ac334a08ee16b4acb69792aa4c43996327616caf94b1162649b9b24cc19a4189a97a29c5b9a64f80831565052b2cc8c93712b27c988991126c84b0e621c15a5993d0ee6144992b13216c5e9330e6ab86c8fa19a19a8b92710e4dc298830ce2a4998990fa1cca10a529c14b19a5855733e5045491907d53c1f58f35649cb330453c9b0bd28c2f43b8a719a6989f8539a6b2844ccd0b3484938992661569e9190b353c244a710d6acb2abe2fa564aba565c4a69352ca4f53f2f25848c95513f44c6c98f0970974ccb5133284c38bfad662c2cd5b0c657c2ac5984b30e5546995f31e5ac3184d902a785990d2dc3b8ad0610b5434b113f1361ca55a4e132504b09311122b4434b71664644b92a14207d124ab07d1422057d0a12445b9521362c53708112b24c9a8b31221d45b97a2ae554ad8ad28a4d4b094d3164f44f55f2622dc2851348457c868771522d49893515a2cc908bd12e24409c949562dca732c7f))
(br 139
(br 79
(k 8 29 0xad8851ca2cc948adb0a5b4bf8eb18252cb08a729e4d46d494961089484728539163041c9a11623aca117e34c8c85897a6345a53114f45405492630d314fc948bd2c25c4c593510d52c4fc989d24545d85b85d98638cb18eb2c229c4592922a34ca114546444d57594334a58bf09b2148c9571ca20cb18934cc45451557266958aba4e066abe8985091626e4d89895630415689ab620c1764da660cd44cb319f2ae538bf0bf10669829cd31862fd2b0b1166938e34b426e46475966186958bb29e22c2b6669c61c69096312b34cd91551534b45042ace30c125c438aa97e58c5fc55a5228a9684a48334d3f071a7ec38418ab29e2fd5b0bb14e34c599d616638c6995b2ae2dd7112d46434c898a797e2ac59887316166758bb0bd2525945f8bb1a6504c688a29d692be0b72529f89f9592d254cc594f252b29a131a2a66c95f4c434cbda561762fcd98d34dd1f)
(br 95
(k 8 24 0x8514a12e5b89526a34565296154218428a71224344a9150f615ca792b0b715a3a87f12e698549623265a82dc991362544884d8ea3262a535262b2969342464a09210aa6346992e26a2b8269022d42629aa2a0fe538749622367197a0fe34cc112e30c9592d2f40949922616c9f89b22a52c5a9291125c4438c12424cda906145b90a21c07242ab25c49a8d15949499a0d22a4599762ca56c3445da86504a58d31d25a452cb916546c2323a97a2862f48c8b910e71866a564989b8699621295aca9850d6b31e65d9f226106c1852ab62ca489931935dc2d6bb94f38c176668e358c172b28bb16269a7e1a664d2d16913f2d2ac9ab30e57caa8b4962464a0840a52126a19931d44dd8d08316624c3d8c12d51f)
(k 9 30 0x17a4fcdd91922627eab93526c9592110a2545a8c11722b4dd9af2b620c4733e29c971575fc9689317f12e7589f92b17224c898d627e4383fade02b4cd25c4a8bd2323046892b0464b42b4e934d1f0a750d8919a64c9596129a54c4a8c133e4dca196b31e26c30d2122a2aa2856f12658c688bd25a5fc4391b38c47c4aa9e0930d930a9f8c31c64b88f87f19c218b91a227e6083fa3617d25d1513f17a454618d1097304a10c127e44c3587b09719c4d8871062847591b55ca794b15f49c969661660cd61498977182226568899369f88fb1607ed789bb3e166c788fade09b1123b89e0ee8c8a7113584a784990e5d8898a11524c46682312a1f82b456d7561ccd997326899632f6344b58ad966166a789b8b287e4a46252d166226508ab1d24d8aaaae2664dd0d4fcc589894e1422cc86b3e29e4184fd1b2621824b9c6226b085e84b89e58c4dd3329e2ccb085e9760bc53a8608b1430c154cb189e09e0e4bd14243420ccfa66262558359a69f899aae116599612b6454718a724e0bd7f02aaac9751d29f94b1b22aa5990d2c29bade1a68c82963b8872a65ad371624cc948830b353cab8bd8eb38e584b58972ae4844fd4b44c44d430d485656544d3f2c253c4fcb31a64cc93afe1654fdab08990622459b0217a34c7595b29c52d19113157484748a723639415a9b9a6508869195bc44c9092738c3ad150b322620c931fc34c364448989412b45c85ea9e10ebd9710ce11260856846336558c89a216c25c4717b2b664ccd8ee2f6698e34fc5acc595b2ae25c9bade0774fcad8cd8d6b18898cd12a56cab8874b41560f97629e44c34c971c62cc2f47cb7)))
(br 144
(k 6 21 0x12e9e95311638ca58d32c64ec30c9717a1dc3e8b914a2a44ed3313b5dc2a4d10e946c4f43f90e3ac9684b9765fa7e256508d90e50974f5570538e349c3f)
(br 143
(br 91
(k 9 28 0x344265515441b97b33e25aab985334138a716a2545494517a26a16a5292e19a2f4688820fe28c4b0971a22a8688b52a650c6597625a5451312d0cd226ab8a72d6349710a78ee1524b90e25a1ac438b8a261a65191606b22cb595b26e64c4c8d116a50c5186695155c89a1a02634c3b89f0a922c9b9432e453c21c972cc344115411454d44d5510a09ca5885c8cd5d4344544452944d5630b34f455ca98b31621669b89714f3045ecd915358c334cb16334d590c29663389a8ba9a22247495219a34cad0ab14a5ea4e12e07c2c42243714124c5046b12a38c30a8a19c1ca2490e0970c2a09a329e2f46984a30a5c4cb874a9e38c53d1327a50c6d04c9a62d8a08d32fc2d2438a08ad1326683597a19c5fad62263343588755c1a474869932194548a1112185334ad14f06b4f420865156434598a115a2a4cb1c610e5f84c97a3f8334990ab22c698bd364166668a912a2845c8bd0a955c5f94a24e2b4718668ca4f47299918215a438891522946c89e97a5a866829a265d824c9916607c4a8a514222455834ccd5d4d88b517b4f45499912721c5e8b90652b68985a93e0feab8438568fe2545b0d305b21cbf3453f)
(k 9 23 0xc1264ab25c589512c64b453c6715a6584c9d61cc5c8a317a04299a19a949664645c8bd2c65a8668771623645e9a60fa4985a94a112092c28c12c65ac598a119a5448c889a9e5d8a112a544af8a92a6ac85da262d41acb31724ec2cc1dcab07f2d49699a19a3982ed510d65184d4b30d6758239260fe528939a668869875a4e64cb196b1262949b8bb22c11a688488d34f44a8a51372c42ccb5169172464bd14f0b32ac8703a92221ccb09f2ec55c4a52728624c2ec8b15a4c4b59d2538599c616a504ad93127a53cb596f26a0972ea868b18eb2769a8b1b6e27695aa22de3ac872862cc34c68d6354c3446c50d2a650d37059822b0e438ab31e0991523faee4ec4ecd30b59372649e8b5262758b58b51d634c988ab2825685ad772866dc8989f0b64983b84996a5d8a18e358c2ac5d8932a227c4c5872b65542a9631720ee698b50d6688bb8bb97620c5a89f15a34cb1a9e9f82b2a197128234cd493b26e64ccaa7e57cb496b65cbf))
(br 147
(k 8 27 0x5ea7e11628c598598d60ce658e30a126c14cad4dc1a632d4f17a38ca70e526e27c4184f99665c7196f27e1789faa21162eace84faae2ae728ab10652cb78ce9c64ecb192d50454c38d352a2b685baf626e252ab9ca21c7596e26e6185baf61962389b8b62acbb850a9626e428ad13626a52cbb9c613ea996f1b215916a1a26c94b4dc4dce31410cc558831424553f0aba7a22c5388930a2b44189b3a44d4bd1fc2ca6ac3b8cb2ae46cc993327652c2dc9d89e5dc67d5315a9b8a7b4626ab79973165ed6117b2a6af85bc27c9f88a38c4fd530ee26c27e5e95a9b95f2f665c970ab8fe554a98a314a394458d328a544a784b97a4b52b)
(br 175
(k 6 20 0x21a5e865b1e0cc970ee2cc668bb0b19964f8ab4fc4ad512a629428c4dca54ec4dd770a8932b284cc7528a5389b88114a464ac9872c652ca89a231ea789f8a713754c4fd2b31246428d6f30e968c796b09761c93)
(br 95
(k 9 24 0x1f4a0854497282958b2a524d44ace29b3262504a7a7621a50c30d3127a2f29d94f65c2d4b286b1122f4d10c893d0a64a4b194513632c339592d650d774cc61c86a3619634453d0d282604338a913d21c528bd13661c344999860bd4f4b50d316a50d9706592e718ad93146c4c53b13d44cb70b52261664b976098afe4f419c21a8644cb716221c5d9d61763ad2d07729e56c52c358989592150d30a32c50da30cb27630c5499717652d6916b14a52ca19414ccb71964d4488b299a0b24f8e309a0b532c988ea2ec2a4c10992e49493d0811865885494a9f860966054a7e34ca793114eb28770aa2049aaa60c332c3897526a54cb08a51d65bc8d8bb07552cd10a92ca5682588689f4fc9d98b1d21ac4d89d9622b45993514a28cb7a5616e2e4528492762ca5840cd355a41a53114f5042d2348ea13d34d1904513f4f54516b29e26c4891926229ca9085152294e913316e52c698ad0912e48c94508a2a45189a32e5897a1a64fc758bb30e4cc294d11972242ccad0a32f422434c754ac4fca28a31d6bc89aa360bb4fccb4b537)
(k 9 25 0x5a89b2d653c6185e89534422db108b2b43647725a17a65839a66142698229d616a1824395229e29cc792d0e61141dd5b08732c294672860ee35836465a7e27ea592d1a2898e314f236598d484527a758594ab88a22cd19532665186588725c38c25d3f5bc4b4429362785183587352c2a94127e32c3494517227e4b8a70c127e9984b95a0b952c8b07734c4cc4b83b9462b46988b30c1ad6f0408e616c2796f0ce5d45688d116116899364f8295591961532d6266298a31c652d5953c19aa7b1622c4fc345591168985e94f5142ec598ce0cb3344b09913e25c338bb16228c458d314e52c869861665dc689ab33e61c4fd4b09e62cd18e314e54c4590e27e5ac4287729654c60a7e2c4538a514616a44ca10d155d590453643448b17a4cd7f0d10b3294438bb1964cca90c28cd0b295289a7e5689987321a5142f5872962d42b4971ca304d19531c62248c8a70569b2458bb2c2a188683997a266508a708688aa58b2b624d4eb06ca9630c75a361c63ac2cd4f5bc7f)))))))))
(br 134
(br 123
(br 88
(k 8 19 0x2d4a08b5a3245c45866a7e29a6d8b71790a53a52513f54429433525182152aa94d0a91d22249d9255d4d28c13a429d7911a35c4f8bf362136b1a8a0772ea534e92b21943a9a60cb5d458d4512a8ca7e4acac94d1464cc5a8cb2762f4508c1544810d30ce2dcb913f2b2514a893226635c34c4acbf0d32ec898c147c2dc504b94ec5e45c99a26c564a106512a3a4bd0b52bc971591525549f9132762d45b941266535212721320fe5e9391262845b8a594f2bc2bc5e47f4942dc2fd514ec2944ece524a554b29d217d1ca2dd412a4152b6a564bd1b)
(br 68
(k 9 24 0xa7b1e16c9094213ca09350b9a96494a88668cf4e4c08a591b4d429d1712248429cbd97625e4ac8993525caf1351260569596b1022dca297e2824849a94f22e1229ca7e4cc9b83a83a9021a4488558fe4d415257cbf23228c3094a1ae3885d9b62842a2578bf3343048d0c126c3128c8472e42ec8b96e26e6785c9631dcb995328252cb588b9265f86125e1265a8cf11756c33cdb1422e65b88b9760ee2ed131ac29c5a8c112616c33c8315644c9989996e0fa266cb8af2264ac6697e1632fc668db45c551212c2724ba93504cae2d298d2a25351b55c1ae33c8d19a2845a9350cf2a451433c60aa25c4669211d2958c49c62265d8b8a6e15e33d5f060a265b8a08b51322425b97e0812a52f4ec0e29a8b71170fa608669322aa5085d987146c78a70a758c5e4b50db1765c8a08bb0bb4e56d1354dc5c52f0ab57c5482686d97651519093053a2e528a29ca28c9282b12a1265c8b516b26465c7f1524ec4652b16e5f865cb91b616a608cb97e17ec78579261cb4d53735d1f)
(br 58
(k 9 34 0xb18cd36cbb8b726657cb191f0ee0a4539c917e24a4ac9b2e41c481142244674928a72ea554a6af612a2c81c52b56424da90711323f85f4c3aa24944ad7b2ae46cd898d1994cc228a8aca58c488b28a132a614aa9571c45654d11f1762f4d7957624af86ba76c78244b92345952f0cd16a0cb33457891564aaa6a36a57c5b93b24a46c999953225944ccb931a2346909aa3e63ca694b1510d295b020b54d53704ad352a625ea58bba764c963136504999a129ab0857cbf07d33c6b85c99a28c4b88b14e10aa087f1022442dc8d26a6a44a933196988af8b92f629c9d9333125844088d4842e45389f8d632c9d88d18b4ccc08970aa2544085c925266508b9a42584d30d326655c3f8af1ca1365b86995115e6785b97e1364c86d9961a64a846c992ea132c299a10a5d422cab9725e80e58512a2be16cb1aea488285751b5624b0853d1f5448da6a9c855c658b71765cc498af25e2f48b87129aac8a6b12604cc8acac214ab189713711632c5ba6229ea88d88409853022d49b8cb17acea660995451f12a14b2d5351171ca146ba8bd4e519)
(br 48
(k 7 26 0xa52f4909331b655c398a315e2ec5f4ba9250723e8e50da5c9350a217455c9985d1462e4a10bb17a468509962324a89c8a11662ace89b50b246c98897172504348cb24426a234bd1354e48c85d2425f4e90b916534cb887f11a2668c895282164658e95e42ec658bd0a233cb50cb1d24081a4e9102668a28cd09b126334b90d72d45456b0fe38c25ccb0b52044686ba6a15e38c5a8971222046597a45c99)
(br 168
(k 9 24 0x304129753043890a514aa8e50aa25c9882924a6a4bc82f44686d1824c8608855142340908b5545d8511ca5c83949928a1544b9310e26a45d17333a634da9754e4928d66842882526225c2a865352624cd0a284c8c63597929e1942a9653a225c988bb2e2085191323346b08b46cc486d1664d4a686308216f264710a21265c8a71b61544b96a0e50936245b93213253853b9226aa784ca662f4d085528419a4c84acbd14258caf9390a08228f81294e68c47d872f252c6b1451541f4972622d5590992764d48d89daf219e2fc5ea7e0bf19a35a6625c2a93111a53416e104508b5624998930ee26c8c99d24a5343885111a16cb927252899846885159294b917e1b43f859059174565192e24944d0608e5464528a12041f435d1915e2949a9412c2494cc85d31212e2ca514d70f652cba9250bd1f47285b99a2bc2bd410e526c1823f8af3129a9322f29d826447d733127284ca6a634ba85517a1949287d2629c844c8507f5fc9989c8fa2722c83e93954ca11332825cc9293b33c176508e514a4c4a086d2f651440979234132578bb2763346086d13b2d49a94133a29c929552ca55d1b07d2660924c99d2ea17e928a10975ec4cd651334ec515130b71b4264a28a730444d3113346c265570ac90a6682d9762aa578669ca29a26cb52e439)
(k 9 24 0x196485590e9504e508a19d3124c5590e22dcc2971214699a50e94941a4ac9531b624cd28b730a26c518490e91c5391753041662dc4bc812943a4c1136a281a4a52e45842e4388c1102a29712821941a9752f43049b89b9022f5190548fa38c2a8cd08a494334812324e42a42bce52322345a9320a72642dd452422cc579550b7164a69310b72e42653b0992345046788d12616a998ac9322dc539251725484885f99a9c85fa321521f4299a64282fd6d2f62dc718a514e36c234d717616e928ac99a624494d30852e59d09b97e2b25c93b262584295390ca14ca09250ba1a64885914f14a4cc2888112619e5dc8b08b2dc2fc5914130a5d48d14e5484c4d316e1fc14865232174409250321645788a125294ab94115e1642489b1721a62e99a26af24d4232a29612f228a978a2a7665c38d4d2aa22ea59732262b29b8999174c462458d3153c3224bc8b8d35643699934a5145da7e2625551b19914a928548cb18255c8b91a97a66989451262f46594d1574d44d51f13564c4cce30b9334899370b94ec6c4aca7e0692a45ca4a2c2a588b853146554b594f26e464ac9455cc14eb08e319a2dc44cb946c250390c15549b95302953c3a545133534285250995e5711160aca7e2e48c8b9a968b94d0a64ec9b89b8d2a2e45852af217345c5653f0a653c518cf2f2b183692e08b4d49b94f276305451612629981c4a546c18232ca9234334328510b2214468509220eed88c12f2b8834898b122fc6694b1335c52513565))))))
(br 143
(br 153
(k 9 24 0x2a23344bc4bcbb8c10d2c79a50994fc2fc8cac624a1768c9622323893712a24a256a896326e50c1a4229a66685f9521a967d4125c232cf8a8ada9c88c96960c272449b633e2ca14aa28a2a8265c515813324fc970894e4729d24b8bf28260c749b527e0cd5458f38a684979991a632c1524c87116a2147489524c67d6b09792e0aa5f8b11a660c9f0bf16e4bcd10b71222d44fa7248c2d4449b6197224489cabc86989bac635c278b1a2e0e69585e52f3064f8da85baaacc82ec5b896728929d62da4d4d29972863ad3f1b554434ab49512821cc2be69af258ccd0b731635cd894116f4dc2dcab9263ac1ae3fb4e26e53822a7236666caa9a32da5bc35d6b5e456cb69833164e4b796b63c4ad9713f45c34d2f67c22e398559ae27cdb0a315f2fd3b15f1ae4bcc78c891935a55c9f17950458c7112b29c35cd30c79d29b858cd317e3ac57c7345c2e4334a51563a48b8d30965b92e3585a96915115116e6b4cd17a4c94326a2342f29f8b72a460d630bf16ec884cae217e978929b609a6982dccd2a25c4978db16a3443e9913044944fcaa98221469125152588c89451522ec394c10ba1829a8951624bd190e513251424cd71414fc505170cd58c2286b8c229c509253a481)
(br 156
(k 9 30 0x13e9f8eb0b52321fc1f5571566b8758a62f65b8e32c61ae1140ccb32f21ae5a85a96211a898558a626a35c8b8b716c1dd2516f38caf1351132dcac9bb31e2ccb798716a0cc1b9761ae4fc75a6e15e2ec9f97e2823448b8b115b394b18acaa222e9a83fa4a6985f89517a2e45a8b7386282599170ab8eb65c750ae14a2fc1b4728b51d4bb0771841dc2dccd0bf36c890b71a66b87591922e2dc4fad62ae2dcd10b5aae8985d8bf15e2cc5b8d733c2ece31972a25b53f0459572c63ac658b33343acd11a61321fcc10892e41d46683f912508458658fe34c6089a1ae3085f89f96e718ab9971a64fc5f8d133c0ee698b70e2304bb0611631d4bd624291a12f22cca715715722e36ca291916e24c528472244889a8ea3b8b19c65d95f19620c2dd6f05599a44c749734fc0fe2bc893422dc5e8951691d4bf1512ae758509892cc2f467857aae344610b329c3045392516a184d718f0e26982eda108a4fcb695f2c69b8294bb15e25e6d9a109134c5b86899a1f455c7128214a4a84996abc8aa1d25d428235d13544718bf0bb45c154a70a54dc2a2b18ea1221fc5995726e0eaba8b514633ca298d56419aabaf217919a34d9d1662541d5d514e2fc748a31425b823404ca50132dc92ae61822845505529c0a4471c614a8b852852972284a88c20d15cc2c88b16e6245188d1061b4508ea268718cd17e2346b83e98258b6a13e06758cbb0fe34c58d8f18f12c0dcb31b62b257c8b15f34ea18b1a7e0b193e5d8931b622cd995f14e8b85389f5bc2ec5ac7367c114bc9411164fccb9172e624c4fc9f3ac282a8a264ec3045f96b16a28c5c8ab0531c45388ba3234cd713f26e1a6b98b5ade14a4d45a9451caab93b2dc6b)
(br 162
(k 8 30 0x4dc2e4898ab1620e30e4995e4a78a89162f444867972594ba8499625b824cb72a4565170e2926594c79cb26a6b8c49592541fc264452fc5649a9432ca7485954326ad88c49592ee2a2929370bf45cba9b15a53f1355c41a2458e32a2b18a8abe26a8c8a70a09520b65b89119a26ab48b917b4942345c8db1821245e8a72b2a88ac9934dc49468889172a184688a29e4ec2f5890e929448871464bb0b19790e34d4bb0e3564ba8d74bc1191221c4a51345494112a334aa8a09722f6b49590a528656c9193f3025c4b98910a534445ccd276b2829ca51931f4a08711262544893b30233429925116116aab4223214a14a5f9725d5510a719a2e48c9ae0bb5c4294b92b22b28b852a32304b134c126a893f09f6c424c8b19a1514ac8c9ae10a2268b8a716a60814e0889713ed889322e6984c8950c22d48c91317629c6b8bc9d22344506089a5445d8b12fceb)
(k 9 30 0x13219a388a916ada9850b15d45c8c2aa6724679871575a4312aa88953c16e1c47510a33c4d56908a61c6889a2b6928b18c223417a5b8991fc50a6e6ec299870991c45d99507116e5dd252c61764d4449522e6308a99590da244b9916312495970399576254f06797ea18398eb14a33cd10770b75a4a797366432c5f9591d2345811ca1894d5a509329e65cc791ab285d5891595ec6b8acab6362a7953382654cc8ac97b5544689134abc8245591162e43e8e91171341a52512533c308ba9622d2759a606d24661cb49991c62145aab21521c87111a154b99911656246b9810c22256d12505baaabc8c11323a4e08b931230a5e4ceb32234604e50896546c56d26a26ab4a8216a09fb2e928a5276bc8a107124c2d4c12ea13f1d6cb8cd63c5383353f1d635c4b855ccd162bb8abae64ac12e3887f644608a72862cc65c8d0cd4d405e3f93b1461ec4687163c3ac958931461669a98f14e50c9285ba76359322f227ecb8bf2563341c5350b54ec5183353f55c538388bf1ae11a449262b2a18bcb4a2c84fc44c9716228c305572245b8334af0a52dc25cbf26a2ae519321826b8b63961250fecb8550fa214c48db13b29468af25642ddbb08d4ac3ad8f28634a9a8928c11c4538a3124564a18af29e4ed630929551ca1c4b78cd1574d4519630cd184334eb2642a8b291a36c4517534c0891769f8ee4ac56d3518720cab8ab0cb96e55cd714e2aed28b312658c2cd430293042f43a8cf1763886789314e094528b10db2148d0972d45046b92b26a36c5f8bb15728c33cd308d29c3958d15750cb1851a762d46b2e461c1a24caf25ac5394f176114ab9630cb9b62fcab94a16eaca32a892f))))
(br 103
(k 9 32 0x5349a84a935504a994527232e48d3b0b54ac4e44ccc1a6248c749591ae61cba88b15e6242d4c69330b7334ac85bcaf1a69589c9462465d8990a33444ccbf162a881c4555142ecdd9752b25f5730b71462463193b0b31dc5d86b91611a3d85f8e61ae2fd8718711c4d8589522da74874aee2ee698b294e8da9e5c9972f65bc3d8a311670ca68e305fa3656ca688b35c394832821ae9a83b9a229c4ccd3157564c385296e2e6c0869ac65144b921286bf829474a364ccbd8c1ab66b4689970bd4acac9430774ecb7abe2666585292617b6244cca7ad2256cc9810bf5e49a8510d22a448d4129a26656ce91412464a8b9b062f225d7512b2b616299a422821ae528d629e29a5a92517a344998528bd5a4550d730c5e4a092526a2dc66a624e42e46185faea60c669731a61c49095f12119aad84b84596e4d97729a17e5985b8992c45949a9d214155d23165071544a692116f2b69c8ba29a4c4a08e94ac12e5c8549623341ccbf1572cc9093b08530c2bcb535d1b05514f4acadab29f89f8a0aae5a4a69310a0b1a8d9351192242f5451730a156d3914129e534519432a6634a28b9ac6d08908ada8a9d85055716a54c9295929a4e4a291927ebc8b496f30258cb69350da30cc184ca7e534a9853aae50c8c95928ab289599614d55c50d3116d5945b4cb16e23632d5f2321422ec3b8bf34c284c316327e5e98f09714625455d3919650c4c8b29d2464454cd370bdab61869c98717e2c69b8d32861ca34d4f0c332c4e5351572f24ec698bf2ee50cc394d4fc9286ad2526a27e6ba6616f4dca994f24a34ca194e30e4ec6b92b09755ca787714e32d4519326629c5655719628c5351b11b35c3452515e65c2bead94d4fc25cac9772ae29ca7a624656511b38d2f)
(k 9 28 0x141098a2e2a42254129e3a53f28a4d49d84bd174dc8c857a72484a8ab62ee2dd231135e425c531962cc2d65553b11630ca08b324a50ca2897a725649c925172a88b528a5045449312332c5559917a284c08691523a4aca7e12563d6512f16aa69632421969b9172c42ec2ed3b058a2654c728a32be9c81108a4ac2c9192ee58cbf097a2e4846586910a24cbf94b2be4ac6b8bf29c14e0cb29d7f2fcad839832c5c96e36c4c8ee095102234cb2c41dcc311917e4d8df8b158c3042dc7f2f5370a74ac62c5e866ab6664a192b13658c69898a7e20d4f0cd262584b78eb2c626caf92b2fa19cad94314e4986117754432e0a91623b8c7a5e29cbf34614c4192b07716c4d94355c6191205b94e5dc2a5572fc4dccb13758c2dc978fe6044a8499122d40ee5b9821825e8cd0c25442dc3fa7e4281b65fc4913764c8c96319a4d44dd311554bcb09510b950c32d2b0cb494214b72fcad92e2d23a45d94206999a5f9973761c45093713717e52cdd8712dc58cb10a727ca688d9062be4d853ab62ae5d8b296d2824e4b084f23255d6f1574ac2845fcbf2562aaab94d2626649cb1e1375a53f155286584a69394bc52c2dcb90b729c508e91412c42ed392f51705b898926464bf4ec334558bc9512c4988a316a30c2a84f87f27e608bc94e0b132c539a60b14fc298b52d2584539196042c429cc14dc29ace8a6aca5849289fb02224a89316644c51705b2aea7830d7d3624bc55c7f46c27e228588b634c24cc12364849b97e6ba660578a9a86539351464fd2f0bb25c5b8a12e64ec2dd1316f0b717a2bd510b753c508692da18c3888d1365dd1b11b48c1315953f2664bc30d811620c1594bf28a2d25e8b98b74e42f4b2ab217a8c85598f16612e5094e27e30c8b0ab302594bb45ce3))))
(br 137
(br 123
(br 139
(k 8 21 0x4d97aaab16c993114b1d4a29392fc64c3aaf624c5645d931464515251451194e56b0971ac184465252cc2f45d9420fe4648b09f5f42fc2fd531764fce30bd2be4e45b4b32344fc5c55f1d26684e4a09665642793123e18c41889132284bd887172234549b227e1562e44699a2b65e81f08e1126946506b5842ad4f2322bc6085788b20c7181846b2ec19a9f94f26c47c9897e2ae52ca293915e2d49093f54c20c438bb31607ca994b0fe3648f8e35ecb7)
(br 114
(k 8 28 0x264b51fc5182e95e1828c8e907e4c48f84c9660a126cc58af1661ec5583f9511f48f97a2c44a48c93e10a2cc40b2a17a5c85e97633417a3e97e0992d43eaf21023346109b2b20fe5e9160cb26c2d4a8a7e46427d4b09f22c5d93b24c334749393425b45c8b323228c5d8c10991025e89f0b52fc7105988b154304992f215e3a4439872f21f9731021dc988bb48c2845793b10e2e45f8c104a3129494d2625485a97b0cd26427ca11232c49d8a91725f5250b527e53c5885a84a17e598224b51c42f4a90a94a4308719322be6688729419657ccd08b2c44c86717a24c5485e8fa21c24cc12da2948d)
(k 9 28 0x1ccb705d96e63d7b26e294505592da0e4d29a332a13d2dc9696f2525b4548bf0fa284b313e1522dcb50a7a5ac38b695f5f49c82f53d33a584a696f34a6549d8a0a524c45057d2725d4529872caa885a93b09b26425cab0fe2442dce30b624a5d9322b44f8930c20fe4b95729e162a08bd8a12ae24c8d07f2445f85b1822a25d96d0d926c1fc658bb1365a96618217e4c8b916a53c6148d1f43345a8610fa2945d8971224c4448599d24a86c8cb1262f630a59a8216e568ab18553c2ccb535619a9d85892a26eb689c97612a4d91616e4c42dd410912fc53ca52460e61311fc8f996ac8a798f2462d44988b10e2dcbb0988fa609521361fc6589e84e0e626cb705b294918a08e91265ec5a9761d2122458bb0fa25c4f95f2ac2dc918ab23e7186c850932ca85447d16a4e4bf2f53f16d13916f2fe9e85faaea889526e2a56b0be94553c2644093e0bd4f4b50ba2a42bcb72628c8ba85753c9b1265bc5b53f1722da279a332a1965a98728219c5589734e2fc5ac2fcbd93715c918b914a0665982b9b21326095207d3048707e1155b45f93e28271855c4fd415b4ca96f35c1969f8bf4941ae51466889196b58bf29e21c9489b14517eb88d909f13c10ea78fe2d6e08a7b322e25353f0570fed185546c846932ce8d7246a085e8bf61c27cc0a4aa882f4bf0e932c4998714625cb78d715727c5ad951952bc10ea7a5a28a1f9252628ca560b520457c3a5550b7364c58a12f426c5f8b72cc57c4fd971c64582b8871722825ea6e17eb78458bf15e0b25a92910e2dca90a916612a2b43b9962bc26c5a91607e2fc3989eb225e89e0bf26c5b85a9524f8af85983a9720fe74a82454b789f14a4682f49185896ea09952de0fa5f8a52ec246548a535d21)))
(br 107
(k 9 36 0xaf16517e3f9531724ec308549162824486d156304304eb1792d42a4a9a629f96b47cbc8b715654c5998d3424a51f2da4eca092f2d630ccb9375a454d1929a584af8a9a721b612a308b32be4645498f0af17e4ec4a8fa0b747d71186ab84a54529a4c49293b25a4e4918b913f2dc2a52f2be30cabab6157514970668a116a8f8b91862642e48b11f11f2044c9533ac36c9fade57c97aa228a22e49a5627e2dc4fc7f12a08a348b917b5bc2a29f9533ac9b894a5a57c54d190814ac7512513f2d44a9532322e44c9411864ad3d027caf45c2bc8b30e50c5996f2a65449b97f52c45cab8931433acb7a4213e4845b95f25e51854a360954fc282495515c43a4810b513294895a5e24a8c89eb0a1b64aca909730c52c8ca2e13e45c548b915a908d88c10a34b5371411662868b8a90af4941fcb52be15ea982bc4389f17e9f8cd18245c178b326e2b4b725a25c51a3e5885a9291462e42d49f1512cc6552b11a27e1b6584958a32423e8932a42829496209f1fcc317b256b58bc8c34bd151171372ca5545a89322c2828ba9616e9c91525a28c3396f2a216eab8449562a29589715732c45cb90b722e8f88b98616e8d8af97b14232c264b78a550c918850a08fe498670b756c2d93b09919145c24d5f27a2d42cccb3ac24a59a3612655821c7f25c45d1f0b51175c4a09231965785791b09430aa195228230d2b06591515a2ad5f12650d6d08124a2643887d256a8849857c5c56522c499430725445c8a11025b87d1861264b8b222e16e988a10fa2644b8c32fa48c4c57915e22e528b6a724f4a887522a46a7e23628c619234bcd9)
(br 139
(k 9 26 0x2d2224a997125e294c79652aa0d2ac8989521525e844982584a689fa8a53c605250a94b450d572bcc396308e53c9b98f2e62a44597f2de4bca2845a5a1364f8609d60cd18657af628a504b48a90a15ecb289f2624ac979372de5cc7592e9486fd293525f4928499662964584592e3a4989394643ac5784855f25a494b098d1255948c94304763c1799f0a12bca79764e49b88329629e598bf2dc19c5ccc99b656c2dcbb28216ea2b122b2a185d9629f8b19434e42fc5b93e27e6bc5599325e67c970624bf2e64a4a0952c396b0a1a7e598558c394f2fc6cd5b2e662cb5aae05d8da5b8bf4b42dc41af612eb78579d611264c5088d0bf36d6d0aa8ac93e494b2a8a2fc578a2aaeafa3e131234a094535e52c5984ba864a42357f26e106a796f08d47c1fc4703f9763582bc6192e5a49893924a5945e8e215e57ceb0bb1664384989294a5489685ea7221c9b88128a8cab62acac84f15f1dc499653161567496b11f5ec1ac9f9d627e9883a4772845c81755b2c6598bf88b26e0d68f92e0a0b7e764438a14fcd087352c1692ed1f6343323f84f2965954f0bb2969485585c53f22c830ab0bd20c5c8a12863ac4b8932522d4af2dc176578cd1723444084726e50c9c8c30ad5152f36427c2ec2eca113727c3585b05ca625584dd652de5b4db0971f53f31e16e5eca2a3e21c9585da9e13636c8b2324bc4643f9291324844996d2fce3)
(br 143
(k 9 28 0xa19512f6494db2b22944989911611624613f55d7336c5589930441814265aa23044c93e286cc813e729964b8608b11462ec4b9a70834f4b30544e5304b91b22a227ccd04f857b4aab96316a0ee7297a12e132ab8cd614c785d89687527ea0aa61ca2d6ababe14a1764e45c89714f4bc518bc9ca4a457c3fa62ab98f30a54c969a20db3522d47296d34e4f95f31e0fa2d48a94230e45943276176928578d94b42ed531462cca90e52722ed370e51a25a49e8a31d62a421c36d572864f43b89938a5a460d592c69f850cdb6640fe5ad511a72e4548a0b323acca96912d2d2598759571dd9731e1ca50d371930eac285457157c21ca193f0ee66cc195f15267c4b93b2b65bcc796b2c653c2cc9954c099286504874fcad96b27257c4f86daa228c59953494bf05d9a2334748a930a3045e8712ea25a5789916a2be4591533217621d6305a894951345570bb22c9d835a8638c418bf54c25a5da6e2f6c78a99662e62ae91891ab22e6d58d3bae58cc786b2a266c58ca898f08e565b708b2e6a98b895750c55c9717e28a5c4929313325d4cf9692a22d439959166312cd892ac65581cda736e2fd5b0cdac65a4c79432f665937068943564df9650d14dc5f8ab16916ab19931655ccca83f89f49466d4f1ab2e24c49e9692b22e46d86b12eab8218bb6cc2fd8f65c312db8872f22fc918a8b2e9da7e1b754c282688af262ab93728cb7)
(k 9 31 0xd11365b9763ac668ab18627e2bccb143614bd98312a3946daca0c32f4688911023944a8891b6ab83958724a5046892b28a1fc971062cc2f46b24205b9211216aca78d11062ad3f0d116627e6189b15632c2dcbb0d12a450d452a23f97b05da6e4b9b260c4a8e51b6bc81972dcdd9854fca7af25946083f9a225cc185712a394958db21c2aa2cc7f0b726c2dc472325ecb69510b20d15647596d0ce5098b18b14253c22cb31322ac618bb12e4946892b364988afa8660d3d1572f2ad853cd12425ec958e512f36d290c3077174a797931e36d1501fca78b14bd572c66fcad853d2f27e6fc599a332a5d96b282494908d108a9862a49096b24a36ca08d12245188b0d6232a585a9d64f8948a91723045e8d91d62ec5284b96a48d6f0b524c32eb19232765acad91b29e284c587d2aa624a896f2565b4bd94b38c1534542a25647d5e45654313b2945b58f1435941525055756c9ba7e2f29e8a18eb4a450d190710db4dce313f13f1c69084729e2f44c9251a228cb715926e9585a8c393716ea08bd1865ac9288aa9e22ac7830cb738c36c5913750cc28a311548450d531574f42dd295542862187f2dac585d9510d24f4b58bd14a484958b70b738c61919252988498a922a22a46c9896e22a95898aa2176729251373445296b29eaf84ad152522f4544c334216ac794f24a0b92d4db07d2ec53d9714f27e4389fa8625250cd10a8b3a27ea19ca2762f2a18c3a2a57d530c3976316ab8b12ca3ad1905e55132e60cada2a63c1dc932322c82c9572aa9e8ab95331e2a4958db32e495311434dc544e34bc2c49b84c939544a592d13f3ac57845146344504ad93d2325d8cd16a494335292ccbf)))))
(br 155
(k 0 0 0x0)
(br 139
(br 143
(k 9 27 0x57cac8fe3041f45093126624460993166494459522b25c8871b21566685d8bf2da498bf1d22d55f1b22f4aa88b26616c4396325e4b49593f2522e45d8b6952528af8a908ebd8e315909714a5f855b2e4e41d88b04fca52f4d906b3945a97b10e2526085b1762726b454d85252504a78e53345796e1c616c3587714f5b4c385588e20c958cd28a6d82dd591b65d4c08bb17e5b4a29c91d22a4b88c48c7b9219a439122cc1665e9b23124cd6515f27e61d630b1aae21ca295916b53d390acaaa5053114f122514b89872824ac504af4553516d1ca16b2e6c9a722d4c09752662b65b8d28c08bd594578612da2244397554c24571166262718959b615b2946d8c13522ed4518529e9485e93922c53cab8b716a604ba9711026ca322a60ab1dca99590ce2944fd9713e15a5b83b8f6b188b13963c4bd190ab0f6a7816e5dac6538a79b629e63d2b0388a753c83055ac6998539332a658d7707f07d2ecbb9550f6294458930bb2dc4f8b6326494cf8832ea4b4c793f0f65cc3f9332fcd3)
(k 9 29 0x1591573343987d136244968af12616e25c578b30f61662a4609411221ec9b09b24c4088a8a72724f849a6a2721021645986d2dc4a8a91814d4ab0b91532a49c8fa18b625292fc56c610b322c5fc669b61727182dccd1572bc3b88315224c3349f25e54caf9350b729d7b0ac8e322ac9ada8a87515e17a6089a8920eaaa89ab2e152598559731322d44fa4e166be89984c97a508538a123436c3993326c55c4bc9894136cb907f1352fc5e94d2667488b1353342f46112d2c44d4304bd38c2fd990b117e4546d9355b42fa284a94a42f57b4ac204c89812522ea989711322c4c497b15a2345645797a20caf8529722a45b9b203894d1523e85e97225a7485fb7625a4192926295825cbd0ce1dcaa92129a22c559632de57c3f93f1ac4b57107f3645b83a94e1264389794f13e3a44392d24e57cb19212724fca10a9594d30bf0a92bc2ccc69222c42485b0da1425b9270bf34c244b90bf2d4bd89c9413644e49a89a97e204978b329c2fc939c62726344496115229ebd9b61a656d454942cc9085497e2dc56d591c6514cc92d1314e44c5291a624c5e8892ec2ac2952d1c4b18b9162c597d24a22c5d8b59c621c4b8b194e5341a6a589f12e54c9a9390bf53c565b517629c1f5451625b4bd07f0a753c4588712620cc08bb0bd38cdb0a29292fc97aca17e5781f41358d2f44496525255c588af5cc17a52d612e65b84d438d452fca996f2be53c1f45ba5a4bc25d4d24aad81fd8b36429e56c9697a2bcc092917638c9297d2ea5c4b095905ba5a5f8db26a184b305347d52c3953926a4ccb2859a8a6085d494aae6042944b89f152255652e65f4b688b1c614f2fd3916534c5986129a36c498d91754d5311311123645684d10e2643589116e0891f4358871a63641d4bd16ec586c9664a4590b719310a15e928b72fc304d3126166be89c92529a294890c23642bc8b3a519))
(k 9 29 0x4bd2f4d4448d72e246ccc9891521667492d09948ca29290b5654aa83f0e533c53d7905cca7a7a3a4b325ea985ca4226a5f871b0e27c2e44c4b595517634c5eab25e4449450d31726d92d2522a44bc5b9d22f2918939234844d4bf13e5382657929e654c492915229e7495b13e2fd3f1792629d82641f55953c49825ccb056a9e59895346484af1b62a2264bf09929e4846d9361892645e891242c38598a718452cd714f0915acb90949322e4d18bf4fc4fca78971ae4c45692107e4a45c8a734c0995654f095664908b91b635d2f0264bd15e4ecaaad636c6b8bf1a64f85e8b91ae4a42fcd3654132658b932a2fcd185b29e284908712245f443858a9e6943885596629e4c869a7e65453d6b276484a90a925e53c284992522fc2fc9f0a92e420521129102ca84889b2f46bca785e93e4bcb98af3462e45f883296ac96a13132c5ac9909934c309953a42a45e89b1222e4d19232b22c4508e926267a5611b0fe599ab176166a798117e32c96889276674aa8d70e55e4c49291521f44f93f5045042f55114509f1fc4fc711532fc990cb2443955f09127eb885aca09324680e25eaa25c85e8971413045f95529e224b70b317e61ca78b715e32c2844fc7d33a2bcc88a730e084c1159244c0a6a0b71a45c8ad2ec2e4d704fab2988c482f54126229cb91842829f8d75e42b254cc8957256604b988d1f43045e93d5443096d16e4c456856af26d89e9312b274848cbd2c6146c78db14e254749792e26981f54f2826945996337e1149793b0b34c4b28a794e142488ac9d2189504ce98d1d2114b696564ccc8a099325e2442ed3b29e2cc4984393234d7913b5c40e8b72a45641323f982204568bf1225e46b8cc97215a2388912a2b2548598a9182b885543eab24ec939712f45e4b70b90714d4af95117e2f4bb2d51f))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000005004400000000000000000000000001, 0x120c0018000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000005004000000000000000000000000001, 0xc0018400000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000010003004800000000000000000000000001, 0xd4418400000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000400003004000000000000000000000000001, 0x100d4418400000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, true), (112, false), (106, true), (136, false), (133, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, true), (112, false), (106, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, true), (136, true), (107, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, true), (136, false), (142, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2.result
