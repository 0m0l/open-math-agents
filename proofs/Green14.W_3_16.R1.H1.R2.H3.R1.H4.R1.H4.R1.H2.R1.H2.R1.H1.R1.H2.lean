import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000000004005000000000000000000000000001, 0xd1048080000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001104004000000000000000000000000001, 0xc1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001004004100000000000000000000000001, 0x1c1049000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001004004001000000000000000000000001, 0x1c1049100000000000000000000000000) :=
  ⟨(br 118
(br 99
(br 131
(br 104
(k 8 26 0x4944bd5f28a11496983143272604bca3a25e61840a763125b89692b29650c818b72a6254998fb1254ec3aab212a5845b885122624408a5272a689692721e5145b9391864ecb0ad221e30c458390fa4ecb08b714a47c979891022544891b24e24d050cb082922224518490a22048e82f92b1161f4c142c32c971051fc7793b16e28628ca50a511e1d44e9390ce20cb915e13f27c6088b1063dca593912a54c4b89d15e4ecfb06740c4cc9d91523a20c5d89520a61a822b22dc9290322a8b939564d49d5322654c297d2f242cde9172aa664a488f1025a4a09450e2214b089513a4684282e4a320a6189d152186498a70a320c234cb1de0fa214bb17e45d29)
(k 9 35 0x274858290ba1043087123e3249e91b0ea2ec578c322a2525c84514d294ae895149425811495e4979690a9952474b29771061449785928a174328b90ea3024aa721529d8a48fb14a4a4578cb1765a5171392345b9590c30670154812e4a30fa2bc18a5a17230c4b89311e4e84797e40c5d84b48f1442bccb0512565b85292a2ea4683a8c224a148a68a52444b42dca51de1f446a720524285d04986128c2549f15e11530ca592b27a24c9292d29a26c848591f64085d9221125b929325410549172769285d90b4b44988ba7a1f628c9d1961466189296e1525544a85493a1765b8621752048d10350425ca089316e2146b8bb1525288b88494a30850d1711a48885a0a24a9c85353d2724151b0bb24a3ec2a45fa2e1926192f1de2365b8618bb5041c4cb0c3525290950a92ec5250b2722169789c96e504878c31228aac213b115524a6a16494494a50592dc2285ba1208b27c3093b5a49c8a4a522545487122e568498af856a2a4dc9f92728a47cac85122e2744591d172859091961a432c525270fe24caa91f22e50c28c7321e42441812635ad656d031160ad18c9b1ee4f8ac94119695807528c9f28a4dca195327e22c95a161448b88b8f24f4349f60b22049793f2565848791715951505007cd295742ca34ec6941f49791f23a1e4a29372664fd0b2122144193d13629c8287108a164579862562122c96e24a2ce8e90514930d3908146cc1))
(br 125
(br 97
(k 7 29 0x23623e69a0a5249893d23c2e54d07e23eac96f0951742983f8ce137414a093613a388af89085d1562bc4ba0a60842af643c40d470d3182968415215b42bc8da861a64953b11b4a42e4136909828a88290f42c47c27d0b23619c8194328c4dcb28a328e42c8791523442d35)
(k 9 28 0x11f09693326a4c5252928592110b43c8a8568d204515a5293504224a85a2e0b92429287110652481034aa60ccc488746c5785387f1361964384f23e3449d89d1662bc5c8ae11f192858f72724848194f1ae2bc8d91528c594a48732622ed1b2ea4548287d0c222c184a302e8a92b22252145c51d8b292344872a615c4a88b93a25c4d8a08d1102584a49592e446c5195926252499aae11b2b4cb0569968585690f11220448885196538244872bc8d0518ea49c419470fa29c4289b10b1a4c108f93317b4dc57d293125b42be92a5660ca288d41456890ac24c49682b4d32da2a49992b12a8a84949fa2aa18286568a728a59c9b93f176afa6a2724cccb16327248527022d0547d4d0a9a423050f10f26620a9c91512a4d4818cb0c14b49888f9394a493a8e24a204489312da1fc9a8c124e163484ae981062324b49752925645c8d110215a4589120615a22c5c982a185688312540ca692d32c3dc6712a24e828585211525da2e23e2ec2e90522a19c4d88f0f2234649711224c4688951a632c07514ca30aa45ca29310a3274d294311632c429151365c4c10f710e49c8b95a105494489528593e1412ca5d48a84f57c9e87f094a36428a091549446c8f842a4aa992d08f90a4dca493113e594a095925a45456b06146b7817d2923e49cc19752b25943f89f2824549695726aa78519032825bd770a9a3ea688fa7603f9ee4cd2525a28c4c52742c54c858411a24849d94f16610a8da0a28a1a29690527246c908a393b2a681851a2a14619d4f3041ee2cd1b2064b48a90507f484a49590574942346707f2a49a96503f9668588588d0568f84a93e8b8519152bc4dc8a95f0fe40c35d17117414455592724a41fc99a4211517d3b0d11212742b89525a8d8a088d29457caf32cab))
(br 123
(br 133
(k 9 28 0x5050527e2e4528a94ac998ab0c14dc5f94b2be23cb084f8a0a5651ccc945102122a58529ae9285989b1263050f1412dcab8ab17e4bcad8c926e54d5929657c2088112228caa8cb286968564ab9814951d15f2864ec9798b199146514ef23a23464895152344a995d27e5c49a9555e42143bca192b2962cc6ba4a43c3051d0c12aa51c6b92532c304c912a04f90252d252a428c6111d235491471ae4fc65897a5655447937059a2eaf89289b196234494ab2fc8ea6228a4ccc08c911e4b51b15f13e262928b72aa2629590f23a21cba95a0baa7e389d13126dcbc95f3826444fd31342474a484583896e969a512b196408a49754bc51c9594d25e2be9891d172a08a091d0cb4b49114329a54cb696526a5c48e95f15a878ba93352c504519a52922a48792b28e50ca693513a2b4388a19412452514d11e4dcb296d28e4c44b55346c5bc9b8b0a7e4bc62d0f12d52c4b53315329a9a92515f266a091d0b08b0a5e40a92cc8a195702b15a9a8b915215aa491d04e8a1952156529025045ba4ac0a32292464698ad0b345c658ab1192fc4bc8ba9a17e4653f0ef4ec54ca192f11a2e460a6e13c2cc5f93323c52460a1e14632c55a5a061294a698b22e3244e8ad1195846082ba622ac4b50f2dd09)
(br 129
(k 8 25 0x46c20d2111d1671829d8b32965341fc4ecef11e2cd1b1364989795a12617e5199242457c9b89b25e424a685f27c26621c9b23a92890a560d64844687326e16c2be3592f27c95a3e08321c9583e9365342b856982a382cd2f32c4cca288f8a94e44cdab2926544ed2111a4c4a989dac24dc92a6a23e8e9932fa29cb996729e2429d88d1411fc4d89da6e24ac090555c585090a2a4aa682153913b4f49b91f11d30424d3146c0e63bd1f2765cca788714a18cb388d28c0ad1ad6b1663bd2b1772361fccb0a951cab0ad23a4d42acc111b23c46c93212126978a19471226593b1434c517)
(k 9 37 0x2e216e8792234a1e204371172943f85310f22c3a84995e8d8ab0be35c399650499664bcb28d717f32c450964fc9b91f153052c9e92d14a564ab54c408c126a495172ca32665894ad652424c6b84b4bd2b08f12611e979a60a546c489592921cc8c85b91b196a5939055a2e548d31728e817d1b1de59c5f94315e5942d88b1561cc9b8d711d32c630cb15a14a52cb28690e2224688731062bc4a8c113a5ac4994315a8784b1724dc8f90e21e4ac5b8ae1662528d92d10e4e48c843c9323e224b711723cc906310643d4710f16e294568ab4ec0a954d17272494a393b10f23249456aee15a6596504a4932cc9d92115a978d34cc4bc5252b26651c24cd326ca08a30a30ab304498398930c61943385b91628c3f85b8a2528448fa1e42ea23d432ae674a68bf15e28c2e8791121c4d285299618c61093196408958c145c45c659430c124c9105b9472948b8ab60414a484d315a43832c450d24a820ccb2c23049d0c12e42dcc90958e625e49a66848418bf0cb2dc778a719235caa94125e474b195326e22e9585f92613c8f855a6623c286569a62a42b50f14b26c46d3914646821e35d5311a294539290832dc54c8f0c657c438ab15d4ccd323a4945488512545c5c8a327c5cc558978c126a464cd88b24a95855a762762accb0a35dc2cc4fc97a562568f95b0b32ac4793b0d132c32c6311b43c6496e12b32c9d8e62361266592b4cc4ac28c598c146d530ab51c4ec25e59a36438608658959212a68da5e2346488b27651c6913e0be2c26084fa4a43c478cb11934214ca393d3165548795f13e23c4ad1f2dc4e4908392b65148fa7629a4bc23cb74244ec9290e698928c111a1c45f95319646c9d88f45d05)))
(br 119
(k 9 29 0x4d92b10e4ec608c925e47446952324528813022724887912a4f460896a9a4849a89085393d2cd3b2628d89089091d1a259c949312325b89517e28cbb0d31769b8989292ac4552708a96e8f855a821a6a3897862ca312a4f49093546c958bb2865349da6612746c46ca393b4ac4788d8832ec28d4314d17613a519261562dcac9412cc11a8d8c613d2dc8f8d20bb2dd0f16727699869a5e2762365189b21d090a994d46c2428d84851b0fc4a856a725344f4711272625188da12274ab0631a44ec558ad28a1f4c193323e504ab89d2125649a91a13b24d4314f14c2b46704b84889d10221ca32ac5395b2661a4c106b29a4245389b0dfa7260c8f8a52124c4318a713a2e51b0592b4928c91824cd2f049a722729d9272624cc9288323c4ec276428609222ec254c923a5588d94a23424d2f28614c3393315c2b4558c151d0305685597e2e8950632943c85f8ae23c28c4b0b321c4548d1672dc1922ea5e26ca595912f0a91225188112a12a558bf0913041d4ad0ad1e43f85b90e2924c45b91a14a47b2214608e978bb29a474879492562fc175432b221c6b89b1522dc9305286326a654ab96128c6498f2b215c4bcb70c95c4458791822ac40cac90e0ae4a94d18712e2dc6088c91f16c458ab69c5651d0ad156262648b710e454ac8bb1161e52514125a0f25c8d10ba0f256892a0647498856a1215a6089564452d0f1cc21c1464751f2ac4ad2f0b724c2c88f28e35c878c909b10a28d4b0c11e42acad051a96458950408914651b22424a9685598243c21d9330658c2dd090a31828184b8ba2be4785195a24a6485197e2ec3c8950b193127e5285fa122dd2f0a30a54bc6ba6625e468af875156584935ed0b)
(br 129
(br 101
(k 8 25 0x2fc3f89112a2ec2384392e26c4184f18317c2fd7108d53cad11e1766889d18217e14617d2122e2725d9810bfa2e9894d085112b888b8bf1555052f17d58445c85810aaf97e9392f20a15a2743c90e23c5184bca32244d98217e0be46835131272938bdafa2724a8979462ec7112f2449f0484b88b20fe5d84390625cad01d26c1a8d10a545c4e8b8a62564164aa98214a3e88f51c3049091b0a219c419171124742e8431221fc4a8d10c651c4690213e51c5d8d12b22049586734e5c42142b91a5d4494d30e62448e87f12526c2894e1a65995729611c9bb1660c5382f2364cc9c83f09e0e24d893ace1cc958858fe14b1fc911272be564a595717c4c499a9e24221c2592727a0d48b95912a27d4714f294504a393926a5849e867262564a5af22ccab)
(br 96
(k 9 25 0x1c44bd3524e1cc750665f442c5f10a53c42d0f11f4ac9f02f97e2b850d2f2ce56c23d2718c23c8f92720c24c8710b2cc2753b04f843ab65f87d1220ec3594b2364ec599a613d4bc9a95724e53893a6e106a385388711e4ac449671662745c8a30ca51c5693622a27c5391f10e51c5692745c224399352364ec224398670e24c45f04d2569b88712645ca385fa9e11f28c8305529c28c27d2b14e1b847c55126598bf89324221c9b88928e5acd319709f2fc9b1671974dc632ac57c9d92f2b21562b48792f2fc2ac569612365ac2e92f23e2250b26a17e23e449460ba42c8107910e146418ea08321d550ab45c1463a92217e26c9312f16b42c878372721744289712f26cb30ad29c26c7d3242e447c6b14e0ce4d8250539364288fb362cc2891b09b1664783390225629c3a85d2b64d49304d96656ca393723e1c4a68631f44bc29d1d0961643887513e2744388f09b57cd303a83908a5549c88147c4d86714e0945c95b07618ccd89328cc3)
(k 9 27 0x58c9ca4a45498854ab2928a914e25c4894722e2ec498813442949c92b12f24c61a42272564a09314743448d1251e4585330c32542a8979052da574b89612664c48794727430d49125242234830d32625046897e21e1869291b0c34842e54329e2165f85488d5245381d52f5ac42cb30879869d85284dc8d94757c5f89129e4eca49522cc27cc323e4384391513e105294c310b4945389112543c34d271374cc5354318c2724697611a8b85853913a294a097114e52429e9ca422ec50d0f27a4993109f1264191e27258424440a4a504c90c911e2e89781cc95a5e4549391d42c61d532c209d27c598a914a1e45da4a0eab885d92f53c2a54d11f4e44849591529a4989ca3610649c8d8b321c0d12424e48e8874bd5923626c5395b0ce24ccd9862c22ea2a89d15f46ca58970be2ec5395b16630c41a7623e27c46d3911f2fcab28c47c979312e24ec2749f2c24dc8b96317625ea385292a0e2488ab1312826482ed2711ea68468ba8484e457d4104da5e2be51a424f85244b18442d3110b146b88b890b0962a45384d8fe242c183aa6223c3085a21e0ea9897165413e98a9a14157c97983076654a684a8c2528b8847abe4184c49f2be59ca58970c60ec478a708f20d4712b17e288319220e21ac4692712a1649a91d2921cc4785124213e4189117e438908d312f2fd3b0bf24243c5197616921cb3041a42494a68b329627c5289125e42d1712712a10e4888f94652c236c2a422428b893a6224a484bf2acad)))
(br 107
(k 8 35 0x30c30c4bcc334a2348a8bf0aa4b48b8af1161c45da1e50c4eac26048f19227c55830d210fe454578a91924d4468ab46c2368b95a22e5344795f26a51c4d8ab20a34c4989f2ae5257112f4a4454cb02b48743c468cb13e24c9111b14930d2b0bf4c4324a189b1a6204498c311a22e4ea1221e1569092f13634d270c31662ad1f2822824544e89108112223c3c9273222fc2149d0c95052512f4b423c5f8bb1126447123a4d449c5da0a25422a92a6214a224598ab1026148b93546c23c5d21215211a22c3897e46c3f89519212a2349b0bf2ec5985f95612a528a49910fe5543c919262a583245597ec084a88f2442cc4649121cad11b18643c4089325a5344f856a2a2ac54ae20c615c3985f09f21c4084f20a1fc498829562ec47996858a3)
(k 9 32 0x1162249794710627c5f8439362bc5385d2665842dc9d0a98d613ea3897a6622c8f0a513a23d3b054a424694d0a90e22342a8790ce20a42a3609094ab091b1a2174418bf15e15438890855234610c3236408408690e21e4cc92d0fa1d484921112274438b71666085288da5e234910af08546c9507105308b27d2117e182ca838a9a0e4584611471449d8912b45344f8569461fc978790d12a414c9797e16ec5860a12254488c587316622c165090fe0724f8952942fca692b2c29b88e90f17eb885ba3621e2fc8711b1824088788fa5e23e928bf29217e4bc4b931146204a498223e3589ba3617eaf8b306b0c124a2dcb0b1617cb18a302b47c9d84fabe22c5ec5b96624aa4ace4782623595a2dcc096102fd094bda30e216ead8811a22445497131617c8e835a3e4685192f25613e9294b22a43cb091b11a10ea384792a474c342c1526fc5f86120a2048c9210b72744f44d90e13a29c9508f2bc4bca52128788494662c930a58954b421235a4e4748a9332361fc4396126e51cab0fe569430ce5744287d0715c44d84f0ad1e43985711e24c15cb70a22ec598891561562b4870ad2442442624695a4a82cd2f26246c8e92512f4ac27c5a53159c1264fabe0a24785f09690ec294a26225ea08b312625a5587130215ab083c8725c44bcbf28c1440b2a08510924e92522e6043c91b2e28284bc5f95a2dc3a90514121c288950b75c4498c2262474389150f2ac8928a522e464aa92b0ab2ccb891b23a40828cab10a2d29288d12624428d2b2e25548e93f22a1361224f9761554bcb311225e528b72366884384c49f25e21d2728a12cba94712f28657cbf27660cb8897ac246c23c5594d2364ecb8887424225590bf156584ab9092e25d43e95928646d6922e1cc4bc9314308aafe49c9d97e24495a7e2568284f8939690d64c4b887d2fc9d8734dc4fcb3304cb)))))))
(br 97
(br 129
(k 9 32 0xbf27c648b517628414e79aa625e4798709d07d2c4988abae25549d8d11e62843ccb50ea0ae5289aa9a4ac898bb4dc12e4e92b1762847985723a3889b8fb3360b44388113a1a6538b33042fc494508c12964ed590761443cc9a92b13a26ca89232761a66094e534b591309d32cab12619232c9c8ce15312eac8eb12f2fca30608aea824e45f93e1822044794e544849492e4be897923149494469211a24545aac226a48c27d0b2565448991d0d349424a4797213e34cc14fc14611a648951a62d44e97e4ac5d94d182b38234a712f23d4714931260cb587133a42c899330bf2e4509212a652c7514e10a9b88590e14ec187dabe26e698588894fc2051305090a2e84153327e604908e29289ba7655442d1f25648ca38485254543449088b2a29c847a9a4d44cc9f96327a26aa49710a713a2c49b9530f21f42e89793e1268296b5442e482ad221629c9b90523e51c8f29a10213eac90a2d421c8594d2a64dd8d14b2b28a851d372764ac9e84da924bc5ac4115721d2109f08526c5a87d26a2cd3930454c14e2b88f4dc9f93b13742caa88d1af4f4a388f92e4bc29caca922b2bf89085726c29cb315357c47d3313b19c8a9e610a2fc8991f4750f08d14515324a24a5faa21365443aa126043329293d23a3884db5a408999452e65ac5d95b30258cab94716748c9f95527622c959412da2a26049f9554749ba92125524aa9790813245a8a10b28a85889b24ab484cc285252124089f2765344950f12f1c457d2312522d6111515f4946493723aac84f49b2925049191f0855155d1254e45249e94d2a25b49c87125423a28c9c8e268a0e33610283838aa242c3f91d2424bd1b)
(br 104
(br 117
(k 7 24 0x17e92a42a195512512ea493d0c14d49c8a18bf4b4a982b8b12929ba1e17e989330a4a1e8a85fa464a42951d0bf28c43d2b043897272879f613a19c919352bc4e4909291f68d84291f07f2cc9183f2364fcb389d91e19c1ac8d2b622a958af1464a45f94e32c42c3168591f1424e52523613e8e88e95e2c442c508b9454454858948e24749290e23a4b8a711d23659c4b92b23507)
(k 9 33 0x242478ea25e9d95f0ce1ac4d97108f4143892b10e878b320e10f46c588c126a414af2961968a9232ae44c41c8a93923644c5789b2422eca312e15110743ca994d24610e9789b1a65c455a5a25e8f838a522149e87f12e52c25c23d3b17621c5187315648ca09294841fcaf10f44c9893510b32c828579052a62ec4192325251c51857a0e4ac9aa367d85093712e28c3595329656c2883594a4ac23d0529a42cab8a19212368f869a5e1a69894112f4a4544ac92916624c4b88d19420d4520e08f43d390a0a268a8b11725b843d3b10619c43d2b2b648c5195728a095a1e5c45987f1062ad5120a8d92915e4c48f82251b2c254c24852921144a28ab2522e53910f4544d8932965384149b93e5445993b25246c4d8bb28e44c46c7f0ce16e4385651325c44d1d28a2425394b1065249c89e88511a2844a98332247ca88c48479423052113a0a762ca39364e48f96d2c25753713723cbd95527609b6bc8fa86172a48b316957c11e9bb2611e47d3f04aa864189684ba6e8eab2166a58a191f26e40825a38b3a28647c4590b1369293b2c424a5b84ba42475131392a2112898b346d0f10b0d32be46d2122695843854c9f1629b8a32ca52c9d88329a5d4a090522657cab94728a46c959312527d85384f9f64fca184e8a71fc8593925a34c43ca38a726e10c6991e5149484da265d451887a36978958a99491624fca59412724c4949211564748d92b1969ba6616e176968732724bc42d4912a11a4e8a99462164e489aba19d27d2b0a329c43c9741cf3096a1628e899152424e487842c519a6478ab16e2e4bf))
(br 89
(k 9 28 0x4f85b92e3ed1f11e16c9184721259c3394b10b1720ce2e48f92d3ec9c8bd87d92e44c9d94311647843b0e24ab385c96e172a989d8fb26a11c919532924e85ba3623695a1e12e3984e4878fe0a29093528a10d2f15126aa993125225c57d051264b48a93b3ec4d49d92920a4553f0b619c47cb7246424a70a513a25c308a10c123c3195e4cc42c42c9a87f1422e4a989d1732426648d84ea6a494ab82b23a5b8a48928c121c4e95d26a104a595323ab38a595e2e64749743c43c33a2a04949d0fa4f55118b74c664670b95d48e96e55ca292911b4544a8f34ac3048594b56c99842885a1e8f8858ae11b2dc47cf311b1cc3cc8d90a4a48e8828ce25c9291515e5383f8853eceb09d1024cc2389732c46c2540d49d16a246258b1102174a4a1e4e42dd7f22a25c26c3f91b25e42c969e612a9989990532c21e4bc918ab1964b51b4f441443ca72ae15c2191f2324ec9792316a4b443c8b12627c99aa62362849fa126b84849a9192524745591f3ac42d6121210a4091527a1842e9231922d49c84e92a44cbf)
(br 79
(k 9 28 0x1451714b43053923a4542ad092525448c8d708149442c42caba0e20e7d8a72122dc5d8eb1394bc4bd151071372dc60a1ece840a920813aca694127222c9985388134c4a50526e35c659491461055745b929102534b913721eb88ab12c224518591022144a88796e32cab8f309335c7f09525648c4084b8b711a2551f1460c143d391564a447d4510f4cc578d70a723e7d9470af266658174a717235c578c116e9ba6a0d72dc4bccb2fc25e2752b1d6182849492662bc478ab26e60c5f9674c423c4a45457105923c5b94214297869282142448508fa2e223cb50b723411247a922e252860a6a0f23043108715d4149d0574c40624e88c91e4a84289722a48c9c9291922541c4cb0eb41c6b9412fc3044c4ae93a29450935302324565952522082ed071d643c4656126a29c4151f141604565510fb28441d290792fcb912f11d41c8a92924a2e4658a70751965f83a9822124545c90e40a7e23e26e50ca394229c348552721f4448b513a4788512a2344088743cad829c9ba5e4d4428971025c4a085322a4a4558bb3ec3ecaf26655c22447ca112a07c4688f93a4dc5d84ba6626c3ec104495a123e4fc11d433122bd530a115e8284298211ed585a9024e43ec54d374bc2148d053a6ea4a1e08f54c97a3208e60c5b93315e4a41894a0734dd1d3cc3ec47d151a659c8e94321223e7594625e659230fb12b25e6994723e4cc3cca31054649689323a48c849ae12e5c4408872be5149496326e2545189b15656cab93922a32c999232fd21)
(k 9 39 0x7f2be54ca693d2825444193b26e4cca191f09e7988d35c4992d2043382b8e225c34cc12464d49c9191d62bc5b829625cf3484a98bb0822ac5786127223635c579612825446994a114ae9351751c44688f9823241c4a11725244d9234148e90913b20a11e26e25c188850e62742b8833ec3aca711a14210247a3625e8c8bb0972d49c84fc4591b0fa408479425843889d33a4e46082796a2ec4d84092e12e1fca1aae14e439e61365b88e8b713a5dc1065449595722c8ea76494a495f0934bc5892335c55caf48428428e478670f25294d2ce4144992f2de46ca48a716f3044e88515e6984b8c11162dd350b72e50f09d1d62c4bf0f308512e4ec959672ae48c8e93513a12e2525784496e4aca08529a621e928a322c5fa423ec97a2614643d0b0eb22617c2794926648caf94722a42c538af25e3ec5f99612e212574b714648c4d85ba1e8389592f28646c5749c9692820943e9652b64f49894d3162e2ba88322a1e6a49f6146918930fb4b45787da8e0a74848296710a20c458d727e1c4a194d47c2bd191053ac1760f323c4996a274ab8fb10a4ac4d89789791e6b85094e2943ccb10690b16744289d12425e35c8f11a4544d9052b229d39484a6a1e25e3cc9f96115e43ca393723220c43c5d1629a82bc97a0a2d4418c92b251c21410ab890513a2c44bd9d23c8f95943cba94d2820a3a1e684ba8ab312564a0a429c835c8f1f68a92310f10a4151921c23687a1228e1372ae47a1e504bd93b2464d46496725e4ac23cd344c26a7988ca3e26c7d8879ae2144849d09d4aca68ab25c25e8d9372ba48c969671d64fc99883292464a386ba2a4248988b2566589090f2fc4dc658bf42c29a8d89ca0a424544a741c95)))))
(br 91
(br 119
(br 121
(k 9 27 0xc197523a45caf8a791352c909290bb1162e4a9a86242a3811a90a264a4969514ec4d444d2d21c4653712947c4b8ab8a7a369582352117242c54d292ee27d45090a261a4bb93723e574a694524a4b4949534fc44d0714b2422266891f10b54c4792908719c8b8c91132bc2851d0b514223c9a9372ec4b8b9564474aa95d29a5649b8909175144dd0b2c45381f4b48b129e554928c915a235452a662cb792908941cb0937172465410a3162988aca7208d2ec4388311b35c3286b0451392a4a30a327c4a5210b10ba42c4d8870b618cc391e1122bcab08d9465983e8bb23241c9288f1524ac971852e5151211a21a25c8c91825349295325a2244c95908d504989352729e89e89e9a21849c8d097d24a5749e9b72be20cb08310aa6244f8af48444cc913d3042429ba961594dc9e92111a1ac348c92c20e4538ad12643823c8b27e2bc6096227a0bb5451d15f4e4a691730627aa9890a9626a284c912121c8585a8c12c51b0734541049a8c9162534a593723e8c84487514a2b44693d2e416627d352750f)
(br 133
(k 9 29 0x235452325044c91d27e4c4b08279762c40f72b48b0c913c588a310e0e66088a45415a2293e27e156a6b324bc132b88ab35c13262c7323a15c588450b524c4391513e4fc2d0871062144698b23a4545889214150c58a6e0e64e83e8452fc2242ccc103113c6511e1314242ec7b85594623c5fa5a4fc878a18969824e89694d464505070bf4bc25684a8a1468a85da6eae8534b095512eac93f21e24c978b110e2344c4bf28a4dc13e60a8246c2751909935c27cbb0b32b42ac4e91b09e5a4a5937282195514d44d40ae9a916534a28c5a5a5d4838a8a3a454b904b8c13dc55d130c94bc27d2d10e22e5f87ba4a2968791d0a89925751912d07346c9790f35c4b4b907309e1842753112e234449414d44d48c9762c82ac8913e15c438991ee2e22ed1b11e11e8781d4a15441368d9622369f8ba844a5a5c87b8a5972a08458a3236428a08a345446d373440e213a3e9374b453519236584585250851a42743928a2328a861047a4a4549588d2aa124a291d2c4a9)
(br 137
(k 9 23 0xb918925eae845ae22829a8a8a360932e4b108d2844194704526c20c3e9411424d44486220e9585c92d24a20c5091d2ac22c284712a44bca12b22aca90ce21c4493514b2bc4b89b14526a4688b0d20a14a51d0ad504152b88af116288b13241c44c9711061841c4b11425182c95d26a10a5987baa64fc5891b13f4bc1d4a309b1562e44513b43cc11451562345493b13a16456929126474518af1895f48792b23690aba46c4387511a1f43094527e6045488512e27e8a817438a3a1f45183d27e2c4a2851906585210ab0ab4ad4b30647c126959ee1422368e9360af2ad4721e6881992d09b54cb181f52d276ab89492e162608ab820a82558515294542348a9451364a4a79870cea38a2a0e2c2116a194742445454d454fc0e69d92126a22ca3a1e0662345292d1514742a56127a494545350a91a42289aa323048488ea420cacd82e873276252a78691642849a89b2423042286714647446b121465888e9ad22c584b546cbb)
(k 9 33 0x214c92a2494f71824e49089723a2962624a452a2e29c4793926a2a4348228ae22c22d7715115287887a421125c82acf724c1848b9552d22244c9292ce1c4649312ea8e88d0f72c4484588671ee5d4579294651b28234446c4eca89392f25f49294711e5744d4b0b2a5fd21212242958ab25250443c5891d0a510a5e49699b1562bc4786b1a20d64685d1822c51b26e58ca0a7a10f4ad590b111a424b18ad13e24d5313d59c4848da325d8a184a473162224ba89323a8d89745443c909610b24649a94d25221e5846084545c8498311a4384f4c292d1ee8d8873061944789d2b22aca29312424dc94894a2a574a394126c2a4609151a2978bf17525e21c6088346c58abe60ca58652d25843a98523e0c4ac9211565444e95d24a4f4a08b8a9a27c8c9351ee23a234978bf17213c5988b13e2944e91f2823dc9a9190629494605da725351b2ea16c4b90f1624fca293721245ca39412b24f45f94b1361649793b13d57507))))
(br 104
(br 138
(k 5 22 0xc1ace948351362ac59927264589950c228c508958b1142899530b14c44ac891523228791f22e182908b9)
(br 121
(k 8 29 0x24e24e5182ac9babe22cba96125226ac592515f4b49f8b912753c4b49944c2845c92114e54c4792920c2a69088309e18ca892b2aa22c538b313623cb089aa6e8d89389f92b282af8ab26e2e4b885ca520562368fb1628a4dd592c223627e9baea2524ca0a16252d310970a347c5c9511214fc93a3a11f484ba96529a5844f89917223cb896926246c9488da5a8b93912b3225d45196112b5642c54127252ca98b90e65748ba0e02fa2625d211a628ca089f5f427a3592d2864ec733025e4b895554cb28305374742492712d46c4dd9707345c5444597225a9f8ac889a5ab095d0a11322344b8b94d40d69e84b46b1ccb295d26e27d390252ba45c9f8550454b44290e2b22b2b191702272c2791e0894d50511d24abe860c8f08346c458d30ca25c5388d9665dc166bca3e2a64f8be8822368e9374850f11727e2a44286727222c699052362e493)
(k 9 30 0x4ac8315e4bc2bd1328a2c45393113e23c4b94316648451c9092910a51446d2b24e226598af12125c538859065844a49b92f14e1fc8f93b29ab1895a0a236aa89291e08b23c9f2729e89f1121c44388b15e1849389095209f4e52d12b4bc2729b8a23044e4c692f27e4c88d2fa24a428550a11394dc90aba8781cd3d28659c5993f11e2fc56d2f09ba1e9594d28a1894844685528a5d4b388523e8d9272625041fd4b252a99a622642c9312728c8b8b904fd131262e4938a724a15c9688b20c828d311328c9884b84c8572ccb798b11354c4b50714e126458a890611a5c8259460974146717523e69a5612b46d391352364bc4b9650ae23434d392768782a66992f43c9894120e4788988b8af09944c828670a634ccb1822a45095317243d470d320a1a62b8b920e4f84b4b911e24abe896b165542cd0f060ae24951b0b91042e50714124e28c5652b4141c4a912d26446cac9414d50b3dc2aa2364bd0f07320c3395d1672e442c94a5621622c9f3dc989392a64749b9360850ea534b896711624c4b8a70e2698a920a49c43885a26234a28510ca504948a316245c8397610b34c4788d2d6474b08538b326226c4988b11e8d95715e2ec4193917e45cab)))
(br 89
(br 123
(k 9 34 0x1323044ba1e27446c850fa17c5889b09d5dc242caa5e21c43d4d0d34642a6534c5a1e5dc4394a13a62d830d319434c570d35ac9f88791e0854bc9a88798246c9293110f4649f84510f23c5885723a75852a8225e505451560b248452a520592ba8784ea565c80f83045912c5099511f3243050f0574f45189583a8a1574b902c90a3245c8652862644fd5f0ae0c49a8421724d51b11b0fa2283296282852882a424a44291d2362ac2b89916225a4e456992548a98eb20a5f89492120a4fc5891d24a6ac8d99616b4d49f95515a27a52ca1850b325055313f26a588418a0aa64fc4d8b960c2a68e961242878a09551415ad5d0c12d695a26069a56b78a69565f4b08ab8c129a878a9a3a29626a1aa4a13a4b852d5321e2584293f4bc54c96a8a0e63085bc612fe262a98ab20a5149291e13a214a31351828d8184591425c89f9612a50b03110a262528b11721724c48d94217212eb8a522529a89893a1421d44e88514b21e959090fa46c1734c57113a624591592e4c111d25e4fca18a9ac65144f8ab95a9083487d2422c44289d2a42ac859252fd17)
(k 9 32 0x8f92f04f94242c4e8274419a64d4b7a4287898a2e21c0b63f96209943c8b8a92724f5050929a62b8969172ac1fcc910b27a2c29a8284d326a57c43890a3a1ae56869a5e324498990692750f0d714e42c8c8c927222c4c8ba2164bd3109d2c41165c50f0c2324559171262645095214248443d3d4151b1530d746d1512f09d43cc111b2429484ed2f24221c43d0523c42c5886b9a665846c1fc8510e4744d89311e9796929622c42d1f1564a46495322e8989d4d51b1625c4c19872ce4f443c8727e6b9750ae2649c887a961ae8495f28a2ac9491511e3048991755c25e424909a64b8b7885a363244f8732ae4e4909462e445c1888b03a9722a44b89d0628788f11b32454c4791b53c21ca28ab0d610c8f89691646d0b08b1521f44293d2825144e8312624a444d1b2564b42ad2119212e2fa9611b53cbd84f21e1ac7f08ea3615c308690c12c49487515a2645153511e2e8878b14141fc9f0a914b1722ac829829c82c482a3622c52d0b35c44c8592b2425188b996798698a9226474b18418608822644d94b23a44d0f1564a4485052121329c9172ae2c4bf09d11528a4b42c854a7e4e42a44fa4a1823e8989512728d91d0aea564fd0904ba261cd3501d0b227c8293923c1468990e2a226c8a8bf25a475210c942d2f1e62b24ac275212521828484850527c3cd3515a23298821cc142c3051d15245424c5687d10a23c8c9310a92c4c945c0fa21d8b1160e66989312e0c2428348851941f4429822364c85c93a2369084e9212fc54c4c84c95247821c4fa421825c88f1421825888d9922428b839a5a2428a858a32af80ed1b1325648c9171922c51d43c27c1cc8515222c5193f13224c2b8a505921e57c4242b20a4942b8a914228c588828a15d44c93a2422852907310a2a51512921c43c43d2121621e8b9570be2429793505d4fc4853913d2425491546c45cab35ceb))
(br 79
(k 9 29 0x3ac08515cbf26a2a65391f2b620c3594d43c34d2708f1d64987585f1068588291515220c939461824d8c9090a4e6588797611e4d465a6e10b3ac5491535c1368284daa64d5212322645789d09b304b4853a4e62caa88312147cad94d43ca789b8a532c518479150d63ac519712ba4b4989192c25acb294d23a2a4a988b35c35d0b3cc11f3cca095f28e59c9795b414286939d6455290519e65c9070930c59d641d530b142c8f84e9964d48288b2c611e56c9393520e5d94710750c485292ae20a5797310625c5bd3709a962414b909b94e878bf0b93dd1710724e43c8a8a71a609341c32d0b1e6564589570d347c3cd2115745c484a889720e2c479a1e08597e699ee24e34c34c933045393a20e5d883034d0b58c9b94f09649c8b92120e1071c49892f06b2fc494c110f48443d1724e10ceb1072ec176909e61121d64294222e22cd70592426591e1d641c8797722a25c9397315e53c3f93714e14c8f96310623e20c3486b3ccb94fc2be75897a4251c9693927e4747b8a708d09d5150507312e8386ba4e20c57c9b07d1ae1cca315325e8a88284722a59c8392f23e20a7b97f4a4232414799d68b824e3cd212745885d1066581c4909a68783e85097315f54cb185313629c87883146398cb32445c9790f2c653c938a30be14c8f9071361e685883112142468a92e422c4d9631421cc6992f07341c8794722e9b841c732ed2b)
(br 84
(br 144
(k 8 29 0xd94f2ec8e91913a5849c91b0d78eb15c3cd5f2c62743ccaf43c2bc4e91b1cc58d1512628c43c899ee20c474a592527a4ec4dd6126a3dc419451564a4b389d92913a18c55a2611a8291905aa3a4b4469752324a4b390514e5151b0a727e23c1cc47a864d45794f25251c3cd2709d3dc518bf2cea99a614e3dc4b88995f15e359150be59c47aae0af8af43c9497534c7b95714e47451a5e2524144e4a72ce514798ab1ee4b48e93d0d344d2b08d88b1535c49494b2564544953b23229455846a0a28c7b9a62c497a3e2263ac8795725e4ec8d89328659c8f89d2ea414578831ee8b94323a1f4388ad25a454a59632be55c9282151d2c655ca58e64dc1cd39162276ae84388523a1a639a5e11e498ae93a13a9aa1e13a9594525247c23cf31462acd7)
(k 9 36 0x24a1d645c798731f4529a122a5c42e52908a0fe5a8571320934fcc091d2ca4543ac519764ac2f833a9e41423d0b10607d23c3990524e4a4a79a6256568554d30d33ac518ab2364ac8e9ee11b34d9113f13223c9596a2c24e889075a2e5c8e207315d1f14e13a06992d4fcb8a324a561342644398a31565f8584714d446823c2e44796514346c5d93d26eb088d43c4d52f24e47c5384f46b4acc88ab1464153912d2362529f9392ba29d071290535291f4c90fa5848591f2ba5347994524ac08673424282103d1c43dcad08229a0a8249a62521c8890b25e415344c9693f20a45438a521f41648d5c434cb512916a168948468c2b48468ab11425269b224d41f49d08d2e4a110f14d1191e69c883a52b0846a6a2ec5589aa1622a50835a560bf4a4b8a7a22a519ae04e9321f42ec6325e3883d26a25c5c8390821242b86908c8d31c49493920e11422c5f8d322a44c1e8af12e29ceb06b8ad1c4f30ae2ac5d8a35841f44d0a12d40d22647d156418591192245288d0c411e22eac88322a5d4c48e225c5192b14a232928931913dc2b88eb021243dc992f2236b489593a4d44696204f5292722b420aa621c4e56520e2e2858e22522748b9c93524c84ea6a4bc349791531624acbc88925e162968968d24d492ab218423ca517223451))
(k 9 29 0xeb2e4858f30f335c69931162274608858859e69b8838f309d35c518829a620c7b8ab2fe58c5fd1313742c7f0d71ee17850d0918235c8590716258c9ca3e23e42d350c1162544b194314e5ac418aaa760e2304d323e1a6859071ae8780a7474c125647c4187343cba887a7e4a434d410c221e528f70532b446c52a1215a1a69d93523e55c518ab28e4a47994135c20c8493f4642b48995e2821e643cd74141f444cad2341c4b148443ca528a4a4a39411264ac8c90912e34d210d720c484a71920b260856a6a21e5883987e2268284d95e2ac859072ec0b283844cf711b41d3f20a2c25793d1052426b82747f4d44855d2d2658878d32ea1c4418f30c22ec4e8b10f732c236a99673124a49f95728e504d70698665691e02caea20d1321e10e5a8899824e45889b9964146b97e1d632c3f84c8ad23c579310389924c43f9ee09e228479621265386ba4247c1622265690b3dcbf07ba16484588cb20c3ac6b8ca216b1844c7599635d1d0d74ac1cc75864a5629c9085cd2146c41a1e0e220c9491d0b25c8528872ca24c469671564ac859052b2324898b12ec14eb0a0e11e6082648f14e2c48593510f2fea193125647c6b9073cd17))))))
(br 101
(br 139
(br 133
(k 8 27 0x9715603a478648b22543c83496a1569383108a2342cca50b62b42645593a14a278b10c11334c4ac85720a11e1828295624452840d252ce2acb127c17c4789509e39907099a4e6b82ac5893e13c328790c22d4bf0b8b56464588ab24a4d413e8490517f4d45592b24aa488291a2ae8e8598b791e968fb1491624cd272040ad5f5030be4ec8996f1022d4534ab0b11222ac9591d25e7b82b9e611e498b30e641c6b8c60b151427c9112a2d4568a50c65d84c44f87116229e609672ee244244ab24a81860af62048c8c185d8751022fc5593e8492d2de4cc9d9130e641c4ccd74dc4c47b92d2be5d4829ad30a4d49f88125e8d89b961102234528911564cc4e8b7a4e1668187320e46cd1)
(br 140
(k 6 18 0x7335cad27ca1afe44c3084784208f584309920c21983516f1d6938bf88a4744c4a492f4a44c48996212e42440a6e1ae16289ad21ee4744a9560af23cf3)
(k 9 30 0x569165245383095e604624b106a20eb3890ab22064f8890ad252c8ada1145b45d9a21e62c8a48951922c4812560d60d69497b2365d51d08e9295b56911d1f423a6f4c09a513ab6aca1e627c22c4f95a4ac4c8c91292ec27d151211f5450fb15f40d051152526b8910954c421c9489f1624748287bafa4249b91507115a3249291518266c27c5691318c328568e623ca38910ad3dc528b523a81822cb13cc3ec2c47991e424528490ca2449d9130e62b45a9761ee5988a8fb13e3dcaf0bb0952342ec8b08b3ec5990535c35c9487d8d72bc9295f27e4545996920a1768491d2068da860909622446489910a2ec8d17e5a47b8a1a622866b8b32b241c214ac9614149292d08d06926438a5218918c97a129e824c4895a4f4a58d120a264408819820ae17c4e9621374c4bf1235bc9482f9032de8d87d88193e55855a5a206998358fb0965748188312e06e558ad3dc1cc0ca5f8b140d4312913a2b51304f962104408711293dc2c87d9563443dcc112214e5d87dace0ad3ecae8911822749721c1cc538818d62ec96827cad1767d9e60ce2ec4e875122598468ad25a584558891821646883d13a2444c89f2de2cc158972bc27e7b87bade1068189fa6e2ac27c8b15e14e2bd4b09594e2bc798fb5642bcbb0979f619c7ba3610e066c59132fc3ec624f725a948c61562c452caf1225bc4fcbb2666ba6a2261312dabe92d2565a4488b53422566089917e2949d0812c444d910a193a55c4c99129a4a84856f3cc2c4b2935332264b490924a244818c119414e2424fa062bc645150af35ca590517e44c44c929ee13e488b289f424ab09298926648ca494b2744c92b1922ecb48b527e61c484979433222645a96912e7d87d8f330496875a2a44c204f70ab35c48a8a057b5a9893510221d1b07da425a49994d226454798f74a412e7d8949761315150320a44c2c4f72361ee578bf34527)))
(br 123
(k 9 32 0x25e4c4b38ab12f040a5e82913484bb851c4792ab5858a9225e92855a3a2be5595129a4bc7f29253ca18a70fa07d4bc4f17e23a44d6b0be23c2ad052b21822445196b3165145391d1922fc97a722364bc99aee11e9880b22055f2ad2540c25e12f46caaa0a9a88f2525ecc297125a474699432ba524b384bd1b2865fc98a060fe24464a264ccb3089a6a10244d2123a8c82ad272524641ae49a428488284e5052548e84aa269d851d13206414d108492644cb58b12ca4d446889a8e40c8e9374fc4b49290923a83824282a5e097a124996655c9f97732659c9392526e474839130d128649c4193723a41d3b12a40ca3a5609aac24b4b32de21c529551462c4a48c128e49c5690328a1669291d0571452052b058a569b89285992b1fc4792d2ac146648b12fa2664985990e1822c89b14a234938ad17c0c6205272fc2e24dcad84f286614a789540c978932de4b48ca3624e46cac97112644c42961146304598479224acd10978a28c25989b11e6ba161a24f4398a714615a908932062cc4784396a2fc8b)
(br 107
(k 8 34 0x25e24e9a92d42c9e9292722ce8a893a4212e4bc9e90525259859a9617f4bc829274245189397613a2cc9684f2c24d4939251222468c8aa93e4a44488d1321665285991529c5d8ad16a166849d613a2ac469672124dcaf08288292a798a52ce24c848bb23c5148489f26a2053f1372168e8858b322a2bc2594f1564fc8492b46c4587d2c4428a50e21623194d2c24f4a48871a64a449c8109f3aca593b28a4e4a3848d2146c4988d1221624c84a91b32448cbb09f42c18c8595a2463cd1509f13521d3f15122a5a88b3ec254146568519622544896127d07)
(br 131
(k 8 24 0x23a1765152b2fa5bcb08490ca1cc1c5290a359c3cc8b0f321c22a4f92612e9d9233160594bc21d4933a12f495792aa274f324ac5abe4f4b39332aa48d412b2176a6891a561cc48c712262828a93911a51c8ea0609d1374ac9f42c48c59cac881a5e4f90525a2bc7995d1162349d893216254fb15111a09f49c1fcb12744549309d24a4b82652928c4a89107113e6088aafa2de85848cbf0a71fc3e9155844a4590c13ec4a4bb07d12a5844c89394e162454fb11225c2c8910bb3053707d2941fc949232bcd10952562bd1b)
(k 9 33 0x97a422644f53529669ca094d49cb796125259ca193316611e13a13e539250ab2042acb12325052729224259a0a16413e2ad2745424e57a7e2429d89aa5612920693a3a1f649c8a92b2068d84f8799452062de559612525644ad3b2924b43ed3f23a4644bd1534e538b31d631849d1510240c24240c4852329c949191d6564a09710e2584a488f12e1644093b4148ea6e13e49d090b109d1a693a262061b740c3092b27a909251f64b49f919027ca749d152525848e8a88af2468d85926e24289a8e1030d64a49892d2722448a8671763aca712f3ec4553f10347448d1b1660874bc55a266888b2160b795f49c9f0fe13ca189297624a4bc9f9234cc48c4d84e26a8c859c9f5840fa4e92e1a2198490bb19412d24a4d4d315a9390e1022151d06991e254468971468a84c89d42425c938a3212258344234bb2765446487f4dc5a8a32122b80ae918590d612c4ba6e4bc5a85d96228c418ad12527450d270b093a494a18572725ac28d2f0754549f0c18874549391e176216588ca475030415374bc2ed2327a4cc93939106475210e629245425eafa425549c93d103424999311392869a92d1154fc13e8ab0613eb894b10322a4c4849250c24f49394348c4fd47031a424d43987f10e29c4c8819924e4a3a0a25e6893b5142749a91625e22a40c5146548c21c2c93a1cc4848f08713a20cd18c92c29d88290213c51c8b26612f50ccd9552925dcb59332464e43a849ca0a06af92d24a4c4c19711a24f84ca3a24e8c840c874244248c91d4fceb08525e4552908e9624d42c4bb15a23c649032aa8983f90534e2044a89d2de4a420685a6e56c42c93a4626eab88e9255ac24e818b62162f88196b2de5193b28e44ca587315e5597e14534c93)))))
(br 105
(br 96
(br 79
(k 9 22 0x9ca3e23d370d2244a197d1268183b0813cc1750508292f47c9d1361e6438979d62a651961045a0649cb589babe4cc9790923a51c1d8a190220ab7945043a4a2cc4785729220610259a5e5141d53f42c25e9ba725f811ea093125a4e492a3e59cac92126e26c438eb2ac22c23c5396f13a514558c3a0a4b48490b10b12c5fa3e3ac438e624a16628a95a1654c8f885a5e24a9b89790b24a4dc418a115a9a85988f5ac4d89595624ab083990548c11e598870318e60ccb3a4217c4d90b07312c4b93324e8483aa722c249c9291f0909f6979231235ac4dd0b09ba4e95a0615642d1d3dc5a4958a99e657c938399361465585594351c4254d15b4d450c55a4a1532ac8f8ae0962ac51851a5625e8f9311ee4dd2309110a4543392d2864cc3c91e2425d85593a09647c8b3bc0795644dd2f0a10ba908ae2cc4184097e1f622c418bb08154c750bf04751c4947929a14297859a121169091e14d4dc23d2f272474c58979e648c90b9a2b226e5a89a9020d56512f2b45449a939414106938a712721c0c8fb2d217e9696f08720a4287f2742149a90924227423d393dd0f)
(k 9 29 0x8991d21c45477a4649ca484510217e474568bb28e5149ba161de8d87794724e2ec568454247d84388109312f3bc2794e5045f8450f74743a90b15a2ec3bcb340c16640cf71de16685a56127081454a73cc3cc77a3e127292a09771024aca693126629c49d152464e44dd1b1d63cc46ca99151ee48c9595908f44c3bc970ce5fc49a0611e82850a9e24a454535090f34149a91347c4141d5092724cc9594925a494918450a74548984208f2b4a3a16102b282849a9ee49c408d10e246c9b89b474ab1133bca49272a63ec3c8712622242ad0321220c3e8d13dc5a8a117746c5d8971023cc349431034bc5f8b22624148491317e24c348fb2164748b09791526e538a1116274a88204a72a249cb49392b24dc50a062b45d8b304982f1224c8b30425444585923c2cd0b0ef25646c5d92f4242cc7543c47443c59d2f40c24cd116622c9f89590f2742058b22651c8f8ef0f749421d4313922a3ec898bf5142ad1b0eb4dc2d5270ab2c24b88f8ef2861f43493f2824bc7d90f3cd21))
(br 95
(k 9 32 0x9d04fa4243c98827c9d0ce919470765686893215213e4c93123e3ac8f09b95a8e8918ef32a5dcac93f2663449390f137474a3892a7613e5a8994542484c8ca16694825226d252fe2ecaf90327c9d88d15c2a42a49912a8284a50513a13e9394609f43c43c7527609d27d0546427c3ad230ca2cd0922628e87932684c89812e24d4a595f12948c2286920a40c8c9092265144684c8e20e25a84592a1cc499512425044ec9d21c26a5687f0925143e85110a1c43094108a1945d8b30712a50b03e93e54c810a7a724b4a89312924649a8d7029a4e584989190d656c6b93503893e4c4a0a4a85881a424f41a24e49948c13e859461328484fa3e21228cef23a21605b27c8c8eb274ad1031de398514ef14e35c9309927223410e3089d26a2144093d15eb091908154484827a424995852324224c08723c4fac25a8478e612627cad43c0c24e50f1411d68a93123a4649a843a420d721d5f05347c40d0909f11a7784ca7a1a242492a469b8469411a28989185192649c8f8d754c49caa9212c64fc2c91d2824c44791920a544a48b51ae47c569134a52f)
(br 93
(k 8 33 0x1e605712713e47925484a994d256778852ce4f49d86506321c495052322a620a93a361523bc4f95e15e918999261cc2b5090fb35c26a5849993523a1749c9831dea98492762153724e0b54dc8712246cf329a4f4528d72ce24259c598d72568289091b27a0b42494d2ce2d45295951c11e908611213444884fa0a1249e91b4943cd231232b4328a991b24d0f0929f668c248830e614c9590514a2cc568d711a46d0b04891e48c8c9150e62366b8908fe206a6897103494ac89393e2064390b20a1e65795611e2bd13)
(br 70
(k 0 0 0x0)
(br 89
(k 9 24 0x2768d90e12f2923992912908da722b91d24a51415c828850e64e48e9ae1a4514428d11024890e274992820aa92b4bcc58a4ade6042791d2e2344992368583bc42c264631deb38a72424c52f10b494108858a71a42bd4130e07e8790b2de53cb59032324cc4e9452525552f2267b89dae258c4b91e0a70fe2bc7793f31653cbb96713622ca1a4623d531410d724646c849131de58c8e91512e29c4a44b4bc9587baa642c29c9d2765186b86ba165684148190f1cc4948f2520e654d390859ee9f8472ee53c4b89189d20a6b843c7327e40c4e94e1ee1cc5712928c5788114313a23c409de13216f5ccb596328607abf8a729e4796712e13a5684c9ae2164854509d2c2918c385729e26c8a96708e2146baa612b6547da5213a40cef04a8e62b44094225257a5e4f81a8fb0ce15c2d92b09d0cc2588109f42c4bd2912948c9e84a49f1ee5183dcad1f643c479152ce49443ca70d622ca58ef15ea993b2368f8a991d13e1d4908591391a22144b93244c35c4b87f1160ae12c688ef244c987b86a2fe4786bad224625d3d2a69288490b2763bcb096b25a4a49193d24247482aee11e284a708f1ee44c871021de2b4a990b46cab)
(k 9 32 0xaf0ef14a544a09210a523c3484527e2545788321c5689788f07da5e508eb0952642754106215a1fc8e95925212a4c8e222c35cac88525221c47a720714bc571151f65183eca32124093e119087484988eb2824548488323c4f89d0690e6568a323a4a4579261ae10323d0f1de9d827c3ed3f15297887926858389092162bc898871022244e48f2ac1f6878f72563bc5689f23e4a48e9470d248c214a51565384989192f22a4247d90e594a989c8a888ea42878d72525385688740c265370ef4ac29d2728e1ae4745387f2ac15d1f08714a264af2168d817ca79612fa5444595926e26c9f04393e18d3711620c8f91d2461842586b27649d2143ca09752964f413e9096107612c3593b12a52c9e91d2828191b11f2ac29c6710351c24e81932292858a312b11523e21c4a88b1569090b35c50c56427d2124e156a0a2a22c9e8a9a3a2849d893a1e09f43c9794b4dc2ac90a3621e3088d94a15927d5110f464ef11513e3ecaf0fb15e4ecc184b1164dc8597520651ca593d0d63bc8da7e0a724214e485610ca7787f1362ac4e85391e2427d8af0a746448c9f0a14ac8592924cf3))))))
(br 107
(br 100
(k 9 31 0x255351321f44d94924a4c49790527c488a110e3986710a20c2b842d2b0ce534ab1072324dc55925106588810b115a4dc4ba7e1f65382c50b20e79855a361162c48f13127a47c9f983286494a588714e4148392f0f20ad1e4b121e1623f85597e8b85689f11e19c838f31365785f91b23e4649485d11a4cc5384a95a4b48e856a12162838af22a23ca310b1074e45d47d9171c45588c9022ea2884092223a4283cd714ac2568c9ee28c07b90285a3249c4c90f28a47496915062684559295242c2464a48fa2087d917284216208a32e29a8ba91a10a9e8685492c41428a9172162c4c088f254a91250af46c2fcab27a0ad42cf70912649c84ca0a0318e6a991743c2b45489a07342d550874fc28457151292464849021174945249916b2b4499530814fcaaa5e1152b482a52212256424f70c6518a58a79d64d40849520a22cbd92314647c9e88fa724bc46d3f0752bc46d2d1174a4f32cc2cc4251724626e46c2646342c22caf08520c5884251b24642cab09690915a264af9472ba554a494113e8591723c42c958ab24c2cc9491b50c12aa589b12e5043c850a662b4f30599e62ac42d4b1355844393d22e4c49393f252505250914e4ef)
(k 9 29 0x7f1cc5990907f42ceb1161664a427c4389496649c3295723e5c4919d64249908111e418858a49324d84f899106454ab875a1e4fc918e21168b8859210ad2cc850879373ad3910b21245c3991a117216569150e223c9c9261622720e220c9f2ba14c459d645c4987312a50491a0e0eb484b58b30c24e4318b522a26ca593b1322a49990711a22ca30ad11710e10e42ca946c0c6468bf27a414d094129a4a88d91741c26c2b8e20872a49e9214a4484ef08d88720e4cc951222843c87d15e25c4184b28a4947796220e3285090508721610611b20c8716a548859de58c20d5309290e398532c4569390ea22c8f0489620e6438750a6514848670ca15cb305490e5184c48f2722c49086326a5049184aaa6244a28a99462424ecef14a2a6458651664997610254a4a45cab92723e5c4a09312422247d89111a254a68a514211a8a85f9172b45784a9622425a92b1de27a2167792126a28c82a3612117e4149597628ca088113e2ccaba12558f3))
(br 117
(br 95
(br 85
(k 7 21 0xab91540c989532764d4b589b2a220c428812a2634a299930e2750349cbf881ac24a48284f9ee24e8989ca8e4648490b06309f42cab9470c13448f88fa462065c856a2a26a4c847a0a46447d1311f22c44cf711f2cc26c27c9d2a525)
(k 9 31 0x854e4978af2822b42b48d12f2c44a45845853b30613a46a1e5cca385493920c2c8750589a23385488f3242749c92a2765d8978a92144749c9161a29a85895a19247c46854a6a3447310712f2b4b79612525c44188b27e8986489c91d264569661522643ea4619251c9186910a4d49391915a1c48e95108a5052521c2c43444bcb108e5bc2c90e5143f8b096654ca38b930413a5884bc8f0b113a1cca095a43856a7215a3a840aa629c2b561087214949254842724c8c925e5183dc68a8659c2752724a4e43dca31352068f821e5dd4321c515271572e4654b314328c8e91f0b93069186490f2fe84a5e15221281a0e0712b24e8d12de2048e9321ee5c45993123a5ac4791f2a241c84a520b7a864596b11e49c8393316640c5da7e1821a28393925e16c4d9050c14845686897251410683a7e15a9a890a1227e0ea5c976a389385ca3e464df96b13a3dc608a293f13a1d447a862464bcab96142449d2913924ed495123a28a47c3a89398228aa196123a818b392715240c8291d41d5f04790f08f41428c4790216c4c93f03584e4e8bb1514a52702e11e2b89990f3dc2e52307ba1e4584ccf71cc1cca709ca4e23a818a928e22c4bd0f07945482a0ea993e27e52ca995160c27867266514b6a8615c8988114619448d0f1724ec2ec87a5a1a29b91d1374542b49ba3e1a24b48991f26e1944a915152a389724e13e23c819552624d421cb693a5045485996212e649450d127e4b454a4e2c28a8b08ca17f27cb9087a06344899234dc265474bc3068784b52725e50ca38871020aea984797648c9f0c10c15444396141451c6891d5045442ecb910e4c4b092d2964548c8a969c2b53b09f51440c5499221e274a38ca4dd250ad11e4248a84e8b22044591d2a62a46891a11525a4fc97a9222c3452523e26e8e8688b91462b464a822344955141d0b))
(br 93
(k 8 30 0x12509f23249c9a88d0fe2543ccaf45c84892aa251c10e29c939351222e49e9130ca20c3e8b115e8b95113660853a6e1e627c8a89b2a21e68586094e688609271e642d3f1031e69c8ad8fb2ce4f4438b51622944689528e26c9b89715617c299391062146308b92e568938b321253c588b514a4f44b88b9e613e818ad26e25a4a84fa8e15e9f89b272a68578579e6549432064849a96115e29c1a24791a13e5c8c13cc3cc591394ec40d0b2561628b827c872cc918688a61824284799220c242478a11a21245ca4a12526e478852123989f8c124c5282cc8f2b44dc6304795e15e569528784784dc8f45c4f90f28a4942c96f03c93e5c892a0a20a9c881879a0a4ed2713f2a48e8929170af2a52909b92a574650a90fe3985848f12613e5c93711a4a4d10af8b927c8ba568386889f2524ac918ab2a64d4908b312a2a4a3)
(br 89
(k 9 30 0x14e0ea1525291b1e62048f0a60ea558b50ca13a1949704f9ee11ca58a10c254c9d8972ae5189794504fb2e3f96b10f42c5583f81744fc8742c8290924225e4ac7f27ca5a2e21e13e3faaa21e21d4322609f45c8d93309f47c558572a2484aa93914e4783991b13142ca18ab2962046309f11b4c45747f2d621697827d932365748795727e5bc8293357c42c8715d29c15445c7f21643c48a6a25e274b095707f2ac53a961722ad3912f2164248791350cf712f23613e43c48a1655c8f88792523a1c87b91e40c9c8a726421c4f89090f2567b96b23a2425584f9323cc2b95326cc10c103a9722749112a2a43e8a513257843d0b1624f4b68932be21e60895085abe2163093d0ae979510aa21c9a8a908f26c514478fe25ea184fa7208f1165048a94b2624ac1892e798a304f91e8f889a52091264af10f10a2a4a190b23e1cc8a92b0754d51b04949f09f42c578572962a517272a9820a8b93e22e9291b2ac182428810fa1d44a88b08110a29a5591d1fc21d190c24e45488c84faa65183182ea164c89ca5215216212630a3247c9692913218c898a323c2444793935e19c23c9a8992ac4748b93921c28d2b46c42c4bca31564b823d171065042e89f2bcf73244e427821d0f23c96887a2a4c49494123a15c8f84395e25e7d8879154842a49709740c2654b27a132898548731165343384c92e588488af24c2bc2c51746c25ca310b4bd2d23c6094f2da5750f23e4f4b595f2e2514a9860a6a26a50d3111748445c570992c44ac932824a442d132aa28c5c46090b1328d84d51b25247ca18a324a5aca0a727b827c7f16246c2b915126538608a72acd1)
(k 8 24 0x8294e24e4fa0642c3f88587f06e8b88f30445d4b167127212609460c145d3708d02ea06539a21a21173048f0a646c7d90e1822c8588ad25c45c818fb11e648418c61173249509513a54828c9f0e63448e87121218c4695115225c8c9154843cd1312523a55ca694f2322e42b45c88f90623c9995711a8b90b26e2428985311b2542e5391392a4f717105ca7e11a568992a42a5490ba4c4324592825442a5350ce2921728393e13e26a9c98225423c6088992350c4e92926a2a255897152688688b120e2e46488d23251813e609a29095e09f4845189509907d304428f310e49cd120642c9593611f0969829388b2c24e45791b2ac519192a226c5494325e41c878952564fcb5))))
(br 119
(br 95
(k 9 24 0x27c4f8d68e8f742c48d711152649494623a27c9b10e26e6485aca355c13251a9613e45849a762164184fa2e2ac20c2748bb0612c9a871286514a991726e5050b1364f8b10688a490654d6326e474475292644748709925264a4a13250d4704dc9940c519432665145c8b327646494a722c22162ccc097121255c899321cc4693b17224d0f055a4a5d81645d849a2e06a468b31cc8589c94111a0c4538971461e4b905b27c0e6498e22642ecb1073494464a89211461c49d09916211cab09d916ab95a0a0a264ec2590f10e27d23087a2e4bca095f24622e9d84d8d612c4581cd4521cb312124e4944f86b2624e45190922a5585f274458a30a32ac27c5527e14b2750f10f54c2658b09f1a43e83e89609643945029692ade4e9530964c4559621561024289732458459a5e85887a6e24610e42c8a9232422ac23899a6224639885a86b0892a4e0a69b822d3b2d626aa9aae09f2ac4d88b1469c82049f10a1e4989130fa26c5689b93a49c588ce21626c9ba5e8184f8732724848193d24e44c9d8a70572c41fcab1462b4bb0518ea2744b88b21e45c5d9132e4c112909f126274408992aa1cc4d94109315ca9a6616122e5d9554ec4ed7909628c1a42b8c916227c28c9348c45c9f9394bc26d4b14112d2049b88b2a22468e9952762ce8b8a1ab2266a29530a989959d250b12da25c9f88d1264ea1625e48c579372524e49394b21c3dc5191d2664f497909125274879272724dc948d627252c9e96b22643c2b44c89728a9d8bb11613e264ce9531469289da6610e938b391d3165842c94148c48c9d11524a2ed3740d07)
(br 93
(br 121
(k 9 32 0x2e42ac2fa4e1031534548f172474458ab2c42c51b115236514455172864fc9a8951fc455471332069b85bd8312a474969611412e4a2a0e33211ec18c12368787311b4a49c91e5243186913625c4dca992a13c5486896226e9893f27240cb694107345413ea9ac21252a5450a4a4a3284c48f24c1ccab0792e445ca515328c284528a94a42d4589251466245590322a4e51d56445c4a91b1922ac3494e0d25244991d14a29c468ab2524c53d03c93e24c454b114a0f2948ab10f46c8c95e2de4dc5a94922e27c9a92d2825f41f54507d2345191509f26c46c2b1592368e89e94e13b4dca294120646c9a8be136b084dca11d4208a514126a45c389562363988da66127454af055a2a46d1911724c45d2948415c9d82c52127a4ec5a919136a39970c5a8e57c948730ae65d2526a28a1421acab1520b253c9f9431d49a86911a938908ab104234a08939623382b87314a19c9fa3a24a455070ab24e2c4529192d28b82548f32443c9302da0e43c198c10d215e26cc932e2941d5272ae4752d05713d49caf93546d13)
(k 9 27 0x9088e855d1312a5bc5491d2369395915723aaf88e94e2069b95612b4553311550c284af44c3f86311340c9b89515a19c53855a562946488d0ad47547055a0626a8991b11b1468e93f286b8828a8d93d2824849c92b26222c4f8a712e559374a4a689884ba422a4182478a757ca491d0e64b53b0ab11e44ca08950ab3243c87d16a29428d430d2234338ad424236558a5162474349330c65349c88da128c85882e5593048491923a5849c92143c11b146b38ce4aca990f24c2268490f24e5dcb594d0c61e49b91b2724542829d93725440c95a8e4948e86b04babe588a341c4cc28a4f49311a19c43c631674551b14a4ac57d132b210a24e89a4a11523d5712e2b264890890a26558848ad0ce25c959593224954d10929c2a4245092b2226508d1113474a488d962838484424c69152c660c8f46c4f50724a258348a99560e223c938ad2362acb114e60833a9b92512e61c8a90f2a65c4b0931564608b324e2ac428b12424fa2e226226968a50c61a42b49514324c9b87909d94d22e12ca792b12e474930932e4a492526e28d0705043994d09653c4b92b24ca491d41c518c124a33841ca304dd071723c83a98240c41ca321266c4b860a1eac8ab27c2b4848a32340ae8988511a254c90266c891e3249a88d14a4aa3620e2b44781748f46ca98928ad4dc0e29295615646c228a4a4a4d44d9820e228c838a512a25c3187f11643c608b927c2ad132c50b))
(br 89
(k 9 30 0x14a3cc4b8a128212e9789f10e1022464f85b12e124208a128c3cd1d0a12c44e87992211e24d390b087510e2c48a9e64e4878ca1e6558479091172664b49c83989d4bc1ad2512f55443885a3e1ee4787ba1e4f84f87626645c5b0b921e13e409e621e4d88b10f22e9d899a7a2722928a94120629c4593b22e9184888592e3cc5793952c1aca289d484624a9a2610e3cc85a3622e2c628a7992e1222783d09719c244a711b40c3cc4ba1e0c647848c8121e258a487d21c23c8daaa0aa4f8a493213a569620732b415c848212ba488a894911e4848727629c4b85ca2a30a2b4b1a06282ac89f098a3691891891a824c448d153cc29689a5a11b40d392acc12522ac349a10ea1849a919292505252624b42851b08524452458481a5e4c84ca125641228d88d85d3024c88d942504f702c94126a4c4a49594943d04945d2653d0a91141528d94d25e29c3389f0ba0d4248310c21043e89a0ba27cae93103a588550969312162048f13e2648194112e4d49512f0af0c27b88723a27c3482e8875044a84a9625681ad2511714546d3125a48c9784785d25a4f84096210912c870812361fc5388b1322a6ae92d13e5a4a2a6a0c62ad3d3041ee87977131474a085723227c979294e452c2a4b112a2968c89aa164b4ac88da5e03740c8b88f51448c8f892a365bcac92d26254c85a7e18721d131132bc42c9791f2324b9293ccc9)
(k 8 32 0x9924e45446d712924c4ab2ee4dc9c93320e2349494d0ce18228c13a2c4a32e420cab0ab15c2449914a12646a46a09511525dc458b111a5249f93312650c9e94d0924a42e8672624e48e9373242365591e29a8c8114ab4242650f11b03312647824cc95dcab864a4a4746884507e19c9994320e234878b945c14124649a26254a58a312228490917182568918ab2d42ac11260a4a2a4528a090e474468790fa274339432522b48385594b22e12c2b88729a4e4a1a46a3828c83ace2c49085722e2544e91919243c4d8f727c0b2a98b91414d4a4846a7a2a66089a93229443cb112d2264d4a091d13a4a5710631628a85c94612209ea99771622348e91922e26c479392924c4ab0b12925a82acaca924e42c9712522749a93e11a2445689d2a444c318790fa22c87a42254f3))))
(br 95
(k 9 23 0x3e96726643d2527e344aa8c91315845689f0ab0ab0fe52d612ae2a43589b232424b311724e3444f89b23c4a8898ad22c4682312a3443292658c4d957282136aa88d19223c9984d93e51c35a8623a226498b313e51843c4f8a92d65988d12a3243248b27651d0508d1662829090f4e43444fa0e0aa9415acadaa6424b08a991f41449c8fa0e44c3051711752c22ea19392aa474ab90715249d3b0af93e4752503191611a9d89a93e49d230a91265984989f09f5844793615f27caa83b0d63249a8ad13554c4785b2964ed3711f0a310a3044d16144c1083906e1163f8518c623e5c89c8b92262c4a289d49c2045049f23c28c950b90b24689295214b3044e936264ab40c09960ca313e1662e48189720a23c519372d6608a1a1e24627856a260c12cc81a8249c8e8568d114326e06b59cd11832a423c458b91522793e1942a44f9032c45054508b45c26e2b50326a48c299561a20964f8a78535bc9a9410c259a4a1233048184f22e4749311726ab683189f26e1621464f9a2474c584b2a64fc4994541d0b)
(br 123
(k 0 0 0x0)
(br 121
(br 93
(br 131
(k 7 18 0x2e52d5648a88ba8a28ac89392de604b10924745c8a1272548938a941412aac85fc872a49d88d26648d610ca2865449c98913623493861282948968a0a7eae85fd1744c304a88b21624a4a4894a4a252ac882a4647449835a26047a5aaca2e4e41d55d14e68823c949a25189293913322e16caa94311a49c9ca8a22e9b892ac248c8e89540c4753d)
(k 9 35 0x4f8a709f15213e22a5491e48cab96d1a24d4468345250929388b33e15e27e5fce19a53224b4d785b3364784395648caba4209f50cb304fa2a13c2386b56c11a9093124e254ad93529c99a2e4ec6442bd2146c2be15c2796529a2c4a998733e5b4a193f09621ca791b45d3712126c4fc90850a6e344a1a0a0b12b646c2c85f1f64fc64a2aa385049b92a22e6886b2a25ac9988b2b226caf93b16656cb992e10e5184b4579053ec9a8b34f45fc90808d3730e8b8c78d629eaf83f09e2422f93b09f48c4dd3f2861564c51526656c4da0616622ea7a3a4644dc27c9f9631164b4b08872364791d26a2cccf91942c06911a8b9352a658494a425044fd2d172514a889aa364742f91526e2ca68a260399f60e25c8530feac858a0a464c1921137234bf93d039a4250c5c8b132656c999270f23049b26a2bc9f93e4f4a397f04e45d5305e12411a5c92e1823284e44f951092304438ad2329b8b929c13e4b55920a1fc8c8490ca2bc9e87da422f826aac93d4dc4dd5353c21c399922725441acd131e17c9f89a90e464a78b122e8d89088d44c3ec930a7172598928a98588b503442ca48aa9685887d16a25c4a8ad0b23c8494b1085484a389715aa884f92d0d24584a8ca2425796d09f24e8a849d211d44888b9262e42c51b09509f21d6106904f22d3d09f24e9c8a708aa8627a4291a0a924aac93d2926482c5212be6451913f2724848d9491252c4aa93d11b29caf8af19224d0512113f2ba49c8c95151d1304ba7e4b49c91b15e29cb323c2cc5c839a6e27c898af2950f))
(k 8 22 0xaf2bc54a2a2e4a08a5a865448e9131434b455c8fa324843fa2a2042d8a313a574278851165448998214e5a85caee2424ac8f8fb2a22a4970a19194549f0a91772bc204b913e8289093612e4fd0b0c10b62544587f11742c478c912e12c274a92765444da0626a22e4f8a893529cd10c90ba2b48f88515e4b4ac8539170aa4b4ac86913e42c8f23a4844e825e4b5610fa214812a62264e84594e2bcc10b94e422c5248f15e27452a320d618c484690c25a842c8719254c8ba3623625c6514f15123ca18529721948e8950b92c448c9d13946c4b44796a47c4bd190c944c6708f10e25c5484594e1729a84523a08521d0b0a754c2c51b3450f))
(k 8 26 0x13e4849aa1e54c328b904391e0b4b12e209f242878ea1449c8a511a28e5684394e414a292923624c08743c9f12e19c6312502ccc11cc3046891e27e54860a922549f2ae0fe24caf0a929c3044924e4d44684848f2b44b8a497214a32890a520b129e634969631825149b9434849884c49310e4b4af0ad18c93858a6a4151b45c15e908850e23249294113e137484c112610e9e8b12062828990b48c4b45492920a10b4fd2724660c8d88280f25cace43cae93e2c4ac9a20c206327d3f49427c5854740c5253d09692926e345591266449e89ea362f69189b92a415170aca1645c8a96f28a1944147f12a4e427d292ee14eaf9231234f4254931052c48d90f4ad0708d1a2304a093725a4cc3191309f48ca393909ca4e8187108f25ca890b1162a49a8ad2ac27c68971105524ab8344b930e43883a065bc4a8b312e44c9a91b2422aca3))))))))))))
(br 121
(br 135
(br 144
(br 130
(k 8 25 0x1430a72865c91f11f0b75741f5072ec08b61cb94dc4ec2dd5d28e254bc92f23a6584eccb3042a5490a70a741c9308b14c4e8a72dc1e95b12a1a4608ad92620e29d5d12e14a2f89f91e40c2ed535ac1828f82b96e2e4d091d17928e8392f1074fc2ed4965424ce316b04a154a989d14a578528c116115e6594923a14e5b9661026689b8ae8fa12a6096213e54c698a52362bc7188109f2864fc29d532e4978c492f32c2946586593e204438a127415e2749f93e66851c97aba2e4388cd27e58838ccb172664a89591a62154949446c6248d93f2dc46c511514dc9a95509f23a6555909f16641c8d94754c294d30c496e6082c4b717649c4d8d31521622288d2e4d10aaa6a26a61d430874e430e718ae26a5bcb713914e495070970c1544b0a7e24a8d8a18d318246c4e9512ae9d8ab8e30a718ca489b2a20e42590305d1c6a9a6e1352ec55d6b1a22a69284fa7e1168d903159254174b31514ec4d55d47cc3)
(br 71
(k 8 28 0xae9512fa4f4af93b35a2945f555050d3b33aae9531d45c8bb14e25e529ad16e66471a4a1432c58d0b9614b6833ab98cb51cb196b2da57c8993b4b4aa8898e3125524b699964c73c50d9d29238caf849112204778d33264544a9852da4ec5d0a125e4289696d4fc125310778bb2be4ec65a8e634a896d20e276a496f2aa45449531006a5e7193f5f405751ca9a4a634be8fb2865ac4b4ceaba5544296d1a69b8a3849147494b692d58416245465a86524a58a5ade634c28b71de5f451d2d2624dc9f96110a5b5171372de9cab2312468ad)
(br 142
(k 9 27 0x2d634c8b9021172ed9d16632c688b789f4e42d63445bc812b25b9151a6544578cb15c2146085491634457892107674608a4962ca85384e53d4dc2d68a8bb1535bd0715e25cc31371372a45891a17b5bcad8af25a544a509b12e29c6993d2925b48a9510b71594dc40ade2bc598ca2d661cad12614e0d25a91522e62c294c30c316445cb332a5249a8c6aa21821c93d0c106a27c4b84296e34c214712042049c94215a0f45986514e1249e9625c83484597248c3287914224cac85d0a22bc3a88104094e0b4288ad0ea5985c88130c54cb11391f4688cb5e4c48a722e5d849ab60e63b8890ea234bf98b0b358c408830931064393730e1373bcad9952a645cb197f0a662c408835ac1de2843096e204279871664d8589a21762b4c38813124f4a509313d2dc9b84f0922c4b90b52762949e95515a24c438b32e25b4c393744c4e4689d61493bc5897f2262e4af16d08b4dcc30d11de69a3617613e538b91962b427c4096216a5acc10539623b829ccb24c30cb31375dc09f675432624b4538c115a4d49ea2e0ee30c5395e22e9385a92714e6248b9373bce3)
(k 9 29 0x51d8938a554be93730e3ec5389b92f0fa13a5b85baa628e57847c8129cc10a5aaab58aa94246428eaaa6226e54d3b19d2de54d1719d4546746195113e2ed5d12d0af9827d8969435e42e8388c130240d871a225ab589689212d1c49d30a25eae8388e62aa98896a2e25ac48598459762046189b9961945089b0a971420e9b96e1863346593a92897a2a182454aea76ac8458792761942bc9d27e4bcb915a12c7d84090a5fc5489509d344438770852c2a986896213e1965b9660cb5846515e3bc24a5b89f25e10eb09a61424c4c28af25a26eb08b317424aa9a7224a51caf9761762a65ccb09552b65b8ef2e43ec9286152550c988a3a5a16e5c85baba16e77a2eac93d15a528564d58b90ef674b10d215e9696f22a4f49c88515a174b083b93e2c2caa4633a0baa884f4b53bc47d8923257c255c546c304718a71761c6ce8cb2762fa3049d13e214569391a65843a88a972498758af09554cd085d9f6184459170920e27192f0a109d3ec38d531172d64a84b0832dc2dc7da6e184c30b71442245b8d219a5687d92619428449a3609d30c6193a22ca715f134238391060532749f08a13a3a84f8aa1824a84f05721c174931de14e328e307316e3ecae85d34c274710b30ac1a65b8b307d9864e8950e224ca105b93a668499532a48105b93e2ec4e81824f8ea2ec27487272134818d116661845c9f2bc27ccd09f24c548a712e1263297216e0b730c4eac213aa98659a62c254865b421965791b09d2366888d9761611cc5d15315d2ecad0568829b82c25bb0e24c8189712527c9789293a5c8b7a7252a6a0b90619962e42e59d2741fda509e1743085b95a37a4a85c9529a81c4b91864e40d1893445d89a8688af584499391353ec8b87d33a669490b08551612dc154af34219656a6a10220c490554e43e8d15546244082496e674988d10a213a3ec7117233ad08668ba172568b10fa7157d00d6344d4a510a4548d))))
(br 140
(k 9 26 0x45c8a95d2d2474968c31f4458972ae4c4c687316a2bc38d1723651c5c8c6a764dc81a9a0cb534ad14d14d4dd65047a9a182c5a9212d2045495d117292c8a4a0c89669695d6244d44d4b70ea26e50ca987f28e49c99a2e2e2b28358912c20f25289d25c0e25c89126a438c495e0972047191b2a62b41c84d2ca2745785130426a3492a22e478a68c5aa223ab888e96638c8d8a49524c4b11310b12e4ef0c30c316e2cc4c4b122c22ca72be1862b45508b1864384094d30454c778b746c2c4af26664a9608714e1dcbc88535a65c4b8af14930c8d89d2b647429a40972599370b110265830cb31522e44b95d2669a8102619625b4b095b14a32cbf9656442cd31049c53966408512621f4998af0a72c4b28598b11d46484d3045ccad84f8e3182658658a69864786595e1d611e658af32423ca593129d1714934d2f14f05d9de9295724e4ec9b94716124a5489325e30c5e4951715942a6778fa1253248f14f2ba594b10ef2d513)
(br 152
(k 9 30 0x2cc0b34bc779712745d85112f3246b12f534584a530c3b8ac95e1142c8a10e22145684e9a622c778d129a3245d8c12923c85d0cb08b324328c31a22ec6092a1963066896204626a5649d09e4543299a47414a10a4a85d34a4b49c852aa20e66585293a335591520ae4785d91a206a581942b0cb104479491923352f1491867585291d13e5685da4e18623a2555934c23a4f89b0d249c698ad25e274c10cd14a4744e88d2967786696e17d1594fd332a21141749f8ae49c51cd10d125c45cc908f3ac23cef2e23325342b8ef27e5b89685d1968e8b89822164b432957192554be8eb23a25cb29511de49d490b752c324a70951a240cc309f28e1a2a890b4bc2ecad2c537125199127574b16444d4458b31de2ec254c938a534818c11a22148ea7a0ad94d65d1713642c4f49a9a21e4af92f0d14e45346495227a6985893523a7785783b96e1743287910a2445089d15a4bc598578595171de4bca92c4618751a2668978589de14e9a86499a3449512f14e55d490cd0a91de26c8e87f0931d49197616259877982544538668669525b93d0c14bc69b222e252468868a3a494ab877a6a25e7d93713730ca6a968d8474b309f4d4309472d653c7d94b11e24a42c938b312e294a914f23432c930599f61f425c8b3244fd3318213555cbb9491622349789aa6e51cc305d0a913a9a9711362b460939116214a711d4f412e50cb88c32c43f88d23a286a4858a4e1640fe66a6a10a6083b8cb1669e88d8cd1162746589193e2944696110a2b49a87f2a432c59a5e0c14d4ac8a929d17022d7b12e5885d95e18c6645d2465841165896113a1a47514e1624f90b09d4d48e842935294325390b130445c933bce3)
(br 156
(k 9 32 0xb085844553f09f3bc990a2ac95113f23e4cc938b715e52c898610d240cb29a131252825477a8641c7d82a4b744c668a10d31de29c2b29252c9793312f27a56cb294920e2b6b895e1921f6ac91e1f69f89f9811713bc3a8650ef474c49491668a82ae39b961146493530e4ccad92722626a7d92f2062cd5154c2942e864aca4d48e89324423c9e8cd12d324a8a9a26623ca49ab2de2446588b1a630ca890327e3445391a15e1868193f1512cc658b726a82823a7796e30c348cb14e4b4c3ab25b4b29132c232ca58cd28e3ed710529a2ae8912a20a9344329514fc54c3bca9324324950aca5a17c8f0b76843bc8ea9a0ba1a29e91a08eaca3ec6596f2662b95d342584488731de5445293e23a979491812c254505093a0a325034dc4d427a8e96e23c4f94d19a34282869ac20ea4886695e26a4745093324c14208e6894a17634c5392f4d42954b1260eab08cd0b3206828ef15eac8528d25c89f94903451d30a255592925342592313f14e5b89315c344b322a336155350b6a6e4d4651332bc5c4ef192608778608cd1769a94d3221328e95112215314e54b062267593d25e1de69854a0a30c194324af0d3aa65388fa6a30c4d4fb13520ac38cd25e1924148f2cc4b4584a91f629c9e95b29e26a92a8e22614a0a54f5711de0aa4688997660cc3a3a26a6192319a17c4a889a8e3ec9788f344192584289521743a89790519a34d3511a30ca888e9a210e77a920a9474a392f12a414a485b8a73453746c4fc5d8b519621ca98829861532cca5105184244b08a70aa46ca8992132414710b34742cd270a730422c539470bb294548990993346584a8993042955119249d3515935a5349684ca6a2e44f91d3bce3)
(br 164
(br 130
(k 7 20 0xb08990c22c44088f1522e43d162544648810a19350f4b310b1220f43f881344604a91a6928490c94f40686511a254a68598c90c21cc7586497634c6186891224c3254d0d1234344cb0b11244cc950c9174550c913e2cc8e94325e192a890a12f23c2a4979c634c619d929a40c4983b93e1f49d85ca462165449eac22c24a9375745845d8cb1322345c8a915e48cab8e32364dccd)
(k 9 35 0x9b8e315a494488a715d18d584d69432c646c9f82c4b31de29c578205612a456a5a64849ccb1594dc9f17124a5a82bcc12ec574b913f23612205d91ea69622d45685895e9699a58492a9a2244b83e94e1745a860b822548189327e2e44f9552da654be8175a124aacb3234c2c450d2d30c35a09b9622bccb19216661ab250c779274b4718634564c92863bc93a5a5e4e0b322b2b68acaba25a3a99512f244aa864afa34c49c779824c96913f2862458112d171182254c92061fcbe98116253469a7a2d231ab0aca16630c569652b23bc66943172a58166588d329e4c8c90b14943a88515a584324c127e38ca1965053ab234c778a91592c448a662c2a593b13d49c2ca324e335a9183a9728a85893f04924a2b42ec5d24624c42d1b0955bc9796108b9322eca98a730d2d2fa27e3f89fa7a2b28a9650b796254d5f11b30448c40a4e0bb22aac9de14e698b96444f425a9797d2ca64aa209e95356444891494939511595c44b56124646c5c8d310a304d102cd030c31a6344a88cb5bc5482cc9f07a9389b92e3345ca5e0814b4398a915e3345cab2132b4855c792462e4458d32a242c8db020994b45a4cd3bc34415ec093221640a9625e172332608cd27c334c312a2a84892f1825a4699511762e430c554f415a564a393d2ca2242886109a544a70ea3342ccaf32535065a6a52c5485d8af11e4bca599a25e64899162162b298d10a468aa82e90b0aa494a787d13648cb316a3024f88ba6e3bc308699a214e30d1b06b32c52d510791d41326091b2bc1662bc9689f26438ccb1a6488564c12ec264a90718af304698bb24c568186428ef0421d41a87724a5348115e564688a93422d45689f2e41726191a1c64dcad94320e26c468ad93e1825c95120614e27cd3152102296619a21664dc970a912e2bca89969789b8494b329c38c9f03115a24cef2062a430c929a21c6658b92c51d))
(br 168
(br 154
(k 8 30 0x3a9664f42e4d12c238c579650752ec57cc327e51d2516516e2489f9961c44944953d17427c61a66125294c395713e6751d12226e20638c5c90260cb095530456840d371532ccaa8fb1c62bca38ef52c1548d1260e369c4dcef05d3443c88d2ca8d8344b708d4f52709f1863ec57c46cfb2cc27c61a9a52c32d0327e26e7584f9a629657a5e1272cc5d8650e61a224ab096e23462d1f0c5a4a6189b88105d2cd5317f26e978a9a6624c34c5ba360e6578a68a538d0509714a46c9b8ad11a648304a69331f6ac8911962b4aa89315e2dc294d10bb3bcb084fa9e1c6938c94b42dc458c308b2bc5689792e53c7d871a3a244498c1aca23513)
(k 9 27 0x304a682748d93760cb32f629aa18aca5a598a729a2b4b12c212d3459529428454cca8bb29a58aca1422b2528ba1a252d1315d3329f8978bb24425e4ccd134c624ce9952c2a3a4a12f226589595c42b4a68af16e4fc409710d152c590a995b1022ec5994a819a5494458710ba634a68592765849f9711829e97d12626e5bcb08565252ca688528ba1c4494b712576454d7b0ac91e5ac5bb1215d494a38871a62dc9d15e304625711c60d14f51b1261a2204aea7e161574bc892aa646c60971535050345370ce5ac9387716125c438ac9662b4206c18a52ec2c4a996e20aa38575652445753f040a7e4b449cb12de4dc398cb08a0e48da9a2b22dca68910b74149f84515a69a4a2bc498ea0ba24a688852c22b4599272362e4a58574bb2c4ef0d12342a6a694b30e5ac9392f0a730ca793308149427a4ec9797d29e52d7114b2e53f09f902e08cb0e317629c4f92716260824aa98b929c28652d252dc204c120e11a9f8911430bb494aa90729e4fc9f0ce8ef46d810b949c4fc97344276bd897ae2c48cd84f49d9865dc3b95b54c5984292e186b88931d62b25d85c9de32d0315a8e89d840857d252cd5320624a9b8a9a3655cb6811eae8af27a46d25534b297d0ef5c44f4d09071162bc999370ae828a591327a3ac6596511a2c4979051863987795d29e51c9d91332a4cc829c12fa5949b90358416682a7e0ef62c829c6648294a196e4fc344b113a2b44fccb342102a38ac9723ac7189115e26e32ca702758312258a061c62065d90522646c57881324534534b091b14e44c68906598439053221449f9a61a29697112623585))
(br 138
(k 8 20 0x9e96125a1a6778bb1252c425e8b92d6843bd911611de53c9d8c910a48d7113d0d354cc10b7264c09912464090b2ba0a1265251de11e5884115e5989296114e644609711de4b4e330a1ad684495612a411f4f4991662ec668cb1928186b49903a932608cd1c65c41e84d0aa2d41c6102cc9326a4c681d0aa1c454903322228334ef1cc266a990a1523bc9694727a5a4c89811f6c483eaca615550c11c61943988fb02624778b10c11c6c28a9474604a794b28e5543b8af322214978d327e1022d4c11de4ec549610814f4b9)
(br 142
(k 8 22 0xb793327d7f45c779ab382684929c50ee03996ac09a29b8bd92516616a688b10ee408929720816654d19d24a6049fb9216ac482b85a8972de4dc2d45d136264810ea2ec899821373444dd1716640cbc97b31222e9789ba9a61455ca691f29e5e4598af2a44bccc97150c5c54b246c68c09574d41d42a82e9623049fad226e26ab889310220c4d84f19641c55d130791a67793f0778b71a29b8a1312548af1692da24c578cb322a789b8af4ccbc8b34b44cc605351175a42864b92d4fc4b56f1436342ed5309926c2c4b89de14ea59c606053f284bea6e27e704548659a64087318d40cd086517230a30ac685d30485)
(br 198
(k 7 27 0x13b0b51a64a8344619072dc4f8fb0ef34c8715e27a4e8618f21867181c5172ec2a4b30d13222845993b2be5ecbc9b527a554b14b42c5130ef1c68f9431374bc5c84ddc52649d8bd90b584ca89b9821de3aa5a5e4be9652da1025985c53d5bc4dc9e955226585473122de4ed1f3023344292f286a994b12340cc295d)
(br 150
(k 9 23 0xa3a2e53c6989f276624a6868854a2e1c40d2528872dc8f22e27c9994f16a14a9f93207345c9d05b932668415842048599b0e64ecc48a70b527cc59de19262ca693d08213cb313b0b321634c61ac244c7d8c94d427a6894f29aae8af05b8b09864bcae8e60c34eca794729a2043a91e45c9f9a51662a42a4c919a2bca109d91e29e57cad93d45cab9071172dcb109f1912a4b88d12ec2a46684196e4cc5393518616e34c9d0811524585848b324584790793ac12a6695e13b344ab88f34e61c3c8fb12a26c578ce98730c97917266398648859892c45282b2ed531a126641c2a65b85ba1627cb493509f5b45a52508729c3345393d2664945a93f22e6185a8619a61d43889b27e2dc779421a2ae93216ea68d08a52ec29c30ca12ba5344951f3242e2858d0a9a5882d4a113f26a45cbb19a34c658510114992ba2743aa1616e9a85b9de152698e21762648393f09e1042886513a2a4a5675370539370fa45c7dade2845a8b134a2cc5789d3044f8ba5d88f284088292f2224a389319611e248870821de32c4d94e186c88510c91c44dcb107da2e4d4598409dea6855d352bc45cb08ef49426c2ecef304e3)
(k 9 29 0x389720f24ccb78d3176605610a222e6894d1173044cc550b93353528e33227c509650fa5dd2309f226aa84e85799634c204a72963ec5c8cd1a255d2f1335f419a9a92f32411750cab9612de216b188ba669a8af14e52c45d4f2aa5dcc385d98251c5752f2b644ce31234ec664bb94720e3bc5b93b3225c4c09171a2a988f05396e1f46894f1f62945d852d1730e55da51922d44bd5d28e16145c5d10a342a688b982554839332269b850d3732a22e5c90b1f65f4648609c62ccae95b29e51c2e8b6a9a6744288f2a65549dad205b9822e4688b4b4a2aec0a6a294ae8688d285c8732dc2dc9d14a13e618a9a269a8c928ec48c491e15d3029a9c61723246089995d15e1e49d342ce8d489b99a3248293f2e240c5788f3223045aa9a8f8a16645395f136154b485093a214229850a15743898715e2a41864087115e13a4f9132e42e4cd1352ec2a4204b089f45cd099119a5b827ca119626a618af2a62a4c88578e25a50509915d16e2242a85d4d4829a60c32843356111e2e44e88313542caf84195f1366445bb0e302b48af2865985d9de15d1762942849d1d44110b18327c618ef13228825cb320e166538ef0d327c2a82e8b32d427ca90b791e27ccb1432dc45c58d5d4d42ba5b9630f23a25aa6e2bac089e8b5584574cd0b70b74dc30c9d30e27c668a916ad28bb0d330221c85842ad26642a8b50b527c3c8cd0756945d9722de2a627cb290b1a62ec61aba2d2d5855053916d28c0ac62c6b08b498133505344584c18a92d264a4a30658ca98a18ca5bca38a727a26e409a126635e17640ca38b913630c5b8fb02225c60c7f0d23254327a4cd5d15d28652cb189d22c58d910b334219d2f0a92bcb1)))))))))))
(br 119
(br 129
(k 9 28 0x2ea6e9098915a58848a4a4e44954d08d54c13e9293342c25d1904a9569a858855ab25284a8ab0f217c3a89f1828a84595912e42ca79214742b255ac226e12c528ce28a53850c6524c1e4559920d10bec18bea7a4849a96b12629c2ac4719a3249da3604f0ad2952127a23a558528821569c8a31622422c51511d4642c44f99a5c857ccf98f2fe4f49895329a26e9993f09bab2624b893d27ecb8b1a3e464b588cb0e46c282a893f23693890868ab2838a38a38ba144558972d451c83a2a5882acb124c5391e24a18246c5d47d0ab1724591924a12ea69621272acb50a71569a830e439724844f8572ee2d48c95f14e53493092962534539612365d8af94a1354fc9797f0af92f4949708126aab88da4e0ba8f9920338932e4a709325c2c5411461f4a69250ba1fc4f8ad1568e9661553044d5232864948591f23a23c4e93228216a408912a21d46894a1d42955924a62c9c949122604a09530b91a2558439328e8529764c48c85291d13a124349251761c43a9614842d454d4123a4f8a78aa8a729250c8fa5e4f4a389094a19c3b89726e4c48c89d05396a68ae214a4853512f0b916a8e95a27a4d4548ad11d4bc8c87553424c9a8992544544c9212621d42953552c115564991352ac27e8a9492a24849c88b0c63584cb0a26a1294d135464535430ce1f45d931304284286499722ea52c409a2294a6899234d3059a960fa3252526c988a7125514479621029e89712a162c284aa722368a8ba94524a90864a86092aa6408b32c24f8a58b12b424a4f8329669a866856a6a3049904b8953246708b24a45490864a625484f91514e468a594a282454a692b12e28c5289914e4e49a91924c264484751662345292516a4e8a59a6474d7)
(br 133
(k 9 33 0x9b89b9461e469232234af8532c66cc4dc951269991309ba5a2d889b222be1988c8afa5aa297617645824c4f91328e5db0e20c4ccc12ea13709babac39170c22b4a289d55c548bb2c616c6496e1366b857c830294312ec9b1462d4468b912627c2b89922e2749705d9252a22b44c8b54cc5b8b109993e9489493520413224d2d2c64a4a30aba6e4589a93a2e459840929302544b0931122254508ad22654c4689d1722c4af8b34fccd0a326e4ac2b9170bb1dc988911262544782299211e4589b28e2cc6b95616e5648704ca6625c649572b24c425d291a22e4c39371564fd2f0b51167182ccc91a22ba49456ca326215355cc11294dca38b1a2e282838948ae0fa6496e4cc4a53f0b538c5885b9411a24cc35c990b72d49885b11a2c47199a2523049717253d4b0fe14a24c0772c55f14a5d83ba6e1763f85188f38c418c113211e52c978e3306334c909784f2c62551710e2e4399371461dcab0bb1c633815c0e6ab88b0924199a2acba853c2399a20d3113b13255d4b0519a20d12353119245c5a8720922969a92d2ea3289293f26e4d46090e17252d1923a10645cbc95b23e2d4928a78934c4305192c4344518ce129334bb2dc20c116a58969324dca88ad13156c5096e19a5989893613a8c8a50ce04520cb1089524324790c92543252f08b3042ea5989929a23c9b9291fc5a841a3a6ba361254a425c8107d24c1f48d0e61764f8af91e2e42dc6113f38c4acc114b2be4bc33a3613e4bc4b5291722349595d28c45c609561664fc9694924a46c958bb2d40fa8988110e5d4309592568e8668c123a2c4d712928262c2b94f2ae5bcb095323651c5c88d0d61cc4197525e2048e8958bb3345194b4cc50c2dc959431422c4c10fe38c4794723a4fc5593326515)
(br 131
(k 9 33 0x2e411e16e669330e62244a92f5644e8ce97290866a9205d2dd410689495d49991a2964fc852c208b2c254c4494f0e64ec9793d52d89045caf2a28e95a22e126999250af1f4409570d622c6893b4a43354d16327e11a578690fe255390af292344990459a2528998579364acab88f1a21ac9d94527c2bc8e94b2ae9682054123a2749e94927254c3495722a4cc4d8991725a85ca4e2420aa94310a1d457a425b93d172524ae96122ea093b05b9329695727254c9789f26649cc11150929395652125e4ec969332fa49c9494e3324b4a895714e58ca592f27a4fc1cc58a4a15e2c89708f49cae8952761ac2b93710264848423d3f29e55ca187514e27c60abe1cc9c858a5223a4a49329a4ec4fd73266252a09892b61f4538b54844a51d24a254ae9492c61369998707557cc794d058a6657d1705755c4f93b25c25d6111d16b16e224498cd10a4eca689f25ca39872342d44a5172665289493332427c25cc912525244cc794f2e6234b5b0e282328a523a2e52712913e282af91d2425cca2a5a25a24c2297d22a1d44f92123a23a2424693d2821a44fa5213e1269997222e398b60a69622e854921294ac8ac949474af82585a8b117541276266a389515d252494b7a2e1474854512532423c4f84f94a9688e9592525446098728a2829293b2dc16e9092919a49d390a508f3245891d4f5372ec47424c21c9b1165c8bb8a52ec4a48ab122529c95312949c17294a9a52c47452a5a1265785c8a514e1844a8ad15e28ca594d23428c99039aa6504c111d494d3)
(br 166
(k 0 0 0x0)
(br 137
(br 93
(k 8 21 0x54cd116a22c5b95655c1f46895916cc3855a2e15e8c93b08ba324d55f09124c8a815d3548429e9a8ab2342842dd4f22e15a3499b2a248454cd14a44844692922a4b8648951265441a4a516a574689211042ac144ac94322e9a855a525ec28c4b96e12ac3864a7e22e498498648b62ad2d08f28a2e49f8ab57c224568951045a859a2aa089494727e19a5754122e4644848ba4a53c49468a4e09b38c559822825c5911470ca25c558b92528a823d1924e4a4ad1252d4b111c5291b2de4fccd8e3162234cb81f0ae312af8b915f48416e11a2e9a222cab12145c2bca0a2a22e3f8a88b926a38c9711716d1d)
(k 9 35 0x45c45c5048123e28c45d4328e54448c9eab22e2a992b2764bc29845a326093f27208113260a6a1569484591a09714c930b118445c2c48b27e22e408532ba53c9c8949321329388ba6a1723b85794666851893242242609172ba2a48c8fa040a822a4ae96228c9786926a928a514b1274a4af92f23e08329622caf2c22356f08f58c3589312726c21c770a925c40855a2e15eab8948b346449d4509b4fc3999209aaa64c89389385b2be45d5310e0452bc35a965149f9922044985794a1823492f12719d2d043a525f447895242304b88811254d4498b911661c2e4a30fe19c4d47725e57c9da360af22c8ba3a28222a608a528e15e46d53162334b51a22522ac9090223cc191f2ba51caa93d2fa604929191613349c8cca522b5411751562b45093d1324689d14a23e5f4b092928a9a8949212ea274b187514a28c8b97211a11f2b6a092e2a44c89d14a9f8ad858d1f29e5f4bd92128c4d92b3323329fa3a2821469c8ce0ab52c4d92b11e4a45c93f28e4751512d2c2276be93929e45cc191f66c12e3442ea8a27425d5f15a4944791931658c5c867132474b104f5411acac9252520ec1589b03e4d4bf9bf29e47d531970a94e4948a1141204bd88d0ce0c14b53f2fa66c589533244e42e49c9615046556327e5645a866932274528b10b94546082d53923e4ad531350c9164908a913a29495a5a2728e95e2521cc20d4f23e2ac8c92d3361a2a984727e4d4af8668c94944944a54f2a6348968d11924d46095f27e4c84e5512522be90a3a27a5aa365b8908408b122ca79150b11f423ea08811422143188b27651c4b8b12644ac558b154c28d2f0b74645048d08b47414b2c44ca8248c8c94727224c9791d2d455d2925a46c1f4156a09321844692949c478949152424b45483f11615e4995d16a4bc3488115a2e4cd187494528458a12a6234978930c21f43993f0b146cc908b45ce3))
(k 9 28 0x23e3e8a294915a5cca5a2e11e2ad2114e12123c5145193f47c60ab219a3a91923c608ab29224ca392530250c9f9612364c8a593f12e40858afa2ae28a5da660570fa2dc9f98728652c3989727221cc138c9389f8ab1625148da46176296a99190bb2a652d592fa26c2ad2315e49cb308b91e1765593324e19c8d9231321623a8731c6204691172e446c9891a0e3264224264b32044d9472461764f85d92a03a966224c12bc254730a31365b9450992461c65b8bb28a2544f8fa266478a4a4a18422e4b8a31622ec4d8aaa461829f8408e64e426d2d0a34cc264af11e494b50bb2b44985691a0b35244f8a316e6b43997111f4844a85b9272049185d9c608a5c4588b723e1ac4a8812642645ba5a6682a86092e4fc2d8752722ec338b191a11a9984695e5ca820ce2b21dc28ca738c548ad16224aa288f1752e43989f0c114655893236234a3a5e2965c40c11fd415144995b2561828d88d92f65415b27c8122eb08408e613e348608ea2365b8ab35c16a4f8609610e614255855a4e524584a08412924e4308a1302248af24a4c8298ea51426cb911a2a45691b17669820458a2e5cca393f1361364fc9324621c2c5270b928c28d2b0b946c4fd2f0b92dc4184f9564b42c4d70b728e2acac9252725845792d0c221c508810b135c909521064b43c87f08d28c2dcaf266a588d98908d2bc2c4408b310e1645d272102494a107527c2ec46a2e149494509311e42c2999722929699a0a315e6683096627c4692517629c484b72b40c229cb934c11718d710b110414961332614978b315229c568711564ca520d314e504b913f0d65d89e9212dc578214931e40824cc538a111a26d210f246c5595a0fa1a6408ad156234a3095a42142ac92f16e2449e91b1740ba4f8ab16e5982e89995a588484a72b2172a09712621748b87d5d42acba88126660c9794915a27cd70872651d))))))
(br 107
(br 129
(br 141
(k 7 20 0x8f893aa62c4828bfa4e3f8a9a3e42cc906351c2162a54f2fe51c8eb1e1922c56b0b31628b8648be26a9f8598992ca18c8b90b27e668a889fafe4d86687f22e17c9f91a23e5a84d91e16a69847ca38fe0ae47869840aea9f89913f52447d5718711c1751d22e1174dd3513519cc3)
(br 155
(k 8 26 0xfe24624e4093e25c8f93f2c4508a30c1264484a9096196a382049f2aa12c2c24da4628ca388b33423270c7f0574fc6082ba3e20a3c99227e182aaa6a19622e5493f23427c8594b0fe4fcc08cd11a2f82541ac859024f453851ccb4142593b12e13e4d96228c4589923c324a8899142254809312424144e9351465284f8a534c4588133642d1f1464ccaf82707f15c4d83c90e03e1283712e2565fc5f10b5544948ba7e15b47c3b04aa2e1f857ccb21652c469651324e498842c7d18c2c57f27e2428289523c4949090526a4f8b88a5102524484b51444c457d3d1462828f92140441457c7f10e0fc53845a7e3398605f3248b89f24e47c919250a30f26688d13634c658a59324fca3827c51a6a2c49d14a2d4ad)
(k 9 30 0xc34649988b09093e9a8b527a4c4b285a91e2344650b0a316a125410b12b44c849d4f29628c9e88f2be5fc4c8c34944953f12141c27c9f97509f5044c88d19a8b8484c10fe4fc34cc313651c1822425a93e264a787f27e4084c87925430c751350c650cc093f2d651c4ca0a14629c8b91e03e9864ecd314629c19883216528c195f2b44849a99a1a629c8d1522ea1063f9920811e464885ad627a3f8408964eca389b0ca18c5284191e27a11e41ae62ea304858661829f8304812741f42391f30cb10a731628d4b54c28c28c2cc9d1164f87309f2846984099a24c83947082982274458711a6a784089e04f902608c30c626ca394e0cd12a284619026485391a126328408c30e60dc318a128e54c7f1411254144696528e4cc839152a69f86495213a2646495a18647892915186464b893d2ca484b55840b320a66a8252c4188f0812426591f2ba544828952bea08990cd12523c9dac616aa483e8cb1143c85a905534b10659622556508f1231324f91f096414731161492c4908430ce2cc2c48123e22ca916520a5384c89d14e56859a6a09b2c45395113a2049190523e4e48088b26a4689e92e2966989088b85d2c44d89d14e2344c90514b4d4809861662c65894720e20a9f8a91322348c86712e29c930cd0a72c63f81b96649c204790cd4fc8f858873414204a932545)))
(br 139
(br 128
(k 7 21 0x1562cc4e8a116a0ee608c330a5c4438474b346c324558c30e62bc9503b98632d650c127c5f4988a52a44fcb79650e613c4794115e32c938938d65b88d8ba95e668504370e64644a87f23a3045b82788a57461a9a1334f42bd2f4d43344e8579562548e8870cb27c49cb716630c6094526e1fc5b13711e46c55a42057a628d96d26e464a193527e5048b)
(k 9 26 0x1290a12bc15a94a4250454c4a5450eb2a64f5411410e6af96912157423a7596519a3b8a9129694b71291292dca595f1923883352923452d230549969997b121296a189699a5a42dd714a49e95d1295241745b95616ea28948b71d42dc9497110a2292515a4fc328b511e588772ea4bc4aaca149334388a08ee2544291a15e129624b894108f2dc56d211651c4b132c1d65894324e284524751752353109499a2d57d0ab1522042dd7d4742dc4c44388d2a44a85b9668d8a49291520811fd3f14e4cc29c9517146c504228892d225453b1211a5785f43708a3b9922e24742dcc92826084fcb725a2bca08790ea1dc488a112927c4a8c15851505849514e2ac398a14541cd331164b45b9864d48c825420cb71025ecc39622362b63f94325a30435a9650449861abe1622a4cb0952965991f18b0670ee8d95f4bc62cadac61624f8588cb16e52c4a89f1569385595f22a5c4b49872961dc438b716649ccd09788311e9989399624ca58c316e1fcb888716c53c52c8325650494916266204338c114a27cdf97116621c5b87f4640be5995b0d626a46c93b0e30e6082cd1952c5ac2acb314a23ca5abe15629e8cb1651c4bc1184296625a668631163054115b11b19a5b93318218c45a6e1313044c575156418558609261dc4784f16b27c548b51161ac43937524eb42c4bc3b94b0772bcb18cd08a9924d4730c916c4a46b0732b431833531254262578a932c32c52a5a0cba4e4a4b795ea0849ccb48432cb5182236324909161563249892615b32c9387f23615e498c14fc49c5bcaf27c2c48d92f25a42c4fd3530cfb))
(br 144
(br 130
(k 8 26 0xb093723666cc489d2ee1d43b941304508690938fe28c9287723612a978972525889598130c28661aa613621c4a9291a6214448c313c24a40a7e08132c8f06991b0f24a8b723a4a44e8852943043b91b2a64fc4b8399868f8618d32ac18646cb894a4a49a88729226a5091d28e16e9294110224c1868f95629c7d8cb22c2c4498b72bc0b7204658972925749aa4a624b0939112214558af3342c492897182182274a493924a55ca70430e69b85b9461dc29c890c1584458a10a726aa9858a52162578274c114e1d44d8851421f49a9f61a632c8f0812ac114588a72542c24fcb70b74947d8b112e54c9a9290ba4e4a50a307f294538ab1426193e0dfa4e2c44997d31614c32d2f2745789794247c2055328a2549491b0970fe6189591b1d616ca08a316247c57893304604ab11f15e4583f8c148cb3)
(k 9 33 0x14294afa2c44f9392aa1c44288914257456d612dc4a4ad09f97f2b64f57d0d252422863126162b78ad304578204c113a24c448a10e2214205252c263c27cad1d4204668c14bc2c2409531a62dc4a48b31e6189f84f9623b81c8832960fa608cb18634c4b95727a62cd989315aaf85049c94b2f61dcbcaaa5d4ae93d48c0eb27c730b50974fca58a10fe4086512648d1d0a596e2522dc812a42d44792a282252554ae963246584ad90257c49d510934bcc693d0b15bc274618b111658c698ad152d098f5141744a4b090750c4bd8925627e9d821b1e304bd84a48134c4ac2c5412dc2529f87314629c99995069584ae92f48c51458abe246584555291454ac9893d5c417c9795613f12a34c810712c427c7913f514578c149c2dc6698f2fa214448951823a85b893aae48cbe95f1828ea2a12916218c668a141c162a08a709e5b8ad15e0b141c9527628a58457ae227e91854453902998589073125749288b2a42c5271292ac41c5b88b1862a47751c41c6848a9025bc558a98b132a2bc569471422ac4e8b1a522a49d96e8f84a4c31512dc6589d13d23ac492d3425f4548af04211e2e8ad1625d4428772ba4944a94a4dc1cc608d319a18652a360b746c61845a6e4cc5589340411e102a2a828c8624288690ca608a514e2dc9c8ab27e2bc548cb11d2cca291b15a494948cd28220535))
(br 149
(k 9 26 0x1291f68d8cd1565b8d328e625292762529795f45446d2d11528e92854932294a6894a6a5045bc1dd4f0c12d6474d998f16e2949a92712712955c9725a4f88a9411fc97a160b693e3165ad332b65ecb792d28e34c3355f25e85aa20b74a49793b29a4d45989d2a6544a094623a2ae58a46129186624b285093e8a92726e54ca68a526a544a0a7212f4549189887514a324918b1286949350a94744c88a9865742a5330a94944d5812a25054b1312822a45792f1d64fc998a327a4a48d93947c5bc3f9292724fc618b71d65044f91f23a4584a4a9125266588a31915bc4a5650ee272a98c32ea304a093d29623e458579922964f51d05490259527141252328a2a5a282274409392a64aa0e22a4a4978a3186304c088d99252c4a47914a54c8e94d26a50445a324c89f12634c4b94b3022340eca52d2232598cb19a0664e860a4e1842acb89422369f82ccc9524182918d328e32cb493523e42c95059a924084f8a304fa4e1849e8ab1a65b8952a62d627c7d98256ca384e95e52449a8204a932495272921cc579570ab27c6097130252cb108115707d46ca12d2504a289d12e34c658b14a42c45b8c132e4f4ad94727e2329492315e24aa5892a0e24e8e853a361929b84dd39254eb04594242c6992f16f254af94323225cae8772922c4a089f30d05)
(br 154
(k 8 30 0x4bc4e8c112a4dc9d8eb19649ca294b27e14618d1b15a2bc5b8619664a44092512f1520fb49ccb0cb2544bd9f0cb174a78870fe186698319822dd0b10b1f6458988fb1295143ad4111b54427d2d146166a595f09f2829993f15e48c2bc952924e4cd0b32964b85129e1c44888d099204668c91420a6a88a51012ac4dd2312a0d247ca72529398111f25229d450cd52449c5592f4e44949ca322164584c92514e1c43b8890e6274698c116e2351b0c215e7d88d98682820a9393f2a65991b2ca234619492624a43ad2319a4cc7da7a2964bca893f15e30c9c8ad1824f44f865a6e46d1d)
(k 9 32 0x464286648fe30429e648992be3048e9d6236ab8950cd4c49e90110b5ac414a503fa165b8828afa7651866864a16968af07f52c4949491f25a4752f0ab25e27ca194d25222cab91d19a9c84f96a296618ca8838c92322324090112e3e88912a24a428ad17b2d4216494989929482187f19119ccb23a1324bc1e48da4a4c49688aa52124604ab27222a658a729a1028e8b50ab13625c3fa0a20a1fccd11b20a9184c90519a55c8e8ab30e574a6a025acb310b1f616642ca38cd46c938ad2d647460854a022d483aa62524c42c48da2a4748d0c91f4b11321449895120216446c9111532ca091923a2ac9e8a31121e43a85d11b4145a8c112a578409052a63ec8590723a2bc49466a522b49b88f16a3043993e14f4544c94d25242c8389f06732c8291d10b152758c124c3249892913e4dc928fb09542c8291623a16a4bd2934c4a4c35243245246592515a2526492f27219ab08d316a8a866932294a98929391152c5070b0a52968a9a3e22a8e864a0224a2528f96123a24cb8923236a688387590208311cb715e2941985b26625497893246454618970b51d6698fb1070fb2048e88b2de30c578a5246658b08fb25a48c505153044150127c9e84a5150a2a4e4183e8a95845d51f25a54c9c85b8ae22a578eb1054741411f5272745449291546c2dca49322826084149d40411b1fd0522c0ca9499622a5a825c21a5e6196609b46c23d054dd3f))))))
(br 131
(br 105
(k 9 28 0x4fc54d1f08b0fe28c1169f9263f89d14229cc781b96347c2d52919f1cc0fd270a514e504568b9252279252dd210329291fc9f85e0eb2dc56879296b7814e3f8c116a5b93f57c1292dca7216594a694127e2ec4fc8717c24c518c12825eca992711a14a65a5e2be060a424596e2845288e97616e9393315a1fc9787725ca784585194a2d45d8ad23c21c8e92911e5bca789115a2ec4853f5245784a5592564743ad0515a2ec57847821c8f1292d4b70b747c54caf0a50d297a4225216ec0a9a0a554c97a4a14a4881f4b72841a50114f11623e358871964bc5191a548538a914a4aca991525447457841447d590260bc519525b87f14e284488ad08b3049912d09508f1a42e85ba0a20a2b8948be0baa088f95e15e43882abe14a978458bb23427a3994e1423ba4216e4c96529a0c14851d06514a9994905ed2923e23ea09911121745a88d11f1cc5398f09757c2946113f475212de2b25052d29a40834a4a42c2c26749e9590ee29cba8850a33048123a2651530c0a130c4094a5044048a90e19c294972461d4484929721dc1152d5413045047f1522b4504cb176172468545255341525c8a70c325c2854f0ce62c3b95f0a747c3fa3a8188595b0fe0fc2425a851a3a2a4a287f1964ac93047c5d1965288f152538950ee30429c990a3132a0862c9f88f0f215ca089d2e49086b15232c4a853142404970a09452e490a0a18223c750972ec25c5d9230d61744a87f14228c658a723425c4a9050f211e4584b1821061cc3c94e504116529460ea3b8b590528240c9912d26e494818ba24220aac90e2045750b13914e8e84292928a13c2b8b90f21dc4e9411329f84797661826e8eab22429485197249c484511214144143a91e2968589089ca5249c8d08d0c14854512116aa089f89fa6e4c828d0525240823c8e90e514958a324247d2d2dcd1)
(br 101
(k 9 31 0x26ca516a0ae3f8b107f23415ca913712e30c409232f649c9f0b51323046193a24e4ac25c8722a1fd0b07f1cc4bc8e94b22a25e9b88e882abe126a095927a90856a5213327d8f1275748588b07593e22c4b8a945c1fd6f12714e1761e4428c3126294b08b9a522445493e24ea584f8b51524b84a8c910327cbd8992ba29c7f0c30fe4848b89207f29c7312122e2a4a594712612c9d1f44844cc9f48d8b068825c811162ec204770811a25bc4c88503e1d81fd3f1165483f8ae13629c556745142053f17c1fc4907f2741fc730a92564549688109e45c4b92324e58d2914f57c62c408eb25a57c3b9632b22c44fdaf08111c419231764f8fa5b83ba424fd591765445a82746b5f42756f226234a796d17d164484d12ba4041022c521414b28c90d15341624e9522069e93922a52424a2d4b094f1222ec4c8ad31216a689031270fa58896ada52d411411ccc790b2f62a4ae890a0a5244bca892d07d44c9992324a4f485ab212520482a9aa291d5e423a2747d0468b24f83f9162541a9492bc1fc1625045a9331592952108b4b46494d20449cd127a40c9c9010b14548e89582d521192264a68c3121504811761029993d1d64b45bc9f91627e22d8f1214e423a9fa9e0fe39875a5e40d3708123a4b4b48d12024e4a69891263045154115a3245909585da66102a493e5bca7a520924cca795e12b564948bc92915750455c8b2464bc12e4f8b12f699959058b324cc388692c22b4688a519a2a446a7e27ea581a95e908bf8a934242c918753126646893f25a2655d0ad40cb293aaa88292929a4f43394727621caf93929613e5d83448114a63cb294d2ba3252725a13ea785da1622c234618b1121294969592be4f49c9250b12a4a38c94fc1fc27cbb10e22d2312927a57ca7a2e07e27caf121454fb)
(br 97
(br 104
(k 8 23 0xfb0fb25c4588312e9485d20a4044c9390a528c45881a3a44c8d08155c3ec4795328250c1588b03e16c2aa3e1035444c88d21c4cc5c8830e42a2588272ec45c28d2128462c44c9086b27221c8d1f62841473ad2f50c5d8c6047a427595b25655c284bb0971dc7d8828be11e2348994125a5184b8ce20d5f04694611a9989719a4144582708b1744c8c10a52844fd1708d2ec2052527c08f27cbb0eb30e5895d23e2e4254a525e1d6af8ae93328c2ecfb039a6695a160b1182474469390a10e4bb2ba2045c9530b15044eca30995141465d89e12e9596e11a4843591f121414a7)
(br 129
(k 7 22 0x4c897a421514bc9fa825344fd1d0a14ec2e52b11d1c422c5ca3e15f27c4388f92e8b8a084ba5e4ac8b91f11c162a0965132324a6a6e9b936af94d1924fc8e9650c95849c840a822f6a49690b63165e59b1212b2ce97335e47c2ca4a13654ca48c113a2e4a29612725b49094122e47c80aba11e27c9c87129a564528afa022848f92a13726ca7)
(k 9 32 0x22a54c5c94120a9591d26e272514a391614a9492513f2dc4ac4151f09f4555d09f9d611c27cb70e65bcb195726628c3195d292408ae93612a27c4d929192474a4a5a16e898a1894aaa3adb30ba184218771f616d7b1822245a84a53f2564584b88b272a08959414142745c84596a4385b88e16e18c73053142b1847c2053f25cac87707215423aae25e2dca313709b09b09b5f5590fa11a7584da6e47c974cc4dca084796e18c508472ec10a28c459021423a8bb0b526c25c632721444bc9d0a30c124a22d5913612c60cb72c411d0511a102168948c257c71061159664a70c12bc28215e8293d11ea18b514a28c54d470ee29c4692a13614a26c8b14605e9786b17629d1d04294a29c22ccc8a71994acb7146332b18a28b92ec564a9a6616e28c7587526614646a8216e4fc5282608527e5b821272948998bb11cab8508bb16e4a45c84f13a2d49588d1c42349507116e5781c85d96e4d93e9084cc51a522c45651d0ee21c5d9052de102758b092a26e8088a96e2c2ae88f22647c92827c8e88f4dca292925e21ca496f4b50b05ba425a49b84fd5b08f5b48f9592f65a4eb0814b4ab8ada661577052b13315b25cd599b3167044cd2b50c484a286b2ca5344853f2d216ea09630ceaf8908af3ec09f4a45c88f0b71dd2124a4b4bb03ba42116b082e55b5046494d25a25a7d92b2d2ea82a65b8eb1164ccaba425b5ad058a822bc5a92b1d65a45292d312534b28c92542549b92115e22c8ea0225a4844a96d20255c9985c976ae82b6cc9291428a92b23e1d69691d2d255c4a4455612265d4b491f26e0e6968438ee5945b91d704d6896aba1625d8949811644bc6692922a44c58a4a1d658ca195722c80a160972046487d8954544c84f9721f650cb513329c254af1163ac3ed2d52517)))
(br 93
(br 92
(k 7 22 0x10307d9624dd3f0b24749395d11d2a43183b94a08f14a4588ea061c49392e27e24c99ade1628f8818a522e2347dabe11a40d4f058941126908be14624c2c48d0ea47cd111f48c3eca7055162578890f253d4312226c8588d30611a4788705309c2692507215452847962306244278790aa388a316a3349f)
(br 148
(k 8 22 0x16244c5b827cb12c22d4a38af16e2942488f4fc9e8cd07109f17445c125612941f4b10a51649385891e674668674428ce8ba4f8590a718ca393d272624588a509250a42038a8a9095a1172c40fb2c49f35ea68a32aa2b44296114ea484f85789b3342853314e23c5294928228a5691a1262c49293b12124a3429b96e242c0892a92069484a793324a2d48983915e28ca48210c226d6111d2162344f91f15e164a50b729c2dcad08d284a91210e62e93e13e2c9270a119c919261cc8b92d1162424b818a825b83a85093724a588be11e4384fc339424282c8762a24b4a309f25a4e45108f24ea48508921252c46508d07d2dc1f4b12a412c9085d1211d4468851c40b724638962624b093910a44c9096a11a539a22262c4c9)
(k 9 27 0x14d14d5248093d22e22e4fc909335644950b27221c2d885ac212c414a69262262be9091a15929e50c939512c482b161272dc9712759422e20a4a9012c24e42c88910ab788d12227c3ba82096ab2549052a249ca493922a648969151164844faba40c41424a819622820d11943992308f5ac9ca0a2b4538b524a16c14e829f6908589055942344f8b210b3041c89519a1155d04696242cb292752424c22cb7023a4a6749992711a48cb11f64b4a902355b2da495c514111a11c2c96d1749e943292684b285b1f65f4539612028b8a08b12a224c9190112d2828b939206a6a8a47452843839a3a1fc5d2ca4044850531e20aa889b1214943053927e1629385091a4f85895213e9184389214141450458860ab2908909514b45389ea3a5b82dcb151c0b191647a4245ca48961512c64f94a2ca2a25288f5742a4584484a51fc4a8c12d22c4484fb29e164ae88f2a22d268965095504254688be524651411251255648f31e51c9190140c2a48592524e3049f9812a2504819013242fa28290a0a5949e8a0ab20652c442961122234631411dc564951592a42c50315927ea6890aba162a48a4a761625254710509f2c45488b29e2dcb7a4610549d0b0b144c2c454992242968565211012345390b2da8b8284aca7e3ac969691594e41a48d05d5242c44b18748d1d15d37)))
(k 9 27 0x11e6495226c2e48b0ac8c13ac47c2043b8ad23e3f85f2be2852b0592bc4759908ba4a544439052464748f972116b181fc4d8a10c240a82608fe1945c84f15e1623344191e16213c4523e252569161054fcaf88f0c21fc5087d2c62bc8d14a07324c608a52aa1f51d08e88122cb5484204334eb4543ac23c22c9e99513a28222cb911e9f9291d615a669890b923458d1f0fe11e304af4849708127e1024985910625cc911507112162452d2515a5d43ad5d13f5e4415693343348aac21d65294d23a3244a52d12120a9c83e917284325012a426c42ca90c1152758c949c0fe4083f9162845c94f01f20c2389b19258c2f8af28c49c1291fc548ca15c2c54125648c8b14625223ca28be13f22c4785f20428c5497217322ca095f24e48d1f0a303e17c478e618349c52c6311e1063593b11a13c4ac731265d44589098247c22d6304b45c97344b70b913f07d14619a7590258c4982f849953204d10451a25c84293625605326ccb8eb4fcb187f24647c8b0d11728b807ceb24616c1c8a31724e89589b11657862c8b23c4844aceb2a623c8b97b0a610c458c109b2bc418e65b85ca6655ca493e0252aa8fe5188b12753c8b88f1521165c91f2dc53c931361ac3ac9f0b908b2dc8312e524648fb29c4a903)))))
(br 139
(br 91
(k 9 32 0x13d2eca0a5a4d44b4592d60eead85f18620c23cab0d615ea585d8fe0b8a3e57916172608a10af18c49c8106b25c4f4a58bb4fc2ed43094a4e24c8f8972cc4a44fc7f25a2ecd1017a3e2bd1d0c123e2be9f94315725c5985f2d606b57d4b0a149c1169f95f24e1fc689061434fc4f15f1764789faea15623c618bb14256c2f95e11e4fc358b31762be2bd3d1c665a4224e284c59291162cd2b06b16623c2f97517f4f427a5998b2322a55f0994fc2843b8ab51c4a49a8a15941fd1d12d11e22caf3ac1414948f8bb29eb18205410814953f13f192ba88fa3a284958a0a7a2821d6408aa2b2575691594b41dcaf0e312307f4fc810e227c5984fa3a2eaec8ad33a6257111f14e18ca193d11f2cc4f92b3040e6588cd4c43347593116a2b44288910e1625d85893e2848e8b911a548a184ca4a53cb288d13e2a498ac22961964fc53ab638c2c54f19a4ac4f85fd4f5c452d2d0a94c52904f92e47c2b64b90248c928a1a961969383f8aa3ac54caf0b12a4505290c157420d6102cce32ae8ea6290a2a14f2cc9585d30a19a3b8c110e4f4b08e31028d8938ac8659629f93524a2744a492ad258c4fd7509752c5052b17f29e4a51308f2265d93725a0fe3984394b22c29e668b114f4a44386b2de23c4a53f15b26e968ada2a1768e8598b14c456c9f3ac27e53d31102334b296126a0fea5a362de52c23d2d28620d1911326e17c3998b2b658c55a3e858284a9915232474a193149ca293f032a4e3345a9531762953d0d123c4f4730ab2bc9b89a93a29a3445988f2ca514af91515e0c4c198546c4f45986b22c1645288e9a244d75056989334a913f13f474559890e630c6251f0be49c5789ea3623d2107326e5049f8af24e53c4c94d27d01)
(br 87
(k 9 24 0x2da4849888d88f29e24c5686196627c5dabe4a417c59a8615ab08234a19864c8958afa3e2ec9299d152624b08b52ac1925d8e22822ec5889949c25e58861a522b24f8479410e627cab2461666484c4ab2824749192b2b63b9963b8ab0552cc4684508d20c5685d94a0ea498478c60c24a8968e617c23c5999a1924c88e875932234588549566583ac99162294418951264e8ac96a26a242ab89aa7e13aa59431664a4c344c12a3251b11f30c398cb22650cbd91926a60824cbb14a3245485bc8f32c44d210a5464ac89f26a50c484599592742cc5494d26a1524e91b13548561404564a08a0a6a5249e93127e27c3f88d28613d44c969311662525648fa861942c54123a3048c8668a14d52114e46c8b09f12a584a692d2362b24c85089ea36504538cb0752744ca6a4a41325053505d484a69590c32c456529175164390992a432cb791b19a47c938a748c0909569a891282156268ee25846c7f30433493055935484b294d061a622c44796d2de2b44c96912649d1b0cb4a44849f0494b4a50ab15f4c4bd9752464ac2ed2525e534a598527e50cb79351964a48d99224226a6692d15252c4785d96235ea18991823248b0952424b44596a18615346c478c3324c48cb16a0ae9189313e2529a84993a264b33ec089a82559492b218c7724e50c4f8fb1524bc8e8b3232304b9)
(br 83
(k 9 20 0xb98b9a5e58ca994b24a2ec2ca4f4ab10652caca9e1763f85d8a7afead84d55924e9185485c9454d51f14f1250ae5d49994b132618eb1521f4478b11769b8a492511623e6491d0ab294a59352422ed192e464864ae2594ac89515a2d47585ca3a27a5d894a422be474790b308d30c990a94b44845092712621cb0899127524c10ac971206598989d62343052123a2a4948b51725883c85531227cb98631565b4cb454648b323a1a2b693713a9e91f0c115a988ae93312f40d350b323649d4b13d64440c9989f23e4bd83152152ba852852a968c83989a94a234648bb11623cba91d32c1744dd1d0cb2cc1f4e30be4648f88f48428a9a96927a2648a95313547471933565010790c92c69392f4c45d897a5226a90a362d4b29151355642a44853522c49cb108b32c4e9752960a932c5d89325c2a52d09924e6084d4c928e8d97527a58452abe5b44791f07f4841fd5912125c9480ba8db7a69c6596627c2752d30cfb)
(br 141
(k 0 0 0x0)
(br 79
(k 9 33 0x2d4134c104ca162e47589140c66a6a2948e92914f0cd2523f8994541566692e19a2e54324658c40d190eb22a9083b0558aa4645b07d16a2646b0eb18c2ac8aa5a59881a020ab3acd12564dc42cfb042c4857d304454cd2564c4528949a2216b587da462569a821a064645cd012cc5ad4349c20c7304ad151f64b86738c40c8b10b4cc48438d1d2164644392712910e598d10ee2a421c6702a24c4483aa6a2b23eca50752ac4887182e94a4a819d5916a5c85583ba3a6081fc3ec57174b58a915919c8c9270fb62450ce30572cc498b914a304b10852341d412d42c688fb22a49c5d242286ce893312589192fa1265488d23c26e4a50b12649ca18b90b340c7190104291a4a48f334bb10122a2844c8a088d26638cbd88b25650c49481a164b43885f50b2a62e5291f640846aca12122abe92d4741dc0ee92875a5a4cc95840972454988e342c42d4332a1664744fca12622e4a1ad20ee5d88aaa62427d86881fc97204524eb1761a492a5226e4b4948cd12a1a47d90153559065d4111e4a4969028c840cad94d2be4fd1f20225e9988d12a1326680d68195b1dcb785f4dc182a0a421d64848310150c4bc66a562027182e92d3ed3509d0794dc4a94323e54c5c8831c64a44bc8509523c4b51908f2322349493548425cfb294c306184ea824750304ea522b21c96f2c4608ad126206458568b322a5148c8470ee13a4992e11e2a49a8852b65bc9991d25a3045692912e2753708b0ec46825d273ec2865889391e1628591915258442889115242468911294d46091d14a5d8998bb0bb454e30269972b6344999823345484b90327440d231f64b4ab04644897f42c9993740c40cb10561c440cab1272de51496921304428a909e18647842cb325c40d430972b67d87da522064688b204cb)
(br 101
(k 8 21 0xc583ca621f4a18c99562f9020bc668ad2fe4a4472cc4bc3c91a2542646187134457c254c3294262558a513c4bc6896a0f23389585ed2723252c46a5e454d78599d64ccc589526e13c33ade2662963c9292422743891e2ec23c4693508a1f44a94d09e2945a8ad23a3241f9522064595213c1dd0b059896e381b09d09c49d6f04f0cccf8858859f6409371270fc3888d15b125204c90a538c17c9307124e478528b330c594a0a260ad294549274853f)
(k 9 39 0x12a132478c89632862c6d3842c95b22af98328638cc134e2d69f92f1f693893893b221788a893b4e9486487e1928f8ac9a70b69088591e2a44e88b06488149c3a85b2563ec9087d11623c4293515621cba89d33434e649570995d48c88b1560be47c67242274eb2cc3245688b2d63ad7b0c1224255650e609396647c758a912a23cab1f62649f90122a5a82c4758832047194727e18cb9075956214478711353ecd10b595b2de274af9431160beb196613c389472324ac93034850c5d2c416c5584b1164094d23a3ec9a901232162548609a20d149c9907f324304ada161323242e9d65993752c2fe192ad91f2cc204b51432e46087126e18d030e313a22c8d0b929423e71a660ea3243244a47f2322d43e9661c42785911a21c5c8439564749a8648ee1211dc3c88725225823cab0fe6881fcb313f4a450cfb2664985c8ab294142454c911a2c48e8648ee294e307713f2525983f9c6318898b32321354848591d10350c9fa3e4597612b24a408b919257c9b91d11547c5d9310ee1064fc4555f17238c9b9621f64dca10954045282845a89516251c2047f23a3245da2a47c278668951644548d202a186092b23e8c8a18e223e9a8a19a22740fb2c5431822ec5c94123a1dc9a94714a11aaf83ba022ae304a58a52ac214529a20a19f6295572748ca4204742c42d5720247ce18afa5664c47d6313f16c55cfb2321f69a96623e4588589d0ce22cb993325623c9b9d628a23e3ac9f94708e9b9331832ecbd94b0e62848583e88f9622855b11615b13a3ac7f2cc56c6340c5d447d4317b4d48c8b79562822755f44cc3)))))))
(br 143
(br 91
(br 128
(k 7 18 0x35a4e3344d52115e13a518959861825d89b9421324183f8a31212a45792b10534c7308d132568a292b4e414a414c48b521654a360d348489890916478418a92265049386b13217c5088f14e55854a2a2f620a8d8992b2484a689f2722948e9350a348cb342d1351448537282534468cd1522d45289091e1329f89caea5c4565530990e634cba95f1762d46692111e5352d12726e8e88289946cd1)
(k 9 28 0x2522361569692312e5c446d292b25988d1864749d88da7227e5d822d7313528c4b9750b92bc50c66af6116238bd8af3761cc4b86b24a30ca3b862f63b85c9592a41cd9b08d58c24a8dabe2829d9270332ec2ec9391b2769b8ab9372be5745a85c8ad504528b32ad210bb12928c4a51b0774e45997b0a348c4dd3f13f25c494b18973125c55f035aae4fc3f94512e4d5591415d42ec4a53926e2e44b53f27625d1d075097234458a5252909a20aa15616cc59392622e49d91d17f2622cd53304cc8c90a295b0d64ac970fe9f89fa465a4324a91534b4474a9927192b18958b92bc0b54849f1562a48e9a628248c8e9763128da2a19a2365991325255445854caead227c458472aa2a29b8d3344106a996214112e93b22282555451355c41066691b1a234c9b9134fc5c5751314ac2051d2b21912a44dca888328c2d86113f4c460c504d149c2acbb14127e56ca996315a6552909946c17c3b92b34c28c6686715623c308558a306c4f89d2cd2d42c204c126e3249d94511e49c338771762ac56a822949494d13a58ca892d10b46c458af23a22a959394641dc598d309f09fa7642cb309f2766985c9454ac08f5bd412f25a4b598b1724dd5d0b32ac4d49293f58c17c4ec5152b2cc514ab34a6343055d1995e4578a75ec27c504772ed270af9372525bd5127e5d4578610fa4ad71137156458459274644d4a28a713e114bd91d27e5d4bc95d24a54959055c7757c5196315f5ec28c9d12e152698408ab6743444115f28a25c1d99d30c5453f11b1022e83b8c33041825d87f0aa49cad92b1a638c4e8ab8ae16c9f93e14615ca28ab1431fc8d93f2cc27caf0bb15e72c15c651a6494598a708a4585045653f5bc9b95b1634ecbd8d313b46c25c619411a622c5496f5157548505))
(br 87
(k 8 21 0x1390c907f07f186649152cd1b1295ac1fd410951662a458ab21168e8172aca7e898648ab20a918718b927234c4b9412a22749492714a4f84cd051723251917720a4749192f2825644f8b791e2ad010e3176202618b951c49c4aa4ea08872e213e9488b0951528d91311b17259893a723ac30d2d08daae97830d1313e2cd8713317634c5c92927e4c4458eb1664b8304a0a26a384184cc9d5bd011271728e8cc91b3024b5194d430c186968fb24a57cb11c42d451ccd1fc2e46691a2a41869a87249d1309626a5286196634c4d50116f27c8c826ac494213e6089531a5d44e85111a2a430c390c12c423c2e94a1866985d8389623044aa8e8285d856a8230c2857145521)
(br 137
(k 0 0 0x0)
(br 83
(k 9 27 0x4d52713506627449cab4140aa1fc8128c2c49724625628a55a062d494858858935154b9093a5656440d3527c4c84f823a0620a23a81a322325188d8c913540c4f8fe2062c69bae626641804d0313e2148c93312a5bc11e818aa57cab10512c13e8285613513e82a760408b323a57c8c9292de558fe4b88c91d0a34d53911d4b42ea8ca2a618518a2a065ec8b0a304ca6a818b10aba0628c3c92b1668e9151592e48d9293ac27a09d3444aa6a4744088322a2c423cc930c9497b17249c458ad2345589f2ba1f44592110a48ca38b914a1a481a0a26a8e811d2125a46c8e8528ee3449c93149c27c68a5202b414c4855234234a311d17126a819334f440cc908f192598528b32464d45a8ad0924e4948a312a3251922a5d86096f2a622cb49511214cc1922c47f09615c5c89908e0fe6194713522d1b03fabeac8a3a2a26a1f48291a7d81f49909f2ec4e8ad16a2c45c9521270c12ac928a513530c234b911627654d7509f2a6c98ac8a8a6ab7899a5e828eb0a30d14151d0994b423d391274a4182828a51724851b0d114f4745450526a1868d95b1590ce4c8358409424a8828be1864684793e1824185c8ab22c4144f51d2ed030bb2a42ecad08e94740c9e8791462548d96a20a304458549762b45c8b53ec4bc4747912a23451921454d3)
(k 9 26 0xb90b155c908414a91564d44188d1f648c8c8ad2167185aa4e132608859a22949f8a0849c819026695725a03fa06669624c442c93a5221668868a3a1a22b53527223a41501096a1640c3a8a2a0a60820c159824c88594a276918408828fe13cac8972ee48c9c9353ec24e6085647f335150b92024149a903464b309990b12a4947d9293ec6890b3164049492d152255271164753510548c10e9a87f1622d42e55310b4a43c8a910a2543eab20ba2e44aa8a03487f10e22cab2468283916211a8a855a524643b07f24a1f43c88b10a48c4399a10e10e2a68090b3447305ca6a34446841135334b591527e474948b125c4147d94a077242829c62b22348591e5d89a84845d21624a819232724648093310b5ac564a510b1634d4fb0939a28e8e32ec2ac8111d4fd37082ab242ca992b2be4d4b58af84395622d032661d6419631874fc61d7314a10257c3305d0b911c1740cc81a6a2664c84d0d1204ab055a6a8c881966102948999c60ab565150af956b588594a0ae418142558a51a22045d25214c4c8a313a4685089d40557133187172438bbad61064e8acb6e11921d972522945b10b3ec11a28a3b95628a598832325accb89a93a26a5c8a513f2421c4e325220a7d820d451668592e2422ae8293b0991a2664979b730e22d0b11e1769f8b6ac620aa28565054cc55c9988d2a60e4b593f202a093903585a8a162c66d730a656c4e8b9266ac87d07f2942951907d2342e4510bb23d0331651a166bca695b11e58c68885a7eac8818fa0fa8c96b07650cb79291194b49993b23a4084d50538c193414bb3ed3730c13a2f88a8344772acc10c31561cc992521565089b9f61f44184c91e2ee1d48e89124e4a4bb0c326e3eca51520bb40c4dd0b23a4547d96a0c14dd231352b4d3)))))
(br 147
(br 91
(br 104
(k 8 25 0x991fcbb17d3528e494c58a90651f450943396282b18a894a26e595390bb4b4594b114f4a5132625344f85594b29a2824d4969372aa0faa588a08a988a7a5216628c4d9132560ee4acab26e2f82651358d0b13507d514b09292aa27d2110116f72c9089f4742648093d24210e9491e2a21514dc60850a7e34c4524628aae82295615690890a3a09b0b34fd412e42c41744546c136a091b2a248455ac614e2ec3597f22632c9590107f1942e54f04546d5f18b23a14e4ca5217607d44c959022aa205370992ac5c8d315146c2652917c08d17ccb09b4dca789916342cc594323d05)
(k 9 28 0x42abe4fc308e31052bea08ab1462aa699cb0b158c8a89fa861465a8a51b74a44fc830bcabe8c81847f47427ea195f0ee42ca79532ca164c589d26a5cc3353712110b2052b1214745389aa0214e0908c64e8810994d42692914a658c10b64fc2049b12123c5082b89f8fa5da0a11e1f462c814641a69588328c494b927c1f4812aa4849191d2a62e49f27a194558e32260fa11327ea08d314a29c8ea42bc84f93f4542a64f9512c244c4c890a7ea1828c812842e453ad246c27d191374e44850103e8974148a8cd18c988af1144d49692513f414be94d22a474414a10cd4a44a5311461c923a4d4aaa7e534a29792d25748992b24aa585150522a5386453f2048c89f9621051374955f36e464569151064745a92915e9095208353c2264048a85b2625fc918eb50442d4f04ac9742d5d10138c8ea7e14f4149f11b2be5188ab060ba27c9c8cb17238cbf85b14657c9188585e46c6691d09e9a8a7aa613225c8f09f0592745081d10211e568a526a3f89489f9924c48c91d10154c9a8b92a413a18258a822e52109d0cd1fc9d94d10a2a4858c915a20c50889a360fe558a51054645c817d3f45453d53019ae64542d88312d42c988a127c21c2ac8515a27c4f14122a0ae8290b23c1d64b4519152049c93227e15ce323a9284f8871924ec4c88324646c9a9630d2474a99151c6246a788f29cb3))
(k 9 30 0x3ed290d24b4c92ba1dc468454b3624b28b1858996549210b347432c9f0658c14546711d2e4484eb0c94d44a4c19762563ecd308e91b4bc6993d2622a6758a316b27651ca287d2a6909370b12d44c46991a13e5d846d2f32447a062362546593911d484718b31622a26496125a464a592929429e2788e8fe5a42f93711e6889e881a362ec65897a6a196908b508d94a8e85a8bb3442a48f0b51a223c9f0691925143289d1a238c4a982176518479031664d4518d11d64c84f84f95669a0208c9824092327c4388f08529418cd111940cb3336102aa89714626c4693314f34c156909f64dc3e8a90909352765ac3e8872aa54c289294dc5983294a46c1f8b915223c1fcd128e5d82ccc11a64c857c3b91d20627c9b94f27a554c124a5884949d1252ac3f929202474308a396213a428d111a2542e9390b126423cd304f9021e49e86526e26caa84a93a2c42596b28e48c1fcfb12e2244c9822a424a2b976658659192024a4a983f9762a45cc8f3250513f10519a174508ad4849f29e2b4928490ee254328ab2925d815c6689927c54ac213e52854a02152898b5182534414c905092a264308c90c6304518d32aa4c4418a72029a83ec558a111e26c9e94f14e4944aa0a44c9f93a0a74a51d0558b54851909193e5c8548b119226c4c8b514620c5386346c22a44c9aa4a504998a729620c5a89954c13a658b913e958948a51490fa14a7d8a4a02132bb905053a5e9a992176328164c950420a4ca3a20a9589f93a1764f8538574842a44f9293341d48a9725982651325214148d15141474a69190a92c45c9c65790b))
(k 9 29 0x75aea8992334a54c8e899054a42af8bb0bb3445fd3503ad7f44d4315d27c4ac50d235144852512152c698548ba8a9554508d326a57c226aa91d1a64096b28612144cd10d14a4484549511a29289c92b27d3f068a264eca18bb2c64d45d523252684a58991a63ac5f16f2d64942be618d116a4952146c5ad2d04ac509551fc3ac3f4144e55f1a654c9a92d12d47444c5f13ea78342a191b4849589f29e8c89a8d125a4658b02ba424fcb28c929a50ca9840a82116ac8a0aba2de8c88d93262c968d313e4a48f26214f46c9485a85d9622b6aca7e236a894520a4948995d0abab23352b1252627583fa325050b08ea7e264398ab23234c519310a727e9089190b27e6883fb160994fd4307f2842b69f88e27e4846b090a461ac8dabe07d28668936504484ae96529a464a889928230ca99352761aca292d27c484e3014a829131fc4f9211f41fca10cd2b4a7a561a61a2ae96529a324a094f1323ac8991925a46cc78be0d114ab89390d2264b28c92624b4ac95d2a644ca089f23247a0212b2645885891e164a684a94a1564ad350cb27432d2909334c2c4909521292e257ca992b2b21dd151522522a499246534589353344843ba4a11a5c89a992232a4819671a66524558eb0e326c4857313350c2a4a7135264bd93d0e31869584e5355043ad4f12115727d530c39c6a88999434fc272999414a42a42a47749505053ce3202549531d64ac4acc30a929c5aa3612132ca48b92362c45a890923334649592622a29284a91b30c2a52d0b27d85584fa525bc5a8e314a2e48089310e1569a899a3246c53a3a29e22a53c559521529a94325a3ec4386733227e4b95144c20a498772b21965288c99232e38cc3a6a10e8985291310146d5713619a2e46193e0453248ea2a26a2924d9320a532c2e2404613245c95209920a8d92b27a564a092919a5dc9f861a424949688993627c55d6f12e7d96697903))))))))
(br 130
(br 97
(br 129
(br 101
(k 7 22 0x9094a23427ca710f4d43889a9825fc2cd631462c443cc91174cca084d49f2264944c8a71623245051727a4ccbf1492424cca593d2ac2fc4bca74e42748b8b12a244c68a8a2be23d190c946c46d1d0a74ac18c8b92313a22c29c9f12343c4789b89f09d23ca510f2cc3ec9191746cd7)
(k 9 31 0x47c8e9394bc9096d13613e25e4c90908d5c44a97f2c63448e9171625646497e0fa234499353365642f98e1466b88b09d4fc4e50f0bf34c47c9b8d754416690887a2634c26c9c97e25e4c90929a11a8b90b07d47cac8bb1ae4786ba320d32644e44489f24635ca093610a6689d0a10c45245915f4842744c8fe242348a0aa22d68c85388787f0c73444b8d709b28485062528208a11a22645d026d572142e9490a622c438a72fe5ac6990b30219c264d10fb0ee22c3288719aa88bf2462e4510ac9429a8264ab17231c688e22264dcc18bf14e5049793b27e47c8b85d0aca1e858909ae14a5647f1211a2a4890a7223e4fd6b06918e29c6b93f0fa524668d32d65d84cd212a25843c88919a2ecbea3209f2e47123c5445f8c714a29c1c45932423c23cd717e4dc388c92c41429b88f13a2428f8a53124bc5f91d135264a48959a21361329a94e1a2a0838a322c4a349448464864aa22549c8bb2562e22642c48f0995844e52135c21447884a2e5085889d1324e45095f1722ac4991725638828c4297e10a5991326e3ec5089c91e18c95a5e17e6889a895abe42cab89b9a25a43250922e464ad8d7242638484d718e4644aca326a42447a3e8d89b95b1762ac518532d69a89a99246d1f2ca2b2325790c959c0a64f88717625c28a1624a534b38972be2be639660c74643911f47429c6327a1d697847ca734c31d131f62d6478ac91f55415747c89a6a4948d94123214e1d88b0ce24c28249a5e4849f8eb4ac34d3911d1352161d4a696b5655117d1922742f93616627a9b8a69392426384d8e21364789588f34c6551f09c98e8981c53525c5445853542d0f1352ae1749196b10f31c4d49f09f54c274931572d63984994613c5ac8f04998e9c88b85347c464a889911e1445189b23a4e51b35cc1))
(br 117
(k 9 31 0x1325b91914a20e1fd2b0a14742dd7112121c5583f94e2365b4af12b4d446cfb143087a86404958191595743b89327248d2113745c28c60a6a15e43c3301e89d4d4a70551172ec8d10125641cd304798229c8d89714a5844858929a32465aa242c2c45389913a2ac919392024bd4510f15e29c9a939212534a28a10b220e5d83ba4656c9e8c9216b5813a80a5e8c92a13a132808c91725442c94152445c26e5790b06514a3f8c5a1e50c4e8932dc43c57a0e196438518be2ac19ca112a21e4b85b8d30f2524259830e24644dc7f0d632c3390b192478878af38c8b09520e0f423d010ba2dc3391d2721dc668c91325f9090e61ac5f8a11825042d85b88e2565c93b2b654c6988712e5252f2a223c53829c1965bb3e25c43a42604ab860aa659450d251355a408d2dd434244054929a2429c8a9aa21c6594a49214fc38d1d43c1ac6588f2a629ca49354a42729795e25e99867c46945199544169412720ba3882e8aa2da5449308e29c67c9489d14e2e4b719f4ac57a4233e545250b95243381c4958e68e8a290f2550709f9192fc508c11464942dd0f20e4750b0555432725144a949256838330ce29c9187f1a64249d9f617138c5052b1534846088f12b4cc4685b942242838a293342c2645ca922be484479f68b8478fb2022fc539564f825ea088ea4a4f49a98d1920e4b6a2e1625f85ba865542fc39a3604746c4f0bf40446caf0ca4e45384752f2124849985ba6a4e48d95312f57c264af14d5cc5393f4ac182544a689757c9c9b73161cc5f8870bf46c4848d94e2364bc9e99645c9288d95e0fea489a93227245c5b8a72764783f88f12e4ec4c84e88f2dc6314326a718305352be8584c9210ca8e8478c126a0fea1aa68789a8af3ecb3)
(br 113
(k 8 21 0x5982cd0f2744f8c714a3244a86394225c50446c5f9922bc908a58b32a242c459434044b846d21166166a18570d618e45897a2e1628591343c5acbb092a662949f15709b18e97a724788d9194ac9a82344aa2e1c4958a70ee11729c404bf15d2553510910f4e47d93e2368f85f85fa368589b2642648f97625c5c94d1922944c93e2e226ea6921256474c712149455c3ba262423184dcc723e2bc91a3622e5f8a889fa2e9788ba6a242a589f91b26a4848e8a70b62fc448990e648c5d8af4e44fc508909722366390913e32448d390b925c588992ccb714122e25e1354050f2124f8a711718427d5104b93a9084dc9f58c5054b0a715e8d8878792c412127d0f1212c44d87f15e4584051713e4e4a587f15e22c8f1172dccb)
(br 125
(k 9 31 0x13e2bc3888f2f24ec9786741c4c8cb12a5946b93d29a27224a6384fa5e4f457d590ce3447f09f98e24c978952424d86344da0e2429c8d719232c4c9254a4564468a0a0e8f863890a7247c648d152c47c5796623e4bc65a6a44c18218cbb20e32c6ba2e22e33e4fc4995313a504b789511e58c48d570ce25c27d170af4bc9ea0e1fc4bd4b11749409f485372ca4f4928652562749494b25e45c4b9ae44d432161072545c84b23e26c9284d1070d14bc9593f1764f4a50d74d44286713242c899a612125e4f8a19552ca584a997635c4e84ea525349e92512152ca4865a6a324859131352cd510143565070ba19a469761c46b87f1a652c9d84ba5e25eb883055955431d390c4a0e5d51f14325e9584fa469086719232c9a8995144846b9390c71a25292b2ca272345290d74d45541f4d74bc4d51f15f28647c4d9513242bc6ba4615e26a6389b2cc4846b8a52c64bcb494d256324b293d0e24d51746c42c4f8b913a294579710974bc35c9329223423c518c70c155c950af18e6881d8d106126e6392346c1426b8a350c4fc4f966142304990c932d09)
(br 107
(k 8 27 0x8da7e2128f97b27627e9192523a26e8089b09d46446c83a9234c2755f26a55ca888f85bd174fc9d95719628c4b95f1a64ac45d234849489fa722ac26c9c8a31a613c8f90931c31c34c294c716e83a5e2424dc8c9091364bcaf8bb0ee55c5193918e5449489712534c8f08d96e2c48495d25e55c698a327225cbf13f22e31cab96f11a1fc699352464249f12326a214a097b2c623cae93712f26e2dc928a58ee8b86098e25c9588d93555c45cbf0bb57c4f8529a6292a890742c12a54d212be324388b129a2426088f9010c14853512b2dc4ac9908f1422c5070992569e8575212ca4f4b49614942369a845a7a5fc9793f29a4acb492545c24252a3a1322dc2ed2514e8484c8b152413c508990512142dd2109954c10a4e84f30454c2747357c544a48caa424055d0790853044c8ca0964b854ca74e41cc85a3a598808a10a534c8594912141c24cbb0a12342147131d0f)
(k 9 35 0x3042dc45cb325c9d0e626c3f83525e1c458844d6923c3188d17e0866884b9564a44393709a96ebf88b92a12a3089990124a214668712c25c49a8d11625445b8ee22e24c4d8ab2920ce5f8a496621d1b060a1e2fc43cd158c344a30a29392dc4dc25e94a562beb795313943d2108d9412dcd10a718c12b43d5f4fc16f4dd212ba388b791b21e4f4648471825756d0852364a84fcb3abe55cb691b56c12a878b6a6e89824a44d5d4e46891d22e4a4a2af628a56c95a9213929a504ab89ba7e2e4a48a728a22d2b12a5b57309b8d11723056d27224c3050f4cc5745b13313e2dc4791321e4a4a69a53125ec4cd3d09b63c50499a5e1363254912f5148b92e21e4cc2dd394ec1934dd412d25e4929291a213caf92f12f524b0828d374048e91f30e16d0b05fa362bc19c8b13d43c9989b07d2542749f1331ac25c4cca342c23a6889d5e4cb099a424044a90f1924e551286838c72948f2a21c44d9232b221c9a88912f3044cc9d1321364a95f44c4751f096424a994329258c44c4e4578a32aa46c8f98e9588da0212a5f8bb04796e4f92114e13623c4a84a98214e4f823ca726a484a50bf1640d146cae94d2924d485ace304958c614a27c14e958bf2e4b706093e4d49d0d15dc46c5b92b286164ae89d29a27d1f0bf44c10a6091f26a1a25285293e2548087110e2dc5784293a63a1e0be18e8989b17e4b89089515327c6395b2961a250480895242958bb10f18e214a597512a8f82dd1f42c5588594625c8b13f0af2dc4d8a72424e47711324a4bc91857aa664c9f91d2525841464e88b12b2945c85ca1e4fc4cc6112f475211252564fcb092923a1356f080a423b86052146c31c29521202224578954e409331c97aba3384384293aa48aeaa212a294bb0790732144585294616e919490a65143b85192a2ec2543a8513044854112921c5f84592e282224af344256538b710e2bc3093f1364744593912e2749941cd3))))))
(br 100
(br 99
(k 9 31 0x1c64e428c559353dc5d85985f9ee048a667ba321569a8af14e28410a5993535c2147f02ad4942c50b421172148fabe14e4d851a4e43d1b12f44c146a4939302425030ab22e7d893899a1653c5391713d40457a0e0e21564bc4f94645c43927094b424288f0622122c93523252440c3c96315e46c465753123ec46d0727e49c9989aa7217e8487123a0c491494096ac9252ba4acb69652aa4093d704ea8af14629c45909117109085464812ba49456469664136559f65a4d69851095c4174ae9421250721a48d91323a4ec9788721448a720fe4e42992715e5c4aa8931163a8585992d222c48a6a0f746c9593512e1cca78a322629c9393340442c3aa0e0855645189b06a49c388af0b23c8b58b5a2e14c21c8f0fe1cc4d48b0d726c564790874fc8988ba0e2167d92a6084789b15d24a0c48985d23653cb085530a4a44094206eb881ccf738c1f46112b1c6848cd26a15d41c4090b26a4a4808e3129424750519ee6149391926a2ec9c91d24a2ad571165b88c92910b2dc2dc718fa5a446d4512f57438c6108f3347d87d93329e624ba95d19a24507027d071f63e91b15624c348510b7185390fb40c3024044980d03e17c43971122429460c229a3e8fb2941f69c94e494a9)
(br 113
(k 9 28 0x21613610a21647a4a24a58a1e4dc4bc9591732c32ca70a713e2b2a292927254829d892a242c9b9032568d82a4439962c459a6a0eb23d190930bb27c658fe14e07d2a43f9962644d92e0850f246c8489923a4f51726a0fa4b92f10e3885d8990e2464549812e246d1f047880a2e4f84b99652c9c9561162de979093022a49489928c1d622c9f10310942ca308f24c49428c8125c3185197612228cab048a36c088b99610b122409490e24c8488822322884c94e055255350a72163081f48f0924d44b8952c41664aa0222e10e8d93314e08a4c8310820e2288611192044a4b118133442ca324a5497e0a914512247a5e13e519352b2424948991172fc585390bf18428c429424740ae8db0215327e4ccb585191b4649a966a88548b092a23c8b8e24cc50871296478a71f653c9d93725247c9192b28a5eca889711640c9a840d2f28c8491d2ac544a494727645c248550c643c9191d2526048d9620fa2ac2a4405712322045887945c26a8b9160ae2ad0311721c9d894ac24744d5510fe659ee03a1d610a7b95252c7d22e42c2991f27a2642723e88a4742c9422022849e8a346c2881587a10c1889e97523a408548572c21148e89918420445c3e9392142c8ba4941324947d42426847585154142948ea1ee2048904c9029a823e7ba7ea88464a92c4b7)
(br 117
(br 149
(k 8 30 0x9484a4b74bc609472264cc928fb0b746caf87724610232c236409ee4cd1717127257c8daa62a62dc5889793e878a2a020fe9384584a4b727c9b0cb25e5194f24a4248b9551625b8c114257c48c9b27643c97927122136518fb0be4cca98a5206255371012528389293914746c2dc92a522241f5190633026849112915c9b8a516245c46c51a926b85b92525e3428498120e4045189114a2c43c92e0e645cbb05712648c5b89f182578284594a92dc598af14a4ec6086925e2c449)
(k 9 29 0x1322651b20227c188949ee4e4b89523ec4987d9ae53c848584bf26e46c858893429282e9821ee3984c9421765289726a095304478a510e24c308b12122eca311b161494608a30ae24c508a522c1f44f9070ce3049a8a331a1342e8750aa5787d843a6e4cca29252522bc24c4f952126479961024d4898b124a54435c4087116244c5788f28c509091825589991b0f723246cb88499f659c84a5e44c3dd2712728aae89988b21240446cf7162514bf0993043dc3b89724a3ec8f11b1354948e92721232c60a1e24e3044251b162474499130c13dc4250f10b22c2525fa4a3ed3f047a36474524a92ba26c8c87f11b22c898c109949c7d9092ac2369a88f2bc57c4fc9397e17e9793322624a49ca798114a25e5fa1e1822149f13f21e21c8f08f24c424439463ec2a44f95e2925543f88713e60c4894327a53c8c90f2ba13223d2f08ca5e848859462364586089a9527d9eea996607d13c9491d2362a2585250b35ac27d4326e2023045789b1321c83baae11e30859a26101265350af424b709b94d0c14949789e2b2ab8c0aa628a9a897ada2ea588204a112632cb689515e2cc9e93514a4bd6112510b304474b72ac938b08cc9355c4999251131964cc9a84515e4dcc114d08f5856d11d60425e119663026ba32166152a48950e40fa478a926a264838598a92ea929221561cca297124e26ab08b15a41228c9692b2284515610a54f5090a2a924f49293524e8da2e21612728c9189f182b091d27213e2cc6094723a4e4d70ae902878890598952048530226e4bca399604524a1464c93910e132a497ea985d4bf2c417e65a8a1ae498584b68b1204a989945c2ccaa88522651c9f93325e49ca29172b2584a114a14632ca90bf1465d8928999660992fd272ad03))
(br 107
(k 9 27 0x4a822d0b304255490fa4944086711b2143dccb08b2942550f1512c4254bf09f2dc49d071490fe50c32d010ab42c405272a621e4989f1274647da2e135254428612922bc5288d84aa6a7d87b91641c5388717e2c45b94602bc9f3ec9b0af24c8ba7e09a9228d82542788746d012ba2465392512754442c92a122369d92913532c2d8a991722c46d2b11707f46d1f07f2bc4b8428cb161142928b11824bc46d090cb24c54c4b10b22e4d44911d2dc46d0143c54c9797916e57449a7228c1745244f94329624c9908e9329584c8fa57c8c85587d32c46c7f07f22c1f44c9352563050b097a5610265a121029f9ee5984d849a4e48c9f94726a1c4ab8955848e89a94d13c959024e45846088b27651c858fb22e9b860ae221627d7d0fb224c0851c4990f3048492322e474a113929c528a99622ee1629b91923a102858a532c32c588bf51429c47c9f93b2cc918bf0c12c4528a346d0302ba2e10c9793b0fe28a85885aa63dc838fb27224c9485313628c8f)
(br 123
(k 9 31 0x12b216a296e55c224609561849994905484a956224528a12148f871117304439352061844592b46c5248591f0a6966ac8a510e1663985fa3a4c85b8b111b156509614a41564a8891421f41a42b91d2cc3049f0c221d3910b0ab46d3702a8b316e55c3588b2fc588a909527c4b87f14a21c16e4c89f0e62f95d0c2284448aea56518584c11662647710b1434ccab899aa222cac94d0b34e48793723e4a42653f23c5144d51b2c242c5748f2a22ad2f0a296e464508a30ee54c9e8a512a40d0909f0fa0814ac9a93b10e1844496e22c5288f12a16e5194e0632cc4f8a92bc42d071f624e1cc8087d2722644287712e50cb3252474ae846c3f90e425032320ea95a5e0996041fcc11628586090b151294448b117c42d0f0b320657c631391624783e8ab2fc29481a8e2bc9d85894722c46450cc12b25143049d92742c2cc6311612a9a86108f1c442cbf10146c404a50b32bc2ac529622924651d45c4f48e8b10aa2bca89852e22149a8892dc4f48c95d2f2302559372b24a445d7114a184818b112a4e44e5352a4cb)
(k 8 31 0x9b92349c49d252da28a8594d1235645550910b5fc49d1d127464494539452c22acb3a9e25ea189385f8a92050f09ba4a474be9390b15142a51b1335b41dabe21ea3a06206958558e64a46046092727a4e4ae9512c21cc438bc95d182584ba951205070bf23c2ad131271694ac519612de46c4fc8192b29ca791f09214e5585d91e4ec40881a5e7d814254a0e4987d91627e2c2658938ab296524a695913650c3995f27624c8593f23e2fd032cc32caf0604aba8a464528b132c549612c622c8d94b27e43c46d250fb49c25d1d0fe21c524a729a1431375145150b24e4745852f266212c09962168da064f45789e9250ee21c4b89f2c21fca188f27e83a2e15241c8490f1625b86088d91ea985f84092745c4dc7311621c9f9390a498145c3044aac20ea9293928a54d032522068d84c9461271f62a43f8bf32c879551420d44c94e47c32caf16e33535))))))
(br 91
(br 117
(br 139
(k 8 28 0xa38658faa093732e52c5795f30a5cc9291b24e95827c47304918234b913e5098d11e28227cbb09f9266b86b897a5651c91a6a12b624d29971414d49386ba162c48991b31a5989a90b43c4ac5d8b30ee1049f90f14126ac58af4f41c448c9a93e5485843888914e5ad3525e0b7a8aa08f71c6684b995f4ac9191b21eb88898ab47441c608752362cc56ca3a822b697839a4a2469b8a79ee2ec5d4e31594752109f23a23a9392f2fe2ecb596113f5c448c5da4226e4789f92513e47495892a1664c9b92324e484d712b2ea5fcb88af2be32c5588f23aaba321662568c96b2b24fc4ad23236276909471234dc264c59c628e8988d860a5e2bd3d1651268789b96b2ed09)
(br 144
(k 9 27 0x41c08f15c8b5dcb08a7aea4bc2c43d10f57c22c429752042ea2ea588852723e98935c1089586b91643cd694e1528088089c94e5d45088104246815c8b14a28411aa795224c28c5f04211622883a7e2c86997527210722c2c8ae104af8b09472042f82050f0b20e4b387627297ad60ae0ae2be5882b9161621584107d41c22c451c65655d04231828c8388f05638c3eaee0845082c91a0ae29440952116208ee08f4bd5d2362ac811c625eb096b26a0eaac8410e65fcb98d310722c4bd0f0394e44bd894941ae4085288b4942e8bb9820faba83e942102228412b2234aa98942441c2949789d0662e69ba5626c6584b17e24a938ab2f223c274458b794a2c4559ae1269c8a8a5216224d5512b38d41035c25a5e4e4a888b27660cacaea24a108a70ea33211c719271ee5549c849a962b84bd395ac0fa959392362e4b0abe0ae808afa1e598459411821c4808a10aa1825888d13a0849795e2ec13a1dd5d2c22349c8552a208f574949165fc718baa7e09197e3e9ee21e578dfa4a11653c0503ea8653d0707d6642945880517230492907276a083e9420e638c9d9232ec2749284097234ca08c109d1824589596f35c9f8bb4242746645729e5052712714f48c3986b2561ee71839a0e2c4a727c46ca192908b5449c94116627cbc8ab1c64bd1d)
(k 9 25 0x17116253c27d192a26549e91d0bb4a448d87123424a08d721e2c23052515d02293e1dcd349c2464592528e5fc8791d24e4f4358530c64dc7190224a4e4af87f1271647b99b27a22c549712aa4048e82fa524248796627e2045d88928e29c659370b92c22c49b9012a2878879661234a4d70992c22d69293949c16692a9626e5789c90118424e92a829a84f90923a14e4e4f713543c930711620f425293966424928bb102475130494d74fcaa8a2a0251cb28b894f1829c8c38931165451d10b584bc89ca324251b0a918134c9b91324a575070d72655b35c3f8af35a4f49a9474fcaa90722648c8d91d12543c44c9aa721ad205290a390f575091990ee8084ca9e2524e4a90a11842823e8899664249b93d25243cbc96b0a646c8e94f5c52f1651721ad591ae534c1312644aa88d27a26ab8860a7226e80884a364bc508929c60b94245084fa72405450408a513a38c9f46411935c5393e2d2929073120fa9793509f2652909b91b4951d09f29a284ae8a72c41c697935272554a190728e1144c897a4a1729394b0a34dc8e91350427ccb89496246c9c85f1420fa4249292927a97831a4e2be1329791b1166081f5291162589491b24c1029790f4ec46d011092264ed450a725e2c45052538c2848da3a59838c9ba02614528512b2204205290cb2c4265950a72ec8e887a4a2e4114a12a52b)))
(br 123
(br 79
(k 8 29 0xd328a62c2768f94e56cbe9611422e4214918524e8959021ac5c82d26a544a6939159174a284302e5632de4a52b0fe12e93af6584af9661a6b2858cb317234c8796124c1a6a18851265fc929571725f89d8d30e629c8b20e10a5fc9b084a8251517165116478a18b324e1cc2fc8f0a08e64d84789312526c8b0bf28c4fcaea0e26a8789294d2326982faae11a16c5149b0a641cae97f14649c4bcd313f55c87a568582d89b23a4843e91721e4e4a39573060ccaf97311e47cc707d2bc15c5f8928bf5d48e8a51420e21d4b904b2568b85f8d609d4ad090a54d429c35b6e0299a6259232f645c3593228e48c49b1624a294bd9092b645c5c8a10d6638af12f26ce3)
(br 104
(k 8 22 0x46c498c719617c42c425831272125992108da8e4d865a4a182cc8978cb216ab8498ca2b24c892a8221683841ca507311625c8f0b9224b895f08a2344c85518269869a3e3a88da7a16607551c1e98911a528a394228e8493d097484ba8a9164a28a3126a090b24c4593b15c318598e648c52c4950928224c949a61665389490b26c4a4a318b55c52c991092966584092541c41d2711f0b249c8b8a11362cc84a8a23e2ba2e4c48c723e9783f16b53c3fa4202132caf12f2968da5625e264286479a62429191f11a2c4638a1a16165494978b1216958638c589942d350cb24645c95890ac28da1e13d2cc4d88d91a5648f8c4a421ccb2850c430ae594298731264fc4591e28c4843987f12621c3888b2b25946598e286a085149934c25e9e94d2a45c5231454d501)
(br 99
(k 8 23 0x2964799641c338530fe166458af14b45c4ed1f15626c498cd13a3045089a84749b11d2842082093a3122b9662bc2cc8b10f25e13a6592603f2944e8388fa2a4609a610a2a4614ac4bc8f94616622c47ca32e24bc2cc2f99745c9a91946c1f42bccb15224c51c8f1422ac4d91a0cb184608cd0b32e48f85994251c4688f4242cc4bc1f53f34c4754b0a932c5fcab083a7e2f89b28e1968788791e28d0b1411022023e9212562a41f48d1252742350907d46c4bc2383326a5082d91d12b40423d8745ce3)
(k 9 30 0x199469088f08532c2745308a13a2e48788f14641c972ca17246871a3a1c645cbf15b1a649c9d8870fa23c87a7e52c0f49b23623a34ca70a54d432c1e96223a4c88b942242424c1087a42242958a72364752311d25643d0b0b90b246ccd053d211822848d9292a28e93513223c2995613b22e5752329a52ca293d2ca5049f90b0b914e11c5287d23e48c3998b14653c4d8af2365c455a560c29a852a0212620e8599a08d294669961024ac3349b2642348d8a321623c8f8a721e5891616134c6589b15623c5f93f4e450c4ac5c91d246172559352162c48b1c626caf92f0be2849f8991822fc670d323632c41d211c60ae42c979912325942055529a4f49485c8ce2424bccb15e14e2942f8af5c44c8a596209666a561623424fc674d44845894d23a4f49186717224269a1e0431a60a47192b484559251329c89e89eb0229a9a83ea4214e2364ca72132272b2aba1a69f8cd40438ca12a434c544559414d44951d25251434ce312329649c87a722461169c8a5a4e4246590b15c4a4b109fa4642c8f8cb212aa8515172728d815d3907d1d4588a791b47446ccb029a5e80a4225e50417c5051f2044d8ba83f494264930338bea788ea022828b897a1e22e2c88b85f1d4132ae97124215c589410b214c4f08107e4948785f32a8488f93f13609ea791632a1cc8589b24e62c94869ade53c588cd21e4e48d8a11f42e480880a3e1265890f117132194c11754842e4a10a408a4286090232c668ba23e4a4204329721728e9950b946c878a2a0228a2e5170b91163a82851d38c5d4a31634f44fcaa90b49c7f4acb3))))
(br 113
(k 8 25 0x9089ca5e5dc5989f574b09292a25348c94113a2c4528fa14a2744ec9f4942269589d282a284845d89d24a47c5f8fa918978b11521d4468b945c28297b161422c48ba3a1394fc5d8b12a252c478a329c2fc9921625e07a19c8113927e067202979751625395217e928bb0c49211f4549952f259c5c96b23227426c57216638979252bc4aca38bb47c184539451669a8548b11964c8498c5a8a4f4a188096623ab29611322c49288126a8ba3623e23e46ca107a52cb895d166035204308a72941424f85798e224a68b311a3a857a7e0568b82e8820fa2bc9d08592e2243b8a711e24c294d30b64a45594b24626c8d8959465545789296632d8b13713731c8b97628e4c84f9172fd09)
(br 107
(k 8 23 0x24e4ed5126a2ec5785711e4dc14e26eae9254bc46d1d0b32c457a4259446d0b13216680a1e16655945232256948424d350442c8d0a089b09b22c204cb16228e918b7a3a9088797626485a0e09aa4e8593e2364248e92b181204a084795e1168c8bfa420e624c608b114a4f4658ee2363f89088b14a5d93f07749c27eb292526a4f44f48d2429189f12f162212a288b21e1629095f13e4fc46d1d07748cb345c2528391d13e5c49a887a364dc558a10992cd39)
(br 139
(k 6 23 0x8089f28e4ea4e43c2747310150c44d57176474ba88092f21e4949a98346c5894b1163069093d15e5cc46d2332c9f919)
(br 105
(k 9 23 0x2c8a6a38848fe17c19c6b2860be14c3b8a91829c85291e1a25f91f11f22c2ea26a9ca5e598295394fc2a2528b91a247c2651b12f4244596511a2824e8ea0c751ca193f1824ec9191f0d127e53d1b40446c9492b47422cbb03893a2e490a864fc3b91329a62c60ac24ac2e5390731528d8af0a926415c22c8d4f4584ac8a949423695aca0b90e61c454a7a172b088126a242ce8ad98227a4c84524a5944f9a215d57c5fd612725349e8b0a4a2a484891b1622c4c9662e22cc544d147444cb288d13a0ee22d2b12647c4f895a7630421c4e96663a1e2fe3454113a28e6382ad275445491b62c5553b1096844d499296152a28535414fc15d711191968088f9762362151d06393e17c9d9352b65549f9453025c48c9592d64a43fa562ba4acb590124a8789291b2a252c8e93f202ba85bd2b09f49c5bcd12525c4a284ca6a212a894b0754fc5490f4bd0b17249c5d845272184608a514f474ae8af08b29d211390b2534235010e2574a910124210854a5e5944a4a293f15e62c979270b9184b7961226a0854a4a0958fa24d4107d564479292c244c4753907d2a44950f12546c2750118211e4598e2724c846d2923a2c24a48d87108a554a888d48462415d592a4b28a392b5045049912751449c87a0214652ca389314e48c2d88b25646c90982282234bb34431c9594f296474918b91324bcb094712728294893a02514ac88b42d07)
(k 8 24 0x4a4671320b34d49d29a4948e855137564b8859a364643442ed2754413a6384c96684893a8a24a5345052f17143c9ba56236ba84ad1b29e2768990f25e21e24a574a088b2022ed2115d44c9d89284990213aa085790f22d2b13b07a12ca704689d14a2c52112b5752310f264630b644c638af08d22c234bb08e2428789711b24c22ca710f1ac15d5d344cb08d98e15e898ad9ab4aca384b0c724c5184597629c2bd2326c11a8991e0d107748493996182a28b911e1cca88a327c5048d82859744d3f11b12644cbd89f2ba25c8797e27e0fa4b94f2a22a4a58bf13e46c3988b42ca1a0e23642d1f)))))))
(br 85
(br 101
(k 9 28 0x11d03aa165acd126e0c716481a8e2064c8b3a461a229868a1221651c3f9f62464953904f8d62927d9190d11fca794e27a19c8c897af22c618e9387307229449a164e440c2ca4618ea394b0c73ec40c7da9ec58564c11f613e4e8672a224c8492e20649d2b03f98e0b24f94f13248cd310318e53c54897a165644996608d2525048c98931c4b92b3164746993b0d62cc34c31cd14bc848b113248c85a2615227c4988512e4ac5983485f0e621c3f96728229ca796b31c4493924229501103068a8e5f91323c404a391d26e5249085493e57842c818a72125f9c6474a3a065acb795b27652c318c709f2744bcfb12648c23c4fa4e10327d2114f44c292a396b23a48c4995b2265bca5ae2167274e31672fc23d091031cc2fd1b1274ac23c9994f17e5743996b29a46c5394b242808af45c0d659cbf14e45c59c28cc112e26c438a533e5fc265794742645fd671fc152979f61095e44e4fb53c16413d332363eca0897b1e49cb39770ea42c8b96616751c2652f5bc4ec4c94712545c5391e22e2ccb10b3a3a5784c82788f2328b89b1a65444852704b57445c979214d417e8b9c61329d8598bf14c0ee8b89710e2cc1dc450a531c1f87f1650113d0279092cd7f06e5dcb581f94f12c5188d24e26ca393b22e2bd2b3dc2044a8671a64ac27cc715e24c8081ccaf13e8b88d84f13e598b789512666c275090b32647d9850ce2bcf70a723cd7)
(br 96
(k 9 27 0x63a6a2049195928e1a2478891262e417e205752425651d121284389352322b2269471362d645c8527232e4f98e17e45c6313a35a17ecb91723e1a64b8999221cc4aca38635ac588871122a221c449a2284a711614e4c88f91e8184048e94713e2828b8591225f846cb58489325f88b97222417e929361b8b5a6e13695846c63ace5e49089f2022cc8b9232565fca709b284166319374bc65ca39352a20aab58712164ec9b92b1424bd4f02697e8f84c88ca1626c8f059a7253c47863a4a51ca08992964ec4f90b2562986385fad651d0915920623c909472022a64f89b1592461fca38930ee4245196b0d695848cb314c5ac2994f1129a8268632d64ecc70a747cd33dc2c6166958711421264d98e122a98bf0c74742cd0b09b5643f9510534e453d0116226447a2606e4e48d91714244c505271a227449c8129e7d853434d0347c478b122e44c5f9761532ec8c88b1362649a95e16b54c5452f12f4e4136938930fe21cab91b1eebf88ea424d453d7110351c2665394745c9b87b94211765cfb09113245c408408751324e49f23c54c4c9210a765d0108b94727cbb10944c4d42b224c9e96b0ca599351127b84f17e17c409470a62424d85fa0644c9b84091e318af0a722ceb)
(br 141
(k 8 25 0x9109d31c2451f0b333429d710910c442ca78eb19a809170a498e3f88b91f2e42f845ceb1724784590322e2a4449351a63ac5ca420b2335510531ae3888084054923c4049d23a09d214d71171c49a9ee45c49859ada2042cceb0374d48f909252212389320912649a91f2f25a48c84514e4248ea0609d5149e9392124d454ae2206a888b9192da2552108f22e2da909725f82548f0d32a4af06390b24e1c431d533dc8b87f20617c9a8af1d62e48495111e5085988198e8985f92323e24c848af22614c35cd32665d8549272da18e5d8d715e27a8b92326a7d88b8990ce48c9a8b32e2534668a70e2474758669ae4acb10a7a4a2bc528bf13a35c2a48b13233435ceb1121d64788e9722c440cbb0bb3ec35cd328c0e2699291722ecbb95714259c9b87311248c598b128e45c538991513ecd1)
(br 93
(k 5 19 0x9395117e45c8c8692822e46988914a2bc5494926a10a105210bf13e35ca31471ae58828d0334525)
(br 151
(k 8 29 0x698eb09d053244958a50759ee2a48192b23e5c9351a6928410530a42a4c70fb18e11e5fa2e18e2e49089511a5385285f91e4d43388911a254698ba28e228298a74044d44a84f92b17e48c8991d09740c245392cc54893a020be8b88f99a166538fb2642e4638992843dc4c8479d658813e5c4b334c498cd0674aca385d13a44c5091718e3ec5fa1224644c5c95e1666986b12e26c2785f14e2344487719a4c8952565c4a8834c9388d2ae4c8a52a2339011422c45793904531c9088f1f66b84792b11a254668d71c62fc0a85d26a474489390a9264809712a242412caf1262c4698e210923e2289120223c4988f8f714c2d663a562728987195e1ee588a52463ac3dcd710323e4c8758f73ec14cd328c23e6398b10e17c4489b0ee484b38a12461d4a390113e2cc8b8a711e3ecd1)
(k 9 39 0x55c990bf2cd232263ec638a12de474a782048531c5853b116504a591f2a2484f70f721c58c771414e44b89a8c709d3ad2712729c4488194f2841328593d272524a592108548cd70a113e95863a260ac90a2749f3ec2a44751f38c2147d94a0e22924c9a610b35c5f49414627c5393925649d252263ec508519d617cb91531272645191f16634c274c71fc44c2664ac810ca2823485d0a490a488918e213e4c8a949428cb90a89ae2a4819132ea5c4808f73accd05ecfb1c692885a3e424205270a35844b8a711f2948989909b24e5449c9ee17e9a8639ae2069186b91f5ac3dc5f9d69b8494cd2262e4638fb0bf48c4a867152578999390ee44ca78bf24e38c7588914e35c4a8af09f4d4698b90f7484b58a78fb24e484578e34ac8f90351c55c9092b2a648c89833a0646419cb326a17e938af0b93ac0acd745c2524c9031f62cc1dc438812a2484e311f2e4b1117022e5ca4a5f9211173ac9b83114624a38848a122a2668819167b89094e1a68f85c9f6284578819625c4495470588cd1522242ca4a29438845c4bac6b58929a65c4a38a11254844956115e71851a0224a6b91e0c70fb1423f8eb28e4cc69899a3e23e6b90913319a3ac848b31a64f951494204a093218e2f84c8b92bc34c2e4b323c28d010752c54d09398e29c8b8bf15e264d1))))))
(br 82
(br 101
(k 9 30 0x12926e494ac94b2ba254818539024f44052f12f5c48c93908194e2ce3ba42424458539213ec27c5392126a29a8c8fb21222d1714b13eb0941090a2e0ee7b87311628c40ca709f624aa91d1266941282589f09f504b488b91e29ca8aea22e108ae87a216249621212325488ea2e4044992e12114e638670ea41c0e52b12155c4b93d09f424505172029d853a461a62c44d92314616249881a1625c4589935c312908612c25349e9692721cc8086888127a4d4ac95225ca888b1324244d4b089929a2b2484a921259ca18d745c5853b10142c91a1e0b120641c8b93507a22c4fa4a25451c491123442c51d2e2554b085d10a2642c90127243812b0c64f93a75848c7934c44c870d724c4ac4f21634442c69a0610a544249090ae24c3e86512a21c958d123634c1f8688871a64784f27240c6711628c29c730d710a24ca7a520ee0ae24c398be50c4a89390b23c8c84994e1ae4382151b13c214959354a44643f07523a4ac8788f34c4844791923a4246892b28c459ee10123c264932164648e93b27248c9495225e068aaa4d50b1d49e9212c635c9c90107e43c8c8a71162ea484ad92523244c958fb45c21c68a3a0d74654f31cb310b21e40445d612a2202719231264a4838b10a707d58c31c8b1334044852910138c145091a6242a88a09122a4574b127c17c7308ba4221c5890146c28e6388723645c9b88b35cbb04389713e22c4a971112234570ca2722483087a26eba84fa561663986891e09f4ace309393e4e84e87d8c210e6898e18e13231952132534235612823444a8308a90f4234211621ee8c84aa661612749f45caf)
(br 76
(k 4 8 0x549222546b95915b34435c57a8247cd3)
(br 81
(k 8 30 0x13e408d14bc9588b1220fa9c843a0e18425e5988b42cf712a1725491b276698959c615f2cd3513b40c22c6890313e2c4932021022565c87323a4cc4793b23641c4e903162338718ee55c3449726e13e1ee48cd320223454a3e07941c488612265ac4b90b2725449d91b16654c9a9031c65d89b92913a23c3b88111627c439ae09149c6b95e27246c4891d24223a3e830a6622c928469133443449f06888d1c6978a92665648d8421a21884fa4e35c24c54a0e09f4e4838d13ec302548911ae41c4689d0c61f65990222646c499074045044888b2aa4bc2a4d11665a4a596124e4248d8a0a3a1225d90142cc7)
(k 9 26 0x2160bb31c9f22e3ac4b8f71ae282948a0a022ba538a91222042e4d30d3282689510b923622e33241c545214dc25cb90909ae2064652325624c85a360b2484eb0492cc15f3ed214a4164d32ec34cae9ee059494e30632824844b90714134c810b315134d2f0fb1a627ca90405172ed7113f2ccb342c699024044ed210e355c232908fa0bb42ca993b0e6838cc8ee26c46c90a8e0874948c9892764f422d4157426c26c3ea0e49892881a421668ba5e0b2b8841c7d2a45c44ad214e42364994e0b2176908811524f89099922e53c42c7f10727c42c511222a426c8108393e538b32367d98e11b26c5391f21e22cbd87324e44c818439a61362cc3f8872aa4bc51d41122544809431f624d0b04997229d0712f48c4f9a24286395e0439362ea27ca7a0647c838308a94e426c9c91b0ca1649d9173ec41d0114e2442443ec3314142c9c9012cc1228c89f0a94e44693d2b2202b6929139504438a138c1f6438689265798e15c53c10e51c8598e92943126242344b095121212259849a6629e4f93d2be9789709f11652caf91b166538598b910248445899a168784388d9f64244b94314e9382054713e1f65990b0932a2204a08954cc4584f9a250d8b09b16642c3f8e311625c8991b08127c498ae31615d1f03e98e42c4bc872a224445a0e1222cc6888da8e579a60d327ca987710292afe38c4a88b0b943caf8932aa1a68d8612065c4508972022bc839d613e6b91e08f3acb1))))
(br 101
(br 73
(k 7 22 0x13e8b9432c623c4bcf72a213e7d8a8a162aa998a294e01abe8a59c644c5f91d19d22e5250f04f0e623cc112f25627c898f721e475070d728a4c8958991ae94819c7714e2424790711d2649494b2463048c8871f613a5fa3613e304bb)
(k 9 27 0x7523c4ad0321e21e6b90714e4845788c8958a93420968c86a5f49490727c5491714e0ce3188b0819ae4784e95143c94a4a24e1fc9d91922e0f52112a0ce2542589231e1ae8192167427c5250b0440fa43d0b17e45cd10771ae43c8389527622c5388f5ac0a68c8a7116116bc9821a145c3b90f2a249c41d791a223abe854b3a2f2608492d64a4570599ae27c870432324f49488b0874847109da422fc182268791164f8a4aaa06ba5e17c8711643c5f8c626e504d110f5ac43ce308711927d1710b4a57b2044bc4dc43d270862924bd0310f38ca293e4ac4bd1b13b4641666b8953dc5545dad608750c4f46b1ae2bc1e4bb1671ae3dd451f625e17cb30f71ae2bd1b0711c65bc5754d5c5170c1024a924e8bb2322aa8d87310f3dca888d9a23ec3ed33146858598d724a132af93324e3ec538af4a5351352062ec8ba2608715e7191312108b45ceb1a23ec345070bb35cb19330bb22e43d030751ae97844c874ec40c4b08720e0ea7b8fb1ae2348788f20423c578672a42923394e0c6958688bb1450514dc8b91b40c18cbf20e2068787d90f4cc898e342c9480f26ba0638c5788b2d221e4649291719a4e83888b2a47d81b94549c0cd6f1071c62988192728a206478c624213275a524fa8e14923a5f8a72562868b89f1463ec598a78a293e18c978af2962ccd70574cc345290a48c621d070c1322938a39352865750f1492ba604a28a2a2e4ac11d3714541c46ce32de292a584fa6613d46c9a90328a35cb7af22ea465710b349c77674ae84eaaa26ed491b09f41c49d452d60844d5810ca12451cd714e2eacc92909f62443c51c9f14e2bcb58c608b27d2b1331f65d47191b1aebc8879a207aa4846c7d2aa0c646c9a8e21244588d1821a871a3a0ee1f6609769088390f44d23))
(k 9 25 0x23a6092b13e4bc41c0e6609292922cc9f22e40c24c818c146c22c870488fa9797e1ee5d46110713545cbb0b90b945c5f95e0933dc9590b13e51c9a8af33446c8b9a211e22e608609767d80ca2bca39d64bcc129c23c879372362163892b22640c9d9532fa4d4978a722e176838af49450ceb0961dca591f20e6090b1132bc9290327a5345c8cd1f64a4689490fb2ed230bf08b1d6254a289f5243dd4123e1a248d070d645c3985f92613eb485f94e4ac8988da061d6608fb19a4c84f8eb26a29c7b92f1262bca303349f12540c9b2d62d64a8a39f62ec4951712b19c2744b966302505350eb1763dc2994320619c9307d1812de4bc948bb0c69284ed212d24ac9e9412de23c949f629c4c96b1232cc498f728c08f465030f715146cb303745cb88298eb24626d2109d1174d4b594750421c8b8a31dc26c8b88ba4227ca288f13a388931412541464f83909640c114299264ac27d372ae5348d9252162428b96928e4f4fb1032a220813a3b93d3ec2ed1715122e598aead212aa2832a8224a255790a428c5987312a1a43c89b2563ec46c8ba4612c23c9f1265389a932609ae1522aa40c948a391e45c4997e17e7b8a109929c51c9512e26c08b23cbf27c21c4989f2cc2bd7d11b0bf49487a6a0a92329286b0ea2844689b12640848451c9f2fc2051708f46c2fc93136474959351c42bc40a9a2e40ea4f8cd23629c8588f15e518548a493e254878b331a4ac8e89b48c47c8b90f2ece3)))))))
(br 133
(br 97
(br 99
(k 9 34 0x29458c574d10e4a34aca52c25a5032e25545d8aba0209f4bc95a5a25ea48504a33eca59450b94542548f90123245ca28671252c64488b0fe23c969921614947112d50c14a92a8e10355ca59494d424aa3855a6e1c4598c922e50c34d414cc2e53f0818d3494b89490e24d45da1e14a44c295031a445420652c47aea534999352c217c8994645c9f90f2344bcb191f10959cb88bb29a22aa194b0ae4cc9a8c92ae45c9fa5212f296479c62ca102518c910a56c599430852ca7188719a23e9a9912528d88f88fa964cc4691527e4b4879434744fc9b9430718d61742c90113a0a54242b4bc3254b14b4d49488090e14a2266989e2122086994b4744bca5a3613e0ea4751f2361dca321e334b708508119c23c890852349489f2e25245d8b308f2742084792a1563891d10e4d4d7095a1e0ea8f91713a51c9b88e9a61fc2cc5f08194627c2f90211f14b4d50321c34c8f15b26ca1831821d352ce1a4a08ea1e42fe2590223cd709f3ec4d440a2610e14243c7507925c408408fa3ec284b925e22aa08448d21024e88e93623ce306b08f9f64093f22638c4d8b30b235c8088721e51c950b30ba17c4794522a574439131562dc328711361663e89d1f61a4510598e619c2391f0d21743f8810f22d24b89f93e2961a82546b25e19c4b85309a22c3188f91e5188183aa3e50ca293325a46c4582b28e43c9f88f0fe18c8b8d71c64485193607128c3195625e5b84492d44cc930429a504c89692ea23c608d310a57c4b9a559c32460a2e25a3349b9294944b48f9766044a4d712d28244cea859302664a492f4ac30440a7e19a604d11992342e54508f27e5251b0a52be334b294529a46c4ea0209f1926a4458cd16e45c979791ae5a45d8a12024cc389554b4a492508a4dc5653b1614fc25a52a9a5f4b29455741468fa3a15924a5ec95981182102505493245048d1495a4b08519a20d6948a497213e8e83589545c25ccd45507)
(br 139
(br 107
(k 7 22 0x969315bcad97f0b72fca185ba5e0fe1cd3713514a4a4508c22622548507f45422d2d0b108f26e978ce8d95d2be1622922148c94314a9788f08f24c1f8afb3611e9b8a6a960ee2784088f20c5fa6647c494988810c95242549d0b52fc8e8275492c452c50d6160c8a92b0991692c4528b74dd0f0b114213c4a96117f46c3389313b21c46c6497e47d0308b41c11e588b708f304bb0b30bf40c9f)
(br 113
(k 7 21 0x758ab4bc4389723612e46ca19490f218cb10893348989f91b4242dc8d97e25a3348b11b25420419a4ba7e254bf92f25a1cccb04a91d1624b92f226608648a10fe3042c4809322344bca51254ac9a91d0c127e534970c14dc6681fd2f2fc3054704b93e294cb264a492d2325844489d12a2c2528479622fe849471611844389711a2e45084e92f3048112d2624249f93723a4d46688546d0f)
(k 9 36 0x2fa24a304a391d2525c4a09010e23456925e2d42d57f09f1ac57d130848a526217c4f8791664b8ee12e11e16c3597f424ab09f0b32748097f25a6689b94d24a588b489ba1e5f85590e1622945989f08719cab86493129a2aebf84ca022d4529371626584ba7626ead85c4bfa5e8f82fd7f09f4dca29413369282d4cb51c47d1d02fd7f5845856943c2b6ab9332ce51c8f8b126e5149d40c0d692880a8256ca494723a43c3397d182b184792f52c2b6305592c25d49791323a254588bf0b08a68c63245985f32c8e91f40c2b86b0529962243e91f1421ac5b15920c5859504f89732c7709f21c3fa7e1031925f8a50d11cc258672528d84dc2786b19a8791b13e3442d8772dc239966492e5fcb893f22a50c2a92b0fa2549696328e21c8e8830e23445888919a12e5a91b16e1622365845996d2324dc5ba9a2fc8a8c923a4d49588310e8786491b1fc508c220608625ca191d2fc5b873236131206978b72122049493523a52ca510644c8f84b8fe29a25c5b96213e5091a2ae1d456c9f23a5c82849b8952625846883993e3342948512d14d494c111a2924c4c909fab2b28b09371fc26e9690e1924957d13a2e50f28a50452c4dc96a1e27c50d3f1254c45056145426e4ba6a4a4fb07d90127e2dc508632c64744a92e8382b2478b928a584b39f64a49a88d14a3343323c9872864cc8793f12a4287d88f3048991b16e5d83388f2ae26a8d9162522fe12a23e12e84a5e23ea28b90f2ac8a09262ecbe9332324c441d290991069284294a25e9a84ab361ac2cccd1191765b93e20e5885b92520e294668b11072b647cc112551413e5988319a5599252c0b141d290ee5d4b389724a8e89691d26a4243f8b72924c455a8e12f55ca6a1e12f43cbf9612be5d4a293f2822e45d8c10c9316838284c92964ec4e8b112e43cb715622c43c871415345055b28e0ee8e897a3e9b85350f2ae57c8e87710651c8395b46ceb)))
(br 129
(k 8 31 0x2be2365dca32be1dcc913e2c4479332f65acbf07d55c4c4c129a2cc1dd5b0a8a5e65827c46d554dcab95b266bf82c4aca6e4249d95b2d64d48d8ce26ebf94d12e2c4689912465e49894132e514cc94b31a5dcb591b10e8fa4a13123e648b10279329289d17223d670c9065d1f1824549d92e4fac60cb11e5fa3211f1632ba52c990ae4cc9896b11e4ecbf2fe294ab95b1824648da0211927c5c85ca36534609574fc1928d97d29a3051d1592ec58423cb49190c25549a88d29226462d7122a4ed3715709d59cb312547c4549b9724741ac469491964049189310e4d48c89793e26c5991d5350f09b88f43cb0a8e172514bf99b2ee4fc608510fa19cb39471961369ba5629247423c5289d1025888d92521c23a3e90921e4c8298d6182b08ab88b16646c23d7f21e3389f26a26a584bf11b25412a608874042544dc8d91523a254b126a27c8099624cd7)
(br 104
(k 8 25 0x508b71722ecad8ab23a07947c2dca327c3f86b11d52c8784e92f1464048e87705341c43cb912a5f8a586b2b64cc8798b29417ead9062024551311f0b74bc83933156958a3a2a13c3388d19a5844297e1324f95729a4a49490f4fc2188d262154a889b25a1844fc930ce5b8b30952ac5285f8ab26628c9d1822564b43587724a504a390123a4544193f41c19a5b8e6424cb13f12f454ab8a304727c1a68a88b1625f8bb29643c4690923e438838bb08f0b114a968b910e4248f91543c14327c9d9714b49892f21252c3f94620e3b887a6a7d8528968a110655c5294d26425e52a1e2c4504a390141c98828c9945443c8d107083a924f88314a9485f883a529f88a92929a8d82649f21e6084f851c992365f8ab47417e4f84f9469a8438438b143cbe94d23a4a4294470962e43b91b2cceb)
(k 9 30 0x1824d44bc47c97a6a32e7d8610f22945d9ae23435c850792fc1c46594328c17e9aa7e4a84ba4a23c10a19c4fc84827a1e4b91515d55ccb09934c6b87f1422ac5a8b90e61f66088b1352ec25497a3e0d732c4ca4a17e4cd7512f0ab3041154bd5925a254a691d2d44293312f29443c7184328a4a49f9811324546087f32c304bb17295843c5c8d723e978c121c32c998512024b42d88b0fe284ab8b51764ac32d0f33438c50c8fa7e2864fcbf3ac0ee25c7d92547c9b9464f86991a3593a38c2a9670ce2fc278a51423045a88528a23c5c92d0e622c4fc3985f90a25eae89799a51c3b9251825344495714217e479d62568a91f05aa7e224508a5182474c594d10647c959a62ec4dca313535c9f2365b8af8b38c913f2965ba5e20c9991d13515621c1414fc990992c4b48951560c4239d612cbf16d1492aa4a44191d2da75a9a05b9d69790f27c1494bc9d93513f2dc91a1e4a48e93355c15738ca88b143d250978b943c5b8718ca4ecaf9412624749495b10a5149991527e4b80b538c4a91512e4788109607a9aa1e2e4ad95d3048989a8971822dd1f12f10f25d2b11b09a96925cb38cd09d2c42dd1b2568794510e474948ab32c04fa7e5f9d649457065a7e17f3aca489711b40439a5e16e9595f1dc09d43c2752f12a4c8a514226c4985d16a0b1274508a512626c670ee21c8a82795f3042549f28a2ae4d4408612560992750f1562544bccb0ee18c4d92e07352c588ab12a2945089b2d21dcc099322a0e660a3612e5f83050f1fc26446cc116a2845294513a4282650f2764ac8b09a93a2144596e25a46d1f35c25a4944b4589092624fd2f23e1329a8718e612e9589a93a2e50f2824a42b8773ecb304092b24a142968bb11e2e43984b9f64f88e92b1f6a084549693eae8999ae12d254d320246d07)))))
(br 91
(br 119
(br 132
(k 9 33 0xe29696b09e608c7146274b187310625a6689f5644b83ab022ec5355d0996646049f8bb60c534391814ac55d550c202298292942164be820ccd21e9884f9a25448c86883d0ac9a255895a5e146a88988d24644b4b9176264a528a0ad28e898bb29a1121646b92f28a2e51f0cd53caa85192f28a9b84bc8130a5552b11f0974bc9b981176334568754640748c86115a35c638bf19a554148638b2ae84188d4c417eae8cd10541051a82464a58c727e2ac9b8830814946b8ad2aa4ac5095d17646c6893145408d344830a562c348711422ac27cbf15531c30e6897619a284d7040942335a10aab165c8554d117e2e45db0a2c21c57109704f2fc990d110462cad4a40975d42a91a26c3a8ab05d02fac2408512522344b4312640732644b84b2d2609812a24c4498560f42084b8a588a5083a88b18e1643484d57412638951131504cd0458e631c4788d0ce25c1c83aa825684095d0fa5143352d022916568418b231c4d822b2a6048c91b24a2846111b2ecc9)
(br 123
(k 9 25 0xca92d1025fc8991d30e3049792b135142b088e97218255868aa61f453cc92fa2ae41c52ca9a26156928c71254745bd2b0a1a4ab1863aaa2ae18e8ea7e25a4ecb196b2264acaa9573023446096125e334a59722de4ac929555444943248323d41141192554ae8b111a4954512b12b2969699928e56ca294d2865f4978a18a1ac24ad231a50a14b55515747460c5559541c226a390f17f5844d59515229423cd125606a6685198e18e4d44b0c7474a2a4a10f34454972ac855853d4d27e4b4a91a226ca086133228c46c6896222eae85594227432468a6a192b08588959926083448f13a5a83a88f494534a18a310f2cca513b0ea534b78ab18e8ea6218554c9d9a2665552466045452b27e2ac505450a132415641a6a1068b8688a15c420d2d08d1722749794517e28a9193f0a13245052d1562b80f47d25a4fcbe8c92e21a29794522e2ac4bb161925049593208b12e648ab13653468a960c227c968c92562ac8b9522569282c87d1721922a98d34a2a48b89925a8e83889a9511524b4a288d22c928309422c44d95a9482cc833024a42c24ac49a2e4bca393f62c988668c1112a68968fa14545c5489aaba588a994f544192ab91b5c4171324835e424c2082096625e5197113622d6b0411064d4a514d2d42debc93125654cad9672e2574b5860a9a584978a5172a08958abae24bc25640a9a2b4324ab32a28252852a4a21d7515129a4ac2a52531a4b45a93147519)
(br 117
(k 9 26 0x8ba96604204c12fa116a68a328a929712aa26a918ac94224a1193f12546c1c88b8aca4a2d468499322326132668d715a2ecaeac22aea684c8ca968610a8a5a494a50992345442652d2764fd1d1352a214c9f94511e1843e8b50ca5881188b89e2ba929590a622c13cbf175534cc89d16a28c8e823c8daea1d48e9621623283b88d4d5310991628a850c990571324591726e1ae928aaa96316a8854a2a41c8e8a7a7e0fa61c459952c228c1491d1324f86ba5a13e5c8549172ed2909290f1824c43eb162a22145686132422e1596214c43c8b14d0c94948114f22eb881c44097d3244f94508253435ca55d44d42088b2ea43c6504d9ae2ecb50bf25a8e896a2a8c83249faea62c5d841171232a2898a8e24a9a8a592f5fc4bc92aa213e2ec528970ce24ca695b2624dd1717f4a4262a3975684204bf93f2ba83866852a4a2ecad9072c24a498a5a1353044589f0ce51c6b9325544fc5da3a0992c241c9287728e5f85f96a10c4488f1262ac398a315a252968aa9293345d8b945541)
(br 135
(k 7 16 0x15512619a928a529a1cc20ca697122c22d4b12b15c20c9b0834b48a848c5997e5351d13224d1d14348c968b798224692891b06262958830931cc4d4ae93718e54c27a9619224ccd15324aab892a2a2a6274478b922a47463966ac820c8f1162948e8c70b146cbb)
(br 138
(k 7 24 0x26428c66aae4f897aaa2b44bd3f28e35c5652b0b14c44c51d0588ee22e548a319a5845588d2ec182b191d0aa52c4793f3444197b32ea08bb24652cbb90725e14443917256464aa94711e4dc9893f4b423a2cc4288f15628c39a628d84091d31c4c42a54322e152a592f2562044b93f155514ac9410991425988e98e1323444b99518e2345c91727eb083aa4a1766b84c95a27d29)
(k 9 33 0x134a58aca264c49b94323a294aa8b9252023902b088f13a664505452aa192a89351724dc58543083464988a50a34a4504b50a34748b0a192525623a58cab2c2518512762529f88e8b5136584bf094946339471570ba4f9a21921568e9350a241c478cd2525d81dc5a87224c448591cc309461c42944d0aa16c2ec670cd22c3454b2c246456820c5d84b3446686112619c5994b0a322c505610b54642b9451c62e8510d218b2aa519192a2474528b91d428d3111e2965052908b1022ccaea7ea683a86b8a326a51471953172a584094b2264ec5c9a224ad286b89e2c6c98b08ce2a6ae841a7e1469b88e8b1a4a5f8b189d28a2883449914b282408a09924ec2793f2324c4cd03456320c4e8b912655883841946948d611d4fc339832a2584928731062b46b90e102113504c91422a4ae86499a116b09690934c49a8989a20813451d14128e438494c94641a2a18c94a4c70ae98e0faa09352522524c8d116a1852f0c11122844f89d19a2044c80ccbb20c4ad0728e53420d5317e2c25985b12919c4389326e38c9793145c1a29a96b2aa24a8e92f1354b425a27af2066906468a51ae3044e8459626bc6389a8ca0ea27858a3a17128c5897622ec88588288ca5a89185d8e6162928a696a14632952988b58459710a145d311125543092f3244d46688733e52c5294d2ce4fc9790732226a2797522e1956102a4b10d747452a626843498910221c9292f2c252c64a9e1761629b8cd29eab89919104715620ca30d14bc4bd1704f1465f86b8bf21c6645188730e35c638731765f48bb4e14b55cb10b11352fc51a4608b20c238a31262fc9199a17e0fa5196135e2746388b5ac5542b639a961169197114345cb58bf1c64bc638688bb28d8308eafa35ca5835d6949435d351692642a56114b48c9792d1952903ba4625a5d49b97d252928ba8b1192a78a28ca0c210645a6a07e35c968591261cc558ad1765aa328d897))))))
(br 99
(k 9 35 0x3f84790e47c2b1a30ea34cbda264c49d94d12627c5994323e2b92b22e21cb1a5e0c58ea2b94616634c24e1587f4d4a19314fc34c4bc27c3b8ab0d658ccb29443884a8e29a8088ba7e2b57502ba6a6684fa8a52c34d1b04ad092961f48d9a6684ac91723418269a2a04fa5e46c92b6e50cbf8bb27e49c95a5227e4d40774d49fa82699550d346cba94b28a5648a88232423e9692513e1fd1d09283a8ae9393b30e58cab84bd25454325451154fc23e2b8c24dc12e3a95552c3241686111a404a391f28aba89f9254a44548712722a8e861d2f0ea5a44693110e404b293525256493896a6e475171412b24ec8b9291922084dd1746c12eae92709e5344387f04f8c910eba9294dca39172de12e9f88f424e30499a121245d2f29620243a1e23e1cc8788f2265844f91613f34cb78ab84da565bc51d2d08c9a69f8c92aabf835b2e05726c458324a327e22c158d659c6588e27e5ad1d13f0fea58958a5a4a50ccb84719626d13075143226ba91e0d31fc4794b0ea28c5f060c570a64d91d27e54c5195703e23c9f057166192c5859a3a27c4789b43cf714b24e50c9b9832ba45c14d1d45c93719a2a48b90214a6887111e5545d8979824ec5683994228260cc90c95a52d15d25c3245053b11d45c568cd45427d450f713f45c8d050b0e30e25d412a64dc34d2b1522c68b9254a42ba96a0246d07)
(br 104
(k 9 31 0x2a5152024c49a91d29a48c23c934fc5989f19a15c23d2d1361cc5949ba1e26e4486691a1541fc810cd132428398a919c24c4d96a0862c49794a17e559750b897e4dc9788ea1e1529a91728e3342a44d9764051b0810fe4fc4287511327e23e9a87d2b223e5187f2625084091625a4984093e10e4d4948cb2fc4744dd7126a8d8408a20ea2b28e97226228c8d05fa365485f88f0ea19c95860a9e09628d2913e0e68f8958fe2ac8d93211621c0f4830e651c17d1f11b07c4789f0fe5281fc479350ce4f83f8ea1554a4411562e42651b20e4ad2f0608b09324948eab24c48a90143cd30b50a32521fc9298b294a58bf1721a63a8cd11f316334518e62ea458508825c4608bb42458c1354957f16151c8b9022a2c68b396226a4b50f0a3a862b28794f20e24cb191e123564cc96529a505550a390f10f4b49a9435fcca8a30966349910f2ce5749f9552a2be851d4154c468a6a361621029a9135c405f22e4fc8308f27d8311a4d42786528e34c14a8d8d343c46d750a9a2ea088d94d1053112313529a8d9410a323645c4d95d494670aca6a5d4a089da4a26c6585ca9a13c5647f1754bc838a88be25a9894f27e958ae8aca5a4aca9917262104b8a1215118b59c98aaa7149f85549888d15264599256a68ccb4a564b084fafa2365f49595724e6448bb1a27e49c95a1221246cbf12b4945349fa460b15457114d52c334c38d32969a850caa93e968cc94b25a4d4994a4f7)
(br 139
(br 113
(k 7 16 0x671524249691b1660672361669391925a6492b4bc8f897a7e1022e44c89d2c412e598969272ac2ac9689e12e3984b09720c9b85b2366089f4c49289d202564ba84f21211b2ccc12d650c4f9372324b4bf0bf0972a4968b12365d4ac92f10e1dccb)
(br 123
(k 8 22 0xc923627c46cbf316284b18324a095d0e655c9d88722c9284f8c92623048f25e44d4311925a2f822cc91722849785f4ac2365f896a5644c8e8a14d444cab1133ac65889866916464d19932c662c2fc32d6114d3049791b24c5144ad530c94a446d252262fe9a88d50c10647972284938399d611e20c8e85b0ce2266595b0e64ac5092f2ac812ae32c8da8649c4e96714252c20c9310f24e59ca994b2ea478204832e49691d0974ac24d93008c8b2a649c832fc1cceb0bf2ac4ac5c91d2b62fd6312d09317ea593f44ca903a8c115ac1856a4a2c44c50f15929496830a6a1924c94d0458a9156214c919a56c8792508327c6092f55c4c45fd3525a494948ab24e29541015aa65acd585f25e2d69496f24e2ac45a562ce2565850f2e452c9a9452e259cba91b099584be92910f464b58ca07f55ca593f19643c5f91b474b3)
(k 9 29 0x6b052a1e5985f13721e659630cb33443d572b247c9f88792e0b343c4b9ab09e4fc2185b11a35cc99370fe58ca5a5e26254a523283935c43cb51723045885993a334ae859a964242794115a4fc4b97e1311ae8790914b4649791d2525049304accb43ca991f26e2fc2d88b25252ca095710f60c9fa5a12e4bc8d9370b32c408a564a08c112e5890652c25cbf0fe2e4409632a68a8398cb23e5645f8831261fcab07f21e584b38bf09e16cc192f2c6938938184972cca184ba7e51c5f93723a1dc96a2608122a24cd72025644ba0e1ae041996499072824dc3a89b91a2b4b114a16423d131352846684391625c5591f2ec06b2cc9d0ce454479372a658c838b90fe1cc458bb27c08e43cd70d652c27c2e49704baea929b72fe6849f84ba9e0be324ab0ac9351050f2cc26261c25d2f04143cb309d59c2d8bb60c1aea99a332622c52c878d72cc9908dace8e82384644550f104ba9661668e8430b625e5586ba9627e43c9956c53c87a6e13754d070264b324e4b42393531610a478848ee1044b5073244bc6b0c922c22c9ba7e1fc2cc3b98b11e284ad13f2a44dc839761374fd1d44ceb)))
(br 89
(k 9 25 0x5098124e928caa465549884cad650c4c5710a1172a68a2aae4042e4a293b46450493a3a24a2aa84883116604cc91d1325642e5452465a52923e2ce55ca292f2867187b9520cd27c4988b1564ec718cb4b42ba69991172604b49192622c48e9432128a8699ae1725350f055515504a297511932c504339594b434d3112f4a438d1d23619644d4f0eb2e40ae97a1225e48ccd06720c1fc304ba8992867586507f4544b85549934c2a5010949d68d8609061328e97e29a34c97883054a5a4c8b943c34c948c90ae474a091607f49c1951b2ae3344388b21e8f89883250920423cad14515a9484390a21e60855c8315a4584e95d2645c5750ad2e2264649952824a493a5a1024648792b132564969310ca228214ba9724c43299515a264b88c11968e89583ea3249c9491d172549ee9f86981f54f46c4a49893f534304532264ac23a9389938c4ac574bf1c62c4635311524644e959252928758e60bf4fca292922659c9594122c29e51a120a32824ecac94f34c4747f24608a5f87311643cb5a3e05fa3a75a8619215675aae0871fc5048b1553acc192b11d29a6985ac8b55c8788796716227c4e94a15a20c2b47f10e2fc40a5224cd712305295522652c43afe9684e88e4fc5588f24e53c04669a6229e50caba5225225a4091d1621743287d142274324a924c23ca591321e4749905d08a5f8a593f24e0fa9891d3045ac22d4f46cf754c30414b2a245a9e2fc32941066a9e1fcd0aae1d64f85fb1610e609ee29e6b89699613255c949310fe938a584c92b24e4088729e1fcbe9a52a22e4265454bc5351f05f9ee2e4a184c9ae3ac2052f1964c50f13f12710e4c92d38c5ac2e5431c68e84ca3623619a52d0f2b24aca0875a4e24ed688788323a69852a7612e658ac93224e8992912738c43c2ac7f1515844584b1461848d9293dc56435da114162d2f49535)
(br 84
(k 9 31 0x43c8b17e194ae9ee10f0652fc8e91613c4487728eb88a12622e49b89715628c8086ba9a5141dc6b8bf3ac5d8a59a61ae8f8e307f26e3dccb10149c3ac568279963dd2f09d9624745351f29e43c979351561625a8a9a6226e8a84e8d31ee50c8a9322e432d450d338c22a69a522524c4a2959604234649421c680858a4e9589b89923e8d847d6b08225232d2d0994d48a91d30e46d7103e996588b908121c668e24ec5c45a4a2b3a4754f1c55e42c48e8920fa5149a92914a334c8a9a08b5c48506990651420869b1646c978cb46425a2043e89b9625148d88e9d6b897914d645750992b429e2fd2915a44c8c9c617122c9489915a455c10b1a525148c94d2ba22c5ad2d1295f453d3b0654d4438450852e24ec4a54d2aa2d69699912d41cae975129454815842363e92f14a50c5852908b5ad310668f74a48e8a516254c2951920e4bc438eb16b1ac498b90cb2ec89853d613022ec1e9a638c3242ed4d1325955d1842eca10d313532ca68438fa38c98896a5e335010b8a9a4545651d2365945c5311314a44a49688f0ce21c428a50821849911912b4a4439271d646c5f50f22ac889895a2265d8a12025aa7e1314a4b084512b21eac89a8a22c2308a390e2ba4ad4d129464e09910cb1ee21c479531a96046b9622caba858a0e1628e8a113132525)
(k 9 25 0x3705344c2643f92d0fa5743282f156418a7ade1cc879ee26c1ad3723e2ec66a863ac49cc12121514d52508355c20d4f0a11d697848d2732c4251f22a1a622c95a1e12b204429152ae50c75aa62ec14d2b50c508eb25e54c6991f14603057f3dd432764bc50aae53c879151763982fcd311654c5d9430e69b85d92926c2de9588312b334a3895ab62568791524e54c2394f17e4dc8f9721460a34acd324a2d4a38bf1d67188f0cb10215c4788525e1c63f89b24e2d449c719d60fa131256a092926a979a609732d570d311e2d47583f9c6a682fcd33045d8878970eb48c4199a2e42fc699162c612e9588f09916c4593b1d643c93841ab654c4a44d88b2824749393b2fc4acd33dd3f27c1ee19a1023ad3f4a48f875a4e5a492937246246969832022ecae93e23e6989399652c8d91541c212698832a63ac6689b15623c8d86b10e52c5d8bf21e6b838c938bb1d6256518b50bf34c4ad090833349f2361023ad0709a8d327cd710e2ac77)))))))
(br 100
(br 85
(br 146
(k 8 24 0x40c4c82696614c8488b26e19649c4bceb29646d171120ee27c6b1174a426c6595219a2c8a10348892c6244a28991165448493e8f88b8e319a4b85197611749cb19152664b4849512a638d1312f4ac32cfb0a317e25ca58519222068b94723e2848485097614c1152f2522244591331c08a22cc714632ca504f8e316325d170a628c8488b26e2ec7d84295a2a44d8a523c2964c8958ad3342686690a19c4b52f1752365289aaa223c0ce988a12a45888b9966b84bd2d116122545091522ec358bf099116819310c70fe23c3983aa5e1ac818973045245f9592ba4d454873262154608690e2b48898bf0774bcc491d2524282cd1714b1ac9b8d746c23c25cad2c4ef)
(k 9 30 0x3dc8b81f44c773dc2283f20615440cbf0bf5a44d8730be0ee3f9961eeca81f9de2ae5d8b09d608f2fc12d23ccb0be52d1719a1823f8a10c155c3dc3f9522ec7592b49c3040b111eab9828b9090912546693e09f0c11149886b1321fd1712a52c6684297e0cb585092b42a48b9ae09923c818989eea98848eb2ae38c959131961526b8a61de2c48b09a93217e8483595255c508ad11623c9594611e49c268bb47c15a8482109a28c9b91f06e49c8b98e0bf3bc4b423a48a6217e3392926a1ccf72a256c80877a3229e9b8ba91926e28c948730ce5948e9353ac264214bf0e626c9ba6617e5d8ad98e0995e58314511e848a7863a92ab875a3e08b10a7b8892c648c4d8a923e15a5f85f9321324796509940cba93714660c5d90918e32c7f13118e8a8548ef0d21c4245170731ac45c5f0bf1524548b8ce1322fd3508f2c4848a999a29e8f84298e6ba362121ee276989371464cc588952465d48491532c5d91f12335cfb0509322cc479130898ee1fc5486b08624c0ce599933dc3dd0326e58c5fa2e1ee9584ca3e0ee4d45f8852361d644d171172cc949de24e4dcab9450ee5448a86725a71808a59a2e4dc9586b1c626c918bf21223c59d331964f84a4370cb3dc5088f28c4248992928215a779272666385fd1711e1523391b2c65447b866a524ac4b8c7099a2e9390909948cd708512e1342154913525244d3319a2365488f9461c6958c714c48c898e32a226a999093ed2f))
(br 79
(br 113
(k 8 21 0x3342b4244992fcab8b31dca393725213246a5e17e478428fe22e1f44684531c2cc5687d4b4448569420eb2fc5688325a1326694f2a44bca506317e4a813cbf2c415540cad29e4ac9492d09e2a4429570e626c529162c24bcfb1310e22543e88f202144408912ae284529ad2b2848879610c60a23392927611a4b8991694243b8ad2fe17e13545c9b96340c4d96710c9787f32c0ba4c9292ea5442fd2d2de18eb187711223c4188a9f63ac454b316232ca3)
(br 99
(k 7 21 0xcd1252fc5287312a1f64cc819461f6848a18a12125683c81e4451224c5250a24044787d4bc28c5f90312a4bc548a623e4bd711330e63ec81a2e1332ec5f89b11e4984b8969522b42085d0bf1e44a8a51f66b82fc7d9461f4549ee1e4478530fe224ad12e4043e8811422443395714a214518571262ec8b05fa1215a7d8a103f24c24c5305f9362884aa2e22cc1)
(k 9 31 0x8b1320853dc4594f22e5d4214690711e43587d1221064a88d0ce4dc58a861ee1ae59c2cd6b54c9b88b3042b4a508b2a44ad070ef2ec132254b320eac84ac9291735c4cd072762cc4c9f615a214598599821fc528a90ef1822a4eb0b355c819374bc3ac5da1e1ee5181462e8959ee254b326e4a45488d19a1961ac32c931463bc19c9909924a7597e0910ce5f8fa0979822e85f09e1ac3b85192a2a48f89b26e334468861463dc7591f24a4ac8b91541c244548f70453ac468fe2844484b8b321e3dc818eb022a2e3bc759512ba5e492982334518a12c40ba6091608a0ba32d170120b4289812aa5c49a81b2a21621b8f712a0f24c9290fa424458a11192a46688d35c162878a31827d9020953bc3593f1062652f1de5643186b11a2542385b106284528d706e2c42c5071527585f92625243cf70eb1de544448430c61ac4d8a121224ca095a05a4c426856a4a4544d9652126087b9161160b2929760ef3dc531530e635c97a6e17641cfb049c674fc09e3389345cba88ba122a49786b0b635c4189932c2cca323c2521dc928a11744989b0b323c288478fa134284550e2224528fb1964dc4688520e43c32ca911619649c3983e91e26e839290a222c928a32ec24a4299a0ba35c7784b4b332ca884ca4a14c9487111243c508fb0fa22c468850a2334838669524082f8d70992062a4eb1032ec9f88391d2867b8429371466687593728a7786b9671463ac668cb18c4955113735a4d43399517623c510ef0a32346b89f9ee32ca8a52206204318f71363ad0f2fc57)))
(br 43
(br 89
(k 9 27 0x12f0fa404972ae062ba94325a22c9f95324e3dc4a87ba360fa05d2443082d28a144809321de5a49512f1348f0bf1dc4d8489260c22048e93519a114a910904b8ba4c9331162a4669570eb4943f8bb28c26c8f92712538c458a90c6638418e31de57c4c94a3ec3dc548791255148093123619ca889309e1464a87f0aa294cb0e323e514a995123620c4589314a1f4a793f1761fc8b8ef2842364bc1e49a9221ee6588e94a1164a8a1091504990fe31cd70a307d25c18e4b8ef0d6409530ef0b48d84b8c61465f84b83a14525c51825cbf38c25c1d2de54c4a91b2641d65f9060e41f47d8bb0f228c7f0730ba1311e4950ce31c3f9ae2a63ec5186b9324582049514f1f4938cb17d2627b8fb1464781f49926c46c1053509216471889a2a07d31d2d23a1322e95128a50817c3e9023dc0695107a0942097525a4049899523a26c168d70519022e89a1092549a8a10d60ea518aa12222c4b86b26a5c49186711535c2a8fb1324983e822932288204971a4c1)
(k 8 26 0x3dc4182283a9f64a4418cb26a14c3092b11a5181fca90a928c930529464d854a1e0fa3b87b89721445a4a4a4939332461ccb893528e18e8b95328a46c8788b2064dc6594f1825d8638c110646c31c5290a48c81812a3b8e64d92f1c6224ef04b8a32a4990ef16741ceb18481264474a925a4c42064ca4a1492647d107206418758e318e84818c811524b8518ee1525c42d0cd0faae8318549324a8318d218e4983ac632ec11b204638610eb2543b95125a3dca31d418c4da7e1522043a8932e24c44b9de152264511491454cc9885f35238c928bb2121d44994108d31ca8a521220e218d03055304498cb12a2ec77a6a0cb46c7ba2e5f81528d8930ce5f8792a23dc528525612e21c48a8bb20257445d2d0a52543c95132c3ad072824242a4ef14228c458fb1824782365f92f0c62347b9070824b43dccb0cb24c264950cb45c668c72a47d9412125443c866916304d7))
(br 73
(k 9 36 0x2a27b96116225445d452822449a8398fe4accb12e11e0f71cca927e2cc8795a1ee4bc4a4973bc23d0707f54c10a599820779663dd2f2a64d4838973ac2145997e40c458658b111e0fccb3dca585b0993ac7d865a1e18c278730fe1665f8cd0aa26c2c895112234a987111712e4ac3991509e26c4a96f17e22abf86b8eb54cc120e19635ca909722c30458a0610a41cef0d72848110308122a4245f9965183bd2d2124c48c92922a40ca990f07d32ca28a317e3344b97612222e2792f20e29e758cd29617e11e7591720e08345c5f99622cf712f26c41ca30b317645d0309151c8aa361460961f42791b0fe17e8992f0ee7b88d1de1ee528971362ec585650c111e1fc779420f725e5991d2ea26c9488d14a6b8948b297622aae91741c0c66088f0cd28c4d8911c42324bcc123a45c959132522ec528ef5ec28c7792f1cc1cc309521364498e1411174c48a88ba3a4a49697e0fe8d84f11e52cac9130ce29e9783392a182638598952842154707d11a254b10b329431c9b0995ec295652461cc448cb08aa2e2cc459523ec2fc770bf28ce3)
(br 37
(br 131
(k 6 19 0x2fc9b12528c91863a6646c4081d52530426c690531763985d94a0fe4a49788f0b25245f92b1f4588969d62648b8f71060c66b8cb)
(br 99
(k 8 26 0x2146112723c9690f27e3bc2951708f2a45046904ec8f2cd3308a11e8482048f1f46b840ca3284494ac9171522943e96311e4fc971332124685696521269d1b0810ce23c468711dc0d65f8fe0f27d81fcad2be214228a50d2234388a11252cc2fc812e213357d091522ca3e8a59f64d8528692f61f44095d25a2445095919a25c4287316643c8b0ad2663ec459ee0450e63a84593328c1d5090732843e84baea3ec2b44288f2ca46c3f8d23dc4d98223e494bb)
(k 9 31 0x40d4309211c608f712e4a4a31352349f8771de45c13222ce314625c3b8c12b43e8719620fa4785697b1de30451a5e5f92b1422943984949797e294508830f70f7204eb09e27e45c074568b10e3244eb12522c1f4a91292948f0bf4d426449ce315a1ac9a8a11166082b4e340c21e3dd2f182334569032141d64090326a38c2a84099a5f4528850f74a4a32560ad25c3ba3e14b3dc718771164cc3053f10647c23c23cc143d5308b91e2b438d2518254c2792b1cc0f2478aa89495a304a286b1167b8a112928a24a308488e611e2786093226a9792e10a53d6917754c719de598a79f609725245cac966334979272f6594448bb9ee1ac9184a53306e4b47b91525649c5487720c818608a308112e38c519321a44488d08f29423cb10971464186b15211e45852cf712e4d49395a75845ca988519a11e4ccef1ee28cb31533043acb125640c731f64dc3faae21e06923ca492d23a4d4b888d2067b84781024892e07d23c4b8912a42a8a5202b089d9290c6624929750d627966106208264f71744a47901742b25cc108d2b425223cf726a1663984f11218c468a95142344a47d0ba1543a8911821e4919352fc514b113320645c2e8632461e45889d97e9b88785f91e13c9a92b0ba1d43c8c116248c408fe0b34bc3f93b0812fc479460912fc5888910a3041fcad25628ce332c32c8b84c8c1212152468548cd1ee518ad0670e420cef0990392b5171311628a8548f71464797e22eab8658e619645d0f0f70ef2b4eb0cb29450a360ea43c719291de4d84d87305692e6585684087510a4944d8a121e15aa592d1611e4809321a4b30972c41cc548b11fc2647b90624a4582c4979026082047f54c26c58a360610ea2348d8b120425cad0e25f8458359365280e46591517518c129522844d87718254c2fd1723cd709492e26c5288511a2842c4a91d6334518fb20646cbb)))
(k 9 31 0x5188f0823ec488d71c626c349372061cc26e1fc7d83fa1e1cc8a9523046b89f9293265acad9750e64ec9190f2cc43d3513528c4fc9b0774ac2a50332c2047d98e22c24e7188b26235c970991c635ca103497e23c4d93709735c458c73bc5d83f8a08a11f628c4d8b13044797522a4ac2fd292b41663dc8f13b38c3f92b0e340c1c65691615a9b8fb06692e638879361c631ca10c7294548d38204bf22a4ed1923a4aca30878f731c3ed152264fc95aca1c62947b91207f2b4548a50812c44d84b9ee6b8608b348c38c668a31624ac9a8b315258c998eb1ee2142967193226e4087ba461366ba520be3bc878a522618e478990999de43cb30d711e31cf709926e518e618e22e7186393620c7b881142294918a91224ac4ca8e2065d845c59a1e0fe9f896ac644c7188b97e2b41cd351364ac2fd0310328c5d996a186088b83e8810a91849109e14c23c992461ee265792cc3dd8308f5ac2cd0920626c8a94b1c631c20ccd0ad22c3bcbb1468d88b9d643cb30bf54c38d3528e59438ca9246224508a52be17e658658eb21e334d708f2be51d3325208f35d1b0919664d823cb31c644ca586b99639858a6e0971025fa060bf206514a883f0e6118e329646c848a514219ca389708f13ca09161ae7d8819462ec28c5d460abe4dc38d3b2522968b848b4251c3ed1319a0ea5f822cbf35cc710f14525d2b11718e334ac94b0d65dc459370fe0e6568b10ee2fca388d8ad14a1c43b9031162fc4c8ba0c29184c8c135c9588917677a4a11d25a2b480951282304eb1de2845291b11b1522fcbb0532962a46091717e3dc3f98e1251821525f88d23a404c712922a7d8991d65185d8a30e63dccb0bb4ad07))))))
(br 85
(br 146
(br 82
(k 7 34 0x10e12b204a0a5e3b8a13dc4884332a54cb494b06749c45d6325a5444e88ea364247d844c671f63f91f1160451fc8f8cb2a64ac9a89911625ca795a11644c978be38c7583488b10e1fc3a86506e2742f9351522444b88913210e6590934c1dc45c4f1f622c8191f2a646c3f96a15a2263391b2ec31c4b4fb1162d4548830fe51818e45aae21c979512b2424519171322d4ef1471de478ac87514226c8b8eb0ce2cc6588311e688718bb1a221cb9)
(br 64
(k 8 26 0x196a9a822c44585c9272924f87710657d6329e19647863b1644c3dcfb1421ee7587b96612d2525148a93e18c819131f631d170fb4dc23c970b193e718639630d13ac5fa3e18e2ce5f98d1664a4ef0b309f25e6395f18b3bcba8831622645c88b9c6958688a096345c8f8ef2a626a7187787119a23c718b211e5492b0cb3ec5087d8cb31d4703ad4149c5650322e44c588939962d4154ef25229631ca8a3628e998b90891661666086b0ee10a5485487a10a2c83f96a10a508b93dd1d0a4a823025893525209d4a49a8cd2642745914208a2a44d0cb2d44d47108523cd7)
(k 9 29 0x818ea6882c4d10bf32c7b8d312e31c5d8a10e221c448b5141244428074912b45d099162d08d701a21a2d49322e85507a1d46395104e4c45d91d56410eac8948ea344a10993046b8b90a21c45688a1312c42fc992563dc718fb09923c4b88b9ae162458689171322d44e88525e1ee458895243441394923a778998a495345c898e31d634c2fcd1175474428891de2845d8b50a4b0a5f48e95a2e81d51d0be26c47865072224524991421626888e9de1a2a684c8e20a86898ea38688bf0cb1d48aab222c518ad1325e4b49192622844896268442877afa08ab28711ae31c448305590255d0ad0755f4a883a9a22d45c8c131e3344e8b213a1625f4a689110a4a4392a41322b45997d0a21d4318b91763044523a4c44795d1594a4548d20598ef15a2ecb12442b4fb07218218c544391221c45d93e2a24486097207514ca1152cb8e316615ac08d318e21c65c4d1d64cc2cd1312e09f32ca89f62a4448712064e8ae89d1626848983b9ee15c349162662b48d8589961345c9d504f1c4328a91140bf58ccb2562ec779591d62a4508713445fc5a4cb0e29487b87d98e0a6778bf1d62822c8a91163440b90947517e284418590e240c688a91d62b491075194a3068837226564228a10bf1427b91b26628e35d4b0a13ec751522b43d017e224910ee2a98109228c751512b4168b9159284548b48e203409c3d08a1a4eaa3a11b0d209c2a9621c4cd0b4820a822d26095d1d42284915a1a4bc8ae9424a45881c9a2334195a10a21c44498126409f2b413e2a9965888718e1242c8891a625c1e8ac8ad284068418a115a6686051d0ea688b08d21a2604b093737a3ec899270ce46c248711421a29487ba82664699322ea6a07756c4b51f08f8ee6b875a9e2e4899531f638c5d894a6e51c35d2b1373444744c56328e4ac6b9de1c647c7b9351f61226b9ad2269785193732d23)))
(br 151
(k 9 25 0xcb45d3115224e68856a12202898488a919c8a88497247d4951c9b94f2261824b57111746428e969961a22446592d58c6855f212292958fb5046b90233232c808ad1f62a4ae8b8a5a0c6989191a432c710b91968d82928b8cd2f2574b88b91d4638a31de34c1e897206514ae891504ad2a215a7d8668d31f66883585f923344899170e625c7b8fb2560fb65cd715740ccb059a4e45c52cef13319c5089307538c398d3099a5a664349450e6639031ee1964b8293053512b22a51c9195135a1d45088a8a6282989011415647d90a06e2d4598710532444a85d1ae4c48085f95a2847d8a91151a65fc7d96312647ca4959212404989a24788b84f96a16a27ca91464247787ba560c727c778bf1722d4958499665688b87b9964cd590cb3ec31c16a4f91528c938a923668a522b224e7d8b513e19c8183dcc13ac8f897226166778999351de29856972196718998ef0e23ac2286728e35c5697e0ea23cd10689d65196215a3dc2b50912208a8091f0cb0dc234d31012d4424808a926a5185f1d638c778b928e23c2b445ccb0be3bc9592311e34cd70cb3ec28c808279962cc338eb2526894a699ee6586716a5fc51817cd749c8d9370fe1968b865a0620622e7b91e0e63dc6999514a28c508cd4b445c95865a6a7d8524b33ac32d1312947c27c49c65a2e26a4b8853042b229517404565151271a6688659c60a33048b9632fe2cc4687712e4a4958ad1ae7789a95d23623cba833a5a3bc5054529e11e84847a6e11e8a9130eb1a28f875a5206e23c249472124a4498cd22e214d72fc99)
(br 141
(k 8 34 0x26a474469291023ac68a2e28c91a9223aa88a10bf18e3ad310ce34653c3bceb4dc2fd2707f20c45c57cc72fa284b292329a294a89290ce55c93ac626c20c2fd1d22e65822e40cbf2f255c75937524338a1264525470bf2524782fcc74cc29e6589d92730e26cb097e4b41168ba5217e5c89a9d648c2fca7a6623a4b54701de4887315a51cad94f264c093152465af226a668c72a24dcf70175312a24b45294968c5f92328e49c438cd2665d89496528e295191030bf32cbe93325a5848c95128a17c4797129a8089985e5491de4dca397e17e668c724e2ec32ca393723a2cc949011426887790e298758ef47c5242ccef132594758bf246848af89aa3e6982fc4289d0ca1cc3195229e5987115a2522ed1714a13217ccb0bf4242fccd1a61668f88b98e176779ae2521ee3bcb114a264598cd1823ac475030a5344808d314747cb5)
(k 9 24 0x8f45c4b4ef18e0bb4d47589328c698638fb3dc2ce5da0611d31cb308b22e6684fa4613e0fc8e8b11d62e4698bb12648ca795711e9987d8b323a51c718eb13317c4a8bb11a2e42e4ef12623c530750bb2345c92320684851d1d2d424c6690926422c6883bcd12124dc7d902282348b184fa823bc990f71de464598a1262bf9a931a26a146918fb14251498ae228218e8a93108146565077a4628d5915a12e31d1709b08a97e3bc6b45526e25ab88851374654115a4c43dc9323c4d48b8c74045d828cbf9de25a639332122464acf71324742648fa4e3ec3dc28d1f34c3dd1709738c2c4204751324048f13516225c699832ed4d0ef07796638c81a2e4dc3ad2711f4749988e9ee08138d1511f51c7d8898b4a3a6388b8f723e9a82c4ef2ec27d2355cc10cd0872cc608fb09f35c25c7326e13e6389494625431c438831321cc819a20e63f88b91e18e264a0a260ce11e6b8d11f61fcb108f2c61fc1fd2b27611ea392d11a57c7d9ee0b31272068b91e17c4a48b9331666b8a398e28eac813c8ba9e958a39a21172344ccb11462068c9011294244c93e1c610e4f8934743447b8939031ee8b9332a260c8ca6a1ee40c5a96f1a24244f9012323fa9a256918bf039a2e17e4d4bf2ca634a791759c89a4e22e5988b91e1824b893aa22e2a28519632667d87d9ae08a0b31d4409f67b8464c70d23dc8988d1332fc5315922e8a88b87ba6a4550312911e3450909ba6a26a8b89a9ae2664984fab222e80845c9744c11c8b9a20fe49d4711745491932b099612b08f264af9ee23cf70e62743592d1ae2cc8995f45c45c5f1163ec718eb0fe47c3ec848f72b244c2798e0be5d86391f28c77851972344a5))))
(br 79
(k 9 29 0xef4944a88b1d64b49593527e49c879170b313a2a67793711622e2ec8f16a3ecc111726a388779253443ac45ca4a5225c3bd370fb59c6091d41c10625ceb11e4a49915326e2750307d9463443ec8f2e443c688a323e48c8192b24a14c7da5e0d2254ad0eb28216c4b82ea521173dcae9162e45687b9261d69a8274ad2cc878bb2e226a4948f92324e204b893740c2a68b91925a2ec8a92709d1ee9293730424c3dd0747432a2b4b312923c8b9070a61dc818b91264dd2f2fc2742eca333411740c93a6e22e2043ca8a11eab97d0bb4a445d2f0a517e5483c81f54d45cb891d26a254ce84b48f2a423c910961145682d932878cd11730426a878878ea2ae49cd114a2de5651707d5f44bc532325149493a1062ec9392910e5d497843c8f13cfb09d1321f47f09d0fe5648e88312645c8a8bb41c1ac5349288349cbe8bb22a2a4a332c2069284c92534a64c2784e92e1fc9691524e23c2d6a985b08a18c4987940c1ccb53042cd2f0834a43048b88c93a54c1cd432ae2844c57d08a4a4a89d64dc2d424c408e64d8818fa152305071352062cc8395112613a928833344ccfb03ea064643c9170b65a4478a8a4e0fe9891d1f613a9496f22a4b4cb35c2943a85529a245690672fcba8c1a824bc3b83e93a14ccb143264494658860d67788191613740d1f05fa0643cad043a065989292e152758818b33343988f88328c43c22ca3292114b91f620621e475252d4e3)
(br 81
(k 8 23 0x3b9de20c4c95729e22c7184f1430610e34948e9664dc5d87788a264508778fa2d48707f41c1dd2b07790e3dca90b91666885d95f24c11cbb3bc498ad10616c1f94b27653c978c11c62e4968f70c64782c69997638c8a8479822645a85c99a1767587707e24c978a920e4b8839f61a2939552c655c89859a6a166ae87723a26a8d93b26e7b8319524cc8a9031374ac9184388f206564b192b1a248d2f12d13c344931c6658a193b28225c9a91d1032cc48d4b26258c9592d24e3ed1f)
(br 49
(br 101
(k 8 29 0x9108f2a43383a883344f70d1474568b78a39a21cc8d93727e132599272464750f3ecb889922a464ac9410924a45694728a2743c87317c20c37087952498a3847a1e2fc488ad1292642629392a1cc9b892a2617e1b85994524e2e9230d125e2a4879263f84a44e8cd3dc3dc7326e11e9393f28a2383ec599ee13a9293708e0fe33a6a1261ee4bc9397d2beb18c19f60bf2744991b62c4bc730732cc275130f751491892a6e3b89a9551a24545687f21c344bb0bea1e2649191526a2e25f94515a2ec8d91d40c1663f9374ac27660c89ade4fc958832862b45d98b26e0bb4dd0323a1ee94823d3146d170a49272fc9f9170e63ec8d84d8ee8384796b26a2868b89492622ea08479f6292ae92b1174dc11e9290f0825fc4c92b2464749aa0607f2a45990309e45c2f9766b811e2da1e19c3985fa4e26c9593710321ce3)
(k 9 31 0x4e8bb2f6194398eb1ee1f44084cc9391d2cc878ad12722e44ca187328e478930ef27423a43c6b9667b877a6e11495826d450e65d9820e623c7703986524e4bcc111e11e3e89d1364a83bcbb184141514479824c84c95213623cb591727e1fc4b89d25e2b50311621e2a4459f601b9823ec2787343c9387738c4dc175291323ec3b8812a62744588f1ee335070c1304718ba0ba56843aa61829b91922a09338d1d12f4a469c1f08ba864e85685a2a42343287f10626c549290c40aa5689213a38d911330fa57450d2d2041f4989ee166bd8a48b5a864548b8d723c4743dc8e9ae38d7508b1ae38c4749a9de5ec54a8e1c627421e264e323a15454963266205351ae1475248f1412067b8bb28a1ae9491549451430450cf726e19d251254b48a8979d64a43bd5523a2ed590b189323a264568bb3bc2042052915a2754912a4b43dca911e35d072fc15a719291ae2a43886510217e35c999152061d67b8670e66087191a1d697854a0e1de1849f8eb0e650c958ad1c62cc9b09797e9386ba9a0ca1ccbb07b8832fc6b9311363b85d9f61ae1ae5999a9187784d9251c66082747189b304a292f28e818a51035347d86092623a51ca09552529f892952334958bb2d408e7788b1065ac3b845aaa38c2292f0d6494398a11ee204958b30eb23c7d97217e41c4550f26224cba8ef2c651c24d1d1371de4a48e86522a9292b0e60ce5d8771f640ca69a20e620c1ccb30d71944086ba461de7b89d1273ac274cd0e224c2cc8f0bb2a4495030b32644948b0bb2d4718b910f3451b))
(br 67
(k 9 28 0xad3bc96927096982478c6a321c6a29150ef50449c970c1474aa9295644c87111a2748b87714f2044a8a90b323c28a979292aabd94710348c2048308b26c43c978770c24a49313523a22e94a362d42ccd109a8345431948aa1e5c4758a8a3a1234749aa364642b5290651c4ef0ef12d2044a875a8e494488ad22e24c91a0e5f8948e33341c625c9391b0e21143089b106344bf29a41cb90c108f41c549232ec0e222d071724d42992f1ee264669f60210991ccb309a5541fd2926e1668b8fb0e208a3043e9762741cc4992f1dc5a88191e0f223cef14a0c12ec8b92914a3bc4f1830712fc7b8a512e4749a8b32a4136608b312e19c388610ee3ec9490214525254a0e26a1c440c9922e669ae0bf14a8b92317b4dc40d3f1494d411a8193a176ac88bade1cc2f881a5e24a3f95709aa069385f8955445ac929a22061fcb30bb4a41224a48e89aa3623a9f96622e4785b13f12523d032aa274468599f62526888c9294dc4fc9b3dc40c4a9c613629a4991b41ccb)
(br 73
(k 8 31 0x7d23a1c4bf0fe0c24cc8f09e22e3043e9330fe35c5d09d48c455470d757c1f94d1f611e758304952ec3b857c8f21e4ec4e84f2063dc718e617e35d2f0ca0fe25e5f88d08a1dc308fb11625c1c44b9c640850cc12d42ecef040cbb2b4b90ad4a42fc8a92913a2044585d8652465f4a9951102474949ae8387192f1de54c8391d25213c4d89691e4544a4b529a1cc990712a428638cad1762a4cd01c4bb25e52c4092312919d072c61dca98f713a51c8192b1366882067b91d0b32065689a9824a46884c9de454bf0772ec3985c9d608f2ec670f70bf2ed0746c133133534a187f1662fd0f2a25041fd3522658c299235bc9492b316344a290727e16a152a6841a521524c84c92a4ec2a42b52957c20c959a20e662c5bd4d45c344bf3dc3dc45c99a6254445cd123a4fc5f887a6a4649491524641d1b13f04656f23ca793f22612aa2a2e11e6b8479661ae948670bf41c608ad2ec45cbb94738ccb)
(k 9 30 0x16615a46cf711b40c4a44d94726e2344787f2364bcd70b31d648897a1e1a238825c688b32643f947102514479de1a25a92b2ae5341225989b23635c3bc5989e1ae49c9d0bf114514408ce4d43bc2d4810ea4b86ba5612e3f9820a293223c8d9ae3b828623c3b97ea49312322ccab85fa5e23635c9792b4a44a46b9352b22942d93b11a25c6703e97e1dc8d9450fe1c46b9de35a4094d2a42fa6b9292a646c9b8b51521dc8787f1cc3dc818ad2e425c264d73340a626cef276474b89232864d4608b32522e4ac8731d618446cb511b34423677952122669761ae7d88d881a1e0f724ac197727e8791e2045691d24e4ed3710f17c2fda308f0cec7833a461141ee494ac91d40c4dd0f10348c564731fc46c408d10ee4ec83043d034dc2b247a662369185f90649c4f1270ad23a7ba520d11714dc9491e2b48e823d0343c298735ec3dc5343f2764a54508110f2e24792923a5985dc9391e5d84083b93127633454925274248a51f61cc5da6a20611e525452825ec46c991035741449da6e2941328193a4d423d2935c53c6b95f26e43d2b32c32c2fc7729a4749493508f10651cab93226c2ccab9822b4778732563345c93738c24a11e9b8811254a423ce312551c4a4d11521c4bf2ae17e608cd1f61f65d8a789d85f3dc4d9772ae4fc758ef19a3051b22c09d3449397e26c458cd1f64cc398771232925d89725635d07))))))))))
(br 100
(br 139
(br 131
(k 8 25 0x8498e09353494986508911320c331c5d94a176a48ad1622822b4589012344085d97e48d4325a1dc4dc2ec8d0bb30cb091b0e229c30d0124a818a191b09f4a4578a724a7d85d8c31f6ae88a90132c204eb07d85da066394b0e646c588592463ac4789909518e48cc115a2063b86395e0e62bc639ae2045f8fe2665648a889a522fc524d709f2026589e98d206574baac22367d89f9894942ec498a514221ca48611ae968585892443349292d2c4a9039a3623c619630fe574a5881081296494619ad109574b4840975454898af0cd4b424d1b13f2a4eb0cb2eca188d88313e2245d8751261f44f496a262b4a58cd31c6044991d25a4fc439372263346188515232caf88308f2bc809632461d65d8ee5b81765ba5a2bc8d8b10478ae9985092a0eb2bd49043a122dc4992e2264081acb752c0fa96899a524944193e27a538969133028e88d9531021769497e48cef)
(br 101
(br 113
(k 9 31 0x5b8948850a544c5695261446893a3a57444c5908f5242a5150f74d41f4a081c53d23d0105494d2b65849ab161f47b92a113236514929492a48093522c62c8a8811222545892d16e4f89a8c5a025fc8997b14e51cad94f26e4549392540c26623c4950323648cadb1624c5659d14e11e8a91d12d1f42c92743c44c5b8a518627c27c7d4242fc498c594e25c5594d29e1352345ed3d14d2c42fd271565485aca923c2b4a68b12825b893b42152998c323a24ea48b489a97e4f89a92533a2345b8c12924555905497e3dc2a53d0f2ba89ba5e98952479561cc5d8b111665c4998902a2b44bca733e5bc49c55932154208244f75242ac2d8c614929ca388d2ee1d64793343c2c45381f92e9a89a93b0fa5ecab9331322444cd7715649cbf0a730c2ec4b8a72fa5c4ac94d25222cb787126a1f44790e2522a496887a6a4f8c4854adaba8939414741645b49895216c558873123123e8610aa0972a4a0a4ea784b88f06746c4289f25a13e5d96eb3825e559523046185496e43c5d89893e29c49cc192a07723c23d5d0d656c538b713e58849cb114e6244a9292b62a49a91d2fc226c596b25e5349dafe8c84984982b92e514a90bf2b49d93303e91e258952821228a9092061162c48708b30415cbb23208d2a4429152125b85898608b2349795d06b2365494a1ee3124fcbf10e574a28ad2124aca09152062ec5b8c62b240c2f93f22a5d4454a090f2125f93307912c4c4b394a0ce6189f9522dc2661a9624bc9f0f70f712e548bf12f2825b8ad49d43)
(br 117
(k 8 29 0x23223d49162504ad8af11618cf727620c2767ba6230c49d032464ac898a291a13124c5892b11a49cb794d15e27d330f710f226624b69495bc5728e0fb4c53d13324aac82b4a093128e584938569f6a296915e9a87b8b12321c4ac9352262dc3a8ad1ae29457a5a2262626195b282514a38fb24640c99a6e2b68e85b92725a8a83dcb72be4bc528af13e4f42ba1213e26411ab09522149884f97630c2a45788713e3ecb10a5a5e234218550ce2bc8e96924e4fc918c313e4b4b71134942bd15081425291291ae1665789f95f60c22d230964cc2b4931862622be7b96e4251b)
(br 123
(k 9 25 0x2769794311925aa0856a6616e9584a8b710211e2385549c2dc568e20b75845794d1f6564a4943202464958c60a7126478b74c44bc5c5451454c47d96215a2c42c4264812dc938a515e2282385518243c4588511224c5f95f1622945704887dade988b0a9240453440a32114569520bf877304951221024b88913249c1c84d12f2b44c4568e228a5b8a915e2953513114e23c568a515e10a5491a4740c6598552625c49a91d15e2345288507a14e8c815c7d10a5485494510225aa091d0812c49a83d0b1464b711d1312a45895a94846935252276a288511e04254846a9a162438bb9ad2529e898a5e25eb08a6a3a0851144cb1229a4d498a5a252234438a725e2b6578bf49c2bc458949834bcc4898a3a5b843a060a39529e94327652457d3108f262938a6a062bea29854051b03b82292a264bf25e2cc6914a524a084311216c2e8750772cc4a9850c62043891e1520dc5721211e4a4fb1191f616caf8710d64d44090921c11e9891903646c948630aa2043987125a4749a95f10e424228ce2320ce9394e152264b707312a2cc23c471524b83a85d2bcab)
(k 9 27 0x24c559352461664389a90f152166938548e62e28a98934224eb694e20c2144a9861524549aab20d230c498ad10621d4314322a2bcb084f2b64a45594517649c9f057a4ea089995b1acb38b126249c398bb15a2a45591d2fc56c4babe15659d011015f42045996728649c5d8ab53c232b0a7e13e2ac9898d3064944393714e1c454a5e26a24e50caf97e8d84f8aca6e50d4710125e14e3989a97e2f8468468e646c548b327e2ad1509aa9256c8e9252624550f40c5b88790a5dc9f961102244349752542345d24e21ec48bba1227e43887a3a14349c99a8227c27c9fa062121dcaf0874a429c388931862dc438af1311dc5989f08340cc5989332262a288108114d24a5489398224a9a8baa8a2b5491672ac9496214913e2bc6311a4a44a4989621c449c579314245d5a11e45d519043a364fc8787924e27c81a0208b2364388792615c388ab08b2dc22caf13f1622ac5b9292a49385488d0a546c9393f2524b4609094f4404388f222a4249552c16c43c7311a4fc2cc46889156578c30a94641cc57a862362cc409092dc1dc5492621c1ac9f4bcd70bf2b24045d881a8a12e8e88b0b34249f92525a4f4b78af11e4a513))))
(br 96
(br 119
(k 8 22 0x4cca6a32574535610ea6b4e89950e30c63ac558baa262ed410a2ac21d44c94f564332134aeac29e8ba1643886930a1543e87508a74cbeb8216115aa299d2ba6a5714244f50f504228bf15344c0ae4a9761021f4568d22ae8784aa4e26eae84394153423cabaee166244508a721e55c9b8b719c26689a5e08a4bd19236968a088127a5d4a2887ab246cae94d494588a294115a4dc4bc93a5a25a8c91b2ba9a8438bb1252c49a845116a489a89508492a2c47515698807359cbb254438b125e1345688f0b349c419231162145593e27a1d62b22457d12a43d311314ac5653504aa624ac8f87d0b2534ab88f112a08979452565cca596b3325044093d2c2a495623c9a8ad12e56c4a8290fa11e538bf15e52cb196b26625e13e998b1a4e4d4b346426438c671d626ab5a462325849aa260b35ac3c88f10644ca5a862fa26aa489946cf7)
(br 91
(k 8 24 0x4287d1862648994b1d6306424899661c6538af11311e2149f91d20230c970d70a7205150439ae8782287d0ba224418c312611e3f90f14e3b88a9270fe11e5591321e5f843ceb27c584102a6a320815651d0ab0e61a48525e599572121024c8551122bd4123615623c5098e212b88a08cfaa61344787115e29c8ea62050a622fc4190109a4acb588f574cc985232204751312ba4748484d05229d3d04088514212cb311e1c4448c72764f84ca6a7b8538eb1261f48988f2c41427190921e50c8d8a72ec2262788517e29c4b8bb18e4048b)
(br 147
(k 7 24 0x61c7b8bf46cb19332f60fe9196b0439663dd030ee19c8783187f35c21c970c752c0ae7185098e7d8818fb2c43ecaf22621e25d2b0a716244c21cbf0bf1549a91d0872144489a8d212c508af2ec1ee4a8913322244c92d2d2284879d608121e758af0b34ac7d8bb27c23c224ab92533e4748187b8ce1ee979c6332759350f7264228489422ce1fca395b2d24b49295722a4048494f2564f8719762ba1d64f9f61021764894e1f65788195731cab)
(k 9 30 0xeb18e3dca58bb2c24948090921e2fc27e7b8c6718ee52c30d3718e12d5d0955042cc7f1036f4a49130618388af1dc7514e1e8998aa16628255c979c65654503a8ee7585393f14915431860d3140c5259916144ca095a37a2c6d2a1e0e30f43527a2b22fc8f82aaae2aca696727a4ac998b0a260ac3f94b0e34fc759455a4254638592ba52ca091f4b5351351d628a7b88b22a2ec8490346c2c24eca587e26a338793264bc7d91b35c3ec31d1b21e454ab89717e2ec8511b1d625c5f8d71f41868a91b11213c639092022fc8f0978f729640cb326648c38d0f26e20c2583fa562c48f8a984fcb318c9a92b0961cc979ae18e4586391e26438c3f8f725c2a663883102474588e21ee578499f61ee4d44dd032464f8338e31662bcbb059a063ed1315b1c60368d88d8fe21c4b94b0b312c4c89193e1c640c8b1332bc5849e83fa622bca2a1216225cbb0f744cbf07d95d212264158fe4cc2d87310f0e26388b11510a718a5a6a11e4fc9704fa1e47cbb15e44cc350c50c1c448b2a23c1ee758451c620c5f90a0f71147512b4bc24c7d11232a5787b94e0815d51304b30c5889504795710e50cf712a4248789f0b09ee30c71a06162898458bf2b427ceb5fc2c45f9410965d840d3b2964ac7596f13b404d70598ab07675855a3e4048191316230c2487d0c325c4586194e2bc2c4d71572fc878b593323c27d370ab1621623e8559122444bc850a725429cc338c77081aea52c9f94d08a6845d5092861a95355d0e3292968be9c529aa28d4881afa988d0a3a266176718aea0644c92881a8635d4154d19))))
(br 91
(br 123
(k 9 31 0x4b89311e12625629ab09669798107d4c4c1855a8212625aa092924e8983984a51b2cca1059a8246c89a461cc989de1743a94b0b618c9387f1310451fc4ac472cc4bcaf0b347c5f82583750c166cc90e0935149e93f44c15e44c3327e47822a7660c1f44994d5045048d8a0aae2bc8988948c55c5987d15e50444c6b11e5ec4491616666411e3e898926548813065046954c0ab564a111b4049393f25a46455d411262b45d53b25e12e989354741422652b27c0fa142408ad2cc3a88f0e24ecb1141234514464acaa61662a650839a622aeb8a5229a57cad94b3064a5970b313e4a44d1574fc166464a984b2b6ab9995ac1664c45d2322242cc2915324c9f92d4bc60c29a4f88e942a993b2d62bc4b8762124c4348af29a4b4458599524649a88d95ab08548509662bc3f9562622184bc2b1534c496909116262b38af2362648f12b0fa23444961504166a68a68fa5ac4c88935e60c63066a5a4f495a26141256284ef48ceb0830560822564187f0372ad5707d2c4a08a292e2764ad4309898e4ac8c9412868483a93f6dc104a0a4e2e64ec958aea8221244ceb1564c85893146c4a49891918b13cc19452565044f8c74bc256548809591f42e94112e5142a8ad11a0c2848ae8622824caea0b093e548b127a184449271565043a8a14b44fc4292f1624c51d38c4ac9491907d4c438d3b0e34749f85591b48c9e9350a92341f4930b3334a7)
(k 9 29 0x852cc4c88f0a11fc4689328227c1321749d86b0aa1f4429862a44f92525a1668791610266846c8b2ac21e3f94b2823348c96206721e59a5e15616d2711b2bc18627c53c9b947262a6a1246c5589316221c4ac8d92915623c6b99a0aa4286712e22a2628d9591595d4a093f2324b44a5092cc46d350c32bc11e588cd1092b48b07d1165145593711b2cc8c9750862bc949521ae43c84a4612d27a97897ab64fc5489695e4dc24c8f08d11e24c91937142218aba8e899d62261565089f9525d8c708d2a4ba8b3176115152c25349291d0b222a9e82d222a3647ca692b28a4958908717ebd85d8ee46458c48d1b27e93935055a82408ba91b3ac2cc2051524e2a89e8ad4b42a49389e2e24fccc96b1561fc7589494546c4f47735a2ecc295d1661f421cad424284568850bb49c9294112e4041dd09256898848eb18e4f854962718a985087598128e2144b8a12324ac6150908554c54ca944d571132349a8358a728e87843926129424e310f142534bb24619a4f8a0a3a0b22824c93510a5745387113e284549192524752514129648c7189350c2124a4eb4bc2129e94525a4d48e92f46c2c68791b2c42345088d97638c5592d4c4ef))
(br 86
(k 9 35 0xbf27ea18a108b234548ef38c8c91f25a4a42fd570e34dc3b92710610f38d2511e0892767197b2126382cc418ef12e46425a862fc589ee0c740d4b0b34cc40c3dca490138c19d2714542421cef46c25d2b01b98e4fc9595724e18e718499ee89824cef2bc38c428690e24544192b25e1c6599332be4643b8a911e98818e1b92938c778718c225ca0831cb326e81838c8742438c8191623410e719621ee9188d95e4cc9892b5341621dc898512364ac8a9092cc4387111a4742493724a11ea08731424c4eb11b1622543592518e4045f94e1712c243c478511264386925e2c4988a712926a4c4e33ec284548930e24ec959332624dc478fb08b1665f8c71d62bcd707f1532363986b2522349b88f12e31cbd8891f618e538276154528fb31c4248b21ea194d10e19c8d8a714220629cb105897e4a8334c704787369c97236598a092b3bce30ef08f2fc8308f1413ed4b0fb26640d1309187325a7191b11252c479132f63ec6b9261de46c3065993143cbd9231124dc459d61ae44c44ceb2bc6309790924a4aca19231425990126e4a481835898903212096118a12024748783928245433a864cca689aa562563f92f0793ace30b322a49c469232864249588b0ec05f916a19c605c38c0ba7616c50d2b0ce06e4a881a661168784585208a9788f31c38c4ac9494131cfb06b1663343f8fb0e64c82cce328277825e9a9c6538af1090ef1e43f8a92524fc458af26e49c639ae4f81ee598464c740c450b30dc18e989152527d9130972be9283893223c5380dd4d0c64949992d12a718d71410f74c440cc723a40496897a3635d2709f11e2645389a9ee38c8c97e2524244294123a25c8985124a4b4539493bc27c114971422545396211914a18c4fa9a29c31c7f11e35c5f9131413bca584fa121628d90122cab)
(br 154
(k 6 17 0xa5142ae94515d49c388a0a5a2bc2fca9236978a091a2826698108d1120fe4a8a2a0250428a9223ab48a4a4a0ea3ed29)
(br 141
(k 8 21 0x938a7a8613129210693a9e12a399c618c55829d4f0e66b8eb075b7a4a55f0af1762aca592f15237a599de1c61ccaf9534043bc2ad311621c42c419d3149c5c4bf1272344a4c70b9ac2234be8a6b025d4a92022e250cb08ef624f70399f659c2554330c234619012242cc7192712f3dc8191513d252548fb10f212af88a9d62525c4ef1614b4285250938754b47d9251274f451496ae21526690322a2542448d093a7a80a924c81f5490ba4a49ea3a21e598a9132408d72e22ecba96912a286508c08d727a2a435d71454448a68e249c18ebb88d1762fd611034940c65989381b8fe558bb0571567782297e0a93bc718d72068e8750a9235310ef2862345d96924a49c4887db3252827ea190f2cc50cbb0ae2ac978bf034a4e1664c8114990d221cb488b2ea23ca90ea53435c7d624535450c757c04538c6b95218c8d404294468891420a12353130c85)
(k 9 30 0x10a558a72867b93b25a2fc0ad1300aaea24d150ae0cd22645449d010e2234e314e50c638934cc454b30a92ba3f95f12e1c68787b8fa18b0ae50c399330fa7186b2267787ba125eca58c315e1ee276939f614e14e6391917e244578a924e3bcd70b114a25c43cc312227c27cfb09f1022242c8fa24e5087109f2346b8464ab1664a47d88d22a1f4a9061abe1864695e758618bf1153ac3acd70bf15235cab05fa02598808449c6938718c31ae7d84a48519a514ba95d2062523890911a2bcf725a1c610958444c54a5a144424911c60a4b31132fc448a11ae77871a3a4c820460cb344c4f9152066b4638ef2cc264ab0aa07d264632461ac3988b524102428ef17e3f8c303ea92578779763124b4af94e1133bd5907f10a5085094917619d431150ef1ae2fc5387d26529049c995855d1130b35043c8511222fc310bf12f154598691865643c88b4c44fc59091224684a08819411fc759271224b4a51290830c2b0a320832142293114e2fc4c4408fa46494915226164308488d23348e95214217e2ec43897226548ab1d63bc44d2925a18e8a8c32562bc48927232224711620b349c538a51522c4224bb13122c578a0a7e2842a5612be52c0731323fa92574d3858a86214528a113e1645048912722abd82c8e224ecc86bb0a17d524335312a4fb14129a9685487da621aea08c32b2758408eb44c102758a92625aca18592d252c9d9493bc3bc8a875b42948ba94529a27c5495d1864a4d09491122c51923d25))))))))
(br 145
(br 119
(k 8 25 0x13292b3250cb58c0b0641c8f92b1ae2bca29371564a48c84e496932474a29191162524d52508d1322a692ac289838d0f57443d331072c28d8929392aa4d48e83f28a47c9788796e46c8c92929c4d45c458907304a285d32a2348e92205938c598cc8c0a6a5d45cd2d27238d1b11a15a41d1d0b15c49b9452524bc559195242844d8af16629d310a193d0b72b6a99291974942dd1f09314c3b89ca8e272b589ca8a1162ac4d97b31e5f866a7e19c2052709b1622ace30b74bc2bd0744c99a8221e244958d714e26cb193315e49c8f9312825149b9291564649f053a361cc9993102b51b1ee52d7909b4ccae83f18ca089f2b21d6b58931164bc3045e52515a10e8d860a62182558558b25f8568ae93215660843a4a47c9989293e59852d532aa56cb091b41d03)
(br 129
(k 9 25 0x13109b27c1332fc52af631892a6a12c35d2b0bf29c9785f8ee26a6589f95222c4394613e4c8a71254644658129a17e608b596129aa98630bf2c4498438a59412fd071073ec29ca10cb1f629ca909f18626e588a789f2a65543c88514b4d43898217e3f817525514468a11522c2839ae4086189311632caf93522a5c50f0519072fca79191f61821824f8a9a4a1e454d6b0ce24c1fcc311a1815354509f17e24ca58a74e44e499a0e43cd70af8872fd2f08b0ce548e60428a7304978b399647432c538fb21c509024049893949c2b65044c89b12608735d192124bc9391d22a408fb23e59832cbd97e1f68388b2ec4d42b4518a72fcb3851abe146c185f88d1222589f9526242a54f08751c30d070cb22c35c630a324c22a61a5e1525d8619353ec4044eca72124c52746c13e4dcb595b17e06ca59ae1353ed5f23e2962584090723a4c435d371f69d8b325616c18c8b25e7b8758c30c123210a7b8429861fc4645f1065f87b9524ac4dc9b11f3ec938a509929c2125f91b25e1fc31927106264538a114a4ac4d8fb2b430c4c96623229c9395f14a2cc7d94732cab)
(br 89
(k 8 37 0x878265352666ba1e20c3388528624c4589b0ae30c558ad24e53cafa364641ee2ac939410f71168daa65b821ea9a022c4bb92f2ce49ca494129e15c61aba13365d3f093a92186429020e615b43c9f9413dd2b0535012d650d5324e5045593f256b78a18d747c3dc558508951222bc4c94311649d5317e46c528c31364950916b087a0261c9913915aae84c95353c2fd330f715c50d2523e504618ab1274244cc9f09521247c93a3226c1fc5684c90a4d4549192dce3071aa6a288d87b95a9489382da1e0fe5f85fa8221e8f95313f4a41fcab10f1cc57a2a24e26a7b9f612738c5388323a57c8f8572522bc398932ec35c16c9488b54c5f94f28c0c6878b71162ec5188722a2bcb79290ae464a28ab2561f693849d1b2324053532c1412fc4c90915e16c7d9ee4ac9292f18632d13)
(k 9 33 0x10908d2b2a188530225aa49392be47438cf71f61c630287a2a16e3dd4115d22a6b87191f1ee3eca48b11ae9482ed0949c38c5ba320f72ba758bf21e47c578c12be49c6ba0220e4f51b2ae49d490e2236878a116227eb8853ac25bc9c8e3065a1e41c568a51ee9688da6627eae91f0c0a3a41d3712d2044755904ca922bc5b8a31623ad150d719632a758a50e25e45b8a11675652511b0933ac9991d1622449c9251028c83e88526e988a4a8a23a53c92a2611b20ea49313ec11b6854913d60445571161104568590fb1c4508e32625ec8c91f2262dd292a427c0c150c3a94d26617e4c9c6164448b71421dd0f24e20c21d1f2320e32a44ca262265187190f2ec57838c9f30c17e2349384916e2bc48a1e554899960e628c6589f35c6f4575574dc296a498124a46c8f8cd1162845b8a92ba4745191928240849ca95142c23dd1b14935c4f8af3ec2a46b8a729a30c4592529e4dc8f9192ae94a6a10a23e1d689a6a32c25e6b87f23e2bcfb0fb26c4d51d0af4541329a89f1f6454e316e424ab0569d62124b49c9451ae5b9150f74a41268a9f6202558bb11d38c3dc7da3e1524a50708aa3e35cc309c96e5ac558bb0b738c92854a0e30d130531c65349d95f20e26c578c30c335c65a1e22a4dc5489796e29c2ecaf16341c4c52916f32c4fcb126a47442519109334808ab0b138c1ae848e314e474a29371567b84c8cb2765ecaf8b70ee3dd0f27d2b))))
(br 74
(k 0 0 0x0)
(br 174
(k 0 0 0x0)
(br 148
(br 140
(k 6 19 0xad10a23c288b70622ac494459351c43bc28aa24c449481102494718cb15a8987d27e3329a933292294498a9262588a711330ca689f)
(br 131
(k 8 24 0x3345b96714a24c3c8a31f654427d4915a29c2dd1b22617657827c40a7e5f813eb0952658b08b09529784947d9521268d94f1ee28c568a716e2ec8495122632c8704ba7e28cc30a90cd152758cb17e142618410c211a214812922b459046a7ea084285f4c0b322a42e8968e259c24d3908149446d8524e50826c4690217e3348992f2a444c8d927176494a193927e5bac2185284a51815245682048d186454968fb0fa18652a82638a884f88a13ea48ad1865882a48488125a55caf8bf1764ed1324e1269982fca792615c258530c64ec2c4bb46c4ec99a8e0f744c5790e176a4852850952114185491410b72a44f9022b69d840aa2282589d610951c7f0b71625049993924e59c9f8452924ac538c74bcef)
(k 9 27 0x214a188aa4e26c4b8ad17e0619f68d87b9561429293126a22a5187da765049789331c2364096e0568a30824c4c73ec9f115102504cb055a2a49c4f8cb2da54ca89351d62648f8b735c35ca18c722c778318b711e33427e7b87b92725e4c93e1d65189794a0b327c3195a1763dccb092a3e2dc8b0eb46c15a16e7593e204b58a71862ac5d85b9c625e3dccb0ad14a59855a361021aec2a4a9582dd272f63dc9996d0bf23e1c67ba862b4164a52be35c2b4b88792b24f4b08519027d838cad18622859a5e2c29298e1c607d204c09425844c84692d5c44f4a504f9c65044695a166264758e326229456a4a15a46c409851144f4bb3bd090939663dc9a93111b31ca88ef15a14d3ecb152421c6544548d10a4ecb59332621f622a361ae2349316e4942b87d93e236668a51621f47795228224e8da3a13c5f96e1aca393b0b74d42cca10ce0be4394312e16e57857d2b1562fc166978931162ad5309b51ceb0f74dc132a9a3e0615844c91e11e2a49aace11d256458872b44d5251353ec5d85b93517e7188d854ce319d424b71564cc7d82a53924e38c309092665688da3a102a085b91b2961f47d941266475431354949798e1522ca2c4a08bf11e21cf72c26584c8a795609724d091092349c897a6611a264a112f0fa1322bd0926a4388b169157585250a14742a65688b102a884b52f24a614cc831176294704ad5044944996214b25ab893d15a5144b56124a164be89eb024d4514b08c08fa4688b0abb028e89a92f5440e23ac8b2c42b44b481504b73bc5ec3ed1f30d13)))
(br 85
(k 8 20 0x1ee44c49d331134d49b92b1761026385ba9e1664ac4bd4938c544cc92f3bc55c4087793954ccc8e32924ac52a8211626a9c92723e5247192f4642022e94e0a53dc75885132a689599630c2fc1c48c90a25c2fc990c610a7783f98e1de4d84c9961121ac978450b25684da4e4086b16247c9c89c922404508991de1a44d95929c988c293929413122c554d5031130a693209e228690e2808429de103215a125a4541683d09a2c4a90c712229c40cad15e28449c9914152c5b889a724d438c93842a924645093526e6088993515a3ac638c128e4dd1b0812c4215310e332c54a4a0a49325986914a47ca88ef1422c42a8ad1121c4408c726a4acd7)
(br 113
(k 8 20 0x5b8ca9010b32645253f2363bc81a8616e46d7711b5d43bd8f0c11de40d4714718e40d2508b32c10a43a72154a1b4e23450959272304e0941262464808931860f5350319390c730418c59a4a878f7125264a492722640451c4e48740c51ca19de28651861a3630a40ccb60c2644f843a4a166608611261f4228608b24cc27cc327e2a27792b059b82638b7262978658a8a0615a63927256126778a3a36162979390ad5049890116ea688188090e47c4f85448130aa18cb18d5344d45293f24e46444885122545390a71273dc7788516250463a921ee292819394bc204c30ef14950c8c8b74c53b)
(k 9 30 0xa30589022048718157c4c8632fc35c9329e126538428ad3bc1ae56a6a8191f26e2dc578bb1374ac2ed6f1032a45049ba2a20e65828d572b25249885723e1dc5694f27251c5d91624e598264872964f4528a11262c4af94d54ceb2760e65d94f0d729c578759660991422c4548af3ad2f08aa062489ba664c43bc1cc4b4812b2a993522a53c5396e32d0f06b9031cd0109930a1413bca790240c2dc8b27627e548a315e2ec9b85499689828c2653315f40c2050729644c43c3ac8125e534b729e2063bc9793914a2b450901262544999351529d8284b71245788790729c2cc205131464582dd131413ad2b26ea98cb3dc1fc2fc589411033045394b10347c55c8b12f1fcc090227e8c8a4a022dca1897a724b49b847d0325e8a96f22626e0d73045b8993025bc8126287852a6a26e41c899034ac43ccb30c21ec48a48524872cc9c9352064c8bb196176a786b89b26ed092b0993bc40c778af3324aca994d5442cc5d93f12640c21ccb10f0fe544631513bc4898114f4ac53d391f41aea890726e4549395f1033dc8792b0931327794e20692820e3aca925a4f4b49511ee2aeb5a0243c8a8a724a16624a5488729a9c8599022269a85ad814acb70eb1513bd3309a96e3bc9295325616e809332069882fc17e40a0e1fd511064dc5790f166166a18eb0812dc40d3102d4e42353530d1b0c30bb10f0578ba609390fa4045092f199234c313b2365658513b2a50710e4d42ecef08aa9228c5b959282404b310f4cc3bd310b316e51c4f93b25e41cf70b31868c8a09351662a4518ad2362842323e98226a80887a4a4cc204c325e89810a5993b30a0e4319822725382e8bb244404a126a24a548608c31ee404449390ce4d454861176284871072825283c93b23410153c7d14e30d1b26222a2ea308bf12252c938792364cc60861a024c4538618c65184fb020f73060a65195f27cad40cc7))))))))
(br 72
(k 0 0 0x0)
(br 97
(br 139
(br 91
(k 9 28 0x48507095a7a4bd0910a838410ee29c4784ed212845a8b91328a895aae2765f890890a5e41c5fa3618e0fe8e90e3342e45089789f11e8388719a2743f8b31321dc6b0a123e41c16c9709e59c498630fe14a4f8cd12129c438a696a304bb1620a525c398b120e658639211762c64ac438bf2462c59922c13e212584a68832945d9472468391510e13f38c9919a40458aba13a9a94b21e0908b56049587310e458bf25e29c43cb313a0afae28790a2324254b22a04f5355d13f16a214318770ce1cc8e92f2022948a92150443c4786510e4a4bb09d09d46cb111b1161628784f450a1220c42a9a21e8e90720422c484812362ec4c941252514968774d44ec9f35c41c9692120222c4c8cb16652c9591d44c2849f8cd29a4b4a08b914a46c5389916268868863a4246c9192f1825788e8af85152b21297884a8258481050902a381d5074fc258af04ad0920457d2924a5a46097119a2c8668848770e22852b2e648c718a724a4f8ad840a3a38c9e9710af1dc285154843162bd0704759c9591623a0ee9b8cb4c411c8f15f12f2be9594d27e599350aca12264469691821f4508b129a19a9684128e162459151354c4578a9a3a1662c89793e2e690a1e256296878b14641dc23d072eceb)
(br 140
(k 8 25 0x21e26647c43c8f1062ccad92b2ea35c81ace514969331d620cad92b282bf840c8f28a4a84798e17f4d5610bb38cc11031a44845894a0bb15e2d44f88f31a6094d08f12a31d6550c23c5f91d2068983054b19a4cc4ba5e0ae9022cc9594319a52c44d0317e2bc349715046b8bb0e243d090c10a740c6694540443c10290a062542d48f0b538c4844a91647440cbf0479c624c5989d14e1dca29622063389789ba1e7583a99a10f2048e8a525c6acaf0a092e2fd1332c102495032c247c47d4d0d23344a8ab94d51c494a51c650c978a6a1e42929)
(br 154
(k 8 28 0x2063189794e3ac9684bc2c4a70ab2cc4fd1f2425341c55740cb392b1061330ce2ed0f38cc10c10b343c75856059a1e60a860ab4bcbf15e15b2864849d94b176608ab28a4b4978a535c2ec4c8cd17e31c758639c68d8294e313d40c3384f871a1e9291b18e2366b8b32864c443d211fc2028194717621c958830d62cca58bf28631c9692144c94852ca1873236978a111625c578eb1ae4689589f21e5349f8cd09734456569083504a18a495e236948d70c0ab246c6b8e24b4fb13246a064f83d28a4f43b84eace0c67d9290ce5bc2a94b0e60c66b86b8e32c43ed2d0bf21c27ccd0819332024e8e31ae334ab0b11568d8c102aa1e24c6690114a2643c8fb25225c999660e325d130fb0632cceb0399f657840c9f0ce23440c6b0c112c1e8609ae4a49891d08d4045789729ccb)
(br 161
(k 8 23 0x8e9310febe91f12a48c5f8988992c4a082c4814a42649d0458fe4988da8e0fe4685890723a5d8954c49095f28e47c978b1126274598812824cc948bb2944cc9f35c4fc5f88e89f14a4bc4a8a110e2e4598989622363f865a424ad0f10f2368a8878b12429284797610f2562ec23c4a9624044992e609c62bc236529152923444e9412963344a8930c127e3f90915923423d290c12e457866cbb1a225cb185d2b24ac2945da122bc8a897a0210a8e8a293d25645480890a3a0e25795d2842949515930466a0e63890926484529594fc23caf09f634ae9572962be46d630d119c95858afe32c2949925e51c4c45d8af19a52ca48b12421644c48d183254494552da1029e82153134460cc743c58c8391b27a21e9892b28e35c4f868a9a1629289498e2524c8e2242a285a96126e4c49085527e1414dcb11722ba5d8a59214a4304d10c131c4a51b1968a9f623a32d13)
(k 9 23 0x43c849151670e342423ceb4f421e8da9211e46d0113b5cc38c8d97e12a2c44c90113b24c529ae1422069eab62b29591308f08f3ad1f1291294bca3858a2a27cfb1410759f64dcd12c21328a8aca42242528ad8d123659d1d12113b23cbf8d722a474c70bb1414245f8d722a81866a02838a6880a8210a38d1d121164484810af33441c6ba5228e43cfb12a0631851532c099495031621aca697111f4745d92b0993ac524524fb46c28e47a622568482acb391b4bcbe947246254ad94d1762cc52a0220610a7d89894d2422e6ac8bb1313ac8490123c59d1d14d1c50f10944c5942b640a82534959ae21e1628d8a0a024f49194725620614a8790129a6589894d1c447c9910319646d1d14723e214be8a724643c7da2a23e2925049e923264b293110643c5392b17684823d0344c23cc70cb2026b89f8bb2c65344f51f2a6594978d70bb404484cb0eb18e8e85d88744c9188ea362824552b41c8d1072ec579f654cb19572964ac29c5fa3620e534978cd2966387db420eb41cbda8e4b420e4ac8d9d64c4b38bf29623d092662369184b87d9d6658999ae1f646d2507d90a599134a55f0579f62044c8eb0fb46ca686b899494264d10af0af46c4092f2823b84c93e1ae84875a3a25c3ecc720244cc1)))))
(br 142
(br 129
(k 9 23 0x2e4638a5544978c7494b188b0b914a8f8518a11c48c8d3051aa69c85fa7e2928784b91a51c34c24229c811594e4a13321422c94d01e48526c6b85d2724fc698a72949d94916a838508a714a68812628cacaa65a4a494141c28d2f2c434c214c72ac35cab204a328c8c98e8f82f21e18c6989b10a14434c155350c718cbe88f8eb16626cab2a215638a5e18e43cbe89b16618eab86394e298464c70c634c8789b0e21663987e0ea276408af98e8385088120e26cb508113641c1d49f26a464b9040a0e47c508971ae4d53f0871ae2cc9a87312622c4b9626084f85050726a1824d8b396621e8995b1766389792e25e27d4713b09b4bca70851fc62d3f18b2fc1c4b11472ce558879ae3385644f94914622c5a902234b48712724042047f1a22accb98926a4c86b9391a65a4a69252b64ac98897aa210a4e4509312a29f8588a71462645a8a51421dc3185f9a6838908992bea38698509ae29cc126a0ee26c5195b22641c6b98e8d828cbf13f35c2c97b26a344598890d72942028d9323048c89713e43ccb)
(br 131
(k 9 28 0x14105051531c4aceb04fa7e8788a97e46c812d21828093912b09f1466088d5241d64b4a493e43c9c91b2d41465082148d95931ca9abe1c44582491b08331c5fa5211a169951292d432c6b90e17516457d791122ea6242dc472844bc870b70b44f8bf18923643c5289f05a5a90210a0ee3092916a1543882d1a6654578bf10e624468a214618e9c8a10e21464088d32a3a84e4c19552844394728216a9f83f21e159284cc94112629c4690a2fc2849f196ce84f86396e29c6590f0813acb689588134c20475aa218e5784f85b98e3b851a3613e284518af22c102a98e209e4d85a8a260a421d60c157c4b83883e982438510d71d494a4258831d590e2234b49392820c71d44f98d25a5b44b8a71364f4ba85d4b7294388b51592352109754448460a9212e4384092d47c2d4bf1625c8732dcaf84494622c228970ca14622c4b94a1423085117222a43c810973ac28c670b91e431c5cada1dca88a70a311b21e484c70f24684690e27228c4b9962fc2868a92b10255cb193f25a1968d93212e50ca89531762fc5c8e214e184948b910e1cc5288a92e0c21791f094a3e518528c726e3ac5d91b0a21e44995e2fc338712923064bc8793924646cc887711613c5252d2561cc4e5132b24c9a615e07a5191517e2ec3b8a712e4944ecb72c4d1)
(k 9 39 0x5ba3e068a6e4bc958bb10624c4d96e51cb793b0b624c3c88b10a1714fcd30d34bca110226c304429722ec3f89715616e34cb78bb12e2aca506092b26a97946139304689672d24a44bca32a68f89fa4a0891825b8a3504c744c284b302dcd116689a4624228c5997e2724f8b1038d154bc8f89aa864943451b2922cc990bf2725c42cd2d464a695711b29c26e8d89aa5e524538b511a1c44c9230c72cc4589797e1326895f14655c8fa020e324605b8e64f8b3404438a3a524e44051b16747c4ba5e08d932699352862dcce94d25638c5a88514a30435a6e23e2dca723223e4592527e7586888b1024d4559192ce57c9f845a26658d708b0ea26c1fc8111a2ec2dca509194216e409350b31d43f8639192722ec9303c9824d85b9330d61e44094a1829288d35c5f8af026d1b09b4dcd709219c5796a05096e19c6388d1266b8af17e398454b32c426a1ae9089b2722ecc116a2bc46a9211a0ce5649ba2647c5f89b3441426392e1422fc8994b0c222c5888111a5649906ba8644c9b88d15e25c688409323889b88111a2dc26c470b52fc29cbb0bf47c9f0c1a364cccb0d1236204a494b2a24645d87f13624c4b8c710a4c45a88911a2c4658ca2361cc6587111a2bc5088b2fe23651cb38c111aa186516a26446c3394718c59ca99a21024f8830b308527c658732425f897026571344d18b71824949f91926a5353723e7582cc3589a98e19c7589717610a45859a3212e5a8598a20ea588319366088d0c729431d2513e13e26c9905098227c588e209f18ccb38c1d412e29c9d90a0b4a6902234388bf26a1165b85b9a21445889f2e50f)))
(br 131
(k 8 23 0x1a647cd12ae2ec998b123612a9085296e63c4082dcd10954ad5f0689a64045893314e1dd2f2760ce658698b723687843c95ab25944185f12a484588672925045793b22c13c658832f609693a6990f15e2548b2fc4a428cbf15932cd396516e2649b0d10732bc8d843abe3ecab93313643d4d04385da42254978a3132274409413ec5b95721e4f84092f0ee5949d91f0a327c8794d132234d70518a728a2d49915f2948f847d0134c204d728209926c4a8592d6344459651965f83b9623325041fa424ed03)
(br 107
(k 7 30 0x26a305352625842049d14a4e43888507f26446a1e21e535571394ac43c98aca12aa29372b62428a8294b340446c7728e4244f91909510f4d44d4c127e4e44689f94a24a4291b0a69968c89093e22a1324f9461322c44f97e8189f8608cb12a28c3e97b40c698cb97e404a18b75042ba9a94d2865946988d2564244f8a30ee4648a9414bc5145d92b15b4dc9794316e4ec59a3e2ac48529)
(k 9 32 0x698aa95727c5f88b2d68f87d0d3284438b313726c2cd7b27e484988c104bcd30e64c8b3abe2749d93917287ab2132a181322fd4316629c90ab27191913e2fcb788728a5c49fa5e0aba3e8193f4e46694b2ce5246649ca1e25eb085f8b3a1e9292d11f13b43cd30a348427d432329a8518809392fc9091530e132b18bb25a1329f8929a6424564c1286a088195f25a20c9c8d121e2d42022ad032644d9470754648491528669c5293b32c4545d895a1e28c4596e04ca1e2ec8c93716e9aa361152fd290458bf4dcb78b3a3e242ab8bb25e43c4a8b30bf32d13092a064c48c9392024b4998bb2964f44a8a328234c65869957206879291a246d4d0658c14d49791528220c9b8264e347c5595f2321dc1964acd389d2be50cab92a8987197e1c65b8559a210e51868a3626a32c8a8a348438d291665783049d93f0ce47c3b9412c62ac949374d42bd2b13657c5d9151464645b96209d28a4a4408469351022e49494328a68a3e17e9088fa320ee8489a8ce17e42895a8e14d4ac498bb2e650cb710122a71868a4a0ab1325789f121424af98213e57c4e88132c0954d53714224c5d98710a304a696723221c588a528e8188a90615747c9e9492624848c881162584a392924a32ca714d2128d85f9412424b45392926e0b9425551421f49c8aaa6a2ec4e51f2362562dd191a69f85388128e454ab96524a264468d30ce4ac1029096e21434d4d13925e2dc29ccb14a2624289aa4210a608b927c14e4c8bb10a234658a51622bcd113514e21d0343ceb0579551824ad2f16250427e4fa064a456515226212a188528e26cfb)))))
(br 117
(k 9 30 0x25e408af0d26b840a2a19a778b94a4ae8450959262565995324a55d411532563b849a8e27a59c8b0d72a4252284d71646649894f17255c2053d5342ba32d4122a334ad12b126305590b12567184c52928e56435c668cda9e8a884a560b6928e305ca124b9192e64f88d8af474454ab94d2ec35c1aea984729646c9b98d0cb47496822ad2252548bfaba25eb086b961534475591530811fc4f86332617c97a563994712f06b1724b93b2d65349f88f0d716c4fd1d23608e4fc8e947236454539592e62e5530409ae474958ad52c5ac504471dc2b4ef24c61cbb41c19a24a77a2a232438a90b229a5093d2424c5230cb17f41c1ad2b12b2cc218e323a35c41cbb24e52935059ab24b48a8b593b28e988b294a08292898afa27e4ecbea3608246d4d11b2bc62d3709e9574c4c88812965651d1652ba4b4a388d23645492aa629a5944653515e1048aac21352349e96122a52c4394d1022e52308da3a4545c9531355841ccb796129653cbfa7a57492a420b35650912519a2c4a39711524548e93512648c3e8a11ae4ca1e0b13348782b24087d1621587108111a5390909f5858b0860fa318a78a6a324c55f18b38c3bc46aea2bc4943e93247409f20424d1d2ccb08890931d48d8710ca2c24e84f9de2bc27c990a70c6878ab172608878c113e474a102b0e61824c4468b91c64f8af23c1d423c55a6229a5c95a29e2628793f2c226aaf89eb1659c4d4ad0ad51453d2915f4742042d9c6126478af32c1f44583887d32c50a8e2de1191f4b888d2c24f4989de38c5c93f21e256508ad48cf7084902045295671424dc9693d1654644c89696223420450a5226e909350ef1ac53ca3ae22a41c69f8ab1524b4ab8ef15e8e832d472425656b07f2cc212958c127e9789a9652e24646589a8d6264848e31522c48e865966568778a11711ac59ac215e57c4b9591de1c45090926a3048e89320e0af5f5291625d8b292923d13)
(br 113
(k 9 26 0x8997615227a468812b6284b589aac24c4176898672b24f4588ef27e2fd291272944a4cb20c49c8a89d19651c60893a6a2088995923e2ccb388727a51c5896b0e6226659322c22fc4c93e18e2ad2f09f882a18182a08ab2d219c8c93128a51c5893d25c454c75d42344092f46c0fe89a565342c64ad4117228456851c41a262569e94a102ba85099915a2265d91a1133045691b2e221c9907f182274a397e2824f86596b2362ecae89d0ea56521069105095045d91f31a4a4a396f27e2869e92b15612f4a5651714c450d6b04fa86659732d24b459498a361648c93524a5351d09e98e49c5055d12f4d449c9ba8a2ae5d839a2a1424684bd714742fc9f12f27e26ab597b05629c558b50ee32c939452ba584ab89d13520d210a7a3a28e3ba3627a2c2485352a431c1653d26a56495a9a8083042ad21474c58990410565044c97b25a958b9a3607f1de95a4623a4846b0c124e4fcb0860a761844784b10a1fc3595b2364184192b23a2d85591b27623c8f8b3096164a186b2fc4a451cb925e302959520812564742acb330450841962184468a914aba898854896a56a78990c629c2052f3162fc8e8750d623a2fd670a923ccb13129a2622344385d0ea5149091d12e2cd29132424528b114256854cc129a23c5288d19614ab28ab8a72562849095320c2944f0872b6ac94140409d50456852856235752b21d4209352521268e85083e952494898452a656c8c92b2821428f906638ab81598e0f4a08b513a2563f86709e5cca18330bf5ac5357523a2644ec8512b25c4ac3589d97e2c44ca4a0fe918a695d12e162234b923a1d92f27cf7)
(br 119
(k 8 24 0x96b120d28785c9622b45288d25e0b346c9aa3a11e1ee898992b643c9329a17e44c5591d4a4565690c123a2b44d52126e4bc8789346443c6692f23a988b794b2466b81329e96326e8d839a5e25cac91f1ee4ec87a121562ae58c8fa2615abf8d729a12c35857a3a4bd410898f7141132608d723a24c5392d2aca690f286a38568d70d119a2bd312122c4ae94713d5049095921e8a89f0419ee3345891515e1dc468d116c23e688a110623e6088b0fa46c988579ae48c668b1131534a190f4ac55c1a447a5a27c5892508d5149b96f182162878aba9a24a2122c53d46c44ca1a6a1712b25359312d44d1d08ea362b21628da528a976052a3627cb1941256252898b199a2525888da2a5d95324652d07)
(br 123
(br 101
(k 8 21 0xb099953ca098327e5ac8091925e4992b0930b391a9d85358946cb08cb88f25e4fc878834f44a56b14d57c8cae625264c4f53162c46c27646906ad89e90910f4644ed1d15a4acb3a96052a7a9d8cface57c20caf28a4fc184d7a9621cad8c621e21e9e8ad2ce17c4f52b096598b08ad2622ca809672562029793b49c326a7afe1312c23491b2120cc5945691a2aec48991712c24f4689214a4a685695927e2628794d2c443c4789929a62c589294bc4f46391b25227857a82141252a392f15e2a52709918ea28638af2fe51c9e84f1734bc8796b2ba2528d93b24e9589389393a31c55d35161664229211355145348d14d46d0150c17c6894115f4041acc70ad2cc2cc63a7e12e4085796225259d1d15623ac58bf9012fc2bc2f96751c2c4408a923d13)
(k 9 31 0x4ecc71164b48e8812561421cd4144c9288a25c11a3e08a238431134ec4986307f13c2b441a622d44c88b14148c47c8997e15e2fd670ad33411659c4097e0bc448830c62846385c95e8d8459010832048f91e13223cc101ccc74ad2f0b92563044790119a2b49894e5581d9a22765885f13e18229eab81ba6217c3293513229c588b194b1cc43cd119a33280843c8c89a98ec594510f52c31d7505d264d788fa5a28a4b48793e1752c44f93d17c344588990b11748312d4741fc0f837132404ab05d15626aa59193052b15314f4f4878a9ac2404bf11b1295348ea4e60c4d46392525a214458971562742149389d29494893a3a2524ca82057543654a993d29e4bc558aca5a504208a6a3a0972acc124e5152b2be424909612e44ac4a458a3e2b43091b12622c58cbf28667c9f88720229a878a29432ba5344993f2025642c48757c504348870bf2c53511b1062ac4597526a4fc2d94a28225a6893218943c8095f27e9e847d2b13267c438ad0b64f4808be2022b52748c156a08665292424b4282baa7a4d43189347450460ac226ab58ad16127a56cacaa615aa18a195723a8084c9621565fd2b44cb3))
(k 9 36 0x25c578c71764fc5096328623a23a404cb28e4ac4fc639630ee5d87f10659c50a263364785d8cb4ec50c52c9757c2755313d1961162384f48f20c4a4b129654d1b057ab61a44f9452124f4afa46196574409531064851516347ca1a3a5949295d24e4b4a288f13509ea868e88f43c22cad2462429494d2823045348c98928a4a4b111b45448c8d95359c508b297126a534a0953202b188d8a51354848e94111e202a98ee087ae2264809532be9e880ad24949d96126a574a694130659ca296622a43d2b1155d41165999a21e4e85794d11658cae94525a4649a9292564845991f282494ab0cd27a484a0853a46848548b123a4ac6089d0328fe4fc478ab1dc5992609313a3f8aea1e2649a8b094a2348f84f11e24a5793b20ea588e8992ca2349484f19a454a088ea7e282464b120e4081ad1b06b1cc5784f11e212a99212ba4d4a098320e4fca190f12616d2f0a181aca94051b25a464a5852a4221c1cd2f14e21e498909024ac485072121215cc97a5215e4f4bf8a523a4bc4693b24e405410931dc4042ec871414852314311a20c4c88709d24c46d290ee514939232825881f4949624744494124624d1509d2020ce878b09164aca09152cccb0cd2764ac9f35c252658b1296424a09632a650c22cab22a1168793514148c2d9272b22964b87f22655cbf)))))))))))),
(br 133
(br 106
(k 9 35 0x16625cac9192925848d94d11e29c5e846498ad254c5e85d06a12c4c82590e12aa292715626c489820bb254b70bb2543a86528e4dc4794917528a5385d12e11e4d87109527449c7d304489192062ac2ec8735c2f4ae91b24e554a48bf0a7a924c90f0c2244a30ad14a23c4eca70952dc9f8a32241ce5d8d71e48985e93129267828ccf4ac4dc2cc919311375145252b13756428d1311740cc119e1dce309d4a4252624ac95133cd1095a062f4529131664a4988c9132658166608938a24ec5f87927e4ac688cb14b33cb7a922dc8c9512525152f03448d122122438930552f44b8c90952cc244a529a266518529452dcbb2ae51c29d2b25e264db08f25e1ae2451b12f49c2cd6f27e17d2f44e89332c16697a56149254e721e0ad5c51f0c11265f8d193728c39d130870c329c518488ea2dcbe8bd0e26d8368ad12a3c8318c1126648a50bd1262944e85faba6449f95325659c4bccb1671c49b97d0950ea5345e9b6156608649460ed0d2156b792a2b43085113ab8a6213a2dc538a314aaa81f4890ab47c3187529a43c73913182ac8528b716626c538a325e1cc938ab1ae1e45f8e736a4dc988970121b4b294d06d2f40e84515a948948510ba564538b7122294649a217a2d6488a52b26788b97518747c36d1b2da584aa8cf21e55c438bf1a244c8195d2b249d891450aa1126083d17a6942b2448da1864bc930acb463e8448a26f476879145274564a50a7074564c93128c98e05198233c5f8992f44dca3a92554389450a34ac2cc790bd16e44833c9940c28c8784792a2fc3c95531c2d69585b8bf2f42cd6120621caaa4e28a14695a261329488f89936cd3)
(br 141
(br 164
(k 7 22 0x1560918c66049e9ae45c5d8c712f32c32c9e92614e51c9515a10e4b859c499a648cba84999628e9786ba966848f0ba89323c978eb166b58979461462be21c8b90f59cc1869a962581aea393211eba8c71964c4598931561d6518ad1a2244bf2f418207f35c4784b9965a8c715a5f41264c89517e4883188f2ac31ca30c7534bd11a1e42f4d117638c818ba4b8a71121449e8692c21529992310e18e5f8490ba1d4818c31d62ec688d313a28cdb)
(br 148
(k 8 27 0x1321532f4d71421322e85a94a12432cc729a344388ad0bd2ec4e8c30d127e758cd0c728c23ea99a619253c5692330a4fca58a310e7182a4c7a2e5bc9d94323e4bc6696911628c6986996954c918eb18e1329f96eab96e6b8bf26654ca788914226635c430bf274af875a7e5b42a51f0b72ec13a5d89214aa685f8455141485d85d97a2fc5d075afa978af8d717629c8f8bf30e638638bf08e50cb797f0c757c4193f2465a4cb04ca8a6986499a25e31ca336c4bcb493d24e28c8f9532463acab)
(br 140
(k 6 18 0x2dcbd4fca99030c126e638a9aea0cd534d72fa6845389799229aa28bf31225e9d881aca1324fc8186b97a918b389929454533)
(br 152
(k 9 33 0xbe86097a498a90aea1e319455346b8a717e3345a8a69562e26183e8a52dc2f4a10c10843684bca90c11264bc5f8db19ac485eb42b28610bd16e063b125e97116e35c5384115630c5f86a0a9294650aa18424c6d0423344aaea2fa17d594cc8b3aeac494519a1b4284212e24fc308ba12f5c4d094516a2fc2e8cd0c11b4718611144f4304b714e4bc284488ba1a6ce82dcc71a652c458e314e574758215d44983698617a6d8bf1a44e8ae93d0d22dc6d8610eb174d28508da5544e8cd1d453454971234248b88c73422dc668bf14a544a295a18929a528911c408f5f46d8a698e5e8952ba288a68f21522fcca95512a5d43058919a2ec4eca31664fc0da5eaca2fa2f454aba08f305530b29ae38cc70a294e1526595a0c70bf574bd11e714eb05d06328c5e84315f3ac40cab0e32dc304549ae13f38c43cd71cc594bb24611720ccb60c35c8f8eb11f28cdb32412a8b88b97a2dc57c51a3e0a29f93705e98e4fc9b92314f6b52f050a2e31c5151f36c53c3043966436d7117152c3aca68d30d626c5987f23e4bc4b88d13a3323895d0f231c2ac91196674b894b35ced)
(k 9 28 0x17e2cc8f17e4bca7871aca6043994345c5f48712634431d4d1862ac2d2324b3a2e106b094b2c6644a8a762fa9b8399813ac698534c318f26e32c28c418a518e1046598f25e5d57d1265ea060c9554a59372640c9306c493b17e644a888749caa99513243c9baba14643c978eb14e2fc528c0aca468638aba2e99853c2c29794d59cbf96b1a22cec3951206be8d3296574db13b17f28e52c528db18e59c8f54c55428a7e1822ba2552712731c6d953296654aa9c11522062dd371954fc17abea5e27e38d0f0a2192574939c516ad68649336642345d839952644a98b51426b864b022664bc9b8599a6304658b52642f5511a12eaa68818e312a30c59cc72fe2d66988321e196534b30b361ca18419ae1526d8992aa52ca9b127686d8e328656caa9912f24fc8d3821c6d591f0ca54864afa24447cbb0bb30c4e8b51a631c2066485c46b8c734264a2e9b84ed172ac47d5312f4cc5f53d063a5e4dc2769ead254c6d8b4a66182a58349a13322a4998db25e324baafa54411ab38c135653cc891f2ea2d46495316b52d713b545)))))
(br 151
(br 117
(k 7 20 0x28a8f8b72fa6d9571521b62a4b8a325442ae534c72f455ca29ae1669893d097132948b39a24b42e26da9616e4b4a5a4643c304438931522f42a52312336c688ac956a4859d0f2823445e8db25a5fcad89d18e44c5b51915b4a4a5a7e1453b4968bd14a34447cc90bf28c64d1f2fca59572ca2a45e94d2fe4c8aba9e316a48a296623e609430c5aceb093d2fa26d03)
(br 129
(k 7 17 0x5e8ab1174dc30cbf11f4b452460a4e23425a5f4cb3b4548c905a86894a47cab33c26e15a8f89113632c538a92fa5a8c95142a4649b61569584e99a0a549c5eaae304ce97115a5252b2fe51c55d4d11750c8f8a68ed4b415aa099224e988535574dc23cbe92b514c7)
(k 9 40 0xa506394618e6197a5244685e93214931d272461e444cc90369925593f0991465985e8a33442d425a529464885e96128a879872d615c999272ce57c4d97d25a48ca495229c4f92b2b215227e5ba521272a4ab0b5132294569290fe4ac4f9452242f4549221d43c85b93a0ea6885b9da28c2f417a54a9a5140cd412522d41f43508a144ac84909717449ced13a15a368751a527a49c31831a1e12c6dc9325a2a4a2922152388899562de49c54a921520ea5b9a21e4c713d13255c4f92329213f31c55a4e464969450975343b5592e224e878d10892a4c10bd13e29c518608bd43cc3052854932478a70f21fc2a52b1334a44f84913d2525e8ab08f21e2ad271a228cc912711725c8799e658658b51460c932c5bac2152a2832cbd18c2a45b8c24c4918439263044e93715647c618b32fc30ca493f52c3245993127a1e4b29590fa3045a8a111a5344a8d1152274cd141043cc93128b95216f43c4f8479862de658651265e824c4f4953241dc6093d29255cbd16f32c8f98e0ab94b29e264bd4cc504ed2a24c49696511a60cb1a4e1524e85e99e09723cab0c70c73249e95711a33ca58ab13222e93a522923b4608c72cc1ccb70c7334d705b88f14e50c3393f0ca61c24891166274238c345c4cc5b13212e6b8cf17e47c8c94125a15251811ebe82f52959c9591f22654865a8233c0d48c94112a26cc90a919c464710a9074508478ba27c142529862522482a4175130ea2849718647ca196e13e1965b84b8c911d87023d672564b94e12b2524b895aae5182a56713e33cc38490ea30c518b74b41a4cd08f1525f98e3122752311f08f35c678bf52cdb)))
(br 101
(k 9 29 0x9f88ba7a3b49d951094a66b3899894a26ac863917262c38a28c713e5b873863ab2b184a51753c91831d3d38c8186492935c39d6f1310e207131ca920648c618b32666d8a289eab2878cd12921e51849d490e34aca293f21e1c6518d12820a91928ba520b54a49e97a14545d0312935c14a264afa52524a092d24630c959b615f22e224739192ba5c42497a2dc9481a9520d25145185d0a221c488e214a3c92d2b2122124224713b46885e8ad1d44cc9592d3044b58731c66aae16a2f49185a9c65bc648db33c5582668b8b39b631d292e24eca094920616f45d311715145153f2b2132608872ba1132952d23227e38d2321e0e731c9490328c2f44899e1466989f99aa68548534a92529982f5170e21569494d28a464ac8ed10e6395d0a94b4534a493d34445c2f4bb4ec44c638bf3041b630c4c8c91564b53340c2529e9ae266a78968bb43c4cc6b90f48c6985b99a28c2f4b32261e43294f27e8b8bb0fa244568872821412f4c71332ac4e8d3141574608a313f48c5f50313f0ab4a52d2a213d5f54913f335270489761766499eb087385fade36c2d88193e28c678b721e534304bd0c22622fa9389d21e28ca910f15710e27c6ba06a2823c730a943c5199217e4fc958b7246184e316326635c6d887146948768bd0ed2443c8879463244a4a50b728a569760a545c45c40d272f4a18b2a7e17a2564389316656ca18bf266a08998bf44c4ad4508ba66c18528db16e344549134b4305710e75644f452a9a1a116c5155f4a450c939ae2b28798e05baba58cc39692b65bca88d12464cc8c97a564b894d2924ac2f8731c6514498a6a1e698498c33356b)
(br 96
(k 9 30 0x43c4b94913629c518a91d62b22dd3f0a338c5f9611a61ae6189ba0614b54c9e8a3123524ab12359434d2b24e061ae2b089398e6545849faba11e8f9330b345c50d45099a7aac8514a1ab266454a3218e95895aca0c49272264fcb313e57d532ca5149991f26e2be6389da5627e5748f8c719a25cda9590974ad710eb30c4ac5489f31a4cc4d8c330a5d4b89450ba8b8d755c2b2b09572ca2a450d7140cc9063a5643d3114911f2dc9998914749c95854d6548cc885253726649cb096f23eba82d25bcc390f32263cb3927595894c4534ab11914e2c2a4a960c72c2c4992167306a988f9562ba43d3710e1ceab9615c44f5132f429211e939135d49d9a51a421d0f146144e88c92f4c69993222d4bc85eb122746695d2462928c9712564c4ac9455f447c1c6a4a464ec4fd130b35d45253712e4cc8b9590872262c2b4a8a22e9e8c310f11f2ccd30b34c428ca593d14e5e8a494d40c1c69691f11f28c9898e4ac9385bc8994b4b42a537256152938c317a4cc23cc712740c49d1723eab854861a4647c5b9372664c4ac9170c74ac27c5997623e81851a9616e45d1350ced)
(br 91
(k 9 29 0xc9324c90e44e85116a174ac86494225c3a86491ac19af0919372a44f08a0393249518313745c3a96527643cac95127a15c41931142768568950c72a4890e32de23e6d9861864fc99183334594769ae0c96649b869087b06638550992743a8d719aae82ca638db13a2949519a3ac5a8a31662654105d5235744a56316347ca8863a323068797a12939c9e9a20ed1b645ca111305536c34cae9121b68c815c554f4bd0c72464b4948692ba458154a128c1420aa5e9763ac458db35a468284c71d431ca508f92934c5989ea1e27c8b93f2643ac0c4555c41b62489918e1544584f9125c47112934448c4b44a98e0344b889a8a2b43f86ba521da7586d91727e46869aba27e4c89886d913574bd0e718e58c34d1f28c54d0f27a548468db19e31c5699aa69271370e70fe24e4f92907f15cc729e2524ec4d8832b29f84aa4627e27e6396a21c31c31ca333c1d44689525a5d4d10c719e44d1718b27415263896a7e286b794f30a254688cf1465744c9472466d8678a315219e948c913a8f88c92d246344a391f30c4f50f09b1b66689e9ae0c74a44c8ad27659c4a95d0c9464878a71c651c31cb32461b66b84f5292f415294a9e25c2cc6dade30ceb55c38c2ca9f92e5d45693713258c31ca1a2e344c785a89733c5d4a329e0cf31d1f09722c33d271753345d8ab21e34d2b)
(k 8 33 0x4b50f1324ec3587f2527387396636c4194b0c4966ab97724625c2cca987398e8f85d8c7274cf86da9e21ea4896ac21769b92b0a488711a264959523acac94b29e36ce306d98e818344e72d443ccd04dc9f47c879861d625612a45c95aea638959c61d661873a962924c50f0ed5144ec99a2606323c5d88796622c9f8a912a11e7583c93e39c2ecab0558a517a9b89b1664c43a8a131c47c46a8a4cc15263a2e38c246679170a531c7193344d4d06398639c418791122444e8871322cca58b5176132a68cf4b45347193727e4ac558cf14a11310e5088937a4fcb89412c21b44c94b1525ea52096a5243c4388338c3b88923e2ec698cf334ad24e29c6b8bf)))))))
(br 118
(br 96
(br 115
(k 8 22 0x47c90891859a5e624af94520e47c559331c644c9e8c484f8d29095225e2a87587f31c2a438d212924c465a2e15248c898eb1aa54c15a549762f4478479861666585d93e1224e47112131c47c6b0c751c48ca386b0a94bc2cd130c72f55b50c23c9794e19c598bf2660da5183eb3e51c56952174328710bd1d45c4a191217a4884e8bd0fa4585e8aa25d3b0bd23e3544b9370d51562cc9789d986908af18e4fc838bb1c64c4b714b2422ae2ae549c61aa5186597a44c38cab1234e438d4725e25e196a18ab31d27)
(k 9 34 0x1964fca98c728e17e8b8b32625349088f584cb4848d8a927a10eb286595e2425591b2426389b2aa6b48393f23e35826aee59ca584ea2614e4588d93210e2ac93913296698b314619628c90a4618e2a46997e25a6486394d35445ca695511e35445cab27a48c8394b27e44c6489954c34c9317d29a14345d6127a24c9b95317e2ac6a97613e11341c9b30c1aa69a768184389389397a41ca294332c32c5923e2a414e8d92b12d50c1ad2726e2064d91f1864fcc70cb2fc59a5e2262f48b8fe26e30cab8af27a46c9893912626c518b31764fc5f91725e4ecb705e8a1a8e56cb7890a3631c8f93327253423654946242ac8bf09f2cc898a3a4e0bb52523121354d312e52c9789da564fc8ba1e12146c358af29628c5f9330c7192878992b24ac48d3b0b74fc31c91aa613b4849fa2635430cb31212ca5644b92b16e534639261322fd0309ca4e5582aa34b125a4508750974845589e95d2dccb8451aa2ae50d491434c4a68a1a8a05749c9d9712c21345d8a11aa1f4a68b716a4fc98923292b289e89ea36584a294d2862e84f4c756424c1a4b713d40c6393119216e558a288a354a6af60d56251345ce304393f41c4fc4fd0f1462eca729626e8985bab23124e52b25a1a64f93326213e8f8484a923c27e87a9a0934854909f27e28c8995e20e818818b0a425f84fd9509f484484a325640c8f8ab17a4dd23034a7630c8f9532cc4f49089f2924c4b78732b240c96843a5628ea98932662fc8398e17a1cca288f98e4b410e958c723e9c82dc578a34e5670b718e9f85b8bd2cc5144d8b35b426e31d6f25a48d4305b97a1e8638b316e5f46852125617e9b99514618e2cc5b8bf4f4918892a450c5790728e4dc5e92d0a948c398c75242c22597f1464f4a98c340c2bd4b4bceb))
(br 100
(k 9 36 0xe67382b51711e578a7054a265b85ba561ce2bcbf0a941c5588b99e1c62ad0310330c30c1b43c93f2bcd50e315e29c5b9072562fc618cf43c16e4f4c49511867192325e4c48c9531562f483a362ba38c4f8551664bc9f9170da264738450b265854c952e2574558bd1522849e86253d2dcb088f10733c2dd13059a7a8d85e9462363552b14540c40cc31965d83128ba361745f8b710616c49c5795624c3c88d92e32c6a89f11722c518c335c2ac28c8195925e5043a85d91b22e4aa0e2364788709b354a388b10735c6188b883a9a87854966186738cf08b92a534989291061b43c93320643c2548c91746c5f9c604aa06a0855a362367191723225e879290ab2fc24e81a0e5698e20e1ae4645e94129627cbda5e4dc4cc5e8a907f504598a127650d1f0c74b423d290b744c4688d91f25a4c8bb11b17a4b4438bf2ce1e44b8af1c68796d29a2dcabac25c4b49552a2464a98e32b22f4459812624b4ae93728e4eca089ea5239c46d1f09525e63856a9629a5d80f53d25a2b4ae90f236545074fc46c5fa4612f25a24c5daa60ea8992311e1e48f8e3156518578ad32c44c5493f28a54c4589f1662326382b4c747c9485b9292645d8639c60b34bc5193d1766585ba7612e16e9ea1e48d2b1311462a68388395648c658e340ceb)
(br 84
(br 99
(k 9 27 0x43c718892be9084b2b4be9452aa4b47385fa725942b94d12a4f46d8a5075a064ac6b8be9362fa6d8b094911e4b50724e43d2f0710962549fae216740c8f91724c09718c4fc8336c9b86d9760bd36cd314743c598979d617aa98e311710f4bc8f9261894f49ca0e5c44bcad46c55818c7d0b20fa2b46927e2f28c92b17a2ac4f51713d21c46c698db1d64ac9f92d3a24bd211611844ad4510731243c7389f11b4bc5846111936c95a7210f1a42b51724e27490b422242a628ea1a424b443ae20a51c40492f34208a3e8571662b45e86a25e17a20cdb27a13c38c759211cc4e48907d2ac498425b84887129a29a23636d892425247d1735c4ae83f1892ac21c4115a25402d535a12243087928c5b42ccb697326e1f56113a11736cad8a716647c6b93724e4cc43aaa25e4f8759a62fc2366d86da7a21c8f8b359c3ace71072669685b92d38c5dca99471ce4bd450e32b43ac8d90727a0f54d12b06d46c738ad28d29)
(br 105
(k 7 15 0x59c2765ba428790305f9322cc5e92148c51c9f08d1ae11459d0f13e4848707d16e48ca58b0a425345708791e4eca30eb25694850c949612dc4b8bf0c640d1311336c2dc899561b60ce28cb706648c438909131532ccb38b5256878bd25644cb2a1e38c6d90353c2dc538d72ec4b85ba6e206938918db2bc2dc5992b206034ad8af1ae49c919292351b)
(br 113
(k 5 20 0x48d2714a4b49497e5fc9e94f27e51cc48ab8971d65b8a30b7534a190325643ca991b)
(k 9 28 0xe715d46c8989f14e4ac8c9212e254c9493327e2bc0692dc730eb29c9992324e2bc4a4bb0db1071a4b292f1762444b8af24e8d844d754dc1b6484a48fa5585b94226c44839d230b227c3589722646c22c438730b620c4d8738662ac8395e27e46c4393b0b6484b726e226938bb23c46c539490db2ac26d2b11b4fc46cb726e1ce5d86b24e27c672f42ac15c5941142646923c559070ae5e8559ce6d83e8e229a4a89f11a54c9b85843551436c979362d51709c96e2264bce70ce10e5792143c20e25e1a48f146234a987113e6d88d8af4fc398a6a3e2d49393740c36c12e97ac26d881ace49cc486da724785f07f2dcad94b1361b645823cdb48c1ce2944391e12c9386da2617c5b89b2649b90f12f28e27e9490f2325241364ca462265b9210572f4eb0a52ec0db44c8191e43c5b87319c28a4683f8da254389562e24a4a32fc1c44a4585450919b645c818835b41d6948e214536cb712f4845559d12f6244855d13649c5d97e46420e7392f12654d2d16d50c2fcab13346c9593a0bf4e4a48a713a5848789316e44c95887a2e2ac819532865348d9662460fa4651b2424e4438830973ac0e8a104c9d619c2f8832fc45cb50bf27c36c8d1161324e81a94d2725d845c991c4498a986d12a52caf93724e2d47585f13e2345f8e723e5585d86da464cc4a89d29651c11723c938530c64fcbb28e2bd1b12e11e5f8eb08f2ac10e5f8e229a2f4389260db2fc559321ce2ecb508d24e4f875a5e236a9a0e22e5985d87d11a524a310f2be23629a9fa52654624291264645184aa3e252c2894ae221ebd88dace13f46cbb13f4dc4e92d12d48493850d1b2f64645f95f23e49c8793f26e27c97a2e24249caf8969b6ae8a184188b46c8f95726e49d470a293d13a4dc46a362ccab2dcd704ecbf25e2cc5a8bb16e234a29d649c5191325645ca985fa425344bd1b1264a4ad))))
(br 76
(k 9 26 0x14917a0ab1469392f094a4e2527399624e4bd1708f26c33d0f0bd35c8c839ccb38c05740ccb1c68d85e8bf19e5981fc45c9b13a47c3c90f13e6b90714640c71a865a88d8ab1ce4a84a8b335446846d3d28e27ca69552724b491919292274558899aa166678a30d710727ccb0bf1aa718ab136a493723e4b4899592aa2869e84da9a1565f97128e1223f8b312a38c5ea0613e40c9e91a57832d1722617aa992b1c625e4e8a31665b85f89b5741aa23644d7f1460da9494d2921e41959514a22640c4b8a31ae32c8da7a0bf3547188c9ce46c4d8972923092d06d2345086593a08d1844e92d1ce5b86593e25e6795e574a29b62a646c40d3728a2ac4b8a728613e5788d25628c898898b51565b846d2b38cb0823cbd27a44d4d1033546585a887a5654c5385712e29a819662269482dd1b29a4e4a98d517e2cc819b62366b9a606da5e41cbf2326142fd5d29248c36ca515a4eca689d99634c4dc9791f4ac4a4979072764dc9994924644ca592b54c26c9d8cb40c534236c6848aba5b4ba90316a25e518959369c99513920e43c4f8e722629cb6aa62da54d590af2ee29c4b88b25e2b4bea6e0b54dd492f4eb)
(br 80
(k 8 25 0x57498823c98a3633c9592d12b2a62ec8da0e1a6274a990f0fe27c5a96e2aa0bd46c5ba7a574a5a2e24246d510578b54f4b689119e0929089d25a97b124ec095124ae9176249e84897a064528890ea0941883d3a21843ca9a262544ad28a3125d4d32ba2ec8ba36312839572aa1a69694529a1d649c69a062421289f02492741c8b0c309f34c790d317a3680f4bd24441c1b6c496e514128a513e38861a5e16d24641c97b124e88d8569a659823d0733c6905a91e2422bcb717a16a9e8c497613a518d3276535590b70c335c286c487f13e4bc3689b36c36c5d9462bc5985986da366986995a1b64bccf12d0e2ab8c497a15a46c094bd25e0c45184953529)
(br 68
(k 9 34 0x18e308911362343f8790e228ca50611460db354398e310e39c20cc730c124a70b21ac488ab0aa18e4e841cc74b45d53d0eb35c9505bb3a25c469c52d25b4558d727a29c699754840f44899e0b71469c88f252614108cf1ae32cb891713634c46921092578254d552418c3ac39d4114338c952e227431cd30eb113282698a098e95875a7e27e1d4af06332c18e3484aa822dc31d7115e1864e8ab27c1c64aa2e23c40c758d32fa0b70ea6389714a24c4596d11a8d94927622e659230d087527624c5391721e34a5e2ead68d09462bd210d318e4bc31d490f2244cf11b4a4ad1651390725041852712f695750b70c246c4f89309341c6195e1595d4a08ad3ac5349b1410ba0e4d08694f42ac2b4c7072ae82ac0fa7596e23c6b8a713e2365790333a15e93b8226c970658ab14e3f855a4e27c4dada15e2b51909312e31a04b2b57521e226ac8920ae54d6508995a618830eb35c2555d09715a6589b0d227c189a615624e4648798e15c8d88f0ba1442b57d244bd03f8fe4a5ad37a6d4c696533a272a18baa3644c0d6478ba11e9391930a14eae84f91625cbd1c60a1a726ac30953232e08393ac55818ee097a0e4579962366982ceba8d3504949a131a4b4a29552ca5c4ceb621414e4910aa1c44a8a30b3abe2826984a4c749c2a943232244d510323440c6999e368ba8d31966c46189094a0439962dc490f20926182114a2e29091e206518389562424a51b093871504618213321fce299133a6044d8a53424a50712625e2ce40cbd12f144d08958cb56421c23c498cb12b2dd2f0bd46c2dc8191b51c2898e196a588b0821e43884fd071c646c950950c312a8194652539024aea51418c391560f2909292b4b5)
(k 9 26 0x25e528274478871642266d9171364649521e1b69c93d2ec13a659d60952eca30950bb164d70ab15e32c8c90f2362862ba4aa2e22e286528cb5342552f0954f42ac4d8930c621ca331c4e449ca52a2464468cb29c0e25595514e5149693d1274e47591911a36825539196598ba8ba12a18e2543087911e4c4459aa174188391262ac4695a2ba1aa6588f0ba2342886d08722638c3285d0ea24c6d88b13e2344d88f0da3499e0ad1b64a893166234659a618921c2c234a9a52c559a126236c44d3d15e15c1a411e349034e42ac5d15a31275a361194e4a30c49464f82bc63b1246c6b8eb0c70472cec493b232658638af0f457c2e8a325c18e9c9312b49ba5e27a32c664eb15e07251808a9a5a4068a1b6a2b5070b08e70e44c57d54423c9e8532266d4be9312324bc9b92b23e19c518d31d654c23c6995a0d232c7310325624c6789b10624e1988f15a34c6b8db2fa4647585712739cb098ea0827648d1b2a24648991758455823c0d53473847b6a2897a25e15c174ba8baa092d33a514aa9792a283847b4238c41ce705d34c20ecc99e55c175433620e72ac9e99609b66421ccb276236559a10950cb2f50736a514164650951c5390cb1a649818d1328622c3f83d0626849e8870ca196cc94a1e423c3c9851444bc8381c89a32c3281d0621c5610ab2b4b5)))))))
(br 115
(br 106
(br 123
(k 8 23 0x4ec6594316e1766485309f25c5785d906106908994ec9094316e2b4a98a526247c948791123242f4bb28c2464887d1122744a8c9182514a38973444849309f22e558558659469989984da2e51c3b8bf1164dc8f9531562663f98e156a58575230d14a48b8a1a7622e46851a662829389386896e31d5309513a5152144c2d626d172ae23c3f8991963045b4bf2a2484484b71462bce311f176286918af99215e638489a22725149896e1464d9210b732c2dc265432aa344649314a43244892f544db)
(k 9 34 0x4691914e1f42b8a336c9889715a12c4895124e20c44c9b0d72261f42c8831d44e88990e1b65289f126262678919732966242182912e4a48791722611a6d95126259844cdb1322b45288d0db2265a45188d2a24d9550f22754308d22e56c1e94312e1cc4189f1a23889c96e1164fc2865443e8da6d9a50db6341e87914626c4658506129424c9f1a26486d9562269088c8b321e49c908b738c48c5e8459662549791310e17a2e9590b61162bc978e32dc464831131c60e44390f2964e42e89114e1e89fada2463985e8fe23e49cab12e342264aca661123889d8398939469187f0a6966a5a8624e4c48984b0fe27c519921564849189551c4e4a589f91621c4b8e31564988b92757cc11961411fc5e85513a5f49b96b1264ec468155411c44c5492b21e45b89b16546447c870ad4e42344643f0db50c148553124e4574ad0ba4c52308d0fe5f88b8db514224919392c62465e946122939210918a720e4a9272724cc7183f90e1265f85f92224e484a330422438d212664c49385e9462ce48a1e15a9483e9192cc117232c192a12aa186db5a1843c90730a1144ed7133229ca092914a6497622e11e2baa09191165e4b38cb0a545caa87928a34499a2622ea493118948432c558ad4a42dc51a1e22e5d82dc3a9568f8578ad3244bc4653909547c5d844d3967c4b8a1a925142a8792aa0c24e84aaba6242752926214a6492136c4cc03656a264e45d9661122444a8a328624c1dd2f304c7))
(br 100
(k 9 30 0x75933246949131a228cba8a1aba14328cdb0eb0a594694aa60494a4711292ec28c5bad61760bb36c57a52838458eb304264344b72ea3048b8b31b65498903a8aa15e2ec2a45e9d627e918c11861532f4a30a936c5731225ea88eaada4654d050cf72641f4a932c2cca287f20e30c5e89712f36c9895d1a22629194110715f305170a91453046d8974640b73ac678a72961743893f26630d531b6166609074b416e91916286304839332ec2a44986b2b25043f8bb1ee304cb05b9ee1c43acd117636c265170cf1b48387903ea8a0942646d06d4c4ca92d2a5291172de4fcaa89f1162ec918d116e41caf0bd15f41ca18a30a33442f4b71172469f8a19ee22697a6e3989f95a0972cc3f88d17e2944f88b85386132ca9830a461fca916e26625cad13128c83947093a462867b891a9625c83aba1ee32c930c11ac0fc9494115a25ceb1431d69b868875aa645c9b0b708aaa647ceb11626cc30d124621e6195e04b966308571162f45b8309360da4989f0d628c6194719e4dc75a2617a0e6978f717b32c4a4a30ba1ee248a3a8a30c28c8b08b2665f82ce11a4f5131aeb784b2fe28ca7a5e579b6478262918bf2263e8550e218c5087710624ccc91509e2b5173043c87b92725c3587f1362942b46245f527252549590a948c5347f2826583f98633c4cc6594b1165444689b29c45c2825299654cbb0cb27c49c598972265ac7b96e27e0fe7b9231162fca89b621e49ca338c2b48991512e1cc4f8a915b1367185492611356c8a8a9a322a4ae8e321e5184bc3e85d2521e4b1815aae30c9b23caf84b15d22c2a69797b18223c6895d09627c9fa4e23e12a49ca984b95a4f51311313650850a522a4b71192869988c8b391912f5f49997344cb489b8a5504aa9311190fe8f88aa5a6142dd5d1a216e9f85ba52758a18e32ec0af136478770ba30c5fa5e2ec28c5793f26245cbd0fa23244c9f93122e1e4a536cc7)
(br 94
(br 99
(k 8 29 0x19650c939211164644e5291435349b90f0ce47c44c54cdb23c7055d0b545c23c6d13e23e36cce86d2b620cab09f4cc1745286d2b4286568558db262524ae94624e464a1893ad6574989960ad1fc8c94a15ada8658961449105ba261d627d430eb47c3687b8ce49c419331222fc0926d91e11e87a8e12221e45ccb1d65d8a6823cdb196978ad1365f432d0f0658874bca50db45c2ea5b8ad0d42246595616e244a30a32eca914314326c8c98613653d1311e58cc29b62a655cb38cf2deb9897a8657c9b8519865a49f95d13d27e908be9133dc30d332b622c3381b5132b447cbb2622421b6949313ac2fa89a2a15f4bd0f0ad1868b81092912f5f52728425450c47cc317457c5310623c8782e9960ea8b88b24e226b58a90899d62acb70eb12cc1)
(br 85
(k 7 16 0x5353323e3045ad1911a2269c91513936c2d4b70a94c45248b8bb49c28d2114d1894f52915311f5749392151c2445a86595222e608d12a614a5688f9460ba938b715e27a5349c9510ba58c568a328e24ea98b744c1745a8c12969087b8b711222a569d697889854d2912144cae9d625ca489c9374548b87595e4cd07)
(k 9 29 0x8b8618ba2329189b29a242a186594a12359d3920e2b40d66195e16a294971172a42a44ed2111a47c9192722a50c9c9512e28984d861916a38938392a253ca490727a504a3897186ae84c92312e5b844c4ba5e11a919331425749d85fd392a4989492424f43dccb1161ee25e89a2e47c838772d26d89189da425342468ca724f46253112345443d492fa4cc3045cca31121825b8b509b1fc47d3119e246538759869785489b13b2ed1711307f2d44bc5b98248c1b69187f2a42a48b14b51c2cd2708b45c2a42a47f26c8f11929256cb694b20e4f49d8bb26647c9885ba4e2b54154c20c3a88911a33a1249730a16a8385a99620e32c5b9162bc0e4c6ab25784e46d48c2e84d96a2a611a9c946286a5883b0a15eaf850c5d25c36d4715349c0b25a96e4c81123296a4846d9856942d4bb09c9122ca2bc6da5e1e849cb55f44bc5510725e2469c81296e32c258bb07a174610991a40ca9c89c8e644c8384b11e5ec36d472fa4c4a90b39122da5a87d0c20d4c28972e25f4b485d3442bc28c978691d62ec65844d6d2a4db0991421243a9596949389c8992dc624565472d436c284eb12c2245a85a9322e85a9a20eb284b48bb11a54ca58839134e4658611553d06901f861094478a30a91f44c80d09204a2dd3d11a312e49590bb1558d0ba4fca3a9a15e2ec308a92b5290305232ec2bc731322dc93891a661eea092f15a2325345b9432a24c48f8234652ec5052714224e2b8918a9ac697897939344a58a69134cca307f1162ec574baa8618c4bc9b08b344838a11432343455130c26c5f89915e30c998979ee23ea883051f57c28d130732424bcb712f266838ad3ac53428d231a249c5a8899322b4534eb4a537)))
(br 148
(k 8 27 0x5b83e98e9088f0ea664458b330a1861b45389f1164fc6b87d1769c8450bb2342cccf0c72dc328d229c5794317e25e5f44e84e96ed6832b2a0d22289796628c1a9652a41451c43f12e4c4b2835146d88468b708d1c4d104683e98e1c49fa723c89396e1f4c28530ce234690b21b4538af1462a4478638ea33c2484e9a2448469072865f4678751862dc514a12b411434451921166469a504a4b43e83d0aa1d424872127344510ad0fa4b41e89081c4a90b40e8b30b24e87906a124288c49a2594cb028a5b8670f22ac679390b22b4978d21b43a94222c6892d17e32c5d16a15932c24c8b0a92dc2e94709325c16a9cb0a2ac2dceb0b72fe35cb393e20e38c6d0bf22e578a311713e67845ccf54c1d6599860cb0da1d68392f2861f4a90bf2cc1fc970a730c1fc7589195e5b85baa615e518a19ee17e4d8a136c9904fca98fa35c498bb10e28c9e85b95a548db35a1422e8491121542887511a3454d)
(br 82
(k 8 25 0x2ea22e15622e7b8a316e2eccb1d654c5787591730c3c88b99e27248cb8897266144ac917073184d10ad4fc25a54825ca946455c6127a4fc719312662668b89695a25e8798e24645c25d195f54d0a3a725d4b51392eacc81653d139464a89310991e4ba88993b2ce47c9191913227a8b93f2a446585063865a2e43c5d9525a4a593f2a22257104ba2647c9393f0ab32c9d91731a48caa9512e268897931186264244d119e2ec48c879962467194727625e9e98527ea684bc3f88d13650cad83d15e9ca0eb298e244838b715222e6898516a5545f89926638c5d93b2465f4989511334f49393f4dc24e5a92d2e2534569750950a331c5690727233c6584a9661225d93f1d625c4b431d750d21e8c20b5244311272321fc4d93d29a28c5697512a2dc1d03f96a36c6788aa08b893d1a249c1c52d0fe2344d9512322a49d04485b9a225e48ccb5d44dd0731a2741e80f5750d49f94b1764ed21)
(k 9 28 0x13319628c9c8c117650c758e314d2545b84c93f2865bc3983054d54c9d8e32cc13232d3f19e4f84c82d5412fa614678bf0d2654538a11768b8ba1c6a38548960cb534468c31122543c89109928435c6902d2fc5c4bb0ba6d86095d0ca18232ca92821b64e8a6afa49c54d6b096132a384c8c12fa2e84c9c6c4854865a5e186609150a9464be89796a38c9393159413a6d8a1a2e1ae5486d99622e60889a6e11e4dc5d8c11741822727192f2644ea7e9188b25e28265865a4e2349914127cb293920e1e4518568d220e5f8eb1760ba608658c14fc2594714336c32c578d728e12c6d8bb1172aca952415d27e07218cb304f0fc4b84f8fe51cc111716651c8a91f2d438852ca992345c5395d1d628c4e859a326185191616622cbf0cb26c4689792311a2d4b7060a2e13638cb328413a5b4c30e25049e917266534a18f719626c8c836a726d85a99e4c8bb5642dcd1026c759861365f8cf1821b6a184d865a825989791a1824bcc295d2beb2827c5985589e50c5f8cf564309391b68c859a4e1d62ccb70ab166a693216a448bb1a228830c54cc11222264e95113649c6b84b2cc3c88926e15e5342596b45c264cf2ca2846d8d11d4908c7))))))
(br 139
(br 109
(br 106
(k 8 29 0x29c3493a5b8970622443698915e1d4244594ba8c25285b8aa0b72744a4a51c45044ba3214a5585d8120912ec3392f2566242f8d710629c8c8af18e2584e86a11f2244e92f15e3b82249d32c50d6d17e28a1543888b17e2bc1225d93a4684644b9122525390315e1541b48d2f40242bcbd09217a2257d10e1c42f8bf1c62dc618a511a4d8528f22cc2bcb68ab2ea2dc4488d28a13a1c4bb2ca5345244497a2aa9089494a244d10aa94157c5156d29a1c43a80fa3231c558a694a14e2a8790c726c9499209b0a0a323088d31a46c1fc9d0aba828f84ea56282a18a1a525795d28a5fc99)
(br 131
(k 7 20 0x2965497b23e48c5243fa3655c2ecaca421571a497a5222a4ec978da16ea082a497a524e82a53d276524a19591124fca69650ae40ca09160ce618a0a8a0ae2825d9222ac5097a2f45d2825b8630892944a82f8ce0d454871047b120d4ce8512742ea5e8a55644a56111f5344a47914d0e21b4248792c22747514124450c53d2f20646c1cd2b2da6498e22a22a5489d2425246185d14e2dccd)
(br 101
(k 8 32 0x1522f65293b23cc8975232524bb9590ee998b29c61c68185dd332ac264750aa1324a49d1775a417d2522fd3310659481932a28454ae932c48a198616e4644d9495041892a4a29922746d15f16e6243a9432d229c4cc9d20621c498970ee8d838a4217450c490d11522748908f10629c449032521128d8bf16e27a9097a1522645e8c92061548d8490da274a28c322c13a4c8bd29a5f4125291332ac2a84e8c616c50d190a938c17aab96e13aa28a285b22c2a462469484f70bd0bd1a4a09222422dc2522f5610e2252a695214e24834b12242b48551411b43c8c49412740cc910ea638cd)
(k 9 35 0x2da14119e5794d1360c32bcc928a40c9912a13a508d10992448da5e2942bc296578fe11e4d92310e47c959131061ee5988d9a22526b84791606923c6892225e4e9451c6a184d88e29a17e4c88b192224488cf17631830c57a8663829c5d8a51fc468ab13650431c9d2ae122324448a125218629e5f94123e48c4f5292641fd550a4a5ea68324490f45cc9b155047b12b294d136a185e8979328a8a185bcbd1ae284638a51920843193123697aea578f757c0fe2fcc708d2ec55064864a365ecb29852422544e92313611e61889123344af1ee1a45589119e1325f8649763880664c82646d324af18e8c84bc3512926617a2352f0e647caa8e313a51446cab2642659d14525eb881e89b53459834976344584c708d0c72965ec558732621a52f3242f446c90b122b8c481989e93222ca497a28a309711661165f8999a225e639955d45b45f87d0c946c4e92106931c594bb32a3885f8c72624ec9091b29429a4b9214640be1924c95e31c5088b1764ec25ce313611e598579a2a1952069574a10b24c4aa98d22ac48770c65843388b0e25342f4af1151841843d04a1442682294a0c42941844589935621c6b8351f455c452ba4648a8c4a42514294952a4264284332241847505797a564d112929a1143a93b28a22cac824932618348451541549082fd3d2625e91528a468638f71764fc9d8a525e6649598512a454a295d2745d42742bd75264128452ba5a46383107a1a45d85528aa096e14e2ec4a45387712a1d4a681f57527a604c294d2365c4aa9450b2484b29121146196e2863685091a16e4bc670c91c45d4a512f2443c8a193218e2dd190ba96e2644888d28a1b45091611a688ba13a2e21814f4989923443292912f5942345d1122742dd4123ccd))))
(br 103
(k 8 31 0x5d9472ea634f72565a462d131614a45995d14f5ac5082ec8f2529e9151034c44bd212a69397f0bb41c5ed5728a26e52ca093153425d0f09b05da4e65894a9a2acab92f14e2bc244b30e21e42b4c914212732ca69451864c84698b15e8388195747d6d14b09940cd70c90c941c4490f3347184a5070959455ecb694129251ca796111656daf15655c988d50c61fc598ada063dc7191f0ce638252659323444f8a115a51cb50ab0ab4bc9d9450f75349b897ace38c6b86b90335490897a3e3351902ec4989b31c3b93f24e898b515d5342ecd117e26e4c45fa4655c59ccb14d25c41d3b05a9ee4c863a1e256598d704530a574cd13d38cb7)
(br 97
(k 9 33 0x28a908d529a48ca08672fe5d423d3d04f97f1aa484c7236cf98f0c75bc3b8bd2ce1369784bc9b4cc50c8b0b747c438bf16a2643542d48f1212fa2d44849e9124bcc109f134225712aa18c14e5d96e25e2dd290c11c4658791291825743c8610e2464878931162dc6a93216a304354b727416e6a8991363a84cc99176a08a188d96e4bc368611561ac5f96d2321e4c935c07a4a8b50c74845e89d1322fca50c10e62943c84d8ce55c568b32ce242ad89d1aa2b68f847a964ec3048b1071aab689e9192ec324cb0d51fc136afa360f219c608cb12652cb98b30c71fd2f0c119663c8f86591e4bcb694e25e25e3f97e81808f31cc90da3045285097a21c498ab13a29d072da103174890fe52c29499a322325a8cb10326440cbf21e4b84f8d713a60c9094321e28435d3d23427a5e8ad28a0c726cc596716a2748909d2349487f1473545549919648c31cc909ea061c46492b2324ec97945246608afa3e15d31c648950ee21d6f0c152c2ed4312f2dc5fa262ea266978baa9a4548d8b3256484949312aa4f45345a89d2362656d2ae0e2a18369422565b90f2bc234624d5196294354af0c12dc20d431033242752921e6880f2638cb1428388d1a24646094121e6688d84a90f15625cc12822b44e8cb08f2dc5284a91212e2dc9904792a1b44e88929221d6f0b71ac354790c744c44c154bb27c5bd212da0ad31d290ad1421fc538ab14327cb785d292594a088913a32ccd06a93e2dc3b8832ae1b45988b13a2648d09f09925c5b96a2fce3)
(br 106
(k 9 27 0x15d28a5242dd7512a1225694b24214a3c84493a12c26cbf28e1229185d8953245388183a90732caf0bd3125c46492928a27c40cbb14e2dcd110314e51cc10c718251c918951922eca58ad14a24431c3f89d17622c27b162fc4651f2ac46493933264232649664c44690f09913622c4e85d11a1e446cbf12217a5d84895617644846c5d21c658b58c11662744a88d4bc5542ed232ea27c5592f2622bc9494111a32cb709911b29c918cb32412148c8196b1925790f0ba21d4b35c1752422fcaa87529c4c84a8732cc9898212a468cb2da26c898ab0aa062568a50c224212c558bf11a464b59430e22944c9132da16eab9412743c89f0a713e24e5f9221363044f89d14a51c59a067182b46497625cc4947132584488c117a2bcba9570fe17626cbf156156af8af87e4bc12ccb09d2941c6304ab0c9294688bd13308f2bc9484c93a11e6095d2aab08658bf0fc244872d61829084e93e2422c24897613b4cd2f49c4cc6591f2566384e8418e32944a4c91321fc21c6495a15e608639362f438c578bd0af23c2391f0be2b43fa4651d4309597531c9393b2ca55429d451a225c515210fe2824e8648952bc2ac2544b9651124aca6976608255232427185d9431c6235312dcf7)
(br 100
(k 9 27 0x9b27a254ab13340d070f246c3194311b1454bc5698928227c2a4ab0ea6588709e93625426c81a2612e4c9061964f4c106089495240ca08a71562bd0728a2b4930ab1152625699a0ae31cb308aa0618eaa94527a52c9992319a4a4265132765f80f29898e938a294d2464ec499371668c8558639522bc9d91b1322543b88719a3043f92317e5b8548cd12a1a48a8831134f48f11623487853c6247346c2d89f10740c24e8d9060e61dc4186928227ccb10f206498659161961d88da6e07f1ccb70ba1962dc4906595e46cab05ba366680ae9885fa4e4bc99a362369b98206b32c43c930ba27c3f8950cb48c608cd11a4782e8b311e2ac8198e6b84acc49372822548f93b24618e818bf04f98e9996d41ca295311a43cbb14318e20c3c88d13619a4f89522612e13627cc709f05b104bb0a197627c7f2dc25c9914d22c528ab21e29c5f8b894d1712c2534a295222c81847aea0d26398315a099624bf14d31266a3613d2fc8986d14e2dc2fd030aa1743a8ad2b221ca0996050d8915c9ba7a1328c89ba9a18e899690a91a4b88a9a8a19a2a53106d15a2544c97e609c61550a74f4b88952b2514c114a2645651905e8c73054d2525b42cc438a198e2bc978ab2325695f0bb49c2cc8d282276176a292b13f55c9384795748c2ae958fe1432ec6089912e1764ec55952718a18cd1522bc8d0a29669789e92343cb715716e49cbf0571570fa2649995f2b236847a5e4a4154bd8b6063264490549c626649a1e12e5b8bf94d464294579295042a48b10f2ec1529795a0ee5054532cf7)
(br 70
(k 6 25 0x48d232362bc7b8991161b45f97a4bc2dcb32764ac4cc970bd44c46c9895912e2ac9793740c3c86b9221526685d0e2274534ad0a938c688a5)
(br 94
(k 9 30 0x570a127a4bca194d112564c70fe19652a06196538819164a4225133043393127e13e6589510e1821c889ad61429488391e18e5283326c20caf11308f0751828396112229c948af26c3291915a498d10b526428e9088725e4643296729644c9d88b0c713e528af2a41120d64b87518212c8d98e53c458830ee1063f88715e59c8f88f2765b84fa4615a4bc62c40c7f23e51cad881a6629c8c83316e2ecb592b27d370c115a1845384399624c579231cc13644cc70cb49c948b509e4c441ca90a923c458639132dc44cbb10747c32d190c12bcab0910cb2a4bf08f2cc878b38878338a99212ec8324621d1b17e0aea589311b2da50caf8bf2c247c8392327e18293a062069b83f857126bb8478b724624cab09ea364c8608a696e59851c8326258c5952308750c5b8692d21525d8c48c715250855aee24c5994d4a45f4a693e0608b517494aa650c558a928e0fe3592713e48c2ec952322fd3312316e2ed410b715e2cd2f0c72861222e84896a13c31c5a89616a5b85497611290890a46659ae10f48c9092927a16614e5d89b18e5b94b1434ec4a52b0bb5045349d91f252559330c7156818a18ae0d61845ba5e13631c81aae1364c84a4b50da1cc458c71761545f49398224431c4795225e28663abe11e4849492628624c12cc74644bc3e99f1135bc5997f08f53caf9562662dd0f32c1a43b87f2fcf7)
(k 8 36 0x16ca51ee20c498ab23651497895a0e06c8a82915a638331322d4a90a92243dd590b55041526394508b0cd990a293218e52b0a1122880a55846928a2d497a522b5210f75740f4950349ee5049797e1960c4108552422e8448ea0692d6294569854a4548e31665d4a695d066254b28ab25645410942252274248af28a27ca18510aa2fc4a9410ba1525a9ae0d26684acf722a2bc9788b24e41c8d98211928a30498869116b294113e2bca992f20e46c264978f75343048a8ea2845d8c71ae1546688a12129463a1e27a4a4d1))))))))
(br 145
(br 109
(br 131
(k 7 24 0x6844888d4e4524a911b264bd0e61a66187514d344594a50bb14ac484c86932a5f55517e1422864ecab9611a25345d92f0aa5e8a55641a6aca422766a8a493a0a318d17a58ca98fe9c8bf34a30ca39bd0da53c4e8a193946c176a1a422f69d9574a427c484bb13a4bcab869986968549961764a433cb733419a948ae95313e5191b1aa234c90cf97628c4c8a193a1765285196e55d41)
(k 9 36 0xfe25e23c9f8cd3122fc619ae2444e8ababe1aea38d546c4e44687730a5546ba720fea4ada4849492d26250446c4886d192294559212b250443a322cea589fb062264fd470d529a998a0a5623629c6594d10e1dc948ab25635ca3abe29a52ca314727e08d5f494a6657c439832de29cc2a9e578478bf5ec07f654af29e234a994b10e5bca3a8615e51c9f09fa5e1752ae2529091511a548c346c1968d8920c23a83f946154504cd08d29cbd8d50af2746885b2dc2dc4e91615e1aa30c6117e27c468771222a45595347c67835c23c5ba422443b8a70ce29464a3633c2d9330d55dc46d6f11b57cbd8a30b747cbb15708d2fc679360318bb2fca39aa22c2b8cd14220cab8a918b27c5388f9562dabe8af99621c2fccf0bf2ae47c67a7e11e355530bb2ae19653c909192bc51a3626c27e2f51b0658632bc5195d186484d513f1cc1aa51a3e2a64d86aaf6272a385493955c57c9d19a6ba060bf32423c5f9471369791f0af17e5597d1422dc2dc4388323e26c5097a1712dd2907f27c35ca70c916546c978648b620c4d89f14e2353f0bf14946c7905b9ae4ac898791922ad5312f0992dc9d08d96e16e9489d22446c648bd22c47c4a4b391e6182648d97e4884bcbf23e6885e95311a5d9d60b3a7251c59d032668f8b72924aca7875a865f4a99612366986588d2725d4c494d1423544d8cd28619e5b9c611e23e6994715e6242f4d12564c428d7313915e344730a311e6784c95611e28e578a70aa5749895531227c599ae27233c8f9761432ec710a3274534cd0bb0e60bb50d212ae1a67589b0479a21cc3f97d256584af0d128c2f54103f9a63ac519731532543a8a511a4c85e897a3e558b399e049234cd13a5b85188f15d2dea185095622c2a52917657cc90b738c55c998910d128c4d8cf9a61a6c487911a1161fc3c8831c627c52a8e17a2a8a1941324245310b727457521354f7))
(br 106
(br 123
(k 9 27 0x1561d4a68932ae5ec3f8cf1320a4a3a0626c0f4d30d30ab244b98bf1ae2245d97a17e9f82f4bb17e1c4ae8aa13255c528af50c1f9562ce498678fa29c9795714627462cb394b14e2ecc10cf1e434c5d8c61812f41556715d2ec9f0af1561225d94b1466b89daf218251cabaaa1162ed430bd13e9f8e314327633d2b5242ec5196d05f9221366b83aada819552ba1a44482fc633047185d88f09559c4f9532ba43c538a32aa6986987d17a9582ecaea060a4a38552aa5b4569591e41465e8af0af2ecaa8ad50c2b25d94719e504ab8ad11a2fd3f4e41fc49cc10aa2b4348a515e274309550e25b8156819466485f83f28633c448b7182254a383d0aa14a2884aaba266594bd29227433d7d0c1146ca84cd391225b54d192688698ad1922943c8af13a0c959455d594ac9f9554a40d7574249570da1543f8751c62fc5b92b2745e97507d34c575a1060aba1b43f8bb35a2ac579852fa524ac9550e408e5e8bf0e21cc718832aa24c690c2234948a50f22b5210a4a565542453929a57531)
(k 9 30 0x304265075751317e2bc98833d6712a2dca49314acab88c8f24cc27d3f15625549286574c687f2ae2944989f14e2dc6494d1862f4a992b1962ecb301fcc687926269aba4ad1f09134424c345072a68d8958b728c5252f12b0ae83d0aa2fcd304caba6949115a534528b331238c368b695e0b733d3f4e464859aaa18d34cc11a227483a1e24e41cae8ab0892ecd70e327e2bcaa97d17a43c3492f09541c574d707190713651d5d31a2bc9590f2626143497d6240e3574878ab2621a4aa9823886111a2b45292919e1e465a422763049392b12252c9f86999617451848ada12249c51a5e1ae448959472ae4bc2fc57a4e2eccf08398668833e5f9a62946589d26617e4d957057a4e15a6794d29647ca30d35642e8264cf4bc5ecc3051a4e648679270912bc27cd30cb274ba8c35b42ea4f8d3225410af996132678932da12728cbd0cb22cac8ab0472cc9594726e2aa618939a219e5283a93614a2b4bb05d9ae4a86b8d147c35c2eccf22449cc108f8f26c447cbf34d3905f8d726424c6b8d31842647528e1a6a689f0bf3044ccbb2da274564699120aa1845f8b98c328e6b45d8a517e3c99e8c8938d31ae5d4978af48503))
(br 103
(k 8 31 0x54c2065e92928c4f8a516a29aa48710f217a44c4d91209b3dca795b2de47c6191305b54cab8a994619416d291392ac991492bc4a4d721e27271821c5695e24e9da7e0bd2bcc9018992668698cd2dc16e34c9895f19a28d390ae8bd4e53715a47c879030ca95834c5e90317e47c8784c8d217a4887d1121d4468a54e449c5e9611a630ca486529e47c5590f28c668c922c9085188d15e5bc9b89115668815ab595659c538d71a210328c6493f2de30c5996723c52d0f23e4dc89a5e08f08f2b4bd0a1294294570ca1ee948a69154dc649212ec1167182cc992ac5d8d725226c5b91321e658132a095f2ae5e93b28e27c4e4a14ad292fa5d49b94d051942ae847a922941944796a1c4194790468b74a4ae8ae1165592d0892b290834cbd2442bc5d99224e3245b4bd0ea1e42ec8d12230cd10a51923989099a2825844c85595a2ba3989394a3342aca10bd4846492d40d07)
(k 9 37 0x14632c988733164bc11a7b97e26e8f851aa61eeb7868a521965ed2b05d9ee28c958732ae2fc4d9372dc41d1b27e2ba2fc7b88d25e13e4789ba063444b45194d4a44bd2b1190bb23c4d8d1236a9823c94a7e659d62a616e9492f14616e478a72362bc23cbb2cc4ac8f8b681764784790e47cbd2824acd319a15e9792d41c234c90d309957c40cbd0fe324b393e20c4bca704795e29ceb08f8fe5283248d8bd40c45869ada2744f97e10734c8a92d15e27440c978eb2f4609a25ed032ca624a491525a504b69791075545287f2e656c8d92b13a14a458a72623244a8d126c2bc0af9329c8a72b25848d8bd4dc46d5728e81a3217e05eab22fc578713125b4a493340d0725a5552108388f0f2699490fe4ac4e8cd29648497a8612f40c478eb32c4dc698992dc41c6892110e29c3f9570eb4dc4f8cb08b46ca586897e5c52912f2ccc313127e624a08cd1a641c5a8bb14618221c18d4d13122a4cca314d4b454c9313727c4e5070bd50446ccb40c2d54909b97627c8d92f0f2328a0afa23659883a421929484c4a091524e20c668c314626cc9166484b713a196559ae1923440c135ca1a9228cac96f1393acce8ad14932c988f72f4aa841c6b89b1525e8eb29660cbe9591ee2bc6692d2c22cd4d0c32941ae479ab32a9f84693f1d6554529652b24e45e8d32fa5b861a5608f3052113a8785185b90f11e554ba91516658ca587598247d530eb5bc3dd2b24e4e497887a0e2fcbe82bc618bb3249f93920e9b832553256558652ba4845746892b13e1fc15cb71322fc879a611e2fc839390fe4845a8b729430ccb13a8987b89f05fa3613e659430bb3dca692b18243d3f10f21c6183dca18c31363ac3dcb72ae0da4f87911664895a1e34c9caa62bc2fc93a9e27e2fd4712716e30d3712b2ac2654924271891))))
(br 148
(br 109
(br 131
(k 8 30 0x14311227c4d82fc7f07130c1849b1062ac484bb29429c52b121e40fa5d8a515629ca109b13a2847314f2c6564aa82a97a504cc9531636141d47311617aa68a50bd1841c5b12c212e6a85d9a25b8758cb1922fc6797b0c21b43ac3691626c990b712e1fc27a50c57604558bb1a209950c9f28c704449552fa6b43c92b0da1860f4a9a7a4b490873282614265451a2698618bf136134188650ea18e368c695f165284c294115f534bd0a50ca5d82c86d1c42f4550a53443ca720a11a4cd09906d2ce5e9430973242a8790e62fc34cbb19ab683495313d3243fabe21c9d8a111226cbd07a054de8cd0fa2745cc2d34a674c085ea9a16757ca514d5e42dc570bf65454d8512f5f425e4ca8a0a531ca3834ace4846b8d329a344668cb17651464aaa05d91e21c4ca861e43e87311634c9da5a18e2a6bf88328a654658ab17e2ec9f97d25a25c9f02691b54c25d2f28ca9)
(br 123
(k 8 27 0x2a61a6b2945262132a3895a961892ca95a8616e9f84e45b8c914ab99652626a86aac253434d5525a17f14a6a8a70d634c4d8cd1422a55f0d51964789589927c1a69592d2c2554aba760ae2ca05f625532dc59c959ab4e4cd84503f05f2dc4c8c93541aca98a327c2cd4b0a916e2aca591e112284550b74c51f13914617a4494d19e2ec658b714a5141e85519a0d52246593a16669a822a4a511e52c3c8b325a514b68d707d5f42dcd10478e24ccaf0d727c344510211d42494d0ba28a6a82c8659520fca39530da4c8548791a224ccd09933c12d2a4a697d23c54d5f1aa1741fc75092334638553242665784798e26ca585799e2cc6694209214223c7f054ada4489e9962dade84e5a531c3a86588f0f41d4d506d12b25c7d08f5345b4552f44ac9e9571415b4a689f0aa4b462539266484bd89d28d2f)
(k 9 31 0x354af88713e1420832a44782848318455844a5e08ec398e5b8548a534431c2ad3933c2ac4e96f15245847c5089d2da5fcb0a9e50cbb09c96e668448619421743286d16619c388d12c23343c9a6152284c915711618c5b87f26427a5b9551562cc339452de5b46794d152614af8d31762425792e2762ec908b72fc6249c84e5650ba1aa448c30ce1c43e84794a534a284793a3351f17e3442f4c915f4fc14557c43a3e06947ca92a622cd289d12e4c85e89915255ca308f1471392bc668bb27e1462242b9525ccc705191234cd51322cd4305490e3242885d15e2fc2964797a1d42f4649a531a28c4e932334619ae27e17e2be514972a42a8630ae51ca68d715f31c1a4cd1aa9781c45541e8fa29ca909228c594bd11213d695390bb092618595892725858d0bd154288448ba0c23a85195327e55c99054a3e698619a215e34c389851ae21c288990ba51c638a927e1d54d0a72720d4248a329a1746899a13aa28698c7354b746c354a695517a27e44d6d08f4846685494e27c5d98508f35c57d532f628c23cd3256998638548615c42bd2b2d2344c29211aa54c458cd26634c9b0a088944ca29394bc4587315f54c4ad3f2e65b87912f3244bc930b727c99864a3e0712dc6710611e538b312f30c5d88d9a21162365b97e04eae22e25f84b27e17a95a5e47c44c8714e27c47cc32a64c81c51f28c11b50c692a65b454c453363245189f28216e9794b2be4cc4d9ae1322dcd33ac2a45293b25a52c9589d2824c44ecaf8a28b7326a794d28252caa9575fc286bfa7e1672ae1557326652c31d4510e274969550b735c46cd51865b44d94113ed5844c6387f4bc908d127e1a844ca69522645796b2f64ec9695529657c9085551b2424ad431865044da7a27eb48a311b11b1ae4cc4fac2164908a30a21fc6884906a26ca685d33467996033c6951c529432dc4d8c917e52c5d93b2663544c8a1a7e28ce3)))
(br 103
(k 8 32 0x2ce0508bd4ac23d4f2762fcf725a56ca395f4e444d272c22266883dcbd4dc34c514d1534618af996484ab85b8cb4bc325132f45b8bf1865ac2f48914e18e578731852941c4b519a0fa5d93b0c30a32ecd11132ac44c7909b12149c44ca311a242668af2ae4f8638bd22c09f59cd10d220c3c8ad13622cad99609c8aa5e86d15a1844f8710c751434d6d0892d4224a51391e457c7d0618ab15e9c9a217ad88a29aa334344c94ac22c2f4b51561a65189f1634ec969570fa0da5788f0c949c39932838a9967256a593116d25e4b4b49411923449094517652ca692718632c6a9312b64ecb30a2a5e32cc49650d3584668659922daab92d26eb884f8d30cd22c505531923549d8d124e276b58b3153534979572968f82b4c738c16a7b94b12e57c938bb15e9f8d7)
(k 9 29 0x2744691b09d1271964bcf728e46c578a283929a8986596e6883083d2f45686593215e618226c697a69851499114594310d118e2a87b8638698b68d344cbd1475144c8a30962564b9122fc578d113a18eaa93f1b432cd718517e3c8959c618e4bc2844aca90e32b43a88d1325b863a7e34446ca72962fcaf93b08396e12f41c9f32c38c9389911a57c978d117a4388b11b2bc38ccd23e17627c5acc1a5a5045e96f54d132562c697863a7e27e2b49592f51424c5dada57c22c9d95326e57c9f8cd55c4bd270da2563f85b97e51ca5865a662564dcb6895a864fc9989324e719ee25e2a68394b29a46c938bf1c65582b4c71961fc4d89911a5c4c3083a7e6b8839531424dca389912e2bc18e548974bc2fd1b1462ac6189f8b2a0e4f425e3e85d11a155612dc46c46d2f5c42c25ea2627e4591f16515e31cc28a296e132b693d4ac32c11ab0a5e26c3e95308d27e8392b07a0425e85d08d1548d8750926884cd8d32e51cac94b2825b43452f09b4b48fa9a7599216117e2b4938b727e0ae18c2a4cb14625e44c9594517e20cb711325e3385bb0a256559ee23e9d897a3630c3aca99ae354c91a65985d8a29ee32d21)))
(br 151
(br 109
(br 141
(k 8 34 0x1f45f9331461841f4732a4598771120743c83d0c71fc1889511a19631d192a21752fa989515c4228b898627ac6921294264a70ea0d25089c8c718611e4cc358a7226226b995e0662e630c9eace1243b8b72fc2bd4b1660bba7252ca6aca122c69712fa1543693324232d19119152518548af96e28ceb1890925344baa21460fe638a9284332b28a3142224535711191a416e9c93248475a3e5e84645b53316e234a597a1e43881ccbd32ca99510ea2a6638eb14630cd70b88b71965e9452da2fc759a20bf3ac4c4af0af5348183a98e58423d3d1320a929c6b94b514c913a14718e9c8a72962cc24cbf1ae25c4e85255f40c6895119215e988488e21125b945276484d5035d4d2344993b16e4842889d0d232ccd)
(k 9 28 0x18b0ab17e4c4b98c92a65249e94129a1468f847d670ea1e44d8491423346496314e5ccc71211462bc6694d1926589e8c92921c4a094d1422957d0a097d2e227c5094f2925346791e2ac9940c264a5ade4ac5b8454a316e0b74e4a09430f253cb18a114a63868ac22fa54949026c495652113d33431d4d41c31c57854a06524b79611364852d0c95142649e9452c21a428a4f4eb2621e4a897e4b45b8a52421d46594918e334688a927431cc69612a24e4b6857cc7146544910af534539470aa514be9491452744b8631364ac988b735423c63a3214619296933276504a188d34e2cc4c8a8ae22f6b78a196e2a252d2b0c72a2a981525597a17d28cc714332c2f84c8921524b44c96e09e3a8559922de18e54895184524a99cb1d616654d2b08e3984e4a094d2f4324496241d61fa96335190b71192f455153296334a6943256a38244358ab23c518eb2664ac9715308fae254c8f0bd0841fd3f17133c468bf96328628d410ab1526382acc911e25c491222657d2861b49f9992e22542f8490ea1c56105597a5b89f8991521c46305599254d590c91e42862491f0c254c578a91594e4ce9710ea1c44c8911465b4890ca11e234cd0a3345150c95145045b93a09711e292be8d11612a48caea4b4b887113a234a2a4224231ca49452962649889d12251c4b97d354f70998ac9aa2443094d0bd544468b3ae615c2e21929f91e224a695150459cb9aae2669e8b7a5a1aa4f48a8890f228468afa28e11265956578548ab2dc16e4b42657d1422a4688752bc6a93a1922a46589d33427d5313351425c3699e0b72a50714d0a918c294af08a174618488a229a6582cebdae65bc8a87d0b625ca1919122324224a92f45f85b8bd11232cab069142654968cf20e27cb98bf156274a08670e2b682d8ab0f22fc649aa2fa186bd9431d4c70970e60fc6390708f2fc2fcb70aa2e2a38a997a18ebe8d13ad13))
(k 9 37 0x51d27286484c7524529511925643882acc727e52c9d89d5042cd4507d29c3044844894927e4acbc8c913a31c5694532cf70f71965b883849c5b1565e4b898726e184ac8558e65bcc716e89828a81a262bd4d11326e1ee65951166304958a72b22dd390cb2964ec8d9271662dcbf2621710da6b414a5a8bf57d032b61272acc727e2dca6816e52a0e23cd11272b630cd529220624cbd1030819514547f52c2843445a94a9084dd132da514a88bf156504af92d2b61ccbc94b24e52490936296598a882ccd51a23249e97d49cb893125a5bc8a94929656c4b52128a28a9589316e26ccb05e96a30c909451663553b0245611922650328a24e325150cb57c6393713624e294ac9470e654c498c72f26a881a762565b9ee22a6699e12232c4ca3207108195e6aaa24ec99913122274608cd0b731c599431ee4651f068979146595192be17a4d8734e45e56b2ae18ea39712fa6784d9865449894b24252427267921262524568bd1924f45a9964dca68b88d14b49d9431435144789d19a30433c33cd113e334f70c72fc9991b43c1263545989726e264a195f13629d0324e51c8782f4568a126e6795e12c528cd08f1862546893732441cb70d113226c5e8972923549090f27e2bcbf0bf4cc3251b28a2748d046c618a343cd510f31c3594113e2ac659490d54842f46787128e2344a89f2a67b91f35c548eb))
(k 8 28 0x4c90346d650324eb594a994547ca18c30a728d1b14654c4892d24244c99897206514b0976564be89d13950428d4d08d2826685d9c617e4f85b99e11b2fd5711f4ac47c5f4534bea9e454619652fe0be5b8468a947c9f864abe1525f863491152534aa97d2942f5490995151b13a2565155928228696a0e20e534a093319e658a688f9132865043c94d0e28394f2d21b4458839222fca5853a6625c2ed4914927e318a1a6216547ca787911625ca6a3223e908992ae51cd50898b4a364b499a9a21c5381dd1b2966a84c97e0ce22c498eb2a633cbd1135048189725669850c5e89d2aa3442ac4e96e1aa51879139294508990a09aa6485b99a2a51f2ae5f457c52a4223e9892d12140c454e32c24ccf7)))))))),
(br 106
(br 123
(br 148
(k 9 34 0x7f2bc5195124e25c3392b14e2dc12e3697a26c07e5296d1d64148907d12e3a89f09696327e4e9830220942285d0611d4a8818c9d29a51c4395125abd94f062194909762da1063ac9d1541365d94b0da0ce1f44d8310da468a707d2dc3fa8a16e17e2f45d8c249c3f85d1361b43d09b11a2942486511221c9787f0a50ea4143195e1b45b8a25d93b26e45c9195328e52c998a52be39c6792711e21cc392f28a1fc8584f2ae5444488d0da1945f8b71c428e4b93913e1645f87503a9b67583ec8d2ec28c9302529425d2f07a2bcb908597621c3a89b1124cc5185295e29c368b70fe1cc0f53931c27251c2894d2dc5383890622c2e43d1363ac228368831266389f0672ec23c0f4c70831164f87f14e4e8a38519212ec3f8ca0b751d2f06d0c70da4686529a26d310b728e1b61fc7118e4c44689d07a5286399625636c970498bb1c447c8714a32c27cb72bc14c1e83683d2dc328cb0fe8295204a2bc20cc726242c82820c6d0931c48f2a222c59ca685b13e55cb70db25c0db23c6d28c2344b883116294a708732c2345d1761965f83f8625142a8bc9720e21e8750fa124c9)
(br 100
(k 8 27 0x4d0a23689391a1223a87d0a92545f8a51761651d426b4a24e1e97d29a152ae8528af1242fc5504b8bb54446a8a2a2c6850d2328e4bca28a6a76154be85152343ce088f92f15e18d5106d13429d2b049952255050f215e31c3e8ea172c69990e41341342342694515e555891165b493a4611ada85389792654ca18632da2dc0e42e9450da31a1348d0af5341748b0920da124b70a5145235944bc8faa203948c550db17e2dc4992f51c24e978fe14e2468f92f43c39c3193b16e534468951d4262b2a5615f4bcb69475c42ca36879565392e2554bc9432a2369810a9614b68b928e1e4a687d14a15524446b4a0f41b6b2aea154a297d32a414858c216748c3192b26e4cc3a9952e257c9388110e42d130b883695247d7917942c1b44396e09ada8292ba4c4408550e249c654b94b41d517)
(br 196
(k 9 31 0x234930db28d1f09a0e49da7226c7d88100ba725b89cad658427d072f62729588399e91873a9e2464ac4d8e752c36e91aa62ca8b8c696d2aa8284693a246594b097923e36c7590318e25c2ec25cdb22e2ba5f8c719640d3b11f5c4274e70269532ca9198117a5c5390b1872a6a861fc4acaa9851b6256b294d0fe53c8f8ea17636c664959850fe54d6549c4e4528af25628ca9aa215d50cb69810ea564ba90721e534b894f2c26d4aa95124e2754721627636cd5812a8e22ebf95b08228e53c7d93b2a627648d17594272b2a3e19d45cd2a5624e2466d8aba2e42c4096350c2ae5549d6042dc8594b1524e4a191f5c428624d651430950509b1021e84e94316e3054502513a5144d167276654a390f2e242c679055e42dc5529a5f445c858fb1d61526d8b2ace55ca59392aaba8aa9452ea32c3697d0922945b8af1cea8a6222e1432725d855d4d2dc2dd671672bc4e4cf24e1d426c758bb1466edb509f675231454ac85a262c209628c579992c62f42697f11aa18a1a3e53ca99751454c40cf274bb49cbe8bc8a90ea82891a566d42563caa228a50d1748440c539390bf32c2fc9d9463ac4b8870ea08342c9089727223426c9f09e21c5385d2ec42ca3a4e246a685d92727257863846a465485d98336c11e234a90e2514738810ea5b8b28db2fa52cc285534a1b45955d206294a297221632c8189f34a0f46d8bb122514a68392f439c98aa20a909aa194d09154498a0a10519e9184fa762b28594f14e56ca29514ad25)
(br 184
(k 9 30 0x17a1fc4789d14a21ca495f2aa2449c9964b416e8792b13e2f52f29a2868f88f89d12218147ca336c6086d9262fc4ec5452b2ec43c830b725653482949106a9860cb70b72629588b0aa18c5e8e7122274398eb19e32c39cc717650c968832927d832c67a5e2fcaa9530a3415030db25ea38a98a923e1fc758af1268982593917620a9589593e20c4bd032263ecaa9360cb4bd6d051c6da869692b0fb5b44985852d4ec829852fa12d275372ea6d4c688d2ca18e2452f0815243462ed3130443c4b52b5641824384693639c658cf2c611a538a197e1122a4b709d4c52508712623c738989252a643cb72262fc318cf0ba36c40ade0a72ba9292b2de44c5b8ea24aa88195250eaa685d8bf11a544a694916eaa8758a712528c8795322624c4a92f2f50b08fa8a16e2e64e9474b45156515550c5d436c8d165294514bb13e3acb99532fa9882753b1d65bca58a1a1658c81913292b089898d53436ca188199697885b6a1654c4a596b2c26d40a4af31a47c2c94d1d517)
(br 168
(k 6 15 0x13128cbd29221e4152514a2924887397228abe848a9a24a4592109b0db2dd4702a9724c45e99528e8588592727251cca97e0f25d8af)
(br 172
(k 8 30 0x134a190626c478670ee102af88b10e33c6d0ba1542047d036aca5142a9550fa3c83ea9a1fc635050bd943136b294523471421c214bc4849295515e57c5917b6d42a42a49289a1e4da94d25a1f4aaa16272b681065b89718e21ca490519e19c6d1212345f89683d2ec2e8550a7514b287d5e407e23cc72941651b4a914a3885944189da7222c9313e2940f4b70e211416e5492525a5144d29a072828cf0ba1545e84a05496e22c2d8da0da4188113e1743e8550712ec1469189b0472ec438c70ca08e9790513b16cc10c12924b8928329528585e8c710e3c8638daa722ec8d18d0834b4a52242246087915e414858ea1ce44c4d8752062ec176a188d1834ec5288108d2fcab953050c57b065d92f12c73a4621c1365d99e32c31d2b04793727e5d94b266294408a714320c8785da5a21eaa9472ae858a48aaa1651d6d13b12360c5390b13639c3f92f36c9d)
(k 9 25 0x644a559450c9f1312ba42ca384f0a5195a50af21c2564e86d2342944e9230921b4a7048d392965149d89f28e6bc53925594b709d2242bab28b725a294b90614849892325e4e86508329c4aca509211a3684faea17e928aa912179254b715d2e41b4a4a5aca89c81c93a60807a1caf2294608752fa604d89b528a6354d079172828448b2826906c18790da14a2c97d04f2342344a94e41430421cb719c60cbb02314a19cd793111a4e8ae9392929584e81cc3f0a71348d20a4f83f90f18e40c3689515e23c608cb176329520fa26c6d87f12a22c414af36a5e8328a6a5a234d787509e2248292b2aa38829c9d1824b49c8bd1541f42cab08a523c4f85933a24e7d8939b52dc17ea496350c51d130eb14644d7923e12351c4949d18ec084cd0b0fa234a19791f68785c9434ac17e518b725631c8791f14a584a68c15542caaa85fa1e4bc5b863a2e13a3a85ba5618e82841a9a6542f25198216e4b94713e24643c5952b1160f4aa89113a7d8519b618e75a6213b21649c8baaa31ca38eb15543c95a5a4096d)))))))
(br 93
(br 109
(k 8 27 0xa18939432ceaf8930c62342bc469660912345997910e286499291292e4bf11b10349c59aa215e958a38ab24e9188b8b311e30c9188ba665385388d3ac17ed185328617e8b92d0fa30c3991312614e50c87111246478968a729a54c7592324a4192b42c21ca308d11e5488b8aa94e20c4783a8aa5e4a896e0af0bf51c4487744c9f0951fd5f0e6274254a90aa13e2d8711460feaa85490e4b4b98939660912bc759392ba5142aaa224ea184850323c44d3b1271562a4a70a948c09d57c9f15240c8d94324e4684c51142c2bca1a2e0b6514cc92b07a2ac3992113e2345184695211a2a8712dc1fc5585d11a1cc248510e22e42780894e1143c8b313e5fa3e24611a9d9950c25f4a68a2a7e2869684e93f1722f4c18b74943a82354531e4485b9f2286b28c90715b423e9daa21fc9385484f8e249c545210a92e4a284f8fe1741c43f94315458c491922dc5ea520a21fc93a9217a1432752944507)
(br 117
(k 8 24 0x24647c2550b10b15e4388f91729c8893303b8888e28f90b14e28c2b88731e56d5911728e4b842d5913a29a59d1f11f6444885d30656cc712d41c4955113aac89324651c4b8af2a242c5389b322184388a91121745c87d2a645d2904ad5f152aa85557b4a45557d087a22a18949796244a883aba28e918a1a5a136928468af2a64ec9993f30a584a19375452104aa8626c8b92305142c489711920c12555917213e244a90ba1e84688898e26c4b55f10e4ac4a49326e25a5792323e18ea192511754c4dc55a1643d13)
(k 9 27 0xaca161748d92621c9086326e49ca795b23e2344f883a2e638968cb3243e4ab18654ca388b8a388f1792ca10459a3e22e5f8a3a4e11a45d071474e49b84984b09d49c5985d0fe324518a92f2a78999072722fca79176d44ac45d1f11f24e51913224c711716b21c8395b32c30caf40c42c548a3186484a396e29217e28c929964149091f18656ca39391822e511031a162dc4f8c311a44ca992127251431d5b10e51c8fa1e12a4848d945146414818bf14e26c8b8ab11a50c5b91323e51d2308709d1591f43288f09e2243f8b741c27cbd0ba28c8288d18651c648b94a42d6c48c92b23e49594d2524844b8af13e2ac5b84889d41ca994723e2345caa220e24656c8f8712a2495590a3174b8891a0a1222585990e26e49c9f89144c44d450fe13aa38899262460fe4f84b12625c578b310e29a829722921e49493127e26cad9470fe4e482a2225a4452109b11a63423ca307f2b693851a6251c498af2b215e8f83d28a2cc4b9212f42d685a2e2165b8ad94726e4fc989252a214c90892a0a514275590a8a4e3187c8fe5c43891722210e246468bd42c28cb743c5c4484939792a2c48939f2242388938fe2468584e4911654945787d2424b45d09d31218e9d94720e4844b90515e1fd5912d2168ba06678af89d13947c564a193948c5653712364463891a1616e42d8312e1234cc969793062cc4d87f13a5444b971146a487c8a346c15d47d5912e5544e8b920e8889ba620aa2a44b96928a28a6382507a4b45c8b393a17499a5210b59c9f94311e25c4f87924641cc894928e93832c8720e5249993122248ccf11f14d1693e54726e23e9395d18942c42d3f129152a284192750c24e94a361069189991f29a1dc9fabe13723e9489544428d0f44c19e9985ba4629a2cc2a86517a8f90b25608d5852915f46c4a444a4e2a454543414fb)))
(br 103
(k 8 27 0x6191f1f621c18e85966166a88598fb4e44accb059a06938488e222242c750af956a3841a2e24e5b4859ce13a49c9f08d24e838ae92743c31c970cb24e6244b88326e47ca68f910f1f220d5110351c49d071514a48291712739c2cd2312322c1c4238832529595e1663ec51d072dc2ba519221dc8295922e1cc529211066388598624c43cb329648c838871ce5445b8cb29c44c8f90b2fc40c5994725227c8387718642c1648f0392342888112e3ec40c9314e224bd15124e5c89591304892744c948490e245c5595e32c478811862cc7d8bf16e2f4a888914a2e49b)
(br 133
(k 9 29 0x1925b865a1e18243c899272964143c88717e26c658878b751c3a83c9661469282a50f0a320c5f94e0754c49698924a1841c8a397a5345c90f14a5544d8cb2442944999273844cc910e9485ba5621e61848a06819271122ac528b7072144415471c927e9588ba9a28eda8a3af22e289895a3e17e4bca3ac625644c97ab20e6112959132ca184af8753ec2fc2fc558a523e518c111a2a41c8511f21cc32c9528e12282a62196c483a84c4cb24e95a2214632c538659434ac558b323e9284ec82979182254999432d62a445a622dcac8aaa2217e9f8b8a4a2344395328e30d0f12f0ea49d2917525a1d4499920ab0724885f9025644c4a492644457c7516e2cc56444a1e1261d4c92527398e06711a11a5384196e1064484190e14e958439225489d1862f43a8bf36c30d5109109518e5385598218e528db29e50c304bd1522e4aa85496628e8984799218e3c84583696657ca794d2924a46d8ab19251851d4f20c44c598751020ea6389d14a0ea489470b329c43843947286534ac96f2262a45998216633836d472f42cc5185390e2f50f08fa8e559ce28e1471dc4d9561849186398652c43cb317a2e4518db4bceb)
(br 143
(k 9 29 0xfe8188d1924eca190513e2be1569489ca065aca385b98650c8387924224c0fe2a4a385b186819434bc4a897a562523989389316e8289391e2724ad3b31c30c1926187d17a2e4838733ed1105b8933ec5496648c186244829552424b4a2943246818a30c72345b89f2fc30ca18b317e5c4969311528b80bd4e47f1924b4aa81d5572744f821c7f2442444e9551462cd2707f1251d48b92125a4a45b972579070aa2344484a48907f27c4988720a25464894a0e15ea384fa760e2489230b345c4e9522662bc51d1b20e959b620e24c8d8af08d28c6188112e1cc558c129c3ed0f089a725598e274399551921f64f84992e0a92ac899225ec2449ca4e16e258898b64fc87889a761532ad331370c74bc8892917b4ec998b90979124a49095312a558bf19224431c9d11e5184487dabe304888812526245c8494ab1fc878bf1942dc27e5b912324db05fa261466d89750c2743a9660fe5e81fca92362dca71330a916e5eca348ca89ce07f2bc41d2922250c398811122742749f09d23457d0f0af91a1dc4a8810e6538969220a32e4e70a315f30c5390330450cc715107f4bc889661462bc4f87136a554c487325a6345992953425c518a73064445e97b12239c598518a713a6d8c14ec0fe6183f96611a51ca707f1c4638aa1131d42743893e4b492939171244544c91bf444545032ac50c6d8a748c13a55a2e0c72ac27c639261264b8949662540384f93a28c5781d09328e3f84ba860894e5250a329c2ac649312442cd0f2a4eb)
(br 153
(k 9 25 0x57ca1a2e1ce578aa98e296958fb2744a427513246252658a30412cc5c8910ab2bc274a512b40c649521660fe658c213a286598cb20a48c8989b1466188b9632fc564a18aca4a878578eb14a2a46593b29a2e45e8ab41c075a52449ce2cc27caf2562445f9031926d815e9490f2566047c93a40d5120694aaa58c2ad2b24a3e4ac93a41c7d90f1ce13a3025798e1541969493b20a534be89b5442748d102244608c917a2e47515f28631caa89089f2a659c5996d15f17ce711e1ce44c6597e05f99297a064ec7c87392f5443ad2b0c31554a4888aa98e2fc5e889a064ec7c8cb41c3ac5f90748c4e4c68ab2c64eca49312ee554908cb25651c91af606d972948c116644c5e89b2567d92614736c478a32629493b1225246092b24a1445b5111f643c8395114940c7c93a414a697549c57c6d8eb29252c4a9212ca5648888f2f627c28e758a49522ac9b8c11068b84a93931c45d2b07391e978469661b63044197e1d68381fd1b5442a50f07549ca7)
(k 9 40 0x919ce45c4190727625c5e82a52322e758759861d64e84997e49c55839c9d1265442bd2f1f658ca388927214e1b420c8713e32c1265993a166469252a422e6585d1f644c4994a1ce9b88b0ab1d62bc23ca711a838a886d2962cc41caf14e1543ac7f2261b64488b1f626c9c8b930c1524f8a726e2946187d2aa32c9594609d36c3e90708395e65a4e07f0ce36cab9210b61cca914e2cc4d90712b20c224a508d27c1b48b03f9ce2e44f8a528c294310a70f4658490ba1546187d2dc14e6d8419ce2e4bf022e25c9192b27651d5513e41cdb22615e438939564e84e8aa0b32bce70758cb274930cb3ec2748b1122dc750890eb1f44d87504a27c5b92707a154bd0eb0be28ca192b26e2bc8b9071b46d8ab2b60f42289f0a2134388831160e6898a524e26c6595212736c7591316e32c6189b14a1c48717e1f48285d0ea2e424855325291231062acc1027c5f8e727425c830ce1cc9c8398c990621c4993b11e1127d8908fe1262ccb70fb29492873ace22665827a0e1f6519052a444c294eb2be2dc4d9921f615e908732721748284f16e3a8658b329d290f230440895122638988839ce87903)))))))
(br 101
(br 124
(k 8 28 0x25e6989c95618c6685a9ce1c42d4910b550c648c316627c14e698fb16646c7398e26c25a5297e14e9e8a1a2e0c70a72d48b88325e1fc8913625c2d49306a1142e85519a3243689513e5b8554538632565287912a3244891713e578998d343c27c5b8478872544d8af12224c16e839332b68d8bf19231c8b97609b4cc45cbb40c0812241c845166174318409462564885109121c498792d45389f0912bc244c90ea1463889b33c63a1e1229b93f0a726c4389796621e5187f0bf24c2450310f2242fc550da1e44a8db18613e6688309f16630c55a2e1a64449294d27a5844d9631564a44195727e24c539172f49588b8bd09693e4a9760552544d8ab0ce1cc43ca518e5b89b99e2aa43c294730c72ac43ccf1064a49588797614e6d8cd1512562ec9496e5a89790f22e24c4f8b722223c9e8a53250b)
(br 130
(k 8 32 0x5b8af2160d3144579335849783d36267499871204449792ea5a4889712b2534a50a524c254db0892ac2244989530439c5b98614a5855102894a624635310fa4449094908a51442cc32ca36d5502bd3743ccf01e9694ac06a520cf0714bc539892bc5b8730fe594228c312610e24ca30aa5148d8ab20620485992044a1625c4c4753049f0c71e40af0c25b9712b24444494d254398c71261e44f9290ca33c6097612526e5192b236514558c10608972046191b0f233d0f16f26e584a283d2224a864a5221e256948fa2c2204b70ab22443c4acf734c4f82a285899aca3e949095144889251821e41f49f09f224bb2f421e4099a28a19292885a1e1c41e43248784985a4dc6d97d12b294a28e218444a7a266a685293e2ca5541e9a50fa51466a522163dce709329c4acc10c92eca9)
(br 136
(k 9 33 0x39c4a9ce4fc8d92b17e24caa9821f45e91708597a8787392e22a8388b05e90f42cd308794e758438a718450cc30c31c420430cc10ea09f204ab272174cd05397a39c8b9662bc27c3a84aa165d846ccd0879652545711e19c9085d98e44c8b8fb16618e5588a95e1cc4587d92e41c1f4d32dc46c46c950ba17a4088f0cd30c4d8b315e31c790ab15e24caa88b2fa42c25e4aa366d85d87588da1610e478ab254c90bf1029488585983a96e4a45590724e25c4593913e638af1d60e24994a0a515c978c31ce5b44790b33c25433c5713619e5b82e8661d65385b94a26e4a4bd09ba7a878254b71172f4759762ca20c33cbb12a17ab3894a5614a63852aaa1066d8609268585b885a1e12667a5e20e33c3f88312b15cab0510cf43c539ce5a85f90f22e31c9390714321e58c5a8b318626c499ce15e24c4f99e19e4cc9e92b06787226e958a723617e87a162563888789f50c2cc8598615633c9b204166738af08143c2049f5542ac50c85a5627c0b4af0af26c27ca336c39c25273a4e46ca189322e2bc838cf0cf2164bc4f9b618250cfb09f43c42d551d63a8738af18e21626ccf1565282b83a88742c908932ec9d)
(br 100
(k 8 34 0x174cf28618c2b89b0fe1ccac8db29a10349c545252f438848a6e51897a361668b84ad0b4ec498978ea09b14e14e3aa1625c5994510e564a69652ec2ec478539229182f4a311426c7b8fa26e1ee5f94a2467582a88114a0c4208510bd146248518e2948102519ee5144a4a713646c3aca539c49c498712862446d893a764581763e91e2cc3589309a1fc2a88114e25c5292927c0fe759861ce25e12e9490713645cbd1f64549b91b18648c5384aa1627cb709487d0d623c570660c41e8770631d44592314e114418389221b4398790fe26c5b8c313e46caf04887d1365790b27629c408952ac3dc23c3983dc6d114c59611162449308d9264a849a9a126ac893aca22e42cab2fa11724d450931341b53712f2760e28592309a5f4a696e08f254790479ee3e8498969ee2bc2d89b11639c5b87f17629c8a9454a42163e93122a29c4993e494a9)
(br 94
(k 8 23 0x16e0212441cc4bd2936cf73dcb09451562dd3906d96a898928ea20c4bd1b1f612233d0312f48c4dd0f12b22c2ca2b97619e2443dcb718943c83891a068b82dc5392e2263f8cf0b71642588b10f48c558672522524e44a9150d64cc5591b14e1fca322e1d4419ce28648c9487f1264ac5d9d60cf49c9f09b17649c39d2f1265c43f8bea2a6084d903286618d30b289b43cae91510e29c9e8c116624c34d2b12f2ac5945590616a8d86249bafa24c678bf28651848ac210f6249f1630cf2d4608f722ea684781748f16ebe8f72664ac938652d648c449372265d817515246224b08cf1233043a8d316e29c4f8bb16d43c7b9130a315150c698ab10636c4f8478812fd25256b889589592729a5a8679761763a89f4a50b)
(br 93
(k 0 0 0x0)
(br 166
(k 7 20 0x9f96a1393dc9483888112e16a8599e122aa8b54a47b90318e46c4090b22442c9d92920c1566d926123564948954fc4b4858e71844f4128ea1393dc4b50b57433c2a4c727c3dc91ae252820c5a94a1d497895122262b88af15633ca2a2e252618c1)
(k 9 34 0x39925186858712d648c39d071f622e758409ee2bc13e578ab14e2568d913216674b19251ce28c838959ee2fc2cc8336c2cccf03f92e50ca588b19a19e4183310b45c42d550972dcb08931ce5a84185907a2565b89333a30c5588f13e1f4538af22454821e9792b1364c49d9071f640c4799e22e5b84e8ad9560bf2ad5d21e5bca193f2c230d0b0cf12f2664fc55a169185f5250a1b129e97522e584db10f05ba4ac49311525d4559ce093a4ac489722e58433c8112a4f8b08db0e731cb79235542c22ac24b125d44a8712aa40cbeaa20b533d7109594f13643c4b8959522569086da864e97509292b2d412895206694ae99d2ea2ac419172fe24a969125e425eb793730a36c739a52fa4ecbaaa2097987084aea1e4ac1352512a9e861cada1e4aca1989246594ae9511614858d10f19e495710449031c4b88d8ab6624baaaa15e31caa8711d42245c49d27d5904bd2506d9eec48b390b0fa6793129646c759074ac19e5784f0860c44583d14618c4d89314e4845990b1a62dc638eb27c1c51704f9b6aa84acaf2a233c4d90b30d292941560db4a4ac8979f62b8910572a44f84bcf723c4a47304930c5650321e1869b8eb09ba5e73861a3631c6994a45539043cb094a9e9711365649289584bcaca166346b4f442d2904f4849c843c9c96a678d325652867ae2388248722362a44d28a0832943d1261842524bc3b88110e48c8b94a2ac4e4b519e12d29424a162ca878948c2514650971fc4ac551650d62042887f1263e8859861b4668791392e21249503594a4f87522a228c10830515944ac23caa8450cf1c45b8770f722c2891715521ca51361064992f0fe29c33d0f07d39cb510f18429c550da0c23a87912a11e2ac6d91724433c9f08b30c20ccd22a3045d))))))))
(br 91
(br 123
(br 148
(k 9 26 0x21655c8b86d1922ee578e717a17a5d897105484668a92bc8328c5494b13634caa90b20a2a66d89716a2aa9086692520e52c9ca562fc28c639133bc2342f45505d4ec16ccd0812d49c93e21658d170db0a88ea4149d8a70fa2044b9ce18e8586993e097204cd0c72a42044486d0e25a87a0c72864f4cf94217a1e92d19a2a4388b52ec28c27c469514ecb594b21620cab85496645c42cef0a34ac48d4d2f664b0e08914a2b82945755c8b844a1639c13c9f05d154455390e2324668828a52a44686689c8da1134e4c906d50c26cbd021952128648c632a2d86690207159c668ba18eb08548a329419a4096a13858c6d14a2d48b93f2964bae20af0e726c2e8da24c3389f07528422c5b08d204284d312e2ec4e42e88f90227ca306d14622cd88e713e42c4082bd53584bd8711725344b9920da9f811a518872f42d8732860da3889299a5842e85e8c6b883e83994622c3194d0e22e46997119a12857cc920a27c6984097239cb894d19a6382346d0c61f41c85108331c1e8aba0a5346d9520872844482b86d1745488d0e29085c49f19e19c898a9b662165d92105710252caa9532ae3352b0a25a8a624a26c6d8b508339ca98a6926172288c90599922245ca7229c5344693e1726985da0aa2854c47d4336c9f8205534ac47c36d2b28c36cbd0a95ec3ec8b1262866487d99e1924ad4711f19246895a962a6598a1852a724fc9e9471162f45997319e52c468c949c8b8a988d14615d13095a0abb87d8db10628c388a184616c3588f91623e9f86d97a4545f8a724a55ce71712564c42fd170ea5ec898b1a4e2569f8aba9615264a163f88596112b28c4794d13e25ca98828c9093146959f61925787786d22e33c9b06d34c34d5f0599929c89c9ce12634cab96324252c6393f2d6324578ef0fb4ad470cf41c12e959212a61d415c7f11e4e451caf12710251826cb527c1f4cd07f12e1f4a936d2f)
(k 9 30 0x13e2ec26c9506225c36caa91f17634c989572a420d531461b69c815241a16254408af12e1465a9551273ec538ae9a61892e4a993b12a20449c4936c2052f1534ac3089590b22e33834d0b24a08342d611728786d8a95c427c69885a5e2bc8395f2e22cc8798e2769c89386da3e29a8983992511eac863abe13c61cb325e216cc8a739ca502d4a523c2d42a86d19a3049590216a4bc468bf17643c95a1614a5c92122e455231170b521e85831ca54bcac88f14224c584970a52e42d52315e2ec3699e5349c8cf1ce2cc5949b13e20ca512a694c685512e4845952303d2bc8b88922a2ec509590da334608ea2a642c34c5785d93d24a6d91f22e47847a1e0fe3382a93e22a95892a9a07f36d390751661cc4b8c114627ce7053525204698578a25c97a061189124408b51a622622c698bb4ac9c8958bb30425cb92f463a8a13b284284639550ea24cba92725a1f50b28e10243830a2e10291897a8a5343885989d946468284308e65d86393e1461028594e1764788b92f25c25c42cc722c28caf03691e21c63836a2e0ae85848d39234be90712315e9783fa9a5487d8639462ec4b91724621c950a71464b4be94d0a32f43a93915e5c99218b2cc1362c259a1e5d45791e11e4f8369461a6a2827d2324a6d8595235541b4bd8408fe938c912712323ca29f61a63ec6d85493e8f834c7524627d21040a8e27a8789f1123ec649452425c88792714e28ab08399823ec858a324a5d84bca29430c15c4668bb5ecac93115e2f6928730526549085d4ac4946044f55928e24c3e94f262554aba562ae8f97528a5e447cfb2be24a908af31d05))
(br 103
(k 9 26 0x1f63bc878948731762b86d89b4bc1cc7528e0668b93b0af26e4b807f294458831761b4492bcab0a5114092528a30572f5111020ab0810ce10a5e22c3f84b20e12b204450ac95648ca688b2229b8778e61b648c10cfb15c1027da1e2525d96a12b27e3129389ba1e21ea58bb2d4b083bc5191f226b193710e15d4d0ab4bc4d87542c42cb29451020ae5592f41413c2c9021cc8791129a17a9c8410550f4106518a117c5d96a1442f44d136184224398491565784d88a1422045d0e27c8578948970ee2b8830ea2ac598a712922c1f6508da24c408730e26482f4731365bc289172b224c4b8ab1053ec1294e4a10e69e8929b64841425145528e24c90a0e21c8d07f1762048289b11a1765e8a70ea21c6d8730bb25c648b323c25c878752e441c284a295d29e4c52b12728a3e4a794d5943bd8327a14a1c8839112d4414284bb43c41c88889a5e28c87a760ab44d1715355c2342764f52525a23c8887d10e584a112b2949893f0575350b083094a265290b1761133bcf90bb45c5650f22444442cc90a21843887d45426c8597227e13d4ad0f22e55ca694f2cc47c2d45d8720729692b2ae20c279152761768589c93d43c909073ecc7)
(br 115
(k 9 35 0x8890527e30c50881276294598a31921cc46c24e508da1b4930e649c9195716620c268469464845f8db25a414a91272046543d08d1123e8498ba055a72448ea1124f88b0921540b2448972ae2264f87f0f936c6184b089036926468ea0ea5599a0e61242e8811162cc6194e94810249a520ce204891565349e83ea224ec228a52d42243397a11b3bcc113b43c146618732362964147f0b6144a6853a464a44fcdb07f3ec304750c3182a383992e0fe29c8791621e5e8609660fe5583f88995622c618a101648d14a4488b1426bc2599928c2e50f14e1b62f4618ea2cc224539829c81c81c8c116a9c90511327c5392324c1745e9430ea44c6390f0468bd14244c3aa7244487a3625ca38b32463384f8b30932a4c947c0bd164668a10ba20c19c2492104a22cb88ea2a29285eb3a25c36c938830ab46c4992d51c495052242f4508b50e646cb8931312918710bd1f46189f1922a4af12f16a4fc9e94b2e216a88820cc92bc5f8a30a789f444951660ea4a48888128a124398a30fe6181ac989f66083047f2f446c3aa460ea2f4db1294ec27a368c72aa28c2f4b522446ca71291634f49292d2d2544aa9391124eccd0fb1662bc539528a8b493f11a50cb893708aa2263951083564398116b89150ce1c43e8a10a1304caa224f8a9a964ec4eca304f98e24a49cc14149688291124e455550a329a2e48a89315629c9f94b24a31c1746d09219d290a707d29a15c508a314e1543693d4449d89b1565a8338a18c120cb391f0fe4145aa3603f906a689f09f414a903aaae2224f93b1662ac5188314e528ab9270b551c9f97a0da16a4d93b0a920caa9472a210447c5711b4fc47c8b24649c3354f25a8785483aa7a4942e8bf29649c878490954ec2e4a317a20c5387f3250b)
(br 119
(k 9 25 0x2b295849a0a126a395329a172b49312b254cc4a561569ca5228a5351b11b5542946690615728c9f09ba0a51ca9a1e0a291a9498d27a41423482952648494949f24145a97a13924255ca5a52252578ab14a2f48d8ea07328651c2bcc3225170ab08d4a4284a30fa2e41f4bd16a27d110c312912a7c8cd1922d55103a91746c1d52f2ee19c4f94318644d1511b06491127244cab186294c713e334a595721e5445e8b522e3053b0daa996a254a187509530cb89212ee334a288312e23e5491525e2565188d11f27c892c6554db09e8c122a8d90f19a18261855a0a324948a929c2a65e854c46a264f4448750b6334519214a42348f93d1861d44f8b52424b51702788d236949215e44841ad295dc1b6948455442f5151130754846d8a6af229e2342ca7a0c2634c313727c2aa5191327a485290a34541542555313e3883e86717a5aa2214e17a2352922e4dc5596109f51ca294d06391a2562ba7a186255510c327658c4ad435dd0511b0512363583baa21643186710f1cc254c928e2841425ea521461847108991a6389591b18e6689692b28e5a9f25d820c529164bc508419522ac20cc116326cc98a98831d410645a8644c4f82e4459826185c8cd2a6958468a512a4bc9b8890668d65849b86120458cab12b26e27887a3613e94850d572ce47c9b90f1424445288755421e358ce14a09a46952518458c30c2454c998b26e2e427953226334a1a8e1464ac9f9260ac8da9e9430aea2246cac92f5e44989e8c22629b8acad212ab88c591258415d2d06d3e462d4d2aa0ceba82da2a26e5552931c24c24c3995643ca588329e22c4d95113e29cc910f07305730d8b09520c234419a928c20c20d8744c1423e8ab13e22c6185612a154710710ea414c105b09220ccd0c721e44823c5b0a161cdb129163234a9111256494ac93d12a4b44495526e3e4b52ed0b)
(br 125
(br 93
(k 8 29 0xbd1269487f06123421ca30c756459d0711e6490f18248444c3a92a0f4438c31921422a94d4f48392323e28c2684a97a2624f8908fa2429484f4c68aa4682553d4551104f426d5d2548391f2464544f52112627a51a22174cd05108a8e24a8831425a894a4e0c74a4a911214529a6182e91a48ca3847aca0c357cc705d22415c22d3750c4dcc58c127c54a0a0e211a2269b8c70c623e51a22414418450a348c2350712b49c44956055aa68f84e55f49c4151b16741c9182791b51c2ad45051c8d60c4f48931c06a11e2e942144248714a4272449290aa5a9f22a626227c9496725649c4f4a315253c238449560ee4689b12623d8b25a20c4dd0f08350d0b)
(k 9 31 0x20e0339454bc559632a616a8391b08125c1c49c9461b65e85295244893906234225232221454bca592694851c9c95516a58441a5241c8d88d126a88938d327c139256979452aa4b4a596311a4489311e44cae95327620c9091b2229e95714725609316a1b53929e8896510e5649d83a9b610e2340db4bcbb953294891861b6938970a124c54a520db20a948c127c46c608b55142bc24c57888a7227cd312e49c5a91e10215e6d8a355c2525291108a30ca286d2ae23424ca913e2bc6092d2e43045c8511868a89c8a32ac4bc478af2222d44f97a14630d2347c2226193d2ba13cab95127654c4e4750c64ac91861a2a26c458ab17a9b8258698458a3286234ae94527a14a69a724484786124c9b8338592a255cc305aa3e13cab88d0b541c4daaa16a4b89506d9126689c91f58c2842247f18625c8f93d12aa389384b9b64184993e7c8578afa224b4a28bd2761d50f1920a11211fc2887107f255110ba41427c3a986242838828fa2e45a8a911251c7f16a5c4bf9852ea4dca292913e2a441955272174838c92c24b4a1ab215f4e49898927a5149b91b2f654c2e88320e324a192d5342a630c51a3e4dc2c82108a27c5a92d2862a48394a142224559530a112ca289f15220c838c928646882a4e14251c51c19c5a9471429c9592ba25c6691213c4149f3e43249393d5dc5c50f09f1a649c2e9892b25345296511a41461a766383f89588734c668c112a256458a916626c19ca30c314d20a4dc9498e4f88f14d53c1fc948574d34ad2f2961a64ad270c58b334c62cc314a21c2548b0c71ac4ac5b0a11b44d94b19a3a83f9552564444d9632ae1a6518a691624e5a85199a50cdb0a69a64182a51f0c75bcb095126e20ca794b25e6486982246d31c978b926e1a6b0897b16304ab8bd43c25e698978ae23c931532c61fc898a32ad0b))
(br 135
(k 8 23 0x44444429d5322254c5aa425d8829862be958ae847af6254a795316a9e8ac91203fa229e9472044457d13111a4ad651052364dc96889256b88458bb24e14e8d9f212a4acc495917a4ec4f8a124a2d5511251f20c21f49395d0ea888889472a22547c892116968a929417682a260c32ec8294f2561125c9452c21868d8299f29189e93b1524e4938a524657d2f1052465956b0bf0bd5c44a8b890e2368285991129e5ac41a5617e20a8da761055c56113d3e44ac9ba5e4b50b34c64917)
(br 109
(br 133
(k 7 15 0x49c3a8fe5548308e0eaa583f89224e95851a5e1068d854a2e0fe5f89589f0ea186a388119c1fc5194b1cc45c8f12f29e25ea68959725844194b17e1724bd4712f23c23e358731468d9a60a720c6992312949c5195325644cbb)
(k 9 33 0x25228d1b1295c4559852ba564bda3e23628647cbb2b27c89393e20a90846a8a1f29889894509f1d553089a3e9f97d22a04fa52be8a74bc2529393623e59827a8d98d2ca4a4bb22a2044d8b32ce55c2ed4325e2e51125a1a649c3a8a30cd2cc618f914324eaf94530e4fc4baaa07f3e446890a8e4b43e44520c0f951d5f20a176bf89393e59ca28a3afa5cc969312aa5bc5989394e4fc47ac6069b163e43593d05e8f92226986d1160fe399515cc234b312f44c47c752c620d1b28e5ec3e494a4e2362f697b0e136ab88d95f4fc5555308f97128a8d94750c968aaa2a9c825e4451f1f2584aa92530a4f49f9534e462d472c623e8a94315549c41a9605153946ca999716a236229150968f97f2c624ea396529e61cab84f1274fc4b88313e4bd3b04a5950a92725752f2244a915089a5e5e8b313621c2f4971062ec4e52711f23447c9383111f6343992929e8882ec6759434d5906751f46c9097d2ea514ac9312ca4950511527c44c8fa7e4ed2b09ca3e1a6a2921222494b894b2c658447d4f25a13c47d3f13e50c4d92f2de2268a9312aa2cc9588f15529d230af23620a2348d9112525d88f97b2c652cab9431724a44086617646c228ce11a9384492e0bb234830951024a45488945444d2f0bb17a4a4b545c0a71021dc8a8b51568d92913627c670a722c8b8539061522c87312e5f85348f94a2043e92319a4440b26691a1125e82e4cd49c4a8234539a62247508911a4584e5290539a67c83f97aa38948cd17a8a895a7e22214a9492d2760fea39450a720c9388b27e4555511525c0f920c295392242e88712a142538448a50fa25841a2a4442296a22a2e45188f27c0fe9492d28a174534948948b67c83f8468b666888a422224a4a28920a312a7c897142174b522a0ae454448552f4bb0890592944f8bb2a507))
(k 9 28 0xc30bb2545188128a2229785d13f29e54c40937111454c92d617645845cbb2ac5147f112186a684494a22e30d1b05189346cf90931922ec4a87f11a294448b59f222c3e51b0bb49c454af27e898225371714a495827d37444968c70da4f44dd552c246c2cc5c92916a2a4b19370ab29c369232364b4a6a5e26e4784bd2b1aca5830c770871cd1d4a712f58c12a3fb16256b789f0c323c4ad3b18b53d4709b8ce46cbf0a8a0a09eafa97a1652c9094525a48cc5894a6e15e51d3906b57c24a8593925246cc285f1665ec90a3e0a3a723f92b07f4bcaf89715e8882b8c70b18a63f95f15e17c5993e2725fa2620c1064493b2624f4a59432aa1ac828ab092a16958aaa3648c2a631c7c8bf2568592951c535392429385591312a124b196b2be4a58b4dc829452462bc495212a620a958254b549c14d4307f53c49c9b94e3e415c3f91e20cbb13d28e27c3f87711e1d4a789192d62cb596114746c2a43993b2226388311f2fc5d92614726e554898772a6254c58aaa9e58c9388f17620c5f83a9b727d0b28a12b42cc727250c8fa2a12b14e7c8a892a0b614694828912176538919861345491a2fc29a4487a2a64a4578a912a24c318512961f4830a5906408508a308129ca889192a304558ba129224498572f42ed1511504d3e4548ab2a2204450f90f91652f0ac94329631c4a9f25284bd1112623411a889761246688107d3045c88912a294a694f2a23a8919432a6252aa92529e4b4a894d2422ec2e8bf28a2541468894a46d1f41cd3))))))))
(br 81
(br 124
(br 103
(k 8 41 0x7f4ac4f897176124a890f23e41c3693b24e624949952625845256d25a4e44e47912559420e44a9a5a8a69650c28883c88a10e27c5d0e22444d841d5927643c2e94d27247c8d043a520944e8bb2842d48f89124c42ca708397644c4097e11e648858ab1de1764688110e1de4d84094e1764b50f0bb1568885648d2165998e17622422939093174c30ef216444928c30da4ac4d88d0c24f4285291225e89388f9594e48989312f5b4a88c91511cc4089293a3369689391f42c54cafae20d641d2b05aa5e5c57d40c2a23250326e4a47389308927c4e8a713643c598c317a36caf)
(br 133
(k 7 18 0x58cbb31c4f85710e48c57d131668d9866389f2462cc5f93b2968f85d8c329c40c4fa5e0db27d5710349c126358a734c2ec9792314a2ac819371a627c619274ac49c29d1f13e6486d9571922ac818bb20c44431c9f3ec34c27cc710e544cd2862244a8bb11a9e92724616a97861a362f4ce8618e209d2945e97e0e2969570673250f)
(k 9 33 0xaf63c17d5f19a838449b655c49c7f2fe0894e4ef2e220eb182a93e13b27c7792b27431c7797e1b62727794e4a5392625f4ae95325a524ad8c712930c4a52510e2f47d8839922528286194e564888a1a2610749caaa4611e36c28683a524444d953262b281c48da0e9d89d9292d648c9897e5d8959232ca3ed0f077a1e4e49388d17a31c648ab24a2cc31d1305598e7d8bf1269e8294d314341c20e949271de234db0d32f45986997e13e6389121e3252f0449722944a8b50ef2745f85592246c30d0f17a325370ab0932d44a8a511125e254cd186126274af17a29c6489121e7386189da0e18663a061b61564e84f51327657c8d95928613e5c98e1b64d84f99a13a468c914e2f421e4e9661de6186d8e713e4a8538a190725e3bc0a9290e24949d0ef204a69050ba114468bd1922cc7f0c740c5648d90710643c5e91315648c43cfb0c340cbb0c3081186538fb17a27c4190f34c40c958bb1de48c87a5a27225e9491313a2346688998e50c544c9256252bb92d12f4445d90324649a6617241c324af8b530a2ec7f05527c1fd3712e0fe5f88389723459827c6695309630c468fe738224ab31c18e5589310e08416965102124b18b2a564e92d0948c341c5e91326e12931c449ce2d54311108750d0f11b0892ac5c8bb1111ce6392d12d4ac2ed0f2060db224af17a17631cc907f2cc18e5d91a0fe4ecbf49c57c7392729c1262e5511224f4538a120a4a43084a99a1020421693a0c72ac8d14a0b5544948e72f436ca996b12219caf89d2bc2e4949252b231c879391392ac27d3713946c893bd1f)))
(br 100
(br 54
(k 9 30 0x4992f2361741292349d98e9c8fb24636c2fc4a51f3ac24ca905f91f1861c4e71fc40c870b29264b8738c753c31c73aae0bf42d6108597e46c21d1f4dc0714a49d9b62044896511a2fc5c8bd0d611a618b698e40c2ac9d91f4cc9692341c50c9d8fb1b61dc4385f29e57c5587f1721ce85a2249c30c438bf2562e4664c727254c999072760fe73905246878829511425787388d10e2cc5c8bd0b940c2488f9021746187397e216639050af4448794e21e11a9392310236c1654e4919054bd030c742c42d2d17a444cf12936caa8738d6074248790a757c488af17e25e67856d5f4ec4a895aa69c88108d174bd82ea161154bc89aea25e2526da4e18e4a4710b2aaa4a45941d102918319726542a423cdb2c242c8989787348d8912941425c5e84097e2cc4683f90e272ac9371615c42e240a6227a8292d0bd17212eb084b9422a52906b0952fc9308717224c5095ea189482b97a2345389197e2bc968c741cf7)
(br 94
(k 8 27 0x206679152529383b8c644c3dd0b21e1043988f26e24e19e479221ee18c3f9032ec0aa6d92a1028d8ab0979ee7d87d84a9ee4f88389f1225f85f87b8a115636c551144a48584893750ce70bf1261fc4b88b10623c7d89490e1145349f1565c88793603f9292fc9b9571433dc39a164444b9070598fe41cdb13713c4dd0f07f47c918bb07f1424384885ca162549f0bb24c559d611e46c4a8678bf1063589b0fe5289c91106b1363ad290f72444a4919111cc3ad2513d1ce5d51b11e4683c91b1721245387f2224a4af)
(k 9 36 0x18d5315662c9b855a365d8c70bb414978e707917e46c3985513d1c44a89ea3e9e93312a4dcca9712b25349d91f10646c7397d5443b8a18d62362fc4a9992228a8c3174544a18920bf33c3b8eb1f636c7385da8646c8884a9ee156228b307930c2fc4942c46ca707905f4dc7f15307131c8d9260bb23c5f9431ee2bc538790d42c8318c213e29c4186b13446c9b0bf12f13b09114e1f9372fc8d959091414be82d1f617e6787342ca984a93e21c12a29c3097e738931b630c2287f0e207e0d69d892534254ab16640849c3ac61902244578f72862e85910e26c18c611261fca10550c29487b81ad030bf24c2fcf70818f25394d10e12267aea0f20e68597619e2fc1917948c9485d8268e62448d8ac9112fc1ccc30b2166408678bb2624ecaa84d1ee5d45f895206638aa06a4f431c67aea478638928948aa1acaa86da223acbb1860aa5f8105292a6b2835a5e23623c71053a529c8635252a646d030bb206de8949260a1a7263aea14e5d49492b0d69e84a47392f18e23c91a727b8ba9071eea68c24684bc2ce9e931206c68db0a749421cbab4a1148d05a134234c708d27a8d80693e094ae92d22a11323494a724145581ccf71ce1fc712a45c87b8928cf26630c55a161ee828db12527295873a0e26e50c3b8111362e45590b48c494592361b633c7390b24c98885848a46968358479ee24c9191a19e4cd111252ce4dc5c99d1ee1ee33c499a523c244fb2222cca187ba4e26c9892d2f218e3ac8711a97830d052223ac0c8450720c2318e707e2ac1c43119e3f8438ab11e42c188388ab1161dc9101a2345c8350720b4228592624442e92d47c3dc2292a0fe2fc5986b13642c05a09c258633320343f8e24788308a4b44583917517449055c0d04a548b910626c9384f0d62cc6187d98e0f7094188973ac6345fa16256678578ba0e44bc494a4a5)))
(br 130
(k 9 28 0x2bc2c64f93d29215c309030e727a638871a685835842c4fac65e87f3dc2048924615127a534899224987d8439de6182041f63f8c1276ac93e5ac1c93d1711857f17146c24ca712322642c4bd0311224a9e94d142484ac92933c0e755c9f2464cc938612c624a7b8a719e46c9e9b626227c34c5f90211461aaa10b5443dd3b2aa4f42a4608ef564498938c326ea18495531726d89ea920894953309eb1a292ac92324e11a678f753450c9297157424c9ea3619e36c184bd2362245c88d99a9497613e3bc27cdb15e18269830aaa33c53a2201a184408b1892ae2ba9bd067922ae8930fe46c449792aa69433c2ea7a0c490959222124635292942a6929312762f46d8a525e2b2ae91f266638af0fe2b2679530fa2ec4f956156a5863a9e24ac689891f1cc564891315c42ed430c71844f4409723029b955034c8115236c498bb266c59551663ecac85ca864dd4914909326e116538fb4f467a2225e29d1b05d31a31c979b52361f688a422aa2cc3bcbd12f31c36d110bd52c52caf0af30c678779431ee5d85493e0db3bccd23694a5617e1fc698928c12765ac4b8d33dc21669a5e25646ca70d34449186984449191a1cc2b887172538c112a6185988111130c42cf724644ccf0af1371ee33c40ab24484ad37286142618779824445c91b2ed0f)
(br 136
(br 94
(k 8 27 0x47ca70a7634b385929e18654c59a1e186ab8878ae1de42c6710f1dead877a5e1de36c970bb5845588f91e10f31a8f89b1061f4af07f4dc36d2710f2164bc5592b10e4dc9389734c43c43c5395f47c4997e23e36c85a663ec185070b5216678928810da1662eca711e3ec5c8d30cf2d45b5070815345f8a515e2163ea520bb1345a8d315e3045289527c3ac9190b24e25e48c9390b09329c479b621667821d0b14215c679762fc1e49787711e2fc678af12a6183993711e2ac9d9251724f8838ef13e42c4b927106698a987913e48c618db14b2e44184a936126508bb19e4eca1a723ed15)
(k 9 28 0x4e46d92b12b29c338af2843f824c792d449c8309339c4ec2c86b17e194b895b23e1f45aa1e0c32549f0db1ce254878c727a21c2c8c3126184710eb1390673ac3f8970a73343c94912a27c5d8878ef12a24c5351f2b61fc9789f252c5866a666184389736c42d2712f13e0ce5394f2be13e4787d10643c30d1f12a1fd070c3107334bf11f2cc3345586714b3ac9c8599422546187f39c8d0bb16a30c5787f0e20551f49f2e2678b90c712733c5f89486996a2c629e13d0b0ba5580fd4325e3583f9861b69986690b534334b90c315c2ac950eb4ec4a4698c112930c9304d1655548705a87342c5f8791863bccf27c2ac73a7a18436ca706720e27c2b8462524941509f56433c6514e1cc3596a1de274c711a0d627ccd13613e4a84f50b1a6418b90bd90e34c63a86186274a78cd16a27c29cdb1f633c9315d23e55c538b93ac1652747784d13e25c1c48d30ca79270fe1945c8610fa2c83991b19e5984390714e60a5619e13a638cd0c219e598bf1a60c129c4f49d0d627c9997119e1744a8b930c29c4e91a15f42c3f0fb1d634d3b0871dd0f20416a9c90b11a256778bf2aa15f33d0f1f63ac1c4af0b31844ac9310f1f623e759331ce33c4acef0626183090b21e49c3e8871060c2ba9a609a13b4a4a98b313a3ec758b91265a89993b164638d327ca5))
(br 94
(k 9 29 0x2724cc234bb11a2943686725e4c4a588b4a495852966276398a10f21664089c92548c54c9b02ba52258919072444a4af0ef30c2e24788125649d0333c142839062ac49c9c8a19274549292108f46c4557d1711fc9984d8ef1ee1cc4392719e4cd2b08108d33d2302c9261cc91ab22462589193b11e584a994e27241850d3b24e5d83f82c84b9422ca3e85c9261de67a5619c4ad710210fa33c93a5e1426186194e19e4183e8632ed2936c30c1f5291563045c89512323448c7927c0e667a1e19e0db54c8f91517148d390fe19c4e4b92fa08b33d0f11f2ac47d1b13e11a27c339210fa9488312f2765386d8af3bce712912f17233c48a561d650d530bf2ac305370c11eeb08488b553423c559372a61ccae94924a1a6489230c34ac3dcb91824f85aa360b2a4a4c4ab93b23e4acc28bf24e1f5892d624467937292184ca923286878698eb0d32467b87726e20c538bf1ce33c8786124ec689ba06161286479291822ac9b98f0778ee8d9232ec0e71de33c7b9132aec68c6a4623c4bc5f8cf4549121e4ac4dc9197d1b646c5d92b29a50d250811374946d9432d6122a49b529aa882ec911d634d530418ba544148419021cea692a2ea58c4a8ca1062548d96a12f3bc2ed371ce43c609652c233c7d09310248c5f9560c21254ac814a420c3dd251d634c8789f0552ec8d5c50b)
(br 82
(k 8 24 0x1247d98e34c9389720e3ac4f89117e4e4308af29a13a43d711ee2cc1869792912b5c49694d11e25211a4892d4e49189b129216598928b35642bc859062724f849d2f26e4b485a1e21648c40d5925e5f99e0c2274b9067a5230c4a53904a5d4ae82129a1881064ac9da2648c318b314b0ae4dc93a1612e7b921055a562050307f5c425e959de678d32d418e9587f1f63aca912b0b548c47d392aa1845488f0872cc49c8f9614ec47cc315942c16a4f88f156a685a9071ee41857a360e22044f8ef09f0e43dc832fa5c80ca549ee41c8d88112e33c1ee216418fe13e8f82719e2243991b2d41fc9d2960ca77849c9f2bc2e4610b52ac54c6788f2362bc1c49f1669c8a189ca5e9684b93930d2907319e489b62262a68f89ca4e2d4245232aa62c5c93713a43c3dd7d2424b42a53d09120499897831d1f1ee36cba9072422cca95642e44095920c6244955942c42c9d871121274778089521fc9f17146ce7)
(k 9 39 0xe717e3ec838f71d61ce918d314b12327c4b8651ce6186194e012c6d31c7592311e29d590fe9c8bf13a204e713e186859610c317e558b88a9624246618a92c242d5324218e38866afa1863ad2b23430c938cd0922fdc508d2cc5786697204498625cbe8a712619c4e8a9066a72638bf15e738b96cc3343352508d2cc5092b172584838af63c4944dcc32ec0bf2727391a2e8a18b31a6156b896a0c32fc4ad1f10649c4b8af1ee17463ad60c32ea4e48d1390e727c5d881a4634ccd1ee2cc578b904a4b46095d16aa6824e4bcb525621c4984085a0c42089591202142cab09296a1c83514e184234c708a0814aca104550b27a26d252cc4acc3071133246929762562480fa8a96a1cc938bf0c22245d8ba09727d4d0c74e52915e40ccf0ab1291723bc4a49598633c29a598a72d44a4832362ac81895204334549761274a44187f29e40c558b914e2a44a9632962eca4a0e1722d4e704f84f93a2ac9689509f2d427c5509f564454cf02992b2d47d13640a5e1769c816a4ac4e8a14a425e23d291de28493a4a25241894aaa1242e4712044941115209c818951564e45d85a2522844791b1064e4308791120e44a8bb174579b617633c42cc71024890f)))))))
(br 96
(br 94
(k 9 27 0x1761a621e9e88f93e1760ea5588f2364bc40825c7534c4d86308130cef0753ec4988fa0e8884f89a20e448f710f24a47c2865c4ef13e24c2ecf71a61a6a291b22424d310b88ca1542892a112978879421a640a0a13627c30d0f20e2467d8eb594a116626c4f8952e22d4ab93f12e46c578a7176224b293b20644c7d9451223dd150bb1131562844f88910e29cef04f93d122779232c63984daca176838a9a961364984f92e09f2ecf70eb40c9788109521e19c2c8830ef23c3bcaf29a1125d94313e594498a120e25cc30ef26230c8894920e8a8b345c3dc4088aa225347da4e1f61fc26c5249293e29d0f10f26e759150c4a8e8b855ceb40c2924485da4a1f49e85990227ac48a13dc17451c4a97630c27a19ca4a8e409050751442585d8c344427c4d0bb2664f4a48539028a833832976b59de85858cef2722364cd4705b43c21e61af61deb688a93e20e759271163eca18f716624e9188a93d24a20a8d8b32865ac9190f42ce7)
(k 9 33 0x31c8588f2ac4f9de45c228a10eb26e19c8d96311e48c750eb24658d5f07f4cc21ca5a2a1567d850aaa4e43bd0f0871d61024f97214e4a8a596a13a8386388110643c8b90712aa1897075aba29c6693912e4548b9660778ba4a95e0c742c930fa18e5f85585386693e8592f22e43c14e5590641c26e8597e28e4e445885a6631d130859134f442d3321e4e57b13d13351c8792f272b687589fa16438878eb48c1d64f84982787342cc750c22a3f95e09092f1394cc63abe5588b12a1425795512e50cfb0930eb21e8596607a6185388591627c5791508346c4b9de73814e2ac59902618eb1264d885842d132361ce419372ca4cc5993927648c9595643c4a8a720e26d27040a560b3204574a142c4ad2724624e8d8fb0a144c4b90721e2fc42c52c61902484899552723ec878ef20e25c3b8b317e8f84f89a10643c3a9721143e9a60a69de27ca289b1f631d590fe18e51c49a160ea4a84f9ce15649c4da2212a1c88fae20b25983a8590ca1c42688a2e439ca90a91444cc2624f9ce40c2688912a0fe5990223e2bd5503a9de31c4989b24e2cc40d5515227ca710b2fc1ce0c74c4b08ef0b21fc812fa1022a94d0ca5aca295650c5089b1332bc3bc7397e1567d89508f9562e85c4e71264f85989a22491922022d1f0ef66ca70ee28e938a9ac644c244204c5a7a5e44d94f1de638971861210ac9f1891044f45718b114ab2be24e9995511b254548bf34c14b2548992712e779231a62fc5c8911521ce5988128e87a0a15612a1de4491b2165c48892308934c125564ae945224ab17227a488a9414498888ab3ec4f5270c321c5f8619d641c4e4829031a624c2c94d1721943887d144bb15f21627cf7))
(br 71
(br 131
(k 9 30 0xbd25e3ac2a4534f722a29cdb0a939c4bc1d68f88913a33cdb0eb39c2753323624640927063ab2968ac86da8e9094a14a1a630c6394711a8f92123624616a30c4f8eb39c930a75f447c9113a49c17a5a99e0bd15e3ad2f3dc8a85ea7614a40ba216514d36ca555436c778eb18e39c4f86daaa33c8aa2e17a19a3120f2ac97a8b87115234c9382f4938a20f2ac89d12215c388a948ca89765d89d14e544a19270fe1748d88b16a34c5587b97a25c578a51d61d4548cd25e1d62941cd3910e18cce88b0c314ca39450fe1725587d14707d2ecbd14d2a427c5d19e14a2a4bf069ac64083a99a6d836cd312e2fc4f8cd15e31ca28b51522355507519a19a4689c9d62f4e70cf1561de6d8619d62a497a2e94839cbd43c494549470fe1529790f15e1b69188a94e1b6454f70bb4b44e5270db3bc48ccf1153128b8c707d94a176508508622ac1e87b8c725e2fc539520fb1b4529651861d45c8812a26d8bd06d1ee4b8b392d2fa5445086194a204b68bd0eaa681d4254942ec294c71742f4578a51252932431c5f84e84549d50c5798651c6684694e22c2fcdb15f2ac13a3348d08d36c5087f2ec1fcb517a18e0f2234bb0fe28e2aca70830fe4087d0451865785d96a11a5285395f29654c3a8a50fe4dd5521e6988a83acc327e4bc50d214a422d371294ec5a8e73bc48d2705da4e67a2216a1e44385b18e554d30c21c4469262e44589713e33410e57986276538910d32ac5f869a0618e49d1f05ea8e47c938ef22e554818c71fc2e4284529866d88fa1e0af30c818b527424cc90b533c50c8d87f2062fc4f96519a15669846a464448b8bd18643c5455924e2862345e90f24e8f8b50bf31c24ea887f252678ac9233ec234499672226643f8bd24634c488c924e2ad331390c25944e9431de45c8792715f47c2751118d4b4952ecf9)
(br 141
(k 9 33 0x2aa51c20a6387329a20c5ea1650c9c91134c136648858ae2ac948a91022947c97513a1534f4af0f94bca587c9a6484669de1de4b8978698ae87842c879a64544e929176324b30ab3ec2d45e8af17640d230c90bd0ef42c624b53224a4a397122248cbb1f24bca592119a414a78b345c34cbf06392642c5a8d312e14a57855a3e1ac9185597e43c4489d14e484eb04150b47cc797d27e4dc255711024bc5c475a2221e5e9630733244448328e4a434d3909520642ca19f221e91875869a1640cbf10327450c4699a22251c7c86399225c9790f12648cfb0eb19a2bc5d883252206334a717e50d1730c5c4cf9214bc828f92aa1266487324614e34d4f0c6274b68a58a72ccaf01fd471a64cc9096d0c648caf30c47cb995f4fc2ce8f9521a6468a3a1614e42c979d615257c538732061c485aae28ea1819d392ae2045588d11640c4889d07f2a412d0b30e1cc7597e0752ae29d1f3342a48306714e42c23442cbd1f20fc509111fc54853d4724ca28910ae2acbb09e93b25e8f9112aa2944e88112618cb68444508b359caa8eb2a64ec91a72234859630af51c770a728e2049709991a266bb82a48d122a395f13a1862a5151434a457d2f0671292ed0b0bb335170d31512a65d8a90bb534979150a12bc4551713a1769985392f4a44a4cd08d1cc2844689313334c5292925e334408ab3e42665da16779b615216a2ac51c8a97a294af0af1cc1d56311625caa8498db32448857a6e19224c9187326e234a70ab42c2944e4b547c12924caf1525f85291127417e578b920c51c4888a8ea2726488b1066382f50b11a87859ca72224a46496d0c62045088d1722f44e4bf15626e8a8579f614e4b85511626c8f98625229c2e8a10b225c458bf22214e6189b20a2045591f22a2d48799a15629447c9321648c458498952bc23e9493a2d44e4890c343c294a710214a36c913ace7)
(br 136
(k 9 35 0x1422943086b43c2a68f98614a639a61765a869abe20c2ecb31265cc1a6528bd16a4e4c3ace53c14a14a6190534c4988309653c5d8fe1863889790f26c2845c8a5266a186195e0d66485d95625c4a414229a7a16a3f8b30bd30c13e8f9a619e828b910548c42d4b0cf4842ecab0cf24c2cd2f11f2bc4f44f4a115e8a83c92e7d82d50b10e43c529430c32bc9d091976274388af16a2ac950698879862a97112a1763087f1261c44d853aea2cc528c912e2ac4e91a21621eb3a4e18631c4e8931f24a4af8a70ea49c2ec9f33434c858cf36c1fc308731165cc5988d28648c4e8c710b49c6485d9b624c4a8af12e3345597e2162ec5e92913b4f49088f9a610f184a50d34bc8a85390e0bb42c9b1152165a857c5aa3e4bcab0484bb30c9d1531a64ecdb1471766786d92e16a4e54b0a587f12e8f857063a3ea18b50c621c4e8a7126578484bb49cef0af1265945e877a7626cb98a711f4cc978f914a2765584bcaf52c50cb32a62869189f17e276878cf24e2d463a2e2aa2be5a8ef22e2fc4f88b12748c27d0b19243c4b82aa5793a454c311516651c42d3717e2bc28e49a6622a6192f1de45c9381ad0b43c42c5b0fb16641885885aa64598e10f42ca713313e22c4e8a11926d9ce05108331cbb0c319226c298ef21c30cb311634c5788791f29c11a4e8a72720449984521614c6494d2e42752f061a3e4bd150c91b606c7f04f8af2466d8971d44bc878db18c52c3b88598e21c508a71a64985c9020ef30c3190b0c917e638d312e21c4e89f29425c3bca710627c5f95619213e599232661de6190f45c30c578c729a55455529043c9d50c9f26222e99830c9d25c55857a722464588594e738a190f2664e4538971a62ec418ef2d4eb)
(br 146
(br 124
(k 7 20 0x42cac9a63bca7192216598bd15625c778f213a3589129e0aa2e89f10b13c968871a65d88188599e3bcb50a719e25c4e88596a26c81a5e18e27430cd32fc34d4b10b18e34c4b8c950c106858d32062fc649452964fc4b8a50da4bcab9b6216918559ce1de0ef55cdb24634caf)
(br 130
(k 8 22 0x34c4882f4d327c408ef1562845387520613e4cc368792b2234409291b65984892e3343dce70a51474f4c710b33c334c30e7206578468a91032845f8c719e4fc9383c97a31a7b833c5d17a50c4f92215633c7ba8e1531fc63a522062e4488bd0bf47d331371ee919760b917e31ca52b24cc2e84b1de2165e8e70c32cc3dc6184b26e284a18ef1ce3f8858bd1ce4d8698ae97a5d8334c352c2fc5e8c30d35952310b2050f4cca183308a1c49394b0c64bc4088711625c5293b0489761c4a589733c5f85298636c244af2ea2a4c9)
(k 9 26 0x1b60f739c31c9f5340db59451ce7294534c71422cd0b14729c4e939031ca513a1b46684e9d6b2986216488458d343c36cbb13d28e0f4e71b634c2750b0511fc194a70622845749d86dae2448ab20658c36ca92949c891976ac85285a8872e226c48a162ac6394718636c9c8bb33c1661fc778bf136564a51063ac8784886148ca38970a530c3c84b9b6334810b510b19ec48c71a630c368612e21e42aca10a548c42d5919a224578db1022ec5d22a2ca33c534c32e22ccac85d2461e44590305c94a51cdb1561de578a122a19e488124a534c5d8ea21e04894f5c49f14226c4c58914e2ac4cc9799e1ac29d1f1de19e9e877a8630c2d46788b0621442488d0f25fa160bb564295472165c4419b61764b86d95e1232665a85a9663dc4b8c31b673839c9d8ef2d49990318636c2ac91204bd02442797653cb288124e2e4598af98e30c4f8af97e858c687548c4b89195e0fe1d5151270b342ce70eb1562fc42ce710e36c618858a922c9189715e5285486d97631c4092729c0fe7397a12221c978e716636ccf3241d661839c4e4c347c4f8a922a2fc6688136c4b8b886da7251c779ee31c52c75a6e1674e4bf95f2ee5a49b88d18631ca98ab1de998698af12e47cb893b2de334548b517e31c758b34bc3bccf0db0bd3bc594f72ec1b69792358c1026d8c71561fc5e8d32a63bc8307307b9763a8bf0b52049e8a50bf2ac2ecc70db1fc57d2f0bb184294a92968586f47504d9422ec6117e2a45c8810bf234a28bd32529)))
(k 9 29 0x17a2bc5f8c716609f34c810b509131ccf0b339c758558488af2f5230c724c2746698601fd312bca49455c4b18d329a1843c8eb13a334549b60db15639c318bcae20ea918938ba2244e89f24418eb8a5a4849494a127174638a5152288638cf17a2755905d1052a48d0a917a30c1e9210aa174b885498e2d48a8cd13a3ac174b881fd652945855125a2244e93d2442943503429427cdb0ea204618af22a2349e8e21a617f34c9f0c21b42d4350fe4f44e8970e22bcf90922e648c40c98a4e544a588a8ef2663ed7d11a5b42464f5614144555d0e20d34f4f907120a2a54512353448d3709122aba853cd320636c31c753162bd1f13d5643ec639372fa564b89050ef5854914d16f294a993728a524d296d32a564da93d22a30d2d1594842f4ab8a916a29c638f91861867794b17e414678ab24e2fa9991f33a9484d8d317a27c5588f95e1525a893a161f6678b097e252638c305e9ee2fc678e718e48c618714546751c08d47ceb276254508711172521c4db2162043a8b922a22a4d96736cbe8f927642c3a8389ce5444087d1422345c89b24c36c7b97a4dc24c8a95615e9385493e15e45c1fca92fc156759de12e11a5488724e4dc5594e33c0fe5798622a27a2a45754f2fe50cbe9373ac24ca71361d642cef24e33cc73242c28291719242c42ceb14e12717a85ace30c9b87c93a1a630c5e8c92fc3e4fb09d5250f03acb332414a3f8ef11218c469b62fc4d8cd16a3e46390311f11f234778b526e31c439a623e1a6758ef206558528e718e334c30af8c31ce578ef11f1ee6997a1a6324b68ef4b43dd270b518648ccf0648b39b68f96d1364f4a79371033dc7787395348c67a2a1ee1d6294af14e55c2a8490a91fc5f8bd0a92cc6188a9a61eea287d9f21de6386d99a58c2a53b0f92d4678b9a6649d290fb43d39)))))
(br 131
(br 56
(k 9 29 0x2ac6382d5890830ea6789d1021566384492530c5d59525a484e71b640ca99371561fcaa9390ea4ac278971a6094188c318eac85aafa2b28b87249d2443094a19e5d9150811ee04096a4f94704f8fe224970ab4ac294c336c494a695217e0b64f8c31264ac75aaa19e57830c9d1d447cc70578ab1721d4c316a31c67a2e05493e528930826b4ac86d97e3bc3e8af0fb33c6388b4e41b425c9d24e4686b4b512e33c9c8af15224c25c7539c3dc3a91722617c278bf0d61f42e4db0621842a8af0fe21c228b50db2245497604587318e45c5d93e19e9c96a2bc498ab0ea224468ba94836c1fd2927c2ec932b62ac2ecef28e0eb2743691a1764ec9292f102102594b915643c8f8450da174309861292ed270752542eccd02fd6d3ac55a660811d65a83acdb24a13e5d8ab274668954541de5d85ca4e47c6199e0b533c1d45593a63830c5d93a4545589723e49c5c8cf2bc13a618ab15e49c33cef2941848a8b534d111511f614a888971022ec2fc9512f36c7b82ecf728633d2318d25a8b824a5214a73817d292764b45584f9764bcc48498db17e2448b92d25e5d4aea2a5f48792512a548529860f71d6ba91a648698871ce324aa86189511b32424cc72bc458db20615e6781923595162c968db10e4a4ab09f2fc54449cc747c2266393350c40c24c619a633c4089d1b6a38cd0a28928ef59c9f25a4e446caf0fb2665584e92747c6984e8b6a8aa186d8cd0ba2bc89aa211236c274754a4335552ecf9)
(k 9 23 0x624aa8bf049a5e46cc905aa3e3dcbd04f9eea69b62bc2f4bb18e1562d449caf1761547787797a678a294d3124544e8af0ab27c294cf152554968c71151de64a2e1b622e558af0c94543bccf39c1765e9892564e49289d19222c5795121e46c699150af39c19e46a466185644995e33c4acab2463ec4e8a708b3dc294b509308d10e25cf71562268b89d16a5d8679331de9385d97e1922ec5592b2a41232746397646c4587592e2f4558a709d1265786797e6185f9a612729c494a69721f42281fcb52fc15c8312733c34c9797a152224538451069c84f92f1d4204e70a932427c4e97614a29c7d9866da52679767797615c7f12618c4689714a0b54acbd12f52c44cc918609d3bc5d89712a52c978932bc33d2321e4cc24c6d88b39c2ecfb04ccbf14a4e87529a4942fcdb0fe4e429c8b14347c3bca189517a5d8295293243bc2fd292bc22e469561b65a9d618617a5da6e2520d69787d99e2ac4589517e6385088707f2ac24caf1b61425a86194a69a2215e49c3ec9495629caa91f18e0f2468730c717ea18919432a22fc8b0db23643c648bd14e40c46a8e15649d3313928657c3084f2ba1cc469ce18e29cef06390f0b612c678bf1b622cef30c49c9712523610e2245aa5228e8b9232b61433bcbc9862f45590316716a274cf1590ab44c91942142aa8a187f47c3bc5087914e2545e8ab23e59c93955246998948b92362acfb07918646c3bd1331cbb0bb15e25e948db17e12215f554db0a26544a93329c252578a118636c8789121c4e4ab34cf9))
(br 92
(k 8 26 0x1761b606d93a7786d92642d2918e5942969493912e73aaa1762692f19e1ce4e42d4cf12e36c1fd5510b24c1e95b15e1363a8929d6335670638e717e4ac6b4cc2747392f19a42c3f89309b31c1acaf12e13a6784d90e3243ac8116a18e2d433c492953d0af1766993b22e594c30c726c1ac9729a4147c84e9b614a5a8cd15e15e1867597614a6483f90e13e4084e86b1d41944a52b24c27c6385d9861b65786d9362aa5b4e710b4dc36d651061185d8db4e469a860db0ea4943ac9f0ee20c9d192114368c716a25c408d34542d4ab06d8fe3ac6988b0b52ec3a83a92645424caf04687536c17d652742fccf07513d25c25d55126302485b522a4a4ae8738b51864e9de09f2745289311331c5f8c309e33c5d864a2a1b63bd2709334c7747c24c0ea31d2927447cc318319a5d87388998e3350b22a0a20ceaf89b13a21c4b89333c2d4d313943cfb)
(k 9 32 0x2ac6189b2161867787310b31c594bf0bb43c2bc738558738af1d47da9e1ac4a86d99a2869e8358a1a7a7c85d8e61765f873aaa43c31ceb0bf0bf48c1dcdb42c2ec3ecab30c1ce30c169572463ac9b95e1dc2b9272161151f4ab21e33ca18364e8938ef1f613aa189b25c1ce8585598649c7c90f22e13a778db04e9565f84d0951848d0bb19e0932bc2a86d0ca4944593b29a4e44184d92a6189710e3c9252da1765789525e39c55cbf0fe176b295f15f31c678638bf42c1455d1f215e3293a25233cb389b1de5d45f95549c1884f0751761e836d2902a3ecaaa2a4e4a693e15e8284a815e3ed3d254bb2524544f8ba1f60ce578e713e1b4c692919e2284e813a8f98e25c4387d1865589b0da2566694d21e554679020ee0922ac8f8931066384d29a1843f8c30fa1e41e49f2aa4942acbf25239c2ac9719e2bcc906503a89d2ad1f0998c227c7c8fb24c4d825eab9d646c878fb0464cc9c89b1ce0c2638650ba5d44a84d8926183989e1d613a61a161361886184d89d1241283109d3bc5f99e528578ab0921265f86392e26c3a87d1021b45d83d0aa22c3c9151b627cd30778a51ce0c72750b2ac33c4192e2564a8558e711f1de33c9585f2765d43b9b64bc4b91509b2fc0521fc8109d50c2696149439ca512a4849f0578fa594528bf0c64aca589727a34c4184fc9d94d27a6d8d3205550d307f08b42cdb07f19e7390e1ce24e67a7215542d0f04384592a6d8c707d1fc6788313625cbb09b1b61b62543291527c294cf1a62282749c84527c21d551e4b5))))))))),
(br 118
(br 147
(br 115
(k 9 30 0x9d9370fa19cb7a82574548d522a5949695b1574f49d89ea3627a8b88da6214d44c9d90b4dc4f4a0a661de9c95655427a779532665046492d2725ec6a93126e45caf11b50c5f49ba9204fa263bcab2765f890a464fc3bc6491b24217aa18b71aa21c4f9760859464dca393127221c2fa3e50caa88fa7a3bc979172922fc9f94f2424ccc70488ad2f4388bf1020ea2f49f06725c2ad1b09f22c3e84fa7e1332866393a13eaa8b514926427cc917618e2fc9693114327c5e8489764f43e8ab1928b8b18bd09f4cc274bb16a909960a321c2b49c86721e4cca19552364f46393b28e7790b0d218c4c81b4a32a619c5592328e1a44e86315e549170a332c5d82ecae8cb2765593726250c8793d4849f8909aa2460867791719642c9d84d0a32ec9f9211aa5f8639212dc26422cbf2422ec8590f1ac316a092127a66c968a92465ec8b95510e46c878c91aa4dc5b90b1968982bca096521c919630ef264a99470672fc648d527e46c5b8cb52ce3)
(br 119
(k 8 24 0x13229c5e8a31361c607e819210e355c838a32221a6a595b1211464f47b94b2765244387f1c6958a6a3644cab0e345c3e98e1a6318f708f264b394323652c3f8a395e3242695527e4cc1d51308f0fe28c6484d2ce64c698c714e4fcaa9392867187ba76a988985597b54c8793309728cb393b29213915d3d05597a7b83f952484bb0bb90e31c7b92122612ca985e8f72425244e85e8ea5d9411a4176478478ca1a65bc1d92d26256cab06550c1568188897625cb9113176958559054dc4149d11129c4b4534d321c2bd2110f2568b93e2822e44e89913e45cbf08f08734d2f)
(br 113
(k 7 23 0x4f50b2fc4189e9364fca68459962ec55822cbf14e47840a268b93b0d6504a994b14610f22c4aca74845b83f9152462046a88788f17551c9f8831760f4268975243552108a5e428cc90bf2ac4b47d14927e9c94d15a5488b957286484bb92d2722ca3548ba7612e8583551763c42d4114f53442d3f2a647d030a3a9244c908b72224fcaf13b0c91065194f21e4fca3885a7a2fc2dd17292484c7)
(k 9 34 0x14620c9e92117e27a414908bf0c65f44d93720e5584d90e13e28c5f85f23c156568831245ac5f96342cb385fa7613e97a061fc2f413d20a5593b40c85ad654ca38b5a4246caa94310e1fc8ba564fc40c28281abe1415ad5f22226441afe2ec9fa162ce95842ca32f45545fb4e2cea6891828a164e444a0a17e21c5d95529a4e483a7a52c5ad210bf10e40cb9856afa97848d032aa534af90b46c2f49792117e9d9431112be48c85a2629220a53ca18bd1322449f96710e46d0327a1f427d5525644d170bb24217e4f49087d272554b988710650c9598e45d6f32c2065f90527a4bc4bd21041a065545694613c3f95214e41c5f8b92de2ac899472a62a48f87f2164588b89095642c978a717e1fc459aa2365b84786392120a4f4998898c740cada3e52c9d86b0832265b889a562163189b03ea9a4f4cb065a16444898d55ac32c22d1321c13e81a8616931d1b085996284a99432269785684590250c9d87d10e2646a97e17e5d89588593e21c3551f1564f45b8bb0a3a168d92129c27c898a75545bc53a463322a4458671329c9a6063a1651885a0a1965591709b20e9794b10b22e9e88da2622e106504458871564dd032fc2f4bb0592645b8a13241122644d9670cb4150304721c15d3d08351ca584fa261969784190720aa988197e28e9084d9521226a87f16e2ecaf04acab32c2fc9915a51caa8a08bf3242acb70b72a440d7911327c29a81a62152a9855a4213e6a885a5e2422864849f16b32c8a8b5a7a4c4244519332a658ca0a9a13eaa895921067354a90912a6979a628e1654ccab08f32c9792314e1fc438af12b2dc9fa72286454989491522fe2443e93a152518438d519c2a53915d1542a54d14913e5351710320c249767b827c5350b15521ca78bb2561ac82863a7a2d69b85497e2565b9a627a9091313a45d0f))))
(br 105
(br 119
(k 8 24 0x136256a1a5e11e8188b12b4457f12e21c5052120a0acb092d11e40cab0bb4cca68a392125e4b42ad2b44c4cc27d2d25e25e9893d2721569b85590e156888ae2264853b1430ab4ac97887276bb89894d27a23c7b9432ee22227d2f12b44c2ad532665e812c8111e54c718632961ac1d4a10fe2ec2f4a91161f49d8ab1141ee2c212d212564445ac8898344c4384bad24f93b1a42d24f95327287851d2f13322243c4d9130da4f8e312b2ac2ad3b2642564cc9f28657c2b93d14317c4cd132964ec9c92f47c1125188991f2ac2249b22217a8785a90621e4543a92d23e0c69788f272538bb099a2628c8a88729654c43d372561cc53847a5e50828d2f14348487838ade44cad30c27a4853b2a64bd1b)
(br 123
(k 9 26 0x258ad65412d5504b20c50c8193e24448d3904b16d4850f12f4ac32aaaa3e12f4ac9f21e4549590529e2fd6b031a565b94d09f57c4bd4b1960b34ad0b09f4c427c4da0613927d331212d65591f2aabf8638811362064bc4ed1f14348c95885a9e1652a43387f43c5145f52f2c22fc4b8751aa43d7f12c26d3709f23c17e498ad17a19c3a87f0621241c84d91e1443887d1665045a8970d41f412c639122d49896e2689b8d52c25342d9392764548783505d4c46552315a244bb05f499a8e6248794b2aa0f8b5a5647c8a8a0a164ec9194d44c256a49372ba25631d1f2062ec8993305759c4ac81a6227690a7a25e256414c595f47c18c2a52b4844c50b14918e1550f16144c13eb089b2729181f48f18e32c4895610231c4b9665194125e4e46a88328e9595b2961069d8aa8fe23e2b84f96e28452d0317a2642dc454bca5e5346326e0ea1f4638812cc24cbb0b75ac29cab12b42c18c3f89795f0aed691f1565acaaa4610f4ec40c832721d49b8b328e27647cab12227c43c9b9d623e9189d97622a4cd0b23d53)
(br 93
(k 6 27 0xfa9686b2d21fc3a887a6e504b69112ba9086712e4cc858cb1114ac2a4a727a4145f85e95a2cc3285392216e71903)
(k 9 27 0x12b42c2dd6b35a23ca692d11625e88953102484a189c92b1068d93329222a8185752b12b5ad0b15a9799710b3ac9696f0a753c2069093e0d64dc530cb04d29c9c94344440c998910fa2ac4988711625e8d9360c64185b9662861ac5987d2ce1962cc4d88329e1787f45442c5f13d16746cb996319650ca78b725a1aa819391264844449f1064cc5191e10b27cbf31c4f446d475540be1fca7a56354a693310222c969212aa20c488ad18608922a2d4af89910625d7f17e5bc9994f27c4aca32d240d1310b2362044989911644c818bf2662cc6a9c624291831d0328e5bca29371aa1265f895897a1656c8893e06392635454a064dd1b14218e518638fe0a331ce30c71522fc5089f2dc42c5b96616e4c8418b32f451c9ba422225344894727248c31d550c727c978b32162fc9b9d620642c358a113215c6a8a909f2f431ca309f2cc3acbf09f206908499c618e5b91e25640ca29551c64cc5f8858bd13e20c5f9111c635442c8296e23cc710315f46d2125c2dc5749f16f2365ea2614e484485131d638c958c732e55a3e1492c220a6392b0fa2c62dc6a99912d64cc38e32364cca304b2f4524b08c76545254d1162b4b795229225e4386392108a2fc8289596e22c5e94d0815245695509a54895986bf8a1a5e4b43e86317a09e6a95246cb094d0921544595514d2d44889688128c1747f2664dd531055a44bd11023c5e94908e4994f1325485d0fe1543a8c31222845a8bf16e09e458549664853d121050d2d2162fabd9524acc393b246a485faaa1532fe48ca932a61cbe96d28e5556120a09b10eb7a7a28c11e97a22042c4f25a2442085d4bc9191f20ab7a9a25a6acb792b11631c51ad628e9984ad6f46c54d696dc25e27c8f0b521c524418a315a21c9b0ad1c43e85193223e3548d8fe25e31ca71530e219cbf83e98e28c6a93d2a44ac5c4a70d65b85e8a909f524718c72cc2b46397e9c89089f44d0f))))
(br 119
(br 97
(k 9 27 0x5746751c55c8b1465f4979052ea25aaa96d0672d4cc92b12d43c22c3988f5141d43490e23ea68aea2a0d2889421ad0e6368a1ae228651c9595914755c82aba256454a5a920ea01234a4217631c9990312b1cc8fa7614744c29d2110e41889a0e12151c6393314697819c6906514e9587313e2ed112742babd85b1460c42284f19227c8a8338ab09613c188da4cc3f8bb1064d8206368672da25a9b8048ea164a68908735148a92f284484a708a31c329712921fc518ba12f284438af18e1943f97a4e42cc4bca184527e4382515e10e5183a94e2f44aca10751cc31c831034ec20d3311523c5d84e8a348450c1d48f12c5585093620a484518a1a2641c739370e621e338a11924448b04d10f21c978a712f23c3b2b44bc50d7f2764dc5c8a3143574ce92d1136844ddc108f6442f4a112d59c9e89ea9a29abc899ad22869c84ad435c423c5b82c95e0aa4f84f94629c5a89d10e1591d45588313e13e4e50315d55c6d1430e60f48a97129a5045a8491421fcbd09f17a56a3e1154ad4914128e2961e8a08e64ec97a4220a47c5192d0da644d09132428791212d26c4491313a10e1fc39c7325a0e65184f16b26d4b25e13631d930c72ac44c4391e27c2cc4d89f0d664d330a70e628c998762824bc9884f8a0afa518978be28a4389595528e20d4b12f4fc19c091c68a84b51311e29c455472162c2a494d2ce22a9884e92f13e8f89592d4842b43b40c81)
(br 85
(k 8 31 0x8fb1644cbb89726e5345b97f1922b4b7889a9656cb1a82524a796120e20644d2d1134ec4ed110f72ec8b843a3615747c8a889ae256ca79452924442dd312c62ec47d1b11f1fc518a59ee2b49c90711f2069b8818f74ec2365d94e23623e5198ea9889917236226228f718c45c51c8f96f1ee2ed4148420c0cc4c54113222c4b9035ac5051313a38c3f8870b755c8b8a0aee29c2b4bb14222e8da5607f2eca993911e4c49694d14747c9b9172ae2fc5993e27a27a8989eaae40c4385b9ee5e45985190347c2ae8f91115a454b694f2925849b93152c45c8997e31c2ed1b42c2429d89d89e8832de9c93116345c1f49115a15a89a36226a089ca2a15e968a38af09710e8f9c62824f88996625a4f4ac96d22656ca494112e31ca38bb2ae21ca78b89492b2888b509727c5693742ce7)
(br 91
(k 8 24 0xe70aa5188b0ae1f41a48aa2645d1b11b274a392b12b23654c8990527a28cbb0b331c9b8b911b0bb44c9b93927a2645a90523c44c4c51b0ce4e45a94727a0661a48312e22c638b913a4dc9b18914e43828d1b0972cc8f92128e3dd2f09b236448a28898972a4459690ba28c318871362fc2cc4d8a32a64dca11722d44509d9131f45aa8214d44ca094325e4e49893727c1ee64896a1e27ca389b22a2625d839a9e1724c52b10f1468d85da6e1462cd2f0830591f5110891361a45985d17a2d53d0c91151749b8b913eba88d873a5a2e28891722653c9794725626c8a9372640972f47d13623c4f961172a0a1627e15e9c91519231c9585ca8218e969311692229085789b226a38349412ec48489a2e226a983685490e1c45c9411761544b85d0ea9e89097e1321142e90b2225041f88728ce3)
(k 9 28 0x2ee21d1727260cab8f721e599470692fcb18438c952c4bc9093127255c9f94317e3dcb1ad622e23697a2622e46c4b0574ccaf92b0b325a5249096929a11503059a5e63825c9787318e12d1b2664849588da06236898599169d84d856cb315c9591b54c4cc898244bd0ca5245c8334f47b92117e5d8d48bd5042cca305fd331432ec87898a3e51843cb31ac28ce322e56450c5194d28231d051173dc2ed1302ccbd46c47d3d22645c8a9491464dc870a29664dd2f0a74b431c2865d9464ecac8f720a45c8f92f10243ca58831c644c9688b58c45c5852d1724bc7197e06b0fa29c448832f52b08f03a8b34142e8bf1c68b89e85744ca095718e28695859a3e0b31ad1b05e9372361753d1615fc63a5e64a1606623644c318ae1ac4188b28240c719211465785751713325c8f8a9045cb34cd1315326c439072be16681820d532bc25d0f0b348445889a8e11f40d3709b1ee44c2453308f28454d37099a2e908a497217e83899a8213a54854a9a5d91107511e4c4b394d20a43c8888b1669c87b94e26e41ca183f9729584d90b10b44c3f89d2a661c42cf717d5ac2446310e2244795f14e4dc95a5e4f8a5828d1f42c2664f93b22e5348293117a12d44d4506b4bc514898fa2266492117e2164cc8f0b910b52c870b92bc44c44d5722c324c72cc4c48b94e4dc42c4189e93929caa91729a1ac9d85f0a31cc534af28a44c908c946c2fc8793b17a2728d88888b4149e9212ec52c29aa5a724b45355b087514ab859a7e0874b51329e272999491114542853709954c28d41064a3e4b93b28e2b246c518972c655ca793f27a204a991128e4ccc722e276539311172fc5d92138ce7))))
(br 133
(br 115
(k 9 29 0x518548b796654c718518bf50c525470bf515232b225c9d8564a29414fc5595f29a5d49da3e27e43c888d614b524a7a661462a4438bf4542cc54d4b1c657c558d54c42e848c8796656c3585f1aa2dc558a717e4ccbf94f1964ecf70b34142a68fa7a2222fc968732b252c9e8f715647d3723626e31229a989672de4dd1f28253cb59431452cc4f853a462364789eaea246ab8c4a1e176a493314b45448c519961492ccf715d27e8297a12d28c8290f27a2b46494710f2ea3acac97715a51c7b9112de59d4327e13e444bf0a694650c9e8f727651c574ad4c447c71a6e25aa493322a25aab88893d0ad2a4558438d64551b16f1334549696327a6598e1572463dd532c689850cbf19626e43850d3141450d59296262a78a1a262865c87b93325aa98a1a762868f91e32c2ed4318e57cba8992665649f8872964dc968b8931574ca896b0a3325c8ac9135fc548bd1675254d0bb4f4524a713d163525570a729a878b8863a864c51b16b45517)
(br 123
(k 8 23 0x30e97a86296879490c64ecaf9332ce10f50cb388f31c2a44d97e54c1d69890627a818a308f2ac1465f8bd1564ecab95911e2cc31d7d4542bab094d0598ad45d2f1064cc9d8a32c665840ca1a2e3543e9762624fcab85b8b35845e8cb5044bc65a6e27a32d1305b18e13c5747f31e44c5149f1524fc1969e92e18ebf96f0b72e4a9863a1e2865d8a29aa18b4bc6aa9229231d3714320c1fcab4aca1a9220c2998b047aa6899671362e4518a494e1b46a87595255c4092f0fe0b9524518d528a5f89ba06292ad881a624ad23)
(k 9 28 0x40c206bf8a723625e4b898a0a8b93d2c648c8885698623651853a561fc548978cdac64f49987313721c0cc932e247c470ad23c30d9722a2564d8c94b49594327a4c42f9335ac8d8cb08f4dc4dc8713d18d030bfa0614d32d050fe47c9ea2e126126b589ba3e15c618d51922b431865a2e21c9713d25617a43a7e0da2045487d1924f43f8d523e25e5197e638ab91611e13d40c4788745ca992b2ac15a828c92de53c45c8713e4fc0aa4b89f47c5186310648c5f94b2cc2cd1321e2dc27a8f94d2a65fc9684f14e1d48d94922248c51863a5623e2ad6311f0c92fd4b0c721c4fd130bf20c2fc9891f2ea50c339570ea27e9e8c72fa21c9594d15a46d1706b095a7a8b8a32264884b4958d52a42ae959112364fc4d92e52c25653a46879c61864f418e618c938c40c990c72fc2fc639521865e89f09b98e5b88fa5e22e8a881a962628286395611689a8e12d0b4a261c4aca6e4ac98a2e1cc4188188f2fc9993d15a28c3f8b914222c5494721e5d82ac9fa3e26c71829d1f20a4f4b3064a065bc5997e17e9b85fa2613e5d84c4a2887206b095715b2ce40d4d2364ec4fd1f14e262a7849a7a14e9b85ba5e16ea58e345c1729f8b72264cc9b85ba2e04999229c6d1769e9522fe55ca19310d64449e8a325e22e27e918ab27d4914b26e44c4c49f1464449992354c17a16e2cca6a7e46ca914652ca984dca91662fd3d0b344450cbb0bf47c96a1e26e2a4c89832ea564a09432924b445d3d15b1669789e84395a29c5989f08e8f8af92f27a888ab09f0c62acbf31ceb)))
(br 161
(br 115
(k 8 19 0x7589d8eb31c4e8a11260f4a48bf24222631c9f22e0af2f54b0831225d8b304f9d62265987f23e20c44d3b26246c6385798613e4989c9c617aa584f9765b83f8bd13a2ec9e84f946264599960bf16e2ed211861768b9390bb244518e302ed1727d5b27652d231463dc244c29764cc45d130d632c7588ba762469c8a08bb5fc2ec4e94b1224e4a4a1e15a29687a5e598718eb0910e68b98e24215e63a3616628c54c9113e14232c4f8b71664789088daba898b89314fc13c8910f31cbd18c1cc8b87590648c90859a1e1fc16caf16e15e10663a3620a4f87592144c1123685720a2643384d13e2b4b69460c71b45185ba962cc4e92615a27c438e309a28c5b8a102928e3e8438a23246a8392ec28c638bb2f4a9)
(br 117
(k 8 28 0x27e47c9798e13e7b95309f48c2669093f23e22c7187f0fa4dc6397e13e57895a1e0c323e4f8b309b31c9ba720872cd4b12321e20c5687d2664dc6189b2ed051765549c9332b24bc4591b23e4dc718af1663243e92b18e15ea993d29a5482fc598d51023187f157272549531c64dc4bcaf13f4449991f2364ac99043a5e81828481a5e44c8f90f24626e5d8c32365e8618b793f2ea5049695d23e40c6394b2264ad2f2662ec8da0e0bd4848d95d11b23e6392b04398e818a10a943c2f44f97625647cc30af1862fd0710f0992fce311b0b948c969031869ca8e21e23c2a430c9d31c718991962cc264bf2069d8c18c18af95313e4bd2125a8784fa8e1134854109f31c31d550ce1526488d92112131c3997a2422f4bb14726e43c7b9414e446d571374c40fe5482d83d27c0f4bd1661eea08992ea276458e34acb7)
(k 9 33 0x1165f86325a4cc4794d196444829412423545995329657c518c31034ec32c618a326c484b712119643c8295f2a68d92b13b2ce51cac830d0f22e47c2755906b54c30c87a42336236b996e2422389da6e126bb838a82126819c622e9f8439aa0a940cbf10f16e518cb31c192498634bc23c618bf16e32c4997613d2360c626c3a89d1062d41ccb730cc722e1465f94b10317e578979aa264438bb41c1268394726e4cc4592b19625e61861a1e4fc8f8bb16e264508b32f40be0cd031760ea64ccb1214ac458a907547c5b9671424445990f27c0a91323546186743cba85d0bba2e9f93738c2a51f2562f48292f14627d230bb9652664f4958c72b247c2ec9584598e26c47a2e11e61891a9a18ea089188f25631d530c31ace314632c828bd2be51c9789f1fc0ae2ec5199646c9194723e54c3f8a91662dc878bd44c22e3253d21e2065f845ccb12c43c9d2fe272595450cb4ac69d410cb5bc126b09760c740ca0a761969b86389b1522ecb905d9526a86a98944c45c21cbd18e26495a8e13626223cbb1261366392f1661fc9f15b0712ec9b8330962bc8386312b2cc8f92f1321fd5305f87d2ce20c3397612444873066284284af0831d42f53b296172958548fe205230c904f97e908bd2562cc4c88723e0c66a89b2661fc978af1931364ec8798e18e659460bb2f49591f1062265194b1412cc5c8d52724c4978c72dcf7)))
(br 91
(br 189
(k 8 31 0xfa599c61c63f92f21e26c2a49591f25e7b87ba0e25e47cbd28ca34ac8889d35e67cc797f2de4c4af92d27e4dc3984f11e58ca99051364bc879070b33dcc708398e6184e4e32bc4ac2d8e727c27cbf12123e29c9f92b26245c8b12f12b25e5cca5a264149e8b311639c9d889a6e2567b89582cc734bcbd28e17a4fc8ba1e2568882cd135043dc97845a56988a99172c23542a50f16117a5d887a9625e44c750b317a2a56b047225211712ba4c44bd2b4e445c1f52b2624b45993931ceb)
(k 9 25 0x4ecab96323626cc711e2bca593f095a8e90843a2e2ec828b291729a354f70358a7112534a591713623cf72365e89591b43c38c9b90713630c878b344c2766191616651c22cbd0c331c548909c62ec44cf722241ce70e74bc4e48b97e16644c7393e1134bc4bc7385ea6e28e90a3621ea6889a2228eaa8a5ace25e27e5ea0e19c5d89793e4b44dc7198e25e7b85e92128e27d3110f0e351c648bb0b34bc4fa2e2962b29e97f1724445d89085262c968ac92d41c4b41751b4e4296368a3b6e98a56758192558931062ecb09ee46ca69312724b43dd2f1132364850f08f9ee838878831764d88d84e9ee2363dd5331c4ac8d86389716aa389b17618e738a6a961748986395e504e310f2fc38cc30f72824bc5f8c71862749f13d0b32645493122c0b34e50f30a45c16c732ce31cae85ab0e11e558bf12d39c45c4f8f717e504a390f5ac1d428455aba8989590f0a127d2108b13d24ca694116a1f49c87a25a21e9093125e38c5f94720ea585e88713a5d82f44fa5e0da95895a422d64789593222c4e47d30a5346a89d2a4eb6244fc898b911219c5183ac97a262828397a20e5395522244ceb2fe58c2991130a5c45194f08f4850f13920c44cf711b45420d3125a05589354c9c8272f51f16b2aa3dc8d85497643c889152964849693123e20d171070e724c5191f31c324878c726c60cbca5a51c3f95717a55423d6b3ac8a8f714620c9c8a726258c6393723e4f82365e8990c65545489d1aa27a899471362e49681fc9331ceb2c647c418ab4ac43c6391b08f39c5094b2266189d9392fd5f))
(br 97
(k 7 26 0x28ce71064f44ba364ec9691122648ca4863a0e15a11e4088940c17c17c40a0e20c7591f2621249d8754ac57c6394e0eb25655c7f24625c8994717632c81a4223e2049f1420c739c555030bb23c31c4927623e3a84d93e284658e20a1102819131963ac739215ec27c53a7e13e1d4af0a71d64ac5093718e25e83a1e2064585b4c738c43cb3)
(br 84
(br 189
(k 8 27 0x11725e9d9372b652c95871a3e18e59895a7e16699847cc713c4c89f09f2ac31c7f14222c31caf0ad48410e9692125e4ed0f0caa1e47ca9a461ee4dc8193d2564e4524d52ec2465d89f2ea5acab91f25e2bd131172468388b8a70c927243c5094d2921145990e44c9084995a11e54c639ee48c8384f52f2fe2e47195329a48c8b84509a20c5088b2bc22e6393e16731cbd14609f24c5e97608713e3688f13a558348ab24645c899210d63e9d629240c5fc5193245c55836a761142748b09a2ee3e89e9921566384c88f2761f44584d2462b44e8b91467197e1663244193928e4148b94d06d4bc14e9d95a10e1cca305b4dc1ccbb0ad22c558978fa0bb45d7f0bb13a83871a7a14e5e854c9d96638d1313d0b34bca392313723e7b89197e41448ca30bd44c4bd213ace7)
(k 9 29 0x18e2741c4e713a3892126e22c879232264ac538af1764f8a12b21ce2046389d10e2462b49c92b27c690e72a6288b8a0a17627c7397a1ce15a499c612b274ab0b317e4bc991490d21c4979aa1022b4890a38e331c53c959d62ec5151b12f44c21ca38970ae1ac5f8c72ca4144f92f43c38d4b20e1d653c4f8831c656c5d8ab08b52ca39ce28e39c40d2f4540e34b4358faa68415213dc5c44bc919ab1ce2190f0c74b4558e30c751c3dcd54e4256819072965348f8419ce44cbd6240da156718e71ee1d6978c18b222e2689322a414a688a8812b58927e084449490a25c80d64bc7ba920e29097520ab68150710f4242b6825a464148b8d205d87a3ac2c8995b4bd03d224524d529a134968718da4ed95024c4f8e71162ac4ca7238d890fa2baa68d50b0a725e8738bf17a3545588317638d211124cc9d94928c07590f2729783fa2620c9681d8b94ac45cbf11740c39c9912b38c908908bd22ea388d8b0a8e3368b92b2ac6d0898e72964b45f8d8aca1cc3392b206126264e329e3684caaa40b125349d8894f44f44853326e4bc9c94f0765f4b390f27e12c5193b0f72ec46c9094e5249185d8a341c29d4b0d626c818b3873a7627c2f8bb25e5f88b93729e54c398f727a484b588390624c1993f10717e9d840d554cc41cab06b2364ed1f21e2ce7398e20e21ca38ab09e1fc9f91721e95834812c6915624c9d1323541a83d1122e255c7129a2fe3e863a5606a1f4558571aa0fa1692f13c1562ed7f0d624c6a88a0735fc558d54e42064f8bf15e29c448571aa24c4d04b0e614247cb38a75fc1e97a2562aa8b88d9ce2ec7b90709f1ac5259515644d5313911b1f4a30409125c83486b4f425e47cc72062aa9193f22610659c4fa2e26e4bd4912329c324a10e72fe9089da5622647c584a743c6d3ad5f))
(k 9 24 0x20e2f232c839562ec3e8999371ee3ac4bd071422ec2ad1710720c9897a1532622bc9794922e4fca78932462ec5097a478204e713e25ca58f709a554839672728f8158bb43c32c2ea408831767394e0933ac4396f13e1d68b875aa622e398f714e2228391531c13e838a72c628c918970c613d41ccb14263c8990f4ac31cbf10313e2ec24c8f17e44c8788b13213e2bc6392317e26415e9792675841d2f17e31c7b89332c0be8195628415a6388d88e12b45ccb15527c9082395e2465e84cccb0669799310313e5ac198a32263588d9562fa41c6591e0663249592f1f422e6381acc727c9189790e16713315ebf88e658439460c727ca704f8d6c986497e15a206578bf192478198fa0fa559d6484979d664cb588f20a4e48d94b22a25c578a32461d65fa6243c3dc3dd6713e1c43185f1722fc4e8ad21e5d84f8bb17a50abe1ee2043490315648c509662062066581fd2f59c1980ea962bca991112628c3dc32d071461aca9a26106918199761563e85da1e18e5984f94222e25e63863a5608e8384fa2628c9181995e18e3584f97615e3e84e9422cc5acab12f0bb18e8b93922248c498ab23c40c558c72fc21c5e917256879d627231c4389599628c598bb29645af64d85792110f31ca08971aa2ace3)))))))))
(br 130
(br 123
(br 83
(k 9 29 0x42c8194b1668b9532aa264d08a7b1a28a9d83aa6e2f5611454ac5151f1712244acb09171422ed5913127e5151914557499813e9186495219293a5616e9f855a064cc638ef2be13e8c849c63a564dc4dd2309f464bd06493e35449c9117226a7226248c5588734228cae9591324dc819192742c2988b70ab4dc3ed3f25612a9d84097a4cc44a422162169d99622e49c3250b0424cc54d2b4f4484e7048c9995d4fc4786b3ac10d9708f28c90875aaa2667d88b8a339c2468c95640c134c911925632455996ab8b39392ee6b4d498d2fe60cb895f16e216878911ae2b42165e89a1594e49f1ce2762dc9389115e5d82cceb4fc4fc3acbd16e13e59899a0642d234942dcbd574b29571365b4af9271462bc4a8a912b31c9095312b45c438479de2168c863a66192818134639aa6985986496e484998ad27612cab023d0b32455996146ad8559791752cc4f89922e26c9990b26e40c508959393bc31cbd1393ec5783a9962166b8958939ae918c61262cc9d89726640c324ef18e9f8998ad39d2f)
(br 41
(k 9 27 0x1a611e778731362a44b8cb17619c578bf12311223c9f0959de4854111f24a2844f87531c143485410bfa564f93f24652c4d8ab1762a44acc71413ac5053d12b3bcb70559de05a9584793327c34c991965545d8b792a54c9f9034ec31c2465ba420bb50d2b19640c93057a563ac408b71522549f8412be2644f903196274870a293f2043acef0ae31cc489a17225623eb598e2ecaa88f12a1329f95f2a640d6504adad1255aca08a2a7a24aa696e16ea5877a762ae9f85ba4632c9b93314d49ca986384b9de318bb20685846423d3d21e4ccb894527e85812a8247c5d8a98aba165945051f2ac2242dc8115a1dc5789a27242cb09262ca2644a88a16e276858cb1264cc4dd0f15c1dc35c8926e4644648f16e1cc4994127c2762dc758d30ee2ac5dd252246596148435c4783f9a62dc4cd0b0b74fd232f41d4595532565344642ccab29a4f56b16557c3487da3e4ec0ea55a4e5542bc87059a565b87793315c4ac5ea4623e42c8ca061de31c8c92320604412af211e4f8b089598e2ec478638eb16649c5daa63bc5b89eaba26992122858d74943f8eb1263ecaa93328210e8f8ab16e1f640cc70c72549885daa623ea289fa1e23e27c3ecbb2aa124998ab15e12a7584aa62136638449ae9585f84e87528ca98bb1312ac4ad330fe938319892c224ab898d23e2e20a93912e5049997a1254e49d9315e42ec4f8871a61fc3889991e10f23ceb15626c1d45d9ae0ea5ca421721261fca30ca42c338490ea1043485c8e2206448c91d61025b85b97a1125d8af134d513f15d4dc54d3313349c3ad2112143c2ec9fa3e28657c85ae218e12750c9b93b4849f8b321655c9c9f632ce7)
(br 34
(k 9 36 0xb339c5b80da568cd204204989921042885913427c3f8359264849c98e2bc4d8970c61024a8550690da2e828c9f12e9b82dc8168424c24c338ef23c3187315e15cae9212ac21e2b46b85519a4085712a2bc870ab1944c80e4810ee1946b8c9081254aa93f14527c28ce719ab288183689a6a839c3916e27c6683292e2643997216e5d8324ad0ba334328b91c4264251992da614a128e9597f1ae58c878aeaae32c99840d411255844faca104389b13820ab575390812ca6449f8c8b322ec5783d362ac8c90ab191575191655c45745752528412ab28996d4284250411722a8b0afa282b683248b8c723eae97d754aa845c559256848c93315e6c41287136aa689c8e716e43c6499a06d595310c2aba254989712c25b4aa8af4842824844cb426445784108faba5c9bd2da554265392621c4d50ef13139c5b8a10b727cb689ba064ac264599212ac2acd30ab194464b90a38972ac264b70a25c490a4a1391464a9aa1212dc51895a32324998ae9560aa9889905f1563689999a40b1a29a5f493892ac24c48c8952426f4b69552b4750258e7132205650b743c23c670e62620e4c926e11e6a877b424844a84c8ca12a5d84395a464a90a91325743287308f152514599713821c9212820f45689712a154bd)
(br 76
(k 9 24 0x950952bc17a409662a6358b29521aa4d86a97e32c508918bd4dc21c250b35141d49f0bd22427c2052f2dc2cc3b8910622bc5f94519a5c8494ef07513e5995620632c2acd30cb2f45c8a111208134cef0ab27c2aceb0a115e6b8939332b25145c819a3247c929410d227c15cab246194b30d327243c938ab0963ec4d8599de3acb723c1de5b90f11e2445f9570bf3543ad4719635c9d13b16523c579125591f0eb48c4bc2f8ae0514e4930cb45c156698bf51c4ad0b0b28ce4acd519a0b24a81f85f1362fc4b88f112284579ae11228ca68a943c0ee28c6d16625c559220591b44ac730ce5b80e6368871969e8810b08874f4488af2f4209190b286b30a7046d4e4a69b119a354c90ab2062dca98951de17e9b88117412b2dc77aba32c398649ae43c488af0ef16e42c8b92b1aa34c4890f19635c5849c959232648da1664b8598ab26e1a46b8d511e2bc878916943bccd1d43bc5985ba1e2446b93ab582cceb12b1d649859a4649c9b91f14526c3b8bf1de16ea38910758b342cc92721666b9330bd40c35cfb0893553f12726e4ec5595327a156b189ea7223e7d88799651ce7)
(k 9 30 0x22e5048f8a92324941664e8cb4849894d2727380749d2ec12a408c61710a94fc738bb2741a85f891154328b93542541dc3f8ef2ce2a44f89510e1248c93ac484e8770d20d70e48148c2444a88703921e2448115a10450b421521613549d0d72045787f069121204d89ce1261364649d12a21c5787f48c1a4b893e0aad0b1a1360d20d6858b91363bc3293a10c2a8a295a0d25d8af1421024884202ecab1a43343f9ce4e8a909406a8da1c83d1ae2b44a8652043989f142124168551611c4c48bb04a0885f89b172104488cb1661265682d0ce1ac5d9890d51a4102498a324e3f8af1345849f334bf274a695506a31c559470822bc4d83987a43c5c895272154274870960945d8a12dc01ca4649c8c8da9c93128a0e64a9b50821242a8711420e648881324254508810ab5145d0b58d740c579710bf18c1896709b5544ac4d27e17e8b87f04f93a5b89f9920bf26ca909d32c2755309d2e41a4a117117424c548af13e21c2bcb72543ec408cb39d6512515631c12635d65204204870871942dd412422cc568951425e8558bd0e717a5087109d204658559462bc1c4738ba1565c8578811411749508117e2e4b7081262194c49521de1fc1cc9510e1345d8810ba1ae32cbd3253d0fb1d61560ee4f88721650c1dca3354176438ab26c3548107595659cef0ab13e358698be1361b44090f2425f47786b0e60ae558b92dc1564f8b71fc504504210725785d85d9393ec5b8af21645ce70e71566585084d9762b457887946274d722429)))))
(br 133
(br 158
(k 9 28 0x559de11e3bd5d12e47ca582acef2cc26c4b24e43c958149ae8b8d72ae26c9f9652be71ca38bb15754cd895917e28c7594e166438638ef176818438812a435cb193f22652c5d8a926646c8f94d28640c931611571565846b98e24ca794d2864bcfb0950c909735cb31721944e88910e24c9f9031463ec9902e89912a2a4c917658c6b88910e31c8199614e23cd312b06b324226a38a31661cc26cc922c4ad0f14d24c1de28c6d1925383a97612b204478bb26e6b84fc8b9d6c585a4b58573bc5f90f17652ca79372c2124a693f26249c5312b34c34e5acef26e1de898a924e4c8a38bb3ecb7024ca111e6b89f94e2565b897ac63bc575ad05992b35c9993f23e126758399de1fc1cc4f09532c2684a8ba4c4c90991ae40d4b11f27e0ce8191725c5c825d2b20634c5c91217d52c958c727e8788188b0953bc958b912b274274b72ecc314323629a9f8a9a4a1769b887a662f24088ba6223eb191324e51c25cab8cb0e62a47d98e176559ce0979924092b29e47c738ef0ca29e4784c9ae126c88410eb07324ca10530824a8368b20da2646990e021d2f19d6511f1ae398e727e31a164513a61ae64849af613ca18649d607326421d7b3bc35ccb1ac11e25cc727e4bc1494b13249c8b8fb1ae13245cb324464440a1e10e284bb0459661a65189994e2ac5b8b08da644324a115d3221ce5085d12e4c8fe1262dc3acc917651ca90b715634abe8671262844c9372a62d2b596d0eb34c54881224bd)
(br 146
(k 8 21 0x2be47c9393b1310392f49d9ce24e7d873a6623e5493725e34c4b859a1e0725b8c317e32c5e4575472b2322a9851d674ccb48205654c44c5713422c20a954c9d4dc1545e475534c70e716e32c939b113b644890d718e4dc58cac9373ec9990f1962b2b48a7a4e9588f8c71ae11e6184f97a14e13e319925a448d4d0658c71ae648d618e50c5fad626eac86b92314e5d88940c26c0d6558511361c8224ab32e1ce4ad1306a408559475342ad3114721c2c2a3b2a2b22685d89610eb588784b30c13a408408ea19a518a906b21c5d8758a321e4484092e07528d4d0965b830d3325650c9887113e11448ad215a28429c9115225c4f89b0fe22c4c93332a5d4d0969081334c91472f4ef)
(br 140
(k 8 32 0x4accc93332a46c5c9652da584b499327e6f44e9a519a52c5da5695a862ae9b8b92da204b296f23652c999a93325e4b18c6b226c4b0b0a176ea84095a0bb57c408ac93e4cc4c8c28da21c2a8c33327545692a102d689114d51c1b41b41e96317251c1a9021aa2c87109d144e89b135213ec884e9762542299915a548bd0b309b877a56ab8cb16f50c5f975236244b0895a464bcd49993122ec2284d7044bd793222f4b2aba2c646c8f89b1662b431d79186224c68d3196574958a99693bc2a4b92c248c665375146aca98d514d50c1d57f17f4dcc29951ce6b87048f8c317e31d591c11349f8bb2da754d699917a574548ad12235c12c3932428c6597517a594558971a652c9d96f1471569999b2c612ca28488ad31c12d030a3aca1a8b30cb286958bf8c728a6b89993754c2043a972a083557d179534b48910e22f24a85d16912a3a82114d6b45e4c92822f4514c48b492a1c4ba875266274a0aca2a531)
(br 152
(k 8 20 0x11f18731c5f503142bc85d9de2068b8410c718d1462b44d14562d0f05d89a1297632c538eb1162cc9190318e1b4b78ea0755346390328e52ca79912ce5e53304cd791ce2f4a590254d2727e1f654c998c71563552b17d2eab49411452862d6b89ad0bfae23bc7da5e32c62c7512f5042dc36ac225eca86a952316514938a927c18cab17d4cc2ec952745a4b886aa2e50ca093f32a51431c9325623eba92317aaf89d1cc5b84e9561225e8bf0fe28a584a717614e0a70e47317a2fc5b8b887f2ec950ab22e4ac5eade1768784092e08b5c49f99a13f17d4bd5f2ea62cb0b4a2061c4959531aa04a6496f49c4ac5e88194e156d284897613a3a9272d63488b9712d643c8f8b70954bc50c9d0ea5349192762439ca10b71921aa3248f19a1921fc408a10d31a4bd12e2541cc9d0392ac23c9f0d322c29ce707f2ec0e54d2a565)
(k 9 25 0x2ca648e70e44f84496e5b45f8649de55c6b88fa1e56cb896111f2d2624b895b2c28b94f0bd48c2ca644a92ba5849987316625c898ef4fc16ea18cb0d75ac5387daae0c6c69134ac1023ecb08d512cb6895a9e112b591f226978449652e425c2a4eb1ae52c5a4ef1612e44fce70cea869993a0ad0d754c7303226c4fc4f0e2224ad92b12e584b48b08b32de164389aa3525845393a1aa1a852cad0d613c1a89594e618638499ae5e4899231ce584fb039b562f49596910225e8991b2465b86a972268134c595f27e4cc3397924654d4313f5ac3bd1306a2e447cfb123584bb04f99640c45ceb0893bc5d8a79ae30c4bc4e8cb1ae244569032a651d670ab166ad8144c73ec49d3b11f4fc16e97a8627e24ca395739c172a18ab4ccac8939452a631c3ecab27e614ac8bb4ac31c6988b24e3ac5d8e7113534659430b758449d531274cc81ad6112514a996122650cbd5045042dd572a663c659272667048792b16d4bc44c5bb522aeac8d50505171564e96d2ea43d6105196e44c939531ce32c5155927e2a48b8d517ab58d08a324e6545592f2da2f4268410e2704b88d52a6284b08ba46c3ed232fa2fe4fca98c72062a48797d24651cb095919aa685cb1a32537)))))
(br 143
(br 115
(k 8 24 0x30cc31d46396322e2f45487310f0a32a45ea3612e1e8618932b428c4e8c74ec17a1d4c329c1d4908731022a4998c72322dc5b1222fc2667790f16e5745492709112689966093276598ce1662dc5393e2ba3bc9393d2f629cc69712422dc618a92ac46c89861a1e2a45b9710c355430c931132cc539162820e64f86198e2b41fd6d0ce244a993f11b2a4fb0fb0448932ac878bf44c90a8e2ba30c4592728e27c8b89316616cd718b09f242998a398b2f4599170ba2427d893a4a0fe88824c9515f2246196e0d227cef07314212a3289d1722a4a38c5a362cd4302ea6e24c5b89995651c2ad111aa2427d91b684bb)
(k 9 30 0x354508711551461a65389d142564c30c310e4645193b25e5d4999661ae4c88c95e46c43c4e8a32545e85f2aa2ccd525e15c4093b19a2869b8b912146c4b96e1aa9382ecb72a42cc4991e0bd49434d212ba514398b926e2749f93e27e15e8b992176b586491b2fc15249c4ea1e464b591b16e638ab05d84c83917a48c6b8b912a2b46498650c59895933236498ae93a31d190af1769895524a4f41aca9061aae35c558bb2aa4f49292f29c31cbf0bd156938a192527a52c8d88b13230c5e86b1722cc4949794e48c46cd717e69a060ba25e5349b93d12650d0324621c5f83396e2bc6491727e43d1308885babe494bb15f4cc2ec211020bd2ec4d1551c430c970b72cc8992729a0b74ecbd8b32a629c30d5f1522acc705493e534598ab24eb6893a0604f94e958bd15a22c4a8a909f23c898bb1724948d8b327a0a95549893d1772cc27d2f22622c9289511e1525d8bd2dca6849c9f40c29c618b731cd308924e9f9f62a609f29aac9110914f45692b2ac2ad170e2176b58699020ae26844cab4bc2acc913a17a156c89660991125793315934c5c8811ae31c4e8b305d95640ca707e4bc288672863a8558b32b23985996b21c1769d93727e1344e95b29640c15d6b25664cab873286192439162a65dcb58c71724cc9b94612544c274bb18e5b85b89f2565543f8bb0d2112a68bd1562cc5c85d89f172144598a318e50c5b89622e2dca10a2ab24ac4389913d4fc6384d2aa26eb58ba13a174d70c713f16e4edb129c31cad25e37a12ad384a9766486993b34a27aae99f07329cb58bb14252d1130cef))
(br 153
(k 9 27 0x31c4ea2614b1ce8ca2e2265e873a42236a982751353c45c7591b4dc45d7b09f48c2968ba562be2bc4dc2accb4650302f49f98e2bc4c889166758ab2ae06b3ac9f9472ae2f51912e11261849af64dc9b08baf65b489a1e16b25ea092521e4c48892349c0b345c909312b25544c93a4f4275032721146490f2fc8997729e30c3999b11249c5786b23658c519ce1ce9093913651c648bd2563ad430971524849191b17e6986a8639562242296d25e50c9f8c915e24e5989b2462f4699f6102186ac9de103564aa9310c62cc75895a4a51430d390c92043ad470cb1d6918979264448d8759f613e1d46191b2f22245192f15e18cd5097a063acbf1271de3345f9a615249c8b92316623c65a1e29e1a64795611143c9791b2324e4a38fb39ca709c9de17aa993b0e640cbc93d24a2e44e96b0ea5345345ad430bd49419d132ee272538af1434844b8879a66191124624c6a8ab17e46c40ccb1171aa1de8c9bd2da2f4a193f13a2fc559d62867d89b8752d628c668ef19628e5e90f12e196a289d23613a6a83a96612e1d47794e24e558539861523eca99270ce4fcb588b9de236618ee07f51451d272625651939cbb)
(br 93
(k 9 23 0x9086994343c43d3712335c44c7d9261aa22418cd72868b8bf04107515cef1370890a6778fb2ac0524883a96e224558cd2bc1d4958bd1523ac3ec4d2ca64826ceb0af2dc5f85b9ae438778b70c943c8d93727e2f46b87787545c46caf22c49c479231263545e8439ae1ae8ba061d648c35d0317223c4b9270b73ec5387593e46c3ad130d734c50d0f1653243557917e2822f4ef57c2f41d5431273ec778eb21e24ce70eb11735c878b32564fc5c8538af22424c511271d44e88b8d75dc45c5e9de1de23c539651a62844496e0d22f4a9075a2e4ac928ab2363bca18d31f6a989585ba3624c2588ba625ac26c508bd4443bd251720ea3bc438891164e9860498ae758c31423ec658a93242dc2f56b0692a4a39591262cc2f52511744450cef39d3d0c345c8990357ca18519434dc4b8a19a646c8789310e21e1665eca189345c46d471a6236819ae1865f430d3f22649445d1b22234ca390f126c5857c6aa1e91afe449de2745489ca8e4fc8c93724a27651830d1750c2750311144c34c932464f81168b913355270899de45c959561ae2acbf11726e54c9189f2ca29c878d52366485e9170d327c4e84a97e658549a113e7d83546312727643c9f06721c558559172222b84f88628a4dcb894127257c928bf232d088888babe618a9946096444b31372867789339d5b)
(k 8 30 0x12313f26c48ca996f09e6b891a7218c54cfb19a4bc639032da25c15a759521d62dc7f043a069386ba3229e4dd0f10323c40cef17e21e13e7d89798e264355550c625c8c8ef20669840c8f18e3ec7595612546c7d9ce22e3bc7d84ec8718e49c5193912740c15c932562dc46d2f1f65e851cef22246c8b92b16e3ec4e4cb17e3acab0d719643c598a917e3bcc9088a2eaa88d895a7e31c7585b9f61ae818564bd1342b2778c734c574818ef5543bcbc8eb12e1a469a222e49887d94261887854a362ac6596d26e3ec45cd71de738618889d6144b70ee1d68989b0961a44091b1669587791e2564bc4bceb26228c2dd252a66b86193f22653c5191b24c4bc4991b58c46cbf21e1d65482a4b73ec0c33ac7d8571aeae86931c2565b92e32c312548c724a564a08fb26e3bcaa9ce11b45c958cb49c16e1e89724e50c3acef1f62646b8a117e45ca98a751c256899632ac31c77a0624e3bc912753d))))))
(br 136
(br 138
(br 115
(k 8 29 0xbb1172369387199624e4f8a320e1467d87d83a9c62ac5f8cd13a2643e8bb2c65b893a9630c2dc9992f19647c618fb2cc49c2cd4b23651cb895b26e4ccac92f2725b492a4613152c9b89898e684419332ea33421d832b213e0eaca8d72c6a0864a7a32a262b896e1532cc9909f26e28d5f1372ad0b1392aa2b46b95f2922fc4395715e20c2ad372929c8bf2ae2046b89ca3e4f44a8832ba0ab1f42ea6226e85a362e2928a497627aac8aaa82176a782ece32629394727e41c4c49ea2e07d4e52f13d2624e49f92f176598a598627cef)
(k 9 32 0x7789e98e21c639332c62b434cab4bc34c9f24e2544bccb1274ec2ba658d31321f441a1613132ca70ef2cc31c4c4ef27a4e51b0ef2bc1fc57ca08a0a7a3bcb88832ea5250b10b2cc34d0735c18e858a19de9f86992b26e35c9d91b47c32c4dd0b2ec35d230cb24e46c598979de8b83bcc70ab4f4a393b26648c978930630a313e26c8f2d631c569a61de5d842cc725418c5d95e1661751754cbd0ef2fc28c53c9f1ae48c5d90710724c23cd329617c5789916647c6687f3ec3bce32aa0c642c16641d4318e09735d0b17e2ec1263a94e4a85990e2ac3322c93e1964c842c7f2a67186b8ee1311d44f838d5d255270a2134254658e318e45c558aa10b12a209412aa568718990a24d8568e32ce52c6597119a34835c5319645c718a70d25e45545d095284505430957444c8bf20e4899225e32c598cd10e49cb18e32564e89783592b38c1768597a25654d0709d1a43ec9f08f35c1562547f45c35c8b89517aab83e96a1f61ac598d31261f67193b05342c2880d23659c28c8395f0e618c7d88a2169782916a25e348aa90e45cc717e047a5e8d9412162bc2049c89d31c4a8a99760b64f8146858ea106638ab11ebd82e4a326455c1d4c71a442cb510b2fcef10b0ef20c5990727648c8ba7e5b8cc88d83f93750c419572661ac6396b0ca41c5384d8632767192a0fe5a8b90538953bc7191b12e27c598bd1263ec990a48652864c44791f22e7790719a0b2b28b312a32c27cfb2742f4328ad12669820c5502a594268b51321ccbe96e27a0ef1fc9d87325403a4389f08a334538bb1ae348438d717431c930872dc46c830ef2650b09f9de35ca98318994ac7d8928c71444c49510b15c35d330954ec1fd4314346c91877a3e18e498a18ef45c3bd0709513e5b8ca8fb14625caa92313e0d6be8592ca45c9d0a1a7e1de9591f14e25e6b9171261ae4b92320e55c8d90e1f6668858ef15a334e3204c3))
(br 158
(br 115
(k 8 20 0xaf16a2744a8c62d4288638ea20418ca350c46c5c8fb47c4dca19762421d48b8ee22e5586495329c458558a71ae43c6494310f2741cc38d4f18e2e49c8a11d431c89abe21e35c648a72be2d4950a74fc4dcbb095534b709d15613c6588b9c61cc9c89c94e2ec5a9660eb31cbd92523620c6b8a991b4fca693318352c438cd0cd43c5d93742c43c4b91721657c3f91b2642165b85194e2a66b8bf15e2165994709532451cab26e106b7806d4323e618539134e41328f90f10b21cd388f9134849b9312b646c5593929a26e8b84c992718a187513742c8d94d2ec21e8594d28e4e4b53bc3bc46c4950b21c3ad071f61de4c93925e1768b89c98e1766188592a12157c931254cd49)
(br 97
(k 9 30 0x34c55859a1e26431d3313611f4e4c995d35c484cd0d725c43ccb11f07f31c6b9213ec264af07da3e8388fa2e2560c947c418b51ae5743389b18e4e49b8fe296be9de29243cbe9bd12e564c688f2ca57419c398c65646d14625cd2805172194c688f2ba5948117513425c6b8aa32418c42d650e65749510b32c1b5551211650ba368551566985591b17234d3907333e508778952364dc5997d2425b88b99a538484ef0811921a4b297d29a47877890a8e89843c6d26c102778ce3864853705d13226d5510f14e2dc579654ac15e4a8a10aa24c3bc9b5ac26ccd0cd1342e44a8b32724ac8989595e11ea18ca0fe2f64d83f96e13677a2e7183982b12e2f6be843cac8732aaca8832d421d6516527652d2b0832ac0a221d650972d44ac7345c5eccd0959de2ccb290f2263348b9322166581ccef18e2565b90f12e0aa1e8cb0b49d04d92a12a9b83111e12c3f82c8a2121284a685a5f45583993a1f66683989a2e4bb)
(k 9 29 0x3bd6328e2fc23cab5cceb1061427d9431021264a86992e1f64e49b13728c8398e0c724c42d3f11e52c9c85726e6584b8839264e4d710b2cc1748591f242216518b3296878498951f65784d8a30d72cc559de5e825c931168b86586589315d0c725ca5a161de5597a4e431c912ca34c6694e0931d628c5786b9de1fc5590711732c6994b15943c44d6f0eb12b42c3189322641c69aa60ae9c97a438639472563487784dd0b12645c24c24c752ba1222586b0c621d531071f655855855504bd0ef1a41e8b919a594bb10b06b15e6b85790e15e4a8859661ae65849a2e1941266b89127245c598b91a6594a711f1d4348bf26452c5f9c655416612a574c71764dd0b0953bc658bf25e0a44384e4ef19b17e8591b10b1349b94e18e18e21d431ae2fca30e30fe07331d0b11b32c6691712e2fc5d8a78cb2365992614e0ea5095e1f60778ea488638fe5946585119a1422e8bf22ecf82e8ce4dc1756b0b2558174bd26c1b42093264844cef1962cc9d02757b12e298718e6594148a716a13a288a119208759413c731652d42686b0aa13a1cc71afa53429c25c479163a82c9412642ccbf1a40da508754e435c6999a2f64e45a97a13a0d6779762542742748d8ab4ac5089906744c418c927229c29cfb0b335ca684c8a734c1342556518e3bc9b97d29a18c8984aa72718278971a65e84e4952ec331390730ea6c41d4fb38c758b50fb28e4e871a9a5f447d650811322749309d2fc47c63a0e4dc31d0f1ae20e44d3f0ae8a14847d9761d613b46cef12143c838fb272594a70a393a9787789c9d60aa1d4bb0e62643f8c71a644cbd15c5ecb38a7aba594504c725e4ac47c47d2b18e398bf0b53ac594fb26e1d64dd3f0a99de878cd0b535c5945e8a126e34cbb42cb7)))
(br 78
(k 9 32 0x5d8bf16619c9396514e504638fb1d62cd0b23649c4a91727e15c42ca72621c6aa8aea8212c5f88593e24a8786852119a28c4988b92a21c4848b2ec25471aca21e7d84b83a88b574c70ef57c12a7181d5313bc38d1704f9de735212462d457cc58ef31c0e56512543c5fa3e5b818cbf18e49d490fb5b42ec7da0e2262fccb09f24e4ad5b0bb4cc2dc1f695a162644788b0c626ca488f9c612e8b87196531c8385a84787a7784acb71b43bc38c3d18e5f44b90721c25c26ccd29c08b5249b8572b65b4ef1c63344a93124245ca08beaaa12a32a16a8625c5f4b7095594558cb1f641c730a19c63ad3305909f0733bc692ecc303988b97659462d1f2dcb685ba165242544d87f41c3ec3acb727c38ca48a1a2e4bc8389f25c42c3ec9731c1c68790b2fc44c8f89097626c519911552cc38d2b15543c43d3121627d273542425b89190f38c28c63a6e246ad890ada29c28e43d212da31cadabe12347d3f1414bc26461a665f413722c4c8bfb0656ca39c627c9f91f1660e438cb716a4cd270c314922e4dd2725e29c1cd1b3bc14e50d6d1494fc9b8ef42c31c8b90f2e222e9191b1165545249f92f07228d2716eb2887861921166a18cd24e2fe9b92f27e246355470e322c25cc709f07547c4593f14e1de85aba1461b565494e7)
(br 58
(br 133
(k 8 28 0x1285e96913b2cc62c8da62c689926649d4d14d31c0953f0ba6449794b37a25429e47ca32ce35db51710d65e89f2de988a5b2221c59d3f12751c9d8778c7196978918e724e8989889897a2ac20d4b1434bca388127692859d2516725e5bc5da62c68979320c729abc8ab29651c0484110e44c9d89f24a48c5e92757d5d1431de1069d8bb21e4dc6a8952464cc9f98d56425e4fc5b8c928e2f55d50428244c97aba4c52b04bd8d24a4ad5d296564c29271724fc6d065a7e2ac9599a17a31ca592325e2545988b07a4acde8a71326943698d2ba099505595b4574558b19ce43cbc96d18e25e2e82509f254634399aa1561ce56ade1ce5d855a4e25e5c487a9612f3bd5952431c32c5d88f12b1464989f2545087d17226443828cc739cb688b04f98ea689792b07a43c9396f0fa34c5d89952439cab2b218e928b3b1252d65)
(br 113
(k 8 26 0x272ae9ce5f4ef2664ec91828eae9ce2bcb8aa65a43bc8b9690a349cb6a9a15698866a920ef11b22e4cc919312fa129ce2ac209910af44d8d1173542866a88121e909590ef2966447d9330a31969388127644cac9234941494e4e7246aa83f85c455a724ec9894d2ba4944e591242778d519a56429a6492a19249d235e42ad651251aa958558ef0e71561ac3690e1de334a70ef2e429cad0d54ac3bcbb1962a809444d270a245c99843a864c4e712a494a393b24229cac98e2424ac5188b27651ca98c70cb45c2a92622e554928b91530fe898ab1592cc4c8b2a9624e1aa9d8aeb1a5f4ac92b2824dd211412a64ac5d84ad1f254278a78fe23eb2895a6e5183695e23612a7395328214e988bba4a142349de5b88f88f10248c538932de2448788b15a264558cd1de524d3)
(k 9 24 0x698e727e278d729245c6693912e2429996d0d750c658b313331c7788b8a716616e639920d329c25c99a4222c8b8b316e14e4a9aa29a14e758b318e32c6997a0c63ec6a9310fa19aa68ab0f43bc658d349c12a6b84a8a6b6aa386994222e2a8cb09ba427d83991b3bc485791232da56ca0955147494c89492f2ac85e9221de41c4f9462e41545b58d4cc142898fb21e28e759920b951c4cc9505556ce711759432429ce713e32c598d3156668778e70d244cad2ec24ca697631cb710e1266b8eb0b73bc3ac34cbb4842b817a3e9212ecab0810bb34c6b9aa08134d5514d3241260e44a9392dce70e71ae34caaa4e1a6254a681d34a2ac1989f0ae1a4488ef192458778911ce21c49ada1a64c85d8c74c434c324ef0bb2dc7393f1472e24dd5512f2be9894e16e17a5d8489aa654649310bb6345654d1ce92831c459a62ac648cd2d62ec9f91759445caa93f0eb59c20cef1662aaa18d31461425d85b8739de3ec69a2616f634d089524a6952107d1f62ec97077a4259c8b8b32464ac6984797a2565d85e8ef56439c5d96e2464c5551591de9f86a8bd15612e5b8fb2be2ec9f89922e17a77a26ae839ca69de156648d521e5544389320e2dc7d95f05d1564e4d32caa58a18b71f6324698b333460c908b718e4cc5984e4aa8bb3bd1321e41d271fd1f)))
(br 178
(k 9 24 0x10e0a41082d13f3242e84503f8952449f8c913e2c8c496e12a3b8b50e72e43484f8b91a62dc9911f0ab38c6589308a1b5170b722e42c9f9552843e831c8119245c35463081144ac9551c61025c93916a1f4a089a02c899694250951b4ae8b52aa2e4989890e6149334811421f411028845254b68730ee2acae8691422e4bb24a5340da5b8e700fd3131c3192a0da4c53f1aa262334ab0912bc2ac194254815c44c5831314945f8cd296144ac95510e5384c45355d08f92a9c95915f29a35448a4a6394b19abc80c34e495095204c72824ac1496a0a2c8829c4898e60c5595529a52c2c8638ca334b9125286564aa885a8223c648ab12646c9c9321ce18e5ba2e24e43cb89530b74e41f6d494b4acac9912aa494989c612a0a2669593222e4349761c857c639410994ac354bc8c359c5d94b30656412a63a72156988a9a9a12a2629398545c27cd30e4a4825445c7f0e46494d2165245c84195612a0723f98e12a264958ee1865a866a7e18e5087d0953310b10b2e21352b26245ca08938738ab45c6494138c38c5589b0d529c698b509f92285959172284398972ba4c44098e0b2244558a1172124bb24a5348b)
(k 9 33 0x1532ae2441fd4315d51cac8b7a924cc54ca19572b25245f88b28e194778b916a27c568e70d2555391312ba2f45a89b2922284099a14e92866afa1022de2e4a495924d4d0810732f48995925e2269b832b4a1026a8b916a25e2264fade1925684bc738b70fa5646b1aa1e8b797e25666a160b712130c6a8cd2046489138c14e3548113e1ac1f45e8cb24c2f5a528e2e438c8f94713e42c358a733416e27c811a424d910692d4328ad25c11e354358b72f44f97627212a938ab1aa29c9192f092484ac93127e064824a9a1746a9212625ac950e4698438ca2ad1f0391a4534535392b24846a93f1c61a455a6615d254a68ab11685827a4a524aa8494978e35640e46b841a8eae8acada24eaa8928a74fc495330d753434c2ca9204d13f43cb314e51c2ea16126338174398cd30c909272b451c5695609a06987e8f955354858485712b250c499ce24ea489da66534438288872da5f4aa9492665344b9862425593e24a554a68ad13e2ac9397d12e174ef20409db5a655212925f4859022acb693329a4e4b90ba9270ce29a5597d1214941ae408fe106328c311f5543910b1a424a408da2b425539262524b51391393548595d1025c44393f03916a192ae881534574ba9c60ba77873afa139174be9232164cd6d0ef1aa534599562faaa83555d2d232525175524911645a8552da30c558cd3321942ea4a9aa1142e8691160723686aa62122b497d1720da5684e463a9a4bc53ae2122aa80e45aa9a1b53f048a721141454d2aa2e43497d3bcac86a8b54942b5492421285985983657cb795b28e1748f8513121aa9087f1922d47d0745393065c48d88326621c129aa0b42e93132a6342454d2fa27eaa8cd051106334aa966124349251722b4559491161f4bb5e450899))))))
(br 106
(br 133
(br 78
(k 8 26 0x3dc95ae216e408c315622cb48a30a32cc2cd4b0f72fd3113240c6448731a684c296d0a210e204318e718658cb68bf2865ac598ab1461562465f97622e0a2b69695c42cd570bb166b7854d23564464930f70634bd2b5241634c4b491b24e21cab94b594c29032bac48a986ba565842a44b23625c2dd4b0911ee29c5591b2c218c5988145c29c9f97e4bc35cc70950b34bc4c8ab2c27da8a12258c5d96b25e28c939952c28988f8a70b715951c8f1570fc24c898e635c39c6b8b721c21c8f8471322ac890a716735c63abe28e35d2f0c725611c399461662dc5590314691822cbb0a956451a1e1ae39c8193b0e25fa5a10e096458b598e10e5b8a32960c7565030b720691817d2b44c1325196613221c6397e1ce25e9590f20525)
(br 58
(k 8 26 0x8791320616e958b922e2f240d192d225ab0839c9527e988bcb0a11b2cca68b72c24c4a38b91323dc4b9172baca98910326245d7d0c920626495a4a2f20f412c174a325c11cb317919239859953122b78bca06146898f71132ac28d2731c082a49712f434a0f5a306d224b789917d2b2978871616f44aa9649d71102a68931315ac9191710e51c3dd6f2262c6ac8990c8a9e9585e8a70da4c44a9134bc2453f574584511612e4c48b89310da128d28ac8da8c8b0ada0b36b4419a52f2176a696d0955648989312728c448b09595744fca68a71566388b90f2642cd0325696b6a0d716e29c51a5a2f4126539595245349706ba92be85bcd757422e968a3923524e70c925692897a060bd5748b8ab3dc2f47b91944d8d081172264368a3a5e574b5943146236b88a1a5609731c39c7ba760944bc5ba2e1a45e9270bd2d2c496f0f72ad3111f56414e1c9531326345c8972e24acae871292928ae91953565)
(br 178
(k 9 28 0xa339c21c5b92a4fc978bf12264c33e2fc7f5bc10e7388609b0fe549ee0870be0a44595252c4881b4a929c5f8b90e24649314b14633815c26c930ca31ca95ac52c5d0a91494944aa4e1ae34c7385498e2dc2a4a5a32152928a5946152b585157151c6446ba4e30c891630a31f6958d71cc514958e301a1949291f1ae4b92349c548d72622544194b1262dc165450e210e28cc30995646352508916122e48c938a9a4a878519066242a5310bd244132549ae36831ca93243e8519021cc1949723c0911125e84a14759cb093324e464d09830a248c2e8c92b24a8bf0fa5d85ac891473dc9f88d97e6243dcb914925c2fce340c2064c8a48992243880da8787f136524252a44ad890634a7094bd05116e25cc49ae3242a5310fa61468481044292c691926228c4894504a8b249851838c251949905115628c488222e42e2a298d27e5b8109021f54d027a5e2dc18c5384f5242c8c92961ee9f891aa629a324a307d0d694e28c811c66448c9252b29587b8b71c66942c91f29635c29cbd20c24c5b8e21a62f49f8c317f31c4aca322449c8b08b08929d170d72fc2fc35c8f88b25e54a0628a224bb0652e44d0b72b21492b254b4228a52d7129aae84ad91152574bc891ac20a931c4a95d4bc31c650a398e23c4c8811ee585591691ee9f86b8c740c564bf04aa8aa6827614c9329a45cc88bd2a43285490230c6249b0a95bc4892f0816b42a4bb05908228d5d15604d1027b8bd1a42e8bf4c439)
(k 9 32 0x15217e8181cc931131a4a68f707f2542a85d0a940c20cc312e22cc747ca72b653c7d8b71c622c4b89b22620c35a54a7e09b31cbf0c71744a84a92d2cc534d720429c7d5e4102549270ba31c6187d0a935c5d8b35245144ed494ac2a4710bb2263dd1717112f1173dc5da92276c49692f41b44ac4d2e428c5392214e20c5995621c4c8558438ab31c8986389128c4ec759ee18e14638d3b116264591170912f4e713b12c2acc30ab2dc23e9d89da7e30c3dd2b22e4185e89522647c8b92b2064647d8710fa174b68d088b5142a92d2ec4b4a2a1e12a11e979ae29e2be638fb23e2f42dc8f0959f651ca90bd20c2ed7912f18e87855a066988c8abb225a425810263aba968990d740c5a52514545dbd095ae248c4993f22e4b44a94509531c515531020e48c8b8b2a21eac87d8290b618c408298b225e2682692e2ac0c6d08ca15c2548b2a45246390f122bc8898ab5a41a45a5a149c4cade3425c9121261ee0e69782b92a25cc7040952a48a9aba25a9f8bf15617531))))
(br 115
(k 9 28 0x48d2109546c5f8558066918eaa38908ba28e4f89d90e23259891a2e2b621cac8a720e4ec9c92559450c9197e5d891854a8e7d88385da422fc8d8a929628c5589910e31c9325e12a1d66b84f94652c28d2f18e1765f8539561464bca5af614e4788ba8623614e90a0e106878408494bb1524e51921e126a18eb15659828d232be7da662424ec6f44ea662665588111221c4792f15d27e31cfb2ea52c8da4e22e485130174bb2f42f4fb24e52c50c4e9660bd4eca90b324c5049f9d617a8d8ab0a713b2ec3f8932ba4384c4bd5d42ec9997e0bb25475a8e112156a992744c3ac488a34bc3ec49c54a2628c2acac8bf2269d8afa5e156bd84e8bf59c28d1911b50c4bc731534cc1cc499d64fc274b331c28c2753b0bb2dc558a09661343f9072ea156498a3b4217651d1b2660b735d2f12531a624da9a10fe2749794e9085989794e2d659cbb226232558c945d1f24223d3b1520b74ed131065549888113b5244ed4d08fa762fd430bb1c417a5da8e292ad8478fe11f2dc5b05b94650c4b1134cca58938a909f2dc2f8810e21fc2f4a71067d83ed3b0a34942ad33292276909370964c48798e18e10e9092617650c9d85b16e52c3f93318e9f85ea5e17650d1711f0ab25e908a09132bc4ed6712f54c879230a923e5d891a7e1024ec9094e28e4bc2f94310f226478fb2dc2465494945ceb3dc56428ca91262ac648872ca1fc3a9430810ea4e4b71495b421c990b713b13b5741dd23484ba96d2ca5244c88725428c38a9a0631d4254c927228c5b8872cc21c21c40a4224659a4e22648c89122176554c8883166166088252da0e45c93123213416459b425248983b2b63ec5589091659444a820a76248c86724e50c3a83a90f2cc5f89111b25c558b58ba24e6491345ce3)
(br 145
(br 123
(k 9 27 0xa9106b293b07f2f4908da1ae2a85d172146488698fa0724a85489b17228cbb0a914334c578910fa26d790992749303f2065f8698a320620c4e8d715e1fc7524e13623c23ca71f612a388af8bd35c418488ea14e2986b9460a61d6518fe2e40a4298aa9ae5785195d13f51c8985b10614e6993205759453838976485270819060fe5393a13a2649d853a4e5f93e07e0725e8a92762044e8a72b20525d8690711d429c7d1032648b91213f13f4ac909267185d88f9371324789b9d624e7d869a264c434d2b14e1a63f89d15e2667185749d48440cbf06722655cb5854a3e8b9564f8a70e220c0d8671461143a8a90fa12a5f8a1a1e4bc07e5d9312ea1b45195e2064089911e5e9464489509216cad96b17e2bca99210938ae4fc5782b93e8187d926112958750af20c2bcbb0bb43cd714313e4e91309c97e558548fe04c889574388bb35c2e8952422e44887d09a2bc2553104ca863a895b1215428c8113a136559173ac29ca48910ea11e908ab2565ac4a83397626ca18bf38c43c4ac9f09f2f4b28e30e3524839031372569784f8fe2425f9a631849d3127226c908bb0eb27c448a32562ca51492941141224bd08313e53428ca95e44844ac8b9211b4b910714e0a64f88f15e2747505eaba256449f61362a63e87f28a17a7d889254b7)
(k 9 30 0x35c152aa9d64948393915620e2449f90f1dc4e90322e4fc578a097a90869aca136ac8ab10f27c0ee5b9d610f254485031d661843c9d0d41f4ad8965d82752127646c5588949c4e421ebc965159224bb156244408ba1a63ad751611a6a58b9049a1e51883a5e14724e2dc479764bc599f61f62722a45d92129630c54d0306a2cc258819462068c9ae14e938839a60b334d0f0579ae3ac9f90f45d3312b15920e5d8879074cc9f8baa422d623d170bb2f22e4af5bc27c699072fc41c879530ae2bc4193f1662c28b8fb1462fd130bb11e0ee35caf871156112759671672ed0314e1d69784f9a61a683895a861fc7d8578bb2dc3ed550c32cc35c4a95343c27ca98fb44c3ac898fb4fc1d6618d745c43cbf47c03a9022558d10f275210c696e8996d29a13aa085f5216844857527212143d591275242754b189102684ac8931f6505650b74ac45d1f0a92425789094916e1d57912712743cb589b1272dc4991f09a2acb312108116e4e89915624445cb92fc4848b8ba16e2ac4d8a7224e3))
(br 151
(k 8 26 0x7da6631c98869a4a50426653a32266938eb0a344c25c46d3f2622cc4ccfb27424e9991b2322fd4910f5c44fd5d03aa8e9087da561ae20e4ea2e28e2fc649391868182e451a4211e5e91b17e1dc34cb311254c46cb71471d61c49c89d12e7d8514d34ac8b827cd31662ac898eb40c18e3ad435ac3acd706993e19c0a4c719259495824ceb24ab587593a2d641cd709d264a908b9d631c565212a65b4b5a3227218e4794e8f86985b936958930e62745195f3160ec63ad608e47cab1031dc538b2a6224240c4898b28626c258c924a4788f92b26457424a5ba5624a819491567d8698ac9f620498826d432ea264b5a5631847ada2062a65e8ab2429384d95e13104ca565343f89e698af24287855a2e1266b93f04f0e61ae548b91431462243e94f2dc64869a1e29e35c930a92bc27c6495f2ac5047d95f47c1123187516f24ca096d27e26443a5625643d4b05ba569c9173acf7)
(k 9 25 0x1162e85ac5d25623c21ce314e5d94b2262fc4c90f23658c9588795220c898950b61cc8c89b2d650ce32043dc2e94b17e2748d95604b8bf38c8122627cb308f2262ec8d9432066181f49d08f29c8d8b3186266c788b21e1d4c70bda668384389d2d62fcd7012c8c9d635d6b14e07521d8f11938c2cc7f14d2ac61a3e0bb10e27d2103f9766185d2ca20635c8909d4cc4b8584999d66248c94e2c26d44588f29a4644ea2624255855875a2635cc710349c50c83aea0ab29d4b0a943c5f80ee5d90e17e558711122426189508710f484a91211744d91338c11e558bf08f03326c718a92ec0d45598e18e3f85d9067ba8e18b226759272ca4c41b4f70558da9089ba561c62244acf75d43dcaa92d26e4fca38c31668f875abe0772ecaf0539ee30c4a9060f711e7593e22663875a961365f82ed431d62ccd70f743c44c4489d23e2fd072dc12a718eb1ae4cc5754b3322ba7b99d0eb4c413498ae2232c297d1322a46d4969992fa2a4a5872174d097503aa5a898bf2aa514c9)))))
(br 100
(br 115
(br 119
(k 8 23 0x21c4cc732167183999a4dc9384a98e1fc578ea684ba8bf2b21c62692f0a751c2543a90605b38c5386707614e35887b1a2dc508af30c42c668719862bc8b09c98e2fc4f8af06b2cc38d4128a4bc93a262160ea3991729a57ca992f46c2545991b12e2bc508a92b212a5f97622e49c92871a361168f8bf2661fc2cc7194e4e42dc8f92529e1c49cab209519a7188b2a42dc598c70baa6849ca692d262719170e222e85a821c61c6638c344c42cbd03996e30c349762bd3d)
(br 139
(k 8 21 0x2b254854a2a2fa988a94544a82d2a436a7a1f45e85d6242a8548c60eb6250713d262da84f4229525c5a105d17aa282d89e9964dc8d94b1222ecb8a8615d50c9b9b530a4b4b88ea08aae26c4878750cb5f53113d5648f855d8917696a162aa1162767183faaa9e8a7a5a4cc43cbb14b6c52707b826952614aeb1257cbd9b112650c488392e24b43129e9571225c5a128aa6ad62ec8f9072a631c1cd1b11b744ca850afa17aa19553620954f531126262b889e87225a47cb593319a52c9b898a3623e899072aa6544f54d2e23a8285a15156904713d29e0e4a1a1618ca681109396642d312ea57c50caf0a195a25c7f0eb4bc49cbb0e241c4fa8211e2821ee38c668c32b64dc56a9a3a90b2ea4cc6855918e51519)
(br 159
(k 8 25 0xb890b2da49cca95525a094a293d23222cb489509eb925b4d28492d25ac8395524a51c9c945594cc88c91f56418eb292d2b227c26b6227649c8d93d5342a432ca74bc2b4369951864cc579b11421f4ac87512222c515651029189692524e47c9194518e4ec8c96614531d4102a5312b2b2971232504bd1231f62ae8595313e5fc8f9271274942453928e1969790703f95251c2a50b46c3ec2cd0b1c620cc70c723661a2a2d648ca096918e3ac6188b2b253537)
(k 9 20 0xb882ca5abd89f246284ad97929e85945143272989330bb47c1d44391315e4cca593d4943069e93b22a4cd2f04d1225b4568550bb50c614735344cc9797922a938478a6a76114398d6902655190a325e534898989ee56ca293d22a38c54afa075232554bf91e25a8a8bb0591768f829272232a78919272324ec8aa6227d41095092875acab392729698898a725d4ac913085b122b29da7a14e48c9991328e50c938fb23e978e093324e4e4f716528a8c88d93315914e92889b12312858c4afa352b88752d249ca68c2a72d084f53122a2868c9a91d61f54109eb5226252cba92f5c49c8479392a65c589232564a6885afa23242c659ee0954f54508d9463dcbb0b392f1ee4e47527a9b8518b313e2164f4b291e515410b709729c859270919463f9591322a42886914224455c288ea0ae5d83993e8aaba5e8399130732dc42d6f23e3dc46c979521d62167d8fe0fe24a859c61d655d6d12d10b46c9793724a1cd431650ad8d69d94f26e4e418d47464272518f728e1d6979694c40ea7b9330a338d4d05b9312328aa820ea1167192f2769389e85ba76232989570fb4542fd1b1434bc22d2d0a923625e8c92d276758978978fe92854c6b1162cc3e8289c624c4f4751433dca0a160ea28c9788717e93aba2be04538d3b28e0ea499650a110b24c7d06b2ba50c9c9d61ee45442d1315e24c5f8e627624c4389d8ea5988a91f1b54cc7b931272a084a9414f40faa087191351d4d0b72664dca193b0e60fe8aa5e236276719861222548d9f617525c398af27238c8b59cc7))))
(br 133
(br 138
(k 8 23 0x25418e538f70a12f48b89915a2544fccd08f17c49c31cf757c31c7d90330c15c23c992dc62c4885b0be25e9995f35c7505d27c3dc3ec28cf72542884893618e8b8ab9561669291b1261ee24c5699617a2b44a93d1666b8104cb2643dcbb063a7e7183496e398478c71322f4669521225fafe6b94e28c4f88f22653c9f96f28a2ae50c6693b29e1d42f8519862ccfb11354c28d271322fc55c27d2f1ae7b8a18259ae40c7d92620655831d752862644d8c31ae5b84b90346c2dc638a713153c244bf15216c5189938c810abaa64b49996f17a2ac818cb24e35c8d8ab9c657c46cbf2d61ae9288b9864184c4f713131c5e9330c632c57cbf24a24a38d270cb46c6b4719712964cc4793713746d170930bf24a479452ae3ec959ae17e2ad2f0cb2ec7f)
(br 158
(br 160
(k 7 19 0x2965749117e45c6185196e35c16628c8129e1cc93098a96778358bd0fe5749b02e8e35d422d5d25c15317cf70e632c2dce318635c52c999de2ba4b89b1462869585f8224c8bb0b33344c4899611d4b32d61c46b8bf04796635c9900e47517ca796e24e45cbb0c757c164248711022453b0ef22e1c49b8bb18c4d84d8970c728c5d0c75944c424d5d2f495)
(k 9 32 0x3583597d18c49d5d3422d2958b2916264598ef22e07420c408a1069494979650bab091b1164fc8f8a128a3585906b0d29882688104d1ac1d097952c683592a2d2ae87b9322d236835b325e81028b92f1744ac6d132334ab019c5ea625f4cc8062565f46b161634245c125a45c4c8ea12f5942c29f8d62ac4c52b1535ace08b305d45c7781d71417a3dda32f20a67584b8eb15d1cc9398e1165f87244fc6855d1ac4d97d594d281d0e20b4a90bd2cc1d58d0913bc8b92d6b40cd1ac8faca3dc54cb322e0747785e8e6574bdb2a25e4ac2f64bc1ccf7704318ab12a174be8972ca638d693715626c60d5d2be29c1cc53897204be94f3bc494398cd58425c3dd6145c2ccbb040a2e4acab8fb29e1cc558beb0622c4c952ac831ca9af2594594a91762c28b9752566a448895a62167584bd0b2abab498d13104c4811345d92b2d25e9792b2094204cd11628457c7528abe85e95944d3b045d7d07a2ed6113f2a44fc95132152208cd0da19a25420ab2164388ac8668952a4ef0e34ac5655d14460c95831d5d1accc9612760da2362694b19a5496b176144558996f44bc4bc9311649c538be9c61fc31c2f5171de5f48f05d2045943d1761340baab8bd6a42846306317a558b495d46c46c96aa62babc8959961526688b86385d2da65cb38cd08e8f8d712e4bccc97d1bd46c06d0f17612f45caea4e2f64b44b8a92a61cd2b1273dc3bc7ba862364accb7045acac887a5e1f6938831963dcb2893abe13b46c6390f1525ac35d272263ac4ec8791b38c49c7f0149965d8ae9ee8b81de2e95d1069698717a57c6b87f28e3ec7b8c754d6104797a49c4ad7b23e12b5152f0ef2f6e094b11728a4bca19652768d831d6114b46d534c589))
(br 58
(k 9 30 0x1032a6c6ae257c52d5314b48c4992722e4ac28c5ba861d6634f71572ceb7835a8eae8b08bd0945852d27e1855749186b16f3dc5fd6136249c32d6904a5f4a7a822fa4b463a262ba68ce09992c249cb48d697a1ee898a097629c5598d14255cbeada174306504359571324b55d30a31abe96d33462cbe9833a22bab09133826c4d292522e334968a3b1a8c8b18504778c62ecbbaba694be88326633468cd2a6224ac6892a4e6145052d27ee48464ab92323e28d4131a1acbe9130ba3342fe5bd4130ae48a12d646c92b2a2622069291312e4647b8cd4ec0a0abab0896aae5fc978bd3327048d8416d452c56d4129e2bab092b1ee59cc28bb15d5b49d9135c462cca97f21e704a79a531a4cc20d7d332615c91422d2929ad6f411e9295324e654ec8110aa164b68710aeac2559191442ec7591f21e5c42e8f71963ecad94f2464ec988bd2064ac4b4c714149c51d5f1472822f49595f29e45c9d94b5a46149d94322e4c4cc8bd2568c91b2fa5758915716e5dca395b29e50c9b8c725625a8b9d10fb4bc4b56114115455d7d1616946549585525a9284a92d334c6852d2d6c4af93b0be9471de694a7a4a5849dae2ac835847afe12e6689512d5ac7d831d0329653c8c9462ec49c928ef18ea9896a2619a44cc29191715fc7d9c51315f53f044d7f3bc494c72ac5ed952d228611eac896ade2aca797d2a6b6af22ce08f146b392f31c7b9190e30c618eb5a5611b2f4bb0959ee9f8990a322c5758d0ab03929c3193f40c40c63ab208b1c52511934a4fd4b10333565)
(k 9 39 0x53820493ac2126639690a738cc69374b440d3b25645c4b455d796542f226aea18eb08b09de4fcb795316e24c478bb01a0f42a86d31a664ae91b0722a466af245c585952622b44aa320654ef1343f8b312231c2a8bb5c45087d2569296d0c75140baa2b8a029d2d27e54c5489308a6640683d31a5749885519a2b44791b5e4ca89a494b48a12da25418d4504428a5d4acaf24941684a12511319a318538fa25e8b93f25624446c2dd2512520c718c730a6253b08168426c511345d492ab25a45096d28a1757d1ad0b224466903176174ab0bb2ea5e89928212f2a451438c5fa7eb39532062be5185d0a92a6694bd0c74642f4939033dca584f95f33423c464c750423d590bd06340d2505e91e5d8a191924a18c5da562ea2561521fcc484104a19ca70fa20c5d8b74c4c19250c725c4d895840a0666831c47a621c46189b0821a4464478e64949f07d09b3347b8a22622e852c6b12628c26cc71763dc2e97a26227c518e32961c45f8bb24428c5b87d17a4ac71a82268478f717e4bcab0e306a28c5d8bf18e4646182093e164228491365042e8498afa5627c0e69897a4645acc708f2a62892a06d20cab09596123ea285ea324c8398bb23631d03083073244718b727626c2e94113420c2689b07a52c488d20ab4c4cd0b08d2265250e565))))
(br 145
(k 9 25 0x2287b92a0e68d8ab0950ba8f9330d210e2acad083276624558c30ba09e439c60aa30c3989f15619c4e4c48da1747f0ee49c7d8cb20630d3f07b8eb5e55322e1f65e89b15356c45d3709b0bd3ec8f93751c2c2a3953684072a69271221b4228bd4cc2f499a3613114e8b91938c0c6548bd13e334bb1751744d2565041d62f48d91e22c408bf0eb1cc3ec9b15d28c618cb0a2a7e465330fb19a43c23cf72ec8382f42b90246c45887132254658bb40c262a98bb4ac2f48188713622c758cb1861fc5388f2ac28a9f8eb20e27e7b8cd13f262ae83dc7340c2f47b9560bd3dca29474ac2f2548b72328f87227e43c5d8d597e1ee7d8911422ac4089b32a464939c6b2824cb31272bcb788b2362ac3dc199760fe7d8cb11911945caa8cb25653c8f8a72ca494c69c615325645cb30452ec9789594632d430a10da1c63dc9788b0734ac8f9550e34b438d65114538d72dc45c718a7166146459332ca40cc30e31762aa1fc5b93716d2acf720624e53831aca206204712be2b88194723e38d790b323e594aa9250d721c898cd1ee4dc2dd414fc7513f2062aca99890fb47c4fd272965649786597e1ae8b865ade17ea2893a26102176398ab1222fc258771552a49392f08f1565193713735cf70a90f71fc3dc9111719c594730f74dc2ecc32364cc9387b85da2ea08598ba91b45cbf38d15)
(br 138
(k 7 21 0xaf14332a22966132938b20fe5d8690752ac49ca70992f4164ad122132d497105912a54850c4095523e57d891562bc53841122148408aa0522a4409410ea5b82e9361521522ec38d45114ca97d1561d435c54941204aa8af1552b49e8911c40b7204938ba2f46685b8a7254568408bd0e21a4a913e19a25462d2f2662bc450b730caf8a08e350d310ac9c64cccd95f1865dc5650325e41c4a9271ae46ca1)
(k 9 31 0x5d5310c323ca1875aa64b4a385b8b314e50cac92d18626ce30a69ee664b4a664dc25a2297e0d2534911312f46b4cd2361c631a31aae8a0a567b83dca0a62668668cb20e9689892d4cc2622dc952365387b8a0a9abe8318ba1c643838d2d5ac3dc53a9612a1c609a5386614e7b9332d6141574b588a8c86388f23611e6590304730cb592d14e49cad883a669793f1431de24e968b744c29d551d40aa1560aa989195748382bb1a2bc5b92d08d8ae538488d230c4dc9890716e3dc9f95f0fe46ca185530a5f4a11d44b43907d2a42a55517e5d94507f1561b41b4a915e087174268630638e317ac48da17a558cd29c21c750e22ecb093b0b2574ba96b28646c838d710e44c7589b2fa2ec2e87b97a348710a74bca694225e0750ba134a7142348bb1261c44d94317a534910e35a4205410d711324cb593f0c65a462d592541fc539531263ac5b8af1422ec668bd0cb1d66b8a912a45849ccb13606644d532362fc6b8950ab1fc838e32d205f8b24dc330934cc9592f17a41c6b8cb0fea09320ab3bcaf94317e31c9f82e9362fa498af09b1968794b0ab0811529981b126052508b097e31cac9313dc838898f71c65d8999ae29a17d3bcb08cb2d243d770e654c9989320e8d846ca716608f32c559ee47c839134bc1b44a8718ea4dc4c90f0fe2bc6395314226c5ccd712647c5e8cb152458368bd1561d4578b33ac570a705d06d2543d29a44c35c29cef29a15626ce313c69c971430ef2dc838a72be134758d71cc50c7790f23e668a18ef2ec2accb30d3d)))))
(br 94
(br 115
(br 138
(k 8 20 0xa38bb4bc994e483a824cc9f94922e4c428caca460892322ec51c7f5649198614548c998bb2cc2ac618f717641d8915d49c5645052332c2a49294107549cfb0ad16e51c5d56342c8d89c897a62272a48a2a2e6949f9270816c4575410fb28e30cc7159139464745310e4224c489928e4c440952b28494b715228c4c51b1254bc9c8b314730c65898ace16e9f87da8232e9184eca952428a7b9372622ecb18952960fe28d1b2824fc65a162164e4988d086b96e8d85da8e77ae20fe10635ac68984b1963ec8b9225584b8821065b8419320d6508a90830ea5388c8a721c2ac7d93e2c651cf70a28d63dc8c8ab2c6598a09712ba4c42447d0762a4ac92325e2849e8a728c41c5195d11b3bc5653f27627c494f72ed7d)
(br 158
(k 8 21 0x15f11f4eceb1462ac659525b444c8796e1ac5bcb28ea1de8b8c494723e6b96b089534a18b391f2622967593726623eb4843a4a44c0ba87a2e8584c50b22e938be8a336e1643595d0fe2dca396b2865649394d4bc35c42c8315e2d541083266216b190f19c4bcae8acace4fca49532d632ca19274e443c4b8870a72cca095d26e49c398909564e4f70890e621cb58b70b71a45185d0ab2843bc9da8a28a8b8ac8aa12a2365b84b15621c574891d4224a915d504bb)
(br 178
(k 8 24 0x2f68f82bcc30870e65d8ab18e46d1905da32be9751596241fd5f1190a94cc6b9411224084bd19152a38998a29412728fa962a623ea291b18ea18538a3a36146558518e64bc7593f18e2bcb717549cc19532865ec9994631c59d0f1332aca39230fb5bc28c6b2ae2a6a2891aea246438a4a962baa0899a7e0bb10eb598f2fa8b854d3149c2961c81cace48cba8d728e28643a4a858b18b7a1e2329c86b13e2dc1cd2314124e32cbb28e0991f4478813ecf7)
(k 9 29 0x32228aa49a90cb464b49851595d48d88fa622baad8baa662628584655944c216a28ef2ba5658912108f3dc204a30f724451d310f72ec2449f5f40d67b83e8ae1228f8a30ca2ed4d1131b5226858a0a264ec50d3132215c9396942c144a094759c1ad4b14b29caf8dba5e41c42d490b894e909895746d40b2a0aba2856d18d18d42cd294909451d39085913574b69192924e42e92f2421e85049392327645d1f242104c894907a5f5a1139048d5d525a12e227692893ada6d44fd911176249083e8d08aaa08b894e242509ee0a3923262ae96d2422dc538a16d4464811b45249888124a1b445da106d5053311b0e616e5587ba8e21c6945d16704a20c0947b92a155231312825b450a425d8ea09f2de59c4aaba5b45d54d152464879590ab0a1b4a929ee3bc565170cb2ae24e92a422821eeaca6628683865a5e24a24a9093325e5389091f1d629c5d8831132f63bc8c9271135045c50b2ac29cc304b0f749c61a461132dc999492da45c2dd2321612c7311f2fa4cc859411ee43c8112f1d645c9d9190b73ec8594907f4cc318a919621c578408e61026198ee485d8a1a162549793322647c5754d46c2be32e929131f65a4be94d12e26ea4a8e10e9c83ed433dc4853314711b29a4e51f1ee4cd3b0a49ee9388f91b24e524998bb3bc2ea7ba2e125226aea161ee4856d092b4a5f51907f0662322da9391f11cbe8ef2724ec5ba82d0848c3ad1b51c8791f0f745c3dd2f15923e32c899695b42a665d712929c8ae97556c2ecef08fab28c8a48a72322ec91a660f71dc2323ba3e32c2585baa63ed4d63489))))
(br 133
(br 178
(k 9 26 0x29250c6b84a9674cc59d2b0d72568c8a2a3e28e24651c9590e92848c95a32a08b491b2329888f89a2924cc959312a632c52cfb4fc282534a389f524ae86baa62dc59d2521e31c9591f08f3ecd0969312312989031569386386390f3ec12e8799653c30c878cb23c43c7f14324a508959522ac25c5397619647c8711f2624cc9288721e50ceb0b498eb5851c3eca9286478892fe53c3a91e54a4a1042797f28a53c8d8eb22e5385d25616a8791f14123eb589305d2841fc5490e0210a2a29766b86b8fb2be4949591f176174b08750fe2acd308d9ae3ec879530638d64784aac24fca096e9e88f89f2a6524a58832465f43f94f21e2dc2dc8794b34c46cc310f3ac49cbb2822acb094627a4ac9f96f0fb17d29c438bd95287865ac65aca097108f6541757f0fb48c43c8b98928229d2717151c1ae2a4a28915256108f2364fca10499ae296574c32c225c8f87f34c5148d95729650c9394112e43c8b96127e5b88ba0616e27a499d61262f6a296b20645cb08872fe47c5b8eb0fe4f8879461264c4a294d29209b4c44892b29a66457d4930e4088cac2049146b6a820a11749393e386b88a096115b49c8d97121ea38539472fe9f8a096e638698b712b32cab4bc24c24e6b91524631863ac60c69585088151c2046509f18eb5827cc70b22843e8420ea0c75248143c31d4104998e52c939232decb8658d322a1fc278651d627c638b5aa6a28958cb0fb4bc939232a63ad3f09327e5042b89b0e65b8a2976176558318fb1561560965a99645ca984a87f31c34c7504b27c5086b94e0a65b87308128c34d231192461cc489762de29c978b722e31c5d8a127e32c43d4f27a4ec9323cf7)
(br 190
(br 138
(k 8 22 0x10e5144dcd320632c3bd3313728a51cc71b34ec3bd4b16b6446547d92725653c8c9ae4fc8b87d97f2c2654519272a645c9f91933232cf72c2bf8971022fe4385d0d67642c9c1126224cc91932265451a5e12e2cc6b8b19460571f4bb08ca5e4989391713630c658b31024cc638831533bcab15322444c8c93e3525aa822264bc2cd27232c48a10ef0b898e51895a4e28a6b89f0a324c34c418d713e3ecb702ea5eb784da2e08128ca90ef25e54c4789118e348979422a65da621ae09a5389129e6442085914632c204204592d43bc4cd2b2cc2cc6b90616628c4d93f16e29c2506714e1745a8d21ee2d64088f27e8b87d9761a635c659521ee1fc6392b1a624c6b9422253d)
(k 9 30 0xab96108253c8d820a9a26297b6a3dc12cc8a922a4c4aba232129a51496f49995f051a621c8a081a29ad087d895aa65a48da8a1a1524b513110611b28caea62b888b3525a48b8b3b123128c8478120c654933534509a10f71a4525c906921c5248112f1eed684c52f6444cc9788151451455d7f1f689b1a0bb514d291b1a54bc409890896d450969146584504555b450425899893a624dcde94f04a5b48783934adaa9626658cae8c70ba54cab9610a25a4358a31494ac1c897931514c4913137684a0aea3421472ba4484b5c4e88b729a1348c88114652cb4961262144322979472324ac62d3714d0344c5bd3622d6b4854aea4ccd0b6a1ee5aa4a28e23625e9592711615ca113608b2451709320c2846188b9ae19c779760a114ceb05191e21c398831162eca709334c20d750bd94f2d252498a8e28c3984905a0d4698930ba3f8758b58ce23c6b03589592623c3fb125245396a16a11e558a224e35c7785aa2e4ac148b7504174b58bb0ab3ac4984911e1cc698b528244820d3b0730fe4d8d32261ac3a8a30890d226c8f0a20e65984496e2683a91713624e1c8410590ea2ac2e8d2584988b3146624288ca1a11ac22d892c213c5582d06a28c50887126084a90a70a9236256a49570a91963596b06b2cc2aa8a11e5589592f3dc2a46ba4a25689897a0649c3ec23cd7166b094104591324aa296e0674aca31270a735c584b5a4a3124386b8b224ab183590609a4889294616b49c5d0b344c5043f88314e25e318ef4ad7509728e0d66585d11720c6b8194670a22622a94e14e75865852224b52053d))
(br 184
(k 9 29 0x5752f5747512f3ec5752528e98897ac2246418b09ee31a878aeaae264af892ad261448c97a9208e4c5752da4fc4bd4511f1431d51303eaba245410ba0823522c90e1463dc899a52be584a994925428c4a92512515c1e8510269764883296a2b41c82d18e2aca0899152176b684a161236ae9b72daa58664fb0f71531f64bc918bb116a28a916925e20cbaa9a6543bc819692a6bf8918c726e655136d4b694b15350424aa2a360778aea562ed456d44b27628e2ea534fb09648d4912529a8f9120f71574acba83dc3387d29e12c438ef5743edab29a525250a9a4a8f9952241a892afe5a451961236d08a492b17f12a20cd312e2ec898b19462764c5030a332c23cfb0b320618c8993b28a28c7d95314ea5863a7e25e2ba246ab8bb4dca784b27e4ec4a9992962464954512f24c52cb717525ea0895aa67b8b091b17f5d4c289baba44cab835cb72ba6144bc75504a986195f28e92831d3112cd08a9a8a0814952b3bd15)
(k 9 30 0x1b1585272965a4ae95f0fe3bc9d93113e4fc49849d4745c32d2b2322d68f893862d2b24e35c99a7a52c9fa5e18e1d41d5611764dc8c93f2dc50cba89a266a9844d753125a4c88d72d622ea993f09a16e9b91913e2b4ceaae126b78aba466144f45ad2f2326243529b85745931c0884b12f4656d0cb48c48c99956196c283d0d89a95b48905a4895b5bd1371345fcb7aa62325a55703aa6626c5189f1762665687d0922444cac21126a4b513d12b54c47c8b91304ac588b1472ac269372de5841e8ad246bab6a27a31cb08f726e2b45d8cb0fa24c47d432de4cc1553b232286958aba462dac2b4225e3dc4bc24ca38fb226ae88927e63899aae4ecc286b89893d29e97a4e48c34cb593d1994bc5b8891469b8b597f1266596316f25e5586597610264c2b87512a1f4418a38fb2dc25d6307f28c3bcab0ab1de5d84893e2642ec6547528e59c5b9a90a32544c858c494644991eb085d5a10c717627c5b87537a6556123216ec298954d1511323e45c77887256684b69752d65a44acf725e54d4511b06931a5a4d88c6b927442841a58d2dc2e893062531634a08551420e4499c90ba48dd518d144998ea57c48d4905514712e1667b85995335c6350f18b106568ea174811131eea2899099b32504d896d292448a097f2a6514e88b733227c2a94709930ae09892620e4b50b791244c8f95326e7445b94728a112e096907262498aea28244c8d91739a674c2999082284e0949072624b087ba321ee928a36845d418ea39255a451cfb1472dca095312723e494635612366b8819471562dc4ba6e26e24c639492a624e5aa1e2c643c4dd752a45d54b03192a14444c69057244438bd9162ac32812952224bb4f54d))))
(k 9 26 0x1212ec6b95d29656c39825a0623623c9b11f46435ca710332c41d131134541fceb11f2bc51cfb4f48184116e0844f94523209321e2e826d3f59533091684c68819122a44bc9388da7e564549192462786b53d24e464ac93352c56427e40c2853d061a7a5d4ae9aebe94e254a0a4214e24e4cd0316e4788d90313e5948788f25e4ac9390e05d26d6b10315352cab92f15625e7586191e29c2a50716e8f847cd68ba23c5596b3bc15e2685f44d27e2dd1b12b2cc5588f0ab07f30cc708748c5ec448a932c2a449a068a88f94323249c3acef16e8984d93728612a9992b1522dc8c9270eb48c1a49ea0618935c4a8a925625c9b95f1895349990746c22441cc4aba2a6a292723e4cca1a4226e8984792709f13c9b93f2325dccb00e89b8aa3f94519636a8c96514d2249384a96ea08a193728a484b5a1e12a28a328732d627aa697d10744c5348f16e27a8d84b3bc16e8992326630cb188f23249c959032365597612b2825b8488ab14d224bb1232bc999030751412dca28a93ac3bd750eb0692dc8112f24e6584798e16f5644f94d0426a4289272422ecb093f3121c8998cb20616b24d2b08f2ed3d17d28a31c3f8ef16e8a84988f12215c5487309f2bc3ac8922a31a0fa3a9152564f44f8a72ec6384d8bb40c4bc2a45732c4d0af14e25e658549d649c3acb704d1fc32c4795616e8f8998659524649387f1dd653dd170c4844cbb11f2545584b1ee21c2eceb2d67789318e11eb2897a061ee40c63913246a18244f749c2a51505d9ee44c4f4eb18e5b83bcbb2c652c978919ee20c8388b12e4cc8d8449861ee4788fa261ee87877a4e454770979de5984990f13e3ac9e9432d2504cb18d077976a6a328b8fb08734d3b)))
(br 76
(br 115
(k 9 31 0x1633bc7d1462dcb39652762924f93712d5c43bd551d64fc2dc8a9712ca30c7592d4e46b88b99608149d431f626683877a5e25e50cf709117222c4f85ba7251ca992727e41d1f10710627c5192f1ae4a89794324c2aa50c9b9de5f45a97f1f62ac59d6311341cae89316e5246592f0cb35d3d16b11f24c21e778779ae8585ba722d2a39492fa28e20c1d45d1396144e5533620baa48a3aaa16e9f88ba1e5944889338c25e51ca08c325a1fcef2921944a93f16a16e579655c43ec2dc9f88f24e35d0b22e4f89f9eea68a70ca97e23e558a317251c5b93a11927c46d272162dc538a348c54c9c9550a31ee25c9793324e0e4d6963272a193f14315554c6b91f2164e8a9a925145749f94928649499849a5a5d41296d0398ea104ba8510e45a8338ca0ea5592728aa683dcae93a5a48795b1252dd7d1413bc1022ca2a153454a28b193a1ac48d391de2dccd90b31a22e8f90f4641ee22aaa9395049188717e2545053d22e42c8792538c3325046a49d08f094be9451c6454590826457114e5985254736228c5b8930654f4a91230a920e57c5b9191172a6ab92d0ba2aa7788c8ef51c3ed7f0caa92b891f20c14654a862869b87588b1565945791523e48c50cfb16e28c4dc999de4f80e64e89709da2a41aae50c7193d2cc1c644855a2e1f4a2a9a13e4cc1acb34949781283b88f9523bca98cd4f40bc24ccb1062ae5989f0da2d2338eb1464e853c9723e4582a44f4815144f09d2da5347784ea8aa58668779c625c8916f2a62747184094e4648986b16a284618cd08b3bc448970c32dc4f8b323d0f0619de276719230594545998d1c11144dd5f0b722c1f4a913d644a29654e559)
(br 133
(k 9 24 0x5185056313641a7e454698fb11e4f8b30891f4c684a88a1fc4e85989724e43c9f88f096946b184fad22829e8ea17527c598da0ef54cd713707323c4f92319a49c898fb1a654c8b0ef11313c719271a625c8aa8e13f16623c9b8fb13f2fc6993e13a6b93d59c51c4f87baa64dc3f88128a46c27ceb0eb2fc2f6b191538c6981b4ef35d5d2ca1162fc538930fe38c35ceb23617e9f84ba4e1de8791512f3dd1709692531a1644189527a22eb294d564a90ac9ee25eb79172864dc0973bd5924a51c698a90da2cce31723ec6b9274ac26c1eea791717f2465644b86912620ccb1173ac458a912738c7791e20617e478a71de3e84792328417e978ef47c7d84883a91e4f4b31471165b858d4d2e21942287d11727c51c778ea1de1758f13a13e5987585187234c5f8f726619c51d3d12e1755912f2c649897a2a07d20c8a95248d130e30b31525bc4f91717f3dc99a2632cce9271f647d2b2ac4bc224558fb1ae4f84a90612c28d1f09eb5a5fcb9051d4b0811cc8196a1d443cb92ba11e558a31472d64f83199aa688192e2ba504c789f12a3343bd034fc274204d72cc1ae8b92629ccd11e5248b93d09f4bc3988b1a623e23c7f0a726e27c2c8931165c4950a721c23c972d62fe4f48196a08f1427792d25e5ac658d313e5bd0f1f62c243ca30872cd590b30b940d23023c4f43cb394509f50427d5d0fe09e7584f8e646cb28a5a2e4544b8d31f614123cd72dc3bc998cb1a62cc51877a7e8985bd59075494498cb1594bc5b85ba6e6243350f2ca1de40cb28b8a5e43d6b14145c2d4d74acc3)
(k 8 26 0x5548c9491364bc4788c8aca0e8187d95e35c878aa96e56c23e8c971136b588c89b29232c8d92f4548991e4da6624c9193d13d44c4bcf711527a3dd612d615708a61877a26aa87baca2442ce7b841ad6958ac847d4746503066986878618eb29644c4995f24625c8194123e1fd0719646c1de52c879712ca6191b206a18bf09e96e6b92745c2dc2863f9230723dc9389b1061ee448d70ca43c4891b1968b851a061a6ad88ba665254d0a18999062ae958919ee51c9391b0c326c29ccb0f726626c75840a4e5acab17e28666a2e23e9c866a1e11743c57916244819c610f08b1cc6b92713625cad8cb2068b8a095b1148d86b11738c47d950fb1de3dd150f71c6a689e84b9ee55843c9c86b10635c4989b25489a665984e84190e49c9693d0da2b28983497e3344a84513e35ca9)))
(br 115
(k 9 32 0x2ad132ce5fc9896512e3ac9e855a3e11f31d471ee2fc7d9231161de7187d88b9c622c9e91f1ee93895056a324984891732c2453f07d1d624d21023c3a9563ac5c8fb13a13a639231eeab89512e47c499060c71f6ab9171575c4b393123e4fc4a8bf42c5acd70971262464e8aba7e22c858ef16a28c47cd72dc47c58cf71de1342b86b21635c4a8a30452dc4bc932cc4b4668972961fc978e327648c4bd271065942b4918d72444651f27a48444cef1ee4389e913262244569652b651c9d8a49c616e49c4398e54c9f9172665b47791f126aa88a8b18b319699865afe0c728c224ab1061ac98a1619a45854d571eeb888b9ae1662aa9987f26235cc49751ee9185fa8e2164cceb1263ec8f93e14623e4b8870ce5242752312a2d431cad1220b347cd72660d632cb187b9f621c918b515a4983dd2125e52452d1f5c431c452b216a18c56a8e08a3ec146898eb2b25d4f717e57c438b7a4632ca48149662d49f0359c67789194b2b28b8ca8228895b4ce98930a23ebf8a4a762424388f9de1635751706328e054c29725648c9756843bc31c9e95347c999750c6684ac9492764c49191742c292165a10a318638c3f8930fa18c8929624428c3a8d725c8b8bf1472d45d099899ac6639272e23ec719232aa1c4b68d7595431212fa514b295b2764dc4892d28e2e455875a3e2b44589f2461ae9993f0ab3bd07)
(br 131
(k 4 10 0x11f27a47d1750cb68d309e1acc309f2ac778f7)
(br 181
(k 8 32 0xeb22a25ca49031eeb888191e49c4d8b927a16aaf881a562e2718b39a6157186b896609f2be48c9e8b930d6108fae21f8a191f20cb28cb13326e32c698c71ee49c334b91664f54d42c4883bd0b08728cbe8e312618e4e84b2a61dcad2aa1030c75fcc31de3acaf8f735c5bc3bc454c30ef2068f861a2610e6b92324e34c2dce31ee1ee59d2b42c65b4e27a2563bd032c652c57c5ca8e1de4185ca6e48c6584e9c625c5fc8f9ae0d729a859a616823cad1461cc6689d12a25c2ccd710640c9692b2463188fa762ac4fcbf)
(k 9 26 0x8f811e758972be8f831a5626c4f44d93a49c5f8b09ae1ee8a88ca068b88f9a632c27a6b89596e6b45f8cb1a640c75a860753dc758a317e1ee26c938ab27c488ad2c656c8192b25e32c6991544c47cfb0eb1210b649c3f88f09626c458eb03a96e558b30c74ac26c450ae8b84e95a2fc518cb1227184f88b88b93619c418e319654c4795a57ca589718e2d49588b9562e49d8eb0d628c69a660560ea0ae25c7d8751724f96331c2242d48f1b427cef044cef51cb717e4bc75a2e11e498718c62266388993a2ae44863893a8e266818d62ba8f87788f98e56862c3eac62fccb0318ad11238c5bac647c7788f5343bc45c8a92247cb18b715751c3bd5f0b719c9185f8b291e81ae214717e4796318e3bc9f0aea267d95619a1a65b95929224444c3347d91f2ad7128a5d4a185ba9a22ad093d2cc1d63dc918bf1a63ec9f1342e4a3898aa649d3f1170a30a344c5f9652ba4fc49ce32dc27cb303a91e4f45f9d616a498fb1a61ee659061de1364f87794612cb784f0ef17c50c9b9670d64c4918fe16a9f84f8c747c1fc40ca32961348a89526e15cb1825a2e4785992e23e7d844cc72664ec9b9d5146664a693f2c62cc8b9721de9e83ec7793e2e45188727a5b85189b9434547d89d1c62cc5b9230ef0a3aba638ab2be13c4b91744c2dd3d1963384589f26634c4b8fb20cc30630b723ca992323e3ec9389d12727cd70d726645c638ef0c29451b4ba83f10e69c8b92d2dc3bcab0b344c659274ad0b)))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000004005000000000000000000000000001, 0xd1048080000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001104004000000000000000000000000001, 0xc1049000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000001004004100000000000000000000000001, 0x1c1049000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000001004004001000000000000000000000001, 0x1c1049100000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, true), (124, false), (103, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, true), (128, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, true), (128, false), (104, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, true), (114, false), (108, false), (132, true), (128, false), (104, false), (96, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2.result
