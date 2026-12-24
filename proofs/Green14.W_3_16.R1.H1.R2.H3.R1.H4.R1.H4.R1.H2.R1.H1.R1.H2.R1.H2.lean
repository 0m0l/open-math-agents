import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000000011004000000000000000000000000001, 0x40100c4008400000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000041001014000000000000000000000000001, 0x40d4008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000040001014000000000000000000000000001, 0x50dc008000000000000000000000000000) :=
  ⟨(br 101
(br 132
(br 98
(br 36
(k 7 20 0x9496e42cba93b19c9784f8760765848d87725e12cab0653840ea728a31c22dcae94548c0c36b575144890339123695909f0da254b78b315e5643489c89525291894822565144b70ed5f42284d1c41c4a4945042384590950e25f43a8c20c3246449290d25145a8b7174094aaa4f8ab28a2dc709121a4254712b257486b3a25248c9d9591da1c4598a7146a18bd)
(br 148
(k 7 26 0x16eaa8871f628c45b3a33c618ab0af2841092f2960642843127a1340d88ba3893e1346746791629c559521425e87288a27a3a8ed0691545955d16a1122d45189e8ea57c618d32361868789e99e2fa1c85085a16a4f4ed049a5e57c998c727628c3296d16a296554af94f0ca5b58f08a7d81125b8cf25e2a86516aa283a9c227a2245aaca0625e81d55d1da3343356d17a645234e44e435)
(br 156
(k 8 25 0x5591319a4f44797114e434ac8bd1072844fccf1a65ac638fb20635c7b851847a7635c458bb1662bc5385199e0eaaf8578b53b440cbd11327c28467b6a8f85e96513e1c50f0a5a7670850a621132ac5786396e2ec5a85b93e27a16889a8a1ee43cbd069afa46c390b53b470a5e16e55c544d296d2aeae8bd04a2caa295f0e350c574b29731862bd5916552c394cd0874dc41d0f1c23b42bc3aa5e91817348c558d2b28e111f4f49592f21a2aa384750b716a768508e113e2a83a8711269884987696e3851b0bb2f495)
(k 9 34 0x44aaa3b47b92f0895148391305d4f43695d2b22f420c5d45d5131743424ba3e0ea7288fb5a604aa9755142084d30a6b4be81505a1a4b28452da7145d87523e3b49e8e55643595d28423e5148927a1d4768bd2b2a88a485092a44cae9514341456759f36a112b984d08a194358ed1861b425c8996e33c174751562cc5e95d50428a2e86919e4f4ae8ab12a5489589513d1d447d5f08f0ea2584a89f3322e93b32236244c7296d2844ed2313d5e4504246a2b62644ed09e9422a55911f14533d0d2ba1daaa818aa213e2bc6189796e12a55834a1a23e5f4459522859d1c41c2276a49ad2fa1459d1527143a95d27a8785541c4ed0bb2dd412ba4345490b14e4bc6790f17a0ba50a360a12bc66d2309524c514bb1660cf27c5586d0cf24c2688b276254a917546c538508c23b4a18c30a115633c8596e0a147cbd4c40daa49410a221c4f4548cf15e3349794115917448c870a2554a8887a763889e8ea3843286108430c5d4b719e2acb512326235a9792b04a564aa94516e1dc3d88d90e5444ad3d12b1441b5411ee09a1c8cd0ca18451442c891ae3ec268a1173594988a2a061862c65ba363dc46ccf14543c2568daaa262a885ba7a38831ac1a1a0f61c44389517a30cb2a8a25ea48509c22cac8848d0f29222c618af14646c8916552c48ca09455b4434f719a0b743ce505ea62be8919c51763347297d266595590f7145225511451aeba85490f4f42768787b2b22dc9eaaa2e8a289591b1da2e90d2d561))))
(br 114
(br 102
(k 7 32 0x9189b252134b707215c9d8c711e184518af14e144348891b61d448c4b9512723ed652ba554a687da3a5b92911223e43c47cfb26e48c5395a0fe95849a260fe4d84ba3621648cd32061d41231fd0b30c40c8b05398651853891a52579322cc25e7d8d714e31c9997129a4a48d89b2ec2965b94d41c2bc12eb795a1a4368950ea2cc539851262ec8e90328241ca493127c30cbf04a9262b48587d98e55959)
(br 168
(k 7 20 0xa294926225453a1e41c978a490e19e4d8b70bb35ca095910f21617e978cf25634c6b8413224c4718db28a9485e86d8a32644a8af48c1f65a9072165246b9310e233d650fb4742649d8cf0b71742929e95505e8fe5a85505a1c48e90e0e2ae8d72868f8474992861c44a90b1d429c61)
(br 94
(k 7 20 0x2d647c4c99e2e91b1f650c33c932462ca4f84fa260932444d93123a564c715f41c31cd306b25e12cb717e23e2165b9892c25348d8cf2724749590305ba3e838bf2b24384c8c329c4bc44d232ec2441ac5d887a621fc498ba0ba4d86505220c108992c2284539522ca12e2c82e8822d42a8879860a4065890c26a49c87da629482dd3d13f47c5495d0b229c918652522ecad)
(k 9 37 0x2be3489e88b1461763d90721e2520af174b729a41c4b8451fc2ec949ae20c5080fe3f8d72dc7147c9586320e1143b8b31061ecb0932548590991841c848c9f1d42522846924c07f264b713e16c2490f14631c598610b71c6578be11624c5d8b30c21ec4d09f1323287187d80fca91a44596e12c9d89f0921945189918e0e4308752041d4a70bb0ca2545f8579324485ec6b92b23a514c489f1422244f50321e548ba97e2be4b8a313229c5989495e5b4cf06793743c8390324646c9989309f2ec2486114e19e328c716e4d824c5d84508219c5089b12e549492564dc448d322628c638a71662824aa1611f17e4f8811320992bccf26642c5989524415e4c8b308a33c4484d146244408c721c2ec6789b0692dc550970b7136638da142226638af17e29c6b89da0e23a7187193348c9495630c23e30c71a524ec47d0b13723e4c4a09460d6be8a5a5625430c9d90b2c24e4bea261461fc578bb4bc5e5b511f5d447d6d34213244c35c1744d2162a52912f4ac9d8bb13f38c81853a0e2525045784d47c43d494f49185b98127a26c2a9491521025084a54d134488892faae95a2165249c93125e47442c9b0931324dc619074cc5d89895925624ccf099aca4c48e9456342a84490b10b1d5b503a9220ea50af22164086d90b10b2647193725e29c5da8613133ca9015453922bc85d136584448650da2a42046911f1d45688fa822be9c87203a0e45496e0c71426d8af20e29c5d91f10e50442ccf1520ba5b9610922b4368a69121b647d391344cc9b9c527650cd89a1272474cc8a6b0a5e453475312604be8a6a7e29a678ab2e221e4fc8faca2aaa094525e4c426ca94a4b5))))
(br 90
(br 125
(k 8 28 0x29a949591264c45695528623c9f9130cf25225e23cac9632ae8595f10b31c53a1e25e10e6797625e8d86da464a51d2ce53c2a8430ce22c988a712f2ec918c711e1266788ea6e216418ad13114e6685d8be2966196e2461865b8a72bc28a979232ea334a5a0e21617633d5f5242668e9292924bc8da3e2520db4a49995923e2ec7f01ca524743b9af116021d292247f18619c3b8af1562787b2ae1b4474cf12a0fe2ec8788b12a53889a3e5b85852f23a56c8f8910ea4ec9f96d24d3906d09a0fe3aa1a09b96e48c892b220e499430512ec319630db16e538b30db42c42ccf17a2525348e885a3e4ec9788f907276499592864386790b30d51)
(br 103
(k 7 19 0x4cc54a5e53c5450711b134719032f623685885b0a26eb682e8751325b4435514ac41c8915121e2a471a3a0ba20e43cbc93930aa691d4a41675353159440cd194f1064cc618b329238c9b9da47c12f5350f2962bc2f96729e21a8f90b10e20c47d1d10726e4c485881266474e316123a7b88f91b2ecb7)
(k 9 34 0x8d8871566245492f28a94899a56524988839da564a186392f2622f443cb710e3b50b10b40c42c6da461262f4bb12f4348e86386da367186d93328657c958870a0a564c8b720e23a9b88e97a20e558af3dc4c4264aa8c315e38c42cdb1d4839391315b45392312b4744cd0d0e319a30c4ad0b09926d510752ec548af84890f534959551522684c88125e57c8792323a1392648e86d102a890d2dc2725ea8a1562262ecb71131222ecb890f42c4bcdb29228a9189ca562a4891dc8f86d9310ee50ca48890922b4baa16564a093917644c8f8ed554818bd10e17a5394d20e23e9192f0db4348e8839c60fe5585f8ed10e3188f8db15642c869311527b83f85586317e4c93b1865794611215f2666d857d132ac3dc531062cc7f0a94a42623d8989564d82bcdb25e25c839371665655103f9b63b8548ba11247c4d08fa66538bb09b0ee29a549c605140c1ec3ba6620c8996f2b23a87689907b2442597a15225e4d8af08a40c4cd5f09b2f45993715c1563f8ed08699a4c8e30d21548111f25e31cb996314e2ec418f721c1ee2a48f85347f2644389b2261d4db26e0a91ecbd21ea181fc948e32fc8798607ba9a898af28220cbb8c30f74fc6d9390b7a668394f2b201f2b2a294f15a1ac479752869782ec354344a4a189615f44c7710d47434a4a41f15e5e4868b1a3a8f8a190721c41ccb8c32a222cbb95f0964cd3707686a4a4254a11022a43488920e4bd4b2dc2644387519a2fc8393717a26c6194617a2ad3b08914d2522644c4ab1865688faca23c818a30489ee3a87b97610e418a71292fc29d2b11f5244ed7525e0c34dc9794f2b65944891f2b250c9594943c3b51b42d7f)))
(br 162
(k 9 35 0xe30ab33c5d90b286b28112520d49683109a674ba94d2a476825804b1c4452a4248591da544d70c231c4b9292dc20c3916629c18c2dc33c7da3a44c0aac250498923252094959523b45d1560849c84904a8495849c8da29c2a4b31a404aa3a9e8958cf1b43088a4b49494d1261242c94904a70821e22a7a1522556518e544948ed022c3f88a5b8e30ee2fc958ba1522fc638970e2418592644f85d85d87318e20c4f48996e19e12c930725482d09216e3dc498db5645582e9322cc4a99d2ea4085b9292461cc5588b18e4382e93605d36c9105d1764484398623a43cb09591264e4b893b1422ac4f8150421a61a8cf25217c458c72fa5346183909a244d104386319e2444593b1661fc5581a43895d34a5b96d30a4ec244ab11d5f4598351b63842ad7525a9e8474bb1565f4708914e4a687b8184c71f641c6993d2dc34a520ba6189c89a508390e28ba5349192d2565b4aa95d2ea614be891186524558490e25c4949122fca88ed15417610f204cf13e5aca92561c21a47da520cf2a55905d9524dc7b07b19e41ce312f35c9188990f09f2ecc711325e4a4a586b1c223a6d8bf24c0d4390c25441c2638cf0b219e6b84927252cba8a18e11321a42c8932fc891ee152474a704c97e4a8870992525444f8871ee598c31da32833c4518e4a47689f14e22c3685342e90e43c4988f0bb1ec2ec7f08708450c8b03d34c188418da12a20c4f50f1161fc478a71da3981fcc71a60c43688b1da1cc992844f4492a2087254d109c92309642cba8418ba0c45846d072104a88ed154a68491324d82162a9426186389f1161b44d84c9a61a4678bb0fe328368bb21e70815559262524b493b21610b2842c83909a4cca091d2b2d08ed13e67444d4d36a634b289905548c9109e84d1a44191d1261b4878390822841cc212524c4538912a4bd)
(br 170
(k 9 25 0x1c20bf24c8389f0bf30caf8d71ee1da6395a0bb174d10f75f421e5dca5a3a34c8691b2264c4b70b710e4ec31844a1630c6889b3349c85d89c96eac8db0a1204384579410838fb27c53abe2fc718bb55d3347c4756b1ee41c8691310d46c9c9310894b4154ed12d624b70a1122144708509b6ac85b8a093229c5855f20e2fc2dcf70f72842e8ed10f226504e15942643ed1d25a38c7b90f2f2594ac8690c2245710db26e5849c9312665ac9590f20e3dc8d8b28a223aaf9a231a1ee47c8e8ad4f49592d1125c4a908b1522ec3f8d30e628c9311f20e55cac8911422cc264a90db21e7093317634c768f74ec21c21cb70a74f4598d114217e5d85da9216e16e2e8e108a4c48d95a16e768769ee17147c7b93f2ae96a164a843c5d9031ee8e8618ad27227d1321a1c642d1b0bb1846d8569664c412e898873b54d1130471a5284968ba59c24ccd0630e4228490a21122c8611371a412c8129615a7b8c49a20d29d9390712767685696636c61a5227e43c57c9492d2bca1853a061b644cc71f623e50c519c634c284564af4ec46c63868a3e8583b887942334bb1da14d36c244c335c3344189715e43cb89770f6216b58b793212c3b4b598610b19c76a7650c43c25d0b24c11cd72b44ec2b4a13dc75)
(br 178
(k 9 31 0x4f4a092d25233c4b46717a1dc8d9571295741c44894625c30836c711223689691223a17a4744f95147cb091b2461857514e0844384913d09b1528e92914116429c2ca5a27a48889264a4833c912924a46d9a2116618819330d8a7a21cd29432627b87ba165243dd4111d46cba92d0bf1262dc5789d95226443d1310f23c25aab93e0bd5acbb14946c184e147c43c57a464a89687111212d2a4c710e36c4c8ed18614668a9a11f27a1422643dcbd474a493122646c7692a1a26389f8da34c268cf4e448c508711232649e8cf1861425b88111212a6893b29a4a4a8a0e0ab1591ee5251f25a57c8991b26215e9d84192610f27e9e90d2924c49691b11e44c8387a5043ed2311f27c41c9994322634c818f72d624cb893b2ec44c5da164a92929a1342e99a10f4744c4a4a66286a0887a7a18e255031da2864cc8390f3dc5842a4b19074f47b86d2ba5449ca261322ec9c8872444b54d25233c619ae14209b2840949127623e969b61864986791f42c33c498612ec2bc85a4623e4e49992323aac86b8db50c244810579424e44a9071c2448518a695e4c9510a112635c4f9a6142246699130db50cb58509363842bd3b0a72c25350b0d1224284bb31c4e427cd30c350c2287f2f221c4a8e121627a1c85d2a23683689215e14e9191f29a31c1fc578e22249490b0af27ca184c9c217427a859861c2ac8bb3342ac678bb2364a48f97727623647c96a1657c42d232a21ee6989c9c212a348a72c216442cb097527243c47ccf1f60ba838c4ab21ee698879c2508492f475)
(k 9 26 0x3dc3dc8ea3e1434acac98913e4cc5ba1616e918918f735c4e46b9f60b717e42cd111d26e47ca09eeab891ac225a5248f8d141c3b436d3d2925848f0ed46c19a9e8b697a8989c8aca7a48c709612a252485a1e23a35cae9392924c4a694123648c9d821a8e9311f646ca10a14f48989f4bca185389b3340f718eaf8af13e2ba98971126524a08cd1fd1f0e323e21cb19133842ad5109927a85844c252362262e923063474408768ce4b49d84f9c227a538709c62265ac4f52f42c42c91a8621c268b59a21ae2a2334398e10a65189b10e1548d88b14e4995a1362440ab28cb193d2855f12e22c5394127647ca890b33c47c10e8f850a3a44c8d8fb244a692313e1a625a7b9da10357ccf07f29c3dcad0839427095114d1ee4ac9692319e29d0b0c2a0641c769511f634c6790b164284690925e857d5715e33cc32569ea5e318959c621c6885d17a24c40cbf13e0fe27d1f09d9eec085e85d23c25a8fab223e57cfb12f21a5b858c6341c4f5410a348c8d82f4bf23e1a4438cd12236c6995912e2dc4f88f23648d0b0568bd4f46b82511238c8382ea562822b47513e624d691b2e221a9c9232b2898838a12fe2264bd3d1b638c818550f72f42b50b236142868509691165c4c488124646ca893915a4c8b5b0217a8f89e91e7692aba929)))))))
(br 137
(br 134
(br 162
(k 8 24 0x42c2a8ab122a08b116a9f91d0bb2dc184f32a22a29b8308ce27c27e719a218e18eb19b627e2eced0e322ca585f97f0d931cd30db31e4fc699514cc1b24885599a57c979f60bf4fcc30fb13625e398c30a6962244b68cd36d0f0e316227c5d8d908a34cb491d1da2aca68c511a4cd2b04ac6124c1dd3312b5ac2043babe2a224d1d2b20ae57ced0af9562be858f310f2ec8d0f313757d7f0bf12b2d49991d11aa385fd0f1313ccb73dc147246b98b70c26289508a1dc4885b9b20b74fc990655444ec8b2562cc34c5b9da1567b81dc194995e4c2811272104b10b31626185882d2ecd7)
(br 142
(k 8 24 0x4c4998990a951c8f93718e2dca585d0e26c4e2863a7227c4e4c2ab25c4b48acac21793dc24d510b12dc5d8c713ea68719394bc5442fcf70f74c4959430bc96a9f85b95734447d2f15136c6989592f3b41d4c31f6ba84a8499b229a549ae1e6286b587ba1e30c38d1b15221e7d89f96226418636d512c26c5330e2a6ea589f94721e5447096728647c9b9714ec1ee2ac408db15e2845b90a3ec4c8c31a22ec58a9a0bd2644a89108b2a47685fab23645d86d162334655942647994d2c22761dc5b9ee0c25884f9762767189bad250c1c62545aaf25a52f13b25e7d85486ca6e1c6d2aca1612a44c9711265a414c3baa22be959431c69985f8f347d55)
(k 9 30 0xea0f7256c68a92f250c9d89f07531c3dd3710b4bc5790a30a555a119d256a8848a3648c584e31761328f8bc8ca0ea264950e29ee5544f9432a22dc7d9692ba2fc6b88d3b42c25a8c2b8a264d10b56c41164a85ad331f6548f32863442ac9918618e5e95f15e0c74cc5793f0ea3dd3715f46c5f8ae832932114264850852f43085fb620ca719550cd2551f594852b246ca89810cd6a4a19712be1da9d8350ba1d4ae96d11a2a45e8b505a0e2209791b513f55cc28f725650c8d91f674564389c630a1c4cc95d7640c2bc93611b674e131443c216af8930c6489371a731c0ba6393e31e798879b630c43c6da363a24cc639652a23142aa8e256578a38b105a98eac93709143cd28ed2ae3152f11b18650443d371ee3cca396e10b133314851c61f6978508e3154ae8b12ea614959c210a2665947b92b2a44c8ae9626b82c4769474acb295f13e35d6d534504315590f31aea389d92b5d46149591a1c68d8958e318e6d85eaaa1e64d830ccd15636cbd93b17a9983156d534136b692216a334588c3276565430db1ae38d2f1a609533436499162564468bd1e6534b74e42769f8384c70e3244578f751c2147b8bd15c3dd5f0ed2ec3dc5d8ba96e254f316727e55c2b94717a3846d88d4ac2be3a93312a28c468fb27c51c769631b229a639391ee9b82bd3f16e28e9c8ed4bc3642dca88a92d63ecae8c31dab29ae1b229a6b8bb1e63dc46a1e0535349795f21651cd09790ea6344d94327e1ee4bcd093b31a9c8a6aa2186ac8a8baa10a2d4a18a90852354105ab4a26d5d1a52b260454b521363846c8a1272da835d7f0fe46c26c615944bc7b9c61862d57531531)))
(br 142
(br 114
(k 7 24 0x10f13636c3b91f25e23e5783598e50cb51a613236c578892a41eccd1792ce6c4339311c65645491a0db2bc448970ee7d8b589310e3ecd7011254a52544af27c1365aa660a124c798f729e57c9989f2cc3342bcb516626ca30c70873ec5a97610f0fe15ca79ee29e438488a1a8e6392325e4a45d8998c747c7d97a2662fa4c92915f26c4386b9f627c718af246558578b530c28c4a8af1764e4699610e21ee5489f19a2acbf)
(br 90
(k 9 25 0x1464c49993f12224cf71b625c919ab1670f33dc9b09b53c3dc7707f21ebd84da6e17536c438e31e697848d6d31c3dc3cc6d8b12768798b2ea1b63dd3f0f721c24c7b8ed2cc19c3b8b12eaaf87b9461b65d52f0598cea7a3219915719c568a106124c3cc990f76c4164ab0f61269487b98e1ee5e8618af38dc129e2d62544c8ab17a284a38f72aa48ca88f36ac38d2f2dc25c4dcb72523b49994f1b6a18588bd18636c5b8f310e26cbf0f727648c5f8f31b62dca911b0973b49983516219c3b8d90bf0db31ce312926650c9da1e1792fd511e655c2c4870558feaf85f92f266364af8979c6a384fca7a6e4bc36d0f1470d44a4af0f32644dd670f322c264770e331c558bd2be5b86395228c57c5b8ab1261e64d8a3a562f28c85b9191da2ad3f0b321e19c4da66122548c38ab4c42aca313326226c773dd7f0af08b3cc558891262444c96d2be40c2dc972aa1b6638799512b4a7824d7f2b26aca78913dc548a30aa95128e594ac96e718bf47c2bc63c79833a5224c7696e23e9193327621e30cba91f2062454708715e43c8d8514bc2bd6d0b72526382ecc72a4fb)
(br 162
(k 9 29 0x1a62be35cb70b72a42ac9b17a24419c970b72ec2c43dc9921c2ec9f0bb1ae7d8999c61b2264308fe25c6d9421b23b87109922413c931361420d73b47f2cc2325592207f1ee4c98e0d92647b85e12224c4b92a13226cbd0ed27c4fc7b86711a5549b9470fe156978a616e2f48b04d9ee2cd0f0ab17a61c3b8b70fe43c1fc992a42f4949f64285b90f30c16e5d89f1c66881e66696e16e6b88b0ce16e3dc9d92334c1564c88b31c94834c4a9ae548459332cc718a79761c624c1c97a04f25e4c90e1321569988728410e97869a6e2f4599a21763dc668db43c1a66b9f612f1a6438f70da1a4b09da0e34fc559862286c8e317a2ac5d8b11a23b4bf0a91ae0b734c4389b09331c24cf714f2cc6190f2642c46b8fe2521326c9161262c44a8c729e1845984f916668549f612e2445e8f31ae21c588f72ec2dcc49da10e2ec7989f1222f461866a1e6885d8b728e24c618a19e636c3b8e31ee5f8ca1a212a5b8fb11616e5d9510b589b3dc918e31561269789f1f631cbd05b9a26c8879861b25f8698911393dc9f92f0922fcb10fb2663dca89ae3b455)
(br 170
(k 9 29 0xf30af06d126184b12641624c9423dc2fc6b8bb1ee132509160b71b4a90bb116b084997a19a5445e8a1176c48368669325687d8991124ec9f92b1572864ec44947256a78265034bc8d849a42ba8368af0a32fc2f48b2b224ce30bd27a228999512f223e578cd27e15e4c91b054a3e08a569161840f33ec4ca3e59823e4c912508499861e625cbd1a615a2dc998c338c19c35c8b14638c6992f1221166391f2366c82a4b719a14c3b8871222845193b09b24cf72141245f8a312616e308b31362ec128b13b415a206518611f6a189b09b2bc57c9f0d71425e43083d384384569761c2638508bb24450c5d8bf1324a8f70a134c0bf5e4c2bb25c4b49591f61841494d15a36cb10a309913e24c5f85110230cad0632c43689b1c234c5d85887a15a428f70c2a882c48113e1c450c9912615a5f84f9a630ccd1590f61363ec931865e8ea12636c2249713e4dc2910a35c639f616ec38a8ad634c1cce307126c4ecf71662fc2ecaf1595e43ed432be12e5b8d71c2286368691361240e24292a1eeb0a7a1442c84d1120ad3ecb59691d41c24baa227abc9160d31c65b8c20930a43494301a34c3d85117e0d23099a3123ec810cd1266186185096e6c8308852445e430c998cd2243095917e5888f963236484958772fe59cab89f27e68c3dd4f08b38c6c861af22ae7d92f17eba84f89317e1445884492a50cb48d90d22444d8350c234c4086d3b455)
(br 178
(br 50
(k 8 24 0x162d28bd1521ee1fd6b1762b424c35c4d9ee36c4b89f04fb4a5b8d34cc1325e5a531c186a197e15a5649c9872a22c45ea3e10ea785853d3b469434ca915a31c4b8d2a3e7d81cc9922c0522a4b715f35c4a8e10872f4448e312227c22c1b89f2b436c7f0d717a7d86c98617a584610d91ee7690a1ee5ac0d69f91f27628c4f8bd2644fd591f646cb089ea9a1b29c8cd9c616e308c35d412e568c714614621c9916215a408a1936146618891a61ee2fc6992256447c7d8919322fc208d7236548ed1b42dc4b90f17e27c27c9129a4a4d10932dc2c87b13e18c8795a1a47084b91212a4090312236c4fcb10c230c2dcbf07128c244d30a331c24cf708b26ccd)
(k 9 30 0x99262568ed0990d32dc5e4af19961c3dc264a5a3e4588f8af3ec4ccbb1371ee768768992fd3d02096e2ac610309191b41b4d315e3b41296221e47c55d316342a4998b156458c9f94b1e63dc998b4aae1432b41e84a46cb098d53c264b08611da46498aa20e21cc708b11225e82aebaa3e4dc7193911628cbd89323227c7986d176244a18d31364cc2ed0f34427c6d8b70c626c5584f0f627e49816e9e9327b8a3a361362448b13b1766989faa2668718a911f2bc264359ee11222cb706989b2864c99a23e5e84c87b9562f46100d4992dc4f825cb73cc918db0a138c449432b219c568fe16e4cc5e8a30672ac4cc4f15a27e22c9f10e498af8f31ae2ac50d4f12221e998ad1466c8f327248c4b9510e21845193b47c2b8c70c61a4668991022ac4394728624c544bd23634c6b9f613d5849d93123e24cb19032660452b5571b254426c810d2224488511612642dd430f746ced2143647686c9ae24c7189117a6181fcad21e3644c95912224c24cf726615a2fc9f2460934cc7709928c34a58af215a638ac8991265585889918417ea38db162564af0b11265d83085893219ca107f1b22fc8193313e1322189323638cc304f84e0c2998451865e83088195e2fe4d89f18e1dc2acd32326885e8430ab47c9b8c31620f4ba8cd2be46c1fc6d95e34c318c73ec75))
(br 186
(k 9 27 0x1430cd47c9915aa88691022442cca79790bd47c40a7a1324484f51f284549212625643cc558bd17e58c2d8d3122122448a33441fc2f23f8bf26468887242498484d71ee1449787b95a0ab2b457979166a889f1260945f8568aa1564885fab27688d93920652ca189e9ae2f4ac9f60a30b71da8f87695e6b8e111f36c364f30d934cac8569262442dca9156a89212f251cb094d2b24c49c8f307f2dc498991594fc2ac5b9527b85b83fad61ee5799a13d3b4798cd27e30a3dc9915234c709431b6a788c9431521ae6c8e12062b46d98e15e55c6b9f62a24f8ac91f1f65e82bd1f0993dc3389f15a3b4e305b93224c568568af14227ced2722acd896b29e50c9889fab231ca684c97a2a52f214264c304b9da1a4448810ad2546989b0d12ac2349f09f2b253442af213e3b48f9221b22445e4988db2c24f46b95e534a19420d73b56909f1dc24c47cab17e27c489312b25349c8cd28c344611c22f214747d5109f1ac24cd714217ea187ba9a4c8a189f0d95ec7098e23e4e45452f0d23344891b1a6384a18a89ae7d85449f1ee5e86c8e330c75)
(k 8 33 0x1522bcf31a661c8192b2ce50cab861092624ce91b0890913345ea720932dcc38e21b22c4498cd04f31c990935342144d90f3325344991b4cc1b65b9671a655cc38a918e3ec4f4cd1322bc970992724acaf94d27c46438d4d28648c959872ce55d810428d943cb88b10fb3357d08fa7a5f89c9711392bcaf9812324849494d1a66b8166b594f31655d3d33a604b98b59ae4dca396730e0852dc8f8bf1762bc518bd1222b45889b4e4f703097ab684a9211a13dd6111f08122c7d8e11122443846d8c2364588b89611624c88fa463a8a68669ee58c0d73dc7990a24ca19471632ae879691a61c481a7a2529082a5633025a48b17619ab08e316248c3a8999b2bc89e89ca3e688b89612326048f97913e1d49486cad26944d8912da2fcc68d11627682f4798b310e25c4f8b71f62bc71895214688751da2c559)))))))
(br 140
(br 158
(k 8 23 0xa78d12f4f71164dc31c671863625f8751652bc5b86194343c344bb0f726e798729370479ee488af0f73cc98ad60f7264999ae12a5945f8b715e334b10e54c466a8e4ecd293f2461ee858bb1621ca488729434cc62c950e553c4c4d10d11d44a4e12b415e9b8932164fc2dd5906b30caf856916266908c295d17a2b49ba5215e918b592a53d071992ba69450d332425449f9593b43cc6b8af0812dc4cca93141ae334c51e62ec389d51c22a45884897a264569b52ca5b4594d15341562b45d8b11a22dd332a23849894d1da978838559ae4bc244b29da0914bcd110b3dd75)
(br 162
(k 9 25 0x27e618c71e623cf72d221c26c5598616a5f8bb0f731c31d7d1841848b055881184d10b12dc2c49f085aca4cc718bb2a227cb08b12545442e8e216612a4f95710f3dc9f89f90f4cc245431694ec2444b9e648c959321620b14cc4589910ab49ae1ae594890c3175166254558c24ccd88930952c4c50991164a44a4851a93142c4452c25d4a917a19a7b8f315668ca897b18e1b623c799c64ec5d86a17e5ec408711122a4a1a5261414d4dc354fc132948891862449fafa16a9093108118625c878931362ec0d4a919a1a44498a0b73dc2d4e32fa28e628bf2521b65884899a102124389762ac610911160da4c88513b11e498f7176224d717a9495130a58c698f7286584ba85aa7e4c42c53317e3445e87112a2525489fab2262488719471a635cd393b18661caf8bca7e684a88712c2714998d11ee9b83e1595352b5fc26e4f84fd47244245311663cc878799ee29a41cbb15d48451c85a9e262958264b135c41c27da71661865e8ab16560c6d95f4cc770ab0f74dd0b28e41c41c8727e2ca879a1087544208550be09a3485e97e4a451ce32d453c9f11228e548548bd2ec38cc30a935c1eeba8c3314e5)
(k 9 31 0x2625a82f45594b137204989ca57c395691ae1caa887297b2b45b5992e22b24c4448db3cc708545310ed4dca3a7621ec48995943b5231512622667b90315e43d7d1594fcba89da3617e958998991652d4b89472a25a4548d1162314708cd4a458498a424bc3447997d13e2f42d5a310f36c4c47bad62166194f0ab15115e1315fcf718e5a8c35641c69b9290b52d642c5d95118f2046b8c34c49096e0611125a8451592a45ed651a41d4a78bc92230c428aa2fe544588750cd2eabc85a98616a308d72ca328979371ae4ac990f717a2645892b15a27c9f9071ae1eeb29da26e1a25acb50d2264d1855d373b44ac61236484b1965252c28d28b595929640cb1b0a484958458a94c42a4710a30f49dba210a334e112b15a335690851c22bc668690c3059184890ea1c21a8bb1562f45fca90b715e26c2c8750d2224548cd0892acb5042b76184548ab25627c9796b28c35ced3141372de714c197331255d4731e6142bda52f653c479b112943cb192117f4fcba8baa762cc2f263a6221e9596a5a46badaa68384ac94d594564bf15148c9092f27e1ee43c7693f25e2f531131184568d650c3350f37a6a4368d11622a4408672da56434866a622ec798878bb1463985488915a4d85f92228e3cc5d9232524bc872d42464a498aca186244b51c21ee6685a8cd2c48f0ed2cc4cc252568bd1225d451d6321e4bc9f96a27c5198e16a244c293313e2cc5d9291da16a3085a9120d45e8b1154594569ae26616a4094f2864fc859470ea4bc308a8ada1562b4cd1122a2be84c97a1ee334a793f2866345d8811a45b4a90e32440d55939459443c58a52b48308e52d228c4cca9162124368893155d)))
(br 144
(br 162
(k 8 28 0xbd10c2f4bb4fca788911e61c42871a6e5a84ba5629a2a90327243c2d5414fc9b93b28e4e49594f21e1dc4d8bd1422c4f70f71b2ba86291a12a2848785d0d22343b86d99a2c93d1a629e252a193f0f729638d5914f2f2a08799374e41e843a764ac2dd230e336c36c43d3b31c2ec3fa8e1e66685d89321e3dc508871648b08b054a825b9ae0bb10a364f712610a1766289735c35cb10d22d45e89b3b42a45a85897a5f84587713f4dc5f93d1ae52cc306691a2f422ca11622a42f4bf21e35c2dc768d718e2fc6686a0bf22c4b8aa1dc6190b12a4f86d86d87b943224b51861164f87ba1e116668bf1ae728638bd16a42c5d8b721e4a4fb)
(br 170
(k 9 30 0x17a33a14d27c2c8a31526745d8ad14c8f85ea8212a2286b9ee12e4986745327e3dc2291f3141b53914746d330bd0c22a45991b15e2dc8530e05d8a699af20c22b55d10e17a798b69434fc9c9072ae52cb592b26e2a4668b129a79811d7f29a2ec4ba16216184548854a4126438b12524c4b0a8e1dc2b4a696125643c9893327e51c5f87720642d5f0bb1e65e83b8839e62fc8791f2523988394746c2c46387b1665b4319ab0ee21caf10f28cb503cd7f252214225752d48d84d8a13560d4af1520dcb493d36c3cc2ed3d07327a5684d2b2152948499b212abc8d705d33424ca10551e6588708b11261425e90e2822cc508b115235cc514715aae82b4db1e60d42bc438b151c5e85d09b28440863152314b50d728c384214af98a5743146d0aa0aa1a93e45842c669b61b64d84493e2546284597a21657d331ae2da309ca034a825b88f9c25f4a69431ae24c4dca188943c254b12b21ae504d909f3146389f9572be53ca0a167d88390f0f32ae28cb690b2c41e8e11473144cca390b1c2958428a127c43cbd09bb3656829a87a0e5048583493e4986c8a335c35c5850f50c18a879ca15a08a5a8bd2fcc3)
(k 9 32 0x6d8c292951c2666296b2964e4799472c2266358d294283883883a6636c948c3394224b10c3147314d70d730a7d8615392e26d4b495f2ce30cb18e52864ecb09912da4ac9fa1e15611a5b82a96224c309ee0b135c568a13b54d10b2549182fc6b8f75d428c5d96a208b51763cc268ad1b6184349291da6d54d05694d0b4812725a45e8ba8e21b43dc498b715235c83b1a0e20c820b3a27e66876afa112709473525e5410c68458c73141653316a30c7d90f162a69a912a2eabc8e12fa3655913331a18eb58959da674c48a69365d47d87715a254be8d917e584d09794c428c7b8690b71e60e21a93b2462346b84693e1a4534e11b64585ab5a1461685194106abe87b8b71dc235690f718a2824683d1e61946b8c229e47c35cf74cc2ac5b8db28e8d85a82d08b235750919162525b90b3ec2b43ed0f1ae3cc4f93730c22424cad10e2fc798450b52046b89f0b52c42d4c70e216a3296912e234551a51a51c43486136a624ba9611e62b4a38b12f418e4f8ab34c3144c4d72c25d447cad17e1a4ed5744ac8783f8e330e34c858c52f27298504d18a448b70c54c40d73ec838f7534a790a2fa5d4b69b2262548bc96215f3ec2053b25447c6c9312da34c7b8c55ac4e461d0f57412a2084094d0e266a8229a0a135ce512a504d4a660d75d4a68853b40852dc54b0a26ca68ab0c2584989750bd1f6508db0bd4ccae8c31da348568c53853d)))
(br 148
(br 162
(k 8 26 0x14d3144c8cd41c264bf5446394b0534b55445d8a89e631d0f0bb0c736c2d50b2563ccb28bf92f2be26457c9192f1262649b16f3345f93341ca58428671622fc388a90d651cab89911625d0f15f2561765f84ca1e17643cc710e20e3388b1cd630b708716e554628c71362a458a0e20e459330b7334a186697e3b4d316b28e4eca194b25655c978b31b62ac5889908b43c76a7a0810bf0d4b51564c88512621c5d89b12e3085a8aa102768d49b210434840a620b2264d10d12f4704730611c42d4589121321325ba7a16e5ac50cf31025bc2dd471da24c3391a1472dcaf93b15642c5d9427b82053308b21c548b539431c439f618a1525b851cb722c234ab0c21fc12e978c73ec1165ba1e1567685599a18e22cb31ee0e25349599d2724ec4b88718a5d86981a932266548bb2c4d70971ca2f45094b16a3346aca891650cc3)
(br 170
(k 9 29 0x17b10f1f64bc998f723628da913134c5486a53342c3ed5f16b6241422d45e8d717e42d311f60d23a95f1126449eb1a16a0c8628a9132729430b72162d4548c56f40b5142ec89f17a3dc8d8d31460d45bb5234ac49bd18a168132c49630d25a8711ee6356d04f5a9664b897914216a5b5891542d444861132a884c99d2c42e8730ea2ba4d829072164578871862a8510753641a8a30496344085e9ca15e5487b90a2622bc4d8871ca5a8169122c44c95a17b664624a58b2a662dc4cd6325e46ca08569ee98a9a0ed5356907989e96e26e2f4728d3276bd9431a42dd9d093744112b69b635c5884487218ade81915a1d497a720c514c4295d0b51fc6cd393360b76246110b10b54422cb72c646c2c4d3264544e2849b12315710892a266cc493916e978698b5162314498f72624d8b8a8616a5980f4b29325a4729390e60d45b97e16e1fc2d4a317e0d40a4e52d20fec88448b210b594990a8ae2a189b2b45bc2a2b79321325f8933125049896d17150c2c4d316e0b2628616742640885936415e5b8b310227c264b51ca25c6933404d544ad33a5042294d18a1a45e8a12722a422c8795121418a284d7152215630b1184e1)
(br 114
(k 7 19 0xaa174890325a4b899d05a2ac469650af18527cce9472865a45f897156112a68d215e988db0930aeaa23894315621cd488d13642cad0a58b54c4878f325e55ca78af27a3ec8d95210a4c45497a3521c46a4b52641ee9e9656f4991ae52c8d90f11e2be578a891631c2e245a861564d8691a61166284f91a1165d8b317e30ccd)
(k 9 29 0x813844cca90d12f22ba2c4bc89894236c4c4350ba3447510b1ee24c6d86888258c9c90a0e3214e10751242842497a0e31ee5754d1c4092bc9852243ec6904590a54842ccd2ba2f4568652723cc5b8db2466147d932b282fccd08236468871075284b89a9272224594691c2308668fb07ab6834afa3b466ada46c9597d28e4bc9994b286704c685d362504b29311656249c88532226236c31c43caf5b4858348b72627b8689912f28382647f28c42c5447b8fe0fed283d0d2146c899a0cd3dc4e4692ac5b4ed0c7a6297a9a34a2dc7d931272595a909c83fa9a50c692a223c858b115226c518d12f2c296a0d91392ae43c5790b334388411a55345083a9912b4548b19c236c2a56d15d272cc87ba6220e69aca6353d01ae668931d42c8588821c4508a9332634284548af2142846937a5c4c2870aba2ba50d81594a38ed2dab48348a12da34416aa69433ec0485d1851843f8a68ea4bc3ed311ae5c429ab68a13523dc6b89f37a34ca18e14e42dced0a11f6568ae86a4f4389691541a48d1a52625b4b49510aa1263ec27c5b8ab1462bc6399117a188d913d0f4124b115d2da4484f4a1112b2846a8213e5041688d17a1282dd634cc1a65953d1666d4cd4e42848115227a2e8b516521e53cbc9713a26f4b484599a6047099d236544998b51f642851c971c61cc4d8b30f62a45a843d5130c558c725e4c431d0b0fb3cc51cd31472163cca792f1f64384591e1861745495e2d630ced0591020b24288d16a3349e8a3869142028ab1da16a9789ea625b82e8349424cc3893111a3346385d9c2176408999622a4d7534c5))))
(br 156
(br 109
(k 7 17 0x2f69e96e2347089b2a22a219aa08935545954d0d716e46d3308f96e29a798ab12616e4393b2d42dc5bd551c29785a89f07f2bc5557b12640d751510b12d47088f95a5f850c891162bc5f8ad29a5b44d98e1262a25789b17e72887a8a23e5ec1c5310995442bd6d0b72c44887517e384e3)
(k 9 30 0x27c63a9a364d48b110e5843141a29794f063a9a99ab25043928630c0fb28613a8e4cd3d10f07261cb39371c627c728ab5b45b42ac392f626ca1a8a28a07093e998c30e5070af4ac5141c97e2ce314b694330aae8618b130a6b81c8ab3dc3cc4f4458c71f6116878d726228d470c52ac5753b2820139ca2bd47122334558f325e4cc688e127d1f0af0c327c838bf1eeaa9b2aba6611c598611622f41989933661ca084f91e2ac689591512627b8879074ac35d3f16a38c43c6b9e627630c708b118a63cb39f62de1e6988e32fc5746b8f30575545998f13e28e9e8ab13d23431ce109f3ed1f05f8a31ae8f8d928a31c728c513620e5a8c31f643835d510729ae558b514743c5f8911362a283a5e4981475748729e838d11f64cc8794d0a789151cf70bf29a1267b91e1865788794715e8f84dc8f90e3dca78b311e2bd411675545592f46c1ca6b83ecab314564af1a651447cbb0fb2c44fcc317a09957461891356514e30d715e7987284398f34a284b18d7312aea0e09f2ec6b8c715e978308459468788f86baa250c2ba4c9a61f6498bb0fb22c2bce30e32f43ecf307f30c87861a0e9e82ed3d2a247c6b8fb385230aa93138c6b8b111a25e9989794d262a898f17130c34d1b12f2b28f8999ee17b2e25f55123e19ca19852ca7d8638429ee284978bb1c63154711f1a23ecf32461620c22ca448b30fb284618a6962628ac8509f65a866ac2136235310b52e2568448b15542d4990c53855d066a5e162708f32624a86692330e2b27d8b31475aca88a398a246ae8919c215a3144d9871943ed2f0e119a11aaca6e18e63cbf97b30e34c8384da1e3dc48d4b2ae385851311f6aa86296b53436a798baa5ea786c9862c663c598c34cd3d0d330a594988b51264f4bf8164d31ae3f95717f2ec5fc671476bc61d9f11e25ea789891643c51cf71373cc5f943514b7))
(br 166
(k 8 23 0x16e7185a9da394b192b0b75149e8bb057aa297876a0616e5e87d9c226e3943d95f2a23b53314b4ec544ab0c530c2dcf312f24c3ec664ed2ce574a08558ad30c668b08ed4cc3142dcad4dc24d2b069a6640cae94126e5484289115631c578cd1525052f35c3ec578930b7544998c546c2cc498770f657c9789b13d3cc568fb16e15d22cbb0d758c40cb509598a2d4af15146c384db43c2ec4dcc742c10a5b9671162bea192b28e1a27685b92623c2ad3b14742c9b96f0b543cf7)
(br 162
(k 7 18 0x9f96127a4bc688979da4cc7190b16a2fc2fce50d74ac5d8959ee0c635c1c454ac24acaba8e12357c62a1e16e25e639332ca57c4f897a8e4dc51ce510b50cab9031f6206878859862ccbd09f9ee2cc2fd0b29636c9596b31250c7d92325e152878334b751cf3)
(br 170
(k 8 23 0x3195ab595d2663343089b18a15a3a84cd5f1465d4ab8b31525089116a2a26183b456abe6d8878f7306244b194b18a5ad5903aaae27eb092f0f628e7ba8215127d0b09f18a15a0fe7689b18a34c7babe2cce299d15142c43c6316b56481097aa22dc5991f2da2a47b8c506343c930db0fb2dd1b08598e51c1c8ed09b2dc42cbf11617e818fb09b43c42cc32f420436c6b8630f6548af18627c5d86198a38c5f899a1617e7b8979a69d8998549c6126a08bb25e30c8595112b1842b4cd18a708ac9470d950422d7b2ae1f6334114a943c3ece50bd1846189b90f2ba254c506ca1e55c8f9415ac4dca88f752c3dcbf09b98627aa595d284f3)
(k 9 27 0x36d431c22f44f8c52be266408e323e4bc36caf89995924d3f0db18a9b8ac96e25ebe8569daae895062aba27e5aa1648c2eaae8689021245b9b112a2d42e8ad2fa48d4b1b513f5d42d5032ae52c5758d08a16a4a979266a081a11d461aea3b55d0469ae728408c26d4ac8b72fa3145e8e109f3444aaa2214a39890e521658c6288f15715e4f8ab0bf69cb385f9da2ec4ec7690b3dc50c9b93b1ee6383157f1ee1dc559592dc4fc8f8911522d63195f071334698b70fe314d72461611fca187531a24cb197518a38cb591f18e69c9d8f7206a3835c753844fc7289b216504548c512a214a38af1ee2dc619e62b22ba3153b07f51c999431a25847b91b43d650953cc7b8be99aba9a503faea2d8d30fb58c5e8c736a1ee30d032a260c4ec69a660ad0feb2a7e14b51c559651862f48f9332061869f9512142148fb6e0a3a7e689592464acb195d28260c9d91f1da30cb589fa668585f8344cd3dc3dd3318e5bc6996318760c55d1f2d628e8181c4cd574450fb16b51c5505791650c5d5572a24fc60ced1520d72153313f30cc516b0851e68f957186344769332fa5bc9f9ad1753dc2b4bf2b218857d752c628c9193b2de5646990318e694998af1765989d86298652cb195f11a36c50d472465450f15113f2b44895917643cae8ed0ea978878a3a3e2ac6b9332b22ec7b92f3953d))))))))))
(br 131
(br 112
(br 154
(k 8 26 0x522d6368e312206223647c7989705d314290291544884493d2a57502918a1082a4350642a42f0d76c40a5370b28c525e508a71124f406844952b08175750426689089fac29983493d2b2204a89292324840688b19a22448aba1b11523288112e20c5842915e2ac51858942544ae8cd18aa6827a618c70fe2ac5391f2525088113d2a45888a0a49571268f9f62449795d15b48c71846c7530c30d2b13f53c46d330b12ce9494d242545391d44f8a318e2bc558c300a0544b8212aa0c3224638a7116629a528a18a3685906a2042a95d08a1a49c89216229646ca28a1614236de90f12e22c4886b04a5143688799a1628c8770b24e4a6ade12b29c698a32fc2c4285612242c42dd1f17ea88398ca14d34c930369615a4a9264093224959372a45189f17e164558751860d44c94927224541)
(k 9 29 0x314998cf46c6694b17e29ca88b112a2be43d450fb15e97831a7a2369f87da3e23ed6865d5d27e254be8fb2da4f4539412c251565093266aa8a691f2369586152318a1f6554c393347c48d5d29a4aca08c32c2335590ad10a10aa893f0bd51443d4d10e1a65885185490abe829c99ad611a4099a17e4ad8505d2bc2765f9162ce18a958ad46c535390cf13f28a5448d8af1168788751c22c5bccd2ba4dc438c717a2845494530a59c5f96e2725aca0853aae31c54a3e15d4fc9ca7a28a574c48ad10a91a522145894518a48c6790b11a7d8a0a7a6c4b581ae20cba8ba4f4d896e27a589161552a435cc51242a45784111a1a455861162614aca9a15e3ec558b22362dd3308d1141794fc850ca1a4c899d2d2254d696d1122c49e94e159314514a68c22dc5893d12a2fccd0851462c42e89317e25cb49592da114be93d28a20c3486d30cae86682c4d714ebc82130a57424b1228a5753900a4859572d64484998613422842902aa8a6b4a5a4539392ba2c4b69230da1942553d2b410a309451525ea421425848f9652364c819a28cc516e484c329653c5f8a72da4f4314b117a29a5687516125427c8daea2526b83153d48c97840cad47c2c4668a6a7a4c8a29892c25945ad4d61433428842ab219c5199923647c56a6615a11262aba8c8978a306b28453959102244d083092a18a5e58d15d1d42bc9baca146c28bf1452c459499a9226422c978a71f66944c91b2ba5485152b14d2c4a0aaa2f25242c440a36a88a28b12ca6689195d28a4bd75045a7e46c9995147c4eca69852c251453442a6e48c4092f266574214994650d))
(br 107
(br 102
(k 7 23 0x1b5352bc4b93325218c1b49b10634c991852343643b0d35bc408469230891af3649912a5b85b90d29251440921252308910af2525bc4891f31c2b4a3099a3e0e4a290d0c7244ab09795627c9d99b10e364c517608911a25a9a8228764c861133144555791211942a97518a204265852c421c588c729a4ec558b18d328c6288b12e2642c4d912f43cfb)
(br 162
(k 7 31 0x6523227c4cd69244a888d08a29a3f9492764e4b11332729588ca5257440ca10d9214878c51ca18a639210ab3ec4b8509760cf18e25d331563384890f12e618918c71864a4908309764b448a8216e30c4991628e2ac91891a662ec67890a5619e3ed0f04f893174a684521e5a4678ab2ce235291212529e86c8a6a1a4c89988b29e18c9f9232ea4a45d842a7a8c82e8bc88d0924c84188a19cba895242589522462eced)
(k 9 30 0xa4a6a038ad22653504caca589751651429689aaaa16230d4924463d6129a5446a4afa8215526a1d4768952bae89bd132544b2a1a0994b45494d27a62ca88b714253cd9135232628524b29692446194d18a5842c5190915042ca5892d1422ec959412c29e9510a92dd6308796230ca89551ee47c699331ca25c458c71352ec6c88511f2ac6289516e4345506f5652768c8fb26630c878710aa26cc29d12564bc4a9a111a554a08a929a5686993b30e4fcaa95d2be22c7d8c321e21447c628ed21e30c6c9771a44ed4111f1424c84896f53c34d2d09918a2dd0d29a2aa5d4228952c62146294f0c526a2c44aa3e395d115a9c89c83a93221c6ca521864a4ae8892c221458cd948430a5d52114d4344895d2aa5245342485d2c208a9095d12330d35041091434969da1b231c578ab0fb48c9f891276524a887508b47c6292b1860b14d4a6a1e2ea7690d1544849193317633c228c32ca3b40c95121a3146c8812aa5e4a4a8205d0f434aa692d1ee59c5531a18aae8d915259456a5226a2a4ae8451da1644081915a18648a32246464991291ca2541ac7b9210929a8a598a5245050d1292428c8d2c0847cc509f1225497929e27c548810924ac8f848ad6328ed0ba3145958529a272ba8fb032589550b129e4f44087f23e4d495893176314292169da05a4586125436462a1e18a2ac588a9234464ae8498991865245595d1524ac912ea554be88d29a5681264c95a3143094d3943144f86b10e1844d8ab1864644c8d91a41622b44696934a364652aa272574c54a426a18a329522b40b49516224d210548e5252348392ca2b4194b10991842c4ed1862287689aa463144848b29a57461862a1e4348c8e51556d)))
(br 102
(br 172
(k 8 28 0x59448a468f91a1c4b093d1f62dd352f239427d5526e23e978559ee0b74d42553d43c2725589713628c5389f314254d9292292314ce9a91162442e9552f25d4b11331e68589aa9a16127a91a8a29a0ea689391394cd2b02351f2dc4890a15e43cc3051a465fc2ad1f0e214542cbf11f31c5783896e1dc48ce54b40e42e830d351a25442486a3642c8810d251403a4888b312328450aa5842ac850e2254254b712b5a44e47998a15622c29cb116e8fa1a1352444a8a327a26c4b85918e21427cc315e2dc5590f1ca3dc5d86914e124b085b8e23151919d10a5349c98d2325844a8aa8e2574234589b2134538468d23cd21)
(br 177
(k 9 22 0x4c9362e8a716530aa38812de216464818732fc2049511f2665d87d89f48c42c5d8bf0e415b12a6888526e22c9f28c13327d0b3cc344550bf232388428bb3141b2a8853a3220c428bb112344464871f6314af051a525f4b082396f46491939112364b516b24669853853a425bc5791a06329c229291471ac3985d1061064584729a0f63b93b0773cc22c9191918a4f85a92314e1aca69553623ec870a31163dc469025888589f10d26c579510851022249f98a18a8788589f26e4cc5390f55429c87a8a136464b516f10f26642c4fa8a4b83a88128a1545a8858e226cbf30c21c318c30e622c4b8f7236236a693f14e1ec8788791f4bc53408d234cc29a96a1612d4fc919372cad38a388fa5a7984cc6b34c2469e94723e1ca9785355504248c8fa6613ec09370d32164cd3f12f27a5cc631ad2fc114728954b52112d06a56c8785a8c26c45953d16548c6c52f2325a44688593921e27d451370ca5f91b4a4b7)
(br 167
(k 8 28 0x23e799391a28f8811ca524ae9552d6514879370e54858534e30aa681da3657c9d90b1214bc3cc91a521e66287d8cd8b71a61d8c52c44d44d43b2424a49d9232ac4e4a39230c510b2d22c90f24647c5553d4a44fc3b87b11618c9a88728e2c5211213ed6f062ade2c44f8b7a3e8c8c29651795346c5812ea624624c2a6a26ab095113923e554949621554d45548fa5243c8d97324227a9187dac2cd84ccc5464634b28c527a544e51352c2464bc94d27210f3cd55062a46908728c628e7dade2882465b88fa3246c990a727c254bb09f2441e68f95617621cfb0b73643ec4596226d2d)
(k 9 27 0x21e48434c799770ec43d5f0b10765d89f96a09aa16558b72464846388b0e50a721d3f0f31565885892912e5d858a1eb781323dc7f21ec292912c57c730d32664e4909231561328688b26c246c293e0539290ed3f1166185b88193e394958bb12a4bcaa8fb24221a91a5a24243c868c323259ca589aa5616e699032aa5f88c90b106252046bca5a25ae397307da5a1c88c92f68426685b1e27a3dc9b92b25e47caf9335ac18c5a87621679831a4609f2545503b932388289392342c4bc858a1a48c4bcfb54427cc50948c52bc8585712d4cc3b8430af1cc8d89f9166189711f1564d41468da16112b584c9ee1a25d97e9d84d8350ca1b44d539092204194ad0af09a885a523f94d23246cb52e618c12cb11ca26c3ccd311b04b42ca70958964b4a307f15e21c7da461232a25a9024c8948ad3448c90f23e46c489a329a5bcc38fb2925a9232424349688d0bf1463ec578bb1021c4438894d42d47b0a33442a86518a2e8464d117e22c638254a32ec264b10e523e9190306529c224c52ba4f8b590d11f29c3584c9292a2ae8918e215eb783f902296bc8c525a30218cfb02aa5a9f84a56b2fc42c4b481344ab04098a1161cd5f13e27e8c89aa060bed88314a342c0ec7989125c13e18cc3b365143687315a2444189b27a4fc539b143c27e858858ba114bf30d6d))))
(br 97
(k 9 33 0x13e2da6288b30e24c4893f13f25cbd89a851a368584fa1a236678a3a322524646b0cf0a360c4fa1e0ce42c6909691b434a09391b24ac948388aa1daaa82ac4ba7e27d0b0588ce2bc768cf0e65ec95957252b397e18a4d434a7a146126488b14cc5044c8c527ea69ad10e5e4ce98d08259cae9372ea18aa093b6044a4a312148c46ced292146524aa88113251c3585526e4fd0d10d6945d48692321658894aa20b51a5651210d23151912b149464a08850d621c9b9222822dca38c527e2c4a894d21a9c82f4691b22b4588a30ca464a88c54f40cf0ce518bf2442449b27a2ca9993f16540c9083595e5445ba5a0b13144a433d1b0894849c96a48c878d10c61c43149f0c529c21c5389f2ea314688972f41392d45191220842cb52b42244f8ad1322d4af10b2aa2d49113f3225d4bc92d27a245195b56312310d10a48ca30d220427c6792216e9f8d3a062fc4fcbd10d25c33d331352668782aa628cf26a508d90ee142518628821a45ea4226a4dc859512464f4909331462ea7990f12e2f4a38490bd21462a32ac8959750f34847693d0b51354ad2916738cad8909f62325653b0b143451c679220872d45b9b20930ce5a49d8a727a9f8bf17a264869191224d44fd372a2252afa161624352d08748c2c4ac8d94cd45)
(k 9 29 0x8c9612721231329a89b2aa2467694d2364889ca522466289a8911f66988c8bb879a8e8f94b16ebd88f95524658850a425443cc5251f1352524b5471a623ea8858afa25a8d8a894b3b447cab09a8820aa3a8851524b52314b24234876a7e11234454a822524c8c492225a152265354658104ab0226a9097d181534545412720aa9494b0d94f44646933c4b44b5650bb1e69a847d352d446ced27e1ca558631a20ba2d52929a1672d44c8d11644b4b2af224233c949390b13b4c511b26aaaada2f64d4345392324845a94d2a24a462a5e5449f8a92962c4fb2d2314429471351dc7284391a63c7b845a4228e67851d214dc4b53d1830bb3cd3918343c47caa94b242978b6a9a14b47c4ba321a24e4ab09111a5389c8d126a76ab214707b47d352c61234d5491ee46c2ca8c95b1ee2346051b55c5258d25e132aa854a9a4ac0d947ca696121eac92b4e458cac92b4f4a08b29692c64f4469792824e4aa98d4a42f28c8209529685a9790c21232c51910a2b42ecd1058a327688f9e62464c85d8e23644d4f7135179464cf0cf232394bc88515a5184392f31a184bc8a310a26a7d91a0953442acb538ca092212a3147693d1ca554568b51320aa5653554447c8c8632c6534869792823ec254a914625c3ec9f132236aa84a8e236433cbc88934426a58aca0aa1c43d897132344450715444e41f658a6a164c69292344d4e50a9232568558b50a326a4f88d9471c648c4bb3618466ced3156d4ecaf)))))
(br 129
(br 142
(br 143
(br 112
(k 7 20 0x147264d72ce50c3395717a2ec59812cbc9324f8429021322ec970854bc4b4c71561752bd231751512d22cc9927211498a6a04ca6aa799e1854d42a53f09751caa8a38af66c33d430af36c50c1ccaf5442a26d8d5a462ac398811661029a8ce1552442490f22c18467a5a538299510534b44d49194e264a19394cc1754bd9715713eaa8c497619e2e8969022ac65d23135604fb)
(k 9 26 0x55c5ac539332aa3cca91654c41a92f0ea1525a89893d1b6728a78aa15f4f48d2720d94f4a395b29e2c4b6838ab2162c8844b3a2d44fd310f32ec56581099555350ed08523428453d394d42842117a2724c87daa21654e4ab9766041fc9f94e14e284e51390fe0dcb512f061545550bb14e2d4f30798febc87694713248c6d8cf25e4b44a87134487055ad60e29f99d2b617a2c49595b13d564f31352ca6798908a4c4594ad15915a28d7508748c244db18e1b655d470872d64c54b16b28e31cba8cf4b4595514649c887234174b50d625c58d890b5224154493626744289c9660874e4b585d16a2cc7f04591a56858aa22a2bc8a38ad4645544e4cf2d6388bc93509f464a884397e4b49912f0db3944489519e0cf4bca71f65483f85da322343885395219c264f71627985083895633c5a9a257829d2319b4bc27c6895625e588a895751c5544bd7536c2b2978e228e4bc3b13f13e5f8a8a5a13e2ea638a78ab29c22d6306e12c578711190ab544968b10ae2244695916a60c979551167b827c7551d6b05f9ee5546d8b316a22c21c9f21e2bc469e66681ec4584397629c2ec9708b20c57ca39da28ca58450a92fccf09e97e6d8a399a11929cad053a8e22c428e516a5549997a0e68782f48731c564a8891176554729352e236d2f2d610e0c25a8812d62b422cb111a12e5e89a932334f350c2b4548578b31624b451851a8e31c0d96145127c27ca90a3166679320fe6d8bb0af04726448cb11232346384593e43c43ccf0f325ca709f14b36c4b4c716626a678bb4ccd7))
(br 125
(k 7 26 0x59ccd9b130a2a4bb92d12e5349894b28a58cb295b28e19cab94313d29c99851c8b25e17aa88a90b2a9e9686715125a578a1a422a2176a1aae15e988a8b1614755ca897714eb1831a961426b95b0a94cccf0ed14eaa8a18d731c6182c42e9611b66789f16526a9884ba865545d867a5e176a78e50cf4cd0f0a1a8e4c44b52f30659caa95b0cf29c4092319a30d1b)
(br 140
(k 8 23 0x27a21caf9431469e94d0d651ca8848a5a0991acc30914cc1c531143384cf0e113d21cbb09fb164f82fd3f17657c43870a8e9599d05196219ea3842a661625d8c335c152678d116a2acad867a6630cb30cf29a21cb59c627e36c5689996a2ec28cb12961762d52b0cf51c4ac8706113621c4cabe2d65e8679332cc156bc97e7b86b8b094d33c688db17e5786d98e27a2b4c496115919a2c49ea8e28ea5853b3a5344ccf316626651d4f15129e4fd8714712ea18989335dc63833d3335c2c4b09b68789e8e52ea58cb295115e3ccac95b0c758523)
(br 149
(k 8 21 0x53c5f9850c26c4a288b1b22d4ad93326a28e4cc688cb8d121c51d3d1474bc2bd511472665649e8d22629a853d4538451ca8b36678689352ac2c4810e099e344599552ce6192319b13f2fc5a8c31c651cadb0e11609f4bca7186b586c8a39b10c24fcb127a1e69985698614e5782c4c333c53c9996b2aa2bc34abe18648c28d6b2cc29cbb35c53c6795129a16a559af17a2642ecb31354cc15659ad61622629a96b1026b8998cf16ab3867a8e10eaa9ee1ee51ca78d32a22ec3dca29432624889f0b530c688a715a1ee979550e62c430c6797e25e4d861ad648ced)
(br 141
(k 5 16 0xa18ab1a6544468e11a22f53119a51c4d88724630caa95f)
(br 152
(k 7 19 0x3a88b1b627a559231ae1ae798b52ac459552a251c2ac813dc3cc559b225ea68a88559ca5545aa6617e688488b51023449194d15a618344ab34c2fd430c71ae2a4578b311a2ac6186119a708bc935152394308d116a5d8618ab13e234ed1431392ae2fca194f1222145994e152998245351525a89a9b226a61850cb53b450cd12a2678878e529650c978cf27e19e3582597e254bd)
(k 9 33 0x2bc678f32ae2f45998f15619e6b88117e15e9193518e5798324263c2854f12f5e42fc8112f1b6205c30d62cc5f4a39ae25e918588bd11a53c569512462650f19717950cb1aca2864bc29ea196170c5e55710aa285a52f1e62ccec9232a2564d8a6a5389797615e12a12aa199e34c2acc716548c264d91666885f8cf35a19ea389b0ab3445d4af2424d45d9c629e564f730225e2c65447b80fd631ac50ccd24225e689570a70bc1acbf1669e92314535c28a919e643d6b05394317a3853d17e57c5445f93235c878d955431c67a5a0569431764d45f83d9625553d1b6978b312f48c559da0a3a862ec5e9611b62bccf2aa12e7996b2ee2fc918ed25a3dc8b0af8879e636d4f1da51c5592d1ee4bd4b16728e21e919572d63b47098619e2da50c50c79843a5e334bf89b18653d971591dc57867a8e2d22d6a28911ca48c2fcc329eb38678853645946c92318651d870db05590e234ed08d29ca78c31c2ab8ba8911866449c9591365b4728d32845aca894b2fa594b696328e61ca795915e19e50a6a0ed4bc6d8f355428ebc8d10c63cc918a126a5546da1e2c60bf334568d621c4d4a11762f44d94f2aa7b8918db15e28e2bcbf92331e5385799e2ea9c858a863dc48cbb35d3d4fc0399592ae29c6d9564d4a79ee63c1aeaf9e648c61872a1e0ce5f5510f350c4d4729512863345e8b12ce9789f94317627e6b8d133c4bcb58db31c1329f9c29e92d4cc51c1da578bd1863cc59861a66554186ab8f32fc2b8a190f35c51d6b16748c264c70b5a4615e678bf28ea78799ee9eab619e5a89f)))))))
(br 152
(br 112
(k 7 22 0x24653a1e468b315647c6110a624a09a52aa5947510f2542e86295e35c43cc306727c6d8628a712a1864290215e51c4099e18eac93509c86729c628919162728788faf221419d452ba5346191b11f38ca1853a164cca10751024dc5d8638af554a09512ca3352d08d90a266bc88b27a4d417495176548878574a715eaa85493e25c22ca11c62ecad)
(k 9 30 0x12e4ac9743cae88b0b54645999e19e798a31b61024d46d9332ae5ac2f8fb11e3ccab13e232638ed12f48c33ca70bd1b633c538ab1a64fd650f714533d2d0bd16a4d42d4b292d2ba28ca08a71a26789f1565f89a82a94263442d2d0ed694538d116a5751f058d1f2f4958db1a621ea6aaa16a2ca5585f97a234ad0db26616a1c4cf10a19e7b8fb11f29c5594d39443d3909f0ed1591da3452b2ac5e85e872ab2878484b536c29a8587b9e68c82b4f74b436cac89b9eeb284fa82063a5e5e8e50ee4dc4f8db48c9b02ac912ae5fcae91f3dc5f8858ea16a9a8fb06da16768b28e52ea314aa9832fe4d49f91f5dc33c770ab29c2b89a8a91a6314a8a5e4dc2449a91a1da5e92346c246a388f9e60a73cd2f23616aa692b11f12a2a45095615668827d1f4fc27c46cdb1a24648fa6e2fc3143aa1e11614208d51ca94f4a487509fa6a52c90ab2184314b5119116a68958ce152b294114d46c4d48f9da5442d4d107b4b4cf2bc4d44cc1c45089128c2bd211191ad0f10b13e2ac5a8a74fc28d371b62ca42cbf0af3b4116909b221e594d1165256484ad28226a33d1b0a748c4dd2d30c09e31c31caca5e1062b51f1ca28cab12b12b29c5a8d12aa51c5d88b146254568251fc25e558f623c47c6c93e18e47c3b11f3cc0924a97e0ab3dc7103895657853a1e0ee2ac214a71e6619433342d623e5396529e1842892d33c568959861752b51908b33431436c7990f53c6386d15a18ca90c519e4fc6195123e4e4ab95d1e626a2893e1b630e584cf23451c79a6621e7d860c751b618c3647991a9188f8cf504d7))
(br 112
(k 9 33 0x9794719e0991f69e985332604ad92b05d53c2490f0822ea142aa89114f4d4639650a71f62c81d9329c8ba93d6444486d99b7454719a564af98910a2b49b89a9f64bc479552964fd490a799a25c9796d0ce26a9e9595451f0d4a7a3089aa8a0ad3ec564a29572b6544448a910a53c4094e23e2b49917617335c5688b23e624b10a718aa390f48c4f48788712e27c2a8589ae2b4459651c633cc29492aaae89ba9a5e425687891b36554c30b108947c978e326e4ad1b15112b43c9e8c729299822c2853919a52d1f112584a48b1aca544aa8c71464dc3095d1b63ec8792f2665e4a694550c4d44c97931a584ae94525630c4d51b29a21456a8242c4ac1395942accf29ca894109e98ed58588c2282368489168f95d18618547c5794d2ca28cfb05499e4d45192f2468d8675354cc67c63879a72524a893509163431d3327e27a6b8a35541766ba8a968555470a750c798aa9b615291867a6a42cac8610a755cb594108b43c162ba8bd15a6249c9a910a11662846ab2162bca3e10647c438bd2ae2ac8596726e184e30b10c24b4ae94519e43d2f09f15e20c6b943272534ad8c323627a918a6a1e7d8204a7112334204c531c2c5334845a42c49910a0d4bc8a39864ac47c4b0a729e5e4d8a6e18443c7710f5745e895a1626a2f52d24613743c9594613251d3d10f27e4d4958bb25a38c9ea9a26a99829c6d8a698655c368a321e314b113e2cc9999d2c25d48f8c712e0f329a5895e2ec408851166b835ca690f1943a8bb11646c9f9212564ccae85512a48cad04fc652443a8af1331161dc3a88f174ba89518a5844cc9710227a858bb33c21c9a8b30b22bc8f88110a5944a97518a2666684518e29c2496156519)
(br 107
(k 9 26 0x51d3d12305d8ce2c412a6a5c4af8c395f2461d8288c227e54a3e5e44fc9a8f32f253d3713930c4e55514f04f9528fa5a16b2ae114d48cd2c24f461a6a998a78cd9864f46da1e13d4d443d2b28e1694d4489712f25dc998e52c2c289caba23eaa8cdaa215234c95a5a4c8458a92f25249e96d0a91e6968612c258c47cd917630d4109b9b226e9e89ea5a5e44d5331ee51c4594117633d4513713d1623344e5471ee52c6d9372c29a9792a2132a084c8714b413951c40a3e3089aa665154312d162364698a91830bb5853518a246618b0b4e2469994119e50cfb0c30c34f54d14707b28a678ad28228a6d8a38c227a7d8458aa10a4392319a28a4b4a18a2a6a588678879f6a6840a661466184484095234a424cc5892229c3d88719e104cf98b2ee744368452ea1d4628534c49492a2684be97509a204368d32c4428c70a929c214c55142a8a6ada6044dc5891f2661c4598599222ec6297533429a1d4911164844b8b326661814e488f729aa387f0a72c426eb29e6154998c31761d4ad16b07993253c5493f1b69e9332ae3946284f98614ec096d0c35845da460b129c7b84ca3e4f46788112e22c1524498a132439230a71329982a4db31c31e14eb59332c4b309f3cc2a56d0cf27e29cc089f12e618bb4d519)
(k 9 34 0x5552109090e27cbb9422a9470ce504be8679da2b44f4d116d5244ca725fcb089c89f4dc60d3f08f9711329ca1e25e91856b02176564a58ad16a584429692aa19c728752a226423e908ad28e34c9a8994e44d50f27e52491ad618a2c4338bf1521849789194e504568b53cc2d487a5623eb284ac418ad1364f5214b443c1c45a8ad15526a3fa3e18c4693713634c9114725e2ac4c9832f236c7696518e244a493f27a4dd4d08714e1224c8a391e4dcb08ab0c22caa685909f2cc36cad1a22965a88fa468c84dd590bf484a684c851a162b4c496119e1166c9552925f4a6868a5615a5355116359c6c55f1b62f25345094931255c585872ce68c6895551c564b39475ad0f072ab29989ba8217e43c4d94712e2c6bc8a70c552429c8f0aca32999672aa284a0a7e1471594dd194b4564a8a7228a918879f661826e3ed4d11f3b4699512ca29e9685954f464af14f29c2452f14f2fc4089b21648c9aa3650c1514d49f95527a2fcaca561b64d429e9a96225a4c84c89617d1f13530c2da5651f2ea2b4b08851164f895a1e17e4b4b090f2ce69c554f70b150cb88439e65243088b26e51c4d4a4a3634443cc313f176a08db58c47c8f029d1f0a362438a6a584a396727a23d2308713511c2b8bf2b25dc9596712d48c3b8f726e46caf123053a6a8f9f61351324cd1f14f43cab9430aa3dc1568fa825c47d98e1324b44f50f11ea684bd2b2aa50ca493d12b43c7da8a11f4d4428952aa23e638ab0ad3ec9988fa56534a185da7a0552c50f0ab5145f83153730d210af05591f3dc6285594e23e4f8af2be22d3526e10e50c8f8af18a27d4709927a2ac6298e26a16285afa14d1625a89f07529c458bf0d2314b08951a2ac84f8e50aa2bca695943c4d42bce51432d43dc9b11f28c47c9f14f2c447d0f179286c28a1a8a15e478a684896a1c468ab21ee4d4ab36c27a8fa460bf42cb592318a51cc3464cd)))))
(br 133
(br 112
(k 9 34 0x1190948668ea9f8bb099514a707527c515210bf10c1152d12d26214e8c92134c5191b0755049982252d2c2524a684510246498929242234548328a7132a28538992845345d845184c71370558fe4849699a0ea8d98617e14e25c6995526e3cca697d2469f9412364cd4f25a5d44088d26e584d28ea17ea2931142224bc8ad12e55c9e8a2a521769191929e0ca9085da3e28a5d4a088d5445051b1194cca6a5e04fc9f25a5384f97a284358698ea1143383089150427cab31c51c8c95110e4c85e88ca3e4b94f15a46c6190a17a2c456975102234c294f10a47c668aa1764fcfb0431a65044f4a32ae48c909330aa3ec9504f9610ba21c3994d2563cc31cbb4fca7855166674ba8998ce12e7d8b112128c6191b3142a41845f4b29f65d89112b28c28c9f8b30e66286da366782a831252674b084f95a1894fc51853a5e9892305894e4a4618911465342ba56252a88952ca14625659cc388528e4fd312ba162a29232863ec488ce18a8d856894a9a9b89887dac64a51f14517a31248842a9a204574ad0bd255191612a253d851452650f)
(br 102
(br 123
(k 9 26 0xb7050d551444c48113b26e534991550ea1a85b9b2132348988c226e4485a9311766253513d5142148d4a48685384c96e2b52d10f1292dcb309f9e621c5389117e584ab05694e588878f32c23143f8ad1a22cc5f94f16a3b82644b87f28a554469331762cd2939458c498aa89e17c5f8b710d51c2fc869062ec25c5394316226494a1e3951b0b785aa6a244ab0974a424cdb0be0c24685a90e16a5686d89893529e418d326e6884893129c5d8538890912d4b10db252878504ab2fc2046c8c39562c4a38ad33a4c84b8b32ae2248789514e6285384ca82282558db1624cd0d1411562c4598db10a13c43a5a95855c7714d29e2faafa8a2545150d1455ac535470b1564628ab8994d42b455b0226243cb70914d49916229c50c930914349793726226cbe869475106ce8948ca2c6a684c8b5a9a428499354cc4d4d3055a1ac288692a3157f02e9351121d49914e574629ca0ab8d6c594729e4dc979c728631498a7a2d6132a18bb12e1dc18ea194529c6d85a96614e5885995616317ea196d3164982ad354342cc244b156429a4c91b2522ac6d936122988c56ac4ac2cce528e2b45d92f4b519)
(br 135
(k 8 24 0x2521025a8951e629e6d84497e4642b49f12361427d3511a11a588428991312b44994d0ad16a2dc4f88e0bb2dd7f08156411cb14a4908a727653c9e9312b217e30c29cb724c5549105d4d46d84c93e0e25d83291a08e29c639310b22ec4509913e5889096529a4f44295a0f8428fb1862d45887114e628951370fe16e988bf23231c3449f26a2c2468a69622aa7e135464a69852ce56ca196329e594aa83b8a314e98851a3e1324685396206b11a53c9730a144db1312ed1b04b95a15a1c4931b61a44086114626a4a49d9862324884ca8a04193216c4b86d136a786b03ba32a296e16e4689504b912628538814842b45b8a71222649b91f2667d85b8c709a4dc5396614ec28538c3564e5)
(k 9 28 0x8ca6e18650cac9450b528a4c44d834ca3aba515192fc254551f62cc7f0bf16c3cc4c9372524d52b2c64ec2de1ec5986b10630c4985f1362fcb196e16e3689127c9b9ca2444689f0994ac4d8950d92b4559311863147d89896a2cc970991594dd5704489ba7e9495128251ca196330a514ac88326a2ac7d93d4cc1a68c93148c4fc5a8d92a25949d93512b4dc4284c93e16cab933166314589234342fc728729f64f4618b54842629f8752fe394bb96325e4ecab85fa9e8d84642c97711a2c4b39452aa2a27d8750c657c9da5e17e988f314f4a42fd0d2565d82d82453f1f61dc9091b29a2ac9b9a630c598ad16296829c5d55126e2d52f0d35b4ac9432620ee61929176484a309955c7d86b12a728b31261cabb85b21a4c455c9f2425644fc624bb29c29c7513f2ac978a1abe1310863f82f92e7987d8951622d45504b93229c4f8611761544fcb52fc1622ad632ea2ec58c431b65185d89f0d61c4538854b436c4b9311562ec2d4b746c27ca19370bb3cd3b47c23e1e61d44889511a4b85125a9f8d5a361265d8771f64ec9984c51f29e4649791b4dc95858946156af8d31cc25e969330a74642645688d276a38fb1291fc2450d0fb4843ec264a71464c4ac93b11a8f87d84f9a22a83a89f0ca584a297e25a244bb1661f6628b196d25e5147295616e5145587517e5a8d151c438ab0a64eca08992aa0c41a85525e174be848a6a21a10c7529a1a29886112d3ec4bd1918a2345a8e55d416a2251916e2fc538a195a2322b4db2ce1ca9088d18a2fe988b193327c39475093266a38629294dcaa8fb0a712d2ac5b8b543427c558b18e651c9da3e0bf24cbb0449224f4314e528e2d458cad0b52ed234fcc7)))
(br 67
(k 6 23 0x12b12e909552565a8e515a9f88f13e29c8d8a300ac8d99e9ba5a236a392309fa6e5b9862ec698c725e3dc8f94f)
(br 97
(k 9 31 0x13326a124bf1372c43984da6211eab9610e212e4992918a214728d117a07f2fc99047a42508588b608125c7d90d2624a46888f1e62f4508911da2c4ab15a12e5382c44da5636c948492c21c49a8a709b1b64b8479b2224428e518a24c508ad19d3f14612b2424b935276584a1a8e10a244338bf27c55c47931266969230c7ace6dccf9a3106644ba92116715a4c4a19293565a4b88cf4fc318b31b6314429771ca55c538732c68d89b91926251c729592424b49187327a55c998c51372c44296e1021422425e9190e22cca886725c3a889132344569351b6242464c194727659ca18909f633c9b96a24216c6b07110229c7f09e8babb89b88f2c4971321cc389652a25249a96126e4f4728892321ac4789f1a251c4f4bd14e2b56d09a9372ce554b50974ac908ad0e25849e97e2522d620853a4251c99838a320644288f28c4dc2fd2936414e5883a9422146c8fb27a594728d15644d4534b513733c4f96728e264429552ca1467287291e2b44acac94e4884893d48c13c9f9671b68d85186d8a32445b8a72c227a36ca1038946284488b72b44648d90a2366284f4a10bf2d427d871672b428cc52b215a6da5612e46c9e89e94e908518753442fcd94c50f)
(k 9 26 0x2ec2ec9e99e2fc3442a98e18e9b86725a15a6d88325c638bb2da5d4b28951522b4539191334f4968d10ea16a4cc63a1a16aaa85f8a70ee95856a369f89989799e5182f46107529c2ecd11465b4a695113346c6c95d11a1465685388512a46d650a112a2149b87b15a31c5384a96e0a26c96a11b4bc908a68ba3645a98a8785d82a98e768af9291422ec4285a8bb11ea682e86d1425b85092d4f42dc950a0976798498ee12a3486891a1e66285a8a12ac14e6d94618a1765099e2661da568e215646ca194f25e4a43695d29a634aa9751b60ba5a9527b8b287695a21e5e89511b2ac4cc9f0ad47c978979f60fb2f47b989156678428ac956514a709f156ba8bf1750bf4fc979451b25348d8f719ea08a289525e46cc484a8fb5d4214ad29a266aa95d2a453c31c711ee464958ed2365345fa6a13e2ea4fcbf12d33c5d95d0423dc598850f72b463856a6610a8787b875166574f310f6244648da9a29a6f45f879aea9a9a21ee07b4648d89b36c4986790229c8688c98e25e46cab1334ac1fc6ad4526e5749f91b11e3eced10f48c46d1f0ab21e46c3d9352aa3b49512f18e5e89f9792364d425c7515a31c7b8bb2fcb524531)))))
(br 135
(br 107
(br 97
(k 7 22 0x13d11e26c672660ea9482e95523a4486290a10aa886528c9f8d90a12dc3843293226a5985192205d2cc488aa36c12229ca58ce4a45b9211165683393929a6046792b2aa4840f5290fe4745548eaa21226c83f8518da07a568b309428c450959222a8c52c421a5893d2421c43f9871322dc9495111621462a8a051a525692111e25c5982d19e1a4b689892229c4c94526a474e5)
(br 125
(k 7 14 0xcf4a4db2c23065d87b1292dc314e50a70b7296679291628e8a691d0b736d51129176bb8a68a8a3a4fd3313f1b23945daae1622a424cad0e52dc2c49a85ba865d87294697833c9da5229c638ce0e652c4c92f0f64dca78573064ec2c4a30cf2dcaf)
(k 9 24 0xad4654b26e4347093923a4c4bb84f2dc2a56b29aa591f28613c6c8910ea2149c895142678574f761c3182a56b15a2cca316b1ec4e53d0209732c6af9772d618c3a8911ee2854f11f3464e43993d29e58c2b87b2c220c3f85698e2dc679b616e4ecc394f0cf2a2a1894a462868e8a19234e44ec55d232c6464db0db2bc29e8c95110a394aa9392c656c8ea9a246b088c8cf0245192a5452a258442a8a4a4519511b22c43a9572ca8e894aaa23a8f894ac62326d89e92a252ad8a1a46bc8545352f25143dd371ca68c56a5e2761eea28cf12f4649a91f43415a7b88f2aa2147288b13b25c6383d9732bc395510fe25e6c85799e19ead822c6ca9650cb70d923e91ad64c8cf89307748c2986114225c4084c95a2cc628bb0993849e84599e95839845a6a0b7132918f718c5e4cf26a2b4588732ba3848fabe28cb88e524690856c634342465988b1ee31c7b31e19e9b86289946448c4356b262485631452464c4488e10a333c50d5123a2bd2f11f0d948c9e83334653caa867896958638b312133c1ccb11232b450c729234bc2c4f724c57417695ad65e45687518a5547292f4a4a706727e47c5889f9323942a8298cd1b209cb194b2a225414c4f162214394a913f0e64c8a189aad63849c92f2c6538538ce2c6534b32dc4649192f2442c48c8ad0ea29c949312ce2ccf72560a68ba2985396e2cc94827976244474612a20e63dc7093b2d625c518912642cca68951761fc408550ce544b11512d69c99e14d19a9f8a3145184b798510a584554a28b112a244b30b712647ce512e1549188ca5e0993dcc709b126264ad0e515f2b4a28e127e2dc3f8cf11e25cb18b112a33856a7212a25d5136d33)))
(br 121
(br 112
(k 8 23 0x23e42a524344a95d29a5487d96509736cae95a4bc5f8a69621163088f93230c22c8f92f2724889f8db162998a289717e4a4550b72525742a87507d96e29c971869a8bf85fa3e53c154b111a27e7d9293342dc3289f92e4d4c383b93e1f66695714e2fcbb11f26627e7d8bb0fe61453ab60fb3343b88f14e22cc505510a564629652962fc5e8db26a2655109716e234a38c50bb5ac5f8a709503d1d4b1058a5229a8ea9e09c9f6aa9472324349a8c52d62a829cc52aa3089a9590ee48c9787b2624a4a384b976668588c530caf)
(br 102
(k 8 29 0xa396e4c8b10ea614ac8810d60c43d883166234162ac91e3144cc9b12215e4b96f2864dc5f8618991a24f8ab9760a62d49308f93d29e21a278bf0ad4c4b713e51c3f81cd572bc1dd6d1863ec2dc5884db369b823c9183e2fc4695f1322c44196d2ae17c3f92f50c11224cb71361944a9590fe4b84f84f92a34426cb10e2624468850b72b43ecaf13d12e328bf15455c914fc2b40fe3ed1f2dc4889a9661d44ccc511230c5f9ca12a1dc5a8144af264398831364dc2789993e25c2dc931762b81c53504c933474a695926a13cb713326c57c6113d0ec47ce5057a7aa788f91a136a489e9352662d5291295b49b8c510d26aa189a92f11e50c631292cc264770d10d12b45f8af4c4f7)
(k 9 27 0x1a90d1421765882dcbb33a27c5f88553c4c83093729e22cb509736c4cc50d372a44ccad8a9116344c58b59334dc434b52461b2544c38bf21aa18869432a2ce88e26e21a9988b4644f4e50a70952aa2344f9761ca5e92328a36c4e4bf0953641747b98a1793452f4c42864fd5519e2ec9488f2de48caf94d2322527293d28a5752108f0bd13511d2c48b4dc13d570b14fc266bb97608ea385d92e2b415a51d3f2fc1543f89b17653ca388f2d42d45492f1364cc478770772f4568bf39422c3953d29c9793721a23498a3a2f44dd6b3464fc4c9390bd53ca394914f17a9e85693116a9985996223c4c49aa76232a189996b26a57c5985f16b29ca193b12e23d1f131344f709726e47c5dc7f27217ca783fa621dc4789f28e48c6c84f94e23a27c5395f2c42cd350a716a5f8ce4884584c4f72a422d1f1f64bc5e52106ca6a154979311224a828a7a1d452c6717e152c286113131447c62867a325a8ad91f0c3a9a679512f25ac9eab218a594b10a787dada949591474c55513d26a5384a4b1939242604fb1325b8bc9311f68683dcb70a909b2dcdb13e11c05e7d92e16a1526d8ae135284751315ac3dc610a92643dc510b7116c286d85a9ee1d4ad0b72ec1365a93d19c36c678ee0ba0ba8f9b215a26a7b94e2d65f855cb723e4348c88d2c51d2bc27a6c8b32ee5b4ac9452762f4988ad1422442c4af13e13227c4d8af08e15ccf13d4843656f12119e2d49713d048962214688ad46498a8e28e2d4a5a660af19ca71213944f4aa9772da4cc9d840962514a49192629489c894a6e19e4f89127a39453947262484224af2fc2c42c53d314c3)))
(br 123
(k 9 27 0xee568a913124c62a66112ad8448c616a3a8a30a92041426da8a0f64691b051a5e688651192c42c42ed3133c53c8b0cf2ca24ca7a861b6b685fa560a69622ec29a3a116548988498951368c8978814cc29a67b0e5ac8f8b125626236d3b0afa3a8688ea6a5a85a8932b42049d94723e1621ed1d286a78458cf23419e9889a8ba2b4d1244554688a696a22d5d04644d99e61c4f53b0c61664ecc394709b4649316e53c8fa3a4c8af849a5e5382dd311b61ec8e93b1322625941d446cdb2d4299a30d22c4468990d14eca6831b0e55c1b69bad625c0a24c88d16e39ac61064589884ca76518989a330e53c4ca5616a3444d54f2cc5395e28a14357c184bfa5e8c96d08ca668e95513353c4bd3929216a4cd3105f9352dc5fd311622cc539392925ad291351dc46498a3616e50c3d8af29e08c3191b51c1325b95d28e25c488c517e2b4578b32627288e8538994bca384c96d122a58bb15e9e89795f0c655cb594923651ca191a1312322629494714543418d1b166234b72b21d4d126e2be4a49c91b2ee8f84ca561322b45aa760c752c8d84d8ee16a9a88d11e09920c4b96e16a59863abe163344af15911a398488489262dc228711a229a4084d91a126568ac9191d44d4b10934a424c9911f09b2b4c70b723d330b14ecdb3342d62668c96d2ce61c2853d26e2cc9da3a5248f85ba9e29c959432ba344bd)
(br 125
(k 9 28 0x8e99e2ae9a8d917a2645d8b127e22ca693325e10224d1b2429a8db0852b6469510cf4a44a86b14e2ec2cc9d88d2c68f85708f9512cc4a93e0fe4a48f93246c2d52f0468ee29c3f89f2c41fca32bc29c97867a36318b188b2765349793f236a3829d1d15a554729830fe23c3d8c7276a1828ca70fe27c9f8af19e0af47447a7a25c2bc33d511c46c857a420e21fc851290fe18c5696a16a16ab293f2aa36458ab217a29ce530c1262c4c314e5b89e9292721a48d93323e4bcc511f23627636caf0ae2dd4f0cf0ce30cb69352ca24c9d8bb2662dc628e509f48494899a7e545450c50c3364b797712627a7292f13d2644fcdb0a759430d472622ec36c394b74cc4d4afa3e12e0c32dc9305729c2dd5f15f23c3984695e0b724c62a5e53d1b3340e65452f26253c4a56316361454497a6e29c4bc9f96350c33c5d9312deab88e897976b09390a6a7e2ed2114714329c474b711e25c9f8398974a48b0cf14d4a4618bd18a33829d2926e4c49094f12920c5485bab6564af06d93b0ea9486199e2645e8c51432c44e4950af55c5353f17656466aca3064cc5796347c28e5885899e19e908c512e3345186298616e60c3f8a311e30c630af59c33d2f46ce1)
(br 103
(k 9 24 0xbf2424745388da5e2c424c434b726429c99a560a1474d111d36c514978bf1b6484a592b2d628c6c8b10ea574b28539ca22d5913d26e17e2565aa6217eb585f8771c42c49b05a93117e9b92f27a2e81d53155c2cc5f8bd2622d4409a2464a18bf13e62c2d87114630e68937474b59632baa384f89896a428535312322149708d92f2fa2ccb5033aca6898514b5345e54529226c958b12bac489c89b29c23a9b92f1a228c5991f14e23a8d8972d64ac992442d45f8a90a62625d9511161225388d0ae2c450cc51322f8474c184c4d12729aa961460ecb694d27e22d1b0d11cc628b10732a436d930db14c2965a9662ca26ebc93261c4dc8f8d88a25ac4bc970852a45182a8ce29acd851a8e3153b16b0974c52b14e578514a8a325842cc8e85092ea18a3aba5bc286c3ac623250c51d3d4c44ec9ea7e2862b84b83156127e9d8bf17a11cc48b129a9089ba5227a5845faee0ce9c89b86b0ae314d18b1a861fc5986728e1192fd3f0be4a5570b114611ca385713f39451d512d658d6713726246426a72aae1213156113d2c453491129264c48b0b1629a5ac465575fc17ed187294d4f51d042a52a489893d4e44dcaba86a588e91928a244988b59ca23a9e93f4cc3941886715e4a4a70a308e19cab84597e13c319771622c65383390d51c59a360c52e25185456b25226c9e97e2cc538628a6a8a2cc3f9622b25453709128a284d116b27690a56618518b584c86d2c535061a6ad188d8672729997d0b1534c688d061186284a88a75141849513121a4cc8d96e1422523292e1864d4a695e1192c455018932162a68a11861622a92107528c57af211f2dc5785794e4849590a0a130c588850a322c53894a8a6284c90d27248431519262234114a90aaae8514a70af4acae9396144cc28ca92ece1)
(k 9 30 0x15a2d49a8c725e524ae89b1524f4ab9671c209b30c4cc518e52d416a9898e4f4394990fe1464798713146c31c8b1352fc930b32328684c52911a254868af27a385510b718e4f54f1a262c27e4cc9aad664cbf9470b515a2fd3b2a2296579570af17e8d8579668f855c891322d4989332364bcb090d13630d2309708f95a26218cb524c4784897e54455cc30bf43424d3d09f2cc5ccc59452dc3347f0892bc688d60c30c228c72a5223417535133534a88a5a721c247d2113529a394a893911a2a47098712a2454728a29a9e96125e46d370a113324c5791f0af5dc2cc8c88d264225bf1971420e52d49323e15ebbad6112a79870a14dc25c7711f2fd2b05193b5cc9a98b30e4bc4a95ea381b0e615ca789b10612f2bd3d1195bc598931471fc5156712115e91848c8f47c1dd2b15116a28c59835986ab8a391927226c5493f29e2769b8ad24225e9e89ba5616a8f97e0ca2d44794519a2a4568810cd2652913b4cc26c2bc8d99a1865088f0ca2541cca915a5b84c8cd15e1dc22ca327cb1))))))
(br 134
(br 123
(br 107
(k 8 23 0x51c26c8c91d1da9784d91a1e6c28ad88ea328f87999e1323b8a312f34c1629787f0ab31c614d92be4e44fd1f0b12344dca30ab2cc364cf3022825486da9a15698a660a347c9794d2b62544694119eb18514aaae622c9b91f4ec3b423a55a6623a5993f176b085891f19e6283b92e24d3314617c5986c96b4743cd1f2de184aa8a709914e97899b461da3153b16b22c2c54703b4ab315410a723e3829794735666829cf361c3343f91f36c2c4bb0c52bd2b)
(k 9 26 0x34cad92b2ba50c689194bca586888b46c4c413c7718e29c2ac2f4cc2f855867a3a0bced1ab13928a97ad628a52c7b033cab4ad670b523c23a9597e5bc47463c98a663b46795957c2f44c8ed29650c8d8672d69b85a9b64b42ac768588a5a6a4e4aa93747452c2f88f0ee4b45f8f612645876a76136a08989392aa16a9d9354cc2ac2d4a0a9a1c42aca157c17e989a217e4c5471352323029894111e344db09c8b50c22551d2f40feab89fad62fc3b52b08d52ca085d0e222c4acd10aba3a4fc770b52321dc9b0b14e4474a30b54ec96ab22f2594798bf2764d49904c97e2664985fa7e504a18db2de26e2b295a5e18e2654727625eaf8988be23c96a8a4886786d8e318a2ed2f11d4ec5bd1b27223a4689ab0a2645f84bcb517e798a90b550436c8e9852b22345491b27233d2b1310f653818c3da76688244994b4af09b13146c475332864fcbf96e2be1a636d2f1654fc4b4f315e2fc3cc2fd5f4dc46cc50910af2651f0af4ac1143a9412ca5f42e9311022c62fc7b119474504d311d25e25a478c717e498bd838aa225ea18d30fe57c8f834d2f23e136638af47434458a32e087998a3084c82ea5a2c41d879a8e0942c4574610b13cc458d114e20c5987f15f4cc4bc8f36c2445d8330ae34d6f12b2fc4bc4bcab56434c1fc9588a1c45988f276174b39263b855860d3309f9322443a8ab1665ad7726e72c698999b628ea195b1714ac4b1450e21d4ac97917c12c4ccdb57c2acc512f2663d8419472544bcaf89792636c2f8b31762fc41ac62bc2b257d771772da8f98b15e2f2979372c61546985792a314f35fccd))
(k 9 30 0x1232f2574459333849ca3e8d95e2cca18a72664acdb0e318e47d1d11f57c48c8e8c74fc38d630af0ab46caf88b1764cc3189127e29c73038ce147c9312323e9b89708d96a29c5d8c70b54fc518d91563442d9590c61325e8a926e5f85799a11d38c4b4c71766045f93719a5b85f8f60853843849915e62447cb70e24e4b082bce14bc5394d27c0e146c6288b2665945a8c738d3109d95e16a8d857ae64c43852f0af236588bf11b1c25644dcb48a727259c9597b2c68e86892e6d96b17356ca1851a662eccf09896e19c9d87712e31cd307f1c25f9550821c4598ab16e56c279651da2844fcb110a1751b2d2364669332be314519860914bd4508d871a3a4fca696327233c699554bc618cd12e2fcaf92b26e4d8d70a394e23abc9b117938c246bca7e0fea096b2ba1626185395234418a5799a1524985e4af16a67830ca0a7e29c2d8732f2574a19631a233867a6e17e2a29f92e15e4586b95134c4b467897a3a5d833434ca68cd2c44892d1261025384288a162574990b136ca38cf35c4b8a11a230c5e8b51769984749f9232c4629471c625c5d8cf2b222c578bf2dc58c4c93f28257418a58a664ecac89712b1322cc5899a0a9264578b114e5f851caf0bf334b512b2c64588e85f99a384bb0911b617c398b70612fcd11632664eccf47cf309a9ae1ae28c9995915e2669a8a3a7e504a8ae659418f25eab9452c627e578579e66b89f14e918918af2aac28314d719e4fc3889125e2bd371230a736cc70b74e42a2b985799e4cc5e8b324634c4b8c718a3b53b07150c19e579a230c48c3b4c725e4cd3129a18533c4dc618e14c4b19811062451b0d725e4e49888d9c267cb193b0e628457851ab21ac6d8c314733ca5ac21620d719a9996e58c3986b97623625c9c88b176678ed1a230c4885d8689da4dcaf0a731c33d51474fb))
(br 109
(k 9 35 0x1655e4c99730c62cc558e509128e25d3129e50c3b56313f30c3985795a19e47cbe95d27a4b4ba93f11e50ca694f21c5b95909a97510e4a4a688516e20c3289712a8d9c226c5d4cd14b2a25d51d09d9624f8b18cf27e2cc98a560cd46d330b115ec28a7866ac62ccb5866a864cc4385f9864f44d9591c2474a718e35ca282d48d9663442cc8daf223ca182543b4bca9a594969221245b8a714d2b4368710d2584aea6223a4488e8e615e2d41ad1d2a4166489321353068e93147c2865a8a9112194428952ca5ac4c88f26c1568e89926a23a38a66116c285392b26623cb08b70e62644da8a15e2ccb1077059a56a692d28a16216a3b97915ea3895a8614d614185755c420d5d097a669e82cd3316247c3888b47416a3b89327a5689894d1161a44288910e2645b8b128a5ac2c96103d12f5d49a9470e222c8fa8613f58c6b16329a4186892946c4cca291d614478af5fc26450cad12f126558b196e16e3885691216e318832562bc599ca6684bc9a87f15e194cd0a72a4228811352c420855099244988bc90a266694c593114cb692b30a12933545133286214ba945594122729651841529aac21ca4bca29892c231c57a8e29e2c4a589715e624b697519a544a289995a8e831c5195a2444c9da03b962488cd1794bc569655342b48b35cf711d11d31c2bce526a5744793d186186999290c73b4af94f15d47c47c8b13e2cc518d748c2bc4bca719e5ac8f845a4225ca1896a56574a293713515e15e26a9b922122958538fe23a5a897ac616aa29212ba14e47d313dc3dcd10538b73dc9d8e113e2c43f8610ab3446792f0a94d4244b54ccf3464468a1)
(br 97
(k 6 24 0xa1867975384b112e50c5f81c2679223944ba7e16a4593113f28e90955147474344b32568d8a1ab22423cd330d61f66693d0fb48c3cc9f0a759c6b8a3)
(br 157
(k 6 22 0x132a395926a484a184acaf23e7985da6215e9b872a3628e46ced28a11d33d330999e64dce112f35c2448d92f28c47ca389722c13295858a6622c7693f34c6386384c9ae4844a8a32364fd23464668f7)
(br 140
(br 123
(k 9 35 0x23609315652cb1a364b4418ad4c42d4f30e52628f82446894b4c4ed0a68bd3cd3d0f351c698559c65743cd6b12f50c33d3f16a6c4d193f0ee58ca79512523cc9789514e584388e525a214568a930e1cd310f32645e8b130a958a689895f15a58ca38a32bd3707f27a2fcd189a93d47c3ccbd11f24c47ced12d1da6786396e26ac38a789eaa252cc1973146978599a651c1ace316b25e5d4b093d12f5444bd4d1a651d790910af2d53112f0ed52ca792b2be2dcab9374fd1d0799312ae4fd1d0ba1c4a388fa5e2b44a88f1da33c589350cf26251c9a91b162b29494cc2dc5898a13717a2f29993d2444dcb10be344628b75145644bc9495d0ee28c2e94d12b3447288b1333b42acb5152152679374c4c28ac8a929a21c5e98116262897ad6262a293631e0725a823c632c4534692ba3144a85888a22418e558388910fe5687b0ee2d6358830932fc698978c60ea4784a93628623cb111f2565793212f2145684ccab47c598429a6624319352c215f25e4d53329e18c990f6162a19372365384991615a6884bd330b54d44d54b23626a9692935a2362e84ca8a18ea695915923e514ba849ad6584318b32622c44594d474b73342f224caea5e28c5995f0fe1626784d4ab28e23a2ca558e223a1e9450b1932588b596616b2a4a296515667a6605d2c5370cd07325e4dc4b87533d4308ea5e3d8958c625633c871452ea3943888519e25e5589718e28c598bb112204610ab0652c4678753b433cc50438b1156162998ed4bc628a931e53833c991264580ee568c7962b288130a5742b4750aa314a68448c512e4f490a6a132535453ccd7)
(k 8 31 0x578e10af33cc58bb98e28e33c9997727e31ca8a3a2623b89711d246a1857ac223e12e7096e19e3988e88f9a24394d0e11ca15ea38b746c162918b729c23a9789197626e7297f19e4d828e4f88e8af156978b713355c8da3e50c6286389f932708a7136b18638e15141228e92d14e3b4ae85f2ae1cc245592524d4978af2c22dc264e128a5f88f858d1f0774bc6288f13d5bca1a9e34423e8e8a72ecae857a6204295e0d42285530a1943b95d2569693538447cb708725c16257a421764d870a6e07294e33c912c25443949b4cc2dc26c9999ea289791d1123849088b1524cc589a610e2a49f2865bc9592127a694c288f18a58869a5e5d467899aa261caf947058a664ac439872ea244a69352be4847f0a947c2a8998ce25aab823a4c962578b30af2b42665692e256459ae798cd))
(k 8 23 0x11d1da20cb68e121cb195e23c4b8b310224c8e9a625e708999560fe57993346604c19312be58c41899a6e23e599432dc25e50cb704e23d470930b32861cc3322c9f855c3312e23aa18b704b2ecb1862a66266c188112f51c558a3926678a393714f26e4385f2ce16e9793110610e598b3926242668d915623c9f8a318c4bc50c4e4665475d4a082ad1d4d44d4e10b51943849c912296c284395e6785794729c2bd551ca334910b725a4d47293912251c5394325224cb69492624fd23))))))))))))
(br 121
(br 107
(br 131
(br 97
(k 7 22 0x4e89d946206a38a397e17ea995b28614239894a561465fd335b44393d2aa5143b9652ae13ca493b2061753f0c54345d5171571428988189e9464e48695528a34c9989f14a13c8513d27e4882fc9d25c49c244d312125c4cca308f2328184b97e3144e96209391e4884d92e2749485922628e4acb59532064ecb19a527a4585b90e24e484a304f5fc2dc9f36440c5f84892728c28d212862146c87321a4cccf)
(br 125
(k 7 23 0xb14cc948af10225250ca51b24fca993b15f16258d231214bc16e9192f2524ec4a5272b45242dd211ac4cc4ca562522c4ab13512f48d0d18f14254891926246a384b4b71b256d17095a1a1429084f10e45ca297222e54426a5293f49c4e4a2a4625e948295392c434c578d92ae4ad3d1731b2594a795b28651c9d929604aa98a13d4849992927651ccf)
(br 139
(k 7 25 0x2bc2d95e2944893912a5ec4a52b2fc4f96f1562a44b4ad10a28451cad97b28648c9c89b0b12bcb70b72c69989f92b0b74cd4b07b2e43384da062525542dd2d1031ac2dd331724ac3da3e12915e6689522c2dc2b54723e48c9785ba521ccad92b2661ec339030b72bcd907f07f4fc534d90da1a622d4523212647d3311f40cc5)
(k 9 33 0x1620772342e8893141cc8f0c61064d93906725e358589260b63f89109f364a384fcab2965b8588830fe5244d9a6232434969210d651c851211724b849a7608326ccf5944a93318a1263b88d0d609a4385d0f618a5ad4f16b26c2bca311923c2785c8da44c948cd07f13d5046696e3642445b94212a2e4a51621622dc4ba8a29e26690aaa2824848c935292554a896d19e6249c8af2ea2952d1411332dc1a99d0f621c2942e52121a44c9fac213c2dc8d1222fcc48b0aea11a24aba19a314869022665bc9f92f2be172a793b12e2669587b15e2fc631845685b92914f27e2944995e25c50d1928e4ec49d2b1b22428989a89d0966549f88f16e314898a530e334b90ba9395046689aa7e2948c9632528f84e51f19aaa84854527a284668a7a3e244aa8b95e42ac4f46696e4852d05ca7a5546c93b15e4a44eccd2b42928f93b28e33c8ca1a0489566689f1264642e88114a34c6c82e9420fe54850a5a12d49cad06999a434b712924e898334b714a5cc6c89b22657c418cf03e34c3dca921a25c488d619a4b4508a517b314a290d226364955ac4d44d54719a16e4f52113d2b46c94929e4a44a5132761469c8a994f29655847ccd4fc4e50d16514a96aba4589d89f16e16e4d8939161b25792f0931333354b0cd2061b257a4615e2a44ea6a1164b85b92313513cd312328e654c38d328257440893142294aa8f616e10a4e8499a65581c44ead62849794b2669582ca918910731160eca18511569499a568a894b27e4bcae92744c11e4e88994a22c5884f2ae5b4488214b75142c53b0f626c3a8ad25e8c8ae899a6a21c3d8595194f46789aa5e27a42891a8a26a9589ea8226a0ec568cf49c24c195452c4575132e42ba348970f626c9492f2f223e4992b09d5045551306311924ca311951413ca99452f26989a91f40c2bc952fc99))))
(br 129
(br 140
(k 8 26 0x1bac22ba2d6a28e22ca5689daea2144cc8fa3a23c1d53d09f53c3d82390e10a579722c48b8d31360972b44f8a913a51428a4990a2045287f06b34c27c578f626ca70a526a2bc9e8932662ea2e87b9520d61d44d94f15eb08a30af674ae91715d2c45ac8b8cf162a698a22c1b83b92e06e5784f3020ca5684baea4dc2154510e1c25289d11e1626982893e1b4b925a1fc4d8a92642645288e90a6049d89d102174a68ad1525e48b8529625982e4910aa5145685d0ca2142e53313628c3f8589524dc5285493e45c698c61511511ac992f20ec4ad1f0a62969e85b13636c9d81d4991b65885518a5f8b58b189d116544a4b2e5ccc58a894d25a52d2b13b4dc2051715329c27aab9334d463c538cf51cc3)
(k 9 34 0x4e8a1484998e131e2344d87f2fe9e98108b24698955089294b593f0baa4257833c5789f4843f89b29c4c4a0a9e053a42595310b94d4a909f2be554a692727e5449a94f2669585c93211657c579a60a26185692118730c679274b4294618a72d64cc4f94708b2b4478671522649f94f1a66c8ba8ad0b91865aca994e544c494d27e53cb28992c448461a7227a33c30d7527e13f33cb930e19e5492d09914e2c4b59ee152a789e9a613e22c528679662644ccb133429c519812aa4fc529212bc2bc27cb916229c4fd3d1b22cc3644b98616216261abe0f765ccf0c319e13666895162485334ad1d02949e8c3264408950a62b4a189e9628e8911525544f49d2621869b97e26a14a5ac5194e62831453a62364c58870c34845c93911614eb5899a962bc598989552fc18a98a9a166a091d45c22e6288b9722cca189aa7a282958c316257c5f93919ea485184e8a311a08e3385518a1b6358ba9522564988eb6210a4f5310539b6c481aaba0f7264710a70a34f4a19491225049095a5c8388b607b1b653a9e15250ca48aa9352e48e96315e2cc43854a4224c04929e6d97258cae92b23a2b459b0e1724d490b3613236d370934e429c9512e4b4264708af1664e42e88114724d3d22c3142646b0db1c49f89f27216c548ad25a9984ccf714c18a539620aa29c185410af0b654819d752e42e424aba06e2e4990b94742bc9e8a7146b28488489729f84c8652c414e9a98a1629999e2428b82647f19b1c4a78b5845a82598578922424f8438992942955d08b0fe50c3895a0fe28d331272c4484a1a2e12650c8b98a6689a87f13e2a4588ad0db2649c86d94a1324d4bc93127236d1d09914c2a44c893139474c48a0aa236c6b0a789aa56a09532c647429a862ea2a8c52fd1f))
(br 134
(br 123
(k 8 24 0x539265c94d23a51c464db2762c229c9d12a1fc4d899aba172334b10a713b24ca304fc8c97253c8f87f13a334958811623089129410236d1f5041564aca68a527662952256464cf05d2fc9685394b14117e8f9192cc25aa091f3025545f93b14a2a448853972579130bf12b474b992d15e27e58c59a3e19aa08a2a764dc4d88ca5e0fe9a83f93a19a2145fa2626a2148d0bf2a49903a92225c2cc5584f9726684895e2a462cba94615e2cd390a31242a4578fe28e3346d12b5c428a958af33c3352d0b934c8b)
(k 9 27 0x165314314fb14118695862ade2566989914e14748c95a8a46430c7da5a47428c3ec919133144c87da7e055314af07d95ea7889a821632145794e0b12bcdb1660af2c4bf14b11d2c4898d32d6504cd5444fc53d4725a2fc44d414bc14d474619492c25049a9310e22155125c51c9b8a389d0be2cc9b8c30fe9593529e464a491d25a34c8b13f262644b986b28e164a9aca56c5891929a5bc9b8a4a9628e95869aba628a71224e49692f2d28b84fd750a395e2dc2dc930b6204cd09911619c3d8b92943584fc5c95f2762826d95e1945b96b44c3689109918a54845caf2c412216d3f2ae1acab14112b151505571525182453f2aeae86294e26e8c8458af1620ce898951524b862a5e11d5445b96322e59855c4c8b72bc504a34b4232474545350ca254968a916e4e4990e60f68b97e8f84e49fad210a15e5ac3153b0dca098325e53c24d3f55c3687d8b60af14e9593f25a47d8113f12b3141d52d2ca2828f95d2d61b44d1192d6398c3066a7e28c8b09792e256cfa8a0a355c7f095a7e3ec6196518c55d3708fa7e544c89371362fc6d9452624bd6311e6783349c96252cc1858a924d42c4a32ae1a44285899e47c538951520e15444293128a554544a51622548e829a5a30c4b517141306de8a708f14acc82149d29a5485884d93a2a53f12d0461dc4fc9334cb70991864b869a5e2ae24c2564c839aba8f84ca7e13c11e6d8ce1469d83389bad6a585194e23e4b88c8bfb5253d2f0a75242564294f0d434c4906b0ee36d4d12b1f636ccf1652c4b909d16222e4c43b8b0a92668a69520c34c4a314b4ac65ca28a514645d2f097a329d85189599a1551f31533))
(br 137
(k 9 30 0x204318e112eba8f719d5545996d1225744a87f0922fc2dc249213346285d08d1c4b09390f75142dcd909da3e51c1fd2112125c5749c8ab10a2844496327c938a68912bc2952b0c55142965ca3a2d62044996623e27c49832a8e4745796e16e47d3f12727e27e468c513e2d68f88faba5442bc629ee276a188f8af4e40feaa93d36d4122c5882d6a393931e2c68f89f2f22ac4b9210a3946ae89ea4e0668cab589d1d4a28f70b72cc8b2ae4bc5fa5215e10a4ec9398a8c8364a324e4fc0ae499ee1b2588b586a23e3b83dca50ca5c8a11472bc4f49b92923a3a86c8af2464a83893927a30a3a975145246b1838aaa1169b8912ba2ca4e9a311f1dccd0b597e5143289516e4dc9789ea4e19a5293f65416e8f8a894a25427d4528628a9796329651c9193724e162ae89d0a5061515291220ab2dcd9142bc84fcb71193dc6c85ba72428a28852ba2726c8af504990358af11f15e2443b96113a51c8b1569f94d2320cd2bc5fa5216e4fc5fac62844fc4e54b2322ac3698a16e93852cd9252a28cb97b2be2444289d2324dc9795b24249c8f9612ba4746c8ad5bc334938af2cc3144fd1f2e5171550708ab2b650c498a52aa9c98a06919a294af28e5d52f13d4dc2a46515545c1fc97aba2c627a9f95f48c4f4a88ee16e2952115558425255cb72764bcb093f2a23641c4c528e2649d0af06514a364a393a988588ab2ae13c4f9292c619a5793f2b436493a8a29a1552b53125c2525ba3a1625c9f604793a4fd3d1164e48e95514a2c4ae9451221f608b2944c87b0b6a592b146132ab818d3f20c57c910b71c4598ab07f2565884fca8a8a938ae89d314d90c50ce1024e8b123a56c4f9421170fe6ca5204327e6c9472d622c4f8bf13a2ac4292e2ae2946297b09e23c28d4727e27e459434ecc3)
(br 139
(k 9 32 0x4dcc515a2dcb092109f1dc3148528e5545d43348b15b485314fc2dc731375242b49b25a19a20446899306294c88c510630ca48d92969989f89518a5086192216e3381b29f96e16ea58fb2a44ccab07329c1fc1fc62a7e5882aa458a913a2c54b0d930c4cd2d4ac266a584598a8c82dc7f2cc266498a128e5c92f14933e29cb79612724c4365910c55d44a4a299a29a90894a5e14a5c894a3a4ac2753349c274bf05887324255426e9f99a29cb70b119c2dcab0b2a665c92f0870b65f83f98a4ac3d8b347c48c4a52b23a1b249d310d948416c3891d2421ed1f05b92147c958fb4b449c4d9294bc2c51916623e0930f68f8b6464a5894a56314bf09524453890972578294a793f0cd4c4c51562e45bccfa6647429e5ba5a0a74e4c309f0fe8c81fd334849785483fa5660c3989d2fc2c4594c52bc53c594c52864fc558a297e27e5793119a15e9592f15527e1d46292d5cc2fcc30a6aaa50c50a4215ea4a520ee0b130c5ba9624c2c52b2922ac8e8a3a6227e4a8af364d3)
(k 9 35 0x152b093d0a525660426aab93e53c6d88f2e4408978c54ec53c4996e2464bca395d26a4dd4905297223a428c547c314698ba0c21ee5485d33c36c9ea5a0ca214ad09d01ba664f4699872d62bca78870da36cb91521fc26a8f97e25e1465448e92d47c42896a4e13c248af12223e3f8d32942a447cb908414a4e966968932ee21c4f8490ee51c9e92325e49c36865266474a889a92e14a2cc5484226c4cc9e93528c1d43105fa8e5785ad3d214294979a623cf708f13324d450bf0ca2dc598af1465148e92d0af084274a933c2144cc9312b2fc632640d2a589b27a0fe5f8a312e14657851966132a28a299e0841a8448920bf4d48e86119e1543a8890995145794f2924f5b11652b46298929a9485b89685c95e2dc2a4c50872754f32a1ac4b8a309318a6993b0cf15628e50cb91291ac6d94906523a33d1f0db0cf515370af1742e45296623e5b93504489d2dd2d5ac2e55d1354848b048c4f45f8cf5944985d1522dc7728a1263186d1455ac1b4230bf2bc24d1d0750c424d292642681d4b917e5685514a3066294d2c4514428a50429b62664997525e48425ca518a1169a8d31272425786d95d1ec10e428972ac0da55aae1755449aa561164dc9587b09336d452e457c9186512324c8f88126a4a45489d2cc2cd2d0999b609993a20d6b4f44994518a34c5292115621c9189b2dc1d4678c511f0f71a6498ca5894e0a327c6789107f2c4bb8a888513b4f49a96357c4b8d306293728c27c851221fc698970ce99858a862a24386992d4845fd470c7a7610ac18428fe29ca18cf2f6266a3845a524784b94b2fcc3))))))
(br 95
(br 139
(br 91
(k 8 23 0x61aae1a626ca58b6126878b28da2546295509693a1fd2128a0b915a9890b1322248386904ea629699a4743353910709d4c466a521c24c43dd1d28644c5c95228a4a53706b0548e624cbd85293a9f8c512a53c19a1ccf72ac294b90f73948591310e8f8731265ecbf96110e9f86d2aa252a28551a643c47d57039ad62d97323610e7289526e26c9707091d47c618948965ec4d95b29643cb09392365a81fc6108d9c623e7b90b0a21649c8a715a184688991372e4899635944984992a1c45947718a26cbd)
(br 163
(k 8 26 0x43c4993f21e2ecabac2a28c34c44c9852e25a4a0852a7215f2ec4ba3e0b14e55d0abb0a4652123618a1ca8791b10e27471a6e23e315291395cc0932ed312bc3dc9711e34c878a91215cc5693f4c4448b129e152949071575044a5431312528f89887b6044c91b26e5955515d2724c5490d113a2a43dcd32ba4a4b18b114e21c9f88f07b47ca48569764e429ce314541c67d3711f0e123e4ca320da1a6989862aa23d1b4b45a4a09632925849f93109747c2a43d84a18a9c8aba86236538ba93914f264b198516a23caf21e2c24e4bb0974dd0d)
(br 82
(br 205
(k 7 20 0x9c8f65fc7b95ea79771365accb8bd13f42cd6857a262ca42d434c427e859394dc2bc9c96915a57c8ca561034c48c90d31e2ad2f12b5c44c472a522621a69c89b2064fc979372868e87b89c8bb1dce31432422bc5aca191d2f69c88ea7e2be558a7a322729590b26e4351f)
(br 175
(k 7 18 0x2625652d2964fc729222962498d12f2964fc9ba421312ca4893f26e484a5a3a2cab490d048a3e224478d14e45a45ecf72644847b830a725a84c4b498123ad898d2b229cb89652722c4baa8a262484a297123a2244e8bb272b08a288fa724ac9793f23625d570a92322f44f88f19a4346989d07f2bcc5)
(br 85
(k 6 18 0x3892d0a92642453113667442ccd0f60993dd290cd3942256113f2964e89f8f71cc4ad1b119262578948bda624aca298a10b262435b133a0dc628a72ec46c2453f2b42bd39)
(br 235
(k 8 22 0xe35ace28a192656497a6229e8d97115e30238c8ca5a4ac2ecb115b31a34c959314744650d10327e9088da722322248d92b26e2445798d12e5685e9321432422753f0a94b44855d0754c4868c506b4643d870830a86394d098f2e660c97a720bb50c8c92e4ad1f15513150c6191325623e4b53f2a62264c4a19616846448ca9e2424388193125a29c87ab285853c5753909d4b44b5451394844c4b95644ac9c93111e868ad1326fc28a819812d646c5e92d1a14e48faa62e64acabb5a17650ca2b660ba4e4cb87b1322b4b191f236484e29ad63c2629692128a18c879732a69f82ae98ab246cb9b2a2724344b5452421ec57903236b8834d6d47409d5753123a51454d2d464f71071c25fcc292b29e2ae9695523216d55cc0a620d29b87b895a72a188c91320e53c9f939286314478d351529)
(k 9 39 0x2ee40c9706b34d0b4c426848a320e6969132b236aad8a19ca09a548a795e2628e8e215e15e3d84b0d418405095b169c84d89331452c0c23892d256c58c51723341cca90810144b87e11d3dc629120614643daae0f718ab293f25e2bc9595525a434908b0ab20e28e8811143dc11e5788962cab89f0af25c1fc3093611e398922c227e47921272474390d32c24b41c97511e50c87bb221655c9c84b4f7244d1098848a5a2bc7115d484728d108a4340d57527442c9689d2ea4e4c311d2424ac4fd7526eb8806b184cc8d7b622bc9c8b2a1e2cac8853d0b2b6aa91d2b26544ea62314228e20c612d3f15b41c869761ee5883d8ab92d1554c41151d04544c7109d3444dd710af12e6183886a94813a9684e9263889f88a4e4ba88f1392446185497a124e3053d550374fc9b85da723889c91e071594ca861302488caa425c427e2487b5d41021ec712ea0f63086a27268a3e2c22bca7027d3125c2a971242362448449622e48c84494e232488d8a3a216b08719861c25795a11e584345392d42bc16d2d23e44c02896aae704d689491f16a26d391394347087712d29e316a296135a8c83083b8652248cae22e499)))))
(br 73
(br 208
(k 7 18 0xaa858a16504ad2724a47528a2043f8713143949d0af2643715d132434a2972194514950e50ea314bd0b925e39442ce323246c8691f2d42c48589b13a23c17a2e9c22e46682d47526461066a5a47ca191b5942f42e8e305d50c1c56112a286668488f647c948c515a4e53107115a264ab0709322b4a7)
(k 9 25 0x1714fc4e51328a25e8693123246c3dd2b13f2c22b48e97124227e94898a922e683889a9625e8c89f8cd18a0374fce125e8f82bd5b4ac2d43082e8ad46446d3f13a2923847f05d31438aae256334899321c23942d4c523e9c82a16544c17472a625248c94b05d43452456a3e2320baa4a562322e4b09812564c88f8e54e45113912b1c44a4992ae464988ad2ac51431a4889d1022aa4a84528a314712522aa474335292324b42960fb0a2564b54513a21c5e93208c8ea4a46284897a344408451c455957654a484745a93213a66ae2155474a085aa525245552d26225e8c8b1143394ad096941264654334578891c223c751ca568bd0af2c462aea2523942e2a29554743b96121623252c98a5a0e11dd490c6aaa19aa28e10e13142453112c55d1f1131ee4c4628e323ec184c8bd16a13244cb11843345e8c52164a4568b55044fc97ad22eb660e25844c56525255c8992b0d10ba604b897508a2d4b0a8a4fd650be2bc8997512246c859712564b4ad13f0cd1145a9212265155d0b92ae252a1aaa27e558388d114323d3914e2b64fc3a9612864e44e91323e4c8eb869a72514c692b13a44cb2ad215d4fc4c53912b514555632d21ee8982eaae1454a417531464555211071b156c959552ae4e52d0bb2ac6102d9194a48592d18aa5850c308d115e55c8c8a74c44a5072264345152b1295544fcaea3e232a58474f72261c27191f2ae9c8a216212d12cad2725a4698eb95e12e988b9156314b0a92b58091394b51662e8c50e52545fcbd08112ace87297f2c4ca82ec858ba0ac0682102238c8f839166314558961dcc485e8d11c43dc4a8c51ec1c44514e2e425470ac20751c48692d27559))
(k 9 27 0x539322ec548b51291a45a5030a94c4728549452ac2649d18a10e5888fa261a64b48189d06216c3485d23a6182b52113a23a588c52164343152911d46447d690e11522aca28c52529882b47532a5388596a25a6188e830a6230d036843a9321943996517a394718e110625c5a8d309942c264389521ca5d82bc9911e9483898a2742b45a8c5152448968c608f16c6984ca061cc244629561c22687107126c3490208ea5a4c8e312e5243f91f0995a43984d18a18a55420545292708708988ea5e85a95e057a6238c6997a514384b5176224688cd1842a42f49b15e728ba0ba2965789744c2ac40c9911e434908e12e4095384229955548e82e93626456cbd1293141c83852d26e654c28b32864889caca1324b5190e12b42bce512d27e5949ca1a5749084c8e1292a2857a061ee27257a262e4b15ac0728bd3dca287f1c6ba9222cc538728650f6514259522c229ce10752e41345849b92b2d42e8921225585a83aa3e1ec810e14e41942f4751c407f1749130c4c44098a0ba0e26292a02083a8524fc9b9550dc628e512a26e5a84517425a2e8924845d4390f6232c492b19116a9c8b92c44b40e44f86a55c5588127559)))))
(br 104
(br 129
(k 7 28 0x1772d65049e95f29e26e8d8baa32232ab895a7e43c46c5289911255c4b8874bc9c84a9766144b4499492825546693927eb28ba99e41c4c4aa8b1a162444c84a8e221ca793947c43c8f887a7a554b93dc3394f2861ccab9072364e43a89693a254698bb12e29c678db132524a08871312444b4c3172328b512b2764bcb0889272a28a885d8e212a678a319a5d4968631434bc1c8668fe46c2ac5507f2d425c3fa7e15624c4386714e5286d93634d1d)
(br 94
(k 7 22 0x950fe5290717551ca193927a25a7b9225545b84a89126c1ac8391d0fe6986990b08a5242a8492c25549e8732e428c650da25c244990931ee46496852932a88518a38a52443989730c2dc434f71a61eeb2a8a14523a4c94e14a2442949b0b2174b5)
(br 73
(k 8 24 0x9f92b05194a8683a86506547421d132aa0caa289513610e44ca52640ea1ee14a868fe1949913a0349d8731760e557086913264368bb0e683844d2904b9722768c91b4d423e12a3a23a9683a91e0f441c89a8a23a2c87b966122369550a51360f49512d236474cd1c44ac5b96a9893f0f74b43995b07747cab91927a27a4d852a5233c28d2f09694a4349fa8e2ca8988fa3a15c4386d0952dc4348997623a5a84ec7b94a838ba0712942dc631364749e93112a2ec2ec8714324444d0710734d39)
(k 9 30 0x1a616629c9c9452445d8a30e620e4e895819a327b97129443c4e87ba56668399362325987ba8a2e42749893f25a6184e90f21c4d49715d2528983888390f25e25d1910e4ac4a51355c2949a8968a619cab91911941c6194525e43c4ba1a132514408951669e8ab9561862169890d28a6787f11313b4649497626a4648687f36c28cb716c27e4b4529431a659433d512264a45b87f16d1d09d1292951b0912725849491b16a3345ca922eaa383353f0ba6149d85989d43c5c8a7043ca51c4838cd2162dc558b6092ba88793f2645a81c49d28c28c16d0f4e414e9c8950712e42e49d2ec28c478bb0fe2d4310b192b27e8391d4b41fc2945b27a28c4c8b92321ecf70cd12e29c3fa360970971eca51722cc6d8bb146274a082da7a51c50c9513e0fe5a95f16e898a89190a50f72a25c85290e334558e219a5b89daea19a26a5ca361561125ba2622643d0b25a1f81f8a99ee4dca38a72c642c8e8b70a525c3f93f1760ba8785599a0fe8984e8624e53147c3345d49113d0e24e8679320e24486194e19e2e8a516e2364c45d95109228eb088ca5e5d48989e9351c4449390bb0e28e8d34ec26a5288912a554b294128a1329b93f2162164f8b927a33c9c9733dc2454911910b0ba4e53110b3342486d1864f4a28871761226793f25e4752d0a3089294cd8550fe2e49f843ca51cc42cbb10b21c23a46cae94902a2e50f07f43498885a264888d88794a2e47b87f09217443a321ee1ee5289912a0842a88721e2e4334711194b48993a0e229467859a361249747c77))))
(br 97
(k 9 36 0x2c627634c568af098a162c8c516233c1652132250c9e825d0b65cae8732922924c51b1314e428a4849e8ab2e21cd2b2ba5949caee09d9c64b89f1561ac6295b27a50cb9a6a22643843a5a12e81825d132068e84b89d0a54849a91d0d650c67aae4a53f11b4644aca74ecb085e9321246686d16a2743185e93e10b4ed8711b6743989e8fe5bca9885a56236236cea1a236268958bd5144ac5751b25c264c98b625a948bca424742d442ca313a25c3494544c2cd630c509727a4d494a1644d3f03151b4649f92b2522528e92d55c564674868baa4842c5e89f28cb193f11316c3988713a2d4ad1490bd1468992925a9c8af9492c652c5e4439692e257cb1a3618a4649691212e4e88daae172b09532822169588ca7a29c544528a716a4fca99412c655c8d9320a52ca8599318aac8a28992c49c92140d3716105b33c5e82f53742c2757f2aa4344f5491613149c89d8bd46c18a4e8272625fcc384712e5ac2b93927e33d032e626a8e82941ac3488f2749c8bfa16314a4a762325687f16a948aa8c505b2751317f07f28e4348c93a5788d9370b615e9491d2065649088115a5884dcbd2062bca743c21a51827419d294eccc92130e26c5ea1e26e69890a7e4e413e3597b27e27e908a3a1a23ca1a5a0d343462939146544399214ac4f4ba8b52925ac9a8cf18a4e4a08ab2aa4ac9f84dd1943d030b105b4a485a261191351654721a2ac9589594e44c224c52bd0709d11b1cc3389b1ca474898b50fe25c8786290728cb7)
(br 90
(br 94
(k 6 16 0xea3843286d16e514236aa92a42c4d83989b43426469151294514349520693dc528e115233d1d165136a08718b30c251c4d87521a08426c9910633c8594124458521)
(k 9 30 0x1132324a4c58a48921eeba92110f4e4274a496611d4eccf08c93e4a49c8cf1366282e5352322a4628810e61fc4da1a2dc36c9588990726c8c887a6a13236c718a52720d24aa1a1ee4ace10f72cc46446ce1314af09916220ca087b10e28e6292113a1a88c95a29227643d191434a42187b89b13c3f8bb24285851d351ee5b4ba88f1662b456c43d4316e3dd1d27e46c898a391d27e4bd2b1d7256aa8a292f2568584d49f41c274224ad28a4d521085a4205944d1d14458c4bd1327e5844d94519a5655d1075045543589da3a23ca08c513650c25c5d8731ca48440a8a1122b4cd11933c9f889a0e302174e111d2c52911928a46c1c256a52a484d4a191928e2bc55c7f1435cc5888ca1e33c1fd071362dc9909a604a4a1a2262bc9f96325608625466c5916227d0710d33c4bce51669c9260934d43851909914a56c9784123aa896d4d443d3f19ace88ca522aa2e24649919e2e46913b5742b64c84ca76898126669322e4898bb42c1a48c8b915e1229a8e146c5742944489107e4746682130a4fcb2a6ad88a78a9a3aac89aa9211327e4ca82484464555530b9484518e52ba172858a996e524ad08115a51c8d95d2aa4a4909411321a83485caa2524728a8949464ac95d282248185352f2504858cd06a124c29292ba554898cf0db4844d1351352da8d97311b4acbc94325e554a3857a7e41c5450b2ba2761d5210ad1c21a44895129217466965132394a7a82ba81fc488a51722769a8a88b94645b8a9264ae9590db5242c4350491350d05516e384a392f0e54ec9a9072ba4341a49912253cac8cd23a132678579469ca3e12b4642c62e8a347c21e8ca1626c4ad3709f5244dcad1375844fcaf23612b4653b1794bc4ecb0a4229e47d41056a3a4644d9412765d88ea7217211d21d1f2566789d87b93723e8ca0e31441c26a8fa3a504a493733503))
(br 83
(k 9 27 0x2c29897247ca39892924b43f8930a52046254525214a5683a8bd1462eca293518a584548d338423e1a8a52442c5390515354649908395725a2ec6295f5145c85ca3e248992be4d44e8c525242c969594f447ccf13543c5688f8ad4dc1fd6123614a34d3929212e15a488a524c5d412e5c95a27a488a928a50c9b9611364e5310bb04b0fe5bd2b12b47c9c91b21ea3858d1917a24c8390d21e0ea2ec4d2c234c204690a312e4c9393856b10712b47c8d8911325646d89d2bc2ae0bb12e248892c24a46715e4dca512214c5b8a312d17228c948af27a4c8448992a42e49e8909c246425c868e51a63dc909374749492d2365889888dac24e81945c9324984098a23a12a0f44e8e52424b5191524a4a39490b943c5b852a162a27088ea3614a2e55d10f216aa8aea0e56af20ea0ee20c34c812945144c49b2a42944529223e29440ac60c5294950bd28c4983689d2b440c8f90e28a588890ad28a4645292217a17a4992d12a4c82b4aa972578488aba32206a19531a633c2f4a312d4dcb789bb1a2a2b489592f5149089884da6e4bd0f1372a68da3a20e40c8f91b26214a4885797a3153908c88c95a8f85da1a5142b4930bb43c1944d09341c24c8694958447d7504c926698244bb1b654c9592112a3dc8e9072bc43c4c4a54e412a4c8d21620a50d4610b2514328ad1525e8b098a70b0e12215e0c82488c8325d8568da4d446d611551fc228969320325484b4bb11b544870491ee54c3f89b50c63d2b09b11b2e49d08ca5e46cb996516e6989691933c435450a51723dd0b03d8ee43434d2d4dc4c4349590e52b49a96121a50c9e89a8e64dc2ed1d0af26c8da1e10e4f46792f0b1524c792b1ca4b469a722aa25613e5d85313215a55a3e33c474591192744ad4526e16287852a1614a6285d48113a2a4488af27298a061321592a49b2f54f)
(br 164
(k 3 5 0x2625e88111221a668b9)
(br 76
(br 181
(k 9 30 0x2545591f0964a41882c93a27ccd1a608a8e82f84623c2746906e13d2551307f12a1285196528a5d45989f0ce40c5d0cd0beaa8594cd25c20cb915a1c22748e8a311e328a912d26c2e45197a0715944b4b111f4d49c92211d28a4186311e17c4d47f2262544d85c97a276708810d4376224bca3e28eaa8b315a2444b89d2bc20c0c6188db1c60ec0c8949521ee42cba9451296342f8d23f8478db07a2cc359262542861e9120d31ee3188933424c6503588a40840ca30fe2a44b8448af0a91ac5d07f1a4328e317a2482e86927224c1e92215e24c6d8631a64dc2cd0b0714a4674e316e25c3382f87f40c2046517215e28c319122721c4bd0d2308258831a619c4b903102096348450fe0f441c4795e26a5c8668862528993a52831825c9321e668671b634c24c4b94a10f25c368e11a45886997212633c8f90b21e518aa83f84747ca78db22634c5caa625a4d84d87f2722943881d24409347c8ca565e46d88f27e23a8789b0c634c4895e1a63347b86d97226c8389727c4d4528af09d53c9d88c8c61ee6988ca0e1b66790b40c75)
(k 9 26 0x9491f42c8d8651222bc47d132aa1375dd0d14328a2bd350d31c22c8b2ac223e434bb9720ca6d895a062aa4a4328e128a9c85588f8389514ecc58b30c619a8da6a2c45050d07546427622a8a26a07f1d51f4a410266866a6a554439191295b436a5a19a47d0308d972328a909326c334ad17a26a4b47189c89aa768f90d1c25843dd1910d23e8988f9721814654509d89328a3883d0c23348c86510223d292955d23a08e962498949462a43854714536c36d4111d2e4474ad05191d2864fc7b8ad3352d13b31e8188e9291c6578474cd15a2bc8390b0934a41d45d11d2c41a8879b651d3d1291a64e85d49489b25a3a8ad46425a8e96e23a2169693d10e464184b10ce514698579524a85551f12f2361062ca4895f2861465ec5b8873349fa162a457a5a2527189d89344c5c8e112d15744c4b52921a40d1d0899262768c9070614342452d11940c44a8a52af23aa72529352522268c96326e51c9783da1e07f274db0870b343d0b1650f72f69a841b261ee3484e9b62cd3b09aa7647497a962820eeba91d46c47c1dd1361420c8d8a923219c9512921619c58aaa1eea2852843d352aa46ca090d23215c678b12a49e86d0631566686728a1889b10b2aa6981624889d464668cf4b420c9a88e90b2328f93711934c20cb90d31746784e9661726d87b93623e548b140c294294d316e5e82289e9ee3844389d11936c548e2a3a0ab36d291770b19b6a389d17a2a4b107b18c28e5887f23640c5d08c9b656c959031ee2ad350a52cc51cd306da1a7189b2bd4f))
(k 7 27 0x9e93128a674668972165e8911a620c2887517638c4b50b15633c438c509316e70851a8e2268392a216245352521392f4a2a420976750d0bd1b4314690c52724483344889b1c42590722651cba88721a2dc4483908a1a49d0bd92642c3492b242674122819214d483849112514aa90d2e444c44d6121a6d84e93b1b616c4984d0d26c44494509233481))))))))
(br 103
(br 134
(br 102
(k 8 30 0xf625cab93b25a0a40e24b49b2925d4ab93b0ee2984a9764ac8f8450248ea1fc5b84a88a3148f92d2bc518429661462545904d9721a89f0fb18a4084294513e4ccae92d1a41164a89f166b08af1263887f10627c478a31662dc348892560e4408b290a262a89890b95d43ec4511613310a2bc531460d4bc9592a25d51f25a4e80ea4d8510d22cc215752e4ca8c525a4d4408890772541022497628251826c83935112315b128e1a44092b4cc2363aac2308598af1744dc4b86909b1c48794523a50c59507166618a28ab8ea4dc1d51d18a47c9986d13a5884b53510a61416c588711260e2b58b7314599752ba1153904196e23a5c92b0f624c3889b0af1842749d94f1d44f87f05b2c42bcc309dad65188f0b710627c519452549905b9265042495d11b5245785ba3e11ec48baa7610a4ed0b0af1329a8474995841343508915e4dc269630c62cd3904d2c4b5)
(k 9 27 0x146174bd11d1325b8b314329e508509761ee265450771ee978db0db2c4285490a38fe55c2565f5573ec5d56916e2d23ed59098aa26d90704aa9e8f91905b92f08555d4f1ee8e8548b129c55c9d94611b3ed0f1410a91754fd4f264af0b326a1466289513e09a498248d212a2c42113f2dc0b21b8693028c85b83f9623189f91920e4c96a1362c45a51b28261462887a624cc1cc5488513a3445d8b196a63c8f8af0b5176104688752d6504599354ec998720a74bc8791d085564535331321c44f2ca5440e54f12f0b62ec4b91d262154878b510a504499350b14fc51d3312f13226c5488518a2787112c28e979571a223cb593331e604b2949232a28a296e29e13a8f88f96a4bc274fb1194aca18a3897aae5d84ca8a2dc22c998b734c11e534d313a1c44c90f26a50d3736d5128a504ad95f26e61c4ad2f2c6574a78af2f21b45084e91b55c9986894118a98898a1e2625651d0b55245ac4cc8f2b2b286896e2b25d4535450e24bc8e9311654cd193dcb902a47b1261cc8c88315716cc086312a5784dc9b28ca28bb0da4cd2d12d2c64eca38af2622d44b919051ab2878baa8a2b25d8a292d11e60c87a7e20e9989b8e31664fccf92b46c4cc878acac625c8d88da7e2e4349316442d4a2975474c3))
(br 133
(br 102
(k 8 23 0x4cc4d8952ca252518bb0512dc2284a8c212a8f8289f61741c44692f5745889916a256b78b29ca0c55654d0b72623648f95d20643d4330a14d2d44a8e513f2149e8a192b27ab589eb1e1f65b84a8b50ee56d030b94c46c51f083575210e52ca4f43d9310b72645acb310a13aa087ba663ec3ecd320609921473042936264c31030ea30c5993125e51845899254534bb4b42245d8b92b20d43b94d04a2b24884e8e20ee5b84887526625c4f88d1121f65d8b536449cc305bb0a4c8618891722643112b1763dc5b9331862647d90750c2442cc810ba1d4448b51342dc254b31469684acd95bd35)
(br 97
(k 8 22 0x3a8a69222ca508890b917b12c628a134e25ab28a29122d48504b0c5285610a32323889092d2324f8519322b226487927242b5a8a1dc1dd4d1591d4b18fb1122846293b2c41372f43489616a508c513a2422285aa961222782496227c2713112128a214a09492ca4f4988963144fafa12d264264bd1461d44284c9a236249c394a31a24ec2d651aca28a4c92214612d5d4b15645d8be88548456ca10a116262841d192d45d13725a49c5082ea422648d90e28a52c93a520ee2d4242839b227a3a84e98a2424284ea621592d4a114310a72893a061031a65884524213c4489f17629c518368d62144e8fb26203e688a11373952d2042842e89936216c25ca28d95bc9689e8ce1f65d8535212d4364a312b40d35)
(k 9 30 0x2cc244a2a5a2a4b09492fa2a25e811f2f56b1f61cc5d0a325c9b8a71766941c8f711b25a5b8b5a9613d2f45d929296a2a620b0a825b854a8a4392f09b1514f49593329e524b105ba8a29a96857c2a52723e29c9ea5a4bc43aea1142c4e52ba1d45d87320436451824e688770a23ecb314e2649128a252548b72864bcb18734d413a29ca08d947c839491365949e9030fe254989a23945349693f28254a4e50c29c49d354ac3a92f11f2ec29cb109ea5aa2896a6612a7d8735645d4b28bd16e29cb08a94643dc50440cd149c8c87317a9d821c9e9162b2538548e65748f8712ea114309352324ec7d98a1b11035d4979410872653511e514348851c65a83ec6c8b1142116b59364d4ae93b16a4cd2112106b1212dd45236284a491f24e1d49d8a4842a8a4f55913d2323449991b14247ca08651041f62654524e6245091b29e525851454bc3dc6998a2b2b682484c8965a84653d2362d649cf759412e29d5920e039534b28b74644c91b28247c5053d21c14ea1848ab253440c9d0fb13a2d84e87147c594084392a41ecac89113a4f4510972dcb784e8b50a71aca108725e4f49d80aa864ca6a17a242ba8c52c4b9)))
(br 129
(br 131
(k 8 22 0x51ca78bb0d624e5a85da5e18c959333024b535095a4ea6893ac614349d450b517250c478bd176a08488af1a22853905aca149cbc98652c4d46184198b1592e5270c31ac2d4bd09d16a668698ada6a5786692a15e2e44d4939862d4a105390699a4213530c334b921e52c4798a2825443888d18a4e49795909150c5d89699a2e4a38932969d84493b34c518b514e5252729e2a49989517a1863484f52762c2c4c50b51cc498b912747c2e4a7a6a52c31453d1f2bc51c9e8a3a6a1ac22d531274ec9694d50d19)
(k 9 45 0x4710a1a4a69392ba504988a396a4cc4e8328920d45a8851324ccb59720c4ab98b2b62749c9352c627a8793129ca58989ee57c11d3f0db4bc9684c8b511629cbd1350bc4bcc550c4f8a31762bc3b91b0db2622d25785c93e12c1ec9127657ca585b176a781166989113a0d42e87129a4ed1925e4b43b8d113e28c5d8be12721e61c9693b65c49c2653d4d453c4b35a122ae8879762d42d4a29a226a3445c93b46ca08939451314d4a0902143474930a7a4e2bc539412fe56d6b2cc1ac978db2964b43b8af0a753c8d93b2be3dc9f8e61430b129a172534f714362c4a85c8d628d2714e56c2caa793b28e9882454f31652c870b91cd191275049793f27247853c2d48b2cca199a0852c2286a29353165fca59723348d822ca295b19aa1a1e2869985c94d2d449d1d25e1dc57a4213d2fe504cd87725a57ca994727eb988f30c2b67b8498a2a8e30c4397f07757d2132e52c10e8caae27a24293b2a29aa88a29a24e450c98868a8e9687b94746c62c9892d33446c938f74d42bc3dd1b28a4d45c8cd53c53d2f27e2a2116344b33462d44d49fb2a1a2988939868e84c48c90626a508a315229caf8c518699a562320aa2bc7289d23211e9ea4e6043985a9720459729a8476246893308715e2cc408bd27a1724ea8224e2e4499331a24689a829ca32bd3113513a3125e8b114e2e45a9220939729e8870e52cca18b5214172b294f127464245953025dc409511264c81ac39a6a0b6988b92a44c4548b112726a2ecbc9332da5c8b511e9084bc2ed4f2d43b84d58129c4999507524e688688b512611448a321a24d4978971c44fc6898126424533474162538a9232242458239323449985397a2ed2d09a9722b2c48995741eca78b92324c49995d0e616cc504e9161165789f13228c46c4d4552d4998239212c46c4bb0a3a6a46cc53351f))
(br 131
(k 9 41 0x7d82f6579f62e4b0976504a687da5223e41866abe2b248847cbb5ac5189492125a2445496129225aa794d282b195316352cb785ba6e2ea6994513516a514c30c31724d4ab9292a619d431431765eca98b926c2bc5894127a2e53b0af3dc1767d9371a652ca78b19724ec489290ce3dca2a6616d2d44f8a91262845e9412663f82d51f14f2bc5c9492a63449d9294bc0d2478a91762d428cc31494bc4cd3b2524d4a8847a42146ab89d84da869689d88318a4989994b29e55c69af22664ec5b1331643143153b2bc2f29b890b162bd6d05d9863585d8af47d1914516a174429632ca2649c93d2522324a53b1a22524d49085da8a4e4c30c3172998619790d6284b18852724885445895d18a3953b2728f82bc5b9f658c2545a93230c4d5432de4bc2bd5909d4cc20cf728a394cd43c34c18a6695e30c998991464ec3387f1ee3452b08f0a630cb593b18a16c228590c22846c86923c3592b0e22244292f28213c23ca3058ad65785326621c4b0c370ccb81c9a22642c52900d64d872ac92b12a314a992929c2322592912abe856494896908579522424a4b50bc9222243885311a2546c8458c23343697d10e1fc42847c8b2bc518589521862bd610c331499828cc325a9c8c785f2c6114438af29257c97896ae654ce1a9e2da25ea296a12230c990cd0b52bc50a5216a28cd1174274548cd2665046887113e264c58a312a2d430c28cb5364908968952842d85a90a47c2ea5898b23e2553d11929a629022424f4b908b19a3645091f08b4b4579330c511e4d822d6339635894aa610e68826c9691634c628af1422e45051f08b19a284548a71a618c6b5acb705c84aae65088319a2e63351f0a11223345501328c2559f10223e5b80fcaf4b410e4a8d616c2bca48fe10e16c45986142979454d527)
(br 135
(k 9 31 0x11b12727a27aab8772ba5fc238b71ee4e4c391b2425996b13d4cc56c8e94e05ed3b0bcae94d296594a48d112755c538d9142624b5ae61dc979472364fc999212febc83449a8c32cc3a88512a2b66291d15b2bcb296b19a4cc3448c92931246ca689711649c6192f26d31061a625945651d0c34d426cd117b5ac4ecae85e986524689354644842dcc39511ca8e9471314d424d191625388c8cd1ee4858911d11d49cb50b3127464465352642dcb593d26aa989d91d4e44742dc9b16a574a48f72ae5ad3f17b27e998b9a5ea188d89a9722b249c8c850a6a0c24c890aba2ba948a711d46c1a4489021229884c9b2598318e611a4b84386c9161ccb713b2c42e4c507f1162744b8b114651cb598628e30c2e97a4fc4f449cbd292274408db0a14a4284b118a3dc265192364843152f13326230c4c881162254d926c3645a8a316e4fc4c9330b75949d99a1b2594488a912f6c45851d0ba1669c8b129a23a4c85ca764cc4ecc519a3ba6e1762bc908b10e6132bc8bc99a1769984ca7a0b33355d09d90e688464689212b29a93d2e415e564669634d454921172394b517913d4c4688b9214166688bd16e14e578930872d4588cd1354ec2d45b96d2d249c6c55336c264b907717299a3a8f8314c31b1272534a594730a5849b9432921fc21d294d42f54525e4cc4d91b0c28892bc4b87f13a9a93b55cbb8c328e2d4b09370b5534a18b11632dcae85793613947cc516d5244d5331354bca299a1862669c857a5e4885e95b23e5248d8852e44d41889eaca1743098913e1814d44f94226a4088d92f5342cd5d15930ca28429a20ee584a913d28a488a894523e5c88da72988b18af12e5b4a88cba865fc65ca708761c5651f17b10e54c4d88b16350c26d331725b897a362ca50ca88b31862e4d28cd0cd63ccca6223612cc796d2c69b89e8b730e1524a93128a4dcdb1612ae4e45cc8f93b29629d3d2a2264a29430c64cd35474fb)
(k 9 32 0x968968bb2725f4bb89b28e53c5c84e5332dc51c930da23e2dc6296a13947d2114d26a9f99a29e948908cd16e5f46c5372ee54ca596510a4e4a792d29a4a5310d08892f2634beaae274478a719a4dc588bd10e26cbb88516a314a395d25a9785ccb726655c68d2f30226e5853509aaae4852d1354ac484bd12d24d1d0439520969222cc2f94522cb112612a49cd10cb8b32529388f9265e449c3f12f6241888f09a5a85885aa3e0fe5994d0e2362548d10b1134bead6939652764bcb49571a646c2a92d27a5145191f1ca2542c459b122644997a23e3995d09916e2d4a71791462a44a89d0c229d310932761dc59ac22365d88f93b3140b12452d13a2a46991b0ee2c22cc3b8a312e2c49b9492a26248d92d2ba28aa685314e2640ad1d2f42552f0bd314498bb26c2245388b09b17427a5997a1765885511d2ca2dc5394725e2ca2768eaf24d4908b12d4564939291812d4c509514e315312bc594388910bd16e4c8b518a998688a292614551c9923a1dc49ca729e07551c4e8871b6564ba89323c49d3b2ba11e8d8c58994bc52c9091b4d424c5e8aa2ae2ae4c93b4cc274524912cc286248211322ccb50f72761a89d95e23a2ea5652726a4849984e8e22ecc4a3e06a04234827c8b0b64f4698611363a82494e2c49998a0350aa3dc5993d1651c41283a8ca488a72c2124a88c513a2c2999452429897229a52cb2899a8a1914ed1b23a5d40b150d4d2c21c46885e93227c4e8c51652e42d97914e4c40e2358872cc2ccaf13b4842648eafa11e51a4e25a9a8698939ca314a49750a193251d2d0ee2bc5d95b26a55d3d30d19))))))
(br 91
(br 135
(br 94
(k 8 26 0x10b1a251963068a628c93f28649ca791d28a5642b25c8a50d25148594e1465d84c4fb26649c3f8b312e42cae8a714226468a7a27a1274f4a2917172988a194f47450853a0e23c2868e9172367d8b31314dc5950b09a3148693624622c1784922c4b8a32b655ca991b16a8f898a8e0e2a2854a9a08b53cae87f4f411a5d9a22cc2d56326e49c514988a13144f49ba321724ca2613d22c5a95527e654474d111d29eb290721651c1168e9472b642ca894b29e9b8acaba2728d85ac8511a2bc5294f4c45391726649ca69b223647c2cc132ae8d144ca788f11a5153911753412a4d8a11461cc8388f11347c4b87f15e42c56a7a2661cc518bb1162cc8d91f464f70610d92de42c7b9470a610a8389c92a4fc5658d1522855519d2724fd7d1ca1763dd45131534569190509f655c6c9372722149391d4f521)
(br 171
(k 9 29 0x10b23251c94872a965ac9f9132361b223859962618f72b610a4dc5ac8da2650c4e55b1312948594504b38446cfb3141ca6189d05e3dcb595b0e63845c8b627e0a91463dc4e89513e48d132d4364a72ec45c7d8a91762cd4f09e9f630cbf95e27a3eca29232622c45791d27e484ac9131dc2b45ac7b98a3ed1f056a3e6d8619132163ec474a71621f6578e128a434ad94f0ee47c7b8db2644fc28c6b19cc29172b2529792864dc46cb311336c1cc6c86e166bb83ba9e2c69393d0db0db44ca194f2324384e4a33ec2d85291b1b64b88d94e1f629cc30c342c23a438c32ec0d65a8bb1f6a288f90b1ee2b42a93f11a514b9344314708fb1ee4849e85c94e184ac91d1324982ecb58a32b61a256c9b93916a5949893f1ccbb87b89626a8581f2ba46d1f14353c9387b8bb23616a9f8a9a861eea594f11f36d1311361c23e6889a91f46cac8932ba484938ee30c46c3b92923e4f4628b112a24c345632cc29416cc327436c50c832b2484988b339444c618832bc53d1715911d2c69e94b2b650c474bb0b12e2384c49612de52ca1aa65344e9170e551cae90d13931447d1b0e795e6acb09652c6394a39434d4a288d93511b315871590a358d0b3eccd)
(br 83
(k 6 20 0x4d8348e530c4f4c509b10e6c8989ee24e344770d127a23c4c89d2368f84d92a8b89526a46c8c91f25258ca791d24e1dc728bb294588b991f2325c830cd94843dd450c50f72844e9c21462d493)
(br 193
(k 9 30 0x13f29e44c4fd1b2c6272869432b212618650a6210a91861a320ee9092714f0cd3ec3b893a2e1174a44e8b130c5495e16222430ca14f41dc5194f24e2ec9e86d10d33454a6610a6d8554590c558ca79272624f452cb30ee45c569b219a728578fb2e42525cc5c9592364355d2ca1b44491927a61429e50aaa6884e4cd18a654ac83455d4c42d52124e10a4e53d1724cc8c8669ca1a286a3e0c319ab2a8a1135fc2391b26e2ec0af2249e8b12c2b285194253c5d8bf9265ccfb0851424f46191e0761f64f8a309f4cc398611023943ed530e124c54a0e2cc1f6334af13a284c09331dc2bc19c2c98627e4988726e2cc3b8a62663ec899b614246c284893441a2224bc92933489943135574bd8c513956c9886695a2e426a44a4228e8c85a9ca18a2d4930d14341cc688a626a4e4b30cd2729e82cc4e9f6a784e93327a29e448af1626da3e2622628f85aa6a3eca894d1861ee5088fa7a29e5989ea422ca8c854a8a19a5c8bb42c5f45f5130ee4dc3452323e0443dd3314323e9a89ba3649c1dc8591b58c214ad0b524c53c90866a6ea6861a7a45cd908c0d144cd91132b4ac9312ca19c24c6918658c388951ca4d4a284f899926628838b60e69b85286c99a3b8989f62c644ce115149c2626691b21622c938a50fb19a28cd108936c42cc30934842ca62a3218a334770cd434850c51a23ec4c9662e44f04490a4f438aca4e88d106394598f716220421c9312a2644b8ad15228cac8770a32e45d8db09526227447d210b54a46150d28a23661847cb53dc59517133394cd0ae99a564a51850f706215ca89271862d45d8ad11251565344294688b94d4294668c51ee214998c32b645c8591b296262ac8cea6a12e4f5271622d44d52136465)
(k 9 33 0x13a16a6c849822cc50e225c568a910a14c5893524e6c8cd0bb28a3842952923a176668a312124c24d1926a434b5050d133143b8511c23944b89509b334498b114610a3345d94b1465a86cb8a308b3070aca2ec8d849a52664478b315a2a4589f611d3653313c3dc8584da52164479070ee45c9390d26a21a8d8fb2642ca0fe2626c94a1b440898b327142a8ad0ad1142948d26a12321a4296a26a5d86ca0e19a4a8fb0852cc5189e6886c86895a8f844c692624d49c8590c23dc4687727a1264491f0e213a47cbb166394588a305307b9765a95b21627eb18a30184855949b09361c2d8b3030926515170b523e2a87b91f53c4349d11f1267d8a689323e4a498a362722728f93d28a4fc47c4ea663b894890a3e7299a1162b27d94a29a20438b322a44c84a4575651322d44a8a89122151f2164d414545344344668b1112204548350ba272674b513a654389992a214a568aca0e5e414a66a621134e4c50cd4f444c9e9175845948515d19a9092708726e9a8429326c8ca14d24c7d94533a1f6428cd2aa28a8e8991a24343dc4f242604b90c51393ecaf0ad254449352c649ca594f0a6434a694526e5848c8428f724e58ca585b28a53c9b8533443489d2664f43447711e13126a1dd1f3324f44e937106458990cca3e274fb0cd2cc6509e19a4d8329722bcc09b604ea521162366698a42cac871194568a510d2964c89e9a220c13c0569c929236274a39513323294b3225846649c9270a66bd3111d4842649ca7a14313cb08890e2265551315344dc4ea6a6c87295e6185285d1b60ee628890694341751f0a34f44e86c91a2044f45a95a394a1)))))
(br 131
(br 102
(k 9 26 0x28648c568fb12a1dc7294f15e51cb1856a7a5d8a318a146938689ee25a8687f0fb0e63dc850f705b4b45a8d91461ee5787714551c2b87f1f614a3144a8b522e53c898f721a1fcbb22c4a44b8a31f61dc3f89fa424350b17923e4a43f8b513d4845155d0ad25258c4293d3644685d1370a5574b28a36745e57505190aa68a29593945348fad212d5150d15d08922c5189f13614c7d84da7a2c4514b521a9c89c894b0e23e3f99d16a3944b5750711a44a579165174a685e54d16a654ba97311f2349690a27a4a896a1a10a4b453d391f64354571422c6895d58465057ade4fd35020c55a1648d2911f4e43b82da4e24e1789391f28c50c9711f25c8f93e5e4b995b2d25845bd5d1635dc7d94348428c93a7a1ee16c4b91e25223e20c6c96149c9197711f1dcc09211fc4a425211a3e708688fb12d2c49e86193a186628b912aac8aa92927289851d2d0d15650d0a31561cc7b8c31764fd3504d9322a629a939f616aa59470b54342651309948c4a95e0d92ec5a8909234cc9386d0d60b6859370bb1fc1fca308525c2ed7314f3ec3eca789b1ee2d416c732bc4f0d12724cca696127a25c4d896a522ec3ed212e6051a5a689b224e61891a2629a5a8ac923266868ca2b2554999432d24dc5752110a47c948ac8fe2424b86a5393848990d45d8313921a4cc8b92312129a53c5584a83893aac9511063447b9270a1a464c8419624e420ca34b42ec4e90b4d45947f0af28a08f1ac2d86515617c8510625a5888d4a4d3)
(br 97
(k 7 32 0x6c959142674ae95112eb295328e5846295517645cad8a516a1b21162ed2d2c44a53312757c565410b108b49d3916309745c5f12d5d42c49395e27a5193510b27c2bd130b502d9769f839a660b514a6c92e28c062529a617627d771c21a60c4428b52822e54514549c4b5350890a52ec7d95e9084e5594342ec579332c657c28c9f22650d19)
(k 9 41 0x45d2111e544b294d1465049993d13907b921294429190bb1c5450715344a88c9c2242ba86c95908253c9faba28c384514e512a2ec3f8a34f41b290aaa2aa27a8c95e28a5546c84aa2e2c97a27ebc8a28e6246438a1a5231e14114a21d3f2966c89fae626428d370be53cb282ca4e17ac585d8a52c68c89f0d90bd554af15d5e448d2944c294fb02ed392f45889514617c2f5170e621c948af27a508b90a31c2868255391274842425ea821c2358a31621cc439292ba434a8a3e4d45d49ca3e50d351422d42389a9f62c4a593709d4cc5c89b17624e518578afa3e728550a31aca389a850a4e52d2313d58c1c29ca52272394850e1176aa95d06b272a68a58ac95e498938f742c504aa98309e3949b963296574b094d604a28a592915e6c854cab24650ca595f1274dd130a78bb4e44fc94a26534384a595e2e51713304f90a544728bb1ee4d4a29330e12668f85d12ab28b114a26a5795d0a52042bd6146424e6c87115e5349e89311a1442c8a10af2e4bd0b91352bc464a313348c2757714a2ec9c94516a8698a14f2bc8c8d90a5514908b130217c398874b4514459230d92143b9332965444e54112a5d48f82728f94a9a894a9a23e8c89f9261b24fcbd08ca8ac08519725543dd0d0ac91949d2d3444a414553c9fa5a5345e9392d24ccb093549c518a2852a7e9087da2e29e4d4b08fe22e4a46c95e15e4855b09c94a134b294d1454a4a1937266544a093555423c578850826ac5e92108b1553d14b15e23c209810fe2f48b863d450d628c8b94a24d191432aa28c5e92d16545c3dd4f57c57ca793f24225242d171cc3dc538b126e1b4a99692664e49188d0ee2f44e885a2e24c508a34341164790d173484184bd1462bcb9029d6513a28caf93f2a2504aa90a4a4498b18bd484554af12915e9e95d0af4d43dc4fd3d2b61fca11654342f523384d3)))
(br 139
(br 102
(k 9 28 0x11e2ba176c28772963f84f87a3944e4b2a1a0a261d4d11f29659886ae226227d2d14323e7d89687f0fb2154f08eaca4a84492d21a3654511b1ee126b88955cc11e1762acb58934fc8eaca1164fcb5a8e116a5813d3f28e9b845b1a46c314af08f26eb782d8a7a5a5a45a97328e2626c89fa864dc8594b56c49ca393f26e344b794b2364b52916f47c29e9492708128a364cfa624749691f3dc47c45966d785785da4210ac093324e226a688f94d4a447ce51661654cd371b2252a286151f4b42eabd88fa6649c1fcaf1334b425c5988d514184d94c41851cc851813144a9432aa4e41cc5d16a29ea29954354109890a44c2d89d07e5bc58aca46c5db5e4cc224359130ee2ed4113e11b4fc9186b0be49889ae629e1a83443687117223531112116898b123c22cc515b121504af12d2822544e89722625a3288b11e2e442c628ee24cb98d7b222bc9c95d4344b4b304dd3f262474868bfa8a56c5d8a28b653cafacaa18859f64d8458989b228aae86cab627c57823a9e434918999264b44fc53d7b2b64cd1f0cda9e29e5d9331861ac5b11f42c5ac8595b12e5991b14352c49c5791b2421432ec4589724e4791f3ec0ee5a49c88f2aa9f823d6552c22d2d14f56c22c4f08f46c22c5b06b25c598fb4dc4fc45845a5a16c4b4f712d5cc5d89306b27c5984f91b0b623648caf87311a1dc8f56c22c47a262624b85a94f2bc314fb26d8312d0770fb42d3734c49c6882ac59985624a09391262aa3993316b3dc628e147c44d4f2f629e25d0b07761c17d2304b9661ac5b12711f2ad73016cf72cd4b0f70fe13e8f92326652c59ab627e0be44c8ea3e2cc2cd5f29e5cd43026255a3e2b4a58ee2e444c7311225c498c32bc8d83f85f29e11c4e4771c269435890abe514618b11393142ed4714f42ca594324e2cc49c973ed57)
(br 105
(k 6 21 0x9694d2c49b9214a449d0b2c228e98898a324341fd330b2a9ea183f9862ca27ca58730beaf8948b15cc1fc9317a0a74dc4194f1866c83f8a7a865cc2f88713e7b83dd4f2e44dcb192723a384988a54fc53caf)
(br 104
(k 7 23 0xe6989b2554b788916a48c25d1f26e26ca3889a4e29c8586051f246226988c32ec4c45295523e7b84b8f70f72ed0d0b587f25c4c4bb26e8c82ed4530e28a9893f32230c4c5554a40a1a32a29313dc5591d18642c5da661725551b25a25244c584d92164646193325a2e54b)
(k 9 31 0x67090a7e1c87329627445889a820973ed6f017565214998bb1942144f13f55c1ad7f09d57c53804e5a92e49c2a91914e194a284f176394459621762844f8851dc26e9f90e24e2969f91b24213c538e510e10e4b8bb16222c7f0aa9f649c58961262434ab9190ee4fc435472bc5544d94b554af1021ac858e328e48cbf95b0da50cb09371394fc24e9c9ca2964e8ac9374644fd5d0b14cc2bc9f92725452c53d3926e8d85794d2ea6045091f27246c99a1a08549c9993f126a28aa8aea26514998e54c415e899810a514e4a4aba3e22698870a8a46c99976628a78142618c52828992110e9f873044cbb4fd6312928a27cb98b32824b828a89a7e27d1d2de262998589214dc64444d3923a4cd4b13146c25d2713126ea688995e4b44e4628af2624b49094110a1765aa3e6c8434aa91b0279361365784e8d62cc2bcbb11614e8f84d8ca9884488123e8c84c55d272918428a11c29985796a26227c4494129e2bcd9131116504539612aa4cc708b91363945d90d232a298a24c9092923a4b4f70a291a11a2bc22c4d8a711a5d8b092e3084b8f70b22cc4f8a711e2ec468722b4ba85d9422641c47295211926254ab21372a49988515ea588f91d0bb4e48c933137266a592d14e2c253c8997314256caa93f2722fe53d4316148ca08aca1a152968950c27b8b183691f2ae38c5da7e4e43395924e4b47283f95e16c8d8a726698aca1724c4ae94326e1b44d8a124e15e7089c93144c7285ca3229699889a8a628c68e11131762545794d4e45481284d15e2548ea3215ea090d2425a81a45844ca8a12e9895d06b2263089898a4b44783388f2a4a512d2b4468590e215a5794d364bd))))
(br 123
(br 134
(k 7 26 0xaa93909e38c4785f2c226c53c9ca3652c6295d15e15ea0829d1d4d44d54d0b946422d3105eaa69688d88f1c64fc5e91f34438d4713350c1a29896f12622c4f898a868589989699aa28a797323a284294d114e2e49694d2c2514a594726226c8cab21362622e4cd29a2726291b11f13e2bca317a2725151d16a898a79391261ccb994b12d50cd3)
(k 9 30 0x1730db1163848f14517a5748e9312b611e56c4e88b4b45193534c50c5f0999a24d854d4f5bc3455f0a32cc17d230b327c11e2f5270e658c9891d1c22e4e309697a8d82ccbd55c0fe4cc8528a2d45888108555cae93514a6284d4b52bc38cbb0e3236498a894f26a50c4a5270c5384968af26617a4f85293515e2e4709b60b29725e4baa7a27c949352628ea3e27a24c0d947c364af22c7089f13223e8e843a7e1b5391760992f57b05ea3aa289e9720cd9552ba604a2a82144338d913e6295914a204568a9126285310990ca534938390bd9262628f8af1b22654129e46c57d1d3342649c84c892604a6aae085136a189313e6545791f0ad5545286730a2a450a5223e50cac8af2365044a8a10cd3644d92314649c4e8872c2314b50b528a28c2f93d0b52bcab95d17627c8e9292628ca7e26c599312be2e426ca507e2b44a89892e12e368af9462622955d0956044f822d3f24c22d1f11f2ec214b50b9126a68564948d65045a8b911221c4c89527253c4f89315f47d5715f0fe2cc5da3211a4f4a10972f4194ab8b509e5149fa4623e53d1b34513047cb90e62849697a6049184b2ee2269396310e14a7085c94e17c4f931070a3e6d85a85eaaa20c918592f22846d92d26a4c4af0d94fc8e9331a69089f88510e2e44d97724e46c19a948cd9365654f14e55c53c4588733e26c4b85b2ee58ca38c51725749fa861a2504aa9c730a66ca895924e29cad89b14634c50a7a17f44c9e8b51a629c22c948b52f634c5391b2aeb29262f615294a661314a535034449972b291310e2949aa32484484539871a652c8d88b28249cbd13f11950d2d090a2649c9f0bd5bd0b))
(br 143
(br 134
(k 7 28 0x1724753f294d12d65a4ae99511d554cc97523617c6054113a0e26284597213a6da262ae8c85ca6a16a2646911b5bc2f4e10e125436d3308b2c453c46d412f216c4c95e4b42d29f8ab94f4e4a992326629e968a096a1324e5351511575e49c9754741169f86508b2ecabab22821c81aca514625c298bb15624c5c899344cd)
(k 9 27 0x989461271a22e5351414e44c4e50cd55449d4f46c3155949c949532621c68c99928229c5486d0d21cd2d16b18a9e84c49e95928c5a9752aa5049c94f12a5e81315543f9f64a4a792d0bd54ca3a364f4af0a89464f863ccd35a14cbb8b514e2f44589f2c6644ac9762360da2cccd3841ca25c5494f16a134bd0fe5d462c871122ec7085d15e8e84e51b2c413a9a92928e56493a425ec24e528b92423347089aa3a236999390e14f41468c9592423849c94329ec18af2aa5eca095736c6c93f2427d9792d258ca88cbaba116529231b14dc2ec4a9b615a5a9431416145742b4cd4a422d8912127eba86755d31446d4f0b50aeac6518ae9a72ec578b8a3651cbaa7208b2ecaa88da821765557b1555d44e53f0c54c4d924e19a484cc971346654aa8d91393ec53cb595e55ca98db0ab9f65d845af2272ae8d8850d7530a9396925219c628bb2baa08708a9a62a8832a7e9e89e93f1760caa891b16a2624a9a214a19a9e8711660641689e92a274ae88706a114cc8358ca2525a9811c22e4554bd26417a9f93d0bd364b489199a27e6d89f96515748cb497628cb595f2aa13f345312522462f4328b51575aca18b31069c85195117236c5e9f64dd1d44c21c8c828c24a4e46ca52ba18a9e8b10fe2f428d130a548446d4f27e08749c9096a24e7288995224e66cae93f29e16aac8bd15544c589b214a5d8908d92322c44a8992524d4ac88725c65c7282147718f1ccd11060dc49c5052d27e4a4990991a21dd4f072895146a08935ec504314ab0e40fe4c8a60831fc5596a0e549c0fe9b9464f827ca311c24e4c8d116c2acab9132865d84c9350be4b8a79312aa4dcc995302525cb792d12663cfb14f2aa4a496893a825749091b2cc4fc9689a93d2a60fe72a4e574518bb1f627e898972864584c54109e9f6106458d94b427d892d26443ec4712d4dc448aca9e11625d2912d1464a49b9a22d4653350b))
(br 73
(k 0 0 0x0)
(br 142
(k 6 18 0x1b69f89f9c61c64f95b17a48c8d9350e349c7d85884da7e4b55f1195bc30c4f94e22625a4dd1b53c262a792327a2f4418d927e6987d95e14e868bb)
(br 155
(k 9 28 0x4cc4f8c55949eab21468da3226657d530c322418a55d19534aa854a8a2325bc4f9c65044f461a5212e46cd11622326d8215194845093f1b23344a42ca948bd29a4c43989f14219d4b32613a27c6c96b55cb1890a8a1c69f8a6a362aa5ac6d8fb2f22244e89929a2c55f14b53c146948abb0a66cac8bd2a24fd3d08b2a22645e98130e58c90871a8a2ca3b95d1b634458857d1b55d1944c18a38d1b2d25649e8939b24a4a586ca625145152114e16a4f8e512755c3eca326627e919432de57d391214d428c2f94f236344548d919a9688d8275194cc2d93d1461124a44a8fe33450d232422c4af8a127e2f46c9a609f98a236618d116a614aa895214508b12e636c9c8a98b113e96896a8a1a653869ab22ca264689231868985a97a86849c689311fc4e8670e643455d1907f266a786c9a62ca12a4f48f16228c3f9161464f4bd0d8a628d89387f28413c296948fea985755129e49c9e9450b51b2478a112719c4b90d44c34c3689b0e624e9e8b14b4554949431274b49a8e328a2c45150d11b25449c98845a6aac894a7a236ab89e97a1b2514a78b52d255cb894d2825549ea269f8618868a333455d1311e22c274730c31ac254a109738c5383b9621ca334334773145c87d9311465e85884499a4d86689394a26cd927d0b)
(k 8 26 0x2ca3353d0a1945152365292c263d652c257c4a9510ce5642bc6cb0a4fd3d13d51c5347706728429a949732c26a4ac89514acc85297a1535950b44c38d751411c61461866c8a28ce2e64ba26186508c795329e34d4d09b2bc14f19d0b22c1c6bda460a290869a662be53ca28bd3ec44ca917f50c28ca74c4544908718c55d4b18a095e07f18a899f629cb794f246ab81f6aba6257cb78d914f54c9fa3619a3ece511b13e53d2d15e254548a317262c4ca9654c2bc31a2627c558579161c65e89b1661c65392d06297a30d4303f9c69988991b33252c9993d1ca2a45892d15ea78db0a710622c23c90a86698a787f16a2f4d146413d3144c88b2c250c3352914a2c43354513d1366c89e9468995f1a648c998a74e40cd3ed4f2465bcaf97327e2bd35)))))))))
(br 123
(br 113
(k 9 36 0x11908b26d872261cc9691f27668c4853f21a2348f26e21a2554f08f13726ca4aaa0c22c8518ca11e4346728613f23c5d8d60662ac918712822349b93e11e2d4a492d23a46ca186711a1843f9421565684648b29e2acb9045aa22c49e93713e49c309412cc434468ee27a4e48d91f0c24bc9694f13f2e49d9415742ac0ba5aa32998528349c22e41a91d27a5d46c93915a46ca70a52661769189395e4344f91927614c294b50a0a4e8985d8af28a51d2102daaa16a489330d647ca18ad1422a4e113d1425ca0e23e22650c3f93f0b32952324e53cb991d1722e653826c8cafe5bc9c846a9e4fc978a917222648c9f11347cab10d292554d794317651c919732de1569f847a9e0fc24d2f16d172f44093516b28611e50cb9a5e53c48d1b12e4ec2d94127e6d84084e54f2bc7090d28628a5d8a326e26c5c89ca4e13e28c4689d08b2ac41d351022a49e8b950423251c9a90d22d1b057a325146c95713e4e42bd4f2ccbc844c4f90d23645a620a54649d8e515247c5c9472363644fa66226384a79272fa41c8d93b28e096448a11132c42e8b910250441d352d42625252728a364229390d944c5d84c55d07b514aa88f93123c464bb29447c5f12f10e5c86c8bb2342ec285393842a4b108108b48c598d927c44c5c96a8b98a08e95e23c5389ea322964f95d09f2cc29d450b145c23c97a8e5e8971022ac949351b64c85389912627c3a8d913a284869652aa4d44a84654510d2742ccd913620ca513125c2324bc9188f214b997506a5842e94d28246c3a88126a5245e8d914247c4f96a14d46427d4527a5049f94f2e42e4731270fe48caa89525e53c9c93514226c4e8d921c24e4284e92921a528450ac9474658526a20caa89516a234a30b929a568538b941c24427c469725d848c9f0be25c428d912647c2f47f24e53d130528e22445c8db4ecd1)
(br 109
(k 9 34 0x27c469872621dd1f2fe4e49e93f25e4ec7291d08f2ac46a9e25c13b2b4b521c22c6108b50cae94511f27246c979310ad2aa1a49a9451425849c88d3845794e15e2d50d0488a2a325390f0a719c50c5d16a584518712942bc4e51f2cc2d4708a9504bb10311e43c2ed0d0e65148e96249c4189b2664dc26e47d190bb4842ec11e6989ea468c94e4ec47c8ca5e46c236a79790a72ae528931464dd3111f26e86850d194cc9f82a95e11f2ec9990d29aa082951f43c29cb30a714624c5990d0ce5a81ac7128a14ca693e5c8a793212f26c4689514a25c5597f0b22e443496a3e11624c4389715e8e86b10d2d42d5351761365689aa524f423e8e8b528a5249a93711e818a891d49c5752314f21a43c3f89717624c8fa620bb47c3f97f28a49c9b93316a25c4d9295042ec438af13323c8789746c43c9892726a4b49e92912626c9191b1a625c8313514126a8696621aa199a0990892d42049b2662c46999a6243349707f50c5188d14e4652b05c828cb912205d244b52142cc932ba6045d8aca3e23e988954648d848c879372524bcb687515a8c92b2365449894a2beab898aaa2ae6693b28216623e668a314e2649592711f2d5350cd23e9c85994227a4c45da5a1634d45a9790ea224a284b1a625c978a327623e5d8a88a6a3647cb91510fec685c9314645444c93b11e176a2a5a17647c7312d26c5089993725ab2a1a176244c28732362849d941146254a695514a15929d4525a11a6688311f24c11c358a127e554a694125a4d8b512e23e3f93940cd1)
(br 105
(k 9 33 0x7715611726c41c9894a4ecad976256978979520ce4b4a708b23c255410cd24c5182d6a290a51c3b95f27e13722d4116513d29c7511921c126baaba0754bc650ab232c285596b53c1d44ac935544ec14353c492f657caea06094308a10b611e5187125e5289f87712658828698a8a10e36893a561dc90a2e5c82c25392327e4848e9172be4bcb92764e5331031fc4dc9588694e4f8819af316164af8d92764fca09390fe27c9497925a2849912649c4393d2325c92f042a628184291e1542e8998ea22416c9d1271b4554a31195246c92d0bb1dc2e53b12a2842e4910f620445c959271324685c88691e6689f0fe68841c97a4e48c2587308b26c23d432a656c5c97f0ee57c22c9995d2863444c9232729f847847a0e8181fa561912921643988f3847f10b27c41d4f04294514a0ea48d271c2122a784d1764792b25e1323f8594640974bcb9434434a190329e9d85ac4da1a8e8a684749b2ba51c918fe5ccb78b92be484b193f09b53c93a2e5e85eca72c224c4f93b29a48535107292364335032ba1cc29a8ca6219a8594112b43427d3b08f14d4c48685895f12c4688727651cb909b0b9464bd05d51911257ca99312ba5854527e51c9a92f2f628c508d90c24ec4fd0b1352769393308a5542850d0e25289581c89e48c4acb12aa1725e89f1060f65285397614e2f5430b921c50cd945cc5)
(br 153
(k 0 0 0x0)
(br 89
(br 104
(k 8 36 0x25626c8f90a0d4564b508f5bca995b2c62fe47c1c9724dc1063f94b2722e4c79372de4644d8d944c938245451420942785d1b2af84ea9e19a9a8550cd1512528991f2324345c8144cd25a4e93509893a48826e9aa4e26c8f89128a6c93e29213ea29350ba554a994329e4f45c84b43c214358390aa1ec3f84fa2609f21493091174968351422d4329552f419a9490d2624296126e4d49c85d07a2b438aae20c4588f94618c4d92706690a43898a062a21c4770938fe4348f14f25242c8b95f31a968bd08516a4984087f27c514a704d2e45089910b244464868a2a5a49c9188c96a28a9484992912247c4c50d24e285135e449c9b866a6a232898b912d4c455d6127454c919170a14a4939592a22ea9a85d13e274272899222644d52b14540c8d91f081a624e49a91f21eaa8669022864dd2d364a5)
(br 102
(k 8 26 0x15622c12449a161262e8c50691dc5049d08b5ac44c4591e1565685588757447c8e91b2c24e44756b11f44c24c7729431426c8b43424c9708b2bc11e4997243c4f85e456a522462c89111e5cc8f8af20646cac92712943c12e2c9a93122553508213736561029a56a4881a8210a8688e9725a82ee498af10e23c4b91653c8785d14a3884c50b23e55cbc96b12e2bc5ad1d04a16cae92915709122d1306146c2493913e43c8d12d2264344e8972c46548f5654f4e4569551361dc4b95f0e12bcad870ae6352c0838aba2568e9031432aa8f8b914510a57c4a95924657440927286a4847d292ba364610c550457c5789f4b48783f89c94a40c57c9f23e2bc4b88b2e65643656d0d94b42942caba102708534852462449d0a52b42049523a15a0b6428975545c8a28c50c62bcc488d11625c7117312b50c934c41c242d2914a49cb507711e2bcc489712227c47d5f09326ca48a496213a9690b43517)
(k 9 40 0x17449c9c8fe488d92a2554a086510a4582e962284468ab0c615c3b8588a112a3649695545c2449192b14247c858ce12c48d1d11d23e43c479261141fc5303b9ca4c88794125c1226c93e246ae83f8911425a8428388c243c8682509a1fc24c952ea2463d8d922e0931c5551412d445caa8ee1b2ac95e11949c9c93d077284588af0e4264a710b11e18c4c92308524c508910ae2c4ae8498e25045151708b13419c3b91d29e308428e51acb913d28a1224582a92612c3286b16a0e4268ad095284255552a25643b9c214328a6c88eaa21c45149911d4340923487156436517137232ae853c611b29684c88e9432be49cd9176384488a11ca9c81ec8588f1a44895121a2e43889a5297a21c4093504d90a1fc868bb1464d43895d1062743d85d8989392c249c8991921a2ec5189515e2a642c6122ca507b15e26caa90d08a28c388852ae534a095214e468539412042ac530a328246428c952264d44e8ab102708579571562346c88fa7228c871312a62049a94543c2a4a29192c42744293e0a189d2ae54c518212c22bd193842e88c92a2145c89b15243c8994121a5a8988388a794b23252aae254458578fe157574e10b9514428869022822ae58c878af14e989521c2434b514329e5ac4289ca3e174574bd28252c8d88129253444d2b364634988a6a72938b145cc5)))
(k 9 24 0x9894e15e142878a290f38451a7223685853a1a44c44c7109f2c248c2bc44a72a0845a9a2262bc4347711326c1b4a728643c11a9888911e204e129a8b8478a529255cce94720e50c9e91323e8c8559352d411f53c8395d21a5144891615e46c9b23212313647c8b50c3855b0e12d423c4889508b53c138ad14626c504970912bc504930912d41c91944c3849c94512a1c4ad90721a3389d88c96a5043b90d27c2844f8af29e1c48c94a0ee2d51d12111a2264794514f46453c910ae2268684594a23e8e84355b09344c9b11f19c23c8f8d628a0d68993e11e5a8ad91f1841428991d25c11e1cc4d85744d4345c4b447d391425397a13144c20647887634cf97b20e8f9292be4582509216c22d0b0439164d496a362824b889aae29a42cb50b911e2543b89b27c44c4d4b54741563885d2721245289f4344a42b51f43c26a5aab6157504af02754f23c53c5291326c174224479c28f8b68c543444d5f087a9e44c44c931c44c4899570ca2944389f17b47c1849b16a25c4911b246c2824c8f08f4343851f2bec488f870a625690b08f23e40c3486314a55c3588750c614968ad92d226a78f68b99a0ee24c8588ca0e544c28ad1651641ac87107284a18470b923c2a8878cd55424cb509f25c3348c9131422d498a3e12a1022549f2340ee4e4a693d2621c4a199a9a89d91f2f42e4b094e53cd1))))))
(br 131
(br 113
(k 9 35 0x5589e8b12423848695128e242aa95e2ec9a86c93e618a90af0af12d49c4f93730c9a94a0bb23c1c4af2b427e458bb15655ca791f1272bc869351524bc4a96a24c2864644a85b2ec27c6c9162bc9b08f0fb2ed330af24e538898fe52c24214e9185d2a69387728e294998538fe24c4fc9f14f1625d85da7627e1fc464bb44c1f65dac613e17689aae0fe49d4b08b16c25a0fd272ae4e44e51f2c62b29089f93944ca389ca762a44855521a2726188d01a4149475552129e27aa096514724e48c8c96a294869c25797a49c9488f13e45ca194730c8994f25e5147088d0962044987f1162544d8a708d294918a915a116588a99564dca590e13927a136909371554ec9989da3e4349697a14e4ed531024d44394613d2bc5a9652a25144f95d14a1cca593322628c5d88726a5c80ab3eca295707613c3b92f27623c6ca4e4396b14f11ea085596a4fcb187316326c8b81dc8723e4fc9d8bd2ec21c931174cc23c5d98616a2964588f97655c4a53f0a306c2d5330a34342d53b0bb14c4fcc327c246a08ac8732461460fc8f88d0fe9a9f62aa94867d3924e5049fa7a24e3082aa9a51c22d131275e422d6b11330ca58588a343422d1914b135464938fb13548c3ed5521a30cb52bcc504098605096a2e85a8d92143a87b0a123c1b25aa8a14243a422448c81c93a1b24c8a915a29c4684e9561ac15e6196529249c9d9371564a44c8ad13e5886194a2545187f21a24c8f92e0a32e45594512a23c26a558a349c2e4970a553c2d45d09f0d68985a8a31fc1725193b1cc4d4bb0bb2ae29e9393921c5681c4bb30cd1)
(br 105
(k 9 28 0x949271461768b85d9725044c8d10299392521c8aca6a51c4485d30c53c5c8c54644a49c9c206e49c9e8a305330d210529b24d41866c8be5044288597a40c709492ca5445e5271354cc4853d0a15bc8c8858a49624650d0b11769492e10e2ac214932524b49086b12a4e44085c94a18a5882549686b15642c672ec45c2157b30c4bc9929c4cc6c845266a288b14e2f4389653065d4a5862962252a794a1dc1c4ab13a14c42899146284a48d11fc10b27a5d90e48c9989903da5a484b10994a4af8818fe28c3484b90a2e48689c98a6686285189094e5c95527a21c2e4d11365042e49d0bd4e422cd909b43448852a5a2065d85592d3342f49905dd2142c869c219a9489e96b0a3484bd896a8e13c485330c513a5d51917321ca189eade17a5cc90a7e24e464a50a52aa9485199a146869864789f9470b61f64887f15b2ec97890972434a583faa21868c853a9e24c2e49910d1769185d8c3146a08868fb2f42ed1712718651c3350d1354644fd173145d4b095b29e614918c50c54f4aa8933640c661899089334498619624ac284e14a4af)
(br 97
(br 79
(k 8 25 0x1760a2909614fcb295b26e544a48b1a1a858b1a664e41b2909452ca4ac710af31440ce121e2668c896a6a23216328d0d21e9d84b4811c20d47d93516d28c9d9191352322950f4a4086484294a34dcba840a925848c8409454cc9a82888b15e628a114e938529751722529a92b21e3845d8ce26e4e4295212b64a4578a693a232a8a262fe21626d3722e40c578bb15526a2261450b4fc10294a563364d53b13563c15a96aa24381764850b232528aaa6a2ac22e969195943355108f2e414a519f62bc244bd0713144dc90a261229c826d2124e28c629b21b24d4938c51211768594224213a9a9452722169685d2aa12e508518bb3648709113a53845cbb43559)
(k 9 29 0x11322e46418a948b50872fa8b8732765043587726e63c21d350ad1744d53322614209e2c43ec9b17227a214a125c3893525a2b5211374e445c9582ea5a12c999350ee33827a1a2b213c534a292e4a427a5093b4d5274fc0be3649740c484a30ab94653840cb11470ce9489498a43431458a322424a4bb09daa29a9870d926a40c62885135594ac8518b1242364818ad4f48693a24e544948b1242538c78174975f4ac9354fc26c4657b0d663c9f8bb4cd0f0cf90f50c2f9594fc4589917254c819bb0cd4ac4e8a71564b88784b9425d49e84749c8c86710f44c25c9f9032c46290d10f1ac96ad61f644c2e85c88e3341a8aa96212e5084ba6a12e3b8c50974349c86b1464b4a513b17b2d642c40cbda763644b54926e5cc5dcb9b2e2f653a4e2a2364a093909e67d5b15951c25c6ca2e0ab1f640d2d2ec1b293a2608b49ca490b052a4e9686322e51cadade2728692917b24ea18a88ac9214b49485555945c9d89492e9984b48b08b2ca418bda2e26cc189390b22e63cb9a6e1064f5332b60d6558559732764a4bb05da42176669f628a0d950d2117a4cca08e12b22ac9e8a392945c9d92e12d2ec870a3a5a25a99a1a2b242c5bd172825cc6295128e56c559650ce5749d93744c545034fc5649393b25226ec189e9291b290828d194cc9f8cd14d28e4649da264350f23c4ac1c8339174a44a4a512b4345e8958ee232969210628ba2b4418b510a274258772522952711925a49c5095518c5bc51d2116f22e9489e93a434e113d2aa12e708a31760ce294fb29c274aa92b27656c8691914a21a5bc9595b21e4ecc525a24453862ab213c29c6312d242564bb4d4af))
(k 9 36 0x2764f44d8b12ba2e4358b1a3260c9780dc9cab28b84392f27aa285ca664a45185c93523e2b49c88112211c948950fe2c4b509305788f29e4bcc513e2ad3912914caf8a394f2ae57cad94325e878a2a322ba2e5510874f42bc610ee2a29fa2612f53ca289aa7e4cc3596321e4a45193d1627d8314a510e47cc49291462b4a711925c23c5651f0fb514a0851a1a1ac9c85d1424a44a8bd2aa68814a4586d26628c308a72f4a2a5a27e136ad8af27a47c9992d14e9082b29195151453c6895922e57c9f87713948c5ea264cc8f8528970b54fd2108713647949089a724cc8f9290f62044694f17aa084d9222424e53d12125e5385659d272968aa84da524bc968bda465e4d296b14e4848b95e15e4854d3640e245c9494a50c468691353149193b28e4f494b3e18c969852bc8195108922c485792d6574a685590215c4884b4ab252254ad08f9165c87d8872743ec4088927644c94897a2e4b84391726c2422248712e2724a95111a1ec4d8fe11f1dca30fb14c21c48d3525240cd114d15a1c45c89123c4b447c4e92e998568a322650c629872c626c9d8972065a84e48f21a514a693b0be2729689c9b21365786d09b18c28c8709b09b3ec7714d25a4e53309b2d411ea692d57c47c43a162f208a4789725e44c9d88fa9e4ccad17258896845a7262421e3d9a25844b54d2261333944a945272908a796148c22c1484d91e8b84d94a0353148f8b92d45646883b12a0a4c496122e48c528430ba03e5a8af1242d44e92d0fe314a327ccd))))
(br 135
(br 109
(k 8 28 0x2e48e9195dcd12522a4589572261624586b056922384438a551c4cc6713220c2ec438670fe2a4589662527d859a4e13a2845d8a91c240c3485f15a20c588b92d44982cc871c211c3b87314a20c4799b30a19c998b11322a44992e26a46459a6e26c1268f9290934cc4489eac62c65888730e26a4c84fa7e10e3085888f2e42e5470d12ec23e9f96a1c226459a3666853c2249fae6ab98917267c57d8711e5b4569f613a3d8b505291347c31a4e2eccd15219c4b85aa8e132b588f84ca269485a93607f1c44c966244a8821c5126a2845280f1526944989722caf)
(br 97
(k 9 34 0x8f072a422d4aa9452a249c6294926611e6684f5212662949f9622a29c8a6893a7a6c89e9274744858726a55d4308ca862a65ed3d1765fc4391b29c22e57d4352c4c4598a74345188c94923c8199930e5bcb1835a6655c50ab23349393f0a6a16988aca7227a6c89ea4254c8e859847b429484093d3144f463d0b162484a704d8e554c9f8b991eb585895114a28c6c852a5247423cb32422169e8508b112228c8587f29240c8112163c439162964e4988c9b163349094325216cc79532c65ad4711928e5aca49212aa514c39a312149c23d0331e474a98e52c69d88b93f16642c298a723a26d1b10b11b20653a6a9b84c45f4ac9534f446498a8e28e6685a8c514a3945096224e9c8a3a6a0b69984ba7e27a1f849c976fc36453a3a162868988b145c2748711752d4320c10e2965982b0b64e4458939b228cb5852d354a48e82d885ab24d8aba429b88314e2ec9f0c513712e948872fa63cac8284972ec15c4ecbb2b24f84e8fe1765e88c8a897a4f41c8812c412e98852a424a44391b2ae4e4c392718a6c82f8448a122c138b909e20c9f84a48b27e19c545612ba2b49094324e17a8c86cad64798f51d130aca7a05d144c523a27a534d91472ec9485994a29656470957176aa94921a29c2593522e578908909ca1ca9494909e4fc274554a71628b8348761b2288728a307c4845513d2aa2e88984ba42ac82147f176a284a48131e4ecac8c527a5948714314e07693a6a15925c29d6f54425d0d27214644c8b94b19c45c988cd33227e898acaa249c5185197a4f4728528e50d9564d08a314e908518a5274868ae93f27a434a38a32f65091e17a162538bb4744842049d07321442ca310b13a4b85198a1634dca291d1465cc9d8a5a92439130871a2294568a32422747f14e2ec9f0a51b251c53870a1a4744c52126a3151b13d0753644e8c511319cb985d93d15f27e3fb2e24e538a9a5245c528ad2bcfb)
(br 93
(k 9 32 0x318871663645b4a39492727d9350b5272669f65149891d1724d45dc7f2762845484b93656c1c27da2628a46867c399f612e4d84d96a5e88f8bb9f64380f8cd28e30a7e0b55dd4f0971b24d43094754414512e5ac5d12211b534389192d64854707748c3991d2f45c88d26a24c439161c21f64b93a19a2d44398a0952ca9892916a11e4c48689511a66845a8a4745c89898a19a2c4b30cd27423c870bd4651702eaee45cd10e110e2742745c8625385e85e9c25ac5388d10e6144a85f0934d43084ba2e12a4e87327627e6c8b928a53ca88d118aab8364a395923c669571724ec9194510d45ca682b4668a329a29c8f4a43ec538cd29a55d310548b32065cc8f10e28c589232763b91908b93f11a4344a8a729e478669622f49d92f0b544c8ca3611e3349d15916226c8b8b911a24c948871b24591d26a345870ad13119a484970aa4a49a94f0a76248691928a0ba5e843a721b2c388d9462363889d18a5284bcfb0d145c5a86c90e0aa8f9190f614c4fc9714623e4e8ac89d55c3444a8a32cc3ec3589722c0d1544a692918aab89d44c254a70bd09d47d2109b0d147c898a321a6693e2aa2ae6282557714f21c2ae49a7a51c4b8ad95945c294b11541556b2ca1360e22a4bd23225e22c9e98a18c3f88b8d229e3d9690ea5458d18d18d294a70554d43845888d18a4d49e8930be22e3887b0871643184396644c4d89f2d614ccd0a49f621ca89232764749491927a0ee238b10ae17c3d89891923ca38531161f63148ca265ac5387a18a14c45c71274af)
(k 8 28 0xb51fc1c8610b524c1fc4ca6e45ca2890a16394508a71212e4264a31625e85792311921c5488f24e53c9b86111a22c53cbd14e2c427ca58b12044f493a6a14e9882bcfb21a29ca508f9f61dc3085891629d5d0b924e8b98a17a5747d91f25c3648586522e27c42cb112a204528b526a28c4386b13a29c9104e91f0d65190314258c2686110a26caa8339b24344ed1d07f22c21ca728a28a9e84e92e1465e91b03f93e2149e945252899a28597b2a64349c92329626caf95b18a1fc948a528653c4c47d89723c45d8708f06c3ed3709a9f6938530bc9f64f48d90e0d93ed630810b22e44d86b122126b190b2d4394578b1102308578b527c28646ca5344cd))))
(br 139
(br 79
(k 9 25 0x66881868a5a4fd4f2721a22c44ea3e21a5a8999452468c8474d108f3344b90e11e26c9511f12e465211191ac2d4858b29a247c2621b9ca23e3453911f4a44fc9d15e89847889840936af86b09b4a44398715624c4b91625e5644bc9c933584a70c51124b48588f3644bc3642a56513a98897a72474948ae8d947c2f485a5a1b25886c89b484fb0712bccf86e5148592d0c549c5684096a40c538a10bb28a6889912b24e5c8910cd25c4c5210cd25a5885c85d96225cbd0971f62c65d90326e47c57866a3a6c96610a3642cc364b511d12b0e4a10e22f45cab2216968e51162bc4e8595392ba56c6694128a3844e9191724343898a1b244821c908b5272ac8c51122748c97613626e3146c8bb5644ea6629c948a59291b222c9f9032421b240d5b12b4cc2cc818ad2429b8a70fb2ec2845da264089b88905d1b22264b46742c22c96a4258c1fd570e614b42c4da0605d334c50d92bc4dc9705b2741c49693915b136465212ec1ac958c513a20c338970820ec2d97f17618a4da6629625c42d2b13c13ca7294c302727da8a2bc8c9310fb0dcc50ee4844c82bc8730c42ccd18b14f5ecb192b1024d822c9492126d6b066a6e4c44a921086274958d948c0dc930851862749094e18626cd114f25242c538cd10b4bc8c84da465fc3d9760a7314708d11862ec9789599a999a617a0fe61844c912ec9684b8bb4844a8b11131624382b27d9768e826cbd1864ac9bb4209b47533131226b583d97201ba265d8d11729189088125e254b58b11722b44c92d3842c490898a4621c9593722c2ec898b12e620c9b89729423e908872462c4ba8a52264bc418971cc2c65d85d9625989317b1592ec2ed2329ce3)
(br 83
(k 8 24 0x598598af1224a8584a51225d84e4719332545d9c20a50a52ec968d1122474438e1254499a628a5c8bf8b295e5bcc310d07b1432244886c91e25cc323e2d45e830c8f38c5c9192c430cad0af0af30c599320a51dc9c87f3125d42a49b10a24414a5d9c209c4085e8d938c529763644b8912ea26c8e8a924e344718bd1724686c8f6176438398409764786c95a1724c86992617a34cb1053ca52ecaf4bc08930c7f07f13c8c8618e638c09e5291e2a422ce1136186438619621c65a84788b2e431a3649c97a4dd2f1312bc26e5ea3e34d21)
(k 9 31 0x11f1c49f95511e284b08812924a42ccb1122384ac94511f614bb24e09fa6249cb791f2e6898ad2f447cb91412521c45591b2c24cca49124dc9584ccbd9634c4438b110a63c8197f0be46c9397326e4ac558811122749493617644c8f9552ea2645292734423e9f9332368685988f9a28c8588b49312e25ec7298b1566697529a44ca2883236584b98fb24249c9588fa52176b797f26e8e8528b913f14a5d9c612127ea18d12e62cc8e96f10b4dc51d2925627426c9f90e1433649889d2520ba5097f2ca4aca48a538c4851921a2be51c38414aa2aca204939a131a534728a1a8e2753110b1322d4c58be67c3657f0bd1b2b7885a6e28e2ed0d2561c68c86c94326e8e83f96f4a5131452324843ec9392b55c1d4bd0772946c83fa3a2645352913740cb130c26416299a7e4a46697312951c3ec3ed3f63c20d0d12142c8c92b0d91834a4959733225d48c9275bc334524b11764855f34c3ec2f543226434b083ec7742c239192e62529b92b0be2164d858d1f1a699a5e11e11e6287715a2444388d11b274508d929a126968a913208e9ca614a09471395955f25229a6294907f17aaa83ba464b463446891162624899974341b262af629a1fcad11f18a44ca910d25c0871d4b092f23c598c53842f423c224ad142708b30931c4b08b283f3142f4a914d364949f65d86c8c529a93886858a5a8c80dc2d89530e24c459232ec8682daca4ac2ecfb12225c508ab16a4d86c838929314830950a547c5f13913123648445a8e2325d91d25a2266c84b0af8d91fc8691d2724b46286ca4e4acfb0a398a4c49f9491c23ec295274a456c94966618898629765c817c314834a4254b79b2584365490fb24420d4726207f3149b14b4649090d34caf)))
(br 143
(br 87
(k 8 27 0x7111629449d651412f436c8d152166628b50db51d130cd4d49682d4bd16606e23cdb43443418a8696a17a7d93d1b63386d90d4745e87728ea08a3173564b18a3a922b45c9292424c42cd2d24e3948e96b27abb87185e9752d5190558b507722ccd1522f44986740c33416cc38ad27a2341285117a3b9272062a42b86723258c7d8b32644e40fe4e4b31c65dca3a3629e8c98915a4849f92d23a2642cd0321c4348988725e57c9f8a528e19c549032324b82cc9a93125a4f4ac8973ec1ec8d97a49cd90b32422c4438d925e51c5694e2264e43f8ce92d0776c49ea8214a568bba3a28e27e51c7f43451d212d619c4b86d870ae657c4b8bd29c4345b08997910e2c49093d2d630aae08d0714d49c87f2466695912f61c4891d1132f44f8a73ec51c5e8488a529c62a321130f627cbc9510e24744b8a72d651d552824b49a93d364bb)
(k 9 40 0xb3334899491ca474429652624e43ec2ed132f4968e321a46424428cb915144c2d49710a2b49b88e9662162eccd0aba269c85189d10a938a88859272cc9689ba6a5542cd0d1371cc4b93f294d11391f65448c9273141391dcbb172294464a312e384429832422b49b9270b92d5330570ce1acb187314a4dc438c526249c5c8a31564b5030c39765dc6c8cd272434818571394dc8b0469722a44487f0ea2545a8691c21cc668d92642ec338b316a344544b9226394bd83b89916a81899a7e2069b88190e2e64c49d8b34d42348693b61c2e4a313722c5648e8b12de0ec96867166938a91272068c8fb36c1fc2ed3d40c519292de55c9a92d2665648d9311031fc9093713a2661a9b658c4645693e092868731421a41525d9221a25986890d4e44989c8b921a3944e9210a35d48d05a95a938b11393140a56349689d16a20c9ba064cc4a8b11661cc4b92721a58cba9c227a146248ad42c1c2248b914611a9c97a2aa2f42d50b1561cc548e118a434850d121640c99059a367d88e92d13a60cac97527a28c5a88715249c428bd1a226458873364a7))
(br 134
(k 5 18 0xc5176629f64b4668ada262844792b2de18aa385096a2824d87194e0e25c85d9b62644b8d3)
(k 9 36 0x9314a27eaa8db3ec4c887296524628544fb2be384a493111e26c5e9414e496855ccd18a9a84d4fb12e4f52b17734c3144ca5223a5dca489b29e34c9588f48c3154714e26a5e462a320d91f6a89232ea3146994b25a4d4544a729ac381b23b88725625c5c9f661c474e348444c464c526a2367d8872d43142869e98614a2cc5888723c19cfb2721865152116546c265351291194f47193315a2d48d8b12423ec5f14917a10e6889b53c4647da5e0a11192c45e51928e459c6242558a58965bc9d98627a4c8a6862ad69c847a9218a38cca89930e9589c8478a3a964bcc28a92de8c8ab46c27a71a8216a4d85aa4617aa78a3a5217a5987187292125238cc33ec2262b470a7a234948b129a26c138b329e2648d8a90ee2547d923274314588a7a325c89894a11916261a5a11938c728c52424e45a94e0c538d352bc09d1662329eab24a4338ab0962944a4fb14e14d2c51b146618afa160722bc2f9724d4c29430953445492f25c15e28661a3216a4385792e4cc30c6b142132688689724bc9fa3a08d9f62c4af17a4b4918d12b25144b896a5e1c69e92123a42cd90a994124248cc282ea9a899352b2474cd11912a4bc668b11b244c4644589b25a2c45d2464749993e0b926a4c4a718650cb59230af46c2e89529628c42d2b12d2c430c4788b1352e4a789f3ec4651d2762566c89b9a24fc5e8cd242698528d11662849f92113a44c63ccd26627c335291626da4e0d327aa788f09916215e5e89f2765344b868a3a5045a83d9b214e8d857a4210e2c435a320fe2565788f09b5948595f30c30ccd0a730ea388ca862562bc6894310e23c358971434846695f34c14a5390b1b22f4668b52820b35acc30a759429c971a216648c8f0a754caf95610b53d2f029c989a615d4f16a4dcaf87f19a27cdb49c30c47a6614e5d88da7e56d03)))))))))))
(br 131
(br 140
(br 107
(br 97
(k 8 24 0x9aa5a588b712612e4c9612ea1c44f8329462ca3b832871092268ab0821461464e8890822c43d96b2262acb90a30ba92d244b10a31562646989d21e5c81029e9515d4ae98112e44c210bb124348ea0ea206baa4210e44c26aba9622a84e82e49d1d41d4bb1da31c4b4910b92464cc948e1292125950aa4fcad1a10914d42c56512d3b4595330b21464c87316e34c4f8c71162e89e9650ba584a890d28e28c5b8411323845c94d21449c274a309d43c27a4ea06174ca85c92e34c1a5290ed2b4898969625f824e34c919225890f2260ca4092117e25c2c4bb2521646388b0b12dc4f8ab51428c7244ca8a0ce214ed21a4d44ecbf081b3e9685d1351225888b1515d44cd2129422c4f8448ee0ec4281dc6b2042742512145c28e5197e2662ec971331a4a18478bf34c11e4488517249828c771260f4448d32c4c5)
(k 9 29 0x14a53c134b588119e2fc5352f19a4f4a7a762665359d1612aeae8b10712dc4bcad0a4a668b8768a893f2524b53b604c489da8a26a5cc518cd28ab68438a491f2ac49caf2c609328c7b09115656855ada1353b49e9763844cc5798f4ec3b44f0bb5ac2945d242126174b128a52d3525e2bc4f8632c651c9388111f2da4f44f93b15ea8812ad65149484f0ba21c478ad2645244cc58a3e2bccd15109d4cd4f11f2668b85d9272a627c2787b15e14c8b96e15e24c9785da923344c9369184f4cf1562948b15127a5e499801499a8a948b68af2be585170ed5d45148ba9a4fc534a989f9da93863d4d0ed5d499a5e1265ac8b8772962ac4893f13b2bc8b2422a652c54547286484918c527e4bc45aba898a38a39a727a96845a52484938c72f626c558a795e12649c2bd2924253d531650af4a5170ab3142c47b9434bc22cbb11752424c5c84f19a4a45195312e1fcbd8f709331c2ac9b0992c424cc51612eca4a6629a15eb2a2627a4cc2c54948cd316b2c25449e9470ba2144b833c5ad3d2e4318a90d617e93979264264ad09329427467a9e53428c5f913242334af04e89933c5488924e5345788511e44c528ad27e4f817e9a93212d2654724e534f70a317233cb118e2762c26794729a2fcc513502e9623142aa765f43587309354c528678c22764b86318e2b53314734c4d89996b0cf24c5894f15a5d870913013e48a6a5f89709f194428e115d28c5694d07b31421ca50d8a3ec586789aa765d9162c44fc9b13b54d5f09909927caf86695e26c568c513353c4ec5b1769184b4cf15e34cba8a91ca2146389b1763225296929260cb095328611e27c8fa6657c408969454fc628b2a9a5f42bd2345d03))
(br 114
(k 9 28 0xb28a5594b91334f42249f15627a5684799a53cb38528bb5e424c568999724c85e94513227c4794f0b25384fa3e33cc7099226132bc8530cf53cb591712a9d8668cf23e29ca78bb2dc8d84f45e9722a4c50a721c8184ec8fa2e5ac818a30a646c5397e0cd40c4393325e2dc918b914a47c89a4e1762a4308852ca2e45689d10f29cce89b2ce314528ab11e2fc5b9172265785289397a21c3089d0ab314ae89794f047a9e439210992f422c9998a5ac5f97228a2643a98327a1dc6789d18a14a81af20b919e2252d2862745f896976314a499a20642cc79812e651cba8a92865b4a295d17609923c999672862acbd0be4fc978bf44c13629c358c533caf16518b4dc2fd2d0af33c978b3a428b9a609327660c449532ba898ab1765249789510e2bc5f8ad16e5448d847a0628cb505e9721ec1248915224c334ab266204518911032b24dca39632fc48ca29572062fc5498a17a4c8a296a2465785793d44c2fc5b8a704d97a2dcac8ad19a22c4794942c6292f0a72e4514bb1452be264b511328c5794f31c2ac22ca997e9382ac9113219a998a31262d45799e7b8a18871174bc4f88f14529cbc83591616422e4298a18e9d89d8c218e34ca88ab14e1642f88f0ba2545192f2642446296a17a8f85c8872bc4eccf05ea461327b8a2aa65649092d13d4bc43a4e2f22ba478c51275d44ed6d0bd2644ccacace6445d4590b55445792f2420992f53d44ce3)
(br 135
(k 9 31 0xbf116594578669a24cc7693d17a2c456a760cf264b513e5f93327a29c4d4b10ef2ec6685f8a72ca2d84991e2ce62897179162314b396314e5789994a2b44f44f53331c5946690a61858533236ad87796e1594cc4395f19a4a48d8af26c33c9989b2544f4a294f48426e3149e9210b5384a199e33a46d2914358c4ec8d8bb4cc16a618bb14a5e82953b49c46cb711b57c54d1f0ee21446cef28c2fc678b92c647c909512864dc28d3318e4fc9e8cd13e564a29ee0cf4ed2f05a98617924cc70ea27e4bc9b2ae2bc3f86196217a31d3d13a18e668d1047af2674bf31613631d430b73b42f45153b2ae2bc9e9210bd3dca196513b31c9797615324c5f88714a53caf9472d655c769512ba26cc515d29a5946294314331c9993725e30c9d9468983153b2c627c5b9212b253ca293d26e47c9392f2864cc26cc752c14e6189ba8e4d461c4593e27a9f8acaa22ca544c5a4e276514b596d2ba4849f93531620c4d94b17a5f87f0b0a6a52ca89261865d893ace56c2ba6189912a614d58c527654c2a69f8b1112594a38a710656ca587b1765dd453321329aa6615914a9b9670fe584a794917e24ca893f24e2769a94b1362ecaf28647c23e708cd29a5e4619671594cc595272a21c24a84d5434ec26a3398a1164d54533d03)
(br 163
(br 113
(k 8 22 0x5ca8a4d42f56513a2c433cb50bd2ec1eea298a29c688b08b0a8a618da999161684e116525e2c2ae96d25a4f494886a7647d8d0a2ac2b185490d56434d3521a6849794b2c630c76913584909592524f4968ea28ad485906796a21423cc312d5942d4af18d22420d350c326a59470b161866884bd8d17a3b48b881152628ae89692111c27d3725e4d4b90e1434615430449c22c89b89b98a4bd5913f25e46c968acb0a4a4bc89726a3aa9a0c50ea27c4cac22f42e85c90a4a43b4831a26a4968b51865285a45e53730aa69453526045155914e254529221c2564605131724ec1c4448952962454512d4344a52312d48433d4312d4bc4b4ae8e147c3441ad454d589)
(br 119
(k 7 18 0x2ae1a542d2d12f2f28985ea66254515351c23597329231e19a52c5da5a1fc1ad332c21a6578a28b22d4b98a8a92b389e85f8af59c679512262ce9994b16a4dd3b0b525a5682f5130bb29a618a696a4bc0c2a28b64dca58899a625a4a93d23c1a6a298b0a5575236145e9492b21d45a94513b4d430c9da664dca98851592dca5861a4626a5789aa9a33d0d)
(k 9 27 0x4fa6e13e998b2a5a57c2d53f0ad1769e84f4592bc4b4998bb094246574bb28a4385696209f3157713d25a132b294e17629c6296712e2bca50934d51726a2fc993342869a9c25e42ce9aa9a0a6aca6247562c2069a8ca0ea3848f1521865d84c98914638859567286b08a68aa0ea264bd12d1c24a84785face3445e9d93161ec3894d2c216229cb906a2ec2c4a951421c384bd08f30c9789513d2bc850969451ac4a53515e4cc5885794e26aa18a29761651ac9aac225a2e48f08f48ca508519a514591172ba2a4689330e1122a285f94e17e25d13085334bc84c96212645c9195e28a26ab09762ca2ec5e8b2c28574a51862bc30c890b244c408b1314d321a47c5e45954f2de1fc908bb2a226a998d3161172a2834c995b45158509d5642bc4c92a12a2a4c504c895334b284128c19a52d6138a5749994f2428d8714650ea53c9792214630c5f89f14e2c49089ea06116a28c50479322e866892708b296d2d2584a897928a1864c84e8aa2f25197d31a2ca3a84e98a1465e84ed2d27c4bca90550ea314af14f206cca9a26a12d4d54f28624c40d3b13b28c46cc313b694564a5a8a26a9089d97e12d594a994b17e47d9b09695e53c9509da5aaf97d14526ac28a291b4a47092f6243328d9792ce544b092123e2fc9484ca664dca292f2d4cf04b433452af254cd798b514b089330a48c7091310b14a33cbd1212bc15e968e14d4d321a3148f89f15a5b85e89493546c6885d95310e2450b0bb21624ca50bb13e5f8948bb29e2bc8196518a50c9e93744c2fc4a51326444c8d9da1762d4948a515e5187692927a918898b728a334a790b38424c4b4cd27a4bc9b8819c25647699e22640d3304c8e12fc3f88b2ee53c8984991e50c9192f08f2864385c93333c2fd350b1334334428932dc44c669452ec334708b229a214c534cf7)))
(br 177
(br 93
(k 8 22 0x9d8a3584a18bf15e57c2553f15d4bc5856d2ca2ba948b09da145584b725a4f428a968d315e44c2bc49a4240c5191b0c54ec9e86993b4bc86a9a27a4bc948931222366892d17a434578b21728f84a89f13d2f44e8751023b49fb2a5f4da82509a7143089d0ea52943031052ab29691b246434a8b4a14a1357912d2664f5850a54a4b28ad83352d30c2952912959cae87b9da46c6892318d4bc4854f6241022446527a4bc768a18eaa68d88cd16431cb2a3e38818e96b2a594a795110e44c9093d16224c53cf729a1642dcb50f73b4164ef06b254ad)
(br 65
(k 8 28 0x13f136574c29452965fce326628c30c9f2162768d9130be40c7b8858af34c46c9d97e276a98b98af2063b49393d0e34ec1ad2d5e42d454c9d8d65644b4952d6294a28473bc4b54f09398625a9995129a1a230d1b1ee216bea1a15334c818c727e2ce99a2e16b4fc768f7216a185b8c729e45c4595125a574538bf0bf46c81a3e0bc9a65cc5e94b514ab92712a16ea78779163dc5189f1752bc30d3b0ef46c30c699c61c615e5b8d322ec2886aca21a2364a97e2a6818588a915a2fc5e9851c252c8d84c89e19c5192716725430caf0e34ec81886aca2167b8d621645d430bf47c2dc8b91f2061c69d8a71863dcba8ed31c5104d9de1169d91321628c9494f20647d23)
(k 9 26 0x14d25e23649d7538c5f917175186604bc96d4b452852ab20471c6968b50d416461aba48c7b9331754f44f58559c2641653322e53caf9372462941a98929aa285aaca1463d854cb298605ea5a9fa1627e9d86193b57c7684398b12657896a5e25aa681b8d31860fc3b88712a2fc7b89d8e11862d48d8f712e4cd0b59c4b49996529a57c768a712d4bc57a2e358a693d12a2d4a288597e21c699172be614b294f2063dd430bd16a154b98b112f3dc4ecaf10257c9191b0a330ca78528951622d44c8af14e214ef0f71c628c7793725e4b86752d24e4dc8d9492765fa1a0932bc708639723dc4389697e3351f1864b50b1522743a8b52462543b87b9673bc2dd652922c431cb903898e5e8a5889af23b4618f72fc31c5395f24e544a794b26e252918b53025cc574a31da1dc6198a27e5785b4a30ea2f4578bf2462d4a88952ca5346296b1629d87b89316249c9693b29a8189991311657c315232a24a45194f1de534938519da4bc26c5193324e968979232bc26e4fcc710a3bc30cb71361ec4594b1da2069186295e2c49488e2164a49095124e28c9997315e30c9194f296b3b1618e4ec9992d28a1126686194e266a889516225e31cbf1ee17eb582d4c73450d12f17e574968ed24e53d1f06295e22c4fcc71da21c51851a661c29484c92a2760955654b3443b4458992664a49b09da963844b858a8a5288ba262764bc8bae612e618618c50c7515370524af52ca28c566c539c64f877830d3d1952fc979172664a45bace1ac4b4a536a17eb28359361de89822cbf0f65349189713e2bca786694e45c688b540c1ee9f92f50c2dc30ca194a44cb3825a61a162bcbe8592925349e912112918a696a40c7b98e14630c578bf29e44c8d8933b43345b92347cad)))
(br 93
(br 205
(k 9 24 0x58440c27457c5f97253d611229a97911e1596255d1612762bccd15d44c1c6b096519e4cc5885ea2611e7b88bacea289a9455b42c91f05793b23e33c5e97912449a1a1612f45796e05b224ae8814a49693d065089a765a89d8b64f49092f2fa5ac50c868f73164bd3530a17262861abe2766685bd3525a40d5907b25e126479a60b530c548b927633490854a6a2254513511b55c9794601a2f4b708111226c578a319e564768329522dc5e892a685650d0a528aa1896a9e5945e88d95e28a358ca8b39a24349996530e53d3b030ca5514a79655e41ac8dada32a2e44e8450c21d4c28b71025948f0930c32946888144c6344d48b47c1d4909a513a6144096545c17eac92d26a7689d95925e2dca783a9a26148b87b9da1144091328a2a45ea9a9a93a6895d2864bcaf96b0ab53c57d9507533c4d56d12325448d1716e2f4768b2a262b2c294508a13a4085189da861868694f23e2fca5624710898a331c7b9230f753c5f8ef0a53344ed1f0b5254ad)
(k 8 27 0x1ed3b226b094922e53c27eb0ab2112b6899b16276bc8a7a42292292b094617a5b84d5676744cc4ed352f2674a79da2c297844a524b49e89a96112f4ec5b85395e24c96a1a2442c81e89da7e48430d4513f25a8b84a46722c45d6d12f62c2bcad96e13b314668b953c4d4a2a1aa689da3e1030cd4cc62d132be46c9793b095204254ed1ac30ca2876a26152188f708b94a3b47b8cf16e21c18e9d95130c44caf11c1ad1b25e12a4d45909696e2a231ca51ee66ace15e2e4294cd47c2bc6695d0cf28c5153f13f3dc9795129a8688684aa6aa78e206b44c294b29692929d8ed27a2548f8819ee53cad14d25e2b44ecca92916a2ca9992f0954f48f0ada9ac282d58b1da5b4ac8b292a515610aba762ca9998514d4b49e825a8a28a5b8a68b51643bc6195a206254cd59c624b2a3e2da276b29452524bd9d0cea8abc8514b08e262497a1a2424f45191319a2fc8f8a7a063dc4ed2f3158d))
(k 9 25 0x15714e9e9861ac2e8819624a44b50b10b3dc4f45a96e1de4a85ba3e3b40892ad0b2be61c9389d12926625cc316b52c31cb710b2c452cbf22e3b4204668418850ee4c8a69c21864884e8e210e30ca708522430c418890e2154c707510a2fcbd0ed254590cd29a818514c7226529c62f438cc313b5e4a531c8185a99e61445d6514b3b44a8578b29c69a8899ee12144d330b51325949a9c20c331c81a4e1c633c2a463a762245886196e1624a861abe29c8ba8a1134fc979371134cc52c7196e14644c6898e20693b161350a53dd032fc6b2768b93316a5ac9a88b8b616a7b95d0b93b41468992616a3b8498bd2dc38c9d87b24e53c9795e18e4d457a0616e28cbf14e13a1ac5789a94638c3b92910e3345b98629a2549497533cc50e10a59c6638669861fc4b8518cf0fe276638a74cc30c63a8a116bb89a92d1da4dcaf10b3dca7927434167276898cd1ac2c85950b2764b4bf15e1ee8180d69fa164f4af98b2061dc2787512629c294af10e2fc5882c8b53bcc31133b4ad0c52ba5ac679772ae42c38ca33265cc669332b654c08b2e5591c28193d07188327c8198e49d1f0b39de2bc7ba36bf8d3)))))))
(br 134
(br 150
(br 156
(k 7 21 0x12d0914324c23cc3284224d917e1946685e89328e4a8d11622dd750b11126d4e2ada2ba22868aa21c607b2953b09930c4ed1723e0e2a8aaa2da1f6aca6e2a21d4aab0a2a2a0834d8f17e27cd394725e2dcaf8710fb53c6ece307db76458c198f29c2542d99733c30da516d50461433d6d34535)
(br 186
(k 8 26 0x17e3a8c307551cbbac61a66b8a7a6a25e9388ba8a13a55842d815fc334850c73345f8a91468592303aab65954b15b4d4ab99b2e60b927c1d49128e2fd490cd2926c8bfa7631ea78cdada1a655c5f8a31a20cf0d5350ba3652b12b2c6a281d4b91242bc9392b1a63345b92a15e0a7524750322a41289d1220ba148a12c41d42c63a99d5249598b2fe174c396b1a2254b2842a8a1c68f96d17f53d8d5642b2618ac99a26c488d12ba35d5506249d92f0d348d630cd4fca594f1d42e46792f3ec1d4d71832be6cc3294f1ae2dd4715b14f58c58c85a762dc6b8afa8eb296d06510aa28a28679f6548a38853442445ec518af23e6694f1b231c498b71a25b4a28a90aaaaaf212b2ac2ad1f1c630c28c978d70d251c408bf16e344328cd1722a4cf1451a630c688bd12509)
(br 76
(k 8 23 0x14a28e4ec7b93314a849d933a4ac3b2a0b2a6945b45ca6a214505451b22c44ac9d8d72c626ace98513b4cca78b2a8a11e7d8d0ada10b3dcd154429466b621574d442d3b1b22c4b695b2964fc8b92f12b50d911b124430c858a5a464bc2745c8b115e2dc7b8ef13335c6c93e216c2861b5a634515510bf15e33c7b9855045051b14128aa3af22f250ca38b71722ca16e35ccd294da9c532a5055d13b3345898647ca595112a51c9a8a11520c33bcbf15e1de8d8d117a2dca782dcfb35ce29091354ad55)
(br 160
(k 7 19 0x18d1c4bb2562a26b94705c9565b8bf88530c31d172be1726787142e90a688429522b2214958ef16e754b6812a8a5e884821467aca27cb928a344228491452f4548556d46d4c2b2a1595152f16d29e5653503092b1c46b89d2b26a44899d292604409511524d46792a2a260cbf)
(k 9 36 0x2c610b4ec9f23eb293f0a5ab647c679cd1ac5fd372da2ec2ecf717e4bdb10bb53c5fda90a1174ec8d4a8a6746c8b11bd14f0e209f42d3b2961767b8b759491838a5e6745f8b10ba65467af228a33abc9ad3220a34eca28d30ba2c45f99f296365652e62b28f8acada6642158129e36222842b6ac6842a560baa88276ad95727e544c6af24bc6791717a654e292b69429ebcb0a28a2f4a791f1623645f8cf14e544d292a2760835b471332654c285947b8951522745b8cd564334bb14e2e4589816445444935233d350d0af25b433d6538a4d4d709513b594a59d919d514e292b1ae17ed094330a574c0a1210aa495f030c2ed3b17248ca892b565672da2742ed792ae57cb18a8b4a10622c478b1a7e604308892eeca8ab09a8926b9850a88ba2dc5595f51458d1f13f27658c284951ee46d4f2ba28a978a289545c2f2b6833a5653850869aca5e45196d2ba0d4668bc95235c4e8b942428aac88599a19a4194f13b5445152f23e4ac3ecd70cd42446c8593517a294f71c44ac5156350c0ba4a84594312629c55a6a2841a89d525890c315135cad92f0d26a4488ef0d7574848e317951467d6d071b1257477ab23065746b9632ae33cbc96d15250cc29352a252c9991b3ec5ed4951c0c7594c8ab218634ca28bf15728a5295f0fb2a41f652a5e1863683aa922b25e8294712541f6bc9ae28412466a2ec489a95929e574689796041a67b8a71c65e48fa1212aa882fc619452be2b26394a3641e86693b08a588851892dc2dc58a2e3442a4248a52f4150a50a528a618d72be3122f25483d2921643488331c564a115f22e69891052b121629d95f266524848913341c4bd12f14256c408b11ae45c6995f12a2b25e8bf1223a8d117405d2c58912a2f46889114410b17e528f71769d8a72be1445b949029c8928cb122e1b45e8ac94514a53ca10a129e8485e9b21125488576555)))))
(br 156
(br 141
(k 7 22 0xb515eb18bb33e53cb38b39a62447187f11e29c4ecef13b1a42869d9ee15ea58b197e1492bc4d4589861dc5287f29e57c33c8f14e54c778679ee2fd2705789928c28c998911b2618a713618a558a39621ee528579a64dccd0af051b1e418bb1421cc8789b34a534618d92dc3dc558ef14e52c528e316e26c5f8fb1a662c930a31de2bc314cf0935d45399d1473124a93b13b38c2dd4b09347c3bcbf0cf3b509)
(k 9 31 0x13b266554ac9892be2fc9a88798f2acaf1361da9789f0d769c5a899099334688bf1421ae3b4d90339aeaf87f15f29c2bc5154d34c424bd0bd08d18a1469a8a11a229ca68af13650cbb1a62c466885132364f70c317e1a6af8d75bc9985a89517a26c518d31863645d8631622842c5330b1334142318bb4244c8579a267a56176a39491c614b424314768b50ab22c68871ab22642d49f0d14ac38ccf0629c6348b6922306564a58da9a53dcd69493121a2ba95542431d434ec33d3315926a18a7189126697819e5d8e2668718fe57d1f0ac9a631c7b9832864cca99470c31a64cccf4dc4bc719431f65b82663b4cf4ac6c8ef18e14e18e9d8c399e0ce9984c8a266c28c448c72665dc418a73b44ecbf30c256619362ea5f47699b31e4ccc2ac618623c3197d09a2945f95f14e2544d8f71ec294ac96d13b13b33c4687f14e5a5352fa62cbd89516a26cc295f60c4ac6188499e29e6b8b9ade4cc4d4ef1361a69f89f9b2a98528bd21236468a5e15e2f45f91f1165b828aac9865dc4c9a50d354ca78b51da6145b937266a1834d5b0a34ec3b428d873364ccc28519a2558a9ad2106be85593329247c6c94327631c45aee25eb18348d12126783894d4d44ecac9530ed2acc338c18a5145a93f14a57c6b8a897e31cc31ee6144d8b116e4bc9f06c986276628d113b31e768588b557c4a92f0fe15e7186194e18a698545732dc2927693e1da30cc714d4ccfb49c292669090af53ca98ed2be55c9f8ef18e2fca582de6ca566b8a51562be8f94328e38c2ec698a50955dc588cd0d325627d630d326c398849c611e61a661c650c7794725630ca58fb4ed17))
(br 154
(k 9 26 0xd715e0c35dca2857ce160459d3b0992fc30c518ed2c22e8aba1613a5d81dcc356415e51945266244f71810da6984d0c31a434c28cc3284bb1562a4b485cab224435c9712a4bc4bcf713e1f65785794213324c579860c33ed0b0c31f6348e217733c4bcd715e3ec284bb97528a618bf0fb51c21e678c34ec2de6b9ee186858ce958a5961302a087da92594a78618585510a925469869b0e5ecba94519a1a4d718e2de978155572b25d4638d32de578baa96266718619de91895819e5f99b30c518579629d89114e10f33c638d73b419eac8aca5650828cc1956ab8a992f19eb487d83b53b43d49173306a583bd0f18a91895ade2a21de508774cc33cf70c32a231cab8b729233d0b1490af142c79a638d270711320bb33443caf1860ee518991c69d9992ea1f62e5470ab4ac30ca11611563496914709328c4c8ab2d62d2bb88306699e958bf1de2ee71851a767085f87daa2938b48bb244334584af55452d4146c1c246c578490ba50c3d87333c15e6794666c5b89d9c61eeaa85f8f731c554910cf51c879231693024eca494f1da156999ae1722942bcf71ae5045a885b3a334539332ed1f)
(br 162
(k 9 25 0x3b4a397a4bc4bd3b29a0d72ec6999e29c4ec850cf2d4708699721ae4c86b8d32fc34cc305a90f13e2646717e35cb14ac2fc97a962dc34c6790f2a235c5b98f1b24eca49651869989d8959ae624b29491a66696e3145a8bd0d32945c8ac9621f6668a1a1227e1cd3b0d322c34d752ca1a64bd4b13330c34cbf0679a69b83146c9a660434d0b26e25e958bf2ca27c769472764b95745c25e5046693b2ae5ccac9871b256cbb17e22c9b8c32ea5449f8ab3bc52462a5e2169d9812ae364458ab2fe35c41a2e3eccb9792b6594334859334dc2ecc30b18d91ae65d1713219cb78ab2fcb398e0699562ec34d0b0d333c688a719a10a5a86b9621732eca58a71ae4f8a197e2965cca09322166ca564dc6395f16e7b8638f71a613630cd70d71ec4ed5f0d34bc1ae61aa6069ad69597532e3dc9788f1a216a34cab26642ccf0cf50c35cb70cf19a4bc9984896287a4e097a7655cb2989302524b48672ea099294950c73844188b45c6190928e52c7b9c61534bca89752966dccd8a711656485853a5658c4ac5bd2f3ec35d5f15927c23cc30ac99a4246998e116a384f9c60ce34cef0cd43d23)
(br 160
(k 8 26 0x17315b256b1933424af95926e31a5e885a7eca85d0b4ae64286348560427e95895a66e285658d4eca4884aca146ab8b690b5740bd4cd2b6141ee614b2870ab2146c1b3aa889587b951266b9947216594ab94916a53c9d8e352c5849989955425e25e9d94b4cc4bd990b717a4d8b930e5b46194f1162bc9b897a7e246ac8bf0cf4ac1634cd6119e51caa96524631c4c8c31c62fd0905286b2aa9d94917eae85daae8b89786295148c358b51a22f46797f0c538c5f8628e317438c63a1621222e9f93325e2fc8595116a5d8e2a8e132aaa3e05aa969586b8e12d253c84a5e60c4ecf712b554a49372ae5954d14715517630c4dccf1a65184c8cf28e30c8f8d32fc28e5fa5653c24c858ab17e1726795f10647c9b97f16e26ca392b3dd1b)
(k 9 27 0x51ac2574ac96f13655c6b8b08cba56878694c38d74ec618e135ca397f1c24fc6998b2eeba9832ca1624ac5b8ef1ae879672de2be0b2628ed56434c5ab0aa8851ce11534ad370c528e58d690b29c232258a660d34ac578579c62dcaca960af3dc9ba9e14633c9ba120c335c99885a961024fd630f7424b489dab208f0c627d3b2c2564a326e19ea18564850d35d4b494b16a9586b87ba665b80d69d9863150f49c2c48494f1728b8ac85caea2869389929e18ac8870aaa2769989daba2aa4ed0f14f2964cc5c99521ecc89f95562443cb98bb2aa53c4c8d121634d791612d42f2624b51a635d094bc58491825ea68b919a2acef06a4dc619510f629a4d89d90a2364bd0b29e109534b0a4e47c655230ca8924bd892d46b85d06905e962a69272b220418d49d3b266136668ba27635c32a4612a8f82fc6792a204228bd12421e2766688117a24947091ac2c69333922865645d09d424b482daba2125745e8490ba5a48ba9a3a8708af2362e49185c9ae1ae5586788134c0c6ac8cd0af0dca384d2d64fc8b9864286695933a31ca588d9ee2365f8d34dd6511b0493344bcd7212384624588cd47d550708bf47c61871a46424334f715622e6b8cf1363ec698aa866a7e29691a5e27e15c09ab1861a16c797d37e106bb830d3b27c978cf2a625e91867a8693aeaa48a5))))))
(br 132
(br 150
(k 9 37 0xb28b2a662d651ca1aaa6142dcf715b2ac34ce30c31a6438aaabe1de0cd3bcc31525045ea761a667859d3b266a285589f94759cfb0a289d8ba2b4a6af2978a293915a2ec9786189f2ae2f4438934ec5b9411792ac679852fc1543a9911a615a7d99931a2745e95d2da61454876a722f628c654f41ae2945e89d1322a44a9da2dc77835d5f2ce53ca494b10e50c5b9ee34c594a71f655c16530d8338c16758cbcaea4ac6b98516e6785ac751da38c9c95933a2dd4d1431ae3ed2f04e98634c508cf15613a3a92b1ae2a4568bd1722dc6d1030a525e13e3a9da5bc564a71f638c5b87195a35cc70a51f614aa1a52939da3dcaf84f0ba4cc538ad1c65e4ae9472562ec439492da186a1843ade53c3dcaf0a156449d4b1b13442b4551651392643dcad3343352f0e309915e2ad6526669848899142a28618cd0ca264578d115a2286985d9564a828c9798e2bc594bb1862b4bd05e88a54859d5927212a7b95f2ba4a4a39792dc514515892865d4a389491e704e29410bb6744c85e55d2b4644e0a724ac34ca794b28a336a192b614a548c1761ee5b8ab2925b44a8d748c54838a062463a95528e52c2a52b043a0635ca197e2be35c2acc749c2f4639f628e18e9192738c1023a99e8f829c8709913a52c5ed330da13cac89117a2844986528a3b49b2ea1741763a9452962acef0ab18635c568bb13a1a6818c71ac1c44c96515a5f8578c719a33c4514b2dc554ba95228a9784ac8197651c69863a522744bced12347ca51331ae40ca38a91162fc4c8a709216e2acbd9a61b48f8ed2ae4a84a85b87714e48c4996b0ce1ac9b8c719e4ccd338d17)
(br 158
(k 9 36 0x1613b4a59372663ecac95317a264a396519e2dc187515612f25a4af8352fa1795148135a504b289584a942ac8b089206a1c89da6e1222845509daca3a9470bb1522e897a72176276504a995f28e4dc7188113261aaa0b94ac5e9596144e4a98638871de35c57a5e4ecc50bd266584b296e89834250999112b292b2ae68455d912da0da388650fe2ecd288d06d5141e98a16e699854e410e508a71c62ac4d8d71da2dcaa93220421e6292b2742f53b1452a4668595b117a284469472bc24c595391022343695728e4ecbc98d13a3347513919a2aa520284bb4a466aca2bc819370aa51c6793b16e4bd4d026c709432be4a4c315e2fc54895554878334c32644684acd717e51c948b924c4ada50622f45b8ab0ca4bc255852b428a97a9225e10269855a562264e96527629c7d8e319e5245b9ca18a25e769411364e4668e12062062bcc316e2562ac5b9a631c7294d1c6595750b08d2a726345790f2565ac751ae224c28bf19a0964e8b90cd1549486ba5e1422297d15209d04b30a50ab25fcd59652c64ecba825a824fc4e49d9da35c4e5290bd43cc507683dd752f4578ea2a49c97d2b2a685d4a115e5b82bcd72641a65b8ed1ae334da8ef25417530c538ea2744a90216b5d45f8bd0951c630c5483d3b45b97d2525681422f56b1ae264438962b44093f0ab31c204fb0991a62e8639c61a62ee7196e1c6899ca938998264e514656439462a8e4a433db112a5549c8bb38c4cc9c94b2ac66862a561c65685d97a2fc2dcba9ae0bb11652cb4953314b292b2aa15c4394112a2a6718e51ae1aea383954114e28eb2857aa61522e92f2b215e2453914b28c314ab0712eccf40c2ac678971525d4408911322b45785599a2f41ec5b87f0c52acc73ed1f)
(br 162
(br 139
(k 7 17 0x1331a64ccbb2f49582fcd3564768b2a9617e678a5a6e4fcab85da0616e33a438d7206918c70d31595944398909a2247694d13255c949c60d31ae2fcc519e40cab8c75d40bb2f5332062fc958ed1222064cccf1ae97899a86246ad98e1ec594d310e2fc40d471320bd2852904fa5220d5713317b594b794f3125b49492327655ce30999424a4aa9850c724cb70c502e976509aec793b156554618890e658c958bf0bb34ca595711619cef0d73b513)
(br 145
(k 8 22 0x133206384b293b31e57ca79632ae116a597509797523c585650c552c2ace31395244bcb934c38c8196329655cba93e43c27c3853335c13cc708f1767692905e98e1a64ed290ae254af87b16521c4acab16e51ca884f9c618e2dc3b96d28e544978952be21c55ae628e6b86ba9613e395571753b51309f2be43c2c23290e21e5a9032da5249998617a5845a9332062e45589511213e71871a9629c7d8c3264206524a884fa764a4af8628ba18c284d10612dc12d471021566b86bb125d8310912643f84d903176286948b71c257c6b81fd390d74bcab0ab4cc63ce331c2ec6392b28667c4bcc52be2baa488128e35c6545eaca14a2f8b734cf7)
(k 9 32 0xb3894a866a4959532da33ca395b1da5841f633c49a5e3082d2be2f4bb0a992b4bcd30d320cad88b0d32fc34d7f099a86584c296d2aa56c7b5cc31c25e2d4c4ae664d292f627cb19530cf20c458a8a6626443a761763ec9b12f2ac2fc0945fa52618e30674fb4bc9d8ee19e1324e4675b12a2b3933594252b3aae0cf5e46187db1a59476ab21762e6719410d21429c8614d32f4ce95b03887b11e21cbb1422f4a98c517226467a7625624d3315f26cab84ac252ac1769488217aa689492b4bcac9610ee7b85fa6e1335849515752c8180e253d892945a8c5362176b08b917a18e5ec62a661dea68959321ee8187b90e04a1de1de63a662444592b0ef27c6288717e0e28198617a4d89592935c4a4d313b2ca5742fd032ae53cab09daa2314bc96d11e0cece8b0a825f4b2877b62186a68bd1ae2653f0b593e43c5f8d71a630c5ad4f2861dc9f8ab29622c5d96e1423bca39430e258c438ab13226c698b72de534be9852da9c8548c50ee2f49c94f2762e44d89495640c9f8c354c2f42fd472769b83d93b0b712e4ec6390f17b27c439760f6b7869a06176958d71332565584993615d4a4b097e20661c9b90f2562245f9471fc4ed511da978094b4a52174a69612a2614629650ee40c9babe8983892f0ed1869d88f16a25e5e95f29a5945b8c71c6ba82ed2f18e57cb295306733d49)))
(br 148
(br 151
(k 5 17 0x628fb0c544d5d28e1768f95331a504578a6b2a4cca89431a64acb4991)
(br 118
(k 7 26 0x191694ae98512e22c2494a09a0e25295a2bc28c6d16a05515a60451912b68b691a2742b4a918aaa9a1352604a89692f2184ca98930a5f44e82506a5b59d17a15a508810628da3dc5a8bf31a2345e8ba6c42aa5a9320e2294408bd1945542ae619ae49c4689d13238c629b117a3a8aa8d718e3dd4d)
(k 9 31 0x2f2c28a91866d43494a2f424d4d0da234449b119a12851b3a124628528628558cd594594bb165224e086d094468668f76d4295a515e0d113e5288916e0d44693b1421b4579461421842949911e1c45788944c0bb1c4d08595740928e9c84e4a093f2aeae9655f411a38ada2b40b21d4a19262f4478a11852dc59cfb02cadaa38812d4ca8d28534a123e34430b0a55cca96d1542262b5851855aca399d102e48614b69512d26047b8d117a624a68a915aae88216a3dcc39c508128c2d5130ea16aa385799a4ac9d8ab34248cd497d33ad685e875174c88b298d0a385d94a128b718a6f4142629471b42dd5f28c14dad18f64428d5d0c355c31c5495116713961c4b8a91164aca998a57c689431de14d3b09c98a348b398f2ae4ec628a109a31c3496a2761b45506395e05a9366394250ca88449a613e2ca2bcc32ec25c4f95a18e30cef0b718e2a850ca135c5955f0c316a43c99a8e0b5284568af55c61cc78af3660c6ce8ad2f628c4495110e57c674e14ec34c9d9522ae2dc4385b97628c7795f1ae154569471fc54c28cb52fa4dc18e9c94a1244b8d32be5a4b594715262a261c60a338d6713215e63a3e1761425b96d2a257c548970753845389f13616e5bca88bb2bc31c3a9464ac2dcd30b521ca38d73dc30c5b83f9a658c8d94d26e2049993b11f50c27cd73355503d0993122369c9812ca31c9b93f2861553dc5da761471c57915d2c6544af9376145544d0c35fc9394a14a8f86295d2a40b284aaa9bd34a2ac6784d09212c1e85d1c4208cd11426481077aaa5688f86a2723685293a3125a856ada2f4bf05a8a322635c9188139234c5f8a7594668bd2760e26284114a64465)))
(br 156
(br 170
(k 7 18 0x17631db31a61de9995930c6b8bf0c52669585295b57c4cc5dd0f27c30ce311b29c24cf71650c34ccaf96e27616e8daa21ae38ced05d838c93322628910c518e3d91b4ec4c83dc488d114e2bc5f8e329476ab23843f9031ae2dd1f12b2369b86390317e34c4cd1b1da21c9b821cbb38c59c998cd17e4d88faea2663bd4b13717331c778cd2ae24c4594b1ae34c5f8af2a6898a98ed4ad17)
(k 9 32 0xcf1ee1c68f91b0cd23e2dc7d8e312334c47d2f13b25e63831ce328e8b8a38baa3e59cd2b525288d88d92366c388b09c6544ad93718325e1fc638bd5048991719b644206cea3e0ce912ba8412c21c4539472ae2f44919d5646448d91f0a15656705588711e91889a2e33c24b0a6294d15d5240c246ada13e6284c9ae2fc6991322e2f456ca119e246719370a16144bd6115f46d5d0508519615455d1c4545473aa2461ae8f8e319e29e6298f14d5cc9393f11f5bc48cc72762baac89dac25f4579475ecd886d12315a29c9591f28e295572921595756d3941268db9230a99848c8d90f56c3855112f56443d85123236b78489c62066793717345c60c31da122e2f69d8c8aa2394d499d15a2444c9ad0715051f29a18a504568452fab682fa519371a6634bd90f29aae8e117e2dc688911322b4b98a551c57b6a2542f438cac862aae5442fc47ca150c63d5b12343c8d8ae9a931e6ccb68bd3425642089131a54470a82344136ad9562ba6789995d54d85099224d28ab88fa862fc5e8592263dc50ca127e4cca8850d23564294d11a94ec63d1b6743946691f12a6c54908d9262dc2dd9d2da3354d0a534a33e4395758415631ce51ae6245291f17a33c8d8bf1ee34c688c31462452759463c5f8a32c626c438a48b7183276ce9172da52c46d4718e1467d88719a1476352f16549d4d0bf29421c7d8c747c958638bb48c225372d414a21e5d84d136674c514e1a529421e45cc517e4498e23e5b89f8e32bc31c7503149f88740c639126185f932132296718871765a8574c72442fc244c72b431d490b55342ca628af136084a48630ea2344c8bb0e2534cf16112a2fc619912ea574a694916e49c6297a0a315e2ecc535ced))
(k 9 30 0xd717651a463dc629ad082664b488913b2dab0891b521ac146d886b2c602440dc5276224209c91275d47baca0b548d1708f94a2c26297f67447c38ce54fc5855912328e8985d0b58ad49c0fe939ca5bc2bcf71ae24c9f9172b62ed4d02b493146a68a19ee30a40844d4d5f4a38a524647ce485d18a6a4b38394d752caca66103394b395b17651c6194322634c8b88fa765f8ad97d0b54cc295131a649c6b8fb28e48d2f04f98a1c6568e52b29b8275272765b4918b52ea4a92b0bd2863141c53b2be2ca93889923174584e098517a2a448aea17a5686b9655745853715129a978b2a3e2caa392b08196a2566788197e24eb284a9ae24e57861a7e0d69b85e8890cf24cc50955a448cc716b04218e5689d47d6d3b405db066193b30a1fcb5a6650caf85a98f10e58cae93246c578a916e254698d718a16758cc398d1c655c819472de5749f8b72ca46d1711322e5bcad92b4dc58c314a95640b546cc52c6ba8ce8b0976264639572ca4dcbf05450346ced0bb15727e638e347c05d2c69d8872ae5759d29a35c699372a65dcaf97528e7baaa1752d447c6343851f1da1868795a256be88f94108945c550ad0d4ac871aea34d550bd48c48cbaaca1721232d45eada28527141172228408ca1724cd6113315a8d8b0850a4e48c17a488ba5b45688d2567292f0bd0498ed654a097b17e2445eaea43cbe89baaa246c295917545c47d650ad1155d08b92f17f60c81057a36a384ed1b24e72866b0a26643c930c3276b3840d673b428c51ccf0cf4bd75165236b5831ce5564564565331da9b88daaa2ce2bc23ca31764fc999c624e34cf753549))))))
(br 144
(br 162
(br 91
(k 9 28 0x27c5c8639423ec254d311629c938b19ee186878bf147334728499ae0f7285390fe039942698d71ee588939471a75e4770b5173284538f718427e34d5b2d63bc638b512d12d56ca511730c285130d34bcc79472aa27e4b4728d338c24cf72ec18e1eca114a22ca38a90c32245587f11324c5389499a35c8512d1ae6783946748b0712ec50d4d4b42848517951c9385da2619d19a969415542154f42c31aa68ab34e57c8b8f721633d61027cc718651c142b197629c7292721eb98898e34fc8589a9ee628c685d8a50e2554c50d233a948d319e2d4548e12f405db1e554bd684c28a12f230c919292fa9e848cbb296585171955d49c99d1625e4d30d733aa089b18a2142525d9de38a5f8458a65345e86b99a16b29e5d9232826385d96a176534a39392461549694b17e35c698b214a2169193e33c2d4f70d32865386ba4e12944c5e83996a51c258a725a27ce313f1162246b92714e34c588b094a5e49e8cd30cd9)
(br 61
(k 9 28 0xc70bb10333c27cc714a3344d88597eb186395609f31c589471ae2f45f82d45524c5589b1de4b85ccc752c154310e349c1544b98616a8789393921e284548cd0ba94a284559ae7d83bc5f88712a4bc8594f27a5d8ada822a42c9472aa5d4428fb05327d2d161272384248970fe2949390f10a5384f8cf0c535c558ef24642c104a19232f65bc9389509e364e322618e5f88198635619e3bc618a557c5596312e2fc6b9132ec35c619290ef48c4f4fb30e44d0f22c54c8b82788f48c4f863a521aec38709c626aa390b0e344c31d4b24e0aa42c9717e176618ef21e4186352330c9194151c5f8a7a8642c4995326e4bcbf8a7ac673cc38c092322640cb093730e50d1709b0c323c8b92f1566b82fcd714c285390678d72a65ec4b94140cc389b1fc48c5d86d2069684598e11735c67a9625e45c859f6116938668c5164d307193e14117a5285e98e2d45897626c418bf25a14a698d919e49c40c968d91426b85d8bd43cf70979a621c3155721e2d42acfb08594a638859ee17a31c9b25a14e34ccd0d32fc334cf0fb35c2ec4f88d0825342c8ab12a2d45c979504e5)
(br 71
(k 8 24 0x27251caa8870a63bc7b89b21e31c5d87289517a5a86694e27243d270c71ca51c878ab14e528459032fc3ecd71862ed0b25a5cca793724e4bca394b1ca48c5290f1561166b857d3f13f55c9694d3ec48c459ee1561565d8d721e4b45fa061032ac364a51f661c458c51ca4b54118448c5f8c311657c51cd729631c22cd31574a452c6397a8982f4bb1f6176698cf0c71a67285da5a15642caaaae16a33445a8e2468783348909e13e5288110e2c48798613e2ec6190f1ca51c6997e23830d391432eca392d04b4fc9787099e34c21d2705e936729c625a31c6753f0bb2f62fabaaaa16d4fc969ae1b23ed8714752c35c136ada5a5d5030a3a06116d594b63442c44c8b1c64dc9198712e52c638bd2ae154baade18e52c81a7218e172628919c633c6b92d39517)
(k 9 27 0x5e8679ae15485834cbd2f25c85e95626c0c72945c9791ae09ab9a8253c6785e98a30840cc52045e4aaaae14a2e448cd710255c450a54b40541269494a0d65594d19e21c368b917a6182f5411361ac9390f0b233c6b8d326a1a44f8899524a86199a0ab17622cc310e53c53ca904a2547283094a2c29a830c4b4aca10650c530c5e9b218e22c40cd30ee17c2587f17e25c295571de2529688199a1422c84199e0a140cd71b21ae4f82845e85d94a2588712e3345c90330d170a90c4a5a42cbb093314134e30a93642a55512928409a5bd735845e50f0fe26a38c970ab0cd186438d91ae43d570c34f455c6b99e17935c4f84d2aa3346189b14a2be9ea067d94a40cbc96f28e4f4878c51c60709c69f96a1ac16a4ad3f29c5492f0ca53c3f89f956116668719de21e234528a90fe334779720a940c9e987252186c08cd0fe55c6c99e12e1645395521e294f70cd4b43642d4e110f2e45083598620427c5d0e131427ccd0449b255c538f729420ca91560d91562848b17a9c82795519a3dc3597f1de164558b94b4c70a398a22c548528971ee534d919e334969ae428b1))))
(br 150
(k 9 33 0xba8cf33a28e52815ea39631022ac4d8e533c6384f8e21ca5b8a90cf25462434d752942dc8baaa25214a2e8812ba3bc9988b1ee29c4d88f1566246793d0a531cbb0ef2b26c85c9470b92dc8553c95829e5c94a2c4498d919eb682bd6d1625682a54104dada34cc494d2bcac8b11422ecd29952f42949a8e52562c4bf042917252505c514327e2b2505c5195645b30aca165049f13d2b2d88aaa365741875d4a55b42c6858b7106634c79a12ee5ac949232364cc9b943282ad8588604ac9332b62594250c1891b13a2e54d0d340c2f2b195516340c8d9c52ee6942292b10aa38ac8a52ec51ca1b122862b6a696b26651c8193d172504ad1562aa2145c8ad3425e4948d913a2cea09433125b458b3a1a15553530c2da7d88b12a2dc538bf1de2e4c085d0e52ba4a4ad0e527cac99d16217656c5c8a315e29cce8b10ba4dca5935252698c30d351c2b52b05aca55b4978b730257c5894735a4d4ca9591a6aa8caa7a25213a5290a16229e7295513e3bc61a9a14a47c438bb9de14a2b5551f629a554af9622aa948949891cabc8aaa5e51c9185284ab3aac93d10b252624a394d30c11250c7d9472b4439230a61a49795936a6744e8b935a534caabab182258928e4f4ae813623d852e54d33ccd16d09fac626c9194b45ca188516328c2948b0a61164f8a595628e958a593327a624fb1414d440cba8b116e26c559331f6678aa96d26a61c9e9471635049f9572de47c7b8c711722c1a6919561a6a588babe29a176a3a062064f858d0333c322a6a66a789492b16d48c8b93328e534c31232f658ccc8e252cc6929302645b12f23642e93d33a246ba98915a51ca688b94b1265bc8f9472ae438a096d29aa19550522064588193e2c440c4599e28e57d2b1551a617651ca526a40c4293319e618998ab08b4a4ca89f18e14a8b8870bb36422e2bcbb24c4a53d2ae2ae6182dc8533cfb5dcd7)
(br 154
(k 9 28 0xea204b527a19a4e88d1621ca28e709392824f4ba912112188ba94a0da1d4b9045947186819330211c24e8e51a62824bcaf35c1522e4d70c314e6793716ab088583133a2945a887172172c0a3e0b1554274bb21e3945791f272ac8409370c333c5d8b51725084f44a8c62a65291f2b229a878baaae2aebf821d39284a590b49c15e53c8b0aa09322c9d0cf2041ae0a8932a443862ab225435c690d7334ab87294a19a2e47293f13f27c528932b246d3305d8c535c4384f8a52e4579420ea1564e8558af0ae18c8582a4dc35c3114a1762ac4d0a92e42da5499e2845dcab92621e5cd430cf13e71863c81ac2ac9f624e56487887a7a18aaa82797e306a189309493f0c2b996f26649cd704f93a2bc9f90f27a40cc3851a725548daae272a08b0a8e618e22ea24638cab92f1554dc2bd6f2164cc554f75644a50f1612aa294e528e2466b894b222ea0b22e45f8bb5651f27a0c327a6b8aaa364dca18aa926062ac97311b67440ce30cd60422cf70d726e948aca161ae8f847d552462068789f27270ada26e50ca396f27a43cab848caf34c998a9a3e3dc2c29191f2fe554878228d714e19a2fa8e2f699a06176858708ab23e5bc5d84f9421cc7b93938d4f0b514e13e4a4fb0af4f4998f719e29e718579862de8791f0d732e3dc8f97f25e2ac9997b0b527cb590f40c43ca917e1ca85a4e3d843d590ce85d2c21ecc7b3e1ae4099514e21eac9392844e4e11912d467861a6e709a114e664a09bd2ba654c89a906a124e2871272584b594f26e0e2acaaa2b22845a8e10c2c28948e318a9385a9271624a4a519a2a630c7d93719e6044dd0f1160ac97671a461c67b871a8e29a2aca08d352c4e51b2bc3eca9a7a18e38c9c8fb21e4cc7b8bf2362ac5d8d747cb7)
(br 158
(k 9 27 0xd70bd1a47d835cc517a618bb29e186b68a30692a44a94715a0d7314be89530a668b14acad504a98569ca2a66b8a98f617453d470ba9629187d94124e54c7518521c538cf0cf16d16b2ac4e9633149b94730c2b42e4310c26c45593938454a269f9563ec9195d26e54ca397714e58c3955b05153c4e4e10e1554214629525e8578a78ea35c618c299a1aeaa8810ba2683d0891ca1632f4678d7352394850b724cde85d0ca5b4408e119a35233461aaa3482f4568cf2bc668a716251c224c89953845484585d97a51c67c9d0c229c691024a856cc316e334548ad18719a42887162254a786199e186a3858a4615210a5e89d17e2bc5d86792a48c6936455438495172394c2a66c7854857ade5748993316f2f44986542f49321651cde99b63cb48b930ca194208142c678b597219e4388995e2a66b8bf0cf2ec19e53a8e163384ea97515b1465c8b18ba2c6409a505897289850a4e0e22056d042aea4e8578b91a430eba98328217512cd717625687849aaa5859530c4cc284c32ba6844995312b2dab59410612e47b84a9c229c21529272558b592919e29d4f55c33c49c66841b2a5b871ad6102558669760ab31cad0e516e5c8b68ba15515a858ba9f6708b19264e44e5471414cc4a4d747c1ae30c9394d1f629c214815d44a8a19261742a4498ab48c44c43d535b414e2a4cf2462ac5d94d53c1f6ba8b924634c638ab18615a2e92b2722a4a69c228e204708b11865845699a1c214b21d4711324d5512b16d11e1d49b8bf2c66190f30635c538b5a8e147685790ab2beae8a69f64cc152a3a9e554a9860cc30c351c408e111a2c45593327253d1331503)
(br 170
(br 112
(k 8 38 0x810c504b2d4c30b61cc3587b18e3a8a083a2ea40ca5953282498b70c527cce857a562525e48306126c6a5390c51048506110e1a8d70898fb214a50d72544e4bf12917e254691a60c24a421462b3a5e8ba87b894b8a22c2142e8756745f8430591262f45aa72204610a534c2045128c214204c312a2fc6985d16e47ccd1d90445886286b8b10755d49494135a654be82d04a1542c8453021342d4816a42057907b1042d4690a40948d2e281d30240c214c517e134ce96a10a5292b02252c2049517a16a20b2210b17a428952a4204c889205a8b2428a95341026192923e2dc28cbf1c62bc5e8412b41c60512bca388b30c30c4713608527c8996e2062d8811ee0f45298a15e22cc717529c534ca84d33a20c528a307a588618618e32bcad0579ae42c5392a0af31c7d99a126092529a622622e639522fc89)
(br 137
(k 9 26 0x2a42f4a10f71166394a1cc4390f2b257cd90b55cc20ca99b32da5ccafa9e0a522cd32ae16a588958c727c184a594f31e20c69a6633414a5d8504d93025b86293e21c699de10625c878d32be52cb993719a55c95ad60b75acaf0d916e116b088709f57c9c9572fc3dd0308588596e34ca78a94fcb5937272564998bb38c282c082b54126e4596b16207f1ca2b4ad95d29e40d750ef22ca51375842d65f8bb4ac2f4850a54a4a685a99a29eac85ba66a38958af99d2062bc8b0b74ccd70a50af17a5094315217a5b8810fe16ec081b9120148f66acc19a62ecb11290bd31d0b069a8e56d030c527c25c638c094126c8189f38c2bc5e8a515a3348187b1620ee5d8bf2be51c4396a18a604ef07298e38d5705b8a54a4a996b28e24c428812d22c40e2ba889504a69951735845b59d19a40c6145c6046045ba7e5d4719290a52c46695317e43c2ec60ce31a64a4a995e1a6818a30a522c1842f9531ae40c698453142b21a6999950c52dc3182d2f245ca10a1204948b12da1a41c4cd5a42ec528cd0a12bcad1031a65d4578a32f42525bd832b251cb58c1aa643c43842b3a28c5f95f1832f4589b21361de6390f0864ac1b25b97618a4596d15a1b266862a061362bc7b10328cb50d32524e4ad93326e55c879432de2fc5bce346cc3)
(k 9 26 0xa9847c5da161167d87108b394958439461de8d8638bb09e1ec1c89514e5b88f91b1163649c8a72c446c28cfb2bccd12f16e7182188b0c72bd0314228e3ecbd12628e1b2458e316e1ccb78ef16a2b41f69f8e32ec564a314743c25d3306c8aa4e412c8b19a27eb992933a10c568b511240cc70d96acab831c5d9423355910a50c949532d65dc4996f13f154d91335cc3643650b57c27d871c63bc4393926e2a9432ee4a4958fb2be2ec3daae2be5187784b8ef4fc958cd25257c8b0fb43c56d0358c08524cfb1de1c65b9290a12f28195e252334818af16e42ca38e346cc30859de1deac8c72fc5ecf704e52914142cad9331173bc0f4398af2f2124128b08aa2f2ba8ad9791025282ed611b485ab214a4e4cd30c334b686d0a1564bc96213f2945794b2be5dc9492f2824dca393908a6742c96e2a44a8e50cd8b72bca696d2964fca095930240c6c9471ee4cca195f216a79a612625657c4e50f30c2826ca7e27c9794b0d92a64fc978b73ec14650cd92142726194219f4bcb695e15e1f6ada2e0d934c5797b29627d4f15f14360d5711729a818a58bb47c22cf715b3024fca592b51c2eca394b1631848b89f20656c958fb4ccd7)))
(br 74
(k 0 0 0x0)
(br 174
(k 9 27 0x181048c612ec859811c23654123e2ae6248f9532f2bb9592c653c22c2942acd72da47c5e99d0ef58c6ca8229ca78b18a09ae384bb9594bc48c7d8a728e4faea30a47d2911f52c2b47ba6e2ec6995f11331c5b91b1f6286b68890638d335d7514e528cf1c2116284538fb19e468a0aae47c294bd0ad675390d31ee51c1a84927258c8d94f14e2f470a661430d34e4a51396742294126e4ccc30fb18e30cc388b23e4dc9c92f25234c4499a14b16d23ea08a125e43cc69592524dcc0b62674c4b2a1432ae17d51cbba72654a51634bcc48a1ada1b26693729eb089ca9a16d07f29466a720aa5097915220455cb91a1384948f70d92742746c9291122dc50a9a16144cca8e128213eba94f2524e46686a0e12fc5b8891422ac38cab8a130c384cd1574a4b691f1a16946c95a5a89c840d171426b95913e28e5c96113909e34c7b88e1ab364708bd13a5f851047186878a915952c26ce30559725049c9761c244cd08c7ac651c50d23185504878c2a522c69b8d495930a64444ca11c2585390d752ca3191112112529021ae2c22246529a236508a19861764a4a59472862947b86c93a46c498b0b02c18ba94e0da234b90b9504184bd0d71022f51f173384b70d70ada82654c89432b2a68a094a25ea396d19a286b08919c22c244d4b14d2fe44c5ac6792f58ca391f4cc5a52909f4dc1b25296d282534369590c2104234a69851ae4a4a116a2f42a9570a53848f9614e47b0c30cd53cd082954f2fe6a4cab62246b692928214258cc29475645b4d909f5d456466a7214d40c5e8458c327c508a0972246ab861a1e2b2a38abaf2334334d944c6151f1750c358c4e8d30a11848b88b1a140c66899a3e364d71c4c5)
(k 9 23 0x1ae5647d8c298e2f419a1ae4aca09431f62dccf216c288910331c2bd2903099a6c8bd21406bac644d850af4ac8521e2ec5e8b131aca96d023ccf18e6689b11227416e4495e2ac54866962284a38639c236a5c85c8c724c5b4668b92863844e8b144c162c097a1262265b8b113a224c592b146204252899425b43d88f1632665db2a5a89f8af85b96724cb987d87627e7091715f5bcad870a8612b4fd6d1435d4b516d082154478b71c21265c8bd0e2215411ae43cc68b68754e4a395930c10f605c52e485604e686116a49c35d03302e290324e564b48b93346b57358449d3f296ac8aca5e43c2dcd71612d4364cd252205951670d950cb590f2e62c89393f1162b2a386113f45c5ab4a31a56cb58c0a8689838aa1b224cca395953c24ce2899b1a7094107d8448b09b26685b972e282e8a96942e4930ab49c4a4ad9692666b81d4b91522142110205927cad94315b35ce10b72824cd8d0931612d24a49994f5cc818816d42ec99899ae619a3a98756456c99861ad642c97a56ce897aea28610aa38858bf92b33c6b86ba8e2c5331810556452909f1ae564cc96128e0594cd812dc2dd870d70d75cc999572861725d849a566646ca82c2836458947334234154a11b22f5594e41ae43c5c91e1722c8a18d91c463ca309494695895ab240c33c58a722f56d314504998999471026b89f0d71721025896e42c938851ee3342bca099e2822167d95f55c5a8c70b110e16e2b4589725e8578d319a272ab95917ab685c85096e5ac579570caad693842d2708b8b72144e97228c2e47b8cf1a62ec4e88d4cc2e8450a204a588815642146b88724c4fc42c6ba664ac9c94744c564b589c8f61c45eada116184a7857a2e3eccd314e5))))))))
(br 148
(br 112
(br 166
(k 8 30 0x13324e3dca99430ba33c578644811424f5631a63ec20c34a361a6959390590ba6b86299a093214ad08d96a548b10ca90a2c48d06290a5b49e8931622b44697a2262f4ab9851262bc6145cc8110ab385a9ee334468ad1624f4550bc90a3082f5330595ccabaaa0aa0b28d8fb0926341683d09a2344e927113594548aa95a184890cd0b72ca6192b1f610a678d327235c650a1102224c08f727a3346387b16e5fcaa89f28e35d350bd1a558c958c719a34c30aa3b1a5746b9555244e5450618b130654ca395b3ec35d33095ace2dccf13344c548cd1130c34ccef18f4bc1a4bd0bd3dc1368998e1f6a78628a3a2631c8b43c334284811122a449883061a56558499a6126518678ba23c38cad0f75550b)
(k 9 39 0x2946688d1a633c5f8c30c22c44e842a561645e8a105273420c450b1194224428ea1792143514551c2aaa2851a5658d891450bf1744e89f2f2a48215336a444c44c85246624538bf23633c28c6689d30d0f15509313620c8d8af14644c4acf73326a4850cf38c538bf282544b5075063b8a33c7190a628525c5392604678cd2a22aab497965416ece899a2648cd705a5c5061af29d9992a2428b516962591063a8ac287b90b16a1866b8af0bd3ec7195a0ad28a33419a2b4c8b8a44c5591b1463ec7196a314714a5214664309450da0d4328a52f2ce89d0c315534c6386d0c21944e8cf224c483dc8798e38c558d313a186569c919e408bf16235d6509d0e31425a8bd30a2946688d152ae815a34cd69952fa2359d0ca4492328e1451746292630c5e8312920943689d2ca5745a80b2aa95a334678d318e314a290211422c468ad13a46c5791f6243482106ab684487d8e31620aa618cd18e3125a8d318a4cc634bd0b5164504a890a0ad2255d2d2aa8ae9412a42145b8bd5146446912421ebc8c512609419a4495a0d4548a2ad2504c286923e2bc5e9c935264458b620b22aa1a622d130ab3dca11a90ab2848515a1ee5788b8ab1f65a48f8694bc1863a88508a3ec919461445f8cd1232c41d4208bd1065f45888d16e1943694510a30858a8e14ab6a7223e2ca29c48cc31f6629b116524e568490538ea7b893a8a15a3293b2925053d0b59164cc2c45a4ae8a7ace508b38f71a6aa86396a14a5f8cd2da9c8628922049b9b115227535))
(br 102
(k 9 34 0x4d90a2ac418b50a56443f8bb29214a8f8591ae53416c638bb05a98e28d1f05da5a8b93309f176618d72b4678690b723420c35cad27442c08e5f99e1162acb708348c17e8598e5540b25595a1ee33c5b8a715643ca388d5e429c5b9de18e2fd130a32bc4785188f15a33cd70a28852aa46d2d1132bc594cf25635c9b00e93614e528971561645a8470a72fc11c9d0c72b44787795e2dcc3155063123164bc95e4b416c3511e25a42cbf28e2fa58ca383d14a2fc4e88d1021b49785311e2bcb70af35cd326413e42957276628410348b51ec2983496e3bca68cf256264268850bb24e2348f89f106176679530f75fc9192b1453bc1ed5742c3bcaf0c713933c3155d0a519e5f92b176518538b19462ec2746925646c2ed3b1ee99848d1726622cd701de2d9323d8572361fc4286311642c28cb72562ec265450bb4cc4accf059234368c529269831caf12b22c554919472562fcd31de55c6b8bb22e898578428b71552bc2d45531c5f8b694d3bc58c24e6394a51c4f8ef10a2c65d94d4b45ac5a8af33c1a54909910a4e85a8a68d3272578b714a204c50134471de25a4788317ead83587a17f0a25349ea5a2a8b52b4c322426a5d87b1362266b84c9de4b49989c8d728c0c65789934c14e23caf2863141a9391022b4c328a58852b3a9d8ada465344389726650c568528af29c30c3f2921dec38aa831d5556ca690a1de2988d04498e5b88597e13e97851a3e1fc594bb0852744ed2b09da167b82dcef46c30c9da262864b4544aa96d1ee58c85932274ca947173236958bb292234d3056a5a4d44d04f93921eb296d2aa55c5f93b2921fc5da8a25a47c5d95618e5b4a48a31565a9a218a1042bc858b229cc4949077aaa5888514d10a2342893626614e459ee16211a5b90211e61830d4d2745f8aa8b10b13bcad0a50a72145687526442c31c8510227428cef226234a28bb34426cb514508516e2bc539392d44c88d33cd9)
(br 82
(br 200
(k 9 32 0x6289697e3ec9985449fa5a2d427c4293ab391713950c4ecbb12743c17e9d8fb47c38c638d758c3448707baca42c3dd2711a3ec62a9e0d92ae2fc2fcbb4b4468350ba4e44e8b52c4544c2b1a18695ae64b428d3914e58c4588d1a53ec2bd5310e45c3dd4f14f13ac2822962186a8a6a53c4685d2be5aca993f2a26944093b21e624959a22aee2830c588a722e54d572b65459509c8692167145da5a3ecb195130a57ca996b29e2348b8b1094224ad9a906a5444085d04a53c9c95a0892b4388aa6344e4b51993141ae9a93f1f61fc4d4a30992744fd992a6544d28b521e675655b44ec35d6525a58c1469195a26a34858d2d5b46c8a90d72c4224851427158100c61547107a59c6c98d16a9c89c9322a43488106a6245695332ab693329e6d4c29da2da56ce28ad10a634b282a88531aa7afa055d6559cc799d3aa5ed3b36e66c9986ba86664de9a531a2d4629b538a57ca997d5e45452f22618e0c343c43cfb4ec4d8b1a661867788b12b3dc4cd4f28618a22ce30c345c53cd312f4b41862d4718fb4eca894f2a65bc3ed331a68584ecb51512d64c85aa9e2728b8389da5e454cf70a8a76458d3051a66cd95f0f712f4ccaba861514ed9544d55)
(br 88
(k 6 13 0x34d9d2ec5d14e2d418c4598631435d1f04fa5a22cad0bb116554d49b223e1a8a2b620c29c85d8c31f62344488b16a1164f82e9de204a1)
(br 46
(k 9 25 0x2fc61c4e5653dc31c0d2459761c4b388b2ec4d94110e38c4288f18423c6393213211621e4cb3a10e8b96e089674c486709925c5497e1ee9985d9f6a283453b10ec18a093b0995e442933302674a894618e38c858871de13c4f8545892fa3ecb29a53443dd4f12d4cc458518f717e284bb1529a8a28bf2d4226a298317e628c08508e308b22e6745a8a12ec9f85faa2117264d31135e42350b24e27e7da8a5f4c18a36d42ca22d2d1a25044298d179694da8b52263a88596315304b2fcbc94115249c4f97f0c722c9986996e06e5d88b90b1164cc61514688698d724e7d86396a2cac18a318ae286b8a10925682dc9395325abc92b21e3642255123e2bc5e8a2b4a3148b8050ea4e4688ad4bc24c718872722b4419570893dca995111647c8792b23618e578579a23141a2a08ef2fc2a68b9332f2344a88352ca4b43091b34c4cc9590f35c34cb197b1a24dccf8b526643c9d91b18e7d8858f72663443ed0f16746c2bc8513622c5a9460e2184348639322bc5f8579a635c6283885088b184bb1532a4184578e31062b44f8a90c722c184bb18a44846c890991c4a344d55)
(br 18
(k 9 36 0x28c35c2ecc724c6186712d12d35c9d97e24c1f98e22e8f8b70a32bc1d4fb2242643d09a0c224c5784d1ac2a8b513a1ae51418c7b25c3f85791a1a61cc618b513a228618a326c28cc51061862764c8b726645c6294f3bc0e2448bf11a2d49f17a36424c4fc8d84ca4e5f99d00a0f4469521262241c4a283d0c22acce9392fc42c7f0aa2345b94f34421e4987f23e38c468b715e2645583b07a21e7789d0ea3144f8bd1b22d41c4a921c28c13e3891f0d74ecbf18e2d46287f1a22342a8bd1b21a85a8711a25082245517e568688c315e1fc28cb71da544348d91522f4508519a653c7794521415a27cd2a164ac7d94f13a34cbe9390d335c5791f21e2f293871aa22aa5a8115391da62a5e10b1762fcaf8c318a49c670631b2a883893e0e2264ad15246c5449d9450d146c629de1da5e83484c9421c4d3024cef574ce8351b24e8d28509653625045692713a4c95e1de0ce50cc703398e698a913e2f2688bd21513031c698e20e43a90a1ec4989b0931361ec5697e0f4228ab0418752fcce9790960f44289b14238c1d41684b22420cb715a1ac990698ab1c4568aa1122dc8f8d210a6c815e318e26b81c4bf2a41465f8e31ae17e2246b8c613c43897136364698b718426c264a1082154548ad09a5e818c711da2bc5e84514220c5498915a5d8214c72d4f7)
(br 188
(k 0 0 0x0)
(br 76
(k 0 0 0x0)
(br 216
(k 0 0 0x0)
(br 32
(k 9 29 0x31c9691215d614a894536a6347116e16d1f6388aa23e6b8248fb2a497896841a3e5143084d1a228c5b8bd02a9862768d8d321621ea28698c70fe53ca2a2623644c96952388225c11a21843d55416c7d8d318e27cd48c30c20e24d8d111a1fc458a707a194351b231c6128c698bb0c6448450324dca884490e134224a704d26c418651452340c72bc891fc30c35c4f97621c234c709a1a45b51f0c33440b4aa9352bc6a4c508d13631443a8a12628c578fe18e514899a611a2bd7d16d1a22a8e20c20e26386b9a61a27b9331f629c62b0a1123dc518d325a6346188730a4588982a8e250c638bf2ba514b702dd131ee349b29c83d8b195e11445850d131ee2ac6726e2aa6a49a97724e1ee189455944684590e508bd95d1132f61fc574a311363c574c714f3453926a4b417e9ca4e2262bc2ac8712e22c4e47f0a10f44e52715d23434b0a25e5e81c461aaa1a8aa9523659904d8e215515429cf722430c1930a344154870638e22dc970bb2fc2ec6508928c614aaaca30a2bac4b1a0aa18c6884910e1e8b691a364ad0b715e38a31cc2a8a28c9393b139634718968bd16e5695103d2fa1a4968fb0965dcb19862aa2aa7b8af2a2226618aa9f621d651da42859c9794f25a9c821d4f12f34c469a52bc628bd097a8a21c5e9271065448508b1765444b88317a3ed3b02d8872845b9a20c517622c891a65182d87b30c19408963d3931c418a118a45c50cb712d27c6188b35c3dc9da6e11215e9c90b18625c4e4a326e2dc3297e075284328a311a314618bf0d421450c9398912621c4694516e50849282116628a31da544328bf44c2bc45897085092638bd0c66146c8d10321944695a0851763148917e66434952ce89a945126664da9a518a08510e3ec3129d9464489d95ace9c53520d4c28d90ca0c7514a10a91a581)
(k 7 19 0x1953926a2343a95518a0741a9a913a1542aadaa287527ec48a7b522aa9683113a096aaac49a92a2c2896a5e18d624c792727ecc8aaa6a23461106134498519a2176188850a330c215131451fc4b4550b6a5a57a723880c61aca1184390852aa2341e8ed2b42aa9c8d20612765155513a2342a8650621245192d2da594c0939145624d914522e4d4a9)))))))))
(br 162
(k 9 29 0x339a633c5b8a92160d34e4458891024ec858831644b8c749c5f90f0f70990f71c44495126c2f443943604544ef01048d0b25e9a61ee2f84d8b709b2ec5f88f18a3442c9b216e13221c3d89f1a65a49b18a5081426385526c284c517ebc86c85b9364ac22cbb0d32fc778a910b31c635a10bb5e53d0c508516e6984d9ee0b2328588d919c2ac4592621620d87099544204d16742fd570f74ec0b722cc52ae45c308450a11547b8ab0d92fc364b10bf16e264d31da1426884990f10e27c5588532a5a8e68982248714236444caa96e43c2144489923c5b4cf14e1764fc7d9630fb13e44d0b24e57c8792e13ea485897e2041b2588c511648c4290f1cc2ec6994725642cab92d2c64fc6789f14e2fc9390f1ac0a142ca9aca2be9185da5a4ecab92713943ca4a7a0b71ac4f93531c179284b12d4c307d8da1ec769171160e217e2dc388491625342c53b224c50c5134284350b118459d350b11142c46512f18e968388652ce34c678b725a45c5888997e548508ba5d8fb0fe26c458971da33c358c313e31c558b98b72a41746509203238854aae0ba9d8bf204226548a126416c194bb1a64b4408a90aa9e8558b119e7b833c588d31862ac5fb12a48114a10a91c46289f1866c84ccb11ee49c4492327a22e898650bb3142928b9a61c43649b13e13e4b85598e1424c8a9234d7)
(br 182
(k 9 26 0x224af1262f46b8555132764fc939b51566146b93d764ce83682ca9a6298d2ba4b4112628af1da6140c8350c23445e8990ed2d42d4454e40af4e4c513a2044c8e227644c968611b23449383529a11458b8a13213aa6853cc51762d5390416040955d2920870b468a5a42c534ab16224d350d913b2742fcb52922ca968208da0e25e84492635cc302ca6a6a4a48c71762acaa84d4990ce1362e9122045494d1391121325f8491022a46054d2925a85e89396a31c469ee08d4e430c991c45a913342674e494909223c7b8250e21e9812d22a4c68411551749688d2bc1b49699530a2653d0b509a93a34c438b22ec368a68ca29c2488f17a2a4389490823149c88a3482f55515e614389c536a4b4938d718f2d643c6b86d1ee5f4498af2266344e9555944682fc7118615e208891a22d5356241c43f8d11322044b89d17e2d4194d90bf2bc558d72b41f65a92d23e10e6785b15e34c6380d2a69123b444d8123e1b4ae98a1627b8710c708918e6195a1626c8579a20e22bc6197a0b52c47793b1a635c689131123143dc7127416230cb495d0da204878971f626c5d98a2749d92d1b22f456a7a23455)
(k 9 27 0xc32c46b9412d25f4e295d1a22344e93d1423144cc6b85896a4dc978af0c510e8b91b0c34b47b895a6aa682bd3d16e428588870ed35cad09f0d74d47b93d1351675350f0874b42bca4a5e2b527049a6622c768b514d2bc555412764f4ae95115527a56853493614688aa9b215d4ed8944c18a6198505895e5353525a5744c8ad10a26a7b89d94629a32256aca18a5f83eca6a1e29a2a98d2ba4b42c52330a3dc8b8a6aca2fc4e8ad1326b82d44298528628c5e9a51520b74ccab9172be3b4498a32562bca9b2210acea9a3226145e97d33a169a936a112b298913289b022d225a0a944c5aaaaa695d1696749a8b497e0e258db10713dc574d8a7635cd08890c315744c084d72fe4ac9a8a11b261c59d6523e6f49d8bf0d7554999672aa22c5398a2347691f2562fc59d3527629a50855c7697e4c850ab6614555655a4554535b13dd91040b62554c695d17ea489382144c8b22761da899271c50f0993dc30d2d13535cc684c9b217ea48b29352853d0851023b4538bb33a2d4a48cf27630c3a88d17e3644c8922aa0e22aab493b15248c7688d3146b9352ba16921446889674c6949142208ae88526655c6645a9412664fc5555d23eec843c89a7a53cb991f16ad88d89da14253d2d089b8a2e84294125a5759d0f74d458c3dd4f2ca4fc1d53d2822c6be85535c5942ae9e89f1326351315313d2dc53cfb0751843bc4b5546344291334c44c9eb0a226574d91851ae46854d552be5a8a79da18653d2d26a9c89a8fb1022f4428cf32a264318f722615e7789d2fe2cad88aea7a322af92d09f6344682e93542d3b1912ae27255c1d487a9e654b589d1ae4d53d14f634644b510f54c3dd9d13d504214ed49c215496a444c7b8322bf8a194732ab493744cc2a9a30aa084caba33a2d4aea7630aa48b2935135674bf60469))))))
(br 156
(br 137
(k 9 32 0x618314bb15e2f5172b661c3148d13353c588bf28228a688aa82ec61ae640d332ae1554dc9394d19ab28c1ab62669d8458c3284a996528a704c52822d43f8518e115e2544f98d2ca718ad19a142488d11321321c25a962ce842862aaa26c5688d1322d4d48892ea2b2588cd64426ec1ada2e84f9591622645bc9995656c5f8d719a5b4e50bd1462ac384ba8e54bd5d0668baa882ec58a8a56c9d951306554d9034cbb11e2c457a2e2ac21ce313325e4d89f24e3849d871ada56c5f8959272666185592f28aa98116a29432ae53cadb3a60c9d9592a6114a098a25e315910e32665158515d1a6504a996d366564708b154438c9d95d29e0d317e3089916a97869a661866389b92b1c24ec9793e1c634d1b554a51331332ac95835ca528a34c872c65342997d13b3449b852a4e7b8b6849d7b18e62c518bb1564acae9335653d0f72662366193d13b15b3147093d4ac4ac4ed335442a2619875642ec99a5e25e718ad9330b5314c715911b244c296514a688c1872a668b89da8625628a314a696563cbe9c52b2276778e318e4f56d24c5146c92f32250cb0866aaa15b4bc66aba2ba46ca69c22a6ac93722e2c61a697a66544514998d35944bc99a7a2a656c8b89b17624cc32dc21c2dcd30be5bc9f90f15d2fc5789f16d162384508b753410e698e32a69b85794311e24c9d8bf45c23640d6d30c2eca69de2c26b85d8d34bc9ea8e17a2ba7195116e28a778cd030ca3574a199b2b22aeb798a2968b823c770c25d855c28d655bc5bcef19a35c7f08b1453bcd90c31a6588314c709f38cb51451b25445a8bb2fa5b4b29a208b13b28c628459762d42a86710e5455d1ae2c4314c343c23c4f88b88f13e184bd08f63c5887196a3346b9ca1a22d4a0a5e0d918e5e8b70b73dc718cd1ae2acc18e125e3bd3d0698c71321cc879515946c8ef1ee344a08e32bd23)
(br 147
(br 118
(k 8 32 0x15e51848946224a895318e564a55949788d15a1a4be93d0594a5132ceb7a1464a8710618d21532144a92f16512a4cc9591f0ea9e8fb0aa48b520714f4c512f5145882a6b292d28a28ce313d30cb70850872944a95f3522c4a28c56d419d5942a8b12be2543f94525e8197e27a7b8595231ee4f44f8ab17e33a628b108a514389ae175071564a51b266c589573aa2649e94f38a6d4af9692a65f4314696442b2629753224ac9695327646c559b51a2514cf042b225649ea9a0cf244518990d25144a8c54d41c6b28588a530c6397d2a2514b50691b22c54907194a2bca289b1f64f45a8d913e2c4688629ae57c5f8458519220892d4ad17a17e23c228bd1064dcaf9590a31c4a5091112589862067b85185f96a30c579590b2ace9a89b1ae0b523cc533d6d)
(br 154
(k 8 17 0x264d13448f97e282639231f64cc698344a3266618294f71c64cc678e1544394b12b230c35d5126633c50b4a1a4a28e11a65b8af946384cbb7633c5b8e515e0dc2fc4d1626283883893f314678f71a62c4cd0e114a5a8c38fb0d34cc2dd5113335c224c51ee2369f8d153455a5e7d863a064ac4189f24646ca5123276cb8b504d3bc13e3eca51de524488830c529cc30c329e9f8cb93333c2a2678f73458f02695e2846891f2062fc5a86899e2c438c69a9e32e1c6268d10d3544c291f3ec87)
(k 9 39 0x19b5148187b2b657c60d8728638cab91f4f421cab1034bc2c4a1916186ce861a7653d592a619a64408530c5898aac862b62184a4a9a162328d289b27e2346c85d13e2c44587129e0549d99d2c26d4138ea18a10328ac38629c6134b193329e18c6992b56440d2f27654c4b12a264585410638723644589f1a618c4788d19a174448a31322c4568953ec5bca88872d42de18ab08f729e25458ab22d4c195123e644a493d12254d751592822d4a2ada040d871ee2fc639b535234ccd91e11e7d94133a2ce9d93f2daac94d2922d4af9535940cf595596b4244518a29862fc5799112a5b4d10c727a27a298e12ea2bcd194f1621a6a68870cf22c22855a825b429d651f6c289e85f92a968a083ec38caf284a288d1a627c2bcc712a505591ae2fc46ccd2da728514ab17e31c618b114617730c71a5a2764b4870c334c17e6193e1455855f0718f74ed9117520638c7da5e055aa64bd4536a6457d17529ec294a1a628a428af1614bc30ab2a9a22c11669a8628c5351b15326628cac8af63c314c31453648f8978cd236968968c2ab2c88968e33ec5155f0fb1a5356ad96308f5dc8f89699e22c5dd4316557c9fa7a5b85bd610fb6149999913363cb19672a655ca48acaa2292292af89930a5cca195326658cabafa18e2f4699ca28a65cad8ad1c63dcba89112ab68a28e50c55bc718f714e21c2f93b2be1fc578538c743d651591ee6886c8a71ee5446b9671f6c48538d10c33edad1852ca50c619612da2bc5184392f2c22bce32a2644a50e52ea5a8b098528659d410f718638c23d6f27a3bc6b8baa5e2ca9d89eabe5041f6b3aae1de55d43068b5aa48e54b523)))
(br 139
(k 9 24 0x11f0e551caf156574a28ed2ca4cc7189190325e664ba933165394394c71a20d6a58a1a9e4fc8d8af0fb0c54dca792b09550c1fd3332260c5b85d8e33941c697ace2ca58899aaa4fcd30d34b4a5063a06254568b116e21c9591b122364a397e0c54eccf0af3bc564564b10a71626c8ab08f38c2bd3b2ba0b123d4518e18a4f8589de11e998a499e1a633c6c9452fcc32bc968a39da54ca794314734cb793f29631c5f94d2aa2769789696e33c2c676a562c6245330c7ade4cc2c54928e594919035142344c8c51da2dc5592347c0b1364979761fc3149f12f5143148b13647c558a292d40c3949d9032869989190a23e26c4c9471a627cbf0af0fb34c2789913e22c5588d2444cc8f89da5e6385d986529ae34c458b72ae47c4789f15a4ec629c62d47d84ece331c6b89b9634cc8d8ef0e32666188f95e2fc1745f96533c17e9b91b51ce10af186574a18619b259ca591b29a53c5d891a9255c9d92f0bb4ac364b2a5a352684614b292a5243f9532ba25a52ca99ae292a194551c214524af1224b49193619e559550d329246c9d8ef2ae3653303ed632ae2bd2308b3949f94b2aa33c709431634cc5f92b47ccd)
(br 135
(k 8 31 0x5d92f1de18c2943152f574a6a7620cc58679c21c24bd0328e2dc15e7d8b71ee6689b1861da4fcad8af0cf35c668f70ed4f49783bc6baa23142fd2f19a0e27b8aaaf65a48fa769586893b14d4bd4b0f720651d4f0cd10326a9d94f13b5447b8c360c27a6194d2ba5dcc29651ee53c4acd154c16a334bb12b27ab690329e60c5b94750c25e7b827ced61ca794b12f3ec5b96528ea28618fb14a2dca1a6e0e1544618978f7294669454cc3dc6b8af1864bc4a93d3161545398516a1a45b851ab2334a28519673361d4bd88b11e1eda50412c49a89f31e1ae638c53b4dd95916e29c6887b99a4cc618b52ec1262f45389916e7b8d119a2bcac8b521c19c4589b3bc4d4528b528a708a88671c2614768b51a24ec1c49d98e5150348c30c528629da146aa98b0bf15e7093729a29c778b70a12da4d87694753c3349a8e116254c5b94b3ed1b)
(br 141
(k 8 26 0x8183887198a2fc59c719869d838922186af8aa59ca69531864fca48d12d22d49995629c15e9d9492a64dccf0913ec0ed33c7d8f72bc5389113b19e5f8d21c627654cc350c5449d8f717a23c9f8e318c31450d3b53c3f833d6d30a2948d0618cf17eb18ab26c3eca796e1264d4ef135067a8e5d95317e26c2ec6c9ee2a65591f0ab14a9d89d9de2da9189f88f18a2fc4d88b16e618778c319e578678af0d93ec2ed2311e47c5f94711f294a333451c28c578cf5b45347f14d5a4998bf13669862899861d3b574b28a527ec79d13762ca4392b2b650c61d6323e6d458cbb8c31a6ce86685296ac282f55d62c7d8678c31a62fcae861a7626ac396331a544d2ada18a0695848723e244dd9d91a62f4a887baee4ecb1a8228e9b85887d90a3bc558678b2142a595109328e5b44798a4cc7b8cd1a610a5b935132a687b8a4962254a58cd53ce1)
(br 166
(k 0 0 0x0)
(br 145
(k 9 30 0x8513728a214439422acb688909b1a6314ba9622b44c8b0b5a2d49a9910ef06508f26456875065314a89494f5970ef1f6b18ac96526a265670bb27c2844795e16d10a51559344c309a18c2dc18c428b5186af88185d9ee52c1a8d32f434c4714618e2dc818c326430c8f0ada8a584ab9431624d4e315959c57cfb1631d4584c795b25e55847a5a1565791f294c185196713630c63ca72662c46c85598a1a23a8b515f4dc18c2ed5f58c3647b93216e5649ba860458e25595f16a8f87b89f16e30c4c8b11b22d4870c30c547ca381c49511a2944d8b51122dcaf85bac630c319491225d8529b215e58896932176525451594bc564b1a667d86287ba5a364ef33414a52c55ada55cb098b5044d8e24bc4f8690979761266291234c184d9057aee4c85d95a284524b114b2dc66853099183505630d2b06998b68ab0e2314c59330c62dc3f89f3ec34c4f855a5ea28479861433b4968478d326a3b46295713e618ba833ada7d8b68fb28a1a4669611455f35c2bc9e87788f30c284c70910c35d4bd15a19a2f4d88d71a6c294109aaee634a88ab16e264b6850a8aae8850e32d417a508b116a2b4b188513435c2c98b2c621430a2ca8a574c5135312544ab8508fe6a4af8af23e162b694a0a718e30c6988b28423d1f28211e38cfb564e10d116315123cc315d334a188189f3ec2b2628e51062844f85593225a4d4af0af34419cfb2961462bccd16d156568478b6a3e5d81c499946618b531c3143dca18b129259cbb15e52cbd8630a523e9a90e0f72ce574b291e52cd89631f66bc278af1ca286968a88ed4d429450ced47c2bc6193225a4f93309f334d70c33bc5ec1dcc71b22444ccef17b30c5a8e538d3b)
(k 8 29 0x15e628a309f21c7b8991a22f4e302d98a5d9330e315ea892b0ae8fb3149a8b54bc18e7bb1e0c515e9daee09794b2948198e2f48d0a3206a384d53b2ca6782eccf0c715933d3b09f29433d830bb51ccd02ed593ec5a99b0ce5bc818f70338e65249e8ed25e2d41cccf31d5f1850bb19a33d3529615eb190326638c910711da0d11c4cd2fc294a08729c64fc818a750c334c197725628ca189334a5b45f95f1fc33c2de7d95e5b9332ca57cba8af25a4f4428cd15a284ab29660ca187b19e15d2ec8b13e19e818b12c6206a7845a8e19a51c990a33b43f8b735c2d43142695e27c5594f2662b4478a5035a0622ca094b276638af83da7616e7d8ad55425e57d5516e5e826a5618e6b87d99a2fce1))))))))
(br 137
(k 0 0 0x0)
(br 154
(br 147
(br 114
(k 7 22 0x1ec3352331220c589511233dc8f8cf0f716a958639160af33cac94116a4fc4fc991f62945ca06085ad6504cf27e1c45b92310b31ca8aa60c394133d975242ad1b0c540c8b2ce21c3495725a47ca485d3062a29d84329646c638b50d720c3d97e0f633c5385093231c5b8b0a6615ea49a61f632e4385d0e2624318a528253c539490a531c4c84c99e4cce3)
(k 9 36 0x1652a2334c31624bc6894b2662065590b0c506733c628b52be5aca10d213c4f8bf0ee10e4f4a08bf16a224af1325444b986146c58f70c36745cd330c513d1da159284c316a18aad9412661722d99e1b13144393b2fc62d9d40c4cc5650312269c7095f0c621cc48b5282264c584f9ee52861933276858508c33441422fd6b0af314ce88714619e318a525a3dc999491a225a859a69586984f56b14e2645a84d33c9f8d114674c5499d20c30cc706197314a2c46293d2162a43485b0ee21c3f8970c328c33ca093d1ee42c5456b1a2699870832d456c7b9513b52b18e25699861a3618ea48ef246b38544362b58af2b63846689916a819490a64eca993310e0dc6885f9462a6858a54ad1f0ef1ec4b4b71c614610b27c2164f85b14229ca330c4a8cd1624f42f8d326647c3f94f27e48c978e33ec1461466785faf65146389130c30c8310354c4fc619a36c41168193b61ca58544c5162614fb15153c544619a616b40c418a31a67b8b5a3e2ae30aa892f2965bc69a660b67699b066ab660c5092f2965942ad3d1f62b6588b706328cb7851a6620669881975146ab8618c51dc314418fb2bc28433d3b3b41c44f8b72764fd1f5a42a41fc9d2a618a6992f16e3ec76867a6655c32e67a3e07e106558b718652a822ce5cc1fd6b2da6a4c89972b66246256118691833c0ce5098640d97246334a78fb1a6a49ae15e16230ce194d306564ce89e98a1862e47140c2fc619ae142b386792a162998cd11f33a18ca88619ae59c830d72065186190e1162c228c5389930cac9490f647c41b5a0c340ca525e0a730d231a22dc5ec6198e18ea585f93d2ce77829c3598614d30c5295e186a888b0fe2dcbb9330ed31c8f92f3ed0f))
(br 141
(k 8 24 0xcf1432927b8539f6302b28a5b06246b78baab63bc3ed2d21647c578c30f621ce31a24cc8f95f11f28c7b8cd0f72165f8ab12228e28e4dd6133c38c7b8c31564c82e4cf19a1da618a543c5541563d8d12ec679de9d8489a62dca08578678af1166956119a2be7b84997e13230c830b38f75845791f1062fc8716126e1758b0b20fb266b08a896256c33c7798a2d62d4f70cf47c584a5a82286285494aca130a3dcae8b518a3345259132a5dc3dcb3ac2256a88a3b162a22ca9a2822da604d0999352695612d659c8f86791f1623344a88312e7d8618cf1522c45f96b174c5aea19a1a95254730a488a99812d6ce9230f623e5b82bcf71862c4a58950d220c3b8b933a59c33cce9653ec66857a9247c778bf43c57c878c315e47cce8ef17e2ad3b3844cc5a8fb1222645c8b72d2504e5)
(br 143
(k 8 21 0x8b35c968bfab2384505230d73dc538cd10331c688fb0a338c35ce50fb2dc31d0b27616e2fc6ba7e0cd21cce9b132a2541d443ab211a518ac8baa9e5786394a19e256ba95657c334f710f0a619c6293f4ec55c339c209f146458919da2ec5b93335c490bf0fb0bb21c53ce32bcaf8719c21c2818a09ae1ae10ea095928c4ec6b88a1f6668a8a162e85c89683a93f40c71827cbf2ec8b0e33ec5d4a8a9e29e5b82ec612ba2dc8799131238c6394a2da3eccd13b29e9984585319a2a44e845b621725b85d94a18a99838cfb266a794108b5d4335850f713f11657a7aac87185d863b3643c67867aa24ac7b8a89c65d444b2251ca09a214220652aaa10f564ed1c46b8875a45058533a2945193f2ba4f4aa94f0e138c68871a761463452316e0e12826794f3ec2ac71ada42c2fc7095529e4b46b8af31c99)
(k 9 30 0x13b5a4c38d5893544b386bad63445a87f14e33435ce11592cea294b2de0d74f5770d73942767d97b14a384b987f16a59cb58a729635caf14d4cc4cc59d511a229c669590c34f4a5aa60af0c62e46688314e9e881ac227aa48b5a6614d2d6b489a3442645f8e510324d81018d0330ca30b119a4f4a497d5bc2a4518b915e2d4669762ce5658933c28a314c319a28c508d12667781c48189d94657c4c94b544668a127c2a2519ee0b09426199e1dc2e9372aa314a287313eac86919a25c498999f62fc5285d9333bc33c990aca5ab684b4c34ec334564a19492c25f9ee85a56028d772926b8b513e62c689470cf1ec564b99330f6514bb17e0b928a1ac6299e818f710331d0f0fb28a31ce11a638c5592d4bc085972518c512b2baba8d15641f6a49375142ec524a3334256ac90f05d59ca2aa20c316a3bd2b12b25e7d84f9ca14287872a863389d95b0ba14918e76aea30c999ae2b2af8558bb0fb1ee958c8ab64dc4ac879ab31e2a45ca7a514728e21ae30c5452d28a57c8796e2924ac998e314e574d89c233a43c4bc9e89e9863347695b15b624d71a25149905792b19a3855127a6a4ac9450553dc54495a5e2aee2897b361574ad6f1511862dc719af1a63849e87f2deae835cf71322d435ca309330c538d116e28a63866ade8788784bc818cd1a66049d1862acd72ae6a53313d2565bc999deb0a461860274bb18e3a98f38a4ac5485d90e1ec5b98135cd481a75d46556135c5b9835dc3f956256b682a2ba9ae728958b0976ac8958af30c60c5d0931862bc99051972b78314f72965747193338477a465fca39555041ae40ca58338ab3949985096e29c2ecc71594ec30ac4aa20c72666bac220619a116729762ac9f0d714a604b093257c604589c21512ec5a8d118a27cb78b714e878ef48ca697f28e5554f))))
(br 160
(k 9 25 0x1722bc4f85198e4bc614729ee18e28cef0b933c2b55f17e2a26188d96e14f48c728bb0d63eca18a79724cc5194d34c30c638ef1a62dc728bf19e4fc9797f2be5259509508512a9197f1ca2fc3593627627ab38e542c30c246b195f1ee34c67aea39499985236958b38bf19d2ecab8ed26640c718cf2b652c7b8c716e23cbc92f29ea2852c675671b20ba5d9830b3aca56ada2ca31d676754509a274ca957266528756a458d5d25e214a687d867ace1c5750ad13233ce513b2ca1c43595f2162c8618a7a76478364a2ace55c9994b2b64ac47b0a17e3654945c2e431cb70af2a51f1170d90993dcce94f27e40cd31164ac7d83ddb12ec40d5f17e176618698cba46998ed08b22e4ac99a3e33c2ed3b04c8a296e2146196548caf8cf1daa884393b1234ac4c8cf50c4bd4d35c4ec9e83528e124bc842ac6186ce92b29211f51c6999d1de58c2952b2da2ae8b8af276ba830ca4aea2e8ba92a36228ebaa9e13d714e515b2eaa2ab219d5d45b4bf9a12ae48cb5a961795d44c87513eaf856aa25344f4958d9172ac85652b5143dc204cf16e66c8d94b1de38c639232ae3ed851852cea788f183146216638e347c58c9d92316ea18bc8bca8ad48b39852965647691f028cc7276bf8d927c7b8cf33215a9eaca2ea1a619e8fa5625e7d8c311e2ea2b4ca88f4f41f695a8a5958d0a2a463ec6c8919a631c6187699e1f65b91f35c21c23d3d1724aca194f15e14538d232b22549795113e47c7b8d717e122679ca2c64ac5f8e327a2046b8950e32b4214e523e33c688618b91025b4228bf274215851b21722246c8d137a714d48953b43b54d52527)
(br 164
(k 8 28 0xc748c2153f11e40c638959473bd7517e61858d9d27a51caf0ef60c9795f0baa4621cc195f17451ccd1595fc246c4976102b68c4a9e0cd14f2152338a5b4539450bd174e507d986a68a7b0a15e4a8588a7146aa830d9529e534ad04cd4753c6552318650c50cafac6136a889317e3bc85a362663b46185d29e2b4a39432be6b835d470853344795b0af18e56d4f28a174568bb09b57c1ae698c336451d6d1c616223cc689d15a1563a88518e8584bc852e476a2e0ea2fd1f12f08f17a5d495b1235c9f8ed0e50b942c29e72a462fc7692b5643b4564bd1745688589f1ae334c7a9a072af23b48db2e35ca799e0ef17eb18b199e534c18ab25ed689f85085d17e2c4b38a28ceac9431ae48c518ad11e618255232fe4acac9a51860baa294d1593955f02144e8955657530a28aaf8c2a464bc478ad34527)
(br 188
(k 9 42 0x27eadacab18f71de38c699d935a69cce9951b14dc66c83156186ba84f94eac96d15b68427cb731e2c6b597719e27656885abe31e4ed571632b29e87d8b6afe2ac718cf1654ed4b02e8b393eac8994bca78c79675442d6859031f63dc718ef1a6564a7a9a2caa18276b394a2c69b9b525e53c2b54d27ac683ecc35144ec30cb9963136b38fb29634c52d5f29e1a65b9a10b750c1f6caa5e0d35ac7d8ed4f4d70b2ac6216b5b0a2b234c5ad0b1721a65b8fb2ae216638ad0cf4ec31ce30d32be2c4a28ad18e624a708199e7b840d6b35c564bf39431c1aea794a264172afaca2ca9986bb4a2ca938b584cab6ca87d98615235cb68639de5953b0d725e53c565472144cc479850a535cb996d27653c15a52a8e6d4625ad5442069d99525e2ed4519f19f5945799516220465cef1b22da568579862caa398d0916b4ac8a29769e86b8aeb4e57cb78ef50c2be4ccd728a564a784c96217428c8b15a10e718bb0e30c723cfb0c70993dc4593e72a4655452c93885a8e1463bcb3ac648c1daa3a9e186c68a396329e30cd91651864dc595476b451c8518954448cad8c333a2ed950a7a8eaa8698cd99e2ec249552ae3bc498c316e28d4d18f28e9987b8529a230c63ce318f33c5ac4c9ca2aea8877a661daaa8b39b29da36052ac629cac8bf31664c58d430c74fc498519c65dd0b26651c91866aa22bc31d4f0a50f73344185dab22fc214cf13e5b85d8c717221c7b89326638c8199d17e48ce512319920655cb68b117e50c679555445d9ae14a14a6b8d690a2beaa95216314a4fcc716338c46ccf1ca53c6b94349d1f)
(br 168
(k 8 27 0xbb8a584acd74ec9bb2a12a5b85136a51c17e51a165fc718af4ec4d8d316d13eb58b71ae53d55051a36c28c299e16d3dc3468da76236718fb10b34c6b8cf59435cb395621649d5f12b39435c624a399e57d1f1552be4ec1b54f4bc4aca79332ca51c2c96d56464431eb288b33a2e4ac8ed49d4d15929a04cb3a534aca56859470b12cab695525ea2885872a7653c6752f2be53446d6528a51c57d550e347c514d714d33c49c49cb712b5145589995a53c6bb0a42809e668caab22acbb8bb9ae999d924e15a6754f13359458ca798d306c4897a8a306b98c6ada2c6af8b5a561f653ca295f33a3bc6888f4ec4bcb298350c53cb69a72ca57ca288538230ada92f35a5654748c2461232d65fcab8b13344285fa1624d950ef1045c8c32b4d692f0753942e8ed28a5653d)
(k 9 32 0xa28c8a461ac4fc3bd3b59c9b8679b14f42569d819d2b21c42ca326e2dcc1b3a3226757f0a5332634b3962684ad89d1a23b4d89b509d94a3898d64458d730d96a4ab94b0715b4215c50f72da9b8588ba4f41349e8ed5152704ac67a167d835b1648d7513d23ca782dc9f2ea33caf92f31a694959330caa1648caf93358c9e94f47c276d39773325bcb58d924624e10e9ea3e5ccb6957316634a593728a53c4ec2dd892ecbaaca0ae94ab694f1a23b45b885acaa38668fb0f71a638d2725633c51c6454f62433d6d0fb4cc6745d2ba728ca866a3e214af9751472f5551271462a4428c71562dc578b90cf0fb49ce50ca2f44e975534164268365751c631c6192b2aa1656d1622842c5d90b11b2e2827565194654578cd0ee1b4998b11d44fc5fc9f256d88d893f0673bcb98a91361ec5b88f31655cb691f29e32a3b55525629ea5b2218d2944aa8a10b4ec618cd081162d88921362ca6990b1da274334b72144ac5d94726e514d485d33c174d89ca28e4cc858e315633c688b71860ea66a9a0ea10a294ab93326e3956519a4aca38389da091595a913a1265881d4711625344e8ed256c49452e4266aa98d162274ca81cac60eac494d0392142c43a9ca0852945795229a294394852e447c578d917e2c52b67517)))))))))))))
(br 141
(br 91
(br 125
(br 119
(k 8 29 0x528812865d941272284ad8892461a42f5291392bc5c8a8a1a4dc214870bd47ca59750934d49080dd351212ecae8b90e1134bc851a1a2a64e5131394a44a49a94a08328c3850d5844dc9ca1227244d5531428c474bb15e968294c68952ec9494f296485310a32c615e8990927450c5c8a913a22c909352725384193929e588898770bb26248455d1d10e2aebb89895e4985d91d14e2c897a720712ec2e975132554568af2729688e90a1262bd0f0afa262cc5197513215a9690f2728f8ab93129e5dc54d1f20c2bd230bb25a8b99a28625c474930be21c2ad0913611e3344e4952c62c4335431365d88e966314cf)
(br 113
(k 8 24 0x5e8d15dc358bb90623a1d87718a579392aa23a6883397216a2a44e8e54c52f12f24e2f83ba8e0fc272b383ba4e4c497a3e28e4b8578aba5e47c7f0bd23c10e9794711e1ec49d3734c2ed4f11d29e3845396314f34c4bd2714f2a410e93b060c54bd6f12334463c5f21223c4b8978fe31e0668e8bb09634c3595e0fe4989e14f0f621427869a4e294988930be1dd2f0fe31825e7297a24e5489d1212844b9650be29e628b28fe1c25a8a795555c4a4d109525e5287091e8b8628d11465989b899a8e50c8695723e4c4a7812c7f45c1c25aa722cc4d90933c2bc4848f24e50cc3)
(br 103
(k 8 20 0xb283189310a1768789723e6688f90e1fc338be58c8b92f13525eb091f26e4c4a788f1560bb1dcb0a721764d9c2147534988711325d43853912a3b44e52d13143425c5d93634853d390e111e5d9a6126136988a79765784c50f2e424c8685d99a594698874244246696616607b1263294f166428208fe0ca9a845c930f64485489522c21c448a715624cb50952c42d4c08d31dc4bc9097626e848458d31af24c9b88794e4b4468770d32ec5884d132668d1032aca10a258a126c53c52c932bd1d)
(k 9 35 0x44d2f10a1dc418e52c262977093504a5870a6648c8f88f8af11f4e447d0f18629eb794b2a2394ba82bd411321a42585910657ca8a1a48c4299a2aea3854ca69952e667cb395729e57d132ee48ca0aca176a18898634dc2ed6314f2724bcb98ed45c2b51f1ca58cbc8ed152a08af14250c91989132214ba9612ca52ca894721e4dd81172266226978e12f4176a997728e6442ed8329659c47d2f2ea43457866a9a1ec5e92326e55c53a1229e17a898e11ca534518a38c330245c9099129658d0f26650c126aaa5e2664bd7714125eca8a38c329e2f49794b28684a5210d4bcc287f2aa24c334c4a3e2a458d4317228e9ba6a08d0951c4bb14e22c4d94f2664d44084094d21e1262788f95e4ccd382345157c57c6b11610247ce114e50c4299a2a42f497a520ee47c9a8a710a1a4548a11164a49d0fe04099a568a11065843587f12a29c9c89b2e65d51712f3b45c9374c421e29e909511514bc4683892a25e578811125d9232724d47689794e13943ca39621063f8a3a6e06504ba5eab8872ec9198512f51c2ae5daca2aeaf91715753c4587b0bb29ca188526e668729728e85688691e1dc45d6113693824c4d844a9a234848c32ec2d50d2462aa9c94b28250c5089cb0a1da8b85aa8e4a4ba84bd314d45c8a510a19a28d1f0c325e3f92726e6883352f27252ca09473022f44d85f11e2aea790d2622ae8b88b18929a2f4aa97510a908b919d30a5349c97514670897a6a50c63d270af4dd2d15718a4b4b312708930a4d468a5214a7683f8a74741fc8f1ca1dc1428e85f1125889893a25e4249311d14f3b4af058a9e2a653caf20c4a4bd18f25a1ac63c968989262852f08e29c5e8a790629e3b88f2ecd3))))
(br 113
(br 134
(k 7 17 0x19ea687136a4b5311a529459a7214d4e509246282424529191575349c8bd1274b46ca8e6542644185910a2bc9693317a314619173844c40e6978af44c9a94712d2948b9090a547c4bce11865d9de30c5f87f1175945784d99e14a2486794622e7089916519453870853871544bd13926a34426cb53023685196604c96a4d8a715e30c9a9173651d)
(k 9 35 0x5a87f12e70870a42286554a395b2c63bc294b50bd26c5549492e2867285353763c2869983fa72b2869a5a8e81b228442a3aa196f11e6182fd291295352709b23a39469897242061284919632825743989713a2a4469652e43dca515a34455cc325a0499ca2949d16a2a47093923a5f8429b214a76a6218a3dc4c4d117e2f49685f9523646988728e2c44a9060ab97e9896f2ee544678ad27251c9992324e3b4a691d13152c9b85188f2de4fca10cf1de438689b62aea78b58b51da166bb8db05d5c4ba8991c227251ccf15a2e4554d147c0ad5551f1a62ca5092a8493529e21450a621ccb48d92b655c968c30d62629f8a31622544389b13115a939230bf4846054d0b527ea184da5e242a38cf0a6a629b841a6a14353c9b88fa1258ce510923eb883491f29e2b49a9de8589c9370c3554554c511a2824a9230a54744e8ad2bc314b29571624fc8489f8ee2863bcbd0c3364424950be1fc438a309536c5786d95547c9a92f2ec10629a939c229c998ed067574d4862b0231a2c995059352315312ea21616aa694713249c6d8779a217ea18c326eb185288717a2a49989912949ce512f1862ed71464504252b194114121cb28f727e30c9b82958951d5531e0e14e420c47d474a4988a913a34c5d89c8b9152234bd12f28e4c4a1574272ae898aaa2e4688d911a5685c9951c25d49893f1da9087796525e8c89b88ca8e17a5a94b24e2744b8d318620c30d3f1312a4385850ad24c59d6b1ee302262ab9093bc0fe689b61422aa2852f2ed4d06726e554ad94b2a22ce4bd4736e29e2e6979de0fe6d8779ee1b25f82d45fa5e498498bf1b69f8b99373b42bcc347513))
(br 119
(br 142
(k 8 25 0x28614f36445cbd1269985854316a9c8af13348c2d52f1173029886cb1e1554ccb494d2a24245a8bf1464fca98db25e63455aae5351731e5dcc69672d65f4bc8db21248c56d510b54e4978ab2d2d284d8bf1a2585950894b4364aa92d26248c6d8a32f24fd750b53655129e2a4c29432d230a4c8bca7e6044e58f0d15347b85d93131e53d5f1392c457d210f719a57c12eb5aae4fc588c79391766c863c934bc2f4a919b50d3305da666d8b49550a513242a5227e4c46d916898a1a6a09b22e6ca6e2622145993728621c9f95126a5e4cf04c99a2c46d84c94e2a44a8370d229428c8494216a3dd1309326c4244c95e11229a679722ae4d4bf0992f40833349909b2f4334a711616a6789a97626a5594d15e1422a9173650d)
(br 92
(k 6 17 0x2a25349993111645cc28852ee18aa78d105fb42314bc8b12a20f486aaa8792d28229e21e668bf156504ba92d1c233d2113144c53509)
(k 9 26 0x22e226b38555312ba0f4858ab55c2d689a424fc42c94a862ae5557113147c5050d24616a15e668c7a622264d8870ce10d19e499292aa2845ea1219a2bc988bd2522582f4851a245ca68cd28221c629b209b435770a6a2629ca093728612c3390958c0e2a0884aaa8f88f8bd19aae8ae8c53853914d46445c294a323e21cb889d15e29a8c8e121a9689f9330b34e4989090c52ac8c8538a10832f50d099aa6c08539b61555a5570ceaa66ac4596942c4e420ccd2342725e9575744e52d0cd33d4f0cd0a54b49186d2d245c58941252484294d90a72f45f83348b08a4cc4c8d125a2d453aaa2ae2429692914f3650b044c9325a668892d22345e8b114e9c8224b5424424952b423252ca192f0ce674aa8cf2d2544559412b64dd631634c535085a9e56ca992f14f504af9732a236a3649688b94d33a1cca8871555310cd4a457d390a50b153caf062a624b50d14d1a221ab088b95e5c4d493f30a5cc448ad2724a5a513110d2bd950cf21a9a898a3e15a1c4a68951a253d1914f04194a5553108345c4b8af2e64d853cb51194d48b8c52724b4e108924217a534365212d447c8b2525c41acc496108a5285ea3214a4bc57d212521148cafa0e6534ab89b15e554b88e11422f50d14d344434af921255130b9a664fcaf9171394a4be92f26215ac08518a1574574bd0b553457a125d855d311734e49b898a3e252898385391611610ca55cb50bd26ca7a6261426262a522654d1370e14e57109ca9a1e8ae8c52c2544b89334244aa9a53c9b9812be4cc899792125a4d597307a50c9f8989134e4a889894f3560d29ca5229e4e4950a7a525357112947c2bc8491354d5513314d4c4948854642848c8b1a3e19a988d911616a2a2709763029982d4c52bc234949390e2264448a1345350bd19d4e444c4d8db12a2fd31059aaa668a51c2464535370af4d48f9234350f)))
(br 123
(k 9 27 0xe10539ca2b46887294229e57c518ab3643f8ed0ab18a5c82e517096104ab8591b6348b29390e22b55d1572ec2cc9302799a8e87291d33c26ce10c1936578a78c0965284a595129a63c534aa96613653cd90d922c45ca795e19a33c9314f36d0f23e98898833470a62a19672b69a842d432a257ca592127249c9a8a51c2474a397e2ba139139534c52ba4c454a8229e938a11262729996115a4a422c47d413345349914707b4cc45a3a1b257cab94f2d651c8e8caa421264a86ca5249c5297e10aa894329a28457a62364938c511e26c879212d653ca0894a8e0934a4bb2665a85d90f15a49c9491d1727685d53125214a8f9a289817e9c9330be966878569361ac578bb12947c1ac9ca82136c1849a8e8991711e2425c889a4e48c9790b14e5e833ca795312617c474b31061b2274bf28628c5793923e98a5a12a054aba5d53147c43ce12e226ab088faa22ca4d88f9652e44c4ed28e1c25e8a994744c4c45e9655344c4979352bc51d2714d1a25c49191f17a29aa392f14e4cc7690a2426342b57114f394a38a326a49d2d4642ae33c598bf4c48985294611e44d4715715447cb506d1464d8a69311a4334315312ae47cbc8b52ca4b4d90a3604ca88997229e295330cd30226cb28b932a29cbc917232272176a68b54c4a392f23e878898295134e571051a72505550af1393353505193943cab89c99a4c43588317636c2f47f14d33c26c3face1365789ca9614e364a59574bc4e4598cf49c24cbf13351c2bd354750d)
(br 109
(k 9 33 0x4c442423cbb10a2628ea9e1674744353949c5686787739453c28d2719e2ec59a3229e29e98a1e21a5782c2938baa5e504989551675cc51d511316049095e0ed2525744a9a25945c8cd16230ca894f16623d5705796ad885da6608b2bca91470bb2a49394250d13033985232949352ce42c5392d20c3b49886910f08b2bcbb23a20cab9330ca19ca188529e4d49490b19e29c44d194fc42c429211da51c8c8338679ca484ab9554b443c67a1a25a9c82150d4744cc2b4ed44c1a230d0f1356c45496f25a0d63392323a28c5695e33621e998ed0592cc4c50b22623aa18a91ca4b4569429b89082d4b119eab8972525f929242464a52621945588d2724cc4e47292a1165681164490f2ec610a55d442c8493a13a4c8ed083434969351332c4264265090bf174ba9191294c4569352d44d4869c2152424a18bb14e394cf05f8ce5989a8598833949c8ad2269385d8528871dca31130bb424969351c22b4ba89924e28c4394221e428aa8aaa124b48c8991da2d45195e0ca43caa8e510a2bc5993315628c7097224e252878529134e49895315a0e65d893a6a146a188496668828c833625749683719e4848589d08329c259b315a28e8c856ade10628ce51354cc53c56aae15a978ab09ca264348493f2322ae55899ade2325188694e5d84e5b126a4c4478952de06955cbb43c10eaa89cb0a4d443ca325a5bcaf3351f)
(k 9 43 0x14e474a18a743cc18b124258d371a66790911e5bc919292be504ab953098a1e59885a7e2169788791d0f443c672ce53c9385888e9b2424a092924e2244e95d44c4e4831212724a4849a521e55c5a8c5126a3885a3e13726cce96123e48c4c8b530a17c4394f11f5049097d23a4e4528b924e72885aea10b1262e46994733c7092729e3645751f2825d4419132fc19d1666ca26226a793f3025cc4994311e344848a709620c5f8e555428e89889a4e394c303453143c57893a3e674708832725553506699e1643395129a2944c92715e5c4a78d11da214619131061135947290f51cba9634640e526ca592f26654c6281c926424948bf43c9c88f0952cca086728e34cb394f2ea20c4855524e30c55a2e09b89899a87887a5e34ccf099a3a9f82a22595d29a5c4cf62c2c88ea7217c28caf0ce29470909026d0f4c4a69390be8b96729e49caa876a2623a6191f28251c41a1a1652545a8e526a6744c5892aa2aab385f29e1368594d15523c4188494e30cbb1271a6968ad))))))
(br 81
(br 119
(br 109
(k 8 29 0x23a25c284858530e12d484852ace1fccf8abaee5d85da3e212479370b929c47ca90d14b51d2622841f95f1c22a4b796725a2449c92b0fe23c949772ac2d42ed31464384ad0972c4698709092cc47c84a4e2144388590d0a12cc5888533c3dcbb8949a24244283b8ce25c598b10e112c9b868a3a21d0f11d1a643c438752822c48695e0b947c9c94323a5349683b95a17c4e4b107752417cb187e2ae1cd332ce23c2d447cb109658c8ea6e10947c4e88f94e23c87058a32938858869624b84296621247c5892d2864cc4687b14e5d859a5221a464cf10f12e42ca196710f12e1188f90e12e948ab96210e478d319e29c9310f13a424868932bccd)
(k 9 36 0x5447b8b10af3646285f25255855ad638c668b31a61530a1932899ee464474559a20365a88b2fc364fb11315e8f9091432724ccaa84743c156138a50bf23a7b8fe17654c2fc2fcb513217c6888b0fe474f719a424b58b31c634cc5b0e0a1926a98b525a4cc5ac70a6ab389b05e9192ac5d85f0f625824cf718c2a6ae94d1191c21fc508d919a9a92d27252cb39432aa12cb590f5dc15eb591d1522e49a88997e2b52711e26a2eea983b28617a8f9790f63dcaf85d89323e3dc7710a484938668d34a463cbf266284598e325c3385f8d329c9b8a684ad6b12d2827b9561eeaa896abe4d46688f16329c2ac9a93334e4a49395f25a8e86726edf82aa4992d54c9591f2864dc588f71b2204718b310f4d48717712e2446697526a4b49395523a4dc4c48e96726e49d0d10d34c6c8989ee3161dca49972be11c1b9b333e3dc39a6616a588a711d2642fce11361260a74353138c266399272121762f8e11367d81f6544959630a624433aae59c931576cc409530365ac1dc7b0bb0dc2ad5f30e11c2f43b97e4e4938d30c68988e91321d2f10d1512bc9792910e52ca489992243c628629562925687da72504315370f7344a18a8a3217aae8869a69180ea488b529a1c4548b91ee4a4bd09317e628810bd2849a92d10a17e6c88f99a2123849686126e2449188114a3648f049aae26c26c632ee48c9b8ee22c4a42f4bf344424669320f62fc598b92fe5c47084b85f896488ad38c2ec848cd29c14e6696223e2fc8499f2ce4a4918910fe4d4478972ac2b4878a71564248742c2124ac25cbb12f4647b89124c9b9270b52842ed0b10e26c21c24cb52d65e89c91d0fe5341c8f70ce26c4089325621c5d9b21411663850d21438486873314cf))
(br 123
(k 9 33 0x958b5095a8e4e4c7830a622724c49a92b2ac2ac4c4b52f25049693738447ce116a116548572aa8992d093504a48c7ae605e868c50e118a4b4a496b26a558459a34dcb3849a069d97e4cc7684dc89a76688a08712762d4bc8d128e938315312769789b02062d4a50a54dd3b31622c9383f1b221a5e9492424a44d82d55d3842be98a322c64ec8c9565fa160bf384b314e2262cc4bd2b09147c8709483fa624349695f1521cc938458994ec435392fcad88726e184978a71da4cc4d8b3474474528b92be4c42f8ed14e3182cca0a1a394a3824d314ac4d4958bb4744c54312b40c25c87922176858594911472bd19076a62344628e621a4789890323a314ae8b52fc22c43c3a94717623cb52ca1668e823d1957424c4112b2244c49b1035042cd3317e70840d1921e4385f9374eccf0af04987109940d3b2fc24cd126629c3f8434774bc47c9788f29250c8711f5dc51c8687f26e4bd6b0bf22c1c24993326e68c938830f64c4b38e546430e1fc709264dd2b0bf2ec5989796216a2fc4388b314e30a510e4bc5ea460bb1322d4544632560bb4c5351dc49d0b15223461c578fe0af34493a7623e41871a861562948f0772be70852903156264498850fe1cc9392e0992445a893172538b192b21c38d1d0204b34c49388511224c818ab276384cf0cf2c4db)
(br 103
(k 9 37 0x23e256668912ca21c328e50af424142538b31023841f96a16642853b360c63852d0b32a42328f96223ea18971562ed5723210e958e123a4c4c383f0ca23e448470b32148695b08550c4a862a6e0ce2c46dad61524a44accf8d62b86692b18c61833497a6e4d88f92b0c65e84397626a17a3385aa3e6886692b0872bc27033a12a38c18508c31122448c88125e3196b2a64aca48b12522cc8f88c8c51365bca18b312212ccd29c4243b4c319a162358db1c24748c93b06b47c9743c1864acbd1022cc9a8312c25f85f8a70bf4645098b2864ec70887a8e474848398539862bc8e93b08238455a1a2ec6883710e14ec397703898a464488bd1192ec198ab12e1225f92d0bb15e8685386e3451f24c46424d0d162698708852124782bc4652b26e284e112b4e442457a3e15e9882bd4743421a5797a1cc2c45e92210e2f4e510a24e4d8689294744c4434e14bce31b226e12c4dcdb27625a5049b90225a4dd3113138c978ab9761ca335191195f4262488bb1a21c4a69611c621c61a6a26e6c8458db0c69390d42c0b5282232939c64ac50ccd18624e53a8e2869c8afa3a23a84853ae64c438ca395d4bc11cb315619a55cbc8e33161fcc088f0e624c4b909276464a19652ba474bf05aa324acc58bf1664248eae2262464e512b2ec32e938b503356d322b5a56394908959512969889691e262ae8aea12122314ed2e221249c2c4874e41b2439762626887347d03)
(br 85
(k 6 24 0x4d47691d21a12c489730be14c2186b23220d2725636c19a6d9391b22d45e8c52268f8899a658c568e52662ec4b90b)
(br 135
(k 7 24 0x12e1da08d3345aa3e11e498a91722c4254bb0bb126344970af21c34483093284db0fb0fb25c545431ca4d4434ed0fb4dc4dd1323242c9993b30ce12262e4239190ee2344d93b26e47c859431522cc9890a04f1da6198a26e4ac9995f1161dc478ed12a2ccbd09a95f30c628cd15e47c498771162cca72b61313ec8e9632262644d8bd14e344ad8852762bc9b90b4bc15e6d8b31ec918bf)
(k 9 33 0x10e8ca3e4bc4c8811621dc5091d36c36c7f15226c7d8d91a61f623c6d9861b624e2348192917a5395b0e61c41da619f61b69d86b10626c428a53ec8c89d1422c42b9352f25ac458d12624248688d12a2d4e30fb0b136c7b0528d12d63b52712a22c8e9532766c8698d91da29a719570c33ec8e955276254a9a260b699a4ec27668a1a2443d9b6594aa86d8fe3b4588832262347d89d97a8f95e0e32323b9671c24ac7687f11e12c4596b2be54c8183d8949f629c4584b2c650cc31ca62819a8f92924234c869190ce2a4a188f1866d8bd11f4c47196342c1ec2388f07e42c4d88d11f0ee668859a6364628bd20644c7d9662160fe40cc325e4b811f16a4745694a9b8d12ce22d3b24e12c3f89d14e524968d913b2e256d031091865e8244e31724a49384b19a2bc458c32644dc4ec8ea0629c8fabe12d38ce110354c47c47d4726a5c48681c647ca511654d3b2d612cb185f31626c669af21a5bd5524e57c21249cbd0bd4ec6c95326220cd342c09c9472325247b1dc1f92725a12c538d90e67190915e4ac81a5e5f84bc1628690934cb99b628e4b8978f656c30d130d650c4d8b31b24cc4dd0b16f3ec630fb10e1472161cc579352324c41b97e3444787f2ce21c7d8b389891323a59cbf21634c7688715215e628428b526a2648990b1ca2a48f8a509aaae3b9720ad4c48f4bce316209da8ea59b6103294970669b62fc718bd29c34d531c230c930b386c4fb57c4595331e18c9499f2de17c8592f2322cd27066a4e14e688c326621ca388f26e6d97328620c72a4616d36c9a9632ae4c45c8570f638c2e87113644c52897a764747096129a2c43192312630cbb))))))
(br 86
(br 119
(k 9 28 0x9082ecb692b1514ec932462cc11229c4d9262ad21179504938af2d409a48ccd1565d4a08459b619c4c8911a2544a505aa26384d296d1629c87094215e428669b22f44a8244a51664cc3a88b152274274930bd2ec294d924625e7d84a9a22e44284494a1c5411ee644ae9392925e4a889d10a2cc4d91910242c5385297e53448c993342e25383b9762fcdb4b40e22647d8d106e6146c8af295290bd2525b44a89b97e3350907b1431665dc539172b6498870d15f42ccab151204588898e336c4852b0d94dc59c544b3654176498b13ec2c5230a8a2645cc29371423eca51511852952d14d2da94a3a043932899372be53c7b89b1c610e5989c97a2e4474bb0ab9761fc9b8e316a99859aee272334949161b62bcd109da52a483dd0f484538475330bb4bc7193b26e5243353917219a90a2e2522768b92150447c5089916a21c718bd1b22fc26cb91224dca489d9668588b8d11c62e45b4db15e53c4ca5a0e611e978b510226c3f8b91a21ec44caf14e58ca795f0bd19a8b9f614a0a52165f9262a28f97d292284718d142555)
(br 113
(k 8 29 0xd9176484484c312a0e6364b10a73dc48d510be14e6887d95e4ec29c11a4dcbd1362d4af152978978c30ca2c44a8b538445ca18fb2cc4b825c2397649cdb05e95e49c9896b1a225c598931b64ed1f09895e364688a91724848e96b27611a4991f0fe25c5d92f1363843da2629a25d090c32863646d8b323e17d0b1432aa47c3f8b52d24248e9312765543f969162525172de0b945d6714e2aaa395125a13b21caea3e4bc384f711d4ac1c51324c4b43510b2f42d4a908b8e222e3f8db25e21c9691339439451d2d1b6938aa870a1257850d171162d4908b11322625949d972262548a1a122bc898abaa21329788b88b166938939552a28ea0609644c85927364bf)
(br 109
(k 9 31 0x10b13b3dc8992907b11924caf12a0973dca54c45796916a4a4ae95724642cb185c8870989eea188d27251c318af29c9d8488af43c47ce12663b4a68528af2cc4648792e21e9f857a5e2322bc2d4e14ac43d1d0b511647c1228c9da8984393b394bb0a78a7a3e5d93b1c225c9f85f29a214508b323a44cab05c8952ec595130d10ea4a490897226aa8851ca4dc708a523c3845543ba1e588458d125e40c579410579664dcae96a1624b8438b350c4b49916d099a3e8c896a4e4e41ed3111f24c318af23a53823e538aea9e8c8b312e534b291d2ac0b516650c5594725e47c3693312a39453a327b9554ac11925d0f23e898368e10aa25c899210c655caa90f23ccd1130a123c23c931ca4b4819552161dca198629216a55c3848129e1945588f2ea39452870922ae8990bb4b4a083b94e2bc21ea8aaa10f24cc30a3a2650d1d12d274116708992c43944a91d0f62643292d2a407746455aca5444e87515e47494a4e137504898a52ae1545a92113f46498858a7624e9791d1868189b8a393149c4b4989c248430cb1aaa2423854f42cbf)
(k 8 23 0x1627685495e1b24985798633430ce10bd25cbb0e12c43d93312d51c2346187b0c652c5896622e25c3648e90e2c4708b512b272484589862623d856c4d8a71b24987b0e22145799a2ae30cb31212e50f0af4dc2bc968b5212584a694126252c8992949c29c234709268f84e4a72acfb2161621fc9f927292424cf9692ae4e49091d2264acbf10b4641023d8499da11659870a2e4c45588312b26c4846691e1c25a898a4612d21c5f076a56978468a925e5ac22d1947c4c48f8962628588e8bd1725384c56310b57c5792b0ab49c8998f12d53c54ce52aa2568e93b0878e11cab28910aa364908558a9a329683aa3a2264a849aaa1262e870a16458898ae9323949392d2925e4a787b232a384ece10a542c5e8399564e44c94b13149c548aea8651cb5a2e2162cc5d8991224ac909271ca554b52fc1ed373dc216498c30bd254ba8a50c329c558b316a49cd1))))
(br 71
(br 114
(k 8 29 0x10333c9493f14e98833cf745c9388928e0bf296988871ee71851d0947c17e71a4223e8585392123e7d85e8bf43c21ea6937614918908a6a063ec6996924e26267a721f649d7d087a524bc7b927156899190979c62867b97d14a2249b95f1b651c9193321643c7d898a3e186898999474641a529132266a085da72226b48a18c324651cc495f2ee21c8990f2166b44c5192525a87d8b9152142b6962ae80b533ce320649d0928630c7ba4e528b91862eca1a62254588cd2968b89390e26236d4d1095242868b94e11f36d5f26643c2c4fb0f710333cbe85fad64cc698a72522c4a594912636c439560c338d0b13144c44c939314645047da8e1569188b8cf13221c538b121651c91a6e21233c5293314e21cb48cd1f69caca0e340c4992328e47c1c64893146433d5f13136c5d8339522be465430bd12449d570b15dc1b4fb0db2063ed6d1194cc3ed2114d42d2d)
(br 170
(k 9 28 0x868ef29250c6c8598bb3345251f0b925c43d4710e1de8b8c513b21e5342ed174e43bca50cd29c4e4bf05da1a858a79361da4ccd30af06d4ec499492da45d030b089da7242c998b530214ab68ed29a2644da1a40c5ca8219a1de9d8d3286948818bc92d21645c9c8c5176534a49294ec4d9c607b9b6a797d2ee38c4987ba1e42c77a421c636c8192d2524845397721e618539171863bc719f625e2a4778b90bf36c498d918a14a5994d0a92ec3dced13b1b657855cdb57c2fc9b0bf1726681ac5fa165e84990b34c42c1526d97638c698af5dc43c6986d90f17252c908d337e5dd3f252534428a114e618578a50a918a2bc978732724a44d96b31257c5d9b31225f89084b8a72664a48795f294c30489ee668ed45c2ec45cd08cd102978a50d330c998e323e29cfb4c425e36cbf0571664a49c89b0b54bcef0d31c65ac5d4ed59c20c698c5176584488b92664fca6a8e1da51c669431b22f46289b43c2fd030c52622d4998d94dc2765d8cd17e26c599ee08b172a38934842eca38873ec21eab94726626cb386da6e4a47d94d30d1302951f2520a542c439c623e5497e2ec3a8b9136166539330a50f62a45a88713277842ce345c36c9999a17e628ed1471b661807a6d94d1865786da162cca189b15214a668b50bf2642a4ed14e3148ba1e1de9b8a39f62921027789334d09)
(br 135
(k 8 26 0x2f54726c5e9862e41746199a1c2978a38f628e3184c8d92044589d8bd3bc4285e8c32cc2f50b1a21c244c5898a162538a38b505d96a498810bb26c998a71a22144c92f3dc3dc284e110ac28a68b31f61de4387b186186b292f2bc3bc3bc3bce114e53ca392f1865dad60ef5748c90b21251c579392ca3dc978868f73124e4b58fb2ca4a497a625288b885a7644c575472fc21a779852ca2bc7090925253c61877a929184bcfb2724249190b0fb4a49d9da15d294334c32924a4c28f710b2eca685286715d2fc908552c42eca111a15e6884990a12916642c50986344ed0d10ec2888f8bb2a4294b936c2725d8869b65245f8d10933141c44ca321b6af85d90e21a9186da5e0ee7d90b30a48495)
(br 93
(k 9 32 0x36c50cab87ba1aab97125221c91a9e42455ca70bd4642167b857aa221c5c909136312709392b6c68719861fc6c969266b28d30953ec286b290d1a64cc7db0a1f6af8595191654347d9332524854712122e464af9471a261443909161384bf1471da89838c5f90d594918a71a64cc769214fc6544cc34cb917e2443dc9b09125a708c321256c4ccfb10e17e8c8709621f69486692a1f62fd39594cf13329e4c48491317e5c4a38a11621749c8aa19a3ec534989c24cc4c50b0a3a869d9090f721a4cc668669f648d4f09899e3dc858ba19a21c33cb130c2f4709c60e14ed130492ba40cbf0669f69c85594e5a82d4a789b216678f71c634c6d85a94e2ba5f833c6696abe8c695e4b4434aea1244d2f0a3a5a0489ee25c409470ba458fb0fe4cc848a7066aba9caca32a2a8b547c1c43344d84b16244c1d49c9c25a8690b52ac4687b05d0921c4811b61516552d3bc2748992129e4bc8f947206121384f711357c918af12a15e3885a90e29a3bc9990908144cab0a69ee4e45e9da0e11da7b91f2d21fc6c93327e2f56516129c3bcd317e30cc5)
(br 163
(k 9 28 0x578cf0cf0cf21a16230cfb244328cd4e4434970e344c29d0b1393dc186489b60d12449513910a69817443565244bf13930a5d4a507195d2ce6644390b2d4428cd25e6144a8a51ee2fd190b54a49086c82f4e310333c2c4cd1c20e136cbf0b115e3d8588ca488931866952d18a23e3dc668b90c648c438ed0631865787f06327e3348492650c2fc8f9b629c81862a9a14e7d8438cd2b6524968bf14e6990621a2c50d1b22a4384af2667192325217e9692f14a15e5c95b129186364498c52324e51314340c33ced10d24625d4f0464b12126794309e21caf88317259c898db53447ca714d22640c9690d10621a91889a5e16a5f8a549c2fd3711925e4dc6d876a26698678b929649cfb09f8db2fc978a521234c4990324e5350b0cf12919e7188745c33cf719c25aa79190679c69d92714a24e5389515b52c2d462a12242769671091c25752f1094dc33c4652d1f661441a3e19e1728c89736c49c38d1f2bc45d0b0619a689840ccf3dc12242c668932d21b46c949282b292115d61433cb518a25aba9390e345cbf14f2862948f98525e2ae5f9131b26d45e9270bf0bf36c49cc319e7186196a18636d090c345c1fc459f629230cbc94d31430ca78709b6858718d116a5dcae95123e33c848c51264e4a743475)
(k 9 28 0x5f94d4346195b21244c7d8ef2865b4a093f14d4dcd097d266266c282e94a25433d650bf47c4bc85a462ca1debab2a23e768a0aba1c61c68b8a72ca2fc24271a8614a7b852a6e6148f92304c4b545c429273bc314d305d26e14a3dc77aba49cc2a26113594db06699e30c6d86d11a2443285797a4dc5986694e34c918bf14a8489507b8b793f33c5fa6229c589691b22ba276778bf24e52cb4a92504af8a08fb17e29c2cd135444856107d8baa79a116b186ad87b91336c5348baca0b545d430b547c38ca50b548d750d30fb2bc8b9091b6162618f73b412c4bcaf1622acda8598e3314678ba99a2d65f82e9a630c30c49a2618633ced14d25e7d82e9171daaf8da9a52942cc5f9511861b4998a726e6d8b59091b6c285a9851a62345e895132245414353912f2864dd7117230c698a729e49c9886d9de19e5c4a1a062825c51f16d28229c6187baee36d570ef48c34cfb0f722e3bc5591f19e6357f1021f65c47b9da1653850b244249a513b0fb1262ca8ba7242cd902e9395946d2664852d))))))
(br 61
(br 103
(br 114
(k 7 23 0x1869ba9a5f4a393923a21c6d9490a92cc9a89896d08622c6299a57c1868b9a32525f46d8b350c475270db2ca262718c525e8492d15611738ca18cd10e30cad9491562ccd309b13333484a1626252c7b8c319a4bd031761662444dcb518a2a44c5271361665e8990a94b5191090c540c908b11664d4878a725242c22c5f9091266d898871a122144e8952422c4859332062f84cb022ed1f)
(br 142
(k 9 29 0xc196f2661dc668b12b62fcc796909343ca595329a8b87190f29caf876aae1669a88724e2ae4d53710312d4dc548cd15ea3856c98926594878334a59c22a4b52be2c443825cb151c16a499475b451c5a92a4dc51c51cb96142840c6508a72d44c8a9156116578b32a660468897aa225a58a6a2e25949993729a4b4ab8d105d272534ab92d5d49098553c2e425d750448c65a8a91562cc284244b525421d651316044dcc309b4a4ed3ec2cc878bf30a4d4a39ee1372d45f8e329e2c438d4336c43c50d352ec25e2f48529e1264a93524e4dc6d8873bc55c7794b1b62cc9ba1219a1b94d2e52f17acb9811561667b8bf162264334950a690a51dc50db0d43221b981114364535656d42a8988ca07f24c6190919a36c4aa722a465cd68bd302364630af15230c2aafa1727686d85e8c65a8b297614d24c6db2a25e50cd11431723b45f8cd6140d151cfb14736c114ef0af1c4978d90ef2cc938619c63dc1c5374d50d)
(k 9 26 0xb589310a96836d0b4c447d032fa204265351633ec49c49ce326a2149b8fb2d458c7db0a26a38c5986326e3ecbe96d2f2344b499530a388978a58ea8488b92f2121c49a9da13b0e340c9bac62ea7d89690a3346d9191c24a86d94b25e24458cfb29e26a5f893a5245c90861a1a11f36c19cfb2063349ba1219a25a7d8969514648194109914e84849d0953453d210e324e344868bf4d44347d9263a85389a9b652c9b8d32bc30c2e50317e24494909296334458af4ec4dcf751d431262bc428fb23e4b46685d1433b4698488850a196aa387da5a49c8f82452d255750b517e0c67db4a26214e7d8bf5943347198a0bf45cf70af0fb3350d05d1267782bd0336c6152904483b92238c4396a2ac4d8711322fc6688d252344ae8554243348f8bf1224a46888714730c709611c69a870897a6226a2c5271b6434a38a71862fc38c7790d1f6848489ee3387d8e115e49c9d89d9273863351711f4245f8b193529a2fd0d0c54dc434f704d92628453a62212778d68a736c3846189b17e29c36caf0bf3dc55853a6ab584d8b526a16a849a23aa7213540cb290d11923e6d85fa7230c699090bf45c3348493123e85836c8589d47c334b31da388668ed232166868872544ec6898522e53c8484cd35334ef08bac666c698ab10e25c979470ea53cb2a9a5d8708b589893647c424db15d4a47d97d10d51c30c5d875232585330bb1624083a866a629c8ed5945987b9372b62c4b28971312125f8c31f621c5789b99a232768a723e1523ec61ac626e3ecbe9c229a8596a0930b32744b8bf0ba4e4b523e2c44d8aa1c2334ca92a14e2aeb98a59f614e618cfa322a6a187d9421669d8b1a8e0b3334f70fb21c2e4668c34dc2cc7d8c32bc31298a3e18654c5f8bb23e4cce10a71c251d394d50f)))
(br 119
(k 9 35 0x282524b68af086a4e53c9491f30a284998db1a61142bcc51a21267d8a734a4dc9089190e26aae8558db4c41fce109998a84849d0d10e89a7206a5acc29372daca8284352945c83f995046a82b099d34a57cbe88b2946d8650a525440a6234a4cd0910d5a45056d0beaba4ecaf96d1021a81c4c509742c228ba21a3dd5105d524294aea3229ec2852961113615210bf22e9485293b6240e245ca54b412d3912f16143418541116316858d12729a82e95d5c4bb0435392f46689d0ea344d29951523145c90a18a2d6578629621662bce113936c3449c90b4d4215710872ac1dc8153410d2946d8bb29e5245748b2fc2ed3329a3ec4d8a709da6a5786da4613132a4a4508d915e52a2e2324a4bd0b314e2546690a0af36cd143c55c3dc930cd4c490890a764bc45cd30d32a444cb90e3137294d10f72ac6d8698b318529cda99525e4ec9ca6617a4a891895272294b10e311645cad93724e1529886da72614688d92fc36c6943890922e529760ea48c6d8ba94a968718af17622c2cca71f634c68a6a1a629e226a893136a52a528e81623085c932344bf1422422fc6c8b31626997d08a2a44bc850932540ba48a263141665e8e60aa272589760e434c42cb14d42eca704593266849a120934a46c91f0ee29c2148e9312264ecf718a1f69a9372425788593b21c2c46289120415e59862a5e074718990bd17221e5f8c51a62293710e26e8489993634436499aa61a67d89794e23a908ab85d92e1fc5389da9e4bc438539c62143989b152166458d91a2858d093710f3024cc38d572fa988baa420ba588998a7aae50c848cd162484a5a521c653d731a133a53d2d07525a4749905fa82584a59694351729414ea48a90f72bc2bccd0f74b4b991f087a9e2bc2bd09262ab885a5e25a438d31571572fd1336d55)
(br 123
(k 9 27 0x17c558498bd12321cb50912bc9785a8bd1668f881a721260ee5594714f43c5a96b0be2628592322c2bc5991356c4c4579da0af4c5171131325248f84b1ca364488c7a1a2bc2bdb70b09132d416a9d8922bc54891272254389761cc54c3b05e8899c256d530ae2c4548952be1cc939660b54ec4eca527251c6c92d15e49c5ea9e22642c909272628c854ce121626424cb32b653c7292713b47442d5f0b51c26693122c2164c89111614143498a6a39422d1907255824d312862546c8a9112204458bd1622644c4ab08152433457a8e29eb5a2e5f82649317a0fe8990313a284468ed3441612949c9763645e85f99a21cba89310a264a70a51c22c53711914f5349697f23e4a43a8953444e43b0a29885d8d60af176a79031122544c88b0b32725399a15e93827906262338930b525c29e5d8932ae3448fa861662ec5391f21c2bca90bb26e2bcb10b313547c9b93338453c87a3a26a12cb689728629c868750ce3f9b618f23a00329449a1a3842a5130a621a2a49493222ed193501796aa388b1175ac8c97e21c1dcdb26617e24ca70913649b8d10869224745399b26a5ac7284f10e40c8c91f2cc49d2f2467185f8a521e29c2f85d29221450845cbf24c2fc670bf25cbe88b90b5ac438af20618c3b8ed25e48c9b)
(br 95
(k 9 31 0x28e8b9492425cc24c589732869d92f24e30c579291570bb25c8485052928e57c9093944c2bd4f06b19c4bd0d13925e58894b0e02f2c52705895558c2389788a34c988711dc5984e4bb21c20c5494e11696834a860a9162a3a6e2124b45c8969c224d0b1a48483a9321348789324225257895122524395391721dc538a7a160fe86937072a2693893a3224e6352d089ae27088787321a9a89c8a725222c498e126e98a3e6d8c787f28e2c4bd12f56c184c511736451c2129b93128e4653b08722cdb830c8b2f4b588ca6a186a49431372d6598a39131c258cdb09d8ee498a494e56c3148c94328e2cc708a70db30c4dd3555c2824e51f16951c2cd3b14e5254f0a49ca504d193b16642d2704ba768e85390b09130c53ca94b414a9393b17563c538b318644d0d10b36455c8e93724e2545389310e42c69a5e25e3022645ac9ca9e3f89528e17a25c25d6b4ec254448b1116278aa8a196a5ac2cd1d1ca13c979471a649853cbd49c262b292928eab84b8d31dc24c9b92929e408848935242545484894a968729370912ec8e949162264a3b1e2ca6c85a84b90614a5d8459222648e93916686a2e718ab)
(k 8 24 0x830619f6242538b323236c7f1a247c47c5f09ca3e4c4399632762448e8e12b660c588c32ec6694b0fb11f36cada5e44c4897a5a5393143b517106484172698c551c2f4930b92741f65e97f4a40ed4bc3b9351b6274d3344ab8b514e4a490a8e4e48195515624c9889b1063148b8fb33474c49cc52262266d98b252464418d130c18a554909f626c89ab60628cd34cad92145cb314b11349cb19232764bcaa9712ae474a39b20d344cbb0a38b514e4dcdb2268f95e131314849270b12e4458b51b23445e9230ee24645d2f16617c9d8c31b644ce30fb0a7224c793711615e5983f9b21dcc297329e56c8f86184dcdb2cc9193b22e50c469a22a44a92f1761a22ec1268c906254508b90bb21c6688d1c250c5489b96661c9d8d944c4d8bd43c1a28f8831622a4598e51c22444d8d918a2f438cd315643d0b)))))
(br 66
(br 103
(br 134
(k 8 22 0x5a8b323e1fc4b9510fb3149310f204474d30af3b43356b0769a6344b591f1641f66686b0ee22d471f69c9410ba5948e93725a2a45e91f0ee2cc4d92a25651cc08e123a25c5a9c60e112aba9470f438c18d2f28628e4bc9d89724c5988b1a61265c8c321e338558816142e44a8c53bc8585c8a125623a708a712b5043b58112b43c4ac6911f1cc5d4cd10f15ea48a69a2256968578a14e4db0558d6156a08b32762563351d06d95e9b857a7242c172998d921e2549b0a8a3ab285c9de51cf7)
(k 9 31 0xa58cd09496a1eec294f0fb51c51d792925947289110f4e49393b0911363844b96b24249a1e204558d124e39461811cb340c6990b1173ec5ad4f1211ee768e31754bd310811663b8db16b21645d371172725acbc9431524a46d8b330a77a9a29253c68849382684614b5b126043bca18db292a08a4a4e1174ac76b224ec9485caf222e9885e89b28e2bc9092a54445d330e1122b2870ae226e51cc308142c6546d0ab0932cce50bd19a30c5d4af2ca6946d8e50929ca5a15f4c46189b15b45cb7850ac621c24ce310352c705b509c96a55d911c5584858db059484c28a890b43c549712f21752cc548bd24236c9f98150c5d5470cd0d14c46d90b3029489c9ca5942d4ef5f425e7d92b26229622e7d83ed1725224271a8654445d2f10e1124a48ba561c64ad3f24c4c459a9e19a7289590f19a40d8526e0913ec4b8a112a4bc909171ca4ac38c7db0a20657854a1ea3895854ac2594c28a130e5e426d4f26e7b85489babe4a4939510fb50c5452b1ee12a988909867682e47b9512622ac1fc6caea498bd2524dca78a10b99265e49895117a55c9d98f2d49f9de17243cdb47409343c538ed29e5d49c92f1c64ac43d8112a21ea59530ed3dd310a6a62a1852d654fc8f8ef1393eca389c92b29e5e4b089510e3347d97528ea88a694b35229c6994f286484a38ef12b3ec9ca521174c48f93927653c938bd14e4dc438ab30629a7b8d31c652c818fb25e51d490ef1f6a08358fb0349c24991f1de26c24c4f0ee29c598bd1522e4a086690249c768956140ce166878a94c44acc310e2727094114e181534fb1debe89b8e542cc5))
(br 119
(k 8 24 0xcd17a4886d4b46c8d311925a26249a564849486693143c334489134e459a2626c879172962264394f1c629c2ccd91024bc1c68b9a642c6d87d91325a4c46992f3344bc598cd1b65c857a42aa87d92924e2e4c50b929a36ce102bd2b3147b8b312247c858d91b6558668d30872263dcbd1291362ac5989ca2e2e46993f26e578698970872cce304a9a6978598d35f44bc3dcaf12c2d4598ba2667d8811a530a918669b68e8599132a2314af9672963847d84b1161ee3145999a1ee1fc62956204698499b212a718ba8e318a295230a718a9784ed5542c3344987f2ea38c4e90b106284408b31c2534468ab36d0d)
(k 9 27 0x8e9a62cc66842c2e4db2ae938931173ecb78b51c610e5e94e19a24e474b18e32324b4a730c0e5165149434db49c6286b29c4a9311a63847f2960e330c4e93b29e3b45e8a914a4b46c8cd15640d21069a4e18c9d8e119a0a734c9997223a558db4bc8985344ad2921a5249d91929633438499a3a4e4989863643b90b152878a78ed1262d44e95726252c4a8bd2b620c4d9291512525544d8a917224c68a261727d84984b9864c4a788311d1864dd2317240c7d84c54d2aa47513127172554870539264d84991a12630ce11552a424c5e4870ae2947d8d134ce311d12244c959031f65988c9131f6668618b51c61c6499553141da3f8b528e3344895b2ae8b826262a5e9089b8389b653c8e8cd1c22f4539172622344d91930a2a45ca1e5792b29e57c3f8e336ca48bd1524ec7086da864a4908668a515639476853cdb4b470965464918978a721c4ed3112345c4b493a161b64ec8c859a4e38495963272216a0866a8e1b6979312421fc9191d4dc3344dcaf116284b293b15242c70a1e2464d8439b228e898c53dc1292bc2cc9911a24cdb17a21c1b5030bd6d429d951523b43b45caca2ca728858af554434418b32623f8688671ca3b44188b11a42c548872ca2e470a1e2a2594ba95625c3b4c51f63651f)))
(br 103
(k 9 33 0x5e51d3024fd510fe42cb189108ca561c68689b3024b4408ef1f6a6870a82584244a0aba0a70dc17250c449b629c6189baa245c7b90351c5350f10d29ab183a8c0972228869421c6137534a886e8e811c85a5a8f8a390d504434a6a7e27e7daca0ea5343ed1d26e8487b87b9b22fc588ed0bf0dab5a722720a11fc86aea1f6364699615b4c29952d62727091930255c9986d1525042bd2d1362a25aca091925a1cc6d8579b26688ca1e4a88fa521192cc9d8bf25e5e4ae8a128249c4ad2920611d2564dd974e411d1f1290fe3850f0bd24e1fd0d0a13ec36cef07f4244a50b15210d3bc5c51919a2724646186192e938a391f4a41fd0f1292a443d0b1093856b14d10347450c48a321c69b8ab04747c465791de2122bd0d06d9c21fca1a1e2fa3b45c9293ec2450b0bf21a54a7e5a823a7d90327647c9b89d1b63dc8c95e2e4545810ca504ae92925a2f4598c3032114b690f0af0b4d121eb69732664e4489852c262c9b9431812cc5092d1b20d143c5a9412bc5395b0714ac1c4f711940c58462ccd1692449b96d49c0b34650f30c05a504af2a41ac7f11934c12e5789d9724bc9b93338c34cef05097258d0b0cd27e7d84ac24d0f47c3f8ef26e1412d46b1a623e588879423ec43c40d1f1f63bc971521f6618ab14323e5f82e450ad686840d6b23e9c84e8fb0c343c6d95b24e40c779374fc2a44e8b52cc30c0dcb32d6489c219530e2a4668f72668689fa86186c092d1222567d8579a221a6c8388fb43c58486a6e8ea6a16625643c4090e36c2f848a9e2964dc97a1223e4984990926c0e259a861665589da3217a6189b91f334e5)
(br 119
(k 8 26 0x36c688d917236c5a99a1ee4a87f14e244254bd14216a5c887916172438689b21b67189b11d48c968232669b64e4aa8a110e434ad87f14e49c8e8912829a8244688d924caf89b3ec26c3aa2e57825ca74bc36d0b08e9510ba4248591925a4a4871622a4488578e22744688b1024d46d9662ac22e9984b517364a888ea26574a689999a12638d090b10a52f5292321f69a9a60752042743b92b21e22e5794a174aa85790e117554ae9512324e4b51412d69a850c598814ec5c4e31b28588592908eaa24a496891294bd0cd13f10d5548798f10e59c344a8a6a2a28ca761669687f1a626c425291434e44749c8a0a5246513117136958868a52264ac4a95612e434718d3216979261415442c5391554a49b849a1e26a4e8a71354649690b36cbf)
(br 95
(k 9 28 0x2944b55d0b34d4d324e58d0b2724ac8e869a26186a1889a524348f90f08191908e8690311667cb08d90fe43c9342c8f8af2563849491327221a8e83849323a0d4a79272cc22d5f12d23a20c1b9291265e44ad1912744c294b30b19228595626e504969362524ec4350b136328598969062164993b102126a39032528b9ee23a0e154c8ba564e49393f26e47c848548b51669d90f0869268987ba160f742d472aa4bc42c872542444747f04388345c51c932d66988ba561a697869a261174e4e1070926868294872a493886a6a13551c9f92725e8c84dd0924e2768c92942c54486894a8e21a9c870a6a464ab84b8832721fc4e49157442c949a12d651d5530ce312b2ba23e51d3912e58c53d2f2764dc434e113b49c698aa9520654349d0aba4e2a52d0472165384a8818ea2d43f9620a92a62744587547c9f92d28e49c555134a44ec95857a264e44a93721a3850f09107f2944b50d16a38519070a6e256878708baa328f870b02274384a91a634a3f90314e1c63443454716659c94a4e23e8592f4d4db)
(k 8 40 0xaa962574b089d26e504848ed21a0be718a891715555c948e325a4bc4e8d10e322e4fc868819f65c9330cd3641867d8be27e4994e2545487189492e5e91306890314a2c4ab8589f64bc4586b14226d2710e0fe12468972364aa88d0d93340e330c3f8a11623b46c92f10e40ca08910d6938b92d430c3ecb145c2d4bd1510d31fc849191f65049a8db1232d46c87525a55c6692a57819a588e5122938b50a73648b8ed26655836c9a8fb0e3254aa95e0fc36c5f22624c818b11da4ccb310d12945ca1a160b94ac5897910e19ca18579224e4728539061fc5082bcbd38c8e8d90db2cc26d133dc2323342b8bd2bc4351311a15e438ab1c23944182393529c8483fa162a46c8971f68f88992b4a4b789d19a55cb09392aa26aa88ed266226868898fe3dcb99371423843594f23e2341cc9536c254d10891a22cc7b8ee1ee5c866a5e50c8b8b08af3ec5e8a715226c1fcd924642d0f))))))))))
(br 91
(br 151
(br 143
(k 9 32 0x5ec4242f51d2aa99894872a664e4a09552627b84726e15a4244b4e128e4d47291d48c48c70884a66868bf8848c518e779312aa2b47291d52c1ee848e550c1761468c93521a3bcaa9ee10d3dd4326e1dd770919ee2ecab1712724248ea9e23a51c7294126a4e49690e1234648e90d2aa5784253333c16d1717eac9512ea4a490852d594b49e8999762b4a39392aa0e6d985eade574232998be60ca08999394345647baee0e14ccaaaae23a52c728b911e22e3da9e11d52c8708ea9654d3138c45c5d93d15e4d42a85f0d21cc1da8c972176918689172ac38d4f12326a708cd1192469988ba8624684871aaa1325f97b19eb1828c62c772722644288e9b69997b13e1b63d86da962465596f10e2bcd70669633bc5788e8e33dcbd89e9234243585a9311da33c9c94315a394a08c52aa4cc669091ae5754b17e45c9310d1171c4970b19730ab4653326e4e428d4b17e2bd5b0bb1b61b64f4d12ba2e42ed231263942ecc522e2665e955117296678e326a7d89e81c59d31428d2926226e9c9990bb1954f5511512144c4b51da19d2d44f5954743f8ae8991522147689d27a474db05a8ed12e4244259555caf1092fc2a26284ba662949894710955c8e8db13d214d599908eb2a578a88bb15e424b51da7d85453338c6244e47d9375455513127a54c86aea0e32baa882d4674e4849570d763463c62a7a212ba85d95e2662b67794f2a6aa8849da1c65ecad97eb181569cac64244250d2524f42ecc51752bcad98e8982d8a192e28c55d2315653c4244ba2621c48c849f614631cb91315bc28d4b0db3945f813ea5a622e4968672427182e5310bd425470e533d0b)
(br 150
(k 9 30 0x1393dca1a1a56c266266a2a1a57cbb17e1ee718ad063aea51ca594d36a50ca78d3464334564a69de474699412aa5dca290965410a53a42147464ae843ace35ca1963312484578bf1a6514a09514d4464a78bf36a484ad8e32aa94871514d298929e4d4aa97510a2b25c4aa8bd2bc4c871a7210a5146d09d2aaa391d1712f2a18ed2a214a94815e869a62f4768cf2a254c6695928e55c5694323aa58869952aa4d4ad97723a51884b22484fb1333945d44354728250ca68ad195424b18e51ae938434a315e34c848d74dc2bcaa90d17e21a67824cfb56c6c857aae1f63396b0d949c54cad9554dc554ef0e64fc638869ee1aeb187194d46451415eaa94f2ba5d44d8cd1da7d98b13a31c6c8ab21a3bc7b95b52c564b39454cd170caa1a1766b8e328a364a79351ee2b4b191d2725447292148c5d47295526648ca2a7a18e3445395b1de334999231564fc5f8d32c62ce29c9b8d31ca8c8cf1593dc574872ee2ec4654327a2862f46993d0b252c718d12b627c4e8b93ec27cb3a4e10d49caa9432e258c8c93d1ca338398bb1f65689193d4250b)
(br 171
(br 113
(k 8 20 0x19e5c937564988464e545ca288c976216a79231f65c45149fa1a0c72ec2ed1717e4dc27d4b1b62ac28cfb24e70849d0d13e5781ca8ba629c8989272b4654a282044e96a5d8ac94a4f43b4950ab5d45c8a28d2a722b49492726607cad96331c4cc8b8b51da51cba98a0db17a4f46888716229499a722397645c4c89515e1fc358c51726bc518872a224d5502ed3f2b21a4498b92622bd732a24e45193e0a31245c8731264fcbf0aaa725453713742c5349b93d46513)
(k 9 41 0x42ca989308e4a4af84a49727c569ab09e19ca38d70e67788eb0e71c54885ab257c13e4745097328d7b2725149f81453f3bc94ae6574eb9af10e57cd595138e2a4769872b2344858772ec1de5dab61fc2ecaf1330494244c92917a3644b8309761325284c9092a4a29590c52d435ca293314a9c8d12162b43f9568984250b16c42cf710b4840894f4ab28a5ecada4e0ef42c4387f2a657c9892124e538b08f70bb23a4e56726658ca68d10ee4644cd7314e56c7292715e4fca993145c39444cc395d14e2749a9210a942c9890d0b645c478f715e56c72976a7856c8e9561eca78772661fc4789f1ca0a13bca09351a25543bd3d21a1dc3d88f26256ca78ed1ca5d85b10e2bcaf92722e63816a23d332ec6b99e1321daaa8a51ca4d42750d2323346290914627c264772622f45a9171a229c67a1e2269b851d132b64848e90d1623948c8b52663449a85b29e4dc6390b14e918998f752c0eea99310a33bc8686ba4e48c2bc348b510d42c2697528e544768a51c21da428a10b51c2514848b910aac95506731c2aa214674a43b49490910a54a2626e65ca393124642c77b3608535c3597515e4cd6f10b21a7b9b609311e6b9370a89ae4244991d1dc3d82ed7b16a23cdb89733c24cab18f19e278b99b608795e11cc88e11ae9e93114a4dd5310959c9992321630e2b657a4219a2165d86719e35c57a9e19a4749095b12e3b46288511e42c578bd21e938848a33bc24c1266ba3a5043154d12e18a5a85126210e688ac8b12164ccef2ba1272bd0d0930cea28ac9b621e4c49d0b518a294a79411c54e4b895d2164cca2b6223a274a09315d418a778af2661fc4e8db4242ecba8af2a443c24d1d2f5130cf216314a291321e52c7792745cfb05a90f1b6898ab13a4848690909a1a49f89717a21c2586b0b61fc6794b1ca45cbf))
(br 185
(br 108
(k 7 27 0x1761cc8b933434e317e4f49b8ba9a635d3f0ce28a7789d13d4cc8688514549c434af0af5d49b85692e2fc14a688af0e61944789c9ae22435d0d17545c25cbf34c2b45d8af13a4dc768bf0bf4349b13928245c9898a09b1a62ed390ad2acc704e5332821998714625c5f8999a626476aaa8982fc548935146b9333223145a95324e28a9889d27e5349b8ef4a43bc6689b3dc47543071a1aa5893a6a1132462648b96335d0f0d348434ccf)
(br 94
(k 8 25 0x8ca6627a8e93128a18a869531321de9187b96a2666393717e14515e699da28a94869a4e29c34d4319e45c0c74cc5d4d344c5c9592de4fca19311ee0c54fd190c543444c9f9da22e93862a462aa0b2ba8c54f456c559ca18716a4cc9f8c724e898671ca3dc62a8a71838d2952c48c948bf24e5145d8ed484226778bf26e4c4a594321a33c8e8f71da49cba91716a314568e524684891a1e2d24249190d1753142ec69a523b434d17071b1a9388791d29a2a4388e50ca554429234f40ee5d8af2f634d13117484fb)
(br 80
(k 9 26 0x1451f69c94714e5c4b194315a3945d8d71b63bc25c50c09aa2a1a7d9591da49c38d1710d3dc4fd3147490845d310f734c518bb1b65155d0344fb1de36cb18a71aea28a298a5a47188ba7249c908852e29487787d90d1ec4cd1714534c34d831173954d1312721ec3989314635ca58e52424cc5d87d9a6ad83ecb118a2753507098e3145c8a912e2bc6993528a28c8e8a71ae36d55095176534569831723446389b18a35c315294f445c719214dc2de4e4909f636c638f748c3445dccf10e49c5793f2c639439867a6e1953ec9f9632522947293735c15e5d98a1431ca35ccc9f6435af0db5542ec72ab61f624ca70cf1b65ac539292b62945a91726e26c6895518a1ccb1a6231c7b86d89e9ae21d2343c15651cbb27a3845886310e09e6b85d8ce1529486b93a10e4a45889d1da4989998a0d118a474768662bc6645597610e9193738c4cc93a2e1b64c835cbb1c65d44fc9d13948c6886395e4dc4a4970f61768792760c4ccc185da1e212ac91715225c578db0f65d44f5273ec25435d4510e2ba4c8549f634427c76aea1325285da1228a2ec4b8b129a4cc5197b4a48b89d09c8d62acc734d13)
(k 9 29 0x4cc2f850d0f21ca589f27e34c5383150959c3d96b10f56c54cd321263ca985e17c4a48f10950c43d7b06159c4353f0e527e6789f35c27a5db1613d2e25d9310be2643da4658c4f44251d3bc0c5424ad8b93ec8e8870ce58c9f94b14e34cb39560d73ed211634643ec539192861f6949333161dc478b518a3bcad93145c424c712323a2acf717e18e1ee8e9c610d2322b5710bb4a433d1d172176a68768e318c4c89710e2ac7b9170d62fc6994b1cc0ca5d94121a58cad9212623b4c182ecfb4a4a58b91a24644c8ab0cd33c5f87798e2142ecf70c738c8b9361f628a3ecd718e5d431c7d98a45c4fcb50fb3442eced13913e51c534634952728691718e2144b83154d4a45643d855afe58d4513d5544fd1d0c7465330d72aa314c49192d626cb1a1e2fc4fce344c2123450f0ed13f2d45589d21227a2b4952722c49489fa3a2ea3b4a51952ec12ed28b543c21c36d8916aaa89f90f28262a2648415d4b07b33c31c6ba2e1ae22e878772124f4af98729e59c6d89c94b54c24d6f04f5ec1ae8794649c56d230cf38c43423d291da38c678b91124d4d311722648c938e326aa082ed5523a34d213ec26c474e33dcaf))))
(br 108
(k 9 41 0x5147793113329e49c568c52d2584ae93917e274a684ca1a4dca894b15e7195513f1332942667189997626634c3988510e2657908ea666ba8a63434a52ab651c1a68e94711e2fc6b8cc93917e584479561ec5d8535444dc698e321a2fc5d94f0aaaa8544bc9a2274aaa6233a1a25d89b3b44e4c544c09b60cac8af19a214bd96b674a394b1ae56caa93311349cca89d29a5e476943504629a65d8a713e2b45f96b3165dcb897f2a6654d289b1de5bc9393f2662759d29656c669311ae2bcb1869aaa1a69b866a9a948b5842a1a34cf70b7a5244cd5898aa24cc34d0d29615a7b84ca4649ca3a1621623a4a4688c52822fc4989d2d63344d9311462bc638ef44ca69531ee49c38ca78ef2b44a55b0ef52c38c9f14529649ca79ae1de42d371315441ae8991714e26c988ef29656d3909b11d2728990b4cd8f06122e38c98a421c657cc78519a248ca594d0e342c4fd0d13a22662833a4e21a7b88e90e1c6344af1132162eccd1312269488597e0ef4c45f96127221c9391d1c62bd211134dcb50d710b48c90a6a2a20d71ec38c4ccd32ad452b64c42f55518f1323284e93651c3b4ad1392ec62a7a1131326b8ed16a63c688bd14e4dc5f8c743c42ccf)
(k 9 32 0x2d48b89ea525046288f2ce3124c4768c54e4b78ba8c52cea3865462a268492117b4dc4dd4b2a21a6ad84a8a511334cbd8e52121ca9e8cf85d8d6628b516749c4f57513d24e4756f0a9a1e475511552a6909f604aad213687a268c93515b11734c8c89726a28ca98baa9a51c4c8b50991c26d8ab4341fca38c522e638898bb26a27ca58e52a2484569c608ea32719ee21a4f48e95b2261092ecfb15e4fca58478fb12a1da8689910a24ca890b2ea11c4a49f1ee6981dcbb19c42c8495a2121f6859ca06b34d391131ca9b844c7d976988698fb49c4cc85a4213d3bc868c529e2b423c7f1ee2d4768770ef26cc710b22634d1910b2fc4f445d2911e4645798b26212a514ab13616c4ccf70699da8685598a2fc9b85d91948428a7b9de1eea8855a4e1ee4754b1173ec27c9091921a4f44dce50ce859c61265447d88f10e2bd1313f1a2949760498675449f9de9984a4bb2c6a085a85d94a2681f65da62918254ef2b450c8e8fe4dc45c949da1c221ca70d348423a7d9ca49c34aa89954642ecf70bb4343dc388949de6288597e24615a7798e1174c41ac9889b1768e8c72de19c515371134fca18264a5464544ad0d31764cced0ab176578a79193dc45c9513316a5052324e2624a426551394464c509b98a4a4768b515e9088989f98e34cb88871ca49d0b15d0af49c569f60ef31476a1a71856462ac64cc9f92317534c9b8315172de2d4c714e0b51a289a624843150d1173dc4c4ed1ca9c85090b14524c948350fb3949b8a89295745147294e1cabe84e4bb0fe2bc72937314474bf0a95d47687da9a2165a87798e23a868779ee84b3a1f64c427a7dab60e2a18a70fe2143d9630e652c3ed0b2323949b88598e2fc91a1e33cbd))))))
(br 171
(br 125
(br 135
(k 8 32 0x58ca7a3e53ca59792de5f4898a6843aa69e88995557d2114d0c44c8ac9c25c444d392b62f4ae9651351862f44996514e988a99132c6c38aca8a29a4d46b9312be514b295b2b22f44c9ca13aa38a983894d2c29a9ab33c4d447cdb19c44c709531da3945994d28a30c6b8b954442cac8acaa628cce97130a4c46194d28a848909632be51d4321a13d03733c668c30ee3bcaf2de53ca1947099394a28a79435442c4a78cf4e451c6708729c33d090cf13d284d114728652c898a3186395311372f42126d9471de544b893914627a4dc9c932146af8bd1ca8f8898d885153d44d5328651ca79768e89889d2b2394a5a2e0852cc13428cd11322bc2bcb913730c89889a9a14a589b631454430d091ca278619c213a314bd88318629c9a9ae1ae478a1a2e2f527)
(br 132
(k 8 26 0xef28e31d3315a1de4b8e52ee12c4396f2be53c4e8af26229c4352d12338c2b29c965106639972a24ccbc94f2c6918254992729e94703899a2858913d18e555750a098e4e4a58ef28e29ca889513a2d4548932b429c4e8c74b44dcb90510c72ad3113d2aa2caac89689551cd113d2f4504859472624ba3e246618998998ef25a518a728a4f4d711f33c27a34e2cd392aa112968e128e25ca59370a52e51f17a23e498d70b533ca18c34742826d84c94d38ca894714d30c2948921a1864e83ba1644c628478c32c6474689c94f451c568674b4294348a10ce2b4334d10ad2bc8e92a18a5e86289d35d27)
(k 9 28 0x5d41ae90aa650cb894f14b4dc35d27127594ad93335624e24ec28b1a662ec35d530b153cad8c726ea6898b0e2c6ac86d94113154d391391451aea98a32e257d510a8a724cd471a72662bc6713148c47c2a28fa7212619cd726e5546d95f15f3b454d4b28a26e4b863cafa7a4c57511f31c9988fa9e8e898857867989334618e114f21c589470bb61431d2716719c1065d9593bc5654b0bb296aaa5a24ea19692c21fc2ed1314f25a2c6b29911c630c938b2a86514b088eb0e554595310aaa3e8985084c99a1c65895929672a7224e44c8f92ead8c2968851522d4ae99130e5d4a58a695e31c504e314e22630d3912d33c56c9d2c22e60c271a620a52ec4b962226768aa95d50c5bca2a4e2628ea428b93513329e4e45289d2de57c918e30fe4dc28c57d27282294aa93928a5dcc39352a62668e8a2a462a42d86ac932ec44c3f89e266b78a88bb2ea4dd4f35c4c45453324e4789c92745c314ba98e2a21ae9b95b12e504988d117a2ec7791718e38caf04caa22c45797513a254cf08ba9e33c9a94b2865442e25da6649c31d392aa4dc51a5a868938a51a223c0e3395272b2638a315122e5d8ef13552ca18ac9274cc4d52311f4dc39431c77ac65549984f11e50ca2a5a2c649cac93d16a5449b92326a6189a871a3e338274ef2ea67c5a98724649d131852f250c9188f2de4ccb08cd2aa44d4704b4ef3346391729a4dc478b94344b42ed1f33d0b)))
(br 113
(br 133
(k 8 32 0x4fc27d1f0963bc9e9352a212e9488511327a5194329613e5492d2464dc47d2704692e2143f8991524d45a91914a4b4ae8813942a49391751c25c9d0a3252146849270b621cd10b9226424cd98d1de5c4b195528e20c4b8d224e6d8398a524e6c84a42e8852c2534c52b245c6c95128a4d4a190d23248c968db28e26a6887f27e3388c84ba7e4d4969232de10e9b8ef30c27a3f8972125684a4b894724212e6184b0f666c9a87325a28c8c88f9b6172a588cb0e0992345ca464349f3165dc4383f90e66cc087b34a8f89f0ce594ba98717230c9f8d917a48cb886510a36ca597722e22e9095a2129389a840a7e21cbf92d27a19c49d9b58c4a4a093d10a14c568b90b310e618b50a226ea697117a4642466d92718650c5194b2f24649908745ce50ad0ad44cef31c1ca0d640a12514b894f08767c1b96f10a574c496126a45c908b91de1ccad94321a464cf)
(br 137
(k 9 35 0x8f8c709f4245193312e67ca68b99ee5643394518a23ea3ad604fa3e51c972f654c7bb063bcbf92729e0bd12e534a79b715654d6b28e3d93f063a125144e92711e53c779751ee4fcb1893316c79870ad3640c70ee58cbf8ef29e1ec332a65ed731191474a419d312b24b93f24e61c9b9a213e12e5d4b194f5ac4e8bd24e1a2558f730e2a46c84b98e4fd170156578435ac7087312e6ac999de1fcbd89e9552123148693347c0b95ad1f31e23c558f606b51cd107b53c2bd3f1ee156938948aaa6253cb88ad23e2a41b2bda822f4638730ef4cca393f45c830498b128e2945e84f9464f43dca910e07127a8f8d24dc938f63644e93f3561dc3397e2d69185782bc56b4a484a6956554a28a6a1238454c7b12321c2e28f8e626e2643daf62e661d4707f2fc5ac9f17f0b53bc4f51f24e0b29b95518e0ee5f9469c8a387b1472bc9f9ab2726184dcc72a6274a38970c72bc47894b0e29e2bc56a4613e3f830d3724653d2714d10e0bcbf94f24249c8310921a5549f8b92b22a4909272665444ea3e24e3d84b95611f2bcef054a4e5f9b62662ac5f98327a2bc4a54729e49c6192327e31d5b11f29e1c22628ba7e4f4688a790e19c20c731174844fd231293b45353308faa6a887086908d3065e9231b2545470b50552944398736c1cc3b89c94a3447686222e618515171da5542294d1c24f44c50d29e6ac53c45c674a44e51f173484485230732a4a10c526630c9d08324654c1845497a2d4604a106118a398399a24f45554f3dc3bc619551ee48c6895e5d8949892323bcac9311464849b8b918649c4182952926220c30d550ad2648695e242534a99334e415e9c9560654c57506b1335c4a28a2afe5545494f17e8495b24661d4b)
(k 9 30 0x8c8358a5a8e2648685b055a323d9232f636c5da3e11947d7711f5c45c54f057a3e7286890e51448c55876a1a9394d1710a7394a38af2823444c8db28a2325d94d10e53cf70bd1c2514538d11323bcad9712c2534438cf24e9b899aaa1669c8ad12d0ee5549e8554439ee25c9ea522bc0b6688e109528c5a86d98e274b18c49755cc13a2557b1c25689492e16a594ab043851314aa9062651f08f90e5c8418a39a253456a4e4e4db146254ba9272a250ca393d12e4fcb198b2c25549994f0c54c447d4b156514ac94d3942824a4598950f649c348e133621cb387f2868f89712736c4e53f1433dcbf04a55525a564c28e529e5756b24e514a68ef4dc1274f44689d16a60476985296d89752a24dcc49592c25c4a09392fa272ae89e8aa28e8694d28a4b4cf42426a9194327e2ecc30569430bd394f7186246465270ad3641ec4c4ab2744c5330bd10a314688cf186384b18b626639884945156b884194f266aa83944c52156ccd91931c56c1ecf7266a384b4aa9593dc99a3e15a4ccef0c74342ac6ca720f756c8f9b333e48ca79091864fc1ecc727c30c58cf719c51484872a7e266b18e115b53c6c83852131d6b0399725144848c96758ca08a2b164a42b4e117b49c1ed4f0e550c162729861c24a8728ab21c86898a124b85294f04f50c2f46291e27472891a7e1fc4f9870709ee274ef2325343649691930c58c970479863584e5432c43dd0d0f72ac4b4952ed17)))
(br 109
(br 133
(k 8 23 0x56a6ebf884a26266aa96309e4f44194311e21ca787792e26e9f8868fe1dea386690d2127b84e89721a49ca112d0ad30ce503593e19c3b89491e394c713f0ad4b48693314a25c9188718e5d8b192713d4848699e1274dc9190914f3bd0f06387290f21cbb92d172848d106e51c5685689aa7a44c9690d18e51d2710f0a24b4731270cd27e878a9286a7850c89a525d8a993f10f424bb8a728e554a18b312344c5d8d20d1424898ad0994d48692a212ac8ed0e5176b884253d2ba4b46394f2e250c398b92b24d45d90d33d1f)
(k 9 36 0x1314746387b84b0e61ee34a9c94a5949e88e90e1ee21c4c93717e5aca5aaa27a5787797635c2ec6c51d17e4f463aa6282988ad47c19e2ec9ca3ea394d1391de50c2867baaa949631864849389c83490d49c2bd3d0953bc282c2976242ba876a1221aa883f8559769983446b2662cc558831723347790a266484ae93d2a24c435d0916a30c19d2927415e9ea7e18621468ab227232a5d9421de57d431092662ec4295213a2c45d88325250c344a11861fc5492e15e58c2953f156424939852ea638bf04e55531c9086117254426412441a7a6b85aaba344484bb1624cc20c20c874fc57449ca8abe2149d0cd15531cac8d1166574224ae8e62753707326627a5d9561524c4948b53b44e44e5511568689f9512664dd1d09f8fe5fa3e8984e43ba1211f4e4bb0bb544b192d2422424e90d1132c4598a0a9e10e53889a522264289fa6e49c99a460a130e4f435d291da4dc93842aa224ebaa26252848bf29629c6792d1eea285a93329e49c918a1a3a9a8e515f254bb96b3025c4b48a50ee57472b624d44d58929a2644a59d28a4e433d370ed1375e527068a7a4744b8bb24e4188e8d8a127783351f1a27b82eca88ed4f49c8ad24ec884d51f11f4a48496a11f2d4e111f1a25149c838ab28686b9275843b49ea4227e4dcc308f8b6152398c309e25c7297e27abe88f8a31ae1ae7687311e2ccae9452aa29e47cac9ee1524190d0b9a6e8e89e9861ee9889e9271662aaa393129a35c67850a8a30d090bf077274424b329e2c4618f73954b14f0d7594428ad0e1224be92123a2e69c94511f2ec8689c96a21aa388fb0a16a588c32c2918142358ef246a98cf1ae53c988f758c10eac94f24e434a28af0a1534af861112159474ed13221a288caa12274565212aa14d3b4848b52e257c70b0a15d564d883b9c298863c671b12bd290bb252424a90b10892f65a89d28a13c4b97e16a3b46b9092621dc548a12b22fd6344d0f))
(br 123
(br 133
(k 8 27 0x52a662521ccbb44c0a76bc55a525bc7795522e51ccd13316c484669721550d153d2913d5fcc69192c621c6794d1723944f94761c29e99b362525994344c3084b3665941cc930ef5dc438cf0ad4f4b095328e2e44a4e552c2e453ccd43c4cca30831ca33c668bb14243c6c8ef56444cae93321e26672a462421de5d93317227ca38e533652c9196150428a6696129a2ac5995b2b233c4393d2aa53d3502649318e3651329e284678bd0ce5dcd79871565145da1a0a290a668731760ab2eca52aa4f44392315a96889856a52166418c51462ce918cf21e53d09)
(br 45
(k 7 21 0x2f48e8731268c95527e19a52ca189947c5c8919464f44c50d17716748d0909f15a24c4a8a313a778848b99232ccbf8cf2864f5631172c62e4b09772b6878ad84fa62176478a112614c7790911f52c2ccad27a214e111714e4388b95e1caa78398215190d647c9c9094cc4393f0813145e90d18e28c578ef176558bf)
(br 137
(k 9 29 0x23e4e4a294129a4c4a19191de23e8ba964fc878505532d42cca914b2bc296a991734a544a19932c662cb99b221e15a1de87aa66cc8b93f15e23d8f0a593d24c869430ad4c490af62fe58d4704991f52c4194327e4c490b5e08d344338a92aa27c5cabe1262bc4787f05e5e8a598a28e43ca317356c45c988bf21228a9193d1da5049c8569a23bc2b45e88712a0d943ca523a2845489d2cc48d5b0ce0860d49f0d931406e344931523145f90623e56cb09190e14f4a19312f6474418af0bd48c4394619a3448b8a92b62d4c594710623a51a663d85845858d45c5355b2f25acc18532524f44e50924623a5286c8848e6ae85ad391064fd4f02299a4246c95a18ebc86d2c261c33a3a53c8b844a7223c2989528248c294ad17e4c858c63a2e17e45cb599a32ea0923212a286c9da0c70ce2f444ac62b46296a22e252a28532ba424768ad1395349f923232b889f8c5ac64a4c7877afe5c4a893921253ca09832a6e185fd6516a6ac949412a253cc18a0a4248c9eb2616b4f498961042a7a56abe05e5fc8c94f27e2b42cd5f1069984c8a6a822fcc785fa520c2988ed16a4cc3395f28c4746688f063a2e4197f1522743345f95a5d4334b90bf2543b4bd043a3a334b506b1de6285097921a5fcac9412663148fa9ea595615a0e6508638a12d4514d112a1426285f0d1119314af12918e5282d46512a14c559312e6544bc9552be2a657caaa823451f11f4f40d1534569262bcaa96130a50c47449a32434345390d10d45553d3344a4bd9ab53cbb)
(k 8 32 0x8e9311cc77877b162e4a295b14b12c50d6310e15f2cc19e5991e544b88bd2ac7698b31a52cb29290c2aa69695d2fe314728d147c1ec9f28651c0e22b51f2ec52cef46452d550ad10a2e447a7a29631c548d11192e50d07b17206c9091f08517a4349096329a2b4ab53c334629551723947787f10652c4f8d622e5786382b44e8c72946797518a598932ca254368bd1522bca28b5424232918a7286554c593d2b651c258b91de1aca30bb286176439632e6878bf))))
(br 99
(k 7 31 0x12e28e419292122bc4c85798616ac3851a9656c54c5d95610a364ad44c2585b0f619a4cc258990ab29452cc30c319a568a2a522e484a160cd20c3091919e4d49690d18642cb3094a2629a5590d0962ec9986727e1ec9a94b25a9ca264f4a29352aa4a44494d21a63c90846a8e2d65999b2ee57ca192d2b633c2d87b2128e9de2169b8870cd39425d4f0b349c8b923)
(br 73
(k 9 32 0x9890d2d62ec7698f2324f4a68a30534af1313b4aa9335ac338cb8fe4849e97f08e95e8f855a4650c8787728a1865d8b3061a461ad3f44c4f4768a34d44cc0aa2745a85b334bb21a0e68f80492e19a4c85d97a2165c85da8a16350d0f1134c41ac99a3a2666b844ca197616c3588991911c4291d2122642864a50b43c9885c50b28c3d98604ba264fcb18c34cce108519a59887ab623a57853494a260f62ed3326a1ccb184b21a4b4cd95b60c4a4e1b1e09893d47c56a2620cc79830e62ecab3bc4a42d8bb21e594ac93928260ca68bd21a2ac438e115e4c48e94b26648d77047c4c89543c6b9de23eb187b1662ac968bb10e3943f8e115e4e48691d24248c9894b0ef2ba3649c868a7a46490923252594a58a588f956194a29323142bc428a33b42ec8e8ed1ec28c9ca1216a2ecad05a9de20cc31390c55142ed652122d635835a966144a92316a8783b49496b43c8494103b52c4c8831fc2ed0b44c42c948d70ef4353354c0d7ae25d50b28a4f4aa90d1ae779730fe60c5e88715e424948e123a4c4a591f0c35148686713a2547096514d2d45550f1876ac6ac9f2ecb585a90f28c4cd0906b52c35c30a3e1725e8d11331fc5342ecc31a22d4a58872bc56c8793212120d0b44c28c8791f12c176858bd2624a48e8a70fe56cb994b14343c5b09f48c4ba8e0a312a154308b115325c3f89927e275131ca2d43597e21a6784253342c9891923a4e46194510b1a716233976176bd899b5612e2d8e1a420f65795b1332d6b98b3139242424ab0b518a4e85592a5d42ad2d3bc438bf21e3943f93f29648d17)
(br 95
(k 5 24 0x3b8d9162134bd87f1863bc4f93f44c3591926e1a47290917a4b42d8b312e33c8b90f)
(br 119
(k 9 29 0x4644b51716a47445c5a9552e65845189f92a3149e9512eca689fa6a22eada662968794f15e2ac18a4f4c30ee2f415e628a91623d91f0e61212bc428b517a27a25cc528a558559b211730d5b0d59569f839a6613d15d424c513d4cc3451d0848d62f4950d92ba5a89e98618a2a29990923a54d4d04f4c33152907b554294628b52c4a34c4908d928632aa291f1475049e95d27247451c57d336ccad85a9396ac948948ce0c23d85a91d61c2d4ab0b527450ca893f30c2d4669a226211e618d12aa2a4af29e28e61cb18b1a8a6ac4e93345cbb44c2ec07b4cca30ab2ec4e517133614194b344ca78d2a324d453d2d4344cc4ccc5152544678891b22d49f8af12e5ed37096819a39906aa8a509e2a4b30b30954248ba1e26e2b28c89480aa7a535092424b443ca51724d4a310f13e2d48b90d2324849a889ab253d7f0a518616c8795a1062328f95b2aa53489851b0e45c5c89f09543ca7ac625a29a4f5212664242651f17a45d471192522845886708644c2da7e19a25c8ba8a15a558618998d128a2c4535171864191f1132ac4cd0d13d4d44e861a5a13e2d90f12a1195349492d19e45c4e88ba3e16a4b8a7a1e514cd2ed0b)
(k 8 29 0x49c49c51a1e484a189709a96658d1f11e1dd0b27e23e5d887ab6166a2866a9e14147cab10f2e42ac5d9274642ed0d262384579472724740bb4f4c319a28c4254b19e1ac7694d15e1dc4c84c4ed10a2828f88fa1a4649c85d447d095048cb0a1453b54d0b14a48e828d4157449c3b4bb50c14284a4627a246848c19da338356a19761b2a589f30c424398852ca5341cc429564745192910614c329232a449c57c398a313d47cab0878d6598d5a46326c18b11061fcbd9431864c85da660f630c49c5d8c354ca193313e4fc84a8e24e076a98952bc3289eabe364548a1232519972a260c338c28d924e514a896630aa388f8af8d699855ace30a1325793e23c4dd0f0d930d6b44c52c4b1230a747c7693d16c48c47d4126a4f4c78c7ad64fc6c4c311f27ea189196653c19ca72664dcb78cf2eead92d35c2ed17)))))))))
(br 156
(br 135
(br 94
(k 7 21 0xa3136c2a26384f70f72546284aa1212a418ed123226498898e11fc3dd3f1091425d87b8a52bc314cf0778f72ecb594b0fe19c59a8a2262265d96a04d88744c998a73dcc297b2d652cc794d2624dd650f727e4848baaa046a2621c4d90914a2b4514d1093264598a72967b9271c24dc9891614a26cbf)
(br 143
(k 8 25 0x1ee26a578389654255f23a2464746b90e0ef28d470af88b0a25bc5a9513ec588bb19a35c7ba521623445d94f26666ca38b50333ec5998344c246b28b52aa3ec990c726a7085197e113424309772662d458959262384768fb19a2465389fb063dc4c8bf1664987d859916424cf15d2ca9f8af33266c50a26384af868a7a434aa8899622ba7b83446552c554ed19e264335330654d414631c8b3ec25257cac9652aa4f4468d71dac18cf1c2264509af4242d5510e10a7976898528922cc518418a331c998510692543eced0a133c44cb108b35c7b0772fcdb)
(br 108
(k 6 19 0x2ca2aa528f706518649aca5642866b94a6144d8cb98e53c68a262ee4c4a794d314314429de1ee1ee629552ca0f7215134cc3dc4596b29c35c9891d19a2bc7690d1335546394d2b25d877a6a2265a8cf)
(br 89
(k 4 11 0x424519427b8c31da2b4588c50aa544458cd)
(k 9 31 0x1975341f6a6b0a10a24894a7a15a7b85a9da16acd85a9862344c83d9552c45d84747b2945549506712662833cb51862343ecc52d616a848449272b4554ed15534421ca50e45853522e2660c736d1318b30c418bb32e0bb44d6111356c10a899772de4d55518a26e989171a51b69189e9264cd1d14a334a290931661c2886712952ccb9272ee4dc9a95f27e4c422638a4624644cdb2de45cd7133123226849171a231c9b8af1dc14548c99b4a45c9a889a3a49c9ba8624630ca70bb1464d46291714e49ccf0d72fc18a2aa9491328e848948ce214588a99161166d84748533c16245a2e33426e5a999132554564a524e2548b93126a579f6b283bcb509f2bc21457caf1de5197735e0fb45c932d630ead8779164dc9f8a788b176a98b58329de56466c2bc1c95108e9aebf93f24ca394f2b20ca7793724ea9a261422bc7790d2964c41292bc5093127ac199344c8e9af05d95e3b4a29092624cc3b8726d8578650ee474989171de1421c9a216a5f8428a98a99f61f64f4db22ec1842b5e4cc5f8ef3342ca0fb2249996b2969490d26251c9b95b60c28cc51361943b8bb1260ca7793f31c2d4c199e1872a224c49caf21245c98893a667d94f17e4dc0d6578e12be3bca38689421f66790d2624cc5f9b60af4749497628e334519972b6344284d71763bc5f86b8949de254cd8b12424c45a9262a299a263d86d8651263146bc6b21a4c4ad8329de2fc1951d0934848b9ee0fb0d74ccbb95f0d753c33d4b14a848850d75449a889a622be44d270fb22c8b92117e13215f424a11163445f9771626185da7e4dc4745a84295f29e2eca393f0a22fc76a523349a9211626d85d8a79b67b89e1f661ca391729e33c6693f1ee4849b94e2be3846b94b30628e90877a2e212668bf18e14e334cf26e3dd430af08b08f44ca293124c3b8db0d730a3153d1452843dc6b8db2864393548d73)))))
(br 137
(br 143
(k 9 25 0xc29ae554474aa9ee23a5e8a099a2d43dc6b9372bc4c44a55558c2ad6524eb58688b52825541dccd18a2fc930d16949b8ef2425d4b18ab1ee19c12a3594f0c25a4af5ac3b93f10e48c939c606522c2ad292122842cca50e32d4554c50e3594c7052ad60ab48cf72aa0f65f85292929e21c8b0aa3345a98f0b8a46778d728eae856d232f658c9098f2d253c998ab21a5d823a6bad653c578872ba12a68899a6211648ca78e33142ed09083554668428aa9ae3bcb486519a5c468a529e833a32ac64cca59272aa1ecfb06397a18eaa8d719a2ece10458919565555d26e5a4bd93d21a1ac7d8bf28e35c9387ba66c185584582b55d2acf712326620cbb08d66c20d5526e2fc26650c6111a4fca097128ee085546159434463ad22c64fc770bb2d66b831d6b12327e1066b97622c5faf611251cd599f3265a4b38d116250453d5516624c3d8a09767d83dd851de2bc638fb52c3dcc497b28655471846976266bf8b317e35ca396927e4dd0d45c2ca224c70ca634a88d714269c6889fa462825d8baa7a27ab890d16210e6651d0c72869487b28e27a26eb2a4e2fcdb)
(br 185
(k 9 28 0xd334d474fcbd8671564cc639553645a85f9c626c51d9b0d728c628a3a4e2b62a26998b156c185a96221234ca893f296a7835d832ec14722cd90bb1b4a28850ce13c5a8a314731ccd92601b9261168b9b117a1b45a8c73369f94f54c1845154724256ccf8b2a7e1569889b19f4cc51d2709f28c4fc6c8a110a1cc4186c97e31c2ec6b14659c2faa67b8718c707b10a1b2459a629e4d86997a1164984f81f0e353c8e95324e18e3349317e13e6985f9467b8459330be49c698d716a31cab5ac08a998a78e21454cc7b10e58c1ed2117b2c61cd1d09311e4588e97e1168b8a79561424743dd0954c4753f3bc3bc3dc9e8c71169f96b2622f64795b28e4dca29270f6918284498bb25235d47306176a9863a2e29e4786391629e699f61423bc5955930a19ca88d719a22c5f9b61094f4629412a218e868719122426d89ea5245c45d551651554a49e95b3ec4849892612145cd71592526a45e90921a778484cd2ec65cb593d2b6484939473dc2ac38d271de2c435c4ca8e5c49495528c3bca794124e5948b8d11322d4d907d99a9187b8cd1a651cad8e317609e4c8d109928c6188b9f61ee45c9307da2e3d88b8bd1b24a4b5474af)
(br 108
(k 9 29 0x98afe5842ac1ee8b9de1861567b8e34fc9989f91ece85da8e5ac93893a7a4dc08b1956518a5f85ecad84649c9b9330ee10e5da9e27aa58528f718e154c19411863bcaf0a790a35cae9331865145aa1a27a14b164a091d3dc3dc9e9432c69388306535c2ad331434fc27a8e8bd21aa3845a6e11651d2314f0a351c6b93327ead88b94f15e544919af10d52ca39371ae3169f890ab616693aa61de5d8b394f312694a19873364cca398b17645c9b8bf60c45c5d986d585d8b1ab666c2957b11752c595232d62d62f84291e14253c5516b2cc264bd13f2c43d81fc2956b6acb292327e5582ed3f29e214468bd16217c3d88f194518bf15e6985d4b32d2a79650ee1ae9e95b1fca387b91e28e93834c7f17c2ac9e98a4ccb1860d174fc27a699330ce51cad9861ee498a59461ae4a4999761ee49d5311d0c53dcaf13717a2c4568c52fc53c22e3f9ee4cc9385691e4fca98c315e2ecc716a12928e8b8a328254c688991752d4999dec78c192915a1a635d3f17a53c184f716a3bc2d49916b4cc3daaa1063dc5687ba7e2d44fc672ca23c5acbf2661ee938639864dc9b)
(k 9 32 0x9b0f717a5e90d2622b4c72ac3167b9062d6c1868aa211e9e87ba7e1dea1857a4e22e2944c9c62d2a38aea464dc2ce4c4ba90d2aa578579310ca3344a8a518a7b8988fe1eea993f2b64dd4b1472fc6188b8629266b8a989322e474689f628e45c71a6612a2d64f96218e3ec778ee0579ee4dc7d95b13230c6889ba7a4cc5891d12a2946bb1e38ca106b93d05195ea3857926584a79372b64fd8f2a24cc5f85e8a32421b4998bf2467b8519c6d585895536c2bc9494727e2c46289b9273ec9996a09331ca392709331431ce317e6ad45023cab15e224589431a227c519ee2122bc909de28e6b890a7e0e26384a4bd18a48468942212988a2a4630c3bcb515536c54cfb2665d85d89528a28e9e891aea31c6b9271c64dca88891626d445c63d4f0bd1864c4a19332a29baaa31e9f85297e6981a6344f7136bf8b514627a629690a5a527d8b10c71ee5d8699860ab0fce317b54c918db0d307f0e334d7f1b626c458c1ac61122845a94716247a6e27a30a6285189b13e7b81f9c60e31fcdb16293838c68a621ee8e9610e34f4a6869ad21c69b8b507f1766d89ea4e9f822e6983f9ee58c9fafe264459270bb27c4d84f9461364fc62a6e27e5a97a1061ee504d312738caa94b2d24f491871a6e54c34c3f9b62c449c9b85dafe628938db30c2c4628bb3ec26e4f946d585fc9f9c652c9b9271162c42ecdb0c763c2ecfb1dc38c7b97e0509a63f8a31564a4568cd0a222cc285893e2fc2ec8f35c31ca289f8fe3444f8b197e0ca6196909b38c38cc50bf22c31cb512328c4f463a662667d9261672aa718930c523a6bd171622ec2aca59ee25238cd312722e6b8b39590c719cdb2b648c34c474f726249d470e324e2ec848fb1b651ccb8a39a63dd3d04dce35642895128e66c5e8931623348b8d31ae2ed3f2bd65))))
(br 139
(k 9 26 0x2ce48c438b11122467b92715e1ac48d1f27e3565949f85d9862f4b99271eea188f91624621aa28e52ca614d314529a434698ab34423ab38ef52c50c434d90fe63c63c77a624b45e852cf747c619661763bc35d1f1dc2428f8b32961da2f4d315e4b5550af0873654f1231662d4579291864b49b0449a65f81ac428c535c3bcc31163443b834ca1a9619c9f8b515e564d914b4b434cbf17a47c4d9234dc47c729650bb34ccf09b11d25a434699662ec7298e03f8f6594d30e62c49686d23e27e5a87b9313642d52108eaf6698f65547090915a394cf86d0ce6ac9692311e5bc778f723e438c30b526c27e28450cf726c6787f0f747c6c92d19b1062d90d2f66388f82ceb1a3ea784d9de34c8685096223e6c88fa6623e9192112d30c595312ece30ed095176334a69852ce21d652c231c3b4af29615ea79550cf1422bc668b114e30caa8b2b3a2cd370c748c2bc438c718650c29e57a3a18e1a68eaca49c499454a42bca78c728e24c538528d75547099f0c723aa590d19a12a678368af6342f64a8cf14298a5a1762525792324e62859c06750c2a9ab2c62257f0c24a4b094218eb98770da438439761a65889319e4c4e30a52b228453d1d2625747194519e9086394f2ba474539411a218ec185d99a5cc384e3326246b78438cd2cc52c9347cfb)
(k 9 41 0x6d8c71665142ec9513627c294e52c224ea78ad0892d4a984aa7a146a38991232bc47c5d8c7284278a6a6229c4926662cb38ab1422b4ae9632b211f50c4a9c62345445689f12a58cafa46584a39312a653c57896a4e52c2951d29a15e47d3d14315426291a8a7b89383fa466989698611f3dcbf09517611a6288b14231c5a8af29a53c988c32a6514ef183246534668bf28e584988c32a634ca78b1a4e3b87b8a2a4623e2bca58f738c5f8c32a64983b438cb547ccf05ac3d97138d1f1da4b45f8a719e674c78cd11626c618d324e9b8999ae15d2aa21c31d631230ceaf8af24e8f8a112738c23a688c54f4b094529a4c41c64746688b16658cdb18a514a68bb53c34491a5a246a18d315f35c47c698a714148d3713723a4b4538d7176618b994b11f4ccef16528a47ccf091a6ea985a8d718a334458ef1121fc678bb0e329628d1f28a2624dd23266a38998cf1ae499f626647c778d12f4212264a505da3e314519452b60e247453c5896699899b4a1769a9ee24e968698bb25aa98938d2a3e57d470e323e5788499e24e4d8588b995e28e9694129654c499f625a618939ae0a193347ccd18a2ac7194f1422f44d8af1867789691d12d3ed310cf1f649c69a6e2a21ee93a9a8681fd23031cf70db38c5ea1233cb1838d232ac504e508752c5895b47ca68c331e23e3bd372d235c69a7e0475452be999ee3149a9532b22fca59430fe1ccaa8b52ea61c4594727e34c968af18635c9b899a3e6c921))))
(br 161
(br 143
(br 113
(k 7 27 0x568bb54c9b9352b214416cbb2465749085fa2e18a998f61c2328bc97f27a2b5410bf264434bd14f60c6781a4c729ea383488b8f65c8518c73941664dc8b96518e33c91953474a395d46438446463a3a4354b1415dc464b885d94a0f67091d19e2b4db08497636c5292317e4dc2944ea5a2141ecb911d28cc586da3252c9a8d92424385f8e529651c5188f2c62124dcb49635ec5689749c2e45284253f2b4679590f62f50b)
(k 9 34 0x2ecc2976424a79192e649caf9ae5dca3866ad60b327a394aa95f35d4b0ae8cac49af11360c2d68e90d2324d4a395f43c5385d90f0d744c9e8851721265aa4617610aa589610a2e4728d62a60d74a4b899d10e8997b28c4849e90f16a3948e92d2124d4869192663d89091311316652d552a22269e9651b12464cd0925210a8c90d31444c474a328e364ad96f25a58c9393521a465750849ae4742593325a4d48c90d27e29c8b86b26485819a9f9732be4dc4389328e38493ac64741ed0f1766784c92d2525542e8a516a2e24b55d10b4d48691710f48c13287a8e2825dc9693521a554195593642669ea3a2524cc4cd171c229c5a9552e25d8b59235cc4349f99e778499472a64dc24c419de60c52cb30b5364968a08bb42c44c8592e49c0b66ba1e28291899a3224644cf71331ee538898d621245c5a8e512e464419271663d8859725685a8a526a574aa94119a42c9689493d2262d5091664348c87b8af97699884a2e166a792719e6882aa18a2553d22ca892916a2942c64590f27eb289fa3a4351316333c1c8598ad1ae3d84b14e3942d86b2fc252848f721a4d4ac89aa1e15a4252310962c43cb90f726444d4706558caf886a2e2123dc7b1092f245c429553848c8e513f47415a898af976998504bb53c2eccf24e638594b889d1da5cccf8a73065a4871c242444c8487b554425410ef4cc4255f1321da555290af93323a77ade216a588594627a27a84a4e242ae85da1a1de4747096514a2149094f24e31c86a5a1c21c24a49e95f2ec5c8ad1624cc909273dc42d3510b1c28c811e66933166a792717e35c8e95f394474cf36c504968e127a294879211634744247b87bad631c909774cc4748696527a5c84392d42c2b47b90b12c2ed4f0ad2fc8c8e524e33cbd))
(br 150
(k 7 23 0x19b53d4727a28c9987bafe27a7d9352be0bb246869de5346786744c94d27a84a5214727e529310a656c368651b2254b295a2fc1ee989454642b5370fb1a636c71a4e1c63bc9b8cf24eb181550b17a2e4af8d30bb12a2e4618852a2998d930258ca293f106aa84649f96315a48c7195d42cbd9411a628c5f95f28e19aa79311f619a939ca0ef19e4c4728aaa7a1063945fa8a2627ba162de7d8d30bb38caf94f2464dc70a422464ccd712326649d1d)
(br 108
(k 9 26 0x5d8c29ab1a25cc5153145c43c9886148c45d0d11752c3152710f4dc43c9b0ef22c4749390e1763dd3d17e18a27a8e8d594a4cc5889d176514c30ef28c2942ec8717e4dcb59331463dc9189b27a4d4a595538c484484a795522e614ba99a3b42e258c5e9de21c59a8a1de639650fe2624783dd3143c4c4bf1652526785e93624251523098a9a33c439751da344a08992ca67459877a46555351454dc868c31c68585d91d28e0bb4c4d72a24cc9395b27a4d4aa9a63dd6514757c8e88930a554a094f0aa9ae2aab09453125d4628bd4842b5290aeac61eeaa8584bb4c4519651314743dd6b161252474b58ad0f66bb3a0932aac08459aea589f9532ba5947b93143c28c5155d2ca4a45da4606119a4587b0e609322c859454c4a0807d7f52cb486b9465f93724e25222c5f9860ca33a176308465a423d4f26e07e5f8a329649c3d9a613f474514f728e49d3d14b2164fc6992911e5542b49309343c3dc878d32824fd5f27a2ec6192726e358aa94711d4fc4785995a132878bb1474a46194f31c4a49b1630ad3dc9e9591ae1ae9f89714b4cc61894a2e29e918d30ef22e2d47b965266a387b8d61ae9b9271291064d87ba1e09b9166cccd9512cebf93f16554ca389ea1e1de9997516a1de9189b475ab0669de57c5f92313a26c4c50f1a649c9b8c343513)
(br 94
(k 9 25 0x226998e528e5649193f11342486889a1e49c4193710f172988bf1472aa4f4af8872524fc7b95312633c5c84b0ce4dc7292334c34d1d09b22616a5d89528e11d33c219612ea23ca091721c3b4d30c71a652887a1211e91862a4e384519f629e3361cabf8bf45cae9371292b49e93113d2524dcfb11733c4c50b38c17b34cb193327e8b90d2120ed2668b893246314a9a262c6544999de4c4ef27e4a4339192464dc9088b2e255471a1618e728b093f13642c688ad232484938d310b38c9b8e51ac2944390b18e3f891ade2464242ecfb11e42c418a89de384768ad25449c4c4ef43c2ee8e92926221e6896f32e3844d8e5242464698e324e1fca30d311d38c8590d21e5f8a293f1ca48c4fd5d0c558c24256a4e23238d3311343c515091135044a4ef21a7bb3a21645c42c568d31132ec728a54c4ac91914f38c14744d0f3dc4c5410fb1de3dd091331f61f64d9134744648e90e1453b47d9372821ca989a123a90853cfb1453bc678549c63dca387695a0d22647b9ca948129511ee4a47790f17239490a4628a1c68e856a3243caa85da1a544909233858113109891938c8f0ce1f6848729a655434d1d0fb33c778628f724634d0d0729c64749890d10e424458ef4fc3bca31192125d87b97e20c3849189b212174c18c51da31c3ed2722e4645f8b32423dd0f09fa4252c9390f4dd73)
(br 80
(br 192
(k 8 23 0x27e5d9610a343c7b9751ca51c44c1aaaa12118d3514527e43891a121ee484ad1c22644849f90d2ea16a84a9a28e5c5291172166788b91310b43c2352310b4dca384854d664535c508123a9882cd0f28c4d49914b10b246878a32664288baea2c22eaa6a1235e5349095a226146909ae23a51c3bc339761fc7b8a2a1628e518cf1ae9489f8f71132464085919e989351461ac4487f2665d947212264ba889889aca568344ef10d4254d1092e294b062624743489917248c9a90b2127289e08d08236c19c8509ab08d121210a7b8890a32643dd291635d4a7052a62534438b329629694898a42394568948cf21a6d9230ef30c3bd1d1333ec424b194b4dc3bc7b85c99e3950f0ef28a52cba877a2e3dd13072a1e4a49a9ae3d89b8a28118a56144857f1214c5171453dc51d7515f48cb786b91e23a848a68db1ee44d0d1331ee48555109394384cf1234d4d3)
(k 9 25 0x1c24343145d8518989767b93710930c5fce310936cb88528c529a948949095541b6848fb21672b062169a87299e6bc8e845c4a4f726a384bb10a252568a326e18e93823cc730c48cdb12322e44c51a3a23a678679232164cce29353944fc918aa9c63ecba86d8f73949e93511742cb88cf60c33c2ecc72164fc7b92326a8789e072424588872962522a44f13629442860c95394176899b610f60ca326a474d70b12621f69e8cf2465ac3ecdb16142c344f705286a1a44251d2ec0d485a6a26a4c842a5253821d0923a1b67d9291c60466787bb462469b8a68cf42c4a4931331c619e9494d23a48caf8a59f630c4c4d745c1ae1192926e58c8594f2be1ae8b8119ee36d131ec4c410e68a265bc6b94f03f49c44c8f0d756c9188ea8e2622625d9ee06ba3a4c5131092553d0c70e12152911711738ce50449f66793534c31cc71624f4a59552427191d0e51ec2f88ea1a57c9b87d9de1f66787796620c48cd70ef28c424425232ec45c9394e1230a3484728a923a2f67d93335c474ef1331de8b8b31233446383ed1d33d0f0e31f64d4a28bb2de23c9b95f14f24e9993f34c1369892117249ca293d14e20caf8b32d628c698cf29621245ca5a1e3bc869ee27e3dc5695529a4d44fd1d27a33c9093736d73))
(k 9 27 0x15a294988a59133dcaf94721e2a64fcd710f24e4cc26cf72b23b4a58872e2615171310769ae33cb894745cd304c5133ec699851b69b89b869a2eaa8948c35cc1ee56b561ae9189e88b9f67286b8992be4fc5387d9a61f621c6b8e524e4fc5199e19e948a39b648d1d095252344629232a228c9996f27a33c7b86994f4c4e30f718e1da998a314b45c7290b0e53146189388f38ca288ba3a1eeb788ba462de9b86d93757c36cd70539ae5c498a1e8c836ced11733cc59192e226689867a1e19e6286d90f3dc51d2313342c9f89f8f75543dce343423a878a39173ec4b88716246451ca32b227ea994b13f13f54ca39692b258ca596b2ce4653d08ea1eb797713f48ca0887a1a2329a89988b94743cba8e528258c5f91914652ccf0fb27e948679c642c38ca398e0cd20cbb94b13f26c9185da1231caa9472de2622a66391743c6144da1a216728548d11728c8a705a90f4c4aa8e52f65f8639461ca71866a6a33cf708c88719e8b8ae9c63ec479352ee4f48496f11751c919a611743c515232ee59c9f93513528a908b8a3a48c84a1e3069a97f31652cb196b2ee59c709292669e86b9663442a6879172d61cc5193f2ee4a4cf0a993f30e58d0f28e33c2f84f12e6bcbb9672465bd190ef31c4fce308f10648c7790f28e28c5d93f21a7b87b90f2fc31652d1714e22c478d71f6434849351765bcd35cc93))))))
(br 137
(br 94
(k 8 22 0xd111727c9b9c6424458718c222e7d81fd0b26434c578579c61fd270871422bced0c724c1c64f89393723c848a12c65486989998e24c309752c65549e8c51424857103d8ab34c38d632ea2a4af88b2a23ec9fa3a1a62847089b27a54c4595127e2bc1c4509f65d818e7d9424fcaf95124e384384a90e342cb50711c6344548e12122645095a8e86109f4a49e89b15a23a4a56514559c474af27e2e6a090911d4342147693d15a2a84faea27a908bb08515a2e55518d10a628b53dc3dc4693d0f72e48693f2121fc8c8ed16a1ee4c85a952176508a3a6249c9ba1e23a5c4215632b2574a09510856045d8c692951458d312160c262857a1a1312151911d0a14c4b511d5d416ac693d2522650911d4fcef)
(br 87
(k 9 24 0x4f9daa3890a2e2ec3dd4f03943cd58fb27e0d29e8a3a6e15b605710308cd21e4a52167445d0d18a4a41e84d2124dc9f90d22422813c3d98650890b3a2a44caaa4646d858a3a1562c671a4e0a11f654c7b94f0a24349b898a2e49cc083893a2c48c98a2b4548990d449c49ce3594126224c7262127264db2b215a24ced0db1ec3ecc513745c36cb109933428e449ee262778448990c24e88e851344b507790f14251cc50fb4c48691914747443d371174fc2ad272a26742244eaca1f6518154c524e2e41e84d33a5841283508a464b2931152284569da4244c9ae162284d3058d4b50436d4704f5444847b12943c9b84d90f60c38cd313129630c7196b0e334c52d1711d1c6a38db0c535c4354f1310f63350f594464ac8d11734c4ed08b8b54843f89333a564a091d4fc29e7b94b0ad4c47190f185262554b28db51c4a53712934c3b4a79531a6ba894ad212138d3f0e3435811590769869889d1851544689898e10e348768721daa089913145c31c9394b1f69482a9a61124a4388d127e2d44991733445d0d10f2e41429486911a2e45488726243c9f8991a624c61a3a24260ca089913e2b452ccd21e7b88786ba7e19c7b87b29e4642789093e2528b92718151cac8418672e435d3721a1ee3bc6b90f4c4c563c85)
(k 9 27 0x24e1ae1b6998fe2a24184f15a38c57cf712721c465710f731c34d4f1311a6aa83ec518891ae5a49b9511fd1d049d8f1fca7a7a29eb189e91d52c31c998c528a57c548559ae5c4aa9410d7434a78db26e12e6991e04095a7b985152274688c505f58c69a521ae4c48b86692934c3391d1ee26c3ecc71c61c63ed0b0c736c464e28274714c46687ba522b43dd5523a2a5a509d24e4a46d8a5a3247471a6e14b6048eae2116a793e0c50694f4d71b65148e8b519a31c3d8c2a520c726cf71da2a50f0e312757ca390b2964dc6da7e0f74a48c95d2d621e6b8639c618e61898a2e2fe3f8a89de28e859990f71a24345c8c50669ee1ec6390b13a31477b8a30c51d552b62c66b887aa21aecca662969e87d8b98fb05cd451ee5544e9992f287afe9485f262a98b995516518a4653d4fc4cc3ecbb11e10c43c674cc9f8731ee31c5158b2eab98c7af62e6c089b1c6464559632b61854a48caa6c183bd831ae5749496b3565eca59311ee3ec8b9634841332ec7bae62acc28cb983584bc8b9a6256c45d4b27a3ecb59535041465046b9652f62ad7322e42c4b8bb2b617351d3133a1869f95359c930b1b4a5e49f8d32aa10a2d4bc92922434cb10b111434ced0859a61a67188ba7e1f6868989da43c588bb034a62848719260b54242150d25226e8e898ac62c5451312961049b9271c21ec5d95ab28262b28d330c9d14511d6049e9310fe3bc43909344112c08a915a1da429ae22e49c38d315d44246bc98a8e54c9b89b9a60b54a4cea9e2667789495a28e4cc6987b55462469b5621e8e85aa2e1c624c5893143453d3d061a662d47790f14621a638d72144cc6d8b138a47469a7e30634cb18bb28a4a52109b8ef30ca58a335e4f49896317245c6b8d32744840c5315d57309d11731c93849a1e22e6b84c5633bc604a5aea24e4c50d0a7890ae6c19af2f24f4b293724e9f81c65aac62747b314a1)))
(br 133
(k 8 22 0x678ed4c52113149cb38b11814342e4f727e1214c4ba88b2823dca893f3bc2f53714f21c4c4a2a12050a6e56c31531604b3861a8a2625d86953158c56ce52aa94887a6a2628c93d0949861b6988691ee21e4fc9b94f4f46050d0f70a25c893b0a232548518e31ca51c9f8f72c2555090fb24c53c9b8c31c63ed17137050a522143b88f3226b4689472c22e456a4e43aca2424cd590fb252252998931b634c348772126680f6908730ee3446052917a33c47a9e5947185187799a52ca39170cd1a2c086917633d311a626a619ab0c3434d91191ca17c36ca283b9a613a6189f8b29b8518732e27188b9061367b86687b972214ef0c32323445e8ce1b224e638f72b45e4cf1452ec2669baaa0b22b4bf8d114226cc69550f724220c2749f09f3348519e2ca5d85688a98860494a6e4c44e9654252d)
(br 125
(k 9 25 0xaf4a4395271b69b945098a12b288e92927aa382bd27214594ed1623345d87197a0bd4cccf0af21a6b88494f1623344fae617a2bca59de2965552d09d0853846518a4d49084dd29176644ce95d2c653c908a14a44c8cf13a17aad8c328e4dc26451d6352c5557117256458a5a0cf2bca5a8228e4b52718117a3444289916a4dcac8b928e5d453cc724e1acb289ba96a288e8bb1622bccd147176b08568b989d48476a620b14dd0d45c5145cd212fe564bc9552522c4c79832ee1a6b396112116a1fcb08ada8ea594110e0bb45cef26a28c8693d24c4c44756511d4f4588509b619e848c8b3a0a11ec4e9514cc4dd59066a3a2c6998e52125544795329e2eca290d1da27462ae61ae30d8311d2b2cc84088911a33c5d8b290a28c594a128a28a4f4c517767439451b0226228ce11321265dc1198f0ba2ec4d94524e31cad94f10e5a8a88a13025885a8c290a4c4db4a44a49e96926e5845c8cd2b21dcaaa6a26a32a9e93124e22d2118307b30c30d31042999474988c54f44dd0d0949811ed3508e88f262a589ea5266c7695919e604cea422ec20cb1a9e45caf12111d126314989214f4939330bb28c214e12f50f)
(k 9 28 0x2a6084a3a869294ccb196516a314a393f0a090949c26d3f11e53cb896b1de27ce315a25aaa9ee3945d8c31ae071a6213138c850e34b454d1913f13e699ee284126699ae2666c8af0598d94c4cd0f72ec434c30d72664fcaa96225a2f46c8a127e34c848cd1274354f10912935c8745c14552c778971c6296b38bd15e31d170ef56c51a6e03093156cc538c4c4f71122c4698cd24e2bc8ca2e36413a2bd312326b8531313b44581fd332a657c578d31de60c7696b30c1da99887232384668af14649c458d751c9493528222e9f94b48449c90a7a24e53c5d8ad1ca4d4479732aa24e869373024fc6b9210ee284db07b08683da6645d371376bc5a99e0f6668ef098a6ec18c50b089b166554db1373b43f8c50d2434c309b1942c49e9261425d84ccb2a525649391724222cb58c553c3bc599b22e60aa6d84c95e1dc8688690a604544728af4745acd906da524c4869af1da22c3287b2ec2cd170ed484d70af1da4d51904a4b322e54d7326a4848c8a31762bc3646d9af0ca514629de7b845ccf26e53c938f70c51caccab6073306599591da5946294521a2d43b88f2d631c7088ea9649c8b9092f50f))))))))
(br 151
(br 81
(br 133
(br 143
(k 7 20 0x778b887328e25a425631ca638abaee2fc294564b938c67c51d631caa58b18e32ad0917a5bcab8e51da2128189f16218e558b52565dc5390e18a2acbb92112e364ab8b1206424424cd17c38c4895544c10958ca38673bc6d9232861b6538871632ae434aaa262d45f9760932ec628e52ea484aa8871c65bc5bc9f2967d8244e310e4ac5d8c74ec25a504cd2125c4628b51ca434cf)
(br 137
(k 6 20 0x314ba8c394a4645a8aeaa22a2aa8873bc4e8a895518e5f8850ef38c5086c93d142424d31511c69d8a88c7534728ed0ef43463d27)
(br 104
(k 7 20 0x2949a8b51424c4a48ab9de2324349a8ad13714e26ccd26214e5088f2066d8959b215a2ed3b10f2467d8bfa4e1322944f8fb34c2127b97a18e558949311313bc5646389b12a164b892b464e31de669311b225448927276524b88b92aa50c4d869a5640c5d8b521e5f89890925243c8c90d12726ccf)
(k 9 31 0xbd12926249cf70f763c31e5349e9c2a88c79a62925c8a89b21b249c638d326a24e7b94a24e29449c9926650476893972968554e12564dc49c9155c4c493898a56818a08a71f6438718528ed31c9390f2663ec67a761414b49d99a0db4f42864eca4a7aa0877afa194c497115a18a5d9231312945d52d0a54a4a689496a8489d8cf14a728909310ed4ac3dd3b1f62645746783ed3b1b65f4a39594acaba120c5424aba822aa2565f8ef1c23eca197d13b2d49e89b18a9486392119e3b48524614240d270931a68c893a1a13114a5a8871224cc958988c219a9d8ed24e3ec4c50d36446491899ab234c558e326e2fca08429c24247d8ed1194d45889ea4e3952d6840ea38c6983398a2544d91e3344c93506992751c6309558c558b509b98e49c699b639449ccf05399e8788490f4a423c9f0cf2123bd2b0264372326393124e3b44f89b15d43c5a94a09b31c9d8d329640c879415545445c8e51414b4919031da4249d92b21e5d8ab9430ee24c3bd8b21e63c3854919d2f43588f1b240c848d324e4ed330629763bc6d8e515634cfb13cb194a718d91225d4869352fc508c510e25c668ab1632ec6789094127a4d4868cd55c2fd270bd0ce33ca71b62626386da1e13124e33941256485030a71c67285e895a062ae7789326e26eac93b1b2264938cf3dc242a08a59324d48693710a284d30cd0912e47b8ad17a2c4558d917627c1c24c89b17a2b48197512a5f93b13b1c2244cf13d28e93a5a0932fc38cc70c73dc6995525643c2e4db3b448c9493125617a698db19e2ae4b4ef16a26ea68959ca84855c5d9de176879f6c38678b914a4c425a6d8cf1f65d86798a2ac33d271c619e6984fa761271294ec5d88f21e2d8ad18a26c848b51de3b4bf0c50fb3344ec5d90f2fc698b186e19c439262d643c938db26e2ed0304d97e3b4529b22ae4b433cc526a40c9b93b12b34c6c9273dc9d))))
(br 129
(k 9 38 0x8495e5598e2a4998bb0af544a58c5b1e55c31d790f651d1f0cf29c2bd9f109152314be96128e504aa98f2ba68d770cf5247093b0a526a93852d1f50c2968f90e2661ac539ca26a4245d943274a68578cf43c27ca58cf0f62ec4397729238447ca727696831d314842ac50c8f1c249c3d8cf3dc1751324751f27618ccf30e2ae5a9411a263c4e94b29a2d690868a1e19e768a52aa95833d212a22968f93310f4f44389f1a23b44c857a1219a5587ba7621e9392d2aa2e4528be15610931c688a72a217cbb87f47c4c8b11c24ac4f8ee07b31c2f85311f62d2307ba86314b393627652c8792316a53495a6e14e1225785794215e7b89d0a72a44089513e2949d88f9da26250d411772642bc384a198e5350908f2ac474334a72b4294d111f11f29ce505395e678578cf2c42ce578cf2d41ee31c46a3e0815dca72ec27a4749a94e9390f36c49ca3866a3a23c9091f16a27c43cbb11f3146c8973ec31c4e43153d0fe848d929a55455d1d09c98a9992721e544428951623b45a8e513a2bd1303995511a6555907daa21d44aca39372a29a8d114e988a92e22644f4cf1350c51da23454a629089090e2725453b121276a18344af53444c9b1220f71b64d45589d4845d94118e584a492b2d252c4853919e5e43dd331f619c4c95127a7084f51349c3852d14b14e31c31d331362d426453a8615e7685d9f644c688bf0bf49c254cf474e3)
(br 135
(k 8 25 0x14e31c2669189a82e4ed2ec84919266172a49260ee3d9311eea88e115219c4c8cd2c627a72a762924ecaa98e6b89589911e26c568871ca2c49890d1f65085c8c728e4a47690a2d45443ed0914e62c939872c6394429311ee6287b9a20ee23c3d8fb1724c4939630ce3949197a26a2626b99e18e1265c8919da2d4688bd2b221c4d8cf2bc1dc7d95126611c478672c63944292315e33c9f09590d26a564429da1dc4ed330d73344ace51513a6ae8584a89ae4f4a697912a575191551daa49310d719a848aa8c726c4246689e87f3944e87695e7d82e4fb3445ac4d9291764c4638d133c3dc6794724e15e6896a6d82c47b9722d415ca38d72b66687f19e4245394318a2f443a6e1ae27631c312fc14a2149e82e4933b46384e9763143b50913d15d2c4e51514ccd71732d44f8d104f2f513)
(br 137
(k 9 31 0xbf2b6b18851424ec4d893156534b387f10e23c938aa8b11720871b2a8937137314a385aa4e26ce3151334394bf2bc38ca0a1a2ea434aa91d2ce21c9593b3b417e4f9531424ec559670fe23c438775742bd7b07b3ec3ecbb03a86b13e2947289c9c66991f1262ec6298e05caa23445a9c62c45d89f1c225663c8f88f1769e97511a29a8c8ed21a5ecaf8a908749cae89398e475570bf126364ab92e0c526e6988729a27c2252914225c314c702f58c51c4b93b1ac2f4438672a25744b8fe1dc8f8bb13a2d44995742438cae90d18e156699271361ed3318e9d8af12a394ba8b12f614c334fb0cd264af93d2865343b8a90cd4641dce11221325c85d895232234708ab34a274be93d29a5d4728a918a31c4e4cd4c42644094314a2a4638d92142ac214ed14a2552709c98a3650d11905c9da2ecaa8b11c21dc428e555cc797308d364a18a91a68e89893928423a4c94147c18a12e5c8a524cab8670b11843b84f09f47c4c8c70932322144493b1a53944f88693a5342b49518a5588e9421f65cc4e8ae1a124ca88c61322c45291d36424c628bb3b4364509a6998a89431a649c5793327a13d0c4b094d0ca1748914d2745d83a9da15e264a6a1a2ea3b45099d254284e1424d70274d713638d331f60b63d93907b5d4c389397e54c318c70bb2f431d230cd28e2844d8a52ce35c639ab34c49cb190e0498972ea57ca98d72fa3eda52b24f5571711ec4f57b3a227435d4d2ba1ae8f89b05e89f25c1b8671571ec0d8d72ec1b25549317a2148f8d113212eb58e32b626d6324e21c35c439a617a9185e8589ae31aa217516aa894127234434c9514a434ab13925223e5d93d0558e22942e8873143143a97a09d55d7d0ad16c2f49514123e4e50d0c532a5085596a16aa68d3424ef)
(br 134
(k 9 25 0x23a12d24e2e6589092c22bc4d9ae272698b51272f42946992331435c5d9474ac6885789318a4cca389b1761ec6d9c67d8c70bd0ab16a6286b9a631cae9190fe23c968a726e11d2946992d14e7186b8ab17238d8b07b50c4ec464e32122d4c59434cc16a3da4e0aba56558e3232264c38a708e4cc4b9372be3986393618e49c9d95f14e26c9b8d7212578a1857a6a4eca68d11722d43f84687f57c58899a324e4525270a734cdb3dc5f86ba6a4e4aa9632ae3853328e2669195d2824b41ecf70bd14a84899a3e2ba8c8362389614cc9c94d163464a98f71365d83d88d162538848c50b934cab0932c623a639320f629c6296329624c559410bd264e30a51363348c96a1322d48497e2c62ae6b8a196324c2326691f26aa385d9ee1723ec8496113225410c5d99a23c5b0b92842ed550ba95526a2841289b06a5ca5a0b67188495625a6988c8b523e429b67787b85aa1249c8f8cb9c62bc5f82ed3335c2c45f8e315e50cd30f74ec6282bd0910955c538e119a5a52b0af344cf)
(k 9 31 0x31c34ca52922ba5497d0919ee9684da7a1ee9987b9a22741d4ad0bd29c948698fb49c31c4512a2b63ecaf11f12a2b4cd0af3943dc4789518e47c948451ca6b826eae8a13dc4f51f1ca24c9498a26235ca489198a4ac9e8fb14e5f47692911f47435ce52ec5d4cf17e04b51d24c2e8812b26947518e274998d10952f427cbb0891a649c4e93732a52cab961262504a517e17a6786b92714e1b49984513a2ec1c49534a33cdb15917a62893afa23a315290bb2963ec4d9632866955d3bc23c728fb19a2b44e9331a22ec94a9a1760db6751f17a5f4ba8cf2464ec578959ee3229489d26e1b6989412920fb534a1a4e394768c517e5a85e84495e4c414a7697e21c628bb2861da638a89672644753311e23a678b586b89988ea5ab993736cad8394db2b28f8baa924d431cd12ae33c5349a9622545e84c4ed31413d35c5ad574cc699492b223c9894d17a56cab0cf2665a89694314925a538989a2534bb11f17a2bc4c8a70a734c638d10b936c4389b0bd23e344bb38cf711d1311da4745c8a9a3e34cb9937286484709ee2aea4843a96958ab86255cb9a664a49e8a91362b45f92129653455d750315dc4cce10699324752d13349c5d48511e5649885285299a2ae9889b24e4f41888534451ca98b0a664849395129c49c6b95d1a24dca693352414a5d8bf1363842fdd52624a81d5952f42a29985c8bf56436ccd3aa1722953129249c7086690a2f44d868a4621cb53bc474a8a768c955))))))
(br 86
(br 114
(k 8 33 0x5785892908d162294bb14e2a443c851422328b88c95e1764f51f35c4252311927c44cc72922467b85d88995e5e88ba5a22624d0b097212818b508c9132ecbf08b98e2645a89f15627a5f8a90a52eca88f70fb2bc29539246172909c618e9494915e57cba85d102544cd32a1045295529a1549c88ca4e2747184991f42c5552111a2a446466a5a12e58844cca93b14cbb04c995464719a113a2c4aa94d2449888f90b3ec43c93a0623ea08b50912fcdb)
(br 170
(k 9 30 0x36c718bf1de47c2fc10e24c9d97e1de7d89721e2a51732e3b424cdb2ec36c4d8bb54447c7d8db4cc4ac8b843c6dae67d93b11755c6391f1ee5445f8ef26610c96abe0e32422ed1723e4ec6c94925a36d4302bce35449f96321e2a26b9331523bc3189f1361de638718b1a662844c4ed13347c5789b13331c2a4fb36c35ca18b923e3b4998fb0ce1ae2fc1b90f1b60e2769870815045c85451d27e7d8b52ec2e66b8c62a42667793e0973b43f94d17a5048ba621764d83346d9f62445a87f2bc2bce324d131714b4ab96926e504ca94b0e68f86d9c617a5485793624c242a79f6534a486685e8ea988548bf4ac50d3b11f4cc6c8ed0934f42bd1312d1ee38d5115143c26c21c8b9471da718af13e57c988f70c72a43b4fb0e213670829cc723e43c5793b0cd24c4f87117e2944eced1f6344db4744ec708539b63445f8c74e50315725a4f4688968bd16a948a129643c4f89317e1766c8c716347c9b94912140c53cfb0e138c17638d291f69d8768db2ea52cb79292425449f82e55152424d3b0ed36445ccd0bb3dc3b47b8931c6364730cd17e708638d929643c4b89327a5446894f14e5e8fb4c418e7195744d0b)
(br 186
(k 9 27 0x13d0c742c4e8b12a63dc3b5232324ec31c85a2647c958669ae18e8b8212344b5a3e5249389b1234644f49fab64ec7791331c48cd70f74aca687b92612e4a9560d71da49caf8871a22f45aa263dc4a8bf2bc364579f611d334f72ba3445f9490f73bd1911349c918a12ae274474a516251c2a27ba3e2928585aa822169093906698e1ae2bcab93b2a6474f74b447c669f628649ca38a92be5247088fa1648c9d84d94324e4ed3128223e4c88f96a5348984ed1d3b429c7695d12e5049c92d3ec2fc76a42818488991a22bc8988c8bf42c5a8b111d3b46b92a6d85e8474c724e5289f2263bc49853956544708639722a4534559b61225f850d171433b4a590b11d3449189313e13e5f86ca263bc708ab1d42fc7693a07544c474a71c25784e4a51c22441e8a913a42c990d927a474a589d1221fc6d8d12167d8b113911d5349895d0c7484578e11b25a89891d2a23849188187f2265450b24e1b6a6829d0b4f429cfb1942bc8991f1de48c7d8b12862a44e9571b2524a090b24221696917254e3)
(br 90
(k 8 23 0x43d4d15e47c5f94929e29d951da5f45591719a32a7b9270a69b6688af19529a63a621b69c82ac6da327788989b18e49c578b938c2bc9cb6a27e29adaa422ba36d4114d272284818fb1c65f4a08c7264262ae98d0aeb2a5d8990d93b4a988717e10e7da521563bd090cd07519a4e4909b64a48f88515e70836ccd0bb1dc5591710a2bc818c70af18e719470af2e28f9270a89767b8a891f2fc3ec44a422722766d9da1d5545291610e15445c8911529885d9711714e57d0bca9ae28898f73651d)
(br 166
(k 0 0 0x0)
(br 218
(k 6 22 0x2c5951c64255117a5743352911d3445c85297e1ae34aae891464694c70915a46754113a34ac68aea424f45448c93d1222a2c89894b4585470d2aba2e44e94127a76885)
(k 9 37 0x15128623e1a245c4899134a1b29c8b194eae92713b25a8e88ea7e23a44d43256ce94f06bb2a36c8e93b17a2a24b8851222bc124c71a28c82ed393ec5444a55d4242324b5513164ec709271b268435d952b650c7185449da5a49d0b3aa4a44dc948af4247d94f172bc89da4212d334849512e2a089c921282d685459d29e4ac7d929282c684a5950bb284654d12f20ea388a9ac60f429d8d17a21466853aa253c7d8b915e32a4a50905daa21c4d094f1f6424bc96315e6644293931a3359d13f504c4a6215122645c848a126e3ec6548caba6359d5a41ee3423ec375745c95108a12e5383eda50ca2f4a09b2123574d11a5264428af584544b88579190b247c8e89f1021d47d9b667436d0321e45ccd0db664c885d97a23ea086d91219a4e85e9234243bd610bd4c42f4b10ef36423c579c62f214e6d91d21e5f844d5123e424858e30fe2444e8b11b2464b8b12109544d495322645c8790333252ca09713125846c8f71b64c58d13b21249ca56546746689d10a364689212726356910f1c6a48674588a5282ca8851b245ca48ca9494b44b58d0ba51c654db35c950d71b6464908a915e4a48e89f24e53c4e89910a2321954755129e45c6b9212525049c931131574cd052a3a4f4e315d4243328e88529e5a4849392824a44e95d3442ba9892931c4f49c9622e4a4afa15132a26c8790b07a2a28e87f1a22f4224d906b9ee90863a1217a8c94a18e4e4b48251ee2e45e9224a4a48af27a1763aaca91f17a2e4448d119531c578d925227a35c4487f1c62fc4f8db25455152274a08853b4574216988b113a58cbcb2a624c692724219d4c54326651ca094b29e6444248ea7a0a1a625e4998490ca46438aba224579471534f4a089d5845744c5952822757d0484aba623445eb4a2c45c8ae98e0f4489271522bc4e9292824f4ed09f8bb2ae49cc68d915e54d954b40ce2bca55a44749690a525c5)))))))
(br 76
(br 105
(k 9 28 0xa3889867aa28e8a71da18e6d8aaa2e27a544931550da634bd0678bd15629c49919475330ef52cae82aa362579c636c66a264dd390a7a725449b89d31a254ae93d29a6c8a895b27a2c46c8a128e5549c94326e9680ba98e499ae8c9331c22846c93b19a5449c8b13dc2bc589f62449da3245c5e8ba913214be8cf1c65445096114a0ef46496a3a4cc7d876a7251c6ca4e027d754b44286b1c644c5e94f464a69172aa3ec508d924e4ad0b151232334588db25a3dc85a4608994a9c8fb2f250c5c9952564f54102c4d714f3bc9d852a2621445caf0d13ed5524e1952911d14131c959511da5749191717e6749b8a917a2bc18cfb09544c4b46508a1f651c9591d2a252866a9a4a5090bf2262264f8948d92a4558890e324c53889962334678959ee17a24c558a719e35d090488ab44c508b124e38c668cf14e9e863d1348c6d85e93d052a76948911b238c53a1618e4a45e92719e2ac668b128629d731173ec4f49190b0d249c088a122e2c4a08451125c8aa93d4b42fc6c8ab17249c918a719e504498f725a3ed7951444c9489f1b629c25c27cbd42c2e52b2862526b85792d3ec5489d1622522c48c93312a50c8e89325a29c4a517216668c790b48c49ccf39459c24cd71c25547d9451423dc6c9274d44f45389314a3b4c689ea8e2aa9b9431093947d92d1ee6544e52315527a95838d3d1561426c8a713e544d39770a765cc6895a8e17e3589ea4e1da58829ce33ec50ce505f8b11b2c1a2e10e1da9f99e13d4acf747414729e439431361ec4ecf724622655a3a27e6788993e4dca0af224e1425553d19e2245f94329a2749ba6a2e20d6958e532238c8b9792aa2c44f52d42d03)
(br 113
(k 8 23 0x10e3ec9190d0a882451d24c465232f48695e15e6c87295223242c9f26a2064e8ab0bd2c424e5e91922e3bcb5226938d91034d4ae9431de0fe5a83fa2e23e8c881a1608621d450da27c49c5588713e24c5792228e2944889f2a44d49d1351ecbf11924e214509351f61192fca2a1a40c9189a97229c47d0b1364cc7b9b62262ae3f88695e7081648c8b94749d88d21a3bc8594322e2a43a9351c25144e8911b63983f85f9c214d2d51717a21c548911ca3441528f9352bc4749ea8a1a27d87091e28a858a2a5228a8689b33c45c40d4324e5cc9191f29614a8c88c9ca0ef4ed391194d44d50d01290d3dcb52b610e4650b13d2523b4a90af17a0ea8590321a2a44a51910b4d44d4d1086a9645c9da3a232448ba17a21c548b91ec2461995b29c45c4749312252c4f91f0f60f6338d920621c5797e13f44c9e89ea162169488ca3e0a144d3913b3dc4d50336cc7)
(br 109
(k 9 30 0x9514e13a479c20ee254af0af2149489313521e27a272899291ee5785792625255857a0612612e5794e1268585794d21a4d51904a8772bc9a8312d433c40ca750ccd0bc99a2d41901f9732bc938a71da2ea9e95d28a5543390b2064d88694221e3ec9592922647c4e8951da284c885aa1a674329452ba50d0913d25223d0d23244c4987ba6a2328f90b0af27c94857aaa29c5cd033344ec6b98b29e49c8990923242c7692967c2d4670d61c2a28ef28626cae8d219a23255416d092bca2a5a07288f4b4cf2824e48490d33a1a42c89b0c644c389452aa2145a9221ee4eca887f25a49ca78baa263ecaa9033441352bc479032264a4cd05e12c488d70af43c998ed0ce50c858ef1365286689d25a27c3f8af3dc9d87b2264cc9589b90a115191f65045a90b0d743419c650cd5140544284293a514229a227a878a50af5541fc8f89321e21e578ab1429a89690924e44c8786728a8187b8ef21649c328a525a43c4f95526c464a78ef286126868abb2e27a9d87ba5a3ec8591f14340c514d110b2824f44350f2064fc9d12d28a848969952142748f33cb90af10329c4d8b52a458c9e91312e1da9a8cf2862ae8194110d3bc5389a90924424c8194127426a76b3a2f2226aa93d24e9489da324b48586b9471228f83f857a2642c8f903119244a92fc19c5787727648c478a125a2468494f17b44c5f884a521361948905fa1e44ca79231424ddaf0fe0ee6784b53329ca086b92d26a5544b87f17e4354314f27a4ec2868493944c7091928e4d51f12d21226a8f8b5246554a28b917e15eb98f61554f486aae2269384f45c8a914a27d2d2324dc3997f23e27a898b542c4f4478a793947c47d1311355433d0f40cc7)
(k 9 32 0x35c669723bc8c92314e0ef25c2744789f857a3a4241c50f11e4992d252679230cf3843448d07b2525386ba4e7d86b8818d724cd902123f92905611c9e91f1ca1c46b8a733c931a25081143b88109e464709ae5288b89319e2548c9032c414e1dc932d6274949431de464998b111e5480ca2d48790344c3892e2bc9686b29650c9a97e0ef21e1d9032961ec918a731c06514a9694721244ca69292322a4338b528a43cc72561ac728cf42c28a4b484884a1629c3bcfb12b2a444ca50a92bc8c9265e88b9352462bc43d0b1de4646b91f3dc2fc638ed0fb3644fd9328a5ecb794b26629c9390f04989f9727d91717e13c578a924e31cd71193dc58c849291f64e47291729e4dc8c89d0d6474938af4b444c5fa06318678d115e4f8aa97523a4348c86c8af1da205132522c499842cef2d42d50f12a4ac7d886919252474958a2a1e2bc6c9271de67831c9693340ca509e9de9185388593e2bc948b514a4649593923a7b8578cf35c9b08159c8f84b2964cc9f90911d2945a9732c24ec8b9292b644c8691910b27a2149f97d2d64a47b9353bc40c9f31c4a8b11724ac40caf1f60bea064993925a12d47cbc9a51de5156b25249c3ed0d11f1a20dd3518b0933dd191292d63982e439a6a8599e0baa062f28f98e544a293916a424ad91910323249cb094516a26cf72264344792b12a2c45c8fb48c1266788119a48c528b91f629ce50528af2462e5131193dc44ce510913d3bd2b12a2329a863863a2699895a2e22ea68294d926a7d83b93a08c926959291ca45c8f8ef24e23ccf0891b23dc81049a26204bf35cab))))
(br 134
(k 9 29 0x95584a68335172322ae8996a9f98d2d216a998e129e29a3dcae989424bb1130bb53465066976d48335a5312a38a68e1122575710549f644c988d123248c6d8bf43c2d2c68e22926b86b90f28e10f2facaab22acb497129472435c7b8af18d16a5d971654a391f5043bc18e5a8a713a384558d912a718cf1a643c6d8d72142e83bcfb1a257c3bce319e2fc878d71b63dc69a7217622e534ef17d0b9534ac97131a4245353106bb8a5353944c3b5490e322e29a999433dc4cd1909329e5248c94313a2bc5f8389c68f85d8d748c38ccf0bb1a62867ba1619e1dee2a8e1335f4859133424e44e5710935344cccf6942ec535132f25a4ab8b0a1252c584a6a4e2627b86c89b42c1c43d16163435d231b147c2ec35d4d31a48c85a9213e38c9189f9768c8ae86ba46d48999195c5950c70d726d0f3142942542bd5917a3894329e5249c9710ba2152d05d97a2946c8cd10a2bc47cdb14e09b24cd70854cc3bd130ed2666986997e3445a44b4e138c55ce2a9e29aa0855d1315d4ec70ac217e35c2d4ef1592c45e88994a1a6a78af4e55512309db121c45c8a51a221429c8b98e3645ea5a18e898559171fc44c971891369394d0ef0ef2ac5f9272461b27d8108b933c5549b09b1232acd710b0e345c504ef09335c27c499230bb2f4fb17451c4b8d7117174679629f835d3f43c1de71a7209135c7085d9b6344ac8bd14f29c45ced17e33d0912725a45c6798727243c36c679f66684989998a3b414cd914e2aa858db1a23ec6686b9721c65f87d99e6989d8b0a6636c8b90b10b5c44b547176122a185ea1e7ba8a1c617a2e555063a5a6d8af0989c6898719f617e55866a321f667836cb888497a489a617e31d270c71172967b9130f736c1c51f0fb57c2d4538b13bd39063972334709091560c738d130c719e3bd271f64f80c6a389b156718931f636c69a461a60ea7d9171562767b8cf35d75)
(br 162
(k 9 30 0x4c46b9510bb3bc5896b2664ec7294b0b531c4cc769b61de9c86daea2ea3bce313f1ae558898c749c3b4998bd16a38c77a462624fd030fb176276768931562e4d305c9da2d4938699511ca49c9f9674a436c81a9e226a1854a7a52cbf05d5031c6988fb2de3bc729294846789b9431622f46c9511a64e49e8879da4cc938cf1de4a46b9ee2723dcd1094a1e2f499927112364628c71ca61c589612864f443d392ea2ac678d31c63bc7ba920db15638c688ed4c4a894927a4cc40d231ae3ec679291de5384b8a719e4dc638bf2d61b26b8ef21e1c6818c19432be5ec6b91312e3bd751562623bcc397b3dc3ec6b8c75bca589b86b9f69d8818f74cd171171033ec91a5a1314fc7b8e131a11719e98898a2636c528e317e2e84c55531c26e2ea5a2ac725711132e45555914e1ee36c951132c469889a7a176919271231f627a5ea1e1c633cb08b90c7294e50c70d34b4899275d440c969232265344397151c31c5d8cf1de4b47b9271ca4ec87a428589190b28e394548b916a4cc5d898a1e0d75ccfb0d755c5f82e99e1ee43cdb0d31aec7855c5d3bc2f4678bf1da315592760d743c43c714f4ba8ce8fb4b44c4a1a2e1372fe6393912a634558f719e4cca88db25a3ec9ea061521266390317e1dc7d849887af24f53b13b42c488639732e243c4d95f2a242c4a8c51a62ac4394f1f651c36d670bf40c769170a135cbb1611422947295729e2e40fe639a65448186997e43c7697a1de31cb544d09)
(br 170
(k 9 34 0x63a962e4729574c45d88f9b657ca889736d6b384af93f2a2344c98988d127e5257329624453d0b10b45c42c9b10b27ec5870ac21c6a68242a7a3ea088740c17e8bab62429b81c28b97636cfb10b18e7781b68f85f9c63bc53d2d484338fb1ca36448951292a184d96b1b62069095f10352426d371625dc7795b1f69c85651f4cc21622e628951522727b8d12d22c4a59c621c5c8972be4cca892d1173bc9b9431f636d3b1331762fc58a7a18e4ec9c8c517e5cc718fb2669484ed1f2de50c9f95b2a24cc45d2d27a25c9c8fb1623bc5f9293343ec2a4529b61c27185e9362c44c493093314a89772b626e9d9292bc1da6d81cd7330628e819f656c7b872a864cd0f1310e14a4668fb1de69836d312724849686d8e63dc9989f29e34c779ae0bb272394c717e1c22d8b12a250c544ef2be4dc4b87195e2826b8629da13e35c4d95f2861ae779f61393ec8184f887544d306baa29989c941266a68ab843a729e82fcc71a68585d8a918e2c4579b60a92867da1e1522f4588a50c2574c49510aa152a0866a7217a7d85e8c73844e4b50ef45c545314a513)
(br 158
(k 8 32 0xed1722a4488bf1ae44c7787313624c6c89d1b638c328b11ee0e151c778ab0a731c7b93b1f68f88193948c2550b12d6544c57d0fb5c429d195d44fcab9511ae40c849232ec9482fc989b64650f0969192ec6b88a11323e33451d0b0ed4657521e428898225034e451c9c9a618e34d331022126b8610a7262505231094a44cd1906138c4250f16210a24c2a4712c25d4225390e32c4ed10311f51ccf3141768989d2862fc1fc5f8972ba5dc9b889a9e50ca08fb36c15e6da3e23e539270a917e678c711f38c23e4cccf2262e50b1ee21235c9b8872b650c539031f68784e4fb2c44e489a4615942d2d1330852165593730e2745788719e5742e871464e5)
(br 150
(k 7 21 0x429c245c5c927119544a09230e347c848a39f64e419a8f8d324e51d032942ba8c927246424d70bf162125b508552431d4329e5345c42e49f0e33dc6696724640c2063a95f2321c25289547c3854314307551c4d8d3424938a38a39f64648ba9e14a3ed391231ee6b85388fa1245c4a9deba83351f2ec1514ccada323ec718a7a0649c9185e8bb42ce5)
(k 9 27 0x8fa0644c1ca35ca519a2c4db1f62fe7188992e1ae908a48e151c1d4730d30c744c1dc72a321ca31e8b92310e50476a0611740c72a165e4b88989711ae1fd210ef212a386a22621e36476917216282bf8818b5484719130cd2ed313222428c81572ec56d3f26e52cc54c4a09756b40d29088b94a465710a1a82a389891922642c4394f11a224e50b906a5d5510ef1a61268c975525611211ae44c35cac9212821151719a2ac44cbb0bb2323088c881a6287847ca53eca388c90b20623e899ca2623ed5117534455c5d8a09ca0e55059911f544395692f2644ac843a8e4ec878d1424711470bd12647d191ca2e45dd61276246484a5b2a424a8b1214a42444d8916a9483b5751c22c4668639ee33c6b8d317538c229491762d408744c751b64ccef2521035d5210b54dc16a4d8bb43c10940c9f98e1367b8899ae33c384e3077a264384a50934c21cb51232266688f8f748440d0f11758456c89a6e19a58877a92628d28cf13f5d4fb0d71f63dc315170a540c294b116a72a722623a8d92f4768e128250c2bd4908534c2f5092f236c6b89c90b212484708d733c224a90d74642accd13a21228e899212e4564b110b17126e818989c62727794312151c24c859711712ac4b8cd46448442cf712140c999390fb5443ed092ec5848c9312a219c769752521564a4999472a249ce313a898588932bcb509f1032125d90b109274244d126e4a442d190b51f68985a95222e3445d85a93644c4689d16221ce31b635c6985897a328a892121219c4e9372322bc464f743c12e38d311c21cca59290e342c54463a2612ea1881a6e5c444c708b919a53c93a3218e5788590333c1ee3bc8596a4dc6794b11324d4710323244c558b919a6984da1e21e1a65d9ae0c734c779434ccc50e31f636c678f71ae43ca18cd2922929b87dac22445c85790f48481941094a123ec8b8cf21e3dc244e3242989caa6895)))))))))
(br 156
(br 81
(br 129
(br 135
(k 8 25 0x30c9f1592942ecdb28614a5f8b317a3b4288d114e33c294b10c32647089314e524aa838a622a2958911424d4c312b4f42c4992b613e5f8a89da47c186628bd33c30cd11660c3314569f61626d8ce2d433c5f8528b52b63b52b26e36c3b8679ae1ae3b45f94e13e2fc4d8631225648e8d10f621c8fa262cc7d9160cf5ac9886316b16a9587714a3ecaa88f2262ce44c958b528e6189b0fb18a9b86286790a6b8b301e98a3b45397e578c391f26a6f4a688faaa15e9e8cf18721461cc51764ccc7)
(k 9 29 0x5443ed23286899caa38ed1a22d45e8ab166989770e52469b898b3e13e35c9b8629868486b94e09b63c7095136c27c7da3a28e26e3394357c1da19c49a4644c588c52bc23aa39c6226458a18a1a7a6786ba6a27a44c33c8b2be27aaa9352ae9086b9134ac30c9a8ab19e57c9097e18a2bc28271a7622cad8a726e48c384d70a515a6d8b307f344314728a0a265d8a897e1594f48eabe1514c55507f2bea48a68c527a3b52b0aaabe21c9b26a1b657d430af23a28e9e99e7b83b49e89b1629197f1f65549a9432564dc5fa5a08751c9e829cc35946c8f71c6132678b317d13d564a993b109594a198a2fc2fc9692a09898a9ea4217a3846b8b313236caf86313e1b6768d91c633c850cf18531c5e8c51b65ac5ad2b1ae4dd4d0db19e11e719232d4246618c719e2d4d10618bf156b595344c2fc56491a5a3ec6b9b516a314c28872864dc8994a0c329c718b30bf35c7b85f98e0ea679ad13e1627d8b514a8e8579852ae4cc598b51c636ca392d2569aa4e16211e3448d16a4d435c35c9f1768e82356d17c16c9311d1cc4246ba8228624c2c5852940af6148d2ac2c4558f724e27c5e8bf1fc26a2aca3a4e2946d9550bb2c4910b50cf5b45ea6218e2ec5f92744c2d410a21d3d2845f95517636a6c89f0239a2488490a12c42bc5fa2618e52ab211d31c9a9090bb35c4c8e507698e18e5689936c238b117a2d468a4615a3442fcab0ea2be214c70c72842bcbd0c715a284598bd1c635c43a4e1c62266382495ea389315125a6d8991b5142424cf08e8ed33c49cc72123dc599230c72ec474989092fd670af9b613267a861b6aa8848cf1323ece51271ae26450a6a12726a6384c9662f4678e54cc711830e32ac1f8bd16a22c598a70b22fc9e8cf13d2bc729710731262fc890c215e9a884931176294d70ab2c4294d92aa28e295133151f))
(br 135
(br 123
(k 8 29 0xbb29491b4a14c3f8d70ca0a544c8f9230fe2355d13d3b44d88b0ae94a5e8899231b45382fca53444ec295551362349e94d11629c4ca56132508768bd0fe2844c8e105b0da5f92a1422646b8a70f448c44cbd214588638852bc214aa9de176345350ef13e16c9b94d12a5549a9472564ed330294d748c424bd22615e638852aa5989a99e11a3bc8f8a11650ee6888519e31c9a8af11f26e458990a52c4db09d9da1dc2c8b313625458822425424184e1142214988a726633cc5)
(k 9 28 0x5994a36c3f96528e4dca491f0ee14c1680949e91f11a6bada27c6898514e11d5948f8a730a5545989b10a7d8c51de5645e8cf0bd18a555310db3843ec538db1261471f6508ad16a1de36c8f0c614235d490a14ec4f8910db2943bc6d8fb16c24cc730c264770ef186688638c52cc30c9197a1ae5f830d5117a47c5999e338314529ae27c9b95b28e3445a8b59de2c426c6b88333c4a55d0ee29c8f8679662ba9182b4528b130c439372a6564ad93d24651c3b89f23e2d4598d144c7d8244a112347cc70931a214a628b51311422943a87f16a51c4f8b99de56448986246538b113b33d8713b19e5f86197a458499a30cf0cf2d43346889ab628f8b108f3b4498c336c538d712b3064c4ac8cd12a1fc3b94b23e2cc3bcaf88d13638498927155544db11d2767693714e35cfb2b6186474aa88f9162d45e8a491f262474ef18a29c7695b5ac19a9a93d1661de6187698a2f5230b519a2a651c4da52244ac93d23e23a9188f9a2294b28b32763ed1311f1f636c5e8a508935c4eccf0673146f49a9a53b4314b30fb18a8998e0c635c5397e578544a50c22cc6394314e35c2ca6692a26c0c48d17e11213e5289514e2cc5f96b2a648c24ced31452430d471b6614ef0a50512245f88d1ae578629c217e23e6393211a2ba529220ea30c094db0ef1745988d12a5086188727647c6384f95a564468991223b4508a72463446d8da2f40894ac99986678448512524ec3d85917a3144f8a70cd264384cf1da4dc284b324611e18a5789f1362f4768cf30c4ecbf2d509))
(br 132
(br 123
(k 8 36 0x488872be9d9592a651cc689f15611486b4a2241c46296506a1044d8590c4678e12925f4b68554a5344174a116d234568991552563a88697a0ea555850ca11f252d2953226254aaa7a5349185f95f05594a2843f8ef47c9b84511f2cc678689292f43448d15a0ed1428f89d9124c4708cf3140e29d8db0a513e89aaaae8b2831ca56951d0d12ca1b65288f98e1665f89197a24e698b8a7630ada894aaa5349b8cf4b4156958a526244ce18a128658c4ec58cbf15a284a18ef17a8f8bb9a25343bc8711f24cbf871ace24e4ed4715335caf92316623e6d82ac59a4e36ccf15d24627c708ab0625dcaf8871222867692d12d34c9e94d16633ca991d14336caa8e331d7503195f31c679291122fc329551a22b46d)
(k 9 32 0x28621c5088f83f93126e534638e135c9388744c918b309f2ecbb93325634c244cf0e354462a964c4a693710e31c4d8e114734cc18b32ee49c6792b246578498579c6a9849cc509f35ca99862461c68f91d136314938ee15d35d9d0c716650cdb0314314a524e474b883892a2a2b28cea8221aa58b50721273b44715d4c43b5551553951f1c234ce318d23a30ccd8931a6999572465353b0a398aa482ac714b45395f12715b28e949130af48c998ab050a2662862a7608949c9f0c51dc49c2bd7f38c4b4bb0c52ae4982bca512a2444c86b0fe2d4498ad1660c531c4993d2ec3152713b18a24ce31491262954725a29d1f1852b248ca49470c34b427ce34dcfb05099e11323e8694317e21c51d3d2b26295f25611217457a521c6a6893a3a286968628cf10e3344f84961430c650ab36caa86697125412d0c49394d23a254a131227c2884919a7089992928e47c639851c62ac67845166194990cd15530c7095a19e30c1c8bf1664f43292212a27c6188719e534938a131a4a4469a20895341d4a12ae3846882ecdb15656cab95922628443b3a0ea62867a6223e4353715355447d2b2d4ef0c528e1425d4a693715e2d5132be47c4f8cf1753441d4912763b4529651ca48cbd))
(br 137
(br 145
(k 7 20 0x8f98a7d94313226c7087d91e1ae668bd09934c3dd6f04689f1262f4489611362b55d1621fc8b0d30ea2cc4c83a97a778ac8f72bc27c6b862b1e3bc57986176394574f705e9b27785e85599a2ed1f0d31ee4a8578fb18e35c8f98a9e87796a1a630c5d88faca2bc4a9a207b8bd264708d70f734c9bad61ee728ad16223e31e7791651c224fb0d72ec3bcc311f17a5aa3a2de63d27)
(k 9 28 0x35c534126a58ad1622fd1f4ec26553266564b38bd0d70ab1164ad410a62c42fc990c54cc2e85f8e533659c4693316263c933dc5983dc8f8c25d8384469263142653313663847d3b17e63c4c5533441a23844d8b15bc24cd71663184787b34c5a8498344ab94d21a5049493124d5323e5746288b1622ae3d95516a4ccef13b314d718e63c8e99f30a2f4598bf2ce5f433959176344718688ae916244418e11662646995514a5f43f9ee2d43459b1de4f84cd670e530e1aec7877ae61aea692116b2bc638ab55c2b986045aba264a51c266cc797d25626c8e8c31de23aac88e96a34427cd321c0d718a4a4c32863845891f1ee38d6b4dc0c530c6bad668c998b32e62fc1a66297a31c6c8ab0c30e45a8d123e1567b8e325250443a4e0ce55c6893316250c4995118634ccf9f60314d71745d9863dc2623889123a4f95d11d2c43144389f1a2474c298f2ba0549da5204e344e30d718e2fc868ef11d38c175a30b16143dc911c2054ae9321861a6b28e5162614718f70e44c4328cd09f2ec439292d44a54103593b27c988b509f5845d87b4cc4f48695731e505270d30fe27c27cf717e15d4ed2909f38c708a090e2d44ec578c52ea909272942d40a13bc6733e1aea88e530c9989493e7d82d49f1de3449889d9763949e8c724e3ed1f13108b1733bc4f98666c5f8f708b574474d10b9916718728ef1ae8f85f8bd2762ae8f8c70ef30c4a54b1c24c855d5d5042d677845aba50470a4217e47cb513129a1ae9496510e67cc793b23e1ae4f9f615152c7d8ef2de63cb18671ee31d3324d47))
(k 8 32 0xc35acc78af17624c558969b6574a094b0a89a23b4aa8a52ba27c96863a9656c999572d666ca68a726254ce30cf4ac2fc234db15c5d9831c6564c58b32c68f85f25a18c699430bf4c436c7f1de163294270ed2bc17e558d30fe36c7791d0f6a985589dad636c68a4e27649c34c959564745d8b31c62bc9893e2622545f8bd18a9b8958c533cf712727630ca59432aa4cc1ee6d8b518a2fd1f256af838d1d1871c6938a531e5347b95d26e5046b8bb0f74cd470628a51764c48e8ef28617ea99372be33c688a73dc23a4cc768e25ac538bf0fe314e318639857477aea3b46b91d2be194629492aa2d4a08a529624ea195326630c9b04309936cb888b1a630c9699a0c7112938b119a314988c31b22be1b83fa662be3184ed7530a4cc8f0699ae2d46195926238c9993e24e5394b12750c30cef2aa18a4cd370ef0a52bd1d17615e2766b8db4ac1fc8e8ef24cfb)))))
(br 98
(k 0 0 0x0)
(br 76
(br 129
(k 9 24 0x30a8fa4e19e6b90f11f4f49586ba461274f4c31174ec48cd30db18624d1313529e4ac5f91321e34c1ee8b81fd1347c9193b57412745c95b3a48ced0d715e544395332564d469aaa18e47d2d2942941a28baaa24e8f8f71652ba328851276143dcd708faba8988f9234f444d3329a1b2c884f56515e53c6b88d312644af822127594a687111a1865684f48515ac28b217e47d35045b525a8b12444f4898b129e2d4638e307194745c76869a4e3dd3709e8b09ae9194f57c4ec4797e13745d4314d4ac6790f11755431c6790f28699871a6aa287191f13313f50c8791f22e4983a8bf322254d109324ed4872a9e27a1269f8ad35c718bf12224ec29435ac2fcd10855f44b09394328e43c67a7aa2857c9f96b0c62b447cd114551d3d12d3945d0950ea214ed11f2d427a5f8a199e43c4f94f16a2bd6109f96b47d3511f15e30c438951a210f31cb30d764c5a95748c31c1fce31ae30ca502fce329e634a294d30619cb38ab27655d171eece8364c70932fc5789b16a29ebd95114543c5586994a4cc34c34d4f3dc5451f44c30c2b4870ed2943589516a44c589f68e97e50c5a92313e57c3d8ab26e2cc4d8751423ec50c51cafa3e45c51d3712728689856a6628644cf70ab23e1953d31c7282d4bf1b64583a8ad2346b8999861ca514474b533c2bc5e8a554414a9b95d28e4f427d1d1554b451cfb18633c9589ba4669a120db1c644c618951623a88b0b5162584cf1ae18631c529a619d2c58d1562cc1cc578951625542486d0ca9e8638c20b25846192d5945685a922544e1)
(br 139
(br 61
(k 8 27 0xbf1430c322c6b90f1433ec8f91315e186a588d0af34d470e326c4ccb30968c71b2344668e523e258af3dc5587d92a7b90d11255cb99550d32fc5594b16a334619370bd1861fd1325a2526b8899b21b25786babe43c23c6b8a71b27d83dd4347c2fc668910ca184e12942fc6194b0af35c678b50b331c718679ca12a2fc5a8d715e8f87790f3ec2269985b19a7087d9a6498698f72ba3ec639332be29c8f94321e3bc96a462ea47c9d8851b2244278af0d635ca58638d33ec255232663dced04a92315e2348f8cf2242d46d0b5184aa850b220af48c618ea246708449da244b1)
(br 71
(k 7 26 0x48c5a9361fc5889344c26cbf18629c55889a1a33c3dd3b19a246254ef2aa0ef17e7ba3e2524348f95e4b427c38cf71de3346791f4cc31c8d091a4e3bcd70cf0c33bd370ef1234cd0f13757c44cbe94b04f4a45397512628e5892315547c718ed3ec11430cb126e16c438b328a184e1)
(br 51
(k 7 22 0x778728d31c61c6b596233cd70b627c8790913618c384b52545585a8953ec3ecad0931a635cab89f29e4dc2e91f21c2caa1a461a630c4b0953b452810e7d9862ccd10619f66387d9430959866c95724e38c38cb50d74cc558930e33841c65a9de1de598c88af13e588638e147d130e31b229c8f9091162447296515e33c174b11da2946397a13634c1acbd1c64745695f24e3842ccef0bd2c444c58a761662545590d33cf7)
(k 9 23 0x618a72ba51c5697312b35c51cb9a6e0c317e3b4a395f594998a731c44cb32ae4ec86859a3e116678b504597e21c26c9d98e4ac2cca70bf59c618cf0912c4e305f9ee1ee678d62ca3dd0f0a52be4fc22d0f1ca7d8528e123e4cc53887926256718899ee1ee5588fa4623e4687d91f276a38719da23e3bd5f0e30e31de89877a56554878959ae25638d3b0ab17e554538ed19e2ccaf055a265b43952b2c25548488997a69889a4615e1a66c8669de5543fa6e2660d662cd31ee43d650d318e2fc34d374b43bc678b31c62fc24ce147d6b0d318613643c418fb31c1c65288b2146b86399e17a5685e94e11634cb30b31de18c538fb1c630c3ec7f11d2ea3b53f0d318631c713643bc70a3e17e2566b8f71663845388fa6633c5a8ef12b1de698b2a1e49a86158266b58b5926778bf09f38c34cc716b59c878fb14517e30ccf11306b1c669a6e1c61a67b9571f625834d130bf24d470d316b38c5285928e12cc990f1ee3ed4f12b17e6b81747b8ef1ae5547187792614258ad63845bcfb2cc1a66b8c710e2fc4ace33b4aaaea3ec619652522d4669372ae4fc43d9f0c360c3ec2fd2b49c4dd3312b59c6385f8284e331c214d72562cc2f4aba520ba778930d318e2cc6c8931ae99a260b314e614d31853bc728cd18e7bafe1664dc6695f21e2bc538c32ce35c958ef1f6918718cf0ef2cc7d8e50bd2351f0539c624e5f8d727653caf92b0c747c2fccf0d33bc878458e52762fcf715528e7d831ce326e7145a83f9f653c598d097e43c584cf16552c4ad571620e35956b1274ec57d235142fc638d727653caf87199e07f5f49d9f655c51cef21e19e52d330e347d1d0c719e1c65f8bd13f43c5b4f715547ced50c3f))))
(br 135
(k 9 24 0xb28a507b1ee638e111a49c9a88fabe4cc48c9b113246778a70932c42466c86ca9631ccc88727a5445393321214a568b10932bcc307795124cbd0c3344554254ef1ee514588a726a21c9b99a15e3bd470539864f89b93b2ba4245784d56b4ac9999e16233c5789514d334ad8d917e1ec45889a862aa424870a8a665987798e3b459d2929e1268f85fa6e5a889a6a4fcbf1353844788d1de26c30d2b13e0b5424cd1652aa3b4910c34f416a8f9421ae3bc47a660bf24d510bf34423e5a92718e1dc6b93d136344cf0ed19e5982949998e344359510fe2fc3109f1667b85f8cd2c45545f86baa231c7694727a33c28e49a3e60c5b47b13b594334cda4e0854ac9b8b121a618555290ce2fcb690d12a1a45291f44c2145a8ed24419c76a46579b60cd0cd36d652aa544338832de50c4786694e27ca38a109595e23a6796a1ae528b31092ca4d4428911c22528e93b13549c24d3d16723a2e8a51270892d4db09328e3651330c11e57943122384a896216aa283b8db28e35c319551de23c8992714a2b48b11f11a56c9e9132de15c554ef11d26c3b5270cf4243654326629c4d53f31cfb)
(br 137
(br 109
(k 8 25 0xb52fc4491f2d4224ab2ba384b093d11f2b4b998e23e9189393e23424c9b13f5449589395123e998ef05098e2d49393f30c598448779862fca28e12c4334d113d058ad2a38d2a1a27a77877aaa4ac2c4488939dea9894a8211f5453b0890ef3341d4b15342c46311f23431c5f8d127e4f4569091223bc9b068a7a9195e08f98e4245287b29e26c41a4e2ac2d4bf11e1364f93b0bf5442d4ef0bf4ac31d3309117e588939a271818e9b94d24649cce9752a25793b27e3bcd3)
(k 9 27 0xab071a8a9388726e2c45ac4a44a537294958b329a24ea9852aae1b214a2e8b335c35d3b13b23ac784d8d72769986b8d32c4294fb0fb21cc30a1a768f89d85f9ae284598c711a384be8511622f46894316b34cf70b593b38c7b8d925247c4a9de0bf13d5d44a8a996a4ac588559167788f8c71160ae559c623a70855a96252c1aa655c335670c25045ad2b1752f4d1854c7092b282b5b0e21c54cd111f18e8495d1654a4a282d9ca2a2c19ee1ee2765f8b5296a187788f2861fccd98317e5f4c7a7e1ee4fc9b266129106638d710e63c9594b17e22cc30c31ae7d92613730c7b91f27c6bc1a694818d1d59cab96b0d323c998c5a4eb789494b1de49cc996b66c38c49cc31ac21c578ef1ec23cb3b0a24e5f84589d9dea185ccab9853122f46c8b12da294e32a250d0d0bf0c34a4569330d6214579ae19a16a6c9f608b21cad95d2d650c6b90d0f64ed1f13b05f9c24583f88e9de3847baa20af23eb588f16c43509282574545290f750c2bc6b0f74cc7d926a38508e513d2b4708b6a522ac1d47299a1c65289e9431ae3451f0d92cc284448e12c423e6396a07531c7191f1623bc5aaba16238c8f8ef27c142778b33260ef5acb2a3e1c65a89f0ef6c43d863a6e2c44f431d1f35c31cfb11f55d1d04f8e31a663c498b31ae6385a8e323c58a8a15617a59d5d16647459d7315d39434d4712236438431cd335c6883f95a18e6684995e2a234c528ab04a1ec339c60a1214334953466c45e9a528e21cae89f0d2244b69de0ef31c5ea821de644b13dd23))
(k 9 26 0x16a5544b49e866a3a19aaa9850cd31cef11f2cc224870db1942856505099e728aa9a61ca9194509da3e4a8ed04398e5284742bced27a554e319a4b4699452fc31c7187197e14a2fcd31375744753d28e15e2e8ef11a1b438c5f95a0c748c38d3725618e559331223a82947198e3285799e7b8578e52aa594569ae185534b29451661acad9370939b64dd3d2962541dccd2aa14e77877a5619a48c4693d15e1b6778b347c334d7047a8a678668639b651c6786d1221144aa5a1b633c949231a6294933ec166294f72ca26c768a723e51c34d231865e8678712d69d95e26d2715636c99893116266678678bf424aa9de3442bccd0cf1cc1c52b0b10ef36c7f0ef52c33c6d98e1866b86d9474dc344126668a136c678599ae19c2565995619e8e87795307b49ca38cd26e5f8a388eaea639ee1271411c4679c62c4a28cd2be26c6194d26e35c8f0b12aa1945988514a1844486d17a3645f8c71861de67a5a26e36c4f9551661742bc509622a2958a512618e998ab9c63b42bcd105a99a678998cf47435c95a9612b33c953ed0d)))))
(br 129
(k 9 31 0x489b63b4a68b114223c3fa4e24c8b9330ab3dc4284ecdb16618cad9332121d476a8651c9187b1271c65a845c4597e1c65787b0c629c9197a22e4d89f0d116a878fb02d48f2ea51ced12d29c5f8a52aa0a719c588fe27c729172662843889330c186448578e22c47baa214a51c9195527618c2f8d12622d43dc732be3ec4d85e9226c851c389864244d98508a254a89750f627c1fce515e284429ae2341495945e8b32ba2549114a2d4e10db07697e389570a62f43d95f11f23457cab2461b6479090fe11f1fc58a2e1567d89e8b10fe6186193613d55422caa8439f630c4cd1717e52815555254a68c385527a25484a3a09ea3e48a5a30e58c9f9511361c44a9b22623848e8290ba29c6d8451b41422248d0ca1b4294710c630c4d909394d70891225943a8952aa11c22c712122fca88ed0713443846d0e526cf72ec062234269a123a528d9142136aa83d0da0af45d7b17b4b4046a3aaf8ea9e85b48993323a45c554a526c22aca122294aa97727644c9892d2145f8689650ed10e388a210a1946cb0a175594aa92d2264c4c28b20b6aea4695512230c1e9652261b49688522413e5785fa125a851c36c674746b876a2e4cc908f72a61ee2353b26210e45d0907690e4243197a0c6968b550c28e47ca52b623e908d122625a9e8450a50fe2189688519429c488da14a44c4893d42430c558e31a25a83a87f284998d949cc7)
(br 139
(k 9 27 0x1134fd2325666c3b88f1231ee468ed08d27e878832ec35ca70ed17a578b50898ed48c4d87508e0cc2594926220c878668c62f4c70c727c14a6b8e51da1c4a59752ca2144f8b51a23343f8b309b1b229c8f953292639562269385e9310ea474668254bb22635ca514e2d44888796249c4f8c70f72acbf066a269b88992b1222c45d9860bb2fc5e90f10a1d4668b51867086b8729863445e8d917638447d6323a2d53304883f94a6392b1763844a85294e2d431c4794330c31d3f0c61765883f97e0951c423d271064b43dce109529ca6a8e0bb2f4488b527e3642862f47b22663ad604497e639da1222d65f8b527630c4fcd924c29c49cf72ac16abf9691ca2c45f8d927ce30998638e15953129222c4d93713730ca78aa9434ac4acbf1a543c4ad4b16aaf8a189b1861c4509570ce234948ed16a19a1b23b4a787711e484594b135c558729861b2ab92d2ec2149f10f3445984f9c62421da8e96d28e30c898294d92ec224a716526c9382953f3342ece51274b430ce331c27c498c30d92349d91312949c27cd719a578334b138452c70844d5d23a468b51263451f3ec5d4688bb26626c51db5122424c697d25211d1d4328b3534ae83aaaa2c42c4e10d935c4748505993327ccd1551621948e92d1225d4448a714738cc304745a9262ec751ae2547096d0952c4be8916945542bc618bd28e38c708ea25451d2d0bb17e364aa895122d28d71622e8938cd48cef)
(br 137
(br 163
(k 7 20 0x1b630c668772662da5d8b2aa21ac5f83348b1766b89f90f3ec5b4c711d2667b88f11d0d931c778bd2ea3dd43109234948bd08d364a50bb1d4235510da3843ec9133238c22cef16d0c65a96557450c5e8f713e2347098d4c43ecb693133231cb896953435c638e51de534344f70c62d424c9f15730c535310a8ada2f5650a13847f1231863ed270bb0c738c30c689de2443bd5d0c31fc468fb0952c4244e10bb4253d)
(br 67
(k 7 29 0x21249aa64ac9d88f142214488b51a22f45785d18e53c1c4f71c64dc50d1f0fb23411a6b8c71ee55868b1e2a64d824450aa62d4e124e0af23e5546b8f724cef13b27c2ec688d9162136718589ae18e6188ea1e2ae938e10b12ba778298d715e27c878ef1b22f4458ae9ee5047f0d924e5aa460ef24e6194f14a3ec5a849a3e3449f8d708b122294448b51a25d816491384db)
(k 9 25 0x55cbd2e2534c198e24c5894f21e252bf87b23e50c1865049192647c478af35c55c30cef14d49d6b0c70af126a986e0c748d3706ba1e2bc30cef1c653c31d3768438c4997e0bb35c5f9271ca2bc49cc736c0c32ec289ae31cb587791a534a18e34ec334474a68e51a25d9430489c25f8d718e18e999ee1f615e1de55c7d98626ea785796a3444d9b618e718ad8ef1c61865891f16626c70ad62345e85a8d11865aca08bd0a55945895623e55c5d8d72523952305305336c4a8d71560e491afa1de174d906ba1e15e4fc5f4ef2125d91f2465d4728b51a22f45f88b1c64982ad6b2124ec5d8c724e27a23c6b9271ca918ceafa4ccf70d707b2ec4d94f27e126778bd17e38c8f852a6e14a938779561c6174c70719162fc639a3155424f716b2a631ca791d15359468a7a1ae2bca793f1c63bc6c8c71ee5957d16718e43c9394316255c4747d90916a39470b0a918ab86197e26c77871ace4dc3b8b329e23e38cc70892d47085794217e244b11872ec29a499a26d84ed38638af1de2fc47c6d9761125a8d117a0ba618918ef18653c5790f56c3ec294ab1fc61c848cd8b14fc4596b2961168f8bf1ca1865797b136498a096321227a618bd1a22d4534af2ea156cd86b9ca1de5f8f603f58c0fcc74cc35c54cbb16a2fc3393b26e31cd90d11852ec668bf1625742c4a52ca3943bc9b15349c3bcc70ab53c999eec78a593f26643c8f8d70773dc30c578fb16a334509ca23436c918fb1ae43ca795710a4ec9991f1126386d94d49c7086d88b2c49f)))
(k 9 27 0x1291c63dc3eccd2662ec7b9311663b4488be8e25287b95619a6187ba7a6387288a19a2a8388ed1ee4a4478a70b232866aaa19a6b94b0fb2542bc639471761c6938c31ae5f8488753845d4bd0b31f630c5d97d2664a4aa9de18638c334718bf31cb50b507f31c99871a4e29c29ccd24623431cf71762545549134448c2463b8aaaa64f4769761312ec9e82a6aa9264ec30c874ac428a191f31c4ed5d0bb12930d2309197653858a9e18684853b0a334d70ed2862349b92730a1dc539ab3323445e8910f631c1866b92318e295094cc014a564249309347c90aaa48c1266190e57c24d1d3bc4ed471472d430c9393e061aa20e26895e4ec319331421ee668b10a1384488579da31c1da5291a2764cc4cca519a9384587b9a230cd291d3bc55430caf0ee4f44692730a9584484497e3446389f1365a9b615e24c6689394331c46866962276598499de254284778c72d410954c932ec47cb292719aa38a3b0a13331c3b4c30c751c9f0c32a62ccc2844a52544668d11624ccdb3ed0f)))))))
(br 162
(k 0 0 0x0)
(br 86
(br 166
(br 114
(k 8 39 0x2522bcc313e3dc4245e98e52445d4114712643cb292b0933dc9b94942cb88858f715250c519792a22c494a5a1f631c4e9290f76045c863a8e9086387bafa4249385f25623c4b86393e2f4ab1135ac2c41750f26e5985044c88916261898a2e2ac4b8f72164b50301428990217a8584f87222e2585d13209a8498e22624ea395e1132f4f714725c45c93206718848ab11729618687a6622e4ac2d94f11a27c5595f2ae2cc549272922bd291032ec4b4b1094a7a2ed210bb31c7b807f204c788b11e1ec9ea62618971222bc598a119a2c4138b90908fe2e8391313dc6386313d24e4fcaf8a12064254313113e45c938c72be94824d09264558b691a2a51335c1c50f5444593d15e1749f86525620c3b88711e214af8552425b46681f694a4e4489b09d244508819621ae2bcb916a1f663849cc738c334f712150c44ca911a07144c6193f2ec49c6181c52931d0b09b2644a485a925042be299034b4db)
(br 90
(k 9 25 0x119384778b91a22325da6e8e85ca927b84d14226e42d652661ee0f65c8b32862a41449114298877a2610f4748908b4843dc9d2822ae15287a520cd2528c93b26240c9f9411664845089d12244caf36c2666d93726227c948af3ec3bd090ef45c1de8e92722e7182bcf72644cc464bb09a2746d8daa4250484899a2e2169893724e14249cab87f4a40a3a627da1eb285d9332524c451a9223a1de998a310e4dc93a7610f256858bb40c55c709652bc52c9087d95e36ce330c1b640c328892164ec49a2624e654a78410ca1d4c09092068788790a2ac4248115226430cb912e3dced0f71291f64f84289b0d62450b0858d624e42c4da263348c98628e3bc870488ba2685250b1474a47b9122d640cab0a909b40c44ca12ec244448489f650c48485132464ed1210af4a4ab8f7152186a19410cd524224ef5f41129393f2ca43c50d1d1ee24e2a4b18f723a33414c9b15661d291132162269f9272762ec98a326d98e1da344d9)
(br 170
(k 9 26 0x1724b48590314226471823ce30bda264f84d9b6264c70c73443449093125c1248990b1c63458d11d01489225c6893151c8797a18e4241c8d711251c250b12ec28e8190b15e6c85e85d86249842c3b89f2d6618619621868983112e1ae4b4a30fb31c31c8794311e35d031471ae6c87796b28e43cab9171b235c4983112e5d86c9033dc242779031ee2ae9494925a4c4db08997226430cbb1b25799a11638431cbd0bd3dc8990f12e0e41c610263ad60e45e8b304a4f8af08135c474871b22243445189116625a6b887a062e42766b9ee1de6c8b5861a2e719261ee0b92f4e30e340c6c82399a226858a7af211d3bd3b11d2446888589313e3dc335174c4364d70d715e38ce151c11687827c534cc4cd0309b38c4850b13f50440d2d129344db2142841d45d1122442bc4dd6b30c3dcb904dad66b85e85d13e7784f84890f30c859c20f75ac5d8cd0e46b933474bc885172524a08425d54a49694b1ee4c421c4c4af172244bd09142c2e5210439ae4b86199a1863349f1c64983dcbd36445c6b90f0c30a4228ef2c411738cef1ee18e7d8d92062124b49084542c3dc499ae1134246688985d1ee604b68b9114988d92ec43c148ef13e114b10619762f4719c22925e49151c27a4984b89b2c4458a112238c638bc97619a85885ae219a9b8b4b2a52498844a822f296866496baa2144f89b26e3dc42cc71c24c466a526d8aa0aa5249582a91718e4a42850910252d312d21a54254306a262c68a92825d4ed)
(br 178
(k 9 29 0x18627499b1e21c9489f1a22265c8cd1564994f0d745c9b84ea4e13a5884909b31c6c84984f9ae7b8bba8613e21d3b17b24e71871a160bb1f638c63972334c293f27a584a490f26609f44c9e9790cd42d310d299a1ae618b917a43c578f7032124638d91c68ea8e1ee11744c274c318e2e42acf71170e4334d92826b813a6b92944c464f71b22ec7113b1869b88313625285861881a1671ad610f1432eccd1c6176638d1092634ae812a520931322c50f2740c44d94914240c4c95f26e22471975162124688c724eca887b0215e5c8879ee25249d0b10b29e4a52d0bb0d730c5ca326d827a6ba26284258a91334749691708131c385190fb4a435cd90c334422e618a92a2384e309326649c24d172e424c71a1622645c639271f643cbd113216262878af0bd3dc43c910af3342e51911d13d24cd70f71ae70a8e0a6252618e31162be6394311342c30c8e8822666b8a9053244a49411274b45c861a32122689b6428102a89632964cc208a913625c4396929e4fc8590f1a260481a2638c6d898a2e7684dcdb1f62c43b94f27e21c9391d10f3345e8b91a24b42ec25a6190f22e98898a6653c42d3f23a1f63f8bd1326385d8c723a344899170bb2f42ecb11327b88b9370d13dc3dd1313a544c787b90b43c43c932821868c87da522c4a793e21e18e939da0bb44c8e8cd14f4b4a09371171324dc878b946436c8b089a669e88192d31c54c851130e118e458991767b88190f1861868c91349c30c4388c9723344c91725a2325893a1132766194b10e36c9f8f716d43c4e981162264a08b93b444c43d330cd3dcaf94f27e4dc9389922e949ae18e20645c7b9511461364fa3a384a49410c742c45d2938c65)
(k 9 26 0x2e48784f88b3dca487b95e54436c89a521725592d0f745c2bc22d1338c21e286639b644d0b09f0fb23a639b211636cc78e325244c364fb22e598859c209145c0e2948d9474bd0f7654669812a66148e8c713157484a26109226a389338c3dd190d728e8b830d8f18e4745c95626238cfb061a424b4958ab22e464988f742c1f66b9622f24c435c933645a4b89811b25445894132245c544849de212a485d2625e845d032122a24f51309b38c85881a4e1ae7785e84598e908778899c62c46b9861860f72651326240c8b90b4656b06b90328e5e4ae88f18624c8b13a42c778fb10b44c40c619c612d3349936c22c245170ef2166386d9f62bc45c85a4e216bc877aa218619a778909b64e8ca8b935c3348591315e1fcab8a91224c4908c710238c708b308b2f4f70ef13a35c63a821ae1de498c73640c32e5212921b28e861af23ec8ba8e42aea1c6186778619ae3dc4688c98e53c6c8290725e4228c291327e54457a82242614fb2660e12ea25c548c734a284448af1ee909812f25447189132a53cdb098aea45cbd0c74a40a5475f40f74647183a98642c818b11663ec6c91717a6049096d122ba93326e43c228652527688b8638818af113214e30e318e8b8719ee226474db07b90949c8e9de1de36c718490d6094638411222e45ea5a23a6c8ed5d49489688a688bb)))))
(br 109
(k 9 33 0x9d24e594af9571ca544468d147c998aaa7e27e989230c72142fc972ea9693d24623e9f8539622e2265a51da4cc598d11862d447cbb11f5fca49630639271861f8632ee7289706b9ee1ee27a8e10a4b48f1650aa384689312d2524d697d1863b45aa521ee5dc4b95324c5fa322a6958e309695d28234449a3e22c2f96310a0e12ec5a8d10a753c1b85a866a424a48b045926b195f0cd2153f11f51c3854b0bf1ee4788f8ce0b69984796626c9b88f94612947c3a9772ca6385f9860c70be909191264cd130959ee24d311652924ba1608b2326b88998e48c519632564b4938f74ec4c44c46052144c9d92330a5d44e8859ca176768a329252c4c52d25649c718d10b53dca1113089a424a498a7e4ec498a714651c9394f3ec5e442c57cb8aaa909370ce3dc4b853ad66ccce88fa822aaa984b9ae2ae2aa89a520275b489b4a2825c4b518548c3854916317e2e4588b316a19ca48b198635c4b8a15d42949527649cef04b9762449096316a23e63889a9e266c297511f1de4dc639211864acbf14652c9392d1c629d1d0d71c606b94e3b5211ca2d4a08d11f61da2f871a4ea793326e44c4c825a709570e11769094e23a519711272fcae8c71753b45a8439a22e24c870a924cc19d4147c2942fd2d2ea4ecb28e52a22344ecf729226c8f028c5a94122c4b8b111f2fd2113231c7d8d11da52499abe0668bb1a253a3e49c2f9130b8a3a5f9332ba584b493711e3dc4c9492be9f8668c72be25cb18f717e53d0b0afaa651ca79632965a49093f1654dc53cc71714cc2e28f9a22d459431d2d2661cab1aba12153d0b15349c29c7b88f9764cc9f8b53842ed3b4645946693323a3b45a9a51ca3446385297e49ca090b4c503)
(br 97
(k 9 29 0x1874f4fb252524a0909113242ae8ed10e4b411e7daea22643c95aaa17c27e3b444c429312be9190f31c498b790f51c998b325685885842a1e574b69492122f47f0fb474484126aa83fa3a2aaae9f68b818e359f63345893317619c43d1311621e16ca30e20fb31c5385d2422c4519511165b4ae90917a3f84f0be5288b8aa9165f91908b88b8fe4ec4ece124689876aa213145ca893d4cc484998b28fb24d2911749c9582d8bf2964dc4fc8f2e667c9195f2568c84c491aca4cc4f52122e6250f049a1e29c9f8b293b28e21e4597608b28c8510f45d1d1175242924c4931552d69e975424969ae06b11d15d284fb31c2f94917e5048c96a2265093b11d43ca492b2be2f43ed2d2962fc35cb112b5dd550b121c1d4a712d19429c8526e2a24495d087a7a58d2124e146ba8939c648c504948a72a2694339090934ac9f95d1421464887f0932ec4acba97a2aaa4863a7613b5550f12144c4a53707f15f5c5330a548d0b084a3a584a08a4a5257490a2e0ea4b49d099926242508372922a24389d2d4ef)
(br 73
(br 107
(k 8 31 0x970d3a065949d92d2e48e92911d2645ad2b2825cca589d8a713d43ca39f62267689d8a3ad610e768a314a56ca083f29612c958e52fc44c5c8bf1da84851d1f276bb80ac3d90f2561da2d97e3ed1713f22e4d8538971ee4fc8794b23e26d330a32123ec4da4610f2fc9d90311a394334a510a3bc999230ce598a893b1193dc23a76a1e2624589f9f61da9e9a72920ca9487b9634849689892d2e222e9da061da27e7daee2a243c294fb2464b4909c22c622e9095d25ac288f91750417c298fb51c33445a6244c9588923a4f4969190c44385f11e47c2881917238422c22ced1543689d165204228592463a87b840a6223aa8898a7a47ca49411164b4950fb1312528b8531ee55c45d213949987682a8ed19a39496aaa848898fb2a63dc9f92b25a23a879093bcbb)
(k 9 30 0x1531094a4909330b303aa1659466931252394c189494a5f86711e0bb424870b2a164a472932129264d90beaaa5a84c48497e768948a9a3243c3d92121247c3994e4ccf70972ee21d4123a0bb2123b48c93111a3564f48f3dc8e8e517228c53a460849de2fc3dd21112aa82fd21574a593f232232769311ca5cc17689aca2424ad0f0bb48c3b4a7076a625542ccbb40c3bcd908726d170779764c4d10e5090a62b190b2aa62cae89d1ca424528ed0971cc96853a569f89faf6216b78555171ca7b8949de256ab97e1032fc870953443dc9b10948ca58818bd28c22e8e9b27182aa8593d2ca3945997e13c9491d23244c45d1f2fe5bc3dc9e9651ca4648e90343c45c9584b9de46485aae48c4c49e8ef23a4b43dd0912a0ef2fca52462ca7688497a14a8188b9b2394bb08b97e4848f92923a2f49692338c0893b41b88b23a55c878810c614a7088f2fc5887096a364a092309e334a30b334442c40ce31de2cc8712b13145ca0884a5221c2fd211652625bc4c8b1206878e50e12d45985f92e48c8c97f23e23c5f05d9de44c728b519d3b12b21238c4ac9093122e7b91921659445c719b25e40a33dd0b23a4852d02fc8b484879572a21fca49192ca3944c9095742ec8ba821ee43c4c919172594988e52ba5a866a461c645d1f0e329c28cd126619a81a8e0ef0065bc21d0f11314c43c370ce1724792d0ef1cc769763449189b14e4ecfb))
(br 67
(k 9 30 0xed1de2ed290e355cd095f2a636452d1d5549f8425a154445d6511d40c4a4b4afa52414aaa97d0bd38c5a8d29173b47792b484121294a7a3e3dca482ea52a42524aaa763bca896516a4fcbeaba1da44c90a7a252206d0a5a1762ba818f74644ec0ce8e9ae274a49091ee1da9e94b27e49c4652b1de5f44da1e17631c38c3444dcaf98e7788f12a1de90871a2e40c334971295949584b8832fc5390f176528aa8ef2824ac71afa52440d190c70952fc5c8a117a21468a7a071a128f91922676a1629e2065d95d0ce594484ed12947421847a822169e89d0a54aca88949ae23a8486c94e1ae968a79c627693831d0b28c1292950b16a4ac9395123a5f44e8b122e29cef3ec424e32be1fcc712e62c424fb2524845d50b1323845885299a18e8b842ce322e2167d9de4ac28c474fb075424d704b94a22c3f8d72fc3444b52725425c8b8a8af642d650d74643bc474fb43c18e8490f1ae7b817a9d8ef1a2518bf0c73ecc586b44c2f43a90616217c8b8d10d722e344b7b0a38ca48bd34a4648587091e59445c3286b94a3344188f1a242c5ea3e0be22e8f90b0bd38c478769f6638818fb1fc35c295091b25f87ba1e5d87d96aa389085eaea544a4847cd74649386ba122564d85296536423e89a3a1da59890a1e11d294ef0484c7212525752ca5088e93d1de4a8669091f696831ca32162cc9690a08b3dc878852ea49c8b8d11b22f4778fb29c4b4949211da1fc8e92b1763ecd294b27a364429651de42ce30c72d523)
(br 61
(k 9 34 0x8b2ec206768fb25a639232521f640d090974dc48d1f0529ae5384a4bb0d74b4424b327a51c48d2126e49c53d031367b8848c71fc0fcbf0518bb43cef2660f711a20c1b8531b253ca090911e3bc35c3dcbf2ed3b2661ee668b51323442ccbd24e1764b8a0a061467d89b44c34e264919ae40c998d116a1762fc9694935a5f4ae93316a3445eabe27663a3211f0c748c5093d4249391d14e3bc7d8e11b22f4588a7a42718458bf0bf4241525398e08b2ed4f1a24cc5a8aa96223417e2d8a110629c990a717643c6692329e2c45f9331551c24ecab8cd2e248d290bb2762e44689d9c2909de0b12ed030c73944ec2fd1323247ced07b8bd57c9b0bf0b925a1fc4d8ef31c919c62be48c3b50f1623848994f3ed0b1292f4688c719a2e4a99732065c4c488fa8251c998b590342476aaa24240d690cd5f44a4fb27649c91890ac269435d7505ea4e3347092313ab28a78d71c6384468bf4c44a5490bb2068c8a78e10bb17e1ee818709c62f5312962428f8991624642065d899212384d7131242918988d726e4cc8c8bd0f740d131311c6384898b116a52c284d73ed5d1410f7484a589d24e48c7d8a4aea7785752124e4cca48f717e554848ef2325049489d16a2264296617a3b45f8b31b244c5d8989c62ea9391f1de4cc4ed0947517)
(k 9 32 0x71829c9d9091da518990819462f45393f1c65285e8aa3645a97e1c24249d8cd14e8f87791a3444d823cbd08f19a1fc5090247c7688d2ec45cfb1130ed1125548e87131ca527a2644d9093ec8193310634445c45ca529c5a8539de25c1fc469492cc5c8e113a2fc3845f8d908196545c6395121259cb78509554fc338970be2fc9d8999de28ca527a5d84dcbf0bf25c5388e9323bc428a12924a47093d24271848c898d112219cb29371134c49987d94626c5d9512562827785f9c6528991034f414a6ca524644849e87f23238c850ef2cca489e9c229d0b0cd05f86729431d232d608ea389b2ca2124793126e14a71a1640ca7863a4e35c8c91d4b41463bc5d8830bf38489a1626c93848c3589887e3bc419032123b4a78bb31c4a91d09e38c939f61765997a3184a4d92422169d93d11d27a879571720c65e853a3e5243b5191172924f5030cd2ba7b87b8d724e47d2d2c407bad6258e31a22e50b18e3b41ee9488198e52863a661de3dc8ba561c61f863a3a0ed3dd190c717e18e5291d2be54c519191ee3982590320c45c9b03350312e3441f96f29655c3fa163bc6396617e8f90f1ae13b42c878bd13689843cc71de47c708b11ee0f72c4528e32fc6ba8e1292264c4a392b1da45cab94f42c31d3b16a3845889f9ae40c31d0f0ed20cfb0c721228e8995f2564748c91716247c7b86396655c878d748c33)))))))
(br 103
(k 9 36 0x10a5f92b1ca3b4ae93d13157c2f9370e621c708cd076a5642898a423028e895a6a116c1853a8e4ecab84d4c334446449cb32569984e8f716a2cc438c72ec2c62fc21242474398411223344e88b04b97e058f718e21c319261768fa1e28e2ecef2524b4284488cd1864ec8e8e134c49cdb11f122718598ac9de52c638bb2fa4c43350f10e13b214b69861864eca11314dc47cdb0853dc5d49492d384504618bd26248825ccd2421cc7b94b1a24cc438c32569aa1623e534b393d2964ec7b9210bb21c4d96525249c9b947186474699b2076a563dca885da7a4744d48e97f2b69996526e23a93861a321668fa1e0dc4792925a3646d9ae26212b49c8b0b112243ca727624e43866931504b88224a739449c51c372643349391f0a721c5993b47421c9385f2d4274438912ec2444c9ee24e2744ac5711e25c49c672a20ea96867cbba8e7b8bc92214d2c51d14125643843cb542c5484298e1192d4bb0f7176599c21324744743d97747ca893b11e3dc730ba96218a54854a6210f4d4999661669d8539b61663840851f26429c631814744784851d26a534bb0bb135485411192424d47290f18a474bf35c23e4b51d2424ac5d9313b45944b4429220c47b89d1665049e832a62254958b534503)
(br 133
(k 9 28 0x931a28f8e51061cc5286b13617c5989729658c14a5f9c64ec7096f11e2ec989331f6048c6d91e96a8e5546293525261c23c8b12d394a58afa1219a0730be81a123949da3e23e29c729770e626c61a421b6b18a492925a4d48691924226e9d8e12625bce31472422e28f97e6384ac5f89747ca38731365bca59331763ec988c31fc2424ecc30c54c4a889ea12594a48671a251c9b91923e2cc5f92343c51d1305c9a24dca992b18a57c43cbd09317c9d9131162cc8189910a2120c5384b68a5212af90d11e2be43da72de1769889e93115c23c8caee246a38e52762fe8998e11e6c8708db17a4b82d84b53b4ac4b44b5313b4ac9350a5574b189da1e2c216d21306126b889d8b3a5a84849852a5a9489da26262384899590f64d8384935244855f12b0e11723a8aa92243c8c97a1366c97e24244c5e8d92623f9ee3023842c6a0aae1763dd291554245dd3121a18e8985392248c4a45dc5f9093dd2b091094a5a44cbf24659c2d47d97623c58c7ba6225adf9571b61766187f5bc2aa94889a7a5245c89126234e9595d26a1b2908128864b8958a6a260c55b4899491b2605292464d4ac93119c12e5d8e31b631c44da70ce8f8aa91f4dc69c385312b22f48493d23e12d0f17112143c9691f12a2cc6c4a69761a26c8619571b6958b597eaf82124c8b12ee8f8db155484b08604c34ac564709c624289895a52438969892da43c9b8c525625690890ac25646250927a25a9884296a2424c4b69231a2584ac93d29244c18696aae47c848afa565457512d25644ca4a9a18e29c58cbf1c630c5a9372563dc9994d22643c9910f1a74b53551cef)
(br 109
(k 8 27 0xa0a3e4a4a48b51863b49d8c7424a69651ca2144b89e92927651cb194d15f46423e8ca4e24e699ee1291a53dd5516a49c424ed2c25f4ba850abe3944294d4ac3bc8ca6223e9a8849722cc5d9351ca8f931142214588d3136384b182e4ef29a214b28c749c619332769688f92d24e9b849d1f48416a779f62ae4b4b387e204db8e12b266c989ee51c4793d10a3bca893729649c909351ca9189b95f23e4ec93ade0a13bc0b620ca5a128f8a91a61de5d8779862c43bc7d8a724252cb192648c9b8852de31c9da3a27649c3ed1d0ef47c29c8fabe1ee57d1911f4ac47d234342e234e6ba3e5dc1763b44c95d18b2ee5c98947c7d91957c46454b3e23222c7d90911e708b10b8a3e424a706ba3e424cf93329a5844d8e31f656435d1914e3f8a08fb33e4253b08f1729880e25d97347ca6a3a23a1fd270bb1624b85389713657cd10f72d503)
(br 97
(k 9 31 0x2842569e9332ca44c44d092b65d444d470ae9884723a384a09352ee51c7d92611e948878c548444d3712b26c55c7d8fe162a49ae0ed16a87a4e176226948ed31c54435d3d2425ac4ed132661daa39572923443589b2a62d87d81391d24e31d610be484ba9290ca3942487f29c21e4f4bb13649ca587f2565ec458c72b64a4a39372de9188789589710f59c488a516a5d4bb891aae51c5d5211da29d310ed1168e93718e4a4850b392744cd306313129caf863a52484ab97b2a621e959332464dc4597a15f35c9091d1a226cd9022c4c9972b659c93a76364d71c260c5e9292be2269b9092ee2aea38a72fc96829d0f18e26cb588b2a648caf92b0be18e89853a5a4cc5fa1a2ae5245357326e574a0887a461572ed131a21614cd5517e28e28462a5614255d210c514a1128e8854a44245551d24644d3d084aea2ec9b8852464ccaaa5a1163ec9594b0fe524969232b64a5353bc37e6b898852a6a4845f92924c9b95b28e21e939af33e57c35d33072a1e638a72565dc9192d0bf2f519)
(br 145
(k 8 29 0x226ae98110f4c49a883292504949092f65d4a888788792944c9e95135c2be4f4d71fcbb8aea6e27a93835c949da29cac94927a4d51f0d70ae9ee63a8e262242898d117a5446c9412524dc8f9275bc3dc9e97110a5446c8bd28e504949271a2484ef04397613555cd72f652c6c88b2ea544a092928e9584589a9322d4e50599322a2768bd1a229c22cc716a4251d08498e7d851cf71ae18c7089b29649d2d0779272962ec769090ae1f6af98e8688e8d118e57ca592725a3b49590914e2de24c6b9ee4d4729a605eade7b8a72961aeab9490d747d19)
(k 9 29 0x469ae43c31ced1621ae8f8b524e1032ec1763dd3b2068797b1761c44288b172344a51662d476a3e2bec592729626c8707b21e2cc9486319a2d443cbb38421c1ec21d4743c709773ec2e4588b518a464688c19da47c464bb1c252c4d8b323c21e3dc29a7621e474fb0d626c5997a20614a31c871622f4264530833445a98b0d718c21cfb0d65ac4d8b311e4b8a0820d3b2ec59a561211c28989097a22c8691d26a4646392d24e2648f97e4cc1026b94e0424c398e4853b1163645a8bb29630e5f96b09710edf831cbf69c21c4b03321a5e88f0bd40c5897747c7d8a738c116818b524e3dc7f0fb2121a2719de2aa2762fd1f25a29cb396305d9ee47d570d71ee478dfa3a2aecd85f87ba7613825d1f21cb983842768e8e144cd71622f45acf71352ec9889d96a26a53a1e34e7788788993b14e4b45fa3e8482fc4d51f40d7729623216b35c84a1e344a085da3e2145e94d2525fc3f8849de474358a74ac1722f48ca3e13b2ae8f9612425f88f262384b38a72963bce3071a5647c4ed134345c48e94b24243d832660b118a6b9f61c22f49493b16a4744ec9913b4248689d91d43c9a92d0bf10f40d1f0b92c435d7b2563ec2127d8b116a2f46892121a464b58f70d61ecd797321e99819c5f9de3dc958b093d24225cbd8632a65cc9692b17e3dcd70f74644253b11d1ae8185f98e17e8f9411a25d840c7b9ae43c9992b1f62d48506ba0653816a3150947c5c921232474818fb38d4724c1192fc9695d24229c548c51622ccf71534dc2fd5f07b31c278ef1f623c2e4464f71f62528987da424d4872964cc4ac2fd3b49cd3))))))))))))))),
(br 119
(br 136
(k 9 34 0x5a8b71562cc95aba644d686536c578b08450ca618c71ae7642759905261436c310fa2c24685b92a2babc85d3522fc2bc59c8f1221745f84116a41c0f4b72566281b4c528c25a23c3e8ea5f4bd0bd12a2b2468b205aa965182936a47c9292b27a31c8385192238c4797522e16e2fc952da146b4883b0a12a3d92933212241c5197a2349690216e2482ec6d8d747ca790725651cb889f08130c8588fa3632a5c5371754bc2752d3321592544087d2e25f4bd0410fa1242f45922e25c8d82928eae827c814a41c69e9a9322664ae9ad4944f43494712a2048d3044f42a25192928e5e93f24a4b44a5072ba554478b704127411a165911d440862af235c274911510a46109d25a494608618951662fc488c730a5747590b16e6045aaaa24e8e9692a24c852ceb28e53c9b95727e46c3f8970f60da62841d2f31c57862b0a16a2cc7192a35c41cbd0870eb4bc3ad4b27e58c8d8d72dc0d63d82491e5d833c858d0a5e959430e32ec9683d83a1d41fc8312a1614b495a3a04970c94997176a795511b35c1342093a0520849128ca1)
(br 146
(k 7 33 0xa916151c6d896aba664949ad27a256d08978fa23e468ae92227a409512d6554c097d6d4cc9c9362644bc93323650cb796329657c5499d2a6174ca9610a92bab9862aaa2044a5ad1325d444c9794b2a6644bc9272ea5844885d2e6205a123e4b44a55130a5085495e2e2514b50b09521dd89)
(br 96
(k 8 25 0x338bb1762343f8750525e88916726e36c9f1272bc2c663c5d8ee21c9b9aea085db0a0bb2a44e831cb72242c9374b42cece95b2be54cc494730a8f84b4b88db584839ad2d66259115d5e44b5192da1b650c8388313e11241d335140db49c8faaeaa89e9024ac28e30c5594f16725a5da5e28ac885da7e3dc51d0708f49c628b309f27a614418b347c4bcb0a860eebc8a3ae238c47d2b2aa1c657ab2a18970fe56ca989f0f638c998b70469b68f871a9e21c9b89bb2e1c6ba88f0db25a6189596111e978a18c62662ed6b20e2fa55d1b45c4aca39430a310e51c99a5a5b42a44cab22aea285ea6e2b24097d147176b597909ba82ce85da3685854897a5a2f529)
(k 9 27 0x16e0499172dd330a94a48c93725649d5716b2aa63c8c917062ba85e91e06a1911743a8b314e112b0a861a440854991186489174b40bd2454322e6283493a042c08a184e8594b49904acd49192c25197a1a44c8b51242ce8e95911e25a8b93f24e16e9494218615906d2dd614b44686392a25a62847a7a5e44f85bb122c22492b2320a31749591d3125ac4ab3a2d4654675a92c2244a286daae46423d3d19d13d51cb70a10a1174c48f61421425ba3a2b2204a388c96e9685196b22642c61c8f28658cceaea0924f97a1426549d06b18e1426193297889896828d8f1132dc23cdb1ae16e99899b3a1332dc4958431ca38a123a35c628db5d427c5093233a5d4c897923a514a892d624674318d718a2eca293f4ad2f3023b84e8bd017c3f9523a93f27a58ca797a899532960c32f5430514cc5a52b01d31451c9d0b3946baa5e25e0eeb0a3a25a4c8979421b6aa9171265bd7311d1b62dca59292e22a49f9172bc36c4bc8e8bb13e12a62871b125b8c4a8e33a33a5ba8223a5089d0c72651f0938bd16eb09810d24cc4089322626e9f8a12161331441765ba6e284408931565bc85b3a17ec489ba3e282248b089105d35c8ea5e28216e9baba4ac8c8474cf1761242ec8e8b318f2dc958812f42a47b12f2a66298113a16123a5e98119e2745aa1647d3d05796a4acc4932102322c48959425744689d15294a362661612f449a8222ea3975312464938af0bf4ac1752912b17a4a4a10898a39d62acb99632f44d8994bd07))))
(br 109
(br 96
(k 9 32 0x31cb0889286594a994114118e514b699125a59440a3a3529493b0a315e3a8b096e0c74fd7113f58c475232f22469289e91e0fe2fc83123464aaaae444928211961f43d88111a46c268bd31e2a416c8311d2cc4acab0958fe31cc785b24e20d6b11d2dc8c888af223c4e8d747c2dc478bd0b624c4b8a32c22bcbb09e9ae47cc893b2a64649198929650cb29592ea5c46394525a4a48e9254bc1525f98d2e21dc929230ea25c5b8af2aa35c8fabe18f2da4ec85a7a47c2c89698e2168c88da4655547021d7f47c47d2b2ba2f44d83f95e24c23d2d12b6a44ad6b32a23423c7711f5d41028f846a568891b1454bc27529057aaa4b56145c4449693e25e4749f855d4523e674a58cbb525741e8aba7a0af5cc1fd5727e4bcceac29588f953216a085ea4e25e8c96512712e4ac5e8bb14642c9185da8a22e49a8613d4aca09472aa49c4f51d33a9d84492b25e2f5291572864f447d65099514b099514351c8c8d4a5249d253dc27a2dd1f09f3b48592911f4bc4bc8da7658c1dd2b11f16e5d85b8494b42aa8fb3a17e2744d09f25c27ccb0bf24c55ca3899a3e28ea196107f4bc5547711f49c27ccb0e34b42542e96e16a2544b8ea6388f8409852ba4ac3a9431264fc9293d55c9183aa5a4a45f4cb35c0ea638832f513)
(k 9 39 0x2d86d0fe25caf92915e51c6b8d31254bc658bf19e4cca99271d645c858a08bf23e8d8a2b0a24a4d86588225a5184982e99646d2b0bc85d5d53d11b3b24945c52f2646a4bc88117635c8e9592825549e87192a2bc3492d14e5b849c97840a3e50c5b85daaa0ea2889e92230c8b9a91328884884235c5493a08123e6388724e25c3489293e1766b89b0ee24c2a44c8bf0ee21c3a99615232c7b0bf46c208b318613d4944d87728e2ec3a85d2dd1304b4a30bf2dc4987b0ca28a4085ba3a23a9e8cea825644e9522443a8610d244429092132665274b52b1ee45ca28d728e20c32d431a6654a98cf10e274598bb12d28a554b723a2565191b0cb24ca911b494244af0ea12446c5b89d02523c4747b10612432c929321324984e9220423a8d2122264770912e28882e8bb09d5048599523a25a489470ee09a498151951d41898112f4453d1251964f46b94305f2442a52b23a4442487519431c6b8c30af33c5d8932224681344947d1262bca90a9264494651231d48e9170924458501897e31c1ae24441952144cb1a6594c08772224aac246420c474a385d47c29d2b046a5e46ca312725e6a4548cb4f451c9e96e102c28564494642ce978cb1521463f85195e2ce898eb12746c5f89f91b2263dc51b2618ebe82ec692dca889589245d610bf10b4ac8ba225e810e5b90215eb08b31361443e89d3521063dc46cbf22645c6395507b106a18b726412aab8af1042bc5e9460924944e87d64426c4d0959462642fcb72a44fc930678bf264264b724a29c4ea3e13f5848b84f4b7644928bd4441112dc27d2512728c1dcd705bae21894511f3dc549022229f8ab83f6242228f95508a1d43e85d0e428c5909a1ee498af2c2bc8d489903dac28d9225a82e8bb14646c174bf1225842a8751262543487704941509a2743d9521942a8950d221c4f87532c17635c8e88313e0bc408512ea2744a99d2a4b718626489))
(br 139
(k 8 24 0x4741a66a9430eb15330d2f2362fc2fce312d445370b0a6e4a9910bf12f4dd452b21752b234d1123a4fc99849d113044992d15e35ca59575542fccf4b4718eb2b61dca396d30a604a785f97a6445096519e24c4a51b2b255caaa1616e2ecf70a191d0bb2fc53ce310b4b4888c33044b45ad0b3545785d99e28a34cd714352c514858d54bc5545786b12a29c639573acc084bda93229484ca3695838c9f98232217f64446953282224c10e3166baa861124c860b520c12a64ad551ae52c91ad61c6968ba92d28a52c5d8d728454c35cd34bc1664a8bf4444dd6d11133c34ceb12b0f71aeb685997e6d4c2843a8233cd547c2564bcd313658c6b89519e54c34d5528225ead89d0d746c5154b09712b2845cca913a152578b527e27c4895723e43863a76046ab24a8c517a21c948c30a9a56979d60c1142aa8a726e274b38b51a658c628cf18646c34d2938d07)
(br 149
(br 131
(k 8 23 0x15d1fc699771d60fe3dd6b19e30ca8a8a224d49852da23e2f4ac8cf2ba1869d88105d3053d09ea76af8ae840840896979574943042b2b9ac25b4c4a8e25e17ab098154c31c7589b1566749d9da2764f4930658f71a635c2f0b631cb18872c2be8618a89ad3124f8692a63dcb08d71a6aa85f92f0a3b32ae8a32a224a544b513a2ba5e9b10bf5a451da909f1692f58904489d6a4549820b2aca5218e2ac58d2f28652ca9875abe2aaa38559ae2ba2f4c313d19630c7704faba6641d46d2aa4f52509f196a88508c113f2ac2acd7204664ae99e2c251c618bf14e33cc792513227a31ca10fa58ca895534d11)
(k 9 30 0x13f4bc659232e25fc8c93f2c25445a53d13f4b44bd590cb2fc4bced13d2642fd3b06198e7195344c21caba3e2762fcae8c31468892711133c0bf304e30a90c50ab2843a89f1762a424c2f8ba27ec48a30c12fcc732c3055f0c11566749196b31e55c469112a29784449f8a931c978b520434c62957182618658ab17e2745a927186204af98b16654ca89aa22225e519270b32461dc558a932c9f84fcb327620c558a93542ccbf0c762c31cb387d174222518d618e27cc533c24c698952264f4a995f17e49c598418b313e284a995727e888810cb304358c32f42ba2fccb17a34caa99d13f16a244aaa224dc938508aa44c444950cb3044dce353c1068889f51d0b054c9347c32c438a328e2465da16a182545f8889a62846782545e97e2a44992318633ccb0c75541642f47d35421c6798a13e0fc5185199e598888d612f31d4342c6b91f29c35c4bca398e63c5989f12f4ec888a726e33c93a4a0c11968f95e15651c6795f2a6474618bd46c12a8f8991864dc13e2a45082b9326a45a90e1964993b0cb25421cc331c30d3d11129c8d86b0b52fc59ca18872aa284498a917629ca311f2cceb09795219c2d9450921b4718c512a14654c8589518a1a43b8a7862aae9789794e25e5655b1812bc4743d31c28d8913a0bb284b509f2fc4991f0a893d15e978bf1616844f97a17e2c28e86297a28a50d3b25e1f41129da4a0cf6249d87d34217a5797d11247cb69ad23a918a290b564645291590aa51c13244959574a28b5129764590bb5445c4813546244f85fa165989191f12a25e5e93b1262bc0cac8a7a2bace89eb0a0ee4f5a91895b4224ed09f2a6565551574742f497897aae254498aba1627cce8a3aaa2aa76ac212f6a529304f7))
(br 159
(k 9 33 0x12532c558810ab35c9b84089e94141d3301c93e8586597e16e35c5f9da4e93d18a3046a98f16e53c8c93724a5ac40a5a1412be56cb5a6641c9312517e948594aca0e4f4aa9272e2888548c751c464cf113216a1865860a7a8e83b51319e2229e86b25249428485a5e17e4f976226a9824d07216a581dccb0a95fc8591919e51c9391d1762acb8a7615644c5d8d52864649493b0ae2fc49ccf2a64945b96606b9662d4558ab83b9965499b28e2644d93b44c35d4b1134dcb191d14e918af0a09524bc9e9532524449d92312630c2fd0b23a8d8a083a89f41c5993d23a5dca98cf47c27c558ed0fe58c85863a662169396b09325418a9285d26e24c55a0e17326e638cf18a2fc76a3e50c9492323623642cb30a147432c50d1d3042dc9197616e49442cc74f4e310b11132c608bb10b2fcb18889022a4a59530979ae8d86ba8612332c5f85d0be2d4548c12361d48c92a196538898b33549285d96e12e838354a191d24a444d747c5790e097a8a4a4c292d27a1228c93711e29ca592309f49c444b728627a5f8b1a3e18427cc12362468e9962cc579472f4584a395125a35d231322c2a389717e58c35c694945b8cf11f54c2ed550bb53c9391927a19e9b88f8d65fc8384946aa464dc9e9191425948393620e4a82f4bb2cc41c92ab622635c59a9627694891a5e18e3544791350c151355234741566a897a86176609472ca1aa5f8a112a2cc9d95542c2ec938b5a3e42c9b9071362cc9f1231253146091d38cf7)
(br 99
(k 9 33 0x28235424685996216698a12529b9251ae03aa829796f0bd51c408932b21d68c89789f0ee4b5250d34ed13075a6e51d451111251325cc9d8d34bd3d12328eaf8a38bd9431234dceb2ee57c9d8ed22235d4f12f33c5c4859c61ae1529b97f27a53c2a54317e3045e864c4b2261fc69a161ec6788992614244c9f09928648c85a7628e5b8b308124a2342a8ad9420f4bb129246418919c67b81424fa5e4dcb995715624c6795f2224f49d94341c0f69d94725a1529b844c7518a948948fe2fc9e89555415544c939822d44c883152464a292d2ae13e8392547c5657138c41cc30d524421c9317b23224c53d1328c21c889612fa28c61a7a23e998b304aa3e28c4397134c55860a1613e42ccf08f9c618242d3d25230cab8d54745652311f16e5d885a8e2269783f896a5e564508a713227c99850a0e2549d95512f4f44f51123a2cc859d623a514ad94f27a4ec354d30d642c314b89821132ecb711351c598e315f23ea184dcaca3e5148595d25aaa89d84fa52839eea9832c3a96e2fc628b515e2a5551375c4bc88f9a61c62589117924c28c4fa4e9d84a8c147444465827ca99c649427ccb22224d55106226bc89115347451ad616ebb81f96619643883a5e2a64d95f19e50c32d231232be3b48891d232554a793d0966b88993d25e5d8ada8e16e354838899461769184f9362cc354cf04f892a8e9d89b34ca185991f20e38c933dc226a097f2a6564af94f2b620c5051f2ae161244c4a4a10e4985051327c4dd7914750c34c91a321372dca38d62868894527625447cafaaa0b74ec97a0e23e4bc889434749e84f8b52fc47cb33ac2feb08d314229c204aea6e24c4dd3312d51ca985f9193542ed4509ba5e67897a7a17151caca22137354f713d28e23d430679769484f8cf1263dc949232868e8b5889afe9384f8c1152182b894511e718315111762a4498bf16a3dd5542d67)
(k 8 34 0xbb19e51c9791305e889aaea98d525e25e8584bd2329c47c9790b50c2ec8589f2ac1132dcbd11e354a919d4ec27ce3132494679ee32c27c28ccb41c3049d9071765788c8912fc42c899861d5071362cc5f9532224ec948771264b4419252665c4578a924626e858108492224cc9293e4744489914e554938e319e13e2464a49d92d2864bc4bc9f2aa3544c883574929ee2863549292f20e2ed1f34c26e4f48991916a2ccbd15220c9397f30a5c45791f12233c928e32c62ed1b0a08978a0ace4dd6114e4b49d92933a614c897a17ab888f11b2bc91821c9b9292d6ae86711e4ec8893314e2bc9197620c4dd1d1324649295523e758d7))))))),
(br 131
(br 119
(br 136
(k 8 26 0xc328c4dd6312a45c4389313d2bc2c66195322e50c6b1571862d97f13d4d43f94f061a5653d3f24e18e4b8578f62aaa58578bf12a26ca794b27a41830ca327c5b9324a49e8af126314678c322e494a89210914dccc9890925a43046915727c5c9351067182e44c9861592ba6190e24c928952524d4519772b626c9f94f2be2dcb394b43c30c4fcaf19e2dcaf96b21e52d470bd0972fc4885e9aa1865a8578c331c2e5750870a74845194f27a2e4a5895274eb0a3ada23c50853a964bc52d5924e4fcc69792ce4944b8979d624442d3d29e38cab)
(k 9 34 0x15eaa9861172bca892f1024d4eb0a993d2f61f43b873226214a295f19e4bc8bb1e9585c9361292bd8d1294cc49c554af1227180a74d4af22638d8f43c2565797528485871897a8625ea589b0c34ccaf8b58c742c50c578a34ac6791319c4d4284c322e4f45493a1534d4a09432324f49997524244c9309a9568d93f04cc9721649c5051b1412bca29192f48795f19eb182bd2b2b642c479132f658c9990f51c5642e53529e62421e50a521464f8a8a8e2325a89a92b264c684caaa13a8b975133232b18c49a95044ad1b0a349409930ccea6a0b26a8b91362acbc98910a56c8c858a52484ba92512b4f45e49f11724aa093f15338c265550bd1c6b188ba3657b020a326656c978e33062aa3d88f18e5d49098626624d1307b504b18999132824bcb192712e4f9470c312f28cbf22e16b4d49b975242554a0895a4e64cb793f29e60ca396322e2a44a95e25e51c5f91752c5049296b1c62422d91728628e15eaa89913a544bc87d20c478a10ae1cc3d95f09595e5d4499171210d2a395f0b656c9991926e514c314707b2f44f97e126639d614231c3d94713e6782bc31ca12969a93f226256979672822564998d2f223c7195626a54c8ba36b9828cc31829596b1061ecce9672861462d94b1692b2284b095b29653c9389f2ce5597f4d41f495b4a0ad9869aa6e2b29f8a1a4244c928bfa662a41f51916b2827188f2aa62454d79092986304638af0eb51c5493514718a908899c628e678498ba12528ca28af27e23cb397912e49ca79411c63acab4a42bc5f89524233d170a388b8c326d4158c226958a312e2bcb58eb1c61ec8ba362562269987f13e52c588950a333c5589f8acabe25ca59751464cc6098e1555ad37151182a391b42d57))
(br 99
(br 135
(k 7 20 0x54c4fc67a86979291065652f2864d44992916e53c9395e1863d8a59465ec4fd5b088a5e9987185ba66658578618934fd3b06293e5bc8f8770d615c6793314625e3396729616d2b0932fc2a64853f12f46494a261532045e913296614b3861a56514b09350632266589a8a32dc24c4a91338cc1)
(k 9 28 0x908d22e4548671424a4578c10cb0a62a42a49b18220c4a49318624a50838d4b2bc61d170cb1c69a89f8af4842bc7b1ac1aceb121112c0826a8c89938cac89313616c858eb2264843048925416c0e51305324cb38338d61ec3988324a3acbf09924a3b46187d242518b72841f5291261ecc485e94e28c5f85e891196624af0912542fcb51295e4628428b38ba5484a45e9422fc929890f62d45b8c5152409990752165e42a49316e9f834d29124164c109316e4484a84d89515e1a4b72161ec548b50752fccc93204a94138c3da3e50ca59993766244ed792ba26c504bc8eb2229392517e4a459ccb0c117e5189d8bf0fe8990617a5a44a8a924a28c448c512534d210428912f45b8c103aaba5185f15e20c9084d96a0ba4c890b326184a8538c10a13ac61913099604a08532164dcbc8b5164ab989141224265691690ce264690b9b0e2fc34a5227e19c5a9522220ceac8a92522fc44cc110418660953196518448a94845049f93b1894bc4889d98649c658a318a5793eaa83055325e50c0b64fcab2be30c2ad3d05b2fc114830c35a4499336942ac9b05b3ac30c75a6e2764a5131bb45c27c20c584899562294b22e50c4989b196c38418c333c26ec09171824946a88d2c257c978c3093156ce86ed2f24e2fca59674444a57323e6989f8b5312514998d31593549e95d1964952111316b4fc8889fa664dc679ab2be22211c2da862b2a98899864bc19c608d62ce4bd9d1592220b2558b915214ed59a61821269f84998654ca1a76196cc8aa8aaab24f46995d48409a9e981252554a342d2b07d099a7eb589d88a4442ad2f26a2e4a182d8ab4ac24c3e9335dc16cd30cb4842ad5f1da2d42ac7b12f2524d4508ab16a4ac9098615e2a4b592b29e52c9d98f45cd7))
(br 94
(br 117
(k 8 28 0x578c483a418a913e4ac3e80e93b19c1a43912b34c644b10fe28c2146106a11738c91102b48b09aa04429c6296e1d426c1aca913e19c408920d2152b093d3924ac1a85d33247ca10b24441411da2c9272f6aa98527a574538baa6a15e8f854a6658424461a564855910b01a56151d352826251b0ac95e11a54a1e14e1112bc698ea32c19cd490612b644a3a8615e628aa8fa099a226994222ebf91b12b3542aa57a1e15e4fa5209221425d2113644c9e89f1422344f49096243cb9)
(k 9 24 0x2847b1d49712a4645c88d08728c564c107d24c4285091917214c9b0a323c1ec4395e0520fa3481f5472e428c591844ccab1170b142c2845c90e1a455a5616212e3a87710624c478c127e12e5786906b2ac20c3e88f2e425c9f9426183089f10a26a25c879891a434d2b0a1444ba834b320c21a5210974fc0a4c10559da51c4b8a312f4cc28cc329e182a08a0aba3229a92127a585590a30d618abe849464cb1552526749e9190c14ac9a9371551dcb49752369d81722847534c4a8c110243c538b513e5b82847d21e4ecae93516204e5387b09b14e49899a820fa69895a2e0d64086596e2bc5a8ed2a44bc9b887216444419692520c2698555292c22a4af0548feae8579820af554670419a63044894627e8c829d290af244bd92115320c4ed1f0914fc52c9f0a319d63094aaa4cc4888345c2bd3506709f2bcb913d46c1546084f95e30c65a1e7181143047d0a6aa94126a4f4644d50d26740856109742c28c1f4c116258449254ba94116e26c5f8b111a6045a99d1461246a83215e122ac852081644518c12c22d4248b10e425c5b8d316244c4790f27e6746a8acaaa28c5a9422ba34d8911f0cb4fc9a8a126613f4bce313f2ac4fc4ba8a256505270973041fcb7032d59554b1833a8a284cea1e16257849824962699520822822d4a91554fc9992f28e7249a8d53b25149e839162664ac881022908b08ba819c7d584a30af1464fc9590a6441d4d312f2849e88d0a12c4b905fa66184478af1222d44ad5522e49cd096111a724859892d2484cc83ea6a8885ac60ab25146288f23e1fc3053d12f19c9d82da6a664485871211a54d4af0ac9824bd2714f1535649a8b7126574d3464f3))
(br 139
(k 8 29 0x799024b92b1c635c678348222438952dca10936241a5210992fc6a9a60d2b089105088913646c368e327630c6a96e33c4c8b12b21049d12931410a2249530454cd49826549d91111e25cb6ab24a4c088911a46c759410c12bc908d719e30c6a86d16435c7989b26a514b38bf2362c4a59210822bca0989352256b096a2e43cc28a619d61d69089516231425cbf0bf2e42fc998b71ec1cc7593616e2d26b8fe1ae3ac9993f52c3ad3b0c114e8583f92114e718718af33c9f1370fe46c4b88d95e2ce2b2588589862bcd315925e75844a4212f564590991865644788515e164cf1213145545896a162514908e325e55cad85892e4cc26d3f2761628d8c10f323c759723b81c65b8d747c6792b1722d44787f14b2bc1ecbf2b646cab89f12226c1025f8d32d617e5a94b05b55c5c8928f62846a8e31367993b2163aca9)
(br 144
(k 8 35 0x1412b26246a8392521643e8d30cf2d45f86599d10643c3d8a311e0d4b189d10a29c678658299a65b85397e1aa20caf06b996ba952085274c30c32162bc718d52b24ac6598a12a14127a4d5690292a4d886d2b24a5a9232354b10850855cc5a9720852e446846996354589330c230c1885518a248504b717e114a91561ec469772be26c538a32667992f21e1d495832cb75149e8a3aba35c5e4d50a954c4bccf1861565a8a3aae16e5c999232315250cb1863145a92909d18a4fc6b9751a64f46a88d5e43b8b944423c1f42a53f14e2342a8b118a6587318624c25c1887d2b24d46a87514e30c4fd570aa24a5c8b111a24c4a9e628e32ca30a312a3cc3a8a71963544a4b54444a4548ac98a2548505533c7585b81a51130c104b91462221a9891562a4588b50413549d1411411792a5252bc9f)
(br 149
(k 8 27 0x539962b25f8911645a840a522740fe658b50873cca1065ace285610990fac48509620aa95e5082c98220832c995a4196264870d6182264b10e626a618d218613a312ae93532c3f85915e204890cf2262bcb909d15e1865a85a97e16c5c9d62fca890f13628ca70fa234559350ba184b08911625a46786795e3021a6b493b2ba564409110af164b086990a2842bc9f0d333c5583055d28c9915d22246cc4933112348ed11106a204519511da5646093a2667584cd110ba628b08eb15e444b525411a608772c226a5c894b124bc698850b52bc5a51f27612a28c408912aa5a46993d444d704ca6a1823e8eb19e2665c8ce9622665f88795e1960be6994e32a92858d256243ac799da1425a865865aaa8583cc57ad63b53b1911120ba928a112629cac8679da2bc4d4c10c157529089204a9)
(br 154
(k 9 35 0x16e5399620c3e87f17e2c56913218a5a8971465442c8c106093228c3e8bf2861ec588eb13a314c0ab2079a1e284cb1112fd990658bf3053309d22432c2dd6b146bf82dccb0eb24c370579e69f8658bf0cb24d1b0bf08732c910671e6264ab0cb07f2dc0c6798ed2bc5a8831462241b93f156718878719326783cd1f0d21dc5089318b17e2bc5b8b0a1e2828f99d32c2ac4989d16e504eb1aa14632cb104ea825d4e30bf2d456466561304a90578a9264608bf0f31f4095614f33325b4a8991232444450579521d45091121c2c4610254a13cca89112321f40d51f16b5fc2545b09a20c9f94e2a69b9a60bf584678c12e43043ccd54a41a41084e84a85d17e3e8ed1620fa60860a523544ecb52a48c9ae30c0af254990d22245387d1522ce5b8b90e315e629330d51cc32c931472ac254d70cb18a35c798491043acc30b71e62ea558cf1c61426185398a2d6ce8b50c344452c0b1d635808457996284499621ae32c7585c96a2c44fc990992245497e18632c718b11d6518284f32ce28c558799c62e4196c29612a64fccc919266a3850986152284588af35c631331d62fd290979e61629995317e52c224c516a30c518acace186318ab3049f0f30f327c348a10ba2b2698912363ac43ccf09551c6a9690bf4446188c9ae38a5484d1594a481)
(k 9 30 0x1c65e4c49111323042c644cc48c14bc2bd2514147c4bc4123221e9d84ca224dccb16a15d32c57a521ae5c8d510f15e2266598628226c979291564ec578972c4186658ab2a643812c970d730cbf11349c4ec578ab17e398998558fe5545f84bac64645c8b50e68588884cab2132a889506d1f46185f9222d45553311f5145145aa4a21647c8110b57c1fc4ccbf1c6a98a98c310e23e5fa1e04eaaa4c8b916a5b4b288faa2514a0a762a256488aba2b22d458a5218a1324a8ac8b2578769590cb5849387f2e62c4578954bcf324e2297d32a234a18730ae174408931da21c4d865a1657c559532362e469842ccb24e46cba9472da6449285b1722ad3b057aa638aa093b2da284c89752c217b32d2709dab2978249a62e41748d1576542b2aa88f1425e4438af5f41a58917d23e4ec589953129285057912a224939252c2284499da79827cc112a2bc9799510e2c42acbf24e2e4670e30b226c508870cb7144994716234d2911f2d40ba2c4cb3549e8a08939e65b4a190f2ba282998c4a7634ca295f0af4bc4ec65a521565a8811362964993d35c2ea644508e31595e45d1263543cd9516a204768b1244a9))))))))
(br 133
(br 119
(br 136
(k 8 30 0x6093d13d25621e5544baa2037564bca46256a789f8b52fc5993221e3084f92f304a192b16623414ab23145e8b50c228456555062538aa9a91244f44112f256c889d0c71662fc36ac22ba3aca5861b32968bc92b2aa9b8bca3609e8ab32a9f96d2b6614ba9615e49ba3a0932649188725e2145d87b0851545184b9822742d51b0ca93d5443115955427e6397a10e17a6b4c34b447436895ab252c9792d1f4b90aeb323482aaa784ea5617e9e88f2e42886113f6646a8812ba2552105749088a544d694f12a314baaaa2cc5f8bd23ab48368750f65642e4451aa274609790c2244b888112a484ae96962412e0a15454f2f48d8c727e23c2f48d12b35425cc514b1a430c4846927416650aba30529)
(k 9 35 0xa196925226e4288eac25548992b0549132cece82ea5256c91860a56464674d512227c2628da3a52cb88b498929644cb3871a8627d4127a2369795528e0a794643d9d2266ac9585398252c9195511b14648c8ca5e51c54d4527a17e6aac61313043056119318ec38eb2520db2ec9492f17e1768e8912964f430a3643c2a45a8830ea27c8e90f25651c574b093d4bc6a861186554a363c10a30ca32e44c412e4295d12b354c3b3a3045a9472c2172c4aa210a1666aa7e5e8218b8a366a4c496125e45c608d5186ba86aab224611d28cc4a865644c54736e6542669e9372862465655d15144c4f85646728eb18c597767d2f0b09824a48c89132ab78a9a2e266574564b1a264c48c9371134ac8b929354156a39551521b4a191d1064ac4f91713a2ecb1b0e1d618e979632fe286b787713d30aa398722e24d4102e5590ab51cc710224c1aa6394e2c29991d252266a185d9b65053f0a595310e6d96328245c4092346d2d0a30a10b2284a30962142094729c909864742f8950ae24c3f88e9522ac5d4508931564acc3895242638830619464f88c87f0d224c5388329661c5493318e5a82b25193713e2ac75a5e588478e34fc23c4f8832b2628978c725c24c5592127e25e7589723a5c8d396643c05b09d50db328cbb096863aea50cc48a128c4e89312d4cc4b4850a643cc39171323d8548549474b44083a84d18aac9451595449b85ea5227a4b4aca321764b89697213ebc895a1e6084792d1422d6428429b65fc4bcbb106474c797d33c2149e961286176ae9511824b4449190bd2329485db1217630467972252224c546c19e146b7ab22528e8a392b54428c9fb125141dcb11792cc35ea3a960a24753d12923a51c4a5794844dd0f35557))
(br 103
(k 9 35 0x1465c4ba94b12a26e8ea361525f9671611612ed2f11b262a7842a5256425a5dac625a47450ca338c2842e52d31e4ec5aa7a2ae162ba89d286485191062761215fc51a6253c9f21e25e9582ce8c96129e9792b27a2ae46c8c9b628c4bd6b31e27e27d2d13b2cc4fca093d2a62cc9192d1b64ad4323a2c24648789f18e4ad812641dc5094315726c4189583b976598958b61469189da5e1a6b585a8a710642812d3f0ba4dc97a5a27e142959620ba4c51717e0d31665489da324a4919812d62c5210bb106465653544cc9f91d14326e474599324a41f49b8bf21e20c4389714c23a2593e096256598bb1145654107d07d1765993348c2524c47d28a2569e9415f42642645d054a7e2444e9412d24ed332ca27c9504fcb1264bea3225627c519860b330d2103e94623c4d8c32c62145587709d484878bf12e3089392313743c48ca312a27c4b94e1661fc9389ba3a1d44190f0b330255d3d12f4ac5d4b12326d99605f92b4f45fd3f06a61c3a8954f4992a24ec719631b649d5910627c8793733252c2e56d13f59413d264939570921f4a88da6144aac21225854f0c309eab24c8911aa2fc4e8db5742ec4bca7a564dc87a861722544189f24e1848794f64412a9f93713e49d790bc9bb3325953f25a8e838cb94842d427e4bd2b2844ea521676148e9431612e4b88952424f469095972c48ae84bc51a52958915a511)
(br 99
(br 105
(k 8 24 0xa393159444c48c98a8e28e96921252658b0b362c22a5551616042d26597a13e718548cb474264474c11429e8ae96b11d58432d3d3545c8a2a264ca7a29c998db2de2fc519532aa4dd2d2d26ac4b48986b51c9484f4a16046047f172958aea760b94f42fa9f95f2c25552b3325e427e4ca3a14652c4394225a264690ed23c56467050932ae847ad21824f8ac93d354284bd24226e94a2213112a22494899304c093b0d655459a2e12b3044f8b92768c8938439862f43e88f0ca142719610a71a4448951293045f89696532256c719af33a32c9d9522564ecab2f214627633a6217a8c88988995238c2a5311422542852b0a11c65e9112324f8958a314e6a88992b28a4649887b12e2a49093b2e52f)
(br 117
(k 5 14 0x25a9791709321cba8a92426a8538f625a4c89baaa5bc264bf08991e4f861d2f4444451d)
(br 113
(k 8 26 0x14e23287a7e5392b13e24c96952224cb0bf24e4288c9da1da4dc4b94310c0bd5752d19643ca30539962a832c53ac2508958ba2cc61d110c222261828c9b9964c49e94323a184618b350410a155112e4122a098a0a590a1a96a1520aa9529f94118609f26ec392b2d4205754bc4fd3d13d4648891d12b49c598b91464c843c8f1724acab89b9424b51716112943cae8b2a2e10e4b52b2ea504c78bd0cb1fc9d911161262938a1a3227eab843d452964ecbf92d2822d48c87f1369785652d5c42a44c92f4f42d45192f24e30d13053a6232c4fd1923cc1)
(k 9 27 0x4a830c6712d2644d8bb09927c9585e8f628c219a14bcbe85e88d1464a49e86712623c5d89710227c4889507526511088986624ae88112e5c44f89128e4649891312a1dc5f1552624ac89a4e17e4dd0f09903a9325389b23244c33b0e0b9132888592262a43b9290f62f43e9192625a84f91d1374b42a45aa860feab84452b4bc286134bf51c224968969528986189923c2ca9b931256878358ed0ea464bd14328cc115d14e14ea392311e1848c891a1e4a49994e2cc359890312fc908bb2822f46289109307329c9b87f0d614e5fc7d28612aab93b099594a9050c851aa54989276595310991aa6656d05f9aa9485487d22429c4ca321328888989f222354948b312650c628890892b29983f87d28429d1910e1b61523f8d52641f0c517a3097e4ac9b9130a955cbc88712a1522e844ca95d4504892522cc8c8d51292326289991313d55ca117550c2246122233a7e15250c5184cd3f44c4fcd4a7a0db665370994444dd290850fa4ccbd18a1328c861ca95046ed274b40a926d3f11e2fc55cab2224bc24d0f0995e42645e8bf14e4f8be93b21e12d1909eb5623488a86256598468399322a4499191125b41f48728213e359466084c9792aa224465313b4cb01e8bf21e1f42ec304692d6538349aa4b44f4438950fa50943129232d08351190d218a448a113ec385e919112ba8538bd1840d25e9da6585398611e5c9530db2d24f46188f2f2584768b913d4dd112822a84b56128655d17))))
(br 135
(k 9 24 0x4642a4bf03e97e49a625489528e0aa888b189d4842c46b05548ca709f0a61769089192a2fcbb83f28ea78a194f0f34cc5192e14f4fc8f0c4a564c88c8a9286244aa951146bc8519191842c42e92328e56490986306256b3a6e65829c4b176314498b51863b49191128e4844a8810959aa53c8c9112f412d375744855310e222544eb0548c11764acb39214c49ba2e1364642fc5dace1362c2998b93061cc2526089d32c30c15cbd22247851b021862e55709d2ec25c7b04b9362ed530cb1dd370cb2325847f1111112fc870b599644423d551194c4c4957326196c1888a5e1dc2fd532c61cc4988327c304618b924e4c4918498b61cc5d95326e28c8b85497a13e5153309f1ac304874acdb12b13232c798548959965f8c50cb098b52428492ba4a49b9691d62845c9192225e95113f0ce4dc958f314e36c5c8c5302274b509d1632f46d9531725188b94326246450c8c97a12a6585497228c888ab9610db32c5e8c50d630d2b304e3)
(br 95
(k 9 29 0x1962a40ba698a32a232c409292f427d110d3594488c389597ab18770cb2ca4ecbb0699111725ea660ee9684447746c1525e9d61111769e85c97a514305132424c427ccb1c64acdb0978c133a604968ed0e3444c58c54ac2a4bb1112cc4b94b236196ba8eb06088134d53147196a1851c4c8c159446c9122211134c9f17b55495813ebd9a69685e92d3ac4448d97612225ce311b32cdb08135537098996504ac96525a30ca9ac22c45a895972aa83d982222cb899b5a17a36d130974ec598aaa5223c6a92113127a978eb16746d2712613d32c595271824745ed472c606a9991b0bd11b09f5944b9522d432cc108519629c29d6113e9996336c1623f8a91132457504b94732cb19333aa2d4408ee2cc2d4930cb256b689ea8617ac0865a764b413e164c896114e2f48e9b627aac8b94441526591b18a2d4558b11021964997613e1626d97525a6049091118a2045e93b1522d87189ba221dc9daa63542cc9083e8c34c4b08cb1651fc998bfaee53c4392d2864f43b4bd2562a68891b3cc304585653024ec3b8932ea1627991b1192f43cd6d11b17a5c8b312d26e49c3b93b2a46a8ba8d54840d44ca22196276608b12361fc888bd1aa152908989e6c389eaa669a7e04ba6254879ab2172499690bd53c25d6329649c488db1372ec2f529096a6236c94a361a636c8905c92ea1834d2d1c64c83cd2d4ac2f5810e30e346d3b0f335517)
(k 8 32 0x658598cb1a64b4b0a4e53853a624ed2b12e1626a98322246cba81fd3128c21cc3296262978519d61a69e89893622e4785397614f2ae4f45d8eb30224ca72229085d8b28c11561fc618872aa2cc979ab25a4ec888b5122246479532363cd274fc28c4a8993024ec9e92d13d55c628cb13e48c2e9112367181664746189f2562d45ca4e38c888eb1a624e4294e23c5d91b1826d8aa88d9c614634cb58970d62a4ae8951625c44ad571aa24e6193d11120438d2f17653869af248c2cc5a8bd0f62e4bb89b10e55c2f87323628c5d8c136c45c8f12911729c9792d2ae28ceb4dc0c593332ca71823146188f2362567995349c31e6592d17228cb293b4c4a584f9d659c5d88da6e13e9784ac4b8c149c8d9b6a3836d1b0e62ec6a93b29e2ca7992b50c89919))))))
(br 135
(br 96
(br 119
(k 8 30 0x2bca38aca86254359831111ec48c9b10a55c5b917132ac9892f227446885322124349611362e4564812522244ad3528a4c4ab85197a24a5891930c26d6717e24a26ebc8a911251ca29292da172645352b22b24d5611294c4584aca4625225c2b9472ce23c3b9372f48c9b616a4aca293514e50d1f0db0c34dca2888a2e172465350c322e5e95b24615e30c5fa860af30c928d62aa5649494626a22eabac21b62d51f38c355330d52a22e42c8951525e4b887713253c9993f28658513)
(br 121
(k 8 33 0x26647c9f96b4d5332864bcbc95313a2c44389b14629cc58631760b22a45d89f32a214bcaca51c26ab21762a4ad89b31228c812222a65645896b5c44d51d09daf24bd550429c67689aaa24a453c4f8ed44c4ecb511f2262c44d4bf14626cb70cb26628c2dc5397e38c57a6226229c8f88c9c62a4589131433b42d5890a71a4bd0538a32f4c30b701ba6212c5d89b15e5f8872e22c4a591145c276aa9192e648c9398b29651ca296b2664d426a4c9592f22e2999111112e44d51908117e2bd510b90874d49d84913a4ccb51768f8548991554bcb192325238cb59272964d43b933232274518fa2464d89f8af09947ccb11358447d310af45cdb)
(k 9 32 0x898b725e29c5a8c32221529a89293b0b2276998c332c4ed1912359cc289192a2526244094b18e2545ca2e12b24c5a89d27e26cad89f92b1912f5230a730c9886b226204a1a964649b87726253c21c9b10215e618bd2662d49295b22615e59461a5e15324c950931545398e1232c22143b8831122344e93f18c6189324a4c4359131363f8498af26653c928c332c2a42a64a94e1fc7b03e97a4cc9f86b13a44c4d97612331c538bb0f65dcb589f92a478970aca5e48c9993f2b64444993529e59c449993525c49485e89318623431a562229b85d12e4c517094a6a10e1dca79332f44b8498c74ac9888f28ce305c8a70772ec3186b09610a9485d07b2d44bd8f1da4749a93f15b256638a3095a2e4984995e06354ca1957106474b38a326a1344793f52ce322647c2ed3b16e26ca38cb2fc4f86595527e544a99470959862653b13144c9984ad172aab08899da1725851d1131174c44ac4accb4d4b2b3223a4d49d9312665144eccb4dc4d46b89aa6623c3e95f13b51cc498535a20442a322ae465790cb24e2ae6252b2669183e86192732c4dc9890245c5a844a326a4c2a5222638c6a5372562543b9992325e89b89b9962ec1329b90a4ac30d571ae1963e861a6218623cbd14b0e354c4d52b17623ca306b4ec4ec95a2e1631ac28d2b0bf51c23c7f0ae18e718bb18c4ac478429c62f4ed1bf4cc515230bfaaa2e48c9290ee4cc23cbd1572d4c685ea622c2768b993332e4ac8c96f2629da26978554d49593b4bc8bb2324cc9da3e12f264959852a62c69f87d0b930ce484908faaa3b44b8c32da59c5aab248c8b9890d22f294830d59644614b89294d49991d444093aca0fab88a32a4d68591720b2a8a5e47caf855ca948c012b8a2228ec2852d2745c32a97a620a32a529042a5248c4187d2561a43b88922e1649b9470124c48117151420519494db)))
(br 87
(br 146
(k 8 26 0x1670990b92c69f9b63aca58b5a4e53c165290a11723485ca561895851711727e778abaaa50c2d40c45a93717eb88d5059184328b930a1b61648d18a1423bc62a522c24a4690b8942b2b3213e0ba7791222e988a599e6d9965946a8b723e9f87b1de1b6a98a3a2e20c36cbb24e50ca785395b286988eb0479b679821447ac250c3988312e134988910991944497e1c648c2fcf317650c7590e1b654c95839a2e48d5706d97e31c5d8cb1aa32a32a52079ae232894aaa589522c23bc5949f9b68c8bc8bba5e604cc9a118a4443ccb519e30c6a8b13926547688d31246521)
(br 136
(k 7 30 0x55419634a6a3bd2b31c0dccf2764fc3d8eb1e626c658192644889d09515476863a2e12a9a84d4c319633c2c8d25089a9b62fc565850ac98653ca18952463cc5b89599e31c6b9852d46a86398a1865e847c6188511a3b46948428c28ca722e3ac798e30db47c284ed1350755849912b25e50c9d93f26e6649a8ed1b65e9721431552f48e8ed3324ec4e972c489589b8ac9674ac871364bc3bd211461845f84e9b60644dcbd0a10a529)
(k 9 30 0x8b8891172f4508b51d650cc08b517e664508a1ada9a8a796e232798554db30c33665a7e2568b91d0b73bc32c9798e4c88b96d64498833c991a913232d55262132798a1112262a184dc798ba50c678bd0f61144e88d3b4165653225485a5192e41c654c991de614b38b924646579079942146718db17e33c06a1885d1e68c80b7174778db5545f862548b90cf26a50c638aaa5e5a8465712744888d11f195590eb1c623236cf30f353c9181ccb74dc55cef2561194d4a30a31e6448ac8a330c4d427cc332c32e24eb5a6a3ac4dd472b653ca58a32f20cb4d4758c322ea188f08712645c7582552f22e32cbf1862745c88955450c7596e286778aa9e64cac22c2256548ed1e645c1471e68b8bf19654a623bcc2923131475890890e30b54dcad94f23e48c2d42d52b3ac5b8b906733c499431433bc992b21327998517a6255106244a8ed674891312a43a8a32322d4469591969085b8db1da2f529050a6e2b24fd1903958430d310db2249185aa5614630c7587717a5386199625e2d4b90ed16e5485f8cf2566245c95924612b554cb0c750c8e94f2324c8758b39b68b89d92347c2aa718b52a2186988cb1321363ad172527982dcc314e264ef2141d69a847aae464bc93f2764bc638cf0c332c6b8c092f48c3ac638a95845844d4c70572a4c497950c32d1f1611d68e8539173cc28c9a8b54c41740c571544464988c50b22c45a89891929e5e45a8ef5652112b22e2525e8c72fcd5)))
(br 78
(k 9 31 0x998b29532b2b089f0cb33c3e89094e22621c418a712650c990b728c04090a5b889ac224cdb12133cc329e24291840b1209793e618a71ae9585ca3211e5888c8db09917295890a86758619c60b72c2ab9de11932c28c50a2645c7185b9b62e4f304c9864a46796a0f355c5094316e1e654869196224bb0991853cca78ed2a648c898eb1de38c2dcd716a2ed1f12322e4d49488b8892769784494650c7998a0b0a565c8b1ad25f4b0b52285550b9644b3890a3e23e0c84dd690e4b289a99e082288c589f23e23cb387d36a0f4aa96d5442e5890c35741429ba520d229c5a8c22443bc8109b96d2aa574b95e428c5c96112247d590195790faa895511e4c871ab60a58b71a45c9dea18538f353c1ac4ecdb14650c5099618a4aa2205d84129c989520d244c3b92f27e23c6b9612da32cb2a321864c8658a92241055114716e29c628892262a45091123e77826a4f965464148a12c44ac4f85396e2c41491916a225290a19863cc9892145cd5)
(br 51
(br 177
(k 9 31 0x5e8929622849f1365849894f28648c3d9672ba2848f883089136234cb1234ac2988f97a1da498a712f06b36c499c61e68b82fc719961965b99e5489d8cf25653ca186922e5848f89b14e38c449191262845c8c32644c4538c512a11f624bd22e53c9b86d9c616e898619ae4b84bc6b95236c32cb119d4649484b98a1865c86197a2622dc8f99e9a85e9de17e3cc6b8931962f4549131de6a85887989b11e1626595d16e24c33ca725645c174bd2a4508c51860db3cc898c318a38c624b088d32c32ca191f1ec970f326444cd50db13324a4bc4d8d52a4a19ae1aa7783d1cc36caca221623145f8b597a2867784faae276798a18db264919130999b622277a5638c152d093517a9787194319641830d2b14f3ccd50a91b66786d9110db6ec4f8c51e63bd2528c38c45cc325620ca396b0a308ba4a7199e47c3b89313f2562fc9b14b2dc4d4ab9de1e64ad110f319e6a8518c348c28c4a9ae2563bd1305fa5628679a761472146b841a762ca8c8a31112f44ed3113b2c47791312b55c26e928771463bc8e8b938c498f336cb5)
(br 195
(k 9 32 0x1b615227c4516a20c23d6b12629c3d94301926c2dd370c310624d2b14f2c44446d9250bf3cc679230f64dca786da3e4384c8f310a48ca18911260a14fd7905e45ca7a762f259d3b1e61dc6b9231aa53c6284b13632c5889316e4c4618a74fc1428993b2225cca396b2beae89291f27c694bd12545c21d350db1e629c71a3217e354ef0064a95e49108713e24c888854ac32c9d8bf50c4bc77a6e18e2269795711349479855d255144f89fa3e2f44ec79a32136b38b3a2e1b6778439314d438c3548712626d2b0f31c6a784ecc750c4bc89a6e09b2609f2d47793724a26c5b87988f1363b44a8e31de2243f8b118a5f85b9aa32c2d46a97a7585f8f327623c5892328620c8982f1c61e638c6b94224c4a89b0b913ebc84f8b726436ccf0bf2263cc6a89a99616e33c65a761964d95213f44432d4519e50c799250a924a5f86a9252248c88c9372223cd351a90ae3cc418cf12616abca76488509452ca1dc8991f1261c6595250d625e4d85cad223c3bcb70db2fc4458f12b35436ccb1132f232d3b31c73)
(br 159
(k 9 25 0xdb1e618c4991729e62c91888a7612e618494a932c2fc9117a17e53863a560ee58824d132562f42593522e48ca790e2869b8618549961524bc5e93b2ae5acc78c322225e5a9b62264f8a70e324629d2b08724432d430191b64985484522648c4796b16a7980987990e44ca199714e38c9b1134dd9305e9864447991318f38c2dc2f5110b53cc958548d6354350b722649889a762fe33ccb0db1ae29c5f8929c644c44d3b0b732c3bc494e34dcc70659c636d1f08706a4dc8897923e564911375b4196498549e621c5a89b6ed4b0f32264945f89b2864bc888b126e1220b52dc6b2da32cc30cb13e25c618b51724ec9788fa222f44bc4a47f214498f336c44cd514f2c257d2b4cc1522fe654db2fc38c6597a254b08b914219635c9b22e1c6538ef13333c1c60d9231423bc348a728626c799320b936c67ada26a628799171b63bc4c98624c3cc6d86b1364ec6196e25e26c9d8cb13e1c66d8508cb23e9289331c3cc5e84b84b9321f4b90fe24462a2217e44c498b115233cd516c478f31622284f93245c55ccf28648c508ef1ae1314ecc30ee1e6498d531623e48c898ef04798e24ce31e645d4b0b112e284cb09f4ac2c44a8cb29c114508f31122c44b96e0324d8929332c245c36c99a2250c779134dc48c8996125e354798c32866fc77861a5625c47ccf21c73)
(k 8 23 0x5a8988aca3e9a9232261fca192518650c919850b21f43d88f2d222494b3a7785f8e359c6b87998a17e3ccd51961aa12e779311c65e84d8db1124a8b58d71c63cc6193111136c4ec43b123b48982852949444450af21de2f5590ef3544a89d8bf19e38c49913264a302d46185b12644c3e9b6254990c3224628979114d45eae20b53121426189323e4c8c51112f425e51ab225e449692861126a8cb0a30613bc588cf4a41865184525e33c4f937132538778b916a2246a91f35d2b0254889324a44796a3145094314e2dc6a8bd0b93bc6b8f30b632c85))))
(br 81
(k 0 0 0x0)
(br 159
(br 42
(k 7 25 0x284bb24230ca187f3cc438810d514230c499621725e85da52464638479de1862fc6a8bd1025b8589ae1de1a4c48db17e4645d11933c5385f84f97a71831d2908944c8c8bf1b62c4cb1711024444bd2910e29c9087d17e2f48c84496262818e6188f10e48c5b8d518a5384fa2632c7984f97a36c850890cb4646d8b12542246a8aa97a26a8c8aa98a44491)
(k 9 29 0x14222435c44c35ccb1424ac318fe2349183f97a1b647cad95d29e1f49d8bd54ca18769121b65c8a987f33c6a8769261e6495170c65f82f1b6254508771361e6b09670fa2c4448931aa33c494cb132399520b72a4a709b85e8ee29c8b9522e4e311116e778c51590d52645e93530c62c27c4a89b0bf30c47ccf36c3cc9193738c1fd170cf5aca182fcf324c3cd5b09b23c3b84449b8fe778399ae29c1fc4d96e1e69d8399aa5a82dc6789b10e11a658932765484797245c8884d88994232c6a8922425389d91126e4ac314d516a4f84981f4a93cc6585499e444910a922e4485089b9967183cc5b9115649497a2c24449289f26e2c25b9b62227797619e2d46a9131ae36c9286a9de50cada321362f48f91112a17a4f93b0ee23e498998978fa658c514229c2845c8950bf2a4539ae1c647c264db0ba4ec5d99e1b614536c6ba4a33c9894f2262ec570570e32654312f56c484ef0870ee0925d89f11e56c6596e1ae2844f88f17e32cad8ef354c71770cb51c2b93724645c6193b2220fe5c8a111a1c64f84297a31416a4f8db08526ccf030d1123e2845e8fe7782347f35c114658a11861962d96e0e31de35ca929c45c2d895a424985f84299e2546582096229c32c991de38c4c4bd1cc19e658f33547189b1625f89d9724a4889210d21b44a88d0ea214508b514e4646a85b8e3126678c51ae0cb27cc30b92f438cef0cb1c62044288d1114a48c8931622f4db25c30c24a47ca912332c484a70a123e5a9c61dc9d9c51ae4645c8bd09944427cc50c31421b64c99e13238c619263bc33c444ef2dc32c899aa6383cc234cb494498c30a93546283cc9f22e31c6b9724644bc584f35644a48c96e0a932ccf1254dc77827d2536c5e9210b50db13714cb914e354658b717a888352929352cab89812a26642485d1262345082ea522e4b12ec31))
(k 8 26 0x22617e2f4779721746a88d0f32c43bc890ab8629285c8b12d430a88ab217a3bc870b96241de9498920417e17e4b9de5649911d29648d794dc899311e619e8f84d126214478730b611e4683f8aa5a4309290b9252588589122f4659b613233c938a71ae44c6d88d1366944994310e16c448eb12932d2b040ab21364c92a23249424ac99126642c844af2124888444915642248c90a4a45b8b9132034262798628d50852e4618cf1962a8d71de0aa3cd130508b122e2e4888b72d653c898aa4a4418c32f4162494798aa1624c8cb36c97091196254b485e9426642257919e44424559089232484852522dc5c89907c25c9b58c0f626436c7f0e623436c8f2d24a444c928589b62a8494db3cc1d6779352044384d9593125e8d50db2142ed2b07f254b1aa232c3089161c638a9)))))))
(br 162
(k 0 0 0x0)
(br 136
(br 148
(k 9 32 0x45c2dce311734c959632a252c558831462bce32f42849f12f3544bd2512f29e28c5f93326a5a8579964ec45c5ba360a12d4f312125e604539332da28c5a93b26a5a4a88cb2361c69298a2ba9182045b4c72ce23c8d93513e50a8e29e45c9299e4fc45c979ae0c20934ac5916a6d879a4e0a897332a5643497f3025f45996d4aceb30a4fc798978f327e2fc9396723645c968b5664908db26a595a90cf1424e8249821e648c908d719e46c9faf212f284a38d51ae2d453d6513a304c09511465e493a6e1432ce4fc9b94b13e6b49a86b06aab2958cca3617452d1715129e979421841f4204850eaaa83e8aa8c229e15553c468c328c4788522e0fa40892142184969352a22c8509662aa615372f41841908711a354a78b4b0a4d4c09211b65b4690509a91a43a8613020d2aa8512a256428c810324e8d099930a4fcac99d57413a4fcc32da2bc8d95d2462fc308a75e42f42ba979765b430d7931a14c328bf18a354a38ae9ae1862f52b15e0fa3085217d53c4b8850c238c408eb15d554c89a91b62fcc0a4a15520423449304ef)
(br 92
(br 119
(k 9 29 0xa582356d286959911764dc8f8604a7aa630d3518526a4f8619ae27a8e85658b2fc2d4ac851a569088fb3a4f4bb256654a887d14259c8f98b2ee4dc4f94f1ae4749a9213426744d4c893d12e575754bc25ea895927e52c6d8c326e634a192b175644bea4e18553d1b0d730250ca3a2e24e1ec9b89709d09d1ed2116e1ae428ac94726e4fc9798632238d1d12113a188a11592d647c9b9172f451c9904ea4250cd8b5a30aa895d55430c4d4871231c6518599d6256c38959b62565a85d97e56449d8516b46c4d4a394345caeac216a554939170ca2746186908f24e25dc52fa0243692d35a30a28eaa90a0fa8e89795b2ea46cca92730e4fc638c307a1048b8af13e5e85ea3e2358904e8af12ea19610ce0a135d5d2b212ea8827491a425b4b08992a29b84752316ac28ae86d186a9897a9625e7586ba3607b06b5745594f17e5544fc7d4bc499761c63acd693e35a29d1f5e44b4428968da1f4ca88e9864dcb597911d5b426428e4c8c312e4bc8526e3ac4e86530a1322746d17a16350cda92732a4fca592f1435e4ce93717a3eaa203694f1d48e9631660ea9b8bf544b511d2da8f83284396a4bcda89394230c6a49d0fa674d689392f6445457d09d5b4644b6a961d6ba84ac9916ac08a8a3e9a89a8aeb3e0d675a2e1462145a89d48599)
(k 9 24 0x16697a2e6793d2f26344d8b709311a6b88b93d4b4296cca4a11e50cb68bb6244ac830af1268e88d95114e50cce979161495270d72a28f8bd18917aaa9b613d2aa4d4a89b6574c49791762f45586d92626c4b8a32fc3526da421764ad5908f27c2bc9e97f1652a250cb693d1512c69a86d1172f51f17318c2f24f93527a18c91a6e1b64844d063a3a9388e97e26e8d8b693d25a4bc4d56132213e2ac6d185304ac8bd0999a6ae83685397ac49214ac20ca30bf03e93e4b8a72864ac9e9232362bc4d8b3142234638a32ec2428b92d24e52c768639425e445d2535a6143052b137264ae93d146aa9c608fa8e2fe8b921494495551550db47d4326a2aa9e8a308307f15e22e2f52f63c0c8698b626c4984f93a1325984989a604554c09470421349e8a10d663842a4226a8fa5630a25e8f9335e44d44f84ea421868b92b2eceb35d852bc9993b1174d436836d2b1ae4f8958d728c4b95b16e60c5848f12b53c55c999172fc26649cdb5e44fd751555642f2aaa4215e2fce328e25645cbd09911a9e84f8ab9b654c478a8a564fc8b9471994946453d1255e429c5a8ed22e595590a155426a6997527e51c928852d62d44797727a235210db08d2f58947cf3))
(br 196
(k 4 11 0x4a96127646ca991728e1deae9651aa33c9d)
(br 76
(k 9 30 0x8f89fa5e7792705251c4a89198e1368e88fa764cc1436644e9553bd2b0c72569a8ac8ef12b2fc9a8b726648c9286654330c969d61de36c96818a4a2542fd5523e38d171791432aa8b9a609b0db2ccb525645c7588b98638c969471a68d836d1f2466581da59aae2dc4189711e27c8b93528e49c4f48b9351464e9e6392544b589a96623caa99923e204ae9ad5a42c82567190a0b73ac950af6648d95d09215e34c469664b4255350da0d338c658c30be24c3692d19e5449a9372d22e8758719a635836a4a1669e89b9470c648c9794618622e699e604398e8f8aa9d65748d8f3196bc88f0b715e9f866496881214214cf1661f44680ceb498e564950d6064146638da0da4d8a8863ab22491b12e7783b8eb0931469589b27a3ccb52842b22bca594314e2d451923266798b725a4949784f4592aa7791b26e57420cb895d1364f427d2f0ca53c28cdb13621c618ab0c65449e96b0e625c5791b3bce327632c698f313f1270f34f4db2b652c49d3b26e4bc4f51b196494b385789f3bc4fc77ac68f879a661e691af20778db186bc95d38cc71714d456ca193b2662dc5f89f19646c69a8e1c68e88f8ef27a2cc6d93326e35a9392d24a28e9a91b02225e1c6cc9851273cc468d313e1debd91b17e2d4aaaa21de664c704f8b29f95d3929582fc59aaa1b60c75652b16a4cd71286174614112ca4dc929c9342674ae93545cc1)
(k 9 27 0x12b0b6a6a554f30db3bc4acc311f2dc8d8cf11f2868b93a0a459c79895a2e0c745d7512b3bc59cbaac20cb2544ad354bc2546d28415547ca11e636c9092b204186aa90a0f322e508c51b648877831ce31a636d1728e1866b842a5618693830d2f46c554718cb48445d5f2669b8aa8cea3e614428c31b6245650ef0f347d1d155117284ed1551e63b4be91d1de4cc8d8909d618eb2a9e23429e5b87b1e6ae81de9a91711a214a790e484d512d095a4e0aa7794214225c9d8651661b45fa7a1de6793f12b25e49cc293f36c3ac43a3e0813bcc517a57a865b4a39713bc9d87597b48cc295d2ea4fc9691f29e4882fcbd2764fc968650da244ae9e617a4ac51853d552447d0a797a32cae85098e4fc678ef0a73149503da7a25679a660c707f38ca78719862cd5517633c5f8979b62867784298a2342aa214a114e244919331ed172f4658cf1a64fc6388f8aa574cc97930a2fc6d87d3221943687511a2144bd513b44bc27c5ed1725e5ad2b1174fc45d3b2ba0ba14695a7a1e66581fd1734c29c6198e0718fe7990a0af45cdb1553b44bd3303e9de45d2d1471c632c498d318e4cc428f322e91815ea99e628c1f4919de5946988b93e2ba6585398e36c38d331da3a98209188130d3d2666a921564928b5)))))
(k 9 30 0x484274cb2fc96893196354468b118a23c5082d9122741fc911592ec1a5210bf2e53f04b91b2fc6704c97e3b8608b91cc4b48daba176a78338474909432c253cae87f26217692898996276968b707f2d4bf4fc498a11aa5481964b8c3182264428b712612e8e81dc971961ac718bb1261a42dc675044e89116a9f94b14b1fc9f1473ac17217e548b50971fd3f0d253c489191822ecbd0bb13f32c1329f9b6176af95b2d664cb194f34e5bc9d92525a1471f49292116a12e4c89f16612e6246a9752e236c4cab228249449821d3f2aa5a43b92536c2653d0594c44b8b31fc2d43097a27ea7825d3f05b51ced2fc1823f8b50b62e4628bd25a204a797312e9385d89710e5b49e9512b24b4b29691665aca195f2c653c9d97b2de49c9191e27e27e7692513e1325985fc975ecc686588349c36cb518a0e61a4bd06d17a5c9690bd17e90827d5358c2e44c89f8fe338928db2ecb715728e27ceb47c262315474ac2f4a30db0b10994fc36c4fd5333a62caa8cb0db2a65d84ec5b68462aae07d2ed2d17147c13222b0e27e2d4ce89b12a4b4190970ee758a315112225cbd0c38b54fc7591f2a6dd83e8c31da95836c9728628c9fac60b546c618aa9b625c55d731962ec75498a7e2a68fa8e0eb236958bb12e4397e48c93a5e04b97276827c54a823f92b0ed28c2a4908ee12b624cc97925e1529faba23e2e4b309d9da8d8628c2236b584b4a312e23e3f85912332c4887518a9285c9861662fcc29c92f2214a893d3120432a5212d44c44c55d0b27249e9511866648112106d2e428cb31525acae89125e46d6914725e4f5191571524bcb298524e32c96a522d21248d8bf10216412532ca395f2ae57496a7e5a4b19432762c28d897126548928c207e1a4b509d9526089da321614fcbd921077574b936cd7))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000011004000000000000000000000000001, 0x40100c4008400000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000041001014000000000000000000000000001, 0x40d4008000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000040001014000000000000000000000000001, 0x50dc008000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, true), (106, false), (136, false), (146, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, true), (134, false), (138, true), (132, false), (123, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2.result
